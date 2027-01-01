/*
 * concat_hunt.cpp — Zero-dependency C++20 Exact-Integer 2-Genus Conic Hunter
 * for the Three-Term Concatenation Conjecture (bases 17, 20, or any beta >= 2).
 *
 * Ports the exact Lambda_sol + Bruhat-Tits 2-genus conic engine from
 * engines/lib/genus_conic_engine.py + engines/kernels/conic_kernel.c into
 * pure standalone C++20 with:
 *   - ZERO external libraries (compiles with g++ 12.2 / 13.3 on Debian/Ubuntu)
 *   - ZERO floating-point arithmetic (100% exact i64 / i128 / BigInt)
 *   - 3-tier finite-difference inner sweep (i64 -> i128 -> BigInt fallback)
 *   - Hang-proof deterministic Miller-Rabin + batched Brent Pollard-Rho
 *   - Zero-overlap endless expanding schedules continuing past prior local runs:
 *       * Base 17: resumes from T6B remaining 9 slices (R0), then expands
 *                  past L = 35,000, c1,c2 > 34, e3 >= 7, non-L|B, deep-q
 *       * Base 20: expands past R4 (L = 75,000, e3 >= 9, c1,c2 > 42, non-L|B,
 *                  deep-q)
 *   - Dynamic work-stealing std::thread pool (auto-detects or --threads N)
 *   - Rolling-VM resilience: atomic checkpoint (tmp + fsync + rename),
 *     --resume-round / --resume-slice override, immediate HITS fsync log,
 *     graceful SIGINT/SIGTERM stop, optional --max-minutes cap.
 *
 * Build:
 *   g++ -std=c++20 -O3 -march=native -pthread concat_hunt.cpp -o concat_hunt
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <cctype>
#include <cerrno>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <deque>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>

#if !defined(_WIN32)
#include <fcntl.h>
#include <unistd.h>
#endif

using i64 = int64_t;
using u64 = uint64_t;
__extension__ using i128 = __int128;
__extension__ using u128 = unsigned __int128;

namespace {

volatile std::sig_atomic_t g_stop = 0;

void handle_signal(int) {
    g_stop = 1;
}

std::string now_iso() {
    std::time_t t = std::time(nullptr);
    std::tm tm_buf{};
#if defined(_WIN32)
    localtime_s(&tm_buf, &t);
#else
    localtime_r(&t, &tm_buf);
#endif
    char buf[32];
    std::strftime(buf, sizeof(buf), "%Y-%m-%d %H:%M:%S", &tm_buf);
    return std::string(buf);
}

void fsync_path_best_effort(const std::string& path) {
#if !defined(_WIN32)
    int fd = ::open(path.c_str(), O_RDONLY);
    if (fd >= 0) {
        ::fsync(fd);
        ::close(fd);
    }
#else
    (void)path;
#endif
}

bool atomic_write_file(const std::string& path, const std::string& content) {
    const std::string tmp = path + ".tmp";
#if !defined(_WIN32)
    int fd = ::open(tmp.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return false;
    const char* ptr = content.data();
    size_t left = content.size();
    while (left > 0) {
        ssize_t w = ::write(fd, ptr, left);
        if (w <= 0) {
            if (errno == EINTR) continue;
            ::close(fd);
            return false;
        }
        ptr += w;
        left -= static_cast<size_t>(w);
    }
    ::fsync(fd);
    ::close(fd);
    if (std::rename(tmp.c_str(), path.c_str()) != 0) return false;
    std::filesystem::path p(path);
    if (p.has_parent_path()) fsync_path_best_effort(p.parent_path().string());
    return true;
#else
    {
        std::ofstream ofs(tmp, std::ios::binary | std::ios::trunc);
        if (!ofs) return false;
        ofs.write(content.data(), static_cast<std::streamsize>(content.size()));
        ofs.flush();
        if (!ofs) return false;
    }
    std::error_code ec;
    std::filesystem::rename(tmp, path, ec);
    return !ec;
#endif
}

bool append_line_durable(const std::string& path, const std::string& line) {
#if !defined(_WIN32)
    int fd = ::open(path.c_str(), O_WRONLY | O_CREAT | O_APPEND, 0644);
    if (fd < 0) return false;
    std::string data = line + "\n";
    const char* ptr = data.data();
    size_t left = data.size();
    while (left > 0) {
        ssize_t w = ::write(fd, ptr, left);
        if (w <= 0) {
            if (errno == EINTR) continue;
            ::close(fd);
            return false;
        }
        ptr += w;
        left -= static_cast<size_t>(w);
    }
    ::fsync(fd);
    ::close(fd);
    return true;
#else
    std::ofstream ofs(path, std::ios::app);
    if (!ofs) return false;
    ofs << line << "\n";
    ofs.flush();
    return static_cast<bool>(ofs);
#endif
}

// ============================================================================
// Fast native 64/128-bit helpers
// ============================================================================

inline u64 gcd_u64(u64 a, u64 b) {
    if (a == 0) return b;
    if (b == 0) return a;
    unsigned shift = static_cast<unsigned>(__builtin_ctzll(a | b));
    a >>= __builtin_ctzll(a);
    do {
        b >>= __builtin_ctzll(b);
        if (a > b) std::swap(a, b);
        b -= a;
    } while (b != 0);
    return a << shift;
}

inline unsigned ctz_u128(u128 x) {
    u64 lo = static_cast<u64>(x);
    if (lo != 0) return static_cast<unsigned>(__builtin_ctzll(lo));
    return 64U + static_cast<unsigned>(__builtin_ctzll(static_cast<u64>(x >> 64)));
}

inline u128 gcd_u128(u128 a, u128 b) {
    if (a == 0) return b;
    if (b == 0) return a;
    if (((a | b) >> 64) == 0) return static_cast<u128>(gcd_u64(static_cast<u64>(a), static_cast<u64>(b)));
    unsigned shift = ctz_u128(a | b);
    a >>= ctz_u128(a);
    do {
        b >>= ctz_u128(b);
        if (a > b) std::swap(a, b);
        b -= a;
        if (((a | b) >> 64) == 0) {
            return static_cast<u128>(gcd_u64(static_cast<u64>(a), static_cast<u64>(b))) << shift;
        }
    } while (b != 0);
    return a << shift;
}

inline u64 mulmod_u64(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * static_cast<u128>(b)) % static_cast<u128>(m));
}

inline u64 powmod_u64(u64 a, u64 e, u64 m) {
    u64 res = 1;
    a %= m;
    while (e > 0) {
        if (e & 1ULL) res = mulmod_u64(res, a, m);
        a = mulmod_u64(a, a, m);
        e >>= 1;
    }
    return res;
}

inline u64 modinv_u64(u64 a, u64 m) {
    a %= m;
    i64 t = 0, nt = 1;
    i64 r = static_cast<i64>(m), nr = static_cast<i64>(a);
    while (nr != 0) {
        i64 q = r / nr;
        i64 tmp_t = t - q * nt; t = nt; nt = tmp_t;
        i64 tmp_r = r - q * nr; r = nr; nr = tmp_r;
    }
    if (t < 0) t += static_cast<i64>(m);
    return static_cast<u64>(t);
}

// Requires m < 2^127
inline u128 mulmod_u128(u128 a, u128 b, u128 m) {
    a %= m;
    b %= m;
    if (((a | b | m) >> 64) == 0) {
        return static_cast<u128>(mulmod_u64(static_cast<u64>(a), static_cast<u64>(b), static_cast<u64>(m)));
    }
    u128 res = 0;
    while (b > 0) {
        if (b & 1) {
            res += a;
            if (res >= m) res -= m;
        }
        b >>= 1;
        a <<= 1;
        if (a >= m) a -= m;
    }
    return res;
}

inline u128 powmod_u128(u128 a, u128 e, u128 m) {
    u128 res = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) res = mulmod_u128(res, a, m);
        a = mulmod_u128(a, a, m);
        e >>= 1;
    }
    return res;
}

inline u64 isqrt_u64(u64 n) {
    if (n < 2) return n;
    u64 x = 1ULL << ((64 - __builtin_clzll(n) + 1) / 2);
    while (true) {
        u64 nx = (x + n / x) >> 1;
        if (nx >= x) return x;
        x = nx;
    }
}

inline bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    static constexpr u64 small[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1ULL) == 0) { d >>= 1; ++s; }
    for (u64 a : small) {
        if (a >= n) continue;
        u64 x = powmod_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod_u64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

inline u64 pollard_rho_u64(u64 n) {
    if ((n & 1ULL) == 0) return 2;
    if (n % 3ULL == 0) return 3;
    for (u64 c = 1; c < 256; ++c) {
        u64 x = 2, y = 2, d = 1, prod = 1;
        int steps = 0;
        u64 total = 0;
        while (d == 1 && total < 2000000ULL) {
            x = mulmod_u64(x, x, n) + c; if (x >= n) x -= n;
            y = mulmod_u64(y, y, n) + c; if (y >= n) y -= n;
            y = mulmod_u64(y, y, n) + c; if (y >= n) y -= n;
            u64 diff = (x > y) ? (x - y) : (y - x);
            if (diff == 0) { d = n; break; }
            prod = mulmod_u64(prod, diff, n);
            ++total;
            if (++steps == 64) {
                d = gcd_u64(prod, n);
                prod = 1;
                steps = 0;
            }
        }
        if (d == 1) d = gcd_u64(prod, n);
        if (d > 1 && d < n) return d;
    }
    return n;
}

inline i64 floor_div_i128_i64(i128 num, i64 den, i64 clamp_lo, i64 clamp_hi) {
    i128 q = num / den;
    i128 r = num % den;
    if (r < 0) q -= 1;
    if (q < clamp_lo) return clamp_lo - 1;
    if (q > clamp_hi) return clamp_hi + 1;
    return static_cast<i64>(q);
}

inline i64 ceil_div_i128_i64(i128 num, i64 den, i64 clamp_lo, i64 clamp_hi) {
    i128 q = num / den;
    i128 r = num % den;
    if (r > 0) q += 1;
    if (q < clamp_lo) return clamp_lo - 1;
    if (q > clamp_hi) return clamp_hi + 1;
    return static_cast<i64>(q);
}

inline i64 floor_div_i64(i64 a, i64 b) {
    i64 q = a / b, r = a % b;
    if (r < 0) --q;
    return q;
}

inline i64 ceil_div_i64(i64 a, i64 b) {
    i64 q = a / b, r = a % b;
    if (r > 0) ++q;
    return q;
}

// ============================================================================
// Exact signed BigInt (little-endian base 2^32 limbs, zero floating point)
// ============================================================================

struct BigInt {
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d;

    static constexpr uint64_t BASE = 1ULL << 32;

    BigInt() = default;
    BigInt(i64 v) { *this = from_i64(v); }

    static BigInt zero() { return BigInt(); }
    static BigInt one() { return from_u64(1); }

    static BigInt from_u64(u64 v) {
        BigInt r;
        if (v == 0) return r;
        r.sign = 1;
        while (v > 0) {
            r.d.push_back(static_cast<uint32_t>(v & 0xffffffffULL));
            v >>= 32;
        }
        return r;
    }

    static BigInt from_i64(i64 v) {
        if (v >= 0) return from_u64(static_cast<u64>(v));
        u64 mag = static_cast<u64>(-(v + 1)) + 1ULL;
        BigInt r = from_u64(mag);
        r.sign = -1;
        return r;
    }

    static BigInt from_u128(u128 v) {
        BigInt r;
        if (v == 0) return r;
        r.sign = 1;
        while (v > 0) {
            r.d.push_back(static_cast<uint32_t>(v & 0xffffffffULL));
            v >>= 32;
        }
        return r;
    }

    static BigInt from_i128(i128 v) {
        if (v >= 0) return from_u128(static_cast<u128>(v));
        u128 mag = static_cast<u128>(-(v + 1)) + static_cast<u128>(1);
        BigInt r = from_u128(mag);
        r.sign = -1;
        return r;
    }

    static BigInt from_string(const std::string& s) {
        size_t i = 0;
        int sg = 1;
        while (i < s.size() && std::isspace(static_cast<unsigned char>(s[i]))) ++i;
        if (i < s.size() && (s[i] == '-' || s[i] == '+')) {
            if (s[i] == '-') sg = -1;
            ++i;
        }
        BigInt r;
        for (; i < s.size(); ++i) {
            if (!std::isdigit(static_cast<unsigned char>(s[i]))) break;
            r = mul_u32(r, 10);
            r = add(r, from_u64(static_cast<u64>(s[i] - '0')));
        }
        if (!r.is_zero()) r.sign = sg;
        return r;
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }

    bool is_zero() const { return sign == 0; }
    bool is_pos() const { return sign > 0; }
    bool is_neg() const { return sign < 0; }
    bool is_odd() const { return !d.empty() && (d[0] & 1U) != 0; }

    BigInt abs() const {
        BigInt r = *this;
        if (r.sign < 0) r.sign = 1;
        return r;
    }

    BigInt neg() const {
        BigInt r = *this;
        r.sign = -r.sign;
        return r;
    }

    void negate_in_place() { sign = -sign; }

    size_t bit_length() const {
        if (d.empty()) return 0;
        return (d.size() - 1) * 32 + static_cast<size_t>(64 - __builtin_clzll(static_cast<u64>(d.back())));
    }

    size_t ctz() const {
        if (d.empty()) return 0;
        size_t z = 0;
        for (uint32_t limb : d) {
            if (limb == 0) {
                z += 32;
            } else {
                z += static_cast<size_t>(__builtin_ctz(limb));
                break;
            }
        }
        return z;
    }

    bool fits_u64() const { return sign >= 0 && d.size() <= 2; }
    bool fits_u128() const { return sign >= 0 && d.size() <= 4; }

    bool fits_i64() const {
        if (sign == 0) return true;
        if (d.size() > 2) return false;
        u64 mag = to_u64_abs();
        if (sign > 0) return mag <= static_cast<u64>(std::numeric_limits<i64>::max());
        return mag <= static_cast<u64>(std::numeric_limits<i64>::max()) + 1ULL;
    }

    bool fits_i128() const {
        if (sign == 0) return true;
        if (d.size() > 4) return false;
        u128 mag = to_u128_abs();
        u128 lim = static_cast<u128>(1) << 127;
        if (sign > 0) return mag < lim;
        return mag <= lim;
    }

    u64 to_u64_abs() const {
        u64 r = 0;
        if (d.size() >= 1) r |= static_cast<u64>(d[0]);
        if (d.size() >= 2) r |= static_cast<u64>(d[1]) << 32;
        return r;
    }

    u128 to_u128_abs() const {
        u128 r = 0;
        for (size_t i = std::min<size_t>(d.size(), 4); i-- > 0;) {
            r = (r << 32) | static_cast<u128>(d[i]);
        }
        return r;
    }

    i64 to_i64() const {
        if (sign == 0) return 0;
        u64 mag = to_u64_abs();
        if (sign > 0) return static_cast<i64>(mag);
        if (mag == (static_cast<u64>(1) << 63)) return std::numeric_limits<i64>::min();
        return -static_cast<i64>(mag);
    }

    i128 to_i128() const {
        if (sign == 0) return 0;
        u128 mag = to_u128_abs();
        if (sign > 0) return static_cast<i128>(mag);
        u128 lim = static_cast<u128>(1) << 127;
        if (mag == lim) return -static_cast<i128>(lim - 1) - 1;
        return -static_cast<i128>(mag);
    }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return (a.d.size() < b.d.size()) ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return (a.d[i] < b.d[i]) ? -1 : 1;
        }
        return 0;
    }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.sign != b.sign) return (a.sign < b.sign) ? -1 : 1;
        if (a.sign == 0) return 0;
        int c = cmp_abs(a, b);
        return (a.sign > 0) ? c : -c;
    }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry;
            if (i < a.d.size()) s += a.d[i];
            if (i < b.d.size()) s += b.d[i];
            r.d[i] = static_cast<uint32_t>(s & 0xffffffffULL);
            carry = s >> 32;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        r.sign = r.d.empty() ? 0 : 1;
        return r;
    }

    // Assumes |a| >= |b|
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size(), 0);
        uint64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t av = a.d[i];
            uint64_t bv = (i < b.d.size() ? b.d[i] : 0ULL) + borrow;
            if (av >= bv) {
                r.d[i] = static_cast<uint32_t>(av - bv);
                borrow = 0;
            } else {
                r.d[i] = static_cast<uint32_t>(av + BASE - bv);
                borrow = 1;
            }
        }
        r.sign = 1;
        r.trim();
        return r;
    }

    static BigInt add(const BigInt& a, const BigInt& b) {
        if (a.sign == 0) return b;
        if (b.sign == 0) return a;
        if (a.sign == b.sign) {
            BigInt r = add_abs(a, b);
            r.sign = a.sign;
            return r;
        }
        int c = cmp_abs(a, b);
        if (c == 0) return zero();
        if (c > 0) {
            BigInt r = sub_abs(a, b);
            r.sign = a.sign;
            return r;
        }
        BigInt r = sub_abs(b, a);
        r.sign = b.sign;
        return r;
    }

    static BigInt sub(const BigInt& a, const BigInt& b) {
        return add(a, b.neg());
    }

    static BigInt mul_u32(const BigInt& a, uint32_t m) {
        if (a.sign == 0 || m == 0) return zero();
        if (m == 1) return a;
        BigInt r;
        r.sign = a.sign;
        r.d.resize(a.d.size(), 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t p = static_cast<uint64_t>(a.d[i]) * m + carry;
            r.d[i] = static_cast<uint32_t>(p & 0xffffffffULL);
            carry = p >> 32;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        return r;
    }

    static BigInt mul(const BigInt& a, const BigInt& b) {
        if (a.sign == 0 || b.sign == 0) return zero();
        if (a.d.size() <= 2 && b.d.size() <= 2) {
            u128 p = static_cast<u128>(a.to_u64_abs()) * static_cast<u128>(b.to_u64_abs());
            BigInt r = from_u128(p);
            r.sign = a.sign * b.sign;
            return r;
        }
        if (b.d.size() == 1) {
            BigInt r = mul_u32(a, b.d[0]);
            r.sign = a.sign * b.sign;
            return r;
        }
        if (a.d.size() == 1) {
            BigInt r = mul_u32(b, a.d[0]);
            r.sign = a.sign * b.sign;
            return r;
        }
        BigInt r;
        r.sign = a.sign * b.sign;
        r.d.assign(a.d.size() + b.d.size(), 0);
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = a.d[i];
            if (ai == 0) continue;
            for (size_t j = 0; j < b.d.size(); ++j) {
                uint64_t cur = static_cast<uint64_t>(r.d[i + j]) + ai * b.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur & 0xffffffffULL);
                carry = cur >> 32;
            }
            size_t k = i + b.d.size();
            while (carry) {
                uint64_t cur = static_cast<uint64_t>(r.d[k]) + carry;
                r.d[k] = static_cast<uint32_t>(cur & 0xffffffffULL);
                carry = cur >> 32;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    static BigInt shl_bits(const BigInt& a, size_t bits) {
        if (a.sign == 0 || bits == 0) return a;
        size_t ws = bits / 32;
        size_t bs = bits % 32;
        BigInt r;
        r.sign = a.sign;
        r.d.assign(a.d.size() + ws + (bs ? 1 : 0), 0);
        uint32_t carry = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t v = (static_cast<uint64_t>(a.d[i]) << bs) | carry;
            r.d[i + ws] = static_cast<uint32_t>(v & 0xffffffffULL);
            carry = static_cast<uint32_t>(v >> 32);
        }
        if (carry) r.d[a.d.size() + ws] = carry;
        r.trim();
        return r;
    }

    static BigInt shr_bits(const BigInt& a, size_t bits) {
        if (a.sign == 0 || bits == 0) return a;
        size_t ws = bits / 32;
        size_t bs = bits % 32;
        if (ws >= a.d.size()) return zero();
        BigInt r;
        r.sign = a.sign;
        r.d.assign(a.d.size() - ws, 0);
        for (size_t i = 0; i < r.d.size(); ++i) {
            uint32_t lo = a.d[i + ws] >> bs;
            uint32_t hi = (bs && (i + ws + 1 < a.d.size())) ? (a.d[i + ws + 1] << (32 - bs)) : 0U;
            r.d[i] = lo | hi;
        }
        r.trim();
        return r;
    }

    static uint32_t divmod_u32_abs(const BigInt& a, uint32_t b, BigInt& q) {
        q = zero();
        if (a.sign == 0) return 0;
        q.sign = 1;
        q.d.resize(a.d.size(), 0);
        uint64_t rem = 0;
        for (size_t i = a.d.size(); i-- > 0;) {
            uint64_t cur = (rem << 32) | a.d[i];
            q.d[i] = static_cast<uint32_t>(cur / b);
            rem = cur % b;
        }
        q.trim();
        return static_cast<uint32_t>(rem);
    }

    static u64 mod_u64_abs(const BigInt& a, u64 m) {
        if (a.sign == 0) return 0;
        if (a.d.size() <= 2) return a.to_u64_abs() % m;
        if (a.d.size() <= 4) return static_cast<u64>(a.to_u128_abs() % static_cast<u128>(m));
        u128 rem = 0;
        for (size_t i = a.d.size(); i-- > 0;) {
            rem = ((rem << 32) | a.d[i]) % m;
        }
        return static_cast<u64>(rem);
    }

    // Exact unsigned division |a| = q * |b| + r, 0 <= r < |b| (Knuth Algorithm D)
    static void divmod_abs(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
        if (b.sign == 0) {
            std::cerr << "FATAL: BigInt division by zero\n";
            std::abort();
        }
        int c = cmp_abs(a, b);
        if (c < 0) {
            q = zero();
            r = a.abs();
            return;
        }
        if (c == 0) {
            q = one();
            r = zero();
            return;
        }
        if (b.d.size() == 1) {
            uint32_t rem = divmod_u32_abs(a, b.d[0], q);
            r = from_u64(rem);
            return;
        }
        if (a.d.size() <= 4 && b.d.size() <= 4) {
            u128 au = a.to_u128_abs();
            u128 bu = b.to_u128_abs();
            q = from_u128(au / bu);
            r = from_u128(au % bu);
            return;
        }
        const size_t n = b.d.size();
        const size_t m = a.d.size();
        const unsigned s = static_cast<unsigned>(__builtin_clz(b.d[n - 1]));

        std::vector<uint32_t> vn(n, 0);
        std::vector<uint32_t> un(m + 1, 0);
        if (s == 0) {
            vn = b.d;
            for (size_t i = 0; i < m; ++i) un[i] = a.d[i];
        } else {
            uint32_t carry = 0;
            for (size_t i = 0; i < n; ++i) {
                uint64_t val = (static_cast<uint64_t>(b.d[i]) << s) | carry;
                vn[i] = static_cast<uint32_t>(val & 0xffffffffULL);
                carry = static_cast<uint32_t>(val >> 32);
            }
            carry = 0;
            for (size_t i = 0; i < m; ++i) {
                uint64_t val = (static_cast<uint64_t>(a.d[i]) << s) | carry;
                un[i] = static_cast<uint32_t>(val & 0xffffffffULL);
                carry = static_cast<uint32_t>(val >> 32);
            }
            un[m] = carry;
        }

        q.d.assign(m - n + 1, 0);
        q.sign = 1;
        const uint64_t v_hi = vn[n - 1];
        const uint64_t v_next = vn[n - 2];

        for (size_t j = m - n + 1; j-- > 0;) {
            uint64_t num = (static_cast<uint64_t>(un[j + n]) << 32) | un[j + n - 1];
            uint64_t qhat = num / v_hi;
            uint64_t rhat = num % v_hi;
            while (qhat >= BASE || qhat * v_next > (rhat << 32) + un[j + n - 2]) {
                --qhat;
                rhat += v_hi;
                if (rhat >= BASE) break;
            }
            uint64_t mul_carry = 0;
            uint64_t sub_borrow = 0;
            for (size_t i = 0; i < n; ++i) {
                uint64_t p = qhat * vn[i] + mul_carry;
                mul_carry = p >> 32;
                uint64_t lo = p & 0xffffffffULL;
                uint64_t cur = un[j + i];
                uint64_t sub = lo + sub_borrow;
                if (cur >= sub) {
                    un[j + i] = static_cast<uint32_t>(cur - sub);
                    sub_borrow = 0;
                } else {
                    un[j + i] = static_cast<uint32_t>(cur + BASE - sub);
                    sub_borrow = 1;
                }
            }
            uint64_t total_sub = mul_carry + sub_borrow;
            bool need_add_back = (static_cast<uint64_t>(un[j + n]) < total_sub);
            un[j + n] = static_cast<uint32_t>(static_cast<uint64_t>(un[j + n]) - total_sub);
            if (need_add_back) {
                --qhat;
                uint64_t cadd = 0;
                for (size_t i = 0; i < n; ++i) {
                    uint64_t sum = static_cast<uint64_t>(un[j + i]) + vn[i] + cadd;
                    un[j + i] = static_cast<uint32_t>(sum & 0xffffffffULL);
                    cadd = sum >> 32;
                }
                un[j + n] = static_cast<uint32_t>(static_cast<uint64_t>(un[j + n]) + cadd);
            }
            q.d[j] = static_cast<uint32_t>(qhat);
        }
        q.trim();

        r.d.assign(n, 0);
        r.sign = 1;
        if (s == 0) {
            for (size_t i = 0; i < n; ++i) r.d[i] = un[i];
        } else {
            for (size_t i = 0; i < n; ++i) {
                uint32_t lo = un[i] >> s;
                uint32_t hi = (i + 1 < n) ? (un[i + 1] << (32 - s)) : 0U;
                r.d[i] = lo | hi;
            }
        }
        r.trim();
    }

    static void divmod_trunc(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
        divmod_abs(a, b, q, r);
        if (!q.is_zero()) q.sign = a.sign * b.sign;
        if (!r.is_zero()) r.sign = a.sign;
    }

    static BigInt div_trunc(const BigInt& a, const BigInt& b) {
        BigInt q, r;
        divmod_trunc(a, b, q, r);
        return q;
    }

    static BigInt mod_trunc(const BigInt& a, const BigInt& b) {
        BigInt q, r;
        divmod_trunc(a, b, q, r);
        return r;
    }

    // Floor division for b > 0
    static BigInt div_floor(const BigInt& a, const BigInt& b) {
        BigInt q, r;
        divmod_trunc(a, b, q, r);
        if (r.is_neg()) q = sub(q, one());
        return q;
    }

    // Ceil division for b > 0
    static BigInt div_ceil(const BigInt& a, const BigInt& b) {
        BigInt q, r;
        divmod_trunc(a, b, q, r);
        if (r.is_pos()) q = add(q, one());
        return q;
    }

    // Canonical residue in [0, m - 1] for m > 0
    static BigInt mod_pos(const BigInt& a, const BigInt& m) {
        BigInt q, r;
        divmod_trunc(a, m, q, r);
        if (r.is_neg()) r = add(r, m);
        return r;
    }

    static BigInt gcd(const BigInt& a_in, const BigInt& b_in) {
        BigInt a = a_in.abs();
        BigInt b = b_in.abs();
        if (a.is_zero()) return b;
        if (b.is_zero()) return a;
        if (a.fits_u64() && b.fits_u64()) return from_u64(gcd_u64(a.to_u64_abs(), b.to_u64_abs()));
        if (a.fits_u128() && b.fits_u128()) return from_u128(gcd_u128(a.to_u128_abs(), b.to_u128_abs()));
        BigInt q, r;
        while (!b.is_zero()) {
            divmod_abs(a, b, q, r);
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    static BigInt lcm(const BigInt& a, const BigInt& b) {
        if (a.is_zero() || b.is_zero()) return zero();
        BigInt g = gcd(a, b);
        return mul(div_trunc(a.abs(), g), b.abs());
    }

    // Returns (g, x, y) with g >= 0 and a*x + b*y == g
    static std::tuple<BigInt, BigInt, BigInt> egcd(const BigInt& a_in, const BigInt& b_in) {
        BigInt old_r = a_in.abs(), r = b_in.abs();
        BigInt old_s = one(), s = zero();
        BigInt old_t = zero(), t = one();
        BigInt q, nr;
        while (!r.is_zero()) {
            divmod_abs(old_r, r, q, nr);
            old_r = std::move(r); r = std::move(nr);
            BigInt ns = sub(old_s, mul(q, s));
            old_s = std::move(s); s = std::move(ns);
            BigInt nt = sub(old_t, mul(q, t));
            old_t = std::move(t); t = std::move(nt);
        }
        if (a_in.is_neg()) old_s.negate_in_place();
        if (b_in.is_neg()) old_t.negate_in_place();
        return {old_r, old_s, old_t};
    }

    static BigInt isqrt(const BigInt& n) {
        if (n.is_neg()) {
            std::cerr << "FATAL: BigInt isqrt negative\n";
            std::abort();
        }
        if (n.is_zero()) return zero();
        if (n.fits_u64()) return from_u64(isqrt_u64(n.to_u64_abs()));
        size_t bl = n.bit_length();
        BigInt x = shl_bits(one(), (bl + 1) / 2);
        while (true) {
            BigInt q = div_trunc(n, x);
            BigInt nx = shr_bits(add(x, q), 1);
            if (cmp_abs(nx, x) >= 0) return x;
            x = std::move(nx);
        }
    }

    static BigInt pow_u64(BigInt base, u64 exp) {
        BigInt res = one();
        while (exp > 0) {
            if (exp & 1ULL) res = mul(res, base);
            exp >>= 1;
            if (exp > 0) base = mul(base, base);
        }
        return res;
    }

    static BigInt mulmod(const BigInt& a, const BigInt& b, const BigInt& m) {
        if (m.fits_u64()) {
            u64 mu = m.to_u64_abs();
            return from_u64(mulmod_u64(mod_u64_abs(a, mu), mod_u64_abs(b, mu), mu));
        }
        return mod_pos(mul(a, b), m);
    }

    static BigInt powmod(BigInt a, BigInt e, const BigInt& m) {
        if (m.fits_u64() && e.fits_u64() && e.sign >= 0) {
            u64 mu = m.to_u64_abs();
            return from_u64(powmod_u64(mod_u64_abs(a, mu), e.to_u64_abs(), mu));
        }
        if (m.fits_u128() && !m.is_zero() && (m.to_u128_abs() >> 127) == 0 && e.fits_u128() && e.sign >= 0) {
            u128 mu = m.to_u128_abs();
            return from_u128(powmod_u128(mod_pos(a, m).to_u128_abs(), e.to_u128_abs(), mu));
        }
        BigInt res = one();
        a = mod_pos(a, m);
        while (e.is_pos()) {
            if (e.is_odd()) res = mod_pos(mul(res, a), m);
            e = shr_bits(e, 1);
            if (e.is_pos()) a = mod_pos(mul(a, a), m);
        }
        return res;
    }

    static BigInt modinv(const BigInt& a, const BigInt& m) {
        if (m.fits_u64()) {
            u64 mu = m.to_u64_abs();
            return from_u64(modinv_u64(mod_u64_abs(mod_pos(a, m), mu), mu));
        }
        auto [g, x, y] = egcd(mod_pos(a, m), m);
        (void)g; (void)y;
        return mod_pos(x, m);
    }

    std::string to_string() const {
        if (is_zero()) return "0";
        BigInt tmp = abs();
        std::vector<uint32_t> chunks;
        while (!tmp.is_zero()) {
            BigInt q;
            uint32_t rem = divmod_u32_abs(tmp, 1000000000U, q);
            chunks.push_back(rem);
            tmp = std::move(q);
        }
        std::ostringstream oss;
        if (is_neg()) oss << '-';
        oss << chunks.back();
        for (size_t i = chunks.size() - 1; i-- > 0;) {
            oss << std::setw(9) << std::setfill('0') << chunks[i];
        }
        return oss.str();
    }

    friend bool operator==(const BigInt& a, const BigInt& b) { return cmp(a, b) == 0; }
    friend bool operator!=(const BigInt& a, const BigInt& b) { return cmp(a, b) != 0; }
    friend bool operator<(const BigInt& a, const BigInt& b) { return cmp(a, b) < 0; }
    friend bool operator<=(const BigInt& a, const BigInt& b) { return cmp(a, b) <= 0; }
    friend bool operator>(const BigInt& a, const BigInt& b) { return cmp(a, b) > 0; }
    friend bool operator>=(const BigInt& a, const BigInt& b) { return cmp(a, b) >= 0; }

    friend BigInt operator+(const BigInt& a, const BigInt& b) { return add(a, b); }
    friend BigInt operator-(const BigInt& a, const BigInt& b) { return sub(a, b); }
    friend BigInt operator-(const BigInt& a) { return a.neg(); }
    friend BigInt operator*(const BigInt& a, const BigInt& b) { return mul(a, b); }
    friend BigInt operator/(const BigInt& a, const BigInt& b) { return div_trunc(a, b); }
    friend BigInt operator%(const BigInt& a, const BigInt& b) { return mod_trunc(a, b); }
};

// ============================================================================
// Factorization, Miller-Rabin, Pollard-Rho, Tonelli-Shanks, Cornacchia
// ============================================================================

using FacVec = std::vector<std::pair<BigInt, int>>;

static void merge_factor(std::map<BigInt, int>& mp, const BigInt& p, int e) {
    mp[p] += e;
}

bool is_prime_big(const BigInt& n) {
    if (n <= BigInt::from_u64(1)) return false;
    if (n.fits_u64()) return is_prime_u64(n.to_u64_abs());
    static constexpr u64 small[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small) {
        if (BigInt::mod_u64_abs(n, p) == 0) return false;
    }
    BigInt one = BigInt::one();
    BigInt nm1 = n - one;
    size_t s = nm1.ctz();
    BigInt d = BigInt::shr_bits(nm1, s);
    for (u64 a : small) {
        BigInt x = BigInt::powmod(BigInt::from_u64(a), d, n);
        if (x == one || x == nm1) continue;
        bool comp = true;
        for (size_t r = 1; r < s; ++r) {
            x = BigInt::mulmod(x, x, n);
            if (x == nm1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

u128 pollard_rho_u128(u128 n) {
    if ((n & 1) == 0) return 2;
    if (n % 3 == 0) return 3;
    for (u128 c = 1; c <= 64; ++c) {
        if (g_stop) return n;
        u128 x = 2, y = 2, d = 1, prod = 1;
        int steps = 0;
        u64 total = 0;
        while (d == 1 && total < 250000ULL) {
            x = mulmod_u128(x, x, n) + c; if (x >= n) x -= n;
            y = mulmod_u128(y, y, n) + c; if (y >= n) y -= n;
            y = mulmod_u128(y, y, n) + c; if (y >= n) y -= n;
            u128 diff = (x > y) ? (x - y) : (y - x);
            if (diff == 0) { d = n; break; }
            prod = mulmod_u128(prod, diff, n);
            ++total;
            if (++steps == 32) {
                d = gcd_u128(prod, n);
                prod = 1;
                steps = 0;
            }
        }
        if (d == 1) d = gcd_u128(prod, n);
        if (d > 1 && d < n) return d;
    }
    return n;
}

BigInt pollard_rho_big(const BigInt& n) {
    if (!n.is_odd()) return BigInt::from_u64(2);
    if (BigInt::mod_u64_abs(n, 3) == 0) return BigInt::from_u64(3);
    if (n.fits_u64()) return BigInt::from_u64(pollard_rho_u64(n.to_u64_abs()));
    if (n.fits_u128() && (n.to_u128_abs() >> 127) == 0) {
        return BigInt::from_u128(pollard_rho_u128(n.to_u128_abs()));
    }
    for (u64 c = 1; c <= 6; ++c) {
        if (g_stop) return n;
        BigInt bc = BigInt::from_u64(c);
        BigInt x = BigInt::from_u64(2), y = BigInt::from_u64(2);
        BigInt d = BigInt::one(), prod = BigInt::one();
        int steps = 0;
        for (int iter = 0; iter < 15000 && d == BigInt::one(); ++iter) {
            if ((iter & 1023) == 0 && g_stop) return n;
            x = BigInt::mod_pos(x * x + bc, n);
            y = BigInt::mod_pos(y * y + bc, n);
            y = BigInt::mod_pos(y * y + bc, n);
            BigInt diff = (x - y).abs();
            if (diff.is_zero()) { d = n; break; }
            prod = BigInt::mod_pos(prod * diff, n);
            if (++steps == 32) {
                d = BigInt::gcd(prod, n);
                prod = BigInt::one();
                steps = 0;
            }
        }
        if (d == BigInt::one()) d = BigInt::gcd(prod, n);
        if (d > BigInt::one() && d < n) return d;
    }
    return n;
}

bool factorize_exact(const BigInt& n_in, FacVec& out) {
    out.clear();
    if (n_in <= BigInt::one()) return true;
    BigInt n = n_in;
    std::map<BigInt, int> mp;
    static constexpr u64 small_p[] = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
        59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127
    };
    for (u64 p : small_p) {
        if (BigInt::mod_u64_abs(n, p) == 0) {
            int c = 0;
            BigInt bp = BigInt::from_u64(p);
            while (BigInt::mod_u64_abs(n, p) == 0) {
                BigInt q;
                BigInt::divmod_u32_abs(n, static_cast<uint32_t>(p), q);
                n = std::move(q);
                ++c;
            }
            merge_factor(mp, bp, c);
        }
    }
    std::vector<BigInt> stk;
    if (n > BigInt::one()) stk.push_back(std::move(n));
    bool ok = true;
    while (!stk.empty()) {
        BigInt m = std::move(stk.back());
        stk.pop_back();
        if (m <= BigInt::one()) continue;
        if (is_prime_big(m)) {
            merge_factor(mp, m, 1);
            continue;
        }
        BigInt d = pollard_rho_big(m);
        if (d <= BigInt::one() || d >= m) {
            // Bounded trial division fallback up to 10,000 before skipping
            bool split = false;
            for (u64 f = 131; f <= 10000; f += 2) {
                if (BigInt::mod_u64_abs(m, f) == 0) {
                    d = BigInt::from_u64(f);
                    split = true;
                    break;
                }
                if (BigInt::from_u64(f) * BigInt::from_u64(f) > m) break;
            }
            if (!split) {
                ok = false;
                merge_factor(mp, m, 1);
                continue;
            }
        }
        stk.push_back(d);
        stk.push_back(m / d);
    }
    out.assign(mp.begin(), mp.end());
    return ok;
}

std::pair<BigInt, BigInt> prime_sum_two_squares(const BigInt& p) {
    if (p == BigInt::from_u64(2)) return {BigInt::one(), BigInt::one()};
    BigInt pm1 = p - BigInt::one();
    BigInt exp = BigInt::shr_bits(pm1, 2); // (p - 1) / 4
    BigInt r;
    if (p.fits_u64()) {
        u64 pu = p.to_u64_abs();
        u64 eu = exp.to_u64_abs();
        for (u64 a = 2; a < pu; ++a) {
            u64 t = powmod_u64(a, eu, pu);
            if (mulmod_u64(t, t, pu) == pu - 1) {
                r = BigInt::from_u64(t);
                break;
            }
        }
    } else {
        for (u64 a = 2; ; ++a) {
            BigInt t = BigInt::powmod(BigInt::from_u64(a), exp, p);
            if (BigInt::mod_pos(t * t, p) == pm1) {
                r = std::move(t);
                break;
            }
        }
    }
    BigInt a = p, b = r;
    BigInt lim = BigInt::isqrt(p);
    while (b > lim) {
        BigInt rem = BigInt::mod_pos(a, b);
        a = std::move(b);
        b = std::move(rem);
    }
    BigInt c = BigInt::isqrt(p - b * b);
    if (b * b + c * c != p) {
        std::cerr << "FATAL: Cornacchia failed for p=" << p.to_string() << "\n";
        std::abort();
    }
    return {b, c};
}

// Returns: 1 = soluble (fills U, V, fac), 0 = provably not sum of 2 squares, -1 = skipped hard factor
int sum_of_two_squares_with_fac(const BigInt& n, BigInt& U_out, BigInt& V_out, FacVec& fac_out) {
    if (n <= BigInt::zero()) return 0;
    size_t z = n.ctz();
    BigInt t = BigInt::shr_bits(n, z);
    if ((t.d[0] & 3U) == 3U) return 0;
    static constexpr u64 q3[13] = {3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83};
    for (u64 p : q3) {
        if (BigInt::mod_u64_abs(t, p) == 0) {
            int c = 0;
            while (BigInt::mod_u64_abs(t, p) == 0) {
                BigInt q;
                BigInt::divmod_u32_abs(t, static_cast<uint32_t>(p), q);
                t = std::move(q);
                ++c;
            }
            if (c & 1) return 0;
        }
    }
    if (!factorize_exact(n, fac_out)) return -1;
    for (const auto& [p, e] : fac_out) {
        if (((p.d[0] & 3U) == 3U) && (e & 1)) return 0;
    }
    BigInt u = BigInt::one(), v = BigInt::zero(), scale = BigInt::one();
    for (const auto& [p, e] : fac_out) {
        if (e >= 2) scale = scale * BigInt::pow_u64(p, static_cast<u64>(e / 2));
        if (((p.d[0] & 3U) != 3U) && (e & 1)) {
            auto [x, y] = prime_sum_two_squares(p);
            BigInt nu = u * x - v * y;
            BigInt nv = u * y + v * x;
            u = std::move(nu);
            v = std::move(nv);
        }
    }
    U_out = u.abs() * scale;
    V_out = v.abs() * scale;
    if (U_out * U_out + V_out * V_out != n) {
        std::cerr << "FATAL: Cornacchia product mismatch!\n";
        std::abort();
    }
    return 1;
}

BigInt tonelli_shanks(const BigInt& n_in, const BigInt& p) {
    BigInt n = BigInt::mod_pos(n_in, p);
    if (n.is_zero()) return BigInt::zero();
    if (p.fits_u64()) {
        u64 pu = p.to_u64_abs();
        u64 nu = n.to_u64_abs();
        if ((pu & 3ULL) == 3ULL) return BigInt::from_u64(powmod_u64(nu, (pu + 1) / 4, pu));
        u64 q = pu - 1;
        int s = 0;
        while ((q & 1ULL) == 0) { q >>= 1; ++s; }
        u64 z = 2;
        while (powmod_u64(z, (pu - 1) / 2, pu) != pu - 1) ++z;
        int M = s;
        u64 c = powmod_u64(z, q, pu);
        u64 t = powmod_u64(nu, q, pu);
        u64 R = powmod_u64(nu, (q + 1) / 2, pu);
        while (t != 1) {
            int i = 1;
            u64 tmp = mulmod_u64(t, t, pu);
            while (tmp != 1) { tmp = mulmod_u64(tmp, tmp, pu); ++i; }
            u64 b = powmod_u64(c, 1ULL << (M - i - 1), pu);
            M = i;
            c = mulmod_u64(b, b, pu);
            t = mulmod_u64(t, c, pu);
            R = mulmod_u64(R, b, pu);
        }
        return BigInt::from_u64(R);
    }
    BigInt one = BigInt::one();
    if ((p.d[0] & 3U) == 3U) return BigInt::powmod(n, BigInt::shr_bits(p + one, 2), p);
    BigInt pm1 = p - one;
    size_t s = pm1.ctz();
    BigInt q = BigInt::shr_bits(pm1, s);
    BigInt half = BigInt::shr_bits(pm1, 1);
    u64 z = 2;
    while (BigInt::powmod(BigInt::from_u64(z), half, p) != pm1) ++z;
    size_t M = s;
    BigInt c = BigInt::powmod(BigInt::from_u64(z), q, p);
    BigInt t = BigInt::powmod(n, q, p);
    BigInt R = BigInt::powmod(n, BigInt::shr_bits(q + one, 1), p);
    while (t != one) {
        size_t i = 1;
        BigInt tmp = BigInt::mulmod(t, t, p);
        while (tmp != one) { tmp = BigInt::mulmod(tmp, tmp, p); ++i; }
        BigInt b = BigInt::powmod(c, BigInt::shl_bits(one, M - i - 1), p);
        M = i;
        c = BigInt::mulmod(b, b, p);
        t = BigInt::mulmod(t, c, p);
        R = BigInt::mulmod(R, b, p);
    }
    return R;
}

// ============================================================================
// Quadratic forms, Lambda_sol, GL_2(Z) reduction, Bruhat-Tits 2-genus BFS
// ============================================================================

using Q3 = std::array<BigInt, 3>;
using Model4 = std::array<Q3, 4>; // (Qa1, Qa2, Qa3, Qk)
using RedTriple = std::tuple<Q3, Q3, Q3>; // (Q1, Q2, Qk) canonical key

Q3 apply_sl2(const Q3& Q, const BigInt& a, const BigInt& b, const BigInt& c, const BigInt& d) {
    const BigInt two = BigInt::from_u64(2);
    return {
        Q[0] * a * a + Q[1] * a * c + Q[2] * c * c,
        two * Q[0] * a * b + Q[1] * (a * d + b * c) + two * Q[2] * c * d,
        Q[0] * b * b + Q[1] * b * d + Q[2] * d * d
    };
}

BigInt mat_quad(const std::array<std::array<BigInt, 3>, 3>& M, const Q3& u, const Q3& v) {
    BigInt s = BigInt::zero();
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            s = s + u[i] * M[i][j] * v[j];
    return s;
}

Q3 prim3(const Q3& v) {
    BigInt g = BigInt::gcd(v[0], BigInt::gcd(v[1], v[2]));
    if (g.is_zero()) return v;
    Q3 r = {v[0] / g, v[1] / g, v[2] / g};
    for (int i = 0; i < 3; ++i) {
        if (!r[i].is_zero()) {
            if (r[i].is_neg()) r = {-r[0], -r[1], -r[2]};
            break;
        }
    }
    return r;
}

BigInt content3(const Q3& Q1, const Q3& Q2, const Q3& Qk) {
    BigInt g = BigInt::zero();
    for (const Q3* Q : {&Q1, &Q2, &Qk})
        for (int i = 0; i < 3; ++i)
            g = BigInt::gcd(g, (*Q)[i]);
    return g;
}

void strip_content(Q3& Q1, Q3& Q2, Q3& Qk) {
    BigInt g = content3(Q1, Q2, Qk);
    if (g > BigInt::one()) {
        for (int i = 0; i < 3; ++i) {
            Q1[i] = Q1[i] / g;
            Q2[i] = Q2[i] / g;
            Qk[i] = Qk[i] / g;
        }
    }
}

BigInt det3_Q(const Q3& Q1, const Q3& Q2, const Q3& Q3_) {
    return (Q1[0] * (Q2[1] * Q3_[2] - Q2[2] * Q3_[1])
          - Q1[1] * (Q2[0] * Q3_[2] - Q2[2] * Q3_[0])
          + Q1[2] * (Q2[0] * Q3_[1] - Q2[1] * Q3_[0])).abs();
}

RedTriple minimal_param_from_point(const std::array<std::array<BigInt, 3>, 3>& M, const Q3& a0) {
    auto [g12, s, t] = BigInt::egcd(a0[0], a0[1]);
    Q3 u, v;
    if (g12.is_zero()) {
        u = {BigInt::one(), BigInt::zero(), BigInt::zero()};
        v = {BigInt::zero(), BigInt::one(), BigInt::zero()};
    } else {
        auto [g, p, q] = BigInt::egcd(g12, a0[2]);
        (void)g;
        u = {t, -s, BigInt::zero()};
        v = {q * (a0[0] / g12), q * (a0[1] / g12), -p};
    }
    const BigInt two = BigInt::from_u64(2);
    BigInt Fuu = mat_quad(M, u, u);
    BigInt Fuv = mat_quad(M, u, v);
    BigInt Fvv = mat_quad(M, v, v);
    BigInt L1 = two * mat_quad(M, a0, u);
    BigInt L2 = two * mat_quad(M, a0, v);
    Q3 Qs[3];
    for (int i = 0; i < 3; ++i) {
        Qs[i] = {
            (-Fuu) * a0[i] + L1 * u[i],
            (-two) * Fuv * a0[i] + L1 * v[i] + L2 * u[i],
            (-Fvv) * a0[i] + L2 * v[i]
        };
    }
    strip_content(Qs[0], Qs[1], Qs[2]);
    return {Qs[0], Qs[1], Qs[2]};
}

RedTriple gl2_reduce_param(Q3 Q1, Q3 Q2, Q3 Qk) {
    const BigInt zero = BigInt::zero();
    const BigInt one = BigInt::one();
    const BigInt neg1 = -one;
    if (Qk[0].is_neg()) {
        Q1 = {-Q1[0], -Q1[1], -Q1[2]};
        Q2 = {-Q2[0], -Q2[1], -Q2[2]};
        Qk = {-Qk[0], -Qk[1], -Qk[2]};
    }
    while (true) {
        if (Qk[0] > Qk[2]) {
            Qk = {Qk[2], -Qk[1], Qk[0]};
            Q1 = apply_sl2(Q1, zero, neg1, one, zero);
            Q2 = apply_sl2(Q2, zero, neg1, one, zero);
        }
        if (Qk[1].abs() > Qk[0]) {
            BigInt num = -Qk[1];
            BigInt den = BigInt::shl_bits(Qk[0], 1);
            BigInt k = num.sign >= 0
                ? (BigInt::shl_bits(num, 1) + den) / BigInt::shl_bits(den, 1)
                : -((BigInt::shl_bits(-num, 1) + den) / BigInt::shl_bits(den, 1));
            if (k.is_zero()) break;
            Qk = apply_sl2(Qk, one, k, zero, one);
            Q1 = apply_sl2(Q1, one, k, zero, one);
            Q2 = apply_sl2(Q2, one, k, zero, one);
        } else {
            break;
        }
    }
    if (Qk[1].is_neg()) {
        Qk[1].negate_in_place();
        Q1[1].negate_in_place();
        Q2[1].negate_in_place();
    }
    strip_content(Q1, Q2, Qk);

    auto key = [](const Q3& k, const Q3& a, const Q3& b) { return std::make_tuple(k, a, b); };
    auto best = key(Qk, Q1, Q2);
    if (Qk[1].is_zero()) {
        auto c = key({Qk[0], zero, Qk[2]}, {Q1[0], -Q1[1], Q1[2]}, {Q2[0], -Q2[1], Q2[2]});
        if (c < best) best = std::move(c);
    }
    if (Qk[0] == Qk[2]) {
        auto c1 = key({Qk[2], Qk[1], Qk[0]}, {Q1[2], Q1[1], Q1[0]}, {Q2[2], Q2[1], Q2[0]});
        if (c1 < best) best = std::move(c1);
        if (Qk[1].is_zero()) {
            auto c2 = key({Qk[2], zero, Qk[0]}, {Q1[2], -Q1[1], Q1[0]}, {Q2[2], -Q2[1], Q2[0]});
            if (c2 < best) best = std::move(c2);
        }
    }
    if (Qk[1] == Qk[0]) {
        Q3 nQk = apply_sl2(Qk, neg1, neg1, zero, one);
        if (nQk == Qk) {
            auto c = key(nQk, apply_sl2(Q1, neg1, neg1, zero, one), apply_sl2(Q2, neg1, neg1, zero, one));
            if (c < best) best = std::move(c);
        }
    }
    return {std::get<1>(best), std::get<2>(best), std::get<0>(best)};
}

struct SubStep {
    Q3 Q1, Q2, Qk;
    BigInt g;
};

std::vector<SubStep> sublattice_steps(const Q3& Q1, const Q3& Q2, const Q3& Qk, const BigInt& p) {
    std::vector<SubStep> res;
    const BigInt zero = BigInt::zero();
    const BigInt one = BigInt::one();

    auto try_mat = [&](const BigInt& ma, const BigInt& mb, const BigInt& mc, const BigInt& md) {
        Q3 n1 = apply_sl2(Q1, ma, mb, mc, md);
        Q3 n2 = apply_sl2(Q2, ma, mb, mc, md);
        Q3 nk = apply_sl2(Qk, ma, mb, mc, md);
        BigInt g = content3(n1, n2, nk);
        if (g >= p) {
            for (int i = 0; i < 3; ++i) {
                n1[i] = n1[i] / g;
                n2[i] = n2[i] / g;
                nk[i] = nk[i] / g;
            }
            res.push_back({std::move(n1), std::move(n2), std::move(nk), std::move(g)});
        }
    };

    if (BigInt::mod_pos(Q1[0], p).is_zero() && BigInt::mod_pos(Q2[0], p).is_zero() && BigInt::mod_pos(Qk[0], p).is_zero()) {
        try_mat(one, zero, zero, p);
    }
    if (BigInt::mod_pos(Q1[2], p).is_zero() && BigInt::mod_pos(Q2[2], p).is_zero() && BigInt::mod_pos(Qk[2], p).is_zero()) {
        try_mat(p, zero, zero, one);
    }

    std::set<BigInt> r_cands;
    if (p.fits_u64() && p.to_u64_abs() <= 53) {
        u64 pu = p.to_u64_abs();
        u64 a1 = BigInt::mod_pos(Q1[0], p).to_u64_abs(), b1 = BigInt::mod_pos(Q1[1], p).to_u64_abs(), c1 = BigInt::mod_pos(Q1[2], p).to_u64_abs();
        u64 a2 = BigInt::mod_pos(Q2[0], p).to_u64_abs(), b2 = BigInt::mod_pos(Q2[1], p).to_u64_abs(), c2 = BigInt::mod_pos(Q2[2], p).to_u64_abs();
        u64 a3 = BigInt::mod_pos(Qk[0], p).to_u64_abs(), b3 = BigInt::mod_pos(Qk[1], p).to_u64_abs(), c3 = BigInt::mod_pos(Qk[2], p).to_u64_abs();
        for (u64 r = 1; r < pu; ++r) {
            u64 rr = (r * r) % pu;
            if ((a1 * rr + b1 * r + c1) % pu == 0 &&
                (a2 * rr + b2 * r + c2) % pu == 0 &&
                (a3 * rr + b3 * r + c3) % pu == 0) {
                r_cands.insert(BigInt::from_u64(r));
            }
        }
    } else if (p.fits_u64() && p.to_u64_abs() < (1ULL << 62)) {
        u64 pu = p.to_u64_abs();
        u64 rows[3][3] = {
            {BigInt::mod_pos(Q1[0], p).to_u64_abs(), BigInt::mod_pos(Q1[1], p).to_u64_abs(), BigInt::mod_pos(Q1[2], p).to_u64_abs()},
            {BigInt::mod_pos(Q2[0], p).to_u64_abs(), BigInt::mod_pos(Q2[1], p).to_u64_abs(), BigInt::mod_pos(Q2[2], p).to_u64_abs()},
            {BigInt::mod_pos(Qk[0], p).to_u64_abs(), BigInt::mod_pos(Qk[1], p).to_u64_abs(), BigInt::mod_pos(Qk[2], p).to_u64_abs()}
        };
        auto eval_ok = [&](u64 r) {
            u64 rr = mulmod_u64(r, r, pu);
            for (int k = 0; k < 3; ++k) {
                u64 v = (mulmod_u64(rows[k][0], rr, pu) + mulmod_u64(rows[k][1], r, pu) + rows[k][2]) % pu;
                if (v != 0) return false;
            }
            return true;
        };
        auto sub_m = [&](u64 a, u64 b) { return a >= b ? a - b : a + pu - b; };
        bool found_rk2 = false;
        static constexpr int pairs[3][2] = {{0, 1}, {0, 2}, {1, 2}};
        for (auto& pr : pairs) {
            int i = pr[0], j = pr[1];
            u64 x = sub_m(mulmod_u64(rows[i][1], rows[j][2], pu), mulmod_u64(rows[i][2], rows[j][1], pu));
            u64 y = sub_m(mulmod_u64(rows[i][2], rows[j][0], pu), mulmod_u64(rows[i][0], rows[j][2], pu));
            u64 z = sub_m(mulmod_u64(rows[i][0], rows[j][1], pu), mulmod_u64(rows[i][1], rows[j][0], pu));
            if (z != 0) {
                found_rk2 = true;
                u64 invz = modinv_u64(z, pu);
                u64 r = mulmod_u64(y, invz, pu);
                if (r != 0 && mulmod_u64(x, invz, pu) == mulmod_u64(r, r, pu) && eval_ok(r)) {
                    r_cands.insert(BigInt::from_u64(r));
                }
                break;
            }
        }
        if (!found_rk2) {
            for (int k = 0; k < 3; ++k) {
                u64 A = rows[k][0], B = rows[k][1], C = rows[k][2];
                if (A != 0) {
                    u64 disc = sub_m(mulmod_u64(B, B, pu), mulmod_u64((4ULL % pu), mulmod_u64(A, C, pu), pu));
                    u64 inv2A = modinv_u64((2ULL * A) % pu, pu);
                    u64 negB = (B == 0) ? 0 : (pu - B);
                    if (disc == 0) {
                        u64 r = mulmod_u64(negB, inv2A, pu);
                        if (r != 0) r_cands.insert(BigInt::from_u64(r));
                    } else if (powmod_u64(disc, (pu - 1) / 2, pu) == 1) {
                        u64 sr = tonelli_shanks(BigInt::from_u64(disc), p).to_u64_abs();
                        u64 r1 = mulmod_u64((negB + sr) % pu, inv2A, pu);
                        u64 r2 = mulmod_u64((negB + pu - sr) % pu, inv2A, pu);
                        if (r1 != 0) r_cands.insert(BigInt::from_u64(r1));
                        if (r2 != 0) r_cands.insert(BigInt::from_u64(r2));
                    }
                    break;
                } else if (B != 0) {
                    u64 negC = (C == 0) ? 0 : (pu - C);
                    u64 r = mulmod_u64(negC, modinv_u64(B, pu), pu);
                    if (r != 0) r_cands.insert(BigInt::from_u64(r));
                    break;
                }
            }
        }
    } else {
        BigInt rows[3][3] = {
            {BigInt::mod_pos(Q1[0], p), BigInt::mod_pos(Q1[1], p), BigInt::mod_pos(Q1[2], p)},
            {BigInt::mod_pos(Q2[0], p), BigInt::mod_pos(Q2[1], p), BigInt::mod_pos(Q2[2], p)},
            {BigInt::mod_pos(Qk[0], p), BigInt::mod_pos(Qk[1], p), BigInt::mod_pos(Qk[2], p)}
        };
        auto eval_ok = [&](const BigInt& r) {
            BigInt rr = BigInt::mod_pos(r * r, p);
            for (int k = 0; k < 3; ++k) {
                if (!BigInt::mod_pos(rows[k][0] * rr + rows[k][1] * r + rows[k][2], p).is_zero()) return false;
            }
            return true;
        };
        bool found_rk2 = false;
        static constexpr int pairs[3][2] = {{0, 1}, {0, 2}, {1, 2}};
        for (auto& pr : pairs) {
            int i = pr[0], j = pr[1];
            BigInt x = BigInt::mod_pos(rows[i][1] * rows[j][2] - rows[i][2] * rows[j][1], p);
            BigInt y = BigInt::mod_pos(rows[i][2] * rows[j][0] - rows[i][0] * rows[j][2], p);
            BigInt z = BigInt::mod_pos(rows[i][0] * rows[j][1] - rows[i][1] * rows[j][0], p);
            if (!z.is_zero()) {
                found_rk2 = true;
                BigInt invz = BigInt::modinv(z, p);
                BigInt r = BigInt::mod_pos(y * invz, p);
                if (!r.is_zero() && BigInt::mod_pos(x * invz, p) == BigInt::mod_pos(r * r, p) && eval_ok(r)) {
                    r_cands.insert(r);
                }
                break;
            }
        }
        if (!found_rk2) {
            const BigInt two = BigInt::from_u64(2);
            const BigInt four = BigInt::from_u64(4);
            for (int k = 0; k < 3; ++k) {
                BigInt A = rows[k][0], B = rows[k][1], C = rows[k][2];
                if (!A.is_zero()) {
                    BigInt disc = BigInt::mod_pos(B * B - four * A * C, p);
                    BigInt inv2A = BigInt::modinv(BigInt::mod_pos(two * A, p), p);
                    if (disc.is_zero()) {
                        BigInt r = BigInt::mod_pos((-B) * inv2A, p);
                        if (!r.is_zero()) r_cands.insert(r);
                    } else if (BigInt::powmod(disc, BigInt::shr_bits(p - one, 1), p) == one) {
                        BigInt sr = tonelli_shanks(disc, p);
                        BigInt r1 = BigInt::mod_pos((-B + sr) * inv2A, p);
                        BigInt r2 = BigInt::mod_pos((-B - sr) * inv2A, p);
                        if (!r1.is_zero()) r_cands.insert(r1);
                        if (!r2.is_zero()) r_cands.insert(r2);
                    }
                    break;
                } else if (!B.is_zero()) {
                    BigInt r = BigInt::mod_pos((-C) * BigInt::modinv(B, p), p);
                    if (!r.is_zero()) r_cands.insert(r);
                    break;
                }
            }
        }
    }

    for (const BigInt& r : r_cands) try_mat(p, r, zero, one);
    return res;
}

// Returns: 1 = ok (models filled, possibly empty if insoluble), -1 = skipped hard factor
int get_all_genus_models(
    u64 c1_u, u64 c2_u, const BigInt& c3, const BigInt& B0,
    int d2, int d3, int base, int max_models, std::vector<Model4>& out_models
) {
    out_models.clear();
    BigInt bb = BigInt::from_u64(static_cast<u64>(base));
    BigInt w2 = BigInt::pow_u64(bb, static_cast<u64>(d3));
    BigInt w1 = w2 * BigInt::pow_u64(bb, static_cast<u64>(d2));
    BigInt c1 = BigInt::from_u64(c1_u);
    BigInt c2 = BigInt::from_u64(c2_u);

    BigInt X = c1 * w1;
    BigInt Y = c2 * w2;
    BigInt Z = c3;
    BigInt diff = X * X + Y * Y + Z * Z - B0 * B0;
    if (diff <= BigInt::zero()) return 1;

    BigInt U0, V0;
    FacVec fac_diff;
    int s2 = sum_of_two_squares_with_fac(diff, U0, V0, fac_diff);
    if (s2 <= 0) return s2; // 0 = insoluble, -1 = skipped hard factor

    BigInt k1 = X - U0, k2 = Y - V0, k3 = Z - B0;
    if (k1.is_zero() && k2.is_zero() && k3.is_zero()) {
        U0.negate_in_place();
        k1 = X - U0;
    }
    const BigInt two = BigInt::from_u64(2);
    Q3 y0 = {(-two) * k3 * k1, (-two) * k3 * k2, k1 * k1 + k2 * k2 - k3 * k3};
    Q3 a0 = prim3({c1 * y0[0], c2 * y0[1], c3 * y0[2]});

    BigInt L0 = BigInt::lcm(c1, BigInt::lcm(c2, c3));
    BigInt gBL = BigInt::gcd(B0, L0);
    BigInt L_p = L0 / gBL;
    BigInt B_p = B0 / gBL;
    BigInt m1 = L0 / c1, m2 = L0 / c2, m3 = L0 / c3;

    BigInt A0 = w1 * a0[0] + w2 * a0[1] + a0[2];
    BigInt sc = B_p / BigInt::gcd(A0, B_p);
    Q3 u0 = prim3({a0[0] * sc, a0[1] * sc, (A0 * sc) / B_p});

    BigInt m32 = m3 * m3;
    std::array<std::array<BigInt, 3>, 3> M_u = {{
        {m1 * m1 + m32 * w1 * w1,  m32 * w1 * w2,            (-m32) * w1 * B_p},
        {m32 * w1 * w2,            m2 * m2 + m32 * w2 * w2,  (-m32) * w2 * B_p},
        {(-m32) * w1 * B_p,        (-m32) * w2 * B_p,        m32 * B_p * B_p - L_p * L_p}
    }};
    BigInt gM = BigInt::zero();
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            gM = BigInt::gcd(gM, M_u[i][j]);
    if (gM > BigInt::one()) {
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                M_u[i][j] = M_u[i][j] / gM;
    }
    if (!mat_quad(M_u, u0, u0).is_zero()) {
        std::cerr << "FATAL: u0 not isotropic on M_u!\n";
        std::abort();
    }

    std::set<BigInt> kp_set;
    kp_set.insert(BigInt::from_u64(2));
    for (const auto& [p, e] : fac_diff) { (void)e; kp_set.insert(p); }
    if (L0 > BigInt::one()) {
        FacVec fac_L0;
        if (!factorize_exact(L0, fac_L0)) return -1;
        for (const auto& [p, e] : fac_L0) { (void)e; kp_set.insert(p); }
    }
    std::vector<BigInt> known_primes(kp_set.begin(), kp_set.end());

    auto prime_divisors_of = [&](const BigInt& val) -> std::vector<std::pair<BigInt, int>> {
        std::vector<std::pair<BigInt, int>> ps;
        BigInt tmp = val.abs();
        for (const BigInt& p : known_primes) {
            BigInt q, r;
            int e = 0;
            while (true) {
                BigInt::divmod_abs(tmp, p, q, r);
                if (!r.is_zero()) break;
                tmp = std::move(q);
                ++e;
            }
            if (e > 0) ps.emplace_back(p, e);
        }
        if (tmp > BigInt::one()) {
            FacVec extra;
            factorize_exact(tmp, extra);
            bool added = false;
            for (const auto& [p, e] : extra) {
                ps.emplace_back(p, e);
                if (kp_set.insert(p).second) {
                    known_primes.push_back(p);
                    added = true;
                }
            }
            if (added) std::sort(known_primes.begin(), known_primes.end());
        }
        return ps;
    };

    auto shrink_all = [&](RedTriple cur) -> RedTriple {
        auto [q1, q2, qk] = cur;
        for (int iter = 0; iter < 50; ++iter) {
            std::tie(q1, q2, qk) = gl2_reduce_param(q1, q2, qk);
            BigInt det = det3_Q(q1, q2, qk);
            if (det <= BigInt::one()) break;
            bool improved = false;
            for (const auto& [p, e] : prime_divisors_of(det)) {
                if (e < 2) continue;
                for (auto& st : sublattice_steps(q1, q2, qk, p)) {
                    if (st.g > p) {
                        q1 = std::move(st.Q1);
                        q2 = std::move(st.Q2);
                        qk = std::move(st.Qk);
                        improved = true;
                        break;
                    }
                }
                if (improved) break;
            }
            if (!improved) break;
        }
        return gl2_reduce_param(q1, q2, qk);
    };

    auto [qu1, qu2, qk0] = minimal_param_from_point(M_u, u0);
    RedTriple start = shrink_all({qu1, qu2, qk0});
    BigInt best_det = det3_Q(std::get<0>(start), std::get<1>(start), std::get<2>(start));

    std::set<RedTriple> visited;
    while (true) {
        visited.clear();
        visited.insert(start);
        std::deque<RedTriple> dq;
        dq.push_back(start);
        bool restarted = false;
        while (!dq.empty() && static_cast<int>(visited.size()) < max_models) {
            if (g_stop) return -2;
            RedTriple cur = std::move(dq.front());
            dq.pop_front();
            BigInt c_det = det3_Q(std::get<0>(cur), std::get<1>(cur), std::get<2>(cur));
            auto pdivs = prime_divisors_of(c_det);
            for (size_t idx = pdivs.size(); idx-- > 0;) {
                const BigInt& p = pdivs[idx].first;
                auto steps = sublattice_steps(std::get<0>(cur), std::get<1>(cur), std::get<2>(cur), p);
                for (auto& st : steps) {
                    RedTriple nq;
                    if (st.g > p) {
                        RedTriple cand = shrink_all({std::move(st.Q1), std::move(st.Q2), std::move(st.Qk)});
                        BigInt cand_det = det3_Q(std::get<0>(cand), std::get<1>(cand), std::get<2>(cand));
                        if (cand_det < best_det) {
                            start = std::move(cand);
                            best_det = std::move(cand_det);
                            restarted = true;
                            break;
                        }
                        nq = std::move(cand);
                    } else {
                        nq = gl2_reduce_param(std::move(st.Q1), std::move(st.Q2), std::move(st.Qk));
                    }
                    if (visited.insert(nq).second) {
                        dq.push_back(std::move(nq));
                    }
                }
                if (restarted) break;
            }
            if (restarted) break;
        }
        if (!restarted) break;
    }

    std::vector<RedTriple> sorted(visited.begin(), visited.end());
    std::sort(sorted.begin(), sorted.end(), [](const RedTriple& a, const RedTriple& b) {
        const Q3& ka = std::get<2>(a);
        const Q3& kb = std::get<2>(b);
        if (ka[0] != kb[0]) return ka[0] < kb[0];
        if (ka[2] != kb[2]) return ka[2] < kb[2];
        return ka[1] < kb[1];
    });
    out_models.reserve(sorted.size());
    for (auto& [a1, a2, k] : sorted) {
        Q3 a3 = {
            B_p * k[0] - w1 * a1[0] - w2 * a2[0],
            B_p * k[1] - w1 * a1[1] - w2 * a2[1],
            B_p * k[2] - w1 * a1[2] - w2 * a2[2]
        };
        out_models.push_back({std::move(a1), std::move(a2), std::move(a3), std::move(k)});
    }
    return 1;
}

// ============================================================================
// Exact rational valid-t interval clipping (conservative outer bounds)
// ============================================================================

struct RatInterval {
    bool has_lo = false;
    BigInt lo_n, lo_d = BigInt::one(); // lo_d > 0
    bool has_hi = false;
    BigInt hi_n, hi_d = BigInt::one(); // hi_d > 0
};

std::vector<RatInterval> exact_quad_pos_intervals(const Q3& Q) {
    const BigInt& A = Q[0];
    const BigInt& B = Q[1];
    const BigInt& C = Q[2];
    if (A.is_zero()) {
        if (B.is_zero()) {
            if (C.is_pos()) return {RatInterval{}};
            return {};
        }
        if (B.is_pos()) {
            RatInterval iv;
            iv.has_lo = true; iv.lo_n = -C; iv.lo_d = B;
            return {iv};
        } else {
            RatInterval iv;
            iv.has_hi = true; iv.hi_n = C; iv.hi_d = -B;
            return {iv};
        }
    }
    BigInt D = B * B - BigInt::from_u64(4) * A * C;
    if (D <= BigInt::zero()) {
        if (A.is_pos()) return {RatInterval{}};
        return {};
    }
    BigInt s = BigInt::isqrt(D);
    BigInt s_hi = (s * s == D) ? s : (s + BigInt::one());
    if (A.is_pos()) {
        BigInt den = BigInt::shl_bits(A, 1);
        RatInterval l, r;
        l.has_hi = true; l.hi_n = -B - s; l.hi_d = den;
        r.has_lo = true; r.lo_n = -B + s; r.lo_d = den;
        return {l, r};
    } else {
        BigInt den = BigInt::shl_bits(-A, 1);
        RatInterval m;
        m.has_lo = true; m.lo_n = B - s_hi; m.lo_d = den;
        m.has_hi = true; m.hi_n = B + s_hi; m.hi_d = den;
        return {m};
    }
}

std::vector<RatInterval> intersect_intervals(const std::vector<RatInterval>& L1, const std::vector<RatInterval>& L2) {
    std::vector<RatInterval> res;
    for (const auto& i1 : L1) {
        for (const auto& i2 : L2) {
            RatInterval out;
            if (!i1.has_lo) {
                out.has_lo = i2.has_lo; out.lo_n = i2.lo_n; out.lo_d = i2.lo_d;
            } else if (!i2.has_lo) {
                out.has_lo = true; out.lo_n = i1.lo_n; out.lo_d = i1.lo_d;
            } else {
                out.has_lo = true;
                if (i1.lo_n * i2.lo_d <= i2.lo_n * i1.lo_d) {
                    out.lo_n = i2.lo_n; out.lo_d = i2.lo_d;
                } else {
                    out.lo_n = i1.lo_n; out.lo_d = i1.lo_d;
                }
            }
            if (!i1.has_hi) {
                out.has_hi = i2.has_hi; out.hi_n = i2.hi_n; out.hi_d = i2.hi_d;
            } else if (!i2.has_hi) {
                out.has_hi = true; out.hi_n = i1.hi_n; out.hi_d = i1.hi_d;
            } else {
                out.has_hi = true;
                if (i1.hi_n * i2.hi_d <= i2.hi_n * i1.hi_d) {
                    out.hi_n = i1.hi_n; out.hi_d = i1.hi_d;
                } else {
                    out.hi_n = i2.hi_n; out.hi_d = i2.hi_d;
                }
            }
            if (out.has_lo && out.has_hi && out.lo_n * out.hi_d > out.hi_n * out.lo_d) continue;
            res.push_back(std::move(out));
        }
    }
    return res;
}

std::vector<RatInterval> exact_valid_t_intervals(const Q3& Q1, const Q3& Q2, const Q3& Q3_, int d2, int d3, int base) {
    auto I = exact_quad_pos_intervals(Q1);
    if (I.empty()) return I;
    I = intersect_intervals(I, exact_quad_pos_intervals(Q2));
    if (I.empty()) return I;
    I = intersect_intervals(I, exact_quad_pos_intervals(Q3_));
    if (I.empty()) return I;

    BigInt bb = BigInt::from_u64(static_cast<u64>(base));
    int diff_lo = d2 - d3 - 1;
    Q3 Q_lo;
    if (diff_lo >= 0) {
        BigInt m = BigInt::pow_u64(bb, static_cast<u64>(diff_lo));
        for (int i = 0; i < 3; ++i) Q_lo[i] = Q2[i] - m * Q3_[i];
    } else {
        BigInt m = BigInt::pow_u64(bb, static_cast<u64>(-diff_lo));
        for (int i = 0; i < 3; ++i) Q_lo[i] = m * Q2[i] - Q3_[i];
    }
    I = intersect_intervals(I, exact_quad_pos_intervals(Q_lo));
    if (I.empty()) return I;

    int diff_hi = d2 - d3 + 1;
    Q3 Q_hi;
    if (diff_hi >= 0) {
        BigInt m = BigInt::pow_u64(bb, static_cast<u64>(diff_hi));
        for (int i = 0; i < 3; ++i) Q_hi[i] = m * Q3_[i] - Q2[i];
    } else {
        BigInt m = BigInt::pow_u64(bb, static_cast<u64>(-diff_hi));
        for (int i = 0; i < 3; ++i) Q_hi[i] = Q3_[i] - m * Q2[i];
    }
    return intersect_intervals(I, exact_quad_pos_intervals(Q_hi));
}

// ============================================================================
// Exact solution verification & config generation
// ============================================================================

int num_digits_b(const BigInt& n_in, int base) {
    if (n_in <= BigInt::zero()) return 1;
    BigInt n = n_in;
    int d = 0;
    uint32_t bu = static_cast<uint32_t>(base);
    while (!n.is_zero()) {
        BigInt q;
        BigInt::divmod_u32_abs(n, bu, q);
        n = std::move(q);
        ++d;
    }
    return d;
}

BigInt concat3_b(const BigInt& x1, const BigInt& x2, const BigInt& x3, int base) {
    int d2 = num_digits_b(x2, base);
    int d3 = num_digits_b(x3, base);
    BigInt bb = BigInt::from_u64(static_cast<u64>(base));
    return (x1 * BigInt::pow_u64(bb, static_cast<u64>(d2)) + x2) * BigInt::pow_u64(bb, static_cast<u64>(d3)) + x3;
}

struct Hit {
    BigInt a1, a2, a3, b1, b2, b3;
    int s2 = 0, s3 = 0;
    int base = 10;

    std::string compact_key() const {
        return a1.to_string() + "," + a2.to_string() + "," + a3.to_string() + "," +
               b1.to_string() + "," + b2.to_string() + "," + b3.to_string();
    }
};

bool verify_exact_solution(const BigInt& a1, const BigInt& a2, const BigInt& a3,
                           const BigInt& b1, const BigInt& b2, const BigInt& b3, int base) {
    if (a1 <= BigInt::zero() || a2 <= BigInt::zero() || a3 <= BigInt::zero() ||
        b1 <= BigInt::zero() || b2 <= BigInt::zero() || b3 <= BigInt::zero()) return false;
    if (BigInt::gcd(a1, b1) != BigInt::one()) return false;
    if (BigInt::gcd(a2, b2) != BigInt::one()) return false;
    if (BigInt::gcd(a3, b3) != BigInt::one()) return false;
    BigInt A = concat3_b(a1, a2, a3, base);
    BigInt B = concat3_b(b1, b2, b3, base);
    BigInt t1 = a1 * b2 * b3;
    BigInt t2 = a2 * b1 * b3;
    BigInt t3 = a3 * b1 * b2;
    BigInt lhs = t1 * t1 + t2 * t2 + t3 * t3;
    BigInt rhs_base = A * b1 * b2 * b3;
    return lhs * B * B == rhs_base * rhs_base;
}

struct Config {
    u64 c1 = 0, c2 = 0;
    BigInt c3;
    int e2 = 0, e3 = 0;
    BigInt k_lo, k_hi, B0;
};

// Same universal filters as multibase_kscaled_hunt.py (100% sound for all bases >= 2, all k >= 1)
bool passes_universal_base_filters(u64 c1_u, u64 c2_u, const BigInt& c3, const BigInt& B0, int base) {
    size_t v1 = static_cast<size_t>(__builtin_ctzll(c1_u));
    size_t v2 = static_cast<size_t>(__builtin_ctzll(c2_u));
    size_t v3 = c3.ctz();
    size_t M2 = std::max({v1, v2, v3});
    if (M2 > 0) {
        int cnt_max = (v1 == M2) + (v2 == M2) + (v3 == M2);
        if (cnt_max != 1) return false;
        if (M2 >= 2) {
            int cnt_prev = (v1 == M2 - 1) + (v2 == M2 - 1) + (v3 == M2 - 1);
            if (cnt_prev == 1) return false;
        }
    }
    BigInt c1 = BigInt::from_u64(c1_u), c2 = BigInt::from_u64(c2_u);
    BigInt L0 = BigInt::lcm(c1, BigInt::lcm(c2, c3));
    BigInt K0 = B0 / BigInt::gcd(B0, L0);
    if (BigInt::gcd(K0, BigInt::from_u64(static_cast<u64>(base))) != BigInt::one()) return false;
    return true;
}

void bounded_divisors_dfs(const FacVec& fac, const std::vector<BigInt>& suf,
                          size_t idx, const BigInt& cur, const BigInt& lo, const BigInt& hi,
                          std::vector<BigInt>& out) {
    if (cur > hi) return;
    if (cur * suf[idx] < lo) return;
    if (idx == fac.size()) {
        if (cur >= lo) out.push_back(cur);
        return;
    }
    const BigInt& p = fac[idx].first;
    int e = fac[idx].second;
    BigInt val = cur;
    for (int i = 0; i <= e; ++i) {
        if (val > hi) break;
        bounded_divisors_dfs(fac, suf, idx + 1, val, lo, hi, out);
        if (i < e) val = val * p;
    }
}

std::vector<BigInt> bounded_divisors(const FacVec& fac, const BigInt& lo, const BigInt& hi) {
    std::vector<BigInt> out;
    if (lo > hi) return out;
    std::vector<BigInt> suf(fac.size() + 1, BigInt::one());
    for (size_t i = fac.size(); i-- > 0;) {
        suf[i] = suf[i + 1] * BigInt::pow_u64(fac[i].first, static_cast<u64>(fac[i].second));
    }
    bounded_divisors_dfs(fac, suf, 0, BigInt::one(), lo, hi, out);
    return out;
}

std::vector<BigInt> all_divisors_from_fac(const FacVec& fac) {
    std::vector<BigInt> divs = {BigInt::one()};
    for (const auto& [p, e] : fac) {
        std::vector<BigInt> nxt;
        nxt.reserve(divs.size() * static_cast<size_t>(e + 1));
        BigInt pe = BigInt::one();
        for (int i = 0; i <= e; ++i) {
            for (const auto& d : divs) nxt.push_back(d * pe);
            if (i < e) pe = pe * p;
        }
        divs = std::move(nxt);
    }
    return divs;
}

struct BandSpec {
    u64 c1_lo, c1_hi, c2_lo, c2_hi;
    int e2_lo, e2_hi, e3_lo, e3_hi;
    bool L_div_B_only;
};

void gen_kscaled_configs_band(int base, const BandSpec& b, std::vector<Config>& out) {
    BigInt bb = BigInt::from_u64(static_cast<u64>(base));
    FacVec base_fac_v;
    factorize_exact(bb, base_fac_v);
    std::map<BigInt, int> base_fac(base_fac_v.begin(), base_fac_v.end());

    int max_exp = std::max(b.e2_hi, b.e3_hi) + 2;
    std::vector<BigInt> pb(static_cast<size_t>(max_exp + 1), BigInt::one());
    for (int i = 1; i <= max_exp; ++i) pb[i] = pb[i - 1] * bb;

    u64 c_max = std::max(b.c1_hi, b.c2_hi);
    std::vector<std::map<BigInt, int>> f_small(c_max + 1);
    for (u64 i = 2; i <= c_max; ++i) {
        FacVec fv;
        factorize_exact(BigInt::from_u64(i), fv);
        f_small[i].insert(fv.begin(), fv.end());
    }

    const BigInt one = BigInt::one();
    for (u64 c1 = b.c1_lo; c1 <= b.c1_hi; ++c1) {
        BigInt bc1 = BigInt::from_u64(c1);
        for (u64 c2 = b.c2_lo; c2 <= b.c2_hi; ++c2) {
            if (g_stop) return;
            BigInt bc2 = BigInt::from_u64(c2);
            u64 g12 = gcd_u64(c1, c2);
            BigInt L12 = BigInt::from_u64((c1 / g12) * c2);
            std::map<BigInt, int> f_L12 = f_small[c1];
            for (const auto& [p, e] : f_small[c2]) {
                auto& ref = f_L12[p];
                if (e > ref) ref = e;
            }
            for (int e2 = b.e2_lo; e2 <= b.e2_hi; ++e2) {
                BigInt k_lo2 = BigInt::div_ceil(pb[e2 - 1], bc2);
                BigInt k_hi2 = BigInt::div_floor(pb[e2] - one, bc2);
                if (k_lo2 > k_hi2) continue;
                BigInt Q0 = bc1 * pb[e2] + bc2;
                FacVec f_Q0_v;
                if (!factorize_exact(Q0, f_Q0_v)) continue;
                std::map<BigInt, int> f_Q0(f_Q0_v.begin(), f_Q0_v.end());

                for (int e3 = b.e3_lo; e3 <= b.e3_hi; ++e3) {
                    BigInt c3_lo = BigInt::div_ceil(pb[e3 - 1], k_hi2);
                    if (c3_lo < one) c3_lo = one;
                    BigInt c3_hi = BigInt::div_floor(pb[e3] - one, k_lo2);
                    if (c3_lo > c3_hi) continue;
                    std::map<BigInt, int> f_t;
                    if (b.L_div_B_only) {
                        f_t = f_Q0;
                        for (const auto& [p, ep] : base_fac) f_t[p] += ep * e3;
                    } else {
                        f_t = f_L12;
                        for (const auto& [p, e] : f_Q0) {
                            auto it = base_fac.find(p);
                            int ev = e + (it != base_fac.end() ? it->second * e3 : 0);
                            auto& ref = f_t[p];
                            if (ev > ref) ref = ev;
                        }
                        for (const auto& [p, ep] : base_fac) {
                            auto& ref = f_t[p];
                            if (ep * e3 > ref) ref = ep * e3;
                        }
                    }
                    FacVec fac_sorted(f_t.begin(), f_t.end());
                    for (const BigInt& c3 : bounded_divisors(fac_sorted, c3_lo, c3_hi)) {
                        if (g12 > 1 && BigInt::gcd(BigInt::from_u64(g12), c3) != one) continue;
                        if (c1 == 1 && c2 == 1 && c3 == one) continue;
                        BigInt k_lo = std::max(k_lo2, BigInt::div_ceil(pb[e3 - 1], c3));
                        BigInt k_hi = std::min(k_hi2, BigInt::div_floor(pb[e3] - one, c3));
                        if (k_lo > k_hi) continue;
                        BigInt B0 = Q0 * pb[e3] + c3;
                        if (b.L_div_B_only) {
                            BigInt L0 = BigInt::lcm(L12, c3);
                            if (!BigInt::mod_pos(B0, L0).is_zero()) continue;
                        }
                        if (!passes_universal_base_filters(c1, c2, c3, B0, base)) continue;
                        out.push_back({c1, c2, c3, e2, e3, k_lo, k_hi, B0});
                    }
                }
            }
        }
    }
}

void gen_direct_L_configs(int base, u64 L_lo, u64 L_hi, std::vector<Config>& out) {
    BigInt bb = BigInt::from_u64(static_cast<u64>(base));
    std::vector<BigInt> pb(20, BigInt::one());
    for (int i = 1; i < 20; ++i) pb[i] = pb[i - 1] * bb;
    const BigInt one = BigInt::one();

    for (u64 L = L_lo; L <= L_hi; ++L) {
        if (g_stop) return;
        BigInt bL = BigInt::from_u64(L);
        FacVec fv;
        factorize_exact(bL, fv);
        auto divs_big = all_divisors_from_fac(fv);
        std::vector<u64> divs;
        std::set<u64> div_set;
        std::vector<int> div_digits;
        divs.reserve(divs_big.size());
        div_digits.reserve(divs_big.size());
        for (const auto& db : divs_big) {
            u64 du = db.to_u64_abs();
            divs.push_back(du);
            div_set.insert(du);
            div_digits.push_back(num_digits_b(db, base));
        }
        int max_e3 = num_digits_b(bL, base);
        for (size_t i = 0; i < divs.size(); ++i) {
            u64 b1 = divs[i];
            for (size_t j = 0; j < divs.size(); ++j) {
                u64 b2 = divs[j];
                int e2 = div_digits[j];
                u64 g12 = gcd_u64(b1, b2);
                u64 L12 = (b1 / g12) * b2;
                BigInt Q = BigInt::from_u64(b1) * pb[e2] + BigInt::from_u64(b2);
                for (int e3 = 1; e3 <= max_e3; ++e3) {
                    u64 qp = BigInt::mod_u64_abs(Q * pb[e3], L);
                    u64 b3 = (qp == 0) ? L : (L - qp);
                    BigInt bb3 = BigInt::from_u64(b3);
                    if (bb3 < pb[e3 - 1] || bb3 >= pb[e3]) continue;
                    if (div_set.find(b3) == div_set.end()) continue;
                    u64 L123 = (L12 / gcd_u64(L12, b3)) * b3;
                    if (L123 != L) continue;
                    BigInt B = Q * pb[e3] + bb3;
                    if (!passes_universal_base_filters(b1, b2, bb3, B, base)) continue;
                    out.push_back({b1, b2, bb3, e2, e3, one, one, B});
                }
            }
        }
    }
}

enum class ShiftMode { Std, Ext, All12 };

std::vector<std::pair<int, int>> get_shifts(int e2, int e3, ShiftMode mode) {
    std::vector<std::pair<int, int>> out;
    if (mode == ShiftMode::Std || mode == ShiftMode::All12) {
        out.emplace_back(e2 + 1, e3);
        out.emplace_back(e2, e3 + 1);
        out.emplace_back(e2 + 1, e3 + 1);
        out.emplace_back(e2 + 2, e3);
        out.emplace_back(e2, e3 + 2);
        if (e3 >= 2) out.emplace_back(e2 + 2, e3 - 1);
        if (e2 >= 2) {
            out.emplace_back(e2 - 1, e3 + 1);
            out.emplace_back(e2 - 1, e3 + 2);
        }
    }
    if (mode == ShiftMode::Ext || mode == ShiftMode::All12) {
        out.emplace_back(e2 + 1, e3 + 2);
        out.emplace_back(e2 + 2, e3 + 1);
        out.emplace_back(e2 + 3, e3);
        out.emplace_back(e2, e3 + 3);
    }
    return out;
}

// ============================================================================
// 3-tier exact model sweeper (i64 -> i128 -> BigInt fallback)
// ============================================================================

struct IntInterval64 {
    bool has_lo = false;
    i64 lo_n = 0, lo_d = 1;
    bool has_hi = false;
    i64 hi_n = 0, hi_d = 1;
};

static void verify_candidate_pq(
    const Q3& Q1, const Q3& Q2, const Q3& Q3_,
    const BigInt& p, const BigInt& q,
    const BigInt& lo2, const BigInt& hi2, const BigInt& lo3, const BigInt& hi3,
    const Config& cfg, int d2, int d3, int base,
    std::vector<Hit>& hits
) {
    BigInt pp = p * p, pq = p * q, qq = q * q;
    BigInt v1 = Q1[0] * pp + Q1[1] * pq + Q1[2] * qq;
    if (v1 <= BigInt::zero()) return;
    BigInt v2 = Q2[0] * pp + Q2[1] * pq + Q2[2] * qq;
    if (v2 <= BigInt::zero()) return;
    BigInt v3 = Q3_[0] * pp + Q3_[1] * pq + Q3_[2] * qq;
    if (v3 <= BigInt::zero()) return;
    BigInt g = BigInt::gcd(v1, BigInt::gcd(v2, v3));
    BigInt u1 = v1 / g, u2 = v2 / g, u3 = v3 / g;
    if (u2 > hi2 || u3 > hi3) return;
    BigInt lam_lo = std::max(BigInt::div_ceil(lo2, u2), BigInt::div_ceil(lo3, u3));
    BigInt lam_hi = std::min(BigInt::div_floor(hi2, u2), BigInt::div_floor(hi3, u3));
    if (lam_lo > lam_hi) return;

    BigInt c1 = BigInt::from_u64(cfg.c1), c2 = BigInt::from_u64(cfg.c2);
    const BigInt one = BigInt::one();
    if (BigInt::gcd(u1, c1) != one || BigInt::gcd(u2, c2) != one || BigInt::gcd(u3, cfg.c3) != one) return;

    BigInt lam_cap = std::min(lam_hi, lam_lo + BigInt::from_u64(4096));
    for (BigInt lam = lam_lo; lam <= lam_cap; lam = lam + one) {
        if (BigInt::gcd(lam, c1) != one || BigInt::gcd(lam, c2) != one || BigInt::gcd(lam, cfg.c3) != one) continue;
        BigInt a1 = lam * u1, a2 = lam * u2, a3 = lam * u3;
        BigInt k_cap = std::min(cfg.k_hi, cfg.k_lo + BigInt::from_u64(100000));
        for (BigInt k = cfg.k_lo; k <= k_cap; k = k + one) {
            if (BigInt::gcd(k, a1) == one && BigInt::gcd(k, a2) == one && BigInt::gcd(k, a3) == one) {
                BigInt b1 = k * c1, b2 = k * c2, b3 = k * cfg.c3;
                if (verify_exact_solution(a1, a2, a3, b1, b2, b3, base)) {
                    hits.push_back({a1, a2, a3, b1, b2, b3, d2 - cfg.e2, d3 - cfg.e3, base});
                    return;
                }
            }
        }
    }
}

bool pack_intervals_64(const std::vector<RatInterval>& ivs, std::vector<IntInterval64>& out) {
    static constexpr i64 LIM62 = (1LL << 62);
    BigInt bLim = BigInt::from_i64(LIM62);
    BigInt S50 = BigInt::shl_bits(BigInt::one(), 50);
    i64 S50_i = (1LL << 50);
    out.clear();
    out.reserve(ivs.size());
    for (const auto& iv : ivs) {
        IntInterval64 o;
        if (iv.has_lo) {
            o.has_lo = true;
            if (iv.lo_n.abs() <= bLim && iv.lo_d <= bLim) {
                o.lo_n = iv.lo_n.to_i64();
                o.lo_d = iv.lo_d.to_i64();
            } else {
                BigInt n_sc = BigInt::div_floor(iv.lo_n * S50, iv.lo_d);
                if (n_sc.abs() > bLim) return false;
                o.lo_n = n_sc.to_i64();
                o.lo_d = S50_i;
            }
        }
        if (iv.has_hi) {
            o.has_hi = true;
            if (iv.hi_n.abs() <= bLim && iv.hi_d <= bLim) {
                o.hi_n = iv.hi_n.to_i64();
                o.hi_d = iv.hi_d.to_i64();
            } else {
                BigInt n_sc = BigInt::div_ceil(iv.hi_n * S50, iv.hi_d);
                if (n_sc.abs() > bLim) return false;
                o.hi_n = n_sc.to_i64();
                o.hi_d = S50_i;
            }
        }
        out.push_back(o);
    }
    return true;
}

u64 sweep_model_exact(
    const Model4& m, const Config& cfg, int d2, int d3, int base,
    i64 min_q, i64 max_q, std::vector<Hit>& hits
) {
    const Q3& Q1 = m[0];
    const Q3& Q2 = m[1];
    const Q3& Q3_ = m[2];
    const Q3& Qk = m[3];

    auto ivs = exact_valid_t_intervals(Q1, Q2, Q3_, d2, d3, base);
    if (ivs.empty()) return 0;

    BigInt bb = BigInt::from_u64(static_cast<u64>(base));
    BigInt lo2 = BigInt::pow_u64(bb, static_cast<u64>(d2 - 1));
    BigInt hi2 = BigInt::pow_u64(bb, static_cast<u64>(d2)) - BigInt::one();
    BigInt lo3 = BigInt::pow_u64(bb, static_cast<u64>(d3 - 1));
    BigInt hi3 = BigInt::pow_u64(bb, static_cast<u64>(d3)) - BigInt::one();

    i64 aspect = 1;
    if (Qk[0].is_pos() && Qk[2] > Qk[0]) {
        BigInt ar = BigInt::isqrt(Qk[2] / Qk[0]) + BigInt::one();
        aspect = ar.fits_i64() ? std::max<i64>(1, ar.to_i64()) : 64;
    }
    i64 max_p_finite = max_q * std::min<i64>(aspect, 64);
    i64 max_p_inf = max_q * std::min<i64>(aspect, 8);
    i64 max_pq = std::max(max_p_finite, max_q);

    u64 pts = 0;
    if (min_q == 0) {
        ++pts;
        verify_candidate_pq(Q1, Q2, Q3_, BigInt::one(), BigInt::zero(), lo2, hi2, lo3, hi3, cfg, d2, d3, base, hits);
    }

    BigInt max_c = BigInt::zero();
    for (int k = 0; k < 3; ++k)
        for (int j = 0; j < 3; ++j) {
            BigInt av = m[k][j].abs();
            if (av > max_c) max_c = std::move(av);
        }

    // Check overflow guards for Tier 1 (i64) and Tier 2 (i128)
    BigInt mp1 = BigInt::from_i64(max_pq + 1);
    BigInt bound_val = max_c * mp1 * mp1;
    bool fits_hi_62 = (hi2 <= BigInt::from_u64(1ULL << 62)) && (hi3 <= BigInt::from_u64(1ULL << 62));
    bool fits_hi_63 = (hi2 <= BigInt::from_u64((1ULL << 63) - 1)) && (hi3 <= BigInt::from_u64((1ULL << 63) - 1));
    bool use_t1 = fits_hi_62 && (bound_val < BigInt::shl_bits(BigInt::one(), 59));
    bool use_t2 = !use_t1 && fits_hi_63 && (bound_val < BigInt::shl_bits(BigInt::one(), 121));

    std::vector<IntInterval64> iv64;
    bool iv_ok = (use_t1 || use_t2) && pack_intervals_64(ivs, iv64);

    if (use_t1 && iv_ok) {
        const i64 a1 = Q1[0].to_i64(), b1 = Q1[1].to_i64(), c1 = Q1[2].to_i64();
        const i64 a2 = Q2[0].to_i64(), b2 = Q2[1].to_i64(), c2 = Q2[2].to_i64();
        const i64 a3 = Q3_[0].to_i64(), b3 = Q3_[1].to_i64(), c3 = Q3_[2].to_i64();
        const i64 dd1 = 2 * a1, dd2 = 2 * a2, dd3 = 2 * a3;
        const u64 lo2_u = lo2.to_u64_abs(), hi2_u = hi2.to_u64_abs();
        const u64 lo3_u = lo3.to_u64_abs(), hi3_u = hi3.to_u64_abs();

        for (i64 q = std::max<i64>(1, min_q + 1); q <= max_q; ++q) {
            const u64 uq = static_cast<u64>(q);
            const i64 qq = q * q;
            for (const auto& iv : iv64) {
                i64 p_lo = iv.has_lo ? ceil_div_i128_i64(static_cast<i128>(iv.lo_n) * q, iv.lo_d, -max_p_finite, max_p_finite) : -max_p_inf;
                i64 p_hi = iv.has_hi ? floor_div_i128_i64(static_cast<i128>(iv.hi_n) * q, iv.hi_d, -max_p_finite, max_p_finite) : max_p_inf;
                if (p_lo < -max_p_finite) p_lo = -max_p_finite;
                if (p_hi > max_p_finite) p_hi = max_p_finite;
                if (p_lo > p_hi) continue;

                i64 v1 = a1 * p_lo * p_lo + b1 * p_lo * q + c1 * qq;
                i64 dv1 = dd1 * p_lo + a1 + b1 * q;
                i64 v2 = a2 * p_lo * p_lo + b2 * p_lo * q + c2 * qq;
                i64 dv2 = dd2 * p_lo + a2 + b2 * q;
                i64 v3 = a3 * p_lo * p_lo + b3 * p_lo * q + c3 * qq;
                i64 dv3 = dd3 * p_lo + a3 + b3 * q;

                for (i64 p = p_lo; p <= p_hi; ++p) {
                    if (v1 > 0 && v2 > 0 && v3 > 0) {
                        u64 ap = (p >= 0) ? static_cast<u64>(p) : static_cast<u64>(-p);
                        if (gcd_u64(ap, uq) == 1ULL) {
                            ++pts;
                            u64 uv1 = static_cast<u64>(v1), uv2 = static_cast<u64>(v2), uv3 = static_cast<u64>(v3);
                            u64 g = gcd_u64(uv1, gcd_u64(uv2, uv3));
                            u64 u2 = uv2 / g;
                            if (u2 <= hi2_u) {
                                u64 u3 = uv3 / g;
                                if (u3 <= hi3_u) {
                                    u64 l1 = (lo2_u + u2 - 1ULL) / u2;
                                    u64 l2 = (lo3_u + u3 - 1ULL) / u3;
                                    u64 l_lo = (l1 > l2) ? l1 : l2;
                                    u64 h1 = hi2_u / u2;
                                    u64 h2 = hi3_u / u3;
                                    u64 l_hi = (h1 < h2) ? h1 : h2;
                                    if (l_lo <= l_hi) {
                                        verify_candidate_pq(Q1, Q2, Q3_, BigInt::from_i64(p), BigInt::from_i64(q),
                                                            lo2, hi2, lo3, hi3, cfg, d2, d3, base, hits);
                                    }
                                }
                            }
                        }
                    }
                    v1 += dv1; dv1 += dd1;
                    v2 += dv2; dv2 += dd2;
                    v3 += dv3; dv3 += dd3;
                }
            }
        }
        return pts;
    }

    if (use_t2 && iv_ok) {
        const i128 a1 = Q1[0].to_i128(), b1 = Q1[1].to_i128(), c1 = Q1[2].to_i128();
        const i128 a2 = Q2[0].to_i128(), b2 = Q2[1].to_i128(), c2 = Q2[2].to_i128();
        const i128 a3 = Q3_[0].to_i128(), b3 = Q3_[1].to_i128(), c3 = Q3_[2].to_i128();
        const i128 dd1 = 2 * a1, dd2 = 2 * a2, dd3 = 2 * a3;
        const u64 lo2_u = lo2.to_u64_abs(), hi2_u = hi2.to_u64_abs();
        const u64 lo3_u = lo3.to_u64_abs(), hi3_u = hi3.to_u64_abs();

        for (i64 q = std::max<i64>(1, min_q + 1); q <= max_q; ++q) {
            const u64 uq = static_cast<u64>(q);
            const i128 q128 = static_cast<i128>(q);
            const i128 qq = q128 * q128;
            for (const auto& iv : iv64) {
                i64 p_lo = iv.has_lo ? ceil_div_i128_i64(static_cast<i128>(iv.lo_n) * q128, iv.lo_d, -max_p_finite, max_p_finite) : -max_p_inf;
                i64 p_hi = iv.has_hi ? floor_div_i128_i64(static_cast<i128>(iv.hi_n) * q128, iv.hi_d, -max_p_finite, max_p_finite) : max_p_inf;
                if (p_lo < -max_p_finite) p_lo = -max_p_finite;
                if (p_hi > max_p_finite) p_hi = max_p_finite;
                if (p_lo > p_hi) continue;

                const i128 p128 = static_cast<i128>(p_lo);
                i128 v1 = a1 * p128 * p128 + b1 * p128 * q128 + c1 * qq;
                i128 dv1 = dd1 * p128 + a1 + b1 * q128;
                i128 v2 = a2 * p128 * p128 + b2 * p128 * q128 + c2 * qq;
                i128 dv2 = dd2 * p128 + a2 + b2 * q128;
                i128 v3 = a3 * p128 * p128 + b3 * p128 * q128 + c3 * qq;
                i128 dv3 = dd3 * p128 + a3 + b3 * q128;

                for (i64 p = p_lo; p <= p_hi; ++p) {
                    if (v1 > 0 && v2 > 0 && v3 > 0) {
                        u64 ap = (p >= 0) ? static_cast<u64>(p) : static_cast<u64>(-p);
                        if (gcd_u64(ap, uq) == 1ULL) {
                            ++pts;
                            u128 uv1 = static_cast<u128>(v1), uv2 = static_cast<u128>(v2), uv3 = static_cast<u128>(v3);
                            u128 g = gcd_u128(uv1, gcd_u128(uv2, uv3));
                            if (((g >> 64) == 0) && (uv2 > static_cast<u128>(hi2_u) * g || uv3 > static_cast<u128>(hi3_u) * g)) {
                                // Fast skip without u128 division
                            } else {
                                u128 u2 = uv2 / g;
                                if (u2 <= static_cast<u128>(hi2_u)) {
                                    u128 u3 = uv3 / g;
                                    if (u3 <= static_cast<u128>(hi3_u)) {
                                        u64 u2_64 = static_cast<u64>(u2), u3_64 = static_cast<u64>(u3);
                                        u64 l1 = (lo2_u + u2_64 - 1ULL) / u2_64;
                                        u64 l2 = (lo3_u + u3_64 - 1ULL) / u3_64;
                                        u64 l_lo = (l1 > l2) ? l1 : l2;
                                        u64 h1 = hi2_u / u2_64;
                                        u64 h2 = hi3_u / u3_64;
                                        u64 l_hi = (h1 < h2) ? h1 : h2;
                                        if (l_lo <= l_hi) {
                                            verify_candidate_pq(Q1, Q2, Q3_, BigInt::from_i64(p), BigInt::from_i64(q),
                                                                lo2, hi2, lo3, hi3, cfg, d2, d3, base, hits);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    v1 += dv1; dv1 += dd1;
                    v2 += dv2; dv2 += dd2;
                    v3 += dv3; dv3 += dd3;
                }
            }
        }
        return pts;
    }

    // Tier 3: arbitrary-precision BigInt exact fallback
    BigInt b_mpf = BigInt::from_i64(max_p_finite);
    BigInt b_nmpf = -b_mpf;
    for (i64 q = std::max<i64>(1, min_q + 1); q <= max_q; ++q) {
        BigInt bq = BigInt::from_i64(q);
        u64 uq = static_cast<u64>(q);
        for (const auto& iv : ivs) {
            BigInt plo_b = iv.has_lo ? BigInt::div_ceil(iv.lo_n * bq, iv.lo_d) : BigInt::from_i64(-max_p_inf);
            BigInt phi_b = iv.has_hi ? BigInt::div_floor(iv.hi_n * bq, iv.hi_d) : BigInt::from_i64(max_p_inf);
            if (plo_b < b_nmpf) plo_b = b_nmpf;
            if (phi_b > b_mpf) phi_b = b_mpf;
            if (plo_b > phi_b) continue;
            i64 p_lo = plo_b.to_i64(), p_hi = phi_b.to_i64();
            for (i64 p = p_lo; p <= p_hi; ++p) {
                u64 ap = (p >= 0) ? static_cast<u64>(p) : static_cast<u64>(-p);
                if (gcd_u64(ap, uq) != 1ULL) continue;
                ++pts;
                verify_candidate_pq(Q1, Q2, Q3_, BigInt::from_i64(p), bq, lo2, hi2, lo3, hi3, cfg, d2, d3, base, hits);
            }
        }
    }
    return pts;
}

struct SweepResult {
    u64 sol = 0;
    u64 pts = 0;
    u64 skipped_factor = 0;
    bool stopped = false;
    std::vector<Hit> hits;
};

SweepResult sweep_config(const Config& cfg, int base, i64 min_q, i64 max_q, int max_models, ShiftMode smode) {
    SweepResult sr;
    BigInt bb = BigInt::from_u64(static_cast<u64>(base));
    for (auto [d2, d3] : get_shifts(cfg.e2, cfg.e3, smode)) {
        if (g_stop) { sr.stopped = true; return sr; }
        BigInt w2 = BigInt::pow_u64(bb, static_cast<u64>(d3));
        BigInt w1 = w2 * BigInt::pow_u64(bb, static_cast<u64>(d2));
        BigInt X = BigInt::from_u64(cfg.c1) * w1;
        BigInt Y = BigInt::from_u64(cfg.c2) * w2;
        BigInt diff = X * X + Y * Y + cfg.c3 * cfg.c3 - cfg.B0 * cfg.B0;
        if (diff <= BigInt::zero()) continue;
        size_t z = diff.ctz();
        BigInt t = BigInt::shr_bits(diff, z);
        if ((t.d[0] & 3U) == 3U) continue;

        std::vector<Model4> models;
        int rc = get_all_genus_models(cfg.c1, cfg.c2, cfg.c3, cfg.B0, d2, d3, base, max_models, models);
        if (rc == -2) { sr.stopped = true; return sr; }
        if (rc == -1) { ++sr.skipped_factor; continue; }
        if (models.empty()) continue;

        ++sr.sol;
        for (const auto& m : models) {
            if (g_stop) { sr.stopped = true; return sr; }
            sr.pts += sweep_model_exact(m, cfg, d2, d3, base, min_q, max_q, sr.hits);
        }
    }
    return sr;
}

// ============================================================================
// Deterministic, non-overlapping endless schedules for Base 17 and Base 20
// ============================================================================

struct Slice {
    std::string key;
    bool is_direct = false;
    std::vector<BandSpec> bands;
    u64 L_lo = 0, L_hi = 0;
    i64 min_q = 0, max_q = 25;
    int max_models = 1024;
    ShiftMode shift_mode = ShiftMode::Std;
};

// Base 17:
//   Prior local runs completed R1 (L<=20k), R2 (L<=35k), and Targeted 59/68 slices.
//   Round 0 finishes the EXACT 9 remaining slices of Base-17 Targeted (T6B max=17..34).
//   Round R >= 1 expands endlessly with ZERO overlap across rounds!
std::vector<Slice> build_base17_round(int R) {
    std::vector<Slice> s;
    if (R == 0) {
        for (u64 m_lo = 17; m_lo <= 34; m_lo += 2) {
            u64 m_hi = std::min<u64>(m_lo + 1, 34);
            Slice sl;
            sl.key = "R0-T6B-asym-nonLB-min=1..6-max=" + std::to_string(m_lo) + ".." + std::to_string(m_hi) + "-e3=4-q25";
            sl.bands = {
                {1, 6, m_lo, m_hi, 1, 3, 4, 4, false},
                {m_lo, m_hi, 1, 6, 1, 3, 4, 4, false},
            };
            sl.min_q = 0; sl.max_q = 25; sl.max_models = 512; sl.shift_mode = ShiftMode::Std;
            s.push_back(std::move(sl));
        }
        return s;
    }

    // (a) c1=17 / c2=17 deep e3 = 6 + R (L|B, all 12 shifts)
    {
        int e3 = 6 + R;
        u64 o_hi = 20 + static_cast<u64>(R) * 8;
        i64 mq = 80 + std::min<i64>(R * 20, 200);
        for (u64 lo = 1; lo <= o_hi; lo += 6) {
            u64 hi = std::min(lo + 5, o_hi);
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-c17-LdivB-other=" + std::to_string(lo) + ".." + std::to_string(hi)
                   + "-e3=" + std::to_string(e3) + "-q" + std::to_string(mq) + "-all12";
            sl.bands = {
                {17, 17, lo, hi, 1, 4, e3, e3, true},
                {lo, hi, 17, 17, 1, 4, e3, e3, true},
            };
            sl.max_q = mq; sl.max_models = 2048; sl.shift_mode = ShiftMode::All12;
            s.push_back(std::move(sl));
        }
    }

    // (b) Expanding L|B ring outside previous max (34 -> 50 -> 66 -> ...) + asymmetric tail
    {
        u64 prev_box = 34 + static_cast<u64>(R - 1) * 12;
        u64 cur_box = prev_box + 12;
        for (u64 c1 = 1; c1 <= cur_box; c1 += 4) {
            u64 c1_hi = std::min(c1 + 3, cur_box);
            u64 c2_lo = (c1_hi <= prev_box) ? (prev_box + 1) : 1;
            if (c2_lo > cur_box) continue;
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-LdivB-ring-c1=" + std::to_string(c1) + ".." + std::to_string(c1_hi)
                   + "-c2=" + std::to_string(c2_lo) + ".." + std::to_string(cur_box) + "-e3=1..4-q100-all12";
            sl.bands = {{c1, c1_hi, c2_lo, cur_box, 1, 3, 1, 4, true}};
            sl.max_q = 100; sl.max_models = 2048; sl.shift_mode = ShiftMode::All12;
            s.push_back(std::move(sl));
        }
        u64 a_lo = 69 + static_cast<u64>(R - 1) * 16;
        u64 a_hi = a_lo + 15;
        for (u64 lo = a_lo; lo <= a_hi; lo += 8) {
            u64 hi = std::min(lo + 7, a_hi);
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-asym-LdivB-min=1..6-max=" + std::to_string(lo) + ".." + std::to_string(hi) + "-e3=1..4-q100-all12";
            sl.bands = {
                {1, 6, lo, hi, 1, 3, 1, 4, true},
                {lo, hi, 1, 6, 1, 3, 1, 4, true},
            };
            sl.max_q = 100; sl.max_models = 2048; sl.shift_mode = ShiftMode::All12;
            s.push_back(std::move(sl));
        }
    }

    // (c) Expanding non-L|B ring outside 24 (plus e3 = 3 + R for small c <= 12)
    {
        u64 prev_nb = 24 + static_cast<u64>(R - 1) * 8;
        u64 cur_nb = prev_nb + 8;
        for (u64 c1 = 1; c1 <= cur_nb; c1 += 2) {
            u64 c1_hi = std::min(c1 + 1, cur_nb);
            u64 c2_lo = (c1_hi <= prev_nb) ? (prev_nb + 1) : 1;
            if (c2_lo > cur_nb) continue;
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-nonLB-ring-c1=" + std::to_string(c1) + ".." + std::to_string(c1_hi)
                   + "-c2=" + std::to_string(c2_lo) + ".." + std::to_string(cur_nb) + "-e3=1..3-q30";
            sl.bands = {{c1, c1_hi, c2_lo, cur_nb, 1, 3, 1, 3, false}};
            sl.max_q = 30; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
            s.push_back(std::move(sl));
        }
        int e3_nb = 3 + R;
        if (e3_nb <= 10) {
            for (u64 c1 = 1; c1 <= 12; c1 += 2) {
                Slice sl;
                sl.key = "R" + std::to_string(R) + "-nonLB-deep-c1=" + std::to_string(c1) + ".." + std::to_string(c1 + 1)
                       + "-c2=1..12-e3=" + std::to_string(e3_nb) + "-q25";
                sl.bands = {{c1, c1 + 1, 1, 12, 1, 3, e3_nb, e3_nb, false}};
                sl.max_q = 25; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
                s.push_back(std::move(sl));
            }
        }
    }

    // (d) Zero-overlap deep-q upgrade on core c1,c2 <= 17 (e3 = 1..5, L|B, all12)
    {
        i64 q_lo = 150 + static_cast<i64>(R - 1) * 100;
        i64 q_hi = q_lo + 100;
        for (u64 c1 = 1; c1 <= 17; c1 += 3) {
            u64 c1_hi = std::min<u64>(c1 + 2, 17);
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-deepq-c1=" + std::to_string(c1) + ".." + std::to_string(c1_hi)
                   + "-c2=1..17-e3=1..5-q" + std::to_string(q_lo + 1) + ".." + std::to_string(q_hi) + "-all12";
            sl.bands = {{c1, c1_hi, 1, 17, 1, 3, 1, 5, true}};
            sl.min_q = q_lo; sl.max_q = q_hi; sl.max_models = 2048; sl.shift_mode = ShiftMode::All12;
            s.push_back(std::move(sl));
        }
    }

    // (e) Direct-L continuation right after L = 35,000 (+10,000 per round, 250-wide slices)
    {
        u64 base_L = 35000 + static_cast<u64>(R - 1) * 10000;
        i64 mq = 25 + std::min<i64>(R * 2, 30);
        for (u64 lo = base_L + 1; lo <= base_L + 10000; lo += 250) {
            u64 hi = std::min(lo + 249, base_L + 10000);
            Slice sl;
            sl.is_direct = true;
            sl.key = "R" + std::to_string(R) + "-DirectL=" + std::to_string(lo) + ".." + std::to_string(hi) + "-q" + std::to_string(mq);
            sl.L_lo = lo; sl.L_hi = hi; sl.max_q = mq; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
            s.push_back(std::move(sl));
        }
    }

    return s;
}

// Base 20:
//   Prior local runs completed R1..R4 (L<=75k, e3<=8 for <=8, e3=7 for <=16,
//   c1,c2<=42 for e3=1..4 L|B, e3=5 q=200 for <=10, non-L|B <=12 e3=1..4 & <=6 e3=5 & <=4 e3=7).
//   Round R >= 1 expands endlessly with ZERO overlap!
std::vector<Slice> build_base20_round(int R) {
    std::vector<Slice> s;

    // (a) Ultra-deep zero-padding e3 = 8 + R (c1,c2 <= 12, e2=1..4, L|B, all12)
    {
        int e3 = 8 + R;
        for (u64 c1 = 1; c1 <= 12; ++c1) {
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-e3=" + std::to_string(e3) + "-c1=" + std::to_string(c1) + "-c2=1..12-e2=1..4-q30-all12";
            sl.bands = {{c1, c1, 1, 12, 1, 4, e3, e3, true}};
            sl.max_q = 30; sl.max_models = 1024; sl.shift_mode = ShiftMode::All12;
            s.push_back(std::move(sl));
        }
    }

    // (b) Expanding e3 = 7 ring outside 16, and e3 = 6 ring outside 12
    {
        u64 p7 = 16 + static_cast<u64>(R - 1) * 6;
        u64 c7 = p7 + 6;
        for (u64 c1 = 1; c1 <= c7; c1 += 2) {
            u64 c1_hi = std::min(c1 + 1, c7);
            u64 c2_lo = (c1_hi <= p7) ? (p7 + 1) : 1;
            if (c2_lo > c7) continue;
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-e3=7-ring-c1=" + std::to_string(c1) + ".." + std::to_string(c1_hi)
                   + "-c2=" + std::to_string(c2_lo) + ".." + std::to_string(c7) + "-q25";
            sl.bands = {{c1, c1_hi, c2_lo, c7, 1, 4, 7, 7, true}};
            sl.max_q = 25; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
            s.push_back(std::move(sl));
        }
        u64 p6 = 12 + static_cast<u64>(R - 1) * 8;
        u64 c6 = p6 + 8;
        for (u64 c1 = 1; c1 <= c6; c1 += 2) {
            u64 c1_hi = std::min(c1 + 1, c6);
            u64 c2_lo = (c1_hi <= p6) ? (p6 + 1) : 1;
            if (c2_lo > c6) continue;
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-e3=6-ring-c1=" + std::to_string(c1) + ".." + std::to_string(c1_hi)
                   + "-c2=" + std::to_string(c2_lo) + ".." + std::to_string(c6) + "-q30";
            sl.bands = {{c1, c1_hi, c2_lo, c6, 1, 4, 6, 6, true}};
            sl.max_q = 30; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
            s.push_back(std::move(sl));
        }
    }

    // (c) Wider L|B box ring outside 42 (+12 per round, e2=1..3, e3=1..4)
    {
        u64 pb = 42 + static_cast<u64>(R - 1) * 12;
        u64 cb = pb + 12;
        for (u64 c1 = 1; c1 <= cb; c1 += 4) {
            u64 c1_hi = std::min(c1 + 3, cb);
            u64 c2_lo = (c1_hi <= pb) ? (pb + 1) : 1;
            if (c2_lo > cb) continue;
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-LdivB-wide-c1=" + std::to_string(c1) + ".." + std::to_string(c1_hi)
                   + "-c2=" + std::to_string(c2_lo) + ".." + std::to_string(cb) + "-e3=1..4-q25";
            sl.bands = {{c1, c1_hi, c2_lo, cb, 1, 3, 1, 4, true}};
            sl.max_q = 25; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
            s.push_back(std::move(sl));
        }
    }

    // (d) Expanded non-L|B ring outside 12 (e3=1..4) + deep non-L|B e3 = 7 + R (1..6)
    {
        u64 pn = 12 + static_cast<u64>(R - 1) * 6;
        u64 cn = pn + 6;
        for (u64 c1 = 1; c1 <= cn; c1 += 2) {
            u64 c1_hi = std::min(c1 + 1, cn);
            u64 c2_lo = (c1_hi <= pn) ? (pn + 1) : 1;
            if (c2_lo > cn) continue;
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-nonLB-ring-c1=" + std::to_string(c1) + ".." + std::to_string(c1_hi)
                   + "-c2=" + std::to_string(c2_lo) + ".." + std::to_string(cn) + "-e3=1..4-q25";
            sl.bands = {{c1, c1_hi, c2_lo, cn, 1, 3, 1, 4, false}};
            sl.max_q = 25; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
            s.push_back(std::move(sl));
        }
        int e3n = 7 + R;
        if (e3n <= 12) {
            for (u64 c1 = 1; c1 <= 6; ++c1) {
                Slice sl;
                sl.key = "R" + std::to_string(R) + "-nonLB-deep-c1=" + std::to_string(c1)
                       + "-c2=1..6-e3=" + std::to_string(e3n) + "-q20";
                sl.bands = {{c1, c1, 1, 6, 1, 3, e3n, e3n, false}};
                sl.max_q = 20; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
                s.push_back(std::move(sl));
            }
        }
    }

    // (e) Zero-overlap deep-q upgrade on core c1,c2 <= 10 (e3=5, L|B, all12)
    {
        i64 q_lo = 200 + static_cast<i64>(R - 1) * 150;
        i64 q_hi = q_lo + 150;
        for (u64 c1 = 1; c1 <= 10; c1 += 2) {
            Slice sl;
            sl.key = "R" + std::to_string(R) + "-deepq-c1=" + std::to_string(c1) + ".." + std::to_string(c1 + 1)
                   + "-c2=1..10-e3=5-q" + std::to_string(q_lo + 1) + ".." + std::to_string(q_hi) + "-all12";
            sl.bands = {{c1, c1 + 1, 1, 10, 1, 3, 5, 5, true}};
            sl.min_q = q_lo; sl.max_q = q_hi; sl.max_models = 2048; sl.shift_mode = ShiftMode::All12;
            s.push_back(std::move(sl));
        }
    }

    // (f) Direct-L continuation right after L = 75,000 (+15,000 per round, 250-wide slices)
    {
        u64 base_L = 75000 + static_cast<u64>(R - 1) * 15000;
        i64 mq = 25 + std::min<i64>(R * 2, 25);
        for (u64 lo = base_L + 1; lo <= base_L + 15000; lo += 250) {
            u64 hi = std::min(lo + 249, base_L + 15000);
            Slice sl;
            sl.is_direct = true;
            sl.key = "R" + std::to_string(R) + "-DirectL=" + std::to_string(lo) + ".." + std::to_string(hi) + "-q" + std::to_string(mq);
            sl.L_lo = lo; sl.L_hi = hi; sl.max_q = mq; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
            s.push_back(std::move(sl));
        }
    }

    return s;
}

std::vector<Slice> build_generic_round(int base, int R) {
    if (base == 17) return build_base17_round(R);
    if (base == 20) return build_base20_round(R);
    std::vector<Slice> s;
    u64 prev = static_cast<u64>(R - 1) * 12;
    u64 cur = prev + 12;
    for (u64 c1 = 1; c1 <= cur; c1 += 4) {
        u64 c1_hi = std::min(c1 + 3, cur);
        u64 c2_lo = (c1_hi <= prev) ? (prev + 1) : 1;
        if (c2_lo > cur) continue;
        Slice sl;
        sl.key = "R" + std::to_string(R) + "-LdivB-c1=" + std::to_string(c1) + ".." + std::to_string(c1_hi)
               + "-c2=" + std::to_string(c2_lo) + ".." + std::to_string(cur) + "-e3=1..5-q40-all12";
        sl.bands = {{c1, c1_hi, c2_lo, cur, 1, 3, 1, 5, true}};
        sl.max_q = 40; sl.max_models = 1024; sl.shift_mode = ShiftMode::All12;
        s.push_back(std::move(sl));
    }
    u64 base_L = static_cast<u64>(R - 1) * 10000;
    for (u64 lo = base_L + 1; lo <= base_L + 10000; lo += 250) {
        u64 hi = std::min(lo + 249, base_L + 10000);
        Slice sl;
        sl.is_direct = true;
        sl.key = "R" + std::to_string(R) + "-DirectL=" + std::to_string(lo) + ".." + std::to_string(hi) + "-q25";
        sl.L_lo = lo; sl.L_hi = hi; sl.max_q = 25; sl.max_models = 1024; sl.shift_mode = ShiftMode::Std;
        s.push_back(std::move(sl));
    }
    return s;
}

// ============================================================================
// Self-test (BigInt + known multi-base coprime seed recovery)
// ============================================================================

bool run_selftest() {
    auto must = [](bool cond, const std::string& msg) {
        if (!cond) {
            std::cerr << "SELFTEST FAILED: " << msg << "\n";
            std::exit(1);
        }
    };

    // 1. BigInt Knuth D / isqrt / egcd / powmod tests
    {
        BigInt a = BigInt::from_string("12345678901234567890123456789012345678901234567890");
        BigInt b = BigInt::from_string("987654321098765432109876543");
        BigInt q, r;
        BigInt::divmod_abs(a, b, q, r);
        must(q * b + r == a && r >= BigInt::zero() && r < b, "BigInt divmod_abs");
        BigInt neg_a = -a;
        must(BigInt::div_floor(neg_a, b) * b <= neg_a && (BigInt::div_floor(neg_a, b) + BigInt::one()) * b > neg_a, "BigInt div_floor");
        must(BigInt::div_ceil(neg_a, b) * b >= neg_a && (BigInt::div_ceil(neg_a, b) - BigInt::one()) * b < neg_a, "BigInt div_ceil");
        BigInt sq = BigInt::isqrt(a);
        must(sq * sq <= a && (sq + BigInt::one()) * (sq + BigInt::one()) > a, "BigInt isqrt");
        auto [g, x, y] = BigInt::egcd(-a, b);
        must(g == BigInt::gcd(a, b) && (-a) * x + b * y == g, "BigInt egcd");
    }

    // 2. Recover historic breakthrough seeds through the FULL 2-genus C++ pipeline!
    struct SeedCase {
        const char* label;
        int base;
        BandSpec band;
        u64 target_c3;
        int ds2, ds3;
        i64 max_q;
        int max_models;
    };
    const SeedCase cases[] = {
        {"Base-8 k-scaled (6,1,896) L|B (1,1)",   8,  {6, 6, 1, 1, 3, 3, 6, 6, true},    896, 1, 1, 10, 1024},
        {"Base-12 (9,1,6) L|B (0,1)",            12,  {9, 9, 1, 1, 1, 1, 1, 1, true},      6, 0, 1, 10,  256},
        {"Base-13 (3,13,338) L|B (0,1)",         13,  {3, 3, 13, 13, 2, 2, 3, 3, true},  338, 0, 1, 10,  512},
        {"Base-13 (15,1,65) non-L|B (1,0)",      13,  {15, 15, 1, 1, 1, 1, 3, 3, false},  65, 1, 0, 10,  512},
        {"Base-15 (1,35,300) L|B (1,0)",         15,  {1, 1, 35, 35, 2, 2, 3, 3, true},  300, 1, 0, 10,  512},
        {"Base-16 (6,7,32) asym L|B (1,0)",      16,  {6, 6, 7, 7, 2, 2, 3, 3, true},     32, 1, 0, 10,  512},
        {"Base-18 (5,1,180) DD non-L|B (0,1)",   18,  {5, 5, 1, 1, 1, 1, 3, 3, false},   180, 0, 1, 10,  512},
    };

    for (const auto& sc : cases) {
        std::vector<Config> cfgs;
        gen_kscaled_configs_band(sc.base, sc.band, cfgs);
        BigInt tc3 = BigInt::from_u64(sc.target_c3);
        const Config* found = nullptr;
        for (const auto& c : cfgs) {
            if (c.c3 == tc3) { found = &c; break; }
        }
        must(found != nullptr, std::string(sc.label) + " seed not generated");
        int d2 = found->e2 + sc.ds2;
        int d3 = found->e3 + sc.ds3;
        std::vector<Model4> models;
        int rc = get_all_genus_models(found->c1, found->c2, found->c3, found->B0, d2, d3, sc.base, sc.max_models, models);
        must(rc == 1 && !models.empty(), std::string(sc.label) + " genus models empty");
        std::vector<Hit> hits;
        u64 pts = 0;
        for (const auto& m : models) {
            pts += sweep_model_exact(m, *found, d2, d3, sc.base, 0, sc.max_q, hits);
        }
        must(!hits.empty(), std::string(sc.label) + " yielded 0 verified hits");
        std::cout << "[" << now_iso() << "] SELF-TEST OK: " << sc.label
                  << " -> " << hits.size() << " hit(s), " << models.size() << " model(s), "
                  << pts << " pts | ex: a=(" << hits[0].a1.to_string() << "," << hits[0].a2.to_string() << "," << hits[0].a3.to_string()
                  << ") b=(" << hits[0].b1.to_string() << "," << hits[0].b2.to_string() << "," << hits[0].b3.to_string() << ")\n";
    }
    return true;
}

// ============================================================================
// Checkpoint persistence (simple JSON, zero external parser)
// ============================================================================

struct Checkpoint {
    int base = 17;
    int round = 0;
    size_t done_in_round = 0;
    u64 total_cfg = 0;
    u64 total_sol = 0;
    u64 total_pts = 0;
    u64 skipped_factor = 0;
    std::set<std::string> hits;
};

static std::string ckpt_to_json(const Checkpoint& ck, size_t total_in_round) {
    std::ostringstream o;
    o << "{\n";
    o << "  \"base\": " << ck.base << ",\n";
    o << "  \"round\": " << ck.round << ",\n";
    o << "  \"done_in_round\": " << ck.done_in_round << ",\n";
    o << "  \"total_in_round\": " << total_in_round << ",\n";
    o << "  \"total_cfg\": " << ck.total_cfg << ",\n";
    o << "  \"total_sol\": " << ck.total_sol << ",\n";
    o << "  \"total_pts\": " << ck.total_pts << ",\n";
    o << "  \"skipped_factor\": " << ck.skipped_factor << ",\n";
    o << "  \"updated\": \"" << now_iso() << "\",\n";
    o << "  \"hits\": [";
    bool first = true;
    for (const auto& h : ck.hits) {
        if (!first) o << ", ";
        first = false;
        o << "\"" << h << "\"";
    }
    o << "]\n}\n";
    return o.str();
}

static bool extract_json_u64(const std::string& text, const std::string& key, u64& out) {
    std::string needle = "\"" + key + "\"";
    size_t pos = text.find(needle);
    if (pos == std::string::npos) return false;
    pos = text.find(':', pos + needle.size());
    if (pos == std::string::npos) return false;
    ++pos;
    while (pos < text.size() && std::isspace(static_cast<unsigned char>(text[pos]))) ++pos;
    if (pos >= text.size() || !std::isdigit(static_cast<unsigned char>(text[pos]))) return false;
    u64 val = 0;
    while (pos < text.size() && std::isdigit(static_cast<unsigned char>(text[pos]))) {
        val = val * 10 + static_cast<u64>(text[pos] - '0');
        ++pos;
    }
    out = val;
    return true;
}

static bool load_checkpoint(const std::string& path, Checkpoint& ck) {
    std::ifstream ifs(path);
    if (!ifs) return false;
    std::ostringstream ss;
    ss << ifs.rdbuf();
    std::string text = ss.str();
    u64 v = 0;
    if (extract_json_u64(text, "base", v)) ck.base = static_cast<int>(v);
    if (extract_json_u64(text, "round", v)) ck.round = static_cast<int>(v);
    if (extract_json_u64(text, "done_in_round", v)) ck.done_in_round = static_cast<size_t>(v);
    if (extract_json_u64(text, "total_cfg", v)) ck.total_cfg = v;
    if (extract_json_u64(text, "total_sol", v)) ck.total_sol = v;
    if (extract_json_u64(text, "total_pts", v)) ck.total_pts = v;
    if (extract_json_u64(text, "skipped_factor", v)) ck.skipped_factor = v;
    size_t hpos = text.find("\"hits\"");
    if (hpos != std::string::npos) {
        size_t lb = text.find('[', hpos);
        size_t rb = text.find(']', lb == std::string::npos ? hpos : lb);
        if (lb != std::string::npos && rb != std::string::npos) {
            size_t p = lb;
            while (p < rb) {
                size_t q1 = text.find('"', p + 1);
                if (q1 == std::string::npos || q1 >= rb) break;
                size_t q2 = text.find('"', q1 + 1);
                if (q2 == std::string::npos || q2 >= rb) break;
                ck.hits.insert(text.substr(q1 + 1, q2 - q1 - 1));
                p = q2 + 1;
            }
        }
    }
    return true;
}

// ============================================================================
// CLI & parallel execution loop
// ============================================================================

struct Args {
    int base = 17;
    int threads = 0;
    int round_start = -1;
    size_t slice_start = 0;
    bool has_resume_override = false;
    int max_rounds = 0;       // 0 = forever
    double max_minutes = 0.0; // 0 = forever
    std::string state_dir = "state";
    bool selftest_only = false;
    bool skip_selftest = false;
    std::string hit_cmd;
    std::string sync_cmd;
};

void print_usage(const char* prog) {
    std::cout << "Usage: " << prog << " [options]\n"
              << "  --base N            Base >= 2 (default 17; 17 & 20 have non-overlapping endless schedules)\n"
              << "  --threads N         Worker threads (default: hardware_concurrency)\n"
              << "  --state-dir DIR     Checkpoint & log directory (default: state)\n"
              << "  --round-start R     Starting round if no checkpoint exists (default: 0 for base 17, 1 otherwise)\n"
              << "  --resume-round R    Force override round (use after ephemeral VM wipe)\n"
              << "  --resume-slice S    Force override slice index inside round (default 0)\n"
              << "  --max-rounds N      Stop after N rounds (default 0 = infinite)\n"
              << "  --max-minutes M     Stop cleanly after M minutes (default 0 = infinite)\n"
              << "  --hit-cmd CMD       Optional shell command run when a verified hit is found\n"
              << "  --sync-cmd CMD      Optional shell command run after each slice checkpoint\n"
              << "  --selftest          Run unit + multi-base seed recovery self-test and exit\n"
              << "  --skip-selftest     Skip startup self-test (not recommended)\n";
}

Args parse_args(int argc, char** argv) {
    Args a;
    for (int i = 1; i < argc; ++i) {
        std::string k = argv[i];
        auto need = [&](const char* opt) -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << opt << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        if (k == "--base") a.base = std::stoi(need("--base"));
        else if (k == "--threads") a.threads = std::stoi(need("--threads"));
        else if (k == "--state-dir") a.state_dir = need("--state-dir");
        else if (k == "--round-start") a.round_start = std::stoi(need("--round-start"));
        else if (k == "--resume-round") { a.round_start = std::stoi(need("--resume-round")); a.has_resume_override = true; }
        else if (k == "--resume-slice") { a.slice_start = static_cast<size_t>(std::stoull(need("--resume-slice"))); a.has_resume_override = true; }
        else if (k == "--max-rounds") a.max_rounds = std::stoi(need("--max-rounds"));
        else if (k == "--max-minutes") a.max_minutes = std::stod(need("--max-minutes"));
        else if (k == "--hit-cmd") a.hit_cmd = need("--hit-cmd");
        else if (k == "--sync-cmd") a.sync_cmd = need("--sync-cmd");
        else if (k == "--selftest") a.selftest_only = true;
        else if (k == "--skip-selftest") a.skip_selftest = true;
        else if (k == "--help" || k == "-h") { print_usage(argv[0]); std::exit(0); }
        else { std::cerr << "Unknown option: " << k << "\n"; print_usage(argv[0]); std::exit(2); }
    }
    if (a.threads <= 0) {
        unsigned hw = std::thread::hardware_concurrency();
        a.threads = hw > 0 ? static_cast<int>(hw) : 1;
    }
    if (a.base < 2) {
        std::cerr << "ERROR: --base must be >= 2\n";
        std::exit(2);
    }
    return a;
}

} // namespace

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::signal(SIGINT, handle_signal);
    std::signal(SIGTERM, handle_signal);

    Args args = parse_args(argc, argv);
    if (!args.skip_selftest || args.selftest_only) {
        run_selftest();
        std::cout << std::flush;
        if (args.selftest_only) return 0;
    }

    std::filesystem::create_directories(args.state_dir);
    const std::string ckpt_path = (std::filesystem::path(args.state_dir) / ("base" + std::to_string(args.base) + "_checkpoint.json")).string();
    const std::string hits_path = (std::filesystem::path(args.state_dir) / ("HITS_base" + std::to_string(args.base) + ".txt")).string();
    const std::string log_path  = (std::filesystem::path(args.state_dir) / ("base" + std::to_string(args.base) + ".log")).string();

    auto log_line = [&](const std::string& msg) {
        std::string line = "[" + now_iso() + "] " + msg;
        std::cout << line << "\n" << std::flush;
        append_line_durable(log_path, line);
    };

    Checkpoint ck;
    ck.base = args.base;
    ck.round = (args.round_start >= 0) ? args.round_start : (args.base == 17 ? 0 : 1);
    ck.done_in_round = 0;

    if (args.has_resume_override) {
        ck.round = (args.round_start >= 0) ? args.round_start : ck.round;
        ck.done_in_round = args.slice_start;
        log_line("RESUME OVERRIDE: round=" + std::to_string(ck.round) + " slice=" + std::to_string(ck.done_in_round));
    } else if (load_checkpoint(ckpt_path, ck)) {
        log_line("CHECKPOINT LOADED: " + ckpt_path + " round=" + std::to_string(ck.round)
                 + " done_in_round=" + std::to_string(ck.done_in_round)
                 + " total_pts=" + std::to_string(ck.total_pts)
                 + " hits=" + std::to_string(ck.hits.size()));
    }

    log_line("=== CONCAT_HUNT START base=" + std::to_string(args.base)
             + " threads=" + std::to_string(args.threads)
             + " start_round=" + std::to_string(ck.round)
             + " max_rounds=" + std::to_string(args.max_rounds)
             + " max_minutes=" + std::to_string(args.max_minutes) + " ===");

    const auto t_global = std::chrono::steady_clock::now();
    std::mutex hit_mtx;
    int rounds_done = 0;

    while (!g_stop) {
        if (args.max_rounds > 0 && rounds_done >= args.max_rounds) break;
        auto slices = build_generic_round(args.base, ck.round);
        if (ck.done_in_round >= slices.size()) {
            log_line("=== ROUND " + std::to_string(ck.round) + " COMPLETE (" + std::to_string(slices.size()) + " slices) ===");
            ++ck.round;
            ck.done_in_round = 0;
            ++rounds_done;
            atomic_write_file(ckpt_path, ckpt_to_json(ck, 0));
            continue;
        }

        for (size_t sidx = ck.done_in_round; sidx < slices.size(); ++sidx) {
            if (g_stop) break;
            if (args.max_minutes > 0.0) {
                double elapsed_min = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_global).count() / 60.0;
                if (elapsed_min >= args.max_minutes) {
                    log_line("TIME CAP REACHED (" + std::to_string(args.max_minutes) + "m): stopping cleanly.");
                    g_stop = 1;
                    break;
                }
            }

            const Slice& sl = slices[sidx];
            const auto t0 = std::chrono::steady_clock::now();

            // Generate configs (dedup for overlapping multi-band slices such as c1=17 / c2=17)
            std::vector<Config> configs;
            if (sl.is_direct) {
                gen_direct_L_configs(args.base, sl.L_lo, sl.L_hi, configs);
            } else {
                std::set<std::tuple<u64, u64, BigInt, int, int>> seen_cfg;
                for (const auto& bs : sl.bands) {
                    std::vector<Config> tmp;
                    gen_kscaled_configs_band(args.base, bs, tmp);
                    for (auto& c : tmp) {
                        auto k = std::make_tuple(c.c1, c.c2, c.c3, c.e2, c.e3);
                        if (seen_cfg.insert(k).second) configs.push_back(std::move(c));
                    }
                }
            }
            if (g_stop) break;

            // Parallel work-stealing sweep
            std::atomic<size_t> next_idx{0};
            std::atomic<u64> s_sol{0}, s_pts{0}, s_skip{0};
            std::atomic<size_t> s_hits{0};
            std::atomic<bool> aborted{false};

            auto worker = [&]() {
                u64 l_sol = 0, l_pts = 0, l_skip = 0;
                size_t l_hits = 0;
                while (!g_stop) {
                    size_t i = next_idx.fetch_add(1, std::memory_order_relaxed);
                    if (i >= configs.size()) break;
                    SweepResult r = sweep_config(configs[i], args.base, sl.min_q, sl.max_q, sl.max_models, sl.shift_mode);
                    if (r.stopped) { aborted.store(true, std::memory_order_relaxed); break; }
                    l_sol += r.sol;
                    l_pts += r.pts;
                    l_skip += r.skipped_factor;
                    for (const auto& h : r.hits) {
                        std::lock_guard<std::mutex> lk(hit_mtx);
                        std::string key = h.compact_key();
                        if (ck.hits.insert(key).second) {
                            ++l_hits;
                            BigInt A = concat3_b(h.a1, h.a2, h.a3, h.base);
                            BigInt B = concat3_b(h.b1, h.b2, h.b3, h.base);
                            std::string msg = "*** VERIFIED BASE-" + std::to_string(h.base) + " COPRIME HIT! "
                                + "a=(" + h.a1.to_string() + "," + h.a2.to_string() + "," + h.a3.to_string() + ") "
                                + "b=(" + h.b1.to_string() + "," + h.b2.to_string() + "," + h.b3.to_string() + ") "
                                + "shift=(" + std::to_string(h.s2) + "," + std::to_string(h.s3) + ") "
                                + "A=" + A.to_string() + " B=" + B.to_string() + " ***";
                            std::cerr << "\n" << msg << "\n" << std::flush;
                            append_line_durable(hits_path, "[" + now_iso() + "] " + msg);
                            log_line(msg);
                            if (!args.hit_cmd.empty()) {
                                int rc = std::system(args.hit_cmd.c_str());
                                (void)rc;
                            }
                        }
                    }
                }
                s_sol.fetch_add(l_sol, std::memory_order_relaxed);
                s_pts.fetch_add(l_pts, std::memory_order_relaxed);
                s_skip.fetch_add(l_skip, std::memory_order_relaxed);
                s_hits.fetch_add(l_hits, std::memory_order_relaxed);
            };

            std::vector<std::thread> pool;
            pool.reserve(static_cast<size_t>(args.threads));
            for (int t = 0; t < args.threads; ++t) pool.emplace_back(worker);
            for (auto& th : pool) th.join();

            if (aborted.load() || g_stop) {
                log_line("INTERRUPTED MID-SLICE [" + sl.key + "] — not marked done (safe restart at R="
                         + std::to_string(ck.round) + " S=" + std::to_string(ck.done_in_round) + ").");
                break;
            }

            ck.total_cfg += configs.size();
            ck.total_sol += s_sol.load();
            ck.total_pts += s_pts.load();
            ck.skipped_factor += s_skip.load();
            ck.done_in_round = sidx + 1;
            atomic_write_file(ckpt_path, ckpt_to_json(ck, slices.size()));

            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            double elapsed_m = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_global).count() / 60.0;
            std::ostringstream oss;
            oss << "[" << sl.key << "] cfg=" << configs.size()
                << " sol=" << s_sol.load()
                << " pts=" << s_pts.load()
                << " skip=" << s_skip.load()
                << " hits=" << s_hits.load()
                << " " << std::fixed << std::setprecision(1) << dt << "s"
                << " | R=" << ck.round << " " << ck.done_in_round << "/" << slices.size()
                << " elapsed=" << elapsed_m << "m"
                << " total_pts=" << ck.total_pts
                << " total_hits=" << ck.hits.size();
            log_line(oss.str());

            if (!args.sync_cmd.empty()) {
                int rc = std::system(args.sync_cmd.c_str());
                (void)rc;
            }
        }

        if (!g_stop && ck.done_in_round >= slices.size()) {
            log_line("=== ROUND " + std::to_string(ck.round) + " COMPLETE (" + std::to_string(slices.size()) + " slices) ===");
            ++ck.round;
            ck.done_in_round = 0;
            ++rounds_done;
            atomic_write_file(ckpt_path, ckpt_to_json(ck, 0));
        }
    }

    atomic_write_file(ckpt_path, ckpt_to_json(ck, 0));
    log_line("=== CONCAT_HUNT STOPPED CLEANLY: next resume -> --resume-round "
             + std::to_string(ck.round) + " --resume-slice " + std::to_string(ck.done_in_round)
             + " | total_pts=" + std::to_string(ck.total_pts)
             + " total_hits=" + std::to_string(ck.hits.size()) + " ===");
    return 0;
}
