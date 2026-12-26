/*
 * Exact C shared-library kernel for base-10 Branch A2 at b1 = 1, m3 = 4 (m2 >= 12 -> inf).
 *
 * Upgrades over cover_sieve_m34.c:
 *   1. Extended 22-prime QF_PRIMES (+137, 239, 271, 281, 353, 449) with qf_dlog[22][450].
 *   2. Exact coupled z^2-included inner a3 cutoff (divide-before-multiply in u128, zero overflow)
 *      with O(log n) binary search for n_eff per bucket.
 *   3. Exact pre-bucketed P(0) mod 2^20 filter for Regime 2 (a=1, a1 in {2, 6}) using sound
 *      a3 % 64 bucketing (32 odd buckets) + per-element fallback whenever v2(P(0)) >= 14
 *      (exact 213/256 = 83.20% O(1) kill, bit-for-bit identical to naive evaluation).
 *   4. Exact pre-bucketed P(1) mod 9 filter for b3 == 1 (mod 3) (exact 33.33% incremental kill).
 *   5. Sound skip of zero-kill 5-adic C_c check when M5 == 0 && a1 != 5 (and 2-adic when M2 >= 4).
 *   6. Stage-2 in-C progressive lifting 120 -> 240 -> 720 -> 1440 (18 self-verified primes).
 *
 * 100% exact integer arithmetic, zero floats, zero overflow.
 */
#include <stdint.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

typedef int64_t i64;
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;
typedef unsigned __int128 u128;

#define NUM_PRIMES 19
#define MAX_ORD 60

static const u32 PRIMES[NUM_PRIMES] = {
    3, 11, 37, 7, 13, 101, 41, 271, 73, 137,
    31, 211, 241, 61, 2161, 3541, 9091, 9901, 27961
};
static const u32 ORDS[NUM_PRIMES] = {
    1, 2, 3, 6, 6, 4, 5, 5, 8, 8,
    15, 30, 30, 60, 30, 20, 10, 12, 20
};

/* Stage-2 self-verified covering primes grouped by period lift 120 -> 240 -> 720 -> 1440 */
#define S2_240_N 3
static const u64 S2_240_P[S2_240_N]   = { 17ULL, 5882353ULL, 99990001ULL };
static const u32 S2_240_ORD[S2_240_N] = { 16,    16,         24 };

#define S2_720_N 8
static const u64 S2_720_P[S2_720_N]   = { 19ULL, 52579ULL, 333667ULL, 3169ULL, 181ULL, 8929ULL, 29611ULL, 999999000001ULL };
static const u32 S2_720_ORD[S2_720_N] = { 18,    18,       9,         72,      180,    144,     90,       36 };

#define S2_1440_N 7
static const u64 S2_1440_P[S2_1440_N]   = { 353ULL, 449ULL, 641ULL, 1409ULL, 69857ULL, 97ULL, 1676321ULL };
static const u32 S2_1440_ORD[S2_1440_N] = { 32,     32,     32,     32,      32,       96,    40 };

#define NUM_QFILTER 22
static const u32 QF_PRIMES[NUM_QFILTER] = {
    3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 73, 101,
    137, 239, 271, 281, 353, 449
};
static const u32 QF_ORDS[NUM_QFILTER] = {
    1, 6, 2, 6, 16, 18, 22, 28, 15, 3, 5, 21, 46, 13, 8, 4,
    8, 7, 5, 28, 32, 32
};
static int qf_dlog[NUM_QFILTER][450];
static u64 qf_mlo[NUM_QFILTER][16];
static u64 qf_mhi[NUM_QFILTER][16];

static u8 is_nr_buf[65536];
static u32 nr_off[NUM_PRIMES];
static u32 p10_tbl[NUM_PRIMES][MAX_ORD];
static u32 p10_sq_tbl[NUM_PRIMES][MAX_ORD];
static u64 mask_lo_tbl[NUM_PRIMES][MAX_ORD];
static u64 mask_hi_tbl[NUM_PRIMES][MAX_ORD];
static int initialized = 0;

static const u8 SQ9[9] = { 1, 1, 0, 0, 1, 0, 0, 1, 0 };
static const u32 INV9[9] = { 0, 1, 5, 0, 7, 2, 0, 4, 8 };

static u64 modpow_u64(u64 base, u64 exp, u64 mod) {
    u64 res = 1;
    u64 b = base % mod;
    while (exp > 0) {
        if (exp & 1ULL) res = (res * b) % mod;
        b = (b * b) % mod;
        exp >>= 1;
    }
    return res;
}

static u64 modpow_u128(u64 base, u64 exp, u64 mod) {
    u128 res = 1;
    u128 b = base % mod;
    while (exp > 0) {
        if (exp & 1ULL) res = (res * b) % mod;
        b = (b * b) % mod;
        exp >>= 1;
    }
    return (u64)res;
}

static u64 gcd_u64(u64 a, u64 b) {
    while (b) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u32 vp_u64(u64 n, u64 p) {
    u32 c = 0;
    while (n > 0 && (n % p) == 0) {
        n /= p;
        c++;
    }
    return c;
}

static inline int is_sq_mod2_20(u64 val) {
    val &= 0xFFFFFULL;
    if (val == 0ULL) return 1;
    int v = __builtin_ctzll(val);
    if (v & 1) return 0;
    if (v <= 16) return (((val >> v) & 7ULL) == 1ULL);
    /* v == 18 */
    return (((val >> 18) & 3ULL) == 1ULL);
}

static inline int is_sq_mod2_16(u64 val) {
    val &= 0xFFFFULL;
    if (val == 0ULL) return 1;
    int v = __builtin_ctzll(val);
    if (v & 1) return 0;
    if (v <= 12) return (((val >> v) & 7ULL) == 1ULL);
    /* v == 14 */
    return (((val >> 14) & 3ULL) == 1ULL);
}

static inline int bsearch_a3_sq(const u32 *arr, int n, u64 a3_sq_cap) {
    int lo = 0, hi = n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        u64 v = (u64)arr[mid];
        if (v * v <= a3_sq_cap) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static int stage2_filter_prime(
    u64 p, u32 ord,
    u64 b3, u64 a1, u64 a3, u64 q, u64 S0, u64 T,
    u32 *act, int n_act
) {
    /* Fast native 64-bit path for p < 2^31 (b1 = 1). */
    if (p < 2147483648ULL) {
        u64 s0m = S0 % p;
        u64 tm = T % p;
        u64 s0sq = (s0m * s0m) % p;
        u64 tsq = (tm * tm) % p;
        u64 Dp = (s0sq >= tsq) ? (s0sq - tsq) : (s0sq + p - tsq);

        u64 b3m = b3 % p;
        u64 a1m = a1 % p;
        u64 a3m = a3 % p;
        u64 qm = q % p;

        u64 qb = (qm * b3m) % p;
        u64 qb2 = (qb * qb) % p;
        u64 a1sq = (a1m * a1m) % p;
        u64 a3sq = (a3m * a3m) % p;
        u64 b3sq = (b3m * b3m) % p;

        u64 K = ((a1sq * b3sq) % p + a3sq) % p;
        u64 DK = (Dp * K) % p;

        u64 Ap = ((qb2 * a1sq) % p + DK) % p;
        u64 Bp = ((((2ULL * qb2) % p) * ((a1m * a3m) % p)) % p + ((2ULL * ((b3m * DK) % p)) % p)) % p;
        u64 Cp = ((qb2 * a3sq) % p + (b3sq * DK) % p) % p;

        u64 exp = (p - 1ULL) >> 1;
        int out_n = 0;
        for (int j = 0; j < n_act; j++) {
            u32 r = act[j] % ord;
            u64 t10 = modpow_u64(10ULL, r, p);
            u64 t10sq = (t10 * t10) % p;
            u64 val = (((Ap * t10sq) % p) + ((Bp * t10) % p) + Cp) % p;
            if (val == 0ULL || modpow_u64(val, exp, p) != p - 1ULL) {
                act[out_n++] = act[j];
            }
        }
        return out_n;
    }

    /* Exact u128 path for p >= 2^31 (999999000001). */
    u128 pm = (u128)p;
    u128 s0m = S0 % p;
    u128 tm = T % p;
    u128 s0sq = (s0m * s0m) % pm;
    u128 tsq = (tm * tm) % pm;
    u128 Dp = (s0sq >= tsq) ? (s0sq - tsq) : (s0sq + pm - tsq);

    u128 b3m = b3 % p;
    u128 a1m = a1 % p;
    u128 a3m = a3 % p;
    u128 qm = q % p;

    u128 qb = (qm * b3m) % pm;
    u128 qb2 = (qb * qb) % pm;
    u128 a1sq = (a1m * a1m) % pm;
    u128 a3sq = (a3m * a3m) % pm;
    u128 b3sq = (b3m * b3m) % pm;

    u128 K = ((a1sq * b3sq) % pm + a3sq) % pm;
    u128 DK = (Dp * K) % pm;

    u128 Ap = ((qb2 * a1sq) % pm + DK) % pm;
    u128 Bp = (((2 * qb2) % pm) * ((a1m * a3m) % pm) % pm + ((2 * ((b3m * DK) % pm)) % pm)) % pm;
    u128 Cp = ((qb2 * a3sq) % pm + (b3sq * DK) % pm) % pm;

    u64 exp = (p - 1ULL) >> 1;
    int out_n = 0;
    for (int j = 0; j < n_act; j++) {
        u32 r = act[j] % ord;
        u128 t10 = (u128)modpow_u128(10ULL, r, p);
        u128 t10sq = (t10 * t10) % pm;
        u64 val = (u64)((((Ap * t10sq) % pm) + ((Bp * t10) % pm) + Cp) % pm);
        if (val == 0ULL || modpow_u128(val, exp, p) != p - 1ULL) {
            act[out_n++] = act[j];
        }
    }
    return out_n;
}

static int stage2_kill(
    u64 b3, u64 a1, u64 a3, u64 q, u64 S0, u64 T,
    u64 mlo, u64 mhi
) {
    u32 act[128];
    int n_act = 0;
    u64 tlo = mlo;
    while (tlo) {
        u32 bit = (u32)__builtin_ctzll(tlo);
        if (n_act >= 20) return 0;
        act[n_act++] = bit;
        tlo &= tlo - 1ULL;
    }
    u64 thi = mhi;
    while (thi) {
        u32 bit = (u32)__builtin_ctzll(thi) + 60U;
        if (n_act >= 20) return 0;
        act[n_act++] = bit;
        thi &= thi - 1ULL;
    }
    if (n_act == 0) return 1;

    /* Lift 120 -> 240 */
    {
        int old_n = n_act;
        if (old_n * 2 > 128) return 0;
        for (int j = 0; j < old_n; j++) act[old_n + j] = act[j] + 120U;
        n_act = old_n * 2;
    }
    for (int i = 0; i < S2_240_N; i++) {
        n_act = stage2_filter_prime(S2_240_P[i], S2_240_ORD[i], b3, a1, a3, q, S0, T, act, n_act);
        if (n_act == 0) return 1;
    }

    /* Lift 240 -> 720 */
    {
        int old_n = n_act;
        if (old_n * 3 > 128) return 0;
        for (int j = 0; j < old_n; j++) {
            act[old_n + j] = act[j] + 240U;
            act[2 * old_n + j] = act[j] + 480U;
        }
        n_act = old_n * 3;
    }
    for (int i = 0; i < S2_720_N; i++) {
        n_act = stage2_filter_prime(S2_720_P[i], S2_720_ORD[i], b3, a1, a3, q, S0, T, act, n_act);
        if (n_act == 0) return 1;
    }

    /* Lift 720 -> 1440 */
    {
        int old_n = n_act;
        if (old_n * 2 > 128) return 0;
        for (int j = 0; j < old_n; j++) act[old_n + j] = act[j] + 720U;
        n_act = old_n * 2;
    }
    for (int i = 0; i < S2_1440_N; i++) {
        n_act = stage2_filter_prime(S2_1440_P[i], S2_1440_ORD[i], b3, a1, a3, q, S0, T, act, n_act);
        if (n_act == 0) return 1;
    }
    return 0;
}

EXPORT int init_tables(void) {
    if (initialized) return 0;
    u32 offset = 0;
    for (int i = 0; i < NUM_PRIMES; i++) {
        u32 p = PRIMES[i];
        u32 ord = ORDS[i];
        nr_off[i] = offset;
        if (120 % ord != 0 || modpow_u128(10ULL, ord, p) != 1ULL) return -(i + 1);
        is_nr_buf[offset] = 0;
        u32 exp = (p - 1) >> 1;
        for (u32 x = 1; x < p; x++) {
            is_nr_buf[offset + x] = (modpow_u128(x, exp, p) == p - 1) ? 1 : 0;
        }
        offset += p;
        u64 t = 1;
        for (u32 r = 0; r < ord; r++) {
            p10_tbl[i][r] = (u32)t;
            p10_sq_tbl[i][r] = (u32)((t * t) % p);
            u64 mlo = 0, mhi = 0;
            for (u32 x = r; x < 120; x += ord) {
                if (x < 60) mlo |= (1ULL << x);
                else mhi |= (1ULL << (x - 60));
            }
            mask_lo_tbl[i][r] = mlo;
            mask_hi_tbl[i][r] = mhi;
            t = (t * 10) % p;
        }
    }
    for (int i = 0; i < S2_240_N; i++) {
        if (240 % S2_240_ORD[i] != 0 || modpow_u128(10ULL, S2_240_ORD[i], S2_240_P[i]) != 1ULL) return -200 - i;
    }
    for (int i = 0; i < S2_720_N; i++) {
        if (720 % S2_720_ORD[i] != 0 || modpow_u128(10ULL, S2_720_ORD[i], S2_720_P[i]) != 1ULL) return -300 - i;
    }
    for (int i = 0; i < S2_1440_N; i++) {
        if (1440 % S2_1440_ORD[i] != 0 || modpow_u128(10ULL, S2_1440_ORD[i], S2_1440_P[i]) != 1ULL) return -400 - i;
    }

    for (int i = 0; i < NUM_QFILTER; i++) {
        u32 p = QF_PRIMES[i];
        u32 ord = QF_ORDS[i];
        if (p >= 450U || modpow_u128(10ULL, ord, p) != 1ULL) return -100 - i;
        for (u32 x = 0; x < p; x++) qf_dlog[i][x] = -1;
        u64 t = 1;
        for (u32 r = 0; r < ord; r++) {
            if (qf_dlog[i][t] == -1) qf_dlog[i][t] = (int)r;
            t = (t * 10) % p;
        }
        if ((120 % ord) == 0 && ord <= 15) {
            for (u32 r = 0; r < ord; r++) {
                u64 mlo = 0, mhi = 0;
                for (u32 x = r; x < 120; x += ord) {
                    if (x < 60) mlo |= (1ULL << x);
                    else mhi |= (1ULL << (x - 60));
                }
                qf_mlo[i][r] = mlo;
                qf_mhi[i][r] = mhi;
            }
        }
    }
    initialized = 1;
    return (int)offset;
}

/*
 * flags == 0: Full optimized bucketing (a3 % 64 for Regime 2 a1 in {2,6}; a3 % 9 for b3 == 1 mod 3).
 * flags == 1: Naive unbucketed evaluation (for bit-for-bit --selftest-only equivalence verification).
 */
EXPORT int sieve_q_range_b11_m34(
    u64 b3, u64 c2, u64 a1,
    u32 M2, u32 M5, u64 pow2, u64 pow5,
    u64 start_q, u64 q_hi, u64 step,
    const u32 *a3_arr, int n_a3,
    int flags,
    u64 *out_q, u32 *out_a3, u64 *out_lo, u64 *out_hi, int max_out,
    u64 *out_qs_passed, u64 *out_tuples
) {
    if (!initialized) init_tables();

    u64 U = 10000ULL * c2;
    u64 S0 = 100000ULL * c2;
    u64 U_sq = U * U; /* <= 9.95e15 < 2^54 */
    u64 denom_z2 = 100ULL * U_sq + 3ULL * (U_sq / 1000000000ULL + 1ULL); /* < 10^18 < 2^60 */
    u64 b3_2 = b3 * b3;
    u64 a1_2 = a1 * a1;
    u64 a1_sq_b3_2 = a1_2 * b3_2;
    u64 a1p1_sq = (a1 + 1ULL) * (a1 + 1ULL);
    u64 pow25 = pow2 * pow5;

    int use_p0_20 = (M2 == 1U && (a1 == 2ULL || a1 == 6ULL));
    int use_p1_9  = ((b3 % 3ULL) == 1ULL);
    int use_c2_16 = (!use_p0_20 && M2 <= 3U);
    int use_c5_16 = (M5 > 0U || a1 == 5ULL);
    int use_buckets = (flags == 0);

    /* Build local pre-bucketed a3 buffers (max n_a3 <= 10,000, stack/static-safe ~40 KB). */
    u32 bk_buf[12000];
    int bk_off[33];
    int bk_len[33];
    int n_bk = 0;

    if (use_buckets && n_a3 <= 12000) {
        if (use_p0_20) {
            n_bk = 32;
            for (int b = 0; b < 32; b++) bk_len[b] = 0;
            for (int i = 0; i < n_a3; i++) bk_len[(a3_arr[i] >> 1) & 31U]++;
            int cur = 0;
            for (int b = 0; b < 32; b++) { bk_off[b] = cur; cur += bk_len[b]; bk_len[b] = 0; }
            for (int i = 0; i < n_a3; i++) {
                int b = (int)((a3_arr[i] >> 1) & 31U);
                bk_buf[bk_off[b] + bk_len[b]++] = a3_arr[i];
            }
        } else if (use_p1_9) {
            n_bk = 9;
            for (int b = 0; b < 9; b++) bk_len[b] = 0;
            for (int i = 0; i < n_a3; i++) bk_len[a3_arr[i] % 9U]++;
            int cur = 0;
            for (int b = 0; b < 9; b++) { bk_off[b] = cur; cur += bk_len[b]; bk_len[b] = 0; }
            for (int i = 0; i < n_a3; i++) {
                int b = (int)(a3_arr[i] % 9U);
                bk_buf[bk_off[b] + bk_len[b]++] = a3_arr[i];
            }
        }
    }

    u32 qf_target[NUM_QFILTER];
    for (int i = 0; i < NUM_QFILTER; i++) {
        u32 p = QF_PRIMES[i];
        qf_target[i] = (p - (u32)(b3 % p)) % p;
    }

    u32 S0sq_p[NUM_PRIMES];
    u32 U_p[NUM_PRIMES];
    u32 b3_p[NUM_PRIMES];
    u32 a1_p[NUM_PRIMES];
    u32 a1sq_p[NUM_PRIMES];
    u32 b3sq_p[NUM_PRIMES];
    u32 a1sq_b3sq_p[NUM_PRIMES];
    u32 two_b3_p[NUM_PRIMES];

    for (int i = 0; i < NUM_PRIMES; i++) {
        u64 p = PRIMES[i];
        u64 s0m = S0 % p;
        S0sq_p[i] = (u32)((s0m * s0m) % p);
        U_p[i] = (u32)(U % p);
        u64 b3m = b3 % p;
        u64 a1m = a1 % p;
        b3_p[i] = (u32)b3m;
        a1_p[i] = (u32)a1m;
        a1sq_p[i] = (u32)((a1m * a1m) % p);
        b3sq_p[i] = (u32)((b3m * b3m) % p);
        a1sq_b3sq_p[i] = (u32)((a1sq_p[i] * (u64)b3sq_p[i]) % p);
        two_b3_p[i] = (u32)((2ULL * b3m) % p);
    }

    const u64 FULL60 = (1ULL << 60) - 1ULL;
    const u64 M5_16 = 152587890625ULL; /* 5^16 */
    u64 qs_passed = 0;
    u64 tuples_tested = 0;
    int surv_cnt = 0;

    u32 b3_m9 = (u32)(b3 % 9ULL);
    u32 c2_m9 = (u32)(c2 % 9ULL);
    u32 S0_m9 = (u32)(S0 % 9ULL);
    u32 S0sq_m9 = (S0_m9 * S0_m9) % 9U;
    u32 bp1_m9 = (1U + b3_m9) % 9U;
    u32 bp1_sq9 = (bp1_m9 * bp1_m9) % 9U;
    u32 a1_m9 = (u32)(a1 % 9ULL);
    u32 a1sq_b3sq_m9 = (((a1_m9 * a1_m9) % 9U) * ((b3_m9 * b3_m9) % 9U)) % 9U;

    u32 D_p[NUM_PRIMES];
    u32 QB2_p[NUM_PRIMES];
    u32 QB2_a1sq_p[NUM_PRIMES];
    u32 two_QB2_a1_p[NUM_PRIMES];

    for (u64 q = start_q; q <= q_hi; q += step) {
        if (((q / pow5) % 5ULL) == 0ULL) continue;
        if (((q / pow2) & 1ULL) == 0ULL) continue;
        u64 T = q + U;
        if (M2 > 0U) {
            if (vp_u64(T, 2ULL) != M2) continue;
        }

        /* Exact coupled z^2-included inner a3 bound (SPEC §2.2, divide-before-multiply in u128!) */
        u128 T2 = (u128)T * (u128)T;
        u128 q2 = (u128)q * (u128)q;
        u128 z2_term = ((T2 * q2) / (u128)denom_z2) * (u128)b3_2;
        u128 rhs_lim = q2 * (u128)a1p1_sq * (u128)b3_2;
        if (z2_term >= rhs_lim) continue;
        u128 rem_lim = rhs_lim - z2_term;
        u128 base_lhs = T2 * (u128)a1_sq_b3_2;
        if (base_lhs >= rem_lim) continue;
        u128 max_a3_sq_128 = (rem_lim - base_lhs - 1) / T2;
        u64 a3_sq_cap = (max_a3_sq_128 > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : (u64)max_a3_sq_128;
        if ((u64)a3_arr[0] * (u64)a3_arr[0] > a3_sq_cap) continue;

        /* NormMod9 check on b2 mod 9 (when 3 !| q) */
        u32 qm9 = (u32)(q % 9ULL);
        if (qm9 % 3U != 0U) {
            u32 b2m9 = (((c2_m9 * bp1_m9) % 9U) * INV9[qm9]) % 9U;
            u32 sm9 = (b2m9 + b3_m9 + b2m9 * b3_m9) % 9U;
            if (sm9 == 3U || sm9 == 6U) continue;
        }

        u64 q0 = q / pow25;
        if (gcd_u64(q0, b3) != 1ULL) continue;

        u64 base_lo = FULL60, base_hi = FULL60;
        int qf_dead = 0;
        for (int i = 0; i < NUM_QFILTER; i++) {
            u32 p = QF_PRIMES[i];
            if ((q0 % p) == 0ULL) {
                int r = qf_dlog[i][qf_target[i]];
                if (r < 0) {
                    qf_dead = 1;
                    break;
                }
                u32 ord = QF_ORDS[i];
                if ((120 % ord) == 0 && ord <= 15) {
                    base_lo &= qf_mlo[i][r];
                    base_hi &= qf_mhi[i][r];
                    if ((base_lo | base_hi) == 0ULL) {
                        qf_dead = 1;
                        break;
                    }
                }
            }
        }
        if (qf_dead) continue;

        qs_passed++;

        /* Precompute P(1) mod 9 table if b3 == 1 (mod 3) */
        u8 p1_ok[9];
        if (use_p1_9) {
            u32 tm9 = (u32)(T % 9ULL);
            u32 tsq9 = (tm9 * tm9) % 9U;
            u32 D9 = (S0sq_m9 + 9U - tsq9) % 9U;
            u32 qb9 = (qm9 * b3_m9) % 9U;
            u32 qb2_9 = (qb9 * qb9) % 9U;
            u32 bp1_D9 = (bp1_sq9 * D9) % 9U;
            for (u32 r = 0; r < 9; r++) {
                u32 s = (a1_m9 + r) % 9U;
                u32 K9 = (a1sq_b3sq_m9 + r * r) % 9U;
                u32 val9 = (qb2_9 * s * s + bp1_D9 * K9) % 9U;
                p1_ok[r] = SQ9[val9];
            }
        }

        /* Precompute 2-adic P(0) pieces (mod 2^20 exact in unsigned u64 even when T > S0!) */
        u64 D_20 = (S0 * S0 - T * T) & 0xFFFFFULL;
        u64 qb_20 = (q * b3) & 0xFFFFFULL;
        u64 qb2_20 = (qb_20 * qb_20) & 0xFFFFFULL;
        u64 b3sq_D_20 = ((b3_2 & 0xFFFFFULL) * D_20) & 0xFFFFFULL;

        /* Precompute 5-adic C_c pieces ONLY when active (M5 > 0 or a1 == 5) */
        u64 qb2_5 = 0, b3sq_D_5 = 0;
        if (use_c5_16) {
            u64 S0_5 = S0 % M5_16;
            u64 T_5 = T % M5_16;
            u64 s0sq_5 = (u64)(((u128)S0_5 * S0_5) % M5_16);
            u64 tsq_5 = (u64)(((u128)T_5 * T_5) % M5_16);
            u64 D_5 = (s0sq_5 >= tsq_5) ? (s0sq_5 - tsq_5) : (s0sq_5 + M5_16 - tsq_5);
            u64 qb_5 = (u64)(((u128)(q % M5_16) * (b3 % M5_16)) % M5_16);
            qb2_5 = (u64)(((u128)qb_5 * qb_5) % M5_16);
            b3sq_D_5 = (u64)(((u128)(b3_2 % M5_16) * D_5) % M5_16);
        }

        /* Lazy init of 19-prime per-q arrays (only if at least one a3 survives O(1) pre-filters!) */
        int primes_ready = 0;

        #define RUN_STAGE12_FOR_A3(A3_VAL) do { \
            u64 a3 = (u64)(A3_VAL); \
            if (use_c5_16) { \
                u64 a3sq_5 = (a3 * a3) % M5_16; \
                u64 K_5 = (a1_sq_b3_2 + a3 * a3) % M5_16; \
                u64 Cc_5 = (u64)((((u128)qb2_5 * a3sq_5) + ((u128)b3sq_D_5 * K_5)) % M5_16); \
                if (Cc_5 != 0ULL) { \
                    int v5c = 0; \
                    u64 tmp5 = Cc_5; \
                    while ((tmp5 % 5ULL) == 0ULL) { tmp5 /= 5ULL; v5c++; } \
                    if (v5c & 1) break; \
                    u64 r5 = tmp5 % 5ULL; \
                    if (r5 != 1ULL && r5 != 4ULL) break; \
                } \
            } \
            if (!primes_ready) { \
                for (int pi = 0; pi < NUM_PRIMES; pi++) { \
                    u64 p = PRIMES[pi]; \
                    u64 qm = q % p; \
                    u64 tm = qm + U_p[pi]; \
                    if (tm >= p) tm -= p; \
                    u64 tsq = (tm * tm) % p; \
                    u64 s0sq = S0sq_p[pi]; \
                    D_p[pi] = (u32)((s0sq >= tsq) ? (s0sq - tsq) : (s0sq + p - tsq)); \
                    u64 qb = (qm * b3_p[pi]) % p; \
                    u64 qb2 = (qb * qb) % p; \
                    QB2_p[pi] = (u32)qb2; \
                    QB2_a1sq_p[pi] = (u32)((qb2 * a1sq_p[pi]) % p); \
                    two_QB2_a1_p[pi] = (u32)((2ULL * qb2 * a1_p[pi]) % p); \
                } \
                primes_ready = 1; \
            } \
            tuples_tested++; \
            u64 mlo = base_lo; \
            u64 mhi = base_hi; \
            for (int pi = 0; pi < NUM_PRIMES; pi++) { \
                u64 p = PRIMES[pi]; \
                u32 ord = ORDS[pi]; \
                const u8 *nr = is_nr_buf + nr_off[pi]; \
                u64 a3m = a3 % p; \
                u64 a3sq = (a3m * a3m) % p; \
                u64 K = (a1sq_b3sq_p[pi] + a3sq) % p; \
                u64 DK = ((u64)D_p[pi] * K) % p; \
                u64 Ap = ((u64)QB2_a1sq_p[pi] + DK) % p; \
                u64 Bp = ((u64)two_QB2_a1_p[pi] * a3m + (u64)two_b3_p[pi] * DK) % p; \
                u64 Cp = ((u64)QB2_p[pi] * a3sq + (u64)b3sq_p[pi] * DK) % p; \
                const u32 *p10 = p10_tbl[pi]; \
                const u32 *p10sq = p10_sq_tbl[pi]; \
                const u64 *ml_t = mask_lo_tbl[pi]; \
                const u64 *mh_t = mask_hi_tbl[pi]; \
                for (u32 r = 0; r < ord; r++) { \
                    if ((mlo & ml_t[r]) | (mhi & mh_t[r])) { \
                        u64 val = (Ap * p10sq[r] + Bp * p10[r] + Cp) % p; \
                        if (nr[val]) { \
                            mlo &= ~ml_t[r]; \
                            mhi &= ~mh_t[r]; \
                        } \
                    } \
                } \
                if ((mlo | mhi) == 0ULL) break; \
            } \
            if ((mlo | mhi) != 0ULL) { \
                if (stage2_kill(b3, a1, a3, q, S0, T, mlo, mhi)) break; \
                if (surv_cnt < max_out) { \
                    out_q[surv_cnt] = q; \
                    out_a3[surv_cnt] = (u32)a3; \
                    out_lo[surv_cnt] = mlo; \
                    out_hi[surv_cnt] = mhi; \
                } \
                surv_cnt++; \
            } \
        } while (0)

        if (n_bk == 32) {
            /* Regime 2 (a=1, a1 in {2,6}): Sound a3 % 64 bucketing with v2(P(0)) >= 14 fallback! */
            for (int bk = 0; bk < 32; bk++) {
                int len = bk_len[bk];
                if (len == 0) continue;
                const u32 *arr = bk_buf + bk_off[bk];
                if ((u64)arr[0] * (u64)arr[0] > a3_sq_cap) continue;
                int n_eff = bsearch_a3_sq(arr, len, a3_sq_cap);
                if (n_eff == 0) continue;

                u64 rep = (u64)arr[0];
                u64 rep_sq = (rep * rep) & 0xFFFFFULL;
                u64 rep_K = (a1_sq_b3_2 + rep * rep) & 0xFFFFFULL;
                u64 rep_P0 = (qb2_20 * rep_sq + b3sq_D_20 * rep_K) & 0xFFFFFULL;
                int v_rep = (rep_P0 == 0ULL) ? 20 : __builtin_ctzll(rep_P0);
                if (v_rep < 14) {
                    /* P(0) mod 2^15 is 100% invariant in this a3 % 64 bucket -> O(1) whole-bucket test! */
                    if ((v_rep & 1) || (((rep_P0 >> v_rep) & 7ULL) != 1ULL)) continue;
                    for (int idx = 0; idx < n_eff; idx++) {
                        u32 a3v = arr[idx];
                        if (use_p1_9 && !p1_ok[a3v % 9U]) continue;
                        RUN_STAGE12_FOR_A3(a3v);
                    }
                } else {
                    /* Fallback: exact per-a3 P(0) mod 2^20 evaluation (6.25% of buckets) */
                    for (int idx = 0; idx < n_eff; idx++) {
                        u32 a3v = arr[idx];
                        if (use_p1_9 && !p1_ok[a3v % 9U]) continue;
                        u64 a3_64 = (u64)a3v;
                        u64 a3sq_20 = (a3_64 * a3_64) & 0xFFFFFULL;
                        u64 K_20 = (a1_sq_b3_2 + a3_64 * a3_64) & 0xFFFFFULL;
                        u64 P0_20 = (qb2_20 * a3sq_20 + b3sq_D_20 * K_20) & 0xFFFFFULL;
                        if (!is_sq_mod2_20(P0_20)) continue;
                        RUN_STAGE12_FOR_A3(a3v);
                    }
                }
            }
        } else if (n_bk == 9) {
            /* b3 == 1 (mod 3) outside Regime 2 a1 in {2,6}: O(1) a3 % 9 bucketing (33.33% incremental kill) */
            for (int bk = 0; bk < 9; bk++) {
                if (!p1_ok[bk]) continue;
                int len = bk_len[bk];
                if (len == 0) continue;
                const u32 *arr = bk_buf + bk_off[bk];
                if ((u64)arr[0] * (u64)arr[0] > a3_sq_cap) continue;
                int n_eff = bsearch_a3_sq(arr, len, a3_sq_cap);
                for (int idx = 0; idx < n_eff; idx++) {
                    u32 a3v = arr[idx];
                    if (use_c2_16) {
                        u64 a3_64 = (u64)a3v;
                        u64 a3sq_16 = (a3_64 * a3_64) & 0xFFFFULL;
                        u64 K_16 = (a1_sq_b3_2 + a3_64 * a3_64) & 0xFFFFULL;
                        u64 Cc_16 = ((qb2_20 & 0xFFFFULL) * a3sq_16 + (b3sq_D_20 & 0xFFFFULL) * K_16) & 0xFFFFULL;
                        if (!is_sq_mod2_16(Cc_16)) continue;
                    }
                    RUN_STAGE12_FOR_A3(a3v);
                }
            }
        } else {
            /* Flat sorted loop (either b3 % 3 != 1 outside Regime 2, or naive selftest mode flags==1) */
            int n_eff = bsearch_a3_sq(a3_arr, n_a3, a3_sq_cap);
            for (int idx = 0; idx < n_eff; idx++) {
                u32 a3v = a3_arr[idx];
                if (use_p1_9 && !p1_ok[a3v % 9U]) continue;
                if (use_p0_20) {
                    u64 a3_64 = (u64)a3v;
                    u64 a3sq_20 = (a3_64 * a3_64) & 0xFFFFFULL;
                    u64 K_20 = (a1_sq_b3_2 + a3_64 * a3_64) & 0xFFFFFULL;
                    u64 P0_20 = (qb2_20 * a3sq_20 + b3sq_D_20 * K_20) & 0xFFFFFULL;
                    if (!is_sq_mod2_20(P0_20)) continue;
                } else if (use_c2_16) {
                    u64 a3_64 = (u64)a3v;
                    u64 a3sq_16 = (a3_64 * a3_64) & 0xFFFFULL;
                    u64 K_16 = (a1_sq_b3_2 + a3_64 * a3_64) & 0xFFFFULL;
                    u64 Cc_16 = ((qb2_20 & 0xFFFFULL) * a3sq_16 + (b3sq_D_20 & 0xFFFFULL) * K_16) & 0xFFFFULL;
                    if (!is_sq_mod2_16(Cc_16)) continue;
                }
                RUN_STAGE12_FOR_A3(a3v);
            }
        }

        #undef RUN_STAGE12_FOR_A3
    }

    *out_qs_passed = qs_passed;
    *out_tuples = tuples_tested;
    return surv_cnt;
}
