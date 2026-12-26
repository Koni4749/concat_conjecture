/*
 * Exact 32-bit/64-bit 12-prime modular quadratic-residue sieve for one-digit
 * mixed-sign singletons (handles arbitrarily large bit-width discriminants
 * d0(q) = A_d*q^2 + B_d*q + C_d with zero multi-precision arithmetic and zero overflow).
 */
#include <stdint.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

#define N_QR_PRIMES 12

static const uint32_t QR_PRIMES[N_QR_PRIMES] = {
    3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43
};
static uint8_t is_qr_tbl[N_QR_PRIMES][44];
static int qr12_inited = 0;

EXPORT int init_qr12(void) {
    if (qr12_inited) return N_QR_PRIMES;
    for (int i = 0; i < N_QR_PRIMES; i++) {
        uint32_t p = QR_PRIMES[i];
        for (uint32_t r = 0; r < p; r++) is_qr_tbl[i][r] = 0;
        for (uint32_t x = 0; x < p; x++) {
            is_qr_tbl[i][(x * x) % p] = 1;
        }
    }
    qr12_inited = 1;
    return N_QR_PRIMES;
}

/*
 * Tests q in [0, q_count) for (a_p[i]*q^2 + b_p[i]*q + c_p[i]) % p being a QR
 * for all 12 primes p in QR_PRIMES. Records surviving q into out_q[0..max_out-1]
 * and returns total survivor count (caller asserts return <= max_out).
 */
EXPORT int sieve_quad_12p(
    uint32_t q_count,
    const uint32_t *a_p,
    const uint32_t *b_p,
    const uint32_t *c_p,
    uint32_t *out_q,
    int max_out
) {
    if (!qr12_inited) init_qr12();
    int cnt = 0;
    for (uint32_t q = 0; q < q_count; q++) {
        int ok = 1;
        for (int i = 0; i < N_QR_PRIMES; i++) {
            uint32_t p = QR_PRIMES[i];
            uint32_t qm = q % p;
            uint32_t val = (a_p[i] * qm * qm + b_p[i] * qm + c_p[i]) % p;
            if (!is_qr_tbl[i][val]) {
                ok = 0;
                break;
            }
        }
        if (ok) {
            if (cnt < max_out) out_q[cnt] = q;
            cnt++;
        }
    }
    return cnt;
}
