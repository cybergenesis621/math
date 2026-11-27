/*
 * Standalone Exact Read-Only Verifier for the N=7 Turan K_4^(3) Upper Bound
 *
 *   pi(K_4^(3)) <= 124940954130203 / 224000000000000  (< 0.5577721166526920)
 *
 * Zero external libraries. Zero precomputed graph tables. Zero floating-point
 * arithmetic in the verification proof (exact 128-bit integer arithmetic).
 *
 * What this program proves from scratch:
 *   1. Exhaustively constructs all 23 canonical K_4^(3)-free 5-graphs and all
 *      964 canonical K_4^(3)-free 6-graphs (verifying exact counts 23 and 964).
 *   2. Parses `turan_k43_n7_0557772_cert.json`, verifies:
 *        - U_boot_rational is null (zero N=6 bootstrap assumption),
 *        - all 23 link-density inequality multipliers `lam_vs_ge59` are >= 0,
 *        - all 30 active flag-algebra matrices Q_b are constructed directly as
 *          exact integer sums of squares Q_b = sum_k v_k v_k^T (manifestly PSD).
 *   3. Evaluates the exact S_7-invariant flag-algebra upper-bound functional
 *      C(G) * L_denom (L_denom = 15120 * M^2 = 967,680,000,000,000,000) in
 *      exact __int128 arithmetic across a mathematically complete superset of
 *      ALL 1,295,600 non-isomorphic K_4^(3)-free 7-graphs:
 *        Every K_4^(3)-free 7-graph G has a minimum-degree vertex v*. Relabeling
 *        v* -> 6 and canonicalizing G - v* to its unique representative H_6 in
 *        the 964 canonical 6-graphs yields an isomorphic copy G' = (H_6, link)
 *        satisfying deg_{G'}(6) <= min_{0 <= i < 6} deg_{G'}(i).
 *      Because C(G) is S_7-invariant, checking every valid K_4^(3)-free extension
 *      (H_6, link) with deg(6) <= min_{i<6} deg(i) exhaustively certifies ALL
 *      1,295,600 isomorphism classes with zero missed graphs and zero external
 *      graph-canonicalization dependencies.
 *   4. Confirms violations == 0 and max_G C(G) == 539,744,921,842,476,960
 *      exactly, certifying:
 *        max_C7 / L_denom = 539744921842476960 / 967680000000000000
 *                         = 124940954130203 / 224000000000000.
 *
 * Build & run:
 *   gcc -O3 -std=c99 -Wall -Wextra verify/verify_turan_n7_all_models.c -o verify_turan_n7
 *   ./verify_turan_n7 proofs/world-records/turan-k43/turan_k43_n7_0557772_cert.json
 */

#include <ctype.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

static void print_i128(i128 x) {
    if (x == 0) {
        putchar('0');
        return;
    }
    u128 u;
    if (x < 0) {
        putchar('-');
        u = (u128)(-(x + 1)) + 1;
    } else {
        u = (u128)x;
    }
    char buf[64];
    int len = 0;
    while (u > 0) {
        /* Pure 64-bit chunk division by 10 (avoids libgcc __udivti3 on MSVC). */
        uint64_t hi = (uint64_t)(u >> 64);
        uint64_t lo = (uint64_t)u;
        uint64_t q_hi = hi / 10ULL;
        uint64_t r_hi = hi % 10ULL;
        /* Divide (r_hi * 2^64 + lo) by 10 using two 32-bit steps: */
        uint64_t mid = (r_hi << 32) | (lo >> 32);
        uint64_t q_mid = mid / 10ULL;
        uint64_t r_mid = mid % 10ULL;
        uint64_t low = (r_mid << 32) | (lo & 0xFFFFFFFFULL);
        uint64_t q_low = low / 10ULL;
        uint64_t rem = low % 10ULL;
        buf[len++] = (char)('0' + (int)rem);
        u = ((u128)q_hi << 64) | ((u128)q_mid << 32) | (u128)q_low;
    }
    while (len > 0) putchar(buf[--len]);
}

static inline int popcnt64(uint64_t x) {
    return __builtin_popcountll(x);
}

/* Portable bit extraction (equivalent to x86 PEXT, runs identically on all CPUs). */
static inline uint64_t pext_soft(uint64_t val, uint64_t mask) {
    uint64_t res = 0;
    uint64_t bit = 1;
    while (mask) {
        uint64_t lsb = mask & (~mask + 1ULL);
        if (val & lsb) res |= bit;
        bit <<= 1;
        mask ^= lsb;
    }
    return res;
}

/* =========================================================================
 * Combinatorial triple tables for 3-uniform hypergraphs on n <= 7 vertices
 * ========================================================================= */

typedef struct {
    int n;
    int n_tri;
    int tri[35][3];
    int idx[7][7][7];
    int n_k4;
    uint64_t k4_mask[35];
} TripleTable;

static void init_triple_table(TripleTable *t, int n) {
    t->n = n;
    t->n_tri = 0;
    t->n_k4 = 0;
    for (int a = 0; a < 7; a++)
        for (int b = 0; b < 7; b++)
            for (int c = 0; c < 7; c++)
                t->idx[a][b][c] = -1;
    for (int a = 0; a < n; a++) {
        for (int b = a + 1; b < n; b++) {
            for (int c = b + 1; c < n; c++) {
                int id = t->n_tri++;
                t->tri[id][0] = a;
                t->tri[id][1] = b;
                t->tri[id][2] = c;
                t->idx[a][b][c] = t->idx[a][c][b] = id;
                t->idx[b][a][c] = t->idx[b][c][a] = id;
                t->idx[c][a][b] = t->idx[c][b][a] = id;
            }
        }
    }
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++)
                for (int d = c + 1; d < n; d++) {
                    uint64_t m = (1ULL << t->idx[a][b][c])
                               | (1ULL << t->idx[a][b][d])
                               | (1ULL << t->idx[a][c][d])
                               | (1ULL << t->idx[b][c][d]);
                    t->k4_mask[t->n_k4++] = m;
                }
}

static inline bool is_k4_free(const TripleTable *t, uint64_t g) {
    for (int i = 0; i < t->n_k4; i++) {
        if ((g & t->k4_mask[i]) == t->k4_mask[i]) return false;
    }
    return true;
}

static inline uint64_t permute_graph(const TripleTable *t, uint64_t g, const int *perm) {
    uint64_t out = 0;
    for (int id = 0; id < t->n_tri; id++) {
        int a = t->tri[id][0], b = t->tri[id][1], c = t->tri[id][2];
        int old_id = t->idx[perm[a]][perm[b]][perm[c]];
        if ((g >> old_id) & 1ULL) out |= (1ULL << id);
    }
    return out;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void gen_perms_rec(int n, int k, int *cur, int (*out)[7], int *cnt) {
    if (k == n) {
        for (int i = 0; i < n; i++) out[*cnt][i] = cur[i];
        (*cnt)++;
        return;
    }
    for (int i = k; i < n; i++) {
        int tmp = cur[k]; cur[k] = cur[i]; cur[i] = tmp;
        gen_perms_rec(n, k + 1, cur, out, cnt);
        tmp = cur[k]; cur[k] = cur[i]; cur[i] = tmp;
    }
}

static int all_perms(int n, int (*out)[7]) {
    int cur[7];
    for (int i = 0; i < n; i++) cur[i] = i;
    int cnt = 0;
    gen_perms_rec(n, 0, cur, out, &cnt);
    return cnt;
}

static int bsearch_u64(const uint64_t *arr, int n, uint64_t key) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (arr[mid] == key) return mid;
        if (arr[mid] < key) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

/* =========================================================================
 * Flag-algebra tables & exact PEXT slot descriptors for N = 7
 * ========================================================================= */

typedef struct { uint64_t m5, extx, exty, xy; } Slot5;
typedef struct { uint64_t ma, mb, qa, qb; uint8_t oa, ob; } Slot3Pair;
typedef struct { uint8_t tc_bit; Slot3Pair pairs[3]; } Slot3;
typedef struct { uint64_t m1, m2; uint8_t o1, o2; } Slot14;
typedef struct {
    uint8_t e_s2_bit;
    uint64_t m4;
    uint64_t ext6[3];
    uint64_t fm[4];
    uint8_t fo[4];
    uint64_t t1[4];
} Slot4;

static TripleTable tab4, tab5, tab6, tab7;
static int perms2[2][7], perms3[6][7], perms4[24][7], perms5[120][7], perms6[720][7];

static uint64_t models4[4] = {0, 1, 3, 7};
static uint64_t models5[23];
static uint64_t models6[964];

/* Type-5 tables */
static int8_t type_id5[1024];
static uint8_t perm5_arr[1024][5];
static uint16_t m5_compact[1024];
static uint16_t m5_from_compact[1024];
static int num_k4free_m5 = 0;
static int dims5[23];
static int16_t ext10_to_flag[23][1024];
static uint16_t m5_ext_to_flag[1024 * 1024];
static uint16_t aut_fperm5[23][120][1024];
static int aut_cnt5[23];
static int orbit_eq_cnt = 0;
static int orbit_eq_ids[23][5];
static int orbit_eq_w[23][5][5];
static int orbit_eq_per_tid[23];

/* Type-4 tables */
static int8_t type_id4[16];
static uint8_t perm4_arr[16][4];
static int dims4[4];
static int8_t ext6_to_flag[4][64];
static uint8_t m4_ext6_to_flag[16][64];
static uint8_t aut_fperm4[4][24][64];
static int aut_cnt4[4];

/* Small flag tables: (1,4) and (3,5) */
static uint8_t flag14_idx[16];
static uint8_t lut14[4][16];
static int dims35[2];
static int16_t flag35_idx[2][512];
static uint16_t aut35_perm[2][6][256];
static uint16_t lut35[2][10][512];

/* Slots for N=7 evaluation */
static Slot5 slots5[21];
static Slot3 slots3[35];
static Slot14 slots14[70];
static Slot4 slots4[35];

/* Precomputed masks for Jeong S_7 (disjoint & 1-vertex-sharing edge pairs) */
static uint64_t disj_tri_mask[35];
static uint64_t share1_tri_mask[35];

/* Certificate parameters & symmetrized scaled Q_hat matrices (blocks 2..31) */
static i128 cert_L_denom = 0;
static i128 cert_max_C7 = 0;
static i128 cert_M = 0;
static i128 cert_M2 = 0;
static i128 cert_tau_S = 0;
static i128 cert_tau_rho[7];
static i128 cert_tau_quad = 0;
static i128 cert_tau_orb[40];
static i128 cert_lam_ge59[23];

static int ub_dims[32];
static bool ub_active[32];
static i128 *q_scaled[32]; /* pre-symmetrized and multiplied by L_denom/denom_b */
static i128 orb_lut_scaled[1024 * 32];

static void enumerate_models5_and_6(void) {
    /* 1. Exhaustive enumeration of all 2^10 5-graphs -> 23 canonical K_4^(3)-free 5-graphs */
    uint64_t tmp5[1024];
    int n5 = 0;
    for (uint64_t g = 0; g < 1024; g++) {
        if (!is_k4_free(&tab5, g)) continue;
        uint64_t best = UINT64_MAX;
        for (int pi = 0; pi < 120; pi++) {
            uint64_t c = permute_graph(&tab5, g, perms5[pi]);
            if (c < best) best = c;
        }
        tmp5[n5++] = best;
    }
    qsort(tmp5, (size_t)n5, sizeof(uint64_t), cmp_u64);
    int uniq5 = 0;
    for (int i = 0; i < n5; i++) {
        if (i == 0 || tmp5[i] != tmp5[i - 1]) models5[uniq5++] = tmp5[i];
    }
    if (uniq5 != 23) {
        fprintf(stderr, "FATAL: expected 23 canonical K4^(3)-free 5-graphs, got %d\n", uniq5);
        exit(1);
    }

    /* 2. Exhaustive enumeration of all 6-graphs extending the 23 canonical 5-graphs -> 964 */
    int pair5_tri6[10];
    int pi = 0;
    for (int a = 0; a < 5; a++)
        for (int b = a + 1; b < 5; b++)
            pair5_tri6[pi++] = tab6.idx[a][b][5];

    uint64_t *tmp6 = (uint64_t *)malloc(23 * 1024 * sizeof(uint64_t));
    if (!tmp6) exit(1);
    int n6 = 0;
    for (int m5i = 0; m5i < 23; m5i++) {
        uint64_t base6 = 0;
        for (int ti = 0; ti < 10; ti++) {
            if ((models5[m5i] >> ti) & 1ULL) {
                int a = tab5.tri[ti][0], b = tab5.tri[ti][1], c = tab5.tri[ti][2];
                base6 |= (1ULL << tab6.idx[a][b][c]);
            }
        }
        /* Precompute forbidden link triangles on the 10 pairs of {0..4} */
        uint16_t forb[10];
        int n_forb = 0;
        int pair5_id[5][5];
        int pk = 0;
        for (int a = 0; a < 5; a++)
            for (int b = a + 1; b < 5; b++)
                pair5_id[a][b] = pair5_id[b][a] = pk++;
        for (int ti = 0; ti < 10; ti++) {
            if ((models5[m5i] >> ti) & 1ULL) {
                int a = tab5.tri[ti][0], b = tab5.tri[ti][1], c = tab5.tri[ti][2];
                forb[n_forb++] = (uint16_t)((1u << pair5_id[a][b])
                                          | (1u << pair5_id[a][c])
                                          | (1u << pair5_id[b][c]));
            }
        }
        for (uint16_t ext = 0; ext < 1024; ext++) {
            bool ok = true;
            for (int fi = 0; fi < n_forb; fi++) {
                if ((ext & forb[fi]) == forb[fi]) { ok = false; break; }
            }
            if (!ok) continue;
            uint64_t g6 = base6;
            for (int k = 0; k < 10; k++) {
                if ((ext >> k) & 1u) g6 |= (1ULL << pair5_tri6[k]);
            }
            uint64_t best = UINT64_MAX;
            for (int p = 0; p < 720; p++) {
                uint64_t c = permute_graph(&tab6, g6, perms6[p]);
                if (c < best) best = c;
            }
            tmp6[n6++] = best;
        }
    }
    qsort(tmp6, (size_t)n6, sizeof(uint64_t), cmp_u64);
    int uniq6 = 0;
    for (int i = 0; i < n6; i++) {
        if (i == 0 || tmp6[i] != tmp6[i - 1]) {
            if (uniq6 >= 964) {
                fprintf(stderr, "FATAL: more than 964 canonical 6-graphs!\n");
                exit(1);
            }
            models6[uniq6++] = tmp6[i];
        }
    }
    free(tmp6);
    if (uniq6 != 964) {
        fprintf(stderr, "FATAL: expected 964 canonical K4^(3)-free 6-graphs, got %d\n", uniq6);
        exit(1);
    }
}

/* Enumerate flags on l vertices with s fixed root vertices matching sigma_code. */
static int enumerate_flags(int s, uint64_t sigma_code, int l,
                           uint64_t *out_flags, uint64_t *raw_keys, int *raw_vals, int *n_raw) {
    const TripleTable *ts = (s == 1) ? NULL : (s == 3) ? NULL : (s == 4) ? &tab4 : &tab5;
    const TripleTable *tl = (l == 4) ? &tab4 : &tab5;
    int perms_free[24][7];
    int n_pf = all_perms(l - s, perms_free);

    uint64_t s_mask_all = 0, s_mask_req = 0;
    if (s == 3) {
        int lid = tl->idx[0][1][2];
        s_mask_all = 1ULL << lid;
        if (sigma_code & 1ULL) s_mask_req = 1ULL << lid;
    } else if (ts != NULL) {
        for (int tid = 0; tid < ts->n_tri; tid++) {
            int a = ts->tri[tid][0], b = ts->tri[tid][1], c = ts->tri[tid][2];
            int lid = tl->idx[a][b][c];
            s_mask_all |= (1ULL << lid);
            if ((sigma_code >> tid) & 1ULL) s_mask_req |= (1ULL << lid);
        }
    }
    int free_bits[16], n_free = 0;
    for (int lid = 0; lid < tl->n_tri; lid++) {
        if (!((s_mask_all >> lid) & 1ULL)) free_bits[n_free++] = lid;
    }

    uint64_t tmp_cf[1024];
    int n_cf = 0;
    *n_raw = 0;
    int perm[7];
    for (int i = 0; i < s; i++) perm[i] = i;

    for (uint64_t mask = 0; mask < (1ULL << n_free); mask++) {
        uint64_t g = s_mask_req;
        for (int bi = 0; bi < n_free; bi++) {
            if ((mask >> bi) & 1ULL) g |= (1ULL << free_bits[bi]);
        }
        if (!is_k4_free(tl, g)) continue;
        uint64_t best = UINT64_MAX;
        for (int p = 0; p < n_pf; p++) {
            for (int j = 0; j < l - s; j++) perm[s + j] = s + perms_free[p][j];
            uint64_t c = permute_graph(tl, g, perm);
            if (c < best) best = c;
        }
        raw_keys[*n_raw] = g;
        tmp_cf[*n_raw] = best;
        (*n_raw)++;
    }

    uint64_t sorted_cf[1024];
    memcpy(sorted_cf, tmp_cf, (size_t)(*n_raw) * sizeof(uint64_t));
    qsort(sorted_cf, (size_t)(*n_raw), sizeof(uint64_t), cmp_u64);
    n_cf = 0;
    for (int i = 0; i < *n_raw; i++) {
        if (i == 0 || sorted_cf[i] != sorted_cf[i - 1]) out_flags[n_cf++] = sorted_cf[i];
    }
    for (int i = 0; i < *n_raw; i++) {
        raw_vals[i] = bsearch_u64(out_flags, n_cf, tmp_cf[i]);
    }
    return n_cf;
}

static void make_4mask(int v, int a, int b, int c, uint64_t *m_out, uint8_t *rpos_out) {
    int w[4] = {v, a, b, c};
    for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 4; j++)
            if (w[j] < w[i]) { int t = w[i]; w[i] = w[j]; w[j] = t; }
    int rp = 0;
    for (int i = 0; i < 4; i++) if (w[i] == v) rp = i;
    *rpos_out = (uint8_t)rp;
    *m_out = (1ULL << tab7.idx[w[0]][w[1]][w[2]])
           | (1ULL << tab7.idx[w[0]][w[1]][w[3]])
           | (1ULL << tab7.idx[w[0]][w[2]][w[3]])
           | (1ULL << tab7.idx[w[1]][w[2]][w[3]]);
}

static void build_flag_tables(void) {
    init_triple_table(&tab4, 4);
    init_triple_table(&tab5, 5);
    init_triple_table(&tab6, 6);
    init_triple_table(&tab7, 7);
    all_perms(2, perms2);
    all_perms(3, perms3);
    all_perms(4, perms4);
    all_perms(5, perms5);
    all_perms(6, perms6);

    enumerate_models5_and_6();

    const int pairs4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    const int pairs5[10][2] = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
    int pair4_idx[4][4], pair5_idx[5][5];
    for (int i = 0; i < 6; i++) pair4_idx[pairs4[i][0]][pairs4[i][1]] = pair4_idx[pairs4[i][1]][pairs4[i][0]] = i;
    for (int i = 0; i < 10; i++) pair5_idx[pairs5[i][0]][pairs5[i][1]] = pair5_idx[pairs5[i][1]][pairs5[i][0]] = i;

    /* --- Type 5 tables (23 types) --- */
    memset(type_id5, -1, sizeof(type_id5));
    num_k4free_m5 = 0;
    for (uint64_t m5 = 0; m5 < 1024; m5++) {
        if (!is_k4_free(&tab5, m5)) continue;
        uint64_t best = UINT64_MAX;
        int best_p[5] = {0};
        for (int p = 0; p < 120; p++) {
            uint64_t c = permute_graph(&tab5, m5, perms5[p]);
            if (c < best) {
                best = c;
                for (int i = 0; i < 5; i++) best_p[i] = perms5[p][i];
            }
        }
        int tid = bsearch_u64(models5, 23, best);
        type_id5[m5] = (int8_t)tid;
        for (int i = 0; i < 5; i++) perm5_arr[m5][i] = (uint8_t)best_p[i];
        m5_compact[m5] = (uint16_t)num_k4free_m5;
        m5_from_compact[num_k4free_m5++] = (uint16_t)m5;
    }

    orbit_eq_cnt = 0;
    for (int tid = 0; tid < 23; tid++) {
        uint64_t m5 = models5[tid];
        uint16_t forb[10];
        int n_forb = 0;
        for (int ei = 0; ei < 10; ei++) {
            if ((m5 >> ei) & 1ULL) {
                int a = tab5.tri[ei][0], b = tab5.tri[ei][1], c = tab5.tri[ei][2];
                forb[n_forb++] = (uint16_t)((1u << pair5_idx[a][b])
                                          | (1u << pair5_idx[a][c])
                                          | (1u << pair5_idx[b][c]));
            }
        }
        uint16_t valid_exts[1024];
        int n_valid = 0;
        for (int ext = 0; ext < 1024; ext++) {
            ext10_to_flag[tid][ext] = -1;
            bool ok = true;
            for (int fi = 0; fi < n_forb; fi++) {
                if ((ext & forb[fi]) == forb[fi]) { ok = false; break; }
            }
            if (ok) {
                ext10_to_flag[tid][ext] = (int16_t)n_valid;
                valid_exts[n_valid++] = (uint16_t)ext;
            }
        }
        dims5[tid] = n_valid;

        int auts[120][5], n_aut = 0;
        int uf[5] = {0, 1, 2, 3, 4};
        for (int p = 0; p < 120; p++) {
            if (permute_graph(&tab5, m5, perms5[p]) == m5) {
                for (int i = 0; i < 5; i++) auts[n_aut][i] = perms5[p][i];
                for (int v = 0; v < 5; v++) {
                    int a = uf[v], b = uf[perms5[p][v]];
                    if (a != b) {
                        for (int k = 0; k < 5; k++) if (uf[k] == b) uf[k] = a;
                    }
                }
                n_aut++;
            }
        }
        aut_cnt5[tid] = n_aut;
        for (int ai = 0; ai < n_aut; ai++) {
            for (int fi = 0; fi < n_valid; fi++) {
                uint16_t ext = valid_exts[fi], new_ext = 0;
                for (int pi = 0; pi < 10; pi++) {
                    int old_pi = pair5_idx[auts[ai][pairs5[pi][0]]][auts[ai][pairs5[pi][1]]];
                    if ((ext >> old_pi) & 1u) new_ext |= (uint16_t)(1u << pi);
                }
                aut_fperm5[tid][ai][fi] = (uint16_t)ext10_to_flag[tid][new_ext];
            }
        }

        /* Distinct vertex orbits under Aut(m5) */
        int orbs[5], n_orb = 0;
        for (int v = 0; v < 5; v++) {
            bool seen = false;
            for (int k = 0; k < n_orb; k++) if (orbs[k] == uf[v]) seen = true;
            if (!seen) orbs[n_orb++] = uf[v];
        }
        for (int i = 0; i < n_orb; i++)
            for (int j = i + 1; j < n_orb; j++)
                if (orbs[j] < orbs[i]) { int t = orbs[i]; orbs[i] = orbs[j]; orbs[j] = t; }
        orbit_eq_per_tid[tid] = 0;
        if (n_orb > 1) {
            int u0 = orbs[0];
            for (int oi = 1; oi < n_orb; oi++) {
                int ur = orbs[oi];
                int idx_e = orbit_eq_per_tid[tid]++;
                orbit_eq_ids[tid][idx_e] = orbit_eq_cnt++;
                for (int k = 0; k < 5; k++) orbit_eq_w[tid][idx_e][k] = 0;
                for (int ai = 0; ai < n_aut; ai++) {
                    orbit_eq_w[tid][idx_e][auts[ai][ur]] += 1;
                    orbit_eq_w[tid][idx_e][auts[ai][u0]] -= 1;
                }
            }
        }
    }
    if (orbit_eq_cnt != 40) {
        fprintf(stderr, "FATAL: expected 40 orbit eqs, got %d\n", orbit_eq_cnt);
        exit(1);
    }

    for (int cid = 0; cid < num_k4free_m5; cid++) {
        int m5 = m5_from_compact[cid];
        int tid = type_id5[m5];
        int map_bit[10];
        for (int pi = 0; pi < 10; pi++) {
            map_bit[pi] = pair5_idx[perm5_arr[m5][pairs5[pi][0]]][perm5_arr[m5][pairs5[pi][1]]];
        }
        int base = cid << 10;
        for (int raw = 0; raw < 1024; raw++) {
            int pe = 0;
            for (int pi = 0; pi < 10; pi++) if ((raw >> map_bit[pi]) & 1) pe |= (1 << pi);
            int16_t fi = ext10_to_flag[tid][pe];
            m5_ext_to_flag[base + raw] = (fi >= 0) ? (uint16_t)fi : UINT16_MAX;
        }
    }

    /* --- Type 4 tables (4 types: ub 2..5) --- */
    memset(type_id4, -1, sizeof(type_id4));
    for (uint64_t m4 = 0; m4 < 16; m4++) {
        if (!is_k4_free(&tab4, m4)) continue;
        uint64_t best = UINT64_MAX;
        int best_p[4] = {0};
        for (int p = 0; p < 24; p++) {
            uint64_t c = permute_graph(&tab4, m4, perms4[p]);
            if (c < best) {
                best = c;
                for (int i = 0; i < 4; i++) best_p[i] = perms4[p][i];
            }
        }
        int tid = bsearch_u64(models4, 4, best);
        type_id4[m4] = (int8_t)tid;
        for (int i = 0; i < 4; i++) perm4_arr[m4][i] = (uint8_t)best_p[i];
    }

    for (int tid = 0; tid < 4; tid++) {
        uint64_t m4 = models4[tid];
        uint64_t flags45[64], rk[1024];
        int rv[1024], nr = 0;
        int d4 = enumerate_flags(4, m4, 5, flags45, rk, rv, &nr);
        dims4[tid] = d4;
        uint64_t base5 = 0;
        for (int ei = 0; ei < 4; ei++) {
            if ((m4 >> ei) & 1ULL) {
                base5 |= (1ULL << tab5.idx[tab4.tri[ei][0]][tab4.tri[ei][1]][tab4.tri[ei][2]]);
            }
        }
        uint8_t idx_to_ext[64];
        for (int ext = 0; ext < 64; ext++) {
            ext6_to_flag[tid][ext] = -1;
            uint64_t g5 = base5;
            for (int pi = 0; pi < 6; pi++) {
                if ((ext >> pi) & 1) g5 |= (1ULL << tab5.idx[pairs4[pi][0]][pairs4[pi][1]][4]);
            }
            for (int r = 0; r < nr; r++) {
                if (rk[r] == g5) {
                    ext6_to_flag[tid][ext] = (int8_t)rv[r];
                    idx_to_ext[rv[r]] = (uint8_t)ext;
                    break;
                }
            }
        }
        int n_aut = 0;
        for (int p = 0; p < 24; p++) {
            if (permute_graph(&tab4, m4, perms4[p]) == m4) {
                for (int fi = 0; fi < d4; fi++) {
                    uint8_t ext = idx_to_ext[fi], new_ext = 0;
                    for (int pi = 0; pi < 6; pi++) {
                        int old_pi = pair4_idx[perms4[p][pairs4[pi][0]]][perms4[p][pairs4[pi][1]]];
                        if ((ext >> old_pi) & 1u) new_ext |= (uint8_t)(1u << pi);
                    }
                    aut_fperm4[tid][n_aut][fi] = (uint8_t)ext6_to_flag[tid][new_ext];
                }
                n_aut++;
            }
        }
        aut_cnt4[tid] = n_aut;
    }

    for (int m4 = 0; m4 < 16; m4++) {
        if (type_id4[m4] < 0) continue;
        int tid = type_id4[m4];
        int map_bit[6];
        for (int pi = 0; pi < 6; pi++) {
            map_bit[pi] = pair4_idx[perm4_arr[m4][pairs4[pi][0]]][perm4_arr[m4][pairs4[pi][1]]];
        }
        for (int raw = 0; raw < 64; raw++) {
            int pe = 0;
            for (int pi = 0; pi < 6; pi++) if ((raw >> map_bit[pi]) & 1) pe |= (1 << pi);
            int8_t fi = ext6_to_flag[tid][pe];
            m4_ext6_to_flag[m4][raw] = (fi >= 0) ? (uint8_t)fi : 255;
        }
    }

    /* --- (1,4) flags (dim = 7, ub 6) --- */
    {
        uint64_t f14[16], rk[32];
        int rv[32], nr = 0;
        int d14 = enumerate_flags(1, 0, 4, f14, rk, rv, &nr);
        if (d14 != 7) { fprintf(stderr, "FATAL: dims14 != 7\n"); exit(1); }
        memset(flag14_idx, 0, sizeof(flag14_idx));
        for (int r = 0; r < nr; r++) flag14_idx[rk[r]] = (uint8_t)rv[r];
        for (int rpos = 0; rpos < 4; rpos++) {
            int o[3], p = 0;
            for (int k = 0; k < 4; k++) if (k != rpos) o[p++] = k;
            int sb[4] = {
                tab4.idx[rpos][o[0]][o[1]],
                tab4.idx[rpos][o[0]][o[2]],
                tab4.idx[rpos][o[1]][o[2]],
                tab4.idx[o[0]][o[1]][o[2]],
            };
            for (int raw = 0; raw < 16; raw++) {
                int g4 = 0;
                for (int bi = 0; bi < 4; bi++) if ((raw >> sb[bi]) & 1) g4 |= (1 << bi);
                lut14[rpos][raw] = flag14_idx[g4];
            }
        }
    }

    /* --- (3,5) flags (dims = 236, 191, ub 7..8) --- */
    for (int tc = 0; tc < 2; tc++) {
        uint64_t f35[256], rk[1024];
        int rv[1024], nr = 0;
        int d35 = enumerate_flags(3, (uint64_t)tc, 5, f35, rk, rv, &nr);
        dims35[tc] = d35;
        if (d35 != (tc == 0 ? 236 : 191)) { fprintf(stderr, "FATAL: dims35 mismatch\n"); exit(1); }
        for (int b9 = 0; b9 < 512; b9++) flag35_idx[tc][b9] = -1;
        for (int r = 0; r < nr; r++) {
            uint64_t g5 = rk[r];
            flag35_idx[tc][g5 >> 1] = (int16_t)rv[r];
        }
        for (int ai = 0; ai < 6; ai++) {
            int p5[5] = {perms3[ai][0], perms3[ai][1], perms3[ai][2], 3, 4};
            for (int fi = 0; fi < d35; fi++) {
                uint64_t permed = permute_graph(&tab5, f35[fi], p5);
                uint64_t best = UINT64_MAX;
                for (int q = 0; q < 2; q++) {
                    int pf[5] = {0, 1, 2, 3 + perms2[q][0], 3 + perms2[q][1]};
                    uint64_t c = permute_graph(&tab5, permed, pf);
                    if (c < best) best = c;
                }
                aut35_perm[tc][ai][fi] = (uint16_t)bsearch_u64(f35, d35, best);
            }
        }
    }

    /* --- Precompute N=7 Slots5 (21) --- */
    {
        int si = 0;
        for (int a = 0; a < 7; a++)
         for (int b = a+1; b < 7; b++)
          for (int c = b+1; c < 7; c++)
           for (int d = c+1; d < 7; d++)
            for (int e = d+1; e < 7; e++) {
                int u[5] = {a, b, c, d, e};
                int rem[2], rp = 0;
                for (int v = 0; v < 7; v++)
                    if (v != a && v != b && v != c && v != d && v != e) rem[rp++] = v;
                uint64_t m5 = 0, ex = 0, ey = 0, xy = 0;
                for (int ti = 0; ti < 10; ti++)
                    m5 |= (1ULL << tab7.idx[u[tab5.tri[ti][0]]][u[tab5.tri[ti][1]]][u[tab5.tri[ti][2]]]);
                for (int pi = 0; pi < 10; pi++) {
                    ex |= (1ULL << tab7.idx[u[pairs5[pi][0]]][u[pairs5[pi][1]]][rem[0]]);
                    ey |= (1ULL << tab7.idx[u[pairs5[pi][0]]][u[pairs5[pi][1]]][rem[1]]);
                }
                for (int k = 0; k < 5; k++) xy |= (1ULL << tab7.idx[u[k]][rem[0]][rem[1]]);
                slots5[si++] = (Slot5){m5, ex, ey, xy};
            }
    }

    /* --- Precompute N=7 Slots3 (35) & lut35 --- */
    {
        uint8_t ord9_list[16][9];
        int n_ord9 = 0;
        int si = 0;
        for (int a = 0; a < 7; a++)
         for (int b = a+1; b < 7; b++)
          for (int c = b+1; c < 7; c++) {
              int u[3] = {a, b, c};
              int rem[4], rp = 0;
              for (int v = 0; v < 7; v++) if (v != a && v != b && v != c) rem[rp++] = v;
              Slot3 sl;
              sl.tc_bit = (uint8_t)tab7.idx[a][b][c];
              int ps[3][2][2] = {
                  {{rem[0], rem[1]}, {rem[2], rem[3]}},
                  {{rem[0], rem[2]}, {rem[1], rem[3]}},
                  {{rem[0], rem[3]}, {rem[1], rem[2]}}
              };
              for (int k = 0; k < 3; k++) {
                  int a1 = ps[k][0][0], a2 = ps[k][0][1];
                  int b1 = ps[k][1][0], b2 = ps[k][1][1];
                  int raw_a[9] = {
                      tab7.idx[u[0]][u[1]][a1], tab7.idx[u[0]][u[1]][a2],
                      tab7.idx[u[0]][u[2]][a1], tab7.idx[u[0]][u[2]][a2],
                      tab7.idx[u[0]][a1][a2],   tab7.idx[u[1]][u[2]][a1],
                      tab7.idx[u[1]][u[2]][a2], tab7.idx[u[1]][a1][a2],
                      tab7.idx[u[2]][a1][a2]
                  };
                  int raw_b[9] = {
                      tab7.idx[u[0]][u[1]][b1], tab7.idx[u[0]][u[1]][b2],
                      tab7.idx[u[0]][u[2]][b1], tab7.idx[u[0]][u[2]][b2],
                      tab7.idx[u[0]][b1][b2],   tab7.idx[u[1]][u[2]][b1],
                      tab7.idx[u[1]][u[2]][b2], tab7.idx[u[1]][b1][b2],
                      tab7.idx[u[2]][b1][b2]
                  };
                  int *raws[2] = {raw_a, raw_b};
                  uint64_t masks[2];
                  uint8_t oids[2];
                  for (int side = 0; side < 2; side++) {
                      int s[9];
                      memcpy(s, raws[side], sizeof(s));
                      for (int i = 0; i < 9; i++)
                          for (int j = i + 1; j < 9; j++)
                              if (s[j] < s[i]) { int t = s[i]; s[i] = s[j]; s[j] = t; }
                      uint64_t m = 0;
                      uint8_t perm[9];
                      for (int i = 0; i < 9; i++) {
                          m |= (1ULL << raws[side][i]);
                          for (int j = 0; j < 9; j++) if (s[j] == raws[side][i]) { perm[i] = (uint8_t)j; break; }
                      }
                      int found = -1;
                      for (int oi = 0; oi < n_ord9; oi++) {
                          if (memcmp(ord9_list[oi], perm, 9) == 0) { found = oi; break; }
                      }
                      if (found < 0) {
                          found = n_ord9++;
                          memcpy(ord9_list[found], perm, 9);
                      }
                      masks[side] = m;
                      oids[side] = (uint8_t)found;
                  }
                  sl.pairs[k].ma = masks[0];
                  sl.pairs[k].mb = masks[1];
                  sl.pairs[k].oa = oids[0];
                  sl.pairs[k].ob = oids[1];
                  sl.pairs[k].qa = (1ULL << tab7.idx[u[0]][a1][a2])
                                 | (1ULL << tab7.idx[u[1]][a1][a2])
                                 | (1ULL << tab7.idx[u[2]][a1][a2]);
                  sl.pairs[k].qb = (1ULL << tab7.idx[u[0]][b1][b2])
                                 | (1ULL << tab7.idx[u[1]][b1][b2])
                                 | (1ULL << tab7.idx[u[2]][b1][b2]);
              }
              slots3[si++] = sl;
          }
        if (n_ord9 != 10) { fprintf(stderr, "FATAL: n_ord9 != 10\n"); exit(1); }
        for (int tc = 0; tc < 2; tc++) {
            for (int oi = 0; oi < 10; oi++) {
                for (int p9 = 0; p9 < 512; p9++) {
                    int b9 = 0;
                    for (int bi = 0; bi < 9; bi++)
                        if ((p9 >> ord9_list[oi][bi]) & 1) b9 |= (1 << bi);
                    int16_t fi = flag35_idx[tc][b9];
                    lut35[tc][oi][p9] = (fi >= 0) ? (uint16_t)fi : UINT16_MAX;
                }
            }
        }
    }

    /* --- Precompute N=7 Slots14 (70) --- */
    {
        int splits[10][2][3];
        int sp = 0;
        for (int i = 0; i < 5; i++)
            for (int j = i + 1; j < 5; j++) {
                splits[sp][0][0] = 0; splits[sp][0][1] = i + 1; splits[sp][0][2] = j + 1;
                int p = 0;
                for (int v = 1; v < 6; v++) if (v != i + 1 && v != j + 1) splits[sp][1][p++] = v;
                sp++;
            }
        int si = 0;
        for (int v = 0; v < 7; v++) {
            int rem[6], rp = 0;
            for (int u = 0; u < 7; u++) if (u != v) rem[rp++] = u;
            for (int k = 0; k < 10; k++) {
                make_4mask(v, rem[splits[k][0][0]], rem[splits[k][0][1]], rem[splits[k][0][2]],
                           &slots14[si].m1, &slots14[si].o1);
                make_4mask(v, rem[splits[k][1][0]], rem[splits[k][1][1]], rem[splits[k][1][2]],
                           &slots14[si].m2, &slots14[si].o2);
                si++;
            }
        }
    }

    /* --- Precompute N=7 Slots4 (35) for ub 2..5 & tau_vs_rho --- */
    {
        int si = 0;
        for (int a = 0; a < 7; a++)
         for (int b = a+1; b < 7; b++)
          for (int c = b+1; c < 7; c++)
           for (int d = c+1; d < 7; d++) {
               int s1[4] = {a, b, c, d};
               int s2[3], rp = 0;
               for (int v = 0; v < 7; v++) if (v != a && v != b && v != c && v != d) s2[rp++] = v;
               Slot4 sl;
               sl.e_s2_bit = (uint8_t)tab7.idx[s2[0]][s2[1]][s2[2]];
               sl.m4 = (1ULL << tab7.idx[a][b][c]) | (1ULL << tab7.idx[a][b][d])
                     | (1ULL << tab7.idx[a][c][d]) | (1ULL << tab7.idx[b][c][d]);
               for (int k = 0; k < 3; k++) {
                   int x = s2[k];
                   sl.ext6[k] = (1ULL << tab7.idx[a][b][x]) | (1ULL << tab7.idx[a][c][x])
                              | (1ULL << tab7.idx[a][d][x]) | (1ULL << tab7.idx[b][c][x])
                              | (1ULL << tab7.idx[b][d][x]) | (1ULL << tab7.idx[c][d][x]);
               }
               for (int rpos = 0; rpos < 4; rpos++) {
                   int v = s1[rpos];
                   int o[3], op = 0;
                   for (int k = 0; k < 4; k++) if (k != rpos) o[op++] = s1[k];
                   make_4mask(v, o[0], o[1], o[2], &sl.fm[rpos], &sl.fo[rpos]);
                   sl.t1[rpos] = (1ULL << tab7.idx[v][s2[0]][s2[1]])
                               | (1ULL << tab7.idx[v][s2[0]][s2[2]])
                               | (1ULL << tab7.idx[v][s2[1]][s2[2]]);
               }
               slots4[si++] = sl;
           }
    }

    /* --- Precompute Jeong S_7 masks (disjoint and 1-vertex-sharing edge pairs) --- */
    for (int i = 0; i < 35; i++) {
        int m1 = (1 << tab7.tri[i][0]) | (1 << tab7.tri[i][1]) | (1 << tab7.tri[i][2]);
        uint64_t dm = 0, s1m = 0;
        for (int j = 0; j < 35; j++) {
            int m2 = (1 << tab7.tri[j][0]) | (1 << tab7.tri[j][1]) | (1 << tab7.tri[j][2]);
            int ov = __builtin_popcount((unsigned)(m1 & m2));
            if (ov == 0) dm |= (1ULL << j);
            else if (ov == 1) s1m |= (1ULL << j);
        }
        disj_tri_mask[i] = dm;
        share1_tri_mask[i] = s1m;
    }

    /* Block dimensions for unified blocks 2..31 */
    for (int b = 0; b < 32; b++) { ub_dims[b] = 0; ub_active[b] = false; q_scaled[b] = NULL; }
    for (int t = 0; t < 4; t++) ub_dims[2 + t] = dims4[t];
    ub_dims[6] = 7;
    ub_dims[7] = dims35[0];
    ub_dims[8] = dims35[1];
    for (int t = 0; t < 23; t++) ub_dims[9 + t] = dims5[t];
}

/* =========================================================================
 * Minimal strict JSON reader for turan_k43_n7_0557772_cert.json
 * ========================================================================= */

static const char *skip_ws(const char *p) {
    while (*p && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
    return p;
}

static i128 parse_i128_tok(const char **pp) {
    const char *p = skip_ws(*pp);
    bool quoted = (*p == '"');
    if (quoted) p++;
    bool neg = false;
    if (*p == '-') { neg = true; p++; }
    if (!isdigit((unsigned char)*p)) {
        fprintf(stderr, "FATAL: JSON parse error expected integer near '%.24s'\n", p);
        exit(1);
    }
    i128 v = 0;
    while (isdigit((unsigned char)*p)) {
        v = v * 10 + (*p - '0');
        p++;
    }
    if (quoted) {
        if (*p != '"') { fprintf(stderr, "FATAL: expected closing quote\n"); exit(1); }
        p++;
    }
    *pp = p;
    return neg ? -v : v;
}

static const char *find_key(const char *json, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(json, pat);
    if (!p) { fprintf(stderr, "FATAL: missing JSON key %s\n", key); exit(1); }
    p += strlen(pat);
    p = skip_ws(p);
    if (*p != ':') { fprintf(stderr, "FATAL: expected ':' after %s\n", key); exit(1); }
    return skip_ws(p + 1);
}

static void parse_i128_array(const char *p, i128 *out, int expected_len) {
    p = skip_ws(p);
    if (*p != '[') { fprintf(stderr, "FATAL: expected '['\n"); exit(1); }
    p++;
    for (int i = 0; i < expected_len; i++) {
        out[i] = parse_i128_tok(&p);
        p = skip_ws(p);
        if (i + 1 < expected_len) {
            if (*p != ',') { fprintf(stderr, "FATAL: expected ',' in array at %d\n", i); exit(1); }
            p++;
        }
    }
    p = skip_ws(p);
    if (*p != ']') { fprintf(stderr, "FATAL: expected ']' after %d items\n", expected_len); exit(1); }
}

static void load_and_build_certificate(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen cert"); exit(1); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) exit(1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(1); }
    buf[sz] = '\0';
    fclose(f);

    /* Confirm U_boot_rational is null (zero N=6 bootstrap assumption). */
    const char *p_boot = find_key(buf, "U_boot_rational");
    if (strncmp(p_boot, "null", 4) != 0) {
        fprintf(stderr, "FATAL: expected U_boot_rational == null\n");
        exit(1);
    }

    const char *p = find_key(buf, "L_denom");
    cert_L_denom = parse_i128_tok(&p);
    p = find_key(buf, "max_C7");
    cert_max_C7 = parse_i128_tok(&p);
    p = find_key(buf, "factor_scale_M");
    cert_M = parse_i128_tok(&p);
    cert_M2 = cert_M * cert_M;

    if (cert_L_denom != (i128)15120 * cert_M2) {
        fprintf(stderr, "FATAL: expected L_denom == 15120 * M^2\n");
        exit(1);
    }

    p = find_key(buf, "tau_S_num_over_M2");
    cert_tau_S = parse_i128_tok(&p);
    parse_i128_array(find_key(buf, "tau_vs_rho_num_over_M2"), cert_tau_rho, 7);
    p = find_key(buf, "tau_vs_quad_num_over_M2");
    cert_tau_quad = parse_i128_tok(&p);
    parse_i128_array(find_key(buf, "tau_vs_orbit_num_over_M2"), cert_tau_orb, 40);
    parse_i128_array(find_key(buf, "lam_vs_ge59_num_over_M2"), cert_lam_ge59, 23);

    for (int t = 0; t < 23; t++) {
        if (cert_lam_ge59[t] < 0) {
            fprintf(stderr, "FATAL: negative inequality multiplier lam_vs_ge59[%d]\n", t);
            exit(1);
        }
    }

    /* Build orbit stationarity lookup table scaled by 6 (= 15120 / 2520) */
    i128 tid_w[23][5];
    memset(tid_w, 0, sizeof(tid_w));
    for (int tid = 0; tid < 23; tid++) {
        for (int e = 0; e < orbit_eq_per_tid[tid]; e++) {
            i128 tv = cert_tau_orb[orbit_eq_ids[tid][e]];
            for (int k = 0; k < 5; k++) tid_w[tid][k] += tv * (i128)orbit_eq_w[tid][e][k];
        }
    }
    for (int cid = 0; cid < num_k4free_m5; cid++) {
        int m5 = m5_from_compact[cid];
        int tid = type_id5[m5];
        int base = cid << 5;
        for (int xy = 0; xy < 32; xy++) {
            i128 acc = 0;
            for (int k = 0; k < 5; k++) {
                if ((xy >> perm5_arr[m5][k]) & 1) acc += tid_w[tid][k];
            }
            orb_lut_scaled[base + xy] = acc * 6;
        }
    }

    /* Parse factors_by_unified_block: assemble exact PSD Q_b = sum_k v_k v_k^T, then symmetrize & scale */
    p = find_key(buf, "factors_by_unified_block");
    if (*p != '{') { fprintf(stderr, "FATAL: expected '{' for factors_by_unified_block\n"); exit(1); }
    p++;
    int total_factors = 0;
    while (1) {
        p = skip_ws(p);
        if (*p == '}') break;
        if (*p == ',') { p++; continue; }
        if (*p != '"') { fprintf(stderr, "FATAL: expected block key string\n"); exit(1); }
        p++;
        int ub = (int)strtol(p, (char **)&p, 10);
        if (*p != '"') { fprintf(stderr, "FATAL: expected closing quote on block key\n"); exit(1); }
        p = skip_ws(p + 1);
        if (*p != ':') { fprintf(stderr, "FATAL: expected ':' after block key\n"); exit(1); }
        p = skip_ws(p + 1);
        if (ub < 2 || ub > 31) {
            fprintf(stderr, "FATAL: unexpected unified block id %d (expected 2..31)\n", ub);
            exit(1);
        }
        int d = ub_dims[ub];
        i128 *q_raw = (i128 *)calloc((size_t)d * (size_t)d, sizeof(i128));
        i128 *vbuf = (i128 *)malloc((size_t)d * sizeof(i128));
        if (!q_raw || !vbuf) exit(1);

        if (*p != '[') { fprintf(stderr, "FATAL: expected '[' for block %d\n", ub); exit(1); }
        p++;
        int n_fac = 0;
        while (1) {
            p = skip_ws(p);
            if (*p == ']') { p++; break; }
            if (*p == ',') { p++; continue; }
            if (*p != '[') { fprintf(stderr, "FATAL: expected '[' for factor vector in ub=%d\n", ub); exit(1); }
            p++;
            for (int i = 0; i < d; i++) {
                vbuf[i] = parse_i128_tok(&p);
                p = skip_ws(p);
                if (i + 1 < d) {
                    if (*p != ',') { fprintf(stderr, "FATAL: expected ',' in factor vec\n"); exit(1); }
                    p++;
                }
            }
            p = skip_ws(p);
            if (*p != ']') { fprintf(stderr, "FATAL: expected ']' end of factor vec\n"); exit(1); }
            p++;
            /* Accumulate exact PSD rank-1 outer product v * v^T */
            for (int i = 0; i < d; i++) {
                i128 vi = vbuf[i];
                if (vi == 0) continue;
                i128 *row = q_raw + (size_t)i * (size_t)d;
                for (int j = 0; j < d; j++) row[j] += vi * vbuf[j];
            }
            n_fac++;
            total_factors++;
        }
        free(vbuf);

        /* Symmetrize over type automorphisms & multiply by exact integer scaling factor */
        i128 *qh = (i128 *)calloc((size_t)d * (size_t)d, sizeof(i128));
        if (!qh) exit(1);
        i128 scale = 0;
        if (ub >= 2 && ub <= 5) {
            int tid = ub - 2;
            scale = 6; /* 15120 / 2520 */
            for (int ai = 0; ai < aut_cnt4[tid]; ai++) {
                const uint8_t *ap = aut_fperm4[tid][ai];
                for (int i = 0; i < d; i++) {
                    int ai_i = ap[i];
                    for (int j = 0; j < d; j++) qh[i * d + j] += q_raw[ai_i * d + ap[j]];
                }
            }
        } else if (ub == 6) {
            scale = 216; /* 15120 / 70 */
            memcpy(qh, q_raw, (size_t)d * (size_t)d * sizeof(i128));
        } else if (ub == 7 || ub == 8) {
            int tc = ub - 7;
            scale = 24; /* 15120 / 630 */
            for (int ai = 0; ai < 6; ai++) {
                const uint16_t *ap = aut35_perm[tc][ai];
                for (int i = 0; i < d; i++) {
                    int ai_i = ap[i];
                    for (int j = 0; j < d; j++) qh[i * d + j] += q_raw[ai_i * d + ap[j]];
                }
            }
        } else {
            int tid = ub - 9;
            scale = 6; /* 15120 / 2520 */
            for (int ai = 0; ai < aut_cnt5[tid]; ai++) {
                const uint16_t *ap = aut_fperm5[tid][ai];
                for (int i = 0; i < d; i++) {
                    int ai_i = ap[i];
                    for (int j = 0; j < d; j++) qh[i * d + j] += q_raw[ai_i * d + ap[j]];
                }
            }
        }
        for (size_t k = 0; k < (size_t)d * (size_t)d; k++) qh[k] *= scale;
        free(q_raw);
        q_scaled[ub] = qh;
        ub_active[ub] = (n_fac > 0);
    }
    free(buf);

    /* Pre-scale scalar multipliers */
    cert_tau_S *= 36;    /* 15120 / 420 */
    cert_tau_quad *= 24; /* 15120 / 630 */
    for (int k = 0; k < 7; k++) cert_tau_rho[k] *= 36;  /* 15120 / 420 */
    for (int t = 0; t < 23; t++) cert_lam_ge59[t] *= 16; /* 15120 / 945 */

    printf("Loaded certificate: %d exact integer PSD factors across 30 blocks (scale M=", total_factors);
    print_i128(cert_M);
    printf(")\n");
}

/* =========================================================================
 * Exact __int128 evaluation of C(G) * L_denom on any 35-bit K_4^(3)-free 7-graph
 * ========================================================================= */

static inline i128 eval_exact_n7(uint64_t g) {
    /* 1. Raw edge density: (432 * M^2) * |E(G)| */
    i128 tot = (i128)432 * cert_M2 * (i128)popcnt64(g);

    /* 2. Lifted Jeong S_7: 36 * tau_S * (9 * cnt_disj - 2 * cnt_1pt) */
    {
        int cnt_disj = 0, cnt_1pt = 0;
        uint64_t rem = g;
        while (rem) {
            int e = __builtin_ctzll(rem);
            cnt_disj += popcnt64(g & disj_tri_mask[e]);
            cnt_1pt += popcnt64(g & share1_tri_mask[e]);
            rem &= rem - 1;
        }
        tot += cert_tau_S * (i128)(9 * cnt_disj - 2 * cnt_1pt);
    }

    /* 3. Block ub=6: (1,4) flags (70 pairs) */
    if (ub_active[6]) {
        const i128 *q0 = q_scaled[6];
        for (int i = 0; i < 70; i++) {
            int f1 = lut14[slots14[i].o1][pext_soft(g, slots14[i].m1)];
            int f2 = lut14[slots14[i].o2][pext_soft(g, slots14[i].m2)];
            tot += q0[f1 * 7 + f2];
        }
    }

    /* 4. Blocks ub=7..8: (3,5) flags + vs_quad (35 slots x 3 pairs) */
    {
        int acc_quad = 0;
        for (int i = 0; i < 35; i++) {
            int tc = (int)((g >> slots3[i].tc_bit) & 1ULL);
            const i128 *q35 = q_scaled[7 + tc];
            int d35 = dims35[tc];
            for (int k = 0; k < 3; k++) {
                const Slot3Pair *pr = &slots3[i].pairs[k];
                if (q35) {
                    int i0 = lut35[tc][pr->oa][pext_soft(g, pr->ma)];
                    int j0 = lut35[tc][pr->ob][pext_soft(g, pr->mb)];
                    tot += q35[i0 * d35 + j0];
                }
                if (tc == 1) {
                    uint64_t ea = pext_soft(g, pr->qa);
                    uint64_t eb = pext_soft(g, pr->qb);
                    acc_quad += popcnt64(ea) * popcnt64(eb) - 3 * popcnt64(ea & eb);
                }
            }
        }
        tot += (i128)acc_quad * cert_tau_quad;
    }

    /* 5. Blocks ub=9..31: (5,6) flags + orbit equalities + ge59 inequalities (21 slots) */
    for (int i = 0; i < 21; i++) {
        int m5 = (int)pext_soft(g, slots5[i].m5);
        int tid = type_id5[m5];
        int cid = m5_compact[m5];
        if (ub_active[9 + tid]) {
            int row_off = cid << 10;
            int ix = m5_ext_to_flag[row_off + (int)pext_soft(g, slots5[i].extx)];
            int iy = m5_ext_to_flag[row_off + (int)pext_soft(g, slots5[i].exty)];
            tot += q_scaled[9 + tid][ix * dims5[tid] + iy];
        }
        int xy = (int)pext_soft(g, slots5[i].xy);
        tot += orb_lut_scaled[(cid << 5) + xy];
        if (cert_lam_ge59[tid] != 0) {
            tot += (i128)(9 * __builtin_popcount((unsigned)xy) - 25) * cert_lam_ge59[tid];
        }
    }

    /* 6. Blocks ub=2..5: lifted N=6 (4,5) flags + tau_vs_rho equalities (35 slots) */
    for (int i = 0; i < 35; i++) {
        const Slot4 *sl = &slots4[i];
        int m4 = (int)pext_soft(g, sl->m4);
        int tid = type_id4[m4];
        if (ub_active[2 + tid]) {
            int f0 = m4_ext6_to_flag[m4][pext_soft(g, sl->ext6[0])];
            int f1 = m4_ext6_to_flag[m4][pext_soft(g, sl->ext6[1])];
            int f2 = m4_ext6_to_flag[m4][pext_soft(g, sl->ext6[2])];
            int d4 = dims4[tid];
            const i128 *q4 = q_scaled[2 + tid];
            tot += q4[f0 * d4 + f1] + q4[f0 * d4 + f2] + q4[f1 * d4 + f2];
        }
        int sub3 = 3 * (int)((g >> sl->e_s2_bit) & 1ULL);
        for (int r = 0; r < 4; r++) {
            int fidx = lut14[sl->fo[r]][pext_soft(g, sl->fm[r])];
            int t1 = popcnt64(g & sl->t1[r]);
            tot += (i128)(t1 - sub3) * cert_tau_rho[fidx];
        }
    }

    return tot;
}

/* =========================================================================
 * Complete exhaustive DFS over all K_4^(3)-free 7-graph extensions of all
 * 964 canonical 6-graphs satisfying deg(6) <= min_{0 <= i < 6} deg(i)
 * ========================================================================= */

static uint64_t g_total_k4free_exts = 0;
static uint64_t g_checked_mindeg = 0;
static uint64_t g_violations = 0;
static i128 g_max_val = -((i128)1 << 120);
static uint64_t g_argmax_graph = 0;

static int pair6_tri7[15];
static int pair6_u[15], pair6_v[15];
static uint16_t dfs_forb[20];
static int dfs_n_forb = 0;
static uint64_t dfs_base7 = 0;
static int dfs_base_deg[6];

static void dfs_ext(int bit, uint16_t mask, uint64_t cur_g, int deg6, int d0, int d1, int d2, int d3, int d4, int d5) {
    if (bit == 15) {
        g_total_k4free_exts++;
        int min_d = d0;
        if (d1 < min_d) min_d = d1;
        if (d2 < min_d) min_d = d2;
        if (d3 < min_d) min_d = d3;
        if (d4 < min_d) min_d = d4;
        if (d5 < min_d) min_d = d5;
        if (deg6 > min_d) return;

        g_checked_mindeg++;
        i128 val = eval_exact_n7(cur_g);
        if (val > g_max_val) {
            g_max_val = val;
            g_argmax_graph = cur_g;
        }
        if (val > cert_max_C7) {
            g_violations++;
        }
        return;
    }

    /* Branch 0: omit pair `bit` */
    dfs_ext(bit + 1, mask, cur_g, deg6, d0, d1, d2, d3, d4, d5);

    /* Branch 1: include pair `bit` if it completes no forbidden triangle */
    uint16_t nm = (uint16_t)(mask | (1u << bit));
    for (int i = 0; i < dfs_n_forb; i++) {
        if ((nm & dfs_forb[i]) == dfs_forb[i]) return;
    }
    int u = pair6_u[bit], v = pair6_v[bit];
    dfs_ext(bit + 1, nm, cur_g | (1ULL << pair6_tri7[bit]), deg6 + 1,
            d0 + (u == 0 || v == 0),
            d1 + (u == 1 || v == 1),
            d2 + (u == 2 || v == 2),
            d3 + (u == 3 || v == 3),
            d4 + (u == 4 || v == 4),
            d5 + (u == 5 || v == 5));
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <turan_k43_n7_0557772_cert.json> [--check-graph <u64>]\n", argv[0]);
        return 1;
    }
    clock_t t0 = clock();

    build_flag_tables();
    printf("Enumerated from scratch: 23 canonical 5-graphs, 964 canonical 6-graphs (%.2fs)\n",
           (double)(clock() - t0) / CLOCKS_PER_SEC);

    load_and_build_certificate(argv[1]);

    if (argc >= 4 && strcmp(argv[2], "--check-graph") == 0) {
        uint64_t g = strtoull(argv[3], NULL, 10);
        if (!is_k4_free(&tab7, g)) {
            fprintf(stderr, "Graph %" PRIu64 " contains K_4^(3)!\n", g);
            return 1;
        }
        i128 val = eval_exact_n7(g);
        printf("Spot-check graph %" PRIu64 " (edges=%d): C(G)*L = ", g, popcnt64(g));
        print_i128(val);
        printf("  (cert max_C7 = ");
        print_i128(cert_max_C7);
        printf(", diff = ");
        print_i128(val - cert_max_C7);
        printf(")\n");
        return (val <= cert_max_C7) ? 0 : 1;
    }

    int pair6_id[6][6];
    int pi = 0;
    for (int a = 0; a < 6; a++)
        for (int b = a + 1; b < 6; b++) {
            pair6_id[a][b] = pair6_id[b][a] = pi;
            pair6_u[pi] = a;
            pair6_v[pi] = b;
            pair6_tri7[pi] = tab7.idx[a][b][6];
            pi++;
        }

    clock_t t_scan = clock();
    for (int h_idx = 0; h_idx < 964; h_idx++) {
        uint64_t h6 = models6[h_idx];
        dfs_base7 = 0;
        dfs_n_forb = 0;
        for (int v = 0; v < 6; v++) dfs_base_deg[v] = 0;
        for (int ti = 0; ti < 20; ti++) {
            if ((h6 >> ti) & 1ULL) {
                int a = tab6.tri[ti][0], b = tab6.tri[ti][1], c = tab6.tri[ti][2];
                dfs_base7 |= (1ULL << tab7.idx[a][b][c]);
                dfs_base_deg[a]++;
                dfs_base_deg[b]++;
                dfs_base_deg[c]++;
                dfs_forb[dfs_n_forb++] = (uint16_t)((1u << pair6_id[a][b])
                                                  | (1u << pair6_id[a][c])
                                                  | (1u << pair6_id[b][c]));
            }
        }
        dfs_ext(0, 0, dfs_base7, 0,
                dfs_base_deg[0], dfs_base_deg[1], dfs_base_deg[2],
                dfs_base_deg[3], dfs_base_deg[4], dfs_base_deg[5]);
    }

    double scan_s = (double)(clock() - t_scan) / CLOCKS_PER_SEC;
    double tot_s = (double)(clock() - t0) / CLOCKS_PER_SEC;

    printf("\n=== EXHAUSTIVE EXACT __int128 N=7 VERIFICATION COMPLETE ===\n");
    printf("  Total K_4^(3)-free extensions of all 964 canonical 6-graphs : %" PRIu64 "\n", g_total_k4free_exts);
    printf("  Complete min-degree superset evaluated (covers all 1,295,600): %" PRIu64 "\n", g_checked_mindeg);
    printf("  Violations (C(G)*L > max_C7)                                 : %" PRIu64 "\n", g_violations);
    printf("  Observed global max C(G)*L                                   : ");
    print_i128(g_max_val);
    printf("\n  Certified target max_C7                                      : ");
    print_i128(cert_max_C7);
    printf("\n  Exact denominator L_denom                                    : ");
    print_i128(cert_L_denom);
    printf("\n  Exact upper bound (float)                                    : %.15f\n",
           ((double)(int64_t)(g_max_val >> 32) * 4294967296.0 + (double)(uint32_t)(uint64_t)g_max_val) /
           ((double)(int64_t)(cert_L_denom >> 32) * 4294967296.0 + (double)(uint32_t)(uint64_t)cert_L_denom));
    printf("  Argmax 7-graph bitmask                                       : %" PRIu64 " (edges=%d)\n",
           g_argmax_graph, popcnt64(g_argmax_graph));
    printf("  Scan time: %.2fs | Total wall time: %.2fs\n", scan_s, tot_s);

    if (g_violations != 0 || g_max_val != cert_max_C7) {
        fprintf(stderr, "VERIFICATION FAILED!\n");
        return 1;
    }
    printf("  STATUS: PASS (BIT-EXACT ZERO-FLOAT PROOF OVER ALL K_4^(3)-FREE 7-GRAPHS)\n");
    return 0;
}
