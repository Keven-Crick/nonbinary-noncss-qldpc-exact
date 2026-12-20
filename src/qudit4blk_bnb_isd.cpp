// Clean-room ISO C++20 Prime-Qudit GF(p) (p in {3, 5}) Symplectic Packing-BnB & Deep-ISD Engine (Copyright (c) 2026 Keven Crick, Apache-2.0).
// Standard C++20 stdlib only; zero external libraries; zero author code.
//
// Modes:
//   --mode isd <p> <mat_file> <trials> <seed>
//   --mode isd_deep <p> <mat_file> <std_trials> <blk_trials> <block_m> <seed>
//   --mode bnb <p> <mat_file> <d_target> <block_m> <block_sel> <line_sel> <br_lo> <br_hi> <node_limit> <time_limit_s>
//   --mode sweep_gf3 <seed> <samples_per_group> <refine_trials> <top_k>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr int MAX_N = 256;
constexpr int MAX_M = 256;
constexpr int MW = 4; // 4 * 64 = 256 checks

struct SplitMix64 {
    uint64_t s;
    explicit SplitMix64(uint64_t seed) : s(seed) {}
    uint64_t next() {
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int randint(int bound) { return static_cast<int>(next() % static_cast<uint64_t>(bound)); }
};

struct FieldP {
    int p = 3;
    std::array<uint8_t, 8> inv{};
    std::array<uint8_t, 8> neg{};
    explicit FieldP(int prime) : p((prime >= 2 && prime <= 7) ? prime : 3) {
        if (prime < 2 || prime > 7) std::exit(2);
        for (int a = 0; a < p && a < 8; a++) neg.at(static_cast<size_t>(a)) = static_cast<uint8_t>((p - a) % p);
        for (int a = 1; a < p && a < 8; a++) {
            for (int b = 1; b < p && b < 8; b++) {
                if ((a * b) % p == 1) { inv.at(static_cast<size_t>(a)) = static_cast<uint8_t>(b); break; }
            }
        }
    }
    inline uint8_t add(uint8_t a, uint8_t b) const { int s = a + b; return static_cast<uint8_t>(s >= p ? s - p : s); }
    inline uint8_t sub(uint8_t a, uint8_t b) const { int s = a - b; return static_cast<uint8_t>(s < 0 ? s + p : s); }
    inline uint8_t mul(uint8_t a, uint8_t b) const { return static_cast<uint8_t>((a * b) % p); }
};

struct RrefP {
    std::vector<std::vector<uint8_t>> basis;
    std::vector<int> pivs;
};

RrefP rref_gfp(const std::vector<std::vector<uint8_t>> &rows, int ncols, const FieldP &F) {
    std::vector<std::vector<uint8_t>> mat = rows;
    int nrows = static_cast<int>(mat.size());
    std::vector<int> pivs;
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int pv = -1;
        for (int i = r; i < nrows; i++) if (mat[static_cast<size_t>(i)][static_cast<size_t>(c)]) { pv = i; break; }
        if (pv < 0) continue;
        if (pv != r) std::swap(mat[static_cast<size_t>(r)], mat[static_cast<size_t>(pv)]);
        uint8_t sc = F.inv[mat[static_cast<size_t>(r)][static_cast<size_t>(c)]];
        if (sc != 1) {
            for (int j = c; j < ncols; j++) mat[static_cast<size_t>(r)][static_cast<size_t>(j)] = F.mul(mat[static_cast<size_t>(r)][static_cast<size_t>(j)], sc);
        }
        const auto &prow = mat[static_cast<size_t>(r)];
        for (int i = 0; i < nrows; i++) {
            if (i == r) continue;
            uint8_t f = mat[static_cast<size_t>(i)][static_cast<size_t>(c)];
            if (!f) continue;
            for (int j = c; j < ncols; j++) {
                if (prow[static_cast<size_t>(j)]) {
                    mat[static_cast<size_t>(i)][static_cast<size_t>(j)] =
                        F.sub(mat[static_cast<size_t>(i)][static_cast<size_t>(j)], F.mul(f, prow[static_cast<size_t>(j)]));
                }
            }
        }
        pivs.push_back(c);
        r++;
    }
    mat.resize(static_cast<size_t>(r));
    return {std::move(mat), std::move(pivs)};
}

bool in_rowspace_gfp(const RrefP &rr, const std::vector<uint8_t> &vec, const FieldP &F) {
    std::vector<uint8_t> cur = vec;
    int ncols = static_cast<int>(cur.size());
    for (size_t i = 0; i < rr.pivs.size(); i++) {
        uint8_t f = cur[static_cast<size_t>(rr.pivs[i])];
        if (!f) continue;
        const auto &b = rr.basis[i];
        for (int j = rr.pivs[i]; j < ncols; j++) {
            if (b[static_cast<size_t>(j)]) cur[static_cast<size_t>(j)] = F.sub(cur[static_cast<size_t>(j)], F.mul(f, b[static_cast<size_t>(j)]));
        }
    }
    for (uint8_t x : cur) if (x) return false;
    return true;
}

std::vector<std::vector<uint8_t>> compute_s_perp_gfp(const std::vector<std::vector<uint8_t>> &H, int n, const FieldP &F) {
    int ncols = 2 * n;
    std::vector<std::vector<uint8_t>> eqs;
    eqs.reserve(H.size());
    for (const auto &r : H) {
        std::vector<uint8_t> e(static_cast<size_t>(ncols), 0);
        for (int q = 0; q < n; q++) {
            e[static_cast<size_t>(q)] = F.neg[r[static_cast<size_t>(n + q)]];
            e[static_cast<size_t>(n + q)] = r[static_cast<size_t>(q)];
        }
        eqs.push_back(std::move(e));
    }
    auto rr = rref_gfp(eqs, ncols, F);
    std::vector<bool> is_piv(static_cast<size_t>(ncols), false);
    for (int pv : rr.pivs) is_piv[static_cast<size_t>(pv)] = true;
    std::vector<std::vector<uint8_t>> basis;
    for (int f = 0; f < ncols; f++) {
        if (is_piv[static_cast<size_t>(f)]) continue;
        std::vector<uint8_t> v(static_cast<size_t>(ncols), 0);
        v[static_cast<size_t>(f)] = 1;
        for (size_t i = 0; i < rr.pivs.size(); i++) {
            uint8_t val = rr.basis[i][static_cast<size_t>(f)];
            if (val) v[static_cast<size_t>(rr.pivs[i])] = F.neg[val];
        }
        basis.push_back(std::move(v));
    }
    return basis;
}

bool load_matrix(const std::string &path, int p, int &n, int &m, std::vector<std::vector<uint8_t>> &H) {
    std::ifstream in(path);
    if (!in) return false;
    in >> n >> m;
    if (n <= 0 || n > MAX_N || m <= 0 || m > MAX_M) return false;
    H.assign(static_cast<size_t>(m), std::vector<uint8_t>(static_cast<size_t>(2 * n), 0));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < 2 * n; j++) {
            int v = 0; in >> v;
            H[static_cast<size_t>(i)][static_cast<size_t>(j)] = static_cast<uint8_t>((v % p + p) % p);
        }
    }
    return true;
}

inline int dense_wt(const std::vector<uint8_t> &v, int n) {
    int c = 0;
    for (int q = 0; q < n; q++) if (v[static_cast<size_t>(q)] || v[static_cast<size_t>(n + q)]) c++;
    return c;
}

uint64_t vec_hash(const std::vector<uint8_t> &v) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint8_t x : v) { h ^= x; h *= 0x100000001b3ULL; }
    return h;
}

// Fast GF(p) ISD core with optional early-abort, block-biasing, light-row all-scalar pairwise checks, and global Stern pool
void isd_run_batch(
    const std::vector<std::vector<uint8_t>> &perp, const RrefP &s_rr, int n, const FieldP &F,
    int trials, int early_abort_w, int bias_block, int block_m, int pair_wt_cap,
    SplitMix64 &rng, int &best_w, std::vector<uint8_t> &best_vec,
    std::vector<std::vector<uint8_t>> *pool, std::unordered_set<uint64_t> *pool_hashes,
    int pool_cap, int pool_wt_cap, int &trials_done
) {
    int ncols = 2 * n;
    int dim_p = static_cast<int>(perp.size());
    std::vector<int> perm(static_cast<size_t>(n));
    std::iota(perm.begin(), perm.end(), 0);
    std::vector<int> col_ord(static_cast<size_t>(ncols));
    std::vector<std::vector<uint8_t>> mat(static_cast<size_t>(dim_p), std::vector<uint8_t>(static_cast<size_t>(ncols), 0));
    std::vector<std::vector<uint8_t>> orig_rows(static_cast<size_t>(dim_p), std::vector<uint8_t>(static_cast<size_t>(ncols), 0));
    std::vector<int> light_idx;
    light_idx.reserve(static_cast<size_t>(dim_p));
    std::vector<uint8_t> cand(static_cast<size_t>(ncols), 0);

    for (int tr = 0; tr < trials; tr++) {
        trials_done++;
        if (bias_block >= 0 && block_m > 0) {
            // Put bias_block qudits first (shuffled), then remaining qudits (shuffled) so pivots clear bias_block
            int b_lo = bias_block * block_m;
            int b_hi = std::min(n, b_lo + block_m);
            int p_idx = 0;
            for (int q = b_lo; q < b_hi; q++) perm[static_cast<size_t>(p_idx++)] = q;
            int n_front = p_idx;
            for (int q = 0; q < n; q++) if (q < b_lo || q >= b_hi) perm[static_cast<size_t>(p_idx++)] = q;
            for (int i = n_front - 1; i > 0; i--) std::swap(perm[static_cast<size_t>(i)], perm[static_cast<size_t>(rng.randint(i + 1))]);
            for (int i = n - 1; i > n_front; i--) std::swap(perm[static_cast<size_t>(i)], perm[static_cast<size_t>(n_front + rng.randint(i - n_front + 1))]);
        } else {
            for (int i = n - 1; i > 0; i--) std::swap(perm[static_cast<size_t>(i)], perm[static_cast<size_t>(rng.randint(i + 1))]);
        }
        for (int i = 0; i < n; i++) {
            int flip = rng.randint(2);
            col_ord[static_cast<size_t>(2 * i)] = flip ? (n + perm[static_cast<size_t>(i)]) : perm[static_cast<size_t>(i)];
            col_ord[static_cast<size_t>(2 * i + 1)] = flip ? perm[static_cast<size_t>(i)] : (n + perm[static_cast<size_t>(i)]);
        }
        for (int r = 0; r < dim_p; r++) {
            const auto &src = perp[static_cast<size_t>(r)];
            auto &dst = mat[static_cast<size_t>(r)];
            for (int c = 0; c < ncols; c++) dst[static_cast<size_t>(c)] = src[static_cast<size_t>(col_ord[static_cast<size_t>(c)])];
        }
        int r = 0;
        for (int c = 0; c < ncols && r < dim_p; c++) {
            int pv = -1;
            for (int i = r; i < dim_p; i++) if (mat[static_cast<size_t>(i)][static_cast<size_t>(c)]) { pv = i; break; }
            if (pv < 0) continue;
            if (pv != r) std::swap(mat[static_cast<size_t>(r)], mat[static_cast<size_t>(pv)]);
            uint8_t sc = F.inv[mat[static_cast<size_t>(r)][static_cast<size_t>(c)]];
            if (sc != 1) {
                for (int j = c; j < ncols; j++) mat[static_cast<size_t>(r)][static_cast<size_t>(j)] = F.mul(mat[static_cast<size_t>(r)][static_cast<size_t>(j)], sc);
            }
            const auto &prow = mat[static_cast<size_t>(r)];
            for (int i = 0; i < dim_p; i++) {
                if (i == r) continue;
                uint8_t f = mat[static_cast<size_t>(i)][static_cast<size_t>(c)];
                if (!f) continue;
                for (int j = c; j < ncols; j++) {
                    if (prow[static_cast<size_t>(j)]) {
                        mat[static_cast<size_t>(i)][static_cast<size_t>(j)] =
                            F.sub(mat[static_cast<size_t>(i)][static_cast<size_t>(j)], F.mul(f, prow[static_cast<size_t>(j)]));
                    }
                }
            }
            r++;
        }

        light_idx.clear();
        for (int i = 0; i < dim_p; i++) {
            auto &ov = orig_rows[static_cast<size_t>(i)];
            std::fill(ov.begin(), ov.end(), 0);
            for (int c = 0; c < ncols; c++) {
                uint8_t val = mat[static_cast<size_t>(i)][static_cast<size_t>(c)];
                if (val) ov[static_cast<size_t>(col_ord[static_cast<size_t>(c)])] = val;
            }
            int w = dense_wt(ov, n);
            if (w > 0 && w <= pair_wt_cap) light_idx.push_back(i);
            if (w > 0 && w < best_w && !in_rowspace_gfp(s_rr, ov, F)) {
                best_w = w;
                best_vec = ov;
                if (early_abort_w > 0 && best_w <= early_abort_w) return;
            }
            if (pool && w > 0 && w <= pool_wt_cap && static_cast<int>(pool->size()) < pool_cap) {
                uint64_t vh = vec_hash(ov);
                if (pool_hashes->find(vh) == pool_hashes->end() && !in_rowspace_gfp(s_rr, ov, F)) {
                    pool_hashes->insert(vh);
                    pool->push_back(ov);
                }
            }
        }

        int n_light = static_cast<int>(light_idx.size());
        for (int ai = 0; ai < n_light; ai++) {
            const auto &vi = orig_rows[static_cast<size_t>(light_idx[static_cast<size_t>(ai)])];
            for (int aj = ai + 1; aj < n_light; aj++) {
                const auto &vj = orig_rows[static_cast<size_t>(light_idx[static_cast<size_t>(aj)])];
                for (int sc = 1; sc < F.p; sc++) {
                    int w_comb = 0;
                    uint8_t s8 = static_cast<uint8_t>(sc);
                    for (int q = 0; q < n; q++) {
                        uint8_t xc = F.add(vi[static_cast<size_t>(q)], F.mul(s8, vj[static_cast<size_t>(q)]));
                        uint8_t zc = F.add(vi[static_cast<size_t>(n + q)], F.mul(s8, vj[static_cast<size_t>(n + q)]));
                        if (xc || zc) {
                            w_comb++;
                            if (w_comb >= best_w) break;
                        }
                    }
                    if (w_comb > 0 && w_comb < best_w) {
                        for (int c = 0; c < ncols; c++) cand[static_cast<size_t>(c)] = F.add(vi[static_cast<size_t>(c)], F.mul(s8, vj[static_cast<size_t>(c)]));
                        if (!in_rowspace_gfp(s_rr, cand, F)) {
                            best_w = w_comb;
                            best_vec = cand;
                            if (early_abort_w > 0 && best_w <= early_abort_w) return;
                        }
                    }
                }
            }
        }
    }
}

int run_isd_mode(int p, const std::string &path, int trials, uint64_t seed) {
    if (p != 3 && p != 5) return 2;
    FieldP F(p);
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    if (!load_matrix(path, p, n, m, H)) return 2;
    int ncols = 2 * n;
    auto s_rr = rref_gfp(H, ncols, F);
    int rank = static_cast<int>(s_rr.pivs.size());
    int k = n - rank;
    int best_w = n + 1;
    std::vector<uint8_t> best_vec;
    int trials_done = 0;
    if (k > 0) {
        auto perp = compute_s_perp_gfp(H, n, F);
        SplitMix64 rng(seed);
        isd_run_batch(perp, s_rr, n, F, trials, 0, -1, 0, 28, rng, best_w, best_vec, nullptr, nullptr, 0, 0, trials_done);
    }
    std::cout << "{\"p\":" << p << ",\"n\":" << n << ",\"m\":" << m << ",\"rank\":" << rank
              << ",\"k\":" << k << ",\"isd_trials\":" << trials_done
              << ",\"d_ub\":" << best_w << ",\"witness_logical\":[";
    for (size_t i = 0; i < best_vec.size(); i++) { if (i) std::cout << ","; std::cout << static_cast<int>(best_vec[i]); }
    std::cout << "]}\n";
    return 0;
}

int run_isd_deep_mode(int p, const std::string &path, int std_trials, int blk_trials, int block_m, uint64_t seed) {
    if (p != 3 && p != 5) return 2;
    auto t0 = std::chrono::steady_clock::now();
    FieldP F(p);
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    if (!load_matrix(path, p, n, m, H)) return 2;
    int ncols = 2 * n;
    auto s_rr = rref_gfp(H, ncols, F);
    int rank = static_cast<int>(s_rr.pivs.size());
    int k = n - rank;
    int best_w = n + 1;
    std::vector<uint8_t> best_vec;
    int trials_done = 0;
    int pool_size = 0;
    int sub_best_w = n + 1;
    int pool_hits = 0;

    if (k > 0) {
        auto perp = compute_s_perp_gfp(H, n, F);
        SplitMix64 rng(seed);
        std::vector<std::vector<uint8_t>> pool;
        std::unordered_set<uint64_t> pool_hashes;
        pool.reserve(512);

        // 1. Standard random symplectic ISD with all scalars s in {1..p-1} on light rows + global pool collection
        isd_run_batch(perp, s_rr, n, F, std_trials, 0, -1, 0, 26, rng, best_w, best_vec, &pool, &pool_hashes, 512, 18, trials_done);

        // 2. Block-biased ISD (bias each block 0..nblocks-1 to pivot front)
        if (block_m > 0 && n % block_m == 0 && blk_trials > 0) {
            int nblocks = n / block_m;
            int per_blk = std::max(1, blk_trials / nblocks);
            for (int b = 0; b < nblocks; b++) {
                isd_run_batch(perp, s_rr, n, F, per_blk, 0, b, block_m, 26, rng, best_w, best_vec, &pool, &pool_hashes, 512, 18, trials_done);
            }
        }

        // 3. Exact subgroup-invariant subspace check (divisors d_div of block_m, e.g., shift +5 and +7 for m=35)
        if (block_m > 1 && n % block_m == 0) {
            int nblocks = n / block_m;
            for (int step = 2; step < block_m; step++) {
                if (block_m % step != 0) continue;
                // Constraints: v[b*m + ((j+step)%m)] - v[b*m + j] = 0 for X and Z, PLUS H * Omega * v = 0
                std::vector<std::vector<uint8_t>> eqs;
                for (const auto &r : H) {
                    std::vector<uint8_t> e(static_cast<size_t>(ncols), 0);
                    for (int q = 0; q < n; q++) {
                        e[static_cast<size_t>(q)] = F.neg[r[static_cast<size_t>(n + q)]];
                        e[static_cast<size_t>(n + q)] = r[static_cast<size_t>(q)];
                    }
                    eqs.push_back(std::move(e));
                }
                for (int b = 0; b < nblocks; b++) {
                    for (int j = 0; j < block_m; j++) {
                        int q0 = b * block_m + j;
                        int q1 = b * block_m + ((j + step) % block_m);
                        std::vector<uint8_t> ex(static_cast<size_t>(ncols), 0), ez(static_cast<size_t>(ncols), 0);
                        ex[static_cast<size_t>(q0)] = 1; ex[static_cast<size_t>(q1)] = F.neg[1];
                        ez[static_cast<size_t>(n + q0)] = 1; ez[static_cast<size_t>(n + q1)] = F.neg[1];
                        eqs.push_back(std::move(ex));
                        eqs.push_back(std::move(ez));
                    }
                }
                auto rr = rref_gfp(eqs, ncols, F);
                std::vector<bool> is_piv(static_cast<size_t>(ncols), false);
                for (int pv : rr.pivs) is_piv[static_cast<size_t>(pv)] = true;
                std::vector<std::vector<uint8_t>> sub_basis;
                for (int f = 0; f < ncols; f++) {
                    if (is_piv[static_cast<size_t>(f)]) continue;
                    std::vector<uint8_t> v(static_cast<size_t>(ncols), 0);
                    v[static_cast<size_t>(f)] = 1;
                    for (size_t i = 0; i < rr.pivs.size(); i++) {
                        uint8_t val = rr.basis[i][static_cast<size_t>(f)];
                        if (val) v[static_cast<size_t>(rr.pivs[i])] = F.neg[val];
                    }
                    sub_basis.push_back(std::move(v));
                }
                if (!sub_basis.empty()) {
                    int sub_td = 0;
                    int cur_sub_w = n + 1;
                    std::vector<uint8_t> cur_sub_vec;
                    isd_run_batch(sub_basis, s_rr, n, F, 500, 0, -1, 0, 32, rng, cur_sub_w, cur_sub_vec, nullptr, nullptr, 0, 0, sub_td);
                    if (cur_sub_w < sub_best_w) sub_best_w = cur_sub_w;
                    if (cur_sub_w < best_w && !cur_sub_vec.empty()) {
                        best_w = cur_sub_w;
                        best_vec = std::move(cur_sub_vec);
                    }
                }
            }
        }

        // 4. Global pool Stern-style pairwise check across all distinct low-weight logicals (all s in 1..p-1)
        pool_size = static_cast<int>(pool.size());
        std::vector<uint8_t> cand(static_cast<size_t>(ncols), 0);
        for (int i = 0; i < pool_size; i++) {
            for (int j = i + 1; j < pool_size; j++) {
                for (int sc = 1; sc < F.p; sc++) {
                    uint8_t s8 = static_cast<uint8_t>(sc);
                    int w_comb = 0;
                    for (int q = 0; q < n; q++) {
                        uint8_t xc = F.add(pool[static_cast<size_t>(i)][static_cast<size_t>(q)], F.mul(s8, pool[static_cast<size_t>(j)][static_cast<size_t>(q)]));
                        uint8_t zc = F.add(pool[static_cast<size_t>(i)][static_cast<size_t>(n + q)], F.mul(s8, pool[static_cast<size_t>(j)][static_cast<size_t>(n + q)]));
                        if (xc || zc) { w_comb++; if (w_comb >= best_w) break; }
                    }
                    if (w_comb > 0 && w_comb < best_w) {
                        for (int c = 0; c < ncols; c++) {
                            cand[static_cast<size_t>(c)] = F.add(pool[static_cast<size_t>(i)][static_cast<size_t>(c)], F.mul(s8, pool[static_cast<size_t>(j)][static_cast<size_t>(c)]));
                        }
                        if (!in_rowspace_gfp(s_rr, cand, F)) {
                            best_w = w_comb;
                            best_vec = cand;
                            pool_hits++;
                        }
                    }
                }
            }
        }
    }

    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "{\"p\":" << p << ",\"n\":" << n << ",\"m\":" << m << ",\"rank\":" << rank
              << ",\"k\":" << k << ",\"std_trials\":" << std_trials << ",\"blk_trials\":" << blk_trials
              << ",\"total_trials\":" << trials_done << ",\"pool_size\":" << pool_size
              << ",\"pool_hits\":" << pool_hits << ",\"subgroup_best_w\":" << sub_best_w
              << ",\"wall_s\":" << wall << ",\"d_ub\":" << best_w << ",\"witness_logical\":[";
    for (size_t i = 0; i < best_vec.size(); i++) { if (i) std::cout << ","; std::cout << static_cast<int>(best_vec[i]); }
    std::cout << "]}\n";
    return 0;
}

// ---------------- Sparse-Updated GF(p) Syndrome + Projective wt<=2 + Greedy Packing BnB (r3) ----------------
struct SynP {
    std::array<uint8_t, MAX_M> v{};
    std::array<uint64_t, MW> nz{};
    bool is_zero() const { return (nz[0] | nz[1] | nz[2] | nz[3]) == 0ULL; }
    int popcount() const {
        return __builtin_popcountll(nz[0]) + __builtin_popcountll(nz[1]) +
               __builtin_popcountll(nz[2]) + __builtin_popcountll(nz[3]);
    }
    int first_nz() const {
        for (int w = 0; w < MW; w++) if (nz[static_cast<size_t>(w)]) return (w << 6) + __builtin_ctzll(nz[static_cast<size_t>(w)]);
        return 0;
    }
    void set_val(int i, uint8_t val) {
        v[static_cast<size_t>(i)] = val;
        uint64_t mask = 1ULL << (i & 63);
        if (val) nz[static_cast<size_t>(i >> 6)] |= mask;
        else nz[static_cast<size_t>(i >> 6)] &= ~mask;
    }
};

struct CanonSynKey {
    std::array<uint64_t, MW> nz{};
    uint64_t h1 = 0;
    uint64_t h2 = 0;
    bool operator==(const CanonSynKey &o) const { return nz == o.nz && h1 == o.h1 && h2 == o.h2; }
};

struct CanonSynKeyHash {
    size_t operator()(const CanonSynKey &k) const {
        uint64_t h = k.h1 ^ (k.h2 * 0x9e3779b97f4a7c15ULL) ^ (k.nz[0] * 0xbf58476d1ce4e5b9ULL) ^
                     (k.nz[1] * 0x94d049bb133111ebULL) ^ (k.nz[2] * 0xd6e8feb86659fd93ULL) ^
                     (k.nz[3] * 0xa5a3564e27f8862dULL);
        return static_cast<size_t>(h ^ (h >> 31));
    }
};

inline std::pair<CanonSynKey, uint8_t> canonicalize_syn(const SynP &s, const FieldP &F) {
    int j0 = s.first_nz();
    uint8_t lead = s.v[static_cast<size_t>(j0)];
    uint8_t sc = F.inv[lead];
    uint64_t h1 = 0x123456789abcdef0ULL;
    uint64_t h2 = 0xfedcba9876543210ULL;
    for (int w = 0; w < MW; w++) {
        uint64_t bits = s.nz[static_cast<size_t>(w)];
        while (bits) {
            int i = (w << 6) + __builtin_ctzll(bits);
            bits &= bits - 1ULL;
            uint8_t nv = F.mul(s.v[static_cast<size_t>(i)], sc);
            uint64_t tok = (static_cast<uint64_t>(i) << 3) | nv;
            h1 = (h1 ^ tok) * 0x100000001b3ULL;
            h2 = ((h2 << 7) | (h2 >> 57)) ^ (tok * 0x9e3779b97f4a7c15ULL);
        }
    }
    return {CanonSynKey{s.nz, h1, h2}, lead};
}

struct SmallEntry {
    int16_t q0 = -1, q1 = -1;
    uint8_t x0 = 0, z0 = 0, x1 = 0, z1 = 0, lead = 1;
};

struct OpInfo {
    int q = 0;
    uint8_t x = 0, z = 0;
    std::vector<std::pair<uint8_t, uint8_t>> syn;
};

struct BnbSolverP {
    FieldP F;
    int n = 0, m = 0, max_s_wt = 0, ops_per_site = 0;
    std::vector<std::vector<uint8_t>> H;
    RrefP s_rr;
    std::vector<OpInfo> ops;
    std::vector<std::vector<int>> check_ops;
    std::array<std::array<uint64_t, MW>, MAX_M> adj_checks{};
    std::unordered_map<CanonSynKey, SmallEntry, CanonSynKeyHash> small_proj;
    std::vector<uint8_t> used_q;
    std::vector<uint8_t> blocked_op;
    std::vector<uint8_t> cur_vec;
    uint64_t nodes = 0;
    uint64_t node_limit = 0;
    double time_limit_s = 0.0;
    std::chrono::steady_clock::time_point t0;
    bool hit_limit = false;
    bool found_logical = false;
    std::vector<uint8_t> found_vec;
    int found_wt = 0;

    explicit BnbSolverP(int p) : F(p) {}

    bool check_limits() {
        if (nodes >= node_limit) { hit_limit = true; return true; }
        if ((nodes & 65535ULL) == 0ULL) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= time_limit_s) {
                hit_limit = true;
                return true;
            }
        }
        return false;
    }

    bool commutes_exact(const std::vector<uint8_t> &vec) const {
        for (int r = 0; r < m; r++) {
            int acc = 0;
            const auto &hr = H[static_cast<size_t>(r)];
            for (int q = 0; q < n; q++) {
                acc += static_cast<int>(hr[static_cast<size_t>(q)]) * static_cast<int>(vec[static_cast<size_t>(n + q)]) -
                       static_cast<int>(hr[static_cast<size_t>(n + q)]) * static_cast<int>(vec[static_cast<size_t>(q)]);
            }
            if ((acc % F.p + F.p) % F.p != 0) return false;
        }
        return true;
    }

    void apply_op(SynP &s, int oi) const {
        for (auto [ck, val] : ops[static_cast<size_t>(oi)].syn) {
            s.set_val(ck, F.add(s.v[ck], val));
        }
    }

    void unapply_op(SynP &s, int oi) const {
        for (auto [ck, val] : ops[static_cast<size_t>(oi)].syn) {
            s.set_val(ck, F.sub(s.v[ck], val));
        }
    }

    // Strictly necessary greedy violated-check packing lower bound:
    // Any set of violated checks sharing ZERO qudits requires at least that many distinct qudits in any completion.
    inline bool packing_exceeds(const SynP &s, int limit) const {
        std::array<uint64_t, MW> rem = s.nz;
        int pk = 0;
        for (int w = 0; w < MW; w++) {
            while (rem[static_cast<size_t>(w)]) {
                int ck = (w << 6) + __builtin_ctzll(rem[static_cast<size_t>(w)]);
                pk++;
                if (pk > limit) return true;
                const auto &adj = adj_checks[static_cast<size_t>(ck)];
                for (int u = w; u < MW; u++) rem[static_cast<size_t>(u)] &= ~adj[static_cast<size_t>(u)];
            }
        }
        return false;
    }

    int pick_mrv_check(const SynP &s) const {
        int best_ck = -1;
        int best_cnt = 1000000;
        for (int w = 0; w < MW; w++) {
            uint64_t bits = s.nz[static_cast<size_t>(w)];
            while (bits) {
                int b = __builtin_ctzll(bits);
                bits &= bits - 1ULL;
                int ck = (w << 6) + b;
                int cnt = 0;
                for (int oi : check_ops[static_cast<size_t>(ck)]) {
                    if (!used_q[static_cast<size_t>(ops[static_cast<size_t>(oi)].q)] && !blocked_op[static_cast<size_t>(oi)]) cnt++;
                }
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_ck = ck;
                    if (cnt <= 1) return best_ck;
                }
            }
        }
        return best_ck;
    }

    void try_small_completion(const SynP &s, int max_extra_wt) {
        auto [key, lead_s] = canonicalize_syn(s, F);
        auto it = small_proj.find(key);
        if (it == small_proj.end()) return;
        const SmallEntry &e = it->second;
        int e_wt = (e.q1 >= 0) ? 2 : 1;
        if (e_wt > max_extra_wt) return;
        uint8_t c = F.neg[F.mul(lead_s, F.inv[e.lead])];
        std::vector<uint8_t> cand = cur_vec;
        cand[static_cast<size_t>(e.q0)] = F.add(cand[static_cast<size_t>(e.q0)], F.mul(c, e.x0));
        cand[static_cast<size_t>(n + e.q0)] = F.add(cand[static_cast<size_t>(n + e.q0)], F.mul(c, e.z0));
        if (e.q1 >= 0) {
            cand[static_cast<size_t>(e.q1)] = F.add(cand[static_cast<size_t>(e.q1)], F.mul(c, e.x1));
            cand[static_cast<size_t>(n + e.q1)] = F.add(cand[static_cast<size_t>(n + e.q1)], F.mul(c, e.z1));
        }
        if (commutes_exact(cand) && !in_rowspace_gfp(s_rr, cand, F)) {
            found_logical = true;
            found_vec = std::move(cand);
            found_wt = dense_wt(found_vec, n);
        }
    }

    void dfs(SynP &s, int left) {
        nodes++;
        if (check_limits()) return;
        if (s.is_zero()) {
            if (!in_rowspace_gfp(s_rr, cur_vec, F)) {
                found_logical = true;
                found_vec = cur_vec;
                found_wt = dense_wt(found_vec, n);
            }
            return;
        }
        if (left <= 2) {
            try_small_completion(s, left);
            return;
        }
        int ck = pick_mrv_check(s);
        if (ck < 0) return;
        const auto &cands = check_ops[static_cast<size_t>(ck)];
        int max_rem_syn = max_s_wt * (left - 1);
        std::vector<int> trail;
        trail.reserve(cands.size());
        for (int oi : cands) {
            int q = ops[static_cast<size_t>(oi)].q;
            if (used_q[static_cast<size_t>(q)] || blocked_op[static_cast<size_t>(oi)]) continue;
            apply_op(s, oi);
            if (s.popcount() <= max_rem_syn && !packing_exceeds(s, left - 1)) {
                used_q[static_cast<size_t>(q)] = 1;
                cur_vec[static_cast<size_t>(q)] = ops[static_cast<size_t>(oi)].x;
                cur_vec[static_cast<size_t>(n + q)] = ops[static_cast<size_t>(oi)].z;
                dfs(s, left - 1);
                cur_vec[static_cast<size_t>(q)] = 0;
                cur_vec[static_cast<size_t>(n + q)] = 0;
                used_q[static_cast<size_t>(q)] = 0;
            }
            unapply_op(s, oi);
            if (found_logical || hit_limit) break;
            trail.push_back(oi);
            blocked_op[static_cast<size_t>(oi)] = 1;
        }
        for (int oi : trail) blocked_op[static_cast<size_t>(oi)] = 0;
    }
};

int run_bnb_mode(
    int p, const std::string &path, int d_target, int block_m, int block_sel, int line_sel,
    int br_lo, int br_hi, uint64_t node_limit, double time_limit_s
) {
    if (p != 3 && p != 5) return 2;
    auto t0 = std::chrono::steady_clock::now();
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    if (!load_matrix(path, p, n, m, H)) return 2;
    if (d_target < 3) return 2;

    BnbSolverP sol(p);
    sol.n = n; sol.m = m; sol.H = H;
    sol.s_rr = rref_gfp(H, 2 * n, sol.F);
    sol.node_limit = node_limit;
    sol.time_limit_s = time_limit_s;
    sol.t0 = t0;
    sol.ops_per_site = p * p - 1;
    sol.ops.reserve(static_cast<size_t>(n * sol.ops_per_site));
    sol.check_ops.assign(static_cast<size_t>(m), {});
    sol.used_q.assign(static_cast<size_t>(n), 0);
    sol.blocked_op.assign(static_cast<size_t>(n * sol.ops_per_site), 0);
    sol.cur_vec.assign(static_cast<size_t>(2 * n), 0);

    // Precompute check-sharing adjacency bitmasks for greedy violated-check packing
    std::vector<std::vector<int>> site_checks(static_cast<size_t>(n));
    for (int r = 0; r < m; r++) {
        sol.adj_checks[static_cast<size_t>(r)][static_cast<size_t>(r >> 6)] |= (1ULL << (r & 63));
        for (int q = 0; q < n; q++) {
            if (H[static_cast<size_t>(r)][static_cast<size_t>(q)] || H[static_cast<size_t>(r)][static_cast<size_t>(n + q)]) {
                site_checks[static_cast<size_t>(q)].push_back(r);
            }
        }
    }
    for (int q = 0; q < n; q++) {
        const auto &sc = site_checks[static_cast<size_t>(q)];
        for (int c1 : sc) {
            for (int c2 : sc) {
                sol.adj_checks[static_cast<size_t>(c1)][static_cast<size_t>(c2 >> 6)] |= (1ULL << (c2 & 63));
            }
        }
    }

    std::vector<std::pair<uint8_t, uint8_t>> proj_lines;
    proj_lines.push_back({0, 1});
    for (int z = 0; z < p; z++) proj_lines.push_back({1, static_cast<uint8_t>(z)});
    int n_lines = static_cast<int>(proj_lines.size());

    for (int q = 0; q < n; q++) {
        for (int li = 0; li < n_lines; li++) {
            auto [lx, lz] = proj_lines[static_cast<size_t>(li)];
            int oi = static_cast<int>(sol.ops.size());
            OpInfo op; op.q = q; op.x = lx; op.z = lz;
            for (int r = 0; r < m; r++) {
                int v = (static_cast<int>(H[static_cast<size_t>(r)][static_cast<size_t>(q)]) * lz -
                         static_cast<int>(H[static_cast<size_t>(r)][static_cast<size_t>(n + q)]) * lx) % p;
                if (v < 0) v += p;
                if (v) { op.syn.push_back({static_cast<uint8_t>(r), static_cast<uint8_t>(v)}); sol.check_ops[static_cast<size_t>(r)].push_back(oi); }
            }
            if (static_cast<int>(op.syn.size()) > sol.max_s_wt) sol.max_s_wt = static_cast<int>(op.syn.size());
            sol.ops.push_back(std::move(op));
        }
        for (int li = 0; li < n_lines; li++) {
            auto [lx, lz] = proj_lines[static_cast<size_t>(li)];
            for (int sc = 2; sc < p; sc++) {
                uint8_t ax = sol.F.mul(lx, static_cast<uint8_t>(sc));
                uint8_t az = sol.F.mul(lz, static_cast<uint8_t>(sc));
                int oi = static_cast<int>(sol.ops.size());
                OpInfo op; op.q = q; op.x = ax; op.z = az;
                for (int r = 0; r < m; r++) {
                    int v = (static_cast<int>(H[static_cast<size_t>(r)][static_cast<size_t>(q)]) * az -
                             static_cast<int>(H[static_cast<size_t>(r)][static_cast<size_t>(n + q)]) * ax) % p;
                    if (v < 0) v += p;
                    if (v) { op.syn.push_back({static_cast<uint8_t>(r), static_cast<uint8_t>(v)}); sol.check_ops[static_cast<size_t>(r)].push_back(oi); }
                }
                if (static_cast<int>(op.syn.size()) > sol.max_s_wt) sol.max_s_wt = static_cast<int>(op.syn.size());
                sol.ops.push_back(std::move(op));
            }
        }
    }

    size_t est_sz = static_cast<size_t>(n) * static_cast<size_t>(n_lines) +
                    (static_cast<size_t>(n) * static_cast<size_t>(n - 1) / 2) * static_cast<size_t>(n_lines) * static_cast<size_t>(sol.ops_per_site);
    sol.small_proj.reserve(est_sz + 1024);

    bool wt2_injective = true;
    std::vector<uint8_t> col_vec;
    int col_wt = 0;

    // Pass 1: ALL projective weight-1 Paulis
    for (int q = 0; q < n && wt2_injective; q++) {
        for (int li = 0; li < n_lines && wt2_injective; li++) {
            int oi = q * sol.ops_per_site + li;
            const auto &op = sol.ops[static_cast<size_t>(oi)];
            SynP s;
            sol.apply_op(s, oi);
            if (s.is_zero()) {
                std::vector<uint8_t> cand(static_cast<size_t>(2 * n), 0);
                cand[static_cast<size_t>(q)] = op.x; cand[static_cast<size_t>(n + q)] = op.z;
                if (!in_rowspace_gfp(sol.s_rr, cand, sol.F)) { wt2_injective = false; col_vec = std::move(cand); col_wt = 1; }
                continue;
            }
            auto [key, lead] = canonicalize_syn(s, sol.F);
            auto it = sol.small_proj.find(key);
            if (it != sol.small_proj.end()) {
                const SmallEntry &e = it->second;
                uint8_t c = sol.F.neg[sol.F.mul(lead, sol.F.inv[e.lead])];
                std::vector<uint8_t> cand(static_cast<size_t>(2 * n), 0);
                cand[static_cast<size_t>(q)] = op.x; cand[static_cast<size_t>(n + q)] = op.z;
                cand[static_cast<size_t>(e.q0)] = sol.F.add(cand[static_cast<size_t>(e.q0)], sol.F.mul(c, e.x0));
                cand[static_cast<size_t>(n + e.q0)] = sol.F.add(cand[static_cast<size_t>(n + e.q0)], sol.F.mul(c, e.z0));
                if (sol.commutes_exact(cand) && !in_rowspace_gfp(sol.s_rr, cand, sol.F)) {
                    wt2_injective = false; col_wt = dense_wt(cand, n); col_vec = std::move(cand);
                }
            } else {
                sol.small_proj.emplace(key, SmallEntry{static_cast<int16_t>(q), -1, op.x, op.z, 0, 0, lead});
            }
        }
    }

    // Pass 2: ALL projective weight-2 Paulis
    if (wt2_injective) {
        SynP s;
        for (int q1 = 0; q1 < n && wt2_injective; q1++) {
            for (int l1 = 0; l1 < n_lines && wt2_injective; l1++) {
                int oi1 = q1 * sol.ops_per_site + l1;
                const auto &op1 = sol.ops[static_cast<size_t>(oi1)];
                sol.apply_op(s, oi1);
                for (int q2 = q1 + 1; q2 < n && wt2_injective; q2++) {
                    int base2 = q2 * sol.ops_per_site;
                    for (int a2 = 0; a2 < sol.ops_per_site && wt2_injective; a2++) {
                        int oi2 = base2 + a2;
                        const auto &op2 = sol.ops[static_cast<size_t>(oi2)];
                        sol.apply_op(s, oi2);
                        if (s.is_zero()) {
                            std::vector<uint8_t> cand(static_cast<size_t>(2 * n), 0);
                            cand[static_cast<size_t>(q1)] = op1.x; cand[static_cast<size_t>(n + q1)] = op1.z;
                            cand[static_cast<size_t>(q2)] = op2.x; cand[static_cast<size_t>(n + q2)] = op2.z;
                            if (!in_rowspace_gfp(sol.s_rr, cand, sol.F)) { wt2_injective = false; col_wt = 2; col_vec = std::move(cand); }
                        } else {
                            auto [key, lead] = canonicalize_syn(s, sol.F);
                            auto it = sol.small_proj.find(key);
                            if (it != sol.small_proj.end()) {
                                const SmallEntry &e = it->second;
                                uint8_t c = sol.F.neg[sol.F.mul(lead, sol.F.inv[e.lead])];
                                std::vector<uint8_t> cand(static_cast<size_t>(2 * n), 0);
                                cand[static_cast<size_t>(q1)] = op1.x; cand[static_cast<size_t>(n + q1)] = op1.z;
                                cand[static_cast<size_t>(q2)] = op2.x; cand[static_cast<size_t>(n + q2)] = op2.z;
                                cand[static_cast<size_t>(e.q0)] = sol.F.add(cand[static_cast<size_t>(e.q0)], sol.F.mul(c, e.x0));
                                cand[static_cast<size_t>(n + e.q0)] = sol.F.add(cand[static_cast<size_t>(n + e.q0)], sol.F.mul(c, e.z0));
                                if (e.q1 >= 0) {
                                    cand[static_cast<size_t>(e.q1)] = sol.F.add(cand[static_cast<size_t>(e.q1)], sol.F.mul(c, e.x1));
                                    cand[static_cast<size_t>(n + e.q1)] = sol.F.add(cand[static_cast<size_t>(n + e.q1)], sol.F.mul(c, e.z1));
                                }
                                if (sol.commutes_exact(cand) && !in_rowspace_gfp(sol.s_rr, cand, sol.F)) {
                                    wt2_injective = false; col_wt = dense_wt(cand, n); col_vec = std::move(cand);
                                }
                            } else {
                                sol.small_proj.emplace(key, SmallEntry{static_cast<int16_t>(q1), static_cast<int16_t>(q2), op1.x, op1.z, op2.x, op2.z, lead});
                            }
                        }
                        sol.unapply_op(s, oi2);
                    }
                }
                sol.unapply_op(s, oi1);
            }
        }
    }

    int total_branches = 0;
    std::string final_status = "excluded";
    if (!wt2_injective) {
        final_status = "found_logical";
        sol.found_logical = true;
        sol.found_vec = std::move(col_vec);
        sol.found_wt = col_wt;
    } else if (d_target >= 5) {
        if (block_m > 0) {
            if (n % block_m != 0) return 2;
            int nblocks = n / block_m;
            int b_lo = (block_sel < 0) ? 0 : block_sel;
            int b_hi = (block_sel < 0) ? nblocks - 1 : block_sel;
            int l_lo = (line_sel < 0) ? 0 : line_sel;
            int l_hi = (line_sel < 0) ? n_lines - 1 : line_sel;

            for (int blk = b_lo; blk <= b_hi && !sol.found_logical && !sol.hit_limit; blk++) {
                std::fill(sol.used_q.begin(), sol.used_q.end(), 0);
                std::fill(sol.blocked_op.begin(), sol.blocked_op.end(), 0);
                for (int q = 0; q < blk * block_m; q++) sol.used_q[static_cast<size_t>(q)] = 1;
                int root_q = blk * block_m;
                for (int li = l_lo; li <= l_hi && !sol.found_logical && !sol.hit_limit; li++) {
                    int root_oi = root_q * sol.ops_per_site + li;
                    sol.used_q[static_cast<size_t>(root_q)] = 1;
                    sol.cur_vec[static_cast<size_t>(root_q)] = sol.ops[static_cast<size_t>(root_oi)].x;
                    sol.cur_vec[static_cast<size_t>(n + root_q)] = sol.ops[static_cast<size_t>(root_oi)].z;
                    SynP rs;
                    sol.apply_op(rs, root_oi);

                    if (br_lo > 0 || br_hi < 9999 || (block_sel >= 0 && line_sel >= 0)) {
                        int ck = sol.pick_mrv_check(rs);
                        const auto &cands = sol.check_ops[static_cast<size_t>(ck)];
                        std::vector<int> elig;
                        for (int oi : cands) {
                            if (!sol.used_q[static_cast<size_t>(sol.ops[static_cast<size_t>(oi)].q)] && !sol.blocked_op[static_cast<size_t>(oi)]) elig.push_back(oi);
                        }
                        total_branches = static_cast<int>(elig.size());
                        int hi = std::min(br_hi, total_branches);
                        for (int bi = 0; bi < std::min(br_lo, total_branches); bi++) {
                            sol.blocked_op[static_cast<size_t>(elig[static_cast<size_t>(bi)])] = 1;
                        }
                        int max_rem_syn = sol.max_s_wt * (d_target - 2);
                        for (int bi = br_lo; bi < hi && !sol.found_logical && !sol.hit_limit; bi++) {
                            int oi = elig[static_cast<size_t>(bi)];
                            int q = sol.ops[static_cast<size_t>(oi)].q;
                            sol.apply_op(rs, oi);
                            if (rs.popcount() <= max_rem_syn && !sol.packing_exceeds(rs, d_target - 2)) {
                                sol.used_q[static_cast<size_t>(q)] = 1;
                                sol.cur_vec[static_cast<size_t>(q)] = sol.ops[static_cast<size_t>(oi)].x;
                                sol.cur_vec[static_cast<size_t>(n + q)] = sol.ops[static_cast<size_t>(oi)].z;
                                sol.dfs(rs, d_target - 2);
                                sol.cur_vec[static_cast<size_t>(q)] = 0;
                                sol.cur_vec[static_cast<size_t>(n + q)] = 0;
                                sol.used_q[static_cast<size_t>(q)] = 0;
                            }
                            sol.unapply_op(rs, oi);
                            sol.blocked_op[static_cast<size_t>(oi)] = 1;
                        }
                        for (int oi : elig) sol.blocked_op[static_cast<size_t>(oi)] = 0;
                    } else {
                        sol.dfs(rs, d_target - 1);
                    }
                    sol.cur_vec[static_cast<size_t>(root_q)] = 0;
                    sol.cur_vec[static_cast<size_t>(n + root_q)] = 0;
                    sol.used_q[static_cast<size_t>(root_q)] = 0;
                }
            }
        } else {
            std::fill(sol.used_q.begin(), sol.used_q.end(), 0);
            std::fill(sol.blocked_op.begin(), sol.blocked_op.end(), 0);
            for (int q = 0; q < n && !sol.found_logical && !sol.hit_limit; q++) {
                sol.used_q[static_cast<size_t>(q)] = 1;
                for (int li = 0; li < n_lines && !sol.found_logical && !sol.hit_limit; li++) {
                    int oi = q * sol.ops_per_site + li;
                    sol.cur_vec[static_cast<size_t>(q)] = sol.ops[static_cast<size_t>(oi)].x;
                    sol.cur_vec[static_cast<size_t>(n + q)] = sol.ops[static_cast<size_t>(oi)].z;
                    SynP rs;
                    sol.apply_op(rs, oi);
                    sol.dfs(rs, d_target - 1);
                    sol.cur_vec[static_cast<size_t>(q)] = 0;
                    sol.cur_vec[static_cast<size_t>(n + q)] = 0;
                }
            }
        }
        if (sol.found_logical) final_status = "found_logical";
        else if (sol.hit_limit) final_status = "incomplete";
        else final_status = "excluded";
    }

    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "{\"p\":" << p << ",\"n\":" << n << ",\"m\":" << m << ",\"rank\":" << sol.s_rr.pivs.size()
              << ",\"k\":" << (n - static_cast<int>(sol.s_rr.pivs.size()))
              << ",\"d_target\":" << d_target << ",\"block_m\":" << block_m
              << ",\"packing\":true,\"max_s_wt\":" << sol.max_s_wt
              << ",\"wt2_injective\":" << (wt2_injective ? "true" : "false")
              << ",\"small_table_size\":" << sol.small_proj.size()
              << ",\"total_branches\":" << total_branches
              << ",\"total_nodes\":" << sol.nodes
              << ",\"wall_s\":" << wall
              << ",\"final_status\":\"" << final_status << "\""
              << ",\"found_weight\":" << sol.found_wt
              << ",\"witness_logical\":[";
    for (size_t i = 0; i < sol.found_vec.size(); i++) { if (i) std::cout << ","; std::cout << static_cast<int>(sol.found_vec[i]); }
    std::cout << "]}\n";
    return 0;
}

// ---------------- Signed 4-Block w=8 GF(3) Cyclic & 2D-Torus Frontier Sweep (Stage 1C) ----------------
bool build_signed_w8_gf3(
    int a, int b, int x0, int x1, int y0, int y1, int z0, int z1,
    int &n_out, std::vector<std::vector<uint8_t>> &H_out
) {
    int m = a * b;
    int n = 4 * m;
    if (n > MAX_N || 3 * m > MAX_M) return false;
    auto idx = [a, b](int u, int v) -> int {
        int uu = ((u % a) + a) % a;
        int vv = ((v % b) + b) % b;
        return uu * b + vv;
    };
    struct Term { int blk; uint8_t px; uint8_t pz; int du; int dv; };
    std::array<std::array<Term, 8>, 3> base = {{
        {{
            {0,0,1, 0,0}, {0,2,2, -y0,-y1}, {0,2,2, -x0,-x1}, {1,0,2, 0,0},
            {1,1,0, x0,x1}, {1,1,0, y0,y1}, {2,1,2, 0,0}, {3,1,1, 0,0}
        }},
        {{
            {0,0,1, 0,0}, {1,2,1, x0+y0,x1+y1}, {1,1,2, x0+2*z0,x1+2*z1}, {2,0,1, 2*z0,2*z1},
            {2,0,2, x0+2*z0,x1+2*z1}, {3,1,1, x0+z0,x1+z1}, {3,0,1, x0+y0,x1+y1}, {3,0,1, x0-y0+2*z0,x1-y1+2*z1}
        }},
        {{
            {0,1,0, 0,0}, {0,2,0, 2*z0-y0,2*z1-y1}, {1,0,1, x0+2*z0,x1+2*z1}, {2,2,0, y0,y1},
            {2,2,0, 2*z0-y0,2*z1-y1}, {2,2,1, z0,z1}, {3,2,0, 0,0}, {3,1,0, x0,x1}
        }}
    }};
    // Collision check on base row (u=0,v=0) suffices by translation symmetry
    for (int p_i = 0; p_i < 3; p_i++) {
        std::array<int, 8> qs{};
        for (int t = 0; t < 8; t++) qs[static_cast<size_t>(t)] = base[static_cast<size_t>(p_i)][static_cast<size_t>(t)].blk * m + idx(base[static_cast<size_t>(p_i)][static_cast<size_t>(t)].du, base[static_cast<size_t>(p_i)][static_cast<size_t>(t)].dv);
        for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) if (qs[static_cast<size_t>(i)] == qs[static_cast<size_t>(j)]) return false;
    }
    n_out = n;
    H_out.assign(static_cast<size_t>(3 * m), std::vector<uint8_t>(static_cast<size_t>(2 * n), 0));
    int r_idx = 0;
    for (int p_i = 0; p_i < 3; p_i++) {
        const auto &pat = base[static_cast<size_t>(p_i)];
        for (int u = 0; u < a; u++) {
            for (int v = 0; v < b; v++) {
                auto &row = H_out[static_cast<size_t>(r_idx++)];
                for (int t = 0; t < 8; t++) {
                    int q = pat[static_cast<size_t>(t)].blk * m + idx(u + pat[static_cast<size_t>(t)].du, v + pat[static_cast<size_t>(t)].dv);
                    row[static_cast<size_t>(q)] = pat[static_cast<size_t>(t)].px;
                    row[static_cast<size_t>(n + q)] = pat[static_cast<size_t>(t)].pz;
                }
            }
        }
    }
    // Quick connectivity check via BFS
    std::vector<std::vector<int>> adj(static_cast<size_t>(n));
    for (const auto &row : H_out) {
        int q0 = -1;
        for (int q = 0; q < n; q++) {
            if (row[static_cast<size_t>(q)] || row[static_cast<size_t>(n + q)]) {
                if (q0 < 0) q0 = q;
                else { adj[static_cast<size_t>(q0)].push_back(q); adj[static_cast<size_t>(q)].push_back(q0); }
            }
        }
    }
    std::vector<uint8_t> vis(static_cast<size_t>(n), 0);
    std::vector<int> st{0};
    vis[0] = 1;
    int cnt = 1;
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        for (int nb : adj[static_cast<size_t>(u)]) if (!vis[static_cast<size_t>(nb)]) { vis[static_cast<size_t>(nb)] = 1; cnt++; st.push_back(nb); }
    }
    return cnt == n;
}

struct SweepCand {
    int a = 1, b = 36, n = 144, k = 36, d_ub = 0;
    int x0 = 0, x1 = 0, y0 = 0, y1 = 0, z0 = 0, z1 = 0;
    double score_ub = 0.0;
    std::vector<uint8_t> wit;
};

int run_sweep_gf3_mode(uint64_t seed, int samples_per_group, int refine_trials, int top_k) {
    auto t0 = std::chrono::steady_clock::now();
    FieldP F(3);
    SplitMix64 rng(seed);

    std::vector<std::pair<int, int>> groups = {
        {1,36}, {1,37}, {1,38}, {1,39}, {1,40}, {1,41}, {1,42}, {1,43}, {1,44}, {1,45},
        {1,46}, {1,47}, {1,48}, {1,50}, {1,52}, {1,54}, {1,56}, {1,60},
        {4,9}, {4,10}, {5,8}, {6,7}, {4,12}, {6,8}, {5,10}, {6,9}, {6,10}, {5,12}, {4,16}, {8,8}
    };

    int total_tested = 0;
    int total_valid = 0;
    int total_pass_fast = 0;
    std::vector<SweepCand> survivors;

    for (auto [a, b] : groups) {
        int m = a * b;
        std::vector<std::tuple<int,int,int,int,int,int>> triples;
        // Inject Astra-27 reference shifts on C4xC16 & C6xC10
        if (a == 4 && b == 16) triples.push_back({1,4, 2,1, 0,3});
        if (a == 6 && b == 10) triples.push_back({1,2, 2,3, 1,5});
        std::unordered_set<uint64_t> seen_t;
        for (const auto &tp : triples) {
            auto [x0,x1,y0,y1,z0,z1] = tp;
            uint64_t k64 = (((((static_cast<uint64_t>(x0)*64+static_cast<uint64_t>(x1))*64+static_cast<uint64_t>(y0))*64+static_cast<uint64_t>(y1))*64+static_cast<uint64_t>(z0))*64+static_cast<uint64_t>(z1));
            seen_t.insert(k64);
        }
        int tries = 0;
        while (static_cast<int>(triples.size()) < samples_per_group && tries < samples_per_group * 8) {
            tries++;
            int x0 = rng.randint(a), x1 = rng.randint(b);
            int y0 = rng.randint(a), y1 = rng.randint(b);
            int z0 = rng.randint(a), z1 = rng.randint(b);
            if ((x0 == 0 && x1 == 0) || (y0 == 0 && y1 == 0) || (z0 == 0 && z1 == 0)) continue;
            if (x0 == y0 && x1 == y1) continue;
            uint64_t k64 = (((((static_cast<uint64_t>(x0)*64+static_cast<uint64_t>(x1))*64+static_cast<uint64_t>(y0))*64+static_cast<uint64_t>(y1))*64+static_cast<uint64_t>(z0))*64+static_cast<uint64_t>(z1));
            if (!seen_t.insert(k64).second) continue;
            triples.push_back({x0, x1, y0, y1, z0, z1});
        }

        std::vector<SweepCand> grp_surv;
        for (const auto &tp : triples) {
            total_tested++;
            auto [x0,x1,y0,y1,z0,z1] = tp;
            int n = 0;
            std::vector<std::vector<uint8_t>> H;
            if (!build_signed_w8_gf3(a, b, x0, x1, y0, y1, z0, z1, n, H)) continue;
            total_valid++;
            auto s_rr = rref_gfp(H, 2 * n, F);
            int rank = static_cast<int>(s_rr.pivs.size());
            int k = n - rank;
            if (k < m) continue;
            auto perp = compute_s_perp_gfp(H, n, F);
            int best_w = n + 1;
            std::vector<uint8_t> best_vec;
            // Quick basis scan before ISD
            bool abort_early = false;
            for (const auto &bv : perp) {
                int bw = dense_wt(bv, n);
                if (bw > 0 && bw < best_w && !in_rowspace_gfp(s_rr, bv, F)) {
                    best_w = bw; best_vec = bv;
                    if (best_w <= 12) { abort_early = true; break; }
                }
            }
            if (abort_early) continue;
            int td = 0;
            // Fast 15-trial early-abort ISD (rejects any wt <= 12 immediately)
            isd_run_batch(perp, s_rr, n, F, 15, 12, -1, 0, 22, rng, best_w, best_vec, nullptr, nullptr, 0, 0, td);
            if (best_w <= 12) continue;
            total_pass_fast++;
            // Medium 100-trial ISD (rejects wt <= 12)
            isd_run_batch(perp, s_rr, n, F, 100, 12, -1, 0, 24, rng, best_w, best_vec, nullptr, nullptr, 0, 0, td);
            if (best_w <= 12) continue;
            SweepCand sc;
            sc.a = a; sc.b = b; sc.n = n; sc.k = k; sc.d_ub = best_w;
            sc.x0 = x0; sc.x1 = x1; sc.y0 = y0; sc.y1 = y1; sc.z0 = z0; sc.z1 = z1;
            sc.score_ub = static_cast<double>(k) * static_cast<double>(best_w) * static_cast<double>(best_w) / static_cast<double>(n);
            sc.wit = std::move(best_vec);
            grp_surv.push_back(std::move(sc));
        }
        auto cmp_exact = [](const SweepCand &u, const SweepCand &v) {
            if (u.d_ub != v.d_ub) return u.d_ub > v.d_ub;
            int64_t lu = static_cast<int64_t>(u.k) * u.d_ub * u.d_ub * v.n;
            int64_t lv = static_cast<int64_t>(v.k) * v.d_ub * v.d_ub * u.n;
            if (lu != lv) return lu > lv;
            return std::tie(v.n, u.a, u.b, u.x0, u.x1, u.y0, u.y1, u.z0, u.z1) >
                   std::tie(u.n, v.a, v.b, v.x0, v.x1, v.y0, v.y1, v.z0, v.z1);
        };
        std::sort(grp_surv.begin(), grp_surv.end(), cmp_exact);
        int keep_g = std::min(static_cast<int>(grp_surv.size()), 3);
        for (int i = 0; i < keep_g; i++) survivors.push_back(std::move(grp_surv[static_cast<size_t>(i)]));
    }

    // Select diverse finalist pool: half best compact (n <= 192) + half best overall (n <= 256)
    std::vector<SweepCand> compact, all_pool;
    for (const auto &c : survivors) {
        if (c.n <= 192) compact.push_back(c);
        all_pool.push_back(c);
    }
    auto cmp_c = [](const SweepCand &u, const SweepCand &v) {
        if (u.d_ub != v.d_ub) return u.d_ub > v.d_ub;
        int64_t lu = static_cast<int64_t>(u.k) * u.d_ub * u.d_ub * v.n;
        int64_t lv = static_cast<int64_t>(v.k) * v.d_ub * v.d_ub * u.n;
        if (lu != lv) return lu > lv;
        return std::tie(v.n, u.a, u.b, u.x0, u.x1, u.y0, u.y1, u.z0, u.z1) >
               std::tie(u.n, v.a, v.b, v.x0, v.x1, v.y0, v.y1, v.z0, v.z1);
    };
    std::sort(compact.begin(), compact.end(), cmp_c);
    std::sort(all_pool.begin(), all_pool.end(), cmp_c);

    std::vector<SweepCand> finalists;
    std::unordered_set<uint64_t> picked;
    auto push_fin = [&](const SweepCand &c) {
        uint64_t h = ((((((static_cast<uint64_t>(c.a)*100+static_cast<uint64_t>(c.b))*64+static_cast<uint64_t>(c.x0))*64+static_cast<uint64_t>(c.x1))*64+static_cast<uint64_t>(c.y0))*64+static_cast<uint64_t>(c.y1))*64+static_cast<uint64_t>(c.z0))*64+static_cast<uint64_t>(c.z1);
        if (picked.insert(h).second) finalists.push_back(c);
    };
    for (size_t i = 0; i < compact.size() && static_cast<int>(finalists.size()) < top_k / 2; i++) push_fin(compact[i]);
    for (size_t i = 0; i < all_pool.size() && static_cast<int>(finalists.size()) < top_k; i++) push_fin(all_pool[i]);

    // Deep refine_trials ISD on every finalist
    for (auto &c : finalists) {
        int n = 0;
        std::vector<std::vector<uint8_t>> H;
        build_signed_w8_gf3(c.a, c.b, c.x0, c.x1, c.y0, c.y1, c.z0, c.z1, n, H);
        auto s_rr = rref_gfp(H, 2 * n, F);
        auto perp = compute_s_perp_gfp(H, n, F);
        int td = 0;
        isd_run_batch(perp, s_rr, n, F, refine_trials, 0, -1, 0, 26, rng, c.d_ub, c.wit, nullptr, nullptr, 0, 0, td);
        c.score_ub = static_cast<double>(c.k) * static_cast<double>(c.d_ub) * static_cast<double>(c.d_ub) / static_cast<double>(c.n);
    }
    std::sort(finalists.begin(), finalists.end(), cmp_c);

    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "{\"groups_count\":" << groups.size() << ",\"samples_per_group\":" << samples_per_group
              << ",\"total_tested\":" << total_tested << ",\"total_valid\":" << total_valid
              << ",\"total_pass_fast\":" << total_pass_fast << ",\"survivors_kept\":" << survivors.size()
              << ",\"refine_trials\":" << refine_trials << ",\"wall_s\":" << wall << ",\"finalists\":[";
    for (size_t i = 0; i < finalists.size(); i++) {
        const auto &c = finalists[i];
        if (i) std::cout << ",";
        std::cout << "{\"a\":" << c.a << ",\"b\":" << c.b << ",\"n\":" << c.n << ",\"k\":" << c.k
                  << ",\"shifts\":[[" << c.x0 << "," << c.x1 << "],[" << c.y0 << "," << c.y1 << "],[" << c.z0 << "," << c.z1 << "]]"
                  << ",\"d_ub\":" << c.d_ub << ",\"score_ub\":" << c.score_ub << ",\"witness_logical\":[";
        for (size_t j = 0; j < c.wit.size(); j++) { if (j) std::cout << ","; std::cout << static_cast<int>(c.wit[j]); }
        std::cout << "]}";
    }
    std::cout << "]}\n";
    return 0;
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 5 || std::string(argv[1]) != "--mode") return 2;
    std::string mode = argv[2];
    if (mode == "isd" && argc >= 7) {
        return run_isd_mode(std::atoi(argv[3]), argv[4], std::atoi(argv[5]), std::strtoull(argv[6], nullptr, 10));
    }
    if (mode == "isd_deep" && argc >= 9) {
        return run_isd_deep_mode(
            std::atoi(argv[3]), argv[4], std::atoi(argv[5]), std::atoi(argv[6]),
            std::atoi(argv[7]), std::strtoull(argv[8], nullptr, 10)
        );
    }
    if (mode == "bnb" && argc >= 13) {
        return run_bnb_mode(
            std::atoi(argv[3]), argv[4], std::atoi(argv[5]), std::atoi(argv[6]),
            std::atoi(argv[7]), std::atoi(argv[8]), std::atoi(argv[9]), std::atoi(argv[10]),
            std::strtoull(argv[11], nullptr, 10), std::atof(argv[12])
        );
    }
    if (mode == "sweep_gf3" && argc >= 7) {
        return run_sweep_gf3_mode(
            std::strtoull(argv[3], nullptr, 10), std::atoi(argv[4]), std::atoi(argv[5]), std::atoi(argv[6])
        );
    }
    return 2;
}
