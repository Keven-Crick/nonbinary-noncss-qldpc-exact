// Clean-room ISO C++20 Binary (GF(2)) Symplectic BnB & ISD Engine (2D-Torus 4-Block Symmetry + Packing Prune; Copyright (c) 2026 Keven Crick, Apache-2.0).
// Standard C++20 stdlib only; zero external libraries; zero author code.
//
// Modes:
//   --mode isd <mat_file> <trials> <seed>
//   --mode bnb <mat_file> <d_target> <block_size> <block_sel> <axis_sel> <br_lo> <br_hi> <node_limit> <time_limit_s>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

constexpr int MAX_N = 256;
constexpr int MAX_M = 192;
constexpr int NW = 4;   // 4 * 64 = 256 >= MAX_N
constexpr int NWC = 8;  // 8 * 64 = 512 >= 2 * MAX_N
constexpr int MW = 3;   // 3 * 64 = 192 >= MAX_M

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

struct Bits2N {
    std::array<uint64_t, NWC> w{};
    void set(int i) { w[static_cast<size_t>(i >> 6)] |= (1ULL << (i & 63)); }
    bool get(int i) const { return ((w[static_cast<size_t>(i >> 6)] >> (i & 63)) & 1ULL) != 0ULL; }
    void xor_inplace(const Bits2N &o, int nwords) {
        for (int i = 0; i < nwords && i < NWC; i++) w[static_cast<size_t>(i)] ^= o.w[static_cast<size_t>(i)];
    }
    bool is_zero(int nwords) const {
        for (int i = 0; i < nwords && i < NWC; i++) if (w[static_cast<size_t>(i)]) return false;
        return true;
    }
};

struct Pauli2 {
    std::array<uint64_t, NW> x{};
    std::array<uint64_t, NW> z{};
    void flip_axis(int q, int ax) {
        size_t wi = static_cast<size_t>(q >> 6);
        uint64_t m = 1ULL << (q & 63);
        if (ax & 1) x[wi] ^= m;
        if (ax & 2) z[wi] ^= m;
    }
    int axis(int q) const {
        size_t wi = static_cast<size_t>(q >> 6);
        uint64_t m = 1ULL << (q & 63);
        return ((x[wi] & m) ? 1 : 0) | ((z[wi] & m) ? 2 : 0);
    }
    int weight(int nw) const {
        int c = 0;
        for (int i = 0; i < nw && i < NW; i++) c += __builtin_popcountll(x[static_cast<size_t>(i)] | z[static_cast<size_t>(i)]);
        return c;
    }
    Pauli2 operator^(const Pauli2 &o) const {
        Pauli2 r;
        for (int i = 0; i < NW; i++) {
            size_t ii = static_cast<size_t>(i);
            r.x[ii] = x[ii] ^ o.x[ii];
            r.z[ii] = z[ii] ^ o.z[ii];
        }
        return r;
    }
    std::vector<uint8_t> to_dense(int n) const {
        std::vector<uint8_t> out(static_cast<size_t>(2 * n), 0);
        for (int q = 0; q < n; q++) {
            int a = axis(q);
            out[static_cast<size_t>(q)] = static_cast<uint8_t>(a & 1);
            out[static_cast<size_t>(n + q)] = static_cast<uint8_t>((a >> 1) & 1);
        }
        return out;
    }
};

inline int weight_xor(const Pauli2 &a, const Pauli2 &b, int nw) {
    int c = 0;
    for (int i = 0; i < nw && i < NW; i++) {
        size_t ii = static_cast<size_t>(i);
        c += __builtin_popcountll((a.x[ii] ^ b.x[ii]) | (a.z[ii] ^ b.z[ii]));
    }
    return c;
}

struct Syn2 {
    std::array<uint64_t, MW> w{};
    void set(int i) { w[static_cast<size_t>(i >> 6)] |= (1ULL << (i & 63)); }
    bool get(int i) const { return ((w[static_cast<size_t>(i >> 6)] >> (i & 63)) & 1ULL) != 0ULL; }
    bool is_zero() const { return (w[0] | w[1] | w[2]) == 0ULL; }
    int popcount() const { return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]); }
    int first_bit() const {
        if (w[0]) return __builtin_ctzll(w[0]);
        if (w[1]) return 64 + __builtin_ctzll(w[1]);
        if (w[2]) return 128 + __builtin_ctzll(w[2]);
        return -1;
    }
    Syn2 operator^(const Syn2 &o) const { return Syn2{{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2]}}; }
    Syn2 operator|(const Syn2 &o) const { return Syn2{{w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2]}}; }
    Syn2 and_not(const Syn2 &o) const { return Syn2{{w[0] & ~o.w[0], w[1] & ~o.w[1], w[2] & ~o.w[2]}}; }
    bool operator==(const Syn2 &o) const { return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2]; }
};

struct Syn2Hash {
    size_t operator()(const Syn2 &s) const {
        uint64_t h = s.w[0] * 0x9e3779b97f4a7c15ULL;
        h ^= (s.w[1] * 0xbf58476d1ce4e5b9ULL);
        h = (h << 23) | (h >> 41);
        h ^= (s.w[2] * 0x94d049bb133111ebULL);
        return static_cast<size_t>(h ^ (h >> 31));
    }
};

struct Rref2 {
    std::vector<Bits2N> basis;
    std::vector<int> pivs;
};

Rref2 rref_gf2(const std::vector<std::vector<uint8_t>> &rows, int ncols) {
    int nwords = (ncols + 63) >> 6;
    std::vector<Bits2N> mat;
    mat.reserve(rows.size());
    for (const auto &r : rows) {
        Bits2N v;
        for (int c = 0; c < ncols; c++) if (r[static_cast<size_t>(c)] & 1) v.set(c);
        mat.push_back(v);
    }
    int nrows = static_cast<int>(mat.size());
    std::vector<int> pivs;
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int p = -1;
        for (int i = r; i < nrows; i++) if (mat[static_cast<size_t>(i)].get(c)) { p = i; break; }
        if (p < 0) continue;
        if (p != r) std::swap(mat[static_cast<size_t>(r)], mat[static_cast<size_t>(p)]);
        const Bits2N &prow = mat[static_cast<size_t>(r)];
        for (int i = 0; i < nrows; i++) {
            if (i != r && mat[static_cast<size_t>(i)].get(c)) mat[static_cast<size_t>(i)].xor_inplace(prow, nwords);
        }
        pivs.push_back(c);
        r++;
    }
    mat.resize(static_cast<size_t>(r));
    return {std::move(mat), std::move(pivs)};
}

bool in_rowspace_gf2(const Rref2 &rr, const Pauli2 &p, int n) {
    int ncols = 2 * n;
    int nwords = (ncols + 63) >> 6;
    Bits2N cur;
    for (int q = 0; q < n; q++) {
        int a = p.axis(q);
        if (a & 1) cur.set(q);
        if (a & 2) cur.set(n + q);
    }
    for (size_t i = 0; i < rr.pivs.size(); i++) {
        if (cur.get(rr.pivs[i])) cur.xor_inplace(rr.basis[i], nwords);
    }
    return cur.is_zero(nwords);
}

std::vector<std::vector<uint8_t>> compute_s_perp_gf2(const std::vector<std::vector<uint8_t>> &H, int n) {
    int ncols = 2 * n;
    std::vector<std::vector<uint8_t>> eqs;
    eqs.reserve(H.size());
    for (const auto &r : H) {
        std::vector<uint8_t> e(static_cast<size_t>(ncols), 0);
        for (int q = 0; q < n; q++) {
            e[static_cast<size_t>(q)] = static_cast<uint8_t>(r[static_cast<size_t>(n + q)] & 1);
            e[static_cast<size_t>(n + q)] = static_cast<uint8_t>(r[static_cast<size_t>(q)] & 1);
        }
        eqs.push_back(std::move(e));
    }
    auto rr = rref_gf2(eqs, ncols);
    std::vector<bool> is_piv(static_cast<size_t>(ncols), false);
    for (int p : rr.pivs) is_piv[static_cast<size_t>(p)] = true;
    std::vector<std::vector<uint8_t>> basis;
    for (int f = 0; f < ncols; f++) {
        if (is_piv[static_cast<size_t>(f)]) continue;
        std::vector<uint8_t> v(static_cast<size_t>(ncols), 0);
        v[static_cast<size_t>(f)] = 1;
        for (size_t i = 0; i < rr.pivs.size(); i++) {
            if (rr.basis[i].get(f)) v[static_cast<size_t>(rr.pivs[i])] = 1;
        }
        basis.push_back(std::move(v));
    }
    return basis;
}

bool load_matrix(const std::string &path, int &n, int &m, std::vector<std::vector<uint8_t>> &H) {
    std::ifstream in(path);
    if (!in) return false;
    in >> n >> m;
    if (n <= 0 || n > MAX_N || m <= 0 || m > MAX_M) return false;
    H.assign(static_cast<size_t>(m), std::vector<uint8_t>(static_cast<size_t>(2 * n), 0));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < 2 * n; j++) {
            int v = 0; in >> v;
            H[static_cast<size_t>(i)][static_cast<size_t>(j)] = static_cast<uint8_t>(v & 1);
        }
    }
    return true;
}

int run_isd_mode(const std::string &path, int trials, uint64_t seed) {
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    if (!load_matrix(path, n, m, H)) return 2;
    int ncols = 2 * n;
    int nw = (n + 63) >> 6;
    int nwords = (ncols + 63) >> 6;
    auto s_rr = rref_gf2(H, ncols);
    int rank = static_cast<int>(s_rr.pivs.size());
    int k = n - rank;
    int best_w = n + 1;
    Pauli2 best_p;
    if (k > 0) {
        auto perp = compute_s_perp_gf2(H, n);
        int dim_p = static_cast<int>(perp.size());
        SplitMix64 rng(seed);
        std::vector<int> perm(static_cast<size_t>(n));
        std::iota(perm.begin(), perm.end(), 0);
        std::vector<int> col_ord(static_cast<size_t>(ncols));
        std::vector<Bits2N> mat(static_cast<size_t>(dim_p));
        std::vector<Pauli2> p_rows(static_cast<size_t>(dim_p));

        for (int tr = 0; tr < trials; tr++) {
            for (int i = n - 1; i > 0; i--) {
                std::swap(perm[static_cast<size_t>(i)], perm[static_cast<size_t>(rng.randint(i + 1))]);
            }
            for (int i = 0; i < n; i++) {
                int flip = rng.randint(2);
                col_ord[static_cast<size_t>(2 * i)] = flip ? (n + perm[static_cast<size_t>(i)]) : perm[static_cast<size_t>(i)];
                col_ord[static_cast<size_t>(2 * i + 1)] = flip ? perm[static_cast<size_t>(i)] : (n + perm[static_cast<size_t>(i)]);
            }
            for (int r = 0; r < dim_p; r++) {
                Bits2N v;
                const auto &src = perp[static_cast<size_t>(r)];
                for (int c = 0; c < ncols; c++) if (src[static_cast<size_t>(col_ord[static_cast<size_t>(c)])]) v.set(c);
                mat[static_cast<size_t>(r)] = v;
            }
            int r = 0;
            for (int c = 0; c < ncols && r < dim_p; c++) {
                int p = -1;
                for (int i = r; i < dim_p; i++) if (mat[static_cast<size_t>(i)].get(c)) { p = i; break; }
                if (p < 0) continue;
                if (p != r) std::swap(mat[static_cast<size_t>(r)], mat[static_cast<size_t>(p)]);
                const Bits2N &prow = mat[static_cast<size_t>(r)];
                for (int i = 0; i < dim_p; i++) {
                    if (i != r && mat[static_cast<size_t>(i)].get(c)) mat[static_cast<size_t>(i)].xor_inplace(prow, nwords);
                }
                r++;
            }
            for (int i = 0; i < dim_p; i++) {
                Pauli2 pr;
                const Bits2N &v = mat[static_cast<size_t>(i)];
                for (int c = 0; c < ncols; c++) {
                    if (!v.get(c)) continue;
                    int orig = col_ord[static_cast<size_t>(c)];
                    if (orig < n) pr.flip_axis(orig, 1); else pr.flip_axis(orig - n, 2);
                }
                p_rows[static_cast<size_t>(i)] = pr;
                int wt = pr.weight(nw);
                if (wt > 0 && wt < best_w && !in_rowspace_gf2(s_rr, pr, n)) { best_w = wt; best_p = pr; }
            }
            for (int i = 0; i < dim_p; i++) {
                const Pauli2 &pi = p_rows[static_cast<size_t>(i)];
                for (int j = i + 1; j < dim_p; j++) {
                    const Pauli2 &pj = p_rows[static_cast<size_t>(j)];
                    int wx = weight_xor(pi, pj, nw);
                    if (wx > 0 && wx < best_w) {
                        Pauli2 cand = pi ^ pj;
                        if (!in_rowspace_gf2(s_rr, cand, n)) { best_w = wx; best_p = cand; }
                    }
                }
            }
        }
    }
    auto dense = best_p.to_dense(n);
    std::cout << "{\"n\":" << n << ",\"m\":" << m << ",\"rank\":" << rank
              << ",\"k\":" << k << ",\"isd_trials\":" << trials
              << ",\"d_ub\":" << best_w << ",\"witness_logical\":[";
    for (size_t i = 0; i < dense.size(); i++) { if (i) std::cout << ","; std::cout << static_cast<int>(dense[i]); }
    std::cout << "]}\n";
    return 0;
}

struct BnbSolver {
    int n = 0, m = 0, nw = 0, max_s_wt = 0;
    Rref2 s_rr;
    std::vector<Pauli2> op_p;
    std::vector<Syn2> op_s;
    std::vector<std::vector<int>> check_ops;
    std::vector<Syn2> adj_checks; // union of syndromes of all single-qubit Paulis touching check ck
    std::unordered_map<Syn2, Pauli2, Syn2Hash> small;
    std::vector<uint8_t> used_q;
    std::vector<uint8_t> blocked_op;
    uint64_t nodes = 0;
    uint64_t node_limit = 0;
    double time_limit_s = 0.0;
    std::chrono::steady_clock::time_point t0;
    bool hit_limit = false;
    bool found_logical = false;
    Pauli2 found_p;
    int found_wt = 0;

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

    int pick_mrv_check(const Syn2 &s) const {
        int best_ck = -1;
        int best_cnt = 1000000;
        for (int w = 0; w < MW; w++) {
            uint64_t bits = s.w[static_cast<size_t>(w)];
            while (bits) {
                int b = __builtin_ctzll(bits);
                bits &= bits - 1ULL;
                int ck = (w << 6) + b;
                int cnt = 0;
                for (int oi : check_ops[static_cast<size_t>(ck)]) {
                    if (!used_q[static_cast<size_t>(oi / 3)] && !blocked_op[static_cast<size_t>(oi)]) cnt++;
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

    void dfs(const Pauli2 &p, const Syn2 &s, int left) {
        nodes++;
        if (check_limits()) return;
        if (s.is_zero()) {
            if (!in_rowspace_gf2(s_rr, p, n)) {
                found_logical = true;
                found_p = p;
                found_wt = p.weight(nw);
            }
            return;
        }
        if (left == 2) {
            auto it = small.find(s);
            if (it != small.end()) {
                Pauli2 cand = p ^ it->second;
                if (!in_rowspace_gf2(s_rr, cand, n)) {
                    found_logical = true;
                    found_p = cand;
                    found_wt = cand.weight(nw);
                }
            }
            return;
        }
        if (left == 1) {
            auto it = small.find(s);
            if (it != small.end() && it->second.weight(nw) <= 1) {
                Pauli2 cand = p ^ it->second;
                if (!in_rowspace_gf2(s_rr, cand, n)) {
                    found_logical = true;
                    found_p = cand;
                    found_wt = cand.weight(nw);
                }
            }
            return;
        }
        // Greedy violated-check packing lower bound: pairwise non-co-flippable violated checks need distinct Paulis
        Syn2 rem = s;
        int pack = 0;
        while (!rem.is_zero()) {
            if (++pack > left) return;
            int bit = rem.first_bit();
            rem = rem.and_not(adj_checks[static_cast<size_t>(bit)]);
        }

        int ck = pick_mrv_check(s);
        if (ck < 0) return;
        const auto &cands = check_ops[static_cast<size_t>(ck)];
        int max_rem_syn = max_s_wt * (left - 1);
        std::vector<int> trail;
        trail.reserve(cands.size());
        for (int oi : cands) {
            int q = oi / 3;
            if (used_q[static_cast<size_t>(q)] || blocked_op[static_cast<size_t>(oi)]) continue;
            Syn2 ns = s ^ op_s[static_cast<size_t>(oi)];
            if (ns.popcount() <= max_rem_syn) {
                used_q[static_cast<size_t>(q)] = 1;
                dfs(p ^ op_p[static_cast<size_t>(oi)], ns, left - 1);
                used_q[static_cast<size_t>(q)] = 0;
                if (found_logical || hit_limit) break;
            }
            trail.push_back(oi);
            blocked_op[static_cast<size_t>(oi)] = 1;
        }
        for (int oi : trail) blocked_op[static_cast<size_t>(oi)] = 0;
    }
};

int run_bnb_mode(
    const std::string &path, int d_target, int block_size, int block_sel, int axis_sel,
    int br_lo, int br_hi, uint64_t node_limit, double time_limit_s
) {
    auto t0 = std::chrono::steady_clock::now();
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    if (!load_matrix(path, n, m, H)) return 2;
    if (d_target < 3) return 2;

    BnbSolver sol;
    sol.n = n; sol.m = m; sol.nw = (n + 63) >> 6;
    sol.s_rr = rref_gf2(H, 2 * n);
    sol.node_limit = node_limit;
    sol.time_limit_s = time_limit_s;
    sol.t0 = t0;
    sol.op_p.resize(static_cast<size_t>(3 * n));
    sol.op_s.resize(static_cast<size_t>(3 * n));
    sol.check_ops.assign(static_cast<size_t>(m), {});
    sol.adj_checks.assign(static_cast<size_t>(m), Syn2{});
    sol.used_q.assign(static_cast<size_t>(n), 0);
    sol.blocked_op.assign(static_cast<size_t>(3 * n), 0);

    sol.small.reserve(static_cast<size_t>(9 * n * n / 2 + 4 * n + 16));
    sol.small.emplace(Syn2{}, Pauli2{});

    bool wt2_injective = true;
    Pauli2 col_wit;
    int col_wt = 0;

    // Pass 1: build all single-qubit operators + check ALL weight <= 1 collisions (guarantees d <= 2 caught first!)
    for (int q = 0; q < n; q++) {
        for (int a = 1; a <= 3; a++) {
            int oi = 3 * q + (a - 1);
            Pauli2 p; p.flip_axis(q, a);
            Syn2 s;
            int ax = a & 1, az = (a >> 1) & 1;
            for (int r = 0; r < m; r++) {
                int v = (static_cast<int>(H[static_cast<size_t>(r)][static_cast<size_t>(q)]) & az) ^
                        (static_cast<int>(H[static_cast<size_t>(r)][static_cast<size_t>(n + q)]) & ax);
                if (v) { s.set(r); sol.check_ops[static_cast<size_t>(r)].push_back(oi); }
            }
            for (int r = 0; r < m; r++) if (s.get(r)) sol.adj_checks[static_cast<size_t>(r)] = sol.adj_checks[static_cast<size_t>(r)] | s;
            int sw = s.popcount();
            if (sw > sol.max_s_wt) sol.max_s_wt = sw;
            sol.op_p[static_cast<size_t>(oi)] = p;
            sol.op_s[static_cast<size_t>(oi)] = s;

            if (wt2_injective) {
                auto it1 = sol.small.find(s);
                if (it1 != sol.small.end()) {
                    Pauli2 cand = p ^ it1->second;
                    if (!in_rowspace_gf2(sol.s_rr, cand, n)) {
                        wt2_injective = false; col_wit = cand; col_wt = cand.weight(sol.nw);
                    }
                } else {
                    sol.small.emplace(s, p);
                }
            }
        }
    }

    // Pass 2: only if Pass 1 clean (d >= 3), check ALL weight-2 pairs (guarantees d <= 4 caught before BnB!)
    if (wt2_injective) {
        for (int q = 0; q < n && wt2_injective; q++) {
            for (int a = 0; a < 3 && wt2_injective; a++) {
                int oi = 3 * q + a;
                const Syn2 &s = sol.op_s[static_cast<size_t>(oi)];
                const Pauli2 &p = sol.op_p[static_cast<size_t>(oi)];
                for (int prev = 0; prev < 3 * q; prev++) {
                    Syn2 s2 = s ^ sol.op_s[static_cast<size_t>(prev)];
                    Pauli2 p2 = p ^ sol.op_p[static_cast<size_t>(prev)];
                    auto it2 = sol.small.find(s2);
                    if (it2 != sol.small.end()) {
                        Pauli2 cand = p2 ^ it2->second;
                        if (!in_rowspace_gf2(sol.s_rr, cand, n)) {
                            wt2_injective = false; col_wit = cand; col_wt = cand.weight(sol.nw);
                            break;
                        }
                    } else {
                        sol.small.emplace(s2, p2);
                    }
                }
            }
        }
    }

    int total_branches = 0;
    std::string final_status = "excluded";
    if (!wt2_injective) {
        final_status = "found_logical";
        sol.found_logical = true;
        sol.found_p = col_wit;
        sol.found_wt = col_wt;
    } else if (d_target >= 5) {
        if (block_size > 0) {
            if (n % block_size != 0) return 2;
            int nblocks = n / block_size;
            int b_lo = (block_sel < 0) ? 0 : block_sel;
            int b_hi = (block_sel < 0) ? nblocks - 1 : block_sel;
            int a_lo = (axis_sel < 0) ? 1 : axis_sel;
            int a_hi = (axis_sel < 0) ? 3 : axis_sel;

            for (int blk = b_lo; blk <= b_hi && !sol.found_logical && !sol.hit_limit; blk++) {
                std::fill(sol.used_q.begin(), sol.used_q.end(), 0);
                std::fill(sol.blocked_op.begin(), sol.blocked_op.end(), 0);
                for (int q = 0; q < blk * block_size; q++) sol.used_q[static_cast<size_t>(q)] = 1;
                int root_q = blk * block_size;
                for (int ax = a_lo; ax <= a_hi && !sol.found_logical && !sol.hit_limit; ax++) {
                    int root_oi = 3 * root_q + (ax - 1);
                    sol.used_q[static_cast<size_t>(root_q)] = 1;
                    Pauli2 rp = sol.op_p[static_cast<size_t>(root_oi)];
                    Syn2 rs = sol.op_s[static_cast<size_t>(root_oi)];

                    if (br_lo > 0 || br_hi < 9999 || (block_sel >= 0 && axis_sel >= 1)) {
                        int ck = sol.pick_mrv_check(rs);
                        const auto &cands = sol.check_ops[static_cast<size_t>(ck)];
                        std::vector<int> elig;
                        for (int oi : cands) {
                            if (!sol.used_q[static_cast<size_t>(oi / 3)] && !sol.blocked_op[static_cast<size_t>(oi)]) elig.push_back(oi);
                        }
                        total_branches = static_cast<int>(elig.size());
                        int hi = std::min(br_hi, total_branches);
                        for (int bi = 0; bi < std::min(br_lo, total_branches); bi++) {
                            sol.blocked_op[static_cast<size_t>(elig[static_cast<size_t>(bi)])] = 1;
                        }
                        int max_rem_syn = sol.max_s_wt * (d_target - 2);
                        for (int bi = br_lo; bi < hi && !sol.found_logical && !sol.hit_limit; bi++) {
                            int oi = elig[static_cast<size_t>(bi)];
                            int q = oi / 3;
                            Syn2 ns = rs ^ sol.op_s[static_cast<size_t>(oi)];
                            if (ns.popcount() <= max_rem_syn) {
                                sol.used_q[static_cast<size_t>(q)] = 1;
                                sol.dfs(rp ^ sol.op_p[static_cast<size_t>(oi)], ns, d_target - 2);
                                sol.used_q[static_cast<size_t>(q)] = 0;
                            }
                            sol.blocked_op[static_cast<size_t>(oi)] = 1;
                        }
                        for (int oi : elig) sol.blocked_op[static_cast<size_t>(oi)] = 0;
                    } else {
                        sol.dfs(rp, rs, d_target - 1);
                    }
                    sol.used_q[static_cast<size_t>(root_q)] = 0;
                }
            }
        } else {
            std::fill(sol.used_q.begin(), sol.used_q.end(), 0);
            std::fill(sol.blocked_op.begin(), sol.blocked_op.end(), 0);
            for (int q = 0; q < n && !sol.found_logical && !sol.hit_limit; q++) {
                sol.used_q[static_cast<size_t>(q)] = 1;
                for (int ax = 1; ax <= 3 && !sol.found_logical && !sol.hit_limit; ax++) {
                    int oi = 3 * q + (ax - 1);
                    sol.dfs(sol.op_p[static_cast<size_t>(oi)], sol.op_s[static_cast<size_t>(oi)], d_target - 1);
                }
            }
        }
        if (sol.found_logical) final_status = "found_logical";
        else if (sol.hit_limit) final_status = "incomplete";
        else final_status = "excluded";
    }

    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    auto dense = sol.found_logical ? sol.found_p.to_dense(n) : std::vector<uint8_t>{};
    std::cout << "{\"n\":" << n << ",\"m\":" << m << ",\"rank\":" << sol.s_rr.pivs.size()
              << ",\"k\":" << (n - static_cast<int>(sol.s_rr.pivs.size()))
              << ",\"d_target\":" << d_target << ",\"block_size\":" << block_size
              << ",\"max_s_wt\":" << sol.max_s_wt
              << ",\"wt2_injective\":" << (wt2_injective ? "true" : "false")
              << ",\"total_branches\":" << total_branches
              << ",\"total_nodes\":" << sol.nodes
              << ",\"wall_s\":" << wall
              << ",\"final_status\":\"" << final_status << "\""
              << ",\"found_weight\":" << sol.found_wt
              << ",\"witness_logical\":[";
    for (size_t i = 0; i < dense.size(); i++) { if (i) std::cout << ","; std::cout << static_cast<int>(dense[i]); }
    std::cout << "]}\n";
    return 0;
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 5 || std::string(argv[1]) != "--mode") return 2;
    std::string mode = argv[2];
    if (mode == "isd" && argc >= 6) {
        return run_isd_mode(argv[3], std::atoi(argv[4]), std::strtoull(argv[5], nullptr, 10));
    }
    if (mode == "bnb" && argc >= 12) {
        return run_bnb_mode(
            argv[3], std::atoi(argv[4]), std::atoi(argv[5]), std::atoi(argv[6]),
            std::atoi(argv[7]), std::atoi(argv[8]), std::atoi(argv[9]),
            std::strtoull(argv[10], nullptr, 10), std::atof(argv[11])
        );
    }
    return 2;
}
