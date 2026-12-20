// Clean-room ISO C++20 Non-CSS GF(p) (p in {2, 3}) Damped Serial p^2-ary BP + Qudit-Level Min-Weight OSD-0/CS-2 Code-Capacity Decoder (Copyright (c) 2026 Keven Crick, Apache-2.0).
// Standard C++20 stdlib only; zero external libraries; compile with -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -Werror.
//
// Modes:
//   --mode unit <p> <mat_file> <wt1_all> <wt2_samples> <wt3_samples> <wit_file> <seed>
//   --mode mc   <p> <mat_file> <p_dep> <shots> <max_iter> <osd_l1_q> <osd_l2_q> <seed>

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

namespace {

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
    int p = 2;
    int p2 = 4;
    std::array<uint8_t, 4> inv{};
    std::array<uint8_t, 4> neg{};
    explicit FieldP(int prime) : p((prime == 2 || prime == 3) ? prime : 2), p2(p * p) {
        if (prime != 2 && prime != 3) std::exit(2);
        for (int a = 0; a < p && a < 4; a++) neg.at(static_cast<size_t>(a)) = static_cast<uint8_t>((p - a) % p);
        for (int a = 1; a < p && a < 4; a++) {
            for (int b = 1; b < p && b < 4; b++) {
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

bool load_matrix(const std::string &path, int p, int &n, int &m, std::vector<std::vector<uint8_t>> &H) {
    std::ifstream in(path);
    if (!in) return false;
    in >> n >> m;
    if (n <= 0 || n > 512 || m <= 0 || m > 512) return false;
    H.assign(static_cast<size_t>(m), std::vector<uint8_t>(static_cast<size_t>(2 * n), 0));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < 2 * n; j++) {
            int v = 0; in >> v;
            H[static_cast<size_t>(i)][static_cast<size_t>(j)] = static_cast<uint8_t>((v % p + p) % p);
        }
    }
    return true;
}

struct Edge {
    int ck = 0;
    int q = 0;
    std::array<uint8_t, 9> pair_val{};
};

struct QuditAsg {
    int n_cols = 0;
    std::array<int, 2> fc{};
    std::array<uint8_t, 2> fv{};
};

struct BpOsdDecoder {
    FieldP F;
    int n = 0;
    int m = 0;
    int n_edges = 0;
    std::vector<std::vector<uint8_t>> H;
    std::vector<std::vector<uint8_t>> A;
    RrefP s_rr;
    std::vector<Edge> edges;
    std::vector<std::vector<int>> ck_edges;
    std::vector<std::vector<int>> q_edges;

    std::vector<std::array<double, 3>> q_to_c;
    std::vector<std::array<double, 3>> c_to_q;
    std::vector<std::array<double, 9>> belief;
    std::vector<std::array<int64_t, 9>> nll_q;
    std::vector<double> p_err_q;
    std::vector<double> p_x_q;
    std::vector<double> p_z_q;
    std::vector<int> q_ord;
    std::vector<int> col_ord;
    std::vector<std::vector<uint8_t>> osd_mat;
    std::vector<uint8_t> osd_rhs;
    std::vector<int> piv_pos;
    std::vector<int> piv_xz;
    std::vector<uint8_t> is_piv;
    std::vector<uint8_t> e_bp;
    std::vector<uint8_t> e_osd0;
    std::vector<uint8_t> e_osdcs2;
    std::vector<uint8_t> e_tmp;
    std::vector<uint8_t> syn_tmp;
    std::vector<uint8_t> res_vec;

    BpOsdDecoder(int p, int n_in, int m_in, const std::vector<std::vector<uint8_t>> &H_in)
        : F(p), n(n_in), m(m_in), H(H_in) {
        s_rr = rref_gfp(H, 2 * n, F);
        A.assign(static_cast<size_t>(m), std::vector<uint8_t>(static_cast<size_t>(2 * n), 0));
        ck_edges.assign(static_cast<size_t>(m), {});
        q_edges.assign(static_cast<size_t>(n), {});
        for (int i = 0; i < m; i++) {
            for (int q = 0; q < n; q++) {
                uint8_t hx = H[static_cast<size_t>(i)][static_cast<size_t>(q)];
                uint8_t hz = H[static_cast<size_t>(i)][static_cast<size_t>(n + q)];
                A[static_cast<size_t>(i)][static_cast<size_t>(2 * q)] = F.neg[hz];
                A[static_cast<size_t>(i)][static_cast<size_t>(2 * q + 1)] = hx;
                if (hx || hz) {
                    int ei = static_cast<int>(edges.size());
                    Edge e;
                    e.ck = i;
                    e.q = q;
                    for (int a = 0; a < F.p2; a++) {
                        uint8_t ex = static_cast<uint8_t>(a / F.p);
                        uint8_t ez = static_cast<uint8_t>(a % F.p);
                        e.pair_val[static_cast<size_t>(a)] = F.sub(F.mul(hx, ez), F.mul(hz, ex));
                    }
                    edges.push_back(e);
                    ck_edges[static_cast<size_t>(i)].push_back(ei);
                    q_edges[static_cast<size_t>(q)].push_back(ei);
                }
            }
        }
        n_edges = static_cast<int>(edges.size());
        q_to_c.resize(static_cast<size_t>(n_edges));
        c_to_q.resize(static_cast<size_t>(n_edges));
        belief.resize(static_cast<size_t>(n));
        nll_q.resize(static_cast<size_t>(n));
        p_err_q.resize(static_cast<size_t>(n));
        p_x_q.resize(static_cast<size_t>(n));
        p_z_q.resize(static_cast<size_t>(n));
        q_ord.resize(static_cast<size_t>(n));
        col_ord.resize(static_cast<size_t>(2 * n));
        osd_mat.assign(static_cast<size_t>(m), std::vector<uint8_t>(static_cast<size_t>(2 * n), 0));
        osd_rhs.assign(static_cast<size_t>(m), 0);
        is_piv.assign(static_cast<size_t>(2 * n), 0);
        e_bp.assign(static_cast<size_t>(2 * n), 0);
        e_osd0.assign(static_cast<size_t>(2 * n), 0);
        e_osdcs2.assign(static_cast<size_t>(2 * n), 0);
        e_tmp.assign(static_cast<size_t>(2 * n), 0);
        syn_tmp.assign(static_cast<size_t>(m), 0);
        res_vec.assign(static_cast<size_t>(2 * n), 0);
    }

    void compute_syndrome(const std::vector<uint8_t> &err_xz, std::vector<uint8_t> &syn) const {
        for (int i = 0; i < m; i++) {
            uint8_t acc = 0;
            for (int ei : ck_edges[static_cast<size_t>(i)]) {
                int q = edges[static_cast<size_t>(ei)].q;
                uint8_t st = static_cast<uint8_t>(err_xz[static_cast<size_t>(q)] * F.p + err_xz[static_cast<size_t>(n + q)]);
                acc = F.add(acc, edges[static_cast<size_t>(ei)].pair_val[st]);
            }
            syn[static_cast<size_t>(i)] = acc;
        }
    }

    bool syndrome_matches(const std::vector<uint8_t> &cand_xz, const std::vector<uint8_t> &target_syn) {
        compute_syndrome(cand_xz, syn_tmp);
        return syn_tmp == target_syn;
    }

    bool is_logical_error(const std::vector<uint8_t> &err_xz, const std::vector<uint8_t> &rec_xz) {
        for (int j = 0; j < 2 * n; j++) {
            res_vec[static_cast<size_t>(j)] = F.sub(err_xz[static_cast<size_t>(j)], rec_xz[static_cast<size_t>(j)]);
        }
        return !in_rowspace_gfp(s_rr, res_vec, F);
    }

    inline std::pair<int, int64_t> eval_map_cost(const std::vector<uint8_t> &vec_xz) const {
        int wt = 0;
        int64_t nl = 0;
        for (int q = 0; q < n; q++) {
            uint8_t ex = vec_xz[static_cast<size_t>(q)];
            uint8_t ez = vec_xz[static_cast<size_t>(n + q)];
            if (ex || ez) wt++;
            nl += nll_q[static_cast<size_t>(q)][static_cast<size_t>(ex * F.p + ez)];
        }
        return {wt, nl};
    }

    // Damped SERIAL (layered check-node) p^2-ary sum-product BP (eliminates parallel it=1 flooding overshoot)
    bool run_bp(const std::vector<uint8_t> &syn, double p_dep, int max_iter, int &iters_used) {
        std::array<double, 9> prior{};
        prior[0] = 1.0 - p_dep;
        double p_each = p_dep / static_cast<double>(F.p2 - 1);
        for (int a = 1; a < F.p2; a++) prior[static_cast<size_t>(a)] = p_each;

        for (int ei = 0; ei < n_edges; ei++) {
            std::array<double, 3> qm{0.0, 0.0, 0.0};
            const auto &pv = edges[static_cast<size_t>(ei)].pair_val;
            for (int a = 0; a < F.p2; a++) qm[pv[static_cast<size_t>(a)]] += prior[static_cast<size_t>(a)];
            q_to_c[static_cast<size_t>(ei)] = qm;
            for (int u = 0; u < F.p; u++) c_to_q[static_cast<size_t>(ei)][static_cast<size_t>(u)] = 1.0 / static_cast<double>(F.p);
        }
        for (int q = 0; q < n; q++) belief[static_cast<size_t>(q)] = prior;

        bool all_zero = true;
        for (uint8_t sv : syn) if (sv) { all_zero = false; break; }
        if (all_zero) {
            std::fill(e_bp.begin(), e_bp.end(), 0);
            iters_used = 0;
            return true;
        }

        const double damp = 0.25;
        std::vector<std::array<double, 3>> c_pref, c_suff;
        std::vector<std::array<double, 9>> v_pref, v_suff;

        for (int it = 1; it <= max_iter; it++) {
            for (int i = 0; i < m; i++) {
                const auto &ce = ck_edges[static_cast<size_t>(i)];
                int deg = static_cast<int>(ce.size());
                if (deg == 0) continue;
                c_pref.resize(static_cast<size_t>(deg));
                c_suff.resize(static_cast<size_t>(deg));
                c_pref[0] = {1.0, 0.0, 0.0};
                for (int k = 1; k < deg; k++) {
                    const auto &prev = c_pref[static_cast<size_t>(k - 1)];
                    const auto &qm = q_to_c[static_cast<size_t>(ce[static_cast<size_t>(k - 1)])];
                    std::array<double, 3> cur{0.0, 0.0, 0.0};
                    for (int u = 0; u < F.p; u++) {
                        for (int v = 0; v < F.p; v++) {
                            cur[F.add(static_cast<uint8_t>(u), static_cast<uint8_t>(v))] += prev[static_cast<size_t>(u)] * qm[static_cast<size_t>(v)];
                        }
                    }
                    c_pref[static_cast<size_t>(k)] = cur;
                }
                c_suff[static_cast<size_t>(deg - 1)] = {1.0, 0.0, 0.0};
                for (int k = deg - 2; k >= 0; k--) {
                    const auto &nxt = c_suff[static_cast<size_t>(k + 1)];
                    const auto &qm = q_to_c[static_cast<size_t>(ce[static_cast<size_t>(k + 1)])];
                    std::array<double, 3> cur{0.0, 0.0, 0.0};
                    for (int u = 0; u < F.p; u++) {
                        for (int v = 0; v < F.p; v++) {
                            cur[F.add(static_cast<uint8_t>(u), static_cast<uint8_t>(v))] += nxt[static_cast<size_t>(u)] * qm[static_cast<size_t>(v)];
                        }
                    }
                    c_suff[static_cast<size_t>(k)] = cur;
                }
                uint8_t si = syn[static_cast<size_t>(i)];
                for (int k = 0; k < deg; k++) {
                    const auto &pr = c_pref[static_cast<size_t>(k)];
                    const auto &sf = c_suff[static_cast<size_t>(k)];
                    std::array<double, 3> oth{0.0, 0.0, 0.0};
                    for (int u = 0; u < F.p; u++) {
                        for (int v = 0; v < F.p; v++) {
                            oth[F.add(static_cast<uint8_t>(u), static_cast<uint8_t>(v))] += pr[static_cast<size_t>(u)] * sf[static_cast<size_t>(v)];
                        }
                    }
                    std::array<double, 3> rm{0.0, 0.0, 0.0};
                    double rsum = 0.0;
                    for (int u = 0; u < F.p; u++) {
                        rm[static_cast<size_t>(u)] = oth[F.sub(si, static_cast<uint8_t>(u))];
                        rsum += rm[static_cast<size_t>(u)];
                    }
                    if (rsum > 1e-300) {
                        for (int u = 0; u < F.p; u++) rm[static_cast<size_t>(u)] /= rsum;
                    } else {
                        for (int u = 0; u < F.p; u++) rm[static_cast<size_t>(u)] = 1.0 / static_cast<double>(F.p);
                    }
                    c_to_q[static_cast<size_t>(ce[static_cast<size_t>(k)])] = rm;
                }

                // Immediately propagate updated check i into its incident variable nodes (serial schedule)
                for (int ei_u : ce) {
                    int q = edges[static_cast<size_t>(ei_u)].q;
                    const auto &qe = q_edges[static_cast<size_t>(q)];
                    int qd = static_cast<int>(qe.size());
                    v_pref.resize(static_cast<size_t>(qd));
                    v_suff.resize(static_cast<size_t>(qd));
                    v_pref[0] = prior;
                    for (int k = 1; k < qd; k++) {
                        int pe = qe[static_cast<size_t>(k - 1)];
                        const auto &rm = c_to_q[static_cast<size_t>(pe)];
                        const auto &pv = edges[static_cast<size_t>(pe)].pair_val;
                        double ssum = 0.0;
                        for (int a = 0; a < F.p2; a++) {
                            double val = v_pref[static_cast<size_t>(k - 1)][static_cast<size_t>(a)] * rm[pv[static_cast<size_t>(a)]];
                            v_pref[static_cast<size_t>(k)][static_cast<size_t>(a)] = val;
                            ssum += val;
                        }
                        if (ssum > 1e-300) {
                            for (int a = 0; a < F.p2; a++) v_pref[static_cast<size_t>(k)][static_cast<size_t>(a)] /= ssum;
                        } else {
                            for (int a = 0; a < F.p2; a++) v_pref[static_cast<size_t>(k)][static_cast<size_t>(a)] = 1.0 / static_cast<double>(F.p2);
                        }
                    }
                    for (int a = 0; a < F.p2; a++) v_suff[static_cast<size_t>(qd - 1)][static_cast<size_t>(a)] = 1.0;
                    for (int k = qd - 2; k >= 0; k--) {
                        int ne = qe[static_cast<size_t>(k + 1)];
                        const auto &rm = c_to_q[static_cast<size_t>(ne)];
                        const auto &pv = edges[static_cast<size_t>(ne)].pair_val;
                        double ssum = 0.0;
                        for (int a = 0; a < F.p2; a++) {
                            double val = v_suff[static_cast<size_t>(k + 1)][static_cast<size_t>(a)] * rm[pv[static_cast<size_t>(a)]];
                            v_suff[static_cast<size_t>(k)][static_cast<size_t>(a)] = val;
                            ssum += val;
                        }
                        if (ssum > 1e-300) {
                            for (int a = 0; a < F.p2; a++) v_suff[static_cast<size_t>(k)][static_cast<size_t>(a)] /= ssum;
                        } else {
                            for (int a = 0; a < F.p2; a++) v_suff[static_cast<size_t>(k)][static_cast<size_t>(a)] = 1.0 / static_cast<double>(F.p2);
                        }
                    }
                    int le = qe[static_cast<size_t>(qd - 1)];
                    const auto &lrm = c_to_q[static_cast<size_t>(le)];
                    const auto &lpv = edges[static_cast<size_t>(le)].pair_val;
                    double bsum = 0.0;
                    for (int a = 0; a < F.p2; a++) {
                        double val = v_pref[static_cast<size_t>(qd - 1)][static_cast<size_t>(a)] * lrm[lpv[static_cast<size_t>(a)]];
                        belief[static_cast<size_t>(q)][static_cast<size_t>(a)] = val;
                        bsum += val;
                    }
                    if (bsum > 1e-300) {
                        for (int a = 0; a < F.p2; a++) belief[static_cast<size_t>(q)][static_cast<size_t>(a)] /= bsum;
                    } else {
                        belief[static_cast<size_t>(q)] = prior;
                    }
                    for (int k = 0; k < qd; k++) {
                        int ei = qe[static_cast<size_t>(k)];
                        const auto &pv = edges[static_cast<size_t>(ei)].pair_val;
                        std::array<double, 3> qm{0.0, 0.0, 0.0};
                        for (int a = 0; a < F.p2; a++) {
                            qm[pv[static_cast<size_t>(a)]] += v_pref[static_cast<size_t>(k)][static_cast<size_t>(a)] * v_suff[static_cast<size_t>(k)][static_cast<size_t>(a)];
                        }
                        double qsum = 0.0;
                        for (int u = 0; u < F.p; u++) qsum += qm[static_cast<size_t>(u)];
                        if (qsum > 1e-300) {
                            for (int u = 0; u < F.p; u++) qm[static_cast<size_t>(u)] /= qsum;
                        } else {
                            for (int u = 0; u < F.p; u++) qm[static_cast<size_t>(u)] = 1.0 / static_cast<double>(F.p);
                        }
                        auto &old_q = q_to_c[static_cast<size_t>(ei)];
                        double dsum = 0.0;
                        for (int u = 0; u < F.p; u++) {
                            old_q[static_cast<size_t>(u)] = (1.0 - damp) * qm[static_cast<size_t>(u)] + damp * old_q[static_cast<size_t>(u)];
                            dsum += old_q[static_cast<size_t>(u)];
                        }
                        if (dsum > 1e-300) {
                            for (int u = 0; u < F.p; u++) old_q[static_cast<size_t>(u)] /= dsum;
                        }
                    }
                }
            }

            for (int q = 0; q < n; q++) {
                int best_a = 0;
                int64_t best_q = std::llround(belief[static_cast<size_t>(q)][0] * 1e12);
                for (int a = 1; a < F.p2; a++) {
                    int64_t qa = std::llround(belief[static_cast<size_t>(q)][static_cast<size_t>(a)] * 1e12);
                    if (qa > best_q) { best_q = qa; best_a = a; }
                }
                e_bp[static_cast<size_t>(q)] = static_cast<uint8_t>(best_a / F.p);
                e_bp[static_cast<size_t>(n + q)] = static_cast<uint8_t>(best_a % F.p);
            }
            if (syndrome_matches(e_bp, syn)) {
                iters_used = it;
                return true;
            }
        }
        iters_used = max_iter;
        return false;
    }

    // Qudit-Level Minimum-Pauli-Weight (tie-broken by BP NLL) Symplectic OSD-0 & OSD-CS-2 over F_p
    void run_osd(const std::vector<uint8_t> &syn, int osd_l1_q, int osd_l2_q, bool have_bp_sol) {
        int ncols = 2 * n;
        std::vector<int64_t> p_err_key(static_cast<size_t>(n), 0);
        for (int q = 0; q < n; q++) {
            const auto &bq = belief[static_cast<size_t>(q)];
            p_err_q[static_cast<size_t>(q)] = 1.0 - bq[0];
            p_err_key[static_cast<size_t>(q)] = std::llround(p_err_q[static_cast<size_t>(q)] * 1e12);
            double px = 0.0, pz = 0.0;
            for (int a = 0; a < F.p2; a++) {
                nll_q[static_cast<size_t>(q)][static_cast<size_t>(a)] = std::llround(-std::log(std::max(bq[static_cast<size_t>(a)], 1e-300)) * 1e9);
                if (a / F.p) px += bq[static_cast<size_t>(a)];
                if (a % F.p) pz += bq[static_cast<size_t>(a)];
            }
            p_x_q[static_cast<size_t>(q)] = px;
            p_z_q[static_cast<size_t>(q)] = pz;
            q_ord[static_cast<size_t>(q)] = q;
        }
        std::sort(q_ord.begin(), q_ord.end(), [&](int u, int v) {
            if (p_err_key[static_cast<size_t>(u)] != p_err_key[static_cast<size_t>(v)]) {
                return p_err_key[static_cast<size_t>(u)] > p_err_key[static_cast<size_t>(v)];
            }
            return u < v;
        });
        for (int i = 0; i < n; i++) {
            int q = q_ord[static_cast<size_t>(i)];
            int64_t kx = std::llround(p_x_q[static_cast<size_t>(q)] * 1e12);
            int64_t kz = std::llround(p_z_q[static_cast<size_t>(q)] * 1e12);
            if (kx >= kz) {
                col_ord[static_cast<size_t>(2 * i)] = 2 * q;
                col_ord[static_cast<size_t>(2 * i + 1)] = 2 * q + 1;
            } else {
                col_ord[static_cast<size_t>(2 * i)] = 2 * q + 1;
                col_ord[static_cast<size_t>(2 * i + 1)] = 2 * q;
            }
        }

        for (int i = 0; i < m; i++) {
            osd_rhs[static_cast<size_t>(i)] = syn[static_cast<size_t>(i)];
            const auto &ar = A[static_cast<size_t>(i)];
            auto &mr = osd_mat[static_cast<size_t>(i)];
            for (int c = 0; c < ncols; c++) mr[static_cast<size_t>(c)] = ar[static_cast<size_t>(col_ord[static_cast<size_t>(c)])];
        }

        std::fill(is_piv.begin(), is_piv.end(), 0);
        piv_pos.clear();
        piv_xz.clear();
        int r = 0;
        for (int c = 0; c < ncols && r < m; c++) {
            int pv = -1;
            for (int i = r; i < m; i++) if (osd_mat[static_cast<size_t>(i)][static_cast<size_t>(c)]) { pv = i; break; }
            if (pv < 0) continue;
            if (pv != r) {
                std::swap(osd_mat[static_cast<size_t>(r)], osd_mat[static_cast<size_t>(pv)]);
                std::swap(osd_rhs[static_cast<size_t>(r)], osd_rhs[static_cast<size_t>(pv)]);
            }
            uint8_t sc = F.inv[osd_mat[static_cast<size_t>(r)][static_cast<size_t>(c)]];
            if (sc != 1) {
                for (int j = c; j < ncols; j++) osd_mat[static_cast<size_t>(r)][static_cast<size_t>(j)] = F.mul(osd_mat[static_cast<size_t>(r)][static_cast<size_t>(j)], sc);
                osd_rhs[static_cast<size_t>(r)] = F.mul(osd_rhs[static_cast<size_t>(r)], sc);
            }
            const auto &prow = osd_mat[static_cast<size_t>(r)];
            uint8_t prhs = osd_rhs[static_cast<size_t>(r)];
            for (int i = 0; i < m; i++) {
                if (i == r) continue;
                uint8_t f = osd_mat[static_cast<size_t>(i)][static_cast<size_t>(c)];
                if (!f) continue;
                auto &irow = osd_mat[static_cast<size_t>(i)];
                for (int j = c; j < ncols; j++) {
                    if (prow[static_cast<size_t>(j)]) irow[static_cast<size_t>(j)] = F.sub(irow[static_cast<size_t>(j)], F.mul(f, prow[static_cast<size_t>(j)]));
                }
                if (prhs) osd_rhs[static_cast<size_t>(i)] = F.sub(osd_rhs[static_cast<size_t>(i)], F.mul(f, prhs));
            }
            is_piv[static_cast<size_t>(c)] = 1;
            piv_pos.push_back(c);
            int orig_c = col_ord[static_cast<size_t>(c)];
            piv_xz.push_back((orig_c & 1) ? (n + (orig_c >> 1)) : (orig_c >> 1));
            r++;
        }

        // Group free columns by qudit in descending q_ord order
        std::vector<std::array<int, 2>> free_cols_of_q(static_cast<size_t>(n), {-1, -1});
        std::vector<int> free_cnt_of_q(static_cast<size_t>(n), 0);
        for (int c = 0; c < ncols; c++) {
            if (!is_piv[static_cast<size_t>(c)]) {
                int q = col_ord[static_cast<size_t>(c)] >> 1;
                free_cols_of_q[static_cast<size_t>(q)][static_cast<size_t>(free_cnt_of_q[static_cast<size_t>(q)]++)] = c;
            }
        }
        std::vector<int> free_q;
        free_q.reserve(static_cast<size_t>(n));
        for (int q : q_ord) if (free_cnt_of_q[static_cast<size_t>(q)] > 0) free_q.push_back(q);

        auto col_to_xz = [this](int col) -> int { return (col & 1) ? (n + (col >> 1)) : (col >> 1); };

        // OSD-0
        std::fill(e_osd0.begin(), e_osd0.end(), 0);
        for (int i = 0; i < r; i++) e_osd0[static_cast<size_t>(piv_xz[static_cast<size_t>(i)])] = osd_rhs[static_cast<size_t>(i)];

        e_osdcs2 = e_osd0;
        auto best_cost = eval_map_cost(e_osd0);
        if (have_bp_sol) {
            auto bp_cost = eval_map_cost(e_bp);
            if (bp_cost < best_cost) {
                best_cost = bp_cost;
                e_osdcs2 = e_bp;
            }
            if (bp_cost < eval_map_cost(e_osd0)) {
                e_osd0 = e_bp;
            }
        }

        // Precompute full-qudit nonzero assignments for top L1_q free qudits
        int n_fq = static_cast<int>(free_q.size());
        int L1 = std::min(n_fq, osd_l1_q);
        int L2 = std::min(n_fq, osd_l2_q);
        std::vector<std::vector<QuditAsg>> q_asgs(static_cast<size_t>(L1));
        for (int qi = 0; qi < L1; qi++) {
            int q = free_q[static_cast<size_t>(qi)];
            int cnt = free_cnt_of_q[static_cast<size_t>(q)];
            if (cnt == 1) {
                int fc0 = free_cols_of_q[static_cast<size_t>(q)][0];
                for (int v0 = 1; v0 < F.p; v0++) q_asgs[static_cast<size_t>(qi)].push_back({1, {fc0, -1}, {static_cast<uint8_t>(v0), 0}});
            } else {
                int fc0 = free_cols_of_q[static_cast<size_t>(q)][0];
                int fc1 = free_cols_of_q[static_cast<size_t>(q)][1];
                for (int v0 = 0; v0 < F.p; v0++) {
                    for (int v1 = 0; v1 < F.p; v1++) {
                        if (v0 || v1) q_asgs[static_cast<size_t>(qi)].push_back({2, {fc0, fc1}, {static_cast<uint8_t>(v0), static_cast<uint8_t>(v1)}});
                    }
                }
            }
        }

        // Order-1 qudit sweep (all p^2 - 1 Pauli states per free qudit)
        for (int qi = 0; qi < L1; qi++) {
            for (const auto &asg : q_asgs[static_cast<size_t>(qi)]) {
                std::fill(e_tmp.begin(), e_tmp.end(), 0);
                for (int k = 0; k < asg.n_cols; k++) {
                    e_tmp[static_cast<size_t>(col_to_xz(col_ord[static_cast<size_t>(asg.fc[static_cast<size_t>(k)])]))] = asg.fv[static_cast<size_t>(k)];
                }
                for (int i = 0; i < r; i++) {
                    uint8_t val = osd_rhs[static_cast<size_t>(i)];
                    const auto &mrow = osd_mat[static_cast<size_t>(i)];
                    for (int k = 0; k < asg.n_cols; k++) {
                        uint8_t b = mrow[static_cast<size_t>(asg.fc[static_cast<size_t>(k)])];
                        if (b && asg.fv[static_cast<size_t>(k)]) val = F.sub(val, F.mul(asg.fv[static_cast<size_t>(k)], b));
                    }
                    e_tmp[static_cast<size_t>(piv_xz[static_cast<size_t>(i)])] = val;
                }
                auto cc = eval_map_cost(e_tmp);
                if (cc < best_cost) { best_cost = cc; e_osdcs2 = e_tmp; }
            }
        }

        // Order-2 qudit sweep (all pairs of top L2 free qudits, capturing 2-qudit Y-type errors of 4 scalar coords)
        for (int q1 = 0; q1 < L2; q1++) {
            for (int q2 = q1 + 1; q2 < L2; q2++) {
                for (const auto &a1 : q_asgs[static_cast<size_t>(q1)]) {
                    for (const auto &a2 : q_asgs[static_cast<size_t>(q2)]) {
                        std::fill(e_tmp.begin(), e_tmp.end(), 0);
                        for (int k = 0; k < a1.n_cols; k++) {
                            e_tmp[static_cast<size_t>(col_to_xz(col_ord[static_cast<size_t>(a1.fc[static_cast<size_t>(k)])]))] = a1.fv[static_cast<size_t>(k)];
                        }
                        for (int k = 0; k < a2.n_cols; k++) {
                            e_tmp[static_cast<size_t>(col_to_xz(col_ord[static_cast<size_t>(a2.fc[static_cast<size_t>(k)])]))] = a2.fv[static_cast<size_t>(k)];
                        }
                        for (int i = 0; i < r; i++) {
                            uint8_t val = osd_rhs[static_cast<size_t>(i)];
                            const auto &mrow = osd_mat[static_cast<size_t>(i)];
                            for (int k = 0; k < a1.n_cols; k++) {
                                uint8_t b = mrow[static_cast<size_t>(a1.fc[static_cast<size_t>(k)])];
                                if (b && a1.fv[static_cast<size_t>(k)]) val = F.sub(val, F.mul(a1.fv[static_cast<size_t>(k)], b));
                            }
                            for (int k = 0; k < a2.n_cols; k++) {
                                uint8_t b = mrow[static_cast<size_t>(a2.fc[static_cast<size_t>(k)])];
                                if (b && a2.fv[static_cast<size_t>(k)]) val = F.sub(val, F.mul(a2.fv[static_cast<size_t>(k)], b));
                            }
                            e_tmp[static_cast<size_t>(piv_xz[static_cast<size_t>(i)])] = val;
                        }
                        auto cc = eval_map_cost(e_tmp);
                        if (cc < best_cost) { best_cost = cc; e_osdcs2 = e_tmp; }
                    }
                }
            }
        }
    }
};

int run_unit_mode(int p, const std::string &mat_path, int wt1_all, int wt2_samples, int wt3_samples, const std::string &wit_path, uint64_t seed) {
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    if (!load_matrix(mat_path, p, n, m, H)) return 2;
    BpOsdDecoder dec(p, n, m, H);
    SplitMix64 rng(seed);
    std::vector<uint8_t> err(static_cast<size_t>(2 * n), 0), syn(static_cast<size_t>(m), 0);

    int wt1_tot = 0, wt1_err = 0;
    int wt2_tot = 0, wt2_err = 0;
    int wt3_tot = 0, wt3_err = 0;
    int syn_bad = 0;
    int iters = 0;

    auto test_one = [&](const std::vector<uint8_t> &e_in) -> bool {
        dec.compute_syndrome(e_in, syn);
        bool conv = dec.run_bp(syn, 0.05, 50, iters);
        if (conv && iters < 8) {
            if (!dec.syndrome_matches(dec.e_bp, syn)) syn_bad++;
            return dec.is_logical_error(e_in, dec.e_bp);
        }
        dec.run_osd(syn, 30, 8, conv);
        if (!dec.syndrome_matches(dec.e_osdcs2, syn)) syn_bad++;
        return dec.is_logical_error(e_in, dec.e_osdcs2);
    };

    if (wt1_all > 0) {
        for (int q = 0; q < n; q++) {
            for (int a = 1; a < dec.F.p2; a++) {
                std::fill(err.begin(), err.end(), 0);
                err[static_cast<size_t>(q)] = static_cast<uint8_t>(a / p);
                err[static_cast<size_t>(n + q)] = static_cast<uint8_t>(a % p);
                wt1_tot++;
                if (test_one(err)) wt1_err++;
            }
        }
    }
    for (int t = 0; t < wt2_samples; t++) {
        std::fill(err.begin(), err.end(), 0);
        int q1 = rng.randint(n);
        int q2 = rng.randint(n - 1);
        if (q2 >= q1) q2++;
        int a1 = 1 + rng.randint(dec.F.p2 - 1);
        int a2 = 1 + rng.randint(dec.F.p2 - 1);
        err[static_cast<size_t>(q1)] = static_cast<uint8_t>(a1 / p);
        err[static_cast<size_t>(n + q1)] = static_cast<uint8_t>(a1 % p);
        err[static_cast<size_t>(q2)] = static_cast<uint8_t>(a2 / p);
        err[static_cast<size_t>(n + q2)] = static_cast<uint8_t>(a2 % p);
        wt2_tot++;
        if (test_one(err)) wt2_err++;
    }
    for (int t = 0; t < wt3_samples; t++) {
        std::fill(err.begin(), err.end(), 0);
        std::array<int, 3> qs{-1, -1, -1};
        for (int k = 0; k < 3; k++) {
            int q = rng.randint(n);
            while ((k > 0 && q == qs[0]) || (k > 1 && q == qs[1])) q = rng.randint(n);
            qs[static_cast<size_t>(k)] = q;
            int a = 1 + rng.randint(dec.F.p2 - 1);
            err[static_cast<size_t>(q)] = static_cast<uint8_t>(a / p);
            err[static_cast<size_t>(n + q)] = static_cast<uint8_t>(a % p);
        }
        wt3_tot++;
        if (test_one(err)) wt3_err++;
    }

    int wit_checked = 0, wit_detected = 0;
    if (wit_path != "none") {
        std::ifstream win(wit_path);
        if (!win) return 2;
        std::vector<uint8_t> wv(static_cast<size_t>(2 * n), 0);
        for (int j = 0; j < 2 * n; j++) { int v = 0; win >> v; wv[static_cast<size_t>(j)] = static_cast<uint8_t>((v % p + p) % p); }
        wit_checked = 1;
        if (test_one(wv)) wit_detected = 1;
    }

    std::cout << "{\"p\":" << p << ",\"n\":" << n << ",\"m\":" << m
              << ",\"wt1_tot\":" << wt1_tot << ",\"wt1_err\":" << wt1_err
              << ",\"wt2_tot\":" << wt2_tot << ",\"wt2_err\":" << wt2_err
              << ",\"wt3_tot\":" << wt3_tot << ",\"wt3_err\":" << wt3_err
              << ",\"wit_checked\":" << wit_checked << ",\"wit_detected\":" << wit_detected
              << ",\"syn_mismatch\":" << syn_bad << "}\n";
    return 0;
}

int run_mc_mode(int p, const std::string &mat_path, double p_dep, int shots, int max_iter, int osd_l1_q, int osd_l2_q, uint64_t seed) {
    auto t0 = std::chrono::steady_clock::now();
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    if (!load_matrix(mat_path, p, n, m, H)) return 2;
    BpOsdDecoder dec(p, n, m, H);
    SplitMix64 rng(seed);

    uint64_t thr = static_cast<uint64_t>(std::llround(p_dep * 9007199254740992.0));
    std::vector<uint8_t> err(static_cast<size_t>(2 * n), 0), syn(static_cast<size_t>(m), 0);

    int bp_conv = 0, bp_err = 0, osd0_err = 0, osdcs2_err = 0, syn_bad = 0;
    uint64_t sum_iters = 0;

    for (int s = 0; s < shots; s++) {
        std::fill(err.begin(), err.end(), 0);
        for (int q = 0; q < n; q++) {
            uint64_t u53 = rng.next() >> 11;
            if (u53 < thr) {
                int a = 1 + rng.randint(dec.F.p2 - 1);
                err[static_cast<size_t>(q)] = static_cast<uint8_t>(a / p);
                err[static_cast<size_t>(n + q)] = static_cast<uint8_t>(a % p);
            }
        }
        dec.compute_syndrome(err, syn);
        int iters = 0;
        bool conv = dec.run_bp(syn, p_dep, max_iter, iters);
        sum_iters += static_cast<uint64_t>(iters);
        if (conv) {
            bp_conv++;
            bool fail_bp = dec.is_logical_error(err, dec.e_bp);
            if (fail_bp) bp_err++;
            if (iters < 8) {
                if (fail_bp) { osd0_err++; osdcs2_err++; }
                continue;
            }
        } else {
            bp_err++;
        }
        // Run qudit-level OSD-0 / OSD-CS-2 on non-convergence OR high-iteration trapping-set escapes (iters >= 8)
        dec.run_osd(syn, osd_l1_q, osd_l2_q, conv);
        if (!dec.syndrome_matches(dec.e_osd0, syn) || !dec.syndrome_matches(dec.e_osdcs2, syn)) syn_bad++;
        if (dec.is_logical_error(err, dec.e_osd0)) osd0_err++;
        if (dec.is_logical_error(err, dec.e_osdcs2)) osdcs2_err++;
    }

    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "{\"p\":" << p << ",\"n\":" << n << ",\"m\":" << m << ",\"p_dep\":" << p_dep
              << ",\"shots\":" << shots << ",\"max_iter\":" << max_iter
              << ",\"osd_l1_q\":" << osd_l1_q << ",\"osd_l2_q\":" << osd_l2_q
              << ",\"bp_conv\":" << bp_conv << ",\"bp_err\":" << bp_err
              << ",\"osd0_err\":" << osd0_err << ",\"osdcs2_err\":" << osdcs2_err
              << ",\"syn_mismatch\":" << syn_bad
              << ",\"avg_bp_iters\":" << (static_cast<double>(sum_iters) / static_cast<double>(std::max(1, shots)))
              << ",\"wall_s\":" << wall << "}\n";
    return 0;
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 4 || std::string(argv[1]) != "--mode") return 2;
    std::string mode = argv[2];
    if (mode == "unit" && argc >= 10) {
        return run_unit_mode(
            std::atoi(argv[3]), argv[4], std::atoi(argv[5]), std::atoi(argv[6]),
            std::atoi(argv[7]), argv[8], std::strtoull(argv[9], nullptr, 10)
        );
    }
    if (mode == "mc" && argc >= 11) {
        return run_mc_mode(
            std::atoi(argv[3]), argv[4], std::atof(argv[5]), std::atoi(argv[6]),
            std::atoi(argv[7]), std::atoi(argv[8]), std::atoi(argv[9]), std::strtoull(argv[10], nullptr, 10)
        );
    }
    return 2;
}
