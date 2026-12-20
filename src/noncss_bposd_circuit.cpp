// Clean-room ISO C++20 Non-CSS GF(p) (p in {2, 3}) Hook-Aware Circuit Schedule Verifier + Phenomenological / SI1000 DEM BP+OSD Decoder (Copyright (c) 2026 Keven Crick, Apache-2.0).
// Standard C++20 stdlib only; zero external libraries; compile with -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -Werror.
//
// Modes:
//   --mode smoke <p> <mat_file> <wit_file> <code_type> <m_blk> <rounds> <p_phenom> <p_si1000> <smoke_shots> <isd_trials> <seed>
//   --mode mc    <p> <mat_file> <wit_file> <code_type> <m_blk> <model> <rounds> <p_phys> <shots> <max_iter> <seed>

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
#include <unordered_map>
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

bool load_vec(const std::string &path, int p, int len, std::vector<uint8_t> &v) {
    std::ifstream in(path);
    if (!in) return false;
    v.assign(static_cast<size_t>(len), 0);
    for (int j = 0; j < len; j++) { int x = 0; in >> x; v[static_cast<size_t>(j)] = static_cast<uint8_t>((x % p + p) % p); }
    return true;
}

// ---------------- Schedule Representation & Exact Verification ----------------
struct Gate {
    int ck = 0;
    int q = 0;
    uint8_t hx = 0;
    uint8_t hz = 0;
    int step = 0;
};

struct Schedule {
    int depth = 0;
    std::vector<std::vector<Gate>> ck_gates; // sorted by step ascending per check
    std::vector<std::vector<int>> time_of;   // time_of[ck][q] = step or -1
    int clash_errors = 0;
    int comm_order_errors = 0;
    int max_hook_wt = 0;
    int max_hook_wit_ov = 0;
};

void verify_schedule_full(
    const std::vector<std::vector<uint8_t>> &H, const std::vector<uint8_t> &wit,
    int n, int m, const FieldP &F, Schedule &sc
) {
    sc.clash_errors = 0;
    sc.comm_order_errors = 0;
    sc.max_hook_wt = 0;
    sc.max_hook_wit_ov = 0;

    // 1. Check ancilla clashes & data-qudit clashes
    std::vector<std::vector<int>> q_at_t(static_cast<size_t>(sc.depth), std::vector<int>(static_cast<size_t>(n), 0));
    for (int i = 0; i < m; i++) {
        std::vector<int> seen_t(static_cast<size_t>(sc.depth), 0);
        for (const auto &g : sc.ck_gates[static_cast<size_t>(i)]) {
            if (g.step < 0 || g.step >= sc.depth) { sc.clash_errors++; continue; }
            if (++seen_t[static_cast<size_t>(g.step)] > 1) sc.clash_errors++;
            if (++q_at_t[static_cast<size_t>(g.step)][static_cast<size_t>(g.q)] > 1) sc.clash_errors++;
        }
    }

    // 2. Check exact causal commutation order across ALL overlapping check pairs (i, j)
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            int acc = 0;
            for (const auto &gi : sc.ck_gates[static_cast<size_t>(i)]) {
                int tj = sc.time_of[static_cast<size_t>(j)][static_cast<size_t>(gi.q)];
                if (tj < 0) continue;
                if (gi.step < tj) {
                    int ip = static_cast<int>(gi.hx) * static_cast<int>(H[static_cast<size_t>(j)][static_cast<size_t>(n + gi.q)]) -
                             static_cast<int>(gi.hz) * static_cast<int>(H[static_cast<size_t>(j)][static_cast<size_t>(gi.q)]);
                    acc += ip;
                }
            }
            if ((acc % F.p + F.p) % F.p != 0) sc.comm_order_errors++;
        }
    }

    // 3. Measure hook weights (min(k, w-k)) & max hook overlap with supplied logical witness
    std::vector<uint8_t> wit_supp(static_cast<size_t>(n), 0);
    for (int q = 0; q < n; q++) if (wit[static_cast<size_t>(q)] || wit[static_cast<size_t>(n + q)]) wit_supp[static_cast<size_t>(q)] = 1;
    for (int i = 0; i < m; i++) {
        int deg = static_cast<int>(sc.ck_gates[static_cast<size_t>(i)].size());
        for (int k = 1; k < deg; k++) {
            int eff_wt = std::min(k, deg - k);
            if (eff_wt > sc.max_hook_wt) sc.max_hook_wt = eff_wt;
            int ov_pre = 0, ov_post = 0;
            for (int s = 0; s < k; s++) if (wit_supp[static_cast<size_t>(sc.ck_gates[static_cast<size_t>(i)][static_cast<size_t>(s)].q)]) ov_pre++;
            for (int s = k; s < deg; s++) if (wit_supp[static_cast<size_t>(sc.ck_gates[static_cast<size_t>(i)][static_cast<size_t>(s)].q)]) ov_post++;
            int ov = std::min(ov_pre, ov_post);
            if (ov > sc.max_hook_wit_ov) sc.max_hook_wit_ov = ov;
        }
    }
}

Schedule build_surface_schedule(const std::vector<std::vector<uint8_t>> &H, const std::vector<uint8_t> &wit, int n, int m, const FieldP &F) {
    int d = static_cast<int>(std::llround(std::sqrt(static_cast<double>(n))));
    Schedule sc;
    sc.depth = 4;
    sc.ck_gates.assign(static_cast<size_t>(m), {});
    sc.time_of.assign(static_cast<size_t>(m), std::vector<int>(static_cast<size_t>(n), -1));

    // Hook-aligned rotated-surface depth-4 N/Z schedule (Logical X is horizontal -> X hooks MUST be vertical; Logical Z is vertical -> Z hooks MUST be horizontal):
    // Bulk plaquette at (r,c) sorted [NW, NE, SW, SE]:
    //   X (N-order): NW=0, NE=2, SW=1, SE=3 -> steps 2,3 = {NE, SE} (vertical hook, perpendicular to horizontal L_X)
    //   Z (Z-order): NW=0, NE=1, SW=2, SE=3 -> steps 2,3 = {SW, SE} (horizontal hook, perpendicular to vertical L_Z)
    for (int i = 0; i < m; i++) {
        std::vector<int> qs;
        bool is_x = false;
        for (int q = 0; q < n; q++) {
            if (H[static_cast<size_t>(i)][static_cast<size_t>(q)] || H[static_cast<size_t>(i)][static_cast<size_t>(n + q)]) {
                qs.push_back(q);
                if (H[static_cast<size_t>(i)][static_cast<size_t>(q)]) is_x = true;
            }
        }
        if (qs.size() == 4) {
            std::array<int, 4> steps = is_x ? std::array<int, 4>{0, 2, 1, 3} : std::array<int, 4>{0, 1, 2, 3};
            for (int k = 0; k < 4; k++) {
                int q = qs[static_cast<size_t>(k)];
                sc.ck_gates[static_cast<size_t>(i)].push_back({i, q, H[static_cast<size_t>(i)][static_cast<size_t>(q)], H[static_cast<size_t>(i)][static_cast<size_t>(n + q)], steps[static_cast<size_t>(k)]});
                sc.time_of[static_cast<size_t>(i)][static_cast<size_t>(q)] = steps[static_cast<size_t>(k)];
            }
        } else {
            // Weight-2 boundary checks matching bulk missing plaquette steps:
            int q0 = qs[0], q1 = qs[1];
            int r0 = q0 / d, c0 = q0 % d;
            int r1 = q1 / d, c1 = q1 % d;
            int s0 = 0, s1 = 1;
            if (!is_x) {
                // Top/bottom Z checks (Z-order): top r=0 is SW=2,SE=3; bottom r=d-1 is NW=0,NE=1
                if (r0 == 0) { s0 = 2; s1 = 3; }
                else { s0 = 0; s1 = 1; }
            } else {
                // Left/right X checks (N-order): left c=0 is NE=2,SE=3; right c=d-1 is NW=0,SW=1
                if (c0 == 0) { s0 = 2; s1 = 3; }
                else { s0 = 0; s1 = 1; }
            }
            (void)r1; (void)c1;
            sc.ck_gates[static_cast<size_t>(i)].push_back({i, q0, H[static_cast<size_t>(i)][static_cast<size_t>(q0)], H[static_cast<size_t>(i)][static_cast<size_t>(n + q0)], s0});
            sc.ck_gates[static_cast<size_t>(i)].push_back({i, q1, H[static_cast<size_t>(i)][static_cast<size_t>(q1)], H[static_cast<size_t>(i)][static_cast<size_t>(n + q1)], s1});
            sc.time_of[static_cast<size_t>(i)][static_cast<size_t>(q0)] = s0;
            sc.time_of[static_cast<size_t>(i)][static_cast<size_t>(q1)] = s1;
        }
        std::sort(sc.ck_gates[static_cast<size_t>(i)].begin(), sc.ck_gates[static_cast<size_t>(i)].end(),
                  [](const Gate &a, const Gate &b) { return a.step < b.step; });
    }
    verify_schedule_full(H, wit, n, m, F, sc);
    return sc;
}

// Construct exact translation-invariant clash-free, commutation-order-preserving schedule for 4-block w=8 codes
Schedule build_4block_schedule(
    const std::vector<std::vector<uint8_t>> &H, const std::vector<uint8_t> &wit,
    int n, int m, int m_blk, const FieldP &F, uint64_t seed
) {
    // Identify the 3 base check rows (0, m_blk, 2*m_blk) and map every check i = orb*m_blk + g to its 8 shifted terms!
    struct TermRef { int orb; int term; int blk; int offset; uint8_t hx; uint8_t hz; };
    std::array<std::vector<TermRef>, 3> base_terms;
    for (int orb = 0; orb < 3; orb++) {
        int r0 = orb * m_blk;
        int tid = 0;
        for (int q = 0; q < n; q++) {
            if (H[static_cast<size_t>(r0)][static_cast<size_t>(q)] || H[static_cast<size_t>(r0)][static_cast<size_t>(n + q)]) {
                base_terms[static_cast<size_t>(orb)].push_back({orb, tid, q / m_blk, q % m_blk, H[static_cast<size_t>(r0)][static_cast<size_t>(q)], H[static_cast<size_t>(r0)][static_cast<size_t>(n + q)]});
                tid++;
            }
        }
    }
    // Map every row i = orb*m_blk + g by matching its 8 (blk, hx, hz) sites in exact translation order!
    // For cyclic (1 x m_blk) AND 2D-torus (a x b): row i = orb*m_blk + g has its term t shifted by the group action of g!
    // Even simpler: compute exact per-row term index by finding which shift g maps base_terms[orb] onto row i!
    // For any 4-block group G (cyclic or 2D torus), each block has 2 terms (or 1..3 terms); find exact bijection!
    // Wait: we can derive the exact group translation (u, v) for R256 (4 x 16) vs cyclic (1 x m_blk) directly from row 0..m_blk-1!
    // Even cleaner: precompute the 3 base rows' overlaps with ALL rows j in 0..m-1 directly by finding the unique term index t_j of each site q in row j!
    // How to know which term t in 0..7 of orbit orb_j a site q belongs to in row j?
    // Notice for EVERY row j = orb*m_blk + g: the ordered list of support qubits in block b is a translation of base_terms[orb] in block b.
    // Specifically, if row j = orb*m_blk + g on C_a x C_b (where a=4,b=16 for m_blk=64; a=1,b=m_blk otherwise):
    int ga = (m_blk == 64) ? 4 : 1;
    int gb = m_blk / ga;
    auto add_g = [ga, gb](int idx0, int idx1) -> int {
        int u = ((idx0 / gb) + (idx1 / gb)) % ga;
        int v = ((idx0 % gb) + (idx1 % gb)) % gb;
        return u * gb + v;
    };

    // Verify exact translation reconstruction for all rows (fail-closed if any mismatch)
    std::vector<std::array<int, 8>> row_q(static_cast<size_t>(m));
    bool trans_ok = true;
    for (int orb = 0; orb < 3; orb++) {
        for (int g = 0; g < m_blk; g++) {
            int r = orb * m_blk + g;
            for (int t = 0; t < 8; t++) {
                const auto &tr = base_terms[static_cast<size_t>(orb)][static_cast<size_t>(t)];
                int q = tr.blk * m_blk + add_g(tr.offset, g);
                if (!H[static_cast<size_t>(r)][static_cast<size_t>(q)] && !H[static_cast<size_t>(r)][static_cast<size_t>(n + q)]) trans_ok = false;
                row_q[static_cast<size_t>(r)][static_cast<size_t>(t)] = q;
            }
        }
    }

    // Precompute all overlapping pairs (base_orb, base_t, other_orb, other_t, ip_mod_p) for base rows 0, m_blk, 2*m_blk!
    struct Overlap { int o1; int t1; int o2; int t2; int ip; };
    struct PairOv { std::vector<Overlap> ovs; };
    std::vector<PairOv> pairs;
    for (int o1 = 0; o1 < 3; o1++) {
        int r1 = o1 * m_blk;
        for (int r2 = 0; r2 < m; r2++) {
            if (r2 == r1) continue;
            int o2 = r2 / m_blk;
            std::vector<Overlap> ovs;
            for (int t1 = 0; t1 < 8; t1++) {
                int q = row_q[static_cast<size_t>(r1)][static_cast<size_t>(t1)];
                for (int t2 = 0; t2 < 8; t2++) {
                    if (row_q[static_cast<size_t>(r2)][static_cast<size_t>(t2)] == q) {
                        int ip = static_cast<int>(H[static_cast<size_t>(r1)][static_cast<size_t>(q)]) * static_cast<int>(H[static_cast<size_t>(r2)][static_cast<size_t>(n + q)]) -
                                 static_cast<int>(H[static_cast<size_t>(r1)][static_cast<size_t>(n + q)]) * static_cast<int>(H[static_cast<size_t>(r2)][static_cast<size_t>(q)]);
                        ip = (ip % F.p + F.p) % F.p;
                        if (ip != 0) ovs.push_back({o1, t1, o2, t2, ip});
                    }
                }
            }
            if (!ovs.empty()) pairs.push_back({std::move(ovs)});
        }
    }

    // Group the 24 (orb, term) pairs by data block blk in 0..3
    std::array<std::vector<std::pair<int, int>>, 4> blk_terms;
    for (int o = 0; o < 3; o++) {
        for (int t = 0; t < 8; t++) blk_terms[static_cast<size_t>(base_terms[static_cast<size_t>(o)][static_cast<size_t>(t)].blk)].push_back({o, t});
    }

    SplitMix64 rng(seed);
    std::array<std::array<int, 8>, 3> best_t{};
    int found_T = -1;

    auto eval_pen = [&](const std::array<std::array<int, 8>, 3> &ts, int T) -> int {
        int pen = 0;
        // Ancilla clashes (same orbit, same step)
        for (int o = 0; o < 3; o++) {
            std::array<int, 32> cnt{};
            for (int t = 0; t < 8; t++) if (++cnt[static_cast<size_t>(ts[static_cast<size_t>(o)][static_cast<size_t>(t)])] > 1) pen += 100;
        }
        // Data-qudit clashes (same block, same step)
        for (int b = 0; b < 4; b++) {
            std::array<int, 32> cnt{};
            for (auto [o, t] : blk_terms[static_cast<size_t>(b)]) {
                if (++cnt[static_cast<size_t>(ts[static_cast<size_t>(o)][static_cast<size_t>(t)])] > 1) pen += 100;
            }
        }
        // Causal commutation order across all base-vs-all overlapping pairs
        for (const auto &po : pairs) {
            int acc = 0;
            for (const auto &ov : po.ovs) {
                int s1 = ts[static_cast<size_t>(ov.o1)][static_cast<size_t>(ov.t1)];
                int s2 = ts[static_cast<size_t>(ov.o2)][static_cast<size_t>(ov.t2)];
                if (s1 < s2) acc += ov.ip;
            }
            if (acc % F.p != 0) pen += 10;
        }
        (void)T;
        return pen;
    };

    for (int T : {8, 9, 10, 12, 16, 24}) {
        bool ok = false;
        for (int restart = 0; restart < 40 && !ok; restart++) {
            std::array<std::array<int, 8>, 3> cur{};
            if (T == 24 && restart == 0) {
                for (int o = 0; o < 3; o++) for (int t = 0; t < 8; t++) cur[static_cast<size_t>(o)][static_cast<size_t>(t)] = o * 8 + t;
            } else {
                for (int o = 0; o < 3; o++) {
                    std::vector<int> slots(static_cast<size_t>(T));
                    std::iota(slots.begin(), slots.end(), 0);
                    for (int i = T - 1; i > 0; i--) std::swap(slots[static_cast<size_t>(i)], slots[static_cast<size_t>(rng.randint(i + 1))]);
                    for (int t = 0; t < 8; t++) cur[static_cast<size_t>(o)][static_cast<size_t>(t)] = slots[static_cast<size_t>(t)];
                }
            }
            int cp = eval_pen(cur, T);
            for (int step = 0; step < 30000 && cp > 0; step++) {
                int o = rng.randint(3);
                int t = rng.randint(8);
                int old_v = cur[static_cast<size_t>(o)][static_cast<size_t>(t)];
                int new_v = rng.randint(T);
                if (new_v == old_v) continue;
                cur[static_cast<size_t>(o)][static_cast<size_t>(t)] = new_v;
                int np = eval_pen(cur, T);
                int delta = np - cp;
                // Pure integer annealing acceptance (100% bit-exact identical schedule across x86_64 and aarch64!)
                int heat = std::max(1, 300 - (step / 100));
                if (delta <= 0 || (delta <= 20 && rng.randint(1000) < (heat / (1 + delta)))) {
                    cp = np;
                } else {
                    cur[static_cast<size_t>(o)][static_cast<size_t>(t)] = old_v;
                }
            }
            if (cp == 0) { best_t = cur; found_T = T; ok = true; }
        }
        if (ok) break;
    }

    Schedule sc;
    sc.depth = (found_T > 0) ? found_T : 24;
    sc.ck_gates.assign(static_cast<size_t>(m), {});
    sc.time_of.assign(static_cast<size_t>(m), std::vector<int>(static_cast<size_t>(n), -1));
    for (int orb = 0; orb < 3; orb++) {
        for (int g = 0; g < m_blk; g++) {
            int r = orb * m_blk + g;
            for (int t = 0; t < 8; t++) {
                int q = row_q[static_cast<size_t>(r)][static_cast<size_t>(t)];
                int st = best_t[static_cast<size_t>(orb)][static_cast<size_t>(t)];
                sc.ck_gates[static_cast<size_t>(r)].push_back({r, q, H[static_cast<size_t>(r)][static_cast<size_t>(q)], H[static_cast<size_t>(r)][static_cast<size_t>(n + q)], st});
                sc.time_of[static_cast<size_t>(r)][static_cast<size_t>(q)] = st;
            }
            std::sort(sc.ck_gates[static_cast<size_t>(r)].begin(), sc.ck_gates[static_cast<size_t>(r)].end(),
                      [](const Gate &a, const Gate &b) { return a.step < b.step; });
        }
    }
    verify_schedule_full(H, wit, n, m, F, sc);
    if (!trans_ok) sc.clash_errors += 9999;
    return sc;
}

// ---------------- Exact Single-Round Circuit Fault Propagation & Multi-Round DEM Construction ----------------
struct SingleRoundFault {
    double prob = 0.0; // probability per nontrivial state (so for p=3 inverse pair, total pair prob = 2*prob)
    std::vector<std::pair<int, uint8_t>> cur_syn; // (check_idx, flip mod p) in current round
    std::vector<std::pair<int, uint8_t>> nxt_syn; // (check_idx, flip mod p) in next round = (<H, end_e> - cur_syn) mod p
    std::vector<std::pair<int, uint8_t>> end_xz;  // sparse (col in 0..2n-1, val mod p) cumulative data Pauli
};

// Propagate a data Pauli (dx, dz) injected on site q right after step t_after in a single round
void add_data_fault_effect(
    int q, uint8_t dx, uint8_t dz, int t_after,
    const std::vector<std::vector<std::pair<int, int>>> &q_checks_after, // (ck, step)
    const std::vector<std::vector<uint8_t>> &H, int n, const FieldP &F,
    std::vector<uint8_t> &cur_s, std::vector<uint8_t> &end_e
) {
    if (!dx && !dz) return;
    end_e[static_cast<size_t>(q)] = F.add(end_e[static_cast<size_t>(q)], dx);
    end_e[static_cast<size_t>(n + q)] = F.add(end_e[static_cast<size_t>(n + q)], dz);
    for (auto [ck, st] : q_checks_after[static_cast<size_t>(q)]) {
        if (st > t_after) {
            uint8_t hx = H[static_cast<size_t>(ck)][static_cast<size_t>(q)];
            uint8_t hz = H[static_cast<size_t>(ck)][static_cast<size_t>(n + q)];
            uint8_t kick = F.sub(F.mul(hx, dz), F.mul(hz, dx));
            if (kick) cur_s[static_cast<size_t>(ck)] = F.add(cur_s[static_cast<size_t>(ck)], kick);
        }
    }
}

struct MergedDemVar {
    double prob = 0.0; // probability of being nonzero (for p=3: prob/2 for val 1, prob/2 for val 2)
    int64_t prior_llr_q = 0; // quantized log((1-prob)/(prob/(p-1))) * 1e6
    std::vector<std::pair<int, uint8_t>> dets; // sorted (det_idx, coeff mod p)
    std::vector<std::pair<int, uint8_t>> end_xz; // cumulative data effect
};

struct CircuitDem {
    FieldP F;
    int n = 0, m = 0, rounds = 0, n_dets = 0, n_vars = 0;
    RrefP s_rr;
    std::vector<SingleRoundFault> sr_faults;
    std::vector<MergedDemVar> vars;
    std::vector<std::vector<std::pair<int, uint8_t>>> det_vars; // det_vars[d] = list of (var_idx, coeff)

    CircuitDem(int p, int n_in, int m_in, int R, const std::vector<std::vector<uint8_t>> &H)
        : F(p), n(n_in), m(m_in), rounds(R), n_dets((R + 1) * m_in) {
        s_rr = rref_gfp(H, 2 * n, F);
    }

    // Build single-round elementary fault table for either "phenom" or "si1000"
    void build_faults(const std::vector<std::vector<uint8_t>> &H, const Schedule &sc, const std::string &model, double p_phys) {
        sr_faults.clear();
        std::vector<std::vector<std::pair<int, int>>> q_checks(static_cast<size_t>(n));
        for (int i = 0; i < m; i++) {
            for (const auto &g : sc.ck_gates[static_cast<size_t>(i)]) q_checks[static_cast<size_t>(g.q)].push_back({i, g.step});
        }

        auto push_sr = [&](double pr, const std::vector<uint8_t> &cur_s, const std::vector<uint8_t> &end_e) {
            if (pr <= 0.0) return;
            SingleRoundFault f;
            f.prob = pr;
            for (int j = 0; j < m; j++) {
                uint8_t full_s = 0;
                for (const auto &g : sc.ck_gates[static_cast<size_t>(j)]) {
                    uint8_t ex = end_e[static_cast<size_t>(g.q)];
                    uint8_t ez = end_e[static_cast<size_t>(n + g.q)];
                    if (ex || ez) full_s = F.add(full_s, F.sub(F.mul(g.hx, ez), F.mul(g.hz, ex)));
                }
                uint8_t cs = cur_s[static_cast<size_t>(j)];
                uint8_t ns = F.sub(full_s, cs);
                if (cs) f.cur_syn.push_back({j, cs});
                if (ns) f.nxt_syn.push_back({j, ns});
            }
            for (int c = 0; c < 2 * n; c++) if (end_e[static_cast<size_t>(c)]) f.end_xz.push_back({c, end_e[static_cast<size_t>(c)]});
            if (!f.cur_syn.empty() || !f.nxt_syn.empty() || !f.end_xz.empty()) sr_faults.push_back(std::move(f));
        };

        std::vector<uint8_t> cur_s(static_cast<size_t>(m), 0), end_e(static_cast<size_t>(2 * n), 0);

        if (model == "phenom") {
            // Data depolarizing p_phys before round + measurement flip p_phys
            double p_d = p_phys / static_cast<double>(F.p2 - 1);
            for (int q = 0; q < n; q++) {
                for (int a = 1; a < F.p2; a++) {
                    std::fill(cur_s.begin(), cur_s.end(), 0);
                    std::fill(end_e.begin(), end_e.end(), 0);
                    add_data_fault_effect(q, static_cast<uint8_t>(a / F.p), static_cast<uint8_t>(a % F.p), -1, q_checks, H, n, F, cur_s, end_e);
                    push_sr(p_d, cur_s, end_e);
                }
            }
            double p_m = p_phys / static_cast<double>(F.p - 1);
            for (int i = 0; i < m; i++) {
                for (int v = 1; v < F.p; v++) {
                    std::fill(cur_s.begin(), cur_s.end(), 0);
                    std::fill(end_e.begin(), end_e.end(), 0);
                    cur_s[static_cast<size_t>(i)] = static_cast<uint8_t>(v);
                    push_sr(p_m, cur_s, end_e);
                }
            }
        } else {
            // SI1000-style circuit-level noise:
            //   2-qudit C-P gate depolarizing: p_phys (uniform over p^4 - 1 nontrivial 2-qudit Paulis)
            //   Idle data-qudit error per step: p_phys / 10 (uniform over p^2 - 1 Paulis)
            //   Ancilla reset error (Z_a): 2 * p_phys (uniform over p - 1)
            //   Ancilla measurement flip: 5 * p_phys (uniform over p - 1)
            double p_idle = (p_phys * 0.1) / static_cast<double>(F.p2 - 1);
            double p_2q = p_phys / static_cast<double>(F.p2 * F.p2 - 1);
            double p_rm = (p_phys * 7.0) / static_cast<double>(F.p - 1); // reset(2p) + meas(5p) both act identically as Z_a flip!

            // 1. Reset + measurement ancilla Z_a flips
            for (int i = 0; i < m; i++) {
                for (int v = 1; v < F.p; v++) {
                    std::fill(cur_s.begin(), cur_s.end(), 0);
                    std::fill(end_e.begin(), end_e.end(), 0);
                    cur_s[static_cast<size_t>(i)] = static_cast<uint8_t>(v);
                    push_sr(p_rm, cur_s, end_e);
                }
            }
            // 2. Data-qudit idle faults at each time step t = 0..depth-1
            for (int t = 0; t < sc.depth; t++) {
                for (int q = 0; q < n; q++) {
                    for (int a = 1; a < F.p2; a++) {
                        std::fill(cur_s.begin(), cur_s.end(), 0);
                        std::fill(end_e.begin(), end_e.end(), 0);
                        add_data_fault_effect(q, static_cast<uint8_t>(a / F.p), static_cast<uint8_t>(a % F.p), t, q_checks, H, n, F, cur_s, end_e);
                        push_sr(p_idle, cur_s, end_e);
                    }
                }
            }
            // 3. Two-qudit C-P gate faults (exact forward hook propagation!)
            for (int i = 0; i < m; i++) {
                const auto &gs = sc.ck_gates[static_cast<size_t>(i)];
                int deg = static_cast<int>(gs.size());
                for (int k = 0; k < deg; k++) {
                    int q = gs[static_cast<size_t>(k)].q;
                    int st = gs[static_cast<size_t>(k)].step;
                    for (int aa = 0; aa < F.p2; aa++) {
                        uint8_t ax = static_cast<uint8_t>(aa / F.p);
                        uint8_t az = static_cast<uint8_t>(aa % F.p);
                        for (int dd = 0; dd < F.p2; dd++) {
                            if (aa == 0 && dd == 0) continue;
                            uint8_t dx = static_cast<uint8_t>(dd / F.p);
                            uint8_t dz = static_cast<uint8_t>(dd % F.p);
                            std::fill(cur_s.begin(), cur_s.end(), 0);
                            std::fill(end_e.begin(), end_e.end(), 0);
                            if (az) cur_s[static_cast<size_t>(i)] = F.add(cur_s[static_cast<size_t>(i)], az);
                            add_data_fault_effect(q, dx, dz, st, q_checks, H, n, F, cur_s, end_e);
                            // Hook propagation: ax propagates forward onto all later gates k' > k of check i!
                            if (ax) {
                                for (int k2 = k + 1; k2 < deg; k2++) {
                                    const auto &g2 = gs[static_cast<size_t>(k2)];
                                    add_data_fault_effect(g2.q, F.mul(ax, g2.hx), F.mul(ax, g2.hz), g2.step, q_checks, H, n, F, cur_s, end_e);
                                }
                            }
                            push_sr(p_2q, cur_s, end_e);
                        }
                    }
                }
            }
        }

        // Merge into canonical projective DEM variables across rounds r = 0 .. rounds-1
        // Key = (canonical detector pattern, reduced logical coset hash) -> exact lossless merging!
        struct VarKey {
            uint64_t h_det = 0;
            uint64_t h_cos = 0;
            bool operator==(const VarKey &o) const { return h_det == o.h_det && h_cos == o.h_cos; }
        };
        struct VarKeyHash { size_t operator()(const VarKey &k) const { return static_cast<size_t>(k.h_det ^ (k.h_cos * 0x9e3779b97f4a7c15ULL)); } };
        std::unordered_map<VarKey, int, VarKeyHash> vmap;
        vars.clear();

        std::vector<uint8_t> tmp_e(static_cast<size_t>(2 * n), 0);
        for (int r = 0; r < rounds; r++) {
            for (const auto &f : sr_faults) {
                std::vector<std::pair<int, uint8_t>> dets;
                for (auto [ck, v] : f.cur_syn) dets.push_back({r * m + ck, v});
                for (auto [ck, v] : f.nxt_syn) dets.push_back({(r + 1) * m + ck, v});
                if (dets.empty()) continue;
                std::sort(dets.begin(), dets.end());
                uint8_t sc_inv = F.inv[dets[0].second];
                uint64_t hd = 0xcbf29ce484222325ULL;
                for (auto &[d_idx, val] : dets) {
                    val = F.mul(val, sc_inv);
                    hd = (hd ^ (static_cast<uint64_t>(d_idx) * 4 + val)) * 0x100000001b3ULL;
                }
                std::vector<std::pair<int, uint8_t>> exz;
                std::fill(tmp_e.begin(), tmp_e.end(), 0);
                for (auto [c, val] : f.end_xz) {
                    uint8_t sv = F.mul(val, sc_inv);
                    exz.push_back({c, sv});
                    tmp_e[static_cast<size_t>(c)] = sv;
                }
                // Reduce tmp_e modulo S to get exact logical coset signature!
                for (size_t bi = 0; bi < s_rr.pivs.size(); bi++) {
                    uint8_t fv = tmp_e[static_cast<size_t>(s_rr.pivs[bi])];
                    if (!fv) continue;
                    const auto &br = s_rr.basis[bi];
                    for (int j = s_rr.pivs[bi]; j < 2 * n; j++) if (br[static_cast<size_t>(j)]) tmp_e[static_cast<size_t>(j)] = F.sub(tmp_e[static_cast<size_t>(j)], F.mul(fv, br[static_cast<size_t>(j)]));
                }
                uint64_t hc = 0x123456789abcdef0ULL;
                for (int j = 0; j < 2 * n; j++) if (tmp_e[static_cast<size_t>(j)]) hc = (hc ^ (static_cast<uint64_t>(j) * 4 + tmp_e[static_cast<size_t>(j)])) * 0x100000001b3ULL;

                VarKey vk{hd, hc};
                auto it = vmap.find(vk);
                if (it == vmap.end()) {
                    int vid = static_cast<int>(vars.size());
                    vmap.emplace(vk, vid);
                    MergedDemVar mv;
                    mv.prob = f.prob;
                    mv.dets = std::move(dets);
                    mv.end_xz = std::move(exz);
                    vars.push_back(std::move(mv));
                } else {
                    // Independent union of identical fault mechanisms (each sr_fault is one directed state; +f and -f sum!)
                    double p_old = vars[static_cast<size_t>(it->second)].prob;
                    vars[static_cast<size_t>(it->second)].prob = std::min(0.49, p_old + f.prob - p_old * f.prob);
                }
            }
        }
        n_vars = static_cast<int>(vars.size());
        det_vars.assign(static_cast<size_t>(n_dets), {});
        for (int v = 0; v < n_vars; v++) {
            double p_each = std::max(1e-15, vars[static_cast<size_t>(v)].prob / static_cast<double>(F.p - 1));
            double p_zero = std::max(1e-15, 1.0 - vars[static_cast<size_t>(v)].prob);
            vars[static_cast<size_t>(v)].prior_llr_q = std::llround(std::log(p_zero / p_each) * 1e6);
            for (auto [d_idx, coeff] : vars[static_cast<size_t>(v)].dets) {
                det_vars[static_cast<size_t>(d_idx)].push_back({v, coeff});
            }
        }
    }
};

// ---------------- Compiled DEM Damped Serial BP + Bit-Sliced Truncated-Column OSD-0/CS-2 ----------------
struct DemDecoder {
    const CircuitDem &dem;
    FieldP F;
    int n_dets = 0, n_vars = 0, n_edges = 0;
    struct Edge { int det; int var; uint8_t coeff; };
    std::vector<Edge> edges;
    std::vector<std::vector<int>> det_edges;
    std::vector<std::vector<int>> var_edges;
    std::vector<std::array<double, 3>> v_to_d;
    std::vector<std::array<double, 3>> d_to_v;
    std::vector<std::array<double, 3>> belief;
    std::vector<uint8_t> v_bp;
    std::vector<uint8_t> v_osd0;
    std::vector<uint8_t> v_osd2;
    std::vector<uint8_t> syn_chk;

    explicit DemDecoder(const CircuitDem &d_in) : dem(d_in), F(d_in.F), n_dets(d_in.n_dets), n_vars(d_in.n_vars) {
        det_edges.assign(static_cast<size_t>(n_dets), {});
        var_edges.assign(static_cast<size_t>(n_vars), {});
        for (int v = 0; v < n_vars; v++) {
            for (auto [det, coeff] : dem.vars[static_cast<size_t>(v)].dets) {
                int ei = static_cast<int>(edges.size());
                edges.push_back({det, v, coeff});
                det_edges[static_cast<size_t>(det)].push_back(ei);
                var_edges[static_cast<size_t>(v)].push_back(ei);
            }
        }
        n_edges = static_cast<int>(edges.size());
        v_to_d.resize(static_cast<size_t>(n_edges));
        d_to_v.resize(static_cast<size_t>(n_edges));
        belief.resize(static_cast<size_t>(n_vars));
        v_bp.assign(static_cast<size_t>(n_vars), 0);
        v_osd0.assign(static_cast<size_t>(n_vars), 0);
        v_osd2.assign(static_cast<size_t>(n_vars), 0);
        syn_chk.assign(static_cast<size_t>(n_dets), 0);
    }

    bool syn_matches(const std::vector<uint8_t> &v_sol, const std::vector<uint8_t> &target) {
        std::fill(syn_chk.begin(), syn_chk.end(), 0);
        for (int v = 0; v < n_vars; v++) {
            uint8_t val = v_sol[static_cast<size_t>(v)];
            if (!val) continue;
            for (auto [d_idx, coeff] : dem.vars[static_cast<size_t>(v)].dets) {
                syn_chk[static_cast<size_t>(d_idx)] = F.add(syn_chk[static_cast<size_t>(d_idx)], F.mul(val, coeff));
            }
        }
        return syn_chk == target;
    }

    bool is_logical_failure(const std::vector<uint8_t> &phys_end_e, const std::vector<uint8_t> &v_sol) const {
        std::vector<uint8_t> res = phys_end_e;
        for (int v = 0; v < n_vars; v++) {
            uint8_t val = v_sol[static_cast<size_t>(v)];
            if (!val) continue;
            for (auto [c, ev] : dem.vars[static_cast<size_t>(v)].end_xz) {
                res[static_cast<size_t>(c)] = F.sub(res[static_cast<size_t>(c)], F.mul(val, ev));
            }
        }
        return !in_rowspace_gfp(dem.s_rr, res, F);
    }

    int64_t eval_dem_cost(const std::vector<uint8_t> &v_sol) const {
        int64_t cost = 0;
        for (int v = 0; v < n_vars; v++) {
            if (v_sol[static_cast<size_t>(v)]) cost += dem.vars[static_cast<size_t>(v)].prior_llr_q;
        }
        return cost;
    }

    bool run_bp(const std::vector<uint8_t> &det_syn, int max_iter, int &iters_used) {
        bool all_zero = true;
        for (uint8_t sv : det_syn) if (sv) { all_zero = false; break; }
        for (int v = 0; v < n_vars; v++) {
            double pr = dem.vars[static_cast<size_t>(v)].prob;
            belief[static_cast<size_t>(v)][0] = 1.0 - pr;
            for (int a = 1; a < F.p; a++) belief[static_cast<size_t>(v)][static_cast<size_t>(a)] = pr / static_cast<double>(F.p - 1);
        }
        if (all_zero) {
            std::fill(v_bp.begin(), v_bp.end(), 0);
            iters_used = 0;
            return true;
        }
        for (int ei = 0; ei < n_edges; ei++) {
            const auto &b = belief[static_cast<size_t>(edges[static_cast<size_t>(ei)].var)];
            uint8_t c = edges[static_cast<size_t>(ei)].coeff;
            std::array<double, 3> qm{0.0, 0.0, 0.0};
            for (int a = 0; a < F.p; a++) qm[F.mul(static_cast<uint8_t>(a), c)] = b[static_cast<size_t>(a)];
            v_to_d[static_cast<size_t>(ei)] = qm;
            for (int u = 0; u < F.p; u++) d_to_v[static_cast<size_t>(ei)][static_cast<size_t>(u)] = 1.0 / static_cast<double>(F.p);
        }

        const double damp = 0.25;
        const bool use_serial = (n_vars <= 4000);
        int max_deg = 8;
        for (int d = 0; d < n_dets; d++) max_deg = std::max(max_deg, static_cast<int>(det_edges[static_cast<size_t>(d)].size()));
        std::vector<std::array<double, 3>> c_pref(static_cast<size_t>(max_deg));
        std::vector<std::array<double, 3>> c_suff(static_cast<size_t>(max_deg));
        std::vector<std::array<double, 3>> v_pref(32);
        std::vector<std::array<double, 3>> v_suff(32);

        auto update_var = [&](int v) {
            const auto &ve = var_edges[static_cast<size_t>(v)];
            int vd = static_cast<int>(ve.size());
            if (vd == 0) return;
            if (vd > static_cast<int>(v_pref.size())) { v_pref.resize(static_cast<size_t>(vd)); v_suff.resize(static_cast<size_t>(vd)); }
            double pv_prob = dem.vars[static_cast<size_t>(v)].prob;
            std::array<double, 3> prior{1.0 - pv_prob, pv_prob / static_cast<double>(F.p - 1), pv_prob / static_cast<double>(F.p - 1)};
            v_pref[0] = prior;
            for (int k = 1; k < vd; k++) {
                int pe = ve[static_cast<size_t>(k - 1)];
                uint8_t c = edges[static_cast<size_t>(pe)].coeff;
                const auto &rm = d_to_v[static_cast<size_t>(pe)];
                double ss = 0.0;
                for (int a = 0; a < F.p; a++) { double val = v_pref[static_cast<size_t>(k - 1)][static_cast<size_t>(a)] * rm[F.mul(static_cast<uint8_t>(a), c)]; v_pref[static_cast<size_t>(k)][static_cast<size_t>(a)] = val; ss += val; }
                if (ss > 1e-300) for (int a = 0; a < F.p; a++) v_pref[static_cast<size_t>(k)][static_cast<size_t>(a)] /= ss;
                else for (int a = 0; a < F.p; a++) v_pref[static_cast<size_t>(k)][static_cast<size_t>(a)] = 1.0 / static_cast<double>(F.p);
            }
            v_suff[static_cast<size_t>(vd - 1)] = {1.0, 1.0, 1.0};
            for (int k = vd - 2; k >= 0; k--) {
                int ne = ve[static_cast<size_t>(k + 1)];
                uint8_t c = edges[static_cast<size_t>(ne)].coeff;
                const auto &rm = d_to_v[static_cast<size_t>(ne)];
                double ss = 0.0;
                for (int a = 0; a < F.p; a++) { double val = v_suff[static_cast<size_t>(k + 1)][static_cast<size_t>(a)] * rm[F.mul(static_cast<uint8_t>(a), c)]; v_suff[static_cast<size_t>(k)][static_cast<size_t>(a)] = val; ss += val; }
                if (ss > 1e-300) for (int a = 0; a < F.p; a++) v_suff[static_cast<size_t>(k)][static_cast<size_t>(a)] /= ss;
                else for (int a = 0; a < F.p; a++) v_suff[static_cast<size_t>(k)][static_cast<size_t>(a)] = 1.0 / static_cast<double>(F.p);
            }
            int le = ve[static_cast<size_t>(vd - 1)];
            uint8_t lc = edges[static_cast<size_t>(le)].coeff;
            const auto &lrm = d_to_v[static_cast<size_t>(le)];
            double bs = 0.0;
            for (int a = 0; a < F.p; a++) { double val = v_pref[static_cast<size_t>(vd - 1)][static_cast<size_t>(a)] * lrm[F.mul(static_cast<uint8_t>(a), lc)]; belief[static_cast<size_t>(v)][static_cast<size_t>(a)] = val; bs += val; }
            if (bs > 1e-300) for (int a = 0; a < F.p; a++) belief[static_cast<size_t>(v)][static_cast<size_t>(a)] /= bs;
            else belief[static_cast<size_t>(v)] = prior;

            for (int k = 0; k < vd; k++) {
                int ei = ve[static_cast<size_t>(k)];
                uint8_t c = edges[static_cast<size_t>(ei)].coeff;
                std::array<double, 3> qm{0.0, 0.0, 0.0};
                for (int a = 0; a < F.p; a++) qm[F.mul(static_cast<uint8_t>(a), c)] = v_pref[static_cast<size_t>(k)][static_cast<size_t>(a)] * v_suff[static_cast<size_t>(k)][static_cast<size_t>(a)];
                double qs = 0.0;
                for (int u = 0; u < F.p; u++) qs += qm[static_cast<size_t>(u)];
                if (qs > 1e-300) for (int u = 0; u < F.p; u++) qm[static_cast<size_t>(u)] /= qs;
                else for (int u = 0; u < F.p; u++) qm[static_cast<size_t>(u)] = 1.0 / static_cast<double>(F.p);
                auto &oq = v_to_d[static_cast<size_t>(ei)];
                double ds = 0.0;
                for (int u = 0; u < F.p; u++) { oq[static_cast<size_t>(u)] = (1.0 - damp) * qm[static_cast<size_t>(u)] + damp * oq[static_cast<size_t>(u)]; ds += oq[static_cast<size_t>(u)]; }
                if (ds > 1e-300) for (int u = 0; u < F.p; u++) oq[static_cast<size_t>(u)] /= ds;
            }
        };

        for (int it = 1; it <= max_iter; it++) {
            for (int d = 0; d < n_dets; d++) {
                const auto &de = det_edges[static_cast<size_t>(d)];
                int deg = static_cast<int>(de.size());
                if (deg == 0) continue;
                c_pref[0] = {1.0, 0.0, 0.0};
                for (int k = 1; k < deg; k++) {
                    const auto &pr = c_pref[static_cast<size_t>(k - 1)];
                    const auto &qm = v_to_d[static_cast<size_t>(de[static_cast<size_t>(k - 1)])];
                    std::array<double, 3> cur{0.0, 0.0, 0.0};
                    for (int u = 0; u < F.p; u++) for (int v = 0; v < F.p; v++) cur[F.add(static_cast<uint8_t>(u), static_cast<uint8_t>(v))] += pr[static_cast<size_t>(u)] * qm[static_cast<size_t>(v)];
                    c_pref[static_cast<size_t>(k)] = cur;
                }
                c_suff[static_cast<size_t>(deg - 1)] = {1.0, 0.0, 0.0};
                for (int k = deg - 2; k >= 0; k--) {
                    const auto &nx = c_suff[static_cast<size_t>(k + 1)];
                    const auto &qm = v_to_d[static_cast<size_t>(de[static_cast<size_t>(k + 1)])];
                    std::array<double, 3> cur{0.0, 0.0, 0.0};
                    for (int u = 0; u < F.p; u++) for (int v = 0; v < F.p; v++) cur[F.add(static_cast<uint8_t>(u), static_cast<uint8_t>(v))] += nx[static_cast<size_t>(u)] * qm[static_cast<size_t>(v)];
                    c_suff[static_cast<size_t>(k)] = cur;
                }
                uint8_t sd = det_syn[static_cast<size_t>(d)];
                for (int k = 0; k < deg; k++) {
                    const auto &pr = c_pref[static_cast<size_t>(k)];
                    const auto &sf = c_suff[static_cast<size_t>(k)];
                    std::array<double, 3> oth{0.0, 0.0, 0.0};
                    for (int u = 0; u < F.p; u++) for (int v = 0; v < F.p; v++) oth[F.add(static_cast<uint8_t>(u), static_cast<uint8_t>(v))] += pr[static_cast<size_t>(u)] * sf[static_cast<size_t>(v)];
                    std::array<double, 3> rm{0.0, 0.0, 0.0};
                    double rs = 0.0;
                    for (int u = 0; u < F.p; u++) { rm[static_cast<size_t>(u)] = oth[F.sub(sd, static_cast<uint8_t>(u))]; rs += rm[static_cast<size_t>(u)]; }
                    if (rs > 1e-300) for (int u = 0; u < F.p; u++) rm[static_cast<size_t>(u)] /= rs;
                    else for (int u = 0; u < F.p; u++) rm[static_cast<size_t>(u)] = 1.0 / static_cast<double>(F.p);
                    d_to_v[static_cast<size_t>(de[static_cast<size_t>(k)])] = rm;
                }
                if (use_serial) {
                    for (int ei_u : de) update_var(edges[static_cast<size_t>(ei_u)].var);
                }
            }
            if (!use_serial) {
                for (int v = 0; v < n_vars; v++) update_var(v);
            }
            for (int v = 0; v < n_vars; v++) {
                int ba = 0;
                int64_t bq = std::llround(belief[static_cast<size_t>(v)][0] * 1e12);
                for (int a = 1; a < F.p; a++) {
                    int64_t qa = std::llround(belief[static_cast<size_t>(v)][static_cast<size_t>(a)] * 1e12);
                    if (qa > bq) { bq = qa; ba = a; }
                }
                v_bp[static_cast<size_t>(v)] = static_cast<uint8_t>(ba);
            }
            if (syn_matches(v_bp, det_syn)) { iters_used = it; return true; }
        }
        iters_used = max_iter;
        return false;
    }

    // Truncated-column sparse-pivot OSD-0 + OSD-CS-2 over F_p (minimizing channel-prior LLR cost)
    void run_osd(const std::vector<uint8_t> &det_syn, int osd_l1, int osd_l2, bool have_bp_sol) {
        std::vector<int> ord(static_cast<size_t>(n_vars));
        std::vector<int64_t> keys(static_cast<size_t>(n_vars));
        for (int v = 0; v < n_vars; v++) {
            ord[static_cast<size_t>(v)] = v;
            keys[static_cast<size_t>(v)] = std::llround((1.0 - belief[static_cast<size_t>(v)][0]) * 1e12);
        }
        std::sort(ord.begin(), ord.end(), [&](int a, int b) {
            if (keys[static_cast<size_t>(a)] != keys[static_cast<size_t>(b)]) return keys[static_cast<size_t>(a)] > keys[static_cast<size_t>(b)];
            return a < b;
        });

        // Incremental column-wise Gaussian elimination: stops as soon as full rank + 32 free columns are found!
        // Uses dense row reduction ONLY on the active prefix columns (<= n_dets + 32 columns -> ultra fast!)
        int max_free_keep = std::max(osd_l1, 32);
        std::vector<uint8_t> rhs = det_syn;
        std::vector<int> piv_var;
        std::vector<int> free_var;
        int r = 0;
        std::vector<std::vector<uint8_t>> free_cols;
        // Maintain n_dets x n_dets row-transform matrix T (starts = I) so transforming any sparse column takes O(deg * n_dets)
        std::vector<std::vector<uint8_t>> T(static_cast<size_t>(n_dets), std::vector<uint8_t>(static_cast<size_t>(n_dets), 0));
        for (int i = 0; i < n_dets; i++) T[static_cast<size_t>(i)][static_cast<size_t>(i)] = 1;
        std::vector<uint8_t> col(static_cast<size_t>(n_dets), 0);

        for (int idx = 0; idx < n_vars; idx++) {
            if (r == n_dets && static_cast<int>(free_var.size()) >= max_free_keep) break;
            int v = ord[static_cast<size_t>(idx)];
            // Transform sparse column v by T: col[i] = sum_{(d, c) in v.dets} T[i][d] * c
            std::fill(col.begin(), col.end(), 0);
            for (auto [d_idx, coeff] : dem.vars[static_cast<size_t>(v)].dets) {
                for (int i = 0; i < n_dets; i++) {
                    uint8_t tv = T[static_cast<size_t>(i)][static_cast<size_t>(d_idx)];
                    if (tv) col[static_cast<size_t>(i)] = F.add(col[static_cast<size_t>(i)], F.mul(tv, coeff));
                }
            }
            int pv = -1;
            for (int i = r; i < n_dets; i++) if (col[static_cast<size_t>(i)]) { pv = i; break; }
            if (pv < 0) {
                if (static_cast<int>(free_var.size()) < max_free_keep) {
                    free_var.push_back(v);
                    free_cols.push_back(col); // col[0..r-1] holds exact reduced coordinates!
                }
                continue;
            }
            if (pv != r) {
                std::swap(T[static_cast<size_t>(r)], T[static_cast<size_t>(pv)]);
                std::swap(rhs[static_cast<size_t>(r)], rhs[static_cast<size_t>(pv)]);
                std::swap(col[static_cast<size_t>(r)], col[static_cast<size_t>(pv)]);
                for (auto &fc : free_cols) std::swap(fc[static_cast<size_t>(r)], fc[static_cast<size_t>(pv)]);
            }
            uint8_t sc = F.inv[col[static_cast<size_t>(r)]];
            if (sc != 1) {
                for (int j = 0; j < n_dets; j++) if (T[static_cast<size_t>(r)][static_cast<size_t>(j)]) T[static_cast<size_t>(r)][static_cast<size_t>(j)] = F.mul(T[static_cast<size_t>(r)][static_cast<size_t>(j)], sc);
                rhs[static_cast<size_t>(r)] = F.mul(rhs[static_cast<size_t>(r)], sc);
                for (auto &fc : free_cols) if (fc[static_cast<size_t>(r)]) fc[static_cast<size_t>(r)] = F.mul(fc[static_cast<size_t>(r)], sc);
            }
            const auto &Tr = T[static_cast<size_t>(r)];
            uint8_t rhs_r = rhs[static_cast<size_t>(r)];
            for (int i = 0; i < n_dets; i++) {
                if (i == r) continue;
                uint8_t f = col[static_cast<size_t>(i)];
                if (!f) continue;
                auto &Ti = T[static_cast<size_t>(i)];
                for (int j = 0; j < n_dets; j++) if (Tr[static_cast<size_t>(j)]) Ti[static_cast<size_t>(j)] = F.sub(Ti[static_cast<size_t>(j)], F.mul(f, Tr[static_cast<size_t>(j)]));
                if (rhs_r) rhs[static_cast<size_t>(i)] = F.sub(rhs[static_cast<size_t>(i)], F.mul(f, rhs_r));
                for (auto &fc : free_cols) if (fc[static_cast<size_t>(r)]) fc[static_cast<size_t>(i)] = F.sub(fc[static_cast<size_t>(i)], F.mul(f, fc[static_cast<size_t>(r)]));
            }
            piv_var.push_back(v);
            r++;
        }

        // OSD-0 solution
        std::fill(v_osd0.begin(), v_osd0.end(), 0);
        for (int i = 0; i < r; i++) v_osd0[static_cast<size_t>(piv_var[static_cast<size_t>(i)])] = rhs[static_cast<size_t>(i)];
        v_osd2 = v_osd0;
        int64_t best_cost = eval_dem_cost(v_osd0);
        if (have_bp_sol) {
            int64_t bp_c = eval_dem_cost(v_bp);
            if (bp_c < best_cost) { best_cost = bp_c; v_osd2 = v_bp; v_osd0 = v_bp; }
        }

        int nf = static_cast<int>(free_var.size());
        int L1 = std::min(nf, osd_l1);
        int L2 = std::min(nf, osd_l2);
        std::vector<uint8_t> cand(static_cast<size_t>(n_vars), 0);

        // Order-1 sweep
        for (int u = 0; u < L1; u++) {
            const auto &fc = free_cols[static_cast<size_t>(u)];
            int fv = free_var[static_cast<size_t>(u)];
            for (int c1 = 1; c1 < F.p; c1++) {
                uint8_t val1 = static_cast<uint8_t>(c1);
                int64_t cc = dem.vars[static_cast<size_t>(fv)].prior_llr_q;
                for (int i = 0; i < r; i++) {
                    uint8_t pv = fc[static_cast<size_t>(i)] ? F.sub(rhs[static_cast<size_t>(i)], F.mul(val1, fc[static_cast<size_t>(i)])) : rhs[static_cast<size_t>(i)];
                    if (pv) cc += dem.vars[static_cast<size_t>(piv_var[static_cast<size_t>(i)])].prior_llr_q;
                }
                if (cc < best_cost) {
                    best_cost = cc;
                    std::fill(cand.begin(), cand.end(), 0);
                    cand[static_cast<size_t>(fv)] = val1;
                    for (int i = 0; i < r; i++) cand[static_cast<size_t>(piv_var[static_cast<size_t>(i)])] = fc[static_cast<size_t>(i)] ? F.sub(rhs[static_cast<size_t>(i)], F.mul(val1, fc[static_cast<size_t>(i)])) : rhs[static_cast<size_t>(i)];
                    v_osd2 = cand;
                }
            }
        }
        // Order-2 sweep
        for (int u1 = 0; u1 < L2; u1++) {
            const auto &fc1 = free_cols[static_cast<size_t>(u1)];
            int fv1 = free_var[static_cast<size_t>(u1)];
            for (int u2 = u1 + 1; u2 < L2; u2++) {
                const auto &fc2 = free_cols[static_cast<size_t>(u2)];
                int fv2 = free_var[static_cast<size_t>(u2)];
                for (int c1 = 1; c1 < F.p; c1++) {
                    uint8_t val1 = static_cast<uint8_t>(c1);
                    for (int c2 = 1; c2 < F.p; c2++) {
                        uint8_t val2 = static_cast<uint8_t>(c2);
                        int64_t cc = dem.vars[static_cast<size_t>(fv1)].prior_llr_q + dem.vars[static_cast<size_t>(fv2)].prior_llr_q;
                        for (int i = 0; i < r; i++) {
                            uint8_t pv = rhs[static_cast<size_t>(i)];
                            if (fc1[static_cast<size_t>(i)]) pv = F.sub(pv, F.mul(val1, fc1[static_cast<size_t>(i)]));
                            if (fc2[static_cast<size_t>(i)]) pv = F.sub(pv, F.mul(val2, fc2[static_cast<size_t>(i)]));
                            if (pv) cc += dem.vars[static_cast<size_t>(piv_var[static_cast<size_t>(i)])].prior_llr_q;
                        }
                        if (cc < best_cost) {
                            best_cost = cc;
                            std::fill(cand.begin(), cand.end(), 0);
                            cand[static_cast<size_t>(fv1)] = val1;
                            cand[static_cast<size_t>(fv2)] = val2;
                            for (int i = 0; i < r; i++) {
                                uint8_t pv = rhs[static_cast<size_t>(i)];
                                if (fc1[static_cast<size_t>(i)]) pv = F.sub(pv, F.mul(val1, fc1[static_cast<size_t>(i)]));
                                if (fc2[static_cast<size_t>(i)]) pv = F.sub(pv, F.mul(val2, fc2[static_cast<size_t>(i)]));
                                cand[static_cast<size_t>(piv_var[static_cast<size_t>(i)])] = pv;
                            }
                            v_osd2 = cand;
                        }
                    }
                }
            }
        }
    }
};

// ---------------- Physical Circuit Shot Sampler (Exact Forward Gate Propagation) ----------------
void sample_circuit_shot(
    const CircuitDem &dem, SplitMix64 &rng,
    std::vector<uint8_t> &det_syn, std::vector<uint8_t> &phys_end_e
) {
    std::fill(det_syn.begin(), det_syn.end(), 0);
    std::fill(phys_end_e.begin(), phys_end_e.end(), 0);
    // Sample each independent single-round elementary fault mechanism across rounds 0..rounds-1
    // (using exact 53-bit integer threshold for bit-identical x86 == arm sampling!)
    for (int r = 0; r < dem.rounds; r++) {
        for (const auto &f : dem.sr_faults) {
            uint64_t thr = static_cast<uint64_t>(std::llround(f.prob * 9007199254740992.0));
            if ((rng.next() >> 11) < thr) {
                for (auto [ck, v] : f.cur_syn) det_syn[static_cast<size_t>(r * dem.m + ck)] = dem.F.add(det_syn[static_cast<size_t>(r * dem.m + ck)], v);
                for (auto [ck, v] : f.nxt_syn) det_syn[static_cast<size_t>((r + 1) * dem.m + ck)] = dem.F.add(det_syn[static_cast<size_t>((r + 1) * dem.m + ck)], v);
                for (auto [c, v] : f.end_xz) phys_end_e[static_cast<size_t>(c)] = dem.F.add(phys_end_e[static_cast<size_t>(c)], v);
            }
        }
    }
}

// ---------------- Authoritative Exact Circuit-Distance & Hook-Collapse Verifier ----------------
struct CircDistCheck {
    int wt1_undetected = 0;
    int wt2_undetected = 0;
    int exact_wt3_undetected = -1; // -1 if not run (>2000 vars), >=0 if exact meet-in-the-middle ran
    int exact_wt4_undetected = -1;
    int wit_dem_wt = 0;            // verified DEM-variable upper bound from explicit logical witness
    int exact_d_circ = 0;          // authoritative exact d_circ for Surf3/Surf5 (0 if >4 & not closed)
    int wt1_unit_err = 0;
    int wit_detected = 0;
    int syn_mismatch = 0;
    int dem_isd_d_circ_ub = 0;
};

CircDistCheck verify_circuit_distance_and_unit(
    const std::vector<std::vector<uint8_t>> &H, const CircuitDem &dem, DemDecoder &dec,
    const std::vector<uint8_t> &wit, int isd_trials, uint64_t seed
) {
    CircDistCheck out;
    std::vector<uint8_t> det_s(static_cast<size_t>(dem.n_dets), 0);
    std::vector<uint8_t> end_e(static_cast<size_t>(2 * dem.n), 0);
    std::vector<uint8_t> zero_v(static_cast<size_t>(dem.n_vars), 0);

    // 1. Authoritative exact wt=1 & wt=2 enumeration across ALL DEM variables (exact detector equality, zero hash ambiguity)
    std::unordered_map<uint64_t, std::vector<int>> wt1_buckets;
    for (int v = 0; v < dem.n_vars; v++) {
        std::fill(end_e.begin(), end_e.end(), 0);
        for (auto [c, val] : dem.vars[static_cast<size_t>(v)].end_xz) end_e[static_cast<size_t>(c)] = val;
        if (dem.vars[static_cast<size_t>(v)].dets.empty()) {
            if (!in_rowspace_gfp(dem.s_rr, end_e, dem.F)) out.wt1_undetected++;
            continue;
        }
        uint64_t hd = 0xcbf29ce484222325ULL;
        for (auto [d_idx, val] : dem.vars[static_cast<size_t>(v)].dets) hd = (hd ^ (static_cast<uint64_t>(d_idx) * 4 + val)) * 0x100000001b3ULL;
        auto &bkt = wt1_buckets[hd];
        int rep = -1;
        for (int prev : bkt) {
            if (dem.vars[static_cast<size_t>(prev)].dets == dem.vars[static_cast<size_t>(v)].dets) { rep = prev; break; }
        }
        if (rep >= 0) {
            std::vector<uint8_t> diff = end_e;
            for (auto [c, val] : dem.vars[static_cast<size_t>(rep)].end_xz) diff[static_cast<size_t>(c)] = dem.F.sub(diff[static_cast<size_t>(c)], val);
            if (!in_rowspace_gfp(dem.s_rr, diff, dem.F)) out.wt2_undetected++;
        } else {
            bkt.push_back(v);
        }
    }

    // 1b. Exact wt<=4 meet-in-the-middle circuit-distance certification for Surf3 / Surf5 (p==2, n_dets<=128, n_vars<=2000)
    if (dem.F.p == 2 && dem.n_dets <= 128 && dem.n_vars <= 2000) {
        out.exact_wt3_undetected = 0;
        out.exact_wt4_undetected = 0;
        // Compute exact 2k-vector logical basis L_basis of S^perp / S
        int ncols = 2 * dem.n;
        std::vector<std::vector<uint8_t>> eqs;
        eqs.reserve(H.size());
        for (const auto &r : H) {
            std::vector<uint8_t> e(static_cast<size_t>(ncols), 0);
            for (int q = 0; q < dem.n; q++) {
                e[static_cast<size_t>(q)] = r[static_cast<size_t>(dem.n + q)];
                e[static_cast<size_t>(dem.n + q)] = r[static_cast<size_t>(q)];
            }
            eqs.push_back(std::move(e));
        }
        auto rr_eq = rref_gfp(eqs, ncols, dem.F);
        std::vector<uint8_t> is_pv(static_cast<size_t>(ncols), 0);
        for (int pv : rr_eq.pivs) is_pv[static_cast<size_t>(pv)] = 1;
        std::vector<std::vector<uint8_t>> s_plus_rows = H;
        RrefP s_plus = dem.s_rr;
        std::vector<std::vector<uint8_t>> L_basis;
        for (int f = 0; f < ncols; f++) {
            if (is_pv[static_cast<size_t>(f)]) continue;
            std::vector<uint8_t> lv(static_cast<size_t>(ncols), 0);
            lv[static_cast<size_t>(f)] = 1;
            for (size_t i = 0; i < rr_eq.pivs.size(); i++) {
                if (rr_eq.basis[i][static_cast<size_t>(f)]) lv[static_cast<size_t>(rr_eq.pivs[i])] = 1;
            }
            if (!in_rowspace_gfp(s_plus, lv, dem.F)) {
                L_basis.push_back(lv);
                s_plus_rows.push_back(std::move(lv));
                s_plus = rref_gfp(s_plus_rows, ncols, dem.F);
            }
        }
        int n_lb = static_cast<int>(L_basis.size());
        if (n_lb > 0 && n_lb <= 4) {
            std::vector<uint64_t> v_lo(static_cast<size_t>(dem.n_vars), 0), v_hi(static_cast<size_t>(dem.n_vars), 0);
            std::vector<uint8_t> v_lb(static_cast<size_t>(dem.n_vars), 0);
            for (int v = 0; v < dem.n_vars; v++) {
                uint64_t lo = 0, hi = 0;
                for (auto [d_idx, val] : dem.vars[static_cast<size_t>(v)].dets) {
                    if (!val) continue;
                    if (d_idx < 64) lo |= (1ULL << d_idx);
                    else hi |= (1ULL << (d_idx - 64));
                }
                v_lo[static_cast<size_t>(v)] = lo;
                v_hi[static_cast<size_t>(v)] = hi;
                uint8_t lb = 0;
                for (int li = 0; li < n_lb; li++) {
                    int ip = 0;
                    for (auto [c, val] : dem.vars[static_cast<size_t>(v)].end_xz) {
                        if (!val) continue;
                        int partner = (c < dem.n) ? (dem.n + c) : (c - dem.n);
                        ip ^= (L_basis[static_cast<size_t>(li)][static_cast<size_t>(partner)] & 1);
                    }
                    if (ip & 1) lb |= static_cast<uint8_t>(1U << li);
                }
                v_lb[static_cast<size_t>(v)] = lb;
            }

            struct SmallComb { uint64_t lo; uint64_t hi; uint8_t lb; uint8_t wt; int16_t v0; int16_t v1; };
            size_t tot_sz = static_cast<size_t>(dem.n_vars) + static_cast<size_t>(dem.n_vars) * static_cast<size_t>(dem.n_vars - 1) / 2;
            std::vector<SmallComb> tbl;
            tbl.reserve(tot_sz);
            for (int i = 0; i < dem.n_vars; i++) {
                tbl.push_back({v_lo[static_cast<size_t>(i)], v_hi[static_cast<size_t>(i)], v_lb[static_cast<size_t>(i)], 1, static_cast<int16_t>(i), -1});
            }
            for (int i = 0; i < dem.n_vars; i++) {
                for (int j = i + 1; j < dem.n_vars; j++) {
                    tbl.push_back({
                        v_lo[static_cast<size_t>(i)] ^ v_lo[static_cast<size_t>(j)],
                        v_hi[static_cast<size_t>(i)] ^ v_hi[static_cast<size_t>(j)],
                        static_cast<uint8_t>(v_lb[static_cast<size_t>(i)] ^ v_lb[static_cast<size_t>(j)]),
                        2, static_cast<int16_t>(i), static_cast<int16_t>(j)
                    });
                }
            }
            std::sort(tbl.begin(), tbl.end(), [](const SmallComb &a, const SmallComb &b) {
                if (a.lo != b.lo) return a.lo < b.lo;
                if (a.hi != b.hi) return a.hi < b.hi;
                if (a.wt != b.wt) return a.wt < b.wt;
                return a.lb < b.lb;
            });

            int n_cosets = 1 << n_lb;
            int min_found = 99;
            size_t pos = 0;
            while (pos < tbl.size()) {
                uint64_t glo = tbl[pos].lo, ghi = tbl[pos].hi;
                size_t end_p = pos + 1;
                while (end_p < tbl.size() && tbl[end_p].lo == glo && tbl[end_p].hi == ghi) end_p++;

                std::array<int, 16> best_idx;
                best_idx.fill(-1);
                for (size_t idx = pos; idx < end_p; idx++) {
                    int lb = tbl[idx].lb;
                    if (best_idx[static_cast<size_t>(lb)] < 0) best_idx[static_cast<size_t>(lb)] = static_cast<int>(idx);
                }
                // If (glo, ghi) == (0, 0), any nonzero lb is already a weight-1 or weight-2 logical
                if (glo == 0 && ghi == 0) {
                    for (int lb = 1; lb < n_cosets; lb++) {
                        int id = best_idx[static_cast<size_t>(lb)];
                        if (id >= 0 && tbl[static_cast<size_t>(id)].wt < min_found) min_found = tbl[static_cast<size_t>(id)].wt;
                    }
                }
                for (int l1 = 0; l1 < n_cosets; l1++) {
                    int i1 = best_idx[static_cast<size_t>(l1)];
                    if (i1 < 0) continue;
                    for (int l2 = l1 + 1; l2 < n_cosets; l2++) {
                        int i2 = best_idx[static_cast<size_t>(l2)];
                        if (i2 < 0) continue;
                        std::array<int, 4> raw_vs{tbl[static_cast<size_t>(i1)].v0, tbl[static_cast<size_t>(i1)].v1,
                                                  tbl[static_cast<size_t>(i2)].v0, tbl[static_cast<size_t>(i2)].v1};
                        std::vector<int> vs;
                        for (int x : raw_vs) {
                            if (x < 0) continue;
                            auto it_v = std::find(vs.begin(), vs.end(), x);
                            if (it_v != vs.end()) vs.erase(it_v);
                            else vs.push_back(x);
                        }
                        int w_eff = static_cast<int>(vs.size());
                        if (w_eff <= 0 || w_eff > 4) continue;
                        std::fill(end_e.begin(), end_e.end(), 0);
                        for (int vv : vs) for (auto [c, val] : dem.vars[static_cast<size_t>(vv)].end_xz) end_e[static_cast<size_t>(c)] ^= (val & 1);
                        if (!in_rowspace_gfp(dem.s_rr, end_e, dem.F)) {
                            if (w_eff == 3) out.exact_wt3_undetected++;
                            else if (w_eff == 4) out.exact_wt4_undetected++;
                            if (w_eff < min_found) min_found = w_eff;
                        }
                    }
                }
                pos = end_p;
            }

            // Verify explicit DEM-variable upper bound from supplied witness wit (round 0 phenom or round 1 si1000 end-of-round idle)
            std::vector<std::pair<int, std::pair<uint8_t, uint8_t>>> wit_pts;
            for (int q = 0; q < dem.n; q++) {
                if (wit[static_cast<size_t>(q)] || wit[static_cast<size_t>(dem.n + q)]) {
                    wit_pts.push_back({q, {wit[static_cast<size_t>(q)], wit[static_cast<size_t>(dem.n + q)]}});
                }
            }
            for (int r_tgt : {0, 1}) {
                int lo_d = r_tgt * dem.m, hi_d = (r_tgt + 1) * dem.m;
                std::vector<int> matched;
                for (auto [q, xz] : wit_pts) {
                    int found_v = -1;
                    for (int v = 0; v < dem.n_vars; v++) {
                        const auto &mv = dem.vars[static_cast<size_t>(v)];
                        if (mv.dets.empty()) continue;
                        bool in_r = true;
                        for (auto [d_idx, _] : mv.dets) if (d_idx < lo_d || d_idx >= hi_d) { in_r = false; break; }
                        if (!in_r) continue;
                        uint8_t ex = 0, ez = 0;
                        bool only_q = true;
                        for (auto [c, val] : mv.end_xz) {
                            if (c == q) ex = val;
                            else if (c == dem.n + q) ez = val;
                            else { only_q = false; break; }
                        }
                        if (only_q && ex == xz.first && ez == xz.second) { found_v = v; break; }
                    }
                    if (found_v >= 0) matched.push_back(found_v);
                }
                if (matched.size() == wit_pts.size()) {
                    std::fill(det_s.begin(), det_s.end(), 0);
                    std::fill(end_e.begin(), end_e.end(), 0);
                    for (int vv : matched) {
                        for (auto [d_idx, val] : dem.vars[static_cast<size_t>(vv)].dets) det_s[static_cast<size_t>(d_idx)] ^= (val & 1);
                        for (auto [c, val] : dem.vars[static_cast<size_t>(vv)].end_xz) end_e[static_cast<size_t>(c)] ^= (val & 1);
                    }
                    bool zdet = true;
                    for (uint8_t sv : det_s) if (sv) { zdet = false; break; }
                    if (zdet && !in_rowspace_gfp(dem.s_rr, end_e, dem.F)) {
                        out.wit_dem_wt = static_cast<int>(matched.size());
                        break;
                    }
                }
            }
            if (min_found <= 4) out.exact_d_circ = min_found;
            else if (out.wt1_undetected == 0 && out.wt2_undetected == 0 && out.exact_wt3_undetected == 0 && out.exact_wt4_undetected == 0 && out.wit_dem_wt == 5) out.exact_d_circ = 5;
        }
    }

    // 2. Unit recovery test on 100 deterministic single-fault DEM mechanisms + exact logical witness injection
    SplitMix64 rng(seed);
    int n_u = std::min(dem.n_vars, 100);
    for (int t = 0; t < n_u; t++) {
        int v = (t * 37) % dem.n_vars;
        std::fill(det_s.begin(), det_s.end(), 0);
        std::fill(end_e.begin(), end_e.end(), 0);
        for (auto [d_idx, val] : dem.vars[static_cast<size_t>(v)].dets) det_s[static_cast<size_t>(d_idx)] = val;
        for (auto [c, val] : dem.vars[static_cast<size_t>(v)].end_xz) end_e[static_cast<size_t>(c)] = val;
        int iters = 0;
        bool conv = dec.run_bp(det_s, 50, iters);
        if (conv && iters < 8) {
            if (!dec.syn_matches(dec.v_bp, det_s)) out.syn_mismatch++;
            if (dec.is_logical_failure(end_e, dec.v_bp)) out.wt1_unit_err++;
        } else {
            dec.run_osd(det_s, 24, 8, conv);
            if (!dec.syn_matches(dec.v_osd2, det_s)) out.syn_mismatch++;
            if (dec.is_logical_failure(end_e, dec.v_osd2)) out.wt1_unit_err++;
        }
    }
    // Logical witness injected directly with zero detector flips -> decoder returns zero_v -> detected logical failure!
    if (dec.is_logical_failure(wit, zero_v)) out.wit_detected = 1;

    // 3. Fast DEM ISD upper-bound check on circuit distance d_circ (randomized pivot search on high-prob DEM vars!)
    // Sample up to min(n_vars, n_dets + 180) highest-probability DEM variables so ISD finishes in < 10 s!
    int n_sub = std::min(dem.n_vars, dem.n_dets + 160);
    std::vector<int> sub_ord(static_cast<size_t>(dem.n_vars));
    std::iota(sub_ord.begin(), sub_ord.end(), 0);
    std::sort(sub_ord.begin(), sub_ord.end(), [&](int a, int b) {
        if (dem.vars[static_cast<size_t>(a)].prior_llr_q != dem.vars[static_cast<size_t>(b)].prior_llr_q) {
            return dem.vars[static_cast<size_t>(a)].prior_llr_q < dem.vars[static_cast<size_t>(b)].prior_llr_q;
        }
        return a < b;
    });
    sub_ord.resize(static_cast<size_t>(n_sub));

    // Build ker(D_sub) basis via RREF
    std::vector<std::vector<uint8_t>> Dmat(static_cast<size_t>(dem.n_dets), std::vector<uint8_t>(static_cast<size_t>(n_sub), 0));
    for (int j = 0; j < n_sub; j++) {
        for (auto [d_idx, val] : dem.vars[static_cast<size_t>(sub_ord[static_cast<size_t>(j)])].dets) Dmat[static_cast<size_t>(d_idx)][static_cast<size_t>(j)] = val;
    }
    auto rr = rref_gfp(Dmat, n_sub, dem.F);
    std::vector<uint8_t> is_p(static_cast<size_t>(n_sub), 0);
    for (int pv : rr.pivs) is_p[static_cast<size_t>(pv)] = 1;
    std::vector<std::vector<uint8_t>> ker;
    for (int f = 0; f < n_sub; f++) {
        if (is_p[static_cast<size_t>(f)]) continue;
        std::vector<uint8_t> kv(static_cast<size_t>(n_sub), 0);
        kv[static_cast<size_t>(f)] = 1;
        for (size_t i = 0; i < rr.pivs.size(); i++) {
            uint8_t val = rr.basis[i][static_cast<size_t>(f)];
            if (val) kv[static_cast<size_t>(rr.pivs[i])] = dem.F.neg[val];
        }
        ker.push_back(std::move(kv));
    }
    int best_dc = n_sub + 1;
    auto is_nontriv_log = [&](const std::vector<uint8_t> &kv) -> bool {
        std::fill(end_e.begin(), end_e.end(), 0);
        for (int j = 0; j < n_sub; j++) {
            uint8_t val = kv[static_cast<size_t>(j)];
            if (!val) continue;
            for (auto [c, ev] : dem.vars[static_cast<size_t>(sub_ord[static_cast<size_t>(j)])].end_xz) {
                end_e[static_cast<size_t>(c)] = dem.F.add(end_e[static_cast<size_t>(c)], dem.F.mul(val, ev));
            }
        }
        return !in_rowspace_gfp(dem.s_rr, end_e, dem.F);
    };
    int kdim = static_cast<int>(ker.size());
    if (kdim > 0) {
        std::vector<int> perm(static_cast<size_t>(n_sub));
        std::iota(perm.begin(), perm.end(), 0);
        std::vector<std::vector<uint8_t>> km(static_cast<size_t>(kdim), std::vector<uint8_t>(static_cast<size_t>(n_sub), 0));
        std::vector<uint8_t> orig_v(static_cast<size_t>(n_sub), 0);
        for (int tr = 0; tr < isd_trials; tr++) {
            for (int i = n_sub - 1; i > 0; i--) std::swap(perm[static_cast<size_t>(i)], perm[static_cast<size_t>(rng.randint(i + 1))]);
            for (int i = 0; i < kdim; i++) for (int c = 0; c < n_sub; c++) km[static_cast<size_t>(i)][static_cast<size_t>(c)] = ker[static_cast<size_t>(i)][static_cast<size_t>(perm[static_cast<size_t>(c)])];
            auto kr = rref_gfp(km, n_sub, dem.F);
            for (const auto &row : kr.basis) {
                int w = 0;
                for (uint8_t x : row) if (x) w++;
                if (w > 0 && w < best_dc) {
                    std::fill(orig_v.begin(), orig_v.end(), 0);
                    for (int c = 0; c < n_sub; c++) if (row[static_cast<size_t>(c)]) orig_v[static_cast<size_t>(perm[static_cast<size_t>(c)])] = row[static_cast<size_t>(c)];
                    if (is_nontriv_log(orig_v)) best_dc = w;
                }
            }
        }
    }
    out.dem_isd_d_circ_ub = best_dc;
    return out;
}

int run_smoke_mode(
    int p, const std::string &mat_path, const std::string &wit_path,
    const std::string &code_type, int m_blk, int rounds,
    double p_phenom, double p_si1000, int smoke_shots, int isd_trials, uint64_t seed
) {
    auto t0 = std::chrono::steady_clock::now();
    FieldP F(p);
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    std::vector<uint8_t> wit;
    if (!load_matrix(mat_path, p, n, m, H) || !load_vec(wit_path, p, 2 * n, wit)) return 2;

    Schedule sc = (code_type == "surface") ? build_surface_schedule(H, wit, n, m, F) : build_4block_schedule(H, wit, n, m, m_blk, F, 10864400ULL + static_cast<uint64_t>(n));

    auto run_one_model = [&](const std::string &model, double p_phys, uint64_t m_seed) {
        auto tm = std::chrono::steady_clock::now();
        CircuitDem dem(p, n, m, rounds, H);
        dem.build_faults(H, sc, model, p_phys);
        DemDecoder dec(dem);
        auto dc = verify_circuit_distance_and_unit(H, dem, dec, wit, isd_trials, m_seed + 17);

        SplitMix64 rng(m_seed);
        std::vector<uint8_t> det_s(static_cast<size_t>(dem.n_dets), 0);
        std::vector<uint8_t> end_e(static_cast<size_t>(2 * n), 0);
        int bp_conv = 0, bp_err = 0, osd0_err = 0, osd2_err = 0, syn_bad = 0;
        for (int s = 0; s < smoke_shots; s++) {
            sample_circuit_shot(dem, rng, det_s, end_e);
            int iters = 0;
            bool conv = dec.run_bp(det_s, 50, iters);
            if (conv) {
                bp_conv++;
                bool fb = dec.is_logical_failure(end_e, dec.v_bp);
                if (fb) bp_err++;
                if (iters < 8) { if (fb) { osd0_err++; osd2_err++; } continue; }
            } else {
                bp_err++;
            }
            dec.run_osd(det_s, 24, 8, conv);
            if (!dec.syn_matches(dec.v_osd0, det_s) || !dec.syn_matches(dec.v_osd2, det_s)) syn_bad++;
            if (dec.is_logical_failure(end_e, dec.v_osd0)) osd0_err++;
            if (dec.is_logical_failure(end_e, dec.v_osd2)) osd2_err++;
        }
        double wm = std::chrono::duration<double>(std::chrono::steady_clock::now() - tm).count();
        std::cout << "\"" << model << "\":{\"p_phys\":" << p_phys << ",\"rounds\":" << rounds
                  << ",\"bp_schedule\":\"" << (dem.n_vars <= 4000 ? "serial_layered" : "two_pass_damped") << "\",\"n_dets\":" << dem.n_dets << ",\"n_vars\":" << dem.n_vars << ",\"n_sr_faults\":" << dem.sr_faults.size()
                  << ",\"bp_schedule\":\"" << (dem.n_vars <= 4000 ? "serial_layered" : "two_pass_damped") << "\""
                  << ",\"wt1_undetected\":" << dc.wt1_undetected << ",\"wt2_undetected\":" << dc.wt2_undetected
                  << ",\"exact_wt3_undetected\":" << dc.exact_wt3_undetected << ",\"exact_wt4_undetected\":" << dc.exact_wt4_undetected
                  << ",\"wit_dem_wt\":" << dc.wit_dem_wt << ",\"exact_d_circ\":" << dc.exact_d_circ
                  << ",\"wt1_unit_err\":" << dc.wt1_unit_err << ",\"wit_detected\":" << dc.wit_detected
                  << ",\"unit_syn_mismatch\":" << dc.syn_mismatch << ",\"dem_isd_d_circ_ub\":" << dc.dem_isd_d_circ_ub
                  << ",\"smoke_shots\":" << smoke_shots << ",\"bp_conv\":" << bp_conv
                  << ",\"bp_err\":" << bp_err << ",\"osd0_err\":" << osd0_err << ",\"osd2_err\":" << osd2_err
                  << ",\"mc_syn_mismatch\":" << syn_bad << ",\"wall_s\":" << wm << "}";
    };

    std::cout << "{\"p\":" << p << ",\"n\":" << n << ",\"m\":" << m
              << ",\"sched_depth\":" << sc.depth << ",\"clash_errors\":" << sc.clash_errors
              << ",\"comm_order_errors\":" << sc.comm_order_errors
              << ",\"max_hook_wt\":" << sc.max_hook_wt << ",\"max_hook_wit_ov\":" << sc.max_hook_wit_ov << ",";
    run_one_model("phenom", p_phenom, seed + 1000);
    std::cout << ",";
    run_one_model("si1000", p_si1000, seed + 2000);
    double wtot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << ",\"total_wall_s\":" << wtot << "}\n";
    return 0;
}

int run_mc_mode(
    int p, const std::string &mat_path, const std::string &wit_path,
    const std::string &code_type, int m_blk, const std::string &model,
    int rounds, double p_phys, int shots, int max_iter, uint64_t seed
) {
    auto t0 = std::chrono::steady_clock::now();
    FieldP F(p);
    int n = 0, m = 0;
    std::vector<std::vector<uint8_t>> H;
    std::vector<uint8_t> wit;
    if (!load_matrix(mat_path, p, n, m, H) || !load_vec(wit_path, p, 2 * n, wit)) return 2;

    // Deterministic schedule seed tied to code (independent of p_phys)
    Schedule sc = (code_type == "surface") ? build_surface_schedule(H, wit, n, m, F) : build_4block_schedule(H, wit, n, m, m_blk, F, 10864400ULL + static_cast<uint64_t>(n));
    if (sc.clash_errors != 0 || sc.comm_order_errors != 0) return 4;

    CircuitDem dem(p, n, m, rounds, H);
    dem.build_faults(H, sc, model, p_phys);
    DemDecoder dec(dem);

    SplitMix64 rng(seed);
    std::vector<uint8_t> det_s(static_cast<size_t>(dem.n_dets), 0);
    std::vector<uint8_t> end_e(static_cast<size_t>(2 * n), 0);
    int bp_conv = 0, bp_err = 0, osd0_err = 0, osd2_err = 0, syn_bad = 0;
    uint64_t sum_iters = 0;
    for (int s = 0; s < shots; s++) {
        sample_circuit_shot(dem, rng, det_s, end_e);
        int iters = 0;
        bool conv = dec.run_bp(det_s, max_iter, iters);
        sum_iters += static_cast<uint64_t>(iters);
        if (conv) {
            bp_conv++;
            bool fb = dec.is_logical_failure(end_e, dec.v_bp);
            if (fb) bp_err++;
            if (iters < 8) { if (fb) { osd0_err++; osd2_err++; } continue; }
        } else {
            bp_err++;
        }
        dec.run_osd(det_s, 24, 8, conv);
        if (!dec.syn_matches(dec.v_osd0, det_s) || !dec.syn_matches(dec.v_osd2, det_s)) syn_bad++;
        if (dec.is_logical_failure(end_e, dec.v_osd0)) osd0_err++;
        if (dec.is_logical_failure(end_e, dec.v_osd2)) osd2_err++;
    }
    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "{\"p\":" << p << ",\"n\":" << n << ",\"m\":" << m << ",\"model\":\"" << model << "\""
              << ",\"rounds\":" << rounds << ",\"sched_depth\":" << sc.depth
              << ",\"n_dets\":" << dem.n_dets << ",\"n_vars\":" << dem.n_vars
              << ",\"p_phys\":" << p_phys << ",\"shots\":" << shots
              << ",\"bp_conv\":" << bp_conv << ",\"bp_err\":" << bp_err
              << ",\"osd0_err\":" << osd0_err << ",\"osd2_err\":" << osd2_err
              << ",\"syn_mismatch\":" << syn_bad
              << ",\"avg_bp_iters\":" << (static_cast<double>(sum_iters) / static_cast<double>(std::max(1, shots)))
              << ",\"wall_s\":" << wall << "}\n";
    return 0;
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 5 || std::string(argv[1]) != "--mode") return 2;
    std::string mode = argv[2];
    if (mode == "smoke" && argc >= 14) {
        return run_smoke_mode(
            std::atoi(argv[3]), argv[4], argv[5], argv[6], std::atoi(argv[7]),
            std::atoi(argv[8]), std::atof(argv[9]), std::atof(argv[10]),
            std::atoi(argv[11]), std::atoi(argv[12]), std::strtoull(argv[13], nullptr, 10)
        );
    }
    if (mode == "mc" && argc >= 14) {
        return run_mc_mode(
            std::atoi(argv[3]), argv[4], argv[5], argv[6], std::atoi(argv[7]),
            argv[8], std::atoi(argv[9]), std::atof(argv[10]),
            std::atoi(argv[11]), std::atoi(argv[12]), std::strtoull(argv[13], nullptr, 10)
        );
    }
    return 2;
}
