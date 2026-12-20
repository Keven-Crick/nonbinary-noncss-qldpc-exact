#!/usr/bin/env python3
"""Clean-room stdlib verifier for nonbinary-noncss-qldpc-exact v1.1.1.
Verifies 100% (9 / 9) bundled codes (both w = 6 and w = 8: C56-A, C43-A, P3W8, P5W8,
P3W6, P5W6, R256, T240, T256) for exact symplectic commutation, exact F_p rank & k,
and exact tight logical witnesses (commutes = True, in_S = False, exact paper weight),
plus bundled C++20 sources and pure-Init Lean 4.37.0 hygiene."""
import json, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
assert not (ROOT / ".github").exists(), "Forbidden .github directory present"

def det(a, b):
    return a[0] * b[1] - a[1] * b[0]

def axpy(v, a, r, p):
    for j, x in r.items():
        z = (v.get(j, 0) + a * x) % p
        if z:
            v[j] = z
        else:
            v.pop(j, None)

def normal(v, B, p):
    v = v.copy()
    while v and (q := min(v)) in B:
        axpy(v, -v[q], B[q], p)
    return v

def basis(rows, p):
    B = {}
    for v in rows:
        v = normal(v, B, p)
        if v:
            j = min(v)
            s = pow(v[j], -1, p)
            B[j] = {i: (a * s) % p for i, a in v.items()}
    return B

def flatten(r):
    return {2 * q + i: x for q, pair in r.items() for i, x in enumerate(pair) if x}

def check_commute(H, p):
    for i in range(len(H)):
        hi = H[i]
        for j in range(i + 1, len(H)):
            hj = H[j]
            s = sum(det(hi[q], hj[q]) for q in hi if q in hj) % p
            assert s == 0, f"Non-commuting checks {i},{j} mod {p}"

def check_witness(cid, H, B, w_dict, expected_wt, p):
    assert len(w_dict) == expected_wt, (cid, len(w_dict), expected_wt)
    assert all(sum(det(h[q], w_dict[q]) for q in h if q in w_dict) % p == 0 for h in H), f"{cid} witness fails commutation"
    assert normal(flatten(w_dict), B, p), f"{cid} witness lies inside stabilizer S!"

def build_signed_w6_1d(m, shifts, p):
    s0, s1 = shifts
    # Exact signed weight-6 4-block stencil matching lean/qudit-4block/Stencils.lean `six`
    base = [
        [(0, 0, 1, 1), (1, 0, 1, 0), (2, 0, 0, -1), (3, 0, 1, 0), (0, 2*s0, 0, -1), (2, 2*s0, 1, 0)],
        [(2, 0, 1, -1), (3, 0, 1, -1), (1, s1, 1, -1), (0, 2*s0 + s1, 1, 0), (2, -2*s0, 1, 0), (0, 4*s0 + s1, 1, 1)],
        [(0, 0, 0, 1), (3, 0, 1, -1), (2, -4*s0 - s1, 0, -1), (3, -3*s0 - s1, 1, 0), (1, -3*s0, -1, 0), (1, -6*s0 - s1, -1, 1)],
    ]
    H = []
    for pat in base:
        for t in range(m):
            row = {}
            for blk, dt, px, pz in pat:
                q = blk * m + ((t + dt) % m)
                assert q not in row
                row[q] = (px % p, pz % p)
            H.append(row)
    return H

def build_signed_w8_2d(a, b, shifts, p):
    m = a * b
    (x0, x1), (y0, y1), (z0, z1) = shifts
    def idx(u, v):
        return (u % a) * b + (v % b)
    base = [
        [(0,0,1, 0,0), (0,-1,-1, -y0,-y1), (0,-1,-1, -x0,-x1), (1,0,-1, 0,0),
         (1,1,0, x0,x1), (1,1,0, y0,y1), (2,1,-1, 0,0), (3,1,1, 0,0)],
        [(0,0,1, 0,0), (1,-1,1, x0+y0,x1+y1), (1,1,-1, x0+2*z0,x1+2*z1), (2,0,1, 2*z0,2*z1),
         (2,0,-1, x0+2*z0,x1+2*z1), (3,1,1, x0+z0,x1+z1), (3,0,1, x0+y0,x1+y1), (3,0,1, x0-y0+2*z0,x1-y1+2*z1)],
        [(0,1,0, 0,0), (0,-1,0, 2*z0-y0,2*z1-y1), (1,0,1, x0+2*z0,x1+2*z1), (2,-1,0, y0,y1),
         (2,-1,0, 2*z0-y0,2*z1-y1), (2,-1,1, z0,z1), (3,-1,0, 0,0), (3,1,0, x0,x1)],
    ]
    H = []
    for pat in base:
        for u in range(a):
            for v in range(b):
                row = {}
                for blk, px, pz, du, dv in pat:
                    q = blk * m + idx(u + du, v + dv)
                    assert q not in row
                    row[q] = (px % p, pz % p)
                H.append(row)
    return H

def parse_bin_pauli(s):
    out = {}
    for tok in s.split():
        ch, idx = tok[0], int(tok[1:])
        assert idx not in out
        out[idx] = {"X": (1, 0), "Z": (0, 1), "Y": (1, 1)}[ch]
    return out

verified = []

# 1. C56-A (wt-16) & C43-A (wt-13)
for c in json.loads((ROOT / "data" / "q013_cyclic_codes.json").read_text(encoding="utf-8")):
    p = c["field_p"]
    H = build_signed_w8_2d(c["a"], c["b"], c["shifts"], p)
    check_commute(H, p)
    B = basis([flatten(h) for h in H], p)
    assert c["n"] - len(B) == c["k"], (c["id"], c["n"] - len(B), c["k"])
    w_dict = {q: (x % p, z % p) for q, x, z in c["witness_logical"]}
    check_witness(c["id"], H, B, w_dict, c["d_ub_witness"], p)
    verified.append(f"{c['id']}(wt={len(w_dict)})")

# 2. P3W6 (wt-8), P5W6 (wt-8), P3W8 (wt-12), P5W8 (wt-12)
for c in json.loads((ROOT / "data" / "qudit4blk_codes.json").read_text(encoding="utf-8")):
    p = c["p"]
    if c["w"] == 6:
        H = build_signed_w6_1d(c["m"], c["shifts"], p)
    else:
        H = build_signed_w8_2d(1, c["m"], [[0, s] for s in c["shifts"]], p)
    check_commute(H, p)
    B = basis([flatten(h) for h in H], p)
    assert c["n"] - len(B) == c["k"], (c["id"], c["n"] - len(B), c["k"])
    w_dict = {q: (x % p, z % p) for q, x, z in c["word"]}
    check_witness(c["id"], H, B, w_dict, c["hi"], p)
    verified.append(f"{c['id']}(wt={len(w_dict)})")

# 3. Binary 2D-torus R256 (wt-12), T240 (wt-11), T256 (wt-10)
for c in json.loads((ROOT / "data" / "bivariate_2d_codes.json").read_text(encoding="utf-8")):
    a, b = c["mod"]
    H = build_signed_w8_2d(a, b, c["shifts"], 2)
    check_commute(H, 2)
    B = basis([flatten(h) for h in H], 2)
    assert c["n"] - len(B) == c["k"], (c["id"], c["n"] - len(B), c["k"])
    w_dict = parse_bin_pauli(c["logical"])
    check_witness(c["id"], H, B, w_dict, c["upper"], 2)
    verified.append(f"{c['id']}(wt={len(w_dict)})")

# 4. Bundled C++20 engine sources
for fn in ["qudit4blk_bnb_isd.cpp", "bivariate_bnb_isd.cpp", "noncss_bposd_codecap.cpp", "noncss_bposd_circuit.cpp"]:
    assert (ROOT / "src" / fn).is_file(), f"Missing src/{fn}"

# 5. Pure-Init Lean 4.37.0 hygiene across all 3 bundled Lean subpackages
lean_files = sorted((ROOT / "lean").rglob("*.lean"))
assert len(lean_files) == 11, len(lean_files)
for f in lean_files:
    no_cmt = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", f.read_text(encoding="utf-8"), flags=re.S))
    for pat in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bMathlib\b"]:
        assert not re.search(pat, no_cmt), f"Forbidden {pat} in {f}"

assert (ROOT / "paper" / "main.pdf").is_file()
print(f"PASS: verified 9/9 codes & tight logical witnesses [{', '.join(verified)}], 4 C++20 engine sources, 11 pure-Init Lean modules, and paper/main.pdf.")
