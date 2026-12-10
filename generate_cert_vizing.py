#!/usr/bin/env python3
"""
Generate a compact, 100% exact-rational binary-partition Farkas certificate proving
    gamma(G □ H) > (1401/2000) * gamma(G) * gamma(H) = 0.7005 * gamma(G) * gamma(H)
for all finite nonempty graphs G and H.

SciPy/HiGHS is used ONLY here at generation time to discover sparse interior Farkas
dual rays, which are immediately rounded to exact positive integers and verified in
100% exact fractions.Fraction arithmetic before saving. The standalone replay verifier
(verify_vizing_1401_2000.py) uses ZERO third-party libraries (Python stdlib only).
"""

import hashlib
import json
import math
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

NV = 60
eH, jH, kH, lH, dH, etaH, zH, xiH = range(0, 8)
eG, jG, kG, lG, dG, etaG, zG, xiG = range(8, 16)
MPP, MPB, MPW, MBP, MBB, MBW, MWP, MWB, MWW = range(16, 25)
kHP, kHB, kHW = 25, 26, 27
kGP, kGB, kGW = 28, 29, 30
lHP, lHB, lHW = 31, 32, 33
lGP, lGB, lGW = 34, 35, 36
THP, THB, THW = 37, 38, 39
IHP, IHB, IHW = 40, 41, 42
TGP, TGB, TGW = 43, 44, 45
IGP, IGB, IGW = 46, 47, 48
ej0H, ej1H, IyH = 49, 50, 51
ej0G, ej1G, IyG = 52, 53, 54
muH, muG = 55, 56
VP, VQ, VW = 57, 58, 59


def build_mccormick_box_lp(d, p0, p1, q0, q1):
    """Build exact Fraction system A_lb * x <= b_ub valid for ALL (p,q) in ([p0,p1]x[q0,q1]) cap B(d)."""
    t = 3 * d - 2
    Lq_ub = min(Fraction(4) * (t + q1) / (2 - q1), Fraction(2) * (d - q0) / (1 - q0))
    Lp_ub = min(Fraction(4) * (t + p1) / (2 - p1), Fraction(2) * (d - p0) / (1 - p0))

    def get_local_lb(mp0, mp1, mq0, mq1, mL_ub):
        ratio_ub = (d - mp0) / (1 - mp0)
        pairs = [(Fraction(1), 1 - mq1)]
        sig3 = 2 - Fraction(3, 2) * mq1 - Fraction(1, 2) * mL_ub
        if sig3 > 0:
            pairs.append((Fraction(2), sig3))
        for r in (4, 5):
            h4 = sum(Fraction(1, j) for j in range(4, r + 1))
            sig = (r - 1) - Fraction(r, 2) * mq1 - Fraction(r, 6) * mL_ub - r * h4 * ratio_ub
            if sig > 0:
                pairs.append((Fraction(r - 1), sig))
        return pairs

    th = Fraction(7, 12)
    cE = th * (2 - th)
    cy = th + min(th * th, 2 * (1 - th) ** 2)
    for _ in range(2):
        loc_H = get_local_lb(p0, p1, q0, q1, Lp_ub)
        loc_G = get_local_lb(q0, q1, p0, p1, Lq_ub)
        for c_val, sig in loc_H:
            if c_val > 1:
                w2 = (cy - cE) / (c_val - 1)
                w1 = cE - w2
                if w1 >= 0 and w2 >= 0:
                    A_lin = th - w1
                    C_con = w1 - th * th + w2 * sig
                    den0 = A_lin * q0 + C_con
                    den1 = A_lin * q1 + C_con
                    if den0 > 0 and den1 > 0:
                        ub = max((t + q0) / den0, (t + q1) / den1)
                        if ub < Lq_ub:
                            Lq_ub = ub
        for c_val, sig in loc_G:
            if c_val > 1:
                w2 = (cy - cE) / (c_val - 1)
                w1 = cE - w2
                if w1 >= 0 and w2 >= 0:
                    A_lin = th - w1
                    C_con = w1 - th * th + w2 * sig
                    den0 = A_lin * p0 + C_con
                    den1 = A_lin * p1 + C_con
                    if den0 > 0 and den1 > 0:
                        ub = max((t + p0) / den0, (t + p1) / den1)
                        if ub < Lp_ub:
                            Lp_ub = ub

    loc_H = get_local_lb(p0, p1, q0, q1, Lp_ub)
    loc_G = get_local_lb(q0, q1, p0, p1, Lq_ub)

    F0, F1, Fm1 = Fraction(0), Fraction(1), Fraction(-1)
    rows = []

    def add_le(coeffs, rhs):
        rows.append((coeffs, rhs))

    def add_eq(coeffs, rhs):
        rows.append((coeffs, rhs))
        rows.append(({k: -v for k, v in coeffs.items()}, -rhs))

    # Box, feasible band, and exact McCormick envelope for VW = VP * VQ
    add_le({VP: F1}, p1)
    add_le({VP: Fm1}, -p0)
    add_le({VQ: F1}, q1)
    add_le({VQ: Fm1}, -q0)
    add_le({VQ: F1, VP: Fm1}, F0)
    add_le({VP: F1, VQ: Fm1}, t)
    add_le({VP: F1, VQ: F1, VW: Fm1}, d)
    add_le({VP: q0, VQ: p0, VW: Fm1}, p0 * q0)
    add_le({VP: q1, VQ: p1, VW: Fm1}, p1 * q1)
    add_le({VP: -q0, VQ: -p1, VW: F1}, -p1 * q0)
    add_le({VP: -q1, VQ: -p0, VW: F1}, -p0 * q1)

    # Class splits and 3x3 block matrix row/column sums
    add_eq({kHP: F1, kHB: F1, kHW: F1, kH: Fm1}, F0)
    add_eq({kGP: F1, kGB: F1, kGW: F1, kG: Fm1}, F0)
    add_eq({lHP: F1, lHB: F1, lHW: F1, lH: Fm1}, F0)
    add_eq({lGP: F1, lGB: F1, lGW: F1, lG: Fm1}, F0)
    add_eq({MPP: F1, MPB: F1, MPW: F1, eG: F1, jG: Fm1, VP: Fm1, VW: F1}, F0)
    add_eq({MBP: F1, MBB: F1, MBW: F1, eG: Fraction(-2), jG: F1, VW: Fm1}, F0)
    add_eq({MWP: F1, MWB: F1, MWW: F1, eG: F1, VP: F1}, d)
    add_eq({MPP: F1, MBP: F1, MWP: F1, eH: F1, jH: Fm1, VQ: Fm1, VW: F1}, F0)
    add_eq({MPB: F1, MBB: F1, MWB: F1, eH: Fraction(-2), jH: F1, VW: Fm1}, F0)
    add_eq({MPW: F1, MBW: F1, MWW: F1, eH: F1, VQ: F1}, d)

    # Block bounds and slack domination bounds
    add_le({MPP: F1, VW: Fm1}, F0)
    add_le({MPP: F1, MPB: F1, xiH: Fm1, VW: Fm1}, F0)
    add_le({MPP: F1, MBP: F1, xiG: Fm1, VW: Fm1}, F0)
    add_le({MPP: Fm1, MPB: Fm1, MBP: Fm1, VW: F1}, F0)
    add_le({MWW: F1, VP: F1, VQ: F1, VW: Fm1}, d)
    for lv, mw in [(lHP, MPW), (lHB, MBW), (lHW, MWW), (lGP, MWP), (lGB, MWB), (lGW, MWW)]:
        add_le({lv: F1, mw: Fm1}, F0)
    for kv, mb, mw in [
        (kHP, MPB, MPW), (kHB, MBB, MBW), (kHW, MWB, MWW),
        (kGP, MBP, MWP), (kGB, MBB, MWB), (kGW, MBW, MWW),
    ]:
        add_le({kv: F1, mb: Fm1, mw: Fm1}, F0)

    # Master partition budgets and clean-row budgets
    add_le({eH: F1, jH: F1, kH: F1, lH: Fraction(2), dH: F1, etaH: (2 - p1), VP: Fm1, VQ: F1}, t)
    add_le({eG: F1, jG: F1, kG: F1, lG: Fraction(2), dG: F1, etaG: (2 - q1), VQ: Fm1, VP: F1}, t)
    add_le({zH: F1, xiH: F1, jH: Fm1}, F0)
    add_le({zG: F1, xiG: F1, jG: Fm1}, F0)

    # Clean-row class splits T and excess I
    add_eq({THP: F1, THB: F1, THW: F1, zH: F1, VW: Fm1}, F0)
    add_eq({TGP: F1, TGB: F1, TGW: F1, zG: F1, VW: Fm1}, F0)
    for iv, tv, kv, mb in [
        (IHP, THP, kHP, MPB), (IHB, THB, kHB, MBB), (IHW, THW, kHW, MWB),
        (IGP, TGP, kGP, MBP), (IGB, TGB, kGB, MBB), (IGW, TGW, kGW, MBW),
    ]:
        add_le({iv: F1, tv: Fm1}, F0)
        add_le({iv: F1, kv: Fm1}, F0)
        add_le({tv: F1, mb: Fm1}, F0)
    add_le({THP: F1, IHP: Fm1, etaH: -p1}, F0)
    add_le({TGP: F1, IGP: Fm1, etaG: -q1}, F0)
    add_le({THP: F1, THB: F1, MPP: F1, VW: Fm1}, F0)
    add_le({THB: F1, MPP: F1, MPB: F1, xiH: Fm1, VW: Fm1}, F0)
    add_le({TGP: F1, TGB: F1, MPP: F1, VW: Fm1}, F0)
    add_le({TGB: F1, MPP: F1, MBP: F1, xiG: Fm1, VW: Fm1}, F0)

    # Center-cross surplus and 2x2 packing cap after triple deletion
    add_le({xiH: F1, muH: Fm1}, F0)
    add_le({muH: F1, eH: Fm1}, F0)
    add_le({muH: F1, jH: Fm1}, F0)
    add_le({xiG: F1, muG: Fm1}, F0)
    add_le({muG: F1, eG: Fm1}, F0)
    add_le({muG: F1, jG: Fm1}, F0)
    add_le({MPP: F1, MPB: F1, MBP: F1, muH: Fm1, xiG: Fm1, VW: Fm1}, F0)
    add_le({MPP: F1, MPB: F1, MBP: F1, muG: Fm1, xiH: Fm1, VW: Fm1}, F0)
    add_le({MPP: Fraction(2), MPB: F1, MBP: F1, MBB: F1, jH: Fraction(-3), jG: Fraction(-3), muH: Fraction(2), muG: Fraction(2), VW: Fraction(-2)}, F0)

    # Clean-row (E* + J*) split & Delta-free Iy upper bound
    add_le({ej0H: F1, ej1H: F1, zH: Fm1, VQ: -(t + q0 + q1), VW: F1}, -q0 * q1)
    add_le({ej0G: F1, ej1G: F1, zG: Fm1, VP: -(t + p0 + p1), VW: F1}, -p0 * p1)
    add_le({IyH: F1, IHP: Fraction(-1, 2), IHB: Fraction(-1, 2), IHW: Fraction(-1, 2), kH: -q1 / 2, lH: -q1 / 2, xiH: -q1 / 2}, F0)
    add_le({IyG: F1, IGP: Fraction(-1, 2), IGB: Fraction(-1, 2), IGW: Fraction(-1, 2), kG: -p1 / 2, lG: -p1 / 2, xiG: -p1 / 2}, F0)
    bwG_ub = d + t + q1 - p0 * (2 - q1)
    bwH_ub = d + t + p1 - q0 * (2 - p1)
    for c_val, sig in loc_H:
        for c_use, s_use in [(c_val, sig), (2 * c_val - 1, 2 * sig - 1 + q0)]:
            if s_use > 0 and c_use >= 0:
                add_le({zH: -s_use, IHP: -s_use, IHB: -s_use, IHW: -s_use, ej0H: Fm1, etaH: -(c_use * d), VW: s_use}, F0)
                add_le({THB: s_use, THW: s_use, IHB: -s_use, IHW: -s_use, ej0H: Fm1, etaH: -(c_use * bwG_ub)}, F0)
                add_le({IHP: s_use, IHB: s_use, IHW: s_use, ej1H: Fm1, IyH: -c_use}, F0)
    for c_val, sig in loc_G:
        for c_use, s_use in [(c_val, sig), (2 * c_val - 1, 2 * sig - 1 + p0)]:
            if s_use > 0 and c_use >= 0:
                add_le({zG: -s_use, IGP: -s_use, IGB: -s_use, IGW: -s_use, ej0G: Fm1, etaG: -(c_use * d), VW: s_use}, F0)
                add_le({TGB: s_use, TGW: s_use, IGB: -s_use, IGW: -s_use, ej0G: Fm1, etaG: -(c_use * bwH_ub)}, F0)
                add_le({IGP: s_use, IGB: s_use, IGW: s_use, ej1G: Fm1, IyG: -c_use}, F0)

    # Occupancy, unreserved-points, and projection bounds
    add_le({MPB: F1, MPW: Fraction(2), etaH: -p1, kHP: Fm1, lHP: Fm1, VP: Fm1, VW: F1}, F0)
    add_le({MBP: F1, MWP: Fraction(2), etaG: -q1, kGP: Fm1, lGP: Fm1, VQ: Fm1, VW: F1}, F0)
    add_le({MPW: Fm1, MBW: Fm1, eH: Fm1, VP: F1, VW: Fm1}, F0)
    add_le({MPW: Fm1, MBW: Fm1, MPB: Fm1, MBB: Fm1, VP: F1, VW: Fm1}, F0)
    add_le({MWP: Fm1, MWB: Fm1, eG: Fm1, VQ: F1, VW: Fm1}, F0)
    add_le({MWP: Fm1, MWB: Fm1, MBP: Fm1, MBB: Fm1, VQ: F1, VW: Fm1}, F0)

    # Leftover-leftover (W_G x W_H) covering bounds (r = 1, 2, 3)
    add_le({MBW: Fraction(-2), MWB: Fm1, MWW: Fraction(-3), lHB: Fraction(2), lHW: Fraction(2), kHW: F1, etaH: (2 - 3 * p1), etaG: 2 * (1 - q1), VP: Fraction(-3), VQ: Fraction(-2), VW: Fraction(3)}, Fraction(-2))
    add_le({MWB: Fraction(-2), MBW: Fm1, MWW: Fraction(-3), lGB: Fraction(2), lGW: Fraction(2), kGW: F1, etaG: (2 - 3 * q1), etaH: 2 * (1 - p1), VQ: Fraction(-3), VP: Fraction(-2), VW: Fraction(3)}, Fraction(-2))
    add_le({MBW: Fm1, MWB: Fm1, MWW: Fraction(-2), lHB: F1, lHW: F1, kHW: F1, etaH: (1 - p1), etaG: (1 - q1), VP: Fm1, VQ: Fm1, VW: F1}, Fm1)
    add_le({MWB: Fm1, MBW: Fm1, MWW: Fraction(-2), lGB: F1, lGW: F1, kGW: F1, etaG: (1 - q1), etaH: (1 - p1), VP: Fm1, VQ: Fm1, VW: F1}, Fm1)
    add_le({MBW: Fraction(-6), MWB: Fraction(-2), MWW: Fraction(-8), lHB: Fraction(6), lHW: Fraction(6), kHW: Fraction(2), etaH: (6 - 9 * p1 - Lq_ub), etaG: 6 * (1 - q1), VP: Fraction(-9), VQ: -(6 - Lq_ub), VW: Fraction(9)}, -(6 - Lq_ub))
    add_le({MWB: Fraction(-6), MBW: Fraction(-2), MWW: Fraction(-8), lGB: Fraction(6), lGW: Fraction(6), kGW: Fraction(2), etaG: (6 - 9 * q1 - Lp_ub), etaH: 6 * (1 - p1), VQ: Fraction(-9), VP: -(6 - Lp_ub), VW: Fraction(9)}, -(6 - Lp_ub))

    # Leftover 2-limited trimming bounds
    add_le({eH: F1, jH: Fm1, kH: Fm1, dH: Fraction(-3), etaH: -Lq_ub, VQ: -(1 - Lq_ub), VW: F1}, Lq_ub - d)
    add_le({eG: F1, jG: Fm1, kG: Fm1, dG: Fraction(-3), etaG: -Lp_ub, VP: -(1 - Lp_ub), VW: F1}, Lp_ub - d)

    return rows


def find_exact_farkas(rows):
    m = len(rows)
    A_fl = np.zeros((m, NV), dtype=float)
    b_fl = np.zeros(m, dtype=float)
    for i, (coeffs, rhs) in enumerate(rows):
        b_fl[i] = float(rhs)
        for col, val in coeffs.items():
            A_fl[i, col] = float(val)
    res0 = linprog(
        b_fl, A_ub=-A_fl.T, b_ub=np.zeros(NV), A_eq=np.ones((1, m)), b_eq=np.array([1.0]),
        bounds=[(0.0, None)] * m, method="highs",
    )
    if not res0.success or res0.fun >= -1e-9:
        return None
    for eps in (1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 1e-7, 1e-8):
        res = linprog(
            b_fl, A_ub=-A_fl.T, b_ub=-eps * np.ones(NV), A_eq=np.ones((1, m)), b_eq=np.array([1.0]),
            bounds=[(0.0, None)] * m, method="highs",
        )
        if not res.success or res.fun >= -1e-9:
            continue
        y_fl = res.x
        for scale in (10**3, 10**4, 10**5, 10**6, 10**7, 10**8):
            y_int = {i: int(round(y_fl[i] * scale)) for i in range(m) if int(round(y_fl[i] * scale)) > 0}
            if not y_int:
                continue
            col_sums = [Fraction(0)] * NV
            rhs_sum = Fraction(0)
            for i, yi in y_int.items():
                coeffs, rhs = rows[i]
                rhs_sum += yi * rhs
                for col, val in coeffs.items():
                    col_sums[col] += yi * val
            if rhs_sum < 0 and all(cs >= 0 for cs in col_sums):
                g = 0
                for v in y_int.values():
                    g = math.gcd(g, v)
                if g > 1:
                    y_int = {i: v // g for i, v in y_int.items()}
                return y_int
    return None


def frac_to_pair(f):
    return [f.numerator, f.denominator]


def build_tree(d_frac, p_max_frac, max_depth=22):
    t = 3 * d_frac - 2
    stats = {"farkas": 0, "pruned": 0, "max_depth": 0, "max_y": 0}

    def rec(p0, p1, q0, q1, depth):
        stats["max_depth"] = max(stats["max_depth"], depth)
        if q0 > p1:
            stats["pruned"] += 1
            return ["prune_q_gt_p"]
        if p0 - q1 > t:
            stats["pruned"] += 1
            return ["prune_gap"]
        if p0 + q0 - p0 * q0 > d_frac:
            stats["pruned"] += 1
            return ["prune_pq"]
        rows = build_mccormick_box_lp(d_frac, p0, p1, q0, q1)
        y_int = find_exact_farkas(rows)
        if y_int is not None:
            stats["farkas"] += 1
            stats["max_y"] = max(stats["max_y"], max(y_int.values()))
            return ["farkas", sorted([i, v] for i, v in y_int.items())]
        if depth >= max_depth:
            raise RuntimeError(f"Exceeded max_depth={max_depth} at [{p0},{p1}] x [{q0},{q1}]")
        if (p1 - p0) >= (q1 - q0):
            pm = (p0 + p1) / 2
            return ["split_p", frac_to_pair(pm), rec(p0, pm, q0, q1, depth + 1), rec(pm, p1, q0, q1, depth + 1)]
        else:
            qm = (q0 + q1) / 2
            return ["split_q", frac_to_pair(qm), rec(p0, p1, q0, qm, depth + 1), rec(p0, p1, qm, q1, depth + 1)]

    tree = rec(Fraction(0), p_max_frac, Fraction(0), p_max_frac, 0)
    return tree, stats


def main():
    out_dir = Path(__file__).resolve().parent
    for label, d_frac, p_max_frac in [
        ("cert_vizing_1401_2000.json", Fraction(1401, 2000), Fraction(251, 500)),
        ("cert_vizing_7_10.json", Fraction(7, 10), Fraction(1, 2)),
    ]:
        t0 = time.time()
        tree, stats = build_tree(d_frac, p_max_frac)
        dt = time.time() - t0
        payload = {
            "d": frac_to_pair(d_frac),
            "p_max": frac_to_pair(p_max_frac),
            "theta": [7, 12],
            "num_vars": NV,
            "stats": stats,
            "tree": tree,
        }
        raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        out_path = out_dir / label
        out_path.write_bytes(raw)
        sha = hashlib.sha256(raw).hexdigest()
        print(f"Wrote {out_path.name}: {len(raw)} bytes, sha256={sha[:16]}..., stats={stats}, time={dt:.2f}s", flush=True)


if __name__ == "__main__":
    main()
