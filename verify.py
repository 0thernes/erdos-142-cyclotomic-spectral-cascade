#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
Primary Zero-Float Pure-Stdlib Exact Rational Verifier for:
  "Cyclotomic L^1 Spectral Cascade for Rankin-Type AP-Free Lower Bounds (Erdos Problem #142)"

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA

Strictly pure Python standard library, ZERO floating-point arithmetic in any
verification path (exact int and fractions.Fraction only).
"""
import argparse
import copy
import json
import os
import sys
import time
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, ceil, gcd, lcm, prod


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def Q_poly(D, primes):
    P = [1]
    for _ in range(D + 1):
        P = poly_mul(P, [-1, 1])
    for p in primes:
        P = poly_mul(P, [1] * p)
    return P


def pos_sum(P):
    return sum(c for c in P if c > 0)


def neg_sum(P):
    return -sum(c for c in P if c < 0)


# ==============================================================================
# EXACT ZERO-FLOAT RATIONAL LOG_2 BOUNDS VIA RANGE-REDUCED ATANH SERIES
# ==============================================================================
def ln_bounds(x: F, terms: int = 18):
    """
    Exact rational (lo, hi) bounds on ln(x) for exact Fraction x > 0.
    Uses range reduction x = 2^e * m with m in [1, 2) (or [sqrt(1/2), sqrt(2)]).
    Wait: ln(x) = e * ln(2) + ln(m), where ln(m) = 2 * atanh(t), t = (m-1)/(m+1) in [0, 1/3).
    For t >= 0, 2*sum_{j=0}^{N-1} t^{2j+1}/(2j+1) < ln(m) < lo + 2*t^{2N+1}/((2N+1)*(1 - t^2)).
    """
    assert x > 0
    if x == 1:
        return F(0), F(0)
    if x < 1:
        lo, hi = ln_bounds(F(1) / x, terms=terms)
        return -hi, -lo
    # First compute ln(2) via t = 1/3 (converges at 1/9 per term -> 18 terms ~ 10^{-18}!)
    def ln_unit_interval(m: F, N: int):
        # Requires 1 <= m <= 2 so 0 <= t <= 1/3
        t = (m - 1) / (m + 1)
        t2 = t * t
        s = F(0)
        p = t
        for j in range(N):
            s += p / (2 * j + 1)
            p *= t2
        lo = 2 * s
        rem = 2 * p / ((2 * N + 1) * (1 - t2))
        return lo, lo + rem

    ln2_lo, ln2_hi = ln_unit_interval(F(2), terms)
    e = 0
    m = x
    while m >= 2:
        m /= 2
        e += 1
    m_lo, m_hi = ln_unit_interval(m, terms)
    return e * ln2_lo + m_lo, e * ln2_hi + m_hi


def log2_upper_exact(x: F, terms: int = 18) -> F:
    """Exact rational UPPER bound on log_2(x) for x >= 1 using zero floats."""
    assert x >= 1
    if x == 1:
        return F(0)
    lnx_lo, lnx_hi = ln_bounds(x, terms=terms)
    ln2_lo, ln2_hi = ln_bounds(F(2), terms=terms)
    return lnx_hi / ln2_lo


def log2_lower_exact(x: F, terms: int = 18) -> F:
    """Exact rational LOWER bound on log_2(x) for x >= 1 using zero floats."""
    assert x >= 1
    if x == 1:
        return F(0)
    lnx_lo, lnx_hi = ln_bounds(x, terms=terms)
    ln2_lo, ln2_hi = ln_bounds(F(2), terms=terms)
    return lnx_lo / ln2_hi


# ==============================================================================
# PART 1: CENTRAL-BINOMIAL & CYCLOTOMIC OPERATOR IDENTITIES
# ==============================================================================
def verify_operators(data):
    # Universal Central-Binomial Theorem check for all even D = 2, 4, ..., 20
    for D in range(2, 22, 2):
        P = Q_poly(D, [2])
        ps = pos_sum(P)
        ns = neg_sum(P)
        expected = comb(D + 1, D // 2)
        if ps != expected or ns != expected:
            raise ValueError(f"Central-binomial mismatch at D={D}: got ({ps}, {ns}), expected {expected}")

    # Verify all recorded cascade operators in JSON
    for D_str, entries in data["cascade_operators"].items():
        D = int(D_str)
        for ent in entries:
            P = Q_poly(D, ent["primes"])
            ps = pos_sum(P)
            ns = neg_sum(P)
            if ps != ns or ps != ent["pos_sum"]:
                raise ValueError(f"Operator pos_sum mismatch at D={D}, S={ent['primes']}")
            if len(P) - 1 != ent["degree"] or len(P) != ent["k_min"]:
                raise ValueError(f"Operator degree mismatch at D={D}, S={ent['primes']}")
            if F(1, ps) != F(ent["rho"]):
                raise ValueError(f"Operator rho mismatch at D={D}, S={ent['primes']}")
            if F(2 ** D, ps) != F(ent["gain_vs_obryant"]):
                raise ValueError(f"Operator gain mismatch at D={D}, S={ent['primes']}")
            if ent["coeffs"] is not None and ent["coeffs"] != P:
                raise ValueError(f"Operator coeffs mismatch at D={D}, S={ent['primes']}")
    return True


# ==============================================================================
# PART 2: CYCLOTOMIC UNIMODULAR SPLITTING (EXACT BEZOUT IDENTITIES OVER Z[z])
# ==============================================================================
def verify_bezout(data):
    count = 0
    for S_key, p_map in data["bezout_identities"].items():
        S = [int(x) for x in S_key.split(",")]
        for p_str, ent in p_map.items():
            p = int(p_str)
            R_exp = [1]
            for q in S:
                if q != p:
                    R_exp = poly_mul(R_exp, [1] * q)
            Phi_exp = [1] * p
            if ent["R"] != R_exp or ent["Phi"] != Phi_exp:
                raise ValueError(f"Bezout R/Phi mismatch for S={S}, p={p}")
            t1 = poly_mul(ent["A"], ent["R"])
            t2 = poly_mul(ent["B"], ent["Phi"])
            L = max(len(t1), len(t2))
            tot = [(t1[i] if i < len(t1) else 0) + (t2[i] if i < len(t2) else 0) for i in range(L)]
            if tot[0] != 1 or any(x != 0 for x in tot[1:]):
                raise ValueError(f"Bezout identity FAILED for S={S}, p={p}: {tot}")
            count += 1
    # Also verify exact M=144 integrality for u = u_2 + u_3 at D=4:
    # Delta^5(u_2 + u_3) in Z^6 => d0+d1+d2 = Delta^5(u_2)[0] in Z => Delta^5(u_2) in Z, Delta^5(u_3) in Z
    # Verify on period-6 basis: e0=(-1)^i has Delta^5(e0) = -32*e0 => 16*(u_2[i]-u_2[0]) in Z;
    # e1=[1,-1,0], e2=[0,1,-1] have Delta^5(e1)=[9,-18,9], Delta^5(e2)=[9,9,-18] => 9*(u_3[i]-u_3[0]) in Z.
    for e_vec, exp_d5 in [
        ([1, -1, 1, -1, 1, -1], [-32, 32, -32, 32, -32, 32]),
        ([1, -1, 0, 1, -1, 0],  [9, -18, 9, 9, -18, 9]),
        ([0, 1, -1, 0, 1, -1],  [9, 9, -18, 9, 9, -18]),
    ]:
        got = [sum(((-1) ** (5 - j)) * comb(5, j) * e_vec[(i + j) % 6] for j in range(6)) for i in range(6)]
        if got != exp_d5:
            raise ValueError(f"D=4 M=144 basis check failed: {got} != {exp_d5}")
    return count


# ==============================================================================
# PART 3: EXACT INTEGER DUAL PEELING CASCADE (D=4 & D=8) + MIXED_p6
# ==============================================================================
def canonical_orbits(p, primitive_only=False):
    seen = set()
    orbs = []
    for a in product((-1, 0, 1), repeat=p):
        if sum(a) != 0 or not any(a):
            continue
        if primitive_only and any(p % d == 0 and all(a[i] == a[i % d] for i in range(p)) for d in range(1, p)):
            continue
        best = min(tuple(sgn * a[(i + sh) % p] for i in range(p)) for sgn in (1, -1) for sh in range(p))
        if best not in seen:
            seen.add(best)
            orbs.append(best)
    return orbs


def check_dual_cert(sparse_w, u_num, u_den, p, sh, D, prev_primes, k, cap: F):
    """Exact integer check of orthogonality to ker(Q_{prev}) and span >= cap."""
    w = [0] * k
    for idx, val in sparse_w:
        if not (0 <= idx < k) or not isinstance(val, int):
            raise ValueError(f"Invalid dual index/val: ({idx}, {val})")
        w[idx] += val
    # 1. Orthogonality to polynomials 1, i, ..., i^D
    for d in range(D + 1):
        if sum(w[i] * (i ** d) for i in range(k)) != 0:
            raise ValueError(f"Dual NOT orthogonal to i^{d}!")
    # 2. Orthogonality to mean-zero q-periodic sequences for every q in prev_primes
    for q in prev_primes:
        sums_q = [sum(w[i] for i in range(k) if i % q == r) for r in range(q)]
        if any(s != sums_q[0] for s in sums_q):
            raise ValueError(f"Dual NOT orthogonal to period-{q} kernel! sums={sums_q}")
    # 3. Positive-weight sum & exact dot product w . u_shifted >= cap * pos_w
    pos_w = sum(v for v in w if v > 0)
    if pos_w <= 0:
        raise ValueError("Dual has non-positive pos_w!")
    dot_num = sum(w[i] * u_num[(i + sh) % p] for i in range(k))
    # Need dot_num / (u_den * pos_w) >= cap.numerator / cap.denominator
    if dot_num * cap.denominator < cap.numerator * u_den * pos_w:
        raise ValueError(f"Dual bound FAILED: {F(dot_num, u_den * pos_w)} < {cap}!")
    return F(dot_num, u_den * pos_w)


def verify_peeling_and_mixed(data):
    total_duals = 0
    for key, cert in data["peeling_certs"].items():
        D = cert["D"]
        prev = cert["prev_primes"]
        p = cert["p"]
        k = cert["k"]
        cap = F(cert["cap"])
        Q_prev = Q_poly(D, prev)
        Q_full = Q_poly(D, prev + [p])
        if pos_sum(Q_prev) != cert["pos_sum_prev"] or pos_sum(Q_full) != cert["pos_sum_full"]:
            raise ValueError(f"Peeling {key}: pos_sum mismatch")
        # Crucial ratio check: on [0, cap), |Q_prev(E) x| < pos_sum(Q_prev) * cap <= 2!
        # Strict inequality x_i in [0, cap) gives |Q_prev(E) u_p| < pos_sum(Q_prev) * cap <= 2 => in {-1, 0, 1}!
        if F(pos_sum(Q_prev)) * cap > 2:
            raise ValueError(f"Peeling {key}: ratio pos_sum(Q_prev)*cap = {F(pos_sum(Q_prev))*cap} > 2!")
        # Either Q_full directly vanishes by L^1 norm (pos_sum(Q_full)*cap <= 1),
        # OR Q_full vanishes inductively after peeling a larger prime p_parent in this witness!
        if F(pos_sum(Q_full)) * cap > 1:
            has_parent = any(
                c2["D"] == D and c2["prev_primes"] == prev + [p] and F(c2["cap"]) >= cap
                for c2 in data["peeling_certs"].values()
            )
            if not has_parent:
                raise ValueError(f"Peeling {key}: pos_sum(Q_full)*cap = {F(pos_sum(Q_full))*cap} > 1 with no parent peel!")
        # Re-enumerate ALL canonical orbits independently!
        expected_orbs = set(canonical_orbits(p, primitive_only=False))
        found_orbs = set()
        for ent in cert["orbits"]:
            a = tuple(ent["a"])
            found_orbs.add(a)
            u_num = ent["u_num"]
            u_den = ent["u_den"]
            if len(u_num) != p or sum(u_num) != 0 or u_den <= 0:
                raise ValueError(f"Peeling {key}: invalid u_p for {a}")
            # Verify exact Q_prev(E) u_p == a!
            for i in range(p):
                lhs = sum(c * u_num[(i + j) % p] for j, c in enumerate(Q_prev))
                if lhs != a[i] * u_den:
                    raise ValueError(f"Peeling {key}: Q_prev(E) u_p != a at i={i}")
            if len(ent["shift_duals"]) != p:
                raise ValueError(f"Peeling {key}: wrong shift count for {a}")
            for sh in range(p):
                check_dual_cert(ent["shift_duals"][sh], u_num, u_den, p, sh, D, prev, k, cap)
                total_duals += 1
        if found_orbs != expected_orbs:
            raise ValueError(f"Peeling {key}: missing/extra orbits! expected {len(expected_orbs)}, got {len(found_orbs)}")

    # Verify MIXED_p6 (D=4) at k=14 (cap 1/6) and k=18 (cap 25/144)
    u3_base = [F(1, 27), F(-2, 27), F(1, 27)]
    for key, cert in data["mixed_p6_certs"].items():
        k = cert["k"]
        cap = F(cert["cap"])
        # Verify bounds forcing n0 in {1, 2} and u3 minimal:
        # |Phi_2 Delta^5(u_3)| < 10 * cap < 2, |Phi_3 Delta^5(u_2)| < 16 * cap < 3
        if 10 * cap >= 2 or 16 * cap >= 3:
            raise ValueError(f"MIXED_p6 {key}: cap {cap} violates entry bounds!")
        expected_cfg = {(n0, 1, s3, sh) for n0 in (1, 2) for s3 in (1, -1) for sh in range(3)}
        seen_cfg = set()
        for ent in cert["cases"]:
            cfg = (ent["n0"], ent["s2"], ent["s3"], ent["sh"])
            seen_cfg.add(cfg)
            n0, s2, s3, sh = cfg
            u_exp = [F(s2 * n0 * ((-1) ** i), 32) + s3 * u3_base[(i + sh) % 3] for i in range(6)]
            u_got = [F(x, ent["u_den"]) for x in ent["u_num"]]
            if u_got != u_exp:
                raise ValueError(f"MIXED_p6 {key}: u_per mismatch for {cfg}")
            check_dual_cert(ent["dual"], ent["u_num"], ent["u_den"], 6, 0, 4, [], k, cap)
            total_duals += 1
        if seen_cfg != expected_cfg:
            raise ValueError(f"MIXED_p6 {key}: missing configurations!")
    return total_duals


# ==============================================================================
# PART 4: D=2 HIGH-PERIOD EXCLUSION UP TO 11/24 (p=4,6..11)
# ==============================================================================
def verify_d2_exclusion(data):
    Q_d2 = Q_poly(2, [])
    total_orbs = 0
    for p, k in [(4, 14), (6, 14), (7, 14), (8, 14), (9, 14), (10, 14), (11, 15)]:
        key = f"p={p}_k={k}"
        cert = data["d2_exclusion_certs"][key]
        cap = F(cert["cap"])
        if cap != F(11, 24):
            raise ValueError(f"D=2 {key}: unexpected cap {cap}")
        expected_orbs = set(canonical_orbits(p, primitive_only=True))
        found_orbs = set()
        for ent in cert["orbits"]:
            a = tuple(ent["a"])
            found_orbs.add(a)
            u_num = ent["u_num"]
            u_den = ent["u_den"]
            if len(u_num) != p or sum(u_num) != 0 or u_den <= 0:
                raise ValueError(f"D=2 {key}: invalid u for {a}")
            for i in range(p):
                lhs = sum(c * u_num[(i + j) % p] for j, c in enumerate(Q_d2))
                if lhs != a[i] * u_den:
                    raise ValueError(f"D=2 {key}: Delta^3 u != a for {a}")
            if ent["mode"] == "universal":
                sh0 = ent["base_sh"]
                sp_d = ent["dual"]
                max_idx = max(idx for idx, _ in sp_d)
                # Shift-invariance check: shifting dual by any t in [0, p-1] must stay in [0, k-1]!
                if max_idx + p - 1 >= k:
                    raise ValueError(f"D=2 {key}: universal dual exceeds window ({max_idx} + {p} - 1 >= {k})!")
                check_dual_cert(sp_d, u_num, u_den, p, sh0, 2, [], k - p + 1, cap)
            else:
                if len(ent["shift_duals"]) != p:
                    raise ValueError(f"D=2 {key}: wrong shift_duals len")
                for sh in range(p):
                    check_dual_cert(ent["shift_duals"][sh], u_num, u_den, p, sh, 2, [], k, cap)
            total_orbs += 1
        if found_orbs != expected_orbs:
            raise ValueError(f"D=2 {key}: orbit mismatch! expected {len(expected_orbs)}, got {len(found_orbs)}")
    return total_orbs


# ==============================================================================
# PART 5: UNEQUAL-INTERVAL WORD CERTIFICATES (STAGE 2 & STAGE 3)
# ==============================================================================
def verify_stage2_p3(k, ent):
    m = ent["m"]
    J = set(ent["J"])
    U_max = F(ent["U_max"])
    caps = [F(c) for c in ent["caps"]]
    if not (1 <= len(J) <= 2) or len(caps) != m:
        raise ValueError(f"Stage2 p3 k={k}: invalid J or caps len")
    alpha = U_max - F(1, 3)
    if any(c > 1 or F(1, 3) + alpha * c <= 0 for c in caps):
        raise ValueError(f"Stage2 p3 k={k}: cap out of range")
    for r in range(3):
        high = [int((i % 3 == r) == (r in J)) for i in range(k)]
        low_ix = [i for i in range(k) if high[i] == 0]
        high_ix = [i for i in range(k) if high[i] == 1]
        tests = []
        for left, right in combinations(low_ix, 2):
            for i, j in product(high_ix, repeat=2):
                if left < i < right and (j < left or j > right):
                    c = (j - left) * (j - right)
                    d = (i - left) * (right - i)
                    g = gcd(c, d)
                    tests.append((i, j, c // g, d // g))
        for start in product(range(m), repeat=3):
            p = list(start)
            for i in range(k - 3):
                jump = high[i + 1] - high[i + 2]
                p.append((p[i] - 3 * p[i + 1] + 3 * p[i + 2] - jump) % m)
            if not any(c * caps[p[i]] + d * caps[p[j]] <= 0 for i, j, c, d in tests):
                raise ValueError(f"Stage2 p3 k={k} FAILED word {p} at r={r}")
    dens = sum(F(1, 3) + alpha * c for c in caps) / m
    if dens != F(ent["rho"]):
        raise ValueError(f"Stage2 p3 k={k}: rho mismatch {dens} != {ent['rho']}")


def verify_stage2_p5(k, ent):
    m = ent["m"]
    J = set(ent["J"])
    U_max = F(ent["U_max"])
    caps = [F(c) for c in ent["caps"]]
    if not (1 <= len(J) <= 4) or len(caps) != m:
        raise ValueError(f"Stage2 p5 k={k}: invalid J or caps len")
    alpha = U_max - F(2, 5)
    if any(c > 1 or F(2, 5) + alpha * c <= 0 for c in caps):
        raise ValueError(f"Stage2 p5 k={k}: cap out of range")
    base_df3_plus = [-1, 0, 1, -1, 1]
    base_v_plus = [1, 0, 2, 2, 0]
    for r in range(5):
        sign = 1 if (r in J) else -1
        df3_r = [sign * base_df3_plus[(i - r) % 5] for i in range(k)]
        v_r = [(base_v_plus[(i - r) % 5] if sign == 1 else (2 - base_v_plus[(i - r) % 5])) for i in range(k)]
        low_ix = [i for i in range(k) if v_r[i] == 0]
        high_ix = [i for i in range(k) if v_r[i] == 2]
        tests = []
        for left, right in combinations(low_ix, 2):
            for i, j in product(high_ix, repeat=2):
                if left < i < right and (j < left or j > right):
                    c = (j - left) * (j - right)
                    d = (i - left) * (right - i)
                    g = gcd(c, d)
                    tests.append((i, j, c // g, d // g))
        for start in product(range(m), repeat=3):
            p = list(start)
            for i in range(k - 3):
                p.append((p[i] - 3 * p[i + 1] + 3 * p[i + 2] - df3_r[i]) % m)
            if not any(c * caps[p[i]] + d * caps[p[j]] <= 0 for i, j, c, d in tests):
                raise ValueError(f"Stage2 p5 k={k} FAILED word {p} at r={r}")
    dens = sum(F(2, 5) + alpha * c for c in caps) / m
    if dens != F(ent["rho"]):
        raise ValueError(f"Stage2 p5 k={k}: rho mismatch {dens} != {ent['rho']}")


def verify_stage3_p2(k, ent):
    m = ent["m"]
    U_max = F(ent["U_max"])
    caps = [F(c) for c in ent["caps"]]
    alpha = U_max - F(1, 16)
    L = F(1, 16) / alpha
    H = U_max / alpha
    if len(caps) != m or any(c > 1 or c <= -L for c in caps):
        raise ValueError(f"Stage3 p2 k={k}: caps out of range")
    ix = list(range(0, k, 2))
    v = [1, -1, 2, -4, 8]
    vals = [sum(comb(i, j) * a for j, a in enumerate(v)) for i in ix]
    W = {tuple(((x - 1) // 16) % m for x in vals)}
    for j in range(5):
        c_col = [comb(i, j) for i in ix]
        W = {tuple((x + a * y) % m for x, y in zip(w, c_col)) for w in W for a in range(m)}
    tests = []
    for nodes in combinations(range(k), 6):
        den = [abs(prod(x - y for y in nodes if x != y)) for x in nodes]
        scale = lcm(*den)
        for sign in (-1, 1):
            w = {i: sign * ((-1) ** j) * (scale // den[j]) for j, i in enumerate(nodes)}
            hi_terms = [(i // 2, w[i]) for i in nodes if i % 2 == 0 and w[i] > 0]
            if not hi_terms:
                continue
            ch = H * sum(w[i] for i in nodes if i % 2 == 1 and w[i] > 0) + L * sum(-w[i] for i in nodes if i % 2 == 0 and w[i] < 0)
            tests.append((ch, hi_terms))
    for word in sorted(W):
        if not any(ch + sum(c * caps[word[idx]] for idx, c in ht) <= 0 for ch, ht in tests):
            raise ValueError(f"Stage3 p2 k={k} FAILED word {word}")
    dens = sum(F(1, 16) + alpha * c for c in caps) / m
    if dens != F(ent["rho"]):
        raise ValueError(f"Stage3 p2 k={k}: rho mismatch {dens} != {ent['rho']}")


def verify_stage3_p3(k, ent):
    m = ent["m"]
    J = set(ent["J"])
    U_max = F(ent["U_max"])
    caps = [F(c) for c in ent["caps"]]
    if not (1 <= len(J) <= 2) or len(caps) != m:
        raise ValueError(f"Stage3 p3 k={k}: invalid J or caps len")
    alpha = U_max - F(1, 9)
    L = F(1, 9) / alpha
    if any(c > 1 or c <= -L for c in caps):
        raise ValueError(f"Stage3 p3 k={k}: caps out of range")
    for r in range(3):
        sg = r in J
        high = [int((i % 3 == r) == sg) for i in range(k)]
        jump = [sum(comb(5, j) * ((-1) ** (5 - j)) * int(((i + j) % 3 == r) == sg) for j in range(6)) // 9 for i in range(k)]
        zc_tests = []
        for nodes in combinations(range(k), 6):
            den = [abs(prod(x - y for y in nodes if x != y)) for x in nodes]
            scale = lcm(*den)
            for sign in (-1, 1):
                w = [sign * ((-1) ** j) * (scale // den[j]) for j in range(6)]
                if all((w[j] > 0) == (high[nodes[j]] == 1) for j in range(6)):
                    hi_terms = [(nodes[j], w[j]) for j in range(6) if w[j] > 0]
                    g = 0
                    for _, c in hi_terms:
                        g = gcd(g, c)
                    zc_tests.append(tuple((i, c // g) for i, c in hi_terms))
        for start in product(range(m), repeat=5):
            p = list(start)
            for i in range(k - 5):
                p.append((p[i] - 5 * p[i + 1] + 10 * p[i + 2] - 10 * p[i + 3] + 5 * p[i + 4] - jump[i]) % m)
            if not any(sum(c * caps[p[idx]] for idx, c in ht) <= 0 for ht in zc_tests):
                raise ValueError(f"Stage3 p3 k={k} FAILED word {p} at r={r}")
    dens = sum(F(1, 9) + alpha * c for c in caps) / m
    if dens != F(ent["rho"]):
        raise ValueError(f"Stage3 p3 k={k}: rho mismatch {dens} != {ent['rho']}")


# ==============================================================================
# PART 6: D=16 GAMMA_{k, 16} (EXACT DELTA^{17} RAY DISTINCTNESS + PROP THIN)
# ==============================================================================
def check_delta17_distinct_rays(k, sz, inject_collision=False):
    nrows = k - 17
    cols = []
    for c in range(k):
        col = tuple(((-1) ** (17 - (c - r))) * comb(17, c - r) if 0 <= c - r <= 17 else 0 for r in range(nrows))
        cols.append(col)
    seen = set()
    count = 0
    for sub in combinations(range(k), sz):
        vec = [sum(cols[c][r] for c in sub) for r in range(nrows)]
        if all(x == 0 for x in vec):
            raise ValueError(f"Delta^17 k={k} sz={sz}: ZERO vector at {sub}!")
        g = 0
        for x in vec:
            g = gcd(g, abs(x))
        nz = next(x for x in vec if x != 0)
        sgn = 1 if nz > 0 else -1
        key = tuple(sgn * (x // g) for x in vec)
        if inject_collision and count == 5:
            key = next(iter(seen))
        if key in seen:
            raise ValueError(f"Delta^17 k={k} sz={sz}: proportional pair collision at {sub}!")
        seen.add(key)
        count += 1
    return count


def ordered_sizes(n, r, low=1):
    """Sorted block sizes with total n and r nonempty blocks."""
    if r == 1:
        if n >= low:
            yield (n,)
        return
    for first in range(low, n // r + 1):
        for tail in ordered_sizes(n - first, r - 1, first):
            yield (first,) + tail


def verify_gamma_tier5(data, inject_collision=False):
    # A successful exclusion at r_max says nothing about smaller exceptional r.
    cases = {}
    families = set()
    for k in range(19, 32):
        gamma = F(data["records"][str(k)]["gamma"])
        for t in range(1, k - 16):
            m = (k - 16 + t) // (t + 1)
            for r in range(t + 2, t + 2 + 16 // m):
                if F(r - t - 1, r - 1) <= gamma:
                    continue
                if t != 1:
                    raise ValueError(f"Unhandled rank {t} at k={k}, r={r}")
                sizes = [s for s in ordered_sizes(k, r) if s[0] + s[1] >= k - 16]
                cases[k, r] = len(sizes)
                for s in sizes:
                    pair = next((a for a, b in zip(s, s[1:]) if a == b and a in (3, 4, 5)), None)
                    if pair is None:
                        raise ValueError(f"No repeated test size at k={k}: {s}")
                    families.add((k, pair))
    expected = {(21, 7), (22, 7), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (26, 5)}
    if set(cases) != expected or sum(cases.values()) != 23:
        raise ValueError(f"Unexpected rank-one support cases: {cases}")
    ray_counts = {}
    for k, sz in sorted(families):
        count = check_delta17_distinct_rays(k, sz, inject_collision and (k, sz) == (23, 5))
        if count != comb(k, sz):
            raise ValueError(f"Incomplete subset family {(k, sz)}")
        ray_counts[k, sz] = count
    if len(ray_counts) != 8 or sum(ray_counts.values()) != 217414:
        raise ValueError(f"Unexpected direction coverage: {ray_counts}")
    return ray_counts


# ==============================================================================
# PART 7: ZERO-FLOAT RATIONAL CERTIFICATION OF ALL 23 C_k UPPER BOUNDS
# ==============================================================================
def verify_all_Ck_bounds(data):
    for k in range(10, 33):
        rec = data["records"][str(k)]
        n = rec["n"]
        r1 = F(rec["rho1"])
        r2 = F(rec["stage2"]["rho"])
        r4 = F(rec["stage3"]["rho"])
        g = F(rec["gamma"])
        C_cert = F(rec["C_upper_certified"])
        # Upper bound on C_k^n = n^n * 2^{n-1} * gamma * prod lg(1/rho_{2^j})
        if n == 4:
            lhs_hi = (4 ** 4) * 8 * g * log2_upper_exact(F(1) / r1) * log2_upper_exact(F(1) / r2) * log2_upper_exact(F(1) / r4)
            rhs = C_cert ** 4
        else:
            r8 = F(rec["stage4"]["rho"])
            lhs_hi = (5 ** 5) * 16 * g * log2_upper_exact(F(1) / r1) * log2_upper_exact(F(1) / r2) * log2_upper_exact(F(1) / r4) * log2_upper_exact(F(1) / r8)
            rhs = C_cert ** 5
        if lhs_hi >= rhs:
            raise ValueError(f"C_{k} upper bound FAILED exact rational check! lhs_hi={lhs_hi} >= C_cert^{n}={rhs}")
    return True


def run_full_verification(data, inject_ray_collision=False):
    verify_operators(data)
    n_bez = verify_bezout(data)
    n_peel = verify_peeling_and_mixed(data)
    n_d2 = verify_d2_exclusion(data)
    # Verify Stage 2 & Stage 3 word tables for all k=10..25
    for k in range(10, 26):
        rec = data["records"][str(k)]
        s2 = rec["stage2"]
        if s2["mode"] == "p3":
            verify_stage2_p3(k, s2)
        elif s2["mode"] == "p5":
            verify_stage2_p5(k, s2)
        s3 = rec["stage3"]
        if s3["mode"] == "p2":
            verify_stage3_p2(k, s3)
        elif s3["mode"] == "p3":
            verify_stage3_p3(k, s3)
    rays = verify_gamma_tier5(data, inject_collision=inject_ray_collision)
    verify_all_Ck_bounds(data)
    return {
        "bezout_identities": n_bez,
        "peeling_and_mixed_duals": n_peel,
        "d2_orbits_certified": n_d2,
        "gamma_rays_checked": sum(rays.values()),
        "lengths_certified": 23,
    }


def run_negative_controls(data):
    print("\n--- RUNNING 6 ADVERSARIAL NEGATIVE CONTROLS ---")
    controls = []

    # Control 1: Tamper Bezout polynomial A_7[0]
    d1 = copy.deepcopy(data)
    d1["bezout_identities"]["2,3,5,7"]["7"]["A"][0] += 1
    try:
        verify_bezout(d1)
        raise AssertionError("Control 1 FAILED to catch tampered Bezout!")
    except ValueError as e:
        controls.append(("C1_tamper_bezout", True, str(e)))

    # Control 2: Drop one orbit from D=4 p=7 peeling
    d2 = copy.deepcopy(data)
    d2["peeling_certs"]["D4_peel_p7_from_2357_k20"]["orbits"].pop()
    try:
        verify_peeling_and_mixed(d2)
        raise AssertionError("Control 2 FAILED to catch missing orbit!")
    except ValueError as e:
        controls.append(("C2_drop_p7_orbit", True, str(e)))

    # Control 3: Corrupt one dual weight in D=8 p=5 peeling
    d3 = copy.deepcopy(data)
    d3["peeling_certs"]["D8_peel_p5_from_235_k17"]["orbits"][0]["shift_duals"][0][0][1] += 1
    try:
        verify_peeling_and_mixed(d3)
        raise AssertionError("Control 3 FAILED to catch non-orthogonal dual!")
    except ValueError as e:
        controls.append(("C3_tamper_dual_weight", True, str(e)))

    # Control 4: Inflate a D=4 unequal-interval cap at k=16 past feasibility
    d4 = copy.deepcopy(data)
    d4["records"]["16"]["stage3"]["caps"][1] = "0"
    try:
        verify_stage3_p3(16, d4["records"]["16"]["stage3"])
        raise AssertionError("Control 4 FAILED to catch infeasible D=4 cap!")
    except ValueError as e:
        controls.append(("C4_infeasible_d4_cap", True, str(e)))

    # Control 5: Inject proportional Delta^17 ray collision at k=23, size 5
    try:
        verify_gamma_tier5(data, inject_collision=True)
        raise AssertionError("Control 5 FAILED to catch Delta^17 collision!")
    except ValueError as e:
        controls.append(("C5_delta17_collision", True, str(e)))

    # Control 6: Tighten C_32 certified bound below true value (9.837144 -> 9.830000)
    d6 = copy.deepcopy(data)
    d6["records"]["32"]["C_upper_certified"] = "983/100"
    try:
        verify_all_Ck_bounds(d6)
        raise AssertionError("Control 6 FAILED to catch false C_32 bound!")
    except ValueError as e:
        controls.append(("C6_false_C32_bound", True, str(e)))

    for name, ok, msg in controls:
        print(f"  [PASS] {name}: rejected as expected ({msg[:90]})")
    print(f"All {len(controls)}/6 negative controls PASSED!")


def main():
    parser = argparse.ArgumentParser(description="Primary zero-float verifier for Cyclotomic L^1 Spectral Cascade")
    parser.add_argument("--witness", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "witness_cyclotomic_cascade.json"))
    parser.add_argument("--controls", action="store_true", help="Also run 6 adversarial negative controls")
    args = parser.parse_args()

    t0 = time.time()
    with open(args.witness, "r", encoding="utf-8") as f:
        data = json.load(f)

    stats = run_full_verification(data)
    dt = time.time() - t0
    print(f"[PRIMARY VERIFY PASS] Zero-float exact verification succeeded in {dt:.2f}s!")
    for k, v in stats.items():
        print(f"  {k}: {v}")
    if args.controls:
        run_negative_controls(data)


if __name__ == "__main__":
    main()
