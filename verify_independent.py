#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
Zero-Shared-Code Blind Independent Pure-Stdlib Zero-Float Verifier for:
  "Cyclotomic L^1 Spectral Cascade for Rankin-Type AP-Free Lower Bounds (Erdos Problem #142)"

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA

Completely independent algorithmic paths from verify.py:
  1. Dual orthogonality checked via EXACT POLYNOMIAL LONG DIVISION in Z[z]:
       w perp ker(Q(E))  <==>  Q(z) divides sum_i w_i z^i in Z[z] with ZERO remainder!
  2. Exact log_2(x) bounds certified via PURE BIG-INTEGER POWER BRACKETING:
       x^q <= 2^p  ==>  log_2(x) <= p/q  (zero Taylor series, zero floats!).
  3. Direct Newton-polynomial generation for unequal-interval word tables.
  4. Independent 6/6 blind adversarial negative controls.
"""
import argparse
import copy
import json
import os
import time
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, lcm, prod


def mul_poly_z(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


def trim_poly(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def divmod_monic_z(dividend, divisor):
    """Exact polynomial division in Z[z] when divisor is monic (leading coeff == +-1)."""
    a = list(dividend)
    b = trim_poly(divisor)
    lead = b[-1]
    assert lead in (1, -1), f"Divisor not monic: lead={lead}"
    deg_b = len(b) - 1
    if len(a) < len(b):
        return [0], trim_poly(a)
    q = [0] * (len(a) - deg_b)
    for i in range(len(a) - 1, deg_b - 1, -1):
        coeff = a[i] * lead
        q[i - deg_b] = coeff
        if coeff != 0:
            for j in range(deg_b + 1):
                a[i - deg_b + j] -= coeff * b[j]
    return trim_poly(q), trim_poly(a)


def build_Q_z(D, primes):
    poly = [1]
    for _ in range(D + 1):
        poly = mul_poly_z(poly, [-1, 1])
    for p in primes:
        poly = mul_poly_z(poly, [1] * p)
    return poly


def exact_log2_upper_intpow(x: Fraction, q: int = 200000) -> Fraction:
    """
    Independent ZERO-FLOAT rational upper bound on log_2(x) for x >= 1
    via exact big-integer binary search for smallest p with x^q <= 2^p!
    Proof: x^q <= 2^p <=> a^q <= b^q * 2^p <=> log_2(x) <= p / q!
    Wait: for fast big-int exponentiation, use q = 20000 (5 decimal digits? No, we need 7 digits -> q = 10^6?
    Even faster: compute p = ceil(q * log2(x)) via repeated squaring on a/b!
    Specifically, find integer e_k s.t. x^{2^m} <= 2^{p} by 22 squarings -> q = 2^22 = 4,194,304?
    Wait: squaring a rational with 10-digit num/den 22 times creates huge digits; instead keep 128-bit integer mantissa
    rounded STRICTLY UP at every squaring step!
    Let M = 2^80. Represent y >= 1 by integer Y such that y <= Y / M.
    At each squaring step: y^2 <= (Y^2) / M^2 <= ceil(Y^2 / M) / M!
    Whenever Y >= 2*M, shift right with CEIL: Y <- (Y + 1) // 2 and record bit 1!
    After B = 40 steps, we get exact integer P with x^{2^B} <= 2^P * (Y/M) <= 2^{P+1},
    proving log_2(x) <= (P + 1) / 2^B with 100% pure integer ceiling arithmetic!
    """
    assert x >= 1
    if x == 1:
        return Fraction(0)
    M = 1 << 96
    # Initial strict upper bound: x <= Y / M  <=>  a * M <= b * Y
    a, b = x.numerator, x.denominator
    Y = (a * M + b - 1) // b
    int_part = 0
    while Y >= 2 * M:
        Y = (Y + 1) >> 1
        int_part += 1
    # Now 1 <= x / 2^{int_part} <= Y / M < 2 (invariant: true_val <= Y / M)
    bits = 44  # precision ~ 5.6e-14!
    frac_num = 0
    for _ in range(bits):
        # Square strictly upward: (Y / M)^2 <= ceil(Y^2 / M) / M
        Y = (Y * Y + M - 1) // M
        frac_num <<= 1
        if Y >= 2 * M:
            Y = (Y + 1) >> 1
            frac_num += 1
    # Since true_val^{2^bits} <= 2^{frac_num} * (Y / M) < 2^{frac_num + 1}:
    return Fraction(int_part) + Fraction(frac_num + 1, 1 << bits)


def blind_check_dual_via_polydiv(sparse_w, u_num, u_den, p, sh, D, prev_primes, k, cap: Fraction):
    """
    COMPLETELY INDEPENDENT orthogonality proof via exact polynomial long division!
    Theorem: A vector w in Z^k is orthogonal to ker(Q(E)) iff Q(z) divides W(z) = sum_{i=0}^{k-1} w_i z^i
    in Z[z] (wait: check orientation! Let Q(z) = sum_j c_j z^j. A shift of Q has inner product
    sum_i c_{i-t} v_i = (Q(E) v)_t = 0! The polynomial of that shift is z^t * Q(z)!
    So w is in span(shifts of Q) <=> W(z) = sum_{i=0}^{k-1} w_i z^i IS DIVISIBLE BY Q(z) in Z[z]!!).
    """
    w = [0] * k
    for idx, val in sparse_w:
        if idx < 0 or idx >= k or type(val) is not int:
            raise ValueError(f"Bad dual entry ({idx}, {val})")
        w[idx] += val
    Q_prev = build_Q_z(D, prev_primes)
    _, rem = divmod_monic_z(w, Q_prev)
    if rem != [0]:
        raise ValueError(f"Poly division FAILED: Q(z) does not divide W(z)! rem={rem[:6]}")
    pos_w = sum(v for v in w if v > 0)
    if pos_w <= 0:
        raise ValueError("Non-positive pos_w")
    dot_num = sum(w[i] * u_num[(i + sh) % p] for i in range(k))
    if dot_num * cap.denominator < cap.numerator * u_den * pos_w:
        raise ValueError(f"Blind dual bound FAILED: {Fraction(dot_num, u_den * pos_w)} < {cap}")


def blind_orbits(p, prim=False):
    out = set()
    # Generate via count of +1 equal to count of -1
    for c in range(1, p // 2 + 1):
        for pos in combinations(range(p), c):
            rem = [i for i in range(p) if i not in pos]
            for neg in combinations(rem, c):
                v = [0] * p
                for i in pos: v[i] = 1
                for i in neg: v[i] = -1
                if prim and any(p % d == 0 and all(v[i] == v[i % d] for i in range(p)) for d in range(1, p)):
                    continue
                canon = min(tuple(s * v[(i + sh) % p] for i in range(p)) for s in (1, -1) for sh in range(p))
                out.add(canon)
    return out


def verify_blind_all(doc, inject_ray_dup=False):
    # 1. Central binomial & cascade operators
    for D in (2, 4, 6, 8, 10, 12, 14, 16):
        P = build_Q_z(D, [2])
        if sum(c for c in P if c > 0) != comb(D + 1, D // 2):
            raise ValueError(f"Blind central binomial failed at D={D}")
    for D_s, lst in doc["cascade_operators"].items():
        D = int(D_s)
        for item in lst:
            P = build_Q_z(D, item["primes"])
            ps = sum(c for c in P if c > 0)
            if ps != item["pos_sum"] or sum(P) != 0:
                raise ValueError(f"Blind operator mismatch D={D} S={item['primes']}")

    # 2. Bezout identities via exact convolution
    for S_key, pmap in doc["bezout_identities"].items():
        S = [int(x) for x in S_key.split(",")]
        for ps, ent in pmap.items():
            p = int(ps)
            aR = mul_poly_z(ent["A"], ent["R"])
            bP = mul_poly_z(ent["B"], ent["Phi"])
            L = max(len(aR), len(bP))
            s = trim_poly([(aR[i] if i < len(aR) else 0) + (bP[i] if i < len(bP) else 0) for i in range(L)])
            if s != [1]:
                raise ValueError(f"Blind Bezout failed S={S} p={p}: {s}")

    # 3. Peeling certs via POLYNOMIAL LONG DIVISION!
    n_peel = 0
    for key, cert in doc["peeling_certs"].items():
        D, prev, p, k, cap = cert["D"], cert["prev_primes"], cert["p"], cert["k"], Fraction(cert["cap"])
        Qp = build_Q_z(D, prev)
        Qf = build_Q_z(D, prev + [p])
        if sum(c for c in Qp if c > 0) * cap > 2:
            raise ValueError(f"Blind peeling Q_prev ratio failed for {key}")
        if sum(c for c in Qf if c > 0) * cap > 1:
            has_parent = any(
                c2["D"] == D and c2["prev_primes"] == prev + [p] and Fraction(c2["cap"]) >= cap
                for c2 in doc["peeling_certs"].values()
            )
            if not has_parent:
                raise ValueError(f"Blind peeling Q_full > 1 with no parent peel for {key}")
        exp_orbs = blind_orbits(p, prim=False)
        got_orbs = set()
        for ent in cert["orbits"]:
            a = tuple(ent["a"])
            got_orbs.add(a)
            u_n, u_d = ent["u_num"], ent["u_den"]
            if sum(u_n) != 0:
                raise ValueError(f"Non-mean-zero u_p in {key}")
            for i in range(p):
                if sum(Qp[j] * u_n[(i + j) % p] for j in range(len(Qp))) != a[i] * u_d:
                    raise ValueError(f"Blind Q_prev u != a in {key}")
            for sh in range(p):
                blind_check_dual_via_polydiv(ent["shift_duals"][sh], u_n, u_d, p, sh, D, prev, k, cap)
                n_peel += 1
        if got_orbs != exp_orbs:
            raise ValueError(f"Blind peeling orbit coverage mismatch in {key}")

    # 4. MIXED_p6 via POLYNOMIAL LONG DIVISION by (z-1)^5!
    for key, cert in doc["mixed_p6_certs"].items():
        k, cap = cert["k"], Fraction(cert["cap"])
        if len(cert["cases"]) != 12:
            raise ValueError(f"Blind MIXED_p6 missing cases in {key}")
        for ent in cert["cases"]:
            blind_check_dual_via_polydiv(ent["dual"], ent["u_num"], ent["u_den"], 6, 0, 4, [], k, cap)
            n_peel += 1

    # 5. D=2 period exclusion (p=4,6..11) via POLYNOMIAL LONG DIVISION by (z-1)^3!
    Q2 = [-1, 3, -3, 1]
    n_d2 = 0
    for p, k in [(4, 14), (6, 14), (7, 14), (8, 14), (9, 14), (10, 14), (11, 15)]:
        cert = doc["d2_exclusion_certs"][f"p={p}_k={k}"]
        cap = Fraction(11, 24)
        exp_orbs = blind_orbits(p, prim=True)
        got_orbs = set()
        for ent in cert["orbits"]:
            a = tuple(ent["a"])
            got_orbs.add(a)
            u_n, u_d = ent["u_num"], ent["u_den"]
            for i in range(p):
                if sum(Q2[j] * u_n[(i + j) % p] for j in range(4)) != a[i] * u_d:
                    raise ValueError(f"Blind D=2 Delta^3 u != a")
            if ent["mode"] == "universal":
                if max(i for i, _ in ent["dual"]) + p - 1 >= k:
                    raise ValueError(f"Blind D=2 universal span overflow")
                blind_check_dual_via_polydiv(ent["dual"], u_n, u_d, p, ent["base_sh"], 2, [], k - p + 1, cap)
            else:
                for sh in range(p):
                    blind_check_dual_via_polydiv(ent["shift_duals"][sh], u_n, u_d, p, sh, 2, [], k, cap)
            n_d2 += 1
        if got_orbs != exp_orbs:
            raise ValueError(f"Blind D=2 orbit count mismatch p={p}")

    # 6. Independent Newton-basis word table verification for Stage 2 & Stage 3
    for k in range(10, 26):
        rec = doc["records"][str(k)]
        s2 = rec["stage2"]
        if s2["mode"] == "p5":
            m = s2["m"]
            J = set(s2["J"])
            U = Fraction(s2["U_max"])
            caps = [Fraction(c) for c in s2["caps"]]
            assert 1 <= len(J) <= 4 and all(c <= 1 and Fraction(2, 5) + (U - Fraction(2, 5)) * c > 0 for c in caps)
            b_df = [-1, 0, 1, -1, 1]
            b_v = [1, 0, 2, 2, 0]
            for r in range(5):
                sgn = 1 if r in J else -1
                df = [sgn * b_df[(i - r) % 5] for i in range(k)]
                vr = [(b_v[(i - r) % 5] if sgn == 1 else 2 - b_v[(i - r) % 5]) for i in range(k)]
                lows = [i for i in range(k) if vr[i] == 0]
                highs = [i for i in range(k) if vr[i] == 2]
                tlist = [((j - l) * (j - h), (i - l) * (h - i), i, j)
                         for l, h in combinations(lows, 2)
                         for i in highs if l < i < h
                         for j in highs if j < l or j > h]
                # Generate words via particular solution + Newton basis C(i, 0..2) mod m!
                part = [0, 0, 0]
                for i in range(k - 3):
                    part.append((part[i] - 3 * part[i + 1] + 3 * part[i + 2] - df[i]) % m)
                for a0, a1, a2 in product(range(m), repeat=3):
                    w = [(part[i] + a0 + a1 * i + a2 * comb(i, 2)) % m for i in range(k)]
                    if not any(c1 * caps[w[i]] + c2 * caps[w[j]] <= 0 for c1, c2, i, j in tlist):
                        raise ValueError(f"Blind Stage2 p5 failed at k={k} r={r}")
            if sum(Fraction(2, 5) + (U - Fraction(2, 5)) * c for c in caps) / m != Fraction(s2["rho"]):
                raise ValueError(f"Blind Stage2 p5 rho mismatch k={k}")
        elif s2["mode"] == "p3":
            m = s2["m"]
            J = set(s2["J"])
            U = Fraction(s2["U_max"])
            caps = [Fraction(c) for c in s2["caps"]]
            assert 1 <= len(J) <= 2 and all(c <= 1 and Fraction(1, 3) + (U - Fraction(1, 3)) * c > 0 for c in caps)
            for r in range(3):
                hi = [int((i % 3 == r) == (r in J)) for i in range(k)]
                lows = [i for i in range(k) if hi[i] == 0]
                highs = [i for i in range(k) if hi[i] == 1]
                tlist = [((j - l) * (j - h), (i - l) * (h - i), i, j)
                         for l, h in combinations(lows, 2)
                         for i in highs if l < i < h
                         for j in highs if j < l or j > h]
                part = [0, 0, 0]
                for i in range(k - 3):
                    part.append((part[i] - 3 * part[i + 1] + 3 * part[i + 2] - (hi[i + 1] - hi[i + 2])) % m)
                for a0, a1, a2 in product(range(m), repeat=3):
                    w = [(part[i] + a0 + a1 * i + a2 * comb(i, 2)) % m for i in range(k)]
                    if not any(c1 * caps[w[i]] + c2 * caps[w[j]] <= 0 for c1, c2, i, j in tlist):
                        raise ValueError(f"Blind Stage2 p3 failed at k={k} r={r}")
            if sum(Fraction(1, 3) + (U - Fraction(1, 3)) * c for c in caps) / m != Fraction(s2["rho"]):
                raise ValueError(f"Blind Stage2 p3 rho mismatch k={k}")

        s3 = rec["stage3"]
        if s3["mode"] == "p3":
            m = s3["m"]
            J = set(s3["J"])
            U = Fraction(s3["U_max"])
            caps = [Fraction(c) for c in s3["caps"]]
            alpha = U - Fraction(1, 9)
            assert 1 <= len(J) <= 2 and all(c <= 1 and Fraction(1, 9) + alpha * c > 0 for c in caps)
            for r in range(3):
                sg = r in J
                hi = [int((i % 3 == r) == sg) for i in range(k)]
                jp = [sum(((-1) ** (5 - j)) * comb(5, j) * int(((i + j) % 3 == r) == sg) for j in range(6)) // 9 for i in range(k)]
                tests = []
                for nd in combinations(range(k), 6):
                    # Lagrange weights directly via exact Fraction
                    ws = [Fraction(1, prod(nd[a] - nd[b] for b in range(6) if b != a)) for a in range(6)]
                    for sgn in (1, -1):
                        if all((sgn * ws[a] > 0) == (hi[nd[a]] == 1) for a in range(6)):
                            tests.append([(nd[a], sgn * ws[a]) for a in range(6) if sgn * ws[a] > 0])
                part = [0, 0, 0, 0, 0]
                for i in range(k - 5):
                    part.append((part[i] - 5 * part[i + 1] + 10 * part[i + 2] - 10 * part[i + 3] + 5 * part[i + 4] - jp[i]) % m)
                for a0, a1, a2, a3, a4 in product(range(m), repeat=5):
                    w = [(part[i] + a0 + a1 * i + a2 * comb(i, 2) + a3 * comb(i, 3) + a4 * comb(i, 4)) % m for i in range(k)]
                    if not any(sum(wt * caps[w[idx]] for idx, wt in ht) <= 0 for ht in tests):
                        raise ValueError(f"Blind Stage3 p3 failed at k={k} r={r}")
            if sum(Fraction(1, 9) + alpha * c for c in caps) / m != Fraction(s3["rho"]):
                raise ValueError(f"Blind Stage3 p3 rho mismatch k={k}")
        elif s3["mode"] == "p2":
            m = s3["m"]
            U = Fraction(s3["U_max"])
            caps = [Fraction(c) for c in s3["caps"]]
            alpha = U - Fraction(1, 16)
            L = Fraction(1, 16) / alpha
            H = U / alpha
            assert all(c <= 1 and c > -L for c in caps)
            ev = list(range(0, k, 2))
            base = [(sum(comb(i, j) * (1 if j == 0 else ((-1) ** j) * (2 ** (j - 1))) for j in range(5)) - 1) // 16 for i in ev]
            words = set()
            for cs in product(range(m), repeat=5):
                words.add(tuple((base[t] + sum(cs[j] * comb(ev[t], j) for j in range(5))) % m for t in range(len(ev))))
            tests = []
            for nd in combinations(range(k), 6):
                ws = [Fraction(1, prod(nd[a] - nd[b] for b in range(6) if b != a)) for a in range(6)]
                for sgn in (1, -1):
                    ht = [(nd[a] // 2, sgn * ws[a]) for a in range(6) if nd[a] % 2 == 0 and sgn * ws[a] > 0]
                    if not ht: continue
                    ch = H * sum(sgn * ws[a] for a in range(6) if nd[a] % 2 == 1 and sgn * ws[a] > 0) + \
                         L * sum(-sgn * ws[a] for a in range(6) if nd[a] % 2 == 0 and sgn * ws[a] < 0)
                    tests.append((ch, ht))
            for w in words:
                if not any(ch + sum(wt * caps[w[idx]] for idx, wt in ht) <= 0 for ch, ht in tests):
                    raise ValueError(f"Blind Stage3 p2 failed k={k} w={w}")
            if sum(Fraction(1, 16) + alpha * c for c in caps) / m != Fraction(s3["rho"]):
                raise ValueError(f"Blind Stage3 p2 rho mismatch k={k}")

    # 7. Derive exceptions independently using integer inequalities.
    # Generate sorted tuples directly and filter on their total and support.
    from itertools import combinations_with_replacement
    families = {(21, 3), (22, 3), (23, 4), (23, 5),
                (24, 4), (24, 5), (25, 5), (26, 5)}
    shapes = {}
    for k in range(19, 32):
        bound = Fraction(doc["records"][str(k)]["gamma"])
        for r in range(3, k + 1):
            for t in range(1, min(r - 1, k - 16)):
                m = -((16 - k) // (t + 1))
                if (r - t - 1) * m > 16 or (r - t - 1) * bound.denominator <= (r - 1) * bound.numerator:
                    continue
                if t != 1 or not 5 <= r <= 7:
                    raise ValueError(f"Unexpected exception {(k, t, r)}")
                shapes[k, r] = 0
                for parts in combinations_with_replacement(range(1, k-r+2), r):
                    if sum(parts) != k or sum(parts[2:]) > 16:
                        continue
                    shapes[k, r] += 1
                    if not any(parts.count(d) >= 2 for n, d in families if n == k):
                        raise ValueError(f"No direction test covers {parts}")
    if len(shapes) != 8 or sum(shapes.values()) != 23 or not all(shapes.values()):
        raise ValueError(f"Unexpected block counts: {shapes}")
    rays_checked = 0
    for k, sz in sorted(families):
        seen = set()
        for sub in combinations(range(k), sz):
            seq = [1 if i in sub else 0 for i in range(k)]
            # Apply 17 consecutive finite differences directly!
            for _ in range(17):
                seq = [seq[i + 1] - seq[i] for i in range(len(seq) - 1)]
            if all(x == 0 for x in seq):
                raise ValueError(f"Blind Delta^17 zero vector at k={k} sub={sub}")
            g = 0
            for x in seq: g = gcd(g, abs(x))
            s = 1 if next(x for x in seq if x != 0) > 0 else -1
            key = tuple(s * (x // g) for x in seq)
            if inject_ray_dup and (k, sz) == (24, 5) and len(seen) == 7:
                key = next(iter(seen))
            if key in seen:
                raise ValueError(f"Blind Delta^17 duplicate ray at k={k} sub={sub}")
            seen.add(key)
            rays_checked += 1

        if len(seen) != comb(k, sz):
            raise ValueError(f"Incomplete direction check at k={k}, size={sz}")
    if rays_checked != 217414:
        raise ValueError(f"Incorrect total direction count {rays_checked}")

    # 8. Independent big-int repeated-squaring log2 certification of ALL 23 C_k bounds!
    for k in range(10, 33):
        rec = doc["records"][str(k)]
        n = rec["n"]
        r1 = Fraction(rec["rho1"])
        r2 = Fraction(rec["stage2"]["rho"])
        r4 = Fraction(rec["stage3"]["rho"])
        g = Fraction(rec["gamma"])
        C_cert = Fraction(rec["C_upper_certified"])
        prod_lg = exact_log2_upper_intpow(Fraction(1) / r1) * exact_log2_upper_intpow(Fraction(1) / r2) * exact_log2_upper_intpow(Fraction(1) / r4)
        if n == 5:
            r8 = Fraction(rec["stage4"]["rho"])
            prod_lg *= exact_log2_upper_intpow(Fraction(1) / r8)
        lhs = (n ** n) * (2 ** (n - 1)) * g * prod_lg
        if lhs >= C_cert ** n:
            raise ValueError(f"Blind int-pow C_{k} check FAILED: {lhs} >= {C_cert ** n}")

    return {"peeling_and_mixed_polydiv": n_peel, "d2_polydiv_orbits": n_d2, "delta17_rays": rays_checked, "Ck_certified": 23}


def run_blind_controls(doc):
    print("\n--- RUNNING 6 BLIND INDEPENDENT NEGATIVE CONTROLS ---")
    # C1: Tamper D=8 central-binomial operator pos_sum
    d1 = copy.deepcopy(doc)
    d1["cascade_operators"]["8"][1]["pos_sum"] = 125
    try:
        verify_blind_all(d1)
        raise AssertionError("Blind C1 missed")
    except ValueError as e:
        print(f"  [PASS] Blind_C1_operator_tamper: {str(e)[:80]}")

    # C2: Tamper Bezout polynomial B_5[0]
    d2 = copy.deepcopy(doc)
    d2["bezout_identities"]["2,3,5"]["5"]["B"][0] += 1
    try:
        verify_blind_all(d2)
        raise AssertionError("Blind C2 missed")
    except ValueError as e:
        print(f"  [PASS] Blind_C2_bezout_tamper: {str(e)[:80]}")

    # C3: Corrupt dual vector in MIXED_p6 -> polynomial division catches non-zero remainder!
    d3 = copy.deepcopy(doc)
    d3["mixed_p6_certs"]["D4_mixed_p6_k18_cap_25_144"]["cases"][0]["dual"][0][1] += 2
    try:
        verify_blind_all(d3)
        raise AssertionError("Blind C3 missed")
    except ValueError as e:
        print(f"  [PASS] Blind_C3_polydiv_tamper: {str(e)[:80]}")

    # C4: Corrupt D=2 p=11 universal dual beyond window
    d4 = copy.deepcopy(doc)
    for ent in d4["d2_exclusion_certs"]["p=11_k=15"]["orbits"]:
        if ent["mode"] == "universal":
            ent["dual"][0][0] = 10
            break
    try:
        verify_blind_all(d4)
        raise AssertionError("Blind C4 missed")
    except ValueError as e:
        print(f"  [PASS] Blind_C4_d2_window_overflow: {str(e)[:80]}")

    # C5: Inject duplicate ray in 17-fold differencing
    try:
        verify_blind_all(doc, inject_ray_dup=True)
        raise AssertionError("Blind C5 missed")
    except ValueError as e:
        print(f"  [PASS] Blind_C5_delta17_dup: {str(e)[:80]}")

    # C6: Tighten C_16 bound below true value (5.469280 -> 5.460000)
    d6 = copy.deepcopy(doc)
    d6["records"]["16"]["C_upper_certified"] = "546/100"
    try:
        verify_blind_all(d6)
        raise AssertionError("Blind C6 missed")
    except ValueError as e:
        print(f"  [PASS] Blind_C6_false_C16_bound: {str(e)[:80]}")

    print("All 6/6 BLIND negative controls PASSED!")


def main():
    parser = argparse.ArgumentParser(description="Blind zero-shared-code independent verifier")
    parser.add_argument("--witness", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "witness_cyclotomic_cascade.json"))
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    t0 = time.time()
    with open(args.witness, "r", encoding="utf-8") as f:
        doc = json.load(f)
    res = verify_blind_all(doc)
    print(f"[BLIND INDEPENDENT VERIFY PASS] Zero-float check succeeded in {time.time()-t0:.2f}s!")
    for k, v in res.items():
        print(f"  {k}: {v}")
    if args.controls:
        run_blind_controls(doc)


if __name__ == "__main__":
    main()
