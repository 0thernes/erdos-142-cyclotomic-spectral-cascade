# Claims & Verification Ledger — Cyclotomic $L^1$ Spectral Cascade

**Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
**Affiliation:** Independent Researcher, Spokane, Washington, USA
**Status:** Unrefereed research preprint (not peer reviewed). Erdős Problem #142 remains open.

## Claim-by-Claim Verification Matrix

| Claim | Mathematical Statement | Lean 4.35.0 Kernel | `verify.py` (Zero-Float) | `verify_independent.py` (Blind Zero-Float) | Paper Proof |
|---|---|---|---|---|---|
| **C1** | Universal Central-Binomial Period-2 Theorem: $\forall m \in \mathbb{N},\; L(2m, \{2\}) = \binom{2m+1}{m}$ | `CentralBinomial.universal_central_binomial_period2` (`[propext, Quot.sound]`) | Even $D=2..20$ exact | Even $D=2..16$ exact | Section 2.1 |
| **C2** | Concrete Cyclotomic $L^1$ Cascade norms at $D \in \{2, 4, 8, 16\}$ (`5`, `42`, `26`, `4954`) | `CentralBinomial.concrete_cyclotomic_l1_cascade_exact` (**`[]` zero axioms**) | Exact `int` poly mult | Exact `int` poly mult | Table 1 |
| **C3** | Cyclotomic Unimodular Splitting: all $9$ exact Bézout identities $A_p R_p + B_p \Phi_p = 1 \in \mathbb{Z}[z]$ + $M=144$ period-6 decoupling | `BezoutData.all_9_bezout_identities_verified`, `BezoutAndSplitting.d4_period6_unimodular_decoupling` | Exact convolution + basis check | Exact convolution | Section 2.2–2.3 |
| **C4** | Universal integer dual contradiction principle | `BezoutAndSplitting.dual_contradiction_principle` | Used in dual checks | Used in poly-div checks | Section 2.4 |
| **C5** | All $718$ exact integer dual peeling & `MIXED_p6` certificates ($D=4$ & $D=8$) | `PeelingCerts.lean` (11 theorems, all 718 duals) | Basis orthogonality + dot product | Exact $\mathbb{Z}[z]$ polynomial long division | Table 2 |
| **C6** | $D=2$ high-period exclusion up to $11/24$ ($1{,}914$ primitive orbits across $p=4, 6..11$) | *(Verified in dual Python verifiers)* | All $1{,}914$ orbits (universal + per-shift) | All $1{,}914$ orbits via $\mathbb{Z}[z]$ poly division | Section 3 |
| **C7** | All $24$ unequal-interval word tables ($D=4$ $k=10..12, 14..23$; $D=2$ $k=15..25$) | `UnequalCerts.lean` (24 exhaustive theorems) | Recursive shift enumeration | Direct Newton-basis enumeration | Section 3 |
| **C8** | $D=16$ thin-set exponents at $19\le k\le31$ | Rank arithmetic with eight exceptions in `prop_thin_d16_all_k19_31`, four block-size lemmas assuming support and 1,330 directions at $k=21$ | 23 size tuples and 217,414 indicators in eight families | Independent enumeration and 17-fold differencing on the same families | Section 3 derives the support bound and rank contradiction |
| **C9** | All $23$ certified upper bounds $C_{10}\dots C_{32}$ ($C_{16} < 5.469280$, $C_{32} < 9.837145 < 10$) + strict dominance | `MainBounds.lean` (`[propext, Quot.sound]` / **`[]`**) | 18-term exact `atanh` rational bounds | Big-int repeated-squaring ceiling `log2` | Tables 3–4 |
| **C10** | Analytic Rankin composition (`prop:compose`, `lem:bin`, `prop:graph`, Stage-1 `lem:linear` inputs) | *(Analytic paper framework)* | — | — | Sections 1–2 & [ZachL111 2026] |
