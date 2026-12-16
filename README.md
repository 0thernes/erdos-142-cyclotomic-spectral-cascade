# The Cyclotomic $L^1$ Spectral Cascade for Rankin-Type Progression-Free Lower Bounds (Erdős Problem #142)

**Author:** Alexander Stephen Donahue ([ORCID: 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
**Affiliation:** Independent Researcher, Spokane, Washington, USA
**Contact:** `0_0@0thernes.art` · [https://github.com/0thernes](https://github.com/0thernes)
**Zenodo Preprint DOI:** [10.5281/zenodo.25276688](https://doi.org/10.5281/zenodo.25276688) (Concept DOI: `10.5281/zenodo.25276687`)
**Software Heritage SWHID:** `swh:1:snp:42f0ff876c6645c061a14cb857a3bedb36a12d73`
**Status:** Unrefereed research preprint (not peer reviewed). Erdős Problem #142 remains open.

## Headline Breakthroughs

1. **Universal Central-Binomial Period-2 Theorem (Theorem 1.1):** For every even circle degree $D = 2m \ge 2$ and every progression length $k \ge 3D+2$, $(E+1)\Delta^{D+1}$ has exact half-$L^1$ norm $\binom{D+1}{D/2}$, proving admissibility of $\rho_D = 1/\binom{D+1}{D/2} \sim \sqrt{\pi D / 8}\cdot 2^{-D}$ — an unbounded $\Theta(\sqrt{D})$ leapfrog over both O'Bryant ($2^{-D}$) and shortest-gap $r=2$ periodic lifts ($\frac{4}{3} \cdot 2^{-D}$).
2. **Cyclotomic Unimodular Splitting & Prime-Peeling Cascade (Theorems 1.2–1.3):** Multiplying $\Delta^{D+1}$ by squarefree prime cyclotomic products $\Phi_S(E) = \prod_{p \in S}\Phi_p(E)$ slashes $L(D, S)$ to:
   - **$D=4$:** $16 \to 10 \to 7 \to 6 \to 5$ ($\rho_4 = 1/5 = 3.20\times$ O'Bryant directly for $k \ge 26$, exact modulus $M=144$; $\rho_4 = 25/144$ directly at $k=24, 25$).
   - **$D=8$:** $256 \to 126 \to 84 \to 57 \to 42 \to 34 \to 26$ ($\rho_8 = 1/81 = 3.16\times$ O'Bryant directly for $k \ge 26$; $\rho_8 = 1/42 = 6.10\times$ O'Bryant for $k \ge 46$).
   - **$D=16$:** $65536 \to 24310 \to 19448 \to 13260 \to 9894 \to 6217 \to 4954$ ($13.23\times$ O'Bryant, crossing $3^8 = 6561$).
3. **Six Sharpened Tier-4 World Records ($k \in \{10, 11, 12, 14, 15, 16\}$, $n=4$, O'Bryant $= 11.313708$):**
   - $C_{10} < 7.965588$, $C_{11} < 7.472658$, $C_{12} < 7.414505$,
   - **$C_{14} < 6.110737$** (`-0.049` vs prior, `-0.299` vs ZachL111),
   - **$C_{15} < 5.661571$** (`-0.078` vs prior, `-0.331` vs ZachL111),
   - **$C_{16} < 5.469280$** (`-0.080` vs prior, `-0.327` vs ZachL111, **`-51.66%` vs O'Bryant**!).
4. **First Complete Sharpened Tier-5 World-Record Table ($k = 17..32$, $n=5$, O'Bryant $= 20.000000$):**
   - $C_{17} < 12.809294$ (`-35.95%`), $C_{20} < 12.416064$ (`-37.92%`), $C_{24} < 11.506644$ (`-42.47%`),
   - $C_{26..31} < 10.419738$ (`-47.90%`, simultaneous direct lift $\rho_2 = 11/24$, $\rho_4 = 1/5$, $\rho_8 = 1/81$),
   - **$C_{32} < 9.837145 < 10$** (**`-50.81%` vs O'Bryant**, breaking the $10.0$ barrier!).

## Verification Summary

| Layer | Command / Checker | Result |
|---|---|---|
| Primary Zero-Float Certifier | `python verify.py --controls` | **PASS** (10.19s; 9 Bézout, 718 duals, 1,914 $D=2$ orbits, 129,095 $\Delta^{17}$ rays, 23 $C_k$ bounds; 6/6 controls rejected) |
| Blind Zero-Shared-Code Verifier | `python verify_independent.py --controls` | **PASS** (16.25s; $\mathbb{Z}[z]$ polynomial division + big-int repeated-squaring log2; 6/6 blind controls rejected) |
| Zero-Mathlib Lean 4.35.0 | `lake build` & `VerifyAxioms.lean -DwarningAsError=true` | **PASS** (21/21 jobs, 0 warnings, 0 `sorry` in `Solution`, 0 `native_decide`, standard Lean 4 axioms only) |
| Lean Checker Modes (3 runs) | `lean`, `leanchecker --fresh` (136.2s), `leanchecker-paranoid --fresh` (174.7s) | **3/3 PASS** |
| Independent Export Checkers (3) | `con-leche` (19.2s), `con-ron` (11.9s), Rust `nanoda_bin` (31.9s, 2,335 decls) | **3/3 PASS** |
| Live Tamper Test | `sorry` injection under `-DwarningAsError=true` | **REJECTED** (`rc=1`, 0.89s) |

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figures/` — 9-page AMS-LaTeX preprint (0 TeX warnings) & 300-DPI figures.
- `dist/arxiv_submission.tar.gz` — Clean-room arXiv source tarball.
- `lean/` — Standalone zero-Mathlib Lean 4.35.0 formalization (`CentralBinomial`, `BezoutAndSplitting`, `BezoutData`, `PeelingCerts`, `UnequalCerts`, `MainBounds`, `PalomarChallenge`, `PalomarSolution`, `NonVacuity`, `AdversarialTests`, `VerifyAxioms`, `run_multi_kernel_audit.py`, `MULTI_KERNEL_AUDIT.json`).
- `witness_cyclotomic_cascade.json`, `verify.py`, `verify_independent.py` — Exact rational witness artifact and dual pure-stdlib zero-float verifiers.
- `CLAIMS.md`, `LIMITATIONS.md`, `STATEMENT_FIDELITY.md`, `REPLICATION.md`, `VERIFICATION_RECEIPT.txt`, `CHECKSUMS.sha256`, `formalization.yaml`, `CITATION.cff`.

## License

Code and Lean formalization: Apache-2.0 (`LICENSE`). Manuscript and documentation: CC-BY-4.0 (`LICENSE-DOCS`).
