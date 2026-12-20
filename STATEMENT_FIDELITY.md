# Statement Fidelity & Anti-Loophole Audit

This document maps each Lean 4.35.0 target in `lean/PalomarChallenge.lean` and `lean/PalomarSolution.lean` to the corresponding theorem in `paper/main.tex` and documents anti-loophole protections.

1. **`target_universal_central_binomial_and_cascade` (Theorem 1.1 & Table 1):**
   - Quantifies universally over `m : Nat` (all even degrees $D = 2m$) rather than a finite sample.
   - `lowerHalfMagSum m m` directly sums the exact telescoping magnitudes $\binom{2m+1}{j} - \binom{2m+1}{j-1}$ for $0 \le j \le m$ and proves equality with `binom (2 * m + 1) m`.
   - Concrete cascade norms `posSum (polyCyclotomicOp D S)` expand `(z - 1)^(D+1) * prod_{p in S} Phi_p(z)` directly from first principles and verify `posSum = negSum`.
2. **`target_bezout_splitting_dual_and_m144` (Theorem 1.2 & Section 2.3):**
   - Checks `polyTrim (polyAdd (polyMul A R) (polyMul B Phi)) == [1]` directly over `List Int` for all 9 $(S, p)$ pairs.
   - `dual_contradiction_principle` proves `False` for arbitrary `f : Nat -> Int`, `B : Int` with `0 < B`, `0 <= f i < B`, at least one positive weight, and `B * sparsePosSum w <= sparseDot w f`. `NonVacuity.lean` exhibits concrete satisfiable instances proving the hypotheses are non-vacuous.
3. **`target_all_718_peeling_and_mixed_duals` (Theorem 1.3 & Table 2):**
   - [The aggregate proof](lean/CyclotomicCascade/PeelingCerts.lean) counts the stored vectors directly. Nine peeling families contain 694 shifted duals. Two period-six families contain 24 mixed duals. The first projection proves both counts and the total of 718. The second proves the eleven Boolean tests in the unchanged T3 specification. The previous helper at revision bcb9a94 had type `True`. The original T3 proof already used the eleven verifications directly.
   - All entries pass index, polynomial moment, positive mass and cross-multiplied dual tests. For peeling, Lean also checks the previous prime residue sums, the ratio bound, the periodic preimage and its zero mean, positive denominator and shift count. For the mixed families it checks two strict cap inequalities and uses an empty list of previous primes. The mixed test has no periodic preimage check.
   - A count alone allows repetitions. Orbit coverage is a separate computation in [the primary verifier](verify.py). The earlier multi-kernel receipt describes the earlier proof tree. Run the build and the axiom audit again for the current sources.
4. **`target_unequal_intervals_and_gamma_d16` (Section 3 & Tables 3–4):**
   - The target `T4_Prop` in `Challenge.lean` contains the triple check at $k=21$ and arithmetic at $k=19,27,31$. The remaining checks below are separate theorems in the imported module.
   - `prop_thin_d16_all_k19_31` checks every admissible rank and positive-contribution block count under the paper's pigeonhole bound. `requiresDirections` marks exactly eight rank-one cases for a separate argument. `rankOneBoundary` checks representative rejections.
   - `sevenBlocks`, `sixBlocks`, `fiveBlocks` and `fiveBlocksLong` assume positive sorted block sizes of sum $k$ and $a_1+a_2\ge k-16$. They force repeated sizes as in the paper. The support argument is on paper and seven of the eight direction checks use Python only.
   - `UnequalCerts.lean` independently validates every test in every minimal winning bank (strict index ordering, exact Lagrange weights, valid $1 \le |J| \le p-1$ sign choice, positive $U_p$, exact mean density `rho`) and exhaustively checks every word in the recurrence (`512` words for `D=4 p2`, `729` for `D=4 p3`, `625` for `D=2 p5`).
   - `verified_k21_delta17_1330_rays` exhaustively generates all $\binom{21}{3} = 1{,}330$ triples $0 \le i < j < l < 21$, normalizes their $\Delta^{17}$ images to primitive rays, verifies every ray is nonzero, and verifies strict lexicographic increase inside every trie leaf with exact total count `1330`.
5. **`target_headline_tier4_tier5_rational_bounds` & `target_strict_world_record_dominance` (Theorem 1.4):**
   - Uses strictly positive-denominator constructive rationals `Q` (`den_pos : 0 < den`, zero division-by-zero junk values) and rigorous upper/lower `atanh` geometric-tail bounds (`log2UB` / `log2LB`).
   - `AdversarialTests.lean` proves `checkTier5LowerRefute ... (9837/1000) = true` and `checkTier4LowerRefute ... (5469/1000) = true` inside the kernel, confirming that tightening $C_{32}$ to $9.837$ or $C_{16}$ to $5.469$ is formally refutable.
