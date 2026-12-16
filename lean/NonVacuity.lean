module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Constructive non-vacuity witnesses demonstrating hypotheses of all universal lemmas are satisfiable.

public import CyclotomicCascade

@[expose] public section

namespace CyclotomicCascade.NonVacuity

open CyclotomicCascade
open CyclotomicCascade.CentralBinomial
open CyclotomicCascade.BezoutAndSplitting

/-- Concrete witness for universal_central_binomial_period2 at m = 4 (D = 8, C(9,4) = 126). -/
theorem nonvac_central_binomial_d8 :
    ∃ m : Nat, m = 4 ∧ lowerHalfMagSum m m = 126 ∧ binom (2 * m + 1) m = 126 :=
  ⟨4, rfl, by rw [universal_central_binomial_period2]; decide, by decide⟩

/-- Concrete witness that the hypotheses of dual_contradiction_principle (0 < B, 0 <= f i < B,
    exists positive weight) are jointly satisfiable on non-contradictory sequences! -/
theorem nonvac_dual_hypotheses_satisfiable :
    ∃ (w : List (Nat × Int)) (f : Nat → Int) (B : Int),
      0 < B ∧ (∀ i, 0 ≤ f i) ∧ (∀ i, f i < B) ∧ (∃ kv ∈ w, 0 < kv.2) :=
  ⟨[(0, 1), (1, -1)], (fun _ => 0), 10, by decide, fun _ => by simp, fun _ => by simp,
   ⟨(0, 1), by simp, by decide⟩⟩

/-- Concrete witness for d4_period6_unimodular_decoupling. -/
theorem nonvac_decoupling_witness :
    ∃ c d3_0 d3_1 d3_2 : Int, d3_0 + d3_1 + d3_2 = 0 ∧
      (c + d3_0) + (-c + d3_1) + (c + d3_2) = c :=
  ⟨1, 1, -1, 0, by decide, by decide⟩

end CyclotomicCascade.NonVacuity

end
