module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Kernel-checked adversarial refutations proving our inequalities & norms are tight and non-vacuous.

public import CyclotomicCascade

@[expose] public section

namespace CyclotomicCascade.AdversarialTests

open CyclotomicCascade
open CyclotomicCascade.Q
open CyclotomicCascade.MainBounds

/-- Refutes an over-tight false C_32 target (< 9.837) directly inside the kernel via exact rational log2LB! -/
theorem refutes_over_tight_c32_target :
    checkTier5LowerRefute (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 1 2) (mkQ 9837 1000) = true := by
  decide

/-- Refutes an over-tight false C_16 target (< 5.469) directly inside the kernel via exact rational log2LB! -/
theorem refutes_over_tight_c16_target :
    checkTier4LowerRefute (mkQ 17 20) (mkQ 218777 518400) (mkQ 323 2574) (mkQ 1 2) (mkQ 5469 1000) = true := by
  decide

/-- Refutes claiming posSum((z+1)(z-1)^5) < 10 (exact value is 10). -/
theorem refutes_false_d4_central_binomial :
    ¬(posSum (polyCyclotomicOp 4 [2]) < 10) := by
  decide

/-- Refutes claiming posSum(Q_{2,3,5,7}) at D=4 is < 5 (exact value is 5). -/
theorem refutes_false_d4_cascade_norm :
    ¬(posSum (polyCyclotomicOp 4 [2, 3, 5, 7]) < 5) := by
  decide

end CyclotomicCascade.AdversarialTests

end
