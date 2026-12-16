module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CyclotomicCascade

@[expose] public section

namespace CyclotomicCascade.Challenge

open CyclotomicCascade
open CyclotomicCascade.Q
open CyclotomicCascade.CentralBinomial
open CyclotomicCascade.BezoutAndSplitting
open CyclotomicCascade.BezoutData
open CyclotomicCascade.PeelingCerts
open CyclotomicCascade.UnequalCerts
open CyclotomicCascade.MainBounds

def T1_Prop : Prop :=
  (∀ m : Nat, lowerHalfMagSum m m = binom (2 * m + 1) m) ∧
  (posSum (polyCyclotomicOp 4 [2, 3, 5, 7]) = 5) ∧
  (posSum (polyCyclotomicOp 8 [2, 3, 5, 7]) = 42) ∧
  (posSum (polyCyclotomicOp 16 [2, 3, 5, 7, 11, 13]) = 4954)

def T2_Prop : Prop :=
  (allBezoutVerified = true) ∧
  (∀ w : List (Nat × Int), ∀ f : Nat → Int, ∀ B : Int,
    0 < B → (∀ i, 0 ≤ f i) → (∀ i, f i < B) →
    (∃ kv ∈ w, 0 < kv.2) → B * sparsePosSum w ≤ sparseDot w f → False) ∧
  (∀ c d3_0 d3_1 d3_2 : Int, d3_0 + d3_1 + d3_2 = 0 →
    (c + d3_0) + (-c + d3_1) + (c + d3_2) = c) ∧
  (Nat.lcm 16 9 = 144)

def T3_Prop : Prop :=
  (verifyPeelingFamily 4 3 9 [2] 1 9 certs_D4_peel_p3_from_23_k9 = true) ∧
  (verifyPeelingFamily 4 5 13 [2, 3] 1 6 certs_D4_peel_p5_from_235_k13 = true) ∧
  (verifyPeelingFamily 4 5 15 [2, 3] 1 5 certs_D4_peel_p5_from_235_k15 = true) ∧
  (verifyPeelingFamily 4 7 19 [2, 3, 5] 25 144 certs_D4_peel_p7_from_2357_k19 = true) ∧
  (verifyPeelingFamily 4 7 20 [2, 3, 5] 1 5 certs_D4_peel_p7_from_2357_k20 = true) ∧
  (verifyPeelingFamily 8 3 17 [2] 1 81 certs_D8_peel_p3_from_23_k17 = true) ∧
  (verifyPeelingFamily 8 5 17 [2, 3] 1 57 certs_D8_peel_p5_from_235_k17 = true) ∧
  (verifyPeelingFamily 8 5 23 [2, 3] 1 42 certs_D8_peel_p5_from_235_k23 = true) ∧
  (verifyPeelingFamily 8 7 23 [2, 3, 5] 1 42 certs_D8_peel_p7_from_2357_k23 = true) ∧
  (verifyMixedP6Family 14 1 6 certs_D4_mixed_p6_k14_cap_1_6 = true) ∧
  (verifyMixedP6Family 18 25 144 certs_D4_mixed_p6_k18_cap_25_144 = true)

def T4_Prop : Prop :=
  (verifyK21Delta17Rays = true) ∧
  (checkPropThinD16 19 8 9 false = true) ∧
  (checkPropThinD16 27 2 3 false = true) ∧
  (checkPropThinD16 31 2 3 false = true)

def T5_Prop : Prop :=
  (checkTier4 (mkQ 17 20) (mkQ 218777 518400) (mkQ 323 2574) (mkQ 1 2) (mkQ 34183 6250) = true) ∧
  (checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 5209869 500000) = true) ∧
  (checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 1 2) (mkQ 1967429 200000) = true)

def T6_Prop : Prop :=
  (mkQ 34183 6250 <q mkQ 5549463 1000000) ∧
  (mkQ 34183 6250 <q mkQ 547 100) ∧
  (mkQ 1967429 200000 <q ofNat 10)

end CyclotomicCascade.Challenge

end
