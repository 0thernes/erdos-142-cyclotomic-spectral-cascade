module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge

@[expose] public section

namespace Solution

open CyclotomicCascade
open CyclotomicCascade.Q
open CyclotomicCascade.CentralBinomial
open CyclotomicCascade.BezoutAndSplitting
open CyclotomicCascade.BezoutData
open CyclotomicCascade.PeelingCerts
open CyclotomicCascade.UnequalCerts
open CyclotomicCascade.MainBounds
open CyclotomicCascade.Challenge

theorem t1_universal_central_binomial_and_cascade : T1_Prop := by
  rcases concrete_cyclotomic_l1_cascade_exact with
    ⟨_, ⟨_, _, _, _, _, _, _, _, h4_2357, _⟩, ⟨_, _, _, _, _, _, _, _, h8_2357, _, _, _⟩, ⟨_, _, _, _, _, _, _, h16_all, _⟩⟩
  exact ⟨universal_central_binomial_period2, h4_2357, h8_2357, h16_all⟩

theorem t2_bezout_splitting_dual_and_m144 : T2_Prop :=
  ⟨all_9_bezout_identities_verified, dual_contradiction_principle,
   d4_period6_unimodular_decoupling.1, d4_period6_unimodular_decoupling.2.1⟩

theorem t3_all_718_peeling_and_mixed_duals : T3_Prop :=
  ⟨verified_D4_peel_p3_from_23_k9.2,
   verified_D4_peel_p5_from_235_k13.2,
   verified_D4_peel_p5_from_235_k15.2,
   verified_D4_peel_p7_from_2357_k19.2,
   verified_D4_peel_p7_from_2357_k20.2,
   verified_D8_peel_p3_from_23_k17.2,
   verified_D8_peel_p5_from_235_k17.2,
   verified_D8_peel_p5_from_235_k23.2,
   verified_D8_peel_p7_from_2357_k23.2,
   verified_D4_mixed_p6_k14_cap_1_6.2,
   verified_D4_mixed_p6_k18_cap_25_144.2⟩

theorem t4_unequal_intervals_and_gamma_d16 : T4_Prop := by
  rcases prop_thin_d16_all_k19_31 with ⟨h19, _, _, _, _, _, _, _, h27, _, _, _, h31⟩
  exact ⟨verified_k21_delta17_1330_rays, h19, h27, h31⟩

theorem t5_headline_tier4_tier5_rational_bounds : T5_Prop := by
  rcases all_tier4_bounds_k10_16_certified with ⟨_, _, _, _, _, _, h16⟩
  rcases all_tier5_bounds_k17_32_certified with ⟨_, _, _, _, _, _, _, _, _, h26, _, _, _, _, _, h32⟩
  exact ⟨h16, h26, h32⟩

theorem t6_strict_world_record_dominance : T6_Prop := by
  rcases strict_dominance_over_all_prior_records with ⟨_, _, _, _, _, h16prior, h547, _, _, h10⟩
  exact ⟨h16prior, h547, h10⟩

end Solution

end
