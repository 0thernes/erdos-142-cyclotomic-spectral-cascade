import CyclotomicCascade.PeelingCerts
open CyclotomicCascade CyclotomicCascade.PeelingCerts
example : peelingDuals = 694 ∧ mixedDuals = 24 ∧ peelingDuals + mixedDuals = 718 :=
  all_peeling_and_mixed_verified.1
example :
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
  (verifyMixedP6Family 18 25 144 certs_D4_mixed_p6_k18_cap_25_144 = true) :=
  all_peeling_and_mixed_verified.2
#print axioms CyclotomicCascade.PeelingCerts.all_peeling_and_mixed_verified
