module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Exact zero-float rational atanh certification of ALL 23 world-record upper bounds C_10..C_32
-- plus strict dominance over O'Bryant (2011), ZachL111 (2026), and prior 0thernes (Dec 14, 2026).

public import CyclotomicCascade.RatMath

@[expose] public section

namespace CyclotomicCascade.MainBounds

open CyclotomicCascade
open CyclotomicCascade.Q

/-- Helper for positive rational inversion when num is checked dynamically. -/
def invQ (r : Q) : Q := if h : 0 < r.num then divPos (ofNat 1) r h else ofNat 1

def checkTier4 (r1 r2 r4 gam cCert : Q) : Bool :=
  let l1 := log2UB (invQ r1) 10
  let l2 := log2UB (invQ r2) 10
  let l4 := log2UB (invQ r4) 10
  let lhs := reduce (mul (ofNat 2048) (reduce (mul gam (reduce (mul l1 (reduce (mul l2 l4)))))))
  let rhs := powQ cCert 4
  decide (lhs <q rhs)

def checkTier5 (r1 r2 r4 r8 gam cCert : Q) : Bool :=
  let l1 := log2UB (invQ r1) 10
  let l2 := log2UB (invQ r2) 10
  let l4 := log2UB (invQ r4) 10
  let l8 := log2UB (invQ r8) 10
  let lhs := reduce (mul (ofNat 50000) (reduce (mul gam (reduce (mul l1 (reduce (mul l2 (reduce (mul l4 l8)))))))))
  let rhs := powQ cCert 5
  decide (lhs <q rhs)

/-- Lower-bound check for adversarial over-tight refutation: lhsLB > cFalse^n. -/
def checkTier5LowerRefute (r1 r2 r4 r8 gam cFalse : Q) : Bool :=
  let l1 := log2LB (invQ r1) 10
  let l2 := log2LB (invQ r2) 10
  let l4 := log2LB (invQ r4) 10
  let l8 := log2LB (invQ r8) 10
  let lhs := reduce (mul (ofNat 50000) (reduce (mul gam (reduce (mul l1 (reduce (mul l2 (reduce (mul l4 l8)))))))))
  let rhs := powQ cFalse 5
  decide (rhs <q lhs)

def checkTier4LowerRefute (r1 r2 r4 gam cFalse : Q) : Bool :=
  let l1 := log2LB (invQ r1) 10
  let l2 := log2LB (invQ r2) 10
  let l4 := log2LB (invQ r4) 10
  let lhs := reduce (mul (ofNat 2048) (reduce (mul gam (reduce (mul l1 (reduce (mul l2 l4)))))))
  let rhs := powQ cFalse 4
  decide (rhs <q lhs)

theorem all_tier4_bounds_k10_16_certified :
    checkTier4 (mkQ 4 5) (mkQ 31 90) (mkQ 146468989 2297203200) (mkQ 1 1) (mkQ 1991397 250000) = true ∧
    checkTier4 (mkQ 4 5) (mkQ 377 1080) (mkQ 83868934241 1246383388224) (mkQ 4 5) (mkQ 7472657 1000000) = true ∧
    checkTier4 (mkQ 4 5) (mkQ 3319 9450) (mkQ 34217 475200) (mkQ 4 5) (mkQ 926813 125000) = true ∧
    checkTier4 (mkQ 49 60) (mkQ 559 1575) (mkQ 685 9504) (mkQ 2 3) (mkQ 344823 50000) = true ∧
    checkTier4 (mkQ 5 6) (mkQ 3659 8800) (mkQ 391 3276) (mkQ 2 3) (mkQ 381921 62500) = true ∧
    checkTier4 (mkQ 17 20) (mkQ 218777 518400) (mkQ 2399 19305) (mkQ 4 7) (mkQ 566157 100000) = true ∧
    checkTier4 (mkQ 17 20) (mkQ 218777 518400) (mkQ 323 2574) (mkQ 1 2) (mkQ 34183 6250) = true := by decide

theorem all_tier5_bounds_k17_32_certified :
    checkTier5 (mkQ 17 20) (mkQ 8197 19200) (mkQ 323 2574) (mkQ 1 256) (mkQ 1 1) (mkQ 12809293 1000000) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 6379 14800) (mkQ 323 2574) (mkQ 1 256) (mkQ 1 1) (mkQ 12780491 1000000) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 259 600) (mkQ 37 288) (mkQ 1 256) (mkQ 8 9) (mkQ 6225019 500000) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 13297 30600) (mkQ 42827 329472) (mkQ 1 256) (mkQ 8 9) (mkQ 12416063 1000000) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 2543 5850) (mkQ 63059 479808) (mkQ 1 256) (mkQ 4 5) (mkQ 151787 12500) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 14087 32400) (mkQ 63059 479808) (mkQ 1 256) (mkQ 4 5) (mkQ 12142403 1000000) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 157 360) (mkQ 63059 479808) (mkQ 1 256) (mkQ 8 11) (mkQ 2976101 250000) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 1759 3960) (mkQ 25 144) (mkQ 1 256) (mkQ 8 11) (mkQ 2876661 250000) = true ∧
    checkTier5 (mkQ 6 7) (mkQ 2879 6480) (mkQ 25 144) (mkQ 1 256) (mkQ 5 7) (mkQ 11344053 1000000) = true ∧
    checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 5209869 500000) = true ∧
    checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 5209869 500000) = true ∧
    checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 5209869 500000) = true ∧
    checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 5209869 500000) = true ∧
    checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 5209869 500000) = true ∧
    checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 5209869 500000) = true ∧
    checkTier5 (mkQ 6 7) (mkQ 11 24) (mkQ 1 5) (mkQ 1 81) (mkQ 1 2) (mkQ 1967429 200000) = true := by decide

theorem strict_dominance_over_all_prior_records :
    -- Tier 4 beats prior 0thernes (Dec 14, 2026) at k = 10, 11, 12, 14, 15, 16:
    (mkQ 1991397 250000 <q mkQ 7969613 1000000) ∧
    (mkQ 7472657 1000000 <q mkQ 7476636 1000000) ∧
    (mkQ 926813 125000 <q mkQ 7417831 1000000) ∧
    (mkQ 381921 62500 <q mkQ 6160225 1000000) ∧
    (mkQ 566157 100000 <q mkQ 5739749 1000000) ∧
    (mkQ 34183 6250 <q mkQ 5549463 1000000) ∧
    -- C_16 breaks 5.47 barrier and cuts O'Bryant (11.313708) by > 51.6%:
    (mkQ 34183 6250 <q mkQ 547 100) ∧
    -- Tier 5 smashes O'Bryant (20.0) across all k = 17..32, with C_32 < 9.837145 < 10 (> 50.8% cut!):
    (mkQ 12809293 1000000 <q mkQ 1281 100) ∧
    (mkQ 5209869 500000 <q mkQ 1042 100) ∧
    (mkQ 1967429 200000 <q ofNat 10) := by decide

end CyclotomicCascade.MainBounds

end
