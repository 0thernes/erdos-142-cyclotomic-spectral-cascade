module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Fast pure-Nat kernel-checked unequal-interval word tables (D=4 k=10..12 p2, D=4 k=14..23 p3,
-- D=2 k=15..25 p5) + D=16 Proposition prop:thin & k=21 Delta^17 1,330-ray distinctness.

public import CyclotomicCascade.RatMath

@[expose] public section

namespace CyclotomicCascade.UnequalCerts

open CyclotomicCascade

-- Fast List lookup for Nat (no Array overhead in kernel whnf!)
def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthNat xs n

def nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthInt xs n

def strictlySorted6 (nd : List Nat) (k : Nat) : Bool :=
  match nd with
  | [n0, n1, n2, n3, n4, n5] => n0 < n1 && n1 < n2 && n2 < n3 && n3 < n4 && n4 < n5 && n5 < k
  | _ => false

def lagrangeDenoms (nd : List Nat) : List Int :=
  nd.map (fun x => nd.foldl (fun acc y => if x == y then acc else acc * Int.ofNat (if x < y then y - x else x - y)) 1)

def prodList (xs : List Int) : Int := xs.foldl (· * ·) 1

-- ============================================================================
-- A. D=4 PERIOD-3 ZERO-CHARGE UNEQUAL-INTERVAL ENGINE (k = 14..23, 729 words each)
-- ============================================================================
def buildZeroChargeD4 (k r : Nat) (isSingle : Bool) (nd : List Nat) (sgn : Int) : Option (List (Nat × Int)) :=
  if !(strictlySorted6 nd k) || (sgn != 1 && sgn != -1) then none
  else
    let dens := lagrangeDenoms nd
    let P := prodList dens
    let isHigh (i : Nat) : Bool := (i % 3 == r) == isSingle
    let weights := [0, 1, 2, 3, 4, 5].map (fun j =>
      let s := if j % 2 == 0 then sgn else -sgn
      s * (P / nthInt dens j))
    let signMatch := [0, 1, 2, 3, 4, 5].all (fun j => (0 < nthInt weights j) == isHigh (nthNat nd j))
    if !signMatch then none
    else some (([0, 1, 2, 3, 4, 5].filter (fun j => 0 < nthInt weights j)).map (fun j => (nthNat nd j, nthInt weights j)))

/-- Pure-Nat mod-3 jump table: -jump[i] mod 3! -/
def jumpNegMod3At (r : Nat) (isSingle : Bool) (i : Nat) : Nat :=
  let h (t : Nat) : Int := if ((t % 3 == r) == isSingle) then 1 else 0
  let jp : Int := ((-1) * h i + 5 * h (i+1) - 10 * h (i+2) + 10 * h (i+3) - 5 * h (i+4) + h (i+5)) / 9
  if jp == 0 then 0 else if jp == 1 then 2 else 1

def genWordD4P3Aux (j0 j1 j2 : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, _, _, _, acc => acc.reverse
  | rem + 1, idx, w0, w1, w2, w3, w4, acc =>
      let jp := match idx % 3 with | 0 => j0 | 1 => j1 | _ => j2
      let nxt := (w0 + w1 + w2 + 2 * w3 + 2 * w4 + jp) % 3
      genWordD4P3Aux j0 j1 j2 rem (idx + 1) w1 w2 w3 w4 nxt (nxt :: acc)

def checkAll243D4P3 (k r : Nat) (isSingle : Bool) (c0 c1 c2 : Int) (bank : List (List Nat × Int)) : Bool :=
  let parsed := bank.map (fun t => buildZeroChargeD4 k r isSingle t.1 t.2)
  if parsed.any Option.isNone then false
  else
    let tests := parsed.filterMap id
    let j0 := jumpNegMod3At r isSingle 0
    let j1 := jumpNegMod3At r isSingle 1
    let j2 := jumpNegMod3At r isSingle 2
    let capAt (v : Nat) : Int := match v with | 0 => c0 | 1 => c1 | _ => c2
    let steps := k - 5
    [0, 1, 2].all (fun s0 =>
      [0, 1, 2].all (fun s1 =>
        [0, 1, 2].all (fun s2 =>
          [0, 1, 2].all (fun s3 =>
            [0, 1, 2].all (fun s4 =>
              let w := genWordD4P3Aux j0 j1 j2 steps 0 s0 s1 s2 s3 s4 [s4, s3, s2, s1, s0]
              tests.any (fun ht =>
                ht.foldl (fun acc iv => acc + iv.2 * capAt (nthNat w iv.1)) 0 ≤ 0))))))

def verifyStage3D4P3 (k : Nat) (uNum uDen : Int) (caps : List (Int × Nat))
    (scaleC : Int) (c0 c1 c2 : Int)
    (r0 r1 r2 : Bool) (b0 b1 b2 : List (List Nat × Int)) (rhoNum : Int) (rhoDen : Nat) : Bool :=
  let validJ := !((r0 && r1 && r2) || (!r0 && !r1 && !r2))
  let cs := [c0, c1, c2]
  let capsOk := (caps.length == 3) && (0 < scaleC) &&
    [0, 1, 2].all (fun j =>
      let c := caps.getD j (0, 1)
      (0 < c.2) && (c.1 ≤ Int.ofNat c.2) && (nthInt cs j * Int.ofNat c.2 == c.1 * scaleC) &&
      (0 < Int.ofNat c.2 * uDen + (9 * uNum - uDen) * c.1))
  let densOk := (3 * uDen * scaleC + (9 * uNum - uDen) * (c0 + c1 + c2)) * Int.ofNat rhoDen == rhoNum * (27 * uDen * scaleC)
  validJ && capsOk && densOk &&
    checkAll243D4P3 k 0 r0 c0 c1 c2 b0 &&
    checkAll243D4P3 k 1 r1 c0 c1 c2 b1 &&
    checkAll243D4P3 k 2 r2 c0 c1 c2 b2

theorem verified_d4_p3_k14 : verifyStage3D4P3 14 1 6 [(1, 1), (-7, 26), (-2, 7)] 182 (182) (-49) (-52) false false true
    [([0, 1, 6, 7, 9, 11], -1), ([0, 1, 6, 8, 9, 11], -1), ([1, 3, 4, 6, 8, 12], 1), ([0, 1, 3, 5, 6, 7], -1), ([0, 2, 3, 10, 12, 13], -1)]
    [([0, 4, 5, 7, 9, 13], 1), ([0, 4, 6, 7, 9, 13], 1), ([1, 2, 7, 8, 10, 12], -1), ([0, 1, 2, 4, 5, 10], 1), ([0, 1, 3, 4, 11, 13], 1)]
    [([0, 2, 4, 5, 6, 8], -1), ([0, 2, 6, 8, 9, 11], -1), ([1, 2, 3, 5, 10, 11], -1)]
    391 3276 = true := by decide

theorem verified_d4_p3_k15 : verifyStage3D4P3 15 1 6 [(1, 1), (-2, 11), (-7, 65)] 715 (715) (-130) (-77) true true false
    [([0, 2, 3, 4, 9, 11], 1), ([0, 5, 6, 7, 12, 13], 1), ([1, 3, 8, 9, 10, 12], -1)]
    [([0, 1, 2, 10, 11, 13], -1), ([0, 1, 6, 7, 8, 13], -1), ([1, 3, 4, 5, 10, 12], 1)]
    [([0, 2, 3, 11, 12, 14], 1), ([0, 2, 4, 5, 13, 14], 1), ([0, 2, 6, 8, 10, 11], 1), ([0, 2, 7, 8, 9, 11], 1), ([0, 5, 6, 8, 12, 14], 1), ([2, 4, 8, 9, 11, 13], -1)]
    2399 19305 = true := by decide

theorem verified_d4_p3_k16 : verifyStage3D4P3 16 1 6 [(1, 1), (-2, 13), (-10, 143)] 143 (143) (-22) (-10) false true false
    [([0, 1, 3, 10, 12, 14], -1), ([0, 2, 6, 8, 9, 13], -1), ([0, 2, 3, 11, 12, 14], -1), ([0, 5, 6, 7, 9, 11], -1), ([1, 3, 4, 6, 11, 15], 1)]
    [([0, 1, 2, 10, 11, 13], -1), ([1, 3, 4, 5, 13, 14], 1), ([1, 6, 7, 8, 13, 15], 1)]
    [([0, 2, 3, 5, 10, 14], 1), ([2, 4, 8, 10, 11, 15], -1), ([1, 5, 6, 8, 12, 14], 1), ([0, 2, 7, 8, 9, 11], 1), ([0, 2, 4, 5, 9, 11], 1)]
    323 2574 = true := by decide

theorem verified_d4_p3_k17 : verifyStage3D4P3 17 1 6 [(1, 1), (-2, 13), (-10, 143)] 143 (143) (-22) (-10) false true false
    [([0, 1, 3, 10, 12, 16], -1), ([0, 2, 3, 11, 12, 16], -1), ([2, 6, 7, 9, 13, 15], 1), ([1, 3, 4, 6, 11, 15], 1)]
    [([0, 1, 2, 10, 11, 13], -1), ([1, 3, 4, 5, 13, 14], 1), ([1, 6, 7, 8, 13, 15], 1)]
    [([0, 2, 3, 5, 10, 14], 1), ([2, 4, 5, 13, 14, 16], -1), ([0, 2, 6, 8, 10, 11], 1), ([1, 5, 7, 8, 12, 14], 1), ([2, 4, 8, 9, 11, 15], -1)]
    323 2574 = true := by decide

theorem verified_d4_p3_k18 : verifyStage3D4P3 18 1 6 [(1, 1), (-2, 13), (-10, 143)] 143 (143) (-22) (-10) false true false
    [([0, 1, 3, 10, 12, 16], -1), ([0, 2, 3, 11, 12, 16], -1), ([0, 2, 12, 14, 15, 17], -1), ([0, 2, 6, 8, 9, 13], -1)]
    [([0, 1, 2, 10, 11, 13], -1), ([1, 3, 4, 5, 13, 14], 1), ([1, 3, 7, 15, 16, 17], 1)]
    [([0, 2, 6, 14, 15, 17], 1), ([0, 2, 3, 5, 9, 17], 1), ([2, 4, 8, 9, 11, 15], -1)]
    323 2574 = true := by decide

theorem verified_d4_p3_k19 : verifyStage3D4P3 19 25 144 [(1, 1), (-2, 21), (-1, 14)] 42 (42) (-4) (-3) false true true
    [([0, 1, 3, 10, 12, 16], -1), ([0, 2, 3, 11, 12, 16], -1), ([1, 3, 7, 15, 16, 18], 1), ([3, 4, 12, 13, 15, 17], -1)]
    [([0, 1, 2, 10, 11, 13], -1), ([1, 3, 4, 5, 13, 14], 1), ([1, 3, 7, 15, 16, 17], 1)]
    [([0, 2, 3, 11, 12, 17], -1), ([0, 2, 7, 8, 9, 14], -1), ([2, 4, 5, 6, 14, 15], 1)]
    37 288 = true := by decide

theorem verified_d4_p3_k20 : verifyStage3D4P3 20 25 144 [(1, 1), (-5, 208), (-10, 143)] 2288 (2288) (-55) (-160) false true true
    [([0, 1, 3, 10, 12, 17], -1), ([0, 2, 3, 11, 12, 17], -1), ([1, 6, 7, 9, 16, 18], 1), ([0, 2, 12, 13, 15, 17], -1), ([3, 5, 6, 13, 15, 19], -1)]
    [([0, 1, 2, 10, 11, 16], -1), ([0, 4, 5, 13, 14, 19], -1), ([1, 3, 7, 15, 16, 17], 1)]
    [([0, 2, 3, 11, 12, 17], -1), ([2, 6, 8, 16, 17, 18], 1), ([2, 4, 5, 6, 14, 15], 1)]
    42827 329472 = true := by decide

theorem verified_d4_p3_k21 : verifyStage3D4P3 21 25 144 [(1, 1), (-1, 68), (-1, 98)] 3332 (3332) (-49) (-34) true true false
    [([0, 1, 9, 10, 18, 19], 1), ([0, 5, 6, 7, 15, 16], 1), ([2, 3, 4, 12, 13, 18], -1)]
    [([0, 1, 2, 10, 11, 16], -1), ([1, 6, 7, 8, 16, 17], 1), ([3, 4, 5, 13, 14, 19], -1)]
    [([0, 2, 9, 11, 18, 20], 1), ([0, 8, 10, 11, 19, 20], 1), ([0, 2, 13, 14, 15, 17], 1), ([0, 5, 7, 8, 12, 14], 1), ([0, 5, 7, 8, 15, 17], 1), ([2, 4, 5, 12, 14, 19], -1)]
    63059 479808 = true := by decide

theorem verified_d4_p3_k22 : verifyStage3D4P3 22 25 144 [(1, 1), (-1, 68), (-1, 98)] 3332 (3332) (-49) (-34) false true false
    [([0, 1, 3, 10, 12, 19], -1), ([0, 2, 3, 11, 12, 19], -1), ([0, 4, 6, 8, 9, 13], -1), ([0, 2, 12, 14, 15, 16], -1), ([1, 6, 8, 9, 16, 18], 1), ([3, 5, 6, 13, 15, 20], -1)]
    [([0, 1, 2, 10, 11, 16], -1), ([1, 6, 7, 8, 16, 17], 1), ([3, 4, 5, 13, 14, 19], -1)]
    [([0, 2, 9, 11, 18, 20], 1), ([0, 8, 10, 11, 19, 20], 1), ([2, 3, 5, 12, 14, 21], -1), ([0, 2, 13, 14, 15, 17], 1), ([0, 5, 7, 8, 15, 17], 1)]
    63059 479808 = true := by decide

theorem verified_d4_p3_k23 : verifyStage3D4P3 23 25 144 [(1, 1), (-1, 68), (-1, 98)] 3332 (3332) (-49) (-34) false true false
    [([0, 1, 3, 10, 12, 19], -1), ([0, 2, 3, 11, 12, 19], -1), ([0, 4, 6, 13, 15, 22], -1), ([0, 2, 12, 14, 15, 16], -1), ([1, 6, 8, 9, 16, 18], 1)]
    [([0, 1, 2, 10, 11, 16], -1), ([0, 4, 5, 13, 14, 22], -1), ([1, 6, 7, 8, 16, 17], 1)]
    [([0, 2, 9, 11, 18, 20], 1), ([0, 8, 10, 11, 19, 20], 1), ([2, 3, 5, 12, 14, 21], -1), ([0, 2, 13, 14, 15, 17], 1), ([0, 5, 7, 8, 15, 17], 1)]
    63059 479808 = true := by decide

-- ============================================================================
-- B. D=4 PERIOD-2 CHARGED UNEQUAL-INTERVAL ENGINE (k = 10, 11, 12, U_max = 1/9)
-- ============================================================================
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- Proof that the 512-element box (8, 4, 2, 1, 8) spans the exact same mod-8 word set
    as the full (8, 8, 8, 8, 8) Newton basis on all even positions i = 2r (r = 0..5): -/
theorem d4_p2_mod8_span_reduction :
    [0, 1, 2, 3, 4, 5].all (fun r =>
      (4 * binomNat (2 * r) 1) % 8 == 0 &&
      (2 * binomNat (2 * r) 2) % 8 == (binomNat (2 * r) 1) % 8 &&
      (binomNat (2 * r) 3) % 8 == (0 + 0 * binomNat (2 * r) 1 + 0 * binomNat (2 * r) 2 + 4 * binomNat (2 * r) 4) % 8) = true := by decide

def baseEvenD4Mod8 (i : Nat) : Nat :=
  let v : Int := 1 - Int.ofNat (binomNat i 1) + 2 * Int.ofNat (binomNat i 2)
                 - 4 * Int.ofNat (binomNat i 3) + 8 * Int.ofNat (binomNat i 4)
  (((v - 1) / 16).emod 8).toNat

def buildChargedD4P2_19 (k : Nat) (nd : List Nat) (sgn : Int) : Option (Int × List (Nat × Int)) :=
  if !(strictlySorted6 nd k) || (sgn != 1 && sgn != -1) then none
  else
    let dens := lagrangeDenoms nd
    let P := prodList dens
    let weights := [0, 1, 2, 3, 4, 5].map (fun j =>
      let s := if j % 2 == 0 then sgn else -sgn
      s * (P / nthInt dens j))
    let pairs := [0, 1, 2, 3, 4, 5].map (fun j => (nthNat nd j, nthInt weights j))
    let hiTerms := (pairs.filter (fun p => p.1 % 2 == 0 && 0 < p.2)).map (fun p => (p.1 / 2, p.2))
    if hiTerms.isEmpty then none
    else
      let oddPos := pairs.foldl (fun acc p => if p.1 % 2 == 1 && 0 < p.2 then acc + p.2 else acc) 0
      let evenNeg := pairs.foldl (fun acc p => if p.1 % 2 == 0 && p.2 < 0 then acc - p.2 else acc) 0
      some (16 * oddPos + 9 * evenNeg, hiTerms)

def verifyStage3D4P2_19 (k : Nat) (caps : List (Int × Nat)) (scaleC : Int) (cs : List Int)
    (bank : List (List Nat × Int)) (rhoNum : Int) (rhoDen : Nat) : Bool :=
  let parsed := bank.map (fun t => buildChargedD4P2_19 k t.1 t.2)
  if parsed.any Option.isNone then false
  else
    let tests := parsed.filterMap id
    let capsOk := (caps.length == 8) && (cs.length == 8) && (0 < scaleC) &&
      [0, 1, 2, 3, 4, 5, 6, 7].all (fun j =>
        let c := caps.getD j (0, 1)
        (0 < c.2) && (c.1 ≤ Int.ofNat c.2) && (nthInt cs j * Int.ofNat c.2 == c.1 * scaleC) &&
        (0 < 9 * Int.ofNat c.2 + 7 * c.1))
    let sumScaled := cs.foldl (· + ·) 0
    let densOk := (72 * scaleC + 7 * sumScaled) * Int.ofNat rhoDen == rhoNum * (1152 * scaleC)
    let nEv := (k + 1) / 2
    let evens := (List.range nEv).map (fun r => 2 * r)
    let bases := evens.map baseEvenD4Mod8
    let c1 := evens.map (fun i => binomNat i 1 % 8)
    let c2 := evens.map (fun i => binomNat i 2 % 8)
    let c4 := evens.map (fun i => binomNat i 4 % 8)
    let idxs := List.range nEv
    let all512Ok :=
      [0, 1, 2, 3, 4, 5, 6, 7].all (fun a0 =>
        [0, 1, 2, 3].all (fun a1 =>
          [0, 1].all (fun a2 =>
            [0, 1, 2, 3, 4, 5, 6, 7].all (fun a4 =>
              let w := idxs.map (fun t =>
                (nthNat bases t + a0 + a1 * nthNat c1 t + a2 * nthNat c2 t + a4 * nthNat c4 t) % 8)
              tests.any (fun tc =>
                7 * tc.2.foldl (fun acc iv => acc + iv.2 * nthInt cs (nthNat w iv.1)) 0 + scaleC * tc.1 ≤ 0)))))
    capsOk && densOk && all512Ok

theorem verified_d4_p2_k10 : verifyStage3D4P2_19 10 [(1, 1), (-5, 56), (1, 276), (-5, 56), (-7, 25), (-5, 56), (-46, 289), (-5, 56)] 27917400 [27917400, -2492625, 101150, -2492625, -7816872, -2492625, -4443600, -2492625]
    [([0, 1, 2, 3, 8, 9], 1), ([0, 3, 4, 5, 8, 9], 1), ([0, 1, 4, 5, 6, 7], 1), ([0, 1, 6, 7, 8, 9], 1), ([1, 2, 5, 6, 7, 9], -1), ([0, 1, 2, 3, 6, 7], 1), ([0, 1, 4, 7, 8, 9], 1)]
    146468989 2297203200 = true := by decide

theorem verified_d4_p2_k11 : verifyStage3D4P2_19 11 [(-1, 498), (-111, 494), (0, 1), (-1, 151), (-1, 498), (1, 1), (0, 1), (11, 466)] 4327720098 [-8690201, -972422937, 0, -28660398, -8690201, 4327720098, 0, 102156483]
    [([0, 1, 4, 7, 8, 9], 1), ([1, 2, 3, 6, 9, 10], -1), ([0, 1, 2, 3, 8, 9], 1), ([1, 2, 3, 4, 5, 10], -1), ([0, 5, 6, 7, 8, 9], 1), ([0, 1, 4, 5, 6, 9], 1), ([0, 3, 4, 5, 8, 9], 1), ([1, 2, 5, 6, 7, 10], -1), ([1, 4, 5, 6, 7, 10], -1), ([2, 3, 4, 5, 6, 7], 1), ([0, 1, 2, 3, 4, 9], 1), ([0, 1, 2, 3, 6, 9], 1), ([1, 2, 5, 8, 9, 10], -1), ([1, 4, 7, 8, 9, 10], -1), ([1, 6, 7, 8, 9, 10], -1)]
    83868934241 1246383388224 = true := by decide

theorem verified_d4_p2_k12 : verifyStage3D4P2_19 12 [(1, 1), (0, 1), (1, 1), (-1, 175), (-7, 33), (0, 1), (-7, 33), (-1, 175)] 5775 [5775, 0, 5775, -33, -1225, 0, -1225, -33]
    [([0, 3, 4, 5, 8, 9], 1), ([1, 2, 5, 6, 7, 10], -1), ([0, 1, 2, 3, 10, 11], 1), ([0, 1, 6, 9, 10, 11], 1), ([0, 1, 6, 7, 8, 9], 1), ([0, 2, 7, 8, 9, 11], -1), ([0, 3, 4, 5, 6, 7], 1), ([1, 2, 3, 4, 5, 10], -1)]
    34217 475200 = true := by decide

-- ============================================================================
-- C. D=2 PERIOD-5 ZERO-CHARGE UNEQUAL-INTERVAL ENGINE (k = 15..25, U_max = 11/24)
-- ============================================================================
def baseVP5 (idx : Nat) : Nat :=
  match idx % 5 with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 2 | _ => 0

def dfNegMod5 (isPlus : Bool) (idx : Nat) : Nat :=
  -- -baseDf3P5 mod 5: baseDf3P5 = [-1, 0, 1, -1, 1], so -df mod 5 = [1, 0, 4, 1, 4] (plus) or [4, 0, 1, 4, 1] (minus)
  match idx % 5 with
  | 0 => if isPlus then 1 else 4
  | 1 => 0
  | 2 => if isPlus then 4 else 1
  | 3 => if isPlus then 1 else 4
  | _ => if isPlus then 4 else 1

def genWordD2P5Aux (d0 d1 d2 d3 d4 : Nat) : Nat → Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, _, acc => acc.reverse
  | rem + 1, idx, w0, w1, w2, acc =>
      let df := match idx % 5 with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => d4
      let nxt := (w0 + 2 * w1 + 3 * w2 + df) % 5
      genWordD2P5Aux d0 d1 d2 d3 d4 rem (idx + 1) w1 w2 nxt (nxt :: acc)

def checkAll125D2P5 (k r : Nat) (isPlus : Bool) (c0 c1 c2 c3 c4 : Int)
    (bank : List (Nat × Nat × Nat × Nat)) : Bool :=
  let vAt (i : Nat) : Nat := let b := baseVP5 (i + 5 - r); if isPlus then b else 2 - b
  let bankOk := bank.all (fun t =>
    let (l, h, i, j) := t
    l < i && i < h && h < k && j < k && (j < l || h < j) &&
    vAt l == 0 && vAt h == 0 && vAt i == 2 && vAt j == 2)
  -- Precompute integer coefficients (c1, c2, i, j) ONCE!
  let pre := bank.map (fun t =>
    let (l, h, i, j) := t
    let w1 : Int := (Int.ofNat j - Int.ofNat l) * (Int.ofNat j - Int.ofNat h)
    let w2 : Int := (Int.ofNat i - Int.ofNat l) * (Int.ofNat h - Int.ofNat i)
    (w1, w2, i, j))
  let d0 := dfNegMod5 isPlus (5 - r)
  let d1 := dfNegMod5 isPlus (6 - r)
  let d2 := dfNegMod5 isPlus (7 - r)
  let d3 := dfNegMod5 isPlus (8 - r)
  let d4 := dfNegMod5 isPlus (9 - r)
  let capAt (v : Nat) : Int := match v with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4
  let steps := k - 3
  bankOk &&
    [0, 1, 2, 3, 4].all (fun s0 =>
      [0, 1, 2, 3, 4].all (fun s1 =>
        [0, 1, 2, 3, 4].all (fun s2 =>
          let w := genWordD2P5Aux d0 d1 d2 d3 d4 steps 0 s0 s1 s2 [s2, s1, s0]
          pre.any (fun q => q.1 * capAt (nthNat w q.2.2.1) + q.2.1 * capAt (nthNat w q.2.2.2) ≤ 0))))

def verifyStage2D2P5_1124 (k : Nat) (caps : List (Int × Nat)) (scaleC : Int) (c0 c1 c2 c3 c4 : Int)
    (f0 f1 f2 f3 f4 : Bool) (b0 b1 b2 b3 b4 : List (Nat × Nat × Nat × Nat))
    (rhoNum : Int) (rhoDen : Nat) : Bool :=
  let validJ := !((f0 && f1 && f2 && f3 && f4) || (!f0 && !f1 && !f2 && !f3 && !f4))
  let cs := [c0, c1, c2, c3, c4]
  let capsOk := (caps.length == 5) && (0 < scaleC) &&
    [0, 1, 2, 3, 4].all (fun j =>
      let c := caps.getD j (0, 1)
      (0 < c.2) && (c.1 ≤ Int.ofNat c.2) && (nthInt cs j * Int.ofNat c.2 == c.1 * scaleC) &&
      (0 < 48 * Int.ofNat c.2 + 7 * c.1))
  let densOk := (240 * scaleC + 7 * (c0 + c1 + c2 + c3 + c4)) * Int.ofNat rhoDen == rhoNum * (600 * scaleC)
  validJ && capsOk && densOk &&
    checkAll125D2P5 k 0 f0 c0 c1 c2 c3 c4 b0 &&
    checkAll125D2P5 k 1 f1 c0 c1 c2 c3 c4 b1 &&
    checkAll125D2P5 k 2 f2 c0 c1 c2 c3 c4 b2 &&
    checkAll125D2P5 k 3 f3 c0 c1 c2 c3 c4 b3 &&
    checkAll125D2P5 k 4 f4 c0 c1 c2 c3 c4 b4

theorem verified_d2_p5_k15 : verifyStage2D2P5_1124 15 [(1, 1), (1, 1), (0, 1), (-3, 32), (-1, 54)] 864 (864) (864) (0) (-81) (-16) true false false false false
    [(1, 4, 2, 13), (9, 14, 12, 3), (11, 14, 13, 2)]
    [(4, 8, 5, 12), (3, 13, 10, 0), (4, 8, 7, 0), (3, 8, 5, 2)]
    [(0, 4, 1, 8), (5, 9, 6, 13), (10, 14, 11, 6)]
    [(0, 5, 2, 14), (6, 10, 7, 14), (6, 10, 9, 2), (0, 5, 4, 7)]
    [(1, 6, 5, 13), (1, 11, 10, 0), (1, 6, 5, 8)]
    218777 518400 = true := by decide

theorem verified_d2_p5_k16 : verifyStage2D2P5_1124 16 [(1, 1), (1, 1), (0, 1), (-3, 32), (-1, 54)] 864 (864) (864) (0) (-81) (-16) true false false false false
    [(1, 4, 2, 13), (9, 14, 12, 3), (11, 14, 13, 2)]
    [(3, 8, 7, 15), (3, 13, 12, 2), (3, 8, 7, 10)]
    [(0, 4, 1, 8), (5, 9, 6, 13), (10, 14, 11, 6)]
    [(0, 5, 2, 14), (6, 10, 7, 14), (6, 10, 9, 2), (0, 5, 4, 7)]
    [(1, 6, 3, 15), (6, 11, 8, 0), (2, 6, 5, 10), (1, 6, 3, 0)]
    218777 518400 = true := by decide

theorem verified_d2_p5_k17 : verifyStage2D2P5_1124 17 [(1, 1), (-2, 7), (1, 1), (1, 1), (-13, 32)] 224 (224) (-64) (224) (224) (-91) true true false true false
    [(1, 4, 2, 7), (1, 9, 7, 13), (6, 14, 12, 2)]
    [(0, 5, 3, 8), (0, 10, 8, 14), (0, 12, 4, 13)]
    [(0, 4, 1, 6), (0, 15, 8, 16), (0, 9, 6, 11)]
    [(2, 7, 5, 10), (2, 12, 10, 16), (2, 14, 6, 15)]
    [(1, 6, 3, 10), (6, 16, 13, 0), (1, 6, 5, 8), (6, 16, 15, 0), (1, 16, 8, 0)]
    8197 19200 = true := by decide

theorem verified_d2_p5_k18 : verifyStage2D2P5_1124 18 [(1, 1), (-1, 14), (1, 1), (-10, 37), (1, 1)] 518 (518) (-37) (518) (-140) (518) true true true false false
    [(1, 4, 2, 8), (1, 9, 7, 17), (9, 14, 12, 2)]
    [(0, 5, 3, 13), (7, 10, 8, 3), (10, 15, 13, 3)]
    [(1, 6, 4, 14), (8, 11, 9, 0), (11, 16, 14, 0)]
    [(0, 5, 2, 12), (10, 15, 12, 2), (0, 16, 7, 17)]
    [(1, 6, 3, 13), (11, 16, 13, 0), (1, 6, 5, 10), (7, 16, 15, 0), (1, 17, 8, 0)]
    6379 14800 = true := by decide

theorem verified_d2_p5_k19 : verifyStage2D2P5_1124 19 [(1, 1), (-2, 7), (1, 1), (1, 1), (0, 1)] 7 (7) (-2) (7) (7) (0) true true false true false
    [(1, 4, 2, 12), (1, 9, 7, 17), (1, 4, 3, 12), (1, 9, 8, 12), (1, 14, 13, 17)]
    [(0, 5, 3, 13), (0, 10, 8, 18), (0, 5, 4, 13), (0, 10, 9, 13), (0, 15, 14, 18)]
    [(0, 4, 3, 8), (0, 14, 13, 18), (0, 4, 1, 18), (0, 14, 11, 18), (0, 15, 8, 16)]
    [(2, 7, 5, 15), (2, 12, 10, 16), (2, 17, 15, 0), (4, 12, 11, 1), (2, 7, 6, 10)]
    [(1, 6, 5, 10), (6, 16, 15, 3), (1, 16, 8, 0), (1, 16, 15, 18), (1, 11, 8, 13)]
    259 600 = true := by decide

theorem verified_d2_p5_k20 : verifyStage2D2P5_1124 20 [(1, 1), (1, 1), (1, 1), (0, 1), (-2, 51)] 51 (51) (51) (51) (0) (-2) true false false false false
    [(1, 4, 2, 13), (11, 14, 12, 3), (14, 19, 17, 3), (1, 4, 2, 7), (1, 14, 13, 17), (14, 19, 18, 2)]
    [(4, 8, 5, 15), (9, 13, 10, 2), (3, 18, 15, 0), (3, 8, 7, 10), (8, 13, 12, 0)]
    [(0, 4, 1, 11), (5, 9, 6, 16), (0, 4, 3, 11), (0, 9, 8, 11), (9, 14, 13, 1)]
    [(0, 5, 4, 19), (6, 10, 9, 17), (10, 15, 14, 2), (0, 10, 9, 12), (6, 10, 7, 17)]
    [(2, 6, 3, 13), (7, 11, 8, 18), (1, 6, 5, 13), (1, 11, 10, 13), (1, 16, 13, 0)]
    13297 30600 = true := by decide

theorem verified_d2_p5_k21 : verifyStage2D2P5_1124 21 [(1, 1), (1, 1), (1, 1), (-1, 39), (0, 1)] 39 (39) (39) (39) (-1) (0) true false false false false
    [(1, 4, 2, 13), (11, 14, 12, 3), (16, 19, 17, 2), (1, 9, 7, 12), (1, 4, 2, 8), (1, 4, 2, 18), (1, 4, 3, 12)]
    [(4, 8, 5, 20), (9, 13, 10, 0), (3, 18, 15, 0)]
    [(0, 4, 1, 16), (5, 9, 6, 18), (10, 14, 11, 1), (0, 9, 6, 13), (5, 9, 8, 18)]
    [(1, 5, 2, 17), (6, 10, 7, 19), (11, 15, 12, 2), (0, 10, 7, 14), (6, 10, 9, 19)]
    [(2, 6, 3, 18), (7, 11, 8, 20), (12, 16, 13, 0), (1, 11, 8, 0), (1, 6, 5, 8)]
    2543 5850 = true := by decide

theorem verified_d2_p5_k22 : verifyStage2D2P5_1124 22 [(1, 1), (0, 1), (1, 1), (-1, 54), (1, 1)] 54 (54) (0) (54) (-1) (54) true true false false false
    [(1, 4, 3, 18), (16, 19, 17, 2), (1, 9, 8, 12), (6, 9, 7, 18), (11, 14, 13, 2)]
    [(0, 5, 4, 19), (17, 20, 18, 3), (0, 10, 9, 13), (7, 10, 8, 19), (12, 15, 14, 3)]
    [(0, 4, 1, 21), (15, 19, 16, 3), (0, 9, 6, 11), (0, 14, 11, 16)]
    [(1, 5, 2, 19), (16, 20, 17, 4), (0, 10, 7, 12), (0, 15, 12, 17), (0, 5, 2, 9), (0, 5, 4, 19)]
    [(16, 21, 20, 0), (2, 6, 5, 18), (1, 11, 10, 15), (1, 6, 5, 10)]
    14087 32400 = true := by decide

theorem verified_d2_p5_k23 : verifyStage2D2P5_1124 23 [(1, 1), (1, 1), (1, 1), (-19, 21), (1, 1)] 21 (21) (21) (21) (-19) (21) true false false false false
    [(1, 4, 2, 7), (1, 9, 7, 12), (1, 11, 3, 12), (1, 16, 3, 17), (1, 19, 7, 22)]
    [(3, 8, 5, 0), (3, 9, 5, 10), (3, 14, 5, 15), (3, 18, 7, 20), (3, 19, 10, 0)]
    [(0, 4, 1, 6), (0, 9, 6, 11), (0, 10, 3, 11), (0, 14, 6, 16), (0, 19, 3, 21)]
    [(0, 5, 2, 7), (0, 6, 2, 7), (0, 11, 2, 12), (0, 15, 4, 17), (0, 20, 4, 22)]
    [(1, 6, 3, 8), (1, 7, 3, 8), (1, 12, 3, 13), (1, 16, 5, 18), (1, 6, 5, 0), (1, 7, 3, 0), (1, 11, 10, 0), (1, 16, 15, 0), (1, 17, 8, 20)]
    157 360 = true := by decide

theorem verified_d2_p5_k24 : verifyStage2D2P5_1124 24 [(1, 1), (1, 1), (1, 1), (-7, 33), (1, 1)] 33 (33) (33) (33) (-7) (33) true false false false false
    [(1, 4, 2, 7), (1, 9, 7, 17), (1, 14, 12, 22), (1, 21, 12, 22), (9, 19, 17, 2)]
    [(3, 8, 5, 12), (3, 13, 10, 20), (8, 18, 15, 0), (8, 23, 20, 0), (3, 8, 7, 0), (3, 13, 12, 0), (3, 18, 17, 0), (3, 23, 12, 2), (3, 23, 22, 0)]
    [(0, 4, 1, 8), (0, 9, 6, 16), (0, 14, 11, 23), (0, 20, 11, 21), (9, 19, 16, 1)]
    [(0, 5, 2, 9), (0, 10, 7, 17), (0, 21, 9, 22), (5, 15, 12, 22), (10, 20, 17, 2)]
    [(1, 6, 3, 10), (1, 11, 8, 18), (1, 22, 10, 23), (6, 16, 13, 23), (11, 21, 18, 0)]
    1759 3960 = true := by decide

theorem verified_d2_p5_k25 : verifyStage2D2P5_1124 25 [(1, 1), (1, 1), (1, 1), (-11, 54), (1, 1)] 54 (54) (54) (54) (-11) (54) true false false false false
    [(1, 4, 2, 7), (1, 9, 7, 17), (1, 14, 12, 22), (9, 19, 17, 2), (9, 24, 22, 2)]
    [(3, 8, 5, 12), (3, 13, 10, 20), (8, 18, 15, 0), (8, 23, 20, 0), (3, 8, 7, 0), (3, 13, 12, 0), (3, 18, 17, 0), (3, 23, 22, 0), (3, 24, 12, 2)]
    [(0, 4, 1, 8), (0, 9, 6, 16), (0, 14, 11, 23), (9, 19, 16, 1), (9, 24, 21, 1)]
    [(0, 5, 2, 9), (0, 10, 7, 17), (0, 15, 12, 24), (0, 21, 9, 22), (10, 20, 17, 2)]
    [(1, 6, 3, 10), (1, 11, 8, 18), (1, 22, 10, 23), (6, 16, 13, 23), (11, 21, 18, 0)]
    2879 6480 = true := by decide

-- ============================================================================
-- D. D=16 THIN-SET EXPONENTS (Proposition prop:thin for k=19..31 + k=21 1,330 rays)
-- ============================================================================
/-- Only these eight triples need the separate direction test. -/
def requiresDirections (k t r : Nat) : Bool :=
  t == 1 && (((k == 21 || k == 22) && r == 7) ||
    ((k == 23 || k == 24) && (r == 5 || r == 6)) ||
    ((k == 25 || k == 26) && r == 5))

/-- Every r, including those strictly below the pigeonhole bound, is tested.
The Boolean flag delegates only the listed triples to the direction argument. -/
def checkPropThinD16 (k : Nat) (gNum gDen : Nat) (allowRank1 : Bool) : Bool :=
  k ≥ 19 && k ≤ 31 && 0 < gDen && gNum ≤ gDen &&
  (List.range (k - 17)).all (fun t0 =>
    let t := t0 + 1
    let mMin := (k - 16 + t) / (t + 1)
    let rMax := t + 1 + 16 / mMin
    (List.range (rMax - (t + 1))).all (fun offset =>
      let r := t + 2 + offset
      decide ((r - t - 1) * gDen ≤ gNum * (r - 1)) ||
        (allowRank1 && requiresDirections k t r)))

theorem rankOneBoundary :
    checkPropThinD16 23 8 11 false = false ∧
    checkPropThinD16 24 8 11 false = false ∧
    checkPropThinD16 23 6 10 true = false ∧
    checkPropThinD16 24 6 10 true = false ∧
    checkPropThinD16 23 8 0 true = false := by decide

/-- The support condition is supplied by the rational rank argument in the paper. -/
theorem sevenBlocks {k a b c d e f g : Nat} (hk : k = 21 ∨ k = 22)
    (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (de : d ≤ e) (ef : e ≤ f) (fg : f ≤ g)
    (total : a+b+c+d+e+f+g = k) (support : k ≤ a+b+16) :
    b = 3 ∧ c = 3 := by omega

theorem sixBlocks {k a b c d e f : Nat} (hk : k = 23 ∨ k = 24)
    (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (ef : e ≤ f)
    (total : a+b+c+d+e+f = k) (support : k ≤ a+b+16) :
    b = 4 ∧ c = 4 := by omega

def repeatedFourOrFive (a b : Nat) : Prop := a = b ∧ (a = 4 ∨ a = 5)

theorem fiveBlocks {k a b c d e : Nat} (hk : k = 23 ∨ k = 24)
    (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e)
    (total : a+b+c+d+e = k) (support : k ≤ a+b+16) :
    repeatedFourOrFive a b ∨ repeatedFourOrFive b c ∨
    repeatedFourOrFive c d ∨ repeatedFourOrFive d e := by
  unfold repeatedFourOrFive
  omega

theorem fiveBlocksLong {k a b c d e : Nat} (hk : k = 25 ∨ k = 26)
    (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e)
    (total : a+b+c+d+e = k) (support : k ≤ a+b+16) :
    b = 5 ∧ c = 5 := by omega

theorem prop_thin_d16_all_k19_31 :
    checkPropThinD16 19 8 9 false = true ∧
    checkPropThinD16 20 8 9 false = true ∧
    checkPropThinD16 21 4 5 true  = true ∧
    checkPropThinD16 22 4 5 true  = true ∧
    checkPropThinD16 23 8 11 true = true ∧
    checkPropThinD16 24 8 11 true = true ∧
    checkPropThinD16 25 5 7 true  = true ∧
    checkPropThinD16 26 2 3 true  = true ∧
    checkPropThinD16 27 2 3 false = true ∧
    checkPropThinD16 28 2 3 false = true ∧
    checkPropThinD16 29 2 3 false = true ∧
    checkPropThinD16 30 2 3 false = true ∧
    checkPropThinD16 31 2 3 false = true := by decide

def c17 (j : Nat) : Int :=
  match j with
  | 0 => -1 | 1 => 17 | 2 => -136 | 3 => 680 | 4 => -2380 | 5 => 6188
  | 6 => -12376 | 7 => 19448 | 8 => -24310 | 9 => 24310 | 10 => -19448
  | 11 => 12376 | 12 => -6188 | 13 => 2380 | 14 => -680 | 15 => 136
  | 16 => -17 | 17 => 1 | _ => 0

def d17Col (r c : Nat) : Int := if r ≤ c && c - r ≤ 17 then c17 (c - r) else 0

def normRay4 (v0 v1 v2 v3 : Int) : Int × Int × Int × Int :=
  let g := Nat.gcd (Nat.gcd v0.natAbs v1.natAbs) (Nat.gcd v2.natAbs v3.natAbs)
  let gi : Int := if g == 0 then 1 else Int.ofNat g
  let a0 := v0 / gi; let a1 := v1 / gi; let a2 := v2 / gi; let a3 := v3 / gi
  let s : Int := if a0 != 0 then (if 0 < a0 then 1 else -1)
    else if a1 != 0 then (if 0 < a1 then 1 else -1)
    else if a2 != 0 then (if 0 < a2 then 1 else -1)
    else (if 0 < a3 then 1 else -1)
  (s * a0, s * a1, s * a2, s * a3)

def rayLt (x y : Int × Int × Int × Int) : Bool :=
  if x.1 != y.1 then x.1 < y.1
  else if x.2.1 != y.2.1 then x.2.1 < y.2.1
  else if x.2.2.1 != y.2.2.1 then x.2.2.1 < y.2.2.1
  else x.2.2.2 < y.2.2.2

/-- 100% structurally recursive insertion sort (tiny buckets <= 59 elements, ZERO WellFounded.fix!). -/
def insertSorted (x : Int × Int × Int × Int) : List (Int × Int × Int × Int) → List (Int × Int × Int × Int)
  | [] => [x]
  | y :: ys => if rayLt x y then x :: y :: ys else y :: insertSorted x ys

def sortRays : List (Int × Int × Int × Int) → List (Int × Int × Int × Int)
  | [] => []
  | x :: xs => insertSorted x (sortRays xs)

def strictlyIncreasingRays : List (Int × Int × Int × Int) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => rayLt x y && strictlyIncreasingRays (y :: rest)

/-- 5-bit binary trie (32 buckets, max depth 5!) merged per-(i,j) so kernel call depth stays < 25. -/
inductive RayTrie where
  | leaf (xs : List (Int × Int × Int × Int))
  | node (l r : RayTrie)

def emptyTrie : Nat → RayTrie
  | 0 => .leaf []
  | d + 1 => .node (emptyTrie d) (emptyTrie d)

def insertTrie : Nat → Nat → (Int × Int × Int × Int) → RayTrie → RayTrie
  | 0, _, x, .leaf xs => .leaf (x :: xs)
  | 0, _, _, t => t
  | b + 1, h, x, .node l r =>
      if h % 2 == 0 then .node (insertTrie b (h / 2) x l) r
      else .node l (insertTrie b (h / 2) x r)
  | _ + 1, _, x, .leaf xs => .leaf (x :: xs)

def mergeTrie : RayTrie → RayTrie → RayTrie
  | .leaf xs, .leaf ys => .leaf (xs ++ ys)
  | .node l1 r1, .node l2 r2 => .node (mergeTrie l1 l2) (mergeTrie r1 r2)
  | t, _ => t

def verifyTrie : RayTrie → Bool × Nat
  | .leaf xs =>
      let nonZero := xs.all (fun r => r != (0, 0, 0, 0))
      let sorted := sortRays xs
      (nonZero && strictlyIncreasingRays sorted, xs.length)
  | .node l r =>
      let (okL, nL) := verifyTrie l
      let (okR, nR) := verifyTrie r
      (okL && okR, nL + nR)

def trieForIJ (i j : Nat) : RayTrie :=
  (List.range (20 - j)).foldl (fun acc dl =>
    let l := j + 1 + dl
    let r := normRay4 (d17Col 0 i + d17Col 0 j + d17Col 0 l)
                      (d17Col 1 i + d17Col 1 j + d17Col 1 l)
                      (d17Col 2 i + d17Col 2 j + d17Col 2 l)
                      (d17Col 3 i + d17Col 3 j + d17Col 3 l)
    let h := (r.1.natAbs + 3 * r.2.1.natAbs + 7 * r.2.2.1.natAbs + 11 * r.2.2.2.natAbs) % 32
    insertTrie 5 h r acc) (emptyTrie 5)

def trieForI (i : Nat) : RayTrie :=
  (List.range (20 - i)).foldl (fun acc dj => mergeTrie acc (trieForIJ i (i + 1 + dj))) (emptyTrie 5)

def verifyK21Delta17Rays : Bool :=
  let trie := (List.range 19).foldl (fun acc i => mergeTrie acc (trieForI i)) (emptyTrie 5)
  let (ok, tot) := verifyTrie trie
  ok && (tot == 1330)

set_option maxHeartbeats 1200000 in
theorem verified_k21_delta17_1330_rays : verifyK21Delta17Rays = true := by decide

end CyclotomicCascade.UnequalCerts

end
