module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- All 9 exact integer Bezout polynomial identities A_p(z) R_p(z) + B_p(z) Phi_p(z) = 1 in Z[z].

public import CyclotomicCascade.BezoutAndSplitting

@[expose] public section

namespace CyclotomicCascade.BezoutData

open CyclotomicCascade
open CyclotomicCascade.BezoutAndSplitting

def allBezoutVerified : Bool :=
  checkBezout [1] [1, 1, 1] [0, -1] [1, 1] &&
  checkBezout [0, -1] [1, 1] [1] [1, 1, 1] &&
  checkBezout [1] [1, 2, 3, 3, 3, 2, 1] [0, -2, -1, -2, -1, -1] [1, 1] &&
  checkBezout [-1, -1] [1, 2, 2, 2, 2, 1] [2, 1, 1, 2, 1] [1, 1, 1] &&
  checkBezout [1, -1, 1] [1, 2, 2, 1] [0, -1] [1, 1, 1, 1, 1] &&
  checkBezout [1] [1, 3, 6, 9, 12, 14, 15, 14, 12, 9, 6, 3, 1] [0, -3, -3, -6, -6, -8, -7, -7, -5, -4, -2, -1] [1, 1] &&
  checkBezout [-1, -1] [1, 3, 5, 7, 9, 10, 10, 9, 7, 5, 3, 1] [2, 2, 4, 6, 6, 7, 7, 5, 4, 3, 1] [1, 1, 1] &&
  checkBezout [-2, -2, 0, -3] [1, 3, 5, 6, 6, 6, 6, 5, 3, 1] [3, 5, 8, 9, 8, 9, 8, 6, 3] [1, 1, 1, 1, 1] &&
  checkBezout [3, 0, 3, 1, 1, 3] [1, 3, 5, 6, 6, 5, 3, 1] [-2, -7, -9, -10, -9, -7, -3] [1, 1, 1, 1, 1, 1, 1]

theorem all_9_bezout_identities_verified : allBezoutVerified = true := by decide

end CyclotomicCascade.BezoutData

end
