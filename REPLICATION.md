# Replication Guide

## 1. Zero-Float Pure-Stdlib Python Verification (No External Dependencies)
Requires Python 3.9+ (uses only Python standard library: `fractions`, `json`, `math`, `itertools`).

```bash
python verify.py --controls
python verify_independent.py --controls
```

Expected result:
- `verify.py --controls`: `PRIMARY VERIFY PASS`, `9` Bézout identities, `718` peeling/mixed duals, `1,914` $D=2$ orbits, `217,414` $\Delta^{17}$ rays, `23` lengths certified, `6/6` negative controls rejected.
- `verify_independent.py --controls`: `BLIND INDEPENDENT VERIFY PASS`, identical counts via polynomial long division and big-integer repeated-squaring log2 bounds, `6/6` blind negative controls rejected.

Each program tests the following families. A direction is the primitive integer vector of seventeenth differences with the first nonzero entry positive. Comparisons are within a single length and subset size.

| Length | Rank-one block counts | Sorted size tuples | Subset sizes | Indicators |
|---:|:---|:---|:---|---:|
| 21 | 7 | 2 | 3 | 1,330 |
| 22 | 7 | 1 | 3 | 1,540 |
| 23 | 5, 6 | 9 + 1 | 4, 5 | 8,855 + 33,649 |
| 24 | 5, 6 | 6 + 1 | 4, 5 | 10,626 + 42,504 |
| 25 | 5 | 2 | 5 | 53,130 |
| 26 | 5 | 1 | 5 | 65,780 |

Control 5 injects a duplicate size-five direction at length 23 in the primary verifier and length 24 in the second. Both should report the injected collision.

## 2. Zero-Mathlib Lean 4.35.0 Formal Verification
Requires `elan` / Lean `v4.35.0` (automatically selected via `lean/lean-toolchain`). Zero Mathlib download required.

```bash
(cd lean && lake build && lake env lean -DwarningAsError=true VerifyAxioms.lean)
```

### T3 replay and falsification

After the build, run these commands from the repository root.

```sh
python lean/run_multi_kernel_audit.py --controls-only
(cd lean && lake env python3 -B check_t3.py)
```

Lean must first accept a clean theorem and reject the placeholder for the
specific expected reason. The [T3 probe](lean/T3Audit.lean) then checks
694 peeling duals, 24 mixed duals, their sum and the eleven test parameters.
The two altered probes must fail at the appropriate projections. A crashed
compiler or a missing import fails the test. See the [scope of the checks](STATEMENT_FIDELITY.md).

The optional multi-kernel driver writes a new result under
`lean/.lake/build/MULTI_KERNEL_CURRENT.json` and preserves the archived
`lean/MULTI_KERNEL_AUDIT.json`. Check the completion flag and each result.
An incompatible lean4lean header is recorded as a skip. The nanoda
allowlist contains propext, Classical.choice and Quot.sound.

The December 20 replay used the build and strict audit above. The previous multi-checker run applies to the December 16 version only. Optional full multi-checker audit (when `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, and `nanoda_bin` are installed alongside Lean 4.35.0):

```bash
python lean/run_multi_kernel_audit.py
```

## 3. Rebuilding the Preprint PDF
Requires Tectonic (`tectonic`) or any standard TeX Live distribution:

```bash
(cd paper && tectonic -X compile main.tex)
```

## 4. Checksum Verification
```bash
sha256sum -c CHECKSUMS.sha256
```

## Verify the tracked tree

Use a clean Linux checkout of the revision you intend to test. Run these commands from the repository root before rebuilding any artifacts.

```bash
set -euo pipefail
git ls-files -z -- ':!CHECKSUMS.sha256' | LC_ALL=C sort -z | xargs -0 -r sha256sum -- | diff -u CHECKSUMS.sha256 -
```

The comparison includes every tracked file except `CHECKSUMS.sha256` itself. A missing, duplicate, extra or altered entry changes the output. An empty diff and exit code zero mean that the contents agree. Verify the commit independently to establish provenance.
