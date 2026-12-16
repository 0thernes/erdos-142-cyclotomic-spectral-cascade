# Replication Guide

## 1. Zero-Float Pure-Stdlib Python Verification (No External Dependencies)
Requires Python 3.9+ (uses only Python standard library: `fractions`, `json`, `math`, `itertools`).

```bash
python verify.py --controls
python verify_independent.py --controls
```

Expected result:
- `verify.py --controls`: `PRIMARY VERIFY PASS`, `9` Bézout identities, `718` peeling/mixed duals, `1,914` $D=2$ orbits, `129,095` $\Delta^{17}$ rays, `23` lengths certified, `6/6` negative controls rejected.
- `verify_independent.py --controls`: `BLIND INDEPENDENT VERIFY PASS`, identical counts via polynomial long division and big-integer repeated-squaring log2 bounds, `6/6` blind negative controls rejected.

## 2. Zero-Mathlib Lean 4.35.0 Formal Verification
Requires `elan` / Lean `v4.35.0` (automatically selected via `lean/lean-toolchain`). Zero Mathlib download required.

```bash
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
```

Optional full multi-checker audit (when `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, and `nanoda_bin` are installed alongside Lean 4.35.0):

```bash
python lean/run_multi_kernel_audit.py
```

## 3. Rebuilding the Preprint PDF
Requires Tectonic (`tectonic`) or any standard TeX Live distribution:

```bash
cd paper
tectonic -X compile main.tex
```

## 4. Checksum Verification
```bash
sha256sum -c CHECKSUMS.sha256
```
