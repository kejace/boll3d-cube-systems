# Parametric Rigidity and Non-Autonomous Eight-Face 3D Cube Systems

Lean 4.36 formalization of *Parametric rigidity and non-autonomous eight-face three-dimensional cube systems* (`paper/boll3d-cube-systems.pdf`), packaged for Palomar Registry multi-kernel verification (`Lean 4.36` + `con-ron` + `nanoda`).

## Contents

- `Challenge.lean` — Self-contained Mathlib-only statements of nine flagship theorems (`Boll3DChallenge.thm_*`) covering the diagonal specialization bridge, the 10-dimensional eight-face bilinear Miwa cocycle-gauge torus, Date–Jimbo–Miwa discrete BKP, the smooth-at-diagonal non-gauge Miwa rule, degree-≤ 2 `(-,-,-)` parametric rigidity, unconditional `sBKP`-support polynomial rigidity (without `SL₂`), the signed-graph rainbow-tree theorem, the 4-parameter mixed `(Affine + EdgeQuad)` 3D Boll family, and the mixed `(sBKP + Miwa)` obstruction.
- `Solution.lean` — Kernel-verified proofs bridging to the full `Boll3DCubeSystems` library (`IntegrableSystems/Classification/O2Param/*` and `O2Face/*`).
- `paper/boll3d-cube-systems.{tex,pdf}` — Manuscript source and compiled PDF.
- `formalization.yaml`, `comparator.json`, `scripts/` — Palomar submission metadata and verification scripts.

## Verification

```bash
lake build Challenge Solution
python3 scripts/check-lean-sources.py .
ruby scripts/validate-formalization.rb formalization.yaml
bash scripts/verify-comparator.sh
```
