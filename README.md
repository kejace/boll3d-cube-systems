# Parametric Rigidity and Non-Autonomous Eight-Face 3D Cube Systems

Lean 4.36 formalization of *Parametric rigidity and non-autonomous eight-face three-dimensional cube systems* (`paper/boll3d-cube-systems.pdf`), packaged for Palomar Registry multi-kernel verification (`Lean 4.36` + `con-ron` + `nanoda`).

## Contents

- `Challenge.lean` — Self-contained Mathlib-only statements of twelve flagship theorems (`Boll3DChallenge.thm_*`) aligned with `paper/boll3d-cube-systems.pdf`:
  1. `thm_diag_specialization_bridge` (Theorem 2.2) — diagonal specialization bridge;
  2. `thm_miwa8_cocycle` (Theorem 5.2(i)) — 10-dimensional eight-face bilinear Miwa cocycle-gauge torus;
  3. `thm_djm_miwa` (Theorem 3.1(iii)) — Date–Jimbo–Miwa discrete BKP;
  4. `thm_smooth_diag_miwa` (Theorem 3.1(iii)) — smooth-at-diagonal non-gauge Miwa rule;
  5. `thm_deg2_reflNeg_dichotomy` (Theorem 3.2(ii)) — degree-≤ 2 `(-,-,-)` parametric rigidity;
  6. `thm_sbkp_support_poly_rigid` (Theorem 4.2(iii)) — unconditional `sBKP`-support polynomial rigidity (without `SL₂`);
  7. `thm_signed_graph_rainbow_tree` (Theorem 5.4(i)) — signed-graph rainbow-tree theorem;
  8. `thm_mixed_aff_edge` (Theorem 5.6(i)) — 4-parameter mixed `(Affine + EdgeQuad)` 3D Boll law;
  9. `thm_mixed_sbkp_miwa_obstruction` (Theorem 5.6(iii)) — mixed `(sBKP + Miwa)` `AABB` obstruction;
  10. `thm_untwisted_eightFace_exact_census` (Theorem 6.3(ii), via Proposition 6.1 and Theorem 6.2) — exact arbitrary-parameter untwisted eight-face census (`= 165` of `7^8 = 5,764,801` words over every characteristic-zero field);
  11. `thm_untwisted_oppositeEqual_exact_census` (Theorem 6.3(ii)) — exact arbitrary-parameter untwisted opposite-equal census (`= 39` of `7^4 = 2,401` words);
  12. `thm_vertex_caps_genericAgreeS` (Remark 6.4) — guarded-sector vertex-cap systems admitting all `7^4` lower label words.
- `Solution.lean` — Kernel-verified proofs bridging to the full `Boll3DCubeSystems` library (291 library modules under `IntegrableSystems/Classification/O2Param/*` and `O2Face/*`, 294 `.lean` files total).
- `paper/boll3d-cube-systems.{tex,pdf}` — Manuscript source and compiled PDF (20 pages).
- `formalization.yaml`, `comparator.json`, `scripts/` — Palomar submission metadata and verification scripts.

## Verification

```bash
lake build Challenge Solution
python3 scripts/check-lean-sources.py .
ruby scripts/validate-formalization.rb formalization.yaml
bash scripts/verify-comparator.sh
```
