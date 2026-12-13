module

public import IntegrableSystems.Classification.O2Param.ParamDefs
public import IntegrableSystems.Classification.CubeTypeU0DeclAffine
public import IntegrableSystems.Classification.CubeTypeU0EdgeQuad
public import IntegrableSystems.Classification.CubeTypeHomQuarticBinomials
public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwist

/-!
# O2-P: Parametric Deformations Around the `IrrList` Families

Exact parametric 4-cube consistency (`GenericAgreeS (paramSystem P α)`) classifications for the
smooth-at-diagonal deformation families around the members of `IrrList`:

1. **Parameterized rank-one affine & essential affine (`paramAff`)**:
   * `paramAff_homogeneous_paramGenericAgreeOn`: arbitrary nonzero `p, q, r : A → K` with `c = 0`
     satisfy `ParamGenericAgreeOn` over every field `K`.
   * `paramAff_same_iff`: for `p = q = r = f` (nonzero) and arbitrary `c : A → A → A → K`, over
     any infinite field, `GenericAgreeS` holds iff `(1 + f (α 0)) * c (α 1) (α 2) (α 3)` equals
     `(1 + f (α 1)) * c (α 0) (α 2) (α 3)`, `(1 + f (α 2)) * c (α 0) (α 1) (α 3)`, and
     `(1 + f (α 3)) * c (α 0) (α 1) (α 2)`.
   * `paramAff_sign_arbitrary_const`: for `f = fun _ ↦ -1`, every `c` satisfies `ParamGenericAgree`.
2. **Parameterized edge quadrics (`paramEdge`)**:
   * `paramEdge_middle_iff`: exact iff `c (α 1) * (a (α 2) + b (α 2)) = c (α 2) * (a (α 1) + b (α 1))`
     over any infinite field.
   * `paramEdge_gen_paramGenericAgreeOn`, `paramEdge_exc_paramGenericAgree`, and the explicit
     non-middle obstruction `not_genericAgreeS_edgeQuad_nonMiddle`.
3. **Parameterized quartic binomials (`paramBinom`)**:
   * Exact iff characterizations for all seven agreeing supports `{4, 7, 9, 15, 22, 29, 33}`:
     `i = 15` is unconstrained; the other six impose exact square-equality constraints on face
     couplings `κ_f`.
4. **Directional Möbius gauges of `sBKP` and `sBKP^γ`**:
   * `paramSBKPScale_paramGenericAgreeOn`: directional scaling gauge of `sBKPc 0`.
   * `paramSBKPγScale_paramGenericAgreeOn`: directional scaling gauge of `sBKP^γ` for diagonal
     `γ = (μ, 0, 0, 1)`.
   * `paramSBKPTransl_paramGenericAgree`: directional translation gauge `x_v ↦ x_v + ∑_{k∈v} t(α_k)`
     of `sBKPc 0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Param

open Function Finset MvPolynomial IntegrableSystems.CubeType
open ConfluentSBKP O2ListLevelTwist QuarticBinomials

noncomputable section

variable {A K : Type*} [Field K]

/-! ## 1. Parameterized Rank-One Affine & Essential Affine -/

/-- Parameterized rank-one affine rule `u0AffPoly 1 (p a) (q b) (r d) (c a b d)`. -/
def paramAff (p q r : A → K) (c : A → A → A → K) : ParamRule A K :=
  fun a b d ↦ evalP (u0AffPoly 1 (p a) (q b) (r d) (c a b d))

theorem paramMultiAffine_paramAff (p q r : A → K) (c : A → A → A → K) :
    ParamMultiAffine (paramAff p q r c) :=
  fun a b d ↦ multiAffine_evalP (polyMA_u0AffPoly 1 (p a) (q b) (r d) (c a b d))

private theorem slope_u0AffPoly_one (p q r c : K) (f : Fin 8 → K) :
    slope (evalP (u0AffPoly 1 p q r c)) f = p * q * r := by
  simp [slope, evalP, u0AffPoly]

private theorem solve_u0AffPoly_one (p q r c : K) (f : Fin 8 → K) :
    solve (evalP (u0AffPoly 1 p q r c)) f =
      -(f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 + q * r * f 6 + c) /
        (p * q * r) := by
  rw [solve, slope_u0AffPoly_one]
  congr 1
  simp [evalP, u0AffPoly, update]

private theorem paramAff_regular {p q r : A → K} {c : A → A → A → K} {α : Fin 4 → A}
    (hp : ∀ i, p (α i) ≠ 0) (hq : ∀ i, q (α i) ≠ 0) (hr : ∀ i, r (α i) ≠ 0) (v : Initial K) :
    v.EightSlopeRegularS (paramSystem (paramAff p q r c) α) := by
  refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
  · change slope (evalP (u0AffPoly 1 _ _ _ _)) _ ≠ 0
    rw [slope_u0AffPoly_one]
    exact mul_ne_zero (mul_ne_zero (hp _) (hq _)) (hr _)
  · change slope (evalP (u0AffPoly 1 _ _ _ _)) _ ≠ 0
    rw [slope_u0AffPoly_one]
    exact mul_ne_zero (mul_ne_zero (hp _) (hq _)) (hr _)

private theorem aff_hom_agree_aux {p0 p1 q1 q2 r2 r3 : K}
    (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0)
    (x x1 x2 x3 x4 x12 x13 x14 x23 x24 x34 : K) :
    let L0 := -(x + p0 * x1 + q1 * x2 + r2 * x3 + p0 * q1 * x12 + p0 * r2 * x13 + q1 * r2 * x23) / (p0 * q1 * r2)
    let L1 := -(x + p0 * x1 + q1 * x2 + r3 * x4 + p0 * q1 * x12 + p0 * r3 * x14 + q1 * r3 * x24) / (p0 * q1 * r3)
    let L2 := -(x + p0 * x1 + q2 * x3 + r3 * x4 + p0 * q2 * x13 + p0 * r3 * x14 + q2 * r3 * x34) / (p0 * q2 * r3)
    let L3 := -(x + p1 * x2 + q2 * x3 + r3 * x4 + p1 * q2 * x23 + p1 * r3 * x24 + q2 * r3 * x34) / (p1 * q2 * r3)
    let T0 := -(x1 + p1 * x12 + q2 * x13 + r3 * x14 + p1 * q2 * L0 + p1 * r3 * L1 + q2 * r3 * L2) / (p1 * q2 * r3)
    let T1 := -(x2 + p0 * x12 + q2 * x23 + r3 * x24 + p0 * q2 * L0 + p0 * r3 * L1 + q2 * r3 * L3) / (p0 * q2 * r3)
    let T2 := -(x3 + p0 * x13 + q1 * x23 + r3 * x34 + p0 * q1 * L0 + p0 * r3 * L2 + q1 * r3 * L3) / (p0 * q1 * r3)
    let T3 := -(x4 + p0 * x14 + q1 * x24 + r2 * x34 + p0 * q1 * L1 + p0 * r2 * L2 + q1 * r2 * L3) / (p0 * q1 * r2)
    T0 = T1 ∧ T0 = T2 ∧ T0 = T3 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Homogeneous rank-one affine deformations**: for ANY three functions `p, q, r : A → K` with
`c = 0`, `paramAff p q r 0` satisfies `ParamGenericAgreeOn` on the nonzero locus over ANY field `K`. -/
theorem paramAff_homogeneous_paramGenericAgreeOn (p q r : A → K) :
    ParamGenericAgreeOn
      (fun α ↦ (∀ i, p (α i) ≠ 0) ∧ (∀ i, q (α i) ≠ 0) ∧ (∀ i, r (α i) ≠ 0))
      (paramAff p q r (fun _ _ _ ↦ 0)) := by
  intro α ⟨hp, hq, hr⟩
  refine ⟨1, one_ne_zero, fun z _ ↦ ⟨paramAff_regular hp hq hr _, ?_⟩⟩
  have key := aff_hom_agree_aux (hp 0) (hp 1) (hq 1) (hq 2) (hr 2) (hr 3)
    (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10)
  simpa only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
    Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, paramSystem, paramAff, lowerTriple, upperTriple,
    solve_u0AffPoly_one, face, initialOfCoords, Matrix.cons_val, add_zero] using key

private theorem aff_same_diff_aux {f0 f1 f2 f3 : K}
    (hf0 : f0 ≠ 0) (hf1 : f1 ≠ 0) (hf2 : f2 ≠ 0) (hf3 : f3 ≠ 0)
    (c0 c1 c2 c3 x x1 x2 x3 x4 x12 x13 x14 x23 x24 x34 : K) :
    let L0 := -(x + f0 * x1 + f1 * x2 + f2 * x3 + f0 * f1 * x12 + f0 * f2 * x13 + f1 * f2 * x23 + c0) / (f0 * f1 * f2)
    let L1 := -(x + f0 * x1 + f1 * x2 + f3 * x4 + f0 * f1 * x12 + f0 * f3 * x14 + f1 * f3 * x24 + c1) / (f0 * f1 * f3)
    let L2 := -(x + f0 * x1 + f2 * x3 + f3 * x4 + f0 * f2 * x13 + f0 * f3 * x14 + f2 * f3 * x34 + c2) / (f0 * f2 * f3)
    let L3 := -(x + f1 * x2 + f2 * x3 + f3 * x4 + f1 * f2 * x23 + f1 * f3 * x24 + f2 * f3 * x34 + c3) / (f1 * f2 * f3)
    let T0 := -(x1 + f1 * x12 + f2 * x13 + f3 * x14 + f1 * f2 * L0 + f1 * f3 * L1 + f2 * f3 * L2 + c3) / (f1 * f2 * f3)
    let T1 := -(x2 + f0 * x12 + f2 * x23 + f3 * x24 + f0 * f2 * L0 + f0 * f3 * L1 + f2 * f3 * L3 + c2) / (f0 * f2 * f3)
    let T2 := -(x3 + f0 * x13 + f1 * x23 + f3 * x34 + f0 * f1 * L0 + f0 * f3 * L2 + f1 * f3 * L3 + c1) / (f0 * f1 * f3)
    let T3 := -(x4 + f0 * x14 + f1 * x24 + f2 * x34 + f0 * f1 * L1 + f0 * f2 * L2 + f1 * f2 * L3 + c0) / (f0 * f1 * f2)
    T0 - T1 = -((1 + f0) * c3 - (1 + f1) * c2) / (f0 * f1 * f2 * f3) ∧
    T0 - T2 = -((1 + f0) * c3 - (1 + f2) * c1) / (f0 * f1 * f2 * f3) ∧
    T0 - T3 = -((1 + f0) * c3 - (1 + f3) * c0) / (f0 * f1 * f2 * f3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem paramAff_same_top_diffs {f : A → K} {c : A → A → A → K} {α : Fin 4 → A}
    (hf : ∀ i, f (α i) ≠ 0) (v : Initial K) :
    v.topS (paramSystem (paramAff f f f c) α) 0 -
        v.topS (paramSystem (paramAff f f f c) α) 1 =
      -((1 + f (α 0)) * c (α 1) (α 2) (α 3) - (1 + f (α 1)) * c (α 0) (α 2) (α 3)) /
        (f (α 0) * f (α 1) * f (α 2) * f (α 3)) ∧
    v.topS (paramSystem (paramAff f f f c) α) 0 -
        v.topS (paramSystem (paramAff f f f c) α) 2 =
      -((1 + f (α 0)) * c (α 1) (α 2) (α 3) - (1 + f (α 2)) * c (α 0) (α 1) (α 3)) /
        (f (α 0) * f (α 1) * f (α 2) * f (α 3)) ∧
    v.topS (paramSystem (paramAff f f f c) α) 0 -
        v.topS (paramSystem (paramAff f f f c) α) 3 =
      -((1 + f (α 0)) * c (α 1) (α 2) (α 3) - (1 + f (α 3)) * c (α 0) (α 1) (α 2)) /
        (f (α 0) * f (α 1) * f (α 2) * f (α 3)) := by
  obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
  have key := aff_same_diff_aux (hf 0) (hf 1) (hf 2) (hf 3)
    (c (α 0) (α 1) (α 2)) (c (α 0) (α 1) (α 3)) (c (α 0) (α 2) (α 3)) (c (α 1) (α 2) (α 3))
    x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄
  simpa only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
    Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, paramSystem, paramAff, lowerTriple, upperTriple,
    solve_u0AffPoly_one, face, Matrix.cons_val] using key

private theorem paramAff_same_suff {f : A → K} {c : A → A → A → K} {α : Fin 4 → A}
    (hf : ∀ i, f (α i) ≠ 0)
    (e1 : (1 + f (α 0)) * c (α 1) (α 2) (α 3) = (1 + f (α 1)) * c (α 0) (α 2) (α 3))
    (e2 : (1 + f (α 0)) * c (α 1) (α 2) (α 3) = (1 + f (α 2)) * c (α 0) (α 1) (α 3))
    (e3 : (1 + f (α 0)) * c (α 1) (α 2) (α 3) = (1 + f (α 3)) * c (α 0) (α 1) (α 2)) :
    GenericAgreeS (paramSystem (paramAff f f f c) α) := by
  refine ⟨1, one_ne_zero, fun z _ ↦ ⟨paramAff_regular hf hf hf _, ?_⟩⟩
  obtain ⟨d1, d2, d3⟩ := paramAff_same_top_diffs (c := c) hf (initialOfCoords z)
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · rw [d1, e1, sub_self, neg_zero, zero_div]
  · rw [d2, e2, sub_self, neg_zero, zero_div]
  · rw [d3, e3, sub_self, neg_zero, zero_div]

/-- **Exact classification of equal-direction affine deformations**: for `p = q = r = f` (nonzero
at `α`) and arbitrary constant term `c`, over any infinite field `K`, `GenericAgreeS` holds iff
`(1 + f (α 0)) * c (α 1) (α 2) (α 3)` equals the three cyclic analogues. -/
theorem paramAff_same_iff [Infinite K] {f : A → K} {c : A → A → A → K} {α : Fin 4 → A}
    (hf : ∀ i, f (α i) ≠ 0) :
    GenericAgreeS (paramSystem (paramAff f f f c) α) ↔
      (1 + f (α 0)) * c (α 1) (α 2) (α 3) = (1 + f (α 1)) * c (α 0) (α 2) (α 3) ∧
      (1 + f (α 0)) * c (α 1) (α 2) (α 3) = (1 + f (α 2)) * c (α 0) (α 1) (α 3) ∧
      (1 + f (α 0)) * c (α 1) (α 2) (α 3) = (1 + f (α 3)) * c (α 0) (α 1) (α 2) := by
  have hden : f (α 0) * f (α 1) * f (α 2) * f (α 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hf 0) (hf 1)) (hf 2)) (hf 3)
  constructor
  · intro hGA
    obtain ⟨g, hg, hgz⟩ := hGA
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
    obtain ⟨h01, h02, h03⟩ := (hgz z hz).2
    obtain ⟨d1, d2, d3⟩ := paramAff_same_top_diffs (c := c) hf (initialOfCoords z)
    rw [h01, sub_self] at d1
    rw [h02, sub_self] at d2
    rw [h03, sub_self] at d3
    have key : ∀ u v : K, (0 : K) = -(u - v) / (f (α 0) * f (α 1) * f (α 2) * f (α 3)) → u = v := by
      intro u v h
      have h' : -(u - v) = 0 := (div_eq_zero_iff.mp h.symm).resolve_right hden
      linear_combination -h'
    exact ⟨key _ _ d1, key _ _ d2, key _ _ d3⟩
  · rintro ⟨e1, e2, e3⟩
    exact paramAff_same_suff hf e1 e2 e3

/-- **Essential affine sign character**: for `f = fun _ ↦ -1`, ANY arbitrary constant function
`c : A → A → A → K` satisfies `ParamGenericAgree` (over every field `K`). -/
theorem paramAff_sign_arbitrary_const (c : A → A → A → K) :
    ParamGenericAgree (paramAff (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) (fun _ ↦ (-1 : K)) c) :=
  fun _ ↦ paramAff_same_suff (fun _ ↦ neg_ne_zero.mpr one_ne_zero)
    (by ring) (by ring) (by ring)

/-! ## 2. Parameterized Edge Quadrics -/

/-- Middle-parameterized edge quadric `u0EdgeQuad (a β) (b β) (c β)`. -/
def paramEdge (a b c : A → K) : ParamRule A K :=
  fun _ β _ ↦ evalP (u0EdgeQuad (a β) (b β) (c β))

theorem paramMultiAffine_paramEdge (a b c : A → K) : ParamMultiAffine (paramEdge a b c) :=
  fun _ β _ ↦ multiAffine_evalP (polyMA_u0EdgeQuad (a β) (b β) (c β))

private theorem slope_u0EdgeQuad (a b c : K) (f : Fin 8 → K) :
    slope (evalP (u0EdgeQuad a b c)) f = b * (a * f 0 + b * f 2 + c) := by
  simp [slope, evalP, u0EdgeQuad, update]
  ring

private theorem solve_u0EdgeQuad (a b c : K) (f : Fin 8 → K) :
    solve (evalP (u0EdgeQuad a b c)) f =
      ((a * f 1 + b * f 4 + c) * (a * f 3 + b * f 6 + c) -
        (a * f 0 + b * f 2 + c) * (a * f 5 + c)) /
        (b * (a * f 0 + b * f 2 + c)) := by
  rw [solve, slope_u0EdgeQuad]
  congr 1
  simp [evalP, u0EdgeQuad, update]

private theorem linForm_ne_zero {a : K} (ha : a ≠ 0) (b c : K) {i j : Fin 11} (hij : i ≠ j) :
    (C a * X i + C b * X j + C c : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (Pi.single i ((1 - c) / a))) h
  simp [hij.symm, mul_div_cancel₀ _ ha] at this

private theorem paramEdge_diff_02 {a b c : A → K} {α : Fin 4 → A}
    (hb1 : b (α 1) ≠ 0) (hb2 : b (α 2) ≠ 0) (v : Initial K)
    (hl1 : a (α 1) * v.x + b (α 1) * v.x₂ + c (α 1) ≠ 0)
    (hl2 : a (α 2) * v.x + b (α 2) * v.x₃ + c (α 2) ≠ 0)
    (hu0 : a (α 2) * v.x₁ + b (α 2) * v.x₁₃ + c (α 2) ≠ 0)
    (hu2 : a (α 1) * v.x₃ + b (α 1) * v.x₂₃ + c (α 1) ≠ 0) :
    v.topS (paramSystem (paramEdge a b c) α) 0 -
        v.topS (paramSystem (paramEdge a b c) α) 2 =
      -((c (α 2) * (a (α 1) + b (α 1)) - c (α 1) * (a (α 2) + b (α 2))) *
          (a (α 1) * (v.x - v.x₁) + b (α 1) * (v.x₂ - v.x₁₂)) *
          (a (α 2) * (v.x - v.x₄) + b (α 2) * (v.x₃ - v.x₃₄))) /
        (b (α 1) * b (α 2) * (a (α 1) * v.x + b (α 1) * v.x₂ + c (α 1)) *
          (a (α 2) * v.x + b (α 2) * v.x₃ + c (α 2))) := by
  obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
  simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
    Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, paramSystem, paramEdge, lowerTriple, upperTriple,
    solve_u0EdgeQuad, face, Matrix.cons_val] at hl1 hl2 hu0 hu2 ⊢
  field_simp
  ring

private theorem paramEdge_agree_of_cond {a b c : A → K} {α : Fin 4 → A}
    (hb1 : b (α 1) ≠ 0) (hb2 : b (α 2) ≠ 0)
    (hcond : c (α 1) * (a (α 2) + b (α 2)) = c (α 2) * (a (α 1) + b (α 1)))
    (v : Initial K)
    (h1 : a (α 1) * v.x + b (α 1) * v.x₂ + c (α 1) ≠ 0)
    (h2 : a (α 2) * v.x + b (α 2) * v.x₃ + c (α 2) ≠ 0)
    (h3 : a (α 2) * v.x₁ + b (α 2) * v.x₁₃ + c (α 2) ≠ 0)
    (h4 : a (α 2) * v.x₂ + b (α 2) * v.x₂₃ + c (α 2) ≠ 0)
    (h5 : a (α 1) * v.x₃ + b (α 1) * v.x₂₃ + c (α 1) ≠ 0)
    (h6 : a (α 1) * v.x₄ + b (α 1) * v.x₂₄ + c (α 1) ≠ 0) :
    v.AgreeS (paramSystem (paramEdge a b c) α) := by
  obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
  simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
    Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, paramSystem, paramEdge, lowerTriple, upperTriple,
    solve_u0EdgeQuad, face, Matrix.cons_val] at h1 h2 h3 h4 h5 h6 ⊢
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp
    linear_combination
      (a (α 1) * x₃ + b (α 1) * x₂₃ + c (α 1)) * (a (α 2) * x₁ + b (α 2) * x₁₃ + c (α 2)) *
        (a (α 1) * x - a (α 1) * x₁ - b (α 1) * x₁₂ + b (α 1) * x₂) *
        (a (α 2) * x - a (α 2) * x₄ + b (α 2) * x₃ - b (α 2) * x₃₄) * hcond
  · field_simp
    linear_combination
      (a (α 1) * x₄ + b (α 1) * x₂₄ + c (α 1)) * (a (α 2) * x₁ + b (α 2) * x₁₃ + c (α 2)) *
        (a (α 1) * x - a (α 1) * x₁ - b (α 1) * x₁₂ + b (α 1) * x₂) *
        (a (α 2) * x - a (α 2) * x₄ + b (α 2) * x₃ - b (α 2) * x₃₄) * hcond

private theorem paramEdge_suff {a b c : A → K} {α : Fin 4 → A}
    (ha1 : a (α 1) ≠ 0) (hb1 : b (α 1) ≠ 0) (ha2 : a (α 2) ≠ 0) (hb2 : b (α 2) ≠ 0)
    (hcond : c (α 1) * (a (α 2) + b (α 2)) = c (α 2) * (a (α 1) + b (α 1))) :
    GenericAgreeS (paramSystem (paramEdge a b c) α) := by
  let g : MvPolynomial (Fin 11) K :=
    (C (a (α 1)) * X 0 + C (b (α 1)) * X 2 + C (c (α 1))) *
    (C (a (α 2)) * X 0 + C (b (α 2)) * X 3 + C (c (α 2))) *
    (C (a (α 2)) * X 1 + C (b (α 2)) * X 6 + C (c (α 2))) *
    (C (a (α 2)) * X 2 + C (b (α 2)) * X 8 + C (c (α 2))) *
    (C (a (α 1)) * X 3 + C (b (α 1)) * X 8 + C (c (α 1))) *
    (C (a (α 1)) * X 4 + C (b (α 1)) * X 9 + C (c (α 1)))
  refine ⟨g, ?_, fun z hz ↦ ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (linForm_ne_zero ha1 _ _ (by decide)) (linForm_ne_zero ha2 _ _ (by decide)))
      (linForm_ne_zero ha2 _ _ (by decide))) (linForm_ne_zero ha2 _ _ (by decide)))
      (linForm_ne_zero ha1 _ _ (by decide))) (linForm_ne_zero ha1 _ _ (by decide))
  · simp only [g, map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hz
    refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩,
      paramEdge_agree_of_cond hb1 hb2 hcond (initialOfCoords z) h1 h2 h3 h4 h5 h6⟩
    · fin_cases ℓ <;>
        simp [paramSystem, paramEdge, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          slope_u0EdgeQuad, face, initialOfCoords, hb1, hb2, h1, h2]
    · fin_cases i <;>
        simp [paramSystem, paramEdge, upperTriple, Initial.upperFaceS,
          slope_u0EdgeQuad, face, initialOfCoords, hb1, hb2, h3, h4, h5, h6]

/-- **Exact characterization of middle-parameterized edge quadrics**: over any infinite field `K`,
with `a (α 1), b (α 1), a (α 2), b (α 2) ≠ 0`, `GenericAgreeS (paramSystem (paramEdge a b c) α)`
holds iff `c (α 1) * (a (α 2) + b (α 2)) = c (α 2) * (a (α 1) + b (α 1))`. -/
theorem paramEdge_middle_iff [Infinite K] {a b c : A → K} {α : Fin 4 → A}
    (ha1 : a (α 1) ≠ 0) (hb1 : b (α 1) ≠ 0) (ha2 : a (α 2) ≠ 0) (hb2 : b (α 2) ≠ 0) :
    GenericAgreeS (paramSystem (paramEdge a b c) α) ↔
      c (α 1) * (a (α 2) + b (α 2)) = c (α 2) * (a (α 1) + b (α 1)) := by
  constructor
  · intro hGA
    obtain ⟨g, hg, hgz⟩ := hGA
    let p₁ : MvPolynomial (Fin 11) K := C (a (α 1)) * (X 0 - X 1) + C (b (α 1)) * (X 2 - X 5)
    let p₂ : MvPolynomial (Fin 11) K := C (a (α 2)) * (X 0 - X 4) + C (b (α 2)) * (X 3 - X 10)
    have hp1 : p₁ ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.eval (Pi.single 0 1)) h
      simp [p₁, ha1] at this
    have hp2 : p₂ ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.eval (Pi.single 0 1)) h
      simp [p₂, ha2] at this
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hg hp1) hp2)
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨hzg, hzp1⟩, hzp2⟩ := hz
    obtain ⟨hreg, hagree⟩ := hgz z hzg
    have hl1 : a (α 1) * z 0 + b (α 1) * z 2 + c (α 1) ≠ 0 := by
      have := hreg.1 0
      simp only [paramSystem, paramEdge, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
        slope_u0EdgeQuad, face, initialOfCoords, Matrix.cons_val] at this
      exact right_ne_zero_of_mul this
    have hl2 : a (α 2) * z 0 + b (α 2) * z 3 + c (α 2) ≠ 0 := by
      have := hreg.1 2
      simp only [paramSystem, paramEdge, lowerTriple, Initial.lowerFace, Initial.faceLower₁₃₄,
        slope_u0EdgeQuad, face, initialOfCoords, Matrix.cons_val] at this
      exact right_ne_zero_of_mul this
    have hu0 : a (α 2) * z 1 + b (α 2) * z 6 + c (α 2) ≠ 0 := by
      have := hreg.2 0
      simp only [paramSystem, paramEdge, upperTriple, Initial.upperFaceS,
        slope_u0EdgeQuad, face, initialOfCoords, Matrix.cons_val] at this
      exact right_ne_zero_of_mul this
    have hu2 : a (α 1) * z 3 + b (α 1) * z 8 + c (α 1) ≠ 0 := by
      have := hreg.2 2
      simp only [paramSystem, paramEdge, upperTriple, Initial.upperFaceS,
        slope_u0EdgeQuad, face, initialOfCoords, Matrix.cons_val] at this
      exact right_ne_zero_of_mul this
    have hdiff := paramEdge_diff_02 (a := a) (b := b) (c := c) (α := α) hb1 hb2
      (initialOfCoords z) hl1 hl2 hu0 hu2
    rw [hagree.2.1, sub_self] at hdiff
    have hden : b (α 1) * b (α 2) * (a (α 1) * z 0 + b (α 1) * z 2 + c (α 1)) *
        (a (α 2) * z 0 + b (α 2) * z 3 + c (α 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hb1 hb2) hl1) hl2
    have hnum : -((c (α 2) * (a (α 1) + b (α 1)) - c (α 1) * (a (α 2) + b (α 2))) *
        (a (α 1) * (z 0 - z 1) + b (α 1) * (z 2 - z 5)) *
        (a (α 2) * (z 0 - z 4) + b (α 2) * (z 3 - z 10))) = 0 :=
      (div_eq_zero_iff.mp hdiff.symm).resolve_right hden
    have hp1' : a (α 1) * (z 0 - z 1) + b (α 1) * (z 2 - z 5) ≠ 0 := by
      simpa [p₁] using hzp1
    have hp2' : a (α 2) * (z 0 - z 4) + b (α 2) * (z 3 - z 10) ≠ 0 := by
      simpa [p₂] using hzp2
    have h0 : (c (α 2) * (a (α 1) + b (α 1)) - c (α 1) * (a (α 2) + b (α 2))) = 0 := by
      have h1 := neg_eq_zero.mp hnum
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hp2')).resolve_right hp1'
    linear_combination -h0
  · exact paramEdge_suff ha1 hb1 ha2 hb2

/-- **Generic edge quadrics (`c = 0`)**: `u0EdgeQuad 1 (r β) 0` satisfies `ParamGenericAgreeOn`
whenever `r (α 1) ≠ 0 ∧ r (α 2) ≠ 0`, over ANY field `K`. -/
theorem paramEdge_gen_paramGenericAgreeOn (r : A → K) :
    ParamGenericAgreeOn (fun α ↦ r (α 1) ≠ 0 ∧ r (α 2) ≠ 0)
      (paramEdge (fun _ ↦ (1 : K)) r (fun _ ↦ 0)) := by
  intro α ⟨hr1, hr2⟩
  exact paramEdge_suff one_ne_zero hr1 one_ne_zero hr2 (by ring)

/-- **Exceptional edge quadrics (`a = 1, b = -1`)**: `u0EdgeQuad 1 (-1) (c β)` satisfies
`ParamGenericAgree` for ANY function `c : A → K`, over ANY field `K`. -/
theorem paramEdge_exc_paramGenericAgree (c : A → K) :
    ParamGenericAgree (paramEdge (fun _ ↦ (1 : K)) (fun _ ↦ (-1 : K)) c) := by
  intro α
  exact paramEdge_suff one_ne_zero (neg_ne_zero.mpr one_ne_zero)
    one_ne_zero (neg_ne_zero.mpr one_ne_zero) (by ring)

/-- **Non-middle edge-quadric obstruction**: varying `b` in the first parameter slot
(`fun a _ _ ↦ evalP (u0EdgeQuad 1 a 0)`) at `α = ![2, 3, 5, 7]` fails `GenericAgreeS` over every
characteristic-zero field `K` (witnessed by the regular datum `(1, 0, 1, …, 1)` whose tops
`19/36 ≠ 3/4` disagree). -/
theorem not_genericAgreeS_edgeQuad_nonMiddle [CharZero K] :
    ¬ GenericAgreeS
      (paramSystem (fun (a _ _ : K) ↦ evalP (u0EdgeQuad 1 a 0)) (![2, 3, 5, 7] : Fin 4 → K)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let P : ParamRule K K := fun a _ _ ↦ evalP (u0EdgeQuad 1 a 0)
  let α : Fin 4 → K := ![2, 3, 5, 7]
  let v : Initial K := ⟨1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
  have hMA : (paramSystem P α).MultiAffine :=
    paramSystem_multiAffine (fun a _ _ ↦ multiAffine_evalP (polyMA_u0EdgeQuad 1 a 0)) α
  refine not_genericAgreeS_of_regular_disagree hMA v ?_ ?_
  · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ <;>
        simp [v, paramSystem, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          slope_u0EdgeQuad, face] <;> norm_num
    · fin_cases i <;>
        simp [v, paramSystem, upperTriple, Initial.upperFaceS,
          slope_u0EdgeQuad, face] <;> norm_num
  · rintro ⟨h01, -, -⟩
    simp only [v, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, paramSystem, lowerTriple, upperTriple,
      solve_u0EdgeQuad, face, Matrix.cons_val] at h01
    norm_num at h01

/-! ## 3. Parameterized Quartic Binomials (All 7 Agreeing Supports) -/

/-- Parameterized quartic binomial rule `QuarticBinomials.equation i (κ a b c)`. -/
def paramBinom (i : Fin 35) (κ : A → A → A → K) : ParamRule A K :=
  fun a b c ↦ QuarticBinomials.equation i (κ a b c)

theorem paramMultiAffine_paramBinom (i : Fin 35) (κ : A → A → A → K) :
    ParamMultiAffine (paramBinom i κ) :=
  fun a b c ↦ QuarticBinomials.equation_multiAffine i (κ a b c)

private theorem genericAgreeS_of_nonzero_data {S : FaceSystem K}
    (h : ∀ v : Initial K, v.AllNonzero → v.EightSlopeRegularS S ∧ v.AgreeS S) :
    GenericAgreeS S := by
  refine ⟨∏ i : Fin 11, X i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ X_ne_zero i), fun z hz ↦ ?_⟩
  have hz' : (∏ i : Fin 11, z i) ≠ 0 := by simpa only [map_prod, eval_X] using hz
  have hn : ∀ i, z i ≠ 0 := fun i ↦ Finset.prod_ne_zero_iff.mp hz' i (mem_univ i)
  exact h (initialOfCoords z) ⟨hn 0, hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, hn 7, hn 8, hn 9, hn 10⟩

private theorem slope_b4 (κ a b c d e f g : K) :
    slope (QuarticBinomials.equation 4 κ) (face a b c d e f g) = a * b * g := by
  simp [slope, QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem solve_b4 (κ a b c d e f g : K) :
    solve (QuarticBinomials.equation 4 κ) (face a b c d e f g) =
      κ * (c * d * e * f) / (a * b * g) := by
  rw [solve, slope_b4]
  simp [QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem slope_b7 (κ a b c d e f g : K) :
    slope (QuarticBinomials.equation 7 κ) (face a b c d e f g) = a * c * f := by
  simp [slope, QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem solve_b7 (κ a b c d e f g : K) :
    solve (QuarticBinomials.equation 7 κ) (face a b c d e f g) =
      κ * (b * d * e * g) / (a * c * f) := by
  rw [solve, slope_b7]
  simp [QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem slope_b9 (κ a b c d e f g : K) :
    slope (QuarticBinomials.equation 9 κ) (face a b c d e f g) = a * d * e := by
  simp [slope, QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem solve_b9 (κ a b c d e f g : K) :
    solve (QuarticBinomials.equation 9 κ) (face a b c d e f g) =
      κ * (b * c * f * g) / (a * d * e) := by
  rw [solve, slope_b9]
  simp [QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem slope_b15 (κ a b c d e f g : K) :
    slope (QuarticBinomials.equation 15 κ) (face a b c d e f g) = b * c * d := by
  simp [slope, QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem solve_b15 (κ a b c d e f g : K) :
    solve (QuarticBinomials.equation 15 κ) (face a b c d e f g) =
      κ * (a * e * f * g) / (b * c * d) := by
  rw [solve, slope_b15]
  simp [QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem slope_b22 (κ a b c d e f g : K) :
    slope (QuarticBinomials.equation 22 κ) (face a b c d e f g) = b * e * f := by
  simp [slope, QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem solve_b22 (κ a b c d e f g : K) :
    solve (QuarticBinomials.equation 22 κ) (face a b c d e f g) =
      κ * (a * c * d * g) / (b * e * f) := by
  rw [solve, slope_b22]
  simp [QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem slope_b29 (κ a b c d e f g : K) :
    slope (QuarticBinomials.equation 29 κ) (face a b c d e f g) = c * e * g := by
  simp [slope, QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem solve_b29 (κ a b c d e f g : K) :
    solve (QuarticBinomials.equation 29 κ) (face a b c d e f g) =
      κ * (a * b * d * f) / (c * e * g) := by
  rw [solve, slope_b29]
  simp [QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem slope_b33 (κ a b c d e f g : K) :
    slope (QuarticBinomials.equation 33 κ) (face a b c d e f g) = d * f * g := by
  simp [slope, QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

private theorem solve_b33 (κ a b c d e f g : K) :
    solve (QuarticBinomials.equation 33 κ) (face a b c d e f g) =
      κ * (a * b * c * e) / (d * f * g) := by
  rw [solve, slope_b33]
  simp [QuarticBinomials.equation, QuarticBinomials.terms, QuarticBinomials.support,
    QuarticBinomials.complement, CubicFamilies.sparseEquation, face, update]; ring

/-- The all-ones initial datum `(1, 1, …, 1)`. -/
private def oneInit : Initial K := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

/-- **Binomial `i = 15` (`B_1237` parity)**: unconditionally satisfies `ParamGenericAgreeOn`
for ANY nonzero face couplings `κ`, over EVERY field `K`. -/
theorem paramBinom_15_paramGenericAgreeOn (κ : A → A → A → K) :
    ParamGenericAgreeOn
      (fun α ↦ κ (α 0) (α 1) (α 2) ≠ 0 ∧ κ (α 0) (α 1) (α 3) ≠ 0 ∧
        κ (α 0) (α 2) (α 3) ≠ 0 ∧ κ (α 1) (α 2) (α 3) ≠ 0)
      (paramBinom 15 κ) := by
  intro α ⟨hk0, hk1, hk2, hk3⟩
  apply genericAgreeS_of_nonzero_data
  intro v ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · fin_cases ℓ <;>
      simp [paramSystem, paramBinom, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b15, *]
  · fin_cases i <;>
      simp [paramSystem, paramBinom, upperTriple, Initial.upperFaceS, slope_b15, *]
  · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
      solve_b15, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Binomial `i = 4` (`B_0167`)**: exact iff `κ₂ ^ 2 = κ₃ ^ 2`. -/
theorem paramBinom_4_iff [Infinite K] {κ : A → A → A → K} {α : Fin 4 → A}
    (hk0 : κ (α 0) (α 1) (α 2) ≠ 0) (hk1 : κ (α 0) (α 1) (α 3) ≠ 0)
    (hk2 : κ (α 0) (α 2) (α 3) ≠ 0) (hk3 : κ (α 1) (α 2) (α 3) ≠ 0) :
    GenericAgreeS (paramSystem (paramBinom 4 κ) α) ↔
      κ (α 0) (α 2) (α 3) ^ 2 = κ (α 1) (α 2) (α 3) ^ 2 := by
  constructor
  · intro hGA
    by_contra hne
    refine not_genericAgreeS_of_regular_disagree
      (paramSystem_multiAffine (paramMultiAffine_paramBinom 4 κ) α) oneInit ?_ ?_ hGA
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;> simp [oneInit, paramSystem, paramBinom, lowerTriple, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, slope_b4]
      · fin_cases i <;> simp [oneInit, paramSystem, paramBinom, upperTriple, lowerTriple,
          Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          slope_b4, solve_b4, hk2, hk3]
    · rintro ⟨h01, -, -⟩
      simp only [oneInit, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b4, Matrix.cons_val] at h01
      field_simp at h01
      exact hne h01.symm
  · intro heq
    apply genericAgreeS_of_nonzero_data
    intro v ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩
    refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases ℓ <;>
        simp [paramSystem, paramBinom, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b4, *]
    · fin_cases i <;>
        simp [paramSystem, paramBinom, upperTriple, lowerTriple, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b4, solve_b4, *]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b4, Matrix.cons_val]
      refine ⟨?_, ?_, ?_⟩ <;> (field_simp; linear_combination -heq)

/-- **Binomial `i = 7` (`B_0257`)**: exact iff `κ₁ ^ 2 = κ₂ ^ 2`. -/
theorem paramBinom_7_iff [Infinite K] {κ : A → A → A → K} {α : Fin 4 → A}
    (hk0 : κ (α 0) (α 1) (α 2) ≠ 0) (hk1 : κ (α 0) (α 1) (α 3) ≠ 0)
    (hk2 : κ (α 0) (α 2) (α 3) ≠ 0) (hk3 : κ (α 1) (α 2) (α 3) ≠ 0) :
    GenericAgreeS (paramSystem (paramBinom 7 κ) α) ↔
      κ (α 0) (α 1) (α 3) ^ 2 = κ (α 0) (α 2) (α 3) ^ 2 := by
  constructor
  · intro hGA
    by_contra hne
    refine not_genericAgreeS_of_regular_disagree
      (paramSystem_multiAffine (paramMultiAffine_paramBinom 7 κ) α) oneInit ?_ ?_ hGA
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;> simp [oneInit, paramSystem, paramBinom, lowerTriple, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, slope_b7]
      · fin_cases i <;> simp [oneInit, paramSystem, paramBinom, upperTriple, lowerTriple,
          Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          slope_b7, solve_b7, hk1, hk2]
    · rintro ⟨-, h02, -⟩
      simp only [oneInit, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b7, Matrix.cons_val] at h02
      field_simp at h02
      exact hne h02.symm
  · intro heq
    apply genericAgreeS_of_nonzero_data
    intro v ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩
    refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases ℓ <;>
        simp [paramSystem, paramBinom, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b7, *]
    · fin_cases i <;>
        simp [paramSystem, paramBinom, upperTriple, lowerTriple, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b7, solve_b7, *]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b7, Matrix.cons_val]
      refine ⟨?_, ?_, ?_⟩
      · field_simp
      · field_simp; linear_combination -heq
      · field_simp; linear_combination -heq

/-- **Binomial `i = 9` (`B_0347`)**: exact iff `κ₀ ^ 2 = κ₁ ^ 2`. -/
theorem paramBinom_9_iff [Infinite K] {κ : A → A → A → K} {α : Fin 4 → A}
    (hk0 : κ (α 0) (α 1) (α 2) ≠ 0) (hk1 : κ (α 0) (α 1) (α 3) ≠ 0)
    (hk2 : κ (α 0) (α 2) (α 3) ≠ 0) (hk3 : κ (α 1) (α 2) (α 3) ≠ 0) :
    GenericAgreeS (paramSystem (paramBinom 9 κ) α) ↔
      κ (α 0) (α 1) (α 2) ^ 2 = κ (α 0) (α 1) (α 3) ^ 2 := by
  constructor
  · intro hGA
    by_contra hne
    refine not_genericAgreeS_of_regular_disagree
      (paramSystem_multiAffine (paramMultiAffine_paramBinom 9 κ) α) oneInit ?_ ?_ hGA
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;> simp [oneInit, paramSystem, paramBinom, lowerTriple, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, slope_b9]
      · fin_cases i <;> simp [oneInit, paramSystem, paramBinom, upperTriple, lowerTriple,
          Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          slope_b9, solve_b9, hk0, hk1]
    · rintro ⟨-, -, h03⟩
      simp only [oneInit, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b9, Matrix.cons_val] at h03
      field_simp at h03
      exact hne h03.symm
  · intro heq
    apply genericAgreeS_of_nonzero_data
    intro v ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩
    refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases ℓ <;>
        simp [paramSystem, paramBinom, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b9, *]
    · fin_cases i <;>
        simp [paramSystem, paramBinom, upperTriple, lowerTriple, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b9, solve_b9, *]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b9, Matrix.cons_val]
      refine ⟨?_, ?_, ?_⟩
      · field_simp
      · field_simp
      · field_simp; linear_combination -heq

/-- **Binomial `i = 22` (`B_1457`)**: exact iff `κ₀ ^ 2 = κ₂ ^ 2 ∧ κ₁ ^ 2 = κ₂ ^ 2`. -/
theorem paramBinom_22_iff [Infinite K] {κ : A → A → A → K} {α : Fin 4 → A}
    (hk0 : κ (α 0) (α 1) (α 2) ≠ 0) (hk1 : κ (α 0) (α 1) (α 3) ≠ 0)
    (hk2 : κ (α 0) (α 2) (α 3) ≠ 0) (hk3 : κ (α 1) (α 2) (α 3) ≠ 0) :
    GenericAgreeS (paramSystem (paramBinom 22 κ) α) ↔
      κ (α 0) (α 1) (α 2) ^ 2 = κ (α 0) (α 2) (α 3) ^ 2 ∧
      κ (α 0) (α 1) (α 3) ^ 2 = κ (α 0) (α 2) (α 3) ^ 2 := by
  constructor
  · intro hGA
    by_contra hne
    refine not_genericAgreeS_of_regular_disagree
      (paramSystem_multiAffine (paramMultiAffine_paramBinom 22 κ) α) oneInit ?_ ?_ hGA
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;> simp [oneInit, paramSystem, paramBinom, lowerTriple, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, slope_b22]
      · fin_cases i <;> simp [oneInit, paramSystem, paramBinom, upperTriple, lowerTriple,
          Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          slope_b22, solve_b22, hk0, hk1, hk2]
    · rintro ⟨-, h02, h03⟩
      simp only [oneInit, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b22, Matrix.cons_val] at h02 h03
      field_simp at h02 h03
      exact hne ⟨h03.symm, h02.symm⟩
  · rintro ⟨e0, e1⟩
    apply genericAgreeS_of_nonzero_data
    intro v ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩
    refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases ℓ <;>
        simp [paramSystem, paramBinom, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b22, *]
    · fin_cases i <;>
        simp [paramSystem, paramBinom, upperTriple, lowerTriple, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b22, solve_b22, *]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b22, Matrix.cons_val]
      refine ⟨?_, ?_, ?_⟩
      · field_simp
      · field_simp; linear_combination -e1
      · field_simp; linear_combination -e0

/-- **Binomial `i = 29` (`B_2467`)**: exact iff `κ₀ ^ 2 = κ₁ ^ 2 ∧ κ₂ ^ 2 = κ₃ ^ 2`. -/
theorem paramBinom_29_iff [Infinite K] {κ : A → A → A → K} {α : Fin 4 → A}
    (hk0 : κ (α 0) (α 1) (α 2) ≠ 0) (hk1 : κ (α 0) (α 1) (α 3) ≠ 0)
    (hk2 : κ (α 0) (α 2) (α 3) ≠ 0) (hk3 : κ (α 1) (α 2) (α 3) ≠ 0) :
    GenericAgreeS (paramSystem (paramBinom 29 κ) α) ↔
      κ (α 0) (α 1) (α 2) ^ 2 = κ (α 0) (α 1) (α 3) ^ 2 ∧
      κ (α 0) (α 2) (α 3) ^ 2 = κ (α 1) (α 2) (α 3) ^ 2 := by
  constructor
  · intro hGA
    by_contra hne
    refine not_genericAgreeS_of_regular_disagree
      (paramSystem_multiAffine (paramMultiAffine_paramBinom 29 κ) α) oneInit ?_ ?_ hGA
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;> simp [oneInit, paramSystem, paramBinom, lowerTriple, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, slope_b29]
      · fin_cases i <;> simp [oneInit, paramSystem, paramBinom, upperTriple, lowerTriple,
          Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          slope_b29, solve_b29, hk0, hk1, hk2, hk3]
    · rintro ⟨h01, -, h03⟩
      simp only [oneInit, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b29, Matrix.cons_val] at h01 h03
      field_simp at h01 h03
      have e23 : κ (α 0) (α 2) (α 3) ^ 2 = κ (α 1) (α 2) (α 3) ^ 2 := h01.symm
      have e01 : κ (α 0) (α 1) (α 2) ^ 2 = κ (α 0) (α 1) (α 3) ^ 2 := by
        rw [← e23] at h03
        exact mul_left_cancel₀ (pow_ne_zero 2 hk2) (by linear_combination -h03)
      exact hne ⟨e01, e23⟩
  · rintro ⟨e01, e23⟩
    apply genericAgreeS_of_nonzero_data
    intro v ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩
    refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases ℓ <;>
        simp [paramSystem, paramBinom, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b29, *]
    · fin_cases i <;>
        simp [paramSystem, paramBinom, upperTriple, lowerTriple, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b29, solve_b29, *]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b29, Matrix.cons_val]
      refine ⟨?_, ?_, ?_⟩
      · field_simp; linear_combination -e23
      · field_simp; linear_combination -e23
      · field_simp
        linear_combination -(κ (α 0) (α 2) (α 3) ^ 2) * e01 - κ (α 0) (α 1) (α 3) ^ 2 * e23

/-- **Binomial `i = 33` (`B_3567`)**: exact iff `κ₁ ^ 2 = κ₃ ^ 2 ∧ κ₂ ^ 2 = κ₃ ^ 2`. -/
theorem paramBinom_33_iff [Infinite K] {κ : A → A → A → K} {α : Fin 4 → A}
    (hk0 : κ (α 0) (α 1) (α 2) ≠ 0) (hk1 : κ (α 0) (α 1) (α 3) ≠ 0)
    (hk2 : κ (α 0) (α 2) (α 3) ≠ 0) (hk3 : κ (α 1) (α 2) (α 3) ≠ 0) :
    GenericAgreeS (paramSystem (paramBinom 33 κ) α) ↔
      κ (α 0) (α 1) (α 3) ^ 2 = κ (α 1) (α 2) (α 3) ^ 2 ∧
      κ (α 0) (α 2) (α 3) ^ 2 = κ (α 1) (α 2) (α 3) ^ 2 := by
  constructor
  · intro hGA
    by_contra hne
    refine not_genericAgreeS_of_regular_disagree
      (paramSystem_multiAffine (paramMultiAffine_paramBinom 33 κ) α) oneInit ?_ ?_ hGA
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;> simp [oneInit, paramSystem, paramBinom, lowerTriple, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, slope_b33]
      · fin_cases i <;> simp [oneInit, paramSystem, paramBinom, upperTriple, lowerTriple,
          Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          slope_b33, solve_b33, hk1, hk2, hk3]
    · rintro ⟨h01, h02, -⟩
      simp only [oneInit, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b33, Matrix.cons_val] at h01 h02
      field_simp at h01 h02
      exact hne ⟨h02.symm, h01.symm⟩
  · rintro ⟨e13, e23⟩
    apply genericAgreeS_of_nonzero_data
    intro v ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩
    refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases ℓ <;>
        simp [paramSystem, paramBinom, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b33, *]
    · fin_cases i <;>
        simp [paramSystem, paramBinom, upperTriple, lowerTriple, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, slope_b33, solve_b33, *]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, paramSystem, paramBinom, lowerTriple, upperTriple,
        solve_b33, Matrix.cons_val]
      refine ⟨?_, ?_, ?_⟩
      · field_simp; linear_combination -e23
      · field_simp; linear_combination -e13
      · field_simp; linear_combination -e13

/-! ## 4. Directional Möbius Gauges of `sBKP` and `sBKP^γ` -/

section DirScale

private theorem dirPhase_triple_eq (m : A → K) (α : Fin 4 → A) (T : Fin 3 → Fin 4) :
    dirPhase ![m (α (T 0)), m (α (T 1)), m (α (T 2)), 1] ![0, 1, 2] =
      dirPhase (fun i ↦ m (α i)) T := by
  ext e
  fin_cases e <;> simp [dirPhase]

/-- General directional scaling reduction for any degree-`d` homogeneous multiaffine rule `Q`:
`dirGauge Q (m ∘ α)` differs from `paramSystem` only by multiplying upper face `i` by
`m (α i) ^ d`. -/
theorem paramScale_genericAgreeS_iff {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {d : ℕ}
    (hHom : ∀ (c : K) (f : Fin 8 → K), Q (fun e ↦ c * f e) = c ^ d * Q f)
    (m : A → K) {α : Fin 4 → A} (hm : ∀ i, m (α i) ≠ 0) :
    GenericAgreeS
        (paramSystem (fun a b c ↦ twist (dirPhase ![m a, m b, m c, 1] ![0, 1, 2]) Q) α) ↔
      GenericAgree Q := by
  let mα : Fin 4 → K := fun i ↦ m (α i)
  let S := paramSystem (fun a b c ↦ twist (dirPhase ![m a, m b, m c, 1] ![0, 1, 2]) Q) α
  have hEq : FaceSystem.dirGauge Q mα =
      ⟨fun ℓ f ↦ (1 : K) * S.lower ℓ f, fun i f ↦ mα i ^ d * S.upper i f⟩ := by
    unfold FaceSystem.dirGauge
    congr 1
    · funext ℓ f
      simp only [S, paramSystem, one_mul, dirPhase_triple_eq, mα]
    · funext i f
      simp only [S, paramSystem, twist, dirPhase_triple_eq, mα]
      have hf : (fun e ↦ m (α i) * dirPhase (fun j ↦ m (α j)) (upperTriple i) e * f e) =
          fun e ↦ m (α i) * (dirPhase (fun j ↦ m (α j)) (upperTriple i) e * f e) := by
        ext e; ring
      rw [hf, hHom]
  rw [← genericAgreeS_dirGauge_iff hQ hm, hEq]
  exact (faceSystem_scale_genericAgreeS (S := S)
    (fun _ ↦ one_ne_zero) (fun i ↦ pow_ne_zero d (hm i))).symm

/-- Directional scaling gauge of Schwarzian BKP `sBKPc 0`. -/
def paramSBKPScale (m : A → K) : ParamRule A K :=
  fun a b c ↦ twist (dirPhase ![m a, m b, m c, 1] ![0, 1, 2]) (evalP (sBKPc 0))

private theorem sBKP0_homog4 (c : K) (f : Fin 8 → K) :
    evalP (sBKPc (0 : K)) (fun e ↦ c * f e) = c ^ 4 * evalP (sBKPc (0 : K)) f := by
  simp only [evalP, eval_sBKPc_zero, schwarzianBKP]
  ring

theorem paramSBKPScale_genericAgreeS_iff (m : A → K) {α : Fin 4 → A} (hm : ∀ i, m (α i) ≠ 0) :
    GenericAgreeS (paramSystem (paramSBKPScale m) α) ↔ GenericAgree (evalP (sBKPc (0 : K))) :=
  paramScale_genericAgreeS_iff (multiAffine_evalP (polyMA_sBKPc 0)) sBKP0_homog4 m hm

/-- **Directional scaling gauge of `sBKPc 0`**: satisfies `ParamGenericAgreeOn` on the nonzero
locus of `m` over every characteristic-zero field `K`. -/
theorem paramSBKPScale_paramGenericAgreeOn [CharZero K] (m : A → K) :
    ParamGenericAgreeOn (fun α ↦ ∀ i, m (α i) ≠ 0) (paramSBKPScale m) := fun _ hm ↦
  (paramSBKPScale_genericAgreeS_iff m hm).mpr (genericAgree_sBKPc 0)

/-- Directional scaling gauge of the diagonal level twist `sBKP^(μ, 0, 0, 1)`. -/
def paramSBKPγScale (μ : K) (m : A → K) : ParamRule A K :=
  fun a b c ↦ twist (dirPhase ![m a, m b, m c, 1] ![0, 1, 2]) (evalP (sBKPγ (μ, 0, 0, 1)))

private theorem sBKPγ_diag_homog4 (μ c : K) (f : Fin 8 → K) :
    evalP (sBKPγ (μ, 0, 0, 1)) (fun e ↦ c * f e) = c ^ 4 * evalP (sBKPγ (μ, 0, 0, 1)) f := by
  simp only [evalP, eval_sBKPγ]
  ring

theorem paramSBKPγScale_genericAgreeS_iff (μ : K) (m : A → K) {α : Fin 4 → A}
    (hm : ∀ i, m (α i) ≠ 0) :
    GenericAgreeS (paramSystem (paramSBKPγScale μ m) α) ↔
      GenericAgree (evalP (sBKPγ (μ, 0, 0, 1))) :=
  paramScale_genericAgreeS_iff (multiAffine_evalP (polyMA_sBKPγ _)) (sBKPγ_diag_homog4 μ) m hm

/-- **Directional scaling gauge of diagonal `sBKP^γ`** (`γ = (μ, 0, 0, 1)`, `μ ≠ 0`): satisfies
`ParamGenericAgreeOn` on the nonzero locus of `m` over `[IsAlgClosed K] [CharZero K]`. -/
theorem paramSBKPγScale_paramGenericAgreeOn [IsAlgClosed K] [CharZero K] {μ : K} (hμ : μ ≠ 0)
    (m : A → K) :
    ParamGenericAgreeOn (fun α ↦ ∀ i, m (α i) ≠ 0) (paramSBKPγScale μ m) := fun _ hm ↦
  (paramSBKPγScale_genericAgreeS_iff μ m hm).mpr (genericAgree_sBKPγ (by simp [gdet, hμ]))

end DirScale

section DirTransl

/-- The 3-cube directional translation vector `v ↦ ∑_{k ∈ v} t_k`. -/
def dirShift (t : Fin 3 → K) : Fin 8 → K :=
  ![0, t 0, t 1, t 2, t 0 + t 1, t 0 + t 2, t 1 + t 2, t 0 + t 1 + t 2]

/-- Directional translation gauge of a cube rule `Q`: `x_v ↦ x_v + ∑_{k ∈ v} t(α_k)`. -/
def paramTransl (t : A → K) (Q : (Fin 8 → K) → K) : ParamRule A K :=
  fun a b c f ↦ Q (fun v ↦ f v + dirShift ![t a, t b, t c] v)

/-- Directional translation gauge of Schwarzian BKP `sBKPc 0`. -/
def paramSBKPTransl (t : A → K) : ParamRule A K :=
  paramTransl t (evalP (sBKPc 0))

/-- The directional shift of an 11-coordinate initial datum on the 4-cube. -/
private def dirShiftInit (s : Fin 4 → K) (v : Initial K) : Initial K :=
  ⟨v.x, v.x₁ + s 0, v.x₂ + s 1, v.x₃ + s 2, v.x₄ + s 3,
    v.x₁₂ + s 0 + s 1, v.x₁₃ + s 0 + s 2, v.x₁₄ + s 0 + s 3,
    v.x₂₃ + s 1 + s 2, v.x₂₄ + s 1 + s 3, v.x₃₄ + s 2 + s 3⟩

private def dirShift11 (s : Fin 4 → K) : Fin 11 → K :=
  ![0, s 0, s 1, s 2, s 3, s 0 + s 1, s 0 + s 2, s 0 + s 3, s 1 + s 2, s 1 + s 3, s 2 + s 3]

private theorem initialOfCoords_dirShift (s : Fin 4 → K) (z : Fin 11 → K) :
    initialOfCoords (fun k ↦ z k + dirShift11 s k) = dirShiftInit s (initialOfCoords z) := by
  simp [initialOfCoords, dirShiftInit, dirShift11, add_assoc]

private theorem dirShift_update {Q : (Fin 8 → K) → K} (hT : TranslInv Q)
    (t : Fin 3 → K) (base : K) {F F' : Fin 8 → K}
    (hF : ∀ u, u ≠ 7 → F' u = F u + dirShift t u + base) (y : K) :
    Q (fun u ↦ update F 7 y u + dirShift t u) =
      Q (update F' 7 (y + (t 0 + t 1 + t 2) + base)) := by
  rw [← hT _ base]
  congr 1
  ext u
  by_cases hu : u = 7
  · subst hu; simp [dirShift]
  · simp [hu, hF u hu]

private theorem slope_dirShift {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hT : TranslInv Q)
    (t : Fin 3 → K) (base : K) {F F' : Fin 8 → K}
    (hF : ∀ u, u ≠ 7 → F' u = F u + dirShift t u + base) :
    slope (fun f ↦ Q (fun u ↦ f u + dirShift t u)) F = slope Q F' := by
  simp only [slope]
  rw [dirShift_update hT t base hF, dirShift_update hT t base hF,
    hQ F' 7 (1 + _ + _), hQ F' 7 (0 + _ + _)]
  ring

private theorem solve_dirShift {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hT : TranslInv Q)
    (t : Fin 3 → K) (base : K) {F F' : Fin 8 → K}
    (hF : ∀ u, u ≠ 7 → F' u = F u + dirShift t u + base)
    (hs : slope Q F' ≠ 0) :
    solve (fun f ↦ Q (fun u ↦ f u + dirShift t u)) F =
      solve Q F' - (t 0 + t 1 + t 2 + base) := by
  rw [solve, solve, slope_dirShift hQ hT t base hF, dirShift_update hT t base hF,
    hQ F' 7 (0 + _ + _)]
  unfold slope at hs ⊢
  field_simp
  ring

private theorem regular_agree_dirShift {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (hT : TranslInv Q) (t : A → K) (α : Fin 4 → A) (v : Initial K)
    (hreg : (dirShiftInit (fun i ↦ t (α i)) v).EightSlopeRegular Q)
    (hag : (dirShiftInit (fun i ↦ t (α i)) v).Agree Q) :
    v.EightSlopeRegularS (paramSystem (paramTransl t Q) α) ∧
      v.AgreeS (paramSystem (paramTransl t Q) α) := by
  set s : Fin 4 → K := fun i ↦ t (α i)
  set w := dirShiftInit s v with hw
  set S := paramSystem (paramTransl t Q) α
  obtain ⟨hl, hu⟩ := (eightSlopeRegular_iff w).mp hreg
  have hL : ∀ ℓ : Fin 4,
      slope (S.lower ℓ) (v.lowerFace ℓ) = slope Q (w.lowerFace ℓ) ∧
      v.lowerSolveS S ℓ =
        solve Q (w.lowerFace ℓ) -
          (s (lowerTriple ℓ 0) + s (lowerTriple ℓ 1) + s (lowerTriple ℓ 2)) := by
    intro ℓ
    have hF : ∀ u, u ≠ 7 → w.lowerFace ℓ u =
        v.lowerFace ℓ u + dirShift ![s (lowerTriple ℓ 0), s (lowerTriple ℓ 1), s (lowerTriple ℓ 2)] u + 0 := by
      fin_cases ℓ <;> intro u hu <;> fin_cases u <;> (try exact absurd rfl hu) <;>
        simp [hw, dirShiftInit, dirShift, lowerTriple, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face] <;> ring
    refine ⟨slope_dirShift hQ hT _ 0 hF, ?_⟩
    have hsol := solve_dirShift hQ hT _ 0 hF (hl ℓ)
    simp only [Matrix.cons_val, add_zero] at hsol
    exact hsol
  have hU : ∀ i : Fin 4,
      slope (S.upper i) (v.upperFaceS S i) = slope Q (w.upperFace Q i) ∧
      v.topS S i = solve Q (w.upperFace Q i) - (s 0 + s 1 + s 2 + s 3) := by
    intro i
    have hL0 := (hL 0).2
    have hL1 := (hL 1).2
    have hL2 := (hL 2).2
    have hL3 := (hL 3).2
    simp only [lowerTriple, Matrix.cons_val] at hL0 hL1 hL2 hL3
    have hF : ∀ u, u ≠ 7 → w.upperFace Q i u =
        v.upperFaceS S i u +
          dirShift ![s (upperTriple i 0), s (upperTriple i 1), s (upperTriple i 2)] u + s i := by
      fin_cases i <;> intro u hu <;> fin_cases u <;> (try exact absurd rfl hu) <;>
        simp [hw, dirShiftInit, dirShift, upperTriple, Initial.upperFace, Initial.upperFaceS,
          Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
          Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.lowerFace,
          face, hL0, hL1, hL2, hL3] <;> ring
    refine ⟨slope_dirShift hQ hT _ (s i) hF, ?_⟩
    have hsum : s (upperTriple i 0) + s (upperTriple i 1) + s (upperTriple i 2) + s i =
        s 0 + s 1 + s 2 + s 3 := by
      fin_cases i <;> simp [upperTriple] <;> ring
    have hsol := solve_dirShift hQ hT _ (s i) hF (hu i)
    simp only [Matrix.cons_val] at hsol
    rw [hsum] at hsol
    exact hsol
  refine ⟨⟨fun ℓ ↦ by rw [(hL ℓ).1]; exact hl ℓ, fun i ↦ by rw [(hU i).1]; exact hu i⟩, ?_⟩
  obtain ⟨e1, e2, e3⟩ := hag
  simp only [Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · rw [(hU 0).2, (hU 1).2]; exact congrArg (· - _) e1
  · rw [(hU 0).2, (hU 2).2]; exact congrArg (· - _) e2
  · rw [(hU 0).2, (hU 3).2]; exact congrArg (· - _) e3

private theorem eval_bind₁_shift (u z : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    eval z (bind₁ (fun k ↦ X k + C (u k)) p) = eval (fun k ↦ z k + u k) p := by
  rw [show MvPolynomial.eval z = eval₂Hom (RingHom.id K) z from rfl, eval₂Hom_bind₁]
  simp

private theorem bind₁_shift_neg (u : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    bind₁ (fun k ↦ X k + C (-u k)) (bind₁ (fun k ↦ X k + C (u k)) p) = p := by
  rw [bind₁_bind₁]
  have h : (fun k ↦ bind₁ (fun j ↦ X j + C (-u j)) (X k + C (u k))) = X := by
    funext k
    rw [map_add, bind₁_X_right, bind₁_C_right, add_assoc, ← C_add, neg_add_cancel, C_0, add_zero]
  rw [h, bind₁_X_left, AlgHom.id_apply]

/-- **Directional translation gauge transport**: for ANY multiaffine translation-invariant rule `Q`,
over ANY field `K`, `GenericAgree Q` implies `ParamGenericAgree (paramTransl t Q)`. -/
theorem paramTransl_paramGenericAgree_of_translInv {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hT : TranslInv Q) (t : A → K) (hGA : GenericAgree Q) :
    ParamGenericAgree (paramTransl t Q) := by
  intro α
  obtain ⟨g, hg, hgz⟩ := hGA
  set s : Fin 4 → K := fun i ↦ t (α i)
  refine ⟨bind₁ (fun k ↦ X k + C (dirShift11 s k)) g, fun h0 ↦ hg ?_, fun z hz ↦ ?_⟩
  · rw [← bind₁_shift_neg (dirShift11 s) g, h0, map_zero]
  · rw [eval_bind₁_shift] at hz
    obtain ⟨hr, ha⟩ := hgz _ hz
    rw [initialOfCoords_dirShift] at hr ha
    exact regular_agree_dirShift hQ hT t α (initialOfCoords z) hr ha

/-- **Directional translation gauge of `sBKPc 0`**: satisfies `ParamGenericAgree` for ANY
function `t : A → K` over every characteristic-zero field `K`. -/
theorem paramSBKPTransl_paramGenericAgree [CharZero K] (t : A → K) :
    ParamGenericAgree (paramSBKPTransl t) := by
  have hT : TranslInv (evalP (sBKPc (0 : K))) := by
    intro f c
    simp only [evalP, eval_sBKPc_zero]
    exact translInv_schwarzianBKP f c
  exact paramTransl_paramGenericAgree_of_translInv
    (multiAffine_evalP (polyMA_sBKPc 0)) hT t (genericAgree_sBKPc 0)

end DirTransl

end

end IntegrableSystems.CubeType.O2Param
