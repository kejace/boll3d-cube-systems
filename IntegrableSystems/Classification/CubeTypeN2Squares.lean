module

public import IntegrableSystems.Classification.CubeTypeN2SupportRules
public import IntegrableSystems.Cube.QuadCompletion

/-!
# N2 squares: the outer square strata and quad consistency

Blueprint chapter `Classification_CubeTypeN2Squares`.

* `sqRuleOne`, `sqRuleThree`, `sqAdmOne`, `sqAdmThree`: the oriented quad rules induced by an
  equation `R` on the positions `1, 4, 5` (resp. `3, 5, 6`) and their six-slope regular domains.
* `sqDatumOne`, `sqDatumThree`: the quad data `(x₁; x₁₂, x₁₃, x₁₄)` and `(x₄; x₁₄, x₂₄, x₃₄)`
  of an initial datum.
* `sq_one_lower`, `sq_one_tops`, `sq_one_slopes` (and the `three` versions): the face trace.
* `eightSlopeRegular_sq_one_iff`, `agree_sq_one_iff` (and the `three` versions): pointwise
  regularity and agreement.
* `genericAgree_sq_one_iff`, `genericAgree_sq_three_iff`: for `PolyMA R` over an infinite field
  with `R.vars ⊆ principalSupport 1` (resp. `3`), generic agreement is equivalent to
  consistency of the induced quad rule on a nonempty six-slope regular domain. The backward
  directions `genericAgree_of_sq_one`, `genericAgree_of_sq_three` hold over any field.
* `exists_sqAdmOne_of_irreducible`: for irreducible `R` with `R.vars = {1, 4, 5, 7}` the quad
  domain is nonempty (slot roots and cleared upper slopes), so
  `genericAgree_sq_one_iff_of_irreducible` drops the nonemptiness conjunct;
  `exists_sqAdmThree_of_irreducible`, `genericAgree_sq_three_iff_of_irreducible` likewise for
  `R.vars = {3, 5, 6, 7}` (through the reversal `Symmetry.gen 2`).

Scope: a reduction only. No quad equation is classified; N2-CAC, the N2 cover, O2 and BHCC stay
open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K] {R : MvPolynomial (Fin 8) K}

/-! ## The induced quad rules and data -/

section Defs

variable (R) in
/-- The quad rule of `R` on the positions `1, 4, 5`: `r₁(a; b, c) = solve (face 0 a 0 0 b c 0)`. -/
noncomputable def sqRuleOne : QuadRule Unit K :=
  fun _ _ a b c ↦ solve (evalP R) (face 0 a 0 0 b c 0)

variable (R) in
/-- The quad rule of `R` on the positions `3, 5, 6`: `r₃(a; b, c) = solve (face 0 0 0 a 0 b c)`. -/
noncomputable def sqRuleThree : QuadRule Unit K :=
  fun _ _ a b c ↦ solve (evalP R) (face 0 0 0 a 0 b c)

variable (R) in
/-- The six-slope regular domain of `sqRuleOne R`. -/
def sqAdmOne : QuadData Unit K → Prop :=
  Cube.Quad.Regular (sqRuleOne R) fun _ _ a b c ↦ slope (evalP R) (face 0 a 0 0 b c 0) ≠ 0

variable (R) in
/-- The six-slope regular domain of `sqRuleThree R`. -/
def sqAdmThree : QuadData Unit K → Prop :=
  Cube.Quad.Regular (sqRuleThree R) fun _ _ a b c ↦ slope (evalP R) (face 0 0 0 a 0 b c) ≠ 0

/-- The quad datum `(x₁; x₁₂, x₁₃, x₁₄)` of an initial datum. -/
def sqDatumOne (v : Initial K) : QuadData Unit K :=
  QuadData.ofValues () () () v.x₁ v.x₁₂ v.x₁₃ v.x₁₄

/-- The quad datum `(x₄; x₁₄, x₂₄, x₃₄)` of an initial datum. -/
def sqDatumThree (v : Initial K) : QuadData Unit K :=
  QuadData.ofValues () () () v.x₄ v.x₁₄ v.x₂₄ v.x₃₄

end Defs

/-! ## Reading only the support -/

section Congr

private theorem agree_one (hR : R.vars ⊆ principalSupport 1) {f g : Fin 8 → K}
    (h1 : f 1 = g 1) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : ∀ v ∈ R.vars, v ≠ 7 → f v = g v := by
  intro v hv h7
  have hv' := hR hv
  fin_cases v <;> simp [principalSupport] at hv' h7 ⊢ <;> assumption

private theorem agree_three (hR : R.vars ⊆ principalSupport 3) {f g : Fin 8 → K}
    (h3 : f 3 = g 3) (h5 : f 5 = g 5) (h6 : f 6 = g 6) : ∀ v ∈ R.vars, v ≠ 7 → f v = g v := by
  intro v hv h7
  have hv' := hR hv
  fin_cases v <;> simp [principalSupport] at hv' h7 ⊢ <;> assumption

private theorem solve_one (hR : R.vars ⊆ principalSupport 1) (f : Fin 8 → K) :
    solve (evalP R) f = sqRuleOne R () () (f 1) (f 4) (f 5) :=
  solve_congr_vars (agree_one hR (by simp [face]) (by simp [face]) (by simp [face]))

private theorem slope_one (hR : R.vars ⊆ principalSupport 1) (f : Fin 8 → K) :
    slope (evalP R) f = slope (evalP R) (face 0 (f 1) 0 0 (f 4) (f 5) 0) :=
  slope_congr_vars (agree_one hR (by simp [face]) (by simp [face]) (by simp [face]))

private theorem solve_three (hR : R.vars ⊆ principalSupport 3) (f : Fin 8 → K) :
    solve (evalP R) f = sqRuleThree R () () (f 3) (f 5) (f 6) :=
  solve_congr_vars (agree_three hR (by simp [face]) (by simp [face]) (by simp [face]))

private theorem slope_three (hR : R.vars ⊆ principalSupport 3) (f : Fin 8 → K) :
    slope (evalP R) f = slope (evalP R) (face 0 0 0 (f 3) 0 (f 5) (f 6)) :=
  slope_congr_vars (agree_three hR (by simp [face]) (by simp [face]) (by simp [face]))

end Congr

/-! ## The face trace for `{1, 4, 5, 7}` -/

section One

/-- **Lower trace for `{1, 4, 5, 7}`**: the three weight-three values `x₁₂₃, x₁₂₄, x₁₃₄` are
the quad values of `sqRuleOne R` at `sqDatumOne v`, and `x₂₃₄ = r₁(x₂; x₂₃, x₂₄)`. -/
theorem sq_one_lower (hR : R.vars ⊆ principalSupport 1) (v : Initial K) :
    v.x₁₂₃ (evalP R) = (sqDatumOne v).x₁₂ (sqRuleOne R) ∧
      v.x₁₂₄ (evalP R) = (sqDatumOne v).x₁₃ (sqRuleOne R) ∧
      v.x₁₃₄ (evalP R) = (sqDatumOne v).x₂₃ (sqRuleOne R) ∧
      v.x₂₃₄ (evalP R) = sqRuleOne R () () v.x₂ v.x₂₃ v.x₂₄ := by
  simp only [Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, solve_one hR,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    QuadData.x₁₂, QuadData.x₁₃, QuadData.x₂₃, sqDatumOne, QuadData.ofValues_x,
    QuadData.ofValues_x₁, QuadData.ofValues_x₂, QuadData.ofValues_x₃]
  simp [face]

/-- **Top trace for `{1, 4, 5, 7}`**: `top₁ = top₂ = T₁`, `top₃ = T₂`, `top₄ = T₃` for the quad
datum `sqDatumOne v`. -/
theorem sq_one_tops (hR : R.vars ⊆ principalSupport 1) (v : Initial K) :
    v.top₁ (evalP R) = (sqDatumOne v).top₁ (sqRuleOne R) ∧
      v.top₂ (evalP R) = (sqDatumOne v).top₁ (sqRuleOne R) ∧
      v.top₃ (evalP R) = (sqDatumOne v).top₂ (sqRuleOne R) ∧
      v.top₄ (evalP R) = (sqDatumOne v).top₃ (sqRuleOne R) := by
  obtain ⟨e1, e2, e3, -⟩ := sq_one_lower hR v
  simp only [Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, solve_one hR,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    QuadData.top₁, QuadData.top₂, QuadData.top₃]
  simp only [face, Matrix.cons_val, e1, e2, e3]
  simp [sqDatumOne]

/-- **Slope trace for `{1, 4, 5, 7}`**: the eight slopes of the test, in the order of
`Initial.FacesSat`, are the slopes at the quad faces of `sqDatumOne v` (the upper face `U₂`
repeats `U₁`), the fourth one being the extra slope at `(x₂; x₂₃, x₂₄)`. -/
theorem sq_one_slopes (hR : R.vars ⊆ principalSupport 1) (v : Initial K) :
    slope (evalP R) v.faceLower₁₂₃ = slope (evalP R) (face 0 v.x₁ 0 0 v.x₁₂ v.x₁₃ 0) ∧
      slope (evalP R) v.faceLower₁₂₄ = slope (evalP R) (face 0 v.x₁ 0 0 v.x₁₂ v.x₁₄ 0) ∧
      slope (evalP R) v.faceLower₁₃₄ = slope (evalP R) (face 0 v.x₁ 0 0 v.x₁₃ v.x₁₄ 0) ∧
      slope (evalP R) v.faceLower₂₃₄ = slope (evalP R) (face 0 v.x₂ 0 0 v.x₂₃ v.x₂₄ 0) ∧
      slope (evalP R) (v.faceUpper₁ (evalP R)) = slope (evalP R) (face 0 v.x₁₂ 0 0
        ((sqDatumOne v).x₁₂ (sqRuleOne R)) ((sqDatumOne v).x₁₃ (sqRuleOne R)) 0) ∧
      slope (evalP R) (v.faceUpper₂ (evalP R)) = slope (evalP R) (face 0 v.x₁₂ 0 0
        ((sqDatumOne v).x₁₂ (sqRuleOne R)) ((sqDatumOne v).x₁₃ (sqRuleOne R)) 0) ∧
      slope (evalP R) (v.faceUpper₃ (evalP R)) = slope (evalP R) (face 0 v.x₁₃ 0 0
        ((sqDatumOne v).x₁₂ (sqRuleOne R)) ((sqDatumOne v).x₂₃ (sqRuleOne R)) 0) ∧
      slope (evalP R) (v.faceUpper₄ (evalP R)) = slope (evalP R) (face 0 v.x₁₄ 0 0
        ((sqDatumOne v).x₁₃ (sqRuleOne R)) ((sqDatumOne v).x₂₃ (sqRuleOne R)) 0) := by
  obtain ⟨e1, e2, e3, -⟩ := sq_one_lower hR v
  simp only [slope_one hR (Initial.faceLower₁₂₃ _), slope_one hR (Initial.faceLower₁₂₄ _),
    slope_one hR (Initial.faceLower₁₃₄ _), slope_one hR (Initial.faceLower₂₃₄ _),
    slope_one hR (Initial.faceUpper₁ _ _), slope_one hR (Initial.faceUpper₂ _ _),
    slope_one hR (Initial.faceUpper₃ _ _), slope_one hR (Initial.faceUpper₄ _ _)]
  simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
    Initial.faceUpper₄]
  simp only [face, Matrix.cons_val, e1, e2, e3, and_self]

/-- **Pointwise regularity for `{1, 4, 5, 7}`**: a datum is eight-slope regular iff its quad
datum is in `sqAdmOne R` and the extra slope at `(x₂; x₂₃, x₂₄)` is nonzero. -/
theorem eightSlopeRegular_sq_one_iff (hR : R.vars ⊆ principalSupport 1) (v : Initial K) :
    v.EightSlopeRegular (evalP R) ↔
      sqAdmOne R (sqDatumOne v) ∧ slope (evalP R) (face 0 v.x₂ 0 0 v.x₂₃ v.x₂₄ 0) ≠ 0 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := sq_one_slopes hR v
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, s1, s2, s3, s4, s5, s6, s7, s8]
  constructor
  · rintro ⟨l1, l2, l3, l4, u1, -, u3, u4⟩
    exact ⟨⟨l1, l2, l3, u1, u3, u4⟩, l4⟩
  · rintro ⟨⟨l1, l2, l3, u1, u3, u4⟩, l4⟩
    exact ⟨l1, l2, l3, l4, u1, u1, u3, u4⟩

/-- **Pointwise agreement for `{1, 4, 5, 7}`**: a datum agrees iff its quad datum is consistent
for `sqRuleOne R` (no regularity needed). -/
theorem agree_sq_one_iff (hR : R.vars ⊆ principalSupport 1) (v : Initial K) :
    v.Agree (evalP R) ↔ (sqDatumOne v).Consistent (sqRuleOne R) := by
  obtain ⟨t1, t2, t3, t4⟩ := sq_one_tops hR v
  simp only [Initial.Agree, QuadData.Consistent, t1, t2, t3, t4, true_and]

/-- **Backward direction for `{1, 4, 5, 7}`, over any field**: a nonempty `sqAdmOne R` on which
`sqRuleOne R` is consistent gives generic agreement (witness `regPoly`). -/
theorem genericAgree_of_sq_one (hMA : PolyMA R) (hR : R.vars ⊆ principalSupport 1)
    (hne : ∃ d, sqAdmOne R d) (hc : (sqRuleOne R).ConsistentOn (sqAdmOne R)) :
    GenericAgree (evalP R) := by
  have hQ := multiAffine_evalP hMA
  obtain ⟨d, hd⟩ := hne
  refine ⟨regPoly (evalP R), ?_, fun z hz ↦ ?_⟩
  · let v₀ : Initial K := ⟨0, d.x, d.x, 0, 0, d.x₁, d.x₂, d.x₃, d.x₁, d.x₂, 0⟩
    have hv₀ : v₀.EightSlopeRegular (evalP R) :=
      (eightSlopeRegular_sq_one_iff hR v₀).mpr ⟨hd, hd.1⟩
    obtain ⟨z₀, hz₀⟩ := initialOfCoords_surjective v₀
    intro h0
    exact (eval_regPoly_ne_zero_iff hQ z₀).mpr (hz₀ ▸ hv₀) (by rw [h0, map_zero])
  · have hr := (eval_regPoly_ne_zero_iff hQ z).mp hz
    exact ⟨hr, (agree_sq_one_iff hR _).mpr
      (hc _ ((eightSlopeRegular_sq_one_iff hR _).mp hr).1)⟩

/-- **Outer square `{1, 4, 5, 7}`**: over an infinite field, for multi-affine `R` with
`R.vars ⊆ {1, 4, 5, 7}`, generic agreement of `R` is equivalent to the consistency of the quad
rule `sqRuleOne R` on its six-slope regular domain, together with nonemptiness of that domain.
Scope: a reduction only; the consistent quad rules are not classified. -/
theorem genericAgree_sq_one_iff [Infinite K] (hMA : PolyMA R)
    (hR : R.vars ⊆ principalSupport 1) :
    GenericAgree (evalP R) ↔ (∃ d, sqAdmOne R d) ∧ (sqRuleOne R).ConsistentOn (sqAdmOne R) := by
  refine ⟨fun h ↦ ?_, fun h ↦ genericAgree_of_sq_one hMA hR h.1 h.2⟩
  have hQ := multiAffine_evalP hMA
  refine ⟨?_, fun d hd ↦ ?_⟩
  · obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
    exact ⟨_, ((eightSlopeRegular_sq_one_iff hR _).mp ha).1⟩
  · have h7 : (7 : Fin 8) ∈ R.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_seven_of_genericAgree hMA h]
      exact one_ne_zero
    obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr (slopePoly_ne_zero_of_mem hMA h7)
    rw [eval_slopePoly, slope_one hR] at hx
    let v : Initial K := ⟨0, d.x, x 1, 0, 0, d.x₁, d.x₂, d.x₃, x 4, x 5, 0⟩
    have hdv : sqDatumOne v = d := QuadData.ofValues_coordinates d
    have hv : v.EightSlopeRegular (evalP R) :=
      (eightSlopeRegular_sq_one_iff hR v).mpr ⟨hdv ▸ hd, hx⟩
    have := (agree_sq_one_iff hR v).mp (agree_of_genericAgree hQ h v hv)
    rwa [hdv] at this

end One

/-! ## The face trace for `{3, 5, 6, 7}` -/

section Three

/-- **Lower trace for `{3, 5, 6, 7}`**: `x₁₂₄, x₁₃₄, x₂₃₄` are the quad values of
`sqRuleThree R` at `sqDatumThree v`, and `x₁₂₃ = r₃(x₃; x₁₃, x₂₃)`. -/
theorem sq_three_lower (hR : R.vars ⊆ principalSupport 3) (v : Initial K) :
    v.x₁₂₄ (evalP R) = (sqDatumThree v).x₁₂ (sqRuleThree R) ∧
      v.x₁₃₄ (evalP R) = (sqDatumThree v).x₁₃ (sqRuleThree R) ∧
      v.x₂₃₄ (evalP R) = (sqDatumThree v).x₂₃ (sqRuleThree R) ∧
      v.x₁₂₃ (evalP R) = sqRuleThree R () () v.x₃ v.x₁₃ v.x₂₃ := by
  simp only [Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, solve_three hR,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    QuadData.x₁₂, QuadData.x₁₃, QuadData.x₂₃, sqDatumThree, QuadData.ofValues_x,
    QuadData.ofValues_x₁, QuadData.ofValues_x₂, QuadData.ofValues_x₃]
  simp [face]

/-- **Top trace for `{3, 5, 6, 7}`**: `top₁ = T₁`, `top₂ = T₂`, `top₃ = top₄ = T₃` for the quad
datum `sqDatumThree v`. -/
theorem sq_three_tops (hR : R.vars ⊆ principalSupport 3) (v : Initial K) :
    v.top₁ (evalP R) = (sqDatumThree v).top₁ (sqRuleThree R) ∧
      v.top₂ (evalP R) = (sqDatumThree v).top₂ (sqRuleThree R) ∧
      v.top₃ (evalP R) = (sqDatumThree v).top₃ (sqRuleThree R) ∧
      v.top₄ (evalP R) = (sqDatumThree v).top₃ (sqRuleThree R) := by
  obtain ⟨e1, e2, e3, -⟩ := sq_three_lower hR v
  simp only [Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, solve_three hR,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    QuadData.top₁, QuadData.top₂, QuadData.top₃]
  simp only [face, Matrix.cons_val, e1, e2, e3]
  simp [sqDatumThree]

/-- **Slope trace for `{3, 5, 6, 7}`**: the eight slopes of the test, in the order of
`Initial.FacesSat`, the first being the extra slope at `(x₃; x₁₃, x₂₃)` and the upper face `U₄`
repeating `U₃`. -/
theorem sq_three_slopes (hR : R.vars ⊆ principalSupport 3) (v : Initial K) :
    slope (evalP R) v.faceLower₁₂₃ = slope (evalP R) (face 0 0 0 v.x₃ 0 v.x₁₃ v.x₂₃) ∧
      slope (evalP R) v.faceLower₁₂₄ = slope (evalP R) (face 0 0 0 v.x₄ 0 v.x₁₄ v.x₂₄) ∧
      slope (evalP R) v.faceLower₁₃₄ = slope (evalP R) (face 0 0 0 v.x₄ 0 v.x₁₄ v.x₃₄) ∧
      slope (evalP R) v.faceLower₂₃₄ = slope (evalP R) (face 0 0 0 v.x₄ 0 v.x₂₄ v.x₃₄) ∧
      slope (evalP R) (v.faceUpper₁ (evalP R)) = slope (evalP R) (face 0 0 0 v.x₁₄ 0
        ((sqDatumThree v).x₁₂ (sqRuleThree R)) ((sqDatumThree v).x₁₃ (sqRuleThree R))) ∧
      slope (evalP R) (v.faceUpper₂ (evalP R)) = slope (evalP R) (face 0 0 0 v.x₂₄ 0
        ((sqDatumThree v).x₁₂ (sqRuleThree R)) ((sqDatumThree v).x₂₃ (sqRuleThree R))) ∧
      slope (evalP R) (v.faceUpper₃ (evalP R)) = slope (evalP R) (face 0 0 0 v.x₃₄ 0
        ((sqDatumThree v).x₁₃ (sqRuleThree R)) ((sqDatumThree v).x₂₃ (sqRuleThree R))) ∧
      slope (evalP R) (v.faceUpper₄ (evalP R)) = slope (evalP R) (face 0 0 0 v.x₃₄ 0
        ((sqDatumThree v).x₁₃ (sqRuleThree R)) ((sqDatumThree v).x₂₃ (sqRuleThree R))) := by
  obtain ⟨e1, e2, e3, -⟩ := sq_three_lower hR v
  simp only [slope_three hR (Initial.faceLower₁₂₃ _), slope_three hR (Initial.faceLower₁₂₄ _),
    slope_three hR (Initial.faceLower₁₃₄ _), slope_three hR (Initial.faceLower₂₃₄ _),
    slope_three hR (Initial.faceUpper₁ _ _), slope_three hR (Initial.faceUpper₂ _ _),
    slope_three hR (Initial.faceUpper₃ _ _), slope_three hR (Initial.faceUpper₄ _ _)]
  simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
    Initial.faceUpper₄]
  simp only [face, Matrix.cons_val, e1, e2, e3, and_self]

/-- **Pointwise regularity for `{3, 5, 6, 7}`**: a datum is eight-slope regular iff its quad
datum is in `sqAdmThree R` and the extra slope at `(x₃; x₁₃, x₂₃)` is nonzero. -/
theorem eightSlopeRegular_sq_three_iff (hR : R.vars ⊆ principalSupport 3) (v : Initial K) :
    v.EightSlopeRegular (evalP R) ↔
      sqAdmThree R (sqDatumThree v) ∧ slope (evalP R) (face 0 0 0 v.x₃ 0 v.x₁₃ v.x₂₃) ≠ 0 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := sq_three_slopes hR v
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, s1, s2, s3, s4, s5, s6, s7, s8]
  constructor
  · rintro ⟨l1, l2, l3, l4, u1, u2, u3, -⟩
    exact ⟨⟨l2, l3, l4, u1, u2, u3⟩, l1⟩
  · rintro ⟨⟨l2, l3, l4, u1, u2, u3⟩, l1⟩
    exact ⟨l1, l2, l3, l4, u1, u2, u3, u3⟩

/-- **Pointwise agreement for `{3, 5, 6, 7}`**: a datum agrees iff its quad datum is consistent
for `sqRuleThree R` (no regularity needed). -/
theorem agree_sq_three_iff (hR : R.vars ⊆ principalSupport 3) (v : Initial K) :
    v.Agree (evalP R) ↔ (sqDatumThree v).Consistent (sqRuleThree R) := by
  obtain ⟨t1, t2, t3, t4⟩ := sq_three_tops hR v
  simp only [Initial.Agree, QuadData.Consistent, t1, t2, t3, t4, and_self]

/-- **Backward direction for `{3, 5, 6, 7}`, over any field**: a nonempty `sqAdmThree R` on
which `sqRuleThree R` is consistent gives generic agreement (witness `regPoly`). -/
theorem genericAgree_of_sq_three (hMA : PolyMA R) (hR : R.vars ⊆ principalSupport 3)
    (hne : ∃ d, sqAdmThree R d) (hc : (sqRuleThree R).ConsistentOn (sqAdmThree R)) :
    GenericAgree (evalP R) := by
  have hQ := multiAffine_evalP hMA
  obtain ⟨d, hd⟩ := hne
  refine ⟨regPoly (evalP R), ?_, fun z hz ↦ ?_⟩
  · let v₀ : Initial K := ⟨0, 0, 0, d.x, d.x, 0, d.x₁, d.x₁, d.x₂, d.x₂, d.x₃⟩
    have hv₀ : v₀.EightSlopeRegular (evalP R) :=
      (eightSlopeRegular_sq_three_iff hR v₀).mpr ⟨hd, hd.1⟩
    obtain ⟨z₀, hz₀⟩ := initialOfCoords_surjective v₀
    intro h0
    exact (eval_regPoly_ne_zero_iff hQ z₀).mpr (hz₀ ▸ hv₀) (by rw [h0, map_zero])
  · have hr := (eval_regPoly_ne_zero_iff hQ z).mp hz
    exact ⟨hr, (agree_sq_three_iff hR _).mpr
      (hc _ ((eightSlopeRegular_sq_three_iff hR _).mp hr).1)⟩

/-- **Outer square `{3, 5, 6, 7}`**: over an infinite field, for multi-affine `R` with
`R.vars ⊆ {3, 5, 6, 7}`, generic agreement of `R` is equivalent to the consistency of the quad
rule `sqRuleThree R` on its six-slope regular domain, together with nonemptiness of that domain.
Scope: a reduction only; the consistent quad rules are not classified. -/
theorem genericAgree_sq_three_iff [Infinite K] (hMA : PolyMA R)
    (hR : R.vars ⊆ principalSupport 3) :
    GenericAgree (evalP R) ↔
      (∃ d, sqAdmThree R d) ∧ (sqRuleThree R).ConsistentOn (sqAdmThree R) := by
  refine ⟨fun h ↦ ?_, fun h ↦ genericAgree_of_sq_three hMA hR h.1 h.2⟩
  have hQ := multiAffine_evalP hMA
  refine ⟨?_, fun d hd ↦ ?_⟩
  · obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
    exact ⟨_, ((eightSlopeRegular_sq_three_iff hR _).mp ha).1⟩
  · have h7 : (7 : Fin 8) ∈ R.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_seven_of_genericAgree hMA h]
      exact one_ne_zero
    obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr (slopePoly_ne_zero_of_mem hMA h7)
    rw [eval_slopePoly, slope_three hR] at hx
    let v : Initial K := ⟨0, 0, 0, x 3, d.x, 0, x 5, d.x₁, x 6, d.x₂, d.x₃⟩
    have hdv : sqDatumThree v = d := QuadData.ofValues_coordinates d
    have hv : v.EightSlopeRegular (evalP R) :=
      (eightSlopeRegular_sq_three_iff hR v).mpr ⟨hdv ▸ hd, hx⟩
    have := (agree_sq_three_iff hR v).mp (agree_of_genericAgree hQ h v hv)
    rwa [hdv] at this

end Three

/-! ## Project-local Mathlib supplement — nonemptiness of the quad domain -/

noncomputable section Nonempty

/-- A polynomial `P` on the quad positions `1, 4, 5`, evaluated at `(z₀; zᵢ, zⱼ)`, as a
polynomial in the four quad values `z₀, …, z₃`. -/
private def lowP (P : MvPolynomial (Fin 8) K) (i j : Fin 4) : MvPolynomial (Fin 4) K :=
  aeval ![0, X 0, 0, 0, X i, X j, 0, 0] P

private theorem eval_lowP (P : MvPolynomial (Fin 8) K) (i j : Fin 4) (z : Fin 4 → K) :
    eval z (lowP P i j) = eval (face 0 (z 0) 0 0 (z i) (z j) 0) P := by
  have e : (fun k ↦ eval z (![0, X 0, 0, 0, X i, X j, 0, 0] k)) =
      face 0 (z 0) 0 0 (z i) (z j) 0 := by
    funext k; fin_cases k <;> simp [face]
  rw [lowP, eval_aeval_eq, e]

variable (R) in
/-- The cleared upper slope `A A' · S(z_k; -B/A, -B'/A')` of the quad rule, with the two solved
values taken at `(z₀; zᵢ, zⱼ)` and `(z₀; zᵢ', zⱼ')`. -/
private def upP (k i j i' j' : Fin 4) : MvPolynomial (Fin 4) K :=
  homog (evalP (slopePoly R))
    ![0, X k, 0, 0, -lowP (constPoly R) i j, -lowP (constPoly R) i' j', 0, 0]
    ![1, 1, 1, 1, lowP (slopePoly R) i j, lowP (slopePoly R) i' j', 1, 1]

private theorem solve_face_eq (a b c : K) :
    solve (evalP R) (face 0 a 0 0 b c 0) =
      -eval (face 0 a 0 0 b c 0) (constPoly R) / eval (face 0 a 0 0 b c 0) (slopePoly R) := by
  rw [solve, eval_constPoly, eval_slopePoly]

private theorem eval_upP (hMA : PolyMA R) (k i j i' j' : Fin 4) (z : Fin 4 → K)
    (h : eval z (lowP (slopePoly R) i j) ≠ 0) (h' : eval z (lowP (slopePoly R) i' j') ≠ 0) :
    eval z (upP R k i j i' j') = eval z (lowP (slopePoly R) i j) *
      eval z (lowP (slopePoly R) i' j') * slope (evalP R) (face 0 (z k) 0 0
        (solve (evalP R) (face 0 (z 0) 0 0 (z i) (z j) 0))
        (solve (evalP R) (face 0 (z 0) 0 0 (z i') (z j') 0)) 0) := by
  have hQ := multiAffine_evalP (polyMA_slopePoly hMA)
  rw [eval_lowP] at h h'
  rw [upP, eval_homog, homog_scaled hQ (f := face 0 (z k) 0 0
    (solve (evalP R) (face 0 (z 0) 0 0 (z i) (z j) 0))
    (solve (evalP R) (face 0 (z 0) 0 0 (z i') (z j') 0)) 0)]
  · rw [evalP, eval_slopePoly, Fin.prod_univ_eight]
    simp [eval_lowP]
  · intro m
    fin_cases m <;> simp [eval_lowP, h, h']
  · have e1 : -eval (face 0 (z 0) 0 0 (z i) (z j) 0) (constPoly R) =
        eval (face 0 (z 0) 0 0 (z i) (z j) 0) (slopePoly R) *
          solve (evalP R) (face 0 (z 0) 0 0 (z i) (z j) 0) := by
      rw [solve_face_eq]; field_simp
    have e2 : -eval (face 0 (z 0) 0 0 (z i') (z j') 0) (constPoly R) =
        eval (face 0 (z 0) 0 0 (z i') (z j') 0) (slopePoly R) *
          solve (evalP R) (face 0 (z 0) 0 0 (z i') (z j') 0) := by
      rw [solve_face_eq]; field_simp
    have f4 : ∀ a b c d e g : K, face a b c d e g 0 4 = e := fun _ _ _ _ _ _ ↦ rfl
    have f5 : ∀ a b c d e g : K, face a b c d e g 0 5 = g := fun _ _ _ _ _ _ ↦ rfl
    intro m
    fin_cases m <;> simp [eval_lowP, f4, f5, e1, e2] <;> simp [face]

/-- **Assembly**: if the three lower slope polynomials and the three cleared upper slope
polynomials are nonzero, the quad domain `sqAdmOne R` is nonempty (infinite field). -/
private theorem exists_sqAdmOne_of_ne_zero [Infinite K] (hMA : PolyMA R)
    (l1 : lowP (slopePoly R) 1 2 ≠ 0) (l2 : lowP (slopePoly R) 1 3 ≠ 0)
    (l3 : lowP (slopePoly R) 2 3 ≠ 0) (u1 : upP R 1 1 2 1 3 ≠ 0) (u2 : upP R 2 1 2 2 3 ≠ 0)
    (u3 : upP R 3 1 3 2 3 ≠ 0) : ∃ d, sqAdmOne R d := by
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero l1 l2) l3) u1) u2) u3)
  simp only [map_mul, mul_ne_zero_iff] at hz
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, g1⟩, g2⟩, g3⟩ := hz
  rw [eval_upP hMA _ _ _ _ _ z h1 h2] at g1
  rw [eval_upP hMA _ _ _ _ _ z h1 h3] at g2
  rw [eval_upP hMA _ _ _ _ _ z h2 h3] at g3
  rw [eval_lowP, eval_slopePoly] at h1 h2 h3
  exact ⟨QuadData.ofValues () () () (z 0) (z 1) (z 2) (z 3), h1, h2, h3,
    right_ne_zero_of_mul g1, right_ne_zero_of_mul g2, right_ne_zero_of_mul g3⟩

/-- A lower slope polynomial is nonzero once some face has nonzero slope. -/
private theorem lowP_ne_zero (hR : R.vars ⊆ principalSupport 1) {q : Fin 8 → K}
    (hq : slope (evalP R) q ≠ 0) {i j : Fin 4} (z : Fin 4 → K) (h0 : z 0 = q 1) (hi : z i = q 4)
    (hj : z j = q 5) : lowP (slopePoly R) i j ≠ 0 := fun h ↦ by
  have := congrArg (MvPolynomial.eval z) h
  rw [eval_lowP, eval_slopePoly, map_zero, h0, hi, hj, ← slope_one hR] at this
  exact hq this

/-- A cleared upper slope polynomial is nonzero once it is realized with nonzero slopes. -/
private theorem upP_ne_zero_of (hMA : PolyMA R) {k i j i' j' : Fin 4} (z : Fin 4 → K)
    (h1 : slope (evalP R) (face 0 (z 0) 0 0 (z i) (z j) 0) ≠ 0)
    (h2 : slope (evalP R) (face 0 (z 0) 0 0 (z i') (z j') 0) ≠ 0)
    (h3 : slope (evalP R) (face 0 (z k) 0 0 (solve (evalP R) (face 0 (z 0) 0 0 (z i) (z j) 0))
      (solve (evalP R) (face 0 (z 0) 0 0 (z i') (z j') 0)) 0) ≠ 0) :
    upP R k i j i' j' ≠ 0 := fun h ↦ by
  have e1 : eval z (lowP (slopePoly R) i j) ≠ 0 := by rwa [eval_lowP, eval_slopePoly]
  have e2 : eval z (lowP (slopePoly R) i' j') ≠ 0 := by rwa [eval_lowP, eval_slopePoly]
  have := congrArg (MvPolynomial.eval z) h
  rw [eval_upP hMA k i j i' j' z e1 e2, map_zero] at this
  exact mul_ne_zero (mul_ne_zero e1 e2) h3 this

/-- The denominator `A₁ X_m + B₁` of a slot root, renamed by an injective `c` avoiding `m` on
the variables of `R` other than `t, 7`, is nonzero when `D_t ≠ 0`. -/
private theorem slotDen_ne_zero {t m : Fin 8} {c : Fin 8 → Fin 8} (hc : Injective c)
    (hm : ∀ v ∈ (R.vars.erase t).erase 7, c v ≠ m)
    (hD : splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t ≠ 0) :
    rename c (splitA₁ R t) * X m + rename c (splitB₁ R t) ≠ 0 := by
  obtain ⟨-, ha, -, hb⟩ := vars_split_subset (R := R) (t := t)
  have nm : ∀ P : MvPolynomial (Fin 8) K, P.vars ⊆ (R.vars.erase t).erase 7 →
      m ∉ (rename c P).vars := fun P hP hm' ↦ by
    obtain ⟨v, hv, hcv⟩ := Finset.mem_image.mp (vars_rename c P hm')
    exact hm v (hP hv) hcv
  intro h0
  obtain ⟨e1, e2⟩ := eq_zero_of_add_X_mul_eq_zero (nm _ hb) (nm _ ha) (by rw [← h0]; ring)
  apply hD
  have hA : splitA₁ R t = 0 := rename_injective c hc (by rw [e2, map_zero])
  have hB : splitB₁ R t = 0 := rename_injective c hc (by rw [e1, map_zero])
  rw [hA, hB]
  ring

/-- One slot root: the face updated at slot `t` by the slot root of `w` has nonzero slope and
solved value `w`. -/
private theorem slot_step (hMA : PolyMA R) {t : Fin 8} (ht : t ≠ 7) (f : Fin 8 → K) {w : K}
    (hh : eval f (splitA₁ R t) * w + eval f (splitB₁ R t) ≠ 0)
    (hD : eval f (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t) ≠ 0) :
    slope (evalP R) (update f t (slotRoot R t f w)) ≠ 0 ∧
      solve (evalP R) (update f t (slotRoot R t f w)) = w := by
  refine ⟨?_, solve_update_slotRoot hMA ht f hh hD⟩
  rw [slope_update_slotRoot hMA ht f hh]
  exact div_ne_zero hD hh

private theorem degreeOf_seven_of_vars (hMA : PolyMA R) (hv : R.vars = principalSupport 1) :
    R.degreeOf 7 = 1 := by
  have h7 : (7 : Fin 8) ∈ R.vars := by rw [hv]; decide
  have := mem_vars_iff_degreeOf_ne_zero.mp h7
  have := hMA 7
  omega

/-- The variables of the split polynomials at slot `t`. -/
private theorem mem_vars_split {t v : Fin 8} :
    (v ∈ (splitA₁ R t).vars → v ≠ t ∧ v ≠ 7 ∧ v ∈ R.vars) ∧
      (v ∈ (splitB₁ R t).vars → v ≠ t ∧ v ≠ 7 ∧ v ∈ R.vars) := by
  obtain ⟨-, ha, -, hb⟩ := vars_split_subset (R := R) (t := t)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := ha h
    simp only [Finset.mem_erase] at this
    exact ⟨this.2.1, this.1, this.2.2⟩
  · have := hb h
    simp only [Finset.mem_erase] at this
    exact ⟨this.2.1, this.1, this.2.2⟩

/-- **Realization of the first cleared upper slope**: slot roots in `x₂` and `x₃` (slot `5` of
the faces `(x; x₁, ·)`) make `(x₁; x₁₂, x₁₃)` a free point. -/
private theorem upP_one_ne_zero [Infinite K] (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 1) : upP R 1 1 2 1 3 ≠ 0 := by
  have h7 := degreeOf_seven_of_vars hMA hv
  have hsub : R.vars ⊆ principalSupport 1 := hv.le
  have hD := splitDet_ne_zero hirr hMA h7 (t := 5) (by decide) (by rw [hv]; decide)
  have hS := slopePoly_ne_zero_of_mem hMA (by rw [hv]; decide)
  have hπ : Injective (![0, 4, 2, 3, 5, 6, 1, 7] : Fin 8 → Fin 8) := by decide
  have hS' : rename (![0, 4, 2, 3, 5, 6, 1, 7] : Fin 8 → Fin 8) (slopePoly R) ≠ 0 := fun h ↦
    hS (rename_injective _ hπ (by rw [h, map_zero]))
  have hJ := mul_ne_zero (mul_ne_zero (mul_ne_zero hD
    (slotDen_ne_zero (R := R) (m := 5) injective_id (fun v hv' ↦ by
      rw [hv] at hv'; revert hv'; revert v; decide) hD))
    (slotDen_ne_zero (R := R) (m := 6) injective_id (fun v hv' ↦ by
      rw [hv] at hv'; revert hv'; revert v; decide) hD)) hS'
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr hJ
  simp only [map_mul, map_add, eval_X, eval_rename, mul_ne_zero_iff] at hp
  obtain ⟨⟨⟨hpD, hp1⟩, hp2⟩, hpS⟩ := hp
  have key : ∀ P : MvPolynomial (Fin 8) K, (∀ v ∈ P.vars, v ≠ 5 ∧ v ≠ 7 ∧ v ∈ R.vars) →
      eval p P = eval (face 0 (p 1) 0 0 (p 4) 0 0) P := fun P hP ↦
    evalP_congr_vars fun v hvP ↦ by
      obtain ⟨h5, h7', hvR⟩ := hP v hvP
      rw [hv] at hvR
      revert h5 h7' hvR
      fin_cases v <;> simp [face, principalSupport]
  have hfD : eval (face 0 (p 1) 0 0 (p 4) 0 0)
      (splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5) ≠ 0 := by
    rw [← key _ fun v hv ↦ mem_vars_splitDet hv]; exact hpD
  have hh : ∀ m, eval (p ∘ id) (splitA₁ R 5) * p m + eval (p ∘ id) (splitB₁ R 5) ≠ 0 →
      eval (face 0 (p 1) 0 0 (p 4) 0 0) (splitA₁ R 5) * p m +
        eval (face 0 (p 1) 0 0 (p 4) 0 0) (splitB₁ R 5) ≠ 0 := fun m h ↦ by
    rw [← key (splitA₁ R 5) fun v hv ↦ (mem_vars_split (t := 5) (v := v)).1 hv,
      ← key (splitB₁ R 5) fun v hv ↦ (mem_vars_split (t := 5) (v := v)).2 hv]
    exact h
  obtain ⟨s2, r2⟩ := slot_step hMA (t := 5) (by decide) _ (hh 5 hp1) hfD
  obtain ⟨s3, r3⟩ := slot_step hMA (t := 5) (by decide) _ (hh 6 hp2) hfD
  rw [face_update_five] at s2 r2 s3 r3
  refine upP_ne_zero_of hMA ![p 1, p 4, slotRoot R 5 (face 0 (p 1) 0 0 (p 4) 0 0) (p 5),
    slotRoot R 5 (face 0 (p 1) 0 0 (p 4) 0 0) (p 6)] s2 s3 ?_
  show slope (evalP R) (face 0 (p 4) 0 0
    (solve (evalP R) (face 0 (p 1) 0 0 (p 4) (slotRoot R 5 (face 0 (p 1) 0 0 (p 4) 0 0) (p 5)) 0))
    (solve (evalP R) (face 0 (p 1) 0 0 (p 4) (slotRoot R 5 (face 0 (p 1) 0 0 (p 4) 0 0) (p 6)) 0))
    0) ≠ 0
  rw [r2, r3]
  rw [eval_slopePoly, slope_one hsub] at hpS
  simpa using hpS

/-- **Realization of the second cleared upper slope**: slot roots in `x₁` (slot `4` of
`(x; ·, x₂)`) and `x₃` (slot `5` of `(x; x₂, ·)`) make `(x₂; x₁₂, x₂₃)` a free point. -/
private theorem upP_two_ne_zero [Infinite K] (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 1) : upP R 2 1 2 2 3 ≠ 0 := by
  have h7 := degreeOf_seven_of_vars hMA hv
  have hsub : R.vars ⊆ principalSupport 1 := hv.le
  have hD4 := splitDet_ne_zero hirr hMA h7 (t := 4) (by decide) (by rw [hv]; decide)
  have hD5 := splitDet_ne_zero hirr hMA h7 (t := 5) (by decide) (by rw [hv]; decide)
  have hS := slopePoly_ne_zero_of_mem hMA (by rw [hv]; decide)
  have hσ : Injective (![0, 1, 2, 3, 5, 4, 6, 7] : Fin 8 → Fin 8) := by decide
  have hπ : Injective (![0, 5, 2, 3, 4, 6, 1, 7] : Fin 8 → Fin 8) := by decide
  have hS' : rename (![0, 5, 2, 3, 4, 6, 1, 7] : Fin 8 → Fin 8) (slopePoly R) ≠ 0 := fun h ↦
    hS (rename_injective _ hπ (by rw [h, map_zero]))
  have hD5' : rename (![0, 1, 2, 3, 5, 4, 6, 7] : Fin 8 → Fin 8)
      (splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5) ≠ 0 := fun h ↦
    hD5 (rename_injective _ hσ (by rw [h, map_zero]))
  have hJ := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD4
    (slotDen_ne_zero (R := R) (m := 4) injective_id (fun v hv' ↦ by
      rw [hv] at hv'; revert hv'; revert v; decide) hD4)) hD5')
    (slotDen_ne_zero (R := R) (m := 6) hσ (fun v hv' ↦ by
      rw [hv] at hv'; revert hv'; revert v; decide) hD5)) hS'
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr hJ
  simp only [map_mul, map_add, eval_X, eval_rename, mul_ne_zero_iff] at hp
  obtain ⟨⟨⟨⟨hpD4, hp1⟩, hpD5⟩, hp2⟩, hpS⟩ := hp
  have key4 : ∀ P : MvPolynomial (Fin 8) K, (∀ v ∈ P.vars, v ≠ 4 ∧ v ≠ 7 ∧ v ∈ R.vars) →
      eval (p ∘ id) P = eval (face 0 (p 1) 0 0 0 (p 5) 0) P := fun P hP ↦
    evalP_congr_vars fun v hvP ↦ by
      obtain ⟨h4, h7', hvR⟩ := hP v hvP
      rw [hv] at hvR
      revert h4 h7' hvR
      fin_cases v <;> simp [face, principalSupport]
  have key5 : ∀ P : MvPolynomial (Fin 8) K, (∀ v ∈ P.vars, v ≠ 5 ∧ v ≠ 7 ∧ v ∈ R.vars) →
      eval (p ∘ ![0, 1, 2, 3, 5, 4, 6, 7]) P = eval (face 0 (p 1) 0 0 (p 5) 0 0) P :=
    fun P hP ↦ evalP_congr_vars fun v hvP ↦ by
      obtain ⟨h5, h7', hvR⟩ := hP v hvP
      rw [hv] at hvR
      revert h5 h7' hvR
      fin_cases v <;> simp [face, principalSupport]
  have hfD4 : eval (face 0 (p 1) 0 0 0 (p 5) 0)
      (splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4) ≠ 0 := by
    rw [← key4 _ fun v hv ↦ mem_vars_splitDet hv]; exact hpD4
  have hfD5 : eval (face 0 (p 1) 0 0 (p 5) 0 0)
      (splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5) ≠ 0 := by
    rw [← key5 _ fun v hv ↦ mem_vars_splitDet hv]; exact hpD5
  have hh1 : eval (face 0 (p 1) 0 0 0 (p 5) 0) (splitA₁ R 4) * p 4 +
      eval (face 0 (p 1) 0 0 0 (p 5) 0) (splitB₁ R 4) ≠ 0 := by
    rw [← key4 (splitA₁ R 4) fun v hv ↦ (mem_vars_split (t := 4) (v := v)).1 hv,
      ← key4 (splitB₁ R 4) fun v hv ↦ (mem_vars_split (t := 4) (v := v)).2 hv]
    exact hp1
  have hh2 : eval (face 0 (p 1) 0 0 (p 5) 0 0) (splitA₁ R 5) * p 6 +
      eval (face 0 (p 1) 0 0 (p 5) 0 0) (splitB₁ R 5) ≠ 0 := by
    rw [← key5 (splitA₁ R 5) fun v hv ↦ (mem_vars_split (t := 5) (v := v)).1 hv,
      ← key5 (splitB₁ R 5) fun v hv ↦ (mem_vars_split (t := 5) (v := v)).2 hv]
    exact hp2
  obtain ⟨s1, r1⟩ := slot_step hMA (t := 4) (by decide) _ hh1 hfD4
  obtain ⟨s2, r2⟩ := slot_step hMA (t := 5) (by decide) _ hh2 hfD5
  rw [face_update_four] at s1 r1
  rw [face_update_five] at s2 r2
  refine upP_ne_zero_of hMA ![p 1, slotRoot R 4 (face 0 (p 1) 0 0 0 (p 5) 0) (p 4), p 5,
    slotRoot R 5 (face 0 (p 1) 0 0 (p 5) 0 0) (p 6)] s1 s2 ?_
  show slope (evalP R) (face 0 (p 5) 0 0
    (solve (evalP R) (face 0 (p 1) 0 0 (slotRoot R 4 (face 0 (p 1) 0 0 0 (p 5) 0) (p 4)) (p 5) 0))
    (solve (evalP R) (face 0 (p 1) 0 0 (p 5) (slotRoot R 5 (face 0 (p 1) 0 0 (p 5) 0 0) (p 6)) 0))
    0) ≠ 0
  rw [r1, r2]
  rw [eval_slopePoly, slope_one hsub] at hpS
  simpa using hpS

/-- **Realization of the third cleared upper slope**: slot roots in `x₁` and `x₂` (slot `4` of
the faces `(x; ·, x₃)`) make `(x₃; x₁₃, x₂₃)` a free point. -/
private theorem upP_three_ne_zero [Infinite K] (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 1) : upP R 3 1 3 2 3 ≠ 0 := by
  have h7 := degreeOf_seven_of_vars hMA hv
  have hsub : R.vars ⊆ principalSupport 1 := hv.le
  have hD4 := splitDet_ne_zero hirr hMA h7 (t := 4) (by decide) (by rw [hv]; decide)
  have hS := slopePoly_ne_zero_of_mem hMA (by rw [hv]; decide)
  have hπ : Injective (![0, 5, 2, 3, 4, 6, 1, 7] : Fin 8 → Fin 8) := by decide
  have hS' : rename (![0, 5, 2, 3, 4, 6, 1, 7] : Fin 8 → Fin 8) (slopePoly R) ≠ 0 := fun h ↦
    hS (rename_injective _ hπ (by rw [h, map_zero]))
  have hJ := mul_ne_zero (mul_ne_zero (mul_ne_zero hD4
    (slotDen_ne_zero (R := R) (m := 4) injective_id (fun v hv' ↦ by
      rw [hv] at hv'; revert hv'; revert v; decide) hD4))
    (slotDen_ne_zero (R := R) (m := 6) injective_id (fun v hv' ↦ by
      rw [hv] at hv'; revert hv'; revert v; decide) hD4)) hS'
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr hJ
  simp only [map_mul, map_add, eval_X, eval_rename, mul_ne_zero_iff] at hp
  obtain ⟨⟨⟨hpD, hp1⟩, hp2⟩, hpS⟩ := hp
  have key : ∀ P : MvPolynomial (Fin 8) K, (∀ v ∈ P.vars, v ≠ 4 ∧ v ≠ 7 ∧ v ∈ R.vars) →
      eval (p ∘ id) P = eval (face 0 (p 1) 0 0 0 (p 5) 0) P := fun P hP ↦
    evalP_congr_vars fun v hvP ↦ by
      obtain ⟨h4, h7', hvR⟩ := hP v hvP
      rw [hv] at hvR
      revert h4 h7' hvR
      fin_cases v <;> simp [face, principalSupport]
  have hfD : eval (face 0 (p 1) 0 0 0 (p 5) 0)
      (splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4) ≠ 0 := by
    rw [← key _ fun v hv ↦ mem_vars_splitDet hv]; exact hpD
  have hh : ∀ m, eval (p ∘ id) (splitA₁ R 4) * p m + eval (p ∘ id) (splitB₁ R 4) ≠ 0 →
      eval (face 0 (p 1) 0 0 0 (p 5) 0) (splitA₁ R 4) * p m +
        eval (face 0 (p 1) 0 0 0 (p 5) 0) (splitB₁ R 4) ≠ 0 := fun m h ↦ by
    rw [← key (splitA₁ R 4) fun v hv ↦ (mem_vars_split (t := 4) (v := v)).1 hv,
      ← key (splitB₁ R 4) fun v hv ↦ (mem_vars_split (t := 4) (v := v)).2 hv]
    exact h
  obtain ⟨s1, r1⟩ := slot_step hMA (t := 4) (by decide) _ (hh 4 hp1) hfD
  obtain ⟨s2, r2⟩ := slot_step hMA (t := 4) (by decide) _ (hh 6 hp2) hfD
  rw [face_update_four] at s1 r1 s2 r2
  refine upP_ne_zero_of hMA ![p 1, slotRoot R 4 (face 0 (p 1) 0 0 0 (p 5) 0) (p 4),
    slotRoot R 4 (face 0 (p 1) 0 0 0 (p 5) 0) (p 6), p 5] s1 s2 ?_
  show slope (evalP R) (face 0 (p 5) 0 0
    (solve (evalP R) (face 0 (p 1) 0 0 (slotRoot R 4 (face 0 (p 1) 0 0 0 (p 5) 0) (p 4)) (p 5) 0))
    (solve (evalP R) (face 0 (p 1) 0 0 (slotRoot R 4 (face 0 (p 1) 0 0 0 (p 5) 0) (p 6)) (p 5) 0))
    0) ≠ 0
  rw [r1, r2]
  rw [eval_slopePoly, slope_one hsub] at hpS
  simpa using hpS

/-- **The regular quad domain is nonempty**: over an infinite field, for irreducible multi-affine
`R` with `R.vars = {1, 4, 5, 7}`, some quad datum lies in `sqAdmOne R`. Project-local
(nonemptiness conjunct of `genericAgree_sq_one_iff`). -/
theorem exists_sqAdmOne_of_irreducible [Infinite K] (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 1) : ∃ d, sqAdmOne R d := by
  have hsub : R.vars ⊆ principalSupport 1 := hv.le
  obtain ⟨q, hq⟩ := exists_eval_ne_zero_iff.mpr (slopePoly_ne_zero_of_mem hMA (by rw [hv]; decide))
  rw [eval_slopePoly] at hq
  exact exists_sqAdmOne_of_ne_zero hMA (lowP_ne_zero hsub hq ![q 1, q 4, q 5, 0] rfl rfl rfl)
    (lowP_ne_zero hsub hq ![q 1, q 4, 0, q 5] rfl rfl rfl)
    (lowP_ne_zero hsub hq ![q 1, 0, q 4, q 5] rfl rfl rfl) (upP_one_ne_zero hirr hMA hv)
    (upP_two_ne_zero hirr hMA hv) (upP_three_ne_zero hirr hMA hv)

/-- **Outer square `{1, 4, 5, 7}`, irreducible case**: over an infinite field, for irreducible
multi-affine `R` with `R.vars = {1, 4, 5, 7}`, generic agreement is equivalent to consistency of
`sqRuleOne R` on `sqAdmOne R` (the nonemptiness conjunct is automatic). Scope: a reduction only;
the consistent quad rules are not classified. -/
theorem genericAgree_sq_one_iff_of_irreducible [Infinite K] (hirr : Irreducible R)
    (hMA : PolyMA R) (hv : R.vars = principalSupport 1) :
    GenericAgree (evalP R) ↔ (sqRuleOne R).ConsistentOn (sqAdmOne R) := by
  rw [genericAgree_sq_one_iff hMA hv.le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨exists_sqAdmOne_of_irreducible hirr hMA hv, h⟩⟩

private theorem sqFace_comp_gen_two (a b c : K) :
    face 0 a 0 0 b c 0 ∘ Symmetry.gen 2 = face 0 0 0 a 0 c b := by
  funext j; fin_cases j <;> rfl

private theorem sqSlope_rename_gen_two (F : Fin 8 → K) :
    slope (evalP (rename (Symmetry.gen 2) R)) F = slope (evalP R) (F ∘ Symmetry.gen 2) := by
  simp only [slope, evalP, eval_rename, ← update_comp_gen_two]

private theorem sqSolve_rename_gen_two (F : Fin 8 → K) :
    solve (evalP (rename (Symmetry.gen 2) R)) F = solve (evalP R) (F ∘ Symmetry.gen 2) := by
  rw [solve, solve, sqSlope_rename_gen_two]
  simp only [evalP, eval_rename, ← update_comp_gen_two]

/-- **The regular quad domain is nonempty for `{3, 5, 6, 7}`**: over an infinite field, for
irreducible multi-affine `R` with `R.vars = {3, 5, 6, 7}`, some quad datum lies in
`sqAdmThree R`. Transported from `exists_sqAdmOne_of_irreducible` through the reversal
`Symmetry.gen 2`, which swaps the two side arguments of the quad rule and reverses the three
quad directions. Project-local. -/
theorem exists_sqAdmThree_of_irreducible [Infinite K] (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 3) : ∃ d, sqAdmThree R d := by
  have hv' : (rename (Symmetry.gen 2) R).vars = principalSupport 1 := by
    ext j
    rw [mem_vars_rename_gen_two_iff, hv]
    fin_cases j <;> decide
  obtain ⟨d, hd⟩ := exists_sqAdmOne_of_irreducible (irreducible_rename_gen_two hirr)
    (polyMA_rename_gen_two hMA) hv'
  have hr : ∀ a b c : K, sqRuleOne (rename (Symmetry.gen 2) R) () () a b c =
      sqRuleThree R () () a c b := fun a b c ↦ by
    rw [sqRuleOne, sqRuleThree, sqSolve_rename_gen_two, sqFace_comp_gen_two]
  have hs : ∀ a b c : K, slope (evalP (rename (Symmetry.gen 2) R)) (face 0 a 0 0 b c 0) =
      slope (evalP R) (face 0 0 0 a 0 c b) := fun a b c ↦ by
    rw [sqSlope_rename_gen_two, sqFace_comp_gen_two]
  obtain ⟨l1, l2, l3, u1, u2, u3⟩ := hd
  simp only [hs, QuadData.x₁₂, QuadData.x₁₃, QuadData.x₂₃, hr] at l1 l2 l3 u1 u2 u3
  exact ⟨QuadData.ofValues () () () d.x d.x₃ d.x₂ d.x₁, l3, l2, l1, u3, u2, u1⟩

/-- **Outer square `{3, 5, 6, 7}`, irreducible case**: over an infinite field, for irreducible
multi-affine `R` with `R.vars = {3, 5, 6, 7}`, generic agreement is equivalent to consistency of
`sqRuleThree R` on `sqAdmThree R`. Scope: a reduction only; the consistent quad rules are not
classified. -/
theorem genericAgree_sq_three_iff_of_irreducible [Infinite K] (hirr : Irreducible R)
    (hMA : PolyMA R) (hv : R.vars = principalSupport 3) :
    GenericAgree (evalP R) ↔ (sqRuleThree R).ConsistentOn (sqAdmThree R) := by
  rw [genericAgree_sq_three_iff hMA hv.le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨exists_sqAdmThree_of_irreducible hirr hMA hv, h⟩⟩

end Nonempty

end IntegrableSystems.CubeType
