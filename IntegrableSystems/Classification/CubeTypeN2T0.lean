module

public import IntegrableSystems.Classification.CubeTypeN2TripleDiag

/-!
# N2 support `{1, …, 7}`, class T0: pair agreement and the face formulas

Blueprint chapter `Classification_CubeTypeN2T0`.

* `crossPoly_eq_zero_of_genericAgree`, `solve_upperFace_eq_of_genericAgree`,
  `not_genericAgree_of_pair_disagree`: under generic agreement every cross polynomial vanishes,
  so any two upper faces with nonzero slopes (over four regular lower faces) have equal tops;
  the other two upper faces may be singular.
* `t0Form`, `eval_t0Form`, `polyMA_t0Form`: the T0 form `(X₄ - X₅) P + (X₅ - X₆) P'`.
* `slope_t0Form_ef`, `solve_t0Form_ef`, `slope_t0Form_de`, `solve_t0Form_de`: on faces with
  `f₅ = f₆` (resp. `f₄ = f₅`) the T0 form factors and its solve is the solve of `P` (resp. `P'`).
* `solve_update_eq_of_splitDet_eq_zero`: `D_u = 0` makes the solve independent of slot `u`.
* `slotRoot`, `slope_update_slotRoot`, `solve_update_slotRoot`: the root of a face equation in
  one slot with prescribed solved value.
* `ef_solve_eq_of_genericAgree`, `de_solve_eq_of_genericAgree`: the pointwise forms of PL34 and
  PL12.
* `n2ShiftDifference`, `n2ShiftDifferencePacket`, `polyMA/multiAffine_n2ShiftDifference`,
  `n2ShiftDifference_packet`, `not_genericAgree_n2ShiftDifference`,
  `tdiag/vars/irreducible_n2ShiftDifference`: the shift-difference family is T0, of full
  support, irreducible, and fails generic agreement (`κ ≠ 0`, infinite field). Its membership
  in the full N2 residual is not claimed.

Scope: tools for the T0 theorem and one excluded named family. The T0 theorem, the class T1, N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — pair agreement -/

section PairAgreement

variable {Q : (Fin 8 → K) → K}

/-- **All cross polynomials vanish** under generic agreement (from `C₀ⱼ = 0` via the ring
identity `A₀ C_ij = A_i C₀ⱼ - A_j C₀ᵢ` and `A₀ ≠ 0`). Project-local. -/
theorem crossPoly_eq_zero_of_genericAgree [Infinite K] (hQ : MultiAffine Q)
    (h : GenericAgree Q) (i j : Fin 4) : crossPoly Q i j = 0 := by
  obtain ⟨hG, h1, h2, h3⟩ := (genericAgree_iff hQ).mp h
  have hA0 : upperA Q 0 ≠ 0 := by
    intro h0
    apply hG
    rw [regPoly, Finset.prod_eq_zero (Finset.mem_univ 0) h0, mul_zero]
  have hC : ∀ k, crossPoly Q 0 k = 0 := by
    intro k
    fin_cases k
    · simp [crossPoly]
    · exact h1
    · exact h2
    · exact h3
  have key : upperA Q 0 * crossPoly Q i j =
      upperA Q i * crossPoly Q 0 j - upperA Q j * crossPoly Q 0 i := by
    simp only [crossPoly]; ring
  rw [hC, hC, mul_zero, mul_zero, sub_zero] at key
  exact (mul_eq_zero.mp key).resolve_left hA0

/-- **Two regular upper faces agree**: over an infinite field, under generic agreement, at a
datum with four nonzero lower slopes, any two upper faces with nonzero slopes have equal
solved tops. No condition on the other two upper faces. Project-local. -/
theorem solve_upperFace_eq_of_genericAgree [Infinite K] (hQ : MultiAffine Q)
    (h : GenericAgree Q) (v : Initial K) (hl : ∀ ℓ, slope Q (v.lowerFace ℓ) ≠ 0) {i j : Fin 4}
    (hi : slope Q (v.upperFace Q i) ≠ 0) (hj : slope Q (v.upperFace Q j) ≠ 0) :
    solve Q (v.upperFace Q i) = solve Q (v.upperFace Q j) := by
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  have hA : ∀ k, slope Q ((initialOfCoords z).upperFace Q k) ≠ 0 →
      eval z (upperA Q k) ≠ 0 := fun k hk ↦ by
    rw [eval_upperA hQ z k fun _ ↦ hl _]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hl _) hk
  have hc := congrArg (MvPolynomial.eval z) (crossPoly_eq_zero_of_genericAgree hQ h i j)
  rw [crossPoly, map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at hc
  rw [solve_upperFace_eq hQ z i (fun _ ↦ hl _), solve_upperFace_eq hQ z j (fun _ ↦ hl _),
    neg_div, neg_div, neg_inj, div_eq_div_iff (hA i hi) (hA j hj)]
  exact hc

/-- **Pair-disagreement obstruction**: over an infinite field, a datum with four nonzero lower
slopes and two upper faces with nonzero slopes but different tops excludes generic
agreement. Strengthens `not_genericAgree_of_regular_disagree`. Project-local. -/
theorem not_genericAgree_of_pair_disagree [Infinite K] (hQ : MultiAffine Q) (v : Initial K)
    (hl : ∀ ℓ, slope Q (v.lowerFace ℓ) ≠ 0) {i j : Fin 4}
    (hi : slope Q (v.upperFace Q i) ≠ 0) (hj : slope Q (v.upperFace Q j) ≠ 0)
    (hne : solve Q (v.upperFace Q i) ≠ solve Q (v.upperFace Q j)) : ¬ GenericAgree Q :=
  fun h ↦ hne (solve_upperFace_eq_of_genericAgree hQ h v hl hi hj)

end PairAgreement

/-! ## Project-local Mathlib supplement — the T0 form on special faces -/

noncomputable section T0Form

/-- The **T0 form** `(X₄ - X₅) P + (X₅ - X₆) P'`. Project-local. -/
def t0Form (P P' : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  (X 4 - X 5) * P + (X 5 - X 6) * P'

/-- Evaluation of the T0 form (any `P, P'`). Project-local. -/
theorem eval_t0Form (P P' : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    evalP (t0Form P P') f = (f 4 - f 5) * evalP P f + (f 5 - f 6) * evalP P' f := by
  simp [t0Form, evalP]

private theorem degreeOf_eq_zero_of_notMem {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

/-- **The T0 form is multi-affine** for multi-affine `P` free of `X₄, X₅` and `P'` free of
`X₅, X₆`. Project-local. -/
theorem polyMA_t0Form {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars) :
    PolyMA (t0Form P P') := by
  intro v
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_)
    ((degreeOf_mul_le _ _ _).trans ?_))
  · have hX : (X 4 - X 5 : MvPolynomial (Fin 8) K).degreeOf v ≤
        if v = 4 ∨ v = 5 then 1 else 0 := by
      rw [sub_eq_add_neg]
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · rw [degreeOf_X]; split_ifs <;> simp_all
      · rw [degreeOf_neg, degreeOf_X]; split_ifs <;> simp_all
    refine (add_le_add hX le_rfl).trans ?_
    by_cases hv : v = 4 ∨ v = 5
    · rcases hv with rfl | rfl
      · simp [degreeOf_eq_zero_of_notMem h4]
      · simp [degreeOf_eq_zero_of_notMem h5]
    · simp only [hv, ↓reduceIte, zero_add]; exact hP v
  · have hX : (X 5 - X 6 : MvPolynomial (Fin 8) K).degreeOf v ≤
        if v = 5 ∨ v = 6 then 1 else 0 := by
      rw [sub_eq_add_neg]
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · rw [degreeOf_X]; split_ifs <;> simp_all
      · rw [degreeOf_neg, degreeOf_X]; split_ifs <;> simp_all
    refine (add_le_add hX le_rfl).trans ?_
    by_cases hv : v = 5 ∨ v = 6
    · rcases hv with rfl | rfl
      · simp [degreeOf_eq_zero_of_notMem h5']
      · simp [degreeOf_eq_zero_of_notMem h6']
    · simp only [hv, ↓reduceIte, zero_add]; exact hP' v

private theorem eval_t0Form_update_seven (P P' : MvPolynomial (Fin 8) K) (f : Fin 8 → K)
    (y : K) : evalP (t0Form P P') (update f 7 y) =
      (f 4 - f 5) * evalP P (update f 7 y) + (f 5 - f 6) * evalP P' (update f 7 y) := by
  rw [eval_t0Form, update_of_ne (by decide : (4 : Fin 8) ≠ 7),
    update_of_ne (by decide : (5 : Fin 8) ≠ 7), update_of_ne (by decide : (6 : Fin 8) ≠ 7)]

/-- On a face with `f₅ = f₆` the slope of the T0 form is `(f₄ - f₅)` times the slope of `P`.
Project-local. -/
theorem slope_t0Form_ef (P P' : MvPolynomial (Fin 8) K) {f : Fin 8 → K} (h : f 5 = f 6) :
    slope (evalP (t0Form P P')) f = (f 4 - f 5) * slope (evalP P) f := by
  rw [slope, slope, eval_t0Form_update_seven, eval_t0Form_update_seven, h]
  ring

/-- On a face with `f₅ = f₆`, `f₄ ≠ f₅`, the solve of the T0 form is the solve of `P` (no slope
hypothesis: `x / 0 = 0`). Project-local. -/
theorem solve_t0Form_ef (P P' : MvPolynomial (Fin 8) K) {f : Fin 8 → K} (h : f 5 = f 6)
    (h' : f 4 ≠ f 5) : solve (evalP (t0Form P P')) f = solve (evalP P) f := by
  rw [solve, solve, slope_t0Form_ef P P' h, eval_t0Form_update_seven, h, sub_self, zero_mul,
    add_zero, ← h, ← mul_neg, mul_div_mul_left _ _ (sub_ne_zero.mpr h')]

/-- On a face with `f₄ = f₅` the slope of the T0 form is `(f₅ - f₆)` times the slope of `P'`.
Project-local. -/
theorem slope_t0Form_de (P P' : MvPolynomial (Fin 8) K) {f : Fin 8 → K} (h : f 4 = f 5) :
    slope (evalP (t0Form P P')) f = (f 5 - f 6) * slope (evalP P') f := by
  rw [slope, slope, eval_t0Form_update_seven, eval_t0Form_update_seven, h]
  ring

/-- On a face with `f₄ = f₅`, `f₅ ≠ f₆`, the solve of the T0 form is the solve of `P'`.
Project-local. -/
theorem solve_t0Form_de (P P' : MvPolynomial (Fin 8) K) {f : Fin 8 → K} (h : f 4 = f 5)
    (h' : f 5 ≠ f 6) : solve (evalP (t0Form P P')) f = solve (evalP P') f := by
  rw [solve, solve, slope_t0Form_de P P' h, eval_t0Form_update_seven, h, sub_self, zero_mul,
    zero_add, ← mul_neg, mul_div_mul_left _ _ (sub_ne_zero.mpr h')]

end T0Form

/-! ## Project-local Mathlib supplement — rank one and the slot solve -/

noncomputable section SlotSolve

variable {R : MvPolynomial (Fin 8) K} {u : Fin 8}

/-- **Rank one in one slot**: if `D_u(F) = A₀ B₁ - A₁ B₀ = 0`, the solve of `F` does not
depend on slot `u` where the slopes are nonzero. Project-local. -/
theorem solve_update_eq_of_splitDet_eq_zero (hR : PolyMA R) (hu : u ≠ 7)
    (hD : splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u = 0) (f : Fin 8 → K)
    {s s' : K} (h : slope (evalP R) (update f u s) ≠ 0)
    (h' : slope (evalP R) (update f u s') ≠ 0) :
    solve (evalP R) (update f u s) = solve (evalP R) (update f u s') := by
  have := solve_sub_solve_split hR hu f h h'
  rw [hD, map_zero, mul_zero, zero_div] at this
  exact sub_eq_zero.mp this

variable (R u) in
/-- The **slot root** `-(a₀ w + b₀) / (a₁ w + b₁)`: the value of slot `u` at which the solve of
`R` on `f` is `w`. Project-local. -/
def slotRoot (f : Fin 8 → K) (w : K) : K :=
  -(eval f (splitA₀ R u) * w + eval f (splitB₀ R u)) /
    (eval f (splitA₁ R u) * w + eval f (splitB₁ R u))

/-- The slope at the slot root is `D_u(R)(f) / (a₁ w + b₁)`. Project-local. -/
theorem slope_update_slotRoot (hR : PolyMA R) (hu : u ≠ 7) (f : Fin 8 → K) {w : K}
    (hh : eval f (splitA₁ R u) * w + eval f (splitB₁ R u) ≠ 0) :
    slope (evalP R) (update f u (slotRoot R u f w)) =
      eval f (splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u) /
        (eval f (splitA₁ R u) * w + eval f (splitB₁ R u)) := by
  rw [slope_update_split hR hu, slotRoot, eq_div_iff hh, map_sub, map_mul, map_mul, add_mul,
    mul_assoc, div_mul_cancel₀ _ hh]
  ring

/-- **Slot solve**: where `a₁ w + b₁ ≠ 0` and `D_u(R)(f) ≠ 0`, the solve of `R` at the slot
root is `w`. Project-local. -/
theorem solve_update_slotRoot (hR : PolyMA R) (hu : u ≠ 7) (f : Fin 8 → K) {w : K}
    (hh : eval f (splitA₁ R u) * w + eval f (splitB₁ R u) ≠ 0)
    (hD : eval f (splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u) ≠ 0) :
    solve (evalP R) (update f u (slotRoot R u f w)) = w := by
  have hs := slope_update_slotRoot hR hu f hh
  have hs0 : slope (evalP R) (update f u (slotRoot R u f w)) ≠ 0 := by
    rw [hs]; exact div_ne_zero hD hh
  have hs' : slotRoot R u f w * (eval f (splitA₁ R u) * w + eval f (splitB₁ R u)) =
      -(eval f (splitA₀ R u) * w + eval f (splitB₀ R u)) := div_mul_cancel₀ _ hh
  rw [solve_update_split hR hu, div_eq_iff (by rwa [← slope_update_split hR hu])]
  linear_combination (-1 : K) * hs'

end SlotSolve

/-! ## Project-local Mathlib supplement — pointwise PL34 and PL12 -/

section Pointwise

variable {P P' : MvPolynomial (Fin 8) K}

/-- **PL34 at a datum**: for `R = t0Form P P'` (standing T0 hypotheses) with generic
agreement, at a datum with four nonzero lower slopes, `x₁₃₄ = x₂₃₄ = w`, `x₁₂₃ ≠ w`,
`x₁₂₄ ≠ w` and nonzero `P`-slopes on `U₃, U₄`, the `P`-solves on `U₃` and `U₄` agree.
Pointwise only; the global PL34 stays open. Project-local. -/
theorem ef_solve_eq_of_genericAgree [Infinite K] (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars)
    (h : GenericAgree (evalP (t0Form P P'))) (v : Initial K)
    (hl : ∀ ℓ, slope (evalP (t0Form P P')) (v.lowerFace ℓ) ≠ 0)
    (hw : v.x₁₃₄ (evalP (t0Form P P')) = v.x₂₃₄ (evalP (t0Form P P')))
    (h123 : v.x₁₂₃ (evalP (t0Form P P')) ≠ v.x₁₃₄ (evalP (t0Form P P')))
    (h124 : v.x₁₂₄ (evalP (t0Form P P')) ≠ v.x₁₃₄ (evalP (t0Form P P')))
    (hs3 : slope (evalP P) (v.faceUpper₃ (evalP (t0Form P P'))) ≠ 0)
    (hs4 : slope (evalP P) (v.faceUpper₄ (evalP (t0Form P P'))) ≠ 0) :
    solve (evalP P) (v.faceUpper₃ (evalP (t0Form P P'))) =
      solve (evalP P) (v.faceUpper₄ (evalP (t0Form P P'))) := by
  have hQ := multiAffine_evalP (polyMA_t0Form hP hP' h4 h5 h5' h6')
  set Q := evalP (t0Form P P') with hQdef
  have e3 : (v.faceUpper₃ Q) 5 = (v.faceUpper₃ Q) 6 := by
    simp [Initial.faceUpper₃, face, hw]
  have e4 : (v.faceUpper₄ Q) 5 = (v.faceUpper₄ Q) 6 := by
    simp [Initial.faceUpper₄, face, hw]
  have d3 : (v.faceUpper₃ Q) 4 ≠ (v.faceUpper₃ Q) 5 := by
    simpa [Initial.faceUpper₃, face] using h123
  have d4 : (v.faceUpper₄ Q) 4 ≠ (v.faceUpper₄ Q) 5 := by
    simpa [Initial.faceUpper₄, face] using h124
  have hi : slope Q (v.upperFace Q 2) ≠ 0 := by
    change slope Q (v.faceUpper₃ Q) ≠ 0
    rw [hQdef, slope_t0Form_ef P P' e3]
    exact mul_ne_zero (sub_ne_zero.mpr d3) hs3
  have hj : slope Q (v.upperFace Q 3) ≠ 0 := by
    change slope Q (v.faceUpper₄ Q) ≠ 0
    rw [hQdef, slope_t0Form_ef P P' e4]
    exact mul_ne_zero (sub_ne_zero.mpr d4) hs4
  have key := solve_upperFace_eq_of_genericAgree hQ h v hl hi hj
  change solve Q (v.faceUpper₃ Q) = solve Q (v.faceUpper₄ Q) at key
  rwa [hQdef, solve_t0Form_ef P P' e3 d3, solve_t0Form_ef P P' e4 d4] at key

/-- **PL12 at a datum**: for `R = t0Form P P'` (standing T0 hypotheses) with generic
agreement, at a datum with four nonzero lower slopes, `x₁₂₃ = x₁₂₄ = u`, `x₁₃₄ ≠ u`,
`x₂₃₄ ≠ u` and nonzero `P'`-slopes on `U₁, U₂`, the `P'`-solves on `U₁` and `U₂` agree.
Pointwise only; the global PL12 stays open. Project-local. -/
theorem de_solve_eq_of_genericAgree [Infinite K] (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars)
    (h : GenericAgree (evalP (t0Form P P'))) (v : Initial K)
    (hl : ∀ ℓ, slope (evalP (t0Form P P')) (v.lowerFace ℓ) ≠ 0)
    (hu : v.x₁₂₃ (evalP (t0Form P P')) = v.x₁₂₄ (evalP (t0Form P P')))
    (h134 : v.x₁₃₄ (evalP (t0Form P P')) ≠ v.x₁₂₃ (evalP (t0Form P P')))
    (h234 : v.x₂₃₄ (evalP (t0Form P P')) ≠ v.x₁₂₃ (evalP (t0Form P P')))
    (hs1 : slope (evalP P') (v.faceUpper₁ (evalP (t0Form P P'))) ≠ 0)
    (hs2 : slope (evalP P') (v.faceUpper₂ (evalP (t0Form P P'))) ≠ 0) :
    solve (evalP P') (v.faceUpper₁ (evalP (t0Form P P'))) =
      solve (evalP P') (v.faceUpper₂ (evalP (t0Form P P'))) := by
  have hQ := multiAffine_evalP (polyMA_t0Form hP hP' h4 h5 h5' h6')
  set Q := evalP (t0Form P P') with hQdef
  have e1 : (v.faceUpper₁ Q) 4 = (v.faceUpper₁ Q) 5 := by
    simp [Initial.faceUpper₁, face, hu]
  have e2 : (v.faceUpper₂ Q) 4 = (v.faceUpper₂ Q) 5 := by
    simp [Initial.faceUpper₂, face, hu]
  have d1 : (v.faceUpper₁ Q) 5 ≠ (v.faceUpper₁ Q) 6 := by
    simpa [Initial.faceUpper₁, face, ← hu] using h134.symm
  have d2 : (v.faceUpper₂ Q) 5 ≠ (v.faceUpper₂ Q) 6 := by
    simpa [Initial.faceUpper₂, face, ← hu] using h234.symm
  have hi : slope Q (v.upperFace Q 0) ≠ 0 := by
    change slope Q (v.faceUpper₁ Q) ≠ 0
    rw [hQdef, slope_t0Form_de P P' e1]
    exact mul_ne_zero (sub_ne_zero.mpr d1) hs1
  have hj : slope Q (v.upperFace Q 1) ≠ 0 := by
    change slope Q (v.faceUpper₂ Q) ≠ 0
    rw [hQdef, slope_t0Form_de P P' e2]
    exact mul_ne_zero (sub_ne_zero.mpr d2) hs2
  have key := solve_upperFace_eq_of_genericAgree hQ h v hl hi hj
  change solve Q (v.faceUpper₁ Q) = solve Q (v.faceUpper₂ Q) at key
  rwa [hQdef, solve_t0Form_de P P' e1 d1, solve_t0Form_de P P' e2 d2] at key

end Pointwise

/-! ## Project-local Mathlib supplement — the shift-difference family -/

noncomputable section ShiftDifference

/-- The **shift-difference family**
`(X₄ - X₅)(X₇ - κ X₆ - H) - κ² (X₅ - X₆)(X₂ - X₃)`, `H = α X₁ X₂ + β X₁ + γ X₂ + δ`: a
non-dominant T0-b member. Project-local. -/
def n2ShiftDifference (κ α β γ δ : K) : MvPolynomial (Fin 8) K :=
  (X 4 - X 5) * (X 7 - C κ * X 6 - (C α * X 1 * X 2 + C β * X 1 + C γ * X 2 + C δ)) -
    C (κ ^ 2) * (X 5 - X 6) * (X 2 - X 3)

/-- The **packet** `(0, 0, 0, 0, 0, 0, 1, q, 0, 1, z)` for the shift-difference family.
Project-local. -/
def n2ShiftDifferencePacket (q z : K) : Initial K :=
  ⟨0, 0, 0, 0, 0, 0, 1, q, 0, 1, z⟩

private theorem n2S_eval (κ α β γ δ a b c d e f g y : K) :
    evalP (n2ShiftDifference κ α β γ δ) (update (face a b c d e f g) 7 y) =
      (e - f) * (y - κ * g - (α * b * c + β * b + γ * c + δ)) - κ ^ 2 * (f - g) * (c - d) := by
  simp [evalP, n2ShiftDifference, face]

private theorem n2S_slope (κ α β γ δ a b c d e f g : K) :
    slope (evalP (n2ShiftDifference κ α β γ δ)) (face a b c d e f g) = e - f := by
  rw [slope, n2S_eval, n2S_eval]
  ring

private theorem n2S_solve (κ α β γ δ a b c d e f g : K) :
    solve (evalP (n2ShiftDifference κ α β γ δ)) (face a b c d e f g) =
      ((e - f) * (κ * g + (α * b * c + β * b + γ * c + δ)) + κ ^ 2 * (f - g) * (c - d)) /
        (e - f) := by
  rw [solve, n2S_slope, n2S_eval]
  congr 1
  ring

private theorem sdX (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem sdC (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem sdMul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  by_cases hv : v ∈ S
  · rw [degreeOf_eq_zero_of_notMem fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [degreeOf_eq_zero_of_notMem fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem sdAdd {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

private theorem sdSub {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P - Q) ∧ (P - Q).vars ⊆ S ∪ T := by
  rw [sub_eq_add_neg]
  exact sdAdd hP ⟨fun v ↦ by rw [degreeOf_neg]; exact hQ.1 v, by rw [vars_neg]; exact hQ.2⟩

private theorem ma_n2S (κ α β γ δ : K) :
    PolyMA (n2ShiftDifference κ α β γ δ) ∧
      (n2ShiftDifference κ α β γ δ).vars ⊆ {1, 2, 3, 4, 5, 6, 7} := by
  have hH := sdAdd (sdAdd (sdAdd (sdMul (sdMul (sdC α) (sdX 1) (by decide)) (sdX 2) (by decide))
    (sdMul (sdC β) (sdX 1) (by decide))) (sdMul (sdC γ) (sdX 2) (by decide))) (sdC δ)
  have h1 := sdMul (sdSub (sdX 4) (sdX 5))
    (sdSub (sdSub (sdX 7) (sdMul (sdC κ) (sdX 6) (by decide))) hH) (by decide)
  have h2 := sdMul (sdMul (sdC (κ ^ 2)) (sdSub (sdX 5) (sdX 6)) (by decide))
    (sdSub (sdX 2) (sdX 3)) (by decide)
  obtain ⟨m, hv⟩ := sdSub h1 h2
  exact ⟨m, hv.trans (by decide)⟩

/-- The shift-difference family is multi-affine as a polynomial. Project-local. -/
theorem polyMA_n2ShiftDifference (κ α β γ δ : K) : PolyMA (n2ShiftDifference κ α β γ δ) :=
  (ma_n2S κ α β γ δ).1

/-- The shift-difference family is multi-affine (any field). Project-local. -/
theorem multiAffine_n2ShiftDifference (κ α β γ δ : K) :
    MultiAffine (evalP (n2ShiftDifference κ α β γ δ)) :=
  multiAffine_evalP (polyMA_n2ShiftDifference κ α β γ δ)

/-- **The packet is regular**: for `κ ≠ 0`, `q ≠ 0, 1`, `z ≠ 0, 1`, the packet is eight-slope
regular for the shift-difference family, with `top₂ = κ² + κ δ + δ` and
`top₃ = κ² z + κ δ + β + δ`. Project-local. -/
theorem n2ShiftDifference_packet {κ α β γ δ q z : K} (hκ : κ ≠ 0) (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hz : z ≠ 0) (hz1 : z ≠ 1) :
    (n2ShiftDifferencePacket q z).EightSlopeRegular (evalP (n2ShiftDifference κ α β γ δ)) ∧
      (n2ShiftDifferencePacket q z).top₂ (evalP (n2ShiftDifference κ α β γ δ)) =
        κ ^ 2 + κ * δ + δ ∧
      (n2ShiftDifferencePacket q z).top₃ (evalP (n2ShiftDifference κ α β γ δ)) =
        κ ^ 2 * z + κ * δ + β + δ := by
  set Q := evalP (n2ShiftDifference κ α β γ δ) with hQ
  set v := n2ShiftDifferencePacket q z with hv
  have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have x123 : v.x₁₂₃ Q = δ := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hv, n2ShiftDifferencePacket, hQ, n2S_solve]
    field_simp
    ring
  have x124 : v.x₁₂₄ Q = κ + δ := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hv, n2ShiftDifferencePacket, hQ, n2S_solve]
    field_simp
    ring
  have x134 : v.x₁₃₄ Q = κ * z + δ := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hv, n2ShiftDifferencePacket, hQ, n2S_solve]
    field_simp
    ring
  have x234 : v.x₂₃₄ Q = κ * z + δ := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hv, n2ShiftDifferencePacket, hQ, n2S_solve]
    field_simp
    ring
  have t2 : v.top₂ Q = κ ^ 2 + κ * δ + δ := by
    simp only [Initial.top₂, Initial.faceUpper₂, x123, x124, x234]
    simp only [hv, n2ShiftDifferencePacket, hQ, n2S_solve]
    have : δ - (κ + δ) = -κ := by ring
    rw [this]
    field_simp
    ring
  have t3 : v.top₃ Q = κ ^ 2 * z + κ * δ + β + δ := by
    simp only [Initial.top₃, Initial.faceUpper₃, x123, x134, x234]
    simp only [hv, n2ShiftDifferencePacket, hQ, n2S_solve]
    have : δ - (κ * z + δ) = -(κ * z) := by ring
    rw [this]
    field_simp
    ring
  refine ⟨?_, t2, t3⟩
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, x123, x124, x134, x234]
  simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, hv, n2ShiftDifferencePacket, hQ, n2S_slope]
  have e1 : δ - (κ + δ) = -κ := by ring
  have e2 : δ - (κ * z + δ) = -(κ * z) := by ring
  have e3 : κ + δ - (κ * z + δ) = κ * (1 - z) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hκ, hq, hz, hq', hz', e1, e2, e3]

/-- **The shift-difference family fails generic agreement**: over an infinite field, for
`κ ≠ 0` and all `α, β, γ, δ`. Project-local. -/
theorem not_genericAgree_n2ShiftDifference [Infinite K] {κ : K} (α β γ δ : K) (hκ : κ ≠ 0) :
    ¬ GenericAgree (evalP (n2ShiftDifference κ α β γ δ)) := by
  classical
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({0, 1, 1 - β / κ ^ 2} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq hz
  obtain ⟨hreg, t2, t3⟩ := n2ShiftDifference_packet (α := α) (β := β) (γ := γ) (δ := δ)
    hκ hq.1 hq.2 hz.1 hz.2.1
  refine not_genericAgree_of_regular_disagree (multiAffine_n2ShiftDifference κ α β γ δ) _
    hreg ?_
  rintro ⟨e1, e2, -⟩
  have e := e1.symm.trans e2
  rw [t2, t3] at e
  apply hz.2.2
  field_simp
  linear_combination -e

/-- **T0**: `tdiag (n2ShiftDifference κ α β γ δ) = 0`. Project-local. -/
theorem tdiag_n2ShiftDifference (κ α β γ δ : K) : tdiag (n2ShiftDifference κ α β γ δ) = 0 := by
  have x4 : tdiag (X 4 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_of_ne (by decide), update_of_ne (by decide)]
  have x5 : tdiag (X 5 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_of_ne (by decide), update_self]
  have x6 : tdiag (X 6 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_self]
  simp only [n2ShiftDifference, map_sub, map_mul, x4, x5, x6, sub_self, zero_mul, mul_zero]

/-- **Full support**: for `κ ≠ 0` and `α ≠ 0 ∨ β ≠ 0`,
`vars (n2ShiftDifference κ α β γ δ) = {1, …, 7}`. Project-local. -/
theorem vars_n2ShiftDifference {κ α β : K} (γ δ : K) (hκ : κ ≠ 0) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    (n2ShiftDifference κ α β γ δ).vars = {1, 2, 3, 4, 5, 6, 7} := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : K, α * b + β ≠ 0 := by
    by_cases hβ : β = 0
    · exact ⟨1, by rw [hβ, add_zero, mul_one]; exact hαβ.resolve_right (not_not.mpr hβ)⟩
    · exact ⟨0, by rw [mul_zero, zero_add]; exact hβ⟩
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  refine Finset.Subset.antisymm (ma_n2S κ α β γ δ).2 fun i hi ↦ ?_
  by_contra h
  have key := fun (y : Fin 8 → K) (t : K) ↦ eval_update_of_notMem_vars h y t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := key ![0, 0, b, 0, 1, 0, 0, 0] 1
    simp [n2ShiftDifference, update] at this
    exact hb (by linear_combination -this)
  · have := key ![0, 0, 0, 0, 0, 0, 1, 0] 1
    simp [n2ShiftDifference, update] at this
    exact hκ this
  · have := key ![0, 0, 0, 0, 0, 1, 0, 0] 1
    simp [n2ShiftDifference, update] at this
    exact hκ this
  · have := key ![0, 0, 0, 0, 0, 0, 0, δ + 1] 1
    simp [n2ShiftDifference, update] at this
  · have := key ![0, 0, 1, 0, 0, 0, 0, γ + δ] 1
    simp [n2ShiftDifference, update] at this
    exact hκ this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2ShiftDifference, update] at this
    exact hκ (by linear_combination this)
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2ShiftDifference, update] at this

private theorem aeval_update_seven_eq' {P : MvPolynomial (Fin 8) K}
    (hP : (7 : Fin 8) ∉ P.vars) (c : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c) P = P := by
  conv_rhs => rw [← aeval_X_left_apply P]
  rw [aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ 7 := by
    rintro rfl
    exact hP ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

/-- A factor of the shift-difference family free of `X₇` is a unit (`κ ≠ 0`). -/
private theorem isUnit_of_n2S_eq_mul {κ : K} (α β γ δ : K) (hκ : κ ≠ 0)
    {P Q : MvPolynomial (Fin 8) K} (hPQ : n2ShiftDifference κ α β γ δ = P * Q)
    (hP7 : P.degreeOf 7 = 0) : IsUnit P := by
  have hP7' : (7 : Fin 8) ∉ P.vars := fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) hP7
  set S := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) Q -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q with hS
  have hsl : slopePoly (n2ShiftDifference κ α β γ δ) = X 4 - X 5 := by
    simp [slopePoly, n2ShiftDifference, update_of_ne]
    ring
  have hA : (X 4 - X 5 : MvPolynomial (Fin 8) K) = P * S := by
    rw [← hsl, slopePoly, hPQ, map_mul, map_mul,
      aeval_update_seven_eq' hP7', aeval_update_seven_eq' hP7', hS]
    ring
  have hB : constPoly (n2ShiftDifference κ α β γ δ) =
      P * aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q := by
    rw [constPoly, hPQ, map_mul, aeval_update_seven_eq' hP7']
  have hBf : constPoly (n2ShiftDifference κ α β γ δ) =
      -((X 4 - X 5) * (C κ * X 6 + (C α * X 1 * X 2 + C β * X 1 + C γ * X 2 + C δ))) -
        C (κ ^ 2) * (X 5 - X 6) * (X 2 - X 3) := by
    simp [constPoly, n2ShiftDifference, update_of_ne]
    ring
  have h45 : (X 4 - X 5 : MvPolynomial (Fin 8) K) ≠ 0 :=
    sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne (by decide))
  have hP0 : P ≠ 0 := left_ne_zero_of_mul (hA ▸ h45)
  have hS0 : S ≠ 0 := right_ne_zero_of_mul (hA ▸ h45)
  have htd := totalDegree_mul_of_isDomain hP0 hS0
  rw [← hA] at htd
  have hle : (X 4 - X 5 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_neg, totalDegree_X]
  rcases (by omega : P.totalDegree = 0 ∨ S.totalDegree = 0) with h | h
  · rw [totalDegree_eq_zero_iff_eq_C] at h
    have hc : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [h, hc, C_0])
    rw [h]
    exact (Ne.isUnit hc).map C
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have hs : S.coeff 0 ≠ 0 := fun hc ↦ hS0 (by rw [h, hc, C_0])
    set x : Fin 8 → K := ![0, 0, 1, 0, 0, 0, 1, 0] with hx
    have e1 := congrArg (MvPolynomial.eval x) hA
    rw [h] at e1
    simp only [map_sub, map_mul, eval_X, eval_C, hx] at e1
    have hPx : eval x P = 0 := by
      have : eval x P * S.coeff 0 = 0 := by
        rw [← e1]; simp
      exact (mul_eq_zero.mp this).resolve_right hs
    have e2 := congrArg (MvPolynomial.eval x) (hB.symm.trans hBf)
    rw [map_mul, hPx, zero_mul] at e2
    simp [hx] at e2
    exact pow_ne_zero 2 hκ e2.symm

/-- **Irreducibility**: for `κ ≠ 0`, `n2ShiftDifference κ α β γ δ` is irreducible (any
field). Project-local. -/
theorem irreducible_n2ShiftDifference {κ : K} (α β γ δ : K) (hκ : κ ≠ 0) :
    Irreducible (n2ShiftDifference κ α β γ δ) := by
  classical
  have h7 : (7 : Fin 8) ∈ (n2ShiftDifference κ α β γ δ).vars := by
    by_contra h
    have := eval_update_of_notMem_vars h ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2ShiftDifference, update] at this
  have hR0 : n2ShiftDifference κ α β γ δ ≠ 0 := fun h ↦ by simp [h] at h7
  have hdeg : (n2ShiftDifference κ α β γ δ).degreeOf 7 ≤ 1 :=
    polyMA_n2ShiftDifference κ α β γ δ 7
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a c hac ↦ ?_⟩
  · exact (mem_vars_iff_degreeOf_ne_zero.mp h7) (degreeOf_eq_zero_of_isUnit hu 7)
  · have ha : a ≠ 0 := left_ne_zero_of_mul (hac ▸ hR0)
    have hc : c ≠ 0 := right_ne_zero_of_mul (hac ▸ hR0)
    have hd := degreeOf_mul_eq (n := 7) ha hc
    rw [← hac] at hd
    rcases (by omega : a.degreeOf 7 = 0 ∨ c.degreeOf 7 = 0) with h | h
    · exact Or.inl (isUnit_of_n2S_eq_mul α β γ δ hκ hac h)
    · exact Or.inr (isUnit_of_n2S_eq_mul α β γ δ hκ (hac.trans (mul_comm a c)) h)

end ShiftDifference

end IntegrableSystems.CubeType
