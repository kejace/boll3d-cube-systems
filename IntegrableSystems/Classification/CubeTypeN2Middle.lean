module

public import IntegrableSystems.Classification.CubeTypeN2SupportRules

/-!
# N2 middle square: the stratum `{2, 4, 6, 7}`

Blueprint chapter `Classification_CubeTypeN2Middle`.

* `midRule`, `midSlope`: the solve and the last slope of `evalP R` at the face with `a, b, c`
  at positions `2, 4, 6`.
* `solve_eq_midRule`, `slope_eq_midSlope`, `mid_lower`, `mid_tops`, `mid_top₂_eq_top₃`,
  `agree_iff_mid`: the staircase reduction for `R.vars ⊆ principalSupport 2`.
* `midF1`, …, `midF5`: five seed families; `genericAgree_midF1`, …, `genericAgree_midF5`:
  their generic agreement over any field (sufficiency).
* `bilin_proportional`: a bilinear form vanishing on the graph of a nondegenerate bilinear
  relation is proportional to it (infinite field).

Scope: the staircase reduction, sufficiency of five families and one algebra lemma. The middle
stratum is not classified (necessity is open); N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the staircase reduction -/

noncomputable section Staircase

/-- **The middle rule**: the solved last value of `evalP R` at the face with `a, b, c` at
positions `2, 4, 6` (all other entries zero). -/
def midRule (R : MvPolynomial (Fin 8) K) (a b c : K) : K :=
  solve (evalP R) (face 0 0 a 0 b 0 c)

/-- **The middle slope**: the last slope of `evalP R` at the face with `a, b, c` at positions
`2, 4, 6`. -/
def midSlope (R : MvPolynomial (Fin 8) K) (a b c : K) : K :=
  slope (evalP R) (face 0 0 a 0 b 0 c)

variable {R : MvPolynomial (Fin 8) K}

private theorem evalP_update_mid (hR : R.vars ⊆ principalSupport 2) (f : Fin 8 → K) (y : K) :
    evalP R (update f 7 y) = evalP R (update (face 0 0 (f 2) 0 (f 4) 0 (f 6)) 7 y) := by
  refine evalP_congr_vars fun v hv ↦ ?_
  have hv' := hR hv
  simp only [principalSupport, Matrix.cons_val, Finset.mem_insert,
    Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl | rfl | rfl <;> simp [face, update]

/-- On the middle stratum the solved last value reads only positions `2, 4, 6`. -/
theorem solve_eq_midRule (hR : R.vars ⊆ principalSupport 2) (f : Fin 8 → K) :
    solve (evalP R) f = midRule R (f 2) (f 4) (f 6) := by
  simp only [midRule, solve, slope, evalP_update_mid hR f]

/-- On the middle stratum the last slope reads only positions `2, 4, 6`. -/
theorem slope_eq_midSlope (hR : R.vars ⊆ principalSupport 2) (f : Fin 8 → K) :
    slope (evalP R) f = midSlope R (f 2) (f 4) (f 6) := by
  simp only [midSlope, slope, evalP_update_mid hR f]

/-- **Staircase, lower faces**: the four weight-three values. -/
theorem mid_lower (hR : R.vars ⊆ principalSupport 2) (v : Initial K) :
    v.x₁₂₃ (evalP R) = midRule R v.x₂ v.x₁₂ v.x₂₃ ∧
      v.x₁₂₄ (evalP R) = midRule R v.x₂ v.x₁₂ v.x₂₄ ∧
      v.x₁₃₄ (evalP R) = midRule R v.x₃ v.x₁₃ v.x₃₄ ∧
      v.x₂₃₄ (evalP R) = midRule R v.x₃ v.x₂₃ v.x₃₄ := by
  simp only [Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, solve_eq_midRule hR,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄]
  simp [face]

/-- **Staircase, tops**: the four tops in terms of the weight-three values. -/
theorem mid_tops (hR : R.vars ⊆ principalSupport 2) (v : Initial K) :
    v.top₁ (evalP R) = midRule R v.x₁₃ (v.x₁₂₃ (evalP R)) (v.x₁₃₄ (evalP R)) ∧
      v.top₂ (evalP R) = midRule R v.x₂₃ (v.x₁₂₃ (evalP R)) (v.x₂₃₄ (evalP R)) ∧
      v.top₃ (evalP R) = midRule R v.x₂₃ (v.x₁₂₃ (evalP R)) (v.x₂₃₄ (evalP R)) ∧
      v.top₄ (evalP R) = midRule R v.x₂₄ (v.x₁₂₄ (evalP R)) (v.x₂₃₄ (evalP R)) := by
  simp only [Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, solve_eq_midRule hR,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄]
  simp [face]

/-- **Staircase, slopes**: the eight face slopes are middle slopes at the same triples. -/
theorem mid_slopes (hR : R.vars ⊆ principalSupport 2) (v : Initial K) :
    slope (evalP R) v.faceLower₁₂₃ = midSlope R v.x₂ v.x₁₂ v.x₂₃ ∧
      slope (evalP R) v.faceLower₁₂₄ = midSlope R v.x₂ v.x₁₂ v.x₂₄ ∧
      slope (evalP R) v.faceLower₁₃₄ = midSlope R v.x₃ v.x₁₃ v.x₃₄ ∧
      slope (evalP R) v.faceLower₂₃₄ = midSlope R v.x₃ v.x₂₃ v.x₃₄ ∧
      slope (evalP R) (v.faceUpper₁ (evalP R)) =
        midSlope R v.x₁₃ (v.x₁₂₃ (evalP R)) (v.x₁₃₄ (evalP R)) ∧
      slope (evalP R) (v.faceUpper₂ (evalP R)) =
        midSlope R v.x₂₃ (v.x₁₂₃ (evalP R)) (v.x₂₃₄ (evalP R)) ∧
      slope (evalP R) (v.faceUpper₃ (evalP R)) =
        midSlope R v.x₂₃ (v.x₁₂₃ (evalP R)) (v.x₂₃₄ (evalP R)) ∧
      slope (evalP R) (v.faceUpper₄ (evalP R)) =
        midSlope R v.x₂₄ (v.x₁₂₄ (evalP R)) (v.x₂₃₄ (evalP R)) := by
  simp only [slope_eq_midSlope hR, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
    Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.faceUpper₃, Initial.faceUpper₄]
  simp [face]

/-- **Two tops coincide syntactically** on the middle stratum: `top₂ = top₃`. -/
theorem mid_top₂_eq_top₃ (hR : R.vars ⊆ principalSupport 2) (v : Initial K) :
    v.top₂ (evalP R) = v.top₃ (evalP R) := by
  rw [(mid_tops hR v).2.1, (mid_tops hR v).2.2.1]

/-- **Agreement on the middle stratum** reduces to the two staircase identities
`top₁ = top₂` and `top₂ = top₄`. -/
theorem agree_iff_mid (hR : R.vars ⊆ principalSupport 2) (v : Initial K) :
    v.Agree (evalP R) ↔
      v.top₁ (evalP R) = v.top₂ (evalP R) ∧ v.top₂ (evalP R) = v.top₄ (evalP R) := by
  rw [Initial.Agree, ← mid_top₂_eq_top₃ hR v]
  constructor
  · rintro ⟨h12, -, h14⟩
    exact ⟨h12, h12 ▸ h14⟩
  · rintro ⟨h12, h24⟩
    exact ⟨h12, h12, h12.trans h24⟩

end Staircase

/-! ## Five generically agreeing families -/

noncomputable section Seeds

/-- Seed `F₁ = a d + κ b c` in `(a, b, c, d) = (X₂, X₄, X₆, X₇)`. -/
def midF1 (κ : K) : MvPolynomial (Fin 8) K := X 2 * X 7 + C κ * X 4 * X 6

/-- Seed `F₂ = a b + κ c d`. -/
def midF2 (κ : K) : MvPolynomial (Fin 8) K := X 2 * X 4 + C κ * X 6 * X 7

/-- Seed `F₃ = a c + κ b d`. -/
def midF3 (κ : K) : MvPolynomial (Fin 8) K := X 2 * X 6 + C κ * X 4 * X 7

/-- Seed `F₄ = 1 + κ a b c d`. -/
def midF4 (κ : K) : MvPolynomial (Fin 8) K := 1 + C κ * X 2 * X 4 * X 6 * X 7

/-- Seed `F₅ = d - α b - β c + α β a - γ`. -/
def midF5 (α β γ : K) : MvPolynomial (Fin 8) K :=
  X 7 - C α * X 4 - C β * X 6 + C (α * β) * X 2 - C γ

/-- Nonvanishing of every coordinate where `∏ₖ Xₖ` does not vanish. -/
private theorem coord_ne_zero_of_prod' {z : Fin 11 → K} (hz : eval z (∏ k, X k) ≠ 0)
    (k : Fin 11) : z k ≠ 0 := by
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  simpa using hz k (Finset.mem_univ _)

private theorem prod_X_ne_zero' : (∏ k, X k : MvPolynomial (Fin 11) K) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k

/-- **Sufficiency, `F₁`**: `a d + κ b c` (`κ ≠ 0`) has generic agreement over any field. -/
theorem genericAgree_midF1 {κ : K} (hκ : κ ≠ 0) : GenericAgree (evalP (midF1 κ)) := by
  refine ⟨∏ k, X k, prod_X_ne_zero', fun z hz ↦ ?_⟩
  have h := coord_ne_zero_of_prod' hz
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF1 κ)) F = F 2 := fun F ↦ by
    simp [slope, evalP, midF1, update]
  have hsol : ∀ F : Fin 8 → K, solve (evalP (midF1 κ)) F = -(κ * F 4 * F 6) / F 2 :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF1, update]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, initialOfCoords]
    simp [*]
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
    simp only [Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Sufficiency, `F₂`**: `a b + κ c d` (`κ ≠ 0`) has generic agreement over any field. -/
theorem genericAgree_midF2 {κ : K} (hκ : κ ≠ 0) : GenericAgree (evalP (midF2 κ)) := by
  refine ⟨∏ k, X k, prod_X_ne_zero', fun z hz ↦ ?_⟩
  have h := coord_ne_zero_of_prod' hz
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF2 κ)) F = κ * F 6 := fun F ↦ by
    simp [slope, evalP, midF2, update]
  have hsol : ∀ F : Fin 8 → K, solve (evalP (midF2 κ)) F = -(F 2 * F 4) / (κ * F 6) :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF2, update]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.x₂₃₄, hsol, face, initialOfCoords]
    simp [*]
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
    simp only [Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Sufficiency, `F₃`**: `a c + κ b d` (`κ ≠ 0`) has generic agreement over any field. -/
theorem genericAgree_midF3 {κ : K} (hκ : κ ≠ 0) : GenericAgree (evalP (midF3 κ)) := by
  refine ⟨∏ k, X k, prod_X_ne_zero', fun z hz ↦ ?_⟩
  have h := coord_ne_zero_of_prod' hz
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF3 κ)) F = κ * F 4 := fun F ↦ by
    simp [slope, evalP, midF3, update]
  have hsol : ∀ F : Fin 8 → K, solve (evalP (midF3 κ)) F = -(F 2 * F 6) / (κ * F 4) :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF3, update]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.x₂₃₄, hsol, face, initialOfCoords]
    simp [*]
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
    simp only [Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Sufficiency, `F₄`**: `1 + κ a b c d` (`κ ≠ 0`) has generic agreement over any field. -/
theorem genericAgree_midF4 {κ : K} (hκ : κ ≠ 0) : GenericAgree (evalP (midF4 κ)) := by
  refine ⟨∏ k, X k, prod_X_ne_zero', fun z hz ↦ ?_⟩
  have h := coord_ne_zero_of_prod' hz
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF4 κ)) F = κ * F 2 * F 4 * F 6 := fun F ↦ by
    simp [slope, evalP, midF4, update]
  have hsol : ∀ F : Fin 8 → K, solve (evalP (midF4 κ)) F = -1 / (κ * F 2 * F 4 * F 6) :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF4, update]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.x₂₃₄, hsol, face, initialOfCoords]
    simp [*]
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
    simp only [Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Sufficiency, `F₅`**: `d - α b - β c + α β a - γ` has generic agreement over any field
and for all `α, β, γ` (the slope is identically `1`; witness `1`). -/
theorem genericAgree_midF5 (α β γ : K) : GenericAgree (evalP (midF5 α β γ)) := by
  refine ⟨1, one_ne_zero, fun z _ ↦ ?_⟩
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF5 α β γ)) F = 1 := fun F ↦ by
    simp [slope, evalP, midF5, update]
  have hsol : ∀ F : Fin 8 → K,
      solve (evalP (midF5 α β γ)) F = α * F 4 + β * F 6 - α * β * F 2 + γ :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF5, update]; ring
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs]
    simp
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
    simp only [Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> ring

end Seeds

/-! ## Project-local Mathlib supplement — graph proportionality -/

section Proportional

/-- **Graph proportionality**: over an infinite field, if `A x w + B x + C w + D` vanishes on
the graph `w = -(G x + J)/(E x + H)` of a nondegenerate (`E J - G H ≠ 0`) bilinear relation,
then `(A, B, C, D)` is proportional to `(E, G, H, J)`. Project-local (used by middle-square
necessity). -/
theorem bilin_proportional [Infinite K] {A B C D E G H J : K} (hdet : E * J - G * H ≠ 0)
    (h : ∀ x : K, E * x + H ≠ 0 →
      A * x * (-(G * x + J) / (E * x + H)) + B * x + C * (-(G * x + J) / (E * x + H)) + D = 0) :
    ∃ l : K, A = l * E ∧ B = l * G ∧ C = l * H ∧ D = l * J := by
  -- the cleared quadratic has infinitely many roots, so its coefficients vanish
  set p : Polynomial K := Polynomial.C (B * E - A * G) * Polynomial.X ^ 2 +
    Polynomial.C (B * H - A * J - C * G + D * E) * Polynomial.X +
    Polynomial.C (D * H - C * J) with hp
  have hEH : ∀ x : K, x ≠ -H / E → E * x + H ≠ 0 := by
    intro x hx h0
    by_cases hE : E = 0
    · subst hE
      apply hdet
      have : H = 0 := by simpa using h0
      rw [this]; ring
    · exact hx (by field_simp; linear_combination h0)
  have hroot : ∀ x : K, x ≠ -H / E → p.IsRoot x := by
    intro x hx
    have hne := hEH x hx
    have hx0 := h x hne
    have hw : -(G * x + J) / (E * x + H) * (E * x + H) = -(G * x + J) :=
      div_mul_cancel₀ _ hne
    simp only [hp, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (E * x + H) * hx0 - (A * x + C) * hw
  have hinf : Set.Infinite {x | p.IsRoot x} :=
    ((Set.finite_singleton (-H / E)).infinite_compl).mono fun x hx ↦ hroot x hx
  have hp0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have hc : ∀ n, p.coeff n = 0 := fun n ↦ by rw [hp0, Polynomial.coeff_zero]
  have e2 : B * E - A * G = 0 := by
    have := hc 2
    simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at this
    simpa using this
  have e1 : B * H - A * J - C * G + D * E = 0 := by
    have := hc 1
    simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at this
    simpa using this
  have e0 : D * H - C * J = 0 := by
    have := hc 0
    simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at this
    simpa using this
  -- a scalar matching the first two coordinates
  obtain ⟨l, hA, hB⟩ : ∃ l : K, A = l * E ∧ B = l * G := by
    by_cases hE : E = 0
    · have hG : G ≠ 0 := fun hG ↦ hdet (by rw [hE, hG]; ring)
      refine ⟨B / G, ?_, by field_simp⟩
      rw [hE] at e2
      have : A * G = 0 := by linear_combination -e2
      rw [hE, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hG
    · refine ⟨A / E, by field_simp, ?_⟩
      field_simp
      linear_combination e2
  -- the remaining two coordinates by the nonzero determinant
  refine ⟨l, hA, hB, ?_, ?_⟩
  · have : (C - l * H) * (E * J - G * H) = 0 := by
      subst hA hB
      linear_combination (-E) * e0 + H * e1
    have := (mul_eq_zero.mp this).resolve_right hdet
    linear_combination this
  · have : (D - l * J) * (E * J - G * H) = 0 := by
      subst hA hB
      linear_combination (-G) * e0 + J * e1
    have := (mul_eq_zero.mp this).resolve_right hdet
    linear_combination this

end Proportional

end IntegrableSystems.CubeType
