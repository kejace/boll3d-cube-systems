module

public import IntegrableSystems.Classification.SymmetricOctic
public import IntegrableSystems.Classification.LinearCube
public import IntegrableSystems.Classification.CubeTypeCertificates

/-!
# The tangent branch of Conjecture S8: generic agreement of the tangent model

For `p p' q q' : K` the tangent model is
`T(f) = ∑ᵢ (p fᵢ + p') ∏_{j ≠ i} (q fⱼ + q')`, the derivative of a pure eighth power along a
second one. With `V x = q x + q'`, `U x = p x + p'` and `ρ = U / V` (`mobRatio p p' q q'`):

* `tangentModel_update_seven`: `T(F[7 ↦ y]) = U(y) P(F) + V(y) R(F)` (division-free), with
  `P = ∏_{j<7} V(Fⱼ)` (`tangentP`) and `R = ∑_{i<7} U(Fᵢ) ∏_{j<7, j≠i} V(Fⱼ)` (`tangentR`);
* `tangentModel_solve_den`, `tangentModel_solveConj`: on faces with `tangentReg`, and
  `δ = p q' − p' q ≠ 0`, the solve stays in the chart `V ≠ 0` and `ρ` conjugates it to the
  linear equation `linear 1`, i.e. `ρ(solve) = −∑_{i<7} ρ(Fᵢ)`;
* `tangent_regular_agree_of_domain`: on the nonzero locus of
  `tangentDomainPoly = regPoly T · ∏ₖ (q Xₖ + q')` the datum is eight-slope regular, satisfies
  `tangentReg` on all eight faces, and agrees;
* `tangentDomainPoly_ne_zero`: an explicit constant regular datum (characteristic `0`), hence
  `tangentModel_genericAgree`;
* `equation_tangent`, `genericAgree_equation_tangent`: the tangent coefficient vectors
  `α_k = κ (k w u^(k−1) u'^(8−k) + (8−k) w' u^k u'^(7−k))` give `Q_α = T(κw, κw', u, u')`,
  hence generic agreement for `κ ≠ 0`, `u w' − u' w ≠ 0`.

Scope: generic agreement of the tangent model and of the tangent coefficient vectors over a
characteristic-`0` field (the tangent half of S8 sufficiency). Not the S8 iff, not the `(+++)`
classification, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.SymmetricOctic

open Function Finset MvPolynomial

variable {K : Type*} [Field K]

/-! ## The model and its face formula -/

/-- The tangent model `∑ᵢ (p fᵢ + p') ∏_{j ≠ i} (q fⱼ + q')`. -/
def tangentModel (p p' q q' : K) (f : Fin 8 → K) : K :=
  ∑ i, (p * f i + p') * ∏ j ∈ univ.erase i, (q * f j + q')

/-- `P(F) = ∏_{j<7} (q Fⱼ + q')`: the product of the seven known denominators. -/
def tangentP (q q' : K) (F : Fin 8 → K) : K := ∏ j : Fin 7, (q * F j.castSucc + q')

/-- `R(F) = ∑_{i<7} (p Fᵢ + p') ∏_{j<7, j≠i} (q Fⱼ + q')`. -/
def tangentR (p p' q q' : K) (F : Fin 8 → K) : K :=
  ∑ i : Fin 7, (p * F i.castSucc + p') * ∏ j ∈ univ.erase i, (q * F j.castSucc + q')

private theorem prod_erase_eq_ite {n : ℕ} (g : Fin n → K) (i : Fin n) :
    ∏ j ∈ univ.erase i, g j = ∏ j, if j = i then 1 else g j := by
  rw [← Finset.filter_ne' univ i, Finset.prod_filter]
  exact prod_congr rfl fun j _ ↦ by by_cases h : j = i <;> simp [h]

/-- General single-coordinate affine formula for `tangentModel` at any coordinate `i`. -/
private theorem tangentModel_update (p p' q q' : K) (f : Fin 8 → K) (i : Fin 8) (y : K) :
    tangentModel p p' q q' (update f i y) =
      (p * y + p') * (∏ j ∈ univ.erase i, (q * f j + q')) +
      (q * y + q') * ∑ k ∈ univ.erase i,
        (p * f k + p') * ∏ j ∈ (univ.erase k).erase i, (q * f j + q') := by
  rw [tangentModel, ← add_sum_erase _ _ (mem_univ i), mul_sum]
  congr 1
  · simp only [update_self]
    congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    rw [update_of_ne (ne_of_mem_erase hj)]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := ne_of_mem_erase hk
    have hik : i ∈ univ.erase k := mem_erase.mpr ⟨hki.symm, mem_univ i⟩
    rw [update_of_ne hki, ← mul_prod_erase _ _ hik, update_self]
    have hprod : ∏ j ∈ (univ.erase k).erase i, (q * update f i y j + q') =
        ∏ j ∈ (univ.erase k).erase i, (q * f j + q') :=
      prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
    rw [hprod]
    ring

/-- **Face formula** for the tangent model (division-free, no hypothesis). -/
theorem tangentModel_update_seven (p p' q q' : K) (F : Fin 8 → K) (y : K) :
    tangentModel p p' q q' (update F 7 y) =
      (p * y + p') * tangentP q q' F + (q * y + q') * tangentR p p' q q' F := by
  rw [tangentModel_update]
  have herase7 : (univ.erase (7 : Fin 8)) = univ.map (Fin.castSuccEmb (n := 7)) := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_map, Fin.castSuccEmb_apply]
    cases j using Fin.lastCases with
    | last =>
      refine ⟨fun h ↦ False.elim (h rfl), fun ⟨x, _, hx⟩ ↦ False.elim (Fin.castSucc_ne_last x hx)⟩
    | cast j => exact ⟨fun _ ↦ ⟨j, trivial, rfl⟩, fun _ ↦ Fin.castSucc_ne_last j⟩
  rw [herase7, prod_map, sum_map]
  congr 1

/-- The slope of the tangent model: `p P + q R`. -/
theorem tangentModel_slope (p p' q q' : K) (F : Fin 8 → K) :
    slope (tangentModel p p' q q') F = p * tangentP q q' F + q * tangentR p p' q q' F := by
  rw [slope, tangentModel_update_seven, tangentModel_update_seven]
  ring

/-- The solved value of the tangent model: `−(p' P + q' R)/(p P + q R)`. -/
theorem tangentModel_solve (p p' q q' : K) (F : Fin 8 → K) :
    solve (tangentModel p p' q q') F =
      -(p' * tangentP q q' F + q' * tangentR p p' q q' F) /
        (p * tangentP q q' F + q * tangentR p p' q q' F) := by
  rw [solve, tangentModel_slope, tangentModel_update_seven]
  congr 2
  ring

/-- **Multi-affinity** of the tangent model. -/
theorem tangentModel_multiAffine (p p' q q' : K) : MultiAffine (tangentModel p p' q q') := by
  intro f i y
  rw [tangentModel_update, tangentModel_update, tangentModel_update]
  ring

/-! ## Conjugacy to the linear equation -/

/-- The tangent face condition: the seven known entries lie in the chart `q x + q' ≠ 0`, and
the slope is nonzero. -/
def tangentReg (p p' q q' : K) (F : Fin 8 → K) : Prop :=
  (∀ j : Fin 7, q * F j.castSucc + q' ≠ 0) ∧ slope (tangentModel p p' q q') F ≠ 0

/-- `P ≠ 0` in the chart. -/
theorem tangentP_ne_zero {q q' : K} {F : Fin 8 → K}
    (h : ∀ j : Fin 7, q * F j.castSucc + q' ≠ 0) :
    tangentP q q' F ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ ↦ h j

/-- `R = P ∑_{i<7} ρ(Fᵢ)` in the chart. -/
theorem tangentR_eq {p p' q q' : K} {F : Fin 8 → K}
    (h : ∀ j : Fin 7, q * F j.castSucc + q' ≠ 0) :
    tangentR p p' q q' F = tangentP q q' F * ∑ i : Fin 7, mobRatio p p' q q' (F i.castSucc) := by
  rw [tangentR, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : ∏ j ∈ univ.erase i, (q * F j.castSucc + q') = tangentP q q' F / (q * F i.castSucc + q') :=
    eq_div_of_mul_eq (h i) (prod_erase_mul _ _ (mem_univ i))
  rw [he, mobRatio]
  field_simp

/-- The values of `V` and `U` at the solve: `V(y) S = δ P` and `U(y) S = −δ R`. -/
theorem tangentModel_solve_VU (p p' q q' : K) (F : Fin 8 → K)
    (hS : slope (tangentModel p p' q q') F ≠ 0) :
    q * solve (tangentModel p p' q q') F + q' =
        (p * q' - p' * q) * tangentP q q' F / slope (tangentModel p p' q q') F ∧
      p * solve (tangentModel p p' q q') F + p' =
        -((p * q' - p' * q) * tangentR p p' q q' F) / slope (tangentModel p p' q q') F := by
  rw [tangentModel_slope] at hS ⊢
  rw [tangentModel_solve]
  generalize tangentP q q' F = P at hS ⊢
  generalize tangentR p p' q q' F = R at hS ⊢
  constructor <;> rw [mul_div_assoc', div_add' _ _ _ hS] <;> congr 1 <;> ring

/-- **The solved value stays in the chart** on faces with `tangentReg`, if `δ ≠ 0`. -/
theorem tangentModel_solve_den {p p' q q' : K} (hδ : p * q' - p' * q ≠ 0) {F : Fin 8 → K}
    (h : tangentReg p p' q q' F) : q * solve (tangentModel p p' q q') F + q' ≠ 0 := by
  rw [(tangentModel_solve_VU p p' q q' F h.2).1]
  exact div_ne_zero (mul_ne_zero hδ (tangentP_ne_zero h.1)) h.2

/-- **Conjugacy to the linear equation**: if `δ ≠ 0`, `ρ = mobRatio p p' q q'` conjugates the
solve of the tangent model to that of `linear 1` on faces with `tangentReg`. -/
theorem tangentModel_solveConj {p p' q q' : K} (hδ : p * q' - p' * q ≠ 0) :
    SolveConj (tangentModel p p' q q') (linear fun _ ↦ 1) (mobRatio p p' q q')
      (tangentReg p p' q q') := by
  intro a b c d e f g h
  have hVU := tangentModel_solve_VU p p' q q' _ h.2
  have hP := tangentP_ne_zero h.1
  have hR := tangentR_eq (p := p) (p' := p') h.1
  have hS := h.2
  have key : mobRatio p p' q q' (solve (tangentModel p p' q q') (face a b c d e f g)) =
      -∑ i : Fin 7, mobRatio p p' q q' (face a b c d e f g i.castSucc) := by
    rw [mobRatio, hVU.1, hVU.2, hR, div_div_div_cancel_right₀ hS, neg_div,
      mul_div_mul_left _ _ hδ, mul_div_cancel_left₀ _ hP]
  rw [key, linear_solve]
  simp [Fin.sum_univ_seven, face]

/-! ## The domain polynomial and agreement on its nonzero locus -/

/-- The domain polynomial `g_T = regPoly T · ∏_{k<11} (q Xₖ + q')`. -/
noncomputable def tangentDomainPoly (p p' q q' : K) : MvPolynomial (Fin 11) K :=
  regPoly (tangentModel p p' q q') * ∏ k : Fin 11, (C q * X k + C q')

/-- Evaluation of the domain polynomial. -/
theorem eval_tangentDomainPoly (p p' q q' : K) (z : Fin 11 → K) :
    eval z (tangentDomainPoly p p' q q') =
      eval z (regPoly (tangentModel p p' q q')) * ∏ k : Fin 11, (q * z k + q') := by
  simp [tangentDomainPoly]

/-- **Agreement on the domain**: if `δ ≠ 0` and `g_T(z) ≠ 0`, the datum is eight-slope
regular, satisfies `tangentReg` on all eight faces, and agrees. -/
theorem tangent_regular_agree_of_domain {p p' q q' : K} (hδ : p * q' - p' * q ≠ 0)
    {z : Fin 11 → K} (hz : eval z (tangentDomainPoly p p' q q') ≠ 0) :
    (initialOfCoords z).EightSlopeRegular (tangentModel p p' q q') ∧
      (initialOfCoords z).FacesSat (tangentModel p p' q q') (tangentReg p p' q q') ∧
      (initialOfCoords z).Agree (tangentModel p p' q q') := by
  rw [eval_tangentDomainPoly, mul_ne_zero_iff, prod_ne_zero_iff] at hz
  obtain ⟨hG, hV⟩ := hz
  have hreg := (eval_regPoly_ne_zero_iff (tangentModel_multiAffine p p' q q') z).mp hG
  refine ⟨hreg, ?_⟩
  set v := initialOfCoords z
  set T := tangentModel p p' q q'
  have h0 : q * v.x + q' ≠ 0 := hV 0 (mem_univ _)
  have h1 : q * v.x₁ + q' ≠ 0 := hV 1 (mem_univ _)
  have h2 : q * v.x₂ + q' ≠ 0 := hV 2 (mem_univ _)
  have h3 : q * v.x₃ + q' ≠ 0 := hV 3 (mem_univ _)
  have h4 : q * v.x₄ + q' ≠ 0 := hV 4 (mem_univ _)
  have h12 : q * v.x₁₂ + q' ≠ 0 := hV 5 (mem_univ _)
  have h13 : q * v.x₁₃ + q' ≠ 0 := hV 6 (mem_univ _)
  have h14 : q * v.x₁₄ + q' ≠ 0 := hV 7 (mem_univ _)
  have h23 : q * v.x₂₃ + q' ≠ 0 := hV 8 (mem_univ _)
  have h24 : q * v.x₂₄ + q' ≠ 0 := hV 9 (mem_univ _)
  have h34 : q * v.x₃₄ + q' ≠ 0 := hV 10 (mem_univ _)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hreg
  have l1 : tangentReg p p' q q' v.faceLower₁₂₃ :=
    ⟨fun j ↦ by fin_cases j <;> simp [Initial.faceLower₁₂₃, face, *], s1⟩
  have l2 : tangentReg p p' q q' v.faceLower₁₂₄ :=
    ⟨fun j ↦ by fin_cases j <;> simp [Initial.faceLower₁₂₄, face, *], s2⟩
  have l3 : tangentReg p p' q q' v.faceLower₁₃₄ :=
    ⟨fun j ↦ by fin_cases j <;> simp [Initial.faceLower₁₃₄, face, *], s3⟩
  have l4 : tangentReg p p' q q' v.faceLower₂₃₄ :=
    ⟨fun j ↦ by fin_cases j <;> simp [Initial.faceLower₂₃₄, face, *], s4⟩
  have d1 : q * v.x₁₂₃ T + q' ≠ 0 := tangentModel_solve_den hδ l1
  have d2 : q * v.x₁₂₄ T + q' ≠ 0 := tangentModel_solve_den hδ l2
  have d3 : q * v.x₁₃₄ T + q' ≠ 0 := tangentModel_solve_den hδ l3
  have d4 : q * v.x₂₃₄ T + q' ≠ 0 := tangentModel_solve_den hδ l4
  have u1 : tangentReg p p' q q' (v.faceUpper₁ T) :=
    ⟨fun j ↦ by fin_cases j <;> simp [Initial.faceUpper₁, face, *], s5⟩
  have u2 : tangentReg p p' q q' (v.faceUpper₂ T) :=
    ⟨fun j ↦ by fin_cases j <;> simp [Initial.faceUpper₂, face, *], s6⟩
  have u3 : tangentReg p p' q q' (v.faceUpper₃ T) :=
    ⟨fun j ↦ by fin_cases j <;> simp [Initial.faceUpper₃, face, *], s7⟩
  have u4 : tangentReg p p' q q' (v.faceUpper₄ T) :=
    ⟨fun j ↦ by fin_cases j <;> simp [Initial.faceUpper₄, face, *], s8⟩
  have hR : v.FacesSat T (tangentReg p p' q q') := ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩
  refine ⟨hR, Initial.agree_of_solveConj (tangentModel_solveConj hδ) hR (mobRatio_injOn hδ)
    (tangentModel_solve_den hδ u1) (tangentModel_solve_den hδ u2)
    (tangentModel_solve_den hδ u3) (tangentModel_solve_den hδ u4)
    (linear_agree_of_rankOne _ one_ne_zero ⟨by simp, by simp, by simp, by simp⟩ _)⟩

/-! ## An explicit regular point -/

/-- `P` on a face with four entries `t` and three entries `y`. -/
theorem tangentP_face (q q' t y : K) :
    tangentP q q' (face t t t t y y y) = (q * t + q') ^ 4 * (q * y + q') ^ 3 := by
  simp [tangentP, Fin.prod_univ_seven, face]
  ring

/-- `R` on a face with four entries `t` and three entries `y`. -/
theorem tangentR_face (p p' q q' t y : K) :
    tangentR p p' q q' (face t t t t y y y) =
      4 * (p * t + p') * (q * t + q') ^ 3 * (q * y + q') ^ 3 +
        3 * (p * y + p') * (q * t + q') ^ 4 * (q * y + q') ^ 2 := by
  simp [tangentR, prod_erase_eq_ite, Fin.prod_univ_seven, Fin.sum_univ_seven, face]
  ring

/-- A constant datum is eight-slope regular once the constant face and the upper face it
produces have nonzero slope. -/
private theorem const_regular {T : (Fin 8 → K) → K} {t y : K}
    (hl : slope T (face t t t t t t t) ≠ 0) (hy : solve T (face t t t t t t t) = y)
    (hu : slope T (face t t t t y y y) ≠ 0) :
    (initialOfCoords fun _ : Fin 11 ↦ t).EightSlopeRegular T := by
  have e1 : (initialOfCoords fun _ : Fin 11 ↦ t).x₁₂₃ T = y := hy
  have e2 : (initialOfCoords fun _ : Fin 11 ↦ t).x₁₂₄ T = y := hy
  have e3 : (initialOfCoords fun _ : Fin 11 ↦ t).x₁₃₄ T = y := hy
  have e4 : (initialOfCoords fun _ : Fin 11 ↦ t).x₂₃₄ T = y := hy
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, e1, e2, e3, e4]
  exact ⟨hl, hl, hl, hl, hu, hu, hu, hu⟩

/-- **An explicit regular point** (characteristic `0`): the domain polynomial is nonzero. The
witness is constant, `t = −p'/p` if `p ≠ 0` and `t = (p' − q')/q` if `p = 0` (the latter uses
`7 ≠ 0` and `17 ≠ 0`). -/
theorem tangentDomainPoly_ne_zero [CharZero K] {p p' q q' : K} (hδ : p * q' - p' * q ≠ 0) :
    tangentDomainPoly p p' q q' ≠ 0 := by
  suffices h : ∃ t : K, q * t + q' ≠ 0 ∧
      (initialOfCoords fun _ : Fin 11 ↦ t).EightSlopeRegular (tangentModel p p' q q') by
    obtain ⟨t, hV, hreg⟩ := h
    intro h0
    have := congrArg (MvPolynomial.eval fun _ : Fin 11 ↦ t) h0
    rw [eval_tangentDomainPoly, map_zero] at this
    exact mul_ne_zero ((eval_regPoly_ne_zero_iff (tangentModel_multiAffine p p' q q') _).mpr hreg)
      (prod_ne_zero_iff.mpr fun _ _ ↦ hV) this
  by_cases hp : p = 0
  · subst hp
    have hq : q ≠ 0 := fun h ↦ hδ (by simp [h])
    have hp' : p' ≠ 0 := fun h ↦ hδ (by simp [h])
    have h7 : (7 : K) ≠ 0 := by norm_num
    have h17 : (17 : K) ≠ 0 := by norm_num
    refine ⟨(p' - q') / q, by field_simp; ring_nf; exact hp', ?_⟩
    have hVt : q * ((p' - q') / q) + q' = p' := by field_simp; ring
    set y : K := -(p' + 7 * q') / (7 * q)
    have hVy : q * y + q' = -p' / 7 := by simp only [y]; field_simp; ring
    refine const_regular (y := y) ?_ ?_ ?_
    · rw [tangentModel_slope, tangentP_face, tangentR_face, hVt]
      have : (0 : K) * (p' ^ 4 * p' ^ 3) + q * (4 * (0 * ((p' - q') / q) + p') * p' ^ 3 * p' ^ 3 +
          3 * (0 * ((p' - q') / q) + p') * p' ^ 4 * p' ^ 2) = 7 * q * p' ^ 7 := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero h7 hq) (pow_ne_zero _ hp')
    · rw [tangentModel_solve, tangentP_face, tangentR_face, hVt]
      simp only [y]
      field_simp
      ring
    · rw [tangentModel_slope, tangentP_face, tangentR_face, hVt, hVy]
      have : (0 : K) * (p' ^ 4 * (-p' / 7) ^ 3) + q * (4 * (0 * ((p' - q') / q) + p') * p' ^ 3 *
          (-p' / 7) ^ 3 + 3 * (0 * y + p') * p' ^ 4 * (-p' / 7) ^ 2) =
          17 * q * p' ^ 7 / 343 := by ring
      rw [this]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero h17 hq) (pow_ne_zero _ hp')) (by norm_num)
  · have hUt : p * (-p' / p) + p' = 0 := by field_simp; ring
    have hVt : q * (-p' / p) + q' = (p * q' - p' * q) / p := by field_simp; ring
    have hVt0 : q * (-p' / p) + q' ≠ 0 := by rw [hVt]; exact div_ne_zero hδ hp
    have hsl : slope (tangentModel p p' q q') (face (-p' / p) (-p' / p) (-p' / p) (-p' / p)
        (-p' / p) (-p' / p) (-p' / p)) = p * (q * (-p' / p) + q') ^ 7 := by
      rw [tangentModel_slope, tangentP_face, tangentR_face, hUt]; ring
    refine ⟨-p' / p, hVt0, const_regular (y := -p' / p) ?_ ?_ ?_⟩
    · rw [hsl]; exact mul_ne_zero hp (pow_ne_zero _ hVt0)
    · rw [solve, hsl, tangentModel_update_seven, tangentP_face, tangentR_face, hUt]
      generalize q * (-p' / p) + q' = V at hVt0 ⊢
      field_simp
      ring
    · rw [hsl]; exact mul_ne_zero hp (pow_ne_zero _ hVt0)

/-- **Tangent models agree generically** over a characteristic-`0` field when
`p q' − p' q ≠ 0`. -/
theorem tangentModel_genericAgree [CharZero K] {p p' q q' : K} (hδ : p * q' - p' * q ≠ 0) :
    GenericAgree (tangentModel p p' q q') :=
  ⟨tangentDomainPoly p p' q q', tangentDomainPoly_ne_zero hδ, fun _ hz ↦
    ⟨(tangent_regular_agree_of_domain hδ hz).1, (tangent_regular_agree_of_domain hδ hz).2.2⟩⟩

/-! ## The tangent coefficient vectors -/

private theorem powerset_map_tan {α β : Type*} [DecidableEq β] (s : Finset α) (f : α ↪ β) :
    (s.map f).powerset = s.powerset.map (mapEmbedding f).toEmbedding := by
  ext t
  simp only [mem_powerset, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    subset_map_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

/-- Binomial expansion of `∏ i : Fin n, (u * f i + u')` over subsets of `Fin n`. -/
private theorem prod_add_eq_sum_powerset (n : ℕ) (u u' : K) (f : Fin n → K) :
    ∏ i : Fin n, (u * f i + u') =
      ∑ S : Finset (Fin n), (u ^ S.card * u' ^ (n - S.card)) * ∏ i ∈ S, f i := by
  induction n with
  | zero =>
    rw [← powerset_univ, univ_eq_empty, powerset_empty, sum_singleton]
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i ↦ f i.succ)]
    have hpow : (univ : Finset (Finset (Fin (n + 1)))) =
        (univ : Finset (Fin (n + 1))).powerset := powerset_univ.symm
    rw [hpow, Fin.univ_succ, cons_eq_insert, sum_powerset_insert (by simp),
      powerset_map_tan, sum_map, sum_map, add_mul, mul_sum, mul_sum]
    rw [add_comm]
    congr 1
    · refine sum_congr rfl fun T _ ↦ ?_
      have hcard : T.card ≤ n := by simpa using card_le_univ T
      have hexp : n + 1 - T.card = (n - T.card) + 1 := by omega
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map, prod_map,
        Function.Embedding.coeFn_mk, hexp, pow_succ]
      ring
    · refine sum_congr rfl fun T _ ↦ ?_
      rw [card_insert_of_notMem (by simp), prod_insert (by simp)]
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map, prod_map,
        Function.Embedding.coeFn_mk, Nat.succ_sub_succ_eq_sub, pow_succ]
      ring

/-- Directional derivative of `∏ i : Fin n, (u * f i + u')` along `(w * f i + w')`. -/
private theorem tangent_sum_eq (n : ℕ) (w w' u u' : K) (f : Fin n → K) :
    ∑ S : Finset (Fin n),
        (((S.card : K) * w * u ^ (S.card - 1) * u' ^ (n - S.card) +
          ((n - S.card : ℕ) : K) * w' * u ^ S.card * u' ^ (n - 1 - S.card)) *
          ∏ i ∈ S, f i) =
      ∑ i : Fin n, (w * f i + w') * ∏ j ∈ univ.erase i, (u * f j + u') := by
  induction n with
  | zero =>
    rw [← powerset_univ, univ_eq_empty, powerset_empty, sum_singleton]
    simp
  | succ n ih =>
    have hsplit_rhs :
        ∑ i : Fin (n + 1), (w * f i + w') * ∏ j ∈ univ.erase i, (u * f j + u') =
          (w * f 0 + w') * (∏ j : Fin n, (u * f j.succ + u')) +
          (u * f 0 + u') * ∑ i : Fin n, (w * f i.succ + w') *
            ∏ j ∈ univ.erase i, (u * f j.succ + u') := by
      rw [Fin.sum_univ_succ, mul_sum]
      congr 1
      · congr 1
        rw [Fin.univ_succ, cons_eq_insert, erase_insert (by simp), prod_map]
        rfl
      · refine sum_congr rfl fun i _ ↦ ?_
        have h0 : (0 : Fin (n + 1)) ∈ univ.erase i.succ :=
          mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, mem_univ _⟩
        rw [← mul_prod_erase _ _ h0]
        have herase : (univ.erase i.succ).erase (0 : Fin (n + 1)) =
            (univ.erase i).map (Fin.succEmb n) := by
          ext j
          simp only [mem_erase, mem_univ, and_true, mem_map]
          cases j using Fin.cases with
          | zero => simp
          | succ j =>
            simp only [Fin.succ_inj, Fin.succEmb, Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨_, h⟩ ↦ ⟨j, fun he ↦ h (by rw [he]), rfl⟩,
              fun ⟨j', hj', h⟩ ↦ h ▸ ⟨Fin.succ_ne_zero j', fun he ↦ hj' (Fin.succ_inj.mp he)⟩⟩
        rw [herase, prod_map]
        change (w * f i.succ + w') * ((u * f 0 + u') * ∏ x ∈ univ.erase i, (u * f x.succ + u')) = _
        ring
    rw [hsplit_rhs, prod_add_eq_sum_powerset, ← ih (fun i ↦ f i.succ)]
    have hpow : (univ : Finset (Finset (Fin (n + 1)))) =
        (univ : Finset (Fin (n + 1))).powerset := powerset_univ.symm
    rw [hpow, Fin.univ_succ, cons_eq_insert, sum_powerset_insert (by simp),
      powerset_map_tan, sum_map, sum_map, mul_sum, mul_sum, ← sum_add_distrib]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T _ ↦ ?_
    have hcard : T.card ≤ n := by simpa using card_le_univ T
    rw [card_insert_of_notMem (by simp), prod_insert (by simp)]
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map, prod_map,
      Function.Embedding.coeFn_mk, Nat.succ_sub_succ_eq_sub]
    have h1 : n + 1 - T.card = (n - T.card) + 1 := by omega
    have hsub : n - 0 - (T.card + 1) = n - 1 - T.card := by omega
    have hcast1 : ((n + 1 - T.card : ℕ) : K) = ((n - T.card : ℕ) : K) + 1 := by
      rw [h1, Nat.cast_add, Nat.cast_one]
    have hcast2 : (((T.card + 1 : ℕ) : K)) = (T.card : K) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    have hterm_u : u * ((T.card : K) * w * u ^ (T.card - 1)) =
        (T.card : K) * w * u ^ T.card := by
      cases hc : T.card with
      | zero => simp
      | succ k => simp [pow_succ]; ring
    have hterm_u' : u' * (((n - T.card : ℕ) : K) * w' * u ^ T.card * u' ^ (n - 1 - T.card)) =
        ((n - T.card : ℕ) : K) * w' * u ^ T.card * u' ^ (n - T.card) := by
      cases hn : n - T.card with
      | zero => simp
      | succ k =>
        have : n - 1 - T.card = k := by omega
        rw [this, pow_succ]
        ring
    rw [hcast1, hcast2, h1, hsub, pow_succ u' (n - T.card)]
    linear_combination
      (u' ^ (n - T.card) * f 0 * (∏ x ∈ T, f x.succ)) * hterm_u.symm +
      (∏ x ∈ T, f x.succ) * hterm_u'.symm

/-- **The tangent equation**: for
`α_k = κ (k w u^(k−1) u'^(8−k) + (8−k) w' u^k u'^(7−k))` (natural subtraction in the
exponents, `k` and `8 − k` cast from `ℕ`), `Q_α = tangentModel (κ w) (κ w') u u'`. -/
theorem equation_tangent {α : Fin 9 → K} {κ u u' w w' : K}
    (h : ∀ k : Fin 9, α k = κ * (((k : ℕ) : K) * w * u ^ ((k : ℕ) - 1) * u' ^ (8 - (k : ℕ)) +
      ((8 - (k : ℕ) : ℕ) : K) * w' * u ^ (k : ℕ) * u' ^ (7 - (k : ℕ)))) :
    equation α = tangentModel (κ * w) (κ * w') u u' := by
  funext f
  have hβ : equation α f =
      ∑ S : Finset (Fin 8),
        (((S.card : K) * (κ * w) * u ^ (S.card - 1) * u' ^ (8 - S.card) +
          ((8 - S.card : ℕ) : K) * (κ * w') * u ^ S.card * u' ^ (8 - 1 - S.card)) *
          ∏ i ∈ S, f i) := by
    rw [equation]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [h]
    change κ * (((S.card : K) * w * u ^ (S.card - 1) * u' ^ (8 - S.card) +
      ((8 - S.card : ℕ) : K) * w' * u ^ S.card * u' ^ (7 - S.card))) * ∏ i ∈ S, f i = _
    ring
  rw [hβ, tangent_sum_eq]
  rfl

/-- **Tangent coefficient vectors agree generically** over a characteristic-`0` field, if
`κ ≠ 0` and `u w' − u' w ≠ 0`. -/
theorem genericAgree_equation_tangent [CharZero K] {α : Fin 9 → K} {κ u u' w w' : K}
    (hκ : κ ≠ 0) (hdet : u * w' - u' * w ≠ 0)
    (h : ∀ k : Fin 9, α k = κ * (((k : ℕ) : K) * w * u ^ ((k : ℕ) - 1) * u' ^ (8 - (k : ℕ)) +
      ((8 - (k : ℕ) : ℕ) : K) * w' * u ^ (k : ℕ) * u' ^ (7 - (k : ℕ)))) :
    GenericAgree (equation α) := by
  rw [equation_tangent h]
  refine tangentModel_genericAgree ?_
  have : κ * w * u' - κ * w' * u = -κ * (u * w' - u' * w) := by ring
  rw [this]
  exact mul_ne_zero (neg_ne_zero.mpr hκ) hdet

end IntegrableSystems.CubeType.SymmetricOctic
