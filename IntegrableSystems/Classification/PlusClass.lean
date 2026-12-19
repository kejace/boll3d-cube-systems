module

public import IntegrableSystems.Classification.CubeTypeTop
public import IntegrableSystems.Classification.LinearCube
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sufficiency in the symmetric class `(+++)`: the Tsarev–Wolf forms and a Möbius orbit

Tsarev and Wolf (2008, Theorem 2) list three linearizable 4D-compatible cube-type forms
outside the Schwarzian BKP symmetry type:
`(10) ∏ f − σ`, `(11) ∏_odd f − σ ∏_even f`, `(12) ∑_odd f − σ ∑_even f`.
This file proves their four-dimensional consistency (agreement of the four computed tops,
`Initial.Agree` from `CubeTypeTop`) on explicit regular domains, over an arbitrary field,
with general constants.

* Transport: `Initial.agree_of_solveConj` moves agreement through a value map `ρ` that
  conjugates the solved values of two equations on a face predicate `R`.
* Product form (10): `prodModel_agree` (common top displayed in `prodModel_top₁`),
  `prodModel_regular_iff` (the eight-slope regular domain is `κ ≠ 0` and all eleven
  initial values nonzero), and `prodModel_zero_no_regular` (`κ = 0` has no regular data).
* Tetrahedral form (11): `tetraModel_agree`, `tetraModel_regular`.
* Linear form (12): `tw12_agree` via `linear_agree_of_rankOne`.
* Möbius orbit of (10): `twoPower_solveConj`, `twoPower_agree` for
  `a ∏ (u f + u') + b ∏ (w f + w')` with `a b ≠ 0`, `u w' − u' w ≠ 0`, under explicit
  face conditions; `twoPower_regular_nonempty` gives an explicit rational witness for a
  map with `w ≠ 0`.
* Möbius orbit of (11): `tetraPower_solveConj`, `tetraPower_agree` (conjugate to `T_σ`,
  `a σ ≠ 0`, `u w' − u' w ≠ 0`, explicit face conditions; no witness is given).

Scope: sufficiency only. Nothing here proves that the Tsarev–Wolf list is complete, no
statement about any computer-algebra run is made, and these are 3D equations on the
4-cube, not a BHCC solution. Every regularity condition is an explicit hypothesis.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function

variable {K : Type*} [Field K]

/-! ## Transport of agreement through a conjugating map -/

namespace Initial

/-- Apply a value map to each of the eleven initial values. -/
def map (ρ : K → K) (v : Initial K) : Initial K :=
  ⟨ρ v.x, ρ v.x₁, ρ v.x₂, ρ v.x₃, ρ v.x₄, ρ v.x₁₂, ρ v.x₁₃, ρ v.x₁₄, ρ v.x₂₃, ρ v.x₂₄,
    ρ v.x₃₄⟩

/-- A face predicate holds on the four lower and the four upper faces of the test. -/
def FacesSat (Q : (Fin 8 → K) → K) (R : (Fin 8 → K) → Prop) (v : Initial K) : Prop :=
  R v.faceLower₁₂₃ ∧ R v.faceLower₁₂₄ ∧ R v.faceLower₁₃₄ ∧ R v.faceLower₂₃₄ ∧
    R (v.faceUpper₁ Q) ∧ R (v.faceUpper₂ Q) ∧ R (v.faceUpper₃ Q) ∧ R (v.faceUpper₄ Q)

/-- The regular domain of the 4D consistency test: nonzero slope on all eight faces. -/
def EightSlopeRegular (Q : (Fin 8 → K) → K) (v : Initial K) : Prop :=
  v.FacesSat Q (fun f ↦ slope Q f ≠ 0)

/-- All eleven initial values are nonzero. -/
def AllNonzero (v : Initial K) : Prop :=
  v.x ≠ 0 ∧ v.x₁ ≠ 0 ∧ v.x₂ ≠ 0 ∧ v.x₃ ≠ 0 ∧ v.x₄ ≠ 0 ∧ v.x₁₂ ≠ 0 ∧ v.x₁₃ ≠ 0 ∧
    v.x₁₄ ≠ 0 ∧ v.x₂₃ ≠ 0 ∧ v.x₂₄ ≠ 0 ∧ v.x₃₄ ≠ 0

end Initial

/-- `ρ` conjugates the solved last value of `Q` to that of `Q₀` on faces satisfying `R`. -/
def SolveConj (Q Q₀ : (Fin 8 → K) → K) (ρ : K → K) (R : (Fin 8 → K) → Prop) : Prop :=
  ∀ a b c d e f g : K, R (face a b c d e f g) →
    ρ (solve Q (face a b c d e f g)) =
      solve Q₀ (face (ρ a) (ρ b) (ρ c) (ρ d) (ρ e) (ρ f) (ρ g))

namespace Initial

/-- **Agreement is transported** through a solve-conjugacy, given injectivity of `ρ`
on a set containing the four tops. Pure rewriting, no field computation. -/
theorem agree_of_solveConj {Q Q₀ : (Fin 8 → K) → K} {ρ : K → K}
    {R : (Fin 8 → K) → Prop} (hC : SolveConj Q Q₀ ρ R) {v : Initial K}
    (hR : v.FacesSat Q R) {T : Set K} (hinj : Set.InjOn ρ T) (h₁ : v.top₁ Q ∈ T)
    (h₂ : v.top₂ Q ∈ T) (h₃ : v.top₃ Q ∈ T) (h₄ : v.top₄ Q ∈ T)
    (hagree : (v.map ρ).Agree Q₀) : v.Agree Q := by
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hR
  have e123 : ρ (v.x₁₂₃ Q) = (v.map ρ).x₁₂₃ Q₀ := hC _ _ _ _ _ _ _ l1
  have e124 : ρ (v.x₁₂₄ Q) = (v.map ρ).x₁₂₄ Q₀ := hC _ _ _ _ _ _ _ l2
  have e134 : ρ (v.x₁₃₄ Q) = (v.map ρ).x₁₃₄ Q₀ := hC _ _ _ _ _ _ _ l3
  have e234 : ρ (v.x₂₃₄ Q) = (v.map ρ).x₂₃₄ Q₀ := hC _ _ _ _ _ _ _ l4
  have t1 : ρ (v.top₁ Q) = (v.map ρ).top₁ Q₀ := by
    rw [top₁, faceUpper₁, hC _ _ _ _ _ _ _ u1, e123, e124, e134]; rfl
  have t2 : ρ (v.top₂ Q) = (v.map ρ).top₂ Q₀ := by
    rw [top₂, faceUpper₂, hC _ _ _ _ _ _ _ u2, e123, e124, e234]; rfl
  have t3 : ρ (v.top₃ Q) = (v.map ρ).top₃ Q₀ := by
    rw [top₃, faceUpper₃, hC _ _ _ _ _ _ _ u3, e123, e134, e234]; rfl
  have t4 : ρ (v.top₄ Q) = (v.map ρ).top₄ Q₀ := by
    rw [top₄, faceUpper₄, hC _ _ _ _ _ _ _ u4, e124, e134, e234]; rfl
  obtain ⟨a2, a3, a4⟩ := hagree
  exact ⟨hinj h₁ h₂ (by rw [t1, t2, a2]), hinj h₁ h₃ (by rw [t1, t3, a3]),
    hinj h₁ h₄ (by rw [t1, t4, a4])⟩

end Initial

/-! ## The product form (10) -/

/-- The product model `∏ fᵢ − κ`; Tsarev–Wolf (10) is `κ = σ = ±1`. -/
def prodModel (κ : K) (f : Fin 8 → K) : K := ∏ i, f i - κ

theorem prodModel_multiAffine (κ : K) : MultiAffine (prodModel κ) := by
  intro f i y
  simp only [prodModel, Fin.prod_univ_eight]
  fin_cases i <;> simp [update] <;> ring

theorem prodModel_slope (κ a b c d e f g : K) :
    slope (prodModel κ) (face a b c d e f g) = a * b * c * d * e * f * g := by
  simp [slope, prodModel, Fin.prod_univ_eight, face, update]

/-- The solved value of the product model, for all entries (`x / 0 = 0` on both sides). -/
theorem prodModel_solve (κ a b c d e f g : K) :
    solve (prodModel κ) (face a b c d e f g) = κ / (a * b * c * d * e * f * g) := by
  rw [solve, prodModel_slope]
  simp [prodModel, Fin.prod_univ_eight, face, update]

/-- The common top of the product model, through the face shifted in direction 1. -/
theorem prodModel_top₁ {κ : K} (hκ : κ ≠ 0) {v : Initial K} (hv : v.AllNonzero) :
    v.top₁ (prodModel κ) = v.x ^ 3 * (v.x₁ * v.x₂ * v.x₃ * v.x₄) ^ 2 *
      (v.x₁₂ * v.x₁₃ * v.x₁₄ * v.x₂₃ * v.x₂₄ * v.x₃₄) / κ ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := hv
  simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, prodModel_solve]
  field_simp

/-- **4D consistency of the product model** on nonzero data, `κ ≠ 0`. -/
theorem prodModel_agree {κ : K} (hκ : κ ≠ 0) {v : Initial K} (hv : v.AllNonzero) :
    v.Agree (prodModel κ) := by
  obtain ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := hv
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, prodModel_solve]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The regular domain of the product model: `κ ≠ 0` and all eleven values nonzero. -/
theorem prodModel_regular_iff (κ : K) (v : Initial K) :
    v.EightSlopeRegular (prodModel κ) ↔ κ ≠ 0 ∧ v.AllNonzero := by
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.AllNonzero,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, prodModel_solve,
    prodModel_slope, ne_eq, mul_eq_zero, div_eq_zero_iff, not_or]
  tauto

/-- The product model has regular data iff `κ ≠ 0` (witness: all values one). -/
theorem prodModel_regular_nonempty_iff (κ : K) :
    (∃ v : Initial K, v.EightSlopeRegular (prodModel κ)) ↔ κ ≠ 0 := by
  simp only [prodModel_regular_iff]
  refine ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩, h, ?_⟩⟩
  simp [Initial.AllNonzero]

/-- The boundary case `κ = 0`: the nonzero symmetric polynomial `∏ fᵢ` has no regular
data, so regularity cannot be dropped from a classification statement. -/
theorem prodModel_zero_no_regular (v : Initial K) :
    ¬ v.EightSlopeRegular (prodModel (0 : K)) := by
  rw [prodModel_regular_iff]; exact fun h ↦ h.1 rfl

/-! ## The tetrahedral form (11) and the linear form (12) -/

/-- The tetrahedral model `f₁ f₂ f₃ f₇ − σ f₀ f₄ f₅ f₆` (odd product minus `σ` times even
product); Tsarev–Wolf (11) is `σ = ±1`. -/
def tetraModel (σ : K) (f : Fin 8 → K) : K := f 1 * f 2 * f 3 * f 7 - σ * (f 0 * f 4 * f 5 * f 6)

theorem tetraModel_multiAffine (σ : K) : MultiAffine (tetraModel σ) := by
  intro f i y
  fin_cases i <;> simp [tetraModel, update] <;> ring

theorem tetraModel_slope (σ a b c d e f g : K) :
    slope (tetraModel σ) (face a b c d e f g) = b * c * d := by
  simp [slope, tetraModel, face, update]

theorem tetraModel_solve (σ a b c d e f g : K) :
    solve (tetraModel σ) (face a b c d e f g) = σ * (a * e * f * g) / (b * c * d) := by
  rw [solve, tetraModel_slope]
  simp [tetraModel, face, update]

/-- The common top of the tetrahedral model, through the face shifted in direction 1. -/
theorem tetraModel_top₁ {σ : K} (hσ : σ ≠ 0) {v : Initial K} (hv : v.AllNonzero) :
    v.top₁ (tetraModel σ) = σ ^ 4 * v.x ^ 3 *
      (v.x₁₂ * v.x₁₃ * v.x₁₄ * v.x₂₃ * v.x₂₄ * v.x₃₄) / (v.x₁ * v.x₂ * v.x₃ * v.x₄) ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := hv
  simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, tetraModel_solve]
  field_simp

/-- **4D consistency of the tetrahedral model** on nonzero data, `σ ≠ 0`. -/
theorem tetraModel_agree {σ : K} (hσ : σ ≠ 0) {v : Initial K} (hv : v.AllNonzero) :
    v.Agree (tetraModel σ) := by
  obtain ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := hv
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, tetraModel_solve]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- Nonzero data lie in the eight-slope regular domain of the tetrahedral model (every
slope is a product of three initial values, so no condition on `σ` is needed). -/
theorem tetraModel_regular (σ : K) {v : Initial K} (hv : v.AllNonzero) :
    v.EightSlopeRegular (tetraModel σ) := by
  obtain ⟨h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := hv
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, tetraModel_slope]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]

/-- **4D consistency of Tsarev–Wolf (12)**: `∑_odd fᵥ − σ ∑_even fᵥ` with `σ² = 1`
agrees for all data. -/
theorem tw12_agree {σ : K} (hσ : σ ^ 2 = 1) (v : Initial K) :
    v.Agree (linear ![-σ, 1, 1, 1, -σ, -σ, -σ, 1]) :=
  linear_agree_of_rankOne _ (by simp) (by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linear_combination -hσ) v

/-! ## The Möbius orbit of the product form -/

/-- The Möbius map `x ↦ (u x + u')/(w x + w')`. -/
def mobRatio (u u' w w' x : K) : K := (u * x + u') / (w * x + w')

/-- The two-power model `a ∏ (u fᵢ + u') + b ∏ (w fᵢ + w')`: the product model
`P_{-b/a}` transported by `mobRatio u u' w w'`, with denominators cleared. -/
def twoPower (a b u u' w w' : K) (f : Fin 8 → K) : K :=
  a * ∏ i, (u * f i + u') + b * ∏ i, (w * f i + w')

/-- The face condition for the two-power model: both Möbius numerator and denominator
are nonzero at the seven given entries, and the slope is nonzero. -/
def twoPowerReg (a b u u' w w' : K) (F : Fin 8 → K) : Prop :=
  (∀ j : Fin 7, u * F j.castSucc + u' ≠ 0 ∧ w * F j.castSucc + w' ≠ 0) ∧
    slope (twoPower a b u u' w w') F ≠ 0

/-- `mobRatio` is injective where its denominator is nonzero, if `u w' − u' w ≠ 0`. -/
theorem mobRatio_injOn {u u' w w' : K} (hdet : u * w' - u' * w ≠ 0) :
    Set.InjOn (mobRatio u u' w w') {y | w * y + w' ≠ 0} := by
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  simp only [mobRatio, div_eq_div_iff hx hy] at hxy
  have : (u * w' - u' * w) * (x - y) = 0 := by linear_combination hxy
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hdet
  · exact sub_eq_zero.mp h

private theorem prod_affine_update (u u' : K) (f : Fin 8 → K) (i : Fin 8) (y : K) :
    ∏ j : Fin 8, (u * update f i y j + u') =
      (u * y + u') * ∏ j ∈ Finset.univ.erase i, (u * f j + u') := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

theorem twoPower_multiAffine (a b u u' w w' : K) : MultiAffine (twoPower a b u u' w w') := by
  intro f i y
  simp only [twoPower, prod_affine_update]
  ring

theorem twoPower_slope (a b u u' w w' p q r s t m n : K) :
    slope (twoPower a b u u' w w') (face p q r s t m n) =
      a * ((u * p + u') * (u * q + u') * (u * r + u') * (u * s + u') * (u * t + u') *
          (u * m + u') * (u * n + u')) * u +
        b * ((w * p + w') * (w * q + w') * (w * r + w') * (w * s + w') * (w * t + w') *
          (w * m + w') * (w * n + w')) * w := by
  simp [slope, twoPower, Fin.prod_univ_eight, face, update]
  ring

theorem twoPower_solve (a b u u' w w' p q r s t m n : K) :
    solve (twoPower a b u u' w w') (face p q r s t m n) =
      -(a * ((u * p + u') * (u * q + u') * (u * r + u') * (u * s + u') * (u * t + u') *
          (u * m + u') * (u * n + u')) * u' +
        b * ((w * p + w') * (w * q + w') * (w * r + w') * (w * s + w') * (w * t + w') *
          (w * m + w') * (w * n + w')) * w') /
      (a * ((u * p + u') * (u * q + u') * (u * r + u') * (u * s + u') * (u * t + u') *
          (u * m + u') * (u * n + u')) * u +
        b * ((w * p + w') * (w * q + w') * (w * r + w') * (w * s + w') * (w * t + w') *
          (w * m + w') * (w * n + w')) * w) := by
  rw [solve, twoPower_slope]
  congr 2
  simp [twoPower, Fin.prod_univ_eight, face, update]
  ring

/-- The scalar core of the conjugacy: the root `y = −(A u' + B w')/(A u + B w)` of
`A (u y + u') + B (w y + w') = 0` has nonzero Möbius denominator and `ρ y = −B/A`. -/
private theorem mob_root {A B u u' w w' : K} (hA : A ≠ 0) (hdet : u * w' - u' * w ≠ 0)
    (hs : A * u + B * w ≠ 0) :
    w * (-(A * u' + B * w') / (A * u + B * w)) + w' ≠ 0 ∧
      mobRatio u u' w w' (-(A * u' + B * w') / (A * u + B * w)) = -B / A := by
  have hden : w * (-(A * u' + B * w') / (A * u + B * w)) + w' =
      A * (u * w' - u' * w) / (A * u + B * w) := by
    rw [mul_div_assoc', div_add' _ _ _ hs]; congr 1; ring
  have hnum : u * (-(A * u' + B * w') / (A * u + B * w)) + u' =
      -B * (u * w' - u' * w) / (A * u + B * w) := by
    rw [mul_div_assoc', div_add' _ _ _ hs]; congr 1; ring
  have hne : A * (u * w' - u' * w) / (A * u + B * w) ≠ 0 :=
    div_ne_zero (mul_ne_zero hA hdet) hs
  refine ⟨hden ▸ hne, ?_⟩
  rw [mobRatio, hden, hnum, div_div_div_cancel_right₀ hs, mul_div_mul_right _ _ hdet]

private theorem mobEntries_face {u u' w w' p q r s t m n : K}
    (h : ∀ j : Fin 7, u * face p q r s t m n j.castSucc + u' ≠ 0 ∧
      w * face p q r s t m n j.castSucc + w' ≠ 0) :
    (u * p + u' ≠ 0 ∧ w * p + w' ≠ 0) ∧ (u * q + u' ≠ 0 ∧ w * q + w' ≠ 0) ∧
      (u * r + u' ≠ 0 ∧ w * r + w' ≠ 0) ∧ (u * s + u' ≠ 0 ∧ w * s + w' ≠ 0) ∧
      (u * t + u' ≠ 0 ∧ w * t + w' ≠ 0) ∧ (u * m + u' ≠ 0 ∧ w * m + w' ≠ 0) ∧
      (u * n + u' ≠ 0 ∧ w * n + w' ≠ 0) :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

/-- On a face satisfying `twoPowerReg`, the solved value has nonzero Möbius denominator. -/
theorem twoPower_solve_den {a b u u' w w' : K} (ha : a ≠ 0) (hdet : u * w' - u' * w ≠ 0)
    {p q r s t m n : K} (h : twoPowerReg a b u u' w w' (face p q r s t m n)) :
    w * solve (twoPower a b u u' w w') (face p q r s t m n) + w' ≠ 0 := by
  obtain ⟨⟨hp, -⟩, ⟨hq, -⟩, ⟨hr, -⟩, ⟨hs, -⟩, ⟨ht, -⟩, ⟨hm, -⟩, ⟨hn, -⟩⟩ :=
    mobEntries_face h.1
  have hslope := h.2
  rw [twoPower_slope] at hslope
  rw [twoPower_solve]
  exact (mob_root (mul_ne_zero ha (by simp [*])) hdet hslope).1

/-- **The two-power model is conjugate to the product model** `P_{-b/a}` by
`mobRatio u u' w w'` on faces satisfying `twoPowerReg`. -/
theorem twoPower_solveConj {a b u u' w w' : K} (ha : a ≠ 0) (hdet : u * w' - u' * w ≠ 0) :
    SolveConj (twoPower a b u u' w w') (prodModel (-b / a)) (mobRatio u u' w w')
      (twoPowerReg a b u u' w w') := by
  intro p q r s t m n h
  obtain ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩, ⟨hr, hr'⟩, ⟨hs, hs'⟩, ⟨ht, ht'⟩, ⟨hm, hm'⟩, ⟨hn, hn'⟩⟩ :=
    mobEntries_face h.1
  have hslope := h.2
  rw [twoPower_slope] at hslope
  rw [twoPower_solve, (mob_root (mul_ne_zero ha (by simp [*])) hdet hslope).2,
    prodModel_solve]
  simp only [mobRatio]
  field_simp

/-- **4D consistency of the Möbius orbit of (10)**: the two-power model agrees on data
satisfying `twoPowerReg` on all eight faces, if `a b ≠ 0` and `u w' − u' w ≠ 0`. -/
theorem twoPower_agree {a b u u' w w' : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdet : u * w' - u' * w ≠ 0) {v : Initial K}
    (hR : v.FacesSat (twoPower a b u u' w w') (twoPowerReg a b u u' w w')) :
    v.Agree (twoPower a b u u' w w') := by
  have hR' := hR
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hR'
  refine Initial.agree_of_solveConj (twoPower_solveConj ha hdet) hR (mobRatio_injOn hdet)
    (twoPower_solve_den ha hdet u1) (twoPower_solve_den ha hdet u2)
    (twoPower_solve_den ha hdet u3) (twoPower_solve_den ha hdet u4)
    (prodModel_agree (div_ne_zero (neg_ne_zero.mpr hb) ha) ?_)
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h12, h12'⟩, ⟨h13, h13'⟩, ⟨h23, h23'⟩⟩ :=
    mobEntries_face l1.1
  obtain ⟨-, -, -, ⟨h4, h4'⟩, -, ⟨h14, h14'⟩, ⟨h24, h24'⟩⟩ := mobEntries_face l2.1
  obtain ⟨-, -, -, -, -, -, ⟨h34, h34'⟩⟩ := mobEntries_face l3.1
  simp only [Initial.AllNonzero, Initial.map, mobRatio]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact div_ne_zero ‹_› ‹_›

/-- The all-three initial datum over `ℚ`. -/
def threeData : Initial ℚ := ⟨3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3⟩

/-- **A nonempty regular domain for a genuine Möbius image of (10).** For
`∏ (fᵢ + 1) − ∏ (fᵢ − 1)` (`ρ x = (x + 1)/(x − 1)`, determinant `−2`, `w = 1 ≠ 0`) the
all-three datum satisfies the face conditions on all eight faces; hence it agrees and
lies in the eight-slope regular domain. -/
theorem twoPower_regular_nonempty :
    threeData.FacesSat (twoPower 1 (-1) 1 1 1 (-1)) (twoPowerReg 1 (-1) 1 1 1 (-1)) ∧
      threeData.Agree (twoPower 1 (-1) 1 1 1 (-1)) ∧
      threeData.EightSlopeRegular (twoPower 1 (-1) 1 1 1 (-1)) := by
  have hl : solve (twoPower (1 : ℚ) (-1) 1 1 1 (-1)) (face 3 3 3 3 3 3 3) = -129 / 127 := by
    rw [twoPower_solve]; norm_num
  have h123 : threeData.x₁₂₃ (twoPower 1 (-1) 1 1 1 (-1)) = -129 / 127 := hl
  have h124 : threeData.x₁₂₄ (twoPower 1 (-1) 1 1 1 (-1)) = -129 / 127 := hl
  have h134 : threeData.x₁₃₄ (twoPower 1 (-1) 1 1 1 (-1)) = -129 / 127 := hl
  have h234 : threeData.x₂₃₄ (twoPower 1 (-1) 1 1 1 (-1)) = -129 / 127 := hl
  have hlow : twoPowerReg (1 : ℚ) (-1) 1 1 1 (-1) (face 3 3 3 3 3 3 3) :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [face], by rw [twoPower_slope]; norm_num⟩
  have hup : twoPowerReg (1 : ℚ) (-1) 1 1 1 (-1) (face 3 3 3 3 (-129 / 127) (-129 / 127)
      (-129 / 127)) :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [face], by rw [twoPower_slope]; norm_num⟩
  have hR : threeData.FacesSat (twoPower 1 (-1) 1 1 1 (-1)) (twoPowerReg 1 (-1) 1 1 1 (-1)) := by
    simp only [Initial.FacesSat, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, h123, h124, h134, h234]
    exact ⟨hlow, hlow, hlow, hlow, hup, hup, hup, hup⟩
  refine ⟨hR, twoPower_agree one_ne_zero (by norm_num) (by norm_num) hR, ?_⟩
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hR
  exact ⟨l1.2, l2.2, l3.2, l4.2, u1.2, u2.2, u3.2, u4.2⟩

/-! ## The Möbius orbit of the tetrahedral form -/

/-- The tetrahedral model `T_σ` transported by `mobRatio u u' w w'`, denominators cleared:
`a ∏_odd (u f + u') ∏_even (w f + w') − σ a ∏_odd (w f + w') ∏_even (u f + u')`. -/
def tetraPower (a σ u u' w w' : K) (f : Fin 8 → K) : K :=
  a * ((u * f 1 + u') * (u * f 2 + u') * (u * f 3 + u') * (u * f 7 + u') *
      ((w * f 0 + w') * (w * f 4 + w') * (w * f 5 + w') * (w * f 6 + w'))) -
    σ * a * ((w * f 1 + w') * (w * f 2 + w') * (w * f 3 + w') * (w * f 7 + w') *
      ((u * f 0 + u') * (u * f 4 + u') * (u * f 5 + u') * (u * f 6 + u')))

/-- The face condition for the tetrahedral Möbius model (as `twoPowerReg`). -/
def tetraPowerReg (a σ u u' w w' : K) (F : Fin 8 → K) : Prop :=
  (∀ j : Fin 7, u * F j.castSucc + u' ≠ 0 ∧ w * F j.castSucc + w' ≠ 0) ∧
    slope (tetraPower a σ u u' w w') F ≠ 0

private theorem prod_affine_update_vec (c d : Fin 8 → K) (f : Fin 8 → K) (i : Fin 8) (y : K) :
    ∏ j : Fin 8, (c j * update f i y j + d j) =
      (c i * y + d i) * ∏ j ∈ Finset.univ.erase i, (c j * f j + d j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem tetraPower_eq_prod (a σ u u' w w' : K) (f : Fin 8 → K) :
    tetraPower a σ u u' w w' f =
      a * ∏ j : Fin 8, ((![w, u, u, u, w, w, w, u] : Fin 8 → K) j * f j +
          (![w', u', u', u', w', w', w', u'] : Fin 8 → K) j) -
        σ * a * ∏ j : Fin 8, ((![u, w, w, w, u, u, u, w] : Fin 8 → K) j * f j +
          (![u', w', w', w', u', u', u', w'] : Fin 8 → K) j) := by
  simp only [tetraPower, Fin.prod_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  generalize u * f 0 + u' = u0; generalize u * f 1 + u' = u1
  generalize u * f 2 + u' = u2; generalize u * f 3 + u' = u3
  generalize u * f 4 + u' = u4; generalize u * f 5 + u' = u5
  generalize u * f 6 + u' = u6; generalize u * f 7 + u' = u7
  generalize w * f 0 + w' = w0; generalize w * f 1 + w' = w1
  generalize w * f 2 + w' = w2; generalize w * f 3 + w' = w3
  generalize w * f 4 + w' = w4; generalize w * f 5 + w' = w5
  generalize w * f 6 + w' = w6; generalize w * f 7 + w' = w7
  ring

theorem tetraPower_multiAffine (a σ u u' w w' : K) :
    MultiAffine (tetraPower a σ u u' w w') := by
  intro f i y
  simp only [tetraPower_eq_prod, prod_affine_update_vec]
  ring

theorem tetraPower_slope (a σ u u' w w' p q r s t m n : K) :
    slope (tetraPower a σ u u' w w') (face p q r s t m n) =
      a * ((u * q + u') * (u * r + u') * (u * s + u') *
          ((w * p + w') * (w * t + w') * (w * m + w') * (w * n + w'))) * u +
        -σ * a * ((w * q + w') * (w * r + w') * (w * s + w') *
          ((u * p + u') * (u * t + u') * (u * m + u') * (u * n + u'))) * w := by
  simp [slope, tetraPower, face, update]
  ring

theorem tetraPower_solve (a σ u u' w w' p q r s t m n : K) :
    solve (tetraPower a σ u u' w w') (face p q r s t m n) =
      -(a * ((u * q + u') * (u * r + u') * (u * s + u') *
          ((w * p + w') * (w * t + w') * (w * m + w') * (w * n + w'))) * u' +
        -σ * a * ((w * q + w') * (w * r + w') * (w * s + w') *
          ((u * p + u') * (u * t + u') * (u * m + u') * (u * n + u'))) * w') /
      (a * ((u * q + u') * (u * r + u') * (u * s + u') *
          ((w * p + w') * (w * t + w') * (w * m + w') * (w * n + w'))) * u +
        -σ * a * ((w * q + w') * (w * r + w') * (w * s + w') *
          ((u * p + u') * (u * t + u') * (u * m + u') * (u * n + u'))) * w) := by
  rw [solve, tetraPower_slope]
  congr 2
  simp [tetraPower, face, update]
  ring

/-- On a face satisfying `tetraPowerReg`, the solved value has nonzero Möbius denominator. -/
theorem tetraPower_solve_den {a σ u u' w w' : K} (ha : a ≠ 0) (hdet : u * w' - u' * w ≠ 0)
    {p q r s t m n : K} (h : tetraPowerReg a σ u u' w w' (face p q r s t m n)) :
    w * solve (tetraPower a σ u u' w w') (face p q r s t m n) + w' ≠ 0 := by
  obtain ⟨⟨-, hp⟩, ⟨hq, -⟩, ⟨hr, -⟩, ⟨hs, -⟩, ⟨-, ht⟩, ⟨-, hm⟩, ⟨-, hn⟩⟩ :=
    mobEntries_face h.1
  have hslope := h.2
  rw [tetraPower_slope] at hslope
  rw [tetraPower_solve]
  exact (mob_root (mul_ne_zero ha (by simp [*])) hdet hslope).1

/-- The tetrahedral Möbius model is conjugate to `T_σ` by `mobRatio u u' w w'`. -/
theorem tetraPower_solveConj {a σ u u' w w' : K} (ha : a ≠ 0)
    (hdet : u * w' - u' * w ≠ 0) :
    SolveConj (tetraPower a σ u u' w w') (tetraModel σ) (mobRatio u u' w w')
      (tetraPowerReg a σ u u' w w') := by
  intro p q r s t m n h
  obtain ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩, ⟨hr, hr'⟩, ⟨hs, hs'⟩, ⟨ht, ht'⟩, ⟨hm, hm'⟩, ⟨hn, hn'⟩⟩ :=
    mobEntries_face h.1
  have hslope := h.2
  rw [tetraPower_slope] at hslope
  rw [tetraPower_solve, (mob_root (mul_ne_zero ha (by simp [*])) hdet hslope).2,
    tetraModel_solve]
  simp only [mobRatio]
  field_simp

/-- **4D consistency of the Möbius orbit of (11)** on data satisfying `tetraPowerReg` on
all eight faces, if `a σ ≠ 0` and `u w' − u' w ≠ 0`. -/
theorem tetraPower_agree {a σ u u' w w' : K} (ha : a ≠ 0) (hσ : σ ≠ 0)
    (hdet : u * w' - u' * w ≠ 0) {v : Initial K}
    (hR : v.FacesSat (tetraPower a σ u u' w w') (tetraPowerReg a σ u u' w w')) :
    v.Agree (tetraPower a σ u u' w w') := by
  have hR' := hR
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hR'
  refine Initial.agree_of_solveConj (tetraPower_solveConj ha hdet) hR (mobRatio_injOn hdet)
    (tetraPower_solve_den ha hdet u1) (tetraPower_solve_den ha hdet u2)
    (tetraPower_solve_den ha hdet u3) (tetraPower_solve_den ha hdet u4)
    (tetraModel_agree hσ ?_)
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h12, h12'⟩, ⟨h13, h13'⟩, ⟨h23, h23'⟩⟩ :=
    mobEntries_face l1.1
  obtain ⟨-, -, -, ⟨h4, h4'⟩, -, ⟨h14, h14'⟩, ⟨h24, h24'⟩⟩ := mobEntries_face l2.1
  obtain ⟨-, -, -, -, -, -, ⟨h34, h34'⟩⟩ := mobEntries_face l3.1
  simp only [Initial.AllNonzero, Initial.map, mobRatio]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact div_ne_zero ‹_› ‹_›

end IntegrableSystems.CubeType
