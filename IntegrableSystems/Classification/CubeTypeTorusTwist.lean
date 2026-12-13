module

public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport
public import IntegrableSystems.Classification.CubeTypeN2Cover
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The lattice torus preserves generic agreement of homogeneous rules

For `μ ≠ 0` let `weightChar μ = (1, μ, μ, μ, μ², μ², μ², μ³)` (the power `μ^{|v|}` of the local
vertex weight). For a multi-affine `Q` which is homogeneous of some degree `m`
(`Q (t f) = t^m Q f`), the value twist `f ↦ Q (μ^{|v|} f_v)` preserves and reflects generic
agreement (`genericAgree_torusTwist_iff`). This is the four-dimensional gauge
`x_u ↦ μ^{|u|} x_u`: a lower cube sees the twisted rule unchanged, an upper cube sees it up to the
scalar `μ^m` and the extra factor `μ`.

Polynomial form: `torus μ P` substitutes `X v ↦ μ^{|v|} X v`; for a multi-affine homogeneous
polynomial and `μ ≠ 0`, `GenericAgree (evalP (torus μ P)) ↔ GenericAgree (evalP P)`
(`genericAgree_torus_iff`).

The torus is **not** part of the declared relation `U0DeclEquiv` (except `μ = -1`, the
checkerboard twist). Scope: a GA symmetry of homogeneous rules; no classification, no O2 or
BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-- The weight character `μ^{|v|}` in the local vertex order `000, 100, 010, 001, 110, 101, 011,
111`. -/
def weightChar (μ : K) : Fin 8 → K := ![1, μ, μ, μ, μ ^ 2, μ ^ 2, μ ^ 2, μ ^ 3]

namespace TorusTwist

/-- The data scaling `v_u ↦ c^{|u|} v_u` on the eleven initial values. -/
def scaleData (c : K) (v : Initial K) : Initial K :=
  ⟨v.x, c * v.x₁, c * v.x₂, c * v.x₃, c * v.x₄, c ^ 2 * v.x₁₂, c ^ 2 * v.x₁₃, c ^ 2 * v.x₁₄,
    c ^ 2 * v.x₂₃, c ^ 2 * v.x₂₄, c ^ 2 * v.x₃₄⟩

variable {μ : K}

private theorem lower_eq (hμ : μ ≠ 0) (Q : (Fin 8 → K) → K) (p q r s t m n y : K) :
    twist (weightChar μ) Q
        (update (face p (μ⁻¹ * q) (μ⁻¹ * r) (μ⁻¹ * s) (μ⁻¹ ^ 2 * t) (μ⁻¹ ^ 2 * m)
          (μ⁻¹ ^ 2 * n)) 7 y) =
      Q (update (face p q r s t m n) 7 (μ ^ 3 * y)) := by
  simp only [twist]
  congr 1
  ext j
  fin_cases j <;> simp [weightChar, face, update] <;> field_simp

private theorem upper_eq (hμ : μ ≠ 0) {Q : (Fin 8 → K) → K} {d : ℕ}
    (hhom : ∀ (a : K) (f : Fin 8 → K), Q (fun j ↦ a * f j) = a ^ d * Q f)
    (p q r s t m n y : K) :
    twist (weightChar μ) Q
        (update (face (μ⁻¹ * p) (μ⁻¹ ^ 2 * q) (μ⁻¹ ^ 2 * r) (μ⁻¹ ^ 2 * s) (μ⁻¹ ^ 3 * t)
          (μ⁻¹ ^ 3 * m) (μ⁻¹ ^ 3 * n)) 7 y) =
      μ⁻¹ ^ d * Q (update (face p q r s t m n) 7 (μ ^ 4 * y)) := by
  rw [← hhom]
  simp only [twist]
  congr 1
  ext j
  fin_cases j <;> simp [weightChar, face, update] <;> field_simp

private theorem lower_slope (hμ : μ ≠ 0) {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (p q r s t m n : K) :
    slope (twist (weightChar μ) Q)
        (face p (μ⁻¹ * q) (μ⁻¹ * r) (μ⁻¹ * s) (μ⁻¹ ^ 2 * t) (μ⁻¹ ^ 2 * m) (μ⁻¹ ^ 2 * n)) =
      μ ^ 3 * slope Q (face p q r s t m n) := by
  rw [slope, slope, lower_eq hμ, lower_eq hμ, mul_zero, mul_one, hQ _ 7 (μ ^ 3)]
  ring

private theorem lower_solve (hμ : μ ≠ 0) {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (p q r s t m n : K) :
    solve (twist (weightChar μ) Q)
        (face p (μ⁻¹ * q) (μ⁻¹ * r) (μ⁻¹ * s) (μ⁻¹ ^ 2 * t) (μ⁻¹ ^ 2 * m) (μ⁻¹ ^ 2 * n)) =
      μ⁻¹ ^ 3 * solve Q (face p q r s t m n) := by
  rw [solve, solve, lower_slope hμ hQ, lower_eq hμ, mul_zero, inv_pow, ← div_eq_inv_mul,
    div_div, mul_comm (slope _ _)]

private theorem upper_slope (hμ : μ ≠ 0) {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {d : ℕ}
    (hhom : ∀ (a : K) (f : Fin 8 → K), Q (fun j ↦ a * f j) = a ^ d * Q f)
    (p q r s t m n : K) :
    slope (twist (weightChar μ) Q)
        (face (μ⁻¹ * p) (μ⁻¹ ^ 2 * q) (μ⁻¹ ^ 2 * r) (μ⁻¹ ^ 2 * s) (μ⁻¹ ^ 3 * t)
          (μ⁻¹ ^ 3 * m) (μ⁻¹ ^ 3 * n)) =
      μ⁻¹ ^ d * μ ^ 4 * slope Q (face p q r s t m n) := by
  rw [slope, slope, upper_eq hμ hhom, upper_eq hμ hhom, mul_zero, mul_one, hQ _ 7 (μ ^ 4)]
  ring

private theorem upper_solve (hμ : μ ≠ 0) {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {d : ℕ}
    (hhom : ∀ (a : K) (f : Fin 8 → K), Q (fun j ↦ a * f j) = a ^ d * Q f)
    (p q r s t m n : K) :
    solve (twist (weightChar μ) Q)
        (face (μ⁻¹ * p) (μ⁻¹ ^ 2 * q) (μ⁻¹ ^ 2 * r) (μ⁻¹ ^ 2 * s) (μ⁻¹ ^ 3 * t)
          (μ⁻¹ ^ 3 * m) (μ⁻¹ ^ 3 * n)) =
      μ⁻¹ ^ 4 * solve Q (face p q r s t m n) := by
  have hd : (μ⁻¹ : K) ^ d ≠ 0 := pow_ne_zero _ (inv_ne_zero hμ)
  rw [solve, solve, upper_slope hμ hQ hhom, upper_eq hμ hhom, mul_zero]
  field_simp

/-- The scaled datum is good for the twist iff the datum is good for `Q`. -/
theorem scale_good (hμ : μ ≠ 0) {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {d : ℕ}
    (hhom : ∀ (a : K) (f : Fin 8 → K), Q (fun j ↦ a * f j) = a ^ d * Q f) (v : Initial K) :
    ((scaleData μ⁻¹ v).EightSlopeRegular (twist (weightChar μ) Q) ∧
        (scaleData μ⁻¹ v).Agree (twist (weightChar μ) Q)) ↔
      (v.EightSlopeRegular Q ∧ v.Agree Q) := by
  set R := twist (weightChar μ) Q
  set w := scaleData μ⁻¹ v
  have e123 : w.x₁₂₃ R = μ⁻¹ ^ 3 * v.x₁₂₃ Q := lower_solve hμ hQ _ _ _ _ _ _ _
  have e124 : w.x₁₂₄ R = μ⁻¹ ^ 3 * v.x₁₂₄ Q := lower_solve hμ hQ _ _ _ _ _ _ _
  have e134 : w.x₁₃₄ R = μ⁻¹ ^ 3 * v.x₁₃₄ Q := lower_solve hμ hQ _ _ _ _ _ _ _
  have e234 : w.x₂₃₄ R = μ⁻¹ ^ 3 * v.x₂₃₄ Q := lower_solve hμ hQ _ _ _ _ _ _ _
  have hl1 : slope R w.faceLower₁₂₃ = μ ^ 3 * slope Q v.faceLower₁₂₃ :=
    lower_slope hμ hQ _ _ _ _ _ _ _
  have hl2 : slope R w.faceLower₁₂₄ = μ ^ 3 * slope Q v.faceLower₁₂₄ :=
    lower_slope hμ hQ _ _ _ _ _ _ _
  have hl3 : slope R w.faceLower₁₃₄ = μ ^ 3 * slope Q v.faceLower₁₃₄ :=
    lower_slope hμ hQ _ _ _ _ _ _ _
  have hl4 : slope R w.faceLower₂₃₄ = μ ^ 3 * slope Q v.faceLower₂₃₄ :=
    lower_slope hμ hQ _ _ _ _ _ _ _
  have u1 : w.faceUpper₁ R = face (μ⁻¹ * v.x₁) (μ⁻¹ ^ 2 * v.x₁₂) (μ⁻¹ ^ 2 * v.x₁₃)
      (μ⁻¹ ^ 2 * v.x₁₄) (μ⁻¹ ^ 3 * v.x₁₂₃ Q) (μ⁻¹ ^ 3 * v.x₁₂₄ Q) (μ⁻¹ ^ 3 * v.x₁₃₄ Q) := by
    rw [Initial.faceUpper₁, e123, e124, e134]; rfl
  have u2 : w.faceUpper₂ R = face (μ⁻¹ * v.x₂) (μ⁻¹ ^ 2 * v.x₁₂) (μ⁻¹ ^ 2 * v.x₂₃)
      (μ⁻¹ ^ 2 * v.x₂₄) (μ⁻¹ ^ 3 * v.x₁₂₃ Q) (μ⁻¹ ^ 3 * v.x₁₂₄ Q) (μ⁻¹ ^ 3 * v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₂, e123, e124, e234]; rfl
  have u3 : w.faceUpper₃ R = face (μ⁻¹ * v.x₃) (μ⁻¹ ^ 2 * v.x₁₃) (μ⁻¹ ^ 2 * v.x₂₃)
      (μ⁻¹ ^ 2 * v.x₃₄) (μ⁻¹ ^ 3 * v.x₁₂₃ Q) (μ⁻¹ ^ 3 * v.x₁₃₄ Q) (μ⁻¹ ^ 3 * v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₃, e123, e134, e234]; rfl
  have u4 : w.faceUpper₄ R = face (μ⁻¹ * v.x₄) (μ⁻¹ ^ 2 * v.x₁₄) (μ⁻¹ ^ 2 * v.x₂₄)
      (μ⁻¹ ^ 2 * v.x₃₄) (μ⁻¹ ^ 3 * v.x₁₂₄ Q) (μ⁻¹ ^ 3 * v.x₁₃₄ Q) (μ⁻¹ ^ 3 * v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₄, e124, e134, e234]; rfl
  have hu1 : slope R (w.faceUpper₁ R) = μ⁻¹ ^ d * μ ^ 4 * slope Q (v.faceUpper₁ Q) := by
    rw [u1]; exact upper_slope hμ hQ hhom _ _ _ _ _ _ _
  have hu2 : slope R (w.faceUpper₂ R) = μ⁻¹ ^ d * μ ^ 4 * slope Q (v.faceUpper₂ Q) := by
    rw [u2]; exact upper_slope hμ hQ hhom _ _ _ _ _ _ _
  have hu3 : slope R (w.faceUpper₃ R) = μ⁻¹ ^ d * μ ^ 4 * slope Q (v.faceUpper₃ Q) := by
    rw [u3]; exact upper_slope hμ hQ hhom _ _ _ _ _ _ _
  have hu4 : slope R (w.faceUpper₄ R) = μ⁻¹ ^ d * μ ^ 4 * slope Q (v.faceUpper₄ Q) := by
    rw [u4]; exact upper_slope hμ hQ hhom _ _ _ _ _ _ _
  have ht1 : w.top₁ R = μ⁻¹ ^ 4 * v.top₁ Q := by
    rw [Initial.top₁, u1]; exact upper_solve hμ hQ hhom _ _ _ _ _ _ _
  have ht2 : w.top₂ R = μ⁻¹ ^ 4 * v.top₂ Q := by
    rw [Initial.top₂, u2]; exact upper_solve hμ hQ hhom _ _ _ _ _ _ _
  have ht3 : w.top₃ R = μ⁻¹ ^ 4 * v.top₃ Q := by
    rw [Initial.top₃, u3]; exact upper_solve hμ hQ hhom _ _ _ _ _ _ _
  have ht4 : w.top₄ R = μ⁻¹ ^ 4 * v.top₄ Q := by
    rw [Initial.top₄, u4]; exact upper_solve hμ hQ hhom _ _ _ _ _ _ _
  have h4 : (μ⁻¹ : K) ^ 4 ≠ 0 := pow_ne_zero _ (inv_ne_zero hμ)
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.Agree, hl1, hl2, hl3, hl4,
    hu1, hu2, hu3, hu4, ht1, ht2, ht3, ht4, ne_eq, mul_eq_zero, pow_eq_zero_iff', hμ,
    inv_eq_zero, false_and, false_or, mul_right_inj' h4]

/-- The coordinate weights `μ^{|u|}` of the eleven initial values. -/
def coordWeight (μ : K) : Fin 11 → K := ![1, μ, μ, μ, μ, μ ^ 2, μ ^ 2, μ ^ 2, μ ^ 2, μ ^ 2, μ ^ 2]

theorem scaleData_initialOfCoords (hμ : μ ≠ 0) (z : Fin 11 → K) :
    scaleData μ⁻¹ (initialOfCoords fun k ↦ coordWeight μ k * z k) = initialOfCoords z := by
  simp only [scaleData, initialOfCoords, coordWeight]
  congr 1 <;> simp <;> field_simp

theorem coordWeight_ne_zero (hμ : μ ≠ 0) (k : Fin 11) : coordWeight μ k ≠ 0 := by
  fin_cases k <;> simp [coordWeight, hμ]

/-- Generic agreement transported along a coordinate scaling of the initial data. -/
theorem genericAgree_of_coordScale [Infinite K] {Q R : (Fin 8 → K) → K} {t : Fin 11 → K}
    (ht : ∀ k, t k ≠ 0)
    (hkey : ∀ z : Fin 11 → K, ((initialOfCoords z).EightSlopeRegular R ∧
        (initialOfCoords z).Agree R) ↔
      ((initialOfCoords fun k ↦ t k * z k).EightSlopeRegular Q ∧
        (initialOfCoords fun k ↦ t k * z k).Agree Q))
    (h : GenericAgree Q) : GenericAgree R := by
  obtain ⟨g, hg0, hgz⟩ := h
  have hev : ∀ (z : Fin 11 → K) (p : MvPolynomial (Fin 11) K),
      eval z (bind₁ (fun k ↦ C (t k) * X k) p) = eval (fun k ↦ t k * z k) p := by
    intro z p
    rw [show MvPolynomial.eval z = eval₂Hom (RingHom.id K) z from rfl, eval₂Hom_bind₁]
    simp
  refine ⟨bind₁ (fun k ↦ C (t k) * X k) g, fun h0 ↦ hg0 ?_, fun z hz ↦ ?_⟩
  · refine MvPolynomial.funext fun y ↦ ?_
    have := hev (fun k ↦ (t k)⁻¹ * y k) g
    rw [h0, map_zero, show (fun k ↦ t k * ((t k)⁻¹ * y k)) = y from
      funext fun k ↦ by rw [← mul_assoc, mul_inv_cancel₀ (ht k), one_mul]] at this
    rw [map_zero, ← this]
  · rw [hev] at hz
    exact (hkey z).mpr (hgz _ hz)

/-- One direction: the twist of a GA homogeneous rule is GA. -/
theorem genericAgree_twist_of [Infinite K] (hμ : μ ≠ 0) {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) {d : ℕ}
    (hhom : ∀ (a : K) (f : Fin 8 → K), Q (fun j ↦ a * f j) = a ^ d * Q f)
    (h : GenericAgree Q) : GenericAgree (twist (weightChar μ) Q) := by
  refine genericAgree_of_coordScale (coordWeight_ne_zero hμ) (fun z ↦ ?_) h
  rw [← scale_good hμ hQ hhom, scaleData_initialOfCoords hμ]

theorem twist_twist_inv (hμ : μ ≠ 0) (Q : (Fin 8 → K) → K) :
    twist (weightChar μ⁻¹) (twist (weightChar μ) Q) = Q := by
  funext f
  simp only [twist]
  congr 1
  ext j
  fin_cases j <;> simp [weightChar] <;> field_simp

end TorusTwist

open TorusTwist in
/-- **The lattice torus preserves and reflects generic agreement** of a multi-affine rule which
is homogeneous of some degree, over an infinite field, for every `μ ≠ 0`. -/
theorem genericAgree_torusTwist_iff [Infinite K] {μ : K} (hμ : μ ≠ 0)
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {d : ℕ}
    (hhom : ∀ (a : K) (f : Fin 8 → K), Q (fun j ↦ a * f j) = a ^ d * Q f) :
    GenericAgree (twist (weightChar μ) Q) ↔ GenericAgree Q := by
  refine ⟨fun h ↦ ?_, genericAgree_twist_of hμ hQ hhom⟩
  have hR : MultiAffine (twist (weightChar μ) Q) := multiAffine_twist _ hQ
  have hRhom : ∀ (a : K) (f : Fin 8 → K),
      twist (weightChar μ) Q (fun j ↦ a * f j) = a ^ d * twist (weightChar μ) Q f := by
    intro a f
    simp only [twist]
    rw [← hhom]
    congr 1
    ext j
    ring
  have := genericAgree_twist_of (inv_ne_zero hμ) hR hRhom h
  rwa [twist_twist_inv hμ] at this

/-! ## Polynomial form -/

/-- The torus substitution `X v ↦ μ^{|v|} X v`. -/
noncomputable def torus (μ : K) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  bind₁ (fun v ↦ C (weightChar μ v) * X v) P

theorem evalP_torus (μ : K) (P : MvPolynomial (Fin 8) K) :
    evalP (torus μ P) = twist (weightChar μ) (evalP P) := by
  funext f
  simp only [evalP, torus, twist]
  rw [show MvPolynomial.eval f = eval₂Hom (RingHom.id K) f from rfl, eval₂Hom_bind₁]
  simp only [map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.id_apply]
  rfl

private theorem eval_smul_of_isHomogeneous {F : MvPolynomial (Fin 8) K} {n : ℕ}
    (hF : F.IsHomogeneous n) (t : K) (x : Fin 8 → K) :
    eval (fun k ↦ t * x k) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg := hF.degree_eq_sum_deg_support hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdeg]
  ring

/-- **Torus invariance, polynomial form.** Over an infinite field, for a multi-affine polynomial
homogeneous of degree `d` and `μ ≠ 0`, the torus substitution `X v ↦ μ^{|v|} X v` preserves and
reflects generic agreement. -/
theorem genericAgree_torus_iff [Infinite K] {μ : K} (hμ : μ ≠ 0) {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {d : ℕ} (hh : P.IsHomogeneous d) :
    GenericAgree (evalP (torus μ P)) ↔ GenericAgree (evalP P) := by
  rw [evalP_torus]
  exact genericAgree_torusTwist_iff hμ (multiAffine_evalP hP)
    fun a f ↦ eval_smul_of_isHomogeneous hh a f

end IntegrableSystems.CubeType
