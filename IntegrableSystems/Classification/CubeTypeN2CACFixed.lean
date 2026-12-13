module

public import IntegrableSystems.Classification.BollCornerDet
public import IntegrableSystems.Classification.CubeTypeN2CACTetra

/-!
# S3.N2-CAC necessity, first stratum: single equations with constant slope

Blueprint chapter `Classification_CubeTypeN2CACFixed`.

* `single_C_mul_regular_iff`, `single_C_mul_consistent_iff`, `single_C_mul_tetrahedron_iff`:
  a nonzero scalar factor changes neither the regular domain, nor the lower values and tops, of
  a single system.
* `q4Slope_of_slotSlopePoly_eq_C`, `single_regular_of_slotSlopePoly_eq_C`: if the last-slot slope
  polynomial of `q` is a nonzero constant `κ`, every slope is `κ` and every datum is regular.
* `single_consistent_affine_of_slope_const`: over an infinite field, a multi-affine `q` with
  constant last-slot slope `κ ≠ 0` and consistent single system is `κ` times the affine rule
  `affQuad α β (-(αβ)) δ`, in every characteristic.
* `single_consistent_iff_of_slope_const`, `single_tetrahedron_iff_of_slope_const`,
  `single_slope_const_full_vars`: the resulting iff on this stratum, its tetrahedron type, and
  the full-support case (`α β ≠ 0`, tetrahedron iff `α + β = 0`).

Scope: necessity on the constant-slope stratum only. No claim that other consistent `q` reduce
to it (common-Möbius cover unproved); not a CAC, N2 or O2 classification, and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Scalar multiples -/

private theorem q4Slope_C_mul' (κ : K) (q : MvPolynomial (Fin 4) K) (a b c : K) :
    q4Slope (C κ * q) a b c = κ * q4Slope q a b c := by
  simp only [q4Slope, map_mul, eval_C]
  ring

private theorem q4Solve_C_mul' {κ : K} (hκ : κ ≠ 0) (q : MvPolynomial (Fin 4) K) (a b c : K) :
    q4Solve (C κ * q) a b c = q4Solve q a b c := by
  rw [q4Solve, q4Slope_C_mul', map_mul, eval_C, ← mul_neg, mul_div_mul_left _ _ hκ, q4Solve]

private theorem single_C_mul_lower {κ : K} (hκ : κ ≠ 0) (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single (C κ * q)).x₁₂ = (BollSystem.single q).x₁₂ ∧
      (BollSystem.single (C κ * q)).x₁₃ = (BollSystem.single q).x₁₃ ∧
      (BollSystem.single (C κ * q)).x₂₃ = (BollSystem.single q).x₂₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> funext d <;>
    simp only [BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single,
      q4Solve_C_mul' hκ]

private theorem single_C_mul_topA {κ : K} (hκ : κ ≠ 0) (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single (C κ * q)).topA = (BollSystem.single q).topA := by
  funext d
  simp only [BollSystem.topA, BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single,
    q4Solve_C_mul' hκ]

private theorem single_C_mul_topB {κ : K} (hκ : κ ≠ 0) (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single (C κ * q)).topB = (BollSystem.single q).topB := by
  funext d
  simp only [BollSystem.topB, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.single,
    q4Solve_C_mul' hκ]

private theorem single_C_mul_topC {κ : K} (hκ : κ ≠ 0) (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single (C κ * q)).topC = (BollSystem.single q).topC := by
  funext d
  simp only [BollSystem.topC, BollSystem.x₁₂, BollSystem.x₂₃, BollSystem.single,
    q4Solve_C_mul' hκ]

/-- A nonzero scalar factor does not change the regular domain of a single system.
Project-local. -/
theorem single_C_mul_regular_iff {κ : K} (hκ : κ ≠ 0) (q : MvPolynomial (Fin 4) K)
    (d : Fin 4 → K) :
    (BollSystem.single (C κ * q)).Regular d ↔ (BollSystem.single q).Regular d := by
  obtain ⟨h12, h13, h23⟩ := single_C_mul_lower hκ q
  simp only [BollSystem.Regular, h12, h13, h23]
  simp only [BollSystem.single, q4Slope_C_mul', mul_ne_zero_iff, hκ, ne_eq, not_false_eq_true,
    true_and]

/-- A nonzero scalar factor does not change consistency of a single system. Project-local. -/
theorem single_C_mul_consistent_iff {κ : K} (hκ : κ ≠ 0) (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single (C κ * q)).Consistent ↔ (BollSystem.single q).Consistent := by
  simp only [BollSystem.Consistent, single_C_mul_regular_iff hκ, single_C_mul_topA hκ,
    single_C_mul_topB hκ, single_C_mul_topC hκ]

/-- A nonzero scalar factor does not change the tetrahedron property of a single system.
Project-local. -/
theorem single_C_mul_tetrahedron_iff {κ : K} (hκ : κ ≠ 0) (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single (C κ * q)).Tetrahedron ↔ (BollSystem.single q).Tetrahedron := by
  obtain ⟨h12, h13, h23⟩ := single_C_mul_lower hκ q
  simp only [BollSystem.Tetrahedron, single_C_mul_regular_iff hκ, single_C_mul_topA hκ, h12,
    h13, h23]

/-! ## Constant slope -/

omit [Field K] in
private theorem update_three'' (a b c t y : K) :
    Function.update ![a, b, c, t] 3 y = ![a, b, c, y] := by
  funext j
  fin_cases j <;> rfl

/-- If the last-slot slope polynomial of `q` is the constant `κ`, every last-slot slope of `q`
is `κ`. Project-local. -/
theorem q4Slope_of_slotSlopePoly_eq_C (q : MvPolynomial (Fin 4) K) {κ : K}
    (hP : slotSlopePoly q 3 = C κ) (a b c : K) : q4Slope q a b c = κ := by
  have h := eval_slotSlopePoly q 3 ![a, b, c, 0]
  rw [hP, eval_C, slotSlope, update_three'', update_three''] at h
  rw [q4Slope, h]

/-- With constant nonzero last-slot slope, every datum is regular for the single system.
Project-local. -/
theorem single_regular_of_slotSlopePoly_eq_C {q : MvPolynomial (Fin 4) K} {κ : K}
    (hP : slotSlopePoly q 3 = C κ) (hκ : κ ≠ 0) (d : Fin 4 → K) :
    (BollSystem.single q).Regular d := by
  simp only [BollSystem.Regular, BollSystem.single, q4Slope_of_slotSlopePoly_eq_C q hP]
  exact ⟨hκ, hκ, hκ, hκ, hκ, hκ⟩

/-! ## Constant slope forces the affine rule -/

private theorem cubic_coeffs_eq_zero [Infinite K] {a0 a1 a2 a3 : K}
    (h : ∀ t : K, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have hp : (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 +
      Polynomial.C a3 * Polynomial.X ^ 3 : Polynomial K) = 0 := by
    apply Polynomial.funext
    intro t
    simpa using h t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 0) hp
  · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 1) hp
  · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 2) hp
  · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 3) hp

/-- The coefficient system: a trilinear rule `f` whose tops `topA`, `topB` agree on the data
`(x; y, y, t)` is affine with `c_a = -c_b c_c`. -/
private theorem cacFixed_key [Infinite K] {f : K → K → K → K} {k0 a b c p r s w : K}
    (hf : ∀ u v z, f u v z =
      k0 + a * u + b * v + c * z + p * u * v + r * u * z + s * v * z + w * u * v * z)
    (h : ∀ x y t, f t (f x y t) (f x y t) = f y (f x y y) (f x y t)) :
    p = 0 ∧ r = 0 ∧ s = 0 ∧ w = 0 ∧ a = -(b * c) := by
  have hco : ∀ x y α β : K, α = k0 + a * x + b * y + p * x * y →
      β = c + r * x + s * y + w * x * y →
      k0 + (b + c) * α + s * α ^ 2 - (k0 + a * y + b * (α + β * y) + p * y * (α + β * y)) -
          (c + r * y + s * (α + β * y) + w * y * (α + β * y)) * α = 0 ∧
        a + (b + c) * β + (p + r) * α + 2 * s * α * β + w * α ^ 2 -
          (c + r * y + s * (α + β * y) + w * y * (α + β * y)) * β = 0 ∧
        (p + r) * β + s * β ^ 2 + 2 * w * α * β = 0 ∧ w * β ^ 2 = 0 := by
    intro x y α β hα hβ
    apply cubic_coeffs_eq_zero
    intro t
    have e := h x y t
    have hu : f x y t = α + β * t := by rw [hf, hα, hβ]; ring
    have hz : f x y y = α + β * y := by rw [hf, hα, hβ]; ring
    rw [hu, hz] at e
    simp only [hf] at e
    linear_combination e
  have hw : w = 0 := by
    by_contra hw
    have hβ0 : ∀ x y : K, c + r * x + s * y + w * x * y = 0 := fun x y ↦ by
      have h3 := (hco x y _ _ rfl rfl).2.2.2
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hw
      · exact (pow_eq_zero_iff two_ne_zero).1 h
    exact hw (by linear_combination hβ0 1 1 - hβ0 1 0 - hβ0 0 1 + hβ0 0 0)
  subst hw
  have hs : s = 0 := by
    have hcub := cubic_coeffs_eq_zero (a0 := (p + r) * c + s * c ^ 2)
      (a1 := (p + r) * s + 2 * s ^ 2 * c) (a2 := s ^ 3) (a3 := 0) fun y ↦ by
        have h2 := (hco 0 y _ _ rfl rfl).2.2.1
        linear_combination h2
    exact (pow_eq_zero_iff three_ne_zero).1 hcub.2.2.1
  subst hs
  have hpr : p + r = 0 := by
    by_contra hpr
    have hc : c = 0 := by
      have h0 := (hco 0 0 _ _ rfl rfl).2.2.1
      exact (mul_eq_zero.1 (by linear_combination h0 : (p + r) * c = 0)).resolve_left hpr
    subst hc
    have hr : r = 0 := by
      have h1 := (hco 1 0 _ _ rfl rfl).2.2.1
      exact (mul_eq_zero.1 (by linear_combination h1 : (p + r) * r = 0)).resolve_left hpr
    subst hr
    have hp : p * p = 0 := by
      linear_combination (hco 1 1 _ _ rfl rfl).2.1 - (hco 1 0 _ _ rfl rfl).2.1 -
        (hco 0 1 _ _ rfl rfl).2.1 + (hco 0 0 _ _ rfl rfl).2.1
    exact hpr (by simpa using hp)
  have hp : p = -r := by linear_combination hpr
  subst hp
  have hr : r ^ 2 = 0 := by
    linear_combination -(hco 1 1 _ _ rfl rfl).2.1 + (hco 1 0 _ _ rfl rfl).2.1 +
      (hco 0 1 _ _ rfl rfl).2.1 - (hco 0 0 _ _ rfl rfl).2.1
  have hr0 : r = 0 := (pow_eq_zero_iff two_ne_zero).1 hr
  subst hr0
  refine ⟨neg_zero, rfl, rfl, rfl, ?_⟩
  linear_combination (hco 0 0 _ _ rfl rfl).2.1

/-- The value `q(u, v, z, 0)`. -/
private def cacFixedB (q : MvPolynomial (Fin 4) K) (u v z : K) : K := eval ![u, v, z, 0] q

private theorem q4Solve_trilinear {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {κ : K} (hP : slotSlopePoly q 3 = C κ) :
    ∃ k0 a b c p r s w : K, ∀ u v z, q4Solve q u v z =
      k0 + a * u + b * v + c * z + p * u * v + r * u * z + s * v * z + w * u * v * z := by
  have h0 : ∀ u v z, cacFixedB q u v z =
      cacFixedB q 0 v z + u * (cacFixedB q 1 v z - cacFixedB q 0 v z) := by
    intro u v z
    have h := eval_update_affine hq 0 ![0, v, z, 0] u
    have e : ∀ y, Function.update ![(0 : K), v, z, 0] 0 y = ![y, v, z, 0] := fun y ↦ by
      funext j
      fin_cases j <;> rfl
    simp only [slotSlope, e] at h
    simp only [cacFixedB]
    linear_combination h
  have h1 : ∀ u v z, cacFixedB q u v z =
      cacFixedB q u 0 z + v * (cacFixedB q u 1 z - cacFixedB q u 0 z) := by
    intro u v z
    have h := eval_update_affine hq 1 ![u, 0, z, 0] v
    have e : ∀ y, Function.update ![u, (0 : K), z, 0] 1 y = ![u, y, z, 0] := fun y ↦ by
      funext j
      fin_cases j <;> rfl
    simp only [slotSlope, e] at h
    simp only [cacFixedB]
    linear_combination h
  have h2 : ∀ u v z, cacFixedB q u v z =
      cacFixedB q u v 0 + z * (cacFixedB q u v 1 - cacFixedB q u v 0) := by
    intro u v z
    have h := eval_update_affine hq 2 ![u, v, 0, 0] z
    have e : ∀ y, Function.update ![u, v, (0 : K), 0] 2 y = ![u, v, y, 0] := fun y ↦ by
      funext j
      fin_cases j <;> rfl
    simp only [slotSlope, e] at h
    simp only [cacFixedB]
    linear_combination h
  set G := cacFixedB q with hG
  refine ⟨-κ⁻¹ * G 0 0 0, -κ⁻¹ * (G 1 0 0 - G 0 0 0), -κ⁻¹ * (G 0 1 0 - G 0 0 0),
    -κ⁻¹ * (G 0 0 1 - G 0 0 0), -κ⁻¹ * (G 1 1 0 - G 1 0 0 - G 0 1 0 + G 0 0 0),
    -κ⁻¹ * (G 1 0 1 - G 1 0 0 - G 0 0 1 + G 0 0 0),
    -κ⁻¹ * (G 0 1 1 - G 0 1 0 - G 0 0 1 + G 0 0 0),
    -κ⁻¹ * (G 1 1 1 - G 1 1 0 - G 1 0 1 - G 0 1 1 + G 1 0 0 + G 0 1 0 + G 0 0 1 - G 0 0 0),
    fun u v z ↦ ?_⟩
  have hb : q4Solve q u v z = -G u v z * κ⁻¹ := by
    rw [q4Solve, q4Slope_of_slotSlopePoly_eq_C q hP, div_eq_mul_inv]
    rfl
  rw [hb, h0 u v z, h1 0 v z, h1 1 v z, h2 0 0 z, h2 0 1 z, h2 1 0 z, h2 1 1 z]
  ring

/-- Necessity on the constant-slope stratum: over an infinite field (any characteristic), a
multi-affine `q` whose last-slot slope polynomial is a nonzero constant `κ` and whose single
system is consistent is `κ` times the affine rule `x₁₂ = -αβ x + αx₁ + βx₂ + δ`. No
irreducibility or support hypothesis. Project-local; not a CAC classification (other strata
open). -/
theorem single_consistent_affine_of_slope_const [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ)
    (hc : (BollSystem.single q).Consistent) :
    ∃ α β δ : K, q = C κ * affQuad α β (-(α * β)) δ := by
  obtain ⟨k0, a, b, c, p, r, s, w, hf⟩ := q4Solve_trilinear hq hP
  have hreg := single_regular_of_slotSlopePoly_eq_C hP hκ
  have h : ∀ x y t, q4Solve q t (q4Solve q x y t) (q4Solve q x y t) =
      q4Solve q y (q4Solve q x y y) (q4Solve q x y t) := fun x y t ↦
    (hc.2 ![x, y, y, t] (hreg _)).1
  obtain ⟨hp, hr, hs, hw, ha⟩ := cacFixed_key hf h
  subst hp hr hs hw ha
  refine ⟨b, c, k0, ?_⟩
  apply MvPolynomial.funext
  intro x
  have h3 := eval_update_affine hq 3 x (x 3)
  have hx : Function.update x 3 0 = ![x 0, x 1, x 2, 0] := by
    funext j
    fin_cases j <;> rfl
  rw [Function.update_eq_self, ← eval_slotSlopePoly, hP, eval_C, hx] at h3
  have hsol := hf (x 0) (x 1) (x 2)
  rw [q4Solve, q4Slope_of_slotSlopePoly_eq_C q hP, div_eq_iff hκ] at hsol
  rw [h3]
  simp only [affQuad, map_mul, map_sub, eval_C, eval_X]
  linear_combination -hsol

/-! ## The constant-slope stratum: iff, tetrahedron type, full support -/

/-- On the constant-slope stratum, the single system is consistent iff `q` is `κ` times a
consistent affine rule. Project-local; necessity on this stratum only. -/
theorem single_consistent_iff_of_slope_const [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ) :
    (BollSystem.single q).Consistent ↔ ∃ α β δ : K, q = C κ * affQuad α β (-(α * β)) δ := by
  refine ⟨single_consistent_affine_of_slope_const hq hκ hP, ?_⟩
  rintro ⟨α, β, δ, rfl⟩
  exact (single_C_mul_consistent_iff hκ _).2 ((affQuad_consistent_iff _ _ _ _).2 rfl)

/-- On the constant-slope stratum, a consistent single system has the tetrahedron property iff
`q = κ · affQuad α β (-(αβ)) δ` with `αβ(α + β) = 0`. Project-local. -/
theorem single_tetrahedron_iff_of_slope_const [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ)
    (hc : (BollSystem.single q).Consistent) :
    (BollSystem.single q).Tetrahedron ↔
      ∃ α β δ : K, q = C κ * affQuad α β (-(α * β)) δ ∧ α * β * (α + β) = 0 := by
  constructor
  · intro ht
    obtain ⟨α, β, δ, rfl⟩ := single_consistent_affine_of_slope_const hq hκ hP hc
    exact ⟨α, β, δ, rfl,
      (affQuad_tetrahedron_iff α β δ).1 ((single_C_mul_tetrahedron_iff hκ _).1 ht)⟩
  · rintro ⟨α, β, δ, rfl, hk⟩
    exact (single_C_mul_tetrahedron_iff hκ _).2 (affQuad_tetrahedron δ hk)

private theorem one_not_mem_vars_affQuad {κ : K} (hκ : κ ≠ 0) (β δ : K) :
    (1 : Fin 4) ∉ (C κ * affQuad (0 : K) β (-(0 * β)) δ).vars := by
  rw [vars_C_mul _ hκ]
  intro h
  simp only [affQuad, map_zero, zero_mul, sub_zero, neg_zero] at h
  have h1 := vars_sub_subset _ h
  rw [Finset.mem_union] at h1
  rcases h1 with h1 | h1
  · have h2 := vars_sub_subset _ h1
    rw [Finset.mem_union, vars_X] at h2
    rcases h2 with h2 | h2
    · simp at h2
    · have h3 := vars_mul _ _ h2
      simp [vars_X] at h3
  · simp at h1

private theorem two_not_mem_vars_affQuad {κ : K} (hκ : κ ≠ 0) (α δ : K) :
    (2 : Fin 4) ∉ (C κ * affQuad α (0 : K) (-(α * 0)) δ).vars := by
  rw [vars_C_mul _ hκ]
  intro h
  simp only [affQuad, map_zero, zero_mul, sub_zero, mul_zero, neg_zero] at h
  have h1 := vars_sub_subset _ h
  rw [Finset.mem_union] at h1
  rcases h1 with h1 | h1
  · have h2 := vars_sub_subset _ h1
    rw [Finset.mem_union, vars_X] at h2
    rcases h2 with h2 | h2
    · simp at h2
    · have h3 := vars_mul _ _ h2
      simp [vars_X] at h3
  · simp at h1

/-- Full support on the constant-slope stratum: if `X₁` and `X₂` occur in `q`, then
`q = κ · affQuad α β (-(αβ)) δ` with `α, β ≠ 0`, and the system has the tetrahedron property
iff `α + β = 0`. Project-local. -/
theorem single_slope_const_full_vars [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ)
    (hc : (BollSystem.single q).Consistent) (h1 : (1 : Fin 4) ∈ q.vars)
    (h2 : (2 : Fin 4) ∈ q.vars) :
    ∃ α β δ : K, α ≠ 0 ∧ β ≠ 0 ∧ q = C κ * affQuad α β (-(α * β)) δ ∧
      ((BollSystem.single q).Tetrahedron ↔ α + β = 0) := by
  obtain ⟨α, β, δ, rfl⟩ := single_consistent_affine_of_slope_const hq hκ hP hc
  have hα : α ≠ 0 := by
    rintro rfl
    exact one_not_mem_vars_affQuad hκ β δ h1
  have hβ : β ≠ 0 := by
    rintro rfl
    exact two_not_mem_vars_affQuad hκ α δ h2
  refine ⟨α, β, δ, hα, hβ, rfl, ?_⟩
  rw [single_C_mul_tetrahedron_iff hκ, affQuad_tetrahedron_iff]
  simp [hα, hβ]

end

end IntegrableSystems.CubeType
