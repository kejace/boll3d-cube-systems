module

public import IntegrableSystems.Classification.CubeTypeN2CACLeaves

/-!
# S3.N2-CAC (e): the case-I mixed leaf and the two `τ = id` difference leaves

Blueprint chapter `Classification_CubeTypeN2CACDiffLeaves`.

* `not_single_consistent_caseI_mixed`: the family `lc + ac(e₀ + e₁b) + kabd`.
* `not_single_consistent_diffII`: the family `(b - c)(d - pa - ead) + e₃abcd`.
* `diffI_coeffs_of_consistent`, `not_single_consistent_diffI_of_irreducible`: the family
  `(b - c)(l + μad) + a(r₀ + r₁b + r₂c + r₃bc)`.

Method (as in `CubeTypeN2CACLeaves`): over an infinite field consistency kills the cleared cross
polynomials (`BollSystem.clrCross_eq_zero_of_consistent`); evaluating them at explicit data gives
polynomial equations in the parameters.

Scope: each theorem concerns its displayed family only; the reductions leading to these families
(the fully split case tree, the T1 branch with `τ = id`) are not formalized. Not a CAC, N2 or O2
classification.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — degree bounds and cross evaluations -/

private theorem dl_deg_add {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f + g).degreeOf i ≤ max a b :=
  (degreeOf_add_le _ _ _).trans (max_le_max hf hg)

private theorem dl_deg_sub {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f - g).degreeOf i ≤ max a b :=
  (degreeOf_sub_le _ _ _).trans (max_le_max hf hg)

private theorem dl_deg_mul {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f * g).degreeOf i ≤ a + b :=
  (degreeOf_mul_le _ _ _).trans (add_le_add hf hg)

private theorem dl_deg_C {i : Fin 4} (c : K) : (C c : MvPolynomial (Fin 4) K).degreeOf i ≤ 0 := by
  rw [degreeOf_C]

private theorem dl_deg_X {i : Fin 4} (j : Fin 4) :
    (X j : MvPolynomial (Fin 4) K).degreeOf i ≤ if i = j then 1 else 0 := by
  rw [degreeOf_X]

private theorem dl_hMA {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
  fin_cases j <;> exact hq i

/-- Both cleared cross polynomials of a consistent multi-affine single system vanish at every
datum. -/
private theorem dl_cross [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) (p : Fin 4 → K) :
    eval p (BollSystem.single q).clrCrossAB = 0 ∧ eval p (BollSystem.single q).clrCrossBC = 0 := by
  obtain ⟨h1, h2⟩ := BollSystem.clrCross_eq_zero_of_consistent (dl_hMA hq) hc
  rw [h1, h2, map_zero]
  exact ⟨rfl, rfl⟩

/-- The cross `P_AB` of `single q` in terms of the corner formula. -/
private theorem dl_crossAB_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossAB =
      cacClear (cacB q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) -
        cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) :=
  rfl

/-- The cross `P_BC` of `single q` in terms of the corner formula. -/
private theorem dl_crossBC_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossBC =
      cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) -
        cacClear (cacB q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) :=
  rfl

/-- Reduce an evaluated cross polynomial of an explicit `single q` to a polynomial identity in
the parameters. -/
local macro "dl_simp " h:ident : tactic => `(tactic| (
  simp only [dl_crossAB_eq, dl_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB,
    eval_cacP, eval_cacN, eval_cacD, eval_X, map_zero, map_one, q4B, q4Slope] at $h:ident
  simp at $h:ident))

/-- Variant of `dl_simp` that keeps the evaluated cross as one product (no `mul_eq_zero` split). -/
local macro "dl_simp' " h:ident : tactic => `(tactic| (
  simp only [dl_crossAB_eq, dl_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB,
    eval_cacP, eval_cacN, eval_cacD, eval_X, map_zero, map_one, q4B, q4Slope] at $h:ident
  simp [-mul_eq_zero] at $h:ident))

/-! ## The case-I mixed family -/

/-- **Case-I mixed family `lc + ac(e₀ + e₁b) + kabd`.** If `l ≠ 0` and `k ≠ 0`, the single
system is not consistent. Project-local (S3.N2-CAC leaf (e)); concerns this displayed family
only. -/
theorem not_single_consistent_caseI_mixed [CharZero K] {l k e₀ e₁ : K} (hl : l ≠ 0)
    (hk : k ≠ 0) :
    ¬ (BollSystem.single (C l * X 2 + X 0 * X 2 * (C e₀ + C e₁ * X 1) + C k * X 0 * X 1 * X 3 :
      MvPolynomial (Fin 4) K)).Consistent := by
  intro hc
  have hq : ∀ i, (C l * X 2 + X 0 * X 2 * (C e₀ + C e₁ * X 1) + C k * X 0 * X 1 * X 3 :
      MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
    (dl_deg_add (dl_deg_add (dl_deg_mul (dl_deg_C l) (dl_deg_X 2))
      (dl_deg_mul (dl_deg_mul (dl_deg_X 0) (dl_deg_X 2))
        (dl_deg_add (dl_deg_C e₀) (dl_deg_mul (dl_deg_C e₁) (dl_deg_X 1)))))
      (dl_deg_mul (dl_deg_mul (dl_deg_mul (dl_deg_C k) (dl_deg_X 0)) (dl_deg_X 1))
        (dl_deg_X 3))).trans (by revert i; decide)
  have h1 := (dl_cross hq hc ![1, 1, 1, 2]).1
  have h2 := (dl_cross hq hc ![1, 1, 1, -1]).1
  have h3 := (dl_cross hq hc ![2, 1, 1, 2]).1
  have h4 := (dl_cross hq hc ![2, 1, 1, -1]).1
  dl_simp h1
  dl_simp h2
  dl_simp h3
  dl_simp h4
  have e1 : (3 * l + 2 * e₀) * (l + (e₀ + e₁)) ^ 2 * k ^ 3 = 0 := by
    linear_combination (-1/2 : K) * h1
  have e2 : e₀ * (l + (e₀ + e₁)) ^ 2 * k ^ 3 = 0 := by
    linear_combination (1/2 : K) * h2
  have e3 : (3 * l + 2 * e₀) * (l + 2 * (e₀ + e₁)) ^ 2 * k ^ 3 = 0 := by
    linear_combination (-1/8 : K) * h3
  have e4 : e₀ * (l + 2 * (e₀ + e₁)) ^ 2 * k ^ 3 = 0 := by
    linear_combination (1/8 : K) * h4
  have key : ∀ g : K, g ≠ 0 → (3 * l + 2 * e₀) * g ^ 2 * k ^ 3 = 0 →
      e₀ * g ^ 2 * k ^ 3 = 0 → False := fun g hg ha hb ↦ by
    have hgk : g ^ 2 * k ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hg) (pow_ne_zero 3 hk)
    have he : e₀ = 0 := by
      have := hb; rw [mul_assoc] at this; exact (mul_eq_zero.1 this).resolve_right hgk
    have h3l : 3 * l + 2 * e₀ = 0 := by
      have := ha; rw [mul_assoc] at this; exact (mul_eq_zero.1 this).resolve_right hgk
    rw [he] at h3l
    exact hl (by linear_combination (1/3 : K) * h3l)
  by_cases hg : l + (e₀ + e₁) = 0
  · refine key _ ?_ e3 e4
    intro h
    exact hl (by linear_combination 2 * hg - h)
  · exact key _ hg e1 e2

/-! ## The difference family, case II with `τ = id` -/

/-- **Difference family `(b - c)(d - pa - ead) + e₃abcd`.** If `p ≠ 0` and `e₃ ≠ 0`, the single
system is not consistent. Project-local (S3.N2-CAC, T1 with `τ = id`, case II); concerns this
displayed family only. -/
theorem not_single_consistent_diffII [CharZero K] {p e e₃ : K} (hp : p ≠ 0) (he₃ : e₃ ≠ 0) :
    ¬ (BollSystem.single ((X 1 - X 2) * (X 3 - C p * X 0 - C e * X 0 * X 3) +
      C e₃ * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K)).Consistent := by
  intro hc
  have hq : ∀ i, ((X 1 - X 2) * (X 3 - C p * X 0 - C e * X 0 * X 3) +
      C e₃ * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
    (dl_deg_add (dl_deg_mul (dl_deg_sub (dl_deg_X 1) (dl_deg_X 2))
      (dl_deg_sub (dl_deg_sub (dl_deg_X 3) (dl_deg_mul (dl_deg_C p) (dl_deg_X 0)))
        (dl_deg_mul (dl_deg_mul (dl_deg_C e) (dl_deg_X 0)) (dl_deg_X 3))))
      (dl_deg_mul (dl_deg_mul (dl_deg_mul (dl_deg_mul (dl_deg_C e₃) (dl_deg_X 0)) (dl_deg_X 1))
        (dl_deg_X 2)) (dl_deg_X 3))).trans (by revert i; decide)
  have h1 := (dl_cross hq hc ![1, 4, 2, 1]).1
  have h2 := (dl_cross hq hc ![1, 4, 2, 1]).2
  dl_simp h1
  dl_simp h2
  have e1 : (5 * p + 2) * e₃ ^ 2 * p ^ 3 = 0 := by linear_combination (-1/48 : K) * h1
  have e2 : (p - 2) * e₃ ^ 2 * p ^ 3 = 0 := by linear_combination (1/64 : K) * h2
  have hne : e₃ ^ 2 * p ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 he₃) (pow_ne_zero 3 hp)
  rw [mul_assoc] at e1 e2
  have f1 := (mul_eq_zero.1 e1).resolve_right hne
  have f2 := (mul_eq_zero.1 e2).resolve_right hne
  have : (12 : K) = 0 := by linear_combination f1 - 5 * f2
  norm_num at this

/-! ## The difference family, case I with `τ = id` -/

/-- **Coefficient constraint for `(b - c)(l + μad) + a(r₀ + r₁b + r₂c + r₃bc)`.** If `l ≠ 0`,
`μ ≠ 0` and the single system is consistent, then `r₀ = 0`, `r₃ = 0` and `r₁ + r₂ = 0`.
Project-local (S3.N2-CAC, T1 with `τ = id`, case I); concerns this displayed family only. -/
theorem diffI_coeffs_of_consistent [CharZero K] {l μ r₀ r₁ r₂ r₃ : K} (hl : l ≠ 0) (hμ : μ ≠ 0)
    (hc : (BollSystem.single ((X 1 - X 2) * (C l + C μ * X 0 * X 3) +
      X 0 * (C r₀ + C r₁ * X 1 + C r₂ * X 2 + C r₃ * X 1 * X 2) :
        MvPolynomial (Fin 4) K)).Consistent) :
    r₀ = 0 ∧ r₃ = 0 ∧ r₁ + r₂ = 0 := by
  have hq : ∀ i, ((X 1 - X 2) * (C l + C μ * X 0 * X 3) +
      X 0 * (C r₀ + C r₁ * X 1 + C r₂ * X 2 + C r₃ * X 1 * X 2) :
        MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
    (dl_deg_add (dl_deg_mul (dl_deg_sub (dl_deg_X 1) (dl_deg_X 2))
      (dl_deg_add (dl_deg_C l) (dl_deg_mul (dl_deg_mul (dl_deg_C μ) (dl_deg_X 0)) (dl_deg_X 3))))
      (dl_deg_mul (dl_deg_X 0)
        (dl_deg_add (dl_deg_add (dl_deg_add (dl_deg_C r₀) (dl_deg_mul (dl_deg_C r₁) (dl_deg_X 1)))
          (dl_deg_mul (dl_deg_C r₂) (dl_deg_X 2)))
          (dl_deg_mul (dl_deg_mul (dl_deg_C r₃) (dl_deg_X 1)) (dl_deg_X 2))))).trans
      (by revert i; decide)
  have hlμ : l * μ ^ 3 ≠ 0 := mul_ne_zero hl (pow_ne_zero 3 hμ)
  -- Step 1: `r₀ = 0`.
  have h1 := (dl_cross hq hc ![1, 0, 1, -1]).1
  have h2 := (dl_cross hq hc ![1, 0, 1, -1]).2
  dl_simp' h1
  dl_simp' h2
  have e1 : l * r₀ * (r₀ - (r₁ + r₂) + r₃) * μ ^ 3 = 0 := by
    linear_combination (-1/2 : K) * h1
  have e2 : l * r₀ * (-3 * r₀ - (r₁ + r₂) + r₃) * μ ^ 3 = 0 := by
    linear_combination (-1/2 : K) * h2
  have hr₀ : r₀ = 0 := by
    by_contra h0
    have hne : l * r₀ * μ ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero hl h0) (pow_ne_zero 3 hμ)
    have f1 : r₀ - (r₁ + r₂) + r₃ = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 : (r₀ - (r₁ + r₂) + r₃) * (l * r₀ * μ ^ 3) = 0)
        ).resolve_right hne
    have f2 : -3 * r₀ - (r₁ + r₂) + r₃ = 0 :=
      (mul_eq_zero.1 (by linear_combination e2 :
        (-3 * r₀ - (r₁ + r₂) + r₃) * (l * r₀ * μ ^ 3) = 0)).resolve_right hne
    exact h0 (by linear_combination (1/4 : K) * (f1 - f2))
  -- Step 2: `r₁ + r₂ = 0`.
  have h3 := (dl_cross hq hc ![2, 1, 0, -1]).2
  have h4 := (dl_cross hq hc ![1, 2, 0, -2]).2
  dl_simp' h3
  dl_simp' h4
  have e3 : l * (r₁ + r₂) * (r₀ + (r₁ + r₂) + r₃) * μ ^ 3 = 0 := by
    linear_combination (1/16 : K) * h3
  have e4 : l * (r₁ + r₂) * (r₀ + 2 * (r₁ + r₂) + 4 * r₃) * μ ^ 3 = 0 := by
    linear_combination (1/16 : K) * h4
  have hs : r₁ + r₂ = 0 := by
    by_contra hs
    have hne : l * (r₁ + r₂) * μ ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero hl hs) (pow_ne_zero 3 hμ)
    have f3 : r₀ + (r₁ + r₂) + r₃ = 0 :=
      (mul_eq_zero.1 (by linear_combination e3 :
        (r₀ + (r₁ + r₂) + r₃) * (l * (r₁ + r₂) * μ ^ 3) = 0)).resolve_right hne
    have f4 : r₀ + 2 * (r₁ + r₂) + 4 * r₃ = 0 :=
      (mul_eq_zero.1 (by linear_combination e4 :
        (r₀ + 2 * (r₁ + r₂) + 4 * r₃) * (l * (r₁ + r₂) * μ ^ 3) = 0)).resolve_right hne
    exact hs (by linear_combination (1/2 : K) * (4 * f3 - f4) - (3/2 : K) * hr₀)
  -- Step 3: `r₃ = 0`, on the subfamily `r₀ = 0`, `r₂ = -r₁`.
  have hr₂ : r₂ = -r₁ := by linear_combination hs
  subst hr₀ hr₂
  have h5 := (dl_cross hq hc ![1, 1, -1, 0]).2
  dl_simp' h5
  have e5 : r₃ ^ 2 * (l * μ ^ 3) = 0 := by linear_combination (1/2 : K) * h5
  exact ⟨rfl, pow_eq_zero_iff (n := 2) two_ne_zero |>.1
    ((mul_eq_zero.1 e5).resolve_right hlμ), by ring⟩

/-- **No irreducible consistent member of the case-I `τ = id` family.** By
`diffI_coeffs_of_consistent` a consistent member factors as `(X₁ - X₂)(l + μX₀X₃ + r₁X₀)`, two
non-units. Project-local (S3.N2-CAC, T1 with `τ = id`, case I); concerns this displayed family
only. -/
theorem not_single_consistent_diffI_of_irreducible [CharZero K] {l μ r₀ r₁ r₂ r₃ : K}
    (hl : l ≠ 0) (hμ : μ ≠ 0)
    (hirr : Irreducible ((X 1 - X 2) * (C l + C μ * X 0 * X 3) +
      X 0 * (C r₀ + C r₁ * X 1 + C r₂ * X 2 + C r₃ * X 1 * X 2) : MvPolynomial (Fin 4) K)) :
    ¬ (BollSystem.single ((X 1 - X 2) * (C l + C μ * X 0 * X 3) +
      X 0 * (C r₀ + C r₁ * X 1 + C r₂ * X 2 + C r₃ * X 1 * X 2) :
        MvPolynomial (Fin 4) K)).Consistent := by
  intro hc
  obtain ⟨hr₀, hr₃, hs⟩ := diffI_coeffs_of_consistent hl hμ hc
  have hr₂ : r₂ = -r₁ := by linear_combination hs
  subst hr₀ hr₃ hr₂
  have hfac : ((X 1 - X 2) * (C l + C μ * X 0 * X 3) +
      X 0 * (C 0 + C r₁ * X 1 + C (-r₁) * X 2 + C 0 * X 1 * X 2) : MvPolynomial (Fin 4) K) =
      (X 1 - X 2) * (C l + C μ * X 0 * X 3 + C r₁ * X 0) := by
    simp only [C_0, C_neg]
    ring
  rw [hfac] at hirr
  have hnu : ∀ (f : MvPolynomial (Fin 4) K) (p : Fin 4 → K), eval p f = 0 → ¬ IsUnit f :=
    fun f p hp hu ↦ by
      have := hu.map (eval p)
      rw [hp] at this
      exact not_isUnit_zero this
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · exact hnu _ ![0, 1, 1, 0] (by simp) h
  · refine hnu _ ![1, 0, 0, -(l + r₁) / μ] ?_ h
    simp
    field_simp
    ring

end

end IntegrableSystems.CubeType
