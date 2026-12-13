module

public import IntegrableSystems.Classification.CubeTypeN2CACTranslate

/-!
# S3.N2-CAC (c), (e): explicit leaves of the split-slice case tree

Blueprint chapter `Classification_CubeTypeN2CACLeaves`.

* `difference_bilinear_coeffs_of_consistent`, `not_single_consistent_of_difference_bilinear`:
  the difference-bilinear obstruction for `(X₁ - X₂)(l₀₀ + l₁₀X₀ + l₀₁X₃ + l₁₁X₀X₃) + e + fX₃`.
* `eq_zero_of_single_consistent_cdab`, `eq_zero_of_single_consistent_monoB_shift`,
  `not_single_consistent_N0`, `not_single_consistent_movingPole`: four explicit monomial families.

Method: over an infinite field consistency kills the cleared cross polynomials
(`BollSystem.clrCross_eq_zero_of_consistent`); evaluating them at explicit data gives polynomial
equations in the parameters.

Scope: each theorem concerns its displayed family only; the case analyses that lead to these
families are not formalized. Not a CAC, N2 or O2 classification.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — degree bounds and cross evaluations -/

private theorem lv_deg_add {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f + g).degreeOf i ≤ max a b :=
  (degreeOf_add_le _ _ _).trans (max_le_max hf hg)

private theorem lv_deg_sub {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f - g).degreeOf i ≤ max a b :=
  (degreeOf_sub_le _ _ _).trans (max_le_max hf hg)

private theorem lv_deg_mul {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f * g).degreeOf i ≤ a + b :=
  (degreeOf_mul_le _ _ _).trans (add_le_add hf hg)

private theorem lv_deg_C {i : Fin 4} (c : K) : (C c : MvPolynomial (Fin 4) K).degreeOf i ≤ 0 := by
  rw [degreeOf_C]

private theorem lv_deg_one {i : Fin 4} : (1 : MvPolynomial (Fin 4) K).degreeOf i ≤ 0 := by
  rw [← C_1, degreeOf_C]

private theorem lv_deg_X {i : Fin 4} (j : Fin 4) :
    (X j : MvPolynomial (Fin 4) K).degreeOf i ≤ if i = j then 1 else 0 := by
  rw [degreeOf_X]

private theorem lv_hMA {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
  fin_cases j <;> exact hq i

/-- Both cleared cross polynomials of a consistent multi-affine single system vanish at every
datum. -/
private theorem lv_cross [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) (p : Fin 4 → K) :
    eval p (BollSystem.single q).clrCrossAB = 0 ∧ eval p (BollSystem.single q).clrCrossBC = 0 := by
  obtain ⟨h1, h2⟩ := BollSystem.clrCross_eq_zero_of_consistent (lv_hMA hq) hc
  rw [h1, h2, map_zero]
  exact ⟨rfl, rfl⟩

/-- The cross `P_AB` of `single q` in terms of the corner formula. -/
private theorem lv_crossAB_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossAB =
      cacClear (cacB q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) -
        cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) :=
  rfl

/-- The cross `P_BC` of `single q` in terms of the corner formula. -/
private theorem lv_crossBC_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossBC =
      cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) -
        cacClear (cacB q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) :=
  rfl

/-- Reduce an evaluated cross polynomial of an explicit `single q` to a polynomial identity in
the parameters. -/
local macro "lv_simp " h:ident : tactic => `(tactic| (
  simp only [lv_crossAB_eq, lv_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB,
    eval_cacP, eval_cacN, eval_cacD, eval_X, map_zero, map_one, q4B, q4Slope] at $h:ident
  simp at $h:ident))

/-! ## The difference-bilinear obstruction -/

/-- **Diagonal cross.** At the datum `(a; x, x, z)` the cross `P_AB` of `single q_dif` is
`-(x - z) S(a,x,z)² R(a) R(x)`. -/
private theorem lv_dif_diag_cross (l₀₀ l₁₀ l₀₁ l₁₁ e f a x z : K) :
    eval ![a, x, x, z] (BollSystem.single ((X 1 - X 2) * (C l₀₀ + C l₁₀ * X 0 + C l₀₁ * X 3 +
      C l₁₁ * X 0 * X 3) + C e + C f * X 3 : MvPolynomial (Fin 4) K)).clrCrossAB =
      -((x - z) * ((x - z) * (l₀₁ + l₁₁ * a) + f) ^ 2 *
        ((f * l₀₀ - e * l₀₁) + (f * l₁₀ - e * l₁₁) * a) *
        ((f * l₀₀ - e * l₀₁) + (f * l₁₀ - e * l₁₁) * x)) := by
  simp only [lv_crossAB_eq, map_sub, map_mul, eval_cacClear, eval_cacB,
    eval_cacP, eval_cacN, eval_cacD, eval_X, map_zero, map_one, q4B, q4Slope]
  simp
  ring

/-- **Coefficient constraint** for the difference-bilinear family
`(X₁ - X₂)(l₀₀ + l₁₀X₀ + l₀₁X₃ + l₁₁X₀X₃) + e + fX₃`: consistency forces `R(t) = fA(t) - eD(t)`
to vanish, i.e. `f l₀₀ = e l₀₁` and `f l₁₀ = e l₁₁`. Project-local (S3.N2-CAC leaf (c));
concerns this displayed family only. -/
theorem difference_bilinear_coeffs_of_consistent [Infinite K] (l₀₀ l₁₀ l₀₁ l₁₁ e f : K)
    (hc : (BollSystem.single ((X 1 - X 2) * (C l₀₀ + C l₁₀ * X 0 + C l₀₁ * X 3 +
      C l₁₁ * X 0 * X 3) + C e + C f * X 3 : MvPolynomial (Fin 4) K)).Consistent) :
    f * l₀₀ = e * l₀₁ ∧ f * l₁₀ = e * l₁₁ := by
  have hq : ∀ i, ((X 1 - X 2) * (C l₀₀ + C l₁₀ * X 0 + C l₀₁ * X 3 + C l₁₁ * X 0 * X 3) +
      C e + C f * X 3 : MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
    (lv_deg_add (lv_deg_add (lv_deg_mul (lv_deg_sub (lv_deg_X 1) (lv_deg_X 2))
      (lv_deg_add (lv_deg_add (lv_deg_add (lv_deg_C l₀₀) (lv_deg_mul (lv_deg_C l₁₀) (lv_deg_X 0)))
        (lv_deg_mul (lv_deg_C l₀₁) (lv_deg_X 3)))
        (lv_deg_mul (lv_deg_mul (lv_deg_C l₁₁) (lv_deg_X 0)) (lv_deg_X 3))))
      (lv_deg_C e)) (lv_deg_mul (lv_deg_C f) (lv_deg_X 3))).trans (by revert i; decide)
  set r₀ := f * l₀₀ - e * l₀₁
  set r₁ := f * l₁₀ - e * l₁₁
  let Sp : MvPolynomial (Fin 4) K := (X 1 - X 2) * (C l₀₁ + C l₁₁ * X 0) + C f
  let R : Fin 4 → MvPolynomial (Fin 4) K := fun i ↦ C r₀ + C r₁ * X i
  have hP : (X 1 - X 2) * Sp ^ 2 * (R 0 * R 1) = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    have h := (lv_cross hq hc ![v 0, v 1, v 1, v 2]).1
    rw [lv_dif_diag_cross] at h
    simp only [Sp, R, map_mul, map_add, map_sub, map_pow, eval_X, eval_C, map_zero]
    linear_combination -h
  have hX : (X 1 - X 2 : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h
    have := congrArg (eval ![0, 1, 0, 0]) h
    simp at this
  have hS : Sp ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hc.1
    intro h
    apply hp
    have := congrArg (eval p) h
    simp only [Sp, map_add, map_mul, map_sub, eval_X, eval_C, map_zero] at this
    simp only [BollSystem.single, q4Slope]
    simp
    linear_combination this
  have hR : R 0 * R 1 = 0 := by
    rcases mul_eq_zero.1 hP with h | h
    · exact absurd h (mul_ne_zero hX (pow_ne_zero 2 hS))
    · exact h
  have key : ∀ i, R i = 0 → r₀ = 0 ∧ r₁ = 0 := fun i h ↦ by
    have h0 := congrArg (eval (fun _ ↦ 0)) h
    have h1 := congrArg (eval (fun _ ↦ 1)) h
    simp only [R, map_add, map_mul, eval_X, eval_C, map_zero] at h0 h1
    exact ⟨by linear_combination h0, by linear_combination h1 - h0⟩
  obtain ⟨h0, h1⟩ := (mul_eq_zero.1 hR).elim (key 0) (key 1)
  exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- **Difference-bilinear obstruction.** If `l₀₀ l₁₁ - l₁₀ l₀₁ ≠ 0` and `(e, f) ≠ (0, 0)`, the
single system of `(X₁ - X₂)(l₀₀ + l₁₀X₀ + l₀₁X₃ + l₁₁X₀X₃) + e + fX₃` is not consistent.
Project-local (S3.N2-CAC leaf (c)); concerns this displayed family only. -/
theorem not_single_consistent_of_difference_bilinear [Infinite K] {l₀₀ l₁₀ l₀₁ l₁₁ e f : K}
    (hdet : l₀₀ * l₁₁ - l₁₀ * l₀₁ ≠ 0) (hef : e ≠ 0 ∨ f ≠ 0) :
    ¬ (BollSystem.single ((X 1 - X 2) * (C l₀₀ + C l₁₀ * X 0 + C l₀₁ * X 3 +
      C l₁₁ * X 0 * X 3) + C e + C f * X 3 : MvPolynomial (Fin 4) K)).Consistent := by
  intro hc
  obtain ⟨h1, h2⟩ := difference_bilinear_coeffs_of_consistent l₀₀ l₁₀ l₀₁ l₁₁ e f hc
  have hf : f * (l₀₀ * l₁₁ - l₁₀ * l₀₁) = 0 := by linear_combination l₁₁ * h1 - l₀₁ * h2
  have he : e * (l₀₀ * l₁₁ - l₁₀ * l₀₁) = 0 := by linear_combination l₁₀ * h1 - l₀₀ * h2
  rcases hef with h | h
  · exact h ((mul_eq_zero.1 he).resolve_right hdet)
  · exact h ((mul_eq_zero.1 hf).resolve_right hdet)

/-! ## Monomial leaves of the fully split residue -/

/-- **Family `lcd + kab + eacd`.** If `k ≠ 0` and the single system is consistent, then `e = 0`.
Project-local (S3.N2-CAC leaf (e)); concerns this displayed family only. -/
theorem eq_zero_of_single_consistent_cdab [CharZero K] {l k e : K} (hk : k ≠ 0)
    (hc : (BollSystem.single
      (C l * X 2 * X 3 + C k * X 0 * X 1 + C e * X 0 * X 2 * X 3 :
        MvPolynomial (Fin 4) K)).Consistent) : e = 0 := by
  have hq : ∀ i, (C l * X 2 * X 3 + C k * X 0 * X 1 + C e * X 0 * X 2 * X 3 :
      MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
    (lv_deg_add (lv_deg_add (lv_deg_mul (lv_deg_mul (lv_deg_C l) (lv_deg_X 2)) (lv_deg_X 3))
      (lv_deg_mul (lv_deg_mul (lv_deg_C k) (lv_deg_X 0)) (lv_deg_X 1)))
      (lv_deg_mul (lv_deg_mul (lv_deg_mul (lv_deg_C e) (lv_deg_X 0)) (lv_deg_X 2))
        (lv_deg_X 3))).trans (by revert i; decide)
  have h1 := (lv_cross hq hc ![1, 1, 2, 3]).1
  have h2 := (lv_cross hq hc ![2, 3, 1, -1]).1
  lv_simp h1
  lv_simp h2
  have e1 : e * (l + e) ^ 2 * k ^ 3 = 0 := by linear_combination (-1/36 : K) * h1
  have e2 : e * (l + 2 * e) ^ 2 * k ^ 3 = 0 := by linear_combination (1/144 : K) * h2
  by_contra he
  simp [he, hk] at e1 e2
  exact he (by linear_combination e2 - e1)

/-- **Family `l + ea + kabcd`.** If `k ≠ 0` and the single system is consistent, then `e = 0`.
Project-local (S3.N2-CAC leaf (e)); concerns this displayed family only. -/
theorem eq_zero_of_single_consistent_monoB_shift [CharZero K] {l k e : K} (hk : k ≠ 0)
    (hc : (BollSystem.single
      (C l + C e * X 0 + C k * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K)).Consistent) :
    e = 0 := by
  have hq : ∀ i, (C l + C e * X 0 + C k * X 0 * X 1 * X 2 * X 3 :
      MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
    (lv_deg_add (lv_deg_add (lv_deg_C l) (lv_deg_mul (lv_deg_C e) (lv_deg_X 0)))
      (lv_deg_mul (lv_deg_mul (lv_deg_mul (lv_deg_mul (lv_deg_C k) (lv_deg_X 0)) (lv_deg_X 1))
        (lv_deg_X 2)) (lv_deg_X 3))).trans (by revert i; decide)
  have h1 := (lv_cross hq hc ![1, 1, 2, 3]).1
  have h2 := (lv_cross hq hc ![2, 3, 1, -1]).1
  lv_simp h1
  lv_simp h2
  have e1 : e * (l + e) ^ 2 * k ^ 3 = 0 := by linear_combination (1/36 : K) * h1
  have e2 : e * (l + 2 * e) ^ 2 * k ^ 3 = 0 := by linear_combination (-1/144 : K) * h2
  by_contra he
  simp [he, hk] at e1 e2
  exact he (by linear_combination e2 - e1)

/-- **Family `ka + bcd(l + ea)`.** If `l ≠ 0` and `k ≠ 0`, the single system is not consistent.
Project-local (S3.N2-CAC leaf (e)); concerns this displayed family only. -/
theorem not_single_consistent_N0 [CharZero K] {l k e : K} (hl : l ≠ 0) (hk : k ≠ 0) :
    ¬ (BollSystem.single
      (C k * X 0 + X 1 * X 2 * X 3 * (C l + C e * X 0) : MvPolynomial (Fin 4) K)).Consistent := by
  intro hc
  have hq : ∀ i, (C k * X 0 + X 1 * X 2 * X 3 * (C l + C e * X 0) :
      MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
    (lv_deg_add (lv_deg_mul (lv_deg_C k) (lv_deg_X 0))
      (lv_deg_mul (lv_deg_mul (lv_deg_mul (lv_deg_X 1) (lv_deg_X 2)) (lv_deg_X 3))
        (lv_deg_add (lv_deg_C l) (lv_deg_mul (lv_deg_C e) (lv_deg_X 0))))).trans
      (by revert i; decide)
  have h1 := (lv_cross hq hc ![1, 1, 2, 3]).1
  have h2 := (lv_cross hq hc ![1, 1, 2, 3]).2
  have h3 := (lv_cross hq hc ![2, 3, 1, -1]).1
  lv_simp h1
  lv_simp h2
  lv_simp h3
  have e1 : (4 * l + 3 * e) * (l + e) ^ 2 * k ^ 3 = 0 := by linear_combination (1/12 : K) * h1
  have e2 : (3 * l + 2 * e) * (l + e) ^ 2 * k ^ 3 = 0 := by linear_combination (-1/6 : K) * h2
  have e3 : (2 * l - 3 * e) * (l + 2 * e) ^ 2 * k ^ 3 = 0 := by
    linear_combination (1/48 : K) * h3
  by_cases hle : l + e = 0
  · have h2e : l + 2 * e ≠ 0 := by
      intro h; exact hl (by linear_combination 2 * hle - h)
    simp [h2e, hk] at e3
    exact hl (by linear_combination (1/5 : K) * e3 + (3/5 : K) * hle)
  · simp [hle, hk] at e1 e2
    exact hl (by linear_combination 3 * e2 - 2 * e1)

/-- **Moving-pole family `lcd + kab(c - 1) + eacd`.** If `l ≠ 0` and `k ≠ 0`, the single system
is not consistent. Project-local (S3.N2-CAC leaf (e)); concerns this displayed family only. -/
theorem not_single_consistent_movingPole [CharZero K] {l k e : K} (hl : l ≠ 0) (hk : k ≠ 0) :
    ¬ (BollSystem.single (C l * X 2 * X 3 + C k * X 0 * X 1 * (X 2 - 1) + C e * X 0 * X 2 * X 3 :
      MvPolynomial (Fin 4) K)).Consistent := by
  intro hc
  have hq : ∀ i, (C l * X 2 * X 3 + C k * X 0 * X 1 * (X 2 - 1) + C e * X 0 * X 2 * X 3 :
      MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
    (lv_deg_add (lv_deg_add (lv_deg_mul (lv_deg_mul (lv_deg_C l) (lv_deg_X 2)) (lv_deg_X 3))
      (lv_deg_mul (lv_deg_mul (lv_deg_mul (lv_deg_C k) (lv_deg_X 0)) (lv_deg_X 1))
        (lv_deg_sub (lv_deg_X 2) lv_deg_one)))
      (lv_deg_mul (lv_deg_mul (lv_deg_mul (lv_deg_C e) (lv_deg_X 0)) (lv_deg_X 2))
        (lv_deg_X 3))).trans (by revert i; decide)
  have h1 := (lv_cross hq hc ![1, 2, 3, 0]).2
  have h2 := (lv_cross hq hc ![2, 3, 1, -1]).1
  have h3 := (lv_cross hq hc ![3, 1, 2, -1]).1
  lv_simp h1
  lv_simp h2
  lv_simp h3
  have e1 : k ^ 4 * l * (l + e) = 0 := by linear_combination (1/72 : K) * h1
  have hle : l + e = 0 := by simpa [hl, hk] using e1
  have he : e = -l := by linear_combination hle
  subst he
  have e2 : l - 4 * k = 0 := by
    rcases h2 with ((h | h) | h) | (h | h) | h | h
    · exact absurd h hk
    · norm_num at h
    · linear_combination h
    · exact absurd (by linear_combination (-1/2 : K) * h) hl
    · exact absurd (by linear_combination -h) hl
    · exact absurd h hk
    · norm_num at h
  have e3 : l ^ 2 * (l - 3 * k) * k ^ 3 = 0 := by linear_combination (-1/288 : K) * h3
  simp [hl, hk] at e3
  exact hk (by linear_combination e3 - e2)

end

end IntegrableSystems.CubeType
