module

public import IntegrableSystems.Classification.CubeTypeN2CACCover

/-!
# Moves inside the CAC normal-form list under common Möbius maps

Blueprint chapter `Classification_CubeTypeN2SquareDecl`, section `sec:sqd_moves`.

* `mobPull4_monoQuadA_scale`, …, `mobPull4_affQuad_affine`: the explicit scalings, inversions and
  affine maps of the normal forms (lem:sqd_moves).
* `coeff_mobPull4_squarefree`: the squarefree coefficients of a common Möbius pullback
  (lem:sqd_coeff).
* `list_move_of_mobPull4`: a common Möbius map carrying a CAC normal form to a nonzero multiple of a
  CAC normal form is a scaling (`v = w = 0`), an inversion (`u = z = 0`), or an affine map
  (`w = 0`) between two affine forms (thm:sqd_list_move).

Scope: statements about the CAC normal-form list under common Möbius maps only. No
classification modulo the declared relation, not O2, no BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — coefficients of common Möbius pullbacks -/

private theorem lm_prod_expand (a b : Fin 4 → K) :
    ∏ i, (C (a i) * X i + C (b i) : MvPolynomial (Fin 4) K) =
      Multiaffine.polynomial fun T ↦ (∏ i ∈ T, a i) * ∏ i ∈ Tᶜ, b i := by
  rw [Finset.prod_add, Finset.powerset_univ, Multiaffine.polynomial]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← Finset.compl_eq_univ_sdiff, map_mul, map_prod, map_prod]
  ring

private theorem lm_prod_ite_card (S T : Finset (Fin 4)) (x y : K) :
    ∏ i ∈ T, (if i ∈ S then x else y) = x ^ (S ∩ T).card * y ^ (T \ S).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext i; simp [and_comm]
  · congr 1; ext i; simp

/-- **Coefficients of a common pullback** (lem:sqd_coeff): the coefficient of `X_T` in
`mobPull4 q u v w z` is `∑_S q_S u^{|S∩T|} v^{|S\T|} w^{|T\S|} z^{|(S∪T)ᶜ|}`. Project-local
(common-Möbius transport). -/
theorem coeff_mobPull4_squarefree (q : MvPolynomial (Fin 4) K) (u v w z : K)
    (T : Finset (Fin 4)) :
    (mobPull4 q u v w z).coeff (Multiaffine.squarefreeExponent T) =
      ∑ S : Finset (Fin 4), q.coeff (Multiaffine.squarefreeExponent S) *
        (u ^ (S ∩ T).card * v ^ (S \ T).card * w ^ (T \ S).card * z ^ (S ∪ T)ᶜ.card) := by
  simp only [mobPull4, quadPull, coeff_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have e : (∏ i ∈ S, (C u * X i + C v)) * ∏ i ∈ Sᶜ, (C w * X i + C z) =
      ∏ i, (C (if i ∈ S then u else w) * X i + C (if i ∈ S then v else z) :
        MvPolynomial (Fin 4) K) := by
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.1 hi]
  rw [mul_assoc, e, coeff_C_mul, lm_prod_expand, Multiaffine.coeff_polynomial_squarefree,
    lm_prod_ite_card, lm_prod_ite_card]
  have h1 : (S ∩ Tᶜ) = S \ T := by ext; simp
  have h2 : (Tᶜ \ S) = (S ∪ T)ᶜ := by ext; simp [and_comm]
  rw [h1, h2]
  ring

/-! ## Squarefree coefficient patterns of the normal forms -/

/-- The squarefree coefficients of a binomial `X_P - t X_Q`. -/
private def lmBin (P Q : Finset (Fin 4)) (t : K) (S : Finset (Fin 4)) : K :=
  (if S = P then 1 else 0) + (if S = Q then -t else 0)

/-- The squarefree coefficients of `monoQuadB t`. -/
private def lmB (t : K) (S : Finset (Fin 4)) : K :=
  (if S = {0, 1, 2, 3} then t else 0) + (if S = ∅ then 1 else 0)

/-- The squarefree coefficients of `affQuad α β (-(αβ)) δ`. -/
private def lmL (α β δ : K) (S : Finset (Fin 4)) : K :=
  (if S = {3} then 1 else 0) + (if S = {0} then α * β else 0) + (if S = {1} then -α else 0) +
    (if S = {2} then -β else 0) + (if S = ∅ then -δ else 0)

private theorem lm_A_eq (t : K) : monoQuadA t = Multiaffine.polynomial (lmBin {0, 3} {1, 2} t) := by
  simp only [Multiaffine.polynomial, lmBin, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadA, Finset.prod_insert]
  ring

private theorem lm_C_eq (t : K) : monoQuadC t = Multiaffine.polynomial (lmBin {2, 3} {0, 1} t) := by
  simp only [Multiaffine.polynomial, lmBin, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadC, Finset.prod_insert]
  ring

private theorem lm_D_eq (t : K) : monoQuadD t = Multiaffine.polynomial (lmBin {1, 3} {0, 2} t) := by
  simp only [Multiaffine.polynomial, lmBin, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadD, Finset.prod_insert]
  ring

private theorem lm_B_eq (t : K) : monoQuadB t = Multiaffine.polynomial (lmB t) := by
  simp only [Multiaffine.polynomial, lmB, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadB, Finset.prod_insert]
  ring

private theorem lm_L_eq (α β δ : K) :
    affQuad α β (-(α * β)) δ = Multiaffine.polynomial (lmL α β δ) := by
  simp only [Multiaffine.polynomial, lmL, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [affQuad]
  ring

private theorem lm_mobPull4_poly (c : Finset (Fin 4) → K) (u v w z : K) :
    mobPull4 (Multiaffine.polynomial c) u v w z = ∑ S : Finset (Fin 4), C (c S) *
      ((∏ i ∈ S, (C u * X i + C v)) * ∏ i ∈ Sᶜ, (C w * X i + C z)) := by
  simp only [mobPull4, quadPull, Multiaffine.coeff_polynomial_squarefree, mul_assoc]

/-! ## Explicit moves inside the list -/

/-- **Scaling of `A_t`**: `mobPull4 (monoQuadA t) u 0 0 z = u²z² A_t`. Project-local (the CAC
normal-form list under common Möbius maps). -/
theorem mobPull4_monoQuadA_scale (t u z : K) :
    mobPull4 (monoQuadA t) u 0 0 z = C (u ^ 2 * z ^ 2) * monoQuadA t := by
  have c1 : ({0, 3}ᶜ : Finset (Fin 4)) = {1, 2} := by decide
  have c2 : ({1, 2}ᶜ : Finset (Fin 4)) = {0, 3} := by decide
  rw [lm_A_eq, lm_mobPull4_poly, ← lm_A_eq]
  simp only [lmBin, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [monoQuadA, Finset.prod_insert]
  ring

/-- **Inversion of `A_t`**: `mobPull4 (monoQuadA t) 0 v w 0 = -tv²w² A_{t⁻¹}`. Project-local. -/
theorem mobPull4_monoQuadA_inv {t : K} (ht : t ≠ 0) (v w : K) :
    mobPull4 (monoQuadA t) 0 v w 0 = C (-t * v ^ 2 * w ^ 2) * monoQuadA t⁻¹ := by
  have c1 : ({0, 3}ᶜ : Finset (Fin 4)) = {1, 2} := by decide
  have c2 : ({1, 2}ᶜ : Finset (Fin 4)) = {0, 3} := by decide
  have key : (C t * C t⁻¹ : MvPolynomial (Fin 4) K) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  rw [lm_A_eq, lm_mobPull4_poly]
  simp only [lmBin, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [monoQuadA, Finset.prod_insert]
  linear_combination (-(C v ^ 2 * C w ^ 2 * X 1 * X 2) : MvPolynomial (Fin 4) K) * key

/-- **Scaling of `C_t`**: `mobPull4 (monoQuadC t) u 0 0 z = u²z² C_t`. Project-local. -/
theorem mobPull4_monoQuadC_scale (t u z : K) :
    mobPull4 (monoQuadC t) u 0 0 z = C (u ^ 2 * z ^ 2) * monoQuadC t := by
  have c1 : ({2, 3}ᶜ : Finset (Fin 4)) = {0, 1} := by decide
  have c2 : ({0, 1}ᶜ : Finset (Fin 4)) = {2, 3} := by decide
  rw [lm_C_eq, lm_mobPull4_poly, ← lm_C_eq]
  simp only [lmBin, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [monoQuadC, Finset.prod_insert]
  ring

/-- **Inversion of `C_t`**: `mobPull4 (monoQuadC t) 0 v w 0 = -tv²w² C_{t⁻¹}`. Project-local. -/
theorem mobPull4_monoQuadC_inv {t : K} (ht : t ≠ 0) (v w : K) :
    mobPull4 (monoQuadC t) 0 v w 0 = C (-t * v ^ 2 * w ^ 2) * monoQuadC t⁻¹ := by
  have c1 : ({2, 3}ᶜ : Finset (Fin 4)) = {0, 1} := by decide
  have c2 : ({0, 1}ᶜ : Finset (Fin 4)) = {2, 3} := by decide
  have key : (C t * C t⁻¹ : MvPolynomial (Fin 4) K) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  rw [lm_C_eq, lm_mobPull4_poly]
  simp only [lmBin, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [monoQuadC, Finset.prod_insert]
  linear_combination (-(C v ^ 2 * C w ^ 2 * X 0 * X 1) : MvPolynomial (Fin 4) K) * key

/-- **Scaling of `D_t`**: `mobPull4 (monoQuadD t) u 0 0 z = u²z² D_t`. Project-local. -/
theorem mobPull4_monoQuadD_scale (t u z : K) :
    mobPull4 (monoQuadD t) u 0 0 z = C (u ^ 2 * z ^ 2) * monoQuadD t := by
  have c1 : ({1, 3}ᶜ : Finset (Fin 4)) = {0, 2} := by decide
  have c2 : ({0, 2}ᶜ : Finset (Fin 4)) = {1, 3} := by decide
  rw [lm_D_eq, lm_mobPull4_poly, ← lm_D_eq]
  simp only [lmBin, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [monoQuadD, Finset.prod_insert]
  ring

/-- **Inversion of `D_t`**: `mobPull4 (monoQuadD t) 0 v w 0 = -tv²w² D_{t⁻¹}`. Project-local. -/
theorem mobPull4_monoQuadD_inv {t : K} (ht : t ≠ 0) (v w : K) :
    mobPull4 (monoQuadD t) 0 v w 0 = C (-t * v ^ 2 * w ^ 2) * monoQuadD t⁻¹ := by
  have c1 : ({1, 3}ᶜ : Finset (Fin 4)) = {0, 2} := by decide
  have c2 : ({0, 2}ᶜ : Finset (Fin 4)) = {1, 3} := by decide
  have key : (C t * C t⁻¹ : MvPolynomial (Fin 4) K) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  rw [lm_D_eq, lm_mobPull4_poly]
  simp only [lmBin, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [monoQuadD, Finset.prod_insert]
  linear_combination (-(C v ^ 2 * C w ^ 2 * X 0 * X 2) : MvPolynomial (Fin 4) K) * key

/-- **Scaling of `B_t`**: `mobPull4 (monoQuadB t) u 0 0 z = z⁴ B_{tu⁴/z⁴}` for `z ≠ 0`.
Project-local. -/
theorem mobPull4_monoQuadB_scale (t u : K) {z : K} (hz : z ≠ 0) :
    mobPull4 (monoQuadB t) u 0 0 z = C (z ^ 4) * monoQuadB (t * u ^ 4 / z ^ 4) := by
  have c0 : ((∅ : Finset (Fin 4))ᶜ) = {0, 1, 2, 3} := by decide
  have c1 : ({0, 1, 2, 3}ᶜ : Finset (Fin 4)) = ∅ := by decide
  have key : (C (z ^ 4) * C (t * u ^ 4 / z ^ 4) : MvPolynomial (Fin 4) K) = C t * C u ^ 4 := by
    rw [← map_mul, ← map_pow, ← map_mul]
    congr 1
    field_simp
  rw [lm_B_eq, lm_mobPull4_poly]
  simp only [lmB, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c0, c1]
  simp [monoQuadB, Finset.prod_insert]
  simp only [map_pow] at key ⊢
  linear_combination (-(X 0 * X 1 * X 2 * X 3) : MvPolynomial (Fin 4) K) * key

/-- **Inversion of `B_t`**: `mobPull4 (monoQuadB t) 0 v w 0 = tv⁴ B_{w⁴/(tv⁴)}` for `t, v ≠ 0`.
Project-local. -/
theorem mobPull4_monoQuadB_inv {t v : K} (ht : t ≠ 0) (hv : v ≠ 0) (w : K) :
    mobPull4 (monoQuadB t) 0 v w 0 = C (t * v ^ 4) * monoQuadB (w ^ 4 / (t * v ^ 4)) := by
  have c0 : ((∅ : Finset (Fin 4))ᶜ) = {0, 1, 2, 3} := by decide
  have c1 : ({0, 1, 2, 3}ᶜ : Finset (Fin 4)) = ∅ := by decide
  have key : (C (t * v ^ 4) * C (w ^ 4 / (t * v ^ 4)) : MvPolynomial (Fin 4) K) = C w ^ 4 := by
    rw [← map_mul, ← map_pow]
    congr 1
    field_simp
  rw [lm_B_eq, lm_mobPull4_poly]
  simp only [lmB, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c0, c1]
  simp [monoQuadB, Finset.prod_insert]
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (-(X 0 * X 1 * X 2 * X 3) : MvPolynomial (Fin 4) K) * key

/-- **Affine maps of `L`**: for `u ≠ 0`, `mobPull4 L(α,β,δ) u v 0 z = uz³ L(α,β,δ')` with
`δ' = (δz - v(1-α)(1-β))/u`. Project-local. -/
theorem mobPull4_affQuad_affine (α β δ : K) {u : K} (hu : u ≠ 0) (v z : K) :
    mobPull4 (affQuad α β (-(α * β)) δ) u v 0 z =
      C (u * z ^ 3) * affQuad α β (-(α * β)) ((δ * z - v * (1 - α) * (1 - β)) / u) := by
  have c0 : ((∅ : Finset (Fin 4))ᶜ) = {0, 1, 2, 3} := by decide
  have c3 : ({3}ᶜ : Finset (Fin 4)) = {0, 1, 2} := by decide
  have d0 : ({0}ᶜ : Finset (Fin 4)) = {1, 2, 3} := by decide
  have d1 : ({1}ᶜ : Finset (Fin 4)) = {0, 2, 3} := by decide
  have d2 : ({2}ᶜ : Finset (Fin 4)) = {0, 1, 3} := by decide
  have key : (C u * C ((δ * z - v * (1 - α) * (1 - β)) / u) : MvPolynomial (Fin 4) K) =
      C (δ * z - v * (1 - α) * (1 - β)) := by
    rw [← map_mul]
    congr 1
    field_simp
  rw [lm_L_eq, lm_mobPull4_poly]
  simp only [lmL, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c0, c3, d0, d1, d2]
  simp [affQuad]
  simp only [map_mul, map_sub, map_one] at key ⊢
  linear_combination (C z ^ 3 : MvPolynomial (Fin 4) K) * key

/-! ## The list-move lemma -/

/-- The coefficient sum of `coeff_mobPull4_squarefree` for a coefficient pattern `c`. -/
private def lmE (c : Finset (Fin 4) → K) (u v w z : K) (T : Finset (Fin 4)) : K :=
  ∑ S : Finset (Fin 4), c S *
    (u ^ (S ∩ T).card * v ^ (S \ T).card * w ^ (T \ S).card * z ^ (S ∪ T)ᶜ.card)

/-- Evaluate the right side `lmE c u v w z T` of a goal `e = lmE c u v w z T` for concrete
patterns and a concrete `T`. -/
local macro "lm_ev" : tactic => `(tactic| (
  conv_rhs => simp only [lmE, lmBin, lmB, lmL, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_rhs => simp [Finset.card_compl, Finset.card_sdiff]
  try ring))

private theorem lm_coeff_eq {c c' : Finset (Fin 4) → K} {u v w z k : K}
    (h : mobPull4 (Multiaffine.polynomial c) u v w z = C k * Multiaffine.polynomial c')
    (T : Finset (Fin 4)) : lmE c u v w z T = k * c' T := by
  have e := congrArg (fun p ↦ p.coeff (Multiaffine.squarefreeExponent T)) h
  rw [lmE]
  simpa only [coeff_mobPull4_squarefree, Multiaffine.coeff_polynomial_squarefree,
    coeff_C_mul] using e

private theorem lm_mobPull4_C_mul (κ : K) (q : MvPolynomial (Fin 4) K) (u v w z : K) :
    mobPull4 (C κ * q) u v w z = C κ * mobPull4 q u v w z := by
  simp only [mobPull4, quadPull, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

/-! ### Algebra of the four cases -/

private theorem lm_ne_zero_of_det {u v w z : K} (hdet : u * z - v * w ≠ 0) :
    (v = 0 → u ≠ 0 ∧ z ≠ 0) ∧ (w = 0 → u ≠ 0 ∧ z ≠ 0) ∧ (u = 0 → v ≠ 0 ∧ w ≠ 0) ∧
      (z = 0 → v ≠ 0 ∧ w ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp at hdet

private theorem lm_alg_bin {t u v w z : K} (hdet : u * z - v * w ≠ 0) (ht : t ≠ 0)
    (E0 : v ^ 2 * z ^ 2 - t * v ^ 2 * z ^ 2 = 0) (E1 : u * v * z ^ 2 - t * v ^ 2 * w * z = 0)
    (E3 : u ^ 2 * w * z - t * u * v * w ^ 2 = 0) : (v = 0 ∧ w = 0) ∨ (u = 0 ∧ z = 0) := by
  obtain ⟨hv0, -, -, hz0⟩ := lm_ne_zero_of_det hdet
  by_cases hv : v = 0
  · obtain ⟨hu, hz⟩ := hv0 hv
    subst hv
    have e : u ^ 2 * z * w = 0 := by linear_combination E3
    exact Or.inl ⟨rfl, by simpa [hu, hz] using e⟩
  by_cases hz : z = 0
  · obtain ⟨-, hw⟩ := hz0 hz
    subst hz
    have e : t * v * w ^ 2 * u = 0 := by linear_combination -E3
    exact Or.inr ⟨by simpa [ht, hv, hw] using e, rfl⟩
  exfalso
  have hvz : v * z ≠ 0 := mul_ne_zero hv hz
  have e1 : (1 - t) * (v * z) ^ 2 = 0 := by linear_combination E0
  have ht1 : 1 - t = 0 := (mul_eq_zero.1 e1).resolve_right (pow_ne_zero 2 hvz)
  have e2 : (v * z) * (u * z - v * w) = 0 := by linear_combination E1 - v ^ 2 * w * z * ht1
  exact (mul_ne_zero hvz hdet) e2

private theorem lm_alg_BB {t u v w z : K} (hdet : u * z - v * w ≠ 0) (ht : t ≠ 0)
    (E1 : t * u * v ^ 3 + w * z ^ 3 = 0) (E2 : t * u ^ 2 * v ^ 2 + w ^ 2 * z ^ 2 = 0)
    (E3 : t * u ^ 3 * v + w ^ 3 * z = 0) : (v = 0 ∧ w = 0) ∨ (u = 0 ∧ z = 0) := by
  obtain ⟨-, hw0, -, hz0⟩ := lm_ne_zero_of_det hdet
  have e : w * z ^ 2 * (u * z - v * w) = 0 := by linear_combination u * E1 - v * E2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hdet) with hw | hz
  · obtain ⟨hu, -⟩ := hw0 hw
    subst hw
    have e' : t * u * v ^ 3 = 0 := by linear_combination E1
    exact Or.inl ⟨by simpa [ht, hu] using e', rfl⟩
  · have hz' : z = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz
    obtain ⟨hv, -⟩ := hz0 hz'
    subst hz'
    have e' : t * u ^ 3 * v = 0 := by linear_combination E3
    exact Or.inr ⟨by simpa [ht, hv] using e', rfl⟩

private theorem lm_alg_L {α β δ u v w z : K} (hdet : u * z - v * w ≠ 0)
    (C0 : w ^ 2 * (α * β * v * w + (-α - β + 1) * u * z - δ * w * z) = 0)
    (C1 : w ^ 2 * (-α * v * w + (α * β - β + 1) * u * z - δ * w * z) = 0)
    (C2 : w ^ 2 * (-β * v * w + (α * β - α + 1) * u * z - δ * w * z) = 0)
    (C3 : w ^ 2 * (v * w + (α * β - α - β) * u * z - δ * w * z) = 0)
    (Q : w * z * (-δ * w * z + (α * β - α) * u * z + (1 - β) * v * w) = 0 ∨
      w * z * (-δ * w * z + (α * β - β) * u * z + (1 - α) * v * w) = 0) : w = 0 := by
  by_contra hw
  have hD : w ^ 2 * (v * w - u * z) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hw) fun h ↦ hdet (by linear_combination -h)
  have hα : -α - 1 = 0 := (mul_eq_zero.1 (show (-α - 1) * (w ^ 2 * (v * w - u * z)) = 0 by
    linear_combination C1 - C3)).resolve_right hD
  have hβ : -β - 1 = 0 := (mul_eq_zero.1 (show (-β - 1) * (w ^ 2 * (v * w - u * z)) = 0 by
    linear_combination C2 - C3)).resolve_right hD
  have hα' : α = -1 := by linear_combination -hα
  have hβ' : β = -1 := by linear_combination -hβ
  subst hα' hβ'
  have e3 : v * w + 3 * u * z - δ * w * z = 0 :=
    (mul_eq_zero.1 (show w ^ 2 * (v * w + 3 * u * z - δ * w * z) = 0 by
      linear_combination C3)).resolve_left (pow_ne_zero 2 hw)
  have eq : w * z * (v * w - u * z) = 0 := by
    rcases Q with Q | Q <;> linear_combination Q - w * z * e3
  have hz : z = 0 := by
    rcases mul_eq_zero.1 eq with h | h
    · exact (mul_eq_zero.1 h).resolve_left hw
    · exact absurd (by linear_combination -h) hdet
  subst hz
  have hv : v = 0 := by
    have e : v * w ^ 2 = 0 := by linear_combination e3 * w
    exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero 2 hw)
  exact hdet (by simp [hv])

/-! ### The four cases on coefficient patterns -/

/-- The coefficient patterns of the binomial normal forms `A_t`, `C_t`, `D_t`. -/
private def lmBinNF (c : Finset (Fin 4) → K) : Prop :=
  (∃ t, t ≠ 0 ∧ c = lmBin {0, 3} {1, 2} t) ∨ (∃ t, t ≠ 0 ∧ c = lmBin {2, 3} {0, 1} t) ∨
    (∃ t, t ≠ 0 ∧ c = lmBin {1, 3} {0, 2} t)

/-- The coefficient patterns of the CAC normal forms. -/
private def lmNF (c : Finset (Fin 4) → K) : Prop :=
  (∃ α β δ, c = lmL α β δ) ∨ lmBinNF c ∨ ∃ t, t ≠ 0 ∧ c = lmB t

private theorem lmBinNF_zero {c : Finset (Fin 4) → K} (hc : lmBinNF c) :
    c ∅ = 0 ∧ c {3} = 0 ∧ c {0, 1, 3} = 0 ∧ c {0, 2, 3} = 0 := by
  rcases hc with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ <;>
    simp (config := {decide := true}) [lmBin]

private theorem lmNF_zero3 {c : Finset (Fin 4) → K} (hc : lmNF c) :
    c {1, 2, 3} = 0 ∧ c {0, 2, 3} = 0 ∧ c {0, 1, 3} = 0 ∧ c {0, 1, 2} = 0 ∧
      (c {0, 1} = 0 ∨ c {0, 2} = 0) := by
  rcases hc with ⟨α, β, δ, rfl⟩ | (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩ <;>
    simp (config := {decide := true}) [lmBin, lmB, lmL]

variable {u v w z k : K}

/-- Case (1): a binomial to a binomial. -/
private theorem lm_dir_binbin {c c' : Finset (Fin 4) → K} (hc : lmBinNF c) (hc' : lmBinNF c')
    (hdet : u * z - v * w ≠ 0) (H : ∀ T, lmE c u v w z T = k * c' T) :
    (v = 0 ∧ w = 0) ∨ (u = 0 ∧ z = 0) := by
  obtain ⟨h0, h1, h3, h3'⟩ := lmBinNF_zero hc'
  have e0 := H ∅
  have e1 := H {3}
  have e3 := H {0, 1, 3}
  have e3' := H {0, 2, 3}
  rw [h0, mul_zero] at e0
  rw [h1, mul_zero] at e1
  rw [h3, mul_zero] at e3
  rw [h3', mul_zero] at e3'
  rcases hc with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine lm_alg_bin hdet ht ?_ ?_ ?_
    · refine Eq.trans ?_ e0; lm_ev
    · refine Eq.trans ?_ e1; lm_ev
    · refine Eq.trans ?_ e3; lm_ev
  · refine lm_alg_bin hdet ht ?_ ?_ ?_
    · refine Eq.trans ?_ e0; lm_ev
    · refine Eq.trans ?_ e1; lm_ev
    · refine Eq.trans ?_ e3'; lm_ev
  · refine lm_alg_bin hdet ht ?_ ?_ ?_
    · refine Eq.trans ?_ e0; lm_ev
    · refine Eq.trans ?_ e1; lm_ev
    · refine Eq.trans ?_ e3; lm_ev

/-- Case (2): `B_t` to a binomial is impossible. -/
private theorem lm_dir_Bbin {c' : Finset (Fin 4) → K} {t : K} (hc' : lmBinNF c') (hk : k ≠ 0)
    (H : ∀ T, lmE (lmB t) u v w z T = k * c' T) : False := by
  have a : ∀ T ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))),
      t * u ^ 2 * v ^ 2 + w ^ 2 * z ^ 2 = lmE (lmB t) u v w z T := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl <;> lm_ev
  have key : ∀ T₁ T₂, T₁ ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) →
      T₂ ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) →
      c' T₁ = 1 → c' T₂ = 0 → False := by
    intro T₁ T₂ h₁ h₂ e₁ e₂
    have := (a T₁ h₁).trans (H T₁)
    rw [a T₂ h₂, H T₂, e₁, e₂] at this
    exact hk (by simpa using this.symm)
  rcases hc' with ⟨t', -, rfl⟩ | ⟨t', -, rfl⟩ | ⟨t', -, rfl⟩
  · exact key {0, 3} {0, 1} (by decide) (by decide)
      (by simp (config := {decide := true}) [lmBin]) (by simp (config := {decide := true}) [lmBin])
  · exact key {2, 3} {0, 2} (by decide) (by decide)
      (by simp (config := {decide := true}) [lmBin]) (by simp (config := {decide := true}) [lmBin])
  · exact key {1, 3} {0, 1} (by decide) (by decide)
      (by simp (config := {decide := true}) [lmBin]) (by simp (config := {decide := true}) [lmBin])

/-- Case (3): `B_t` to `B_{t'}`. -/
private theorem lm_dir_BB {t t' : K} (ht : t ≠ 0) (hdet : u * z - v * w ≠ 0)
    (H : ∀ T, lmE (lmB t) u v w z T = k * lmB t' T) : (v = 0 ∧ w = 0) ∨ (u = 0 ∧ z = 0) := by
  have e1 := H {0}
  have e2 := H {0, 1}
  have e3 := H {0, 1, 2}
  simp (config := {decide := true}) only [lmB, ite_false, add_zero, mul_zero] at e1 e2 e3
  refine lm_alg_BB hdet ht ?_ ?_ ?_
  · refine Eq.trans ?_ e1; lm_ev
  · refine Eq.trans ?_ e2; lm_ev
  · refine Eq.trans ?_ e3; lm_ev

/-- Case (4): the affine form `L` to any normal form. -/
private theorem lm_dir_L {c' : Finset (Fin 4) → K} {α β δ : K} (hc' : lmNF c') (hk : k ≠ 0)
    (hdet : u * z - v * w ≠ 0) (H : ∀ T, lmE (lmL α β δ) u v w z T = k * c' T) :
    w = 0 ∧ ∃ α' β' δ', c' = lmL α' β' δ' := by
  obtain ⟨z0, z1, z2, z3, zq⟩ := lmNF_zero3 hc'
  have e0 := H {1, 2, 3}
  have e1 := H {0, 2, 3}
  have e2 := H {0, 1, 3}
  have e3 := H {0, 1, 2}
  rw [z0, mul_zero] at e0
  rw [z1, mul_zero] at e1
  rw [z2, mul_zero] at e2
  rw [z3, mul_zero] at e3
  have hw : w = 0 := by
    refine lm_alg_L (α := α) (β := β) (δ := δ) hdet ?_ ?_ ?_ ?_ ?_
    · refine Eq.trans ?_ e0; lm_ev
    · refine Eq.trans ?_ e1; lm_ev
    · refine Eq.trans ?_ e2; lm_ev
    · refine Eq.trans ?_ e3; lm_ev
    · rcases zq with zq | zq
      · left
        have e := H {0, 1}
        rw [zq, mul_zero] at e
        refine Eq.trans ?_ e; lm_ev
      · right
        have e := H {0, 2}
        rw [zq, mul_zero] at e
        refine Eq.trans ?_ e; lm_ev
  subst hw
  refine ⟨rfl, ?_⟩
  have key : ∀ T, (T = {0, 3} ∨ T = {2, 3} ∨ T = {1, 3} ∨ T = {0, 1, 2, 3}) →
      k * c' T = 0 := by
    intro T hT
    rw [← H T]
    symm
    rcases hT with rfl | rfl | rfl | rfl <;> lm_ev
  rcases hc' with hL | (⟨t', -, rfl⟩ | ⟨t', -, rfl⟩ | ⟨t', -, rfl⟩) | ⟨t', ht', rfl⟩
  · exact hL
  · have := key {0, 3} (Or.inl rfl)
    simp (config := {decide := true}) [lmBin, hk] at this
  · have := key {2, 3} (Or.inr (Or.inl rfl))
    simp (config := {decide := true}) [lmBin, hk] at this
  · have := key {1, 3} (Or.inr (Or.inr (Or.inl rfl)))
    simp (config := {decide := true}) [lmBin, hk] at this
  · have := key {0, 1, 2, 3} (Or.inr (Or.inr (Or.inr rfl)))
    simp (config := {decide := true}) [lmB, hk, ht'] at this

private theorem lm_ne_L {c : Finset (Fin 4) → K} (h : c {3} = 0) {α β δ : K} :
    c ≠ lmL α β δ := by
  rintro rfl
  simp (config := {decide := true}) [lmL] at h

/-- The common pullback by the inverse map `(z, -v, -w, u)` (symmetry step). -/
private theorem lm_inv {c c' : Finset (Fin 4) → K} (hk : k ≠ 0) (hdet : u * z - v * w ≠ 0)
    (h : mobPull4 (Multiaffine.polynomial c) u v w z = C k * Multiaffine.polynomial c') :
    mobPull4 (Multiaffine.polynomial c') z (-v) (-w) u =
      C ((u * z - v * w) ^ 4 / k) * Multiaffine.polynomial c := by
  have e := congrArg (fun p ↦ mobPull4 p z (-v) (-w) u) h
  rw [mobPull4_mobPull4_inv (Multiaffine.degreeOf_polynomial_le_one c) hdet,
    lm_mobPull4_C_mul] at e
  calc mobPull4 (Multiaffine.polynomial c') z (-v) (-w) u
      = C k⁻¹ * (C k * mobPull4 (Multiaffine.polynomial c') z (-v) (-w) u) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]
    _ = C ((u * z - v * w) ^ 4 / k) * Multiaffine.polynomial c := by
        rw [← e, ← mul_assoc, ← map_mul, div_eq_inv_mul]

/-- The list-move lemma on coefficient patterns. -/
private theorem lm_core {c c' : Finset (Fin 4) → K} (hc : lmNF c) (hc' : lmNF c') (hk : k ≠ 0)
    (hdet : u * z - v * w ≠ 0)
    (h : mobPull4 (Multiaffine.polynomial c) u v w z = C k * Multiaffine.polynomial c') :
    (v = 0 ∧ w = 0) ∨ (u = 0 ∧ z = 0) ∨
      (w = 0 ∧ (∃ α β δ, c = lmL α β δ) ∧ ∃ α β δ, c' = lmL α β δ) := by
  have H := lm_coeff_eq h
  have H' := lm_coeff_eq (lm_inv hk hdet h)
  have hdet' : z * u - -v * -w ≠ 0 := fun e ↦ hdet (by linear_combination e)
  have hk' : (u * z - v * w) ^ 4 / k ≠ 0 := div_ne_zero (pow_ne_zero 4 hdet) hk
  rcases hc with ⟨α, β, δ, rfl⟩ | hb | ⟨t, ht, rfl⟩
  · obtain ⟨hw, hL'⟩ := lm_dir_L hc' hk hdet H
    exact Or.inr (Or.inr ⟨hw, ⟨α, β, δ, rfl⟩, hL'⟩)
  · rcases hc' with ⟨α, β, δ, rfl⟩ | hb' | ⟨t', -, rfl⟩
    · obtain ⟨-, α', β', δ', e⟩ := lm_dir_L (Or.inr (Or.inl hb)) hk' hdet' H'
      exact absurd e (lm_ne_L (lmBinNF_zero hb).2.1)
    · exact (lm_dir_binbin hb hb' hdet H).imp id Or.inl
    · exact (lm_dir_Bbin hb hk' H').elim
  · rcases hc' with ⟨α, β, δ, rfl⟩ | hb' | ⟨t', -, rfl⟩
    · obtain ⟨-, α', β', δ', e⟩ := lm_dir_L (Or.inr (Or.inr ⟨t, ht, rfl⟩)) hk' hdet' H'
      exact absurd e (lm_ne_L (by simp (config := {decide := true}) [lmB]))
    · exact (lm_dir_Bbin hb' hk H).elim
    · exact (lm_dir_BB ht hdet H).imp id Or.inl

private theorem lm_of_cacNormalForm {N : MvPolynomial (Fin 4) K} (hN : CACNormalForm N) :
    ∃ κ c, κ ≠ 0 ∧ lmNF c ∧ N = C κ * Multiaffine.polynomial c := by
  obtain ⟨κ, hκ, hN⟩ := hN
  rcases hN with ⟨α, β, δ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact ⟨κ, _, hκ, Or.inl ⟨α, β, δ, rfl⟩, by rw [lm_L_eq]⟩
  · exact ⟨κ, _, hκ, Or.inr (Or.inl (Or.inl ⟨t, ht, rfl⟩)), by rw [lm_A_eq]⟩
  · exact ⟨κ, _, hκ, Or.inr (Or.inr ⟨t, ht, rfl⟩), by rw [lm_B_eq]⟩
  · exact ⟨κ, _, hκ, Or.inr (Or.inl (Or.inr (Or.inl ⟨t, ht, rfl⟩))), by rw [lm_C_eq]⟩
  · exact ⟨κ, _, hκ, Or.inr (Or.inl (Or.inr (Or.inr ⟨t, ht, rfl⟩))), by rw [lm_D_eq]⟩

/-- **List-move lemma** (thm:sqd_list_move, any field): if a common Möbius map `(u, v, w, z)`
with `uz - vw ≠ 0` carries a CAC normal form `N` to a nonzero multiple of a CAC normal form `N'`,
then it is a scaling (`v = w = 0`), an inversion (`u = z = 0`), or an affine map (`w = 0`) and
both `N` and `N'` are nonzero multiples of affine forms `L(α, β, δ)`. A statement about the CAC
normal-form list under common Möbius maps; no classification modulo the declared relation, not
O2, no BHCC. Project-local. -/
theorem list_move_of_mobPull4 {N N' : MvPolynomial (Fin 4) K} (hN : CACNormalForm N)
    (hN' : CACNormalForm N') {u v w z κ : K} (hdet : u * z - v * w ≠ 0) (hκ : κ ≠ 0)
    (h : mobPull4 N u v w z = C κ * N') :
    (v = 0 ∧ w = 0) ∨ (u = 0 ∧ z = 0) ∨
      (w = 0 ∧ (∃ κ₁ α β δ : K, κ₁ ≠ 0 ∧ N = C κ₁ * affQuad α β (-(α * β)) δ) ∧
        ∃ κ₂ α β δ : K, κ₂ ≠ 0 ∧ N' = C κ₂ * affQuad α β (-(α * β)) δ) := by
  obtain ⟨κ₁, c, hκ₁, hc, rfl⟩ := lm_of_cacNormalForm hN
  obtain ⟨κ₂, c', hκ₂, hc', rfl⟩ := lm_of_cacNormalForm hN'
  rw [lm_mobPull4_C_mul] at h
  have h2 : mobPull4 (Multiaffine.polynomial c) u v w z =
      C (κ₁⁻¹ * (κ * κ₂)) * Multiaffine.polynomial c' := by
    calc mobPull4 (Multiaffine.polynomial c) u v w z
        = C κ₁⁻¹ * (C κ₁ * mobPull4 (Multiaffine.polynomial c) u v w z) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ₁, map_one, one_mul]
      _ = C (κ₁⁻¹ * (κ * κ₂)) * Multiaffine.polynomial c' := by
          rw [h, map_mul, map_mul]
          ring
  have hk : κ₁⁻¹ * (κ * κ₂) ≠ 0 := mul_ne_zero (inv_ne_zero hκ₁) (mul_ne_zero hκ hκ₂)
  rcases lm_core hc hc' hk hdet h2 with h | h | ⟨hw, ⟨α, β, δ, rfl⟩, ⟨α', β', δ', rfl⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hw, ⟨κ₁, α, β, δ, hκ₁, by rw [lm_L_eq]⟩,
      ⟨κ₂, α', β', δ', hκ₂, by rw [lm_L_eq]⟩⟩)

end

end IntegrableSystems.CubeType
