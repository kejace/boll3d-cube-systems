module

public import IntegrableSystems.Classification.CubeTypeN2CACMobius
public import IntegrableSystems.Classification.CubeTypeN2CACBaseSlope

/-!
# Composition of common Möbius pullbacks, translated base slopes, a reciprocal obstruction

Blueprint chapter `Classification_CubeTypeN2CACTranslate`.

* `mobPull4_mobPull4` (any field): common pullbacks of a multi-affine `q` compose by the matrix
  product; `mobPull4_scalar`, `mobPull4_mobPull4_inv_any`,
  `mobPull4_mobPull4_inv_of_det_eq_zero`: the inverse identity for every determinant (both sides
  vanish when `Δ = 0`). The existing `mobPull4_mobPull4_inv` (`Δ ≠ 0`) is unchanged.
* `mobPull4_translate_eq_aeval`, `irreducible_mobPull4_translate`,
  `slotSlopePoly_mobPull4_translate`: the pullback by `(1, r, 0, 1)` is the substitution
  `Xᵢ ↦ Xᵢ + r`; it preserves irreducibility and turns the slope `κ (X₀ - r)` into `κ X₀`.
* `single_consistent_monoQuadA_of_translated_slope` (`Infinite K`): an irreducible multi-affine
  `q` with slope `κ (X₀ - r)`, `κ ≠ 0`, and consistent single system is the translate of
  `κ · monoQuadA λ`, `λ ≠ 0`.
* `reciprocal_difference_not_consistent` (`CharZero K`): the rule `d = κ a + δ + ν/(c - b)`,
  `ν ≠ 0`, is not consistent (one explicit regular datum).

Scope: transport infrastructure and one stratum corollary (slopes `κ (X₀ - r)`), plus one
terminal obstruction; the reduction of other strata to these is not proved. Not a CAC, N2 or O2
classification, and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — composition of common Möbius pullbacks -/

/-- The product `∏ᵢ (αᵢ Xᵢ + βᵢ)` of affine factors in distinct variables. -/
private def affProd (α β : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  ∏ i, (C (α i) * X i + C (β i))

private theorem affProd_expand (α β : Fin 4 → K) :
    affProd α β = Multiaffine.polynomial fun T ↦ (∏ i ∈ T, α i) * ∏ i ∈ Tᶜ, β i := by
  rw [affProd, Finset.prod_add, Finset.powerset_univ, Multiaffine.polynomial]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← Finset.compl_eq_univ_sdiff, map_mul, map_prod, map_prod]
  ring

private theorem coeff_affProd (α β : Fin 4 → K) (T : Finset (Fin 4)) :
    (affProd α β).coeff (Multiaffine.squarefreeExponent T) = (∏ i ∈ T, α i) * ∏ i ∈ Tᶜ, β i := by
  rw [affProd_expand, Multiaffine.coeff_polynomial_squarefree]

private theorem mobPull4_affProd (α β : Fin 4 → K) (u v w z : K) :
    mobPull4 (affProd α β) u v w z =
      affProd (fun i ↦ α i * u + β i * w) (fun i ↦ α i * v + β i * z) := by
  simp only [mobPull4, quadPull, coeff_affProd]
  have e : ∀ i, (C (α i * u + β i * w) * X i + C (α i * v + β i * z) : MvPolynomial (Fin 4) K) =
      C (α i) * (C u * X i + C v) + C (β i) * (C w * X i + C z) := fun i ↦ by
    simp only [map_add, map_mul]
    ring
  rw [affProd, Finset.prod_congr rfl fun i _ ↦ e i, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Finset.compl_eq_univ_sdiff, Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_mul,
    map_prod, map_prod]
  ring

private theorem mobPull4_sum_C_mul (c : Finset (Fin 4) → K)
    (p : Finset (Fin 4) → MvPolynomial (Fin 4) K) (u v w z : K) :
    mobPull4 (∑ S, C (c S) * p S) u v w z = ∑ S, C (c S) * mobPull4 (p S) u v w z := by
  simp only [mobPull4, quadPull, coeff_sum, coeff_C_mul, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  ring

private theorem mobPull4_eq_sum_affProd (q : MvPolynomial (Fin 4) K) (u v w z : K) :
    mobPull4 q u v w z = ∑ S : Finset (Fin 4), C (q.coeff (Multiaffine.squarefreeExponent S)) *
      affProd (fun i ↦ if i ∈ S then u else w) (fun i ↦ if i ∈ S then v else z) := by
  simp only [mobPull4, quadPull]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_assoc, affProd, ← Finset.prod_mul_prod_compl S]
  congr 2
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.1 hi]

/-- **Composition.** Common Möbius pullbacks of a multi-affine `q` compose by the matrix product,
over every field. Project-local (common-Möbius transport). -/
theorem mobPull4_mobPull4 {q : MvPolynomial (Fin 4) K} (_hq : ∀ i, q.degreeOf i ≤ 1)
    (u v w z u' v' w' z' : K) :
    mobPull4 (mobPull4 q u v w z) u' v' w' z' =
      mobPull4 q (u * u' + v * w') (u * v' + v * z') (w * u' + z * w') (w * v' + z * z') := by
  rw [mobPull4_eq_sum_affProd q u v w z, mobPull4_sum_C_mul, mobPull4_eq_sum_affProd q]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mobPull4_affProd]
  congr 2 <;> funext i <;> split_ifs <;> ring

/-- The scalar pullback `(t, 0, 0, t)` multiplies a multi-affine `q` by `t⁴`. Project-local. -/
theorem mobPull4_scalar {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (t : K) :
    mobPull4 q t 0 0 t = C (t ^ 4) * q := by
  conv_rhs => rw [← Multiaffine.polynomial_recover q hq]
  rw [Multiaffine.polynomial, Finset.mul_sum]
  simp only [mobPull4, quadPull, map_zero, zero_mul, add_zero, zero_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Multiaffine.recover]
  have h : C (t ^ 4) = (C t : MvPolynomial (Fin 4) K) ^ S.card * C t ^ Sᶜ.card := by
    rw [← pow_add, Finset.card_add_card_compl, Fintype.card_fin, map_pow]
  rw [h]
  ring

/-- **Inverse identity for every determinant.** Pulling back by `(z, -v, -w, u)` returns
`Δ⁴ q`, `Δ = u z - v w`, also when `Δ = 0`. Project-local (common-Möbius transport). -/
theorem mobPull4_mobPull4_inv_any {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (u v w z : K) :
    mobPull4 (mobPull4 q u v w z) z (-v) (-w) u = C ((u * z - v * w) ^ 4) * q := by
  rw [mobPull4_mobPull4 hq, ← mobPull4_scalar hq]
  congr 1 <;> ring

/-- With zero determinant the double pullback vanishes. Project-local. -/
theorem mobPull4_mobPull4_inv_of_det_eq_zero {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {u v w z : K} (h : u * z - v * w = 0) :
    mobPull4 (mobPull4 q u v w z) z (-v) (-w) u = 0 := by
  rw [mobPull4_mobPull4_inv_any hq, h]
  simp

/-! ## Translated base slope -/

/-- The translation `(1, r, 0, 1)` is the substitution `Xᵢ ↦ Xᵢ + r`. Project-local. -/
theorem mobPull4_translate_eq_aeval {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (r : K) : mobPull4 q 1 r 0 1 = aeval (fun i ↦ X i + C r) q := by
  conv_rhs => rw [← Multiaffine.polynomial_recover q hq]
  simp only [Multiaffine.polynomial, Multiaffine.recover, map_sum, map_mul, aeval_C,
    algebraMap_eq, map_prod, aeval_X, mobPull4, quadPull, map_one, one_mul, map_zero, zero_mul,
    zero_add, Finset.prod_const_one, mul_one]

/-- The substitution `Xᵢ ↦ Xᵢ + r` as an algebra automorphism. -/
private def translateEquiv (r : K) : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C r) (aeval fun i ↦ X i - C r)
    (by ext i; simp) (by ext i; simp)

/-- Translation preserves irreducibility. Project-local. -/
theorem irreducible_mobPull4_translate {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (r : K) :
    Irreducible (mobPull4 q 1 r 0 1) := by
  rw [mobPull4_translate_eq_aeval hq]
  exact hirr.map (translateEquiv r)

omit [Field K] in
private theorem update_three_tr (p : Fin 4 → K) (s : K) :
    Function.update p 3 s = ![p 0, p 1, p 2, s] := by
  funext j
  fin_cases j <;> rfl

/-- Translation turns the last-slot slope `κ (X₀ - r)` into `κ X₀`. Project-local. -/
theorem slotSlopePoly_mobPull4_translate [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ r : K} (hP : slotSlopePoly q 3 = C κ * (X 0 - C r)) :
    slotSlopePoly (mobPull4 q 1 r 0 1) 3 = C κ * X 0 := by
  apply MvPolynomial.funext
  intro p
  have h : ∀ y : K, (0 : K) * y + 1 ≠ 0 := fun y ↦ by simp
  rw [eval_slotSlopePoly, slotSlope, update_three_tr, update_three_tr,
    eval_mobPull4_slot3 hq (h _) (h _) (h _), eval_mobPull4_slot3 hq (h _) (h _) (h _)]
  have hs := eval_slotSlopePoly q 3
    ![mobMap 1 r 0 1 (p 0), mobMap 1 r 0 1 (p 1), mobMap 1 r 0 1 (p 2), 0]
  rw [hP, slotSlope, update_three_tr, update_three_tr] at hs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hs
  rw [q4Slope, ← hs]
  simp [mobMap]
  ring

/-- **Translated base slope.** Over an infinite field, an irreducible multi-affine `q` with
last-slot slope `κ (X₀ - r)`, `κ ≠ 0`, and consistent single system is the translate by `-r` of
`κ · monoQuadA λ`, `λ ≠ 0`. Project-local; this stratum only, not a CAC classification. -/
theorem single_consistent_monoQuadA_of_translated_slope [Infinite K]
    {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) {κ r : K} (hκ : κ ≠ 0)
    (hP : slotSlopePoly q 3 = C κ * (X 0 - C r)) (hirr : Irreducible q)
    (hc : (BollSystem.single q).Consistent) :
    ∃ c : K, c ≠ 0 ∧ mobPull4 q 1 r 0 1 = C κ * monoQuadA c ∧
      q = mobPull4 (C κ * monoQuadA c) 1 (-r) 0 1 := by
  have hdet : (1 : K) * 1 - r * 0 ≠ 0 := by simp
  have hP' := slotSlopePoly_mobPull4_translate hq hP
  have hreg : ∃ d, (BollSystem.single (mobPull4 q 1 r 0 1)).Regular d :=
    ⟨fun _ ↦ 1, (single_regular_iff_of_base_slope hP' hκ _).2
      ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero⟩⟩
  have hc' := single_mobPull4_consistent hq hdet hc hreg
  obtain ⟨c, hc0, he⟩ := single_consistent_monoQuadA_of_base_slope_irreducible
    (mobPull4_degreeOf_le q 1 r 0 1) hκ hP' (irreducible_mobPull4_translate hq hirr r) hc'
  refine ⟨c, hc0, he, ?_⟩
  have hinv := mobPull4_mobPull4_inv_any hq 1 r 0 1
  rw [he, neg_zero] at hinv
  rw [hinv]
  simp

/-! ## A reciprocal-difference obstruction -/

/-- `(X₃ - κ X₀ - δ)(X₂ - X₁) - ν`, the rule `d = κ a + δ + ν/(c - b)`. -/
private abbrev recipPoly (κ δ ν : K) : MvPolynomial (Fin 4) K :=
  (X 3 - C κ * X 0 - C δ) * (X 2 - X 1) - C ν

private theorem q4Slope_recip (κ δ ν a b c : K) : q4Slope (recipPoly κ δ ν) a b c = c - b := by
  simp [q4Slope, recipPoly]
  ring

private theorem q4Solve_recip (κ δ ν a b c : K) (h : c - b ≠ 0) :
    q4Solve (recipPoly κ δ ν) a b c = κ * a + δ + ν / (c - b) := by
  rw [q4Solve, q4Slope_recip]
  simp [recipPoly]
  field_simp
  ring

/-- **Reciprocal-difference obstruction.** In characteristic `0`, the rule
`d = κ a + δ + ν/(c - b)` with `ν ≠ 0` is not consistent: at the regular datum `(0, 0, 1, 3)` the
three tops are `3κ + δ + 6`, `δ - 3/2`, `κ + δ - 2`. Project-local; terminal step only. -/
theorem reciprocal_difference_not_consistent [CharZero K] (κ δ : K) {ν : K} (hν : ν ≠ 0) :
    ¬ (BollSystem.single ((X 3 - C κ * X 0 - C δ) * (X 2 - X 1) - C ν :
      MvPolynomial (Fin 4) K)).Consistent := by
  change ¬ (BollSystem.single (recipPoly κ δ ν)).Consistent
  intro hc
  set S := BollSystem.single (recipPoly κ δ ν) with hS
  set d : Fin 4 → K := ![0, 0, 1, 3] with hd
  have h12 : S.x₁₂ d = δ + ν := by
    change q4Solve (recipPoly κ δ ν) 0 0 1 = _
    rw [q4Solve_recip _ _ _ _ _ _ (by norm_num)]
    ring
  have h23 : S.x₂₃ d = δ + ν / 2 := by
    change q4Solve (recipPoly κ δ ν) 0 1 3 = _
    rw [q4Solve_recip _ _ _ _ _ _ (by norm_num)]
    norm_num
  have h13 : S.x₁₃ d = δ + ν / 3 := by
    change q4Solve (recipPoly κ δ ν) 0 0 3 = _
    rw [q4Solve_recip _ _ _ _ _ _ (by norm_num)]
    norm_num
  have sA : δ + ν / 2 - (δ + ν / 3) ≠ 0 := by
    have e : δ + ν / 2 - (δ + ν / 3) = ν / 6 := by ring
    rw [e]
    exact div_ne_zero hν (by norm_num)
  have sB : δ + ν / 3 - (δ + ν) ≠ 0 := by
    have e : δ + ν / 3 - (δ + ν) = -(2 * ν / 3) := by ring
    rw [e, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero two_ne_zero hν) (by norm_num)
  have sC : δ + ν / 2 - (δ + ν) ≠ 0 := by
    have e : δ + ν / 2 - (δ + ν) = -(ν / 2) := by ring
    rw [e, neg_ne_zero]
    exact div_ne_zero hν two_ne_zero
  have hA : S.topA d = 3 * κ + δ + 6 := by
    change q4Solve (recipPoly κ δ ν) 3 (S.x₁₃ d) (S.x₂₃ d) = _
    rw [h13, h23, q4Solve_recip _ _ _ _ _ _ sA]
    field_simp
    linear_combination 6 * mul_inv_cancel₀ hν
  have hB : S.topB d = δ - 3 / 2 := by
    change q4Solve (recipPoly κ δ ν) 0 (S.x₁₂ d) (S.x₁₃ d) = _
    rw [h12, h13, q4Solve_recip _ _ _ _ _ _ sB]
    field_simp
    linear_combination -3 * mul_inv_cancel₀ hν
  have hC : S.topC d = κ + δ - 2 := by
    change q4Solve (recipPoly κ δ ν) 1 (S.x₁₂ d) (S.x₂₃ d) = _
    rw [h12, h23, q4Solve_recip _ _ _ _ _ _ sC]
    field_simp
    linear_combination -2 * mul_inv_cancel₀ hν
  have hreg : S.Regular d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change q4Slope (recipPoly κ δ ν) 0 0 1 ≠ 0
      rw [q4Slope_recip]
      norm_num
    · change q4Slope (recipPoly κ δ ν) 0 1 3 ≠ 0
      rw [q4Slope_recip]
      norm_num
    · change q4Slope (recipPoly κ δ ν) 0 0 3 ≠ 0
      rw [q4Slope_recip]
      norm_num
    · change q4Slope (recipPoly κ δ ν) 3 (S.x₁₃ d) (S.x₂₃ d) ≠ 0
      rw [q4Slope_recip, h13, h23]
      exact sA
    · change q4Slope (recipPoly κ δ ν) 0 (S.x₁₂ d) (S.x₁₃ d) ≠ 0
      rw [q4Slope_recip, h12, h13]
      exact sB
    · change q4Slope (recipPoly κ δ ν) 1 (S.x₁₂ d) (S.x₂₃ d) ≠ 0
      rw [q4Slope_recip, h12, h23]
      exact sC
  obtain ⟨e1, e2⟩ := hc.2 d hreg
  rw [hA, hB] at e1
  rw [hB, hC] at e2
  have h9 : (9 : K) = 0 := by linear_combination e1 + 3 * e2
  norm_num at h9

end

end IntegrableSystems.CubeType
