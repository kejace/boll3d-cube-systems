module

public import IntegrableSystems.Classification.CubeTypePlusPlusPlusInversion
public import IntegrableSystems.Classification.CubeTypePlusPlusPlusRoots

/-!
# The class `(+++)`: root patterns of the diagonal polynomial

For a `(+++)`-signed coefficient vector `c` on `Fin 8` with cross vanishing (characteristic `0`):

* gauge algebra on coefficient vectors: `coeff_eq_of_residual_eq`, `translC_add`, `translC_zero`,
  `translC_translC`, the symmetric vectors `α ∘ cardIdx` (`translC_cardIdx`, `invC_cardIdx`,
  `pppDiag_cardIdx`) and the invariant quartic family `pppICoeff`;
* the two difference polynomials `ppp_delta_EF`, `ppp_delta_EO` and their vanishing at every root
  of the diagonal, `ppp_delta_eq_zero_of_root`;
* supports at the extremes: `ppp_vanish_above_natDegree`, `ppp_top_four`;
* the diagonal pattern `(4, 1⁴)` is excluded: `ppp_not_cross_of_four_root_three_others`,
  `ppp_not_cross_of_four_inf_three_roots`;
* high multiplicities: `ppp_pattern_eight`, `ppp_eq_const_of_natDegree_zero`,
  `ppp_pattern_seven`, `ppp_pattern_four_four_normal`, `ppp_pattern_four_four_inf`;
* five distinct roots and a simple root force a symmetric vector: `ppp_eq_cardIdx_add_I`,
  `ppp_symmetric_of_five_roots`.

Scope: necessary conditions for cross vanishing only (which is implied by generic agreement).
The finite cover over the algebraic closure, sufficiency on nonempty domains, the `(+++)`
classification, O2 and BHCC are open. Nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine IntegrableSystems.CubeType.Symmetry
open SymmetricOctic (cardIdx)

/-! ## Project-local Mathlib supplement — coefficient-level gauge algebra -/

section Gauge

variable {K : Type*} [Field K]

/-- **Coefficients are determined by the residual** (infinite field). Project-local: the
faithfulness of `residual` on coefficient vectors over `Fin 8`. -/
theorem coeff_eq_of_residual_eq [Infinite K] {c d : Coefficients (Fin 8) K}
    (h : ∀ f : Fin 8 → K, residual c f = residual d f) : c = d :=
  polynomial_injective (MvPolynomial.funext fun x ↦ by
    rw [eval_polynomial, eval_polynomial, h])

/-- **Translation is additive** in the coefficient vector (any commutative ring). -/
theorem translC_add {A : Type*} [CommRing A] (r : A) (c d : Finset (Fin 8) → A) :
    translC r (c + d) = translC r c + translC r d := by
  funext S
  simp only [translC, Pi.add_apply, add_mul, ← sum_add_distrib]
  refine sum_congr rfl fun T _ ↦ ?_
  split_ifs <;> simp

/-- **Translation by zero is the identity** (any commutative ring). -/
theorem translC_zero {A : Type*} [CommRing A] (c : Finset (Fin 8) → A) : translC 0 c = c := by
  funext S
  rw [translC, sum_eq_single S]
  · simp
  · intro T _ hT
    split_ifs with hST
    · have : S.card < T.card := card_lt_card (ssubset_of_subset_of_ne hST (Ne.symm hT))
      rw [zero_pow (by omega), mul_zero]
    · rfl
  · simp

/-- **Composition of translations** (infinite field):
`translC a (translC b c) = translC (a + b) c`. -/
theorem translC_translC [Infinite K] (a b : K) (c : Coefficients (Fin 8) K) :
    translC a (translC b c) = translC (a + b) c := by
  refine coeff_eq_of_residual_eq fun f ↦ ?_
  rw [residual_translC, residual_translC, residual_translC]
  congr 1
  funext i
  ring

private theorem residual_eq_homogC_one (c : Coefficients (Fin 8) K) (f : Fin 8 → K) :
    residual c f = homogC c f 1 := by
  simp [homogC, residual, Multiaffine.monomial]

/-- **Translation of a symmetric vector** (infinite field):
`translC r (α ∘ cardIdx) = (transl r α) ∘ cardIdx`. -/
theorem translC_cardIdx [Infinite K] (r : K) (α : Fin 9 → K) :
    translC r (fun S ↦ α (cardIdx S)) = fun S ↦ SymmetricOctic.transl r α (cardIdx S) := by
  refine coeff_eq_of_residual_eq fun f ↦ ?_
  rw [residual_translC, residual_eq_homogC_one, residual_eq_homogC_one]
  change SymmetricOctic.homogVal α _ 1 = SymmetricOctic.homogVal _ f 1
  rw [← SymmetricOctic.homogVal_transl]
  congr 1
  funext i
  simp

/-- **Inversion of a symmetric vector** (any commutative ring):
`invC (α ∘ cardIdx) = (α ∘ rev) ∘ cardIdx`. -/
theorem invC_cardIdx {A : Type*} [CommRing A] (α : Fin 9 → A) :
    invC (fun S ↦ α (cardIdx S)) = fun S ↦ α (cardIdx S).rev := by
  funext S
  simp only [invC]
  congr 1
  ext
  have := S.card_le_univ
  simp only [Fintype.card_fin] at this
  simp only [cardIdx, Fin.val_rev, card_compl, Fintype.card_fin]
  omega

/-- **Diagonal of a symmetric vector**: `pppDiag (α ∘ cardIdx) = diagPoly α`. -/
theorem pppDiag_cardIdx (α : Fin 9 → K) :
    pppDiag (fun S ↦ α (cardIdx S)) = SymmetricOctic.diagPoly α := by
  rw [pppDiag, SymmetricOctic.diagPoly, ← sum_fiberwise univ cardIdx]
  refine sum_congr rfl fun k _ ↦ ?_
  have hS : ∀ S ∈ univ.filter (fun S : Finset (Fin 8) ↦ cardIdx S = k),
      Polynomial.C (α (cardIdx S)) * Polynomial.X ^ S.card =
        Polynomial.C (α k) * Polynomial.X ^ (k : ℕ) := by
    intro S hS
    have e := (mem_filter.mp hS).2
    rw [e, show S.card = (k : ℕ) from congrArg Fin.val e]
  rw [sum_congr rfl hS, sum_const]
  have hcard : (univ.filter (fun S : Finset (Fin 8) ↦ cardIdx S = k)).card = Nat.choose 8 k := by
    have e : univ.filter (fun S : Finset (Fin 8) ↦ cardIdx S = k) =
        powersetCard (k : ℕ) univ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      constructor
      · intro h; exact congrArg Fin.val h
      · intro h; exact Fin.ext h
    rw [e, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hcard, nsmul_eq_mul, Polynomial.C_mul, ← mul_assoc]
  simp

/-- **The invariant quartic family** `I(A, C, D)` as a coefficient vector: the coefficients of
`pppQuarticI A C D`. -/
def pppICoeff (A C D : K) : Coefficients (Fin 8) K :=
  pppQ4Coeff A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)

theorem residual_pppICoeff (A C D : K) (f : Fin 8 → K) :
    residual (pppICoeff A C D) f = pppQuarticI A C D f := by
  rw [pppICoeff, residual_pppQ4Coeff]
  rfl

/-- **`I` is translation invariant** (infinite field). -/
theorem translC_pppICoeff [Infinite K] (r A C D : K) :
    translC r (pppICoeff A C D) = pppICoeff A C D := by
  refine coeff_eq_of_residual_eq fun f ↦ ?_
  rw [residual_translC, residual_pppICoeff, residual_pppICoeff, pppQuarticI_translate]

/-- **`I` is inversion invariant.** -/
theorem invC_pppICoeff (A C D : K) : invC (pppICoeff A C D) = pppICoeff A C D :=
  invC_pppQ4Coeff _ _ _ _ _ _

private theorem pppQ4Terms_empty : ∀ m : Fin 6, ofList (pppQ4Terms m) ∅ = 0 := by decide

private theorem pppQ4Coeff_empty (A B C D E F : K) : pppQ4Coeff A B C D E F ∅ = 0 := by
  simp [pppQ4Coeff, pppQ4Terms_empty]

/-- **`I` has zero diagonal** (infinite field). -/
theorem pppDiag_pppICoeff [Infinite K] (A C D : K) : pppDiag (pppICoeff A C D) = 0 := by
  apply Polynomial.funext
  intro t
  rw [← translC_empty, translC_pppICoeff, Polynomial.eval_zero, pppICoeff, pppQ4Coeff_empty]

end Gauge

/-! ## Project-local Mathlib supplement — the two difference polynomials -/

section Delta

variable {K : Type*} [Field K]

private theorem pppTable_idx_lt : ∀ T : Finset (Fin 8), pppTable.idx T < 22 := by decide +kernel

private theorem pppTable_card_rep :
    ∀ T : Finset (Fin 8), (pppTable.rep (pppTable.idx T)).card = T.card := by decide +kernel

/-- A `(+++)`-signed vector is the lift of its values on the representatives, all signs `+1`. -/
private theorem ppp_lift {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (S : Finset (Fin 8)) {j : ℕ} (hj : pppTable.idx S = j) (hj' : j < 22) :
    c S = c (pppTable.rep j) := by
  rw [← OrbitTable.lift_rep pppTable_valid c hc (Or.inr pppTable_sgn) S]
  simp only [OrbitTable.lift, OrbitTable.extend, pppTable_sgn_one, Int.cast_one, one_mul, hj]
  simp only [show j < pppTable.k from hj', ↓reduceDIte]

/-- The orbit index as an element of `Fin 22`. -/
private def pppIdx (T : Finset (Fin 8)) : Fin 22 := ⟨pppTable.idx T, pppTable_idx_lt T⟩

/-- The number of members of orbit `j` containing `S`. -/
private def pppCnt (S : Finset (Fin 8)) (j : Fin 22) : ℕ :=
  ((univ.filter fun T ↦ pppIdx T = j).filter (S ⊆ ·)).card

private theorem translC_ppp_counts {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (r : K) (S : Finset (Fin 8)) :
    translC r c S = ∑ j : Fin 22,
      c (pppTable.rep j) * ((pppCnt S j : K) * r ^ ((pppTable.rep j).card - S.card)) := by
  rw [translC, ← sum_fiberwise univ pppIdx]
  refine sum_congr rfl fun j _ ↦ ?_
  have h : ∀ T ∈ univ.filter (fun T ↦ pppIdx T = j),
      (if S ⊆ T then c T * r ^ (T.card - S.card) else 0) =
        if S ⊆ T then c (pppTable.rep j) * r ^ ((pppTable.rep j).card - S.card) else 0 := by
    intro T hT
    have e : pppTable.idx T = j := congrArg Fin.val (mem_filter.mp hT).2
    have hcard : (pppTable.rep j).card = T.card := by rw [← e, pppTable_card_rep]
    rw [ppp_lift hc T e j.2, hcard]
  rw [sum_congr rfl h, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, pppCnt]
  ring

private theorem pppCnt_E : ∀ j : Fin 22, pppCnt {0, 1} j =
    ![0, 0, 1, 0, 0, 4, 2, 0, 2, 2, 6, 4, 1, 0, 10, 2, 8, 7, 6, 2, 6, 1] j := by decide +kernel

private theorem pppCnt_F : ∀ j : Fin 22, pppCnt {0, 4} j =
    ![0, 0, 0, 1, 0, 2, 2, 2, 2, 1, 4, 6, 1, 1, 8, 4, 8, 6, 7, 2, 6, 1] j := by decide +kernel

private theorem pppCnt_O : ∀ j : Fin 22, pppCnt {0, 7} j =
    ![0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 6, 6, 3, 0, 6, 2, 12, 6, 6, 3, 6, 1] j := by decide +kernel

private theorem pppRep_card : ∀ j : Fin 22, (pppTable.rep j).card =
    ![0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 8] j := by decide +kernel

/-- The values of a signed vector on the representatives, in coordinates. -/
private theorem pppRep_vals {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c) :
    c (pppTable.rep 2) = c {0, 1} ∧ c (pppTable.rep 3) = c {0, 4} ∧
      c (pppTable.rep 4) = c {0, 7} ∧ c (pppTable.rep 5) = c {0, 1, 2} ∧
      c (pppTable.rep 6) = c {0, 1, 6} ∧ c (pppTable.rep 7) = c {0, 4, 5} ∧
      c (pppTable.rep 8) = c {0, 1, 2, 3} ∧ c (pppTable.rep 9) = c {0, 1, 2, 4} ∧
      c (pppTable.rep 10) = c {0, 1, 2, 5} ∧ c (pppTable.rep 11) = c {0, 1, 2, 7} ∧
      c (pppTable.rep 12) = c {0, 1, 6, 7} ∧ c (pppTable.rep 13) = c {0, 4, 5, 6} ∧
      c (pppTable.rep 14) = c {3, 4, 5, 6, 7} ∧ c (pppTable.rep 15) = c {1, 2, 3, 6, 7} ∧
      c (pppTable.rep 16) = c {2, 3, 4, 5, 7} ∧ c (pppTable.rep 17) = c {2, 3, 4, 5, 6, 7} ∧
      c (pppTable.rep 18) = c {1, 2, 3, 5, 6, 7} ∧ c (pppTable.rep 19) = c {1, 2, 3, 4, 5, 6} := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (ppp_lift hc _ (by decide) (by norm_num)).symm

private theorem translC_ppp_expand {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (r : K) (S : Finset (Fin 8)) (hS : S.card = 2) :
    translC r c S = ∑ j : Fin 22, c (pppTable.rep j) *
      ((pppCnt S j : K) * r ^ (![0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 8]
        j - 2)) := by
  rw [translC_ppp_counts hc, hS]
  simp only [pppRep_card]

/-- **The edge–face difference polynomial**: for `(+++)`-signed `c` over any field,
`c_r(E₂) − c_r(F₂) = (a₂ − b₂) + 2(a₃ − c₃) r + (B + 2C − 2D − F) r² + 2(a₅ − c₅) r³ +
(a₆ − b₆) r⁴`, with the orbit values at `E₂ = {0,1}`, `F₂ = {0,4}`, `U = {0,1,2}`,
`W = {0,4,5}`, the quartic representatives and the complements. Orbit counts by kernel
decision. -/
theorem ppp_delta_EF {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c) (r : K) :
    translC r c {0, 1} - translC r c {0, 4} =
      (c {0, 1} - c {0, 4}) + 2 * (c {0, 1, 2} - c {0, 4, 5}) * r +
        (c {0, 1, 2, 4} + 2 * c {0, 1, 2, 5} - 2 * c {0, 1, 2, 7} - c {0, 4, 5, 6}) * r ^ 2 +
        2 * (c {3, 4, 5, 6, 7} - c {1, 2, 3, 6, 7}) * r ^ 3 +
        (c {2, 3, 4, 5, 6, 7} - c {1, 2, 3, 5, 6, 7}) * r ^ 4 := by
  obtain ⟨v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19⟩ :=
    pppRep_vals hc
  rw [translC_ppp_expand hc r _ rfl, translC_ppp_expand hc r _ rfl]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, pppCnt_E, pppCnt_F]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at *
  norm_num [v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
  ring

/-- **The edge–body difference polynomial**: for `(+++)`-signed `c` over any field,
`c_r(E₂) − c_r(O₂) = (a₂ − c₂) + 4(a₃ − b₃) r + 2(A + B − D − E) r² + 4(a₅ − b₅) r³ +
(a₆ − c₆) r⁴`, with `O₂ = {0,7}`, `V = {0,1,6}`. Orbit counts by kernel decision. -/
theorem ppp_delta_EO {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c) (r : K) :
    translC r c {0, 1} - translC r c {0, 7} =
      (c {0, 1} - c {0, 7}) + 4 * (c {0, 1, 2} - c {0, 1, 6}) * r +
        2 * (c {0, 1, 2, 3} + c {0, 1, 2, 4} - c {0, 1, 2, 7} - c {0, 1, 6, 7}) * r ^ 2 +
        4 * (c {3, 4, 5, 6, 7} - c {2, 3, 4, 5, 7}) * r ^ 3 +
        (c {2, 3, 4, 5, 6, 7} - c {1, 2, 3, 4, 5, 6}) * r ^ 4 := by
  obtain ⟨v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19⟩ :=
    pppRep_vals hc
  rw [translC_ppp_expand hc r _ rfl, translC_ppp_expand hc r _ rfl]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, pppCnt_E, pppCnt_O]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at *
  norm_num [v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]
  ring

/-- **The differences vanish at every root of the diagonal** (characteristic `0`): for `c`
`(+++)`-signed with cross vanishing and `pppDiag c` vanishing at `r`,
`c_r(E₂) = c_r(F₂)` and `c_r(E₂) = c_r(O₂)`. -/
theorem ppp_delta_eq_zero_of_root [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) {r : K}
    (hr : (pppDiag c).eval r = 0) :
    translC r c {0, 1} = translC r c {0, 4} ∧ translC r c {0, 1} = translC r c {0, 7} := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  exact ppp_quadratic_symmetric_of_constant_zero (translC_signed hc r)
    (by rw [translC_empty, hr]) (mppCrossVanish_translC r hcv)

end Delta

/-! ## Project-local Mathlib supplement — supports at the extremes -/

section Support

variable {K : Type*} [Field K]

private theorem invC_ne_zero' {c : Coefficients (Fin 8) K} (hc0 : c ≠ 0) : invC c ≠ 0 :=
  fun h ↦ hc0 (by rw [← invC_invC c, h]; rfl)

private theorem lowPart_idem (c : Coefficients (Fin 8) K) (d : ℕ) :
    lowPart (lowPart c d) d = lowPart c d := by
  funext S; simp only [lowPart]; split_ifs <;> rfl

private theorem card_le_eight (S : Finset (Fin 8)) : S.card ≤ 8 := by
  simpa using card_le_univ S

/-- A polynomial of degree `≤ n` with `n + 1` distinct roots has zero coefficients. -/
private theorem coeffs_eq_zero_of_roots {n : ℕ} (x : Fin (n + 1) → K) {u : Fin (n + 1) → K}
    (hu : Injective u) (h : ∀ i, ∑ k : Fin (n + 1), x k * u i ^ (k : ℕ) = 0) :
    ∀ k, x k = 0 := by
  classical
  set P : Polynomial K := ∑ k : Fin (n + 1), Polynomial.C (x k) * Polynomial.X ^ (k : ℕ) with hP
  have hdeg : P.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.2)
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hu
    (fun i ↦ by simpa [hP, Polynomial.eval_finsetSum] using h i) (by simp; omega)
  intro k
  have := congrArg (fun p : Polynomial K ↦ p.coeff k) hP0
  simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this

/-- **Vanishing above the degree** (characteristic `0`): if `c ≠ 0` is `(+++)`-signed with cross
vanishing, then `c S = 0` whenever `|S| > natDegree (pppDiag c)`. -/
theorem ppp_vanish_above_natDegree [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) (hc0 : c ≠ 0)
    {S : Finset (Fin 8)} (hS : (pppDiag c).natDegree < S.card) : c S = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨hne, -, hlow, -⟩ := ppp_rootMultiplicity_mem (invC_signed hc)
    (mppCrossVanish_invC hcv) (invC_ne_zero' hc0) 0
  have hd8 : (pppDiag c).natDegree ≤ 8 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun k hk ↦ pppDiag_coeff_eq_zero c (by exact_mod_cast hk)
  have hmult : 8 - (pppDiag c).natDegree ≤ (pppDiag (invC c)).rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hne, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [pppDiag_invC, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h8 := card_le_eight S
  have := hlow Sᶜ (by rw [card_compl, Fintype.card_fin]; omega)
  rwa [translC_zero, invC, compl_compl] at this

/-- **The highest slice at degree four** (characteristic `0`): if `c ≠ 0` is `(+++)`-signed
with cross vanishing and `natDegree (pppDiag c) = 4`, then `c` vanishes above size `4`, its
size-`4` slice is `pppQ4Coeff 0 0 0 0 0 F` with `F = c {0,4,5,6} ≠ 0`. -/
theorem ppp_top_four [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) (hc0 : c ≠ 0)
    (hdeg : (pppDiag c).natDegree = 4) :
    (∀ S : Finset (Fin 8), 4 < S.card → c S = 0) ∧
      lowPart c 4 = pppQ4Coeff 0 0 0 0 0 (c {0, 4, 5, 6}) ∧ c {0, 4, 5, 6} ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have habove : ∀ S : Finset (Fin 8), 4 < S.card → c S = 0 := fun S hS ↦
    ppp_vanish_above_natDegree hc hcv hc0 (by omega)
  have hlow : ∀ S : Finset (Fin 8), S.card < 4 → invC c S = 0 := fun S hS ↦ by
    have h8 := card_le_eight S
    exact habove Sᶜ (by rw [card_compl, Fintype.card_fin]; omega)
  have hcv' : MppCrossVanish (residual (lowPart (invC c) 4)) := fun z j ↦
    crossPoly_lowPart_vanish hlow 0 j (fun z ↦ mppCrossVanish_invC hcv z j) z
  have e := ppp_homog_four_eq (lowPart_signed (invC_signed hc) 4) (lowPart_idem _ 4) hcv'
  have hF : lowPart (invC c) 4 {0, 4, 5, 6} = c {0, 4, 5, 6} := by
    simp only [lowPart, invC, show ({0, 4, 5, 6} : Finset (Fin 8)).card = 4 from rfl,
      ↓reduceIte]
    exact (ppp_lift hc _ (j := 13) (by decide) (by norm_num)).trans
      (ppp_lift hc _ (j := 13) (by decide) (by norm_num)).symm
  have hlow4 : lowPart c 4 = invC (lowPart (invC c) 4) := by
    funext S
    have h8 := card_le_eight S
    simp only [lowPart, invC, compl_compl, card_compl, Fintype.card_fin]
    by_cases h : S.card = 4
    · simp [h]
    · simp [h, show ¬ 8 - S.card = 4 by omega]
  have h4 : lowPart c 4 = pppQ4Coeff 0 0 0 0 0 (c {0, 4, 5, 6}) := by
    rw [hlow4, e, hF, invC_pppQ4Coeff]
  refine ⟨habove, h4, fun h0 ↦ ?_⟩
  have hne := (ppp_rootMultiplicity_mem hc hcv hc0 0).1
  have hlead : (pppDiag c).coeff 4 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  apply hlead
  rw [pppDiag_coeff]
  have hS : ∀ S : Finset (Fin 8), (if S.card = 4 then c S else 0) = lowPart c 4 S := fun _ ↦ rfl
  simp only [hS, h4, h0]
  simp [pppQ4Coeff]

end Support

/-! ## Project-local Mathlib supplement — the pattern `(4, 1⁴)` is excluded -/

section FourOne

variable {K : Type*} [Field K]

private theorem pppQ4Coeff_at (A B C D E F : K) :
    pppQ4Coeff A B C D E F {0, 1, 2, 3} = A ∧ pppQ4Coeff A B C D E F {0, 1, 2, 4} = B ∧
      pppQ4Coeff A B C D E F {0, 1, 2, 5} = C ∧ pppQ4Coeff A B C D E F {0, 1, 2, 7} = D ∧
      pppQ4Coeff A B C D E F {0, 1, 6, 7} = E ∧ pppQ4Coeff A B C D E F {0, 4, 5, 6} = F := by
  have h0 : ∀ m : Fin 6, ofList (pppQ4Terms m) {0, 1, 2, 3} = ![1, 0, 0, 0, 0, 0] m := by decide
  have h1 : ∀ m : Fin 6, ofList (pppQ4Terms m) {0, 1, 2, 4} = ![0, 1, 0, 0, 0, 0] m := by decide
  have h2 : ∀ m : Fin 6, ofList (pppQ4Terms m) {0, 1, 2, 5} = ![0, 0, 1, 0, 0, 0] m := by decide
  have h3 : ∀ m : Fin 6, ofList (pppQ4Terms m) {0, 1, 2, 7} = ![0, 0, 0, 1, 0, 0] m := by decide
  have h4 : ∀ m : Fin 6, ofList (pppQ4Terms m) {0, 1, 6, 7} = ![0, 0, 0, 0, 1, 0] m := by decide
  have h5 : ∀ m : Fin 6, ofList (pppQ4Terms m) {0, 4, 5, 6} = ![0, 0, 0, 0, 0, 1] m := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [pppQ4Coeff, h0, h1, h2, h3, h4, h5]

/-- **The edge–face difference at a quadruple root**: if `c` is `(+++)`-signed, vanishes below
size `4` and its size-`4` slice is `pppQ4Coeff 0 0 0 0 0 F`, then
`c_t(E₂) − c_t(F₂) = t² (−F + 2(a₅ − c₅) t + (a₆ − b₆) t²)`. -/
theorem ppp_delta_EF_of_tetra_low_four {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) {F : K}
    (hlow : ∀ S : Finset (Fin 8), S.card < 4 → c S = 0)
    (h4 : lowPart c 4 = pppQ4Coeff 0 0 0 0 0 F) (t : K) :
    translC t c {0, 1} - translC t c {0, 4} =
      t ^ 2 * (-F + 2 * (c {3, 4, 5, 6, 7} - c {1, 2, 3, 6, 7}) * t +
        (c {2, 3, 4, 5, 6, 7} - c {1, 2, 3, 5, 6, 7}) * t ^ 2) := by
  have q : ∀ S : Finset (Fin 8), S.card = 4 → c S = pppQ4Coeff 0 0 0 0 0 F S := fun S hS ↦ by
    rw [← h4]; simp [lowPart, hS]
  obtain ⟨-, qB, qC, qD, -, qF⟩ := pppQ4Coeff_at (0 : K) 0 0 0 0 F
  rw [ppp_delta_EF hc, hlow {0, 1} (by decide), hlow {0, 4} (by decide),
    hlow {0, 1, 2} (by decide), hlow {0, 4, 5} (by decide), q {0, 1, 2, 4} (by decide),
    q {0, 1, 2, 5} (by decide), q {0, 1, 2, 7} (by decide), q {0, 4, 5, 6} (by decide),
    qB, qC, qD, qF]
  ring

omit [Field K] in
private theorem injective_three {u₁ u₂ u₃ : K} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    Injective ![u₁, u₂, u₃] := by
  have := h12.symm
  have := h13.symm
  have := h23.symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- **No quadruple root with three further finite roots** (characteristic `0`): if `c ≠ 0` is
`(+++)`-signed, `r` is a root of `pppDiag c` of multiplicity exactly `4`, and `s₁, s₂, s₃` are
distinct roots different from `r`, then `residual c` does not have cross vanishing. -/
theorem ppp_not_cross_of_four_root_three_others [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hc0 : c ≠ 0) {r s₁ s₂ s₃ : K}
    (hr : (pppDiag c).rootMultiplicity r = 4) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (h1r : s₁ ≠ r) (h2r : s₂ ≠ r) (h3r : s₃ ≠ r) (hs₁ : (pppDiag c).eval s₁ = 0)
    (hs₂ : (pppDiag c).eval s₂ = 0) (hs₃ : (pppDiag c).eval s₃ = 0) :
    ¬ MppCrossVanish (residual c) := by
  intro hcv
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨-, -, hlow, hex⟩ := ppp_rootMultiplicity_mem hc hcv hc0 r
  rw [hr] at hlow hex
  have hdc := translC_signed hc r
  have hdv := mppCrossVanish_translC r hcv
  have hcv' : MppCrossVanish (residual (lowPart (translC r c) 4)) := fun z j ↦
    crossPoly_lowPart_vanish hlow 0 j (fun z ↦ hdv z j) z
  have e := ppp_homog_four_eq (lowPart_signed hdc 4) (lowPart_idem _ 4) hcv'
  set F := lowPart (translC r c) 4 {0, 4, 5, 6} with hFdef
  have hF : F ≠ 0 := by
    intro h0
    obtain ⟨S, hS, hSne⟩ := hex
    apply hSne
    have := congrFun e S
    rw [h0] at this
    simpa [lowPart, hS, pppQ4Coeff] using this
  set a := translC r c {3, 4, 5, 6, 7} - translC r c {1, 2, 3, 6, 7}
  set b := translC r c {2, 3, 4, 5, 6, 7} - translC r c {1, 2, 3, 5, 6, 7}
  have key : ∀ s : K, (pppDiag c).eval s = 0 → s ≠ r →
      -F + 2 * a * (s - r) + b * (s - r) ^ 2 = 0 := by
    intro s hs hsr
    have hroot : (pppDiag (translC r c)).eval (s - r) = 0 := by
      rw [pppDiag_translC, Polynomial.eval_comp]
      simpa using hs
    obtain ⟨h1, -⟩ := ppp_delta_eq_zero_of_root hdc hdv hroot
    have h2 := ppp_delta_EF_of_tetra_low_four hdc hlow e (s - r)
    rw [h1, sub_self] at h2
    have hu : (s - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hsr)
    have := (mul_eq_zero.mp h2.symm).resolve_left hu
    linear_combination this
  have hu := injective_three (u₁ := s₁ - r) (u₂ := s₂ - r) (u₃ := s₃ - r)
    (by simpa using h12) (by simpa using h13) (by simpa using h23)
  have hz := coeffs_eq_zero_of_roots (n := 2) ![-F, 2 * a, b] hu (fun i ↦ by
    fin_cases i
    · simp [Fin.sum_univ_succ]; linear_combination key s₁ hs₁ h1r
    · simp [Fin.sum_univ_succ]; linear_combination key s₂ hs₂ h2r
    · simp [Fin.sum_univ_succ]; linear_combination key s₃ hs₃ h3r) 0
  exact hF (by simpa using hz)

/-- **No quadruple root at infinity with three finite roots** (characteristic `0`): if `c ≠ 0`
is `(+++)`-signed, `natDegree (pppDiag c) = 4` and `s₁, s₂, s₃` are distinct roots, then
`residual c` does not have cross vanishing. -/
theorem ppp_not_cross_of_four_inf_three_roots [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hc0 : c ≠ 0) (hdeg : (pppDiag c).natDegree = 4)
    {s₁ s₂ s₃ : K} (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (hs₁ : (pppDiag c).eval s₁ = 0) (hs₂ : (pppDiag c).eval s₂ = 0)
    (hs₃ : (pppDiag c).eval s₃ = 0) : ¬ MppCrossVanish (residual c) := by
  intro hcv
  obtain ⟨habove, h4, hF⟩ := ppp_top_four hc hcv hc0 hdeg
  have q : ∀ S : Finset (Fin 8), S.card = 4 →
      c S = pppQ4Coeff 0 0 0 0 0 (c {0, 4, 5, 6}) S := fun S hS ↦ by
    rw [← h4]; simp [lowPart, hS]
  obtain ⟨-, qB, qC, qD, -, -⟩ := pppQ4Coeff_at (0 : K) 0 0 0 0 (c {0, 4, 5, 6})
  have key : ∀ s : K, (pppDiag c).eval s = 0 →
      (c {0, 1} - c {0, 4}) + 2 * (c {0, 1, 2} - c {0, 4, 5}) * s + -c {0, 4, 5, 6} * s ^ 2 =
        0 := by
    intro s hs
    obtain ⟨h1, -⟩ := ppp_delta_eq_zero_of_root hc hcv hs
    have h2 := ppp_delta_EF hc s
    rw [h1, sub_self, habove {3, 4, 5, 6, 7} (by decide), habove {1, 2, 3, 6, 7} (by decide),
      habove {2, 3, 4, 5, 6, 7} (by decide), habove {1, 2, 3, 5, 6, 7} (by decide),
      q {0, 1, 2, 4} (by decide), q {0, 1, 2, 5} (by decide), q {0, 1, 2, 7} (by decide),
      qB, qC, qD] at h2
    linear_combination -h2
  have hz := coeffs_eq_zero_of_roots (n := 2)
    ![c {0, 1} - c {0, 4}, 2 * (c {0, 1, 2} - c {0, 4, 5}), -c {0, 4, 5, 6}]
    (injective_three h12 h13 h23) (fun i ↦ by
      fin_cases i
      · simp [Fin.sum_univ_succ]; linear_combination key s₁ hs₁
      · simp [Fin.sum_univ_succ]; linear_combination key s₂ hs₂
      · simp [Fin.sum_univ_succ]; linear_combination key s₃ hs₃) 2
  exact hF (by simpa using hz)

end FourOne

/-! ## Project-local Mathlib supplement — high multiplicities and the constant diagonal -/

section High

variable {K : Type*} [Field K]

private theorem ne_zero_of_rootMultiplicity_pos {c : Coefficients (Fin 8) K} {r : K}
    (h : 0 < (pppDiag c).rootMultiplicity r) : c ≠ 0 := by
  rintro rfl
  have : pppDiag (0 : Coefficients (Fin 8) K) = 0 := by simp [pppDiag]
  rw [this, Polynomial.rootMultiplicity_zero] at h
  exact lt_irrefl 0 h

private theorem translC_neg_translC [Infinite K] (r : K) (c : Coefficients (Fin 8) K) :
    translC (-r) (translC r c) = c := by
  rw [translC_translC, neg_add_cancel, translC_zero]

private theorem eq_univ_of_card {S : Finset (Fin 8)} (h : S.card = 8) : S = univ :=
  (card_eq_iff_eq_univ S).mp (by simpa using h)

/-- **Pattern `(8)`** (characteristic `0`): if `c` is `(+++)`-signed with cross vanishing and
`r` is a root of `pppDiag c` of multiplicity `8`, then `c S = κ (−r)^(8 − |S|)` for some
`κ ≠ 0`, i.e. `residual c f = κ ∏ (f_v − r)` (a pure power). -/
theorem ppp_pattern_eight [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) {r : K}
    (hr : (pppDiag c).rootMultiplicity r = 8) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ S : Finset (Fin 8), c S = κ * (-r) ^ (8 - S.card) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hc0 := ne_zero_of_rootMultiplicity_pos (c := c) (r := r) (by omega)
  obtain ⟨-, -, hlow, hex⟩ := ppp_rootMultiplicity_mem hc hcv hc0 r
  rw [hr] at hlow hex
  obtain ⟨S₀, hS₀, hne⟩ := hex
  rw [eq_univ_of_card hS₀] at hne
  refine ⟨translC r c univ, hne, fun S ↦ ?_⟩
  conv_lhs => rw [← translC_neg_translC r c]
  rw [translC, sum_eq_single univ]
  · simp
  · intro T _ hT
    have hT8 : T.card < 8 := by
      have := card_le_eight T
      by_contra h
      exact hT (eq_univ_of_card (by omega))
    rw [hlow T hT8]
    simp
  · simp

/-- **Constant diagonal** (characteristic `0`): if `c ≠ 0` is `(+++)`-signed with cross
vanishing and `natDegree (pppDiag c) = 0`, then `c S = 0` for every `S ≠ ∅`: the residual is
the constant `c ∅`. -/
theorem ppp_eq_const_of_natDegree_zero [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) (hc0 : c ≠ 0)
    (h : (pppDiag c).natDegree = 0) : ∀ S : Finset (Fin 8), S ≠ ∅ → c S = 0 :=
  fun S hS ↦ ppp_vanish_above_natDegree hc hcv hc0
    (by rw [h]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hS))

/-- **Pattern `(7, 1)`** (characteristic `0`): if `c` is `(+++)`-signed with cross vanishing and
`r` is a root of `pppDiag c` of multiplicity `7`, then `translC r c = α ∘ cardIdx` with
`α = (0, …, 0, a, b)`, `a ≠ 0`, and `c = (transl (−r) α) ∘ cardIdx` is symmetric. -/
theorem ppp_pattern_seven [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) {r : K}
    (hr : (pppDiag c).rootMultiplicity r = 7) :
    ∃ a b : K, a ≠ 0 ∧
      translC r c = (fun S ↦ (![0, 0, 0, 0, 0, 0, 0, a, b] : Fin 9 → K) (cardIdx S)) ∧
      c = fun S ↦ SymmetricOctic.transl (-r) ![0, 0, 0, 0, 0, 0, 0, a, b] (cardIdx S) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hc0 := ne_zero_of_rootMultiplicity_pos (c := c) (r := r) (by omega)
  obtain ⟨-, -, hlow, hex⟩ := ppp_rootMultiplicity_mem hc hcv hc0 r
  rw [hr] at hlow hex
  have h7 : ∀ S : Finset (Fin 8), S.card = 7 → translC r c S = translC r c ({0}ᶜ) := by
    intro S hS
    have h1 : (Sᶜ).card = 1 := by rw [card_compl, Fintype.card_fin, hS]
    have e := ppp_singleton_eq (invC_signed (translC_signed hc r)) h1
    simpa [invC] using e
  obtain ⟨S₀, hS₀, hne⟩ := hex
  set a := translC r c {0}ᶜ with ha
  set b := translC r c univ with hb
  have heq : translC r c =
      (fun S ↦ (![0, 0, 0, 0, 0, 0, 0, a, b] : Fin 9 → K) (cardIdx S)) := by
    have hv : ∀ k : Fin 9, (![0, 0, 0, 0, 0, 0, 0, a, b] : Fin 9 → K) k =
        if (k : ℕ) < 7 then 0 else if (k : ℕ) = 7 then a else b := by
      intro k; fin_cases k <;> simp
    funext S
    rw [hv, show ((cardIdx S : Fin 9) : ℕ) = S.card from rfl]
    have h8 := card_le_eight S
    split_ifs with h1 h2
    · exact hlow S h1
    · exact h7 S h2
    · rw [eq_univ_of_card (S := S) (by omega)]
  refine ⟨a, b, by rwa [← h7 S₀ hS₀], heq, ?_⟩
  calc c = translC (-r) (translC r c) := (translC_neg_translC r c).symm
    _ = _ := by rw [heq, translC_cardIdx]

/-- **Pattern `(4, 4)` in normal position** (characteristic `0`): if `c` is `(+++)`-signed with
cross vanishing and vanishes on all sets of size `≠ 4`, then
`c = pppQ4Coeff 0 0 0 0 0 (c {0,4,5,6})`. -/
theorem ppp_pattern_four_four_normal [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c))
    (h : ∀ S : Finset (Fin 8), S.card ≠ 4 → c S = 0) :
    c = pppQ4Coeff 0 0 0 0 0 (c {0, 4, 5, 6}) := by
  refine ppp_homog_four_eq hc ?_ hcv
  funext S
  by_cases hS : S.card = 4
  · simp [lowPart, hS]
  · simp [lowPart, hS, h S hS]

/-- **Pattern `(4, 4)` with one root at infinity** (characteristic `0`): if `c` is
`(+++)`-signed with cross vanishing, `natDegree (pppDiag c) = 4` and `r` is a root of
multiplicity `4`, then `translC r c = pppQ4Coeff 0 0 0 0 0 F` for some `F ≠ 0`. -/
theorem ppp_pattern_four_four_inf [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c))
    (hdeg : (pppDiag c).natDegree = 4) {r : K} (hr : (pppDiag c).rootMultiplicity r = 4) :
    ∃ F : K, F ≠ 0 ∧ translC r c = pppQ4Coeff 0 0 0 0 0 F := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hc0 := ne_zero_of_rootMultiplicity_pos (c := c) (r := r) (by omega)
  obtain ⟨-, -, hlow, -⟩ := ppp_rootMultiplicity_mem hc hcv hc0 r
  rw [hr] at hlow
  have hdc := translC_signed hc r
  have hdv := mppCrossVanish_translC r hcv
  have hd0 := translC_ne_zero r hc0
  have hdeg' : (pppDiag (translC r c)).natDegree = 4 := by
    rw [pppDiag_translC, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, hdeg]
  have habove : ∀ S : Finset (Fin 8), 4 < S.card → translC r c S = 0 := fun S hS ↦
    ppp_vanish_above_natDegree hdc hdv hd0 (by omega)
  have e := ppp_pattern_four_four_normal hdc hdv
    (fun S hS ↦ (lt_or_gt_of_ne hS).elim (hlow S) (habove S))
  refine ⟨_, fun h0 ↦ hd0 ?_, e⟩
  rw [e, h0]
  funext S
  simp [pppQ4Coeff]

end High

/-! ## Project-local Mathlib supplement — five roots and a simple root force symmetry -/

section Five

variable {K : Type*} [Field K]

private theorem pppQ4Terms_card_ne :
    ∀ S : Finset (Fin 8), S.card ≠ 4 → ∀ m : Fin 6, ofList (pppQ4Terms m) S = 0 := by
  decide +kernel

private theorem pppICoeff_card_ne (A C D : K) {S : Finset (Fin 8)} (hS : S.card ≠ 4) :
    pppICoeff A C D S = 0 := by
  simp [pppICoeff, pppQ4Coeff, pppQ4Terms_card_ne S hS]

private theorem cardIdx_signed (α : Fin 9 → K) :
    Signed ![false, false, false] (fun S ↦ α (cardIdx S)) := by
  intro i S
  have hs : signVal (K := K) ((![false, false, false] : Fin 3 → Bool) i) = 1 := by
    fin_cases i <;> simp [signVal]
  rw [hs, one_mul]
  exact congrArg α (Fin.ext (card_map _))

private theorem signed_add {c d : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (hd : Signed ![false, false, false] d) : Signed ![false, false, false] (c + d) := by
  intro i S
  simp only [Pi.add_apply, hc i S, hd i S, mul_add]

/-- Two `(+++)`-signed vectors agreeing on the 22 representatives are equal. -/
private theorem ppp_ext {c d : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (hd : Signed ![false, false, false] d) (h : ∀ j : Fin 22, c (pppTable.rep j) = d (pppTable.rep j)) :
    c = d := by
  funext S
  rw [ppp_lift hc S rfl (pppTable_idx_lt S), ppp_lift hd S rfl (pppTable_idx_lt S)]
  exact h ⟨_, pppTable_idx_lt S⟩

private theorem cardIdx_eq_of_card {S : Finset (Fin 8)} {m : Fin 9} (h : S.card = m) :
    cardIdx S = m :=
  Fin.ext h

/-- **Decomposition** (characteristic `0`): a `(+++)`-signed `c` whose two difference polynomials
vanish identically is `α ∘ cardIdx + I(A − v, C − v, D − v)` with `v = (A + B + 2C + D)/5` and
`α = (c ∅, c {0}, a₂, a₃, v, a₅, a₆, c {0}ᶜ, c univ)`. -/
theorem ppp_eq_cardIdx_add_I [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c)
    (h2F : c {0, 1} = c {0, 4}) (h2O : c {0, 1} = c {0, 7})
    (h3V : c {0, 1, 2} = c {0, 1, 6}) (h3W : c {0, 1, 2} = c {0, 4, 5})
    (h5V : c {3, 4, 5, 6, 7} = c {2, 3, 4, 5, 7}) (h5W : c {3, 4, 5, 6, 7} = c {1, 2, 3, 6, 7})
    (h6F : c {2, 3, 4, 5, 6, 7} = c {1, 2, 3, 5, 6, 7})
    (h6O : c {2, 3, 4, 5, 6, 7} = c {1, 2, 3, 4, 5, 6})
    (hEF : c {0, 1, 2, 4} + 2 * c {0, 1, 2, 5} - 2 * c {0, 1, 2, 7} - c {0, 4, 5, 6} = 0)
    (hEO : c {0, 1, 2, 3} + c {0, 1, 2, 4} - c {0, 1, 2, 7} - c {0, 1, 6, 7} = 0) :
    let v := (c {0, 1, 2, 3} + c {0, 1, 2, 4} + 2 * c {0, 1, 2, 5} + c {0, 1, 2, 7}) / 5
    c = (fun S ↦ (![c ∅, c {0}, c {0, 1}, c {0, 1, 2}, v, c {3, 4, 5, 6, 7},
        c {2, 3, 4, 5, 6, 7}, c {0}ᶜ, c univ] : Fin 9 → K) (cardIdx S)) +
      pppICoeff (c {0, 1, 2, 3} - v) (c {0, 1, 2, 5} - v) (c {0, 1, 2, 7} - v) := by
  intro v
  set α : Fin 9 → K := ![c ∅, c {0}, c {0, 1}, c {0, 1, 2}, v, c {3, 4, 5, 6, 7},
    c {2, 3, 4, 5, 6, 7}, c {0}ᶜ, c univ] with hα
  set I := pppICoeff (c {0, 1, 2, 3} - v) (c {0, 1, 2, 5} - v) (c {0, 1, 2, 7} - v) with hI
  have hd : Signed ![false, false, false] ((fun S ↦ α (cardIdx S)) + I) :=
    signed_add (cardIdx_signed α) (pppQ4Coeff_signed _ _ _ _ _ _)
  have off : ∀ (S : Finset (Fin 8)) (m : Fin 9), S.card = m → (m : ℕ) ≠ 4 →
      ((fun S ↦ α (cardIdx S)) + I) S = α m := by
    intro S m h h4
    simp only [Pi.add_apply]
    rw [cardIdx_eq_of_card h, hI, pppICoeff_card_ne _ _ _ (by omega), add_zero]
  obtain ⟨qA, qB, qC, qD, qE, qF⟩ := pppQ4Coeff_at (c {0, 1, 2, 3} - v)
    (-(c {0, 1, 2, 3} - v) - 2 * (c {0, 1, 2, 5} - v) - (c {0, 1, 2, 7} - v))
    (c {0, 1, 2, 5} - v) (c {0, 1, 2, 7} - v) (-2 * (c {0, 1, 2, 5} - v) - 2 * (c {0, 1, 2, 7} - v))
    (-(c {0, 1, 2, 3} - v) - 3 * (c {0, 1, 2, 7} - v))
  have hon : ∀ S : Finset (Fin 8), S.card = 4 →
      ((fun S ↦ α (cardIdx S)) + I) S = v + I S := by
    intro S h
    simp only [Pi.add_apply]
    rw [cardIdx_eq_of_card (m := 4) h]
    rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, v14, v15, v16, v17, v18, v19⟩ := pppRep_vals hc
  have v20 : c (pppTable.rep 20) = c {0}ᶜ := (ppp_lift hc _ (j := 20) (by decide) (by norm_num)).symm
  have hv : 5 * v = c {0, 1, 2, 3} + c {0, 1, 2, 4} + 2 * c {0, 1, 2, 5} + c {0, 1, 2, 7} := by
    simp only [v]; ring
  refine ppp_ext hc hd fun j ↦ ?_
  fin_cases j
  · exact (off ∅ 0 rfl (by decide)).symm
  · exact (off {0} 1 rfl (by decide)).symm
  · exact (off {0, 1} 2 rfl (by decide)).symm
  · exact h2F.symm.trans (off {0, 4} 2 rfl (by decide)).symm
  · exact h2O.symm.trans (off {0, 7} 2 rfl (by decide)).symm
  · exact (off {0, 1, 2} 3 rfl (by decide)).symm
  · exact h3V.symm.trans (off {0, 1, 6} 3 rfl (by decide)).symm
  · exact h3W.symm.trans (off {0, 4, 5} 3 rfl (by decide)).symm
  · show c {0, 1, 2, 3} = ((fun S ↦ α (cardIdx S)) + I) {0, 1, 2, 3}
    rw [hon _ rfl, hI, pppICoeff, qA]; ring
  · show c {0, 1, 2, 4} = ((fun S ↦ α (cardIdx S)) + I) {0, 1, 2, 4}
    rw [hon _ rfl, hI, pppICoeff, qB]; linear_combination -hv
  · show c {0, 1, 2, 5} = ((fun S ↦ α (cardIdx S)) + I) {0, 1, 2, 5}
    rw [hon _ rfl, hI, pppICoeff, qC]; ring
  · show c {0, 1, 2, 7} = ((fun S ↦ α (cardIdx S)) + I) {0, 1, 2, 7}
    rw [hon _ rfl, hI, pppICoeff, qD]; ring
  · show c {0, 1, 6, 7} = ((fun S ↦ α (cardIdx S)) + I) {0, 1, 6, 7}
    rw [hon _ rfl, hI, pppICoeff, qE]; linear_combination -hv - hEO
  · show c {0, 4, 5, 6} = ((fun S ↦ α (cardIdx S)) + I) {0, 4, 5, 6}
    rw [hon _ rfl, hI, pppICoeff, qF]; linear_combination -hv - hEF
  · exact v14.trans (off _ 5 rfl (by decide)).symm
  · exact v15.trans (h5W.symm.trans (off _ 5 rfl (by decide)).symm)
  · exact v16.trans (h5V.symm.trans (off _ 5 rfl (by decide)).symm)
  · exact v17.trans (off _ 6 rfl (by decide)).symm
  · exact v18.trans (h6F.symm.trans (off _ 6 rfl (by decide)).symm)
  · exact v19.trans (h6O.symm.trans (off _ 6 rfl (by decide)).symm)
  · exact v20.trans (off _ 7 rfl (by decide)).symm
  · exact (off univ 8 rfl (by decide)).symm

private theorem invC_add' (c d : Coefficients (Fin 8) K) : invC (c + d) = invC c + invC d := rfl

/-- The shear `invC ∘ translC σ ∘ invC` as a subset sum. -/
private theorem invC_translC_invC (σ : K) (d : Coefficients (Fin 8) K) (S : Finset (Fin 8)) :
    invC (translC σ (invC d)) S = ∑ R ∈ S.powerset, d R * σ ^ (S.card - R.card) := by
  have hp : S.powerset = univ.filter (· ⊆ S) := by ext; simp
  rw [hp, sum_filter]
  simp only [invC, translC]
  refine Fintype.sum_bijective compl compl_involutive.bijective _ _ fun T ↦ ?_
  have hT := card_le_eight T
  have hS := card_le_eight S
  have e : Sᶜ ⊆ T ↔ Tᶜ ⊆ S := by
    constructor <;> intro h <;> simpa using compl_subset_compl.mpr h
  by_cases h : Tᶜ ⊆ S
  · have hcard := card_le_card h
    rw [card_compl, Fintype.card_fin] at hcard
    simp only [e.mpr h, h, ↓reduceIte, card_compl, Fintype.card_fin]
    congr 2
    omega
  · have h' : ¬ Sᶜ ⊆ T := fun h' ↦ h (e.mp h')
    simp only [h, h', ↓reduceIte]

/-- **Five roots and a simple root force symmetry** (characteristic `0`): if `c` is
`(+++)`-signed with cross vanishing, `pppDiag c` has five distinct roots `r i` and a root `s`
of multiplicity exactly `1`, then `c = α ∘ cardIdx` for some `α : Fin 9 → K`. -/
theorem ppp_symmetric_of_five_roots [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) {r : Fin 5 → K}
    (hr : Injective r) (hroot : ∀ i, (pppDiag c).eval (r i) = 0) {s : K}
    (hs : (pppDiag c).rootMultiplicity s = 1) : ∃ α : Fin 9 → K, c = fun S ↦ α (cardIdx S) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hc0 := ne_zero_of_rootMultiplicity_pos (c := c) (r := s) (by omega)
  -- (1) the two difference polynomials vanish identically
  have hEF := coeffs_eq_zero_of_roots (n := 4)
    ![c {0, 1} - c {0, 4}, 2 * (c {0, 1, 2} - c {0, 4, 5}),
      c {0, 1, 2, 4} + 2 * c {0, 1, 2, 5} - 2 * c {0, 1, 2, 7} - c {0, 4, 5, 6},
      2 * (c {3, 4, 5, 6, 7} - c {1, 2, 3, 6, 7}), c {2, 3, 4, 5, 6, 7} - c {1, 2, 3, 5, 6, 7}]
    hr (fun i ↦ by
      have h := ppp_delta_EF hc (r i)
      rw [(ppp_delta_eq_zero_of_root hc hcv (hroot i)).1, sub_self] at h
      simp [Fin.sum_univ_succ]
      linear_combination -h)
  have hEO := coeffs_eq_zero_of_roots (n := 4)
    ![c {0, 1} - c {0, 7}, 4 * (c {0, 1, 2} - c {0, 1, 6}),
      2 * (c {0, 1, 2, 3} + c {0, 1, 2, 4} - c {0, 1, 2, 7} - c {0, 1, 6, 7}),
      4 * (c {3, 4, 5, 6, 7} - c {2, 3, 4, 5, 7}), c {2, 3, 4, 5, 6, 7} - c {1, 2, 3, 4, 5, 6}]
    hr (fun i ↦ by
      have h := ppp_delta_EO hc (r i)
      rw [(ppp_delta_eq_zero_of_root hc hcv (hroot i)).2, sub_self] at h
      simp [Fin.sum_univ_succ]
      linear_combination -h)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h4 : (4 : K) ≠ 0 := by norm_num
  have f0 : c {0, 1} - c {0, 4} = 0 := hEF 0
  have f1 : (2 : K) * (c {0, 1, 2} - c {0, 4, 5}) = 0 := hEF 1
  have f2 : c {0, 1, 2, 4} + 2 * c {0, 1, 2, 5} - 2 * c {0, 1, 2, 7} - c {0, 4, 5, 6} = 0 :=
    hEF 2
  have f3 : (2 : K) * (c {3, 4, 5, 6, 7} - c {1, 2, 3, 6, 7}) = 0 := hEF 3
  have f4 : c {2, 3, 4, 5, 6, 7} - c {1, 2, 3, 5, 6, 7} = 0 := hEF 4
  have o0 : c {0, 1} - c {0, 7} = 0 := hEO 0
  have o1 : (4 : K) * (c {0, 1, 2} - c {0, 1, 6}) = 0 := hEO 1
  have o2 : (2 : K) * (c {0, 1, 2, 3} + c {0, 1, 2, 4} - c {0, 1, 2, 7} - c {0, 1, 6, 7}) = 0 :=
    hEO 2
  have o3 : (4 : K) * (c {3, 4, 5, 6, 7} - c {2, 3, 4, 5, 7}) = 0 := hEO 3
  have o4 : c {2, 3, 4, 5, 6, 7} - c {1, 2, 3, 4, 5, 6} = 0 := hEO 4
  have f1' := (mul_eq_zero.mp f1).resolve_left h2
  have f3' := (mul_eq_zero.mp f3).resolve_left h2
  have o1' := (mul_eq_zero.mp o1).resolve_left h4
  have o2' := (mul_eq_zero.mp o2).resolve_left h2
  have o3' := (mul_eq_zero.mp o3).resolve_left h4
  have e0 := ppp_eq_cardIdx_add_I hc (sub_eq_zero.mp f0) (sub_eq_zero.mp o0)
    (sub_eq_zero.mp o1') (sub_eq_zero.mp f1') (sub_eq_zero.mp o3') (sub_eq_zero.mp f3')
    (sub_eq_zero.mp f4) (sub_eq_zero.mp o4) f2 o2'
  simp only at e0
  -- (2) generalize the decomposition
  obtain ⟨α, A', C', D', e⟩ : ∃ (α : Fin 9 → K) (A' C' D' : K),
      c = (fun S ↦ α (cardIdx S)) + pppICoeff A' C' D' := ⟨_, _, _, _, e0⟩
  obtain ⟨hne, -, -, hex⟩ := ppp_rootMultiplicity_mem hc hcv hc0 s
  rw [hs] at hex
  have hsroot : (pppDiag c).eval s = 0 :=
    (Polynomial.rootMultiplicity_pos hne).mp (by omega)
  set α' := SymmetricOctic.transl s α with hα'
  have e' : translC s c = (fun S ↦ α' (cardIdx S)) + pppICoeff A' C' D' := by
    rw [e, translC_add, translC_cardIdx, translC_pppICoeff]
  have hc' := translC_signed hc s
  have hcv' := mppCrossVanish_translC s hcv
  have val' : ∀ (S : Finset (Fin 8)) (m : Fin 9), S.card = m → (m : ℕ) ≠ 4 →
      translC s c S = α' m := by
    intro S m h h4
    rw [e', Pi.add_apply, cardIdx_eq_of_card h, pppICoeff_card_ne _ _ _ (by omega), add_zero]
  have a0 : α' 0 = 0 := by
    rw [← val' ∅ 0 rfl (by decide), translC_empty, hsroot]
  have hu : α' 1 ≠ 0 := by
    obtain ⟨S, hS, hSne⟩ := hex
    rwa [ppp_singleton_eq hc' hS, val' {0} 1 rfl (by decide)] at hSne
  -- (3) the shear
  set u := α' 1 with hu_def
  set σ := -α' 2 / (2 * u) with hσ
  set c'' := invC (translC σ (invC (translC s c))) with hc''
  set γ := fun k : Fin 9 ↦ SymmetricOctic.transl σ (fun k ↦ α' k.rev) k.rev with hγ
  have e'' : c'' = (fun S ↦ γ (cardIdx S)) + pppICoeff A' C' D' := by
    have hT := translC_cardIdx σ (fun k ↦ α' k.rev)
    rw [hc'', e', invC_add', invC_cardIdx, invC_pppICoeff, translC_add, translC_pppICoeff, hT,
      invC_add', invC_cardIdx, invC_pppICoeff]
  have hsig'' : Signed ![false, false, false] c'' :=
    invC_signed (translC_signed (invC_signed hc') σ)
  have hcv'' : MppCrossVanish (residual c'') :=
    mppCrossVanish_invC (mppCrossVanish_translC σ (mppCrossVanish_invC hcv'))
  have val'' : ∀ (S : Finset (Fin 8)) (m : Fin 9), S.card = m → (m : ℕ) ≠ 4 → c'' S = γ m := by
    intro S m h h4
    rw [e'', Pi.add_apply, cardIdx_eq_of_card h, pppICoeff_card_ne _ _ _ (by omega), add_zero]
  have b0 : c'' ∅ = 0 := by
    rw [hc'', invC_translC_invC, powerset_empty, sum_singleton, val' ∅ 0 rfl (by decide), a0,
      zero_mul]
  have b1 : c'' {0} = u := by
    have hp : ({0} : Finset (Fin 8)).powerset = {∅, {0}} := by decide
    rw [hc'', invC_translC_invC, hp, sum_pair (by decide),
      val' ∅ 0 rfl (by decide), val' {0} 1 rfl (by decide), a0]
    simp only [zero_mul, zero_add, card_singleton, Nat.sub_self, pow_zero, mul_one]
    exact hu_def.symm
  have b2 : c'' {0, 1} = 0 := by
    have hp : ({0, 1} : Finset (Fin 8)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
    rw [hc'', invC_translC_invC, hp, sum_insert (by decide), sum_insert (by decide),
      sum_pair (by decide), val' ∅ 0 rfl (by decide), val' {0} 1 rfl (by decide),
      val' {1} 1 rfl (by decide), val' {0, 1} 2 rfl (by decide), a0]
    have h2u : (2 : K) * u ≠ 0 := mul_ne_zero two_ne_zero hu
    have : σ * (2 * u) = -α' 2 := div_mul_cancel₀ _ h2u
    simp only [card_empty, Nat.sub_zero, show ({0} : Finset (Fin 8)).card = 1 from rfl,
      show ({1} : Finset (Fin 8)).card = 1 from rfl,
      show ({0, 1} : Finset (Fin 8)).card = 2 from rfl]
    linear_combination this
  -- (4) the quartic end theorem kills the quartic slice
  have hl2 : lowPart c'' 2 = 0 := by
    funext S
    simp only [lowPart, Pi.zero_apply]
    split_ifs with h
    · rw [val'' S 2 h (by decide), ← val'' {0, 1} 2 rfl (by decide), b2]
    · rfl
  have hl4 := ppp_end_quartic_eq_zero hsig'' b0 (by rw [b1]; exact hu) hl2 hcv''
  have q4 : ∀ S : Finset (Fin 8), S.card = 4 → γ 4 + pppICoeff A' C' D' S = 0 := by
    intro S hS
    have := congrFun hl4 S
    simp only [lowPart, hS, ↓reduceIte, Pi.zero_apply] at this
    rw [e'', Pi.add_apply, cardIdx_eq_of_card (m := 4) hS] at this
    exact this
  obtain ⟨qA, qB, qC, qD, -, -⟩ := pppQ4Coeff_at A' (-A' - 2 * C' - D') C' D'
    (-2 * C' - 2 * D') (-A' - 3 * D')
  have k1 := q4 {0, 1, 2, 3} rfl
  have k2 := q4 {0, 1, 2, 4} rfl
  have k3 := q4 {0, 1, 2, 5} rfl
  have k4 := q4 {0, 1, 2, 7} rfl
  rw [pppICoeff, qA] at k1
  rw [pppICoeff, qB] at k2
  rw [pppICoeff, qC] at k3
  rw [pppICoeff, qD] at k4
  have h5 : (5 : K) * γ 4 = 0 := by linear_combination k1 + k2 + 2 * k3 + k4
  have hγ4 : γ 4 = 0 := (mul_eq_zero.mp h5).resolve_left (by norm_num)
  have hA : A' = 0 := by linear_combination k1 - hγ4
  have hC : C' = 0 := by linear_combination k3 - hγ4
  have hD : D' = 0 := by linear_combination k4 - hγ4
  refine ⟨α, ?_⟩
  rw [e, hA, hC, hD]
  funext S
  simp [pppICoeff, pppQ4Coeff]

end Five

end IntegrableSystems.CubeType
