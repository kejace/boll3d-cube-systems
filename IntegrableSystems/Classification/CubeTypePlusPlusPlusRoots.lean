module

public import IntegrableSystems.Classification.CubeTypePlusPlusPlusEnds

/-!
# The class `(+++)`: root multiplicities of the diagonal polynomial

For a coefficient vector `c` on `Fin 8` the diagonal polynomial is
`pppDiag c = ∑_S c_S X^|S|`, so that `eval x (pppDiag c) = residual c (x, …, x)`.

* `pppDiag_coeff`, `pppDiag_eval`, `translC_empty`: coefficients and values;
* `pppDiag_translC` (translation is composition with `X + r`) and `pppDiag_invC` (inversion is
  the fixed-degree reflection `Polynomial.reflect 8`);
* `translC_ne_zero`: translation of a nonzero vector is nonzero (infinite field);
* `ppp_lowest_degree`: the lowest nonzero slice of a `(+++)`-signed cross-vanishing vector has
  degree in `{0, 1, 4, 7, 8}` and nonzero coefficient sum (characteristic `0`);
* `ppp_rootMultiplicity_mem`: every root of `pppDiag c` has multiplicity in `{0, 1, 4, 7, 8}`;
* `ppp_infMultiplicity_mem`: so does the root at infinity, `8 - natDegree (pppDiag c)`;
* `ppp_not_cross_of_double_root`: a root of multiplicity `2, 3, 5` or `6` excludes cross
  vanishing.

Scope: a necessary condition on the diagonal only. The pattern theorems, exhaustiveness, the
`(+++)` cover, O2 and BHCC are open. Only HC2, HC3, HC5, HC6 and zero-diagonal HC4 are used.
Nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine IntegrableSystems.CubeType.Symmetry

/-! ## Project-local Mathlib supplement — the diagonal polynomial -/

section Diag

variable {K : Type*} [Field K]

/-- **The diagonal polynomial** `pppDiag c = ∑_S c_S X^|S|`, the residual on the diagonal.
Project-local: the one-variable restriction carrying the root data of `c`. -/
noncomputable def pppDiag (c : Coefficients (Fin 8) K) : Polynomial K :=
  ∑ S : Finset (Fin 8), Polynomial.C (c S) * Polynomial.X ^ S.card

/-- **Coefficients of the diagonal**: `[X^m] pppDiag c = ∑_{|S| = m} c_S`. -/
theorem pppDiag_coeff (c : Coefficients (Fin 8) K) (m : ℕ) :
    (pppDiag c).coeff m = ∑ S : Finset (Fin 8), if S.card = m then c S else 0 := by
  simp only [pppDiag, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [eq_comm]

/-- The diagonal has degree at most `8`. -/
theorem pppDiag_coeff_eq_zero (c : Coefficients (Fin 8) K) {m : ℕ} (hm : 8 < m) :
    (pppDiag c).coeff m = 0 := by
  rw [pppDiag_coeff]
  refine sum_eq_zero fun S _ ↦ ?_
  have : S.card ≤ 8 := by simpa using card_le_univ S
  split_ifs <;> first | rfl | omega

/-- **Values of the diagonal**: `eval x (pppDiag c) = residual c (x, …, x)`. -/
theorem pppDiag_eval (c : Coefficients (Fin 8) K) (x : K) :
    (pppDiag c).eval x = residual c (fun _ ↦ x) := by
  simp [pppDiag, residual, Multiaffine.monomial, Polynomial.eval_finsetSum]

/-- **The empty coefficient of a translate** is the diagonal value:
`translC r c ∅ = eval r (pppDiag c)`. -/
theorem translC_empty (r : K) (c : Coefficients (Fin 8) K) :
    translC r c ∅ = (pppDiag c).eval r := by
  simp [translC, pppDiag, Polynomial.eval_finsetSum]

/-- **Diagonal under translation**: `pppDiag (translC r c) = (pppDiag c) ∘ (X + r)`
(infinite field). -/
theorem pppDiag_translC [Infinite K] (r : K) (c : Coefficients (Fin 8) K) :
    pppDiag (translC r c) = (pppDiag c).comp (Polynomial.X + Polynomial.C r) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_comp, pppDiag_eval, residual_translC, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, pppDiag_eval]

/-- **Diagonal under inversion**: `pppDiag (invC c) = reflect 8 (pppDiag c)` (fixed-degree
reflection). -/
theorem pppDiag_invC (c : Coefficients (Fin 8) K) :
    pppDiag (invC c) = Polynomial.reflect 8 (pppDiag c) := by
  ext n
  have hrev : ∀ k : ℕ, k ≤ 8 → (Polynomial.revAt 8 n = k ↔ n = 8 - k) := fun k hk ↦ by
    by_cases hn : n ≤ 8
    · rw [Polynomial.revAt_le hn]; omega
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; omega
  rw [Polynomial.coeff_reflect, pppDiag_coeff, pppDiag_coeff]
  refine Fintype.sum_bijective compl compl_involutive.bijective _ _ fun S ↦ ?_
  have h8 : S.card ≤ 8 := by simpa using card_le_univ S
  simp only [invC]
  rw [card_compl, Fintype.card_fin]
  have e : (8 - S.card = Polynomial.revAt 8 n) ↔ S.card = n := by
    rw [eq_comm, hrev _ (by omega)]; omega
  simp only [e]

end Diag

/-! ## Project-local Mathlib supplement — faithfulness of translation -/

section Faithful

variable {K : Type*} [Field K]

/-- **Translation is injective on nonzero vectors** (infinite field): if `c ≠ 0` then
`translC r c ≠ 0`. Project-local: residual faithfulness through `polynomial_injective`. -/
theorem translC_ne_zero [Infinite K] {c : Coefficients (Fin 8) K} (r : K) (hc : c ≠ 0) :
    translC r c ≠ 0 := by
  intro h
  apply hc
  have hres : residual c = residual (0 : Coefficients (Fin 8) K) := by
    funext f
    have e := residual_translC r c (fun i ↦ f i - r)
    simp only [sub_add_cancel] at e
    rw [← e, h]
    simp [residual]
  exact polynomial_injective (MvPolynomial.funext fun x ↦ by
    rw [eval_polynomial, eval_polynomial, hres])

end Faithful

/-! ## Project-local Mathlib supplement — the lowest slice has nonzero diagonal -/

section Lowest

variable {K : Type*} [Field K]

private theorem pppr_lowPart_lowPart (c : Coefficients (Fin 8) K) (d : ℕ) :
    lowPart (lowPart c d) d = lowPart c d := by
  funext S; simp only [lowPart]; split_ifs <;> rfl

private theorem pppr_sum_eq_residual (c : Coefficients (Fin 8) K) (m : ℕ) :
    (∑ S : Finset (Fin 8), if S.card = m then c S else 0) =
      residual (lowPart c m) (fun _ ↦ 1) := by
  simp [residual, Multiaffine.monomial, lowPart]

private theorem pppr_sum_const (c : Coefficients (Fin 8) K) {m : ℕ} {S₀ : Finset (Fin 8)}
    (h : ∀ S : Finset (Fin 8), S.card = m → c S = c S₀) :
    (∑ S : Finset (Fin 8), if S.card = m then c S else 0) = (Nat.choose 8 m : K) * c S₀ := by
  rw [← sum_filter, sum_congr rfl fun S hS ↦ h S (mem_filter.mp hS).2, sum_const,
    nsmul_eq_mul]
  congr 2
  have e : univ.filter (fun S : Finset (Fin 8) ↦ S.card = m) = powersetCard m univ := by
    ext S; simp
  rw [e, card_powersetCard, card_univ, Fintype.card_fin]

/-- **Lowest nonzero degree** (characteristic `0`): if `c` is `(+++)`-signed with cross
vanishing, `m ≤ 8`, `c_S = 0` for `|S| < m` and `c_S ≠ 0` for some `|S| = m`, then
`m ∈ {0, 1, 4, 7, 8}` and `∑_{|S| = m} c_S ≠ 0`. Uses HC2, HC3, HC5, HC6, the singleton
equalities and zero-diagonal HC4 only. -/
theorem ppp_lowest_degree [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) {m : ℕ}
    (hlow : ∀ S : Finset (Fin 8), S.card < m → c S = 0)
    (hex : ∃ S : Finset (Fin 8), S.card = m ∧ c S ≠ 0) :
    m ∈ ({0, 1, 4, 7, 8} : Finset ℕ) ∧
      (∑ S : Finset (Fin 8), if S.card = m then c S else 0) ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨S₁, hS₁, hcS₁⟩ := hex
  have hm8 : m ≤ 8 := by rw [← hS₁]; simpa using card_le_univ S₁
  have hcv' : MppCrossVanish (residual (lowPart c m)) := fun z j ↦
    crossPoly_lowPart_vanish hlow 0 j (fun z ↦ hcv z j) z
  have hne : lowPart c m ≠ 0 := fun h ↦ hcS₁ (by simpa [lowPart, hS₁] using congrFun h S₁)
  -- all size-`m` coefficients equal: the sum is a nonzero multiple
  have hconst : ∀ S₀ : Finset (Fin 8), S₀.card = m →
      (∀ S : Finset (Fin 8), S.card = m → c S = c S₀) →
        (∑ S : Finset (Fin 8), if S.card = m then c S else 0) ≠ 0 := by
    intro S₀ _ h
    rw [pppr_sum_const c h]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hm8).ne') ?_
    rw [← h S₁ hS₁]
    exact hcS₁
  have hzero : (m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6) → False := fun hm ↦
    hne (ppp_homog_eq_zero (lowPart_signed hc m) hm (pppr_lowPart_lowPart c m) hcv')
  interval_cases m
  · refine ⟨by decide, hconst ∅ rfl fun S hS ↦ ?_⟩
    rw [card_eq_zero.mp hS]
  · exact ⟨by decide, hconst {0} rfl fun S hS ↦ ppp_singleton_eq hc hS⟩
  · exact (hzero (by omega)).elim
  · exact (hzero (by omega)).elim
  · refine ⟨by decide, ?_⟩
    intro hsum
    apply hne
    have e4 := ppp_lowPart_four hc
    set A := c {0, 1, 2, 3}
    set B := c {0, 1, 2, 4}
    set C := c {0, 1, 2, 5}
    set D := c {0, 1, 2, 7}
    set E := c {0, 1, 6, 7}
    set F := c {0, 4, 5, 6}
    have hQ : residual (lowPart c 4) = pppQuartic A B C D E F := by
      funext f; rw [e4, residual_pppQ4Coeff]
    have hδ : 8 * A + 6 * B + 24 * C + 24 * D + 6 * E + 2 * F = 0 := by
      rw [pppr_sum_eq_residual, hQ] at hsum
      simp only [pppQuartic, mul_one] at hsum
      linear_combination hsum
    rw [hQ] at hcv'
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := pppQuartic_eq_zero_of_cross_of_diag hδ hcv'
    rw [e4, h0, h1, h2, h3, h4, h5]
    funext S
    simp [pppQ4Coeff]
  · exact (hzero (by omega)).elim
  · exact (hzero (by omega)).elim
  · refine ⟨by decide, hconst ({0}ᶜ) (by decide) fun S hS ↦ ?_⟩
    have h1 : (Sᶜ).card = 1 := by rw [card_compl, Fintype.card_fin, hS]
    have e := ppp_singleton_eq (invC_signed hc) h1
    simpa [invC] using e
  · refine ⟨by decide, hconst univ (by simp) fun S hS ↦ ?_⟩
    rw [(card_eq_iff_eq_univ S).mp (by simpa using hS)]

end Lowest

/-! ## Project-local Mathlib supplement — root multiplicities -/

section Mult

variable {K : Type*} [Field K]

/-- The trailing data of a nonzero signed cross-vanishing vector: the lowest nonzero degree
`m ∈ {0, 1, 4, 7, 8}` of `c` is the trailing degree of `pppDiag c`. -/
private theorem ppp_trailing [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) (hc0 : c ≠ 0) :
    ∃ m ∈ ({0, 1, 4, 7, 8} : Finset ℕ), (pppDiag c).coeff m ≠ 0 ∧
      (∀ k < m, (pppDiag c).coeff k = 0) ∧ (∀ S : Finset (Fin 8), S.card < m → c S = 0) ∧
      ∃ S : Finset (Fin 8), S.card = m ∧ c S ≠ 0 := by
  classical
  have hex : ∃ m, ∃ S : Finset (Fin 8), S.card = m ∧ c S ≠ 0 := by
    obtain ⟨S, hS⟩ := Function.ne_iff.mp hc0
    exact ⟨_, S, rfl, hS⟩
  set m := Nat.find hex
  have hlow : ∀ S : Finset (Fin 8), S.card < m → c S = 0 := fun S hS ↦ by
    by_contra h
    exact Nat.find_min hex hS ⟨S, rfl, h⟩
  obtain ⟨hmem, hsum⟩ := ppp_lowest_degree hc hcv hlow (Nat.find_spec hex)
  refine ⟨m, hmem, by rwa [pppDiag_coeff], fun k hk ↦ ?_, hlow, Nat.find_spec hex⟩
  rw [pppDiag_coeff]
  refine sum_eq_zero fun S _ ↦ ?_
  split_ifs with h
  · exact hlow S (by omega)
  · rfl

/-- **Multiplicity lemma** (characteristic `0`): for `c` `(+++)`-signed, nonzero, with cross
vanishing, `pppDiag c ≠ 0` and every `r` has multiplicity `m ∈ {0, 1, 4, 7, 8}` as a root of
`pppDiag c`; moreover `translC r c` vanishes below degree `m` and not identically in degree
`m`. Scope: a necessary condition on the diagonal; not a classification, not BHCC. -/
theorem ppp_rootMultiplicity_mem [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) (hc0 : c ≠ 0)
    (r : K) :
    pppDiag c ≠ 0 ∧ (pppDiag c).rootMultiplicity r ∈ ({0, 1, 4, 7, 8} : Finset ℕ) ∧
      (∀ S : Finset (Fin 8), S.card < (pppDiag c).rootMultiplicity r → translC r c S = 0) ∧
      ∃ S : Finset (Fin 8), S.card = (pppDiag c).rootMultiplicity r ∧ translC r c S ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨m, hmem, hcm, hk, hlow, hex⟩ := ppp_trailing (translC_signed hc r)
    (mppCrossVanish_translC r hcv) (translC_ne_zero r hc0)
  rw [pppDiag_translC] at hcm hk
  have hp : (pppDiag c).comp (Polynomial.X + Polynomial.C r) ≠ 0 := fun h ↦ hcm (by
    rw [h, Polynomial.coeff_zero])
  have hne : pppDiag c ≠ 0 := fun h ↦ hp (by rw [h, Polynomial.zero_comp])
  have hmult : (pppDiag c).rootMultiplicity r = m := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
    exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hcm)
      (Polynomial.le_natTrailingDegree hp hk)
  rw [hmult]
  exact ⟨hne, hmem, hlow, hex⟩

/-- **Multiplicity at infinity** (characteristic `0`): for `c` `(+++)`-signed, nonzero, with
cross vanishing, `8 - natDegree (pppDiag c) ∈ {0, 1, 4, 7, 8}`. -/
theorem ppp_infMultiplicity_mem [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hcv : MppCrossVanish (residual c)) (hc0 : c ≠ 0) :
    8 - (pppDiag c).natDegree ∈ ({0, 1, 4, 7, 8} : Finset ℕ) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hi0 : invC c ≠ 0 := fun h ↦ hc0 (by rw [← invC_invC c, h]; rfl)
  obtain ⟨m, hmem, hcm, hk, -, -⟩ := ppp_trailing (invC_signed hc) (mppCrossVanish_invC hcv) hi0
  have hm8 : m ≤ 8 := by
    by_contra h
    exact hcm (by rw [pppDiag_coeff_eq_zero _ (by omega)])
  rw [pppDiag_invC, Polynomial.coeff_reflect, Polynomial.revAt_le hm8] at hcm
  have hdeg : (pppDiag c).natDegree = 8 - m := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ hcm
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk' ↦ ?_
    have hk'' : 8 - m < k := by exact_mod_cast hk'
    by_cases hk8 : k ≤ 8
    · have := hk (8 - k) (by omega)
      rwa [pppDiag_invC, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega),
        show 8 - (8 - k) = k by omega] at this
    · exact pppDiag_coeff_eq_zero c (by omega)
  rwa [hdeg, show 8 - (8 - m) = m by omega]

/-- **No double roots** (characteristic `0`): if `c` is `(+++)`-signed and nonzero and some `r`
is a root of `pppDiag c` of multiplicity `2, 3, 5` or `6`, then `residual c` does not have
cross vanishing. -/
theorem ppp_not_cross_of_double_root [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hc0 : c ≠ 0) {r : K}
    (hr : (pppDiag c).rootMultiplicity r ∈ ({2, 3, 5, 6} : Finset ℕ)) :
    ¬ MppCrossVanish (residual c) := by
  intro hcv
  have h := (ppp_rootMultiplicity_mem hc hcv hc0 r).2.1
  simp only [mem_insert, mem_singleton] at h hr
  omega

end Mult

end IntegrableSystems.CubeType
