module

public import IntegrableSystems.Classification.CubeTypeN2OuterSlope

/-!
# N2 support `{1, …, 7}`: the triple-diagonal class T0

Blueprint chapter `Classification_CubeTypeN2TripleDiag`.

* `tdiag`, `eval_tdiag`, `eq_tripleDiag_form`: the triple-diagonal restriction
  `X₅, X₆ ↦ X₄` and the T0 normal form `R = (X₄ - X₅) P + (X₅ - X₆) P'` of a multi-affine `R`
  vanishing on `X₄ = X₅ = X₆`.
* `diag₅₆_splitDet_three_tripleDiag`, `diag₄₅_splitDet_one_tripleDiag`, `tripleDiag_diag_iff`:
  the two diagonal conditions in T0 normal form are `D₃(P) = 0` and `D₁(P') = 0`.
* `n2WeightedDifference`, `n2WeightedDifference_packet`, `not_genericAgree_n2WeightedDifference`:
  the weighted difference family `(X₄ - X₆)(X₇ - β X₂ - γ) - (α₀ + α₁ X₂) S` fails generic
  agreement.
* `polyMA/slopePoly/vars/rename_rho/tdiag_n2WeightedDifference`,
  `splitDet_one/three/six_n2WeightedDifference`, `diag/coinDet/coinDet_rho_n2WeightedDifference`,
  `irreducible_n2WeightedDifference`: the weighted family lies in the exact N2 residual.
* `n2TripleEx`, `n2TripleEx₂`: two further explicit T0 members of the residual (`vars`,
  irreducibility, `residual_…`), excluded by regular packets in characteristic `0`
  (`not_genericAgree_n2TripleEx`, `not_genericAgree_n2TripleEx₂`).

Scope: the T0 normal form and its diagonal reduction; exclusions of three named T0 families
over infinite fields (characteristic `0` for the two examples); residual facts. The T0 theorem,
the class T1, orbit distinctness and N2 stay open. Not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — the T0 normal form -/

noncomputable section TripleDiag

variable {K : Type*} [Field K]

/-- The **triple-diagonal restriction** `X₅ ↦ X₄`, `X₆ ↦ X₄`. `R` is *T0* if `tdiag R = 0`. -/
def tdiag : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update (update X 5 (X 4)) 6 (X 4))

/-- Evaluation of the triple-diagonal restriction. -/
theorem eval_tdiag (p : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    eval p (tdiag P) = eval (update (update p 5 (p 4)) 6 (p 4)) P := by
  rw [tdiag, eval_aeval_eq]
  congr 2
  funext k
  by_cases h6 : k = 6
  · subst h6; simp
  · by_cases h5 : k = 5
    · subst h5; simp
    · simp [update_of_ne h6, update_of_ne h5]

private theorem nmAdd {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p + q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem nmSub {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p - q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem nmMul {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem nmX {σ : Type*} {k j : σ} (h : k ≠ j) : k ∉ (X j : MvPolynomial σ K).vars := by
  classical
  rw [vars_X]
  simpa using h

private theorem nmNeg {σ : Type*} {k : σ} {p : MvPolynomial σ K} (hp : k ∉ p.vars) :
    k ∉ (-p).vars := by
  rwa [vars_neg]

private theorem degreeOf_zero_of_nm {P : MvPolynomial (Fin 8) K} {w : Fin 8} (h : w ∉ P.vars) :
    P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

private theorem nmSplit {Q : MvPolynomial (Fin 8) K} {t w : Fin 8}
    (hw : w = t ∨ w = 7 ∨ w ∉ Q.vars) :
    w ∉ (splitA₀ Q t).vars ∧ w ∉ (splitA₁ Q t).vars ∧ w ∉ (splitB₀ Q t).vars ∧
      w ∉ (splitB₁ Q t).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := Q) (t := t)
  have key : ∀ {S : MvPolynomial (Fin 8) K}, S.vars ⊆ (Q.vars.erase t).erase 7 → w ∉ S.vars :=
    fun {S} hS h ↦ by
      have := hS h
      simp only [Finset.mem_erase] at this
      rcases hw with rfl | rfl | hw
      · exact this.2.1 rfl
      · exact this.1 rfl
      · exact hw this.2.2
  exact ⟨key h1, key h2, key h3, key h4⟩

/-- `A X_k + B` is multi-affine for multi-affine `A, B` with `A` free of `X_k`. -/
private theorem polyMA_mul_X_add {A B : MvPolynomial (Fin 8) K} {k : Fin 8} (hA : PolyMA A)
    (hB : PolyMA B) (hk : k ∉ A.vars) : PolyMA (A * X k + B) := by
  intro v
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) (hB v))
  rw [degreeOf_X]
  by_cases hv : v = k
  · subst hv; simp [degreeOf_zero_of_nm hk]
  · simp only [hv, ↓reduceIte, add_zero]; exact hA v

/-- The part of `R` free of `X_t` (with its `X₇`-term). -/
private def lo (R : MvPolynomial (Fin 8) K) (t : Fin 8) : MvPolynomial (Fin 8) K :=
  splitA₀ R t * X 7 + splitB₀ R t

/-- The coefficient of `X_t` in `R`. -/
private def hi (R : MvPolynomial (Fin 8) K) (t : Fin 8) : MvPolynomial (Fin 8) K :=
  splitA₁ R t * X 7 + splitB₁ R t

private def sel (b : Bool) (R : MvPolynomial (Fin 8) K) (t : Fin 8) : MvPolynomial (Fin 8) K :=
  if b then hi R t else lo R t

private theorem eq_lo_hi {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {t : Fin 8} (ht : t ≠ 7) :
    R = sel false R t + sel true R t * X t := by
  simp only [sel, lo, hi, Bool.false_eq_true, ↓reduceIte]
  conv_lhs => rw [eq_split hR ht]
  ring

private theorem polyMA_sel (b : Bool) (R : MvPolynomial (Fin 8) K) (t : Fin 8) :
    PolyMA (sel b R t) := by
  have h7 := nmSplit (Q := R) (t := t) (w := 7) (Or.inr (Or.inl rfl))
  cases b
  · exact polyMA_mul_X_add (polyMA_splitA₀ R t) (polyMA_splitB₀ R t) h7.1
  · exact polyMA_mul_X_add (polyMA_splitA₁ R t) (polyMA_splitB₁ R t) h7.2.1

private theorem nm_sel (b : Bool) {R : MvPolynomial (Fin 8) K} {t w : Fin 8} (hw7 : w ≠ 7)
    (hw : w = t ∨ w ∉ R.vars) : w ∉ (sel b R t).vars := by
  have h := nmSplit (Q := R) (t := t) (w := w) (hw.elim Or.inl (Or.inr ∘ Or.inr))
  cases b
  · exact nmAdd (nmMul h.1 (nmX hw7)) h.2.2.1
  · exact nmAdd (nmMul h.2.1 (nmX hw7)) h.2.2.2

private theorem nm_sel_sel (b c : Bool) {Q : MvPolynomial (Fin 8) K} (h5 : (5 : Fin 8) ∉ Q.vars) :
    (4 : Fin 8) ∉ (sel c (sel b Q 4) 6).vars ∧ (5 : Fin 8) ∉ (sel c (sel b Q 4) 6).vars ∧
      (6 : Fin 8) ∉ (sel c (sel b Q 4) 6).vars :=
  ⟨nm_sel c (by decide) (Or.inr (nm_sel b (by decide) (Or.inl rfl))),
    nm_sel c (by decide) (Or.inr (nm_sel b (by decide) (Or.inr h5))),
    nm_sel c (by decide) (Or.inl rfl)⟩

private theorem eq_sel_sel {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) :
    Q = sel false (sel false Q 4) 6 + sel true (sel false Q 4) 6 * X 6 +
      (sel false (sel true Q 4) 6 + sel true (sel true Q 4) 6 * X 6) * X 4 := by
  conv_lhs => rw [eq_lo_hi hQ (t := 4) (by decide),
    eq_lo_hi (polyMA_sel false Q 4) (t := 6) (by decide),
    eq_lo_hi (polyMA_sel true Q 4) (t := 6) (by decide)]

/-- `tdiag` fixes a polynomial free of `X₅, X₆`. -/
private theorem tdiag_of_notMem {Q : MvPolynomial (Fin 8) K} (h5 : (5 : Fin 8) ∉ Q.vars)
    (h6 : (6 : Fin 8) ∉ Q.vars) : tdiag Q = Q := by
  conv_rhs => rw [← aeval_X_left_apply Q]
  rw [tdiag, aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have hm : i ∈ Q.vars := (mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩
  have i6 : i ≠ 6 := fun h ↦ h6 (h ▸ hm)
  have i5 : i ≠ 5 := fun h ↦ h5 (h ▸ hm)
  rw [update_of_ne i6, update_of_ne i5]

/-- A scalar cubic vanishing everywhere on an infinite field has zero coefficients. -/
private theorem coeffs_eq_zero_of_forall_cubic [Infinite K] {c₀ c₁ c₂ c₃ : K}
    (h : ∀ t : K, c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  set p : Polynomial K := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
    Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3 with hp
  have hp0 : p = 0 := Polynomial.funext fun t ↦ by simp [hp, h t]
  have e : ∀ n, p.coeff n = 0 := fun n ↦ by rw [hp0, Polynomial.coeff_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hp, Polynomial.coeff_X_pow, Polynomial.coeff_X] using e 0
  · simpa [hp, Polynomial.coeff_X_pow, Polynomial.coeff_X] using e 1
  · simpa [hp, Polynomial.coeff_X_pow, Polynomial.coeff_X] using e 2
  · simpa [hp, Polynomial.coeff_X_pow, Polynomial.coeff_X] using e 3

/-- Coefficients of a cubic in one variable, over an infinite field. -/
private theorem coeffs_eq_zero_of_cubic [Infinite K] {σ : Type*} {k : σ}
    {c₀ c₁ c₂ c₃ : MvPolynomial σ K} (h₀ : k ∉ c₀.vars) (h₁ : k ∉ c₁.vars) (h₂ : k ∉ c₂.vars)
    (h₃ : k ∉ c₃.vars) (h : c₀ + c₁ * X k + c₂ * X k ^ 2 + c₃ * X k ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  classical
  have key : ∀ y : σ → K, eval y c₀ = 0 ∧ eval y c₁ = 0 ∧ eval y c₂ = 0 ∧ eval y c₃ = 0 := by
    intro y
    refine coeffs_eq_zero_of_forall_cubic fun t ↦ ?_
    have := congrArg (MvPolynomial.eval (update y k t)) h
    simp only [map_add, map_mul, map_pow, eval_X, update_self, map_zero,
      eval_update_of_notMem_vars h₀, eval_update_of_notMem_vars h₁,
      eval_update_of_notMem_vars h₂, eval_update_of_notMem_vars h₃] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply MvPolynomial.funext <;> intro y <;> simp [key y]

/-- **T0 normal form**: over an infinite field, a multi-affine `R` vanishing on the triple
diagonal (`tdiag R = 0`) is `(X₄ - X₅) P + (X₅ - X₆) P'` with multi-affine `P` free of
`X₄, X₅` and `P'` free of `X₅, X₆`. -/
theorem eq_tripleDiag_form [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hT : tdiag R = 0) :
    ∃ P P' : MvPolynomial (Fin 8) K, PolyMA P ∧ PolyMA P' ∧ (4 : Fin 8) ∉ P.vars ∧
      (5 : Fin 8) ∉ P.vars ∧ (5 : Fin 8) ∉ P'.vars ∧ (6 : Fin 8) ∉ P'.vars ∧
      R = (X 4 - X 5) * P + (X 5 - X 6) * P' := by
  set L := sel false R 5 with hL
  set H := sel true R 5 with hH
  have eR : R = L + H * X 5 := eq_lo_hi hR (by decide)
  have nL : (5 : Fin 8) ∉ L.vars := nm_sel false (by decide) (Or.inl rfl)
  have nH : (5 : Fin 8) ∉ H.vars := nm_sel true (by decide) (Or.inl rfl)
  have eL := eq_sel_sel (polyMA_sel false R 5)
  have eH := eq_sel_sel (polyMA_sel true R 5)
  rw [← hL] at eL
  rw [← hH] at eH
  -- `pXYb`: coefficient of `X₄^X X₆^Y` in `L` (`b = l`) or `H` (`b = h`)
  obtain ⟨l004, l005, l006⟩ := nm_sel_sel false false nL
  obtain ⟨l014, l015, l016⟩ := nm_sel_sel false true nL
  obtain ⟨l104, l105, l106⟩ := nm_sel_sel true false nL
  obtain ⟨l114, l115, l116⟩ := nm_sel_sel true true nL
  obtain ⟨h004, h005, h006⟩ := nm_sel_sel false false nH
  obtain ⟨h014, h015, h016⟩ := nm_sel_sel false true nH
  obtain ⟨h104, h105, h106⟩ := nm_sel_sel true false nH
  obtain ⟨h114, h115, h116⟩ := nm_sel_sel true true nH
  have x4 : tdiag (X 4 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_of_ne (by decide), update_of_ne (by decide)]
  have x5 : tdiag (X 5 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_of_ne (by decide), update_self]
  have x6 : tdiag (X 6 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_self]
  have e := congrArg tdiag eR
  rw [hT, eL, eH] at e
  simp only [map_add, map_mul, tdiag_of_notMem l005 l006, tdiag_of_notMem l015 l016,
    tdiag_of_notMem l105 l106, tdiag_of_notMem l115 l116, tdiag_of_notMem h005 h006,
    tdiag_of_notMem h015 h016, tdiag_of_notMem h105 h106, tdiag_of_notMem h115 h116,
    x4, x5, x6] at e
  set L00 := sel false (sel false L 4) 6
  set L01 := sel true (sel false L 4) 6
  set L10 := sel false (sel true L 4) 6
  set L11 := sel true (sel true L 4) 6
  set H00 := sel false (sel false H 4) 6
  set H01 := sel true (sel false H 4) 6
  set H10 := sel false (sel true H 4) 6
  set H11 := sel true (sel true H 4) 6
  have hT' : L00 + (L01 + L10 + H00) * X 4 + (L11 + H01 + H10) * X 4 ^ 2 + H11 * X 4 ^ 3 = 0 := by
    linear_combination -e
  obtain ⟨z0, z1, z2, z3⟩ := coeffs_eq_zero_of_cubic l004 (nmAdd (nmAdd l014 l104) h004)
    (nmAdd (nmAdd l114 h014) h104) h114 hT'
  refine ⟨(L11 + H10) * X 6 + L10, H10 * X 4 + -L01, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact polyMA_mul_X_add (fun v ↦ (degreeOf_add_le _ _ _).trans
      (max_le (polyMA_sel _ _ _ v) (polyMA_sel _ _ _ v))) (polyMA_sel _ _ _) (nmAdd l116 h106)
  · exact polyMA_mul_X_add (polyMA_sel _ _ _)
      (fun v ↦ by rw [degreeOf_neg]; exact polyMA_sel _ _ _ v) h104
  · exact nmAdd (nmMul (nmAdd l114 h104) (nmX (by decide))) l104
  · exact nmAdd (nmMul (nmAdd l115 h105) (nmX (by decide))) l105
  · exact nmAdd (nmMul h105 (nmX (by decide))) (nmNeg l015)
  · exact nmAdd (nmMul h106 (nmX (by decide))) (nmNeg l016)
  · rw [eR, eL, eH]
    linear_combination z0 + (X 5 : MvPolynomial (Fin 8) K) * z1 +
      (X 5 * X 6 : MvPolynomial (Fin 8) K) * z2 + (X 4 * X 5 * X 6 : MvPolynomial (Fin 8) K) * z3

end TripleDiag

/-! ## Project-local Mathlib supplement — the diagonal conditions in T0 normal form -/

noncomputable section TripleDiagDets

variable {K : Type*} [Field K]

private theorem polyMA_tripleDiag {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars) :
    PolyMA ((X 4 - X 5) * P + (X 5 - X 6) * P') := by
  intro v
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_)
    ((degreeOf_mul_le _ _ _).trans ?_))
  · have hX : ∀ j : Fin 8, (X 4 - X j : MvPolynomial (Fin 8) K).degreeOf v ≤
        if v = 4 ∨ v = j then 1 else 0 := fun j ↦ by
      rw [sub_eq_add_neg]
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · rw [degreeOf_X]; split_ifs <;> simp_all
      · rw [degreeOf_neg, degreeOf_X]; split_ifs <;> simp_all
    refine (add_le_add (hX 5) le_rfl).trans ?_
    by_cases hv : v = 4 ∨ v = 5
    · rcases hv with rfl | rfl
      · simp [degreeOf_zero_of_nm h4]
      · simp [degreeOf_zero_of_nm h5]
    · simp only [hv, ↓reduceIte, zero_add]; exact hP v
  · have hX : (X 5 - X 6 : MvPolynomial (Fin 8) K).degreeOf v ≤
        if v = 5 ∨ v = 6 then 1 else 0 := by
      rw [sub_eq_add_neg]
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · rw [degreeOf_X]; split_ifs <;> simp_all
      · rw [degreeOf_neg, degreeOf_X]; split_ifs <;> simp_all
    refine (add_le_add hX le_rfl).trans ?_
    by_cases hv : v = 5 ∨ v = 6
    · rcases hv with rfl | rfl
      · simp [degreeOf_zero_of_nm h5']
      · simp [degreeOf_zero_of_nm h6']
    · simp only [hv, ↓reduceIte, zero_add]; exact hP' v

/-- **First diagonal condition in T0 normal form**: over an infinite field,
`diag₅₆ D₃(R) = (X₄ - X₅)² diag₅₆ D₃(P)` for `R = (X₄ - X₅) P + (X₅ - X₆) P'`. -/
theorem diag₅₆_splitDet_three_tripleDiag [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars) :
    diag₅₆ (splitA₀ ((X 4 - X 5) * P + (X 5 - X 6) * P') 3 *
          splitB₁ ((X 4 - X 5) * P + (X 5 - X 6) * P') 3 -
        splitA₁ ((X 4 - X 5) * P + (X 5 - X 6) * P') 3 *
          splitB₀ ((X 4 - X 5) * P + (X 5 - X 6) * P') 3) =
      (X 4 - X 5) ^ 2 *
        diag₅₆ (splitA₀ P 3 * splitB₁ P 3 - splitA₁ P 3 * splitB₀ P 3) := by
  have hR := polyMA_tripleDiag hP hP' h4 h5 h5' h6'
  apply MvPolynomial.funext
  intro f
  set g := update f 6 (f 5) with hg
  have key : ∀ s y : K, evalP ((X 4 - X 5) * P + (X 5 - X 6) * P') (update (update g 3 s) 7 y) =
      (f 4 - f 5) * evalP P (update (update g 3 s) 7 y) := by
    intro s y
    simp [evalP, hg, update_of_ne]
  rw [eval_diag₅₆, map_mul, eval_diag₅₆, eval_splitDet_eq hR (by decide),
    eval_splitDet_eq hP (by decide), ← hg]
  simp only [slope, key, map_pow, map_sub, eval_X]
  ring

/-- **Second diagonal condition in T0 normal form**: over an infinite field,
`diag₄₅ D₁(R) = (X₄ - X₆)² D₁(P')` for `R = (X₄ - X₅) P + (X₅ - X₆) P'`. -/
theorem diag₄₅_splitDet_one_tripleDiag [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars) :
    diag₄₅ (splitA₀ ((X 4 - X 5) * P + (X 5 - X 6) * P') 1 *
          splitB₁ ((X 4 - X 5) * P + (X 5 - X 6) * P') 1 -
        splitA₁ ((X 4 - X 5) * P + (X 5 - X 6) * P') 1 *
          splitB₀ ((X 4 - X 5) * P + (X 5 - X 6) * P') 1) =
      (X 4 - X 6) ^ 2 * (splitA₀ P' 1 * splitB₁ P' 1 - splitA₁ P' 1 * splitB₀ P' 1) := by
  have hR := polyMA_tripleDiag hP hP' h4 h5 h5' h6'
  apply MvPolynomial.funext
  intro f
  set g := update f 5 (f 4) with hg
  have key : ∀ s y : K, evalP ((X 4 - X 5) * P + (X 5 - X 6) * P') (update (update g 1 s) 7 y) =
      (f 4 - f 6) * evalP P' (update (update f 1 s) 7 y) := by
    intro s y
    have e : eval (update (update g 1 s) 7 y) P' = eval (update (update f 1 s) 7 y) P' := by
      rw [hg, update_comm (by decide : (5 : Fin 8) ≠ 1),
        update_comm (by decide : (5 : Fin 8) ≠ 7), eval_update_of_notMem_vars h5']
    simp only [evalP, map_add, map_mul, map_sub, eval_X, e]
    simp [hg, update_of_ne]
  rw [eval_diag₄₅, eval_splitDet_eq hR (by decide), map_mul, eval_splitDet_eq hP' (by decide),
    ← hg]
  simp only [slope, key, map_pow, map_sub, eval_X]
  ring

private theorem diag₅₆_eq_zero_iff [Infinite K] {Q : MvPolynomial (Fin 8) K}
    (h : (5 : Fin 8) ∉ Q.vars) : diag₅₆ Q = 0 ↔ Q = 0 := by
  refine ⟨fun hQ ↦ ?_, fun hQ ↦ by rw [hQ, map_zero]⟩
  apply MvPolynomial.funext
  intro f
  have e := congrArg (MvPolynomial.eval (update f 5 (f 6))) hQ
  have hu : update (update f 5 (f 6)) 6 (update f 5 (f 6) 5) = update f 5 (f 6) := by
    funext k
    by_cases hk : k = 6
    · subst hk; simp
    · rw [update_of_ne hk]
  rw [eval_diag₅₆, map_zero, hu, eval_update_of_notMem_vars h] at e
  rw [e, map_zero]

private theorem nmSplitDet {Q : MvPolynomial (Fin 8) K} {t w : Fin 8} (hw : w ∉ Q.vars) :
    w ∉ (splitA₀ Q t * splitB₁ Q t - splitA₁ Q t * splitB₀ Q t).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := nmSplit (Q := Q) (t := t) (w := w) (Or.inr (Or.inr hw))
  exact nmSub (nmMul h1 h4) (nmMul h2 h3)

/-- **The diagonal conditions in T0 normal form**: over an infinite field, for
`R = (X₄ - X₅) P + (X₅ - X₆) P'`, `diag₅₆ D₃(R) = 0 ↔ D₃(P) = 0` and
`diag₄₅ D₁(R) = 0 ↔ D₁(P') = 0`. -/
theorem tripleDiag_diag_iff [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars) :
    (diag₅₆ (splitA₀ ((X 4 - X 5) * P + (X 5 - X 6) * P') 3 *
          splitB₁ ((X 4 - X 5) * P + (X 5 - X 6) * P') 3 -
        splitA₁ ((X 4 - X 5) * P + (X 5 - X 6) * P') 3 *
          splitB₀ ((X 4 - X 5) * P + (X 5 - X 6) * P') 3) = 0 ↔
      splitA₀ P 3 * splitB₁ P 3 - splitA₁ P 3 * splitB₀ P 3 = 0) ∧
    (diag₄₅ (splitA₀ ((X 4 - X 5) * P + (X 5 - X 6) * P') 1 *
          splitB₁ ((X 4 - X 5) * P + (X 5 - X 6) * P') 1 -
        splitA₁ ((X 4 - X 5) * P + (X 5 - X 6) * P') 1 *
          splitB₀ ((X 4 - X 5) * P + (X 5 - X 6) * P') 1) = 0 ↔
      splitA₀ P' 1 * splitB₁ P' 1 - splitA₁ P' 1 * splitB₀ P' 1 = 0) := by
  have hX : ∀ i j : Fin 8, i ≠ j → (X i - X j : MvPolynomial (Fin 8) K) ^ 2 ≠ 0 := fun i j h ↦
    pow_ne_zero _ (sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne h))
  rw [diag₅₆_splitDet_three_tripleDiag hP hP' h4 h5 h5' h6',
    diag₄₅_splitDet_one_tripleDiag hP hP' h4 h5 h5' h6', mul_eq_zero, mul_eq_zero,
    diag₅₆_eq_zero_iff (nmSplitDet h5)]
  exact ⟨or_iff_right (hX 4 5 (by decide)), or_iff_right (hX 4 6 (by decide))⟩

end TripleDiagDets

/-! ## Project-local Mathlib supplement — the weighted difference family -/

noncomputable section Weighted

variable {K : Type*} [Field K]

/-- The **weighted difference family**
`(X₄ - X₆)(X₇ - β X₂ - γ) - (α₀ + α₁ X₂)(X₁ (X₄ - X₅) + X₃ (X₅ - X₆))`, a T0 member of the
exact N2 residual; at `α₁ = 0` it is `n2Difference α₀ β γ`. -/
def n2WeightedDifference (α₀ α₁ β γ : K) : MvPolynomial (Fin 8) K :=
  (X 4 - X 6) * (X 7 - C β * X 2 - C γ) -
    (C α₀ + C α₁ * X 2) * (X 1 * (X 4 - X 5) + X 3 * (X 5 - X 6))

/-- The **packet** `(0, 0, 1, 0, 0, 0, 0, g, h, h, s h)` for the weighted difference family. -/
def n2WeightedDifferencePacket (g h s : K) : Initial K :=
  ⟨0, 0, 1, 0, 0, 0, 0, g, h, h, s * h⟩

/-- Face values of the weighted difference family. -/
theorem n2W_eval (α₀ α₁ β γ a b c d e f g y : K) :
    evalP (n2WeightedDifference α₀ α₁ β γ) (update (face a b c d e f g) 7 y) =
      (e - g) * (y - β * c - γ) - (α₀ + α₁ * c) * (b * (e - f) + d * (f - g)) := by
  simp [evalP, n2WeightedDifference, face]

/-- Face slopes of the weighted difference family. -/
theorem n2W_slope (α₀ α₁ β γ a b c d e f g : K) :
    slope (evalP (n2WeightedDifference α₀ α₁ β γ)) (face a b c d e f g) = e - g := by
  rw [slope, n2W_eval, n2W_eval]
  ring

/-- Solved face values of the weighted difference family. -/
theorem n2W_solve (α₀ α₁ β γ a b c d e f g : K) :
    solve (evalP (n2WeightedDifference α₀ α₁ β γ)) (face a b c d e f g) =
      ((e - g) * (β * c + γ) + (α₀ + α₁ * c) * (b * (e - f) + d * (f - g))) / (e - g) := by
  rw [solve, n2W_slope, n2W_eval]
  congr 1
  ring

/-- The weighted difference family is multi-affine. -/
theorem multiAffine_n2WeightedDifference (α₀ α₁ β γ : K) :
    MultiAffine (evalP (n2WeightedDifference α₀ α₁ β γ)) := by
  intro f i y
  fin_cases i <;> simp [evalP, n2WeightedDifference] <;> ring

/-- **The packet is regular**: if `β, h, s ≠ 0` and `s ≠ 1`, then
`n2WeightedDifferencePacket g h s` is eight-slope regular for the weighted difference family,
with `top₂ = β h + γ + h (α₀ + α₁ h)` and `top₃ = β h + γ`. -/
theorem n2WeightedDifference_packet {α₀ α₁ β γ g h s : K} (hβ : β ≠ 0) (hh : h ≠ 0)
    (hs : s ≠ 0) (hs1 : s ≠ 1) :
    (n2WeightedDifferencePacket g h s).EightSlopeRegular
        (evalP (n2WeightedDifference α₀ α₁ β γ)) ∧
      (n2WeightedDifferencePacket g h s).top₂ (evalP (n2WeightedDifference α₀ α₁ β γ)) =
        β * h + γ + h * (α₀ + α₁ * h) ∧
      (n2WeightedDifferencePacket g h s).top₃ (evalP (n2WeightedDifference α₀ α₁ β γ)) =
        β * h + γ := by
  set Q := evalP (n2WeightedDifference α₀ α₁ β γ) with hQ
  set v := n2WeightedDifferencePacket g h s with hv
  have hs' : h - s * h ≠ 0 := by
    have : h - s * h = h * (1 - s) := by ring
    rw [this]
    exact mul_ne_zero hh (sub_ne_zero.mpr (Ne.symm hs1))
  have hsh : s * h ≠ 0 := mul_ne_zero hs hh
  have x123 : v.x₁₂₃ Q = β + γ := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hv, n2WeightedDifferencePacket, hQ, n2W_solve]
    field_simp
    ring
  have x124 : v.x₁₂₄ Q = β + γ := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hv, n2WeightedDifferencePacket, hQ, n2W_solve]
    field_simp
    ring
  have x134 : v.x₁₃₄ Q = γ := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hv, n2WeightedDifferencePacket, hQ, n2W_solve]
    field_simp
    ring
  have x234 : v.x₂₃₄ Q = γ := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hv, n2WeightedDifferencePacket, hQ, n2W_solve]
    field_simp
    ring
  have t2 : v.top₂ Q = β * h + γ + h * (α₀ + α₁ * h) := by
    simp only [Initial.top₂, Initial.faceUpper₂, x123, x124, x234]
    simp only [hv, n2WeightedDifferencePacket, hQ, n2W_solve]
    have : β + γ - γ = β := by ring
    rw [this]
    field_simp
    ring
  have t3 : v.top₃ Q = β * h + γ := by
    simp only [Initial.top₃, Initial.faceUpper₃, x123, x134, x234]
    simp only [hv, n2WeightedDifferencePacket, hQ, n2W_solve]
    have : β + γ - γ = β := by ring
    rw [this]
    field_simp
    ring
  refine ⟨?_, t2, t3⟩
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, x123, x124, x134, x234]
  simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, hv, n2WeightedDifferencePacket, hQ, n2W_slope]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hβ, hh, hs', hsh]

/-- **The weighted difference family fails generic agreement**: over an infinite field, for
`α₀ ≠ 0 ∨ α₁ ≠ 0` and `β ≠ 0`, `¬ GenericAgree (evalP (n2WeightedDifference α₀ α₁ β γ))`
for every `γ`. -/
theorem not_genericAgree_n2WeightedDifference [Infinite K] {α₀ α₁ β : K} (γ : K)
    (hα : α₀ ≠ 0 ∨ α₁ ≠ 0) (hβ : β ≠ 0) :
    ¬ GenericAgree (evalP (n2WeightedDifference α₀ α₁ β γ)) := by
  classical
  obtain ⟨h, hh⟩ := Infinite.exists_notMem_finset ({0, -α₀ / α₁} : Finset K)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh hs
  have hqh : α₀ + α₁ * h ≠ 0 := by
    intro e
    by_cases h1 : α₁ = 0
    · rw [h1, zero_mul, add_zero] at e
      exact hα.elim (· e) (· h1)
    · exact hh.2 (by field_simp; linear_combination e)
  obtain ⟨hreg, t2, t3⟩ := n2WeightedDifference_packet (α₀ := α₀) (α₁ := α₁) (γ := γ) (g := 0)
    hβ hh.1 hs.1 hs.2
  refine not_genericAgree_of_regular_disagree (multiAffine_n2WeightedDifference α₀ α₁ β γ) _
    hreg ?_
  rintro ⟨e1, e2, -⟩
  have e := e1.symm.trans e2
  rw [t2, t3] at e
  exact mul_ne_zero hh.1 hqh (by linear_combination e)

end Weighted

/-! ## Project-local Mathlib supplement — the weighted family lies in the residual -/

noncomputable section WeightedResidual

variable {K : Type*} [Field K]

private theorem maX (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem maC (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem maMul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  by_cases hv : v ∈ S
  · rw [degreeOf_zero_of_nm fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [degreeOf_zero_of_nm fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem maAdd {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

private theorem maSub {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P - Q) ∧ (P - Q).vars ⊆ S ∪ T := by
  rw [sub_eq_add_neg]
  exact maAdd hP ⟨fun v ↦ by rw [degreeOf_neg]; exact hQ.1 v, by rw [vars_neg]; exact hQ.2⟩

private theorem ma_n2W (α₀ α₁ β γ : K) :
    PolyMA (n2WeightedDifference α₀ α₁ β γ) ∧
      (n2WeightedDifference α₀ α₁ β γ).vars ⊆ {1, 2, 3, 4, 5, 6, 7} := by
  have h1 := maMul (maSub (maX 4) (maX 6)) (maSub (maSub (maX 7) (maMul (maC β) (maX 2)
    (by decide))) (maC γ)) (by decide)
  have h2 := maMul (maAdd (maC α₀) (maMul (maC α₁) (maX 2) (by decide)))
    (maAdd (maMul (maX 1) (maSub (maX 4) (maX 5)) (by decide))
    (maMul (maX 3) (maSub (maX 5) (maX 6)) (by decide))) (by decide)
  obtain ⟨m, hv⟩ := maSub h1 h2
  exact ⟨m, hv.trans (by decide)⟩

/-- The weighted difference family is multi-affine as a polynomial. -/
theorem polyMA_n2WeightedDifference (α₀ α₁ β γ : K) :
    PolyMA (n2WeightedDifference α₀ α₁ β γ) :=
  (ma_n2W α₀ α₁ β γ).1

/-- **Top slope**: `slopePoly (n2WeightedDifference α₀ α₁ β γ) = X₄ - X₆`. -/
theorem slopePoly_n2WeightedDifference (α₀ α₁ β γ : K) :
    slopePoly (n2WeightedDifference α₀ α₁ β γ) = X 4 - X 6 := by
  simp [slopePoly, n2WeightedDifference, update_of_ne]
  ring

private theorem exists_coef_ne_zero {α₀ α₁ : K} (hα : α₀ ≠ 0 ∨ α₁ ≠ 0) :
    ∃ b : K, α₀ + α₁ * b ≠ 0 := by
  by_cases h0 : α₀ = 0
  · exact ⟨1, by rw [h0, zero_add, mul_one]; exact hα.resolve_left (not_not.mpr h0)⟩
  · exact ⟨0, by rw [mul_zero, add_zero]; exact h0⟩

/-- **Full support**: for `α₀ ≠ 0 ∨ α₁ ≠ 0` and `β ≠ 0`,
`vars (n2WeightedDifference α₀ α₁ β γ) = {1, …, 7}`. -/
theorem vars_n2WeightedDifference {α₀ α₁ β : K} (γ : K) (hα : α₀ ≠ 0 ∨ α₁ ≠ 0)
    (hβ : β ≠ 0) : (n2WeightedDifference α₀ α₁ β γ).vars = {1, 2, 3, 4, 5, 6, 7} := by
  classical
  obtain ⟨b, hb⟩ := exists_coef_ne_zero hα
  refine Finset.Subset.antisymm (ma_n2W α₀ α₁ β γ).2 fun i hi ↦ ?_
  by_contra h
  have key := fun (y : Fin 8 → K) (t : K) ↦ eval_update_of_notMem_vars h y t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := key ![0, 0, b, 0, 1, 0, 0, 0] 1
    simp [n2WeightedDifference, update] at this
    exact hb this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2WeightedDifference, update] at this
    exact hβ this
  · have := key ![0, 0, b, 0, 0, 1, 0, 0] 1
    simp [n2WeightedDifference, update] at this
    exact hb (by linear_combination -this)
  · have := key ![0, 0, 0, 0, 0, 0, 0, γ + 1] 1
    simp [n2WeightedDifference, update] at this
  · have := key ![0, 1, b, 0, 0, 0, 0, 0] 1
    simp [n2WeightedDifference, update] at this
    exact hb (by linear_combination this)
  · have := key ![0, 0, 0, 0, 0, 0, 0, γ + 1] 1
    simp [n2WeightedDifference, update] at this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2WeightedDifference, update] at this

/-- **`ρ` negates the family**: `rename (Symmetry.gen 2) (n2WeightedDifference α₀ α₁ β γ) =
-n2WeightedDifference α₀ α₁ β γ`. -/
theorem rename_rho_n2WeightedDifference (α₀ α₁ β γ : K) :
    rename (Symmetry.gen 2) (n2WeightedDifference α₀ α₁ β γ) =
      -n2WeightedDifference α₀ α₁ β γ := by
  have g1 : (Symmetry.gen 2) 1 = 3 := rfl
  have g2 : (Symmetry.gen 2) 2 = 2 := rfl
  have g3 : (Symmetry.gen 2) 3 = 1 := rfl
  have g4 : (Symmetry.gen 2) 4 = 6 := rfl
  have g5 : (Symmetry.gen 2) 5 = 5 := rfl
  have g6 : (Symmetry.gen 2) 6 = 4 := rfl
  have g7 : (Symmetry.gen 2) 7 = 7 := rfl
  simp only [n2WeightedDifference, map_sub, map_add, map_mul, rename_X, rename_C, g1, g2, g3,
    g4, g5, g6, g7]
  ring

/-- **T0**: `tdiag (n2WeightedDifference α₀ α₁ β γ) = 0`. -/
theorem tdiag_n2WeightedDifference (α₀ α₁ β γ : K) :
    tdiag (n2WeightedDifference α₀ α₁ β γ) = 0 := by
  have x4 : tdiag (X 4 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_of_ne (by decide), update_of_ne (by decide)]
  have x5 : tdiag (X 5 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_of_ne (by decide), update_self]
  have x6 : tdiag (X 6 : MvPolynomial (Fin 8) K) = X 4 := by
    rw [tdiag, aeval_X, update_self]
  simp only [n2WeightedDifference, map_sub, map_add, map_mul, x4, x5, x6, sub_self, zero_mul,
    mul_zero, add_zero]

/-- **Split determinant `D₁`**: `D₁ = -(α₀ + α₁ X₂)(X₄ - X₆)(X₄ - X₅)`. -/
theorem splitDet_one_n2WeightedDifference [Infinite K] (α₀ α₁ β γ : K) :
    splitA₀ (n2WeightedDifference α₀ α₁ β γ) 1 * splitB₁ (n2WeightedDifference α₀ α₁ β γ) 1 -
        splitA₁ (n2WeightedDifference α₀ α₁ β γ) 1 * splitB₀ (n2WeightedDifference α₀ α₁ β γ) 1 =
      -((C α₀ + C α₁ * X 2) * (X 4 - X 6) * (X 4 - X 5)) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_splitDet_eq (polyMA_n2WeightedDifference α₀ α₁ β γ) (by decide)]
  simp [slope, evalP, n2WeightedDifference, update]
  ring

/-- **Split determinant `D₃`**: `D₃ = -(α₀ + α₁ X₂)(X₄ - X₆)(X₅ - X₆)`. -/
theorem splitDet_three_n2WeightedDifference [Infinite K] (α₀ α₁ β γ : K) :
    splitA₀ (n2WeightedDifference α₀ α₁ β γ) 3 * splitB₁ (n2WeightedDifference α₀ α₁ β γ) 3 -
        splitA₁ (n2WeightedDifference α₀ α₁ β γ) 3 * splitB₀ (n2WeightedDifference α₀ α₁ β γ) 3 =
      -((C α₀ + C α₁ * X 2) * (X 4 - X 6) * (X 5 - X 6)) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_splitDet_eq (polyMA_n2WeightedDifference α₀ α₁ β γ) (by decide)]
  simp [slope, evalP, n2WeightedDifference, update]
  ring

/-- **Split determinant `D₆`**: `D₆ = (α₀ + α₁ X₂)(X₃ - X₁)(X₄ - X₅)`. -/
theorem splitDet_six_n2WeightedDifference [Infinite K] (α₀ α₁ β γ : K) :
    splitA₀ (n2WeightedDifference α₀ α₁ β γ) 6 * splitB₁ (n2WeightedDifference α₀ α₁ β γ) 6 -
        splitA₁ (n2WeightedDifference α₀ α₁ β γ) 6 * splitB₀ (n2WeightedDifference α₀ α₁ β γ) 6 =
      (C α₀ + C α₁ * X 2) * (X 3 - X 1) * (X 4 - X 5) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_splitDet_eq (polyMA_n2WeightedDifference α₀ α₁ β γ) (by decide)]
  simp [slope, evalP, n2WeightedDifference, update]
  ring

/-- **Both diagonal conditions**: `diag₄₅ D₁ = 0` and `diag₅₆ D₃ = 0` for the weighted
family. -/
theorem diag_n2WeightedDifference [Infinite K] (α₀ α₁ β γ : K) :
    diag₄₅ (splitA₀ (n2WeightedDifference α₀ α₁ β γ) 1 *
        splitB₁ (n2WeightedDifference α₀ α₁ β γ) 1 -
        splitA₁ (n2WeightedDifference α₀ α₁ β γ) 1 *
        splitB₀ (n2WeightedDifference α₀ α₁ β γ) 1) = 0 ∧
      diag₅₆ (splitA₀ (n2WeightedDifference α₀ α₁ β γ) 3 *
        splitB₁ (n2WeightedDifference α₀ α₁ β γ) 3 -
        splitA₁ (n2WeightedDifference α₀ α₁ β γ) 3 *
        splitB₀ (n2WeightedDifference α₀ α₁ β γ) 3) = 0 := by
  rw [splitDet_one_n2WeightedDifference, splitDet_three_n2WeightedDifference]
  constructor
  · simp [diag₄₅, update_of_ne]
  · simp [diag₅₆, update_of_ne]

private theorem coinDet_aux [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {ε α₀ α₁ β γ : K} (hε : ε ≠ 0)
    (hsl : ∀ a b c d e f g : K, slope (evalP R) (face a b c d e f g) = ε * (e - g))
    (hso : ∀ a b c d e f g : K, e - g ≠ 0 → solve (evalP R) (face a b c d e f g) =
      ((e - g) * (β * c + γ) + (α₀ + α₁ * c) * (b * (e - f) + d * (f - g))) / (e - g))
    (hD : splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6 =
      (C α₀ + C α₁ * X 2) * (X 3 - X 1) * (X 4 - X 5)) :
    coinDet R = 0 := by
  have hX : ∀ i j : Fin 11, i ≠ j → (X i - X j : MvPolynomial (Fin 11) K) ≠ 0 := fun i j h ↦
    sub_ne_zero.mpr ((X_injective (σ := Fin 11) (R := K)).ne h)
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ((X 5 - X 6) * (X 5 - X 7) : MvPolynomial (Fin 11) K))
    (mul_ne_zero (hX 5 6 (by decide)) (hX 5 7 (by decide))) fun z hz ↦ ?_
  simp only [map_mul, map_sub, eval_X] at hz
  have h56 : z 5 - z 6 ≠ 0 := left_ne_zero_of_mul hz
  have h57 : z 5 - z 7 ≠ 0 := right_ne_zero_of_mul hz
  have l0 : (initialOfCoords (coinPt₁₂ z)).lowerFace 0 =
      face (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 6) := by
    funext k
    fin_cases k <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords,
      coinPt₁₂]
  have l1 : (initialOfCoords (coinPt₁₂ z)).lowerFace 1 =
      face (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 7) := by
    funext k
    fin_cases k <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords,
      coinPt₁₂]
  have hw : solve (evalP R) (face (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 6)) =
      solve (evalP R) (face (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 7)) := by
    rw [hso _ _ _ _ _ _ _ h56, hso _ _ _ _ _ _ _ h57]
    field_simp
    ring
  rw [eval_coinDet hR z (by rw [l0, hsl]; exact mul_ne_zero hε h56)
    (by rw [l1, hsl]; exact mul_ne_zero hε h57), l0, l1, hD, hw]
  simp

/-- **`Δ(R) = 0`** for the weighted difference family (over an infinite field). -/
theorem coinDet_n2WeightedDifference [Infinite K] (α₀ α₁ β γ : K) :
    coinDet (n2WeightedDifference α₀ α₁ β γ) = 0 :=
  coinDet_aux (polyMA_n2WeightedDifference α₀ α₁ β γ) (ε := 1) (α₀ := α₀) (α₁ := α₁) (β := β)
    (γ := γ) one_ne_zero (fun a b c d e f g ↦ by rw [n2W_slope, one_mul])
    (fun a b c d e f g _ ↦ n2W_solve α₀ α₁ β γ a b c d e f g)
    (splitDet_six_n2WeightedDifference α₀ α₁ β γ)

/-- **`Δ(ρ R) = 0`** for the weighted difference family, `ρ = Symmetry.gen 2` (over an infinite
field). -/
theorem coinDet_rho_n2WeightedDifference [Infinite K] (α₀ α₁ β γ : K) :
    coinDet (rename (Symmetry.gen 2) (n2WeightedDifference α₀ α₁ β γ)) = 0 := by
  rw [rename_rho_n2WeightedDifference]
  have hm : PolyMA (-n2WeightedDifference α₀ α₁ β γ) := fun v ↦ by
    rw [degreeOf_neg]; exact polyMA_n2WeightedDifference α₀ α₁ β γ v
  have hev : evalP (-n2WeightedDifference α₀ α₁ β γ) =
      fun f ↦ -evalP (n2WeightedDifference α₀ α₁ β γ) f := by
    funext f; simp [evalP]
  refine coinDet_aux hm (ε := -1) (α₀ := α₀) (α₁ := α₁) (β := β) (γ := γ) (by norm_num)
    (fun a b c d e f g ↦ ?_) (fun a b c d e f g h ↦ ?_) ?_
  · rw [hev, slope]
    have := n2W_slope α₀ α₁ β γ a b c d e f g
    rw [slope] at this
    linear_combination -this
  · rw [hev, solve, slope, ← n2W_solve, solve, slope]
    rw [neg_neg, neg_sub_neg, ← neg_sub, div_neg, neg_div]
  · apply MvPolynomial.funext
    intro f
    rw [eval_splitDet_eq hm (by decide)]
    simp [slope, evalP, n2WeightedDifference, update]
    ring

private theorem aeval_update_seven_eq {P : MvPolynomial (Fin 8) K}
    (hP : (7 : Fin 8) ∉ P.vars) (c : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c) P = P := by
  conv_rhs => rw [← aeval_X_left_apply P]
  rw [aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ 7 := by
    rintro rfl
    exact hP ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

/-- A factor of the weighted family free of `X₇` is a unit (for `α₀ + α₁ b ≠ 0`). -/
private theorem isUnit_of_n2W_eq_mul {α₀ α₁ b : K} (β γ : K) (hb : α₀ + α₁ * b ≠ 0)
    {P Q : MvPolynomial (Fin 8) K} (hPQ : n2WeightedDifference α₀ α₁ β γ = P * Q)
    (hP7 : P.degreeOf 7 = 0) : IsUnit P := by
  have hP7' : (7 : Fin 8) ∉ P.vars := fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) hP7
  set S := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) Q -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q with hS
  have hA : (X 4 - X 6 : MvPolynomial (Fin 8) K) = P * S := by
    rw [← slopePoly_n2WeightedDifference α₀ α₁ β γ, slopePoly, hPQ, map_mul, map_mul,
      aeval_update_seven_eq hP7', aeval_update_seven_eq hP7', hS]
    ring
  have hB : constPoly (n2WeightedDifference α₀ α₁ β γ) =
      P * aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q := by
    rw [constPoly, hPQ, map_mul, aeval_update_seven_eq hP7']
  have hBf : constPoly (n2WeightedDifference α₀ α₁ β γ) =
      -((X 4 - X 6) * (C β * X 2 + C γ)) -
        (C α₀ + C α₁ * X 2) * (X 1 * (X 4 - X 5) + X 3 * (X 5 - X 6)) := by
    simp [constPoly, n2WeightedDifference, update_of_ne]
    ring
  have h46 : (X 4 - X 6 : MvPolynomial (Fin 8) K) ≠ 0 :=
    sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne (by decide))
  have hP0 : P ≠ 0 := left_ne_zero_of_mul (hA ▸ h46)
  have hS0 : S ≠ 0 := right_ne_zero_of_mul (hA ▸ h46)
  have htd := totalDegree_mul_of_isDomain hP0 hS0
  rw [← hA] at htd
  have hle : (X 4 - X 6 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_neg, totalDegree_X]
  rcases (by omega : P.totalDegree = 0 ∨ S.totalDegree = 0) with h | h
  · rw [totalDegree_eq_zero_iff_eq_C] at h
    have hc : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [h, hc, C_0])
    rw [h]
    exact (Ne.isUnit hc).map C
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have hs : S.coeff 0 ≠ 0 := fun hc ↦ hS0 (by rw [h, hc, C_0])
    set x : Fin 8 → K := ![0, 1, b, 0, 0, 1, 0, 0] with hx
    have e1 := congrArg (MvPolynomial.eval x) hA
    rw [h] at e1
    simp only [map_sub, map_mul, eval_X, eval_C, hx] at e1
    have hPx : eval x P = 0 := by
      have : eval x P * S.coeff 0 = 0 := by
        rw [← e1]; simp
      exact (mul_eq_zero.mp this).resolve_right hs
    have e2 := congrArg (MvPolynomial.eval x) (hB.symm.trans hBf)
    rw [map_mul, hPx, zero_mul] at e2
    simp [hx] at e2
    exact hb (by linear_combination -e2)

/-- **Irreducibility**: for `α₀ ≠ 0 ∨ α₁ ≠ 0`, `n2WeightedDifference α₀ α₁ β γ` is
irreducible (any field). -/
theorem irreducible_n2WeightedDifference {α₀ α₁ : K} (β γ : K) (hα : α₀ ≠ 0 ∨ α₁ ≠ 0) :
    Irreducible (n2WeightedDifference α₀ α₁ β γ) := by
  classical
  obtain ⟨b, hb⟩ := exists_coef_ne_zero hα
  have h7 : (7 : Fin 8) ∈ (n2WeightedDifference α₀ α₁ β γ).vars := by
    by_contra h
    have := eval_update_of_notMem_vars h ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2WeightedDifference, update] at this
  have hR0 : n2WeightedDifference α₀ α₁ β γ ≠ 0 := fun h ↦ by simp [h] at h7
  have hdeg : (n2WeightedDifference α₀ α₁ β γ).degreeOf 7 ≤ 1 :=
    polyMA_n2WeightedDifference α₀ α₁ β γ 7
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a c hac ↦ ?_⟩
  · exact (mem_vars_iff_degreeOf_ne_zero.mp h7) (degreeOf_eq_zero_of_isUnit hu 7)
  · have ha : a ≠ 0 := left_ne_zero_of_mul (hac ▸ hR0)
    have hc : c ≠ 0 := right_ne_zero_of_mul (hac ▸ hR0)
    have hd := degreeOf_mul_eq (n := 7) ha hc
    rw [← hac] at hd
    rcases (by omega : a.degreeOf 7 = 0 ∨ c.degreeOf 7 = 0) with h | h
    · exact Or.inl (isUnit_of_n2W_eq_mul β γ hb hac h)
    · exact Or.inr (isUnit_of_n2W_eq_mul β γ hb (hac.trans (mul_comm a c)) h)

end WeightedResidual

/-! ## Project-local Mathlib supplement — two further T0 members of the residual -/

noncomputable section Examples

variable {K : Type*} [Field K]

/-- The explicit T0 equation `R_ex = (X₄ - X₅)(X₇ - X₁ - X₂) + (X₅ - X₆) X₄ (X₇ - X₂ - X₃)`. -/
def n2TripleEx : MvPolynomial (Fin 8) K :=
  (X 4 - X 5) * (X 7 - X 1 - X 2) + (X 5 - X 6) * X 4 * (X 7 - X 2 - X 3)

/-- The explicit T0 equation `R₂ = (X₄ - X₅)(X₇ - X₁ + X₂) + (X₅ - X₆)(X₂ - X₃) X₇`. -/
def n2TripleEx₂ : MvPolynomial (Fin 8) K :=
  (X 4 - X 5) * (X 7 - X 1 + X 2) + (X 5 - X 6) * (X 2 - X 3) * X 7

private theorem ex_eval (a b c d e f g y : K) :
    evalP (n2TripleEx (K := K)) (update (face a b c d e f g) 7 y) =
      (e - f) * (y - b - c) + (f - g) * e * (y - c - d) := by
  simp [evalP, n2TripleEx, face]

private theorem ex_slope (a b c d e f g : K) :
    slope (evalP (n2TripleEx (K := K))) (face a b c d e f g) = (e - f) + (f - g) * e := by
  rw [slope, ex_eval, ex_eval]
  ring

private theorem ex_solve (a b c d e f g : K) :
    solve (evalP (n2TripleEx (K := K))) (face a b c d e f g) =
      ((e - f) * (b + c) + (f - g) * e * (c + d)) / ((e - f) + (f - g) * e) := by
  rw [solve, ex_slope, ex_eval]
  congr 1
  ring

private theorem ex₂_eval (a b c d e f g y : K) :
    evalP (n2TripleEx₂ (K := K)) (update (face a b c d e f g) 7 y) =
      (e - f) * (y - b + c) + (f - g) * (c - d) * y := by
  simp [evalP, n2TripleEx₂, face]

private theorem ex₂_slope (a b c d e f g : K) :
    slope (evalP (n2TripleEx₂ (K := K))) (face a b c d e f g) = (e - f) + (f - g) * (c - d) := by
  rw [slope, ex₂_eval, ex₂_eval]
  ring

private theorem ex₂_solve (a b c d e f g : K) :
    solve (evalP (n2TripleEx₂ (K := K))) (face a b c d e f g) =
      ((e - f) * (b - c)) / ((e - f) + (f - g) * (c - d)) := by
  rw [solve, ex₂_slope, ex₂_eval]
  congr 1
  ring

/-- `R_ex` is multi-affine. -/
theorem multiAffine_n2TripleEx : MultiAffine (evalP (n2TripleEx (K := K))) := by
  intro f i y
  fin_cases i <;> simp [evalP, n2TripleEx] <;> ring

/-- `R₂` is multi-affine. -/
theorem multiAffine_n2TripleEx₂ : MultiAffine (evalP (n2TripleEx₂ (K := K))) := by
  intro f i y
  fin_cases i <;> simp [evalP, n2TripleEx₂] <;> ring

/-- **Packet for `R_ex`**: in characteristic `0`, `(0, 0, 1, 2, 4, 1, 1, 1, 3, 3, 5)` is
eight-slope regular for `R_ex` with `top₁ = 2`, `top₂ = 26/5`. -/
theorem n2TripleEx_packet [CharZero K] :
    (⟨0, 0, 1, 2, 4, 1, 1, 1, 3, 3, 5⟩ : Initial K).EightSlopeRegular (evalP n2TripleEx) ∧
      (⟨0, 0, 1, 2, 4, 1, 1, 1, 3, 3, 5⟩ : Initial K).top₁ (evalP n2TripleEx) = 2 ∧
      (⟨0, 0, 1, 2, 4, 1, 1, 1, 3, 3, 5⟩ : Initial K).top₂ (evalP n2TripleEx) = 26 / 5 := by
  set v : Initial K := ⟨0, 0, 1, 2, 4, 1, 1, 1, 3, 3, 5⟩ with hv
  have x123 : v.x₁₂₃ (evalP n2TripleEx) = 3 := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hv, ex_solve]; norm_num
  have x124 : v.x₁₂₄ (evalP n2TripleEx) = 5 := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hv, ex_solve]; norm_num
  have x134 : v.x₁₃₄ (evalP n2TripleEx) = 6 := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hv, ex_solve]; norm_num
  have x234 : v.x₂₃₄ (evalP n2TripleEx) = 6 := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hv, ex_solve]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, x123, x124, x134, x234]
    simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, hv, ex_slope]
    norm_num
  · simp only [Initial.top₁, Initial.faceUpper₁, x123, x124, x134]
    simp only [hv, ex_solve]
    norm_num
  · simp only [Initial.top₂, Initial.faceUpper₂, x123, x124, x234]
    simp only [hv, ex_solve]
    norm_num

/-- **Packet for `R₂`**: in characteristic `0`, `(0, 0, 1, 3, 2, 1, 2, 0, 4, 0, 0)` is
eight-slope regular for `R₂` with `top₁ = -1/4`, `top₂ = -3/4`. -/
theorem n2TripleEx₂_packet [CharZero K] :
    (⟨0, 0, 1, 3, 2, 1, 2, 0, 4, 0, 0⟩ : Initial K).EightSlopeRegular (evalP n2TripleEx₂) ∧
      (⟨0, 0, 1, 3, 2, 1, 2, 0, 4, 0, 0⟩ : Initial K).top₁ (evalP n2TripleEx₂) = -1 / 4 ∧
      (⟨0, 0, 1, 3, 2, 1, 2, 0, 4, 0, 0⟩ : Initial K).top₂ (evalP n2TripleEx₂) = -3 / 4 := by
  set v : Initial K := ⟨0, 0, 1, 3, 2, 1, 2, 0, 4, 0, 0⟩ with hv
  have x123 : v.x₁₂₃ (evalP n2TripleEx₂) = 1 / 3 := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hv, ex₂_solve]; norm_num
  have x124 : v.x₁₂₄ (evalP n2TripleEx₂) = -1 := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hv, ex₂_solve]; norm_num
  have x134 : v.x₁₃₄ (evalP n2TripleEx₂) = -3 := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hv, ex₂_solve]; norm_num
  have x234 : v.x₂₃₄ (evalP n2TripleEx₂) = -2 := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hv, ex₂_solve]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, x123, x124, x134, x234]
    simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, hv, ex₂_slope]
    norm_num
  · simp only [Initial.top₁, Initial.faceUpper₁, x123, x124, x134]
    simp only [hv, ex₂_solve]
    norm_num
  · simp only [Initial.top₂, Initial.faceUpper₂, x123, x124, x234]
    simp only [hv, ex₂_solve]
    norm_num

/-- **`R_ex` fails generic agreement** over a field of characteristic `0`. -/
theorem not_genericAgree_n2TripleEx [CharZero K] :
    ¬ GenericAgree (evalP (n2TripleEx (K := K))) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hreg, t1, t2⟩ := n2TripleEx_packet (K := K)
  refine not_genericAgree_of_regular_disagree multiAffine_n2TripleEx _ hreg ?_
  rintro ⟨e, -, -⟩
  rw [t1, t2] at e
  norm_num at e

/-- **`R₂` fails generic agreement** over a field of characteristic `0`. -/
theorem not_genericAgree_n2TripleEx₂ [CharZero K] :
    ¬ GenericAgree (evalP (n2TripleEx₂ (K := K))) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hreg, t1, t2⟩ := n2TripleEx₂_packet (K := K)
  refine not_genericAgree_of_regular_disagree multiAffine_n2TripleEx₂ _ hreg ?_
  rintro ⟨e, -, -⟩
  rw [t1, t2] at e
  norm_num at e

end Examples

/-! ## Project-local Mathlib supplement — residual facts for the two examples -/

noncomputable section ExamplesResidual

variable {K : Type*} [Field K]

/-- A factor free of `X₇` of a multi-affine `R` whose constant part is `B₀ + (X₅ - X₄) X₁`
(`B₀`, `slopePoly R` free of `X₁`) is a unit, provided the slope is nonzero somewhere on
`X₄ = X₅`. -/
private theorem isUnit_of_slope_const [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h1 : (1 : Fin 8) ∉ (slopePoly R).vars) {B₀ : MvPolynomial (Fin 8) K}
    (hB₀ : (1 : Fin 8) ∉ B₀.vars) (hB : constPoly R = B₀ + (X 5 - X 4) * X 1)
    {x : Fin 8 → K} (hx : x 4 = x 5) (hAx : eval x (slopePoly R) ≠ 0)
    {P Q : MvPolynomial (Fin 8) K} (hPQ : R = P * Q) (hP7 : P.degreeOf 7 = 0) : IsUnit P := by
  have hP7' : (7 : Fin 8) ∉ P.vars := fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) hP7
  set S := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) Q -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q with hS
  set T := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q with hT
  have hA : slopePoly R = P * S := by
    rw [slopePoly, hPQ, map_mul, map_mul, aeval_update_seven_eq hP7', aeval_update_seven_eq hP7',
      hS]
    ring
  have hBT : constPoly R = P * T := by
    rw [constPoly, hPQ, map_mul, aeval_update_seven_eq hP7']
  have hA0 : slopePoly R ≠ 0 := fun h ↦ hAx (by rw [h, map_zero])
  have hP0 : P ≠ 0 := left_ne_zero_of_mul (hA ▸ hA0)
  have hS0 : S ≠ 0 := right_ne_zero_of_mul (hA ▸ hA0)
  have h54 : (X 5 - X 4 : MvPolynomial (Fin 8) K) ≠ 0 :=
    sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne (by decide))
  have n54 : (1 : Fin 8) ∉ (X 5 - X 4 : MvPolynomial (Fin 8) K).vars :=
    nmSub (nmX (by decide)) (nmX (by decide))
  have hc0 : constPoly R ≠ 0 := fun h ↦ by
    have := eq_of_add_mul_X_eq (k := (1 : Fin 8)) (q₀ := 0) (q₁ := 0) hB₀ n54 (by simp)
      (by simp) (by rw [← hB, h]; ring)
    exact h54 this.2
  have hT0 : T ≠ 0 := right_ne_zero_of_mul (hBT ▸ hc0)
  have hP1 : (1 : Fin 8) ∉ P.vars := by
    intro h
    have hd := degreeOf_mul_eq (n := 1) hP0 hS0
    rw [← hA, degreeOf_zero_of_nm h1] at hd
    exact (mem_vars_iff_degreeOf_ne_zero.mp h) (by omega)
  have hTd : ∀ v, T.degreeOf v ≤ (constPoly R).degreeOf v := fun v ↦ by
    rw [hBT, degreeOf_mul_eq hP0 hT0]; omega
  have hTm : PolyMA T := fun v ↦ (hTd v).trans (polyMA_constPoly hR v)
  have hc7 : (7 : Fin 8) ∉ (constPoly R).vars := by
    rw [constPoly_eq_split hR (t := 1) (by decide)]
    have := nmSplit (Q := R) (t := 1) (w := 7) (Or.inr (Or.inl rfl))
    exact nmAdd this.2.2.1 (nmMul this.2.2.2 (nmX (by decide)))
  have hT7 : (7 : Fin 8) ∉ T.vars := fun h ↦
    (mem_vars_iff_degreeOf_ne_zero.mp h) (Nat.le_zero.mp
      ((hTd 7).trans (degreeOf_zero_of_nm hc7).le))
  have eT := eq_splitB hTm hT7 (t := 1) (by decide)
  have nT := nmSplit (Q := T) (t := 1) (w := 1) (Or.inl rfl)
  have u := eq_of_add_mul_X_eq (k := (1 : Fin 8)) (p₀ := P * splitB₀ T 1)
    (p₁ := P * splitB₁ T 1) (nmMul hP1 nT.2.2.1) (nmMul hP1 nT.2.2.2) hB₀ n54
    (by rw [← hB, hBT]; linear_combination (-P) * eT)
  have hT1 : splitB₁ T 1 ≠ 0 := fun h ↦ h54 (by rw [← u.2, h, mul_zero])
  have htd := totalDegree_mul_of_isDomain hP0 hT1
  rw [u.2] at htd
  have hle : (X 5 - X 4 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_neg, totalDegree_X]
  rcases (by omega : P.totalDegree = 0 ∨ (splitB₁ T 1).totalDegree = 0) with h | h
  · rw [totalDegree_eq_zero_iff_eq_C] at h
    have hc : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [h, hc, C_0])
    rw [h]
    exact (Ne.isUnit hc).map C
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have ht : (splitB₁ T 1).coeff 0 ≠ 0 := fun hc ↦ hT1 (by rw [h, hc, C_0])
    have e1 := congrArg (MvPolynomial.eval x) u.2
    rw [h] at e1
    simp only [map_sub, map_mul, eval_X, eval_C, hx, sub_self] at e1
    have hPx : eval x P = 0 := (mul_eq_zero.mp e1).resolve_right ht
    exact hAx (by rw [hA, map_mul, hPx, zero_mul])

private theorem irreducible_of_slope_const [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (h7 : (7 : Fin 8) ∈ R.vars) (h1 : (1 : Fin 8) ∉ (slopePoly R).vars)
    {B₀ : MvPolynomial (Fin 8) K} (hB₀ : (1 : Fin 8) ∉ B₀.vars)
    (hB : constPoly R = B₀ + (X 5 - X 4) * X 1) {x : Fin 8 → K} (hx : x 4 = x 5)
    (hAx : eval x (slopePoly R) ≠ 0) : Irreducible R := by
  have hR0 : R ≠ 0 := fun h ↦ by simp [h] at h7
  have hdeg : R.degreeOf 7 ≤ 1 := hR 7
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a c hac ↦ ?_⟩
  · exact (mem_vars_iff_degreeOf_ne_zero.mp h7) (degreeOf_eq_zero_of_isUnit hu 7)
  · have ha : a ≠ 0 := left_ne_zero_of_mul (hac ▸ hR0)
    have hc : c ≠ 0 := right_ne_zero_of_mul (hac ▸ hR0)
    have hd := degreeOf_mul_eq (n := 7) ha hc
    rw [← hac] at hd
    rcases (by omega : a.degreeOf 7 = 0 ∨ c.degreeOf 7 = 0) with h | h
    · exact Or.inl (isUnit_of_slope_const hR h1 hB₀ hB hx hAx hac h)
    · exact Or.inr (isUnit_of_slope_const hR h1 hB₀ hB hx hAx (hac.trans (mul_comm a c)) h)

/-- `Δ(R) = 0` from equal solved values on the two coincidence faces (off a nonzero `g`) and
`D₆` vanishing on `X₄ = X₅`. -/
private theorem coinDet_eq_zero_of [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : MvPolynomial (Fin 11) K} (hg : g ≠ 0)
    (h : ∀ z : Fin 11 → K, eval z g ≠ 0 →
      slope (evalP R) (face (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 6)) ≠ 0 ∧
      slope (evalP R) (face (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 7)) ≠ 0 ∧
      solve (evalP R) (face (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 6)) =
        solve (evalP R) (face (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 7)))
    (hD : ∀ p : Fin 8 → K, p 4 = p 5 →
      eval p (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) = 0) :
    coinDet R = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ ?_
  obtain ⟨s0, s1, hw⟩ := h z hz
  have l0 : (initialOfCoords (coinPt₁₂ z)).lowerFace 0 =
      face (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 6) := by
    funext k
    fin_cases k <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords,
      coinPt₁₂]
  have l1 : (initialOfCoords (coinPt₁₂ z)).lowerFace 1 =
      face (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 7) := by
    funext k
    fin_cases k <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords,
      coinPt₁₂]
  rw [eval_coinDet hR z (by rw [l0]; exact s0) (by rw [l1]; exact s1), l0, l1, hw,
    hD _ (by simp), mul_zero]

private theorem ma_ex : PolyMA (n2TripleEx (K := K)) ∧
    (n2TripleEx (K := K)).vars ⊆ {1, 2, 3, 4, 5, 6, 7} := by
  have h1 := maMul (maSub (maX (K := K) 4) (maX 5)) (maSub (maSub (maX 7) (maX 1)) (maX 2))
    (by decide)
  have h2 := maMul (maMul (maSub (maX (K := K) 5) (maX 6)) (maX 4) (by decide))
    (maSub (maSub (maX 7) (maX 2)) (maX 3)) (by decide)
  obtain ⟨m, hv⟩ := maAdd h1 h2
  exact ⟨m, hv.trans (by decide)⟩

private theorem ma_ex₂ : PolyMA (n2TripleEx₂ (K := K)) ∧
    (n2TripleEx₂ (K := K)).vars ⊆ {1, 2, 3, 4, 5, 6, 7} := by
  have h1 := maMul (maSub (maX (K := K) 4) (maX 5)) (maAdd (maSub (maX 7) (maX 1)) (maX 2))
    (by decide)
  have h2 := maMul (maMul (maSub (maX (K := K) 5) (maX 6)) (maSub (maX 2) (maX 3)) (by decide))
    (maX 7) (by decide)
  obtain ⟨m, hv⟩ := maAdd h1 h2
  exact ⟨m, hv.trans (by decide)⟩

/-- **Full support of `R_ex`**: `vars n2TripleEx = {1, …, 7}` (any field). -/
theorem vars_n2TripleEx : (n2TripleEx (K := K)).vars = {1, 2, 3, 4, 5, 6, 7} := by
  classical
  refine Finset.Subset.antisymm ma_ex.2 fun i hi ↦ ?_
  by_contra h
  have key := fun (y : Fin 8 → K) (t : K) ↦ eval_update_of_notMem_vars h y t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2TripleEx, update] at this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2TripleEx, update] at this
  · have := key ![0, 0, 0, 0, 1, 1, 0, 0] 1
    simp [n2TripleEx, update] at this
  · have := key ![0, 0, 0, 0, 0, 0, 0, 1] 1
    simp [n2TripleEx, update] at this
  · have := key ![0, 0, 0, 0, 0, 0, 0, 1] 1
    simp [n2TripleEx, update] at this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 1] 1
    simp [n2TripleEx, update] at this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2TripleEx, update] at this

/-- **Full support of `R₂`**: `vars n2TripleEx₂ = {1, …, 7}` (any field). -/
theorem vars_n2TripleEx₂ : (n2TripleEx₂ (K := K)).vars = {1, 2, 3, 4, 5, 6, 7} := by
  classical
  refine Finset.Subset.antisymm ma_ex₂.2 fun i hi ↦ ?_
  by_contra h
  have key := fun (y : Fin 8 → K) (t : K) ↦ eval_update_of_notMem_vars h y t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2TripleEx₂, update] at this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2TripleEx₂, update] at this
  · have := key ![0, 0, 0, 0, 0, 1, 0, 1] 1
    simp [n2TripleEx₂, update] at this
  · have := key ![0, 0, 0, 0, 0, 0, 0, 1] 1
    simp [n2TripleEx₂, update] at this
  · have := key ![0, 0, 0, 0, 0, 0, 0, 1] 1
    simp [n2TripleEx₂, update] at this
  · have := key ![0, 0, 1, 0, 0, 0, 0, 1] 1
    simp [n2TripleEx₂, update] at this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2TripleEx₂, update] at this

/-- **`R_ex` is irreducible** over a field of characteristic `0`. -/
theorem irreducible_n2TripleEx [CharZero K] : Irreducible (n2TripleEx (K := K)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hs : slopePoly (n2TripleEx (K := K)) = (X 4 - X 5) + (X 5 - X 6) * X 4 := by
    simp [slopePoly, n2TripleEx, update_of_ne]
    ring
  have hc : constPoly (n2TripleEx (K := K)) =
      (-((X 4 - X 5) * X 2) - (X 5 - X 6) * X 4 * (X 2 + X 3)) + (X 5 - X 4) * X 1 := by
    simp [constPoly, n2TripleEx, update_of_ne]
    ring
  refine irreducible_of_slope_const ma_ex.1 (by rw [vars_n2TripleEx]; decide) ?_ ?_ hc
    (x := ![0, 0, 0, 0, 1, 1, 0, 0]) rfl ?_
  · rw [hs]
    exact nmAdd (nmSub (nmX (by decide)) (nmX (by decide)))
      (nmMul (nmSub (nmX (by decide)) (nmX (by decide))) (nmX (by decide)))
  · exact nmSub (nmNeg (nmMul (nmSub (nmX (by decide)) (nmX (by decide))) (nmX (by decide))))
      (nmMul (nmMul (nmSub (nmX (by decide)) (nmX (by decide))) (nmX (by decide)))
        (nmAdd (nmX (by decide)) (nmX (by decide))))
  · rw [hs]
    simp

/-- **`R₂` is irreducible** over a field of characteristic `0`. -/
theorem irreducible_n2TripleEx₂ [CharZero K] : Irreducible (n2TripleEx₂ (K := K)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hs : slopePoly (n2TripleEx₂ (K := K)) = (X 4 - X 5) + (X 5 - X 6) * (X 2 - X 3) := by
    simp [slopePoly, n2TripleEx₂, update_of_ne]
    ring
  have hc : constPoly (n2TripleEx₂ (K := K)) = (X 4 - X 5) * X 2 + (X 5 - X 4) * X 1 := by
    simp [constPoly, n2TripleEx₂, update_of_ne]
    ring
  refine irreducible_of_slope_const ma_ex₂.1 (by rw [vars_n2TripleEx₂]; decide) ?_ ?_ hc
    (x := ![0, 0, 1, 0, 1, 1, 0, 0]) rfl ?_
  · rw [hs]
    exact nmAdd (nmSub (nmX (by decide)) (nmX (by decide)))
      (nmMul (nmSub (nmX (by decide)) (nmX (by decide)))
        (nmSub (nmX (by decide)) (nmX (by decide))))
  · exact nmMul (nmSub (nmX (by decide)) (nmX (by decide))) (nmX (by decide))
  · rw [hs]
    simp

private theorem rho_ex :
    rename (Symmetry.gen 2) (n2TripleEx (K := K)) =
      (X 6 - X 5) * (X 7 - X 3 - X 2) + (X 5 - X 4) * X 6 * (X 7 - X 2 - X 1) := by
  have g1 : (Symmetry.gen 2) 1 = 3 := rfl
  have g2 : (Symmetry.gen 2) 2 = 2 := rfl
  have g3 : (Symmetry.gen 2) 3 = 1 := rfl
  have g4 : (Symmetry.gen 2) 4 = 6 := rfl
  have g5 : (Symmetry.gen 2) 5 = 5 := rfl
  have g6 : (Symmetry.gen 2) 6 = 4 := rfl
  have g7 : (Symmetry.gen 2) 7 = 7 := rfl
  simp only [n2TripleEx, map_sub, map_add, map_mul, rename_X, g1, g2, g3, g4, g5, g6, g7]

private theorem rho_ex₂ :
    rename (Symmetry.gen 2) (n2TripleEx₂ (K := K)) =
      (X 6 - X 5) * (X 7 - X 3 + X 2) + (X 5 - X 4) * (X 2 - X 1) * X 7 := by
  have g1 : (Symmetry.gen 2) 1 = 3 := rfl
  have g2 : (Symmetry.gen 2) 2 = 2 := rfl
  have g3 : (Symmetry.gen 2) 3 = 1 := rfl
  have g4 : (Symmetry.gen 2) 4 = 6 := rfl
  have g5 : (Symmetry.gen 2) 5 = 5 := rfl
  have g6 : (Symmetry.gen 2) 6 = 4 := rfl
  have g7 : (Symmetry.gen 2) 7 = 7 := rfl
  simp only [n2TripleEx₂, map_sub, map_add, map_mul, rename_X, g1, g2, g3, g4, g5, g6, g7]

private theorem ma_exρ : PolyMA ((X 6 - X 5) * (X 7 - X 3 - X 2) +
    (X 5 - X 4) * X 6 * (X 7 - X 2 - X 1) : MvPolynomial (Fin 8) K) := by
  have h1 := maMul (maSub (maX (K := K) 6) (maX 5)) (maSub (maSub (maX 7) (maX 3)) (maX 2))
    (by decide)
  have h2 := maMul (maMul (maSub (maX (K := K) 5) (maX 4)) (maX 6) (by decide))
    (maSub (maSub (maX 7) (maX 2)) (maX 1)) (by decide)
  exact (maAdd h1 h2).1

private theorem ma_ex₂ρ : PolyMA ((X 6 - X 5) * (X 7 - X 3 + X 2) +
    (X 5 - X 4) * (X 2 - X 1) * X 7 : MvPolynomial (Fin 8) K) := by
  have h1 := maMul (maSub (maX (K := K) 6) (maX 5)) (maAdd (maSub (maX 7) (maX 3)) (maX 2))
    (by decide)
  have h2 := maMul (maMul (maSub (maX (K := K) 5) (maX 4)) (maSub (maX 2) (maX 1)) (by decide))
    (maX 7) (by decide)
  exact (maAdd h1 h2).1

private theorem hX11 {i j : Fin 11} (h : i ≠ j) : (X i - X j : MvPolynomial (Fin 11) K) ≠ 0 :=
  sub_ne_zero.mpr ((X_injective (σ := Fin 11) (R := K)).ne h)

/-- **Residual conditions for `R_ex`** over a field of characteristic `0`: `diag₄₅ D₁ = 0`,
`diag₅₆ D₃ = 0`, `Δ(R_ex) = 0` and `Δ(ρ R_ex) = 0`. -/
theorem residual_n2TripleEx [CharZero K] :
    diag₄₅ (splitA₀ (n2TripleEx (K := K)) 1 * splitB₁ n2TripleEx 1 -
        splitA₁ n2TripleEx 1 * splitB₀ n2TripleEx 1) = 0 ∧
      diag₅₆ (splitA₀ (n2TripleEx (K := K)) 3 * splitB₁ n2TripleEx 3 -
        splitA₁ n2TripleEx 3 * splitB₀ n2TripleEx 3) = 0 ∧
      coinDet (n2TripleEx (K := K)) = 0 ∧
      coinDet (rename (Symmetry.gen 2) (n2TripleEx (K := K))) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hR := ma_ex (K := K).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply MvPolynomial.funext
    intro f
    rw [map_zero, eval_diag₄₅, eval_splitDet_eq hR (by decide)]
    simp [slope, evalP, n2TripleEx, update]
  · apply MvPolynomial.funext
    intro f
    rw [map_zero, eval_diag₅₆, eval_splitDet_eq hR (by decide)]
    simp [slope, evalP, n2TripleEx, update]
  · refine coinDet_eq_zero_of hR (g := (X 5 - X 6) * (X 5 - X 7))
      (mul_ne_zero (hX11 (by decide)) (hX11 (by decide))) (fun z hz ↦ ?_) (fun p hp ↦ ?_)
    · simp only [map_mul, map_sub, eval_X] at hz
      have h56 : z 5 - z 6 ≠ 0 := left_ne_zero_of_mul hz
      have h57 : z 5 - z 7 ≠ 0 := right_ne_zero_of_mul hz
      simp only [ex_slope, ex_solve, sub_self, zero_mul, add_zero]
      refine ⟨h56, h57, ?_⟩
      field_simp
    · rw [eval_splitDet_eq hR (by decide)]
      simp [slope, evalP, n2TripleEx, update, hp]
      ring
  · rw [rho_ex]
    refine coinDet_eq_zero_of ma_exρ (g := (X 6 - X 5) * X 6 * ((X 7 - X 5) * X 7))
      (mul_ne_zero (mul_ne_zero (hX11 (by decide)) (X_ne_zero _))
        (mul_ne_zero (hX11 (by decide)) (X_ne_zero _))) (fun z hz ↦ ?_) (fun p hp ↦ ?_)
    · simp only [map_mul, map_sub, eval_X] at hz
      have h1 : (z 6 - z 5) * z 6 ≠ 0 := left_ne_zero_of_mul hz
      have h2 : (z 7 - z 5) * z 7 ≠ 0 := right_ne_zero_of_mul hz
      have sl : ∀ a b c d e f : K, slope (evalP ((X 6 - X 5) * (X 7 - X 3 - X 2) +
          (X 5 - X 4) * X 6 * (X 7 - X 2 - X 1))) (face a b c d e f f) = (f - e) * f := by
        intro a b c d e f
        simp [slope, evalP, face]
        ring
      have so : ∀ a b c d e f : K, (f - e) * f ≠ 0 → solve (evalP ((X 6 - X 5) *
          (X 7 - X 3 - X 2) + (X 5 - X 4) * X 6 * (X 7 - X 2 - X 1))) (face a b c d e f f) =
          b + c := by
        intro a b c d e f h
        rw [solve, sl, div_eq_iff h]
        simp [evalP, face]
        ring
      exact ⟨by rw [sl]; exact h1, by rw [sl]; exact h2,
        by rw [so _ _ _ _ _ _ h1, so _ _ _ _ _ _ h2]⟩
    · rw [eval_splitDet_eq ma_exρ (by decide)]
      simp [slope, evalP, update, hp]
      ring

/-- **Residual conditions for `R₂`** over a field of characteristic `0`: `diag₄₅ D₁ = 0`,
`diag₅₆ D₃ = 0`, `Δ(R₂) = 0` and `Δ(ρ R₂) = 0`. -/
theorem residual_n2TripleEx₂ [CharZero K] :
    diag₄₅ (splitA₀ (n2TripleEx₂ (K := K)) 1 * splitB₁ n2TripleEx₂ 1 -
        splitA₁ n2TripleEx₂ 1 * splitB₀ n2TripleEx₂ 1) = 0 ∧
      diag₅₆ (splitA₀ (n2TripleEx₂ (K := K)) 3 * splitB₁ n2TripleEx₂ 3 -
        splitA₁ n2TripleEx₂ 3 * splitB₀ n2TripleEx₂ 3) = 0 ∧
      coinDet (n2TripleEx₂ (K := K)) = 0 ∧
      coinDet (rename (Symmetry.gen 2) (n2TripleEx₂ (K := K))) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hR := ma_ex₂ (K := K).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply MvPolynomial.funext
    intro f
    rw [map_zero, eval_diag₄₅, eval_splitDet_eq hR (by decide)]
    simp [slope, evalP, n2TripleEx₂, update]
  · apply MvPolynomial.funext
    intro f
    rw [map_zero, eval_diag₅₆, eval_splitDet_eq hR (by decide)]
    simp [slope, evalP, n2TripleEx₂, update]
  · refine coinDet_eq_zero_of hR (g := (X 5 - X 6) * (X 5 - X 7))
      (mul_ne_zero (hX11 (by decide)) (hX11 (by decide))) (fun z hz ↦ ?_) (fun p hp ↦ ?_)
    · simp only [map_mul, map_sub, eval_X] at hz
      have h56 : z 5 - z 6 ≠ 0 := left_ne_zero_of_mul hz
      have h57 : z 5 - z 7 ≠ 0 := right_ne_zero_of_mul hz
      simp only [ex₂_slope, ex₂_solve, sub_self, zero_mul, add_zero]
      refine ⟨h56, h57, ?_⟩
      field_simp
    · rw [eval_splitDet_eq hR (by decide)]
      simp [slope, evalP, n2TripleEx₂, update, hp]
  · rw [rho_ex₂]
    refine coinDet_eq_zero_of ma_ex₂ρ
      (g := (X 6 - X 5) * (X 2 - X 1) * ((X 7 - X 5) * (X 2 - X 1)))
      (mul_ne_zero (mul_ne_zero (hX11 (by decide)) (hX11 (by decide)))
        (mul_ne_zero (hX11 (by decide)) (hX11 (by decide)))) (fun z hz ↦ ?_) (fun p hp ↦ ?_)
    · simp only [map_mul, map_sub, eval_X] at hz
      have h1 : (z 6 - z 5) * (z 2 - z 1) ≠ 0 := left_ne_zero_of_mul hz
      have h2 : (z 7 - z 5) * (z 2 - z 1) ≠ 0 := right_ne_zero_of_mul hz
      have sl : ∀ a b c d e f : K, slope (evalP ((X 6 - X 5) * (X 7 - X 3 + X 2) +
          (X 5 - X 4) * (X 2 - X 1) * X 7)) (face a b c d e f f) = (f - e) * (c - b) := by
        intro a b c d e f
        simp [slope, evalP, face]
      have so : ∀ a b c d e f : K, solve (evalP ((X 6 - X 5) * (X 7 - X 3 + X 2) +
          (X 5 - X 4) * (X 2 - X 1) * X 7)) (face a b c d e f f) = 0 := by
        intro a b c d e f
        rw [solve, sl]
        simp [evalP, face]
      exact ⟨by rw [sl]; exact h1, by rw [sl]; exact h2, by rw [so, so]⟩
    · rw [eval_splitDet_eq ma_ex₂ρ (by decide)]
      simp [slope, evalP, update, hp]
      ring

end ExamplesResidual

end IntegrableSystems.CubeType
