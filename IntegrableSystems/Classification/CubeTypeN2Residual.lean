module

public import IntegrableSystems.Classification.CubeTypeN2Coincide

/-!
# N2 support `{1, …, 7}`: the exact residual and top slopes in slot 2

Blueprint chapter `Classification_CubeTypeN2Residual`.

* `not_genericAgree_vars_full_of_coinDet`: for the support `{1, …, 7}` the coincidence argument
  leaves exactly the residual `Δ(R) = 0`, `Δ(ρ R) = 0`.
* `coeffs_eq_zero_of_quadratic`, `eq_of_add_mul_X_eq`: coefficients in one variable.
* `eq_splitB`, `eq_mul_of_diag₄₅_eq_zero`, `eq_mul_of_diag₅₆_eq_zero`: diagonal kernels of
  multi-affine polynomials free of `X₇`.
* `ddForm`, `eq_ddForm_of_diag`: the normal form `A X₇ - (H + X₁(X₄-X₅)U + X₃(X₅-X₆)V)` of the
  doubly degenerate residual when the top slope involves at most `X₂`.
* `coinDet_ddForm_ne_zero`: `Δ ≠ 0` on that normal form (`A, U, V ≠ 0`).
* `not_genericAgree_vars_full_of_slope_vars_subset_two`: the exclusion for top slope in `X₂`.

Scope: exclusion over infinite fields for irreducible multi-affine `R` with support
`{1, …, 7}` and top slope in `X₂` only; every other top slope stays open. Not an N2
classification, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — the exact residual -/

noncomputable section Residual

variable {K : Type*} [Field K]

/-- **The exact residual for the support `{1, …, 7}`**: over an infinite field, an irreducible
multi-affine `R` with `vars R = {1, …, 7}` and `Δ(R) ≠ 0` or `Δ(rename ρ R) ≠ 0`
(`ρ = Symmetry.gen 2`) has no generic agreement. The residual `Δ(R) = Δ(ρ R) = 0` stays open.
Not an N2 classification, not O2, not BHCC. -/
theorem not_genericAgree_vars_full_of_coinDet [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
    (h : coinDet R ≠ 0 ∨ coinDet (rename (Symmetry.gen 2) R) ≠ 0) :
    ¬ GenericAgree (evalP R) := by
  have h0 : (0 : Fin 8) ∉ R.vars := by rw [hvars]; decide
  rcases h with h | h
  · exact not_genericAgree_of_coinDet hirr hR h0 (by rw [hvars]; decide) h
  intro hG
  set ρ : Fin 8 → Fin 8 := ⇑(Symmetry.gen 2) with hρ
  have hρρ : ∀ j, ρ (ρ j) = j := Symmetry.genFun_genFun 2
  have hρi : Injective ρ := (Symmetry.gen 2).injective
  set R' := rename ρ R with hR'_def
  have hdeg : ∀ j, R'.degreeOf (ρ j) = R.degreeOf j := fun j ↦ degreeOf_rename_of_injective hρi j
  have hmem : ∀ j, j ∈ R.vars → ρ j ∈ R'.vars := fun j hj ↦
    mem_vars_iff_degreeOf_ne_zero.mpr (by rw [hdeg]; exact mem_vars_iff_degreeOf_ne_zero.mp hj)
  have hirr' : Irreducible R' :=
    (MulEquiv.irreducible_iff (renameEquiv K (Symmetry.gen 2)).toMulEquiv).mpr hirr
  have hR' : PolyMA R' := fun v ↦ by rw [← hρρ v, hdeg]; exact hR _
  have h0' : (0 : Fin 8) ∉ R'.vars := by
    intro hv
    obtain ⟨i, hi, hi0⟩ := mem_vars_rename ρ R hv
    have : i = 0 := by rw [← hρρ i, hi0]; rfl
    exact h0 (this ▸ hi)
  have hev : evalP R' = fun f ↦ evalP R (f ∘ Symmetry.gen 2) := by
    funext f
    rw [evalP, hR'_def, eval_rename]
    rfl
  have h' : GenericAgree (evalP R') := by
    rw [hev]
    exact (genericAgree_comp_gen_two_iff (evalP R)).mpr hG
  exact not_genericAgree_of_coinDet hirr' hR' h0' (hmem 3 (by rw [hvars]; decide)) h h'

end Residual

/-! ## Project-local Mathlib supplement — coefficients in one variable -/

section Quad

variable {K : Type*} [Field K]

/-- A scalar quadratic vanishing everywhere on an infinite field has zero coefficients. -/
theorem coeffs_eq_zero_of_forall_quadratic [Infinite K] {c₀ c₁ c₂ : K}
    (h : ∀ t : K, c₀ + c₁ * t + c₂ * t ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h0 : c₀ = 0 := by simpa using h 0
  have h1 : c₁ + c₂ = 0 := by simpa [h0] using h 1
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have ht' := h t
  have e : c₂ * (t * (t - 1)) = 0 := by linear_combination ht' - t * h1 - h0
  have hc₂ : c₂ = 0 := by
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · rcases mul_eq_zero.mp e with e | e
      · exact absurd e ht.1
      · exact absurd (sub_eq_zero.mp e) ht.2
  exact ⟨h0, by linear_combination h1 - hc₂, hc₂⟩

/-- Evaluation ignores an update at a variable not occurring in the polynomial. -/
theorem eval_update_of_notMem_vars {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {k : σ}
    (hk : k ∉ P.vars) (y : σ → K) (t : K) : eval (update y k t) P = eval y P := by
  refine MvPolynomial.eval₂_congr (p := P) (f := RingHom.id K) _ _ fun {i} {c} hi hc ↦ ?_
  have : i ≠ k := by
    rintro rfl
    exact hk ((mem_vars_iff_mem_support _).mpr ⟨c, mem_support_iff.mpr hc, hi⟩)
  exact update_of_ne this _ _

/-- **Coefficients in one variable**: over an infinite field, if `c₀ + c₁ X_k + c₂ X_k² = 0`
with `c₀, c₁, c₂` free of `X_k`, then `c₀ = c₁ = c₂ = 0`. Project-local (pointwise, via
`MvPolynomial.funext`). -/
theorem coeffs_eq_zero_of_quadratic [Infinite K] {σ : Type*} {k : σ}
    {c₀ c₁ c₂ : MvPolynomial σ K} (h₀ : k ∉ c₀.vars) (h₁ : k ∉ c₁.vars) (h₂ : k ∉ c₂.vars)
    (h : c₀ + c₁ * X k + c₂ * X k ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  classical
  have key : ∀ y : σ → K, eval y c₀ = 0 ∧ eval y c₁ = 0 ∧ eval y c₂ = 0 := by
    intro y
    refine coeffs_eq_zero_of_forall_quadratic fun t ↦ ?_
    have := congrArg (MvPolynomial.eval (update y k t)) h
    simp only [map_add, map_mul, map_pow, eval_X, update_self, map_zero,
      eval_update_of_notMem_vars h₀, eval_update_of_notMem_vars h₁,
      eval_update_of_notMem_vars h₂] at this
    exact this
  refine ⟨?_, ?_, ?_⟩ <;> apply MvPolynomial.funext <;> intro y <;> simp [key y]

/-- **Uniqueness of a linear expansion** in one variable (the linear case of
`coeffs_eq_zero_of_quadratic`). -/
theorem eq_of_add_mul_X_eq [Infinite K] {σ : Type*} {k : σ} {p₀ p₁ q₀ q₁ : MvPolynomial σ K}
    (hp₀ : k ∉ p₀.vars) (hp₁ : k ∉ p₁.vars) (hq₀ : k ∉ q₀.vars) (hq₁ : k ∉ q₁.vars)
    (h : p₀ + p₁ * X k = q₀ + q₁ * X k) : p₀ = q₀ ∧ p₁ = q₁ := by
  classical
  have hs : ∀ a b : MvPolynomial σ K, k ∉ a.vars → k ∉ b.vars → k ∉ (a - b).vars := by
    intro a b ha hb hm
    rcases Finset.mem_union.mp (vars_sub_subset (p := a) (q := b) hm) with h' | h'
    · exact ha h'
    · exact hb h'
  have := coeffs_eq_zero_of_quadratic (c₂ := 0) (hs _ _ hp₀ hq₀) (hs _ _ hp₁ hq₁) (by simp)
    (by linear_combination h)
  exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2.1⟩

end Quad

/-! ## Project-local Mathlib supplement — diagonal kernels -/

noncomputable section DiagKernel

variable {K : Type*} [Field K]

private theorem notMem_splitB₀ {Q : MvPolynomial (Fin 8) K} {t w : Fin 8}
    (hw : w = t ∨ w = 7 ∨ w ∉ Q.vars) : w ∉ (splitB₀ Q t).vars := fun h ↦ by
  have := (vars_split_subset (R := Q) (t := t)).2.2.1 h
  simp only [Finset.mem_erase] at this
  rcases hw with rfl | rfl | hw
  · exact this.2.1 rfl
  · exact this.1 rfl
  · exact hw this.2.2

private theorem notMem_splitB₁ {Q : MvPolynomial (Fin 8) K} {t w : Fin 8}
    (hw : w = t ∨ w = 7 ∨ w ∉ Q.vars) : w ∉ (splitB₁ Q t).vars := fun h ↦ by
  have := (vars_split_subset (R := Q) (t := t)).2.2.2 h
  simp only [Finset.mem_erase] at this
  rcases hw with rfl | rfl | hw
  · exact this.2.1 rfl
  · exact this.1 rfl
  · exact hw this.2.2

/-- **One-variable split of a polynomial free of `X₇`**: `P = B₀ + B₁ X_t` with the split
coefficients of `Support` (the `X₇`-part vanishes). Project-local. -/
theorem eq_splitB [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h7 : (7 : Fin 8) ∉ P.vars) {t : Fin 8} (ht : t ≠ 7) :
    P = splitB₀ P t + splitB₁ P t * X t := by
  have hs : slopePoly P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_slopePoly, slope, evalP, evalP, eval_update_of_notMem_vars h7,
      eval_update_of_notMem_vars h7, sub_self, map_zero]
  have e := eq_split hP ht
  rw [← slopePoly_eq_split hP ht, hs, zero_mul, zero_add] at e
  exact e

/-- `diag₄₅` fixes a polynomial free of `X₅`. -/
theorem diag₄₅_of_notMem [Infinite K] {Q : MvPolynomial (Fin 8) K} (h : (5 : Fin 8) ∉ Q.vars) :
    diag₄₅ Q = Q := by
  apply MvPolynomial.funext
  intro x
  rw [eval_diag₄₅, eval_update_of_notMem_vars h]

/-- `diag₅₆` fixes a polynomial free of `X₆`. -/
theorem diag₅₆_of_notMem [Infinite K] {Q : MvPolynomial (Fin 8) K} (h : (6 : Fin 8) ∉ Q.vars) :
    diag₅₆ Q = Q := by
  apply MvPolynomial.funext
  intro x
  rw [eval_diag₅₆, eval_update_of_notMem_vars h]

/-- **Diagonal kernel `(4,5)`**: a multi-affine `P` free of `X₇` with `diag₄₅ P = 0` is
`(X₅ - X₄) ∂₅P`, and `∂₅P = splitB₁ P 5` is free of `X₄`. -/
theorem eq_mul_of_diag₄₅_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h7 : (7 : Fin 8) ∉ P.vars) (hd : diag₄₅ P = 0) :
    P = (X 5 - X 4) * splitB₁ P 5 ∧ (4 : Fin 8) ∉ (splitB₁ P 5).vars := by
  have e := eq_splitB hP h7 (t := 5) (by decide)
  have hd' : splitB₀ P 5 + splitB₁ P 5 * X 4 = 0 := by
    have := congrArg diag₄₅ e
    rw [hd, map_add, map_mul, diag₄₅_of_notMem (notMem_splitB₀ (Or.inl rfl)),
      diag₄₅_of_notMem (notMem_splitB₁ (Or.inl rfl))] at this
    rw [this]
    simp [diag₄₅]
  refine ⟨by linear_combination e + hd', ?_⟩
  have hP0 := eq_splitB (polyMA_splitB₀ P 5) (notMem_splitB₀ (Or.inr (Or.inl rfl))) (t := 4)
    (by decide)
  have hP1 := eq_splitB (polyMA_splitB₁ P 5) (notMem_splitB₁ (Or.inr (Or.inl rfl))) (t := 4)
    (by decide)
  have q := coeffs_eq_zero_of_quadratic (k := (4 : Fin 8))
    (c₀ := splitB₀ (splitB₀ P 5) 4)
    (c₁ := splitB₁ (splitB₀ P 5) 4 + splitB₀ (splitB₁ P 5) 4)
    (c₂ := splitB₁ (splitB₁ P 5) 4) (notMem_splitB₀ (Or.inl rfl))
    (fun hm ↦ by
      rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h' | h'
      · exact notMem_splitB₁ (Or.inl rfl) h'
      · exact notMem_splitB₀ (Or.inl rfl) h')
    (notMem_splitB₁ (Or.inl rfl))
    (by rw [hP0, hP1] at hd'; linear_combination hd')
  rw [hP1, q.2.2, zero_mul, add_zero]
  exact notMem_splitB₀ (Or.inl rfl)

/-- **Diagonal kernel `(5,6)`**: a multi-affine `P` free of `X₇` with `diag₅₆ P = 0` is
`(X₆ - X₅) ∂₆P`, and `∂₆P = splitB₁ P 6` is free of `X₅`. -/
theorem eq_mul_of_diag₅₆_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h7 : (7 : Fin 8) ∉ P.vars) (hd : diag₅₆ P = 0) :
    P = (X 6 - X 5) * splitB₁ P 6 ∧ (5 : Fin 8) ∉ (splitB₁ P 6).vars := by
  have e := eq_splitB hP h7 (t := 6) (by decide)
  have hd' : splitB₀ P 6 + splitB₁ P 6 * X 5 = 0 := by
    have := congrArg diag₅₆ e
    rw [hd, map_add, map_mul, diag₅₆_of_notMem (notMem_splitB₀ (Or.inl rfl)),
      diag₅₆_of_notMem (notMem_splitB₁ (Or.inl rfl))] at this
    rw [this]
    simp [diag₅₆]
  refine ⟨by linear_combination e + hd', ?_⟩
  have hP0 := eq_splitB (polyMA_splitB₀ P 6) (notMem_splitB₀ (Or.inr (Or.inl rfl))) (t := 5)
    (by decide)
  have hP1 := eq_splitB (polyMA_splitB₁ P 6) (notMem_splitB₁ (Or.inr (Or.inl rfl))) (t := 5)
    (by decide)
  have q := coeffs_eq_zero_of_quadratic (k := (5 : Fin 8))
    (c₀ := splitB₀ (splitB₀ P 6) 5)
    (c₁ := splitB₁ (splitB₀ P 6) 5 + splitB₀ (splitB₁ P 6) 5)
    (c₂ := splitB₁ (splitB₁ P 6) 5) (notMem_splitB₀ (Or.inl rfl))
    (fun hm ↦ by
      rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h' | h'
      · exact notMem_splitB₁ (Or.inl rfl) h'
      · exact notMem_splitB₀ (Or.inl rfl) h')
    (notMem_splitB₁ (Or.inl rfl))
    (by rw [hP0, hP1] at hd'; linear_combination hd')
  rw [hP1, q.2.2, zero_mul, add_zero]
  exact notMem_splitB₀ (Or.inl rfl)

end DiagKernel

/-! ## Project-local Mathlib supplement — the normal form for a top slope in slot 2 -/

noncomputable section NormalForm

variable {K : Type*} [Field K]

/-- The **doubly degenerate form** `A X₇ - (H + X₁ (X₄ - X₅) U + X₃ (X₅ - X₆) V)`. -/
def ddForm (A H U V : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  A * X 7 - (H + X 1 * (X 4 - X 5) * U + X 3 * (X 5 - X 6) * V)

private theorem notMem_add {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p + q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMem_sub {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p - q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMem_mul {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMem_X {σ : Type*} {k j : σ} (h : k ≠ j) : k ∉ (X j : MvPolynomial σ K).vars := by
  classical
  rw [vars_X]
  simpa using h

private theorem mem_splitB₀ {Q : MvPolynomial (Fin 8) K} {t v : Fin 8}
    (h : v ∈ (splitB₀ Q t).vars) : v ≠ t ∧ v ≠ 7 ∧ v ∈ Q.vars := by
  have := (vars_split_subset (R := Q) (t := t)).2.2.1 h
  simp only [Finset.mem_erase] at this
  exact ⟨this.2.1, this.1, this.2.2⟩

private theorem mem_splitB₁ {Q : MvPolynomial (Fin 8) K} {t v : Fin 8}
    (h : v ∈ (splitB₁ Q t).vars) : v ≠ t ∧ v ≠ 7 ∧ v ∈ Q.vars := by
  have := (vars_split_subset (R := Q) (t := t)).2.2.2 h
  simp only [Finset.mem_erase] at this
  exact ⟨this.2.1, this.1, this.2.2⟩

/-- With a top slope free of `X_t`, the slope parts of the split at `t` are `A₀ = slopePoly R`,
`A₁ = 0` (so `D_t = slopePoly R · B₁`). -/
theorem splitA_eq_of_slope [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {t : Fin 8} (ht : t ≠ 7) (hA : t ∉ (slopePoly R).vars) :
    splitA₀ R t = slopePoly R ∧ splitA₁ R t = 0 := by
  obtain ⟨h1, h2, -, -⟩ := vars_split_subset (R := R) (t := t)
  have n1 : t ∉ (splitA₀ R t).vars := fun h ↦ by simpa using h1 h
  have n2 : t ∉ (splitA₁ R t).vars := fun h ↦ by simpa using h2 h
  exact eq_of_add_mul_X_eq (q₁ := 0) n1 n2 hA (by simp)
    (by rw [← slopePoly_eq_split hR ht]; ring)

/-- A multi-affine `R` is `slopePoly R · X₇ + constPoly R`. -/
theorem eq_slopePoly_constPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    R = slopePoly R * X 7 + constPoly R := by
  have e := eq_split hR (t := 0) (by decide)
  rwa [← slopePoly_eq_split hR (by decide), ← constPoly_eq_split hR (by decide)] at e

/-- **Normal form for a top slope in slot 2**: over an infinite field, a multi-affine `R` with
`0 ∉ vars R`, top slope `A = slopePoly R ≠ 0` in `X₂` only, `diag₄₅ D₁ = 0` and `diag₅₆ D₃ = 0`
is `ddForm A H U V` with multi-affine `H, U, V`, `vars H ⊆ {2,4,5,6}`, `vars U ⊆ {2,6}`,
`vars V ⊆ {2,4}`. -/
theorem eq_ddForm_of_diag [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h0 : (0 : Fin 8) ∉ R.vars) (hA : (slopePoly R).vars ⊆ {2}) (hA0 : slopePoly R ≠ 0)
    (h1 : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0)
    (h3 : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0) :
    ∃ H U V : MvPolynomial (Fin 8) K, PolyMA H ∧ PolyMA U ∧ PolyMA V ∧
      H.vars ⊆ {2, 4, 5, 6} ∧ U.vars ⊆ {2, 6} ∧ V.vars ⊆ {2, 4} ∧
      R = ddForm (slopePoly R) H U V := by
  have nA : ∀ v : Fin 8, v ≠ 2 → v ∉ (slopePoly R).vars := fun v hv h ↦ hv (by simpa using hA h)
  obtain ⟨a01, a11⟩ := splitA_eq_of_slope hR (t := 1) (by decide) (nA 1 (by decide))
  obtain ⟨a03, a13⟩ := splitA_eq_of_slope hR (t := 3) (by decide) (nA 3 (by decide))
  set P1 := splitB₁ R 1 with hP1
  set P3 := splitB₁ R 3 with hP3
  set P0 := splitB₀ R 1 with hP0
  have hd1 : diag₄₅ P1 = 0 := by
    rw [a01, a11, zero_mul, sub_zero, map_mul, diag₄₅_of_notMem (nA 5 (by decide))] at h1
    exact (mul_eq_zero.mp h1).resolve_left hA0
  have hd3 : diag₅₆ P3 = 0 := by
    rw [a03, a13, zero_mul, sub_zero, map_mul, diag₅₆_of_notMem (nA 6 (by decide))] at h3
    exact (mul_eq_zero.mp h3).resolve_left hA0
  have m1 : PolyMA P1 := polyMA_splitB₁ R 1
  have m3 : PolyMA P3 := polyMA_splitB₁ R 3
  have n71 : (7 : Fin 8) ∉ P1.vars := notMem_splitB₁ (Or.inr (Or.inl rfl))
  have n73 : (7 : Fin 8) ∉ P3.vars := notMem_splitB₁ (Or.inr (Or.inl rfl))
  obtain ⟨k1, k1'⟩ := eq_mul_of_diag₄₅_eq_zero m1 n71 hd1
  obtain ⟨k3, k3'⟩ := eq_mul_of_diag₅₆_eq_zero m3 n73 hd3
  set e1 := splitB₁ P1 5 with he1
  set g := splitB₁ P3 6 with hg
  set a := splitB₀ P0 3 with ha
  set b := splitB₁ P0 3 with hb
  set c := splitB₀ P1 3 with hc
  set d := splitB₁ P1 3 with hd
  set f0 := splitB₀ e1 3 with hf0
  set f1 := splitB₁ e1 3 with hf1
  set g0 := splitB₀ g 1 with hg0
  set g1 := splitB₁ g 1 with hg1
  have eP0 : P0 = a + b * X 3 :=
    eq_splitB (polyMA_splitB₀ R 1) (notMem_splitB₀ (Or.inr (Or.inl rfl))) (by decide)
  have eP1 : P1 = c + d * X 3 := eq_splitB m1 n71 (by decide)
  have ee1 : e1 = f0 + f1 * X 3 :=
    eq_splitB (polyMA_splitB₁ P1 5) (notMem_splitB₁ (Or.inr (Or.inl rfl))) (by decide)
  have eg : g = g0 + g1 * X 1 :=
    eq_splitB (polyMA_splitB₁ P3 6) (notMem_splitB₁ (Or.inr (Or.inl rfl))) (by decide)
  have c1 : constPoly R = P0 + P1 * X 1 := constPoly_eq_split hR (by decide)
  have c3 : constPoly R = splitB₀ R 3 + P3 * X 3 := constPoly_eq_split hR (by decide)
  -- free-of facts
  have x3 : ∀ j : Fin 8, j ≠ 3 → (3 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMem_X (Ne.symm hj)
  have na : (3 : Fin 8) ∉ a.vars := notMem_splitB₀ (Or.inl rfl)
  have nb : (3 : Fin 8) ∉ b.vars := notMem_splitB₁ (Or.inl rfl)
  have nc : (3 : Fin 8) ∉ c.vars := notMem_splitB₀ (Or.inl rfl)
  have nd : (3 : Fin 8) ∉ d.vars := notMem_splitB₁ (Or.inl rfl)
  have u3 := eq_of_add_mul_X_eq (k := (3 : Fin 8)) (p₀ := a + c * X 1) (p₁ := b + d * X 1)
    (q₀ := splitB₀ R 3) (q₁ := P3) (notMem_add na (notMem_mul nc (x3 1 (by decide))))
    (notMem_add nb (notMem_mul nd (x3 1 (by decide)))) (notMem_splitB₀ (Or.inl rfl))
    (notMem_splitB₁ (Or.inl rfl)) (by rw [← c3, c1, eP0, eP1]; ring)
  have nX54 : (3 : Fin 8) ∉ (X 5 - X 4 : MvPolynomial (Fin 8) K).vars :=
    notMem_sub (x3 5 (by decide)) (x3 4 (by decide))
  have u1 := eq_of_add_mul_X_eq (k := (3 : Fin 8)) (p₀ := (X 5 - X 4) * f0)
    (p₁ := (X 5 - X 4) * f1) (q₀ := c) (q₁ := d)
    (notMem_mul nX54 (notMem_splitB₀ (Or.inl rfl))) (notMem_mul nX54 (notMem_splitB₁ (Or.inl rfl)))
    nc nd (by rw [← eP1, k1, ee1]; ring)
  have x1 : ∀ j : Fin 8, j ≠ 1 → (1 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMem_X (Ne.symm hj)
  have nX65 : (1 : Fin 8) ∉ (X 6 - X 5 : MvPolynomial (Fin 8) K).vars :=
    notMem_sub (x1 6 (by decide)) (x1 5 (by decide))
  have nb1 : (1 : Fin 8) ∉ b.vars := notMem_splitB₁ (Or.inr (Or.inr fun h ↦
    (mem_splitB₀ h).1 rfl))
  have nd1 : (1 : Fin 8) ∉ d.vars := notMem_splitB₁ (Or.inr (Or.inr fun h ↦
    (mem_splitB₁ h).1 rfl))
  have u3' := eq_of_add_mul_X_eq (k := (1 : Fin 8)) (p₀ := (X 6 - X 5) * g0)
    (p₁ := (X 6 - X 5) * g1) (q₀ := b) (q₁ := d)
    (notMem_mul nX65 (notMem_splitB₀ (Or.inl rfl))) (notMem_mul nX65 (notMem_splitB₁ (Or.inl rfl)))
    nb1 nd1 (by rw [u3.2, k3, eg]; ring)
  -- no `X₁ X₃` term
  have x5 : ∀ j : Fin 8, j ≠ 5 → (5 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMem_X (Ne.symm hj)
  have nf1 : (5 : Fin 8) ∉ f1.vars := notMem_splitB₁ (Or.inr (Or.inr fun h ↦
    (mem_splitB₁ h).1 rfl))
  have ng1 : (5 : Fin 8) ∉ g1.vars := notMem_splitB₁ (Or.inr (Or.inr k3'))
  have u5 := eq_of_add_mul_X_eq (k := (5 : Fin 8)) (p₀ := -(X 4 * f1)) (p₁ := f1)
    (q₀ := X 6 * g1) (q₁ := -g1) (fun h ↦ by
      rw [vars_neg] at h; exact notMem_mul (x5 4 (by decide)) nf1 h) nf1
    (notMem_mul (x5 6 (by decide)) ng1) (fun h ↦ by rw [vars_neg] at h; exact ng1 h)
    (by linear_combination u1.2 - u3'.2)
  have hg10 : g1 = 0 := by
    have e : (X 4 - X 6 : MvPolynomial (Fin 8) K) * g1 = 0 := by
      linear_combination u5.1 + X 4 * u5.2
    refine (mul_eq_zero.mp e).resolve_left ?_
    exact sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne (by decide))
  have hd0 : d = 0 := by rw [← u3'.2, hg10, mul_zero]
  -- assembly
  refine ⟨-a, f0, g0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [degreeOf_neg]; exact polyMA_splitB₀ P0 3 v
  · exact polyMA_splitB₀ e1 3
  · exact polyMA_splitB₀ g 1
  · intro v hv
    rw [vars_neg] at hv
    obtain ⟨v3, v7, hv⟩ := mem_splitB₀ hv
    obtain ⟨v1, -, hv⟩ := mem_splitB₀ hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 7 →
      w ∈ ({2, 4, 5, 6} : Finset (Fin 8))) v v0 v1 v3 v7
  · intro v hv
    obtain ⟨v3, v7, hv⟩ := mem_splitB₀ hv
    have v4 : v ≠ 4 := fun h ↦ k1' (h ▸ hv)
    obtain ⟨v5, -, hv⟩ := mem_splitB₁ hv
    obtain ⟨v1, -, hv⟩ := mem_splitB₁ hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 4 → w ≠ 5 → w ≠ 7 →
      w ∈ ({2, 6} : Finset (Fin 8))) v v0 v1 v3 v4 v5 v7
  · intro v hv
    obtain ⟨v1, v7, hv⟩ := mem_splitB₀ hv
    have v5 : v ≠ 5 := fun h ↦ k3' (h ▸ hv)
    obtain ⟨v6, -, hv⟩ := mem_splitB₁ hv
    obtain ⟨v3, -, hv⟩ := mem_splitB₁ hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 5 → w ≠ 6 → w ≠ 7 →
      w ∈ ({2, 4} : Finset (Fin 8))) v v0 v1 v3 v5 v6 v7
  · conv_lhs => rw [eq_slopePoly_constPoly hR, c1, eP0, eP1, hd0, ← u1.1, ← u3'.1]
    rw [ddForm]
    ring

end NormalForm

/-! ## Project-local Mathlib supplement — the coincidence determinant of the normal form -/

noncomputable section CoinNF

variable {K : Type*} [Field K]

/-- The scalar core of `coinDet_ddForm_ne_zero` (Steps 1–4 of the chapter at fixed `b, e`):
the cleared bracket `E(a, d, g)` vanishing for all `a, d, g` forces `v₀ = v₁ = 0`. Here
`U(b, g) = c + u₁(b) g`, `μ = U(b, e)`, and `u₁(e)` is `u1e`. -/
private theorem dd_core [Infinite K] {α c u1b q00 q10 q01 q11 u1e v0 v1 e : K}
    (n1 : K → K) (n2 : K → K → K) (hα : α ≠ 0) (hμ : c + u1b * e ≠ 0) (hu : u1b ≠ 0 ∨ u1e = 0)
    (h : ∀ a d g : K,
      q00 * α ^ 2 + q10 * α * (n1 d + a * ((d - e) * (c + u1b * e))) +
        q01 * α * (n2 d g + a * ((d - g) * (c + u1b * g))) +
        q11 * (n1 d + a * ((d - e) * (c + u1b * e))) * (n2 d g + a * ((d - g) * (c + u1b * g))) +
        d * u1e * α * ((n1 d + a * ((d - e) * (c + u1b * e))) -
          (n2 d g + a * ((d - g) * (c + u1b * g)))) -
        g * (v0 * α ^ 2 + v1 * α * (n1 d + a * ((d - e) * (c + u1b * e)))) = 0) :
    v0 = 0 ∧ v1 = 0 := by
  set μ := c + u1b * e with hμdef
  -- coefficients in `a`
  have ha : ∀ d g : K,
      q00 * α ^ 2 + q10 * α * n1 d + q01 * α * n2 d g + q11 * n1 d * n2 d g +
          d * u1e * α * (n1 d - n2 d g) - g * (v0 * α ^ 2 + v1 * α * n1 d) = 0 ∧
        q10 * α * ((d - e) * μ) + q01 * α * ((d - g) * (c + u1b * g)) +
            q11 * (n1 d * ((d - g) * (c + u1b * g)) + n2 d g * ((d - e) * μ)) +
            d * u1e * α * ((d - e) * μ - (d - g) * (c + u1b * g)) - g * v1 * α * ((d - e) * μ) = 0 ∧
        q11 * ((d - e) * μ) * ((d - g) * (c + u1b * g)) = 0 := fun d g ↦
    coeffs_eq_zero_of_forall_quadratic fun a ↦ by linear_combination h a d g
  -- Step 1
  have h11 : q11 = 0 := by
    have := (ha (e + 1) e).2.2
    have e' : q11 * μ ^ 2 = 0 := by rw [← hμdef] at this; linear_combination this
    exact (mul_eq_zero.mp e').resolve_right (pow_ne_zero 2 hμ)
  -- Step 2: `Φ = 0`
  have hΦ : ∀ d g : K, q10 * ((d - e) * μ) + q01 * ((d - g) * (c + u1b * g)) +
      d * u1e * ((d - e) * μ - (d - g) * (c + u1b * g)) - g * v1 * ((d - e) * μ) = 0 := by
    intro d g
    have := (ha d g).2.1
    rw [h11] at this
    have e' : α * (q10 * ((d - e) * μ) + q01 * ((d - g) * (c + u1b * g)) +
      d * u1e * ((d - e) * μ - (d - g) * (c + u1b * g)) - g * v1 * ((d - e) * μ)) = 0 := by
      linear_combination this
    exact (mul_eq_zero.mp e').resolve_left hα
  have hg2 : ∀ d : K, u1b * (d * u1e - q01) = 0 := fun d ↦ by
    have := coeffs_eq_zero_of_forall_quadratic (c₀ := q10 * ((d - e) * μ) + q01 * d * c +
        d * u1e * ((d - e) * μ - d * c))
      (c₁ := q01 * (d * u1b - c) - d * u1e * (d * u1b - c) - v1 * ((d - e) * μ))
      (c₂ := -q01 * u1b + d * u1e * u1b) fun g ↦ by linear_combination hΦ d g
    linear_combination this.2.2
  have h01 : u1e = 0 ∧ q01 = 0 := by
    rcases hu with hu | hu
    · have := coeffs_eq_zero_of_forall_quadratic (c₀ := -q01) (c₁ := u1e) (c₂ := 0)
        fun d ↦ by
          have := (mul_eq_zero.mp (hg2 d)).resolve_left hu
          linear_combination this
      exact ⟨this.2.1, by linear_combination -this.1⟩
    · refine ⟨hu, ?_⟩
      have := coeffs_eq_zero_of_forall_quadratic (c₀ := q01 * e * c) (c₁ := q01 * (e * u1b - c))
        (c₂ := -q01 * u1b) fun g ↦ by
          have := hΦ e g
          rw [hu] at this
          linear_combination this
      have e' : q01 * μ = 0 := by
        rw [hμdef]; linear_combination -this.2.1 - 2 * e * this.2.2
      exact (mul_eq_zero.mp e').resolve_right hμ
  obtain ⟨hu1e, h01⟩ := h01
  have h10 : q10 = 0 ∧ v1 = 0 := by
    have := coeffs_eq_zero_of_forall_quadratic (c₀ := q10 * μ) (c₁ := -v1 * μ) (c₂ := 0)
      fun g ↦ by
        have := hΦ (e + 1) g
        rw [hu1e, h01] at this
        linear_combination this
    exact ⟨(mul_eq_zero.mp this.1).resolve_right hμ,
      neg_eq_zero.mp ((mul_eq_zero.mp this.2.1).resolve_right hμ)⟩
  -- Step 3
  refine ⟨?_, h10.2⟩
  have := coeffs_eq_zero_of_forall_quadratic (c₀ := q00 * α ^ 2) (c₁ := -v0 * α ^ 2) (c₂ := 0)
    fun g ↦ by
      have := (ha 0 g).1
      rw [h11, h01, hu1e, h10.1, h10.2] at this
      linear_combination this
  exact neg_eq_zero.mp ((mul_eq_zero.mp this.2.1).resolve_right (pow_ne_zero 2 hα))

/-- The point with entries `x₂, x₄, x₅, x₆` at positions `2, 4, 5, 6` and `0` elsewhere. -/
private def pt (x2 x4 x5 x6 : K) : Fin 8 → K := ![0, 0, x2, 0, x4, x5, x6, 0]

private theorem eval_congr_of_subset {P : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)}
    (hP : P.vars ⊆ S) {f g : Fin 8 → K} (h : ∀ v ∈ S, f v = g v) : eval f P = eval g P :=
  evalP_congr_vars (P := P) fun v hv ↦ h v (hP hv)

/-- Evaluation of the doubly degenerate form through the reduced values of `A, H, U, V`. -/
private theorem evalP_ddForm {A H U V : MvPolynomial (Fin 8) K} (hA : A.vars ⊆ {2})
    (hH : H.vars ⊆ {2, 4, 5, 6}) (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4}) (f : Fin 8 → K) :
    evalP (ddForm A H U V) f =
      eval (pt (f 2) 0 0 0) A * f 7 -
        (eval (pt (f 2) (f 4) (f 5) (f 6)) H + f 1 * (f 4 - f 5) * eval (pt (f 2) 0 0 (f 6)) U +
          f 3 * (f 5 - f 6) * eval (pt (f 2) (f 4) 0 0) V) := by
  rw [evalP, ddForm]
  simp only [map_sub, map_add, map_mul, eval_X]
  rw [eval_congr_of_subset hA (g := pt (f 2) 0 0 0) (by simp [pt]),
    eval_congr_of_subset hH (g := pt (f 2) (f 4) (f 5) (f 6)) (by simp [pt]),
    eval_congr_of_subset hU (g := pt (f 2) 0 0 (f 6)) (by simp [pt]),
    eval_congr_of_subset hV (g := pt (f 2) (f 4) 0 0) (by simp [pt])]

private theorem ma_X (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem ma_mul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  have z : ∀ {W : MvPolynomial (Fin 8) K}, v ∉ W.vars → W.degreeOf v = 0 := fun h ↦ by
    by_contra h0
    exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  by_cases hv : v ∈ S
  · rw [z fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [z fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem ma_add {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T :=
  ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

private theorem ma_sub {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P - Q) ∧ (P - Q).vars ⊆ S ∪ T := by
  rw [sub_eq_add_neg]
  exact ma_add hP ⟨fun v ↦ by rw [degreeOf_neg]; exact hQ.1 v, by rw [vars_neg]; exact hQ.2⟩

/-- The doubly degenerate form of multi-affine pieces with the intended supports is
multi-affine. -/
theorem polyMA_ddForm {A H U V : MvPolynomial (Fin 8) K} (hAm : PolyMA A) (hHm : PolyMA H)
    (hUm : PolyMA U) (hVm : PolyMA V) (hA : A.vars ⊆ {2}) (hH : H.vars ⊆ {2, 4, 5, 6})
    (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4}) : PolyMA (ddForm A H U V) := by
  have h1 := ma_mul (ma_mul (ma_X 1) (ma_sub (ma_X 4) (ma_X 5)) (by decide)) ⟨hUm, hU⟩
    (by decide)
  have h3 := ma_mul (ma_mul (ma_X 3) (ma_sub (ma_X 5) (ma_X 6)) (by decide)) ⟨hVm, hV⟩
    (by decide)
  exact (ma_sub (ma_mul ⟨hAm, hA⟩ (ma_X 7) (by decide)) (ma_add (ma_add ⟨hHm, hH⟩ h1) h3)).1

/-- The coordinates `(x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, …) = (0, a, b, 0, 0, d, e, g, 0, 0, 0)`. -/
private def zpt (a b d e g : K) : Fin 11 → K := ![0, a, b, 0, 0, d, e, g, 0, 0, 0]

private theorem slope_ddForm {A H U V : MvPolynomial (Fin 8) K} (hA : A.vars ⊆ {2})
    (hH : H.vars ⊆ {2, 4, 5, 6}) (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4}) (f : Fin 8 → K) :
    slope (evalP (ddForm A H U V)) f = eval (pt (f 2) 0 0 0) A := by
  rw [slope, evalP_ddForm hA hH hU hV, evalP_ddForm hA hH hU hV]
  simp only [update_self, ne_eq, show (2 : Fin 8) ≠ 7 by decide, not_false_eq_true,
    update_of_ne, show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
    show (6 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide,
    show (3 : Fin 8) ≠ 7 by decide]
  ring

private theorem lower_zero_ddForm {A H U V : MvPolynomial (Fin 8) K} (hA : A.vars ⊆ {2})
    (hH : H.vars ⊆ {2, 4, 5, 6}) (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4}) (a b d e g : K) :
    slope (evalP (ddForm A H U V)) ((initialOfCoords (coinPt₁₂ (zpt a b d e g))).lowerFace 0) =
        eval (pt b 0 0 0) A ∧
      evalP (ddForm A H U V)
          (update ((initialOfCoords (coinPt₁₂ (zpt a b d e g))).lowerFace 0) 7 0) =
        -(eval (pt b d e e) H + a * (d - e) * eval (pt b 0 0 e) U) := by
  rw [slope_ddForm hA hH hU hV, evalP_ddForm hA hH hU hV]
  simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords, coinPt₁₂, zpt]

private theorem lower_one_ddForm {A H U V : MvPolynomial (Fin 8) K} (hA : A.vars ⊆ {2})
    (hH : H.vars ⊆ {2, 4, 5, 6}) (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4}) (a b d e g : K) :
    slope (evalP (ddForm A H U V)) ((initialOfCoords (coinPt₁₂ (zpt a b d e g))).lowerFace 1) =
        eval (pt b 0 0 0) A ∧
      evalP (ddForm A H U V)
          (update ((initialOfCoords (coinPt₁₂ (zpt a b d e g))).lowerFace 1) 7 0) =
        -(eval (pt b d g g) H + a * (d - g) * eval (pt b 0 0 g) U) := by
  rw [slope_ddForm hA hH hU hV, evalP_ddForm hA hH hU hV]
  simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords, coinPt₁₂, zpt]

private theorem splitDet_six_ddForm {A H U V : MvPolynomial (Fin 8) K} (hAm : PolyMA A)
    (hHm : PolyMA H) (hUm : PolyMA U) (hVm : PolyMA V) (hA : A.vars ⊆ {2})
    (hH : H.vars ⊆ {2, 4, 5, 6}) (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4})
    (a d e g w₁ w₂ : K) :
    eval ![a, d, e, g, w₁, w₂, 0, 0]
        (splitA₀ (ddForm A H U V) 6 * splitB₁ (ddForm A H U V) 6 -
          splitA₁ (ddForm A H U V) 6 * splitB₀ (ddForm A H U V) 6) =
      -(eval (pt e 0 0 0) A) * (eval (pt e w₁ w₂ 1) H - eval (pt e w₁ w₂ 0) H +
        d * (w₁ - w₂) * (eval (pt e 0 0 1) U - eval (pt e 0 0 0) U) -
          g * eval (pt e w₁ 0 0) V) := by
  rw [eval_splitDet_eq (polyMA_ddForm hAm hHm hUm hVm hA hH hU hV) (t := 6) (by decide),
    slope_ddForm hA hH hU hV, slope_ddForm hA hH hU hV, evalP_ddForm hA hH hU hV,
    evalP_ddForm hA hH hU hV]
  simp
  ring

private theorem pt_upd4 (x2 x4 x5 x6 y : K) : update (pt x2 x4 x5 x6) 4 y = pt x2 y x5 x6 := by
  funext i; fin_cases i <;> rfl

private theorem pt_upd5 (x2 x4 x5 x6 y : K) : update (pt x2 x4 x5 x6) 5 y = pt x2 x4 y x6 := by
  funext i; fin_cases i <;> rfl

private theorem pt_upd6 (x2 x4 x5 x6 y : K) : update (pt x2 x4 x5 x6) 6 y = pt x2 x4 x5 y := by
  funext i; fin_cases i <;> rfl

private theorem aff4 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (x2 y x5 x6 : K) :
    eval (pt x2 y x5 x6) P =
      eval (pt x2 0 x5 x6) P + y * (eval (pt x2 1 x5 x6) P - eval (pt x2 0 x5 x6) P) := by
  have := multiAffine_evalP hP (pt x2 0 x5 x6) 4 y
  simpa only [evalP, pt_upd4] using this

private theorem aff5 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (x2 x4 y x6 : K) :
    eval (pt x2 x4 y x6) P =
      eval (pt x2 x4 0 x6) P + y * (eval (pt x2 x4 1 x6) P - eval (pt x2 x4 0 x6) P) := by
  have := multiAffine_evalP hP (pt x2 x4 0 x6) 5 y
  simpa only [evalP, pt_upd5] using this

private theorem aff6 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (x2 x4 x5 y : K) :
    eval (pt x2 x4 x5 y) P =
      eval (pt x2 x4 x5 0) P + y * (eval (pt x2 x4 x5 1) P - eval (pt x2 x4 x5 0) P) := by
  have := multiAffine_evalP hP (pt x2 x4 x5 0) 6 y
  simpa only [evalP, pt_upd6] using this

private theorem eval_update_X_C (x : Fin 8 → K) (k : Fin 8) (c : K) :
    (fun i ↦ eval x (update (X : Fin 8 → MvPolynomial (Fin 8) K) k (C c) i)) = update x k c := by
  funext i
  by_cases hi : i = k
  · subst hi; simp
  · simp [update_of_ne hi]

/-- **The coincidence determinant of the normal form is nonzero**: over an infinite field, for
multi-affine `A, H, U, V` with `vars A ⊆ {2}`, `vars H ⊆ {2,4,5,6}`, `vars U ⊆ {2,6}`,
`vars V ⊆ {2,4}` and `A, U, V ≠ 0`, `Δ(ddForm A H U V) ≠ 0`. -/
theorem coinDet_ddForm_ne_zero [Infinite K] {A H U V : MvPolynomial (Fin 8) K}
    (hAm : PolyMA A) (hHm : PolyMA H) (hUm : PolyMA U) (hVm : PolyMA V) (hA : A.vars ⊆ {2})
    (hH : H.vars ⊆ {2, 4, 5, 6}) (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4}) (hA0 : A ≠ 0)
    (hU0 : U ≠ 0) (hV0 : V ≠ 0) : coinDet (ddForm A H U V) ≠ 0 := by
  classical
  intro hΔ
  have hR := polyMA_ddForm hAm hHm hUm hVm hA hH hU hV
  -- the generic point
  set u1P : MvPolynomial (Fin 8) K :=
    aeval (update X 6 (C 1)) U - aeval (update X 6 (C 0)) U with hu1P
  have hu1 : ∀ x : Fin 8 → K, eval x u1P = eval (update x 6 1) U - eval (update x 6 0) U := by
    intro x
    rw [hu1P, map_sub, eval_aeval_eq, eval_aeval_eq, eval_update_X_C, eval_update_X_C]
  set σ : Fin 8 → Fin 8 := ⇑(Equiv.swap (2 : Fin 8) 6) with hσ
  have hσi : Injective σ := (Equiv.swap (2 : Fin 8) 6).injective
  set W : MvPolynomial (Fin 8) K := if u1P = 0 then 1 else u1P with hW
  have hW0 : W ≠ 0 := by
    rw [hW]; split_ifs with h
    · exact one_ne_zero
    · exact h
  have hren : ∀ {P : MvPolynomial (Fin 8) K}, P ≠ 0 → rename σ P ≠ 0 := fun hP h0 ↦
    hP (rename_injective σ hσi (by rw [h0, map_zero]))
  have hG : A * rename σ A * U * rename σ V * W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA0 (hren hA0)) hU0) (hren hV0)) hW0
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr hG
  simp only [map_mul, eval_rename, ne_eq, mul_eq_zero, not_or] at hx
  obtain ⟨⟨⟨⟨hxA, hxA'⟩, hxU⟩, hxV⟩, hxW⟩ := hx
  have cA : ∀ f : Fin 8 → K, eval f A = eval (pt (f 2) 0 0 0) A := fun f ↦
    eval_congr_of_subset hA (by simp [pt])
  have cU : ∀ f : Fin 8 → K, eval f U = eval (pt (f 2) 0 0 (f 6)) U := fun f ↦
    eval_congr_of_subset hU (by simp [pt])
  have cV : ∀ f : Fin 8 → K, eval f V = eval (pt (f 2) (f 4) 0 0) V := fun f ↦
    eval_congr_of_subset hV (by simp [pt])
  have hα : eval (pt (x 2) 0 0 0) A ≠ 0 := by rwa [cA] at hxA
  have hαe : eval (pt (x 6) 0 0 0) A ≠ 0 := by
    rw [cA] at hxA'; simpa [hσ, Equiv.swap_apply_left] using hxA'
  have hμ' : eval (pt (x 2) 0 0 (x 6)) U ≠ 0 := by rwa [cU] at hxU
  have hVe : eval (pt (x 6) (x 4) 0 0) V ≠ 0 := by
    rw [cV] at hxV
    have h4 : (Equiv.swap (2 : Fin 8) 6) 4 = 4 := by decide
    simpa [hσ, Equiv.swap_apply_left, h4] using hxV
  have hUb : ∀ s : K, eval (pt (x 2) 0 0 s) U = eval (pt (x 2) 0 0 0) U +
      (eval (pt (x 2) 0 0 1) U - eval (pt (x 2) 0 0 0) U) * s := fun s ↦ by
    rw [aff6 hUm]; ring
  have hμ : eval (pt (x 2) 0 0 0) U +
      (eval (pt (x 2) 0 0 1) U - eval (pt (x 2) 0 0 0) U) * x 6 ≠ 0 := by
    rw [← hUb]; exact hμ'
  have hu : eval (pt (x 2) 0 0 1) U - eval (pt (x 2) 0 0 0) U ≠ 0 ∨
      eval (pt (x 6) 0 0 1) U - eval (pt (x 6) 0 0 0) U = 0 := by
    by_cases hz : u1P = 0
    · right
      have := hu1 (pt (x 6) 0 0 0)
      rw [hz, map_zero, pt_upd6, pt_upd6] at this
      exact this.symm
    · left
      simp only [hW, hz, ↓reduceIte] at hxW
      rw [hu1, cU (update x 6 1), cU (update x 6 0)] at hxW
      simpa using hxW
  have key := dd_core (e := x 6) (α := eval (pt (x 2) 0 0 0) A)
    (c := eval (pt (x 2) 0 0 0) U)
    (u1b := eval (pt (x 2) 0 0 1) U - eval (pt (x 2) 0 0 0) U)
    (u1e := eval (pt (x 6) 0 0 1) U - eval (pt (x 6) 0 0 0) U)
    (q00 := eval (pt (x 6) 0 0 1) H - eval (pt (x 6) 0 0 0) H)
    (q10 := (eval (pt (x 6) 1 0 1) H - eval (pt (x 6) 1 0 0) H) -
      (eval (pt (x 6) 0 0 1) H - eval (pt (x 6) 0 0 0) H))
    (q01 := (eval (pt (x 6) 0 1 1) H - eval (pt (x 6) 0 1 0) H) -
      (eval (pt (x 6) 0 0 1) H - eval (pt (x 6) 0 0 0) H))
    (q11 := (eval (pt (x 6) 1 1 1) H - eval (pt (x 6) 1 1 0) H) -
      (eval (pt (x 6) 1 0 1) H - eval (pt (x 6) 1 0 0) H) -
      (eval (pt (x 6) 0 1 1) H - eval (pt (x 6) 0 1 0) H) +
      (eval (pt (x 6) 0 0 1) H - eval (pt (x 6) 0 0 0) H))
    (v0 := eval (pt (x 6) 0 0 0) V)
    (v1 := eval (pt (x 6) 1 0 0) V - eval (pt (x 6) 0 0 0) V)
    (fun d ↦ eval (pt (x 2) d (x 6) (x 6)) H) (fun d g ↦ eval (pt (x 2) d g g) H) hα hμ hu
    (fun a d g ↦ by
      obtain ⟨s0, c0⟩ := lower_zero_ddForm hA hH hU hV a (x 2) d (x 6) g
      obtain ⟨s1, c1⟩ := lower_one_ddForm hA hH hU hV a (x 2) d (x 6) g
      have ev := eval_coinDet hR (zpt a (x 2) d (x 6) g) (by rw [s0]; exact hα)
        (by rw [s1]; exact hα)
      rw [hΔ, map_zero, s0, s1] at ev
      set w₁ := solve (evalP (ddForm A H U V))
        ((initialOfCoords (coinPt₁₂ (zpt a (x 2) d (x 6) g))).lowerFace 0) with hw₁
      set w₂ := solve (evalP (ddForm A H U V))
        ((initialOfCoords (coinPt₁₂ (zpt a (x 2) d (x 6) g))).lowerFace 1) with hw₂
      have e₁ : eval (pt (x 2) d (x 6) (x 6)) H + a * ((d - x 6) *
          (eval (pt (x 2) 0 0 0) U + (eval (pt (x 2) 0 0 1) U - eval (pt (x 2) 0 0 0) U) * x 6)) =
          eval (pt (x 2) 0 0 0) A * w₁ := by
        rw [← hUb, hw₁, solve, c0, s0]
        field_simp
      have e₂ : eval (pt (x 2) d g g) H + a * ((d - g) *
          (eval (pt (x 2) 0 0 0) U + (eval (pt (x 2) 0 0 1) U - eval (pt (x 2) 0 0 0) U) * g)) =
          eval (pt (x 2) 0 0 0) A * w₂ := by
        rw [← hUb, hw₂, solve, c1, s1]
        field_simp
      have hp : (![zpt a (x 2) d (x 6) g 1, zpt a (x 2) d (x 6) g 5, zpt a (x 2) d (x 6) g 6,
          zpt a (x 2) d (x 6) g 7, w₁, w₂, 0, 0] : Fin 8 → K) = ![a, d, x 6, g, w₁, w₂, 0, 0] :=
        rfl
      rw [hp, splitDet_six_ddForm hAm hHm hUm hVm hA hH hU hV] at ev
      have hF : eval (pt (x 6) w₁ w₂ 1) H - eval (pt (x 6) w₁ w₂ 0) H +
          d * (w₁ - w₂) * (eval (pt (x 6) 0 0 1) U - eval (pt (x 6) 0 0 0) U) -
            g * eval (pt (x 6) w₁ 0 0) V = 0 := by
        rcases mul_eq_zero.mp ev.symm with h | h
        · exact absurd h (pow_ne_zero 2 (mul_ne_zero hα hα))
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd (neg_eq_zero.mp h) hαe
          · exact h
      rw [aff4 hHm (x 6) w₁ w₂ 1, aff4 hHm (x 6) w₁ w₂ 0, aff5 hHm (x 6) 0 w₂ 1,
        aff5 hHm (x 6) 1 w₂ 1, aff5 hHm (x 6) 0 w₂ 0, aff5 hHm (x 6) 1 w₂ 0,
        aff4 hVm (x 6) w₁ 0 0] at hF
      rw [e₁, e₂]
      linear_combination (eval (pt (x 2) 0 0 0) A) ^ 2 * hF)
  apply hVe
  rw [aff4 hVm]
  linear_combination key.1 + x 4 * key.2

end CoinNF

/-! ## Project-local Mathlib supplement — the exclusion for top slopes in slot 2 -/

noncomputable section SlopeTwo

variable {K : Type*} [Field K]

/-- **Support `{1, …, 7}` with top slope in slot 2**: over an infinite field, an irreducible
multi-affine `R` with `vars R = {1, …, 7}` whose top slope `slopePoly R` involves at most `X₂`
has no generic agreement. Every other top slope stays open. Not an N2 classification, not O2,
not BHCC. -/
theorem not_genericAgree_vars_full_of_slope_vars_subset_two [Infinite K]
    {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7}) (hslope : (slopePoly R).vars ⊆ {2}) :
    ¬ GenericAgree (evalP R) := by
  intro hG
  have h7 := degreeOf_seven_of_genericAgree hR hG
  have h0 : (0 : Fin 8) ∉ R.vars := by rw [hvars]; decide
  have hd3 : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0 := by
    by_contra h
    exact not_genericAgree_vars_full_of_nondeg hirr hR hvars (Or.inl h) hG
  have hd1 : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0 := by
    by_contra h
    exact not_genericAgree_vars_full_of_nondeg hirr hR hvars (Or.inr h) hG
  have hA0 : slopePoly R ≠ 0 := by
    intro hz
    obtain ⟨a0, a1⟩ := splitA_eq_of_slope hR (t := 1) (by decide)
      (fun h ↦ by simpa using hslope h)
    apply splitDet_ne_zero hirr hR h7 (t := 1) (by decide) (by rw [hvars]; decide)
    rw [a0, a1, hz]
    ring
  obtain ⟨H, U, V, hHm, hUm, hVm, hH, hU, hV, hRe⟩ :=
    eq_ddForm_of_diag hR h0 hslope hA0 hd1 hd3
  have hAm := polyMA_slopePoly hR
  have h1 : (1 : Fin 8) ∈ R.vars := by rw [hvars]; decide
  have h3 : (3 : Fin 8) ∈ R.vars := by rw [hvars]; decide
  have hU0 : U ≠ 0 := by
    intro hz
    rw [hRe, ddForm, hz, mul_zero, add_zero] at h1
    have := (ma_sub (ma_mul ⟨hAm, hslope⟩ (ma_X 7) (by decide))
      (ma_add ⟨hHm, hH⟩ (ma_mul (ma_mul (ma_X 3) (ma_sub (ma_X 5) (ma_X 6)) (by decide))
        ⟨hVm, hV⟩ (by decide)))).2 h1
    revert this
    decide
  have hV0 : V ≠ 0 := by
    intro hz
    rw [hRe, ddForm, hz, mul_zero, add_zero] at h3
    have := (ma_sub (ma_mul ⟨hAm, hslope⟩ (ma_X 7) (by decide))
      (ma_add ⟨hHm, hH⟩ (ma_mul (ma_mul (ma_X 1) (ma_sub (ma_X 4) (ma_X 5)) (by decide))
        ⟨hUm, hU⟩ (by decide)))).2 h3
    revert this
    decide
  have hΔ := coinDet_ddForm_ne_zero hAm hHm hUm hVm hslope hH hU hV
    (fun h ↦ hA0 h) hU0 hV0
  rw [← hRe] at hΔ
  exact not_genericAgree_of_coinDet hirr hR h0 (by rw [hvars]; decide) hΔ hG

end SlopeTwo

end IntegrableSystems.CubeType
