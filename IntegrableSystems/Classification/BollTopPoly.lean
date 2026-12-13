module

public import IntegrableSystems.Classification.BollBiquadratics
public import IntegrableSystems.Classification.BollSystemClear

/-!
# S3.N2-CAC (ii): the top residual of a single quad as a polynomial in five variables

Blueprint chapter `Classification_BollTopPoly`.

Variables of `K[X₀, …, X₄]`: `X₀ = a`, `X₁ = b`, `X₂ = c`, `X₃ = e` (the datum) and `X₄ = t`
(the top). Datum polynomials are lifted along `Fin.castSucc : Fin 4 → Fin 5`.

* `topPoly`, `subBC`, `cdetBC`, `swapDetP`, `biquad03P`: the cleared top residual
  `C_A + X₄ S_A`, the substitution `b, c ↦ i, j`, the corner determinant in `b, c`, and the
  lifted swap determinant and diagonal biquadratic.
* `eval_subBC`, `eval_cdetBC`, `eval_topPoly`, `eval_swapDetP`, `eval_biquad03P`: evaluation.
* `cdetBC_topPoly`: Boll's Lemma 3.1 for the face `Ā` as an identity in the polynomial ring.
* `degreeOf_cacCA_le`, `degreeOf_cacSA_le`, `degreeOf_cacCB_three_le`, `degreeOf_cacSB_three_le`:
  degree bounds of the cleared numerators and slopes (multiaffine `q`).
* `degreeOf_rename_castSucc_four`, `degreeOf_rename_castSucc`, `degreeOf_swapDetP`,
  `degreeOf_biquad03P`: degrees after lifting.
* `subBC_of_free`, `subBC_left_of_free`, `subBC_right_of_free`, `cdetBC_mul_of_free`,
  `cdetBC_mul_eq_zero_left`, `cdetBC_mul_eq_zero_right`, `degreeOf_subBC_le`,
  `degreeOf_cdetBC_le`: algebra of the corner determinant.
* `eval_cacSA_ne_zero_of_regular`, `eval_cacCA_add_topA_mul`, `eval_topPoly_topA`: on a regular
  datum of `single q` the top `topA` is the root of `topPoly q`.

Scope: polynomial infrastructure for the single-quad Lemma-3.6 port; no nondegeneracy or
tetrahedron claim. Not a classification; N2-CAC (ii), N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — evaluation of substitutions -/

private theorem eval_aeval_gen {σ τ : Type*} (x : τ → K) (v : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) : eval x (aeval v P) = eval (fun i ↦ eval x (v i)) P := by
  rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact aeval_bind₁ _ _ _

/-! ## Five-variable forms -/

variable (q : MvPolynomial (Fin 4) K)

/-- The cleared top residual `C_A + X₄ S_A` of `Ā` in `K[X₀, …, X₄]`. Project-local. -/
def topPoly : MvPolynomial (Fin 5) K :=
  rename Fin.castSucc (cacCA q) + X 4 * rename Fin.castSucc (cacSA q)

/-- The substitution `X₁ ↦ i`, `X₂ ↦ j` of `K[X₀, …, X₄]`. Project-local. -/
def subBC (i j : K) : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K :=
  aeval ![X 0, C i, C j, X 3, X 4]

/-- The corner determinant of `P` in the variables `X₁, X₂`. Project-local. -/
def cdetBC (P : MvPolynomial (Fin 5) K) : MvPolynomial (Fin 5) K :=
  subBC 1 0 P * subBC 0 1 P - subBC 0 0 P * subBC 1 1 P

/-- The swap determinant lifted to `K[X₀, …, X₄]` (variables `X₀, X₃`). Project-local. -/
def swapDetP : MvPolynomial (Fin 5) K := rename Fin.castSucc (swapDetPoly q)

/-- The diagonal biquadratic of `q` in the variables `X₃, X₄`. Project-local. -/
def biquad03P : MvPolynomial (Fin 5) K :=
  aeval (![X 3, 1, 0, X 4] : Fin 4 → MvPolynomial (Fin 5) K) q *
      aeval (![X 3, 0, 1, X 4] : Fin 4 → MvPolynomial (Fin 5) K) q -
    aeval (![X 3, 0, 0, X 4] : Fin 4 → MvPolynomial (Fin 5) K) q *
      aeval (![X 3, 1, 1, X 4] : Fin 4 → MvPolynomial (Fin 5) K) q

/-! ## Evaluation -/

variable {q}

/-- Evaluation of the substitution `b, c ↦ i, j`. Project-local. -/
theorem eval_subBC (x : Fin 5 → K) (i j : K) (P : MvPolynomial (Fin 5) K) :
    eval x (subBC i j P) = eval ![x 0, i, j, x 3, x 4] P := by
  rw [subBC, eval_aeval_gen]
  congr 2
  funext k
  fin_cases k <;> simp

/-- Evaluation of the corner determinant. Project-local. -/
theorem eval_cdetBC (x : Fin 5 → K) (P : MvPolynomial (Fin 5) K) :
    eval x (cdetBC P) = cdet2 (fun b c ↦ eval ![x 0, b, c, x 3, x 4] P) := by
  simp only [cdetBC, map_sub, map_mul, eval_subBC, cdet2]

private theorem comp_castSucc {α : Type*} (x : Fin 5 → α) :
    x ∘ Fin.castSucc = ![x 0, x 1, x 2, x 3] := by
  funext k
  fin_cases k <;> rfl

/-- Evaluation of the top polynomial is the cleared top residual. Project-local. -/
theorem eval_topPoly (x : Fin 5 → K) :
    eval x (topPoly q) = cacTopA q (x 0) (x 1) (x 2) (x 3) (x 4) := by
  rw [topPoly, map_add, map_mul, eval_rename, eval_rename, eval_X, comp_castSucc, cacTopA]

/-- Evaluation of the lifted swap determinant. Project-local. -/
theorem eval_swapDetP (x : Fin 5 → K) : eval x (swapDetP q) = q4SwapDet q (x 0) (x 3) := by
  rw [swapDetP, eval_rename, eval_swapDetPoly]
  rfl

/-- Evaluation of the lifted diagonal biquadratic. Project-local. -/
theorem eval_biquad03P (x : Fin 5 → K) : eval x (biquad03P q) = q4Biquad03 q (x 3) (x 4) := by
  rw [biquad03P, map_sub, map_mul, map_mul, eval_aeval_gen, eval_aeval_gen, eval_aeval_gen,
    eval_aeval_gen, q4Biquad03]
  congr 3 <;> (congr 1; funext k; fin_cases k <;> simp)

/-! ## Boll's identity in the ring -/

/-- **Boll Lemma 3.1, face `Ā`, in `K[X₀, …, X₄]`**: for multiaffine `q` over an infinite
field, `cdetBC (topPoly q) = swapDetP q ^ 2 * biquad03P q`. Project-local. -/
theorem cdetBC_topPoly [Infinite K] (hq : ∀ j, q.degreeOf j ≤ 1) :
    cdetBC (topPoly q) = swapDetP q ^ 2 * biquad03P q := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_cdetBC, map_mul, map_pow, eval_swapDetP, eval_biquad03P]
  simp only [eval_topPoly]
  simpa using cacTopA_cdet2 hq (x 0) (x 3) (x 4)

/-! ## Project-local Mathlib supplement — degrees of substitutions -/

/-- Substitution bound: if every monomial `m` of `P` has `∑ₗ mₗ deg_i gₗ ≤ n`, then
`deg_i P(g) ≤ n`. -/
private theorem degreeOf_aeval_le {σ τ : Type*} [Fintype σ] (g : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (i : τ) (n : ℕ)
    (h : ∀ m ∈ P.support, ∑ l, m l * (g l).degreeOf i ≤ n) :
    (aeval g P).degreeOf i ≤ n := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_induction (p := fun p : MvPolynomial τ K ↦ p.degreeOf i ≤ n) _
    (fun a b ha hb ↦ (degreeOf_add_le i a b).trans (max_le ha hb))
    (by rw [degreeOf_zero]; exact Nat.zero_le _) ?_
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), algebraMap_eq]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  refine (degreeOf_prod_le _ _ _).trans ?_
  exact (Finset.sum_le_sum fun l _ ↦ degreeOf_pow_le _ _ _).trans (h m hm)

/-- Substitution bound for multiaffine `P`: `deg_i P(g) ≤ ∑ₗ deg_i gₗ`. -/
private theorem degreeOf_aeval_le_sum {σ τ : Type*} [Fintype σ] {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ 1) (g : σ → MvPolynomial τ K) (i : τ) :
    (aeval g P).degreeOf i ≤ ∑ l, (g l).degreeOf i :=
  degreeOf_aeval_le g P i _ fun m hm ↦ Finset.sum_le_sum fun l _ ↦ by
    calc m l * (g l).degreeOf i ≤ 1 * (g l).degreeOf i :=
          Nat.mul_le_mul_right _ ((monomial_le_degreeOf l hm).trans (hP l))
      _ = (g l).degreeOf i := one_mul _

private theorem degreeOf_cacB_le (hq : ∀ j, q.degreeOf j ≤ 1) (x y z : MvPolynomial (Fin 4) K)
    (i : Fin 4) : (cacB q x y z).degreeOf i ≤ x.degreeOf i + y.degreeOf i + z.degreeOf i := by
  rw [cacB]
  simpa [Fin.sum_univ_four, degreeOf_zero] using degreeOf_aeval_le_sum hq ![x, y, z, 0] i

private theorem degreeOf_cacP_le (hq : ∀ j, q.degreeOf j ≤ 1) (x y z : MvPolynomial (Fin 4) K)
    (i : Fin 4) : (cacP q x y z).degreeOf i ≤ x.degreeOf i + y.degreeOf i + z.degreeOf i := by
  rw [cacP]
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · simpa [Fin.sum_univ_four, degreeOf_one] using degreeOf_aeval_le_sum hq ![x, y, z, 1] i
  · simpa [Fin.sum_univ_four, degreeOf_zero] using degreeOf_aeval_le_sum hq ![x, y, z, 0] i

private theorem degreeOf_cacClear_le (hq : ∀ j, q.degreeOf j ≤ 1)
    {F : MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K →
      MvPolynomial (Fin 4) K} (hF : F = cacB q ∨ F = cacP q) (y j k l m i : Fin 4) :
    (cacClear F y (cacN q 0 j k) (cacD q 0 j k) (cacN q 0 l m) (cacD q 0 l m)).degreeOf i ≤
      (X y : MvPolynomial (Fin 4) K).degreeOf i +
        ((X 0 : MvPolynomial (Fin 4) K).degreeOf i + (X j : MvPolynomial (Fin 4) K).degreeOf i +
          (X k : MvPolynomial (Fin 4) K).degreeOf i) +
        ((X 0 : MvPolynomial (Fin 4) K).degreeOf i + (X l : MvPolynomial (Fin 4) K).degreeOf i +
          (X m : MvPolynomial (Fin 4) K).degreeOf i) := by
  set a := (X y : MvPolynomial (Fin 4) K).degreeOf i
  set b := (X 0 : MvPolynomial (Fin 4) K).degreeOf i + (X j : MvPolynomial (Fin 4) K).degreeOf i +
    (X k : MvPolynomial (Fin 4) K).degreeOf i
  set c := (X 0 : MvPolynomial (Fin 4) K).degreeOf i + (X l : MvPolynomial (Fin 4) K).degreeOf i +
    (X m : MvPolynomial (Fin 4) K).degreeOf i
  have hFb : ∀ e₁ e₂ : MvPolynomial (Fin 4) K, e₁.degreeOf i = 0 → e₂.degreeOf i = 0 →
      (F (X y) e₁ e₂).degreeOf i ≤ a := by
    intro e₁ e₂ h₁ h₂
    rcases hF with rfl | rfl
    · simpa [h₁, h₂] using degreeOf_cacB_le hq (X y) e₁ e₂ i
    · simpa [h₁, h₂] using degreeOf_cacP_le hq (X y) e₁ e₂ i
  have hN₁ : (cacN q 0 j k).degreeOf i ≤ b := by
    rw [cacN, degreeOf_neg]; exact degreeOf_cacB_le hq _ _ _ i
  have hD₁ : (cacD q 0 j k).degreeOf i ≤ b := degreeOf_cacP_le hq _ _ _ i
  have hN₂ : (cacN q 0 l m).degreeOf i ≤ c := by
    rw [cacN, degreeOf_neg]; exact degreeOf_cacB_le hq _ _ _ i
  have hD₂ : (cacD q 0 l m).degreeOf i ≤ c := degreeOf_cacP_le hq _ _ _ i
  have hsub : ∀ {u v : MvPolynomial (Fin 4) K} {n : ℕ}, u.degreeOf i ≤ n → v.degreeOf i ≤ n →
      (u - v).degreeOf i ≤ n := fun hu hv ↦ (degreeOf_sub_le _ _ _).trans (max_le hu hv)
  have hmul : ∀ {u v w : MvPolynomial (Fin 4) K}, u.degreeOf i ≤ a → v.degreeOf i ≤ b →
      w.degreeOf i ≤ c → (u * v * w).degreeOf i ≤ a + b + c := fun hu hv hw ↦
    (degreeOf_mul_le _ _ _).trans
      (add_le_add ((degreeOf_mul_le _ _ _).trans (add_le_add hu hv)) hw)
  have hadd : ∀ {u v : MvPolynomial (Fin 4) K}, u.degreeOf i ≤ a + b + c →
      v.degreeOf i ≤ a + b + c → (u + v).degreeOf i ≤ a + b + c :=
    fun hu hv ↦ (degreeOf_add_le _ _ _).trans (max_le hu hv)
  have h0 : (0 : MvPolynomial (Fin 4) K).degreeOf i = 0 := degreeOf_zero _
  have h1 : (1 : MvPolynomial (Fin 4) K).degreeOf i = 0 := degreeOf_one _
  show _ ≤ a + b + c
  unfold cacClear
  exact hadd (hadd (hadd (hmul (hFb _ _ h0 h0) (hsub hD₁ hN₁) (hsub hD₂ hN₂))
    (hmul (hFb _ _ h1 h0) hN₁ (hsub hD₂ hN₂))) (hmul (hFb _ _ h0 h1) (hsub hD₁ hN₁) hN₂))
    (hmul (hFb _ _ h1 h1) hN₁ hN₂)

/-! ## Degree bounds -/

/-- Degrees of the cleared numerator of `Ā`: `deg₀ ≤ 2`, `deg₁ ≤ 1`, `deg₂ ≤ 1`. Project-local. -/
theorem degreeOf_cacCA_le (hq : ∀ j, q.degreeOf j ≤ 1) :
    (cacCA q).degreeOf 0 ≤ 2 ∧ (cacCA q).degreeOf 1 ≤ 1 ∧ (cacCA q).degreeOf 2 ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (degreeOf_cacClear_le hq (Or.inl rfl) 3 1 3 2 3 _).trans (by simp [degreeOf_X])

/-- Degrees of the cleared slope of `Ā`: `deg₀ ≤ 2`, `deg₁ ≤ 1`, `deg₂ ≤ 1`. Project-local. -/
theorem degreeOf_cacSA_le (hq : ∀ j, q.degreeOf j ≤ 1) :
    (cacSA q).degreeOf 0 ≤ 2 ∧ (cacSA q).degreeOf 1 ≤ 1 ∧ (cacSA q).degreeOf 2 ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (degreeOf_cacClear_le hq (Or.inr rfl) 3 1 3 2 3 _).trans (by simp [degreeOf_X])

/-- The cleared numerator of `B̄` has `deg₃ ≤ 1`. Project-local. -/
theorem degreeOf_cacCB_three_le (hq : ∀ j, q.degreeOf j ≤ 1) : (cacCB q).degreeOf 3 ≤ 1 :=
  (degreeOf_cacClear_le hq (Or.inl rfl) 1 1 2 1 3 _).trans (by simp [degreeOf_X])

/-- The cleared slope of `B̄` has `deg₃ ≤ 1`. Project-local. -/
theorem degreeOf_cacSB_three_le (hq : ∀ j, q.degreeOf j ≤ 1) : (cacSB q).degreeOf 3 ≤ 1 :=
  (degreeOf_cacClear_le hq (Or.inr rfl) 1 1 2 1 3 _).trans (by simp [degreeOf_X])

/-! ## Degrees after lifting -/

/-- A substitution whose arguments are all free of `Xᵢ` is free of `Xᵢ` (any `P`). -/
private theorem degreeOf_aeval_eq_zero {σ τ : Type*} [Fintype σ] {g : σ → MvPolynomial τ K}
    (P : MvPolynomial σ K) {i : τ} (h : ∀ l, (g l).degreeOf i = 0) :
    (aeval g P).degreeOf i = 0 :=
  Nat.le_zero.1 (degreeOf_aeval_le g P i 0 fun m _ ↦ by simp [h])

private theorem degreeOf_mul_sub_eq_zero {τ : Type*} {A B C' D : MvPolynomial τ K} {i : τ}
    (hA : A.degreeOf i = 0) (hB : B.degreeOf i = 0) (hC : C'.degreeOf i = 0)
    (hD : D.degreeOf i = 0) : (A * B - C' * D).degreeOf i = 0 := by
  refine Nat.le_zero.1 ((degreeOf_sub_le _ _ _).trans (max_le ?_ ?_))
  · exact (degreeOf_mul_le _ _ _).trans (by rw [hA, hB])
  · exact (degreeOf_mul_le _ _ _).trans (by rw [hC, hD])

/-- A lifted datum polynomial is free of the top variable `X₄`. Project-local. -/
theorem degreeOf_rename_castSucc_four (P : MvPolynomial (Fin 4) K) :
    (rename Fin.castSucc P).degreeOf 4 = 0 := by
  rw [rename_eq_aeval]
  refine degreeOf_aeval_eq_zero P fun l ↦ ?_
  rw [Function.comp_apply, degreeOf_X]
  fin_cases l <;> rfl

/-- Lifting along `Fin.castSucc` preserves the degree in each datum variable. Project-local. -/
theorem degreeOf_rename_castSucc (P : MvPolynomial (Fin 4) K) (i : Fin 4) :
    (rename Fin.castSucc P).degreeOf (Fin.castSucc i) = P.degreeOf i :=
  degreeOf_rename_of_injective (Fin.castSucc_injective 4) i

/-- The lifted swap determinant is free of `X₁`, `X₂`, `X₄` (no hypothesis on `q`).
Project-local. -/
theorem degreeOf_swapDetP :
    (swapDetP q).degreeOf 1 = 0 ∧ (swapDetP q).degreeOf 2 = 0 ∧ (swapDetP q).degreeOf 4 = 0 := by
  have hfree : ∀ i : Fin 4, i = 1 ∨ i = 2 → (swapDetPoly q).degreeOf i = 0 := by
    intro i hi
    rw [swapDetPoly]
    refine degreeOf_mul_sub_eq_zero ?_ ?_ ?_ ?_ <;>
      refine degreeOf_aeval_eq_zero q fun l ↦ ?_ <;>
      rcases hi with rfl | rfl <;> fin_cases l <;> simp [degreeOf_X]
  refine ⟨?_, ?_, degreeOf_rename_castSucc_four _⟩
  · rw [swapDetP, show (1 : Fin 5) = Fin.castSucc 1 from rfl, degreeOf_rename_castSucc]
    exact hfree 1 (Or.inl rfl)
  · rw [swapDetP, show (2 : Fin 5) = Fin.castSucc 2 from rfl, degreeOf_rename_castSucc]
    exact hfree 2 (Or.inr rfl)

/-- The lifted diagonal biquadratic is free of `X₀`, `X₁`, `X₂` (no hypothesis on `q`).
Project-local. -/
theorem degreeOf_biquad03P :
    (biquad03P q).degreeOf 0 = 0 ∧ (biquad03P q).degreeOf 1 = 0 ∧
      (biquad03P q).degreeOf 2 = 0 := by
  have hfree : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 → (biquad03P q).degreeOf i = 0 := by
    intro i hi
    rw [biquad03P]
    refine degreeOf_mul_sub_eq_zero ?_ ?_ ?_ ?_ <;>
      refine degreeOf_aeval_eq_zero q fun l ↦ ?_ <;>
      rcases hi with rfl | rfl | rfl <;> fin_cases l <;> simp [degreeOf_X]
  exact ⟨hfree 0 (Or.inl rfl), hfree 1 (Or.inr (Or.inl rfl)), hfree 2 (Or.inr (Or.inr rfl))⟩

/-! ## Algebra of the corner determinant -/

private theorem degreeOf_ne_zero_of_mem_vars {σ : Type*} {P : MvPolynomial σ K} {k : σ}
    (hk : k ∈ P.vars) : P.degreeOf k ≠ 0 := by
  classical
  obtain ⟨d, hd, hkd⟩ := (mem_vars_iff_mem_support k).1 hk
  have := monomial_le_degreeOf k hd
  rw [Finsupp.mem_support_iff] at hkd
  omega

private theorem aeval_congr_vars {σ : Type*} {g g' : σ → MvPolynomial (Fin 5) K}
    {P : MvPolynomial σ K} (h : ∀ k ∈ P.vars, g k = g' k) : aeval g P = aeval g' P := by
  have := hom_congr_vars (f₁ := (aeval g).toRingHom) (f₂ := (aeval g').toRingHom) (p₁ := P)
    (p₂ := P) (RingHom.ext fun c ↦ by simp) (fun k hk _ ↦ by simpa using h k hk) rfl
  simpa using this

/-- A polynomial free of `X₁` and `X₂` is fixed by `subBC i j`. Project-local. -/
theorem subBC_of_free {P : MvPolynomial (Fin 5) K} (h1 : P.degreeOf 1 = 0)
    (h2 : P.degreeOf 2 = 0) (i j : K) : subBC i j P = P := by
  have : subBC i j P = aeval X P := by
    refine aeval_congr_vars fun k hk ↦ ?_
    have hk' := degreeOf_ne_zero_of_mem_vars hk
    fin_cases k
    · rfl
    · exact absurd h1 hk'
    · exact absurd h2 hk'
    · rfl
    · rfl
  rw [this, aeval_X_left]
  rfl

/-- For `P` free of `X₁`, `subBC i j P` does not depend on `i`. Project-local. -/
theorem subBC_left_of_free {P : MvPolynomial (Fin 5) K} (h1 : P.degreeOf 1 = 0) (i i' j : K) :
    subBC i j P = subBC i' j P := by
  refine aeval_congr_vars fun k hk ↦ ?_
  have hk' := degreeOf_ne_zero_of_mem_vars hk
  fin_cases k
  · rfl
  · exact absurd h1 hk'
  · rfl
  · rfl
  · rfl

/-- For `P` free of `X₂`, `subBC i j P` does not depend on `j`. Project-local. -/
theorem subBC_right_of_free {P : MvPolynomial (Fin 5) K} (h2 : P.degreeOf 2 = 0) (i j j' : K) :
    subBC i j P = subBC i j' P := by
  refine aeval_congr_vars fun k hk ↦ ?_
  have hk' := degreeOf_ne_zero_of_mem_vars hk
  fin_cases k
  · rfl
  · rfl
  · exact absurd h2 hk'
  · rfl
  · rfl

/-- A factor free of `X₁, X₂` comes out of the corner determinant squared. Project-local. -/
theorem cdetBC_mul_of_free {f : MvPolynomial (Fin 5) K} (h1 : f.degreeOf 1 = 0)
    (h2 : f.degreeOf 2 = 0) (L : MvPolynomial (Fin 5) K) :
    cdetBC (f * L) = f ^ 2 * cdetBC L := by
  simp only [cdetBC, map_mul, subBC_of_free h1 h2]
  ring

/-- If `f` is free of `X₂` and `L` of `X₁`, the corner determinant of `f L` vanishes.
Project-local. -/
theorem cdetBC_mul_eq_zero_left {f L : MvPolynomial (Fin 5) K} (hf : f.degreeOf 2 = 0)
    (hL : L.degreeOf 1 = 0) : cdetBC (f * L) = 0 := by
  simp only [cdetBC, map_mul]
  rw [subBC_right_of_free hf 0 1 0, subBC_right_of_free hf 1 1 0,
    subBC_left_of_free hL 1 0 0, subBC_left_of_free hL 1 0 1]
  ring

/-- If `f` is free of `X₁` and `L` of `X₂`, the corner determinant of `f L` vanishes.
Project-local. -/
theorem cdetBC_mul_eq_zero_right {f L : MvPolynomial (Fin 5) K} (hf : f.degreeOf 1 = 0)
    (hL : L.degreeOf 2 = 0) : cdetBC (f * L) = 0 := by
  simp only [cdetBC, map_mul]
  rw [subBC_left_of_free hf 1 0 0, subBC_left_of_free hf 1 0 1,
    subBC_right_of_free hL 0 1 0, subBC_right_of_free hL 1 1 0]
  ring

/-- `subBC` does not raise the degree in `X₀`, `X₃`, `X₄`. Project-local. -/
theorem degreeOf_subBC_le {k : Fin 5} (hk : k = 0 ∨ k = 3 ∨ k = 4) (i j : K)
    (P : MvPolynomial (Fin 5) K) : (subBC i j P).degreeOf k ≤ P.degreeOf k := by
  refine degreeOf_aeval_le _ P k _ fun m hm ↦ (le_of_eq ?_).trans (monomial_le_degreeOf k hm)
  rcases hk with rfl | rfl | rfl <;> simp [Fin.sum_univ_five, degreeOf_X, degreeOf_C]

/-- The corner determinant at most doubles the degree in `X₀`, `X₃`, `X₄`. Project-local. -/
theorem degreeOf_cdetBC_le {k : Fin 5} (hk : k = 0 ∨ k = 3 ∨ k = 4)
    (P : MvPolynomial (Fin 5) K) : (cdetBC P).degreeOf k ≤ 2 * P.degreeOf k := by
  have h := fun i j ↦ degreeOf_subBC_le hk i j P
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le _ _ _).trans (by have := h 1 0; have := h 0 1; omega)
  · exact (degreeOf_mul_le _ _ _).trans (by have := h 0 0; have := h 1 1; omega)

/-! ## Regular data -/

private theorem single_faces (hq : ∀ j, q.degreeOf j ≤ 1) :
    ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
  rw [BollSystem.face_single]; exact hq i

/-- On a regular datum of `single q` the cleared slope of `Ā` is nonzero. Project-local. -/
theorem eval_cacSA_ne_zero_of_regular (hq : ∀ j, q.degreeOf j ≤ 1) {d : Fin 4 → K}
    (h : (BollSystem.single q).Regular d) : eval d (cacSA q) ≠ 0 :=
  (BollSystem.tops_eq_of_regular (single_faces hq) h).1

/-- On a regular datum of `single q`, `C_A(d) + topA(d) S_A(d) = 0`. Project-local. -/
theorem eval_cacCA_add_topA_mul (hq : ∀ j, q.degreeOf j ≤ 1) {d : Fin 4 → K}
    (h : (BollSystem.single q).Regular d) :
    eval d (cacCA q) + (BollSystem.single q).topA d * eval d (cacSA q) = 0 := by
  obtain ⟨hS, -, -, hA, -, -⟩ := BollSystem.tops_eq_of_regular (single_faces hq) h
  change eval d (cacSA q) ≠ 0 at hS
  change _ = -eval d (cacCA q) / eval d (cacSA q) at hA
  rw [hA, div_mul_cancel₀ _ hS, add_neg_cancel]

/-- The top polynomial vanishes at `(d, topA d)` for a regular datum `d` of `single q`.
Project-local. -/
theorem eval_topPoly_topA (hq : ∀ j, q.degreeOf j ≤ 1) {d : Fin 4 → K}
    (h : (BollSystem.single q).Regular d) :
    eval (Fin.snoc d ((BollSystem.single q).topA d) : Fin 5 → K) (topPoly q) = 0 := by
  rw [topPoly, map_add, map_mul, eval_rename, eval_rename, Fin.snoc_comp_castSucc, eval_X,
    show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]
  exact eval_cacCA_add_topA_mul hq h

end

end IntegrableSystems.CubeType
