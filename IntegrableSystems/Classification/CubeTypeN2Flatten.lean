module

public import IntegrableSystems.Classification.CubeTypeN2Support
public import IntegrableSystems.Classification.CubeTypeN2Symmetry
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# N2 support: the flattening exclusion

Infrastructure toward the exclusion of the supports `{1,2,6,7} ⊆ S ⊆ {1,2,4,5,6,7}` (and their
reversal under `Symmetry.gen 2`) for irreducible multi-affine `R` with `GenericAgree (evalP R)`
over an infinite field (blueprint chapter `Classification_CubeTypeN2Flatten`).

* `wronsk`, `wronsk_mul_left`, `wronsk_eq_zero_of_not_mem`, `wronsk_split`: one-variable
  Wronskians of multivariate polynomials.
* `plane_eq_of_mul_eq`: the plane lemma — two pairs `(α, β)`, `(γ, δ)` of bi-affine polynomials
  in two variables with `β γ = α δ` and nonvanishing Wronskians of `(α, β)` are proportional.
* `slopePoly`, `constPoly`, `planeSub`, `kern`: face polynomials, the plane substitution at
  positions `2, 6`, and the plane kernel.
* `upperDet`, `eval_upperDet`, `upperDet_ne_zero`: the cleared upper determinants and their
  nondegeneracy.
* `kern_cross_of_good`, `kern_cross`: pencil rigidity of the plane kernels.
* `not_genericAgree_of_flatten`, `not_genericAgree_vars_124567`: over an infinite field, no
  irreducible multi-affine `R` with `vars R ⊆ {1,2,4,5,6,7}` and `1, 2, 6 ∈ vars R` has generic
  agreement.
* `not_genericAgree_of_flatten_rev`, `not_genericAgree_vars_234567`: the image under the
  reversal `ρ = Symmetry.gen 2` (`vars R ⊆ {2,3,4,5,6,7}`, `2, 3, 4 ∈ vars R`).

Scope: exclusion of these supports over infinite fields for irreducible multi-affine `R` only.
The support conjecture `{1, …, 7}` stays open. Not an N2 classification, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — Wronskians and the plane lemma -/

section Wronskian

variable {σ R : Type*} [CommRing R]

/-- The Wronskian of `a, b` in the variable `X_i`: `a ∂ᵢb - b ∂ᵢa`. Project-local (Mathlib has
`pderiv` but no Wronskian of multivariate polynomials). -/
noncomputable def wronsk (i : σ) (a b : MvPolynomial σ R) : MvPolynomial σ R :=
  a * pderiv i b - b * pderiv i a

/-- `W_i(d a, d b) = d² W_i(a, b)` (Leibniz rule). -/
theorem wronsk_mul_left (i : σ) (d a b : MvPolynomial σ R) :
    wronsk i (d * a) (d * b) = d ^ 2 * wronsk i a b := by
  simp only [wronsk, Derivation.leibniz, smul_eq_mul]
  ring

/-- The Wronskian in a variable that neither polynomial involves vanishes. -/
theorem wronsk_eq_zero_of_not_mem {i : σ} {a b : MvPolynomial σ R} (ha : i ∉ a.vars)
    (hb : i ∉ b.vars) : wronsk i a b = 0 := by
  simp [wronsk, pderiv_eq_zero_of_notMem_vars ha, pderiv_eq_zero_of_notMem_vars hb]

/-- `W_i(a₀ + a₁ X_i, b₀ + b₁ X_i) = a₀ b₁ - a₁ b₀` for `a₀, a₁, b₀, b₁` free of `X_i`. -/
theorem wronsk_split {i : σ} {a₀ a₁ b₀ b₁ : MvPolynomial σ R} (ha₀ : i ∉ a₀.vars)
    (ha₁ : i ∉ a₁.vars) (hb₀ : i ∉ b₀.vars) (hb₁ : i ∉ b₁.vars) :
    wronsk i (a₀ + a₁ * X i) (b₀ + b₁ * X i) = a₀ * b₁ - a₁ * b₀ := by
  simp only [wronsk, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self,
    pderiv_eq_zero_of_notMem_vars ha₀, pderiv_eq_zero_of_notMem_vars ha₁,
    pderiv_eq_zero_of_notMem_vars hb₀, pderiv_eq_zero_of_notMem_vars hb₁]
  ring

/-- `wronsk_eq_zero_of_not_mem` in degree form. -/
theorem wronsk_eq_zero_of_degreeOf_eq_zero {i : σ} {a b : MvPolynomial σ R}
    (ha : a.degreeOf i = 0) (hb : b.degreeOf i = 0) : wronsk i a b = 0 :=
  wronsk_eq_zero_of_not_mem (fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h ha)
    (fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h hb)

end Wronskian

section Plane

variable {σ K : Type*} [Field K] [DecidableEq σ]

/-- A polynomial in the two variables `X_i, X_j` only, of degree at most one in each. -/
def PlaneMA (i j : σ) (P : MvPolynomial σ K) : Prop :=
  P.vars ⊆ {i, j} ∧ P.degreeOf i ≤ 1 ∧ P.degreeOf j ≤ 1

private theorem PlaneMA.degreeOf_eq_zero {i j : σ} {P : MvPolynomial σ K} (hP : PlaneMA i j P)
    {x : σ} (hx : ¬ (x = i ∨ x = j)) : P.degreeOf x = 0 := by
  by_contra h
  have := hP.1 (mem_vars_iff_degreeOf_ne_zero.mpr h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  exact hx this

private theorem PlaneMA.degreeOf_le {i j : σ} {P : MvPolynomial σ K} (hP : PlaneMA i j P)
    (x : σ) : P.degreeOf x ≤ 1 := by
  by_cases hx : x = i
  · subst hx; exact hP.2.1
  by_cases hx' : x = j
  · subst hx'; exact hP.2.2
  rw [hP.degreeOf_eq_zero (by tauto)]
  omega

omit [DecidableEq σ] in
private theorem eq_C_of_degreeOf_eq_zero {P : MvPolynomial σ K} (h : ∀ x, P.degreeOf x = 0) :
    P = C (P.coeff 0) :=
  vars_eq_empty_iff_eq_C.mp (Finset.eq_empty_of_forall_notMem fun x hx ↦
    mem_vars_iff_degreeOf_ne_zero.mp hx (h x))

/-- **Plane lemma**: let `α, β, γ, δ` be polynomials in `X_i, X_j` only, of degree at most one in
each. If `W_i(α, β) ≠ 0`, `W_j(α, β) ≠ 0`, `γ ≠ 0` and `β γ = α δ`, then `(γ, δ) = κ (α, β)` for a
constant `κ ≠ 0`. Project-local (UFD argument in `MvPolynomial σ K`). -/
theorem plane_eq_of_mul_eq {i j : σ} {α β γ δ : MvPolynomial σ K}
    (hα : PlaneMA i j α) (hβ : PlaneMA i j β) (hγ : PlaneMA i j γ) (hδ : PlaneMA i j δ)
    (hWi : wronsk i α β ≠ 0) (hWj : wronsk j α β ≠ 0) (hγ0 : γ ≠ 0) (h : β * γ = α * δ) :
    ∃ κ : K, κ ≠ 0 ∧ γ = C κ * α ∧ δ = C κ * β := by
  have hW : ∀ x, (x = i ∨ x = j) → wronsk x α β ≠ 0 := by
    rintro x (rfl | rfl)
    · exact hWi
    · exact hWj
  have hα0 : α ≠ 0 := by rintro rfl; exact hWi (by simp [wronsk])
  have hβ0 : β ≠ 0 := by rintro rfl; exact hWi (by simp [wronsk])
  -- Step 1: `α` and `β` have no common prime factor.
  have hcop : ∀ {d}, d ∣ α → d ∣ β → ¬ Prime d := by
    rintro d ⟨a', ha'⟩ ⟨b', hb'⟩ hd
    have hd0 := hd.ne_zero
    have ha'0 : a' ≠ 0 := right_ne_zero_of_mul (ha' ▸ hα0)
    have hb'0 : b' ≠ 0 := right_ne_zero_of_mul (hb' ▸ hβ0)
    have hdeg : ∀ x, d.degreeOf x = 0 := by
      intro x
      have e1 := degreeOf_mul_eq (n := x) hd0 ha'0
      have e2 := degreeOf_mul_eq (n := x) hd0 hb'0
      rw [← ha'] at e1
      rw [← hb'] at e2
      by_cases hx : x = i ∨ x = j
      · by_contra hne
        have h1 := hα.degreeOf_le x
        have h2 := hβ.degreeOf_le x
        refine hW x hx ?_
        rw [ha', hb', wronsk_mul_left, wronsk_eq_zero_of_degreeOf_eq_zero (by omega) (by omega),
          mul_zero]
      · have := hα.degreeOf_eq_zero hx
        omega
    have hc := eq_C_of_degreeOf_eq_zero hdeg
    have hc0 : d.coeff 0 ≠ 0 := fun h0 ↦ hd0 (by rw [hc, h0, C_0])
    exact hd.not_isUnit (hc ▸ hc0.isUnit.map C)
  -- Step 2: `α ∣ γ`, so `γ = α h` and `δ = β h`.
  have hdvd : α ∣ γ := UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hα0
    hcop ⟨δ, h⟩
  obtain ⟨g, rfl⟩ := hdvd
  have hδ' : δ = β * g := by
    apply mul_left_cancel₀ hα0
    rw [← h]
    ring
  subst hδ'
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hγ0
  -- Step 3: `g` is a constant.
  have hdeg : ∀ x, g.degreeOf x = 0 := by
    intro x
    have e1 := degreeOf_mul_eq (n := x) hα0 hg0
    have e2 := degreeOf_mul_eq (n := x) hβ0 hg0
    by_cases hx : x = i ∨ x = j
    · by_contra hne
      have h1 := hγ.degreeOf_le x
      have h2 := hδ.degreeOf_le x
      exact hW x hx (wronsk_eq_zero_of_degreeOf_eq_zero (by omega) (by omega))
    · have := hγ.degreeOf_eq_zero hx
      omega
  have hc := eq_C_of_degreeOf_eq_zero hdeg
  refine ⟨g.coeff 0, fun h0 ↦ hg0 (by rw [hc, h0, C_0]), ?_, ?_⟩
  · rw [mul_comm, ← hc]
  · rw [mul_comm, ← hc]

/-- A `K`-linear combination of bi-affine polynomials in `X_i, X_j` is bi-affine. -/
theorem PlaneMA.lin {i j : σ} {α β : MvPolynomial σ K} (hα : PlaneMA i j α)
    (hβ : PlaneMA i j β) (a b : K) : PlaneMA i j (C a * α + C b * β) := by
  have hv : ∀ (c : K) (p : MvPolynomial σ K), (C c * p).vars ⊆ p.vars := fun c p ↦
    (vars_mul _ _).trans (by simp)
  refine ⟨(vars_add_subset _ _).trans
    (Finset.union_subset ((hv a α).trans hα.1) ((hv b β).trans hβ.1)), ?_, ?_⟩
  · exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans hα.2.1)
      ((degreeOf_C_mul_le _ _ _).trans hβ.2.1))
  · exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans hα.2.2)
      ((degreeOf_C_mul_le _ _ _).trans hβ.2.2))

omit [DecidableEq σ] in
/-- A nontrivial `K`-linear relation between `α, β` kills their Wronskian. -/
theorem wronsk_eq_zero_of_lin {i : σ} {α β : MvPolynomial σ K} {a b : K}
    (hab : a ≠ 0 ∨ b ≠ 0) (h : C a * α + C b * β = 0) : wronsk i α β = 0 := by
  have hd : C a * pderiv i α + C b * pderiv i β = 0 := by
    have := congrArg (pderiv i) h
    rwa [map_add, pderiv_C_mul, pderiv_C_mul, map_zero] at this
  rcases hab with ha | hb
  · have : C a * wronsk i α β = 0 := by
      simp only [wronsk]
      linear_combination (pderiv i β) * h - β * hd
    exact (mul_eq_zero.mp this).resolve_left (by simpa using ha)
  · have : C b * wronsk i α β = 0 := by
      simp only [wronsk]
      linear_combination α * hd - pderiv i α * h
    exact (mul_eq_zero.mp this).resolve_left (by simpa using hb)

end Plane

/-! ## Face polynomials and the plane kernel -/

noncomputable section Face

variable {K : Type*} [Field K]

/-- Degree bound for a sum of constants times products `∏_{v ∈ s} g v` where only `g w` involves
`X_w`, and only to degree one. -/
private theorem degreeOf_sum_C_mul_prod_le {w : Fin 8} (g : Fin 8 → MvPolynomial (Fin 8) K)
    (hg : ∀ v, (g v).degreeOf w ≤ if v = w then 1 else 0) (T : Finset (Finset (Fin 8)))
    (c : Finset (Fin 8) → K) : (∑ s ∈ T, C (c s) * ∏ v ∈ s, g v).degreeOf w ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  refine (Finset.sum_le_sum fun v _ ↦ hg v).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs <;> omega

private theorem degreeOf_X_le (w v : Fin 8) :
    (X v : MvPolynomial (Fin 8) K).degreeOf w ≤ if v = w then 1 else 0 := by
  rw [degreeOf_X]
  split_ifs <;> simp_all

/-- `A₀` of the split is multi-affine. -/
theorem polyMA_splitA₀ (R : MvPolynomial (Fin 8) K) (t : Fin 8) : PolyMA (splitA₀ R t) :=
  fun _ ↦ degreeOf_sum_C_mul_prod_le _ (fun v ↦ degreeOf_X_le _ v) _ _

/-- `A₁` of the split is multi-affine. -/
theorem polyMA_splitA₁ (R : MvPolynomial (Fin 8) K) (t : Fin 8) : PolyMA (splitA₁ R t) :=
  fun _ ↦ degreeOf_sum_C_mul_prod_le _ (fun v ↦ degreeOf_X_le _ v) _ _

/-- `B₀` of the split is multi-affine. -/
theorem polyMA_splitB₀ (R : MvPolynomial (Fin 8) K) (t : Fin 8) : PolyMA (splitB₀ R t) :=
  fun _ ↦ degreeOf_sum_C_mul_prod_le _ (fun v ↦ degreeOf_X_le _ v) _ _

/-- `B₁` of the split is multi-affine. -/
theorem polyMA_splitB₁ (R : MvPolynomial (Fin 8) K) (t : Fin 8) : PolyMA (splitB₁ R t) :=
  fun _ ↦ degreeOf_sum_C_mul_prod_le _ (fun v ↦ degreeOf_X_le _ v) _ _

/-- Evaluation after a substitution is evaluation at the substituted point. -/
theorem eval_aeval_eq {σ τ : Type*} (g : σ → MvPolynomial τ K) (x : τ → K)
    (P : MvPolynomial σ K) : eval x (aeval g P) = eval (fun k ↦ eval x (g k)) P := by
  rw [aeval_eq_bind₁]
  exact eval₂Hom_bind₁ (RingHom.id K) x g P

private theorem aeval_update_seven_of_not_mem {P : MvPolynomial (Fin 8) K}
    (hP : (7 : Fin 8) ∉ P.vars) (c : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c) P = P := by
  conv_rhs => rw [← aeval_X_left_apply P]
  rw [aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ 7 := by
    rintro rfl
    exact hP ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

private theorem eval_update_of_not_mem {P : MvPolynomial (Fin 8) K} {t : Fin 8}
    (hP : t ∉ P.vars) (f : Fin 8 → K) (s : K) : eval (update f t s) P = eval f P :=
  evalP_congr_vars (P := P) fun v hv ↦ update_of_ne (fun h ↦ hP (by rw [← h]; exact hv)) _ _

/-- The slope polynomial `R(X₇ = 1) - R(X₇ = 0)`. -/
def slopePoly (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) R -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) R

/-- The constant polynomial `R(X₇ = 0)`. -/
def constPoly (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) R

private theorem eval_update_X (x : Fin 8 → K) (c : K) :
    (fun k ↦ eval x (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C c) k)) = update x 7 c := by
  funext k
  by_cases hk : k = 7
  · subst hk; simp
  · simp [update_of_ne hk]

/-- The slope polynomial evaluates to the slope. -/
theorem eval_slopePoly (R : MvPolynomial (Fin 8) K) (x : Fin 8 → K) :
    eval x (slopePoly R) = slope (evalP R) x := by
  have h1 := eval_update_X x 1
  have h0 := eval_update_X x 0
  rw [C_1] at h1
  rw [C_0] at h0
  rw [slopePoly, map_sub, eval_aeval_eq, eval_aeval_eq, h1, h0, slope, evalP, evalP]

/-- The constant polynomial evaluates to the value at `X₇ = 0`. -/
theorem eval_constPoly (R : MvPolynomial (Fin 8) K) (x : Fin 8 → K) :
    eval x (constPoly R) = evalP R (update x 7 0) := by
  have h0 := eval_update_X x 0
  rw [C_0] at h0
  rw [constPoly, eval_aeval_eq, h0, evalP]

private theorem seven_not_mem_split {R : MvPolynomial (Fin 8) K} {t : Fin 8} :
    (7 : Fin 8) ∉ (splitA₀ R t).vars ∧ (7 : Fin 8) ∉ (splitA₁ R t).vars ∧
      (7 : Fin 8) ∉ (splitB₀ R t).vars ∧ (7 : Fin 8) ∉ (splitB₁ R t).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := t)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    [have := h1 h; have := h2 h; have := h3 h; have := h4 h] <;> simp at this

private theorem t_not_mem_split {R : MvPolynomial (Fin 8) K} {t : Fin 8} :
    t ∉ (splitA₀ R t).vars ∧ t ∉ (splitA₁ R t).vars ∧
      t ∉ (splitB₀ R t).vars ∧ t ∉ (splitB₁ R t).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := t)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    [have := h1 h; have := h2 h; have := h3 h; have := h4 h] <;> simp at this

/-- The slope polynomial in split form: `A₀ + A₁ X_t`. -/
theorem slopePoly_eq_split {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {t : Fin 8}
    (ht : t ≠ 7) : slopePoly R = splitA₀ R t + splitA₁ R t * X t := by
  obtain ⟨h1, h2, h3, h4⟩ := seven_not_mem_split (R := R) (t := t)
  have e := eq_split hR ht
  rw [slopePoly]
  conv_lhs => rw [e]
  simp only [map_add, map_mul, aeval_X, update_self, update_of_ne ht,
    aeval_update_seven_of_not_mem h1, aeval_update_seven_of_not_mem h2,
    aeval_update_seven_of_not_mem h3, aeval_update_seven_of_not_mem h4]
  ring

/-- The constant polynomial in split form: `B₀ + B₁ X_t`. -/
theorem constPoly_eq_split {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {t : Fin 8}
    (ht : t ≠ 7) : constPoly R = splitB₀ R t + splitB₁ R t * X t := by
  obtain ⟨h1, h2, h3, h4⟩ := seven_not_mem_split (R := R) (t := t)
  have e := eq_split hR ht
  rw [constPoly]
  conv_lhs => rw [e]
  simp only [map_add, map_mul, aeval_X, update_self, update_of_ne ht,
    aeval_update_seven_of_not_mem h1, aeval_update_seven_of_not_mem h2,
    aeval_update_seven_of_not_mem h3, aeval_update_seven_of_not_mem h4]
  ring

/-- The value at `X₇ = 0` along the `t`-line in split form: `β = B₀(f) + B₁(f) s`. -/
theorem const_update_split {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {t : Fin 8} (ht : t ≠ 7)
    (f : Fin 8 → K) (s : K) :
    evalP R (update (update f t s) 7 0) = eval f (splitB₀ R t) + eval f (splitB₁ R t) * s := by
  obtain ⟨-, -, h3, h4⟩ := t_not_mem_split (R := R) (t := t)
  rw [← eval_constPoly, constPoly_eq_split hR ht]
  simp [eval_update_of_not_mem h3, eval_update_of_not_mem h4]

/-- The face `f` with its plane entries (positions `2, 6`) replaced by `s = (b, e)`. -/
def planePt (f : Fin 8 → K) (s : K × K) : Fin 8 → K :=
  update (update f 2 s.1) 6 s.2

/-- The plane substitution of a face `f`: `X₂ ↦ X₂`, `X₆ ↦ X₆`, `X_k ↦ f_k` otherwise. -/
def planeSub (f : Fin 8 → K) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval fun k ↦ if k = 2 ∨ k = 6 then X k else C (f k)

/-- **Plane substitution**: evaluating the substituted polynomial at `y` evaluates the original
at the plane point `f⟨y₂, y₆⟩`. -/
theorem eval_planeSub (f : Fin 8 → K) (P : MvPolynomial (Fin 8) K) (y : Fin 8 → K) :
    eval y (planeSub f P) = eval (planePt f (y 2, y 6)) P := by
  rw [planeSub, eval_aeval_eq]
  refine congrArg (fun x ↦ eval x P) (funext fun k ↦ ?_)
  by_cases h6 : k = 6
  · subst h6; simp [planePt]
  by_cases h2 : k = 2
  · subst h2; simp [planePt]
  · simp [planePt, h2, h6]

/-- The substituted polynomial is nonzero where the original does not vanish at the face. -/
theorem planeSub_ne_zero {f : Fin 8 → K} {P : MvPolynomial (Fin 8) K} (h : eval f P ≠ 0) :
    planeSub f P ≠ 0 := by
  intro h0
  have := eval_planeSub f P f
  rw [h0, map_zero] at this
  have hf : planePt f (f 2, f 6) = f := by simp [planePt]
  rw [hf] at this
  exact h this.symm

private theorem mem_vars_planeSub {f : Fin 8 → K} {P : MvPolynomial (Fin 8) K} {v : Fin 8}
    (hv : v ∈ (planeSub f P).vars) : v ∈ P.vars ∧ (v = 2 ∨ v = 6) := by
  rw [planeSub, aeval_eq_bind₁] at hv
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (vars_bind₁ _ _ hv)
  split_ifs at hvi with h
  · rw [vars_X, Finset.mem_singleton] at hvi
    subst hvi
    exact ⟨hi, h⟩
  · simp at hvi

/-- The plane substitution keeps a plane variable absent. -/
theorem not_mem_vars_planeSub {f : Fin 8 → K} {P : MvPolynomial (Fin 8) K} {t : Fin 8}
    (hP : t ∉ P.vars) : t ∉ (planeSub f P).vars :=
  fun h ↦ hP (mem_vars_planeSub h).1

/-- **Plane substitution of a multi-affine polynomial** is bi-affine in `X₂, X₆`. -/
theorem planeMA_planeSub {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (f : Fin 8 → K) :
    PlaneMA 2 6 (planeSub f P) := by
  have hdeg : ∀ w : Fin 8, (planeSub f P).degreeOf w ≤ 1 := by
    intro w
    rw [eq_sum_powerset_of_vars_subset hP (Finset.subset_univ _)]
    simp only [map_sum, map_mul, map_prod, planeSub, aeval_C, algebraMap_eq, aeval_X]
    refine degreeOf_sum_C_mul_prod_le _ (fun v ↦ ?_) _ _
    by_cases hv : v = 2 ∨ v = 6
    · simp only [hv, ↓reduceIte]
      exact degreeOf_X_le w v
    · simp only [hv, ↓reduceIte, degreeOf_C]
      omega
  refine ⟨?_, hdeg 2, hdeg 6⟩
  intro v hv
  rcases (mem_vars_planeSub hv).2 with rfl | rfl <;> simp

/-- **Wronskian of the substituted face polynomials** at a plane variable `t ∈ {2, 6}`: it is the
substituted split determinant `D_t = A₀ B₁ - A₁ B₀`. -/
theorem wronsk_planeSub {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K)
    {t : Fin 8} (ht : t = 2 ∨ t = 6) :
    wronsk t (planeSub f (slopePoly R)) (planeSub f (constPoly R)) =
      planeSub f (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t) := by
  have ht7 : t ≠ 7 := by rcases ht with rfl | rfl <;> decide
  obtain ⟨h1, h2, h3, h4⟩ := t_not_mem_split (R := R) (t := t)
  have hX : planeSub f (X t) = X t := by
    simp [planeSub, ht]
  rw [slopePoly_eq_split hR ht7, constPoly_eq_split hR ht7]
  simp only [map_add, map_mul, map_sub, hX]
  exact wronsk_split (not_mem_vars_planeSub h1) (not_mem_vars_planeSub h2)
    (not_mem_vars_planeSub h3) (not_mem_vars_planeSub h4)

/-- `W₆` of the substituted slope and constant polynomials is the substituted `D₆`. -/
theorem wronsk_six_planeSub {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K) :
    wronsk 6 (planeSub f (slopePoly R)) (planeSub f (constPoly R)) =
      planeSub f (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) :=
  wronsk_planeSub hR f (Or.inr rfl)

/-- `W₂` of the substituted slope and constant polynomials is the substituted `D₂`. -/
theorem wronsk_two_planeSub {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K) :
    wronsk 2 (planeSub f (slopePoly R)) (planeSub f (constPoly R)) =
      planeSub f (splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2) :=
  wronsk_planeSub hR f (Or.inl rfl)

/-- The **plane kernel** of a face `f` at plane points `s, s'`:
`α(f⟨s⟩) β(f⟨s'⟩) - β(f⟨s⟩) α(f⟨s'⟩)`. -/
def kern (R : MvPolynomial (Fin 8) K) (f : Fin 8 → K) (s s' : K × K) : K :=
  slope (evalP R) (planePt f s) * evalP R (update (planePt f s') 7 0) -
    evalP R (update (planePt f s) 7 0) * slope (evalP R) (planePt f s')

/-- Where both slopes are nonzero, the kernel vanishes iff the solved values agree. -/
theorem kern_eq_zero_iff {R : MvPolynomial (Fin 8) K} {f : Fin 8 → K} {s s' : K × K}
    (h : slope (evalP R) (planePt f s) ≠ 0) (h' : slope (evalP R) (planePt f s') ≠ 0) :
    kern R f s s' = 0 ↔ solve (evalP R) (planePt f s) = solve (evalP R) (planePt f s') := by
  rw [solve, solve, neg_div, neg_div, neg_inj, div_eq_div_iff h h', kern, sub_eq_zero]
  constructor <;> intro e <;> linear_combination -e

/-- Kernel at two plane points with the same position-`2` entry:
`K_f((b, e₁), (b, e₂)) = (e₂ - e₁) D₆(f⟨b, ·⟩)`. -/
theorem kern_same_b {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K) (b e₁ e₂ : K) :
    kern R f (b, e₁) (b, e₂) =
      (e₂ - e₁) * eval (update f 2 b) (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) := by
  have h67 : (6 : Fin 8) ≠ 7 := by decide
  simp only [kern, planePt, slope_update_split hR h67, const_update_split hR h67, map_sub, map_mul]
  ring

/-- The kernel only reads the face at variables of `R` other than `2, 6, 7`. -/
theorem kern_congr_vars {R : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ v ∈ R.vars, v ≠ 2 → v ≠ 6 → v ≠ 7 → f v = g v) (s s' : K × K) :
    kern R f s s' = kern R g s s' := by
  have hp : ∀ s : K × K, ∀ v ∈ R.vars, v ≠ 7 → planePt f s v = planePt g s v := by
    intro s v hv hv7
    by_cases h6 : v = 6
    · subst h6; simp [planePt]
    by_cases h2 : v = 2
    · subst h2; simp [planePt]
    simp only [planePt, update_of_ne h6, update_of_ne h2]
    exact h v hv h2 h6 hv7
  have hq : ∀ s : K × K, evalP R (update (planePt f s) 7 0) = evalP R (update (planePt g s) 7 0) := by
    intro s
    refine evalP_congr_vars fun v hv ↦ ?_
    by_cases h7 : v = 7
    · subst h7; simp
    · rw [update_of_ne h7, update_of_ne h7]
      exact hp s v hv h7
  rw [kern, kern, slope_congr_vars (hp s), slope_congr_vars (hp s'), hq, hq]

end Face

/-! ## Upper nondegeneracy -/

noncomputable section Upper

variable {K : Type*} [Field K]

/-- The cleared value of `P` at upper face `i` of `F = evalP R`: the homogenization of `evalP P`
at the upper-face pairs of `F` with last pair `(0, 1)`. -/
def upperSplit (R P : MvPolynomial (Fin 8) K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  homog (evalP P) (upperN (evalP R) 0 i) (upperD (evalP R) 1 i)

/-- The cleared split determinant `D₆` at upper face `i`. -/
def upperDet (R : MvPolynomial (Fin 8) K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  upperSplit R (splitA₀ R 6) i * upperSplit R (splitB₁ R 6) i -
    upperSplit R (splitA₁ R 6) i * upperSplit R (splitB₀ R 6) i

/-- **Evaluation of a cleared upper value**: with the three entering lower slopes nonzero,
`eval z P̃ᵢ = cᵢ(z) * P(Uᵢ[7 ↦ 0])`, `cᵢ` the product of those slopes. -/
theorem eval_upperSplit {R P : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hP : PolyMA P)
    (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    eval z (upperSplit R P i) =
      (∏ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k))) *
        evalP P (update ((initialOfCoords z).upperFace (evalP R) i) 7 0) := by
  have hQ := multiAffine_evalP hR
  have h0 := hreg 0
  have h1 := hreg 1
  have h2 := hreg 2
  rw [upperSplit, eval_homog,
    homog_scaled (multiAffine_evalP hP) (f := update ((initialOfCoords z).upperFace (evalP R) i) 7 0)]
  · congr 1
    fin_cases i <;> simp [Fin.prod_univ_eight, Fin.prod_univ_three, upperD, upperLow,
      eval_lowerA hQ]
  · fin_cases i <;> intro j <;> fin_cases j <;> simp_all [upperD, upperLow, eval_lowerA hQ]
  · fin_cases i <;> intro j <;> fin_cases j <;>
      simp_all [upperN, upperD, upperLow, eval_lowerA hQ, eval_lowerB hQ, Initial.upperFace,
        Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
        Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.lowerFace, face,
        initialOfCoords, solve, mul_div_cancel₀]

/-- **Evaluation of the cleared upper determinant**: with the three entering lower slopes
nonzero, `eval z Ũᵢ = cᵢ(z)² D₆(Uᵢ(z))`. -/
theorem eval_upperDet {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    eval z (upperDet R i) =
      (∏ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k))) ^ 2 *
        eval ((initialOfCoords z).upperFace (evalP R) i)
          (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) := by
  obtain ⟨h1, h2, h3, h4⟩ := seven_not_mem_split (R := R) (t := 6)
  rw [upperDet, map_sub, map_mul, map_mul, eval_upperSplit hR (polyMA_splitA₀ R 6) z i hreg,
    eval_upperSplit hR (polyMA_splitA₁ R 6) z i hreg,
    eval_upperSplit hR (polyMA_splitB₀ R 6) z i hreg,
    eval_upperSplit hR (polyMA_splitB₁ R 6) z i hreg]
  simp only [evalP, map_sub, map_mul, eval_update_of_not_mem h1, eval_update_of_not_mem h2,
    eval_update_of_not_mem h3, eval_update_of_not_mem h4]
  ring

end Upper

/-! ## Project-local supplement — filling coordinate lines -/

section LineFill

variable {K : Type*} [Field K]

/-- A polynomial nonzero at `z` vanishes at only finitely many points of a coordinate line
through `z` (any index type). Generalizes the public `Fin 11` version. -/
theorem eval_update_zeros_finite_gen {σ : Type*} [DecidableEq σ] {g : MvPolynomial σ K}
    {z : σ → K} (hz : eval z g ≠ 0) (k : σ) :
    {s : K | eval (update z k s) g = 0}.Finite := by
  set p : Polynomial K := MvPolynomial.eval₂ Polynomial.C
    (fun j ↦ if j = k then Polynomial.X else Polynomial.C (z j)) g with hp
  have hev : ∀ s, p.eval s = eval (update z k s) g := by
    intro s
    rw [hp, MvPolynomial.polynomial_eval_eval₂]
    have h1 : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id K := by
      ext; simp
    have h2 : (fun j ↦ Polynomial.eval s (if j = k then Polynomial.X else Polynomial.C (z j))) =
        update z k s := by
      funext j; by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    rw [h1, h2]
    rfl
  have hp0 : p ≠ 0 := by
    intro h0
    apply hz
    have := hev (z k)
    rw [h0, update_eq_self, Polynomial.eval_zero] at this
    exact this.symm
  refine (Polynomial.finite_setOfPred_isRoot hp0).subset fun s hs ↦ ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hev] at hs ⊢
  exact hs

/-- A polynomial vanishing at the images of an infinite set under a map injective on it, along a
coordinate line, vanishes on the whole line. -/
theorem eval_update_eq_zero_of_injOn {σ : Type*} [DecidableEq σ] {g : MvPolynomial σ K}
    {f : σ → K} {k : σ} {S : Set K} (hS : S.Infinite) {φ : K → K} (hφ : Set.InjOn φ S)
    (h : ∀ s ∈ S, eval (update f k (φ s)) g = 0) (a : K) : eval (update f k a) g = 0 := by
  by_contra ha
  apply hS.image hφ
  refine (eval_update_zeros_finite_gen ha k).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  simpa [update_idem] using h s hs

/-- Along a coordinate line through a non-root of `g`, the non-roots form an infinite set. -/
theorem infinite_update_eval_ne_zero [Infinite K] {g : MvPolynomial (Fin 11) K} {z : Fin 11 → K}
    (hz : eval z g ≠ 0) (k : Fin 11) : {s : K | eval (update z k s) g ≠ 0}.Infinite := by
  have := (eval_update_zeros_finite hz k).infinite_compl
  simpa [Set.compl_def] using this

/-- **Good-locus argument**: if `D` vanishes at every face whose positions in `S` are read off,
through an injective `c`, from a non-root of a nonzero `H`, then `D = 0` (infinite field).
Generalizes the private fixed-position version of the N2 support module. -/
theorem eq_zero_of_forall_eval_comp [Infinite K] {D : MvPolynomial (Fin 8) K}
    {H : MvPolynomial (Fin 11) K} (hH : H ≠ 0) (S : Finset (Fin 8)) {c : Fin 8 → Fin 11}
    (hc : Injective c)
    (h : ∀ z, eval z H ≠ 0 → ∀ p : Fin 8 → K, (∀ i ∈ S, p i = z (c i)) → eval p D = 0) :
    D = 0 := by
  by_contra hD
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr hD
  set σ : Fin 8 → MvPolynomial (Fin 11) K := fun i ↦ if i ∈ S then X (c i) else C (p i) with hσ
  have hg : aeval σ D ≠ 0 := by
    intro h0
    apply hp
    have := eval_aeval_eq σ (fun j ↦ p (invFun c j)) D
    rw [h0, map_zero] at this
    have hpe : (fun i ↦ eval (fun j ↦ p (invFun c j)) (σ i)) = p := by
      funext i
      by_cases hi : i ∈ S <;> simp [hσ, hi, leftInverse_invFun hc i]
    rw [hpe] at this
    exact this.symm
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hH hg)
  rw [map_mul] at hz
  apply right_ne_zero_of_mul hz
  rw [eval_aeval_eq]
  exact h z (left_ne_zero_of_mul hz) _ fun i hi ↦ by simp [hσ, hi]

/-- Evaluation of a renamed polynomial at `z` is evaluation at any face agreeing with `z ∘ c` on
the variables. -/
theorem eval_rename_of_eq {c : Fin 8 → Fin 11} {P : MvPolynomial (Fin 8) K} {z : Fin 11 → K}
    {L : Fin 8 → K} (h : ∀ v ∈ P.vars, z (c v) = L v) : eval z (rename c P) = eval L P := by
  rw [eval_rename]
  exact evalP_congr_vars (P := P) h

/-- Renaming along an injective map keeps a polynomial nonzero. -/
theorem rename_ne_zero_of_injective {c : Fin 8 → Fin 11} (hc : Injective c)
    {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0) : rename c P ≠ 0 := by
  intro h0
  apply hP
  apply rename_injective c hc
  rw [h0, map_zero]

/-- The split determinant of an irreducible multi-affine `R` with `deg₇ R = 1` at a variable
`t ≠ 7` of `R` is nonzero (`det_ne_zero_of_irreducible` at the split). -/
theorem splitDet_ne_zero {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hR : PolyMA R)
    (h7 : R.degreeOf 7 = 1) {t : Fin 8} (ht : t ≠ 7) (htR : t ∈ R.vars) :
    splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t ≠ 0 := by
  obtain ⟨a1, a2, a3, -⟩ := degreeOf_split (R := R) (t := t) (w := t) (Or.inl rfl)
  obtain ⟨b1, b2, b3, b4⟩ := degreeOf_split (R := R) (t := t) (w := 7) (Or.inr rfl)
  exact det_ne_zero_of_irreducible ht a1 a2 a3 b1 b2 b3 b4 (eq_split hR ht) hirr h7 htR

/-- The variables of the split determinant `D_t` are variables of `R` other than `t, 7`. -/
theorem mem_vars_splitDet {R : MvPolynomial (Fin 8) K} {t v : Fin 8}
    (hv : v ∈ (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t).vars) :
    v ≠ t ∧ v ≠ 7 ∧ v ∈ R.vars := by
  obtain ⟨a, b, c, d⟩ := vars_split_subset (R := R) (t := t)
  have hsub := (vars_sub_subset (p := splitA₀ R t * splitB₁ R t)
    (q := splitA₁ R t * splitB₀ R t)).trans (Finset.union_subset
      ((vars_mul _ _).trans (Finset.union_subset a d))
      ((vars_mul _ _).trans (Finset.union_subset b c))) hv
  simp only [Finset.mem_erase] at hsub
  exact ⟨hsub.2.1, hsub.1, hsub.2.2⟩

end LineFill

/-! ## The cleared upper determinants are nonzero -/

noncomputable section UpperNe

variable {K : Type*} [Field K]

/-- The entries of an upper face read by `D₆` when `vars R ⊆ {1,2,4,5,6,7}`: `x₁₂` at position
`1`, the coordinate `z m` at position `2`, `w₁, w₂` at positions `4, 5`. -/
private def readVec (R : MvPolynomial (Fin 8) K) (m : Fin 11) (z : Fin 11 → K) : Fin 8 → K :=
  face 0 (z 5) (z m) 0 ((initialOfCoords z).x₁₂₃ (evalP R)) ((initialOfCoords z).x₁₂₄ (evalP R)) 0

private def c₁₂₃' : Fin 8 → Fin 11 := ![0, 1, 2, 3, 5, 6, 8, 4]

private def c₁₂₄' : Fin 8 → Fin 11 := ![0, 1, 2, 4, 5, 7, 9, 3]

private theorem eval_rename_c₁₂₃' {P : MvPolynomial (Fin 8) K} (hP : (7 : Fin 8) ∉ P.vars)
    (z : Fin 11 → K) : eval z (rename c₁₂₃' P) = eval (initialOfCoords z).faceLower₁₂₃ P := by
  refine eval_rename_of_eq fun v hv ↦ ?_
  fin_cases v
  all_goals first
    | (simp [c₁₂₃', Initial.faceLower₁₂₃, face, initialOfCoords]; done)
    | exact absurd hv hP

private theorem eval_rename_c₁₂₄' {P : MvPolynomial (Fin 8) K} (hP : (7 : Fin 8) ∉ P.vars)
    (z : Fin 11 → K) : eval z (rename c₁₂₄' P) = eval (initialOfCoords z).faceLower₁₂₄ P := by
  refine eval_rename_of_eq fun v hv ↦ ?_
  fin_cases v
  all_goals first
    | (simp [c₁₂₄', Initial.faceLower₁₂₄, face, initialOfCoords]; done)
    | exact absurd hv hP

set_option maxHeartbeats 800000 in
/-- Core of the upper nondegeneracy: `D₆` cannot vanish at the read entries of every regular
datum. -/
private theorem upper_core [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h : GenericAgree (evalP R)) (hvars : R.vars ⊆ {1, 2, 4, 5, 6, 7})
    (h2 : (2 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) {m : Fin 11} {c : Fin 8 → Fin 11}
    (hc : Injective c) (hc1 : c 1 = 5) (hc2 : c 2 = m) (hm2 : m ≠ 2) (hm9 : m ≠ 9)
    (step1 : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      eval (readVec R m z) (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) = 0) :
    False := by
  have hQ := multiAffine_evalP hR
  have h7 := degreeOf_seven_of_genericAgree hR h
  obtain ⟨D, hD_def⟩ : ∃ D, D = splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6 :=
    ⟨_, rfl⟩
  obtain ⟨D₂, hD₂_def⟩ : ∃ D, D = splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2 :=
    ⟨_, rfl⟩
  rw [← hD_def] at step1
  have hD : D ≠ 0 := by rw [hD_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h6
  have hD₂ : D₂ ≠ 0 := by rw [hD₂_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h2
  have hD7 : (7 : Fin 8) ∉ D.vars := fun hv ↦ (mem_vars_splitDet (hD_def ▸ hv)).2.1 rfl
  have hD₂7 : (7 : Fin 8) ∉ D₂.vars := fun hv ↦ (mem_vars_splitDet (hD₂_def ▸ hv)).2.1 rfl
  -- Stage I: vary `x₂₄`; `w₂` sweeps out the line.
  have stageI : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      eval (initialOfCoords z).faceLower₁₂₄ D ≠ 0 → ∀ d,
        eval (update (readVec R m z) 5 d) D = 0 := by
    intro z hz hDz
    have hL : ∀ s, (initialOfCoords (update z 9 s)).faceLower₁₂₄ =
        update (initialOfCoords z).faceLower₁₂₄ 6 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    have hV : ∀ s, readVec R m (update z 9 s) = update (readVec R m z) 5
        (solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 6 s)) := by
      intro s
      have hx : (initialOfCoords (update z 9 s)).x₁₂₄ (evalP R) =
          solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 6 s) := by
        rw [Initial.x₁₂₄, hL]
      have hx' : (initialOfCoords (update z 9 s)).x₁₂₃ (evalP R) =
          (initialOfCoords z).x₁₂₃ (evalP R) := by
        rw [Initial.x₁₂₃, Initial.x₁₂₃]
        congr 1
      simp only [readVec, hx, hx']
      funext i
      fin_cases i <;> simp [face, update_of_ne hm9]
    refine eval_update_eq_zero_of_injOn (infinite_update_regular hQ hz 9)
      (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 6 s)) ?_
      fun s hs ↦ ?_
    · intro s hs s' hs' he
      have hr := hs.2.1
      have hr' := hs'.2.1
      rw [hL] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD_def]; exact hDz) hr hr' he
    · rw [← hV]
      exact step1 _ hs
  -- Stage II: vary `x₂`; `w₁` sweeps out the line.
  set H := regPoly (evalP R) * rename c₁₂₄' D * rename c₁₂₃' D₂ with hH_def
  have hgood : ∀ z, eval z H ≠ 0 → (initialOfCoords z).EightSlopeRegular (evalP R) ∧
      eval (initialOfCoords z).faceLower₁₂₄ D ≠ 0 ∧
        eval (initialOfCoords z).faceLower₁₂₃ D₂ ≠ 0 := by
    intro z hz
    rw [hH_def, map_mul, map_mul] at hz
    refine ⟨(eval_regPoly_ne_zero_iff hQ z).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
      ?_, ?_⟩
    · rw [← eval_rename_c₁₂₄' hD7]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    · rw [← eval_rename_c₁₂₃' hD₂7]; exact right_ne_zero_of_mul hz
  have stageII : ∀ z, eval z H ≠ 0 → ∀ a d,
      eval (update (update (readVec R m z) 4 a) 5 d) D = 0 := by
    intro z hz a d
    obtain ⟨-, -, hD₂z⟩ := hgood z hz
    have hL : ∀ s, (initialOfCoords (update z 2 s)).faceLower₁₂₃ =
        update (initialOfCoords z).faceLower₁₂₃ 2 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₃, face, initialOfCoords]
    have hV : ∀ s, update (readVec R m (update z 2 s)) 5 d = update (update (readVec R m z) 5 d) 4
        (solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 2 s)) := by
      intro s
      have hx : (initialOfCoords (update z 2 s)).x₁₂₃ (evalP R) =
          solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 2 s) := by
        rw [Initial.x₁₂₃, hL]
      simp only [readVec, hx]
      funext i
      fin_cases i <;> simp [face, update_of_ne hm2]
    rw [update_comm (by decide : (4 : Fin 8) ≠ 5)]
    refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz 2)
      (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 2 s)) ?_
      (fun s hs ↦ ?_) a
    · intro s hs s' hs' he
      have hr := (hgood _ hs).1.1
      have hr' := (hgood _ hs').1.1
      rw [hL] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD₂_def]; exact hD₂z) hr hr' he
    · rw [← hV]
      exact stageI _ (hgood _ hs).1 (hgood _ hs).2.1 d
  -- The good-locus argument.
  have hH : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((genericAgree_iff hQ).mp h).1
      (rename_ne_zero_of_injective (by decide) hD))
      (rename_ne_zero_of_injective (by decide) hD₂)
  apply hD
  refine eq_zero_of_forall_eval_comp hH {1, 2} hc fun z hz p hp ↦ ?_
  have hp1 : p 1 = z 5 := by rw [hp 1 (by simp), hc1]
  have hp2 : p 2 = z m := by rw [hp 2 (by simp), hc2]
  rw [← stageII z hz (p 4) (p 5)]
  refine evalP_congr_vars (P := D) fun v hv ↦ ?_
  obtain ⟨hv6, hv7, hvR⟩ := mem_vars_splitDet (hD_def ▸ hv)
  have hvR' := hvars hvR
  fin_cases v
  all_goals first
    | (simp [readVec, face, hp1, hp2]; done)
    | exact absurd rfl hv6
    | exact absurd rfl hv7
    | exact absurd hvR' (by decide)

/-- **The cleared upper determinants are nonzero**: over an infinite field, for irreducible
multi-affine `R` with `vars R ⊆ {1,2,4,5,6,7}`, `2, 6 ∈ vars R` and generic agreement,
`Ũ₀ ≠ 0` and `Ũ₁ ≠ 0` (upper faces `top₁`, `top₂`). -/
theorem upperDet_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h : GenericAgree (evalP R)) (hvars : R.vars ⊆ {1, 2, 4, 5, 6, 7})
    (h2 : (2 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) :
    upperDet R 0 ≠ 0 ∧ upperDet R 1 ≠ 0 := by
  have key : ∀ i : Fin 4, upperDet R i = 0 → ∀ z,
      (initialOfCoords z).EightSlopeRegular (evalP R) →
        eval ((initialOfCoords z).upperFace (evalP R) i)
          (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) = 0 := by
    intro i h0 z hz
    have hl := ((eightSlopeRegular_iff _).mp hz).1
    have e := eval_upperDet hR z i fun k ↦ hl _
    rw [h0, map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl _))
  have hread : ∀ (i : Fin 4) (m : Fin 11) (z : Fin 11 → K),
      (∀ v : Fin 8, v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5 →
        (initialOfCoords z).upperFace (evalP R) i v = readVec R m z v) →
      eval (readVec R m z) (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) =
        eval ((initialOfCoords z).upperFace (evalP R) i)
          (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) := by
    intro i m z hiv
    refine evalP_congr_vars fun v hv ↦ (hiv v ?_).symm
    obtain ⟨hv6, hv7, hvR⟩ := mem_vars_splitDet hv
    have hvR' := hvars hvR
    fin_cases v
    all_goals first
      | exact absurd rfl hv6
      | exact absurd rfl hv7
      | exact absurd hvR' (by decide)
      | simp
  refine ⟨fun h0 ↦ upper_core hirr hR h hvars h2 h6 (m := 6) (c := ![0, 5, 6, 1, 2, 3, 4, 7])
      (by decide) rfl rfl (by decide) (by decide) fun z hz ↦ ?_,
    fun h0 ↦ upper_core hirr hR h hvars h2 h6 (m := 8) (c := ![0, 5, 8, 1, 2, 3, 4, 7])
      (by decide) rfl rfl (by decide) (by decide) fun z hz ↦ ?_⟩
  · rw [hread 0 6 z fun v hv ↦ ?_]
    · exact key 0 h0 z hz
    · rcases hv with rfl | rfl | rfl | rfl <;>
        simp [readVec, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords]
  · rw [hread 1 8 z fun v hv ↦ ?_]
    · exact key 1 h0 z hz
    · rcases hv with rfl | rfl | rfl | rfl <;>
        simp [readVec, Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords]

end UpperNe

/-! ## Pencil rigidity at a good point -/

noncomputable section Pencil

variable {K : Type*} [Field K]

/-- The slope polynomial of a multi-affine polynomial is multi-affine. -/
theorem polyMA_slopePoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) : PolyMA (slopePoly R) := by
  intro v
  rw [slopePoly_eq_split hR (t := 6) (by decide)]
  refine (degreeOf_add_le _ _ _).trans
    (max_le (polyMA_splitA₀ R 6 v) ((degreeOf_mul_le _ _ _).trans ?_))
  have h1 := polyMA_splitA₁ R 6 v
  have h6 := (degreeOf_split (R := R) (t := 6) (w := 6) (Or.inl rfl)).2.1
  rw [degreeOf_X]
  by_cases hv : v = 6
  · subst hv; simp [h6]
  · simp only [hv, ↓reduceIte]; omega

/-- The constant polynomial of a multi-affine polynomial is multi-affine. -/
theorem polyMA_constPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) : PolyMA (constPoly R) := by
  intro v
  rw [constPoly_eq_split hR (t := 6) (by decide)]
  refine (degreeOf_add_le _ _ _).trans
    (max_le (polyMA_splitB₀ R 6 v) ((degreeOf_mul_le _ _ _).trans ?_))
  have h1 := polyMA_splitB₁ R 6 v
  have h6 := (degreeOf_split (R := R) (t := 6) (w := 6) (Or.inl rfl)).2.2.2
  rw [degreeOf_X]
  by_cases hv : v = 6
  · subst hv; simp [h6]
  · simp only [hv, ↓reduceIte]; omega

/-- Clearing the agreement `top₁ = top₂` of two upper faces whose position-`6` entries are the
solved values `-β₃/α₃`, `-β₄/α₄`. -/
private theorem cleared_agree {a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' α₃ β₃ α₄ β₄ : K}
    (hα₃ : α₃ ≠ 0) (hα₄ : α₄ ≠ 0)
    (hP₁ : a₀ + a₁ * (-β₃ / α₃) ≠ 0) (hP₂ : a₀' + a₁' * (-β₄ / α₄) ≠ 0)
    (he : -(b₀ + b₁ * (-β₃ / α₃)) / (a₀ + a₁ * (-β₃ / α₃)) =
      -(b₀' + b₁' * (-β₄ / α₄)) / (a₀' + a₁' * (-β₄ / α₄))) :
    β₃ * ((b₁ * a₀' - a₁ * b₀') * α₄ + (a₁ * b₁' - b₁ * a₁') * β₄) =
      α₃ * ((b₀ * a₀' - a₀ * b₀') * α₄ + (a₀ * b₁' - b₀ * a₁') * β₄) := by
  set w₃ := -β₃ / α₃ with hw₃
  set w₄ := -β₄ / α₄ with hw₄
  rw [neg_div, neg_div, neg_inj, div_eq_div_iff hP₁ hP₂] at he
  have h3 : β₃ = -α₃ * w₃ := by rw [hw₃]; field_simp
  have h4 : β₄ = -α₄ * w₄ := by rw [hw₄]; field_simp
  rw [h3, h4]
  linear_combination (-α₃ * α₄) * he

/-- Step 1–2 of the pencil relation, pointwise: moving the plane `(x₃, x₃₄)` of `L₁₃₄, L₂₃₄` to
`(b, e)` at a regular datum, agreement `top₁ = top₂` cleared of denominators. -/
private theorem pencil_pt [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h3 : (3 : Fin 8) ∉ R.vars) (z : Fin 11 → K) (b e : K)
    (hz' : (initialOfCoords (update (update z 3 b) 10 e)).EightSlopeRegular (evalP R)) :
    evalP R (update (planePt (initialOfCoords z).faceLower₁₃₄ (b, e)) 7 0) *
        ((eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitB₁ R 6) *
              eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitA₀ R 6) -
            eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitA₁ R 6) *
              eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitB₀ R 6)) *
            slope (evalP R) (planePt (initialOfCoords z).faceLower₂₃₄ (b, e)) +
          (eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitA₁ R 6) *
              eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitB₁ R 6) -
            eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitB₁ R 6) *
              eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitA₁ R 6)) *
            evalP R (update (planePt (initialOfCoords z).faceLower₂₃₄ (b, e)) 7 0)) =
      slope (evalP R) (planePt (initialOfCoords z).faceLower₁₃₄ (b, e)) *
        ((eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitB₀ R 6) *
              eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitA₀ R 6) -
            eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitA₀ R 6) *
              eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitB₀ R 6)) *
            slope (evalP R) (planePt (initialOfCoords z).faceLower₂₃₄ (b, e)) +
          (eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitA₀ R 6) *
              eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitB₁ R 6) -
            eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitB₀ R 6) *
              eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitA₁ R 6)) *
            evalP R (update (planePt (initialOfCoords z).faceLower₂₃₄ (b, e)) 7 0)) := by
  have hQ := multiAffine_evalP hR
  have h67 : (6 : Fin 8) ≠ 7 := by decide
  have hLf : (initialOfCoords (update (update z 3 b) 10 e)).faceLower₁₃₄ =
      planePt (initialOfCoords z).faceLower₁₃₄ (b, e) := by
    funext i
    fin_cases i <;> simp [Initial.faceLower₁₃₄, face, initialOfCoords, planePt]
  have hLg : (initialOfCoords (update (update z 3 b) 10 e)).faceLower₂₃₄ =
      planePt (initialOfCoords z).faceLower₂₃₄ (b, e) := by
    funext i
    fin_cases i <;> simp [Initial.faceLower₂₃₄, face, initialOfCoords, planePt]
  have hx₁₂₃ : (initialOfCoords (update (update z 3 b) 10 e)).x₁₂₃ (evalP R) =
      (initialOfCoords z).x₁₂₃ (evalP R) := by
    refine solve_congr_vars fun v hv _ ↦ ?_
    fin_cases v
    all_goals first
      | (simp [Initial.faceLower₁₂₃, face, initialOfCoords]; done)
      | exact absurd hv h3
  have hx₁₂₄ : (initialOfCoords (update (update z 3 b) 10 e)).x₁₂₄ (evalP R) =
      (initialOfCoords z).x₁₂₄ (evalP R) := by
    rw [Initial.x₁₂₄, Initial.x₁₂₄]
    congr 1
  have hU1 : (initialOfCoords (update (update z 3 b) 10 e)).faceUpper₁ (evalP R) =
      update ((initialOfCoords z).faceUpper₁ (evalP R)) 6
        (solve (evalP R) (planePt (initialOfCoords z).faceLower₁₃₄ (b, e))) := by
    rw [Initial.faceUpper₁, hx₁₂₃, hx₁₂₄, Initial.x₁₃₄, hLf]
    funext i
    fin_cases i <;> simp [face, initialOfCoords, Initial.faceUpper₁]
  have hU2 : (initialOfCoords (update (update z 3 b) 10 e)).faceUpper₂ (evalP R) =
      update ((initialOfCoords z).faceUpper₂ (evalP R)) 6
        (solve (evalP R) (planePt (initialOfCoords z).faceLower₂₃₄ (b, e))) := by
    rw [Initial.faceUpper₂, hx₁₂₃, hx₁₂₄, Initial.x₂₃₄, hLg]
    funext i
    fin_cases i <;> simp [face, initialOfCoords, Initial.faceUpper₂]
  have hα₃ := hz'.2.2.1
  have hα₄ := hz'.2.2.2.1
  rw [hLf] at hα₃
  rw [hLg] at hα₄
  have hag := (agree_of_genericAgree hQ h _ hz').1
  have hs1 := hz'.2.2.2.2.1
  have hs2 := hz'.2.2.2.2.2.1
  unfold Initial.top₁ Initial.top₂ at hag
  rw [hU1, hU2] at hag
  rw [hU1, slope_update_split hR h67] at hs1
  rw [hU2, slope_update_split hR h67] at hs2
  rw [solve_update_split hR h67, solve_update_split hR h67] at hag
  simp only [solve] at hag hs1 hs2
  exact cleared_agree hα₃ hα₄ hs1 hs2 hag

/-- **The pencil relation at a good point**: for multi-affine `R` with generic agreement over an
infinite field and `3 ∉ vars R`, at a regular `z` where `D₂, D₆` do not vanish at
`f = L₁₃₄(z)`, `D₆` does not vanish at `g = L₂₃₄(z)` and the cleared upper determinants
`Ũ₀, Ũ₁` do not vanish, the plane kernels are proportional:
`K_f(s,s') K_g(t,t') = K_f(t,t') K_g(s,s')`. -/
theorem kern_cross_of_good [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h3 : (3 : Fin 8) ∉ R.vars) {z : Fin 11 → K}
    (hz : (initialOfCoords z).EightSlopeRegular (evalP R))
    (hf2 : eval (initialOfCoords z).faceLower₁₃₄
      (splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2) ≠ 0)
    (hf6 : eval (initialOfCoords z).faceLower₁₃₄
      (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) ≠ 0)
    (hg6 : eval (initialOfCoords z).faceLower₂₃₄
      (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) ≠ 0)
    (hU₀ : eval z (upperDet R 0) ≠ 0) (hU₁ : eval z (upperDet R 1) ≠ 0) (s s' t t' : K × K) :
    kern R (initialOfCoords z).faceLower₁₃₄ s s' * kern R (initialOfCoords z).faceLower₂₃₄ t t' =
      kern R (initialOfCoords z).faceLower₁₃₄ t t' *
        kern R (initialOfCoords z).faceLower₂₃₄ s s' := by
  have hQ := multiAffine_evalP hR
  have hl := ((eightSlopeRegular_iff _).mp hz).1
  -- `D₆` at the two upper faces.
  have hDU₁ : eval ((initialOfCoords z).faceUpper₁ (evalP R))
      (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) ≠ 0 := by
    intro h0
    apply hU₀
    rw [eval_upperDet hR z 0 fun k ↦ hl _]
    simp only [Initial.upperFace, Matrix.cons_val_zero]
    rw [h0, mul_zero]
  have hDU₂ : eval ((initialOfCoords z).faceUpper₂ (evalP R))
      (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) ≠ 0 := by
    intro h0
    apply hU₁
    rw [eval_upperDet hR z 1 fun k ↦ hl _]
    simp only [Initial.upperFace, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h0, mul_zero]
  have hpt := fun b e hz' ↦ pencil_pt hR h h3 z b e hz'
  simp only [map_sub, map_mul] at hDU₁ hDU₂
  set f := (initialOfCoords z).faceLower₁₃₄ with hf
  set g := (initialOfCoords z).faceLower₂₃₄ with hg
  set a₀ := eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitA₀ R 6) with ha₀
  set a₁ := eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitA₁ R 6) with ha₁
  set b₀ := eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitB₀ R 6) with hb₀
  set b₁ := eval ((initialOfCoords z).faceUpper₁ (evalP R)) (splitB₁ R 6) with hb₁
  set a₀' := eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitA₀ R 6) with ha₀'
  set a₁' := eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitA₁ R 6) with ha₁'
  set b₀' := eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitB₀ R 6) with hb₀'
  set b₁' := eval ((initialOfCoords z).faceUpper₂ (evalP R)) (splitB₁ R 6) with hb₁'
  -- The face polynomials on the plane.
  have hes : ∀ (p : Fin 8 → K) (y : Fin 8 → K),
      eval y (planeSub p (slopePoly R)) = slope (evalP R) (planePt p (y 2, y 6)) := by
    intro p y; rw [eval_planeSub, eval_slopePoly]
  have hec : ∀ (p : Fin 8 → K) (y : Fin 8 → K),
      eval y (planeSub p (constPoly R)) = evalP R (update (planePt p (y 2, y 6)) 7 0) := by
    intro p y; rw [eval_planeSub, eval_constPoly]
  -- The plane restriction of the regularity polynomial.
  set rr : MvPolynomial (Fin 8) K := aeval (fun k : Fin 11 ↦
    if k = 3 then X 2 else if k = 10 then X 6 else C (z k)) (regPoly (evalP R)) with hrr
  have hrr_eval : ∀ y : Fin 8 → K,
      eval y rr = eval (update (update z 3 (y 2)) 10 (y 6)) (regPoly (evalP R)) := by
    intro y
    rw [hrr, eval_aeval_eq]
    refine congrArg (fun x ↦ eval x (regPoly (evalP R))) (funext fun k ↦ ?_)
    by_cases h3k : k = 3
    · subst h3k; simp
    by_cases h10 : k = 10
    · subst h10; simp
    · simp [h3k, h10]
  have hrr0 : rr ≠ 0 := by
    intro h0
    have := hrr_eval (fun k ↦ if k = 2 then z 3 else z 10)
    rw [h0, map_zero] at this
    simp only [↓reduceIte, (by decide : (6 : Fin 8) ≠ 2), update_eq_self] at this
    exact (eval_regPoly_ne_zero_iff hQ z).mpr hz this.symm
  -- Step 2: the cleared agreement as a polynomial identity on the plane.
  have hrel : planeSub f (constPoly R) *
        (C (b₁ * a₀' - a₁ * b₀') * planeSub g (slopePoly R) +
          C (a₁ * b₁' - b₁ * a₁') * planeSub g (constPoly R)) =
      planeSub f (slopePoly R) *
        (C (b₀ * a₀' - a₀ * b₀') * planeSub g (slopePoly R) +
          C (a₀ * b₁' - b₀ * a₁') * planeSub g (constPoly R)) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hrr0 fun y hy ↦ ?_
    rw [hrr_eval] at hy
    have := hpt (y 2) (y 6) ((eval_regPoly_ne_zero_iff hQ _).mp hy)
    simp only [map_sub, map_mul, map_add, eval_C, hes, hec]
    linear_combination this
  -- Wronskians.
  have hW6g : wronsk 6 (planeSub g (slopePoly R)) (planeSub g (constPoly R)) ≠ 0 := by
    rw [wronsk_six_planeSub hR]; exact planeSub_ne_zero hg6
  have hW6f : wronsk 6 (planeSub f (slopePoly R)) (planeSub f (constPoly R)) ≠ 0 := by
    rw [wronsk_six_planeSub hR]; exact planeSub_ne_zero hf6
  have hW2f : wronsk 2 (planeSub f (slopePoly R)) (planeSub f (constPoly R)) ≠ 0 := by
    rw [wronsk_two_planeSub hR]; exact planeSub_ne_zero hf2
  have hαf0 : planeSub f (slopePoly R) ≠ 0 := by
    intro h0; apply hW2f; rw [h0]; simp [wronsk]
  -- Step 3: the left factor is nonzero.
  have hdet : (b₁ * a₀' - a₁ * b₀') * (a₀ * b₁' - b₀ * a₁') -
      (a₁ * b₁' - b₁ * a₁') * (b₀ * a₀' - a₀ * b₀') ≠ 0 := by
    have e : (b₁ * a₀' - a₁ * b₀') * (a₀ * b₁' - b₀ * a₁') -
        (a₁ * b₁' - b₁ * a₁') * (b₀ * a₀' - a₀ * b₀') =
        (a₀ * b₁ - a₁ * b₀) * (a₀' * b₁' - a₁' * b₀') := by ring
    rw [e]
    exact mul_ne_zero hDU₁ hDU₂
  have hγ0 : C (b₁ * a₀' - a₁ * b₀') * planeSub g (slopePoly R) +
      C (a₁ * b₁' - b₁ * a₁') * planeSub g (constPoly R) ≠ 0 := by
    intro h0
    have h1 : b₁ * a₀' - a₁ * b₀' = 0 ∧ a₁ * b₁' - b₁ * a₁' = 0 := by
      by_contra hne
      exact hW6g (wronsk_eq_zero_of_lin (not_and_or.mp hne) h0)
    have hδ0 : C (b₀ * a₀' - a₀ * b₀') * planeSub g (slopePoly R) +
        C (a₀ * b₁' - b₀ * a₁') * planeSub g (constPoly R) = 0 := by
      have : planeSub f (slopePoly R) * (C (b₀ * a₀' - a₀ * b₀') * planeSub g (slopePoly R) +
          C (a₀ * b₁' - b₀ * a₁') * planeSub g (constPoly R)) = 0 := by
        rw [← hrel, h0, mul_zero]
      exact (mul_eq_zero.mp this).resolve_left hαf0
    have h2 : b₀ * a₀' - a₀ * b₀' = 0 ∧ a₀ * b₁' - b₀ * a₁' = 0 := by
      by_contra hne
      exact hW6g (wronsk_eq_zero_of_lin (not_and_or.mp hne) hδ0)
    apply hdet
    rw [h1.1, h1.2, h2.1, h2.2]
    ring
  -- Step 4: the plane lemma.
  have hPf := planeMA_planeSub (polyMA_slopePoly hR) f
  have hPf' := planeMA_planeSub (polyMA_constPoly hR) f
  have hPg := planeMA_planeSub (polyMA_slopePoly hR) g
  have hPg' := planeMA_planeSub (polyMA_constPoly hR) g
  obtain ⟨κ, hκ, hγκ, hδκ⟩ := plane_eq_of_mul_eq hPf hPf' (hPg.lin hPg' _ _) (hPg.lin hPg' _ _)
    hW2f hW6f hγ0 hrel
  have hy : ∀ p : K × K, ((planePt (0 : Fin 8 → K) p) 2, (planePt (0 : Fin 8 → K) p) 6) = p := by
    intro p; simp [planePt]
  have rel1 : ∀ p : K × K, κ * slope (evalP R) (planePt f p) =
      (b₁ * a₀' - a₁ * b₀') * slope (evalP R) (planePt g p) +
        (a₁ * b₁' - b₁ * a₁') * evalP R (update (planePt g p) 7 0) := by
    intro p
    have := congrArg (MvPolynomial.eval (planePt 0 p)) hγκ
    simp only [map_add, map_mul, eval_C, hes, hec, hy] at this
    linear_combination -this
  have rel2 : ∀ p : K × K, κ * evalP R (update (planePt f p) 7 0) =
      (b₀ * a₀' - a₀ * b₀') * slope (evalP R) (planePt g p) +
        (a₀ * b₁' - b₀ * a₁') * evalP R (update (planePt g p) 7 0) := by
    intro p
    have := congrArg (MvPolynomial.eval (planePt 0 p)) hδκ
    simp only [map_add, map_mul, eval_C, hes, hec, hy] at this
    linear_combination -this
  have hK : ∀ p p' : K × K, κ ^ 2 * kern R f p p' =
      ((b₁ * a₀' - a₁ * b₀') * (a₀ * b₁' - b₀ * a₁') -
        (a₁ * b₁' - b₁ * a₁') * (b₀ * a₀' - a₀ * b₀')) * kern R g p p' := by
    intro p p'
    simp only [kern]
    linear_combination (κ * evalP R (update (planePt f p') 7 0)) * rel1 p +
      ((b₁ * a₀' - a₁ * b₀') * slope (evalP R) (planePt g p) +
        (a₁ * b₁' - b₁ * a₁') * evalP R (update (planePt g p) 7 0)) * rel2 p' -
      (κ * slope (evalP R) (planePt f p')) * rel2 p -
      ((b₀ * a₀' - a₀ * b₀') * slope (evalP R) (planePt g p) +
        (a₀ * b₁' - b₀ * a₁') * evalP R (update (planePt g p) 7 0)) * rel1 p'
  apply mul_left_cancel₀ (pow_ne_zero 2 hκ)
  linear_combination (kern R g t t') * hK s s' - (kern R g s s') * hK t t'

end Pencil

/-! ## Pencil rigidity -/

noncomputable section PencilAll

variable {K : Type*} [Field K]

/-- Substitution of the face `z ∘ c` with plane entries `p` into a polynomial on `Fin 8`. -/
private def facePoly (c : Fin 8 → Fin 11) (p : K × K) (Q : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 11) K :=
  aeval (fun k : Fin 8 ↦ if k = 2 then C p.1 else if k = 6 then C p.2 else X (c k)) Q

private theorem eval_facePoly (c : Fin 8 → Fin 11) (p : K × K) (Q : MvPolynomial (Fin 8) K)
    (z : Fin 11 → K) : eval z (facePoly c p Q) = eval (planePt (z ∘ c) p) Q := by
  rw [facePoly, eval_aeval_eq]
  refine congrArg (fun x ↦ eval x Q) (funext fun k ↦ ?_)
  by_cases h6 : k = 6
  · subst h6; simp [planePt]
  by_cases h2 : k = 2
  · subst h2; simp [planePt]
  · simp [planePt, h2, h6]

/-- The plane kernel of the face `z ∘ c` as a polynomial in `z`. -/
private def kernPoly (R : MvPolynomial (Fin 8) K) (c : Fin 8 → Fin 11) (p p' : K × K) :
    MvPolynomial (Fin 11) K :=
  facePoly c p (slopePoly R) * facePoly c p' (constPoly R) -
    facePoly c p (constPoly R) * facePoly c p' (slopePoly R)

private theorem eval_kernPoly (R : MvPolynomial (Fin 8) K) (c : Fin 8 → Fin 11) (p p' : K × K)
    (z : Fin 11 → K) : eval z (kernPoly R c p p') = kern R (z ∘ c) p p' := by
  simp only [kernPoly, map_sub, map_mul, eval_facePoly, eval_slopePoly, eval_constPoly, kern]

private def c₁₃₄' : Fin 8 → Fin 11 := ![0, 1, 3, 4, 6, 7, 10, 2]

private def c₂₃₄' : Fin 8 → Fin 11 := ![0, 2, 3, 4, 8, 9, 10, 1]

private theorem eval_rename_c₁₃₄' {P : MvPolynomial (Fin 8) K} (hP : (7 : Fin 8) ∉ P.vars)
    (z : Fin 11 → K) : eval z (rename c₁₃₄' P) = eval (initialOfCoords z).faceLower₁₃₄ P := by
  refine eval_rename_of_eq fun v hv ↦ ?_
  fin_cases v
  all_goals first
    | (simp [c₁₃₄', Initial.faceLower₁₃₄, face, initialOfCoords]; done)
    | exact absurd hv hP

private theorem eval_rename_c₂₃₄' {P : MvPolynomial (Fin 8) K} (hP : (7 : Fin 8) ∉ P.vars)
    (z : Fin 11 → K) : eval z (rename c₂₃₄' P) = eval (initialOfCoords z).faceLower₂₃₄ P := by
  refine eval_rename_of_eq fun v hv ↦ ?_
  fin_cases v
  all_goals first
    | (simp [c₂₃₄', Initial.faceLower₂₃₄, face, initialOfCoords]; done)
    | exact absurd hv hP

set_option maxHeartbeats 800000 in
/-- **Pencil rigidity**: over an infinite field, for irreducible multi-affine `R` with generic
agreement, `vars R ⊆ {1,2,4,5,6,7}` and `2, 6 ∈ vars R`, the plane kernels of any two faces are
proportional: `K_f(s,s') K_g(t,t') = K_f(t,t') K_g(s,s')`. -/
theorem kern_cross [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h : GenericAgree (evalP R)) (hvars : R.vars ⊆ {1, 2, 4, 5, 6, 7})
    (h2 : (2 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) (f g : Fin 8 → K)
    (s s' t t' : K × K) :
    kern R f s s' * kern R g t t' = kern R f t t' * kern R g s s' := by
  have hQ := multiAffine_evalP hR
  have h7 := degreeOf_seven_of_genericAgree hR h
  have h3 : (3 : Fin 8) ∉ R.vars := fun h3 ↦ absurd (hvars h3) (by decide)
  have hD₂ := splitDet_ne_zero hirr hR h7 (by decide : (2 : Fin 8) ≠ 7) h2
  have hD₆ := splitDet_ne_zero hirr hR h7 (by decide : (6 : Fin 8) ≠ 7) h6
  have hD₂7 : (7 : Fin 8) ∉ (splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2).vars :=
    fun hv ↦ (mem_vars_splitDet hv).2.1 rfl
  have hD₆7 : (7 : Fin 8) ∉ (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6).vars :=
    fun hv ↦ (mem_vars_splitDet hv).2.1 rfl
  obtain ⟨hU₀, hU₁⟩ := upperDet_ne_zero hirr hR h hvars h2 h6
  -- The kernel reads only positions `1, 4, 5`.
  have hcongr : ∀ (p q : Fin 8 → K), p 1 = q 1 → p 4 = q 4 → p 5 = q 5 →
      ∀ r r' : K × K, kern R p r r' = kern R q r r' := by
    intro p q e1 e4 e5 r r'
    refine kern_congr_vars (fun v hv hv2 hv6 hv7 ↦ ?_) r r'
    have hv' := hvars hv
    fin_cases v
    all_goals first
      | exact e1
      | exact e4
      | exact e5
      | exact absurd rfl hv2
      | exact absurd rfl hv6
      | exact absurd rfl hv7
      | exact absurd hv' (by decide)
  set H := regPoly (evalP R) *
    rename c₁₃₄' (splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2) *
    rename c₁₃₄' (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) *
    rename c₂₃₄' (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) *
    upperDet R 0 * upperDet R 1 with hH_def
  have hH : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      ((genericAgree_iff hQ).mp h).1
      (rename_ne_zero_of_injective (by decide) hD₂))
      (rename_ne_zero_of_injective (by decide) hD₆))
      (rename_ne_zero_of_injective (by decide) hD₆)) hU₀) hU₁
  have hΦ : kernPoly R c₁₃₄' s s' * kernPoly R c₂₃₄' t t' -
      kernPoly R c₁₃₄' t t' * kernPoly R c₂₃₄' s s' = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hH fun z hz ↦ ?_
    rw [hH_def] at hz
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨⟨hzr, hz2⟩, hz6⟩, hz6'⟩, hz0⟩, hz1⟩ := hz
    rw [eval_rename_c₁₃₄' hD₂7] at hz2
    rw [eval_rename_c₁₃₄' hD₆7] at hz6
    rw [eval_rename_c₂₃₄' hD₆7] at hz6'
    have key := kern_cross_of_good hR h h3 ((eval_regPoly_ne_zero_iff hQ z).mp hzr) hz2 hz6 hz6'
      hz0 hz1 s s' t t'
    have hk1 : ∀ r r' : K × K, kern R (z ∘ c₁₃₄') r r' =
        kern R (initialOfCoords z).faceLower₁₃₄ r r' :=
      hcongr _ _ (by simp [c₁₃₄', Initial.faceLower₁₃₄, face, initialOfCoords])
        (by simp [c₁₃₄', Initial.faceLower₁₃₄, face, initialOfCoords])
        (by simp [c₁₃₄', Initial.faceLower₁₃₄, face, initialOfCoords])
    have hk2 : ∀ r r' : K × K, kern R (z ∘ c₂₃₄') r r' =
        kern R (initialOfCoords z).faceLower₂₃₄ r r' :=
      hcongr _ _ (by simp [c₂₃₄', Initial.faceLower₂₃₄, face, initialOfCoords])
        (by simp [c₂₃₄', Initial.faceLower₂₃₄, face, initialOfCoords])
        (by simp [c₂₃₄', Initial.faceLower₂₃₄, face, initialOfCoords])
    simp only [map_sub, map_mul, eval_kernPoly, hk1, hk2]
    linear_combination key
  set z₀ : Fin 11 → K := fun j ↦ if j = 1 then f 1 else if j = 6 then f 4 else if j = 7 then f 5
    else if j = 2 then g 1 else if j = 8 then g 4 else if j = 9 then g 5 else 0 with hz₀
  have := congrArg (MvPolynomial.eval z₀) hΦ
  simp only [map_sub, map_mul, map_zero, eval_kernPoly] at this
  have hk1 : ∀ r r' : K × K, kern R (z₀ ∘ c₁₃₄') r r' = kern R f r r' :=
    hcongr _ _ (by simp [hz₀, c₁₃₄']) (by simp [hz₀, c₁₃₄']) (by simp [hz₀, c₁₃₄'])
  have hk2 : ∀ r r' : K × K, kern R (z₀ ∘ c₂₃₄') r r' = kern R g r r' :=
    hcongr _ _ (by simp [hz₀, c₂₃₄']) (by simp [hz₀, c₂₃₄']) (by simp [hz₀, c₂₃₄'])
  simp only [hk1, hk2] at this
  linear_combination this

end PencilAll

/-! ## The flattening exclusion -/

noncomputable section Exclusion

variable {K : Type*} [Field K]

/-- The kernel is affine in the position-`6` entry of its first plane point. -/
theorem kern_left_affine {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (q : Fin 8 → K)
    (b e : K) (p' : K × K) :
    kern R q (b, e) p' =
      (eval (update q 2 b) (splitA₀ R 6) + eval (update q 2 b) (splitA₁ R 6) * e) *
          evalP R (update (planePt q p') 7 0) -
        (eval (update q 2 b) (splitB₀ R 6) + eval (update q 2 b) (splitB₁ R 6) * e) *
          slope (evalP R) (planePt q p') := by
  have h67 : (6 : Fin 8) ≠ 7 := by decide
  have e1 : slope (evalP R) (planePt q (b, e)) =
      eval (update q 2 b) (splitA₀ R 6) + eval (update q 2 b) (splitA₁ R 6) * e :=
    slope_update_split hR h67 _ _
  have e2 : evalP R (update (planePt q (b, e)) 7 0) =
      eval (update q 2 b) (splitB₀ R 6) + eval (update q 2 b) (splitB₁ R 6) * e :=
    const_update_split hR h67 _ _
  rw [kern, e1, e2]

private theorem affine_kern_zero {a₀ a₁ b₀ b₁ α β x y : K} (hxy : x ≠ y)
    (hx : (a₀ + a₁ * x) * β - (b₀ + b₁ * x) * α = 0)
    (hy : (a₀ + a₁ * y) * β - (b₀ + b₁ * y) * α = 0) (e : K) :
    (a₀ + a₁ * e) * β - (b₀ + b₁ * e) * α = 0 := by
  have hc : (a₁ * β - b₁ * α) * (x - y) = 0 := by linear_combination hx - hy
  have hc1 := (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hxy)
  linear_combination hx + (e - x) * hc1

private theorem final_alg {a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' w : K}
    (hd : a₀ * b₁ - a₁ * b₀ ≠ 0) (hd' : a₀' * b₁' - a₁' * b₀' ≠ 0)
    (h0 : (a₀ + a₁ * 0) * (b₀' + b₁' * w) - (b₀ + b₁ * 0) * (a₀' + a₁' * w) = 0)
    (h1 : (a₀ + a₁ * 1) * (b₀' + b₁' * w) - (b₀ + b₁ * 1) * (a₀' + a₁' * w) = 0) : False := by
  have hβ : (a₀ * b₁ - a₁ * b₀) * (b₀' + b₁' * w) = 0 := by
    linear_combination b₁ * h0 - b₀ * (h1 - h0)
  have hα : (a₀ * b₁ - a₁ * b₀) * (a₀' + a₁' * w) = 0 := by
    linear_combination a₁ * h0 - a₀ * (h1 - h0)
  have hβ0 := (mul_eq_zero.mp hβ).resolve_left hd
  have hα0 := (mul_eq_zero.mp hα).resolve_left hd
  exact hd' (by linear_combination b₁' * hα0 - a₁' * hβ0)

set_option maxHeartbeats 1600000 in
/-- **Flattening exclusion**: over an infinite field, no irreducible multi-affine `R` with
`vars R ⊆ {1,2,4,5,6,7}` and `1, 2, 6 ∈ vars R` has generic agreement. Excludes the supports
`{1,2,6,7} ⊆ S ⊆ {1,2,4,5,6,7}`. Scope: one family of supports; the support `{1,…,7}` stays
open; not an N2 classification, not O2, not BHCC. -/
theorem not_genericAgree_of_flatten [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars ⊆ {1, 2, 4, 5, 6, 7})
    (h1 : (1 : Fin 8) ∈ R.vars) (h2 : (2 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) :
    ¬ GenericAgree (evalP R) := by
  intro h
  have hQ := multiAffine_evalP hR
  have h7 := degreeOf_seven_of_genericAgree hR h
  have h67 : (6 : Fin 8) ≠ 7 := by decide
  obtain ⟨D, hD_def⟩ : ∃ D, D = splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6 :=
    ⟨_, rfl⟩
  obtain ⟨D₁, hD₁_def⟩ : ∃ D, D = splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1 :=
    ⟨_, rfl⟩
  have hD : D ≠ 0 := by rw [hD_def]; exact splitDet_ne_zero hirr hR h7 h67 h6
  have hD₁ : D₁ ≠ 0 := by rw [hD₁_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h1
  have hD₁7 : (7 : Fin 8) ∉ D₁.vars := fun hv ↦ (mem_vars_splitDet (hD₁_def ▸ hv)).2.1 rfl
  obtain ⟨g₀, hg₀⟩ := exists_eval_ne_zero_iff.mpr hD
  -- The univariate restrictions `δ_k` of `D₆` along position `2`.
  set δ : Fin 11 → MvPolynomial (Fin 11) K := fun k ↦
    aeval (fun v : Fin 8 ↦ if v = 2 then X k else C (g₀ v)) D with hδ
  have hδ_eval : ∀ k z, eval z (δ k) = eval (update g₀ 2 (z k)) D := by
    intro k z
    rw [hδ, eval_aeval_eq]
    refine congrArg (fun x ↦ eval x D) (funext fun v ↦ ?_)
    by_cases hv : v = 2
    · subst hv; simp
    · simp [hv]
  have hδ0 : ∀ k, δ k ≠ 0 := by
    intro k h0
    have := hδ_eval k (fun _ ↦ g₀ 2)
    rw [h0, map_zero, update_eq_self] at this
    exact hg₀ this.symm
  obtain ⟨hU₀, -⟩ := upperDet_ne_zero hirr hR h hvars h2 h6
  set H := regPoly (evalP R) * rename c₁₃₄' D₁ * upperDet R 0 * δ 6 * δ 8 with hH_def
  have hH : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((genericAgree_iff hQ).mp h).1
      (rename_ne_zero_of_injective (by decide) hD₁)) hU₀) (hδ0 6)) (hδ0 8)
  have hgood : ∀ z, eval z H ≠ 0 → (initialOfCoords z).EightSlopeRegular (evalP R) ∧
      eval (initialOfCoords z).faceLower₁₃₄ D₁ ≠ 0 ∧ eval z (upperDet R 0) ≠ 0 ∧
      eval z (δ 6) ≠ 0 ∧ eval z (δ 8) ≠ 0 := by
    intro z hz
    rw [hH_def] at hz
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨hzr, hz1⟩, hzU⟩, hz6⟩, hz8⟩ := hz
    rw [eval_rename_c₁₃₄' hD₁7] at hz1
    exact ⟨(eval_regPoly_ne_zero_iff hQ z).mp hzr, hz1, hzU, hz6, hz8⟩
  -- (i) The kernel of `g₀` vanishes at the plane points of `top₁` and `top₂`.
  have stepi : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      eval z (upperDet R 0) ≠ 0 →
      kern R g₀ (z 6, (initialOfCoords z).x₁₃₄ (evalP R))
        (z 8, (initialOfCoords z).x₂₃₄ (evalP R)) = 0 := by
    intro z hz hU
    have hl := ((eightSlopeRegular_iff _).mp hz).1
    set P := (initialOfCoords z).faceUpper₁ (evalP R) with hP
    have hPs : planePt P (z 6, (initialOfCoords z).x₁₃₄ (evalP R)) = P := by
      funext i
      fin_cases i <;> simp [planePt, hP, Initial.faceUpper₁, face, initialOfCoords]
    have hP2 : ∀ v ∈ R.vars, v ≠ 7 →
        planePt P (z 8, (initialOfCoords z).x₂₃₄ (evalP R)) v =
          (initialOfCoords z).faceUpper₂ (evalP R) v := by
      intro v hv hv7
      have hv' := hvars hv
      fin_cases v
      all_goals first
        | (simp [planePt, hP, Initial.faceUpper₁, Initial.faceUpper₂, face, initialOfCoords];
            done)
        | exact absurd rfl hv7
        | exact absurd hv' (by decide)
    have hs := kern_eq_zero_iff (R := R) (f := P) (s := (z 6, (initialOfCoords z).x₁₃₄ (evalP R)))
      (s' := (z 8, (initialOfCoords z).x₂₃₄ (evalP R))) (by rw [hPs]; exact hz.2.2.2.2.1)
      (by rw [slope_congr_vars hP2]; exact hz.2.2.2.2.2.1)
    have hK0 := hs.mpr (by
      rw [hPs, solve_congr_vars hP2]
      exact (agree_of_genericAgree hQ h _ hz).1)
    have hKt : kern R P (z 6, 0) (z 6, 1) ≠ 0 := by
      rw [kern_same_b hR]
      have hupd : update P 2 (z 6) = P := by
        rw [update_eq_self_iff]
        simp [hP, Initial.faceUpper₁, face, initialOfCoords]
      rw [hupd, sub_zero, one_mul]
      intro h0
      apply hU
      rw [eval_upperDet hR z 0 fun k ↦ hl _]
      simp only [Initial.upperFace, Matrix.cons_val_zero]
      rw [← hP, h0, mul_zero]
    have := kern_cross hirr hR h hvars h2 h6 P g₀ (z 6, (initialOfCoords z).x₁₃₄ (evalP R))
      (z 8, (initialOfCoords z).x₂₃₄ (evalP R)) (z 6, 0) (z 6, 1)
    rw [hK0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hKt
  -- (ii) Varying `x₁` moves `w₃` injectively: the kernel vanishes along the whole line.
  have stepii : ∀ z, eval z H ≠ 0 → ∀ e : K,
      kern R g₀ (z 6, e) (z 8, (initialOfCoords z).x₂₃₄ (evalP R)) = 0 := by
    intro z hz
    have hL : ∀ s, (initialOfCoords (update z 1 s)).faceLower₁₃₄ =
        update (initialOfCoords z).faceLower₁₃₄ 1 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₃₄, face, initialOfCoords]
    have hx₂₃₄ : ∀ s, (initialOfCoords (update z 1 s)).x₂₃₄ (evalP R) =
        (initialOfCoords z).x₂₃₄ (evalP R) := by
      intro s
      rw [Initial.x₂₃₄, Initial.x₂₃₄]
      congr 1
    have hS := infinite_update_eval_ne_zero hz 1
    have hφ : Set.InjOn (fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₃₄ 1 s))
        {s : K | eval (update z 1 s) H ≠ 0} := by
      intro s hs s' hs' he
      have hr := (hgood _ hs).1.2.2.1
      have hr' := (hgood _ hs').1.2.2.1
      rw [hL] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD₁_def]; exact (hgood z hz).2.1)
        hr hr' he
    have hzero : ∀ s ∈ {s : K | eval (update z 1 s) H ≠ 0},
        kern R g₀ (z 6, solve (evalP R) (update (initialOfCoords z).faceLower₁₃₄ 1 s))
          (z 8, (initialOfCoords z).x₂₃₄ (evalP R)) = 0 := by
      intro s hs
      have := stepi _ (hgood _ hs).1 (hgood _ hs).2.2.1
      rw [Initial.x₁₃₄, hL, hx₂₃₄] at this
      simpa using this
    obtain ⟨_, ⟨s₁, hs₁, rfl⟩, _, ⟨s₂, hs₂, rfl⟩, hne⟩ := (hS.image hφ).nontrivial
    intro e
    have e1 := hzero s₁ hs₁
    have e2 := hzero s₂ hs₂
    rw [kern_left_affine hR] at e1 e2 ⊢
    exact affine_kern_zero hne e1 e2 e
  -- (iii) A good point gives a common zero of a nondegenerate pair: contradiction.
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hH
  obtain ⟨-, -, -, hz6, hz8⟩ := hgood z hz
  rw [hδ_eval, hD_def, map_sub, map_mul, map_mul] at hz6 hz8
  have e0 := stepii z hz 0
  have e1 := stepii z hz 1
  have hα' : slope (evalP R) (planePt g₀ (z 8, (initialOfCoords z).x₂₃₄ (evalP R))) =
      eval (update g₀ 2 (z 8)) (splitA₀ R 6) +
        eval (update g₀ 2 (z 8)) (splitA₁ R 6) * (initialOfCoords z).x₂₃₄ (evalP R) :=
    slope_update_split hR h67 _ _
  have hβ' : evalP R (update (planePt g₀ (z 8, (initialOfCoords z).x₂₃₄ (evalP R))) 7 0) =
      eval (update g₀ 2 (z 8)) (splitB₀ R 6) +
        eval (update g₀ 2 (z 8)) (splitB₁ R 6) * (initialOfCoords z).x₂₃₄ (evalP R) :=
    const_update_split hR h67 _ _
  rw [kern_left_affine hR, hα', hβ'] at e0 e1
  exact final_alg hz6 hz8 e0 e1

/-- **The support `{1,2,4,5,6,7}` is excluded** (over an infinite field, for irreducible
multi-affine `R`). Not an N2 classification. -/
theorem not_genericAgree_vars_124567 [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 4, 5, 6, 7}) :
    ¬ GenericAgree (evalP R) :=
  not_genericAgree_of_flatten hirr hR hvars.le (by rw [hvars]; decide) (by rw [hvars]; decide)
    (by rw [hvars]; decide)

/-- **Reversed flattening exclusion**: over an infinite field, no irreducible multi-affine `R`
with `vars R ⊆ {2,3,4,5,6,7}` and `2, 3, 4 ∈ vars R` has generic agreement (image of
`not_genericAgree_of_flatten` under the reversal `ρ = Symmetry.gen 2`). Not an N2
classification. -/
theorem not_genericAgree_of_flatten_rev [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars ⊆ {2, 3, 4, 5, 6, 7})
    (h2 : (2 : Fin 8) ∈ R.vars) (h3 : (3 : Fin 8) ∈ R.vars) (h4 : (4 : Fin 8) ∈ R.vars) :
    ¬ GenericAgree (evalP R) := by
  intro h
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
  have hvars' : R'.vars ⊆ {1, 2, 4, 5, 6, 7} := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_vars_rename ρ R hv
    have hi' := hvars hi
    fin_cases i
    all_goals first
      | exact absurd hi' (by decide)
      | decide
  have hev : evalP R' = fun f ↦ evalP R (f ∘ Symmetry.gen 2) := by
    funext f
    rw [evalP, hR'_def, eval_rename]
    rfl
  have h' : GenericAgree (evalP R') := by
    rw [hev]
    exact (genericAgree_comp_gen_two_iff (evalP R)).mpr h
  exact not_genericAgree_of_flatten hirr' hR' hvars' (hmem 3 h3) (hmem 2 h2) (hmem 4 h4) h'

/-- **The support `{2,3,4,5,6,7}` is excluded** (over an infinite field, for irreducible
multi-affine `R`). Not an N2 classification. -/
theorem not_genericAgree_vars_234567 [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {2, 3, 4, 5, 6, 7}) :
    ¬ GenericAgree (evalP R) :=
  not_genericAgree_of_flatten_rev hirr hR hvars.le (by rw [hvars]; decide)
    (by rw [hvars]; decide) (by rw [hvars]; decide)

end Exclusion

end IntegrableSystems.CubeType
