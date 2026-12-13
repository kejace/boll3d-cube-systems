module

public import IntegrableSystems.Classification.CubeTypeU0BaseSlope
public import IntegrableSystems.Classification.CubeTypeN2T1

/-!
# Slope reduction: the pole case `s₄ ≠ 0`, `s₅ = 0`

Blueprint chapter `Classification_CubeTypeU0Slope46`.

The slope is normalised to
`slopePoly R = S = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 + C s₇`
(`s₄ = 1`, `s₅ = 0`). Write `B = constPoly R` and `D₅ = bsDiff 5 B`. The pivot solves the lower
slope `A₁₂₄ = 0` for `x₁₂ = w₅`:
`π = -(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇)`.

* `slopeFour_not_irreducible`: if `B` vanishes on the slope hyperplane `X₄ = …`, then
  `R = S (X₇ + D₄)` is not irreducible.
* `eq_zero_of_aeval_update_fresh`: a substitution through a fresh variable is injective.
* `poleClear₄₆`, `eval_poleClear₄₆`, `poleClear₄₆_eq_zero`: the cleared pole polynomial of upper
  face `1` and its vanishing from the pole interface `(HP)` (the conclusion of `pole46`, taken
  here as a hypothesis).
* `slope46_false_of_pole`: `(HP)` is impossible for `(s₃, s₆) ≠ 0` and `5, 6 ∈ vars R`.

Scope: an exclusion for one family of slopes under the hypothesis `(HP)`. Nothing here
classifies `U₀`, N2 or O2, and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — pole case `s₄ ≠ 0 = s₅` -/

section Vars

variable {σ : Type*} [DecidableEq σ]

private theorem sf_nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem sf_nm_sub {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p - q).vars := fun h ↦
  (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq

private theorem sf_nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

omit [DecidableEq σ] in
private theorem sf_nm_neg {k : σ} {p : MvPolynomial σ K} (hp : k ∉ p.vars) :
    k ∉ (-p).vars := by rwa [vars_neg]

omit [DecidableEq σ] in
private theorem sf_nm_X {k i : σ} (h : k ≠ i) : k ∉ (X i : MvPolynomial σ K).vars := by
  rw [vars_X]; simpa using h

omit [DecidableEq σ] in
private theorem sf_nm_C {k : σ} (a : K) : k ∉ (C a : MvPolynomial σ K).vars := by
  simp [vars_C]

private theorem sf_nm_aeval {k u : σ} {c G : MvPolynomial σ K} (hG : k ∉ G.vars)
    (hc : k ∉ c.vars) : k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · exact hG (Finset.mem_of_mem_erase h')
  · exact hc h'

end Vars

/-- Closes goals `k ∉ p.vars` for explicit polynomial expressions. -/
local macro "sf_nm" : tactic => `(tactic| repeat (first
  | with_reducible refine sf_nm_add ?_ ?_
  | with_reducible refine sf_nm_sub ?_ ?_
  | with_reducible refine sf_nm_mul ?_ ?_
  | with_reducible refine sf_nm_neg ?_
  | with_reducible refine sf_nm_aeval ?_ ?_
  | with_reducible exact sf_nm_C _
  | ((with_reducible refine sf_nm_X ?_); decide)
  | ((with_reducible refine notMem_vars_rename_of_forall_ne ?_ _); decide)))

variable {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₆ s₇ : K}

/-- A unit has zero unit difference. -/
private theorem sf_bsDiff_of_isUnit {p : MvPolynomial (Fin 8) K} (hu : IsUnit p) (i : Fin 8) :
    bsDiff i p = 0 := by
  obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  simp [bsDiff]

/-! ### Two algebraic tools -/

/-- **Vanishing on the slope hyperplane contradicts irreducibility** (pivot `4`): if
`constPoly R` vanishes at `X₄ = -(s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₆ X₆ + s₇)`, then
`R = S (X₇ + D₄)`, so `R` is not irreducible. Not a classification of `U₀`. -/
theorem slopeFour_not_irreducible (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 +
      C s₇)
    (h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))
      (constPoly R) = 0) :
    ¬ Irreducible R := by
  intro hirr
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) 4).eq_bsZ_add
  have n0 := self_notMem_vars_bsZ 4 (constPoly R)
  have n1 := self_notMem_vars_bsDiff 4 (constPoly R)
  have h7 : (7 : Fin 8) ∉ (bsDiff 4 (constPoly R)).vars := notMem_vars_bsDiff 4 fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this
  have e : bsZ 4 (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇) *
        bsDiff 4 (constPoly R) := by
    have := h0
    rw [hB, map_add, map_mul, aeval_X, update_self, aeval_update_eq_self n0,
      aeval_update_eq_self n1] at this
    linear_combination this
  have hRe : R = (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 + C s₇) *
      (X 7 + bsDiff 4 (constPoly R)) := by
    conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, e]
    ring
  rcases hirr.isUnit_or_isUnit hRe with hu | hu
  · have := sf_bsDiff_of_isUnit hu 4
    simp only [bsDiff, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_self,
      update_of_ne (show (0 : Fin 8) ≠ 4 by decide), update_of_ne (show (1 : Fin 8) ≠ 4 by decide),
      update_of_ne (show (2 : Fin 8) ≠ 4 by decide), update_of_ne (show (3 : Fin 8) ≠ 4 by decide),
      update_of_ne (show (6 : Fin 8) ≠ 4 by decide)] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this
  · have := sf_bsDiff_of_isUnit hu 7
    rw [bsDiff, map_add, map_add, aeval_X, aeval_X, update_self, update_self,
      aeval_update_eq_self h7, aeval_update_eq_self h7] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this

/-- **A substitution through a fresh variable is injective**: if `L = a X_c + L'` with `a ≠ 0`,
`L'` free of `X_c`, and `P` free of `X_c`, then `P|_{X_u = L} = 0` forces `P = 0` (undo the
substitution by `X_c ↦ a⁻¹ (X_u - L')`). Project-local. -/
theorem eq_zero_of_aeval_update_fresh {σ : Type*} [DecidableEq σ] {P L L' : MvPolynomial σ K}
    {u c : σ} {a : K} (hcu : c ≠ u) (ha : a ≠ 0) (hL : L = C a * X c + L') (hc : c ∉ L'.vars)
    (hu : u ∉ L'.vars) (hP : c ∉ P.vars)
    (h0 : aeval (update (X : σ → MvPolynomial σ K) u L) P = 0) : P = 0 := by
  clear hu
  set τ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval (update (X : σ → MvPolynomial σ K) c (C a⁻¹ * (X u - L')))
  have hτL : τ L = X u := by
    rw [hL, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, update_self, aeval_update_eq_self hc,
      ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
  have hcomp : τ (aeval (update (X : σ → MvPolynomial σ K) u L) P) =
      aeval (update (X : σ → MvPolynomial σ K) c (τ (X c))) P := by
    rw [← AlgHom.comp_apply]
    congr 1
    refine algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    by_cases hiu : i = u
    · subst hiu
      rw [update_self, hτL, update_of_ne hcu.symm]
    · by_cases hic : i = c
      · subst hic
        rw [update_of_ne hiu, update_self]
      · rw [update_of_ne hiu, update_of_ne hic, aeval_X, update_of_ne hic]
  have := congrArg τ h0
  rwa [hcomp, aeval_update_eq_self hP, map_zero] at this

/-! ### The cleared pole polynomial -/

/-- **The cleared pole polynomial** of upper face `1` (pivot `x₁₂ = π` on the pole hyperplane
`A₁₂₄ = 0`): the solved values `y₁₂₃` (slot `12`) and `y₁₃₄` (slot `14`) substituted into the
renamed `D₅`, with denominators `A_a = s₃ (w₃ - w₄) + s₆ (w₈ - w₉)` and `A_c = A₁₃₄`. The pole slot
`13` is not substituted (`D₅` is free of `X₅`). Not a classification of `U₀`. -/
def poleClear₄₆ (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₃ s₆ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub
    (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇)))
      (rename (![1, 5, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16) (bsDiff 5 (constPoly R))))
    12 (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇)))
      (rename (![0, 1, 2, 3, 5, 6, 8, 15] : Fin 8 → Fin 16) (constPoly R)))
    (C s₃ * (X 3 - X 4) + C s₆ * (X 8 - X 9)))
    14 (rename (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16) (constPoly R))
    (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₆ * X 10 + C s₇)

/-- The renamed, substituted `D₅` is affine in each slot coming from local slot `s ≠ 5`. -/
private theorem sf_affIn_G (hR : PolyMA R) {s : Fin 8} (hs5 : s ≠ 5) {k : Fin 16}
    (hk : (![1, 5, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16) s = k) (hk5 : k ≠ 5)
    (hkπ : k ∉ (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇) :
      MvPolynomial (Fin 16) K).vars) :
    AffIn k (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇)))
      (rename (![1, 5, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16) (bsDiff 5 (constPoly R)))) := by
  subst hk
  exact (affIn_rename (c := (![1, 5, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)) (by decide)
    ((affIn_of_polyMA (polyMA_constPoly hR) s).bsDiff hs5)).aeval_update hk5 hkπ

/-- Evaluation of the substituted, renamed polynomial. -/
private theorem sf_eval_Φ (ψ : Fin 8 → Fin 16) (P : MvPolynomial (Fin 8) K) (w : Fin 16 → K) :
    eval w (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇)))
      (rename ψ P)) =
      eval (update w 5 (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + s₆ * w 9 + s₇)) ∘ ψ) P := by
  rw [eval_aeval_update, eval_rename]
  simp

/-- The slope function of the pole case. -/
private theorem sf_slope
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 +
      C s₇) (f : Fin 8 → K) :
    slope (evalP R) f = s₀ * f 0 + s₁ * f 1 + s₂ * f 2 + s₃ * f 3 + f 4 + s₆ * f 6 + s₇ := by
  rw [← eval_slopePoly, hs]
  simp

/-- **Evaluation of `poleClear₄₆`**: where `A_a A_c ≠ 0` it is `A_a A_c` times `D₅` at the upper
face `1` (slot `7 = 0`) of the packet with `x₁₂ = π(w)`. -/
theorem eval_poleClear₄₆ (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 +
      C s₇) (w : Fin 16 → K)
    (hA : (s₃ * (w 3 - w 4) + s₆ * (w 8 - w 9)) *
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₆ * w 10 + s₇) ≠ 0) :
    eval w (poleClear₄₆ R s₀ s₁ s₂ s₃ s₆ s₇) =
      (s₃ * (w 3 - w 4) + s₆ * (w 8 - w 9)) *
        (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₆ * w 10 + s₇) *
        eval (update ((⟨w 0, w 1, w 2, w 3, w 4,
          -(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + s₆ * w 9 + s₇), w 6, w 7, w 8, w 9,
          w 10⟩ : Initial K).upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) := by
  have ha := left_ne_zero_of_mul hA
  have hc := right_ne_zero_of_mul hA
  have a12 := sf_affIn_G hR (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₆ := s₆) (s₇ := s₇)
    (s := 4) (k := 12) (by decide) rfl (by decide) (by sf_nm)
  have a14 := sf_affIn_G hR (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₆ := s₆) (s₇ := s₇)
    (s := 6) (k := 14) (by decide) rfl (by decide) (by sf_nm)
  have eAa : ∀ w : Fin 16 → K, eval w (C s₃ * (X 3 - X 4) + C s₆ * (X 8 - X 9) :
      MvPolynomial (Fin 16) K) = s₃ * (w 3 - w 4) + s₆ * (w 8 - w 9) := fun w ↦ by simp
  have eAc : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 +
      C s₆ * X 10 + C s₇ : MvPolynomial (Fin 16) K) =
      s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₆ * w 10 + s₇ := fun w ↦ by simp
  rw [poleClear₄₆, eval_hsub (affIn_hsub (by decide) a14 (by sf_nm) (by sf_nm))
    (by rwa [eAc]), eAc,
    eval_hsub a12 (by rwa [eval_update_of_notMem_vars (by sf_nm), eAa]),
    eval_update_of_notMem_vars (k := 14) (by sf_nm), eAa, sf_eval_Φ, sf_eval_Φ]
  have key : ∀ f : Fin 8 → K, eval f (bsDiff 5 (constPoly R)) =
      eval (update (update f 5 0) 7 0) (bsDiff 5 (constPoly R)) := fun f ↦ by
    rw [eval_update_of_notMem_vars, eval_update_of_notMem_vars (self_notMem_vars_bsDiff 5 _)]
    exact notMem_vars_bsDiff 5 fun hm ↦ by
      have := vars_constPoly_subset R hm
      simp at this
  rw [mul_left_comm, ← mul_assoc]
  congr 1
  rw [key, key (update (Initial.upperFace _ _ 0) 7 0)]
  have hsl := sf_slope hs
  simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₃₄,
    solve, hsl, Initial.faceLower₁₂₃, Initial.faceLower₁₃₄, eval_constPoly, evalP]
  refine congrArg (fun f ↦ MvPolynomial.eval f (bsDiff 5 (constPoly R))) ?_
  funext j
  fin_cases j <;> simp [face, update]
  · congr 1
    · refine congrArg (fun f ↦ -(MvPolynomial.eval f R)) ?_
      funext i
      fin_cases i <;> simp [update]
    · ring
  · rw [eval_rename, eval_constPoly, evalP]
    refine congrArg (fun f ↦ -(MvPolynomial.eval f R) / _) ?_
    funext i
    fin_cases i <;> simp [update]

/-- A polynomial with two different values is nonzero. -/
private theorem sf_ne_zero_of_eval {σ : Type*} {p : MvPolynomial σ K} (f g : σ → K)
    (h : eval f p ≠ eval g p) : p ≠ 0 := fun h0 ↦ h (by simp [h0])

/-- **`poleClear₄₆` vanishes** under the pole interface `(HP)` (infinite field, `R`
irreducible, `(s₃, s₆) ≠ 0`): density on `A_a A_c A_d N_b ≠ 0`, where `N_b ≠ 0` comes from
`slopeFour_not_irreducible`. Not a classification of `U₀`. -/
theorem poleClear₄₆_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 +
      C s₇) (h36 : s₃ ≠ 0 ∨ s₆ ≠ 0)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) = 0) :
    poleClear₄₆ R s₀ s₁ s₂ s₃ s₆ s₇ = 0 := by
  have hNb : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))
      (constPoly R) ≠ 0 := fun h0 ↦ slopeFour_not_irreducible hR hs h0 hirr
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₃ * (X 3 - X 4) + C s₆ * (X 8 - X 9)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₆ * X 10 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₆ * X 10 + C s₇) *
      rename (![0, 1, 2, 4, 5, 7, 9, 15] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))
          (constPoly R)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) fun w hw ↦ ?_
  · rcases h36 with h3 | h6
    · exact sf_ne_zero_of_eval (fun i ↦ if i = 3 then 1 else 0) 0 (by simpa using h3)
    · exact sf_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simpa using h6)
  · exact sf_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simp)
  · exact sf_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp)
  · exact fun h0 ↦ hNb (rename_injective _
      (by decide : Injective (![0, 1, 2, 4, 5, 7, 9, 15] : Fin 8 → Fin 16))
      (by rw [h0, map_zero]))
  simp only [map_mul] at hw
  have hb := right_ne_zero_of_mul hw
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  simp only [map_add, map_mul, map_sub, eval_C, eval_X] at ha hc hd
  rw [eval_rename, eval_aeval_update, eval_constPoly] at hb
  rw [eval_poleClear₄₆ hR hs w (mul_ne_zero ha hc)]
  refine mul_eq_zero_of_right _ (hP _ ?_ ?_ ?_)
  · rw [sf_slope hs]
    simp [Initial.lowerFace, Initial.faceLower₁₂₄, face]
    ring
  · convert hb using 2
    funext i
    fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, update]
  · intro ℓ hℓ
    rw [sf_slope hs]
    fin_cases ℓ
    · simp [Initial.lowerFace, Initial.faceLower₁₂₃, face]
      convert ha using 2
      ring
    · exact absurd rfl hℓ
    · simpa [Initial.lowerFace, Initial.faceLower₁₃₄, face] using hc
    · simpa [Initial.lowerFace, Initial.faceLower₂₃₄, face] using hd

/-! ### The exclusion -/

/-- The pivot substitution is injective on polynomials free of `X₄` and `X₉`. -/
private theorem sf_Φ_inj (h36 : s₃ ≠ 0 ∨ s₆ ≠ 0) {P : MvPolynomial (Fin 16) K}
    (h4 : (4 : Fin 16) ∉ P.vars) (h9 : (9 : Fin 16) ∉ P.vars)
    (h0 : aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 5
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇))) P = 0) :
    P = 0 := by
  by_cases h6 : s₆ = 0
  · have h3 := h36.resolve_right (not_not.mpr h6)
    exact eq_zero_of_aeval_update_fresh (c := 4) (u := 5) (a := -s₃)
      (L' := -(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₆ * X 9 + C s₇)) (by decide)
      (neg_ne_zero.mpr h3) (by rw [map_neg]; ring) (by sf_nm) (by sf_nm) h4 h0
  · exact eq_zero_of_aeval_update_fresh (c := 9) (u := 5) (a := -s₆)
      (L' := -(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₇)) (by decide)
      (neg_ne_zero.mpr h6) (by rw [map_neg]; ring) (by sf_nm) (by sf_nm) h9 h0

private theorem sf_nm_rename {ψ : Fin 8 → Fin 16} (hψ : Injective ψ) {k : Fin 8}
    {p : MvPolynomial (Fin 8) K} (hp : k ∉ p.vars) : ψ k ∉ (rename ψ p).vars := fun h ↦ by
  obtain ⟨v, hv, hvk⟩ := Finset.mem_image.mp (vars_rename ψ p h)
  exact hp (hψ hvk ▸ hv)

/-- The split pair of slot `6` survives renaming into the lower face `123` and the pivot. -/
private theorem sf_splitPair_a (h36 : s₃ ≠ 0 ∨ s₆ ≠ 0)
    (hsp : SplitPair 6 (constPoly R)
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 + C s₇)) :
    SplitPair 8 (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇)))
      (rename (![0, 1, 2, 3, 5, 6, 8, 15] : Fin 8 → Fin 16) (constPoly R)))
      (C s₃ * (X 3 - X 4) + C s₆ * (X 8 - X 9)) := by
  obtain ⟨N₀, N₁, h₀, h₁, n0, n1, k0, k1, eN, eh, hdet⟩ := hsp
  set Φ : MvPolynomial (Fin 16) K →ₐ[K] MvPolynomial (Fin 16) K :=
    aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 5
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₆ * X 9 + C s₇)))
  set ψ : Fin 8 → Fin 16 := ![0, 1, 2, 3, 5, 6, 8, 15]
  have hψ : Injective ψ := by decide
  have hΦ8 : Φ (X 8) = X 8 := by
    rw [aeval_X, update_of_ne (by decide)]
  have nm : ∀ p : MvPolynomial (Fin 8) K, (6 : Fin 8) ∉ p.vars →
      (8 : Fin 16) ∉ (Φ (rename ψ p)).vars := fun p hp ↦
    sf_nm_aeval (sf_nm_rename (ψ := ψ) hψ hp) (by sf_nm)
  have hAa : C s₃ * (X 3 - X 4) + C s₆ * (X 8 - X 9) =
      Φ (rename ψ (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 +
        C s₇)) := by
    simp only [Φ, ψ, map_add, map_mul, rename_C, rename_X, aeval_C, aeval_X,
      algebraMap_eq]
    simp [update]
    ring
  refine ⟨Φ (rename ψ N₀), Φ (rename ψ N₁), Φ (rename ψ h₀), Φ (rename ψ h₁), nm _ n0, nm _ n1,
    nm _ k0, nm _ k1, ?_, ?_, ?_⟩
  · rw [eN, map_add, map_mul, rename_X, map_add, map_mul]
    exact congrArg (fun q ↦ Φ (rename ψ N₀) + q * Φ (rename ψ N₁)) hΦ8
  · rw [hAa, eh, map_add, map_mul, rename_X, map_add, map_mul]
    exact congrArg (fun q ↦ Φ (rename ψ h₀) + q * Φ (rename ψ h₁)) hΦ8
  · intro h0
    apply hdet
    refine rename_injective _ hψ ?_
    rw [map_zero]
    refine sf_Φ_inj (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₇ := s₇) h36
      (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _) ?_
    rw [← h0]
    simp only [map_sub, map_mul, Φ]

/-- **No generic agreement for `s₄ ≠ 0`, `s₅ = 0`, `(s₃, s₆) ≠ 0`**, from the pole interface
`(HP)` (the conclusion of `pole46`): for `R` irreducible, multi-affine, with `5, 6 ∈ vars R` and
slope `s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + X₄ + s₆ X₆ + s₇`, `(HP)` is impossible over an infinite
field. Not a classification of `U₀`, N2 or O2; not a BHCC result. -/
theorem slope46_false_of_pole [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 +
      C s₇) (h36 : s₃ ≠ 0 ∨ s₆ ≠ 0)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) = 0) : False := by
  have h7 : (7 : Fin 8) ∈ R.vars := by
    by_contra h
    have h0 : slopePoly R = 0 := by
      rw [slopePoly, aeval_update_eq_self h, aeval_update_eq_self h, sub_self]
    rw [hs] at h0
    exact sf_ne_zero_of_eval (fun i ↦ if i = 4 then 1 else 0) 0 (by simp) h0
  have hdeg : R.degreeOf 7 = 1 := by
    have := hR 7
    have := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  have hsp := splitPair_top hirr hR hdeg (w := 6) (by decide) h6
  rw [hs] at hsp
  have spa := sf_splitPair_a h36 hsp
  have spc : SplitPair 10 (rename (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₆ * X 10 + C s₇) := by
    have := splitPair_rename (c := (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16)) (by decide) hsp
    simp only [map_add, map_mul, rename_C, rename_X] at this
    exact this
  have a12 := sf_affIn_G hR (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₆ := s₆) (s₇ := s₇)
    (s := 4) (k := 12) (by decide) rfl (by decide) (by sf_nm)
  have a14 := sf_affIn_G hR (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₆ := s₆) (s₇ := s₇)
    (s := 6) (k := 14) (by decide) rfl (by decide) (by sf_nm)
  have hE := poleClear₄₆_eq_zero hirr hR hs h36 hP
  rw [poleClear₄₆] at hE
  have g2 := eq_zero_of_hsub_eq_zero (k := 10) (affIn_hsub (by decide) a14 (by sf_nm) (by sf_nm))
    (notMem_vars_hsub (by sf_nm) (by sf_nm) (by sf_nm)) spc hE
  have g1 := eq_zero_of_hsub_eq_zero (k := 8) a12 (by sf_nm) spa g2
  have g0 := sf_Φ_inj h36 (notMem_vars_rename_of_forall_ne (by decide) _)
    (notMem_vars_rename_of_forall_ne (by decide) _) g1
  have hD : bsDiff 5 (constPoly R) = 0 := rename_injective _
    (by decide : Injective (![1, 5, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16))
    (by rw [g0, map_zero])
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) 5).eq_bsZ_add
  rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, hD, mul_zero, add_zero] at h5
  exact sf_nm_add (sf_nm_mul (sf_nm_X (by decide)) (by sf_nm)) (self_notMem_vars_bsZ 5 _) h5

end

end IntegrableSystems.CubeType
