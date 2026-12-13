module

public import IntegrableSystems.Classification.CubeTypePoleCross
public import IntegrableSystems.Classification.CubeTypeU0Slope46
public import IntegrableSystems.Classification.CubeTypeU0RawCase

/-!
# Slope reduction: the case `s₅ = 0` (Slope46 composer and coincident poles)

Blueprint chapter `Classification_CubeTypeU0CoinFour`.

* `slope46_false`, `slope64_false`: the Slope46 exclusion composed with `pole46`, the
  normalisation `slopeFour_normalize` and the reversal `ρ = Symmetry.gen 2`.
* `coinFour_pole_c`, `coinFour_pole_d`: the pole identities at the lower faces `134` and `234`
  for the coincident slope `S = s₀ X₀ + s₁ X₁ + s₂ X₂ + X₄ + s₇`.
* `coinClear_c`, `coinSigma_c` (face `134`, pivot `x₁₃`) and `coinClear_d`, `coinSigma_d`
  (face `234`, pivot `x₂₃`): cleared polynomials, their evaluations, the vanishing of the products
  and the nonvanishing of the first factors.
* `coinFour_boundary_c`, `coinFour_boundary_d`: the boundary identities at `X₅` and `X₆`.
* `coinFour_false_of_boundary`: the two identities are incompatible (pure algebra).
* `coinFour_false`, `coinSix_false`: the coincident slopes are excluded.

Scope: exclusions of slope families of R2 with `s₅ = 0`. Nothing here classifies `U₀`, N2 or O2,
and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — the case `s₅ = 0` -/

/-! ### The Slope46 composer -/

/-- **Slope46 type excluded**: for `R` irreducible, multi-affine, with full support and generic
agreement over an infinite field, the slope
`s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₄ X₄ + s₆ X₆ + s₇` with `s₄ ≠ 0` and `(s₃, s₆) ≠ 0` is
impossible. Not a classification of `U₀`, N2 or O2; not a BHCC result. -/
theorem slope46_false [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₄ s₆ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₄ * X 4 +
      C s₆ * X 6 + C s₇)
    (h4 : s₄ ≠ 0) (h36 : s₃ ≠ 0 ∨ s₆ ≠ 0) (h : GenericAgree (evalP R)) : False := by
  obtain ⟨hs', hMA, hv', -, hirr', hGA⟩ := slopeFour_normalize h4 hs
  have hR' := hMA.mpr hR
  refine slope46_false_of_pole (hirr'.mpr hirr) hR' (by rw [hv', hv]; exact Finset.mem_univ _)
    (by rw [hv', hv]; exact Finset.mem_univ _) hs' ?_ (pole46 hR' hs' (hGA.mpr h))
  rcases h36 with h3 | h6
  · exact Or.inl (div_ne_zero h3 h4)
  · exact Or.inr (div_ne_zero h6 h4)

/-- **Slope64 type excluded**: the reversal of `slope46_false`; the slope
`s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₄ X₄ + s₆ X₆ + s₇` with `s₆ ≠ 0` and `(s₁, s₄) ≠ 0` is
impossible. Not a classification of `U₀`, N2 or O2; not a BHCC result. -/
theorem slope64_false [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₄ s₆ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₄ * X 4 +
      C s₆ * X 6 + C s₇)
    (h6 : s₆ ≠ 0) (h14 : s₁ ≠ 0 ∨ s₄ ≠ 0) (h : GenericAgree (evalP R)) : False := by
  have hs' : slopePoly (rename (Symmetry.gen 2) R) = C s₀ * X 0 + C s₃ * X 1 + C s₂ * X 2 +
      C s₁ * X 3 + C s₆ * X 4 + C s₄ * X 6 + C s₇ := by
    rw [slopePoly_rename_gen_two, hs]
    simp only [map_add, map_mul, rename_C, rename_X]
    have e0 : Symmetry.gen 2 0 = 0 := rfl
    have e1 : Symmetry.gen 2 1 = 3 := rfl
    have e2 : Symmetry.gen 2 2 = 2 := rfl
    have e3 : Symmetry.gen 2 3 = 1 := rfl
    have e4 : Symmetry.gen 2 4 = 6 := rfl
    have e6 : Symmetry.gen 2 6 = 4 := rfl
    rw [e0, e1, e2, e3, e4, e6]
    ring
  have hv' : (rename (Symmetry.gen 2) R).vars = Finset.univ := by
    ext j
    simp only [mem_vars_rename_gen_two_iff, hv, Finset.mem_univ]
  exact slope46_false (irreducible_rename_gen_two hirr) (polyMA_rename_gen_two hR) hv' hs' h6
    h14 (genericAgree_rename_gen_two h)

/-! ### Coincident poles: the pole identities -/

/-- **Pole identity at the lower face `134`** for the coincident slope
`S = s₀ X₀ + s₁ X₁ + s₂ X₂ + X₄ + s₇`: `pole_missed` with `i = 3`, `k = 1`, `m = 1`; the slope
difference in the pole slot `5` is `0`. Scope: a necessary condition; not a classification, not
BHCC. -/
theorem coinFour_pole_c [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₇ : K}
    (hR : PolyMA R) (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇)
    (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 1) = 0 := by
  intro v hA hB hl
  have key := pole_missed (multiAffine_evalP hR) h v (i := 3) (m := 1) (k := 1)
    (by decide) hA hB hl
  have hS : ∀ x : Fin 8 → K, slope (evalP R) x =
      s₀ * x 0 + s₁ * x 1 + s₂ * x 2 + x 4 + s₇ := fun x ↦ by
    rw [← eval_slopePoly, hs]; simp
  have h5 : slope (evalP R) (update (v.upperFace (evalP R) 3) (poleSlot 1) 1) -
      slope (evalP R) (update (v.upperFace (evalP R) 3) (poleSlot 1) 0) = 0 := by
    rw [hS, hS]; simp [poleSlot]
  rw [h5, mul_zero] at key
  rw [eval_bsDiff, eval_constPoly, eval_constPoly, update_comm (show (7 : Fin 8) ≠ 5 by decide),
    update_idem, update_comm (show (7 : Fin 8) ≠ 5 by decide), update_idem]
  exact key

/-- **Pole identity at the lower face `234`** for the coincident slope
`S = s₀ X₀ + s₁ X₁ + s₂ X₂ + X₄ + s₇`: `pole_missed` with `i = 3`, `k = 2`, `m = 0`; the slope
difference in the pole slot `6` is `0`. Scope: a necessary condition; not a classification, not
BHCC. -/
theorem coinFour_pole_d [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₇ : K}
    (hR : PolyMA R) (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇)
    (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 3) = 0 →
      evalP R (update (v.lowerFace 3) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 3 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 6 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 0) = 0 := by
  intro v hA hB hl
  have key := pole_missed (multiAffine_evalP hR) h v (i := 3) (m := 0) (k := 2)
    (by decide) hA hB hl
  have hS : ∀ x : Fin 8 → K, slope (evalP R) x =
      s₀ * x 0 + s₁ * x 1 + s₂ * x 2 + x 4 + s₇ := fun x ↦ by
    rw [← eval_slopePoly, hs]; simp
  have h6 : slope (evalP R) (update (v.upperFace (evalP R) 3) (poleSlot 2) 1) -
      slope (evalP R) (update (v.upperFace (evalP R) 3) (poleSlot 2) 0) = 0 := by
    rw [hS, hS]; simp [poleSlot]
  rw [h6, mul_zero] at key
  rw [eval_bsDiff, eval_constPoly, eval_constPoly, update_comm (show (7 : Fin 8) ≠ 6 by decide),
    update_idem, update_comm (show (7 : Fin 8) ≠ 6 by decide), update_idem]
  exact key

/-! ### Variable bookkeeping -/

section Vars

variable {σ : Type*} [DecidableEq σ]

private theorem cf_nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem cf_nm_sub {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p - q).vars := fun h ↦
  (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq

private theorem cf_nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

omit [DecidableEq σ] in
private theorem cf_nm_neg {k : σ} {p : MvPolynomial σ K} (hp : k ∉ p.vars) :
    k ∉ (-p).vars := by rwa [vars_neg]

omit [DecidableEq σ] in
private theorem cf_nm_X {k i : σ} (h : k ≠ i) : k ∉ (X i : MvPolynomial σ K).vars := by
  rw [vars_X]; simpa using h

omit [DecidableEq σ] in
private theorem cf_nm_C {k : σ} (a : K) : k ∉ (C a : MvPolynomial σ K).vars := by
  simp [vars_C]

private theorem cf_nm_aeval {k u : σ} {c G : MvPolynomial σ K} (hG : k ∉ G.vars)
    (hc : k ∉ c.vars) : k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · exact hG (Finset.mem_of_mem_erase h')
  · exact hc h'

end Vars

/-- Closes goals `k ∉ p.vars` for explicit polynomial expressions. -/
local macro "cf_nm" : tactic => `(tactic| repeat (first
  | with_reducible refine cf_nm_add ?_ ?_
  | with_reducible refine cf_nm_sub ?_ ?_
  | with_reducible refine cf_nm_mul ?_ ?_
  | with_reducible refine cf_nm_neg ?_
  | with_reducible refine cf_nm_aeval ?_ ?_
  | with_reducible exact cf_nm_C _
  | ((with_reducible refine cf_nm_X ?_); decide)
  | ((with_reducible refine notMem_vars_rename_of_forall_ne ?_ _); decide)))

/-- A renamed unit difference of `constPoly R` is affine in the image of any other slot. -/
private theorem cf_affIn_D {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {ψ : Fin 8 → Fin 16}
    (hψ : Injective ψ) {t s : Fin 8} (hst : s ≠ t) {k : Fin 16} (hk : ψ s = k) :
    AffIn k (rename ψ (bsDiff t (constPoly R))) := by
  subst hk
  exact affIn_rename hψ ((affIn_of_polyMA (polyMA_constPoly hR) s).bsDiff hst)

/-- `D_t` is free of `X_t` and `X_7`, so its value ignores those slots. -/
private theorem cf_eval_bsDiff (R : MvPolynomial (Fin 8) K) (t : Fin 8) (f : Fin 8 → K) :
    eval f (bsDiff t (constPoly R)) =
      eval (update (update f t 0) 7 0) (bsDiff t (constPoly R)) := by
  rw [eval_update_of_notMem_vars, eval_update_of_notMem_vars (self_notMem_vars_bsDiff t _)]
  exact notMem_vars_bsDiff t fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this

/-- The slope function of the coincident case. -/
private theorem cf_slope {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₇ : K}
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) (f : Fin 8 → K) :
    slope (evalP R) f = s₀ * f 0 + s₁ * f 1 + s₂ * f 2 + f 4 + s₇ := by
  rw [← eval_slopePoly, hs]
  simp

/-- `X_u` plus a polynomial free of `X_u` is affine in `X_u`. -/
private theorem cf_affIn_X_add {σ : Type*} [DecidableEq σ] {u : σ} {P Q : MvPolynomial σ K}
    (hP : u ∉ P.vars) (hQ : u ∉ Q.vars) : AffIn u (P + X u + Q) :=
  ((affIn_of_notMem hP).add ⟨0, 1, by simp, by simp, by ring⟩).add (affIn_of_notMem hQ)

/-! ### Coincident poles: clearing at the face `134` -/

/-- **The cleared pole polynomial at the face `134`**: the solved values `y₁₂₄` (slot `13`,
denominator `A_b`) and `y₂₃₄` (slot `15`, denominator `A_d`) substituted into `D₅` renamed to the
upper face `4`. The pole slot `14` is not substituted (`D₅` is free of `X₅`). Not a
classification of `U₀`. -/
def coinClear_c (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (rename (![4, 7, 9, 10, 13, 14, 15, 11] : Fin 8 → Fin 16) (bsDiff 5 (constPoly R)))
      13 (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇))
    15 (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R))
    (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + X 8 + C s₇)

/-- **The cleared slope of the upper face `2`** at the pivot `x₁₃ = π_c`
(`π_c = -(s₀ w₀ + s₁ w₁ + s₂ w₃ + s₇)`): the solved value `y₁₂₃` (slot `12`, denominator `A_a`)
substituted into the renamed slope `s₀ w₂ + s₁ w₅ + s₂ w₈ + w₁₂ + s₇`. Not a classification of
`U₀`. -/
def coinSigma_c (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (C s₀ * X 2 + C s₁ * X 5 + C s₂ * X 8 + X 12 + C s₇) 12
    (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 6
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₇)))
      (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R)))
    (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇)

variable {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₇ : K}

/-- **Evaluation of `coinClear_c`**: where `A_b A_d ≠ 0` it is `A_b A_d` times `D₅` at the upper
face `4` (slot `7 = 0`) of the packet with `x₁₃ = π_c(w)`. -/
theorem eval_coinClear_c (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇) *
      (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + w 8 + s₇) ≠ 0) :
    eval w (coinClear_c R s₀ s₁ s₂ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇) *
        (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + w 8 + s₇) *
        eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, -(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₇),
          w 7, w 8, w 9, w 10⟩ : Initial K).upperFace (evalP R) 3) 7 0)
          (bsDiff 5 (constPoly R)) := by
  have hb := left_ne_zero_of_mul hA
  have hd := right_ne_zero_of_mul hA
  have a13 := cf_affIn_D hR (ψ := ![4, 7, 9, 10, 13, 14, 15, 11]) (by decide) (s := 4) (t := 5)
    (k := 13) (by decide) rfl
  have a15 := cf_affIn_D hR (ψ := ![4, 7, 9, 10, 13, 14, 15, 11]) (by decide) (s := 6) (t := 5)
    (k := 15) (by decide) rfl
  have eAb : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇ :
      MvPolynomial (Fin 16) K) = s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇ := fun w ↦ by simp
  have eAd : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + X 8 + C s₇ :
      MvPolynomial (Fin 16) K) = s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + w 8 + s₇ := fun w ↦ by simp
  rw [coinClear_c, eval_hsub (affIn_hsub (by decide) a15 (by cf_nm) (by cf_nm))
    (by rwa [eAd]), eAd,
    eval_hsub a13 (by rwa [eval_update_of_notMem_vars (by cf_nm), eAb]),
    eval_update_of_notMem_vars (k := 15) (by cf_nm), eAb,
    eval_update_of_notMem_vars (k := 15) (by cf_nm), eval_rename]
  rw [mul_left_comm, ← mul_assoc]
  congr 1
  rw [cf_eval_bsDiff, cf_eval_bsDiff R 5 (update (Initial.upperFace _ _ 3) 7 0)]
  have hsl := cf_slope hs
  simp only [Initial.upperFace, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₂₃₄,
    solve, hsl, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄, evalP]
  refine congrArg (fun f ↦ MvPolynomial.eval f (bsDiff 5 (constPoly R))) ?_
  funext j
  fin_cases j <;> simp [face, update]
  all_goals
    rw [eval_rename, eval_constPoly, evalP]
    refine congrArg (fun f ↦ -(MvPolynomial.eval f R) / _) ?_
    funext i
    fin_cases i <;> simp [update]

/-- **Evaluation of `coinSigma_c`**: where `A_a ≠ 0` it is `A_a` times the slope of the upper
face `2` of the packet with `x₁₃ = π_c(w)`. -/
theorem eval_coinSigma_c
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) (w : Fin 16 → K)
    (ha : s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇ ≠ 0) :
    eval w (coinSigma_c R s₀ s₁ s₂ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇) *
        slope (evalP R) ((⟨w 0, w 1, w 2, w 3, w 4, w 5,
          -(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₇), w 7, w 8, w 9, w 10⟩ : Initial K).upperFace
          (evalP R) 1) := by
  have eAa : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇ :
      MvPolynomial (Fin 16) K) = s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇ := fun w ↦ by simp
  rw [coinSigma_c, eval_hsub (cf_affIn_X_add (by cf_nm) (by cf_nm)) (by rwa [eAa]), eAa]
  congr 1
  have hsl := cf_slope hs
  rw [hsl]
  simp only [Initial.upperFace, Initial.faceUpper₂, Initial.x₁₂₃, solve, hsl,
    Initial.faceLower₁₂₃, evalP, eval_aeval_update, eval_rename, eval_constPoly]
  simp [face, update]
  refine congrArg (fun f ↦ -(MvPolynomial.eval f R) / _) ?_
  funext i
  fin_cases i <;> simp [update]

/-- A polynomial with two different values is nonzero. -/
private theorem cf_ne_zero_of_eval {σ : Type*} {p : MvPolynomial σ K} (f g : σ → K)
    (h : eval f p ≠ eval g p) : p ≠ 0 := fun h0 ↦ h (by simp [h0])

/-- The rest on the coincident slope hyperplane `X₄ = -(s₀ X₀ + s₁ X₁ + s₂ X₂ + s₇)` is nonzero
for irreducible `R` (`slopeFour_not_irreducible` with `s₃ = s₆ = 0`). -/
private theorem cf_rest_ne_zero (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₇))) (constPoly R) ≠ 0 := by
  intro h0
  refine slopeFour_not_irreducible (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₃ := 0) (s₆ := 0)
    (s₇ := s₇) hR (by rw [hs]; simp) ?_ hirr
  have e : (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C (0 : K) * X 3 + C 0 * X 6 + C s₇) :
      MvPolynomial (Fin 8) K) = -(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₇) := by simp
  rw [e]
  exact h0

/-- `X₇` occurs in `R` when the slope is nonzero, so `deg₇ R = 1`. -/
private theorem cf_degreeOf_seven (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) :
    R.degreeOf 7 = 1 := by
  have h7 : (7 : Fin 8) ∈ R.vars := by
    by_contra h
    have h0 : slopePoly R = 0 := by
      rw [slopePoly, aeval_update_eq_self h, aeval_update_eq_self h, sub_self]
    rw [hs] at h0
    exact cf_ne_zero_of_eval (fun i ↦ if i = 4 then 1 else 0) 0 (by simp) h0
  have := hR 7
  have := mem_vars_iff_degreeOf_ne_zero.mp h7
  omega

/-- A zero unit difference `D_t` with `X_t` absent from the slope contradicts `t ∈ vars R`. -/
private theorem cf_bsDiff_ne_zero (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) {t : Fin 8}
    (ht : t ∈ R.vars) (ht7 : t ≠ 7) (hts : t ∉ (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 +
      C s₇ : MvPolynomial (Fin 8) K).vars) :
    bsDiff t (constPoly R) ≠ 0 := by
  intro hD
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) t).eq_bsZ_add
  rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, hD, mul_zero, add_zero] at ht
  exact cf_nm_add (cf_nm_mul (cf_nm_X ht7) hts) (self_notMem_vars_bsZ t _) ht

/-- **The product vanishes** (density on `A_a A_d N_c⁰ ≠ 0`): for `R` irreducible, multi-affine,
with the coincident slope and the pole identity at the face `134` (`coinFour_pole_c`, taken as
the hypothesis `hPc`), `coinClear_c * coinSigma_c = 0` over an infinite field. Not a
classification of `U₀`. -/
theorem coinClear_c_mul_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇)
    (hPc : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 1) = 0) :
    coinClear_c R s₀ s₁ s₂ s₇ * coinSigma_c R s₀ s₁ s₂ s₇ = 0 := by
  have hN := cf_rest_ne_zero hirr hR hs
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + X 8 + C s₇) *
      rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₇))) (constPoly R)))
    (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) fun w hw ↦ ?_
  · exact cf_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp)
  · exact cf_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp)
  · exact fun h0 ↦ hN (rename_injective _
      (by decide : Injective (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16))
      (by rw [h0, map_zero]))
  simp only [map_mul] at hw
  have hc := right_ne_zero_of_mul hw
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  simp only [map_add, map_mul, eval_C, eval_X] at ha hd
  rw [eval_rename, eval_aeval_update, eval_constPoly] at hc
  rw [map_mul, eval_coinClear_c hR hs w (mul_ne_zero ha hd), eval_coinSigma_c hs w ha]
  have hP := hPc ⟨w 0, w 1, w 2, w 3, w 4, w 5, -(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₇),
    w 7, w 8, w 9, w 10⟩ ?_ ?_ ?_
  · linear_combination ((s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇) *
      (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + w 8 + s₇) * (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇))
      * hP
  · rw [cf_slope hs]
    simp [Initial.lowerFace, Initial.faceLower₁₃₄, face]
    ring
  · convert hc using 2
    funext i
    fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₁₃₄, face, update]
  · intro ℓ hℓ
    rw [cf_slope hs]
    fin_cases ℓ
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₃, face] using ha
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₄, face] using ha
    · exact absurd rfl hℓ
    · simpa [Initial.lowerFace, Initial.faceLower₂₃₄, face] using hd

/-- **`coinClear_c` is nonzero** for `R` irreducible, multi-affine, `4, 5 ∈ vars R` and the
coincident slope: two split-pair cancellations (`u = 15`, `k = 8`; `u = 13`, `k = 5`) reduce to
`D₅ ≠ 0`. Not a classification of `U₀`. -/
theorem coinClear_c_ne_zero (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) :
    coinClear_c R s₀ s₁ s₂ s₇ ≠ 0 := by
  have hsp := splitPair_top hirr hR (cf_degreeOf_seven hR hs) (w := 4) (by decide) h4
  rw [hs] at hsp
  have spb : SplitPair 5 (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇) := by
    have := splitPair_rename (c := (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16)) (by decide) hsp
    simp only [map_add, map_mul, rename_C, rename_X] at this
    exact this
  have spd : SplitPair 8 (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + X 8 + C s₇) := by
    have := splitPair_rename (c := (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16)) (by decide) hsp
    simp only [map_add, map_mul, rename_C, rename_X] at this
    exact this
  have a13 := cf_affIn_D hR (ψ := ![4, 7, 9, 10, 13, 14, 15, 11]) (by decide) (s := 4) (t := 5)
    (k := 13) (by decide) rfl
  have a15 := cf_affIn_D hR (ψ := ![4, 7, 9, 10, 13, 14, 15, 11]) (by decide) (s := 6) (t := 5)
    (k := 15) (by decide) rfl
  intro hE
  rw [coinClear_c] at hE
  have g2 := eq_zero_of_hsub_eq_zero (k := 8) (affIn_hsub (by decide) a15 (by cf_nm) (by cf_nm))
    (notMem_vars_hsub (by cf_nm) (by cf_nm) (by cf_nm)) spd hE
  have g1 := eq_zero_of_hsub_eq_zero (k := 5) a13 (by cf_nm) spb g2
  exact cf_bsDiff_ne_zero hR hs h5 (by decide) (by cf_nm) (rename_injective _
    (by decide : Injective (![4, 7, 9, 10, 13, 14, 15, 11] : Fin 8 → Fin 16))
    (by rw [g1, map_zero]))

/-- Renaming along an injective map commutes with a substitution (the value is renamed). -/
private theorem cf_rename_aeval_update {ψ : Fin 8 → Fin 16} (hψ : Injective ψ) (i : Fin 8)
    (c P : MvPolynomial (Fin 8) K) :
    rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c) P) =
      aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) (ψ i) (rename ψ c))
        (rename ψ P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X, rename_X]
  by_cases hki : k = i
  · subst hki; rw [update_self, update_self]
  · rw [update_of_ne hki, update_of_ne (hψ.ne hki), rename_X]

/-- **Boundary identity at `X₅`**: under the hypotheses of `coinClear_c_mul_eq_zero` and
`4, 5 ∈ vars R`, `B|_{X₅ = -(s₀ X₀ + s₁ X₁ + s₂ X₃ + s₇)} = S (s₀ X₂ + s₁ X₄ + s₂ X₆ + s₇)`.
Not a classification of `U₀`. -/
theorem coinFour_boundary_c [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇)
    (hPc : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 1) = 0) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₇))) (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) *
        (C s₀ * X 2 + C s₁ * X 4 + C s₂ * X 6 + C s₇) := by
  have hσ := (mul_eq_zero.mp (coinClear_c_mul_eq_zero hirr hR hs hPc)).resolve_left
    (coinClear_c_ne_zero hirr hR h4 h5 hs)
  have e0 : aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 12 0)
      (C s₀ * X 2 + C s₁ * X 5 + C s₂ * X 8 + X 12 + C s₇) =
      C s₀ * X 2 + C s₁ * X 5 + C s₂ * X 8 + C s₇ := by
    simp [update]
  have e1 : aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 12 1)
      (C s₀ * X 2 + C s₁ * X 5 + C s₂ * X 8 + X 12 + C s₇) =
      C s₀ * X 2 + C s₁ * X 5 + C s₂ * X 8 + 1 + C s₇ := by
    simp [update]
  rw [coinSigma_c, hsub, e0, e1] at hσ
  have hc : rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₇))) (constPoly R)) =
      aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 6
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₇)))
      (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R)) := by
    rw [cf_rename_aeval_update (by decide)]
    simp only [map_neg, map_add, map_mul, rename_C, rename_X]
    rfl
  refine rename_injective _
    (by decide : Injective (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)) ?_
  rw [hc]
  simp only [map_add, map_mul, rename_C, rename_X]
  have l0 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 0 = 0 := rfl
  have l1 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 1 = 1 := rfl
  have l2 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 2 = 2 := rfl
  have l4 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 4 = 5 := rfl
  have l6 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 6 = 8 := rfl
  rw [l0, l1, l2, l4, l6]
  linear_combination -hσ

/-! ### Coincident poles: clearing at the face `234` -/

/-- **The cleared pole polynomial at the face `234`**: the solved values `y₁₂₄` (slot `13`,
denominator `A_b`) and `y₁₃₄` (slot `14`, denominator `A_c`) substituted into `D₆` renamed to the
upper face `4`. The pole slot `15` is not substituted (`D₆` is free of `X₆`). Not a
classification of `U₀`. -/
def coinClear_d (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (rename (![4, 7, 9, 10, 13, 14, 15, 11] : Fin 8 → Fin 16) (bsDiff 6 (constPoly R)))
      13 (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇))
    14 (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R))
    (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + X 6 + C s₇)

/-- **The cleared slope of the upper face `1`** at the pivot `x₂₃ = π_d`
(`π_d = -(s₀ w₀ + s₁ w₂ + s₂ w₃ + s₇)`): the solved value `y₁₂₃` (slot `12`, denominator `A_a`)
substituted into the renamed slope `s₀ w₁ + s₁ w₅ + s₂ w₆ + w₁₂ + s₇`. Not a classification of
`U₀`. -/
def coinSigma_d (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (C s₀ * X 1 + C s₁ * X 5 + C s₂ * X 6 + X 12 + C s₇) 12
    (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 8
        (-(C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₇)))
      (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R)))
    (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇)

/-- **Evaluation of `coinClear_d`**: where `A_b A_c ≠ 0` it is `A_b A_c` times `D₆` at the upper
face `4` (slot `7 = 0`) of the packet with `x₂₃ = π_d(w)`. -/
theorem eval_coinClear_d (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇) *
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + w 6 + s₇) ≠ 0) :
    eval w (coinClear_d R s₀ s₁ s₂ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇) *
        (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + w 6 + s₇) *
        eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7,
          -(s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₇), w 9, w 10⟩ : Initial K).upperFace (evalP R) 3)
          7 0) (bsDiff 6 (constPoly R)) := by
  have hb := left_ne_zero_of_mul hA
  have hc := right_ne_zero_of_mul hA
  have a13 := cf_affIn_D hR (ψ := ![4, 7, 9, 10, 13, 14, 15, 11]) (by decide) (s := 4) (t := 6)
    (k := 13) (by decide) rfl
  have a14 := cf_affIn_D hR (ψ := ![4, 7, 9, 10, 13, 14, 15, 11]) (by decide) (s := 5) (t := 6)
    (k := 14) (by decide) rfl
  have eAb : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇ :
      MvPolynomial (Fin 16) K) = s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇ := fun w ↦ by simp
  have eAc : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + X 6 + C s₇ :
      MvPolynomial (Fin 16) K) = s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + w 6 + s₇ := fun w ↦ by simp
  rw [coinClear_d, eval_hsub (affIn_hsub (by decide) a14 (by cf_nm) (by cf_nm))
    (by rwa [eAc]), eAc,
    eval_hsub a13 (by rwa [eval_update_of_notMem_vars (by cf_nm), eAb]),
    eval_update_of_notMem_vars (k := 14) (by cf_nm), eAb,
    eval_update_of_notMem_vars (k := 14) (by cf_nm), eval_rename]
  rw [mul_left_comm, ← mul_assoc]
  congr 1
  rw [cf_eval_bsDiff, cf_eval_bsDiff R 6 (update (Initial.upperFace _ _ 3) 7 0)]
  have hsl := cf_slope hs
  simp only [Initial.upperFace, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄,
    solve, hsl, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, evalP]
  refine congrArg (fun f ↦ MvPolynomial.eval f (bsDiff 6 (constPoly R))) ?_
  funext j
  fin_cases j <;> simp [face, update]
  all_goals
    rw [eval_rename, eval_constPoly, evalP]
    refine congrArg (fun f ↦ -(MvPolynomial.eval f R) / _) ?_
    funext i
    fin_cases i <;> simp [update]

/-- **Evaluation of `coinSigma_d`**: where `A_a ≠ 0` it is `A_a` times the slope of the upper
face `1` of the packet with `x₂₃ = π_d(w)`. -/
theorem eval_coinSigma_d
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) (w : Fin 16 → K)
    (ha : s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇ ≠ 0) :
    eval w (coinSigma_d R s₀ s₁ s₂ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇) *
        slope (evalP R) ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7,
          -(s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₇), w 9, w 10⟩ : Initial K).upperFace
          (evalP R) 0) := by
  have eAa : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇ :
      MvPolynomial (Fin 16) K) = s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇ := fun w ↦ by simp
  rw [coinSigma_d, eval_hsub (cf_affIn_X_add (by cf_nm) (by cf_nm)) (by rwa [eAa]), eAa]
  congr 1
  have hsl := cf_slope hs
  rw [hsl]
  simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, solve, hsl,
    Initial.faceLower₁₂₃, evalP, eval_aeval_update, eval_rename, eval_constPoly]
  simp [face, update]
  refine congrArg (fun f ↦ -(MvPolynomial.eval f R) / _) ?_
  funext i
  fin_cases i <;> simp [update]

/-- **The product vanishes at the face `234`** (density on `A_a A_c N_d⁰ ≠ 0`): for `R`
irreducible, multi-affine, with the coincident slope and the pole identity at the face `234`
(`coinFour_pole_d`, taken as the hypothesis `hPd`), `coinClear_d * coinSigma_d = 0` over an
infinite field. Not a classification of `U₀`. -/
theorem coinClear_d_mul_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇)
    (hPd : ∀ v : Initial K, slope (evalP R) (v.lowerFace 3) = 0 →
      evalP R (update (v.lowerFace 3) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 3 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 6 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 0) = 0) :
    coinClear_d R s₀ s₁ s₂ s₇ * coinSigma_d R s₀ s₁ s₂ s₇ = 0 := by
  have hN := cf_rest_ne_zero hirr hR hs
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + X 6 + C s₇) *
      rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₇))) (constPoly R)))
    (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) fun w hw ↦ ?_
  · exact cf_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp)
  · exact cf_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simp)
  · exact fun h0 ↦ hN (rename_injective _
      (by decide : Injective (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16))
      (by rw [h0, map_zero]))
  simp only [map_mul] at hw
  have hd := right_ne_zero_of_mul hw
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  simp only [map_add, map_mul, eval_C, eval_X] at ha hc
  rw [eval_rename, eval_aeval_update, eval_constPoly] at hd
  rw [map_mul, eval_coinClear_d hR hs w (mul_ne_zero ha hc), eval_coinSigma_d hs w ha]
  have hP := hPd ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7,
    -(s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₇), w 9, w 10⟩ ?_ ?_ ?_
  · linear_combination ((s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇) *
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + w 6 + s₇) * (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + w 5 + s₇))
      * hP
  · rw [cf_slope hs]
    simp [Initial.lowerFace, Initial.faceLower₂₃₄, face]
    ring
  · convert hd using 2
    funext i
    fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₂₃₄, face, update]
  · intro ℓ hℓ
    rw [cf_slope hs]
    fin_cases ℓ
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₃, face] using ha
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₄, face] using ha
    · simpa [Initial.lowerFace, Initial.faceLower₁₃₄, face] using hc
    · exact absurd rfl hℓ

/-- **`coinClear_d` is nonzero** for `R` irreducible, multi-affine, `4, 6 ∈ vars R` and the
coincident slope: two split-pair cancellations (`u = 14`, `k = 6`; `u = 13`, `k = 5`) reduce to
`D₆ ≠ 0`. Not a classification of `U₀`. -/
theorem coinClear_d_ne_zero (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) :
    coinClear_d R s₀ s₁ s₂ s₇ ≠ 0 := by
  have hsp := splitPair_top hirr hR (cf_degreeOf_seven hR hs) (w := 4) (by decide) h4
  rw [hs] at hsp
  have spb : SplitPair 5 (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 5 + C s₇) := by
    have := splitPair_rename (c := (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16)) (by decide) hsp
    simp only [map_add, map_mul, rename_C, rename_X] at this
    exact this
  have spc : SplitPair 6 (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + X 6 + C s₇) := by
    have := splitPair_rename (c := (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16)) (by decide) hsp
    simp only [map_add, map_mul, rename_C, rename_X] at this
    exact this
  have a13 := cf_affIn_D hR (ψ := ![4, 7, 9, 10, 13, 14, 15, 11]) (by decide) (s := 4) (t := 6)
    (k := 13) (by decide) rfl
  have a14 := cf_affIn_D hR (ψ := ![4, 7, 9, 10, 13, 14, 15, 11]) (by decide) (s := 5) (t := 6)
    (k := 14) (by decide) rfl
  intro hE
  rw [coinClear_d] at hE
  have g2 := eq_zero_of_hsub_eq_zero (k := 6) (affIn_hsub (by decide) a14 (by cf_nm) (by cf_nm))
    (notMem_vars_hsub (by cf_nm) (by cf_nm) (by cf_nm)) spc hE
  have g1 := eq_zero_of_hsub_eq_zero (k := 5) a13 (by cf_nm) spb g2
  exact cf_bsDiff_ne_zero hR hs h6 (by decide) (by cf_nm) (rename_injective _
    (by decide : Injective (![4, 7, 9, 10, 13, 14, 15, 11] : Fin 8 → Fin 16))
    (by rw [g1, map_zero]))

/-- **Boundary identity at `X₆`**: under the hypotheses of `coinClear_d_mul_eq_zero` and
`4, 6 ∈ vars R`, `B|_{X₆ = -(s₀ X₀ + s₁ X₂ + s₂ X₃ + s₇)} = S (s₀ X₁ + s₁ X₄ + s₂ X₅ + s₇)`.
Not a classification of `U₀`. -/
theorem coinFour_boundary_d [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇)
    (hPd : ∀ v : Initial K, slope (evalP R) (v.lowerFace 3) = 0 →
      evalP R (update (v.lowerFace 3) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 3 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 6 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 0) = 0) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6
        (-(C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₇))) (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) *
        (C s₀ * X 1 + C s₁ * X 4 + C s₂ * X 5 + C s₇) := by
  have hσ := (mul_eq_zero.mp (coinClear_d_mul_eq_zero hirr hR hs hPd)).resolve_left
    (coinClear_d_ne_zero hirr hR h4 h6 hs)
  have e0 : aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 12 0)
      (C s₀ * X 1 + C s₁ * X 5 + C s₂ * X 6 + X 12 + C s₇) =
      C s₀ * X 1 + C s₁ * X 5 + C s₂ * X 6 + C s₇ := by
    simp [update]
  have e1 : aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 12 1)
      (C s₀ * X 1 + C s₁ * X 5 + C s₂ * X 6 + X 12 + C s₇) =
      C s₀ * X 1 + C s₁ * X 5 + C s₂ * X 6 + 1 + C s₇ := by
    simp [update]
  rw [coinSigma_d, hsub, e0, e1] at hσ
  have hc : rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6
        (-(C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₇))) (constPoly R)) =
      aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 8
        (-(C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₇)))
      (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R)) := by
    rw [cf_rename_aeval_update (by decide)]
    simp only [map_neg, map_add, map_mul, rename_C, rename_X]
    rfl
  refine rename_injective _
    (by decide : Injective (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)) ?_
  rw [hc]
  simp only [map_add, map_mul, rename_C, rename_X]
  have l0 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 0 = 0 := rfl
  have l1 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 1 = 1 := rfl
  have l2 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 2 = 2 := rfl
  have l4 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 4 = 5 := rfl
  have l5 : (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) 5 = 6 := rfl
  rw [l0, l1, l2, l4, l5]
  linear_combination -hσ

/-! ### The algebra of the two boundary identities -/

/-- Substitutions in two different variables commute when neither value involves the other
variable. -/
private theorem cf_aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
    (hc : j ∉ c.vars) (hd : i ∉ d.vars) (P : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) j d) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) j d)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c) P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X]
  by_cases hki : k = i
  · subst hki
    rw [update_of_ne hij, aeval_X, update_self, aeval_update_eq_self hc]
  · by_cases hkj : k = j
    · subst hkj
      rw [update_self, aeval_update_eq_self hd, update_of_ne hki, aeval_X, update_self]
    · rw [update_of_ne hkj, update_of_ne hki, aeval_X, aeval_X, update_of_ne hki,
        update_of_ne hkj]

/-- The unit difference commutes with a substitution in another variable. -/
private theorem cf_bsDiff_aeval {s t : Fin 8} (hts : t ≠ s) {v : MvPolynomial (Fin 8) K}
    (hv : t ∉ v.vars) (P : MvPolynomial (Fin 8) K) :
    bsDiff t (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s v) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s v) (bsDiff t P) := by
  rw [bsDiff, bsDiff, map_sub, cf_aeval_update_comm hts (by simp) hv,
    cf_aeval_update_comm hts (by simp) hv]

/-- The unit difference in a variable that does not occur vanishes. -/
private theorem cf_bsDiff_eq_zero {P : MvPolynomial (Fin 8) K} {t : Fin 8} (ht : t ∉ P.vars) :
    bsDiff t P = 0 := by
  rw [bsDiff, aeval_update_eq_self ht, aeval_update_eq_self ht, sub_self]

/-- `D_t` has total degree `≤ 1` when `R` does `≤ 2`. -/
private theorem cf_deg_bsDiff (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (t : Fin 8) :
    (bsDiff t (constPoly R)).totalDegree ≤ 1 := by
  have hB : (constPoly R).totalDegree ≤ 2 :=
    (totalDegree_bsZ_le (P := R) (i := 7) (affIn_of_polyMA hR 7)).trans hd
  by_cases ht : bsDiff t (constPoly R) = 0
  · rw [ht, totalDegree_zero]; exact zero_le_one
  · have := totalDegree_bsDiff_add_one_le (affIn_of_polyMA (polyMA_constPoly hR) t) ht
    omega

/-- **Two boundary identities are impossible**: for multi-affine `R` of total degree `≤ 2` with
`0 ∈ vars R` and the coincident slope `S = s₀ X₀ + s₁ X₁ + s₂ X₂ + X₄ + s₇`, the identities
`coinFour_boundary_c` and `coinFour_boundary_d` cannot both hold (they force `s₁ = 0`, then
`s₀ = 0`, then `D₀ = 0`). No irreducibility, no infinite field. Not a classification of `U₀`. -/
theorem coinFour_false_of_boundary (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (h0 : (0 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇)
    (hc : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₇))) (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) *
        (C s₀ * X 2 + C s₁ * X 4 + C s₂ * X 6 + C s₇))
    (hdd : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6
        (-(C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₇))) (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) *
        (C s₀ * X 1 + C s₁ * X 4 + C s₂ * X 5 + C s₇)) : False := by
  -- `s₁ = 0`: the left side of `hc` is affine in `X₄`.
  have h1 : s₁ = 0 := by
    have hA : AffIn 4 (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₇))) (constPoly R)) :=
      (affIn_of_polyMA (polyMA_constPoly hR) 4).aeval_update (by decide) (by cf_nm)
    have e := hA.eq_coef
    rw [hc] at e
    have z0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 0)
        ((C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) *
          (C s₀ * X 2 + C s₁ * X 4 + C s₂ * X 6 + C s₇)) =
        (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₇) * (C s₀ * X 2 + C s₂ * X 6 + C s₇) := by
      simp
    have z1 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 1)
        ((C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + X 4 + C s₇) *
          (C s₀ * X 2 + C s₁ * X 4 + C s₂ * X 6 + C s₇)) =
        (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + 1 + C s₇) *
          (C s₀ * X 2 + C s₁ + C s₂ * X 6 + C s₇) := by
      simp
    rw [z0, z1] at e
    have hq : C s₁ * (X 4 * (X 4 - 1)) = (0 : MvPolynomial (Fin 8) K) := by
      linear_combination e
    rcases mul_eq_zero.mp hq with h | h
    · exact C_eq_zero.mp h
    · exfalso
      exact mul_ne_zero
        (cf_ne_zero_of_eval (p := (X 4 : MvPolynomial (Fin 8) K)) 0 1 (by simp))
        (cf_ne_zero_of_eval (p := (X 4 - 1 : MvPolynomial (Fin 8) K)) 0 1 (by simp)) h
  subst h1
  simp only [C_0, zero_mul, add_zero] at hc hdd
  -- `s₀ = 0`: substitute the other boundary variable in each identity.
  have h0' : s₀ = 0 := by
    have k1 := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6
      (-(C s₀ * X 0 + C s₂ * X 3 + C s₇)))) hc
    have k2 := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
      (-(C s₀ * X 0 + C s₂ * X 3 + C s₇)))) hdd
    rw [cf_aeval_update_comm (by decide) (by cf_nm) (by cf_nm)] at k1
    have k := k1.symm.trans k2
    simp only [map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_apply] at k
    simp only [Fin.reduceEq, ite_false, ite_true] at k
    have hq : C s₀ * ((C s₀ * X 0 + C s₂ * X 2 + X 4 + C s₇) * (X 2 - X 1)) =
        (0 : MvPolynomial (Fin 8) K) := by
      linear_combination k
    rcases mul_eq_zero.mp hq with h | h
    · exact C_eq_zero.mp h
    · exfalso
      refine mul_ne_zero ?_ ?_ h
      · exact cf_ne_zero_of_eval 0 (fun i ↦ if i = 4 then 1 else 0) (by simp)
      · exact cf_ne_zero_of_eval 0 (fun i ↦ if i = 2 then 1 else 0) (by simp)
  subst h0'
  simp only [C_0, zero_mul, zero_add] at hc hdd
  -- Endgame: `D₀` vanishes on both boundary hyperplanes, hence is zero.
  have hP5 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C s₂ * X 3 + C s₇)))
      (bsDiff 0 (constPoly R)) = 0 := by
    rw [← cf_bsDiff_aeval (by decide) (by cf_nm), hc]
    exact cf_bsDiff_eq_zero (by cf_nm)
  have hP6 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-(C s₂ * X 3 + C s₇)))
      (bsDiff 0 (constPoly R)) = 0 := by
    rw [← cf_bsDiff_aeval (by decide) (by cf_nm), hdd]
    exact cf_bsDiff_eq_zero (by cf_nm)
  obtain ⟨μ, hμ⟩ := eq_C_mul_X_add_of_aeval_update_eq_zero (s := 5) (by cf_nm)
    (cf_deg_bsDiff hR hd 0) hP5
  rw [hμ, aeval_update_eq_self (by cf_nm)] at hP6
  rcases mul_eq_zero.mp hP6 with h | h
  · rw [C_eq_zero.mp h, C_0, zero_mul] at hμ
    exact cf_bsDiff_ne_zero hR hs h0 (by decide) (by simp only [C_0, zero_mul, zero_add]; cf_nm)
      hμ
  · exact cf_ne_zero_of_eval 0 (fun i ↦ if i = 5 then 1 else 0) (by simp) h

/-! ### Coincident poles excluded -/

/-- **Coincident poles excluded (`s₄ ≠ 0`)**: for `R` irreducible, multi-affine, of total degree
`≤ 2`, with full support and generic agreement over an infinite field, the slope
`s₀ X₀ + s₁ X₁ + s₂ X₂ + s₄ X₄ + s₇` with `s₄ ≠ 0` is impossible. Not a classification of `U₀`,
N2 or O2; not a BHCC result. -/
theorem coinFour_false [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₄ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₄ * X 4 + C s₇)
    (h4 : s₄ ≠ 0) (h : GenericAgree (evalP R)) : False := by
  obtain ⟨hs', hMA, hv', hdeg, hirr', hGA⟩ := slopeFour_normalize (s₀ := s₀) (s₁ := s₁)
    (s₂ := s₂) (s₃ := 0) (s₆ := 0) (s₇ := s₇) h4 (by rw [hs]; simp)
  simp only [zero_div, C_0, zero_mul, add_zero] at hs'
  have hR' := hMA.mpr hR
  have hirr'' := hirr'.mpr hirr
  have h' := hGA.mpr h
  have hd' : (C s₄⁻¹ * R).totalDegree ≤ 2 := hdeg ▸ hd
  have hm : ∀ j : Fin 8, j ∈ (C s₄⁻¹ * R).vars := fun j ↦ by
    rw [hv', hv]; exact Finset.mem_univ _
  exact coinFour_false_of_boundary hR' hd' (hm 0) hs'
    (coinFour_boundary_c hirr'' hR' (hm 4) (hm 5) hs' (coinFour_pole_c hR' hs' h'))
    (coinFour_boundary_d hirr'' hR' (hm 4) (hm 6) hs' (coinFour_pole_d hR' hs' h'))

/-- **Coincident poles excluded (`s₆ ≠ 0`)**: the reversal of `coinFour_false`; the slope
`s₀ X₀ + s₂ X₂ + s₃ X₃ + s₆ X₆ + s₇` with `s₆ ≠ 0` is impossible (same hypotheses). Not a
classification of `U₀`, N2 or O2; not a BHCC result. -/
theorem coinSix_false [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₂ s₃ s₆ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)
    (h6 : s₆ ≠ 0) (h : GenericAgree (evalP R)) : False := by
  have hs' : slopePoly (rename (Symmetry.gen 2) R) = C s₀ * X 0 + C s₃ * X 1 + C s₂ * X 2 +
      C s₆ * X 4 + C s₇ := by
    rw [slopePoly_rename_gen_two, hs]
    simp only [map_add, map_mul, rename_C, rename_X]
    have e0 : Symmetry.gen 2 0 = 0 := rfl
    have e2 : Symmetry.gen 2 2 = 2 := rfl
    have e3 : Symmetry.gen 2 3 = 1 := rfl
    have e6 : Symmetry.gen 2 6 = 4 := rfl
    rw [e0, e2, e3, e6]
    ring
  have hv' : (rename (Symmetry.gen 2) R).vars = Finset.univ := by
    ext j
    simp only [mem_vars_rename_gen_two_iff, hv, Finset.mem_univ]
  exact coinFour_false (irreducible_rename_gen_two hirr) (polyMA_rename_gen_two hR)
    ((totalDegree_rename_gen_two R).symm ▸ hd) hv' hs' h6 (genericAgree_rename_gen_two h)

end

end IntegrableSystems.CubeType
