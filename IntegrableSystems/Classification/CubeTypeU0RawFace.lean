module

public import IntegrableSystems.Classification.CubeTypeU0BaseSlope

/-!
# Slope reduction, raw case I: upper face `1` with pivot `x₁₂`

Blueprint chapter `Classification_CubeTypeU0RawFace`.

The *raw case* of the slope reduction R2 is a slope free of the pair slots `4, 5, 6`, normalised
to `slopePoly R = S = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇`. Write
`B = constPoly R` and `D_t = bsDiff t B`.

* `rawSlope_not_irreducible`: if `B` vanishes on `X₁ = -(s₀ X₀ + s₂ X₂ + s₃ X₃ + s₇)`, then
  `R = S (X₇ + D₁)` is not irreducible.
* `rawClear₁`, `eval_rawClear₁`, `rawClear₁_eq_zero`: the cleared boundary polynomial of upper
  face `1` (pivot `x₁₂`) and its vanishing under generic agreement.
* `rawFace_one`: the face alternative `F_A ∨ F_B` on `D₆`.
* `eval_secondDiff`, `rawMix_one`, `rawMix_two`: mixed second differences on upper face `1`.

Scope: necessary conditions for a generically agreeing `R` in the raw case. Nothing here
classifies `U₀`, N2 or O2, and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — raw-case face alternative -/

section Vars

variable {σ : Type*} [DecidableEq σ]

private theorem rf_nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem rf_nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

omit [DecidableEq σ] in
private theorem rf_nm_X {k i : σ} (h : k ≠ i) : k ∉ (X i : MvPolynomial σ K).vars := by
  rw [vars_X]; simpa using h

omit [DecidableEq σ] in
private theorem rf_nm_C {k : σ} (a : K) : k ∉ (C a : MvPolynomial σ K).vars := by
  simp [vars_C]

/-- Variables of the affine form `a X_i + X_j + b X_k + d X_l + e`. -/
private theorem rf_nm_lin {m i j k l : σ} (hi : m ≠ i) (hj : m ≠ j) (hk : m ≠ k) (hl : m ≠ l)
    (a b d e : K) : m ∉ (C a * X i + X j + C b * X k + C d * X l + C e : MvPolynomial σ K).vars :=
  rf_nm_add (rf_nm_add (rf_nm_add (rf_nm_add (rf_nm_mul (rf_nm_C a) (rf_nm_X hi)) (rf_nm_X hj))
    (rf_nm_mul (rf_nm_C b) (rf_nm_X hk))) (rf_nm_mul (rf_nm_C d) (rf_nm_X hl))) (rf_nm_C e)

private theorem rf_nm_neg_lin {m i k l : σ} (hi : m ≠ i) (hk : m ≠ k) (hl : m ≠ l) (a b d e : K) :
    m ∉ (-(C a * X i + C b * X k + C d * X l + C e) : MvPolynomial σ K).vars := by
  rw [vars_neg]
  exact rf_nm_add (rf_nm_add (rf_nm_add (rf_nm_mul (rf_nm_C a) (rf_nm_X hi))
    (rf_nm_mul (rf_nm_C b) (rf_nm_X hk))) (rf_nm_mul (rf_nm_C d) (rf_nm_X hl))) (rf_nm_C e)

/-- The affine form `a X_i + X_j + b X_k + d X_l + e` (`j ∉ {i, k, l}`) is nonzero. -/
private theorem rf_lin_ne_zero {i j k l : σ} (hi : j ≠ i) (hk : j ≠ k) (hl : j ≠ l) (a b d e : K) :
    (C a * X i + X j + C b * X k + C d * X l + C e : MvPolynomial σ K) ≠ 0 := by
  intro h
  have h1 := congrArg (eval (Pi.single j (1 : K))) h
  have h0 := congrArg (MvPolynomial.eval (0 : σ → K)) h
  simp [hi.symm, hk.symm, hl.symm] at h1 h0
  have : (1 : K) = 0 := by linear_combination h1 - h0
  exact one_ne_zero this

end Vars

variable {R : MvPolynomial (Fin 8) K} {s₀ s₂ s₃ s₇ : K}

/-- A unit has zero unit difference. -/
private theorem rf_bsDiff_of_isUnit {p : MvPolynomial (Fin 8) K} (hu : IsUnit p) (i : Fin 8) :
    bsDiff i p = 0 := by
  obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  simp [bsDiff]

/-! ### Divisibility by the slope -/

/-- **Vanishing on the slope hyperplane contradicts irreducibility** (raw case): if
`constPoly R` vanishes at `X₁ = -(s₀ X₀ + s₂ X₂ + s₃ X₃ + s₇)`, then `R = S (X₇ + D₁)` with
`S = s₀ X₀ + X₁ + s₂ X₂ + s₃ X₃ + s₇`, so `R` is not irreducible. Not a classification of `U₀`. -/
theorem rawSlope_not_irreducible (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1
      (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇))) (constPoly R) = 0) :
    ¬ Irreducible R := by
  intro hirr
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) 1).eq_bsZ_add
  have n0 := self_notMem_vars_bsZ 1 (constPoly R)
  have n1 := self_notMem_vars_bsDiff 1 (constPoly R)
  have h7 : (7 : Fin 8) ∉ (bsDiff 1 (constPoly R)).vars := notMem_vars_bsDiff 1 fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this
  have e : bsZ 1 (constPoly R) =
      (C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇) * bsDiff 1 (constPoly R) := by
    have := h0
    rw [hB, map_add, map_mul, aeval_X, update_self, aeval_update_eq_self n0,
      aeval_update_eq_self n1] at this
    linear_combination this
  have hRe : R = (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) *
      (X 7 + bsDiff 1 (constPoly R)) := by
    conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, e]
    ring
  rcases hirr.isUnit_or_isUnit hRe with hu | hu
  · have := rf_bsDiff_of_isUnit hu 1
    simp only [bsDiff, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_self,
      update_of_ne (show (0 : Fin 8) ≠ 1 by decide), update_of_ne (show (2 : Fin 8) ≠ 1 by decide),
      update_of_ne (show (3 : Fin 8) ≠ 1 by decide)] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this
  · have := rf_bsDiff_of_isUnit hu 7
    rw [bsDiff, map_add, map_add, aeval_X, aeval_X, update_self, update_self,
      aeval_update_eq_self h7, aeval_update_eq_self h7] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this

/-! ### Shared machinery -/

/-- Evaluation of three cleared substitutions with a denominator per step. -/
private theorem rf_eval_hsub_three {G N₀ N₁ N₂ h₀ h₁ h₂ : MvPolynomial (Fin 16) K}
    {u₀ u₁ u₂ : Fin 16} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (a₀ : AffIn u₀ G) (a₁ : AffIn u₁ G) (a₂ : AffIn u₂ G)
    (n₀₁ : u₁ ∉ N₀.vars) (n₀₂ : u₂ ∉ N₀.vars) (n₁₂ : u₂ ∉ N₁.vars)
    (k₀₁ : u₁ ∉ h₀.vars) (k₀₂ : u₂ ∉ h₀.vars) (k₁₂ : u₂ ∉ h₁.vars)
    {w : Fin 16 → K} (hh₀ : eval w h₀ ≠ 0) (hh₁ : eval w h₁ ≠ 0) (hh₂ : eval w h₂ ≠ 0) :
    eval w (hsub (hsub (hsub G u₀ N₀ h₀) u₁ N₁ h₁) u₂ N₂ h₂) =
      eval w h₀ * eval w h₁ * eval w h₂ *
        eval (update (update (update w u₂ (-eval w N₂ / eval w h₂)) u₁
          (-eval w N₁ / eval w h₁)) u₀ (-eval w N₀ / eval w h₀)) G := by
  have A1 : AffIn u₁ (hsub G u₀ N₀ h₀) := affIn_hsub h01.symm a₁ n₀₁ k₀₁
  have A2 : AffIn u₂ (hsub (hsub G u₀ N₀ h₀) u₁ N₁ h₁) :=
    affIn_hsub h12.symm (affIn_hsub h02.symm a₂ n₀₂ k₀₂) n₁₂ k₁₂
  rw [eval_hsub A2 hh₂]
  set w₂ := update w u₂ (-eval w N₂ / eval w h₂)
  have e2h : eval w₂ h₁ = eval w h₁ := eval_update_of_notMem_vars k₁₂ _ _
  have e2h₀ : eval w₂ h₀ = eval w h₀ := eval_update_of_notMem_vars k₀₂ _ _
  rw [eval_hsub A1 (by rwa [e2h]), e2h, eval_update_of_notMem_vars n₁₂]
  set w₁ := update w₂ u₁ (-eval w N₁ / eval w h₁)
  have e1h : eval w₁ h₀ = eval w h₀ := by rw [eval_update_of_notMem_vars k₀₁, e2h₀]
  rw [eval_hsub a₀ (by rwa [e1h]), e1h, eval_update_of_notMem_vars n₀₁,
    eval_update_of_notMem_vars n₀₂]
  ring

/-- Evaluating a renamed affine substitution of `constPoly R`. -/
private theorem rf_eval_rename_sub (R : MvPolynomial (Fin 8) K) (ψ : Fin 8 → Fin 16)
    (s i k l : Fin 8) (a b d e : K) (w : Fin 16 → K) :
    eval w (rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s
      (-(C a * X i + C b * X k + C d * X l + C e))) (constPoly R))) =
      evalP R (update (update (w ∘ ψ) s
        (-(a * w (ψ i) + b * w (ψ k) + d * w (ψ l) + e))) 7 0) := by
  rw [eval_rename, eval_aeval_update, eval_constPoly]
  simp only [map_neg, map_add, map_mul, eval_C, eval_X, Function.comp_apply]

private theorem rf_eval_rename (R : MvPolynomial (Fin 8) K) (ψ : Fin 8 → Fin 16)
    (w : Fin 16 → K) : eval w (rename ψ (constPoly R)) = evalP R (update (w ∘ ψ) 7 0) := by
  rw [eval_rename, eval_constPoly]

private theorem rf_eval_lin (i j k l : Fin 16) (a b d e : K) (w : Fin 16 → K) :
    eval w (C a * X i + X j + C b * X k + C d * X l + C e : MvPolynomial (Fin 16) K) =
      a * w i + w j + b * w k + d * w l + e := by
  simp

/-- The upper-face rest polynomial is affine in each solved slot. -/
private theorem rf_affIn_G (hR : PolyMA R) {ψ : Fin 8 → Fin 16} (hψ : Injective ψ) {s : Fin 8}
    (hs1 : s ≠ 1) (hs0 : s ≠ 0) (hs2 : s ≠ 2) (hs3 : s ≠ 3) {k : Fin 16} (hk : ψ s = k) :
    AffIn k (rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1
      (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇))) (constPoly R))) :=
  hk ▸ affIn_rename hψ
    ((affIn_of_polyMA (polyMA_constPoly hR) s).aeval_update hs1
      (rf_nm_neg_lin hs0 hs2 hs3 s₀ s₂ s₃ s₇))

/-- The slope function of the raw case. -/
private theorem rf_slope (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (f : Fin 8 → K) : slope (evalP R) f = s₀ * f 0 + f 1 + s₂ * f 2 + s₃ * f 3 + s₇ := by
  rw [← eval_slopePoly, hs]
  simp

/-! ### Upper face `1` -/

/-- **The cleared boundary polynomial of upper face `1`** (raw case, pivot `x₁₂ = w₅`): the
solved values of the lower faces `123, 124, 134` substituted into the upper-face rest
polynomial `G` (slot `1` on the slope hyperplane), with denominators `A₁₂₃, A₁₂₄, A₁₃₄`. In the
two substituted lower faces the pivot is replaced inside the face by renaming slot `7`
(a fresh variable) to the missing coordinate (`x₁₄ = w₇`, resp. `x₁₃ = w₆`). -/
def rawClear₁ (R : MvPolynomial (Fin 8) K) (s₀ s₂ s₃ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (hsub
    (rename (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1
        (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇))) (constPoly R)))
    12 (rename (![0, 1, 2, 3, 11, 6, 8, 7] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (constPoly R)))
    (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇))
    13 (rename (![0, 1, 2, 4, 11, 7, 9, 6] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (constPoly R)))
    (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₇))
    14 (rename (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16) (constPoly R))
    (C s₀ * X 0 + X 1 + C s₂ * X 3 + C s₃ * X 4 + C s₇)

/-- **Evaluation of `rawClear₁`**: where `A₁₂₃ A₁₂₄ A₁₃₄ ≠ 0` it is `A₁₂₃ A₁₂₄ A₁₃₄` times the
upper face `1` equation (slot `7 = 0`) at the packet with `x₁₂ = -(s₀ w₁ + s₂ w₆ + s₃ w₇ + s₇)`. -/
theorem eval_rawClear₁ (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 3 + s₇) * (s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 4 + s₇) *
      (s₀ * w 0 + w 1 + s₂ * w 3 + s₃ * w 4 + s₇) ≠ 0) :
    eval w (rawClear₁ R s₀ s₂ s₃ s₇) =
      (s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 3 + s₇) * (s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 4 + s₇) *
        (s₀ * w 0 + w 1 + s₂ * w 3 + s₃ * w 4 + s₇) *
      evalP R (update ((⟨w 0, w 1, w 2, w 3, w 4, -(s₀ * w 1 + s₂ * w 6 + s₃ * w 7 + s₇), w 6, w 7,
        w 8, w 9, w 10⟩ : Initial K).upperFace (evalP R) 0) 7 0) := by
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hA)
  have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hA)
  have h₃ := right_ne_zero_of_mul hA
  rw [rawClear₁, rf_eval_hsub_three (u₀ := 12) (u₁ := 13) (u₂ := 14) (by decide) (by decide)
    (by decide)
    (rf_affIn_G hR (by decide) (s := 4) (k := 12) (by decide) (by decide) (by decide) (by decide)
      rfl)
    (rf_affIn_G hR (by decide) (s := 5) (k := 13) (by decide) (by decide) (by decide) (by decide)
      rfl)
    (rf_affIn_G hR (by decide) (s := 6) (k := 14) (by decide) (by decide) (by decide) (by decide)
      rfl)
    (notMem_vars_rename_of_forall_ne (by decide) _) (notMem_vars_rename_of_forall_ne (by decide) _)
    (notMem_vars_rename_of_forall_ne (by decide) _)
    (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _)
    (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _)
    (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _)
    (by rwa [rf_eval_lin]) (by rwa [rf_eval_lin]) (by rwa [rf_eval_lin])]
  simp only [rf_eval_lin, rf_eval_rename_sub, rf_eval_rename]
  congr 1
  have hsl := rf_slope hs
  simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    solve, hsl, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄]
  congr 1
  funext j
  fin_cases j <;> simp [face, update] <;> congr 3 <;> funext i <;> fin_cases i <;>
    (simp [update] <;> ring)

/-- **`rawClear₁` vanishes** under generic agreement (infinite field): density on
`A₁₂₃ A₁₂₄ A₁₃₄ A₂₃₄ σ₄ ≠ 0` and weak pair agreement on upper faces `0, 3`. -/
theorem rawClear₁_eq_zero [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h : GenericAgree (evalP R)) : rawClear₁ R s₀ s₂ s₃ s₇ = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) *
      (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₇) *
      (C s₀ * X 0 + X 1 + C s₂ * X 3 + C s₃ * X 4 + C s₇) *
      (C s₀ * X 0 + X 2 + C s₂ * X 3 + C s₃ * X 4 + C s₇) *
      (C s₀ * X 4 + X 7 + C s₂ * X 9 + C s₃ * X 10 + C s₇))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _)
      (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _))
      (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _))
      (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _))
      (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _)) fun w hw ↦ ?_
  simp only [map_mul, rf_eval_lin] at hw
  have hσ := right_ne_zero_of_mul hw
  have h234 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hA := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hA)
  have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hA)
  have h₃ := right_ne_zero_of_mul hA
  rw [eval_rawClear₁ hR hs w hA]
  set v : Initial K := ⟨w 0, w 1, w 2, w 3, w 4, -(s₀ * w 1 + s₂ * w 6 + s₃ * w 7 + s₇), w 6,
    w 7, w 8, w 9, w 10⟩
  have hl : ∀ ℓ, slope (evalP R) (v.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [rf_slope hs]
    fin_cases ℓ <;>
      simpa [v, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
  have key := const_mul_slope_eq_of_genericAgree (multiAffine_evalP hR) h v hl 0 3
  have hu0 : slope (evalP R) (v.upperFace (evalP R) 0) = 0 := by
    rw [rf_slope hs]
    simp [v, Initial.upperFace, Initial.faceUpper₁, face]
    ring
  have hu3 : slope (evalP R) (v.upperFace (evalP R) 3) ≠ 0 := by
    rw [rf_slope hs]
    simpa [v, Initial.upperFace, Initial.faceUpper₄, face] using hσ
  rw [hu0, mul_zero] at key
  rw [(mul_eq_zero.mp key).resolve_right hu3, mul_zero]

/-! ### The face alternative -/

/-- Substitutions in two different variables commute when neither value involves the other
variable. -/
private theorem rf_aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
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

private theorem rf_bsDiff_aeval {s t : Fin 8} (hts : t ≠ s) {v : MvPolynomial (Fin 8) K}
    (hv : t ∉ v.vars) (P : MvPolynomial (Fin 8) K) :
    bsDiff t (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s v) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s v) (bsDiff t P) := by
  rw [bsDiff, bsDiff, map_sub, rf_aeval_update_comm hts (by simp) hv,
    rf_aeval_update_comm hts (by simp) hv]

/-- A split pair with constant denominator in the private variable. -/
private theorem rf_splitPair {P h : MvPolynomial (Fin 8) K} {t : Fin 8} (hP : AffIn t P)
    (ht : t ∉ h.vars) (hh : h ≠ 0) (hD : bsDiff t P ≠ 0) : SplitPair t P h :=
  ⟨bsZ t P, bsDiff t P, h, 0, self_notMem_vars_bsZ _ _, self_notMem_vars_bsDiff _ _, ht,
    by simp, hP.eq_bsZ_add, by ring, by rw [zero_mul, sub_zero]; exact mul_ne_zero hh hD⟩

/-- The substituted lower numerator splits in its private variable over the raw slope. -/
private theorem rf_splitPair_sub (hR : PolyMA R) {s t i k l : Fin 8} {a b d e : K} (hts : t ≠ s)
    (hti : t ≠ i) (htk : t ≠ k) (htl : t ≠ l)
    (hne : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s
      (-(C a * X i + C b * X k + C d * X l + C e))) (bsDiff t (constPoly R)) ≠ 0)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ≠ 2) (ht3 : t ≠ 3) :
    SplitPair t (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s
      (-(C a * X i + C b * X k + C d * X l + C e))) (constPoly R))
      (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) :=
  rf_splitPair ((affIn_of_polyMA (polyMA_constPoly hR) t).aeval_update hts
      (rf_nm_neg_lin hti htk htl a b d e)) (rf_nm_lin ht0 ht1 ht2 ht3 _ _ _ _)
    (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _)
    (by rwa [rf_bsDiff_aeval hts (rf_nm_neg_lin hti htk htl a b d e)])

/-- The unsubstituted lower numerator splits in its private variable over the raw slope. -/
private theorem rf_splitPair_plain (hR : PolyMA R) {t : Fin 8} (hne : bsDiff t (constPoly R) ≠ 0)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ≠ 2) (ht3 : t ≠ 3) :
    SplitPair t (constPoly R) (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) :=
  rf_splitPair (affIn_of_polyMA (polyMA_constPoly hR) t) (rf_nm_lin ht0 ht1 ht2 ht3 _ _ _ _)
    (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _) hne

private theorem rf_splitPair_rename {φ : Fin 8 → Fin 16} (hφ : Injective φ) {t : Fin 8}
    {P : MvPolynomial (Fin 8) K}
    (hsp : SplitPair t P (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇))
    {k i₀ i₁ i₂ i₃ : Fin 16} (hk : φ t = k) (h₀ : φ 0 = i₀) (h₁ : φ 1 = i₁) (h₂ : φ 2 = i₂)
    (h₃ : φ 3 = i₃) :
    SplitPair k (rename φ P) (C s₀ * X i₀ + X i₁ + C s₂ * X i₂ + C s₃ * X i₃ + C s₇) := by
  have := splitPair_rename hφ hsp
  rwa [hk, map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, rename_C, rename_C,
    rename_C, rename_C, rename_X, rename_X, rename_X, rename_X, h₀, h₁, h₂, h₃] at this

/-- A pair–pair coefficient `D_t` (`t ∉ {0, 1, 2, 3, 7}`) is nonzero once `t ∈ vars R`. -/
private theorem rf_bsDiff_ne_zero (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    {t : Fin 8} (ht7 : t ≠ 7) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ≠ 2) (ht3 : t ≠ 3)
    (ht : t ∈ R.vars) : bsDiff t (constPoly R) ≠ 0 := by
  intro h0
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) t).eq_bsZ_add
  rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, h0, mul_zero, add_zero] at ht
  exact rf_nm_add (rf_nm_mul (rf_nm_X ht7) (rf_nm_lin ht0 ht1 ht2 ht3 _ _ _ _))
    (self_notMem_vars_bsZ t _) ht

/-- **Face alternative on upper face `1`, raw slope**: for irreducible multi-affine `R` with
`slopePoly R = s₀ X₀ + X₁ + s₂ X₂ + s₃ X₃ + s₇`, `6 ∈ vars R` and generic agreement (infinite
field), `D₆` vanishes on `X₄ = -(s₀ X₁ + s₂ X₅ + s₃ X₇ + s₇)` (`F_A`) or on
`X₄ = -(s₀ X₁ + s₃ X₅ + s₂ X₇ + s₇)` (`F_B`). Not a classification of `U₀`. -/
theorem rawFace_one [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h : GenericAgree (evalP R)) (hirr : Irreducible R) (h6 : (6 : Fin 8) ∈ R.vars) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0 := by
  by_contra hne
  obtain ⟨hFA, hFB⟩ := not_or.mp hne
  have hD := rf_bsDiff_ne_zero hR hs (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hE := rawClear₁_eq_zero hR hs h
  rw [rawClear₁] at hE
  have a12 := rf_affIn_G hR (s₀ := s₀) (s₂ := s₂) (s₃ := s₃) (s₇ := s₇)
    (ψ := ![1, 11, 6, 7, 12, 13, 14, 15]) (by decide) (s := 4) (k := 12)
    (by decide) (by decide) (by decide) (by decide) rfl
  have a13 := rf_affIn_G hR (s₀ := s₀) (s₂ := s₂) (s₃ := s₃) (s₇ := s₇)
    (ψ := ![1, 11, 6, 7, 12, 13, 14, 15]) (by decide) (s := 5) (k := 13)
    (by decide) (by decide) (by decide) (by decide) rfl
  have a14 := rf_affIn_G hR (s₀ := s₀) (s₂ := s₂) (s₃ := s₃) (s₇ := s₇)
    (ψ := ![1, 11, 6, 7, 12, 13, 14, 15]) (by decide) (s := 6) (k := 14)
    (by decide) (by decide) (by decide) (by decide) rfl
  have g2 := eq_zero_of_hsub_eq_zero (k := 10)
    (affIn_hsub (by decide) (affIn_hsub (by decide) a14
      (notMem_vars_rename_of_forall_ne (by decide) _)
      (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _))
      (notMem_vars_rename_of_forall_ne (by decide) _)
      (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _))
    (notMem_vars_hsub (notMem_vars_hsub (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _)
      (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _))
      (notMem_vars_rename_of_forall_ne (by decide) _)
      (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _))
    (rf_splitPair_rename (φ := ![0, 1, 3, 4, 6, 7, 10, 15]) (by decide)
      (rf_splitPair_plain hR (t := 6) hD (by decide) (by decide) (by decide) (by decide))
      rfl rfl rfl rfl rfl) hE
  have g1 := eq_zero_of_hsub_eq_zero (k := 9)
    (affIn_hsub (by decide) a13 (notMem_vars_rename_of_forall_ne (by decide) _)
      (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _))
    (notMem_vars_hsub (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _)
      (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _))
    (rf_splitPair_rename (φ := ![0, 1, 2, 4, 11, 7, 9, 6]) (by decide)
      (rf_splitPair_sub hR (s := 4) (t := 6) (by decide) (by decide) (by decide) (by decide) hFB
        (by decide) (by decide) (by decide) (by decide)) rfl rfl rfl rfl rfl) g2
  have g0 := eq_zero_of_hsub_eq_zero (k := 8) a12 (notMem_vars_rename_of_forall_ne (by decide) _)
    (rf_splitPair_rename (φ := ![0, 1, 2, 3, 11, 6, 8, 7]) (by decide)
      (rf_splitPair_sub hR (s := 4) (t := 6) (by decide) (by decide) (by decide) (by decide) hFA
        (by decide) (by decide) (by decide) (by decide)) rfl rfl rfl rfl rfl) g1
  exact rawSlope_not_irreducible hR hs
    (rename_injective _ (by decide : Injective (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16))
      (by rw [g0, map_zero])) hirr

/-! ### Mixed second differences -/

/-- Bi-affine expansion of a polynomial affine in two variables. -/
private theorem rf_biaffine {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {i j : σ}
    (hij : i ≠ j) (hi : AffIn i P) (hj : AffIn j P) (f : σ → K) (a b : K) :
    eval (update (update f i a) j b) P =
      eval (update (update f i 0) j 0) P +
        a * (eval (update (update f i 1) j 0) P - eval (update (update f i 0) j 0) P) +
        b * (eval (update (update f i 0) j 1) P - eval (update (update f i 0) j 0) P) +
        a * b * (eval (update (update f i 1) j 1) P - eval (update (update f i 1) j 0) P -
          eval (update (update f i 0) j 1) P + eval (update (update f i 0) j 0) P) := by
  have hA : ∀ a c, eval (update (update f i a) j c) P = eval (update (update f i 0) j c) P +
      a * (eval (update (update f i 1) j c) P - eval (update (update f i 0) j c) P) := by
    intro a c
    rw [update_comm hij a c f, update_comm hij 0 c f, update_comm hij 1 c f]
    exact hi.eval_update _ a
  rw [hj.eval_update (update f i a) b, hA a 0, hA a 1]
  ring

/-- **Second difference of a polynomial affine in two slots**: the mixed second difference with
steps `α, β` is `α β` times the iterated unit difference. Project-local (the bilinear part of a
bi-affine polynomial). -/
theorem eval_secondDiff {P : MvPolynomial (Fin 8) K} {i j : Fin 8} (hij : i ≠ j) (hi : AffIn i P)
    (hj : AffIn j P) (f : Fin 8 → K) (α β : K) :
    eval (update (update f i (f i + α)) j (f j + β)) P - eval (update f i (f i + α)) P -
      eval (update f j (f j + β)) P + eval f P = α * β * eval f (bsDiff i (bsDiff j P)) := by
  have e1 : update f i (f i + α) = update (update f i (f i + α)) j (f j) := by
    rw [← update_of_ne hij.symm (f i + α) f, update_eq_self]
  have e2 : update f j (f j + β) = update (update f i (f i)) j (f j + β) := by
    rw [update_eq_self]
  have h1 := rf_biaffine hij hi hj f (f i + α) (f j + β)
  have h2 := rf_biaffine hij hi hj f (f i + α) (f j)
  have h3 := rf_biaffine hij hi hj f (f i) (f j + β)
  have h4 := rf_biaffine hij hi hj f (f i) (f j)
  rw [update_eq_self, update_eq_self] at h4
  rw [eval_bsDiff, eval_bsDiff, eval_bsDiff, h1, e1, h2, e2, h3, h4]
  ring

/-- One-step shift of a polynomial affine in `X_u`. -/
private theorem rf_eval_shift {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {u : σ}
    (hP : AffIn u P) (x : σ → K) (t : K) :
    eval (update x u (x u + t)) P =
      eval x P + t * (eval (update x u 1) P - eval (update x u 0) P) := by
  have h1 := hP.eval_update x (x u + t)
  have h2 := hP.eval_update x (x u)
  rw [update_eq_self] at h2
  rw [h1, h2]
  ring

/-- Evaluating a renamed unit difference. -/
private theorem rf_eval_rename_bsDiff {φ : Fin 8 → Fin 16} (hφ : Injective φ) {t : Fin 8}
    {k : Fin 16} (hk : φ t = k) (P : MvPolynomial (Fin 8) K) (w : Fin 16 → K) :
    eval w (rename φ (bsDiff t P)) =
      eval (update w k 1) (rename φ P) - eval (update w k 0) (rename φ P) := by
  subst hk
  rw [eval_rename, eval_rename, eval_rename, update_comp_eq_of_injective _ hφ,
    update_comp_eq_of_injective _ hφ, eval_bsDiff]

/-- The mixed unit difference of the upper-face rest polynomial `G` in two solved slots is an
evaluation of the iterated unit difference of `constPoly R`. -/
private theorem rf_mixed_G {s t : Fin 8} {k l : Fin 16} {G : MvPolynomial (Fin 16) K}
    (hG : G = rename (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1
        (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇))) (constPoly R)))
    (hk : (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16) s = k)
    (hl : (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16) t = l)
    (hs1 : s ≠ 1) (ht1 : t ≠ 1) (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hs2 : s ≠ 2) (ht2 : t ≠ 2)
    (hs3 : s ≠ 3) (ht3 : t ≠ 3) (Y : Fin 16 → K) :
    eval (update (update Y k 1) l 1) G - eval (update (update Y k 1) l 0) G -
        eval (update (update Y k 0) l 1) G + eval (update (update Y k 0) l 0) G =
      eval (update (Y ∘ (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)) 1
        (eval (Y ∘ (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16))
          (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇))))
        (bsDiff s (bsDiff t (constPoly R))) := by
  have hψ : Injective (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16) := by decide
  subst hk hl
  have e : ∀ a b : K, eval (update (update Y ((![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16) s)
      a) ((![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16) t) b) G =
      eval (update (update (update (Y ∘ (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)) 1
        (eval (Y ∘ (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16))
          (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇)))) s a) t b) (constPoly R) := by
    intro a b
    rw [hG, eval_rename, update_comp_eq_of_injective _ hψ, update_comp_eq_of_injective _ hψ,
      eval_aeval_update, eval_update_of_notMem_vars (rf_nm_neg_lin ht0 ht2 ht3 _ _ _ _),
      eval_update_of_notMem_vars (rf_nm_neg_lin hs0 hs2 hs3 _ _ _ _), update_comm ht1,
      update_comm hs1]
  rw [e, e, e, e, eval_bsDiff, eval_bsDiff, eval_bsDiff]
  ring

/-- The upper face `1` equation at the three solved values vanishes on the locus
`A₁₂₃ A₁₂₄ A₁₃₄ ≠ 0` (from `rawClear₁_eq_zero`). -/
private theorem rf_zero_on_locus [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h : GenericAgree (evalP R)) (w : Fin 16 → K)
    (h₁ : s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 3 + s₇ ≠ 0)
    (h₂ : s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 4 + s₇ ≠ 0)
    (h₃ : s₀ * w 0 + w 1 + s₂ * w 3 + s₃ * w 4 + s₇ ≠ 0) :
    MvPolynomial.eval (update (update (update w 14
      (-MvPolynomial.eval w (rename (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16) (constPoly R)) /
        (s₀ * w 0 + w 1 + s₂ * w 3 + s₃ * w 4 + s₇))) 13
      (-MvPolynomial.eval w (rename (![0, 1, 2, 4, 11, 7, 9, 6] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (constPoly R))) /
        (s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 4 + s₇))) 12
      (-MvPolynomial.eval w (rename (![0, 1, 2, 3, 11, 6, 8, 7] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (constPoly R))) /
        (s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 3 + s₇)))
      (rename (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1
          (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇))) (constPoly R))) = 0 := by
  have hE := congrArg (MvPolynomial.eval w) (rawClear₁_eq_zero hR hs h)
  rw [rawClear₁, rf_eval_hsub_three (u₀ := 12) (u₁ := 13) (u₂ := 14) (by decide) (by decide)
    (by decide)
    (rf_affIn_G hR (by decide) (s := 4) (k := 12) (by decide) (by decide) (by decide) (by decide)
      rfl)
    (rf_affIn_G hR (by decide) (s := 5) (k := 13) (by decide) (by decide) (by decide) (by decide)
      rfl)
    (rf_affIn_G hR (by decide) (s := 6) (k := 14) (by decide) (by decide) (by decide) (by decide)
      rfl)
    (notMem_vars_rename_of_forall_ne (by decide) _) (notMem_vars_rename_of_forall_ne (by decide) _)
    (notMem_vars_rename_of_forall_ne (by decide) _)
    (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _)
    (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _)
    (rf_nm_lin (by decide) (by decide) (by decide) (by decide) _ _ _ _)
    (by rwa [rf_eval_lin]) (by rwa [rf_eval_lin]) (by rwa [rf_eval_lin]), map_zero] at hE
  simp only [rf_eval_lin] at hE
  exact (mul_eq_zero.mp hE).resolve_left (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)

/-- **Mixed second difference (M1) on upper face `1`, raw slope**: for multi-affine `R` of total
degree `≤ 2` with `slopePoly R = s₀ X₀ + X₁ + s₂ X₂ + s₃ X₃ + s₇`, `6 ∈ vars R` and generic
agreement (infinite field), `q₄₆ = bsDiff 4 D₆` vanishes or `F_A = 0`. No irreducibility. Not a
classification of `U₀`. -/
theorem rawMix_one [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h : GenericAgree (evalP R)) (hd : R.totalDegree ≤ 2) (h6 : (6 : Fin 8) ∈ R.vars) :
    bsDiff 4 (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0 := by
  have hD := rf_bsDiff_ne_zero hR hs (by decide) (by decide) (by decide) (by decide) (by decide) h6
  by_cases hq0 : bsDiff 4 (bsDiff 6 (constPoly R)) = 0
  · exact Or.inl hq0
  right
  have hB : (constPoly R).totalDegree ≤ 2 :=
    (totalDegree_bsZ_le (P := R) (i := 7) (affIn_of_polyMA hR 7)).trans hd
  have d1 := totalDegree_bsDiff_add_one_le (affIn_of_polyMA (polyMA_constPoly hR) 6) hD
  have d2 := totalDegree_bsDiff_add_one_le
    ((affIn_of_polyMA (polyMA_constPoly hR) 4).bsDiff (by decide : (4 : Fin 8) ≠ 6)) hq0
  obtain ⟨q, hq⟩ : ∃ q : K, bsDiff 4 (bsDiff 6 (constPoly R)) = C q :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (Fin 16) K,
      G = rename (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1
          (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇))) (constPoly R)) := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N : MvPolynomial (Fin 16) K,
      N = rename (![0, 1, 2, 3, 11, 6, 8, 7] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (constPoly R)) := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N : MvPolynomial (Fin 16) K,
      N = rename (![0, 1, 2, 4, 11, 7, 9, 6] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (constPoly R)) := ⟨_, rfl⟩
  obtain ⟨N₃, hN₃⟩ : ∃ N : MvPolynomial (Fin 16) K,
      N = rename (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16) (constPoly R) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : (Fin 16 → K) → Fin 16 → K, ∀ x, W x =
      update (update (update x 14
        (-MvPolynomial.eval x N₃ / (s₀ * x 0 + x 1 + s₂ * x 3 + s₃ * x 4 + s₇))) 13
        (-MvPolynomial.eval x N₂ / (s₀ * x 0 + x 1 + s₂ * x 2 + s₃ * x 4 + s₇))) 12
        (-MvPolynomial.eval x N₁ / (s₀ * x 0 + x 1 + s₂ * x 2 + s₃ * x 3 + s₇)) :=
    ⟨_, fun _ ↦ rfl⟩
  have Z : ∀ x : Fin 16 → K, s₀ * x 0 + x 1 + s₂ * x 2 + s₃ * x 3 + s₇ ≠ 0 →
      s₀ * x 0 + x 1 + s₂ * x 2 + s₃ * x 4 + s₇ ≠ 0 →
      s₀ * x 0 + x 1 + s₂ * x 3 + s₃ * x 4 + s₇ ≠ 0 → eval (W x) G = 0 := by
    intro x h₁ h₂ h₃
    rw [hW, hG, hN₁, hN₂, hN₃]
    exact rf_zero_on_locus hR hs h x h₁ h₂ h₃
  have aG12 : AffIn 12 G := by
    rw [hG]
    exact rf_affIn_G hR (by decide) (s := 4) (k := 12) (by decide) (by decide) (by decide)
      (by decide) rfl
  have aG14 : AffIn 14 G := by
    rw [hG]
    exact rf_affIn_G hR (by decide) (s := 6) (k := 14) (by decide) (by decide) (by decide)
      (by decide) rfl
  have a1 : AffIn 8 N₁ := by
    rw [hN₁]
    exact affIn_rename (c := (![0, 1, 2, 3, 11, 6, 8, 7] : Fin 8 → Fin 16)) (by decide)
      ((affIn_of_polyMA (polyMA_constPoly hR) 6).aeval_update (by decide)
        (rf_nm_neg_lin (by decide) (by decide) (by decide) s₀ s₂ s₃ s₇))
  have a3 : AffIn 10 N₃ := by
    rw [hN₃]
    exact affIn_rename (c := (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16)) (by decide)
      (affIn_of_polyMA (polyMA_constPoly hR) 6)
  have n1 : (10 : Fin 16) ∉ N₁.vars := by
    rw [hN₁]; exact notMem_vars_rename_of_forall_ne (by decide) _
  have n2 : (10 : Fin 16) ∉ N₂.vars := by
    rw [hN₂]; exact notMem_vars_rename_of_forall_ne (by decide) _
  have n2' : (8 : Fin 16) ∉ N₂.vars := by
    rw [hN₂]; exact notMem_vars_rename_of_forall_ne (by decide) _
  have n3 : (8 : Fin 16) ∉ N₃.vars := by
    rw [hN₃]; exact notMem_vars_rename_of_forall_ne (by decide) _
  have hp : C q * rename (![0, 1, 2, 3, 11, 6, 8, 7] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (bsDiff 6 (constPoly R))) *
      rename (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16) (bsDiff 6 (constPoly R)) = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) *
        (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₇) *
        (C s₀ * X 0 + X 1 + C s₂ * X 3 + C s₃ * X 4 + C s₇))
      (mul_ne_zero (mul_ne_zero
        (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _)
        (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _))
        (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _)) fun w hw ↦ ?_
    simp only [map_mul, rf_eval_lin] at hw
    have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have h₃ := right_ne_zero_of_mul hw
    rw [map_mul, map_mul, eval_C,
      ← rf_bsDiff_aeval (by decide : (6 : Fin 8) ≠ 4)
        (rf_nm_neg_lin (by decide) (by decide) (by decide) _ _ _ _),
      rf_eval_rename_bsDiff (by decide) (k := 8) rfl, rf_eval_rename_bsDiff (by decide) (k := 10) rfl,
      ← hN₁, ← hN₃]
    set dA := eval (update w 8 1) N₁ - eval (update w 8 0) N₁ with hdA
    set dC := eval (update w 10 1) N₃ - eval (update w 10 0) N₃ with hdC
    set a₁ := s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 3 + s₇ with ha₁
    set a₃ := s₀ * w 0 + w 1 + s₂ * w 3 + s₃ * w 4 + s₇ with ha₃
    have key : ∀ t₈ t₁₀ : K, eval (update (update (W w) 12 (W w 12 + t₈ * (-dA / a₁))) 14
        (W w 14 + t₁₀ * (-dC / a₃))) G = 0 := by
      intro t₈ t₁₀
      obtain ⟨w', hw'⟩ : ∃ w' : Fin 16 → K,
          w' = update (update w 8 (w 8 + t₈)) 10 (w 10 + t₁₀) := ⟨_, rfl⟩
      have e : ∀ j : Fin 16, j ≠ 8 → j ≠ 10 → w' j = w j := fun j h8 h10 ↦ by
        rw [hw', update_of_ne h10, update_of_ne h8]
      have e0 := e 0 (by decide) (by decide)
      have e1 := e 1 (by decide) (by decide)
      have e2 := e 2 (by decide) (by decide)
      have e3 := e 3 (by decide) (by decide)
      have e4 := e 4 (by decide) (by decide)
      have eN₁ : eval w' N₁ = eval w N₁ + t₈ * dA := by
        rw [hw', eval_update_of_notMem_vars n1, rf_eval_shift a1]
      have eN₂ : eval w' N₂ = eval w N₂ := by
        rw [hw', eval_update_of_notMem_vars n2, eval_update_of_notMem_vars n2']
      have eN₃ : eval w' N₃ = eval w N₃ + t₁₀ * dC := by
        rw [hw', update_comm (by decide : (8 : Fin 16) ≠ 10), eval_update_of_notMem_vars n3,
          rf_eval_shift a3]
      have z := Z w' (by simpa only [e0, e1, e2, e3] using h₁)
        (by simpa only [e0, e1, e2, e4] using h₂) (by simpa only [e0, e1, e3, e4] using h₃)
      refine Eq.trans ?_ z
      rw [hG, eval_rename, eval_rename]
      congr 2
      funext i
      rw [hW, hW, eN₁, eN₂, eN₃, e0, e1, e2, e3, e4]
      fin_cases i <;> simp [hw'] <;> ring
    have hM := rf_mixed_G (R := R) (s₀ := s₀) (s₂ := s₂) (s₃ := s₃) (s₇ := s₇) hG (s := 4)
      (t := 6) (k := 12) (l := 14) rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (W w)
    rw [hq, eval_C] at hM
    have b := rf_biaffine (by decide : (12 : Fin 16) ≠ 14) aG12 aG14 (W w)
    have k00 := key 0 0
    have k10 := key 1 0
    have k01 := key 0 1
    have k11 := key 1 1
    rw [b] at k00 k10 k01 k11
    have hαβ : (-dA / a₁) * (-dC / a₃) * q = 0 := by
      linear_combination k11 - k10 - k01 + k00 - (-dA / a₁) * (-dC / a₃) * hM
    have : q * dA * dC = ((-dA / a₁) * (-dC / a₃) * q) * (a₁ * a₃) := by
      field_simp
    rw [this, hαβ, zero_mul]
  rcases mul_eq_zero.mp hp with hp' | hp'
  · rcases mul_eq_zero.mp hp' with hq' | hA
    · rw [C_eq_zero] at hq'
      exact absurd (by rw [hq, hq', C_0]) hq0
    · exact rename_injective _
        (by decide : Injective (![0, 1, 2, 3, 11, 6, 8, 7] : Fin 8 → Fin 16))
        (by rw [hA, map_zero])
  · exact absurd (rename_injective _
      (by decide : Injective (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16))
      (by rw [hp', map_zero])) hD

/-- **Mixed second difference (M2) on upper face `1`, raw slope**: for multi-affine `R` of total
degree `≤ 2` with `slopePoly R = s₀ X₀ + X₁ + s₂ X₂ + s₃ X₃ + s₇`, `6 ∈ vars R` and generic
agreement (infinite field), `q₅₆ = bsDiff 5 D₆` vanishes or `F_B = 0`. No irreducibility. Not a
classification of `U₀`. -/
theorem rawMix_two [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h : GenericAgree (evalP R)) (hd : R.totalDegree ≤ 2) (h6 : (6 : Fin 8) ∈ R.vars) :
    bsDiff 5 (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0 := by
  have hD := rf_bsDiff_ne_zero hR hs (by decide) (by decide) (by decide) (by decide) (by decide) h6
  by_cases hq0 : bsDiff 5 (bsDiff 6 (constPoly R)) = 0
  · exact Or.inl hq0
  right
  have hB : (constPoly R).totalDegree ≤ 2 :=
    (totalDegree_bsZ_le (P := R) (i := 7) (affIn_of_polyMA hR 7)).trans hd
  have d1 := totalDegree_bsDiff_add_one_le (affIn_of_polyMA (polyMA_constPoly hR) 6) hD
  have d2 := totalDegree_bsDiff_add_one_le
    ((affIn_of_polyMA (polyMA_constPoly hR) 5).bsDiff (by decide : (5 : Fin 8) ≠ 6)) hq0
  obtain ⟨q, hq⟩ : ∃ q : K, bsDiff 5 (bsDiff 6 (constPoly R)) = C q :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (Fin 16) K,
      G = rename (![1, 11, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1
          (-(C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₇))) (constPoly R)) := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N : MvPolynomial (Fin 16) K,
      N = rename (![0, 1, 2, 3, 11, 6, 8, 7] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (constPoly R)) := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N : MvPolynomial (Fin 16) K,
      N = rename (![0, 1, 2, 4, 11, 7, 9, 6] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (constPoly R)) := ⟨_, rfl⟩
  obtain ⟨N₃, hN₃⟩ : ∃ N : MvPolynomial (Fin 16) K,
      N = rename (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16) (constPoly R) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : (Fin 16 → K) → Fin 16 → K, ∀ x, W x =
      update (update (update x 14
        (-MvPolynomial.eval x N₃ / (s₀ * x 0 + x 1 + s₂ * x 3 + s₃ * x 4 + s₇))) 13
        (-MvPolynomial.eval x N₂ / (s₀ * x 0 + x 1 + s₂ * x 2 + s₃ * x 4 + s₇))) 12
        (-MvPolynomial.eval x N₁ / (s₀ * x 0 + x 1 + s₂ * x 2 + s₃ * x 3 + s₇)) :=
    ⟨_, fun _ ↦ rfl⟩
  have Z : ∀ x : Fin 16 → K, s₀ * x 0 + x 1 + s₂ * x 2 + s₃ * x 3 + s₇ ≠ 0 →
      s₀ * x 0 + x 1 + s₂ * x 2 + s₃ * x 4 + s₇ ≠ 0 →
      s₀ * x 0 + x 1 + s₂ * x 3 + s₃ * x 4 + s₇ ≠ 0 → eval (W x) G = 0 := by
    intro x h₁ h₂ h₃
    rw [hW, hG, hN₁, hN₂, hN₃]
    exact rf_zero_on_locus hR hs h x h₁ h₂ h₃
  have aG13 : AffIn 13 G := by
    rw [hG]
    exact rf_affIn_G hR (by decide) (s := 5) (k := 13) (by decide) (by decide) (by decide)
      (by decide) rfl
  have aG14 : AffIn 14 G := by
    rw [hG]
    exact rf_affIn_G hR (by decide) (s := 6) (k := 14) (by decide) (by decide) (by decide)
      (by decide) rfl
  have a2 : AffIn 9 N₂ := by
    rw [hN₂]
    exact affIn_rename (c := (![0, 1, 2, 4, 11, 7, 9, 6] : Fin 8 → Fin 16)) (by decide)
      ((affIn_of_polyMA (polyMA_constPoly hR) 6).aeval_update (by decide)
        (rf_nm_neg_lin (by decide) (by decide) (by decide) s₀ s₃ s₂ s₇))
  have a3 : AffIn 10 N₃ := by
    rw [hN₃]
    exact affIn_rename (c := (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16)) (by decide)
      (affIn_of_polyMA (polyMA_constPoly hR) 6)
  have n1 : (10 : Fin 16) ∉ N₁.vars := by
    rw [hN₁]; exact notMem_vars_rename_of_forall_ne (by decide) _
  have n1' : (9 : Fin 16) ∉ N₁.vars := by
    rw [hN₁]; exact notMem_vars_rename_of_forall_ne (by decide) _
  have n2 : (10 : Fin 16) ∉ N₂.vars := by
    rw [hN₂]; exact notMem_vars_rename_of_forall_ne (by decide) _
  have n3 : (9 : Fin 16) ∉ N₃.vars := by
    rw [hN₃]; exact notMem_vars_rename_of_forall_ne (by decide) _
  have hp : C q * rename (![0, 1, 2, 4, 11, 7, 9, 6] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (bsDiff 6 (constPoly R))) *
      rename (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16) (bsDiff 6 (constPoly R)) = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) *
        (C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 4 + C s₇) *
        (C s₀ * X 0 + X 1 + C s₂ * X 3 + C s₃ * X 4 + C s₇))
      (mul_ne_zero (mul_ne_zero
        (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _)
        (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _))
        (rf_lin_ne_zero (by decide) (by decide) (by decide) _ _ _ _)) fun w hw ↦ ?_
    simp only [map_mul, rf_eval_lin] at hw
    have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have h₃ := right_ne_zero_of_mul hw
    rw [map_mul, map_mul, eval_C,
      ← rf_bsDiff_aeval (by decide : (6 : Fin 8) ≠ 4)
        (rf_nm_neg_lin (by decide) (by decide) (by decide) _ _ _ _),
      rf_eval_rename_bsDiff (by decide) (k := 9) rfl, rf_eval_rename_bsDiff (by decide) (k := 10) rfl,
      ← hN₂, ← hN₃]
    set dB := eval (update w 9 1) N₂ - eval (update w 9 0) N₂ with hdB
    set dC := eval (update w 10 1) N₃ - eval (update w 10 0) N₃ with hdC
    set a₂ := s₀ * w 0 + w 1 + s₂ * w 2 + s₃ * w 4 + s₇ with ha₂
    set a₃ := s₀ * w 0 + w 1 + s₂ * w 3 + s₃ * w 4 + s₇ with ha₃
    have key : ∀ t₉ t₁₀ : K, eval (update (update (W w) 13 (W w 13 + t₉ * (-dB / a₂))) 14
        (W w 14 + t₁₀ * (-dC / a₃))) G = 0 := by
      intro t₉ t₁₀
      obtain ⟨w', hw'⟩ : ∃ w' : Fin 16 → K,
          w' = update (update w 9 (w 9 + t₉)) 10 (w 10 + t₁₀) := ⟨_, rfl⟩
      have e : ∀ j : Fin 16, j ≠ 9 → j ≠ 10 → w' j = w j := fun j h9 h10 ↦ by
        rw [hw', update_of_ne h10, update_of_ne h9]
      have e0 := e 0 (by decide) (by decide)
      have e1 := e 1 (by decide) (by decide)
      have e2 := e 2 (by decide) (by decide)
      have e3 := e 3 (by decide) (by decide)
      have e4 := e 4 (by decide) (by decide)
      have eN₁ : eval w' N₁ = eval w N₁ := by
        rw [hw', eval_update_of_notMem_vars n1, eval_update_of_notMem_vars n1']
      have eN₂ : eval w' N₂ = eval w N₂ + t₉ * dB := by
        rw [hw', eval_update_of_notMem_vars n2, rf_eval_shift a2]
      have eN₃ : eval w' N₃ = eval w N₃ + t₁₀ * dC := by
        rw [hw', update_comm (by decide : (9 : Fin 16) ≠ 10), eval_update_of_notMem_vars n3,
          rf_eval_shift a3]
      have z := Z w' (by simpa only [e0, e1, e2, e3] using h₁)
        (by simpa only [e0, e1, e2, e4] using h₂) (by simpa only [e0, e1, e3, e4] using h₃)
      refine Eq.trans ?_ z
      rw [hG, eval_rename, eval_rename]
      congr 2
      funext i
      rw [hW, hW, eN₁, eN₂, eN₃, e0, e1, e2, e3, e4]
      fin_cases i <;> simp [hw'] <;> ring
    have hM := rf_mixed_G (R := R) (s₀ := s₀) (s₂ := s₂) (s₃ := s₃) (s₇ := s₇) hG (s := 5)
      (t := 6) (k := 13) (l := 14) rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (W w)
    rw [hq, eval_C] at hM
    have b := rf_biaffine (by decide : (13 : Fin 16) ≠ 14) aG13 aG14 (W w)
    have k00 := key 0 0
    have k10 := key 1 0
    have k01 := key 0 1
    have k11 := key 1 1
    rw [b] at k00 k10 k01 k11
    have hαβ : (-dB / a₂) * (-dC / a₃) * q = 0 := by
      linear_combination k11 - k10 - k01 + k00 - (-dB / a₂) * (-dC / a₃) * hM
    have : q * dB * dC = ((-dB / a₂) * (-dC / a₃) * q) * (a₂ * a₃) := by
      field_simp
    rw [this, hαβ, zero_mul]
  rcases mul_eq_zero.mp hp with hp' | hp'
  · rcases mul_eq_zero.mp hp' with hq' | hA
    · rw [C_eq_zero] at hq'
      exact absurd (by rw [hq, hq', C_0]) hq0
    · exact rename_injective _
        (by decide : Injective (![0, 1, 2, 4, 11, 7, 9, 6] : Fin 8 → Fin 16))
        (by rw [hA, map_zero])
  · exact absurd (rename_injective _
      (by decide : Injective (![0, 1, 3, 4, 6, 7, 10, 15] : Fin 8 → Fin 16))
      (by rw [hp', map_zero])) hD

end

end IntegrableSystems.CubeType
