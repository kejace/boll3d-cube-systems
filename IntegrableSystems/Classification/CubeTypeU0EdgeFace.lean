module

public import IntegrableSystems.Classification.CubeTypeU0BaseSlope

/-!
# Edge-branch necessity, part II: the three face alternatives

Blueprint chapter `Classification_CubeTypeU0EdgeFace`.

The *edge branch* of `U₀` is `slopePoly R = C a * X₀ + X₂ + C c`. Write `B = constPoly R` and
`D_t = bsDiff t B`.

* `edgeSlope_not_irreducible`: if `B` vanishes on the slope hyperplane `X₂ = -(a X₀ + c)`, then
  `R` factors through the slope and is not irreducible.
* `efClear₁`, `eval_efClear₁`, `efClear₁_eq_zero`: the cleared boundary polynomial of upper face
  `1` (the boundary identity on `σ₁ = 0`) and its vanishing under generic agreement.
* `edgeFace_one`, `edgeFace_four`, `edgeFace_two`: the three face alternatives on the pair–pair
  coefficients `D₆`, `D₄`, `D₅` (face `4` by the reversal `ρ = Symmetry.gen 2`).

Scope: three necessary disjunctions for an irreducible generically agreeing `R` in the edge
branch; no degree bound is used. Nothing here classifies `U₀`, N2 or O2, and nothing here is a
BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — edge-branch face alternatives -/

section Vars

variable {σ : Type*} [DecidableEq σ]

private theorem ef_nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem ef_nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

omit [DecidableEq σ] in
private theorem ef_nm_X {k i : σ} (h : k ≠ i) : k ∉ (X i : MvPolynomial σ K).vars := by
  rw [vars_X]; simpa using h

omit [DecidableEq σ] in
private theorem ef_nm_C {k : σ} (a : K) : k ∉ (C a : MvPolynomial σ K).vars := by
  simp [vars_C]

/-- Variables of the affine form `a X_i + X_j + c`. -/
private theorem ef_nm_lin {k i j : σ} (hi : k ≠ i) (hj : k ≠ j) (a c : K) :
    k ∉ (C a * X i + X j + C c : MvPolynomial σ K).vars :=
  ef_nm_add (ef_nm_add (ef_nm_mul (ef_nm_C a) (ef_nm_X hi)) (ef_nm_X hj)) (ef_nm_C c)

private theorem ef_nm_neg_lin {k i : σ} (hi : k ≠ i) (a c : K) :
    k ∉ (-(C a * X i + C c) : MvPolynomial σ K).vars := by
  rw [vars_neg]
  exact ef_nm_add (ef_nm_mul (ef_nm_C a) (ef_nm_X hi)) (ef_nm_C c)

/-- The affine form `a X_i + X_j + c` (`i ≠ j`) is nonzero. -/
private theorem ef_lin_ne_zero {i j : σ} (hij : i ≠ j) (a c : K) :
    (C a * X i + X j + C c : MvPolynomial σ K) ≠ 0 := by
  intro h
  have h1 := congrArg (eval (Pi.single j (1 : K))) h
  have h0 := congrArg (MvPolynomial.eval (0 : σ → K)) h
  simp [hij] at h1 h0
  have : (1 : K) = 0 := by linear_combination h1 - h0
  exact one_ne_zero this

end Vars

variable {R : MvPolynomial (Fin 8) K} {a c : K}

/-- A unit has zero unit difference. -/
private theorem ef_bsDiff_of_isUnit {p : MvPolynomial (Fin 8) K} (hu : IsUnit p) (i : Fin 8) :
    bsDiff i p = 0 := by
  obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  simp [bsDiff]

/-! ### Divisibility by the slope -/

/-- **Vanishing on the slope hyperplane contradicts irreducibility**: in the edge branch, if
`constPoly R` vanishes at `X₂ = -(a X₀ + c)`, then `R = S (X₇ + D₂)` with
`S = a X₀ + X₂ + c`, so `R` is not irreducible. -/
theorem edgeSlope_not_irreducible (hR : PolyMA R) (hs : slopePoly R = C a * X 0 + X 2 + C c)
    (h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 2 (-(C a * X 0 + C c)))
      (constPoly R) = 0) : ¬ Irreducible R := by
  intro hirr
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) 2).eq_bsZ_add
  have n0 := self_notMem_vars_bsZ 2 (constPoly R)
  have n1 := self_notMem_vars_bsDiff 2 (constPoly R)
  have h7 : (7 : Fin 8) ∉ (bsDiff 2 (constPoly R)).vars := notMem_vars_bsDiff 2 fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this
  have e : bsZ 2 (constPoly R) = (C a * X 0 + C c) * bsDiff 2 (constPoly R) := by
    have := h0
    rw [hB, map_add, map_mul, aeval_X, update_self, aeval_update_eq_self n0,
      aeval_update_eq_self n1] at this
    linear_combination this
  have hRe : R = (C a * X 0 + X 2 + C c) * (X 7 + bsDiff 2 (constPoly R)) := by
    conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, e]
    ring
  rcases hirr.isUnit_or_isUnit hRe with hu | hu
  · have := ef_bsDiff_of_isUnit hu 2
    simp only [bsDiff, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_self,
      update_of_ne (show (0 : Fin 8) ≠ 2 by decide)] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this
  · have := ef_bsDiff_of_isUnit hu 7
    rw [bsDiff, map_add, map_add, aeval_X, aeval_X, update_self, update_self,
      aeval_update_eq_self h7, aeval_update_eq_self h7] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this

/-! ### Shared machinery -/

/-- Evaluation of three cleared substitutions with a denominator per step. -/
private theorem ef_eval_hsub_three {G N₀ N₁ N₂ h₀ h₁ h₂ : MvPolynomial (Fin 16) K}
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
private theorem ef_eval_rename_sub (R : MvPolynomial (Fin 8) K) (ψ : Fin 8 → Fin 16) (s r : Fin 8)
    (a c : K) (w : Fin 16 → K) :
    eval w (rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c)))
      (constPoly R))) = evalP R (update (update (w ∘ ψ) s (-(a * w (ψ r) + c))) 7 0) := by
  rw [eval_rename, eval_aeval_update, eval_constPoly]
  simp only [map_neg, map_add, map_mul, eval_C, eval_X, Function.comp_apply]

private theorem ef_eval_rename (R : MvPolynomial (Fin 8) K) (ψ : Fin 8 → Fin 16)
    (w : Fin 16 → K) : eval w (rename ψ (constPoly R)) = evalP R (update (w ∘ ψ) 7 0) := by
  rw [eval_rename, eval_constPoly]

private theorem ef_eval_lin (i j : Fin 16) (a c : K) (w : Fin 16 → K) :
    eval w (C a * X i + X j + C c : MvPolynomial (Fin 16) K) = a * w i + w j + c := by
  simp

/-- The upper-face rest polynomial is affine in each solved slot. -/
private theorem ef_affIn_G (hR : PolyMA R) {ψ : Fin 8 → Fin 16} (hψ : Injective ψ) {s : Fin 8}
    (hs2 : s ≠ 2) (hs0 : s ≠ 0) {k : Fin 16} (hk : ψ s = k) (a c : K) :
    AffIn k (rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 2
      (-(C a * X 0 + C c))) (constPoly R))) :=
  hk ▸ affIn_rename hψ
    ((affIn_of_polyMA (polyMA_constPoly hR) s).aeval_update hs2 (ef_nm_neg_lin hs0 a c))

/-- The slope function of the edge branch. -/
private theorem ef_slope (hs : slopePoly R = C a * X 0 + X 2 + C c) (f : Fin 8 → K) :
    slope (evalP R) f = a * f 0 + f 2 + c := by
  rw [← eval_slopePoly, hs]
  simp

/-- **The edge boundary identity**: at a packet with nonzero lower slopes, an upper face whose
slope vanishes, next to one whose slope does not, has vanishing slot-`7 = 0` value. -/
private theorem ef_boundary [Infinite K] (hR : PolyMA R) (hs : slopePoly R = C a * X 0 + X 2 + C c)
    (h : GenericAgree (evalP R)) (v : Initial K) (hB : a * v.x + v.x₂ + c ≠ 0)
    (hC : a * v.x + v.x₃ + c ≠ 0) (i j : Fin 4)
    (hi : slope (evalP R) (v.upperFace (evalP R) i) = 0)
    (hj : slope (evalP R) (v.upperFace (evalP R) j) ≠ 0) :
    evalP R (update (v.upperFace (evalP R) i) 7 0) = 0 := by
  have hl : ∀ ℓ, slope (evalP R) (v.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [ef_slope hs]
    fin_cases ℓ <;>
      simpa [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
  have key := const_mul_slope_eq_of_genericAgree (multiAffine_evalP hR) h v hl i j
  rw [hi, mul_zero] at key
  exact (mul_eq_zero.mp key).resolve_right hj

/-- Substitutions in two different variables commute when neither value involves the other
variable. -/
private theorem ef_aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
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

private theorem ef_bsDiff_aeval {s t : Fin 8} (hts : t ≠ s) {v : MvPolynomial (Fin 8) K}
    (hv : t ∉ v.vars) (P : MvPolynomial (Fin 8) K) :
    bsDiff t (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s v) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s v) (bsDiff t P) := by
  rw [bsDiff, bsDiff, map_sub, ef_aeval_update_comm hts (by simp) hv,
    ef_aeval_update_comm hts (by simp) hv]

/-- A split pair with constant denominator in the private variable. -/
private theorem ef_splitPair {P h : MvPolynomial (Fin 8) K} {t : Fin 8} (hP : AffIn t P)
    (ht : t ∉ h.vars) (hh : h ≠ 0) (hD : bsDiff t P ≠ 0) : SplitPair t P h :=
  ⟨bsZ t P, bsDiff t P, h, 0, self_notMem_vars_bsZ _ _, self_notMem_vars_bsDiff _ _, ht,
    by simp, hP.eq_bsZ_add, by ring, by rw [zero_mul, sub_zero]; exact mul_ne_zero hh hD⟩

/-- The substituted lower numerator splits in its private variable. -/
private theorem ef_splitPair_sub (hR : PolyMA R) {s r t : Fin 8} (hts : t ≠ s) (htr : t ≠ r)
    (hne : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c)))
      (bsDiff t (constPoly R)) ≠ 0) {i j : Fin 8} (hij : i ≠ j) (hti : t ≠ i) (htj : t ≠ j) :
    SplitPair t (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c)))
      (constPoly R)) (C a * X i + X j + C c) :=
  ef_splitPair ((affIn_of_polyMA (polyMA_constPoly hR) t).aeval_update hts
      (ef_nm_neg_lin htr a c)) (ef_nm_lin hti htj a c) (ef_lin_ne_zero hij a c)
    (by rwa [ef_bsDiff_aeval hts (ef_nm_neg_lin htr a c)])

/-- The unsubstituted lower numerator splits in its private variable. -/
private theorem ef_splitPair_plain (hR : PolyMA R) {t : Fin 8} (hne : bsDiff t (constPoly R) ≠ 0)
    {i j : Fin 8} (hij : i ≠ j) (hti : t ≠ i) (htj : t ≠ j) :
    SplitPair t (constPoly R) (C a * X i + X j + C c) :=
  ef_splitPair (affIn_of_polyMA (polyMA_constPoly hR) t) (ef_nm_lin hti htj a c)
    (ef_lin_ne_zero hij a c) hne

private theorem ef_splitPair_rename {φ : Fin 8 → Fin 16} (hφ : Injective φ) {t : Fin 8}
    {P : MvPolynomial (Fin 8) K} {i j : Fin 8} (hsp : SplitPair t P (C a * X i + X j + C c))
    {k i' j' : Fin 16} (hk : φ t = k) (hi : φ i = i') (hj : φ j = j') :
    SplitPair k (rename φ P) (C a * X i' + X j' + C c) := by
  have := splitPair_rename hφ hsp
  rwa [hk, map_add, map_add, map_mul, rename_C, rename_X, rename_X, rename_C, hi, hj] at this

/-- A pair–pair coefficient `D_t` (`t ≠ 0, 2, 7`) is nonzero once `t ∈ vars R`. -/
private theorem ef_bsDiff_ne_zero (hR : PolyMA R) (hs : slopePoly R = C a * X 0 + X 2 + C c)
    {t : Fin 8} (ht7 : t ≠ 7) (ht0 : t ≠ 0) (ht2 : t ≠ 2) (ht : t ∈ R.vars) :
    bsDiff t (constPoly R) ≠ 0 := by
  intro h0
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) t).eq_bsZ_add
  rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, h0, mul_zero, add_zero] at ht
  exact ef_nm_add (ef_nm_mul (ef_nm_X ht7) (ef_nm_lin ht0 ht2 a c))
    (self_notMem_vars_bsZ t _) ht

/-! ### Upper face `1` -/

/-- **The cleared boundary polynomial of upper face `1`**: on `σ₁ = 0` (`x₁₃ = -(a x₁ + c)`),
the three solved values of the lower faces `123, 124, 134` substituted into the upper-face rest
polynomial `G` (slot `2` on the slope hyperplane), with denominators `ℓ_B, ℓ_B, ℓ_C`. -/
def efClear₁ (R : MvPolynomial (Fin 8) K) (a c : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (hsub
    (rename (![1, 5, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 2 (-(C a * X 0 + C c))) (constPoly R)))
    12 (rename (![0, 1, 2, 3, 5, 11, 8, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C a * X 1 + C c))) (constPoly R)))
    (C a * X 0 + X 2 + C c))
    13 (rename (![0, 1, 2, 4, 5, 7, 9, 15] : Fin 8 → Fin 16) (constPoly R))
    (C a * X 0 + X 2 + C c))
    14 (rename (![0, 1, 3, 4, 11, 7, 10, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-(C a * X 1 + C c))) (constPoly R)))
    (C a * X 0 + X 3 + C c)

/-- **Evaluation of `efClear₁`**: where `ℓ_B ℓ_C ≠ 0` it is `ℓ_B² ℓ_C` times the upper face `1`
equation (slot `7 = 0`) at the packet with `x₁₃ = -(a w₁ + c)`. -/
theorem eval_efClear₁ (hR : PolyMA R) (hs : slopePoly R = C a * X 0 + X 2 + C c)
    (w : Fin 16 → K) (hB : a * w 0 + w 2 + c ≠ 0) (hC : a * w 0 + w 3 + c ≠ 0) :
    eval w (efClear₁ R a c) = (a * w 0 + w 2 + c) ^ 2 * (a * w 0 + w 3 + c) *
      evalP R (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, -(a * w 1 + c), w 7, w 8, w 9, w 10⟩ :
        Initial K).upperFace (evalP R) 0) 7 0) := by
  rw [efClear₁, ef_eval_hsub_three (u₀ := 12) (u₁ := 13) (u₂ := 14) (by decide) (by decide)
    (by decide)
    (ef_affIn_G hR (by decide) (s := 4) (k := 12) (by decide) (by decide) rfl a c)
    (ef_affIn_G hR (by decide) (s := 5) (k := 13) (by decide) (by decide) rfl a c)
    (ef_affIn_G hR (by decide) (s := 6) (k := 14) (by decide) (by decide) rfl a c)
    (notMem_vars_rename_of_forall_ne (by decide) _) (notMem_vars_rename_of_forall_ne (by decide) _)
    (notMem_vars_rename_of_forall_ne (by decide) _)
    (ef_nm_lin (by decide) (by decide) a c) (ef_nm_lin (by decide) (by decide) a c)
    (ef_nm_lin (by decide) (by decide) a c)
    (by rwa [ef_eval_lin]) (by rwa [ef_eval_lin]) (by rwa [ef_eval_lin])]
  simp only [ef_eval_lin, ef_eval_rename_sub, ef_eval_rename]
  rw [sq]
  congr 1
  have hsl : ∀ F : Fin 8 → K, slope (evalP R) F = a * F 0 + F 2 + c := ef_slope hs
  simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    solve, hsl, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄]
  congr 1
  funext j
  fin_cases j <;> simp [face, update] <;> congr 3 <;> funext i <;> fin_cases i <;> simp [update]

/-- **`efClear₁` vanishes** under generic agreement (infinite field): density on
`ℓ_B ℓ_C σ₂ ≠ 0` and the boundary identity on upper faces `0, 1`. -/
theorem efClear₁_eq_zero [Infinite K] (hR : PolyMA R) (hs : slopePoly R = C a * X 0 + X 2 + C c)
    (h : GenericAgree (evalP R)) : efClear₁ R a c = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C a * X 0 + X 2 + C c) * (C a * X 0 + X 3 + C c) * (C a * X 2 + X 8 + C c))
    (mul_ne_zero (mul_ne_zero (ef_lin_ne_zero (by decide) a c) (ef_lin_ne_zero (by decide) a c))
      (ef_lin_ne_zero (by decide) a c)) fun w hw ↦ ?_
  simp only [map_mul, ef_eval_lin] at hw
  have hB := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hC := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have h2 := right_ne_zero_of_mul hw
  rw [eval_efClear₁ hR hs w hB hC, ef_boundary hR hs h _ hB hC 0 1 ?_ ?_, mul_zero]
  · rw [ef_slope hs]
    simp [Initial.upperFace, Initial.faceUpper₁, face]
  · rw [ef_slope hs]
    simpa [Initial.upperFace, Initial.faceUpper₂, face] using h2

/-- **Face alternative on upper face `1`**: for irreducible multi-affine `R` in the edge branch
with `6 ∈ vars R` and generic agreement (infinite field), `D₆` vanishes on `X₅ = -(a X₁ + c)` or
on `X₄ = -(a X₁ + c)`. Not a classification of `U₀`. -/
theorem edgeFace_one [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0 + X 2 + C c) (h : GenericAgree (evalP R))
    (h6 : (6 : Fin 8) ∈ R.vars) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0 := by
  by_contra hne
  obtain ⟨h5, h4⟩ := not_or.mp hne
  have hD := ef_bsDiff_ne_zero hR hs (by decide) (by decide) (by decide) h6
  have hE := efClear₁_eq_zero hR hs h
  rw [efClear₁] at hE
  have a12 := ef_affIn_G hR (ψ := ![1, 5, 6, 7, 12, 13, 14, 15]) (by decide) (s := 4) (k := 12)
    (by decide) (by decide) rfl a c
  have a13 := ef_affIn_G hR (ψ := ![1, 5, 6, 7, 12, 13, 14, 15]) (by decide) (s := 5) (k := 13)
    (by decide) (by decide) rfl a c
  have a14 := ef_affIn_G hR (ψ := ![1, 5, 6, 7, 12, 13, 14, 15]) (by decide) (s := 6) (k := 14)
    (by decide) (by decide) rfl a c
  have g2 := eq_zero_of_hsub_eq_zero (k := 10)
    (affIn_hsub (by decide) (affIn_hsub (by decide) a14
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
    (notMem_vars_hsub (notMem_vars_hsub (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
    (ef_splitPair_rename (φ := ![0, 1, 3, 4, 11, 7, 10, 15]) (by decide)
      (ef_splitPair_sub hR (s := 4) (r := 1) (t := 6) (i := 0) (j := 2) (by decide) (by decide) h4
        (by decide) (by decide) (by decide)) rfl rfl rfl) hE
  have g1 := eq_zero_of_hsub_eq_zero (k := 9)
    (affIn_hsub (by decide) a13 (notMem_vars_rename_of_forall_ne (by decide) _)
      (ef_nm_lin (by decide) (by decide) a c))
    (notMem_vars_hsub (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
    (ef_splitPair_rename (φ := ![0, 1, 2, 4, 5, 7, 9, 15]) (by decide)
      (ef_splitPair_plain hR (t := 6) (i := 0) (j := 2) hD (by decide) (by decide) (by decide))
      rfl rfl rfl) g2
  have g0 := eq_zero_of_hsub_eq_zero (k := 8) a12 (notMem_vars_rename_of_forall_ne (by decide) _)
    (ef_splitPair_rename (φ := ![0, 1, 2, 3, 5, 11, 8, 15]) (by decide)
      (ef_splitPair_sub hR (s := 5) (r := 1) (t := 6) (i := 0) (j := 2) (by decide) (by decide) h5
        (by decide) (by decide) (by decide)) rfl rfl rfl) g1
  exact edgeSlope_not_irreducible hR hs
    (rename_injective _ (by decide : Injective (![1, 5, 6, 7, 12, 13, 14, 15] : Fin 8 → Fin 16))
      (by rw [g0, map_zero])) hirr

/-! ### Upper face `4`: transport along the reversal `ρ = Symmetry.gen 2` -/

/-- Renaming along an injective map commutes with a substitution (the value is renamed). -/
private theorem ef_rename_aeval_update {ρ : Fin 8 → Fin 8} (hρ : Injective ρ) (i : Fin 8)
    (c P : MvPolynomial (Fin 8) K) :
    rename ρ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) (ρ i) (rename ρ c)) (rename ρ P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X, rename_X]
  by_cases hki : k = i
  · subst hki; rw [update_self, update_self]
  · rw [update_of_ne hki, update_of_ne (hρ.ne hki), rename_X]

private theorem ef_rho_sub {s r s' r' : Fin 8} (hs : Symmetry.gen 2 s = s')
    (hr : Symmetry.gen 2 r = r') (a c : K) (P : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c))) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s' (-(C a * X r' + C c)))
        (rename (Symmetry.gen 2) P) := by
  rw [ef_rename_aeval_update (Symmetry.gen 2).injective, hs, map_neg, map_add, map_mul, rename_C,
    rename_X, rename_C, hr]

/-- **Face alternative on upper face `4`**: for irreducible multi-affine `R` in the edge branch
with `4 ∈ vars R` and generic agreement (infinite field), `D₄` vanishes on `X₆ = -(a X₃ + c)` or
on `X₅ = -(a X₃ + c)`. Proved by transporting `edgeFace_one` along `ρ = Symmetry.gen 2`
(`1 ↔ 3`, `4 ↔ 6`), which fixes the slope. Not a classification of `U₀`. -/
theorem edgeFace_four [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0 + X 2 + C c) (h : GenericAgree (evalP R))
    (h4 : (4 : Fin 8) ∈ R.vars) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-(C a * X 3 + C c)))
        (bsDiff 4 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C a * X 3 + C c)))
        (bsDiff 4 (constPoly R)) = 0 := by
  have hρ : Injective (Symmetry.gen 2) := (Symmetry.gen 2).injective
  have hc : constPoly (rename (Symmetry.gen 2) R) = rename (Symmetry.gen 2) (constPoly R) := by
    rw [constPoly, constPoly, ef_rename_aeval_update hρ, map_zero]
    rfl
  have hs' : slopePoly (rename (Symmetry.gen 2) R) = C a * X 0 + X 2 + C c := by
    have e := congrArg (rename (Symmetry.gen 2)) hs
    rw [slopePoly, map_sub, ef_rename_aeval_update hρ, ef_rename_aeval_update hρ, map_one,
      map_zero, map_add, map_add, map_mul, rename_C, rename_X, rename_X, rename_C] at e
    exact e
  have h6 : (6 : Fin 8) ∈ (rename (Symmetry.gen 2) R).vars :=
    (mem_vars_rename_gen_two_iff R 6).mpr h4
  have key := edgeFace_one (irreducible_rename_gen_two hirr) (polyMA_rename_gen_two hR) hs'
    (genericAgree_rename_gen_two h) h6
  have e6 : bsDiff 6 (constPoly (rename (Symmetry.gen 2) R)) =
      rename (Symmetry.gen 2) (bsDiff 4 (constPoly R)) := by
    rw [hc, rename_bsDiff hρ]
    rfl
  rw [e6, ← ef_rho_sub (s := 5) (r := 3) (s' := 5) (r' := 1) rfl rfl,
    ← ef_rho_sub (s := 6) (r := 3) (s' := 4) (r' := 1) rfl rfl] at key
  rcases key with k | k
  · exact Or.inr (rename_injective _ hρ (by rw [k, map_zero]))
  · exact Or.inl (rename_injective _ hρ (by rw [k, map_zero]))

/-! ### Upper face `2` -/

/-- The cleared boundary polynomial of upper face `2`: on `σ₂ = 0` (`x₂₃ = -(a x₂ + c)`), the
solved values of the lower faces `123, 124, 234` substituted into the upper-face rest polynomial,
with denominators `ℓ_B, ℓ_B, ℓ_C`. -/
private def efClear₂ (R : MvPolynomial (Fin 8) K) (a c : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (hsub
    (rename (![2, 5, 8, 9, 12, 13, 14, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 2 (-(C a * X 0 + C c))) (constPoly R)))
    12 (rename (![0, 1, 2, 3, 5, 6, 11, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-(C a * X 2 + C c))) (constPoly R)))
    (C a * X 0 + X 2 + C c))
    13 (rename (![0, 1, 2, 4, 5, 7, 9, 15] : Fin 8 → Fin 16) (constPoly R))
    (C a * X 0 + X 2 + C c))
    14 (rename (![0, 2, 3, 4, 11, 9, 10, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-(C a * X 1 + C c))) (constPoly R)))
    (C a * X 0 + X 3 + C c)

private theorem eval_efClear₂ (hR : PolyMA R) (hs : slopePoly R = C a * X 0 + X 2 + C c)
    (w : Fin 16 → K) (hB : a * w 0 + w 2 + c ≠ 0) (hC : a * w 0 + w 3 + c ≠ 0) :
    eval w (efClear₂ R a c) = (a * w 0 + w 2 + c) ^ 2 * (a * w 0 + w 3 + c) *
      evalP R (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, -(a * w 2 + c), w 9, w 10⟩ :
        Initial K).upperFace (evalP R) 1) 7 0) := by
  rw [efClear₂, ef_eval_hsub_three (u₀ := 12) (u₁ := 13) (u₂ := 14) (by decide) (by decide)
    (by decide)
    (ef_affIn_G hR (by decide) (s := 4) (k := 12) (by decide) (by decide) rfl a c)
    (ef_affIn_G hR (by decide) (s := 5) (k := 13) (by decide) (by decide) rfl a c)
    (ef_affIn_G hR (by decide) (s := 6) (k := 14) (by decide) (by decide) rfl a c)
    (notMem_vars_rename_of_forall_ne (by decide) _) (notMem_vars_rename_of_forall_ne (by decide) _)
    (notMem_vars_rename_of_forall_ne (by decide) _)
    (ef_nm_lin (by decide) (by decide) a c) (ef_nm_lin (by decide) (by decide) a c)
    (ef_nm_lin (by decide) (by decide) a c)
    (by rwa [ef_eval_lin]) (by rwa [ef_eval_lin]) (by rwa [ef_eval_lin])]
  simp only [ef_eval_lin, ef_eval_rename_sub, ef_eval_rename]
  rw [sq]
  congr 1
  have hsl : ∀ F : Fin 8 → K, slope (evalP R) F = a * F 0 + F 2 + c := ef_slope hs
  simp only [Initial.upperFace, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₂₃₄,
    solve, hsl, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄]
  congr 1
  funext j
  fin_cases j <;> simp [face, update] <;> congr 3 <;> funext i <;> fin_cases i <;> simp [update]

private theorem efClear₂_eq_zero [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0 + X 2 + C c) (h : GenericAgree (evalP R)) :
    efClear₂ R a c = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C a * X 0 + X 2 + C c) * (C a * X 0 + X 3 + C c) * (C a * X 1 + X 6 + C c))
    (mul_ne_zero (mul_ne_zero (ef_lin_ne_zero (by decide) a c) (ef_lin_ne_zero (by decide) a c))
      (ef_lin_ne_zero (by decide) a c)) fun w hw ↦ ?_
  simp only [map_mul, ef_eval_lin] at hw
  have hB := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hC := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have h1 := right_ne_zero_of_mul hw
  rw [eval_efClear₂ hR hs w hB hC, ef_boundary hR hs h _ hB hC 1 0 ?_ ?_, mul_zero]
  · rw [ef_slope hs]
    simp [Initial.upperFace, Initial.faceUpper₂, face]
  · rw [ef_slope hs]
    simpa [Initial.upperFace, Initial.faceUpper₁, face] using h1

/-- **Face alternative on upper face `2`**: for irreducible multi-affine `R` in the edge branch
with `5 ∈ vars R` and generic agreement (infinite field), `D₅` vanishes on `X₆ = -(a X₂ + c)` or
`D₆` vanishes on `X₄ = -(a X₁ + c)` (`y₂₃₄` enters upper face `2` at slot `6`). Not a
classification of `U₀`. -/
theorem edgeFace_two [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0 + X 2 + C c) (h : GenericAgree (evalP R))
    (h5 : (5 : Fin 8) ∈ R.vars) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-(C a * X 2 + C c)))
        (bsDiff 5 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0 := by
  by_contra hne
  obtain ⟨h56, h64⟩ := not_or.mp hne
  have hD := ef_bsDiff_ne_zero hR hs (by decide) (by decide) (by decide) h5
  have hE := efClear₂_eq_zero hR hs h
  rw [efClear₂] at hE
  have a12 := ef_affIn_G hR (ψ := ![2, 5, 8, 9, 12, 13, 14, 15]) (by decide) (s := 4) (k := 12)
    (by decide) (by decide) rfl a c
  have a13 := ef_affIn_G hR (ψ := ![2, 5, 8, 9, 12, 13, 14, 15]) (by decide) (s := 5) (k := 13)
    (by decide) (by decide) rfl a c
  have a14 := ef_affIn_G hR (ψ := ![2, 5, 8, 9, 12, 13, 14, 15]) (by decide) (s := 6) (k := 14)
    (by decide) (by decide) rfl a c
  have g2 := eq_zero_of_hsub_eq_zero (k := 10)
    (affIn_hsub (by decide) (affIn_hsub (by decide) a14
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
    (notMem_vars_hsub (notMem_vars_hsub (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
    (ef_splitPair_rename (φ := ![0, 2, 3, 4, 11, 9, 10, 15]) (by decide)
      (ef_splitPair_sub hR (s := 4) (r := 1) (t := 6) (i := 0) (j := 2) (by decide) (by decide)
        h64 (by decide) (by decide) (by decide)) rfl rfl rfl) hE
  have g1 := eq_zero_of_hsub_eq_zero (k := 7)
    (affIn_hsub (by decide) a13 (notMem_vars_rename_of_forall_ne (by decide) _)
      (ef_nm_lin (by decide) (by decide) a c))
    (notMem_vars_hsub (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _) (ef_nm_lin (by decide) (by decide) a c))
    (ef_splitPair_rename (φ := ![0, 1, 2, 4, 5, 7, 9, 15]) (by decide)
      (ef_splitPair_plain hR (t := 5) (i := 0) (j := 2) hD (by decide) (by decide) (by decide))
      rfl rfl rfl) g2
  have g0 := eq_zero_of_hsub_eq_zero (k := 6) a12 (notMem_vars_rename_of_forall_ne (by decide) _)
    (ef_splitPair_rename (φ := ![0, 1, 2, 3, 5, 6, 11, 15]) (by decide)
      (ef_splitPair_sub hR (s := 6) (r := 2) (t := 5) (i := 0) (j := 2) (by decide) (by decide)
        h56 (by decide) (by decide) (by decide)) rfl rfl rfl) g1
  exact edgeSlope_not_irreducible hR hs
    (rename_injective _ (by decide : Injective (![2, 5, 8, 9, 12, 13, 14, 15] : Fin 8 → Fin 16))
      (by rw [g0, map_zero])) hirr

end

end IntegrableSystems.CubeType
