module

public import IntegrableSystems.Classification.CubeTypeU0EdgeShape

/-!
# Slope reduction, raw case II: coefficient shapes, upper face `4` and the contradiction

Blueprint chapter `Classification_CubeTypeU0RawShape`.

The *raw case* of the slope reduction R2 is a slope free of the pair slots `4, 5, 6`, normalised
to `S = s₀ X₀ + X₁ + s₂ X₂ + s₃ X₃ + s₇`. Write `B = constPoly R` and `D_t = bsDiff t B`.

* `eq_C_mul_X_add_of_aeval_update_eq_zero`: an affine polynomial vanishing on the graph
  `X_s = -L` is a constant multiple of `X_s + L`.
* `rawFA_shape`, `rawFB_shape`: the coefficient shapes of `D₆` forced by the face equations
  `F_A`, `F_B`.
* `rawClear₄`, `eval_rawClear₄`, `rawClear₄_eq_zero`, `rawFace_four`: for the slope
  `s₀ X₀ + X₁ + s₇`, the cleared boundary polynomial of upper face `4` and the face equation
  `D₄|_{X₅ = -(s₀X₃ + s₇)} = 0` (irreducible `R`, `4 ∈ vars R`).
* `rawSlope_false_of_faces`: (F), (M1), (M2) with `4, 6 ∈ vars R` and degree `≤ 2` are
  contradictory; `rawSlope_normalize`: scaling a raw slope to `s₁ = 1`.

Scope: the face conclusions of `CubeTypeU0RawFace` enter only as hypotheses. Nothing here
classifies `U₀`, N2 or O2, and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — raw-slope shapes -/

section Vars

variable {σ : Type*} [DecidableEq σ]

private theorem rs_nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem rs_nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

omit [DecidableEq σ] in
private theorem rs_nm_X {k i : σ} (h : k ≠ i) : k ∉ (X i : MvPolynomial σ K).vars := by
  rw [vars_X]; simpa using h

omit [DecidableEq σ] in
private theorem rs_nm_C {k : σ} (a : K) : k ∉ (C a : MvPolynomial σ K).vars := by
  simp [vars_C]

/-- Variables of the affine form `a X_i + c`. -/
private theorem rs_nm_lin₁ {k i : σ} (hi : k ≠ i) (a c : K) :
    k ∉ (C a * X i + C c : MvPolynomial σ K).vars :=
  rs_nm_add (rs_nm_mul (rs_nm_C a) (rs_nm_X hi)) (rs_nm_C c)

/-- Variables of the affine form `a X_i + b X_j + d X_l + c`. -/
private theorem rs_nm_lin₃ {k i j l : σ} (hi : k ≠ i) (hj : k ≠ j) (hl : k ≠ l) (a b d c : K) :
    k ∉ (C a * X i + C b * X j + C d * X l + C c : MvPolynomial σ K).vars :=
  rs_nm_add (rs_nm_add (rs_nm_add (rs_nm_mul (rs_nm_C a) (rs_nm_X hi))
    (rs_nm_mul (rs_nm_C b) (rs_nm_X hj))) (rs_nm_mul (rs_nm_C d) (rs_nm_X hl))) (rs_nm_C c)

/-- Variables of the affine form `a X_i + X_j + c`. -/
private theorem rs_nm_lin {k i j : σ} (hi : k ≠ i) (hj : k ≠ j) (a c : K) :
    k ∉ (C a * X i + X j + C c : MvPolynomial σ K).vars :=
  rs_nm_add (rs_nm_add (rs_nm_mul (rs_nm_C a) (rs_nm_X hi)) (rs_nm_X hj)) (rs_nm_C c)

private theorem rs_nm_neg_lin {k i : σ} (hi : k ≠ i) (a c : K) :
    k ∉ (-(C a * X i + C c) : MvPolynomial σ K).vars := by
  rw [vars_neg]
  exact rs_nm_lin₁ hi a c

/-- The affine form `a X_i + X_j + c` (`i ≠ j`) is nonzero. -/
private theorem rs_lin_ne_zero {i j : σ} (hij : i ≠ j) (a c : K) :
    (C a * X i + X j + C c : MvPolynomial σ K) ≠ 0 := by
  intro h
  have h1 := congrArg (eval (Pi.single j (1 : K))) h
  have h0 := congrArg (MvPolynomial.eval (0 : σ → K)) h
  simp [hij] at h1 h0
  have : (1 : K) = 0 := by linear_combination h1 - h0
  exact one_ne_zero this

end Vars

section Shapes

/-- **An affine polynomial vanishing on a graph** `X_s = -L` (`s ∉ vars L`) is a constant
multiple of `X_s + L`. Project-local (generalises `eq_C_mul_of_aeval_update_eq_zero`). -/
theorem eq_C_mul_X_add_of_aeval_update_eq_zero {P L : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hL : s ∉ L.vars) (hP : P.totalDegree ≤ 1)
    (h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-L)) P = 0) :
    ∃ μ : K, P = C μ * (X s + L) := by
  clear hL
  have hA : AffIn s P := affIn_of_degreeOf_le_one ((degreeOf_le_totalDegree P s).trans hP)
  have hD : bsDiff s P = C ((bsDiff s P).coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.mp ?_
    by_cases hz : bsDiff s P = 0
    · rw [hz, totalDegree_zero]
    · have := totalDegree_bsDiff_add_one_le hA hz
      omega
  set μ := (bsDiff s P).coeff 0
  have hsplit := hA.eq_bsZ_add
  rw [hD] at hsplit
  refine ⟨μ, ?_⟩
  rw [hsplit] at h0
  simp only [map_add, map_mul, aeval_X, update_self, aeval_C, algebraMap_eq,
    aeval_update_eq_self (self_notMem_vars_bsZ s P)] at h0
  rw [hsplit]
  linear_combination h0

/-- `D_t` has total degree `≤ 1` when `R` does `≤ 2`. -/
private theorem rs_deg_bsDiff {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) (t : Fin 8) : (bsDiff t (constPoly R)).totalDegree ≤ 1 := by
  have hB : (constPoly R).totalDegree ≤ 2 :=
    (totalDegree_bsZ_le (P := R) (i := 7) (affIn_of_polyMA hR 7)).trans hd
  by_cases ht : bsDiff t (constPoly R) = 0
  · rw [ht, totalDegree_zero]; exact zero_le_one
  · have := totalDegree_bsDiff_add_one_le (affIn_of_polyMA (polyMA_constPoly hR) t) ht
    omega

/-- `X₇` does not occur in `D_t`. -/
private theorem rs_seven_nm (R : MvPolynomial (Fin 8) K) (t : Fin 8) :
    (7 : Fin 8) ∉ (bsDiff t (constPoly R)).vars :=
  notMem_vars_bsDiff t fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this

/-- The unit difference in a variable that does not occur vanishes. -/
private theorem rs_bsDiff_eq_zero {P : MvPolynomial (Fin 8) K} {t : Fin 8} (ht : t ∉ P.vars) :
    bsDiff t P = 0 := by
  rw [bsDiff, aeval_update_eq_self ht, aeval_update_eq_self ht, sub_self]

/-- The face equation `F_A` alone: `D₆ = μ (X₄ + L)` with `L = s₀X₁ + s₂X₅ + s₃X₇ + s₇`, `μ ≠ 0`,
and the `X₇`-coefficient `μ s₃` of the right side vanishes. -/
private theorem rs_shape {R : MvPolynomial (Fin 8) K} {s₀ b d s₇ : K} (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) (h6 : bsDiff 6 (constPoly R) ≠ 0)
    (hF : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 1 + C b * X 5 + C d * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0) :
    ∃ μ : K, μ ≠ 0 ∧ d = 0 ∧
      bsDiff 6 (constPoly R) = C μ * (C s₀ * X 1 + X 4 + C b * X 5 + C s₇) := by
  obtain ⟨μ, hμ⟩ := eq_C_mul_X_add_of_aeval_update_eq_zero
    (rs_nm_lin₃ (by decide) (by decide) (by decide) s₀ b d s₇) (rs_deg_bsDiff hR hd 6) hF
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hμ
    exact h6 hμ
  have h7 := congrArg (bsDiff 7) hμ
  rw [rs_bsDiff_eq_zero (rs_seven_nm R 6)] at h7
  have e : (C (μ * d) : MvPolynomial (Fin 8) K) = 0 := by
    rw [h7]
    simp [bsDiff]
    ring
  have hd0 : d = 0 := (mul_eq_zero.mp (C_eq_zero.mp e)).resolve_left hμ0
  refine ⟨μ, hμ0, hd0, ?_⟩
  rw [hμ, hd0, C_0]
  ring

/-- **Shape forced by `F_A`**: for multi-affine `R` of total degree `≤ 2` with `D₆ ≠ 0`, the face
equation `F_A` forces `s₃ = 0` and `D₆ = μ (s₀X₁ + X₄ + s₂X₅ + s₇)`, `μ ≠ 0`. Project-local; not a
classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem rawFA_shape {R : MvPolynomial (Fin 8) K} {s₀ s₂ s₃ s₇ : K} (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) (h6 : bsDiff 6 (constPoly R) ≠ 0)
    (hA : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0) :
    ∃ μ : K, μ ≠ 0 ∧ s₃ = 0 ∧
      bsDiff 6 (constPoly R) = C μ * (C s₀ * X 1 + X 4 + C s₂ * X 5 + C s₇) :=
  rs_shape hR hd h6 hA

/-- **Shape forced by `F_B`**: for multi-affine `R` of total degree `≤ 2` with `D₆ ≠ 0`, the face
equation `F_B` forces `s₂ = 0` and `D₆ = μ (s₀X₁ + X₄ + s₃X₅ + s₇)`, `μ ≠ 0`. Project-local; not a
classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem rawFB_shape {R : MvPolynomial (Fin 8) K} {s₀ s₂ s₃ s₇ : K} (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) (h6 : bsDiff 6 (constPoly R) ≠ 0)
    (hB : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0) :
    ∃ μ : K, μ ≠ 0 ∧ s₂ = 0 ∧
      bsDiff 6 (constPoly R) = C μ * (C s₀ * X 1 + X 4 + C s₃ * X 5 + C s₇) :=
  rs_shape hR hd h6 hB

end Shapes

section UpperFour

variable {R : MvPolynomial (Fin 8) K} {s₀ s₇ : K}

/-- A unit has zero unit difference. -/
private theorem rs_bsDiff_of_isUnit {p : MvPolynomial (Fin 8) K} (hu : IsUnit p) (i : Fin 8) :
    bsDiff i p = 0 := by
  obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  simp [bsDiff]

/-- Vanishing of `B` on the slope hyperplane `X₁ = -(s₀ X₀ + s₇)` makes `R = S₄ (X₇ + D₁)`
reducible (`S₄ = s₀ X₀ + X₁ + s₇`). -/
private theorem rs_not_irreducible (hR : PolyMA R) (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₇)
    (h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (-(C s₀ * X 0 + C s₇)))
      (constPoly R) = 0) : ¬ Irreducible R := by
  intro hirr
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) 1).eq_bsZ_add
  have n0 := self_notMem_vars_bsZ 1 (constPoly R)
  have n1 := self_notMem_vars_bsDiff 1 (constPoly R)
  have h7 : (7 : Fin 8) ∉ (bsDiff 1 (constPoly R)).vars := rs_seven_nm R 1
  have e : bsZ 1 (constPoly R) = (C s₀ * X 0 + C s₇) * bsDiff 1 (constPoly R) := by
    have := h0
    rw [hB, map_add, map_mul, aeval_X, update_self, aeval_update_eq_self n0,
      aeval_update_eq_self n1] at this
    linear_combination this
  have hRe : R = (C s₀ * X 0 + X 1 + C s₇) * (X 7 + bsDiff 1 (constPoly R)) := by
    conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, e]
    ring
  rcases hirr.isUnit_or_isUnit hRe with hu | hu
  · have := rs_bsDiff_of_isUnit hu 1
    simp only [bsDiff, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_self,
      update_of_ne (show (0 : Fin 8) ≠ 1 by decide)] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this
  · have := rs_bsDiff_of_isUnit hu 7
    rw [bsDiff, map_add, map_add, aeval_X, aeval_X, update_self, update_self,
      aeval_update_eq_self h7, aeval_update_eq_self h7] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this

/-- Evaluation of three cleared substitutions with a denominator per step. -/
private theorem rs_eval_hsub_three {G N₀ N₁ N₂ h₀ h₁ h₂ : MvPolynomial (Fin 16) K}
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
private theorem rs_eval_rename_sub (R : MvPolynomial (Fin 8) K) (ψ : Fin 8 → Fin 16) (s r : Fin 8)
    (a c : K) (w : Fin 16 → K) :
    eval w (rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c)))
      (constPoly R))) = evalP R (update (update (w ∘ ψ) s (-(a * w (ψ r) + c))) 7 0) := by
  rw [eval_rename, eval_aeval_update, eval_constPoly]
  simp only [map_neg, map_add, map_mul, eval_C, eval_X, Function.comp_apply]

private theorem rs_eval_rename (R : MvPolynomial (Fin 8) K) (ψ : Fin 8 → Fin 16)
    (w : Fin 16 → K) : eval w (rename ψ (constPoly R)) = evalP R (update (w ∘ ψ) 7 0) := by
  rw [eval_rename, eval_constPoly]

private theorem rs_eval_lin (i j : Fin 16) (a c : K) (w : Fin 16 → K) :
    eval w (C a * X i + X j + C c : MvPolynomial (Fin 16) K) = a * w i + w j + c := by
  simp

/-- A renamed substitution of `B` is affine in each slot other than the substituted one. -/
private theorem rs_affIn_sub (hR : PolyMA R) {ψ : Fin 8 → Fin 16} (hψ : Injective ψ)
    {s p r : Fin 8} (hsp : s ≠ p) (hsr : s ≠ r) {k : Fin 16} (hk : ψ s = k) (a c : K) :
    AffIn k (rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) p
      (-(C a * X r + C c))) (constPoly R))) :=
  hk ▸ affIn_rename hψ
    ((affIn_of_polyMA (polyMA_constPoly hR) s).aeval_update hsp (rs_nm_neg_lin hsr a c))

/-- The slope function of `S₄ = s₀ X₀ + X₁ + s₇`. -/
private theorem rs_slope (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₇) (f : Fin 8 → K) :
    slope (evalP R) f = s₀ * f 0 + f 1 + s₇ := by
  rw [← eval_slopePoly, hs]
  simp

/-- The boundary identity for `S₄`: at a packet with nonzero lower slopes, an upper face whose
slope vanishes, next to one whose slope does not, has vanishing slot-`7 = 0` value. -/
private theorem rs_boundary [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₇) (h : GenericAgree (evalP R)) (v : Initial K)
    (hB : s₀ * v.x + v.x₁ + s₇ ≠ 0) (hC : s₀ * v.x + v.x₂ + s₇ ≠ 0) (i j : Fin 4)
    (hi : slope (evalP R) (v.upperFace (evalP R) i) = 0)
    (hj : slope (evalP R) (v.upperFace (evalP R) j) ≠ 0) :
    evalP R (update (v.upperFace (evalP R) i) 7 0) = 0 := by
  have hl : ∀ ℓ, slope (evalP R) (v.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [rs_slope hs]
    fin_cases ℓ <;>
      simpa [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
  have key := const_mul_slope_eq_of_genericAgree (multiAffine_evalP hR) h v hl i j
  rw [hi, mul_zero] at key
  exact (mul_eq_zero.mp key).resolve_right hj

/-- Substitutions in two different variables commute when neither value involves the other
variable. -/
private theorem rs_aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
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

private theorem rs_bsDiff_aeval {s t : Fin 8} (hts : t ≠ s) {v : MvPolynomial (Fin 8) K}
    (hv : t ∉ v.vars) (P : MvPolynomial (Fin 8) K) :
    bsDiff t (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s v) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s v) (bsDiff t P) := by
  rw [bsDiff, bsDiff, map_sub, rs_aeval_update_comm hts (by simp) hv,
    rs_aeval_update_comm hts (by simp) hv]

/-- A split pair with constant denominator in the private variable. -/
private theorem rs_splitPair {P h : MvPolynomial (Fin 8) K} {t : Fin 8} (hP : AffIn t P)
    (ht : t ∉ h.vars) (hh : h ≠ 0) (hD : bsDiff t P ≠ 0) : SplitPair t P h :=
  ⟨bsZ t P, bsDiff t P, h, 0, self_notMem_vars_bsZ _ _, self_notMem_vars_bsDiff _ _, ht,
    by simp, hP.eq_bsZ_add, by ring, by rw [zero_mul, sub_zero]; exact mul_ne_zero hh hD⟩

/-- The substituted lower numerator splits in its private variable. -/
private theorem rs_splitPair_sub (hR : PolyMA R) {a c : K} {s r t : Fin 8} (hts : t ≠ s)
    (htr : t ≠ r)
    (hne : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c)))
      (bsDiff t (constPoly R)) ≠ 0) {i j : Fin 8} (hij : i ≠ j) (hti : t ≠ i) (htj : t ≠ j) :
    SplitPair t (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c)))
      (constPoly R)) (C a * X i + X j + C c) :=
  rs_splitPair ((affIn_of_polyMA (polyMA_constPoly hR) t).aeval_update hts
      (rs_nm_neg_lin htr a c)) (rs_nm_lin hti htj a c) (rs_lin_ne_zero hij a c)
    (by rwa [rs_bsDiff_aeval hts (rs_nm_neg_lin htr a c)])

/-- The unsubstituted lower numerator splits in its private variable. -/
private theorem rs_splitPair_plain (hR : PolyMA R) {a c : K} {t : Fin 8}
    (hne : bsDiff t (constPoly R) ≠ 0) {i j : Fin 8} (hij : i ≠ j) (hti : t ≠ i) (htj : t ≠ j) :
    SplitPair t (constPoly R) (C a * X i + X j + C c) :=
  rs_splitPair (affIn_of_polyMA (polyMA_constPoly hR) t) (rs_nm_lin hti htj a c)
    (rs_lin_ne_zero hij a c) hne

private theorem rs_splitPair_rename {a c : K} {φ : Fin 8 → Fin 16} (hφ : Injective φ) {t : Fin 8}
    {P : MvPolynomial (Fin 8) K} {i j : Fin 8} (hsp : SplitPair t P (C a * X i + X j + C c))
    {k i' j' : Fin 16} (hk : φ t = k) (hi : φ i = i') (hj : φ j = j') :
    SplitPair k (rename φ P) (C a * X i' + X j' + C c) := by
  have := splitPair_rename hφ hsp
  rwa [hk, map_add, map_add, map_mul, rename_C, rename_X, rename_X, rename_C, hi, hj] at this

/-- A pair coefficient `D_t` (`t ≠ 7`, `X_t` not in the slope) is nonzero once `t ∈ vars R`. -/
private theorem rs_bsDiff_ne_zero (hR : PolyMA R) {t : Fin 8} (ht7 : t ≠ 7)
    (hS : t ∉ (slopePoly R).vars) (ht : t ∈ R.vars) : bsDiff t (constPoly R) ≠ 0 := by
  intro h0
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) t).eq_bsZ_add
  rw [eq_X_seven_mul_slopePoly_add hR, hB, h0, mul_zero, add_zero] at ht
  exact rs_nm_add (rs_nm_mul (rs_nm_X ht7) hS) (self_notMem_vars_bsZ t _) ht

/-- **The cleared boundary polynomial of upper face `4`** for the slope `S₄ = s₀ X₀ + X₁ + s₇`:
on `σ₄ = 0` (`x₁₄ = -(s₀ x₄ + s₇)`), the solved values of the lower faces `124, 134, 234`
substituted into the upper-face rest polynomial `G` (slot `1` on the slope hyperplane), with
denominators `ℓ₁, ℓ₁, ℓ₂`. Project-local (not a classification). -/
def rawClear₄ (R : MvPolynomial (Fin 8) K) (s₀ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (hsub
    (rename (![4, 11, 9, 10, 12, 13, 14, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (-(C s₀ * X 0 + C s₇)))
        (constPoly R)))
    12 (rename (![0, 1, 2, 4, 5, 11, 9, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C s₀ * X 3 + C s₇)))
        (constPoly R)))
    (C s₀ * X 0 + X 1 + C s₇))
    13 (rename (![0, 1, 3, 4, 6, 11, 10, 15] : Fin 8 → Fin 16)
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C s₀ * X 3 + C s₇)))
        (constPoly R)))
    (C s₀ * X 0 + X 1 + C s₇))
    14 (rename (![0, 2, 3, 4, 8, 9, 10, 15] : Fin 8 → Fin 16) (constPoly R))
    (C s₀ * X 0 + X 2 + C s₇)

/-- **Evaluation of `rawClear₄`**: where `ℓ₁ ℓ₂ ≠ 0` it is `ℓ₁² ℓ₂` times the upper face `4`
equation (slot `7 = 0`) at the packet with `x₁₄ = -(s₀ w₄ + s₇)`. Project-local. -/
theorem eval_rawClear₄ (hR : PolyMA R) (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₇)
    (w : Fin 16 → K) (h1 : s₀ * w 0 + w 1 + s₇ ≠ 0) (h2 : s₀ * w 0 + w 2 + s₇ ≠ 0) :
    eval w (rawClear₄ R s₀ s₇) = (s₀ * w 0 + w 1 + s₇) ^ 2 * (s₀ * w 0 + w 2 + s₇) *
      evalP R (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, -(s₀ * w 4 + s₇), w 8, w 9, w 10⟩ :
        Initial K).upperFace (evalP R) 3) 7 0) := by
  rw [rawClear₄, rs_eval_hsub_three (u₀ := 12) (u₁ := 13) (u₂ := 14) (by decide) (by decide)
    (by decide)
    (rs_affIn_sub hR (by decide) (s := 4) (k := 12) (by decide) (by decide) rfl s₀ s₇)
    (rs_affIn_sub hR (by decide) (s := 5) (k := 13) (by decide) (by decide) rfl s₀ s₇)
    (rs_affIn_sub hR (by decide) (s := 6) (k := 14) (by decide) (by decide) rfl s₀ s₇)
    (notMem_vars_rename_of_forall_ne (by decide) _) (notMem_vars_rename_of_forall_ne (by decide) _)
    (notMem_vars_rename_of_forall_ne (by decide) _)
    (rs_nm_lin (by decide) (by decide) s₀ s₇) (rs_nm_lin (by decide) (by decide) s₀ s₇)
    (rs_nm_lin (by decide) (by decide) s₀ s₇)
    (by rwa [rs_eval_lin]) (by rwa [rs_eval_lin]) (by rwa [rs_eval_lin])]
  simp only [rs_eval_lin, rs_eval_rename_sub, rs_eval_rename]
  rw [sq]
  congr 1
  have hsl : ∀ F : Fin 8 → K, slope (evalP R) F = s₀ * F 0 + F 1 + s₇ := rs_slope hs
  simp only [Initial.upperFace, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
    solve, hsl, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄]
  congr 1
  funext j
  fin_cases j <;> simp [face, update] <;> congr 3 <;> funext i <;> fin_cases i <;> simp [update]

/-- **`rawClear₄` vanishes** under generic agreement (infinite field): density on
`ℓ₁ ℓ₂ σ₁ ≠ 0` and the boundary identity on upper faces `3` (slope `0`) and `0` (slope `σ₁`).
Project-local. -/
theorem rawClear₄_eq_zero [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₇) (h : GenericAgree (evalP R)) :
    rawClear₄ R s₀ s₇ = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₀ * X 0 + X 1 + C s₇) * (C s₀ * X 0 + X 2 + C s₇) * (C s₀ * X 1 + X 5 + C s₇))
    (mul_ne_zero (mul_ne_zero (rs_lin_ne_zero (by decide) s₀ s₇)
      (rs_lin_ne_zero (by decide) s₀ s₇)) (rs_lin_ne_zero (by decide) s₀ s₇)) fun w hw ↦ ?_
  simp only [map_mul, rs_eval_lin] at hw
  have hB := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hC := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have h1 := right_ne_zero_of_mul hw
  rw [eval_rawClear₄ hR hs w hB hC, rs_boundary hR hs h _ hB hC 3 0 ?_ ?_, mul_zero]
  · rw [rs_slope hs]
    simp [Initial.upperFace, Initial.faceUpper₄, face]
  · rw [rs_slope hs]
    simpa [Initial.upperFace, Initial.faceUpper₁, face] using h1

/-- **Face equation on upper face `4`**: for irreducible multi-affine `R` with slope
`s₀ X₀ + X₁ + s₇`, `4 ∈ vars R` and generic agreement (infinite field), `D₄` vanishes on
`X₅ = -(s₀ X₃ + s₇)`. Not a classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem rawFace_four [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₇) (h4 : (4 : Fin 8) ∈ R.vars)
    (h : GenericAgree (evalP R)) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C s₀ * X 3 + C s₇)))
      (bsDiff 4 (constPoly R)) = 0 := by
  by_contra h45
  have hD := rs_bsDiff_ne_zero hR (t := 4) (by decide)
    (by rw [hs]; exact rs_nm_lin (by decide) (by decide) s₀ s₇) h4
  have hE := rawClear₄_eq_zero hR hs h
  rw [rawClear₄] at hE
  have a12 := rs_affIn_sub hR (ψ := ![4, 11, 9, 10, 12, 13, 14, 15]) (by decide) (s := 4)
    (p := 1) (r := 0) (k := 12) (by decide) (by decide) rfl s₀ s₇
  have a13 := rs_affIn_sub hR (ψ := ![4, 11, 9, 10, 12, 13, 14, 15]) (by decide) (s := 5)
    (p := 1) (r := 0) (k := 13) (by decide) (by decide) rfl s₀ s₇
  have a14 := rs_affIn_sub hR (ψ := ![4, 11, 9, 10, 12, 13, 14, 15]) (by decide) (s := 6)
    (p := 1) (r := 0) (k := 14) (by decide) (by decide) rfl s₀ s₇
  have g2 := eq_zero_of_hsub_eq_zero (k := 8)
    (affIn_hsub (by decide) (affIn_hsub (by decide) a14
      (notMem_vars_rename_of_forall_ne (by decide) _) (rs_nm_lin (by decide) (by decide) s₀ s₇))
      (notMem_vars_rename_of_forall_ne (by decide) _) (rs_nm_lin (by decide) (by decide) s₀ s₇))
    (notMem_vars_hsub (notMem_vars_hsub (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _) (rs_nm_lin (by decide) (by decide) s₀ s₇))
      (notMem_vars_rename_of_forall_ne (by decide) _) (rs_nm_lin (by decide) (by decide) s₀ s₇))
    (rs_splitPair_rename (φ := ![0, 2, 3, 4, 8, 9, 10, 15]) (by decide)
      (rs_splitPair_plain hR (a := s₀) (c := s₇) (t := 4) (i := 0) (j := 1) hD (by decide)
        (by decide) (by decide)) rfl rfl rfl) hE
  have g1 := eq_zero_of_hsub_eq_zero (k := 6)
    (affIn_hsub (by decide) a13 (notMem_vars_rename_of_forall_ne (by decide) _)
      (rs_nm_lin (by decide) (by decide) s₀ s₇))
    (notMem_vars_hsub (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _) (rs_nm_lin (by decide) (by decide) s₀ s₇))
    (rs_splitPair_rename (φ := ![0, 1, 3, 4, 6, 11, 10, 15]) (by decide)
      (rs_splitPair_sub hR (s := 5) (r := 3) (t := 4) (i := 0) (j := 1) (by decide) (by decide)
        h45 (by decide) (by decide) (by decide)) rfl rfl rfl) g2
  have g0 := eq_zero_of_hsub_eq_zero (k := 5) a12 (notMem_vars_rename_of_forall_ne (by decide) _)
    (rs_splitPair_rename (φ := ![0, 1, 2, 4, 5, 11, 9, 15]) (by decide)
      (rs_splitPair_sub hR (s := 5) (r := 3) (t := 4) (i := 0) (j := 1) (by decide) (by decide)
        h45 (by decide) (by decide) (by decide)) rfl rfl rfl) g1
  exact rs_not_irreducible hR hs
    (rename_injective _ (by decide : Injective (![4, 11, 9, 10, 12, 13, 14, 15] : Fin 8 → Fin 16))
      (by rw [g0, map_zero])) hirr

end UpperFour

section Assembly

/-- **Raw slopes with `s₁ ≠ 0` do not agree**: for irreducible multi-affine `R` of total degree
`≤ 2` with `4, 6 ∈ vars R`, normalised raw slope `s₀ X₀ + X₁ + s₂ X₂ + s₃ X₃ + s₇` and generic
agreement (infinite field), the face alternatives (F), (M1), (M2) of `CubeTypeU0RawFace` (here
hypotheses) are contradictory. Not a classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem rawSlope_false_of_faces [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₂ s₃ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (h4 : (4 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h : GenericAgree (evalP R))
    (F : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0)
    (M1 : bsDiff 4 (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₂ * X 5 + C s₃ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0)
    (M2 : bsDiff 5 (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 1 + C s₃ * X 5 + C s₂ * X 7 + C s₇))) (bsDiff 6 (constPoly R)) = 0) :
    False := by
  have hS6 : (6 : Fin 8) ∉ (slopePoly R).vars := by
    rw [hs]
    exact rs_nm_add (rs_nm_add (rs_nm_add (rs_nm_add (rs_nm_mul (rs_nm_C _)
      (rs_nm_X (by decide))) (rs_nm_X (by decide))) (rs_nm_mul (rs_nm_C _) (rs_nm_X (by decide))))
      (rs_nm_mul (rs_nm_C _) (rs_nm_X (by decide)))) (rs_nm_C _)
  have hD6 := rs_bsDiff_ne_zero hR (t := 6) (by decide) hS6 h6
  have q : ∀ μ b : K,
      bsDiff 4 (C μ * (C s₀ * X 1 + X 4 + C b * X 5 + C s₇) : MvPolynomial (Fin 8) K) = C μ ∧
      bsDiff 5 (C μ * (C s₀ * X 1 + X 4 + C b * X 5 + C s₇) : MvPolynomial (Fin 8) K) =
        C (μ * b) := by
    intro μ b
    constructor <;> simp [bsDiff] <;> ring
  have hFA := F.elim id fun hB ↦ by
    obtain ⟨μ', hμ', -, he⟩ := rawFB_shape hR hd hD6 hB
    refine M1.resolve_left ?_
    rw [he, (q μ' s₃).1]
    exact C_ne_zero.mpr hμ'
  obtain ⟨μ, hμ, hs3, he⟩ := rawFA_shape hR hd hD6 hFA
  have hs2 : s₂ = 0 := by
    by_contra hs2
    have hB := M2.resolve_left (by
      rw [he, (q μ s₂).2]
      exact C_ne_zero.mpr (mul_ne_zero hμ hs2))
    obtain ⟨-, -, h2, -⟩ := rawFB_shape hR hd hD6 hB
    exact hs2 h2
  have hs' : slopePoly R = C s₀ * X 0 + X 1 + C s₇ := by
    rw [hs, hs2, hs3, C_0]
    ring
  obtain ⟨ν, hν⟩ := eq_C_mul_X_add_of_aeval_update_eq_zero (L := C s₀ * X 3 + C s₇)
    (rs_nm_lin₁ (by decide) s₀ s₇) (rs_deg_bsDiff hR hd 4) (rawFace_four hirr hR hs' h4 h)
  have e := bsDiff_comm (P := constPoly R) (by decide : (4 : Fin 8) ≠ 6)
  rw [he, (q μ s₂).1, hν] at e
  have h0 : (C μ : MvPolynomial (Fin 8) K) = 0 := by
    rw [e]
    simp [bsDiff]
  exact hμ (C_eq_zero.mp h0)

/-- **Normalising `s₁`** of a raw slope `s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₇` with `s₁ ≠ 0`: the
multiple `C s₁⁻¹ * R` has the normalised slope, and multi-affinity, support, total degree,
irreducibility and generic agreement are unchanged. Project-local (bookkeeping for the raw
reduction). -/
theorem rawSlope_normalize {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₇ : K} (h1 : s₁ ≠ 0)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) :
    slopePoly (C s₁⁻¹ * R) = C (s₀ / s₁) * X 0 + X 1 + C (s₂ / s₁) * X 2 +
        C (s₃ / s₁) * X 3 + C (s₇ / s₁) ∧
      (PolyMA (C s₁⁻¹ * R) ↔ PolyMA R) ∧ (C s₁⁻¹ * R).vars = R.vars ∧
      (C s₁⁻¹ * R).totalDegree = R.totalDegree ∧
      (Irreducible (C s₁⁻¹ * R) ↔ Irreducible R) ∧
      (GenericAgree (evalP (C s₁⁻¹ * R)) ↔ GenericAgree (evalP R)) := by
  have hi : s₁⁻¹ ≠ 0 := inv_ne_zero h1
  refine ⟨?_, ?_, vars_C_mul _ hi R, ?_, ?_, ?_⟩
  · rw [slopePoly_C_mul, hs]
    simp only [div_eq_mul_inv, map_mul]
    have hc : C s₁⁻¹ * (C s₁ : MvPolynomial (Fin 8) K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h1, C_1]
    linear_combination (X 1 : MvPolynomial (Fin 8) K) * hc
  · have e : ∀ v, (C s₁⁻¹ * R).degreeOf v = R.degreeOf v := fun v ↦
      degreeOf_C_mul v _ (mem_nonZeroDivisors_of_ne_zero hi)
    exact ⟨fun h v ↦ e v ▸ h v, fun h v ↦ (e v).symm ▸ h v⟩
  · by_cases hR : R = 0
    · rw [hR, mul_zero]
    · rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hi) hR, totalDegree_C, zero_add]
  · exact irreducible_isUnit_mul ((Ne.isUnit hi).map C)
  · have e : evalP (C s₁⁻¹ * R) = fun f ↦ s₁⁻¹ * evalP R f := by
      funext f
      simp [evalP]
    rw [e, Symmetry.genericAgree_smul_iff hi]

end Assembly

end

end IntegrableSystems.CubeType
