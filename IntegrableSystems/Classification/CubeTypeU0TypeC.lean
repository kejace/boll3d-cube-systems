module

public import IntegrableSystems.Classification.CubeTypePoleCross
public import IntegrableSystems.Classification.CubeTypeU0Slope46
public import IntegrableSystems.Classification.CubeTypeU0RawCase
public import IntegrableSystems.Classification.CubeTypeU0ConstSlope

/-!
# Slope reduction: type C (`s₄ s₅ s₆ ≠ 0`)

Blueprint chapter `Classification_CubeTypeU0TypeC`.

The slope is normalised to
`slopePoly R = S = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
C s₆ * X 6 + C s₇` (`s₄ = 1`). Write `B = constPoly R` and `D_t = bsDiff t B`.

* `pivot_not_irreducible`: vanishing of `B` on a slope hyperplane (any pivot) contradicts
  irreducibility.
* `bsDiff_constPoly_linear`: in total degree `≤ 2`, each `D_t` is affine.
* `typeC_pole_b5`, `typeC_pole_c5`, `typeC_pole_b4`, `typeC_pole_c6`, `typeC_pole_a`: the five
  single-pole identities from generic agreement.
* Steps 1–4: `typeCClear₁ … typeCClear₄` (cleared pole polynomials, written out), their
  evaluations and vanishing, and `typeC_coeff₁` (`q⁵₀ = q⁵₂ = q⁵₃ = q⁵₆ = 0`), `typeC_coeff₂`
  (`q⁵₁ = q⁵₄ = 0`), `typeC_D₅_eq_C` (`D₅ = C c₅`), `typeC_coeff₃` (`D₄ = C λ`),
  `typeC_coeff₄` (`D₆ = C (s₆ λ)`), `λ = c₅ / s₅`.
* `typeC_false_of_poles`, `typeC_false`: generic agreement fails for `s₄ s₅ s₆ ≠ 0`.

Scope: an exclusion for one family of slopes (type C). Nothing here classifies `U₀`, N2 or O2,
and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — slope type C -/

section Vars

variable {σ : Type*} [DecidableEq σ]

private theorem tc_nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem tc_nm_sub {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p - q).vars := fun h ↦
  (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq

private theorem tc_nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

omit [DecidableEq σ] in
private theorem tc_nm_neg {k : σ} {p : MvPolynomial σ K} (hp : k ∉ p.vars) :
    k ∉ (-p).vars := by rwa [vars_neg]

omit [DecidableEq σ] in
private theorem tc_nm_X {k i : σ} (h : k ≠ i) : k ∉ (X i : MvPolynomial σ K).vars := by
  rw [vars_X]; simpa using h

omit [DecidableEq σ] in
private theorem tc_nm_C {k : σ} (a : K) : k ∉ (C a : MvPolynomial σ K).vars := by
  simp [vars_C]

private theorem tc_nm_aeval {k u : σ} {c G : MvPolynomial σ K} (hG : k ∉ G.vars)
    (hc : k ∉ c.vars) : k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · exact hG (Finset.mem_of_mem_erase h')
  · exact hc h'

end Vars

/-- Closes goals `k ∉ p.vars` for explicit polynomial expressions. -/
local macro "tc_nm" : tactic => `(tactic| repeat (first
  | with_reducible refine tc_nm_add ?_ ?_
  | with_reducible refine tc_nm_sub ?_ ?_
  | with_reducible refine tc_nm_mul ?_ ?_
  | with_reducible refine tc_nm_neg ?_
  | with_reducible refine tc_nm_aeval ?_ ?_
  | with_reducible exact tc_nm_C _
  | ((with_reducible refine tc_nm_X ?_); decide)
  | ((with_reducible refine notMem_vars_rename_of_forall_ne ?_ _); decide)))

variable {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₅ s₆ s₇ : K}

/-- A unit has zero unit difference. -/
private theorem tc_bsDiff_of_isUnit {p : MvPolynomial (Fin 8) K} (hu : IsUnit p) (i : Fin 8) :
    bsDiff i p = 0 := by
  obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  simp [bsDiff]

/-- `X₇` does not occur in `D_t`. -/
private theorem tc_seven_nm (R : MvPolynomial (Fin 8) K) (t : Fin 8) :
    (7 : Fin 8) ∉ (bsDiff t (constPoly R)).vars :=
  notMem_vars_bsDiff t fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this

/-! ### Tools -/

/-- **Vanishing on a slope hyperplane contradicts irreducibility, any pivot**: if
`slopePoly R = C u * X i + L` with `u ≠ 0`, `i ≠ 7`, `L` free of `X_i`, and `constPoly R`
vanishes at `X_i = -(C u⁻¹ * L)`, then `R = (C u * X i + L) (X₇ + C u⁻¹ * D_i)` is not
irreducible. Project-local (generalises `slopeFour_not_irreducible`). -/
theorem pivot_not_irreducible {i : Fin 8} {u : K} {L : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hi : i ≠ 7) (hu : u ≠ 0) (hL : i ∉ L.vars) (hs : slopePoly R = C u * X i + L)
    (h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i (-(C u⁻¹ * L)))
      (constPoly R) = 0) :
    ¬ Irreducible R := by
  clear hi
  intro hirr
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) i).eq_bsZ_add
  have n0 := self_notMem_vars_bsZ i (constPoly R)
  have n1 := self_notMem_vars_bsDiff i (constPoly R)
  have h7 := tc_seven_nm R i
  have e : bsZ i (constPoly R) = C u⁻¹ * L * bsDiff i (constPoly R) := by
    have := h0
    rw [hB, map_add, map_mul, aeval_X, update_self, aeval_update_eq_self n0,
      aeval_update_eq_self n1] at this
    linear_combination this
  have hRe : R = (C u * X i + L) * (X 7 + C u⁻¹ * bsDiff i (constPoly R)) := by
    conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, e]
    have : C u * C u⁻¹ = (1 : MvPolynomial (Fin 8) K) := by
      rw [← C_mul, mul_inv_cancel₀ hu, C_1]
    linear_combination (-(X i * bsDiff i (constPoly R))) * this
  rcases hirr.isUnit_or_isUnit hRe with hU | hU
  · have := tc_bsDiff_of_isUnit hU i
    rw [bsDiff, map_add, map_add, map_mul, map_mul, aeval_C, aeval_C, aeval_X, aeval_X,
      update_self, update_self, aeval_update_eq_self hL, aeval_update_eq_self hL,
      algebraMap_eq] at this
    have : C u = (0 : MvPolynomial (Fin 8) K) := by linear_combination this
    exact hu (C_eq_zero.mp this)
  · have hX7 : (7 : Fin 8) ∉ (C u⁻¹ * bsDiff i (constPoly R)).vars := tc_nm_mul (tc_nm_C _) h7
    have := tc_bsDiff_of_isUnit hU 7
    rw [bsDiff, map_add, map_add, aeval_X, aeval_X, update_self, update_self,
      aeval_update_eq_self hX7, aeval_update_eq_self hX7] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this

/-- Total degree of `D_t` in total degree `≤ 2`. -/
private theorem tc_deg_bsDiff (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (t : Fin 8) :
    (bsDiff t (constPoly R)).totalDegree ≤ 1 := by
  have hB : (constPoly R).totalDegree ≤ 2 :=
    (totalDegree_bsZ_le (P := R) (i := 7) (affIn_of_polyMA hR 7)).trans hd
  by_cases ht : bsDiff t (constPoly R) = 0
  · rw [ht, totalDegree_zero]; exact zero_le_one
  · have := totalDegree_bsDiff_add_one_le (affIn_of_polyMA (polyMA_constPoly hR) t) ht
    omega

/-- **Affine form of `D_t`**: for `R` multi-affine of total degree `≤ 2`,
`D_t = C c_t + ∑ j, C q^t_j * X j` with `c_t = coeff 0 D_t`, `q^t_j = coeff (single j 1) D_t`.
Project-local. -/
theorem bsDiff_constPoly_linear (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (t : Fin 8) :
    bsDiff t (constPoly R) = C ((bsDiff t (constPoly R)).coeff 0) +
      ∑ j, C ((bsDiff t (constPoly R)).coeff (Finsupp.single j 1)) * X j :=
  eq_C_add_sum_of_totalDegree_le_one (tc_deg_bsDiff hR hd t)

/-! ### The five pole identities -/

/-- The difference of `R|_{X₇=0}` in slot `t` is `D_t` at `U[7 ↦ 0]`. -/
private theorem tc_delta (R : MvPolynomial (Fin 8) K) (U : Fin 8 → K) {t : Fin 8} (ht : t ≠ 7) :
    evalP R (update (update U t 1) 7 0) - evalP R (update (update U t 0) 7 0) =
      eval (update U 7 0) (bsDiff t (constPoly R)) := by
  rw [eval_bsDiff, eval_constPoly, eval_constPoly, update_comm ht.symm, update_idem,
    update_comm ht.symm, update_idem]

/-- The slope function of type C. -/
private theorem tc_slope
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (f : Fin 8 → K) :
    slope (evalP R) f =
      s₀ * f 0 + s₁ * f 1 + s₂ * f 2 + s₃ * f 3 + f 4 + s₅ * f 5 + s₆ * f 6 + s₇ := by
  rw [← eval_slopePoly, hs]
  simp

/-- **Pole (b5)**: at a pole of lower face `124` (`s₅ ≠ 0`), `D₅(U₁) = D₅(U₂)`.
Scope: an identity at pole packets; not a classification, not BHCC. -/
theorem typeC_pole_b5 [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0) (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 5 (constPoly R)) := by
  intro v hA hB hl
  have key := pole_same (multiAffine_evalP hR) h v (i := 0) (j := 1) (k := 1) (k' := 1) rfl
    hA hB hl
  simp only [poleSlot, tc_slope hs] at key
  rw [tc_delta R _ (by decide), tc_delta R _ (by decide)] at key
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, update_self] at key
  have : s₅ * (eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) -
      eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 5 (constPoly R))) = 0 := by
    simp only [update_of_ne (show (0 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (1 : Fin 8) ≠ 5 by decide), update_of_ne (show (2 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (3 : Fin 8) ≠ 5 by decide), update_of_ne (show (4 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (6 : Fin 8) ≠ 5 by decide)] at key
    linear_combination key
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h5)

/-- **Pole (c5)**: at a pole of lower face `134` (`s₅ ≠ 0`), `D₅(U₃) = D₅(U₄)`.
Scope: an identity at pole packets; not a classification, not BHCC. -/
theorem typeC_pole_c5 [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0) (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R)) := by
  intro v hA hB hl
  have key := pole_same (multiAffine_evalP hR) h v (i := 2) (j := 3) (k := 1) (k' := 1) rfl
    hA hB hl
  simp only [poleSlot, tc_slope hs] at key
  rw [tc_delta R _ (by decide), tc_delta R _ (by decide)] at key
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, update_self] at key
  have : s₅ * (eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)) -
      eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R))) = 0 := by
    simp only [update_of_ne (show (0 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (1 : Fin 8) ≠ 5 by decide), update_of_ne (show (2 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (3 : Fin 8) ≠ 5 by decide), update_of_ne (show (4 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (6 : Fin 8) ≠ 5 by decide)] at key
    linear_combination key
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h5)

/-- **Pole (b4)**: at a pole of lower face `124`, `D₅(U₁) = s₅ D₄(U₄)`.
Scope: an identity at pole packets; not a classification, not BHCC. -/
theorem typeC_pole_b4 [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        s₅ * eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 4 (constPoly R)) := by
  intro v hA hB hl
  have key := pole_same (multiAffine_evalP hR) h v (i := 0) (j := 3) (k := 1) (k' := 0) rfl
    hA hB hl
  simp only [poleSlot, tc_slope hs] at key
  rw [tc_delta R _ (by decide), tc_delta R _ (by decide)] at key
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, update_self] at key
  simp only [update_of_ne (show (0 : Fin 8) ≠ 5 by decide),
    update_of_ne (show (1 : Fin 8) ≠ 5 by decide), update_of_ne (show (2 : Fin 8) ≠ 5 by decide),
    update_of_ne (show (3 : Fin 8) ≠ 5 by decide), update_of_ne (show (4 : Fin 8) ≠ 5 by decide),
    update_of_ne (show (6 : Fin 8) ≠ 5 by decide),
    update_of_ne (show (0 : Fin 8) ≠ 4 by decide),
    update_of_ne (show (1 : Fin 8) ≠ 4 by decide), update_of_ne (show (2 : Fin 8) ≠ 4 by decide),
    update_of_ne (show (3 : Fin 8) ≠ 4 by decide), update_of_ne (show (5 : Fin 8) ≠ 4 by decide),
    update_of_ne (show (6 : Fin 8) ≠ 4 by decide)] at key
  linear_combination key

/-- **Pole (c6)**: at a pole of lower face `134`, `s₅ D₆(U₁) = s₆ D₅(U₃)`.
Scope: an identity at pole packets; not a classification, not BHCC. -/
theorem typeC_pole_c6 [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      s₅ * eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 6 (constPoly R)) =
        s₆ * eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)) := by
  intro v hA hB hl
  have key := pole_same (multiAffine_evalP hR) h v (i := 0) (j := 2) (k := 2) (k' := 1) rfl
    hA hB hl
  have e6 : slope (evalP R) (update (v.upperFace (evalP R) 0) (poleSlot 2) 1) -
      slope (evalP R) (update (v.upperFace (evalP R) 0) (poleSlot 2) 0) = s₆ := by
    rw [tc_slope hs, tc_slope hs]; simp [poleSlot]
  have e5 : slope (evalP R) (update (v.upperFace (evalP R) 2) (poleSlot 1) 1) -
      slope (evalP R) (update (v.upperFace (evalP R) 2) (poleSlot 1) 0) = s₅ := by
    rw [tc_slope hs, tc_slope hs]; simp [poleSlot]
  have p2 : poleSlot 2 = 6 := rfl
  have p1 : poleSlot 1 = 5 := rfl
  rw [e6, e5, p2, p1, tc_delta R _ (by decide), tc_delta R _ (by decide)] at key
  linear_combination key

/-- **Pole (a)**: at a pole of lower face `123`, `D₄(U₁) · slope(U₄) = R(U₄[7 ↦ 0])`.
Scope: an identity at pole packets; not a classification, not BHCC. -/
theorem typeC_pole_a [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 0) = 0 →
      evalP R (update (v.lowerFace 0) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 0 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 4 (constPoly R)) *
          slope (evalP R) (v.upperFace (evalP R) 3) =
        evalP R (update (v.upperFace (evalP R) 3) 7 0) := by
  intro v hA hB hl
  have key := pole_missed (multiAffine_evalP hR) h v (i := 0) (m := 3) (k := 0) (by decide)
    hA hB hl
  have h4 : slope (evalP R) (update (v.upperFace (evalP R) 0) (poleSlot 0) 1) -
      slope (evalP R) (update (v.upperFace (evalP R) 0) (poleSlot 0) 0) = 1 := by
    rw [tc_slope hs, tc_slope hs]; simp [poleSlot]
  rw [h4, mul_one, tc_delta R _ (by decide)] at key
  exact key

/-! ### Step 1: `q⁵₀ = q⁵₂ = q⁵₃ = q⁵₆ = 0` (pole at `124`) -/

/-- Evaluation of an affine `D_t`. -/
private theorem tc_eval_D (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (t : Fin 8) (f : Fin 8 → K) :
    eval f (bsDiff t (constPoly R)) = (bsDiff t (constPoly R)).coeff 0 +
      ∑ j, (bsDiff t (constPoly R)).coeff (Finsupp.single j 1) * f j := by
  conv_lhs => rw [bsDiff_constPoly_linear hR hd t]
  simp

/-- Evaluation of a renamed `constPoly`. -/
private theorem tc_eval_N (ψ : Fin 8 → Fin 16) (w : Fin 16 → K) :
    eval w (rename ψ (constPoly R)) = evalP R (update (w ∘ ψ) 7 0) := by
  rw [eval_rename, eval_constPoly]

/-- The solved value `y₁₂₃` at the packet `⟨w₀, …, w₁₀⟩`. -/
private theorem tc_x₁₂₃
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (w : Fin 16 → K) :
    (⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ : Initial K).x₁₂₃ (evalP R) =
      -eval w (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R)) /
        (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + w 5 + s₅ * w 6 + s₆ * w 8 + s₇) := by
  rw [Initial.x₁₂₃, solve, tc_slope hs, tc_eval_N]
  congr 2
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- The solved value `y₁₂₄` at the packet `⟨w₀, …, w₁₀⟩`. -/
private theorem tc_x₁₂₄
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (w : Fin 16 → K) :
    (⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ : Initial K).x₁₂₄ (evalP R) =
      -eval w (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R)) /
        (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 5 + s₅ * w 7 + s₆ * w 9 + s₇) := by
  rw [Initial.x₁₂₄, solve, tc_slope hs, tc_eval_N]
  congr 2
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- The solved value `y₁₃₄` at the packet `⟨w₀, …, w₁₀⟩`. -/
private theorem tc_x₁₃₄
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (w : Fin 16 → K) :
    (⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ : Initial K).x₁₃₄ (evalP R) =
      -eval w (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R)) /
        (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₆ * w 10 + s₇) := by
  rw [Initial.x₁₃₄, solve, tc_slope hs, tc_eval_N]
  congr 2
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- The solved value `y₂₃₄` at the packet `⟨w₀, …, w₁₀⟩`. -/
private theorem tc_x₂₃₄
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (w : Fin 16 → K) :
    (⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ : Initial K).x₂₃₄ (evalP R) =
      -eval w (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R)) /
        (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 8 + s₅ * w 9 + s₆ * w 10 + s₇) := by
  rw [Initial.x₂₃₄, solve, tc_slope hs, tc_eval_N]
  congr 2
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- **The cleared polynomial of Step 1** (`q = q⁵`, `qⱼ = coeff (single j 1) D₅`):
`A_c A_d (q₀ (X₁ - X₂) + q₂ (X₆ - X₈) + q₃ (X₇ - X₉)) - q₆ A_d N_c + q₆ A_c N_d`, i.e.
`hsub (hsub G₁ 14 N_c A_c) 15 N_d A_d` written out, with `N_c, N_d` the renamed `constPoly R`
(`λ_C = ![0,1,3,4,6,7,10,11]`, `λ_D = ![0,2,3,4,8,9,10,11]`) and `A_c, A_d` the renamed slopes.
Not a classification of `U₀`. -/
def typeCClear₁ (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₃ s₅ s₆ s₇ : K) :
    MvPolynomial (Fin 16) K :=
  (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₅ * X 7 + C s₆ * X 10 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
        C s₇) *
      (C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 0 1)) * (X 1 - X 2) +
        C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 2 1)) * (X 6 - X 8) +
        C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 3 1)) * (X 7 - X 9)) -
    C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 6 1)) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
        C s₇) * rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R) +
    C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 6 1)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₅ * X 7 + C s₆ * X 10 +
        C s₇) * rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R)

/-- **Evaluation of `typeCClear₁`**: where `A_c A_d ≠ 0` it is `A_c A_d (D₅(U₁) - D₅(U₂))` at
the packet `v = ⟨w₀, …, w₁₀⟩`. -/
theorem eval_typeCClear₁ (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₆ * w 10 + s₇) *
      (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 8 + s₅ * w 9 + s₆ * w 10 + s₇) ≠ 0) :
    eval w (typeCClear₁ R s₀ s₁ s₂ s₃ s₅ s₆ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₆ * w 10 + s₇) *
        (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 8 + s₅ * w 9 + s₆ * w 10 + s₇) *
        (eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ :
            Initial K).upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) -
          eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ :
            Initial K).upperFace (evalP R) 1) 7 0) (bsDiff 5 (constPoly R))) := by
  have hc := left_ne_zero_of_mul hA
  have hdd := right_ne_zero_of_mul hA
  have e134 := tc_x₁₃₄ (R := R) hs w
  have e234 := tc_x₂₃₄ (R := R) hs w
  rw [tc_eval_D hR hd, tc_eval_D hR hd]
  simp only [Fin.sum_univ_eight, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, face]
  simp only [typeCClear₁, map_add, map_sub, map_mul, eval_C, eval_X, e134, e234]
  simp [update]
  field_simp
  ring

/-- A polynomial with two different values is nonzero. -/
private theorem tc_ne_zero_of_eval {σ : Type*} {p : MvPolynomial σ K} (f g : σ → K)
    (h : eval f p ≠ eval g p) : p ≠ 0 := fun h0 ↦ h (by simp [h0])

/-- `constPoly R` does not vanish on the slope hyperplane `X₄ = -(S - X₄)`. -/
private theorem tc_N4_ne (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 + C s₇)))
      (constPoly R) ≠ 0 := by
  intro h0
  refine pivot_not_irreducible (i := 4) (u := 1)
    (L := C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 + C s₇)
    hR (by decide) one_ne_zero (by tc_nm) (by rw [hs, C_1]; ring) ?_ hirr
  rwa [inv_one, C_1, one_mul]

/-- **`typeCClear₁` vanishes** under the pole identity (b5) (infinite field, `R` irreducible,
`s₅ ≠ 0`): density on `A_a' A_c A_d N_b⁰ ≠ 0` with the pivot `x₁₂ = w₅`. Not a classification
of `U₀`. -/
theorem typeCClear₁_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 5 (constPoly R))) :
    typeCClear₁ R s₀ s₁ s₂ s₃ s₅ s₆ s₇ = 0 := by
  have hNb := tc_N4_ne hirr hR hs
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₃ * (X 3 - X 4) + C s₅ * (X 6 - X 7) + C s₆ * (X 8 - X 9)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₅ * X 7 + C s₆ * X 10 +
        C s₇) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
        C s₇) *
      rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
            C s₇))) (constPoly R)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) fun w hw ↦ ?_
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simpa using h5)
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simp)
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp)
  · exact fun h0 ↦ hNb (rename_injective _
      (by decide : Injective (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16))
      (by rw [h0, map_zero]))
  simp only [map_mul] at hw
  have hb := right_ne_zero_of_mul hw
  have hdd := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  simp only [map_add, map_mul, map_sub, eval_C, eval_X] at ha hc hdd
  rw [eval_rename, eval_aeval_update, eval_constPoly] at hb
  set π := -(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + s₅ * w 7 + s₆ * w 9 + s₇) with hπ
  have hfree : (5 : Fin 16) ∉ (typeCClear₁ R s₀ s₁ s₂ s₃ s₅ s₆ s₇).vars := by
    unfold typeCClear₁; tc_nm
  rw [← eval_update_of_notMem_vars hfree w π,
    eval_typeCClear₁ hR hd hs _ (by simpa [update] using mul_ne_zero hc hdd)]
  refine mul_eq_zero_of_right _ (sub_eq_zero.mpr (hP _ ?_ ?_ ?_))
  · rw [tc_slope hs]
    simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, update, hπ]
    ring
  · convert hb using 2
    funext i
    fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, update, hπ]
  · intro ℓ hℓ
    rw [tc_slope hs]
    fin_cases ℓ
    · simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, update, hπ]
      convert ha using 1
      ring_nf
    · exact absurd rfl hℓ
    · simpa [Initial.lowerFace, Initial.faceLower₁₃₄, face, update] using hc
    · simpa [Initial.lowerFace, Initial.faceLower₂₃₄, face, update] using hdd

/-- **Step 1 of type C**: under the hypotheses of `typeCClear₁_eq_zero`,
`q⁵₂ = 0 ∧ q⁵₆ = 0 ∧ q⁵₀ = 0 ∧ q⁵₃ = 0` (`q⁵ⱼ = coeff (single j 1) D₅`). Route: on `A_c = 0`
(`w₆ ↦ -(A_c - w₆)`) the identity reads `q₆ A_d N_c⁰ = 0` with `N_c⁰ ≠ 0`
(`pivot_not_irreducible`), so `q₆ = 0`; then `A_c A_d G₁⁰ = 0` gives the rest. Not a
classification of `U₀`. -/
theorem typeC_coeff₁ [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 5 (constPoly R))) :
    (bsDiff 5 (constPoly R)).coeff (Finsupp.single 2 1) = 0 ∧
      (bsDiff 5 (constPoly R)).coeff (Finsupp.single 6 1) = 0 ∧
      (bsDiff 5 (constPoly R)).coeff (Finsupp.single 0 1) = 0 ∧
      (bsDiff 5 (constPoly R)).coeff (Finsupp.single 3 1) = 0 := by
  have hE := typeCClear₁_eq_zero hirr hR hd hs h5 hP
  have hNc := tc_N4_ne hirr hR hs
  rw [typeCClear₁] at hE
  set q₀ := (bsDiff 5 (constPoly R)).coeff (Finsupp.single 0 1)
  set q₂ := (bsDiff 5 (constPoly R)).coeff (Finsupp.single 2 1)
  set q₃ := (bsDiff 5 (constPoly R)).coeff (Finsupp.single 3 1)
  set q₆ := (bsDiff 5 (constPoly R)).coeff (Finsupp.single 6 1)
  have key : ∀ w : Fin 16 → K, eval w (C q₆ *
      ((C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
        C s₇) *
      rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
            C s₇))) (constPoly R)))) = eval w 0 := by
    intro w
    have h0 := congrArg (MvPolynomial.eval (update w 6
      (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + s₅ * w 7 + s₆ * w 10 + s₇)))) hE
    have hN : eval (update w 6
        (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + s₅ * w 7 + s₆ * w 10 + s₇)))
        (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R)) =
        eval w (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16)
          (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
            (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
              C s₇))) (constPoly R))) := by
      rw [eval_rename, eval_rename, eval_aeval_update]
      refine congrArg (fun f ↦ MvPolynomial.eval f (constPoly R)) ?_
      funext i
      fin_cases i <;> simp [update]
    rw [map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, hN] at h0
    simp only [map_add, map_sub, map_mul, map_zero, eval_C, eval_X] at h0 ⊢
    simp only [update, show (0 : Fin 16) ≠ 6 by decide, show (1 : Fin 16) ≠ 6 by decide,
      show (2 : Fin 16) ≠ 6 by decide, show (3 : Fin 16) ≠ 6 by decide,
      show (4 : Fin 16) ≠ 6 by decide, show (7 : Fin 16) ≠ 6 by decide,
      show (8 : Fin 16) ≠ 6 by decide, show (9 : Fin 16) ≠ 6 by decide,
      show (10 : Fin 16) ≠ 6 by decide, dite_false, dite_true] at h0
    linear_combination -h0
  have hq₆ : q₆ = 0 := by
    have hp := MvPolynomial.funext key
    rcases mul_eq_zero.mp hp with h | h
    · exact C_eq_zero.mp h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp) h'
      · exact hNc (rename_injective _
          (by decide : Injective (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16))
          (by rw [h', map_zero]))
  have hG : C q₀ * (X 1 - X 2) + C q₂ * (X 6 - X 8) + C q₃ * (X 7 - X 9) =
      (0 : MvPolynomial (Fin 16) K) := by
    simp only [hq₆, C_0, zero_mul, sub_zero, add_zero] at hE
    rcases mul_eq_zero.mp hE with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simp) h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp) h'
    · exact h
  have e : ∀ j : Fin 16, eval (fun i ↦ if i = j then 1 else 0)
      (C q₀ * (X 1 - X 2) + C q₂ * (X 6 - X 8) + C q₃ * (X 7 - X 9) :
        MvPolynomial (Fin 16) K) = 0 := fun j ↦ by rw [hG, map_zero]
  have e1 := e 1
  have e6 := e 6
  have e7 := e 7
  simp at e1 e6 e7
  exact ⟨e6, hq₆, e1, e7⟩

/-! ### Step 2: `q⁵₁ = q⁵₄ = 0` (pole at `134`); `D₅` is constant -/

/-- **The cleared polynomial of Step 2** (`q = q⁵`):
`A_a A_b (q₀ (X₃ - X₄) + q₁ (X₆ - X₇) + q₂ (X₈ - X₉)) - q₄ A_b N_a + q₄ A_a N_b`, i.e.
`hsub (hsub G₂ 12 N_a A_a) 13 N_b A_b` written out (`λ_A = ![0,1,2,3,5,6,8,11]`,
`λ_B = ![0,1,2,4,5,7,9,11]`). Not a classification of `U₀`. -/
def typeCClear₂ (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₃ s₅ s₆ s₇ : K) :
    MvPolynomial (Fin 16) K :=
  (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₅ * X 6 + C s₆ * X 8 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 5 + C s₅ * X 7 + C s₆ * X 9 +
        C s₇) *
      (C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 0 1)) * (X 3 - X 4) +
        C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 1 1)) * (X 6 - X 7) +
        C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 2 1)) * (X 8 - X 9)) -
    C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 4 1)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 5 + C s₅ * X 7 + C s₆ * X 9 +
        C s₇) * rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R) +
    C ((bsDiff 5 (constPoly R)).coeff (Finsupp.single 4 1)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₅ * X 6 + C s₆ * X 8 +
        C s₇) * rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R)

/-- **Evaluation of `typeCClear₂`**: where `A_a A_b ≠ 0` it is `A_a A_b (D₅(U₃) - D₅(U₄))` at
the packet `v = ⟨w₀, …, w₁₀⟩`. -/
theorem eval_typeCClear₂ (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + w 5 + s₅ * w 6 + s₆ * w 8 + s₇) *
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 5 + s₅ * w 7 + s₆ * w 9 + s₇) ≠ 0) :
    eval w (typeCClear₂ R s₀ s₁ s₂ s₃ s₅ s₆ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + w 5 + s₅ * w 6 + s₆ * w 8 + s₇) *
        (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 5 + s₅ * w 7 + s₆ * w 9 + s₇) *
        (eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ :
            Initial K).upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)) -
          eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ :
            Initial K).upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R))) := by
  have ha := left_ne_zero_of_mul hA
  have hb := right_ne_zero_of_mul hA
  have e123 := tc_x₁₂₃ (R := R) hs w
  have e124 := tc_x₁₂₄ (R := R) hs w
  rw [tc_eval_D hR hd, tc_eval_D hR hd]
  simp only [Fin.sum_univ_eight, Initial.upperFace, Initial.faceUpper₃, Initial.faceUpper₄,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, face]
  simp only [typeCClear₂, map_add, map_sub, map_mul, eval_C, eval_X, e123, e124]
  simp [update]
  field_simp
  ring

/-- `constPoly R` does not vanish on the slope hyperplane `X₆ = -s₆⁻¹ (S - s₆ X₆)`. -/
private theorem tc_N6_ne (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h6 : s₆ ≠ 0) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6
      (-(C s₆⁻¹ * (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
        C s₇)))) (constPoly R) ≠ 0 := fun h0 ↦
  pivot_not_irreducible (i := 6) (u := s₆)
    (L := C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 + C s₇)
    hR (by decide) h6 (by tc_nm) (by rw [hs]; ring) h0 hirr

/-- **`typeCClear₂` vanishes** under the pole identity (c5) (infinite field, `R` irreducible,
`s₆ ≠ 0`; `s₅ ≠ 0` is not needed here): density on `A_a A_b A_d' N_c⁰ ≠ 0` with the pivot `x₃₄ = w₁₀`. Not a
classification of `U₀`. -/
theorem typeCClear₂_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h6 : s₆ ≠ 0)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R))) :
    typeCClear₂ R s₀ s₁ s₂ s₃ s₅ s₆ s₇ = 0 := by
  have hNc := tc_N6_ne hirr hR hs h6
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₅ * X 6 + C s₆ * X 8 +
        C s₇) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 5 + C s₅ * X 7 + C s₆ * X 9 +
        C s₇) *
      (C s₁ * (X 2 - X 1) + (X 8 - X 6) + C s₅ * (X 9 - X 7)) *
      rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6
          (-(C s₆⁻¹ * (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
            C s₇)))) (constPoly R)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) fun w hw ↦ ?_
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp)
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp)
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp)
  · exact fun h0 ↦ hNc (rename_injective _
      (by decide : Injective (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16))
      (by rw [h0, map_zero]))
  simp only [map_mul] at hw
  have hc := right_ne_zero_of_mul hw
  have hd' := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  simp only [map_add, map_mul, map_sub, eval_C, eval_X] at ha hb hd'
  rw [eval_rename, eval_aeval_update, eval_constPoly] at hc
  set π := -(s₆⁻¹ * (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₇)) with hπ
  have hπ' : s₆ * π = -(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₇) := by
    rw [hπ]; field_simp
  have hfree : (10 : Fin 16) ∉ (typeCClear₂ R s₀ s₁ s₂ s₃ s₅ s₆ s₇).vars := by
    unfold typeCClear₂; tc_nm
  rw [← eval_update_of_notMem_vars hfree w π,
    eval_typeCClear₂ hR hd hs _ (by simpa [update] using mul_ne_zero ha hb)]
  refine mul_eq_zero_of_right _ (sub_eq_zero.mpr (hP _ ?_ ?_ ?_))
  · rw [tc_slope hs]
    simp [Initial.lowerFace, Initial.faceLower₁₃₄, face, update]
    linear_combination hπ'
  · convert hc using 2
    funext i
    fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₁₃₄, face, update, hπ]
  · intro ℓ hℓ
    rw [tc_slope hs]
    fin_cases ℓ
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₃, face, update] using ha
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₄, face, update] using hb
    · exact absurd rfl hℓ
    · simp [Initial.lowerFace, Initial.faceLower₂₃₄, face, update]
      intro h0
      apply hd'
      linear_combination h0 - hπ'

/-- **Step 2 of type C**: under the hypotheses of `typeCClear₂_eq_zero`, `q⁵₁ = 0 ∧ q⁵₄ = 0`.
Route: on `A_a = 0` (`w₅ ↦ -(A_a - w₅)`) the identity reads
`q₄ (s₃ (w₄ - w₃) + s₅ (w₇ - w₆) + s₆ (w₉ - w₈)) N_a⁰ = 0`, so `q₄ = 0`; then
`A_a A_b G₂⁰ = 0` gives `q₁ = 0`. Not a classification of `U₀`. -/
theorem typeC_coeff₂ [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0) (h6 : s₆ ≠ 0)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R))) :
    (bsDiff 5 (constPoly R)).coeff (Finsupp.single 1 1) = 0 ∧
      (bsDiff 5 (constPoly R)).coeff (Finsupp.single 4 1) = 0 := by
  have hE := typeCClear₂_eq_zero hirr hR hd hs h6 hP
  have hNa := tc_N4_ne hirr hR hs
  rw [typeCClear₂] at hE
  set q₀ := (bsDiff 5 (constPoly R)).coeff (Finsupp.single 0 1)
  set q₁ := (bsDiff 5 (constPoly R)).coeff (Finsupp.single 1 1)
  set q₂ := (bsDiff 5 (constPoly R)).coeff (Finsupp.single 2 1)
  set q₄ := (bsDiff 5 (constPoly R)).coeff (Finsupp.single 4 1)
  have key : ∀ w : Fin 16 → K, eval w (C q₄ *
      ((C s₃ * (X 4 - X 3) + C s₅ * (X 7 - X 6) + C s₆ * (X 9 - X 8)) *
      rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
            C s₇))) (constPoly R)))) = eval w 0 := by
    intro w
    have h0 := congrArg (MvPolynomial.eval (update w 5
      (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₅ * w 6 + s₆ * w 8 + s₇)))) hE
    have hN : eval (update w 5
        (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₅ * w 6 + s₆ * w 8 + s₇)))
        (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R)) =
        eval w (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)
          (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
            (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
              C s₇))) (constPoly R))) := by
      rw [eval_rename, eval_rename, eval_aeval_update]
      refine congrArg (fun f ↦ MvPolynomial.eval f (constPoly R)) ?_
      funext i
      fin_cases i <;> simp [update]
    rw [map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, hN] at h0
    simp only [map_add, map_sub, map_mul, map_zero, eval_C, eval_X] at h0 ⊢
    simp only [update, show (0 : Fin 16) ≠ 5 by decide, show (1 : Fin 16) ≠ 5 by decide,
      show (2 : Fin 16) ≠ 5 by decide, show (3 : Fin 16) ≠ 5 by decide,
      show (4 : Fin 16) ≠ 5 by decide, show (6 : Fin 16) ≠ 5 by decide,
      show (7 : Fin 16) ≠ 5 by decide, show (8 : Fin 16) ≠ 5 by decide,
      show (9 : Fin 16) ≠ 5 by decide, dite_false, dite_true] at h0
    linear_combination -h0
  have hq₄ : q₄ = 0 := by
    have hp := MvPolynomial.funext key
    rcases mul_eq_zero.mp hp with h | h
    · exact C_eq_zero.mp h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 7 then 1 else 0) 0 (by simpa using h5) h'
      · exact hNa (rename_injective _
          (by decide : Injective (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16))
          (by rw [h', map_zero]))
  have hG : C q₀ * (X 3 - X 4) + C q₁ * (X 6 - X 7) + C q₂ * (X 8 - X 9) =
      (0 : MvPolynomial (Fin 16) K) := by
    simp only [hq₄, C_0, zero_mul, sub_zero, add_zero] at hE
    rcases mul_eq_zero.mp hE with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp) h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp) h'
    · exact h
  have e6 : eval (fun i ↦ if i = 6 then 1 else 0)
      (C q₀ * (X 3 - X 4) + C q₁ * (X 6 - X 7) + C q₂ * (X 8 - X 9) :
        MvPolynomial (Fin 16) K) = 0 := by rw [hG, map_zero]
  simp at e6
  exact ⟨e6, hq₄⟩

/-- A coefficient of a variable that does not occur vanishes. -/
private theorem tc_coeff_single_of_notMem {p : MvPolynomial (Fin 8) K} {j : Fin 8}
    (hj : j ∉ p.vars) : p.coeff (Finsupp.single j 1) = 0 := by
  by_contra h
  exact hj ((mem_vars_iff_mem_support j).mpr ⟨Finsupp.single j 1, mem_support_iff.mpr h, by simp⟩)

/-- **`D₅` is constant** after Steps 1 and 2: `bsDiff 5 (constPoly R) = C c₅`. Not a
classification of `U₀`. -/
theorem typeC_D₅_eq_C [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0) (h6 : s₆ ≠ 0)
    (hb5 : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 5 (constPoly R)))
    (hc5 : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R))) :
    bsDiff 5 (constPoly R) = C ((bsDiff 5 (constPoly R)).coeff 0) := by
  obtain ⟨q2, q6, q0, q3⟩ := typeC_coeff₁ hirr hR hd hs h5 hb5
  obtain ⟨q1, q4⟩ := typeC_coeff₂ hirr hR hd hs h5 h6 hc5
  have q5 := tc_coeff_single_of_notMem (self_notMem_vars_bsDiff 5 (constPoly R))
  have q7 := tc_coeff_single_of_notMem (tc_seven_nm R 5)
  conv_lhs => rw [bsDiff_constPoly_linear hR hd 5]
  simp [Fin.sum_univ_eight, q0, q1, q2, q3, q4, q5, q6, q7]

/-! ### Step 3: `D₄ = C (c₅ / s₅)` (pole at `124`) -/

/-- **The cleared polynomial of Step 3** (`p = q⁴`, `λ = c₅ / s₅`):
`A_c A_d (C (c₄ - λ) + p₀ X₄ + p₁ X₇ + p₂ X₉ + p₃ X₁₀) - p₅ A_d N_c - p₆ A_c N_d`, i.e.
`hsub (hsub G₃ 14 N_c A_c) 15 N_d A_d` written out. Not a classification of `U₀`. -/
def typeCClear₃ (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₃ s₅ s₆ s₇ : K) :
    MvPolynomial (Fin 16) K :=
  (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₅ * X 7 + C s₆ * X 10 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
        C s₇) *
      (C ((bsDiff 4 (constPoly R)).coeff 0 - (bsDiff 5 (constPoly R)).coeff 0 / s₅) +
        C ((bsDiff 4 (constPoly R)).coeff (Finsupp.single 0 1)) * X 4 +
        C ((bsDiff 4 (constPoly R)).coeff (Finsupp.single 1 1)) * X 7 +
        C ((bsDiff 4 (constPoly R)).coeff (Finsupp.single 2 1)) * X 9 +
        C ((bsDiff 4 (constPoly R)).coeff (Finsupp.single 3 1)) * X 10) -
    C ((bsDiff 4 (constPoly R)).coeff (Finsupp.single 5 1)) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
        C s₇) * rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R) -
    C ((bsDiff 4 (constPoly R)).coeff (Finsupp.single 6 1)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₅ * X 7 + C s₆ * X 10 +
        C s₇) * rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R)

/-- **Evaluation of `typeCClear₃`**: where `A_c A_d ≠ 0` it is `A_c A_d (D₄(U₄) - c₅ / s₅)` at
the packet `v = ⟨w₀, …, w₁₀⟩`. -/
theorem eval_typeCClear₃ (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₆ * w 10 + s₇) *
      (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 8 + s₅ * w 9 + s₆ * w 10 + s₇) ≠ 0) :
    eval w (typeCClear₃ R s₀ s₁ s₂ s₃ s₅ s₆ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₆ * w 10 + s₇) *
        (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 8 + s₅ * w 9 + s₆ * w 10 + s₇) *
        (eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ :
            Initial K).upperFace (evalP R) 3) 7 0) (bsDiff 4 (constPoly R)) -
          (bsDiff 5 (constPoly R)).coeff 0 / s₅) := by
  have hc := left_ne_zero_of_mul hA
  have hdd := right_ne_zero_of_mul hA
  have e134 := tc_x₁₃₄ (R := R) hs w
  have e234 := tc_x₂₃₄ (R := R) hs w
  have p4 := tc_coeff_single_of_notMem (self_notMem_vars_bsDiff 4 (constPoly R))
  have p7 := tc_coeff_single_of_notMem (tc_seven_nm R 4)
  rw [tc_eval_D hR hd]
  simp only [Fin.sum_univ_eight, Initial.upperFace, Initial.faceUpper₄,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, face]
  simp only [typeCClear₃, map_add, map_sub, map_mul, eval_C, eval_X, e134, e234]
  simp [update, p4, p7]
  field_simp
  ring

/-- **`typeCClear₃` vanishes** under `D₅ = C c₅` and the pole identity (b4) (infinite field,
`R` irreducible, `s₅ ≠ 0`): density as in Step 1. Not a classification of `U₀`. -/
theorem typeCClear₃_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0)
    (hD5 : bsDiff 5 (constPoly R) = C ((bsDiff 5 (constPoly R)).coeff 0))
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        s₅ * eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 4 (constPoly R))) :
    typeCClear₃ R s₀ s₁ s₂ s₃ s₅ s₆ s₇ = 0 := by
  have hNb := tc_N4_ne hirr hR hs
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₃ * (X 3 - X 4) + C s₅ * (X 6 - X 7) + C s₆ * (X 8 - X 9)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₅ * X 7 + C s₆ * X 10 +
        C s₇) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
        C s₇) *
      rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
            C s₇))) (constPoly R)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) fun w hw ↦ ?_
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simpa using h5)
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simp)
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp)
  · exact fun h0 ↦ hNb (rename_injective _
      (by decide : Injective (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16))
      (by rw [h0, map_zero]))
  simp only [map_mul] at hw
  have hb := right_ne_zero_of_mul hw
  have hdd := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  simp only [map_add, map_mul, map_sub, eval_C, eval_X] at ha hc hdd
  rw [eval_rename, eval_aeval_update, eval_constPoly] at hb
  set π := -(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + s₅ * w 7 + s₆ * w 9 + s₇) with hπ
  have hfree : (5 : Fin 16) ∉ (typeCClear₃ R s₀ s₁ s₂ s₃ s₅ s₆ s₇).vars := by
    unfold typeCClear₃; tc_nm
  rw [← eval_update_of_notMem_vars hfree w π,
    eval_typeCClear₃ hR hd hs _ (by simpa [update] using mul_ne_zero hc hdd)]
  refine mul_eq_zero_of_right _ ?_
  have key := hP ⟨update w 5 π 0, update w 5 π 1, update w 5 π 2, update w 5 π 3,
    update w 5 π 4, update w 5 π 5, update w 5 π 6, update w 5 π 7, update w 5 π 8,
    update w 5 π 9, update w 5 π 10⟩ ?_ ?_ ?_
  · rw [hD5, eval_C] at key
    rw [key]
    field_simp
    ring
  · rw [tc_slope hs]
    simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, update, hπ]
    ring
  · convert hb using 2
    funext i
    fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, update, hπ]
  · intro ℓ hℓ
    rw [tc_slope hs]
    fin_cases ℓ
    · simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, update, hπ]
      convert ha using 1
      ring_nf
    · exact absurd rfl hℓ
    · simpa [Initial.lowerFace, Initial.faceLower₁₃₄, face, update] using hc
    · simpa [Initial.lowerFace, Initial.faceLower₂₃₄, face, update] using hdd

/-- **Step 3 of type C**: under the hypotheses of `typeCClear₃_eq_zero`,
`D₄ = C (c₅ / s₅)`. Route: on `A_d = 0` (`w₈ ↦ …`) the identity reads `p₆ A_c N_d⁰ = 0`, on
`A_c = 0` (`w₆ ↦ …`) it reads `p₅ A_d N_c⁰ = 0`; then `G₃⁰ = 0`. Not a classification of
`U₀`. -/
theorem typeC_coeff₃ [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0)
    (hD5 : bsDiff 5 (constPoly R) = C ((bsDiff 5 (constPoly R)).coeff 0))
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        s₅ * eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 4 (constPoly R))) :
    bsDiff 4 (constPoly R) = C ((bsDiff 5 (constPoly R)).coeff 0 / s₅) := by
  have hE := typeCClear₃_eq_zero hirr hR hd hs h5 hD5 hP
  have hN := tc_N4_ne hirr hR hs
  have p4 := tc_coeff_single_of_notMem (self_notMem_vars_bsDiff 4 (constPoly R))
  have p7 := tc_coeff_single_of_notMem (tc_seven_nm R 4)
  have hlin := bsDiff_constPoly_linear hR hd 4
  rw [typeCClear₃] at hE
  set c := (bsDiff 4 (constPoly R)).coeff 0 - (bsDiff 5 (constPoly R)).coeff 0 / s₅ with hc
  set p₀ := (bsDiff 4 (constPoly R)).coeff (Finsupp.single 0 1)
  set p₁ := (bsDiff 4 (constPoly R)).coeff (Finsupp.single 1 1)
  set p₂ := (bsDiff 4 (constPoly R)).coeff (Finsupp.single 2 1)
  set p₃ := (bsDiff 4 (constPoly R)).coeff (Finsupp.single 3 1)
  set p₅ := (bsDiff 4 (constPoly R)).coeff (Finsupp.single 5 1)
  set p₆ := (bsDiff 4 (constPoly R)).coeff (Finsupp.single 6 1)
  have key6 : ∀ w : Fin 16 → K, eval w (C p₆ *
      ((C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₅ * X 7 + C s₆ * X 10 +
        C s₇) *
      rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
            C s₇))) (constPoly R)))) = eval w 0 := by
    intro w
    have h0 := congrArg (MvPolynomial.eval (update w 8
      (-(s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + s₅ * w 9 + s₆ * w 10 + s₇)))) hE
    have hNd : eval (update w 8
        (-(s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + s₅ * w 9 + s₆ * w 10 + s₇)))
        (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R)) =
        eval w (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16)
          (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
            (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
              C s₇))) (constPoly R))) := by
      rw [eval_rename, eval_rename, eval_aeval_update]
      refine congrArg (fun f ↦ MvPolynomial.eval f (constPoly R)) ?_
      funext i
      fin_cases i <;> simp [update]
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, hNd] at h0
    simp only [map_add, map_mul, map_zero, eval_C, eval_X] at h0 ⊢
    simp only [update, show (0 : Fin 16) ≠ 8 by decide, show (1 : Fin 16) ≠ 8 by decide,
      show (2 : Fin 16) ≠ 8 by decide, show (3 : Fin 16) ≠ 8 by decide,
      show (4 : Fin 16) ≠ 8 by decide, show (6 : Fin 16) ≠ 8 by decide,
      show (7 : Fin 16) ≠ 8 by decide, show (9 : Fin 16) ≠ 8 by decide,
      show (10 : Fin 16) ≠ 8 by decide, dite_false, dite_true] at h0
    linear_combination -h0
  have key5 : ∀ w : Fin 16 → K, eval w (C p₅ *
      ((C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
        C s₇) *
      rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
            C s₇))) (constPoly R)))) = eval w 0 := by
    intro w
    have h0 := congrArg (MvPolynomial.eval (update w 6
      (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + s₅ * w 7 + s₆ * w 10 + s₇)))) hE
    have hNc : eval (update w 6
        (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + s₅ * w 7 + s₆ * w 10 + s₇)))
        (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R)) =
        eval w (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16)
          (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
            (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
              C s₇))) (constPoly R))) := by
      rw [eval_rename, eval_rename, eval_aeval_update]
      refine congrArg (fun f ↦ MvPolynomial.eval f (constPoly R)) ?_
      funext i
      fin_cases i <;> simp [update]
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, hNc] at h0
    simp only [map_add, map_mul, map_zero, eval_C, eval_X] at h0 ⊢
    simp only [update, show (0 : Fin 16) ≠ 6 by decide, show (1 : Fin 16) ≠ 6 by decide,
      show (2 : Fin 16) ≠ 6 by decide, show (3 : Fin 16) ≠ 6 by decide,
      show (4 : Fin 16) ≠ 6 by decide, show (7 : Fin 16) ≠ 6 by decide,
      show (8 : Fin 16) ≠ 6 by decide, show (9 : Fin 16) ≠ 6 by decide,
      show (10 : Fin 16) ≠ 6 by decide, dite_false, dite_true] at h0
    linear_combination -h0
  have hp₆ : p₆ = 0 := by
    have hp := MvPolynomial.funext key6
    rcases mul_eq_zero.mp hp with h | h
    · exact C_eq_zero.mp h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simp) h'
      · exact hN (rename_injective _
          (by decide : Injective (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16))
          (by rw [h', map_zero]))
  have hp₅ : p₅ = 0 := by
    have hp := MvPolynomial.funext key5
    rcases mul_eq_zero.mp hp with h | h
    · exact C_eq_zero.mp h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp) h'
      · exact hN (rename_injective _
          (by decide : Injective (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16))
          (by rw [h', map_zero]))
  have hG : C c + C p₀ * X 4 + C p₁ * X 7 + C p₂ * X 9 + C p₃ * X 10 =
      (0 : MvPolynomial (Fin 16) K) := by
    simp only [hp₅, hp₆, C_0, zero_mul, sub_zero] at hE
    rcases mul_eq_zero.mp hE with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simp) h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp) h'
    · exact h
  have e : ∀ x : Fin 16 → K, eval x
      (C c + C p₀ * X 4 + C p₁ * X 7 + C p₂ * X 9 + C p₃ * X 10 :
        MvPolynomial (Fin 16) K) = 0 := fun x ↦ by rw [hG, map_zero]
  have e0 := e 0
  have e4 := e (fun i ↦ if i = 4 then 1 else 0)
  have e7 := e (fun i ↦ if i = 7 then 1 else 0)
  have e9 := e (fun i ↦ if i = 9 then 1 else 0)
  have e10 := e (fun i ↦ if i = 10 then 1 else 0)
  simp only [map_add, map_mul, eval_C, eval_X] at e0 e4 e7 e9 e10
  simp at e0 e4 e7 e9 e10
  rw [e0] at e4 e7 e9 e10
  simp only [zero_add] at e4 e7 e9 e10
  have hc4 : (bsDiff 4 (constPoly R)).coeff 0 = (bsDiff 5 (constPoly R)).coeff 0 / s₅ := by
    rw [← sub_eq_zero]; exact e0
  have r0 : (bsDiff 4 (constPoly R)).coeff (Finsupp.single 0 1) = 0 := e4
  have r1 : (bsDiff 4 (constPoly R)).coeff (Finsupp.single 1 1) = 0 := e7
  have r2 : (bsDiff 4 (constPoly R)).coeff (Finsupp.single 2 1) = 0 := e9
  have r3 : (bsDiff 4 (constPoly R)).coeff (Finsupp.single 3 1) = 0 := e10
  have r5 : (bsDiff 4 (constPoly R)).coeff (Finsupp.single 5 1) = 0 := hp₅
  have r6 : (bsDiff 4 (constPoly R)).coeff (Finsupp.single 6 1) = 0 := hp₆
  rw [hlin]
  simp [Fin.sum_univ_eight, ← hc4, p4, p7, r0, r1, r2, r3, r5, r6]

/-! ### Step 4: `D₆ = C (s₆ λ)` (pole at `134`) -/

/-- **The cleared polynomial of Step 4** (`r = q⁶`, `λ = c₅ / s₅`):
`A_a A_b (C (c₆ - s₆ λ) + r₀ X₁ + r₁ X₅ + r₂ X₆ + r₃ X₇) - r₄ A_b N_a - r₅ A_a N_b`, i.e.
`hsub (hsub G₄ 12 N_a A_a) 13 N_b A_b` written out. Not a classification of `U₀`. -/
def typeCClear₄ (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₃ s₅ s₆ s₇ : K) :
    MvPolynomial (Fin 16) K :=
  (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₅ * X 6 + C s₆ * X 8 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 5 + C s₅ * X 7 + C s₆ * X 9 +
        C s₇) *
      (C ((bsDiff 6 (constPoly R)).coeff 0 - s₆ * ((bsDiff 5 (constPoly R)).coeff 0 / s₅)) +
        C ((bsDiff 6 (constPoly R)).coeff (Finsupp.single 0 1)) * X 1 +
        C ((bsDiff 6 (constPoly R)).coeff (Finsupp.single 1 1)) * X 5 +
        C ((bsDiff 6 (constPoly R)).coeff (Finsupp.single 2 1)) * X 6 +
        C ((bsDiff 6 (constPoly R)).coeff (Finsupp.single 3 1)) * X 7) -
    C ((bsDiff 6 (constPoly R)).coeff (Finsupp.single 4 1)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 5 + C s₅ * X 7 + C s₆ * X 9 +
        C s₇) * rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R) -
    C ((bsDiff 6 (constPoly R)).coeff (Finsupp.single 5 1)) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₅ * X 6 + C s₆ * X 8 +
        C s₇) * rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R)

/-- **Evaluation of `typeCClear₄`**: where `A_a A_b ≠ 0` it is
`A_a A_b (D₆(U₁) - s₆ c₅ / s₅)` at the packet `v = ⟨w₀, …, w₁₀⟩`. -/
theorem eval_typeCClear₄ (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + w 5 + s₅ * w 6 + s₆ * w 8 + s₇) *
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 5 + s₅ * w 7 + s₆ * w 9 + s₇) ≠ 0) :
    eval w (typeCClear₄ R s₀ s₁ s₂ s₃ s₅ s₆ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + w 5 + s₅ * w 6 + s₆ * w 8 + s₇) *
        (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 5 + s₅ * w 7 + s₆ * w 9 + s₇) *
        (eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩ :
            Initial K).upperFace (evalP R) 0) 7 0) (bsDiff 6 (constPoly R)) -
          s₆ * ((bsDiff 5 (constPoly R)).coeff 0 / s₅)) := by
  have ha := left_ne_zero_of_mul hA
  have hb := right_ne_zero_of_mul hA
  have e123 := tc_x₁₂₃ (R := R) hs w
  have e124 := tc_x₁₂₄ (R := R) hs w
  have r6 := tc_coeff_single_of_notMem (self_notMem_vars_bsDiff 6 (constPoly R))
  have r7 := tc_coeff_single_of_notMem (tc_seven_nm R 6)
  rw [tc_eval_D hR hd]
  simp only [Fin.sum_univ_eight, Initial.upperFace, Initial.faceUpper₁,
    Matrix.cons_val_zero, face]
  simp only [typeCClear₄, map_add, map_sub, map_mul, eval_C, eval_X, e123, e124]
  simp [update, r6, r7]
  field_simp
  ring

/-- **`typeCClear₄` vanishes** under `D₅ = C c₅` and the pole identity (c6) (infinite field,
`R` irreducible, `s₅, s₆ ≠ 0`): density as in Step 2. Not a classification of `U₀`. -/
theorem typeCClear₄_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0) (h6 : s₆ ≠ 0)
    (hD5 : bsDiff 5 (constPoly R) = C ((bsDiff 5 (constPoly R)).coeff 0))
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      s₅ * eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 6 (constPoly R)) =
        s₆ * eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R))) :
    typeCClear₄ R s₀ s₁ s₂ s₃ s₅ s₆ s₇ = 0 := by
  have hNc := tc_N6_ne hirr hR hs h6
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₅ * X 6 + C s₆ * X 8 +
        C s₇) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 5 + C s₅ * X 7 + C s₆ * X 9 +
        C s₇) *
      (C s₁ * (X 2 - X 1) + (X 8 - X 6) + C s₅ * (X 9 - X 7)) *
      rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6
          (-(C s₆⁻¹ * (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
            C s₇)))) (constPoly R)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) fun w hw ↦ ?_
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp)
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp)
  · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp)
  · exact fun h0 ↦ hNc (rename_injective _
      (by decide : Injective (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16))
      (by rw [h0, map_zero]))
  simp only [map_mul] at hw
  have hc := right_ne_zero_of_mul hw
  have hd' := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  simp only [map_add, map_mul, map_sub, eval_C, eval_X] at ha hb hd'
  rw [eval_rename, eval_aeval_update, eval_constPoly] at hc
  set π := -(s₆⁻¹ * (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₇)) with hπ
  have hπ' : s₆ * π = -(s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 6 + s₅ * w 7 + s₇) := by
    rw [hπ]; field_simp
  have hfree : (10 : Fin 16) ∉ (typeCClear₄ R s₀ s₁ s₂ s₃ s₅ s₆ s₇).vars := by
    unfold typeCClear₄; tc_nm
  rw [← eval_update_of_notMem_vars hfree w π,
    eval_typeCClear₄ hR hd hs _ (by simpa [update] using mul_ne_zero ha hb)]
  refine mul_eq_zero_of_right _ ?_
  have key := hP ⟨update w 10 π 0, update w 10 π 1, update w 10 π 2, update w 10 π 3,
    update w 10 π 4, update w 10 π 5, update w 10 π 6, update w 10 π 7, update w 10 π 8,
    update w 10 π 9, update w 10 π 10⟩ ?_ ?_ ?_
  · rw [hD5, eval_C] at key
    field_simp
    linear_combination key
  · rw [tc_slope hs]
    simp [Initial.lowerFace, Initial.faceLower₁₃₄, face, update]
    linear_combination hπ'
  · convert hc using 2
    funext i
    fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₁₃₄, face, update, hπ]
  · intro ℓ hℓ
    rw [tc_slope hs]
    fin_cases ℓ
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₃, face, update] using ha
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₄, face, update] using hb
    · exact absurd rfl hℓ
    · simp [Initial.lowerFace, Initial.faceLower₂₃₄, face, update]
      intro h0
      apply hd'
      linear_combination h0 - hπ'

/-- **Step 4 of type C**: under the hypotheses of `typeCClear₄_eq_zero`,
`D₆ = C (s₆ (c₅ / s₅))`. Route: on `A_a = 0` (`w₅ ↦ …`) the identity reads
`r₄ (s₃ (w₄ - w₃) + s₅ (w₇ - w₆) + s₆ (w₉ - w₈)) N_a⁰ = 0`; then
`A_b G₄⁰ = r₅ N_b` and on `A_b = 0` `r₅ N_b⁰ = 0`; then `G₄⁰ = 0`. Not a classification
of `U₀`. -/
theorem typeC_coeff₄ [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0) (h6 : s₆ ≠ 0)
    (hD5 : bsDiff 5 (constPoly R) = C ((bsDiff 5 (constPoly R)).coeff 0))
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      s₅ * eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 6 (constPoly R)) =
        s₆ * eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R))) :
    bsDiff 6 (constPoly R) = C (s₆ * ((bsDiff 5 (constPoly R)).coeff 0 / s₅)) := by
  have hE := typeCClear₄_eq_zero hirr hR hd hs h5 h6 hD5 hP
  have hN := tc_N4_ne hirr hR hs
  have p6 := tc_coeff_single_of_notMem (self_notMem_vars_bsDiff 6 (constPoly R))
  have p7 := tc_coeff_single_of_notMem (tc_seven_nm R 6)
  have hlin := bsDiff_constPoly_linear hR hd 6
  rw [typeCClear₄] at hE
  set c := (bsDiff 6 (constPoly R)).coeff 0 - s₆ * ((bsDiff 5 (constPoly R)).coeff 0 / s₅)
    with hc
  set r₀ := (bsDiff 6 (constPoly R)).coeff (Finsupp.single 0 1)
  set r₁ := (bsDiff 6 (constPoly R)).coeff (Finsupp.single 1 1)
  set r₂ := (bsDiff 6 (constPoly R)).coeff (Finsupp.single 2 1)
  set r₃ := (bsDiff 6 (constPoly R)).coeff (Finsupp.single 3 1)
  set r₄ := (bsDiff 6 (constPoly R)).coeff (Finsupp.single 4 1)
  set r₅ := (bsDiff 6 (constPoly R)).coeff (Finsupp.single 5 1)
  have key4 : ∀ w : Fin 16 → K, eval w (C r₄ *
      ((C s₃ * (X 4 - X 3) + C s₅ * (X 7 - X 6) + C s₆ * (X 9 - X 8)) *
      rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
            C s₇))) (constPoly R)))) = eval w 0 := by
    intro w
    have h0 := congrArg (MvPolynomial.eval (update w 5
      (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₅ * w 6 + s₆ * w 8 + s₇)))) hE
    have hNa : eval (update w 5
        (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₅ * w 6 + s₆ * w 8 + s₇)))
        (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16) (constPoly R)) =
        eval w (rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)
          (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
            (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
              C s₇))) (constPoly R))) := by
      rw [eval_rename, eval_rename, eval_aeval_update]
      refine congrArg (fun f ↦ MvPolynomial.eval f (constPoly R)) ?_
      funext i
      fin_cases i <;> simp [update]
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, hNa] at h0
    simp only [map_add, map_mul, map_zero, eval_C, eval_X] at h0 ⊢
    simp only [map_sub, eval_X] at h0 ⊢
    simp only [update, show (0 : Fin 16) ≠ 5 by decide, show (1 : Fin 16) ≠ 5 by decide,
      show (2 : Fin 16) ≠ 5 by decide, show (3 : Fin 16) ≠ 5 by decide,
      show (4 : Fin 16) ≠ 5 by decide, show (6 : Fin 16) ≠ 5 by decide,
      show (7 : Fin 16) ≠ 5 by decide, show (8 : Fin 16) ≠ 5 by decide,
      show (9 : Fin 16) ≠ 5 by decide, dite_false, dite_true] at h0
    linear_combination -h0
  have hr₄ : r₄ = 0 := by
    have hp := MvPolynomial.funext key4
    rcases mul_eq_zero.mp hp with h | h
    · exact C_eq_zero.mp h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact tc_ne_zero_of_eval (fun i ↦ if i = 7 then 1 else 0) 0 (by simpa using h5) h'
      · exact hN (rename_injective _
          (by decide : Injective (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16))
          (by rw [h', map_zero]))
  have hE' : (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 5 + C s₅ * X 7 +
        C s₆ * X 9 + C s₇) *
      (C c + C r₀ * X 1 + C r₁ * X 5 + C r₂ * X 6 + C r₃ * X 7) -
      C r₅ * rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R) =
        (0 : MvPolynomial (Fin 16) K) := by
    simp only [hr₄, C_0, zero_mul, sub_zero] at hE
    have : (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₅ * X 6 + C s₆ * X 8 +
        C s₇) * ((C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 5 + C s₅ * X 7 +
        C s₆ * X 9 + C s₇) *
      (C c + C r₀ * X 1 + C r₁ * X 5 + C r₂ * X 6 + C r₃ * X 7) -
      C r₅ * rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R)) = 0 := by
      linear_combination hE
    exact (mul_eq_zero.mp this).resolve_left
      (tc_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp))
  have key5 : ∀ w : Fin 16 → K, eval w (C r₅ *
      rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
            C s₇))) (constPoly R))) = eval w 0 := by
    intro w
    have h0 := congrArg (MvPolynomial.eval (update w 5
      (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + s₅ * w 7 + s₆ * w 9 + s₇)))) hE'
    have hNb : eval (update w 5
        (-(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + s₅ * w 7 + s₆ * w 9 + s₇)))
        (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R)) =
        eval w (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16)
          (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
            (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
              C s₇))) (constPoly R))) := by
      rw [eval_rename, eval_rename, eval_aeval_update]
      refine congrArg (fun f ↦ MvPolynomial.eval f (constPoly R)) ?_
      funext i
      fin_cases i <;> simp [update]
    rw [map_sub, map_mul, map_mul, hNb] at h0
    simp only [map_add, map_mul, map_zero, eval_C, eval_X] at h0 ⊢
    simp only [update, show (0 : Fin 16) ≠ 5 by decide, show (1 : Fin 16) ≠ 5 by decide,
      show (2 : Fin 16) ≠ 5 by decide, show (4 : Fin 16) ≠ 5 by decide,
      show (6 : Fin 16) ≠ 5 by decide, show (7 : Fin 16) ≠ 5 by decide,
      show (9 : Fin 16) ≠ 5 by decide, dite_false, dite_true] at h0
    linear_combination -h0
  have hr₅ : r₅ = 0 := by
    have hp := MvPolynomial.funext key5
    rcases mul_eq_zero.mp hp with h | h
    · exact C_eq_zero.mp h
    · exact absurd (rename_injective _
          (by decide : Injective (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16))
          (by rw [h, map_zero])) hN
  have hG : C c + C r₀ * X 1 + C r₁ * X 5 + C r₂ * X 6 + C r₃ * X 7 =
      (0 : MvPolynomial (Fin 16) K) := by
    simp only [hr₅, C_0, zero_mul, sub_zero] at hE'
    exact (mul_eq_zero.mp hE').resolve_left
      (tc_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp))
  have e : ∀ x : Fin 16 → K, eval x
      (C c + C r₀ * X 1 + C r₁ * X 5 + C r₂ * X 6 + C r₃ * X 7 :
        MvPolynomial (Fin 16) K) = 0 := fun x ↦ by rw [hG, map_zero]
  have e0 := e 0
  have e1 := e (fun i ↦ if i = 1 then 1 else 0)
  have e5 := e (fun i ↦ if i = 5 then 1 else 0)
  have e6 := e (fun i ↦ if i = 6 then 1 else 0)
  have e7 := e (fun i ↦ if i = 7 then 1 else 0)
  simp only [map_add, map_mul, eval_C, eval_X] at e0 e1 e5 e6 e7
  simp at e0 e1 e5 e6 e7
  rw [e0] at e1 e5 e6 e7
  simp only [zero_add] at e1 e5 e6 e7
  have hc6 : (bsDiff 6 (constPoly R)).coeff 0 =
      s₆ * ((bsDiff 5 (constPoly R)).coeff 0 / s₅) := by
    rw [← sub_eq_zero]; exact e0
  have t0 : (bsDiff 6 (constPoly R)).coeff (Finsupp.single 0 1) = 0 := e1
  have t1 : (bsDiff 6 (constPoly R)).coeff (Finsupp.single 1 1) = 0 := e5
  have t2 : (bsDiff 6 (constPoly R)).coeff (Finsupp.single 2 1) = 0 := e6
  have t3 : (bsDiff 6 (constPoly R)).coeff (Finsupp.single 3 1) = 0 := e7
  have t4 : (bsDiff 6 (constPoly R)).coeff (Finsupp.single 4 1) = 0 := hr₄
  have t5 : (bsDiff 6 (constPoly R)).coeff (Finsupp.single 5 1) = 0 := hr₅
  rw [hlin]
  simp [Fin.sum_univ_eight, ← hc6, p6, p7, t0, t1, t2, t3, t4, t5]

/-! ### Step 5 and assembly -/

/-- If `D_t = C (a μ)` and the slope has `X_t`-difference `a`, then `B - μ S` does not depend on
slot `t`. -/
private theorem tc_inv (hR : PolyMA R) {t : Fin 8} {a μ : K}
    (hDt : bsDiff t (constPoly R) = C (a * μ))
    (hSt : ∀ x : Fin 8 → K,
      eval (update x t 1) (slopePoly R) - eval (update x t 0) (slopePoly R) = a)
    (x : Fin 8 → K) (y : K) :
    eval (update x t y) (constPoly R - C μ * slopePoly R) =
      eval x (constPoly R - C μ * slopePoly R) := by
  have hA : AffIn t (constPoly R - C μ * slopePoly R) :=
    (affIn_of_polyMA (polyMA_constPoly hR) t).sub
      ((affIn_of_polyMA (polyMA_slopePoly hR) t).mul_left (tc_nm_C μ))
  have hdiff : ∀ z : Fin 8 → K, eval (update z t 1) (constPoly R - C μ * slopePoly R) -
      eval (update z t 0) (constPoly R - C μ * slopePoly R) = 0 := fun z ↦ by
    have hB := eval_bsDiff z t (constPoly R)
    rw [hDt, eval_C] at hB
    have hS := hSt z
    simp only [map_sub, map_mul, eval_C]
    linear_combination -hB - μ * hS
  rw [hA.eval_update x y]
  conv_rhs => rw [← update_eq_self t x, hA.eval_update x (x t)]
  have h1 := hdiff x
  linear_combination y * h1 - x t * h1

/-- A unit has equal values at any two points. -/
private theorem tc_eval_eq_of_isUnit {σ : Type*} {p : MvPolynomial σ K} (hu : IsUnit p)
    (f g : σ → K) : eval f p = eval g p := by
  obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  simp

/-- **Type C is impossible, from the five pole identities**: for `R` irreducible, multi-affine,
of total degree `≤ 2`, with slope
`s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + X₄ + s₅ X₅ + s₆ X₆ + s₇`, `s₅, s₆ ≠ 0`, over an infinite field,
the identities (b5), (c5), (b4), (c6), (a) of `typeC_pole_*` cannot all hold. Route: Steps 1–4
give `D₄ = λ`, `D₅ = s₅ λ`, `D₆ = s₆ λ`; then `E = B - λ S` depends only on `X₀, …, X₃`, and
(a) with density forces `E = 0`, so `R = S (X₇ + λ)`. Not a classification of `U₀`, N2 or O2;
not a BHCC result. -/
theorem typeC_false_of_poles [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0) (h6 : s₆ ≠ 0)
    (hb5 : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 5 (constPoly R)))
    (hc5 : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)) =
        eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 5 (constPoly R)))
    (hb4 : ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) =
        s₅ * eval (update (v.upperFace (evalP R) 3) 7 0) (bsDiff 4 (constPoly R)))
    (hc6 : ∀ v : Initial K, slope (evalP R) (v.lowerFace 2) = 0 →
      evalP R (update (v.lowerFace 2) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 2 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      s₅ * eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 6 (constPoly R)) =
        s₆ * eval (update (v.upperFace (evalP R) 2) 7 0) (bsDiff 5 (constPoly R)))
    (ha : ∀ v : Initial K, slope (evalP R) (v.lowerFace 0) = 0 →
      evalP R (update (v.lowerFace 0) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 0 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 4 (constPoly R)) *
          slope (evalP R) (v.upperFace (evalP R) 3) =
        evalP R (update (v.upperFace (evalP R) 3) 7 0)) : False := by
  have hD5 := typeC_D₅_eq_C hirr hR hd hs h5 h6 hb5 hc5
  have hD4 := typeC_coeff₃ hirr hR hd hs h5 hD5 hb4
  have hD6 := typeC_coeff₄ hirr hR hd hs h5 h6 hD5 hc6
  set μ := (bsDiff 5 (constPoly R)).coeff 0 / s₅ with hμ
  have hD5' : bsDiff 5 (constPoly R) = C (s₅ * μ) := by
    rw [hD5, hμ, mul_div_cancel₀ _ h5]
  have hSt : ∀ (t : Fin 8) (x : Fin 8 → K),
      eval (update x t 1) (slopePoly R) - eval (update x t 0) (slopePoly R) =
        ![s₀, s₁, s₂, s₃, 1, s₅, s₆, 0] t := by
    intro t x
    rw [hs]
    fin_cases t <;> simp
  have i4 := tc_inv hR (t := 4) (a := 1) (μ := μ) (by rw [one_mul]; exact hD4) (hSt 4)
  have i5 := tc_inv hR (t := 5) (a := s₅) (μ := μ) hD5' (hSt 5)
  have i6 := tc_inv hR (t := 6) (a := s₆) (μ := μ) hD6 (hSt 6)
  have n7 : (7 : Fin 8) ∉ (constPoly R - C μ * slopePoly R).vars := by
    refine tc_nm_sub (fun h ↦ ?_) (tc_nm_mul (tc_nm_C μ) fun h ↦ ?_)
    · have := vars_constPoly_subset R h; simp at this
    · have := vars_slopePoly_subset R h; simp at this
  have hcong : ∀ f g : Fin 8 → K, f 0 = g 0 → f 1 = g 1 → f 2 = g 2 → f 3 = g 3 →
      eval f (constPoly R - C μ * slopePoly R) = eval g (constPoly R - C μ * slopePoly R) := by
    intro f g e0 e1 e2 e3
    rw [← eval_update_of_notMem_vars n7 f (g 7), ← i6 _ (g 6), ← i5 _ (g 5), ← i4 _ (g 4)]
    refine congrArg (fun F ↦ MvPolynomial.eval F (constPoly R - C μ * slopePoly R)) ?_
    funext i
    fin_cases i <;> simp [update, e0, e1, e2, e3]
  -- density: `E` renamed into the slots `x₄, x₁₄, x₂₄, x₃₄` vanishes on the pole locus of `123`
  have hNa := tc_N4_ne hirr hR hs
  have hP0 : rename (![4, 7, 9, 10, 12, 13, 14, 15] : Fin 8 → Fin 16)
      (constPoly R - C μ * slopePoly R) = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (C s₃ * (X 4 - X 3) + C s₅ * (X 7 - X 6) + C s₆ * (X 9 - X 8)) *
        (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 6 + C s₅ * X 7 + C s₆ * X 10 +
          C s₇) *
        (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 8 + C s₅ * X 9 + C s₆ * X 10 +
          C s₇) *
        rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)
          (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
            (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 + C s₆ * X 6 +
              C s₇))) (constPoly R)))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) fun w hw ↦ ?_
    · exact tc_ne_zero_of_eval (fun i ↦ if i = 7 then 1 else 0) 0 (by simpa using h5)
    · exact tc_ne_zero_of_eval (fun i ↦ if i = 6 then 1 else 0) 0 (by simp)
    · exact tc_ne_zero_of_eval (fun i ↦ if i = 8 then 1 else 0) 0 (by simp)
    · exact fun h0 ↦ hNa (rename_injective _
        (by decide : Injective (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16))
        (by rw [h0, map_zero]))
    simp only [map_mul] at hw
    have hna := right_ne_zero_of_mul hw
    have hdd := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have hc := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
    have hb := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
    simp only [map_add, map_mul, map_sub, eval_C, eval_X] at hb hc hdd
    rw [eval_rename, eval_aeval_update, eval_constPoly] at hna
    set π := -(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₅ * w 6 + s₆ * w 8 + s₇) with hπ
    have hfree : (5 : Fin 16) ∉ (rename (![4, 7, 9, 10, 12, 13, 14, 15] : Fin 8 → Fin 16)
        (constPoly R - C μ * slopePoly R)).vars :=
      notMem_vars_rename_of_forall_ne (by decide) _
    rw [← eval_update_of_notMem_vars hfree w π, eval_rename]
    have key := ha ⟨update w 5 π 0, update w 5 π 1, update w 5 π 2, update w 5 π 3,
      update w 5 π 4, update w 5 π 5, update w 5 π 6, update w 5 π 7, update w 5 π 8,
      update w 5 π 9, update w 5 π 10⟩ ?_ ?_ ?_
    · rw [hD4, eval_C] at key
      rw [hcong (update w 5 π ∘ ![4, 7, 9, 10, 12, 13, 14, 15]) ((⟨update w 5 π 0, update w 5 π 1, update w 5 π 2, update w 5 π 3,
        update w 5 π 4, update w 5 π 5, update w 5 π 6, update w 5 π 7, update w 5 π 8,
        update w 5 π 9, update w 5 π 10⟩ : Initial K).upperFace (evalP R) 3) rfl rfl rfl rfl]
      rw [map_sub, map_mul, eval_C, eval_constPoly, eval_slopePoly, ← key]
      ring
    · rw [tc_slope hs]
      simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, update, hπ]
      ring
    · convert hna using 2
      funext i
      fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, update, hπ]
    · intro ℓ hℓ
      rw [tc_slope hs]
      fin_cases ℓ
      · exact absurd rfl hℓ
      · simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, update, hπ]
        convert hb using 1
        ring_nf
      · simpa [Initial.lowerFace, Initial.faceLower₁₃₄, face, update] using hc
      · simpa [Initial.lowerFace, Initial.faceLower₂₃₄, face, update] using hdd
  have hE : constPoly R - C μ * slopePoly R = 0 := rename_injective _
    (by decide : Injective (![4, 7, 9, 10, 12, 13, 14, 15] : Fin 8 → Fin 16))
    (by rw [hP0, map_zero])
  have hRe : R = slopePoly R * (X 7 + C μ) := by
    conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR]
    linear_combination hE
  rcases hirr.isUnit_or_isUnit hRe with hu | hu
  · have := tc_eval_eq_of_isUnit hu (fun i ↦ if i = 4 then 1 else 0) 0
    rw [hs] at this
    simp at this
  · have := tc_eval_eq_of_isUnit hu (fun i ↦ if i = 7 then 1 else 0) 0
    simp at this

/-- **No generic agreement for slope type C**: for `R` irreducible, multi-affine, of total degree
`≤ 2`, over an infinite field, with
`slopePoly R = s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₄ X₄ + s₅ X₅ + s₆ X₆ + s₇` and
`s₄ s₅ s₆ ≠ 0`, generic agreement fails. Route: normalise by `s₄⁻¹` (as
`slopeFour_normalize`), then `typeC_false_of_poles` with the identities `typeC_pole_*`.
Not a classification of `U₀`, N2 or O2; not a BHCC result. -/
theorem typeC_false [Infinite K] {s₄ : K} (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₄ * X 4 +
      C s₅ * X 5 + C s₆ * X 6 + C s₇)
    (h456 : s₄ * s₅ * s₆ ≠ 0) (h : GenericAgree (evalP R)) : False := by
  have h4 : s₄ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h456)
  have h5 : s₅ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h456)
  have h6 : s₆ ≠ 0 := right_ne_zero_of_mul h456
  have hi : s₄⁻¹ ≠ 0 := inv_ne_zero h4
  have hs' : slopePoly (C s₄⁻¹ * R) = C (s₀ / s₄) * X 0 + C (s₁ / s₄) * X 1 +
      C (s₂ / s₄) * X 2 + C (s₃ / s₄) * X 3 + X 4 + C (s₅ / s₄) * X 5 + C (s₆ / s₄) * X 6 +
      C (s₇ / s₄) := by
    rw [slopePoly_C_mul, hs]
    simp only [div_eq_mul_inv, map_mul]
    have hc : C s₄⁻¹ * (C s₄ : MvPolynomial (Fin 8) K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h4, C_1]
    linear_combination (X 4 : MvPolynomial (Fin 8) K) * hc
  have hR' : PolyMA (C s₄⁻¹ * R) := by
    have e : ∀ v, (C s₄⁻¹ * R).degreeOf v = R.degreeOf v := fun v ↦
      degreeOf_C_mul v _ (mem_nonZeroDivisors_of_ne_zero hi)
    exact fun v ↦ e v ▸ hR v
  have hd' : (C s₄⁻¹ * R).totalDegree ≤ 2 := by
    by_cases hR0 : R = 0
    · rw [hR0, mul_zero, totalDegree_zero]; exact zero_le_two
    · rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hi) hR0, totalDegree_C, zero_add]
      exact hd
  have hirr' : Irreducible (C s₄⁻¹ * R) := (irreducible_isUnit_mul ((Ne.isUnit hi).map C)).mpr hirr
  have h' : GenericAgree (evalP (C s₄⁻¹ * R)) := by
    have e : evalP (C s₄⁻¹ * R) = fun f ↦ s₄⁻¹ * evalP R f := by
      funext f
      simp [evalP]
    rw [e, Symmetry.genericAgree_smul_iff hi]
    exact h
  have h5' : s₅ / s₄ ≠ 0 := div_ne_zero h5 h4
  have h6' : s₆ / s₄ ≠ 0 := div_ne_zero h6 h4
  exact typeC_false_of_poles hirr' hR' hd' hs' h5' h6'
    (typeC_pole_b5 hR' hs' h5' h') (typeC_pole_c5 hR' hs' h5' h')
    (typeC_pole_b4 hR' hs' h') (typeC_pole_c6 hR' hs' h') (typeC_pole_a hR' hs' h')

end

end IntegrableSystems.CubeType
