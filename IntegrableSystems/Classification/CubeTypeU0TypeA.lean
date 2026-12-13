module

public import IntegrableSystems.Classification.CubeTypePoleCross
public import IntegrableSystems.Classification.CubeTypeU0Slope46
public import IntegrableSystems.Classification.CubeTypeU0RawCase

/-!
# Slope reduction: type A (`s₄ = 0 ≠ s₅`) and type B (`s₆ = 0 ≠ s₅`)

Blueprint chapter `Classification_CubeTypeU0TypeA`.

The slope is normalised to
`slopePoly R = S = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 + C s₇`
(`s₄ = 0`, `s₅ = 1`). Write `B = constPoly R` and `D₄ = bsDiff 4 B`. The pole sits at the lower
face `123`, solved for `x₁₃ = w₆`:
`π_a = -(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 8 + C s₇)`.

* `slopeFive_not_irreducible`: if `B` vanishes on the slope hyperplane `X₅ = …`, then
  `R = S (X₇ + D₅)` is not irreducible.
* `slopeFive_normalize`: normalising a slope with `s₅ ≠ 0` to `s₅ = 1`.
* `typeA_pole`: the pole identity at lower face `123` (from `pole_missed`).

Scope: an exclusion for one family of slopes. Nothing here classifies `U₀`, N2 or O2, and
nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — slope types A and B -/

section Vars

variable {σ : Type*} [DecidableEq σ]

private theorem ta_nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem ta_nm_sub {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p - q).vars := fun h ↦
  (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq

private theorem ta_nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

omit [DecidableEq σ] in
private theorem ta_nm_neg {k : σ} {p : MvPolynomial σ K} (hp : k ∉ p.vars) :
    k ∉ (-p).vars := by rwa [vars_neg]

omit [DecidableEq σ] in
private theorem ta_nm_X {k i : σ} (h : k ≠ i) : k ∉ (X i : MvPolynomial σ K).vars := by
  rw [vars_X]; simpa using h

omit [DecidableEq σ] in
private theorem ta_nm_C {k : σ} (a : K) : k ∉ (C a : MvPolynomial σ K).vars := by
  simp [vars_C]

private theorem ta_nm_aeval {k u : σ} {c G : MvPolynomial σ K} (hG : k ∉ G.vars)
    (hc : k ∉ c.vars) : k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · exact hG (Finset.mem_of_mem_erase h')
  · exact hc h'

end Vars

/-- Closes goals `k ∉ p.vars` for explicit polynomial expressions. -/
local macro "ta_nm" : tactic => `(tactic| repeat (first
  | with_reducible refine ta_nm_add ?_ ?_
  | with_reducible refine ta_nm_sub ?_ ?_
  | with_reducible refine ta_nm_mul ?_ ?_
  | with_reducible refine ta_nm_neg ?_
  | with_reducible refine ta_nm_aeval ?_ ?_
  | with_reducible exact ta_nm_C _
  | ((with_reducible refine ta_nm_X ?_); decide)
  | ((with_reducible refine notMem_vars_rename_of_forall_ne ?_ _); decide)))

variable {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₆ s₇ : K}

/-- A unit has zero unit difference. -/
private theorem ta_bsDiff_of_isUnit {p : MvPolynomial (Fin 8) K} (hu : IsUnit p) (i : Fin 8) :
    bsDiff i p = 0 := by
  obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  simp [bsDiff]

/-! ### Tools and the pole identity -/

/-- **Vanishing on the slope hyperplane contradicts irreducibility** (pivot `5`): if
`constPoly R` vanishes at `X₅ = -(s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₆ X₆ + s₇)`, then
`R = S (X₇ + D₅)`, so `R` is not irreducible. Not a classification of `U₀`. -/
theorem slopeFive_not_irreducible (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇)
    (h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))
      (constPoly R) = 0) :
    ¬ Irreducible R := by
  intro hirr
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) 5).eq_bsZ_add
  have n0 := self_notMem_vars_bsZ 5 (constPoly R)
  have n1 := self_notMem_vars_bsDiff 5 (constPoly R)
  have h7 : (7 : Fin 8) ∉ (bsDiff 5 (constPoly R)).vars := notMem_vars_bsDiff 5 fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this
  have e : bsZ 5 (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇) *
        bsDiff 5 (constPoly R) := by
    have := h0
    rw [hB, map_add, map_mul, aeval_X, update_self, aeval_update_eq_self n0,
      aeval_update_eq_self n1] at this
    linear_combination this
  have hRe : R = (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 + C s₇) *
      (X 7 + bsDiff 5 (constPoly R)) := by
    conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, e]
    ring
  rcases hirr.isUnit_or_isUnit hRe with hu | hu
  · have := ta_bsDiff_of_isUnit hu 5
    simp only [bsDiff, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_self,
      update_of_ne (show (0 : Fin 8) ≠ 5 by decide), update_of_ne (show (1 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (2 : Fin 8) ≠ 5 by decide), update_of_ne (show (3 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (6 : Fin 8) ≠ 5 by decide)] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this
  · have := ta_bsDiff_of_isUnit hu 7
    rw [bsDiff, map_add, map_add, aeval_X, aeval_X, update_self, update_self,
      aeval_update_eq_self h7, aeval_update_eq_self h7] at this
    have : (1 : MvPolynomial (Fin 8) K) = 0 := by linear_combination this
    exact one_ne_zero this

/-- **Normalising `s₅`** of a slope `s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₅ X₅ + s₆ X₆ + s₇` with
`s₅ ≠ 0`: the multiple `C s₅⁻¹ * R` has `s₅ = 1`, and multi-affinity, support, total degree,
irreducibility and generic agreement are unchanged. Project-local (bookkeeping for the
type A reduction). -/
theorem slopeFive_normalize {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₅ s₆ s₇ : K}
    (h5 : s₅ ≠ 0)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) :
    slopePoly (C s₅⁻¹ * R) = C (s₀ / s₅) * X 0 + C (s₁ / s₅) * X 1 + C (s₂ / s₅) * X 2 +
        C (s₃ / s₅) * X 3 + X 5 + C (s₆ / s₅) * X 6 + C (s₇ / s₅) ∧
      (PolyMA (C s₅⁻¹ * R) ↔ PolyMA R) ∧ (C s₅⁻¹ * R).vars = R.vars ∧
      (C s₅⁻¹ * R).totalDegree = R.totalDegree ∧
      (Irreducible (C s₅⁻¹ * R) ↔ Irreducible R) ∧
      (GenericAgree (evalP (C s₅⁻¹ * R)) ↔ GenericAgree (evalP R)) := by
  have hi : s₅⁻¹ ≠ 0 := inv_ne_zero h5
  refine ⟨?_, ?_, vars_C_mul _ hi R, ?_, ?_, ?_⟩
  · rw [slopePoly_C_mul, hs]
    simp only [div_eq_mul_inv, map_mul]
    have hc : C s₅⁻¹ * (C s₅ : MvPolynomial (Fin 8) K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h5, C_1]
    linear_combination (X 5 : MvPolynomial (Fin 8) K) * hc
  · have e : ∀ v, (C s₅⁻¹ * R).degreeOf v = R.degreeOf v := fun v ↦
      degreeOf_C_mul v _ (mem_nonZeroDivisors_of_ne_zero hi)
    exact ⟨fun h v ↦ e v ▸ h v, fun h v ↦ (e v).symm ▸ h v⟩
  · by_cases hR : R = 0
    · rw [hR, mul_zero]
    · rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hi) hR, totalDegree_C, zero_add]
  · exact irreducible_isUnit_mul ((Ne.isUnit hi).map C)
  · have e : evalP (C s₅⁻¹ * R) = fun f ↦ s₅⁻¹ * evalP R f := by
      funext f
      simp [evalP]
    rw [e, Symmetry.genericAgree_smul_iff hi]

/-- **Pole identity at lower face `123`** for a slope with `s₄ = 0`, `s₅ = 1`: under generic
agreement, at every packet where lower face `123` has zero slope and nonzero rest and the other
lower slopes are nonzero, `D₄(U₂[7 ↦ 0]) · slope(U₄) = 0` (`pole_missed` with `i = 1`, `k = 0`,
`m = 3`; the slope difference in the pole slot `4` is `s₄ = 0`). Scope: a necessary condition;
not a classification, not BHCC. -/
theorem typeA_pole [Infinite K] (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇)
    (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 0) = 0 →
      evalP R (update (v.lowerFace 0) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 0 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 4 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 3) = 0 := by
  intro v hA hB hl
  have key := pole_missed (multiAffine_evalP hR) h v (i := 1) (m := 3) (k := 0)
    (by decide) hA hB hl
  have hS : ∀ x : Fin 8 → K, slope (evalP R) x =
      s₀ * x 0 + s₁ * x 1 + s₂ * x 2 + s₃ * x 3 + x 5 + s₆ * x 6 + s₇ := fun x ↦ by
    rw [← eval_slopePoly, hs]; simp
  have h4 : slope (evalP R) (update (v.upperFace (evalP R) 1) (poleSlot 0) 1) -
      slope (evalP R) (update (v.upperFace (evalP R) 1) (poleSlot 0) 0) = 0 := by
    rw [hS, hS]; simp [poleSlot]
  rw [h4, mul_zero] at key
  rw [eval_bsDiff, eval_constPoly, eval_constPoly, update_comm (show (7 : Fin 8) ≠ 4 by decide),
    update_idem, update_comm (show (7 : Fin 8) ≠ 4 by decide), update_idem]
  exact key

/-! ### The two cleared factors -/

/-- **The cleared `D₄` factor** of upper face `2` at the pole packet: the solved values `y₁₂₄`
(slot `13`) and `y₂₃₄` (slot `15`) substituted into the renamed `D₄ = bsDiff 4 (constPoly R)`,
with denominators `A_b = A₁₂₄`, `A_d = A₂₃₄`. The pole slot `12` is not substituted (`D₄` is free
of `X₄`). Not a classification of `U₀`. -/
def typeAClear (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₃ s₆ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (rename (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16) (bsDiff 4 (constPoly R)))
    13 (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R))
    (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 7 + C s₆ * X 9 + C s₇))
    15 (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R))
    (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇)

/-- **The cleared slope factor** of upper face `4` at the pole packet: the solved values `y₁₃₄`
(slot `14`, rest `Φ(N_c)` with `x₁₃ = π_a`) and `y₂₃₄` (slot `15`) substituted into the renamed
slope `s₀ x₄ + s₁ x₁₄ + s₂ x₂₄ + s₃ x₃₄ + y₁₃₄ + s₆ y₂₃₄ + s₇`. Not a classification of `U₀`. -/
def typeASigma (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₃ s₆ s₇ : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (C s₀ * X 4 + C s₁ * X 7 + C s₂ * X 9 + C s₃ * X 10 + X 14 + C s₆ * X 15 + C s₇)
    14 (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 6
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 8 + C s₇)))
      (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R)))
    (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 7 + C s₆ * X 10 + C s₇))
    15 (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R))
    (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇)

/-- The expanded form `A_c A_d T - s₆ A_c N_d - A_d Φ(N_c)` of `typeASigma`. -/
theorem typeASigma_eq (R : MvPolynomial (Fin 8) K) (s₀ s₁ s₂ s₃ s₆ s₇ : K) :
    typeASigma R s₀ s₁ s₂ s₃ s₆ s₇ =
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 7 + C s₆ * X 10 + C s₇) *
          (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇) *
          (C s₀ * X 4 + C s₁ * X 7 + C s₂ * X 9 + C s₃ * X 10 + C s₇) -
        C s₆ * (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 7 + C s₆ * X 10 + C s₇) *
          rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R) -
        (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇) *
          aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 6
            (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 8 + C s₇)))
            (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R)) := by
  have n15 : (15 : Fin 16) ∉ (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 6
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 8 + C s₇)))
      (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R))).vars := by
    ta_nm
  simp only [typeASigma, hsub, map_add, map_mul, map_sub, aeval_X, aeval_C,
    algebraMap_eq, aeval_update_eq_self n15]
  simp only [map_zero, map_one, aeval_X, update_apply, Fin.reduceEq, ite_false, ite_true]
  ring

/-- The slope function of type A. -/
private theorem ta_slope
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇) (f : Fin 8 → K) :
    slope (evalP R) f = s₀ * f 0 + s₁ * f 1 + s₂ * f 2 + s₃ * f 3 + f 5 + s₆ * f 6 + s₇ := by
  rw [← eval_slopePoly, hs]
  simp

/-- `D₄` does not see slots `4` and `7`. -/
private theorem ta_D₄_update (f : Fin 8 → K) :
    eval f (bsDiff 4 (constPoly R)) =
      eval (update (update f 4 0) 7 0) (bsDiff 4 (constPoly R)) := by
  rw [eval_update_of_notMem_vars, eval_update_of_notMem_vars (self_notMem_vars_bsDiff 4 _)]
  exact notMem_vars_bsDiff 4 fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this

/-- **Evaluation of `typeAClear`**: where `A_b A_d ≠ 0` it is `A_b A_d` times `D₄` at the upper
face `2` (slot `7 = 0`) of the packet with `x₁₃ = π_a(w)`. -/
theorem eval_typeAClear (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 7 + s₆ * w 9 + s₇) *
      (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 9 + s₆ * w 10 + s₇) ≠ 0) :
    eval w (typeAClear R s₀ s₁ s₂ s₃ s₆ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 7 + s₆ * w 9 + s₇) *
        (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 9 + s₆ * w 10 + s₇) *
        eval (update ((⟨w 0, w 1, w 2, w 3, w 4, w 5,
          -(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₆ * w 8 + s₇), w 7, w 8, w 9,
          w 10⟩ : Initial K).upperFace (evalP R) 1) 7 0) (bsDiff 4 (constPoly R)) := by
  have hb := left_ne_zero_of_mul hA
  have hd := right_ne_zero_of_mul hA
  have a13 : AffIn 13 (rename (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16)
      (bsDiff 4 (constPoly R))) :=
    affIn_rename (c := (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16)) (w := 5) (by decide)
      ((affIn_of_polyMA (polyMA_constPoly hR) 5).bsDiff (by decide))
  have a15 : AffIn 15 (rename (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16)
      (bsDiff 4 (constPoly R))) :=
    affIn_rename (c := (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16)) (w := 6) (by decide)
      ((affIn_of_polyMA (polyMA_constPoly hR) 6).bsDiff (by decide))
  have eAb : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 7 +
      C s₆ * X 9 + C s₇ : MvPolynomial (Fin 16) K) =
      s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 7 + s₆ * w 9 + s₇ := fun w ↦ by simp
  have eAd : ∀ w : Fin 16 → K, eval w (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 +
      C s₆ * X 10 + C s₇ : MvPolynomial (Fin 16) K) =
      s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 9 + s₆ * w 10 + s₇ := fun w ↦ by simp
  rw [typeAClear, eval_hsub (affIn_hsub (by decide) a15 (by ta_nm) (by ta_nm))
    (by rwa [eAd]), eAd,
    eval_hsub a13 (by rwa [eval_update_of_notMem_vars (by ta_nm), eAb]),
    eval_update_of_notMem_vars (k := 15) (P := C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 +
      C s₃ * X 4 + X 7 + C s₆ * X 9 + C s₇) (by ta_nm), eAb,
    eval_update_of_notMem_vars (k := 15)
      (P := rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R)) (by ta_nm),
    eval_rename, eval_rename, eval_rename]
  rw [mul_left_comm, ← mul_assoc]
  congr 1
  rw [ta_D₄_update, ta_D₄_update (update (Initial.upperFace _ _ 1) 7 0)]
  have hsl := ta_slope hs
  simp only [Initial.upperFace, Initial.faceUpper₂, Initial.x₁₂₄, Initial.x₂₃₄,
    solve, hsl, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄, eval_constPoly, evalP]
  refine congrArg (fun f ↦ MvPolynomial.eval f (bsDiff 4 (constPoly R))) ?_
  funext j
  fin_cases j <;> simp [face, update] <;>
  · refine congrArg (fun f ↦ -(MvPolynomial.eval f R) / _) ?_
    funext i
    fin_cases i <;> simp [update]

/-- **Evaluation of `typeASigma`**: where `A_c A_d ≠ 0` it is `A_c A_d` times the slope at the
upper face `4` of the packet with `x₁₃ = π_a(w)`. -/
theorem eval_typeASigma
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇) (w : Fin 16 → K)
    (hA : (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 7 + s₆ * w 10 + s₇) *
      (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 9 + s₆ * w 10 + s₇) ≠ 0) :
    eval w (typeASigma R s₀ s₁ s₂ s₃ s₆ s₇) =
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 7 + s₆ * w 10 + s₇) *
        (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 9 + s₆ * w 10 + s₇) *
        slope (evalP R) ((⟨w 0, w 1, w 2, w 3, w 4, w 5,
          -(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₆ * w 8 + s₇), w 7, w 8, w 9,
          w 10⟩ : Initial K).upperFace (evalP R) 3) := by
  have hc := left_ne_zero_of_mul hA
  have hd := right_ne_zero_of_mul hA
  set p : Initial K := ⟨w 0, w 1, w 2, w 3, w 4, w 5,
    -(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₆ * w 8 + s₇), w 7, w 8, w 9, w 10⟩ with hp
  have eNc : eval w (aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 6
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 8 + C s₇)))
      (rename (![0, 1, 3, 4, 6, 7, 10, 11] : Fin 8 → Fin 16) (constPoly R))) =
      evalP R (update p.faceLower₁₃₄ 7 0) := by
    rw [eval_aeval_update, eval_rename, eval_constPoly, evalP, evalP]
    refine congrArg (fun f ↦ MvPolynomial.eval f R) ?_
    funext i
    fin_cases i <;> simp [hp, Initial.faceLower₁₃₄, face, update]
  have eNd : eval w (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R)) =
      evalP R (update p.faceLower₂₃₄ 7 0) := by
    rw [eval_rename, eval_constPoly, evalP, evalP]
    refine congrArg (fun f ↦ MvPolynomial.eval f R) ?_
    funext i
    fin_cases i <;> simp [hp, Initial.faceLower₂₃₄, face, update]
  have sc : slope (evalP R) p.faceLower₁₃₄ =
      s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 7 + s₆ * w 10 + s₇ := by
    rw [ta_slope hs]; simp [hp, Initial.faceLower₁₃₄, face]
  have sd : slope (evalP R) p.faceLower₂₃₄ =
      s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 9 + s₆ * w 10 + s₇ := by
    rw [ta_slope hs]; simp [hp, Initial.faceLower₂₃₄, face]
  have su : slope (evalP R) (p.upperFace (evalP R) 3) =
      s₀ * w 4 + s₁ * w 7 + s₂ * w 9 + s₃ * w 10 + p.x₁₃₄ (evalP R) +
        s₆ * p.x₂₃₄ (evalP R) + s₇ := by
    rw [ta_slope hs]; simp [hp, Initial.upperFace, Initial.faceUpper₄, face]
  rw [typeASigma_eq]
  simp only [map_sub, map_mul, map_add, eval_C, eval_X]
  rw [eNc, eNd, su, Initial.x₁₃₄, Initial.x₂₃₄, solve, solve, sc, sd]
  field_simp
  ring

/-- A polynomial with two different values is nonzero. -/
private theorem ta_ne_zero_of_eval {σ : Type*} {p : MvPolynomial σ K} (f g : σ → K)
    (h : eval f p ≠ eval g p) : p ≠ 0 := fun h0 ↦ h (by simp [h0])

/-- **`typeAClear · typeASigma = 0`** under the pole interface `(HP)` (the conclusion of
`typeA_pole`, taken here as a hypothesis), for `R` irreducible over an infinite field: density on
`A_b A_c A_d N_a⁰ ≠ 0`, where `N_a⁰ ≠ 0` comes from `slopeFive_not_irreducible`. Not a
classification of `U₀`. -/
theorem typeAClear_mul_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 0) = 0 →
      evalP R (update (v.lowerFace 0) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 0 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 4 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 3) = 0) :
    typeAClear R s₀ s₁ s₂ s₃ s₆ s₇ * typeASigma R s₀ s₁ s₂ s₃ s₆ s₇ = 0 := by
  have hNa : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))
      (constPoly R) ≠ 0 := fun h0 ↦ slopeFive_not_irreducible hR hs h0 hirr
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 7 + C s₆ * X 9 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 7 + C s₆ * X 10 + C s₇) *
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇) *
      rename (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
          (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))
          (constPoly R)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) fun w hw ↦ ?_
  · exact ta_ne_zero_of_eval (fun i ↦ if i = 7 then 1 else 0) 0 (by simp)
  · exact ta_ne_zero_of_eval (fun i ↦ if i = 7 then 1 else 0) 0 (by simp)
  · exact ta_ne_zero_of_eval (fun i ↦ if i = 9 then 1 else 0) 0 (by simp)
  · exact fun h0 ↦ hNa (rename_injective _
      (by decide : Injective (![0, 1, 2, 3, 5, 6, 8, 11] : Fin 8 → Fin 16))
      (by rw [h0, map_zero]))
  simp only [map_mul] at hw
  have ha := right_ne_zero_of_mul hw
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  simp only [map_add, map_mul, eval_C, eval_X] at hb hc hd
  rw [eval_rename, eval_aeval_update, eval_constPoly] at ha
  rw [map_mul, eval_typeAClear hR hs w (mul_ne_zero hb hd),
    eval_typeASigma hs w (mul_ne_zero hc hd)]
  have key := hP ⟨w 0, w 1, w 2, w 3, w 4, w 5,
    -(s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 3 + s₆ * w 8 + s₇), w 7, w 8, w 9, w 10⟩ ?_ ?_ ?_
  · linear_combination
      (s₀ * w 0 + s₁ * w 1 + s₂ * w 2 + s₃ * w 4 + w 7 + s₆ * w 9 + s₇) *
        (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 9 + s₆ * w 10 + s₇) *
        (s₀ * w 0 + s₁ * w 1 + s₂ * w 3 + s₃ * w 4 + w 7 + s₆ * w 10 + s₇) *
        (s₀ * w 0 + s₁ * w 2 + s₂ * w 3 + s₃ * w 4 + w 9 + s₆ * w 10 + s₇) * key
  · rw [ta_slope hs]
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, face]
    ring
  · convert ha using 2
    funext i
    fin_cases i <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, update]
  · intro ℓ hℓ
    rw [ta_slope hs]
    fin_cases ℓ
    · exact absurd rfl hℓ
    · simpa [Initial.lowerFace, Initial.faceLower₁₂₄, face] using hb
    · simpa [Initial.lowerFace, Initial.faceLower₁₃₄, face] using hc
    · simpa [Initial.lowerFace, Initial.faceLower₂₃₄, face] using hd

/-- **`typeAClear ≠ 0`** for `R` irreducible, multi-affine, with `4, 5, 6 ∈ vars R` and slope
`S`: two cancellations through the split pairs of slots `5` (renamed to `7` in face `124`) and
`6` (renamed to `10` in face `234`) leave `D₄ = 0`, against `4 ∈ vars R`. Not a classification
of `U₀`. -/
theorem typeAClear_ne_zero (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇) :
    typeAClear R s₀ s₁ s₂ s₃ s₆ s₇ ≠ 0 := by
  intro hE
  have h7 : (7 : Fin 8) ∈ R.vars := by
    by_contra h
    have h0 : slopePoly R = 0 := by
      rw [slopePoly, aeval_update_eq_self h, aeval_update_eq_self h, sub_self]
    rw [hs] at h0
    exact ta_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp) h0
  have hdeg : R.degreeOf 7 = 1 := by
    have := hR 7
    have := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  have hsp5 := splitPair_top hirr hR hdeg (w := 5) (by decide) h5
  have hsp6 := splitPair_top hirr hR hdeg (w := 6) (by decide) h6
  rw [hs] at hsp5 hsp6
  have spb : SplitPair 7 (rename (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 4 + X 7 + C s₆ * X 9 + C s₇) := by
    have := splitPair_rename (c := (![0, 1, 2, 4, 5, 7, 9, 11] : Fin 8 → Fin 16)) (by decide) hsp5
    simp only [map_add, map_mul, rename_C, rename_X] at this
    exact this
  have spd : SplitPair 10 (rename (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16) (constPoly R))
      (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇) := by
    have := splitPair_rename (c := (![0, 2, 3, 4, 8, 9, 10, 11] : Fin 8 → Fin 16)) (by decide) hsp6
    simp only [map_add, map_mul, rename_C, rename_X] at this
    exact this
  have a13 : AffIn 13 (rename (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16)
      (bsDiff 4 (constPoly R))) :=
    affIn_rename (c := (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16)) (w := 5) (by decide)
      ((affIn_of_polyMA (polyMA_constPoly hR) 5).bsDiff (by decide))
  have a15 : AffIn 15 (rename (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16)
      (bsDiff 4 (constPoly R))) :=
    affIn_rename (c := (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16)) (w := 6) (by decide)
      ((affIn_of_polyMA (polyMA_constPoly hR) 6).bsDiff (by decide))
  rw [typeAClear] at hE
  have g1 := eq_zero_of_hsub_eq_zero (k := 10) (affIn_hsub (by decide) a15 (by ta_nm) (by ta_nm))
    (notMem_vars_hsub (by ta_nm) (by ta_nm) (by ta_nm)) spd hE
  have g0 := eq_zero_of_hsub_eq_zero (k := 7) a13 (by ta_nm) spb g1
  have hD : bsDiff 4 (constPoly R) = 0 := rename_injective _
    (by decide : Injective (![2, 5, 8, 9, 12, 13, 15, 11] : Fin 8 → Fin 16))
    (by rw [g0, map_zero])
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) 4).eq_bsZ_add
  rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, hD, mul_zero, add_zero] at h4
  exact ta_nm_add (ta_nm_mul (ta_nm_X (by decide)) (by ta_nm)) (self_notMem_vars_bsZ 4 _) h4

/-- **`typeASigma = 0`** under the hypotheses of `typeAClear_mul_eq_zero` and
`typeAClear_ne_zero` (`MvPolynomial` is a domain). Not a classification of `U₀`. -/
theorem typeASigma_eq_zero [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 0) = 0 →
      evalP R (update (v.lowerFace 0) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 0 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 4 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 3) = 0) :
    typeASigma R s₀ s₁ s₂ s₃ s₆ s₇ = 0 :=
  (mul_eq_zero.mp (typeAClear_mul_eq_zero hirr hR hs hP)).resolve_left
    (typeAClear_ne_zero hirr hR h4 h5 h6 hs)

/-! ### The non-coincident case -/

/-- **Type A with `(s₂, s₆) ≠ 0` is impossible**, from the pole interface `(HP)` (the conclusion
of `typeA_pole`): for `R` irreducible, multi-affine, with `4, 5, 6 ∈ vars R` and slope
`s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + X₅ + s₆ X₆ + s₇`, `(HP)` is impossible over an infinite field
(substitute `w₇ ↦ -h₀` in `typeASigma = 0`; no degree bound). Not a classification of `U₀`, N2 or
O2; not a BHCC result. -/
theorem typeA_false_of_pole [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇) (h26 : s₂ ≠ 0 ∨ s₆ ≠ 0)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 0) = 0 →
      evalP R (update (v.lowerFace 0) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 0 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 4 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 3) = 0) : False := by
  have hS := typeASigma_eq_zero hirr hR h4 h5 h6 hs hP
  rw [typeASigma_eq] at hS
  set τ : MvPolynomial (Fin 16) K →ₐ[K] MvPolynomial (Fin 16) K :=
    aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 7
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + C s₆ * X 10 + C s₇))) with hτ
  set Φ : MvPolynomial (Fin 16) K →ₐ[K] MvPolynomial (Fin 16) K :=
    aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 6
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 8 + C s₇))) with hΦ
  set ψ : Fin 8 → Fin 16 := ![0, 1, 3, 4, 6, 7, 10, 11] with hψ
  have hAc : τ (C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 3 + C s₃ * X 4 + X 7 + C s₆ * X 10 + C s₇) =
      0 := by
    simp only [hτ, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_apply,
      Fin.reduceEq, ite_true, ite_false]
    ring
  have hAd : τ (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇) =
      C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇ := by
    simp only [hτ, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_apply,
      Fin.reduceEq, ite_false]
  have hAd0 : (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇ :
      MvPolynomial (Fin 16) K) ≠ 0 :=
    ta_ne_zero_of_eval (fun i ↦ if i = 9 then 1 else 0) 0 (by simp)
  have hcomm : (τ.comp Φ).comp (rename ψ) = (Φ.comp (rename ψ)).comp
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))) := by
    refine algHom_ext fun i ↦ ?_
    fin_cases i <;>
      simp [hτ, hΦ, hψ, map_add, map_mul, map_neg, rename_X, algebraMap_eq]
  have h1 := congrArg τ hS
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, hAc, hAd, map_zero] at h1
  have h2 : τ (Φ (rename ψ (constPoly R))) = 0 := by
    have : (C s₀ * X 0 + C s₁ * X 2 + C s₂ * X 3 + C s₃ * X 4 + X 9 + C s₆ * X 10 + C s₇ :
        MvPolynomial (Fin 16) K) * τ (Φ (rename ψ (constPoly R))) = 0 := by
      linear_combination -h1
    exact (mul_eq_zero.mp this).resolve_left hAd0
  have h3 : Φ (rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))
      (constPoly R))) = 0 := by
    have := congrArg (fun F : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 16) K ↦
      F (constPoly R)) hcomm
    simp only [AlgHom.comp_apply] at this
    rw [← this, h2]
  have h4' : rename ψ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇)))
      (constPoly R)) = 0 := by
    rcases h26 with h2' | h6'
    · exact eq_zero_of_aeval_update_fresh (c := 2) (u := 6) (a := -s₂)
        (L' := -(C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + C s₆ * X 8 + C s₇)) (by decide)
        (neg_ne_zero.mpr h2') (by rw [map_neg]; ring) (by ta_nm) (by ta_nm)
        (notMem_vars_rename_of_forall_ne (by decide) _) h3
    · exact eq_zero_of_aeval_update_fresh (c := 8) (u := 6) (a := -s₆)
        (L' := -(C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)) (by decide)
        (neg_ne_zero.mpr h6') (by rw [map_neg]; ring) (by ta_nm) (by ta_nm)
        (notMem_vars_rename_of_forall_ne (by decide) _) h3
  refine slopeFive_not_irreducible hR hs ?_ hirr
  exact rename_injective _ (by decide : Injective ψ) (by rw [h4', map_zero])

/-! ### The coincident case `s₂ = s₆ = 0` -/

/-- **Boundary identity (I)** for the coincident type A slope `S = s₀ X₀ + s₁ X₁ + s₃ X₃ + X₅ + s₇`
(`s₂ = s₆ = 0`), under the hypotheses of `typeASigma_eq_zero`:
`B|_{X₄ = -(s₀ X₀ + s₁ X₁ + s₃ X₂ + s₇)} = S · (s₀ X₃ + s₁ X₅ + s₃ X₆ + s₇)` (from
`Φ(N_c) = A_c T`, pulled back along `λ_C`). Not a classification of `U₀`. -/
theorem typeA_boundary [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + X 5 + C s₇)
    (hP : ∀ v : Initial K, slope (evalP R) (v.lowerFace 0) = 0 →
      evalP R (update (v.lowerFace 0) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 0 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 1) 7 0) (bsDiff 4 (constPoly R)) *
        slope (evalP R) (v.upperFace (evalP R) 3) = 0) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 2 + C s₇))) (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + X 5 + C s₇) *
        (C s₀ * X 3 + C s₁ * X 5 + C s₃ * X 6 + C s₇) := by
  have hs' : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C 0 * X 2 + C s₃ * X 3 + X 5 +
      C 0 * X 6 + C s₇ := by
    rw [hs, C_0]; ring
  have hS := typeASigma_eq_zero hirr hR h4 h5 h6 hs' hP
  rw [typeASigma_eq] at hS
  simp only [C_0, zero_mul, add_zero, sub_zero] at hS
  set ψ : Fin 8 → Fin 16 := ![0, 1, 3, 4, 6, 7, 10, 11] with hψ
  set Φ : MvPolynomial (Fin 16) K →ₐ[K] MvPolynomial (Fin 16) K :=
    aeval (update (X : Fin 16 → MvPolynomial (Fin 16) K) 6
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + C s₇))) with hΦ
  have hAd0 : (C s₀ * X 0 + C s₁ * X 2 + C s₃ * X 4 + X 9 + C s₇ :
      MvPolynomial (Fin 16) K) ≠ 0 :=
    ta_ne_zero_of_eval (fun i ↦ if i = 9 then 1 else 0) 0 (by simp)
  have hN : Φ (rename ψ (constPoly R)) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 4 + X 7 + C s₇) *
        (C s₀ * X 4 + C s₁ * X 7 + C s₃ * X 10 + C s₇) := by
    have : (C s₀ * X 0 + C s₁ * X 2 + C s₃ * X 4 + X 9 + C s₇ : MvPolynomial (Fin 16) K) *
        (Φ (rename ψ (constPoly R)) - (C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 4 + X 7 + C s₇) *
          (C s₀ * X 4 + C s₁ * X 7 + C s₃ * X 10 + C s₇)) = 0 := by
      linear_combination -hS
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hAd0)
  have hcomm : Φ.comp (rename ψ) = (rename ψ).comp
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
        (-(C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 2 + C s₇)))) := by
    refine algHom_ext fun i ↦ ?_
    fin_cases i <;> simp [hΦ, hψ, map_add, map_mul, map_neg, rename_X, algebraMap_eq]
  have e := congrArg (fun F : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 16) K ↦
    F (constPoly R)) hcomm
  simp only [AlgHom.comp_apply] at e
  refine rename_injective _ (by decide : Injective ψ) ?_
  rw [← e, hN]
  simp [hψ, map_add, map_mul, rename_X]

/-- Two substitutions in different slots commute when neither value sees the other slot. -/
private theorem ta_aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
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

/-- The quadratic coefficient in `X₅`: if `P₀ + X₅ P₁ = (U + X₅)(V + a X₅)` with `P₀, P₁, U, V`
free of `X₅`, then `a = 0`. -/
private theorem ta_coef {P₀ P₁ U V : MvPolynomial (Fin 8) K} {a : K} (h0 : (5 : Fin 8) ∉ P₀.vars)
    (h1 : (5 : Fin 8) ∉ P₁.vars) (hU : (5 : Fin 8) ∉ U.vars) (hV : (5 : Fin 8) ∉ V.vars)
    (h : P₀ + X 5 * P₁ = (U + X 5) * (V + C a * X 5)) : a = 0 := by
  have e0 := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 0)) h
  have e1 := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 1)) h
  simp only [map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_self,
    aeval_update_eq_self h0, aeval_update_eq_self h1, aeval_update_eq_self hU,
    aeval_update_eq_self hV] at e0 e1
  have hq : C a * (X 5 * (X 5 - 1)) = (0 : MvPolynomial (Fin 8) K) := by
    linear_combination -h + (1 - X 5) * e0 + X 5 * e1
  have hX : (X 5 * (X 5 - 1) : MvPolynomial (Fin 8) K) ≠ 0 :=
    mul_ne_zero (X_ne_zero _) (ta_ne_zero_of_eval 0 1 (by simp))
  exact C_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right hX)

/-- **The boundary identity and its reversal are impossible**: for multi-affine `R` of total
degree `≤ 2` with `0 ∈ vars R` and slope `S = s₀ X₀ + s₁ X₁ + s₃ X₃ + X₅ + s₇`, the identities
(I) `B|_{X₄ = -(s₀ X₀ + s₁ X₁ + s₃ X₂ + s₇)} = S (s₀ X₃ + s₁ X₅ + s₃ X₆ + s₇)` and
(II) `B|_{X₆ = -(s₀ X₀ + s₁ X₂ + s₃ X₃ + s₇)} = S (s₀ X₁ + s₁ X₄ + s₃ X₅ + s₇)` cannot both hold
(no irreducibility, no `Infinite`). Not a classification of `U₀`. -/
theorem typeA_coin_false_of_boundary (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (h0 : (0 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + X 5 + C s₇)
    (hI : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4
      (-(C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 2 + C s₇))) (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + X 5 + C s₇) *
        (C s₀ * X 3 + C s₁ * X 5 + C s₃ * X 6 + C s₇))
    (hII : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6
      (-(C s₀ * X 0 + C s₁ * X 2 + C s₃ * X 3 + C s₇))) (constPoly R) =
      (C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + X 5 + C s₇) *
        (C s₀ * X 1 + C s₁ * X 4 + C s₃ * X 5 + C s₇)) : False := by
  have hB5 := (affIn_of_polyMA (polyMA_constPoly hR) 5).eq_bsZ_add
  have z5 := self_notMem_vars_bsZ 5 (constPoly R)
  have d5 := self_notMem_vars_bsDiff 5 (constPoly R)
  -- `s₁ = 0` and `s₃ = 0`: the `X₅²` coefficients
  have h1 : s₁ = 0 := by
    refine ta_coef
      (ta_nm_aeval (u := 4) (c := -(C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 2 + C s₇)) z5 (by ta_nm))
      (ta_nm_aeval (u := 4) (c := -(C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 2 + C s₇)) d5 (by ta_nm))
      (U := C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + C s₇) (V := C s₀ * X 3 + C s₃ * X 6 + C s₇)
      (by ta_nm) (by ta_nm) ?_
    have := hI
    rw [hB5, map_add, map_mul, aeval_X, update_of_ne (by decide)] at this
    linear_combination this
  have h3 : s₃ = 0 := by
    refine ta_coef
      (ta_nm_aeval (u := 6) (c := -(C s₀ * X 0 + C s₁ * X 2 + C s₃ * X 3 + C s₇)) z5 (by ta_nm))
      (ta_nm_aeval (u := 6) (c := -(C s₀ * X 0 + C s₁ * X 2 + C s₃ * X 3 + C s₇)) d5 (by ta_nm))
      (U := C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + C s₇) (V := C s₀ * X 1 + C s₁ * X 4 + C s₇)
      (by ta_nm) (by ta_nm) ?_
    have := hII
    rw [hB5, map_add, map_mul, aeval_X, update_of_ne (by decide)] at this
    linear_combination this
  subst h1 h3
  simp only [C_0, zero_mul, add_zero] at hI hII hs
  -- `s₀ = 0`: cross-substitute
  have hc := ta_aeval_update_comm (i := 6) (j := 4) (by decide)
    (c := -(C s₀ * X 0 + C s₇)) (d := -(C s₀ * X 0 + C s₇)) (by ta_nm) (by ta_nm) (constPoly R)
  rw [hI, hII] at hc
  simp only [map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_apply,
    Fin.reduceEq, ite_false] at hc
  have hS0 : (C s₀ * X 0 + X 5 + C s₇ : MvPolynomial (Fin 8) K) ≠ 0 :=
    ta_ne_zero_of_eval (fun i ↦ if i = 5 then 1 else 0) 0 (by simp)
  have h0' : s₀ = 0 := by
    have hq : (C s₀ * X 0 + X 5 + C s₇) * (C s₀ * (X 3 - X 1)) =
        (0 : MvPolynomial (Fin 8) K) := by
      linear_combination hc
    have hX : (X 3 - X 1 : MvPolynomial (Fin 8) K) ≠ 0 :=
      ta_ne_zero_of_eval (fun i ↦ if i = 3 then 1 else 0) 0 (by simp)
    exact C_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hS0)).resolve_right hX)
  subst h0'
  simp only [C_0, zero_mul, zero_add] at hI hII hs
  -- `P = bsDiff 0 B` vanishes at `X₄ = -s₇` and at `X₆ = -s₇`
  have hP4 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-C s₇))
      (bsDiff 0 (constPoly R)) = 0 := by
    rw [bsDiff, map_sub, ta_aeval_update_comm (by decide) (by simp) (by simp),
      ta_aeval_update_comm (i := 4) (j := 0) (by decide) (by simp) (by simp), hI]
    simp
  have hP6 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-C s₇))
      (bsDiff 0 (constPoly R)) = 0 := by
    rw [bsDiff, map_sub, ta_aeval_update_comm (by decide) (by simp) (by simp),
      ta_aeval_update_comm (i := 6) (j := 0) (by decide) (by simp) (by simp), hII]
    simp
  have hD : bsDiff 0 (constPoly R) = 0 := by
    by_contra hne
    have hB : (constPoly R).totalDegree ≤ 2 :=
      (totalDegree_bsZ_le (P := R) (i := 7) (affIn_of_polyMA hR 7)).trans hd
    have hdeg : (bsDiff 0 (constPoly R)).totalDegree ≤ 1 := by
      have := totalDegree_bsDiff_add_one_le (affIn_of_polyMA (polyMA_constPoly hR) 0) hne
      omega
    obtain ⟨μ, hμ⟩ := eq_C_mul_X_add_of_aeval_update_eq_zero (L := C s₇) (by ta_nm) hdeg hP4
    rw [hμ] at hP6 hne
    simp only [map_mul, map_add, aeval_X, aeval_C, algebraMap_eq, update_apply, Fin.reduceEq,
      ite_false] at hP6
    have hX : (X 4 + C s₇ : MvPolynomial (Fin 8) K) ≠ 0 :=
      ta_ne_zero_of_eval (fun i ↦ if i = 4 then 1 else 0) 0 (by simp)
    exact hne ((mul_eq_zero.mp hP6).elim (fun h ↦ by rw [h, zero_mul]) (fun h ↦ absurd h hX))
  have hB0 := (affIn_of_polyMA (polyMA_constPoly hR) 0).eq_bsZ_add
  rw [eq_X_seven_mul_slopePoly_add hR, hs, hB0, hD, mul_zero, add_zero] at h0
  exact ta_nm_add (ta_nm_mul (ta_nm_X (by decide)) (by ta_nm)) (self_notMem_vars_bsZ 0 _) h0

/-! ### Assembly -/

/-- Renaming along an injective map commutes with a substitution (the value is renamed). -/
private theorem ta_rename_aeval_update {ρ : Fin 8 → Fin 8} (hρ : Injective ρ) (i : Fin 8)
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

/-- The reversal is an involution on polynomials. -/
private theorem ta_rename_rename_gen_two (P : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (rename (Symmetry.gen 2) P) = P := by
  rw [rename_rename]
  have : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2)) = id := funext (Symmetry.genFun_genFun 2)
  rw [this, rename_id_apply]

/-- Type A with the normalised slope `s₅ = 1`. -/
private theorem ta_false_norm [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 5 + C s₆ * X 6 +
      C s₇)
    (h : GenericAgree (evalP R)) : False := by
  have hm : ∀ j : Fin 8, j ∈ R.vars := fun j ↦ by rw [hv]; exact Finset.mem_univ _
  have hP := typeA_pole hR hs h
  by_cases h26 : s₂ ≠ 0 ∨ s₆ ≠ 0
  · exact typeA_false_of_pole hirr hR (hm 4) (hm 5) (hm 6) hs h26 hP
  push Not at h26
  obtain ⟨rfl, rfl⟩ := h26
  have hsc : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₃ * X 3 + X 5 + C s₇ := by
    rw [hs, C_0]; ring
  have hI := typeA_boundary hirr hR (hm 4) (hm 5) (hm 6) hsc hP
  -- the reversal `ρ R` is again a coincident type A slope, with `s₁ ↔ s₃`
  have hsρ : slopePoly (rename (Symmetry.gen 2) R) =
      C s₀ * X 0 + C s₃ * X 1 + C s₁ * X 3 + X 5 + C s₇ := by
    rw [slopePoly_rename_gen_two, hsc]
    simp only [map_add, map_mul, rename_C, rename_X]
    have e0 : Symmetry.gen 2 0 = 0 := rfl
    have e1 : Symmetry.gen 2 1 = 3 := rfl
    have e3 : Symmetry.gen 2 3 = 1 := rfl
    have e5 : Symmetry.gen 2 5 = 5 := rfl
    rw [e0, e1, e3, e5]
    ring
  have hsρ' : slopePoly (rename (Symmetry.gen 2) R) = C s₀ * X 0 + C s₃ * X 1 + C 0 * X 2 +
      C s₁ * X 3 + X 5 + C 0 * X 6 + C s₇ := by
    rw [hsρ, C_0]; ring
  have hRρ := polyMA_rename_gen_two hR
  have hmρ : ∀ j : Fin 8, j ∈ (rename (Symmetry.gen 2) R).vars := fun j ↦
    (mem_vars_rename_gen_two_iff R j).mpr (hm _)
  have hIρ := typeA_boundary (irreducible_rename_gen_two hirr) hRρ (hmρ 4) (hmρ 5) (hmρ 6) hsρ
    (typeA_pole hRρ hsρ' (genericAgree_rename_gen_two h))
  rw [constPoly_rename_gen_two] at hIρ
  have hII := congrArg (rename (Symmetry.gen 2)) hIρ
  rw [ta_rename_aeval_update (Symmetry.gen 2).injective, ta_rename_rename_gen_two] at hII
  simp only [map_add, map_mul, map_neg, rename_C, rename_X] at hII
  have e0 : Symmetry.gen 2 0 = 0 := rfl
  have e1 : Symmetry.gen 2 1 = 3 := rfl
  have e2 : Symmetry.gen 2 2 = 2 := rfl
  have e3 : Symmetry.gen 2 3 = 1 := rfl
  have e4 : Symmetry.gen 2 4 = 6 := rfl
  have e5 : Symmetry.gen 2 5 = 5 := rfl
  have e6 : Symmetry.gen 2 6 = 4 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6] at hII
  refine typeA_coin_false_of_boundary hR hd (hm 0) hsc hI ?_
  rw [show (C s₀ * X 0 + C s₁ * X 2 + C s₃ * X 3 + C s₇ : MvPolynomial (Fin 8) K) =
    C s₀ * X 0 + C s₃ * X 3 + C s₁ * X 2 + C s₇ by ring, hII]
  ring

/-- **Type A excluded** (`s₄ = 0 ≠ s₅`): no irreducible multi-affine `R` of total degree `≤ 2`
with full support and slope `s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₅ X₅ + s₆ X₆ + s₇`, `s₅ ≠ 0`, has
generic agreement over an infinite field. Not a classification of `U₀`, N2 or O2; not BHCC. -/
theorem typeA_false [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₅ s₆ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₅ * X 5 +
      C s₆ * X 6 + C s₇) (h5 : s₅ ≠ 0)
    (h : GenericAgree (evalP R)) : False := by
  obtain ⟨hs', hMA, hvv, hdeg, hirr', hGA⟩ := slopeFive_normalize h5 hs
  exact ta_false_norm (hirr'.mpr hirr) (hMA.mpr hR) (hdeg ▸ hd) (hvv ▸ hv) hs' (hGA.mpr h)

/-- **Type B excluded** (`s₆ = 0 ≠ s₅`): no irreducible multi-affine `R` of total degree `≤ 2`
with full support and slope `s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₄ X₄ + s₅ X₅ + s₇`, `s₅ ≠ 0`, has
generic agreement over an infinite field (type A for the reversal `ρ R`). Not a classification of
`U₀`, N2 or O2; not BHCC. -/
theorem typeB_false [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₄ s₅ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₄ * X 4 +
      C s₅ * X 5 + C s₇) (h5 : s₅ ≠ 0)
    (h : GenericAgree (evalP R)) : False := by
  have hsρ : slopePoly (rename (Symmetry.gen 2) R) = C s₀ * X 0 + C s₃ * X 1 + C s₂ * X 2 +
      C s₁ * X 3 + C s₅ * X 5 + C s₄ * X 6 + C s₇ := by
    rw [slopePoly_rename_gen_two, hs]
    simp only [map_add, map_mul, rename_C, rename_X]
    have e0 : Symmetry.gen 2 0 = 0 := rfl
    have e1 : Symmetry.gen 2 1 = 3 := rfl
    have e2 : Symmetry.gen 2 2 = 2 := rfl
    have e3 : Symmetry.gen 2 3 = 1 := rfl
    have e4 : Symmetry.gen 2 4 = 6 := rfl
    have e5 : Symmetry.gen 2 5 = 5 := rfl
    rw [e0, e1, e2, e3, e4, e5]
    ring
  have hvρ : (rename (Symmetry.gen 2) R).vars = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    exact (mem_vars_rename_gen_two_iff R j).mpr (by rw [hv]; exact Finset.mem_univ _)
  exact typeA_false (irreducible_rename_gen_two hirr) (polyMA_rename_gen_two hR)
    ((totalDegree_rename_gen_two R).symm ▸ hd) hvρ hsρ h5 (genericAgree_rename_gen_two h)

end

end IntegrableSystems.CubeType
