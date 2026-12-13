module

public import IntegrableSystems.Classification.CubeTypeN1Class

/-!
# Quadratic members of N1: the edge-sum combinations `τ ± D₁₃`

Vertices of the 3-cube in weight order `0 = ∅, 1, 2, 3, 12, 13, 23, 123`; `n1Lin`, `n1Tau`,
`n1D13` are the members of `CubeTypeN1Class`.

* `n1Tau_add_n1D13`, `n1Tau_sub_n1D13`: `τ + D₁₃` and `τ - D₁₃` are the quad equation
  `y₀₀ y₁₁ - y₁₀ y₀₁` in the direction-2 edge sums, resp. edge differences.
* `n1TauAddD13_genericAgree`, `n1TauSubD13_genericAgree`: `a (τ ± D₁₃)` (`a ≠ 0`) has generic
  agreement over any field (witness: the product of the six distinct slope forms).
* `n1D13_translate`, `n1TauAddD13Lin_genericAgree`: `a (τ + D₁₃) + e · n1Lin` (`a ≠ 0`) is an
  affine gauge of `a (τ + D₁₃)` and has generic agreement over an infinite field with `2 ≠ 0`.
* `n1TauSubD13Lin_not_genericAgree`: `τ - D₁₃ + n1Lin` has no generic agreement (`CharZero K`),
  by the explicit regular packet `n1TauSubD13LinPacket` with two different tops.

Scope: explicit members only. Nothing here classifies the quadratic slice of N1, the class N1,
the stratum `U₀`, N2 or O2, and nothing here is a solution of BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — edge-sum members of N1 -/

section Factor

/-- **Edge-sum factorization** of `τ + D₁₃` (direction-2 edge sums). -/
theorem n1Tau_add_n1D13 : (n1Tau + n1D13 : MvPolynomial (Fin 8) K) =
    (X 0 + X 2) * (X 5 + X 7) - (X 1 + X 4) * (X 3 + X 6) := by
  simp only [n1Tau, n1D13]
  ring

/-- **Edge-difference factorization** of `τ - D₁₃` (direction-2 edge differences). -/
theorem n1Tau_sub_n1D13 : (n1Tau - n1D13 : MvPolynomial (Fin 8) K) =
    (X 0 - X 2) * (X 7 - X 5) - (X 1 - X 4) * (X 6 - X 3) := by
  simp only [n1Tau, n1D13]
  ring

end Factor

section GenericAgree

/-- `a (τ + s D₁₃)` as a function. -/
private def qFn (a s : K) (f : Fin 8 → K) : K :=
  a * ((f 0 * f 7 - f 1 * f 6 + f 2 * f 5 - f 3 * f 4) +
    s * (f 0 * f 5 - f 1 * f 3 + f 2 * f 7 - f 4 * f 6))

private theorem evalP_add_eq (a : K) :
    evalP (C a * (n1Tau + n1D13) : MvPolynomial (Fin 8) K) = qFn a 1 := by
  funext f
  simp only [evalP, qFn, n1Tau, n1D13, map_mul, map_add, map_sub, eval_C, eval_X]
  ring

private theorem evalP_sub_eq (a : K) :
    evalP (C a * (n1Tau - n1D13) : MvPolynomial (Fin 8) K) = qFn a (-1) := by
  funext f
  simp only [evalP, qFn, n1Tau, n1D13, map_mul, map_add, map_sub, eval_C, eval_X]
  ring

private theorem slope_qFn (a s : K) (f : Fin 8 → K) :
    slope (qFn a s) f = a * (f 0 + s * f 2) := by
  simp only [slope, qFn, update, Fin.isValue]
  simp
  ring

private theorem solve_qFn (a s : K) (f : Fin 8 → K) :
    solve (qFn a s) f = -(a * ((-(f 1 * f 6) + f 2 * f 5 - f 3 * f 4) +
      s * (f 0 * f 5 - f 1 * f 3 - f 4 * f 6))) / (a * (f 0 + s * f 2)) := by
  rw [solve, slope_qFn]
  congr 1
  simp [qFn, update]

private theorem solve_qFn_one {a : K} (ha : a ≠ 0) (f : Fin 8 → K) :
    solve (qFn a 1) f = (f 1 * f 6 - f 2 * f 5 + f 3 * f 4 - f 0 * f 5 + f 1 * f 3 + f 4 * f 6) /
      (f 0 + f 2) := by
  rw [solve_qFn, ← mul_neg, mul_div_mul_left _ _ ha]
  congr 1 <;> ring

private theorem solve_qFn_neg {a : K} (ha : a ≠ 0) (f : Fin 8 → K) :
    solve (qFn a (-1)) f = (f 1 * f 6 - f 2 * f 5 + f 3 * f 4 + f 0 * f 5 - f 1 * f 3 - f 4 * f 6) /
      (f 0 - f 2) := by
  rw [solve_qFn, ← mul_neg, mul_div_mul_left _ _ ha]
  congr 1 <;> ring

private theorem agree_qFn_one {a : K} (ha : a ≠ 0) (v : Initial K) (h1 : v.x + v.x₂ ≠ 0)
    (h2 : v.x + v.x₃ ≠ 0) (h3 : v.x₁ + v.x₁₃ ≠ 0) (h4 : v.x₂ + v.x₂₃ ≠ 0)
    (h5 : v.x₃ + v.x₂₃ ≠ 0) (h6 : v.x₄ + v.x₂₄ ≠ 0) : v.Agree (qFn a 1) := by
  obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_qFn_one ha, face]
    at h1 h2 h3 h4 h5 h6 ⊢
  simp only [Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem agree_qFn_neg {a : K} (ha : a ≠ 0) (v : Initial K) (h1 : v.x - v.x₂ ≠ 0)
    (h2 : v.x - v.x₃ ≠ 0) (h3 : v.x₁ - v.x₁₃ ≠ 0) (h4 : v.x₂ - v.x₂₃ ≠ 0)
    (h5 : v.x₃ - v.x₂₃ ≠ 0) (h6 : v.x₄ - v.x₂₄ ≠ 0) : v.Agree (qFn a (-1)) := by
  obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_qFn_neg ha, face]
    at h1 h2 h3 h4 h5 h6 ⊢
  simp only [Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The product of the six distinct slope forms `(x + s x₂)(x + s x₃)(x₁ + s x₁₃)…`. -/
private def qWit (s : K) : MvPolynomial (Fin 11) K :=
  (X 0 + C s * X 2) * (X 0 + C s * X 3) * (X 1 + C s * X 6) * (X 2 + C s * X 8) *
    (X 3 + C s * X 8) * (X 4 + C s * X 9)

private theorem qFn_genericAgree (a s : K) (ha : a ≠ 0) (hs : s = 1 ∨ s = -1) :
    GenericAgree (qFn a s) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  refine ⟨qWit s, fun h0 ↦ ?_, fun z hz ↦ ?_⟩
  · have := congrArg (MvPolynomial.eval ![1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0]) h0
    simp [qWit, hs0] at this
  · simp only [qWit, map_mul, map_add, eval_X, eval_C, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hz
    refine ⟨?_, ?_⟩
    · simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_qFn, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
        Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, initialOfCoords,
        Matrix.cons_val, ne_eq, mul_eq_zero, ha, false_or]
      exact ⟨h1, h1, h2, h2, h3, h4, h5, h6⟩
    · rcases hs with rfl | rfl
      · simp only [one_mul] at h1 h2 h3 h4 h5 h6
        exact agree_qFn_one ha _ h1 h2 h3 h4 h5 h6
      · simp only [neg_one_mul, ← sub_eq_add_neg] at h1 h2 h3 h4 h5 h6
        exact agree_qFn_neg ha _ h1 h2 h3 h4 h5 h6

/-- **Generic agreement of `a (τ + D₁₃)`** (`a ≠ 0`), any field. Not a classification of the
quadratic slice of N1. -/
theorem n1TauAddD13_genericAgree (a : K) (ha : a ≠ 0) :
    GenericAgree (evalP (C a * (n1Tau + n1D13) : MvPolynomial (Fin 8) K)) := by
  rw [evalP_add_eq]
  exact qFn_genericAgree a 1 ha (Or.inl rfl)

/-- **Generic agreement of `a (τ - D₁₃)`** (`a ≠ 0`), any field. Not a classification of the
quadratic slice of N1. -/
theorem n1TauSubD13_genericAgree (a : K) (ha : a ≠ 0) :
    GenericAgree (evalP (C a * (n1Tau - n1D13) : MvPolynomial (Fin 8) K)) := by
  rw [evalP_sub_eq]
  exact qFn_genericAgree a (-1) ha (Or.inr rfl)

end GenericAgree

section Translate

/-- **Translation of `D₁₃`**: `D₁₃(X + t) = D₁₃ + t · n1Lin`. -/
theorem n1D13_translate (t : K) :
    aeval (fun v ↦ X v + C t) (n1D13 : MvPolynomial (Fin 8) K) = n1D13 + C t * n1Lin := by
  simp only [n1D13, n1Lin, map_sub, map_add, map_mul, aeval_X]
  ring

/-- Homogenization of a product of one-slot affine factors (local copy of the
`CubeTypeN1Class` identity). -/
private theorem q_homog_prod_affine (u v n e : Fin 8 → K) :
    homog (A := K) (fun f ↦ ∏ i, (u i * f i + v i)) n e = ∏ i, (u i * n i + v i * e i) := by
  have hb : ∀ S : Finset (Fin 8), (∏ i, (u i * boolVec S i + v i)) =
      (∏ i ∈ S, (u i + v i)) * ∏ i ∈ Sᶜ, v i := by
    intro S
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [boolVec, hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [boolVec, Finset.mem_compl.mp hi]
  have hr : ∏ i, (u i * n i + v i * e i) = ∏ i, ((u i + v i) * n i + v i * (e i - n i)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hr, Finset.prod_add, Finset.powerset_univ, homog]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hb, Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← Finset.compl_eq_univ_sdiff]
  ring

/-- The translated product `∏ (u_i f_i + t u_i + 1 - u_i)`. -/
private def qPairFn (u : Fin 8 → K) (t : K) (f : Fin 8 → K) : K :=
  ∏ i, (u i * f i + (t * u i + (1 - u i)))

private theorem homog_qPairFn (u : Fin 8 → K) (t : K) (n E : Fin 8 → K) :
    homog (A := K) (qPairFn u t) n E =
      homog (A := K) (qPairFn u 0) (fun i ↦ 1 * n i + t * E i) (fun i ↦ 0 * n i + 1 * E i) := by
  unfold qPairFn
  rw [q_homog_prod_affine, q_homog_prod_affine]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- `a · (τ + D₁₃)(f + t)` as a combination of eight translated pair products. -/
private def qtFn (a t : K) (f : Fin 8 → K) : K :=
  a * qPairFn ![1, 0, 0, 0, 0, 0, 0, 1] t f + ((-a) * qPairFn ![0, 1, 0, 0, 0, 0, 1, 0] t f +
    (a * qPairFn ![0, 0, 1, 0, 0, 1, 0, 0] t f + ((-a) * qPairFn ![0, 0, 0, 1, 1, 0, 0, 0] t f +
    (a * qPairFn ![1, 0, 0, 0, 0, 1, 0, 0] t f + ((-a) * qPairFn ![0, 1, 0, 1, 0, 0, 0, 0] t f +
    (a * qPairFn ![0, 0, 1, 0, 0, 0, 0, 1] t f + (-a) * qPairFn ![0, 0, 0, 0, 1, 0, 1, 0] t f))))))

private theorem qtFn_eq (a t : K) : qtFn a t = fun f ↦ a * ((f 0 + t) * (f 7 + t) -
    (f 1 + t) * (f 6 + t) + (f 2 + t) * (f 5 + t) - (f 3 + t) * (f 4 + t) +
    ((f 0 + t) * (f 5 + t) - (f 1 + t) * (f 3 + t) + (f 2 + t) * (f 7 + t) -
      (f 4 + t) * (f 6 + t))) := by
  funext f
  simp [qtFn, qPairFn, Fin.prod_univ_eight]
  ring

private theorem multiAffine_qtFn (a t : K) : MultiAffine (qtFn a t) := by
  rw [qtFn_eq]
  intro f i y
  fin_cases i <;> simp [update] <;> ring

private theorem homog_qtFn (a t : K) (n E : Fin 8 → K) :
    homog (A := K) (qtFn a t) n E =
      homog (A := K) (qtFn a 0) (fun i ↦ 1 * n i + t * E i) (fun i ↦ 0 * n i + 1 * E i) := by
  have key : ∀ (s : K) (n E : Fin 8 → K), homog (A := K) (qtFn a s) n E =
      a * homog (A := K) (qPairFn ![1, 0, 0, 0, 0, 0, 0, 1] s) n E +
        ((-a) * homog (A := K) (qPairFn ![0, 1, 0, 0, 0, 0, 1, 0] s) n E +
          (a * homog (A := K) (qPairFn ![0, 0, 1, 0, 0, 1, 0, 0] s) n E +
            ((-a) * homog (A := K) (qPairFn ![0, 0, 0, 1, 1, 0, 0, 0] s) n E +
              (a * homog (A := K) (qPairFn ![1, 0, 0, 0, 0, 1, 0, 0] s) n E +
                ((-a) * homog (A := K) (qPairFn ![0, 1, 0, 1, 0, 0, 0, 0] s) n E +
                  (a * homog (A := K) (qPairFn ![0, 0, 1, 0, 0, 0, 0, 1] s) n E +
                    (-a) * homog (A := K) (qPairFn ![0, 0, 0, 0, 1, 0, 1, 0] s) n E)))))) := by
    intro s n E
    simp only [qtFn, homog, Algebra.algebraMap_self, RingHom.id_apply, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [key, key, homog_qPairFn _ t, homog_qPairFn _ t, homog_qPairFn _ t, homog_qPairFn _ t,
    homog_qPairFn _ t, homog_qPairFn _ t, homog_qPairFn _ t, homog_qPairFn _ t]

/-- **Generic agreement of the translated members** `a (τ + D₁₃) + e · n1Lin`: over an infinite
field with `2 ≠ 0`, for `a ≠ 0` and any `e` (affine gauge `y ↦ y + e / (2a)` of `a (τ + D₁₃)`).
Not a classification of the quadratic slice of N1. -/
theorem n1TauAddD13Lin_genericAgree [Infinite K] (h2 : (2 : K) ≠ 0) {a : K} (ha : a ≠ 0)
    (e : K) :
    GenericAgree (evalP (C a * (n1Tau + n1D13) + C e * n1Lin : MvPolynomial (Fin 8) K)) := by
  have hQ : qtFn a 0 = evalP (C a * (n1Tau + n1D13) : MvPolynomial (Fin 8) K) := by
    rw [qtFn_eq]
    funext f
    simp only [evalP, n1Tau, n1D13, map_mul, map_add, map_sub, eval_C, eval_X, add_zero]
  have hQ' : evalP (C a * (n1Tau + n1D13) + C e * n1Lin : MvPolynomial (Fin 8) K) =
      qtFn a (e / (2 * a)) := by
    rw [qtFn_eq]
    funext f
    simp only [evalP, n1Tau, n1D13, n1Lin, map_mul, map_add, map_sub, eval_C, eval_X]
    field_simp
    ring
  rw [hQ']
  refine genericAgree_gauge_affine (a := 1) (b := e / (2 * a)) (d := 1) (multiAffine_qtFn a 0)
    (multiAffine_qtFn a (e / (2 * a))) one_ne_zero one_ne_zero
    (fun n E ↦ homog_qtFn a _ n E) ?_
  rw [hQ]
  exact n1TauAddD13_genericAgree a ha

end Translate

section Exclusion

private theorem evalP_subLin_eq : evalP (n1Tau - n1D13 + n1Lin : MvPolynomial (Fin 8) K) =
    fun f ↦ f 0 * f 7 - f 1 * f 6 + f 2 * f 5 - f 3 * f 4 -
      (f 0 * f 5 - f 1 * f 3 + f 2 * f 7 - f 4 * f 6) +
      (f 0 - f 1 + f 2 - f 3 - f 4 + f 5 - f 6 + f 7) := by
  funext f
  simp only [evalP, n1Tau, n1D13, n1Lin, map_add, map_sub, map_mul, eval_X]

private theorem multiAffine_evalP_subLin :
    MultiAffine (evalP (n1Tau - n1D13 + n1Lin : MvPolynomial (Fin 8) K)) := by
  rw [evalP_subLin_eq]
  intro f i y
  fin_cases i <;> simp [update] <;> ring

private theorem slope_subLin (f : Fin 8 → K) :
    slope (evalP (n1Tau - n1D13 + n1Lin : MvPolynomial (Fin 8) K)) f = f 0 - f 2 + 1 := by
  simp [slope, evalP_subLin_eq, update]
  ring

private theorem solve_subLin (f : Fin 8 → K) :
    solve (evalP (n1Tau - n1D13 + n1Lin : MvPolynomial (Fin 8) K)) f =
      -(-(f 1 * f 6) + f 2 * f 5 - f 3 * f 4 - (f 0 * f 5 - f 1 * f 3 - f 4 * f 6) +
        (f 0 - f 1 + f 2 - f 3 - f 4 + f 5 - f 6)) / (f 0 - f 2 + 1) := by
  rw [solve, slope_subLin]
  congr 1
  simp [evalP_subLin_eq, update]

/-- The probe packet `⟨1,1,1,1,2,1,1,1,3,1,1⟩` for `τ - D₁₃ + n1Lin`. -/
def n1TauSubD13LinPacket : Initial K := ⟨1, 1, 1, 1, 2, 1, 1, 1, 3, 1, 1⟩

/-- **No generic agreement for `τ - D₁₃ + n1Lin`** in characteristic zero: at
`n1TauSubD13LinPacket` the datum is eight-slope regular and the first two tops differ. -/
theorem n1TauSubD13Lin_not_genericAgree [CharZero K] :
    ¬ GenericAgree (evalP (n1Tau - n1D13 + n1Lin : MvPolynomial (Fin 8) K)) := by
  intro h
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hr : (n1TauSubD13LinPacket : Initial K).EightSlopeRegular
      (evalP (n1Tau - n1D13 + n1Lin)) := by
    simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_subLin, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_subLin, face, n1TauSubD13LinPacket]
    norm_num
  have hA := (agree_of_genericAgree multiAffine_evalP_subLin h _ hr).1
  simp only [Initial.top₁, Initial.top₂, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_subLin, face,
    n1TauSubD13LinPacket] at hA
  norm_num at hA

end Exclusion

end

end IntegrableSystems.CubeType
