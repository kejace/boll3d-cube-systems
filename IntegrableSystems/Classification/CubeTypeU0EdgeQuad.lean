module

public import IntegrableSystems.Classification.CubeTypeN1Quad
public import IntegrableSystems.Classification.CubeTypeN2T0Global
public import IntegrableSystems.Classification.CubeTypeN2Residual

/-!
# An edge family in the full-support stratum `U₀` with slope `b (a X₀ + b X₂ + c)`

Blueprint chapter `Classification_CubeTypeU0EdgeQuad`. Vertices of the 3-cube in weight order
`0 = ∅, 1, 2, 3, 4 = 12, 5 = 13, 6 = 23, 7 = 123`.

* `u0EdgeQuad a b c = (a X₀ + b X₂ + c)(b X₇ + a X₅ + c) - (a X₁ + b X₄ + c)(a X₃ + b X₆ + c)`.
* `polyMA_u0EdgeQuad`, `totalDegree_u0EdgeQuad_le`, `slopePoly_u0EdgeQuad`, `vars_u0EdgeQuad`,
  `u0EdgeQuad_scale`: basic properties (multi-affine, total degree `≤ 2`, slope
  `b (a X₀ + b X₂ + c)`, full support for `a, b ≠ 0`, normalisation `a = 1`).
* `u0EdgeQuad_self`, `u0EdgeQuad_neg`: `b = ± a`, `c = 0` gives the N1 members `τ ± D₁₃`.
* `u0EdgeQuad_genericAgree`: generic agreement for `a, b ≠ 0`, any field (witness: the product
  of the six distinct slope forms).
* `irreducible_u0EdgeQuad`, `u0EdgeQuad_mem`: irreducible for `a, b ≠ 0` (degree split in `X₇`),
  and the membership conjunction.

Scope: one explicit family. Nothing here classifies a branch of `U₀`, N2 or O2, and nothing
here is a solution of BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the U₀ edge family -/

section Basic

/-- **The edge family** `(a X₀ + b X₂ + c)(b X₇ + a X₅ + c) - (a X₁ + b X₄ + c)(a X₃ + b X₆ + c)`.
Project-local (a new explicit family; not a classification). -/
def u0EdgeQuad (a b c : K) : MvPolynomial (Fin 8) K :=
  (C a * X 0 + C b * X 2 + C c) * (C b * X 7 + C a * X 5 + C c) -
    (C a * X 1 + C b * X 4 + C c) * (C a * X 3 + C b * X 6 + C c)

private theorem eq_degreeOf_zero {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

private theorem eqX (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem eqC (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem eqMul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  by_cases hv : v ∈ S
  · rw [eq_degreeOf_zero fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [eq_degreeOf_zero fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem eqAdd {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

private theorem eqSub {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P - Q) ∧ (P - Q).vars ⊆ S ∪ T := by
  rw [sub_eq_add_neg]
  exact eqAdd hP ⟨fun v ↦ by rw [degreeOf_neg]; exact hQ.1 v, by rw [vars_neg]; exact hQ.2⟩

/-- A two-slot affine form `C a * X i + C b * X j + C c`. -/
private theorem eqAff (a b c : K) (i j : Fin 8) :
    PolyMA (C a * X i + C b * X j + C c : MvPolynomial (Fin 8) K) ∧
      (C a * X i + C b * X j + C c : MvPolynomial (Fin 8) K).vars ⊆ {i, j} := by
  have h := eqAdd (eqAdd (eqMul (eqC a) (eqX i) (Finset.disjoint_empty_left _))
    (eqMul (eqC b) (eqX j) (Finset.disjoint_empty_left _))) (eqC c)
  refine ⟨h.1, h.2.trans ?_⟩
  intro v hv
  simp only [Finset.empty_union, Finset.union_empty, Finset.mem_union,
    Finset.mem_singleton] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hv

/-- **The edge family is multi-affine** as a polynomial. Project-local. -/
theorem polyMA_u0EdgeQuad (a b c : K) : PolyMA (u0EdgeQuad a b c) := by
  have h1 := eqMul (eqAff a b c 0 2) (eqAff b a c 7 5) (by decide)
  have h2 := eqMul (eqAff a b c 1 4) (eqAff a b c 3 6) (by decide)
  exact (eqSub h1 h2).1

private theorem totalDegree_aff_le (a b c : K) (i j : Fin 8) :
    (C a * X i + C b * X j + C c : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · rw [totalDegree_C]; exact zero_le_one

/-- **Total degree at most two.** Project-local. -/
theorem totalDegree_u0EdgeQuad_le (a b c : K) : (u0EdgeQuad a b c).totalDegree ≤ 2 := by
  rw [u0EdgeQuad, sub_eq_add_neg]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans
      (by have := totalDegree_aff_le a b c 0 2; have := totalDegree_aff_le b a c 7 5; omega)
  · rw [totalDegree_neg]
    exact (totalDegree_mul _ _).trans
      (by have := totalDegree_aff_le a b c 1 4; have := totalDegree_aff_le a b c 3 6; omega)

/-- **The slope polynomial** of the edge family is `b (a X₀ + b X₂ + c)`. Project-local. -/
theorem slopePoly_u0EdgeQuad (a b c : K) :
    slopePoly (u0EdgeQuad a b c) = C b * (C a * X 0 + C b * X 2 + C c) := by
  simp [slopePoly, u0EdgeQuad, update_of_ne]
  ring

/-- **Normalisation** `a = 1`: `u0EdgeQuad a b c = a² · u0EdgeQuad 1 (b/a) (c/a)`. Project-local. -/
theorem u0EdgeQuad_scale {a : K} (b c : K) (ha : a ≠ 0) :
    u0EdgeQuad a b c = C (a ^ 2) * u0EdgeQuad 1 (b / a) (c / a) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = a * r := ⟨b / a, by field_simp⟩
  obtain ⟨t, rfl⟩ : ∃ t, c = a * t := ⟨c / a, by field_simp⟩
  rw [mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ ha]
  simp only [u0EdgeQuad, map_mul, map_pow, C_1]
  ring

/-- **Full support**: for `a, b ≠ 0` every variable occurs in the edge family. Project-local. -/
theorem vars_u0EdgeQuad {a b : K} (c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (u0EdgeQuad a b c).vars = Finset.univ := by
  classical
  refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
  by_contra h
  have key := fun (y : Fin 8 → K) ↦ eval_update_of_notMem_vars h y 1
  have h0 := key ![0, 0, 0, 0, 0, 0, 0, 0]
  have h7 := key ![0, 0, 0, 0, 0, 0, 0, 1]
  have h3 := key ![0, 0, 0, 1, 0, 0, 0, 0]
  have he0 := key ![1, 0, 0, 0, 0, 0, 0, 0]
  have he1 := key ![0, 1, 0, 0, 0, 0, 0, 0]
  simp only [u0EdgeQuad, map_sub, map_mul, map_add, eval_C, eval_X] at h0 h7 h3 he0 he1
  fin_cases i <;> simp only [update_apply] at h0 h7 h3 he0 he1 <;>
    simp at h0 h7 h3 he0 he1
  all_goals simp only [ha, hb, false_or] at h7 h3 he0 he1
  all_goals first
    | exact hb (by linear_combination h7 - h3)
    | exact ha (by linear_combination h3 - h7)
    | exact ha (by linear_combination he1 - he0)
    | exact ha (by linear_combination he0 - h7)
    | exact ha (by linear_combination he1 - h3)
    | exact ha (by linear_combination he0 - h3)

/-- **The N1 member `τ + D₁₃`**: `u0EdgeQuad a a 0 = a² (τ + D₁₃)`. Project-local. -/
theorem u0EdgeQuad_self (a : K) :
    u0EdgeQuad a a 0 = C (a ^ 2) * (n1Tau + n1D13 : MvPolynomial (Fin 8) K) := by
  simp only [u0EdgeQuad, n1Tau, n1D13, map_pow, map_zero, add_zero]
  ring

/-- **The N1 member `τ - D₁₃`**: `u0EdgeQuad a (-a) 0 = -(a² (τ - D₁₃))`. Project-local. -/
theorem u0EdgeQuad_neg (a : K) :
    u0EdgeQuad a (-a) 0 = -(C (a ^ 2) * (n1Tau - n1D13 : MvPolynomial (Fin 8) K)) := by
  simp only [u0EdgeQuad, n1Tau, n1D13, map_pow, map_neg, map_zero, add_zero]
  ring

end Basic

section GenericAgree

/-- The normalised edge family `u0EdgeQuad 1 r t` as a function. -/
private def eFn (r t : K) (f : Fin 8 → K) : K :=
  (f 0 + r * f 2 + t) * (r * f 7 + f 5 + t) - (f 1 + r * f 4 + t) * (f 3 + r * f 6 + t)

private theorem evalP_u0EdgeQuad_one (r t : K) : evalP (u0EdgeQuad 1 r t) = eFn r t := by
  funext f
  simp only [evalP, eFn, u0EdgeQuad, map_mul, map_add, map_sub, eval_C, eval_X]
  ring

private theorem slope_eFn (r t : K) (f : Fin 8 → K) :
    slope (eFn r t) f = r * (f 0 + r * f 2 + t) := by
  simp only [slope, eFn, update, Fin.isValue]
  simp
  ring

private theorem solve_eFn (r t : K) (f : Fin 8 → K) :
    solve (eFn r t) f = ((f 1 + r * f 4 + t) * (f 3 + r * f 6 + t) -
      (f 0 + r * f 2 + t) * (f 5 + t)) / (r * (f 0 + r * f 2 + t)) := by
  rw [solve, slope_eFn]
  congr 1
  simp [eFn, update]

private theorem agree_eFn {r t : K} (hr : r ≠ 0) (v : Initial K) (h1 : v.x + r * v.x₂ + t ≠ 0)
    (h2 : v.x + r * v.x₃ + t ≠ 0) (h3 : v.x₁ + r * v.x₁₃ + t ≠ 0)
    (h4 : v.x₂ + r * v.x₂₃ + t ≠ 0) (h5 : v.x₃ + r * v.x₂₃ + t ≠ 0)
    (h6 : v.x₄ + r * v.x₂₄ + t ≠ 0) : v.Agree (eFn r t) := by
  obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_eFn, face]
    at h1 h2 h3 h4 h5 h6 ⊢
  simp only [Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The product of the six distinct slope forms `ℓ_B ℓ_C u₁ u₂ u₃ u₄`. -/
private def eWit (r t : K) : MvPolynomial (Fin 11) K :=
  (X 0 + C r * X 2 + C t) * (X 0 + C r * X 3 + C t) * (X 1 + C r * X 6 + C t) *
    (X 2 + C r * X 8 + C t) * (X 3 + C r * X 8 + C t) * (X 4 + C r * X 9 + C t)

private theorem eFn_genericAgree {r : K} (t : K) (hr : r ≠ 0) : GenericAgree (eFn r t) := by
  refine ⟨eWit r t, fun h0 ↦ ?_, fun z hz ↦ ?_⟩
  · have hf : ∀ i j : Fin 11, i ≠ j → (X i + C r * X j + C t : MvPolynomial (Fin 11) K) ≠ 0 :=
      fun i j hij h ↦ by
        have := congrArg (MvPolynomial.eval (Pi.single i (1 - t))) h
        simp [hij.symm] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hf 0 2 (by decide))
      (hf 0 3 (by decide))) (hf 1 6 (by decide))) (hf 2 8 (by decide))) (hf 3 8 (by decide)))
      (hf 4 9 (by decide)) h0
  · simp only [eWit, map_mul, map_add, eval_X, eval_C, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hz
    refine ⟨?_, agree_eFn hr _ h1 h2 h3 h4 h5 h6⟩
    simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_eFn, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, initialOfCoords,
      Matrix.cons_val, ne_eq, mul_eq_zero, hr, false_or]
    exact ⟨h1, h1, h2, h2, h3, h4, h5, h6⟩

/-- **Generic agreement of the edge family** (`a, b ≠ 0`), any field. Not a classification of
`U₀`, N2 or O2, and not a BHCC result. -/
theorem u0EdgeQuad_genericAgree (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    GenericAgree (evalP (u0EdgeQuad a b c)) := by
  have e : evalP (u0EdgeQuad a b c) = fun f ↦ a ^ 2 * eFn (b / a) (c / a) f := by
    funext f
    rw [u0EdgeQuad_scale b c ha, ← evalP_u0EdgeQuad_one]
    simp [evalP]
  rw [e, Symmetry.genericAgree_smul_iff (pow_ne_zero 2 ha)]
  exact eFn_genericAgree _ (div_ne_zero hb ha)

end GenericAgree

section Irreducible

private theorem aeval_update_seven_free {P : MvPolynomial (Fin 8) K}
    (hP : (7 : Fin 8) ∉ P.vars) (c : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c) P = P := by
  conv_rhs => rw [← aeval_X_left_apply P]
  rw [aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ 7 := by
    rintro rfl
    exact hP ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

private theorem constPoly_u0EdgeQuad (a b c : K) :
    constPoly (u0EdgeQuad a b c) = (C a * X 0 + C b * X 2 + C c) * (C a * X 5 + C c) -
      (C a * X 1 + C b * X 4 + C c) * (C a * X 3 + C b * X 6 + C c) := by
  simp [constPoly, u0EdgeQuad, update_of_ne]

/-- A factor of the edge family free of `X₇` is a unit (`a, b ≠ 0`). -/
private theorem isUnit_of_u0EdgeQuad_eq_mul {a b : K} (c : K) (ha : a ≠ 0) (hb : b ≠ 0)
    {P Q : MvPolynomial (Fin 8) K} (hPQ : u0EdgeQuad a b c = P * Q)
    (hP7 : P.degreeOf 7 = 0) : IsUnit P := by
  have hP7' : (7 : Fin 8) ∉ P.vars := fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) hP7
  set S := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) Q -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q with hS
  have hA : C b * (C a * X 0 + C b * X 2 + C c : MvPolynomial (Fin 8) K) = P * S := by
    rw [← slopePoly_u0EdgeQuad, slopePoly, hPQ, map_mul, map_mul,
      aeval_update_seven_free hP7', aeval_update_seven_free hP7', hS]
    ring
  have hB : constPoly (u0EdgeQuad a b c) =
      P * aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q := by
    rw [constPoly, hPQ, map_mul, aeval_update_seven_free hP7']
  have hx1 : a * ((1 - c) / a) = 1 - c := mul_div_cancel₀ _ ha
  have hx0 : a * (-c / a) = -c := mul_div_cancel₀ _ ha
  have hL0 : C b * (C a * X 0 + C b * X 2 + C c : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![(1 - c) / a, 0, 0, 0, 0, 0, 0, 0]) h
    simp only [map_mul, map_add, eval_C, eval_X, map_zero] at this
    simp [hx1, hb] at this
  have hP0 : P ≠ 0 := left_ne_zero_of_mul (hA ▸ hL0)
  have hS0 : S ≠ 0 := right_ne_zero_of_mul (hA ▸ hL0)
  have htd := totalDegree_mul_of_isDomain hP0 hS0
  rw [← hA] at htd
  have hle : (C b * (C a * X 0 + C b * X 2 + C c) : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_aff_le a b c 0 2)
  rcases (by omega : P.totalDegree = 0 ∨ S.totalDegree = 0) with h | h
  · rw [totalDegree_eq_zero_iff_eq_C] at h
    have hc : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [h, hc, C_0])
    rw [h]
    exact (Ne.isUnit hc).map C
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have hs : S.coeff 0 ≠ 0 := fun hc ↦ hS0 (by rw [h, hc, C_0])
    set x : Fin 8 → K := ![-c / a, (1 - c) / a, 0, (1 - c) / a, 0, 0, 0, 0] with hx
    have e1 := congrArg (MvPolynomial.eval x) hA
    rw [h] at e1
    simp only [map_mul, map_add, eval_X, eval_C, hx] at e1
    have hPx : eval x P = 0 := by
      have : eval x P * S.coeff 0 = 0 := by
        rw [← e1]; simp [hx0]
      exact (mul_eq_zero.mp this).resolve_right hs
    have e2 := congrArg (MvPolynomial.eval x) (hB.symm.trans (constPoly_u0EdgeQuad a b c))
    rw [map_mul, hPx, zero_mul] at e2
    simp only [map_mul, map_add, map_sub, eval_X, eval_C, hx] at e2
    simp [hx0, hx1] at e2

/-- **Irreducibility of the edge family** (`a, b ≠ 0`), any field. Project-local; not a
classification of `U₀`. -/
theorem irreducible_u0EdgeQuad {a b : K} (c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    Irreducible (u0EdgeQuad a b c) := by
  classical
  have h7 : (7 : Fin 8) ∈ (u0EdgeQuad a b c).vars := by
    rw [vars_u0EdgeQuad c ha hb]; exact Finset.mem_univ _
  have hR0 : u0EdgeQuad a b c ≠ 0 := fun h ↦ by simp [h] at h7
  have hdeg : (u0EdgeQuad a b c).degreeOf 7 ≤ 1 := polyMA_u0EdgeQuad a b c 7
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · exact (mem_vars_iff_degreeOf_ne_zero.mp h7) (degreeOf_eq_zero_of_isUnit hu 7)
  · have hp : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hR0)
    have hq : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hR0)
    have hd := degreeOf_mul_eq (n := 7) hp hq
    rw [← hpq] at hd
    rcases (by omega : p.degreeOf 7 = 0 ∨ q.degreeOf 7 = 0) with h | h
    · exact Or.inl (isUnit_of_u0EdgeQuad_eq_mul c ha hb hpq h)
    · exact Or.inr (isUnit_of_u0EdgeQuad_eq_mul c ha hb (hpq.trans (mul_comm p q)) h)

/-- **A member of `U₀` in total degree two for every slope ratio** (`a, b ≠ 0`): the edge
family is irreducible, multi-affine, of full support and total degree `≤ 2`, generically
agreeing, with slope `b (a X₀ + b X₂ + c)`. Not a classification of `U₀`, N2 or O2. -/
theorem u0EdgeQuad_mem {a b : K} (c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    Irreducible (u0EdgeQuad a b c) ∧ PolyMA (u0EdgeQuad a b c) ∧
      (u0EdgeQuad a b c).vars = Finset.univ ∧ (u0EdgeQuad a b c).totalDegree ≤ 2 ∧
      GenericAgree (evalP (u0EdgeQuad a b c)) ∧
      slopePoly (u0EdgeQuad a b c) = C b * (C a * X 0 + C b * X 2 + C c) :=
  ⟨irreducible_u0EdgeQuad c ha hb, polyMA_u0EdgeQuad a b c, vars_u0EdgeQuad c ha hb,
    totalDegree_u0EdgeQuad_le a b c, u0EdgeQuad_genericAgree a b c ha hb,
    slopePoly_u0EdgeQuad a b c⟩

end Irreducible

end

end IntegrableSystems.CubeType
