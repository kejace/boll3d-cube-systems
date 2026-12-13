module

public import IntegrableSystems.Classification.CubeTypeHomRedEdgeCub
public import IntegrableSystems.Classification.CubeTypeHomRedSqLinLowInv
public import IntegrableSystems.Classification.CubeTypeHomRedSqLinCub
public import IntegrableSystems.Classification.CubeTypeN2ProdFaces

/-!
# Pole witnesses for linear kernels

Blueprint chapter `Classification_CubeTypeHomRedLinWitness` (queue Q18, O2-E (b2)).

* `exists_mobiusPoleWitness_linKernel` (`K` infinite): a generically agreeing product
  `A · L_b` of a content `A` free of `X₇` with a linear kernel `L_b` that is not the bare vertex
  `X₇` has a Möbius pole witness with `(a, c) = (0, 1)`.
* `u0DeclEquiv_edgeCub_iff_of_ga`, `u0DeclEquiv_sqLinLin_cubCub_iff_of_ga`,
  `u0DeclEquiv_sqQuadM_antiSqQuadM_iff_of_ga`, `u0DeclEquiv_sqLinCub_cubFaceLin_iff_of_ga`
  (characteristic zero): the four inversion theorems with the pole-witness hypothesis replaced by
  generic agreement of the first form.

On a regular face the content cancels from the solved value, which is `-(∑_{s<7} b_s f_s)/b₇`;
so the four weight-three values and the four tops are linear forms in the eleven initial values,
none of them zero. A generic point avoids them all. Not O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedLinWitness

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the linear-kernel witness -/

section Witness

/-- Copy of the private `npf_evalP_update_seven` (N2ProdFaces): a content free of `X₇` does not
see slot `7`. -/
private theorem hlw_evalP_update {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (f : Fin 8 → K) (y : K) : evalP A (update f 7 y) = evalP A f := by
  simp only [evalP]
  rw [eval_eq, eval_eq]
  refine sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine prod_congr rfl fun s _ ↦ ?_
  by_cases hs : s = 7
  · subst hs
    have : d 7 = 0 := by
      by_contra h
      exact hA ((mem_vars_iff_mem_support 7).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h⟩)
    simp [this]
  · rw [update_of_ne hs]

/-- Slope of `A · L_b`: `A(f) · b₇`. -/
private theorem hlw_slope {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (b : Fin 8 → K) (f : Fin 8 → K) :
    slope (evalP (A * linPoly b)) f = evalP A f * b 7 := by
  simp only [slope, evalP_mul, evalP_linPoly, hlw_evalP_update hA]
  simp [linear]
  ring

/-- Where the slope is nonzero, the content cancels from the solved value. -/
private theorem hlw_solve {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (b : Fin 8 → K) (f : Fin 8 → K) (hs : slope (evalP (A * linPoly b)) f ≠ 0) :
    solve (evalP (A * linPoly b)) f = solve (linear b) f := by
  have hs' := hs
  rw [hlw_slope hA] at hs'
  have hA0 : evalP A f ≠ 0 := left_ne_zero_of_mul hs'
  have hb7 : b 7 ≠ 0 := right_ne_zero_of_mul hs'
  have hsl : slope (linear b) f = b 7 := by simp [slope, linear]
  rw [solve, solve, hlw_slope hA, hsl]
  simp only [evalP_mul, evalP_linPoly, hlw_evalP_update hA]
  field_simp

/-- The solved value of `linear b` on a face with last slot `0`. -/
private theorem hlw_solve_linear (b : Fin 8 → K) (F : Fin 8 → K) (h7 : F 7 = 0) :
    solve (linear b) F = -linear b F / b 7 := by
  rw [linear_solve, linear, h7, mul_zero, add_zero]

/-- One of `b₄, b₅, b₆` is nonzero for a rank-one kernel other than the vertex. -/
private theorem hlw_b456 {b : Fin 8 → K} (h7 : b 7 ≠ 0) (hb : RankOne b)
    (hbe : ∃ s, s ≠ 7 ∧ b s ≠ 0) : b 4 ≠ 0 ∨ b 5 ≠ 0 ∨ b 6 ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h4, h5, h6⟩ := hc
  obtain ⟨r1, r2, r3, r0⟩ := hb
  rw [h4, zero_mul] at r1 r2
  rw [h5, zero_mul] at r3
  have e1 : b 1 = 0 := (mul_eq_zero.mp r1).resolve_right h7
  have e2 : b 2 = 0 := (mul_eq_zero.mp r2).resolve_right h7
  have e3 : b 3 = 0 := (mul_eq_zero.mp r3).resolve_right h7
  rw [e1, zero_mul] at r0
  have e0 : b 0 = 0 := (mul_eq_zero.mp r0).resolve_right h7
  obtain ⟨s, hs7, hs⟩ := hbe
  fin_cases s <;> simp_all

/-- The first top polynomial is nonzero. -/
private theorem hlw_redUpper_ne {b : Fin 8 → K} (h7 : b 7 ≠ 0) (hb : RankOne b)
    (hbe : ∃ s, s ≠ 7 ∧ b s ≠ 0) : redUpper b b 0 ≠ 0 := by
  obtain ⟨r1, r2, r3, r0⟩ := hb
  intro h0
  have e5 : eval (Pi.single 5 1) (redUpper b b 0) * b 7 = -(b 4) ^ 2 := by
    simp [redUpper, redSolved, redLower, upperIdx, upperLow, lowerIdx]
    field_simp
    linear_combination r1
  have e7 : eval (Pi.single 7 1) (redUpper b b 0) * b 7 = -(b 5) ^ 2 := by
    simp [redUpper, redSolved, redLower, upperIdx, upperLow, lowerIdx]
    field_simp
    linear_combination r3
  have e10 : eval (Pi.single 10 1) (redUpper b b 0) * b 7 = -(b 6) ^ 2 := by
    simp [redUpper, redSolved, redLower, upperIdx, upperLow, lowerIdx]
    field_simp
  rw [h0, map_zero, zero_mul] at e5 e7 e10
  rcases hlw_b456 h7 ⟨r1, r2, r3, r0⟩ hbe with h | h | h
  · exact h (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (neg_eq_zero.mp e5.symm))
  · exact h (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (neg_eq_zero.mp e7.symm))
  · exact h (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (neg_eq_zero.mp e10.symm))

/-- On a regular packet the four weight-three values are those of `linear b`. -/
private theorem hlw_lower {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (b : Fin 8 → K) (v : Initial K) (hreg : v.EightSlopeRegular (evalP (A * linPoly b))) :
    v.x₁₂₃ (evalP (A * linPoly b)) = v.x₁₂₃ (linear b) ∧
      v.x₁₂₄ (evalP (A * linPoly b)) = v.x₁₂₄ (linear b) ∧
      v.x₁₃₄ (evalP (A * linPoly b)) = v.x₁₃₄ (linear b) ∧
      v.x₂₃₄ (evalP (A * linPoly b)) = v.x₂₃₄ (linear b) := by
  obtain ⟨r1, r2, r3, r4, -⟩ := hreg
  exact ⟨hlw_solve hA b _ r1, hlw_solve hA b _ r2, hlw_solve hA b _ r3, hlw_solve hA b _ r4⟩

/-- On a regular packet the first top is that of `linear b`. -/
private theorem hlw_top {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (b : Fin 8 → K) (v : Initial K) (hreg : v.EightSlopeRegular (evalP (A * linPoly b))) :
    v.top₁ (evalP (A * linPoly b)) = v.top₁ (linear b) := by
  obtain ⟨l1, l2, l3, -⟩ := hlw_lower hA b v hreg
  obtain ⟨-, -, -, -, r5, -⟩ := hreg
  rw [Initial.top₁, hlw_solve hA b _ r5, Initial.top₁, Initial.faceUpper₁, Initial.faceUpper₁,
    l1, l2, l3]

/-- **Linear kernels have a pole witness** (`K` infinite): if `A` is free of `X₇`,
`A · L_b` is multi-affine and generically agreeing, and `L_b` is not the bare vertex
(`b_s ≠ 0` for some `s ≠ 7`), then a generic packet is eight-slope regular and all nineteen
values are nonzero. The content cancels from every solved value. Not O2-complete, not BHCC.
Project-local (Q18). -/
theorem exists_mobiusPoleWitness_linKernel [Infinite K] {A : MvPolynomial (Fin 8) K}
    {b : Fin 8 → K} (hA7 : (7 : Fin 8) ∉ A.vars) (hMA : PolyMA (A * linPoly b))
    (hGA : GenericAgree (evalP (A * linPoly b))) (hbe : ∃ s, s ≠ 7 ∧ b s ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (A * linPoly b)) 0 1 v := by
  obtain ⟨h7, hb, -, -⟩ := (genericAgree_mul_linPoly_iff hA7 b hMA).mp hGA
  obtain ⟨g, hg, hgood⟩ := hGA
  have hL : ∀ j, redLower b j ≠ 0 := fun j ↦
    (redLower_ne_zero_iff b j).mpr hbe
  have hT := hlw_redUpper_ne h7 hb hbe
  have hG : g * (∏ k : Fin 11, (X k : MvPolynomial (Fin 11) K)) * (∏ j, redLower b j) *
      redUpper b b 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hg (prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k))
      (prod_ne_zero_iff.mpr fun j _ ↦ hL j)) hT
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hG
  rw [map_mul, map_mul, map_mul, map_prod, map_prod] at hz
  have hzT : eval z (redUpper b b 0) ≠ 0 := right_ne_zero_of_mul hz
  have hz' := left_ne_zero_of_mul hz
  have hzL : ∀ j, eval z (redLower b j) ≠ 0 := fun j ↦
    prod_ne_zero_iff.mp (right_ne_zero_of_mul hz') j (mem_univ j)
  have hz'' := left_ne_zero_of_mul hz'
  have h0 : ∀ k, z k ≠ 0 := fun k ↦ by
    have := prod_ne_zero_iff.mp (right_ne_zero_of_mul hz'') k (mem_univ k)
    simpa using this
  obtain ⟨hreg, hag⟩ := hgood z (left_ne_zero_of_mul hz'')
  set v := initialOfCoords z with hv
  obtain ⟨l1, l2, l3, l4⟩ := hlw_lower hA7 b v hreg
  have ht := hlw_top hA7 b v hreg
  have hlow : ∀ j, solve (linear b) (v.lowerFace j) ≠ 0 := fun j ↦ by
    rw [hlw_solve_linear b _ (by fin_cases j <;> rfl), hv, ← eval_redLower]
    exact div_ne_zero (neg_ne_zero.mpr (hzL j)) h7
  have htop : v.top₁ (linear b) ≠ 0 := by
    have e : v.top₁ (linear b) = solve (linear b) (v.upperFace (linear b) 0) := rfl
    rw [e, hlw_solve_linear b _ rfl, hv, ← eval_redUpper]
    exact div_ne_zero (neg_ne_zero.mpr hzT) h7
  obtain ⟨a2, a3, a4⟩ := hag
  refine ⟨v, hreg, fun x hx ↦ ?_⟩
  rw [zero_sub, neg_ne_zero, one_mul]
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 0
  · exact h0 1
  · exact h0 2
  · exact h0 3
  · exact h0 4
  · exact h0 5
  · exact h0 6
  · exact h0 7
  · exact h0 8
  · exact h0 9
  · exact h0 10
  · rw [l1]; exact hlow 0
  · rw [l2]; exact hlow 1
  · rw [l3]; exact hlow 2
  · rw [l4]; exact hlow 3
  · rw [ht]; exact htop
  · rw [← a2, ht]; exact htop
  · rw [← a3, ht]; exact htop
  · rw [← a4, ht]; exact htop

end Witness

/-! ## Witness-free inversion theorems -/

section Consumers

open IntegrableSystems.CubeType.HomRedEdgeCub
open IntegrableSystems.CubeType.HomRedVertexCub (cubSets cubPoly CubData)
open IntegrableSystems.CubeType.HomRedSqLinCub
open IntegrableSystems.CubeType.HomRedSqLinLow
open IntegrableSystems.CubeType.HomRedSqLinLowInv
open IntegrableSystems.CubeType.HomRedQuadPull (quadPoly)

/-- A monomial `C c · ∏_{s ∈ S} X_{σ s}` with no index equal to `7` does not involve `X₇`. -/
private theorem hlw_notMem_vars_prod {ι : Type*} (c : K) (S : Finset ι) (σ : ι → Fin 8)
    (h : ∀ s ∈ S, σ s ≠ 7) :
    (7 : Fin 8) ∉ (C c * ∏ s ∈ S, (X (σ s) : MvPolynomial (Fin 8) K)).vars := by
  intro h7
  have h1 := vars_mul _ _ h7
  rw [vars_C, empty_union] at h1
  obtain ⟨s, hs, hX⟩ := mem_biUnion.mp (vars_prod _ h1)
  rw [vars_X, mem_singleton] at hX
  exact h s hs hX.symm

/-- A sum of polynomials free of `X₇` is free of `X₇`. -/
private theorem hlw_notMem_vars_sum {ι : Type*} (I : Finset ι) (P : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, (7 : Fin 8) ∉ (P i).vars) : (7 : Fin 8) ∉ (∑ i ∈ I, P i).vars := by
  intro h7
  obtain ⟨i, hi, h'⟩ := mem_biUnion.mp (vars_sum_subset _ _ h7)
  exact h i hi h'

private theorem hlw_vars_cubPoly (f : Finset (Fin 8) → K) : (7 : Fin 8) ∉ (cubPoly f).vars :=
  hlw_notMem_vars_sum _ _ fun S hS ↦ hlw_notMem_vars_prod _ S id fun s hs h ↦ by
    have := (mem_powersetCard.mp hS).1 hs
    simp only [mem_compl, mem_singleton] at this
    exact this h

private theorem hlw_mirEmb_ne (k : Fin 3) (j : Fin 4) : mirEmb k j ≠ 7 := by
  revert k j; decide

private theorem hlw_vars_mirLin (k : Fin 3) (a : Fin 4 → K) : (7 : Fin 8) ∉ (mirLin k a).vars := by
  refine hlw_notMem_vars_sum _ _ fun j _ ↦ ?_
  have := hlw_notMem_vars_prod (a j) {j} (mirEmb k) fun s _ ↦ hlw_mirEmb_ne k s
  simpa using this

private theorem hlw_vars_compCub (k : Fin 3) (a : Fin 4 → K) :
    (7 : Fin 8) ∉ (compCub k a).vars :=
  hlw_notMem_vars_sum _ _ fun j _ ↦
    hlw_notMem_vars_prod (a j) _ (mirEmb k) fun s _ ↦ hlw_mirEmb_ne k s

private theorem hlw_vars_quadPoly {k : Fin 3} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) : (7 : Fin 8) ∉ (quadPoly q).vars := by
  have h7 : (7 : Fin 8) ∉ mirSet k := by
    simp only [mirSet, mem_image, mem_univ, true_and, not_exists]
    exact hlw_mirEmb_ne k
  refine hlw_notMem_vars_sum _ _ fun s _ ↦ hlw_notMem_vars_sum _ _ fun t _ ↦ ?_
  split_ifs
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have := hlw_notMem_vars_prod (q s t) ({s, t} : Finset (Fin 8)) id
        (by
          intro u hu h
          rcases mem_insert.mp hu with rfl | hu
          · exact h7 (h ▸ hs)
          · rw [mem_singleton.mp hu] at h; exact h7 (h ▸ ht))
      by_cases hst : s = t
      · subst hst; simp_all
      · rwa [prod_pair hst] at this
  · simp

/-- Copy of the private `npf_linPoly_single` (N2ProdFaces). -/
private theorem hlw_linPoly_single (u : Fin 8) (c : K) :
    linPoly (Pi.single u c) = C c * X u := by
  rw [linPoly, Finset.sum_eq_single u]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

private theorem hlw_linPoly_add (a b : Fin 8 → K) : linPoly (a + b) = linPoly a + linPoly b := by
  simp [linPoly, sum_add_distrib, add_mul]

/-- The edge kernel as `linPoly`. -/
private theorem hlw_edgeCub_eq (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) :
    edgeCub e p f = cubPoly f * linPoly (Pi.single e p + Pi.single 7 1) := by
  rw [edgeCub, hlw_linPoly_add, hlw_linPoly_single, hlw_linPoly_single, map_one, one_mul,
    mul_comm]

/-- **Generically agreeing edge quartics with cubic content** (characteristic zero, `ECData` on
both sides, generic agreement of the first form): `edgeCub e p f ~ edgeCub e' p' f'` iff
`ECOrbit e p f e' p' f'`. The pole witness of `u0DeclEquiv_edgeCub_iff` comes from
`exists_mobiusPoleWitness_linKernel`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_edgeCub_iff_of_ga [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECData e p f) (hd' : ECData e' p' f')
    (hGA : GenericAgree (evalP (edgeCub e p f))) :
    U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f')) ↔
      ECOrbit e p f e' p' f' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨he3, hp, hsupp, -, -⟩ := id hd
  have he7 : e ≠ 7 := by rcases he3 with rfl | rfl | rfl <;> decide
  have hMA := polyMA_edgeCub he7 p hsupp
  rw [hlw_edgeCub_eq] at hMA hGA
  have hw := exists_mobiusPoleWitness_linKernel (hlw_vars_cubPoly f) hMA hGA
    ⟨e, he7, by simp [he7, hp]⟩
  rw [← hlw_edgeCub_eq] at hw
  exact u0DeclEquiv_edgeCub_iff hd hd' hw

/-- `faceLin k r` has a nonzero entry off slot `7`. -/
private theorem hlw_faceVec_ne {r : Fin 4 → K} (hr : r 0 ≠ 0) (k : Fin 3) :
    ∃ s, s ≠ 7 ∧ faceVec k r s ≠ 0 := by
  fin_cases k
  · exact ⟨1, by decide, by simpa [faceVec] using hr⟩
  · exact ⟨2, by decide, by simpa [faceVec] using hr⟩
  · exact ⟨3, by decide, by simpa [faceVec] using hr⟩

/-- The witness for a square-linear kernel `faceLin k r · A`. -/
private theorem hlw_sq_witness [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    {A : MvPolynomial (Fin 8) K} (hr : r 0 ≠ 0) (hA : (7 : Fin 8) ∉ A.vars)
    (hMA : PolyMA (faceLin k r * A)) (hGA : GenericAgree (evalP (faceLin k r * A))) :
    ∃ v, MobiusPoleWitness (evalP (faceLin k r * A)) 0 1 v := by
  rw [faceLin, mul_comm] at hMA hGA ⊢
  exact exists_mobiusPoleWitness_linKernel hA hMA hGA (hlw_faceVec_ne hr k)

/-- **Generically agreeing square-linear forms with linear content** (characteristic zero, both
data, generic agreement of `sqLinLin k r a`): `sqLinLin k r a ~ cubCub k' r' a'` iff
`SLCOrbit k r a k' r' a'`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_sqLinLin_cubCub_iff_of_ga [CharZero K] {k k' : Fin 3}
    {r a r' a' : Fin 4 → K} (hd : SLCData r a) (hd' : SLCData r' a')
    (hGA : GenericAgree (evalP (sqLinLin k r a))) :
    U0DeclEquiv (evalP (sqLinLin k r a)) (evalP (cubCub k' r' a')) ↔
      SLCOrbit k r a k' r' a' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  exact u0DeclEquiv_sqLinLin_cubCub_iff hd hd'
    (hlw_sq_witness (hd.1 0) (hlw_vars_mirLin k a) (polyMA_sqLinLin k r a) hGA)

/-- **Generically agreeing square-linear forms with quadratic content** (characteristic zero,
both data, generic agreement of `sqQuadM k r q`): `sqQuadM k r q ~ antiSqQuadM k' r' q'` iff
`SQMOrbit k r q k' r' q'`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_sqQuadM_antiSqQuadM_iff_of_ga [CharZero K] {k k' : Fin 3}
    {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (hd' : SQMData k' r' q')
    (hGA : GenericAgree (evalP (sqQuadM k r q))) :
    U0DeclEquiv (evalP (sqQuadM k r q)) (evalP (antiSqQuadM k' r' q')) ↔
      SQMOrbit k r q k' r' q' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  exact u0DeclEquiv_sqQuadM_antiSqQuadM_iff hd hd'
    (hlw_sq_witness (hd.1 0) (hlw_vars_quadPoly hd.2.2.2.2.1) (polyMA_sqQuadM r hd.2.2.2.2.1) hGA)

/-- **Generically agreeing square-linear forms with cubic content** (characteristic zero, both
data, generic agreement of `sqLinCub k r a`): `sqLinCub k r a ~ cubFaceLin k' r' a'` iff
`SLCOrbit k r a k' r' a'`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_sqLinCub_cubFaceLin_iff_of_ga [CharZero K] {k k' : Fin 3}
    {r a r' a' : Fin 4 → K} (hd : SLCData r a) (hd' : SLCData r' a')
    (hGA : GenericAgree (evalP (sqLinCub k r a))) :
    U0DeclEquiv (evalP (sqLinCub k r a)) (evalP (cubFaceLin k' r' a')) ↔
      SLCOrbit k r a k' r' a' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  exact u0DeclEquiv_sqLinCub_cubFaceLin_iff hd hd'
    (hlw_sq_witness (hd.1 0) (hlw_vars_compCub k a) (polyMA_sqLinCub k r a) hGA)

end Consumers

end

end IntegrableSystems.CubeType.HomRedLinWitness
