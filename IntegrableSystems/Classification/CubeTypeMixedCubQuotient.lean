module

public import IntegrableSystems.Classification.CubeTypeMixedCubContent

/-!
# The declared quotient of arbitrary content times a cubic face form

Let `F = faceCub k r` with all `rᵢ ≠ 0` and let `A` be any multiaffine content on the mirror
square with `A * F` generically agreeing (for `r₀ r₃ = r₁ r₂` this is equivalent to `A` not being
a scalar multiple of the mirror cubic, `MixedCubContent.genericAgree_mixed_cub_product_iff`).
Over any infinite field, off the exceptional stratum, the declared class of `A * F` is the union
of the common orbit of `A * F` and, exactly when `A * F` is sign-homogeneous, the common orbit of
`checkerPoly (A * F) = checkerPoly A * faceCub k (cubSgn r)`.

* Sufficiency: every common Möbius datum has an original pole witness. The solved values of a
  cubic face form are homogeneous of degree one in the initial data, so a generic dilation of a
  regular packet whose nineteen values are nonzero avoids any prescribed pole.
* Necessity: on the diagonal `t ↦ (t, t, t, t)` of its square, the face pullback of `faceCub k r`
  by a constant datum `(a, b, c, d)` is `(r₀ + r₁ + r₂ + r₃) (c t + d) (a t + b)³`. When the sum
  is nonzero, sign-homogeneity of a pullback forces a diagonal or antidiagonal datum (the even
  case is impossible); such data commute with the checkerboard twist.

The exceptional stratum is `r₀ + r₁ + r₂ + r₃ = 0` (under `r₀ r₃ = r₁ r₂` equivalently
`r₀ + r₁ + r₂ + r₃ = 0 ∧ (r₁ + r₃)(r₂ + r₃) = 0`), together with, when `A * F` is
sign-homogeneous, the same condition for the twisted coefficients `cubSgn r`, i.e.
`-r₀ + r₁ + r₂ - r₃ = 0`. On that stratum the face form is invariant under the translations
`X ↦ X / (c X + 1)` and further sign-homogeneous data exist; it is not treated here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedCubQuotient

open Function Finset MvPolynomial
open HomRedSqPull HomRedVertexQuotient MixedVertexTargets MixedVertexComplete
open OddSupportComplete HomRedFactor HomRedSqLinLow MixedPairQuotient MixedCubContent

noncomputable section

variable {K : Type*} [Field K]

/-- The coefficient sum of a cubic face form. -/
def cubSum (r : Fin 4 → K) : K := r 0 + r 1 + r 2 + r 3

/-! ### Basic facts about the square and the mirror square -/

private theorem sqEmb_injective (k : Fin 3) : Injective (sqEmb k) := by
  fin_cases k <;> decide

private theorem mirSet_compl' (k : Fin 3) : mirSet k = (univ.image (sqEmb k))ᶜ := by
  fin_cases k <;> decide

private theorem vars_faceCub_subset {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    (faceCub k r).vars ⊆ univ.image (sqEmb k) := by
  rw [vars_faceCub hr, principalSupport_succ]

private theorem disjoint_faceCub {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hU : A.vars ⊆ mirSet k) :
    ∀ s ∈ (faceCub k r).vars, s ∉ A.vars := by
  intro s hs hm
  have h1 := hU hm
  rw [mirSet_compl'] at h1
  exact mem_compl.mp h1 (vars_faceCub_subset hr hs)

private theorem polyMA_mul_faceCub {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) :
    PolyMA (A * faceCub k r) := by
  by_cases hz : A = 0
  · simp [hz, PolyMA]
  · exact (polyMA_mul_faceCub_iff hr hz).mpr ⟨hA, disjoint_faceCub hr hU⟩

private theorem gen_two_mirSet (k : Fin 3) :
    ∀ s ∈ mirSet k, Symmetry.gen 2 s ∈ mirSet (rhoSq k) := by
  fin_cases k <;> decide

private theorem vars_rename_mirSet {k : Fin 3} {B : MvPolynomial (Fin 8) K}
    (hU : B.vars ⊆ mirSet k) : (rename (Symmetry.gen 2) B).vars ⊆ mirSet (rhoSq k) := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := mem_vars_rename _ _ hs
  exact gen_two_mirSet k s0 (hU hs0)

/-! ### Dilation and the nineteen-pole witness -/

private theorem lowerFace_scale (z : Fin 11 → K) (t : K) (j : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).lowerFace j =
      fun s ↦ t * (initialOfCoords z).lowerFace j s := by
  funext s
  fin_cases j <;> fin_cases s <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords]

private theorem upperFace_mul' {A R : (Fin 8 → K) → K} (hA : ∀ f y, A (update f 7 y) = A f)
    {v : Initial K} (l1 : slope (fun f ↦ A f * R f) v.faceLower₁₂₃ ≠ 0)
    (l2 : slope (fun f ↦ A f * R f) v.faceLower₁₂₄ ≠ 0)
    (l3 : slope (fun f ↦ A f * R f) v.faceLower₁₃₄ ≠ 0)
    (l4 : slope (fun f ↦ A f * R f) v.faceLower₂₃₄ ≠ 0) (u : Fin 4) :
    v.upperFace (fun f ↦ A f * R f) u = v.upperFace R u := by
  have e1 : v.x₁₂₃ (fun f ↦ A f * R f) = v.x₁₂₃ R := solve_mul_of_slope_ne_zero hA l1
  have e2 : v.x₁₂₄ (fun f ↦ A f * R f) = v.x₁₂₄ R := solve_mul_of_slope_ne_zero hA l2
  have e3 : v.x₁₃₄ (fun f ↦ A f * R f) = v.x₁₃₄ R := solve_mul_of_slope_ne_zero hA l3
  have e4 : v.x₂₃₄ (fun f ↦ A f * R f) = v.x₂₃₄ R := solve_mul_of_slope_ne_zero hA l4
  fin_cases u <;>
    simp only [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, e1, e2, e3, e4]

/-- On a regular packet, the nineteen pole values of a content product are those of the
kernel. -/
private theorem poleValues_mul {A R : (Fin 8 → K) → K} (hA : ∀ f y, A (update f 7 y) = A f)
    {v : Initial K} (hv : v.EightSlopeRegular (fun f ↦ A f * R f)) :
    v.poleValues (fun f ↦ A f * R f) = v.poleValues R := by
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hv
  have hU := upperFace_mul' hA l1 l2 l3 l4
  have e1 : v.x₁₂₃ (fun f ↦ A f * R f) = v.x₁₂₃ R := solve_mul_of_slope_ne_zero hA l1
  have e2 : v.x₁₂₄ (fun f ↦ A f * R f) = v.x₁₂₄ R := solve_mul_of_slope_ne_zero hA l2
  have e3 : v.x₁₃₄ (fun f ↦ A f * R f) = v.x₁₃₄ R := solve_mul_of_slope_ne_zero hA l3
  have e4 : v.x₂₃₄ (fun f ↦ A f * R f) = v.x₂₃₄ R := solve_mul_of_slope_ne_zero hA l4
  have t1 : v.top₁ (fun f ↦ A f * R f) = v.top₁ R := by
    have h := solve_mul_of_slope_ne_zero hA u1
    rw [Initial.top₁, h]; exact congrArg (solve R) (hU 0)
  have t2 : v.top₂ (fun f ↦ A f * R f) = v.top₂ R := by
    have h := solve_mul_of_slope_ne_zero hA u2
    rw [Initial.top₂, h]; exact congrArg (solve R) (hU 1)
  have t3 : v.top₃ (fun f ↦ A f * R f) = v.top₃ R := by
    have h := solve_mul_of_slope_ne_zero hA u3
    rw [Initial.top₃, h]; exact congrArg (solve R) (hU 2)
  have t4 : v.top₄ (fun f ↦ A f * R f) = v.top₄ R := by
    have h := solve_mul_of_slope_ne_zero hA u4
    rw [Initial.top₄, h]; exact congrArg (solve R) (hU 3)
  simp only [Initial.poleValues, e1, e2, e3, e4, t1, t2, t3, t4]

private theorem eval_line (A : MvPolynomial (Fin 8) K) (c : Fin 8 → K) (t : K) :
    eval (fun _ : Fin 1 ↦ t) (aeval (fun s ↦ C (c s) * X 0) A) = evalP A (fun s ↦ c s * t) := by
  rw [eval_aeval_eq]
  simp [evalP]

/-- A solved value of a cubic face form is nonzero at a regular face with nonzero entries. -/
theorem solve_faceCub_ne_zero {k : Fin 3} {r : Fin 4 → K} (hr : r 3 ≠ 0) {F : Fin 8 → K}
    (hF : ∀ s, s ≠ 7 → F s ≠ 0) (hs : slope (evalP (faceCub k r)) F ≠ 0) :
    solve (evalP (faceCub k r)) F ≠ 0 := by
  rw [solve_faceCub]
  have hs0 : sqEmb k 0 ≠ 7 := by fin_cases k <;> decide
  have hs1 : sqEmb k 1 ≠ 7 := by fin_cases k <;> decide
  have hs2 : sqEmb k 2 ≠ 7 := by fin_cases k <;> decide
  exact div_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hr (hF _ hs0)) (hF _ hs1)) (hF _ hs2)))
    (by rwa [← slope_faceCub])

private theorem upperFace_ne_zero {k : Fin 3} {r : Fin 4 → K} {z : Fin 11 → K}
    (hz : ∀ k, z k ≠ 0)
    (hx : ∀ j, solve (evalP (faceCub k r)) ((initialOfCoords z).lowerFace j) ≠ 0)
    (u : Fin 4) (s : Fin 8) (hs : s ≠ 7) :
    (initialOfCoords z).upperFace (evalP (faceCub k r)) u s ≠ 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  change (initialOfCoords z).x₁₂₃ (evalP (faceCub k r)) ≠ 0 at h0
  change (initialOfCoords z).x₁₂₄ (evalP (faceCub k r)) ≠ 0 at h1
  change (initialOfCoords z).x₁₃₄ (evalP (faceCub k r)) ≠ 0 at h2
  change (initialOfCoords z).x₂₃₄ (evalP (faceCub k r)) ≠ 0 at h3
  fin_cases u <;> fin_cases s <;>
    simp_all [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, face, initialOfCoords]

/-- **A pole witness for every common Möbius datum.** For nonzero coefficients, any content `B`
on the mirror square with `B * faceCub k r` generically agreeing, and any `(a, c) ≠ (0, 0)`, the
original nineteen-pole witness exists. -/
theorem exists_mobiusPoleWitness_cub [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) {B : MvPolynomial (Fin 8) K} (hU : B.vars ⊆ mirSet k)
    (hG : GenericAgree (evalP (B * faceCub k r))) {a c : K} (hac : a ≠ 0 ∨ c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (B * faceCub k r)) a c v := by
  set Hf := evalP (faceCub k r)
  have h7 : (7 : Fin 8) ∉ B.vars := fun h ↦ HomRedMirrorContent.seven_not_mem_mirSet k (hU h)
  have hB7 : ∀ f y, evalP B (update f 7 y) = evalP B f :=
    evalP_update_seven (by by_contra h0; exact h7 (mem_vars_iff_degreeOf_ne_zero.mpr h0))
  have key : evalP (B * faceCub k r) = fun f ↦ evalP B f * Hf f := evalP_mul B _
  rw [key] at hG ⊢
  obtain ⟨g0, hg0, hgood⟩ := hG
  have hg' : g0 * ∏ k : Fin 11, (X k : MvPolynomial (Fin 11) K) ≠ 0 :=
    mul_ne_zero hg0 (prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg'
  rw [map_mul, map_prod] at hz
  have hzk : ∀ k, z k ≠ 0 := fun k ↦ by
    simpa using (prod_ne_zero_iff.mp (right_ne_zero_of_mul hz)) k (mem_univ k)
  have hreg := (hgood z (left_ne_zero_of_mul hz)).1
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hreg
  set w := initialOfCoords z
  have hlowS : ∀ jj, slope (fun f ↦ evalP B f * Hf f) (w.lowerFace jj) ≠ 0 := by
    intro jj
    fin_cases jj
    exacts [l1, l2, l3, l4]
  have hlow : ∀ jj, evalP B (w.lowerFace jj) ≠ 0 := fun jj ↦ by
    have h := hlowS jj
    rw [slope_mul_of_indep hB7] at h
    exact left_ne_zero_of_mul h
  have hlowH : ∀ jj, slope Hf (w.lowerFace jj) ≠ 0 := fun jj ↦ by
    have h := hlowS jj
    rw [slope_mul_of_indep hB7] at h
    exact right_ne_zero_of_mul h
  have hupS : ∀ u, slope Hf (w.upperFace Hf u) ≠ 0 ∧ evalP B (w.upperFace Hf u) ≠ 0 := by
    intro u
    have h : slope (fun f ↦ evalP B f * Hf f) (w.upperFace (fun f ↦ evalP B f * Hf f) u) ≠ 0 := by
      fin_cases u
      exacts [u1, u2, u3, u4]
    rw [upperFace_mul' hB7 l1 l2 l3 l4, slope_mul_of_indep hB7] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  -- the pole values of the kernel at `z` are nonzero
  have hx : ∀ jj, solve Hf (w.lowerFace jj) ≠ 0 := fun jj ↦
    solve_faceCub_ne_zero (hr 3) (fun s hs ↦ by
      fin_cases jj <;> fin_cases s <;> simp_all [Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, w,
        initialOfCoords]) (hlowH jj)
  have ht : ∀ u, solve Hf (w.upperFace Hf u) ≠ 0 := fun u ↦
    solve_faceCub_ne_zero (hr 3) (fun s hs ↦ upperFace_ne_zero hzk hx u s hs) (hupS u).1
  have hvals : ∀ x ∈ w.poleValues Hf, x ≠ 0 := by
    intro x hx'
    simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hzk _
      | exact hx 0 | exact hx 1 | exact hx 2 | exact hx 3
      | exact ht 0 | exact ht 1 | exact ht 2 | exact ht 3
  -- a dilation parameter keeping regularity and avoiding the pole
  let Rt : MvPolynomial (Fin 1) K := X 0 *
    (∏ jj, aeval (fun s ↦ C (w.lowerFace jj s) * X 0) B) *
    (∏ u, aeval (fun s ↦ C (w.upperFace Hf u s) * X 0) B) *
    ((w.poleValues Hf).map fun x ↦ C a - C (c * x) * X 0).prod
  have hRt : Rt ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0)
      (prod_ne_zero_iff.mpr fun jj _ ↦ ?_)) (prod_ne_zero_iff.mpr fun u _ ↦ ?_)) ?_
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ 1, by rw [eval_line]; simpa using hlow jj⟩
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ 1, by rw [eval_line]; simpa using (hupS u).2⟩
    · refine List.prod_ne_zero fun h ↦ ?_
      obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h
      have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : K))) hx0
      have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : K))) hx0
      simp at h0 h1
      rcases hac with ha | hc
      · exact ha h0
      · exact hvals x hx (by
          have : c * x = 0 := by rw [h0] at h1; linear_combination -h1
          exact (mul_eq_zero.mp this).resolve_left hc)
  obtain ⟨tv, htv⟩ := exists_eval_ne_zero_iff.mpr hRt
  have htf : tv = fun _ ↦ tv 0 := funext fun x ↦ by fin_cases x; rfl
  rw [htf] at htv
  set t := tv 0
  simp only [Rt, map_mul, map_prod, eval_X, map_list_prod, List.map_map] at htv
  have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul htv))
  have hlow_t : ∀ jj, evalP B (fun s ↦ w.lowerFace jj s * t) ≠ 0 := fun jj ↦ by
    have := prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul htv))) jj (mem_univ jj)
    rwa [eval_line] at this
  have hup_t : ∀ u, evalP B (fun s ↦ w.upperFace Hf u s * t) ≠ 0 := fun u ↦ by
    have := prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul htv)) u (mem_univ u)
    rwa [eval_line] at this
  have hpole_t : ∀ x ∈ w.poleValues Hf, a - c * (t * x) ≠ 0 := fun x hx ↦ by
    have h := right_ne_zero_of_mul htv
    intro hzero
    apply h
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨x, hx, ?_⟩
    simp only [Function.comp, map_sub, map_mul, eval_C, eval_X]
    linear_combination hzero
  -- the dilated packet
  set z' : Fin 11 → K := fun k ↦ t * z k
  set v := initialOfCoords z'
  have hlowv : ∀ jj, v.lowerFace jj = fun s ↦ t * w.lowerFace jj s := lowerFace_scale z t
  have hupv : ∀ u, v.upperFace Hf u = fun s ↦ t * w.upperFace Hf u s :=
    upperFace_faceCub_scale k r z ht0
  have sl : ∀ jj, slope (fun f ↦ evalP B f * Hf f) (v.lowerFace jj) ≠ 0 := fun jj ↦ by
    rw [slope_mul_of_indep hB7, hlowv, slope_faceCub_smul]
    refine mul_ne_zero ?_ (mul_ne_zero (pow_ne_zero 2 ht0) (hlowH jj))
    convert hlow_t jj using 2; funext s; ring
  have s1 := sl 0
  have s2 := sl 1
  have s3 := sl 2
  have s4 := sl 3
  change slope _ v.faceLower₁₂₃ ≠ 0 at s1
  change slope _ v.faceLower₁₂₄ ≠ 0 at s2
  change slope _ v.faceLower₁₃₄ ≠ 0 at s3
  change slope _ v.faceLower₂₃₄ ≠ 0 at s4
  have su : ∀ u, slope (fun f ↦ evalP B f * Hf f)
      (v.upperFace (fun f ↦ evalP B f * Hf f) u) ≠ 0 := fun u ↦ by
    rw [upperFace_mul' hB7 s1 s2 s3 s4, slope_mul_of_indep hB7, hupv, slope_faceCub_smul]
    refine mul_ne_zero ?_ (mul_ne_zero (pow_ne_zero 2 ht0) (hupS u).1)
    convert hup_t u using 2; funext s; ring
  have hregv : v.EightSlopeRegular (fun f ↦ evalP B f * Hf f) :=
    ⟨s1, s2, s3, s4, su 0, su 1, su 2, su 3⟩
  refine ⟨v, hregv, fun x hx ↦ ?_⟩
  rw [poleValues_mul hB7 hregv] at hx
  have hpv : v.poleValues Hf = (w.poleValues Hf).map (fun x ↦ t * x) := by
    have e : ∀ jj, solve Hf (v.lowerFace jj) = t * solve Hf (w.lowerFace jj) := fun jj ↦ by
      rw [hlowv]; exact solve_faceCub_smul k r _ ht0
    have e' : ∀ u, solve Hf (v.upperFace Hf u) = t * solve Hf (w.upperFace Hf u) := fun u ↦ by
      rw [hupv]; exact solve_faceCub_smul k r _ ht0
    simp only [Initial.poleValues, List.map_cons, List.map_nil]
    simp only [Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.top₁,
      Initial.top₂, Initial.top₃, Initial.top₄]
    have a0 := e 0
    have a1 := e 1
    have a2 := e 2
    have a3 := e 3
    have b0 := e' 0
    have b1 := e' 1
    have b2 := e' 2
    have b3 := e' 3
    change solve Hf v.faceLower₁₂₃ = t * solve Hf w.faceLower₁₂₃ at a0
    change solve Hf v.faceLower₁₂₄ = t * solve Hf w.faceLower₁₂₄ at a1
    change solve Hf v.faceLower₁₃₄ = t * solve Hf w.faceLower₁₃₄ at a2
    change solve Hf v.faceLower₂₃₄ = t * solve Hf w.faceLower₂₃₄ at a3
    change solve Hf (v.faceUpper₁ Hf) = t * solve Hf (w.faceUpper₁ Hf) at b0
    change solve Hf (v.faceUpper₂ Hf) = t * solve Hf (w.faceUpper₂ Hf) at b1
    change solve Hf (v.faceUpper₃ Hf) = t * solve Hf (w.faceUpper₃ Hf) at b2
    change solve Hf (v.faceUpper₄ Hf) = t * solve Hf (w.faceUpper₄ Hf) at b3
    rw [a0, a1, a2, a3, b0, b1, b2, b3]
    simp [v, w, z', initialOfCoords]
  rw [hpv] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hpole_t y hy

/-! ### Face pullbacks of a cubic face form -/

private theorem facePull_sum {ι : Type*} (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K) :
    facePull U μ (∑ i ∈ I, F i) = ∑ i ∈ I, facePull U μ (F i) := by
  simp only [facePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

private theorem faceCub_mono (k : Fin 3) (r : Fin 4 → K) :
    faceCub k r = ∑ i, monomial (Multiaffine.squarefreeExponent
      ((univ.image (sqEmb k)).erase (sqEmb k i))) (r i) := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← image_erase (sqEmb_injective k), ← mul_one (r i), ← C_mul_monomial,
    ← Multiaffine.prod_X_eq_monomial, prod_image fun x _ y _ h ↦ sqEmb_injective k h, mul_one]

/-- **The face pullback of a cubic face form** on its square. -/
theorem facePull_faceCub (k : Fin 3) (r : Fin 4 → K) (μ : Fin 8 → K × K × K × K) :
    facePull (univ.image (sqEmb k)) μ (faceCub k r) =
      ∑ i, C (r i) * (∏ s ∈ (univ.image (sqEmb k)).erase (sqEmb k i),
        (C (μ s).1 * X s + C (μ s).2.1)) *
        (C (μ (sqEmb k i)).2.2.1 * X (sqEmb k i) + C (μ (sqEmb k i)).2.2.2) := by
  rw [faceCub_mono, facePull_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [facePull_monomial (erase_subset _ _),
    sdiff_erase_self (mem_image_of_mem _ (mem_univ i)), prod_singleton]

/-- On the diagonal of its square, the face pullback of `faceCub k r` by a constant datum is
`(r₀ + r₁ + r₂ + r₃) (c t + d) (a t + b)³`. -/
theorem eval_facePull_faceCub_diag (k : Fin 3) (r : Fin 4 → K) (a b c d t : K) :
    eval (fun _ ↦ t) (facePull (univ.image (sqEmb k)) (fun _ ↦ (a, b, c, d)) (faceCub k r)) =
      cubSum r * ((c * t + d) * (a * t + b) ^ 3) := by
  have hcard : ∀ i, ((univ.image (sqEmb k)).erase (sqEmb k i)).card = 3 := fun i ↦ by
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ i)),
      card_image_of_injective _ (sqEmb_injective k)]
    simp
  rw [facePull_faceCub, map_sum]
  simp only [map_mul, map_prod, map_add, eval_C, eval_X, prod_const, hcard]
  simp only [Fin.sum_univ_four, cubSum]
  ring

/-! ### Sign-homogeneous points of a cubic-face orbit -/

/-- **Sign-homogeneous cubic-face pullbacks** (`r₀ + r₁ + r₂ + r₃ ≠ 0`, `2 ≠ 0`): the datum is
diagonal or antidiagonal. The even case is impossible; in the odd case `b d = a c = 0`. -/
theorem diag_or_antidiag_of_signHom_cub [Infinite K] (h2 : (2 : K) ≠ 0) {k : Fin 3}
    {r : Fin 4 → K} (hR : cubSum r ≠ 0) {a b c d : K} (hg : gdet (a, b, c, d) ≠ 0)
    (hG0 : facePull (univ.image (sqEmb k)) (fun _ ↦ (a, b, c, d)) (faceCub k r) ≠ 0)
    (hs : SignHom (evalP (facePull (univ.image (sqEmb k)) (fun _ ↦ (a, b, c, d))
      (faceCub k r)))) :
    DiagOrAnti (a, b, c, d) := by
  classical
  obtain ⟨ε, hε⟩ := hs
  set G := facePull (univ.image (sqEmb k)) (fun _ ↦ (a, b, c, d)) (faceCub k r)
  have hdet : a * d - b * c ≠ 0 := by simpa [gdet] using hg
  have hε2 : ε = 1 ∨ ε = -1 := by
    obtain ⟨f, hf⟩ := exists_eval_ne_zero_iff.mpr hG0
    have e1 := hε f
    have e2 := hε (fun k ↦ -f k)
    simp only [evalP, neg_neg] at e1 e2
    have : (ε * ε - 1) * eval f G = 0 := by rw [e1] at e2; linear_combination -e2
    have hεε : ε * ε = 1 := by
      have := (mul_eq_zero.mp this).resolve_right hf
      linear_combination this
    exact mul_self_eq_one_iff.mp hεε
  have hP : ∀ t : K, (c * -t + d) * (a * -t + b) ^ 3 = ε * ((c * t + d) * (a * t + b) ^ 3) := by
    intro t
    have h := hε (fun _ ↦ t)
    simp only [evalP, G] at h
    rw [eval_facePull_faceCub_diag, eval_facePull_faceCub_diag] at h
    apply mul_left_cancel₀ hR
    linear_combination h
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [mem_insert, mem_singleton, not_or] at hs
  obtain ⟨hs0, hs1, hsm⟩ := hs
  have hss : s ^ 2 - 1 ≠ 0 := by
    have : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (fun h ↦ hsm (by linear_combination h))
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  rcases hε2 with rfl | rfl
  · exfalso
    have e1 := hP 1
    have es := hP s
    have q1 : 2 * (b ^ 2 * (b * c + 3 * a * d) + a ^ 2 * (a * d + 3 * b * c)) = 0 := by
      linear_combination -e1
    have qs : 2 * s * (b ^ 2 * (b * c + 3 * a * d) + s ^ 2 * (a ^ 2 * (a * d + 3 * b * c))) = 0 := by
      linear_combination -es
    have q1' := (mul_eq_zero.mp q1).resolve_left h2
    have qs' := (mul_eq_zero.mp qs).resolve_left (mul_ne_zero h2 hs0)
    have hw : (s ^ 2 - 1) * (a ^ 2 * (a * d + 3 * b * c)) = 0 := by
      linear_combination qs' - q1'
    have hw' := (mul_eq_zero.mp hw).resolve_left hss
    have hu : b ^ 2 * (b * c + 3 * a * d) = 0 := by linear_combination q1' - hw'
    by_cases ha : a = 0
    · subst ha
      have : b ^ 3 * c = 0 := by linear_combination hu
      rcases mul_eq_zero.mp this with hb | hc
      · exact hdet (by rw [pow_eq_zero_iff (by norm_num)] at hb; simp [hb])
      · exact hdet (by simp [hc])
    by_cases hb : b = 0
    · subst hb
      have : a ^ 3 * d = 0 := by linear_combination hw'
      rcases mul_eq_zero.mp this with ha' | hd
      · exact ha (pow_eq_zero_iff (by norm_num) |>.mp ha')
      · exact hdet (by simp [hd])
    have h1 : b * c + 3 * a * d = 0 :=
      (mul_eq_zero.mp hu).resolve_left (pow_ne_zero 2 hb)
    have h3 : a * d + 3 * b * c = 0 :=
      (mul_eq_zero.mp hw').resolve_left (pow_ne_zero 2 ha)
    have had : 8 * (a * d) = 0 := by linear_combination 3 * h1 - h3
    have had' := (mul_eq_zero.mp had).resolve_left h8
    have hbc : b * c = 0 := by linear_combination h1 - 3 * had'
    exact hdet (by rw [had', hbc, sub_zero])
  · have e0 := hP 0
    have e1 := hP 1
    have es := hP s
    have q0 : 2 * (b ^ 3 * d) = 0 := by linear_combination e0
    have q0' := (mul_eq_zero.mp q0).resolve_left h2
    have q1 : 2 * (3 * a * b * (a * d + b * c) + a ^ 3 * c) = 0 := by
      linear_combination e1 - 2 * q0'
    have qs : 2 * s ^ 2 * (3 * a * b * (a * d + b * c) + s ^ 2 * (a ^ 3 * c)) = 0 := by
      linear_combination es - 2 * q0'
    have q1' := (mul_eq_zero.mp q1).resolve_left h2
    have qs' := (mul_eq_zero.mp qs).resolve_left (mul_ne_zero h2 (pow_ne_zero 2 hs0))
    have hw : (s ^ 2 - 1) * (a ^ 3 * c) = 0 := by linear_combination qs' - q1'
    have hac := (mul_eq_zero.mp hw).resolve_left hss
    rcases mul_eq_zero.mp q0' with hb | hd
    · have hb' : b = 0 := pow_eq_zero_iff (by norm_num) |>.mp hb
      subst hb'
      have ha : a ≠ 0 := fun h ↦ hdet (by simp [h])
      rcases mul_eq_zero.mp hac with ha' | hc
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp ha') ha
      · exact Or.inl ⟨rfl, hc⟩
    · subst hd
      have hc : c ≠ 0 := fun h ↦ hdet (by simp [h])
      rcases mul_eq_zero.mp hac with ha' | hc'
      · exact Or.inr ⟨pow_eq_zero_iff (by norm_num) |>.mp ha', rfl⟩
      · exact absurd hc' hc

/-! ### Branches and the twist step -/

private theorem cubePull_injective {X Y : MvPolynomial (Fin 8) K} (hX : PolyMA X) (hY : PolyMA Y)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (h : cubePull X (fun _ ↦ g) = cubePull Y (fun _ ↦ g)) :
    X = Y := by
  have e : ∀ Z : MvPolynomial (Fin 8) K, PolyMA Z →
      cubePull (cubePull Z (fun _ ↦ g)) (fun _ ↦ gadj g) = C (∏ _k : Fin 8, gdet g) * Z := by
    intro Z hZ
    rw [cubePull_cubePull hZ]
    simp only [gmul_gadj]
    exact cubePull_scalar_all hZ (fun _ ↦ gdet g)
  have hX' := e X hX
  rw [h, e Y hY] at hX'
  have hC : (C (∏ _k : Fin 8, gdet g) : MvPolynomial (Fin 8) K) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact prod_ne_zero_iff.mpr fun _ _ ↦ hg
  exact (mul_left_cancel₀ hC hX').symm

private theorem signHom_of_C_mul {Q : MvPolynomial (Fin 8) K} {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * Q))) : SignHom (evalP Q) := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, fun f ↦ ?_⟩
  have := hε f
  simp only [evalP, map_mul, eval_C] at this ⊢
  apply mul_left_cancel₀ hκ
  linear_combination this

private theorem signHom_of_cond {Q : MvPolynomial (Fin 8) K} (e : Bool)
    (hs : SignHom (evalP (cond e (rename (Symmetry.gen 2) Q) Q))) : SignHom (evalP Q) := by
  cases e
  · exact hs
  · obtain ⟨ε, hε⟩ := hs
    refine ⟨ε, fun f ↦ ?_⟩
    have h := hε (f ∘ Symmetry.gen 2)
    simp only [Bool.cond_true, ← evalP_rename_gen_two] at h
    have hρ : ∀ j : Fin 8, Symmetry.gen 2 (Symmetry.gen 2 j) = j :=
      fun j ↦ Symmetry.genFun_genFun 2 j
    have e1 : ((fun j ↦ -(f ∘ Symmetry.gen 2) j) ∘ Symmetry.gen 2) = fun j ↦ -f j := by
      funext j; simp [hρ]
    have e2 : ((f ∘ Symmetry.gen 2) ∘ Symmetry.gen 2) = f := by
      funext j; simp [hρ]
    rw [e1, e2] at h
    exact h

/-- The source of a branch: `A * faceCub k r` or its checkerboard substitution. -/
def csrc (k : Fin 3) (r : Fin 4 → K) (A : MvPolynomial (Fin 8) K) (s : Bool) :
    MvPolynomial (Fin 8) K :=
  cond s (checkerPoly (A * faceCub k r)) (A * faceCub k r)

theorem checkerPoly_faceCub [Infinite K] (k : Fin 3) (r : Fin 4 → K) :
    checkerPoly (faceCub k r) = faceCub k (cubSgn r) := by
  rw [checkerPoly_eq_cubePull (polyMA_faceCub k r), ← cubePull_checker_faceCub]
  rfl

private theorem cubSgn_ne_zero {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (i : Fin 4) :
    cubSgn r i ≠ 0 := by
  fin_cases i <;> simp [cubSgn, hr]

private theorem cubSum_swap (r : Fin 4 → K) : cubSum (r ∘ Equiv.swap 1 2) = cubSum r := by
  simp only [cubSum, Function.comp, Equiv.swap_apply_def]
  simp
  ring

/-- Every oriented branch source is content on a mirror square times a cubic face form, with
the coefficient sum of `r` (untwisted) or of `cubSgn r` (twisted). -/
private theorem src_form [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) (s e : Bool) :
    ∃ B : MvPolynomial (Fin 8) K, ∃ k' : Fin 3, ∃ r' : Fin 4 → K, PolyMA B ∧
      B.vars ⊆ mirSet k' ∧ (∀ i, r' i ≠ 0) ∧ cubSum r' = cubSum (cond s (cubSgn r) r) ∧
      cond e (rename (Symmetry.gen 2) (csrc k r A s)) (csrc k r A s) = B * faceCub k' r' := by
  have base : ∃ B : MvPolynomial (Fin 8) K, ∃ r' : Fin 4 → K, PolyMA B ∧
      B.vars ⊆ mirSet k ∧ (∀ i, r' i ≠ 0) ∧ cubSum r' = cubSum (cond s (cubSgn r) r) ∧
      csrc k r A s = B * faceCub k r' := by
    cases s
    · exact ⟨A, r, hA, hU, hr, rfl, rfl⟩
    · refine ⟨checkerPoly A, cubSgn r, polyMA_checkerPoly hA,
        (vars_checkerPoly_subset A).trans hU, cubSgn_ne_zero hr, rfl, ?_⟩
      simp only [csrc, Bool.cond_true]
      rw [checkerPoly, map_mul]
      rw [show (aeval fun s ↦ C (checkerboard s) * X s) (faceCub k r) = checkerPoly (faceCub k r)
        from rfl, checkerPoly_faceCub]
      rfl
  obtain ⟨B, r', hB, hBU, hr', hsum, hS⟩ := base
  cases e
  · exact ⟨B, k, r', hB, hBU, hr', hsum, by simpa using hS⟩
  · refine ⟨rename (Symmetry.gen 2) B, rhoSq k, r' ∘ Equiv.swap 1 2, polyMA_rename_gen_two hB,
      vars_rename_mirSet hBU, fun i ↦ hr' _, by rw [cubSum_swap, hsum], ?_⟩
    rw [Bool.cond_true, hS, map_mul, rename_rho_faceCub]

/-- Membership in one of the two branches. -/
def Branch (k : Fin 3) (r : Fin 4 → K) (A P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s : Bool, (s = true → SignHom (evalP (A * faceCub k r))) ∧ ComOrbit (csrc k r A s) P

private theorem polyMA_csrc [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) (s : Bool) :
    PolyMA (csrc k r A s) := by
  have h0 : PolyMA (A * faceCub k r) := polyMA_mul_faceCub hr hA hU
  cases s
  · exact h0
  · exact polyMA_checkerPoly h0

/-- **The twist step.** A twist at a generically agreeing sign-homogeneous point of a branch
lands in a branch (`2 ≠ 0`, coefficient sum nonzero, and twisted coefficient sum nonzero when
`A * faceCub k r` is sign-homogeneous). -/
theorem branch_twist [Infinite K] (h2 : (2 : K) ≠ 0) {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hR : cubSum r ≠ 0)
    {A : MvPolynomial (Fin 8) K}
    (hR' : SignHom (evalP (A * faceCub k r)) → cubSum (cubSgn r) ≠ 0) (hA : PolyMA A)
    (hU : A.vars ⊆ mirSet k) {P P' : MvPolynomial (Fin 8) K} (hB : Branch k r A P)
    (hGP : GenericAgree (evalP P)) (hsP : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) : Branch k r A P' := by
  obtain ⟨s, hs, κ, hκ, e, ⟨a, b, c, d⟩, hg, rfl⟩ := hB
  obtain ⟨B, k', r', hBMA, hBU, hr', hsum, hform⟩ := src_form hr hA hU s e
  set T := cond e (rename (Symmetry.gen 2) (csrc k r A s)) (csrc k r A s) with hT
  have hTMA : PolyMA T := by
    cases e
    · exact polyMA_csrc hr hA hU s
    · exact polyMA_rename_gen_two (polyMA_csrc hr hA hU s)
  have hfac : cubePull (B * faceCub k' r') (fun _ ↦ (a, b, c, d)) =
      facePull (mirSet k') (fun _ ↦ (a, b, c, d)) B *
        facePull (univ.image (sqEmb k')) (fun _ ↦ (a, b, c, d)) (faceCub k' r') := by
    rw [cubePull_mul_of_disjoint hBMA (polyMA_faceCub k' r') hBU (vars_faceCub_subset hr')
      (by rw [mirSet_compl']; exact disjoint_compl_left),
      show (mirSet k' ∪ univ.image (sqEmb k'))ᶜ = ∅ by
        rw [mirSet_compl']; simp, prod_empty, mul_one]
  have hPeq : C κ * cubePull T (fun _ ↦ (a, b, c, d)) =
      C κ * (facePull (mirSet k') (fun _ ↦ (a, b, c, d)) B *
        facePull (univ.image (sqEmb k')) (fun _ ↦ (a, b, c, d)) (faceCub k' r')) := by
    rw [hform, hfac]
  have hP0 := ne_zero_of_genericAgree_evalP hGP
  rw [hPeq] at hP0 hsP
  have hF0 : facePull (mirSet k') (fun _ ↦ (a, b, c, d)) B ≠ 0 :=
    fun h ↦ hP0 (by rw [h, zero_mul, mul_zero])
  have hG0 : facePull (univ.image (sqEmb k')) (fun _ ↦ (a, b, c, d)) (faceCub k' r') ≠ 0 :=
    fun h ↦ hP0 (by rw [h, mul_zero, mul_zero])
  have hsG := signHom_right_of_mul (U := univ.image (sqEmb k'))
    ((vars_facePull_subset _ _ _).trans (by rw [mirSet_compl']))
    (vars_facePull_subset _ _ _) hF0 (signHom_of_C_mul hκ hsP)
  have hR'' : cubSum r' ≠ 0 := by
    rw [hsum]
    cases s
    · exact hR
    · exact hR' (hs rfl)
  have hDA : DiagOrAnti (a, b, c, d) := diag_or_antidiag_of_signHom_cub h2 hR'' hg hG0 hsG
  have hsT : SignHom (evalP T) := by
    rw [← hPeq] at hsP
    exact signHom_of_cubePull_diagOrAnti hTMA hDA hg hκ hsP
  have hck : checkerPoly T =
      cond e (rename (Symmetry.gen 2) (checkerPoly (csrc k r A s))) (checkerPoly (csrc k r A s)) := by
    cases e
    · rfl
    · exact checkerPoly_rename_gen_two _
  have hP' : ComOrbit (checkerPoly (csrc k r A s)) P' := by
    refine ⟨κ, hκ, e, (a, b, c, d), hg, MvPolynomial.funext fun f ↦ ?_⟩
    rw [← hck]
    have hf := congrFun ht f
    have htw := congrFun (twist_cubePull_of_diagOrAnti hTMA hDA) f
    simp only [evalP, twist, map_mul, eval_C] at hf htw ⊢
    rw [hf, htw]
  cases s
  · exact ⟨true, fun _ ↦ signHom_of_cond e hsT, hP'⟩
  · refine ⟨false, fun h ↦ absurd h (by simp), ?_⟩
    simpa [csrc, checkerPoly_checkerPoly] using hP'

/-! ### Assembly -/

private theorem twist_twist (Q : (Fin 8 → K) → K) :
    twist checkerboard (twist checkerboard Q) = Q := by
  funext f
  simp only [twist]
  congr 1
  funext j
  rw [← mul_assoc]
  fin_cases j <;> simp [checkerboard]

private def Link (P₁ P₂ : MvPolynomial (Fin 8) K) : Prop :=
  ComOrbit P₁ P₂ ∨ (SignHom (evalP P₁) ∧ evalP P₂ = twist checkerboard (evalP P₁))

private theorem link_symm {P₁ P₂ : MvPolynomial (Fin 8) K} (hP₁ : PolyMA P₁)
    (h : Link P₁ P₂) : Link P₂ P₁ := by
  rcases h with h | ⟨hs, ht⟩
  · exact Or.inl (comOrbit_symm hP₁ h)
  · refine Or.inr ⟨ht ▸ signHom_twist checkerboard hs, ?_⟩
    rw [ht, twist_twist]

private theorem branch_link [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (hR : cubSum r ≠ 0) {A : MvPolynomial (Fin 8) K}
    (hR' : SignHom (evalP (A * faceCub k r)) → cubSum (cubSgn r) ≠ 0) (hA : PolyMA A)
    (hU : A.vars ⊆ mirSet k) {P₁ P₂ : MvPolynomial (Fin 8) K} (hL : Link P₁ P₂)
    (hG : GenericAgree (evalP P₁)) (hB : Branch k r A P₁) : Branch k r A P₂ := by
  rcases hL with hc | ⟨hs, ht⟩
  · obtain ⟨s, hs, hO⟩ := hB
    exact ⟨s, hs, comOrbit_trans (polyMA_csrc hr hA hU s) hO hc⟩
  · by_cases htwo : (2 : K) = 0
    · have hχ : (checkerboard : Fin 8 → K) = fun _ ↦ 1 := by
        funext j
        have hm : (-1 : K) = 1 := by linear_combination -htwo
        fin_cases j <;> simp [checkerboard, hm]
      have hPP : P₂ = P₁ := MvPolynomial.funext fun f ↦ by
        have := congrFun ht f
        simpa [evalP, twist, hχ] using this
      exact hPP ▸ hB
    · exact branch_twist htwo hr hR hR' hA hU hB hG hs ht

/-- The exact declared class of `A * faceCub k r` off the exceptional stratum. -/
def CubClassRel (k : Fin 3) (r : Fin 4 → K) (A R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s : Bool, (s = true → SignHom (evalP (A * faceCub k r))) ∧ ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool,
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      R = C κ * cubePull (cond e (rename (Symmetry.gen 2) (csrc k r A s)) (csrc k r A s))
        (fun _ ↦ g)

/-- Necessity: every declared target lies in a branch. -/
theorem branch_of_u0DeclEquiv [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (hR : cubSum r ≠ 0) {A R : MvPolynomial (Fin 8) K}
    (hR' : SignHom (evalP (A * faceCub k r)) → cubSum (cubSgn r) ≠ 0) (hA : PolyMA A)
    (hU : A.vars ⊆ mirSet k) (hG : GenericAgree (evalP (A * faceCub k r)))
    (h : U0DeclEquiv (evalP (A * faceCub k r)) (evalP R)) : Branch k r A R := by
  have hS := polyMA_csrc hr hA hU false
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦
    GenericAgree Q ∧ ∃ P, PolyMA P ∧ evalP P = Q ∧ Branch k r A P
  have key : ∀ Q Q', U0DeclEquiv Q Q' → (Φ Q ↔ Φ Q') := by
    intro Q Q' hQ
    induction hQ with
    | rel x y hs =>
      obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
      obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
      have hL : Link P₁ P₂ := comOrbit_or_twist_of_u0DeclStep hP₁ hP₂ hs
      have hGi := genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.rel _ _ hs)
      constructor
      · rintro ⟨hG₁, P, hP, hPx, hB⟩
        have e : P = P₁ := MvPolynomial.funext fun f ↦ congrFun hPx f
        subst e
        exact ⟨hGi.mp hG₁, P₂, hP₂, rfl, branch_link hr hR hR' hA hU hL hG₁ hB⟩
      · rintro ⟨hG₂, P, hP, hPy, hB⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        exact ⟨hGi.mpr hG₂, P₁, hP₁, rfl,
          branch_link hr hR hR' hA hU (link_symm hP₁ hL) hG₂ hB⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨-, P, -, he, hB⟩ := (key _ _ h).mp
    ⟨hG, A * faceCub k r, hS, rfl, false, fun h ↦ absurd h (by simp), comOrbit_refl hS⟩
  have e : P = R := MvPolynomial.funext fun f ↦ congrFun he f
  exact e ▸ hB

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {κ : K} (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)),
    Or.inl ⟨κ, hκ, ?_⟩⟩
  ext f
  simp [evalP]

private theorem declared_rho {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    U0DeclEquiv (evalP P) (evalP (rename (Symmetry.gen 2) P)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP (polyMA_rename_gen_two hP),
    Or.inr (Or.inr (Or.inl (by rw [← evalP_rename_gen_two])))⟩

/-- Sufficiency: every member of `CubClassRel` is reached by original declared steps (no
condition on the coefficient sums). -/
theorem u0DeclEquiv_of_cubClassRel [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ mirSet k)
    (hG : GenericAgree (evalP (A * faceCub k r))) (h : CubClassRel k r A R) :
    U0DeclEquiv (evalP (A * faceCub k r)) (evalP R) := by
  obtain ⟨s, hs, κ, hκ, e, g, hg, rfl⟩ := h
  have hS0 := polyMA_csrc hr hA hU false
  have h1 : U0DeclEquiv (evalP (A * faceCub k r)) (evalP (csrc k r A s)) := by
    cases s
    · exact Relation.EqvGen.refl _
    · obtain ⟨ε, hε⟩ := hs rfl
      obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr (ne_zero_of_genericAgree_evalP hG)
      have hε0 : ε ≠ 0 := by
        intro h0
        have h := hε (fun j ↦ -x j)
        simp only [neg_neg, h0, zero_mul] at h
        exact hx h
      show U0DeclEquiv _ (evalP (checkerPoly (A * faceCub k r)))
      rw [evalP_checkerPoly]
      exact Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hS0,
        multiAffine_twist _ (multiAffine_evalP hS0), Or.inr (Or.inr (Or.inr ⟨rfl, ε, hε0, hε⟩))⟩
  have hSs := polyMA_csrc hr hA hU s
  have hSe : PolyMA (cond e (rename (Symmetry.gen 2) (csrc k r A s)) (csrc k r A s)) := by
    cases e
    · exact hSs
    · exact polyMA_rename_gen_two hSs
  have h2 : U0DeclEquiv (evalP (A * faceCub k r))
      (evalP (cond e (rename (Symmetry.gen 2) (csrc k r A s)) (csrc k r A s))) := by
    cases e
    · exact h1
    · exact Relation.EqvGen.trans _ _ _ h1 (declared_rho hSs)
  obtain ⟨B, k', r', hBMA, hBU, hr', -, hform⟩ := src_form hr hA hU s e
  rw [hform] at h2 hSe ⊢
  have hGY := (genericAgree_iff_of_u0DeclEquiv h2).mp hG
  have hac : g.1 ≠ 0 ∨ g.2.2.1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (by simp [gdet, hcon.1, hcon.2])
  have h4 : U0DeclEquiv (evalP (B * faceCub k' r')) (evalP (cubePull (B * faceCub k' r')
      (fun _ ↦ g))) :=
    Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hSe hg
      (exists_mobiusPoleWitness_cub hr' hBU hGY hac))
  have h5 := declared_scalar (polyMA_cubePull (B * faceCub k' r') (fun _ ↦ g)) hκ
  exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h4 h5)

/-- **The declared quotient of arbitrary content times a cubic face form.** For nonzero
coefficients `r` with nonzero sum `r₀ + r₁ + r₂ + r₃`, any multiaffine `A` on the mirror square
with `A * faceCub k r` generically agreeing, and, when `A * faceCub k r` is sign-homogeneous,
nonzero twisted sum `-r₀ + r₁ + r₂ - r₃`, over any infinite field: a polynomial `R` is declared
equivalent iff `CubClassRel k r A R`. There is no homogeneity or degree hypothesis on `A` and no
target premise. -/
theorem u0DeclEquiv_cub_class_iff [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hR : cubSum r ≠ 0) {A R : MvPolynomial (Fin 8) K}
    (hR' : SignHom (evalP (A * faceCub k r)) → cubSum (cubSgn r) ≠ 0) (hA : PolyMA A)
    (hU : A.vars ⊆ mirSet k) (hG : GenericAgree (evalP (A * faceCub k r))) :
    U0DeclEquiv (evalP (A * faceCub k r)) (evalP R) ↔ CubClassRel k r A R := by
  refine ⟨fun h ↦ ?_, u0DeclEquiv_of_cubClassRel hr hA hU hG⟩
  obtain ⟨s, hs, κ, hκ, e, g, hg, hR⟩ := branch_of_u0DeclEquiv hr hR hR' hA hU hG h
  exact ⟨s, hs, κ, hκ, e, g, hg, hR⟩

/-- The same quotient under the normal-form relation `r₀ r₃ = r₁ r₂`, with generic agreement
replaced by its exact content criterion. -/
theorem u0DeclEquiv_cub_class_iff_of_rel [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2) (hR : cubSum r ≠ 0)
    {A R : MvPolynomial (Fin 8) K}
    (hR' : SignHom (evalP (A * faceCub k r)) → cubSum (cubSgn r) ≠ 0) (hA : PolyMA A)
    (hU : A.vars ⊆ mirSet k) (hc : ∀ c : K, A ≠ C c * compCub k r) :
    U0DeclEquiv (evalP (A * faceCub k r)) (evalP R) ↔ CubClassRel k r A R :=
  u0DeclEquiv_cub_class_iff hr hR hR' hA hU
    ((genericAgree_mixed_cub_product_iff hr hrel hA hU).mpr hc)

end

end IntegrableSystems.CubeType.MixedCubQuotient
