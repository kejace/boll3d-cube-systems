module

public import IntegrableSystems.Classification.CubeTypeMixedVertexComplete
public import IntegrableSystems.Classification.CubeTypeMixedPairContent

/-!
# The declared quotient of arbitrary content times a face pairing

Let `H = homFace l i` with `l ≠ 0, ±1` and let `A` be any multiaffine content off the square of
`H` with `A * H` generically agreeing (equivalently, `A` is not a scalar multiple of the mirror
pairing). Over any infinite field, the declared class of `A * H` is the union of the common
orbit of `A * H` (every invertible common datum) and, exactly when `A * H` is sign-homogeneous,
the common orbit of `checkerPoly (A * H)`.

* Sufficiency: every common Möbius datum has an original pole witness. The solved values of a
  face pairing are homogeneous of degree one in the initial data, so a generic dilation of a
  regular packet avoids any prescribed pole.
* Necessity: a sign-homogeneous common pullback of a face pairing (`l² ≠ 1`) has a diagonal or
  antidiagonal datum; both commute with the checkerboard twist, so a twist only exchanges the
  two branches. At `l = ±1` there are further sign-homogeneous data (`ad + bc = 0`); that
  exceptional stratum is not treated here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedPairQuotient

open Function Finset MvPolynomial
open HomRedSqPull HomRedVertexQuotient MixedVertexTargets MixedVertexComplete
open OddSupportComplete HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ### Dilation of the solved values of a face pairing -/

theorem solve_homFace_smul (l : K) (i : Fin 9) (F : Fin 8 → K) {t : K} (ht : t ≠ 0) :
    solve (evalP (homFace l i)) (fun s ↦ t * F s) = t * solve (evalP (homFace l i)) F := by
  by_cases hp : F (pairTrip i 0).castSucc = 0
  · simp only [solve, slope_homFace, hp, mul_zero, div_zero]
  · rw [solve_homFace l i (by simpa using mul_ne_zero ht hp), solve_homFace l i hp]
    field_simp

theorem solve_homFace_ne_zero {l : K} (hl : l ≠ 0) (i : Fin 9) {F : Fin 8 → K}
    (hF : ∀ s : Fin 8, s ≠ 7 → F s ≠ 0) : solve (evalP (homFace l i)) F ≠ 0 := by
  have h7 : ∀ k : Fin 3, (pairTrip i k).castSucc ≠ (7 : Fin 8) := by
    fin_cases i <;> decide
  rw [solve_homFace l i (hF _ (h7 0))]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hl (hF _ (h7 1))) (hF _ (h7 2))))
    (hF _ (h7 0))

private theorem lowerFace_scale (z : Fin 11 → K) (t : K) (j : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).lowerFace j =
      fun s ↦ t * (initialOfCoords z).lowerFace j s := by
  funext s
  fin_cases j <;> fin_cases s <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords]

private theorem x_scale (l : K) (i : Fin 9) (z : Fin 11 → K) {t : K} (ht : t ≠ 0) (j : Fin 4) :
    solve (evalP (homFace l i)) ((initialOfCoords (fun k ↦ t * z k)).lowerFace j) =
      t * solve (evalP (homFace l i)) ((initialOfCoords z).lowerFace j) := by
  rw [lowerFace_scale]
  exact solve_homFace_smul l i _ ht

theorem upperFace_homFace_scale (l : K) (i : Fin 9) (z : Fin 11 → K) {t : K} (ht : t ≠ 0)
    (u : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).upperFace (evalP (homFace l i)) u =
      fun s ↦ t * (initialOfCoords z).upperFace (evalP (homFace l i)) u s := by
  have h0 := x_scale l i z ht 0
  have h1 := x_scale l i z ht 1
  have h2 := x_scale l i z ht 2
  have h3 := x_scale l i z ht 3
  change (initialOfCoords (fun k ↦ t * z k)).x₁₂₃ (evalP (homFace l i)) =
    t * (initialOfCoords z).x₁₂₃ (evalP (homFace l i)) at h0
  change (initialOfCoords (fun k ↦ t * z k)).x₁₂₄ (evalP (homFace l i)) =
    t * (initialOfCoords z).x₁₂₄ (evalP (homFace l i)) at h1
  change (initialOfCoords (fun k ↦ t * z k)).x₁₃₄ (evalP (homFace l i)) =
    t * (initialOfCoords z).x₁₃₄ (evalP (homFace l i)) at h2
  change (initialOfCoords (fun k ↦ t * z k)).x₂₃₄ (evalP (homFace l i)) =
    t * (initialOfCoords z).x₂₃₄ (evalP (homFace l i)) at h3
  funext s
  fin_cases u <;> fin_cases s <;>
    simp [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, face, h0, h1, h2, h3] <;> simp [initialOfCoords]

private theorem upperFace_ne_zero {l : K} (hl : l ≠ 0) (i : Fin 9) {z : Fin 11 → K}
    (hz : ∀ k, z k ≠ 0) (u : Fin 4) (s : Fin 8) (hs : s ≠ 7) :
    (initialOfCoords z).upperFace (evalP (homFace l i)) u s ≠ 0 := by
  have hx : ∀ j, solve (evalP (homFace l i)) ((initialOfCoords z).lowerFace j) ≠ 0 := fun j ↦
    solve_homFace_ne_zero hl i fun s hs ↦ by
      fin_cases j <;> fin_cases s <;> simp_all [Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  change (initialOfCoords z).x₁₂₃ (evalP (homFace l i)) ≠ 0 at h0
  change (initialOfCoords z).x₁₂₄ (evalP (homFace l i)) ≠ 0 at h1
  change (initialOfCoords z).x₁₃₄ (evalP (homFace l i)) ≠ 0 at h2
  change (initialOfCoords z).x₂₃₄ (evalP (homFace l i)) ≠ 0 at h3
  fin_cases u <;> fin_cases s <;>
    simp_all [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, face, initialOfCoords]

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
face pairing. -/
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

private theorem seven_mem_sqFace (i : Fin 9) : (7 : Fin 8) ∈ sqFace i := by
  fin_cases i <;> decide

private theorem p_ne_seven (i : Fin 9) : (pairTrip i 0).castSucc ≠ (7 : Fin 8) := by
  fin_cases i <;> decide

/-- **A pole witness for every common Möbius datum.** For any multiaffine content `B` off the
square of `homFace l j` (`l ≠ 0`) with `B * homFace l j` generically agreeing, and any
`(a, c) ≠ (0, 0)`, the original nineteen-pole witness exists. -/
theorem exists_mobiusPoleWitness_pair [Infinite K] {l : K} (hl : l ≠ 0) (j : Fin 9)
    {B : MvPolynomial (Fin 8) K} (hU : B.vars ⊆ (sqFace j)ᶜ)
    (hG : GenericAgree (evalP (B * homFace l j))) {a c : K} (hac : a ≠ 0 ∨ c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (B * homFace l j)) a c v := by
  set Hf := evalP (homFace l j)
  have h7 : (7 : Fin 8) ∉ B.vars := fun h ↦ mem_compl.mp (hU h) (seven_mem_sqFace j)
  have hB7 : ∀ f y, evalP B (update f 7 y) = evalP B f :=
    evalP_update_seven (by by_contra h0; exact h7 (mem_vars_iff_degreeOf_ne_zero.mpr h0))
  have key : evalP (B * homFace l j) = fun f ↦ evalP B f * Hf f := evalP_mul B _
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
  have hlow : ∀ jj, evalP B (w.lowerFace jj) ≠ 0 := by
    intro jj
    have h : slope (fun f ↦ evalP B f * Hf f) (w.lowerFace jj) ≠ 0 := by
      fin_cases jj
      exacts [l1, l2, l3, l4]
    rw [slope_mul_of_indep hB7] at h
    exact left_ne_zero_of_mul h
  have hupB : ∀ u, evalP B (w.upperFace Hf u) ≠ 0 := by
    intro u
    have h : slope (fun f ↦ evalP B f * Hf f) (w.upperFace (fun f ↦ evalP B f * Hf f) u) ≠ 0 := by
      fin_cases u
      exacts [u1, u2, u3, u4]
    rw [upperFace_mul' hB7 l1 l2 l3 l4, slope_mul_of_indep hB7] at h
    exact left_ne_zero_of_mul h
  -- the pole values at `z` (those of the face pairing) are nonzero
  have hvals : ∀ x ∈ w.poleValues Hf, x ≠ 0 := by
    have hx : ∀ jj, solve Hf (w.lowerFace jj) ≠ 0 := fun jj ↦
      solve_homFace_ne_zero hl j fun s hs ↦ by
        fin_cases jj <;> fin_cases s <;> simp_all [Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, w,
          initialOfCoords]
    have ht : ∀ u, solve Hf (w.upperFace Hf u) ≠ 0 := fun u ↦
      solve_homFace_ne_zero hl j fun s hs ↦ upperFace_ne_zero hl j hzk u s hs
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
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ 1, by rw [eval_line]; simpa using hupB u⟩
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
    upperFace_homFace_scale l j z ht0
  have sl : ∀ jj, slope (fun f ↦ evalP B f * Hf f) (v.lowerFace jj) ≠ 0 := fun jj ↦ by
    rw [slope_mul_of_indep hB7, slope_homFace, hlowv]
    refine mul_ne_zero ?_ (mul_ne_zero ht0 ?_)
    · convert hlow_t jj using 2; funext s; ring
    · fin_cases jj <;> fin_cases j <;>
        simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, w, initialOfCoords, pairTrip, hzk]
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
    rw [upperFace_mul' hB7 s1 s2 s3 s4, slope_mul_of_indep hB7, slope_homFace, hupv]
    refine mul_ne_zero ?_ (mul_ne_zero ht0 (upperFace_ne_zero hl j hzk u _ (p_ne_seven j)))
    convert hup_t u using 2; funext s; ring
  have hregv : v.EightSlopeRegular (fun f ↦ evalP B f * Hf f) :=
    ⟨s1, s2, s3, s4, su 0, su 1, su 2, su 3⟩
  refine ⟨v, hregv, fun x hx ↦ ?_⟩
  rw [poleValues_mul hB7 hregv] at hx
  have hpv : v.poleValues Hf = (w.poleValues Hf).map (fun x ↦ t * x) := by
    have e : ∀ jj, solve Hf (v.lowerFace jj) = t * solve Hf (w.lowerFace jj) :=
      x_scale l j z ht0
    have e' : ∀ u, solve Hf (v.upperFace Hf u) = t * solve Hf (w.upperFace Hf u) := fun u ↦ by
      rw [hupv]; exact solve_homFace_smul l j _ ht0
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

/-! ### Sign-homogeneous points of a face-pairing orbit -/

private theorem eval_congr_vars {σ : Type*} {A : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun s hs _ ↦ by simpa using h s hs) rfl

/-- A sign-homogeneous product of nonzero factors in disjoint variables has a sign-homogeneous
second factor. -/
theorem signHom_right_of_mul [Infinite K] {F G : MvPolynomial (Fin 8) K} {U : Finset (Fin 8)}
    (hF : F.vars ⊆ Uᶜ) (hG : G.vars ⊆ U) (hF0 : F ≠ 0)
    (h : SignHom (evalP (F * G))) : SignHom (evalP G) := by
  classical
  obtain ⟨ε, hε⟩ := h
  let Fn : MvPolynomial (Fin 8) K := aeval (fun s ↦ -X s) F
  have hFn : ∀ x, eval x Fn = eval (fun s ↦ -x s) F := fun x ↦ by
    rw [eval_aeval_eq]; simp
  have hFn0 : Fn ≠ 0 := by
    obtain ⟨x0, hx0⟩ := exists_eval_ne_zero_iff.mpr hF0
    exact exists_eval_ne_zero_iff.mp ⟨fun s ↦ -x0 s, by rw [hFn]; simpa using hx0⟩
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hF0 hFn0)
  rw [map_mul, hFn] at hx
  refine ⟨ε * eval x F / eval (fun s ↦ -x s) F, fun y ↦ ?_⟩
  let f : Fin 8 → K := fun k ↦ if k ∈ U then y k else x k
  have h1 := hε f
  have eF : eval f F = eval x F := eval_congr_vars fun s hs ↦ by
    have : s ∉ U := mem_compl.mp (hF hs); simp [f, this]
  have eG : eval f G = eval y G := eval_congr_vars fun s hs ↦ by simp [f, hG hs]
  have eF' : eval (fun k ↦ -f k) F = eval (fun s ↦ -x s) F := eval_congr_vars fun s hs ↦ by
    have : s ∉ U := mem_compl.mp (hF hs); simp [f, this]
  have eG' : eval (fun k ↦ -f k) G = eval (fun s ↦ -y s) G := eval_congr_vars fun s hs ↦ by
    simp [f, hG hs]
  simp only [evalP, map_mul, eF, eG, eF', eG'] at h1
  simp only [evalP]
  have hn := right_ne_zero_of_mul hx
  field_simp
  linear_combination h1

private theorem face_distinct (j : Fin 9) :
    sqU j ≠ 7 ∧ sqV j ≠ 7 ∧ sqW j ≠ 7 ∧ sqU j ≠ sqV j ∧ sqU j ≠ sqW j ∧ sqV j ≠ sqW j := by
  fin_cases j <;> decide

/-- The four-slot point used to read off the face pullback of a pairing. -/
private def pt (j : Fin 9) (t1 t2 t3 t4 : K) : Fin 8 → K :=
  update (update (update (update (fun _ ↦ 0) (sqU j) t1) 7 t2) (sqV j) t3) (sqW j) t4

private theorem eval_pt (l : K) (j : Fin 9) (g : K × K × K × K) (t1 t2 t3 t4 : K) :
    MvPolynomial.eval (pt j t1 t2 t3 t4) (facePull (sqFace j) (fun _ ↦ g) (homFace l j)) =
      (g.1 * t1 + g.2.1) * (g.1 * t2 + g.2.1) * ((g.2.2.1 * t3 + g.2.2.2) *
        (g.2.2.1 * t4 + g.2.2.2)) + l * ((g.1 * t3 + g.2.1) * (g.1 * t4 + g.2.1)) *
        ((g.2.2.1 * t1 + g.2.2.2) * (g.2.2.1 * t2 + g.2.2.2)) := by
  obtain ⟨a, b, c, d⟩ := g
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := face_distinct j
  rw [facePull_homFace]
  simp [pt, h1, h4, h5, h6, h2.symm, h3.symm]

private theorem neg_pt (j : Fin 9) (t1 t2 t3 t4 : K) :
    (fun k ↦ -pt j t1 t2 t3 t4 k) = pt j (-t1) (-t2) (-t3) (-t4) := by
  funext k
  simp only [pt, update_apply]
  split_ifs <;> simp

/-- **Sign-homogeneous face-pairing pullbacks** (`l ≠ ±1`, `2 ≠ 0`): the datum is diagonal or
antidiagonal. At `l = ±1` the data with `ad + bc = 0` are further solutions. -/
theorem diag_or_antidiag_of_signHom [Infinite K] (h2 : (2 : K) ≠ 0) {l : K} (hl1 : l ≠ 1) (hlm : l ≠ -1)
    (hl : l ≠ 0) (j : Fin 9) {a b c d : K} (hg : gdet (a, b, c, d) ≠ 0)
    (hG0 : facePull (sqFace j) (fun _ ↦ (a, b, c, d)) (homFace l j) ≠ 0)
    (hs : SignHom (evalP (facePull (sqFace j) (fun _ ↦ (a, b, c, d)) (homFace l j)))) :
    (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) := by
  obtain ⟨ε, hε⟩ := hs
  set G := facePull (sqFace j) (fun _ ↦ (a, b, c, d)) (homFace l j)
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
  have hP : ∀ t1 t2 t3 t4 : K,
      MvPolynomial.eval (pt j (-t1) (-t2) (-t3) (-t4)) G =
        ε * MvPolynomial.eval (pt j t1 t2 t3 t4) G := fun t1 t2 t3 t4 ↦ by
    have := hε (pt j t1 t2 t3 t4)
    simpa only [evalP, neg_pt] using this
  simp only [G, eval_pt] at hP
  rcases hε2 with rfl | rfl
  · have e1 := hP 1 0 0 0
    have e2 := hP 0 0 1 0
    have e3 := hP 1 1 1 0
    have e4 := hP 1 0 1 1
    have d1 : 2 * (b * d * (a * d + l * b * c)) = 0 := by linear_combination -e1
    have d2 : 2 * (b * d * (b * c + l * a * d)) = 0 := by linear_combination -e2
    have d1' := (mul_eq_zero.mp d1).resolve_left h2
    have d2' := (mul_eq_zero.mp d2).resolve_left h2
    have d3 : 2 * (a * c * (a * d + l * b * c)) = 0 := by
      linear_combination -e3 - 4 * d1' - 2 * d2'
    have d4 : 2 * (a * c * (b * c + l * a * d)) = 0 := by
      linear_combination -e4 - 2 * d1' - 4 * d2'
    have d3' := (mul_eq_zero.mp d3).resolve_left h2
    have d4' := (mul_eq_zero.mp d4).resolve_left h2
    by_cases hXY : a * d + l * b * c = 0 ∧ b * c + l * a * d = 0
    · exfalso
      obtain ⟨hX, hY⟩ := hXY
      have h1 : (1 - l) * (1 + l) * (a * d) = 0 := by linear_combination hX - l * hY
      have hl' : (1 - l) * (1 + l) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (Ne.symm hl1)) (fun h ↦ hlm (by linear_combination h))
      have had := (mul_eq_zero.mp h1).resolve_left hl'
      have hbc : b * c = 0 := by
        have : l * (b * c) = 0 := by linear_combination hX - had
        exact (mul_eq_zero.mp this).resolve_left hl
      exact hdet (by rw [had, hbc, sub_zero])
    · have hbd : b * d = 0 ∧ a * c = 0 := by
        rcases not_and_or.mp hXY with hX | hY
        · exact ⟨(mul_eq_zero.mp d1').resolve_right hX, (mul_eq_zero.mp d3').resolve_right hX⟩
        · exact ⟨(mul_eq_zero.mp d2').resolve_right hY, (mul_eq_zero.mp d4').resolve_right hY⟩
      rcases mul_eq_zero.mp hbd.1 with hb | hd
      · subst hb
        have ha : a ≠ 0 := fun h ↦ hdet (by simp [h])
        exact Or.inl ⟨rfl, (mul_eq_zero.mp hbd.2).resolve_left ha⟩
      · subst hd
        have hc : c ≠ 0 := fun h ↦ hdet (by simp [h])
        exact Or.inr ⟨(mul_eq_zero.mp hbd.2).resolve_right hc, rfl⟩
  · exfalso
    have e0 := hP 0 0 0 0
    have e1 := hP 1 1 0 0
    have e2 := hP 0 0 1 1
    have z0 : 2 * ((1 + l) * b ^ 2 * d ^ 2) = 0 := by linear_combination e0
    have z0' := (mul_eq_zero.mp z0).resolve_left h2
    have q1 : 2 * (a ^ 2 * d ^ 2 + l * b ^ 2 * c ^ 2) = 0 := by linear_combination e1 - 2 * z0'
    have q2 : 2 * (b ^ 2 * c ^ 2 + l * a ^ 2 * d ^ 2) = 0 := by linear_combination e2 - 2 * z0'
    have q1' := (mul_eq_zero.mp q1).resolve_left h2
    have q2' := (mul_eq_zero.mp q2).resolve_left h2
    have h1 : (1 - l) * (1 + l) * (a * d) ^ 2 = 0 := by linear_combination q1' - l * q2'
    have hl' : (1 - l) * (1 + l) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Ne.symm hl1)) (fun h ↦ hlm (by linear_combination h))
    have had := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h1).resolve_left hl')
    have hbc : b * c = 0 := by
      have : l * (b * c) ^ 2 = 0 := by linear_combination q1' - (a * d) * had
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hl)
    exact hdet (by rw [had, hbc, sub_zero])

/-! ### Diagonal and antidiagonal data commute with the twist -/

/-- A diagonal or antidiagonal common datum. -/
def DiagOrAnti (g : K × K × K × K) : Prop :=
  (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0)

private theorem prod_checkerboard : (∏ k : Fin 8, (checkerboard k : K)) = 1 := by
  simp [Fin.prod_univ_eight, checkerboard]

theorem twist_cubePull_of_diagOrAnti [Infinite K] {T : MvPolynomial (Fin 8) K} (hT : PolyMA T)
    {g : K × K × K × K} (hg : DiagOrAnti g) :
    twist checkerboard (evalP (cubePull T (fun _ ↦ g))) =
      evalP (cubePull (checkerPoly T) (fun _ ↦ g)) := by
  rw [← evalP_checkerPoly, checkerPoly_eq_cubePull (polyMA_cubePull _ _),
    checkerPoly_eq_cubePull hT, cubePull_cubePull hT (fun _ ↦ g) (fun k ↦ (checkerboard k, 0, 0, 1)),
    cubePull_cubePull hT (fun k ↦ (checkerboard k, 0, 0, 1)) (fun _ ↦ g)]
  obtain ⟨a, b, c, d⟩ := g
  rcases hg with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · simp only at hb hc
    subst hb hc
    congr 2
    funext k
    simp [gmul, mul_comm]
  · simp only at ha hd
    subst ha hd
    have hs : (fun k ↦ gmul ((checkerboard k : K), (0 : K), (0 : K), (1 : K)) (0, b, c, 0)) =
        fun k ↦ gmul (gmul (0, b, c, 0) (checkerboard k, 0, 0, 1))
          (checkerboard k, 0, 0, checkerboard k) := by
      funext k; fin_cases k <;> simp [gmul, checkerboard]
    rw [hs, ← cubePull_cubePull hT (fun k ↦ gmul (0, b, c, 0) (checkerboard k, 0, 0, 1))
      (fun k ↦ (checkerboard k, 0, 0, checkerboard k)), cubePull_scalar_all (polyMA_cubePull _ _),
      prod_checkerboard, C_1, one_mul]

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

/-- Sign-homogeneity descends along a diagonal or antidiagonal pullback. -/
theorem signHom_of_cubePull_diagOrAnti [Infinite K] {T : MvPolynomial (Fin 8) K}
    (hT : PolyMA T) {g : K × K × K × K} (hg : DiagOrAnti g) (hdet : gdet g ≠ 0) {κ : K}
    (hκ : κ ≠ 0) (hs : SignHom (evalP (C κ * cubePull T (fun _ ↦ g))))  :
    SignHom (evalP T) := by
  have hQ : PolyMA (cubePull T (fun _ ↦ g)) := polyMA_cubePull _ _
  obtain ⟨ε, hε⟩ := npull_eq_of_signHom hQ (signHom_of_C_mul hκ hs)
  have hcomm : npull (cubePull T (fun _ ↦ g)) = cubePull (npull T) (fun _ ↦ g) := by
    rw [npull, npull, cubePull_cubePull hT (fun _ ↦ g) (fun _ ↦ (-1, 0, 0, 1)),
      cubePull_cubePull hT (fun _ ↦ (-1, 0, 0, 1)) (fun _ ↦ g)]
    obtain ⟨a, b, c, d⟩ := g
    rcases hg with ⟨hb, hc⟩ | ⟨ha, hd⟩
    · simp only at hb hc
      subst hb hc
      congr 1
      funext k
      simp [gmul, mul_comm]
    · simp only at ha hd
      subst ha hd
      have hs' : (fun _ : Fin 8 ↦ gmul ((-1 : K), (0 : K), (0 : K), (1 : K)) (0, b, c, 0)) =
          fun k ↦ gmul (gmul (0, b, c, 0) (-1, 0, 0, 1)) (-1, 0, 0, -1) := by
        funext k; simp [gmul]
      rw [hs', ← cubePull_cubePull hT (fun _ ↦ gmul (0, b, c, 0) (-1, 0, 0, 1))
        (fun _ ↦ (-1, 0, 0, -1)), cubePull_scalar_all (polyMA_cubePull _ _) (fun _ ↦ -1)]
      norm_num
  have hN : npull T = C ε * T := by
    have h1 : cubePull (npull T) (fun _ ↦ g) = cubePull (C ε * T) (fun _ ↦ g) := by
      rw [← hcomm, hε, cubePull_C_mul]
    exact cubePull_injective (polyMA_cubePull _ _)
      (fun v ↦ (degreeOf_C_mul_le T v ε).trans (hT v)) hdet h1
  refine ⟨ε, fun f ↦ ?_⟩
  have := congrArg (MvPolynomial.eval f) hN
  rw [npull, eval_cubePull_diag hT (-1) one_ne_zero, map_mul, eval_C] at this
  simp only [evalP]
  simpa using this

/-! ### The two branches and the twist step -/

theorem checkerPoly_homFace (l : K) (i : Fin 9) :
    checkerPoly (homFace l i) = C (sqSign i) * homFace l i := by
  fin_cases i <;> simp [checkerPoly, homFace, checkerboard, sqSign] <;> ring

/-- The source of a branch: `A * H` or its checkerboard substitution. -/
def src (l : K) (i : Fin 9) (A : MvPolynomial (Fin 8) K) (s : Bool) : MvPolynomial (Fin 8) K :=
  cond s (checkerPoly (A * homFace l i)) (A * homFace l i)

private theorem rename_form {l : K} (hl : l ≠ 0) {B : MvPolynomial (Fin 8) K} {j : Fin 9}
    (hU : B.vars ⊆ (sqFace j)ᶜ) :
    rename (Symmetry.gen 2) B * homFace l (rhoFace j) =
        rename (Symmetry.gen 2) (B * homFace l j) ∧
      (rename (Symmetry.gen 2) B).vars ⊆ (sqFace (rhoFace j))ᶜ := by
  refine ⟨by rw [map_mul, rename_rho_homFace], fun s hs ↦ mem_compl.mpr fun hsq ↦ ?_⟩
  obtain ⟨s0, hs0, rfl⟩ := mem_vars_rename _ _ hs
  rw [← HomRedPairCover.vars_homFace_eq_sqFace hl, ← rename_rho_homFace] at hsq
  obtain ⟨s1, hs1, he⟩ := mem_vars_rename _ _ hsq
  have := (Symmetry.gen 2).injective he
  subst this
  rw [HomRedPairCover.vars_homFace_eq_sqFace hl] at hs1
  exact mem_compl.mp (hU hs0) hs1

/-- Every oriented branch source is a nonzero scalar times a content off a face pairing. -/
private theorem src_form [Infinite K] {l : K} (hl : l ≠ 0) {i : Fin 9} {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) (s e : Bool) :
    ∃ cc : K, cc ≠ 0 ∧ ∃ B : MvPolynomial (Fin 8) K, ∃ j : Fin 9, PolyMA B ∧
      B.vars ⊆ (sqFace j)ᶜ ∧
      cond e (rename (Symmetry.gen 2) (src l i A s)) (src l i A s) = C cc * (B * homFace l j) := by
  have base : ∃ cc : K, cc ≠ 0 ∧ ∃ B : MvPolynomial (Fin 8) K, PolyMA B ∧
      B.vars ⊆ (sqFace i)ᶜ ∧ src l i A s = C cc * (B * homFace l i) := by
    cases s
    · exact ⟨1, one_ne_zero, A, hA, hU, by simp [src]⟩
    · refine ⟨sqSign i, by fin_cases i <;> simp [sqSign], checkerPoly A, polyMA_checkerPoly hA,
        (vars_checkerPoly_subset A).trans hU, ?_⟩
      simp only [src, Bool.cond_true, checkerPoly, map_mul]
      rw [show (aeval fun s ↦ C (checkerboard s) * X s) (homFace l i) = checkerPoly (homFace l i)
        from rfl, checkerPoly_homFace]
      ring
  obtain ⟨cc, hcc, B, hB, hBU, hS⟩ := base
  cases e
  · exact ⟨cc, hcc, B, i, hB, hBU, by simpa using hS⟩
  · obtain ⟨h1, h2⟩ := rename_form hl hBU
    refine ⟨cc, hcc, rename (Symmetry.gen 2) B, rhoFace i, polyMA_rename_gen_two hB, h2, ?_⟩
    rw [Bool.cond_true, hS, map_mul, rename_C, h1]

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

/-- Membership in one of the two branches. -/
def Branch (l : K) (i : Fin 9) (A P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s : Bool, (s = true → SignHom (evalP (A * homFace l i))) ∧ ComOrbit (src l i A s) P

private theorem polyMA_src [Infinite K] {l : K} (hl : l ≠ 0) {i : Fin 9} {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) (s : Bool) : PolyMA (src l i A s) := by
  have hdis : ∀ t ∈ (homFace l i).vars, t ∉ A.vars :=
    fun t ht hm ↦ mem_compl.mp (hU hm) (vars_homFace_subset l i ht)
  have h0 : PolyMA (A * homFace l i) := by
    by_cases hz : A = 0
    · simp [hz, PolyMA]
    · exact (polyMA_mul_homFace_iff hl i hz).mpr ⟨hA, hdis⟩
  cases s
  · exact h0
  · exact polyMA_checkerPoly h0

/-- **The twist step.** A twist at a generically agreeing sign-homogeneous point of a branch
lands in a branch (`l ≠ 0, ±1`, `2 ≠ 0`). -/
theorem branch_twist [Infinite K] (h2 : (2 : K) ≠ 0) {l : K} (hl : l ≠ 0) (hl1 : l ≠ 1)
    (hlm : l ≠ -1) {i : Fin 9} {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ (sqFace i)ᶜ) {P P' : MvPolynomial (Fin 8) K} (hB : Branch l i A P)
    (hGP : GenericAgree (evalP P)) (hsP : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) : Branch l i A P' := by
  obtain ⟨s, hs, κ, hκ, e, ⟨a, b, c, d⟩, hg, rfl⟩ := hB
  obtain ⟨cc, hcc, B, j, hBMA, hBU, hform⟩ := src_form hl hA hU s e
  set T := cond e (rename (Symmetry.gen 2) (src l i A s)) (src l i A s) with hT
  have hTMA : PolyMA T := by
    cases e
    · exact polyMA_src hl hA hU s
    · exact polyMA_rename_gen_two (polyMA_src hl hA hU s)
  have hHMA : PolyMA (homFace l j) := fun v ↦ by
    have := (polyMA_mul_homFace_iff hl j (one_ne_zero (α := MvPolynomial (Fin 8) K))).mpr
      ⟨fun w ↦ by simp, fun s _ ↦ by simp⟩ v
    simpa using this
  have hfac : cubePull (B * homFace l j) (fun _ ↦ (a, b, c, d)) =
      facePull (sqFace j)ᶜ (fun _ ↦ (a, b, c, d)) B *
        facePull (sqFace j) (fun _ ↦ (a, b, c, d)) (homFace l j) := by
    rw [cubePull_mul_of_disjoint hBMA hHMA hBU (vars_homFace_subset l j) disjoint_compl_left,
      show ((sqFace j)ᶜ ∪ sqFace j : Finset (Fin 8))ᶜ = ∅ by simp, prod_empty, mul_one]
  have hPeq : C κ * cubePull T (fun _ ↦ (a, b, c, d)) =
      C (κ * cc) * (facePull (sqFace j)ᶜ (fun _ ↦ (a, b, c, d)) B *
        facePull (sqFace j) (fun _ ↦ (a, b, c, d)) (homFace l j)) := by
    rw [hform, cubePull_C_mul, hfac, C_mul, mul_assoc]
  have hP0 := ne_zero_of_genericAgree_evalP hGP
  rw [hPeq] at hP0 hsP
  have hF0 : facePull (sqFace j)ᶜ (fun _ ↦ (a, b, c, d)) B ≠ 0 :=
    fun h ↦ hP0 (by rw [h, zero_mul, mul_zero])
  have hG0 : facePull (sqFace j) (fun _ ↦ (a, b, c, d)) (homFace l j) ≠ 0 :=
    fun h ↦ hP0 (by rw [h, mul_zero, mul_zero])
  have hsG := signHom_right_of_mul (U := sqFace j) (vars_facePull_subset _ _ _)
    (vars_facePull_subset _ _ _) hF0 (signHom_of_C_mul (mul_ne_zero hκ hcc) hsP)
  have hDA : DiagOrAnti (a, b, c, d) := diag_or_antidiag_of_signHom h2 hl1 hlm hl j hg hG0 hsG
  have hsT : SignHom (evalP T) := by
    rw [← hPeq] at hsP
    exact signHom_of_cubePull_diagOrAnti hTMA hDA hg hκ hsP
  have hck : checkerPoly T =
      cond e (rename (Symmetry.gen 2) (checkerPoly (src l i A s))) (checkerPoly (src l i A s)) := by
    cases e
    · rfl
    · exact checkerPoly_rename_gen_two _
  have hP' : ComOrbit (checkerPoly (src l i A s)) P' := by
    refine ⟨κ, hκ, e, (a, b, c, d), hg, MvPolynomial.funext fun f ↦ ?_⟩
    rw [← hck]
    have hf := congrFun ht f
    have htw := congrFun (twist_cubePull_of_diagOrAnti hTMA hDA) f
    simp only [evalP, twist, map_mul, eval_C] at hf htw ⊢
    rw [hf, htw]
  have hS0 : PolyMA (A * homFace l i) := polyMA_src hl hA hU false
  cases s
  · exact ⟨true, fun _ ↦ signHom_of_cond e hsT, hP'⟩
  · refine ⟨false, fun h ↦ absurd h (by simp), ?_⟩
    simpa [src, checkerPoly_checkerPoly] using hP'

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

private theorem branch_link [Infinite K] {l : K} (hl : l ≠ 0) (hl1 : l ≠ 1) (hlm : l ≠ -1)
    {i : Fin 9} {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ)
    {P₁ P₂ : MvPolynomial (Fin 8) K} (hL : Link P₁ P₂) (hG : GenericAgree (evalP P₁))
    (hB : Branch l i A P₁) : Branch l i A P₂ := by
  rcases hL with hc | ⟨hs, ht⟩
  · obtain ⟨s, hs, hO⟩ := hB
    exact ⟨s, hs, comOrbit_trans (polyMA_src hl hA hU s) hO hc⟩
  · by_cases htwo : (2 : K) = 0
    · have hχ : (checkerboard : Fin 8 → K) = fun _ ↦ 1 := by
        funext j
        have hm : (-1 : K) = 1 := by linear_combination -htwo
        fin_cases j <;> simp [checkerboard, hm]
      have hPP : P₂ = P₁ := MvPolynomial.funext fun f ↦ by
        have := congrFun ht f
        simpa [evalP, twist, hχ] using this
      exact hPP ▸ hB
    · exact branch_twist htwo hl hl1 hlm hA hU hB hG hs ht

/-- The exact declared class of `A * homFace l i` (`l ≠ 0, ±1`). -/
def PairClassRel (l : K) (i : Fin 9) (A R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s : Bool, (s = true → SignHom (evalP (A * homFace l i))) ∧ ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool,
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      R = C κ * cubePull (cond e (rename (Symmetry.gen 2) (src l i A s)) (src l i A s))
        (fun _ ↦ g)

/-- Necessity: every declared target lies in a branch. -/
theorem branch_of_u0DeclEquiv [Infinite K] {l : K} (hl : l ≠ 0) (hl1 : l ≠ 1) (hlm : l ≠ -1)
    {i : Fin 9} {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ)
    (hG : GenericAgree (evalP (A * homFace l i)))
    (h : U0DeclEquiv (evalP (A * homFace l i)) (evalP R)) : Branch l i A R := by
  have hS := polyMA_src hl hA hU false
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦
    GenericAgree Q ∧ ∃ P, PolyMA P ∧ evalP P = Q ∧ Branch l i A P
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
        exact ⟨hGi.mp hG₁, P₂, hP₂, rfl, branch_link hl hl1 hlm hA hU hL hG₁ hB⟩
      · rintro ⟨hG₂, P, hP, hPy, hB⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        exact ⟨hGi.mpr hG₂, P₁, hP₁, rfl,
          branch_link hl hl1 hlm hA hU (link_symm hP₁ hL) hG₂ hB⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨-, P, -, he, hB⟩ := (key _ _ h).mp
    ⟨hG, A * homFace l i, hS, rfl, false, fun h ↦ absurd h (by simp), comOrbit_refl hS⟩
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

/-- Sufficiency: every member of `PairClassRel` is reached by original declared steps. -/
theorem u0DeclEquiv_of_pairClassRel [Infinite K] {l : K} (hl : l ≠ 0) {i : Fin 9}
    {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ)
    (hG : GenericAgree (evalP (A * homFace l i))) (h : PairClassRel l i A R) :
    U0DeclEquiv (evalP (A * homFace l i)) (evalP R) := by
  obtain ⟨s, hs, κ, hκ, e, g, hg, rfl⟩ := h
  have hS0 := polyMA_src hl hA hU false
  have h1 : U0DeclEquiv (evalP (A * homFace l i)) (evalP (src l i A s)) := by
    cases s
    · exact Relation.EqvGen.refl _
    · obtain ⟨ε, hε⟩ := hs rfl
      obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr (ne_zero_of_genericAgree_evalP hG)
      have hε0 : ε ≠ 0 := by
        intro h0
        have h := hε (fun j ↦ -x j)
        simp only [neg_neg, h0, zero_mul] at h
        exact hx h
      show U0DeclEquiv _ (evalP (checkerPoly (A * homFace l i)))
      rw [evalP_checkerPoly]
      exact Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hS0,
        multiAffine_twist _ (multiAffine_evalP hS0), Or.inr (Or.inr (Or.inr ⟨rfl, ε, hε0, hε⟩))⟩
  have hSs := polyMA_src hl hA hU s
  have h2 : U0DeclEquiv (evalP (A * homFace l i))
      (evalP (cond e (rename (Symmetry.gen 2) (src l i A s)) (src l i A s))) := by
    cases e
    · exact h1
    · exact Relation.EqvGen.trans _ _ _ h1 (declared_rho hSs)
  obtain ⟨cc, hcc, B, j, hBMA, hBU, hform⟩ := src_form hl hA hU s e
  rw [hform] at h2 ⊢
  have hY : PolyMA (B * homFace l j) := by
    have hT : PolyMA (C cc * (B * homFace l j)) := by
      rw [← hform]
      cases e
      · exact hSs
      · exact polyMA_rename_gen_two hSs
    intro v
    have e' : B * homFace l j = C cc⁻¹ * (C cc * (B * homFace l j)) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hcc, C_1, one_mul]
    rw [e']
    exact (degreeOf_C_mul_le _ v _).trans (hT v)
  have h3 : U0DeclEquiv (evalP (A * homFace l i)) (evalP (B * homFace l j)) := by
    have hsc := declared_scalar hY hcc
    exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ hsc)
  have hGY := (genericAgree_iff_of_u0DeclEquiv h3).mp hG
  have hac : g.1 ≠ 0 ∨ g.2.2.1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (by simp [gdet, hcon.1, hcon.2])
  have h4 : U0DeclEquiv (evalP (B * homFace l j)) (evalP (cubePull (B * homFace l j)
      (fun _ ↦ g))) :=
    Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hY hg
      (exists_mobiusPoleWitness_pair hl j hBU hGY hac))
  have h5 := declared_scalar (polyMA_cubePull (B * homFace l j) (fun _ ↦ g))
    (mul_ne_zero hκ hcc)
  rw [cubePull_C_mul, ← mul_assoc, ← C_mul]
  exact Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.trans _ _ _ h4 h5)

/-- **The declared quotient of arbitrary content times a face pairing.** For `l ≠ 0, 1, -1`,
any multiaffine `A` off the square of `homFace l i` with `A * homFace l i` generically agreeing
(equivalently `A` is not a scalar multiple of `compPair l i`), over any infinite field: a
polynomial `R` is declared equivalent iff `PairClassRel l i A R`. There is no homogeneity or
degree hypothesis on `A` and no target premise. -/
theorem u0DeclEquiv_pair_class_iff [Infinite K] {l : K} (hl : l ≠ 0) (hl1 : l ≠ 1)
    (hlm : l ≠ -1) {i : Fin 9} {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ (sqFace i)ᶜ) (hG : GenericAgree (evalP (A * homFace l i))) :
    U0DeclEquiv (evalP (A * homFace l i)) (evalP R) ↔ PairClassRel l i A R := by
  refine ⟨fun h ↦ ?_, u0DeclEquiv_of_pairClassRel hl hA hU hG⟩
  obtain ⟨s, hs, κ, hκ, e, g, hg, hR⟩ := branch_of_u0DeclEquiv hl hl1 hlm hA hU hG h
  exact ⟨s, hs, κ, hκ, e, g, hg, hR⟩

end

end IntegrableSystems.CubeType.MixedPairQuotient
