module

public import IntegrableSystems.Classification.CubeTypeMixedEdgeCollision
public import IntegrableSystems.Classification.CubeTypeMixedPairQuotient

/-!
# The declared quotient of arbitrary content times an edge kernel

Let `E = bareEdge e p = p X_e + X₇` with `e ∈ {4, 5, 6}` and `p ≠ 0, ±1`, and let `A` be any
multiaffine content off `{e, 7}` with `A * E` generically agreeing (equivalently, by
`MixedEdgeCollision.genericAgree_edge_product_iff_collision`, `A ≠ 0` and `A` avoids the four
collision ideals). Over any infinite field, the declared class of `A * E` is the union of the
common orbit of `A * E` and, exactly when `A * E` is sign-homogeneous, the common orbit of
`checkerPoly (A * E) = -(checkerPoly A * bareEdge e (-p))`.

* Sufficiency: every common Möbius datum has an original pole witness. The kernel has slope `1`
  and solved value `-p F_e`, homogeneous of degree one, so a generic dilation of a regular packet
  with nonzero coordinates avoids any prescribed pole.
* Necessity: the face pullback of `E` on `{e, 7}` by a constant datum `(a, b, c, d)` is
  `p (a X_e + b)(c X₇ + d) + (a X₇ + b)(c X_e + d)`. For `p ≠ ±1` and `2 ≠ 0`, sign-homogeneity
  forces a diagonal or antidiagonal datum (the even case is impossible; in the odd case
  `b d = a c = 0`). Such data commute with the checkerboard twist.

At `p = 1` the even case also admits `a d + b c = 0`, and at `p = -1` every datum pulls the
kernel back to `(a d - b c) (X₇ - X_e)`, so every face pullback is sign-homogeneous; those two
strata are not treated here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedEdgeQuotient

open Function Finset MvPolynomial
open HomRedSqPull HomRedVertexQuotient MixedVertexTargets MixedVertexComplete
open OddSupportComplete HomRedFactor MixedPairQuotient HomRedEdgeBare MixedEdgeCollision

noncomputable section

variable {K : Type*} [Field K]

/-! ### Basic facts -/

private theorem ne_seven {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem vars_bareEdge_subset (e : Fin 8) (p : K) :
    (bareEdge e p).vars ⊆ ({e, 7} : Finset (Fin 8)) := by
  refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
  · refine (vars_mul _ _).trans (union_subset ?_ ?_) <;> simp
  · simp

private theorem polyMA_mul_bareEdge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ) :
    PolyMA (A * bareEdge e p) :=
  polyMA_mul_of_disjoint hA (polyMA_bareEdge (ne_seven he) p) hU (vars_bareEdge_subset e p)
    disjoint_compl_left

theorem slope_bareEdge {e : Fin 8} (he : e ≠ 7) (p : K) (F : Fin 8 → K) :
    slope (evalP (bareEdge e p)) F = 1 := by
  simp [slope, bareEdge, evalP, update_of_ne he]

theorem solve_bareEdge {e : Fin 8} (he : e ≠ 7) (p : K) (F : Fin 8 → K) :
    solve (evalP (bareEdge e p)) F = -(p * F e) := by
  rw [solve, slope_bareEdge he]
  simp [bareEdge, evalP, update_of_ne he]

private theorem seven_mem {e : Fin 8} : (7 : Fin 8) ∈ ({e, 7} : Finset (Fin 8)) := by simp

/-! ### Dilation and the nineteen-pole witness -/

private theorem lowerFace_scale (z : Fin 11 → K) (t : K) (j : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).lowerFace j =
      fun s ↦ t * (initialOfCoords z).lowerFace j s := by
  funext s
  fin_cases j <;> fin_cases s <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords]

private theorem upperFace_scale {Q : (Fin 8 → K) → K}
    (hQ : ∀ (F : Fin 8 → K) (t : K), t ≠ 0 → solve Q (fun s ↦ t * F s) = t * solve Q F)
    (z : Fin 11 → K) {t : K} (ht : t ≠ 0) (u : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).upperFace Q u =
      fun s ↦ t * (initialOfCoords z).upperFace Q u s := by
  have hx : ∀ j, solve Q ((initialOfCoords (fun k ↦ t * z k)).lowerFace j) =
      t * solve Q ((initialOfCoords z).lowerFace j) := fun j ↦ by
    rw [lowerFace_scale]; exact hQ _ t ht
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  change (initialOfCoords (fun k ↦ t * z k)).x₁₂₃ Q = t * (initialOfCoords z).x₁₂₃ Q at h0
  change (initialOfCoords (fun k ↦ t * z k)).x₁₂₄ Q = t * (initialOfCoords z).x₁₂₄ Q at h1
  change (initialOfCoords (fun k ↦ t * z k)).x₁₃₄ Q = t * (initialOfCoords z).x₁₃₄ Q at h2
  change (initialOfCoords (fun k ↦ t * z k)).x₂₃₄ Q = t * (initialOfCoords z).x₂₃₄ Q at h3
  funext s
  fin_cases u <;> fin_cases s <;>
    simp [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, face, h0, h1, h2, h3] <;> simp [initialOfCoords]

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

private theorem upperFace_ne_zero {Q : (Fin 8 → K) → K} {z : Fin 11 → K} (hz : ∀ k, z k ≠ 0)
    (hx : ∀ j, solve Q ((initialOfCoords z).lowerFace j) ≠ 0) (u : Fin 4) (s : Fin 8)
    (hs : s ≠ 7) : (initialOfCoords z).upperFace Q u s ≠ 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  change (initialOfCoords z).x₁₂₃ Q ≠ 0 at h0
  change (initialOfCoords z).x₁₂₄ Q ≠ 0 at h1
  change (initialOfCoords z).x₁₃₄ Q ≠ 0 at h2
  change (initialOfCoords z).x₂₃₄ Q ≠ 0 at h3
  fin_cases u <;> fin_cases s <;>
    simp_all [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, face, initialOfCoords]

/-- **A pole witness for every common Möbius datum.** For `e ∈ {4, 5, 6}`, `p ≠ 0`, any content
`B` off `{e, 7}` with `B * bareEdge e p` generically agreeing, and any `(a, c) ≠ (0, 0)`, the
original nineteen-pole witness exists. -/
theorem exists_mobiusPoleWitness_edge [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {p : K} (hp : p ≠ 0) {B : MvPolynomial (Fin 8) K} (hU : B.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ)
    (hG : GenericAgree (evalP (B * bareEdge e p))) {a c : K} (hac : a ≠ 0 ∨ c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (B * bareEdge e p)) a c v := by
  have he7 := ne_seven he
  set Hf := evalP (bareEdge e p)
  have h7 : (7 : Fin 8) ∉ B.vars := fun h ↦ mem_compl.mp (hU h) seven_mem
  have hB7 : ∀ f y, evalP B (update f 7 y) = evalP B f :=
    evalP_update_seven (by by_contra h0; exact h7 (mem_vars_iff_degreeOf_ne_zero.mpr h0))
  have key : evalP (B * bareEdge e p) = fun f ↦ evalP B f * Hf f := evalP_mul B _
  have hsl : ∀ F, slope Hf F = 1 := slope_bareEdge he7 p
  have hsm : ∀ (F : Fin 8 → K) (t : K), t ≠ 0 → solve Hf (fun s ↦ t * F s) = t * solve Hf F :=
    fun F t _ ↦ by rw [solve_bareEdge he7, solve_bareEdge he7]; ring
  have hsne : ∀ F : Fin 8 → K, (∀ s, s ≠ 7 → F s ≠ 0) → solve Hf F ≠ 0 := fun F hF ↦ by
    rw [solve_bareEdge he7]; exact neg_ne_zero.mpr (mul_ne_zero hp (hF e he7))
  rw [key] at hG ⊢
  clear_value Hf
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
  have hx : ∀ jj, solve Hf (w.lowerFace jj) ≠ 0 := fun jj ↦
    hsne _ fun s hs ↦ by
      fin_cases jj <;> fin_cases s <;> simp_all [Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, w,
        initialOfCoords]
  have ht : ∀ u, solve Hf (w.upperFace Hf u) ≠ 0 := fun u ↦
    hsne _ fun s hs ↦ upperFace_ne_zero hzk hx u s hs
  have hvals : ∀ x ∈ w.poleValues Hf, x ≠ 0 := by
    intro x hx'
    simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hzk _
      | exact hx 0 | exact hx 1 | exact hx 2 | exact hx 3
      | exact ht 0 | exact ht 1 | exact ht 2 | exact ht 3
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
  set z' : Fin 11 → K := fun k ↦ t * z k
  set v := initialOfCoords z'
  have hlowv : ∀ jj, v.lowerFace jj = fun s ↦ t * w.lowerFace jj s := lowerFace_scale z t
  have hupv : ∀ u, v.upperFace Hf u = fun s ↦ t * w.upperFace Hf u s :=
    upperFace_scale hsm z ht0
  have sl : ∀ jj, slope (fun f ↦ evalP B f * Hf f) (v.lowerFace jj) ≠ 0 := fun jj ↦ by
    rw [slope_mul_of_indep hB7, hsl, mul_one, hlowv]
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
    rw [upperFace_mul' hB7 s1 s2 s3 s4, slope_mul_of_indep hB7, hsl, mul_one, hupv]
    convert hup_t u using 2; funext s; ring
  have hregv : v.EightSlopeRegular (fun f ↦ evalP B f * Hf f) :=
    ⟨s1, s2, s3, s4, su 0, su 1, su 2, su 3⟩
  refine ⟨v, hregv, fun x hx ↦ ?_⟩
  rw [poleValues_mul hB7 hregv] at hx
  have hpv : v.poleValues Hf = (w.poleValues Hf).map (fun x ↦ t * x) := by
    have e0 : ∀ jj, solve Hf (v.lowerFace jj) = t * solve Hf (w.lowerFace jj) := fun jj ↦ by
      rw [hlowv]; exact hsm _ t ht0
    have e' : ∀ u, solve Hf (v.upperFace Hf u) = t * solve Hf (w.upperFace Hf u) := fun u ↦ by
      rw [hupv]; exact hsm _ t ht0
    simp only [Initial.poleValues, List.map_cons, List.map_nil]
    simp only [Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.top₁,
      Initial.top₂, Initial.top₃, Initial.top₄]
    have a0 := e0 0
    have a1 := e0 1
    have a2 := e0 2
    have a3 := e0 3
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

/-! ### Face pullbacks of the edge kernel -/

private theorem coeff_add' (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem facePull_add (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (F G : MvPolynomial (Fin 8) K) :
    facePull U μ (F + G) = facePull U μ F + facePull U μ G := by
  simp only [facePull, coeff_add', map_add, add_mul, sum_add_distrib]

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

/-- **The face pullback of the edge kernel** on `{e, 7}` by a constant datum. -/
theorem facePull_bareEdge {e : Fin 8} (he : e ≠ 7) (p a b c d : K) :
    facePull ({e, 7} : Finset (Fin 8)) (fun _ ↦ (a, b, c, d)) (bareEdge e p) =
      C p * (C a * X e + C b) * (C c * X 7 + C d) + (C a * X 7 + C b) * (C c * X e + C d) := by
  have hX : ∀ s : Fin 8, (X s : MvPolynomial (Fin 8) K) =
      monomial (Multiaffine.squarefreeExponent {s}) 1 := fun s ↦ by
    rw [← Multiaffine.prod_X_eq_monomial, prod_singleton]
  have hm : bareEdge e p = monomial (Multiaffine.squarefreeExponent {e}) p +
      monomial (Multiaffine.squarefreeExponent {7}) 1 := by
    rw [bareEdge, hX e, hX 7, C_mul_monomial, mul_one]
  have h1 : ({e, 7} : Finset (Fin 8)) \ {e} = {7} := by
    ext s; by_cases hs : s = e <;> simp_all [eq_comm]
  have h2 : ({e, 7} : Finset (Fin 8)) \ {7} = {e} := by ext s; simp [he]
  rw [hm, facePull_add, facePull_monomial (by simp), facePull_monomial (by simp), h1, h2]
  simp only [prod_singleton, C_1, one_mul]

private def pt (x y : K) : Fin 8 → K := fun s ↦ if s = 7 then y else x

private theorem neg_pt (x y : K) : (fun s ↦ -pt x y s) = pt (-x) (-y) := by
  funext s; simp only [pt]; split_ifs <;> rfl

private theorem eval_pt {e : Fin 8} (he : e ≠ 7) (p a b c d x y : K) :
    eval (pt x y) (facePull ({e, 7} : Finset (Fin 8)) (fun _ ↦ (a, b, c, d)) (bareEdge e p)) =
      p * (a * x + b) * (c * y + d) + (a * y + b) * (c * x + d) := by
  rw [facePull_bareEdge he]
  simp [pt, he]

/-- **Sign-homogeneous edge pullbacks** (`p ≠ ±1`, `2 ≠ 0`): the datum is diagonal or
antidiagonal. The even case is impossible; in the odd case `b d = a c = 0`. -/
theorem diag_or_antidiag_of_signHom_edge [Infinite K] (h2 : (2 : K) ≠ 0) {e : Fin 8} (he : e ≠ 7) {p : K}
    (hp1 : p ≠ 1) (hpm : p ≠ -1) {a b c d : K} (hg : gdet (a, b, c, d) ≠ 0)
    (hG0 : facePull ({e, 7} : Finset (Fin 8)) (fun _ ↦ (a, b, c, d)) (bareEdge e p) ≠ 0)
    (hs : SignHom (evalP (facePull ({e, 7} : Finset (Fin 8)) (fun _ ↦ (a, b, c, d))
      (bareEdge e p)))) :
    DiagOrAnti (a, b, c, d) := by
  obtain ⟨ε, hε⟩ := hs
  set G := facePull ({e, 7} : Finset (Fin 8)) (fun _ ↦ (a, b, c, d)) (bareEdge e p)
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
  have hP : ∀ x y : K, p * (a * -x + b) * (c * -y + d) + (a * -y + b) * (c * -x + d) =
      ε * (p * (a * x + b) * (c * y + d) + (a * y + b) * (c * x + d)) := by
    intro x y
    have h := hε (pt x y)
    simp only [evalP, neg_pt, G] at h
    rwa [eval_pt he, eval_pt he] at h
  have hp1' : p + 1 ≠ 0 := fun h ↦ hpm (by linear_combination h)
  rcases hε2 with rfl | rfl
  · exfalso
    have e1 := hP 1 0
    have e2 := hP 0 1
    have q1 : 2 * (p * a * d + b * c) = 0 := by linear_combination -e1
    have q2 : 2 * (p * b * c + a * d) = 0 := by linear_combination -e2
    have q1' := (mul_eq_zero.mp q1).resolve_left h2
    have q2' := (mul_eq_zero.mp q2).resolve_left h2
    have h1 : (1 - p) * (1 + p) * (a * d) = 0 := by linear_combination q2' - p * q1'
    have hl' : (1 - p) * (1 + p) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Ne.symm hp1)) (fun h ↦ hpm (by linear_combination h))
    have had := (mul_eq_zero.mp h1).resolve_left hl'
    have hbc : b * c = 0 := by linear_combination q1' - p * had
    exact hdet (by rw [had, hbc, sub_zero])
  · have e0 := hP 0 0
    have e1 := hP 1 1
    have q0 : 2 * ((p + 1) * (b * d)) = 0 := by linear_combination e0
    have q0' := (mul_eq_zero.mp ((mul_eq_zero.mp q0).resolve_left h2)).resolve_left hp1'
    have q1 : 2 * ((p + 1) * (a * c + b * d)) = 0 := by linear_combination e1
    have q1' := (mul_eq_zero.mp ((mul_eq_zero.mp q1).resolve_left h2)).resolve_left hp1'
    have hac : a * c = 0 := by linear_combination q1' - q0'
    rcases mul_eq_zero.mp q0' with hb | hd
    · subst hb
      have ha : a ≠ 0 := fun h ↦ hdet (by simp [h])
      exact Or.inl ⟨rfl, (mul_eq_zero.mp hac).resolve_left ha⟩
    · subst hd
      have hc : c ≠ 0 := fun h ↦ hdet (by simp [h])
      exact Or.inr ⟨(mul_eq_zero.mp hac).resolve_right hc, rfl⟩

/-! ### Branches and the twist step -/

private theorem signHom_of_C_mul {Q : MvPolynomial (Fin 8) K} {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * Q))) : SignHom (evalP Q) := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, fun f ↦ ?_⟩
  have := hε f
  simp only [evalP, map_mul, eval_C] at this ⊢
  apply mul_left_cancel₀ hκ
  linear_combination this

private theorem signHom_of_cond {Q : MvPolynomial (Fin 8) K} (o : Bool)
    (hs : SignHom (evalP (cond o (rename (Symmetry.gen 2) Q) Q))) : SignHom (evalP Q) := by
  cases o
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

/-- The checkerboard substitution of the edge kernel. -/
theorem checkerPoly_bareEdge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K) :
    checkerPoly (bareEdge e p) = C (-1) * bareEdge e (-p) := by
  rcases he with rfl | rfl | rfl <;>
    simp [checkerPoly, bareEdge, checkerboard] <;> ring

/-- The source of a branch: `A * bareEdge e p` or its checkerboard substitution. -/
def esrc (e : Fin 8) (p : K) (A : MvPolynomial (Fin 8) K) (s : Bool) : MvPolynomial (Fin 8) K :=
  cond s (checkerPoly (A * bareEdge e p)) (A * bareEdge e p)

private theorem rho_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Symmetry.gen 2 e = 4 ∨ Symmetry.gen 2 e = 5 ∨ Symmetry.gen 2 e = 6 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem vars_rename_edge {e : Fin 8} {B : MvPolynomial (Fin 8) K}
    (hU : B.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ) :
    (rename (Symmetry.gen 2) B).vars ⊆ ({Symmetry.gen 2 e, 7} : Finset (Fin 8))ᶜ := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := mem_vars_rename _ _ hs
  have h := mem_compl.mp (hU hs0)
  simp only [mem_insert, mem_singleton, not_or] at h
  simp only [mem_compl, mem_insert, mem_singleton, not_or]
  refine ⟨fun h' ↦ h.1 ((Symmetry.gen 2).injective h'), fun h' ↦ h.2 ?_⟩
  have h77 : Symmetry.gen 2 (7 : Fin 8) = 7 := by decide
  rw [← h77] at h'
  exact (Symmetry.gen 2).injective h'

/-- Every oriented branch source is a nonzero scalar times content off an edge times an edge
kernel with admissible parameter. -/
private theorem src_form [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {p : K}
    (hp : p ≠ 0) (hp1 : p ≠ 1) (hpm : p ≠ -1) {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ) (s o : Bool) :
    ∃ cc : K, cc ≠ 0 ∧ ∃ B : MvPolynomial (Fin 8) K, ∃ e' : Fin 8, ∃ p' : K, PolyMA B ∧
      B.vars ⊆ ({e', 7} : Finset (Fin 8))ᶜ ∧ (e' = 4 ∨ e' = 5 ∨ e' = 6) ∧ p' ≠ 0 ∧ p' ≠ 1 ∧
      p' ≠ -1 ∧
      cond o (rename (Symmetry.gen 2) (esrc e p A s)) (esrc e p A s) =
        C cc * (B * bareEdge e' p') := by
  have base : ∃ cc : K, cc ≠ 0 ∧ ∃ B : MvPolynomial (Fin 8) K, ∃ p' : K, PolyMA B ∧
      B.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ ∧ p' ≠ 0 ∧ p' ≠ 1 ∧ p' ≠ -1 ∧
      esrc e p A s = C cc * (B * bareEdge e p') := by
    cases s
    · exact ⟨1, one_ne_zero, A, p, hA, hU, hp, hp1, hpm, by simp [esrc]⟩
    · refine ⟨-1, by norm_num, checkerPoly A, -p, polyMA_checkerPoly hA,
        (vars_checkerPoly_subset A).trans hU, neg_ne_zero.mpr hp,
        fun h ↦ hpm (by linear_combination -h), fun h ↦ hp1 (by linear_combination -h), ?_⟩
      simp only [esrc, Bool.cond_true, checkerPoly, map_mul]
      rw [show (aeval fun s ↦ C (checkerboard s) * X s) (bareEdge e p) = checkerPoly (bareEdge e p)
        from rfl, checkerPoly_bareEdge he]
      rw [show (aeval fun s ↦ C (checkerboard s) * X s) A = checkerPoly A from rfl, map_neg, C_1]
      ring
  obtain ⟨cc, hcc, B, p', hB, hBU, h0, h1, hm, hS⟩ := base
  cases o
  · exact ⟨cc, hcc, B, e, p', hB, hBU, he, h0, h1, hm, by simpa using hS⟩
  · refine ⟨cc, hcc, rename (Symmetry.gen 2) B, Symmetry.gen 2 e, p', polyMA_rename_gen_two hB,
      vars_rename_edge hBU, rho_edge he, h0, h1, hm, ?_⟩
    rw [Bool.cond_true, hS, map_mul, map_mul, rename_C, rename_bareEdge]

/-- Membership in one of the two branches. -/
def Branch (e : Fin 8) (p : K) (A P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s : Bool, (s = true → SignHom (evalP (A * bareEdge e p))) ∧ ComOrbit (esrc e p A s) P

private theorem polyMA_esrc [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ)
    (s : Bool) : PolyMA (esrc e p A s) := by
  have h0 : PolyMA (A * bareEdge e p) := polyMA_mul_bareEdge he p hA hU
  cases s
  · exact h0
  · exact polyMA_checkerPoly h0

/-- **The twist step.** A twist at a generically agreeing sign-homogeneous point of a branch
lands in a branch (`p ≠ 0, ±1`, `2 ≠ 0`). -/
theorem branch_twist [Infinite K] (h2 : (2 : K) ≠ 0) {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {p : K} (hp : p ≠ 0) (hp1 : p ≠ 1) (hpm : p ≠ -1) {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ) {P P' : MvPolynomial (Fin 8) K}
    (hB : Branch e p A P) (hGP : GenericAgree (evalP P)) (hsP : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) : Branch e p A P' := by
  obtain ⟨s, hs, κ, hκ, o, ⟨a, b, c, d⟩, hg, rfl⟩ := hB
  obtain ⟨cc, hcc, B, e', p', hBMA, hBU, he', hp0', hp1', hpm', hform⟩ :=
    src_form he hp hp1 hpm hA hU s o
  set T := cond o (rename (Symmetry.gen 2) (esrc e p A s)) (esrc e p A s) with hT
  have hTMA : PolyMA T := by
    cases o
    · exact polyMA_esrc he p hA hU s
    · exact polyMA_rename_gen_two (polyMA_esrc he p hA hU s)
  have hfac : cubePull (B * bareEdge e' p') (fun _ ↦ (a, b, c, d)) =
      facePull ({e', 7} : Finset (Fin 8))ᶜ (fun _ ↦ (a, b, c, d)) B *
        facePull ({e', 7} : Finset (Fin 8)) (fun _ ↦ (a, b, c, d)) (bareEdge e' p') := by
    rw [cubePull_mul_of_disjoint hBMA (polyMA_bareEdge (ne_seven he') p') hBU
      (vars_bareEdge_subset e' p') disjoint_compl_left,
      show (({e', 7} : Finset (Fin 8))ᶜ ∪ {e', 7})ᶜ = ∅ by
        rw [union_comm, union_compl, compl_univ], prod_empty, mul_one]
  have hPeq : C κ * cubePull T (fun _ ↦ (a, b, c, d)) =
      C (κ * cc) * (facePull ({e', 7} : Finset (Fin 8))ᶜ (fun _ ↦ (a, b, c, d)) B *
        facePull ({e', 7} : Finset (Fin 8)) (fun _ ↦ (a, b, c, d)) (bareEdge e' p')) := by
    rw [hform, cubePull_C_mul, hfac, C_mul, mul_assoc]
  have hP0 := ne_zero_of_genericAgree_evalP hGP
  rw [hPeq] at hP0 hsP
  have hF0 : facePull ({e', 7} : Finset (Fin 8))ᶜ (fun _ ↦ (a, b, c, d)) B ≠ 0 :=
    fun h ↦ hP0 (by rw [h, zero_mul, mul_zero])
  have hG0 : facePull ({e', 7} : Finset (Fin 8)) (fun _ ↦ (a, b, c, d)) (bareEdge e' p') ≠ 0 :=
    fun h ↦ hP0 (by rw [h, mul_zero, mul_zero])
  have hsG := signHom_right_of_mul (U := ({e', 7} : Finset (Fin 8)))
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hF0
    (signHom_of_C_mul (mul_ne_zero hκ hcc) hsP)
  have hDA : DiagOrAnti (a, b, c, d) :=
    diag_or_antidiag_of_signHom_edge h2 (ne_seven he') hp1' hpm' hg hG0 hsG
  have hsT : SignHom (evalP T) := by
    rw [← hPeq] at hsP
    exact signHom_of_cubePull_diagOrAnti hTMA hDA hg hκ hsP
  have hck : checkerPoly T =
      cond o (rename (Symmetry.gen 2) (checkerPoly (esrc e p A s))) (checkerPoly (esrc e p A s)) := by
    cases o
    · rfl
    · exact checkerPoly_rename_gen_two _
  have hP' : ComOrbit (checkerPoly (esrc e p A s)) P' := by
    refine ⟨κ, hκ, o, (a, b, c, d), hg, MvPolynomial.funext fun f ↦ ?_⟩
    rw [← hck]
    have hf := congrFun ht f
    have htw := congrFun (twist_cubePull_of_diagOrAnti hTMA hDA) f
    simp only [evalP, twist, map_mul, eval_C] at hf htw ⊢
    rw [hf, htw]
  cases s
  · exact ⟨true, fun _ ↦ signHom_of_cond o hsT, hP'⟩
  · refine ⟨false, fun h ↦ absurd h (by simp), ?_⟩
    simpa [esrc, checkerPoly_checkerPoly] using hP'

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

private theorem branch_link [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {p : K}
    (hp : p ≠ 0) (hp1 : p ≠ 1) (hpm : p ≠ -1) {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ) {P₁ P₂ : MvPolynomial (Fin 8) K}
    (hL : Link P₁ P₂) (hG : GenericAgree (evalP P₁)) (hB : Branch e p A P₁) :
    Branch e p A P₂ := by
  rcases hL with hc | ⟨hs, ht⟩
  · obtain ⟨s, hs, hO⟩ := hB
    exact ⟨s, hs, comOrbit_trans (polyMA_esrc he p hA hU s) hO hc⟩
  · by_cases htwo : (2 : K) = 0
    · have hχ : (checkerboard : Fin 8 → K) = fun _ ↦ 1 := by
        funext j
        have hm : (-1 : K) = 1 := by linear_combination -htwo
        fin_cases j <;> simp [checkerboard, hm]
      have hPP : P₂ = P₁ := MvPolynomial.funext fun f ↦ by
        have := congrFun ht f
        simpa [evalP, twist, hχ] using this
      exact hPP ▸ hB
    · exact branch_twist htwo he hp hp1 hpm hA hU hB hG hs ht

/-- The exact declared class of `A * bareEdge e p` (`p ≠ 0, ±1`). -/
def EdgeClassRel (e : Fin 8) (p : K) (A R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s : Bool, (s = true → SignHom (evalP (A * bareEdge e p))) ∧ ∃ κ : K, κ ≠ 0 ∧ ∃ o : Bool,
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      R = C κ * cubePull (cond o (rename (Symmetry.gen 2) (esrc e p A s)) (esrc e p A s))
        (fun _ ↦ g)

/-- Necessity: every declared target lies in a branch. -/
theorem branch_of_u0DeclEquiv [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {p : K}
    (hp : p ≠ 0) (hp1 : p ≠ 1) (hpm : p ≠ -1) {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ) (hG : GenericAgree (evalP (A * bareEdge e p)))
    (h : U0DeclEquiv (evalP (A * bareEdge e p)) (evalP R)) : Branch e p A R := by
  have hS := polyMA_esrc he p hA hU false
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦
    GenericAgree Q ∧ ∃ P, PolyMA P ∧ evalP P = Q ∧ Branch e p A P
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
        exact ⟨hGi.mp hG₁, P₂, hP₂, rfl, branch_link he hp hp1 hpm hA hU hL hG₁ hB⟩
      · rintro ⟨hG₂, P, hP, hPy, hB⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        exact ⟨hGi.mpr hG₂, P₁, hP₁, rfl,
          branch_link he hp hp1 hpm hA hU (link_symm hP₁ hL) hG₂ hB⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨-, P, -, hPe, hB⟩ := (key _ _ h).mp
    ⟨hG, A * bareEdge e p, hS, rfl, false, fun h ↦ absurd h (by simp), comOrbit_refl hS⟩
  have hPR : P = R := MvPolynomial.funext fun f ↦ congrFun hPe f
  exact hPR ▸ hB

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

/-- Sufficiency: every member of `EdgeClassRel` is reached by original declared steps. -/
theorem u0DeclEquiv_of_edgeClassRel [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {p : K} (hp : p ≠ 0) (hp1 : p ≠ 1) (hpm : p ≠ -1) {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ)
    (hG : GenericAgree (evalP (A * bareEdge e p))) (h : EdgeClassRel e p A R) :
    U0DeclEquiv (evalP (A * bareEdge e p)) (evalP R) := by
  obtain ⟨s, hs, κ, hκ, o, g, hg, rfl⟩ := h
  have hS0 := polyMA_esrc he p hA hU false
  have h1 : U0DeclEquiv (evalP (A * bareEdge e p)) (evalP (esrc e p A s)) := by
    cases s
    · exact Relation.EqvGen.refl _
    · obtain ⟨ε, hε⟩ := hs rfl
      obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr (ne_zero_of_genericAgree_evalP hG)
      have hε0 : ε ≠ 0 := by
        intro h0
        have h := hε (fun j ↦ -x j)
        simp only [neg_neg, h0, zero_mul] at h
        exact hx h
      show U0DeclEquiv _ (evalP (checkerPoly (A * bareEdge e p)))
      rw [evalP_checkerPoly]
      exact Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hS0,
        multiAffine_twist _ (multiAffine_evalP hS0), Or.inr (Or.inr (Or.inr ⟨rfl, ε, hε0, hε⟩))⟩
  have hSs := polyMA_esrc he p hA hU s
  have h2 : U0DeclEquiv (evalP (A * bareEdge e p))
      (evalP (cond o (rename (Symmetry.gen 2) (esrc e p A s)) (esrc e p A s))) := by
    cases o
    · exact h1
    · exact Relation.EqvGen.trans _ _ _ h1 (declared_rho hSs)
  obtain ⟨cc, hcc, B, e', p', hBMA, hBU, he', hp0', -, -, hform⟩ :=
    src_form he hp hp1 hpm hA hU s o
  rw [hform] at h2 ⊢
  have hY : PolyMA (B * bareEdge e' p') := polyMA_mul_bareEdge he' p' hBMA hBU
  have h3 : U0DeclEquiv (evalP (A * bareEdge e p)) (evalP (B * bareEdge e' p')) := by
    have hsc := declared_scalar hY hcc
    exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ hsc)
  have hGY := (genericAgree_iff_of_u0DeclEquiv h3).mp hG
  have hac : g.1 ≠ 0 ∨ g.2.2.1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (by simp [gdet, hcon.1, hcon.2])
  have h4 : U0DeclEquiv (evalP (B * bareEdge e' p')) (evalP (cubePull (B * bareEdge e' p')
      (fun _ ↦ g))) :=
    Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hY hg
      (exists_mobiusPoleWitness_edge he' hp0' hBU hGY hac))
  have h5 := declared_scalar (polyMA_cubePull (B * bareEdge e' p') (fun _ ↦ g))
    (mul_ne_zero hκ hcc)
  rw [cubePull_C_mul, ← mul_assoc, ← C_mul]
  exact Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.trans _ _ _ h4 h5)

/-- **The declared quotient of arbitrary content times an edge kernel.** For `e ∈ {4, 5, 6}`,
`p ≠ 0, 1, -1`, any multiaffine `A` off `{e, 7}` with `A * bareEdge e p` generically agreeing,
over any infinite field: a polynomial `R` is declared equivalent iff `EdgeClassRel e p A R`.
There is no homogeneity or degree hypothesis on `A` and no target premise. -/
theorem u0DeclEquiv_edge_class_iff [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {p : K} (hp : p ≠ 0) (hp1 : p ≠ 1) (hpm : p ≠ -1) {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ)
    (hG : GenericAgree (evalP (A * bareEdge e p))) :
    U0DeclEquiv (evalP (A * bareEdge e p)) (evalP R) ↔ EdgeClassRel e p A R := by
  refine ⟨fun h ↦ ?_, u0DeclEquiv_of_edgeClassRel he hp hp1 hpm hA hU hG⟩
  obtain ⟨s, hs, κ, hκ, o, g, hg, hR⟩ := branch_of_u0DeclEquiv he hp hp1 hpm hA hU hG h
  exact ⟨s, hs, κ, hκ, o, g, hg, hR⟩

/-- The same quotient with generic agreement replaced by its exact collision-ideal criterion. -/
theorem u0DeclEquiv_edge_class_iff_of_collision [Infinite K] {e : Fin 8}
    (he : e = 4 ∨ e = 5 ∨ e = 6) {p : K} (hp : p ≠ 0) (hp1 : p ≠ 1) (hpm : p ≠ -1)
    {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ)
    (hA0 : A ≠ 0) (hI : ∀ i, A ∉ Ideal.span (collisionForms e p i)) :
    U0DeclEquiv (evalP (A * bareEdge e p)) (evalP R) ↔ EdgeClassRel e p A R := by
  have heA : e ∉ A.vars := fun h ↦ by simpa using hU h
  have h7 : (7 : Fin 8) ∉ A.vars := fun h ↦ by simpa using hU h
  exact u0DeclEquiv_edge_class_iff he hp hp1 hpm hA hU
    ((genericAgree_edge_product_iff_collision he hp hA heA h7).mpr ⟨hA0, hI⟩)

end

end IntegrableSystems.CubeType.MixedEdgeQuotient
