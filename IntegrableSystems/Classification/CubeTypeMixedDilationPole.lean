module

public import IntegrableSystems.Classification.CubeTypeMixedTwistedPole
public import IntegrableSystems.Classification.CubeTypeMixedCubQuotient

/-!
# Pole-rich kernels: the declared quotient on every stratum of the edge, pairing and cubic-face
kernels

A content product `B * H` whose kernel `H` has solved values homogeneous of degree one in the
initial data is pole-rich as soon as it generically agrees: a generic dilation of a regular packet
with nonzero values avoids any finite set of values (`poleRich_mul_of_dilation`).

This applies to the edge kernel `bareEdge e p` (`p ≠ 0`), the face pairing `homFace l i`
(`l ≠ 0`) and the cubic face form `faceCub k r` (all `rᵢ ≠ 0`), with no restriction on the
parameter. With `MixedTwistedPole.u0DeclEquiv_iff_twClass` the declared class of arbitrary content
times each kernel is its twisted class, including on the strata `p = ±1`, `l = ±1`,
`cubSum r = 0` and `cubSum (cubSgn r) = 0` left open by the two-branch quotients:

* `u0DeclEquiv_edge_iff_twClass`, `u0DeclEquiv_pair_iff_twClass`, `u0DeclEquiv_cub_iff_twClass`.

The reached odd data `TwReach` are not computed here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedDilationPole

open Function Finset MvPolynomial
open HomRedSqPull HomRedVertexQuotient MixedVertexTargets MixedVertexComplete
open OddSupportComplete HomRedFactor HomRedSqLinLow MixedPairQuotient HomRedEdgeBare
open MixedEdgeQuotient MixedCubQuotient MixedCubContent MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-! ### Dilation of a regular packet -/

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

/-- **Dilation makes content products pole-rich.** Let `B` be independent of slot `7` and let the
kernel `H` have solved values homogeneous of degree one, slopes whose nonvanishing is preserved by
dilation, and nonzero solved values at regular faces with nonzero entries. If `B * H` generically
agrees, it is pole-rich. -/
theorem poleRich_mul_of_dilation [Infinite K] {B : MvPolynomial (Fin 8) K}
    {H : (Fin 8 → K) → K} (hB7 : ∀ f y, evalP B (update f 7 y) = evalP B f)
    (hsm : ∀ (F : Fin 8 → K) (t : K), t ≠ 0 → solve H (fun s ↦ t * F s) = t * solve H F)
    (hslt : ∀ (F : Fin 8 → K) (t : K), t ≠ 0 → slope H F ≠ 0 → slope H (fun s ↦ t * F s) ≠ 0)
    (hsne : ∀ F : Fin 8 → K, (∀ s, s ≠ 7 → F s ≠ 0) → slope H F ≠ 0 → solve H F ≠ 0)
    (hG : GenericAgree (fun f ↦ evalP B f * H f)) :
    PoleRich (fun f ↦ evalP B f * H f) := by
  intro S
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
  have hlowS : ∀ jj, slope (fun f ↦ evalP B f * H f) (w.lowerFace jj) ≠ 0 := by
    intro jj
    fin_cases jj
    exacts [l1, l2, l3, l4]
  have hlow : ∀ jj, evalP B (w.lowerFace jj) ≠ 0 := fun jj ↦ by
    have h := hlowS jj
    rw [slope_mul_of_indep hB7] at h
    exact left_ne_zero_of_mul h
  have hlowH : ∀ jj, slope H (w.lowerFace jj) ≠ 0 := fun jj ↦ by
    have h := hlowS jj
    rw [slope_mul_of_indep hB7] at h
    exact right_ne_zero_of_mul h
  have hupS : ∀ u, slope H (w.upperFace H u) ≠ 0 ∧ evalP B (w.upperFace H u) ≠ 0 := by
    intro u
    have h : slope (fun f ↦ evalP B f * H f) (w.upperFace (fun f ↦ evalP B f * H f) u) ≠ 0 := by
      fin_cases u
      exacts [u1, u2, u3, u4]
    rw [upperFace_mul' hB7 l1 l2 l3 l4, slope_mul_of_indep hB7] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  have hx : ∀ jj, solve H (w.lowerFace jj) ≠ 0 := fun jj ↦
    hsne _ (fun s hs ↦ by
      fin_cases jj <;> fin_cases s <;> simp_all [Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, w,
        initialOfCoords]) (hlowH jj)
  have ht : ∀ u, solve H (w.upperFace H u) ≠ 0 := fun u ↦
    hsne _ (fun s hs ↦ upperFace_ne_zero hzk hx u s hs) (hupS u).1
  have hvals : ∀ x ∈ w.poleValues H, x ≠ 0 := by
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
    (∏ u, aeval (fun s ↦ C (w.upperFace H u s) * X 0) B) *
    ((w.poleValues H).map fun x ↦ ∏ s ∈ S, (C s - C x * X 0)).prod
  have hRt : Rt ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0)
      (prod_ne_zero_iff.mpr fun jj _ ↦ ?_)) (prod_ne_zero_iff.mpr fun u _ ↦ ?_)) ?_
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ 1, by rw [eval_line]; simpa using hlow jj⟩
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ 1, by rw [eval_line]; simpa using (hupS u).2⟩
    · refine List.prod_ne_zero fun h ↦ ?_
      obtain ⟨x, hx', hx0⟩ := List.mem_map.mp h
      obtain ⟨s, -, hs0⟩ := prod_eq_zero_iff.mp hx0
      have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : K))) hs0
      have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : K))) hs0
      simp only [map_sub, map_mul, eval_C, eval_X, mul_zero, sub_zero, mul_one, map_zero]
        at h0 h1
      exact hvals x hx' (by linear_combination h0 - h1)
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
  have hup_t : ∀ u, evalP B (fun s ↦ w.upperFace H u s * t) ≠ 0 := fun u ↦ by
    have := prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul htv)) u (mem_univ u)
    rwa [eval_line] at this
  have hpole_t : ∀ x ∈ w.poleValues H, t * x ∉ S := fun x hx hmem ↦ by
    have h := right_ne_zero_of_mul htv
    apply h
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨x, hx, ?_⟩
    simp only [Function.comp, map_prod, map_sub, map_mul, eval_C, eval_X]
    exact prod_eq_zero hmem (by ring)
  set z' : Fin 11 → K := fun k ↦ t * z k
  set v := initialOfCoords z'
  have hlowv : ∀ jj, v.lowerFace jj = fun s ↦ t * w.lowerFace jj s := lowerFace_scale z t
  have hupv : ∀ u, v.upperFace H u = fun s ↦ t * w.upperFace H u s :=
    upperFace_scale hsm z ht0
  have sl : ∀ jj, slope (fun f ↦ evalP B f * H f) (v.lowerFace jj) ≠ 0 := fun jj ↦ by
    rw [slope_mul_of_indep hB7, hlowv]
    refine mul_ne_zero ?_ (hslt _ t ht0 (hlowH jj))
    convert hlow_t jj using 2
    funext s; ring
  have s1 := sl 0
  have s2 := sl 1
  have s3 := sl 2
  have s4 := sl 3
  change slope _ v.faceLower₁₂₃ ≠ 0 at s1
  change slope _ v.faceLower₁₂₄ ≠ 0 at s2
  change slope _ v.faceLower₁₃₄ ≠ 0 at s3
  change slope _ v.faceLower₂₃₄ ≠ 0 at s4
  have su : ∀ u, slope (fun f ↦ evalP B f * H f)
      (v.upperFace (fun f ↦ evalP B f * H f) u) ≠ 0 := fun u ↦ by
    rw [upperFace_mul' hB7 s1 s2 s3 s4, slope_mul_of_indep hB7, hupv]
    refine mul_ne_zero ?_ (hslt _ t ht0 (hupS u).1)
    convert hup_t u using 2
    funext s; ring
  have hregv : v.EightSlopeRegular (fun f ↦ evalP B f * H f) :=
    ⟨s1, s2, s3, s4, su 0, su 1, su 2, su 3⟩
  refine ⟨v, hregv, fun x hx ↦ ?_⟩
  rw [poleValues_mul hB7 hregv] at hx
  have hpv : v.poleValues H = (w.poleValues H).map (fun x ↦ t * x) := by
    have e0 : ∀ jj, solve H (v.lowerFace jj) = t * solve H (w.lowerFace jj) := fun jj ↦ by
      rw [hlowv]; exact hsm _ t ht0
    have e' : ∀ u, solve H (v.upperFace H u) = t * solve H (w.upperFace H u) := fun u ↦ by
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
    change solve H v.faceLower₁₂₃ = t * solve H w.faceLower₁₂₃ at a0
    change solve H v.faceLower₁₂₄ = t * solve H w.faceLower₁₂₄ at a1
    change solve H v.faceLower₁₃₄ = t * solve H w.faceLower₁₃₄ at a2
    change solve H v.faceLower₂₃₄ = t * solve H w.faceLower₂₃₄ at a3
    change solve H (v.faceUpper₁ H) = t * solve H (w.faceUpper₁ H) at b0
    change solve H (v.faceUpper₂ H) = t * solve H (w.faceUpper₂ H) at b1
    change solve H (v.faceUpper₃ H) = t * solve H (w.faceUpper₃ H) at b2
    change solve H (v.faceUpper₄ H) = t * solve H (w.faceUpper₄ H) at b3
    rw [a0, a1, a2, a3, b0, b1, b2, b3]
    simp [v, w, z', initialOfCoords]
  rw [hpv] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hpole_t y hy

/-! ### The three kernels -/

private theorem indep_seven {B : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ B.vars) :
    ∀ f y, evalP B (update f 7 y) = evalP B f :=
  evalP_update_seven (by by_contra h0; exact h7 (mem_vars_iff_degreeOf_ne_zero.mpr h0))

/-- Content times an edge kernel (`p ≠ 0`) is pole-rich when it generically agrees. -/
theorem poleRich_edge [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {p : K}
    (hp : p ≠ 0) {B : MvPolynomial (Fin 8) K} (hU : B.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ)
    (hG : GenericAgree (evalP (B * bareEdge e p))) : PoleRich (evalP (B * bareEdge e p)) := by
  have he7 : e ≠ 7 := by rcases he with rfl | rfl | rfl <;> decide
  have h7 : (7 : Fin 8) ∉ B.vars := fun h ↦ mem_compl.mp (hU h) (by simp)
  rw [evalP_mul] at hG ⊢
  refine poleRich_mul_of_dilation (indep_seven h7) ?_ ?_ ?_ hG
  · intro F t _
    rw [solve_bareEdge he7, solve_bareEdge he7]; ring
  · intro F t _ _
    rw [slope_bareEdge he7]; exact one_ne_zero
  · intro F hF _
    rw [solve_bareEdge he7]; exact neg_ne_zero.mpr (mul_ne_zero hp (hF e he7))

/-- Content times a face pairing (`l ≠ 0`) is pole-rich when it generically agrees. -/
theorem poleRich_pair [Infinite K] {l : K} (hl : l ≠ 0) (j : Fin 9)
    {B : MvPolynomial (Fin 8) K} (hU : B.vars ⊆ (sqFace j)ᶜ)
    (hG : GenericAgree (evalP (B * homFace l j))) : PoleRich (evalP (B * homFace l j)) := by
  have h7 : (7 : Fin 8) ∉ B.vars := fun h ↦ mem_compl.mp (hU h) (by fin_cases j <;> decide)
  rw [evalP_mul] at hG ⊢
  refine poleRich_mul_of_dilation (indep_seven h7) ?_ ?_ ?_ hG
  · intro F t ht
    exact solve_homFace_smul l j F ht
  · intro F t ht h
    rw [slope_homFace] at h ⊢
    exact mul_ne_zero ht h
  · intro F hF _
    exact solve_homFace_ne_zero hl j hF

/-- Content times a cubic face form (all `rᵢ ≠ 0`) is pole-rich when it generically agrees. -/
theorem poleRich_cub [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {B : MvPolynomial (Fin 8) K} (hU : B.vars ⊆ mirSet k)
    (hG : GenericAgree (evalP (B * faceCub k r))) : PoleRich (evalP (B * faceCub k r)) := by
  have h7 : (7 : Fin 8) ∉ B.vars := fun h ↦ HomRedMirrorContent.seven_not_mem_mirSet k (hU h)
  rw [evalP_mul] at hG ⊢
  refine poleRich_mul_of_dilation (indep_seven h7) ?_ ?_ ?_ hG
  · intro F t ht
    exact solve_faceCub_smul k r F ht
  · intro F t ht h
    rw [slope_faceCub_smul]
    exact mul_ne_zero (pow_ne_zero 2 ht) h
  · intro F hF hs
    exact solve_faceCub_ne_zero (hr 3) hF hs

/-! ### The declared quotients, with no restriction on the kernel parameter -/

private theorem vars_bareEdge_subset (e : Fin 8) (p : K) :
    (bareEdge e p).vars ⊆ ({e, 7} : Finset (Fin 8)) := by
  refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
  · refine (vars_mul _ _).trans (union_subset ?_ ?_) <;> simp
  · simp

theorem polyMA_mul_bareEdge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ) :
    PolyMA (A * bareEdge e p) :=
  polyMA_mul_of_disjoint hA
    (polyMA_bareEdge (by rcases he with rfl | rfl | rfl <;> decide) p) hU
    (vars_bareEdge_subset e p) disjoint_compl_left

/-- **The declared quotient of arbitrary content times an edge kernel, every `p ≠ 0`.** For
`e ∈ {4, 5, 6}`, multiaffine `A` off `{e, 7}` and `A * bareEdge e p` generically agreeing, over an
infinite field: `R` is declared equivalent iff it lies in the twisted class. This includes
`p = 1` and `p = -1`. -/
theorem u0DeclEquiv_edge_iff_twClass [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {p : K} (hp : p ≠ 0) {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ ({e, 7} : Finset (Fin 8))ᶜ) (hG : GenericAgree (evalP (A * bareEdge e p))) :
    U0DeclEquiv (evalP (A * bareEdge e p)) (evalP R) ↔ TwClass (A * bareEdge e p) R :=
  u0DeclEquiv_iff_twClass (polyMA_mul_bareEdge he p hA hU) (ne_zero_of_genericAgree_evalP hG)
    (poleRich_edge he hp hU hG)

theorem polyMA_mul_homFace {l : K} (hl : l ≠ 0) {i : Fin 9} {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) : PolyMA (A * homFace l i) := by
  by_cases hz : A = 0
  · simp [hz, PolyMA]
  · exact (polyMA_mul_homFace_iff hl i hz).mpr
      ⟨hA, fun t ht hm ↦ mem_compl.mp (hU hm) (vars_homFace_subset l i ht)⟩

/-- **The declared quotient of arbitrary content times a face pairing, every `l ≠ 0`.** For
multiaffine `A` off the square of `homFace l i` and `A * homFace l i` generically agreeing, over
an infinite field: `R` is declared equivalent iff it lies in the twisted class. This includes
`l = 1` and `l = -1`. -/
theorem u0DeclEquiv_pair_iff_twClass [Infinite K] {l : K} (hl : l ≠ 0) {i : Fin 9}
    {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ)
    (hG : GenericAgree (evalP (A * homFace l i))) :
    U0DeclEquiv (evalP (A * homFace l i)) (evalP R) ↔ TwClass (A * homFace l i) R :=
  u0DeclEquiv_iff_twClass (polyMA_mul_homFace hl hA hU) (ne_zero_of_genericAgree_evalP hG)
    (poleRich_pair hl i hU hG)

private theorem mirSet_compl' (k : Fin 3) : mirSet k = (univ.image (sqEmb k))ᶜ := by
  fin_cases k <;> decide

theorem polyMA_mul_faceCub {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) :
    PolyMA (A * faceCub k r) := by
  by_cases hz : A = 0
  · simp [hz, PolyMA]
  · refine (polyMA_mul_faceCub_iff hr hz).mpr ⟨hA, fun s hs hm ↦ ?_⟩
    have h1 := hU hm
    rw [mirSet_compl'] at h1
    refine mem_compl.mp h1 ?_
    rw [vars_faceCub hr, principalSupport_succ] at hs
    exact hs

/-- **The declared quotient of arbitrary content times a cubic face form, all coefficient
strata.** For all `rᵢ ≠ 0`, multiaffine `A` on the mirror square and `A * faceCub k r` generically
agreeing, over an infinite field: `R` is declared equivalent iff it lies in the twisted class.
This includes `cubSum r = 0` and `cubSum (cubSgn r) = 0`. -/
theorem u0DeclEquiv_cub_iff_twClass [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ mirSet k) (hG : GenericAgree (evalP (A * faceCub k r))) :
    U0DeclEquiv (evalP (A * faceCub k r)) (evalP R) ↔ TwClass (A * faceCub k r) R :=
  u0DeclEquiv_iff_twClass (polyMA_mul_faceCub hr hA hU) (ne_zero_of_genericAgree_evalP hG)
    (poleRich_cub hr hU hG)

end

end IntegrableSystems.CubeType.MixedDilationPole
