module

public import IntegrableSystems.Classification.CubeTypeMixedPairQuotient
public import IntegrableSystems.Classification.CubeTypeHomRedCubCover

/-!
# Generic agreement of arbitrary (mixed-degree) content times a cubic face form

For a cubic face form `faceCub k r` with nonzero coefficients and `r₀ r₃ = r₁ r₂`, and any
multiaffine content `A` on the mirror square, over any infinite field, `A * faceCub k r`
generically agrees iff `A` is not a scalar multiple of the mirror cubic `compCub k r`. The
homogeneity hypothesis of `HomRedCubCover.genericAgree_cub_product_iff` is removed:

* the existing cleared upper polynomials `cubUpperGen` are handled through homogeneous
  components (each component is cleared with degree `3 n`, so the components separate);
* the solved values of `faceCub` are homogeneous of degree one in the initial data, so a common
  scaling of a point where the cleared polynomials do not vanish gives a regular point.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedCubContent

open Function Finset MvPolynomial
open OddSupportComplete HomRedSqLinLow HomRedVertexQuotient MixedVertexTargets

noncomputable section

variable {K : Type*} [Field K]

/-! ### Homogeneous components -/

private theorem vars_hc_subset (A : MvPolynomial (Fin 8) K) (n : ℕ) :
    (homogeneousComponent n A).vars ⊆ A.vars := by
  intro s hs
  obtain ⟨m, hm, hsm⟩ := (mem_vars_iff_mem_support s).mp hs
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  by_cases h : m.degree = n
  · simp only [h, ↓reduceIte] at hm
    exact (mem_vars_iff_mem_support s).mpr ⟨m, mem_support_iff.mpr hm, hsm⟩
  · simp [h] at hm

private theorem polyMA_hc {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (n : ℕ) :
    PolyMA (homogeneousComponent n A) := by
  intro v
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  by_cases h : m.degree = n
  · simp only [h, ↓reduceIte] at hm
    exact (monomial_le_degreeOf v (mem_support_iff.mpr hm)).trans (hA v)
  · simp [h] at hm

private theorem eval_smul_of_isHomogeneous {σ : Type*} {A : MvPolynomial σ K} {d : ℕ}
    (hh : A.IsHomogeneous d) (δ : K) (F : σ → K) :
    eval (fun s ↦ δ * F s) A = δ ^ d * eval F A := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd := hh (mem_support_iff.mp hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd]
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  ring

/-- Evaluating the cleared polynomial for arbitrary content: the content at the denominator
times the upper face. -/
theorem eval_cubUpperGen_mixed {k : Fin 3} {r : Fin 4 → K} {A : MvPolynomial (Fin 8) K}
    (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars) {z : Fin 11 → K} (u : Fin 4)
    (hz : eval z (cubDen r k u) ≠ 0) :
    eval z (cubUpperGen r k A u) = evalP A (fun s ↦ eval z (cubDen r k u) *
      (initialOfCoords z).upperFace (evalP (faceCub k r)) u s) := by
  have hsplit : cubUpperGen r k A u =
      ∑ n ∈ range (A.totalDegree + 1), cubUpperGen r k (homogeneousComponent n A) u := by
    simp only [cubUpperGen]
    conv_lhs => rw [← sum_homogeneousComponent A]
    rw [map_sum]
  rw [hsplit, map_sum, evalP]
  conv_rhs => rw [← sum_homogeneousComponent A, map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [eval_cubUpperGen (homogeneousComponent_isHomogeneous n A)
    (fun s hs hm ↦ hA s hs (vars_hc_subset A n hm)) u hz, evalP,
    eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous n A)]

private theorem isHomogeneous_cubSub (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) (s : Fin 8) :
    (cubSub r k u s).IsHomogeneous 3 := by
  have hX : ∀ a : Fin 11, (X a : MvPolynomial (Fin 11) K).IsHomogeneous 1 :=
    fun a ↦ isHomogeneous_X K a
  have hCX : ∀ (c : K) (a : Fin 11), (C c * X a : MvPolynomial (Fin 11) K).IsHomogeneous 1 :=
    fun c a ↦ isHomogeneous_C_mul_X c a
  have hden : (cubDen r k u).IsHomogeneous 2 :=
    (((hCX _ _).mul (hX _)).add ((hCX _ _).mul (hX _))).add ((hCX _ _).mul (hX _))
  have hnum : (cubNum r k u).IsHomogeneous 3 := ((hCX _ _).mul (hX _)).mul (hX _)
  simp only [cubSub]
  split_ifs
  · exact hden.mul (hX _)
  · exact hnum.neg
  · exact isHomogeneous_zero _ _ _

/-- **Cleared polynomials for arbitrary content**: if `A` is not a scalar multiple of the
mirror cubic, no cleared upper polynomial vanishes (no homogeneity assumed). -/
theorem cubUpperGen_ne_zero_mixed {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hMA : PolyMA A) (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars)
    (hc : ∀ c : K, A ≠ C c * compCub k r) (u : Fin 4) : cubUpperGen r k A u ≠ 0 := by
  intro h0
  have hQhom : ∀ n, (cubUpperGen r k (homogeneousComponent n A) u).IsHomogeneous (3 * n) :=
    fun n ↦ (homogeneousComponent_isHomogeneous n A).aeval _ (isHomogeneous_cubSub r k u)
  have hsplit : cubUpperGen r k A u =
      ∑ n ∈ range (A.totalDegree + 1), cubUpperGen r k (homogeneousComponent n A) u := by
    simp only [cubUpperGen]
    conv_lhs => rw [← sum_homogeneousComponent A]
    rw [map_sum]
  have hQ : ∀ n, cubUpperGen r k (homogeneousComponent n A) u = 0 := by
    intro n
    by_cases hn : n ∈ range (A.totalDegree + 1)
    · have := congrArg (homogeneousComponent (3 * n)) h0
      rw [hsplit, map_sum, map_zero] at this
      rw [sum_eq_single n] at this
      · rwa [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hQhom n)),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at this
      · intro m _ hmn
        rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hQhom m))]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
      · exact fun h ↦ absurd hn h
    · have hz : homogeneousComponent n A = 0 :=
        homogeneousComponent_eq_zero _ _ (by simp at hn; omega)
      simp [hz, cubUpperGen]
  have hcomp : ∀ n, ∃ c : K, homogeneousComponent n A = C c * compCub k r := by
    intro n
    have hiff := cubUpperGen_ne_zero_iff hr (polyMA_hc hMA n)
      (homogeneousComponent_isHomogeneous n A)
      (fun s hs hm ↦ hA s hs (vars_hc_subset A n hm))
    by_contra hne
    push Not at hne
    exact hiff.mpr hne u (hQ n)
  have hzero : ∀ n, n ≠ 3 → homogeneousComponent n A = 0 := by
    intro n hn
    obtain ⟨c, hc'⟩ := hcomp n
    by_contra hne
    have h3 : (homogeneousComponent n A).IsHomogeneous 3 := by
      rw [hc']; exact (isHomogeneous_compCub k r).C_mul c
    exact hn ((homogeneousComponent_isHomogeneous n A).inj_right h3 hne)
  obtain ⟨c, hc3⟩ := hcomp 3
  apply hc c
  rw [← sum_homogeneousComponent A, sum_eq_single 3 (fun n _ hn ↦ hzero n hn), hc3]
  intro h3
  exact homogeneousComponent_eq_zero _ _ (by simp at h3; omega)

/-! ### Dilation of the solved values of a cubic face form -/

theorem slope_faceCub_smul (k : Fin 3) (r : Fin 4 → K) (F : Fin 8 → K) (t : K) :
    slope (evalP (faceCub k r)) (fun s ↦ t * F s) = t ^ 2 * slope (evalP (faceCub k r)) F := by
  rw [slope_faceCub, slope_faceCub]; ring

theorem solve_faceCub_smul (k : Fin 3) (r : Fin 4 → K) (F : Fin 8 → K) {t : K} (ht : t ≠ 0) :
    solve (evalP (faceCub k r)) (fun s ↦ t * F s) = t * solve (evalP (faceCub k r)) F := by
  rw [solve_faceCub, solve_faceCub]
  by_cases hS : r 0 * F (sqEmb k 1) * F (sqEmb k 2) + r 1 * F (sqEmb k 0) * F (sqEmb k 2) +
      r 2 * F (sqEmb k 0) * F (sqEmb k 1) = 0
  · have hS' : r 0 * (t * F (sqEmb k 1)) * (t * F (sqEmb k 2)) +
        r 1 * (t * F (sqEmb k 0)) * (t * F (sqEmb k 2)) +
        r 2 * (t * F (sqEmb k 0)) * (t * F (sqEmb k 1)) = 0 := by linear_combination t ^ 2 * hS
    rw [hS, hS', div_zero, div_zero, mul_zero]
  · have hS' : r 0 * (t * F (sqEmb k 1)) * (t * F (sqEmb k 2)) +
        r 1 * (t * F (sqEmb k 0)) * (t * F (sqEmb k 2)) +
        r 2 * (t * F (sqEmb k 0)) * (t * F (sqEmb k 1)) ≠ 0 := by
      intro h; apply hS
      have : t ^ 2 * (r 0 * F (sqEmb k 1) * F (sqEmb k 2) + r 1 * F (sqEmb k 0) * F (sqEmb k 2) +
        r 2 * F (sqEmb k 0) * F (sqEmb k 1)) = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 ht)
    field_simp

private theorem lowerFace_scale (z : Fin 11 → K) (t : K) (j : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).lowerFace j =
      fun s ↦ t * (initialOfCoords z).lowerFace j s := by
  funext s
  fin_cases j <;> fin_cases s <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords]

theorem upperFace_faceCub_scale (k : Fin 3) (r : Fin 4 → K) (z : Fin 11 → K) {t : K}
    (ht : t ≠ 0) (u : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).upperFace (evalP (faceCub k r)) u =
      fun s ↦ t * (initialOfCoords z).upperFace (evalP (faceCub k r)) u s := by
  have hx : ∀ j, solve (evalP (faceCub k r)) ((initialOfCoords (fun k ↦ t * z k)).lowerFace j) =
      t * solve (evalP (faceCub k r)) ((initialOfCoords z).lowerFace j) := fun j ↦ by
    rw [lowerFace_scale]; exact solve_faceCub_smul k r _ ht
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  change (initialOfCoords (fun k ↦ t * z k)).x₁₂₃ (evalP (faceCub k r)) =
    t * (initialOfCoords z).x₁₂₃ (evalP (faceCub k r)) at h0
  change (initialOfCoords (fun k ↦ t * z k)).x₁₂₄ (evalP (faceCub k r)) =
    t * (initialOfCoords z).x₁₂₄ (evalP (faceCub k r)) at h1
  change (initialOfCoords (fun k ↦ t * z k)).x₁₃₄ (evalP (faceCub k r)) =
    t * (initialOfCoords z).x₁₃₄ (evalP (faceCub k r)) at h2
  change (initialOfCoords (fun k ↦ t * z k)).x₂₃₄ (evalP (faceCub k r)) =
    t * (initialOfCoords z).x₂₃₄ (evalP (faceCub k r)) at h3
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

private theorem eval_line (A : MvPolynomial (Fin 8) K) (c : Fin 8 → K) (t : K) :
    eval (fun _ : Fin 1 ↦ t) (aeval (fun s ↦ C (c s) * X 0) A) = evalP A (fun s ↦ c s * t) := by
  rw [eval_aeval_eq]
  simp [evalP]

private theorem seven_mem_faceCub {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    (7 : Fin 8) ∈ (faceCub k r).vars := by
  rw [vars_faceCub hr]; fin_cases k <;> decide

/-- **Sufficiency for arbitrary content.** -/
theorem genericAgree_of_not_compCub [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hR : GenericAgree (evalP (faceCub k r)))
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hdis : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars)
    (hc : ∀ c : K, A ≠ C c * compCub k r) : GenericAgree (evalP (A * faceCub k r)) := by
  have hA0 : A ≠ 0 := by simpa using hc 0
  have h7 : (7 : Fin 8) ∉ A.vars := hdis 7 (seven_mem_faceCub hr)
  have hA7 : ∀ f y, evalP A (update f 7 y) = evalP A f :=
    evalP_update_seven (by by_contra h0; exact h7 (mem_vars_iff_degreeOf_ne_zero.mpr h0))
  have hMA : PolyMA (A * faceCub k r) := (polyMA_mul_faceCub_iff hr hA0).mpr ⟨hA, hdis⟩
  have key : evalP (A * faceCub k r) = fun f ↦ evalP A f * evalP (faceCub k r) f :=
    evalP_mul A _
  have hAR : MultiAffine fun f ↦ evalP A f * evalP (faceCub k r) f :=
    key ▸ multiAffine_evalP hMA
  have hU := cubUpperGen_ne_zero_mixed hr hA hdis hc
  rw [key, genericAgree_mul_iff hA7 (multiAffine_evalP (polyMA_faceCub k r)) hAR]
  refine ⟨hR, ?_⟩
  obtain ⟨gR, hgR0, hgR⟩ := hR
  set H := evalP (faceCub k r)
  have hlow : ∀ j, prodLower A j ≠ 0 := fun j ↦ (prodLower_ne_zero_iff h7 j).mpr hA0
  have hg : (gR * (∏ j, prodLower A j) * ∏ u, cubUpperGen r k A u :
      MvPolynomial (Fin 11) K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hgR0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow j))
      (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hU u)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  rw [map_mul, map_mul, map_prod, map_prod] at hz
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, -⟩ :=
    hgR z (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  set w := initialOfCoords z
  have hzl : ∀ j, evalP A (w.lowerFace j) ≠ 0 := fun j ↦ by
    rw [← eval_prodLower]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz)) j
      (mem_univ j)
  have rl : ∀ j, slope H (w.lowerFace j) ≠ 0 := by
    intro j; fin_cases j
    exacts [r1, r2, r3, r4]
  have rr : ∀ u, slope H (w.upperFace H u) ≠ 0 := by
    intro u; fin_cases u
    exacts [r5, r6, r7, r8]
  have hzu : ∀ u, evalP A (fun s ↦ w.upperFace H u s * eval z (cubDen r k u)) ≠ 0 := fun u ↦ by
    have hδ : eval z (cubDen r k u) ≠ 0 := by rw [eval_cubDen]; exact rl _
    have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) u (mem_univ u)
    rw [eval_cubUpperGen_mixed hdis u hδ] at h
    convert h using 2; funext s; ring
  -- a common scaling
  let Rt : MvPolynomial (Fin 1) K := X 0 *
    (∏ u, aeval (fun s ↦ C (w.upperFace H u s) * X 0) A) *
    ∏ j, aeval (fun s ↦ C (w.lowerFace j s) * X 0) A
  have hRt : Rt ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (X_ne_zero 0) (Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ eval z (cubDen r k u), by
        rw [eval_line]; exact hzu u⟩
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ 1, by rw [eval_line]; simpa using hzl j⟩
  obtain ⟨tv, htv⟩ := exists_eval_ne_zero_iff.mpr hRt
  simp only [Rt, map_mul, map_prod, eval_X] at htv
  have htf : tv = fun _ ↦ tv 0 := funext fun x ↦ by fin_cases x; rfl
  rw [htf] at htv
  set t := tv 0
  have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul htv)
  have hup_t : ∀ u, evalP A (fun s ↦ w.upperFace H u s * t) ≠ 0 := fun u ↦ by
    have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul htv)) u
      (mem_univ u)
    rwa [eval_line] at this
  have hlow_t : ∀ j, evalP A (fun s ↦ w.lowerFace j s * t) ≠ 0 := fun j ↦ by
    have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul htv) j (mem_univ j)
    rwa [eval_line] at this
  set v := initialOfCoords (fun k ↦ t * z k)
  have hlowv : ∀ j, v.lowerFace j = fun s ↦ t * w.lowerFace j s := lowerFace_scale z t
  have hupv : ∀ u, v.upperFace H u = fun s ↦ t * w.upperFace H u s :=
    upperFace_faceCub_scale k r z ht0
  have sl : ∀ j, slope (fun f ↦ evalP A f * H f) (v.lowerFace j) ≠ 0 := fun j ↦ by
    rw [slope_mul_of_indep hA7, hlowv, slope_faceCub_smul]
    refine mul_ne_zero ?_ (mul_ne_zero (pow_ne_zero 2 ht0) (rl j))
    convert hlow_t j using 2; funext s; ring
  have s1 := sl 0
  have s2 := sl 1
  have s3 := sl 2
  have s4 := sl 3
  change slope _ v.faceLower₁₂₃ ≠ 0 at s1
  change slope _ v.faceLower₁₂₄ ≠ 0 at s2
  change slope _ v.faceLower₁₃₄ ≠ 0 at s3
  change slope _ v.faceLower₂₃₄ ≠ 0 at s4
  have su : ∀ u, slope (fun f ↦ evalP A f * H f)
      (v.upperFace (fun f ↦ evalP A f * H f) u) ≠ 0 := fun u ↦ by
    rw [upperFace_mul' hA7 s1 s2 s3 s4, slope_mul_of_indep hA7, hupv, slope_faceCub_smul]
    refine mul_ne_zero ?_ (mul_ne_zero (pow_ne_zero 2 ht0) (rr u))
    convert hup_t u using 2; funext s; ring
  exact ⟨v, s1, s2, s3, s4, su 0, su 1, su 2, su 3⟩

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {κ : K} (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)),
    Or.inl ⟨κ, hκ, ?_⟩⟩
  ext f
  simp [evalP]

/-- **Exact generic agreement for arbitrary content on a cubic face form.** For nonzero
coefficients with `r₀ r₃ = r₁ r₂` and any multiaffine `A` on the mirror square, over any
infinite field and without homogeneity: generic agreement iff `A` is not a scalar multiple of
the mirror cubic. -/
theorem genericAgree_mixed_cub_product_iff [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2) {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) :
    GenericAgree (evalP (A * faceCub k r)) ↔ ∀ c : K, A ≠ C c * compCub k r := by
  have hdis : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars := by
    intro s hs hm
    have hu := hU hm
    rw [HomRedMirrorContent.mirSet_eq_compl_principalSupport] at hu
    exact mem_compl.mp hu (by rwa [vars_faceCub hr] at hs)
  refine ⟨fun hG c hc ↦ ?_, genericAgree_of_not_compCub hr
    (HomRedCubCover.genericAgree_faceCub_of_rel hr hrel) hA hdis⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ne_zero_of_genericAgree_evalP hG (by rw [hc, C_0, zero_mul, zero_mul])
  · apply not_genericAgree_compCub_mul_faceCub (K := K) (k := k) hr
    have hQ : PolyMA (compCub k r * faceCub k r) := by
      have hP : PolyMA (A * faceCub k r) := by
        by_cases hz : A = 0
        · simp [hz, PolyMA]
        · exact (polyMA_mul_faceCub_iff hr hz).mpr ⟨hA, hdis⟩
      rw [hc, mul_assoc] at hP
      intro v
      have e : compCub k r * faceCub k r = C c⁻¹ * (C c * (compCub k r * faceCub k r)) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
      rw [e]
      exact (degreeOf_C_mul_le _ v _).trans (hP v)
    have hs := declared_scalar hQ hc0
    rw [hc, mul_assoc] at hG
    exact (genericAgree_iff_of_u0DeclEquiv hs).mpr hG

end

end IntegrableSystems.CubeType.MixedCubContent
