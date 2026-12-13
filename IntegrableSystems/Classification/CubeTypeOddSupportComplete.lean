module

public import IntegrableSystems.Classification.CubeTypeMixedVertexTargets

/-!
# The complete odd-support stratum

A multiaffine polynomial supported on the odd slots `1, 2, 3, 7` generically agrees exactly
when it is `A * (X 7 - t)` with nonzero content `A` on slots `1, 2, 3`. The four computed tops
are the values of `-B/A` on three upper pair-vertex triples; agreement of the tops on shared
coordinates forces `B/A` to be constant. Every such polynomial is a common translate of the
trivariate vertex product, so its arbitrary declared targets are those of
`OddSupportMixedTargets.u0DeclEquiv_trivar_target_iff`. Any infinite field is allowed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.OddSupportComplete

open Function Finset MvPolynomial
open MixedTrivarVertexQuotient OddSupportMixedTargets

noncomputable section

variable {K : Type*} [Field K]

/-- The point with prescribed odd slots `1, 2, 3, 7` and zero even slots. -/
def oddPt (u v w y : K) : Fin 8 → K := ![0, u, v, w, 0, 0, 0, y]

/-- The constant term in slot `7` along the odd slots. -/
def topBase (P : MvPolynomial (Fin 8) K) (u v w : K) : K := eval (oddPt u v w 0) P

/-- The slope in slot `7` along the odd slots. -/
def topSlope (P : MvPolynomial (Fin 8) K) (u v w : K) : K :=
  eval (oddPt u v w 1) P - eval (oddPt u v w 0) P

theorem eval_aeval_eq {σ τ : Type*} (z : τ → K) (φ : σ → MvPolynomial τ K)
    (Q : MvPolynomial σ K) : eval z (aeval φ Q) = eval (fun s ↦ eval z (φ s)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem eval_eq_oddPt {P : MvPolynomial (Fin 8) K}
    (hU : P.vars ⊆ OddSupportCommonOrbit.oddSlots) (f : Fin 8 → K) :
    eval f P = eval (oddPt (f 1) (f 2) (f 3) (f 7)) P :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun i hi _ ↦ by
    have := hU hi
    fin_cases i <;> simp_all [OddSupportCommonOrbit.oddSlots, oddPt]) rfl

private theorem update_oddPt (u v w y c : K) : update (oddPt u v w y) 7 c = oddPt u v w c := by
  funext j
  fin_cases j <;> simp [oddPt]

theorem eval_oddPt_affine {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (u v w y : K) :
    eval (oddPt u v w y) P = topBase P u v w + y * topSlope P u v w := by
  have h := multiAffine_evalP hP (oddPt u v w y) 7 y
  simp only [evalP, update_oddPt] at h
  exact h

theorem slope_odd {P : MvPolynomial (Fin 8) K} (hU : P.vars ⊆ OddSupportCommonOrbit.oddSlots)
    (F : Fin 8 → K) : slope (evalP P) F = topSlope P (F 1) (F 2) (F 3) := by
  simp only [slope, evalP, topSlope]
  rw [eval_eq_oddPt hU, eval_eq_oddPt hU (update F 7 0)]
  simp

theorem solve_odd {P : MvPolynomial (Fin 8) K} (hU : P.vars ⊆ OddSupportCommonOrbit.oddSlots)
    (F : Fin 8 → K) : solve (evalP P) F = -topBase P (F 1) (F 2) (F 3) / topSlope P (F 1) (F 2) (F 3) := by
  rw [solve, slope_odd hU]
  simp only [evalP, topBase]
  rw [eval_eq_oddPt hU]
  simp

/-- Substitution of three coordinates of `Fin 11` into the odd slots. -/
def oddVec (i j k : Fin 11) (c : K) : Fin 8 → MvPolynomial (Fin 11) K :=
  ![0, X i, X j, X k, 0, 0, 0, C c]

private theorem eval_oddVec (z : Fin 11 → K) (i j k : Fin 11) (c : K) :
    (fun s ↦ eval z (oddVec i j k c s)) = oddPt (z i) (z j) (z k) c := by
  funext s
  fin_cases s <;> simp [oddVec, oddPt]

/-- The base value on three initial coordinates, as a polynomial. -/
def baseP (P : MvPolynomial (Fin 8) K) (i j k : Fin 11) : MvPolynomial (Fin 11) K :=
  aeval (oddVec i j k 0) P

/-- The slope on three initial coordinates, as a polynomial. -/
def slopeP (P : MvPolynomial (Fin 8) K) (i j k : Fin 11) : MvPolynomial (Fin 11) K :=
  aeval (oddVec i j k 1) P - aeval (oddVec i j k 0) P

theorem eval_baseP (P : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (i j k : Fin 11) :
    eval z (baseP P i j k) = topBase P (z i) (z j) (z k) := by
  rw [baseP, eval_aeval_eq, eval_oddVec, topBase]

theorem eval_slopeP (P : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (i j k : Fin 11) :
    eval z (slopeP P i j k) = topSlope P (z i) (z j) (z k) := by
  rw [slopeP, map_sub, eval_aeval_eq, eval_aeval_eq, eval_oddVec, eval_oddVec, topSlope]

/-- Generic agreement of an odd-supported polynomial forces two exact cross identities on
pairs of triples sharing a coordinate, and a nonzero slope somewhere. -/
theorem cross_identities [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hU : P.vars ⊆ OddSupportCommonOrbit.oddSlots) (hG : GenericAgree (evalP P)) :
    (∀ u v w v' w', topBase P u v w * topSlope P u v' w' =
      topBase P u v' w' * topSlope P u v w) ∧
    (∀ u v w u' w', topBase P u v w * topSlope P u' v w' =
      topBase P u' v w' * topSlope P u v w) ∧
    ∃ u v w, topSlope P u v w ≠ 0 := by
  obtain ⟨g, hg, hgood⟩ := hG
  have hpt : ∀ z, eval z g ≠ 0 →
      topSlope P (z 5) (z 6) (z 7) ≠ 0 ∧
      topBase P (z 5) (z 6) (z 7) * topSlope P (z 5) (z 8) (z 9) =
        topBase P (z 5) (z 8) (z 9) * topSlope P (z 5) (z 6) (z 7) ∧
      topBase P (z 5) (z 8) (z 9) * topSlope P (z 6) (z 8) (z 10) =
        topBase P (z 6) (z 8) (z 10) * topSlope P (z 5) (z 8) (z 9) := by
    intro z hz
    obtain ⟨hreg, h12, h13, -⟩ := hgood z hz
    have hu := ((eightSlopeRegular_iff _).mp hreg).2
    have s1 : topSlope P (z 5) (z 6) (z 7) ≠ 0 := by
      have := hu 0; rw [slope_odd hU] at this; exact this
    have s2 : topSlope P (z 5) (z 8) (z 9) ≠ 0 := by
      have := hu 1; rw [slope_odd hU] at this; exact this
    have s3 : topSlope P (z 6) (z 8) (z 10) ≠ 0 := by
      have := hu 2; rw [slope_odd hU] at this; exact this
    have t1 : (initialOfCoords z).top₁ (evalP P) =
        -topBase P (z 5) (z 6) (z 7) / topSlope P (z 5) (z 6) (z 7) := by
      rw [Initial.top₁, solve_odd hU]; rfl
    have t2 : (initialOfCoords z).top₂ (evalP P) =
        -topBase P (z 5) (z 8) (z 9) / topSlope P (z 5) (z 8) (z 9) := by
      rw [Initial.top₂, solve_odd hU]; rfl
    have t3 : (initialOfCoords z).top₃ (evalP P) =
        -topBase P (z 6) (z 8) (z 10) / topSlope P (z 6) (z 8) (z 10) := by
      rw [Initial.top₃, solve_odd hU]; rfl
    rw [t1, t2] at h12
    rw [t1, t3] at h13
    rw [neg_div, neg_div, neg_inj, div_eq_div_iff s1 s2] at h12
    rw [neg_div, neg_div, neg_inj, div_eq_div_iff s1 s3] at h13
    refine ⟨s1, h12, ?_⟩
    apply mul_left_cancel₀ s1
    linear_combination -(topSlope P (z 6) (z 8) (z 10)) * h12 +
      (topSlope P (z 5) (z 8) (z 9)) * h13
  have hΦ12 : baseP P 5 6 7 * slopeP P 5 8 9 - baseP P 5 8 9 * slopeP P 5 6 7 = 0 :=
    eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ by
      simp only [map_sub, map_mul, eval_baseP, eval_slopeP]
      rw [(hpt z hz).2.1, sub_self]
  have hΦ23 : baseP P 5 8 9 * slopeP P 6 8 10 - baseP P 6 8 10 * slopeP P 5 8 9 = 0 :=
    eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ by
      simp only [map_sub, map_mul, eval_baseP, eval_slopeP]
      rw [(hpt z hz).2.2, sub_self]
  refine ⟨fun u v w v' w' ↦ ?_, fun u v w u' w' ↦ ?_, ?_⟩
  · have h := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 0, u, v, w, v', w', 0] : Fin 11 → K)) hΦ12
    simp only [map_sub, map_mul, eval_baseP, eval_slopeP, map_zero] at h
    simpa using sub_eq_zero.mp h
  · have h := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 0, u, u', 0, v, w, w'] : Fin 11 → K)) hΦ23
    simp only [map_sub, map_mul, eval_baseP, eval_slopeP, map_zero] at h
    simpa using sub_eq_zero.mp h
  · obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
    exact ⟨_, _, _, (hpt z hz).1⟩

/-- Substitution of the odd slots of `Fin 8` with a fixed top value. -/
def oddVec8 (c : K) : Fin 8 → MvPolynomial (Fin 8) K := ![0, X 1, X 2, X 3, 0, 0, 0, C c]

private theorem eval_oddVec8 (f : Fin 8 → K) (c : K) :
    (fun s ↦ eval f (oddVec8 c s)) = oddPt (f 1) (f 2) (f 3) c := by
  funext s
  fin_cases s <;> simp [oddVec8, oddPt]

/-- The slope content of an odd-supported polynomial. -/
def slopeContent (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (oddVec8 1) P - aeval (oddVec8 0) P

theorem eval_slopeContent (P : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    eval f (slopeContent P) = topSlope P (f 1) (f 2) (f 3) := by
  rw [slopeContent, map_sub, eval_aeval_eq, eval_aeval_eq, eval_oddVec8, eval_oddVec8, topSlope]

private theorem vars_aeval_oddVec8 (P : MvPolynomial (Fin 8) K) (c : K) :
    (aeval (oddVec8 c) P).vars ⊆ lowerOddSlots := by
  intro v hv
  rw [aeval_eq_bind₁] at hv
  obtain ⟨i, -, hv⟩ := mem_biUnion.mp (vars_bind₁ _ _ hv)
  fin_cases i <;> simp [oddVec8, vars_X, vars_C] at hv <;> subst hv <;> decide

theorem vars_slopeContent (P : MvPolynomial (Fin 8) K) :
    (slopeContent P).vars ⊆ lowerOddSlots := by
  intro v hv
  rw [slopeContent] at hv
  rcases mem_union.mp (vars_sub_subset _ hv) with h | h
  · exact vars_aeval_oddVec8 P 1 h
  · exact vars_aeval_oddVec8 P 0 h

private theorem X_seven_sub_ne_zero (t : K) : (X 7 - C t : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ t + 1)) h
  simp at this

/-- **Necessity**: a generically agreeing odd-supported multiaffine polynomial is a nonzero
lower-odd content times a shifted top factor. -/
theorem eq_shifted_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hU : P.vars ⊆ OddSupportCommonOrbit.oddSlots) (hG : GenericAgree (evalP P)) :
    ∃ A : MvPolynomial (Fin 8) K, ∃ t : K, PolyMA A ∧ A.vars ⊆ lowerOddSlots ∧ A ≠ 0 ∧
      P = A * (X 7 - C t) := by
  obtain ⟨I1, I2, u0, v0, w0, ha0⟩ := cross_identities hU hG
  set a0 := topSlope P u0 v0 w0
  set b0 := topBase P u0 v0 w0
  let G : MvPolynomial (Fin 8) K :=
    aeval (![0, X 1, C v0, C w0, 0, 0, 0, C 1] : Fin 8 → MvPolynomial (Fin 8) K) P -
      aeval (![0, X 1, C v0, C w0, 0, 0, 0, C 0] : Fin 8 → MvPolynomial (Fin 8) K) P
  have hGe : ∀ f : Fin 8 → K, eval f G = topSlope P (f 1) v0 w0 := fun f ↦ by
    simp only [G, map_sub, eval_aeval_eq, topSlope]
    have e1 : (fun s ↦ eval f ((![0, X 1, C v0, C w0, 0, 0, 0, C 1] :
        Fin 8 → MvPolynomial (Fin 8) K) s)) = oddPt (f 1) v0 w0 1 := by
      funext s; fin_cases s <;> simp [oddPt]
    have e0 : (fun s ↦ eval f ((![0, X 1, C v0, C w0, 0, 0, 0, C 0] :
        Fin 8 → MvPolynomial (Fin 8) K) s)) = oddPt (f 1) v0 w0 0 := by
      funext s; fin_cases s <;> simp [oddPt]
    rw [e1, e0]
  have hG0 : G ≠ 0 := fun h ↦ ha0 (by simpa [h] using (hGe (fun _ ↦ u0)).symm)
  let H : MvPolynomial (Fin 8) K := aeval (oddVec8 0) P * C a0 - C b0 * slopeContent P
  have hHe : ∀ f : Fin 8 → K, eval f H =
      topBase P (f 1) (f 2) (f 3) * a0 - b0 * topSlope P (f 1) (f 2) (f 3) := fun f ↦ by
    simp only [H, map_sub, map_mul, eval_C, eval_slopeContent, eval_aeval_eq, eval_oddVec8,
      topBase]
  have hH : H = 0 := eq_zero_of_eval_eq_zero_on_nonzero_locus hG0 fun f hf ↦ by
    rw [hGe] at hf
    rw [hHe]
    have h1 := I1 (f 1) (f 2) (f 3) v0 w0
    have h2 := I2 (f 1) v0 w0 u0 w0
    apply mul_left_cancel₀ hf
    linear_combination a0 * h1 + topSlope P (f 1) (f 2) (f 3) * h2
  have hkey : ∀ f : Fin 8 → K,
      topBase P (f 1) (f 2) (f 3) * a0 = b0 * topSlope P (f 1) (f 2) (f 3) := fun f ↦ by
    have := hHe f
    rw [hH, map_zero] at this
    linear_combination -this
  have hEq : P = slopeContent P * (X 7 - C (-b0 / a0)) := by
    apply MvPolynomial.funext
    intro f
    rw [eval_eq_oddPt hU, eval_oddPt_affine hP, map_mul, eval_slopeContent, map_sub, eval_X,
      eval_C]
    have := hkey f
    field_simp
    linear_combination this
  have hA0 : slopeContent P ≠ 0 := by
    intro h
    have := eval_slopeContent P (oddPt u0 v0 w0 0)
    rw [h, map_zero] at this
    exact ha0 (by simpa [oddPt] using this.symm)
  refine ⟨slopeContent P, -b0 / a0, fun v ↦ ?_, vars_slopeContent P, hA0, hEq⟩
  have hd := degreeOf_mul_eq (n := v) hA0 (X_seven_sub_ne_zero (-b0 / a0))
  rw [← hEq] at hd
  have := hP v
  omega

private theorem vars_u0Transl_subset (t : K) (A : MvPolynomial (Fin 8) K) :
    (u0Transl t A).vars ⊆ A.vars := by
  intro v hv
  rw [u0Transl, aeval_eq_bind₁] at hv
  obtain ⟨i, hi, hv⟩ := mem_biUnion.mp (vars_bind₁ _ _ hv)
  have h := vars_add_subset (X i) (C t) hv
  simp only [vars_X, vars_C, union_empty, mem_singleton] at h
  exact h ▸ hi

/-- A shifted product is the common translate of a trivariate vertex product. -/
theorem shifted_eq_cubePull {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ lowerOddSlots) (t : K) :
    A * (X 7 - C t) = cubePull (u0Transl t A * X 7) (fun _ ↦ (1, -t, 0, 1)) := by
  have hA' : PolyMA (u0Transl t A) := by
    rw [u0Transl_eq_cubePull hA]; exact polyMA_cubePull _ _
  rw [← u0Transl_eq_cubePull (polyMA_trivar_product hA'
    ((vars_u0Transl_subset t A).trans hU))]
  have h1 : u0Transl (-t) (u0Transl t A * X 7) =
      u0Transl (-t) (u0Transl t A) * u0Transl (-t) (X 7) := by
    simp only [u0Transl, map_mul]
  rw [h1, u0Transl_neg_u0Transl]
  simp [u0Transl, sub_eq_add_neg]

private theorem translate_data {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ lowerOddSlots) (hA0 : A ≠ 0) (t : K) :
    PolyMA (u0Transl t A) ∧ (u0Transl t A).vars ⊆ lowerOddSlots ∧ u0Transl t A ≠ 0 := by
  refine ⟨by rw [u0Transl_eq_cubePull hA]; exact polyMA_cubePull _ _,
    (vars_u0Transl_subset t A).trans hU, fun h ↦ hA0 ?_⟩
  rw [← u0Transl_neg_u0Transl t A, h]
  simp [u0Transl]

private theorem u0DeclEquiv_translate [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ lowerOddSlots) (hA0 : A ≠ 0) (t : K) :
    U0DeclEquiv (evalP (u0Transl t A * X 7)) (evalP (A * (X 7 - C t))) := by
  obtain ⟨h1, h2, h3⟩ := translate_data hA hU hA0 t
  rw [shifted_eq_cubePull hA hU]
  exact u0DeclEquiv_vertex_product_pull (polyMA_trivar_product h1 h2)
    (genericAgree_trivar_product h1 h2 h3) (by simp [gdet]) one_ne_zero

/-- **Sufficiency**: every shifted lower-odd product generically agrees. -/
theorem genericAgree_shifted [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ lowerOddSlots) (hA0 : A ≠ 0) (t : K) :
    GenericAgree (evalP (A * (X 7 - C t))) := by
  obtain ⟨h1, h2, h3⟩ := translate_data hA hU hA0 t
  exact (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_translate hA hU hA0 t)).mp
    (genericAgree_trivar_product h1 h2 h3)

/-- **Exact generic agreement on the odd-support stratum**, over any infinite field. -/
theorem oddSupport_genericAgree_iff [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hU : P.vars ⊆ OddSupportCommonOrbit.oddSlots) :
    GenericAgree (evalP P) ↔ ∃ A : MvPolynomial (Fin 8) K, ∃ t : K, PolyMA A ∧
      A.vars ⊆ lowerOddSlots ∧ A ≠ 0 ∧ P = A * (X 7 - C t) := by
  refine ⟨eq_shifted_of_genericAgree hP hU, ?_⟩
  rintro ⟨A, t, hA, hUA, hA0, rfl⟩
  exact genericAgree_shifted hA hUA hA0 t

/-- Arbitrary declared targets of a shifted lower-odd product: those of its translate. -/
theorem u0DeclEquiv_shifted_target_iff [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ lowerOddSlots) (hA0 : A ≠ 0) (t : K) :
    U0DeclEquiv (evalP (A * (X 7 - C t))) (evalP R) ↔ MixedTargetRel (u0Transl t A) R := by
  obtain ⟨h1, h2, h3⟩ := translate_data hA hU hA0 t
  have h0 := u0DeclEquiv_translate hA hU hA0 t
  rw [← u0DeclEquiv_trivar_target_iff h1 h2 h3]
  exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h0 h,
    fun h ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h0) h⟩

/-- **The complete odd-support stratum.** Every generically agreeing multiaffine polynomial
supported on the odd slots is `A * (X 7 - t)` with nonzero lower-odd content, and its arbitrary
declared targets are exactly `MixedTargetRel (u0Transl t A)`. No target premise is used. -/
theorem u0DeclEquiv_oddSupport_target_iff [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hU : P.vars ⊆ OddSupportCommonOrbit.oddSlots)
    (hG : GenericAgree (evalP P)) :
    ∃ A : MvPolynomial (Fin 8) K, ∃ t : K, PolyMA A ∧ A.vars ⊆ lowerOddSlots ∧ A ≠ 0 ∧
      P = A * (X 7 - C t) ∧
      ∀ R, U0DeclEquiv (evalP P) (evalP R) ↔ MixedTargetRel (u0Transl t A) R := by
  obtain ⟨A, t, hA, hUA, hA0, rfl⟩ := eq_shifted_of_genericAgree hP hU hG
  exact ⟨A, t, hA, hUA, hA0, rfl, fun R ↦ u0DeclEquiv_shifted_target_iff hA hUA hA0 t⟩

end

end IntegrableSystems.CubeType.OddSupportComplete
