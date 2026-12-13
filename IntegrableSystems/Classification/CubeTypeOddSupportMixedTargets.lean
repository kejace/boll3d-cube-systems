module

public import IntegrableSystems.Classification.CubeTypeMixedTrivarVertexQuotient

/-!
# Arbitrary declared targets of trivariate odd vertex content

For a nonzero multiaffine content `A` supported on slots `1,2,3`, the entire original
`U0DeclEquiv` class of `A * X 7` consists of common projective pullbacks and the allowed
reflection, with nonzero top numerator coefficient. The admission proof keeps the original
nineteen-pole witness. This is one mixed-content sector, not an exhaustion of O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.OddSupportMixedTargets

open Function Finset MvPolynomial
open MixedTrivarVertexQuotient HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-- Every formal face solve for a polynomial divisible by the top variable is zero. -/
theorem solve_vertex_product (A : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    solve (evalP (A * X 7)) f = 0 := by
  simp [solve, evalP]

/-- A nonzero constant term keeps each original inverse-pole factor nonzero. -/
theorem inversePolePolynomial_ne_zero {a : K} (ha : a ≠ 0) (c : K) (i : Fin 11) :
    (C a - C c * X i : MvPolynomial (Fin 11) K) ≠ 0 := by
  exact fun h ↦ ha (by simpa using congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h)

private theorem poleValues_guard (A : MvPolynomial (Fin 8) K) {a c : K}
    (ha : a ≠ 0) (z : Fin 11 → K) (hz : ∀ i, a - c * z i ≠ 0) :
    ∀ x ∈ (initialOfCoords z).poleValues (evalP (A * X 7)), a - c * x ≠ 0 := by
  simp_all [Initial.poleValues, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.x₂₃₄, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    solve_vertex_product, initialOfCoords]

/-- Original generic agreement supplies a nineteen-pole witness for every common Möbius
pullback whose top numerator coefficient is nonzero. No homogeneity or content support
hypothesis is used in this witness theorem. -/
theorem exists_mobiusPoleWitness_vertex_product [Infinite K]
    {A : MvPolynomial (Fin 8) K} (hG : GenericAgree (evalP (A * X 7)))
    {a : K} (ha : a ≠ 0) (c : K) :
    ∃ v, MobiusPoleWitness (evalP (A * X 7)) a c v := by
  obtain ⟨g, hg, hgood⟩ := hG
  have hprod : g * ∏ i : Fin 11, (C a - C c * X i) ≠ 0 :=
    mul_ne_zero hg (prod_ne_zero_iff.mpr fun i _ ↦ inversePolePolynomial_ne_zero ha c i)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hprod
  rw [map_mul, map_prod] at hz
  have hpoles : ∀ i, a - c * z i ≠ 0 := fun i ↦ by
    simpa using prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) i (mem_univ i)
  exact ⟨initialOfCoords z, (hgood z (left_ne_zero_of_mul hz)).1,
    poleValues_guard A ha z hpoles⟩

private theorem facePull_top (g : K × K × K × K) :
    facePull {7} (fun _ ↦ g) (X 7) =
      (C g.1 * X 7 + C g.2.1 : MvPolynomial (Fin 8) K) := by
  have he : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
    ext v
    simp [Multiaffine.squarefreeExponent_apply]
  have hs : Multiaffine.squarefreeExponent ({7} : Finset (Fin 8)) = Finsupp.single 7 1 := by
    ext v
    simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply, eq_comm]
  simp [facePull, he, hs,
    show ({7} : Finset (Fin 8)).powerset = {∅, {7}} from by decide]

private theorem polyMA_top : PolyMA (X 7 : MvPolynomial (Fin 8) K) :=
  fun v ↦ by simp [degreeOf_X]; split_ifs <;> omega

/-- Pull back the top factor while retaining all seven other homogeneous slots. -/
theorem cubePull_vertex_product {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) (g : K × K × K × K) :
    cubePull (A * X 7) (fun _ ↦ g) =
      facePull ({7}ᶜ : Finset (Fin 8)) (fun _ ↦ g) A * (C g.1 * X 7 + C g.2.1) := by
  have hU : A.vars ⊆ ({7}ᶜ : Finset (Fin 8)) :=
    fun v hv ↦ mem_compl.mpr fun he ↦ h7 (mem_singleton.mp he ▸ hv)
  simpa [facePull_top] using
    cubePull_mul_of_disjoint hA polyMA_top hU
      (show (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} by simp)
      disjoint_compl_left (fun _ ↦ g)

/-- Original generic agreement forbids a projective pullback that deletes the top variable.
Neither a determinant nor a nonzero scaling premise is needed for this necessity. -/
theorem topCoefficient_ne_zero_of_genericAgree [Infinite K]
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars)
    (κ : K) (g : K × K × K × K)
    (hG : GenericAgree (evalP (C κ * cubePull (A * X 7) (fun _ ↦ g)))) : g.1 ≠ 0 := by
  intro ha
  have htop : (facePull ({7}ᶜ : Finset (Fin 8)) (fun _ ↦ g) A).degreeOf 7 = 0 :=
    by simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using
      (show (7 : Fin 8) ∉ (facePull ({7}ᶜ : Finset (Fin 8)) (fun _ ↦ g) A).vars from
        fun hv ↦ (mem_compl.mp (vars_facePull_subset _ _ _ hv)) (mem_singleton_self 7))
  have hdeg := degreeOf_seven_of_genericAgree
    (fun v ↦ (degreeOf_C_mul_le _ v κ).trans (polyMA_cubePull _ _ v)) hG
  rw [cubePull_vertex_product hA h7, ha, C_0, zero_mul, zero_add] at hdeg
  have hz := (degreeOf_C_mul_le (facePull ({7}ᶜ : Finset (Fin 8))
    (fun _ ↦ g) A * C g.2.1) 7 κ).trans
    (degreeOf_mul_le 7 (facePull ({7}ᶜ : Finset (Fin 8)) (fun _ ↦ g) A) (C g.2.1))
  simp [hdeg, htop] at hz

/-- Every common pullback with nonzero top numerator coefficient is an admitted step
for the original generically agreeing multiaffine source. -/
theorem u0DeclEquiv_vertex_product_pull [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hP : PolyMA (A * X 7)) (hG : GenericAgree (evalP (A * X 7)))
    {g : K × K × K × K} (hg : gdet g ≠ 0) (ha : g.1 ≠ 0) :
    U0DeclEquiv (evalP (A * X 7)) (evalP (cubePull (A * X 7) (fun _ ↦ g))) :=
  Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hP hg
    (exists_mobiusPoleWitness_vertex_product hG ha g.2.2.1))

private theorem seven_absent {A : MvPolynomial (Fin 8) K}
    (hU : A.vars ⊆ lowerOddSlots) : (7 : Fin 8) ∉ A.vars :=
  fun h ↦ (by decide : (7 : Fin 8) ∉ lowerOddSlots) (hU h)

private theorem reflected_support {A : MvPolynomial (Fin 8) K}
    (hU : A.vars ⊆ lowerOddSlots) :
    (rename (Symmetry.gen 2) A).vars ⊆ lowerOddSlots := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_vars_rename (Symmetry.gen 2) A hv
  have h := hU hu
  fin_cases u <;> simp_all [lowerOddSlots] <;> decide

/-- The exact common-pullback family, including the original top-coefficient guard and
optional declared reflection. This predicate contains no target support or agreement premise. -/
def MixedTargetRel (A R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool, ∃ g : K × K × K × K,
    gdet g ≠ 0 ∧ g.1 ≠ 0 ∧
      R = C κ * cubePull ((cond e (rename (Symmetry.gen 2) A) A) * X 7) (fun _ ↦ g)

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {κ : K} (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)),
    Or.inl ⟨κ, hκ, ?_⟩⟩
  ext f
  simp [evalP]

private theorem oriented_data {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ lowerOddSlots) (e : Bool) :
    PolyMA (cond e (rename (Symmetry.gen 2) A) A) ∧
      (cond e (rename (Symmetry.gen 2) A) A).vars ⊆ lowerOddSlots ∧
      U0DeclEquiv (evalP (A * X 7))
        (evalP ((cond e (rename (Symmetry.gen 2) A) A) * X 7)) := by
  exact match e with
    | false => ⟨hA, hU, Relation.EqvGen.refl _⟩
    | true => ⟨polyMA_rename_gen_two hA, reflected_support hU,
        u0DeclEquiv_trivar_reflected hA hU⟩

/-- Exact arbitrary-target classification for nonzero multiaffine lower-odd content times
`X 7`. No target multiaffinity, support, homogeneity, or generic-agreement hypothesis is added.
All pullbacks retain the original nineteen-pole admission condition through `g.1 ≠ 0`. -/
theorem u0DeclEquiv_trivar_target_iff [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ lowerOddSlots) (hA0 : A ≠ 0) :
    U0DeclEquiv (evalP (A * X 7)) (evalP R) ↔ MixedTargetRel A R := by
  constructor
  · intro h
    have hodd : (A * X 7).vars ⊆ OddSupportCommonOrbit.oddSlots :=
      (vars_mul A (X 7)).trans (union_subset
        (hU.trans (by decide : lowerOddSlots ⊆ OddSupportCommonOrbit.oddSlots))
        (by simp [OddSupportCommonOrbit.oddSlots]))
    obtain ⟨κ, hκ, e, g, hg, he⟩ :=
      OddSupportCommonOrbit.comOrbit_of_u0DeclEquiv_oddSupport
        (polyMA_trivar_product hA hU) hodd h
    have he' : R = C κ * cubePull
        ((cond e (rename (Symmetry.gen 2) A) A) * X 7) (fun _ ↦ g) := by
      cases e <;> simpa [show Symmetry.gen 2 (7 : Fin 8) = 7 from rfl] using he
    exact ⟨κ, hκ, e, g, hg,
      topCoefficient_ne_zero_of_genericAgree (oriented_data hA hU e).1
        (seven_absent (oriented_data hA hU e).2.1) κ g
        (he' ▸ (genericAgree_iff_of_u0DeclEquiv h).mp
          (genericAgree_trivar_product hA hU hA0)), he'⟩
  · rintro ⟨κ, hκ, e, g, hg, ha, rfl⟩
    obtain ⟨hAe, hUe, he⟩ := oriented_data hA hU e
    exact Relation.EqvGen.trans _ _ _ he (Relation.EqvGen.trans _ _ _
      (u0DeclEquiv_vertex_product_pull (polyMA_trivar_product hAe hUe)
        ((genericAgree_iff_of_u0DeclEquiv he).mp (genericAgree_trivar_product hA hU hA0)) hg ha)
      (declared_scalar (polyMA_cubePull _ _) hκ))

end

end IntegrableSystems.CubeType.OddSupportMixedTargets
