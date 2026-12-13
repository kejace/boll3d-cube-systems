module

public import IntegrableSystems.Classification.CubeTypeOddSupportCommonOrbit
public import IntegrableSystems.Classification.CubeTypeMixedBivarVertexQuotient

/-!
# The original declared quotient of arbitrary trivariate odd vertex content

Content on slots `1,2,3` has eight independent multiaffine coefficients. The exact
declared action is common dilation, a nonzero scalar, and the allowed reflection.
No factorization or homogeneity of the content is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedTrivarVertexQuotient

open Function Finset MvPolynomial HomRedDecl HomRedFactor
open MixedBivarVertexQuotient (dilate)
open Multiaffine (squarefreeExponent)

noncomputable section

variable {K : Type*} [Field K]

/-- The three lower odd slots. -/
def lowerOddSlots : Finset (Fin 8) := {1, 2, 3}

/-- An explicit polynomial relation with no declared-equivalence predicate. -/
def TrivarRel (A B : MvPolynomial (Fin 8) K) : Prop :=
  ∃ k r : K, k ≠ 0 ∧ r ≠ 0 ∧
    (B = C k * dilate r A ∨ B = C k * dilate r (rename (Symmetry.gen 2) A))

private theorem polyMA_X_seven : PolyMA (X 7 : MvPolynomial (Fin 8) K) :=
  fun v ↦ by simp [degreeOf_X]; split_ifs <;> omega

private theorem seven_absent {A : MvPolynomial (Fin 8) K}
    (hU : A.vars ⊆ lowerOddSlots) : (7 : Fin 8) ∉ A.vars :=
  fun h ↦ (by decide : (7 : Fin 8) ∉ lowerOddSlots) (hU h)

/-- Every multiaffine lower-odd content gives a multiaffine vertex product. -/
theorem polyMA_trivar_product {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ lowerOddSlots) : PolyMA (A * X 7) :=
  polyMA_mul_of_disjoint hA polyMA_X_seven hU
    (show (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} by simp) (by decide)

private theorem vars_product_subset {A : MvPolynomial (Fin 8) K}
    (hU : A.vars ⊆ lowerOddSlots) : (A * X 7).vars ⊆ OddSupportCommonOrbit.oddSlots := by
  intro v hv
  rcases mem_union.mp (vars_mul A (X 7) hv) with ha | hx
  · exact (by decide : lowerOddSlots ⊆ OddSupportCommonOrbit.oddSlots) (hU ha)
  · have hv7 : v = 7 := by simpa using hx
    simp [hv7, OddSupportCommonOrbit.oddSlots]

private theorem baseFace_eq_self {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ lowerOddSlots) : baseFace A = A := by
  rw [eq_sum_powerset_of_vars_subset hA hU]
  simp only [baseFace, map_sum, map_mul, aeval_C, algebraMap_eq, map_prod, aeval_X]
  refine sum_congr rfl fun S hS ↦ congrArg (C _ * ·) (prod_congr rfl fun v hv ↦ ?_)
  have h := mem_powerset.mp hS hv
  fin_cases v <;> simp_all [lowerOddSlots]

/-- Every nonzero content in these three slots has original generic agreement. -/
theorem genericAgree_trivar_product [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ lowerOddSlots) (h0 : A ≠ 0) :
    GenericAgree (evalP (A * X 7)) := by
  apply (genericAgree_mul_X_seven_iff (seven_absent hU) hA).mpr
  simpa only [baseFace_eq_self hA hU] using h0

private theorem cubePull_scale {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (r : K) :
    cubePull P (fun _ ↦ (r, 0, 0, 1)) = dilate r P := by
  conv_rhs => rw [dilate, ← Multiaffine.polynomial_recover P hP]
  simp [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

private theorem polyMA_dilate {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (r : K) :
    PolyMA (dilate r A) := by
  rw [← cubePull_scale hA]
  exact polyMA_cubePull A _

private theorem vars_dilate_subset {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ lowerOddSlots) (r : K) :
    (dilate r A).vars ⊆ lowerOddSlots := by
  have he : dilate r A = facePull lowerOddSlots (fun _ ↦ (r, 0, 0, 1)) A := by
    conv_lhs => rw [dilate, eq_sum_powerset_of_vars_subset hA hU]
    simp [facePull, map_sum, map_prod, Multiaffine.recover]
  rw [he]
  exact vars_facePull_subset _ _ _

private theorem rename_support {A : MvPolynomial (Fin 8) K}
    (hU : A.vars ⊆ lowerOddSlots) : (rename (Symmetry.gen 2) A).vars ⊆ lowerOddSlots := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_vars_rename (Symmetry.gen 2) A hv
  have h := hU hu
  fin_cases u <;> simp_all [lowerOddSlots] <;> decide

private theorem rename_nonzero {A : MvPolynomial (Fin 8) K} (h0 : A ≠ 0) :
    rename (Symmetry.gen 2) A ≠ 0 := by
  intro hz
  apply h0
  exact (rename_injective (Symmetry.gen 2) (Symmetry.gen 2).injective) (by simpa using hz)

private theorem cubePull_diagonal {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (a d : K) (hd : d ≠ 0) :
    cubePull P (fun _ ↦ (a, 0, 0, d)) = C (d ^ 8) * dilate (a / d) P := by
  have he := cubePull_cubePull hP (fun _ ↦ (a / d, 0, 0, 1)) (fun _ ↦ (d, 0, 0, d))
  have hm : (fun _ : Fin 8 ↦ gmul (a / d, 0, 0, 1) (d, 0, 0, d)) =
      (fun _ ↦ (a, 0, 0, d)) := by
    funext v
    simp [gmul, hd]
  rw [hm, cubePull_scalar_all (polyMA_cubePull P _) (fun _ ↦ d), cubePull_scale hP] at he
  simpa using he.symm

private theorem facePull_X_seven (g : K × K × K × K) :
    facePull {7} (fun _ ↦ g) (X 7) = (C g.1 * X 7 + C g.2.1 : MvPolynomial (Fin 8) K) := by
  have hp : ({7} : Finset (Fin 8)).powerset = {∅, {7}} := by decide
  have he : squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by ext v; simp [Multiaffine.squarefreeExponent_apply]
  have hs : squarefreeExponent ({7} : Finset (Fin 8)) = Finsupp.single 7 1 := by
    ext v
    simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply, eq_comm]
  simp [facePull, hp, he, hs]

private theorem cubePull_product {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ lowerOddSlots) (g : K × K × K × K) :
    cubePull (A * X 7) (fun _ ↦ g) =
      facePull lowerOddSlots (fun _ ↦ g) A * (C g.1 * X 7 + C g.2.1) *
      ((C g.2.2.1 * X 0 + C g.2.2.2) * (C g.2.2.1 * X 4 + C g.2.2.2) *
        (C g.2.2.1 * X 5 + C g.2.2.2) * (C g.2.2.1 * X 6 + C g.2.2.2)) := by
  rw [cubePull_mul_of_disjoint hA polyMA_X_seven hU
    (show (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} by simp) (by decide), facePull_X_seven]
  have hc : (lowerOddSlots ∪ {7})ᶜ = ({0, 4, 5, 6} : Finset (Fin 8)) := by decide
  rw [hc]
  simp only [prod_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    prod_singleton]
  ring

private theorem affine_constant_of_dvd {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0)
    {v : Fin 8} (hv : P.degreeOf v = 0) {a b : K}
    (hd : (C a * X v + C b) ∣ P) : a = 0 := by
  obtain ⟨F, rfl⟩ := hd
  obtain ⟨hA, hF⟩ := mul_ne_zero_iff.mp hP
  rw [degreeOf_mul_eq hA hF] at hv
  by_contra ha
  have hn : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single v 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hc : (C a * X v + C b : MvPolynomial (Fin 8) K).coeff (Finsupp.single v 1) ≠ 0 := by
    simpa [MvPolynomial.coeff_C, hn] using ha
  have hvar : v ∈ (C a * X v + C b : MvPolynomial (Fin 8) K).vars :=
    (mem_vars_iff_mem_support v).mpr ⟨_, mem_support_iff.mpr hc, by simp⟩
  exact (mem_vars_iff_degreeOf_ne_zero.mp hvar) (by omega)

private theorem diagonal_of_product_pull {A B : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hAU : A.vars ⊆ lowerOddSlots) (hBU : B.vars ⊆ lowerOddSlots) (hB0 : B ≠ 0)
    (κ : K) (g : K × K × K × K)
    (he : B * X 7 = C κ * cubePull (A * X 7) (fun _ ↦ g)) :
    g.2.2.1 = 0 ∧ g.2.1 = 0 := by
  have h0 : (C g.2.2.1 * X 0 + C g.2.2.2) ∣ B * X 7 := by
    refine ⟨C κ * facePull lowerOddSlots (fun _ ↦ g) A * (C g.1 * X 7 + C g.2.1) *
      ((C g.2.2.1 * X 4 + C g.2.2.2) * (C g.2.2.1 * X 5 + C g.2.2.2) *
        (C g.2.2.1 * X 6 + C g.2.2.2)), ?_⟩
    rw [he, cubePull_product hA hAU]
    ring
  have hz : (B * X 7).degreeOf 0 = 0 := by
    by_contra hn
    have hv := mem_vars_iff_degreeOf_ne_zero.mpr hn
    exact (by decide : (0 : Fin 8) ∉ OddSupportCommonOrbit.oddSlots)
      (vars_product_subset hBU hv)
  have hγ := affine_constant_of_dvd (mul_ne_zero hB0 (X_ne_zero 7)) hz h0
  let F := C κ * facePull lowerOddSlots (fun _ ↦ g) A *
      ((C g.2.2.1 * X 0 + C g.2.2.2) * (C g.2.2.1 * X 4 + C g.2.2.2) *
        (C g.2.2.1 * X 5 + C g.2.2.2) * (C g.2.2.1 * X 6 + C g.2.2.2))
  have he' : B * X 7 = F * (C g.1 * X 7 + C g.2.1) := by
    rw [he, cubePull_product hA hAU]
    dsimp only [F]
    ring
  have hF : F ≠ 0 := fun hz ↦ mul_ne_zero hB0 (X_ne_zero 7) (by rw [he', hz, zero_mul])
  have hface : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)
      (facePull lowerOddSlots (fun _ ↦ g) A) = facePull lowerOddSlots (fun _ ↦ g) A :=
    aeval_update_eq_self (seven_absent (vars_facePull_subset _ _ _)) 0
  have hFe : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) F = F := by
    simp only [F, map_mul, hface, map_add, aeval_C, algebraMap_eq, aeval_X]
    simp
  have hp := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) he'
  simp only [map_mul, aeval_X, update_self, mul_zero, hFe, map_add, aeval_C,
    algebraMap_eq, zero_add] at hp
  exact ⟨hγ, C_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left hF)⟩

private theorem scaling_of_product_pull {A B : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hAU : A.vars ⊆ lowerOddSlots) (hBU : B.vars ⊆ lowerOddSlots) (hB0 : B ≠ 0)
    {κ : K} (hκ : κ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (he : B * X 7 = C κ * cubePull (A * X 7) (fun _ ↦ g)) :
    ∃ k r : K, k ≠ 0 ∧ r ≠ 0 ∧ B = C k * dilate r A := by
  obtain ⟨hγ, hβ⟩ := diagonal_of_product_pull hA hAU hBU hB0 κ g he
  obtain ⟨a, b, c, d⟩ := g
  dsimp only at hγ hβ
  subst c
  subst b
  have ha : a ≠ 0 := left_ne_zero_of_mul (by simpa [gdet] using hg)
  have hd : d ≠ 0 := right_ne_zero_of_mul (by simpa [gdet] using hg)
  refine ⟨κ * d ^ 8 * (a / d), a / d,
    mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 8 hd)) (div_ne_zero ha hd),
    div_ne_zero ha hd, ?_⟩
  apply mul_right_cancel₀ (X_ne_zero (7 : Fin 8))
  rw [he, cubePull_diagonal (polyMA_trivar_product hA hAU) a d hd]
  simp only [dilate, map_mul, aeval_X, map_pow]
  ring

/-- Over any field, a common orbit between two nonzero trivariate vertex products is
exactly constrained by scalar/dilation/reflection. Only target nonvanishing is needed. -/
theorem trivarRel_of_comOrbit {A B : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hAU : A.vars ⊆ lowerOddSlots) (hBU : B.vars ⊆ lowerOddSlots) (hB0 : B ≠ 0)
    (h : ComOrbit (A * X 7) (B * X 7)) : TrivarRel A B := by
  obtain ⟨κ, hκ, e, g, hg, he⟩ := h
  cases e
  · simp only [Bool.cond_false] at he
    obtain ⟨k, r, hk, hr, he⟩ := scaling_of_product_pull hA hAU hBU hB0 hκ hg he
    exact ⟨k, r, hk, hr, Or.inl he⟩
  · simp only [Bool.cond_true, map_mul, rename_X,
      show Symmetry.gen 2 (7 : Fin 8) = 7 from rfl] at he
    obtain ⟨k, r, hk, hr, he⟩ := scaling_of_product_pull (polyMA_rename_gen_two hA)
      (rename_support hAU) hBU hB0 hκ hg he
    exact ⟨k, r, hk, hr, Or.inr he⟩

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {k : K} (hk : k ≠ 0) : U0DeclEquiv (evalP P) (evalP (C k * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v k).trans (hP v)), Or.inl ⟨k, hk, ?_⟩⟩
  funext f
  simp [evalP]

/-- Common dilation is realized using the original nineteen-pole admissibility witness;
arbitrary nonzero scaling of the content is realized by the declared scalar generator. -/
theorem u0DeclEquiv_trivar_scaled [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ lowerOddSlots) (h0 : A ≠ 0)
    {k r : K} (hk : k ≠ 0) (hr : r ≠ 0) :
    U0DeclEquiv (evalP (A * X 7)) (evalP ((C k * dilate r A) * X 7)) := by
  obtain ⟨v, hv⟩ := exists_regular_of_genericAgree (genericAgree_trivar_product hA hU h0)
  have hw : ∃ w, MobiusPoleWitness (evalP (A * X 7)) r 0 w :=
    ⟨Initial.ofCube v, hv, fun x _ ↦ by simpa using hr⟩
  have hs := u0DeclStep_cubePull_const (polyMA_trivar_product hA hU) (g := (r, 0, 0, 1))
    (by simpa [gdet] using hr) hw
  have he : cubePull (A * X 7) (fun _ ↦ (r, 0, 0, 1)) = C r * (dilate r A * X 7) := by
    rw [cubePull_scale (polyMA_trivar_product hA hU)]
    simp only [dilate, map_mul, aeval_X]
    ring
  rw [he] at hs
  have hD := polyMA_trivar_product (polyMA_dilate hA r) (vars_dilate_subset hA hU r)
  rw [mul_assoc]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hs)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (declared_scalar hD hr))
      (declared_scalar hD hk))

/-- The allowed reflection swaps slots `1` and `3` and fixes the middle and top slots. -/
theorem u0DeclEquiv_trivar_reflected {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hU : A.vars ⊆ lowerOddSlots) :
    U0DeclEquiv (evalP (A * X 7)) (evalP (rename (Symmetry.gen 2) A * X 7)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_trivar_product hA hU),
    multiAffine_evalP (polyMA_trivar_product (polyMA_rename_gen_two hA) (rename_support hU)),
    Or.inr (Or.inr (Or.inl ?_))⟩
  rw [evalP_rename_gen_two]
  simp only [map_mul, rename_X, show Symmetry.gen 2 (7 : Fin 8) = 7 from rfl]

/-- The exact original declared quotient of all nonzero trivariate multiaffine vertex
contents. Every coefficient stratum and arbitrary factorization are retained; no GA or
homogeneity premise is imposed, and target nonvanishing follows from the relation. -/
theorem u0DeclEquiv_trivar_product_iff [Infinite K] {A B : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hAU : A.vars ⊆ lowerOddSlots) (hA0 : A ≠ 0)
    (hBU : B.vars ⊆ lowerOddSlots) :
    U0DeclEquiv (evalP (A * X 7)) (evalP (B * X 7)) ↔ TrivarRel A B := by
  constructor
  · intro h
    have hG := (genericAgree_iff_of_u0DeclEquiv h).mp (genericAgree_trivar_product hA hAU hA0)
    have hB0 : B ≠ 0 := fun hz ↦ ne_zero_of_genericAgree_evalP hG (by simp [hz])
    exact trivarRel_of_comOrbit hA hAU hBU hB0
      (OddSupportCommonOrbit.comOrbit_of_u0DeclEquiv_oddSupport
        (polyMA_trivar_product hA hAU) (vars_product_subset hAU) h)
  · rintro ⟨k, r, hk, hr, rfl | rfl⟩
    · exact u0DeclEquiv_trivar_scaled hA hAU hA0 hk hr
    · exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_trivar_reflected hA hAU)
        (u0DeclEquiv_trivar_scaled (polyMA_rename_gen_two hA) (rename_support hAU)
          (rename_nonzero hA0) hk hr)

/-- Every squarefree coefficient transforms by its actual total-degree weight. This
identity is valid for any multiaffine polynomial, without a support restriction. -/
theorem coeff_dilate {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (r : K)
    (T : Finset (Fin 8)) :
    (dilate r A).coeff (squarefreeExponent T) = r ^ T.card * A.coeff (squarefreeExponent T) := by
  rw [← cubePull_scale hA, coeff_cubePull, sum_eq_single T]
  · rw [mul_comm]
    congr 1
    symm
    rw [← prod_const, ← Fintype.prod_ite_mem]
    refine prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ T <;> simp [hk]
  · intro S _ hST
    have : ∃ k, ¬ (k ∈ S ↔ k ∈ T) := by
      by_contra hne
      exact hST (Finset.ext fun k ↦ not_not.mp fun hk ↦ hne ⟨k, hk⟩)
    obtain ⟨k, hk⟩ := this
    rw [prod_eq_zero (mem_univ k), mul_zero]
    by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp_all
  · intro h
    exact absurd (mem_univ T) h

private theorem coefficients_ext {A B : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hAU : A.vars ⊆ lowerOddSlots)
    (hB : PolyMA B) (hBU : B.vars ⊆ lowerOddSlots)
    (hc : ∀ S ⊆ lowerOddSlots, A.coeff (squarefreeExponent S) = B.coeff (squarefreeExponent S)) :
    A = B := by
  rw [eq_sum_powerset_of_vars_subset hA hAU, eq_sum_powerset_of_vars_subset hB hBU]
  exact sum_congr rfl fun S hS ↦ by rw [Multiaffine.recover, Multiaffine.recover, hc S (mem_powerset.mp hS)]

private theorem vars_C_mul_subset (k : K) {A : MvPolynomial (Fin 8) K}
    (hU : A.vars ⊆ lowerOddSlots) : (C k * A).vars ⊆ lowerOddSlots := by
  intro v hv
  exact hU (by simpa using vars_mul (C k) A hv)

/-- The exact quotient as eight coefficient equations (indexed by the subsets of
`{1,2,3}`), with weights `0,1,1,1,2,2,2,3` and the optional reflection. Every zero
coefficient is retained. Target multiaffinity is required for this finite encoding. -/
theorem u0DeclEquiv_trivar_coefficients_iff [Infinite K] {A B : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hAU : A.vars ⊆ lowerOddSlots) (hA0 : A ≠ 0)
    (hB : PolyMA B) (hBU : B.vars ⊆ lowerOddSlots) :
    U0DeclEquiv (evalP (A * X 7)) (evalP (B * X 7)) ↔
      ∃ k r : K, k ≠ 0 ∧ r ≠ 0 ∧
        ((∀ S ⊆ lowerOddSlots, B.coeff (squarefreeExponent S) =
          k * r ^ S.card * A.coeff (squarefreeExponent S)) ∨
         (∀ S ⊆ lowerOddSlots, B.coeff (squarefreeExponent S) =
          k * r ^ S.card * (rename (Symmetry.gen 2) A).coeff (squarefreeExponent S))) := by
  rw [u0DeclEquiv_trivar_product_iff hA hAU hA0 hBU]
  constructor
  · rintro ⟨k, r, hk, hr, rfl | rfl⟩
    · exact ⟨k, r, hk, hr, Or.inl (fun S _ ↦ by rw [coeff_C_mul, coeff_dilate hA]; ring)⟩
    · exact ⟨k, r, hk, hr, Or.inr (fun S _ ↦ by
        rw [coeff_C_mul, coeff_dilate (polyMA_rename_gen_two hA)]; ring)⟩
  · rintro ⟨k, r, hk, hr, he | he⟩
    · refine ⟨k, r, hk, hr, Or.inl (coefficients_ext hB hBU
        (fun v ↦ (degreeOf_C_mul_le _ v k).trans (polyMA_dilate hA r v))
        (vars_C_mul_subset k (vars_dilate_subset hA hAU r)) ?_)⟩
      intro S hS
      rw [he S hS, coeff_C_mul, coeff_dilate hA]
      ring
    · refine ⟨k, r, hk, hr, Or.inr (coefficients_ext hB hBU
        (fun v ↦ (degreeOf_C_mul_le _ v k).trans (polyMA_dilate (polyMA_rename_gen_two hA) r v))
        (vars_C_mul_subset k (vars_dilate_subset (polyMA_rename_gen_two hA) (rename_support hAU) r)) ?_)⟩
      intro S hS
      rw [he S hS, coeff_C_mul, coeff_dilate (polyMA_rename_gen_two hA)]
      ring

/-- A constant/cubic chart on the three odd content slots. -/
def cubicContent (a : K) : MvPolynomial (Fin 8) K := 1 + C a * mono lowerOddSlots

private theorem polyMA_cubicContent (a : K) : PolyMA (cubicContent a) := fun v ↦ by
  exact (degreeOf_add_le v 1 _).trans (max_le (by simp)
    ((degreeOf_C_mul_le _ v a).trans (polyMA_mono lowerOddSlots v)))

private theorem vars_cubicContent (a : K) : (cubicContent a).vars ⊆ lowerOddSlots := by
  intro v hv
  have hm : (mono lowerOddSlots : MvPolynomial (Fin 8) K).vars = lowerOddSlots := by
    rw [mono, Multiaffine.prod_X_eq_monomial, vars_monomial one_ne_zero,
      Multiaffine.squarefreeExponent_support]
  have h := vars_add_subset 1 (C a * mono lowerOddSlots) hv
  simp only [vars_one, empty_union] at h
  have h' := vars_mul (C a) (mono lowerOddSlots) h
  simpa [hm] using h'

private theorem coeff_cubicContent (a : K) (S : Finset (Fin 8)) :
    (cubicContent a).coeff (squarefreeExponent S) =
      (if S = ∅ then 1 else 0) + (if S = lowerOddSlots then a else 0) := by
  have h1 : (1 : MvPolynomial (Fin 8) K) = mono ∅ := by simp [mono]
  rw [cubicContent, h1]
  simp only [mono, Multiaffine.prod_X_eq_monomial]
  by_cases h0 : S = ∅ <;> by_cases hL : S = lowerOddSlots <;>
    simp [h0, hL, eq_comm, Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem cubicContent_nonzero (a : K) : cubicContent a ≠ 0 := by
  intro hz
  have hc := congrArg (fun A ↦ A.coeff (squarefreeExponent ∅)) hz
  have hL : (∅ : Finset (Fin 8)) ≠ lowerOddSlots := by decide
  simp [coeff_cubicContent, hL] at hc

private theorem rename_cubicContent (a : K) :
    rename (Symmetry.gen 2) (cubicContent a) = cubicContent a := by
  rw [cubicContent, map_add, map_one, map_mul, rename_C, rename_mono]
  have h : lowerOddSlots.image (Symmetry.gen 2) = lowerOddSlots := by decide
  rw [h]

/-- Over an arbitrary infinite field, the mixed constant/cubic chart retains precisely
a cube-class modulus. The zero cubic coefficient is included as the constant boundary. -/
theorem u0DeclEquiv_constant_cubic_iff [Infinite K] (a b : K) :
    U0DeclEquiv (evalP (cubicContent a * X 7)) (evalP (cubicContent b * X 7)) ↔
      ∃ r : K, r ≠ 0 ∧ b = r ^ 3 * a := by
  rw [u0DeclEquiv_trivar_coefficients_iff (polyMA_cubicContent a) (vars_cubicContent a)
    (cubicContent_nonzero a) (polyMA_cubicContent b) (vars_cubicContent b)]
  simp only [rename_cubicContent, or_self]
  have hL : (∅ : Finset (Fin 8)) ≠ lowerOddSlots := by decide
  constructor
  · rintro ⟨k, r, hk, hr, he⟩
    have h0 := he ∅ (empty_subset _)
    have h3 := he lowerOddSlots (Subset.refl _)
    simp [coeff_cubicContent, hL] at h0
    simp [coeff_cubicContent, lowerOddSlots] at h3
    exact ⟨r, hr, by simpa [← h0] using h3⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨1, r, one_ne_zero, hr, fun S hS ↦ ?_⟩
    by_cases h0 : S = ∅
    · simp [coeff_cubicContent, h0, hL]
    · by_cases hL : S = lowerOddSlots
      · simp [coeff_cubicContent, hL, lowerOddSlots]
      · simp [coeff_cubicContent, h0, hL]

end

end IntegrableSystems.CubeType.MixedTrivarVertexQuotient
