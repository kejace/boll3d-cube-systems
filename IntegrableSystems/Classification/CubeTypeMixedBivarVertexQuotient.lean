module

public import IntegrableSystems.Classification.CubeTypeMixedVertexObstruction
public import IntegrableSystems.Classification.CubeTypeN2Cover

/-!
# The declared quotient of arbitrary bivariate vertex content

The content may have arbitrary constant, linear, and bilinear coefficients at slots
`1` and `3`. No coefficient, factorization, or homogeneity stratum is discarded.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedBivarVertexQuotient

open Function Finset MvPolynomial HomRedDecl HomRedFactor
open Multiaffine (squarefreeExponent)

noncomputable section

variable {K : Type*} [Field K]

/-- Coefficient order: constant, slot `1`, slot `3`, and the product of both slots. -/
def bivar (c : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  C (c 0) + C (c 1) * X 1 + C (c 2) * X 3 + C (c 3) * (X 1 * X 3)

/-- The bivariate content times the top vertex kernel. -/
def vertex (c : Fin 4 → K) : MvPolynomial (Fin 8) K := bivar c * X 7

/-- The four squarefree coefficients on the two reflected slots. -/
def coefficients (A : MvPolynomial (Fin 8) K) : Fin 4 → K :=
  ![A.coeff (squarefreeExponent ∅), A.coeff (squarefreeExponent {1}),
    A.coeff (squarefreeExponent {3}), A.coeff (squarefreeExponent {1, 3})]

private theorem bivar_mono (c : Fin 4 → K) :
    bivar c = C (c 0) * mono ∅ + C (c 1) * mono {1} + C (c 2) * mono {3} +
      C (c 3) * mono {1, 3} := by
  simp [bivar, mono]

/-- The encoding recovers exactly its four specified coefficients. -/
theorem coefficients_bivar (c : Fin 4 → K) : coefficients (bivar c) = c := by
  have h0 : ({1, 3} : Finset (Fin 8)) ≠ ∅ := by decide
  have h1 : ({1, 3} : Finset (Fin 8)) ≠ {1} := by decide
  have h3 : ({1, 3} : Finset (Fin 8)) ≠ {3} := by decide
  funext i
  fin_cases i <;> simp only [coefficients] <;>
    simp only [bivar_mono, mono, Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one] <;>
    simp [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff,
      h0, h1, h3, Ne.symm h0, Ne.symm h1, Ne.symm h3]

/-- Every multiaffine polynomial supported on these two slots has this encoding. -/
theorem bivar_coefficients {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hU : A.vars ⊆ ({1, 3} : Finset (Fin 8))) : bivar (coefficients A) = A := by
  have hp : ({1, 3} : Finset (Fin 8)).powerset = {∅, {1}, {3}, {1, 3}} := by decide
  conv_rhs => rw [eq_sum_powerset_of_vars_subset hA hU, hp]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [bivar, coefficients, Multiaffine.recover]
  ring

/-- The coefficient encoding is injective, over any field. -/
theorem bivar_injective : Injective (bivar (K := K)) := fun c d h ↦ by
  simpa only [coefficients_bivar] using congrArg coefficients h

private theorem degreeOf_bivar (c : Fin 4 → K) (v : Fin 8) :
    (bivar c).degreeOf v ≤ if v ∈ ({1, 3} : Finset (Fin 8)) then 1 else 0 := by
  rw [bivar_mono]
  have hd (S : Finset (Fin 8)) (a : K) :
      (C a * mono S : MvPolynomial (Fin 8) K).degreeOf v ≤ if v ∈ S then 1 else 0 := by
    refine (degreeOf_C_mul_le _ v a).trans ?_
    rw [mono, Multiaffine.prod_X_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero]
    simp [Multiaffine.squarefreeExponent_apply]
  refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simpa using hd {1, 3} (c 3)))
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
    · exact (hd ∅ (c 0)).trans (by simp)
    · exact (hd {1} (c 1)).trans (by simp only [mem_singleton, mem_insert]; split_ifs <;> omega)
  · exact (hd {3} (c 2)).trans (by simp only [mem_singleton, mem_insert]; split_ifs <;> omega)

/-- All coefficient data give multiaffine content. -/
theorem polyMA_bivar (c : Fin 4 → K) : PolyMA (bivar c) := fun v ↦
  (degreeOf_bivar c v).trans (by split_ifs <;> omega)

/-- Content support never leaves the two indicated slots. -/
theorem vars_bivar_subset (c : Fin 4 → K) : (bivar c).vars ⊆ ({1, 3} : Finset (Fin 8)) := by
  intro v hv
  by_contra h
  exact (mem_vars_iff_degreeOf_ne_zero.mp hv)
    (Nat.eq_zero_of_le_zero (by simpa [h] using degreeOf_bivar c v))

/-- All displayed vertex polynomials are multiaffine. -/
theorem polyMA_vertex (c : Fin 4 → K) : PolyMA (vertex c) :=
  polyMA_mul_of_disjoint (polyMA_bivar c) (fun v ↦ by simp [degreeOf_X]; split_ifs <;> omega)
    (vars_bivar_subset c) (show (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} by simp) (by decide)

private theorem bivar_ne_zero {c : Fin 4 → K} (hc : c ≠ 0) : bivar c ≠ 0 := by
  intro hz
  apply hc
  have h := congrArg coefficients hz
  rw [coefficients_bivar] at h
  rw [h]
  ext i
  fin_cases i <;> simp [coefficients]

private theorem vertex_ne_zero {c : Fin 4 → K} (hc : c ≠ 0) : vertex c ≠ 0 :=
  mul_ne_zero (bivar_ne_zero hc) (X_ne_zero 7)

private theorem cubePull_add (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp [cubePull, add_mul, sum_add_distrib]

private theorem vertex_mono (c : Fin 4 → K) :
    vertex c = C (c 0) * mono {7} + C (c 1) * mono {1, 7} +
      C (c 2) * mono {3, 7} + C (c 3) * mono {1, 3, 7} := by
  simp [vertex, bivar, mono]
  ring

private def num (μ : Fin 8 → K × K × K × K) (k : Fin 8) : MvPolynomial (Fin 8) K :=
  C (μ k).1 * X k + C (μ k).2.1

private def den (μ : Fin 8 → K × K × K × K) (k : Fin 8) : MvPolynomial (Fin 8) K :=
  C (μ k).2.2.1 * X k + C (μ k).2.2.2

private def transformedContent (c : Fin 4 → K) (μ : Fin 8 → K × K × K × K) :
    MvPolynomial (Fin 8) K :=
  C (c 0) * den μ 1 * den μ 3 + C (c 1) * num μ 1 * den μ 3 +
    C (c 2) * den μ 1 * num μ 3 + C (c 3) * num μ 1 * num μ 3

private theorem cubePull_vertex (c : Fin 4 → K) (μ : Fin 8 → K × K × K × K) :
    cubePull (vertex c) μ = transformedContent c μ * num μ 7 *
      (den μ 0 * den μ 2 * den μ 4 * den μ 5 * den μ 6) := by
  rw [vertex_mono, cubePull_add, cubePull_add, cubePull_add]
  simp only [cubePull_C_mul, cubePull_mono]
  have h7 : ({7} : Finset (Fin 8))ᶜ = {0, 1, 2, 3, 4, 5, 6} := by decide
  have h17 : ({1, 7} : Finset (Fin 8))ᶜ = {0, 2, 3, 4, 5, 6} := by decide
  have h37 : ({3, 7} : Finset (Fin 8))ᶜ = {0, 1, 2, 4, 5, 6} := by decide
  have h137 : ({1, 3, 7} : Finset (Fin 8))ᶜ = {0, 2, 4, 5, 6} := by decide
  rw [h7, h17, h37, h137]
  simp [transformedContent, num, den]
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

private theorem vertex_degree_zero (c : Fin 4 → K) {v : Fin 8}
    (h1 : v ≠ 1) (h3 : v ≠ 3) (h7 : v ≠ 7) : (vertex c).degreeOf v = 0 := by
  have hb : (bivar c).degreeOf v = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [h1, h3] using degreeOf_bivar c v)
  apply Nat.eq_zero_of_le_zero
  simpa [vertex, hb, degreeOf_X, h7] using degreeOf_mul_le v (bivar c) (X 7)

private theorem diagonal_of_vertex_pull {c d : Fin 4 → K} (hd : d ≠ 0) {κ : K}
    (E O : K × K × K × K)
    (he : vertex d = C κ * cubePull (vertex c) (parMu E O)) :
    E.2.2.1 = 0 ∧ O.2.2.1 = 0 ∧ O.2.1 = 0 := by
  let μ := parMu E O
  have h0 : den μ 0 ∣ vertex d := by
    refine ⟨C κ * transformedContent c μ * num μ 7 *
      (den μ 2 * den μ 4 * den μ 5 * den μ 6), ?_⟩
    rw [he, cubePull_vertex]
    ring
  have h2 : den μ 2 ∣ vertex d := by
    refine ⟨C κ * transformedContent c μ * num μ 7 *
      (den μ 0 * den μ 4 * den μ 5 * den μ 6), ?_⟩
    rw [he, cubePull_vertex]
    ring
  have hγE : E.2.2.1 = 0 := affine_constant_of_dvd (vertex_ne_zero hd)
    (vertex_degree_zero d (by decide) (by decide) (by decide)) h0
  have hγO : O.2.2.1 = 0 := affine_constant_of_dvd (vertex_ne_zero hd)
    (vertex_degree_zero d (by decide) (by decide) (by decide)) h2
  let F := C κ * transformedContent c μ * (den μ 0 * den μ 2 * den μ 4 * den μ 5 * den μ 6)
  have he' : vertex d = F * (C O.1 * X 7 + C O.2.1) := by
    rw [he, cubePull_vertex]
    change C κ * (transformedContent c μ * (C O.1 * X 7 + C O.2.1) * _) = _
    dsimp only [F]
    ring
  have hF : F ≠ 0 := fun hz ↦ vertex_ne_zero hd (by rw [he', hz, zero_mul])
  have hFe : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) F = F := by
    simp [F, transformedContent, num, den, μ]
  have hde : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) (vertex d) = 0 := by
    simp [vertex, bivar]
  have hp := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) he'
  rw [hde, map_mul, hFe] at hp
  simp only [map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, update_self,
    mul_zero, zero_add] at hp
  refine ⟨hγE, hγO, (C_injective (Fin 8) K) ?_⟩
  simpa using (mul_eq_zero.mp hp.symm).resolve_left hF

/-- The coefficient action of scalar multiplication and common dilation. -/
def scaled (c : Fin 4 → K) (k r : K) : Fin 4 → K :=
  ![k * c 0, k * r * c 1, k * r * c 2, k * r ^ 2 * c 3]

/-- Reflection interchanges only the two linear coefficients. -/
def swapped (c : Fin 4 → K) : Fin 4 → K := ![c 0, c 2, c 1, c 3]

/-- Exact weighted coefficient relation, retaining all vanishing coefficient strata. -/
def CoeffRel (c d : Fin 4 → K) : Prop :=
  ∃ k r : K, k ≠ 0 ∧ r ≠ 0 ∧ (d = scaled c k r ∨ d = scaled (swapped c) k r)

private theorem diagonal_pull (c : Fin 4 → K) (κ : K) (E O : K × K × K × K)
    (hE : E.2.2.1 = 0) (hO : O.2.2.1 = 0) (hβ : O.2.1 = 0) :
    C κ * cubePull (vertex c) (parMu E O) =
      vertex ![κ * E.2.2.2 ^ 4 * O.2.2.2 ^ 3 * O.1 * c 0,
        κ * E.2.2.2 ^ 4 * O.2.2.2 ^ 2 * O.1 ^ 2 * c 1,
        κ * E.2.2.2 ^ 4 * O.2.2.2 ^ 2 * O.1 ^ 2 * c 2,
        κ * E.2.2.2 ^ 4 * O.2.2.2 * O.1 ^ 3 * c 3] := by
  rw [cubePull_vertex]
  simp [transformedContent, num, den, parMu, hE, hO, hβ, vertex, bivar, map_mul, map_pow]
  ring

private theorem coefficient_action_of_pull {c d : Fin 4 → K} (hd : d ≠ 0) {κ : K}
    (hκ : κ ≠ 0) (E O : K × K × K × K) (hE : gdet E ≠ 0) (hO : gdet O ≠ 0)
    (he : vertex d = C κ * cubePull (vertex c) (parMu E O)) :
    ∃ k r : K, k ≠ 0 ∧ r ≠ 0 ∧ d = scaled c k r := by
  obtain ⟨hγE, hγO, hβ⟩ := diagonal_of_vertex_pull hd E O he
  have hδE : E.2.2.2 ≠ 0 := right_ne_zero_of_mul (by simpa [gdet, hγE] using hE)
  have hα : O.1 ≠ 0 := left_ne_zero_of_mul (by simpa [gdet, hγO] using hO)
  have hδ : O.2.2.2 ≠ 0 := right_ne_zero_of_mul (by simpa [gdet, hγO] using hO)
  refine ⟨κ * E.2.2.2 ^ 4 * O.2.2.2 ^ 3 * O.1, O.1 / O.2.2.2,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 4 hδE)) (pow_ne_zero 3 hδ)) hα,
    div_ne_zero hα hδ, ?_⟩
  apply bivar_injective
  apply mul_right_cancel₀ (X_ne_zero (7 : Fin 8))
  change vertex d = vertex _
  rw [he, diagonal_pull c κ E O hγE hγO hβ]
  congr 1
  ext i
  fin_cases i <;> simp [scaled] <;> field_simp [hδ] <;> simp

private theorem rename_vertex (c : Fin 4 → K) :
    rename (Symmetry.gen 2) (vertex c) = vertex (swapped c) := by
  simp only [vertex, bivar, map_mul, map_add, rename_X, rename_C]
  change (C (c 0) + C (c 1) * X 3 + C (c 2) * X 1 + C (c 3) * (X 3 * X 1)) * X 7 = _
  simp [swapped]
  ring

/-- Every parity-orbit identification between nonzero bivariate vertex members already
satisfies the weighted coefficient relation, over any field. -/
theorem coeffRel_of_parOrbit {c d : Fin 4 → K} (hd : d ≠ 0)
    (h : ParOrbit (vertex c) (vertex d)) : CoeffRel c d := by
  obtain ⟨κ, hκ, e, E, O, hE, hO, he⟩ := h
  cases e
  · simp only [Bool.cond_false] at he
    obtain ⟨k, r, hk, hr, hd'⟩ := coefficient_action_of_pull hd hκ E O hE hO he
    exact ⟨k, r, hk, hr, Or.inl hd'⟩
  · simp only [Bool.cond_true, rename_vertex] at he
    obtain ⟨k, r, hk, hr, hd'⟩ := coefficient_action_of_pull hd hκ E O hE hO he
    exact ⟨k, r, hk, hr, Or.inr hd'⟩

/-- Every nonzero coefficient vector gives original generic agreement over an infinite
field. In particular, irreducible mixed content and all lower-degree strata are retained. -/
theorem genericAgree_vertex [Infinite K] {c : Fin 4 → K} (hc : c ≠ 0) :
    GenericAgree (evalP (vertex c)) := by
  have h7 : (7 : Fin 8) ∉ (bivar c).vars := fun h ↦ by
    have := vars_bivar_subset c h
    simp at this
  apply (genericAgree_mul_X_seven_iff h7 (polyMA_bivar c)).mpr
  simpa [baseFace, bivar] using bivar_ne_zero hc

omit [Field K] in
private theorem swapped_swapped (c : Fin 4 → K) : swapped (swapped c) = c := by
  funext i
  fin_cases i <;> rfl

private theorem swapped_ne_zero {c : Fin 4 → K} (hc : c ≠ 0) : swapped c ≠ 0 := by
  intro hz
  apply hc
  rw [← swapped_swapped c, hz]
  funext i
  fin_cases i <;> rfl

private theorem vertex_scaled_scalar (c : Fin 4 → K) (k r : K) :
    vertex (scaled c k r) = C k * vertex (scaled c 1 r) := by
  simp [vertex, bivar, scaled, map_mul, map_pow]
  ring

private theorem cubePull_scale (c : Fin 4 → K) (r : K) :
    cubePull (vertex c) (fun _ ↦ (r, 0, 0, 1)) = C r * vertex (scaled c 1 r) := by
  rw [cubePull_vertex]
  simp [transformedContent, num, den, vertex, bivar, scaled, map_mul, map_pow]
  ring

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {k : K} (hk : k ≠ 0) : U0DeclEquiv (evalP P) (evalP (C k * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v k).trans (hP v)), Or.inl ⟨k, hk, ?_⟩⟩
  funext f
  simp [evalP]

/-- Every nonzero weighted scalar/dilation action is realized by the original declared
relation, with the actual nineteen-pole witness supplied by source generic agreement. -/
theorem u0DeclEquiv_vertex_scaled [Infinite K] {c : Fin 4 → K} (hc : c ≠ 0)
    {k r : K} (hk : k ≠ 0) (hr : r ≠ 0) :
    U0DeclEquiv (evalP (vertex c)) (evalP (vertex (scaled c k r))) := by
  obtain ⟨v, hv⟩ := exists_regular_of_genericAgree (genericAgree_vertex hc)
  have hw : ∃ w, MobiusPoleWitness (evalP (vertex c)) r 0 w :=
    ⟨Initial.ofCube v, hv, fun x _ ↦ by simpa using hr⟩
  have hs := u0DeclStep_cubePull_const (polyMA_vertex c) (g := (r, 0, 0, 1))
    (by simpa [gdet] using hr) hw
  rw [cubePull_scale] at hs
  rw [vertex_scaled_scalar]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hs)
    (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (declared_scalar (polyMA_vertex _) hr))
      (declared_scalar (polyMA_vertex _) hk))

/-- Reflection swaps the two linear coefficients and fixes the other two. -/
theorem u0DeclEquiv_vertex_swapped (c : Fin 4 → K) :
    U0DeclEquiv (evalP (vertex c)) (evalP (vertex (swapped c))) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertex c),
    multiAffine_evalP (polyMA_vertex _), Or.inr (Or.inr (Or.inl ?_))⟩
  rw [evalP_rename_gen_two, rename_vertex]

/-- Exact four-coefficient classification under the original declared relation. Only the
source vector must be nonzero; the zero target is excluded by the conclusion itself. -/
theorem u0DeclEquiv_vertex_iff [Infinite K] {c : Fin 4 → K} (hc : c ≠ 0) (d : Fin 4 → K) :
    U0DeclEquiv (evalP (vertex c)) (evalP (vertex d)) ↔ CoeffRel c d := by
  constructor
  · intro h
    have hG := (genericAgree_iff_of_u0DeclEquiv h).mp (genericAgree_vertex hc)
    have hd : d ≠ 0 := by
      intro hz
      exact ne_zero_of_genericAgree_evalP hG (by simp [vertex, bivar, hz])
    exact coeffRel_of_parOrbit hd (parOrbit_of_u0DeclEquiv (polyMA_vertex c) (polyMA_vertex d) h)
  · rintro ⟨k, r, hk, hr, rfl | rfl⟩
    · exact u0DeclEquiv_vertex_scaled hc hk hr
    · exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_vertex_swapped c)
        (u0DeclEquiv_vertex_scaled (swapped_ne_zero hc) hk hr)

/-- Literal common dilation on the polynomial content. -/
def dilate (r : K) (A : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (fun v ↦ C r * X v) A

/-- An intrinsic polynomial action: nonzero scalar times common dilation, optionally
preceded by the allowed reflection. No declared relation occurs in this definition. -/
def BivarRel (A B : MvPolynomial (Fin 8) K) : Prop :=
  ∃ k r : K, k ≠ 0 ∧ r ≠ 0 ∧
    (B = C k * dilate r A ∨ B = C k * dilate r (rename (Symmetry.gen 2) A))

private theorem bivar_scaled (c : Fin 4 → K) (k r : K) :
    bivar (scaled c k r) = C k * dilate r (bivar c) := by
  simp [bivar, scaled, dilate, map_mul, map_pow]
  ring

private theorem rename_bivar (c : Fin 4 → K) :
    rename (Symmetry.gen 2) (bivar c) = bivar (swapped c) := by
  apply mul_right_cancel₀ (X_ne_zero (7 : Fin 8))
  simpa only [vertex, map_mul, rename_X, show Symmetry.gen 2 (7 : Fin 8) = 7 from rfl]
    using rename_vertex c

/-- The weighted coefficient relation is exactly the intrinsic polynomial action. -/
theorem coeffRel_iff_bivarRel (c d : Fin 4 → K) :
    CoeffRel c d ↔ BivarRel (bivar c) (bivar d) := by
  constructor
  · rintro ⟨k, r, hk, hr, rfl | rfl⟩
    · exact ⟨k, r, hk, hr, Or.inl (bivar_scaled c k r)⟩
    · exact ⟨k, r, hk, hr, Or.inr (by rw [rename_bivar, bivar_scaled])⟩
  · rintro ⟨k, r, hk, hr, he | he⟩
    · exact ⟨k, r, hk, hr, Or.inl (bivar_injective (he.trans (bivar_scaled c k r).symm))⟩
    · rw [rename_bivar] at he
      exact ⟨k, r, hk, hr, Or.inr (bivar_injective (he.trans (bivar_scaled _ k r).symm))⟩

/-- Original generic agreement for every nonzero multiaffine content on these two slots,
without an encoding, factorization, or homogeneity hypothesis. -/
theorem genericAgree_bivar_product [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hAU : A.vars ⊆ ({1, 3} : Finset (Fin 8))) (hA0 : A ≠ 0) :
    GenericAgree (evalP (A * X 7)) := by
  have hc : coefficients A ≠ 0 := by
    intro hz
    apply hA0
    rw [← bivar_coefficients hA hAU, hz]
    simp [bivar]
  simpa only [vertex, bivar_coefficients hA hAU] using genericAgree_vertex hc

/-- Complete named-sector quotient for arbitrary bivariate multiaffine content. Content
may be reducible or irreducible and have any vanishing coefficients; no homogeneity or GA
premise is imposed. Target content need not be separately assumed nonzero. -/
theorem u0DeclEquiv_bivar_product_iff [Infinite K] {A B : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hAU : A.vars ⊆ ({1, 3} : Finset (Fin 8))) (hA0 : A ≠ 0)
    (hB : PolyMA B) (hBU : B.vars ⊆ ({1, 3} : Finset (Fin 8))) :
    U0DeclEquiv (evalP (A * X 7)) (evalP (B * X 7)) ↔ BivarRel A B := by
  have hc : coefficients A ≠ 0 := by
    intro hz
    apply hA0
    rw [← bivar_coefficients hA hAU, hz]
    simp [bivar]
  rw [← bivar_coefficients hA hAU, ← bivar_coefficients hB hBU]
  exact (u0DeclEquiv_vertex_iff hc _).trans (coeffRel_iff_bivarRel _ _)

/-- A mixed constant/bilinear chart retains a square-class modulus over general infinite
fields. The zero bilinear coefficient remains included as the constant-content boundary. -/
theorem u0DeclEquiv_constant_bilinear_iff [Infinite K] (a b : K) :
    U0DeclEquiv (evalP (vertex ![1, 0, 0, a])) (evalP (vertex ![1, 0, 0, b])) ↔
      ∃ r : K, r ≠ 0 ∧ b = r ^ 2 * a := by
  have hc : (![1, 0, 0, a] : Fin 4 → K) ≠ 0 := by
    intro hz
    have h := congrFun hz 0
    simp at h
  rw [u0DeclEquiv_vertex_iff hc]
  constructor
  · rintro ⟨k, r, hk, hr, he | he⟩
    all_goals
      have h0 := congrFun he 0
      have h3 := congrFun he 3
      simp [scaled, swapped] at h0 h3
      exact ⟨r, hr, by simpa [← h0] using h3⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨1, r, one_ne_zero, hr, Or.inl ?_⟩
    funext i
    fin_cases i <;> simp [scaled]

end

end IntegrableSystems.CubeType.MixedBivarVertexQuotient
