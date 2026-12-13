module

public import IntegrableSystems.Classification.CubeTypeHomQuarticBinomials
public import IntegrableSystems.Classification.CubeTypeN2Cover
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Polynomial properties of complementary quartic binomials

Every listed complementary-support quartic with nonzero parameter is irreducible
and has all eight variables over any field. All parameters give homogeneous,
multiaffine polynomials. In characteristic zero over an infinite field, their
generic-agreement classification is exactly the seven indices proved in the
companion module. This is a classification within complementary binomials;
it does not cover arbitrary homogeneous quartics, complete O2, or solve BHCC.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.CubeType.QuarticBinomials

open Finset MvPolynomial Multiaffine

variable {K : Type*} [Field K]

/-- The actual multivariate polynomial of a listed complementary binomial. -/
def binomialPoly (i : Fin 35) (κ : K) : MvPolynomial (Fin 8) K :=
  (∏ j ∈ support i, X j) - C κ * ∏ j ∈ complement i, X j

private theorem binomialPoly_monomials (i : Fin 35) (κ : K) :
    binomialPoly i κ = monomial (squarefreeExponent (support i)) 1 +
      monomial (squarefreeExponent (complement i)) (-κ) := by
  simp only [binomialPoly, prod_X_eq_monomial, C_mul_monomial, mul_one,
    sub_eq_add_neg, map_neg]

private theorem exponents_ne (i : Fin 35) :
    squarefreeExponent (support i) ≠ squarefreeExponent (complement i) := by
  intro h
  have h7 := congrArg (fun d : Fin 8 →₀ ℕ ↦ d 7) h
  simp [squarefreeExponent_apply, (support_complement i).2.1,
    (support_complement i).2.2] at h7

private theorem binomialPoly_support (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    (binomialPoly i κ).support =
      {squarefreeExponent (support i), squarefreeExponent (complement i)} := by
  ext d
  rw [mem_support_iff, binomialPoly_monomials]
  by_cases ha : squarefreeExponent (support i) = d
  · subst d
    simp [coeff_monomial, exponents_ne i, (exponents_ne i).symm]
  · by_cases hb : squarefreeExponent (complement i) = d
    · subst d
      simp [coeff_monomial, exponents_ne i, hκ]
    · simp [coeff_monomial, ha, hb, Ne.symm ha, Ne.symm hb]

/-- Evaluation recovers the equation used in the agreement classification. -/
theorem evalP_binomialPoly (i : Fin 35) (κ : K) :
    evalP (binomialPoly i κ) = equation i κ := by
  rw [equation_eq_products]
  funext f
  simp [evalP, binomialPoly, (support_complement i).2.2]

/-- A nonzero complementary binomial is irreducible over every field. -/
theorem irreducible_binomialPoly (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    Irreducible (binomialPoly i κ) := by
  have hs := binomialPoly_support i hκ
  apply MvPolynomial.irreducible_of_disjoint_support
    (d := squarefreeExponent (support i)) (i := (7 : Fin 8))
  · rw [hs]
    exact ⟨_, by simp, _, by simp, exponents_ne i⟩
  · rw [hs]; simp
  · simp [squarefreeExponent_apply, (support_complement i).2.1]
  · intro a ha b hb hab
    have ha' : a = squarefreeExponent (support i) ∨
        a = squarefreeExponent (complement i) := by simpa [hs] using ha
    have hb' : b = squarefreeExponent (support i) ∨
        b = squarefreeExponent (complement i) := by simpa [hs] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact (hab rfl).elim
    · simpa only [Function.onFun, squarefreeExponent_support, (support_complement i).2.2] using
        (disjoint_compl_right : Disjoint (support i) (support i)ᶜ)
    · simpa only [Function.onFun, squarefreeExponent_support, (support_complement i).2.2] using
        (disjoint_compl_left : Disjoint (support i)ᶜ (support i))
    · exact (hab rfl).elim
  · intro r hr
    apply isUnit_of_dvd_one
    simpa [binomialPoly_monomials, map_add, coeff_monomial,
      exponents_ne i, (exponents_ne i).symm] using hr (squarefreeExponent (support i))

/-- Both nonzero monomials together use every cube vertex. -/
theorem vars_binomialPoly (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    (binomialPoly i κ).vars = univ := by
  apply Finset.eq_univ_of_forall
  intro v
  rw [mem_vars_iff_mem_support]
  by_cases hv : v ∈ support i
  · refine ⟨squarefreeExponent (support i), ?_, ?_⟩
    · rw [binomialPoly_support i hκ]; simp
    · simpa [squarefreeExponent_support] using hv
  · refine ⟨squarefreeExponent (complement i), ?_, ?_⟩
    · rw [binomialPoly_support i hκ]; simp
    · simpa [squarefreeExponent_support, (support_complement i).2.2] using hv

private theorem exponent_degree (S : Finset (Fin 8)) :
    (squarefreeExponent S).degree = S.card := by
  simp [Finsupp.degree_apply, squarefreeExponent_support, squarefreeExponent_apply]

private theorem complement_card (i : Fin 35) : (complement i).card = 4 := by
  fin_cases i <;> decide

/-- Every parameter gives a homogeneous polynomial of degree four. -/
theorem homogeneous_binomialPoly (i : Fin 35) (κ : K) :
    (binomialPoly i κ).IsHomogeneous 4 := by
  rw [binomialPoly_monomials]
  apply IsHomogeneous.add
  · exact isHomogeneous_monomial _ (by rw [exponent_degree, (support_complement i).1])
  · exact isHomogeneous_monomial _ (by rw [exponent_degree, complement_card])

/-- Every variable has polynomial degree at most one, including at zero parameter. -/
theorem polyMA_binomialPoly (i : Fin 35) (κ : K) : PolyMA (binomialPoly i κ) := by
  intro v
  by_cases hκ : κ = 0
  · subst κ
    rw [binomialPoly_monomials]
    simpa [degreeOf_monomial_eq, one_ne_zero] using squarefreeExponent_le_one (support i) v
  · rw [degreeOf_le_iff]
    intro d hd
    rw [binomialPoly_support i hκ] at hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact squarefreeExponent_le_one _ _
    · have hd' := Finset.mem_singleton.mp hd
      subst d
      exact squarefreeExponent_le_one _ _

/-- Exactly seven irreducible full-support complementary binomial families agree. -/
theorem genericAgree_binomialPoly_iff [CharZero K] [Infinite K]
    (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    GenericAgree (evalP (binomialPoly i κ)) ↔ i ∈ agreeingIndices := by
  rw [evalP_binomialPoly]
  exact genericAgree_equation_iff i hκ

end IntegrableSystems.CubeType.QuarticBinomials
