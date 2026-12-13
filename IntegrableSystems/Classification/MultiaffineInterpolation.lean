module

public import IntegrableSystems.Classification.Multiaffine
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Exact recovery and completeness of squarefree polynomial coefficients

Finite subsets of sites give distinct zero-or-one exponent vectors. Extracting
the corresponding actual multivariate-polynomial coefficient recovers the input
coefficient exactly, so the full multiaffine ansatz is faithful.
Conversely, every polynomial of degree at most one in each variable has exactly
one such coefficient family.

These are polynomial-level statements in every characteristic. They neither
classify consistent cube equations nor quotient coefficients by symmetries or
changes of field variables.
-/

@[expose] public section

namespace IntegrableSystems.Multiaffine

open scoped BigOperators

noncomputable section

variable {Site K : Type*} [DecidableEq Site]

/-- The exponent vector of one squarefree support. -/
def squarefreeExponent (s : Finset Site) : Site →₀ ℕ :=
  Finsupp.indicator s (fun _ _ ↦ 1)

/-- Each site occurs with exponent one or zero according to support membership. -/
theorem squarefreeExponent_apply (s : Finset Site) (v : Site) :
    squarefreeExponent s v = if v ∈ s then 1 else 0 := by
  simp [squarefreeExponent, Finsupp.indicator_apply]

/-- The exponent vector has exactly the original finite support. -/
theorem squarefreeExponent_support (s : Finset Site) : (squarefreeExponent s).support = s := by
  ext v
  simp [Finsupp.mem_support_iff, squarefreeExponent_apply]

/-- Distinct coefficient slots correspond to distinct polynomial monomials. -/
theorem squarefreeExponent_injective : Function.Injective (squarefreeExponent (Site := Site)) := by
  intro s t h
  have hs := congrArg Finsupp.support h
  simpa only [squarefreeExponent_support] using hs

/-- Every squarefree exponent is bounded by one at every site. -/
theorem squarefreeExponent_le_one (s : Finset Site) (v : Site) : squarefreeExponent s v ≤ 1 := by
  rw [squarefreeExponent_apply]
  split_ifs <;> omega

/-- Every zero-or-one exponent vector is recovered from its own finite support. -/
theorem squarefreeExponent_support_eq (d : Site →₀ ℕ) (hd : ∀ v, d v ≤ 1) :
    squarefreeExponent d.support = d := by
  ext v
  rw [squarefreeExponent_apply]
  by_cases hv : d v = 0
  · simp [Finsupp.mem_support_iff, hv]
  · have h1 : d v = 1 := by have := hd v; omega
    simp [Finsupp.mem_support_iff, h1]

variable [CommRing K]

omit [DecidableEq Site] in
/-- The product used in the ansatz is exactly mathlib's single monomial. -/
theorem prod_X_eq_monomial (s : Finset Site) :
    (∏ v ∈ s, MvPolynomial.X v : MvPolynomial Site K) =
      MvPolynomial.monomial (squarefreeExponent s) 1 := by
  simpa only [pow_one, squarefreeExponent] using
    MvPolynomial.prod_X_pow (R := K) (fun _ : Site ↦ 1) s

variable [Fintype Site]

omit [DecidableEq Site] in
/-- The coefficient-indexed ansatz is the sum of its distinct actual monomials. -/
theorem polynomial_eq_sum_monomial (c : Coefficients Site K) :
    polynomial c = ∑ s : Finset Site, MvPolynomial.monomial (squarefreeExponent s) (c s) := by
  simp only [polynomial, prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]

/-- Extracting a squarefree coefficient recovers its specified value exactly. -/
theorem coeff_polynomial_squarefree (c : Coefficients Site K) (s : Finset Site) :
    (polynomial c).coeff (squarefreeExponent s) = c s := by
  rw [polynomial_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, squarefreeExponent_injective.eq_iff]
  simp

/-- The coefficient family is faithfully embedded in the actual polynomial ring. -/
theorem polynomial_injective : Function.Injective (polynomial (Site := Site) (K := K)) := by
  intro c d h
  funext s
  have hc := congrArg (fun p : MvPolynomial Site K ↦ p.coeff (squarefreeExponent s)) h
  simpa only [coeff_polynomial_squarefree] using hc

/-- Every nonsquarefree exponent has zero coefficient in the ansatz. -/
theorem coeff_polynomial_of_not_squarefree (c : Coefficients Site K) (d : Site →₀ ℕ)
    (hd : ¬ ∀ v, d v ≤ 1) : (polynomial c).coeff d = 0 := by
  rw [polynomial_eq_sum_monomial, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro s _
  have hs : squarefreeExponent s ≠ d := by
    intro h
    apply hd
    intro v
    simpa only [h] using squarefreeExponent_le_one s v
  simp only [MvPolynomial.coeff_monomial, ite_eq_right hs]

/-- Every polynomial in the model has degree at most one in each variable. -/
theorem degreeOf_polynomial_le_one (c : Coefficients Site K) (v : Site) :
    (polynomial c).degreeOf v ≤ 1 := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  by_contra hv
  have hz := coeff_polynomial_of_not_squarefree c d (fun h ↦ hv (h v))
  exact (MvPolynomial.mem_support_iff.mp hd) hz

/-- Recover the squarefree coefficient slots of any actual multivariate polynomial. -/
def recover (p : MvPolynomial Site K) : Coefficients Site K :=
  fun s ↦ p.coeff (squarefreeExponent s)

/-- Recovery is a left inverse on the entire coefficient family. -/
theorem recover_polynomial (c : Coefficients Site K) : recover (polynomial c) = c := by
  funext s
  exact coeff_polynomial_squarefree c s

/-- Every polynomial of degree at most one in each variable is represented by
its recovered coefficients, with no assumptions on characteristic or field size. -/
theorem polynomial_recover (p : MvPolynomial Site K) (hp : ∀ v, p.degreeOf v ≤ 1) :
    polynomial (recover p) = p := by
  ext d
  by_cases hd : ∀ v, d v ≤ 1
  · rw [← squarefreeExponent_support_eq d hd, coeff_polynomial_squarefree]
    rfl
  · rw [coeff_polynomial_of_not_squarefree (recover p) d hd]
    symm
    apply MvPolynomial.notMem_support_iff.mp
    intro hmem
    apply hd
    intro v
    exact (MvPolynomial.degreeOf_le_iff.mp (hp v)) d hmem

/-- Exact completeness and uniqueness of the coefficient model for the
polynomial multiaffine class; this is not a classification of consistent equations. -/
theorem unique_representation_iff (p : MvPolynomial Site K) :
    (∃! c : Coefficients Site K, polynomial c = p) ↔ ∀ v, p.degreeOf v ≤ 1 := by
  constructor
  · rintro ⟨c, rfl, _⟩
    exact degreeOf_polynomial_le_one c
  · intro hp
    refine ⟨recover p, polynomial_recover p hp, ?_⟩
    intro c hc
    exact polynomial_injective (hc.trans (polynomial_recover p hp).symm)

end

end IntegrableSystems.Multiaffine
