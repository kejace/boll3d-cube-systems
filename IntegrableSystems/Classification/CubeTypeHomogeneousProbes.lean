module

public import IntegrableSystems.Classification.CubeTypeGauge

/-!
# Sparse coefficient lists for exact cube-family probes

This module supplies list-based multiaffine equations and their explicit pair
homogenizations for subsequent homogeneous-family exclusions. It does not classify
homogeneous forms, prove generic agreement of any new family, complete O2, or solve BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.CubicFamilies

open Finset Multiaffine

section Ring

variable {A : Type*} [CommRing A]

/-- Coefficients given by a finite list, with repeated supports added. -/
def sparseCoeff : List (Finset (Fin 8) × A) → Finset (Fin 8) → A
  | [] => fun _ ↦ 0
  | (S, c) :: L => fun T ↦ (if T = S then c else 0) + sparseCoeff L T

/-- The explicit polynomial function represented by a list of squarefree monomials. -/
def sparseEquation (L : List (Finset (Fin 8) × A)) (f : Fin 8 → A) : A :=
  (L.map fun p ↦ p.2 * ∏ i ∈ p.1, f i).sum

/-- Pair homogenization of a sparse squarefree polynomial, including zero denominators. -/
def sparseForm (L : List (Finset (Fin 8) × A)) (n d : Fin 8 → A) : A :=
  (L.map fun p ↦ p.2 * ∏ i, if i ∈ p.1 then n i else d i).sum

/-- Summing sparse coefficients against any function is a finite list sum. -/
theorem sparseCoeff_sum (L : List (Finset (Fin 8) × A)) (g : Finset (Fin 8) → A) :
    ∑ S, sparseCoeff L S * g S = (L.map fun p ↦ p.2 * g p.1).sum := by
  induction L with
  | nil => simp [sparseCoeff]
  | cons p L ih =>
    simp [sparseCoeff, add_mul, Finset.sum_add_distrib, ih]

/-- The sparse equation is the usual complete multiaffine residual. -/
theorem sparseEquation_eq_residual (L : List (Finset (Fin 8) × A)) :
    sparseEquation L = residual (sparseCoeff L) := by
  exact funext fun f ↦ (sparseCoeff_sum L (fun S ↦ ∏ i ∈ S, f i)).symm

private theorem prod_mem_compl (S : Finset (Fin 8)) (n d : Fin 8 → A) :
    (∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, d i = ∏ i, if i ∈ S then n i else d i := by
  rw [Finset.prod_ite]
  simp [Finset.compl_eq_univ_sdiff]
  congr 2
  ext i
  simp

/-- The abstract pair homogenization of sparse coefficients is the explicit list formula. -/
theorem homogC_sparseCoeff (L : List (Finset (Fin 8) × A)) (n d : Fin 8 → A) :
    homogC (sparseCoeff L) n d = sparseForm L n d := by
  simpa only [homogC, prod_mem_compl, sparseForm] using
    sparseCoeff_sum L (fun S ↦ ∏ i, if i ∈ S then n i else d i)

end Ring

section Field

variable {K : Type*} [Field K]

/-- Every sparse equation is affine separately in its eight vertex values. -/
theorem sparseEquation_multiAffine (L : List (Finset (Fin 8) × K)) :
    MultiAffine (sparseEquation L) := by
  simpa only [sparseEquation_eq_residual] using residual_multiAffine (sparseCoeff L)

/-- Homogenization of a sparse equation, as an equality of functions of the pairs. -/
theorem homog_sparseEquation (L : List (Finset (Fin 8) × K)) :
    homog (A := K) (sparseEquation L) = sparseForm L := by
  funext n d
  simp only [sparseEquation_eq_residual, homog_residual, Algebra.algebraMap_self,
    RingHom.id_apply, homogC_sparseCoeff]

/-- Generic agreement forces the three explicit sparse cleared crosses to vanish everywhere. -/
theorem sparse_crosses_zero_of_genericAgree [Infinite K]
    {L : List (Finset (Fin 8) × K)} (h : GenericAgree (sparseEquation L)) (z : Fin 11 → K) :
    crossG (sparseForm L) z 1 0 1 = 0 ∧ crossG (sparseForm L) z 1 0 2 = 0 ∧
      crossG (sparseForm L) z 1 0 3 = 0 := by
  simpa only [eval_crossPoly_eq_crossG, homog_sparseEquation] using
    cross_eval_eq_zero_of_genericAgree (sparseEquation_multiAffine L) h z

/-- An identically zero last-slot slope excludes generic agreement over an infinite field. -/
theorem not_genericAgree_of_slope_zero [Infinite K] {Q : (Fin 8 → K) → K}
    (hzero : ∀ f, slope Q f = 0) : ¬ GenericAgree Q := by
  exact fun ⟨g, hg, h⟩ ↦
    (exists_eval_ne_zero_iff.mpr hg).elim fun z hz ↦ (h z hz).1.1 (hzero _)

end Field

end IntegrableSystems.CubeType.CubicFamilies
