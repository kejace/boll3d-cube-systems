module

public import IntegrableSystems.Classification.CubeTypeHomRedVertexCover
public import IntegrableSystems.Classification.CubeTypeHomRedSqLinMir

/-!
# Reconstruction of homogeneous content on a mirror square

Shared coefficient bridges for the face-linear and cubic-face branches of Q18. These statements
make no irreducibility assumption and concern polynomial reconstruction, not declared equivalence.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedMirrorContent

open Function Finset MvPolynomial
open Multiaffine (squarefreeExponent)
open HomRedSqLinLow (mirSet)
open HomRedSqLinCub (mirLin)
open HomRedVertexCover (eq_sum_powersetCard)

noncomputable section

variable {K : Type*} [Field K]

/-- The mirror square contains four slots. -/
theorem card_mirSet (k : Fin 3) : (mirSet k).card = 4 := by fin_cases k <;> decide

/-- The mirror square is the complement of the principal square supporting the kernel. -/
theorem mirSet_eq_compl_principalSupport (k : Fin 3) :
    mirSet k = (principalSupport (sqIdx k))ᶜ := by fin_cases k <;> decide

/-- The top vertex is outside every mirror square. -/
theorem seven_not_mem_mirSet (k : Fin 3) : (7 : Fin 8) ∉ mirSet k := by fin_cases k <;> decide

private theorem squarefree_singleton (s : Fin 8) : squarefreeExponent {s} = Finsupp.single s 1 := by
  ext t
  simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply, eq_comm]

/-- Linear mirror content has the existing four-coefficient encoding. -/
theorem eq_mirLin_of_isHomogeneous {A : MvPolynomial (Fin 8) K} {k : Fin 3}
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) (hh : A.IsHomogeneous 1) :
    A = mirLin k (fun j ↦ A.coeff (Finsupp.single (mirEmb k j) 1)) := by
  have hsets : (mirSet k).powersetCard 1 = univ.image (fun j : Fin 4 ↦ {mirEmb k j}) := by
    fin_cases k <;> decide
  have hinj : Injective (fun j : Fin 4 ↦ ({mirEmb k j} : Finset (Fin 8))) := by
    fin_cases k <;> decide
  conv_lhs => rw [eq_sum_powersetCard hA hU hh]
  rw [hsets, sum_image hinj.injOn, mirLin]
  simp only [squarefree_singleton, prod_singleton]

/-- Cubic mirror content has the existing four-coefficient complementary encoding. -/
theorem eq_compCub_of_isHomogeneous {A : MvPolynomial (Fin 8) K} {k : Fin 3}
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) (hh : A.IsHomogeneous 3) :
    A = compCub k (fun j ↦ A.coeff (squarefreeExponent ((univ.erase j).image (mirEmb k)))) := by
  have hsets : (mirSet k).powersetCard 3 =
      univ.image (fun j : Fin 4 ↦ (univ.erase j).image (mirEmb k)) := by
    fin_cases k <;> decide
  have hinj : Injective (fun j : Fin 4 ↦ (univ.erase j).image (mirEmb k)) := by
    fin_cases k <;> decide
  have hm : Injective (mirEmb k) := by fin_cases k <;> decide
  conv_lhs => rw [eq_sum_powersetCard hA hU hh]
  rw [hsets, sum_image hinj.injOn, compCub]
  exact sum_congr rfl fun j _ ↦ by rw [prod_image hm.injOn]

/-- Nonzero homogeneous multiaffine mirror content has degree at most four. -/
theorem content_degree_le_four {A : MvPolynomial (Fin 8) K} {k : Fin 3}
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) (h0 : A ≠ 0) {d : ℕ}
    (hh : A.IsHomogeneous d) : d ≤ 4 := by
  by_contra hd
  apply h0
  rw [eq_sum_powersetCard hA hU hh,
    powersetCard_eq_empty.mpr (by rw [card_mirSet]; omega), sum_empty]

/-- Degree-four mirror content is its full-support monomial times its coefficient. -/
theorem eq_C_mul_prod_of_isHomogeneous_four {A : MvPolynomial (Fin 8) K} {k : Fin 3}
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) (hh : A.IsHomogeneous 4) :
    A = C (A.coeff (squarefreeExponent (mirSet k))) * ∏ s ∈ mirSet k, X s := by
  conv_lhs => rw [eq_sum_powersetCard hA hU hh]
  rw [← card_mirSet k, powersetCard_self, sum_singleton]

end

end IntegrableSystems.CubeType.HomRedMirrorContent
