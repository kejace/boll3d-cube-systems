module

public import IntegrableSystems.Classification.CubeTypeU0SeparateMain
public import IntegrableSystems.Classification.CubeTypeN2HomCubic

/-!
# One Möbius class for the listed homogeneous face cubics

Over every field, all `faceCub k r` with four nonzero coefficients, all three
square placements, and all nonzero scalar multiples are `MobEquiv` to
`faceCub 0 (fun _ ↦ 1)`. Diagonal slot scalings normalize the coefficients;
three explicit slot permutations connect the placements. In particular every
member of `HomCubNF` lies in this single class.

The existing off-full-support cubic classification therefore gives the same
representative for every irreducible homogeneous multiaffine GA cubic missing
a slot, over an algebraically closed field. No characteristic-zero assumption
is required here. The unresolved full-support cubic stratum remains excluded
by an explicit hypothesis.

Scope: the larger independent-slot Möbius relation with arbitrary renamings.
This does not classify parameters under the declared relation, separate this
class from every other homogeneous list, assert degree or GA preservation
under arbitrary Möbius maps, or settle the full cubic/quartic gaps, O2 or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType
open Finset MvPolynomial
variable {K : Type*} [Field K]
noncomputable section

private def cubicScale (r : Fin 4 → K) : Fin 8 → K := ![1, r 0, 1, 1, r 1, r 2, 1, r 3]

private theorem cubicScale_identity (r : Fin 4 → K) :
    aeval (fun k ↦ C (cubicScale r k) * X k) (faceCub 0 r) =
      C (r 0 * r 1 * r 2 * r 3) * faceCub 0 (fun _ ↦ 1) := by
  simp [faceCub, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
    show ({0, 1, 2, 3} : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide,
    show ({0, 1, 2, 3} : Finset (Fin 4)).erase 2 = {0, 1, 3} by decide,
    show ({0, 1, 2, 3} : Finset (Fin 4)).erase 3 = {0, 1, 2} by decide,
    cubicScale, sqEmb]
  ring

private theorem cubePull_diagonal {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (u : Fin 8 → K) :
    cubePull P (fun k ↦ (u k, 0, 0, 1)) = aeval (fun k ↦ C (u k) * X k) P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

private theorem mobEquiv_diagonal {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {u : Fin 8 → K} (hu : ∀ k, u k ≠ 0) :
    MobEquiv P (aeval (fun k ↦ C (u k) * X k) P) := by
  simpa only [cubePull_diagonal hP] using
    (mobEquiv_cubePull hP (μ := fun k ↦ (u k, 0, 0, 1))
      (by intro k; simp [gdet, hu k]))

private theorem mobEquiv_faceCub_zero_one {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    MobEquiv (faceCub 0 r) (faceCub 0 (fun _ ↦ 1)) := by
  have hs := mobEquiv_diagonal (polyMA_faceCub 0 r) (u := cubicScale r)
    (by intro k; fin_cases k <;> simp [cubicScale, hr])
  rw [cubicScale_identity] at hs
  exact Relation.EqvGen.trans _ _ _ hs (Relation.EqvGen.symm _ _
    (mobEquiv_C_mul (polyMA_faceCub 0 (fun _ ↦ 1)) (by simp [hr])))

private def cubicPerm : Fin 3 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![0, 2, 1, 3, 4, 6, 5, 7], ![0, 3, 1, 2, 5, 6, 4, 7]]

private theorem cubicPerm_injective (k : Fin 3) : Function.Injective (cubicPerm k) := by
  fin_cases k <;> decide

private theorem cubicPerm_sqEmb (k : Fin 3) (i : Fin 4) :
    cubicPerm k (sqEmb 0 i) = sqEmb k i := by
  fin_cases k <;> fin_cases i <;> rfl

private theorem rename_faceCub_zero (k : Fin 3) (r : Fin 4 → K) :
    rename (cubicPerm k) (faceCub 0 r) = faceCub k r := by
  simp only [faceCub, map_sum, map_mul, map_prod, rename_C, rename_X, cubicPerm_sqEmb]

/-- All nonzero-coefficient face cubics have one Möbius representative. -/
theorem mobEquiv_faceCub_one {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (k : Fin 3) :
    MobEquiv (faceCub k r) (faceCub 0 (fun _ ↦ 1)) := by
  have hi : MobEquiv (faceCub 0 r) (faceCub k r) := by
    simpa only [MobEquiv, rename_faceCub_zero] using
      (Relation.EqvGen.rel _ _ (MobStep.perm (cubicPerm_injective k) (polyMA_faceCub 0 r)))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hi)
    (mobEquiv_faceCub_zero_one hr)

/-- Nonzero scalar multiples of face cubics have the same representative. -/
theorem mobEquiv_C_mul_faceCub_one {κ : K} {r : Fin 4 → K}
    (hκ : κ ≠ 0) (hr : ∀ i, r i ≠ 0) (k : Fin 3) :
    MobEquiv (C κ * faceCub k r) (faceCub 0 (fun _ ↦ 1)) := by
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (mobEquiv_C_mul (polyMA_faceCub k r) hκ))
    (mobEquiv_faceCub_one hr k)

/-- Every member of the homogeneous cubic normal-form list has the canonical face representative. -/
theorem mobEquiv_of_homCubNF {P : MvPolynomial (Fin 8) K} (h : HomCubNF P) :
    MobEquiv P (faceCub 0 (fun _ ↦ 1)) := by
  obtain ⟨k, r, hr, -, rfl⟩ := h
  exact mobEquiv_faceCub_one hr k

/-- All members of the listed homogeneous cubic normal forms are Möbius equivalent. -/
theorem mobEquiv_homCubNF {P Q : MvPolynomial (Fin 8) K}
    (hP : HomCubNF P) (hQ : HomCubNF Q) : MobEquiv P Q := by
  exact Relation.EqvGen.trans _ _ _ (mobEquiv_of_homCubNF hP)
    (Relation.EqvGen.symm _ _ (mobEquiv_of_homCubNF hQ))

/-- Over an algebraically closed field, every irreducible GA homogeneous multiaffine cubic
missing a slot has the canonical face-cubic Möbius representative. -/
theorem homogeneous_cubic_offFullSupport_mobEquiv [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 3)
    (hirr : Irreducible P) (hga : GenericAgree (evalP P)) (hv : P.vars ≠ Finset.univ) :
    MobEquiv P (faceCub 0 (fun _ ↦ 1)) := by
  exact mobEquiv_of_homCubNF
    ((irreducible_genericAgree_iff_homCubNF hP hh).mp ⟨hirr, hga, hv⟩)
end
end IntegrableSystems.CubeType
