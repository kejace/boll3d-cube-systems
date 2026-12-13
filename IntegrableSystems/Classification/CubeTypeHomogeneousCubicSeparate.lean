module

public import IntegrableSystems.Classification.CubeTypeHomogeneousCubicMobClasses
public import IntegrableSystems.Classification.CubeTypeHomogeneousSexticMobClasses

/-!
# Separating the homogeneous face-cubic class from Miwa, edge and sextics

Four explicit invertible slot transformations identify the canonical face
cubic with `X 1 + X 4 + X 5 + X 7`. Hence all its two-slot flattening ranks
are at most two, over every field. This separates every `HomCubNF` member
from the Miwa and edge representatives, whose rank lower bounds are three
and four. Over every infinite field it also separates the listed cubics from
all irreducible homogeneous multiaffine GA sextics.

The arbitrary missing-slot cubic corollary uses algebraic closure to apply
the existing cubic normal-form theorem; no characteristic-zero assumption is
needed. Every missing-support hypothesis remains explicit. These are results
about `MobEquiv`, not the smaller declared relation. Separation from the
face-quadratic and septic classes, the full-support cubic gap, the full quartic
classification, O2 and BHCC are not settled here. No invariance of degree,
raw variable support or generic agreement under arbitrary Möbius maps is asserted.
-/

@[expose] public section

namespace IntegrableSystems.CubeType
open MvPolynomial
variable {K : Type*} [Field K]
noncomputable section


private theorem faceCub_one_explicit : faceCub (K := K) 0 (fun _ ↦ 1) =
    X 1 * X 4 * X 5 + X 1 * X 4 * X 7 + X 1 * X 5 * X 7 + X 4 * X 5 * X 7 := by
  simp [faceCub, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
    show ({0, 1, 2, 3} : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide,
    show ({0, 1, 2, 3} : Finset (Fin 4)).erase 2 = {0, 1, 3} by decide,
    show ({0, 1, 2, 3} : Finset (Fin 4)).erase 3 = {0, 1, 2} by decide, sqEmb]
  ring

private theorem invert_slot {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (i : Fin 8) :
    MobEquiv P (slotPull i (0, 1, 1, 0) P) :=
  Relation.EqvGen.rel _ _ (MobStep.slot i _ (by simp [gdet]) hP)

private def faceLinear : MvPolynomial (Fin 8) K := X 1 + X 4 + X 5 + X 7

private theorem faceLinear_degree : (faceLinear (K := K)).totalDegree ≤ 1 := by
  exact (((isHomogeneous_X K (1 : Fin 8)).add (isHomogeneous_X K 4)).add
    (isHomogeneous_X K 5) |>.add (isHomogeneous_X K 7)).totalDegree_le

private theorem faceLinear_polyMA : PolyMA (faceLinear (K := K)) := fun v ↦
  (degreeOf_le_totalDegree _ v).trans faceLinear_degree

private theorem faceCub_inverse_identity :
    slotPull 7 (0, 1, 1, 0) (slotPull 5 (0, 1, 1, 0)
      (slotPull 4 (0, 1, 1, 0) (slotPull 1 (0, 1, 1, 0) (faceLinear (K := K))))) =
      faceCub 0 (fun _ ↦ 1) := by
  rw [faceCub_one_explicit]
  simp [faceLinear, slotPull, bsZ, bsDiff]
  ring

/-- Four slot inversions take the canonical face cubic to a four-variable linear form. -/
theorem mobEquiv_faceCub_one_linear :
    MobEquiv (faceCub (K := K) 0 (fun _ ↦ 1)) (X 1 + X 4 + X 5 + X 7) := by
  have h1 := invert_slot (faceLinear_polyMA (K := K)) 1
  have h4 := invert_slot (MobEquiv.polyMA h1 faceLinear_polyMA) 4
  have h5 := invert_slot (MobEquiv.polyMA h4 (MobEquiv.polyMA h1 faceLinear_polyMA)) 5
  have h7 := invert_slot (MobEquiv.polyMA h5
    (MobEquiv.polyMA h4 (MobEquiv.polyMA h1 faceLinear_polyMA))) 7
  have h := Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h4 (Relation.EqvGen.trans _ _ _ h5 h7))
  rw [faceCub_inverse_identity] at h
  exact Relation.EqvGen.symm _ _ h

/-- Every two-slot flattening of the canonical face cubic has rank at most two. -/
theorem pairRankLE_two_faceCub_one : PairRankLE 2 (faceCub (K := K) 0 (fun _ ↦ 1)) := by
  exact (mobEquiv_faceCub_one_linear.pairRankLE_iff (polyMA_faceCub 0 (fun _ ↦ 1)) 2).mpr
    (pairRankLE_two_of_totalDegree_le_one faceLinear_degree)

/-- The listed homogeneous cubics are separate from the Miwa and edge representatives. -/
theorem not_mobEquiv_homCubNF_nonaffine {P : MvPolynomial (Fin 8) K}
    (hP : HomCubNF P) (k : U0Kind) (hk : k ≠ .affine) :
    ¬ MobEquiv P (u0Rep k) := by
  intro hm
  have hc := Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (mobEquiv_of_homCubNF hP)) hm
  have hr := (MobEquiv.pairRankLE_iff hc (polyMA_faceCub 0 (fun _ ↦ 1)) 2).mp
    pairRankLE_two_faceCub_one
  cases k
  case affine => exact hk rfl
  case miwa => exact not_pairRankLE_two_u0MiwaPoly one_ne_zero one_ne_zero hr
  case edge =>
    exact not_pairRankLE_three_u0EdgeQuad (a := (1 : K)) (b := 1) one_ne_zero one_ne_zero 0
      (fun i j hij ↦ (hr i j hij).trans (by decide : 2 ≤ 3))

/-- No listed face cubic is Möbius equivalent to an irreducible GA sextic. -/
theorem not_mobEquiv_homCubNF_sextic [Infinite K] {P Q : MvPolynomial (Fin 8) K}
    (hP : HomCubNF P) (hQ : PolyMA Q) (hh : Q.IsHomogeneous 6)
    (hirr : Irreducible Q) (hga : GenericAgree (evalP Q)) : ¬ MobEquiv P Q := by
  obtain ⟨k, hk, hm⟩ := sextic_mobEquiv_miwa_or_edge hQ hh hirr hga
  intro h
  exact not_mobEquiv_homCubNF_nonaffine hP k hk (Relation.EqvGen.trans _ _ _ h hm)

/-- An irreducible GA cubic missing a slot is separate from every irreducible GA sextic. -/
theorem not_mobEquiv_cubic_offFullSupport_sextic [IsAlgClosed K]
    {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hPh : P.IsHomogeneous 3)
    (hPi : Irreducible P) (hPg : GenericAgree (evalP P)) (hv : P.vars ≠ Finset.univ)
    (hQ : PolyMA Q) (hQh : Q.IsHomogeneous 6) (hQi : Irreducible Q)
    (hQg : GenericAgree (evalP Q)) : ¬ MobEquiv P Q := by
  exact not_mobEquiv_homCubNF_sextic
    ((irreducible_genericAgree_iff_homCubNF hP hPh).mp ⟨hPi, hPg, hv⟩) hQ hQh hQi hQg

end
end IntegrableSystems.CubeType
