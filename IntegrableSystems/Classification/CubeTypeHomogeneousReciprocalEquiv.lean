module

public import IntegrableSystems.Classification.CubeTypeU0SeparateClasses
public import IntegrableSystems.Classification.CubeTypeN2HomRecip

/-!
# Full reciprocity and the homogeneous high-degree lists modulo `MobEquiv`

Full polynomial reciprocity is the cube pullback by inversion in all eight
slots. Consequently it preserves the `MobEquiv` class of every multi-affine
polynomial. This statement needs only a field, with no irreducibility or
support assumption.

Over any infinite field, an irreducible homogeneous multi-affine polynomial
of degree at least six satisfying `GenericAgree` is `MobEquiv` to exactly one
of the existing three `U0Kind` representatives. Reciprocity reduces it to
an irreducible full-support form of degree at most two. In particular this
transfers the existing classification to degrees six and seven; it does
not assert that all three kinds occur in each degree. More precisely,
every irreducible GA septic has the affine kind.

Scope: the larger independent-slot Möbius relation with all renamings.
This file gives no classification modulo `U0DeclEquiv`; that is
`homogeneous_classification_declared` in
`IntegrableSystems.Classification.CubeTypeHomogeneousDeclList` (`K`
algebraically closed of characteristic zero): an irreducible multi-affine
homogeneous GA form of degree 2, of degree 3 missing a slot, or of degree 6
or 7 is declared-equivalent to exactly one valid `HomDeclRep` up to
`HomDeclRel`. This file makes no claim that `MobEquiv` preserves degree or
`GenericAgree`, and gives no degree-three or degree-four classification. The
degree-three forms missing a slot are classified modulo `MobEquiv` by
`homogeneous_cubic_offFullSupport_mobEquiv` (module
`CubeTypeHomogeneousCubicMobClasses`, `IsAlgClosed`) and in the declared list
above; the full-support cubic and degrees four and five remain open. No
O2-completeness or BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType
open Function Finset MvPolynomial
variable {K : Type*} [Field K]
noncomputable section
/-- Inverting every slot gives the full squarefree reciprocal. -/
theorem cubePull_inversion_eq_faceRecip (P : MvPolynomial (Fin 8) K) :
    cubePull P (fun _ ↦ (0, 1, 1, 0)) = faceRecip Finset.univ P := by
  simp [cubePull, faceRecip, Multiaffine.recover, Finset.compl_eq_univ_sdiff]
/-- A multi-affine polynomial and its full reciprocal are Möbius equivalent. -/
theorem mobEquiv_faceRecip_univ {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    MobEquiv P (faceRecip Finset.univ P) := by
  simpa only [cubePull_inversion_eq_faceRecip] using
    (mobEquiv_cubePull hP (μ := fun _ ↦ (0, 1, 1, 0)) (by intro k; simp [gdet]))
/-- Remove a full reciprocal from the left side of the orbit relation. -/
theorem mobEquiv_faceRecip_univ_left_iff {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    MobEquiv (faceRecip Finset.univ P) Q ↔ MobEquiv P Q := by
  exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ (mobEquiv_faceRecip_univ hP) h,
    fun h ↦ Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (mobEquiv_faceRecip_univ hP)) h⟩
/-- Every irreducible homogeneous GA form of degree at least six has exactly
one of the three existing low-degree Möbius kinds. This includes the sextic
and septic lists and uses only an infinite field. -/
theorem homogeneous_highDegree_classification_mobEquiv [Infinite K] {P : MvPolynomial (Fin 8) K} {m : ℕ}
    (hP : PolyMA P) (hh : P.IsHomogeneous m) (hm : 6 ≤ m)
    (hirr : Irreducible P) (hga : GenericAgree (evalP P)) :
    ∃! k : U0Kind, MobEquiv P (u0Rep k) := by
  obtain ⟨R, hR, hRh, hRirr, hRv, hRga, rfl⟩ :=
    (irreducible_genericAgree_iff_recip hP hh (by omega)).mp ⟨hirr, hga⟩
  simp only [mobEquiv_faceRecip_univ_left_iff hR]
  exact u0Quad_classification_mobEquiv hRirr hR (hRh.totalDegree_le.trans (by omega)) hRv hRga
/-- All irreducible homogeneous GA septics have the affine Möbius kind,
not the Miwa or edge kind. No algebraic closure or characteristic-zero
hypothesis is required. -/
theorem septic_mobEquiv_affine [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 7)
    (hirr : Irreducible P) (hga : GenericAgree (evalP P)) :
    MobEquiv P (u0Rep .affine) := by
  obtain ⟨b, hb, hrank, rfl⟩ :=
    (irreducible_genericAgree_septic_iff hP hh).mp ⟨hirr, hga⟩
  have hlin : (linPoly b).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X (b s) s
  have hf : U0Family .affine (linPoly b) := by
    simpa only [U0Family, coeff_linPoly] using
      (show (linPoly b).totalDegree ≤ 1 ∧ RankOne b ∧ (∀ i, b i ≠ 0) from
        ⟨hlin.totalDegree_le, hrank, hb⟩)
  exact (mobEquiv_faceRecip_univ_left_iff hf.polyMA).mpr
    (mobEquiv_u0Rep_of_u0Family hf)

end
end IntegrableSystems.CubeType
