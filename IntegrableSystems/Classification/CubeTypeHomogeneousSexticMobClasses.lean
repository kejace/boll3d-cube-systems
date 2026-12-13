module

public import IntegrableSystems.Classification.CubeTypeHomogeneousReciprocalEquiv

/-!
# Miwa and edge kinds for homogeneous sextics

Over every infinite field, each irreducible homogeneous multiaffine GA sextic
is Möbius equivalent to exactly one of the Miwa and edge representatives.
The affine kind is excluded because its full quadratic reciprocal has degree
exactly two. Consequently such a sextic is never Möbius equivalent to an
irreducible homogeneous multiaffine GA septic, whose kind is affine.

These are statements about the larger `MobEquiv` relation with independent
slot transformations and arbitrary renamings. They do not classify parameters
under the declared relation, assert that Möbius maps preserve degree or GA,
or settle the degree-three/four/five gaps, O2 or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType
open MvPolynomial
variable {K : Type*} [Field K]
noncomputable section

/-- An irreducible GA sextic has a non-affine low-degree Möbius kind. -/
theorem sextic_mobEquiv_miwa_or_edge [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 6)
    (hirr : Irreducible P) (hga : GenericAgree (evalP P)) :
    ∃ k : U0Kind, k ≠ .affine ∧ MobEquiv P (u0Rep k) := by
  obtain ⟨R, hR, hRh, hRirr, hRv, hRga, rfl⟩ :=
    (irreducible_genericAgree_iff_recip hP hh (by norm_num)).mp ⟨hirr, hga⟩
  obtain ⟨k, hk⟩ := u0Family_of_u0QuadNF hRv
    ((genericAgree_iff_u0QuadNF hRirr hR hRh.totalDegree_le hRv).mp hRga)
  refine ⟨k, ?_, (mobEquiv_faceRecip_univ_left_iff hR).mpr
    (mobEquiv_u0Rep_of_u0Family hk)⟩
  rintro rfl
  have hd : R.totalDegree ≤ 1 := hk.1
  have hd2 := hRh.totalDegree hRirr.ne_zero
  omega
/-- The Miwa or edge kind of an irreducible GA sextic is unique. -/
theorem sextic_classification_mobEquiv [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 6)
    (hirr : Irreducible P) (hga : GenericAgree (evalP P)) :
    ∃! k : U0Kind, k ≠ .affine ∧ MobEquiv P (u0Rep k) := by
  obtain ⟨k, hk, h⟩ := sextic_mobEquiv_miwa_or_edge hP hh hirr hga
  exact ⟨k, ⟨hk, h⟩, fun l hl ↦ (mobEquiv_u0Rep_iff l k).mp
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl.2) h)⟩
/-- No irreducible homogeneous GA sextic lies in the affine Möbius class. -/
theorem sextic_not_mobEquiv_affine [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 6)
    (hirr : Irreducible P) (hga : GenericAgree (evalP P)) :
    ¬ MobEquiv P (u0Rep .affine) := by
  obtain ⟨k, hk, h⟩ := sextic_mobEquiv_miwa_or_edge hP hh hirr hga
  exact fun ha ↦ hk ((mobEquiv_u0Rep_iff k .affine).mp
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) ha))
/-- Irreducible homogeneous GA sextics and septics lie in different Möbius classes. -/
theorem sextic_not_mobEquiv_septic [Infinite K]
    {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hP6 : P.IsHomogeneous 6)
    (hPirr : Irreducible P) (hPga : GenericAgree (evalP P))
    (hQ : PolyMA Q) (hQ7 : Q.IsHomogeneous 7)
    (hQirr : Irreducible Q) (hQga : GenericAgree (evalP Q)) :
    ¬ MobEquiv P Q := by
  exact fun h ↦ sextic_not_mobEquiv_affine hP hP6 hPirr hPga
    (Relation.EqvGen.trans _ _ _ h (septic_mobEquiv_affine hQ hQ7 hQirr hQga))
end
end IntegrableSystems.CubeType
