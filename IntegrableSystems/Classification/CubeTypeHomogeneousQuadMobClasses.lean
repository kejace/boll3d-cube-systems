module

public import IntegrableSystems.Classification.CubeTypeHomogeneousFaceSeparate
public import IntegrableSystems.Classification.CubeTypeU0SeparateClasses

/-!
# Homogeneous quadratic normal forms modulo independent-slot Möbius maps

The Miwa, edge and face-pairing normal forms give exactly three `MobEquiv`
classes over every field. All nonzero parameters within each family and all
nine face placements lie in its single class. The existing homogeneous
quadratic classification then applies over algebraically closed fields of
characteristic zero.

This uses `MobEquiv`, which permits arbitrary slot renamings and independent
Möbius transformations. It does not classify parameters or placements under
the smaller declared relation, preserve degree or generic agreement under
arbitrary transformations, or complete O2/BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType
open MvPolynomial
variable {K : Type*} [Field K]
noncomputable section

/-- The three Möbius classes represented in `HomQuadNF`. -/
inductive HomQuadMobKind
  | miwa
  | edge
  | face
  deriving DecidableEq

/-- One homogeneous quadratic representative for each class. -/
def homQuadMobRep : HomQuadMobKind → MvPolynomial (Fin 8) K
  | .miwa => u0Rep .miwa
  | .edge => u0Rep .edge
  | .face => homFace 1 0

/-- The three representatives are pairwise inequivalent. -/
theorem mobEquiv_homQuadMobRep_iff (k l : HomQuadMobKind) :
    MobEquiv (homQuadMobRep (K := K) k) (homQuadMobRep l) ↔ k = l := by
  cases k <;> cases l
  all_goals try exact ⟨fun _ ↦ rfl, fun _ ↦ Relation.EqvGen.refl _⟩
  case face.miwa =>
    simpa [homQuadMobRep, u0Rep] using
      (not_mobEquiv_homFace_miwa (K := K) (κ := 1) (μ := 1) (l := 1) (a := 1) (b := 1)
        one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero 0)
  case face.edge =>
    simpa [homQuadMobRep, u0Rep] using
      (not_mobEquiv_homFace_edge (K := K) (κ := 1) (μ := 1) (l := 1) (a := 1) (b := 1)
        one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero 0 0)
  case miwa.edge =>
    simpa [homQuadMobRep] using (mobEquiv_u0Rep_iff (K := K) .miwa .edge)
  case edge.miwa =>
    simpa [homQuadMobRep] using (mobEquiv_u0Rep_iff (K := K) .edge .miwa)
  case miwa.face =>
    simpa [homQuadMobRep, u0Rep] using
      (mt (fun h : MobEquiv _ _ ↦ Relation.EqvGen.symm _ _ h)
        (not_mobEquiv_homFace_miwa (K := K) (κ := 1) (μ := 1) (l := 1) (a := 1) (b := 1)
          one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero 0))
  case edge.face =>
    simpa [homQuadMobRep, u0Rep] using
      (mt (fun h : MobEquiv _ _ ↦ Relation.EqvGen.symm _ _ h)
        (not_mobEquiv_homFace_edge (K := K) (κ := 1) (μ := 1) (l := 1) (a := 1) (b := 1)
          one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero 0 0))

/-- Each of the three representatives belongs to the normal-form list. -/
theorem homQuadNF_homQuadMobRep (k : HomQuadMobKind) : HomQuadNF (homQuadMobRep (K := K) k) := by
  cases k <;> refine ⟨1, one_ne_zero, ?_⟩
  case miwa => exact Or.inl ⟨1, 1, one_ne_zero, one_ne_zero, (one_mul _).symm⟩
  case edge => exact Or.inr (Or.inl ⟨1, 1, one_ne_zero, one_ne_zero, (one_mul _).symm⟩)
  case face => exact Or.inr (Or.inr ⟨1, one_ne_zero, 0, (one_mul _).symm⟩)

/-- All three representatives agree generically over any infinite field. -/
theorem genericAgree_homQuadMobRep [Infinite K] (k : HomQuadMobKind) :
    GenericAgree (evalP (homQuadMobRep (K := K) k)) := by
  exact genericAgree_of_homQuadNF (homQuadNF_homQuadMobRep k)

/-- All three representatives are irreducible over every field. -/
theorem irreducible_homQuadMobRep (k : HomQuadMobKind) :
    Irreducible (homQuadMobRep (K := K) k) := by
  cases k
  case miwa => exact irreducible_u0MiwaPoly one_ne_zero one_ne_zero
  case edge => exact irreducible_u0EdgeQuad 0 one_ne_zero one_ne_zero
  case face => exact irreducible_homFace one_ne_zero 0

/-- Every member of the homogeneous quadratic normal-form list has one of the three classes. -/
theorem exists_homQuadMobKind_of_homQuadNF {P : MvPolynomial (Fin 8) K} (h : HomQuadNF P) :
    ∃ k : HomQuadMobKind, MobEquiv P (homQuadMobRep k) := by
  obtain ⟨κ, hκ, ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ | ⟨l, hl, i, rfl⟩⟩ := h
  case inl =>
    have hf : U0Family .miwa (u0MiwaPoly a b) :=
      ⟨0, a, b, ha, hb, (u0Transl_zero _).symm⟩
    exact ⟨.miwa, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (mobEquiv_C_mul hf.polyMA hκ))
      (mobEquiv_u0Rep_of_u0Family hf)⟩
  case inr.inl =>
    exact ⟨.edge, mobEquiv_u0Rep_of_u0Family (k := .edge) ⟨κ, a, b, 0, hκ, ha, hb, rfl⟩⟩
  case inr.inr =>
    exact ⟨.face, mobEquiv_C_mul_homFace_one hκ hl i⟩

/-- The homogeneous quadratic normal-form list has a unique Möbius kind over every field. -/
theorem homQuadNF_classification_mobEquiv {P : MvPolynomial (Fin 8) K} (h : HomQuadNF P) :
    ∃! k : HomQuadMobKind, MobEquiv P (homQuadMobRep k) := by
  obtain ⟨k, hk⟩ := exists_homQuadMobKind_of_homQuadNF h
  exact ⟨k, hk, fun l hl ↦ (mobEquiv_homQuadMobRep_iff l k).mp
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hk)⟩

/-- Every irreducible generically agreeing homogeneous multiaffine quadric has a unique
Möbius kind over an algebraically closed field of characteristic zero. -/
theorem homogeneous_quadric_classification_mobEquiv [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 2)
    (hirr : Irreducible P) (hga : GenericAgree (evalP P)) :
    ∃! k : HomQuadMobKind, MobEquiv P (homQuadMobRep k) := by
  exact homQuadNF_classification_mobEquiv
    ((irreducible_genericAgree_iff_homQuadNF hP hh).mp ⟨hirr, hga⟩)

end
end IntegrableSystems.CubeType
