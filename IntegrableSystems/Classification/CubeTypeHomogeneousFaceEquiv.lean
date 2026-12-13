module

public import IntegrableSystems.Classification.CubeTypeU0SeparateMain
public import IntegrableSystems.Classification.CubeTypeN2HomQuad

/-!
# One Möbius class for the nine homogeneous face pairings

Every nonzero scalar multiple of a listed face pairing `homFace l i`,
with `l ≠ 0`, is `MobEquiv` to `homFace 1 0`, over any field. A scaling
in slot 4 normalizes the coefficient; nine explicit injective renamings
connect the listed placements. The finite permutation checks use `decide`.

Scope: the independent-slot Möbius relation allowing all slot renamings.
This does not identify the nine placements under `U0DeclEquiv`, separate
the face family from all other homogeneous families, classify cubic or
quartic full-support forms, or complete O2/BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType
open Finset MvPolynomial
variable {K : Type*} [Field K]
private theorem polyMA_homFace_zero (l : K) : PolyMA (homFace l 0) := by
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by fin_cases v <;> simp [degreeOf_X])
  · exact (degreeOf_mul_le v _ _).trans
      ((Nat.add_le_add_right (degreeOf_C_mul_le _ v l) _).trans
        (by fin_cases v <;> simp [degreeOf_X]))
private theorem face_zero_scaling {l : K} (hl : l ≠ 0) :
    MobEquiv (homFace (1 : K) 0) (homFace l 0) := by
  have hs := MobStep.slot 4 (l, 0, 0, 1) (by simpa [gdet] using hl)
    (polyMA_homFace_zero (1 : K))
  have he : slotPull 4 (l, 0, 0, 1) (homFace (1 : K) 0) = homFace l 0 := by
    simp [slotPull, bsZ, bsDiff, homFace]
  exact he ▸ Relation.EqvGen.rel _ _ hs
private def facePerm : Fin 9 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 4, 2, 3, 1, 5, 6, 7],
    ![0, 5, 2, 3, 1, 4, 6, 7],
    ![0, 2, 1, 3, 4, 6, 5, 7],
    ![0, 4, 1, 3, 2, 6, 5, 7],
    ![0, 6, 1, 3, 2, 4, 5, 7],
    ![0, 3, 1, 2, 5, 6, 4, 7],
    ![0, 5, 1, 2, 3, 6, 4, 7],
    ![0, 6, 1, 2, 3, 5, 4, 7]]

private theorem facePerm_injective (i : Fin 9) : Function.Injective (facePerm i) := by
  fin_cases i <;> decide

private theorem rename_homFace_zero (l : K) (i : Fin 9) :
    rename (facePerm i) (homFace l 0) = homFace l i := by
  fin_cases i <;> simp [homFace, facePerm]

/-- Every listed nonzero face pairing has the canonical Möbius representative. -/
theorem mobEquiv_homFace_one {l : K} (hl : l ≠ 0) (i : Fin 9) :
    MobEquiv (homFace l i) (homFace 1 0) := by
  have hi : MobEquiv (homFace l 0) (homFace l i) := by
    simpa only [MobEquiv, rename_homFace_zero] using
      (Relation.EqvGen.rel _ _ (MobStep.perm (facePerm_injective i)
        (polyMA_homFace_zero l)))
  exact Relation.EqvGen.symm _ _
    (Relation.EqvGen.trans _ _ _ (face_zero_scaling hl) hi)
/-- Nonzero scalar multiples remain in the same face-pairing Möbius class. -/
theorem mobEquiv_C_mul_homFace_one {κ l : K} (hκ : κ ≠ 0) (hl : l ≠ 0) (i : Fin 9) :
    MobEquiv (C κ * homFace l i) (homFace 1 0) := by
  have h := mobEquiv_homFace_one hl i
  have hp : PolyMA (homFace l i) :=
    MobEquiv.polyMA (Relation.EqvGen.symm _ _ h) (polyMA_homFace_zero (1 : K))
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (mobEquiv_C_mul hp hκ)) h
end IntegrableSystems.CubeType
