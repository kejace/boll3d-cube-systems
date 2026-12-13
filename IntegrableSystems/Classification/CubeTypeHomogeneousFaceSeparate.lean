module

public import IntegrableSystems.Classification.CubeTypeHomogeneousFaceRank

/-!
# Homogeneous face pairings are separate from Miwa and edge forms

Over every field, every face pairing with nonzero parameter has two-slot
flattening ranks at most two. Thus no nonzero scalar multiple is MobEquiv
to any nonzero scalar multiple of a Miwa form with both parameters nonzero,
or an edge form with both parameters nonzero (and arbitrary constant term).
The distinction uses the already proved rank lower bounds three and four.

Together with the existing Miwa/edge separation, this distinguishes the
three families in HomQuadNF. It does not classify parameters within Miwa or
edge families, separate declared face placements, or complete O2/BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType
open MvPolynomial
variable {K : Type*} [Field K]
noncomputable section
private theorem canonical_polyMA : PolyMA (homFace (1 : K) 0) := by
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by fin_cases v <;> simp [degreeOf_X])
  · exact (degreeOf_mul_le v _ _).trans
      ((Nat.add_le_add_right (degreeOf_C_mul_le _ v (1 : K)) _).trans
        (by fin_cases v <;> simp [degreeOf_X]))
private theorem mobEquiv_unscale {P : MvPolynomial (Fin 8) K} {κ : K}
    (hκ : κ ≠ 0) (hp : PolyMA (C κ * P)) : MobEquiv (C κ * P) P := by
  have h := mobEquiv_C_mul hp (inv_ne_zero hκ)
  simpa [← mul_assoc, ← map_mul, hκ] using h
/-- All nonzero homogeneous face pairings have pair-rank bound two. -/
theorem pairRankLE_two_homFace {l : K} (hl : l ≠ 0) (i : Fin 9) :
    PairRankLE 2 (homFace l i) := by
  have h := mobEquiv_homFace_one hl i
  exact (h.pairRankLE_iff (MobEquiv.polyMA (Relation.EqvGen.symm _ _ h) canonical_polyMA) 2).mpr
    pairRankLE_two_homFace_one
/-- Scaled face pairings are never Möbius equivalent to nondegenerate scaled Miwa forms. -/
theorem not_mobEquiv_homFace_miwa {κ μ l a b : K}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) (hl : l ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (i : Fin 9) : ¬ MobEquiv (C κ * homFace l i) (C μ * u0MiwaPoly a b) := by
  intro h
  have hf := Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (mobEquiv_C_mul_homFace_one hκ hl i)) h
  have hm := Relation.EqvGen.trans _ _ _ hf
    (mobEquiv_unscale hμ (MobEquiv.polyMA hf canonical_polyMA))
  exact not_pairRankLE_two_u0MiwaPoly ha hb
    ((MobEquiv.pairRankLE_iff hm canonical_polyMA 2).mp pairRankLE_two_homFace_one)
/-- Scaled face pairings are never Möbius equivalent to nondegenerate scaled edge forms. -/
theorem not_mobEquiv_homFace_edge {κ μ l a b : K}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) (hl : l ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (i : Fin 9) (c : K) :
    ¬ MobEquiv (C κ * homFace l i) (C μ * u0EdgeQuad a b c) := by
  intro h
  have hf := Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (mobEquiv_C_mul_homFace_one hκ hl i)) h
  have he := Relation.EqvGen.trans _ _ _ hf
    (mobEquiv_unscale hμ (MobEquiv.polyMA hf canonical_polyMA))
  have hr := (MobEquiv.pairRankLE_iff he canonical_polyMA 2).mp
    pairRankLE_two_homFace_one
  exact not_pairRankLE_three_u0EdgeQuad ha hb c
    (fun j k hjk ↦ (hr j k hjk).trans (by decide : 2 ≤ 3))
end
end IntegrableSystems.CubeType
