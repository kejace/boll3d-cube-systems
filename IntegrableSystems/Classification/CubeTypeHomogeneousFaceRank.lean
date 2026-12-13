module

public import IntegrableSystems.Classification.CubeTypeHomogeneousFaceEquiv
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Pair-rank bound for the canonical homogeneous face pairing

Over every field, the canonical face pairing has all two-slot flattening
ranks at most two. The proof displays two spanning residual monomials for
every slot pair. This rank bound alone is not a homogeneous classification,
a declared-placement separation, or an O2/BHCC conclusion.
-/

@[expose] public section

namespace IntegrableSystems.CubeType
open MvPolynomial
variable {K : Type*} [Field K]
noncomputable section
private theorem pairRank_le_two_of_mem (P : MvPolynomial (Fin 8) K)
    (i j : Fin 8) (w : Fin 2 → MvPolynomial (Fin 8) K)
    (h : ∀ n, pairCoeff i j P n ∈ Submodule.span K (Set.range w)) :
    pairRank i j P ≤ 2 := by
  haveI : Module.Finite K (Submodule.span K (Set.range w)) :=
    Module.Finite.span_of_finite K (Set.finite_range w)
  exact (Submodule.finrank_mono
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))).trans
      (by simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card w)
set_option maxHeartbeats 2000000 in
/-- The canonical face pairing has every two-slot flattening rank at most two. -/
theorem pairRankLE_two_homFace_one : PairRankLE 2 (homFace (1 : K) 0) := by
  intro i j hij
  let w : Fin 2 → MvPolynomial (Fin 8) K :=
    ![(if i = 1 ∨ j = 1 then 1 else X 1) * (if i = 7 ∨ j = 7 then 1 else X 7),
      (if i = 4 ∨ j = 4 then 1 else X 4) * (if i = 5 ∨ j = 5 then 1 else X 5)]
  apply pairRank_le_two_of_mem _ _ _ w
  intro n
  have h0 : w 0 ∈ Submodule.span K (Set.range w) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h1 : w 1 ∈ Submodule.span K (Set.range w) :=
    Submodule.subset_span ⟨1, rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases n <;>
    simp_all [homFace, pairCoeff, bsZ, bsDiff, w]
  all_goals exact Submodule.add_mem _ h0 h1
end
end IntegrableSystems.CubeType
