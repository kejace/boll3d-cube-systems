module

public import IntegrableSystems.Classification.O2Face.FaceDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import IntegrableSystems.Classification.CubeTypeN2HomQuadRed
import Mathlib.Tactic

/-!
# Normalized affine labels on the eight facets

Directions are numbered `0,1,2,3`. A digit is `2 * c₋ + c₊`, so that
`0,1,2,3` mean `AA,AT,TA,TT`. The matrix lemmas use Boolean cube vertices;
this keeps the facet incidence convention independent of the local slot order.
-/

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace IntegrableSystems.CubeType.O2Face.AffineEightFace

open Finset Function Submodule Module
open IntegrableSystems.CubeType.O2Param

abbrev Word := Fin 4 → Fin 4
abbrev Vertex := Fin 4 → Bool
abbrev Facet := Fin 4 × Bool

/-- The two normalized constants attached to a direction. -/
def constant (w : Word) (f : Facet) : ℚ :=
  ((if f.2 then (w f.1).val % 2 else (w f.1).val / 2 : ℕ) : ℚ)

/-- First exact exclusion, involving a homogeneous pair and a mixed pair. -/
def ExclusionOne (w : Word) : Prop :=
  (∃ i, w i = 0) ∧ (∃ i, w i = 1 ∨ w i = 2) ∧ ∀ i, w i ≠ 3

/-- Second exact exclusion; the all-`TA` word is expressly exempt. -/
def ExclusionTwo (w : Word) : Prop :=
  (∃ i, w i = 2) ∧ (∀ i, w i ≠ 1) ∧ ∃ i, w i ≠ 2

/-- The verified normalized label criterion. -/
def Permitted (w : Word) : Prop := ¬ ExclusionOne w ∧ ¬ ExclusionTwo w

instance (w : Word) : Decidable (ExclusionOne w) := inferInstanceAs (Decidable (_ ∧ _))
instance (w : Word) : Decidable (ExclusionTwo w) := inferInstanceAs (Decidable (_ ∧ _))
instance (w : Word) : Decidable (Permitted w) := inferInstanceAs (Decidable (_ ∧ _))

section Matrix

variable {K : Type*} [Field K]

/-- Exact facet support: all eight incident vertex coefficients are nonzero. -/
def FullFacetSupport (A : Facet → Vertex → K) : Prop :=
  ∀ f v, A f v ≠ 0 ↔ v f.1 = f.2

private def star (v : Vertex) (k : Fin 4) : Option (Fin 4) → Facet
  | none => (k, !(v k))
  | some i => (i, v i)

private theorem star_independent {A : Facet → Vertex → K}
    (hA : FullFacetSupport A) (v : Vertex) (k : Fin 4) :
    LinearIndependent K (fun i ↦ A (star v k i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz (x : Vertex) : ∑ i, c i * A (star v k i) x = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hc x
  have hn : c none = 0 := by
    have h := hz (fun i ↦ !(v i))
    have hs (i : Fin 4) : A (star v k (some i)) (fun j ↦ !(v j)) = 0 := by
      apply not_ne_iff.mp
      rw [hA]
      simp [star]
    simp only [Fintype.sum_option, hs, mul_zero, sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right ((hA _ _).mpr (by simp [star]))
  intro i
  cases i with
  | none => exact hn
  | some i =>
    let x : Vertex := update (fun j ↦ !(v j)) i (v i)
    have hs (j : Fin 4) (hji : j ≠ i) : A (star v k (some j)) x = 0 := by
      apply not_ne_iff.mp
      rw [hA]
      simp [star, x, hji]
    have h := hz x
    rw [Fintype.sum_option, hn, zero_mul, zero_add,
      Finset.sum_eq_single i (fun j _ hji ↦ by rw [hs j hji, mul_zero])
        (fun hi ↦ (hi (mem_univ i)).elim)] at h
    exact (mul_eq_zero.mp h).resolve_right ((hA _ _).mpr (by simp [star, x]))

/-- Five independent rows in a rank-five row space span that space. -/
private theorem star_spans {A : Facet → Vertex → K} (hA : FullFacetSupport A)
    (hr : finrank K (span K (Set.range A)) = 5) (v : Vertex) (k : Fin 4) :
    span K (Set.range (fun i ↦ A (star v k i))) = span K (Set.range A) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact span_mono (Set.range_comp_subset_range _ _)
  · rw [finrank_span_eq_card (star_independent hA v k), hr]
    decide

/-- Column-space support lemma. There is at most one supporting facet per normal,
and at least one normal is absent. Thus four incident facets and an opposite
facet avoid the support. Their five independent rows span the row space.

The support hypotheses express “at most three facets with distinct normals”
without choosing an ordering of the supporting facets. -/
theorem affine_colspace_no_small_support {A : Facet → Vertex → K}
    (hA : FullFacetSupport A) (hr : finrank K (span K (Set.range A)) = 5)
    (y : Vertex → K) (s : Facet → Prop)
    (hd : ∀ i, ¬ (s (i, false) ∧ s (i, true)))
    (hm : ∃ k, ¬ s (k, false) ∧ ¬ s (k, true))
    (hy : ∀ f, ¬ s f → ∑ x, A f x * y x = 0) :
    ∀ f, ∑ x, A f x * y x = 0 := by
  classical
  obtain ⟨k, hk⟩ := hm
  let v : Vertex := fun i ↦ decide (s (i, false))
  have hav (i : Fin 4) : ¬ s (i, v i) := by
    by_cases h : s (i, false)
    · simpa [v, h] using fun ht ↦ hd i ⟨h, ht⟩
    · simp [v, h]
  let L : (Vertex → K) →ₗ[K] K :=
    { toFun := fun a ↦ ∑ x, a x * y x
      map_add' := fun a b ↦ by simp [add_mul, sum_add_distrib]
      map_smul' := fun c a ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hs : span K (Set.range (fun i ↦ A (star v k i))) ≤ L.ker := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply hy
    cases i with
    | none =>
      cases h : v k
      · simpa [star, h] using hk.2
      · simpa [star, h] using hk.1
    | some i => exact hav i
  rw [star_spans hA hr v k] at hs
  exact fun f ↦ hs (subset_span (Set.mem_range_self f))

end Matrix

/-- A direction-weight row on a facet, with its own direction omitted. -/
def coefficient (m : Facet → Fin 4 → ℚ) (f : Facet) (v : Vertex) : ℚ :=
  if v f.1 = f.2 then ∏ j, if j ≠ f.1 ∧ v j = true then m f j else 1 else 0

/-- Nonzero direction weights, and zero row sum on every essential facet. -/
def Normalized (w : Word) (m : Facet → Fin 4 → ℚ) : Prop :=
  (∀ f j, j ≠ f.1 → m f j ≠ 0) ∧
  ∀ f, constant w f = 1 → ∑ v, coefficient m f v = 0

instance (w : Word) (m : Facet → Fin 4 → ℚ) : Decidable (Normalized w m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Rank-five consistency, including consistency of the augmented column.
The sign of the constants is immaterial: negating a particular solution
turns `A y = c` into the equation convention `A x + c = 0`. -/
def Admits (w : Word) : Prop :=
  ∃ m : Facet → Fin 4 → ℚ, Normalized w m ∧
    finrank ℚ (span ℚ (Set.range (coefficient m))) = 5 ∧
    ∃ y : Vertex → ℚ, ∀ f, ∑ v, coefficient m f v * y v = constant w f

private theorem coefficient_support {m : Facet → Fin 4 → ℚ}
    (hm : ∀ f j, j ≠ f.1 → m f j ≠ 0) : FullFacetSupport (coefficient m) := by
  intro f v
  by_cases h : v f.1 = f.2
  · simp only [coefficient, h, ite_true, iff_true]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    split_ifs with hj
    · exact hm f j hj.1
    · exact one_ne_zero
  · simp [coefficient, h]

private theorem coefficient_origin (m : Facet → Fin 4 → ℚ) (f : Facet) :
    coefficient m f (fun _ ↦ false) = if f.2 then 0 else 1 := by
  cases f with
  | mk i b => cases b <;> simp [coefficient]

private theorem exclusion_supports : ∀ w : Word,
    (ExclusionOne w →
      (∀ i, ¬ (constant w (i, false) ≠ 0 ∧ constant w (i, true) ≠ 0)) ∧
      (∃ i, constant w (i, false) = 0 ∧ constant w (i, true) = 0) ∧
      ∃ f, constant w f ≠ 0) ∧
    (ExclusionTwo w →
      (∀ i, ¬ (constant w (i, false) - 1 ≠ 0 ∧ constant w (i, true) ≠ 0)) ∧
      (∃ i, constant w (i, false) - 1 = 0 ∧ constant w (i, true) = 0) ∧
      ∃ f, constant w f - (if f.2 then 0 else 1) ≠ 0) := by
  decide +kernel

/-- Necessity of both exclusions, for the full normalized rank-one affine family. -/
theorem affine_pattern_necessary {w : Word} (hw : Admits w) : Permitted w := by
  classical
  obtain ⟨m, hm, hr, y, hy⟩ := hw
  have hA := coefficient_support hm.1
  constructor
  · intro h
    obtain ⟨hd, hk, f, hf⟩ := (exclusion_supports w).1 h
    have hz := affine_colspace_no_small_support hA hr y
      (fun f ↦ constant w f ≠ 0) hd
      (by simpa only [not_not] using hk)
      (fun g hg ↦ (hy g).trans (not_ne_iff.mp hg)) f
    exact hf ((hy f).symm.trans hz)
  · intro h
    obtain ⟨hd, hk, f, hf⟩ := (exclusion_supports w).2 h
    let s : Facet → Prop := fun g ↦ constant w g - (if g.2 then 0 else 1) ≠ 0
    let z : Vertex → ℚ := fun v ↦ y v - if v = (fun _ ↦ false) then 1 else 0
    have hz (g : Facet) :
        ∑ v, coefficient m g v * z v = constant w g - (if g.2 then 0 else 1) := by
      simp [z, mul_sub, sum_sub_distrib, hy, coefficient_origin]
    have hd' : ∀ i, ¬ (s (i, false) ∧ s (i, true)) := by
      simpa [s] using hd
    have hk' : ∃ i, ¬ s (i, false) ∧ ¬ s (i, true) := by
      simpa [s] using hk
    have hzero := affine_colspace_no_small_support hA hr z s hd' hk'
      (fun g hg ↦ (hz g).trans (not_ne_iff.mp hg)) f
    exact hf ((hz f).symm.trans hzero)

/-- Stable sorting permutation: ties are broken by the original axis number. -/
def axisRank (w : Word) (i : Fin 4) : Fin 4 :=
  Fin.ofNat 4 ((Finset.univ.filter fun j : Fin 4 ↦
    w j < w i ∨ (w j = w i ∧ j < i)).card)

/-- The transport of each multiset witness is an element of `S₄`. -/
theorem axisRank_bijective (w : Word) : Bijective (axisRank w) := by
  have h : ∀ w : Word, Bijective (axisRank w) := by decide +kernel
  exact h w

/-- Decimal key of the multiset, in the same order as `affine.json`. -/
def multisetKey (w : Word) : ℕ :=
  ∑ i, (w i).val * 10 ^ (3 - (axisRank w i).val)

/-- The exact twenty integer matrices in the checked witness file. Diagonal
entries are unused and are filled with `1` instead of JSON `null`. -/
def seedWeights (n : ℕ) : Fin 4 → Fin 4 → ℚ :=
  if n = 0 then ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]] else
  if n = 3 then ![![1, 1, -1, -1], ![1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1]] else
  if n = 13 then ![![1, -1, -1, -1], ![1, 1, -1, -1], ![1, -1, 1, -2], ![1, -1, -1, 1]] else
  if n = 33 then ![![1, 1, -1, -1], ![1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1]] else
  if n = 113 then ![![1, -1, -1, -1], ![1, 1, -1, -2], ![1, -1, 1, -2], ![1, -1, -1, 1]] else
  if n = 123 then ![![1, -1, 1, -1], ![-1, 1, 1, -2], ![-1, 1, 1, -2], ![-1, -1, 1, 1]] else
  if n = 133 then ![![1, -1, -1, -1], ![1, 1, -2, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] else
  if n = 333 then ![![1, -1, -1, -1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] else
  if n = 1111 then ![![1, 1, 1, -1], ![1, 1, 1, -1], ![1, 1, 1, -1], ![-1, 1, 1, 1]] else
  if n = 1112 then ![![1, 1, -1, 1], ![1, 1, -1, 1], ![-1, 1, 1, 1], ![1, 1, -1, 1]] else
  if n = 1113 then ![![1, -1, -1, -2], ![-1, 1, -1, -2], ![-1, -1, 1, -2], ![-1, -1, -1, 1]] else
  if n = 1122 then ![![1, 1, -1, -1], ![1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1]] else
  if n = 1123 then ![![1, -1, 1, -2], ![-1, 1, 1, -2], ![1, -1, 1, -2], ![-1, -1, 1, 1]] else
  if n = 1133 then ![![1, -1, -2, -1], ![-1, 1, -2, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]] else
  if n = 1222 then ![![1, 1, -1, -1], ![1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1]] else
  if n = 1223 then ![![1, -1, -1, -2], ![1, 1, -1, -2], ![1, -1, 1, -2], ![-1, -1, -1, 1]] else
  if n = 1233 then ![![1, 1, -2, -1], ![1, 1, -2, -1], ![-1, 1, 1, -1], ![-1, 1, -1, 1]] else
  if n = 1333 then ![![1, -2, -1, -1], ![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]] else
  if n = 2222 then ![![1, 1, -1, -1], ![1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1]] else
  if n = 3333 then ![![1, -1, -1, -1], ![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]] else
  fun _ _ ↦ 1

/-- Axis permutation of the relevant multiset witness. Both facets use the
same direction weights, exactly as in the JSON certificate. -/
def witnessWeights (w : Word) (f : Facet) (j : Fin 4) : ℚ :=
  seedWeights (multisetKey w) (axisRank w f.1) (axisRank w j)

private def topVertex : Vertex := fun _ ↦ true
private def nearVertex (j : Fin 4) : Vertex := update topVertex j false
private def pivot (A : Facet → Vertex → ℚ) (j : Fin 4) : ℚ := A (j, false) (nearVertex j)
private def topRatio (A : Facet → Vertex → ℚ) (f : Facet) : ℚ :=
  A f topVertex / A (0, true) topVertex
private def rowRatio (A : Facet → Vertex → ℚ) (f : Facet) (j : Fin 4) : ℚ :=
  (A f (nearVertex j) - topRatio A f * A (0, true) (nearVertex j)) / pivot A j
private def particular (A : Facet → Vertex → ℚ) (w : Word) (v : Vertex) : ℚ :=
  (if v = topVertex then
    (constant w (0, true) - ∑ j, A (0, true) (nearVertex j) *
      (constant w (j, false) / pivot A j)) / A (0, true) topVertex else 0) +
  ∑ j, if v = nearVertex j then constant w (j, false) / pivot A j else 0

/-- An entirely rational certificate: nonzero weights, essential row sums,
a five-row spanning identity, and a particular solution for the constants. -/
private def WitnessValid (w : Word) : Prop :=
  let m := witnessWeights w
  let A := coefficient m
  Normalized w m ∧
    (∀ f v, A f v = topRatio A f * A (0, true) v +
      ∑ j, rowRatio A f j * A (j, false) v) ∧
    ∀ f, ∑ v, A f v * particular A w v = constant w f

private instance (w : Word) : Decidable (WitnessValid w) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem witness_00 : ∀ c d : Fin 4,
    Permitted ![0,0,c,d] → WitnessValid ![0,0,c,d] := by decide +kernel
private theorem witness_01 : ∀ c d : Fin 4,
    Permitted ![0,1,c,d] → WitnessValid ![0,1,c,d] := by decide +kernel
private theorem witness_02 : ∀ c d : Fin 4,
    Permitted ![0,2,c,d] → WitnessValid ![0,2,c,d] := by decide +kernel
private theorem witness_03 : ∀ c d : Fin 4,
    Permitted ![0,3,c,d] → WitnessValid ![0,3,c,d] := by decide +kernel
private theorem witness_10 : ∀ c d : Fin 4,
    Permitted ![1,0,c,d] → WitnessValid ![1,0,c,d] := by decide +kernel
private theorem witness_11 : ∀ c d : Fin 4,
    Permitted ![1,1,c,d] → WitnessValid ![1,1,c,d] := by decide +kernel
private theorem witness_12 : ∀ c d : Fin 4,
    Permitted ![1,2,c,d] → WitnessValid ![1,2,c,d] := by decide +kernel
private theorem witness_13 : ∀ c d : Fin 4,
    Permitted ![1,3,c,d] → WitnessValid ![1,3,c,d] := by decide +kernel
private theorem witness_20 : ∀ c d : Fin 4,
    Permitted ![2,0,c,d] → WitnessValid ![2,0,c,d] := by decide +kernel
private theorem witness_21 : ∀ c d : Fin 4,
    Permitted ![2,1,c,d] → WitnessValid ![2,1,c,d] := by decide +kernel
private theorem witness_22 : ∀ c d : Fin 4,
    Permitted ![2,2,c,d] → WitnessValid ![2,2,c,d] := by decide +kernel
private theorem witness_23 : ∀ c d : Fin 4,
    Permitted ![2,3,c,d] → WitnessValid ![2,3,c,d] := by decide +kernel
private theorem witness_30 : ∀ c d : Fin 4,
    Permitted ![3,0,c,d] → WitnessValid ![3,0,c,d] := by decide +kernel
private theorem witness_31 : ∀ c d : Fin 4,
    Permitted ![3,1,c,d] → WitnessValid ![3,1,c,d] := by decide +kernel
private theorem witness_32 : ∀ c d : Fin 4,
    Permitted ![3,2,c,d] → WitnessValid ![3,2,c,d] := by decide +kernel
private theorem witness_33 : ∀ c d : Fin 4,
    Permitted ![3,3,c,d] → WitnessValid ![3,3,c,d] := by decide +kernel

private theorem witness_check : ∀ w : Word, Permitted w → WitnessValid w := by
  have h : ∀ a b c d : Fin 4,
      Permitted ![a,b,c,d] → WitnessValid ![a,b,c,d] := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact witness_00
    · exact witness_01
    · exact witness_02
    · exact witness_03
    · exact witness_10
    · exact witness_11
    · exact witness_12
    · exact witness_13
    · exact witness_20
    · exact witness_21
    · exact witness_22
    · exact witness_23
    · exact witness_30
    · exact witness_31
    · exact witness_32
    · exact witness_33
  intro w hw
  have he : w = ![w 0, w 1, w 2, w 3] := by
    ext i
    fin_cases i <;> rfl
  rw [he] at hw ⊢
  exact h _ _ _ _ hw

/-- All permitted words have rank-five normalized affine systems, with exactly
consistent augmented columns. The witness is the sorted JSON matrix transported
by the stable axis permutation. -/
theorem affine_pattern_sufficient {w : Word} (hw : Permitted w) : Admits w := by
  classical
  obtain ⟨hm, hs, hy⟩ := witness_check w hw
  let A := coefficient (witnessWeights w)
  let B := span ℚ (Set.range (fun i ↦ A (star (fun _ ↦ false) 0 i)))
  have he : span ℚ (Set.range A) = B := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨f, rfl⟩
      have hrow : A f = topRatio A f • A (0, true) +
          ∑ j, rowRatio A f j • A (j, false) := by
        ext v
        exact hs f v
      rw [hrow]
      exact B.add_mem
        (B.smul_mem _ (subset_span ⟨none, rfl⟩))
        (B.sum_mem fun j _ ↦ B.smul_mem _ (subset_span ⟨some j, rfl⟩))
    · apply span_mono
      rintro _ ⟨i, rfl⟩
      exact Set.mem_range_self _
  refine ⟨witnessWeights w, hm, ?_, particular A w, hy⟩
  rw [he, finrank_span_eq_card (star_independent (coefficient_support hm.1) _ _)]
  decide

/-- Exact pure-affine normalized rank-consistency classification. -/
theorem affine_pattern_iff (w : Word) : Admits w ↔ Permitted w :=
  ⟨affine_pattern_necessary, affine_pattern_sufficient⟩

/-- Opposite-equal words are precisely those using only `AA` and `TT`. -/
def OppositeEqual (w : Word) : Prop := ∀ i, w i = 0 ∨ w i = 3

instance (w : Word) : Decidable (OppositeEqual w) := inferInstanceAs (Decidable (∀ _ : Fin 4, _))

/-- Sorted representatives of direction multisets. -/
def Sorted (w : Word) : Prop := w 0 ≤ w 1 ∧ w 1 ≤ w 2 ∧ w 2 ≤ w 3

instance (w : Word) : Decidable (Sorted w) := inferInstanceAs (Decidable (_ ∧ _))

/-- The exact finite census, including both denominators and the multiset census.
All counts use ordinary kernel reduction. -/
theorem affine_exact_counts :
    Fintype.card Word = 256 ∧
    (Finset.univ.filter fun w : Word ↦ Permitted w).card = 142 ∧
    (Finset.univ.filter fun w : Word ↦ OppositeEqual w).card = 16 ∧
    (Finset.univ.filter fun w : Word ↦ OppositeEqual w ∧ Permitted w).card = 16 ∧
    (Finset.univ.filter fun w : Word ↦ Sorted w).card = 35 ∧
    (Finset.univ.filter fun w : Word ↦ Sorted w ∧ Permitted w).card = 20 := by
  decide +kernel

/-- The eight vertex coefficients of a rank-one direction-weight face. -/
def localWeights (w : Word) (f : Facet) (T : Fin 3 → Fin 4) : Fin 8 → ℚ :=
  let m := witnessWeights w f
  ![1, m (T 0), m (T 1), m (T 2), m (T 0)*m (T 1),
    m (T 0)*m (T 2), m (T 1)*m (T 2), m (T 0)*m (T 1)*m (T 2)]

/-- An affine equation with eight specified linear coefficients. -/
def affineRule (a : Fin 8 → ℚ) (c : ℚ) (f : Fin 8 → ℚ) : ℚ :=
  (∑ i, a i * f i) + c

/-- The actual eight-face system associated to the exact integer witnesses. -/
def affineSystem (w : Word) : Face8System ℚ where
  lower l := affineRule (localWeights w (oppFace l, false) (lowerTriple l))
    (constant w (oppFace l, false))
  upper i := affineRule (localWeights w (i, true) (upperTriple i)) (constant w (i, true))

private theorem rule_slope (a : Fin 8 → ℚ) (c : ℚ) (f : Fin 8 → ℚ) :
    slope (affineRule a c) f = a 7 := by
  simp [slope, affineRule, Fin.sum_univ_eight, update]

private theorem rule_solve (a : Fin 8 → ℚ) (c : ℚ) (f : Fin 8 → ℚ) :
    solve (affineRule a c) f = -(c + ∑ i : Fin 7, a i.castSucc * f i.castSucc) / a 7 := by
  simp [solve, rule_slope, affineRule, Fin.sum_univ_succ, update]
  ring

private abbrev AffineVector := ℚ × (Fin 11 → ℚ)
private def scalarVector (c : ℚ) : AffineVector := (c, 0)
private def coordVector (i : Fin 11) : AffineVector := (0, Pi.single i 1)
private def value (z : Fin 11 → ℚ) : AffineVector →ₗ[ℚ] ℚ where
  toFun a := a.1 + ∑ i, a.2 i * z i
  map_add' a b := by simp [add_mul, sum_add_distrib]; ring
  map_smul' c a := by simp [mul_add, mul_assoc, Finset.mul_sum]

private theorem value_scalar (z : Fin 11 → ℚ) (c : ℚ) :
    value z (scalarVector c) = c := by simp [value, scalarVector]
private theorem value_coord (z : Fin 11 → ℚ) (i : Fin 11) :
    value z (coordVector i) = z i := by simp [value, coordVector, Pi.single_apply, ite_mul]

private def lowerVector (w : Word) (l : Fin 4) : AffineVector :=
  let a := localWeights w (oppFace l, false) (lowerTriple l);
  -(a 7)⁻¹ • (scalarVector (constant w (oppFace l, false)) +
    ∑ k : Fin 7, a k.castSucc • coordVector (lowerIdx l k))

private def upperVector (w : Word) (i : Fin 4) : AffineVector :=
  let a := localWeights w (i, true) (upperTriple i);
  -(a 7)⁻¹ • (scalarVector (constant w (i, true)) +
    (∑ k : Fin 4, a k.castSucc.castSucc.castSucc.castSucc • coordVector (upperIdx i k)) +
    a 4 • lowerVector w (upperLow i 0) + a 5 • lowerVector w (upperLow i 1) +
    a 6 • lowerVector w (upperLow i 2))

private theorem lowerVector_value (w : Word) (z : Fin 11 → ℚ) (l : Fin 4) :
    value z (lowerVector w l) = (initialOfCoords z).lowerSolveS (affineSystem w) l := by
  simp only [lowerVector, map_smul, map_add, map_sum, value_scalar, value_coord, smul_eq_mul]
  fin_cases l <;>
    simp [affineSystem, Initial.lowerSolveS, rule_solve, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, initialOfCoords, face, lowerIdx, Fin.sum_univ_succ, div_eq_mul_inv] <;> ring

private theorem upperVector_value (w : Word) (z : Fin 11 → ℚ) (i : Fin 4) :
    value z (upperVector w i) = (initialOfCoords z).topS (affineSystem w) i := by
  simp only [upperVector, map_smul, map_add, map_sum, value_scalar, value_coord,
    lowerVector_value, smul_eq_mul]
  fin_cases i <;>
    simp [Initial.topS, affineSystem, rule_solve, Initial.upperFaceS, upperIdx, upperLow,
      face, initialOfCoords, Fin.sum_univ_succ, div_eq_mul_inv] <;> ring

private def TopsValid (w : Word) : Prop :=
  (∀ l, localWeights w (oppFace l, false) (lowerTriple l) 7 ≠ 0) ∧
  (∀ i, localWeights w (i, true) (upperTriple i) 7 ≠ 0) ∧
  ∀ i, upperVector w i = upperVector w 0
private instance (w : Word) : Decidable (TopsValid w) := inferInstanceAs (Decidable (_ ∧ _))

private theorem tops_00 : ∀ c d : Fin 4,
    Permitted ![0,0,c,d] → TopsValid ![0,0,c,d] := by decide +kernel
private theorem tops_01 : ∀ c d : Fin 4,
    Permitted ![0,1,c,d] → TopsValid ![0,1,c,d] := by decide +kernel
private theorem tops_02 : ∀ c d : Fin 4,
    Permitted ![0,2,c,d] → TopsValid ![0,2,c,d] := by decide +kernel
private theorem tops_03 : ∀ c d : Fin 4,
    Permitted ![0,3,c,d] → TopsValid ![0,3,c,d] := by decide +kernel
private theorem tops_10 : ∀ c d : Fin 4,
    Permitted ![1,0,c,d] → TopsValid ![1,0,c,d] := by decide +kernel
private theorem tops_11 : ∀ c d : Fin 4,
    Permitted ![1,1,c,d] → TopsValid ![1,1,c,d] := by decide +kernel
private theorem tops_12 : ∀ c d : Fin 4,
    Permitted ![1,2,c,d] → TopsValid ![1,2,c,d] := by decide +kernel
private theorem tops_13 : ∀ c d : Fin 4,
    Permitted ![1,3,c,d] → TopsValid ![1,3,c,d] := by decide +kernel
private theorem tops_20 : ∀ c d : Fin 4,
    Permitted ![2,0,c,d] → TopsValid ![2,0,c,d] := by decide +kernel
private theorem tops_21 : ∀ c d : Fin 4,
    Permitted ![2,1,c,d] → TopsValid ![2,1,c,d] := by decide +kernel
private theorem tops_22 : ∀ c d : Fin 4,
    Permitted ![2,2,c,d] → TopsValid ![2,2,c,d] := by decide +kernel
private theorem tops_23 : ∀ c d : Fin 4,
    Permitted ![2,3,c,d] → TopsValid ![2,3,c,d] := by decide +kernel
private theorem tops_30 : ∀ c d : Fin 4,
    Permitted ![3,0,c,d] → TopsValid ![3,0,c,d] := by decide +kernel
private theorem tops_31 : ∀ c d : Fin 4,
    Permitted ![3,1,c,d] → TopsValid ![3,1,c,d] := by decide +kernel
private theorem tops_32 : ∀ c d : Fin 4,
    Permitted ![3,2,c,d] → TopsValid ![3,2,c,d] := by decide +kernel
private theorem tops_33 : ∀ c d : Fin 4,
    Permitted ![3,3,c,d] → TopsValid ![3,3,c,d] := by decide +kernel

private theorem tops_check (w : Word) (hw : Permitted w) : TopsValid w := by
  have h : ∀ a b c d : Fin 4, Permitted ![a,b,c,d] → TopsValid ![a,b,c,d] := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact tops_00
    · exact tops_01
    · exact tops_02
    · exact tops_03
    · exact tops_10
    · exact tops_11
    · exact tops_12
    · exact tops_13
    · exact tops_20
    · exact tops_21
    · exact tops_22
    · exact tops_23
    · exact tops_30
    · exact tops_31
    · exact tops_32
    · exact tops_33
  have he : w = ![w 0, w 1, w 2, w 3] := by ext i; fin_cases i <;> rfl
  rw [he] at hw ⊢
  exact h _ _ _ _ hw

/-- The exact rational witnesses satisfy the repository's `GenericAgreeS`
predicate, in addition to the rank and augmented-column certificates above. -/
theorem affine_pattern_genericAgreeS {w : Word} (hw : Permitted w) :
    GenericAgreeS (affineSystem w) := by
  obtain ⟨hl, hu, ht⟩ := tops_check w hw
  refine ⟨1, one_ne_zero, fun z _ ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro l
    simpa only [affineSystem, rule_slope] using hl l
  · intro i
    simpa only [affineSystem, rule_slope] using hu i
  · have h (i : Fin 4) : (initialOfCoords z).topS (affineSystem w) i =
        (initialOfCoords z).topS (affineSystem w) 0 := by
      rw [← upperVector_value, ← upperVector_value, ht i]
    exact ⟨(h 1).symm, (h 2).symm, (h 3).symm⟩

/-- The linear and augmented matrices both have row rank exactly five. -/
theorem affine_augmented_rank {w : Word} (hw : Permitted w) :
    ∃ m : Facet → Fin 4 → ℚ, Normalized w m ∧
      finrank ℚ (span ℚ (Set.range (coefficient m))) = 5 ∧
      finrank ℚ (span ℚ (Set.range fun f ↦ (coefficient m f, constant w f))) = 5 := by
  classical
  obtain ⟨m,hm,hr,y,hy⟩ := affine_pattern_sufficient hw
  refine ⟨m,hm,hr,?_⟩
  let g : (Vertex → ℚ) →ₗ[ℚ] ((Vertex → ℚ) × ℚ) :=
    { toFun := fun a ↦ (a, ∑ v, a v * y v)
      map_add' := fun a b ↦ Prod.ext rfl (by simp [add_mul, sum_add_distrib])
      map_smul' := fun c a ↦ Prod.ext rfl (by simp [mul_assoc, Finset.mul_sum]) }
  have hg : Injective g := fun _ _ h ↦ congrArg Prod.fst h
  have hs : Set.range (fun f ↦ (coefficient m f, constant w f)) =
      g '' Set.range (coefficient m) := by
    ext p
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨coefficient m f, Set.mem_range_self f, Prod.ext rfl (hy f)⟩
    · rintro ⟨a,⟨f,rfl⟩,rfl⟩
      exact ⟨f, Prod.ext rfl (hy f).symm⟩
  rw [hs, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective g hg _).finrank_eq.symm.trans hr

end IntegrableSystems.CubeType.O2Face.AffineEightFace
