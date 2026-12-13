module

public import IntegrableSystems.Cube.Basic
public import IntegrableSystems.Geometry.SingleSite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# The all-dimensional linear mixed-difference control

The signed sum over a cube is the iterated first difference, up to an overall
sign. Its coefficients are units at every vertex. This is a linear control for
the bare cube-completion specification; it is not an essentially nonlinear BHCC
construction. The full consistency assertion uses every initial datum.
-/

@[expose] public section

namespace IntegrableSystems.MixedDifference

open scoped BigOperators
open Cube

variable {K : Type*} [CommRing K]

/-- The top vertex of an arbitrary cube. -/
def top (n : ℕ) : Vertex n := fun _ ↦ true

/-- The unit sign of a cube vertex, expressed as a product of one-coordinate signs. -/
def sign {n : ℕ} (v : Vertex n) : K := ∏ i, if v i then -1 else 1

/-- The linear mixed-difference residual. -/
def residual {n : ℕ} (f : Vertex n → K) : K := ∑ v, sign v * f v

/-- The same scalar relation in the common oriented cube interface. -/
def equation (n : ℕ) : Cube.Equation n Unit K := fun _ f ↦ residual f = 0

/-- Restrict an actual cube configuration to its indicated face. -/
def face {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) (b : Bool) :
    Vertex n → K := fun v ↦ f (Fin.insertNth i b v)

/-- A scalar supported at one cube vertex. -/
def pulse {n : ℕ} (v : Vertex n) (c : K) : Vertex n → K :=
  fun w ↦ if w = v then c else 0

private theorem weight_sum {n : ℕ} (v : Vertex n) :
    Cube.weight v = ∑ i, if v i then 1 else 0 := by
  simp [Cube.weight]

/-- A face insertion adds precisely the fixed bit to Hamming weight. -/
theorem weight_insertNth {n : ℕ} (i : Fin (n + 1)) (b : Bool) (v : Vertex n) :
    Cube.weight (Fin.insertNth i b v) = (if b then 1 else 0) + Cube.weight v := by
  simp only [weight_sum]
  rw [Fin.sum_univ_succAbove _ i]
  simp

/-- Hamming weight never exceeds the cube dimension. -/
theorem weight_le {n : ℕ} (v : Vertex n) : Cube.weight v ≤ n := by
  simpa [Cube.weight] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ v i = true)

/-- Only the top vertex has maximal Hamming weight. -/
theorem weight_eq_dimension {n : ℕ} (v : Vertex n) : Cube.weight v = n ↔ v = top n := by
  constructor
  · intro h
    have h' : ((Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = true)).card =
        (Finset.univ : Finset (Fin n)).card := by simpa [Cube.weight] using h
    funext i
    exact Finset.card_filter_eq_iff.mp h' i (Finset.mem_univ i)
  · rintro rfl
    simp [Cube.weight, top]

/-- The product sign squares to one, in every characteristic. -/
theorem sign_square {n : ℕ} (v : Vertex n) : (sign v : K) * sign v = 1 := by
  simp only [sign, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases v i <;> simp

/-- Every missing-site coefficient is a unit, even in rings of characteristic two. -/
theorem sign_isUnit {n : ℕ} (v : Vertex n) : IsUnit (sign v : K) :=
  ⟨⟨sign v, sign v, sign_square v, sign_square v⟩, rfl⟩

/-- Inserting a bit multiplies the sign by precisely its one-coordinate sign. -/
theorem sign_insertNth {n : ℕ} (i : Fin (n + 1)) (b : Bool) (v : Vertex n) :
    (sign (Fin.insertNth i b v) : K) = (if b then -1 else 1) * sign v := by
  rw [sign, Fin.prod_univ_succAbove _ i]
  simp [sign]

/-- Split the whole residual into the lower residual minus the upper residual. -/
theorem residual_split {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    residual f = residual (face f i false) - residual (face f i true) := by
  rw [residual, ← (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Bool) i).sum_comp]
  rw [Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, sign_insertNth, residual, face, sub_eq_add_neg, add_comm]

/-- Residuals are additive. -/
theorem residual_add {n : ℕ} (f g : Vertex n → K) :
    residual (f + g) = residual f + residual g := by
  simp [residual, mul_add, Finset.sum_add_distrib]

/-- Residual of a single supported value. -/
theorem residual_pulse {n : ℕ} (v : Vertex n) (c : K) :
    residual (pulse v c) = sign v * c := by
  simp [residual, pulse]

/-- The unique correction at one vertex that kills the residual. -/
def correct {n : ℕ} (f : Vertex n → K) (v : Vertex n) : Vertex n → K :=
  f + pulse v (-sign v * residual f)

/-- The explicit one-vertex correction solves the equation over any commutative ring. -/
theorem correct_residual {n : ℕ} (f : Vertex n → K) (v : Vertex n) :
    residual (correct f v) = 0 := by
  rw [correct, residual_add, residual_pulse]
  have h := sign_square (K := K) v
  linear_combination -residual f * h

/-- Correction leaves every other vertex unchanged. -/
theorem correct_other {n : ℕ} (f : Vertex n → K) (v w : Vertex n) (hw : w ≠ v) :
    correct f v w = f w := by
  simp [correct, pulse, hw]

/-- Equal residuals and agreement off one vertex force agreement at that vertex as well. -/
theorem eq_of_residual_eq {n : ℕ} (f g : Vertex n → K) (v : Vertex n)
    (hr : residual f = residual g) (ho : ∀ w, w ≠ v → f w = g w) : f = g := by
  have he : f = g + pulse v (f v - g v) := by
    funext w
    by_cases hw : w = v
    · subst w
      simp [pulse]
    · simp [pulse, hw, ho w hw]
  have hz : sign v * (f v - g v) = 0 := by
    rw [he, residual_add, residual_pulse] at hr
    linear_combination hr
  have hv : f v = g v := by
    have hs := sign_square (K := K) v
    linear_combination sign v * hz - (f v - g v) * hs
  funext w
  by_cases hw : w = v
  · simpa [hw] using hv
  · exact ho w hw

/-- The maximal vertex of one lower face of an `(n+1)`-cube. -/
def lowerTop {n : ℕ} (i : Fin (n + 1)) : Vertex (n + 1) :=
  Fin.insertNth i false (top n)

@[simp]
theorem weight_top (n : ℕ) : Cube.weight (top n) = n :=
  (weight_eq_dimension _).mpr rfl

@[simp]
theorem weight_lowerTop {n : ℕ} (i : Fin (n + 1)) : Cube.weight (lowerTop i) = n := by
  simp [lowerTop, weight_insertNth]

/-- Every other coordinate of a lower-face maximum is true. -/
theorem lowerTop_apply_ne {n : ℕ} (i j : Fin (n + 1)) (h : j ≠ i) :
    lowerTop i j = true := by
  obtain ⟨k, rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left h
  simp [lowerTop, top]

/-- Lower faces see only their own maximal-vertex pulse. -/
theorem face_pulse_lowerTop {n : ℕ} (i j : Fin (n + 1)) (c : K) :
    face (pulse (lowerTop j) c) i false = if i = j then pulse (top n) c else 0 := by
  funext v
  by_cases h : i = j
  · subst j
    simp [face, pulse, lowerTop, Fin.insertNth_inj]
  · have hn : Fin.insertNth i false v ≠ lowerTop j := by
      intro he
      have ha := congrFun he i
      simp [lowerTop_apply_ne j i h] at ha
    simp [face, pulse, h, hn]

/-- Faces preserve pointwise addition. -/
theorem face_add {n : ℕ} (f g : Vertex (n + 1) → K) (i : Fin (n + 1)) (b : Bool) :
    face (f + g) i b = face f i b + face g i b := rfl

/-- Faces preserve finite sums of fields. -/
theorem face_sum {n m : ℕ} (f : Fin m → Vertex (n + 1) → K)
    (i : Fin (n + 1)) (b : Bool) : face (∑ j, f j) i b = ∑ j, face (f j) i b := by
  funext v
  simp [face, Finset.sum_apply]

/-- Independent corrections at all lower-face maxima. -/
def lowerCorrect {n : ℕ} (f : Vertex (n + 1) → K) : Vertex (n + 1) → K :=
  f + ∑ i, pulse (lowerTop i) (-sign (top n) * residual (face f i false))

/-- Each lower face of the corrected field is exactly its one-site correction. -/
theorem lowerCorrect_face {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    face (lowerCorrect f) i false = correct (face f i false) (top n) := by
  rw [lowerCorrect, face_add, face_sum]
  simp [face_pulse_lowerTop, correct]

/-- All lower-face equations hold after the independent corrections. -/
theorem lowerCorrect_residual {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    residual (face (lowerCorrect f) i false) = 0 := by
  rw [lowerCorrect_face]
  exact correct_residual _ _

/-- The independent corrections leave all prescribed lower layers untouched. -/
theorem lowerCorrect_initial {n : ℕ} (f : Vertex (n + 1) → K)
    (v : Vertex (n + 1)) (hv : Cube.weight v < n) : lowerCorrect f v = f v := by
  have hn : ∀ i : Fin (n + 1), v ≠ lowerTop i := by
    intro i he
    have hw := weight_lowerTop i
    rw [← he] at hw
    omega
  simp [lowerCorrect, Finset.sum_apply, pulse, hn]

/-- The top-vertex correction has no effect on any lower face. -/
theorem correct_top_face {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    face (correct f (top (n + 1))) i false = face f i false := by
  funext v
  apply correct_other
  intro he
  have ha := congrFun he i
  simp [top] at ha

/-- Extend the prescribed lower layers by zero at the remaining sites. -/
def initialExtension {n : ℕ} (a : Cube.InitialData n K) : Vertex (n + 1) → K :=
  fun v ↦ if h : Cube.weight v < n then a ⟨v, h⟩ else 0

/-- The explicit full-cube completion: independent lower corrections, then a top correction. -/
def completion {n : ℕ} (a : Cube.InitialData n K) : Vertex (n + 1) → K :=
  correct (lowerCorrect (initialExtension a)) (top (n + 1))

/-- Completion preserves every prescribed datum, with no admissibility restriction. -/
theorem completion_initial {n : ℕ} (a : Cube.InitialData n K) (v : Cube.InitialVertex n) :
    completion a v.val = a v := by
  have hn : v.val ≠ top (n + 1) := by
    intro he
    have hw := v.property
    rw [he, weight_top] at hw
    omega
  rw [completion, correct_other _ _ _ hn, lowerCorrect_initial _ _ v.property]
  simp [initialExtension, v.property]

/-- Lower equations and zero whole-cube residual imply every upper equation. -/
theorem satisfiesFaces_of_lower {n : ℕ} (p : Fin (n + 1) → Unit)
    (f : Vertex (n + 1) → K) (hr : residual f = 0)
    (hl : ∀ i, residual (face f i false) = 0) :
    Cube.SatisfiesFaces (equation n) p f := by
  intro i b
  change residual (face f i b) = 0
  cases b
  · exact hl i
  · have hs := residual_split f i
    rw [hr, hl i] at hs
    linear_combination hs

/-- The explicit completion satisfies all `2(n+1)` face equations. -/
theorem completion_faces {n : ℕ} (p : Fin (n + 1) → Unit) (a : Cube.InitialData n K) :
    Cube.SatisfiesFaces (equation n) p (completion a) := by
  apply satisfiesFaces_of_lower p _ (correct_residual _ _)
  intro i
  rw [correct_top_face, lowerCorrect_residual]

/-- A vertex other than the top belongs to at least one lower face. -/
theorem exists_false_of_ne_top {n : ℕ} (v : Vertex n) (h : v ≠ top n) :
    ∃ i, v i = false := by
  by_contra hn
  apply h
  funext i
  cases hi : v i
  · exact False.elim (hn ⟨i, hi⟩)
  · rfl

/-- The lower-layer data and all face equations determine the complete field uniquely. -/
theorem eq_of_initial_and_faces {n : ℕ} (p : Fin (n + 1) → Unit)
    (f g : Vertex (n + 1) → K)
    (ha : ∀ v : Cube.InitialVertex n, f v.val = g v.val)
    (hf : Cube.SatisfiesFaces (equation n) p f)
    (hg : Cube.SatisfiesFaces (equation n) p g) : f = g := by
  change ∀ i b, residual (face f i b) = 0 at hf
  change ∀ i b, residual (face g i b) = 0 at hg
  have hl : ∀ i, face f i false = face g i false := by
    intro i
    apply eq_of_residual_eq _ _ (top n) ((hf i false).trans (hg i false).symm)
    intro v hv
    have hw : Cube.weight v < n := by
      have hle := weight_le v
      have hne : Cube.weight v ≠ n := fun h ↦ hv ((weight_eq_dimension v).mp h)
      omega
    exact ha ⟨Fin.insertNth i false v, by simpa [weight_insertNth] using hw⟩
  have ho : ∀ v, v ≠ top (n + 1) → f v = g v := by
    intro v hv
    obtain ⟨i, hi⟩ := exists_false_of_ne_top v hv
    have he : v = Fin.insertNth i false (Fin.removeNth i v) :=
      Fin.eq_insertNth_iff.mpr ⟨hi, rfl⟩
    rw [he]
    exact congrFun (hl i) (Fin.removeNth i v)
  have hrf : residual f = 0 := by
    rw [residual_split f (0 : Fin (n + 1)), hf 0 false, hf 0 true, sub_self]
  have hrg : residual g = 0 := by
    rw [residual_split g (0 : Fin (n + 1)), hg 0 false, hg 0 true, sub_self]
  exact eq_of_residual_eq f g (top (n + 1)) (hrf.trans hrg.symm) ho

/-- Full cube consistency in every dimension, over any commutative ring and for all initial data. -/
theorem consistent (n : ℕ) : Cube.ConsistentOn (equation n (K := K)) (fun _ _ ↦ True) := by
  intro p a _
  refine ⟨completion a, ⟨completion_initial a, completion_faces p a⟩, ?_⟩
  intro f hf
  exact eq_of_initial_and_faces p f (completion a)
    (fun v ↦ (hf.1 v).trans (completion_initial a v).symm) hf.2 (completion_faces p a)

/-- Explicit missing-vertex value, with no denominator or exceptional data. -/
def missingValue {n : ℕ} (v : Vertex n)
    (a : Configuration (SingleSite.InputSite v) K) : K :=
  -sign v * residual (SingleSite.fill a 0)

/-- Inserting the explicit value is the previously proved one-vertex correction. -/
theorem fill_missingValue {n : ℕ} (v : Vertex n)
    (a : Configuration (SingleSite.InputSite v) K) :
    SingleSite.fill a (missingValue v a) = correct (SingleSite.fill a 0) v := by
  funext w
  by_cases hw : w = v
  · subst w
    simp [correct, pulse, missingValue]
  · simp [SingleSite.fill, correct, pulse, hw]

/-- The arbitrary missing-site equation is equivalent to its explicit unique solution. -/
theorem fill_residual_zero_iff {n : ℕ} (v : Vertex n)
    (a : Configuration (SingleSite.InputSite v) K) (y : K) :
    residual (SingleSite.fill a y) = 0 ↔ y = missingValue v a := by
  constructor
  · intro hy
    have he : SingleSite.fill a y = SingleSite.fill a (missingValue v a) := by
      apply eq_of_residual_eq _ _ v
      · rw [hy, fill_missingValue, correct_residual]
      · intro w hw
        simp [SingleSite.fill, hw]
    simpa using congrFun he v
  · rintro rfl
    rw [fill_missingValue, correct_residual]

/-- Arbitrary missing-site unique completion, in the shared completion-problem interface. -/
theorem singleSite_consistent (n : ℕ) (v : Vertex n) :
    (SingleSite.problem (equation n (K := K)) v (fun _ _ ↦ True)).Consistent := by
  intro p a _
  apply (SingleSite.unique_completion_iff _ v _ p a).mpr
  refine ⟨missingValue v a, (fill_residual_zero_iff v a _).mpr rfl, ?_⟩
  intro y hy
  exact (fill_residual_zero_iff v a y).mp hy

/-- A forward first difference in an actual cube direction, leaving the remaining coordinates. -/
def firstDifference {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) : Vertex n → K :=
  face f i true - face f i false

/-- Residuals preserve subtraction of fields. -/
theorem residual_sub {n : ℕ} (f g : Vertex n → K) :
    residual (f - g) = residual f - residual g := by
  simp [residual, mul_sub, Finset.sum_sub_distrib]

/-- Removing one direction by a forward difference negates the cube residual. -/
theorem residual_firstDifference {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    residual (firstDifference f i) = -residual f := by
  rw [firstDifference, residual_sub, residual_split f i]
  ring

/-- Iterated forward differences, eliminating the first remaining direction at each step. -/
def iteratedDifference : (n : ℕ) → (Vertex n → K) → K
  | 0, f => f (fun i ↦ Fin.elim0 i)
  | n + 1, f => iteratedDifference n (firstDifference f 0)

/-- The signed cube sum is the actual iterated forward difference, up to its overall sign. -/
theorem iteratedDifference_eq (n : ℕ) (f : Vertex n → K) :
    iteratedDifference n f = (-1 : K) ^ n * residual f := by
  induction n with
  | zero =>
    simp [iteratedDifference, residual, sign]
    congr 1
  | succ n ih =>
    rw [iteratedDifference, ih, residual_firstDifference, pow_succ]
    ring

/-- The cube equation is precisely the vanishing of its iterated forward difference. -/
theorem equation_iff_iteratedDifference (n : ℕ) (p : Fin n → Unit) (f : Vertex n → K) :
    equation n p f ↔ iteratedDifference n f = 0 := by
  change residual f = 0 ↔ iteratedDifference n f = 0
  rw [iteratedDifference_eq]
  have hs : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← mul_pow]
    simp
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    linear_combination (-1 : K) ^ n * h - residual f * hs

/-- Explicit reduction to the lower-dimensional equation on the forward-difference field. -/
theorem equation_iff_firstDifference {n : ℕ} (f : Vertex (n + 1) → K)
    (i : Fin (n + 1)) (p : Fin (n + 1) → Unit) :
    equation (n + 1) p f ↔ equation n (fun j ↦ p (i.succAbove j)) (firstDifference f i) := by
  change residual f = 0 ↔ residual (firstDifference f i) = 0
  rw [residual_firstDifference, neg_eq_zero]

/-- Extend any lower-dimensional field constantly in a chosen new cube direction. -/
def lift {n : ℕ} (g : Vertex n → K) (i : Fin (n + 1)) : Vertex (n + 1) → K :=
  fun v ↦ g (Fin.removeNth i v)

/-- Every field independent of one coordinate is a solution, illustrating the linear reduction. -/
theorem residual_lift_zero {n : ℕ} (g : Vertex n → K) (i : Fin (n + 1)) :
    residual (lift g i) = 0 := by
  have hl : face (lift g i) i false = g := by
    funext v
    simp [face, lift]
  have hu : face (lift g i) i true = g := by
    funext v
    simp [face, lift]
  rw [residual_split _ i]
  rw [hl, hu, sub_self]

end IntegrableSystems.MixedDifference
