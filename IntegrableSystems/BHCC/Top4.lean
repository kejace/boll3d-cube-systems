module

public import IntegrableSystems.Cube.Basic
public import IntegrableSystems.Classification.CubeTypeDegree
public import Mathlib.Data.Fintype.Pi

/-!
# The forward test for a 16-vertex equation and the Möbius property of the 5-cube top

This is the four-dimensional analogue of `Classification/CubeTypeTop`. A 16-vertex
equation `Q = 0` on the 4-cube, affine in each vertex value, is tested for consistency
on the 5-cube: the 26 values of weight at most three are prescribed, the five values of
weight four are solved from the five lower 4-faces, and the top value is solved from
each of the five upper 4-faces.

This file proves:

* the regular solve at the top vertex and its Möbius dependence on one other value
  (`solve4_spec`, `solve4_mobius`, `path4_mobius`);
* on forward-regular data, agreement of the five computed tops is equivalent to the
  existence of a unique face-satisfying extension, i.e. `Cube.ConsistentOn` for the
  autonomous equation `fun _ f ↦ Q f = 0` (`consistentOn_forwardRegular4`);
* through an upper face `i` with `wᵢ` false the top is a Möbius function of any
  weight-three initial value `w` (`top4_mobius_weight_three`), hence under agreement every
  computed top is (`commonTop4_mobius_weight_three`);
* through such a face the top is a ratio of quadratics in any weight-two initial value
  (`top4_quad_weight_two`).

Scope: these are the forward test and structure lemmas for multiaffine 16-vertex
equations. No equation is shown consistent or inconsistent, no parameter space is
reduced, and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function CubeType

variable {K : Type*} [Field K]

/-! ## Multiaffine 16-vertex equations -/

/-- The all-true vertex of the 4-cube, where the solved value of a face sits. -/
abbrev top4V : Cube.Vertex 4 := fun _ ↦ true

/-- The all-true vertex of the 5-cube. -/
abbrev top5V : Cube.Vertex 5 := fun _ ↦ true

/-- Affine dependence of a 16-vertex function on each vertex value separately. -/
def MultiAffine4 (Q : (Cube.Vertex 4 → K) → K) : Prop :=
  ∀ (f : Cube.Vertex 4 → K) (v : Cube.Vertex 4) (y : K),
    Q (update f v y) = Q (update f v 0) + y * (Q (update f v 1) - Q (update f v 0))

/-- The affine coefficient of the top vertex value. -/
def slope4 (Q : (Cube.Vertex 4 → K) → K) (f : Cube.Vertex 4 → K) : K :=
  Q (update f top4V 1) - Q (update f top4V 0)

/-- The top vertex value solving `Q = 0`; meaningful where the slope is nonzero. -/
def solve4 (Q : (Cube.Vertex 4 → K) → K) (f : Cube.Vertex 4 → K) : K :=
  -Q (update f top4V 0) / slope4 Q f

/-- On the regular domain, `solve4` gives the unique root in the top argument. -/
theorem solve4_spec {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (f : Cube.Vertex 4 → K) (hs : slope4 Q f ≠ 0) (y : K) :
    Q (update f top4V y) = 0 ↔ y = solve4 Q f := by
  rw [hQ f top4V y, solve4, eq_div_iff hs]
  unfold slope4
  constructor <;> intro h <;> linear_combination h

/-- The solved top value is a Möbius function of any other single argument. -/
theorem solve4_mobius {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (f : Cube.Vertex 4 → K) {v : Cube.Vertex 4} (hv : v ≠ top4V) :
    IsMobiusOn (fun s ↦ solve4 Q (update f v s)) {s | slope4 Q (update f v s) ≠ 0} := by
  have hcomm (s y : K) : update (update f v s) top4V y = update (update f top4V y) v s :=
    update_comm hv s y f
  set B0 := Q (update (update f top4V 0) v 0)
  set B1 := Q (update (update f top4V 0) v 1) - B0
  set A0 := Q (update (update f top4V 1) v 0) - B0
  set A1 := Q (update (update f top4V 1) v 1) - Q (update (update f top4V 1) v 0) - B1
  have hB (s : K) : Q (update (update f v s) top4V 0) = B0 + s * B1 := by
    rw [hcomm, hQ (update f top4V 0) v s]
  have hA (s : K) : slope4 Q (update f v s) = A0 + s * A1 := by
    unfold slope4
    rw [hcomm, hcomm, hQ (update f top4V 1) v s, hQ (update f top4V 0) v s]
    ring
  refine ⟨-B1, -B0, A1, A0, fun s hs ↦ ?_⟩
  have hs' : A0 + s * A1 ≠ 0 := by rw [← hA]; exact hs
  have hden : A1 * s + A0 = A0 + s * A1 := by ring
  refine ⟨by rw [hden]; exact hs', ?_⟩
  simp only [solve4]
  rw [hB, hA, hden]
  field_simp
  ring

/-- One step of a path: a face whose only varying entry is a Möbius intermediate value
gives a Möbius solved top value. -/
theorem path4_mobius {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (F : Cube.Vertex 4 → K) {v : Cube.Vertex 4} (hv : v ≠ top4V) {y : K → K} {D : Set K}
    (hy : IsMobiusOn y D) :
    IsMobiusOn (fun s ↦ solve4 Q (update F v (y s)))
      {s | s ∈ D ∧ slope4 Q (update F v (y s)) ≠ 0} :=
  (solve4_mobius hQ F hv).comp hy

/-! ## Finite facts about `Cube.Vertex 4`, `Cube.Vertex 5` and `Fin 5` -/

/-- The least false coordinate of a vertex of the 5-cube (`4` if there is none); on
weight-four vertices it is the unique false coordinate. -/
def missCoord (x : Cube.Vertex 5) : Fin 5 :=
  if x 0 = false then 0 else if x 1 = false then 1 else if x 2 = false then 2
  else if x 3 = false then 3 else 4

theorem weight_insertNth_false_top (j : Fin 5) :
    Cube.weight (Fin.insertNth j false top4V) = 4 := by
  revert j; decide

theorem missCoord_insertNth_false_top (j : Fin 5) :
    missCoord (Fin.insertNth j false top4V) = j := by
  revert j; decide

/-- A weight-four vertex is the lower top of the face orthogonal to its missing coordinate. -/
theorem eq_insertNth_missCoord (x : Cube.Vertex 5) (hx : Cube.weight x = 4) :
    x = Fin.insertNth (missCoord x) false top4V := by
  revert x; decide

/-- Inserting a coordinate gives the all-true vertex only from the all-true vertex. -/
theorem insertNth_eq_top5_iff (i : Fin 5) (b : Bool) (v : Cube.Vertex 4) :
    Fin.insertNth i b v = top5V ↔ b = true ∧ v = top4V := by
  revert i b v; decide

theorem weight_top5 : Cube.weight top5V = 5 := by decide

/-- A non-top vertex of a lower face has weight at most three. -/
theorem lower4_of_ne_top (j : Fin 5) {v : Cube.Vertex 4} (hv : v ≠ top4V) :
    Cube.weight (Fin.insertNth j false v) < 4 := by
  revert j v; decide

/-- The three layers of the 5-cube: initial, weight four, and the all-true vertex. -/
theorem weight_cases (x : Cube.Vertex 5) :
    Cube.weight x < 4 ∨ Cube.weight x = 4 ∨ x = top5V := by
  revert x; decide

/-- The coordinates where a weight-three vertex is false are exactly two. -/
theorem eq_true_of_weight_three (w : Cube.Vertex 5) (hw : Cube.weight w = 3) {i k j : Fin 5}
    (hi : w i = false) (hk : w k = false) (hki : k ≠ i) (hji : j ≠ i) (hjk : j ≠ k) :
    w j = true := by
  revert w i k j; decide

/-- A weight-three vertex has a second false coordinate. -/
theorem exists_false_of_weight_three (w : Cube.Vertex 5) (hw : Cube.weight w = 3) {i : Fin 5}
    (hi : w i = false) : ∃ k, k ≠ i ∧ w k = false := by
  revert w i; decide

/-- A vertex of weight at most three has a false coordinate. -/
theorem exists_false_of_weight_lt (w : Cube.Vertex 5) (hw : Cube.weight w < 4) :
    ∃ i, w i = false := by
  revert w; decide

/-- The missing coordinate of a weight-four vertex is false there. -/
theorem missCoord_false (x : Cube.Vertex 5) (hx : Cube.weight x = 4) : x (missCoord x) = false := by
  revert x; decide

/-! ## The forward test on the 5-cube -/

/-- Initial data extended by `0` to all of the 5-cube. -/
def ext0 (a : Cube.InitialData 4 K) (x : Cube.Vertex 5) : K :=
  if h : Cube.weight x < 4 then a ⟨x, h⟩ else 0

/-- The lower face orthogonal to direction `j`; its top entry is a placeholder `0`. -/
def lower4 (a : Cube.InitialData 4 K) (j : Fin 5) : Cube.Vertex 4 → K :=
  fun v ↦ ext0 a (Fin.insertNth j false v)

/-- The weight-four value solved from the lower face `j`. -/
def lowerVal4 (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) (j : Fin 5) : K :=
  solve4 Q (lower4 a j)

/-- Initial data together with the five solved weight-four values; `0` at the all-true
vertex. -/
def ext1 (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) (x : Cube.Vertex 5) : K :=
  if h : Cube.weight x < 4 then a ⟨x, h⟩
  else if Cube.weight x = 4 then lowerVal4 Q a (missCoord x) else 0

/-- The upper face orthogonal to direction `i`; its top entry is a placeholder `0`. -/
def upper4 (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) (i : Fin 5) :
    Cube.Vertex 4 → K :=
  fun v ↦ ext1 Q a (Fin.insertNth i true v)

/-- The top value computed from the upper face `i`. -/
def top4 (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) (i : Fin 5) : K :=
  solve4 Q (upper4 Q a i)

/-- All ten face solves of the forward test are regular. -/
def ForwardRegular4 (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) : Prop :=
  (∀ j, slope4 Q (lower4 a j) ≠ 0) ∧ ∀ i, slope4 Q (upper4 Q a i) ≠ 0

/-- The five computed tops agree. -/
def Agree4 (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) : Prop :=
  ∀ i, top4 Q a i = top4 Q a 0

/-- The candidate completion: `ext1` with the common top at the all-true vertex. -/
def fill4 (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) : Cube.Vertex 5 → K :=
  update (ext1 Q a) top5V (top4 Q a 0)

theorem ext1_of_lt (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    (x : Cube.InitialVertex 4) : ext1 Q a x.val = a x := by
  simp [ext1, x.2]

theorem ext1_lowerTop (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) (j : Fin 5) :
    ext1 Q a (Fin.insertNth j false top4V) = lowerVal4 Q a j := by
  simp [ext1, weight_insertNth_false_top, missCoord_insertNth_false_top]

theorem ext1_top5 (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K) :
    ext1 Q a top5V = 0 := by
  simp [ext1, weight_top5]

/-- The lower face of any extension of `a`, with the extension's value at its top. -/
theorem lowerFace_eq {f : Cube.Vertex 5 → K} {a : Cube.InitialData 4 K}
    (hf : ∀ v : Cube.InitialVertex 4, f v.val = a v) (j : Fin 5) :
    (fun v ↦ f (Fin.insertNth j false v)) =
      update (lower4 a j) top4V (f (Fin.insertNth j false top4V)) := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp
  · rw [update_of_ne hv]
    have h := lower4_of_ne_top j hv
    simp only [lower4, ext0, h, dite_true]
    exact hf ⟨_, h⟩

/-- The upper face of a function agreeing with `ext1` off the all-true vertex. -/
theorem upperFace_eq {f : Cube.Vertex 5 → K} {Q : (Cube.Vertex 4 → K) → K}
    {a : Cube.InitialData 4 K} (hf : ∀ x, x ≠ top5V → f x = ext1 Q a x) (i : Fin 5) :
    (fun v ↦ f (Fin.insertNth i true v)) = update (upper4 Q a i) top4V (f top5V) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp only [update_self]
    congr 1
    exact (insertNth_eq_top5_iff i true top4V).2 ⟨rfl, rfl⟩
  · rw [update_of_ne hv]
    exact hf _ (fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2)

theorem fill4_extends (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    (v : Cube.InitialVertex 4) : fill4 Q a v.val = a v := by
  have hne : v.val ≠ top5V := by
    intro h; have := v.2; rw [h, weight_top5] at this; omega
  rw [fill4, update_of_ne hne, ext1_of_lt]

/-- **Forward test, existence.** On forward-regular agreeing data the candidate completion
extends `a` and satisfies all ten faces. -/
theorem satisfiesFaces_of_agree4 {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {a : Cube.InitialData 4 K} (hreg : ForwardRegular4 Q a) (hagree : Agree4 Q a)
    (p : Fin 5 → Unit) :
    (∀ v : Cube.InitialVertex 4, fill4 Q a v.val = a v) ∧
      Cube.SatisfiesFaces (fun _ f ↦ Q f = 0 : Cube.Equation 4 Unit K) p (fill4 Q a) := by
  refine ⟨fill4_extends Q a, fun i b ↦ ?_⟩
  cases b
  · show Q (fun v ↦ fill4 Q a (Fin.insertNth i false v)) = 0
    rw [lowerFace_eq (fill4_extends Q a) i]
    have hne : Fin.insertNth i false top4V ≠ top5V := fun h ↦
      Bool.false_ne_true ((insertNth_eq_top5_iff i false top4V).1 h).1
    rw [fill4, update_of_ne hne, ext1_lowerTop]
    exact (solve4_spec hQ _ (hreg.1 i) _).2 rfl
  · show Q (fun v ↦ fill4 Q a (Fin.insertNth i true v)) = 0
    have hoff : ∀ x, x ≠ top5V → fill4 Q a x = ext1 Q a x := fun x hx ↦ update_of_ne hx _ _
    rw [upperFace_eq hoff i, fill4, update_self, ← hagree i]
    exact (solve4_spec hQ _ (hreg.2 i) _).2 rfl

/-- **Forward test, uniqueness.** On forward-regular data any face-satisfying extension of
`a` forces agreement of the five tops and equals the candidate completion. -/
theorem agree4_of_satisfiesFaces {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {a : Cube.InitialData 4 K} (hreg : ForwardRegular4 Q a) {p : Fin 5 → Unit}
    {f : Cube.Vertex 5 → K} (hext : ∀ v : Cube.InitialVertex 4, f v.val = a v)
    (hf : Cube.SatisfiesFaces (fun _ f ↦ Q f = 0 : Cube.Equation 4 Unit K) p f) :
    Agree4 Q a ∧ f = fill4 Q a := by
  have hlow (j : Fin 5) : f (Fin.insertNth j false top4V) = lowerVal4 Q a j := by
    have h : Q (fun v ↦ f (Fin.insertNth j false v)) = 0 := hf j false
    rw [lowerFace_eq hext j] at h
    exact (solve4_spec hQ _ (hreg.1 j) _).1 h
  have hoff : ∀ x, x ≠ top5V → f x = ext1 Q a x := by
    intro x hx
    rcases weight_cases x with h3 | h4 | h5
    · rw [hext ⟨x, h3⟩, ext1_of_lt Q a ⟨x, h3⟩]
    · rw [eq_insertNth_missCoord x h4, hlow, ext1_lowerTop]
    · exact absurd h5 hx
  have htop (i : Fin 5) : f top5V = top4 Q a i := by
    have h : Q (fun v ↦ f (Fin.insertNth i true v)) = 0 := hf i true
    rw [upperFace_eq hoff i] at h
    exact (solve4_spec hQ _ (hreg.2 i) _).1 h
  refine ⟨fun i ↦ (htop i).symm.trans (htop 0), ?_⟩
  funext x
  by_cases hx : x = top5V
  · subst hx; rw [fill4, update_self, htop 0]
  · rw [fill4, update_of_ne hx, hoff x hx]

/-- **Forward test equals consistency on the regular data.** The autonomous equation
`Q = 0` is `Cube.ConsistentOn` the forward-regular agreeing initial data. -/
theorem consistentOn_forwardRegular4 {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q) :
    Cube.ConsistentOn (fun _ f ↦ Q f = 0 : Cube.Equation 4 Unit K)
      (fun _ a ↦ ForwardRegular4 Q a ∧ Agree4 Q a) := by
  rintro p a ⟨hreg, hagree⟩
  refine ⟨fill4 Q a, satisfiesFaces_of_agree4 hQ hreg hagree p, ?_⟩
  rintro f ⟨hext, hf⟩
  exact (agree4_of_satisfiesFaces hQ hreg hext hf).2

/-! ## Weight-three initial values -/

/-- Removing a coordinate of an initial vertex never gives the all-true vertex. -/
theorem removeNth_ne_top (w : Cube.InitialVertex 4) (j : Fin 5) (hw : w.val j = false) :
    Fin.removeNth j w.val ≠ top4V := by
  intro h
  have hx : w.val = Fin.insertNth j false top4V := by
    rw [← h, ← hw, Fin.insertNth_self_removeNth]
  have := w.2
  rw [hx, weight_insertNth_false_top] at this
  omega

/-- Updating an initial value with `wⱼ` true leaves the lower face `j` unchanged. -/
theorem lower4_update_of_true (a : Cube.InitialData 4 K) (w : Cube.InitialVertex 4) (s : K)
    {j : Fin 5} (hw : w.val j = true) : lower4 (update a w s) j = lower4 a j := by
  funext v
  simp only [lower4, ext0]
  split_ifs with h
  · refine update_of_ne (fun he ↦ ?_) _ _
    have := congrArg (fun x : Cube.InitialVertex 4 ↦ x.val j) he
    simp [hw] at this
  · rfl

/-- Updating an initial value with `wⱼ` false updates one non-top entry of the lower face
`j`. -/
theorem lower4_update_of_false (a : Cube.InitialData 4 K) (w : Cube.InitialVertex 4) (s : K)
    {j : Fin 5} (hw : w.val j = false) :
    lower4 (update a w s) j = update (lower4 a j) (Fin.removeNth j w.val) s := by
  funext v
  by_cases hv : v = Fin.removeNth j w.val
  · subst hv
    have hx : Fin.insertNth j false (Fin.removeNth j w.val) = w.val := by
      rw [← hw, Fin.insertNth_self_removeNth]
    simp only [lower4, ext0, update_self, hx, w.2, dite_true]
  · rw [update_of_ne hv]
    simp only [lower4, ext0]
    split_ifs with h
    · refine update_of_ne (fun he ↦ hv ?_) _ _
      have := congrArg Subtype.val he
      simp only at this
      rw [← this, Fin.removeNth_insertNth]
    · rfl

/-- The upper-face position of the lower top `insertNth k false ⊤`. -/
def upperPos (i k : Fin 5) : Cube.Vertex 4 :=
  Fin.removeNth i (Fin.insertNth k false top4V : Cube.Vertex 5)

theorem insertNth_upperPos {i k : Fin 5} (hki : k ≠ i) :
    (Fin.insertNth i true (upperPos i k) : Cube.Vertex 5) = Fin.insertNth k false top4V := by
  have : (Fin.insertNth k false top4V : Cube.Vertex 5) i = true := by
    revert i k; decide
  rw [upperPos, ← this, Fin.insertNth_self_removeNth]

theorem upperPos_ne_top {i k : Fin 5} (hki : k ≠ i) : upperPos i k ≠ top4V := by
  intro h
  have := insertNth_upperPos hki
  rw [h] at this
  have h' := (insertNth_eq_top5_iff k false top4V).1
    (this.symm.trans ((insertNth_eq_top5_iff i true top4V).2 ⟨rfl, rfl⟩))
  exact Bool.false_ne_true h'.1

/-- Updating a weight-three value `w` with false coordinates `i, k` changes the upper face
`i` in exactly one non-top entry, the solved lower value of face `k`. -/
theorem upper4_update_weight_three (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    (w : Cube.InitialVertex 4) (s : K) (hw3 : Cube.weight w.val = 3) {i k : Fin 5}
    (hi : w.val i = false) (hk : w.val k = false) (hki : k ≠ i) :
    upper4 Q (update a w s) i =
      update (upper4 Q a i) (upperPos i k) (lowerVal4 Q (update a w s) k) := by
  funext v
  by_cases hv : v = upperPos i k
  · subst hv
    simp only [upper4, update_self]
    rw [insertNth_upperPos hki, ext1_lowerTop]
  · rw [update_of_ne hv]
    simp only [upper4]
    set x : Cube.Vertex 5 := Fin.insertNth i true v with hxdef
    have hxi : x i = true := by simp [x]
    rcases weight_cases x with h3 | h4 | h5
    · rw [ext1_of_lt Q _ ⟨x, h3⟩, ext1_of_lt Q _ ⟨x, h3⟩]
      refine update_of_ne (fun he ↦ ?_) _ _
      have := congrArg (fun y : Cube.InitialVertex 4 ↦ y.val i) he
      simp [hxi, hi] at this
    · have hm : missCoord x ≠ k := by
        intro hmk
        apply hv
        have hx := eq_insertNth_missCoord x h4
        rw [hmk] at hx
        rw [upperPos, ← hx, hxdef, Fin.removeNth_insertNth]
      have hmi : missCoord x ≠ i := by
        intro hmi
        have := missCoord_false x h4
        rw [hmi, hxi] at this
        exact Bool.noConfusion this
      have hwt : w.val (missCoord x) = true := eq_true_of_weight_three w.val hw3 hi hk hki hmi hm
      simp only [ext1, h4, lt_irrefl, dite_false, ite_true, lowerVal4,
        lower4_update_of_true a w s hwt]
    · rw [h5, ext1_top5, ext1_top5]

/-- **The top is Möbius in a weight-three value.** Through an upper face `i` with `wᵢ`
false, the computed top is a Möbius function of the initial value at `w` on the
forward-regular set. -/
theorem top4_mobius_weight_three {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (a : Cube.InitialData 4 K) (w : Cube.InitialVertex 4) (hw3 : Cube.weight w.val = 3)
    {i : Fin 5} (hi : w.val i = false) :
    IsMobiusOn (fun s ↦ top4 Q (update a w s) i) {s | ForwardRegular4 Q (update a w s)} := by
  obtain ⟨k, hki, hk⟩ := exists_false_of_weight_three w.val hw3 hi
  have hy := solve4_mobius hQ (lower4 a k) (removeNth_ne_top w k hk)
  have hp := path4_mobius hQ (upper4 Q a i) (upperPos_ne_top hki) hy
  refine (hp.mono ?_).congr ?_
  · rintro s ⟨hlow, hup⟩
    refine ⟨?_, ?_⟩
    · have := hlow k
      rwa [lower4_update_of_false a w s hk] at this
    · have := hup i
      rwa [upper4_update_weight_three Q a w s hw3 hi hk hki, lowerVal4,
        lower4_update_of_false a w s hk] at this
  · intro s _
    simp only [top4]
    rw [upper4_update_weight_three Q a w s hw3 hi hk hki, lowerVal4,
      lower4_update_of_false a w s hk]

/-- **Common top under agreement.** If the tops agree for every value of a weight-three
initial vertex in `D`, every computed top is Möbius in that value on the forward-regular
part of `D`. -/
theorem commonTop4_mobius_weight_three {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (a : Cube.InitialData 4 K) (w : Cube.InitialVertex 4) (hw3 : Cube.weight w.val = 3)
    {D : Set K} (hagree : ∀ s ∈ D, Agree4 Q (update a w s)) (i : Fin 5) :
    IsMobiusOn (fun s ↦ top4 Q (update a w s) i)
      {s | s ∈ D ∧ ForwardRegular4 Q (update a w s)} := by
  obtain ⟨i', hi'⟩ := exists_false_of_weight_lt w.val (by omega)
  refine ((top4_mobius_weight_three hQ a w hw3 hi').mono
    (E := {s | s ∈ D ∧ ForwardRegular4 Q (update a w s)}) fun s hs ↦ hs.2).congr ?_
  intro s hs
  rw [hagree s hs.1 i, hagree s hs.1 i']

/-! ## Weight-two initial values -/

/-- Bi-affine expansion of a multiaffine 16-vertex function in two distinct arguments. -/
theorem multiAffine4_two {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (f : Cube.Vertex 4 → K) {j k : Cube.Vertex 4} (hjk : j ≠ k) (a b : K) :
    Q (update (update f j a) k b) =
      Q (update (update f j 0) k 0) +
        a * (Q (update (update f j 1) k 0) - Q (update (update f j 0) k 0)) +
        b * (Q (update (update f j 0) k 1) - Q (update (update f j 0) k 0)) +
        a * b * (Q (update (update f j 1) k 1) - Q (update (update f j 1) k 0) -
          Q (update (update f j 0) k 1) + Q (update (update f j 0) k 0)) := by
  have hc (u w : K) : update (update f j u) k w = update (update f k w) j u :=
    update_comm hjk u w f
  have e (w : K) : Q (update (update f j a) k w) =
      Q (update (update f j 0) k w) +
        a * (Q (update (update f j 1) k w) - Q (update (update f j 0) k w)) := by
    rw [hc, hc, hc, hQ (update f k w) j a]
  rw [hQ (update f j a) k b, e 0, e 1]
  ring

/-- Solving a face whose two non-top entries are Möbius functions of `s` gives a ratio of
quadratics in `s` (the 16-vertex form of `CubeType.solve_two_mobius`). -/
theorem solve4_two_mobius {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (U : Cube.Vertex 4 → K) {j k : Cube.Vertex 4} (hjk : j ≠ k) (hj : j ≠ top4V)
    (hk : k ≠ top4V) {y₁ y₂ : K → K} {D : Set K}
    (h₁ : IsMobiusOn y₁ D) (h₂ : IsMobiusOn y₂ D) :
    IsQuadRatOn (fun s ↦ solve4 Q (update (update U j (y₁ s)) k (y₂ s)))
      {s | s ∈ D ∧ slope4 Q (update (update U j (y₁ s)) k (y₂ s)) ≠ 0} := by
  obtain ⟨a₁, b₁, c₁, d₁, hy₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂, hy₂⟩ := h₂
  have hc (t u w : K) : update (update (update U j u) k w) top4V t =
      update (update (update U top4V t) j u) k w := by
    rw [update_comm hk, update_comm hj]
  set f₀ := update U top4V (0 : K)
  set f₁ := update U top4V (1 : K)
  let A (f : Cube.Vertex 4 → K) := Q (update (update f j 0) k 0)
  let B (f : Cube.Vertex 4 → K) :=
    Q (update (update f j 1) k 0) - Q (update (update f j 0) k 0)
  let C (f : Cube.Vertex 4 → K) :=
    Q (update (update f j 0) k 1) - Q (update (update f j 0) k 0)
  let E (f : Cube.Vertex 4 → K) :=
    Q (update (update f j 1) k 1) - Q (update (update f j 1) k 0) -
      Q (update (update f j 0) k 1) + Q (update (update f j 0) k 0)
  have expand (f : Cube.Vertex 4 → K) (u w : K) :
      Q (update (update f j u) k w) = A f + u * B f + w * C f + u * w * E f :=
    multiAffine4_two hQ f hjk u w
  refine ⟨-(A f₀ * d₁ * d₂ + B f₀ * b₁ * d₂ + C f₀ * d₁ * b₂ + E f₀ * b₁ * b₂),
    -(A f₀ * (c₁ * d₂ + d₁ * c₂) + B f₀ * (a₁ * d₂ + b₁ * c₂) + C f₀ * (c₁ * b₂ + d₁ * a₂) +
      E f₀ * (a₁ * b₂ + b₁ * a₂)),
    -(A f₀ * c₁ * c₂ + B f₀ * a₁ * c₂ + C f₀ * c₁ * a₂ + E f₀ * a₁ * a₂),
    (A f₁ - A f₀) * d₁ * d₂ + (B f₁ - B f₀) * b₁ * d₂ + (C f₁ - C f₀) * d₁ * b₂ +
      (E f₁ - E f₀) * b₁ * b₂,
    (A f₁ - A f₀) * (c₁ * d₂ + d₁ * c₂) + (B f₁ - B f₀) * (a₁ * d₂ + b₁ * c₂) +
      (C f₁ - C f₀) * (c₁ * b₂ + d₁ * a₂) + (E f₁ - E f₀) * (a₁ * b₂ + b₁ * a₂),
    (A f₁ - A f₀) * c₁ * c₂ + (B f₁ - B f₀) * a₁ * c₂ + (C f₁ - C f₀) * c₁ * a₂ +
      (E f₁ - E f₀) * a₁ * a₂, ?_⟩
  rintro s ⟨hsD, hs⟩
  obtain ⟨e₁, hy₁s⟩ := hy₁ s hsD
  obtain ⟨e₂, hy₂s⟩ := hy₂ s hsD
  have hslope : slope4 Q (update (update U j (y₁ s)) k (y₂ s)) =
      (A f₁ - A f₀) + y₁ s * (B f₁ - B f₀) + y₂ s * (C f₁ - C f₀) +
        y₁ s * y₂ s * (E f₁ - E f₀) := by
    simp only [slope4, hc, expand]
    ring
  have hconst : Q (update (update (update U j (y₁ s)) k (y₂ s)) top4V 0) =
      A f₀ + y₁ s * B f₀ + y₂ s * C f₀ + y₁ s * y₂ s * E f₀ := by
    rw [hc, expand]
  have he : (c₁ * s + d₁) * (c₂ * s + d₂) ≠ 0 := mul_ne_zero e₁ e₂
  have hden := biaffine_clear (A f₁ - A f₀) (B f₁ - B f₀) (C f₁ - C f₀) (E f₁ - E f₀)
    a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s e₁ e₂
  have hnum := biaffine_clear (A f₀) (B f₀) (C f₀) (E f₀) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s e₁ e₂
  have hden' : slope4 Q (update (update U j (y₁ s)) k (y₂ s)) *
      ((c₁ * s + d₁) * (c₂ * s + d₂)) =
      (A f₁ - A f₀) * d₁ * d₂ + (B f₁ - B f₀) * b₁ * d₂ + (C f₁ - C f₀) * d₁ * b₂ +
        (E f₁ - E f₀) * b₁ * b₂ +
      ((A f₁ - A f₀) * (c₁ * d₂ + d₁ * c₂) + (B f₁ - B f₀) * (a₁ * d₂ + b₁ * c₂) +
        (C f₁ - C f₀) * (c₁ * b₂ + d₁ * a₂) + (E f₁ - E f₀) * (a₁ * b₂ + b₁ * a₂)) * s +
      ((A f₁ - A f₀) * c₁ * c₂ + (B f₁ - B f₀) * a₁ * c₂ + (C f₁ - C f₀) * c₁ * a₂ +
        (E f₁ - E f₀) * a₁ * a₂) * s ^ 2 := by
    rw [hslope, hy₁s, hy₂s]
    convert hden using 2
  have hnum' : -Q (update (update (update U j (y₁ s)) k (y₂ s)) top4V 0) *
      ((c₁ * s + d₁) * (c₂ * s + d₂)) =
      -(A f₀ * d₁ * d₂ + B f₀ * b₁ * d₂ + C f₀ * d₁ * b₂ + E f₀ * b₁ * b₂) +
      -(A f₀ * (c₁ * d₂ + d₁ * c₂) + B f₀ * (a₁ * d₂ + b₁ * c₂) + C f₀ * (c₁ * b₂ + d₁ * a₂) +
        E f₀ * (a₁ * b₂ + b₁ * a₂)) * s +
      -(A f₀ * c₁ * c₂ + B f₀ * a₁ * c₂ + C f₀ * c₁ * a₂ + E f₀ * a₁ * a₂) * s ^ 2 := by
    rw [hconst, hy₁s, hy₂s, neg_mul]
    linear_combination (-1 : K) * hnum
  refine ⟨by rw [← hden']; exact mul_ne_zero hs he, ?_⟩
  simp only [solve4]
  rw [← hden', ← hnum', mul_div_mul_right _ _ he]

/-- A weight-two vertex with `wᵢ` false has two further false coordinates. -/
theorem exists_two_false_of_weight_two (w : Cube.Vertex 5) (hw : Cube.weight w = 2) {i : Fin 5}
    (hi : w i = false) :
    ∃ k₁ k₂, k₁ ≠ i ∧ k₂ ≠ i ∧ k₁ ≠ k₂ ∧ w k₁ = false ∧ w k₂ = false := by
  revert w i; decide

/-- The coordinates where a weight-two vertex is false are exactly three. -/
theorem eq_true_of_weight_two (w : Cube.Vertex 5) (hw : Cube.weight w = 2) {i k₁ k₂ j : Fin 5}
    (hi : w i = false) (h₁ : w k₁ = false) (h₂ : w k₂ = false) (h₁i : k₁ ≠ i) (h₂i : k₂ ≠ i)
    (h₁₂ : k₁ ≠ k₂) (hji : j ≠ i) (hj₁ : j ≠ k₁) (hj₂ : j ≠ k₂) : w j = true := by
  revert w i k₁ k₂ j; decide

theorem upperPos_injective {i k₁ k₂ : Fin 5} (h₁i : k₁ ≠ i) (h₂i : k₂ ≠ i) (h₁₂ : k₁ ≠ k₂) :
    upperPos i k₁ ≠ upperPos i k₂ := by
  intro h
  have := (insertNth_upperPos h₁i).symm.trans ((congrArg _ h).trans (insertNth_upperPos h₂i))
  have h' := congrArg (missCoord) this
  rw [missCoord_insertNth_false_top, missCoord_insertNth_false_top] at h'
  exact h₁₂ h'

/-- Updating a weight-two value `w` with false coordinates `i, k₁, k₂` changes the upper
face `i` in exactly two non-top entries, the solved lower values of faces `k₁, k₂`. -/
theorem upper4_update_weight_two (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    (w : Cube.InitialVertex 4) (s : K) (hw2 : Cube.weight w.val = 2) {i k₁ k₂ : Fin 5}
    (hi : w.val i = false) (h₁ : w.val k₁ = false) (h₂ : w.val k₂ = false) (h₁i : k₁ ≠ i)
    (h₂i : k₂ ≠ i) (h₁₂ : k₁ ≠ k₂) :
    upper4 Q (update a w s) i =
      update (update (upper4 Q a i) (upperPos i k₁) (lowerVal4 Q (update a w s) k₁))
        (upperPos i k₂) (lowerVal4 Q (update a w s) k₂) := by
  funext v
  by_cases hv₂ : v = upperPos i k₂
  · subst hv₂
    simp only [upper4, update_self]
    rw [insertNth_upperPos h₂i, ext1_lowerTop]
  by_cases hv₁ : v = upperPos i k₁
  · subst hv₁
    rw [update_of_ne hv₂, update_self]
    simp only [upper4]
    rw [insertNth_upperPos h₁i, ext1_lowerTop]
  rw [update_of_ne hv₂, update_of_ne hv₁]
  simp only [upper4]
  set x : Cube.Vertex 5 := Fin.insertNth i true v with hxdef
  have hxi : x i = true := by simp [x]
  rcases weight_cases x with h3 | h4 | h5
  · rw [ext1_of_lt Q _ ⟨x, h3⟩, ext1_of_lt Q _ ⟨x, h3⟩]
    refine update_of_ne (fun he ↦ ?_) _ _
    have := congrArg (fun y : Cube.InitialVertex 4 ↦ y.val i) he
    simp [hxi, hi] at this
  · have hm (k : Fin 5) (hv : v ≠ upperPos i k) : missCoord x ≠ k := by
      intro hmk
      apply hv
      have hx := eq_insertNth_missCoord x h4
      rw [hmk] at hx
      rw [upperPos, ← hx, hxdef, Fin.removeNth_insertNth]
    have hmi : missCoord x ≠ i := by
      intro hmi
      have := missCoord_false x h4
      rw [hmi, hxi] at this
      exact Bool.noConfusion this
    have hwt : w.val (missCoord x) = true :=
      eq_true_of_weight_two w.val hw2 hi h₁ h₂ h₁i h₂i h₁₂ hmi (hm k₁ hv₁) (hm k₂ hv₂)
    simp only [ext1, h4, lt_irrefl, dite_false, ite_true, lowerVal4,
      lower4_update_of_true a w s hwt]
  · rw [h5, ext1_top5, ext1_top5]

/-- **Degree at most two in a weight-two value.** Through an upper face `i` with `wᵢ`
false, the computed top is a ratio of quadratics in the initial value at `w` on the
forward-regular set. -/
theorem top4_quad_weight_two {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (a : Cube.InitialData 4 K) (w : Cube.InitialVertex 4) (hw2 : Cube.weight w.val = 2)
    {i : Fin 5} (hi : w.val i = false) :
    IsQuadRatOn (fun s ↦ top4 Q (update a w s) i) {s | ForwardRegular4 Q (update a w s)} := by
  obtain ⟨k₁, k₂, h₁i, h₂i, h₁₂, h₁, h₂⟩ := exists_two_false_of_weight_two w.val hw2 hi
  set D : Set K := {s | slope4 Q (update (lower4 a k₁) (Fin.removeNth k₁ w.val) s) ≠ 0 ∧
    slope4 Q (update (lower4 a k₂) (Fin.removeNth k₂ w.val) s) ≠ 0}
  have hy₁ := (solve4_mobius hQ (lower4 a k₁) (removeNth_ne_top w k₁ h₁)).mono
    (show D ⊆ _ from fun s hs ↦ hs.1)
  have hy₂ := (solve4_mobius hQ (lower4 a k₂) (removeNth_ne_top w k₂ h₂)).mono
    (show D ⊆ _ from fun s hs ↦ hs.2)
  have hq := solve4_two_mobius hQ (upper4 Q a i) (upperPos_injective h₁i h₂i h₁₂)
    (upperPos_ne_top h₁i) (upperPos_ne_top h₂i) hy₁ hy₂
  have hup (s : K) : upper4 Q (update a w s) i =
      update (update (upper4 Q a i) (upperPos i k₁)
          (solve4 Q (update (lower4 a k₁) (Fin.removeNth k₁ w.val) s)))
        (upperPos i k₂) (solve4 Q (update (lower4 a k₂) (Fin.removeNth k₂ w.val) s)) := by
    rw [upper4_update_weight_two Q a w s hw2 hi h₁ h₂ h₁i h₂i h₁₂, lowerVal4, lowerVal4,
      lower4_update_of_false a w s h₁, lower4_update_of_false a w s h₂]
  obtain ⟨p₀, p₁, p₂, q₀, q₁, q₂, hF⟩ := hq
  refine ⟨p₀, p₁, p₂, q₀, q₁, q₂, fun s hs ↦ ?_⟩
  have hs' : s ∈ {s | s ∈ D ∧ slope4 Q (update (update (upper4 Q a i) (upperPos i k₁)
      (solve4 Q (update (lower4 a k₁) (Fin.removeNth k₁ w.val) s)))
        (upperPos i k₂) (solve4 Q (update (lower4 a k₂) (Fin.removeNth k₂ w.val) s))) ≠ 0} := by
    obtain ⟨hlow, hupr⟩ := hs
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := hlow k₁; rwa [lower4_update_of_false a w s h₁] at this
    · have := hlow k₂; rwa [lower4_update_of_false a w s h₂] at this
    · have := hupr i; rwa [hup s] at this
  refine ⟨(hF s hs').1, ?_⟩
  simp only [top4]
  rw [hup s]
  exact (hF s hs').2

end IntegrableSystems.BHCC
