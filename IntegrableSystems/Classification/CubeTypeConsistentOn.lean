module

public import IntegrableSystems.Cube.TripleCompletion
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport

/-!
# Generic agreement and unique completion on the four-cube

For an eight-argument function `Q` over a field, `cubeEquation Q` is the parameter-free cube
equation `Q = 0` of the library's general cube API (`Cube.Triple.equation`). This file relates
the forward four-cube test of `CubeTypeTop` (`Initial`, `EightSlopeRegular`, `Agree`) to
`Cube.ConsistentOn`.

* `existsUnique_completion_iff_agree`: for multi-affine `Q` and an eight-slope regular datum,
  unique completion on the four-cube is equivalent to agreement of the four tops.
* `consistentOn_good`: consistency on the regular agreeing data (any field).
* `agree_of_genericAgree`, `consistentOn_regular_of_genericAgree`,
  `exists_regular_of_genericAgree` and `genericAgree_iff_consistentOn_regular`: over an infinite
  field, generic agreement is equivalent to a nonempty eight-slope regular domain on which the
  cube equation is consistent.

Scope: the forward test only (the last vertex of each face is solved for). Nothing here is
about unique solvability at an arbitrary missing vertex, the essential-dimension clause, the
five-cube, O2, or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — four-cube completion of a cube-type equation -/

section CubeEquation

variable {K : Type*} [Field K]

/-- The eight-place relation `Q (a, …, h) = 0` in weight order. Project-local: bridges
eight-argument functions to `Cube.Triple.Relation`. -/
def zeroRelation (Q : (Fin 8 → K) → K) : Cube.Triple.Relation K :=
  fun a b c d e f g h ↦ Q ![a, b, c, d, e, f, g, h] = 0

/-- The parameter-free cube equation `Q = 0`. Project-local: the cube-API form of `Q`. -/
def cubeEquation (Q : (Fin 8 → K) → K) : Cube.Equation 3 Unit K :=
  Cube.Triple.equation (zeroRelation Q)

/-- A weight-order vector is an updated face. Project-local rewriting lemma. -/
theorem vec_eq_update_face (a b c d e f g y : K) :
    ![a, b, c, d, e, f, g, y] = update (face a b c d e f g) 7 y := by
  ext i; fin_cases i <;> rfl

namespace Initial

/-- Read the eleven initial values of a cube initial datum. Project-local conversion. -/
def ofCube {L : Type*} (a : Cube.InitialData 3 L) : Initial L :=
  ⟨a ⟨![false, false, false, false], by decide⟩, a ⟨![true, false, false, false], by decide⟩,
    a ⟨![false, true, false, false], by decide⟩, a ⟨![false, false, true, false], by decide⟩,
    a ⟨![false, false, false, true], by decide⟩, a ⟨![true, true, false, false], by decide⟩,
    a ⟨![true, false, true, false], by decide⟩, a ⟨![true, false, false, true], by decide⟩,
    a ⟨![false, true, true, false], by decide⟩, a ⟨![false, true, false, true], by decide⟩,
    a ⟨![false, false, true, true], by decide⟩⟩

/-- The cube initial datum with the eleven values of `v`. Project-local conversion. -/
def toCube {L : Type*} (v : Initial L) : Cube.InitialData 3 L := fun w ↦
  if w.val 0 then
    if w.val 1 then v.x₁₂
    else if w.val 2 then v.x₁₃
    else if w.val 3 then v.x₁₄ else v.x₁
  else
    if w.val 1 then
      if w.val 2 then v.x₂₃ else if w.val 3 then v.x₂₄ else v.x₂
    else
      if w.val 2 then if w.val 3 then v.x₃₄ else v.x₃
      else if w.val 3 then v.x₄ else v.x

/-- `ofCube` inverts `toCube`. Project-local. -/
@[simp]
theorem ofCube_toCube {L : Type*} (v : Initial L) : ofCube (toCube v) = v := rfl

/-- `toCube` inverts `ofCube`. Project-local. -/
@[simp]
theorem toCube_ofCube {L : Type*} (a : Cube.InitialData 3 L) : toCube (ofCube a) = a := by
  funext ⟨w, hw⟩
  obtain ⟨b₀, b₁, b₂, b₃, rfl⟩ : ∃ b₀ b₁ b₂ b₃, w = ![b₀, b₁, b₂, b₃] :=
    ⟨w 0, w 1, w 2, w 3, Cube.Triple.vertex_eta w⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    first | rfl | exact absurd hw (by decide)

/-- The candidate four-cube field: initial values, solved lower values, and `top₁`.
Project-local. -/
def completion (Q : (Fin 8 → K) → K) (v : Initial K) (w : Cube.Vertex 4) : K :=
  if w 0 then
    if w 1 then
      if w 2 then if w 3 then v.top₁ Q else v.x₁₂₃ Q
      else if w 3 then v.x₁₂₄ Q else v.x₁₂
    else
      if w 2 then if w 3 then v.x₁₃₄ Q else v.x₁₃
      else if w 3 then v.x₁₄ else v.x₁
  else
    if w 1 then
      if w 2 then if w 3 then v.x₂₃₄ Q else v.x₂₃
      else if w 3 then v.x₂₄ else v.x₂
    else
      if w 2 then if w 3 then v.x₃₄ else v.x₃
      else if w 3 then v.x₄ else v.x

/-- The candidate completion extends the cube initial datum. Project-local. -/
theorem completion_matches (Q : (Fin 8 → K) → K) (a : Cube.InitialData 3 K)
    (w : {w : Cube.Vertex 4 // Cube.weight w < 3}) : (ofCube a).completion Q w.val = a w := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨b₀, b₁, b₂, b₃, rfl⟩ : ∃ b₀ b₁ b₂ b₃, w = ![b₀, b₁, b₂, b₃] :=
    ⟨w 0, w 1, w 2, w 3, Cube.Triple.vertex_eta w⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    first | rfl | exact absurd hw (by decide)

end Initial

/-- The eight faces of a field extending a cube initial datum, written with the faces of the
forward test. -/
private theorem satisfiesFaces_iff_of_matches (Q : (Fin 8 → K) → K) (p : Fin 4 → Unit)
    (a : Cube.InitialData 3 K) (f : Cube.Vertex 4 → K)
    (hm : ∀ w : {w : Cube.Vertex 4 // Cube.weight w < 3}, f w.val = a w) :
    Cube.SatisfiesFaces (cubeEquation Q) p f ↔
      Q (update (Initial.ofCube a).faceLower₁₂₃ 7 (f ![true, true, true, false])) = 0 ∧
      Q (update (Initial.ofCube a).faceLower₁₂₄ 7 (f ![true, true, false, true])) = 0 ∧
      Q (update (Initial.ofCube a).faceLower₁₃₄ 7 (f ![true, false, true, true])) = 0 ∧
      Q (update (Initial.ofCube a).faceLower₂₃₄ 7 (f ![false, true, true, true])) = 0 ∧
      Q (update (face (Initial.ofCube a).x₁ (Initial.ofCube a).x₁₂ (Initial.ofCube a).x₁₃
        (Initial.ofCube a).x₁₄ (f ![true, true, true, false]) (f ![true, true, false, true])
        (f ![true, false, true, true])) 7 (f ![true, true, true, true])) = 0 ∧
      Q (update (face (Initial.ofCube a).x₂ (Initial.ofCube a).x₁₂ (Initial.ofCube a).x₂₃
        (Initial.ofCube a).x₂₄ (f ![true, true, true, false]) (f ![true, true, false, true])
        (f ![false, true, true, true])) 7 (f ![true, true, true, true])) = 0 ∧
      Q (update (face (Initial.ofCube a).x₃ (Initial.ofCube a).x₁₃ (Initial.ofCube a).x₂₃
        (Initial.ofCube a).x₃₄ (f ![true, true, true, false]) (f ![true, false, true, true])
        (f ![false, true, true, true])) 7 (f ![true, true, true, true])) = 0 ∧
      Q (update (face (Initial.ofCube a).x₄ (Initial.ofCube a).x₁₄ (Initial.ofCube a).x₂₄
        (Initial.ofCube a).x₃₄ (f ![true, true, false, true]) (f ![true, false, true, true])
        (f ![false, true, true, true])) 7 (f ![true, true, true, true])) = 0 := by
  have h0 : f ![false, false, false, false] = (Initial.ofCube a).x := hm ⟨_, by decide⟩
  have h1 : f ![true, false, false, false] = (Initial.ofCube a).x₁ := hm ⟨_, by decide⟩
  have h2 : f ![false, true, false, false] = (Initial.ofCube a).x₂ := hm ⟨_, by decide⟩
  have h3 : f ![false, false, true, false] = (Initial.ofCube a).x₃ := hm ⟨_, by decide⟩
  have h4 : f ![false, false, false, true] = (Initial.ofCube a).x₄ := hm ⟨_, by decide⟩
  have h12 : f ![true, true, false, false] = (Initial.ofCube a).x₁₂ := hm ⟨_, by decide⟩
  have h13 : f ![true, false, true, false] = (Initial.ofCube a).x₁₃ := hm ⟨_, by decide⟩
  have h14 : f ![true, false, false, true] = (Initial.ofCube a).x₁₄ := hm ⟨_, by decide⟩
  have h23 : f ![false, true, true, false] = (Initial.ofCube a).x₂₃ := hm ⟨_, by decide⟩
  have h24 : f ![false, true, false, true] = (Initial.ofCube a).x₂₄ := hm ⟨_, by decide⟩
  have h34 : f ![false, false, true, true] = (Initial.ofCube a).x₃₄ := hm ⟨_, by decide⟩
  rw [cubeEquation, Cube.Triple.satisfiesFaces_iff]
  simp only [zeroRelation, h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34, vec_eq_update_face]
  rfl

/-- On a regular datum, every solution extending it has the forced weight-three values and its
top value is each of the four computed tops. -/
private theorem forced_values {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (p : Fin 4 → Unit)
    (a : Cube.InitialData 3 K) (hreg : (Initial.ofCube a).EightSlopeRegular Q)
    (f : Cube.Vertex 4 → K)
    (hm : ∀ w : {w : Cube.Vertex 4 // Cube.weight w < 3}, f w.val = a w)
    (hf : Cube.SatisfiesFaces (cubeEquation Q) p f) :
    f ![true, true, true, false] = (Initial.ofCube a).x₁₂₃ Q ∧
      f ![true, true, false, true] = (Initial.ofCube a).x₁₂₄ Q ∧
      f ![true, false, true, true] = (Initial.ofCube a).x₁₃₄ Q ∧
      f ![false, true, true, true] = (Initial.ofCube a).x₂₃₄ Q ∧
      f ![true, true, true, true] = (Initial.ofCube a).top₁ Q ∧
      f ![true, true, true, true] = (Initial.ofCube a).top₂ Q ∧
      f ![true, true, true, true] = (Initial.ofCube a).top₃ Q ∧
      f ![true, true, true, true] = (Initial.ofCube a).top₄ Q := by
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hreg
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := (satisfiesFaces_iff_of_matches Q p a f hm).mp hf
  have t123 := (solve_spec hQ _ l1 _).mp e1
  have t124 := (solve_spec hQ _ l2 _).mp e2
  have t134 := (solve_spec hQ _ l3 _).mp e3
  have t234 := (solve_spec hQ _ l4 _).mp e4
  rw [t123, t124, t134] at e5
  rw [t123, t124, t234] at e6
  rw [t123, t134, t234] at e7
  rw [t124, t134, t234] at e8
  exact ⟨t123, t124, t134, t234, (solve_spec hQ _ u1 _).mp e5, (solve_spec hQ _ u2 _).mp e6,
    (solve_spec hQ _ u3 _).mp e7, (solve_spec hQ _ u4 _).mp e8⟩

/-- **Unique completion iff agreement**: for multi-affine `Q` and a cube initial datum whose
eleven values are eight-slope regular, there is exactly one four-cube field extending it and
satisfying `Q = 0` on all eight 3-faces iff the four computed tops agree. Project-local: the
bridge from the forward test to `Cube.ConsistentOn`. -/
theorem existsUnique_completion_iff_agree {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (p : Fin 4 → Unit) (a : Cube.InitialData 3 K)
    (hreg : (Initial.ofCube a).EightSlopeRegular Q) :
    (∃! f : Cube.Vertex 4 → K, (∀ w : {w : Cube.Vertex 4 // Cube.weight w < 3}, f w.val = a w) ∧
      Cube.SatisfiesFaces (cubeEquation Q) p f) ↔ (Initial.ofCube a).Agree Q := by
  constructor
  · rintro ⟨f, ⟨hm, hf⟩, -⟩
    obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := forced_values hQ p a hreg f hm hf
    exact ⟨h1.symm.trans h2, h1.symm.trans h3, h1.symm.trans h4⟩
  · intro hag
    obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hreg
    refine ⟨(Initial.ofCube a).completion Q, ⟨Initial.completion_matches Q a, ?_⟩, ?_⟩
    · rw [satisfiesFaces_iff_of_matches Q p a _ (Initial.completion_matches Q a)]
      exact ⟨(solve_spec hQ _ l1 _).mpr rfl, (solve_spec hQ _ l2 _).mpr rfl,
        (solve_spec hQ _ l3 _).mpr rfl, (solve_spec hQ _ l4 _).mpr rfl,
        (solve_spec hQ _ u1 _).mpr rfl, (solve_spec hQ _ u2 _).mpr hag.1,
        (solve_spec hQ _ u3 _).mpr hag.2.1, (solve_spec hQ _ u4 _).mpr hag.2.2⟩
    · rintro f ⟨hm, hf⟩
      obtain ⟨t123, t124, t134, t234, ht, -⟩ :=
        forced_values hQ p a ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ f hm hf
      funext w
      obtain ⟨b₀, b₁, b₂, b₃, rfl⟩ : ∃ b₀ b₁ b₂ b₃, w = ![b₀, b₁, b₂, b₃] :=
        ⟨w 0, w 1, w 2, w 3, Cube.Triple.vertex_eta w⟩
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
        first
        | exact (hm ⟨_, by decide⟩).trans (Initial.completion_matches Q a ⟨_, by decide⟩).symm
        | exact t123 | exact t124 | exact t134 | exact t234 | exact ht

/-- **Consistency on regular agreeing data** (any field; the domain may be empty).
Project-local corollary of `existsUnique_completion_iff_agree`. -/
theorem consistentOn_good {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) :
    Cube.ConsistentOn (cubeEquation Q) fun _ a ↦
      (Initial.ofCube a).EightSlopeRegular Q ∧ (Initial.ofCube a).Agree Q :=
  fun p a ha ↦ (existsUnique_completion_iff_agree hQ p a ha.1).mpr ha.2

end CubeEquation

/-! ## Generic agreement as consistency on the regular domain -/

section Generic

variable {K : Type*} [Field K] {Q : (Fin 8 → K) → K}

/-- **Agreement on the whole regular domain**: under generic agreement over an infinite field,
every eight-slope regular datum agrees (not only those off the witness's zero set). -/
theorem agree_of_genericAgree [Infinite K] (hQ : MultiAffine Q) (h : GenericAgree Q)
    (v : Initial K) (hr : v.EightSlopeRegular Q) : v.Agree Q := by
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  exact (agree_iff_cross_eval hQ ((eval_regPoly_ne_zero_iff hQ z).mpr hr)).mpr
    (cross_eval_eq_zero_of_genericAgree hQ h z)

/-- **Generic agreement gives consistency** on the eight-slope regular domain. -/
theorem consistentOn_regular_of_genericAgree [Infinite K] (hQ : MultiAffine Q)
    (h : GenericAgree Q) :
    Cube.ConsistentOn (cubeEquation Q) fun _ a ↦ (Initial.ofCube a).EightSlopeRegular Q :=
  fun p a hr ↦ (existsUnique_completion_iff_agree hQ p a hr).mpr
    (agree_of_genericAgree hQ h _ hr)

/-- **The regular domain is nonempty** under generic agreement over an infinite field. -/
theorem exists_regular_of_genericAgree [Infinite K] (h : GenericAgree Q) :
    ∃ a : Cube.InitialData 3 K, (Initial.ofCube a).EightSlopeRegular Q := by
  obtain ⟨g, hg, hgz⟩ := h
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  exact ⟨Initial.toCube (initialOfCoords z), (hgz z hz).1⟩

/-- **Converse direction over any field**: a nonempty eight-slope regular domain on which the
cube equation is consistent gives generic agreement, with witness `regPoly Q`. -/
theorem genericAgree_of_consistentOn_regular (hQ : MultiAffine Q)
    (hne : ∃ a : Cube.InitialData 3 K, (Initial.ofCube a).EightSlopeRegular Q)
    (hc : Cube.ConsistentOn (cubeEquation Q) fun _ a ↦ (Initial.ofCube a).EightSlopeRegular Q) :
    GenericAgree Q := by
  obtain ⟨a, ha⟩ := hne
  refine ⟨regPoly Q, ?_, fun z hz ↦ ?_⟩
  · obtain ⟨z, hz⟩ := initialOfCoords_surjective (Initial.ofCube a)
    intro h0
    exact (eval_regPoly_ne_zero_iff hQ z).mpr (hz ▸ ha) (by rw [h0, map_zero])
  · have hr := (eval_regPoly_ne_zero_iff hQ z).mp hz
    exact ⟨hr, (existsUnique_completion_iff_agree hQ (fun _ ↦ ()) (Initial.toCube
      (initialOfCoords z)) hr).mp (hc _ _ hr)⟩

/-- **Generic agreement is nonempty regular consistency**: over an infinite field, for
multi-affine `Q`, `GenericAgree Q` iff some cube initial datum is eight-slope regular and the
cube equation is consistent (`Cube.ConsistentOn`) on the eight-slope regular domain. Forward
test only; not any-missing-vertex solvability, essential dimension, O2 or BHCC. -/
theorem genericAgree_iff_consistentOn_regular [Infinite K] (hQ : MultiAffine Q) :
    GenericAgree Q ↔ (∃ a : Cube.InitialData 3 K, (Initial.ofCube a).EightSlopeRegular Q) ∧
      Cube.ConsistentOn (cubeEquation Q) fun _ a ↦ (Initial.ofCube a).EightSlopeRegular Q :=
  ⟨fun h ↦ ⟨exists_regular_of_genericAgree h, consistentOn_regular_of_genericAgree hQ h⟩,
    fun h ↦ genericAgree_of_consistentOn_regular hQ h.1 h.2⟩

end Generic

end IntegrableSystems.CubeType
