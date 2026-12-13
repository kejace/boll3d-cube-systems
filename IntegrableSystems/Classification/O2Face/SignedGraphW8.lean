module

public import Mathlib

@[expose] public section

/-!
# Signed hypercube edge vectors

A direction has a canonical edge representative whose coordinate in that direction is
`false`. Thus equality of `Edge` values means equality of the underlying unoriented edges,
and does not confuse equality of supports with equality of the signed vectors.

Coordinate moments distinguish the minus vectors. Total mass separates any plus vector
from their span over a field in which `2 ≠ 0`. Quadratic character moments show that
rank equality in dimension at least three forces the two edges of each direction to
coincide. The underlying rainbow graph is a forest: deleting its unique edge in a
particular direction separates the two coordinate levels.

`signedGraph_hypercube_rank_eq_iff` gives the full equality characterization using
Mathlib's `SimpleGraph.IsTree`. `dimension_two_negative_control` exhibits the balanced
square exception. The signed-incidence and affine-span ingredients are proved separately
below; balance is expressed by the standard sign-switching condition.

Reference: §1.1 (Lemma SG) of
`docs/literature-search/fable-sprint/gp-b2-boll3d-deep-opus-20261210.md`.
This module proves the signed-graph lemma; applying it to the Walsh exponent matrix
requires the separate Walsh and monomial-solvability bridges.
-/

namespace IntegrableSystems.Classification.O2Face.SignedGraphW8

abbrev Vertex (n : ℕ) := Fin n → Bool
abbrev Edge (n : ℕ) (d : Fin n) := {v : Vertex n // v d = false}

def tip {n : ℕ} {d : Fin n} (e : Edge n d) : Vertex n := Function.update e.val d true

variable {K : Type*} [Field K]

noncomputable def plus {n : ℕ} {d : Fin n} (e : Edge n d) : Vertex n → K :=
  Pi.single e.val 1 + Pi.single (tip e) 1

noncomputable def minus {n : ℕ} {d : Fin n} (e : Edge n d) : Vertex n → K :=
  Pi.single e.val 1 - Pi.single (tip e) 1

noncomputable def rows {n : ℕ} (P M : ∀ d, Edge n d) :
    Sum (Fin n) (Fin n) → Vertex n → K :=
  Sum.elim (fun d => plus (P d)) (fun d => minus (M d))

noncomputable def rank {n : ℕ} (P M : ∀ d, Edge n d) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range (rows (K := K) P M)))

noncomputable def mass {n : ℕ} : (Vertex n → K) →ₗ[K] K :=
  { toFun := fun f => ∑ v, f v
    map_add' := fun f g => Finset.sum_add_distrib
    map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }

noncomputable def moment {n : ℕ} (i : Fin n) : (Vertex n → K) →ₗ[K] K :=
  { toFun := fun f => ∑ v, f v * if v i then 1 else 0
    map_add' := by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }

lemma mass_plus {n : ℕ} {d : Fin n} (e : Edge n d) :
    mass (plus (K := K) e) = 2 := by
  classical
  simp [mass, plus, Finset.sum_add_distrib, Pi.single_apply, one_add_one_eq_two]

lemma mass_minus {n : ℕ} {d : Fin n} (e : Edge n d) :
    mass (minus (K := K) e) = 0 := by
  classical
  simp [mass, minus, Finset.sum_sub_distrib, Pi.single_apply]

lemma moment_minus {n : ℕ} {d i : Fin n} (e : Edge n d) :
    moment i (minus (K := K) e) = if i = d then -1 else 0 := by
  classical
  simp only [moment, minus, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
  simp only [Pi.single_apply, ite_mul, zero_mul, one_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : i = d
  · subst i
    simp [tip, e.property]
  · simp [tip, h]

lemma minus_linearIndependent {n : ℕ} (M : ∀ d, Edge n d) :
    LinearIndependent K (fun d => minus (K := K) (M d)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  have hi := congrArg (moment i) ha
  simp only [map_sum, map_smul, moment_minus, map_zero, smul_eq_mul] at hi
  simpa using hi

theorem plus_not_mem_minus_span {n : ℕ} {d : Fin n} (e : Edge n d)
    (M : ∀ d, Edge n d) (h2 : (2 : K) ≠ 0) :
    plus (K := K) e ∉ Submodule.span K (Set.range (fun d => minus (K := K) (M d))) := by
  have hspan : Submodule.span K (Set.range (fun d => minus (K := K) (M d))) ≤
      LinearMap.ker (mass (K := K)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact mass_minus (M i)
  intro he
  have hz := hspan he
  exact h2 ((mass_plus e).symm.trans hz)

theorem signedGraph_hypercube_rank_ge {n : ℕ} (hn : 1 ≤ n)
    (P M : ∀ d, Edge n d) (h2 : (2 : K) ≠ 0) :
    n + 1 ≤ rank (K := K) P M := by
  classical
  let d₀ : Fin n := ⟨0, hn⟩
  let b : Option (Fin n) → Vertex n → K :=
    fun o => Option.casesOn' o (plus (P d₀)) (fun d => minus (M d))
  have hb : LinearIndependent K b :=
    (minus_linearIndependent M).option (plus_not_mem_minus_span (P d₀) M h2)
  have hs : Set.range b ⊆ Set.range (rows (K := K) P M) := by
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact ⟨Sum.inl d₀, rfl⟩
    | some d => exact ⟨Sum.inr d, rfl⟩
  calc
    n + 1 = Module.finrank K (Submodule.span K (Set.range b)) := by
      rw [finrank_span_eq_card hb]
      simp
    _ ≤ rank (K := K) P M := Submodule.finrank_mono (Submodule.span_mono hs)

/-- Equality in the rank bound makes every functional vanishing on minus edges
constant on the plus edges. -/
lemma annihilator_constant_of_rank_eq {n : ℕ} (P M : ∀ d, Edge n d)
    (h2 : (2 : K) ≠ 0) (hr : rank (K := K) P M = n + 1)
    (L : (Vertex n → K) →ₗ[K] K) (hL : ∀ d, L (minus (M d)) = 0)
    (i k : Fin n) : L (plus (P i)) = L (plus (P k)) := by
  classical
  let b : Option (Fin n) → Vertex n → K :=
    fun o => Option.casesOn' o (plus (P i)) (fun d => minus (M d))
  have hb : LinearIndependent K b :=
    (minus_linearIndependent M).option (plus_not_mem_minus_span (P i) M h2)
  have hs : Submodule.span K (Set.range b) ≤
      Submodule.span K (Set.range (rows (K := K) P M)) := by
    apply Submodule.span_mono
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact ⟨Sum.inl i, rfl⟩
    | some d => exact ⟨Sum.inr d, rfl⟩
  have heq : Submodule.span K (Set.range b) =
      Submodule.span K (Set.range (rows (K := K) P M)) := by
    apply Submodule.eq_of_le_of_finrank_eq hs
    rw [finrank_span_eq_card hb]
    simpa [rank] using hr.symm
  let T : (Vertex n → K) →ₗ[K] K := (2 : K) • L - L (plus (P i)) • mass
  have ht : Submodule.span K (Set.range b) ≤ LinearMap.ker T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => simp [T, b, mass_plus, mul_comm]
    | some d => simp [T, b, hL, mass_minus]
  have hp : plus (K := K) (P k) ∈ Submodule.span K (Set.range b) := by
    rw [heq]
    exact Submodule.subset_span ⟨Sum.inl k, rfl⟩
  have hz := ht hp
  change 2 * L (plus (P k)) - L (plus (P i)) * mass (plus (P k)) = 0 at hz
  rw [mass_plus] at hz
  apply (mul_left_cancel₀ h2)
  linear_combination -hz

/-- A coordinate character of the Boolean cube. -/
def character {n : ℕ} (i : Fin n) (v : Vertex n) : K := if v i then -1 else 1

noncomputable def integrate {n : ℕ} (g : Vertex n → K) : (Vertex n → K) →ₗ[K] K :=
  { toFun := fun f => ∑ v, f v * g v
    map_add' := by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_assoc, Finset.mul_sum] }

lemma integrate_plus {n : ℕ} (g : Vertex n → K) {d : Fin n} (e : Edge n d) :
    integrate g (plus e) = g e.val + g (tip e) := by
  classical
  simp [integrate, plus, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]

lemma integrate_minus {n : ℕ} (g : Vertex n → K) {d : Fin n} (e : Edge n d) :
    integrate g (minus e) = g e.val - g (tip e) := by
  classical
  simp [integrate, minus, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]

lemma character_base {n : ℕ} {d : Fin n} (e : Edge n d) :
    character (K := K) d e.val = 1 := by
  simp [character, e.property]

lemma character_tip_self {n : ℕ} {d : Fin n} (e : Edge n d) :
    character (K := K) d (tip e) = -1 := by
  simp [character, tip]

lemma character_tip_of_ne {n : ℕ} {d i : Fin n} (e : Edge n d) (h : i ≠ d) :
    character (K := K) i (tip e) = character i e.val := by
  simp [character, tip, h]

/-- A quadratic functional killed by every minus edge. -/
noncomputable def quadratic {n : ℕ} (M : ∀ d, Edge n d) (i j : Fin n) :
    (Vertex n → K) →ₗ[K] K :=
  integrate (fun v => character i v * character j v -
    character j (M i).val * character i v - character i (M j).val * character j v)

lemma quadratic_minus {n : ℕ} (M : ∀ d, Edge n d) (i j : Fin n) (hij : i ≠ j)
    (d : Fin n) : quadratic (K := K) M i j (minus (M d)) = 0 := by
  rw [quadratic, integrate_minus]
  by_cases hi : d = i
  · subst d
    simp only [character_base, character_tip_self, character_tip_of_ne _ hij.symm]
    ring
  · by_cases hj : d = j
    · subst d
      simp only [character_base, character_tip_self, character_tip_of_ne _ hij]
      ring
    · simp only [character_tip_of_ne _ (Ne.symm hi), character_tip_of_ne _ (Ne.symm hj), sub_self]

lemma quadratic_plus_self {n : ℕ} (P M : ∀ d, Edge n d) (i j : Fin n)
    (hij : i ≠ j) : quadratic (K := K) M i j (plus (P i)) =
      -2 * character i (M j).val * character j (P i).val := by
  rw [quadratic, integrate_plus]
  simp only [character_base, character_tip_self, character_tip_of_ne _ hij.symm]
  ring

lemma quadratic_plus_other {n : ℕ} (P M : ∀ d, Edge n d) (i j k : Fin n)
    (hki : i ≠ k) (hkj : j ≠ k) : quadratic (K := K) M i j (plus (P k)) =
      2 * (character i (P k).val * character j (P k).val -
        character j (M i).val * character i (P k).val -
        character i (M j).val * character j (P k).val) := by
  rw [quadratic, integrate_plus]
  simp only [character_tip_of_ne _ hki, character_tip_of_ne _ hkj]
  ring

lemma sign_obstruction (h2 : (2 : K) ≠ 0) (a b p x y : Bool)
    (h : -(if b then -1 else 1 : K) * (if p then -1 else 1) =
      (if x then -1 else 1) * (if y then -1 else 1) -
      (if a then -1 else 1) * (if x then -1 else 1) -
      (if b then -1 else 1) * (if y then -1 else 1)) : p = a := by
  by_cases hp : p = a
  · exact hp
  · cases a <;> cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp h ⊢
    all_goals cases b <;> cases x <;> cases y <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
    all_goals exfalso; apply h2; first | linear_combination h | linear_combination -h

/-- Equality in the hypercube rank bound identifies the two edges in every direction. -/
theorem edges_eq_of_rank_eq {n : ℕ} (hn : 3 ≤ n) (P M : ∀ d, Edge n d)
    (h2 : (2 : K) ≠ 0) (hr : rank (K := K) P M = n + 1) : P = M := by
  funext i
  apply Subtype.ext
  funext j
  by_cases hij : i = j
  · subst j
    exact (P i).property.trans (M i).property.symm
  · obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    have h := annihilator_constant_of_rank_eq P M h2 hr
      (quadratic M i j) (quadratic_minus M i j hij) i k
    rw [quadratic_plus_self P M i j hij,
      quadratic_plus_other P M i j k (Ne.symm hki) (Ne.symm hkj)] at h
    have h' : -character (K := K) i (M j).val * character j (P i).val =
        character i (P k).val * character j (P k).val -
        character j (M i).val * character i (P k).val -
        character i (M j).val * character j (P k).val := by
      apply (mul_left_cancel₀ h2)
      linear_combination h
    exact sign_obstruction h2 ((M i).val j) ((M j).val i)
      ((P i).val j) ((P k).val i) ((P k).val j) h'

/-- Vertices touched by the unsigned rainbow edge family. -/
def vertices {n : ℕ} (P : ∀ d, Edge n d) : Finset (Vertex n) :=
  Finset.univ.biUnion fun d => {(P d).val, tip (P d)}

lemma mem_vertices {n : ℕ} (P : ∀ d, Edge n d) (v : Vertex n) :
    v ∈ vertices P ↔ ∃ d, v = (P d).val ∨ v = tip (P d) := by
  classical
  simp [vertices]

lemma span_doubled {n : ℕ} (P : ∀ d, Edge n d) (h2 : (2 : K) ≠ 0) :
    Submodule.span K (Set.range (rows (K := K) P P)) =
    Submodule.span K (Set.range (fun v : vertices P =>
      (Pi.single v.val (1 : K) : Vertex n → K))) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hb (d) : (P d).val ∈ vertices P := (mem_vertices P _).2 ⟨d, Or.inl rfl⟩
    have ht (d) : tip (P d) ∈ vertices P := (mem_vertices P _).2 ⟨d, Or.inr rfl⟩
    have hbase (d) : (Pi.single (P d).val (1 : K) : Vertex n → K) ∈
        Submodule.span K (Set.range (fun v : vertices P =>
          (Pi.single v.val (1 : K) : Vertex n → K))) :=
      Submodule.subset_span (Set.mem_range_self (⟨(P d).val, hb d⟩ : vertices P))
    have htip (d) : (Pi.single (tip (P d)) (1 : K) : Vertex n → K) ∈
        Submodule.span K (Set.range (fun v : vertices P =>
          (Pi.single v.val (1 : K) : Vertex n → K))) :=
      Submodule.subset_span (Set.mem_range_self (⟨tip (P d), ht d⟩ : vertices P))
    cases i with
    | inl d => exact Submodule.add_mem _ (hbase d) (htip d)
    | inr d => exact Submodule.sub_mem _ (hbase d) (htip d)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨d, hd⟩ := (mem_vertices P v).1 hv
    have hp : plus (K := K) (P d) ∈ Submodule.span K (Set.range (rows P P)) :=
      Submodule.subset_span ⟨Sum.inl d, rfl⟩
    have hm : minus (K := K) (P d) ∈ Submodule.span K (Set.range (rows P P)) :=
      Submodule.subset_span ⟨Sum.inr d, rfl⟩
    apply (Submodule.smul_mem_iff _ h2).1
    rcases hd with rfl | rfl
    · convert Submodule.add_mem _ hp hm using 1
      simp only [plus, minus]
      module
    · convert Submodule.sub_mem _ hp hm using 1
      simp only [plus, minus]
      module

theorem rank_doubled {n : ℕ} (P : ∀ d, Edge n d) (h2 : (2 : K) ≠ 0) :
    rank (K := K) P P = (vertices P).card := by
  classical
  rw [rank, span_doubled P h2]
  have hi := (Pi.basisFun K (Vertex n)).linearIndependent.comp
    (fun v : vertices P => v.val) Subtype.val_injective
  have hi' : LinearIndependent K (fun v : vertices P =>
      (Pi.single v.val (1 : K) : Vertex n → K)) := by
    convert hi using 1
    funext v
    exact (Pi.basisFun_apply K (Vertex n) v.val).symm
  simpa only [Fintype.card_coe] using finrank_span_eq_card hi'

lemma base_mem_vertices {n : ℕ} (P : ∀ d, Edge n d) (d : Fin n) :
    (P d).val ∈ vertices P := by
  classical
  simp only [vertices, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨d, by simp⟩

lemma tip_mem_vertices {n : ℕ} (P : ∀ d, Edge n d) (d : Fin n) :
    tip (P d) ∈ vertices P := by
  classical
  simp only [vertices, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨d, by simp⟩

abbrev Touched {n : ℕ} (P : ∀ d, Edge n d) := {v // v ∈ vertices P}

noncomputable def baseVertex {n : ℕ} (P : ∀ d, Edge n d) (d : Fin n) : Touched P :=
  ⟨(P d).val, base_mem_vertices P d⟩

noncomputable def tipVertex {n : ℕ} (P : ∀ d, Edge n d) (d : Fin n) : Touched P :=
  ⟨tip (P d), tip_mem_vertices P d⟩

noncomputable def treeEdge {n : ℕ} (P : ∀ d, Edge n d) (d : Fin n) : Sym2 (Touched P) :=
  s(baseVertex P d, tipVertex P d)

noncomputable def rainbowGraph {n : ℕ} (P : ∀ d, Edge n d) : SimpleGraph (Touched P) :=
  SimpleGraph.fromEdgeSet (Set.range (treeEdge P))

lemma baseVertex_ne_tipVertex {n : ℕ} (P : ∀ d, Edge n d) (d : Fin n) :
    baseVertex P d ≠ tipVertex P d := by
  intro h
  have hi := congrArg (fun v : Touched P => v.val d) h
  simp [baseVertex, tipVertex, tip, (P d).property] at hi

lemma treeEdge_injective {n : ℕ} (P : ∀ d, Edge n d) :
    Function.Injective (treeEdge P) := by
  intro d e h
  by_contra hne
  have ha : (baseVertex P e).val d = (tipVertex P e).val d := by
    simp [baseVertex, tipVertex, tip, hne]
  have hd : (baseVertex P d).val d ≠ (tipVertex P d).val d := by
    simp [baseVertex, tipVertex, tip, (P d).property]
  rcases Sym2.eq_iff.mp h with ⟨hb, ht⟩ | ⟨hb, ht⟩
  · exact hd (hb ▸ ht ▸ ha)
  · exact hd (hb ▸ ht ▸ ha.symm)

lemma treeEdge_isBridge {n : ℕ} (P : ∀ d, Edge n d) (d : Fin n) :
    (rainbowGraph P).IsBridge (treeEdge P d) := by
  classical
  change ¬ ((rainbowGraph P).deleteEdges {treeEdge P d}).Reachable
    (baseVertex P d) (tipVertex P d)
  have hadj : ∀ {a b : Touched P},
      ((rainbowGraph P).deleteEdges {treeEdge P d}).Adj a b → a.val d = b.val d := by
    intro a b hab
    obtain ⟨h, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hab
    obtain ⟨e, he⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
    have hne : d ≠ e := by
      intro hd
      apply hnot
      simp only [Set.mem_singleton_iff]
      exact he.symm.trans (congrArg (treeEdge P) hd.symm)
    have hc : (baseVertex P e).val d = (tipVertex P e).val d := by
      simp [baseVertex, tipVertex, tip, hne]
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc
    · exact hc.symm
  have hwalk : ∀ {a b : Touched P},
      ((rainbowGraph P).deleteEdges {treeEdge P d}).Walk a b → a.val d = b.val d := by
    intro a b p
    induction p with
    | nil => rfl
    | cons h p ih => exact (hadj h).trans ih
  intro hr
  have hc := hwalk hr.some
  simp [baseVertex, tipVertex, tip, (P d).property] at hc

lemma rainbowGraph_edgeSet {n : ℕ} (P : ∀ d, Edge n d) :
    (rainbowGraph P).edgeSet = Set.range (treeEdge P) := by
  classical
  rw [rainbowGraph, SimpleGraph.edgeSet_fromEdgeSet]
  apply sdiff_eq_left.mpr
  rw [Set.disjoint_left]
  rintro _ ⟨d, rfl⟩ hd
  exact baseVertex_ne_tipVertex P d (by simpa [treeEdge] using hd)

lemma rainbowGraph_isAcyclic {n : ℕ} (P : ∀ d, Edge n d) :
    (rainbowGraph P).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_isBridge.mpr
  intro e he
  rw [rainbowGraph_edgeSet] at he
  obtain ⟨d, rfl⟩ := he
  exact treeEdge_isBridge P d

lemma rainbowGraph_ncard_edgeSet {n : ℕ} (P : ∀ d, Edge n d) :
    (rainbowGraph P).edgeSet.ncard = n := by
  rw [rainbowGraph_edgeSet, Set.ncard_range_of_injective (treeEdge_injective P)]
  simp

lemma rainbowGraph_isTree_iff {n : ℕ} (P : ∀ d, Edge n d) :
    (rainbowGraph P).IsTree ↔ (vertices P).card = n + 1 := by
  rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
    and_iff_right (rainbowGraph_isAcyclic P), rainbowGraph_ncard_edgeSet]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact eq_comm

/-- The extremizers are precisely the doubled rainbow trees. -/
theorem signedGraph_hypercube_rank_eq_iff {n : ℕ} (hn : 3 ≤ n)
    (P M : ∀ d, Edge n d) (h2 : (2 : K) ≠ 0) :
    rank (K := K) P M = n + 1 ↔ P = M ∧ (rainbowGraph P).IsTree := by
  constructor
  · intro hr
    have he := edges_eq_of_rank_eq hn P M h2 hr
    refine ⟨he, (rainbowGraph_isTree_iff P).2 ?_⟩
    subst M
    rwa [rank_doubled P h2] at hr
  · rintro ⟨rfl, ht⟩
    rw [rank_doubled P h2]
    exact (rainbowGraph_isTree_iff P).1 ht

/-- The two plus edges incident to the origin of the square. -/
def squarePlus (d : Fin 2) : Edge 2 d := ⟨fun _ => false, rfl⟩

/-- The opposite parallel minus edges complete a square. -/
def squareMinus (d : Fin 2) : Edge 2 d := ⟨fun i => decide (i ≠ d), by simp⟩

lemma square_edges_ne (d : Fin 2) : squarePlus d ≠ squareMinus d := by
  intro h
  have hh := congrArg (fun e : Edge 2 d => e.val (1 - d)) h
  fin_cases d <;> simp [squarePlus, squareMinus] at hh

lemma square_relation : minus (K := K) (squareMinus 1) =
    plus (squarePlus 0) - plus (squarePlus 1) + minus (squareMinus 0) := by
  ext v
  fin_cases v <;> simp [plus, minus, squarePlus, squareMinus, tip,
    Pi.single_apply, funext_iff, Fin.forall_fin_two]

theorem square_rank (h2 : (2 : K) ≠ 0) :
    rank (K := K) squarePlus squareMinus = 3 := by
  classical
  have hlo := signedGraph_hypercube_rank_ge (K := K) (n := 2) (by omega)
    squarePlus squareMinus h2
  let b : Fin 3 → Vertex 2 → K :=
    ![plus (squarePlus 0), plus (squarePlus 1), minus (squareMinus 0)]
  have hmem (i : Fin 3) : b i ∈ Submodule.span K (Set.range b) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hs : Submodule.span K (Set.range (rows (K := K) squarePlus squareMinus)) ≤
      Submodule.span K (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl d =>
      fin_cases d
      · exact hmem 0
      · exact hmem 1
    | inr d =>
      fin_cases d
      · exact hmem 2
      · change minus (K := K) (squareMinus 1) ∈ _
        rw [square_relation]
        exact Submodule.add_mem _ (Submodule.sub_mem _ (hmem 0) (hmem 1)) (hmem 2)
  have hhi : rank (K := K) squarePlus squareMinus ≤ 3 :=
    (Submodule.finrank_mono hs).trans (by simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card b)
  omega

/-- A switching function witnessing that the square is balanced. -/
def squareSwitch (v : Vertex 2) : K := if v 0 || v 1 then -1 else 1

lemma square_balanced (d : Fin 2) :
    integrate (squareSwitch (K := K)) (plus (squarePlus d)) = 0 ∧
    integrate (squareSwitch (K := K)) (minus (squareMinus d)) = 0 := by
  rw [integrate_plus, integrate_minus]
  fin_cases d <;> simp [squareSwitch, squarePlus, squareMinus, tip]

/-- The balanced square realizes the exceptional extremizer in dimension two. -/
theorem dimension_two_negative_control (h2 : (2 : K) ≠ 0) :
    rank (K := K) squarePlus squareMinus = 2 + 1 ∧
      (∀ d, squarePlus d ≠ squareMinus d) ∧
      (∀ d, integrate (squareSwitch (K := K)) (plus (squarePlus d)) = 0 ∧
        integrate (squareSwitch (K := K)) (minus (squareMinus d)) = 0) :=
  ⟨square_rank h2, square_edges_ne, square_balanced⟩

/-! The frame-matroid ingredient for arbitrary signed multigraph components. -/
section SignedIncidence
variable {V E : Type*}

open scoped Classical

/-- Connectivity of the multigraph with the given ordered endpoints. -/
def IncidenceConnected (l r : E → V) : Prop :=
  ∀ u v, Relation.EqvGen (fun a b => ∃ e, l e = a ∧ r e = b) u v

/-- The signed incidence operator, with `true` marking a plus edge. -/
noncomputable def signedIncidence (l r : E → V) (tw : E → Bool) :
    (V → K) →ₗ[K] (E → K) where
  toFun x e := x (l e) - (if tw e then -1 else 1) * x (r e)
  map_add' x y := by ext e; simp only [Pi.add_apply]; ring
  map_smul' a x := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Balanced means that switching signs makes every edge a difference. -/
def IncidenceBalanced (l r : E → V) (tw : E → Bool) : Prop :=
  ∃ s : V → K, (∀ v, s v = 1 ∨ s v = -1) ∧
    ∀ e, s (l e) = (if tw e then -1 else 1) * s (r e)

lemma signedIncidence_ker_iff (l r : E → V) (tw : E → Bool) (x : V → K) :
    x ∈ LinearMap.ker (signedIncidence l r tw) ↔
      ∀ e, x (l e) = (if tw e then -1 else 1) * x (r e) := by
  simp only [LinearMap.mem_ker, signedIncidence, LinearMap.coe_mk, AddHom.coe_mk,
    funext_iff, Pi.zero_apply, sub_eq_zero]

lemma kernel_values_eq_or_neg (l r : E → V) (tw : E → Bool)
    (x : V → K) (hx : x ∈ LinearMap.ker (signedIncidence l r tw))
    {u v : V} (h : Relation.EqvGen (fun a b => ∃ e, l e = a ∧ r e = b) u v) :
    x u = x v ∨ x u = -x v := by
  have he := (signedIncidence_ker_iff l r tw x).mp hx
  induction h with
  | rel a b hab =>
    obtain ⟨e, rfl, rfl⟩ := hab
    have hh := he e
    cases htw : tw e
    · exact Or.inl (by simpa [htw] using hh)
    · exact Or.inr (by simpa [htw] using hh)
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with ih | ih
    · exact Or.inl ih.symm
    · exact Or.inr (by linear_combination ih)
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inr (h₁.trans h₂)
    · exact Or.inr (h₁.trans (congrArg Neg.neg h₂))
    · exact Or.inl (by rw [h₁, h₂, neg_neg])

lemma kernel_eq_zero_of_root_zero (l r : E → V) (tw : E → Bool)
    (hc : IncidenceConnected l r) (root : V) (x : V → K)
    (hx : x ∈ LinearMap.ker (signedIncidence l r tw)) (hr : x root = 0) : x = 0 := by
  funext v
  rcases kernel_values_eq_or_neg l r tw x hx (hc v root) with h | h
  · simpa [hr] using h
  · simpa [hr] using h

lemma connected_nullity_le_one [Fintype V] (l r : E → V) (tw : E → Bool)
    (hc : IncidenceConnected l r) (root : V) :
    Module.finrank K (LinearMap.ker (signedIncidence (K := K) l r tw)) ≤ 1 := by
  let ev : LinearMap.ker (signedIncidence (K := K) l r tw) →ₗ[K] K :=
    (LinearMap.proj root).comp (LinearMap.ker (signedIncidence l r tw)).subtype
  have hi : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact kernel_eq_zero_of_root_zero l r tw hc root x.val x.property hx
  simpa using ev.finrank_le_finrank_of_injective hi

lemma balanced_of_kernel_ne_zero (l r : E → V) (tw : E → Bool)
    (hc : IncidenceConnected l r) (root : V) (x : V → K)
    (hx : x ∈ LinearMap.ker (signedIncidence l r tw)) (hr : x root ≠ 0) :
    IncidenceBalanced (K := K) l r tw := by
  refine ⟨fun v => x v / x root, ?_, ?_⟩
  · intro v
    rcases kernel_values_eq_or_neg l r tw x hx (hc v root) with h | h
    · exact Or.inl (by simp [h, hr])
    · exact Or.inr (by simp [h, hr])
  · intro e
    change x (l e) / x root = _
    rw [(signedIncidence_ker_iff l r tw x).mp hx e]
    ring

lemma unbalanced_kernel_eq_bot (l r : E → V) (tw : E → Bool)
    (hc : IncidenceConnected l r) (root : V)
    (hu : ¬IncidenceBalanced (K := K) l r tw) :
    LinearMap.ker (signedIncidence (K := K) l r tw) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hr : x root = 0 := by
    by_contra hr
    exact hu (balanced_of_kernel_ne_zero l r tw hc root x hx hr)
  simpa using kernel_eq_zero_of_root_zero l r tw hc root x hx hr

/-- The signed frame-matroid rank bound on a connected component. -/
theorem signedIncidence_component_rank_ge [Fintype V] (l r : E → V) (tw : E → Bool)
    (hc : IncidenceConnected l r) (root : V) :
    Fintype.card V - (if IncidenceBalanced (K := K) l r tw then 1 else 0) ≤
      Module.finrank K (LinearMap.range (signedIncidence (K := K) l r tw)) := by
  classical
  have hn := (signedIncidence (K := K) l r tw).finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card] at hn
  by_cases hb : IncidenceBalanced (K := K) l r tw
  · have hk := connected_nullity_le_one (K := K) l r tw hc root
    simp only [hb, ↓reduceIte]
    omega
  · have hk := unbalanced_kernel_eq_bot l r tw hc root hb
    rw [hk, finrank_bot] at hn
    simp only [hb, ↓reduceIte]
    omega

/-- Matrix form of the signed frame-matroid component rank bound. -/
theorem signedIncidenceMatrix_component_rank_ge [Fintype V] [Fintype E]
    [DecidableEq V] (l r : E → V) (tw : E → Bool)
    (hc : IncidenceConnected l r) (root : V) :
    Fintype.card V - (if IncidenceBalanced (K := K) l r tw then 1 else 0) ≤
      (LinearMap.toMatrix' (signedIncidence (K := K) l r tw)).rank := by
  classical
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun K E) (Pi.basisFun K V),
    Matrix.toLin_eq_toLin', Matrix.toLin'_toMatrix']
  exact signedIncidence_component_rank_ge l r tw hc root

variable {C : Type*} {V' E' : C → Type*}

/-- The kernel of a block diagonal incidence operator is the product of its kernels. -/
noncomputable def incidencePiKernelEquiv
    (f : ∀ c, (V' c → K) →ₗ[K] (E' c → K)) :
    LinearMap.ker (LinearMap.piMap f) ≃ₗ[K] ∀ c, LinearMap.ker (f c) where
  toFun x c := ⟨x.val c, congrFun x.property c⟩
  invFun y := ⟨fun c => (y c).val, funext fun c => (y c).property⟩
  left_inv x := by ext c v; rfl
  right_inv y := by ext c v; rfl
  map_add' x y := by ext c v; rfl
  map_smul' a x := by ext c v; rfl

lemma incidencePi_finrank_range [Fintype C] [∀ c, Fintype (V' c)]
    (f : ∀ c, (V' c → K) →ₗ[K] (E' c → K)) :
    Module.finrank K (LinearMap.range (LinearMap.piMap f)) =
      ∑ c, Module.finrank K (LinearMap.range (f c)) := by
  have hg := (LinearMap.piMap f).finrank_range_add_finrank_ker
  have hk : Module.finrank K (LinearMap.ker (LinearMap.piMap f)) =
      ∑ c, Module.finrank K (LinearMap.ker (f c)) := by
    rw [(incidencePiKernelEquiv f).finrank_eq, Module.finrank_pi_fintype]
  rw [hk, Module.finrank_pi_fintype] at hg
  have hs : ∑ c, (Module.finrank K (LinearMap.range (f c)) +
      Module.finrank K (LinearMap.ker (f c))) =
      ∑ c, Module.finrank K (V' c → K) := by
    exact Finset.sum_congr rfl fun c _ => (f c).finrank_range_add_finrank_ker
  rw [Finset.sum_add_distrib] at hs
  omega

/-- The signed frame-matroid lower bound, summed over connected components. -/
theorem signedIncidence_rank_ge_sum_components [Fintype C] [∀ c, Fintype (V' c)]
    (l r : ∀ c, E' c → V' c) (tw : ∀ c, E' c → Bool)
    (hc : ∀ c, IncidenceConnected (l c) (r c)) (root : ∀ c, V' c) :
    (∑ c, (Fintype.card (V' c) -
      if IncidenceBalanced (K := K) (l c) (r c) (tw c) then 1 else 0)) ≤
      Module.finrank K (LinearMap.range
        (LinearMap.piMap fun c => signedIncidence (K := K) (l c) (r c) (tw c))) := by
  rw [incidencePi_finrank_range]
  exact Finset.sum_le_sum fun c _ =>
    signedIncidence_component_rank_ge (l c) (r c) (tw c) (hc c) (root c)

end SignedIncidence

/-! The affine-span ingredient, independently of the signed-edge argument. -/
namespace Affine

open Module

abbrev Cube (n : ℕ) := Fin n → ZMod 2

theorem direction_span_finrank {n : ℕ} (D : Finset (Fin n)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (fun d : D => (Pi.single d.val (1 : ZMod 2) : Cube n)))) = D.card := by
  classical
  convert finrank_span_eq_card
    ((Pi.basisFun (ZMod 2) (Fin n)).linearIndependent.comp
      (fun d : D => d.val) Subtype.val_injective) using 1
  · apply congrArg (fun b : D → Cube n => finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range b)))
    funext d
    exact (Pi.basisFun_apply (ZMod 2) (Fin n) d.val).symm
  · simp

theorem affine_span_card_bound {n : ℕ} (S : Finset (Cube n))
    (D : Finset (Fin n)) (hS : S.Nonempty)
    (hspan : vectorSpan (ZMod 2) (S : Set (Cube n)) =
      Submodule.span (ZMod 2) (Set.range (fun d : D => (Pi.single d.val (1 : ZMod 2) : Cube n)))) :
    D.card + 1 ≤ S.card := by
  classical
  have : Nonempty S := hS.to_subtype
  have hr : Set.range (fun s : S => s.val) = (S : Set (Cube n)) := by ext x; simp
  have h := finrank_vectorSpan_range_add_one_le (ZMod 2) (fun s : S => s.val)
  rw [hr, hspan, direction_span_finrank] at h
  simpa only [Fintype.card_coe] using h

theorem affine_span_card_eq_iff {n : ℕ} (S : Finset (Cube n))
    (D : Finset (Fin n)) (hS : S.Nonempty)
    (hspan : vectorSpan (ZMod 2) (S : Set (Cube n)) =
      Submodule.span (ZMod 2) (Set.range (fun d : D => (Pi.single d.val (1 : ZMod 2) : Cube n)))) :
    S.card = D.card + 1 ↔ AffineIndependent (ZMod 2) (fun s : S => s.val) := by
  classical
  have : Nonempty S := hS.to_subtype
  have hr : Set.range (fun s : S => s.val) = (S : Set (Cube n)) := by ext x; simp
  constructor
  · intro hcard
    apply (affineIndependent_iff_finrank_vectorSpan_eq (ZMod 2)
      (fun s : S => s.val) (by simpa using hcard)).2
    rw [hr, hspan]
    exact direction_span_finrank D
  · intro hi
    have h := hi.finrank_vectorSpan_add_one
    rw [hr, hspan, direction_span_finrank] at h
    simpa only [Fintype.card_coe] using h.symm

theorem affine_span_eq_of_differences {n : ℕ} (S : Finset (Cube n))
    (D : Finset (Fin n))
    (hcontain : ∀ u ∈ S, ∀ v ∈ S, u - v ∈ Submodule.span (ZMod 2)
      (Set.range (fun d : D => (Pi.single d.val (1 : ZMod 2) : Cube n))))
    (hedge : ∀ d ∈ D, ∃ u ∈ S, ∃ v ∈ S,
      u - v = (Pi.single d (1 : ZMod 2) : Cube n)) :
    vectorSpan (ZMod 2) (S : Set (Cube n)) =
      Submodule.span (ZMod 2)
        (Set.range (fun d : D => (Pi.single d.val (1 : ZMod 2) : Cube n))) := by
  classical
  apply le_antisymm
  · rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hcontain u hu v hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    obtain ⟨u, hu, v, hv, he⟩ := hedge d.val d.property
    change (Pi.single d.val (1 : ZMod 2) : Cube n) ∈ vectorSpan (ZMod 2) (S : Set (Cube n))
    rw [← he]
    exact vsub_mem_vectorSpan (ZMod 2) hu hv

theorem difference_mem_of_path {n : ℕ} {R : Cube n → Cube n → Prop}
    (W : Submodule (ZMod 2) (Cube n))
    (hstep : ∀ u v, R u v → u - v ∈ W)
    {u v : Cube n} (hpath : Relation.ReflTransGen R u v) : u - v ∈ W := by
  induction hpath with
  | refl => simp
  | @tail b c hab hbc ih =>
    have hbc' := hstep b c hbc
    simpa only [sub_add_sub_cancel] using W.add_mem ih hbc'

theorem affine_span_eq_of_connected {n : ℕ} (S : Finset (Cube n))
    (D : Finset (Fin n))
    (hconnected : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen
      (fun a b : Cube n => ∃ d ∈ D,
        a - b = (Pi.single d (1 : ZMod 2) : Cube n)) u v)
    (hedge : ∀ d ∈ D, ∃ u ∈ S, ∃ v ∈ S,
      u - v = (Pi.single d (1 : ZMod 2) : Cube n)) :
    vectorSpan (ZMod 2) (S : Set (Cube n)) =
      Submodule.span (ZMod 2)
        (Set.range (fun d : D => (Pi.single d.val (1 : ZMod 2) : Cube n))) := by
  apply affine_span_eq_of_differences S D _ hedge
  intro u hu v hv
  apply difference_mem_of_path _ _ (hconnected u hu v hv)
  intro a b hab
  obtain ⟨d, hd, he⟩ := hab
  rw [he]
  apply Submodule.subset_span
  exact ⟨⟨d, hd⟩, rfl⟩

theorem affineIndependent_pair_sum {n : ℕ} {S : Finset (Cube n)}
    (hi : AffineIndependent (ZMod 2) (fun s : S => s.val))
    {u v w z : Cube n} (hu : u ∈ S) (hv : v ∈ S)
    (hw : w ∈ S) (hz : z ∈ S) (huv : u ≠ v)
    (heq : u + v = w + z) : u = w ∨ u = z := by
  classical
  let a : Cube n → ZMod 2 := fun x =>
    (if x = u then 1 else 0) + (if x = v then 1 else 0)
  let b : Cube n → ZMod 2 := fun x =>
    (if x = w then 1 else 0) + (if x = z then 1 else 0)
  have hab : ∑ x ∈ S, a x = ∑ x ∈ S, b x := by
    simp [a, b, Finset.sum_add_distrib, hu, hv, hw, hz]
  have hab' : ∑ x ∈ S, a x • x = ∑ x ∈ S, b x • x := by
    simpa [a, b, add_smul, Finset.sum_add_distrib, ite_smul,
      hu, hv, hw, hz] using heq
  have he := hi.eq_of_sum_eq_sum_subtype hab hab' u hu
  by_cases huw : u = w
  · exact Or.inl huw
  by_cases huz : u = z
  · exact Or.inr huz
  simp [a, b, huw, huz, huv] at he

theorem affineIndependent_direction_edge_unique {n : ℕ} {S : Finset (Cube n)}
    (hi : AffineIndependent (ZMod 2) (fun s : S => s.val))
    {u v w z : Cube n} (hu : u ∈ S) (hv : v ∈ S)
    (hw : w ∈ S) (hz : z ∈ S) (d : Fin n)
    (huv : u - v = (Pi.single d (1 : ZMod 2) : Cube n))
    (hwz : w - z = (Pi.single d (1 : ZMod 2) : Cube n)) :
    ({u, v} : Finset (Cube n)) = {w, z} := by
  classical
  have huv' : u ≠ v := by
    intro h
    have hd := congrFun huv d
    simp [h] at hd
  have heq : u + v = w + z := by
    simpa only [ZModModule.sub_eq_add] using huv.trans hwz.symm
  obtain h | h := affineIndependent_pair_sum hi hu hv hw hz huv' heq
  · have h' : v = z := add_left_cancel (by simpa only [h] using heq)
    simp [h, h']
  · have h' : v = w := add_left_cancel (by simpa only [h, add_comm w z] using heq)
    simp [h, h', Finset.pair_comm]

/-- The component bound and its equality case, with the path hypotheses discharged. -/
theorem connected_card_bound_and_eq_iff {n : ℕ} (S : Finset (Cube n))
    (D : Finset (Fin n)) (hS : S.Nonempty)
    (hconnected : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen
      (fun a b : Cube n => ∃ d ∈ D,
        a - b = (Pi.single d (1 : ZMod 2) : Cube n)) u v)
    (hedge : ∀ d ∈ D, ∃ u ∈ S, ∃ v ∈ S,
      u - v = (Pi.single d (1 : ZMod 2) : Cube n)) :
    D.card + 1 ≤ S.card ∧
      (S.card = D.card + 1 ↔ AffineIndependent (ZMod 2) (fun s : S => s.val)) := by
  have hs := affine_span_eq_of_connected S D hconnected hedge
  exact ⟨affine_span_card_bound S D hS hs, affine_span_card_eq_iff S D hS hs⟩

end Affine

end IntegrableSystems.Classification.O2Face.SignedGraphW8
