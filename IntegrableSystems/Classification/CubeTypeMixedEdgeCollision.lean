module

public import IntegrableSystems.Classification.CubeTypeHomRedEdgeCover
public import IntegrableSystems.Classification.CubeTypeOddSupportComplete

/-!
# Upper-face substitutions of edge content: the collision ideals

For the edge kernel `bareEdge e p = p X_e + X₇` (`e ∈ {4, 5, 6}`, `p ≠ 0`) the substitution
`upperSub (edgeVector e p) i` behind `prodUpper` is a monomial substitution: the four initial
slots go to four distinct coordinates, and a solved slot `4 + m` goes to `-p` times the
coordinate in slot `e` of lower face `upperLow i m`. Some solved slots land on the coordinate of
an initial slot of the same upper face (a *collision*). For content `A` avoiding `X_e` and `X₇`
(no multiaffinity or homogeneity needed):

`prodUpper A (edgeVector e p) i = 0 ↔ A ∈ Ideal.span {X_t + p X_s | (s, t) a collision}`.

So generic agreement of `A * bareEdge e p` is equivalent to `A ≠ 0` and `A` lying outside the four
collision ideals (`genericAgree_edge_product_iff_collision`, over an infinite field). The
collision pairs are tabulated in `collisionPairs_table` (checked by `decide`), matching
`cas-data/o2-mixed/edge_collisions.log`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedEdgeCollision

open Function Finset MvPolynomial
open HomRedEdgeCover HomRedEdgeBare

noncomputable section

variable {K : Type*} [Field K]

/-- The coordinate reached by slot `v` of upper face `i` under the edge substitution. -/
def edgeCoord (e : Fin 8) (i : Fin 4) : Fin 8 → Fin 11 :=
  ![upperIdx i 0, upperIdx i 1, upperIdx i 2, upperIdx i 3,
    lowerIdx (upperLow i 0) ⟨e.val % 7, Nat.mod_lt _ (by norm_num)⟩,
    lowerIdx (upperLow i 1) ⟨e.val % 7, Nat.mod_lt _ (by norm_num)⟩,
    lowerIdx (upperLow i 2) ⟨e.val % 7, Nat.mod_lt _ (by norm_num)⟩, 0]

/-- The scalar of slot `v` under the edge substitution: `1` on initial slots, `-p` on solved
slots. -/
def edgeScale (p : K) (v : Fin 8) : K := if v.val < 4 then 1 else -p

/-- Colliding pairs `(s, t)`: an initial slot `s` and a solved slot `t ∉ {e, 7}` of upper face
`i` reaching the same coordinate. -/
def collisionPairs (e : Fin 8) (i : Fin 4) : Finset (Fin 8 × Fin 8) :=
  univ.filter fun st ↦ st.1.val < 4 ∧ 4 ≤ st.2.val ∧ st.2 ≠ 7 ∧ st.2 ≠ e ∧
    edgeCoord e i st.1 = edgeCoord e i st.2

/-- The collision forms `X_t + p X_s` of upper face `i`. -/
def collisionForms (e : Fin 8) (p : K) (i : Fin 4) : Set (MvPolynomial (Fin 8) K) :=
  (fun st : Fin 8 × Fin 8 ↦ X st.2 + C p * X st.1) '' ↑(collisionPairs e i)

/-- **The collision table** (upper faces `0, 1, 2, 3`), checked by `decide`. -/
theorem collisionPairs_table :
    (collisionPairs 4 0 = {(1, 5), (2, 6)} ∧ collisionPairs 4 1 = {(1, 5), (2, 6)} ∧
      collisionPairs 4 2 = {(1, 5), (2, 6)} ∧ collisionPairs 4 3 = ∅) ∧
    (collisionPairs 5 0 = {(2, 4), (3, 6)} ∧ collisionPairs 5 1 = {(3, 6)} ∧
      collisionPairs 5 2 = {(1, 4)} ∧ collisionPairs 5 3 = {(1, 4), (2, 6)}) ∧
    (collisionPairs 6 0 = ∅ ∧ collisionPairs 6 1 = {(2, 4), (3, 5)} ∧
      collisionPairs 6 2 = {(2, 4), (3, 5)} ∧ collisionPairs 6 3 = {(2, 4), (3, 5)}) := by
  decide

/-- The edge substitution is monomial off slot `7`. -/
theorem upperSub_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K) (i : Fin 4) {v : Fin 8}
    (hv : v ≠ 7) :
    upperSub (edgeVector e p) i v = C (edgeScale p v) * X (edgeCoord e i v) := by
  rcases he with rfl | rfl | rfl <;> fin_cases v <;>
    first
    | exact absurd rfl hv
    | simp [upperSub, redSolved, redLower, edgeVector, edgeCoord, edgeScale]

private theorem edgeCoord_injOn {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (i : Fin 4) :
    ∀ u v : Fin 8, u ≠ 7 → v ≠ 7 → u ≠ e → v ≠ e → (∀ s, (s, u) ∉ collisionPairs e i) →
      (∀ s, (s, v) ∉ collisionPairs e i) → edgeCoord e i u = edgeCoord e i v → u = v := by
  rcases he with rfl | rfl | rfl <;> fin_cases i <;> decide

private theorem sub_aeval_mem {I : Ideal (MvPolynomial (Fin 8) K)}
    {τ : Fin 8 → MvPolynomial (Fin 8) K} (hτ : ∀ v, X v - τ v ∈ I) (A : MvPolynomial (Fin 8) K) :
    A - aeval τ A ∈ I := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have : P + Q - aeval τ (P + Q) = (P - aeval τ P) + (Q - aeval τ Q) := by
      rw [map_add]; ring
    rw [this]; exact I.add_mem hP hQ
  | mul_X P v hP =>
    have : P * X v - aeval τ (P * X v) = (P - aeval τ P) * X v + aeval τ P * (X v - τ v) := by
      rw [map_mul, aeval_X]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hP) (I.mul_mem_left _ (hτ v))

private theorem eval_congr_vars {σ : Type*} {A : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun s hs _ ↦ by simpa using h s hs) rfl

private theorem e_ge_four {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : 4 ≤ e.val := by
  rcases he with rfl | rfl | rfl <;> decide

/-- **Upper-face substitutions of edge content.** For `e ∈ {4, 5, 6}`, `p ≠ 0` and content `A`
free of `X_e` and `X₇`, over an infinite field: `prodUpper A (edgeVector e p) i` vanishes iff `A`
lies in the ideal spanned by the collision forms `X_t + p X_s` of upper face `i`. -/
theorem prodUpper_edge_eq_zero_iff [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {p : K} (hp : p ≠ 0) {A : MvPolynomial (Fin 8) K} (heA : e ∉ A.vars)
    (h7 : (7 : Fin 8) ∉ A.vars) (i : Fin 4) :
    prodUpper A (edgeVector e p) i = 0 ↔ A ∈ Ideal.span (collisionForms e p i) := by
  classical
  set σ := upperSub (edgeVector e (K := K) p) i with hσdef
  set I := Ideal.span (collisionForms e p i)
  have hσ : ∀ v, v ≠ 7 → σ v = C (edgeScale p v) * X (edgeCoord e i v) :=
    fun v hv ↦ upperSub_edge he p i hv
  have he4 := e_ge_four he
  have hpair : ∀ st ∈ collisionPairs e i, st.1.val < 4 ∧ 4 ≤ st.2.val ∧ st.2 ≠ 7 ∧ st.2 ≠ e ∧
      edgeCoord e i st.1 = edgeCoord e i st.2 := fun st h ↦ (mem_filter.mp h).2
  have hs7 : ∀ s : Fin 8, s.val < 4 → s ≠ 7 := fun s hs h ↦ by subst h; simp at hs
  -- each collision form is killed
  have hgen : ∀ st ∈ collisionPairs e i, aeval σ (X st.2 + C p * X st.1) = 0 := by
    intro st hst
    obtain ⟨h1, h2, h3, -, h5⟩ := hpair st hst
    rw [map_add, map_mul, aeval_X, aeval_X, aeval_C, hσ _ h3, hσ _ (hs7 _ h1), h5]
    simp only [edgeScale, h1, ↓reduceIte, show ¬ st.2.val < 4 by omega, algebraMap_eq, C_1,
      map_neg]
    ring
  constructor
  swap
  · intro hA
    have hle : I ≤ RingHom.ker (aeval σ : MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨st, hst, rfl⟩
      exact (RingHom.mem_ker).mpr (hgen st hst)
    exact (RingHom.mem_ker).mp (hle hA)
  intro h0
  -- the identifying substitution
  let τ : Fin 8 → MvPolynomial (Fin 8) K := fun v ↦
    if hv : ∃ s, (s, v) ∈ collisionPairs e i then -(C p * X (Classical.choose hv)) else X v
  have hτI : ∀ v, X v - τ v ∈ I := by
    intro v
    by_cases hv : ∃ s, (s, v) ∈ collisionPairs e i
    · simp only [τ, hv, dite_true, sub_neg_eq_add]
      exact Ideal.subset_span ⟨(Classical.choose hv, v), Classical.choose_spec hv, rfl⟩
    · simp only [τ, hv, dite_false, sub_self]
      exact I.zero_mem
  have hστ : (fun v ↦ aeval σ (τ v)) = σ := by
    funext v
    by_cases hv : ∃ s, (s, v) ∈ collisionPairs e i
    · simp only [τ, hv, dite_true]
      obtain ⟨h1, h2, h3, -, h5⟩ := hpair _ (Classical.choose_spec hv)
      simp only at h1 h2 h3 h5
      rw [map_neg, map_mul, aeval_C, aeval_X, hσ _ (hs7 _ h1), hσ v h3, h5]
      simp only [edgeScale, h1, ↓reduceIte, show ¬ v.val < 4 by omega, algebraMap_eq, C_1]
      rw [map_neg]
      ring
    · simp only [τ, hv, dite_false, aeval_X]
  set B := aeval τ A with hB
  have hBσ : aeval σ B = aeval σ A := by
    rw [hB, ← AlgHom.comp_apply, comp_aeval, hστ]
  -- the good slots
  let good : Fin 8 → Prop := fun v ↦ v ≠ 7 ∧ v ≠ e ∧ ∀ s, (s, v) ∉ collisionPairs e i
  have hvarsB : ∀ v ∈ B.vars, good v := by
    intro v hv
    rw [hB, aeval_eq_bind₁] at hv
    obtain ⟨w, hw, hvw⟩ := mem_biUnion.mp (vars_bind₁ _ _ hv)
    have hw7 : w ≠ 7 := fun h ↦ h7 (h ▸ hw)
    have hwe : w ≠ e := fun h ↦ heA (h ▸ hw)
    by_cases hc : ∃ s, (s, w) ∈ collisionPairs e i
    · simp only [τ, hc, dite_true, vars_neg, vars_C_mul _ hp, vars_X, mem_singleton] at hvw
      subst hvw
      obtain ⟨h1, -⟩ := hpair _ (Classical.choose_spec hc)
      simp only at h1
      refine ⟨hs7 _ h1, fun h ↦ by rw [h] at h1; omega, fun s hs ↦ ?_⟩
      have := (hpair _ hs).2.1
      simp only at this
      omega
    · simp only [τ, hc, dite_false, vars_X, mem_singleton] at hvw
      subst hvw
      exact ⟨hw7, hwe, fun s hs ↦ hc ⟨s, hs⟩⟩
  have hB0 : B = 0 := by
    apply MvPolynomial.funext
    intro f
    rw [map_zero]
    let z : Fin 11 → K := fun j ↦
      if h : ∃ v, good v ∧ edgeCoord e i v = j then f (Classical.choose h) /
        edgeScale p (Classical.choose h) else 0
    have hz : ∀ v, good v → eval z (σ v) = f v := by
      intro v hv
      have hex : ∃ w, good w ∧ edgeCoord e i w = edgeCoord e i v := ⟨v, hv, rfl⟩
      obtain ⟨hw, hwv⟩ := Classical.choose_spec hex
      have heq : Classical.choose hex = v :=
        edgeCoord_injOn he i _ _ hw.1 hv.1 hw.2.1 hv.2.1 hw.2.2 hv.2.2 hwv
      have hc : edgeScale p v ≠ 0 := by
        unfold edgeScale; split_ifs
        · exact one_ne_zero
        · exact neg_ne_zero.mpr hp
      rw [hσ v hv.1, map_mul, eval_C, eval_X]
      simp only [z, hex, dite_true, heq]
      field_simp
    have h1 : eval z (aeval σ B) = 0 := by
      rw [hBσ]; change eval z (prodUpper A (edgeVector e p) i) = 0; rw [h0, map_zero]
    rw [OddSupportComplete.eval_aeval_eq] at h1
    rw [← h1]
    exact eval_congr_vars fun v hv ↦ (hz v (hvarsB v hv)).symm
  have hAB := sub_aeval_mem hτI A
  rw [← hB, hB0, sub_zero] at hAB
  exact hAB

/-- **Generic agreement of edge content through the collision ideals.** For `e ∈ {4, 5, 6}`,
`p ≠ 0` and multiaffine content `A` free of `X_e` and `X₇`, over an infinite field:
`A * bareEdge e p` generically agrees iff `A ≠ 0` and `A` lies in none of the four collision
ideals. -/
theorem genericAgree_edge_product_iff_collision [Infinite K] {e : Fin 8}
    (he : e = 4 ∨ e = 5 ∨ e = 6) {p : K} (hp : p ≠ 0) {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (heA : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars) :
    GenericAgree (evalP (A * bareEdge e p)) ↔
      A ≠ 0 ∧ ∀ i, A ∉ Ideal.span (collisionForms e p i) := by
  rw [genericAgree_edge_product_iff he p hA heA h7]
  simp only [ne_eq, prodUpper_edge_eq_zero_iff he hp heA h7]

end

end IntegrableSystems.CubeType.MixedEdgeCollision
