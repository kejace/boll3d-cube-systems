module

public import IntegrableSystems.Classification.CubeTypeConfluentSBKP

/-!
# Lattice translations preserve generic agreement; the confluent rule agrees generically

For a cube rule `Q₀` and `a ∈ K` the **lattice translation** is
`latShift a Q₀ f = Q₀ (f_v + a·|v|)`, `|v|` the lattice weight of the vertex (`wtK`). It is a
slot-dependent shift, not a common Möbius map. On the four-cube it corresponds to the
non-autonomous point transformation `x(n) ↦ x(n) + a(n₁ + n₂ + n₃ + n₄)`: on a three-face with base
level `k` the shift is `a(k + |v|)`, and translation invariance of `Q₀` removes the base part.

* `TranslInv`: `Q₀ (f + t) = Q₀ f`.
* `slope_latShift`, `solve_latShift`: face formulas.
* `shiftInit`: the shifted initial data; `regular_agree_of_shiftInit`.
* `genericAgree_latShift_iff`: for multiaffine translation-invariant `Q₀` over an infinite field,
  `GenericAgree (latShift a Q₀) ↔ GenericAgree Q₀`.
* `genericAgree_sBKPc`: **the confluent rule agrees generically** for every `c`, characteristic `0`
  (it is `latShift (c/2) schwarzianBKP`); `sBKPc_cross_identities`: `regPoly ≠ 0` and the three
  cleared cross polynomials vanish identically (via `genericAgree_iff`).

Scope: generic agreement in the sense of `GenericAgree` only. Not a classification, not
O2-complete, no BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConfluentSBKP

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- **Lattice translation** of a cube rule: `f ↦ Q₀ (f_v + a·|v|)`. -/
def latShift (a : K) (Q : (Fin 8 → K) → K) : (Fin 8 → K) → K :=
  fun f ↦ Q (fun v ↦ f v + a * wtK K v)

/-- Invariance under the common translation. -/
def TranslInv (Q : (Fin 8 → K) → K) : Prop := ∀ (f : Fin 8 → K) (t : K), Q (fun v ↦ f v + t) = Q f

theorem latShift_latShift (a b : K) (Q : (Fin 8 → K) → K) :
    latShift a (latShift b Q) = latShift (a + b) Q := by
  funext f
  simp only [latShift]
  congr 1
  funext v
  ring

theorem latShift_zero (Q : (Fin 8 → K) → K) : latShift 0 Q = Q := by
  funext f
  simp [latShift]

theorem translInv_latShift {Q : (Fin 8 → K) → K} (hT : TranslInv Q) (a : K) :
    TranslInv (latShift a Q) := by
  intro f t
  simp only [latShift]
  rw [← hT (fun v ↦ f v + a * wtK K v) t]
  congr 1
  funext v
  ring

theorem multiAffine_latShift {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (a : K) :
    MultiAffine (latShift a Q) := by
  intro f i y
  simp only [latShift]
  have e : ∀ s : K, (fun v ↦ update f i s v + a * wtK K v) =
      update (fun v ↦ f v + a * wtK K v) i (s + a * wtK K i) := by
    intro s
    funext v
    by_cases hv : v = i
    · subst hv; simp
    · simp [hv]
  rw [e, e, e, hQ _ i (y + _), hQ _ i (0 + _), hQ _ i (1 + _)]
  ring

/-- The face identity: shifting a face by `a·|v| + k·a` is the face shifted slotwise. -/
private theorem latShift_update {Q : (Fin 8 → K) → K} (hT : TranslInv Q) (a k : K)
    {F F' : Fin 8 → K} (hF : ∀ i, i ≠ 7 → F' i = F i + a * wtK K i + k * a) (y : K) :
    latShift a Q (update F 7 y) = Q (update F' 7 (y + (k + 3) * a)) := by
  simp only [latShift]
  rw [← hT _ (k * a)]
  congr 1
  funext i
  by_cases hi : i = 7
  · subst hi; simp [wtK]; ring
  · simp [hi, hF i hi]

/-- Slopes of a lattice translation. -/
theorem slope_latShift {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hT : TranslInv Q) (a k : K)
    {F F' : Fin 8 → K} (hF : ∀ i, i ≠ 7 → F' i = F i + a * wtK K i + k * a) :
    slope (latShift a Q) F = slope Q F' := by
  simp only [slope]
  rw [latShift_update hT a k hF, latShift_update hT a k hF, hQ F' 7 (1 + _), hQ F' 7 (0 + _)]
  ring

/-- Solved values of a lattice translation: shifted by `(k + 3)·a`. -/
theorem solve_latShift {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hT : TranslInv Q) (a k : K)
    {F F' : Fin 8 → K} (hF : ∀ i, i ≠ 7 → F' i = F i + a * wtK K i + k * a)
    (hs : slope Q F' ≠ 0) :
    solve (latShift a Q) F = solve Q F' - (k + 3) * a := by
  rw [solve, solve, slope_latShift hQ hT a k hF, latShift_update hT a k hF, hQ F' 7 (0 + _)]
  unfold slope at hs ⊢
  field_simp
  ring

/-- The lattice-shifted initial data: `x_n + a·|n|`. -/
def shiftInit (a : K) (v : Initial K) : Initial K :=
  ⟨v.x, v.x₁ + a, v.x₂ + a, v.x₃ + a, v.x₄ + a, v.x₁₂ + 2 * a, v.x₁₃ + 2 * a, v.x₁₄ + 2 * a,
    v.x₂₃ + 2 * a, v.x₂₄ + 2 * a, v.x₃₄ + 2 * a⟩

/-- **Pointwise transfer**: regularity and agreement of `Q₀` at the shifted data give regularity
and agreement of the lattice translation at the original data. -/
theorem regular_agree_of_shiftInit {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (hT : TranslInv Q) (a : K) (v : Initial K)
    (hreg : (shiftInit a v).EightSlopeRegular Q) (hag : (shiftInit a v).Agree Q) :
    v.EightSlopeRegular (latShift a Q) ∧ v.Agree (latShift a Q) := by
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hreg
  set w := shiftInit a v with hw
  -- lower faces, `k = 0`
  have L : ∀ (F F' : Fin 8 → K), (∀ i, i ≠ 7 → F' i = F i + a * wtK K i + 0 * a) →
      slope Q F' ≠ 0 → slope (latShift a Q) F = slope Q F' ∧
        solve (latShift a Q) F = solve Q F' - 3 * a := by
    intro F F' hF hs
    refine ⟨slope_latShift hQ hT a 0 hF, ?_⟩
    rw [solve_latShift hQ hT a 0 hF hs]
    ring
  have h123 := L v.faceLower₁₂₃ w.faceLower₁₂₃ (by
    intro i hi; fin_cases i <;> (try exact absurd rfl hi) <;> simp [Initial.faceLower₁₂₃, face, hw, shiftInit, wtK] <;> ring) l1
  have h124 := L v.faceLower₁₂₄ w.faceLower₁₂₄ (by
    intro i hi; fin_cases i <;> (try exact absurd rfl hi) <;> simp [Initial.faceLower₁₂₄, face, hw, shiftInit, wtK] <;> ring) l2
  have h134 := L v.faceLower₁₃₄ w.faceLower₁₃₄ (by
    intro i hi; fin_cases i <;> (try exact absurd rfl hi) <;> simp [Initial.faceLower₁₃₄, face, hw, shiftInit, wtK] <;> ring) l3
  have h234 := L v.faceLower₂₃₄ w.faceLower₂₃₄ (by
    intro i hi; fin_cases i <;> (try exact absurd rfl hi) <;> simp [Initial.faceLower₂₃₄, face, hw, shiftInit, wtK] <;> ring) l4
  -- upper faces, `k = 1`
  have U : ∀ (F F' : Fin 8 → K), (∀ i, i ≠ 7 → F' i = F i + a * wtK K i + 1 * a) →
      slope Q F' ≠ 0 → slope (latShift a Q) F = slope Q F' ∧
        solve (latShift a Q) F = solve Q F' - 4 * a := by
    intro F F' hF hs
    refine ⟨slope_latShift hQ hT a 1 hF, ?_⟩
    rw [solve_latShift hQ hT a 1 hF hs]
    ring
  have x123 : v.x₁₂₃ (latShift a Q) = w.x₁₂₃ Q - 3 * a := h123.2
  have x124 : v.x₁₂₄ (latShift a Q) = w.x₁₂₄ Q - 3 * a := h124.2
  have x134 : v.x₁₃₄ (latShift a Q) = w.x₁₃₄ Q - 3 * a := h134.2
  have x234 : v.x₂₃₄ (latShift a Q) = w.x₂₃₄ Q - 3 * a := h234.2
  have g1 := U (v.faceUpper₁ (latShift a Q)) (w.faceUpper₁ Q) (by
    intro i hi; fin_cases i <;> (try exact absurd rfl hi) <;>
      simp [Initial.faceUpper₁, face, hw, shiftInit, wtK, x123, x124, x134] <;> ring) u1
  have g2 := U (v.faceUpper₂ (latShift a Q)) (w.faceUpper₂ Q) (by
    intro i hi; fin_cases i <;> (try exact absurd rfl hi) <;>
      simp [Initial.faceUpper₂, face, hw, shiftInit, wtK, x123, x124, x234] <;> ring) u2
  have g3 := U (v.faceUpper₃ (latShift a Q)) (w.faceUpper₃ Q) (by
    intro i hi; fin_cases i <;> (try exact absurd rfl hi) <;>
      simp [Initial.faceUpper₃, face, hw, shiftInit, wtK, x123, x134, x234] <;> ring) u3
  have g4 := U (v.faceUpper₄ (latShift a Q)) (w.faceUpper₄ Q) (by
    intro i hi; fin_cases i <;> (try exact absurd rfl hi) <;>
      simp [Initial.faceUpper₄, face, hw, shiftInit, wtK, x124, x134, x234] <;> ring) u4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · beta_reduce; rw [h123.1]; exact l1
  · beta_reduce; rw [h124.1]; exact l2
  · beta_reduce; rw [h134.1]; exact l3
  · beta_reduce; rw [h234.1]; exact l4
  · beta_reduce; rw [g1.1]; exact u1
  · beta_reduce; rw [g2.1]; exact u2
  · beta_reduce; rw [g3.1]; exact u3
  · beta_reduce; rw [g4.1]; exact u4
  · obtain ⟨e2, e3, e4⟩ := hag
    simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄] at e2 e3 e4 ⊢
    exact ⟨by rw [g1.2, g2.2, e2], by rw [g1.2, g3.2, e3], by rw [g1.2, g4.2, e4]⟩

/-- The lattice level of the eleven initial values. -/
def lvl11 (K : Type*) [Field K] : Fin 11 → K := ![0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]

theorem initialOfCoords_shift (a : K) (z : Fin 11 → K) :
    initialOfCoords (fun i ↦ z i + a * lvl11 K i) = shiftInit a (initialOfCoords z) := by
  simp only [initialOfCoords, shiftInit, lvl11]
  congr 1 <;> simp <;> ring

/-- **Lattice translations transport generic agreement** (one direction). -/
theorem genericAgree_latShift [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (hT : TranslInv Q) (a : K) (h : GenericAgree Q) : GenericAgree (latShift a Q) := by
  obtain ⟨g, hg, hgz⟩ := h
  set g' : MvPolynomial (Fin 11) K := aeval (fun i ↦ X i + C (a * lvl11 K i)) g with hg'
  have ev : ∀ z : Fin 11 → K, eval z g' = eval (fun i ↦ z i + a * lvl11 K i) g := by
    intro z
    rw [hg', eval_aeval_eq]
    simp only [map_add, eval_X, eval_C]
  refine ⟨g', fun h0 ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hg
    have := ev (fun i ↦ z₀ i - a * lvl11 K i)
    rw [h0, map_zero] at this
    apply hz₀
    rw [this.trans (congrArg (fun y ↦ eval y g) (funext fun i ↦ by ring))]
  · rw [ev] at hz
    obtain ⟨hr, ha⟩ := hgz _ hz
    rw [initialOfCoords_shift] at hr ha
    exact regular_agree_of_shiftInit hQ hT a _ hr ha

/-- **Lattice translations preserve and reflect generic agreement** for multiaffine,
translation-invariant rules over an infinite field. -/
theorem genericAgree_latShift_iff [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (hT : TranslInv Q) (a : K) : GenericAgree (latShift a Q) ↔ GenericAgree Q := by
  refine ⟨fun h ↦ ?_, genericAgree_latShift hQ hT a⟩
  have := genericAgree_latShift (multiAffine_latShift hQ a) (translInv_latShift hT a) (-a) h
  rwa [latShift_latShift, neg_add_cancel, latShift_zero] at this

theorem translInv_schwarzianBKP : TranslInv (schwarzianBKP (K := K)) := by
  intro f t
  simp only [schwarzianBKP]
  ring

/-- The confluent rule is the lattice translation of Schwarzian BKP by `c/2`. -/
theorem evalP_sBKPc_eq_latShift (h2 : (2 : K) ≠ 0) (c : K) :
    evalP (sBKPc c) = latShift (c / 2) schwarzianBKP := by
  rw [evalP_sBKPc h2]
  rfl

/-- **Generic agreement of the confluent Schwarzian BKP rule**, every `c`, characteristic `0`. -/
theorem genericAgree_sBKPc [CharZero K] (c : K) : GenericAgree (evalP (sBKPc c)) := by
  rw [evalP_sBKPc_eq_latShift two_ne_zero]
  exact genericAgree_latShift schwarzianBKP_multiAffine translInv_schwarzianBKP _
    Symmetry.genericAgree_schwarzianBKP

/-- **The cross identities of the confluent rule**: the regularity polynomial is nonzero and the
three cleared cross polynomials vanish identically (characteristic `0`). -/
theorem sBKPc_cross_identities [CharZero K] (c : K) :
    regPoly (evalP (sBKPc c)) ≠ 0 ∧ crossPoly (evalP (sBKPc c)) 0 1 = 0 ∧
      crossPoly (evalP (sBKPc c)) 0 2 = 0 ∧ crossPoly (evalP (sBKPc c)) 0 3 = 0 :=
  (genericAgree_iff (multiAffine_evalP (polyMA_sBKPc c))).mp (genericAgree_sBKPc c)

end

end IntegrableSystems.CubeType.ConfluentSBKP
