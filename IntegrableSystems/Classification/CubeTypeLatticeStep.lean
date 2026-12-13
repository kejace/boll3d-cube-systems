module

public import IntegrableSystems.Classification.CubeTypeTorusTwist

/-!
# Lattice point transformations by an affine map preserve generic agreement

Let `g(x) = μ x + t` (`μ ≠ 0`) and let `g^k(x) = μ^k x + t (1 + μ + ⋯ + μ^{k-1})` be its powers
(`affPow`). The **lattice transform** of a cube rule `Q` by `g` is
`latticeAct μ t Q (f) = Q (g^{|v|} f_v)`, with `|v|` the local vertex weight
`vertexWt = (0, 1, 1, 1, 2, 2, 2, 3)`. It is the restriction to one cube of the lattice point
transformation `x_n ↦ g^{|n|}(x_n)` on `ℤ⁴`. If `Q ∘ g = κ Q` (common invariance up to a scalar
`κ ≠ 0`), the transformed system on `ℤ⁴` is again autonomous, and
`genericAgree_latticeAct_iff` proves that generic agreement is preserved and reflected.

* `affPow`, `affPow_succ`, `affPow_inj`; `vertexWt`; `latticeAct`, `multiAffine_latticeAct`.
* `latticeData_good`: the data map `w ↦ (g^{|u|} w_u)` carries the regular agreeing data of
  `latticeAct μ t Q` to those of `Q` (both directions).
* `genericAgree_iff_of_affineCoords`: generic agreement transported along an invertible affine
  change of the eleven coordinates.
* `genericAgree_latticeAct_iff` (main theorem, infinite `K`).
* Special cases: `latticeAct_zero` (`t = 0` is the lattice torus `twist (weightChar μ)`),
  `latticeAct_one` (`μ = 1` is the lattice translation `f_v ↦ f_v + t |v|`), and
  `latticeAct_neg_one_zero` (`g = -1` is the declared checkerboard twist).

Scope: a GA symmetry of rules with an affine common symmetry. It generalizes
`genericAgree_torusTwist_iff` (homogeneous rules, `t = 0`) and covers lattice translations of
translation-invariant rules and finite-order affine `g`. Non-affine Möbius `g` are not covered
here (every Möbius map is conjugate to an affine one by a common Möbius map). No classification,
no O2 or BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

variable {K : Type*} [Field K]

/-! ## Powers of an affine map and the lattice transform -/

/-- The `k`-th power of the affine map `x ↦ μ x + t`. -/
def affPow (μ t : K) (k : ℕ) (x : K) : K := μ ^ k * x + t * ∑ i ∈ range k, μ ^ i

@[simp] theorem affPow_zero (μ t x : K) : affPow μ t 0 x = x := by simp [affPow]

/-- `g ∘ g^k = g^{k+1}`. -/
theorem affPow_succ (μ t : K) (k : ℕ) (x : K) :
    μ * affPow μ t k x + t = affPow μ t (k + 1) x := by
  simp only [affPow, Finset.sum_range_succ', pow_succ, ← Finset.sum_mul, pow_zero]
  ring

theorem affPow_inj {μ : K} (hμ : μ ≠ 0) (t : K) (k : ℕ) {x y : K} :
    affPow μ t k x = affPow μ t k y ↔ x = y := by
  simp [affPow, pow_ne_zero k hμ]

/-- The local vertex weight `|v|` in the weight order `000, 100, 010, 001, 110, 101, 011, 111`. -/
def vertexWt : Fin 8 → ℕ := ![0, 1, 1, 1, 2, 2, 2, 3]

/-- **The lattice transform** of a cube rule by the affine map `g(x) = μ x + t`:
`f ↦ Q (g^{|v|} f_v)`. -/
def latticeAct (μ t : K) (Q : (Fin 8 → K) → K) : (Fin 8 → K) → K :=
  fun f ↦ Q fun v ↦ affPow μ t (vertexWt v) (f v)

private theorem lattice_update (μ t : K) (f : Fin 8 → K) (i : Fin 8) (y : K) :
    (fun v ↦ affPow μ t (vertexWt v) (update f i y v)) =
      update (fun v ↦ affPow μ t (vertexWt v) (f v)) i (affPow μ t (vertexWt i) y) := by
  funext v
  rcases eq_or_ne v i with rfl | h
  · simp
  · simp [update_of_ne h]

/-- The lattice transform of a multi-affine rule is multi-affine. -/
theorem multiAffine_latticeAct (μ t : K) {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) :
    MultiAffine (latticeAct μ t Q) := by
  intro f i y
  set F : Fin 8 → K := fun v ↦ affPow μ t (vertexWt v) (f v)
  have key : ∀ z, latticeAct μ t Q (update f i z) =
      Q (update F i 0) + affPow μ t (vertexWt i) z * (Q (update F i 1) - Q (update F i 0)) := by
    intro z
    simp only [latticeAct]
    rw [lattice_update, hQ]
  rw [key, key, key]
  simp only [affPow]
  ring

/-! ## The face identities -/

section Faces

variable {μ t : K} {Q : (Fin 8 → K) → K}

/-- A lower cube sees the transformed rule with the weights `0, 1, 2, 3`. -/
theorem latticeAct_lower (a b c d e f g y : K) :
    latticeAct μ t Q (update (face a b c d e f g) 7 y) =
      Q (update (face (affPow μ t 0 a) (affPow μ t 1 b) (affPow μ t 1 c) (affPow μ t 1 d)
        (affPow μ t 2 e) (affPow μ t 2 f) (affPow μ t 2 g)) 7 (affPow μ t 3 y)) := by
  simp only [latticeAct]
  congr 1
  funext j
  fin_cases j <;> simp [face, update, vertexWt]

/-- An upper cube sees the transformed rule with the weights `1, 2, 3, 4`; the common
invariance `Q ∘ g = κ Q` brings it back to the weights `0, 1, 2, 3`. -/
theorem latticeAct_upper {κ : K} (hinv : ∀ f, Q (fun v ↦ μ * f v + t) = κ * Q f)
    (a b c d e f g y : K) :
    Q (update (face (affPow μ t 1 a) (affPow μ t 2 b) (affPow μ t 2 c) (affPow μ t 2 d)
        (affPow μ t 3 e) (affPow μ t 3 f) (affPow μ t 3 g)) 7 (affPow μ t 4 y)) =
      κ * latticeAct μ t Q (update (face a b c d e f g) 7 y) := by
  simp only [latticeAct]
  rw [← hinv]
  congr 1
  funext j
  fin_cases j <;> simp [face, update, vertexWt, ← affPow_succ]

/-- Slope and solved value along a line on which `R` is `Q` after an affine change of the last
argument. -/
theorem slope_solve_of_line {R : (Fin 8 → K) → K} (hQ : MultiAffine Q) {F G : Fin 8 → K}
    {κ : K} {k : ℕ}
    (h : ∀ y, R (update F 7 y) = κ * Q (update G 7 (affPow μ t k y))) :
    slope R F = κ * μ ^ k * slope Q G ∧
      (slope Q G ≠ 0 → κ ≠ 0 → μ ≠ 0 → affPow μ t k (solve R F) = solve Q G) := by
  have hl : ∀ y, R (update F 7 y) = κ * (Q (update G 7 0) + affPow μ t k y * slope Q G) := by
    intro y
    rw [h, hQ G 7]
    rfl
  have hs : slope R F = κ * μ ^ k * slope Q G := by
    rw [slope, hl, hl]
    simp only [affPow]
    ring
  refine ⟨hs, fun hG hκ hμ ↦ ?_⟩
  have hk : μ ^ k ≠ 0 := pow_ne_zero k hμ
  rw [solve, solve, hs, hl]
  simp only [affPow]
  field_simp
  ring

end Faces

/-! ## The data map -/

/-- The data map `w_u ↦ g^{|u|}(w_u)` on the eleven initial values. -/
def latticeData (μ t : K) (w : Initial K) : Initial K :=
  ⟨affPow μ t 0 w.x, affPow μ t 1 w.x₁, affPow μ t 1 w.x₂, affPow μ t 1 w.x₃, affPow μ t 1 w.x₄,
    affPow μ t 2 w.x₁₂, affPow μ t 2 w.x₁₃, affPow μ t 2 w.x₁₄, affPow μ t 2 w.x₂₃,
    affPow μ t 2 w.x₂₄, affPow μ t 2 w.x₃₄⟩

/-- **The data map carries good data of the lattice transform to good data of `Q`**, and back. -/
theorem latticeData_good {μ t κ : K} (hμ : μ ≠ 0) (hκ : κ ≠ 0) {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hinv : ∀ f, Q (fun v ↦ μ * f v + t) = κ * Q f) (w : Initial K) :
    (w.EightSlopeRegular (latticeAct μ t Q) ∧ w.Agree (latticeAct μ t Q)) ↔
      ((latticeData μ t w).EightSlopeRegular Q ∧ (latticeData μ t w).Agree Q) := by
  set R := latticeAct μ t Q
  set v := latticeData μ t w
  have L1 := slope_solve_of_line (R := R) (F := w.faceLower₁₂₃) (G := v.faceLower₁₂₃) (κ := 1)
    (k := 3) hQ fun y ↦ by rw [one_mul]; exact latticeAct_lower _ _ _ _ _ _ _ _
  have L2 := slope_solve_of_line (R := R) (F := w.faceLower₁₂₄) (G := v.faceLower₁₂₄) (κ := 1)
    (k := 3) hQ fun y ↦ by rw [one_mul]; exact latticeAct_lower _ _ _ _ _ _ _ _
  have L3 := slope_solve_of_line (R := R) (F := w.faceLower₁₃₄) (G := v.faceLower₁₃₄) (κ := 1)
    (k := 3) hQ fun y ↦ by rw [one_mul]; exact latticeAct_lower _ _ _ _ _ _ _ _
  have L4 := slope_solve_of_line (R := R) (F := w.faceLower₂₃₄) (G := v.faceLower₂₃₄) (κ := 1)
    (k := 3) hQ fun y ↦ by rw [one_mul]; exact latticeAct_lower _ _ _ _ _ _ _ _
  have h3 : (1 : K) * μ ^ 3 ≠ 0 := by rw [one_mul]; exact pow_ne_zero 3 hμ
  by_cases hlow : slope Q v.faceLower₁₂₃ ≠ 0 ∧ slope Q v.faceLower₁₂₄ ≠ 0 ∧
      slope Q v.faceLower₁₃₄ ≠ 0 ∧ slope Q v.faceLower₂₃₄ ≠ 0
  · obtain ⟨h1, h2, h3', h4l⟩ := hlow
    have e123 : affPow μ t 3 (w.x₁₂₃ R) = v.x₁₂₃ Q := L1.2 h1 one_ne_zero hμ
    have e124 : affPow μ t 3 (w.x₁₂₄ R) = v.x₁₂₄ Q := L2.2 h2 one_ne_zero hμ
    have e134 : affPow μ t 3 (w.x₁₃₄ R) = v.x₁₃₄ Q := L3.2 h3' one_ne_zero hμ
    have e234 : affPow μ t 3 (w.x₂₃₄ R) = v.x₂₃₄ Q := L4.2 h4l one_ne_zero hμ
    have up : ∀ a b c d e f g y : K,
        R (update (face a b c d e f g) 7 y) =
          κ⁻¹ * Q (update (face (affPow μ t 1 a) (affPow μ t 2 b) (affPow μ t 2 c)
            (affPow μ t 2 d) (affPow μ t 3 e) (affPow μ t 3 f) (affPow μ t 3 g)) 7
              (affPow μ t 4 y)) := by
      intro a b c d e f g y
      rw [latticeAct_upper hinv, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    have U1 := slope_solve_of_line (R := R) (F := w.faceUpper₁ R) (G := v.faceUpper₁ Q)
      (κ := κ⁻¹) (k := 4) hQ fun y ↦ by
        rw [Initial.faceUpper₁, Initial.faceUpper₁, ← e123, ← e124, ← e134]; exact up ..
    have U2 := slope_solve_of_line (R := R) (F := w.faceUpper₂ R) (G := v.faceUpper₂ Q)
      (κ := κ⁻¹) (k := 4) hQ fun y ↦ by
        rw [Initial.faceUpper₂, Initial.faceUpper₂, ← e123, ← e124, ← e234]; exact up ..
    have U3 := slope_solve_of_line (R := R) (F := w.faceUpper₃ R) (G := v.faceUpper₃ Q)
      (κ := κ⁻¹) (k := 4) hQ fun y ↦ by
        rw [Initial.faceUpper₃, Initial.faceUpper₃, ← e123, ← e134, ← e234]; exact up ..
    have U4 := slope_solve_of_line (R := R) (F := w.faceUpper₄ R) (G := v.faceUpper₄ Q)
      (κ := κ⁻¹) (k := 4) hQ fun y ↦ by
        rw [Initial.faceUpper₄, Initial.faceUpper₄, ← e124, ← e134, ← e234]; exact up ..
    have h4 : κ⁻¹ * μ ^ 4 ≠ 0 := mul_ne_zero (inv_ne_zero hκ) (pow_ne_zero 4 hμ)
    have hκi : κ⁻¹ ≠ 0 := inv_ne_zero hκ
    constructor
    · rintro ⟨⟨-, -, -, -, s1, s2, s3, s4⟩, a2, a3, a4⟩
      have hs1 : slope Q (v.faceUpper₁ Q) ≠ 0 := fun h0 ↦ s1 (by rw [U1.1, h0, mul_zero])
      have hs2 : slope Q (v.faceUpper₂ Q) ≠ 0 := fun h0 ↦ s2 (by rw [U2.1, h0, mul_zero])
      have hs3 : slope Q (v.faceUpper₃ Q) ≠ 0 := fun h0 ↦ s3 (by rw [U3.1, h0, mul_zero])
      have hs4 : slope Q (v.faceUpper₄ Q) ≠ 0 := fun h0 ↦ s4 (by rw [U4.1, h0, mul_zero])
      refine ⟨⟨h1, h2, h3', h4l, hs1, hs2, hs3, hs4⟩, ?_, ?_, ?_⟩
      · rw [Initial.top₁, Initial.top₂, ← U1.2 hs1 hκi hμ, ← U2.2 hs2 hκi hμ]
        exact congrArg _ a2
      · rw [Initial.top₁, Initial.top₃, ← U1.2 hs1 hκi hμ, ← U3.2 hs3 hκi hμ]
        exact congrArg _ a3
      · rw [Initial.top₁, Initial.top₄, ← U1.2 hs1 hκi hμ, ← U4.2 hs4 hκi hμ]
        exact congrArg _ a4
    · rintro ⟨⟨-, -, -, -, s1, s2, s3, s4⟩, a2, a3, a4⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · dsimp only; rw [L1.1]; exact mul_ne_zero h3 h1
      · dsimp only; rw [L2.1]; exact mul_ne_zero h3 h2
      · dsimp only; rw [L3.1]; exact mul_ne_zero h3 h3'
      · dsimp only; rw [L4.1]; exact mul_ne_zero h3 h4l
      · dsimp only; rw [U1.1]; exact mul_ne_zero h4 s1
      · dsimp only; rw [U2.1]; exact mul_ne_zero h4 s2
      · dsimp only; rw [U3.1]; exact mul_ne_zero h4 s3
      · dsimp only; rw [U4.1]; exact mul_ne_zero h4 s4
      · rw [Initial.top₁, Initial.top₂, ← U1.2 s1 hκi hμ, ← U2.2 s2 hκi hμ] at a2
        exact (affPow_inj hμ t 4).mp a2
      · rw [Initial.top₁, Initial.top₃, ← U1.2 s1 hκi hμ, ← U3.2 s3 hκi hμ] at a3
        exact (affPow_inj hμ t 4).mp a3
      · rw [Initial.top₁, Initial.top₄, ← U1.2 s1 hκi hμ, ← U4.2 s4 hκi hμ] at a4
        exact (affPow_inj hμ t 4).mp a4
  · have hR : ¬ w.EightSlopeRegular R := by
      rintro ⟨s1, s2, s3, s4, -⟩
      refine hlow ⟨fun h0 ↦ s1 ?_, fun h0 ↦ s2 ?_, fun h0 ↦ s3 ?_, fun h0 ↦ s4 ?_⟩
      · rw [L1.1, h0, mul_zero]
      · rw [L2.1, h0, mul_zero]
      · rw [L3.1, h0, mul_zero]
      · rw [L4.1, h0, mul_zero]
    have hQv : ¬ v.EightSlopeRegular Q := by
      rintro ⟨s1, s2, s3, s4, -⟩
      exact hlow ⟨s1, s2, s3, s4⟩
    exact ⟨fun h ↦ absurd h.1 hR, fun h ↦ absurd h.1 hQv⟩

/-! ## Generic agreement along an affine change of coordinates -/

/-- The coordinate weights `|u|` of the eleven initial values. -/
def coordWt : Fin 11 → ℕ := ![0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]

theorem latticeData_initialOfCoords (μ t : K) (z : Fin 11 → K) :
    latticeData μ t (initialOfCoords z) =
      initialOfCoords fun k ↦ μ ^ coordWt k * z k + t * ∑ i ∈ range (coordWt k), μ ^ i :=
  rfl

private theorem eval_bind₁_affine (c e z : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    eval z (bind₁ (fun k ↦ C (c k) * X k + C (e k)) p) = eval (fun k ↦ c k * z k + e k) p := by
  rw [show MvPolynomial.eval z = eval₂Hom (RingHom.id K) z from rfl, eval₂Hom_bind₁]
  simp

/-- One direction of `genericAgree_iff_of_affineCoords`. -/
private theorem genericAgree_of_affineCoords [Infinite K] {Q R : (Fin 8 → K) → K}
    {c e : Fin 11 → K} (hc : ∀ k, c k ≠ 0)
    (hkey : ∀ z : Fin 11 → K, ((initialOfCoords z).EightSlopeRegular R ∧
        (initialOfCoords z).Agree R) →
      ((initialOfCoords fun k ↦ c k * z k + e k).EightSlopeRegular Q ∧
        (initialOfCoords fun k ↦ c k * z k + e k).Agree Q))
    (h : GenericAgree R) : GenericAgree Q := by
  obtain ⟨g, hg0, hgz⟩ := h
  -- the inverse substitution `z = c⁻¹ (y - e)`
  set c' : Fin 11 → K := fun k ↦ (c k)⁻¹
  set e' : Fin 11 → K := fun k ↦ -((c k)⁻¹ * e k)
  have hinv : ∀ y : Fin 11 → K, (fun k ↦ c k * (c' k * y k + e' k) + e k) = y := by
    intro y; funext k; simp only [c', e']; field_simp [hc k]; ring
  have hinv' : ∀ z : Fin 11 → K, (fun k ↦ c' k * (c k * z k + e k) + e' k) = z := by
    intro z; funext k; simp only [c', e']; field_simp [hc k]; ring
  refine ⟨bind₁ (fun k ↦ C (c' k) * X k + C (e' k)) g, fun h0 ↦ hg0 ?_, fun y hy ↦ ?_⟩
  · refine MvPolynomial.funext fun z ↦ ?_
    have := eval_bind₁_affine c' e' (fun k ↦ c k * z k + e k) g
    rw [h0, map_zero, hinv'] at this
    rw [map_zero, ← this]
  · rw [eval_bind₁_affine] at hy
    have := hkey _ (hgz _ hy)
    rwa [hinv] at this

/-- **Generic agreement along an invertible affine change of the eleven coordinates**: if the
good data of `R` at `z` are the good data of `Q` at `c z + e` (`c_k ≠ 0`), then `R` and `Q` are
generically agreeing together. -/
theorem genericAgree_iff_of_affineCoords [Infinite K] {Q R : (Fin 8 → K) → K}
    {c e : Fin 11 → K} (hc : ∀ k, c k ≠ 0)
    (hkey : ∀ z : Fin 11 → K, ((initialOfCoords z).EightSlopeRegular R ∧
        (initialOfCoords z).Agree R) ↔
      ((initialOfCoords fun k ↦ c k * z k + e k).EightSlopeRegular Q ∧
        (initialOfCoords fun k ↦ c k * z k + e k).Agree Q)) :
    GenericAgree R ↔ GenericAgree Q := by
  refine ⟨genericAgree_of_affineCoords hc fun z ↦ (hkey z).mp, fun h ↦ ?_⟩
  set c' : Fin 11 → K := fun k ↦ (c k)⁻¹
  set e' : Fin 11 → K := fun k ↦ -((c k)⁻¹ * e k)
  have hinv : ∀ y : Fin 11 → K, (fun k ↦ c k * (c' k * y k + e' k) + e k) = y := by
    intro y; funext k; simp only [c', e']; field_simp [hc k]; ring
  refine genericAgree_of_affineCoords (c := c') (e := e') (fun k ↦ inv_ne_zero (hc k))
    (fun y hy ↦ ?_) h
  rw [← hinv y] at hy
  exact (hkey _).mpr hy

/-! ## The main theorem -/

/-- **Lattice point transformations preserve and reflect generic agreement.** Over an infinite
field, let `Q` be multi-affine and invariant up to a nonzero scalar under the common affine map
`g(x) = μ x + t`, `μ ≠ 0`. Then the lattice transform `f ↦ Q (g^{|v|} f_v)` generically agrees
iff `Q` does. -/
theorem genericAgree_latticeAct_iff [Infinite K] {μ t κ : K} (hμ : μ ≠ 0) (hκ : κ ≠ 0)
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (hinv : ∀ f, Q (fun v ↦ μ * f v + t) = κ * Q f) :
    GenericAgree (latticeAct μ t Q) ↔ GenericAgree Q :=
  genericAgree_iff_of_affineCoords (fun k ↦ pow_ne_zero (coordWt k) hμ) fun z ↦ by
    rw [latticeData_good hμ hκ hQ hinv, latticeData_initialOfCoords]

/-! ## Special cases -/

/-- `t = 0`: the lattice transform is the lattice torus `twist (weightChar μ)`. -/
theorem latticeAct_zero (μ : K) (Q : (Fin 8 → K) → K) :
    latticeAct μ 0 Q = twist (weightChar μ) Q := by
  funext f
  simp only [latticeAct, twist]
  congr 1
  funext j
  fin_cases j <;> simp [affPow, weightChar, vertexWt]

/-- `μ = 1`: the lattice transform is the lattice translation `f_v ↦ f_v + t |v|`. -/
theorem latticeAct_one (t : K) (Q : (Fin 8 → K) → K) :
    latticeAct 1 t Q = fun f ↦ Q fun v ↦ f v + t * (vertexWt v : K) := by
  funext f
  simp only [latticeAct, affPow, one_pow, one_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

/-- `g = -1`: the lattice transform is the checkerboard twist of the declared relation. -/
theorem latticeAct_neg_one_zero (Q : (Fin 8 → K) → K) :
    latticeAct (-1) 0 Q = twist checkerboard Q := by
  funext f
  simp only [latticeAct, twist]
  congr 1
  funext j
  fin_cases j <;> simp [affPow, checkerboard, vertexWt]
  ring

/-- **Lattice translation of a translation-invariant rule** preserves and reflects generic
agreement (infinite `K`). -/
theorem genericAgree_latticeTranslate_iff [Infinite K] (t : K) {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hT : ∀ f, Q (fun v ↦ f v + t) = Q f) :
    GenericAgree (fun f ↦ Q fun v ↦ f v + t * (vertexWt v : K)) ↔ GenericAgree Q := by
  rw [← latticeAct_one]
  exact genericAgree_latticeAct_iff one_ne_zero one_ne_zero hQ fun f ↦ by
    rw [one_mul]; simpa only [one_mul] using hT f

end IntegrableSystems.CubeType
