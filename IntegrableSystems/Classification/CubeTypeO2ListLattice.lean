module

public import IntegrableSystems.Classification.CubeTypeO2ListPoleRich
public import IntegrableSystems.Classification.CubeTypeLatticeStep
public import IntegrableSystems.Classification.CubeTypeU0PtEquiv

/-!
# Lattice steps preserve pole-richness; `BKP_μ` and `sBKP_c`

Notes `docs/conjectures/o2-mixed-content-cover.md` §12.

* `poleRich_latticeAct`: for multi-affine `Q` with `Q(μ f + t) = κ Q(f)` (`μ, κ ≠ 0`), the lattice
  transform `latticeAct μ t Q` is pole-rich when `Q` is. Data move by `x_I ↦ g^{|I|}(x_I)` and the
  solved values by `g³`, the tops by `g⁴` (`g = affPow μ t`).
* `poleRich_BKPmu`, `poleRich_sBKPc`: the torus images `BKP_μ = twist (weightChar μ) sBKP` and the
  confluent rules `sBKP_c` are pole-rich (characteristic `0`).
* `genericAgree_cubePull_BKPmu`, `genericAgree_cubePull_sBKPc`: all their common Möbius images are
  in `ExpectedList`, hence GA.

Not claimed: Miwa_r, linear, edge quadrics, affine rules, `sBKP^γ` as polynomials, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListLattice

open Function Finset MvPolynomial
open O2MainConditional O2ListGA MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- The inverse of `affPow μ t k`. -/
def invPow (μ t : K) (k : ℕ) (y : K) : K := (y - t * ∑ i ∈ range k, μ ^ i) / μ ^ k

theorem affPow_invPow {μ : K} (hμ : μ ≠ 0) (t : K) (k : ℕ) (y : K) :
    affPow μ t k (invPow μ t k y) = y := by
  have := pow_ne_zero k hμ
  simp only [affPow, invPow]
  field_simp
  ring

/-- The datum whose lattice image is `v`. -/
def invData (μ t : K) (v : Initial K) : Initial K :=
  ⟨invPow μ t 0 v.x, invPow μ t 1 v.x₁, invPow μ t 1 v.x₂, invPow μ t 1 v.x₃, invPow μ t 1 v.x₄,
    invPow μ t 2 v.x₁₂, invPow μ t 2 v.x₁₃, invPow μ t 2 v.x₁₄, invPow μ t 2 v.x₂₃,
    invPow μ t 2 v.x₂₄, invPow μ t 2 v.x₃₄⟩

theorem latticeData_invData {μ : K} (hμ : μ ≠ 0) (t : K) (v : Initial K) :
    latticeData μ t (invData μ t v) = v := by
  simp only [latticeData, invData, affPow_invPow hμ]

/-- **Lattice steps preserve pole-richness.** -/
theorem poleRich_latticeAct {μ t κ : K} (hμ : μ ≠ 0) (hκ : κ ≠ 0) {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hinv : ∀ f, Q (fun v ↦ μ * f v + t) = κ * Q f) (h : PoleRich Q) :
    PoleRich (latticeAct μ t Q) := by
  classical
  intro S
  obtain ⟨v₀, hv₀, hS₀⟩ := h ((range 5).biUnion fun k ↦ S.image (affPow μ t k))
  set w := invData μ t v₀
  set R := latticeAct μ t Q
  have hvw : latticeData μ t w = v₀ := latticeData_invData hμ t v₀
  set v := latticeData μ t w with hvdef
  have hS : ∀ x ∈ v.poleValues Q, ∀ k < 5, ∀ s ∈ S, x ≠ affPow μ t k s := fun x hx k hk s hs he ↦
    hS₀ x (hvw ▸ hx) (mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image.mpr ⟨s, hs, he.symm⟩⟩)
  have hv : v.EightSlopeRegular Q := hvw ▸ hv₀
  obtain ⟨h1, h2, h3', h4l, s1, s2, s3, s4⟩ := hv
  have L1 := slope_solve_of_line (R := R) (F := w.faceLower₁₂₃) (G := v.faceLower₁₂₃) (κ := 1)
    (k := 3) hQ fun y ↦ by rw [one_mul]; exact latticeAct_lower _ _ _ _ _ _ _ _
  have L2 := slope_solve_of_line (R := R) (F := w.faceLower₁₂₄) (G := v.faceLower₁₂₄) (κ := 1)
    (k := 3) hQ fun y ↦ by rw [one_mul]; exact latticeAct_lower _ _ _ _ _ _ _ _
  have L3 := slope_solve_of_line (R := R) (F := w.faceLower₁₃₄) (G := v.faceLower₁₃₄) (κ := 1)
    (k := 3) hQ fun y ↦ by rw [one_mul]; exact latticeAct_lower _ _ _ _ _ _ _ _
  have L4 := slope_solve_of_line (R := R) (F := w.faceLower₂₃₄) (G := v.faceLower₂₃₄) (κ := 1)
    (k := 3) hQ fun y ↦ by rw [one_mul]; exact latticeAct_lower _ _ _ _ _ _ _ _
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
  have h3 : (1 : K) * μ ^ 3 ≠ 0 := by rw [one_mul]; exact pow_ne_zero 3 hμ
  have h4 : κ⁻¹ * μ ^ 4 ≠ 0 := mul_ne_zero (inv_ne_zero hκ) (pow_ne_zero 4 hμ)
  have hκi : κ⁻¹ ≠ 0 := inv_ne_zero hκ
  have hreg : w.EightSlopeRegular R := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [L1.1]; exact mul_ne_zero h3 h1
    · dsimp only; rw [L2.1]; exact mul_ne_zero h3 h2
    · dsimp only; rw [L3.1]; exact mul_ne_zero h3 h3'
    · dsimp only; rw [L4.1]; exact mul_ne_zero h3 h4l
    · dsimp only; rw [U1.1]; exact mul_ne_zero h4 s1
    · dsimp only; rw [U2.1]; exact mul_ne_zero h4 s2
    · dsimp only; rw [U3.1]; exact mul_ne_zero h4 s3
    · dsimp only; rw [U4.1]; exact mul_ne_zero h4 s4
  have t1 : affPow μ t 4 (w.top₁ R) = v.top₁ Q := U1.2 s1 hκi hμ
  have t2 : affPow μ t 4 (w.top₂ R) = v.top₂ Q := U2.2 s2 hκi hμ
  have t3 : affPow μ t 4 (w.top₃ R) = v.top₃ Q := U3.2 s3 hκi hμ
  have t4 : affPow μ t 4 (w.top₄ R) = v.top₄ Q := U4.2 s4 hκi hμ
  refine ⟨w, hreg, fun x hx hxS ↦ ?_⟩
  -- every value of `w` is carried by some `affPow μ t k` to a value of `v`
  have hlist : v.poleValues Q =
      [affPow μ t 0 w.x, affPow μ t 1 w.x₁, affPow μ t 1 w.x₂, affPow μ t 1 w.x₃,
        affPow μ t 1 w.x₄, affPow μ t 2 w.x₁₂, affPow μ t 2 w.x₁₃, affPow μ t 2 w.x₁₄,
        affPow μ t 2 w.x₂₃, affPow μ t 2 w.x₂₄, affPow μ t 2 w.x₃₄,
        affPow μ t 3 (w.x₁₂₃ R), affPow μ t 3 (w.x₁₂₄ R), affPow μ t 3 (w.x₁₃₄ R),
        affPow μ t 3 (w.x₂₃₄ R), affPow μ t 4 (w.top₁ R), affPow μ t 4 (w.top₂ R),
        affPow μ t 4 (w.top₃ R), affPow μ t 4 (w.top₄ R)] := by
    rw [e123, e124, e134, e234, t1, t2, t3, t4]; rfl
  have key : ∃ k < 5, affPow μ t k x ∈ v.poleValues Q := by
    rw [hlist]
    simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨3, by norm_num, by simp⟩
    · exact ⟨3, by norm_num, by simp⟩
    · exact ⟨3, by norm_num, by simp⟩
    · exact ⟨3, by norm_num, by simp⟩
    · exact ⟨4, by norm_num, by simp⟩
    · exact ⟨4, by norm_num, by simp⟩
    · exact ⟨4, by norm_num, by simp⟩
    · exact ⟨4, by norm_num, by simp⟩
  obtain ⟨k, hk, hkx⟩ := key
  exact hS _ hkx k hk x hxS rfl

/-- **`BKP_μ` is pole-rich** (characteristic `0`, `μ ≠ 0`). -/
theorem poleRich_BKPmu [CharZero K] {μ : K} (hμ : μ ≠ 0) :
    PoleRich (twist (weightChar μ) (schwarzianBKP (K := K))) := by
  rw [← latticeAct_zero]
  refine poleRich_latticeAct hμ (pow_ne_zero 4 hμ) schwarzianBKP_multiAffine (fun f ↦ ?_)
    poleRich_schwarzianBKP
  simpa using schwarzianBKP_hom μ f

/-- **`sBKP_c` is pole-rich** (characteristic `0`). -/
theorem poleRich_sBKPc [CharZero K] (c : K) : PoleRich (evalP (ConfluentSBKP.sBKPc c)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [ConfluentSBKP.evalP_sBKPc_eq_latShift h2, ← latticeAct_one_eq_latShift]
  refine poleRich_latticeAct one_ne_zero one_ne_zero schwarzianBKP_multiAffine (fun f ↦ ?_)
    poleRich_schwarzianBKP
  simpa using ConfluentSBKP.translInv_schwarzianBKP f (c / 2)

/-- **Every common Möbius image of `sBKP_c` is GA.** -/
theorem genericAgree_cubePull_sBKPc [CharZero K] (c : K) {g : K × K × K × K} (hg : gdet g ≠ 0)
    {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (C a * cubePull (ConfluentSBKP.sBKPc c) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))) (ConfluentSBKP.polyMA_sBKPc c)
    (poleRich_sBKPc c) hg ha)

/-- **Every common Möbius image of a multi-affine representative of `BKP_μ` is GA.** -/
theorem genericAgree_cubePull_BKPmu [CharZero K] {μ : K} (hμ : μ ≠ 0)
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (he : evalP R = twist (weightChar μ) (schwarzianBKP (K := K)))
    {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (C a * cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨μ, hμ, he⟩)))) hR (he ▸ poleRich_BKPmu hμ) hg ha)

end

end IntegrableSystems.CubeType.O2ListLattice
