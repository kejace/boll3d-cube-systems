module

public import IntegrableSystems.Classification.CubeTypeN2CACTranslate

/-!
# Regular data of the single-equation system from corner determinants

Blueprint chapter `Classification_CubeTypeN2CACRegular`.

* `cacSA_ne_zero_of_cornerDet`, `cacSB_ne_zero_of_cornerDet`, `cacSC_ne_zero_of_cornerDet`
  (infinite `K`): for multi-affine `q` with `Δ₁₃, Δ₂₃ ≠ 0` each cleared upper slope is a nonzero
  polynomial (one chart datum per top).
* `single_exists_regular_of_cornerDet`, `single_exists_regular_of_irreducible`: such `q` (in
  particular irreducible `q` involving all four variables) has a regular datum.
* `single_mobPull4_consistent_of_irreducible`, `single_mobPull4_consistent_iff_of_irreducible`:
  the common-Möbius transport of consistency without a regularity hypothesis, when the image is
  irreducible with full support.

Scope: existence of regular data and transport of consistency; no classification. Not a CAC,
N2 or O2 classification, and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial
open Function (update)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — chart data for the cleared upper slopes -/

omit [Field K] in
private theorem rg_upd1_vec (a b c e y : K) : update ![a, b, c, e] 1 y = ![a, y, c, e] := by
  funext k; fin_cases k <;> rfl

omit [Field K] in
private theorem rg_upd2_vec (a b c e y : K) : update ![a, b, c, e] 2 y = ![a, b, y, e] := by
  funext k; fin_cases k <;> rfl

omit [Field K] in
private theorem rg_upd3_vec (a b c e y : K) : update ![a, b, c, e] 3 y = ![a, b, c, y] := by
  funext k; fin_cases k <;> rfl

private theorem rg_q4Slope_eq_slot3 (q : MvPolynomial (Fin 4) K) (a b c e : K) :
    q4Slope q a b c = slotSlope q 3 ![a, b, c, e] := by
  simp only [q4Slope, slotSlope, rg_upd3_vec]

private theorem rg_slotSlope1_eq (q : MvPolynomial (Fin 4) K) (a b c e : K) :
    slotSlope q 1 ![a, b, c, e] = slotSlope q 1 ![a, 0, c, e] := by
  simp only [slotSlope, rg_upd1_vec]

private theorem rg_slotSlope2_eq (q : MvPolynomial (Fin 4) K) (a b c e : K) :
    slotSlope q 2 ![a, b, c, e] = slotSlope q 2 ![a, b, 0, e] := by
  simp only [slotSlope, rg_upd2_vec]

/-- Chart in slot `1` (copy of the `BollCornerDet` chart). -/
private theorem rg_chart_slot1 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a c e : K} (hs : slotSlope q 1 ![a, 0, c, e] ≠ 0) (hΔ : q4SwapDet q a c ≠ 0) :
    q4Slope q a (slotSolve q 1 ![a, 0, c, e]) c ≠ 0 ∧
      q4Solve q a (slotSolve q 1 ![a, 0, c, e]) c = e := by
  have hz : eval ![a, slotSolve q 1 ![a, 0, c, e], c, e] q = 0 := by
    rw [← rg_upd1_vec a 0 c e]; exact (eval_update_eq_zero_iff hq hs _).2 rfl
  have hsl : q4Slope q a (slotSolve q 1 ![a, 0, c, e]) c ≠ 0 := by
    rw [rg_q4Slope_eq_slot3 q _ _ _ e]
    exact slotSlope_ne_zero_of_cornerDet hq (s := 3) (t := 1) (by decide) hz
      (by rw [cornerDetPoly_comm, eval_cornerDetPoly_one_three]; exact hΔ)
  exact ⟨hsl, ((eval_q4_eq_zero_iff hq hsl e).1 hz).symm⟩

/-- Chart in slot `2` (copy of the `BollCornerDet` chart). -/
private theorem rg_chart_slot2 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b e : K} (hs : slotSlope q 2 ![a, b, 0, e] ≠ 0) (hΔ : q4Biquad01 q a b ≠ 0) :
    q4Slope q a b (slotSolve q 2 ![a, b, 0, e]) ≠ 0 ∧
      q4Solve q a b (slotSolve q 2 ![a, b, 0, e]) = e := by
  have hz : eval ![a, b, slotSolve q 2 ![a, b, 0, e], e] q = 0 := by
    rw [← rg_upd2_vec a b 0 e]; exact (eval_update_eq_zero_iff hq hs _).2 rfl
  have hsl : q4Slope q a b (slotSolve q 2 ![a, b, 0, e]) ≠ 0 := by
    rw [rg_q4Slope_eq_slot3 q _ _ _ e]
    exact slotSlope_ne_zero_of_cornerDet hq (s := 3) (t := 2) (by decide) hz
      (by rw [cornerDetPoly_comm, eval_cornerDetPoly_two_three]; exact hΔ)
  exact ⟨hsl, ((eval_q4_eq_zero_iff hq hsl e).1 hz).symm⟩

/-- The cleared value of a slope corner formula at a point with nonzero lower slopes. -/
private theorem rg_eval_clear {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1) (p : Fin 4 → K) (y i j k i' j' k' : Fin 4)
    (h₁ : q4Slope q (p i) (p j) (p k) ≠ 0) (h₂ : q4Slope q (p i') (p j') (p k') ≠ 0) :
    eval p (cacClear (cacP q) y (cacN q i j k) (cacD q i j k) (cacN q i' j' k')
      (cacD q i' j' k')) = q4Slope q (p i) (p j) (p k) * q4Slope q (p i') (p j') (p k') *
        q4Slope q (p y) (q4Solve q (p i) (p j) (p k)) (q4Solve q (p i') (p j') (p k')) := by
  rw [(eval_cacClear_of_ne hq p y (by rwa [eval_cacD]) (by rwa [eval_cacD])).2]
  simp only [eval_cacN, eval_cacD, q4Solve_eq_q4B, neg_div]

/-- A cleared slope is nonzero once its two lower slopes and its upper slope are nonzero at one
point. -/
private theorem rg_clear_ne_zero {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (p : Fin 4 → K) (y i j k i' j' k' : Fin 4)
    (h₁ : q4Slope q (p i) (p j) (p k) ≠ 0) (h₂ : q4Slope q (p i') (p j') (p k') ≠ 0)
    (hP : q4Slope q (p y) (q4Solve q (p i) (p j) (p k)) (q4Solve q (p i') (p j') (p k')) ≠ 0) :
    cacClear (cacP q) y (cacN q i j k) (cacD q i j k) (cacN q i' j' k') (cacD q i' j' k') ≠ 0 :=
  fun h0 ↦ by
    have e := congrArg (eval p) h0
    rw [map_zero, rg_eval_clear hq p y i j k i' j' k' h₁ h₂] at e
    exact mul_ne_zero (mul_ne_zero h₁ h₂) hP e

/-- The last-slot slope `P(f₁, f₂, f₃)` read off `slotSlopePoly q 3` at `f ∘ ![1, 2, 3, 0]`. -/
private theorem rg_slope3 (q : MvPolynomial (Fin 4) K) (f : Fin 4 → K) :
    eval (f ∘ ![1, 2, 3, 0]) (slotSlopePoly q 3) = q4Slope q (f 1) (f 2) (f 3) := by
  rw [eval_slotSlopePoly, show (f ∘ ![1, 2, 3, 0] : Fin 4 → K) = ![f 1, f 2, f 3, f 0] by
    funext k; fin_cases k <;> rfl, ← rg_q4Slope_eq_slot3]

/-! ## Each cleared upper slope is a nonzero polynomial -/

/-- **The cleared slope of the top `Ā` is nonzero** (infinite `K`, `Δ₁₃, Δ₂₃ ≠ 0`):
project-local, one chart datum. -/
theorem cacSA_ne_zero_of_cornerDet [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (h13 : cornerDetPoly q 1 3 ≠ 0)
    (_h23 : cornerDetPoly q 2 3 ≠ 0) : cacSA q ≠ 0 := by
  have hs1 := slotSlopePoly_ne_zero_of_cornerDet (s := 1) (t := 3) (by decide) h13
  have hs3 := slotSlopePoly_ne_zero_of_cornerDet (q := q) (s := 3) (t := 1) (by decide)
    (by rw [cornerDetPoly_comm]; exact h13)
  obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 1 3, slotSlopePoly q 3,
      slotSlopePoly q 1, slotSlopePoly q 1] ![![0, 2, 1, 3], ![1, 2, 3, 0], ![0, 3, 1, 2],
      ![0, 2, 1, 3]] (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> assumption)
  have k1 : q4SwapDet q (f 0) (f 1) ≠ 0 := by
    have := hf 0
    change eval (f ∘ ![0, 2, 1, 3]) (cornerDetPoly q 1 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_one_three] at this
  have kP : q4Slope q (f 1) (f 2) (f 3) ≠ 0 := by
    have := hf 1
    change eval (f ∘ ![1, 2, 3, 0]) (slotSlopePoly q 3) ≠ 0 at this
    rwa [rg_slope3] at this
  have k2 : slotSlope q 1 ![f 0, 0, f 1, f 2] ≠ 0 := by
    have := hf 2
    change eval (f ∘ ![0, 3, 1, 2]) (slotSlopePoly q 1) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 3, 1, 2] : Fin 4 → K) = ![f 0, f 3, f 1, f 2] by
      funext k; fin_cases k <;> rfl, rg_slotSlope1_eq] at this
    exact this
  have k3 : slotSlope q 1 ![f 0, 0, f 1, f 3] ≠ 0 := by
    have := hf 3
    change eval (f ∘ ![0, 2, 1, 3]) (slotSlopePoly q 1) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 2, 1, 3] : Fin 4 → K) = ![f 0, f 2, f 1, f 3] by
      funext k; fin_cases k <;> rfl, rg_slotSlope1_eq] at this
    exact this
  obtain ⟨c1, c2⟩ := rg_chart_slot1 hq k2 k1
  obtain ⟨c3, c4⟩ := rg_chart_slot1 hq k3 k1
  have hP : q4Slope q (f 1) (q4Solve q (f 0) (slotSolve q 1 ![f 0, 0, f 1, f 2]) (f 1))
      (q4Solve q (f 0) (slotSolve q 1 ![f 0, 0, f 1, f 3]) (f 1)) ≠ 0 := by
    rw [c2, c4]; exact kP
  exact rg_clear_ne_zero hq ![f 0, slotSolve q 1 ![f 0, 0, f 1, f 2],
    slotSolve q 1 ![f 0, 0, f 1, f 3], f 1] 3 0 1 3 0 2 3 c1 c3 hP

/-- **The cleared slope of the top `B̄` is nonzero** (infinite `K`, `Δ₁₃, Δ₂₃ ≠ 0`):
project-local, one chart datum. -/
theorem cacSB_ne_zero_of_cornerDet [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (h13 : cornerDetPoly q 1 3 ≠ 0)
    (h23 : cornerDetPoly q 2 3 ≠ 0) : cacSB q ≠ 0 := by
  have hs2 := slotSlopePoly_ne_zero_of_cornerDet (s := 2) (t := 3) (by decide) h23
  have hs3 := slotSlopePoly_ne_zero_of_cornerDet (q := q) (s := 3) (t := 1) (by decide)
    (by rw [cornerDetPoly_comm]; exact h13)
  obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 2 3, slotSlopePoly q 3,
      slotSlopePoly q 2, slotSlopePoly q 2] ![![0, 1, 2, 3], ![1, 2, 3, 0], ![0, 1, 3, 2],
      ![0, 1, 2, 3]] (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> assumption)
  have k1 : q4Biquad01 q (f 0) (f 1) ≠ 0 := by
    have := hf 0
    change eval (f ∘ ![0, 1, 2, 3]) (cornerDetPoly q 2 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_two_three] at this
  have kP : q4Slope q (f 1) (f 2) (f 3) ≠ 0 := by
    have := hf 1
    change eval (f ∘ ![1, 2, 3, 0]) (slotSlopePoly q 3) ≠ 0 at this
    rwa [rg_slope3] at this
  have k2 : slotSlope q 2 ![f 0, f 1, 0, f 2] ≠ 0 := by
    have := hf 2
    change eval (f ∘ ![0, 1, 3, 2]) (slotSlopePoly q 2) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 1, 3, 2] : Fin 4 → K) = ![f 0, f 1, f 3, f 2] by
      funext k; fin_cases k <;> rfl, rg_slotSlope2_eq] at this
    exact this
  have k3 : slotSlope q 2 ![f 0, f 1, 0, f 3] ≠ 0 := by
    have := hf 3
    change eval (f ∘ ![0, 1, 2, 3]) (slotSlopePoly q 2) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 1, 2, 3] : Fin 4 → K) = ![f 0, f 1, f 2, f 3] by
      funext k; fin_cases k <;> rfl, rg_slotSlope2_eq] at this
    exact this
  obtain ⟨c1, c2⟩ := rg_chart_slot2 hq k2 k1
  obtain ⟨c3, c4⟩ := rg_chart_slot2 hq k3 k1
  have hP : q4Slope q (f 1) (q4Solve q (f 0) (f 1) (slotSolve q 2 ![f 0, f 1, 0, f 2]))
      (q4Solve q (f 0) (f 1) (slotSolve q 2 ![f 0, f 1, 0, f 3])) ≠ 0 := by
    rw [c2, c4]; exact kP
  exact rg_clear_ne_zero hq ![f 0, f 1, slotSolve q 2 ![f 0, f 1, 0, f 2],
    slotSolve q 2 ![f 0, f 1, 0, f 3]] 1 0 1 2 0 1 3 c1 c3 hP

/-- **The cleared slope of the top `C̄` is nonzero** (infinite `K`, `Δ₁₃, Δ₂₃ ≠ 0`):
project-local, one chart datum. -/
theorem cacSC_ne_zero_of_cornerDet [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (h13 : cornerDetPoly q 1 3 ≠ 0)
    (h23 : cornerDetPoly q 2 3 ≠ 0) : cacSC q ≠ 0 := by
  have hs1 := slotSlopePoly_ne_zero_of_cornerDet (s := 1) (t := 3) (by decide) h13
  have hs2 := slotSlopePoly_ne_zero_of_cornerDet (s := 2) (t := 3) (by decide) h23
  have hs3 := slotSlopePoly_ne_zero_of_cornerDet (q := q) (s := 3) (t := 1) (by decide)
    (by rw [cornerDetPoly_comm]; exact h13)
  obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 1 3, cornerDetPoly q 2 3,
      slotSlopePoly q 3, slotSlopePoly q 1, slotSlopePoly q 2] ![![0, 2, 1, 3], ![0, 1, 2, 3],
      ![1, 2, 3, 0], ![0, 3, 1, 2], ![0, 1, 2, 3]] (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> assumption)
  have k1 : q4SwapDet q (f 0) (f 1) ≠ 0 := by
    have := hf 0
    change eval (f ∘ ![0, 2, 1, 3]) (cornerDetPoly q 1 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_one_three] at this
  have k2 : q4Biquad01 q (f 0) (f 1) ≠ 0 := by
    have := hf 1
    change eval (f ∘ ![0, 1, 2, 3]) (cornerDetPoly q 2 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_two_three] at this
  have kP : q4Slope q (f 1) (f 2) (f 3) ≠ 0 := by
    have := hf 2
    change eval (f ∘ ![1, 2, 3, 0]) (slotSlopePoly q 3) ≠ 0 at this
    rwa [rg_slope3] at this
  have k3 : slotSlope q 1 ![f 0, 0, f 1, f 2] ≠ 0 := by
    have := hf 3
    change eval (f ∘ ![0, 3, 1, 2]) (slotSlopePoly q 1) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 3, 1, 2] : Fin 4 → K) = ![f 0, f 3, f 1, f 2] by
      funext k; fin_cases k <;> rfl, rg_slotSlope1_eq] at this
    exact this
  have k4 : slotSlope q 2 ![f 0, f 1, 0, f 3] ≠ 0 := by
    have := hf 4
    change eval (f ∘ ![0, 1, 2, 3]) (slotSlopePoly q 2) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 1, 2, 3] : Fin 4 → K) = ![f 0, f 1, f 2, f 3] by
      funext k; fin_cases k <;> rfl, rg_slotSlope2_eq] at this
    exact this
  obtain ⟨c1, c2⟩ := rg_chart_slot1 hq k3 k1
  obtain ⟨c3, c4⟩ := rg_chart_slot2 hq k4 k2
  have hP : q4Slope q (f 1) (q4Solve q (f 0) (slotSolve q 1 ![f 0, 0, f 1, f 2]) (f 1))
      (q4Solve q (f 0) (f 1) (slotSolve q 2 ![f 0, f 1, 0, f 3])) ≠ 0 := by
    rw [c2, c4]; exact kP
  exact rg_clear_ne_zero hq ![f 0, slotSolve q 1 ![f 0, 0, f 1, f 2], f 1,
    slotSolve q 2 ![f 0, f 1, 0, f 3]] 2 0 1 2 0 2 3 c1 c3 hP

/-! ## Regular data -/

/-- A lower slope polynomial `cacD q i j k` is nonzero once the last-slot slope polynomial is. -/
private theorem rg_cacD_ne_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (h : slotSlopePoly q 3 ≠ 0) (i j k l : Fin 4) (hinj : Function.Injective ![i, j, k, l]) :
    cacD q i j k ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_chart_point ![slotSlopePoly q 3] ![![i, j, k, l]]
    (by intro x; fin_cases x; exact hinj) (by intro x; fin_cases x; exact h)
  have := hf 0
  change eval (f ∘ ![i, j, k, l]) (slotSlopePoly q 3) ≠ 0 at this
  rw [eval_slotSlopePoly, show (f ∘ ![i, j, k, l] : Fin 4 → K) = ![f i, f j, f k, f l] by
    funext x; fin_cases x <;> rfl, ← rg_q4Slope_eq_slot3] at this
  intro h0
  apply this
  rw [← eval_cacD, h0, map_zero]

/-- **Regular datum from corner determinants** (infinite `K`): a multi-affine `q` with
`Δ₁₃, Δ₂₃ ≠ 0` has a regular datum of `single q`. Project-local. -/
theorem single_exists_regular_of_cornerDet [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (h13 : cornerDetPoly q 1 3 ≠ 0)
    (h23 : cornerDetPoly q 2 3 ≠ 0) : ∃ d, (BollSystem.single q).Regular d := by
  have hs3 := slotSlopePoly_ne_zero_of_cornerDet (q := q) (s := 3) (t := 1) (by decide)
    (by rw [cornerDetPoly_comm]; exact h13)
  have hR : cacRegPoly q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (rg_cacD_ne_zero hs3 0 1 2 3 (by decide)) (rg_cacD_ne_zero hs3 0 1 3 2 (by decide)))
      (rg_cacD_ne_zero hs3 0 2 3 1 (by decide))) (cacSA_ne_zero_of_cornerDet hq h13 h23))
      (cacSB_ne_zero_of_cornerDet hq h13 h23)) (cacSC_ne_zero_of_cornerDet hq h13 h23)
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr hR
  exact ⟨p, (regular_of_eval_cacRegPoly_ne_zero hq hp).1⟩

/-- **Regular datum for irreducible full-support `q`** (infinite `K`). Project-local. -/
theorem single_exists_regular_of_irreducible [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) :
    ∃ d, (BollSystem.single q).Regular d :=
  single_exists_regular_of_cornerDet hq
    (cornerDetPoly_ne_zero_of_irreducible hq hirr (by decide) (hv 1) (hv 3))
    (cornerDetPoly_ne_zero_of_irreducible hq hirr (by decide) (hv 2) (hv 3))

/-! ## Transport without a regularity hypothesis on the image -/

/-- **Common Möbius transport for irreducible images** (infinite `K`): if `single q` is
consistent and the image `mobPull4 q u v w z` (`uz - vw ≠ 0`) is irreducible with full support,
then the image system is consistent. Project-local. -/
theorem single_mobPull4_consistent_of_irreducible [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {u v w z : K} (hdet : u * z - v * w ≠ 0)
    (hc : (BollSystem.single q).Consistent) (hirr' : Irreducible (mobPull4 q u v w z))
    (hv' : ∀ i, i ∈ (mobPull4 q u v w z).vars) :
    (BollSystem.single (mobPull4 q u v w z)).Consistent :=
  single_mobPull4_consistent hq hdet hc
    (single_exists_regular_of_irreducible (mobPull4_degreeOf_le q u v w z) hirr' hv')

/-- **Consistency is invariant** under a common Möbius pullback between irreducible full-support
equations (infinite `K`). Project-local. -/
theorem single_mobPull4_consistent_iff_of_irreducible [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) {u v w z : K}
    (hdet : u * z - v * w ≠ 0) (hirr' : Irreducible (mobPull4 q u v w z))
    (hv' : ∀ i, i ∈ (mobPull4 q u v w z).vars) :
    (BollSystem.single (mobPull4 q u v w z)).Consistent ↔ (BollSystem.single q).Consistent :=
  single_mobPull4_consistent_iff hq hdet
    (single_exists_regular_of_irreducible (mobPull4_degreeOf_le q u v w z) hirr' hv')
    (single_exists_regular_of_irreducible hq hirr hv)

end

end IntegrableSystems.CubeType
