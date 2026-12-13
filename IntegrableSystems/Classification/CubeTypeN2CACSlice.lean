module

public import IntegrableSystems.Classification.BollTetraAssembly

/-!
# S3.N2-CAC (i)+(iii), reduction step: degenerate corner determinants force split slices

Blueprint chapter `Classification_CubeTypeN2CACSlice`.

* `pencil2_split` (any field): three singular members `M₀`, `M₁`, `M₀ + M₁` of a pencil of
  `2 × 2` matrices force a common left or a common right kernel vector.
* `slice_split_of_swapDet`, `slice_split_of_bcDet` (`Infinite K`, `q` multi-affine): if the swap
  determinant `q4SwapDet q a₀ ·` (resp. the diagonal determinant at `a₀`) vanishes identically,
  the slice `q(a₀, ·, ·, ·)` is `b`- or `d`-split (resp. `b`- or `c`-split).
* `q4SwapDet_quadratic`, `bcDet_quadratic` (any field): both determinants are quadratic in `a`,
  with leading coefficient the determinant of the slice at infinity `slotSlopePoly q 0`.
* `swapDet_root_of_not_nondegIn` (`IsAlgClosed K`): `¬ NondegIn (swapDetP q) 0 3` gives a finite
  `a₀` with `q4SwapDet q a₀ · ≡ 0`, or the same vanishing for the slice at infinity;
  `biquad03_root_of_not_nondegIn` is the same for `¬ NondegIn (biquad03P q) 3 4` and `q4Biquad03`.

Scope: linear-algebra reduction only. No consistency is used, split slices are not excluded,
and this is not a CAC, N2 or O2 classification; BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The `2 × 2` pencil lemma -/

/-- The pencil lemma when the top-left entry of `M₀` is nonzero. -/
private theorem pencil2_split_of_ne {a b c d e f g h : K} (ha : a ≠ 0) (h0 : a * d - b * c = 0)
    (h1 : e * h - f * g = 0) (h2 : (a + e) * (d + h) - (b + f) * (c + g) = 0) :
    (∃ y₀ y₁ : K, (y₀ ≠ 0 ∨ y₁ ≠ 0) ∧ y₀ * a + y₁ * c = 0 ∧ y₀ * b + y₁ * d = 0 ∧
      y₀ * e + y₁ * g = 0 ∧ y₀ * f + y₁ * h = 0) ∨
    (∃ v₀ v₁ : K, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧ a * v₀ + b * v₁ = 0 ∧ c * v₀ + d * v₁ = 0 ∧
      e * v₀ + f * v₁ = 0 ∧ g * v₀ + h * v₁ = 0) := by
  have hmix : a * (a * h - c * f) = b * (a * g - c * e) := by
    linear_combination a * (h2 - h0 - h1) - e * h0
  by_cases hP : a * g - c * e = 0
  · have hQ : a * h - c * f = 0 := by
      rw [hP, mul_zero] at hmix
      exact (mul_eq_zero.1 hmix).resolve_left ha
    refine Or.inl ⟨c, -a, Or.inr (neg_ne_zero.2 ha), by ring, by linear_combination -h0,
      by linear_combination -hP, by linear_combination -hQ⟩
  · refine Or.inr ⟨b, -a, Or.inr (neg_ne_zero.2 ha), by ring, by linear_combination -h0, ?_, ?_⟩
    · apply (mul_eq_zero.1 _).resolve_left hP
      linear_combination -e * hmix + a * a * h1
    · apply (mul_eq_zero.1 _).resolve_left hP
      linear_combination -g * hmix + a * c * h1

/-- The pencil lemma when `M₀` has some nonzero entry. -/
private theorem pencil2_split_of_M0 {a b c d e f g h : K} (hM : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (h0 : a * d - b * c = 0) (h1 : e * h - f * g = 0)
    (h2 : (a + e) * (d + h) - (b + f) * (c + g) = 0) :
    (∃ y₀ y₁ : K, (y₀ ≠ 0 ∨ y₁ ≠ 0) ∧ y₀ * a + y₁ * c = 0 ∧ y₀ * b + y₁ * d = 0 ∧
      y₀ * e + y₁ * g = 0 ∧ y₀ * f + y₁ * h = 0) ∨
    (∃ v₀ v₁ : K, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧ a * v₀ + b * v₁ = 0 ∧ c * v₀ + d * v₁ = 0 ∧
      e * v₀ + f * v₁ = 0 ∧ g * v₀ + h * v₁ = 0) := by
  rcases hM with ha | hb | hc | hd
  · exact pencil2_split_of_ne ha h0 h1 h2
  · -- swap the two columns
    rcases pencil2_split_of_ne (a := b) (b := a) (c := d) (d := c) (e := f) (f := e) (g := h)
        (h := g) hb (by linear_combination -h0) (by linear_combination -h1)
        (by linear_combination -h2) with ⟨y₀, y₁, hy, e1, e2, e3, e4⟩ | ⟨v₀, v₁, hv, e1, e2, e3, e4⟩
    · exact Or.inl ⟨y₀, y₁, hy, e2, e1, e4, e3⟩
    · exact Or.inr ⟨v₁, v₀, hv.symm, by linear_combination e1, by linear_combination e2,
        by linear_combination e3, by linear_combination e4⟩
  · -- swap the two rows
    rcases pencil2_split_of_ne (a := c) (b := d) (c := a) (d := b) (e := g) (f := h) (g := e)
        (h := f) hc (by linear_combination -h0) (by linear_combination -h1)
        (by linear_combination -h2) with ⟨y₀, y₁, hy, e1, e2, e3, e4⟩ | ⟨v₀, v₁, hv, e1, e2, e3, e4⟩
    · exact Or.inl ⟨y₁, y₀, hy.symm, by linear_combination e1, by linear_combination e2,
        by linear_combination e3, by linear_combination e4⟩
    · exact Or.inr ⟨v₀, v₁, hv, e2, e1, e4, e3⟩
  · -- swap both
    rcases pencil2_split_of_ne (a := d) (b := c) (c := b) (d := a) (e := h) (f := g) (g := f)
        (h := e) hd (by linear_combination h0) (by linear_combination h1)
        (by linear_combination h2) with ⟨y₀, y₁, hy, e1, e2, e3, e4⟩ | ⟨v₀, v₁, hv, e1, e2, e3, e4⟩
    · exact Or.inl ⟨y₁, y₀, hy.symm, by linear_combination e2, by linear_combination e1,
        by linear_combination e4, by linear_combination e3⟩
    · exact Or.inr ⟨v₁, v₀, hv.symm, by linear_combination e2, by linear_combination e1,
        by linear_combination e4, by linear_combination e3⟩

/-- **Pencil lemma.** If `M₀ = [[a, b], [c, d]]`, `M₁ = [[e, f], [g, h]]` and `M₀ + M₁` are
singular, then `M₀, M₁` have a common nonzero left kernel vector or a common nonzero right
kernel vector. Any field. Project-local (elementary linear algebra, stated in coordinates). -/
theorem pencil2_split {a b c d e f g h : K} (h0 : a * d - b * c = 0) (h1 : e * h - f * g = 0)
    (h2 : (a + e) * (d + h) - (b + f) * (c + g) = 0) :
    (∃ y₀ y₁ : K, (y₀ ≠ 0 ∨ y₁ ≠ 0) ∧ y₀ * a + y₁ * c = 0 ∧ y₀ * b + y₁ * d = 0 ∧
      y₀ * e + y₁ * g = 0 ∧ y₀ * f + y₁ * h = 0) ∨
    (∃ v₀ v₁ : K, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧ a * v₀ + b * v₁ = 0 ∧ c * v₀ + d * v₁ = 0 ∧
      e * v₀ + f * v₁ = 0 ∧ g * v₀ + h * v₁ = 0) := by
  by_cases hM : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0
  · exact pencil2_split_of_M0 hM h0 h1 h2
  by_cases hN : e ≠ 0 ∨ f ≠ 0 ∨ g ≠ 0 ∨ h ≠ 0
  · rcases pencil2_split_of_M0 (a := e) (b := f) (c := g) (d := h) (e := a) (f := b) (g := c)
        (h := d) hN h1 h0 (by linear_combination h2) with
        ⟨y₀, y₁, hy, e1, e2, e3, e4⟩ | ⟨v₀, v₁, hv, e1, e2, e3, e4⟩
    · exact Or.inl ⟨y₀, y₁, hy, e3, e4, e1, e2⟩
    · exact Or.inr ⟨v₀, v₁, hv, e3, e4, e1, e2⟩
  push Not at hM hN
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hM
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
  exact Or.inl ⟨1, 0, Or.inl one_ne_zero, by ring, by ring, by ring, by ring⟩

/-! ## Split slices from a vanishing determinant -/

/-- A function affine in each of three arguments whose `(x, z)` corner determinant vanishes for
every `y` factors as (affine in `x`) × (bilinear in `y, z`) or (bilinear in `x, y`) × (affine in
`z`). -/
private theorem split_of_affine3 [Infinite K] (F : K → K → K → K)
    (hx : ∀ x y z, F x y z = (1 - x) * F 0 y z + x * F 1 y z)
    (hy : ∀ x y z, F x y z = (1 - y) * F x 0 z + y * F x 1 z)
    (hz : ∀ x y z, F x y z = (1 - z) * F x y 0 + z * F x y 1)
    (h : ∀ y, F 1 y 0 * F 0 y 1 - F 0 y 0 * F 1 y 1 = 0) :
    (∃ l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K, ∀ x y z,
      F x y z = (l₀ + l₁ * x) * (m₀₀ + m₀₁ * y + (m₁₀ + m₁₁ * y) * z)) ∨
    (∃ l₀₀ l₀₁ l₁₀ l₁₁ m₀ m₁ : K, ∀ x y z,
      F x y z = (l₀₀ + l₀₁ * y + (l₁₀ + l₁₁ * y) * x) * (m₀ + m₁ * z)) := by
  have hfull : ∀ x y z, F x y z =
      (1 - x) * ((1 - y) * ((1 - z) * F 0 0 0 + z * F 0 0 1) +
        y * ((1 - z) * F 0 1 0 + z * F 0 1 1)) +
      x * ((1 - y) * ((1 - z) * F 1 0 0 + z * F 1 0 1) +
        y * ((1 - z) * F 1 1 0 + z * F 1 1 1)) := by
    intro x y z
    linear_combination hx x y z + (1 - x) * hy 0 y z + x * hy 1 y z +
      (1 - x) * (1 - y) * hz 0 0 z + (1 - x) * y * hz 0 1 z + x * (1 - y) * hz 1 0 z +
      x * y * hz 1 1 z
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have ht0 : t ≠ 0 := fun e ↦ ht (by simp [e])
  have ht1 : t - 1 ≠ 0 := fun e ↦ ht (by simp [sub_eq_zero.1 e])
  have hX : (F 0 1 0 - F 0 0 0) * (F 1 1 1 - F 1 0 1) -
      (F 0 1 1 - F 0 0 1) * (F 1 1 0 - F 1 0 0) = 0 := by
    have h' := h t
    rw [hy 1 t 0, hy 0 t 1, hy 0 t 0, hy 1 t 1] at h'
    have : t * (t - 1) * ((F 0 1 0 - F 0 0 0) * (F 1 1 1 - F 1 0 1) -
        (F 0 1 1 - F 0 0 1) * (F 1 1 0 - F 1 0 0)) = 0 := by
      linear_combination (1 - t) * h 0 + t * h 1 - h'
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (mul_ne_zero ht0 ht1)
    · exact h''
  rcases pencil2_split (a := F 0 0 0) (b := F 0 0 1) (c := F 1 0 0) (d := F 1 0 1)
      (e := F 0 1 0 - F 0 0 0) (f := F 0 1 1 - F 0 0 1) (g := F 1 1 0 - F 1 0 0)
      (h := F 1 1 1 - F 1 0 1) (by linear_combination -h 0) hX (by linear_combination -h 1) with
      ⟨y₀, y₁, hy01, e1, e2, e3, e4⟩ | ⟨v₀, v₁, hv01, e1, e2, e3, e4⟩
  · have e3' : y₀ * F 0 1 0 + y₁ * F 1 1 0 = 0 := by linear_combination e3 + e1
    have e4' : y₀ * F 0 1 1 + y₁ * F 1 1 1 = 0 := by linear_combination e4 + e2
    left
    by_cases hy1 : y₁ = 0
    · have hy0 : y₀ ≠ 0 := hy01.resolve_right (not_not.2 hy1)
      subst hy1
      have z00 : F 0 0 0 = 0 := mul_left_cancel₀ hy0 (by linear_combination e1)
      have z01 : F 0 0 1 = 0 := mul_left_cancel₀ hy0 (by linear_combination e2)
      have z10 : F 0 1 0 = 0 := mul_left_cancel₀ hy0 (by linear_combination e3')
      have z11 : F 0 1 1 = 0 := mul_left_cancel₀ hy0 (by linear_combination e4')
      refine ⟨0, 1, F 1 0 0, F 1 1 0 - F 1 0 0, F 1 0 1 - F 1 0 0,
        F 1 1 1 - F 1 1 0 - F 1 0 1 + F 1 0 0, fun x y z ↦ ?_⟩
      rw [hfull x y z, z00, z01, z10, z11]
      ring
    · have k : ∀ {u w : K}, y₀ * u + y₁ * w = 0 → w = -(y₀ / y₁) * u := by
        intro u w huw
        field_simp
        linear_combination huw
      rw [k e1, k e2, k e3', k e4'] at hfull
      refine ⟨1, -(y₀ / y₁) - 1, F 0 0 0, F 0 1 0 - F 0 0 0, F 0 0 1 - F 0 0 0,
        F 0 1 1 - F 0 1 0 - F 0 0 1 + F 0 0 0, fun x y z ↦ ?_⟩
      rw [hfull x y z]
      ring
  · have e3' : F 0 1 0 * v₀ + F 0 1 1 * v₁ = 0 := by linear_combination e3 + e1
    have e4' : F 1 1 0 * v₀ + F 1 1 1 * v₁ = 0 := by linear_combination e4 + e2
    right
    by_cases hv1 : v₁ = 0
    · have hv0 : v₀ ≠ 0 := hv01.resolve_right (not_not.2 hv1)
      subst hv1
      have z00 : F 0 0 0 = 0 := mul_right_cancel₀ hv0 (by linear_combination e1)
      have z10 : F 1 0 0 = 0 := mul_right_cancel₀ hv0 (by linear_combination e2)
      have z01 : F 0 1 0 = 0 := mul_right_cancel₀ hv0 (by linear_combination e3')
      have z11 : F 1 1 0 = 0 := mul_right_cancel₀ hv0 (by linear_combination e4')
      refine ⟨F 0 0 1, F 0 1 1 - F 0 0 1, F 1 0 1 - F 0 0 1,
        F 1 1 1 - F 1 0 1 - F 0 1 1 + F 0 0 1, 0, 1, fun x y z ↦ ?_⟩
      rw [hfull x y z, z00, z01, z10, z11]
      ring
    · have k : ∀ {u w : K}, u * v₀ + w * v₁ = 0 → w = -(v₀ / v₁) * u := by
        intro u w huw
        field_simp
        linear_combination huw
      rw [k e1, k e2, k e3', k e4'] at hfull
      refine ⟨F 0 0 0, F 0 1 0 - F 0 0 0, F 1 0 0 - F 0 0 0,
        F 1 1 0 - F 1 0 0 - F 0 1 0 + F 0 0 0, 1, -(v₀ / v₁) - 1, fun x y z ↦ ?_⟩
      rw [hfull x y z]
      ring

/-! ## Slotwise affinity of a multi-affine `q` at points `![a, b, c, d]` -/

private theorem eval_affine_slot {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (i : Fin 4) (p : Fin 4 → K) (y : K) :
    eval (Function.update p i y) q =
      (1 - y) * eval (Function.update p i 0) q + y * eval (Function.update p i 1) q := by
  rw [eval_update_affine hq i p y, slotSlope]
  ring

private theorem aff0 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (a b c d : K) :
    eval ![a, b, c, d] q = (1 - a) * eval ![0, b, c, d] q + a * eval ![1, b, c, d] q := by
  have e : ∀ y : K, Function.update ![0, b, c, d] 0 y = ![y, b, c, d] := by
    intro y; funext j; fin_cases j <;> rfl
  simpa only [e] using eval_affine_slot hq 0 ![0, b, c, d] a

private theorem aff1 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (a b c d : K) :
    eval ![a, b, c, d] q = (1 - b) * eval ![a, 0, c, d] q + b * eval ![a, 1, c, d] q := by
  have e : ∀ y : K, Function.update ![a, 0, c, d] 1 y = ![a, y, c, d] := by
    intro y; funext j; fin_cases j <;> rfl
  simpa only [e] using eval_affine_slot hq 1 ![a, 0, c, d] b

private theorem aff2 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (a b c d : K) :
    eval ![a, b, c, d] q = (1 - c) * eval ![a, b, 0, d] q + c * eval ![a, b, 1, d] q := by
  have e : ∀ y : K, Function.update ![a, b, 0, d] 2 y = ![a, b, y, d] := by
    intro y; funext j; fin_cases j <;> rfl
  simpa only [e] using eval_affine_slot hq 2 ![a, b, 0, d] c

private theorem aff3 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (a b c d : K) :
    eval ![a, b, c, d] q = (1 - d) * eval ![a, b, c, 0] q + d * eval ![a, b, c, 1] q := by
  have e : ∀ y : K, Function.update ![a, b, c, 0] 3 y = ![a, b, c, y] := by
    intro y; funext j; fin_cases j <;> rfl
  simpa only [e] using eval_affine_slot hq 3 ![a, b, c, 0] d

/-- **A vanishing swap determinant splits the slice.** If `q` is multi-affine over an infinite
field and `q4SwapDet q a₀ c = 0` for every `c`, the slice `q(a₀, ·, ·, ·)` is `b`-split or
`d`-split. No consistency is used. Project-local (Step 3, S3.N2-CAC reduction step). -/
theorem slice_split_of_swapDet [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {a₀ : K} (h : ∀ c, q4SwapDet q a₀ c = 0) :
    (∃ l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K, ∀ b c d,
      eval ![a₀, b, c, d] q = (l₀ + l₁ * b) * (m₀₀ + m₀₁ * c + (m₁₀ + m₁₁ * c) * d)) ∨
    (∃ l₀₀ l₀₁ l₁₀ l₁₁ m₀ m₁ : K, ∀ b c d,
      eval ![a₀, b, c, d] q = (l₀₀ + l₀₁ * c + (l₁₀ + l₁₁ * c) * b) * (m₀ + m₁ * d)) :=
  split_of_affine3 (fun x y z ↦ eval ![a₀, x, y, z] q) (fun x y z ↦ aff1 hq a₀ x y z)
    (fun x y z ↦ aff2 hq a₀ x y z) (fun x y z ↦ aff3 hq a₀ x y z) h

/-- **A vanishing diagonal determinant splits the slice.** If `q` is multi-affine over an
infinite field and `q(a₀,1,0,d) q(a₀,0,1,d) - q(a₀,0,0,d) q(a₀,1,1,d) = 0` for every `d`, the
slice `q(a₀, ·, ·, ·)` is `b`-split or `c`-split. No consistency is used. Project-local. -/
theorem slice_split_of_bcDet [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {a₀ : K}
    (h : ∀ d, eval ![a₀, 1, 0, d] q * eval ![a₀, 0, 1, d] q -
      eval ![a₀, 0, 0, d] q * eval ![a₀, 1, 1, d] q = 0) :
    (∃ l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K, ∀ b c d,
      eval ![a₀, b, c, d] q = (l₀ + l₁ * b) * (m₀₀ + m₀₁ * d + (m₁₀ + m₁₁ * d) * c)) ∨
    (∃ l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K, ∀ b c d,
      eval ![a₀, b, c, d] q = (l₀ + l₁ * c) * (m₀₀ + m₀₁ * d + (m₁₀ + m₁₁ * d) * b)) := by
  rcases split_of_affine3 (fun x y z ↦ eval ![a₀, x, z, y] q) (fun x y z ↦ aff1 hq a₀ x z y)
      (fun x y z ↦ aff3 hq a₀ x z y) (fun x y z ↦ aff2 hq a₀ x z y) h with
      ⟨l₀, l₁, m₀₀, m₀₁, m₁₀, m₁₁, hs⟩ | ⟨l₀₀, l₀₁, l₁₀, l₁₁, m₀, m₁, hs⟩
  · exact Or.inl ⟨l₀, l₁, m₀₀, m₀₁, m₁₀, m₁₁, fun b c d ↦ hs b d c⟩
  · exact Or.inr ⟨m₀, m₁, l₀₀, l₀₁, l₁₀, l₁₁, fun b c d ↦ (hs b d c).trans (mul_comm _ _)⟩

/-! ## The slice at infinity -/

private theorem eval_slotSlopePoly_zero (q : MvPolynomial (Fin 4) K) (b c d : K) :
    eval ![0, b, c, d] (slotSlopePoly q 0) = eval ![1, b, c, d] q - eval ![0, b, c, d] q := by
  have e : ∀ y : K, Function.update ![0, b, c, d] 0 y = ![y, b, c, d] := by
    intro y; funext j; fin_cases j <;> rfl
  rw [eval_slotSlopePoly, slotSlope, e, e]

/-- **The swap determinant is quadratic in `a`**, with leading coefficient the swap determinant
of the slice at infinity `slotSlopePoly q 0` and constant term `q4SwapDet q 0 c`. Any field.
Project-local. -/
theorem q4SwapDet_quadratic {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (c : K) :
    ∃ e : K, ∀ a : K, q4SwapDet q a c =
      a ^ 2 * q4SwapDet (slotSlopePoly q 0) 0 c + a * e + q4SwapDet q 0 c := by
  refine ⟨eval ![0, 1, c, 0] q * (eval ![1, 0, c, 1] q - eval ![0, 0, c, 1] q) +
    (eval ![1, 1, c, 0] q - eval ![0, 1, c, 0] q) * eval ![0, 0, c, 1] q -
    eval ![0, 0, c, 0] q * (eval ![1, 1, c, 1] q - eval ![0, 1, c, 1] q) -
    (eval ![1, 0, c, 0] q - eval ![0, 0, c, 0] q) * eval ![0, 1, c, 1] q, fun a ↦ ?_⟩
  simp only [q4SwapDet, eval_slotSlopePoly_zero]
  rw [aff0 hq a 1 c 0, aff0 hq a 0 c 1, aff0 hq a 0 c 0, aff0 hq a 1 c 1]
  ring

/-- **The diagonal determinant is quadratic in `a`**, with leading coefficient the diagonal
determinant of the slice at infinity `slotSlopePoly q 0` and constant term `q4Biquad03 q 0 d`.
Any field. Project-local. -/
theorem bcDet_quadratic {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (d : K) :
    ∃ e : K, ∀ a : K, q4Biquad03 q a d =
      a ^ 2 * q4Biquad03 (slotSlopePoly q 0) 0 d + a * e + q4Biquad03 q 0 d := by
  refine ⟨eval ![0, 1, 0, d] q * (eval ![1, 0, 1, d] q - eval ![0, 0, 1, d] q) +
    (eval ![1, 1, 0, d] q - eval ![0, 1, 0, d] q) * eval ![0, 0, 1, d] q -
    eval ![0, 0, 0, d] q * (eval ![1, 1, 1, d] q - eval ![0, 1, 1, d] q) -
    (eval ![1, 0, 0, d] q - eval ![0, 0, 0, d] q) * eval ![0, 1, 1, d] q, fun a ↦ ?_⟩
  simp only [q4Biquad03, eval_slotSlopePoly_zero]
  rw [aff0 hq a 1 0 d, aff0 hq a 0 1 d, aff0 hq a 0 0 d, aff0 hq a 1 1 d]
  ring

/-! ## Project-local Mathlib supplement — degrees of substitutions (copied from `BollTopPoly`) -/

private theorem sl_degreeOf_aeval_le {σ τ : Type*} [Fintype σ] (g : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (i : τ) (n : ℕ)
    (h : ∀ m ∈ P.support, ∑ l, m l * (g l).degreeOf i ≤ n) :
    (aeval g P).degreeOf i ≤ n := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_induction (p := fun p : MvPolynomial τ K ↦ p.degreeOf i ≤ n) _
    (fun a b ha hb ↦ (degreeOf_add_le i a b).trans (max_le ha hb))
    (by rw [degreeOf_zero]; exact Nat.zero_le _) ?_
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), algebraMap_eq]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  refine (degreeOf_prod_le _ _ _).trans ?_
  exact (Finset.sum_le_sum fun l _ ↦ degreeOf_pow_le _ _ _).trans (h m hm)

private theorem sl_degreeOf_aeval_le_sum {σ τ : Type*} [Fintype σ] {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ 1) (g : σ → MvPolynomial τ K) (i : τ) :
    (aeval g P).degreeOf i ≤ ∑ l, (g l).degreeOf i :=
  sl_degreeOf_aeval_le g P i _ fun m hm ↦ Finset.sum_le_sum fun l _ ↦ by
    calc m l * (g l).degreeOf i ≤ 1 * (g l).degreeOf i :=
          Nat.mul_le_mul_right _ ((monomial_le_degreeOf l hm).trans (hP l))
      _ = (g l).degreeOf i := one_mul _

private theorem degreeOf_zero_swapDetP_le {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) : (swapDetP q).degreeOf 0 ≤ 2 := by
  rw [swapDetP, show (0 : Fin 5) = Fin.castSucc 0 from rfl, degreeOf_rename_castSucc,
    swapDetPoly]
  have hg : ∀ u v : MvPolynomial (Fin 4) K, u.degreeOf 0 = 0 → v.degreeOf 0 = 0 →
      (aeval ![X 0, u, X 3, v] q).degreeOf 0 ≤ 1 := by
    intro u v hu hv
    refine (sl_degreeOf_aeval_le_sum hq _ 0).trans ?_
    simp [Fin.sum_univ_four, degreeOf_X, hu, hv]
  have h0 : (0 : MvPolynomial (Fin 4) K).degreeOf 0 = 0 := degreeOf_zero _
  have h1 : (1 : MvPolynomial (Fin 4) K).degreeOf 0 = 0 := degreeOf_one _
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le _ _ _).trans (add_le_add (hg _ _ h1 h0) (hg _ _ h0 h1))
  · exact (degreeOf_mul_le _ _ _).trans (add_le_add (hg _ _ h0 h0) (hg _ _ h1 h1))

/-! ## A failed swap condition gives a degenerate slice -/

/-- **A failed `NondegIn (swapDetP q) 0 3` gives a degenerate slice** (algebraically closed
`K`): either `q4SwapDet q a₀ · ≡ 0` for some finite `a₀`, or the swap determinant of the slice
at infinity `slotSlopePoly q 0` vanishes identically at `0`. No consistency is used.
Project-local. -/
theorem swapDet_root_of_not_nondegIn [IsAlgClosed K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (h : ¬ NondegIn (swapDetP q) 0 3) :
    (∃ a₀ : K, ∀ c, q4SwapDet q a₀ c = 0) ∨ ∀ c, q4SwapDet (slotSlopePoly q 0) 0 c = 0 := by
  classical
  have hev : ∀ a c : K, q4SwapDet q a c = eval ![a, 0, 0, c, 0] (swapDetP q) := by
    intro a c; rw [eval_swapDetP]; rfl
  by_cases hH : swapDetP q = 0
  · exact Or.inl ⟨0, fun c ↦ by rw [hev, hH, map_zero]⟩
  rw [NondegIn, not_and_or] at h
  rcases h with hdeg | hfree
  · -- degree drop: the quadratic in `a` has degree `≤ 1`
    right
    intro c
    have hle : (swapDetP q).degreeOf 0 ≤ 1 := by
      have := degreeOf_zero_swapDetP_le hq; omega
    set r := Polynomial.map (eval ![0, 0, c, 0]) (finSuccEquiv K 4 (swapDetP q)) with hr
    have hrdeg : r.natDegree ≤ 1 :=
      (Polynomial.natDegree_map_le).trans ((natDegree_finSuccEquiv _).le.trans hle)
    obtain ⟨α, β, hαβ⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hrdeg
    have hlin : ∀ a, q4SwapDet q a c = α * a + β := by
      intro a
      have e1 : (![a, 0, 0, c, 0] : Fin 5 → K) = Fin.cons a ![0, 0, c, 0] := by
        funext j; fin_cases j <;> rfl
      rw [hev, e1, eval_eq_eval_mv_eval', ← hr, hαβ]
      simp
    obtain ⟨e, he⟩ := q4SwapDet_quadratic hq c
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    have ht0 : t ≠ 0 := fun h' ↦ ht (by simp [h'])
    have ht1 : t - 1 ≠ 0 := fun h' ↦ ht (by simp [sub_eq_zero.1 h'])
    have E0 := (he 0).symm.trans (hlin 0)
    have E1 := (he 1).symm.trans (hlin 1)
    have Et := (he t).symm.trans (hlin t)
    have : t * (t - 1) * q4SwapDet (slotSlopePoly q 0) 0 c = 0 := by
      linear_combination Et - t * E1 + (t - 1) * E0
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero ht0 ht1)
  · -- free factor: a nonconstant divisor in `X₀` alone has a root
    left
    simp only [NoFreeFactor, not_forall] at hfree
    obtain ⟨p, hpH, hp3, hpu⟩ := hfree
    have hfr : ∀ i : Fin 5, i ≠ 0 → p.degreeOf i = 0 := by
      intro i hi
      obtain ⟨h1, h2, h4⟩ := degreeOf_swapDetP (q := q)
      fin_cases i
      · exact absurd rfl hi
      · exact degreeOf_eq_zero_of_dvd hpH hH h1
      · exact degreeOf_eq_zero_of_dvd hpH hH h2
      · exact hp3
      · exact degreeOf_eq_zero_of_dvd hpH hH h4
    have hvars : (p.vars : Set (Fin 5)) ⊆ Set.range (fun _ : Fin 1 ↦ (0 : Fin 5)) := by
      intro i hi
      by_cases h0 : i = 0
      · exact ⟨0, h0.symm⟩
      · exact absurd (hfr i h0) (mem_vars_iff_degreeOf_ne_zero.1 hi)
    obtain ⟨p', rfl⟩ := exists_rename_eq_of_vars_subset_range p _
      (fun x y _ ↦ Subsingleton.elim x y) hvars
    set u : Polynomial K := uniqueAlgEquiv K (Fin 1) p' with hu
    have hp'0 : p' ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_dvd_iff] at hpH
      exact hH hpH
    have hu0 : u ≠ 0 := by
      rw [hu]; exact (map_ne_zero_iff _ (uniqueAlgEquiv K (Fin 1)).injective).2 hp'0
    have hudeg : u.degree ≠ 0 := by
      intro hd
      apply hpu
      have : IsUnit p' := by
        have hu' : IsUnit u := Polynomial.isUnit_iff_degree_eq_zero.2 hd
        have := hu'.map (uniqueAlgEquiv K (Fin 1)).symm
        rwa [hu, AlgEquiv.symm_apply_apply] at this
      exact this.map (rename _)
    obtain ⟨a₀, ha₀⟩ := IsAlgClosed.exists_root u hudeg
    obtain ⟨g, hg⟩ := hpH
    refine ⟨a₀, fun c ↦ ?_⟩
    rw [hev, hg, map_mul, eval_rename]
    have : eval ((![a₀, 0, 0, c, 0] : Fin 5 → K) ∘ fun _ : Fin 1 ↦ (0 : Fin 5)) p' = 0 := by
      have e : ((![a₀, 0, 0, c, 0] : Fin 5 → K) ∘ fun _ : Fin 1 ↦ (0 : Fin 5)) = fun _ ↦ a₀ := rfl
      rw [e]
      have := ha₀
      rw [Polynomial.IsRoot, Polynomial.eval, hu, eval₂_const_uniqueAlgEquiv] at this
      exact this
    rw [this, zero_mul]

private theorem degreeOf_three_biquad03P_le {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) : (biquad03P q).degreeOf 3 ≤ 2 := by
  rw [biquad03P]
  have hg : ∀ u v : MvPolynomial (Fin 5) K, u.degreeOf 3 = 0 → v.degreeOf 3 = 0 →
      (aeval ![X 3, u, v, X 4] q).degreeOf 3 ≤ 1 := by
    intro u v hu hv
    refine (sl_degreeOf_aeval_le_sum hq _ 3).trans ?_
    simp [Fin.sum_univ_four, degreeOf_X, hu, hv]
  have h0 : (0 : MvPolynomial (Fin 5) K).degreeOf 3 = 0 := degreeOf_zero _
  have h1 : (1 : MvPolynomial (Fin 5) K).degreeOf 3 = 0 := degreeOf_one _
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le _ _ _).trans (add_le_add (hg _ _ h1 h0) (hg _ _ h0 h1))
  · exact (degreeOf_mul_le _ _ _).trans (add_le_add (hg _ _ h0 h0) (hg _ _ h1 h1))

/-- **A failed `NondegIn (biquad03P q) 3 4` gives a degenerate slice** (algebraically closed
`K`): either `q4Biquad03 q a₀ · ≡ 0` for some finite `a₀`, or the diagonal determinant of the
slice at infinity `slotSlopePoly q 0` vanishes identically at `0`. The `biquad03P` analogue of
`swapDet_root_of_not_nondegIn`; no consistency is used. Project-local. -/
theorem biquad03_root_of_not_nondegIn [IsAlgClosed K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (h : ¬ NondegIn (biquad03P q) 3 4) :
    (∃ a₀ : K, ∀ d, q4Biquad03 q a₀ d = 0) ∨ ∀ d, q4Biquad03 (slotSlopePoly q 0) 0 d = 0 := by
  classical
  have hev : ∀ a d : K, q4Biquad03 q a d = eval ![0, 0, 0, a, d] (biquad03P q) := by
    intro a d; rw [eval_biquad03P]; rfl
  by_cases hH : biquad03P q = 0
  · exact Or.inl ⟨0, fun d ↦ by rw [hev, hH, map_zero]⟩
  rw [NondegIn, not_and_or] at h
  rcases h with hdeg | hfree
  · -- degree drop in `X₃`: move `X₃` to the front and read off a linear polynomial in `a`
    right
    intro d
    set σ := Equiv.swap (0 : Fin 5) 3
    set H' := rename σ (biquad03P q) with hH'
    have hle : H'.degreeOf 0 ≤ 1 := by
      have e := degreeOf_rename_of_injective (p := biquad03P q) σ.injective 3
      rw [show σ 3 = 0 from Equiv.swap_apply_right _ _] at e
      have := degreeOf_three_biquad03P_le hq
      rw [e]; omega
    set r := Polynomial.map (eval ![0, 0, 0, d]) (finSuccEquiv K 4 H') with hr
    have hrdeg : r.natDegree ≤ 1 :=
      (Polynomial.natDegree_map_le).trans ((natDegree_finSuccEquiv _).le.trans hle)
    obtain ⟨α, β, hαβ⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hrdeg
    have hlin : ∀ a, q4Biquad03 q a d = α * a + β := by
      intro a
      have e1 : q4Biquad03 q a d = eval (Fin.cons a ![0, 0, 0, d]) H' := by
        rw [hH', eval_rename, eval_biquad03P]
        rfl
      rw [e1, eval_eq_eval_mv_eval', ← hr, hαβ]
      simp
    obtain ⟨e, he⟩ := bcDet_quadratic hq d
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    have ht0 : t ≠ 0 := fun h' ↦ ht (by simp [h'])
    have ht1 : t - 1 ≠ 0 := fun h' ↦ ht (by simp [sub_eq_zero.1 h'])
    have E0 := (he 0).symm.trans (hlin 0)
    have E1 := (he 1).symm.trans (hlin 1)
    have Et := (he t).symm.trans (hlin t)
    have : t * (t - 1) * q4Biquad03 (slotSlopePoly q 0) 0 d = 0 := by
      linear_combination Et - t * E1 + (t - 1) * E0
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero ht0 ht1)
  · -- free factor: a nonconstant divisor in `X₃` alone has a root
    left
    simp only [NoFreeFactor, not_forall] at hfree
    obtain ⟨p, hpH, hp4, hpu⟩ := hfree
    have hfr : ∀ i : Fin 5, i ≠ 3 → p.degreeOf i = 0 := by
      intro i hi
      obtain ⟨h0, h1, h2⟩ := degreeOf_biquad03P (q := q)
      fin_cases i
      · exact degreeOf_eq_zero_of_dvd hpH hH h0
      · exact degreeOf_eq_zero_of_dvd hpH hH h1
      · exact degreeOf_eq_zero_of_dvd hpH hH h2
      · exact absurd rfl hi
      · exact hp4
    have hvars : (p.vars : Set (Fin 5)) ⊆ Set.range (fun _ : Fin 1 ↦ (3 : Fin 5)) := by
      intro i hi
      by_cases h3 : i = 3
      · exact ⟨0, h3.symm⟩
      · exact absurd (hfr i h3) (mem_vars_iff_degreeOf_ne_zero.1 hi)
    obtain ⟨p', rfl⟩ := exists_rename_eq_of_vars_subset_range p _
      (fun x y _ ↦ Subsingleton.elim x y) hvars
    set u : Polynomial K := uniqueAlgEquiv K (Fin 1) p' with hu
    have hp'0 : p' ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_dvd_iff] at hpH
      exact hH hpH
    have hudeg : u.degree ≠ 0 := by
      intro hd
      apply hpu
      have : IsUnit p' := by
        have hu' : IsUnit u := Polynomial.isUnit_iff_degree_eq_zero.2 hd
        have := hu'.map (uniqueAlgEquiv K (Fin 1)).symm
        rwa [hu, AlgEquiv.symm_apply_apply] at this
      exact this.map (rename _)
    obtain ⟨a₀, ha₀⟩ := IsAlgClosed.exists_root u hudeg
    obtain ⟨g, hg⟩ := hpH
    refine ⟨a₀, fun d ↦ ?_⟩
    rw [hev, hg, map_mul, eval_rename]
    have : eval ((![0, 0, 0, a₀, d] : Fin 5 → K) ∘ fun _ : Fin 1 ↦ (3 : Fin 5)) p' = 0 := by
      have e : ((![0, 0, 0, a₀, d] : Fin 5 → K) ∘ fun _ : Fin 1 ↦ (3 : Fin 5)) = fun _ ↦ a₀ := rfl
      rw [e]
      have := ha₀
      rw [Polynomial.IsRoot, Polynomial.eval, hu, eval₂_const_uniqueAlgEquiv] at this
      exact this
    rw [this, zero_mul]

end

end IntegrableSystems.CubeType
