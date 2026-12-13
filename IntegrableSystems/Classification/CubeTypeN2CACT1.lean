module

public import IntegrableSystems.Classification.CubeTypeN2CACMobius

/-!
# The terminal step of the `d`-split slice (T1)

Blueprint chapter `Classification_CubeTypeN2CACT1`.

* `slotSlopePoly_mobPull4_of_mono_slice` (`Infinite K`): if the slice `q(·,·,·,a₀)` is
  `κ (a - a₀)(b - a₀)(c - a₀)`, the common pullback `q' = mobPull4 q a₀ 1 1 0` (the Möbius map
  `y ↦ a₀ + 1/y`) has constant last-slot slope `κ`.
* `single_consistent_affine_of_mono_slice`: if moreover `single q` is consistent and `κ ≠ 0`,
  then `q' = κ · affQuad α β (-(αβ)) δ`.
* `base_slice_split_of_mono_slice`: then the base slice `q(a₀,·,·,·)` is fully split,
  `γ (b - a₀)(c - a₀)(d - a₀)`.
* `not_dSplit_of_mono_slice`: hence the base slice is not `ℓ(b,c)(d - a₀)` with `ℓ` bilinear of
  nonzero determinant.
* `eq_zero_of_vanish_on_mobius_graph` (coefficient lemma CL): a slice `q(·,·,·,d₀)` vanishing on
  the two graphs `b = μ(a)` and `c = μ(a)` of a Möbius map `μ` of nonzero determinant is zero.

Scope: the terminal situation of T1 only (hypothesis `hQ`); the T1 branch analysis of race 952
is not formalized, and nothing here excludes T1 in general. Not a CAC classification (no N2, O2
or CAC result); BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Terminal step -/

omit [Field K] in
private theorem t1_update_three (a b c t y : K) :
    Function.update ![a, b, c, t] 3 y = ![a, b, c, y] := by
  funext j
  fin_cases j <;> rfl

omit [Field K] in
private theorem t1_update_three' (p : Fin 4 → K) (y : K) :
    Function.update p 3 y = ![p 0, p 1, p 2, y] := by
  funext j
  fin_cases j <;> rfl

private theorem t1_mobMap_sub {a₀ y : K} (hy : y ≠ 0) : mobMap a₀ 1 1 0 y - a₀ = 1 / y := by
  rw [mobMap, one_mul, add_zero, div_sub' hy, div_left_inj' hy]
  ring

/-- **The pullback has constant slope.** Over an infinite field, if `q` is multi-affine and
`q(a,b,c,a₀) = κ (a - a₀)(b - a₀)(c - a₀)`, then the common pullback by `y ↦ a₀ + 1/y` has
last-slot slope polynomial `C κ`. Project-local (T1 terminal step). -/
theorem slotSlopePoly_mobPull4_of_mono_slice [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ a₀ : K}
    (hQ : ∀ a b c : K, eval ![a, b, c, a₀] q = κ * (a - a₀) * (b - a₀) * (c - a₀)) :
    slotSlopePoly (mobPull4 q a₀ 1 1 0) 3 = C κ := by
  rw [← sub_eq_zero]
  have hg : (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun p hp ↦ ?_
  simp only [map_mul, eval_X] at hp
  have hp0 : p 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hp1 : p 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hp2 : p 2 ≠ 0 := right_ne_zero_of_mul hp
  have h0 : 1 * p 0 + 0 ≠ 0 := by simpa using hp0
  have h1 : 1 * p 1 + 0 ≠ 0 := by simpa using hp1
  have h2 : 1 * p 2 + 0 ≠ 0 := by simpa using hp2
  rw [map_sub, eval_C, eval_slotSlopePoly, slotSlope, t1_update_three', t1_update_three',
    eval_mobPull4_slot3 hq h0 h1 h2, eval_mobPull4_slot3 hq h0 h1 h2]
  have hA := eval_update_affine hq 3 ![mobMap a₀ 1 1 0 (p 0), mobMap a₀ 1 1 0 (p 1),
    mobMap a₀ 1 1 0 (p 2), 0] a₀
  rw [t1_update_three, t1_update_three, hQ, slotSlope, t1_update_three, t1_update_three,
    t1_mobMap_sub hp0, t1_mobMap_sub hp1, t1_mobMap_sub hp2, ← q4Slope] at hA
  have e : (1 * p 0 + 0) * (1 * p 1 + 0) * (1 * p 2 + 0) *
      (q4Slope q (mobMap a₀ 1 1 0 (p 0)) (mobMap a₀ 1 1 0 (p 1)) (mobMap a₀ 1 1 0 (p 2)) * a₀ +
        eval ![mobMap a₀ 1 1 0 (p 0), mobMap a₀ 1 1 0 (p 1), mobMap a₀ 1 1 0 (p 2), 0] q) =
      κ := by
    rw [← hA]
    field_simp
    ring
  linear_combination e

/-- **The pullback is affine.** Over an infinite field, if `q` is multi-affine, `single q` is
consistent, `κ ≠ 0` and `q(a,b,c,a₀) = κ (a - a₀)(b - a₀)(c - a₀)`, then the common pullback by
`y ↦ a₀ + 1/y` is `κ · affQuad α β (-(αβ)) δ`. Project-local (T1 terminal step). -/
theorem single_consistent_affine_of_mono_slice [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {κ a₀ : K}
    (hκ : κ ≠ 0)
    (hQ : ∀ a b c : K, eval ![a, b, c, a₀] q = κ * (a - a₀) * (b - a₀) * (c - a₀)) :
    ∃ α β δ : K, mobPull4 q a₀ 1 1 0 = C κ * affQuad α β (-(α * β)) δ := by
  have hP := slotSlopePoly_mobPull4_of_mono_slice hq hQ
  have hdet : a₀ * 0 - 1 * 1 ≠ (0 : K) := by simp
  have hc' := single_mobPull4_consistent hq hdet hc
    ⟨0, single_regular_of_slotSlopePoly_eq_C hP hκ 0⟩
  exact single_consistent_affine_of_slope_const (mobPull4_degreeOf_le _ _ _ _ _) hκ hP hc'

private theorem t1_lin_ne_zero (a₀ : K) (i : Fin 4) : (C a₀ - X i : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have e := congrArg (eval fun _ ↦ a₀ + 1) h
  simp at e

/-- The pullback of `κ · affQuad α β (-(αβ)) δ` by `(0, -1, -1, a₀)`, written with the factors
`Lᵢ = a₀ - Xᵢ`; valid for every `q` over an infinite field. -/
private theorem t1_explicit [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {κ a₀ α β δ : K} (hα : mobPull4 q a₀ 1 1 0 = C κ * affQuad α β (-(α * β)) δ) :
    q = C κ * (-((C a₀ - X 0) * (C a₀ - X 1) * (C a₀ - X 2)) -
      C (α * β) * ((C a₀ - X 1) * (C a₀ - X 2) * (C a₀ - X 3)) +
      C α * ((C a₀ - X 0) * (C a₀ - X 2) * (C a₀ - X 3)) +
      C β * ((C a₀ - X 0) * (C a₀ - X 1) * (C a₀ - X 3)) -
      C δ * ((C a₀ - X 0) * (C a₀ - X 1) * (C a₀ - X 2) * (C a₀ - X 3))) := by
  have hdet : a₀ * 0 - 1 * 1 ≠ (0 : K) := by simp
  have hinv := mobPull4_mobPull4_inv hq hdet
  have e4 : (a₀ * 0 - 1 * 1) ^ 4 = (1 : K) := by ring
  rw [e4, C_1, one_mul, hα] at hinv
  have hdeg : ∀ i, (C κ * affQuad α β (-(α * β)) δ).degreeOf i ≤ 1 :=
    fun i ↦ hα ▸ mobPull4_degreeOf_le q a₀ 1 1 0 i
  rw [← hinv, ← sub_eq_zero]
  have hg : ∏ i : Fin 4, (C a₀ - X i : MvPolynomial (Fin 4) K) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ t1_lin_ne_zero a₀ i
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun y hy ↦ ?_
  rw [map_prod] at hy
  have hyi : ∀ i, a₀ - y i ≠ 0 := fun i ↦ by
    simpa using Finset.prod_ne_zero_iff.1 hy i (Finset.mem_univ i)
  have hy' : ∀ i, -1 * y i + a₀ ≠ 0 := fun i ↦ by
    rw [neg_one_mul, neg_add_eq_sub]
    exact hyi i
  rw [map_sub, eval_mobPull4_of_ne hdeg hy']
  have h0 := hyi 0
  have h1 := hyi 1
  have h2 := hyi 2
  have h3 := hyi 3
  simp only [Fin.prod_univ_four, affQuad, mobMap, map_mul, map_sub, map_add, map_neg, eval_C,
    eval_X, neg_one_mul, neg_add_eq_sub, zero_mul, zero_add]
  field_simp
  ring

/-- **The base slice is fully split.** Under the hypotheses of
`single_consistent_affine_of_mono_slice`, `q(a₀,b,c,d) = γ (b - a₀)(c - a₀)(d - a₀)`.
Project-local (T1 terminal step). -/
theorem base_slice_split_of_mono_slice [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {κ a₀ : K}
    (hκ : κ ≠ 0)
    (hQ : ∀ a b c : K, eval ![a, b, c, a₀] q = κ * (a - a₀) * (b - a₀) * (c - a₀)) :
    ∃ γ : K, ∀ b c d : K, eval ![a₀, b, c, d] q = γ * (b - a₀) * (c - a₀) * (d - a₀) := by
  obtain ⟨α, β, δ, hα⟩ := single_consistent_affine_of_mono_slice hq hc hκ hQ
  refine ⟨κ * (α * β), fun b c d ↦ ?_⟩
  rw [t1_explicit hq hα]
  simp only [map_mul, map_sub, map_add, map_neg, eval_C, eval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The terminal step excludes T1.** Under the hypotheses of
`single_consistent_affine_of_mono_slice`, the base slice `q(a₀,·,·,·)` is not
`ℓ(b,c)(d - a₀)` with `ℓ = l₀ + l₁b + l₂c + l₃bc` of nonzero determinant `l₀l₃ - l₁l₂`.
Project-local (T1 terminal step; not an exclusion of T1 in general). -/
theorem not_dSplit_of_mono_slice [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {κ a₀ : K}
    (hκ : κ ≠ 0)
    (hQ : ∀ a b c : K, eval ![a, b, c, a₀] q = κ * (a - a₀) * (b - a₀) * (c - a₀))
    {l₀ l₁ l₂ l₃ : K} (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - a₀)) :
    False := by
  obtain ⟨γ, hγ⟩ := base_slice_split_of_mono_slice hq hc hκ hQ
  have e : ∀ b c : K, l₀ + l₁ * b + l₂ * c + l₃ * b * c = γ * (b - a₀) * (c - a₀) := by
    intro b c
    have h := (hs b c (a₀ + 1)).symm.trans (hγ b c (a₀ + 1))
    rw [add_sub_cancel_left, mul_one, mul_one] at h
    exact h
  have e00 := e 0 0
  have e10 := e 1 0
  have e01 := e 0 1
  have e11 := e 1 1
  apply hl
  linear_combination (l₀ + l₁ + l₂ + l₃) * e00 + γ * (0 - a₀) * (0 - a₀) * e11 -
    (l₀ + l₂) * e10 - γ * (1 - a₀) * (0 - a₀) * e01

/-! ## The coefficient lemma -/

/-- A one-variable polynomial over an infinite field vanishing off one point is zero. -/
private theorem t1_poly_eq_zero [Infinite K] (p : Polynomial K) (s : K)
    (h : ∀ a, a ≠ s → p.eval a = 0) : p = 0 := by
  have h2 : (Polynomial.X - Polynomial.C s) * p = 0 := Polynomial.funext fun a ↦ by
    by_cases ha : a = s
    · subst ha
      simp
    · simp [h a ha]
  exact (mul_eq_zero.1 h2).resolve_left (Polynomial.X_sub_C_ne_zero s)

/-- An affine function of `a` vanishing off one point vanishes everywhere. -/
private theorem t1_affine_zero [Infinite K] {A0 A1 s : K} (h : ∀ a, a ≠ s → A0 + A1 * a = 0)
    (a : K) : A0 + A1 * a = 0 := by
  have hp := t1_poly_eq_zero (Polynomial.C A0 + Polynomial.C A1 * Polynomial.X) s
    fun b hb ↦ by simpa using h b hb
  simpa using congrArg (Polynomial.eval a) hp

/-- The key step of CL: if `A(a) (w a + z)² = D(a) (u a + v)²` for affine `A, D`, with `w ≠ 0`
and `u z - v w ≠ 0`, then `A = D = 0`. -/
private theorem t1_key [Infinite K] {w z u v A0 A1 D0 D1 : K} (hw : w ≠ 0)
    (hdet : u * z - v * w ≠ 0)
    (h : ∀ a, (A0 + A1 * a) * (w * a + z) ^ 2 = (D0 + D1 * a) * (u * a + v) ^ 2) (a : K) :
    A0 + A1 * a = 0 ∧ D0 + D1 * a = 0 := by
  set s := -z / w with hs
  have hs0 : w * s + z = 0 := by
    rw [hs]
    field_simp
    ring
  have ht : u * s + v ≠ 0 := by
    intro ht
    apply hdet
    linear_combination u * hs0 - w * ht
  have hD : D0 + D1 * s = 0 := by
    have e := h s
    rw [hs0] at e
    have e' : (D0 + D1 * s) * (u * s + v) ^ 2 = 0 := by rw [← e]; ring
    exact (mul_eq_zero.1 e').resolve_right (pow_ne_zero 2 ht)
  have hlin : ∀ a, w * a + z = w * (a - s) := fun a ↦ by linear_combination hs0
  have hD1 : D1 = 0 := by
    have hp := t1_poly_eq_zero ((Polynomial.C A0 + Polynomial.C A1 * Polynomial.X) *
      Polynomial.C (w ^ 2) * (Polynomial.X - Polynomial.C s) -
      Polynomial.C D1 * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ 2) s fun b hb ↦ by
        have e := h b
        rw [hlin] at e
        have hb' : b - s ≠ 0 := sub_ne_zero.2 hb
        have e' : (b - s) * ((A0 + A1 * b) * w ^ 2 * (b - s) - D1 * (u * b + v) ^ 2) = 0 := by
          linear_combination e + (u * b + v) ^ 2 * hD
        simpa using (mul_eq_zero.1 e').resolve_left hb'
    have e := congrArg (Polynomial.eval s) hp
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, sub_self, mul_zero, zero_sub, neg_eq_zero,
      Polynomial.eval_zero] at e
    exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero 2 ht)
  have hD0 : D0 = 0 := by rw [hD1, zero_mul, add_zero] at hD; exact hD
  refine ⟨t1_affine_zero (s := s) (fun b hb ↦ ?_) a, by rw [hD0, hD1]; ring⟩
  have e := h b
  rw [hD0, hD1, hlin] at e
  have e' : (A0 + A1 * b) * (w * (b - s)) ^ 2 = 0 := by rw [e]; ring
  exact (mul_eq_zero.1 e').resolve_right
    (pow_ne_zero 2 (mul_ne_zero hw (sub_ne_zero.2 hb)))

private theorem t1_aff {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (i : Fin 4)
    (p : Fin 4 → K) (y : K) :
    eval (Function.update p i y) q =
      (eval (Function.update p i 1) q - eval (Function.update p i 0) q) * y +
        eval (Function.update p i 0) q := by
  rw [eval_update_affine hq i p y, slotSlope]

omit [Field K] in
private theorem t1_upd0 (a b c d y : K) : Function.update ![a, b, c, d] 0 y = ![y, b, c, d] := by
  funext j
  fin_cases j <;> rfl

omit [Field K] in
private theorem t1_upd1 (a b c d y : K) : Function.update ![a, b, c, d] 1 y = ![a, y, c, d] := by
  funext j
  fin_cases j <;> rfl

omit [Field K] in
private theorem t1_upd2 (a b c d y : K) : Function.update ![a, b, c, d] 2 y = ![a, b, y, d] := by
  funext j
  fin_cases j <;> rfl

/-- **CL: a slice vanishing on two Möbius graphs is zero.** Over an infinite field, if `q` is
multi-affine, `u z - v w ≠ 0`, `μ = mobMap u v w z`, and for every `a` off the pole and every
`c`, `q(a, μ(a), c, d₀) = 0` and `q(a, c, μ(a), d₀) = 0`, then the slice `q(·,·,·,d₀)` is zero.
Project-local (coefficient lemma of the T1 branches). -/
theorem eq_zero_of_vanish_on_mobius_graph [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {d₀ u v w z : K} (hdet : u * z - v * w ≠ 0)
    (h₁ : ∀ a c : K, w * a + z ≠ 0 → eval ![a, mobMap u v w z a, c, d₀] q = 0)
    (h₂ : ∀ a c : K, w * a + z ≠ 0 → eval ![a, c, mobMap u v w z a, d₀] q = 0) :
    ∀ a b c : K, eval ![a, b, c, d₀] q = 0 := by
  -- affinity in each of the first three slots
  have hA0 : ∀ a b c : K, eval ![a, b, c, d₀] q =
      (eval ![1, b, c, d₀] q - eval ![0, b, c, d₀] q) * a + eval ![0, b, c, d₀] q := by
    intro a b c
    have h := t1_aff hq 0 ![a, b, c, d₀] a
    rwa [t1_upd0, t1_upd0, t1_upd0] at h
  have hA1 : ∀ a b c : K, eval ![a, b, c, d₀] q =
      (eval ![a, 1, c, d₀] q - eval ![a, 0, c, d₀] q) * b + eval ![a, 0, c, d₀] q := by
    intro a b c
    have h := t1_aff hq 1 ![a, b, c, d₀] b
    rwa [t1_upd1, t1_upd1, t1_upd1] at h
  have hA2 : ∀ a b c : K, eval ![a, b, c, d₀] q =
      (eval ![a, b, 1, d₀] q - eval ![a, b, 0, d₀] q) * c + eval ![a, b, 0, d₀] q := by
    intro a b c
    have h := t1_aff hq 2 ![a, b, c, d₀] c
    rwa [t1_upd2, t1_upd2, t1_upd2] at h
  -- the four coefficient functions `α, β, γ, δ` of the slice
  set α : K → K := fun a ↦ eval ![a, 0, 0, d₀] q with hα
  set β : K → K := fun a ↦ eval ![a, 1, 0, d₀] q - eval ![a, 0, 0, d₀] q with hβ
  set γ : K → K := fun a ↦ eval ![a, 0, 1, d₀] q - eval ![a, 0, 0, d₀] q with hγ
  set δ : K → K := fun a ↦ eval ![a, 1, 1, d₀] q - eval ![a, 1, 0, d₀] q -
    eval ![a, 0, 1, d₀] q + eval ![a, 0, 0, d₀] q with hδ
  have hbil : ∀ a b c : K, eval ![a, b, c, d₀] q = α a + β a * b + γ a * c + δ a * b * c := by
    intro a b c
    have e1 := hA1 a b c
    have e2 := hA2 a 1 c
    have e3 := hA2 a 0 c
    rw [e1, e2, e3]
    simp only [hα, hβ, hγ, hδ]
    ring
  -- each coefficient function is affine in `a`
  have haff : ∀ (f : K → K), (∀ a, f a = f 0 + (f 1 - f 0) * a) →
      ∀ s : K, (∀ a, a ≠ s → f a = 0) → ∀ a, f a = 0 := by
    intro f hf s hs a
    rw [hf a]
    exact t1_affine_zero (s := s) (fun b hb ↦ by rw [← hf b]; exact hs b hb) a
  have hαa : ∀ a, α a = α 0 + (α 1 - α 0) * a := fun a ↦ by
    simp only [hα]
    rw [hA0 a 0 0]
    ring
  have hβa : ∀ a, β a = β 0 + (β 1 - β 0) * a := fun a ↦ by
    simp only [hβ]
    rw [hA0 a 1 0, hA0 a 0 0]
    ring
  have hγa : ∀ a, γ a = γ 0 + (γ 1 - γ 0) * a := fun a ↦ by
    simp only [hγ]
    rw [hA0 a 0 1, hA0 a 0 0]
    ring
  have hδa : ∀ a, δ a = δ 0 + (δ 1 - δ 0) * a := fun a ↦ by
    simp only [hδ]
    rw [hA0 a 1 1, hA0 a 1 0, hA0 a 0 1, hA0 a 0 0]
    ring
  -- the exceptional point
  obtain ⟨s, hs⟩ : ∃ s : K, ∀ a, a ≠ s → w * a + z ≠ 0 := by
    by_cases hw : w = 0
    · refine ⟨0, fun a _ ↦ ?_⟩
      rw [hw, zero_mul, zero_add]
      rintro rfl
      exact hdet (by rw [hw]; ring)
    · refine ⟨-z / w, fun a ha he ↦ ha ?_⟩
      field_simp
      linear_combination he
  -- relations at a good point
  have hrel : ∀ a, w * a + z ≠ 0 →
      α a + β a * mobMap u v w z a = 0 ∧ γ a + δ a * mobMap u v w z a = 0 ∧
        β a + δ a * mobMap u v w z a = 0 := by
    intro a ha
    have e10 := h₁ a 0 ha
    have e11 := h₁ a 1 ha
    have e20 := h₂ a 0 ha
    have e21 := h₂ a 1 ha
    rw [hbil] at e10 e11 e20 e21
    refine ⟨by linear_combination e10, by linear_combination e11 - e10,
      by linear_combination e21 - e20⟩
  have hmob : ∀ a, w * a + z ≠ 0 → mobMap u v w z a * (w * a + z) = u * a + v := fun a ha ↦ by
    rw [mobMap, div_mul_cancel₀ _ ha]
  have hid : ∀ a, (α 0 + (α 1 - α 0) * a) * (w * a + z) ^ 2 =
      (δ 0 + (δ 1 - δ 0) * a) * (u * a + v) ^ 2 := by
    have hp := t1_poly_eq_zero
      ((Polynomial.C (α 0) + Polynomial.C (α 1 - α 0) * Polynomial.X) *
          (Polynomial.C w * Polynomial.X + Polynomial.C z) ^ 2 -
        (Polynomial.C (δ 0) + Polynomial.C (δ 1 - δ 0) * Polynomial.X) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ 2) s fun a ha ↦ by
      have ha' := hs a ha
      obtain ⟨r1, -, r3⟩ := hrel a ha'
      have hm := hmob a ha'
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      rw [← hαa, ← hδa]
      linear_combination (w * a + z) ^ 2 * r1 -
        mobMap u v w z a * (w * a + z) ^ 2 * r3 +
        δ a * (mobMap u v w z a * (w * a + z) + (u * a + v)) * hm
    intro a
    have e := congrArg (Polynomial.eval a) hp
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero] at e
    linear_combination e
  -- `α = δ = 0`
  have hzero : ∀ a, α a = 0 ∧ δ a = 0 := by
    intro a
    rw [hαa, hδa]
    by_cases hw : w = 0
    · have hu : u ≠ 0 := fun hu ↦ hdet (by rw [hu, hw]; ring)
      have hdet' : w * v - z * u ≠ 0 := fun e ↦ hdet (by linear_combination -e)
      exact (t1_key hu hdet' (fun b ↦ (hid b).symm) a).symm
    · exact t1_key hw hdet hid a
  -- then `β = γ = 0` off the pole, hence everywhere
  have hβ0 : ∀ a, β a = 0 := haff β hβa s fun a ha ↦ by
    obtain ⟨-, -, r3⟩ := hrel a (hs a ha)
    rw [(hzero a).2, zero_mul, add_zero] at r3
    exact r3
  have hγ0 : ∀ a, γ a = 0 := haff γ hγa s fun a ha ↦ by
    obtain ⟨-, r2, -⟩ := hrel a (hs a ha)
    rw [(hzero a).2, zero_mul, add_zero] at r2
    exact r2
  intro a b c
  rw [hbil, (hzero a).1, (hzero a).2, hβ0, hγ0]
  ring

end

end IntegrableSystems.CubeType
