module

public import IntegrableSystems.Classification.CubeTypeN2CACAdjacent
public import IntegrableSystems.Classification.CubeTypeN2CACPairFree
public import IntegrableSystems.Classification.CubeTypeN2CACT1

/-!
# T1: the slice at the top root is a product of three linear factors

Blueprint chapter `Classification_CubeTypeN2CACT1Placement`.

* `false_of_slice3_zero` (infinite `K`): an irreducible multi-affine `q` with all four variables
  has no identically vanishing slice `q(·,·,·,t)`.
* `t1_slice_zero_slot2` (Lemma A): for an irreducible multi-affine full-support `q` with
  consistent single system and a T1 slice `q(a₀,b,c,d) = ℓ(b,c)(d - d₀)` (`ℓ` bilinear with
  `l₀ l₃ - l₁ l₂ ≠ 0`), the top-root slice vanishes on `c = a₀`.
* `eval_quadSwap12`, `degreeOf_quadSwap12`, `irreducible_quadSwap12`, `mem_vars_quadSwap12`
  (any field): the slot swap `b ↔ c` preserves the hypotheses.
* `t1_slice_zero_slot1`, `t1_mono_slice`: under the same hypotheses the top-root slice vanishes
  on `b = a₀`, and `q(a, b, c, d₀) = κ (a - a₀)(b - a₀)(c - a₀)` with `κ ≠ 0`.
* `not_single_consistent_of_dSplit_diag`: T1 with `a₀ = d₀` is empty.
* `eval_rev_recip_of_noPair03`, `not_single_consistent_of_noPair03`,
  `not_single_consistent_of_noPair03_rev`: the `{0,3}`-free stratum with either nonzero minor
  (`q_{012} q_0 - q_{02} q_{01}` resp. `q_{123} q_3 - q_{13} q_{23}`, explicit hypotheses) is empty.

Scope: this file: T1 with `a₀ = d₀` and the `{0,3}` stratum with a nonzero minor only. General
T1 is `not_single_consistent_of_dSplit` (both `a₀ = d₀` and `a₀ ≠ d₀`) and
`not_single_consistent_of_dSplit_inf` (top root at infinity) in module
`IntegrableSystems.Classification.CubeTypeN2CACCover`, which combine this file's
`not_single_consistent_of_dSplit_diag` and `t1_mono_slice` with the ConstSlice file's
off-diagonal slice `not_single_consistent_of_dSplit_offDiag` (and `eval_mobPull4_of_dSplit_inf`); hypotheses there: `CharZero K`,
multi-affine, irreducible, all four variables, consistent single system, `l₀ l₃ - l₁ l₂ ≠ 0`
(`_inf` also `m₀ ≠ 0`). Not a CAC, N2 or O2 classification; BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — slot interpolation and pencils -/

private theorem tp_slot_interp {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (v : K → Fin 4 → K) (hv : ∀ y, v y = Function.update (v 0) i y) (y : K) :
    eval (v y) q = eval (v 0) q + y * (eval (v 1) q - eval (v 0) q) := by
  have h := eval_update_affine hq i (v 0) y
  rw [slotSlope, ← hv y, ← hv 1, ← hv 0] at h
  rw [h]
  ring

private theorem tp_i0 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1) (y b c d : K) :
    eval ![y, b, c, d] q = eval ![0, b, c, d] q + y * (eval ![1, b, c, d] q - eval ![0, b, c, d] q) :=
  tp_slot_interp hq 0 (fun y ↦ ![y, b, c, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) y

private theorem tp_i1 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1) (a y c d : K) :
    eval ![a, y, c, d] q = eval ![a, 0, c, d] q + y * (eval ![a, 1, c, d] q - eval ![a, 0, c, d] q) :=
  tp_slot_interp hq 1 (fun y ↦ ![a, y, c, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) y

private theorem tp_i2 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1) (a b y d : K) :
    eval ![a, b, y, d] q = eval ![a, b, 0, d] q + y * (eval ![a, b, 1, d] q - eval ![a, b, 0, d] q) :=
  tp_slot_interp hq 2 (fun y ↦ ![a, b, y, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) y

private theorem tp_i3 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1) (a b c y : K) :
    eval ![a, b, c, y] q = eval ![a, b, c, 0] q + y * (eval ![a, b, c, 1] q - eval ![a, b, c, 0] q) :=
  tp_slot_interp hq 3 (fun y ↦ ![a, b, c, y]) (fun y ↦ by funext j; fin_cases j <;> rfl) y

/-- The zero set of a nonzero affine function is finite. -/
private theorem tp_affine_zero_finite {u v : K} (h : u ≠ 0 ∨ v ≠ 0) :
    Set.Finite {x : K | u + v * x = 0} := by
  refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
  have hx' : u + v * x = 0 := hx
  have hy' : u + v * y = 0 := hy
  by_cases hv : v = 0
  · rw [hv] at hx'
    exact absurd (by simpa using hx') (h.resolve_right (not_not.2 hv))
  · exact mul_left_cancel₀ hv (by linear_combination hx' - hy')

/-- An affine function with infinitely many zeros has zero coefficients. -/
private theorem tp_affine_eq_zero {u v : K} (h : Set.Infinite {x : K | u + v * x = 0}) :
    u = 0 ∧ v = 0 := by
  by_contra hne
  rw [not_and_or] at hne
  exact h (tp_affine_zero_finite hne)

/-- A quadratic in one variable with infinitely many roots has zero coefficients. -/
private theorem tp_quad_coeffs_eq_zero {c₀ c₁ c₂ : K}
    (h : Set.Infinite {a : K | c₀ + c₁ * a + c₂ * a ^ 2 = 0}) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  set P : Polynomial K := Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
    Polynomial.C c₀ with hP
  have hroot : Set.Infinite {a : K | P.IsRoot a} := by
    refine h.mono fun a ha ↦ ?_
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at ha ⊢
    linear_combination ha
  have h0 := Polynomial.eq_zero_of_infinite_isRoot P hroot
  have e0 := congrArg (fun P : Polynomial K ↦ P.coeff 0) h0
  have e1 := congrArg (fun P : Polynomial K ↦ P.coeff 1) h0
  have e2 := congrArg (fun P : Polynomial K ↦ P.coeff 2) h0
  simp [hP, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

/-- A difference of products of affine functions with infinitely many zeros vanishes. -/
private theorem tp_prod_affine_eq_of_infinite {f₁ f₂ f₃ f₄ : K → K}
    (h₁ : ∀ y, f₁ y = f₁ 0 + y * (f₁ 1 - f₁ 0)) (h₂ : ∀ y, f₂ y = f₂ 0 + y * (f₂ 1 - f₂ 0))
    (h₃ : ∀ y, f₃ y = f₃ 0 + y * (f₃ 1 - f₃ 0)) (h₄ : ∀ y, f₄ y = f₄ 0 + y * (f₄ 1 - f₄ 0))
    (h : Set.Infinite {y | f₁ y * f₂ y = f₃ y * f₄ y}) (y : K) : f₁ y * f₂ y = f₃ y * f₄ y := by
  obtain ⟨c0, c1, c2⟩ := tp_quad_coeffs_eq_zero
    (c₀ := f₁ 0 * f₂ 0 - f₃ 0 * f₄ 0)
    (c₁ := f₁ 0 * (f₂ 1 - f₂ 0) + (f₁ 1 - f₁ 0) * f₂ 0 - f₃ 0 * (f₄ 1 - f₄ 0) -
      (f₃ 1 - f₃ 0) * f₄ 0)
    (c₂ := (f₁ 1 - f₁ 0) * (f₂ 1 - f₂ 0) - (f₃ 1 - f₃ 0) * (f₄ 1 - f₄ 0)) <| by
    refine h.mono fun x hx ↦ ?_
    have hx' : f₁ x * f₂ x = f₃ x * f₄ x := hx
    show _ = _
    linear_combination hx' - f₂ x * h₁ x - (f₁ 0 + x * (f₁ 1 - f₁ 0)) * h₂ x + f₄ x * h₃ x +
      (f₃ 0 + x * (f₃ 1 - f₃ 0)) * h₄ x
  linear_combination c0 + y * c1 + y ^ 2 * c2 + f₂ y * h₁ y +
    (f₁ 0 + y * (f₁ 1 - f₁ 0)) * h₂ y - f₄ y * h₃ y - (f₃ 0 + y * (f₃ 1 - f₃ 0)) * h₄ y

/-- The swap determinant `q4SwapDet q a c` is quadratic in `c`. -/
private theorem tp_swapDet_C_of_infinite {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {a : K} (h : Set.Infinite {c | q4SwapDet q a c = 0}) (c : K) : q4SwapDet q a c = 0 := by
  have := tp_prod_affine_eq_of_infinite (f₁ := fun y ↦ eval ![a, 1, y, 0] q)
    (f₂ := fun y ↦ eval ![a, 0, y, 1] q) (f₃ := fun y ↦ eval ![a, 0, y, 0] q)
    (f₄ := fun y ↦ eval ![a, 1, y, 1] q) (tp_i2 hq a 1 · 0) (tp_i2 hq a 0 · 1)
    (tp_i2 hq a 0 · 0) (tp_i2 hq a 1 · 1) (h.mono fun y hy ↦ sub_eq_zero.1 hy) c
  exact sub_eq_zero.2 this

/-- The `b`-pencil at fixed `(a, c)` with nonzero swap determinant: the last slope vanishes for
finitely many `b`. -/
private theorem tp_pencil_finite {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {a c : K} (h : q4SwapDet q a c ≠ 0) : Set.Finite {b | q4Slope q a b c = 0} := by
  have hs : ∀ b, q4Slope q a b c = (eval ![a, 0, c, 1] q - eval ![a, 0, c, 0] q) +
      (eval ![a, 1, c, 1] q - eval ![a, 1, c, 0] q - eval ![a, 0, c, 1] q +
        eval ![a, 0, c, 0] q) * b := fun b ↦ by
    rw [q4Slope, tp_i1 hq a b c 1, tp_i1 hq a b c 0]; ring
  refine (tp_affine_zero_finite (u := eval ![a, 0, c, 1] q - eval ![a, 0, c, 0] q)
    (v := eval ![a, 1, c, 1] q - eval ![a, 1, c, 0] q - eval ![a, 0, c, 1] q +
      eval ![a, 0, c, 0] q) ?_).subset fun b hb ↦ ?_
  · by_contra hne
    push Not at hne
    apply h
    rw [q4SwapDet]
    linear_combination (eval ![a, 1, c, 0] q - eval ![a, 0, c, 0] q) * hne.1 -
      eval ![a, 0, c, 0] q * hne.2
  · have hb' : q4Slope q a b c = 0 := hb
    rw [hs] at hb'
    exact hb'

/-- The `b`-pencil at fixed `(a, c)` with nonzero swap determinant: the last-slot solve is
injective where the slope is nonzero. -/
private theorem tp_pencil_injOn {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {a c : K} (h : q4SwapDet q a c ≠ 0) :
    Set.InjOn (fun b ↦ q4Solve q a b c) {b | q4Slope q a b c ≠ 0} := by
  intro x hx y hy hxy
  have hx' : q4Slope q a x c ≠ 0 := hx
  have hy' : q4Slope q a y c ≠ 0 := hy
  simp only [q4Solve, div_eq_div_iff hx' hy'] at hxy
  rw [q4Slope, q4Slope, tp_i1 hq a x c 1, tp_i1 hq a x c 0, tp_i1 hq a y c 1,
    tp_i1 hq a y c 0] at hxy
  have e : q4SwapDet q a c * (x - y) = 0 := by
    rw [q4SwapDet]
    linear_combination -hxy
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left h)

/-! ## A vanishing slice -/

private theorem tp_not_isUnit_of_eval {p : MvPolynomial (Fin 4) K} {x y : Fin 4 → K}
    (h : eval x p ≠ eval y p) : ¬IsUnit p := fun hu ↦ by
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  apply h
  rw [hr, eval_C, eval_C]

/-- **A vanishing top slice is impossible** (infinite `K`): an irreducible multi-affine `q`
involving all four variables has no `t` with `q(a, b, c, t) = 0` for all `a, b, c`.
Project-local (T1 placement, chapter `Classification_CubeTypeN2CACT1Placement`). -/
theorem false_of_slice3_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) {t : K}
    (h : ∀ a b c : K, eval ![a, b, c, t] q = 0) : False := by
  have hfac : q = (X 3 - C t) * slotSlopePoly q 3 := by
    apply MvPolynomial.funext
    intro x
    have h3 := eval_update_affine hq 3 x (x 3)
    have ht := eval_update_affine hq 3 x t
    have hx : Function.update x 3 t = ![x 0, x 1, x 2, t] := by
      funext j
      fin_cases j <;> rfl
    rw [hx, h] at ht
    rw [Function.update_eq_self] at h3
    rw [map_mul, eval_slotSlopePoly, h3]
    simp only [map_sub, eval_X, eval_C]
    linear_combination -ht
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · refine tp_not_isUnit_of_eval (x := fun _ ↦ t) (y := fun _ ↦ t + 1) ?_ hu
    simp
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have h0 := hv 0
    rw [hfac, hr] at h0
    have h1 := vars_mul _ _ h0
    rw [Finset.mem_union, vars_C] at h1
    rcases h1 with h1 | h1
    · have h2 := vars_sub_subset _ h1
      rw [Finset.mem_union, vars_X, vars_C] at h2
      simp at h2
    · simp at h1

/-! ## Lemma A: the top-root slice vanishes on `c = a₀` -/

/-- `ℓ(·, m)` is a nonzero affine function when `l₀ l₃ - l₁ l₂ ≠ 0`. -/
private theorem tp_ell_ne {l₀ l₁ l₂ l₃ : K} (hl : l₀ * l₃ - l₁ * l₂ ≠ 0) (m : K) :
    l₀ + l₂ * m ≠ 0 ∨ l₁ + l₃ * m ≠ 0 := by
  by_contra h
  push Not at h
  exact hl (by linear_combination l₃ * h.1 - l₂ * h.2)

/-- Case 2 of Lemma A: a nonzero swap determinant at `c = a₀` is impossible. -/
private theorem tp_case2 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ d₀ l₀ l₁ l₂ l₃ : K}
    (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - d₀))
    {x : K} (hx : q4SwapDet q x a₀ ≠ 0) : False := by
  have hφinj := tp_pencil_injOn hq hx
  have hφfin := tp_pencil_finite hq hx
  have hswF : Set.Finite {z | q4SwapDet q x z = 0} := by
    by_contra hinf
    exact hx (tp_swapDet_C_of_infinite hq (Set.not_finite.1 hinf) a₀)
  set G : Set K := {y | y ≠ a₀ ∧ q4Slope q x y a₀ ≠ 0 ∧ q4SwapDet q x y ≠ 0} with hGdef
  have hG : G.Infinite := by
    refine (((Set.finite_singleton a₀).union hφfin).union hswF).infinite_compl.mono
      fun y hy ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or] at hy
    exact ⟨hy.1.1, hy.1.2, hy.2⟩
  -- for each `y₂ ∈ G`, the slice vanishes on `c = φ(y₂)`
  have key : ∀ y₂ ∈ G, ∀ a b : K, eval ![a, b, q4Solve q x y₂ a₀, d₀] q = 0 := by
    rintro y₂ ⟨hy₂a, hy₂s, hy₂w⟩
    set m := q4Solve q x y₂ a₀ with hm
    have hZ : Set.Finite {b | l₀ + l₁ * b + l₂ * m + l₃ * b * m = 0} :=
      (tp_affine_zero_finite (tp_ell_ne hl m)).subset fun b hb ↦ by
        have hb' : l₀ + l₁ * b + l₂ * m + l₃ * b * m = 0 := hb
        show _ = _
        linear_combination hb'
    have hpre : Set.Finite {y | q4Slope q x y a₀ ≠ 0 ∧
        q4Solve q x y a₀ ∈ {b | l₀ + l₁ * b + l₂ * m + l₃ * b * m = 0}} :=
      Set.Finite.of_finite_image (f := fun y ↦ q4Solve q x y a₀)
        (hZ.subset (by rintro _ ⟨y, ⟨-, hy⟩, rfl⟩; exact hy)) (hφinj.mono fun y hy ↦ hy.1)
    have hs2F := tp_pencil_finite hq hy₂w
    have hinj2 := tp_pencil_injOn hq hy₂w
    set H : Set K := {y₁ | q4Slope q x y₁ y₂ ≠ 0 ∧ q4Slope q x y₁ a₀ ≠ 0 ∧
      l₀ + l₁ * q4Solve q x y₁ a₀ + l₂ * m + l₃ * q4Solve q x y₁ a₀ * m ≠ 0} with hHdef
    have hH : H.Infinite := by
      refine ((hs2F.union hφfin).union hpre).infinite_compl.mono fun y hy ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hy
      exact ⟨hy.1.1, hy.1.2, fun h ↦ hy.2 hy.1.2 h⟩
    have hzero : ∀ y₁ ∈ H, eval ![y₂, q4Solve q x y₁ y₂, m, d₀] q = 0 := by
      rintro y₁ ⟨k1, k3, hℓ⟩
      have key := single_cross_AC_of_consistent (p := ![x, y₁, y₂, a₀]) hq hc k1 hy₂s k3
      change eval ![a₀, q4Solve q x y₁ a₀, m, 0] q *
          q4Slope q y₂ (q4Solve q x y₁ y₂) m =
        eval ![y₂, q4Solve q x y₁ y₂, m, 0] q *
          q4Slope q a₀ (q4Solve q x y₁ a₀) m at key
      have hS : q4Slope q a₀ (q4Solve q x y₁ a₀) m = l₀ + l₁ * q4Solve q x y₁ a₀ + l₂ * m +
          l₃ * q4Solve q x y₁ a₀ * m := by
        rw [q4Slope, hs, hs]; ring
      rw [hS, hs] at key
      rw [tp_i3 hq]
      have e : (l₀ + l₁ * q4Solve q x y₁ a₀ + l₂ * m + l₃ * q4Solve q x y₁ a₀ * m) *
          (eval ![y₂, q4Solve q x y₁ y₂, m, 0] q +
            d₀ * q4Slope q y₂ (q4Solve q x y₁ y₂) m) = 0 := by
        linear_combination -key
      rw [q4Slope] at e
      exact (mul_eq_zero.1 e).resolve_left hℓ
    have himg := hH.image (hinj2.mono (s₁ := H) fun y hy ↦ hy.1)
    have hb : ∀ b, eval ![y₂, b, m, d₀] q = 0 := by
      have hinf : Set.Infinite {t : K | eval ![y₂, 0, m, d₀] q +
          (eval ![y₂, 1, m, d₀] q - eval ![y₂, 0, m, d₀] q) * t = 0} := by
        refine himg.mono ?_
        rintro _ ⟨y₁, hy₁, rfl⟩
        show _ = _
        rw [mul_comm, ← tp_i1 hq]
        exact hzero y₁ hy₁
      obtain ⟨u0, u1⟩ := tp_affine_eq_zero hinf
      intro b
      rw [tp_i1 hq, u1, u0]
      ring
    intro a b
    have e1 := tp_i0 hq a b m d₀
    have e2 := tp_i0 hq y₂ b m d₀
    have e3 := tp_i0 hq a₀ b m d₀
    rw [hb] at e2
    rw [hs, sub_self, mul_zero] at e3
    have hsl : eval ![1, b, m, d₀] q - eval ![0, b, m, d₀] q = 0 := by
      have : (y₂ - a₀) * (eval ![1, b, m, d₀] q - eval ![0, b, m, d₀] q) = 0 := by
        linear_combination e3 - e2
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hy₂a)
    rw [e1, hsl]
    linear_combination -e3 - a₀ * hsl
  have himg := hG.image (hφinj.mono (s₁ := G) fun y hy ↦ hy.2.1)
  refine false_of_slice3_zero hq hirr hv (t := d₀) fun a b c ↦ ?_
  have hinf : Set.Infinite {t : K | eval ![a, b, 0, d₀] q +
      (eval ![a, b, 1, d₀] q - eval ![a, b, 0, d₀] q) * t = 0} := by
    refine himg.mono ?_
    rintro _ ⟨y₂, hy₂, rfl⟩
    show _ = _
    rw [mul_comm, ← tp_i2 hq]
    exact key y₂ hy₂ a b
  obtain ⟨u0, u1⟩ := tp_affine_eq_zero hinf
  rw [tp_i2 hq, u1, u0]
  ring

/-- Case 1 of Lemma A: a swap determinant vanishing identically at `c = a₀` forces the claim
(otherwise the slice at `c = a₀` is split). -/
private theorem tp_case1 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ d₀ l₀ l₁ l₂ l₃ : K}
    (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - d₀))
    (hΔ : ∀ a, q4SwapDet q a a₀ = 0) (a b : K) : eval ![a, b, a₀, d₀] q = 0 := by
  have h3 : ∀ a b d, eval ![a, b, a₀, d] q =
      eval ![a, b, a₀, d₀] q + (d - d₀) * q4Slope q a b a₀ := by
    intro a b d
    rw [q4Slope, tp_i3 hq a b a₀ d, tp_i3 hq a b a₀ d₀]
    ring
  obtain ⟨α, β, hF⟩ : ∃ α β : K, ∀ a b, eval ![a, b, a₀, d₀] q = (a - a₀) * (α + β * b) := by
    refine ⟨eval ![a₀ + 1, 0, a₀, d₀] q,
      eval ![a₀ + 1, 1, a₀, d₀] q - eval ![a₀ + 1, 0, a₀, d₀] q, fun a b ↦ ?_⟩
    have e1 := tp_i0 hq a b a₀ d₀
    have e2 := tp_i0 hq a₀ b a₀ d₀
    have e3 := tp_i0 hq (a₀ + 1) b a₀ d₀
    have e4 := tp_i1 hq (a₀ + 1) b a₀ d₀
    rw [hs, sub_self, mul_zero] at e2
    linear_combination e1 - e2 + (a - a₀) * (e4 - e3 + e2)
  obtain ⟨s0, s1, t0, t1, hσ⟩ : ∃ s0 s1 t0 t1 : K, ∀ a b,
      q4Slope q a b a₀ = (s0 + s1 * a) + (t0 + t1 * a) * b := by
    refine ⟨q4Slope q 0 0 a₀, q4Slope q 1 0 a₀ - q4Slope q 0 0 a₀,
      q4Slope q 0 1 a₀ - q4Slope q 0 0 a₀,
      q4Slope q 1 1 a₀ - q4Slope q 1 0 a₀ - (q4Slope q 0 1 a₀ - q4Slope q 0 0 a₀),
      fun a b ↦ ?_⟩
    simp only [q4Slope]
    rw [tp_i1 hq a b a₀ 1, tp_i1 hq a b a₀ 0, tp_i0 hq a 0 a₀ 1, tp_i0 hq a 0 a₀ 0,
      tp_i0 hq a 1 a₀ 1, tp_i0 hq a 1 a₀ 0]
    ring
  have hdet : ∀ a, q4SwapDet q a a₀ =
      (a - a₀) * (β * (s0 + s1 * a) - α * (t0 + t1 * a)) := by
    intro a
    rw [q4SwapDet, h3 a 1 0, h3 a 0 1, h3 a 0 0, h3 a 1 1, hF a 1, hF a 0, hσ a 1, hσ a 0]
    ring
  -- the affine function `β S - α T` vanishes identically
  obtain ⟨y, hy⟩ := (Set.finite_singleton a₀ |>.union (Set.finite_singleton (a₀ + 1))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hy
  have g1 : β * (s0 + s1 * (a₀ + 1)) - α * (t0 + t1 * (a₀ + 1)) = 0 := by
    have := hdet (a₀ + 1)
    rw [hΔ, add_sub_cancel_left, one_mul] at this
    exact this.symm
  have g2 : β * (s0 + s1 * y) - α * (t0 + t1 * y) = 0 := by
    have := hdet y
    rw [hΔ] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 hy.1)
  have v0 : β * s1 - α * t1 = 0 := by
    have : (β * s1 - α * t1) * (a₀ + 1 - y) = 0 := by linear_combination g1 - g2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm hy.2))
  have u0 : β * s0 - α * t0 = 0 := by linear_combination g2 - y * v0
  -- the slope at `a₀` is `ℓ(·, a₀)`
  have hσ0 : ∀ b, (s0 + s1 * a₀) + (t0 + t1 * a₀) * b = l₀ + l₁ * b + l₂ * a₀ + l₃ * b * a₀ := by
    intro b
    rw [← hσ, q4Slope, hs, hs]
    ring
  have hS0 := hσ0 0
  have hS1 := hσ0 1
  by_cases hαβ : α = 0 ∧ β = 0
  · rw [hF, hαβ.1, hαβ.2]
    ring
  exfalso
  have hl' : α ≠ 0 ∨ β ≠ 0 := by tauto
  obtain ⟨γ₀, γ₁, hs0, hs1, ht0, ht1⟩ : ∃ γ₀ γ₁ : K, s0 = α * γ₀ ∧ s1 = α * γ₁ ∧
      t0 = β * γ₀ ∧ t1 = β * γ₁ := by
    rcases hl' with hα | hβ
    · refine ⟨s0 / α, s1 / α, by field_simp, by field_simp, ?_, ?_⟩
      · field_simp
        linear_combination -u0
      · field_simp
        linear_combination -v0
    · refine ⟨t0 / β, t1 / β, ?_, ?_, by field_simp, by field_simp⟩
      · field_simp
        linear_combination u0
      · field_simp
        linear_combination v0
  have hγ : γ₀ + γ₁ * a₀ ≠ 0 := by
    intro hγ
    apply hl
    have e1 : l₀ + l₂ * a₀ = 0 := by
      linear_combination -hS0 + α * hγ + hs0 + a₀ * hs1
    have e2 : l₁ + l₃ * a₀ = 0 := by
      linear_combination -hS1 + hS0 + β * hγ + ht0 + a₀ * ht1
    linear_combination l₃ * e1 - l₂ * e2
  refine not_single_consistent_of_slot2Split hq hirr hv hc (c₀ := a₀) (l₀ := α) (l₁ := β)
    (m₀₀ := -a₀ - γ₀ * d₀) (m₀₁ := 1 - γ₁ * d₀) (m₁₀ := γ₀) (m₁₁ := γ₁) hl' ?_ ?_
  · intro h
    exact hγ (by linear_combination -h)
  · intro a b d
    rw [h3, hF, hσ, hs0, hs1, ht0, ht1]
    ring

/-- **Lemma A: the top-root slice vanishes on `c = a₀`** (infinite `K`). Let `q` be
multi-affine, irreducible, with all four variables and consistent single system, and let
`q(a₀, b, c, d) = ℓ(b, c)(d - d₀)` with `ℓ = l₀ + l₁ b + l₂ c + l₃ b c`, `l₀ l₃ - l₁ l₂ ≠ 0` (a
T1 slice). Then `q(a, b, a₀, d₀) = 0` for all `a, b`. Project-local (T1 placement). -/
theorem t1_slice_zero_slot2 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ d₀ l₀ l₁ l₂ l₃ : K}
    (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - d₀))
    (a b : K) : eval ![a, b, a₀, d₀] q = 0 := by
  by_cases hΔ : ∀ x, q4SwapDet q x a₀ = 0
  · exact tp_case1 hq hirr hv hc hl hs hΔ a b
  · push Not at hΔ
    obtain ⟨x, hx⟩ := hΔ
    exact (tp_case2 hq hirr hv hc hl hs hx).elim

/-! ## The mirror and the three-factor slice -/

/-- **Evaluation of the slot swap** `b ↔ c` (any field). Project-local (T1 placement). -/
theorem eval_quadSwap12 (q : MvPolynomial (Fin 4) K) (a b c d : K) :
    eval ![a, b, c, d] (quadSwap12 q) = eval ![a, c, b, d] q := by
  have h : (![a, b, c, d] : Fin 4 → K) ∘ Equiv.swap (1 : Fin 4) 2 = ![a, c, b, d] := by
    funext i
    fin_cases i <;> rfl
  rw [quadSwap12, eval_rename, h]

private theorem tp_degreeOf_swap (q : MvPolynomial (Fin 4) K) (i : Fin 4) :
    (quadSwap12 q).degreeOf i = q.degreeOf (Equiv.swap (1 : Fin 4) 2 i) := by
  conv_lhs => rw [← Equiv.swap_apply_self (1 : Fin 4) 2 i]
  exact degreeOf_rename_of_injective (Equiv.injective _) _

/-- **The slot swap preserves multi-affinity** (any field). Project-local (T1 placement). -/
theorem degreeOf_quadSwap12 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (i : Fin 4) : (quadSwap12 q).degreeOf i ≤ 1 := by
  rw [tp_degreeOf_swap]
  exact hq _

/-- **The slot swap preserves irreducibility** (any field): renaming along a permutation is an
algebra automorphism. Project-local (T1 placement). -/
theorem irreducible_quadSwap12 {q : MvPolynomial (Fin 4) K} (h : Irreducible q) :
    Irreducible (quadSwap12 q) :=
  (MulEquiv.irreducible_iff
    (renameEquiv K (Equiv.swap (1 : Fin 4) 2)).toMulEquiv).2 h

/-- **The slot swap preserves full support** (any field). Project-local (T1 placement). -/
theorem mem_vars_quadSwap12 {q : MvPolynomial (Fin 4) K} (hv : ∀ i, i ∈ q.vars) (i : Fin 4) :
    i ∈ (quadSwap12 q).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, tp_degreeOf_swap]
  exact mem_vars_iff_degreeOf_ne_zero.1 (hv _)

/-- **The top-root slice vanishes on `b = a₀`** (infinite `K`), under the hypotheses of
`t1_slice_zero_slot2`. Project-local (T1 placement). -/
theorem t1_slice_zero_slot1 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ d₀ l₀ l₁ l₂ l₃ : K}
    (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - d₀))
    (a c : K) : eval ![a, a₀, c, d₀] q = 0 := by
  have h := t1_slice_zero_slot2 (degreeOf_quadSwap12 hq) (irreducible_quadSwap12 hirr)
    (mem_vars_quadSwap12 hv) ((single_swap12_consistent_iff q).2 hc) (a₀ := a₀) (d₀ := d₀)
    (l₀ := l₀) (l₁ := l₂) (l₂ := l₁) (l₃ := l₃) (fun h ↦ hl (by linear_combination h))
    (fun b c d ↦ by rw [eval_quadSwap12, hs]; ring) a c
  rwa [eval_quadSwap12] at h

/-- An affine function vanishing at `s` is `(y - s)` times its value at `s + 1`. -/
private theorem tp_affine_root {f : K → K} (hf : ∀ y, f y = f 0 + y * (f 1 - f 0)) {s : K}
    (hs : f s = 0) (y : K) : f y = (y - s) * f (s + 1) := by
  have e1 := hf y
  have e2 := hf s
  have e3 := hf (s + 1)
  rw [hs] at e2
  linear_combination e1 - e2 - (y - s) * (e3 - e2)

/-- **The top-root slice is a product of three linear factors** (infinite `K`): under the
hypotheses of `t1_slice_zero_slot2`, `q(a, b, c, d₀) = κ (a - a₀)(b - a₀)(c - a₀)` with
`κ ≠ 0`. Project-local (T1 placement). -/
theorem t1_mono_slice [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ d₀ l₀ l₁ l₂ l₃ : K}
    (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - d₀)) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ a b c : K, eval ![a, b, c, d₀] q = κ * (a - a₀) * (b - a₀) * (c - a₀) := by
  have hA : ∀ a b c, eval ![a, b, c, d₀] q = (a - a₀) * eval ![a₀ + 1, b, c, d₀] q :=
    fun a b c ↦ tp_affine_root (f := fun y ↦ eval ![y, b, c, d₀] q) (tp_i0 hq · b c d₀)
      (by rw [hs]; ring) a
  have hB : ∀ b c, eval ![a₀ + 1, b, c, d₀] q = (b - a₀) * eval ![a₀ + 1, a₀ + 1, c, d₀] q :=
    fun b c ↦ tp_affine_root (f := fun y ↦ eval ![a₀ + 1, y, c, d₀] q) (tp_i1 hq _ · c d₀)
      (t1_slice_zero_slot1 hq hirr hv hc hl hs _ c) b
  have hC : ∀ c, eval ![a₀ + 1, a₀ + 1, c, d₀] q =
      (c - a₀) * eval ![a₀ + 1, a₀ + 1, a₀ + 1, d₀] q :=
    fun c ↦ tp_affine_root (f := fun y ↦ eval ![a₀ + 1, a₀ + 1, y, d₀] q) (tp_i2 hq _ _ · d₀)
      (t1_slice_zero_slot2 hq hirr hv hc hl hs _ _) c
  have hall : ∀ a b c, eval ![a, b, c, d₀] q =
      eval ![a₀ + 1, a₀ + 1, a₀ + 1, d₀] q * (a - a₀) * (b - a₀) * (c - a₀) := by
    intro a b c
    rw [hA, hB, hC]
    ring
  refine ⟨_, fun hκ ↦ false_of_slice3_zero hq hirr hv (t := d₀) fun a b c ↦ ?_, hall⟩
  rw [hall, hκ]
  ring

/-- **T1 with `a₀ = d₀` is empty** (infinite `K`): an irreducible multi-affine `q` with all four
variables and consistent single system has no slice `q(a₀, b, c, d) = ℓ(b, c)(d - a₀)` with
`l₀ l₃ - l₁ l₂ ≠ 0`. Project-local (T1 placement; `a₀ ≠ d₀` is not treated here). -/
theorem not_single_consistent_of_dSplit_diag [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ l₀ l₁ l₂ l₃ : K}
    (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - a₀)) :
    False := by
  obtain ⟨κ, hκ, hQ⟩ := t1_mono_slice hq hirr hv hc hl hs
  exact not_dSplit_of_mono_slice hq hc hκ hQ hl hs

/-! ## The pair-free stratum `{0,3}` -/

private theorem tp_sum16 {M : Type*} [AddCommMonoid M] (f : Finset (Fin 4) → M) :
    ∑ S : Finset (Fin 4), f S = f ∅ + f {3} + (f {2} + f {2, 3}) +
      (f {1} + f {1, 3} + (f {1, 2} + f {1, 2, 3})) +
      (f {0} + f {0, 3} + (f {0, 2} + f {0, 2, 3}) +
        (f {0, 1} + f {0, 1, 3} + (f {0, 1, 2} + f {0, 1, 2, 3}))) := by
  have h3 : ∀ g : Finset (Fin 4) → M,
      ∑ t ∈ ({3} : Finset (Fin 4)).powerset, g t = g ∅ + g {3} := by
    intro g
    rw [show ({3} : Finset (Fin 4)) = insert 3 ∅ from rfl,
      Finset.sum_powerset_insert (Finset.notMem_empty _)]
    simp
  rw [← Finset.powerset_univ, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sum_powerset_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    Finset.sum_powerset_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_powerset_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), h3,
    Finset.insert_empty]

private theorem tp_eval_recip (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (mobPull4 q 0 1 1 0) = ∑ S : Finset (Fin 4),
      q.coeff (Multiaffine.squarefreeExponent S) * ∏ i, (if i ∈ S then 1 else y i) := by
  simp [mobPull4, quadPull, map_sum, map_prod, Finset.prod_ite, Finset.filter_not,
    ← Finset.compl_eq_univ_sdiff]

private theorem tp_eval_recip4 (q : MvPolynomial (Fin 4) K) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (mobPull4 q 0 1 1 0) =
      q.coeff (Multiaffine.squarefreeExponent ∅) * (y₀ * y₁ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {3}) * (y₀ * y₁ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {2}) * (y₀ * y₁ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {2, 3}) * (y₀ * y₁) +
      q.coeff (Multiaffine.squarefreeExponent {1}) * (y₀ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {1, 3}) * (y₀ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {1, 2}) * (y₀ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {1, 2, 3}) * y₀ +
      q.coeff (Multiaffine.squarefreeExponent {0}) * (y₁ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 3}) * (y₁ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {0, 2}) * (y₁ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}) * y₁ +
      q.coeff (Multiaffine.squarefreeExponent {0, 1}) * (y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}) * y₂ +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 2}) * y₃ +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 2, 3}) := by
  rw [tp_eval_recip, tp_sum16]
  simp [Fin.prod_univ_four]
  ring

private theorem tp_rev_vec (b c d : K) : (![0, b, c, d] : Fin 4 → K) ∘ Fin.rev = ![d, c, b, 0] := by
  funext i
  fin_cases i <;> rfl

/-- **Reversed reciprocal slice of a `{0,3}`-free quad** (any field): the slice of
`quadReverse (mobPull4 q 0 1 1 0)` at `a = 0` is `d`-split (T1 shape at `(0, 0)`). Project-local
(T1 placement). -/
theorem eval_rev_recip_of_noPair03 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h03 : ∀ T : Finset (Fin 4), 0 ∈ T → 3 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (b c d : K) :
    eval ![0, b, c, d] (quadReverse (mobPull4 q 0 1 1 0)) =
      (q.coeff (Multiaffine.squarefreeExponent {1, 2, 3}) +
        q.coeff (Multiaffine.squarefreeExponent {1, 3}) * b +
        q.coeff (Multiaffine.squarefreeExponent {2, 3}) * c +
        q.coeff (Multiaffine.squarefreeExponent {3}) * b * c) * (d - 0) := by
  have _ := hq
  rw [eval_quadReverse, tp_rev_vec, tp_eval_recip4, h03 {0, 3} (by simp) (by simp),
    h03 {0, 2, 3} (by simp) (by simp), h03 {0, 1, 3} (by simp) (by simp),
    h03 {0, 1, 2, 3} (by simp) (by simp)]
  ring

/-- **The `{0,3}` stratum with nonzero minor `q_{012} q_0 - q_{02} q_{01}` is empty** (infinite
`K`): no irreducible multi-affine full-support `q` with consistent single system and no monomial
containing `X₀X₃` has this minor nonzero. Project-local (T1 placement; zero minors not treated). -/
theorem not_single_consistent_of_noPair03 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent)
    (h03 : ∀ T : Finset (Fin 4), 0 ∈ T → 3 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (hδ : q.coeff (Multiaffine.squarefreeExponent {0, 1, 2}) *
        q.coeff (Multiaffine.squarefreeExponent {0}) -
      q.coeff (Multiaffine.squarefreeExponent {0, 2}) *
        q.coeff (Multiaffine.squarefreeExponent {0, 1}) ≠ 0) : False :=
  not_single_consistent_of_dSplit_diag (mobPull4_degreeOf_le q 0 1 1 0)
    (irreducible_mobPull4_recip hq hirr hv) (mem_vars_mobPull4_recip hq hirr hv)
    ((single_mobPull4_consistent_iff_of_det hq hirr hv (by simp)).2 hc) hδ
    (eval_recip_of_noPair03 hq h03)

/-- **The `{0,3}` stratum with nonzero minor `q_{123} q_3 - q_{13} q_{23}` is empty** (infinite
`K`), via the reversed reciprocal pullback. Project-local (T1 placement; zero minors not
treated). -/
theorem not_single_consistent_of_noPair03_rev [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent)
    (h03 : ∀ T : Finset (Fin 4), 0 ∈ T → 3 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (hδ : q.coeff (Multiaffine.squarefreeExponent {1, 2, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {3}) -
      q.coeff (Multiaffine.squarefreeExponent {1, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {2, 3}) ≠ 0) : False := by
  have hirr' := irreducible_mobPull4_recip hq hirr hv
  have hv' := mem_vars_mobPull4_recip hq hirr hv
  have hc' := (single_mobPull4_consistent_iff_of_det hq hirr hv (u := 0) (v := 1) (w := 1)
    (z := 0) (by simp)).2 hc
  exact not_single_consistent_of_dSplit_diag
    (fun i ↦ by rw [degreeOf_quadReverse]; exact mobPull4_degreeOf_le q 0 1 1 0 _)
    (irreducible_quadReverse hirr') (mem_vars_quadReverse hv')
    (single_quadReverse_consistent_of_irreducible (mobPull4_degreeOf_le q 0 1 1 0) hirr' hv' hc')
    hδ (eval_rev_recip_of_noPair03 hq h03)

end

end IntegrableSystems.CubeType
