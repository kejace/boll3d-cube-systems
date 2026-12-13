module

public import IntegrableSystems.Classification.CubeTypeN2CACPairFree

/-!
# S3.N2-CAC (f), node T1: a constant top slice (Lemma G)

Blueprint chapter `Classification_CubeTypeN2CACConstSlice`.

* `not_single_consistent_constSlice` (Lemma G): over a field of characteristic `0`, a
  multi-affine `q` with `q(a, b, c, 0) = κ ≠ 0` and `q(1, b, c, d) - q(0, b, c, d) = g(b, c) d`,
  `g` bilinear with nonzero determinant, has no consistent single system.
* `not_single_consistent_of_dSplit_offDiag`: T1 with `a₀ ≠ d₀` and top slice
  `κ (a - a₀)(b - a₀)(c - a₀)` is empty (irreducible, full support; via `mobPull4 q a₀ d₀ 1 1`).
* `eval_mobPull4_of_dSplit_inf`: a T1 slice `q(a₀, b, c, d) = m₀ ℓ(b, c)` (top root at infinity)
  becomes the finite T1 slice `-m₀ ℓ♯(b, c)(d - 1)` at `0` under `mobPull4 q (1 - a₀) a₀ (-1) 1`.

Method: the hypotheses force `q = κ + d (R(b, c) + a g(b, c))`; consistency kills the cleared BC
cross polynomial (`BollSystem.clrCross_eq_zero_of_consistent`), and finite differences of its
values in the first datum coordinate extract the leading coefficients.

Scope: Lemma G needs only multi-affinity, consistency and characteristic `0`; the off-diagonal
transport adds irreducibility and full support (for the transport of consistency). This file
proves only the slices. General T1 is assembled in module
`IntegrableSystems.Classification.CubeTypeN2CACCover`: `not_single_consistent_of_dSplit`
(slice `q(a₀, b, c, d) = ℓ(b, c)(d - d₀)`, both `a₀ = d₀` and `a₀ ≠ d₀`, the latter via the
off-diagonal slice here) and `not_single_consistent_of_dSplit_inf` (top root at infinity, slice
`m₀ ℓ(b, c)` with `m₀ ≠ 0`, via `eval_mobPull4_of_dSplit_inf`), each for `CharZero K`, `q`
multi-affine, irreducible, in all four variables, with a consistent single system and
`l₀ l₃ - l₁ l₂ ≠ 0`. Not a CAC, N2 or O2 classification.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — constant-slice shape and cross evaluations -/

private theorem cs_slot_interp {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (v : K → Fin 4 → K) (hv : ∀ y, v y = Function.update (v 0) i y) (y : K) :
    eval (v y) q = eval (v 0) q + y * (eval (v 1) q - eval (v 0) q) := by
  have h := eval_update_affine hq i (v 0) y
  rw [slotSlope, ← hv y, ← hv 1, ← hv 0] at h
  rw [h]
  ring

private theorem cs_hMA {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
  fin_cases j <;> exact hq i

/-- The cross `P_BC` of `single q` in terms of the corner formula. -/
private theorem cs_crossBC_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossBC =
      cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) -
        cacClear (cacB q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) :=
  rfl

/-- **Shape.** The two slice hypotheses force `q = κ + d (R(b, c) + a g(b, c))` with `R`
bilinear. -/
private theorem cs_shape {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {κ g₀ g₁ g₂ g₃ : K} (h0 : ∀ a b c : K, eval ![a, b, c, 0] q = κ)
    (hT : ∀ b c d : K, eval ![1, b, c, d] q - eval ![0, b, c, d] q =
      (g₀ + g₁ * b + g₂ * c + g₃ * b * c) * d) :
    ∃ ρ₀ ρ₁ ρ₂ ρ₃ : K, ∀ a b c d : K, eval ![a, b, c, d] q =
      κ + d * ((ρ₀ + ρ₁ * b + ρ₂ * c + ρ₃ * b * c) + a * (g₀ + g₁ * b + g₂ * c + g₃ * b * c)) := by
  have e3 : ∀ a b c d : K, eval ![a, b, c, d] q =
      eval ![a, b, c, 0] q + d * (eval ![a, b, c, 1] q - eval ![a, b, c, 0] q) := fun a b c d ↦
    cs_slot_interp hq 3 (fun y ↦ ![a, b, c, y]) (fun y ↦ by funext j; fin_cases j <;> rfl) d
  have e0 : ∀ a b c d : K, eval ![a, b, c, d] q =
      eval ![0, b, c, d] q + a * (eval ![1, b, c, d] q - eval ![0, b, c, d] q) := fun a b c d ↦
    cs_slot_interp hq 0 (fun y ↦ ![y, b, c, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) a
  have hR := biaffine_interp (g := fun b c ↦ eval ![0, b, c, 1] q)
    (fun m n ↦ cs_slot_interp hq 1 (fun y ↦ ![0, y, n, 1])
      (fun y ↦ by funext j; fin_cases j <;> rfl) m)
    (fun m n ↦ cs_slot_interp hq 2 (fun y ↦ ![0, m, y, 1])
      (fun y ↦ by funext j; fin_cases j <;> rfl) n)
  refine ⟨eval ![0, 0, 0, 1] q - κ,
    eval ![0, 1, 0, 1] q - eval ![0, 0, 0, 1] q,
    eval ![0, 0, 1, 1] q - eval ![0, 0, 0, 1] q,
    eval ![0, 1, 1, 1] q - eval ![0, 1, 0, 1] q - eval ![0, 0, 1, 1] q + eval ![0, 0, 0, 1] q,
    fun a b c d ↦ ?_⟩
  rw [e3, h0, e0 a b c 1, hT, hR b c]
  ring

/-- The bilinear form `g₀ + g₁ b + g₂ c + g₃ b c`. -/
private def csL (g₀ g₁ g₂ g₃ b c : K) : K := g₀ + g₁ * b + g₂ * c + g₃ * b * c

/-- The slope `R(b, c) + y g(b, c)` at `(b, c) = (-κ/D, -κ/D')`, cleared by `D D'`. -/
private def csTt (κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ y D D' : K) : K :=
  ρ₀ * D * D' - κ * ρ₁ * D' - κ * ρ₂ * D + κ ^ 2 * ρ₃ +
    y * (g₀ * D * D' - κ * g₁ * D' - κ * g₂ * D + κ ^ 2 * g₃)

/-- The cleared BC cross of `κ + d (R + a g)` at the datum `(x; x₁, x₂, 0)`. -/
private def csCross (κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ x x₁ x₂ : K) : K :=
  κ * (csL ρ₀ ρ₁ ρ₂ ρ₃ x₁ x₂ + x * csL g₀ g₁ g₂ g₃ x₁ x₂) *
    ((csL ρ₀ ρ₁ ρ₂ ρ₃ x₁ 0 + x * csL g₀ g₁ g₂ g₃ x₁ 0) *
        csTt κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ x₂ (csL ρ₀ ρ₁ ρ₂ ρ₃ x₁ x₂ + x * csL g₀ g₁ g₂ g₃ x₁ x₂)
          (csL ρ₀ ρ₁ ρ₂ ρ₃ x₂ 0 + x * csL g₀ g₁ g₂ g₃ x₂ 0) -
      (csL ρ₀ ρ₁ ρ₂ ρ₃ x₂ 0 + x * csL g₀ g₁ g₂ g₃ x₂ 0) *
        csTt κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ x₁ (csL ρ₀ ρ₁ ρ₂ ρ₃ x₁ x₂ + x * csL g₀ g₁ g₂ g₃ x₁ x₂)
          (csL ρ₀ ρ₁ ρ₂ ρ₃ x₁ 0 + x * csL g₀ g₁ g₂ g₃ x₁ 0))

/-- Consistency kills the explicit cross `csCross` at every datum. -/
private theorem cs_cross_val [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) {κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ : K}
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q =
      κ + d * ((ρ₀ + ρ₁ * b + ρ₂ * c + ρ₃ * b * c) + a * (g₀ + g₁ * b + g₂ * c + g₃ * b * c)))
    (x x₁ x₂ : K) : csCross κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ x x₁ x₂ = 0 := by
  have h := congrArg (eval ![x, x₁, x₂, 0])
    (BollSystem.clrCross_eq_zero_of_consistent (cs_hMA hq) hc).2
  simp only [cs_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB,
    eval_cacP, eval_cacN, eval_cacD, eval_X, map_zero, map_one, q4B, q4Slope] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    hs] at h
  simp only [Matrix.tail_cons, Matrix.head_cons] at h
  simp only [csCross, csL, csTt]
  linear_combination h

/-- Fourth finite difference: the `x⁴` coefficient of the cross at `(x; 0, t, 0)`. -/
private theorem cs_fd4 (κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ t : K) :
    csCross κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ 4 0 t - 4 * csCross κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ 3 0 t +
      6 * csCross κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ 2 0 t - 4 * csCross κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ 1 0 t +
      csCross κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ 0 0 t =
      24 * (κ * t * g₀ ^ 2 * (g₀ + g₁ * t) * (g₀ + g₂ * t) ^ 2) := by
  simp only [csCross, csL, csTt]
  ring

/-- Third finite difference when `g₀ = 0`: the `x³` coefficient of the cross at `(x; 1, t, 0)`. -/
private theorem cs_fd3 (κ ρ₀ ρ₁ ρ₂ ρ₃ g₁ g₂ g₃ t : K) :
    csCross κ ρ₀ ρ₁ ρ₂ ρ₃ 0 g₁ g₂ g₃ 3 1 t - 3 * csCross κ ρ₀ ρ₁ ρ₂ ρ₃ 0 g₁ g₂ g₃ 2 1 t +
      3 * csCross κ ρ₀ ρ₁ ρ₂ ρ₃ 0 g₁ g₂ g₃ 1 1 t - csCross κ ρ₀ ρ₁ ρ₂ ρ₃ 0 g₁ g₂ g₃ 0 1 t =
      6 * (κ ^ 2 * (t - 1) * g₁ * (g₁ + (g₂ + g₃) * t) *
        (-t * g₁ ^ 2 + ρ₂ * (g₁ + (g₂ + g₃) * t))) := by
  simp only [csCross, csL, csTt]
  ring

/-! ## Lemma G -/

/-- **Lemma G (constant top slice).** Over a field of characteristic `0`, let `q` be multi-affine
with `q(a, b, c, 0) = κ ≠ 0` and `q(1, b, c, d) - q(0, b, c, d) = g(b, c) d`, where
`g = g₀ + g₁ b + g₂ c + g₃ b c` has `g₀ g₃ - g₁ g₂ ≠ 0`. Then `single q` is not consistent.
Project-local (S3.N2-CAC (f), node T1 with `a₀ ≠ d₀` after a Möbius normalisation); needs only
multi-affinity, consistency and characteristic `0`, no irreducibility. Not a classification. -/
theorem not_single_consistent_constSlice [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {κ g₀ g₁ g₂ g₃ : K}
    (hκ : κ ≠ 0) (hg : g₀ * g₃ - g₁ * g₂ ≠ 0) (h0 : ∀ a b c : K, eval ![a, b, c, 0] q = κ)
    (hT : ∀ b c d : K, eval ![1, b, c, d] q - eval ![0, b, c, d] q =
      (g₀ + g₁ * b + g₂ * c + g₃ * b * c) * d) : False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨ρ₀, ρ₁, ρ₂, ρ₃, hs⟩ := cs_shape hq h0 hT
  have hx := cs_cross_val hq hc hs
  -- Step 1: `g₀ = 0`.
  have hg₀ : g₀ = 0 := by
    by_contra hne
    have hQ : ∀ t : K, t ≠ 0 → (g₀ + g₁ * t) * (g₀ + g₂ * t) = 0 := by
      intro t ht
      have e := cs_fd4 κ ρ₀ ρ₁ ρ₂ ρ₃ g₀ g₁ g₂ g₃ t
      rw [hx, hx, hx, hx, hx] at e
      have e' : κ * t * g₀ ^ 2 * ((g₀ + g₁ * t) * (g₀ + g₂ * t) ^ 2) = 0 := by
        linear_combination (-1 / 24 : K) * e
      have hk : κ * t * g₀ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hκ ht) (pow_ne_zero 2 hne)
      rcases mul_eq_zero.1 ((mul_eq_zero.1 e').resolve_left hk) with h | h
      · rw [h, zero_mul]
      · rw [pow_eq_zero_iff two_ne_zero] at h
        rw [h, mul_zero]
    have h1 := hQ 1 one_ne_zero
    have h2 := hQ 2 two_ne_zero
    have h3 := hQ 3 (by norm_num)
    exact hne (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination 3 * h1 - 3 * h2 + h3))
  -- Step 2.
  subst hg₀
  have hg₁ : g₁ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
  have hP : ∀ t : K, t ≠ 1 →
      (g₁ + (g₂ + g₃) * t) * (-t * g₁ ^ 2 + ρ₂ * (g₁ + (g₂ + g₃) * t)) = 0 := by
    intro t ht
    have e := cs_fd3 κ ρ₀ ρ₁ ρ₂ ρ₃ g₁ g₂ g₃ t
    rw [hx, hx, hx, hx] at e
    have e' : κ ^ 2 * (t - 1) * g₁ *
        ((g₁ + (g₂ + g₃) * t) * (-t * g₁ ^ 2 + ρ₂ * (g₁ + (g₂ + g₃) * t))) = 0 := by
      linear_combination (-1 / 6 : K) * e
    exact (mul_eq_zero.1 e').resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hκ) (sub_ne_zero.2 ht)) hg₁)
  have h2 := hP 2 (by norm_num)
  have h3 := hP 3 (by norm_num)
  have h4 := hP 4 (by norm_num)
  -- the quadratic `hP` vanishes at `2, 3, 4`, so its constant term `ρ₂ g₁²` vanishes
  have hc0 : ρ₂ * g₁ ^ 2 = 0 := by linear_combination 6 * h2 - 8 * h3 + 3 * h4
  have hρ : ρ₂ = 0 := (mul_eq_zero.1 hc0).resolve_right (pow_ne_zero 2 hg₁)
  subst hρ
  have hg₁3 : g₁ ^ 3 ≠ 0 := pow_ne_zero 3 hg₁
  -- now `hP t` reads `-t g₁² (g₁ + (g₂ + g₃) t) = 0`
  have f2 : g₁ ^ 2 * (g₁ + 2 * (g₂ + g₃)) = 0 := by linear_combination (-1 / 2 : K) * h2
  have f3 : g₁ ^ 2 * (g₁ + 3 * (g₂ + g₃)) = 0 := by linear_combination (-1 / 3 : K) * h3
  exact hg₁3 (by linear_combination 3 * f2 - 2 * f3)

/-! ## Transport of the off-diagonal T1 data -/

private theorem cs_eval_aeval_vec (x : Fin 4 → K) (v : Fin 4 → MvPolynomial (Fin 4) K)
    (q : MvPolynomial (Fin 4) K) : eval x (aeval v q) = eval (fun i ↦ eval x (v i)) q := by
  rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact aeval_bind₁ _ _ _

/-- The pole polynomial `∏ (X i + 1)` is nonzero. -/
private theorem cs_pole_ne_zero : (∏ i : Fin 4, (X i + 1) : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp at e

private theorem cs_pole_eval {y : Fin 4 → K}
    (hy : eval y (∏ i : Fin 4, (X i + 1) : MvPolynomial (Fin 4) K) ≠ 0) (i : Fin 4) :
    1 * y i + 1 ≠ 0 := by
  rw [map_prod, Finset.prod_ne_zero_iff] at hy
  simpa [add_comm] using hy i (Finset.mem_univ i)

private theorem cs_eval_pull {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {a₀ d₀ y₀ y₁ y₂ y₃ : K} (h₀ : 1 * y₀ + 1 ≠ 0) (h₁ : 1 * y₁ + 1 ≠ 0) (h₂ : 1 * y₂ + 1 ≠ 0)
    (h₃ : 1 * y₃ + 1 ≠ 0) :
    eval ![y₀, y₁, y₂, y₃] (mobPull4 q a₀ d₀ 1 1) = (y₀ + 1) * (y₁ + 1) * (y₂ + 1) * (y₃ + 1) *
      eval ![mobMap a₀ d₀ 1 1 y₀, mobMap a₀ d₀ 1 1 y₁, mobMap a₀ d₀ 1 1 y₂,
        mobMap a₀ d₀ 1 1 y₃] q := by
  have hy : ∀ i, 1 * (![y₀, y₁, y₂, y₃] : Fin 4 → K) i + 1 ≠ 0 := fun i ↦ by
    fin_cases i <;> assumption
  rw [eval_mobPull4_of_ne hq hy, Fin.prod_univ_four]
  have hv : (fun i ↦ mobMap a₀ d₀ 1 1 ((![y₀, y₁, y₂, y₃] : Fin 4 → K) i)) =
      ![mobMap a₀ d₀ 1 1 y₀, mobMap a₀ d₀ 1 1 y₁, mobMap a₀ d₀ 1 1 y₂, mobMap a₀ d₀ 1 1 y₃] := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, one_mul]

/-- **T1 off the diagonal.** Over a field of characteristic `0`, let `q` be multi-affine,
irreducible, with all four variables and `single q` consistent. If `a₀ ≠ d₀`, `κ ≠ 0` and
`ℓ = l₀ + l₁ b + l₂ c + l₃ b c` has `l₀ l₃ - l₁ l₂ ≠ 0`, the two slices
`q(a, b, c, d₀) = κ (a - a₀)(b - a₀)(c - a₀)` and `q(a₀, b, c, d) = ℓ(b, c)(d - d₀)` cannot
both hold. Project-local (S3.N2-CAC (f), node T1, `a₀ ≠ d₀`); via the pullback
`mobPull4 q a₀ d₀ 1 1` and Lemma G. Not a classification. -/
theorem not_single_consistent_of_dSplit_offDiag [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {κ a₀ d₀ l₀ l₁ l₂ l₃ : K} (hκ : κ ≠ 0)
    (had : a₀ ≠ d₀) (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hQ : ∀ a b c : K, eval ![a, b, c, d₀] q = κ * (a - a₀) * (b - a₀) * (c - a₀))
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - d₀)) :
    False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hdet : a₀ * 1 - d₀ * 1 ≠ 0 := by rw [mul_one, mul_one]; exact sub_ne_zero.2 had
  have hda : d₀ - a₀ ≠ 0 := sub_ne_zero.2 had.symm
  have had' : a₀ - d₀ ≠ 0 := sub_ne_zero.2 had
  have hc' := (single_mobPull4_consistent_iff_of_det hq hirr hv hdet).2 hc
  have hq' := mobPull4_degreeOf_le q a₀ d₀ 1 1
  set p := mobPull4 q a₀ d₀ 1 1 with hp
  have hμ : ∀ y : K, 1 * y + 1 ≠ 0 → mobMap a₀ d₀ 1 1 y = (a₀ * y + d₀) / (y + 1) := by
    intro y _; rw [mobMap, one_mul]
  -- the top slice of `p`
  have h0 : ∀ a b c : K, eval ![a, b, c, 0] p = κ * (d₀ - a₀) ^ 3 := by
    have hG : (aeval ![X 0, X 1, X 2, 0] p - C (κ * (d₀ - a₀) ^ 3) : MvPolynomial (Fin 4) K) =
        0 := by
      refine eq_zero_of_eval_eq_zero_on_nonzero_locus cs_pole_ne_zero fun y hy ↦ ?_
      have hy' := cs_pole_eval hy
      rw [map_sub, cs_eval_aeval_vec, eval_C, sub_eq_zero]
      have hvec : (fun i ↦ eval y ((![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) i)) =
          ![y 0, y 1, y 2, 0] := by
        funext i; fin_cases i <;> simp
      rw [hvec, cs_eval_pull hq (hy' 0) (hy' 1) (hy' 2) (by norm_num)]
      have hm0 : mobMap a₀ d₀ 1 1 0 = d₀ := by simp [mobMap]
      rw [hm0, hQ, hμ _ (hy' 0), hμ _ (hy' 1), hμ _ (hy' 2)]
      have e0 : y 0 + 1 ≠ 0 := by simpa using hy' 0
      have e1 : y 1 + 1 ≠ 0 := by simpa using hy' 1
      have e2 : y 2 + 1 ≠ 0 := by simpa using hy' 2
      field_simp
      ring
    intro a b c
    have e := congrArg (eval ![a, b, c, 0]) hG
    rw [map_sub, cs_eval_aeval_vec, eval_C, map_zero, sub_eq_zero] at e
    have hvec : (fun i ↦ eval ![a, b, c, 0]
        ((![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) i)) = ![a, b, c, 0] := by
      funext i; fin_cases i <;> simp
    rwa [hvec] at e
  -- the `a`-difference of `p`
  have hT : ∀ b c d : K, eval ![1, b, c, d] p - eval ![0, b, c, d] p =
      ((a₀ - d₀) * (l₀ + l₁ * d₀ + l₂ * d₀ + l₃ * d₀ * d₀) +
        (a₀ - d₀) * (l₀ + l₁ * a₀ + l₂ * d₀ + l₃ * a₀ * d₀) * b +
        (a₀ - d₀) * (l₀ + l₁ * d₀ + l₂ * a₀ + l₃ * d₀ * a₀) * c +
        (a₀ - d₀) * (l₀ + l₁ * a₀ + l₂ * a₀ + l₃ * a₀ * a₀) * b * c) * d := by
    have hA : ∀ x B C D : K, eval ![x, B, C, D] q =
        eval ![a₀, B, C, D] q + (x - a₀) * (eval ![1, B, C, D] q - eval ![0, B, C, D] q) := by
      intro x B C D
      have ix := cs_slot_interp hq 0 (fun y ↦ ![y, B, C, D])
        (fun y ↦ by funext j; fin_cases j <;> rfl) x
      have ia := cs_slot_interp hq 0 (fun y ↦ ![y, B, C, D])
        (fun y ↦ by funext j; fin_cases j <;> rfl) a₀
      linear_combination ix - ia
    have hG : (aeval ![1, X 1, X 2, X 3] p - aeval ![0, X 1, X 2, X 3] p -
        (C ((a₀ - d₀) * (l₀ + l₁ * d₀ + l₂ * d₀ + l₃ * d₀ * d₀)) +
          C ((a₀ - d₀) * (l₀ + l₁ * a₀ + l₂ * d₀ + l₃ * a₀ * d₀)) * X 1 +
          C ((a₀ - d₀) * (l₀ + l₁ * d₀ + l₂ * a₀ + l₃ * d₀ * a₀)) * X 2 +
          C ((a₀ - d₀) * (l₀ + l₁ * a₀ + l₂ * a₀ + l₃ * a₀ * a₀)) * X 1 * X 2) * X 3 :
          MvPolynomial (Fin 4) K) = 0 := by
      refine eq_zero_of_eval_eq_zero_on_nonzero_locus cs_pole_ne_zero fun y hy ↦ ?_
      have hy' := cs_pole_eval hy
      simp only [map_sub, map_add, map_mul, cs_eval_aeval_vec, eval_C, eval_X]
      have hvec : ∀ t : K, (fun i ↦ eval y
          ((![C t, X 1, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) i)) = ![t, y 1, y 2, y 3] := by
        intro t; funext i; fin_cases i <;> simp
      have h1 := hvec 1
      have h0' := hvec 0
      rw [map_one] at h1
      rw [map_zero] at h0'
      rw [h1, h0', cs_eval_pull hq (by norm_num) (hy' 1) (hy' 2) (hy' 3),
        cs_eval_pull hq (by norm_num) (hy' 1) (hy' 2) (hy' 3), hA (mobMap a₀ d₀ 1 1 1),
        hA (mobMap a₀ d₀ 1 1 0), hs, hμ _ (hy' 1), hμ _ (hy' 2), hμ _ (hy' 3)]
      have e1 : y 1 + 1 ≠ 0 := by simpa using hy' 1
      have e2 : y 2 + 1 ≠ 0 := by simpa using hy' 2
      have e3 : y 3 + 1 ≠ 0 := by simpa using hy' 3
      have two : (1 : K) + 1 ≠ 0 := by norm_num
      simp only [mobMap]
      field_simp
      ring
    intro b c d
    have e := congrArg (eval ![0, b, c, d]) hG
    simp only [map_sub, map_add, map_mul, cs_eval_aeval_vec, eval_C, eval_X, map_zero] at e
    have hvec : ∀ t : K, (fun i ↦ eval ![0, b, c, d]
        ((![C t, X 1, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) i)) = ![t, b, c, d] := by
      intro t; funext i; fin_cases i <;> simp
    have h1 := hvec 1
    have h0' := hvec 0
    rw [map_one] at h1
    rw [map_zero] at h0'
    rw [h1, h0'] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e
    linear_combination e
  refine not_single_consistent_constSlice hq' hc' (mul_ne_zero hκ (pow_ne_zero 3 hda)) ?_ h0 hT
  have e : (a₀ - d₀) * (l₀ + l₁ * d₀ + l₂ * d₀ + l₃ * d₀ * d₀) *
        ((a₀ - d₀) * (l₀ + l₁ * a₀ + l₂ * a₀ + l₃ * a₀ * a₀)) -
      (a₀ - d₀) * (l₀ + l₁ * a₀ + l₂ * d₀ + l₃ * a₀ * d₀) *
        ((a₀ - d₀) * (l₀ + l₁ * d₀ + l₂ * a₀ + l₃ * d₀ * a₀)) =
      (a₀ - d₀) ^ 4 * (l₀ * l₃ - l₁ * l₂) := by ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero 4 had') hl

/-- The pole polynomial `(1 - X₁)(1 - X₂)(1 - X₃)` is nonzero. -/
private theorem cs_pole3_ne_zero :
    ((1 - X 1) * (1 - X 2) * (1 - X 3) : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp at e

/-- **A T1 slice with top root at infinity.** If `q` is multi-affine and
`q(a₀, b, c, d) = m₀ ℓ(b, c)` for all `b, c, d`, then the Möbius pullback by
`y ↦ ((1 - a₀) y + a₀)/(1 - y)` (determinant `1`, `0 ↦ a₀`, `1 ↦ ∞`) has the T1 slice
`p(0, b, c, d) = -m₀ ℓ♯(b, c) (d - 1)`, `ℓ♯` the homogenised form of `ℓ`. Project-local
(S3.N2-CAC (f), node T1, top root at infinity); not a classification. -/
theorem eval_mobPull4_of_dSplit_inf [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {a₀ m₀ l₀ l₁ l₂ l₃ : K}
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * m₀)
    (b c d : K) :
    eval ![0, b, c, d] (mobPull4 q (1 - a₀) a₀ (-1) 1) =
      -m₀ * (l₀ * (1 - b) * (1 - c) + l₁ * ((1 - a₀) * b + a₀) * (1 - c) +
        l₂ * (1 - b) * ((1 - a₀) * c + a₀) +
        l₃ * ((1 - a₀) * b + a₀) * ((1 - a₀) * c + a₀)) * (d - 1) := by
  have hG : (aeval ![0, X 1, X 2, X 3] (mobPull4 q (1 - a₀) a₀ (-1) 1) -
      -C m₀ * (C l₀ * (1 - X 1) * (1 - X 2) + C l₁ * (C (1 - a₀) * X 1 + C a₀) * (1 - X 2) +
        C l₂ * (1 - X 1) * (C (1 - a₀) * X 2 + C a₀) +
        C l₃ * (C (1 - a₀) * X 1 + C a₀) * (C (1 - a₀) * X 2 + C a₀)) * (X 3 - 1) :
        MvPolynomial (Fin 4) K) = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus cs_pole3_ne_zero fun y hy ↦ ?_
    simp only [map_mul, map_sub, map_one, eval_X] at hy
    have e1 : 1 - y 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have e2 : 1 - y 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have e3 : 1 - y 3 ≠ 0 := right_ne_zero_of_mul hy
    have hvec : (fun i ↦ eval y ((![0, X 1, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) i)) =
        ![0, y 1, y 2, y 3] := by
      funext i; fin_cases i <;> simp
    have hp : ∀ i, -1 * (![0, y 1, y 2, y 3] : Fin 4 → K) i + 1 ≠ 0 := by
      intro i; fin_cases i
      · simp
      · simpa [add_comm, ← sub_eq_add_neg] using e1
      · simpa [add_comm, ← sub_eq_add_neg] using e2
      · simpa [add_comm, ← sub_eq_add_neg] using e3
    simp only [map_sub, map_mul, map_neg, map_add, eval_C, eval_X, map_one]
    rw [cs_eval_aeval_vec, hvec, eval_mobPull4_of_ne hq hp, Fin.prod_univ_four]
    have hv : (fun i ↦ mobMap (1 - a₀) a₀ (-1) 1 ((![0, y 1, y 2, y 3] : Fin 4 → K) i)) =
        ![a₀, mobMap (1 - a₀) a₀ (-1) 1 (y 1), mobMap (1 - a₀) a₀ (-1) 1 (y 2),
          mobMap (1 - a₀) a₀ (-1) 1 (y 3)] := by
      funext i; fin_cases i <;> simp [mobMap]
    rw [hv, hs]
    have hm : ∀ t : K, mobMap (1 - a₀) a₀ (-1) 1 t = ((1 - a₀) * t + a₀) / (1 - t) := by
      intro t; rw [mobMap]; ring_nf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hm, neg_one_mul,
      neg_add_eq_sub]
    field_simp
    ring
  have e := congrArg (eval ![0, b, c, d]) hG
  simp only [map_sub, map_mul, map_neg, map_add, eval_C, eval_X, map_one, map_zero,
    cs_eval_aeval_vec] at e
  have hvec : (fun i ↦ eval ![0, b, c, d]
      ((![0, X 1, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) i)) = ![0, b, c, d] := by
    funext i; fin_cases i <;> simp
  rw [hvec] at e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e
  linear_combination e

end

end IntegrableSystems.CubeType
