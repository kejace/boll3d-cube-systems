module

public import IntegrableSystems.Classification.BollSystems
public import IntegrableSystems.Classification.CubeTypeCertificates

/-!
# S3.N2-CAC: the diagonal slope of a consistent oriented quad equation

Blueprint chapter `Classification_CubeTypeN2CACDiag`.

For a multiaffine `q ∈ K[X₀, X₁, X₂, X₃]` write `P(a,b,c) = q4Slope q a b c` and
`B(a,b,c) = q4B q a b c = q(a,b,c,0)`, so `q(a,b,c,d) = P(a,b,c)·d + B(a,b,c)`.

* `biaffine_interp`, `biaffine_diag_shape`: a biaffine function vanishing on the diagonal is
  `g(1,0)·(m - n)` (given some `t ∉ {0,1}`).
* `q4Slope_affine_mid`, `q4B_affine_mid`: `P` and `B` are affine in each of their three slots.
* `q4Slope_eq_of_diag`: if `P(a,b,b) = 0` identically then `P(a,b,c) = h(a)(b - c)`.
* `exists_q4B_diag_ne_zero`: under that hypothesis a regular datum of `BollSystem.single q`
  forces `B(a,c,c) ≠ 0` somewhere.
* `cacB`, `cacP`, `cacClear`, `cacN`, `cacD`, `cacCA`, `cacSA`, `cacCB`, `cacSB`, `cacSC`,
  `cacCross`, `cacRegPoly`: the cleared tops of `Ā`, `B̄` and their cross polynomial;
  `eval_cacClear`, `eval_cacClear_of_ne`, `regular_of_eval_cacRegPoly_ne_zero`,
  `cacRegPoly_ne_zero`, `cacCross_eq_zero` (consistency kills the cross polynomial).
* `eval_cacCross_diag`, `exists_diag_point`, `exists_q4Slope_diag_ne_zero`,
  `exists_q4Slope_diag_ne_zero_of_bollQuad`: over an infinite field a consistent single system
  of a multiaffine `q` has `q4Slope q a b b ≠ 0` somewhere.
* `affQuad`, `affQuad_consistent_iff`: the affine rules `d = γa + αb + βc + δ` are consistent
  as single systems iff `γ = -αβ`.

Scope: a necessary condition for oriented single-equation CAC (no irreducibility used) and one
explicit consistent non-tetrahedron family. Not a classification; N2-CAC (ii), N2, O2 and BHCC
stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Pointwise algebra -/

/-- The value of a four-variable polynomial at `(a, b, c, 0)`, the constant term of the
last-slot affine function. Project-local notation for the N2-CAC diagonal argument. -/
def q4B (q : MvPolynomial (Fin 4) K) (a b c : K) : K :=
  MvPolynomial.eval ![a, b, c, 0] q

/-- `q4Solve = -B/P` (definitional). Project-local. -/
theorem q4Solve_eq_q4B (q : MvPolynomial (Fin 4) K) (a b c : K) :
    q4Solve q a b c = -q4B q a b c / q4Slope q a b c := rfl

/-- Bi-affine interpolation from the four corners. Project-local. -/
theorem biaffine_interp {g : K → K → K} (h1 : ∀ m n, g m n = g 0 n + m * (g 1 n - g 0 n))
    (h2 : ∀ m n, g m n = g m 0 + n * (g m 1 - g m 0)) (m n : K) :
    g m n = g 0 0 * (1 - m) * (1 - n) + g 1 0 * m * (1 - n) + g 0 1 * (1 - m) * n +
      g 1 1 * m * n := by
  rw [h1 m n, h2 0 n, h2 1 n]
  ring

/-- A biaffine function vanishing on the diagonal is `g(1,0)·(m - n)`. Project-local. -/
theorem biaffine_diag_shape {g : K → K → K} (h1 : ∀ m n, g m n = g 0 n + m * (g 1 n - g 0 n))
    (h2 : ∀ m n, g m n = g m 0 + n * (g m 1 - g m 0)) (hd : ∀ m, g m m = 0) {t : K}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (m n : K) : g m n = g 1 0 * (m - n) := by
  have e := biaffine_interp h1 h2
  have h00 := hd 0
  have h11 := hd 1
  have htt := hd t
  have et := e t t
  have hs : g 0 1 + g 1 0 = 0 := by
    have h : t * (1 - t) * (g 0 1 + g 1 0) = 0 := by
      linear_combination htt - et - (1 - t) ^ 2 * h00 - t ^ 2 * h11
    have h' : t * (1 - t) ≠ 0 := mul_ne_zero ht0 (sub_ne_zero.mpr (Ne.symm ht1))
    exact (mul_eq_zero.mp h).resolve_left h'
  linear_combination e m n + (1 - m) * (1 - n) * h00 + m * n * h11 + (1 - m) * n * hs

private theorem eval_update_interp {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (p : Fin 4 → K) (y : K) :
    eval (Function.update p i y) q = eval (Function.update p i 0) q +
      y * (eval (Function.update p i 1) q - eval (Function.update p i 0) q) := by
  rw [eval_update_affine hq, slotSlope]
  ring

private theorem slot_interp {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (v : K → Fin 4 → K) (hv : ∀ y, v y = Function.update (v 0) i y) (y : K) :
    eval (v y) q = eval (v 0) q + y * (eval (v 1) q - eval (v 0) q) := by
  have h := eval_update_interp hq i (v 0) y
  rw [← hv y, ← hv 1, ← hv 0] at h
  exact h

private theorem interp0 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (b c e y : K) : eval ![y, b, c, e] q =
      eval ![0, b, c, e] q + y * (eval ![1, b, c, e] q - eval ![0, b, c, e] q) :=
  slot_interp hq 0 (fun y ↦ ![y, b, c, e]) (fun y ↦ by funext j; fin_cases j <;> rfl) y

private theorem interp1 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (a c e y : K) : eval ![a, y, c, e] q =
      eval ![a, 0, c, e] q + y * (eval ![a, 1, c, e] q - eval ![a, 0, c, e] q) :=
  slot_interp hq 1 (fun y ↦ ![a, y, c, e]) (fun y ↦ by funext j; fin_cases j <;> rfl) y

private theorem interp2 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (a b e y : K) : eval ![a, b, y, e] q =
      eval ![a, b, 0, e] q + y * (eval ![a, b, 1, e] q - eval ![a, b, 0, e] q) :=
  slot_interp hq 2 (fun y ↦ ![a, b, y, e]) (fun y ↦ by funext j; fin_cases j <;> rfl) y

/-- The last-slot slope of a multiaffine `q` is affine in each of its three arguments.
Project-local. -/
theorem q4Slope_affine_mid {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (a b c y : K) :
    q4Slope q a y c = q4Slope q a 0 c + y * (q4Slope q a 1 c - q4Slope q a 0 c) ∧
      q4Slope q a b y = q4Slope q a b 0 + y * (q4Slope q a b 1 - q4Slope q a b 0) ∧
      q4Slope q y b c = q4Slope q 0 b c + y * (q4Slope q 1 b c - q4Slope q 0 b c) := by
  simp only [q4Slope]
  refine ⟨?_, ?_, ?_⟩
  · rw [interp1 hq a c 1 y, interp1 hq a c 0 y]; ring
  · rw [interp2 hq a b 1 y, interp2 hq a b 0 y]; ring
  · rw [interp0 hq b c 1 y, interp0 hq b c 0 y]; ring

/-- `q(a,b,c,0)` of a multiaffine `q` is affine in each of `a, b, c`. Project-local. -/
theorem q4B_affine_mid {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (a b c y : K) :
    q4B q a y c = q4B q a 0 c + y * (q4B q a 1 c - q4B q a 0 c) ∧
      q4B q a b y = q4B q a b 0 + y * (q4B q a b 1 - q4B q a b 0) ∧
      q4B q y b c = q4B q 0 b c + y * (q4B q 1 b c - q4B q 0 b c) :=
  ⟨interp1 hq a c 0 y, interp2 hq a b 0 y, interp0 hq b c 0 y⟩

/-- If the slope vanishes on the diagonal `b = c`, it is `h(a)·(b - c)` with `h` affine.
Project-local. -/
theorem q4Slope_eq_of_diag {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1) {t : K}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hP : ∀ a b, q4Slope q a b b = 0) :
    (∀ a b c, q4Slope q a b c = q4Slope q a 1 0 * (b - c)) ∧
      ∀ a, q4Slope q a 1 0 = q4Slope q 0 1 0 + a * (q4Slope q 1 1 0 - q4Slope q 0 1 0) :=
  ⟨fun a b c ↦ biaffine_diag_shape (g := fun m n ↦ q4Slope q a m n)
      (fun m n ↦ (q4Slope_affine_mid hq a n n m).1)
      (fun m n ↦ (q4Slope_affine_mid hq a m n n).2.1) (fun m ↦ hP a m) ht0 ht1 b c,
    fun a ↦ (q4Slope_affine_mid hq a 1 0 a).2.2⟩

/-- The same shape for `B` when `B` vanishes on the diagonal. -/
private theorem q4B_eq_of_diag {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hB : ∀ a b, q4B q a b b = 0) (a b c : K) :
    q4B q a b c = q4B q a 1 0 * (b - c) :=
  biaffine_diag_shape (g := fun m n ↦ q4B q a m n)
    (fun m n ↦ (q4B_affine_mid hq a n n m).1)
    (fun m n ↦ (q4B_affine_mid hq a m n n).2.1) (fun m ↦ hB a m) ht0 ht1 b c

/-- If the slope vanishes on the diagonal and the single system has a regular datum, then
`B` does not vanish on the diagonal. Project-local. -/
theorem exists_q4B_diag_ne_zero {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hP : ∀ a b, q4Slope q a b b = 0)
    (hreg : ∃ d, (BollSystem.single q).Regular d) : ∃ a c, q4B q a c c ≠ 0 := by
  by_contra hB
  push Not at hB
  obtain ⟨hPs, -⟩ := q4Slope_eq_of_diag hq ht0 ht1 hP
  have hBs := q4B_eq_of_diag hq ht0 ht1 hB
  obtain ⟨d, -, h2, h3, h4, -, -⟩ := hreg
  simp only [BollSystem.single, BollSystem.x₁₃, BollSystem.x₂₃] at h2 h3 h4
  have hsolve : ∀ b c, q4Slope q (d 0) b c ≠ 0 →
      q4Solve q (d 0) b c = -q4B q (d 0) 1 0 / q4Slope q (d 0) 1 0 := by
    intro b c hs
    rw [hPs] at hs
    have hbc : b - c ≠ 0 := right_ne_zero_of_mul hs
    have hh : q4Slope q (d 0) 1 0 ≠ 0 := left_ne_zero_of_mul hs
    rw [q4Solve_eq_q4B, hPs, hBs]
    field_simp
  exact h4 (by rw [hsolve _ _ h3, hsolve _ _ h2, hPs, sub_self, mul_zero])

/-! ## The cleared cross polynomial -/

private theorem eval_aeval_vec (x : Fin 4 → K) (v : Fin 4 → MvPolynomial (Fin 4) K)
    (q : MvPolynomial (Fin 4) K) : eval x (aeval v q) = eval (fun i ↦ eval x (v i)) q := by
  rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact aeval_bind₁ _ _ _

variable (q : MvPolynomial (Fin 4) K)

/-- `q(x, y, z, 0)` as a polynomial in the datum variables. Project-local. -/
def cacB (x y z : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K := aeval ![x, y, z, 0] q

/-- `q(x, y, z, 1) - q(x, y, z, 0)` as a polynomial in the datum variables. Project-local. -/
def cacP (x y z : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  aeval ![x, y, z, 1] q - aeval ![x, y, z, 0] q

/-- The cleared value `∑ F(X_y, ε₁, ε₂) λ_{ε₁}(N₁,D₁) λ_{ε₂}(N₂,D₂)` with `λ₁(N,D) = N`,
`λ₀(N,D) = D - N`. Project-local. -/
def cacClear (F : MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K →
    MvPolynomial (Fin 4) K) (y : Fin 4) (N₁ D₁ N₂ D₂ : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  F (X y) 0 0 * (D₁ - N₁) * (D₂ - N₂) + F (X y) 1 0 * N₁ * (D₂ - N₂) +
    F (X y) 0 1 * (D₁ - N₁) * N₂ + F (X y) 1 1 * N₁ * N₂

/-- Cleared lower numerator `-q(X_i, X_j, X_k, 0)`. Project-local. -/
def cacN (i j k : Fin 4) : MvPolynomial (Fin 4) K := -cacB q (X i) (X j) (X k)

/-- Cleared lower denominator (slope) `cacP (X_i) (X_j) (X_k)`. Project-local. -/
def cacD (i j k : Fin 4) : MvPolynomial (Fin 4) K := cacP q (X i) (X j) (X k)

/-- Cleared numerator of face `Ā`. Project-local. -/
def cacCA : MvPolynomial (Fin 4) K :=
  cacClear (cacB q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3)
/-- Cleared slope of face `Ā`. Project-local. -/
def cacSA : MvPolynomial (Fin 4) K :=
  cacClear (cacP q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3)
/-- Cleared numerator of face `B̄`. Project-local. -/
def cacCB : MvPolynomial (Fin 4) K :=
  cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3)
/-- Cleared slope of face `B̄`. Project-local. -/
def cacSB : MvPolynomial (Fin 4) K :=
  cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3)
/-- Cleared slope of face `C̄`. Project-local. -/
def cacSC : MvPolynomial (Fin 4) K :=
  cacClear (cacP q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3)

/-- The cross polynomial `C_A S_B - C_B S_A` of the tops `Ā` and `B̄`. Project-local. -/
def cacCross : MvPolynomial (Fin 4) K := cacCA q * cacSB q - cacCB q * cacSA q

/-- The regularity polynomial `D_u D_v D_w S_A S_B S_C`. Project-local. -/
def cacRegPoly : MvPolynomial (Fin 4) K :=
  cacD q 0 1 2 * cacD q 0 1 3 * cacD q 0 2 3 * cacSA q * cacSB q * cacSC q

variable {q}

@[simp] theorem eval_cacB (p : Fin 4 → K) (x y z : MvPolynomial (Fin 4) K) :
    eval p (cacB q x y z) = q4B q (eval p x) (eval p y) (eval p z) := by
  rw [cacB, eval_aeval_vec, q4B]
  congr 2
  funext j
  fin_cases j <;> simp

@[simp] theorem eval_cacP (p : Fin 4 → K) (x y z : MvPolynomial (Fin 4) K) :
    eval p (cacP q x y z) = q4Slope q (eval p x) (eval p y) (eval p z) := by
  rw [cacP, map_sub, eval_aeval_vec, eval_aeval_vec, q4Slope]
  congr 3 <;> funext j <;> fin_cases j <;> simp

@[simp] theorem eval_cacN (p : Fin 4 → K) (i j k : Fin 4) :
    eval p (cacN q i j k) = -q4B q (p i) (p j) (p k) := by
  simp [cacN]

@[simp] theorem eval_cacD (p : Fin 4 → K) (i j k : Fin 4) :
    eval p (cacD q i j k) = q4Slope q (p i) (p j) (p k) := by
  simp [cacD]

/-- Evaluation commutes with the corner formula. Project-local. -/
theorem eval_cacClear (p : Fin 4 → K) (F : MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K →
    MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K) (y : Fin 4) (N₁ D₁ N₂ D₂ : MvPolynomial (Fin 4) K) :
    eval p (cacClear F y N₁ D₁ N₂ D₂) =
      eval p (F (X y) 0 0) * (eval p D₁ - eval p N₁) * (eval p D₂ - eval p N₂) +
        eval p (F (X y) 1 0) * eval p N₁ * (eval p D₂ - eval p N₂) +
        eval p (F (X y) 0 1) * (eval p D₁ - eval p N₁) * eval p N₂ +
        eval p (F (X y) 1 1) * eval p N₁ * eval p N₂ := by
  simp only [cacClear, map_add, map_mul, map_sub]

private theorem clear_interp {g : K → K → K} (h1 : ∀ m n, g m n = g 0 n + m * (g 1 n - g 0 n))
    (h2 : ∀ m n, g m n = g m 0 + n * (g m 1 - g m 0)) {δ₁ δ₂ : K} (hδ₁ : δ₁ ≠ 0)
    (hδ₂ : δ₂ ≠ 0) (ν₁ ν₂ : K) :
    g 0 0 * (δ₁ - ν₁) * (δ₂ - ν₂) + g 1 0 * ν₁ * (δ₂ - ν₂) + g 0 1 * (δ₁ - ν₁) * ν₂ +
      g 1 1 * ν₁ * ν₂ = δ₁ * δ₂ * g (ν₁ / δ₁) (ν₂ / δ₂) := by
  rw [biaffine_interp h1 h2 (ν₁ / δ₁) (ν₂ / δ₂)]
  field_simp

/-- With nonzero denominators the cleared values are `δ₁δ₂ F(x_y, ν₁/δ₁, ν₂/δ₂)`, for
`F = B` and `F = P`. Project-local. -/
theorem eval_cacClear_of_ne (hq : ∀ j, q.degreeOf j ≤ 1) (p : Fin 4 → K) (y : Fin 4)
    {N₁ D₁ N₂ D₂ : MvPolynomial (Fin 4) K} (h₁ : eval p D₁ ≠ 0) (h₂ : eval p D₂ ≠ 0) :
    eval p (cacClear (cacB q) y N₁ D₁ N₂ D₂) = eval p D₁ * eval p D₂ *
        q4B q (p y) (eval p N₁ / eval p D₁) (eval p N₂ / eval p D₂) ∧
      eval p (cacClear (cacP q) y N₁ D₁ N₂ D₂) = eval p D₁ * eval p D₂ *
        q4Slope q (p y) (eval p N₁ / eval p D₁) (eval p N₂ / eval p D₂) := by
  constructor
  · rw [eval_cacClear]
    simp only [eval_cacB, eval_X, map_zero, map_one]
    exact clear_interp (g := fun m n ↦ q4B q (p y) m n)
      (fun m n ↦ (q4B_affine_mid hq _ n n m).1) (fun m n ↦ (q4B_affine_mid hq _ m n n).2.1)
      h₁ h₂ _ _
  · rw [eval_cacClear]
    simp only [eval_cacP, eval_X, map_zero, map_one]
    exact clear_interp (g := fun m n ↦ q4Slope q (p y) m n)
      (fun m n ↦ (q4Slope_affine_mid hq _ n n m).1)
      (fun m n ↦ (q4Slope_affine_mid hq _ m n n).2.1) h₁ h₂ _ _

private theorem single_x₁₂ (p : Fin 4 → K) :
    (BollSystem.single q).x₁₂ p = eval p (cacN q 0 1 2) / eval p (cacD q 0 1 2) := by
  simp [BollSystem.x₁₂, BollSystem.single, q4Solve_eq_q4B, neg_div]

private theorem single_x₁₃ (p : Fin 4 → K) :
    (BollSystem.single q).x₁₃ p = eval p (cacN q 0 1 3) / eval p (cacD q 0 1 3) := by
  simp [BollSystem.x₁₃, BollSystem.single, q4Solve_eq_q4B, neg_div]

private theorem single_x₂₃ (p : Fin 4 → K) :
    (BollSystem.single q).x₂₃ p = eval p (cacN q 0 2 3) / eval p (cacD q 0 2 3) := by
  simp [BollSystem.x₂₃, BollSystem.single, q4Solve_eq_q4B, neg_div]

private theorem eval_upper (hq : ∀ j, q.degreeOf j ≤ 1) (p : Fin 4 → K)
    (hu : eval p (cacD q 0 1 2) ≠ 0) (hv : eval p (cacD q 0 1 3) ≠ 0)
    (hw : eval p (cacD q 0 2 3) ≠ 0) :
    eval p (cacCA q) = eval p (cacD q 0 1 3) * eval p (cacD q 0 2 3) *
        q4B q (p 3) ((BollSystem.single q).x₁₃ p) ((BollSystem.single q).x₂₃ p) ∧
      eval p (cacSA q) = eval p (cacD q 0 1 3) * eval p (cacD q 0 2 3) *
        q4Slope q (p 3) ((BollSystem.single q).x₁₃ p) ((BollSystem.single q).x₂₃ p) ∧
      eval p (cacCB q) = eval p (cacD q 0 1 2) * eval p (cacD q 0 1 3) *
        q4B q (p 1) ((BollSystem.single q).x₁₂ p) ((BollSystem.single q).x₁₃ p) ∧
      eval p (cacSB q) = eval p (cacD q 0 1 2) * eval p (cacD q 0 1 3) *
        q4Slope q (p 1) ((BollSystem.single q).x₁₂ p) ((BollSystem.single q).x₁₃ p) ∧
      eval p (cacSC q) = eval p (cacD q 0 1 2) * eval p (cacD q 0 2 3) *
        q4Slope q (p 2) ((BollSystem.single q).x₁₂ p) ((BollSystem.single q).x₂₃ p) := by
  rw [single_x₁₂, single_x₁₃, single_x₂₃]
  exact ⟨(eval_cacClear_of_ne hq p 3 hv hw).1, (eval_cacClear_of_ne hq p 3 hv hw).2,
    (eval_cacClear_of_ne hq p 1 hu hv).1, (eval_cacClear_of_ne hq p 1 hu hv).2,
    (eval_cacClear_of_ne hq p 2 hu hw).2⟩

/-- Off the zero set of `cacRegPoly` the datum is regular and the tops `Ā`, `B̄` are the
cleared quotients. Project-local. -/
theorem regular_of_eval_cacRegPoly_ne_zero (hq : ∀ j, q.degreeOf j ≤ 1) {p : Fin 4 → K}
    (h : eval p (cacRegPoly q) ≠ 0) :
    (BollSystem.single q).Regular p ∧
      (BollSystem.single q).topA p = -eval p (cacCA q) / eval p (cacSA q) ∧
      (BollSystem.single q).topB p = -eval p (cacCB q) / eval p (cacSB q) := by
  simp only [cacRegPoly, map_mul, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, hA⟩, hB⟩, hC⟩ := h
  obtain ⟨eCA, eSA, eCB, eSB, eSC⟩ := eval_upper hq p hu hv hw
  rw [eSA] at hA
  rw [eSB] at hB
  rw [eSC] at hC
  refine ⟨⟨?_, ?_, ?_, right_ne_zero_of_mul hA, right_ne_zero_of_mul hB,
    right_ne_zero_of_mul hC⟩, ?_, ?_⟩
  · rw [eval_cacD] at hu; exact hu
  · rw [eval_cacD] at hw; exact hw
  · rw [eval_cacD] at hv; exact hv
  · change q4Solve q _ _ _ = _
    rw [q4Solve_eq_q4B, eCA, eSA, ← mul_neg, mul_div_mul_left _ _ (left_ne_zero_of_mul hA)]
  · change q4Solve q _ _ _ = _
    rw [q4Solve_eq_q4B, eCB, eSB, ← mul_neg, mul_div_mul_left _ _ (left_ne_zero_of_mul hB)]

/-- A regular datum makes the regularity polynomial nonzero. Project-local. -/
theorem cacRegPoly_ne_zero (hq : ∀ j, q.degreeOf j ≤ 1)
    (h : ∃ d, (BollSystem.single q).Regular d) : cacRegPoly q ≠ 0 := by
  obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := h
  have hu : eval p (cacD q 0 1 2) ≠ 0 := by rw [eval_cacD]; exact h1
  have hw : eval p (cacD q 0 2 3) ≠ 0 := by rw [eval_cacD]; exact h2
  have hv : eval p (cacD q 0 1 3) ≠ 0 := by rw [eval_cacD]; exact h3
  obtain ⟨-, eSA, -, eSB, eSC⟩ := eval_upper hq p hu hv hw
  intro h0
  have e := congrArg (eval p) h0
  rw [map_zero, cacRegPoly, map_mul, map_mul, map_mul, map_mul, map_mul, eSA, eSB, eSC] at e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hw)
    (mul_ne_zero (mul_ne_zero hv hw) h4)) (mul_ne_zero (mul_ne_zero hu hv) h5))
    (mul_ne_zero (mul_ne_zero hu hw) h6) e

/-- Consistency of the single system kills the cross polynomial. Project-local. -/
theorem cacCross_eq_zero [Infinite K] (hq : ∀ j, q.degreeOf j ≤ 1)
    (hc : (BollSystem.single q).Consistent) : cacCross q = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus (cacRegPoly_ne_zero hq hc.1) fun p hp ↦ ?_
  obtain ⟨hreg, hA, hB⟩ := regular_of_eval_cacRegPoly_ne_zero hq hp
  simp only [cacRegPoly, map_mul, mul_ne_zero_iff] at hp
  obtain ⟨⟨⟨-, hSA⟩, hSB⟩, -⟩ := hp
  have e := (hc.2 p hreg).1
  rw [hA, hB, div_eq_div_iff hSA hSB] at e
  rw [cacCross, map_sub, map_mul, map_mul]
  linear_combination -e

/-! ## Specialization to the diagonal and the main theorem -/

/-- At `(x, x₁, x₂, x₃) = (a, b, b, d)`, for a slope vanishing on the diagonal, the cross
polynomial is `δ² B₀(d,v) · h(b) · (-B₀(a,b)) · δ` with `δ = h(a)(b - d)`,
`v = -B(a,b,d)/δ`. Project-local. -/
theorem eval_cacCross_diag (hq : ∀ j, q.degreeOf j ≤ 1) {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hP : ∀ a b, q4Slope q a b b = 0) {a b d : K} (hδ : q4Slope q a 1 0 * (b - d) ≠ 0) :
    eval ![a, b, b, d] (cacCross q) = (q4Slope q a 1 0 * (b - d)) ^ 2 *
      q4B q d (-q4B q a b d / (q4Slope q a 1 0 * (b - d)))
        (-q4B q a b d / (q4Slope q a 1 0 * (b - d))) *
      q4Slope q b 1 0 * (-q4B q a b b) * (q4Slope q a 1 0 * (b - d)) := by
  obtain ⟨hPs, -⟩ := q4Slope_eq_of_diag hq ht0 ht1 hP
  have ev : eval ![a, b, b, d] (cacD q 0 1 3) = q4Slope q a 1 0 * (b - d) := by
    rw [eval_cacD]; exact hPs a b d
  have ew : eval ![a, b, b, d] (cacD q 0 2 3) = q4Slope q a 1 0 * (b - d) := by
    rw [eval_cacD]; exact hPs a b d
  have nv : eval ![a, b, b, d] (cacN q 0 1 3) = -q4B q a b d := by rw [eval_cacN]; rfl
  have nw : eval ![a, b, b, d] (cacN q 0 2 3) = -q4B q a b d := by rw [eval_cacN]; rfl
  have hv : eval ![a, b, b, d] (cacD q 0 1 3) ≠ 0 := by rw [ev]; exact hδ
  have hw : eval ![a, b, b, d] (cacD q 0 2 3) ≠ 0 := by rw [ew]; exact hδ
  have hSA : eval ![a, b, b, d] (cacSA q) = 0 := by
    rw [cacSA, (eval_cacClear_of_ne hq _ 3 hv hw).2, nv, nw, ev, ew, hP, mul_zero]
  have hCA : eval ![a, b, b, d] (cacCA q) = (q4Slope q a 1 0 * (b - d)) ^ 2 *
      q4B q d (-q4B q a b d / (q4Slope q a 1 0 * (b - d)))
        (-q4B q a b d / (q4Slope q a 1 0 * (b - d))) := by
    rw [cacCA, (eval_cacClear_of_ne hq _ 3 hv hw).1, nv, nw, ev, ew, sq]
    rfl
  have hSB : eval ![a, b, b, d] (cacSB q) =
      q4Slope q b 1 0 * (-q4B q a b b) * (q4Slope q a 1 0 * (b - d)) := by
    rw [cacSB, eval_cacClear]
    simp only [eval_cacP, eval_cacN, eval_cacD, eval_X, map_zero, map_one]
    change q4Slope q b 0 0 * (q4Slope q a b b - -q4B q a b b) *
        (q4Slope q a b d - -q4B q a b d) +
      q4Slope q b 1 0 * -q4B q a b b * (q4Slope q a b d - -q4B q a b d) +
      q4Slope q b 0 1 * (q4Slope q a b b - -q4B q a b b) * -q4B q a b d +
      q4Slope q b 1 1 * -q4B q a b b * -q4B q a b d = _
    rw [hP b 0, hP b 1, hP a b, hPs b 0 1, hPs a b d]
    ring
  rw [cacCross, map_sub, map_mul, map_mul, hCA, hSB, hSA]
  ring

private theorem exists_ne_zero_ne_one [Infinite K] : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  exact ⟨t, fun h ↦ ht (by simp [h]), fun h ↦ ht (by simp [h])⟩

private theorem finite_zeros_quad {f : K → K} (c₀ c₁ c₂ : K)
    (hf : ∀ z, f z = c₀ + c₁ * z + c₂ * z ^ 2) {z₀ : K} (hz₀ : f z₀ ≠ 0) :
    {z | f z = 0}.Finite := by
  let P : Polynomial K := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
    Polynomial.C c₂ * Polynomial.X ^ 2
  have hev : ∀ z, P.eval z = f z := fun z ↦ by simp [P, hf]
  have hP : P ≠ 0 := by
    intro h
    apply hz₀
    rw [← hev, h, Polynomial.eval_zero]
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun z hz ↦ ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hev] at hz ⊢
  exact hz

private theorem finite_zeros_affine {f : K → K} (hf : ∀ z, f z = f 0 + z * (f 1 - f 0))
    {z₀ : K} (hz₀ : f z₀ ≠ 0) : {z | f z = 0}.Finite :=
  finite_zeros_quad (f 0) (f 1 - f 0) 0 (fun z ↦ by rw [hf z]; ring) hz₀

private theorem diagB_quad (hq : ∀ j, q.degreeOf j ≤ 1) (y z : K) :
    q4B q y z z = q4B q y 0 0 + (q4B q y 1 0 + q4B q y 0 1 - 2 * q4B q y 0 0) * z +
      (q4B q y 0 0 - q4B q y 1 0 - q4B q y 0 1 + q4B q y 1 1) * z ^ 2 := by
  have e := biaffine_interp (g := fun m n ↦ q4B q y m n)
    (fun m n ↦ (q4B_affine_mid hq y n n m).1) (fun m n ↦ (q4B_affine_mid hq y m n n).2.1) z z
  linear_combination e

/-- Over an infinite field, for a slope vanishing on the diagonal and a single system with a
regular datum, there is a point `(a, b, d)` where every factor of `eval_cacCross_diag` is
nonzero. Project-local. -/
theorem exists_diag_point [Infinite K] (hq : ∀ j, q.degreeOf j ≤ 1)
    (hP : ∀ a b, q4Slope q a b b = 0) (hreg : ∃ d, (BollSystem.single q).Regular d) :
    ∃ a b d : K, q4Slope q a 1 0 ≠ 0 ∧ q4Slope q b 1 0 ≠ 0 ∧ b ≠ d ∧ q4B q a b b ≠ 0 ∧
      q4B q d (-q4B q a b d / (q4Slope q a 1 0 * (b - d)))
        (-q4B q a b d / (q4Slope q a 1 0 * (b - d))) ≠ 0 := by
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_one (K := K)
  obtain ⟨hPs, hh⟩ := q4Slope_eq_of_diag hq ht0 ht1 hP
  obtain ⟨a₀, c₀, hB₀⟩ := exists_q4B_diag_ne_zero hq ht0 ht1 hP hreg
  obtain ⟨p, h1, -⟩ := hreg
  have hx : q4Slope q (p 0) 1 0 ≠ 0 := by
    change q4Slope q (p 0) (p 1) (p 2) ≠ 0 at h1
    rw [hPs] at h1
    exact left_ne_zero_of_mul h1
  have Fh : {y | q4Slope q y 1 0 = 0}.Finite :=
    finite_zeros_affine (f := fun y ↦ q4Slope q y 1 0) (fun z ↦ hh z) hx
  have Fc : {y | q4B q y c₀ c₀ = 0}.Finite :=
    finite_zeros_affine (f := fun y ↦ q4B q y c₀ c₀)
      (fun z ↦ (q4B_affine_mid hq z c₀ c₀ z).2.2) hB₀
  have Fq : ∀ y z₀, q4B q y z₀ z₀ ≠ 0 → {z | q4B q y z z = 0}.Finite :=
    fun y z₀ hz₀ ↦ finite_zeros_quad (f := fun z ↦ q4B q y z z) _ _ _ (diagB_quad hq y) hz₀
  obtain ⟨a, ha⟩ := (Fh.union Fc).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at ha
  obtain ⟨d, hd⟩ := ((Fq a c₀ ha.2).union Fc).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hd
  have F3 : {b | b ≠ d ∧ q4B q d (-q4B q a b d / (q4Slope q a 1 0 * (b - d)))
      (-q4B q a b d / (q4Slope q a 1 0 * (b - d))) = 0}.Finite := by
    refine Set.Finite.of_injOn (f := fun b ↦ -q4B q a b d / (q4Slope q a 1 0 * (b - d)))
      (t := {z | q4B q d z z = 0}) (fun b hb ↦ hb.2) ?_ (Fq d c₀ hd.2)
    intro b₁ hb₁ b₂ hb₂ he
    have e₁ : q4Slope q a 1 0 * (b₁ - d) ≠ 0 := mul_ne_zero ha.1 (sub_ne_zero.mpr hb₁.1)
    have e₂ : q4Slope q a 1 0 * (b₂ - d) ≠ 0 := mul_ne_zero ha.1 (sub_ne_zero.mpr hb₂.1)
    simp only at he
    rw [div_eq_div_iff e₁ e₂, (q4B_affine_mid hq a 0 d b₁).1,
      (q4B_affine_mid hq a 0 d b₂).1] at he
    have hBd := (q4B_affine_mid hq a 0 d d).1
    have key : q4Slope q a 1 0 * q4B q a d d * (b₁ - b₂) = 0 := by
      rw [hBd]
      linear_combination he
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (mul_ne_zero ha.1 hd.1)
    · exact sub_eq_zero.mp h
  obtain ⟨b, hb⟩ :=
    (((Fh.union (Fq a c₀ ha.2)).union (Set.finite_singleton d)).union F3).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or] at hb
  obtain ⟨⟨⟨hb1, hb2⟩, hbd⟩, hb3⟩ := hb
  exact ⟨a, b, d, ha.1, hb1, hbd, hb2, fun h0 ↦ hb3 ⟨hbd, h0⟩⟩

/-- **Diagonal slope.** Over an infinite field, a multiaffine `q` whose single Boll system is
consistent has `q4Slope q a b b ≠ 0` for some `a, b`: the last-slot slope is not divisible by
`X₁ - X₂`. A necessary condition for oriented single-equation CAC (no irreducibility used);
not a classification, and N2-CAC (ii), N2, O2 and BHCC stay open. -/
theorem exists_q4Slope_diag_ne_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) :
    ∃ a b : K, q4Slope q a b b ≠ 0 := by
  by_contra hP
  push Not at hP
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_one (K := K)
  obtain ⟨a, b, d, ha, hb, hbd, hBab, hBv⟩ := exists_diag_point hq hP hc.1
  have hδ : q4Slope q a 1 0 * (b - d) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hbd)
  have e := eval_cacCross_diag hq ht0 ht1 hP hδ
  rw [cacCross_eq_zero hq hc, map_zero] at e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hδ) hBv) hb)
    (neg_ne_zero.mpr hBab)) hδ e.symm

/-- The diagonal-slope statement for Boll quad equations (irreducible multiaffine).
Project-local corollary of `exists_q4Slope_diag_ne_zero`. -/
theorem exists_q4Slope_diag_ne_zero_of_bollQuad [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : BollQuad q) (hc : (BollSystem.single q).Consistent) :
    ∃ a b : K, q4Slope q a b b ≠ 0 :=
  exists_q4Slope_diag_ne_zero hq.2 hc

/-! ## A non-tetrahedron family: the affine rules -/

/-- The affine quad equation `X₃ - γX₀ - αX₁ - βX₂ - δ`, i.e. the rule
`d = γa + αb + βc + δ`. Project-local example family for N2-CAC. -/
def affQuad (α β γ δ : K) : MvPolynomial (Fin 4) K :=
  X 3 - C γ * X 0 - C α * X 1 - C β * X 2 - C δ

private theorem affQuad_q4Slope (α β γ δ a b c : K) : q4Slope (affQuad α β γ δ) a b c = 1 := by
  simp [q4Slope, affQuad]

private theorem affQuad_q4Solve (α β γ δ a b c : K) :
    q4Solve (affQuad α β γ δ) a b c = γ * a + α * b + β * c + δ := by
  rw [q4Solve, affQuad_q4Slope]
  simp [affQuad]
  ring

private theorem affQuad_regular (α β γ δ : K) (d : Fin 4 → K) :
    (BollSystem.single (affQuad α β γ δ)).Regular d := by
  simp only [BollSystem.Regular, BollSystem.single, affQuad_q4Slope]
  exact ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero⟩

/-- For the affine rules, `topB - topC = (γ + αβ)(x₁ - x₂)`. Project-local. -/
theorem affQuad_topB_sub_topC (α β γ δ : K) (d : Fin 4 → K) :
    (BollSystem.single (affQuad α β γ δ)).topB d - (BollSystem.single (affQuad α β γ δ)).topC d =
      (γ + α * β) * (d 1 - d 2) := by
  simp only [BollSystem.topB, BollSystem.topC, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃,
    BollSystem.single, affQuad_q4Solve]
  ring

/-- For the affine rules, `topA - topB = (γ + αβ)(x₃ - x₁)`. Project-local. -/
theorem affQuad_topA_sub_topB (α β γ δ : K) (d : Fin 4 → K) :
    (BollSystem.single (affQuad α β γ δ)).topA d - (BollSystem.single (affQuad α β γ δ)).topB d =
      (γ + α * β) * (d 3 - d 1) := by
  simp only [BollSystem.topA, BollSystem.topB, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃,
    BollSystem.single, affQuad_q4Solve]
  ring

/-- The affine rule `d = γa + αb + βc + δ` is a consistent single system iff `γ = -αβ`
(every datum is regular). Project-local; this family includes the discrete wave equation, whose
top depends on `x`. -/
theorem affQuad_consistent_iff (α β γ δ : K) :
    (BollSystem.single (affQuad α β γ δ)).Consistent ↔ γ = -(α * β) := by
  constructor
  · rintro ⟨-, hc⟩
    have h := (hc ![0, 1, 0, 0] (affQuad_regular α β γ δ _)).2
    have e := affQuad_topB_sub_topC α β γ δ ![0, 1, 0, 0]
    rw [h, sub_self] at e
    simp at e
    linear_combination -e
  · intro hγ
    refine ⟨⟨0, affQuad_regular α β γ δ 0⟩, fun d _ ↦ ⟨?_, ?_⟩⟩
    · linear_combination affQuad_topA_sub_topB α β γ δ d + (d 3 - d 1) * hγ
    · linear_combination affQuad_topB_sub_topC α β γ δ d + (d 1 - d 2) * hγ

end

end IntegrableSystems.CubeType
