module

public import IntegrableSystems.Classification.CubeTypeN2CACX2
public import IntegrableSystems.Classification.CubeTypeN2CACRecip
public import IntegrableSystems.Classification.CubeTypeN2CACRegular
public import IntegrableSystems.Classification.CubeTypeN2CACTranslate
public import IntegrableSystems.Classification.CubeTypeN2CACFixed

/-!
# S3.N2-CAC: split slices in the middle slots, and two steps of the T1 exclusion

Blueprint chapter `Classification_CubeTypeN2CACAdjacent`.

* `oppDet_Z_eq_zero_of_infinite`, `oppDet_Y_eq_zero_of_infinite`,
  `oppDet_bad_finite_of_irreducible`, `swapDet_bad_finite_of_irreducible`: finiteness of the
  identically vanishing rows/columns of the corner determinants in slots `0,3` and `1,3`.
* `not_single_consistent_of_slot1Split`, `not_single_consistent_of_slot2Split`: an irreducible
  multiaffine `q` with full support and consistent single system has no slice
  `q(a, b₀, c, d) = ℓ(c) M(a, d)` resp. `q(a, b, c₀, d) = ℓ(b) M(a, d)` at a finite `b₀` resp.
  `c₀`, with `ℓ ≠ 0` affine and `M` bilinear of nonzero determinant.
* `t1_adjacent_p_eq_zero`, `t1_adjacent_h_eq_zero`: the adjacent coefficients of the T1 normal
  form vanish.
* `not_single_consistent_t1Final`: the displayed final T1 family (irreducible, full support,
  `k ≠ 0`, `(u₀ + u₁ r)(v₀ + v₁ r) ≠ 0`) is not consistent.

Scope: slot-1/2 split slices with `δ ≠ 0` and finite `b₀`/`c₀`. T1 is NOT excluded (the
diagonal-line lemma is open). Not a CAC classification; N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — affine and quadratic helpers -/

/-- A quadratic in one variable with infinitely many roots has zero coefficients. -/
private theorem adj_quad_coeffs_eq_zero {c₀ c₁ c₂ : K}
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

private theorem adj_slot_interp {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (v : K → Fin 4 → K) (hv : ∀ y, v y = Function.update (v 0) i y) (y : K) :
    eval (v y) q = eval (v 0) q + y * (eval (v 1) q - eval (v 0) q) := by
  have h := eval_update_affine hq i (v 0) y
  rw [slotSlope, ← hv y, ← hv 1, ← hv 0] at h
  rw [h]
  ring

/-- A difference of products of affine functions with infinitely many zeros vanishes. -/
private theorem adj_prod_affine_eq_of_infinite {f₁ f₂ f₃ f₄ : K → K}
    (h₁ : ∀ y, f₁ y = f₁ 0 + y * (f₁ 1 - f₁ 0)) (h₂ : ∀ y, f₂ y = f₂ 0 + y * (f₂ 1 - f₂ 0))
    (h₃ : ∀ y, f₃ y = f₃ 0 + y * (f₃ 1 - f₃ 0)) (h₄ : ∀ y, f₄ y = f₄ 0 + y * (f₄ 1 - f₄ 0))
    (h : Set.Infinite {y | f₁ y * f₂ y = f₃ y * f₄ y}) (y : K) : f₁ y * f₂ y = f₃ y * f₄ y := by
  obtain ⟨c0, c1, c2⟩ := adj_quad_coeffs_eq_zero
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

/-- The zero set of a nonzero affine function is finite. -/
private theorem adj_affine_zero_finite {u v : K} (h : u ≠ 0 ∨ v ≠ 0) :
    Set.Finite {x : K | u + v * x = 0} := by
  refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
  have hx' : u + v * x = 0 := hx
  have hy' : u + v * y = 0 := hy
  by_cases hv : v = 0
  · rw [hv] at hx'
    exact absurd (by simpa using hx') (h.resolve_right (not_not.2 hv))
  · exact mul_left_cancel₀ hv (by linear_combination hx' - hy')

/-- The root `τ(c) = -(m₀₀ + m₀₁ c)/(m₁₀ + m₁₁ c)` is injective on `{m₁₀ + m₁₁ c ≠ 0}` when
`m₀₀ m₁₁ - m₀₁ m₁₀ ≠ 0`. -/
private theorem adj_mobRoot_injOn {m₀₀ m₀₁ m₁₀ m₁₁ : K} (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0) :
    Set.InjOn (fun c ↦ -(m₀₀ + m₀₁ * c) / (m₁₀ + m₁₁ * c)) {c | m₁₀ + m₁₁ * c ≠ 0} := by
  intro x hx y hy hxy
  have hx' : m₁₀ + m₁₁ * x ≠ 0 := hx
  have hy' : m₁₀ + m₁₁ * y ≠ 0 := hy
  simp only [div_eq_div_iff hx' hy'] at hxy
  have : (m₀₀ * m₁₁ - m₀₁ * m₁₀) * (x - y) = 0 := by linear_combination hxy
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hδ)

/-- A nondegenerate bilinear form has a nonzero `d`-slope `m₁₀ + m₁₁ c`. -/
private theorem adj_slope_ne_zero_of_det {m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0) : m₁₀ ≠ 0 ∨ m₁₁ ≠ 0 := by
  by_cases h : m₁₀ = 0
  · exact Or.inr fun h' ↦ hδ (by rw [h, h']; ring)
  · exact Or.inl h

/-- The good parameters `{ℓ(x) ≠ 0, e(x) ≠ 0, τ(x) ∉ B}` form an infinite set. -/
private theorem adj_good_infinite [Infinite K] {l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hl : l₀ ≠ 0 ∨ l₁ ≠ 0) (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0) {B : Set K} (hB : B.Finite) :
    Set.Infinite {x | l₀ + l₁ * x ≠ 0 ∧ m₁₀ + m₁₁ * x ≠ 0 ∧
      -(m₀₀ + m₀₁ * x) / (m₁₀ + m₁₁ * x) ∉ B} := by
  have he := adj_slope_ne_zero_of_det hδ
  have hpre : Set.Finite {x | m₁₀ + m₁₁ * x ≠ 0 ∧ -(m₀₀ + m₀₁ * x) / (m₁₀ + m₁₁ * x) ∈ B} :=
    Set.Finite.of_finite_image (f := fun c ↦ -(m₀₀ + m₀₁ * c) / (m₁₀ + m₁₁ * c))
      (hB.subset (by rintro _ ⟨x, ⟨-, hx⟩, rfl⟩; exact hx))
      ((adj_mobRoot_injOn hδ).mono fun x hx ↦ hx.1)
  refine (((adj_affine_zero_finite hl).union (adj_affine_zero_finite he)).union
    hpre).infinite_compl.mono fun x hx ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  exact ⟨h1, h2, fun hb ↦ h3 ⟨h2, hb⟩⟩

/-! ## Finiteness facts -/

/-- **Columns of the corner determinant.** If `q4OppDet q Y Z = 0` for infinitely many `Z`, then
for all `Z` (it is quadratic in `Z`). Project-local (CAC adjacent split slices). -/
theorem oppDet_Z_eq_zero_of_infinite {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {Y : K} (h : Set.Infinite {Z | q4OppDet q Y Z = 0}) (Z : K) : q4OppDet q Y Z = 0 := by
  have hi : ∀ a d z, eval ![a, Y, z, d] q =
      eval ![a, Y, 0, d] q + z * (eval ![a, Y, 1, d] q - eval ![a, Y, 0, d] q) := fun a d z ↦
    adj_slot_interp hq 2 (fun z ↦ ![a, Y, z, d]) (fun z ↦ by funext j; fin_cases j <;> rfl) z
  have := adj_prod_affine_eq_of_infinite (f₁ := fun z ↦ eval ![1, Y, z, 0] q)
    (f₂ := fun z ↦ eval ![0, Y, z, 1] q) (f₃ := fun z ↦ eval ![0, Y, z, 0] q)
    (f₄ := fun z ↦ eval ![1, Y, z, 1] q) (hi 1 0) (hi 0 1) (hi 0 0) (hi 1 1)
    (h.mono fun z hz ↦ sub_eq_zero.1 hz) Z
  exact sub_eq_zero.2 this

/-- **Rows of the corner determinant.** If `q4OppDet q Y Z = 0` for infinitely many `Y`, then
for all `Y`. Project-local (CAC adjacent split slices). -/
theorem oppDet_Y_eq_zero_of_infinite {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {Z : K} (h : Set.Infinite {Y | q4OppDet q Y Z = 0}) (Y : K) : q4OppDet q Y Z = 0 := by
  have hi : ∀ a d y, eval ![a, y, Z, d] q =
      eval ![a, 0, Z, d] q + y * (eval ![a, 1, Z, d] q - eval ![a, 0, Z, d] q) := fun a d y ↦
    adj_slot_interp hq 1 (fun y ↦ ![a, y, Z, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) y
  have := adj_prod_affine_eq_of_infinite (f₁ := fun y ↦ eval ![1, y, Z, 0] q)
    (f₂ := fun y ↦ eval ![0, y, Z, 1] q) (f₃ := fun y ↦ eval ![0, y, Z, 0] q)
    (f₄ := fun y ↦ eval ![1, y, Z, 1] q) (hi 1 0) (hi 0 1) (hi 0 0) (hi 1 1)
    (h.mono fun y hy ↦ sub_eq_zero.1 hy) Y
  exact sub_eq_zero.2 this

/-- **Bad rows and columns are finite.** For an irreducible multiaffine `q` involving `X₀` and
`X₃`, only finitely many rows `Y` and columns `Z` of `q4OppDet q` vanish identically.
Project-local (CAC adjacent split slices). -/
theorem oppDet_bad_finite_of_irreducible [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (h0 : (0 : Fin 4) ∈ q.vars)
    (h3 : (3 : Fin 4) ∈ q.vars) :
    Set.Finite {Y | ∀ Z, q4OppDet q Y Z = 0} ∧ Set.Finite {Z | ∀ Y, q4OppDet q Y Z = 0} := by
  have hD := cornerDetPoly_ne_zero_of_irreducible hq hirr (s := 0) (t := 3) (by decide) h0 h3
  have hz : (∀ Y Z, q4OppDet q Y Z = 0) → cornerDetPoly q 0 3 = 0 := fun h ↦
    MvPolynomial.funext fun x ↦ by rw [eval_cornerDetPoly_zero_three, h, map_zero]
  constructor
  · by_contra hinf
    exact hD (hz fun Y Z ↦ oppDet_Y_eq_zero_of_infinite hq ((Set.not_finite.1 hinf).mono
      (s := {Y | ∀ Z, q4OppDet q Y Z = 0})
      fun Y (hY : ∀ Z, q4OppDet q Y Z = 0) ↦ hY Z) Y)
  · by_contra hinf
    exact hD (hz fun Y Z ↦ oppDet_Z_eq_zero_of_infinite hq ((Set.not_finite.1 hinf).mono
      (s := {Z | ∀ Y, q4OppDet q Y Z = 0})
      fun Z (hZ : ∀ Y, q4OppDet q Y Z = 0) ↦ hZ Y) Z)

/-- The swap determinant `q4SwapDet q a c` is quadratic in `a`. -/
private theorem swapDet_A_of_infinite {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {c : K} (h : Set.Infinite {a | q4SwapDet q a c = 0}) (a : K) : q4SwapDet q a c = 0 := by
  have hi : ∀ b d y, eval ![y, b, c, d] q =
      eval ![0, b, c, d] q + y * (eval ![1, b, c, d] q - eval ![0, b, c, d] q) := fun b d y ↦
    adj_slot_interp hq 0 (fun y ↦ ![y, b, c, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) y
  have := adj_prod_affine_eq_of_infinite (f₁ := fun y ↦ eval ![y, 1, c, 0] q)
    (f₂ := fun y ↦ eval ![y, 0, c, 1] q) (f₃ := fun y ↦ eval ![y, 0, c, 0] q)
    (f₄ := fun y ↦ eval ![y, 1, c, 1] q) (hi 1 0) (hi 0 1) (hi 0 0) (hi 1 1)
    (h.mono fun y hy ↦ sub_eq_zero.1 hy) a
  exact sub_eq_zero.2 this

/-- The swap determinant `q4SwapDet q a c` is quadratic in `c`. -/
private theorem swapDet_C_of_infinite {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {a : K} (h : Set.Infinite {c | q4SwapDet q a c = 0}) (c : K) : q4SwapDet q a c = 0 := by
  have hi : ∀ b d y, eval ![a, b, y, d] q =
      eval ![a, b, 0, d] q + y * (eval ![a, b, 1, d] q - eval ![a, b, 0, d] q) := fun b d y ↦
    adj_slot_interp hq 2 (fun y ↦ ![a, b, y, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) y
  have := adj_prod_affine_eq_of_infinite (f₁ := fun y ↦ eval ![a, 1, y, 0] q)
    (f₂ := fun y ↦ eval ![a, 0, y, 1] q) (f₃ := fun y ↦ eval ![a, 0, y, 0] q)
    (f₄ := fun y ↦ eval ![a, 1, y, 1] q) (hi 1 0) (hi 0 1) (hi 0 0) (hi 1 1)
    (h.mono fun y hy ↦ sub_eq_zero.1 hy) c
  exact sub_eq_zero.2 this

/-- **Bad swap rows are finite.** For an irreducible multiaffine `q` involving `X₁` and `X₃`,
only finitely many `a` have `q4SwapDet q a ·` identically zero. Project-local (CAC adjacent
split slices). -/
theorem swapDet_bad_finite_of_irreducible [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (h1 : (1 : Fin 4) ∈ q.vars)
    (h3 : (3 : Fin 4) ∈ q.vars) : Set.Finite {a | ∀ z, q4SwapDet q a z = 0} := by
  have hD := cornerDetPoly_ne_zero_of_irreducible hq hirr (s := 1) (t := 3) (by decide) h1 h3
  by_contra hinf
  refine hD (MvPolynomial.funext fun x ↦ ?_)
  rw [eval_cornerDetPoly_one_three, map_zero]
  exact swapDet_A_of_infinite hq ((Set.not_finite.1 hinf).mono
    (s := {a | ∀ z, q4SwapDet q a z = 0})
    fun a (ha : ∀ z, q4SwapDet q a z = 0) ↦ ha (x 2)) (x 0)

/-! ## The two exclusions -/

/-- **Cross step.** If `q(x, Y, Z, 0) s(y) = q(y, Y, Z, 0) s(x)` with `s(t)` the last slope at
`(t, Y, Z)` and `x ≠ y`, the corner determinant vanishes at `(Y, Z)`. -/
private theorem oppDet_eq_zero_of_cross {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {x y Y Z : K} (hxy : x ≠ y)
    (h : eval ![x, Y, Z, 0] q * q4Slope q y Y Z = eval ![y, Y, Z, 0] q * q4Slope q x Y Z) :
    q4OppDet q Y Z = 0 := by
  have i0 : ∀ d t, eval ![t, Y, Z, d] q =
      eval ![0, Y, Z, d] q + t * (eval ![1, Y, Z, d] q - eval ![0, Y, Z, d] q) := fun d t ↦
    adj_slot_interp hq 0 (fun t ↦ ![t, Y, Z, d]) (fun t ↦ by funext j; fin_cases j <;> rfl) t
  rw [q4Slope, q4Slope, i0 0 x, i0 1 x, i0 0 y, i0 1 y] at h
  have e : (x - y) * q4OppDet q Y Z = 0 := by
    rw [q4OppDet]
    linear_combination h
  exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hxy)

/-- The `b`-pencil at fixed `(a, c)`: slope and solve as an affine function and a Möbius root
whose determinant is `-q4SwapDet q a c`. -/
private theorem pencil_b {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (a c : K)
    {A₀ A₁ B₀ B₁ : K} (hA₀ : eval ![a, 0, c, 0] q = A₀) (hA₁ : eval ![a, 0, c, 1] q = A₁)
    (hB₀ : eval ![a, 1, c, 0] q = B₀) (hB₁ : eval ![a, 1, c, 1] q = B₁) :
    (∀ b, q4Slope q a b c = (A₁ - A₀) + (B₁ - B₀ - A₁ + A₀) * b) ∧
    (∀ b, q4Solve q a b c = -(A₀ + (B₀ - A₀) * b) / ((A₁ - A₀) + (B₁ - B₀ - A₁ + A₀) * b)) ∧
    A₀ * (B₁ - B₀ - A₁ + A₀) - (B₀ - A₀) * (A₁ - A₀) = -q4SwapDet q a c := by
  have i1 : ∀ d t, eval ![a, t, c, d] q =
      eval ![a, 0, c, d] q + t * (eval ![a, 1, c, d] q - eval ![a, 0, c, d] q) := fun d t ↦
    adj_slot_interp hq 1 (fun t ↦ ![a, t, c, d]) (fun t ↦ by funext j; fin_cases j <;> rfl) t
  have hs : ∀ b, q4Slope q a b c = (A₁ - A₀) + (B₁ - B₀ - A₁ + A₀) * b := fun b ↦ by
    rw [q4Slope, i1 1 b, i1 0 b, hA₀, hA₁, hB₀, hB₁]; ring
  refine ⟨hs, fun b ↦ ?_, by rw [q4SwapDet, hA₀, hA₁, hB₀, hB₁]; ring⟩
  rw [q4Solve, hs, i1 0 b, hA₀, hB₀, mul_comm b]

/-- **No split slice at a fixed value of slot `1`.** An irreducible multiaffine `q` involving
all four variables, with consistent single system, has no slice
`q(a, b₀, c, d) = (l₀ + l₁ c)(m₀₀ + m₀₁ a + (m₁₀ + m₁₁ a) d)` with `(l₀, l₁) ≠ 0` and
`m₀₀ m₁₁ - m₀₁ m₁₀ ≠ 0`. Finite `b₀` only. Project-local (CAC adjacent split slices). -/
theorem not_single_consistent_of_slot1Split [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {b₀ l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hl : l₀ ≠ 0 ∨ l₁ ≠ 0) (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    (hs : ∀ a c d : K, eval ![a, b₀, c, d] q =
      (l₀ + l₁ * c) * (m₀₀ + m₀₁ * a + (m₁₀ + m₁₁ * a) * d)) : False := by
  have hslope : ∀ a t, q4Slope q a b₀ t = (l₀ + l₁ * t) * (m₁₀ + m₁₁ * a) := fun a t ↦ by
    rw [q4Slope, hs, hs]; ring
  have hsolve : ∀ a t, l₀ + l₁ * t ≠ 0 →
      q4Solve q a b₀ t = -(m₀₀ + m₀₁ * a) / (m₁₀ + m₁₁ * a) := fun a t ht ↦ by
    rw [q4Solve, hslope, hs, mul_zero, add_zero, ← mul_neg, mul_div_mul_left _ _ ht]
  obtain ⟨hbadY, -⟩ := oppDet_bad_finite_of_irreducible hq hirr (hv 0) (hv 3)
  have hbadS := swapDet_bad_finite_of_irreducible hq hirr (hv 1) (hv 3)
  -- choice of `a`
  obtain ⟨a, ⟨-, hea, hbad⟩, hsw⟩ := ((adj_good_infinite hl hδ hbadY).sdiff hbadS).nonempty
  set m := -(m₀₀ + m₀₁ * a) / (m₁₀ + m₁₁ * a) with hm
  -- choice of `z`
  have hswF : Set.Finite {z | q4SwapDet q a z = 0} := by
    by_contra hinf
    exact hsw fun z ↦ swapDet_C_of_infinite hq (Set.not_finite.1 hinf) z
  obtain ⟨z, hz⟩ := ((adj_affine_zero_finite hl).union hswF).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hz
  obtain ⟨hlz, hswz⟩ := hz
  -- the `c`-pencil
  obtain ⟨hpS, hpW, hpD⟩ := pencil_b hq a z rfl rfl rfl rfl
  set A₀ := eval ![a, 0, z, 0] q
  set A₁ := eval ![a, 0, z, 1] q
  set B₀ := eval ![a, 1, z, 0] q
  set B₁ := eval ![a, 1, z, 1] q
  have hpδ : A₀ * (B₁ - B₀ - A₁ + A₀) - (B₀ - A₀) * (A₁ - A₀) ≠ 0 := by
    rw [hpD]; exact neg_ne_zero.2 hswz
  have hpe := adj_slope_ne_zero_of_det hpδ
  -- the admissible `c`
  have hadm : Set.Infinite {c | (A₁ - A₀) + (B₁ - B₀ - A₁ + A₀) * c ≠ 0 ∧
      l₀ + l₁ * c ≠ 0 ∧ c ≠ z} := by
    refine (((adj_affine_zero_finite hpe).union (adj_affine_zero_finite hl)).union
      (Set.finite_singleton z)).infinite_compl.mono fun c hc ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      not_or] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  have himg := hadm.image ((adj_mobRoot_injOn hpδ).mono
    (s₁ := {c | (A₁ - A₀) + (B₁ - B₀ - A₁ + A₀) * c ≠ 0 ∧ l₀ + l₁ * c ≠ 0 ∧ c ≠ z})
    fun c hc ↦ hc.1)
  refine hbad fun Z ↦ oppDet_Z_eq_zero_of_infinite hq (himg.mono ?_) Z
  rintro _ ⟨c, ⟨hsc, hlc, hcz⟩, rfl⟩
  have k1 : q4Slope q a b₀ c ≠ 0 := by rw [hslope]; exact mul_ne_zero hlc hea
  have k2 : q4Slope q a c z ≠ 0 := by rw [hpS]; exact hsc
  have k3 : q4Slope q a b₀ z ≠ 0 := by rw [hslope]; exact mul_ne_zero hlz hea
  have key : eval ![z, q4Solve q a b₀ z, q4Solve q a c z, 0] q *
      q4Slope q c (q4Solve q a b₀ c) (q4Solve q a c z) =
      eval ![c, q4Solve q a b₀ c, q4Solve q a c z, 0] q *
      q4Slope q z (q4Solve q a b₀ z) (q4Solve q a c z) :=
    single_cross_AC_of_consistent (p := ![a, b₀, c, z]) hq hc k1 k2 k3
  rw [hsolve a c hlc, hsolve a z hlz] at key
  have := oppDet_eq_zero_of_cross hq (Ne.symm hcz) key
  rw [hpW] at this
  exact this

/-- **No split slice at a fixed value of slot `2`.** An irreducible multiaffine `q` involving
all four variables, with consistent single system, has no slice
`q(a, b, c₀, d) = (l₀ + l₁ b)(m₀₀ + m₀₁ a + (m₁₀ + m₁₁ a) d)` with `(l₀, l₁) ≠ 0` and
`m₀₀ m₁₁ - m₀₁ m₁₀ ≠ 0`. Finite `c₀` only. Project-local (CAC adjacent split slices). -/
theorem not_single_consistent_of_slot2Split [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {c₀ l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hl : l₀ ≠ 0 ∨ l₁ ≠ 0) (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    (hs : ∀ a b d : K, eval ![a, b, c₀, d] q =
      (l₀ + l₁ * b) * (m₀₀ + m₀₁ * a + (m₁₀ + m₁₁ * a) * d)) : False := by
  have hslope : ∀ a t, q4Slope q a t c₀ = (l₀ + l₁ * t) * (m₁₀ + m₁₁ * a) := fun a t ↦ by
    rw [q4Slope, hs, hs]; ring
  have hsolve : ∀ a t, l₀ + l₁ * t ≠ 0 →
      q4Solve q a t c₀ = -(m₀₀ + m₀₁ * a) / (m₁₀ + m₁₁ * a) := fun a t ht ↦ by
    rw [q4Solve, hslope, hs, mul_zero, add_zero, ← mul_neg, mul_div_mul_left _ _ ht]
  obtain ⟨-, hbadZ⟩ := oppDet_bad_finite_of_irreducible hq hirr (hv 0) (hv 3)
  have hbadS := swapDet_bad_finite_of_irreducible hq hirr (hv 1) (hv 3)
  -- choice of `a`
  obtain ⟨a, ⟨-, hea, hbad⟩, hsw⟩ := ((adj_good_infinite hl hδ hbadZ).sdiff hbadS).nonempty
  -- choice of `c`
  have hswF : Set.Finite {z | q4SwapDet q a z = 0} := by
    by_contra hinf
    exact hsw fun z ↦ swapDet_C_of_infinite hq (Set.not_finite.1 hinf) z
  obtain ⟨c, hz⟩ := ((adj_affine_zero_finite hl).union hswF).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hz
  obtain ⟨hlc, hswc⟩ := hz
  -- the `b`-pencil
  obtain ⟨hpS, hpW, hpD⟩ := pencil_b hq a c rfl rfl rfl rfl
  set A₀ := eval ![a, 0, c, 0] q
  set A₁ := eval ![a, 0, c, 1] q
  set B₀ := eval ![a, 1, c, 0] q
  set B₁ := eval ![a, 1, c, 1] q
  have hpδ : A₀ * (B₁ - B₀ - A₁ + A₀) - (B₀ - A₀) * (A₁ - A₀) ≠ 0 := by
    rw [hpD]; exact neg_ne_zero.2 hswc
  have hpe := adj_slope_ne_zero_of_det hpδ
  -- the admissible `b`
  have hadm : Set.Infinite {b | (A₁ - A₀) + (B₁ - B₀ - A₁ + A₀) * b ≠ 0 ∧
      l₀ + l₁ * b ≠ 0 ∧ b ≠ c} := by
    refine (((adj_affine_zero_finite hpe).union (adj_affine_zero_finite hl)).union
      (Set.finite_singleton c)).infinite_compl.mono fun b hb ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      not_or] at hb
    exact ⟨hb.1.1, hb.1.2, hb.2⟩
  have himg := hadm.image ((adj_mobRoot_injOn hpδ).mono
    (s₁ := {b | (A₁ - A₀) + (B₁ - B₀ - A₁ + A₀) * b ≠ 0 ∧ l₀ + l₁ * b ≠ 0 ∧ b ≠ c})
    fun b hb ↦ hb.1)
  refine hbad fun Y ↦ oppDet_Y_eq_zero_of_infinite hq (himg.mono ?_) Y
  rintro _ ⟨b, ⟨hsb, hlb, hbc⟩, rfl⟩
  have k1 : q4Slope q a b c ≠ 0 := by rw [hpS]; exact hsb
  have k2 : q4Slope q a c c₀ ≠ 0 := by rw [hslope]; exact mul_ne_zero hlc hea
  have k3 : q4Slope q a b c₀ ≠ 0 := by rw [hslope]; exact mul_ne_zero hlb hea
  have key : eval ![b, q4Solve q a b c, q4Solve q a b c₀, 0] q *
      q4Slope q c (q4Solve q a b c) (q4Solve q a c c₀) =
      eval ![c, q4Solve q a b c, q4Solve q a c c₀, 0] q *
      q4Slope q b (q4Solve q a b c) (q4Solve q a b c₀) :=
    single_cross_BC_of_consistent (p := ![a, b, c, c₀]) hq hc k1 k2 k3
  rw [hsolve a c hlc, hsolve a b hlb] at key
  have := oppDet_eq_zero_of_cross hq hbc key
  rw [hpW] at this
  exact this

/-! ## Two steps of the T1 exclusion -/

/-- **Adjacent coefficient `p` vanishes.** If `q(a, b, 0, d) = b((u₀ + u₁ a) d + p (a - r))`
with `u₀ + u₁ r ≠ 0`, for an irreducible multiaffine full-support `q` with consistent single
system, then `p = 0`. Project-local (T1 normal form, CAC adjacent split slices). -/
theorem t1_adjacent_p_eq_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {u₀ u₁ p r : K} (hu : u₀ + u₁ * r ≠ 0)
    (hs : ∀ a b d : K, eval ![a, b, 0, d] q = b * ((u₀ + u₁ * a) * d + p * (a - r))) :
    p = 0 := by
  by_contra hp
  refine not_single_consistent_of_slot2Split hq hirr hv hc (c₀ := 0) (l₀ := 0) (l₁ := 1)
    (m₀₀ := -(p * r)) (m₀₁ := p) (m₁₀ := u₀) (m₁₁ := u₁) (Or.inr one_ne_zero) ?_ ?_
  · have e : -(p * r) * u₁ - p * u₀ = -(p * (u₀ + u₁ * r)) := by ring
    rw [e]
    exact neg_ne_zero.2 (mul_ne_zero hp hu)
  · intro a b d
    rw [hs]
    ring

/-- **Adjacent coefficient `h` vanishes.** If `q(a, 0, c, d) = c((v₀ + v₁ a) d + h (a - r))`
with `v₀ + v₁ r ≠ 0`, for an irreducible multiaffine full-support `q` with consistent single
system, then `h = 0`. Project-local (T1 normal form, CAC adjacent split slices). -/
theorem t1_adjacent_h_eq_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {v₀ v₁ h r : K} (hvr : v₀ + v₁ * r ≠ 0)
    (hs : ∀ a c d : K, eval ![a, 0, c, d] q = c * ((v₀ + v₁ * a) * d + h * (a - r))) :
    h = 0 := by
  by_contra hh
  refine not_single_consistent_of_slot1Split hq hirr hv hc (b₀ := 0) (l₀ := 0) (l₁ := 1)
    (m₀₀ := -(h * r)) (m₀₁ := h) (m₁₀ := v₀) (m₁₁ := v₁) (Or.inr one_ne_zero) ?_ ?_
  · have e : -(h * r) * v₁ - h * v₀ = -(h * (v₀ + v₁ * r)) := by ring
    rw [e]
    exact neg_ne_zero.2 (mul_ne_zero hh hvr)
  · intro a c d
    rw [hs]
    ring

/-! ## Project-local Mathlib supplement — the final T1 family -/

private theorem adj_eval_aeval (x : Fin 4 → K) (v : Fin 4 → MvPolynomial (Fin 4) K)
    (q : MvPolynomial (Fin 4) K) : eval x (aeval v q) = eval (fun i ↦ eval x (v i)) q := by
  rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact aeval_bind₁ _ _ _

private theorem adj_deg_add {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f + g).degreeOf i ≤ max a b :=
  (degreeOf_add_le _ _ _).trans (max_le_max hf hg)

private theorem adj_deg_sub {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f - g).degreeOf i ≤ max a b :=
  (degreeOf_sub_le _ _ _).trans (max_le_max hf hg)

private theorem adj_deg_mul {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f * g).degreeOf i ≤ a + b :=
  (degreeOf_mul_le _ _ _).trans (add_le_add hf hg)

private theorem adj_deg_C {i : Fin 4} (c : K) : (C c : MvPolynomial (Fin 4) K).degreeOf i ≤ 0 := by
  rw [degreeOf_C]

private theorem adj_deg_X {i : Fin 4} (j : Fin 4) :
    (X j : MvPolynomial (Fin 4) K).degreeOf i ≤ if i = j then 1 else 0 := by
  rw [degreeOf_X]

/-- The final T1 family is multi-affine. -/
private theorem t1Final_multiAffine (u₀ u₁ v₀ v₁ w₀ w₁ k r : K) (i : Fin 4) :
    (X 3 * (X 1 * (C u₀ + C u₁ * X 0) + X 2 * (C v₀ + C v₁ * X 0) +
      X 1 * X 2 * (C w₀ + C w₁ * X 0)) + C k * (X 0 - C r) * X 1 * X 2 :
        MvPolynomial (Fin 4) K).degreeOf i ≤ 1 :=
  (adj_deg_add (adj_deg_mul (adj_deg_X 3) (adj_deg_add (adj_deg_add
    (adj_deg_mul (adj_deg_X 1) (adj_deg_add (adj_deg_C u₀) (adj_deg_mul (adj_deg_C u₁) (adj_deg_X 0))))
    (adj_deg_mul (adj_deg_X 2) (adj_deg_add (adj_deg_C v₀) (adj_deg_mul (adj_deg_C v₁) (adj_deg_X 0)))))
    (adj_deg_mul (adj_deg_mul (adj_deg_X 1) (adj_deg_X 2))
      (adj_deg_add (adj_deg_C w₀) (adj_deg_mul (adj_deg_C w₁) (adj_deg_X 0))))))
    (adj_deg_mul (adj_deg_mul (adj_deg_mul (adj_deg_C k) (adj_deg_sub (adj_deg_X 0) (adj_deg_C r)))
      (adj_deg_X 1)) (adj_deg_X 2))).trans (by revert i; decide)

/-- The reciprocal pullback of the final T1 family, by complemented coefficients. -/
private theorem t1Final_recip [Infinite K] (u₀ u₁ v₀ v₁ w₀ w₁ k r : K) :
    mobPull4 (X 3 * (X 1 * (C u₀ + C u₁ * X 0) + X 2 * (C v₀ + C v₁ * X 0) +
      X 1 * X 2 * (C w₀ + C w₁ * X 0)) + C k * (X 0 - C r) * X 1 * X 2 :
        MvPolynomial (Fin 4) K) 0 1 1 0 =
      C u₀ * X 0 * X 2 + C u₁ * X 2 + C v₀ * X 0 * X 1 + C v₁ * X 1 + C w₀ * X 0 + C w₁ +
        C k * (1 - C r * X 0) * X 3 := by
  have hX : (∏ i, X i : MvPolynomial (Fin 4) K) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ X_ne_zero i
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hX)
  refine MvPolynomial.funext fun y ↦ ?_
  simp only [map_mul, map_sub, map_prod, eval_X, map_zero]
  by_cases hy : ∀ i, y i ≠ 0
  · rw [eval_mobPull4_of_ne (t1Final_multiAffine u₀ u₁ v₀ v₁ w₀ w₁ k r)
      (fun i ↦ by simpa using hy i)]
    have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    have h3 := hy 3
    simp only [Fin.prod_univ_four, mobMap, map_add, map_mul, map_sub, map_one, eval_X, eval_C]
    simp only [zero_mul, zero_add, one_mul, add_zero]
    field_simp
    ring
  · push Not at hy
    obtain ⟨i, hi⟩ := hy
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]

/-- The last-slot slope of the reciprocal of the final T1 family. -/
private theorem t1Final_recip_slope [Infinite K] (u₀ u₁ v₀ v₁ w₀ w₁ k r : K) :
    slotSlopePoly (C u₀ * X 0 * X 2 + C u₁ * X 2 + C v₀ * X 0 * X 1 + C v₁ * X 1 + C w₀ * X 0 +
      C w₁ + C k * (1 - C r * X 0) * X 3 : MvPolynomial (Fin 4) K) 3 =
      C k - C (k * r) * X 0 := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_slotSlopePoly, slotSlope]
  simp
  ring

/-- **The final T1 family is not consistent.** For `k ≠ 0` and `(u₀ + u₁ r)(v₀ + v₁ r) ≠ 0`,
if `F = X₃(X₁ u(X₀) + X₂ v(X₀) + X₁X₂ w(X₀)) + k (X₀ - r) X₁X₂` is irreducible with all four
variables, its single system is not consistent. Concerns this displayed family only; the
reduction of a general T1 slice to it is not formalized. Project-local (T1 exclusion step). -/
theorem not_single_consistent_t1Final [Infinite K] {u₀ u₁ v₀ v₁ w₀ w₁ k r : K} (hk : k ≠ 0)
    (huv : (u₀ + u₁ * r) * (v₀ + v₁ * r) ≠ 0)
    (hirr : Irreducible (X 3 * (X 1 * (C u₀ + C u₁ * X 0) + X 2 * (C v₀ + C v₁ * X 0) +
      X 1 * X 2 * (C w₀ + C w₁ * X 0)) + C k * (X 0 - C r) * X 1 * X 2 :
        MvPolynomial (Fin 4) K))
    (hv : ∀ i, i ∈ (X 3 * (X 1 * (C u₀ + C u₁ * X 0) + X 2 * (C v₀ + C v₁ * X 0) +
      X 1 * X 2 * (C w₀ + C w₁ * X 0)) + C k * (X 0 - C r) * X 1 * X 2 :
        MvPolynomial (Fin 4) K).vars) :
    ¬ (BollSystem.single (X 3 * (X 1 * (C u₀ + C u₁ * X 0) + X 2 * (C v₀ + C v₁ * X 0) +
      X 1 * X 2 * (C w₀ + C w₁ * X 0)) + C k * (X 0 - C r) * X 1 * X 2 :
        MvPolynomial (Fin 4) K)).Consistent := by
  intro hc
  have hq := t1Final_multiAffine u₀ u₁ v₀ v₁ w₀ w₁ k r
  have hirr' := irreducible_mobPull4_recip hq hirr hv
  have hv' := mem_vars_mobPull4_recip hq hirr hv
  have hc' := single_mobPull4_consistent_of_irreducible hq (by simp : (0 : K) * 0 - 1 * 1 ≠ 0)
    hc hirr' hv'
  have hq' := mobPull4_degreeOf_le (X 3 * (X 1 * (C u₀ + C u₁ * X 0) + X 2 * (C v₀ + C v₁ * X 0) +
    X 1 * X 2 * (C w₀ + C w₁ * X 0)) + C k * (X 0 - C r) * X 1 * X 2 : MvPolynomial (Fin 4) K)
    0 1 1 0
  have hG := t1Final_recip u₀ u₁ v₀ v₁ w₀ w₁ k r
  have hP := t1Final_recip_slope u₀ u₁ v₀ v₁ w₀ w₁ k r
  rw [← hG] at hP
  by_cases hr : r = 0
  · subst hr
    have hP' : slotSlopePoly (mobPull4 (X 3 * (X 1 * (C u₀ + C u₁ * X 0) +
        X 2 * (C v₀ + C v₁ * X 0) + X 1 * X 2 * (C w₀ + C w₁ * X 0)) +
        C k * (X 0 - C 0) * X 1 * X 2 : MvPolynomial (Fin 4) K) 0 1 1 0) 3 = C k := by
      rw [hP]; simp
    obtain ⟨α, β, δ, hA⟩ := single_consistent_affine_of_slope_const hq' hk hP' hc'
    rw [hG] at hA
    have e00 := congrArg (eval ![0, 0, 0, 0]) hA
    have e10 := congrArg (eval ![1, 0, 0, 0]) hA
    have e01 := congrArg (eval ![0, 0, 1, 0]) hA
    have e11 := congrArg (eval ![1, 0, 1, 0]) hA
    simp [affQuad] at e00 e10 e01 e11
    have hu : u₀ = 0 := by linear_combination e11 - e10 - e01 + e00
    apply huv
    rw [hu]
    ring
  · have hκ : -(k * r) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hk hr)
    have hP' : slotSlopePoly (mobPull4 (X 3 * (X 1 * (C u₀ + C u₁ * X 0) +
        X 2 * (C v₀ + C v₁ * X 0) + X 1 * X 2 * (C w₀ + C w₁ * X 0)) +
        C k * (X 0 - C r) * X 1 * X 2 : MvPolynomial (Fin 4) K) 0 1 1 0) 3 =
        C (-(k * r)) * (X 0 - C r⁻¹) := by
      have e : -(k * r) * r⁻¹ = -k := by field_simp
      rw [hP, mul_sub, ← C_mul, e, C_neg, C_neg]
      ring
    obtain ⟨c, hc0, hT, -⟩ := single_consistent_monoQuadA_of_translated_slope hq' hκ hP' hirr' hc'
    rw [mobPull4_translate_eq_aeval hq', hG] at hT
    have e00 := congrArg (eval ![0, 0, 0, 0]) hT
    have e10 := congrArg (eval ![0, 1, 0, 0]) hT
    have e01 := congrArg (eval ![0, 0, 1, 0]) hT
    have e11 := congrArg (eval ![0, 1, 1, 0]) hT
    simp only [adj_eval_aeval] at e00 e10 e01 e11
    simp [monoQuadA] at e00 e10 e01 e11
    have h0 : -(k * r) * c = 0 := by linear_combination e11 - e10 - e01 + e00
    exact mul_ne_zero hκ hc0 h0

end

end IntegrableSystems.CubeType
