module

public import IntegrableSystems.Classification.O2Param.ParamDefs
public import IntegrableSystems.Classification.O2Param.ParamMiwa
public import IntegrableSystems.Classification.CubeTypeU0EdgeQuad

/-!
# O2-P: Degree ≤ 2 Covariant Classification on the 4-Cube

We analyze the 4-dimensional space of reflection-antisymmetric `(-1, -1, -1)` multiaffine
8-vertex equations of total degree `≤ 2`, spanned by
* `d₀`: the linear sign character `X₀ - X₁ - X₂ - X₃ + X₄ + X₅ + X₆ - X₇`,
* `d₁`: `X₁ X₂ - X₀ X₄ - X₅ X₆ + X₃ X₇`,
* `d₂`: `X₁ X₃ - X₀ X₅ - X₄ X₆ + X₂ X₇`,
* `d₃`: `X₂ X₃ - X₄ X₅ - X₀ X₆ + X₁ X₇`.

## Main results

* `deg2ReflNeg_reflCovariant`, `deg2ReflNeg_multiAffine`: every combination
  `c0 * d₀ + c1 * d₁ + c2 * d₂ + c3 * d₃` is multiaffine and `(-1, -1, -1)` reflection-covariant.
* `deg2ReflNegSystem_genericAgreeS_iff`: **Complete 4-face classification** when `∀ f, c0 f ≠ 0`
  over any infinite field `K` with `(2 : K) ≠ 0`. Besides the linear sign character
  `c1 = c2 = c3 = 0`, there are **exactly three** 1-parameter 4-face families (`Deg2ReflNegPairing`),
  corresponding to the three partitions of `{0, 1, 2, 3}` into two disjoint pairs
  (`{0,1}|{2,3}`, `{0,2}|{1,3}`, `{0,3}|{1,2}`).
* `deg2ReflNegRule_paramGenericAgree_iff`: **Parametric collapse** — for any parametric rule
  `deg2ReflNegRule c0 c1 c2 c3` with `∀ a b c, c0 a b c ≠ 0`, `ParamGenericAgree` holds iff
  `∀ a b c, c1 a b c = 0 ∧ c2 a b c = 0 ∧ c3 a b c = 0` (collapsing purely to `c0 * d₀`).
* `deg2ReflNegRule_paramGenericAgreeOn_distinct`: even restricting `ParamGenericAgreeOn` to
  injective 4-tuples `Function.Injective α` (with `[Infinite A]`), a 5-point combinatorial
  obstruction forces all three pairing branches to vanish (`c1 = c2 = c3 = 0`).
* Pure quadratic `(-,-,-)` (`c0 = 0`):
  - `deg2ReflNegSystem_pureQuad_pairing_genericAgreeS`: the three pairing branches remain
    `GenericAgreeS` as 4-face systems even when `c0 = 0` (for `u ≠ 0`).
  - `not_genericAgree_deg2ReflNeg_pureQuad` & `not_paramGenericAgree_deg2ReflNeg_pureQuad`:
    over any infinite field `K` (even characteristic 2), **no** constant pure quadratic
    `c1 * d₁ + c2 * d₂ + c3 * d₃` satisfies `GenericAgree`, and hence **no** parametric pure
    quadratic rule satisfies `ParamGenericAgree`.
* `edgeQuad_not_s3Covariant`: over any field `K`, for any `r, k : A → K` with `∃ b, r b ≠ 0` and
  any `σ ≠ 0` (in particular `σ = ±1`), the parameterized edge quadric
  `fun _ b _ ↦ evalP (u0EdgeQuad 1 (r b) (k b))` is not `S3Covariant` with character `σ`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Param

open Function MvPolynomial IntegrableSystems.CubeType

section Field

variable {A K : Type*} [Field K]

/-! ## The four `(-1, -1, -1)` reflection-antisymmetric degree ≤ 2 basis forms -/

/-- Linear sign character `d₀`. -/
def deg2D0 (f : Fin 8 → K) : K :=
  f 0 - f 1 - f 2 - f 3 + f 4 + f 5 + f 6 - f 7

/-- First reflection-antisymmetric quadratic basis form `d₁`. -/
def deg2D1 (f : Fin 8 → K) : K :=
  f 1 * f 2 - f 0 * f 4 - f 5 * f 6 + f 3 * f 7

/-- Second reflection-antisymmetric quadratic basis form `d₂`. -/
def deg2D2 (f : Fin 8 → K) : K :=
  f 1 * f 3 - f 0 * f 5 - f 4 * f 6 + f 2 * f 7

/-- Third reflection-antisymmetric quadratic basis form `d₃`. -/
def deg2D3 (f : Fin 8 → K) : K :=
  f 2 * f 3 - f 4 * f 5 - f 0 * f 6 + f 1 * f 7

/-- Linear combination `c0 * d₀ + c1 * d₁ + c2 * d₂ + c3 * d₃`. -/
def deg2ReflNeg (c0 c1 c2 c3 : K) (f : Fin 8 → K) : K :=
  c0 * deg2D0 f + c1 * deg2D1 f + c2 * deg2D2 f + c3 * deg2D3 f

/-- Parametric rule in the `(-1, -1, -1)` degree ≤ 2 space. -/
def deg2ReflNegRule (c0 c1 c2 c3 : A → A → A → K) : ParamRule A K :=
  fun a b c ↦ deg2ReflNeg (c0 a b c) (c1 a b c) (c2 a b c) (c3 a b c)

/-- 4-face system putting `deg2ReflNeg (c0 f) (c1 f) (c2 f) (c3 f)` on lower face `f` and
opposite upper face `oppFace f`. -/
def deg2ReflNegSystem (c0 c1 c2 c3 : Fin 4 → K) : FaceSystem K where
  lower ℓ := deg2ReflNeg (c0 ℓ) (c1 ℓ) (c2 ℓ) (c3 ℓ)
  upper i := deg2ReflNeg (c0 (oppFace i)) (c1 (oppFace i)) (c2 (oppFace i)) (c3 (oppFace i))

theorem deg2ReflNeg_multiAffine (c0 c1 c2 c3 : K) : MultiAffine (deg2ReflNeg c0 c1 c2 c3) := by
  intro f i y
  fin_cases i <;> simp [deg2ReflNeg, deg2D0, deg2D1, deg2D2, deg2D3, update] <;> ring

theorem deg2ReflNegRule_multiAffine (c0 c1 c2 c3 : A → A → A → K) :
    ParamMultiAffine (deg2ReflNegRule c0 c1 c2 c3) :=
  fun _ _ _ ↦ deg2ReflNeg_multiAffine _ _ _ _

theorem deg2ReflNegSystem_multiAffine (c0 c1 c2 c3 : Fin 4 → K) :
    (deg2ReflNegSystem c0 c1 c2 c3).MultiAffine :=
  ⟨fun _ ↦ deg2ReflNeg_multiAffine _ _ _ _, fun _ ↦ deg2ReflNeg_multiAffine _ _ _ _⟩

/-- Every parametric rule in the `deg2ReflNeg` span is `ReflectionCovariant` with signs
`(-1, -1, -1)`. -/
theorem deg2ReflNeg_reflCovariant (c0 c1 c2 c3 : A → A → A → K) :
    ReflectionCovariant (deg2ReflNegRule c0 c1 c2 c3) ![-1, -1, -1] := by
  intro k a b c f
  fin_cases k <;>
    simp [deg2ReflNegRule, deg2ReflNeg, deg2D0, deg2D1, deg2D2, deg2D3, reflPerm,
      reflPerm1, reflPerm2, reflPerm3] <;> ring

theorem deg2ReflNeg_slope (c0 c1 c2 c3 : K) (f : Fin 8 → K) :
    slope (deg2ReflNeg c0 c1 c2 c3) f = -c0 + c1 * f 3 + c2 * f 2 + c3 * f 1 := by
  simp [slope, deg2ReflNeg, deg2D0, deg2D1, deg2D2, deg2D3, update]
  ring

private theorem deg2ReflNeg_face_zero (c0 c1 c2 c3 a b c d e f g : K) :
    deg2ReflNeg c0 c1 c2 c3 (update (face a b c d e f g) 7 0) =
      c0 * (a - b - c - d + e + f + g) +
      c1 * (b * c - a * e - f * g) +
      c2 * (b * d - a * f - e * g) +
      c3 * (c * d - e * f - a * g) := by
  simp [deg2ReflNeg, deg2D0, deg2D1, deg2D2, deg2D3, face, update]

private theorem deg2ReflNeg_slope_face (c0 c1 c2 c3 a b c d e f g : K) :
    slope (deg2ReflNeg c0 c1 c2 c3) (face a b c d e f g) =
      -c0 + c1 * d + c2 * c + c3 * b := by
  simp [deg2ReflNeg_slope, face]

private theorem deg2ReflNeg_solve_face (c0 c1 c2 c3 a b c d e f g : K) :
    solve (deg2ReflNeg c0 c1 c2 c3) (face a b c d e f g) =
      -(c0 * (a - b - c - d + e + f + g) +
        c1 * (b * c - a * e - f * g) +
        c2 * (b * d - a * f - e * g) +
        c3 * (c * d - e * f - a * g)) /
      (-c0 + c1 * d + c2 * c + c3 * b) := by
  rw [solve, deg2ReflNeg_slope_face, deg2ReflNeg_face_zero]

/-! ## The three 4-face pairing branches -/

/-- The three 1-parameter direction-pairing branches for normalized `(r₁, r₂, r₃)` on the 4-cube:
* Branch 1 (`{0,1}|{2,3}`): `r₁ = ![0, 0, u, u]`, `r₂ = ![u, u, u, u]`, `r₃ = ![u, u, 0, 0]`.
* Branch 2 (`{0,2}|{1,3}`): `r₁ = ![u, u, 0, u]`, `r₂ = ![0, u, u, 0]`, `r₃ = ![u, 0, u, u]`.
* Branch 3 (`{0,3}|{1,2}`): `r₁ = ![u, u, u, 0]`, `r₂ = ![u, 0, 0, u]`, `r₃ = ![0, u, u, u]`.
The linear sign-character solution `r₁ = r₂ = r₃ = 0` is the common origin `u = 0`. -/
def Deg2ReflNegPairing (r1 r2 r3 : Fin 4 → K) : Prop :=
  ∃ u : K,
    (r1 = ![0, 0, u, u] ∧ r2 = ![u, u, u, u] ∧ r3 = ![u, u, 0, 0]) ∨
    (r1 = ![u, u, 0, u] ∧ r2 = ![0, u, u, 0] ∧ r3 = ![u, 0, u, u]) ∨
    (r1 = ![u, u, u, 0] ∧ r2 = ![u, 0, 0, u] ∧ r3 = ![0, u, u, u])

/-- Helper: a linear form `C c + C u * X i + C u * X j` (`i ≠ j`) is nonzero if `c ≠ 0` or `u ≠ 0`. -/
private theorem linForm_ne_zero (c u : K) (i j : Fin 11) (hij : i ≠ j)
    (h : c ≠ 0 ∨ u ≠ 0) :
    (C c + C u * X i + C u * X j : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h0
  rcases h with hc | hu
  · have := congrArg (MvPolynomial.eval (0 : Fin 11 → K)) h0
    simp [hc] at this
  · have h1 := congrArg (MvPolynomial.eval (0 : Fin 11 → K)) h0
    have h2 := congrArg (MvPolynomial.eval (Pi.single i 1 : Fin 11 → K)) h0
    simp [hij.symm] at h1 h2
    exact hu (by linear_combination h2 - h1)

/-- Fast specialized solve formula for `deg2ReflNeg c 0 u u`. -/
private theorem solve_0uu (c u a b p d e f g : K) :
    solve (deg2ReflNeg c 0 u u) (face a b p d e f g) =
      -(c * (a - b - p - d + e + f + g) + u * ((b + p) * d - a * (f + g) - e * (f + g))) /
      (-c + u * (b + p)) := by
  rw [deg2ReflNeg_solve_face]
  congr 1 <;> ring

/-- Fast specialized solve formula for `deg2ReflNeg c u u 0`. -/
private theorem solve_uu0 (c u a b p d e f g : K) :
    solve (deg2ReflNeg c u u 0) (face a b p d e f g) =
      -(c * (a - b - p - d + e + f + g) + u * (b * (p + d) - a * (e + f) - g * (e + f))) /
      (-c + u * (p + d)) := by
  rw [deg2ReflNeg_solve_face]
  congr 1 <;> ring

/-- Fast specialized solve formula for `deg2ReflNeg c u 0 u`. -/
private theorem solve_u0u (c u a b p d e f g : K) :
    solve (deg2ReflNeg c u 0 u) (face a b p d e f g) =
      -(c * (a - b - p - d + e + f + g) + u * (p * (b + d) - a * (e + g) - f * (e + g))) /
      (-c + u * (b + d)) := by
  rw [deg2ReflNeg_solve_face]
  congr 1 <;> ring

/-- Sufficiency of Branch 1 (`{0,1}|{2,3}`) for both `c = 1` (any `u`) and `c = 0` (`u ≠ 0`). -/
private theorem deg2ReflNeg_branch1_genericAgreeS (c u : K) (hcu : c ≠ 0 ∨ u ≠ 0) :
    GenericAgreeS (deg2ReflNegSystem (fun _ ↦ c) ![0, 0, u, u] ![u, u, u, u] ![u, u, 0, 0]) := by
  let S := deg2ReflNegSystem (fun _ ↦ c) ![0, 0, u, u] ![u, u, u, u] ![u, u, 0, 0]
  let g : MvPolynomial (Fin 11) K :=
    (C (-c) + C u * X 1 + C u * X 2) * (C (-c) + C u * X 3 + C u * X 4) *
    (C (-c) + C u * X 6 + C u * X 7) * (C (-c) + C u * X 8 + C u * X 9) *
    (C (-c) + C u * X 6 + C u * X 8) * (C (-c) + C u * X 7 + C u * X 9)
  have hnc : -c ≠ 0 ∨ u ≠ 0 := hcu.imp_left neg_ne_zero.mpr
  refine ⟨g, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (linForm_ne_zero (-c) u 1 2 (by decide) hnc) (linForm_ne_zero (-c) u 3 4 (by decide) hnc))
    (linForm_ne_zero (-c) u 6 7 (by decide) hnc)) (linForm_ne_zero (-c) u 8 9 (by decide) hnc))
    (linForm_ne_zero (-c) u 6 8 (by decide) hnc)) (linForm_ne_zero (-c) u 7 9 (by decide) hnc),
    fun z hz ↦ ?_⟩
  simp only [g, map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨h12, h34⟩, h67⟩, h89⟩, h68⟩, h79⟩ := hz
  have d12 : -c + u * (z 1 + z 2) ≠ 0 := by convert h12 using 1; ring
  have d34 : -c + u * (z 3 + z 4) ≠ 0 := by convert h34 using 1; ring
  have d67 : -c + u * (z 6 + z 7) ≠ 0 := by convert h67 using 1; ring
  have d89 : -c + u * (z 8 + z 9) ≠ 0 := by convert h89 using 1; ring
  have d68 : -c + u * (z 6 + z 8) ≠ 0 := by convert h68 using 1; ring
  have d79 : -c + u * (z 7 + z 9) ≠ 0 := by convert h79 using 1; ring
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · fin_cases ℓ
    · show slope (deg2ReflNeg c 0 u u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d12 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c 0 u u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d12 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u u 0) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d34 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u u 0) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d34 using 1; simp [initialOfCoords]; ring
  · fin_cases i
    · show slope (deg2ReflNeg c u u 0) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d67 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u u 0) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d89 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c 0 u u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d68 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c 0 u u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d79 using 1; simp [initialOfCoords]; ring
  · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, deg2ReflNegSystem, oppFace, initialOfCoords, Matrix.cons_val,
      solve_0uu, solve_uu0]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [d12, d34, d67, d89]; ring
    · field_simp [d12, d34, d67, d68]; ring
    · field_simp [d12, d34, d67, d79]; ring

/-- Sufficiency of Branch 2 (`{0,2}|{1,3}`) for both `c = 1` (any `u`) and `c = 0` (`u ≠ 0`). -/
private theorem deg2ReflNeg_branch2_genericAgreeS (c u : K) (hcu : c ≠ 0 ∨ u ≠ 0) :
    GenericAgreeS (deg2ReflNegSystem (fun _ ↦ c) ![u, u, 0, u] ![0, u, u, 0] ![u, 0, u, u]) := by
  let S := deg2ReflNegSystem (fun _ ↦ c) ![u, u, 0, u] ![0, u, u, 0] ![u, 0, u, u]
  let g : MvPolynomial (Fin 11) K :=
    (C (-c) + C u * X 1 + C u * X 3) * (C (-c) + C u * X 2 + C u * X 4) *
    (C (-c) + C u * X 5 + C u * X 7) * (C (-c) + C u * X 5 + C u * X 8) *
    (C (-c) + C u * X 8 + C u * X 10) * (C (-c) + C u * X 7 + C u * X 10)
  have hnc : -c ≠ 0 ∨ u ≠ 0 := hcu.imp_left neg_ne_zero.mpr
  refine ⟨g, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (linForm_ne_zero (-c) u 1 3 (by decide) hnc) (linForm_ne_zero (-c) u 2 4 (by decide) hnc))
    (linForm_ne_zero (-c) u 5 7 (by decide) hnc)) (linForm_ne_zero (-c) u 5 8 (by decide) hnc))
    (linForm_ne_zero (-c) u 8 10 (by decide) hnc)) (linForm_ne_zero (-c) u 7 10 (by decide) hnc),
    fun z hz ↦ ?_⟩
  simp only [g, map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨h13, h24⟩, h57⟩, h58⟩, h810⟩, h710⟩ := hz
  have d13 : -c + u * (z 1 + z 3) ≠ 0 := by convert h13 using 1; ring
  have d24 : -c + u * (z 2 + z 4) ≠ 0 := by convert h24 using 1; ring
  have d57 : -c + u * (z 5 + z 7) ≠ 0 := by convert h57 using 1; ring
  have d58 : -c + u * (z 5 + z 8) ≠ 0 := by convert h58 using 1; ring
  have d810 : -c + u * (z 8 + z 10) ≠ 0 := by convert h810 using 1; ring
  have d710 : -c + u * (z 7 + z 10) ≠ 0 := by convert h710 using 1; ring
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · fin_cases ℓ
    · show slope (deg2ReflNeg c u 0 u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d13 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u u 0) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d24 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c 0 u u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d13 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u 0 u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d24 using 1; simp [initialOfCoords]; ring
  · fin_cases i
    · show slope (deg2ReflNeg c u 0 u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d57 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c 0 u u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d58 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u u 0) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d810 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u 0 u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d710 using 1; simp [initialOfCoords]; ring
  · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, deg2ReflNegSystem, oppFace, initialOfCoords, Matrix.cons_val,
      solve_0uu, solve_uu0, solve_u0u]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [d13, d24, d57, d58]; ring
    · field_simp [d13, d24, d57, d810]; ring
    · field_simp [d13, d24, d57, d710]; ring

/-- Sufficiency of Branch 3 (`{0,3}|{1,2}`) for both `c = 1` (any `u`) and `c = 0` (`u ≠ 0`). -/
private theorem deg2ReflNeg_branch3_genericAgreeS (c u : K) (hcu : c ≠ 0 ∨ u ≠ 0) :
    GenericAgreeS (deg2ReflNegSystem (fun _ ↦ c) ![u, u, u, 0] ![u, 0, 0, u] ![0, u, u, u]) := by
  let S := deg2ReflNegSystem (fun _ ↦ c) ![u, u, u, 0] ![u, 0, 0, u] ![0, u, u, u]
  let g : MvPolynomial (Fin 11) K :=
    (C (-c) + C u * X 2 + C u * X 3) * (C (-c) + C u * X 1 + C u * X 4) *
    (C (-c) + C u * X 5 + C u * X 6) * (C (-c) + C u * X 5 + C u * X 9) *
    (C (-c) + C u * X 6 + C u * X 10) * (C (-c) + C u * X 9 + C u * X 10)
  have hnc : -c ≠ 0 ∨ u ≠ 0 := hcu.imp_left neg_ne_zero.mpr
  refine ⟨g, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (linForm_ne_zero (-c) u 2 3 (by decide) hnc) (linForm_ne_zero (-c) u 1 4 (by decide) hnc))
    (linForm_ne_zero (-c) u 5 6 (by decide) hnc)) (linForm_ne_zero (-c) u 5 9 (by decide) hnc))
    (linForm_ne_zero (-c) u 6 10 (by decide) hnc)) (linForm_ne_zero (-c) u 9 10 (by decide) hnc),
    fun z hz ↦ ?_⟩
  simp only [g, map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨h23, h14⟩, h56⟩, h59⟩, h610⟩, h910⟩ := hz
  have d23 : -c + u * (z 2 + z 3) ≠ 0 := by convert h23 using 1; ring
  have d14 : -c + u * (z 1 + z 4) ≠ 0 := by convert h14 using 1; ring
  have d56 : -c + u * (z 5 + z 6) ≠ 0 := by convert h56 using 1; ring
  have d59 : -c + u * (z 5 + z 9) ≠ 0 := by convert h59 using 1; ring
  have d610 : -c + u * (z 6 + z 10) ≠ 0 := by convert h610 using 1; ring
  have d910 : -c + u * (z 9 + z 10) ≠ 0 := by convert h910 using 1; ring
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · fin_cases ℓ
    · show slope (deg2ReflNeg c u u 0) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d23 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u 0 u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d14 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u 0 u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d14 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c 0 u u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d23 using 1; simp [initialOfCoords]; ring
  · fin_cases i
    · show slope (deg2ReflNeg c 0 u u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d56 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u 0 u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d59 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u 0 u) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d610 using 1; simp [initialOfCoords]; ring
    · show slope (deg2ReflNeg c u u 0) (face _ _ _ _ _ _ _) ≠ 0
      rw [deg2ReflNeg_slope_face]; convert d910 using 1; simp [initialOfCoords]; ring
  · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, deg2ReflNegSystem, oppFace, initialOfCoords, Matrix.cons_val,
      solve_0uu, solve_uu0, solve_u0u]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [d23, d14, d56, d59]; ring
    · field_simp [d23, d14, d56, d610]; ring
    · field_simp [d23, d14, d56, d910]; ring

/-- **Pure quadratic 4-face positive existence**: with `c0 = 0` and any nonzero `u ≠ 0`, all three
pairing branches satisfy `GenericAgreeS` as 4-face systems. -/
theorem deg2ReflNegSystem_pureQuad_pairing_genericAgreeS {r1 r2 r3 : Fin 4 → K}
    (h : Deg2ReflNegPairing r1 r2 r3) (hnz : r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0) :
    GenericAgreeS (deg2ReflNegSystem (fun _ ↦ 0) r1 r2 r3) := by
  obtain ⟨u, hbr⟩ := h
  have hu : u ≠ 0 := by
    rintro rfl
    rcases hbr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp_all [Matrix.cons_eq_zero_iff]
  rcases hbr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact deg2ReflNeg_branch1_genericAgreeS 0 u (Or.inr hu)
  · exact deg2ReflNeg_branch2_genericAgreeS 0 u (Or.inr hu)
  · exact deg2ReflNeg_branch3_genericAgreeS 0 u (Or.inr hu)

/-! ## Complete 4-face classification when `c0 f ≠ 0` -/

/-- A univariate quadratic vanishing identically over an infinite field has all zero coefficients. -/
private theorem quad_vanish_coeffs [Infinite K] {p0 p1 p2 : K}
    (h : ∀ t : K, p0 + p1 * t + p2 * t ^ 2 = 0) : p0 = 0 ∧ p1 = 0 ∧ p2 = 0 := by
  classical
  have h0 : p0 = 0 := by simpa using h 0
  have h1 : p1 + p2 = 0 := by have := h 1; linear_combination this - h0
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨ht0, ht1⟩ := ht
  have hts : t * (p1 + p2 * t) = 0 := by have := h t; linear_combination this - h0
  have hlin : p1 + p2 * t = 0 := (mul_eq_zero.mp hts).resolve_left ht0
  have hp2 : p2 = 0 := by
    have : p2 * (t - 1) = 0 := by linear_combination hlin - h1
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr ht1)
  exact ⟨h0, by linear_combination h1 - hp2, hp2⟩

/-- A biquadratic polynomial `∑_{i ≤ 2, j ≤ 2} a_{ij} t^i s^j` vanishing for all `t, s : K`
over an infinite field has every coefficient zero. -/
private theorem biquad_vanish_coeffs [Infinite K] {a20 a11 a12 a21 a22 : K}
    (h : ∀ t s : K,
      (a11 * s + a12 * s ^ 2) * t + (a20 + a21 * s + a22 * s ^ 2) * t ^ 2 = 0) :
    a20 = 0 ∧ a11 = 0 ∧ a12 = 0 ∧ a21 = 0 ∧ a22 = 0 := by
  have ht : ∀ s : K, (a11 * s + a12 * s ^ 2 = 0) ∧ (a20 + a21 * s + a22 * s ^ 2 = 0) := by
    intro s
    have hq := quad_vanish_coeffs (p0 := 0) (p1 := a11 * s + a12 * s ^ 2)
      (p2 := a20 + a21 * s + a22 * s ^ 2) (fun t ↦ by simpa using h t s)
    exact ⟨hq.2.1, hq.2.2⟩
  have hs1 := quad_vanish_coeffs (p0 := 0) (p1 := a11) (p2 := a12) (fun s ↦ by
    simpa using (ht s).1)
  have hs2 := quad_vanish_coeffs (p0 := a20) (p1 := a21) (p2 := a22) (fun s ↦ (ht s).2)
  exact ⟨hs2.1, hs1.2.1, hs1.2.2, hs2.2.1, hs2.2.2⟩

/-- Evaluating `crossPolyS` of a normalized `deg2ReflNegSystem` (`c0 = 1`) at any datum with
`x₁ = x₂ = x₃ = x₄ = 0` directly evaluates the cleared upper cross polynomial (all four lower
slopes are `-1 ≠ 0`). -/
private theorem deg2ReflNeg_cross_eval_zero_w1 [Infinite K] {r1 r2 r3 : Fin 4 → K}
    (h : GenericAgreeS (deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3))
    (z : Fin 11 → K) (hz1 : z 1 = 0) (hz2 : z 2 = 0) (hz3 : z 3 = 0) (hz4 : z 4 = 0) :
    let S := deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3
    let v := initialOfCoords z
    let B := fun i ↦ S.upper i (update (v.upperFaceS S i) 7 0)
    let A := fun i ↦ slope (S.upper i) (v.upperFaceS S i)
    B 0 * A 1 - B 1 * A 0 = 0 ∧ B 0 * A 2 - B 2 * A 0 = 0 ∧ B 0 * A 3 - B 3 * A 0 = 0 := by
  let S := deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3
  have hS := deg2ReflNegSystem_multiAffine (fun _ ↦ (1 : K)) r1 r2 r3
  obtain ⟨-, hc1, hc2, hc3⟩ := (genericAgreeS_iff hS).mp h
  have hreg : ∀ ℓ : Fin 4, slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) = -1 := by
    intro ℓ
    fin_cases ℓ <;>
      simp [S, deg2ReflNegSystem, deg2ReflNeg_slope, Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords,
        hz1, hz2, hz3, hz4]
  have hregne : ∀ ℓ : Fin 4, slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := by
    intro ℓ; rw [hreg ℓ]; exact neg_ne_zero.mpr one_ne_zero
  have evalC : ∀ j : Fin 4, crossPolyS S 0 j = 0 →
      S.upper 0 (update ((initialOfCoords z).upperFaceS S 0) 7 0) *
        slope (S.upper j) ((initialOfCoords z).upperFaceS S j) -
      S.upper j (update ((initialOfCoords z).upperFaceS S j) 7 0) *
        slope (S.upper 0) ((initialOfCoords z).upperFaceS S 0) = 0 := by
    intro j hcj
    have hev := congrArg (MvPolynomial.eval z) hcj
    rw [crossPolyS, map_sub, map_mul, map_mul, map_zero,
      eval_upperBS hS z 0 (fun k ↦ hregne _), eval_upperBS hS z j (fun k ↦ hregne _),
      eval_upperAS hS z 0 (fun k ↦ hregne _), eval_upperAS hS z j (fun k ↦ hregne _)] at hev
    have hp : ∀ i : Fin 4,
        (∏ k : Fin 3, slope (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k))) = -1 := by
      intro i
      simp only [hreg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hp 0, hp j] at hev
    linear_combination hev
  exact ⟨evalC 1 hc1, evalC 2 hc2, evalC 3 hc3⟩

/-- Fast formula for `solve (deg2ReflNeg 1 r1 r2 r3)` when `x₁ = x₂ = x₃ = 0`: no denominator! -/
private theorem solve_one_zero_w1 (r1 r2 r3 a e f g : K) :
    solve (deg2ReflNeg 1 r1 r2 r3) (face a 0 0 0 e f g) =
      a + e + f + g - r1 * (a * e + f * g) - r2 * (a * f + e * g) - r3 * (e * f + a * g) := by
  rw [deg2ReflNeg_solve_face]
  have hden : (-1 + r1 * 0 + r2 * 0 + r3 * 0 : K) = -1 := by ring
  rw [hden, div_neg, div_one]
  ring

/-- Normalized necessity: over an infinite field with `2 ≠ 0`, `GenericAgreeS` for
`deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3` forces `Deg2ReflNegPairing r1 r2 r3`. -/
private theorem deg2ReflNegSystem_one_necessity [Infinite K] (h2 : (2 : K) ≠ 0)
    {r1 r2 r3 : Fin 4 → K}
    (h : GenericAgreeS (deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3)) :
    Deg2ReflNegPairing r1 r2 r3 := by
  -- Probe 1: z = ![t, 0, 0, 0, 0, s, 0, 0, 0, 0, 0] (x = t, x₁₂ = s)
  have hp12 : ∀ t s : K,
      let S := deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3
      let v := initialOfCoords ![t, 0, 0, 0, 0, s, 0, 0, 0, 0, 0]
      let B := fun i ↦ S.upper i (update (v.upperFaceS S i) 7 0)
      let A := fun i ↦ slope (S.upper i) (v.upperFaceS S i)
      B 0 * A 1 - B 1 * A 0 = 0 ∧ B 0 * A 2 - B 2 * A 0 = 0 ∧ B 0 * A 3 - B 3 * A 0 = 0 :=
    fun t s ↦ deg2ReflNeg_cross_eval_zero_w1 h _ rfl rfl rfl rfl
  -- Probe 2: z = ![t, 0, 0, 0, 0, 0, s, 0, 0, 0, 0] (x = t, x₁₃ = s)
  have hp13 : ∀ t s : K,
      let S := deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3
      let v := initialOfCoords ![t, 0, 0, 0, 0, 0, s, 0, 0, 0, 0]
      let B := fun i ↦ S.upper i (update (v.upperFaceS S i) 7 0)
      let A := fun i ↦ slope (S.upper i) (v.upperFaceS S i)
      B 0 * A 1 - B 1 * A 0 = 0 ∧ B 0 * A 2 - B 2 * A 0 = 0 ∧ B 0 * A 3 - B 3 * A 0 = 0 :=
    fun t s ↦ deg2ReflNeg_cross_eval_zero_w1 h _ rfl rfl rfl rfl
  -- Probe 3: z = ![t, 0, 0, 0, 0, 0, 0, s, 0, 0, 0] (x = t, x₁₄ = s)
  have hp14 : ∀ t s : K,
      let S := deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3
      let v := initialOfCoords ![t, 0, 0, 0, 0, 0, 0, s, 0, 0, 0]
      let B := fun i ↦ S.upper i (update (v.upperFaceS S i) 7 0)
      let A := fun i ↦ slope (S.upper i) (v.upperFaceS S i)
      B 0 * A 1 - B 1 * A 0 = 0 ∧ B 0 * A 2 - B 2 * A 0 = 0 ∧ B 0 * A 3 - B 3 * A 0 = 0 :=
    fun t s ↦ deg2ReflNeg_cross_eval_zero_w1 h _ rfl rfl rfl rfl
  simp only [deg2ReflNegSystem, oppFace, deg2ReflNeg_face_zero, deg2ReflNeg_slope_face,
    solve_one_zero_w1, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    initialOfCoords, Matrix.cons_val] at hp12 hp13 hp14
  -- Extract biquadratic coefficients from the 7 needed cross-polynomial evaluations
  have q12_1 := biquad_vanish_coeffs (K := K)
    (a20 := -r1 2 + r1 3 - r2 2 + r2 3 - r3 2 + r3 3)
    (a11 := -r1 2 + r1 3 - r2 2 + r2 3 + r3 2 - r3 3)
    (a12 := r1 2 * r3 3 - r1 3 * r3 2 + r2 2 * r3 3 - r2 3 * r3 2)
    (a21 := r1 0 * r2 2 - r1 0 * r2 3 + r1 0 * r3 2 - r1 0 * r3 3 + r1 1 * r1 2 - r1 1 * r1 3 +
            r1 1 * r3 2 - r1 1 * r3 3 + r1 2 * r3 3 - r1 3 * r3 2 + r2 2 * r3 3 - r2 3 * r3 2)
    (a22 := -r1 0 * r1 1 * r3 2 + r1 0 * r1 1 * r3 3 - r1 0 * r2 2 * r3 3 + r1 0 * r2 3 * r3 2 -
            r1 1 * r1 2 * r3 3 + r1 1 * r1 3 * r3 2)
    (fun t s ↦ by linear_combination (hp12 t s).1)
  have q12_2 := biquad_vanish_coeffs (K := K)
    (a20 := -r1 1 + r1 3 - r2 1 + r2 3 - r3 1 + r3 3)
    (a11 := r1 1 + r1 3 - r2 1 + r2 3 - r3 1 - r3 3)
    (a12 := -r1 1 * r3 3 + r2 1 * r3 3 + r3 1 * r3 3)
    (a21 := r1 0 * r2 1 - r1 0 * r2 3 + r1 0 * r3 1 - r1 0 * r3 3 - r1 1 * r1 3 +
            r2 1 * r3 3 + r3 1 * r3 3)
    (a22 := r1 0 * r1 1 * r3 3 - r1 0 * r2 1 * r3 3 - r1 0 * r3 1 * r3 3)
    (fun t s ↦ by linear_combination (hp12 t s).2.1)
  have q12_3 := biquad_vanish_coeffs (K := K)
    (a20 := -r1 0 + r1 3 - r2 0 + r2 3 - r3 0 + r3 3)
    (a11 := r1 0 + r1 3 - r2 0 + r2 3 - r3 0 - r3 3)
    (a12 := -r1 0 * r3 3 + r2 0 * r3 3 + r3 0 * r3 3)
    (a21 := -r1 0 * r2 3 - r1 1 * r1 3 + r1 1 * r2 0 + r1 1 * r3 0 - r1 1 * r3 3 +
            r2 0 * r3 3 + r3 0 * r3 3)
    (a22 := r1 0 * r1 1 * r3 3 - r1 1 * r2 0 * r3 3 - r1 1 * r3 0 * r3 3)
    (fun t s ↦ by linear_combination (hp12 t s).2.2)
  have q13_1 := biquad_vanish_coeffs (K := K)
    (a20 := -r1 2 + r1 3 - r2 2 + r2 3 - r3 2 + r3 3)
    (a11 := r1 2 + r1 3 - r2 2 - r2 3 - r3 2 + r3 3)
    (a12 := -r1 2 * r2 3 + r2 2 * r2 3 + r2 3 * r3 2)
    (a21 := -r1 2 * r1 3 + r2 0 * r2 2 - r2 0 * r2 3 + r2 0 * r3 2 - r2 0 * r3 3 +
            r2 2 * r2 3 + r2 3 * r3 2)
    (a22 := r1 2 * r2 0 * r2 3 - r2 0 * r2 2 * r2 3 - r2 0 * r2 3 * r3 2)
    (fun t s ↦ by linear_combination (hp13 t s).1)
  have q13_2 := biquad_vanish_coeffs (K := K)
    (a20 := -r1 1 + r1 3 - r2 1 + r2 3 - r3 1 + r3 3)
    (a11 := -r1 1 + r1 3 - r2 1 - r2 3 + r3 1 + r3 3)
    (a12 := r1 1 * r2 3 - r1 3 * r3 1 + r2 1 * r2 3 - r3 1 * r3 3)
    (a21 := r1 1 * r1 2 + r1 1 * r2 3 - r1 2 * r1 3 - r1 2 * r2 3 + r1 2 * r3 1 - r1 3 * r3 1 +
            r2 0 * r2 1 - r2 0 * r2 3 + r2 0 * r3 1 - r2 0 * r3 3 + r2 1 * r2 3 - r3 1 * r3 3)
    (a22 := -r1 1 * r1 2 * r2 3 + r1 2 * r1 3 * r3 1 + r1 2 * r2 0 * r2 3 - r1 2 * r2 0 * r3 1 -
            r2 0 * r2 1 * r2 3 + r2 0 * r3 1 * r3 3)
    (fun t s ↦ by linear_combination (hp13 t s).2.1)
  have q13_3 := biquad_vanish_coeffs (K := K)
    (a20 := -r1 0 + r1 3 - r2 0 + r2 3 - r3 0 + r3 3)
    (a11 := -r1 0 + r1 3 + r2 0 - r2 3 - r3 0 + r3 3)
    (a12 := r1 0 * r2 3 - r2 0 * r2 3 + r2 3 * r3 0)
    (a21 := r1 0 * r1 2 + r1 0 * r2 3 - r1 2 * r1 3 - r1 2 * r2 3 + r1 2 * r3 0 -
            r2 0 * r3 3 + r2 3 * r3 0)
    (a22 := -r1 0 * r1 2 * r2 3 + r1 2 * r2 0 * r2 3 - r1 2 * r2 3 * r3 0)
    (fun t s ↦ by linear_combination (hp13 t s).2.2)
  have q14_1 := biquad_vanish_coeffs (K := K)
    (a20 := -r1 2 + r1 3 - r2 2 + r2 3 - r3 2 + r3 3)
    (a11 := -r1 2 - r1 3 + r2 2 + r2 3 - r3 2 + r3 3)
    (a12 := r1 2 * r1 3 - r1 3 * r2 2 + r1 3 * r3 2)
    (a21 := r1 2 * r1 3 + r1 2 * r2 1 - r1 3 * r2 1 + r1 3 * r3 2 + r2 1 * r3 2 - r2 1 * r3 3 -
            r2 2 * r2 3)
    (a22 := -r1 2 * r1 3 * r2 1 + r1 3 * r2 1 * r2 2 - r1 3 * r2 1 * r3 2)
    (fun t s ↦ by linear_combination (hp14 t s).1)
  -- Step 1: Solve the rank-9 linear system (dividing only by 2) in terms of u := r3 0, v := r3 1, w := r3 3
  set u := r3 0
  set v := r3 1
  set w := r3 3
  have div2 : ∀ x y : K, 2 * (x - y) = 0 → x = y := fun x y hxy ↦
    sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left h2)
  have e_r32 : r3 2 = w := div2 _ _ (by linear_combination -q12_1.1 + q12_1.2.1)
  have e_r10 : r1 0 = w := div2 _ _ (by linear_combination -q12_3.1 + q12_3.2.1)
  have e_r11 : r1 1 = w := div2 _ _ (by linear_combination -q12_2.1 + q12_2.2.1)
  have e_r12 : r1 2 = v := div2 _ _ (by linear_combination -q12_1.1 + q12_2.1 + q13_1.2.1 - q13_2.2.1)
  have e_r13 : r1 3 = u := div2 _ _ (by linear_combination q12_3.2.1 + q13_3.2.1)
  have e_r20 : r2 0 = v := div2 _ _ (by linear_combination q12_2.1 - q12_3.1 - q13_2.2.1 + q13_3.2.1)
  have e_r21 : r2 1 = u := div2 _ _ (by linear_combination -q12_2.2.1 + q12_3.2.1 - q13_2.2.1 + q13_3.2.1)
  have e_r22 : r2 2 = u := div2 _ _ (by linear_combination -q12_1.2.1 + q12_3.2.1 - q13_1.2.1 + q13_3.2.1)
  have e_r23 : r2 3 = v := div2 _ _ (by linear_combination q12_2.1 - q13_2.2.1)
  -- Step 2: The three quadratic t*s^2 equations force one of u, v, w to be zero and the other two equal
  have hqw : w * (u + v - w) = 0 := by
    have := q12_2.2.2.1
    rw [e_r11, e_r21] at this
    linear_combination this
  have hqv : v * (u - v + w) = 0 := by
    have := q13_1.2.2.1
    rw [e_r12, e_r22, e_r23, e_r32] at this
    linear_combination this
  have hqu : u * (-u + v + w) = 0 := by
    have := q14_1.2.2.1
    rw [e_r12, e_r13, e_r22, e_r32] at this
    linear_combination this
  have hr1 : r1 = ![w, w, v, u] := by ext i; fin_cases i <;> simp [e_r10, e_r11, e_r12, e_r13]
  have hr2 : r2 = ![v, u, u, v] := by ext i; fin_cases i <;> simp [e_r20, e_r21, e_r22, e_r23]
  have hr3 : r3 = ![u, v, w, w] := by ext i; fin_cases i <;> simp [u, v, w, e_r32]
  by_cases hw : w = 0
  · simp only [hw] at hr1 hr3 hqu hqv
    have huv : u = v := by
      rcases mul_eq_zero.mp hqu with hu | h
      · simp only [hu] at hqv
        rcases mul_eq_zero.mp hqv with hv | h'
        · rw [hu, hv]
        · linear_combination hu + h'
      · linear_combination -h
    simp only [huv] at hr1 hr2 hr3
    exact ⟨v, Or.inl ⟨hr1, hr2, hr3⟩⟩
  · have h1 : u + v - w = 0 := (mul_eq_zero.mp hqw).resolve_left hw
    by_cases hv : v = 0
    · have huw : w = u := by linear_combination -h1 + hv
      simp only [hv, huw] at hr1 hr2 hr3
      exact ⟨u, Or.inr (Or.inl ⟨hr1, hr2, hr3⟩)⟩
    · have h2' : u - v + w = 0 := (mul_eq_zero.mp hqv).resolve_left hv
      have hu : u = 0 := by
        have : 2 * u = 0 := by linear_combination h1 + h2'
        exact (mul_eq_zero.mp this).resolve_left h2
      have hvw : w = v := by linear_combination -h1 + hu
      simp only [hu, hvw] at hr1 hr2 hr3
      exact ⟨v, Or.inr (Or.inr ⟨hr1, hr2, hr3⟩)⟩

/-- **Complete 4-face classification of `deg2ReflNegSystem` when `∀ f, c0 f ≠ 0`** (over any
infinite field `K` with `2 ≠ 0`): `GenericAgreeS` holds iff the normalized quadratic coefficients
`(c1 f / c0 f, c2 f / c0 f, c3 f / c0 f)` lie in one of the three 1-parameter direction-pairing
branches `Deg2ReflNegPairing` (intersecting at the linear sign character `c1 = c2 = c3 = 0`). -/
theorem deg2ReflNegSystem_genericAgreeS_iff [Infinite K] (h2 : (2 : K) ≠ 0)
    {c0 c1 c2 c3 : Fin 4 → K} (hc0 : ∀ f : Fin 4, c0 f ≠ 0) :
    GenericAgreeS (deg2ReflNegSystem c0 c1 c2 c3) ↔
      Deg2ReflNegPairing (fun f ↦ c1 f / c0 f) (fun f ↦ c2 f / c0 f) (fun f ↦ c3 f / c0 f) := by
  let r1 : Fin 4 → K := fun f ↦ c1 f / c0 f
  let r2 : Fin 4 → K := fun f ↦ c2 f / c0 f
  let r3 : Fin 4 → K := fun f ↦ c3 f / c0 f
  have hscale : deg2ReflNegSystem c0 c1 c2 c3 =
      ⟨fun ℓ f ↦ c0 ℓ * (deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3).lower ℓ f,
       fun i f ↦ c0 (oppFace i) * (deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3).upper i f⟩ := by
    unfold deg2ReflNegSystem
    congr 1
    · funext ℓ f
      simp only [deg2ReflNeg, r1, r2, r3]
      have hne := hc0 ℓ; field_simp
    · funext i f
      simp only [deg2ReflNeg, r1, r2, r3]
      have hne := hc0 (oppFace i); field_simp
  rw [hscale, faceSystem_scale_genericAgreeS hc0 (fun i ↦ hc0 (oppFace i))]
  change GenericAgreeS (deg2ReflNegSystem (fun _ ↦ 1) r1 r2 r3) ↔ Deg2ReflNegPairing r1 r2 r3
  constructor
  · exact deg2ReflNegSystem_one_necessity h2
  · rintro ⟨u, ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩⟩
    · rw [h1, h2', h3]; exact deg2ReflNeg_branch1_genericAgreeS 1 u (Or.inl one_ne_zero)
    · rw [h1, h2', h3]; exact deg2ReflNeg_branch2_genericAgreeS 1 u (Or.inl one_ne_zero)
    · rw [h1, h2', h3]; exact deg2ReflNeg_branch3_genericAgreeS 1 u (Or.inl one_ne_zero)

/-! ## Parametric collapse to the linear sign character `d₀` -/

/-- Express `paramSystem (deg2ReflNegRule c0 c1 c2 c3) α` as a `deg2ReflNegSystem`. -/
private theorem paramSystem_deg2ReflNegRule (c0 c1 c2 c3 : A → A → A → K) (α : Fin 4 → A) :
    paramSystem (deg2ReflNegRule c0 c1 c2 c3) α =
      deg2ReflNegSystem
        (fun ℓ ↦ c0 (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2)))
        (fun ℓ ↦ c1 (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2)))
        (fun ℓ ↦ c2 (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2)))
        (fun ℓ ↦ c3 (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2))) := by
  unfold paramSystem deg2ReflNegSystem deg2ReflNegRule
  congr 1
  funext i
  simp only [upperTriple_eq_lowerTriple_opp]

/-- **Parametric collapse of `deg2ReflNegRule` (`c0 ≠ 0`)**: over any infinite field `K` with
`2 ≠ 0`, a parametric rule `deg2ReflNegRule c0 c1 c2 c3` (with `∀ a b c, c0 a b c ≠ 0`) satisfies
`ParamGenericAgree` **iff** all quadratic coefficients vanish (`c1 = c2 = c3 = 0`). -/
theorem deg2ReflNegRule_paramGenericAgree_iff [Infinite K] (h2 : (2 : K) ≠ 0)
    {c0 c1 c2 c3 : A → A → A → K} (hc0 : ∀ a b c : A, c0 a b c ≠ 0) :
    ParamGenericAgree (deg2ReflNegRule c0 c1 c2 c3) ↔
      ∀ a b c : A, c1 a b c = 0 ∧ c2 a b c = 0 ∧ c3 a b c = 0 := by
  constructor
  · intro h a b c
    have h1 := h ![a, b, c, c]
    rw [paramSystem_deg2ReflNegRule,
      deg2ReflNegSystem_genericAgreeS_iff h2 (fun ℓ ↦ hc0 _ _ _)] at h1
    have h2' := h ![a, b, b, c]
    rw [paramSystem_deg2ReflNegRule,
      deg2ReflNegSystem_genericAgreeS_iff h2 (fun ℓ ↦ hc0 _ _ _)] at h2'
    have hne := hc0 a b c
    have heq23 : c2 a b c / c0 a b c = c3 a b c / c0 a b c := by
      obtain ⟨u, ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩⟩ := h1
      · have e0 : c2 a b c / c0 a b c = u := by simpa [lowerTriple] using congrFun p2 0
        have e1 : c3 a b c / c0 a b c = u := by simpa [lowerTriple] using congrFun p3 0
        rw [e0, e1]
      · have f0 : c2 a b c / c0 a b c = 0 := by simpa [lowerTriple] using congrFun p2 0
        have f1 : c2 a b c / c0 a b c = u := by simpa [lowerTriple] using congrFun p2 1
        have g0 : c3 a b c / c0 a b c = u := by simpa [lowerTriple] using congrFun p3 0
        rw [f0, g0, ← f1, f0]
      · have f1 : c2 a b c / c0 a b c = 0 := by simpa [lowerTriple] using congrFun p2 1
        have g0 : c3 a b c / c0 a b c = 0 := by simpa [lowerTriple] using congrFun p3 0
        rw [f1, g0]
    have heq13 : c1 a b c / c0 a b c = c3 a b c / c0 a b c := by
      obtain ⟨u, ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩⟩ := h2'
      · have f1 : c1 a b c / c0 a b c = 0 := by simpa [lowerTriple] using congrFun p1 1
        have f2 : c1 a b c / c0 a b c = u := by simpa [lowerTriple] using congrFun p1 2
        have g1 : c3 a b c / c0 a b c = u := by simpa [lowerTriple] using congrFun p3 1
        rw [f1, g1, ← f2, f1]
      · have f2 : c1 a b c / c0 a b c = 0 := by simpa [lowerTriple] using congrFun p1 2
        have g1 : c3 a b c / c0 a b c = 0 := by simpa [lowerTriple] using congrFun p3 1
        rw [f2, g1]
      · have f1 : c1 a b c / c0 a b c = u := by simpa [lowerTriple] using congrFun p1 1
        have g1 : c3 a b c / c0 a b c = u := by simpa [lowerTriple] using congrFun p3 1
        rw [f1, g1]
    have hzero : c1 a b c / c0 a b c = 0 := by
      obtain ⟨u, ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩⟩ := h1
      · simpa [lowerTriple] using congrFun p1 0
      · have f0 : c2 a b c / c0 a b c = 0 := by simpa [lowerTriple] using congrFun p2 0
        rw [heq13, ← heq23, f0]
      · have g0 : c3 a b c / c0 a b c = 0 := by simpa [lowerTriple] using congrFun p3 0
        rw [heq13, g0]
    have h3z : c3 a b c / c0 a b c = 0 := by rw [← heq13, hzero]
    have h2z : c2 a b c / c0 a b c = 0 := by rw [heq23, h3z]
    exact ⟨(div_eq_zero_iff.mp hzero).resolve_right hne,
      (div_eq_zero_iff.mp h2z).resolve_right hne,
      (div_eq_zero_iff.mp h3z).resolve_right hne⟩
  · intro hz α
    rw [paramSystem_deg2ReflNegRule,
      deg2ReflNegSystem_genericAgreeS_iff h2 (fun ℓ ↦ hc0 _ _ _)]
    refine ⟨0, Or.inl ⟨?_, ?_, ?_⟩⟩
    · ext ℓ; fin_cases ℓ <;> simp [(hz _ _ _).1]
    · ext ℓ; fin_cases ℓ <;> simp [(hz _ _ _).2.1]
    · ext ℓ; fin_cases ℓ <;> simp [(hz _ _ _).2.2]

/-- **5-point combinatorial collapse on distinct parameters**: even if `ParamGenericAgreeOn` is
assumed ONLY on injective 4-tuples `α : Fin 4 → A` (with `[Infinite A]`), every triple of
distinct parameters `(a, b, c)` must have `c1 a b c = c2 a b c = c3 a b c = 0`. -/
theorem deg2ReflNegRule_paramGenericAgreeOn_distinct [Infinite A] [Infinite K] (h2 : (2 : K) ≠ 0)
    {c0 c1 c2 c3 : A → A → A → K} (hc0 : ∀ a b c : A, c0 a b c ≠ 0)
    (h : ParamGenericAgreeOn (fun α : Fin 4 → A ↦ Function.Injective α)
      (deg2ReflNegRule c0 c1 c2 c3))
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c1 a b c = 0 ∧ c2 a b c = 0 ∧ c3 a b c = 0 := by
  classical
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset ({a, b, c} : Finset A)
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset ({a, b, c, d} : Finset A)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd he
  obtain ⟨hda, hdb, hdc⟩ := hd
  obtain ⟨hea, heb, hec, hed⟩ := he
  let r1 : A → A → A → K := fun x y z ↦ c1 x y z / c0 x y z
  let r2 : A → A → A → K := fun x y z ↦ c2 x y z / c0 x y z
  let r3 : A → A → A → K := fun x y z ↦ c3 x y z / c0 x y z
  have pair_of : ∀ (x y z w : A),
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      Deg2ReflNegPairing
        (fun ℓ ↦ r1 (![x, y, z, w] (lowerTriple ℓ 0)) (![x, y, z, w] (lowerTriple ℓ 1))
          (![x, y, z, w] (lowerTriple ℓ 2)))
        (fun ℓ ↦ r2 (![x, y, z, w] (lowerTriple ℓ 0)) (![x, y, z, w] (lowerTriple ℓ 1))
          (![x, y, z, w] (lowerTriple ℓ 2)))
        (fun ℓ ↦ r3 (![x, y, z, w] (lowerTriple ℓ 0)) (![x, y, z, w] (lowerTriple ℓ 1))
          (![x, y, z, w] (lowerTriple ℓ 2))) := by
    intro x y z w hxy hxz hxw hyz hyw hzw
    have hinj : Function.Injective ![x, y, z, w] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hS := h ![x, y, z, w] hinj
    rw [paramSystem_deg2ReflNegRule,
      deg2ReflNegSystem_genericAgreeS_iff h2 (fun ℓ ↦ hc0 _ _ _)] at hS
    exact hS
  have habcd := pair_of a b c d hab hac (Ne.symm hda) hbc (Ne.symm hdb) (Ne.symm hdc)
  have habce := pair_of a b c e hab hac (Ne.symm hea) hbc (Ne.symm heb) (Ne.symm hec)
  have habde := pair_of a b d e hab (Ne.symm hda) (Ne.symm hea) (Ne.symm hdb) (Ne.symm heb) (Ne.symm hed)
  have hbcde := pair_of b c d e hbc (Ne.symm hdb) (Ne.symm heb) (Ne.symm hdc) (Ne.symm hec) (Ne.symm hed)
  have hzero : r1 a b c = 0 ∧ r2 a b c = 0 ∧ r3 a b c = 0 := by
    obtain ⟨u, ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩⟩ := habcd
    · have fa1 : r1 a b c = 0 := by simpa [lowerTriple] using congrFun p1 0
      have fa2 : r2 a b c = u := by simpa [lowerTriple] using congrFun p2 0
      have fa3 : r3 a b c = u := by simpa [lowerTriple] using congrFun p3 0
      have fd1 : r1 b c d = u := by simpa [lowerTriple] using congrFun p1 3
      have fd2 : r2 b c d = u := by simpa [lowerTriple] using congrFun p2 3
      by_cases hu : u = 0
      · subst hu; exact ⟨fa1, fa2, fa3⟩
      · exfalso
        have hbce : r2 b c e = u := by
          obtain ⟨u', ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩⟩ := habce
          · have : u = u' := by rw [← fa2]; simpa [lowerTriple] using congrFun q2 0
            subst this
            simpa [lowerTriple] using congrFun q2 3
          · exfalso; apply hu; rw [← fa2]; simpa [lowerTriple] using congrFun q2 0
          · exfalso; apply hu; rw [← fa3]; simpa [lowerTriple] using congrFun q3 0
        obtain ⟨u'', ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩⟩ := hbcde
        · apply hu; rw [← fd1]; simpa [lowerTriple] using congrFun q1 0
        · apply hu; rw [← fd2]; simpa [lowerTriple] using congrFun q2 0
        · apply hu; rw [← hbce]; simpa [lowerTriple] using congrFun q2 1
    · have fa1 : r1 a b c = u := by simpa [lowerTriple] using congrFun p1 0
      have fa2 : r2 a b c = 0 := by simpa [lowerTriple] using congrFun p2 0
      have fa3 : r3 a b c = u := by simpa [lowerTriple] using congrFun p3 0
      have fd1 : r1 b c d = u := by simpa [lowerTriple] using congrFun p1 3
      have fd3 : r3 b c d = u := by simpa [lowerTriple] using congrFun p3 3
      by_cases hu : u = 0
      · subst hu; exact ⟨fa1, fa2, fa3⟩
      · exfalso
        have hbce : r3 b c e = u := by
          obtain ⟨u', ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩⟩ := habce
          · exfalso; apply hu; rw [← fa1]; simpa [lowerTriple] using congrFun q1 0
          · have : u = u' := by rw [← fa1]; simpa [lowerTriple] using congrFun q1 0
            subst this
            simpa [lowerTriple] using congrFun q3 3
          · exfalso; apply hu; rw [← fa3]; simpa [lowerTriple] using congrFun q3 0
        obtain ⟨u'', ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩⟩ := hbcde
        · apply hu; rw [← fd1]; simpa [lowerTriple] using congrFun q1 0
        · apply hu; rw [← hbce]; simpa [lowerTriple] using congrFun q3 1
        · apply hu; rw [← fd3]; simpa [lowerTriple] using congrFun q3 0
    · have fa1 : r1 a b c = u := by simpa [lowerTriple] using congrFun p1 0
      have fa2 : r2 a b c = u := by simpa [lowerTriple] using congrFun p2 0
      have fa3 : r3 a b c = 0 := by simpa [lowerTriple] using congrFun p3 0
      have fb1 : r1 a b d = u := by simpa [lowerTriple] using congrFun p1 1
      have fb3 : r3 a b d = u := by simpa [lowerTriple] using congrFun p3 1
      have fd2 : r2 b c d = u := by simpa [lowerTriple] using congrFun p2 3
      have fd3 : r3 b c d = u := by simpa [lowerTriple] using congrFun p3 3
      by_cases hu : u = 0
      · subst hu; exact ⟨fa1, fa2, fa3⟩
      · exfalso
        have hbde : r3 b d e = u := by
          obtain ⟨u', ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩⟩ := habde
          · exfalso; apply hu; rw [← fb1]; simpa [lowerTriple] using congrFun q1 0
          · have : u = u' := by rw [← fb1]; simpa [lowerTriple] using congrFun q1 0
            subst this
            simpa [lowerTriple] using congrFun q3 3
          · exfalso; apply hu; rw [← fb3]; simpa [lowerTriple] using congrFun q3 0
        obtain ⟨u'', ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩⟩ := hbcde
        · apply hu; rw [← hbde]; simpa [lowerTriple] using congrFun q3 2
        · apply hu; rw [← fd2]; simpa [lowerTriple] using congrFun q2 0
        · apply hu; rw [← fd3]; simpa [lowerTriple] using congrFun q3 0
  have hne := hc0 a b c
  exact ⟨(div_eq_zero_iff.mp hzero.1).resolve_right hne,
    (div_eq_zero_iff.mp hzero.2.1).resolve_right hne,
    (div_eq_zero_iff.mp hzero.2.2).resolve_right hne⟩

/-! ## Pure quadratic `(-1, -1, -1)` impossibility (constant & parametric) -/

/-- Over an infinite field, a quadratic with nonzero leading coefficient is nonzero at some point
outside any given finite set `S`. -/
private theorem exists_quad_ne_zero [Infinite K] (S : Finset K) {a b c : K} (ha : a ≠ 0) :
    ∃ t : K, t ∉ S ∧ a * t ^ 2 + b * t + c ≠ 0 := by
  classical
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset S
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ S)
  obtain ⟨t₃, ht₃⟩ := Infinite.exists_notMem_finset (insert t₂ (insert t₁ S))
  simp only [Finset.mem_insert, not_or] at ht₂ ht₃
  by_contra hall
  push Not at hall
  have h1 := hall t₁ ht₁
  have h2 := hall t₂ ht₂.2
  have h3 := hall t₃ ht₃.2.2
  have h12 : a * (t₁ + t₂) + b = 0 := by
    have : (a * (t₁ + t₂) + b) * (t₁ - t₂) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm ht₂.1))
  have h13 : a * (t₁ + t₃) + b = 0 := by
    have : (a * (t₁ + t₃) + b) * (t₁ - t₃) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm ht₃.2.1))
  have : a * (t₂ - t₃) = 0 := by linear_combination h12 - h13
  exact mul_ne_zero ha (sub_ne_zero.mpr (Ne.symm ht₃.1)) this

/-- **No constant pure quadratic `(-1, -1, -1)` equation satisfies `GenericAgree`** over any
infinite field `K` (including characteristic 2). -/
theorem not_genericAgree_deg2ReflNeg_pureQuad [Infinite K] (c1 c2 c3 : K) :
    ¬ GenericAgree (deg2ReflNeg 0 c1 c2 c3) := by
  classical
  intro h
  have hQ := deg2ReflNeg_multiAffine (0 : K) c1 c2 c3
  have hS : (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)).MultiAffine := ⟨fun _ ↦ hQ, fun _ ↦ hQ⟩
  have hGS : GenericAgreeS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) :=
    (genericAgreeS_const_iff _).mpr h
  -- First eliminate the three single-axis cases using regular 0/1 disagreeing data
  have not_d1 : c1 ≠ 0 → c2 = 0 → c3 = 0 → False := by
    rintro hc1 rfl rfl
    let v : Initial K := ⟨0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1⟩
    refine not_genericAgreeS_of_regular_disagree hS v ?_ ?_ hGS
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;>
          simp [FaceSystem.const, deg2ReflNeg_slope_face, v, Initial.lowerFace,
            Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
            Initial.faceLower₂₃₄, hc1]
      · fin_cases i <;>
          simp [FaceSystem.const, deg2ReflNeg_slope_face, v, Initial.upperFaceS, hc1]
    · intro hag
      have h01 := hag.1
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        FaceSystem.const, deg2ReflNeg_solve_face, v, Matrix.cons_val] at h01
      simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero,
        zero_sub] at h01
      have : (1 : K) = 0 := by field_simp [hc1] at h01; linear_combination h01
      exact one_ne_zero this
  have not_d2 : c1 = 0 → c2 ≠ 0 → c3 = 0 → False := by
    rintro rfl hc2 rfl
    let v : Initial K := ⟨0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1⟩
    refine not_genericAgreeS_of_regular_disagree hS v ?_ ?_ hGS
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;>
          simp [FaceSystem.const, deg2ReflNeg_slope_face, v, Initial.lowerFace,
            Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
            Initial.faceLower₂₃₄, hc2]
      · fin_cases i <;>
          simp [FaceSystem.const, deg2ReflNeg_slope_face, v, Initial.upperFaceS, hc2]
    · intro hag
      have h01 := hag.1
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        FaceSystem.const, deg2ReflNeg_solve_face, v, Matrix.cons_val] at h01
      simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero,
        zero_sub] at h01
      have : (1 : K) = 0 := by field_simp [hc2] at h01; linear_combination h01
      exact one_ne_zero this
  have not_d3 : c1 = 0 → c2 = 0 → c3 ≠ 0 → False := by
    rintro rfl rfl hc3
    let v : Initial K := ⟨0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1⟩
    refine not_genericAgreeS_of_regular_disagree hS v ?_ ?_ hGS
    · refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ <;>
          simp [FaceSystem.const, deg2ReflNeg_slope_face, v, Initial.lowerFace,
            Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
            Initial.faceLower₂₃₄, hc3]
      · fin_cases i <;>
          simp [FaceSystem.const, deg2ReflNeg_slope_face, v, Initial.upperFaceS, hc3]
    · intro hag
      have h03 := hag.2.2
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        FaceSystem.const, deg2ReflNeg_solve_face, v, Matrix.cons_val] at h03
      simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero,
        zero_sub] at h03
      have : (1 : K) = 0 := by field_simp [hc3] at h03; linear_combination h03
      exact one_ne_zero this
  have not_all0 : c1 = 0 → c2 = 0 → c3 = 0 → False := by
    rintro rfl rfl rfl
    obtain ⟨v, hv⟩ := exists_regularS_of_genericAgreeS hGS
    have h0 := hv.1 0
    simp [FaceSystem.const, deg2ReflNeg_slope] at h0
  obtain ⟨-, hC1, hC2, -⟩ := (genericAgreeS_iff hS).mp hGS
  -- Helper: evaluate crossPolyS 0 j at any z with all four lower slopes nonzero
  have evalC : ∀ (j : Fin 4), crossPolyS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) 0 j = 0 →
      ∀ (z : Fin 11 → K),
        (∀ ℓ : Fin 4, slope (deg2ReflNeg 0 c1 c2 c3) ((initialOfCoords z).lowerFace ℓ) ≠ 0) →
        deg2ReflNeg 0 c1 c2 c3
            (update ((initialOfCoords z).upperFaceS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) 0) 7 0) *
          slope (deg2ReflNeg 0 c1 c2 c3)
            ((initialOfCoords z).upperFaceS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) j) -
        deg2ReflNeg 0 c1 c2 c3
            (update ((initialOfCoords z).upperFaceS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) j) 7 0) *
          slope (deg2ReflNeg 0 c1 c2 c3)
            ((initialOfCoords z).upperFaceS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) 0) = 0 := by
    intro j hcj z hreg
    have hev := congrArg (MvPolynomial.eval z) hcj
    rw [crossPolyS, map_sub, map_mul, map_mul, map_zero,
      eval_upperBS hS z 0 (fun k ↦ hreg _), eval_upperBS hS z j (fun k ↦ hreg _),
      eval_upperAS hS z 0 (fun k ↦ hreg _), eval_upperAS hS z j (fun k ↦ hreg _)] at hev
    simp only [FaceSystem.const] at hev
    have hprod0 : (∏ k : Fin 3, slope (deg2ReflNeg 0 c1 c2 c3)
        ((initialOfCoords z).lowerFace (upperLow 0 k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hreg _
    have hprodj : (∏ k : Fin 3, slope (deg2ReflNeg 0 c1 c2 c3)
        ((initialOfCoords z).lowerFace (upperLow j k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hreg _
    have hfac : (∏ k : Fin 3, slope (deg2ReflNeg 0 c1 c2 c3)
        ((initialOfCoords z).lowerFace (upperLow 0 k))) *
      (∏ k : Fin 3, slope (deg2ReflNeg 0 c1 c2 c3)
        ((initialOfCoords z).lowerFace (upperLow j k))) *
      (deg2ReflNeg 0 c1 c2 c3
          (update ((initialOfCoords z).upperFaceS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) 0) 7 0) *
        slope (deg2ReflNeg 0 c1 c2 c3)
          ((initialOfCoords z).upperFaceS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) j) -
      deg2ReflNeg 0 c1 c2 c3
          (update ((initialOfCoords z).upperFaceS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) j) 7 0) *
        slope (deg2ReflNeg 0 c1 c2 c3)
          ((initialOfCoords z).upperFaceS (FaceSystem.const (deg2ReflNeg 0 c1 c2 c3)) 0)) = 0 := by
      simp only [FaceSystem.const]
      linear_combination hev
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hprod0 hprodj)
  -- Case split on which of c1, c2, c3 are nonzero
  by_cases hc1 : c1 = 0
  · by_cases hc2 : c2 = 0
    · by_cases hc3 : c3 = 0
      · exact not_all0 hc1 hc2 hc3
      · exact not_d3 hc1 hc2 hc3
    · by_cases hc3 : c3 = 0
      · exact not_d2 hc1 hc2 hc3
      · -- c1 = 0, c2 ≠ 0, c3 ≠ 0: probe ![0, 1, t, 0, 0, 1, 0, 0, 1, 1, 0] via C_02
        obtain ⟨t, htS, hq⟩ := exists_quad_ne_zero ({0, -c3 / c2} : Finset K)
          (a := c2 ^ 2) (b := c2 * c3) (c := -(c3 ^ 2)) (pow_ne_zero 2 hc2)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
        have hlin : c2 * t + c3 ≠ 0 := by
          intro h0; apply htS.2; field_simp; linear_combination h0
        have hev := evalC 2 hC2 ![0, 1, t, 0, 0, 1, 0, 0, 1, 1, 0] (fun ℓ ↦ by
          fin_cases ℓ <;>
            simp [deg2ReflNeg_slope_face, Initial.lowerFace, Initial.faceLower₁₂₃,
              Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, initialOfCoords,
              hc1, hc3, htS.1, hlin])
        simp only [Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          FaceSystem.const, initialOfCoords, Matrix.cons_val, deg2ReflNeg_face_zero,
          deg2ReflNeg_slope_face, deg2ReflNeg_solve_face, hc1] at hev
        simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero,
          zero_sub] at hev
        have hdiv : -(c2 ^ 2 * (c2 ^ 2 * t ^ 2 + c2 * c3 * t - c3 ^ 2)) /
            (t * (c2 * t + c3) ^ 2) = 0 := by
          rw [← hev]
          have ht0 : t ≠ 0 := htS.1
          field_simp [hc3, ht0, hlin]
          ring
        have hnum := (div_eq_zero_iff.mp hdiv).resolve_right
          (mul_ne_zero htS.1 (pow_ne_zero 2 hlin))
        have hne : -(c2 ^ 2 * (c2 ^ 2 * t ^ 2 + c2 * c3 * t - c3 ^ 2)) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc2) (by convert hq using 1; ring))
        exact hne hnum
  · by_cases hc2 : c2 = 0
    · by_cases hc3 : c3 = 0
      · exact not_d1 hc1 hc2 hc3
      · -- c1 ≠ 0, c2 = 0, c3 ≠ 0: probe ![0, 1, 0, 0, t, 0, 0, 1, 1, 1, 0] via C_01
        obtain ⟨t, htS, hq⟩ := exists_quad_ne_zero ({0, -c3 / c1} : Finset K)
          (a := c1) (b := c3) (c := -c1) hc1
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
        have hlin : c1 * t + c3 ≠ 0 := by
          intro h0; apply htS.2; field_simp; linear_combination h0
        have hev := evalC 1 hC1 ![0, 1, 0, 0, t, 0, 0, 1, 1, 1, 0] (fun ℓ ↦ by
          fin_cases ℓ <;>
            simp [deg2ReflNeg_slope_face, Initial.lowerFace, Initial.faceLower₁₂₃,
              Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, initialOfCoords,
              hc1, hc2, hc3, htS.1, hlin])
        simp only [Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          FaceSystem.const, initialOfCoords, Matrix.cons_val, deg2ReflNeg_face_zero,
          deg2ReflNeg_slope_face, deg2ReflNeg_solve_face, hc2] at hev
        simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero,
          zero_sub] at hev
        have hdiv : -(c1 * c3 * (c1 * t ^ 2 + c3 * t - c1)) / (t * (c1 * t + c3)) = 0 := by
          rw [← hev]
          have ht0 : t ≠ 0 := htS.1
          field_simp [hc1, hc3, ht0, hlin]
          ring
        have hnum := (div_eq_zero_iff.mp hdiv).resolve_right (mul_ne_zero htS.1 hlin)
        have hne : -(c1 * c3 * (c1 * t ^ 2 + c3 * t - c1)) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc1 hc3) (by convert hq using 1; ring))
        exact hne hnum
    · -- c1 ≠ 0, c2 ≠ 0: first force c2 + c3 = 0 via probe ![0, 0, 0, t, 1, 0, 0, 1, 0, 1, 1] (C_02)
      have hc23 : c2 + c3 = 0 := by
        obtain ⟨t, htS⟩ := Infinite.exists_notMem_finset ({0, -c1 / c2, c1 / c3} : Finset K)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
        have hlin : c1 + c2 * t ≠ 0 := by
          intro h0; apply htS.2.1; field_simp; linear_combination h0
        have hlin' : c2 * t + c1 ≠ 0 := by rw [add_comm]; exact hlin
        have hlin3 : -c1 + c3 * t ≠ 0 := by
          intro h0
          by_cases hc3 : c3 = 0
          · subst hc3; simp [hc1] at h0
          · apply htS.2.2; field_simp; linear_combination h0
        have hev := evalC 2 hC2 ![0, 0, 0, t, 1, 0, 0, 1, 0, 1, 1] (fun ℓ ↦ by
          fin_cases ℓ <;>
            simp [deg2ReflNeg_slope_face, Initial.lowerFace, Initial.faceLower₁₂₃,
              Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, initialOfCoords,
              hc1, htS.1, hlin, add_comm])
        simp only [Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          FaceSystem.const, initialOfCoords, Matrix.cons_val, deg2ReflNeg_face_zero,
          deg2ReflNeg_slope_face, deg2ReflNeg_solve_face] at hev
        simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero, neg_zero, sub_zero,
          zero_sub] at hev
        have hdiv : -(c1 * c2 * t ^ 2 * (-c1 + c3 * t) * (c2 + c3)) / (c1 + c2 * t) ^ 2 = 0 := by
          rw [← hev]
          have ht0 : t ≠ 0 := htS.1
          field_simp [hc1, ht0, hlin, hlin']
          ring
        have hnum := (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 2 hlin)
        have hpref : -(c1 * c2 * t ^ 2 * (-c1 + c3 * t)) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2)
            (pow_ne_zero 2 htS.1)) hlin3)
        have : -(c1 * c2 * t ^ 2 * (-c1 + c3 * t)) * (c2 + c3) = 0 := by
          linear_combination hnum
        exact (mul_eq_zero.mp this).resolve_left hpref
      -- Now c3 = -c2 ≠ 0; probe ![0, 1, 0, 0, t, 0, 0, 1, 1, 1, 0] via C_02 gives contradiction!
      have hc3 : c3 ≠ 0 := by
        intro h0; exact hc2 (by linear_combination hc23 - h0)
      obtain ⟨t, htS⟩ := Infinite.exists_notMem_finset ({0, c1 / c2, -c3 / c1} : Finset K)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
      have hlin1 : c1 * t + c3 ≠ 0 := by
        intro h0; apply htS.2.2; field_simp; linear_combination h0
      have hlin2 : -c1 + c2 * t ≠ 0 := by
        intro h0; apply htS.2.1; field_simp; linear_combination h0
      have hev := evalC 2 hC2 ![0, 1, 0, 0, t, 0, 0, 1, 1, 1, 0] (fun ℓ ↦ by
        fin_cases ℓ <;>
          simp [deg2ReflNeg_slope_face, Initial.lowerFace, Initial.faceLower₁₂₃,
            Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, initialOfCoords,
            hc1, hc3, htS.1, hlin1])
      simp only [Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        FaceSystem.const, initialOfCoords, Matrix.cons_val, deg2ReflNeg_face_zero,
        deg2ReflNeg_slope_face, deg2ReflNeg_solve_face] at hev
      simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero, sub_zero,
        zero_sub] at hev
      have hdiv : (c2 * c3 * (-c1 + c2 * t) * (c1 * t + c2 + c3)) / (c1 * t + c3) ^ 2 = 0 := by
        rw [← hev]
        have ht0 : t ≠ 0 := htS.1
        field_simp [hc1, hc3, ht0, hlin1]
        ring
      have hnum := (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 2 hlin1)
      have hnum' : c1 * c2 * c3 * t * (-c1 + c2 * t) = 0 := by
        linear_combination hnum - c2 * c3 * (-c1 + c2 * t) * hc23
      have hne : c1 * c2 * c3 * t * (-c1 + c2 * t) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2) hc3) htS.1) hlin2
      exact hne hnum'

/-- **No parametric pure quadratic `(-1, -1, -1)` rule satisfies `ParamGenericAgree`** over any
infinite field `K` (assuming `Nonempty A`). -/
theorem not_paramGenericAgree_deg2ReflNeg_pureQuad [Nonempty A] [Infinite K]
    (c1 c2 c3 : A → A → A → K) :
    ¬ ParamGenericAgree (deg2ReflNegRule (fun _ _ _ ↦ (0 : K)) c1 c2 c3) := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty A›
  exact not_genericAgree_deg2ReflNeg_pureQuad (c1 a a a) (c2 a a a) (c3 a a a)
    (genericAgree_diag h a)

/-! ## Non-`S₃`-covariance of parameterized edge quadrics -/

/-- **Non-`S₃`-covariance of parameterized edge quadrics**: over **any** field `K` (even
characteristic 2), for any `r, k : A → K` with `∃ b, r b ≠ 0` and any `σ : K` with `σ ≠ 0`
(in particular `σ = 1` or `σ = -1`), the parameterized edge quadric
`fun _ b _ ↦ evalP (u0EdgeQuad 1 (r b) (k b))` is not `S3Covariant` with character `σ`. -/
theorem edgeQuad_not_s3Covariant (r k : A → K) (hr : ∃ b : A, r b ≠ 0)
    (σ : K) (hσ : σ ≠ 0) :
    ¬ S3Covariant (fun (_ : A) (b : A) (_ : A) ↦ evalP (u0EdgeQuad 1 (r b) (k b))) σ := by
  rintro ⟨h12, -, -⟩
  obtain ⟨b, hb⟩ := hr
  have e00 := h12 b b b ![0, 0, 0, 0, 0, 0, 0, 0]
  have e10 := h12 b b b ![0, 0, 1, 0, 0, 0, 0, 0]
  have e01 := h12 b b b ![0, 0, 0, 0, 0, 0, 0, 1]
  have e11 := h12 b b b ![0, 0, 1, 0, 0, 0, 0, 1]
  simp only [evalP, u0EdgeQuad, swapPerm12, map_sub, map_mul, map_add, eval_C, eval_X,
    Function.comp_apply, Equiv.coe_fn_mk, Matrix.cons_val] at e00 e10 e01 e11
  have hzero : σ * r b ^ 2 = 0 := by linear_combination -(e11 - e10 - e01 + e00)
  exact mul_ne_zero hσ (pow_ne_zero 2 hb) hzero

end Field

end IntegrableSystems.CubeType.O2Param
