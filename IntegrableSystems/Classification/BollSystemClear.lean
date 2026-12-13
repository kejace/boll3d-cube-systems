module

public import IntegrableSystems.Classification.CubeTypeN2CACDiag

/-!
# S3.N2-Boll: cleared regularity, cross and tetrahedron polynomials of a Boll system

Blueprint chapter `Classification_BollSystemClear`.

The six-face version of the single-equation clearing of `CubeTypeN2CACDiag`. For a Boll system
`S` with multiaffine faces, the lower values `x₁₂, x₁₃, x₂₃` are `N/D` with
`(N, D) = (cacN, cacD)` of the faces `A, C, B`, and the three tops are `-C/S` with the cleared
numerators `clrCA, clrCB, clrCC` and slopes `clrSA, clrSB, clrSC`.

* `clrCA`, `clrSA`, `clrCB`, `clrSB`, `clrCC`, `clrSC`, `clrRegPoly`, `clrCrossAB`, `clrCrossBC`.
* `eval_clrUpper`: evaluation of the cleared upper data at a datum with nonzero lower slopes.
* `regular_iff_eval_clrRegPoly_ne_zero`, `tops_eq_of_regular`, `clrRegPoly_ne_zero`:
  regularity is the principal open set `{R_S ≠ 0}` and the tops are the cleared quotients.
* `clrCross_eq_zero_of_consistent`, `agree_of_clrCross_eq_zero`, `consistent_iff_clrCross`:
  over an infinite field consistency is a polynomial identity.
* `clrRegPoly_single`, `clrCrossAB_single`: for `single q` these are `cacRegPoly q`, `cacCross q`.
* `clrTetraEven`, `clrTetraOdd`, `eval_clrTetraEven`, `eval_clrTetraOdd`, `clrTetra_eq_zero`,
  `tetra_of_clrTetra_eq_zero`: the tetrahedron relations as polynomial identities.

Scope: infrastructure for Boll systems (consumer: the flip). Not a classification; N2, O2 and
BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — pointwise interpolation -/

private theorem eval_aeval_vec' (x : Fin 4 → K) (v : Fin 4 → MvPolynomial (Fin 4) K)
    (q : MvPolynomial (Fin 4) K) : eval x (aeval v q) = eval (fun i ↦ eval x (v i)) q := by
  rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact aeval_bind₁ _ _ _

private theorem slot_interp' {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (v : K → Fin 4 → K) (hv : ∀ y, v y = Function.update (v 0) i y) (y : K) :
    eval (v y) q = eval (v 0) q + y * (eval (v 1) q - eval (v 0) q) := by
  have h := eval_update_affine hq i (v 0) y
  rw [slotSlope, ← hv y, ← hv 1, ← hv 0] at h
  rw [h]
  ring

private theorem interp3 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (a b c y : K) : eval ![a, b, c, y] q = q4B q a b c + y * q4Slope q a b c :=
  slot_interp' hq 3 (fun y ↦ ![a, b, c, y]) (fun y ↦ by funext j; fin_cases j <;> rfl) y

/-- Trilinear interpolation, cleared: the eight-corner sum with weights `λ₁ = ν`, `λ₀ = δ - ν`
is `δ₁δ₂δ₃ W(a, ν₁/δ₁, ν₂/δ₂, ν₃/δ₃)` for multiaffine `W`. -/
private theorem clear_interp3 {W : MvPolynomial (Fin 4) K} (hW : ∀ j, W.degreeOf j ≤ 1) (a : K)
    {δ₁ δ₂ δ₃ : K} (h₁ : δ₁ ≠ 0) (h₂ : δ₂ ≠ 0) (h₃ : δ₃ ≠ 0) (ν₁ ν₂ ν₃ : K) :
    eval ![a, 0, 0, 0] W * (δ₁ - ν₁) * (δ₂ - ν₂) * (δ₃ - ν₃) +
      eval ![a, 1, 0, 0] W * ν₁ * (δ₂ - ν₂) * (δ₃ - ν₃) +
      eval ![a, 0, 1, 0] W * (δ₁ - ν₁) * ν₂ * (δ₃ - ν₃) +
      eval ![a, 1, 1, 0] W * ν₁ * ν₂ * (δ₃ - ν₃) +
      eval ![a, 0, 0, 1] W * (δ₁ - ν₁) * (δ₂ - ν₂) * ν₃ +
      eval ![a, 1, 0, 1] W * ν₁ * (δ₂ - ν₂) * ν₃ +
      eval ![a, 0, 1, 1] W * (δ₁ - ν₁) * ν₂ * ν₃ +
      eval ![a, 1, 1, 1] W * ν₁ * ν₂ * ν₃ =
      δ₁ * δ₂ * δ₃ * eval ![a, ν₁ / δ₁, ν₂ / δ₂, ν₃ / δ₃] W := by
  have e3 : ∀ m n o : K, eval ![a, m, n, o] W =
      eval ![a, m, n, 0] W + o * (eval ![a, m, n, 1] W - eval ![a, m, n, 0] W) := fun m n o ↦
    slot_interp' hW 3 (fun y ↦ ![a, m, n, y]) (fun y ↦ by funext j; fin_cases j <;> rfl) o
  have hB : ∀ t : K, ∀ m n,
      eval ![a, m, n, t] W = eval ![a, 0, 0, t] W * (1 - m) * (1 - n) +
        eval ![a, 1, 0, t] W * m * (1 - n) + eval ![a, 0, 1, t] W * (1 - m) * n +
        eval ![a, 1, 1, t] W * m * n := fun t ↦
    biaffine_interp (g := fun m n ↦ eval ![a, m, n, t] W)
      (fun m n ↦ slot_interp' hW 1 (fun y ↦ ![a, y, n, t])
        (fun y ↦ by funext j; fin_cases j <;> rfl) m)
      (fun m n ↦ slot_interp' hW 2 (fun y ↦ ![a, m, y, t])
        (fun y ↦ by funext j; fin_cases j <;> rfl) n)
  rw [e3 (ν₁ / δ₁) (ν₂ / δ₂) (ν₃ / δ₃), hB 0 (ν₁ / δ₁) (ν₂ / δ₂), hB 1 (ν₁ / δ₁) (ν₂ / δ₂)]
  field_simp
  ring

namespace BollSystem

variable (S : BollSystem K)

/-! ## The cleared upper data -/

/-- Cleared numerator of the top `Ā(x₃, x₁₃, x₂₃, ·)`. Project-local (Boll-system clearing). -/
def clrCA : MvPolynomial (Fin 4) K :=
  cacClear (cacB S.Ab) 3 (cacN S.C 0 1 3) (cacD S.C 0 1 3) (cacN S.B 0 2 3) (cacD S.B 0 2 3)
/-- Cleared slope of the top `Ā`. Project-local (Boll-system clearing). -/
def clrSA : MvPolynomial (Fin 4) K :=
  cacClear (cacP S.Ab) 3 (cacN S.C 0 1 3) (cacD S.C 0 1 3) (cacN S.B 0 2 3) (cacD S.B 0 2 3)
/-- Cleared numerator of the top `B̄(x₁, x₁₂, x₁₃, ·)`. Project-local (Boll-system clearing). -/
def clrCB : MvPolynomial (Fin 4) K :=
  cacClear (cacB S.Bb) 1 (cacN S.A 0 1 2) (cacD S.A 0 1 2) (cacN S.C 0 1 3) (cacD S.C 0 1 3)
/-- Cleared slope of the top `B̄`. Project-local (Boll-system clearing). -/
def clrSB : MvPolynomial (Fin 4) K :=
  cacClear (cacP S.Bb) 1 (cacN S.A 0 1 2) (cacD S.A 0 1 2) (cacN S.C 0 1 3) (cacD S.C 0 1 3)
/-- Cleared numerator of the top `C̄(x₂, x₁₂, x₂₃, ·)`. Project-local (Boll-system clearing). -/
def clrCC : MvPolynomial (Fin 4) K :=
  cacClear (cacB S.Cb) 2 (cacN S.A 0 1 2) (cacD S.A 0 1 2) (cacN S.B 0 2 3) (cacD S.B 0 2 3)
/-- Cleared slope of the top `C̄`. Project-local (Boll-system clearing). -/
def clrSC : MvPolynomial (Fin 4) K :=
  cacClear (cacP S.Cb) 2 (cacN S.A 0 1 2) (cacD S.A 0 1 2) (cacN S.B 0 2 3) (cacD S.B 0 2 3)

/-- The regularity polynomial `D_A D_C D_B S_A S_B S_C`. Project-local (Boll-system clearing). -/
def clrRegPoly : MvPolynomial (Fin 4) K :=
  cacD S.A 0 1 2 * cacD S.C 0 1 3 * cacD S.B 0 2 3 * S.clrSA * S.clrSB * S.clrSC

/-- The cross polynomial `C_A S_B - C_B S_A` of the tops `Ā`, `B̄`. Project-local. -/
def clrCrossAB : MvPolynomial (Fin 4) K := S.clrCA * S.clrSB - S.clrCB * S.clrSA

/-- The cross polynomial `C_B S_C - C_C S_B` of the tops `B̄`, `C̄`. Project-local. -/
def clrCrossBC : MvPolynomial (Fin 4) K := S.clrCB * S.clrSC - S.clrCC * S.clrSB

/-! ## Evaluation -/

private theorem x₁₂_eq (p : Fin 4 → K) :
    S.x₁₂ p = eval p (cacN S.A 0 1 2) / eval p (cacD S.A 0 1 2) := by
  simp [x₁₂, q4Solve_eq_q4B, neg_div]

private theorem x₁₃_eq (p : Fin 4 → K) :
    S.x₁₃ p = eval p (cacN S.C 0 1 3) / eval p (cacD S.C 0 1 3) := by
  simp [x₁₃, q4Solve_eq_q4B, neg_div]

private theorem x₂₃_eq (p : Fin 4 → K) :
    S.x₂₃ p = eval p (cacN S.B 0 2 3) / eval p (cacD S.B 0 2 3) := by
  simp [x₂₃, q4Solve_eq_q4B, neg_div]

variable {S}

/-- **Upper evaluation.** With the three lower slopes nonzero, the cleared upper data are the
upper faces' constant terms and slopes at the lower values, times two lower slopes.
Project-local (Boll-system clearing). -/
theorem eval_clrUpper (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1) (p : Fin 4 → K)
    (hA : q4Slope S.A (p 0) (p 1) (p 2) ≠ 0) (hB : q4Slope S.B (p 0) (p 2) (p 3) ≠ 0)
    (hC : q4Slope S.C (p 0) (p 1) (p 3) ≠ 0) :
    eval p S.clrCA = q4Slope S.C (p 0) (p 1) (p 3) * q4Slope S.B (p 0) (p 2) (p 3) *
        q4B S.Ab (p 3) (S.x₁₃ p) (S.x₂₃ p) ∧
      eval p S.clrSA = q4Slope S.C (p 0) (p 1) (p 3) * q4Slope S.B (p 0) (p 2) (p 3) *
        q4Slope S.Ab (p 3) (S.x₁₃ p) (S.x₂₃ p) ∧
      eval p S.clrCB = q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.C (p 0) (p 1) (p 3) *
        q4B S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) ∧
      eval p S.clrSB = q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.C (p 0) (p 1) (p 3) *
        q4Slope S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) ∧
      eval p S.clrCC = q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.B (p 0) (p 2) (p 3) *
        q4B S.Cb (p 2) (S.x₁₂ p) (S.x₂₃ p) ∧
      eval p S.clrSC = q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.B (p 0) (p 2) (p 3) *
        q4Slope S.Cb (p 2) (S.x₁₂ p) (S.x₂₃ p) := by
  have hA' : eval p (cacD S.A 0 1 2) ≠ 0 := by rw [eval_cacD]; exact hA
  have hB' : eval p (cacD S.B 0 2 3) ≠ 0 := by rw [eval_cacD]; exact hB
  have hC' : eval p (cacD S.C 0 1 3) ≠ 0 := by rw [eval_cacD]; exact hC
  have eA := eval_cacD (q := S.A) p 0 1 2
  have eB := eval_cacD (q := S.B) p 0 2 3
  have eC := eval_cacD (q := S.C) p 0 1 3
  have uA := eval_cacClear_of_ne (q := S.Ab) (hMA 3) p 3 (N₁ := cacN S.C 0 1 3)
    (N₂ := cacN S.B 0 2 3) hC' hB'
  have uB := eval_cacClear_of_ne (q := S.Bb) (hMA 4) p 1 (N₁ := cacN S.A 0 1 2)
    (N₂ := cacN S.C 0 1 3) hA' hC'
  have uC := eval_cacClear_of_ne (q := S.Cb) (hMA 5) p 2 (N₁ := cacN S.A 0 1 2)
    (N₂ := cacN S.B 0 2 3) hA' hB'
  rw [x₁₂_eq, x₁₃_eq, x₂₃_eq, ← eA, ← eB, ← eC]
  exact ⟨uA.1, uA.2, uB.1, uB.2, uC.1, uC.2⟩

/-- **Regularity is a principal open set**: `S.Regular p ↔ R_S(p) ≠ 0`. Project-local. -/
theorem regular_iff_eval_clrRegPoly_ne_zero (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    (p : Fin 4 → K) : S.Regular p ↔ eval p S.clrRegPoly ≠ 0 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨-, eSA, -, eSB, -, eSC⟩ := eval_clrUpper hMA p h1 h2 h3
    rw [clrRegPoly, map_mul, map_mul, map_mul, map_mul, map_mul, eSA, eSB, eSC, eval_cacD,
      eval_cacD, eval_cacD]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h3) h2)
      (mul_ne_zero (mul_ne_zero h3 h2) h4)) (mul_ne_zero (mul_ne_zero h1 h3) h5))
      (mul_ne_zero (mul_ne_zero h1 h2) h6)
  · intro h
    simp only [clrRegPoly, map_mul, mul_ne_zero_iff] at h
    obtain ⟨⟨⟨⟨⟨hA, hC⟩, hB⟩, hSA⟩, hSB⟩, hSC⟩ := h
    rw [eval_cacD] at hA hB hC
    obtain ⟨-, eSA, -, eSB, -, eSC⟩ := eval_clrUpper hMA p hA hB hC
    rw [eSA] at hSA
    rw [eSB] at hSB
    rw [eSC] at hSC
    exact ⟨hA, hB, hC, right_ne_zero_of_mul hSA, right_ne_zero_of_mul hSB,
      right_ne_zero_of_mul hSC⟩

/-- At a regular datum the cleared slopes are nonzero and the three tops are the cleared
quotients `-C/S`. Project-local (Boll-system clearing). -/
theorem tops_eq_of_regular (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1) {p : Fin 4 → K}
    (h : S.Regular p) :
    eval p S.clrSA ≠ 0 ∧ eval p S.clrSB ≠ 0 ∧ eval p S.clrSC ≠ 0 ∧
      S.topA p = -eval p S.clrCA / eval p S.clrSA ∧
      S.topB p = -eval p S.clrCB / eval p S.clrSB ∧
      S.topC p = -eval p S.clrCC / eval p S.clrSC := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨eCA, eSA, eCB, eSB, eCC, eSC⟩ := eval_clrUpper hMA p h1 h2 h3
  have dA : q4Slope S.C (p 0) (p 1) (p 3) * q4Slope S.B (p 0) (p 2) (p 3) ≠ 0 :=
    mul_ne_zero h3 h2
  have dB : q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.C (p 0) (p 1) (p 3) ≠ 0 :=
    mul_ne_zero h1 h3
  have dC : q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.B (p 0) (p 2) (p 3) ≠ 0 :=
    mul_ne_zero h1 h2
  refine ⟨by rw [eSA]; exact mul_ne_zero dA h4, by rw [eSB]; exact mul_ne_zero dB h5,
    by rw [eSC]; exact mul_ne_zero dC h6, ?_, ?_, ?_⟩
  · rw [topA, q4Solve_eq_q4B, eCA, eSA, ← mul_neg, mul_div_mul_left _ _ dA]
  · rw [topB, q4Solve_eq_q4B, eCB, eSB, ← mul_neg, mul_div_mul_left _ _ dB]
  · rw [topC, q4Solve_eq_q4B, eCC, eSC, ← mul_neg, mul_div_mul_left _ _ dC]

/-- A regular datum makes the regularity polynomial nonzero. Project-local. -/
theorem clrRegPoly_ne_zero (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    (h : ∃ d, S.Regular d) : S.clrRegPoly ≠ 0 := by
  obtain ⟨p, hp⟩ := h
  intro h0
  have e := (regular_iff_eval_clrRegPoly_ne_zero hMA p).1 hp
  rw [h0, map_zero] at e
  exact e rfl

/-! ## Consistency as a polynomial identity -/

/-- Over an infinite field, consistency kills both cross polynomials. Project-local. -/
theorem clrCross_eq_zero_of_consistent [Infinite K] (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    (hc : S.Consistent) : S.clrCrossAB = 0 ∧ S.clrCrossBC = 0 := by
  have hR := clrRegPoly_ne_zero hMA hc.1
  constructor
  · refine eq_zero_of_eval_eq_zero_on_nonzero_locus hR fun p hp ↦ ?_
    have hreg := (regular_iff_eval_clrRegPoly_ne_zero hMA p).2 hp
    obtain ⟨hSA, hSB, -, eA, eB, -⟩ := tops_eq_of_regular hMA hreg
    have e := (hc.2 p hreg).1
    rw [eA, eB, div_eq_div_iff hSA hSB] at e
    rw [clrCrossAB, map_sub, map_mul, map_mul]
    linear_combination -e
  · refine eq_zero_of_eval_eq_zero_on_nonzero_locus hR fun p hp ↦ ?_
    have hreg := (regular_iff_eval_clrRegPoly_ne_zero hMA p).2 hp
    obtain ⟨-, hSB, hSC, -, eB, eC⟩ := tops_eq_of_regular hMA hreg
    have e := (hc.2 p hreg).2
    rw [eB, eC, div_eq_div_iff hSB hSC] at e
    rw [clrCrossBC, map_sub, map_mul, map_mul]
    linear_combination -e

/-- If both cross polynomials vanish, the three tops agree at every regular datum.
Project-local. -/
theorem agree_of_clrCross_eq_zero (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    (hAB : S.clrCrossAB = 0) (hBC : S.clrCrossBC = 0) :
    ∀ d, S.Regular d → S.topA d = S.topB d ∧ S.topB d = S.topC d := by
  intro p hreg
  obtain ⟨hSA, hSB, hSC, eA, eB, eC⟩ := tops_eq_of_regular hMA hreg
  have e1 := congrArg (eval p) hAB
  have e2 := congrArg (eval p) hBC
  rw [clrCrossAB, map_sub, map_mul, map_mul, map_zero] at e1
  rw [clrCrossBC, map_sub, map_mul, map_mul, map_zero] at e2
  rw [eA, eB, eC, div_eq_div_iff hSA hSB, div_eq_div_iff hSB hSC]
  exact ⟨by linear_combination -e1, by linear_combination -e2⟩

/-- **Consistency as a polynomial identity.** Over an infinite field, `S` is consistent iff some
datum is regular and both cross polynomials vanish. Project-local (Boll-system clearing). -/
theorem consistent_iff_clrCross [Infinite K] (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1) :
    S.Consistent ↔ (∃ d, S.Regular d) ∧ S.clrCrossAB = 0 ∧ S.clrCrossBC = 0 :=
  ⟨fun hc ↦ ⟨hc.1, clrCross_eq_zero_of_consistent hMA hc⟩,
    fun ⟨h, hAB, hBC⟩ ↦ ⟨h, agree_of_clrCross_eq_zero hMA hAB hBC⟩⟩

/-! ## Single systems -/

/-- For `single q` the regularity polynomial is `cacRegPoly q`. Project-local. -/
theorem clrRegPoly_single (q : MvPolynomial (Fin 4) K) :
    (single q).clrRegPoly = cacRegPoly q := rfl

/-- For `single q` the cross polynomial `P_AB` is `cacCross q`. Project-local. -/
theorem clrCrossAB_single (q : MvPolynomial (Fin 4) K) :
    (single q).clrCrossAB = cacCross q := rfl

/-! ## Cleared tetrahedron relations -/

variable (S)

/-- The cleared even residual `∑_ε W(X₀, ε₁, ε₂, ε₃) λ_{ε₁}(N_A,D_A) λ_{ε₂}(N_C,D_C)
λ_{ε₃}(N_B,D_B)` of a witness `W(x, x₁₂, x₁₃, x₂₃)`. Project-local (Boll-system clearing). -/
def clrTetraEven (W : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  let NA := cacN S.A 0 1 2
  let DA := cacD S.A 0 1 2
  let NC := cacN S.C 0 1 3
  let DC := cacD S.C 0 1 3
  let NB := cacN S.B 0 2 3
  let DB := cacD S.B 0 2 3
  aeval ![X 0, 0, 0, 0] W * (DA - NA) * (DC - NC) * (DB - NB) +
    aeval ![X 0, 1, 0, 0] W * NA * (DC - NC) * (DB - NB) +
    aeval ![X 0, 0, 1, 0] W * (DA - NA) * NC * (DB - NB) +
    aeval ![X 0, 1, 1, 0] W * NA * NC * (DB - NB) +
    aeval ![X 0, 0, 0, 1] W * (DA - NA) * (DC - NC) * NB +
    aeval ![X 0, 1, 0, 1] W * NA * (DC - NC) * NB +
    aeval ![X 0, 0, 1, 1] W * (DA - NA) * NC * NB +
    aeval ![X 0, 1, 1, 1] W * NA * NC * NB

/-- The cleared odd residual `S_A W̄(X₁,X₂,X₃,0) - C_A (W̄(X₁,X₂,X₃,1) - W̄(X₁,X₂,X₃,0))` of a
witness `W̄(x₁, x₂, x₃, x₁₂₃)`. Project-local (Boll-system clearing). -/
def clrTetraOdd (Wb : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  S.clrSA * cacB Wb (X 1) (X 2) (X 3) - S.clrCA * cacP Wb (X 1) (X 2) (X 3)

variable {S}

private theorem eval_corner (p : Fin 4 → K) (W : MvPolynomial (Fin 4) K) (a b c : K) :
    eval p (aeval ![X 0, MvPolynomial.C a, MvPolynomial.C b, MvPolynomial.C c] W) =
      eval ![p 0, a, b, c] W := by
  rw [eval_aeval_vec']
  congr 2
  funext j
  fin_cases j <;> simp

/-- With the three lower slopes nonzero, `E_W(p) = D_A D_C D_B · W(p₀, x₁₂, x₁₃, x₂₃)`.
Project-local (Boll-system clearing). -/
theorem eval_clrTetraEven {W : MvPolynomial (Fin 4) K} (hW : ∀ i, W.degreeOf i ≤ 1)
    (p : Fin 4 → K) (hA : q4Slope S.A (p 0) (p 1) (p 2) ≠ 0)
    (hB : q4Slope S.B (p 0) (p 2) (p 3) ≠ 0) (hC : q4Slope S.C (p 0) (p 1) (p 3) ≠ 0) :
    eval p (S.clrTetraEven W) = q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.C (p 0) (p 1) (p 3) *
      q4Slope S.B (p 0) (p 2) (p 3) * eval ![p 0, S.x₁₂ p, S.x₁₃ p, S.x₂₃ p] W := by
  have hA' : eval p (cacD S.A 0 1 2) ≠ 0 := by rw [eval_cacD]; exact hA
  have hB' : eval p (cacD S.B 0 2 3) ≠ 0 := by rw [eval_cacD]; exact hB
  have hC' : eval p (cacD S.C 0 1 3) ≠ 0 := by rw [eval_cacD]; exact hC
  have key := clear_interp3 hW (p 0) hA' hC' hB' (eval p (cacN S.A 0 1 2))
    (eval p (cacN S.C 0 1 3)) (eval p (cacN S.B 0 2 3))
  rw [x₁₂_eq, x₁₃_eq, x₂₃_eq, ← eval_cacD (q := S.A) p 0 1 2, ← eval_cacD (q := S.B) p 0 2 3,
    ← eval_cacD (q := S.C) p 0 1 3, ← key]
  have c0 : (0 : MvPolynomial (Fin 4) K) = MvPolynomial.C 0 := (map_zero MvPolynomial.C).symm
  have c1 : (1 : MvPolynomial (Fin 4) K) = MvPolynomial.C 1 := (map_one MvPolynomial.C).symm
  simp only [clrTetraEven, map_add, map_mul, map_sub]
  rw [c0, c1, eval_corner, eval_corner, eval_corner, eval_corner, eval_corner, eval_corner,
    eval_corner, eval_corner]

/-- At a regular datum, `O_W̄(p) = S_A(p) · W̄(p₁, p₂, p₃, topA p)`. Project-local. -/
theorem eval_clrTetraOdd (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    {Wb : MvPolynomial (Fin 4) K} (hWb : ∀ i, Wb.degreeOf i ≤ 1) {p : Fin 4 → K}
    (h : S.Regular p) :
    eval p (S.clrTetraOdd Wb) = eval p S.clrSA * eval ![p 1, p 2, p 3, S.topA p] Wb := by
  obtain ⟨hSA, -, -, eA, -, -⟩ := tops_eq_of_regular hMA h
  rw [clrTetraOdd, map_sub, map_mul, map_mul, eval_cacB, eval_cacP, interp3 hWb, eA]
  simp only [eval_X]
  field_simp
  ring

/-- **Tetrahedron relations as polynomial identities**, forward direction: over an infinite
field, if some datum is regular and both relations hold on regular data, both residuals
vanish. Project-local (Boll-system clearing). -/
theorem clrTetra_eq_zero [Infinite K] (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    {W Wb : MvPolynomial (Fin 4) K} (hW : ∀ i, W.degreeOf i ≤ 1)
    (hWb : ∀ i, Wb.degreeOf i ≤ 1) (hreg : ∃ d, S.Regular d)
    (hT : ∀ d, S.Regular d → eval ![d 0, S.x₁₂ d, S.x₁₃ d, S.x₂₃ d] W = 0 ∧
      eval ![d 1, d 2, d 3, S.topA d] Wb = 0) :
    S.clrTetraEven W = 0 ∧ S.clrTetraOdd Wb = 0 := by
  have hR := clrRegPoly_ne_zero hMA hreg
  constructor
  · refine eq_zero_of_eval_eq_zero_on_nonzero_locus hR fun p hp ↦ ?_
    have hr := (regular_iff_eval_clrRegPoly_ne_zero hMA p).2 hp
    rw [eval_clrTetraEven hW p hr.1 hr.2.1 hr.2.2.1, (hT p hr).1, mul_zero]
  · refine eq_zero_of_eval_eq_zero_on_nonzero_locus hR fun p hp ↦ ?_
    have hr := (regular_iff_eval_clrRegPoly_ne_zero hMA p).2 hp
    rw [eval_clrTetraOdd hMA hWb hr, (hT p hr).2, mul_zero]

/-- **Tetrahedron relations as polynomial identities**, converse: if both residuals vanish,
both relations hold at every regular datum. Project-local (Boll-system clearing). -/
theorem tetra_of_clrTetra_eq_zero (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    {W Wb : MvPolynomial (Fin 4) K} (hW : ∀ i, W.degreeOf i ≤ 1)
    (hWb : ∀ i, Wb.degreeOf i ≤ 1) (hE : S.clrTetraEven W = 0) (hO : S.clrTetraOdd Wb = 0) :
    ∀ d, S.Regular d → eval ![d 0, S.x₁₂ d, S.x₁₃ d, S.x₂₃ d] W = 0 ∧
      eval ![d 1, d 2, d 3, S.topA d] Wb = 0 := by
  intro p hr
  have e1 := eval_clrTetraEven hW p hr.1 hr.2.1 hr.2.2.1
  have e2 := eval_clrTetraOdd hMA hWb hr
  rw [hE, map_zero] at e1
  rw [hO, map_zero] at e2
  obtain ⟨hSA, -⟩ := tops_eq_of_regular hMA hr
  exact ⟨(mul_eq_zero.mp e1.symm).resolve_left
      (mul_ne_zero (mul_ne_zero hr.1 hr.2.2.1) hr.2.1),
    (mul_eq_zero.mp e2.symm).resolve_left hSA⟩

end BollSystem

end

end IntegrableSystems.CubeType
