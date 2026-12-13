module

public import IntegrableSystems.Classification.BollTetraAssembly

/-!
# S3.N2-CAC: split slices with a nondegenerate cofactor are not consistent

Blueprint chapter `Classification_CubeTypeN2CACX2`.

* `BollSystem.clrCrossAC`, `BollSystem.clrCrossAC_eq_zero_of_consistent`: the third cleared
  cross polynomial `C_A S_C - C_C S_A` vanishes for a consistent multiaffine Boll system.
* `single_cross_BC_of_consistent`, `single_cross_AC_of_consistent`: the pointwise cross
  relations of a consistent single system at a datum with nonzero lower slopes (no regularity
  of the upper slopes assumed).
* `bilin_eq_smul_of_graph`: a bilinear form vanishing on the Möbius graph of a nondegenerate
  bilinear form `m` at infinitely many points is proportional to `m`.
* `graph01_vanish_not_mem_vars`, `graph02_vanish_not_mem_vars`: vanishing of an irreducible
  multiaffine `q` on such a graph (slots `0,1` resp. `0,2`) forces `X₂ ∉ vars q` resp.
  `X₁ ∉ vars q`.
* `not_single_consistent_of_bSplit`, `not_single_consistent_of_cSplit`: an irreducible
  multiaffine `q` with full support and consistent single system has no `b`-split resp.
  `c`-split slice `q(a₀, ·, ·, ·) = ℓ · m` at a finite `a₀` with `ℓ ≠ 0` affine and `m` a
  bilinear form of nonzero determinant.

Scope: finite `a₀` only; the `d`-split slice (T1), the slice at `∞` and fully split slices are
not treated. Not a CAC classification; N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The third cross and pointwise cross relations -/

namespace BollSystem

/-- The cross polynomial `C_A S_C - C_C S_A` of the tops `Ā`, `C̄`. Project-local
(Boll-system clearing). -/
def clrCrossAC (S : BollSystem K) : MvPolynomial (Fin 4) K := S.clrCA * S.clrSC - S.clrCC * S.clrSA

/-- Over an infinite field, consistency kills the third cross polynomial: `S_B P_AC =
S_C P_AB + S_A P_BC` and `S_B ≠ 0`. Project-local (Boll-system clearing). -/
theorem clrCrossAC_eq_zero_of_consistent [Infinite K] {S : BollSystem K}
    (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1) (hc : S.Consistent) : S.clrCrossAC = 0 := by
  obtain ⟨hAB, hBC⟩ := clrCross_eq_zero_of_consistent hMA hc
  have hR := clrRegPoly_ne_zero hMA hc.1
  have hSB : S.clrSB ≠ 0 := by
    intro h
    apply hR
    rw [clrRegPoly, h]
    ring
  have e : S.clrSB * S.clrCrossAC = S.clrSC * S.clrCrossAB + S.clrSA * S.clrCrossBC := by
    rw [clrCrossAC, clrCrossAB, clrCrossBC]
    ring
  rw [hAB, hBC, mul_zero, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_left hSB

end BollSystem

private theorem single_hMA {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
  fin_cases j <;> exact hq i

/-- **Pointwise (BC) relation** for a consistent single system at a datum with nonzero lower
slopes. Project-local (CAC split-slice exclusion). -/
theorem single_cross_BC_of_consistent [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {p : Fin 4 → K}
    (h₁ : q4Slope q (p 0) (p 1) (p 2) ≠ 0) (h₂ : q4Slope q (p 0) (p 2) (p 3) ≠ 0)
    (h₃ : q4Slope q (p 0) (p 1) (p 3) ≠ 0) :
    eval ![p 1, q4Solve q (p 0) (p 1) (p 2), q4Solve q (p 0) (p 1) (p 3), 0] q *
        q4Slope q (p 2) (q4Solve q (p 0) (p 1) (p 2)) (q4Solve q (p 0) (p 2) (p 3)) =
      eval ![p 2, q4Solve q (p 0) (p 1) (p 2), q4Solve q (p 0) (p 2) (p 3), 0] q *
        q4Slope q (p 1) (q4Solve q (p 0) (p 1) (p 2)) (q4Solve q (p 0) (p 1) (p 3)) := by
  have hMA := single_hMA hq
  have hBC := (BollSystem.clrCross_eq_zero_of_consistent hMA hc).2
  obtain ⟨-, -, eCB, eSB, eCC, eSC⟩ := BollSystem.eval_clrUpper hMA p h₁ h₂ h₃
  have e := congrArg (eval p) hBC
  rw [BollSystem.clrCrossBC, map_sub, map_mul, map_mul, map_zero, eCB, eSB, eCC, eSC] at e
  have hD : q4Slope q (p 0) (p 1) (p 2) ^ 2 * q4Slope q (p 0) (p 2) (p 3) *
      q4Slope q (p 0) (p 1) (p 3) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h₁) h₂) h₃
  apply mul_left_cancel₀ hD
  simp only [BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃, q4B] at e
  linear_combination e

/-- **Pointwise (AC) relation** for a consistent single system at a datum with nonzero lower
slopes. Project-local (CAC split-slice exclusion). -/
theorem single_cross_AC_of_consistent [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {p : Fin 4 → K}
    (h₁ : q4Slope q (p 0) (p 1) (p 2) ≠ 0) (h₂ : q4Slope q (p 0) (p 2) (p 3) ≠ 0)
    (h₃ : q4Slope q (p 0) (p 1) (p 3) ≠ 0) :
    eval ![p 3, q4Solve q (p 0) (p 1) (p 3), q4Solve q (p 0) (p 2) (p 3), 0] q *
        q4Slope q (p 2) (q4Solve q (p 0) (p 1) (p 2)) (q4Solve q (p 0) (p 2) (p 3)) =
      eval ![p 2, q4Solve q (p 0) (p 1) (p 2), q4Solve q (p 0) (p 2) (p 3), 0] q *
        q4Slope q (p 3) (q4Solve q (p 0) (p 1) (p 3)) (q4Solve q (p 0) (p 2) (p 3)) := by
  have hMA := single_hMA hq
  have hAC := BollSystem.clrCrossAC_eq_zero_of_consistent hMA hc
  obtain ⟨eCA, eSA, -, -, eCC, eSC⟩ := BollSystem.eval_clrUpper hMA p h₁ h₂ h₃
  have e := congrArg (eval p) hAC
  rw [BollSystem.clrCrossAC, map_sub, map_mul, map_mul, map_zero, eCA, eSA, eCC, eSC] at e
  have hD : q4Slope q (p 0) (p 1) (p 2) * q4Slope q (p 0) (p 2) (p 3) ^ 2 *
      q4Slope q (p 0) (p 1) (p 3) ≠ 0 := mul_ne_zero (mul_ne_zero h₁ (pow_ne_zero 2 h₂)) h₃
  apply mul_left_cancel₀ hD
  simp only [BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃, q4B] at e
  linear_combination e

/-! ## Vanishing on a Möbius graph -/

/-- A quadratic in one variable with infinitely many roots has zero coefficients. -/
private theorem quad_coeffs_eq_zero {c₀ c₁ c₂ : K}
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

/-- **A bilinear form vanishing on a Möbius graph is a multiple of it.** If
`G(a,b) = G₀₀ + G₁₀ a + (G₀₁ + G₁₁ a) b` vanishes at `b = τ(a) = -(m₀₀ + m₀₁ a)/(m₁₀ + m₁₁ a)`
for infinitely many `a` with `m₁₀ + m₁₁ a ≠ 0`, and `m₀₀ m₁₁ - m₀₁ m₁₀ ≠ 0`, then `G` and
`m(a,b) = m₀₀ + m₀₁ a + (m₁₀ + m₁₁ a) b` are proportional. Project-local (CAC split slices). -/
theorem bilin_eq_smul_of_graph {m₀₀ m₀₁ m₁₀ m₁₁ G₀₀ G₁₀ G₀₁ G₁₁ : K}
    (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    (h : Set.Infinite {a : K | m₁₀ + m₁₁ * a ≠ 0 ∧
      G₀₀ + G₁₀ * a + (G₀₁ + G₁₁ * a) * (-(m₀₀ + m₀₁ * a) / (m₁₀ + m₁₁ * a)) = 0})
    (a b a' b' : K) :
    (G₀₀ + G₁₀ * a + (G₀₁ + G₁₁ * a) * b) * (m₀₀ + m₀₁ * a' + (m₁₀ + m₁₁ * a') * b') =
      (G₀₀ + G₁₀ * a' + (G₀₁ + G₁₁ * a') * b') * (m₀₀ + m₀₁ * a + (m₁₀ + m₁₁ * a) * b) := by
  obtain ⟨c0, c1, c2⟩ := quad_coeffs_eq_zero (c₀ := G₀₀ * m₁₀ - G₀₁ * m₀₀)
    (c₁ := G₀₀ * m₁₁ + G₁₀ * m₁₀ - G₀₁ * m₀₁ - G₁₁ * m₀₀) (c₂ := G₁₀ * m₁₁ - G₁₁ * m₀₁) <| by
    refine h.mono fun x hx ↦ ?_
    obtain ⟨hx, hG⟩ := hx
    rw [Set.mem_ofPred_eq]
    have hd : (m₁₀ + m₁₁ * x) * (-(m₀₀ + m₀₁ * x) / (m₁₀ + m₁₁ * x)) = -(m₀₀ + m₀₁ * x) :=
      mul_div_cancel₀ _ hx
    linear_combination (m₁₀ + m₁₁ * x) * hG - (G₀₁ + G₁₁ * x) * hd
  set w := m₁₁ * G₀₀ - m₀₁ * G₀₁ with hw
  have g00 : (m₀₀ * m₁₁ - m₀₁ * m₁₀) * G₀₀ = w * m₀₀ := by linear_combination -m₀₁ * c0
  have g10 : (m₀₀ * m₁₁ - m₀₁ * m₁₀) * G₁₀ = w * m₀₁ := by
    linear_combination m₀₀ * c2 - m₀₁ * c1
  have g01 : (m₀₀ * m₁₁ - m₀₁ * m₁₀) * G₀₁ = w * m₁₀ := by linear_combination -m₁₁ * c0
  have g11 : (m₀₀ * m₁₁ - m₀₁ * m₁₀) * G₁₁ = w * m₁₁ := by
    linear_combination m₁₀ * c2 - m₁₁ * c1
  apply mul_left_cancel₀ hδ
  linear_combination (m₀₀ + m₀₁ * a' + (m₁₀ + m₁₁ * a') * b') *
      (g00 + a * g10 + b * g01 + a * b * g11) -
    (m₀₀ + m₀₁ * a + (m₁₀ + m₁₁ * a) * b) * (g00 + a' * g10 + b' * g01 + a' * b' * g11)

private theorem x2_eval_aeval (x : Fin 4 → K) (v : Fin 4 → MvPolynomial (Fin 4) K)
    (q : MvPolynomial (Fin 4) K) : eval x (aeval v q) = eval (fun i ↦ eval x (v i)) q := by
  rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact aeval_bind₁ _ _ _

private theorem x2_slot_interp {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (v : K → Fin 4 → K) (hv : ∀ y, v y = Function.update (v 0) i y) (y : K) :
    eval (v y) q = eval (v 0) q + y * (eval (v 1) q - eval (v 0) q) := by
  have h := eval_update_affine hq i (v 0) y
  rw [slotSlope, ← hv y, ← hv 1, ← hv 0] at h
  rw [h]
  ring

/-- Bilinear interpolation of a multiaffine `q` in slots `0, 1`. -/
private theorem eval_bilin01 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (a b c d : K) : eval ![a, b, c, d] q = eval ![0, 0, c, d] q +
      (eval ![1, 0, c, d] q - eval ![0, 0, c, d] q) * a +
      (eval ![0, 1, c, d] q - eval ![0, 0, c, d] q +
        (eval ![1, 1, c, d] q - eval ![1, 0, c, d] q - eval ![0, 1, c, d] q +
          eval ![0, 0, c, d] q) * a) * b := by
  rw [biaffine_interp (g := fun a b ↦ eval ![a, b, c, d] q)
    (fun m n ↦ x2_slot_interp hq 0 (fun y ↦ ![y, n, c, d])
      (fun y ↦ by funext j; fin_cases j <;> rfl) m)
    (fun m n ↦ x2_slot_interp hq 1 (fun y ↦ ![m, y, c, d])
      (fun y ↦ by funext j; fin_cases j <;> rfl) n) a b]
  ring

/-- Bilinear interpolation of a multiaffine `q` in slots `0, 2`. -/
private theorem eval_bilin02 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (a b c d : K) : eval ![a, b, c, d] q = eval ![0, b, 0, d] q +
      (eval ![1, b, 0, d] q - eval ![0, b, 0, d] q) * a +
      (eval ![0, b, 1, d] q - eval ![0, b, 0, d] q +
        (eval ![1, b, 1, d] q - eval ![1, b, 0, d] q - eval ![0, b, 1, d] q +
          eval ![0, b, 0, d] q) * a) * c := by
  rw [biaffine_interp (g := fun a c ↦ eval ![a, b, c, d] q)
    (fun m n ↦ x2_slot_interp hq 0 (fun y ↦ ![y, b, n, d])
      (fun y ↦ by funext j; fin_cases j <;> rfl) m)
    (fun m n ↦ x2_slot_interp hq 2 (fun y ↦ ![m, b, y, d])
      (fun y ↦ by funext j; fin_cases j <;> rfl) n) a c]
  ring

/-- A nondegenerate bilinear form takes a nonzero value. -/
private theorem bilin_exists_ne_zero {m₀₀ m₀₁ m₁₀ m₁₁ : K} (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0) :
    ∃ a' b' : K, m₀₀ + m₀₁ * a' + (m₁₀ + m₁₁ * a') * b' ≠ 0 := by
  by_cases h0 : m₀₀ = 0
  · refine ⟨1, 0, ?_⟩
    intro h
    apply hδ
    have : m₀₁ = 0 := by linear_combination h - h0
    rw [h0, this]
    ring
  · exact ⟨0, 0, by simpa using h0⟩

/-- If `C μ · q = R · M` with `μ ≠ 0`, `q` irreducible and `M = m(X_i, X_j)` a bilinear form
with a zero, then `q` involves only `X_i, X_j`. -/
private theorem not_mem_vars_of_bilin_factor {q R : MvPolynomial (Fin 4) K} (hirr : Irreducible q)
    {i j k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) {m₀₀ m₀₁ m₁₀ m₁₁ μ : K} (hμ : μ ≠ 0)
    (h : C μ * q = R * (C m₀₀ + C m₀₁ * X i + (C m₁₀ + C m₁₁ * X i) * X j))
    (hz : ∃ x : Fin 4 → K, eval x (C m₀₀ + C m₀₁ * X i + (C m₁₀ + C m₁₁ * X i) * X j) = 0) :
    k ∉ q.vars := by
  set M : MvPolynomial (Fin 4) K := C m₀₀ + C m₀₁ * X i + (C m₁₀ + C m₁₁ * X i) * X j with hM
  have hq : q = (C μ⁻¹ * R) * M := by
    rw [mul_assoc, ← h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ, C_1, one_mul]
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    rw [hr] at hq
    have hs : q ∈ supported K ({i, j} : Set (Fin 4)) := by
      have hi : (X i : MvPolynomial (Fin 4) K) ∈ supported K ({i, j} : Set (Fin 4)) :=
        X_mem_supported.2 (by simp)
      have hj : (X j : MvPolynomial (Fin 4) K) ∈ supported K ({i, j} : Set (Fin 4)) :=
        X_mem_supported.2 (by simp)
      have hC : ∀ t : K, (C t : MvPolynomial (Fin 4) K) ∈ supported K ({i, j} : Set (Fin 4)) :=
        fun t ↦ (supported K _).algebraMap_mem t
      rw [hq, hM]
      exact Subalgebra.mul_mem _ (hC r) (Subalgebra.add_mem _ (Subalgebra.add_mem _ (hC _)
        (Subalgebra.mul_mem _ (hC _) hi)) (Subalgebra.mul_mem _ (Subalgebra.add_mem _ (hC _)
        (Subalgebra.mul_mem _ (hC _) hi)) hj))
    intro hk
    have := (mem_supported.1 hs) hk
    simp [hki, hkj] at this
  · obtain ⟨x, hx⟩ := hz
    have := hu.map (eval x)
    rw [hx] at this
    exact absurd this not_isUnit_zero

/-- **Graph vanishing in slots `0, 1`.** If an irreducible multiaffine `q` vanishes on
`{(a, τ(a), c, d)}` for infinitely many `a`, with `τ` the root of a nondegenerate bilinear form,
then `q` does not involve `X₂`. Project-local (CAC split slices). -/
theorem graph01_vanish_not_mem_vars [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) {m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    (h : Set.Infinite {a : K | m₁₀ + m₁₁ * a ≠ 0 ∧
      ∀ c d : K, eval ![a, -(m₀₀ + m₀₁ * a) / (m₁₀ + m₁₁ * a), c, d] q = 0}) :
    (2 : Fin 4) ∉ q.vars := by
  have hprop : ∀ a b a' b' c d : K, eval ![a, b, c, d] q *
      (m₀₀ + m₀₁ * a' + (m₁₀ + m₁₁ * a') * b') =
      eval ![a', b', c, d] q * (m₀₀ + m₀₁ * a + (m₁₀ + m₁₁ * a) * b) := by
    intro a b a' b' c d
    rw [eval_bilin01 hq a b c d, eval_bilin01 hq a' b' c d]
    apply bilin_eq_smul_of_graph hδ
    refine h.mono fun x hx ↦ ?_
    obtain ⟨hx, hv⟩ := hx
    refine ⟨hx, ?_⟩
    rw [← eval_bilin01 hq]
    exact hv c d
  obtain ⟨a', b', hμ⟩ := bilin_exists_ne_zero hδ
  obtain ⟨a₁, ha₁, -⟩ := h.nonempty
  refine not_mem_vars_of_bilin_factor (R := aeval ![C a', C b', X 2, X 3] q) hirr
    (i := 0) (j := 1) (m₀₀ := m₀₀) (m₀₁ := m₀₁) (m₁₀ := m₁₀) (m₁₁ := m₁₁)
    (by decide) (by decide) hμ ?_
    ⟨![a₁, -(m₀₀ + m₀₁ * a₁) / (m₁₀ + m₁₁ * a₁), 0, 0], ?_⟩
  · refine MvPolynomial.funext fun x ↦ ?_
    have hx : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    have hR : (fun i ↦ eval x (![C a', C b', X 2, X 3] i)) = ![a', b', x 2, x 3] := by
      funext j; fin_cases j <;> simp
    simp only [map_mul, map_add, eval_C, eval_X, x2_eval_aeval, hR]
    conv_lhs => rw [hx]
    linear_combination hprop (x 0) (x 1) a' b' (x 2) (x 3)
  · simp only [map_mul, map_add, eval_C, eval_X]
    simp
    linear_combination mul_div_cancel₀ (-(m₀₀ + m₀₁ * a₁)) ha₁

/-- **Graph vanishing in slots `0, 2`.** The analogue of `graph01_vanish_not_mem_vars`:
vanishing on `{(a, b, τ(a), d)}` for infinitely many `a` forces `X₁ ∉ vars q`.
Project-local (CAC split slices). -/
theorem graph02_vanish_not_mem_vars [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) {m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    (h : Set.Infinite {a : K | m₁₀ + m₁₁ * a ≠ 0 ∧
      ∀ b d : K, eval ![a, b, -(m₀₀ + m₀₁ * a) / (m₁₀ + m₁₁ * a), d] q = 0}) :
    (1 : Fin 4) ∉ q.vars := by
  have hprop : ∀ a c a' c' b d : K, eval ![a, b, c, d] q *
      (m₀₀ + m₀₁ * a' + (m₁₀ + m₁₁ * a') * c') =
      eval ![a', b, c', d] q * (m₀₀ + m₀₁ * a + (m₁₀ + m₁₁ * a) * c) := by
    intro a c a' c' b d
    rw [eval_bilin02 hq a b c d, eval_bilin02 hq a' b c' d]
    apply bilin_eq_smul_of_graph hδ
    refine h.mono fun x hx ↦ ?_
    obtain ⟨hx, hv⟩ := hx
    refine ⟨hx, ?_⟩
    rw [← eval_bilin02 hq]
    exact hv b d
  obtain ⟨a', c', hμ⟩ := bilin_exists_ne_zero hδ
  obtain ⟨a₁, ha₁, -⟩ := h.nonempty
  refine not_mem_vars_of_bilin_factor (R := aeval ![C a', X 1, C c', X 3] q) hirr
    (i := 0) (j := 2) (m₀₀ := m₀₀) (m₀₁ := m₀₁) (m₁₀ := m₁₀) (m₁₁ := m₁₁)
    (by decide) (by decide) hμ ?_
    ⟨![a₁, 0, -(m₀₀ + m₀₁ * a₁) / (m₁₀ + m₁₁ * a₁), 0], ?_⟩
  · refine MvPolynomial.funext fun x ↦ ?_
    have hx : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
    have hR : (fun i ↦ eval x (![C a', X 1, C c', X 3] i)) = ![a', x 1, c', x 3] := by
      funext j; fin_cases j <;> simp
    simp only [map_mul, map_add, eval_C, eval_X, x2_eval_aeval, hR]
    conv_lhs => rw [hx]
    linear_combination hprop (x 0) (x 2) a' c' (x 1) (x 3)
  · simp only [map_mul, map_add, eval_C, eval_X]
    simp
    linear_combination mul_div_cancel₀ (-(m₀₀ + m₀₁ * a₁)) ha₁

/-! ## Finiteness and pencil helpers -/

/-- An affine function with infinitely many zeros vanishes. -/
private theorem affine_eq_zero_of_infinite {f : K → K} (hf : ∀ y, f y = f 0 + y * (f 1 - f 0))
    (h : Set.Infinite {y | f y = 0}) (y : K) : f y = 0 := by
  obtain ⟨c0, c1, -⟩ := quad_coeffs_eq_zero (c₀ := f 0) (c₁ := f 1 - f 0) (c₂ := 0) <| by
    refine h.mono fun x hx ↦ ?_
    have hx' : f x = 0 := hx
    show _ = _
    linear_combination hx' - hf x
  linear_combination hf y + c0 + y * c1

/-- A difference of products of affine functions with infinitely many zeros vanishes. -/
private theorem prod_affine_eq_of_infinite {f₁ f₂ f₃ f₄ : K → K}
    (h₁ : ∀ y, f₁ y = f₁ 0 + y * (f₁ 1 - f₁ 0)) (h₂ : ∀ y, f₂ y = f₂ 0 + y * (f₂ 1 - f₂ 0))
    (h₃ : ∀ y, f₃ y = f₃ 0 + y * (f₃ 1 - f₃ 0)) (h₄ : ∀ y, f₄ y = f₄ 0 + y * (f₄ 1 - f₄ 0))
    (h : Set.Infinite {y | f₁ y * f₂ y = f₃ y * f₄ y}) (y : K) : f₁ y * f₂ y = f₃ y * f₄ y := by
  obtain ⟨c0, c1, c2⟩ := quad_coeffs_eq_zero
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
private theorem affine_zero_finite {u v : K} (h : u ≠ 0 ∨ v ≠ 0) :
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
private theorem mobRoot_injOn {m₀₀ m₀₁ m₁₀ m₁₁ : K} (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0) :
    Set.InjOn (fun c ↦ -(m₀₀ + m₀₁ * c) / (m₁₀ + m₁₁ * c)) {c | m₁₀ + m₁₁ * c ≠ 0} := by
  intro x hx y hy hxy
  have hx' : m₁₀ + m₁₁ * x ≠ 0 := hx
  have hy' : m₁₀ + m₁₁ * y ≠ 0 := hy
  simp only [div_eq_div_iff hx' hy'] at hxy
  have : (m₀₀ * m₁₁ - m₀₁ * m₁₀) * (x - y) = 0 := by linear_combination hxy
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hδ)

/-- The corner determinant `q4OppDet q Y Z` is quadratic in `Y`. -/
private theorem oppDet_Y_of_infinite {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {Z : K} (h : Set.Infinite {Y | q4OppDet q Y Z = 0}) (Y : K) : q4OppDet q Y Z = 0 := by
  have hi : ∀ a d y, eval ![a, y, Z, d] q =
      eval ![a, 0, Z, d] q + y * (eval ![a, 1, Z, d] q - eval ![a, 0, Z, d] q) := fun a d y ↦
    x2_slot_interp hq 1 (fun y ↦ ![a, y, Z, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) y
  have := prod_affine_eq_of_infinite (f₁ := fun y ↦ eval ![1, y, Z, 0] q)
    (f₂ := fun y ↦ eval ![0, y, Z, 1] q) (f₃ := fun y ↦ eval ![0, y, Z, 0] q)
    (f₄ := fun y ↦ eval ![1, y, Z, 1] q) (hi 1 0) (hi 0 1) (hi 0 0) (hi 1 1)
    (h.mono fun y hy ↦ sub_eq_zero.1 hy) Y
  exact sub_eq_zero.2 this

/-- The corner determinant `q4OppDet q Y Z` is quadratic in `Z`. -/
private theorem oppDet_Z_of_infinite {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {Y : K} (h : Set.Infinite {Z | q4OppDet q Y Z = 0}) (Z : K) : q4OppDet q Y Z = 0 := by
  have hi : ∀ a d z, eval ![a, Y, z, d] q =
      eval ![a, Y, 0, d] q + z * (eval ![a, Y, 1, d] q - eval ![a, Y, 0, d] q) := fun a d z ↦
    x2_slot_interp hq 2 (fun z ↦ ![a, Y, z, d]) (fun z ↦ by funext j; fin_cases j <;> rfl) z
  have := prod_affine_eq_of_infinite (f₁ := fun z ↦ eval ![1, Y, z, 0] q)
    (f₂ := fun z ↦ eval ![0, Y, z, 1] q) (f₃ := fun z ↦ eval ![0, Y, z, 0] q)
    (f₄ := fun z ↦ eval ![1, Y, z, 1] q) (hi 1 0) (hi 0 1) (hi 0 0) (hi 1 1)
    (h.mono fun z hz ↦ sub_eq_zero.1 hz) Z
  exact sub_eq_zero.2 this

/-- If `q4OppDet q` vanishes identically, the corner determinant polynomial is zero. -/
private theorem cornerDetPoly_eq_zero_of_oppDet {q : MvPolynomial (Fin 4) K} [Infinite K]
    (h : ∀ Y Z, q4OppDet q Y Z = 0) : cornerDetPoly q 0 3 = 0 :=
  MvPolynomial.funext fun x ↦ by rw [eval_cornerDetPoly_zero_three, h, map_zero]

/-- Only finitely many rows `Y` and columns `Z` of the corner determinant vanish identically. -/
private theorem oppDet_bad_finite [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (h0 : (0 : Fin 4) ∈ q.vars)
    (h3 : (3 : Fin 4) ∈ q.vars) :
    Set.Finite {Y | ∀ Z, q4OppDet q Y Z = 0} ∧ Set.Finite {Z | ∀ Y, q4OppDet q Y Z = 0} := by
  have hD := cornerDetPoly_ne_zero_of_irreducible hq hirr (s := 0) (t := 3) (by decide) h0 h3
  constructor
  · by_contra hinf
    exact hD (cornerDetPoly_eq_zero_of_oppDet fun Y Z ↦
      oppDet_Y_of_infinite hq ((Set.not_finite.1 hinf).mono (s := {Y : K | ∀ Z, q4OppDet q Y Z = 0})
        fun ⦃Y⦄ (hY : ∀ Z, q4OppDet q Y Z = 0) ↦ hY Z) Y)
  · by_contra hinf
    exact hD (cornerDetPoly_eq_zero_of_oppDet fun Y Z ↦
      oppDet_Z_of_infinite hq ((Set.not_finite.1 hinf).mono (s := {Z : K | ∀ Y, q4OppDet q Y Z = 0})
        fun ⦃Z⦄ (hZ : ∀ Y, q4OppDet q Y Z = 0) ↦ hZ Y) Z)

/-- **Pencil step.** If `g(t) s(x₂) = g(x₂) s(t)` for infinitely many `t`, where
`g(t) = q(t, Y, Z, 0)` and `s(t)` is the last slope at `(t, Y, Z)`, then the corner determinant
vanishes at `(Y, Z)` or `q(x₂, Y, Z, ·) ≡ 0`. -/
private theorem pencil_oppDet {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {x₂ Y Z : K}
    (h : Set.Infinite {t : K | eval ![t, Y, Z, 0] q * q4Slope q x₂ Y Z =
      eval ![x₂, Y, Z, 0] q * q4Slope q t Y Z}) :
    q4OppDet q Y Z = 0 ∨ ∀ d, eval ![x₂, Y, Z, d] q = 0 := by
  have i0 : ∀ d y, eval ![y, Y, Z, d] q =
      eval ![0, Y, Z, d] q + y * (eval ![1, Y, Z, d] q - eval ![0, Y, Z, d] q) := fun d y ↦
    x2_slot_interp hq 0 (fun y ↦ ![y, Y, Z, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) y
  have hF := affine_eq_zero_of_infinite (f := fun t ↦ eval ![t, Y, Z, 0] q * q4Slope q x₂ Y Z -
    eval ![x₂, Y, Z, 0] q * q4Slope q t Y Z) (fun y ↦ by
      simp only [q4Slope]
      rw [i0 0 y, i0 1 y]
      ring) (h.mono fun t ht ↦ sub_eq_zero.2 ht)
  have F0 := sub_eq_zero.1 (hF 0)
  have F1 := sub_eq_zero.1 (hF 1)
  simp only [q4Slope] at F0 F1
  by_cases hD : q4OppDet q Y Z = 0
  · exact Or.inl hD
  · right
    have hs : q4Slope q x₂ Y Z * q4OppDet q Y Z = 0 := by
      rw [q4OppDet, q4Slope]
      linear_combination (eval ![0, Y, Z, 1] q - eval ![0, Y, Z, 0] q) * F1 -
        (eval ![1, Y, Z, 1] q - eval ![1, Y, Z, 0] q) * F0
    have hg : eval ![x₂, Y, Z, 0] q * q4OppDet q Y Z = 0 := by
      rw [q4OppDet]
      linear_combination eval ![0, Y, Z, 0] q * F1 - eval ![1, Y, Z, 0] q * F0
    have hs0 := (mul_eq_zero.1 hs).resolve_right hD
    have hg0 := (mul_eq_zero.1 hg).resolve_right hD
    intro d
    rw [x2_slot_interp hq 3 (fun y ↦ ![x₂, Y, Z, y]) (fun y ↦ by funext j; fin_cases j <;> rfl) d]
    rw [q4Slope] at hs0
    linear_combination hg0 + d * hs0

/-- A nondegenerate bilinear form has a nonzero `d`-slope `m₁₀ + m₁₁ c`. -/
private theorem slope_ne_zero_of_det {m₀₀ m₀₁ m₁₀ m₁₁ : K} (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0) :
    m₁₀ ≠ 0 ∨ m₁₁ ≠ 0 := by
  by_cases h : m₁₀ = 0
  · exact Or.inr fun h' ↦ hδ (by rw [h, h']; ring)
  · exact Or.inl h

/-- The bad-parameter set `{x : e(x) ≠ 0 ∧ τ(x) ∈ B}` is finite when `B` is. -/
private theorem mobRoot_preimage_finite {m₀₀ m₀₁ m₁₀ m₁₁ : K} (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    {B : Set K} (hB : B.Finite) :
    Set.Finite {x | m₁₀ + m₁₁ * x ≠ 0 ∧ -(m₀₀ + m₀₁ * x) / (m₁₀ + m₁₁ * x) ∈ B} :=
  Set.Finite.of_finite_image (f := fun c ↦ -(m₀₀ + m₀₁ * c) / (m₁₀ + m₁₁ * c))
    (hB.subset (by rintro _ ⟨x, ⟨-, hx⟩, rfl⟩; exact hx))
    ((mobRoot_injOn hδ).mono fun x hx ↦ hx.1)

/-- The good parameters `{ℓ(x) ≠ 0, e(x) ≠ 0, τ(x) ∉ B}` form an infinite set. -/
private theorem good_infinite [Infinite K] {l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K} (hl : l₀ ≠ 0 ∨ l₁ ≠ 0)
    (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0) {B : Set K} (hB : B.Finite) :
    Set.Infinite {x | l₀ + l₁ * x ≠ 0 ∧ m₁₀ + m₁₁ * x ≠ 0 ∧
      -(m₀₀ + m₀₁ * x) / (m₁₀ + m₁₁ * x) ∉ B} := by
  have he := slope_ne_zero_of_det hδ
  refine (((affine_zero_finite hl).union (affine_zero_finite he)).union
    (mobRoot_preimage_finite hδ hB)).infinite_compl.mono fun x hx ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  exact ⟨h1, h2, fun hb ↦ h3 ⟨h2, hb⟩⟩

/-- The image `τ({e ≠ 0})` is infinite. -/
private theorem mobRoot_image_infinite [Infinite K] {m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0) :
    Set.Infinite ((fun c ↦ -(m₀₀ + m₀₁ * c) / (m₁₀ + m₁₁ * c)) '' {c | m₁₀ + m₁₁ * c ≠ 0}) := by
  have he := slope_ne_zero_of_det hδ
  exact Set.Infinite.image (mobRoot_injOn hδ) (affine_zero_finite he).infinite_compl

/-! ## The two exclusions -/

/-- **No `b`-split slice with nondegenerate cofactor.** An irreducible multiaffine `q` involving
all four variables, with consistent single system, has no slice
`q(a₀, b, c, d) = (l₀ + l₁ b)(m₀₀ + m₀₁ c + (m₁₀ + m₁₁ c) d)` with `(l₀, l₁) ≠ 0` and
`m₀₀ m₁₁ - m₀₁ m₁₀ ≠ 0`. Finite `a₀` only. Project-local (CAC split-slice exclusion). -/
theorem not_single_consistent_of_bSplit [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hl : l₀ ≠ 0 ∨ l₁ ≠ 0) (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q =
      (l₀ + l₁ * b) * (m₀₀ + m₀₁ * c + (m₁₀ + m₁₁ * c) * d)) : False := by
  have hslope : ∀ b c, q4Slope q a₀ b c = (l₀ + l₁ * b) * (m₁₀ + m₁₁ * c) := fun b c ↦ by
    rw [q4Slope, hs, hs]; ring
  have hsolve : ∀ b c, l₀ + l₁ * b ≠ 0 →
      q4Solve q a₀ b c = -(m₀₀ + m₀₁ * c) / (m₁₀ + m₁₁ * c) := fun b c hb ↦ by
    rw [q4Solve, hslope, hs, mul_zero, add_zero, ← mul_neg, mul_div_mul_left _ _ hb]
  obtain ⟨hbadY, -⟩ := oppDet_bad_finite hq hirr (hv 0) (hv 3)
  have hℓ := (affine_zero_finite hl).infinite_compl
  -- the pencil alternative (⋆)
  have star : ∀ x₂ x₃, l₀ + l₁ * x₂ ≠ 0 → m₁₀ + m₁₁ * x₂ ≠ 0 → m₁₀ + m₁₁ * x₃ ≠ 0 →
      q4OppDet q (-(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂))
        (-(m₀₀ + m₀₁ * x₃) / (m₁₀ + m₁₁ * x₃)) = 0 ∨
      ∀ d, eval ![x₂, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂),
        -(m₀₀ + m₀₁ * x₃) / (m₁₀ + m₁₁ * x₃), d] q = 0 := by
    intro x₂ x₃ hl2 he2 he3
    refine pencil_oppDet hq (hℓ.mono fun t ht ↦ ?_)
    have ht' : l₀ + l₁ * t ≠ 0 := ht
    have k1 : q4Slope q a₀ t x₂ ≠ 0 := by rw [hslope]; exact mul_ne_zero ht' he2
    have k2 : q4Slope q a₀ x₂ x₃ ≠ 0 := by rw [hslope]; exact mul_ne_zero hl2 he3
    have k3 : q4Slope q a₀ t x₃ ≠ 0 := by rw [hslope]; exact mul_ne_zero ht' he3
    have key : eval ![t, q4Solve q a₀ t x₂, q4Solve q a₀ t x₃, 0] q *
        q4Slope q x₂ (q4Solve q a₀ t x₂) (q4Solve q a₀ x₂ x₃) =
        eval ![x₂, q4Solve q a₀ t x₂, q4Solve q a₀ x₂ x₃, 0] q *
        q4Slope q t (q4Solve q a₀ t x₂) (q4Solve q a₀ t x₃) :=
      single_cross_BC_of_consistent (p := ![a₀, t, x₂, x₃]) hq hc k1 k2 k3
    rw [hsolve t x₂ ht', hsolve t x₃ ht', hsolve x₂ x₃ hl2] at key
    exact key
  refine graph01_vanish_not_mem_vars hq hirr hδ ((good_infinite hl hδ hbadY).mono ?_) (hv 2)
  rintro x₂ ⟨hl2, he2, hbad⟩
  refine ⟨he2, ?_⟩
  have hU : (fun c ↦ -(m₀₀ + m₀₁ * c) / (m₁₀ + m₁₁ * c)) '' {c | m₁₀ + m₁₁ * c ≠ 0} ⊆
      {Z | q4OppDet q (-(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂)) Z = 0} ∪
      {Z | ∀ d, eval ![x₂, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), Z, d] q = 0} := by
    rintro _ ⟨x₃, hx₃, rfl⟩
    exact star x₂ x₃ hl2 he2 hx₃
  rcases Set.infinite_union.1 ((mobRoot_image_infinite hδ).mono hU) with h1 | h2
  · exact absurd (oppDet_Z_of_infinite hq h1) hbad
  · intro c d
    exact affine_eq_zero_of_infinite
      (f := fun Z ↦ eval ![x₂, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), Z, d] q)
      (fun z ↦ x2_slot_interp hq 2 (fun z ↦ ![x₂, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), z, d])
        (fun z ↦ by funext j; fin_cases j <;> rfl) z)
      (h2.mono (s := {Z : K | ∀ d,
        eval ![x₂, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), Z, d] q = 0}) fun ⦃Z⦄ (hZ : ∀ d, eval ![x₂, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), Z, d] q = 0) ↦
        hZ d) c

/-- **No `c`-split slice with nondegenerate cofactor.** An irreducible multiaffine `q` involving
all four variables, with consistent single system, has no slice
`q(a₀, b, c, d) = (l₀ + l₁ c)(m₀₀ + m₀₁ b + (m₁₀ + m₁₁ b) d)` with `(l₀, l₁) ≠ 0` and
`m₀₀ m₁₁ - m₀₁ m₁₀ ≠ 0`. Finite `a₀` only. Project-local (CAC split-slice exclusion). -/
theorem not_single_consistent_of_cSplit [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ l₀ l₁ m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hl : l₀ ≠ 0 ∨ l₁ ≠ 0) (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q =
      (l₀ + l₁ * c) * (m₀₀ + m₀₁ * b + (m₁₀ + m₁₁ * b) * d)) : False := by
  have hslope : ∀ b c, q4Slope q a₀ b c = (l₀ + l₁ * c) * (m₁₀ + m₁₁ * b) := fun b c ↦ by
    rw [q4Slope, hs, hs]; ring
  have hsolve : ∀ b c, l₀ + l₁ * c ≠ 0 →
      q4Solve q a₀ b c = -(m₀₀ + m₀₁ * b) / (m₁₀ + m₁₁ * b) := fun b c hb ↦ by
    rw [q4Solve, hslope, hs, mul_zero, add_zero, ← mul_neg, mul_div_mul_left _ _ hb]
  obtain ⟨-, hbadZ⟩ := oppDet_bad_finite hq hirr (hv 0) (hv 3)
  have hℓ := (affine_zero_finite hl).infinite_compl
  -- the pencil alternative, with the roles of rows and columns exchanged
  have star : ∀ x₁ x₂, m₁₀ + m₁₁ * x₁ ≠ 0 → l₀ + l₁ * x₂ ≠ 0 → m₁₀ + m₁₁ * x₂ ≠ 0 →
      q4OppDet q (-(m₀₀ + m₀₁ * x₁) / (m₁₀ + m₁₁ * x₁))
        (-(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂)) = 0 ∨
      ∀ d, eval ![x₂, -(m₀₀ + m₀₁ * x₁) / (m₁₀ + m₁₁ * x₁),
        -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), d] q = 0 := by
    intro x₁ x₂ he1 hl2 he2
    refine pencil_oppDet hq (hℓ.mono fun t ht ↦ ?_)
    have ht' : l₀ + l₁ * t ≠ 0 := ht
    have k1 : q4Slope q a₀ x₁ x₂ ≠ 0 := by rw [hslope]; exact mul_ne_zero hl2 he1
    have k2 : q4Slope q a₀ x₂ t ≠ 0 := by rw [hslope]; exact mul_ne_zero ht' he2
    have k3 : q4Slope q a₀ x₁ t ≠ 0 := by rw [hslope]; exact mul_ne_zero ht' he1
    have key : eval ![t, q4Solve q a₀ x₁ t, q4Solve q a₀ x₂ t, 0] q *
        q4Slope q x₂ (q4Solve q a₀ x₁ x₂) (q4Solve q a₀ x₂ t) =
        eval ![x₂, q4Solve q a₀ x₁ x₂, q4Solve q a₀ x₂ t, 0] q *
        q4Slope q t (q4Solve q a₀ x₁ t) (q4Solve q a₀ x₂ t) :=
      single_cross_AC_of_consistent (p := ![a₀, x₁, x₂, t]) hq hc k1 k2 k3
    rw [hsolve x₁ t ht', hsolve x₂ t ht', hsolve x₁ x₂ hl2] at key
    exact key
  refine graph02_vanish_not_mem_vars hq hirr hδ ((good_infinite hl hδ hbadZ).mono ?_) (hv 1)
  rintro x₂ ⟨hl2, he2, hbad⟩
  refine ⟨he2, ?_⟩
  have hU : (fun c ↦ -(m₀₀ + m₀₁ * c) / (m₁₀ + m₁₁ * c)) '' {c | m₁₀ + m₁₁ * c ≠ 0} ⊆
      {Y | q4OppDet q Y (-(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂)) = 0} ∪
      {Y | ∀ d, eval ![x₂, Y, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), d] q = 0} := by
    rintro _ ⟨x₁, hx₁, rfl⟩
    exact star x₁ x₂ hx₁ hl2 he2
  rcases Set.infinite_union.1 ((mobRoot_image_infinite hδ).mono hU) with h1 | h2
  · exact absurd (oppDet_Y_of_infinite hq h1) hbad
  · intro b d
    exact affine_eq_zero_of_infinite
      (f := fun Y ↦ eval ![x₂, Y, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), d] q)
      (fun y ↦ x2_slot_interp hq 1 (fun y ↦ ![x₂, y, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), d])
        (fun y ↦ by funext j; fin_cases j <;> rfl) y)
      (h2.mono (s := {Y : K | ∀ d,
        eval ![x₂, Y, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), d] q = 0}) fun ⦃Y⦄ (hY : ∀ d, eval ![x₂, Y, -(m₀₀ + m₀₁ * x₂) / (m₁₀ + m₁₁ * x₂), d] q = 0) ↦
        hY d) b

end

end IntegrableSystems.CubeType
