module

public import IntegrableSystems.Classification.O2Face.FaceDefs
public import IntegrableSystems.Classification.CubeTypeQuarticBinomialDecl

/-!
# O2-F: 8-Face and Mixed-Support 4-Face Quartic Binomial Systems

We establish complete necessary-and-sufficient 4-cube consistency laws for:
1. **8-face same-support quartic binomials** (`binom8SameSystem i κL κU`) for all seven
   generically agreeing supports `i ∈ agreeingIndices = {4, 7, 9, 15, 22, 29, 33}`:
   `binom8Same_genericAgreeS_iff` gives the exact 3-equation multiplicative cocycle law
   `Binom8Cocycle i κL κU` on the 8 independent couplings `(κL 0..3, κU 0..3)` (a **5-dimensional
   torus** of consistent 8-face systems for every `i ∈ agreeingIndices`).
2. **Mixed-support 4-face quartic binomials** (3D Boll-type mixed-support systems combining
   distinct binomial supports — including mixing weight-6 and rigid supports — on one 4-cube):
   * `binom4_mixed_4_15_genericAgreeS_iff`: mixing `B_{0167}` (faces 0, 1) with `B_{1237}`
     (faces 2, 3) agrees iff `κ 3 ^ 2 = 1` (3 continuous parameters `κ 0, κ 1, κ 2`).
   * `binom4_mixed_4_29_genericAgreeS_iff`: mixing **weight-6 `B_{0167}`** (faces 0, 1) with
     **rigid `B_{2467}`** (faces 2, 3) agrees iff `κ 0 ^ 2 = 1 ∧ κ 2 ^ 2 = κ 3 ^ 2`.
   * `binom4_mixed_4_29_7_genericAgreeS_iff`: mixing **three distinct supports** `B_{0167}`
     (faces 0, 1), rigid `B_{2467}` (face 2), and weight-6 `B_{0257}` (face 3) agrees iff
     `κ 0 ^ 2 = 1 ∧ κ 1 ^ 2 = κ 3 ^ 2`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.QuarticBinomials
open IntegrableSystems.CubeType.O2Param

section Field

noncomputable section

variable {K : Type*} [Field K]

/-! ## General 8-face & 4-face quartic binomial systems -/

/-- General 8-face quartic binomial system placing `binomialPoly (sL ℓ) (κL ℓ)` on lower face `ℓ`
and `binomialPoly (sU i) (κU i)` on upper face `i`. -/
def binom8System (sL sU : Fin 4 → Fin 35) (κL κU : Fin 4 → K) : Face8System K where
  lower ℓ := evalP (binomialPoly (sL ℓ) (κL ℓ))
  upper i := evalP (binomialPoly (sU i) (κU i))

/-- 8-face same-support quartic binomial system with 8 independent couplings `κL, κU`. -/
def binom8SameSystem (i : Fin 35) (κL κU : Fin 4 → K) : Face8System K where
  lower ℓ := evalP (binomialPoly i (κL ℓ))
  upper k := evalP (binomialPoly i (κU k))

/-- 4-face opposite-equal quartic binomial system with per-face supports `s` and couplings `κ`. -/
def binom4System (s : Fin 4 → Fin 35) (κ : Fin 4 → K) : Face8System K :=
  face4System (fun ℓ ↦ evalP (binomialPoly (s ℓ) (κ ℓ)))

/-! ## Explicit closed-form `evalP`, `slope`, `solve` for the 7 agreeing supports -/

private theorem eval_bin4 (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 4 κ) f = f 0 * f 1 * f 6 * f 7 - κ * (f 2 * f 3 * f 4 * f 5) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem eval_bin7 (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 7 κ) f = f 0 * f 2 * f 5 * f 7 - κ * (f 1 * f 3 * f 4 * f 6) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem eval_bin9 (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 9 κ) f = f 0 * f 3 * f 4 * f 7 - κ * (f 1 * f 2 * f 5 * f 6) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem eval_bin15 (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 15 κ) f = f 1 * f 2 * f 3 * f 7 - κ * (f 0 * f 4 * f 5 * f 6) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem eval_bin22 (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 22 κ) f = f 1 * f 4 * f 5 * f 7 - κ * (f 0 * f 2 * f 3 * f 6) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem eval_bin29 (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 29 κ) f = f 2 * f 4 * f 6 * f 7 - κ * (f 0 * f 1 * f 3 * f 5) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem eval_bin33 (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly 33 κ) f = f 3 * f 5 * f 6 * f 7 - κ * (f 0 * f 1 * f 2 * f 4) := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem slope_bin4 (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 4 κ)) f = f 0 * f 1 * f 6 := by
  simp [slope, eval_bin4, update]

private theorem slope_bin7 (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 7 κ)) f = f 0 * f 2 * f 5 := by
  simp [slope, eval_bin7, update]

private theorem slope_bin9 (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 9 κ)) f = f 0 * f 3 * f 4 := by
  simp [slope, eval_bin9, update]

private theorem slope_bin15 (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 15 κ)) f = f 1 * f 2 * f 3 := by
  simp [slope, eval_bin15, update]

private theorem slope_bin22 (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 22 κ)) f = f 1 * f 4 * f 5 := by
  simp [slope, eval_bin22, update]

private theorem slope_bin29 (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 29 κ)) f = f 2 * f 4 * f 6 := by
  simp [slope, eval_bin29, update]

private theorem slope_bin33 (κ : K) (f : Fin 8 → K) :
    slope (evalP (binomialPoly 33 κ)) f = f 3 * f 5 * f 6 := by
  simp [slope, eval_bin33, update]

private theorem solve_bin4 (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 4 κ)) f = κ * (f 2 * f 3 * f 4 * f 5) / (f 0 * f 1 * f 6) := by
  rw [solve, slope_bin4, eval_bin4]; simp [update]

private theorem solve_bin7 (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 7 κ)) f = κ * (f 1 * f 3 * f 4 * f 6) / (f 0 * f 2 * f 5) := by
  rw [solve, slope_bin7, eval_bin7]; simp [update]

private theorem solve_bin9 (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 9 κ)) f = κ * (f 1 * f 2 * f 5 * f 6) / (f 0 * f 3 * f 4) := by
  rw [solve, slope_bin9, eval_bin9]; simp [update]

private theorem solve_bin15 (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 15 κ)) f = κ * (f 0 * f 4 * f 5 * f 6) / (f 1 * f 2 * f 3) := by
  rw [solve, slope_bin15, eval_bin15]; simp [update]

private theorem solve_bin22 (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 22 κ)) f = κ * (f 0 * f 2 * f 3 * f 6) / (f 1 * f 4 * f 5) := by
  rw [solve, slope_bin22, eval_bin22]; simp [update]

private theorem solve_bin29 (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 29 κ)) f = κ * (f 0 * f 1 * f 3 * f 5) / (f 2 * f 4 * f 6) := by
  rw [solve, slope_bin29, eval_bin29]; simp [update]

private theorem solve_bin33 (κ : K) (f : Fin 8 → K) :
    solve (evalP (binomialPoly 33 κ)) f = κ * (f 0 * f 1 * f 2 * f 4) / (f 3 * f 5 * f 6) := by
  rw [solve, slope_bin33, eval_bin33]; simp [update]

/-- The product of all 11 coordinate variables `∏ k : Fin 11, X k`. -/
private noncomputable def prodAll11 : MvPolynomial (Fin 11) K :=
  ∏ k : Fin 11, X k

private theorem prodAll11_ne_zero : (prodAll11 (K := K)) ≠ 0 := by
  unfold prodAll11
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ MvPolynomial.X_ne_zero k

private theorem forall_ne_zero_of_eval_prodAll11 {z : Fin 11 → K}
    (hz : eval z prodAll11 ≠ 0) : ∀ k : Fin 11, z k ≠ 0 := by
  unfold prodAll11 at hz
  rw [map_prod] at hz
  intro k
  simpa using Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ k)

private theorem exists_all_ne_zero_of_genericAgreeS [Infinite K] {S : Face8System K}
    (hGA : GenericAgreeS S) :
    ∃ z : Fin 11 → K, (∀ k : Fin 11, z k ≠ 0) ∧
      (initialOfCoords z).EightSlopeRegularS S ∧ (initialOfCoords z).AgreeS S := by
  obtain ⟨g, hg, hgz⟩ := hGA
  have hne : g * prodAll11 ≠ 0 := mul_ne_zero hg prodAll11_ne_zero
  have hex : ∃ z : Fin 11 → K, eval z (g * prodAll11) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (MvPolynomial.funext fun z ↦ by rw [hall z, map_zero])
  obtain ⟨z, hz⟩ := hex
  rw [map_mul] at hz
  exact ⟨z, forall_ne_zero_of_eval_prodAll11 (right_ne_zero_of_mul hz),
    (hgz z (left_ne_zero_of_mul hz)).1, (hgz z (left_ne_zero_of_mul hz)).2⟩

/-- Master ratio-to-iff reduction for any monomial `Face8System`: if on every nonzero initial point
`z`, `S` is 8-slope-regular, `topS 0 ≠ 0`, and `topS k = (n_k / d_k) * topS 0` with `d_k ≠ 0`,
then over any infinite field `GenericAgreeS S ↔ n₁ = d₁ ∧ n₂ = d₂ ∧ n₃ = d₃`. -/
private theorem genericAgreeS_iff_of_topRatios [Infinite K] {S : Face8System K}
    {n1 d1 n2 d2 n3 d3 : K} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0)
    (hreg : ∀ z : Fin 11 → K, (∀ k, z k ≠ 0) → (initialOfCoords z).EightSlopeRegularS S)
    (htop0 : ∀ z : Fin 11 → K, (∀ k, z k ≠ 0) → (initialOfCoords z).topS S 0 ≠ 0)
    (hrat : ∀ z : Fin 11 → K, (∀ k, z k ≠ 0) →
      (initialOfCoords z).topS S 1 = (n1 / d1) * (initialOfCoords z).topS S 0 ∧
      (initialOfCoords z).topS S 2 = (n2 / d2) * (initialOfCoords z).topS S 0 ∧
      (initialOfCoords z).topS S 3 = (n3 / d3) * (initialOfCoords z).topS S 0) :
    GenericAgreeS S ↔ n1 = d1 ∧ n2 = d2 ∧ n3 = d3 := by
  constructor
  · intro hGA
    obtain ⟨z, hz, -, h01, h02, h03⟩ := exists_all_ne_zero_of_genericAgreeS hGA
    have ht0 := htop0 z hz
    obtain ⟨r1, r2, r3⟩ := hrat z hz
    have eq_of : ∀ {n d : K}, d ≠ 0 → (initialOfCoords z).topS S 0 = (n / d) * (initialOfCoords z).topS S 0 →
        n = d := fun {n d} hd he ↦ by
      have h1 : n / d = 1 := by
        apply mul_right_cancel₀ ht0
        rw [one_mul]; exact he.symm
      rw [div_eq_one_iff_eq hd] at h1; exact h1
    exact ⟨eq_of hd1 (h01.trans r1), eq_of hd2 (h02.trans r2), eq_of hd3 (h03.trans r3)⟩
  · rintro ⟨e1, e2, e3⟩
    refine ⟨prodAll11, prodAll11_ne_zero, fun z hz ↦ ?_⟩
    have hzk := forall_ne_zero_of_eval_prodAll11 hz
    obtain ⟨r1, r2, r3⟩ := hrat z hzk
    refine ⟨hreg z hzk, ?_, ?_, ?_⟩
    · rw [r1, e1, div_self hd1, one_mul]
    · rw [r2, e2, div_self hd2, one_mul]
    · rw [r3, e3, div_self hd3, one_mul]

/-! ## Exact 8-face same-support quartic binomial cocycle theorem -/

/-- The exact 3-equation multiplicative cocycle law for an 8-face same-support quartic binomial
system on support `i ∈ agreeingIndices = {4, 7, 9, 15, 22, 29, 33}`. -/
def Binom8Cocycle (i : Fin 35) (κL κU : Fin 4 → K) : Prop :=
  if i = 4 then
    κL 2 * κU 1 = κL 3 * κU 0 ∧
    κL 2 ^ 2 * κU 2 = κL 1 * κL 3 * κU 0 ∧
    κL 2 ^ 2 * κU 3 = κL 0 * κL 3 * κU 0
  else if i = 7 then
    κL 3 * κU 1 = κL 2 * κU 0 ∧
    κL 1 * κL 3 * κU 2 = κL 2 ^ 2 * κU 0 ∧
    κL 1 ^ 2 * κL 3 * κU 3 = κL 0 * κL 2 ^ 2 * κU 0
  else if i = 9 then
    κL 3 * κU 1 = κL 2 * κU 0 ∧
    κL 3 * κU 2 = κL 1 * κU 0 ∧
    κL 0 * κL 3 * κU 3 = κL 1 ^ 2 * κU 0
  else if i = 15 then
    κL 3 * κU 1 = κL 2 * κU 0 ∧
    κL 3 * κU 2 = κL 1 * κU 0 ∧
    κL 3 * κU 3 = κL 0 * κU 0
  else if i = 22 then
    κL 3 * κU 1 = κL 2 * κU 0 ∧
    κL 1 * κL 3 * κU 2 = κL 2 ^ 2 * κU 0 ∧
    κL 0 * κL 3 * κU 3 = κL 2 ^ 2 * κU 0
  else if i = 29 then
    κL 2 * κU 1 = κL 3 * κU 0 ∧
    κL 2 ^ 2 * κU 2 = κL 1 * κL 3 * κU 0 ∧
    κL 0 * κL 2 ^ 2 * κU 3 = κL 1 ^ 2 * κL 3 * κU 0
  else if i = 33 then
    κL 2 * κU 1 = κL 3 * κU 0 ∧
    κL 1 * κU 2 = κL 3 * κU 0 ∧
    κL 1 ^ 2 * κU 3 = κL 0 * κL 3 * κU 0
  else False

/-- **8-face same-support quartic binomial iff theorem**: for every agreeing support
`i ∈ {4, 7, 9, 15, 22, 29, 33}` and all nonzero couplings `κL, κU : Fin 4 → K` over any infinite
field `K`, `GenericAgreeS (binom8SameSystem i κL κU) ↔ Binom8Cocycle i κL κU`.
In every case the consistent 8-face systems form a **5-dimensional torus** (free choice of
`κL 0..3` and `κU 0`). -/
theorem binom8Same_genericAgreeS_iff [Infinite K] {i : Fin 35} (hi : i ∈ agreeingIndices)
    {κL κU : Fin 4 → K} (hL : ∀ ℓ, κL ℓ ≠ 0) (hU : ∀ k, κU k ≠ 0) :
    GenericAgreeS (binom8SameSystem i κL κU) ↔ Binom8Cocycle i κL κU := by
  have hL0 := hL 0; have hL1 := hL 1; have hL2 := hL 2; have hL3 := hL 3
  have hU0 := hU 0; have hU1 := hU 1; have hU2 := hU 2; have hU3 := hU 3
  simp only [agreeingIndices, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- i = 4 ({0, 1, 6, 7})
    simp only [Binom8Cocycle, ite_true]
    refine genericAgreeS_iff_of_topRatios
      (mul_ne_zero hL3 hU0) (mul_ne_zero (mul_ne_zero hL1 hL3) hU0)
      (mul_ne_zero (mul_ne_zero hL0 hL3) hU0) ?_ ?_ ?_
    · intro z hz
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom8SameSystem, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin4, hz]
      · fin_cases k <;> simp [binom8SameSystem, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin4, solve_bin4,
          hL2, hL3, hz]
    · intro z hz
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, solve_bin4,
        hL0, hL1, hL2, hU0, hz]
    · intro z hz
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, Matrix.cons_val, solve_bin4]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩
  · -- i = 7 ({0, 2, 5, 7})
    simp only [Binom8Cocycle, show (7 : Fin 35) ≠ 4 by decide, ite_false, ite_true]
    refine genericAgreeS_iff_of_topRatios
      (mul_ne_zero hL2 hU0) (mul_ne_zero (pow_ne_zero 2 hL2) hU0)
      (mul_ne_zero (mul_ne_zero hL0 (pow_ne_zero 2 hL2)) hU0) ?_ ?_ ?_
    · intro z hz
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom8SameSystem, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin7, hz]
      · fin_cases k <;> simp [binom8SameSystem, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin7, solve_bin7,
          hL1, hL2, hz]
    · intro z hz
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, solve_bin7,
        hL0, hL1, hL2, hU0, hz]
    · intro z hz
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, Matrix.cons_val, solve_bin7]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩
  · -- i = 9 ({0, 3, 4, 7})
    simp only [Binom8Cocycle, show (9 : Fin 35) ≠ 4 by decide, show (9 : Fin 35) ≠ 7 by decide,
      ite_false, ite_true]
    refine genericAgreeS_iff_of_topRatios
      (mul_ne_zero hL2 hU0) (mul_ne_zero hL1 hU0)
      (mul_ne_zero (pow_ne_zero 2 hL1) hU0) ?_ ?_ ?_
    · intro z hz
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom8SameSystem, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin9, hz, ]
      · fin_cases k <;> simp [binom8SameSystem, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin9, solve_bin9,
          hL0, hL1, hz]
    · intro z hz
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, solve_bin9,
        hL0, hL1, hL2, hU0, hz]
    · intro z hz
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, Matrix.cons_val, solve_bin9]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩
  · -- i = 15 ({1, 2, 3, 7})
    simp only [Binom8Cocycle, show (15 : Fin 35) ≠ 4 by decide, show (15 : Fin 35) ≠ 7 by decide,
      show (15 : Fin 35) ≠ 9 by decide, ite_false, ite_true]
    refine genericAgreeS_iff_of_topRatios
      (mul_ne_zero hL2 hU0) (mul_ne_zero hL1 hU0) (mul_ne_zero hL0 hU0) ?_ ?_ ?_
    · intro z hz
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom8SameSystem, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin15, hz, ]
      · fin_cases k <;> simp [binom8SameSystem, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin15, solve_bin15,
          hz]
    · intro z hz
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, solve_bin15,
        hL0, hL1, hL2, hU0, hz]
    · intro z hz
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, Matrix.cons_val, solve_bin15]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩
  · -- i = 22 ({1, 4, 5, 7})
    simp only [Binom8Cocycle, show (22 : Fin 35) ≠ 4 by decide, show (22 : Fin 35) ≠ 7 by decide,
      show (22 : Fin 35) ≠ 9 by decide, show (22 : Fin 35) ≠ 15 by decide, ite_false, ite_true]
    refine genericAgreeS_iff_of_topRatios
      (mul_ne_zero hL2 hU0) (mul_ne_zero (pow_ne_zero 2 hL2) hU0)
      (mul_ne_zero (pow_ne_zero 2 hL2) hU0) ?_ ?_ ?_
    · intro z hz
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom8SameSystem, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin22, hz]
      · fin_cases k <;> simp [binom8SameSystem, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin22, solve_bin22,
          hL0, hL1, hL2, hz]
    · intro z hz
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, solve_bin22,
        hL0, hL1, hL2, hU0, hz]
    · intro z hz
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, Matrix.cons_val, solve_bin22]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩
  · -- i = 29 ({2, 4, 6, 7})
    simp only [Binom8Cocycle, show (29 : Fin 35) ≠ 4 by decide, show (29 : Fin 35) ≠ 7 by decide,
      show (29 : Fin 35) ≠ 9 by decide, show (29 : Fin 35) ≠ 15 by decide,
      show (29 : Fin 35) ≠ 22 by decide, ite_false, ite_true]
    refine genericAgreeS_iff_of_topRatios
      (mul_ne_zero hL3 hU0) (mul_ne_zero (mul_ne_zero hL1 hL3) hU0)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hL1) hL3) hU0) ?_ ?_ ?_
    · intro z hz
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom8SameSystem, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin29, hz]
      · fin_cases k <;> simp [binom8SameSystem, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin29, solve_bin29,
          hL0, hL1, hL2, hL3, hz]
    · intro z hz
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, solve_bin29,
        hL0, hL1, hL2, hU0, hz]
    · intro z hz
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, Matrix.cons_val, solve_bin29]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩
  · -- i = 33 ({3, 5, 6, 7})
    simp only [Binom8Cocycle, show (33 : Fin 35) ≠ 4 by decide, show (33 : Fin 35) ≠ 7 by decide,
      show (33 : Fin 35) ≠ 9 by decide, show (33 : Fin 35) ≠ 15 by decide,
      show (33 : Fin 35) ≠ 22 by decide, show (33 : Fin 35) ≠ 29 by decide, ite_false, ite_true]
    refine genericAgreeS_iff_of_topRatios
      (mul_ne_zero hL3 hU0) (mul_ne_zero hL3 hU0)
      (mul_ne_zero (mul_ne_zero hL0 hL3) hU0) ?_ ?_ ?_
    · intro z hz
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom8SameSystem, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin33, hz]
      · fin_cases k <;> simp [binom8SameSystem, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin33, solve_bin33,
          hL1, hL2, hL3, hz]
    · intro z hz
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, solve_bin33,
        hL0, hL1, hL2, hU0, hz]
    · intro z hz
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom8SameSystem, initialOfCoords, face, Matrix.cons_val, solve_bin33]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩

/-! ## Mixed-support 4-face quartic binomial systems (3D Boll-type!) -/

/-- **Mixed-support 4-face binomial `(B_{0167}, B_{0167}, B_{1237}, B_{1237})`**:
combines two inequivalent weight-6 supports on the 4-cube with 3 free continuous couplings
`κ 0, κ 1, κ 2 ≠ 0` and `κ 3 ^ 2 = 1`. -/
theorem binom4_mixed_4_15_genericAgreeS_iff [Infinite K] {κ : Fin 4 → K} (hκ : ∀ ℓ, κ ℓ ≠ 0) :
    GenericAgreeS (binom4System ![4, 4, 15, 15] κ) ↔ κ 3 ^ 2 = 1 := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3
  have hiff := genericAgreeS_iff_of_topRatios (S := binom4System ![4, 4, 15, 15] κ)
    (n1 := 1) (d1 := 1) (n2 := 1) (d2 := κ 3 ^ 2) (n3 := 1) (d3 := κ 3 ^ 2)
    one_ne_zero (pow_ne_zero 2 k3) (pow_ne_zero 2 k3)
    (fun z hz ↦ by
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom4System, face4System, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin4, slope_bin15, hz]
      · fin_cases k <;> simp [binom4System, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin4, slope_bin15,
          solve_bin4, solve_bin15, k3, hz])
    (fun z hz ↦ by
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom4System, face4System, oppFace, initialOfCoords, face, solve_bin4, solve_bin15,
        k0, k1, k2, k3, hz])
    (fun z hz ↦ by
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom4System, face4System, oppFace, initialOfCoords, face, Matrix.cons_val,
        solve_bin4, solve_bin15]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩)
  rw [hiff]
  constructor
  · rintro ⟨-, h, -⟩; exact h.symm
  · intro h; exact ⟨rfl, h.symm, h.symm⟩

/-- **Mixed weight-6 + rigid 4-face binomial `(B_{0167}, B_{0167}, B_{2467}, B_{2467})`**:
combines a weight-6 binomial (`i = 4`, modulus-bearing in `O2-pt`) with a rigid binomial (`i = 29`,
parameter-free in `O2-pt`) on the same 4-cube! -/
theorem binom4_mixed_4_29_genericAgreeS_iff [Infinite K] {κ : Fin 4 → K} (hκ : ∀ ℓ, κ ℓ ≠ 0) :
    GenericAgreeS (binom4System ![4, 4, 29, 29] κ) ↔ κ 0 ^ 2 = 1 ∧ κ 2 ^ 2 = κ 3 ^ 2 := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3
  have hiff := genericAgreeS_iff_of_topRatios (S := binom4System ![4, 4, 29, 29] κ)
    (n1 := κ 2 ^ 2) (d1 := κ 3 ^ 2)
    (n2 := κ 0 ^ 2 * κ 2 ^ 2) (d2 := κ 3 ^ 2)
    (n3 := κ 0 ^ 2 * κ 2 ^ 2) (d3 := κ 3 ^ 2)
    (pow_ne_zero 2 k3) (pow_ne_zero 2 k3) (pow_ne_zero 2 k3)
    (fun z hz ↦ by
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom4System, face4System, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin4, slope_bin29, hz]
      · fin_cases k <;> simp [binom4System, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin4, slope_bin29,
          solve_bin4, solve_bin29, k0, k2, k3, hz])
    (fun z hz ↦ by
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom4System, face4System, oppFace, initialOfCoords, face, solve_bin4, solve_bin29,
        k0, k1, k2, k3, hz])
    (fun z hz ↦ by
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom4System, face4System, oppFace, initialOfCoords, face, Matrix.cons_val,
        solve_bin4, solve_bin29]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩)
  rw [hiff]
  constructor
  · rintro ⟨h23, h023, -⟩
    refine ⟨?_, h23⟩
    have : κ 0 ^ 2 * κ 3 ^ 2 = 1 * κ 3 ^ 2 := by linear_combination h023 - κ 0 ^ 2 * h23
    exact mul_right_cancel₀ (pow_ne_zero 2 k3) this
  · rintro ⟨h0, h23⟩
    exact ⟨h23, by rw [h0, one_mul, h23], by rw [h0, one_mul, h23]⟩

/-- **Three-support mixed 4-face binomial `(B_{0167}, B_{0167}, B_{2467}, B_{0257})`**:
combines three distinct binomial supports (two weight-6 and one rigid) on a single 4-cube with
two continuous parameters `κ 1, κ 2 ≠ 0`! -/
theorem binom4_mixed_4_29_7_genericAgreeS_iff [Infinite K] {κ : Fin 4 → K} (hκ : ∀ ℓ, κ ℓ ≠ 0) :
    GenericAgreeS (binom4System ![4, 4, 29, 7] κ) ↔ κ 0 ^ 2 = 1 ∧ κ 1 ^ 2 = κ 3 ^ 2 := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3
  have hiff := genericAgreeS_iff_of_topRatios (S := binom4System ![4, 4, 29, 7] κ)
    (n1 := κ 1 ^ 2) (d1 := κ 0 ^ 2 * κ 3 ^ 2)
    (n2 := κ 1 ^ 2) (d2 := κ 3 ^ 2)
    (n3 := κ 1 ^ 2) (d3 := κ 3 ^ 2)
    (mul_ne_zero (pow_ne_zero 2 k0) (pow_ne_zero 2 k3)) (pow_ne_zero 2 k3) (pow_ne_zero 2 k3)
    (fun z hz ↦ by
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;> simp [binom4System, face4System, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, slope_bin4, slope_bin29, slope_bin7, hz]
      · fin_cases k <;> simp [binom4System, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_bin4, slope_bin29, slope_bin7,
          solve_bin4, solve_bin29, solve_bin7, k0, k1, k3, hz])
    (fun z hz ↦ by
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom4System, face4System, oppFace, initialOfCoords, face,
        solve_bin4, solve_bin29, solve_bin7, k0, k1, k2, k3, hz])
    (fun z hz ↦ by
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        binom4System, face4System, oppFace, initialOfCoords, face, Matrix.cons_val,
        solve_bin4, solve_bin29, solve_bin7]
      exact ⟨by field_simp [hz], by field_simp [hz], by field_simp [hz]⟩)
  rw [hiff]
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨?_, h2⟩
    have : κ 0 ^ 2 * κ 3 ^ 2 = 1 * κ 3 ^ 2 := by rw [one_mul, ← h1, h2]
    exact mul_right_cancel₀ (pow_ne_zero 2 k3) this
  · rintro ⟨h0, h13⟩
    exact ⟨by rw [h0, one_mul, h13], h13, h13⟩

end

end Field

end IntegrableSystems.CubeType.O2Face
