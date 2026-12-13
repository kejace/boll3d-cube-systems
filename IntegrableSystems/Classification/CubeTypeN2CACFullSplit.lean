module

public import IntegrableSystems.Classification.CubeTypeN2CACLeaves
public import IntegrableSystems.Classification.CubeTypeN2CACX2
public import IntegrableSystems.Classification.CubeTypeN2CACDiffLeaves
public import IntegrableSystems.Classification.CubeTypeN2CACT1Placement
public import IntegrableSystems.Classification.CubeTypeN2CACPairFree
public import IntegrableSystems.Classification.CubeTypeN2CACCover

/-!
# S3.N2-CAC (f): fully split slices — the B-pattern leaf and placements

Blueprint chapter `Classification_CubeTypeN2CACFullSplit`.

* `eq_zero_of_single_consistent_dLinear`: the B-pattern family `k + d F(b,c) + l abcd` is
  consistent only for `F = 0`.
* `constRoot_slot1_of_fullSplit_II`, `constRoot_slot2_of_fullSplit_II` (case II, `d₀ = 0`) and
  `constRoot_slot1_of_fullSplit_I`, `constRoot_slot2_of_fullSplit_I` (case I, `d₀ = ∞`): for a
  fully split slice at `a = 0` and the matching split opposite slice, the root of
  `q(a, 0, c, ·)` (resp. `q(a, b, 0, ·)`) is a constant point of `ℙ¹`.
* Case-I leaves in coefficient form: `cacLeaf_of_slice0_bc` (leaf A), `coeffs_caseI_inf_inf`
  and `cacLeaf_caseI_inf_inf` (leaf B), `not_single_consistent_caseI_fin_inf` and its mirror
  `not_single_consistent_caseI_inf_fin` (empty).
* Coefficient forms `exists_eval_fullSplit_II`, `exists_eval_fullSplit_I`, the root-placement
  lemma (M) `root_coeffs_of_affine_pencil` and `fullSplit_factor_ne_zero`.

Method (as in `CubeTypeN2CACLeaves`): over an infinite field consistency kills the cleared cross
polynomials; evaluating them at symbolic data gives polynomial identities in the parameters. For
the placements the BC cross on `b = 0` is a product of `x₂` and four homogeneous factors; it is
the zero polynomial, so one factor vanishes identically.

Scope: one explicit leaf family, placement lemmas, the case-I leaves of the fully split node in
coefficient form, the coefficient forms and (M); the fully split assembly
`cacLeaf_of_fullSplit` is NOT proved here. Not a CAC, N2 or O2 classification; not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — degree bounds and cross evaluations -/

private theorem fs_deg_add {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f + g).degreeOf i ≤ max a b :=
  (degreeOf_add_le _ _ _).trans (max_le_max hf hg)

private theorem fs_deg_mul {i : Fin 4} {f g : MvPolynomial (Fin 4) K} {a b : ℕ}
    (hf : f.degreeOf i ≤ a) (hg : g.degreeOf i ≤ b) : (f * g).degreeOf i ≤ a + b :=
  (degreeOf_mul_le _ _ _).trans (add_le_add hf hg)

private theorem fs_deg_C {i : Fin 4} (c : K) : (C c : MvPolynomial (Fin 4) K).degreeOf i ≤ 0 := by
  rw [degreeOf_C]

private theorem fs_deg_X {i : Fin 4} (j : Fin 4) :
    (X j : MvPolynomial (Fin 4) K).degreeOf i ≤ if i = j then 1 else 0 := by
  rw [degreeOf_X]

private theorem fs_hMA {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
  fin_cases j <;> exact hq i

/-- The three cleared cross polynomials of a consistent multi-affine single system vanish at
every datum. -/
private theorem fs_cross [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) (p : Fin 4 → K) :
    eval p (BollSystem.single q).clrCrossBC = 0 ∧ eval p (BollSystem.single q).clrCrossAC = 0 := by
  have h2 := (BollSystem.clrCross_eq_zero_of_consistent (fs_hMA hq) hc).2
  have h3 := BollSystem.clrCrossAC_eq_zero_of_consistent (fs_hMA hq) hc
  rw [h2, h3, map_zero]
  exact ⟨rfl, rfl⟩

/-- The cross `P_BC` of `single q` in terms of the corner formula. -/
private theorem fs_crossBC_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossBC =
      cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) -
        cacClear (cacB q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) :=
  rfl

/-- The cross `P_AC` of `single q` in terms of the corner formula. -/
private theorem fs_crossAC_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossAC =
      cacClear (cacB q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) -
        cacClear (cacB q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) :=
  rfl

/-- Reduce an evaluated cross polynomial of an explicit `single q` to a polynomial identity in
the parameters (no `mul_eq_zero` split). -/
local macro "fs_simp " h:ident : tactic => `(tactic| (
  simp only [fs_crossBC_eq, fs_crossAC_eq, map_sub, map_mul, eval_cacClear, eval_cacB,
    eval_cacP, eval_cacN, eval_cacD, eval_X, map_zero, map_one, q4B, q4Slope] at $h:ident
  simp [-mul_eq_zero] at $h:ident))

/-! ## The B-pattern leaf -/

/-- The B-pattern family is multi-affine. -/
private theorem fs_bleaf_deg (k l f₀ f₁ f₂ f₃ : K) : ∀ i, (C k + X 3 * (C f₀ + C f₁ * X 1 +
    C f₂ * X 2 + C f₃ * X 1 * X 2) + C l * X 0 * X 1 * X 2 * X 3 :
      MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun i ↦
  (fs_deg_add (fs_deg_add (fs_deg_C k) (fs_deg_mul (fs_deg_X 3)
    (fs_deg_add (fs_deg_add (fs_deg_add (fs_deg_C f₀) (fs_deg_mul (fs_deg_C f₁) (fs_deg_X 1)))
      (fs_deg_mul (fs_deg_C f₂) (fs_deg_X 2)))
      (fs_deg_mul (fs_deg_mul (fs_deg_C f₃) (fs_deg_X 1)) (fs_deg_X 2)))))
    (fs_deg_mul (fs_deg_mul (fs_deg_mul (fs_deg_mul (fs_deg_C l) (fs_deg_X 0)) (fs_deg_X 1))
      (fs_deg_X 2)) (fs_deg_X 3))).trans (by revert i; decide)

/-- The BC cross of the B-pattern family at a symbolic datum. -/
private theorem fs_bleaf_BC [Infinite K] {k l f₀ f₁ f₂ f₃ : K}
    (hc : (BollSystem.single (C k + X 3 * (C f₀ + C f₁ * X 1 + C f₂ * X 2 + C f₃ * X 1 * X 2) +
      C l * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K)).Consistent) (a x₁ x₂ x₃ : K) :
    k ^ 2 * (f₀ + f₁ * x₁ + f₂ * x₂ + (f₃ + l * a) * x₁ * x₂) * (x₁ - x₂) *
      ((f₁ + (f₃ + l * a) * x₃) * (k * f₃ - f₂ * (f₀ + f₁ * x₁ + f₂ * x₂ +
        (f₃ + l * a) * x₁ * x₂)) - l * k * (f₀ + f₂ * x₃)) = 0 := by
  have h := (fs_cross (fs_bleaf_deg k l f₀ f₁ f₂ f₃) hc ![a, x₁, x₂, x₃]).1
  fs_simp h
  linear_combination h

/-- The AC cross of the B-pattern family at a symbolic datum. -/
private theorem fs_bleaf_AC [Infinite K] {k l f₀ f₁ f₂ f₃ : K}
    (hc : (BollSystem.single (C k + X 3 * (C f₀ + C f₁ * X 1 + C f₂ * X 2 + C f₃ * X 1 * X 2) +
      C l * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K)).Consistent) (x₁ x₂ x₃ : K) :
    f₀ = 0 → f₂ = 0 → f₃ = 0 → k ^ 3 * l * f₁ ^ 2 * x₁ * x₂ * (x₂ - x₃) = 0 := by
  rintro rfl rfl rfl
  have h := (fs_cross (fs_bleaf_deg k l 0 f₁ 0 0) hc ![0, x₁, x₂, x₃]).2
  fs_simp h
  linear_combination h

/-- Cancel a nonzero factor. -/
private theorem fs_cancel {c x : K} (hc : c ≠ 0) (h : c * x = 0) : x = 0 :=
  (mul_eq_zero.1 h).resolve_left hc

/-- **B-pattern leaf.** If `k ≠ 0`, `l ≠ 0` and the single system of
`k + d (f₀ + f₁b + f₂c + f₃bc) + l abcd` is consistent, then `f₀ = f₁ = f₂ = f₃ = 0`.
Project-local (S3.N2-CAC fully split leaf B); concerns this displayed family only. -/
theorem eq_zero_of_single_consistent_dLinear [CharZero K] {k l f₀ f₁ f₂ f₃ : K} (hk : k ≠ 0)
    (hl : l ≠ 0)
    (hc : (BollSystem.single (C k + X 3 * (C f₀ + C f₁ * X 1 + C f₂ * X 2 + C f₃ * X 1 * X 2) +
      C l * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K)).Consistent) :
    f₀ = 0 ∧ f₁ = 0 ∧ f₂ = 0 ∧ f₃ = 0 := by
  have hkl : k ^ 2 * l ≠ 0 := mul_ne_zero (pow_ne_zero 2 hk) hl
  -- Step 1: `f₂ = 0`, from the datum `(a, 0, t, x₃)`.
  have step : ∀ t : K, t ≠ 0 → f₂ * (f₀ + f₂ * t) = 0 := fun t ht ↦ by
    have B11 := fs_bleaf_BC hc 1 0 t 1
    have B10 := fs_bleaf_BC hc 1 0 t 0
    have B01 := fs_bleaf_BC hc 0 0 t 1
    have B00 := fs_bleaf_BC hc 0 0 t 0
    have S1 : (f₀ + f₂ * t) * (k * f₃ - f₂ * (f₀ + f₂ * t)) = 0 :=
      fs_cancel (mul_ne_zero hkl ht) (by linear_combination (-1) * (B11 - B10 - B01 + B00))
    have hc' : k ^ 3 * l * t ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hk) hl) ht
    exact fs_cancel hc' (by linear_combination (B01 - B00) + k ^ 2 * t * f₃ * S1)
  have hf₂ : f₂ = 0 := by
    have e1 := step 1 one_ne_zero
    have e2 := step 2 two_ne_zero
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linear_combination e2 - e1)
  subst hf₂
  -- Step 2: `f₃ = 0`, from the datum `(a, 1, 2, x₃)` with `a = 0, 1, 2`.
  have hf₃ : f₃ = 0 := by
    have A01 := fs_bleaf_BC hc 0 1 2 1
    have A00 := fs_bleaf_BC hc 0 1 2 0
    have A11 := fs_bleaf_BC hc 1 1 2 1
    have A10 := fs_bleaf_BC hc 1 1 2 0
    have A21 := fs_bleaf_BC hc 2 1 2 1
    have A20 := fs_bleaf_BC hc 2 1 2 0
    have hc' : 4 * k ^ 3 * l ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 3 hk)) (pow_ne_zero 2 hl)
    exact fs_cancel hc' (by
      linear_combination (-1) * ((A21 - A20) - 2 * (A11 - A10) + (A01 - A00)))
  subst hf₃
  -- Step 3: `f₀ = 0`, from the datum `(a, 1, 2, 0)` with `a = 0, 1`.
  have hf₀ : f₀ = 0 := by
    have A1 := fs_bleaf_BC hc 1 1 2 0
    have A0 := fs_bleaf_BC hc 0 1 2 0
    have hc' : 2 * k ^ 3 * l ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hk)) (pow_ne_zero 2 hl)
    exact fs_cancel hc' (by linear_combination A1 - A0)
  subst hf₀
  -- Step 4: `f₁ = 0`, from the AC cross at `(0, 1, 1, 0)`.
  have h := fs_bleaf_AC hc 1 1 0 rfl rfl rfl
  have hc' : k ^ 3 * l ≠ 0 := mul_ne_zero (pow_ne_zero 3 hk) hl
  refine ⟨rfl, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (fs_cancel hc' ?_), rfl, rfl⟩
  linear_combination h

/-! ## Placements: constant roots on the slices `b = 0`, `c = 0` -/

/-- A nonzero affine form takes a nonzero value at `0` or `1`. -/
private theorem fs_affine_ne {u₀ u₁ : K} (h : u₀ ≠ 0 ∨ u₁ ≠ 0) : ∃ b : K, u₀ + u₁ * b ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have h0 := hc 0
  have h1 := hc 1
  rcases h with h | h
  · exact h (by linear_combination h0)
  · exact h (by linear_combination h1 - h0)

/-- **Factor analysis of the cleared product.** If the product of `x₂` and the four
homogeneous factors vanishes at every datum, and the `(x₂, x₃)`-factor does not vanish
identically, then one of the `b = 0` slice factors does. -/
private theorem fs_constRoot_of_prod [Infinite K] {q : MvPolynomial (Fin 4) K}
    {l₀ l₁ m₀ m₁ u₀ u₁ v₀ v₁ : K} (hL₁ : l₀ ≠ 0 ∨ l₁ ≠ 0) (hL₂ : m₀ ≠ 0 ∨ m₁ ≠ 0)
    (hU : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hprod : ∀ p : Fin 4 → K, p 2 *
      (u₀ * q4Slope q (p 0) 0 (p 2) - u₁ * q4B q (p 0) 0 (p 2)) *
      (v₀ * q4Slope q (p 0) (p 2) (p 3) - v₁ * q4B q (p 0) (p 2) (p 3)) *
      (l₀ * q4Slope q (p 0) 0 (p 2) - l₁ * q4B q (p 0) 0 (p 2)) *
      (m₀ * q4Slope q (p 0) 0 (p 3) - m₁ * q4B q (p 0) 0 (p 3)) = 0)
    (hFB : ¬ ∀ a b c : K, v₀ * q4Slope q a b c - v₁ * q4B q a b c = 0) :
    ∃ μ₀ μ₁ : K, (μ₀ ≠ 0 ∨ μ₁ ≠ 0) ∧
      ∀ a c : K, μ₀ * eval ![a, 0, c, 0] q + μ₁ * q4Slope q a 0 c = 0 := by
  set FA : MvPolynomial (Fin 4) K :=
    C u₀ * cacP q (X 0) 0 (X 2) - C u₁ * cacB q (X 0) 0 (X 2) with hFA
  set FB : MvPolynomial (Fin 4) K :=
    C v₀ * cacP q (X 0) (X 2) (X 3) - C v₁ * cacB q (X 0) (X 2) (X 3) with hFB'
  set FC : MvPolynomial (Fin 4) K :=
    C l₀ * cacP q (X 0) 0 (X 2) - C l₁ * cacB q (X 0) 0 (X 2) with hFC
  set FE : MvPolynomial (Fin 4) K :=
    C m₀ * cacP q (X 0) 0 (X 3) - C m₁ * cacB q (X 0) 0 (X 3) with hFE
  have hR : X 2 * FA * FB * FC * FE = 0 := by
    apply MvPolynomial.funext
    intro p
    simp only [hFA, hFB', hFC, hFE, map_mul, map_sub, eval_C, eval_X, eval_cacP, eval_cacB,
      map_zero]
    exact hprod p
  have hX : (X 2 : MvPolynomial (Fin 4) K) ≠ 0 := X_ne_zero 2
  rcases mul_eq_zero.1 hR with hR | hE
  · rcases mul_eq_zero.1 hR with hR | hCz
    · rcases mul_eq_zero.1 hR with hR | hBz
      · rcases mul_eq_zero.1 hR with hR | hAz
        · exact absurd hR hX
        · refine ⟨-u₁, u₀, hU.symm.imp neg_ne_zero.2 id, fun a c ↦ ?_⟩
          have e := congrArg (eval ![a, 0, c, 0]) hAz
          simp [hFA, q4B] at e
          linear_combination e
      · exfalso
        apply hFB
        intro a b c
        have e := congrArg (eval ![a, 0, b, c]) hBz
        simpa [hFB'] using e
    · refine ⟨-l₁, l₀, hL₁.symm.imp neg_ne_zero.2 id, fun a c ↦ ?_⟩
      have e := congrArg (eval ![a, 0, c, 0]) hCz
      simp [hFC, q4B] at e
      linear_combination e
  · refine ⟨-m₁, m₀, hL₂.symm.imp neg_ne_zero.2 id, fun a c ↦ ?_⟩
    have e := congrArg (eval ![a, 0, 0, c]) hE
    simp [hFE, q4B] at e
    linear_combination e

/-- **Constant root on the slice `b = 0`, case II.** For a consistent multi-affine `q` with
`q(0,b,c,d) = ν L₁(b) L₂(c) d` and `q(a,b,c,0) = κ a L'₁(b) L'₂(c)` (all four affine factors
nonzero, `ν, κ ≠ 0`), the root of `q(a, 0, c, ·)` is a constant point of `ℙ¹`. Project-local
(S3.N2-CAC fully split placements). The irreducibility and full-support hypotheses are not
needed by the proof; they are kept for the planned call sites. -/
theorem constRoot_slot1_of_fullSplit_II [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (_hirr : Irreducible q) (_hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν κ l₀ l₁ m₀ m₁ u₀ u₁ v₀ v₁ : K} (hν : ν ≠ 0)
    (hκ : κ ≠ 0) (hL₁ : l₀ ≠ 0 ∨ l₁ ≠ 0) (hL₂ : m₀ ≠ 0 ∨ m₁ ≠ 0) (hU : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hV : v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) * d)
    (hQ : ∀ a b c : K, eval ![a, b, c, 0] q = κ * a * (u₀ + u₁ * b) * (v₀ + v₁ * c)) :
    ∃ μ₀ μ₁ : K, (μ₀ ≠ 0 ∨ μ₁ ≠ 0) ∧
      ∀ a c : K, μ₀ * eval ![a, 0, c, 0] q + μ₁ * q4Slope q a 0 c = 0 := by
  have hB : ∀ a y z : K, q4B q a y z = κ * a * (u₀ + u₁ * y) * (v₀ + v₁ * z) :=
    fun a y z ↦ hQ a y z
  have hS0 : ∀ y z : K, q4Slope q 0 y z = ν * (l₀ + l₁ * y) * (m₀ + m₁ * z) := fun y z ↦ by
    rw [q4Slope, hs, hs]
    ring
  refine fs_constRoot_of_prod (v₀ := v₀) (v₁ := v₁) hL₁ hL₂ hU (fun p ↦ ?_) ?_
  · have h := (fs_cross hq hc ![p 0, 0, p 2, p 3]).1
    simp only [fs_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB, eval_cacP, eval_cacN,
      eval_cacD, eval_X, map_zero, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hS0] at h
    simp only [hB] at h ⊢
    apply fs_cancel (mul_ne_zero hν hκ)
    linear_combination (-1) * h
  · intro hz
    obtain ⟨b, hb⟩ := fs_affine_ne hL₁
    obtain ⟨c, hc'⟩ := fs_affine_ne hL₂
    obtain ⟨b', hb'⟩ := fs_affine_ne hU
    obtain ⟨c', hc''⟩ := fs_affine_ne hV
    have e0 := hz 0 b c
    rw [hS0, hB] at e0
    have hv₀ : v₀ = 0 := by
      have : (ν * (l₀ + l₁ * b) * (m₀ + m₁ * c)) * v₀ = 0 := by linear_combination e0
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero hν hb) hc')
    subst hv₀
    have e1 := hz 1 b' c'
    rw [hB] at e1
    have hv₁ : v₁ = 0 := by
      have : (κ * (u₀ + u₁ * b') * (0 + v₁ * c')) * v₁ = 0 := by linear_combination -e1
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero hκ hb') hc'')
    subst hv₁
    exact hc'' (by ring)

/-- **Constant root on the slice `c = 0`, case II.** The mirror of
`constRoot_slot1_of_fullSplit_II` under the slot swap `b ↔ c`. Project-local (S3.N2-CAC fully
split placements). -/
theorem constRoot_slot2_of_fullSplit_II [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν κ l₀ l₁ m₀ m₁ u₀ u₁ v₀ v₁ : K} (hν : ν ≠ 0)
    (hκ : κ ≠ 0) (hL₁ : l₀ ≠ 0 ∨ l₁ ≠ 0) (hL₂ : m₀ ≠ 0 ∨ m₁ ≠ 0) (hU : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hV : v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) * d)
    (hQ : ∀ a b c : K, eval ![a, b, c, 0] q = κ * a * (u₀ + u₁ * b) * (v₀ + v₁ * c)) :
    ∃ μ₀ μ₁ : K, (μ₀ ≠ 0 ∨ μ₁ ≠ 0) ∧
      ∀ a b : K, μ₀ * eval ![a, b, 0, 0] q + μ₁ * q4Slope q a b 0 = 0 := by
  obtain ⟨μ₀, μ₁, hμ, h⟩ := constRoot_slot1_of_fullSplit_II (q := quadSwap12 q)
    (degreeOf_quadSwap12 hq) (irreducible_quadSwap12 hirr) (mem_vars_quadSwap12 hv)
    ((single_swap12_consistent_iff q).2 hc) hν hκ hL₂ hL₁ hV hU
    (fun b c d ↦ by rw [eval_quadSwap12, hs]; ring)
    (fun a b c ↦ by rw [eval_quadSwap12, hQ]; ring)
  refine ⟨μ₀, μ₁, hμ, fun a b ↦ ?_⟩
  have e := h a b
  simpa only [q4Slope, eval_quadSwap12] using e

/-- **Constant root on the slice `b = 0`, case I.** For a consistent multi-affine `q` with
`q(0,b,c,d) = ν L₁(b) L₂(c)` and slope `q4Slope q a b c = κ a L'₁(b) L'₂(c)` (all four affine
factors nonzero, `ν, κ ≠ 0`), the root of `q(a, 0, c, ·)` is a constant point of `ℙ¹`.
Project-local (S3.N2-CAC fully split placements). The irreducibility and full-support
hypotheses are not needed by the proof; they are kept for the planned call sites. -/
theorem constRoot_slot1_of_fullSplit_I [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (_hirr : Irreducible q) (_hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν κ l₀ l₁ m₀ m₁ u₀ u₁ v₀ v₁ : K} (hν : ν ≠ 0)
    (hκ : κ ≠ 0) (hL₁ : l₀ ≠ 0 ∨ l₁ ≠ 0) (hL₂ : m₀ ≠ 0 ∨ m₁ ≠ 0) (hU : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hV : v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c))
    (hQ : ∀ a b c : K, q4Slope q a b c = κ * a * (u₀ + u₁ * b) * (v₀ + v₁ * c)) :
    ∃ μ₀ μ₁ : K, (μ₀ ≠ 0 ∨ μ₁ ≠ 0) ∧
      ∀ a c : K, μ₀ * eval ![a, 0, c, 0] q + μ₁ * q4Slope q a 0 c = 0 := by
  have hB0 : ∀ y z : K, q4B q 0 y z = ν * (l₀ + l₁ * y) * (m₀ + m₁ * z) := fun y z ↦ hs y z 0
  refine fs_constRoot_of_prod (v₀ := v₀) (v₁ := v₁) hL₁ hL₂ hU (fun p ↦ ?_) ?_
  · have h := (fs_cross hq hc ![p 0, 0, p 2, p 3]).1
    simp only [fs_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB, eval_cacP, eval_cacN,
      eval_cacD, eval_X, map_zero, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hB0] at h
    simp only [hQ] at h ⊢
    apply fs_cancel (mul_ne_zero hν hκ)
    linear_combination h
  · intro hz
    obtain ⟨b, hb⟩ := fs_affine_ne hL₁
    obtain ⟨c, hc'⟩ := fs_affine_ne hL₂
    obtain ⟨b', hb'⟩ := fs_affine_ne hU
    obtain ⟨c', hc''⟩ := fs_affine_ne hV
    have e0 := hz 0 b c
    rw [hQ, hB0] at e0
    have hv₁ : v₁ = 0 := by
      have : (ν * (l₀ + l₁ * b) * (m₀ + m₁ * c)) * v₁ = 0 := by linear_combination -e0
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero hν hb) hc')
    subst hv₁
    have e1 := hz 1 b' c'
    rw [hQ] at e1
    have hv₀ : v₀ = 0 := by
      have : (κ * (u₀ + u₁ * b') * (v₀ + 0 * c')) * v₀ = 0 := by linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero hκ hb') hc'')
    subst hv₀
    exact hc'' (by ring)

/-- **Constant root on the slice `c = 0`, case I.** The mirror of
`constRoot_slot1_of_fullSplit_I` under the slot swap `b ↔ c`. Project-local (S3.N2-CAC fully
split placements). -/
theorem constRoot_slot2_of_fullSplit_I [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν κ l₀ l₁ m₀ m₁ u₀ u₁ v₀ v₁ : K} (hν : ν ≠ 0)
    (hκ : κ ≠ 0) (hL₁ : l₀ ≠ 0 ∨ l₁ ≠ 0) (hL₂ : m₀ ≠ 0 ∨ m₁ ≠ 0) (hU : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hV : v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c))
    (hQ : ∀ a b c : K, q4Slope q a b c = κ * a * (u₀ + u₁ * b) * (v₀ + v₁ * c)) :
    ∃ μ₀ μ₁ : K, (μ₀ ≠ 0 ∨ μ₁ ≠ 0) ∧
      ∀ a b : K, μ₀ * eval ![a, b, 0, 0] q + μ₁ * q4Slope q a b 0 = 0 := by
  obtain ⟨μ₀, μ₁, hμ, h⟩ := constRoot_slot1_of_fullSplit_I (q := quadSwap12 q)
    (degreeOf_quadSwap12 hq) (irreducible_quadSwap12 hirr) (mem_vars_quadSwap12 hv)
    ((single_swap12_consistent_iff q).2 hc) hν hκ hL₂ hL₁ hV hU
    (fun b c d ↦ by rw [eval_quadSwap12, hs]; ring)
    (fun a b c ↦ by
      have e := hQ a c b
      simp only [q4Slope, eval_quadSwap12] at e ⊢
      rw [e]; ring)
  refine ⟨μ₀, μ₁, hμ, fun a b ↦ ?_⟩
  have e := h a b
  simpa only [q4Slope, eval_quadSwap12] using e

/-! ## Project-local Mathlib supplement — sixteen-term expansions (copied from `Cover`) -/

private theorem fs_sum16 {M : Type*} [AddCommMonoid M] (f : Finset (Fin 4) → M) :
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

/-- The sixteen-term expansion of a multi-affine `q` at `(y₀, y₁, y₂, y₃)`. -/
private theorem fs_eval4 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] q =
      q.coeff (Multiaffine.squarefreeExponent ∅) +
      q.coeff (Multiaffine.squarefreeExponent {3}) * y₃ +
      q.coeff (Multiaffine.squarefreeExponent {2}) * y₂ +
      q.coeff (Multiaffine.squarefreeExponent {2, 3}) * (y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {1}) * y₁ +
      q.coeff (Multiaffine.squarefreeExponent {1, 3}) * (y₁ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {1, 2}) * (y₁ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {1, 2, 3}) * (y₁ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0}) * y₀ +
      q.coeff (Multiaffine.squarefreeExponent {0, 3}) * (y₀ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 2}) * (y₀ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}) * (y₀ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1}) * (y₀ * y₁) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}) * (y₀ * y₁ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 2}) * (y₀ * y₁ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 2, 3}) * (y₀ * y₁ * y₂ * y₃) := by
  conv_lhs => rw [← Multiaffine.polynomial_recover q hq]
  simp only [Multiaffine.polynomial, Multiaffine.recover, map_sum, map_mul, map_prod, eval_C,
    eval_X]
  rw [fs_sum16]
  simp
  ring

/-- The reciprocal pullback evaluates as `∑_S q_S ∏_{i ∉ S} yᵢ` (any `q`). -/
private theorem fs_eval_recip (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (mobPull4 q 0 1 1 0) = ∑ S : Finset (Fin 4),
      q.coeff (Multiaffine.squarefreeExponent S) * ∏ i, (if i ∈ S then 1 else y i) := by
  simp [mobPull4, quadPull, map_sum, map_prod, Finset.prod_ite, Finset.filter_not,
    ← Finset.compl_eq_univ_sdiff]

/-- The sixteen-term expansion of the reciprocal pullback at `(y₀, y₁, y₂, y₃)`. -/
private theorem fs_eval_recip4 (q : MvPolynomial (Fin 4) K) (y₀ y₁ y₂ y₃ : K) :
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
  rw [fs_eval_recip, fs_sum16]
  simp [Fin.prod_univ_four]
  ring

/-- The reciprocal pullback at a point with nonzero coordinates is `y₀y₁y₂y₃ · q(1/y)`. -/
private theorem fs_eval_recip_inv {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {y₀ y₁ y₂ y₃ : K} (h₀ : y₀ ≠ 0) (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0) :
    eval ![y₀, y₁, y₂, y₃] (mobPull4 q 0 1 1 0) =
      y₀ * y₁ * y₂ * y₃ * eval ![y₀⁻¹, y₁⁻¹, y₂⁻¹, y₃⁻¹] q := by
  rw [fs_eval_recip4, fs_eval4 hq]
  field_simp

/-- Equality of reciprocal pullbacks from agreement off the coordinate hyperplanes. -/
private theorem fs_recip_eq [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (P : MvPolynomial (Fin 4) K)
    (h : ∀ y₀ y₁ y₂ y₃ : K, y₀ ≠ 0 → y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 →
      y₀ * y₁ * y₂ * y₃ * eval ![y₀⁻¹, y₁⁻¹, y₂⁻¹, y₃⁻¹] q = eval ![y₀, y₁, y₂, y₃] P) :
    mobPull4 q 0 1 1 0 = P := by
  rw [← sub_eq_zero]
  have hg : (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) (X_ne_zero 3)
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun y hy ↦ ?_
  simp only [map_mul, eval_X, ne_eq, mul_eq_zero, not_or] at hy
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ := hy
  have hy : y = ![y 0, y 1, y 2, y 3] := by funext i; fin_cases i <;> rfl
  rw [hy, map_sub, fs_eval_recip_inv hq h₀ h₁ h₂ h₃, h _ _ _ _ h₀ h₁ h₂ h₃, sub_self]

/-- The reciprocal of a multi-affine irreducible `q` with all variables is again such, and is
consistent when `q` is. -/
private theorem fs_recip_good [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) :
    (∀ i, (mobPull4 q 0 1 1 0).degreeOf i ≤ 1) ∧ Irreducible (mobPull4 q 0 1 1 0) ∧
      (∀ i, i ∈ (mobPull4 q 0 1 1 0).vars) ∧
      (BollSystem.single (mobPull4 q 0 1 1 0)).Consistent :=
  ⟨mobPull4_degreeOf_le q 0 1 1 0, irreducible_mobPull4_recip hq hirr hv,
    mem_vars_mobPull4_recip hq hirr hv,
    (single_mobPull4_consistent_iff_of_det hq hirr hv (by norm_num)).2 hc⟩

/-- **A vanishing slice in any slot is impossible** (infinite `K`): `false_of_slice3_zero` for
`q` renamed along `Equiv.swap j 3`. -/
private theorem fs_false_of_slice_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) (j : Fin 4)
    {t : K} (h : ∀ y : Fin 4 → K, y j = t → eval y q = 0) : False := by
  set σ := Equiv.swap j 3 with hσ
  have hdeg : ∀ i, (rename σ q).degreeOf i = q.degreeOf (σ i) := fun i ↦ by
    conv_lhs => rw [← Equiv.swap_apply_self j 3 i]
    exact degreeOf_rename_of_injective (Equiv.injective _) _
  refine false_of_slice3_zero (q := rename σ q) (fun i ↦ by rw [hdeg]; exact hq _)
    ((MulEquiv.irreducible_iff (renameEquiv K σ).toMulEquiv).2 hirr)
    (fun i ↦ by
      rw [mem_vars_iff_degreeOf_ne_zero, hdeg]
      exact mem_vars_iff_degreeOf_ne_zero.1 (hv _)) (t := t) fun a b c ↦ ?_
  rw [eval_rename]
  apply h
  simp [hσ]

/-- The cross `P_AB` of `single q` in terms of the corner formula. -/
private theorem fs_crossAB_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossAB =
      cacClear (cacB q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) -
        cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) :=
  rfl

/-- The AB cross of a consistent multi-affine single system vanishes at every datum. -/
private theorem fs_crossAB [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) (p : Fin 4 → K) :
    eval p (BollSystem.single q).clrCrossAB = 0 := by
  rw [(BollSystem.clrCross_eq_zero_of_consistent (fs_hMA hq) hc).1, map_zero]

/-- **Splitting a vanishing product of slice values** (infinite `K`). -/
private theorem fs_prod_gen [Infinite K] {q : MvPolynomial (Fin 4) K} {c : K} {i j l : ℕ}
    (g : MvPolynomial (Fin 4) K)
    (h : ∀ p : Fin 4 → K, c * p 1 * q4B q (p 0) (p 1) 0 ^ i * q4B q (p 0) 0 (p 2) ^ j *
      q4B q (p 0) (p 1) (p 2) ^ l * eval p g = 0) :
    c = 0 ∨ (∀ x y : K, q4B q x y 0 = 0) ∨ (∀ x z : K, q4B q x 0 z = 0) ∨
      (∀ x y z : K, q4B q x y z = 0) ∨ g = 0 := by
  have hR : C c * X 1 * cacB q (X 0) (X 1) 0 ^ i * cacB q (X 0) 0 (X 2) ^ j *
      cacB q (X 0) (X 1) (X 2) ^ l * g = 0 := by
    apply MvPolynomial.funext
    intro p
    simpa using h p
  rcases mul_eq_zero.1 hR with hR | hg
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inr hg)))
  rcases mul_eq_zero.1 hR with hR | h3
  · rcases mul_eq_zero.1 hR with hR | h2
    · rcases mul_eq_zero.1 hR with hR | h1
      · rcases mul_eq_zero.1 hR with h0 | hX
        · exact Or.inl (C_eq_zero.1 h0)
        · exact absurd hX (X_ne_zero 1)
      · refine Or.inr (Or.inl fun x y ↦ ?_)
        simpa using congrArg (eval ![x, y, 0, 0]) (eq_zero_of_pow_eq_zero h1)
    · refine Or.inr (Or.inr (Or.inl fun x z ↦ ?_))
      simpa using congrArg (eval ![x, 0, z, 0]) (eq_zero_of_pow_eq_zero h2)
  · refine Or.inr (Or.inr (Or.inr (Or.inl fun x y z ↦ ?_)))
    simpa using congrArg (eval ![x, y, z, 0]) (eq_zero_of_pow_eq_zero h3)

/-! ## Case I leaves -/

/-- **Case I, leaf A.** If `q(0, b, c, d) = t b c` with `t ≠ 0` for a consistent multi-affine
irreducible `q` with all four variables (infinite `K`), then `q` is a CAC leaf: the reversed
reciprocal has base slope `t X₀` and is `t · monoQuadA c`. Project-local (S3.N2-CAC fully split,
case I, both roots finite); not a CAC classification. -/
theorem cacLeaf_of_slice0_bc [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {t : K} (ht : t ≠ 0)
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = t * b * c) : CACLeaf q := by
  obtain ⟨hq', hirr', hv', hc'⟩ := fs_recip_good hq hirr hv hc
  set p := quadReverse (mobPull4 q 0 1 1 0) with hp
  have h : ∀ b c d : K, _ := fun b c d ↦ (fs_eval4 hq 0 b c d).symm.trans (hs b c d)
  have h000 := h 0 0 0
  have h001 := h 0 0 1
  have h010 := h 0 1 0
  have h011 := h 0 1 1
  have h100 := h 1 0 0
  have h101 := h 1 0 1
  have h110 := h 1 1 0
  have h111 := h 1 1 1
  have e0 : q.coeff (Multiaffine.squarefreeExponent ∅) = 0 := by
    linear_combination h000
  have e3 : q.coeff (Multiaffine.squarefreeExponent {3}) = 0 := by
    linear_combination h001 - h000
  have e2 : q.coeff (Multiaffine.squarefreeExponent {2}) = 0 := by
    linear_combination h010 - h000
  have e23 : q.coeff (Multiaffine.squarefreeExponent {2, 3}) = 0 := by
    linear_combination h011 - h010 - h001 + h000
  have e1 : q.coeff (Multiaffine.squarefreeExponent {1}) = 0 := by
    linear_combination h100 - h000
  have e13 : q.coeff (Multiaffine.squarefreeExponent {1, 3}) = 0 := by
    linear_combination h101 - h100 - h001 + h000
  have e12 : q.coeff (Multiaffine.squarefreeExponent {1, 2}) = t := by
    linear_combination h110 - h100 - h010 + h000
  have e123 : q.coeff (Multiaffine.squarefreeExponent {1, 2, 3}) = 0 := by
    linear_combination h111 - h110 - h101 - h011 + h100 + h010 + h001 - h000
  have hP : slotSlopePoly p 3 = C t * X 0 := by
    apply MvPolynomial.funext
    intro x
    have e : ∀ y : K, Function.update x 3 y ∘ Fin.rev = ![y, x 2, x 1, x 0] := by
      intro y; funext j; fin_cases j <;> simp [Function.update]
    rw [eval_slotSlopePoly, slotSlope, hp, eval_quadReverse, eval_quadReverse, e, e,
      fs_eval_recip4, fs_eval_recip4, e0, e3, e2, e23, e1, e13, e12, e123]
    simp
  have hpq : ∀ i, p.degreeOf i ≤ 1 := fun i ↦ by rw [hp, degreeOf_quadReverse]; exact hq' _
  have hpc : (BollSystem.single p).Consistent :=
    single_quadReverse_consistent_of_irreducible hq' hirr' hv' hc'
  obtain ⟨c, hc0, hpe⟩ :=
    single_consistent_monoQuadA_of_base_slope_irreducible hpq ht hP
      (irreducible_quadReverse hirr') hpc
  have hnf : CACNormalForm p := ⟨t, ht, Or.inr (Or.inl ⟨c, hc0, hpe⟩)⟩
  refine ⟨0, 1, 1, 0, by norm_num, ?_⟩
  rw [← quadReverse_quadReverse (mobPull4 q 0 1 1 0)]
  exact cacNormalForm_quadReverse hnf (mem_vars_quadReverse hv')

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The BC cross of the case-I `∞/∞` family at `(x, x₁, 0, x₃)`. -/
private theorem fs_Ib_BC [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) {ν k l₀ l₁ m₀ m₁ e₀ e₁ e₂ e₃ : K}
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) +
      a * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) + k * a * b * c * d) (x x₁ x₃ : K) :
    ν * l₁ * m₁ * k * x₁ * q4B q x x₁ 0 ^ 2 * q4B q x 0 x₃ * q4B q x x₁ x₃ = 0 := by
  have hB : ∀ a b c : K, q4B q a b c = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) +
      a * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) := fun a b c ↦ by
    rw [q4B, hs]; ring
  have hP : ∀ a b c : K, q4Slope q a b c = k * a * b * c := fun a b c ↦ by
    rw [q4Slope, hs, hs]; ring
  have h := (fs_cross hq hc ![x, x₁, 0, x₃]).1
  simp only [fs_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB, eval_cacP, eval_cacN,
    eval_cacD, eval_X, map_zero, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hB, hP] at h
  simp only [hB]
  linear_combination -h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The AB cross of the case-I `∞/∞` family at `(x, x₁, 0, x₃)`. -/
private theorem fs_Ib_AB [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) {ν k l₀ l₁ m₀ m₁ e₀ e₁ e₂ e₃ : K}
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) +
      a * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) + k * a * b * c * d) (x x₁ x₃ : K) :
    k * q4B q x x₁ 0 * q4B q x x₁ x₃ * q4B q x 0 x₃ *
      (k * x * x₁ * x₃ * (ν * (l₀ * m₁ * x₁ - l₁ * m₀ * x₃) + x₁ * x₃ * (e₂ - e₁)) -
        q4B q x x₁ x₃ * ν * l₁ * m₁ * (x₁ - x₃)) = 0 := by
  have hB : ∀ a b c : K, q4B q a b c = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) +
      a * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) := fun a b c ↦ by
    rw [q4B, hs]; ring
  have hP : ∀ a b c : K, q4Slope q a b c = k * a * b * c := fun a b c ↦ by
    rw [q4Slope, hs, hs]; ring
  have h := fs_crossAB hq hc ![x, x₁, 0, x₃]
  simp only [fs_crossAB_eq, map_sub, map_mul, eval_cacClear, eval_cacB, eval_cacP, eval_cacN,
    eval_cacD, eval_X, map_zero, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hB, hP] at h
  simp only [hB]
  linear_combination -h

/-- Slice nonvanishing for the case-I `∞/∞` family: the three slice values in the cleared
crosses are nonzero polynomials. -/
private theorem fs_Ib_slices [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    {ν k l₀ l₁ m₀ m₁ e₀ e₁ e₂ e₃ : K}
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) +
      a * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) + k * a * b * c * d) :
    (¬ ∀ x y : K, q4B q x y 0 = 0) ∧ (¬ ∀ x z : K, q4B q x 0 z = 0) ∧
      ¬ ∀ x y z : K, q4B q x y z = 0 := by
  have hy : ∀ y : Fin 4 → K, y = ![y 0, y 1, y 2, y 3] := fun y ↦ by
    funext i; fin_cases i <;> rfl
  refine ⟨fun h ↦ fs_false_of_slice_zero hq hirr hv 2 (t := 0) fun y hy2 ↦ ?_,
    fun h ↦ fs_false_of_slice_zero hq hirr hv 1 (t := 0) fun y hy1 ↦ ?_,
    fun h ↦ fs_false_of_slice_zero hq hirr hv 3 (t := 0) fun y hy3 ↦ ?_⟩
  · have e := h (y 0) (y 1)
    rw [q4B, hs] at e
    rw [hy y, hs, hy2]
    linear_combination e
  · have e := h (y 0) (y 2)
    rw [q4B, hs] at e
    rw [hy y, hs, hy1]
    linear_combination e
  · have e := h (y 0) (y 1) (y 2)
    rw [q4B] at e
    rw [hy y, hy3]
    exact e

/-- **Case I, both roots at `∞`: coefficients.** For a consistent multi-affine irreducible `q`
with all four variables and `q = ν (l₀ + l₁ b)(m₀ + m₁ c) + a E(b, c) + k abcd` (`ν, k ≠ 0`, both
affine factors nonzero), the factors are constant: `l₁ = m₁ = 0`. Project-local (S3.N2-CAC fully
split, case I); from the cleared BC and AB crosses at `x₂ = 0`. -/
theorem coeffs_caseI_inf_inf [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν k l₀ l₁ m₀ m₁ e₀ e₁ e₂ e₃ : K} (hν : ν ≠ 0)
    (hk : k ≠ 0) (hL : l₀ ≠ 0 ∨ l₁ ≠ 0) (hM : m₀ ≠ 0 ∨ m₁ ≠ 0)
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) +
      a * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) + k * a * b * c * d) : l₁ = 0 ∧ m₁ = 0 := by
  obtain ⟨n1, n2, n3⟩ := fs_Ib_slices hq hirr hv hs
  -- the BC cross: `l₁ m₁ = 0`
  have h11 : l₁ * m₁ = 0 := by
    rcases fs_prod_gen (c := ν * l₁ * m₁ * k) (i := 2) (j := 1) (l := 1) 1 (fun p ↦ by
      have e := fs_Ib_BC hq hc hs (p 0) (p 1) (p 2)
      simp only [map_one, mul_one]
      linear_combination e) with h | h | h | h | h
    · have : ν * k * (l₁ * m₁) = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hν hk)
    · exact absurd h n1
    · exact absurd h n2
    · exact absurd h n3
    · exact absurd h one_ne_zero
  -- the AB cross: `l₀ m₁ = 0` and `l₁ m₀ = 0`
  set G : MvPolynomial (Fin 4) K := C ν * (C (l₀ * m₁) * X 1 - C (l₁ * m₀) * X 2) +
    C (e₂ - e₁) * X 1 * X 2 with hG
  have hG0 : G = 0 := by
    rcases fs_prod_gen (c := k ^ 2) (i := 1) (j := 1) (l := 1) (X 0 * X 2 * G) (fun p ↦ by
      have e := fs_Ib_AB hq hc hs (p 0) (p 1) (p 2)
      simp only [hG, map_mul, map_add, map_sub, eval_C, eval_X]
      linear_combination e + k * q4B q (p 0) (p 1) 0 * q4B q (p 0) (p 1) (p 2) ^ 2 *
        q4B q (p 0) 0 (p 2) * (p 1 - p 2) * h11 * ν) with h | h | h | h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hk
    · exact absurd h n1
    · exact absurd h n2
    · exact absurd h n3
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (X_ne_zero 0)
        · exact absurd h (X_ne_zero 2)
      · exact h
  have e1 := congrArg (eval ![0, 1, 0, 0]) hG0
  have e2 := congrArg (eval ![0, 0, 1, 0]) hG0
  simp [hG] at e1 e2
  rcases hL with hl | hl
  · have hm1 : m₁ = 0 := by simpa [hν, hl] using e1
    subst hm1
    have hm0 : m₀ ≠ 0 := hM.resolve_right (fun h ↦ h rfl)
    exact ⟨by simpa [hν, hm0] using e2, rfl⟩
  · have hm1 : m₁ = 0 := (mul_eq_zero.1 h11).resolve_left hl
    subst hm1
    have hm0 : m₀ ≠ 0 := hM.resolve_right (fun h ↦ h rfl)
    exact absurd (by simpa [hν, hm0] using e2) hl

/-- **Case I, both roots at `∞`: leaf B.** Under the hypotheses of `coeffs_caseI_inf_inf`
(characteristic `0`), `q` is a CAC leaf: its reciprocal is the B-pattern family, which forces
`E = 0`, and is then `k · monoQuadB (ν l₀ m₀ / k)`. Project-local (S3.N2-CAC fully split,
case I); not a CAC classification. -/
theorem cacLeaf_caseI_inf_inf [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν k l₀ l₁ m₀ m₁ e₀ e₁ e₂ e₃ : K} (hν : ν ≠ 0)
    (hk : k ≠ 0) (hL : l₀ ≠ 0 ∨ l₁ ≠ 0) (hM : m₀ ≠ 0 ∨ m₁ ≠ 0)
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) +
      a * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) + k * a * b * c * d) : CACLeaf q := by
  obtain ⟨rfl, rfl⟩ := coeffs_caseI_inf_inf hq hirr hv hc hν hk hL hM hs
  have hl0 : l₀ ≠ 0 := hL.resolve_right (fun h ↦ h rfl)
  have hm0 : m₀ ≠ 0 := hM.resolve_right (fun h ↦ h rfl)
  have hn : ν * l₀ * m₀ ≠ 0 := mul_ne_zero (mul_ne_zero hν hl0) hm0
  have hrec : mobPull4 q 0 1 1 0 = C k + X 3 * (C e₃ + C e₂ * X 1 + C e₁ * X 2 +
      C e₀ * X 1 * X 2) + C (ν * l₀ * m₀) * X 0 * X 1 * X 2 * X 3 := by
    refine fs_recip_eq hq _ fun y₀ y₁ y₂ y₃ h₀ h₁ h₂ h₃ ↦ ?_
    rw [hs]
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  have hc' := (fs_recip_good hq hirr hv hc).2.2.2
  rw [hrec] at hc'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_zero_of_single_consistent_dLinear hk hn hc'
  refine ⟨0, 1, 1, 0, by norm_num, k, hk,
    Or.inr (Or.inr (Or.inl ⟨ν * l₀ * m₀ / k, div_ne_zero hn hk, ?_⟩))⟩
  rw [hrec, monoQuadB]
  have hCk : C k * C k⁻¹ = (1 : MvPolynomial (Fin 4) K) := by
    rw [← C_mul, mul_inv_cancel₀ hk, C_1]
  simp only [map_zero, zero_mul, add_zero, mul_zero, div_eq_mul_inv, C_mul]
  linear_combination
    (-(C ν * C l₀ * C m₀) * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) * hCk

/-- **Splitting a vanishing product with one slice value** (infinite `K`). -/
private theorem fs_prod_one [Infinite K] {q : MvPolynomial (Fin 4) K} {c : K}
    (g : MvPolynomial (Fin 4) K)
    (h : ∀ p : Fin 4 → K, c * q4B q (p 0) (p 1) (p 2) * eval p g = 0) :
    c = 0 ∨ (∀ x y z : K, q4B q x y z = 0) ∨ g = 0 := by
  have hR : C c * cacB q (X 0) (X 1) (X 2) * g = 0 := by
    apply MvPolynomial.funext
    intro p
    simpa using h p
  rcases mul_eq_zero.1 hR with hR | hg
  · rcases mul_eq_zero.1 hR with h0 | h1
    · exact Or.inl (C_eq_zero.1 h0)
    · refine Or.inr (Or.inl fun x y z ↦ ?_)
      simpa using congrArg (eval ![x, y, z, 0]) h1
  · exact Or.inr (Or.inr hg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The BC cross of the case-I finite/`∞` family at `(x, x₁, x₂, 0)`. -/
private theorem fs_Ic_BC3 [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) {ν k m₀ m₁ u₀ u₁ e₁ e₂ e₃ : K}
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * b * (m₀ + m₁ * c) +
      a * (e₁ * b + e₂ * c + e₃ * b * c) + k * a * c * d * (u₀ + u₁ * b)) (x x₁ x₂ : K) :
    k * ν * m₁ * q4B q x x₁ x₂ * (x₁ * x₂ * (x₂ - x₁) * (ν * m₀ + x * e₁) ^ 2 *
      (k * x * x₂ * u₀ * (u₀ + u₁ * x₁) - u₁ * q4B q x x₁ x₂)) = 0 := by
  have hB : ∀ a b c : K, q4B q a b c = ν * b * (m₀ + m₁ * c) +
      a * (e₁ * b + e₂ * c + e₃ * b * c) := fun a b c ↦ by
    rw [q4B, hs]; ring
  have hP : ∀ a b c : K, q4Slope q a b c = k * a * c * (u₀ + u₁ * b) := fun a b c ↦ by
    rw [q4Slope, hs, hs]; ring
  have h := (fs_cross hq hc ![x, x₁, x₂, 0]).1
  simp only [fs_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB, eval_cacP, eval_cacN,
    eval_cacD, eval_X, map_zero, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hB, hP] at h
  simp only [hB]
  linear_combination -h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The BC cross of the case-I finite/`∞` family with `m₁ = 0` at `(x, x₁, 0, x₃)`. -/
private theorem fs_Ic_BC2 [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) {ν k m₀ u₀ u₁ e₁ e₂ e₃ : K}
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * b * (m₀ + 0 * c) +
      a * (e₁ * b + e₂ * c + e₃ * b * c) + k * a * c * d * (u₀ + u₁ * b)) (x x₁ x₃ : K) :
    ν * m₀ * k ^ 2 * u₀ * u₁ * q4B q x x₁ x₃ * (x * x₁ ^ 3 * x₃ * (ν * m₀ + x * e₁) ^ 2) = 0 := by
  have hB : ∀ a b c : K, q4B q a b c = ν * b * (m₀ + 0 * c) +
      a * (e₁ * b + e₂ * c + e₃ * b * c) := fun a b c ↦ by
    rw [q4B, hs]; ring
  have hP : ∀ a b c : K, q4Slope q a b c = k * a * c * (u₀ + u₁ * b) := fun a b c ↦ by
    rw [q4Slope, hs, hs]; ring
  have h := (fs_cross hq hc ![x, x₁, 0, x₃]).1
  simp only [fs_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB, eval_cacP, eval_cacN,
    eval_cacD, eval_X, map_zero, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hB, hP] at h
  simp only [hB]
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The BC cross of the case-I finite/`∞` family with `m₁ = u₁ = 0` at `(x, 0, x₂, x₃)`. -/
private theorem fs_Ic_BC1 [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) {ν k m₀ u₀ e₁ e₂ e₃ : K}
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * b * (m₀ + 0 * c) +
      a * (e₁ * b + e₂ * c + e₃ * b * c) + k * a * c * d * (u₀ + 0 * b)) (x x₂ x₃ : K) :
    ν * m₀ * e₂ * k ^ 3 * u₀ ^ 3 * q4B q x x₂ x₃ * (x ^ 3 * x₂ ^ 3 * x₃) = 0 := by
  have hB : ∀ a b c : K, q4B q a b c = ν * b * (m₀ + 0 * c) +
      a * (e₁ * b + e₂ * c + e₃ * b * c) := fun a b c ↦ by
    rw [q4B, hs]; ring
  have hP : ∀ a b c : K, q4Slope q a b c = k * a * c * (u₀ + 0 * b) := fun a b c ↦ by
    rw [q4Slope, hs, hs]; ring
  have h := (fs_cross hq hc ![x, 0, x₂, x₃]).1
  simp only [fs_crossBC_eq, map_sub, map_mul, eval_cacClear, eval_cacB, eval_cacP, eval_cacN,
    eval_cacD, eval_X, map_zero, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hB, hP] at h
  simp only [hB]
  linear_combination h

/-- **Case I, one finite root and one root at `∞`: empty.** For multi-affine irreducible `q`
with all four variables and `q = ν b (m₀ + m₁ c) + a (e₁ b + e₂ c + e₃ bc) + k acd (u₀ + u₁ b)`
(`ν, k ≠ 0`, both affine factors nonzero, characteristic `0`), `single q` is not consistent.
Project-local (S3.N2-CAC fully split, case I); from BC crosses at `x₃ = 0`, `x₂ = 0`, `x₁ = 0`,
then `coeffs_caseI_inf_inf` (`u₀ = 0`) or `not_single_consistent_caseI_mixed` after the slot
swap (`u₁ = 0`). -/
theorem not_single_consistent_caseI_fin_inf [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    {ν k m₀ m₁ u₀ u₁ e₁ e₂ e₃ : K} (hν : ν ≠ 0) (hk : k ≠ 0) (hM : m₀ ≠ 0 ∨ m₁ ≠ 0)
    (hU : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * b * (m₀ + m₁ * c) +
      a * (e₁ * b + e₂ * c + e₃ * b * c) + k * a * c * d * (u₀ + u₁ * b)) :
    ¬ (BollSystem.single q).Consistent := by
  intro hc
  have hy : ∀ y : Fin 4 → K, y = ![y 0, y 1, y 2, y 3] := fun y ↦ by
    funext i; fin_cases i <;> rfl
  have n3 : ¬ ∀ x y z : K, q4B q x y z = 0 := fun h ↦
    fs_false_of_slice_zero hq hirr hv 3 (t := 0) fun y hy3 ↦ by
      rw [hy y, hy3]; exact h _ _ _
  -- Step 1 (BC cross at `x₃ = 0`): `m₁ = 0`.
  have hm1 : m₁ = 0 := by
    set A : MvPolynomial (Fin 4) K := C (ν * m₀) + X 0 * C e₁ with hA
    set G : MvPolynomial (Fin 4) K := C k * X 0 * X 2 * C u₀ * (C u₀ + C u₁ * X 1) -
      C u₁ * cacB q (X 0) (X 1) (X 2) with hG
    rcases fs_prod_one (c := k * ν * m₁) (X 1 * X 2 * (X 2 - X 1) * A ^ 2 * G) (fun p ↦ by
      have e := fs_Ic_BC3 hq hc hs (p 0) (p 1) (p 2)
      simp only [hA, hG, map_mul, map_add, map_sub, map_pow, eval_C, eval_X, eval_cacB]
      linear_combination e) with h | h | h
    · have : ν * k * m₁ = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hν hk)
    · exact absurd h n3
    · exfalso
      rcases mul_eq_zero.1 h with h | hG0
      · rcases mul_eq_zero.1 h with h | hA0
        · rcases mul_eq_zero.1 h with h | h21
          · exact mul_ne_zero (X_ne_zero 1) (X_ne_zero 2) h
          · have e := congrArg (eval ![0, 0, 1, 0]) h21
            simp at e
        · have hA0 := pow_eq_zero_iff two_ne_zero |>.1 hA0
          have e0 := congrArg (eval ![0, 0, 0, 0]) hA0
          have e1 := congrArg (eval ![1, 0, 0, 0]) hA0
          simp [hA] at e0 e1
          have hm0 : m₀ = 0 := by simpa [hν] using e0
          have he1 : e₁ = 0 := by simpa [hm0] using e1
          refine fs_false_of_slice_zero hq hirr hv 2 (t := 0) fun y hy2 ↦ ?_
          rw [hy y, hs, hy2, hm0, he1]
          ring
      · obtain ⟨t, ht⟩ := fs_affine_ne hM
        have e := congrArg (eval ![0, 1, t, 0]) hG0
        simp only [hG, map_mul, map_add, map_sub, eval_C, eval_X, eval_cacB, map_zero] at e
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, q4B, hs] at e
        have hu1 : u₁ = 0 := by
          have : ν * (m₀ + m₁ * t) * u₁ = 0 := by linear_combination -e
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hν ht)
        have e' := congrArg (eval ![1, 0, 1, 0]) hG0
        simp only [hG, map_mul, map_add, map_sub, eval_C, eval_X, eval_cacB, map_zero] at e'
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hu1] at e'
        have hu0 : u₀ = 0 := by
          have : k * (u₀ * u₀) = 0 := by linear_combination e'
          exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hk)
        exact hU.elim (· hu0) (· hu1)
  subst hm1
  have hm0 : m₀ ≠ 0 := hM.resolve_right (fun h ↦ h rfl)
  have hνm : ν * m₀ ≠ 0 := mul_ne_zero hν hm0
  -- Step 2 (BC cross at `x₂ = 0`): `u₀ u₁ = 0`.
  have hu : u₀ * u₁ = 0 := by
    set A : MvPolynomial (Fin 4) K := C (ν * m₀) + X 0 * C e₁ with hA
    rcases fs_prod_one (c := ν * m₀ * k ^ 2 * u₀ * u₁) (X 0 * X 1 ^ 3 * X 2 * A ^ 2) (fun p ↦ by
      have e := fs_Ic_BC2 hq hc hs (p 0) (p 1) (p 2)
      simp only [hA, map_mul, map_add, map_pow, eval_C, eval_X]
      linear_combination e) with h | h | h
    · have : ν * m₀ * k ^ 2 * (u₀ * u₁) = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hνm (pow_ne_zero 2 hk))
    · exact absurd h n3
    · exfalso
      rcases mul_eq_zero.1 h with h | hA0
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact X_ne_zero 0 h
          · exact pow_ne_zero 3 (X_ne_zero 1) h
        · exact X_ne_zero 2 h
      · have e0 := congrArg (eval ![0, 0, 0, 0]) (pow_eq_zero_iff two_ne_zero |>.1 hA0)
        simp [hA] at e0
        exact hνm (by simpa using e0)
  rcases mul_eq_zero.1 hu with hu0 | hu1
  · -- `u₀ = 0`: the family of `coeffs_caseI_inf_inf`, which forces `1 = 0`.
    subst hu0
    have hu1 : u₁ ≠ 0 := hU.resolve_left (fun h ↦ h rfl)
    have := (coeffs_caseI_inf_inf (ν := ν * m₀) (k := k * u₁) (l₀ := 0) (l₁ := 1) (m₀ := 1)
      (m₁ := 0) (e₀ := 0) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) hq hirr hv hc hνm (mul_ne_zero hk hu1)
      (Or.inr one_ne_zero) (Or.inl one_ne_zero) (fun a b c d ↦ by rw [hs]; ring)).1
    exact one_ne_zero this
  · -- `u₁ = 0`: BC cross at `x₁ = 0` gives `e₂ = 0`; then the mixed family after the swap.
    subst hu1
    have hu0 : u₀ ≠ 0 := hU.resolve_right (fun h ↦ h rfl)
    have he2 : e₂ = 0 := by
      rcases fs_prod_one (c := ν * m₀ * e₂ * k ^ 3 * u₀ ^ 3) (X 0 ^ 3 * X 1 ^ 3 * X 2) (fun p ↦ by
        have e := fs_Ic_BC1 hq hc hs (p 0) (p 1) (p 2)
        simp only [map_mul, map_pow, eval_X]
        linear_combination e) with h | h | h
      · have : ν * m₀ * k ^ 3 * u₀ ^ 3 * e₂ = 0 := by linear_combination h
        exact (mul_eq_zero.1 this).resolve_left
          (mul_ne_zero (mul_ne_zero hνm (pow_ne_zero 3 hk)) (pow_ne_zero 3 hu0))
      · exact absurd h n3
      · exfalso
        rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact pow_ne_zero 3 (X_ne_zero 0) h
          · exact pow_ne_zero 3 (X_ne_zero 1) h
        · exact X_ne_zero 2 h
    subst he2
    have hsw : quadSwap12 q = C (ν * m₀) * X 2 + X 0 * X 2 * (C e₁ + C e₃ * X 1) +
        C (k * u₀) * X 0 * X 1 * X 3 := by
      apply MvPolynomial.funext
      intro y
      rw [hy y, eval_quadSwap12, hs]
      simp
      ring
    exact not_single_consistent_caseI_mixed hνm (mul_ne_zero hk hu0)
      (hsw ▸ (single_swap12_consistent_iff q).2 hc)

/-- **Mirror: one root at `∞` and one finite root: empty.** The slot swap `b ↔ c` of
`not_single_consistent_caseI_fin_inf`. Project-local (S3.N2-CAC fully split, case I). -/
theorem not_single_consistent_caseI_inf_fin [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    {ν k m₀ m₁ u₀ u₁ e₁ e₂ e₃ : K} (hν : ν ≠ 0) (hk : k ≠ 0) (hM : m₀ ≠ 0 ∨ m₁ ≠ 0)
    (hU : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * c * (m₀ + m₁ * b) +
      a * (e₁ * c + e₂ * b + e₃ * b * c) + k * a * b * d * (u₀ + u₁ * c)) :
    ¬ (BollSystem.single q).Consistent := fun hc ↦
  not_single_consistent_caseI_fin_inf (q := quadSwap12 q) (degreeOf_quadSwap12 hq)
    (irreducible_quadSwap12 hirr) (mem_vars_quadSwap12 hv) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃)
    hν hk hM hU
    (fun a b c d ↦ by rw [eval_quadSwap12, hs]; ring) ((single_swap12_consistent_iff q).2 hc)

/-! ## Coefficient forms and the root-placement lemma -/

/-- **Coefficient form, case II** (any field): a multi-affine `q` with
`q(0,b,c,d) = ν L₁(b) L₂(c) d` and `q(a,b,c,0) = κ a U(b) V(c)` is
`ν L₁ L₂ d + κ a U V + a d E(b, c)` for a bilinear `E`. Project-local (S3.N2-CAC fully split). -/
theorem exists_eval_fullSplit_II {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {ν κ l₀ l₁ m₀ m₁ u₀ u₁ v₀ v₁ : K}
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) * d)
    (hQ : ∀ a b c : K, eval ![a, b, c, 0] q = κ * a * (u₀ + u₁ * b) * (v₀ + v₁ * c)) :
    ∃ e₀ e₁ e₂ e₃ : K, ∀ a b c d : K, eval ![a, b, c, d] q =
      ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) * d + κ * a * (u₀ + u₁ * b) * (v₀ + v₁ * c) +
        a * d * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) := by
  refine ⟨q.coeff (Multiaffine.squarefreeExponent {0, 3}),
    q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}),
    q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}),
    q.coeff (Multiaffine.squarefreeExponent {0, 1, 2, 3}), fun a b c d ↦ ?_⟩
  have h1 := hs b c d
  have h2 := hQ a b c
  have h3 := hs b c 0
  rw [fs_eval4 hq] at h1 h2 h3 ⊢
  linear_combination h1 + h2 - h3

/-- **Coefficient form, case I** (any field): a multi-affine `q` with
`q(0,b,c,d) = ν L₁(b) L₂(c)` and slope `κ a U(b) V(c)` is `ν L₁ L₂ + a E(b, c) + κ a d U V` for a
bilinear `E`. Project-local (S3.N2-CAC fully split). -/
theorem exists_eval_fullSplit_I {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {ν κ l₀ l₁ m₀ m₁ u₀ u₁ v₀ v₁ : K}
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c))
    (hQ : ∀ a b c : K, q4Slope q a b c = κ * a * (u₀ + u₁ * b) * (v₀ + v₁ * c)) :
    ∃ e₀ e₁ e₂ e₃ : K, ∀ a b c d : K, eval ![a, b, c, d] q =
      ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) + a * (e₀ + e₁ * b + e₂ * c + e₃ * b * c) +
        κ * a * d * (u₀ + u₁ * b) * (v₀ + v₁ * c) := by
  refine ⟨q.coeff (Multiaffine.squarefreeExponent {0}),
    q.coeff (Multiaffine.squarefreeExponent {0, 1}),
    q.coeff (Multiaffine.squarefreeExponent {0, 2}),
    q.coeff (Multiaffine.squarefreeExponent {0, 1, 2}), fun a b c d ↦ ?_⟩
  have h1 := hs b c 0
  have h2 := hQ a b c
  rw [q4Slope] at h2
  simp only [fs_eval4 hq] at h1 h2 ⊢
  linear_combination h1 + d * h2

/-- **Root placement in coefficient form (M)** (any field): if
`s (ν l₀ (m₀ + m₁ c) + a A(c)) + n a D(c) = 0` for all `a, c`, with `ν ≠ 0` and `(m₀, m₁) ≠ 0`,
then `s l₀ = 0` and `s A + n D = 0`. Project-local (S3.N2-CAC fully split). -/
theorem root_coeffs_of_affine_pencil {ν l₀ m₀ m₁ s n : K} {A D : K → K} (hν : ν ≠ 0)
    (hM : m₀ ≠ 0 ∨ m₁ ≠ 0)
    (h : ∀ a c : K, s * (ν * l₀ * (m₀ + m₁ * c) + a * A c) + n * a * D c = 0) :
    s * l₀ = 0 ∧ ∀ c : K, s * A c + n * D c = 0 := by
  obtain ⟨c₀, hc₀⟩ := fs_affine_ne hM
  refine ⟨?_, fun c ↦ by linear_combination h 1 c - h 0 c⟩
  have e : (s * l₀) * (ν * (m₀ + m₁ * c₀)) = 0 := by linear_combination h 0 c₀
  exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero hν hc₀)

/-- **Nonzero factors under a pullback fixing `0`** (any field): if `(l₀, l₁) ≠ 0` and
`u z ≠ 0` then `(l₀ z, l₀ w + l₁ u) ≠ 0`. Project-local (used with
`fullSplit_mobPull4_fix0`). -/
theorem fullSplit_factor_ne_zero {l₀ l₁ u w z : K} (hl : l₀ ≠ 0 ∨ l₁ ≠ 0) (huz : u * z ≠ 0) :
    l₀ * z ≠ 0 ∨ l₀ * w + l₁ * u ≠ 0 := by
  by_cases h0 : l₀ = 0
  · subst h0
    refine Or.inr ?_
    simpa using mul_ne_zero (hl.resolve_left (fun h ↦ h rfl)) (left_ne_zero_of_mul huz)
  · exact Or.inl (mul_ne_zero h0 (right_ne_zero_of_mul huz))

end

end IntegrableSystems.CubeType
