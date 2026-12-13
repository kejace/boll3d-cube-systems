module

public import IntegrableSystems.Classification.CubeTypePlusPlusPlusSlices
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The class `(+++)`: first-order constraints at a degree-one end

If a coefficient vector `c` with cross vanishing vanishes below degree `d`, then the pair
(degree-`d` slice, degree-`(d+1)` slice) satisfies the linearized cross-vanishing equations.

* `crossFirst a b z i j`: the `ε`-coefficient of the generic cross value of `homogC (a + ε b)`
  over the dual numbers `K[ε]` (Mathlib `DualNumber`);
* `crossG_dilatedCoeff_eq_zero`: the dilated cross polynomial over `K[X]` vanishes (the
  intermediate step of `crossPoly_lowPart_vanish`);
* `crossPoly_lowPart_firstOrder_vanish`: the adjacent-slice first-order constraint.
* the degree-one base `pppE1Coeff k` (`k e₁`), the probes `pppS1`, `pppP12` and the K2 table
  `crossFirst_e1_quadratic_S1`, `crossFirst_e1_quadratic_P12` (values `2 k⁷ (c − a)`,
  `2 k⁷ (b − a)`);
* `ppp_end_quadratic_symmetric`: a `(+++)`-signed `c` with `c ∅ = 0`, `c {0} ≠ 0` and cross
  vanishing has `c {0,1} = c {0,4} = c {0,7}` (characteristic `0`);
* stretch: the quartic form `pppQ4HR` over any ring, the K4 table `crossFirst_e1_quartic`
  (probes `pppS12`, `pppS123`, `pppP1213`, `pppS1P12`), the degree-one/degree-four extraction
  `crossPoly_lowPart_one_four_vanish`, the bridge `ppp_lowPart_four`, and
  `ppp_end_quartic_eq_zero`: if moreover `lowPart c 2 = 0`, then `lowPart c 4 = 0`.

Scope: first-order constraints and the quadratic and quartic end consequences only. The
classification of the ends, the root patterns `(1⁸)`, `(4,1⁴)`, HC4, the `(+++)` cover, O2 and
BHCC are open. Nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine IntegrableSystems.CubeType.Symmetry
open SymmetricOctic (lowerVecVal)
open TrivSqZeroExt

/-! ## Project-local Mathlib supplement — first-order cross values over the dual numbers -/

section FirstOrder

variable {K : Type*} [Field K]

/-- **First-order cross value**: the `ε`-coefficient of
`crossG (homogC (a + ε b)) (z, 1)` computed in the dual numbers `K[ε]`. Project-local: the
linearization of the cross value at `a` in the direction `b`. -/
def crossFirst (a b : Finset (Fin 8) → K) (z : Fin 11 → K) (i j : Fin 4) : K :=
  (crossG (homogC fun S ↦ (inl (a S) + inr (b S) : DualNumber K)) (fun k ↦ inl (z k)) 1 i j).snd

open Polynomial in
/-- **The dilated cross polynomial vanishes**: over an infinite field, if `c_S = 0` for
`|S| < d` and `C_ij(residual c)` vanishes at every point, then
`crossG (homogC (S ↦ c_S X^(|S|-d))) (z, 1) i j = 0` in `K[X]`. -/
theorem crossG_dilatedCoeff_eq_zero [Infinite K] {c : Coefficients (Fin 8) K} {d : ℕ}
    (hc : ∀ S : Finset (Fin 8), S.card < d → c S = 0) (i j : Fin 4)
    (h : ∀ z : Fin 11 → K, eval z (crossPoly (residual c) i j) = 0) (z : Fin 11 → K) :
    crossG (homogC fun S ↦ Polynomial.C (c S) * Polynomial.X ^ (S.card - d))
      (fun k ↦ Polynomial.C (z k)) 1 i j = 0 := by
  have ht : ∀ n e : Fin 8 → K[X],
      homogC (fun S ↦ Polynomial.C (c S)) (fun k ↦ Polynomial.X * n k) e =
        Polynomial.X ^ d *
          homogC (fun S ↦ Polynomial.C (c S) * Polynomial.X ^ (S.card - d)) n e := by
    intro n e
    rw [homogC, homogC, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [prod_mul_distrib, prod_const]
    by_cases hS : S.card < d
    · rw [hc S hS]; simp
    · rw [show (Polynomial.X : K[X]) ^ S.card = Polynomial.X ^ d * Polynomial.X ^ (S.card - d) by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
  have hdil := crossG_dilate 1 (pairAffine_homogC _) (pairHomog_homogC _) (pairHomog_homogC _) ht
    (fun k ↦ Polynomial.C (z k)) i j
  have hS0 : crossG (homogC fun S ↦ Polynomial.C (c S))
      (fun k ↦ Polynomial.X * Polynomial.C (z k)) 1 i j = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom,
      crossG_map _ _ _ (fun n e ↦ homogC_map _ _ n e)]
    have e1 : (fun k ↦ evalRingHom t (Polynomial.X * Polynomial.C (z k))) = fun k ↦ t * z k := by
      ext k
      simp only [coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have e2 : (fun k ↦ evalRingHom t ((1 : Fin 11 → K[X]) k)) = (1 : Fin 11 → K) := by
      ext k; simp
    have e3 : (fun S ↦ evalRingHom t (Polynomial.C (c S))) = c := by ext S; simp
    have hres : homog (A := K) (residual c) = homogC c := by
      funext n d
      rw [homog_residual]
      rfl
    rw [e1, e2, e3, ← hres, ← eval_crossPoly_eq_crossG]
    exact h _
  have h2 : Polynomial.X ^ (8 * d) * crossG (homogC fun S ↦
      Polynomial.C (c S) * Polynomial.X ^ (S.card - d)) (fun k ↦ Polynomial.C (z k)) 1 i j =
      0 := by
    rw [← hdil, hS0, mul_zero]
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)

open Polynomial in
/-- **Adjacent-slice first-order constraint**: under the hypotheses of
`crossG_dilatedCoeff_eq_zero`, `crossFirst (lowPart c d) (lowPart c (d+1)) z i j = 0` for every
`z`. Proof: map the dilated identity along `X ↦ ε`. -/
theorem crossPoly_lowPart_firstOrder_vanish [Infinite K] {c : Coefficients (Fin 8) K} {d : ℕ}
    (hc : ∀ S : Finset (Fin 8), S.card < d → c S = 0) (i j : Fin 4)
    (h : ∀ z : Fin 11 → K, eval z (crossPoly (residual c) i j) = 0) (z : Fin 11 → K) :
    crossFirst (lowPart c d) (lowPart c (d + 1)) z i j = 0 := by
  set f : K[X] →+* DualNumber K :=
    (Polynomial.aeval (R := K) (DualNumber.eps : DualNumber K)).toRingHom with hf
  have hfa : ∀ p : K[X], f p = Polynomial.aeval (R := K) (DualNumber.eps : DualNumber K) p :=
    fun _ ↦ rfl
  have h0 := congrArg f (crossG_dilatedCoeff_eq_zero hc i j h z)
  rw [map_zero, crossG_map _ _ _ (fun n e ↦ homogC_map _ _ n e)] at h0
  have e1 : (fun k ↦ f (Polynomial.C (z k))) = fun k ↦ inl (z k) := by
    funext k
    rw [hfa, Polynomial.aeval_C, TrivSqZeroExt.algebraMap_eq_inl]
  have e2 : (fun k ↦ f ((1 : Fin 11 → K[X]) k)) = (1 : Fin 11 → DualNumber K) := by
    funext k
    simp
  have e3 : (fun S ↦ f (Polynomial.C (c S) * Polynomial.X ^ (S.card - d))) =
      fun S ↦ (inl (lowPart c d S) + inr (lowPart c (d + 1) S) : DualNumber K) := by
    funext S
    rw [hfa, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      TrivSqZeroExt.algebraMap_eq_inl]
    simp only [lowPart]
    rcases lt_trichotomy S.card d with hlt | heq | hgt
    · rw [hc S hlt]
      simp [show S.card ≠ d by omega, show S.card ≠ d + 1 by omega]
    · simp [heq]
    · rcases Nat.lt_or_ge S.card (d + 2) with h1 | h2
      · have h1' : S.card = d + 1 := by omega
        rw [h1', show d + 1 - d = 1 by omega, pow_one]
        simp only [show d + 1 ≠ d by omega, ↓reduceIte, inl_zero, zero_add]
        rw [DualNumber.inr_eq_smul_eps, ← smul_eq_mul, ← TrivSqZeroExt.algebraMap_eq_inl,
          Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
      · obtain ⟨m, hm⟩ : ∃ m, S.card - d = m + 2 := ⟨S.card - d - 2, by omega⟩
        rw [hm, pow_add, sq, DualNumber.eps_mul_eps]
        simp [show S.card ≠ d by omega, show S.card ≠ d + 1 by omega]
  rw [e1, e2, e3] at h0
  unfold crossFirst
  rw [h0]
  rfl

end FirstOrder

/-! ## Project-local Mathlib supplement — the degree-one base vector and explicit forms -/

section Forms

variable {A : Type*} [CommRing A]

private theorem endsSumOfListMul (L : List (Finset (Fin 8) × ℤ)) (g : Finset (Fin 8) → A) :
    ∑ S : Finset (Fin 8), ((ofList L S : ℤ) : A) * g S = (L.map fun p ↦ (p.2 : A) * g p.1).sum := by
  induction L with
  | nil => simp [ofList]
  | cons p L ih =>
    simp only [ofList, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    rw [← ih]
    simp only [add_mul, Finset.sum_add_distrib, apply_ite (Int.cast (R := A)), Int.cast_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem endsProdMemCompl (S : Finset (Fin 8)) (n e : Fin 8 → A) :
    (∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, e i = ∏ i, if i ∈ S then n i else e i := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

private theorem homogC_ofList (L : List (Finset (Fin 8) × ℤ)) (n e : Fin 8 → A) :
    homogC (fun S ↦ ((ofList L S : ℤ) : A)) n e =
      (L.map fun p ↦ (p.2 : A) * ∏ i, if i ∈ p.1 then n i else e i).sum := by
  simp only [homogC, endsProdMemCompl]
  exact endsSumOfListMul L _

private theorem homogC_add' (x y : Finset (Fin 8) → A) (n e : Fin 8 → A) :
    homogC (fun S ↦ x S + y S) n e = homogC x n e + homogC y n e := by
  simp only [homogC, add_mul, Finset.sum_add_distrib]

private theorem homogC_mul_left (u : A) (x : Finset (Fin 8) → A) (n e : Fin 8 → A) :
    homogC (fun S ↦ u * x S) n e = u * homogC x n e := by
  simp only [homogC, Finset.mul_sum, mul_assoc]

/-- The explicit homogenized degree-one sum `e₁ = ∑_i x_i`, over any ring. -/
def pppE1H (n e : Fin 8 → A) : A :=
  n 0 * e 1 * e 2 * e 3 * e 4 * e 5 * e 6 * e 7 + e 0 * n 1 * e 2 * e 3 * e 4 * e 5 * e 6 * e 7 +
  e 0 * e 1 * n 2 * e 3 * e 4 * e 5 * e 6 * e 7 + e 0 * e 1 * e 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
  e 0 * e 1 * e 2 * e 3 * n 4 * e 5 * e 6 * e 7 + e 0 * e 1 * e 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
  e 0 * e 1 * e 2 * e 3 * e 4 * e 5 * n 6 * e 7 + e 0 * e 1 * e 2 * e 3 * e 4 * e 5 * e 6 * n 7

end Forms

section FormsK

variable {K : Type*} [Field K]

/-- The singleton terms of `e₁`. -/
def pppE1Terms : List (Finset (Fin 8) × ℤ) :=
  [({0}, 1), ({1}, 1), ({2}, 1), ({3}, 1), ({4}, 1), ({5}, 1), ({6}, 1), ({7}, 1)]

/-- The degree-one base vector `k e₁`: value `k` on every singleton, `0` elsewhere. -/
def pppE1Coeff (k : K) : Coefficients (Fin 8) K := fun S ↦ if S.card = 1 then k else 0

private theorem pppE1Terms_ofList :
    ∀ S : Finset (Fin 8), ofList pppE1Terms S = if S.card = 1 then 1 else 0 := by
  decide +kernel

private theorem pppE1Coeff_eq (k : K) (S : Finset (Fin 8)) :
    pppE1Coeff k S = k * (ofList pppE1Terms S : K) := by
  rw [pppE1Terms_ofList, pppE1Coeff]
  split_ifs <;> simp

/-- **Dual-number form** of `homogC (k e₁ + ε pppQ2Coeff a b c)`. -/
theorem homogC_e1_q2 (k a b c : K) (n e : Fin 8 → DualNumber K) :
    homogC (fun S ↦ (inl (pppE1Coeff k S) + inr (pppQ2Coeff a b c S) : DualNumber K)) n e =
      inl k * pppE1H n e + DualNumber.eps * pppQ2H (inl a) (inl b) (inl c) n e := by
  have h1 : ∀ S, (inl (pppE1Coeff k S) + inr (pppQ2Coeff a b c S) : DualNumber K) =
      inl k * ((ofList pppE1Terms S : ℤ) : DualNumber K) +
        DualNumber.eps * (inl a * ((ofList (pppTerms 0) S : ℤ) : DualNumber K) +
          inl b * ((ofList (pppTerms 1) S : ℤ) : DualNumber K) +
          inl c * ((ofList (pppTerms 2) S : ℤ) : DualNumber K)) := by
    intro S
    ext <;> simp [pppE1Coeff_eq, pppQ2Coeff]
  rw [funext h1, homogC_add', homogC_mul_left, homogC_mul_left, homogC_add', homogC_add',
    homogC_mul_left, homogC_mul_left, homogC_mul_left, homogC_ofList, homogC_ofList,
    homogC_ofList, homogC_ofList]
  simp [pppTerms, pppE1Terms, Fin.prod_univ_eight, pppQ2H, pppE1H]
  ring

end FormsK

/-! ## Project-local Mathlib supplement — the K2 table -/

section K2

variable {K : Type*} [Field K]

/-- The probe point `S₁ = (0; 1, 0, 0, 0; 0, …, 0)`. -/
def pppS1 : Fin 11 → K := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The probe point `P₁₂ = (0; 0, 0, 0, 0; 1, 0, …, 0)`. -/
def pppP12 : Fin 11 → K := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

/-- The dual-number form of `k e₁ + ε pppQ2Coeff a b c`. -/
private def e1q2H (k a b c : K) (n e : Fin 8 → DualNumber K) : DualNumber K :=
  inl k * pppE1H n e + DualNumber.eps * pppQ2H (inl a) (inl b) (inl c) n e

private theorem homogC_e1q2H (k a b c : K) :
    (homogC fun S ↦ (inl (pppE1Coeff k S) + inr (pppQ2Coeff a b c S) : DualNumber K)) =
      e1q2H k a b c :=
  funext₂ (homogC_e1_q2 k a b c)

/-- **K2 table, first entry**: `crossFirst (k e₁) (pppQ2Coeff a b c) S₁ 0 1 = 2 k⁷ (c − a)`. -/
theorem crossFirst_e1_quadratic_S1 (k a b c : K) :
    crossFirst (pppE1Coeff k) (pppQ2Coeff a b c) pppS1 0 1 = 2 * k ^ 7 * (c - a) := by
  unfold crossFirst
  rw [homogC_e1q2H]
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 ℓ =
      ![inl k, inl k, inl k, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [e1q2H, lowerBG, lowerVecVal, pppE1H, pppQ2H, pppS1]
  have hA : ∀ ℓ, lowerAG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 ℓ =
      ![inl k + DualNumber.eps * inl b, inl k + DualNumber.eps * inl b,
        inl k + DualNumber.eps * inl b, inl k] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [e1q2H, lowerAG, lowerVecVal, pppE1H, pppQ2H, pppS1]
  have hB0 : e1q2H k a b c (upperNG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 0 0)
      (upperDG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 1 0) =
      inl (-2 * k ^ 4) + DualNumber.eps * inl (-3 * k ^ 3 * b) := by
    simp only [upperNG, upperDG, hB, hA]
    ext <;> simp [e1q2H, pppE1H, pppQ2H, pppS1] <;> ring
  have hB1 : e1q2H k a b c (upperNG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 0 1)
      (upperDG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 1 1) =
      inl (-2 * k ^ 4) + DualNumber.eps * inl (-k ^ 3 * b) := by
    simp only [upperNG, upperDG, hB, hA]
    ext <;> simp [e1q2H, pppE1H, pppQ2H, pppS1] <;> ring
  have hA0 : e1q2H k a b c (upperNG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 1 0)
      (upperDG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 0 0) =
      inl (k ^ 4) + DualNumber.eps * inl (k ^ 3 * (3 * b - 3 * a + c)) := by
    simp only [upperNG, upperDG, hB, hA]
    ext <;> simp [e1q2H, pppE1H, pppQ2H, pppS1] <;> ring
  have hA1 : e1q2H k a b c (upperNG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 1 1)
      (upperDG (e1q2H k a b c) (fun i ↦ inl (pppS1 i)) 1 0 1) =
      inl (k ^ 4) + DualNumber.eps * inl (k ^ 3 * (2 * b - 2 * a)) := by
    simp only [upperNG, upperDG, hB, hA]
    ext <;> simp [e1q2H, pppE1H, pppQ2H, pppS1] <;> ring
  rw [hB0, hB1, hA0, hA1]
  simp
  ring

/-- **K2 table, second entry**: `crossFirst (k e₁) (pppQ2Coeff a b c) P₁₂ 0 2 = 2 k⁷ (b − a)`. -/
theorem crossFirst_e1_quadratic_P12 (k a b c : K) :
    crossFirst (pppE1Coeff k) (pppQ2Coeff a b c) pppP12 0 2 = 2 * k ^ 7 * (b - a) := by
  unfold crossFirst
  rw [homogC_e1q2H]
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 ℓ =
      ![inl k, inl k, 0, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [e1q2H, lowerBG, lowerVecVal, pppE1H, pppQ2H, pppP12]
  have hA : ∀ ℓ, lowerAG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 ℓ =
      ![inl k + DualNumber.eps * inl a, inl k + DualNumber.eps * inl a, inl k, inl k] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [e1q2H, lowerAG, lowerVecVal, pppE1H, pppQ2H, pppP12]
  have hB0 : e1q2H k a b c (upperNG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 0 0)
      (upperDG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 1 0) =
      inl (-k ^ 4) + DualNumber.eps * inl (k ^ 3 * (b - 2 * a)) := by
    simp only [upperNG, upperDG, hB, hA]
    ext <;> simp [e1q2H, pppE1H, pppQ2H, pppP12] <;> ring
  have hB2 : e1q2H k a b c (upperNG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 0 2)
      (upperDG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 1 2) =
      inl (-k ^ 4) := by
    simp only [upperNG, upperDG, hB, hA]
    ext
    · simp [e1q2H, pppE1H, pppQ2H, pppP12]
      ring
    · simp [e1q2H, pppE1H, pppQ2H, pppP12]
  have hA0 : e1q2H k a b c (upperNG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 1 0)
      (upperDG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 0 0) =
      inl (k ^ 4) + DualNumber.eps * inl (k ^ 3 * b) := by
    simp only [upperNG, upperDG, hB, hA]
    ext <;> simp [e1q2H, pppE1H, pppQ2H, pppP12] <;> ring
  have hA2 : e1q2H k a b c (upperNG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 1 2)
      (upperDG (e1q2H k a b c) (fun i ↦ inl (pppP12 i)) 1 0 2) =
      inl (k ^ 4) := by
    simp only [upperNG, upperDG, hB, hA]
    ext <;> simp [e1q2H, pppE1H, pppQ2H, pppP12] <;> ring
  rw [hB0, hB2, hA0, hA2]
  simp
  ring

end K2

/-! ## Project-local Mathlib supplement — the quadratic end constraint -/

section EndQuadratic

variable {K : Type*} [Field K]

private theorem pppTable_idx_one :
    ∀ S : Finset (Fin 8), S.card = 1 → pppTable.idx S = 1 := by
  decide +kernel

/-- A `(+++)`-signed vector takes the value `c {0}` on every singleton. -/
theorem ppp_singleton_eq {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    {S : Finset (Fin 8)} (hS : S.card = 1) : c S = c {0} := by
  rw [← OrbitTable.lift_rep pppTable_valid c hc (Or.inr pppTable_sgn) S]
  simp only [OrbitTable.lift, OrbitTable.extend, pppTable_sgn_one, Int.cast_one, one_mul,
    pppTable_idx_one S hS]
  simp only [show 1 < pppTable.k from by decide, ↓reduceDIte]
  rfl

/-- **Degree-one coordinates**: the degree-one slice of a `(+++)`-signed vector is
`pppE1Coeff (c {0})`. -/
theorem ppp_lowPart_one {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c) :
    lowPart c 1 = pppE1Coeff (c {0}) := by
  funext S
  simp only [lowPart, pppE1Coeff]
  split_ifs with hS
  · exact ppp_singleton_eq hc hS
  · rfl

/-- **Quadratic coordinates of the slice**: the degree-two slice of a `(+++)`-signed vector is
`pppQ2Coeff (c {0,1}) (c {0,4}) (c {0,7})`. -/
theorem ppp_lowPart_two {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c) :
    lowPart c 2 = pppQ2Coeff (c {0, 1}) (c {0, 4}) (c {0, 7}) := by
  have hl : lowPart (lowPart c 2) 2 = lowPart c 2 := by
    funext S; simp only [lowPart]; split_ifs <;> rfl
  rw [ppp_eq_pppQ2Coeff (lowPart_signed hc 2) hl]
  simp [lowPart]

/-- **A degree-one `(+++)` end forces a symmetric quadratic slice** (characteristic `0`): if `c`
is `(+++)`-signed with `c ∅ = 0`, `c {0} ≠ 0` and cross vanishing of `residual c`, then
`c {0,1} = c {0,4} = c {0,7}`. Scope: a first-order end constraint only; not a classification
of the ends, not HC4, not BHCC. -/
theorem ppp_end_quadratic_symmetric [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (h0 : c ∅ = 0) (h1 : c {0} ≠ 0)
    (hcv : MppCrossVanish (residual c)) : c {0, 1} = c {0, 4} ∧ c {0, 1} = c {0, 7} := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hlow : ∀ S : Finset (Fin 8), S.card < 1 → c S = 0 := by
    intro S hS
    rw [Finset.card_eq_zero.mp (show S.card = 0 by omega)]
    exact h0
  have hF : ∀ (z : Fin 11 → K) (j : Fin 4),
      crossFirst (pppE1Coeff (c {0})) (pppQ2Coeff (c {0, 1}) (c {0, 4}) (c {0, 7})) z 0 j = 0 := by
    intro z j
    rw [← ppp_lowPart_one hc, ← ppp_lowPart_two hc]
    exact crossPoly_lowPart_firstOrder_vanish hlow 0 j (fun z ↦ hcv z j) z
  have hS := hF pppS1 1
  have hP := hF pppP12 2
  rw [crossFirst_e1_quadratic_S1] at hS
  rw [crossFirst_e1_quadratic_P12] at hP
  have hk : (2 : K) * c {0} ^ 7 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ h1)
  constructor
  · have := (mul_eq_zero.mp hP).resolve_left hk
    exact (sub_eq_zero.mp this).symm
  · have := (mul_eq_zero.mp hS).resolve_left hk
    exact (sub_eq_zero.mp this).symm

end EndQuadratic

/-! ## Project-local Mathlib supplement — the quartic perturbation over any ring -/

section QuarticForm

variable {R : Type*} [CommRing R]

/-- The explicit homogenized `(+++)` quartic form over any commutative ring (the ring version of
`pppQ4H`, needed over the dual numbers). -/
def pppQ4HR (A B C D E F : R) (n e : Fin 8 → R) : R :=
  A * (n 0 * n 1 * n 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * n 4 * n 5 * n 6 * n 7) +
  B * (n 0 * n 1 * n 2 * e 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * e 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * e 4 * n 5 * n 6 * n 7) +
  C * (n 0 * n 1 * n 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * n 1 * n 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
      n 0 * n 1 * e 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      n 0 * n 1 * e 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * n 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * n 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * n 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * e 2 * e 3 * e 4 * n 5 * n 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * e 3 * e 4 * n 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * e 5 * n 6 * n 7) +
  D * (n 0 * n 1 * n 2 * e 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * n 1 * e 2 * n 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * n 1 * e 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      n 0 * e 1 * n 2 * n 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * e 1 * n 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * n 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * n 4 * e 5 * n 6 * e 7 +
      n 0 * e 1 * e 2 * e 3 * n 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * e 3 * n 4 * e 5 * n 6 * n 7 +
      n 0 * e 1 * e 2 * e 3 * e 4 * n 5 * n 6 * n 7 +
      e 0 * n 1 * n 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * n 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * n 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * e 2 * n 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * n 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * n 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * n 5 * n 6 * e 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * n 5 * n 6 * e 7) +
  E * (n 0 * n 1 * e 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * n 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * n 3 * n 4 * n 5 * e 6 * e 7) +
  F * (n 0 * e 1 * e 2 * e 3 * n 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * n 3 * e 4 * e 5 * e 6 * n 7)

end QuarticForm

section QuarticFormK

variable {K : Type*} [Field K]

/-- **Dual-number form** of `homogC (k e₁ + ε pppQ4Coeff A … F)`. -/
theorem homogC_e1_q4 (k A B C D E F : K) (n e : Fin 8 → DualNumber K) :
    homogC (fun S ↦ (inl (pppE1Coeff k S) + inr (pppQ4Coeff A B C D E F S) : DualNumber K)) n e =
      inl k * pppE1H n e +
        DualNumber.eps * pppQ4HR (inl A) (inl B) (inl C) (inl D) (inl E) (inl F) n e := by
  have h1 : ∀ S, (inl (pppE1Coeff k S) + inr (pppQ4Coeff A B C D E F S) : DualNumber K) =
      inl k * ((ofList pppE1Terms S : ℤ) : DualNumber K) +
        DualNumber.eps * (inl A * ((ofList (pppQ4Terms 0) S : ℤ) : DualNumber K) +
          inl B * ((ofList (pppQ4Terms 1) S : ℤ) : DualNumber K) +
          inl C * ((ofList (pppQ4Terms 2) S : ℤ) : DualNumber K) +
          inl D * ((ofList (pppQ4Terms 3) S : ℤ) : DualNumber K) +
          inl E * ((ofList (pppQ4Terms 4) S : ℤ) : DualNumber K) +
          inl F * ((ofList (pppQ4Terms 5) S : ℤ) : DualNumber K)) := by
    intro S
    ext <;> simp [pppE1Coeff_eq, pppQ4Coeff]
  rw [funext h1, homogC_add', homogC_mul_left, homogC_mul_left, homogC_add', homogC_add',
    homogC_add', homogC_add', homogC_add', homogC_mul_left, homogC_mul_left, homogC_mul_left,
    homogC_mul_left, homogC_mul_left, homogC_mul_left, homogC_ofList, homogC_ofList,
    homogC_ofList, homogC_ofList, homogC_ofList, homogC_ofList, homogC_ofList]
  simp [pppQ4Terms, pppE1Terms, Fin.prod_univ_eight, pppQ4HR, pppE1H]
  ring

end QuarticFormK

/-! ## Project-local Mathlib supplement — the K4 table -/

section K4

variable {K : Type*} [Field K]

/-- The probe point `S₁₂ = (0; 1, 1, 0, 0; 0, …, 0)`. -/
def pppS12 : Fin 11 → K := ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The probe point `S₁₂₃ = (0; 1, 1, 1, 0; 0, …, 0)`. -/
def pppS123 : Fin 11 → K := ![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]

/-- The probe point `P₁₂₁₃ = (0; 0, 0, 0, 0; 1, 1, 0, …, 0)`. -/
def pppP1213 : Fin 11 → K := ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]

/-- The probe point `S₁P₁₂ = (0; 1, 0, 0, 0; 1, 0, …, 0)`. -/
def pppS1P12 : Fin 11 → K := ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]

/-- The dual-number form of `k e₁ + ε pppQ4Coeff A … F`. -/
private def e1q4H (k A B C D E F : K) (n e : Fin 8 → DualNumber K) : DualNumber K :=
  inl k * pppE1H n e +
    DualNumber.eps * pppQ4HR (inl A) (inl B) (inl C) (inl D) (inl E) (inl F) n e

private theorem homogC_e1q4H (k A B C D E F : K) :
    (homogC fun S ↦
      (inl (pppE1Coeff k S) + inr (pppQ4Coeff A B C D E F S) : DualNumber K)) =
      e1q4H k A B C D E F :=
  funext₂ (homogC_e1_q4 k A B C D E F)

set_option maxHeartbeats 1000000 in
private theorem crossFirst_e1_quartic_S1 (k A B C D E F : K) :
    crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppS1 0 1 =
      k ^ 7 * (-2 * A + 6 * D - F) := by
  unfold crossFirst
  rw [homogC_e1q4H]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal]
  simp [e1q4H, pppE1H, pppQ4HR, pppS1]
  ring

set_option maxHeartbeats 1000000 in
private theorem crossFirst_e1_quartic_P12 (k A B C D E F : K) :
    crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppP12 0 2 = k ^ 7 * B := by
  unfold crossFirst
  rw [homogC_e1q4H]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal]
  simp [e1q4H, pppE1H, pppQ4HR, pppP12]
  ring

set_option maxHeartbeats 1000000 in
private theorem crossFirst_e1_quartic_S12 (k A B C D E F : K) :
    crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppS12 0 2 =
      k ^ 7 * (-8 * A + 32 * D - 4 * F) := by
  unfold crossFirst
  rw [homogC_e1q4H]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal]
  simp [e1q4H, pppE1H, pppQ4HR, pppS12]
  ring

set_option maxHeartbeats 1000000 in
private theorem crossFirst_e1_quartic_S123 (k A B C D E F : K) :
    crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppS123 0 3 =
      k ^ 7 * (-24 * A + 96 * D - 9 * F) := by
  unfold crossFirst
  rw [homogC_e1q4H]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal]
  simp [e1q4H, pppE1H, pppQ4HR, pppS123]
  ring

set_option maxHeartbeats 1000000 in
private theorem crossFirst_e1_quartic_P1213 (k A B C D E F : K) :
    crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppP1213 0 3 =
      k ^ 7 * (-8 * A + 8 * B + 16 * C - 8 * D + E) := by
  unfold crossFirst
  rw [homogC_e1q4H]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal]
  simp [e1q4H, pppE1H, pppQ4HR, pppP1213]
  ring

set_option maxHeartbeats 1000000 in
private theorem crossFirst_e1_quartic_S1P12 (k A B C D E F : K) :
    crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppS1P12 0 1 =
      k ^ 7 * (-8 * A + 24 * D - 3 * E - 4 * F) := by
  unfold crossFirst
  rw [homogC_e1q4H]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal]
  simp [e1q4H, pppE1H, pppQ4HR, pppS1P12]
  ring

/-- **K4 table**: the first-order cross values of the quartic perturbation `pppQ4Coeff A … F`
at the base `k e₁`, at `S₁` (0,1), `P₁₂` (0,2), `S₁₂` (0,2), `S₁₂₃` (0,3), `P₁₂₁₃` (0,3) and
`S₁P₁₂` (0,1). -/
theorem crossFirst_e1_quartic (k A B C D E F : K) :
    crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppS1 0 1 =
        k ^ 7 * (-2 * A + 6 * D - F) ∧
      crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppP12 0 2 = k ^ 7 * B ∧
      crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppS12 0 2 =
        k ^ 7 * (-8 * A + 32 * D - 4 * F) ∧
      crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppS123 0 3 =
        k ^ 7 * (-24 * A + 96 * D - 9 * F) ∧
      crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppP1213 0 3 =
        k ^ 7 * (-8 * A + 8 * B + 16 * C - 8 * D + E) ∧
      crossFirst (pppE1Coeff k) (pppQ4Coeff A B C D E F) pppS1P12 0 1 =
        k ^ 7 * (-8 * A + 24 * D - 3 * E - 4 * F) := by
  exact ⟨crossFirst_e1_quartic_S1 .., crossFirst_e1_quartic_P12 ..,
    crossFirst_e1_quartic_S12 .., crossFirst_e1_quartic_S123 ..,
    crossFirst_e1_quartic_P1213 .., crossFirst_e1_quartic_S1P12 ..⟩

end K4

/-! ## Project-local Mathlib supplement — the degree-one/degree-four extraction -/

section OneFour

variable {K : Type*} [Field K]

open Polynomial

/-- The subring of polynomials with zero linear coefficient. -/
private def noLin (K : Type*) [Field K] : Subring K[X] where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' := by
    intro p q hp hq
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    change (p * q).coeff 1 = 0
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hp, hq]
  one_mem' := by simp [Polynomial.coeff_one]
  add_mem' := by
    intro p q hp hq
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    change (p + q).coeff 1 = 0
    rw [Polynomial.coeff_add, hp, hq, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro p hp
    change p.coeff 1 = 0 at hp
    change (-p).coeff 1 = 0
    rw [Polynomial.coeff_neg, hp, neg_zero]

/-- On `noLin`, `p ↦ p₀ + p₃ ε` is a ring homomorphism to the dual numbers. -/
private def noLinHom (K : Type*) [Field K] : noLin K →+* DualNumber K where
  toFun p := inl ((p : K[X]).coeff 0) + inr ((p : K[X]).coeff 3)
  map_one' := by ext <;> simp [Polynomial.coeff_one]
  map_mul' := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    simp only [Subring.coe_mul]
    ext
    · simp [Polynomial.mul_coeff_zero]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, DualNumber.snd_mul, fst_add, fst_inl,
        fst_inr, add_zero]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hp, hq]
  map_zero' := by ext <;> simp
  map_add' := by
    intro p q
    ext <;> simp

/-- **Degree-one/degree-four extraction**: over an infinite field, if `c ∅ = 0`,
`lowPart c 2 = 0` and `C_ij(residual c)` vanishes at every point, then
`crossFirst (lowPart c 1) (lowPart c 4) z i j = 0` for every `z`. -/
theorem crossPoly_lowPart_one_four_vanish [Infinite K] {c : Coefficients (Fin 8) K}
    (h0 : c ∅ = 0) (h2 : lowPart c 2 = 0) (i j : Fin 4)
    (h : ∀ z : Fin 11 → K, eval z (crossPoly (residual c) i j) = 0) (z : Fin 11 → K) :
    crossFirst (lowPart c 1) (lowPart c 4) z i j = 0 := by
  have hc : ∀ S : Finset (Fin 8), S.card < 1 → c S = 0 := by
    intro S hS
    rw [Finset.card_eq_zero.mp (show S.card = 0 by omega)]
    exact h0
  have hc2 : ∀ S : Finset (Fin 8), S.card = 2 → c S = 0 := by
    intro S hS
    have := congrFun h2 S
    simpa [lowPart, hS] using this
  have H := crossG_dilatedCoeff_eq_zero (d := 1) hc i j h z
  have hcS : ∀ S : Finset (Fin 8),
      Polynomial.C (c S) * Polynomial.X ^ (S.card - 1) ∈ noLin K := by
    intro S
    change (Polynomial.C (c S) * Polynomial.X ^ (S.card - 1)).coeff 1 = 0
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1
    · exact hc2 S (by omega)
    · rfl
  have hzS : ∀ k, Polynomial.C (z k) ∈ noLin K := by
    intro k
    change (Polynomial.C (z k)).coeff 1 = 0
    simp
  set cS : Finset (Fin 8) → noLin K := fun S ↦ ⟨_, hcS S⟩ with hcSdef
  set zS : Fin 11 → noLin K := fun k ↦ ⟨_, hzS k⟩ with hzSdef
  have hG : crossG (homogC cS) zS 1 i j = 0 := by
    apply Subtype.ext
    have := crossG_map (H := homogC cS) zS 1 (noLin K).subtype
      (fun n e ↦ homogC_map _ _ n e) i j
    simp only [Subring.coe_subtype] at this
    rw [this]
    have e1 : (fun k ↦ ((1 : Fin 11 → noLin K) k : K[X])) = 1 := by
      funext k; rfl
    rw [e1]
    exact H
  have hψ := congrArg (noLinHom K) hG
  rw [map_zero, crossG_map _ _ _ (fun n e ↦ homogC_map _ _ n e)] at hψ
  have e1 : (fun k ↦ noLinHom K (zS k)) = fun k ↦ inl (z k) := by
    funext k
    ext <;> simp [noLinHom, zS]
  have e2 : (fun k ↦ noLinHom K ((1 : Fin 11 → noLin K) k)) = 1 := by
    funext k
    exact map_one _
  have e3 : (fun S ↦ noLinHom K (cS S)) =
      fun S ↦ (inl (lowPart c 1 S) + inr (lowPart c 4 S) : DualNumber K) := by
    funext S
    ext
    · simp only [noLinHom, cS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, fst_inl,
        fst_inr, add_zero, Polynomial.coeff_C_mul_X_pow, lowPart]
      by_cases h1 : S.card = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        split_ifs with h3
        · exact hc S (by omega)
        · rfl
    · simp only [noLinHom, cS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
        snd_inr, zero_add, Polynomial.coeff_C_mul_X_pow, lowPart]
      by_cases h4 : S.card = 4
      · simp [h4]
      · have h3 : ¬ (3 = S.card - 1) := by omega
        simp only [h4, h3, ↓reduceIte]
  rw [e1, e2, e3] at hψ
  unfold crossFirst
  rw [hψ]
  rfl

end OneFour

/-! ## Project-local Mathlib supplement — the quartic end constraint -/

section EndQuartic

variable {K : Type*} [Field K]

/-- The quartic orbit sums are the six `pppTable` orbits `8, …, 13` of size-4 sets (kernel). -/
private theorem pppQ4Terms_four :
    (∀ S : Finset (Fin 8), S.card = 4 →
      8 ≤ pppTable.idx S ∧ pppTable.idx S < 14 ∧
        ∀ m : Fin 6, ofList (pppQ4Terms m) S = if pppTable.idx S = 8 + m.val then 1 else 0) ∧
    ∀ S : Finset (Fin 8), S.card ≠ 4 → ∀ m : Fin 6, ofList (pppQ4Terms m) S = 0 := by
  decide +kernel

private theorem ppp_lift' {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (S : Finset (Fin 8)) {j : ℕ} (hj : pppTable.idx S = j) (hj' : j < 22) :
    c S = c (pppTable.rep j) := by
  rw [← OrbitTable.lift_rep pppTable_valid c hc (Or.inr pppTable_sgn) S]
  simp only [OrbitTable.lift, OrbitTable.extend, pppTable_sgn_one, Int.cast_one, one_mul, hj]
  simp only [show j < pppTable.k from hj', ↓reduceDIte]

/-- **Quartic coordinates of the slice**: the degree-four slice of a `(+++)`-signed vector is
`pppQ4Coeff` of its six orbit values. -/
theorem ppp_lowPart_four {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c) :
    lowPart c 4 = pppQ4Coeff (c {0, 1, 2, 3}) (c {0, 1, 2, 4}) (c {0, 1, 2, 5}) (c {0, 1, 2, 7})
      (c {0, 1, 6, 7}) (c {0, 4, 5, 6}) := by
  funext S
  obtain ⟨h4, hne⟩ := pppQ4Terms_four
  by_cases hS : S.card = 4
  · obtain ⟨hlo, hhi, hm⟩ := h4 S hS
    have e0 := hm 0
    have e1 := hm 1
    have e2 := hm 2
    have e3 := hm 3
    have e4 := hm 4
    have e5 := hm 5
    simp only [lowPart, hS, ↓reduceIte, pppQ4Coeff, e0, e1, e2, e3, e4, e5]
    generalize ht : pppTable.idx S = t at hlo hhi
    rw [ppp_lift' hc S ht (by omega)]
    interval_cases t <;> simp <;> rfl
  · simp [lowPart, hS, pppQ4Coeff, hne S hS]

/-- **A degree-one `(+++)` end with zero quadratic slice has zero quartic slice**
(characteristic `0`): if `c` is `(+++)`-signed with `c ∅ = 0`, `c {0} ≠ 0`, `lowPart c 2 = 0`
and cross vanishing of `residual c`, then `lowPart c 4 = 0`. The cubic slice is unconstrained
here. Scope: a first-order end constraint only; not a classification of the ends, not HC4,
not BHCC. -/
theorem ppp_end_quartic_eq_zero [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (h0 : c ∅ = 0) (h1 : c {0} ≠ 0)
    (h2 : lowPart c 2 = 0) (hcv : MppCrossVanish (residual c)) : lowPart c 4 = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set A := c {0, 1, 2, 3}
  set B := c {0, 1, 2, 4}
  set C := c {0, 1, 2, 5}
  set D := c {0, 1, 2, 7}
  set E := c {0, 1, 6, 7}
  set F := c {0, 4, 5, 6}
  have hF : ∀ (z : Fin 11 → K) (j : Fin 4),
      crossFirst (pppE1Coeff (c {0})) (pppQ4Coeff A B C D E F) z 0 j = 0 := by
    intro z j
    rw [← ppp_lowPart_one hc, ← ppp_lowPart_four hc]
    exact crossPoly_lowPart_one_four_vanish h0 h2 0 j (fun z ↦ hcv z j) z
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := crossFirst_e1_quartic (c {0}) A B C D E F
  have hk : c {0} ^ 7 ≠ 0 := pow_ne_zero _ h1
  have l1 := (mul_eq_zero.mp (q1 ▸ hF pppS1 1)).resolve_left hk
  have l2 := (mul_eq_zero.mp (q2 ▸ hF pppP12 2)).resolve_left hk
  have l3 := (mul_eq_zero.mp (q3 ▸ hF pppS12 2)).resolve_left hk
  have l4 := (mul_eq_zero.mp (q4 ▸ hF pppS123 3)).resolve_left hk
  have l5 := (mul_eq_zero.mp (q5 ▸ hF pppP1213 3)).resolve_left hk
  have l6 := (mul_eq_zero.mp (q6 ▸ hF pppS1P12 1)).resolve_left hk
  have hD : (8 : K) * D = 0 := by linear_combination l3 - 4 * l1
  have hD0 : D = 0 := (mul_eq_zero.mp hD).resolve_left (by norm_num)
  have hA : (-6 : K) * A = 0 := by linear_combination l4 - 9 * l1 - 42 * hD0
  have hA0 : A = 0 := (mul_eq_zero.mp hA).resolve_left (by norm_num)
  have hF0 : F = 0 := by linear_combination -l1 - 2 * hA0 + 6 * hD0
  have hE : (-3 : K) * E = 0 := by linear_combination l6 + 8 * hA0 - 24 * hD0 + 4 * hF0
  have hE0 : E = 0 := (mul_eq_zero.mp hE).resolve_left (by norm_num)
  have hC : (16 : K) * C = 0 := by linear_combination l5 + 8 * hA0 - 8 * l2 + 8 * hD0 - hE0
  have hC0 : C = 0 := (mul_eq_zero.mp hC).resolve_left (by norm_num)
  rw [ppp_lowPart_four hc]
  change pppQ4Coeff A B C D E F = 0
  rw [hA0, l2, hC0, hD0, hE0, hF0]
  funext S
  simp [pppQ4Coeff]

end EndQuartic

end IntegrableSystems.CubeType
