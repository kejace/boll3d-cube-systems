module

public import IntegrableSystems.Classification.CubeTypeGauge

/-!
# The class `(−++)`: cross-only exclusion of the homogeneous quadratic, cubic and quartic slices

For the `(−++)` coordinates `mppEquation α τ` we prove, from *cross vanishing alone*
(`MppCrossVanish`, the vanishing of `C₀ⱼ` at every point, a consequence of generic agreement by
`mppCrossVanish_of_genericAgree`):

* the homogenization `homog_mppEquation` (infinite field) of `mppEquation α τ` as the explicit
  pair form `mppH α τ`, through which every probe is a ring identity of `crossG` values;
* HC2: `mppQ2_eq_zero_of_cross` (the quadratic slice `t Q₂` vanishes);
* HC3: `mppCubic_eq_zero_of_cross` (the cubic slice `a B₀₃ + b B₁₂ + u T₍₁,₀,₀₎` vanishes);
* HC4: `mppQuartic_parameters_of_cross` (the quartic slice `c B₀₄ + d B₁₃ + v T₍₀,₁,₀₎` has
  `d = v = 0`, leaving `c B₀₄`, Tsarev–Wolf `(11)₊` up to sign);
* translation of coefficient vectors (for the later root-order assembly): `translC`,
  `gaugeRelG_translC`, `residual_translC`, `mppCrossVanish_translC`, `mppCrossVanish_invC`,
  `mppSPoly_translC`.

Scope: cross-only exclusion of homogeneous slices of the class `(−++)` (characteristic `0`).
This is not the `(−++)` iff, which is proved downstream in
`Classification/CubeTypeMinusPlusPlusClassification`: `mpp_genericAgree_iff_mobius` (over an
algebraically closed field of characteristic `0`, `GenericAgree (residual c)` iff `residual c` is
`tetraPower κ 1 u u' w w'` or `linPower κ u u' w w'` with `κ ≠ 0`, `u w' − u' w ≠ 0`) and
`mpp_genericAgree_iff_cross` (generic agreement iff cross vanishing, characteristic `0`,
`c ≠ 0`). It is not the O2 classification, and not a BHCC result. No generic agreement is
transported along any gauge.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial
open SymmetricOctic (lowerVecVal)

/-! ## Project-local Mathlib supplement — the homogenized `(−++)` form -/

section Form

variable {A : Type*} [CommRing A]

/-- Homogeneous elementary symmetric functions of four pairs `(n_i, e_i)`:
`∑_{|S| = k} ∏_{i∈S} n_i ∏_{i∉S} e_i`. -/
def esymmH (n e : Fin 4 → A) : ℕ → A
  | 0 => e 0 * e 1 * e 2 * e 3
  | 1 => n 0 * e 1 * e 2 * e 3 + e 0 * n 1 * e 2 * e 3 + e 0 * e 1 * n 2 * e 3 +
      e 0 * e 1 * e 2 * n 3
  | 2 => n 0 * n 1 * e 2 * e 3 + n 0 * e 1 * n 2 * e 3 + n 0 * e 1 * e 2 * n 3 +
      e 0 * n 1 * n 2 * e 3 + e 0 * n 1 * e 2 * n 3 + e 0 * e 1 * n 2 * n 3
  | 3 => n 0 * n 1 * n 2 * e 3 + n 0 * n 1 * e 2 * n 3 + n 0 * e 1 * n 2 * n 3 +
      e 0 * n 1 * n 2 * n 3
  | 4 => n 0 * n 1 * n 2 * n 3
  | _ => 0

/-- The even slots `X = (v₀, v₄, v₅, v₆)` of a vector, over any ring. -/
def mppXG (v : Fin 8 → A) : Fin 4 → A := ![v 0, v 4, v 5, v 6]

/-- The odd slots `Y = (v₇, v₃, v₂, v₁)` of a vector, over any ring. -/
def mppYG (v : Fin 8 → A) : Fin 4 → A := ![v 7, v 3, v 2, v 1]

/-- **The homogenized `(−++)` form** `mppH α τ (n, e)`: the bipartite part
`∑_k α_k (E^h_{p_k}(X) E^h_{q_k}(Y) − E^h_{q_k}(X) E^h_{p_k}(Y))` plus the diagonal part
`∑_i (τ₀ e_{X_i} e_{Y_i} + τ₁ (n_{X_i} e_{Y_i} + e_{X_i} n_{Y_i}) + τ₂ n_{X_i} n_{Y_i}) ∏_{j≠i} Δ_j`,
`Δ_j = n_{X_j} e_{Y_j} − e_{X_j} n_{Y_j}`. Project-local: the ring-level form of
`homog (mppEquation α τ)`. -/
def mppH (α : Fin 10 → A) (τ : Fin 3 → A) (n e : Fin 8 → A) : A :=
  (∑ k, α k * (esymmH (mppXG n) (mppXG e) (mppPairs k).1 *
        esymmH (mppYG n) (mppYG e) (mppPairs k).2 -
      esymmH (mppXG n) (mppXG e) (mppPairs k).2 * esymmH (mppYG n) (mppYG e) (mppPairs k).1)) +
    ∑ i : Fin 4, (τ 0 * (mppXG e i * mppYG e i) +
        τ 1 * (mppXG n i * mppYG e i + mppXG e i * mppYG n i) +
        τ 2 * (mppXG n i * mppYG n i)) *
      ∏ j : Fin 4, if j = i then 1 else mppXG n j * mppYG e j - mppXG e j * mppYG n j

private theorem esymmH_mul (w n e : Fin 4 → A) (k : ℕ) :
    esymmH (fun i ↦ w i * n i) (fun i ↦ w i * e i) k = (w 0 * w 1 * w 2 * w 3) * esymmH n e k := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp only [esymmH] <;> ring

/-- **Pairwise homogeneity** of `mppH`. -/
theorem pairHomog_mppH (α : Fin 10 → A) (τ : Fin 3 → A) : PairHomog (mppH α τ) := by
  intro w n d
  have hX : ∀ v : Fin 8 → A, mppXG (fun i ↦ w i * v i) = fun i ↦ mppXG w i * mppXG v i := by
    intro v; ext i; fin_cases i <;> rfl
  have hY : ∀ v : Fin 8 → A, mppYG (fun i ↦ w i * v i) = fun i ↦ mppYG w i * mppYG v i := by
    intro v; ext i; fin_cases i <;> rfl
  simp only [mppH, hX, hY, esymmH_mul]
  simp only [Fin.prod_univ_four, Fin.prod_univ_eight, mppXG, mppYG,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

/-- Naturality of `mppH` under ring homomorphisms. -/
theorem mppH_map {B : Type*} [CommRing B] (f : A →+* B) (α : Fin 10 → A) (τ : Fin 3 → A)
    (n e : Fin 8 → A) :
    f (mppH α τ n e) = mppH (fun k ↦ f (α k)) (fun k ↦ f (τ k)) (fun i ↦ f (n i))
      (fun i ↦ f (e i)) := by
  have hs : ∀ (n e : Fin 4 → A) (k : ℕ),
      f (esymmH n e k) = esymmH (fun i ↦ f (n i)) (fun i ↦ f (e i)) k := by
    intro n e k
    rcases k with _ | _ | _ | _ | _ | k <;> simp [esymmH]
  have hX : ∀ v : Fin 8 → A, (fun i ↦ f (mppXG v i)) = mppXG (fun i ↦ f (v i)) := by
    intro v; ext i; fin_cases i <;> rfl
  have hY : ∀ v : Fin 8 → A, (fun i ↦ f (mppYG v i)) = mppYG (fun i ↦ f (v i)) := by
    intro v; ext i; fin_cases i <;> rfl
  simp only [mppH, map_add, map_sum, map_mul, map_sub, map_prod, hs, apply_ite f, map_one]
  simp only [← hX, ← hY]

end Form

section HomogK

variable {K : Type*} [Field K]

/-- `mppH` at `e = 1` is `mppEquation`. -/
theorem mppH_one (α : Fin 10 → K) (τ : Fin 3 → K) (f : Fin 8 → K) :
    mppH α τ f 1 = mppEquation α τ f := by
  have hs : ∀ k, esymmH (mppXG f) (mppXG (1 : Fin 8 → K)) k = mppEX f k := by
    intro k
    rcases k with _ | _ | _ | _ | _ | k <;> simp [esymmH, mppEX, esymm4, mppXG, mppX]
  have ht : ∀ k, esymmH (mppYG f) (mppYG (1 : Fin 8 → K)) k = mppEY f k := by
    intro k
    rcases k with _ | _ | _ | _ | _ | k <;> simp [esymmH, mppEY, esymm4, mppYG, mppY]
  have hx : ∀ i, mppXG f i = mppX f i := fun i ↦ by fin_cases i <;> rfl
  have hy : ∀ i, mppYG f i = mppY f i := fun i ↦ by fin_cases i <;> rfl
  have h1 : ∀ i, mppXG (1 : Fin 8 → K) i = 1 := fun i ↦ by fin_cases i <;> rfl
  have h2 : ∀ i, mppYG (1 : Fin 8 → K) i = 1 := fun i ↦ by fin_cases i <;> rfl
  simp only [mppH, hs, ht, hx, hy, h1, h2, mppEquation, mul_one, one_mul]

/-- `mppEquation α τ` is multi-affine (it is the residual of `mppCoeff α τ`). -/
theorem mppEquation_multiAffine (α : Fin 10 → K) (τ : Fin 3 → K) :
    MultiAffine (mppEquation α τ) := by
  have : mppEquation α τ = Multiaffine.residual (mppCoeff α τ) :=
    funext fun f ↦ (residual_mppCoeff α τ f).symm
  rw [this]
  exact residual_multiAffine _

/-- **Homogenization of `mppEquation`**: `homog (mppEquation α τ) n d = mppH α τ n d`
(infinite field). Proved on the locus `d ≠ 0` and extended by polynomial density. -/
theorem homog_mppEquation [Infinite K] (α : Fin 10 → K) (τ : Fin 3 → K) (n d : Fin 8 → K) :
    homog (mppEquation α τ) n d = mppH α τ n d := by
  set P : MvPolynomial (Fin 8 ⊕ Fin 8) K :=
    homog (mppEquation α τ) (fun j ↦ X (Sum.inl j)) (fun j ↦ X (Sum.inr j)) -
      mppH (fun k ↦ C (α k)) (fun k ↦ C (τ k)) (fun j ↦ X (Sum.inl j))
        (fun j ↦ X (Sum.inr j)) with hP
  have hev : ∀ x : Fin 8 ⊕ Fin 8 → K, eval x P =
      homog (mppEquation α τ) (fun j ↦ x (Sum.inl j)) (fun j ↦ x (Sum.inr j)) -
        mppH α τ (fun j ↦ x (Sum.inl j)) (fun j ↦ x (Sum.inr j)) := by
    intro x
    rw [hP, map_sub, eval_homog, mppH_map (MvPolynomial.eval x)]
    simp
  have hg : (∏ j : Fin 8, X (Sum.inr j) : MvPolynomial (Fin 8 ⊕ Fin 8) K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero _
  have hP0 : P = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun x hx ↦ ?_
    rw [map_prod] at hx
    have hd : ∀ j, x (Sum.inr j) ≠ 0 := fun j ↦ by
      have := Finset.prod_ne_zero_iff.mp hx j (mem_univ _)
      simpa using this
    rw [hev, homog_eq_prod_mul (mppEquation_multiAffine α τ) _ _ hd, sub_eq_zero]
    have := pairHomog_mppH α τ (fun j ↦ x (Sum.inr j)) (fun j ↦ x (Sum.inl j) / x (Sum.inr j)) 1
    simp only [Pi.one_apply, mul_one, mul_div_cancel₀ _ (hd _)] at this
    rw [this, mppH_one]
  have := congrArg (MvPolynomial.eval (Sum.elim n d)) hP0
  rw [hev, map_zero, sub_eq_zero] at this
  simpa using this

private theorem homog_mppEquation_fun [Infinite K] (α : Fin 10 → K) (τ : Fin 3 → K) :
    homog (A := K) (mppEquation α τ) = mppH α τ := by
  funext n d
  exact homog_mppEquation α τ n d

/-- **`(−++)` cross vanishing**: `C₀ⱼ(Q)` vanishes at every point for every `j`.
Project-local: the gauge-invariant consequence of generic agreement used for necessity. -/
def MppCrossVanish (Q : (Fin 8 → K) → K) : Prop :=
  ∀ (z : Fin 11 → K) (j : Fin 4), eval z (crossPoly Q 0 j) = 0

/-- **Generic agreement gives cross vanishing** (infinite field, multi-affine `Q`). -/
theorem mppCrossVanish_of_genericAgree [Infinite K] {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (h : GenericAgree Q) : MppCrossVanish Q := by
  intro z j
  obtain ⟨h1, h2, h3⟩ := cross_eval_eq_zero_of_genericAgree hQ h z
  fin_cases j
  · simp [crossPoly]
  · exact h1
  · exact h2
  · exact h3

end HomogK

/-! ## HC2: the quadratic slice -/

section HC2

variable {K : Type*} [Field K]

private theorem mppH_q2 {A : Type*} [CommRing A] (t : A) :
    mppH (Pi.single 1 t) 0 = fun n e ↦ t * (esymmH (mppXG n) (mppXG e) 0 *
      esymmH (mppYG n) (mppYG e) 2 - esymmH (mppXG n) (mppXG e) 2 * esymmH (mppYG n) (mppYG e) 0) := by
  funext n e
  simp [mppH, mppPairs, Pi.single_apply]

private theorem crossG_mppQ2 (t : K) :
    crossG (mppH (Pi.single 1 t) 0) mppQ2Coords 1 0 3 = -13824 * t ^ 8 := by
  rw [mppH_q2]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppQ2Coords]
  ring

/-- **Quadratic probe**: `C₀₃(t Q₂)` at `mppQ2Coords` is `-13824 t⁸` (infinite field). -/
theorem mppQ2_cross_probe [Infinite K] (t : K) :
    eval mppQ2Coords (crossPoly (mppEquation (Pi.single 1 t) 0) 0 3) = -13824 * t ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_mppEquation_fun, crossG_mppQ2]

/-- **HC2** (characteristic `0`): cross vanishing of the quadratic slice forces `t = 0`. -/
theorem mppQ2_eq_zero_of_cross [CharZero K] {t : K}
    (h : MppCrossVanish (mppEquation (Pi.single 1 t) 0)) : t = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have h1 := mppQ2_cross_probe t
  rw [h] at h1
  have h0 : (-13824 : K) ≠ 0 := by norm_num
  exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp h1.symm).resolve_left h0)

end HC2

/-! ## HC3: the cubic slice -/

section HC3

variable {K : Type*} [Field K]

/-- The cubic slice `a B₀₃ + b B₁₂ + u T₍₁,₀,₀₎` of the class `(−++)`. -/
def mppCubic (a b u : K) : (Fin 8 → K) → K :=
  mppEquation ![0, 0, a, b, 0, 0, 0, 0, 0, 0] ![u, 0, 0]

/-- The cubic probe point `(0; 1, 1, 1, s; 0, …, 0)`. -/
def mppCubicStar (s : K) : Fin 11 → K := ![0, 1, 1, 1, s, 0, 0, 0, 0, 0, 0]

/-- The cubic probe point `(1; 4, 1, 1, 1; 1, …, 1)`. -/
def mppCubicT : Fin 11 → K := ![1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The cubic probe point `(0; 1, 0, 0, 0; 1, 1, 1, 2, 2, 2)`. -/
def mppCubicU : Fin 11 → K := ![0, 1, 0, 0, 0, 1, 1, 1, 2, 2, 2]

private theorem mppH_cubic {A : Type*} [CommRing A] (a b u : A) :
    mppH ![0, 0, a, b, 0, 0, 0, 0, 0, 0] ![u, 0, 0] = fun n e ↦
      a * (esymmH (mppXG n) (mppXG e) 0 * esymmH (mppYG n) (mppYG e) 3 -
        esymmH (mppXG n) (mppXG e) 3 * esymmH (mppYG n) (mppYG e) 0) +
      b * (esymmH (mppXG n) (mppXG e) 1 * esymmH (mppYG n) (mppYG e) 2 -
        esymmH (mppXG n) (mppXG e) 2 * esymmH (mppYG n) (mppYG e) 1) +
      ∑ i : Fin 4, u * (mppXG e i * mppYG e i) *
        ∏ j : Fin 4, if j = i then 1 else mppXG n j * mppYG e j - mppXG e j * mppYG n j := by
  funext n e
  simp [mppH, mppPairs, Fin.sum_univ_succ]

private theorem homog_mppCubic [Infinite K] (a b u : K) :
    homog (A := K) (mppCubic a b u) = fun n e ↦
      a * (esymmH (mppXG n) (mppXG e) 0 * esymmH (mppYG n) (mppYG e) 3 -
        esymmH (mppXG n) (mppXG e) 3 * esymmH (mppYG n) (mppYG e) 0) +
      b * (esymmH (mppXG n) (mppXG e) 1 * esymmH (mppYG n) (mppYG e) 2 -
        esymmH (mppXG n) (mppXG e) 2 * esymmH (mppYG n) (mppYG e) 1) +
      ∑ i : Fin 4, u * (mppXG e i * mppYG e i) *
        ∏ j : Fin 4, if j = i then 1 else mppXG n j * mppYG e j - mppXG e j * mppYG n j := by
  rw [mppCubic, homog_mppEquation_fun, mppH_cubic]

/-- **Cubic probe (1)**: `C₀₃` at `mppCubicStar (-1)` is `-16 (a - u)⁷ (b + 2u)`. -/
theorem mppCubic_star_neg_one [Infinite K] (a b u : K) :
    eval (mppCubicStar (-1)) (crossPoly (mppCubic a b u) 0 3) =
      -16 * (a - u) ^ 7 * (b + 2 * u) := by
  rw [eval_crossPoly_eq_crossG, homog_mppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppCubicStar, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **Cubic probe (2)**: `C₀₃` at `mppCubicStar (-2)` is `-240 (a - u)⁷ (5b + 11u)`. -/
theorem mppCubic_star_neg_two [Infinite K] (a b u : K) :
    eval (mppCubicStar (-2)) (crossPoly (mppCubic a b u) 0 3) =
      -240 * (a - u) ^ 7 * (5 * b + 11 * u) := by
  rw [eval_crossPoly_eq_crossG, homog_mppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppCubicStar, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **Cubic probe (3)**: `C₀₃(mppCubic t 0 0)` at `mppQ2Coords` is `5400 t⁸`. -/
theorem mppCubic_pure_probe [Infinite K] (t : K) :
    eval mppQ2Coords (crossPoly (mppCubic t 0 0) 0 3) = 5400 * t ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_mppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppQ2Coords, Fin.prod_univ_succ]
  ring

/-- **Cubic probe (4)**: `C₀₁(mppCubic a b a)` at `mppCubicT` is
`12 · 3¹¹ (a + 2b)⁷ (2a + b)`. -/
theorem mppCubic_equal_probe [Infinite K] (a b : K) :
    eval mppCubicT (crossPoly (mppCubic a b a) 0 1) =
      12 * 3 ^ 11 * (a + 2 * b) ^ 7 * (2 * a + b) := by
  rw [eval_crossPoly_eq_crossG, homog_mppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppCubicT, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **Cubic probe (5)**: `C₀₃(mppCubic t (-2t) t)` at `mppQ2Coords` is `-46816380 t⁸`. -/
theorem mppCubic_branch_double [Infinite K] (t : K) :
    eval mppQ2Coords (crossPoly (mppCubic t (-2 * t) t) 0 3) = -46816380 * t ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_mppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppQ2Coords, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **Cubic probe (6)**: `C₀₁(mppCubic (2t) (-t) (2t))` at `mppCubicU` is `-51840 t⁸`. -/
theorem mppCubic_branch_half [Infinite K] (t : K) :
    eval mppCubicU (crossPoly (mppCubic (2 * t) (-t) (2 * t)) 0 1) = -51840 * t ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_mppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppCubicU, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- `c x^k = 0` with `c ≠ 0` gives `x = 0`. -/
private theorem eq_zero_of_mul_pow {c x : K} {k : ℕ} (hc : c ≠ 0) (h : c * x ^ k = 0) :
    x = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hc
  · exact pow_eq_zero_iff'.mp h |>.1

/-- **HC3** (characteristic `0`): if `C₀₁` and `C₀₃` of the cubic slice vanish at every point,
then `a = b = u = 0`. -/
theorem mppCubic_eq_zero_of_cross [CharZero K] {a b u : K}
    (h1 : ∀ z : Fin 11 → K, eval z (crossPoly (mppCubic a b u) 0 1) = 0)
    (h3 : ∀ z : Fin 11 → K, eval z (crossPoly (mppCubic a b u) 0 3) = 0) :
    a = 0 ∧ b = 0 ∧ u = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_cases hau : a = u
  · subst hau
    have p4 := mppCubic_equal_probe a b
    rw [h1] at p4
    have hk : (12 * 3 ^ 11 : K) ≠ 0 := by norm_num
    have p4' : (a + 2 * b) ^ 7 * (2 * a + b) = 0 := by
      have := p4.symm
      rw [mul_assoc] at this
      exact (mul_eq_zero.mp this).resolve_left hk
    rcases mul_eq_zero.mp p4' with h | h
    · have hab : a + 2 * b = 0 := pow_eq_zero_iff'.mp h |>.1
      have e : mppCubic a b a = mppCubic (2 * (-b)) (-(-b)) (2 * (-b)) := by
        rw [neg_neg, show a = 2 * -b by linear_combination hab]
      have p6 := mppCubic_branch_half (-b)
      rw [← e, h1] at p6
      have hb : -b = 0 := eq_zero_of_mul_pow (by norm_num : (-51840 : K) ≠ 0) p6.symm
      have hb' : b = 0 := neg_eq_zero.mp hb
      refine ⟨?_, hb', ?_⟩ <;> linear_combination hab - 2 * hb'
    · have e : mppCubic a b a = mppCubic a (-2 * a) a := by
        rw [show b = -2 * a by linear_combination h]
      have p5 := mppCubic_branch_double a
      rw [← e, h3] at p5
      have ha : a = 0 := eq_zero_of_mul_pow (by norm_num : (-46816380 : K) ≠ 0) p5.symm
      refine ⟨ha, ?_, ha⟩
      linear_combination h - 2 * ha
  · have hd : (a - u) ^ 7 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hau)
    have p1 := mppCubic_star_neg_one a b u
    rw [h3] at p1
    have q1 : b + 2 * u = 0 := by
      have : (-16 * (a - u) ^ 7) * (b + 2 * u) = 0 := p1.symm
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd)
    have p2 := mppCubic_star_neg_two a b u
    rw [h3] at p2
    have q2 : 5 * b + 11 * u = 0 := by
      have : (-240 * (a - u) ^ 7) * (5 * b + 11 * u) = 0 := p2.symm
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd)
    have hu : u = 0 := by linear_combination q2 - 5 * q1
    have hb : b = 0 := by linear_combination q1 - 2 * hu
    subst hu hb
    have p3 := mppCubic_pure_probe a
    rw [h3] at p3
    exact absurd (eq_zero_of_mul_pow (by norm_num : (5400 : K) ≠ 0) p3.symm) hau

end HC3

/-! ## HC4: the quartic slice -/

section HC4

variable {K : Type*} [Field K]

/-- The quartic slice `c B₀₄ + d B₁₃ + v T₍₀,₁,₀₎` of the class `(−++)`. -/
def mppQuartic (c d v : K) : (Fin 8 → K) → K :=
  mppEquation ![0, 0, 0, 0, c, d, 0, 0, 0, 0] ![0, v, 0]

/-- The quartic probe point `S(t) = (1; 1, 1, 1, t; 0, …, 0)`. -/
def mppQuarticS (t : K) : Fin 11 → K := ![1, 1, 1, 1, t, 0, 0, 0, 0, 0, 0]

/-- The quartic probe point `T(t) = (1; t, 1, 1, 1; 1, …, 1)`. -/
def mppQuarticT (t : K) : Fin 11 → K := ![1, t, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The quartic probe point `R = (0; 0, 2, 2, 2; 1, …, 1)`. -/
def mppQuarticR : Fin 11 → K := ![0, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1]

/-- The quartic probe point `Z = (0; 0, 1, 1, 2; 1, …, 1)`. -/
def mppQuarticZ : Fin 11 → K := ![0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 1]

private theorem mppH_quartic {A : Type*} [CommRing A] (c d v : A) :
    mppH ![0, 0, 0, 0, c, d, 0, 0, 0, 0] ![0, v, 0] = fun n e ↦
      c * (esymmH (mppXG n) (mppXG e) 0 * esymmH (mppYG n) (mppYG e) 4 -
        esymmH (mppXG n) (mppXG e) 4 * esymmH (mppYG n) (mppYG e) 0) +
      d * (esymmH (mppXG n) (mppXG e) 1 * esymmH (mppYG n) (mppYG e) 3 -
        esymmH (mppXG n) (mppXG e) 3 * esymmH (mppYG n) (mppYG e) 1) +
      ∑ i : Fin 4, v * (mppXG n i * mppYG e i + mppXG e i * mppYG n i) *
        ∏ j : Fin 4, if j = i then 1 else mppXG n j * mppYG e j - mppXG e j * mppYG n j := by
  funext n e
  simp [mppH, mppPairs, Fin.sum_univ_succ]

private theorem homog_mppQuartic [Infinite K] (c d v : K) :
    homog (A := K) (mppQuartic c d v) = fun n e ↦
      c * (esymmH (mppXG n) (mppXG e) 0 * esymmH (mppYG n) (mppYG e) 4 -
        esymmH (mppXG n) (mppXG e) 4 * esymmH (mppYG n) (mppYG e) 0) +
      d * (esymmH (mppXG n) (mppXG e) 1 * esymmH (mppYG n) (mppYG e) 3 -
        esymmH (mppXG n) (mppXG e) 3 * esymmH (mppYG n) (mppYG e) 1) +
      ∑ i : Fin 4, v * (mppXG n i * mppYG e i + mppXG e i * mppYG n i) *
        ∏ j : Fin 4, if j = i then 1 else mppXG n j * mppYG e j - mppXG e j * mppYG n j := by
  rw [mppQuartic, homog_mppEquation_fun, mppH_quartic]

/-- **First quartic family**: `C₀₃` at `S(t)` is
`4 (c - 4v)(d + 2v)⁵ v (d + v) t⁵ (1 - t)`. -/
theorem mppQuartic_star_cross [Infinite K] (c d v t : K) :
    eval (mppQuarticS t) (crossPoly (mppQuartic c d v) 0 3) =
      4 * (c - 4 * v) * (d + 2 * v) ^ 5 * v * (d + v) * t ^ 5 * (1 - t) := by
  rw [eval_crossPoly_eq_crossG, homog_mppQuartic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppQuarticS, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **Second quartic family**: `C₀₁` at `T(t)` is
`h⁶ (E (t⁶ - 1) + F (t⁵ - t) + J (t⁴ - t²))`, `h = c + 8d`, `E = cd + 2cv + 4dv - 4v²`,
`F = 2(d + v)(8d + 8v - c)`, `J = cd - 2cv - 32d² - 76dv - 20v²`. -/
theorem mppQuartic_line_cross [Infinite K] (c d v t : K) :
    eval (mppQuarticT t) (crossPoly (mppQuartic c d v) 0 1) =
      (c + 8 * d) ^ 6 * ((c * d + 2 * c * v + 4 * d * v - 4 * v ^ 2) * (t ^ 6 - 1) +
        2 * (d + v) * (8 * d + 8 * v - c) * (t ^ 5 - t) +
        (c * d - 2 * c * v - 32 * d ^ 2 - 76 * d * v - 20 * v ^ 2) * (t ^ 4 - t ^ 2)) := by
  rw [eval_crossPoly_eq_crossG, homog_mppQuartic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppQuarticT, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **`h = 0` probe at `R`**. -/
theorem mppQuartic_h0_R [Infinite K] (d v : K) :
    eval mppQuarticR (crossPoly (mppQuartic (-8 * d) d v) 0 1) =
      -96 * (2 * d + v) * (d + 2 * v) * (2538 * d ^ 4 + 5812 * d ^ 3 * v + 4709 * d ^ 2 * v ^ 2 +
        1572 * d * v ^ 3 + 180 * v ^ 4) * (7 * d + 6 * v) ^ 2 := by
  rw [eval_crossPoly_eq_crossG, homog_mppQuartic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppQuarticR, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **`h = 0` probe at `mppCubicU`**. -/
theorem mppQuartic_h0_U [Infinite K] (d v : K) :
    eval mppCubicU (crossPoly (mppQuartic (-8 * d) d v) 0 1) =
      32768 * (5 * d ^ 3 + 3 * d ^ 2 * v - 7 * d * v ^ 2 - 4 * v ^ 3) * (d + 2 * v) ^ 2 *
        (d + v) ^ 3 := by
  rw [eval_crossPoly_eq_crossG, homog_mppQuartic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppCubicU, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **`h = 0` probe at `Z`**. -/
theorem mppQuartic_h0_Z [Infinite K] (d v : K) :
    eval mppQuarticZ (crossPoly (mppQuartic (-8 * d) d v) 0 3) =
      -512 * (2 * d + v) * d ^ 2 * (d + v) ^ 5 := by
  rw [eval_crossPoly_eq_crossG, homog_mppQuartic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    mppXG, mppYG, esymmH]
  simp [mppQuarticZ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- **HC4** (characteristic `0`): cross vanishing of the quartic slice forces `d = v = 0`, so
the slice is `c B₀₄` (Tsarev–Wolf `(11)₊` up to sign; the conclusion is sharp). -/
theorem mppQuartic_parameters_of_cross [CharZero K] {c d v : K}
    (h : MppCrossVanish (mppQuartic c d v)) : d = 0 ∧ v = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have s1 := mppQuartic_star_cross c d v (-1)
  rw [h] at s1
  by_cases hh : c + 8 * d = 0
  · obtain rfl : c = -8 * d := by linear_combination hh
    have hs : (2 * d + v) * ((d + 2 * v) ^ 5 * (v * (d + v))) = 0 := by
      have h32 : (32 : K) ≠ 0 := by norm_num
      have : (32 : K) * ((2 * d + v) * ((d + 2 * v) ^ 5 * (v * (d + v)))) = 0 := by
        linear_combination -s1
      exact (mul_eq_zero.mp this).resolve_left h32
    rcases mul_eq_zero.mp hs with h1 | h1
    · obtain rfl : v = -2 * d := by linear_combination h1
      have p := mppQuartic_h0_U d (-2 * d)
      rw [h] at p
      have hd : d = 0 := eq_zero_of_mul_pow (by norm_num : (-884736 : K) ≠ 0)
        (k := 8) (by linear_combination -p)
      exact ⟨hd, by rw [hd]; ring⟩
    rcases mul_eq_zero.mp h1 with h1 | h1
    · have h1' := (pow_eq_zero_iff'.mp h1).1
      obtain rfl : d = -2 * v := by linear_combination h1'
      have p := mppQuartic_h0_Z (-2 * v) v
      rw [h] at p
      have hv : v = 0 := eq_zero_of_mul_pow (by norm_num : (-6144 : K) ≠ 0)
        (k := 8) (by linear_combination -p)
      exact ⟨by rw [hv]; ring, hv⟩
    rcases mul_eq_zero.mp h1 with h1 | h1
    · subst h1
      have p := mppQuartic_h0_R d 0
      rw [h] at p
      exact ⟨eq_zero_of_mul_pow (by norm_num : (-23877504 : K) ≠ 0)
        (k := 8) (by linear_combination -p), rfl⟩
    · obtain rfl : v = -d := by linear_combination h1
      have p := mppQuartic_h0_R d (-d)
      rw [h] at p
      have hd : d = 0 := eq_zero_of_mul_pow (by norm_num : (4128 : K) ≠ 0)
        (k := 8) (by linear_combination -p)
      exact ⟨hd, by rw [hd]; ring⟩
  · have hh6 : (c + 8 * d) ^ 6 ≠ 0 := pow_ne_zero _ hh
    have line : ∀ t : K, (c * d + 2 * c * v + 4 * d * v - 4 * v ^ 2) * (t ^ 6 - 1) +
        2 * (d + v) * (8 * d + 8 * v - c) * (t ^ 5 - t) +
        (c * d - 2 * c * v - 32 * d ^ 2 - 76 * d * v - 20 * v ^ 2) * (t ^ 4 - t ^ 2) = 0 := by
      intro t
      have p := mppQuartic_line_cross c d v t
      rw [h] at p
      exact (mul_eq_zero.mp p.symm).resolve_left hh6
    have l2 := line 2
    have l2' := line (-2)
    have l3 := line 3
    have hF0 : 2 * (d + v) * (8 * d + 8 * v - c) = 0 := by linear_combination (l2 - l2') / 60
    have hE0 : c * d + 2 * c * v + 4 * d * v - 4 * v ^ 2 = 0 := by
      linear_combination (l3 - 6 * l2 - 60 * hF0) / 350
    have hlin : (2 * (c + 8 * d)) * (d + 3 * v) = 0 := by linear_combination 4 * hE0 + hF0
    have hd3 : d + 3 * v = 0 :=
      (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) hh)
    obtain rfl : d = -3 * v := by linear_combination hd3
    have hv7 : (c + 8 * (-3 * v)) * v ^ 7 = 0 := by linear_combination s1 / 8 + v ^ 6 * hE0
    have hv : v = 0 := pow_eq_zero_iff'.mp ((mul_eq_zero.mp hv7).resolve_left hh) |>.1
    exact ⟨by rw [hv]; ring, hv⟩

end HC4

/-! ## Project-local Mathlib supplement — translation of coefficient vectors -/

section Transl

variable {A : Type*} [CommRing A]

/-- **Translated coefficients** `translC r c S = ∑_{T ⊇ S} c_T r^{|T| - |S|}`. Project-local:
the coefficient vector of `f ↦ residual c (f + r)`. -/
def translC (r : A) (c : Finset (Fin 8) → A) : Finset (Fin 8) → A := fun S ↦
  ∑ T : Finset (Fin 8), if S ⊆ T then c T * r ^ (T.card - S.card) else 0

/-- Binomial expansion of one translated monomial, homogenized. -/
private theorem prod_transl_expand (r : A) (n e : Fin 8 → A) (T : Finset (Fin 8)) :
    (∏ i ∈ T, (n i + r * e i)) * ∏ i ∈ Tᶜ, e i =
      ∑ S : Finset (Fin 8), if S ⊆ T then
        r ^ (T.card - S.card) * ((∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, e i) else 0 := by
  rw [prod_add, sum_mul, ← sum_filter]
  have hf : univ.filter (· ⊆ T) = T.powerset := by ext S; simp
  rw [hf]
  refine sum_congr rfl fun S hS ↦ ?_
  have hST : S ⊆ T := mem_powerset.mp hS
  rw [prod_mul_distrib, prod_const, card_sdiff_of_subset hST]
  have hc : Sᶜ = (T \ S) ∪ Tᶜ := by
    ext i
    simp only [mem_compl, mem_union, mem_sdiff]
    constructor
    · intro hi; by_cases hiT : i ∈ T
      · exact Or.inl ⟨hiT, hi⟩
      · exact Or.inr hiT
    · rintro (⟨-, hi⟩ | hi)
      · exact hi
      · exact fun h ↦ hi (hST h)
  have hd : Disjoint (T \ S) Tᶜ := disjoint_compl_right.mono_left sdiff_subset
  rw [hc, prod_union hd]
  ring

/-- **Translation is a gauge**: `GaugeRelG 1 r 0 1 (homogC c) (homogC (translC r c))`. -/
theorem gaugeRelG_translC (r : A) (c : Finset (Fin 8) → A) :
    GaugeRelG 1 r 0 1 (homogC c) (homogC (translC r c)) := by
  intro n e
  simp only [one_mul, zero_mul, zero_add]
  rw [homogC, homogC]
  simp only [translC, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [prod_transl_expand, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> ring

end Transl

section TranslK

open Multiaffine (Coefficients)

variable {K : Type*} [Field K]

private theorem homogC_one (c : Coefficients (Fin 8) K) (f : Fin 8 → K) :
    homogC c f 1 = Multiaffine.residual c f := by
  simp [homogC, Multiaffine.residual, Multiaffine.monomial]

/-- **Translation of the residual**: `residual (translC r c) f = residual c (f + r)`. -/
theorem residual_translC (r : K) (c : Coefficients (Fin 8) K) (f : Fin 8 → K) :
    Multiaffine.residual (translC r c) f = Multiaffine.residual c (fun i ↦ f i + r) := by
  rw [← homogC_one, ← homogC_one, gaugeRelG_translC r c f 1]
  congr 1 <;> ext i <;> simp

private theorem homog_residual_eq (c : Coefficients (Fin 8) K) :
    homog (A := K) (Multiaffine.residual c) = homogC c := by
  funext n d
  rw [homog_residual]
  rfl

/-- **Cross vanishing transports along translation** (infinite field). -/
theorem mppCrossVanish_translC [Infinite K] {c : Coefficients (Fin 8) K} (r : K)
    (h : MppCrossVanish (Multiaffine.residual c)) :
    MppCrossVanish (Multiaffine.residual (translC r c)) := by
  intro z j
  refine crossPoly_gauge_vanish (a := 1) (b := r) (c := 0) (d := 1) (Or.inr one_ne_zero) ?_ 0 j
    (fun z ↦ h z j) z
  rw [homog_residual_eq, homog_residual_eq]
  exact gaugeRelG_translC r c

/-- **Cross vanishing transports along inversion** `S ↦ Sᶜ` (infinite field). -/
theorem mppCrossVanish_invC [Infinite K] {c : Coefficients (Fin 8) K}
    (h : MppCrossVanish (Multiaffine.residual c)) :
    MppCrossVanish (Multiaffine.residual (invC c)) := by
  intro z j
  refine crossPoly_gauge_vanish (a := 0) (b := 1) (c := 1) (d := 0) (Or.inl one_ne_zero) ?_ 0 j
    (fun z ↦ h z j) z
  rw [homog_residual_eq, homog_residual_eq]
  exact gaugeRelG_invC c

/-- **Slope polynomial under translation**: `mppSPoly (translC r c) = (mppSPoly c) ∘ (X + r)`
(infinite field). -/
theorem mppSPoly_translC [Infinite K] (r : K) (c : Coefficients (Fin 8) K) :
    mppSPoly (translC r c) = (mppSPoly c).comp (Polynomial.X + Polynomial.C r) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_comp, ← mpp_slope_const, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, ← mpp_slope_const, slope, slope, residual_translC, residual_translC]
  have hA := residual_multiAffine c
  have e1 : (fun i ↦ update (face x x x x x x x) 7 (1 : K) i + r) =
      update (face (x + r) (x + r) (x + r) (x + r) (x + r) (x + r) (x + r)) 7 (1 + r) := by
    ext i; fin_cases i <;> simp [face]
  have e0 : (fun i ↦ update (face x x x x x x x) 7 (0 : K) i + r) =
      update (face (x + r) (x + r) (x + r) (x + r) (x + r) (x + r) (x + r)) 7 r := by
    ext i; fin_cases i <;> simp [face]
  rw [e1, e0, hA _ 7 (1 + r), hA _ 7 r]
  ring

end TranslK

end IntegrableSystems.CubeType
