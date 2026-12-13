module

public import IntegrableSystems.Classification.SymmetricOctic
public import IntegrableSystems.Classification.CubeTypeCertificates
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Bridges toward Conjecture S8: star necessity and low-order roots

For the symmetric octic `Q_α = equation α` this file connects the exact certificate
polynomials of `CubeTypeCertificates` (`crossPoly`, `genericAgree_iff`) with the probes of
`SymmetricOctic`.

* `homog_equation`: `homog Q_α n d = ∑_S α_{|S|} ∏_{i∈S} n_i ∏_{i∉S} d_i` (`homogVal`).
* Ring-level certificate values `lowerBVal`, `lowerAVal`, `upperBVal`, `upperAVal`,
  `crossVal` over any commutative ring; `eval_crossPoly_equation` (evaluation) and
  `crossVal_map` (naturality under ring homomorphisms).
* (A) Star necessity, normalized gauge `α₀ = α₂ = 0`, `α₁ = 1`: `crossPoly_star`
  (`eval_{σ(t)} C₁₂ = H_α(t)` for every `t`), `starH_eq_zero_of_genericAgree` (infinite
  field), `normalized_of_genericAgree` (characteristic `0`), and
  `catalecticant_rank_le_two_of_normalized`.
* (B) Roots of multiplicity `2`–`6` at the origin: `weightShift`, `crossVal_smul`
  (`c_ij(a, t z) = t^(8m-7) c_ij(weightShift a m t, z)`, a ring identity),
  `crossVal_coeff_smul`, `weightShift_zero`, `elem_crossVal` (five integer values at
  `puncturedCoords`), and `not_genericAgree_of_order`.

* (C) Gauge equivariance: `GaugeRel`, `transl`, `shear` (`gaugeRel_transl`, `gaugeRel_shear`,
  `transl_zero` with `diagPoly`, `shear_low`), homogeneous values `lowerBH … crossValH`,
  `crossVal_eq_crossValH`, `crossValH_gauge` (factor `Δ⁷`), `crossValH_pair_mul`,
  `CrossVanish` with `crossVanish_of_genericAgree`, `crossVanish_gauge`, `crossVanish_smul`,
  `starH_eq_zero_of_crossVanish`, `not_crossVanish_of_order`; catalecticant factorizations
  `catalecticant_transl`, `catalecticant_shear` and rank invariance; and the necessity half
  `catalecticant_rank_le_two_of_genericAgree` (with `not_purePower_of_genericAgree`).

* (D) Sufficiency, part 1: `const_facesSat_agree`, `twoPower_solve_num`,
  `twoPowerDomainPoly`, `twoPower_genericAgree` (any field), the normal forms `twoPowerVec`,
  `tangentCoeff`, `TwoPowerForm`, `TangentForm` with their gauge/scalar transport,
  `genericAgree_of_twoPowerForm`, the minor lemmas `catalecticant_minor_eq_zero`,
  `not_order_of_rank_le_two`, `eq_normalized_of_rank_le_two`, and the Sylvester normal form
  `twoPowerForm_or_tangentForm`.

Scope: (A), (B) as stated; (C) transports *cross vanishing* only (no transport of
`GenericAgree`). The exported necessity theorem is the "only if" direction of Conjecture S8
for `GenericAgree` as defined, over an algebraically closed field of characteristic `0`.
(D) proves: rank `≤ 2` and not a pure power ⇒ two-power or tangent normal form (algebraically
closed, characteristic `0`), and two-power normal forms generically agree. Generic agreement
of the tangent branch, the S8 iff, and BHCC are not addressed here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.SymmetricOctic

open Function Finset MvPolynomial

/-! ## Subset-sum form of the certificate polynomials -/

section HomogVal

variable {A : Type*} [CommRing A]

/-- The subset-sum homogenization `∑_S a_{|S|} ∏_{i∈S} n_i ∏_{i∉S} d_i` with coefficients in
any commutative ring. -/
def homogVal (a : Fin 9 → A) (n d : Fin 8 → A) : A :=
  ∑ S : Finset (Fin 8), a (cardIdx S) * ((∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, d i)

/-- **Homogenization of the symmetric octic**: `homog Q_α n d` is the subset sum
`∑_S α_{|S|} ∏_{i∈S} n_i ∏_{i∉S} d_i`. -/
theorem homog_equation {K : Type*} [Field K] [Algebra K A] (α : Fin 9 → K) (n d : Fin 8 → A) :
    homog (equation α) n d = homogVal (fun k ↦ algebraMap K A (α k)) n d := by
  simp only [homog, homogVal, equation, map_sum, map_mul, map_prod, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  set g : Fin 8 → A := fun i ↦ if i ∈ S then 0 else d i - n i with hg
  have key : ∀ T : Finset (Fin 8),
      (∏ i ∈ S, algebraMap K A (boolVec T i)) * ((∏ i ∈ T, n i) * ∏ i ∈ Tᶜ, (d i - n i)) =
        (∏ i ∈ T, n i) * ∏ i ∈ univ \ T, g i := by
    intro T
    rw [← compl_eq_univ_sdiff]
    by_cases hST : S ⊆ T
    · rw [prod_eq_one fun i hi ↦ by simp [boolVec, hST hi], one_mul]
      congr 1
      refine prod_congr rfl fun i hi ↦ ?_
      have : i ∉ S := fun h ↦ (mem_compl.mp hi) (hST h)
      simp [hg, this]
    · obtain ⟨i, hiS, hiT⟩ := not_subset.mp hST
      rw [prod_eq_zero hiS (by simp [boolVec, hiT]), zero_mul,
        prod_eq_zero (mem_compl.mpr hiT) (by simp [hg, hiS]), mul_zero]
  rw [sum_congr rfl fun T _ ↦ key T, ← powerset_univ, ← prod_add, ← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun i hi ↦ by simp [hg, hi]
  · exact prod_congr rfl fun i hi ↦ by simp [hg, mem_compl.mp hi]

/-- Naturality of `homogVal` under ring homomorphisms. -/
theorem homogVal_map {B : Type*} [CommRing B] (f : A →+* B) (a : Fin 9 → A) (n d : Fin 8 → A) :
    f (homogVal a n d) = homogVal (fun k ↦ f (a k)) (fun i ↦ f (n i)) (fun i ↦ f (d i)) := by
  simp only [homogVal, map_sum, map_mul, map_prod]

/-- `homogVal` is linear in the coefficient vector (scalar). -/
theorem homogVal_coeff_mul (c : A) (a : Fin 9 → A) (n d : Fin 8 → A) :
    homogVal (fun k ↦ c * a k) n d = c * homogVal a n d := by
  simp only [homogVal, mul_sum, mul_assoc]

/-- Scaling every pair `(n_i, d_i)` by `c_i` scales `homogVal` by `∏ c_i`. -/
theorem homogVal_pair_mul (a : Fin 9 → A) (c n d : Fin 8 → A) :
    homogVal a (fun i ↦ c i * n i) (fun i ↦ c i * d i) = (∏ i, c i) * homogVal a n d := by
  rw [homogVal, homogVal, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prod_mul_distrib, prod_mul_distrib, ← prod_mul_prod_compl S c]
  ring

/-- `homogVal` is affine in the last pair: it is linear in `(n₇, d₇)`. -/
theorem homogVal_update_seven (a : Fin 9 → A) (n d : Fin 8 → A) (x y : A) :
    homogVal a (update n 7 x) (update d 7 y) =
      x * homogVal a (update n 7 1) (update d 7 0) +
        y * homogVal a (update n 7 0) (update d 7 1) := by
  simp only [homogVal, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h7 : (7 : Fin 8) ∈ S
  · have h7' : (7 : Fin 8) ∉ Sᶜ := by simpa using h7
    simp only [prod_update_of_mem h7, prod_update_of_notMem h7']
    ring
  · have h7' : (7 : Fin 8) ∈ Sᶜ := by simpa using h7
    simp only [prod_update_of_mem h7', prod_update_of_notMem h7]
    ring

/-- The weight shift `a_k ↦ t^(k-m) a_k` for `m ≤ k`, `0` below `m`. -/
def weightShift (a : Fin 9 → A) (m : ℕ) (t : A) : Fin 9 → A :=
  fun k ↦ if m ≤ (k : ℕ) then t ^ ((k : ℕ) - m) * a k else 0

/-- Naturality of the weight shift. -/
theorem weightShift_map {B : Type*} [CommRing B] (f : A →+* B) (a : Fin 9 → A) (m : ℕ) (t : A)
    (k : Fin 9) : f (weightShift a m t k) = weightShift (fun k ↦ f (a k)) m (f t) k := by
  simp only [weightShift]
  split_ifs <;> simp

private theorem weight_term {a : Fin 9 → A} {m : ℕ} (ha : ∀ k : Fin 9, (k : ℕ) < m → a k = 0)
    (t : A) (k : Fin 9) : a k * t ^ (k : ℕ) = t ^ m * weightShift a m t k := by
  simp only [weightShift]
  split_ifs with h
  · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]; ring
  · rw [ha k (by omega)]; ring

/-- **Weighted homogeneity of `homogVal`**: if `a_k = 0` for `k < m`, scaling all
numerators by `t` gives `t^m` times the weight-shifted value. -/
theorem homogVal_weight {a : Fin 9 → A} {m : ℕ} (ha : ∀ k : Fin 9, (k : ℕ) < m → a k = 0)
    (t : A) (n d : Fin 8 → A) :
    homogVal a (fun i ↦ t * n i) d = t ^ m * homogVal (weightShift a m t) n d := by
  rw [homogVal, homogVal, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prod_mul_distrib, prod_const]
  have := weight_term ha t (cardIdx S)
  simp only [cardIdx] at this ⊢
  linear_combination ((∏ x ∈ S, n x) * ∏ i ∈ Sᶜ, d i) * this

/-- **Weighted homogeneity with a fixed last pair**: if `a_k = 0` for `k < m`, `1 ≤ m`,
and `d₇ = 0`, scaling the first seven numerators by `t` gives `t^(m-1)` times the
weight-shifted value. -/
theorem homogVal_weight_last {a : Fin 9 → A} {m : ℕ} (hm : 1 ≤ m)
    (ha : ∀ k : Fin 9, (k : ℕ) < m → a k = 0) (t : A) (n d : Fin 8 → A) (hd : d 7 = 0) :
    homogVal a (update (fun i ↦ t * n i) 7 (n 7)) d =
      t ^ (m - 1) * homogVal (weightShift a m t) n d := by
  rw [homogVal, homogVal, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h7 : (7 : Fin 8) ∈ S
  · rw [prod_update_of_mem h7, sdiff_singleton_eq_erase, prod_mul_distrib, prod_const,
      card_erase_of_mem h7, ← mul_prod_erase S n h7]
    have hS : 1 ≤ S.card := card_pos.mpr ⟨7, h7⟩
    have hk : ∀ k : Fin 9, 1 ≤ (k : ℕ) →
        a k * t ^ ((k : ℕ) - 1) = t ^ (m - 1) * weightShift a m t k := by
      intro k hk
      simp only [weightShift]
      split_ifs with h
      · rw [← mul_assoc, ← pow_add, show m - 1 + ((k : ℕ) - m) = (k : ℕ) - 1 by omega]
        ring
      · rw [ha k (by omega)]; ring
    have := hk (cardIdx S) hS
    simp only [cardIdx] at this ⊢
    linear_combination (n 7 * (∏ x ∈ S.erase 7, n x) * (∏ i ∈ Sᶜ, d i)) * this
  · have h7' : (7 : Fin 8) ∈ Sᶜ := by simpa using h7
    rw [prod_eq_zero h7' hd]
    ring

/-! ### Recursive evaluation -/

/-- `∑_S β_{|S|} ∏_{i∈S} n_i ∏_{i∉S} d_i`, computed by splitting off the first pair. -/
private def hv : (k : ℕ) → (ℕ → A) → (Fin k → A) → (Fin k → A) → A
  | 0, β, _, _ => β 0
  | k + 1, β, n, d => d 0 * hv k β (fun i ↦ n i.succ) (fun i ↦ d i.succ) +
      n 0 * hv k (fun j ↦ β (j + 1)) (fun i ↦ n i.succ) (fun i ↦ d i.succ)

private theorem powerset_map_emb {α β : Type*} [DecidableEq β] (s : Finset α) (f : α ↪ β) :
    (s.map f).powerset = s.powerset.map (mapEmbedding f).toEmbedding := by
  ext t
  simp only [mem_powerset, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    subset_map_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

private theorem sum_eq_hv : ∀ (k : ℕ) (β : ℕ → A) (n d : Fin k → A),
    ∑ S : Finset (Fin k), β S.card * ∏ i, (if i ∈ S then n i else d i) = hv k β n d
  | 0, β, n, d => by
    rw [← powerset_univ, univ_eq_empty, powerset_empty, sum_singleton]; simp [hv]
  | k + 1, β, n, d => by
    rw [← powerset_univ, Fin.univ_succ, cons_eq_insert, sum_powerset_insert (by simp),
      powerset_map_emb, sum_map, sum_map, hv, ← sum_eq_hv k, ← sum_eq_hv k, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun T _ ↦ ?_
      simp [card_map]; ring
    · refine sum_congr rfl fun T _ ↦ ?_
      rw [card_insert_of_notMem (by simp)]
      simp [card_map]; ring

/-- The coefficient vector extended by zero to `ℕ`. -/
def extend (a : Fin 9 → A) (k : ℕ) : A := if h : k < 9 then a ⟨k, h⟩ else 0

private theorem homogVal_eq_hv (a : Fin 9 → A) (n d : Fin 8 → A) :
    homogVal a n d = hv 8 (extend a) n d := by
  rw [← sum_eq_hv, homogVal]
  refine sum_congr rfl fun S _ ↦ ?_
  have hS : S.card < 9 := Nat.lt_succ_of_le (by simpa using S.card_le_univ)
  congr 1
  · simp only [extend, hS, ↓reduceDIte]; rfl
  · rw [prod_ite, filter_mem_eq_inter, univ_inter]
    congr 1
    rw [compl_eq_univ_sdiff]
    congr 1
    ext i; simp

end HomogVal

/-! ## Ring-level certificate values -/

section Values

variable {A : Type*} [CommRing A] (a : Fin 9 → A) (z : Fin 11 → A)

/-- The seven coordinates of lower face `ℓ` followed by a last entry `c` (as `lowerVec`). -/
def lowerVecVal (c : A) : Fin 4 → Fin 8 → A :=
  ![![z 0, z 1, z 2, z 3, z 5, z 6, z 8, c],
    ![z 0, z 1, z 2, z 4, z 5, z 7, z 9, c],
    ![z 0, z 1, z 3, z 4, z 6, z 7, z 10, c],
    ![z 0, z 2, z 3, z 4, z 8, z 9, z 10, c]]

/-- Ring-level constant term `b_ℓ` of lower face `ℓ`. -/
def lowerBVal (ℓ : Fin 4) : A := homogVal a (lowerVecVal z 0 ℓ) 1

/-- Ring-level slope `a_ℓ` of lower face `ℓ`. -/
def lowerAVal (ℓ : Fin 4) : A := homogVal a (lowerVecVal z 1 ℓ) 1 - lowerBVal a z ℓ

/-- Ring-level numerators of the upper-face pairs (as `upperN`). -/
def upperNVal (c : A) : Fin 4 → Fin 8 → A :=
  ![![z 1, z 5, z 6, z 7, -lowerBVal a z 0, -lowerBVal a z 1, -lowerBVal a z 2, c],
    ![z 2, z 5, z 8, z 9, -lowerBVal a z 0, -lowerBVal a z 1, -lowerBVal a z 3, c],
    ![z 3, z 6, z 8, z 10, -lowerBVal a z 0, -lowerBVal a z 2, -lowerBVal a z 3, c],
    ![z 4, z 7, z 9, z 10, -lowerBVal a z 1, -lowerBVal a z 2, -lowerBVal a z 3, c]]

/-- Ring-level denominators of the upper-face pairs (as `upperD`). -/
def upperDVal (c : A) : Fin 4 → Fin 8 → A :=
  ![![1, 1, 1, 1, lowerAVal a z 0, lowerAVal a z 1, lowerAVal a z 2, c],
    ![1, 1, 1, 1, lowerAVal a z 0, lowerAVal a z 1, lowerAVal a z 3, c],
    ![1, 1, 1, 1, lowerAVal a z 0, lowerAVal a z 2, lowerAVal a z 3, c],
    ![1, 1, 1, 1, lowerAVal a z 1, lowerAVal a z 2, lowerAVal a z 3, c]]

/-- Ring-level cleared constant term `b'_i` of upper face `i`. -/
def upperBVal (i : Fin 4) : A := homogVal a (upperNVal a z 0 i) (upperDVal a z 1 i)

/-- Ring-level cleared slope `a'_i` of upper face `i`. -/
def upperAVal (i : Fin 4) : A := homogVal a (upperNVal a z 1 i) (upperDVal a z 0 i)

/-- Ring-level cross value `c_ij = b'_i a'_j - b'_j a'_i`. -/
def crossVal (i j : Fin 4) : A := upperBVal a z i * upperAVal a z j - upperBVal a z j * upperAVal a z i

variable {B : Type*} [CommRing B] (f : A →+* B)

/-- Naturality of the lower constant term. -/
theorem lowerBVal_map (ℓ : Fin 4) :
    f (lowerBVal a z ℓ) = lowerBVal (fun k ↦ f (a k)) (fun k ↦ f (z k)) ℓ := by
  rw [lowerBVal, lowerBVal, homogVal_map]
  congr 1
  · fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  · ext j; simp

/-- Naturality of the lower slope. -/
theorem lowerAVal_map (ℓ : Fin 4) :
    f (lowerAVal a z ℓ) = lowerAVal (fun k ↦ f (a k)) (fun k ↦ f (z k)) ℓ := by
  rw [lowerAVal, lowerAVal, map_sub, lowerBVal_map, homogVal_map]
  congr 2
  · fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  · ext j; simp

/-- Naturality of the upper constant term. -/
theorem upperBVal_map (i : Fin 4) :
    f (upperBVal a z i) = upperBVal (fun k ↦ f (a k)) (fun k ↦ f (z k)) i := by
  rw [upperBVal, upperBVal, homogVal_map]
  congr 1
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNVal, lowerBVal_map]
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDVal, lowerAVal_map]

/-- Naturality of the upper slope. -/
theorem upperAVal_map (i : Fin 4) :
    f (upperAVal a z i) = upperAVal (fun k ↦ f (a k)) (fun k ↦ f (z k)) i := by
  rw [upperAVal, upperAVal, homogVal_map]
  congr 1
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNVal, lowerBVal_map]
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDVal, lowerAVal_map]

/-- **Naturality** of the cross value under ring homomorphisms. -/
theorem crossVal_map (i j : Fin 4) :
    f (crossVal a z i j) = crossVal (fun k ↦ f (a k)) (fun k ↦ f (z k)) i j := by
  simp only [crossVal, map_sub, map_mul, upperBVal_map, upperAVal_map]

end Values

/-! ## Evaluation of the certificate polynomials of `Q_α` -/

section Eval

variable {K : Type*} [Field K] (α : Fin 9 → K) (z : Fin 11 → K)

private theorem homog_equation_eval (n d : Fin 8 → MvPolynomial (Fin 11) K) :
    eval z (homog (equation α) n d) =
      homogVal α (fun j ↦ eval z (n j)) (fun j ↦ eval z (d j)) := by
  rw [eval_homog, homog_equation]
  rfl

/-- Evaluation of `B_ℓ(Q_α)`. -/
theorem eval_lowerB_equation (ℓ : Fin 4) :
    eval z (lowerB (equation α) ℓ) = lowerBVal α z ℓ := by
  rw [lowerB, homog_equation_eval, lowerBVal]
  congr 1
  · fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal]
  · ext j; simp

/-- Evaluation of `A_ℓ(Q_α)`. -/
theorem eval_lowerA_equation (ℓ : Fin 4) :
    eval z (lowerA (equation α) ℓ) = lowerAVal α z ℓ := by
  rw [lowerA, map_sub, eval_lowerB_equation, homog_equation_eval, lowerAVal]
  congr 2
  · fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal]
  · ext j; simp

/-- Evaluation of `B'_i(Q_α)`. -/
theorem eval_upperB_equation (i : Fin 4) :
    eval z (upperB (equation α) i) = upperBVal α z i := by
  rw [upperB, homog_equation_eval, upperBVal]
  congr 1
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [upperN, upperNVal, eval_lowerB_equation]
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [upperD, upperDVal, eval_lowerA_equation]

/-- Evaluation of `A'_i(Q_α)`. -/
theorem eval_upperA_equation (i : Fin 4) :
    eval z (upperA (equation α) i) = upperAVal α z i := by
  rw [upperA, homog_equation_eval, upperAVal]
  congr 1
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [upperN, upperNVal, eval_lowerB_equation]
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [upperD, upperDVal, eval_lowerA_equation]

/-- **Evaluation of the cross polynomial** of the symmetric octic: `eval_z C_ij = c_ij(α, z)`. -/
theorem eval_crossPoly_equation (i j : Fin 4) :
    eval z (crossPoly (equation α) i j) = crossVal α z i j := by
  simp only [crossPoly, crossVal, map_sub, map_mul, eval_upperB_equation, eval_upperA_equation]

end Eval

/-! ## Star specialization and normalized necessity -/

section Star

open Polynomial

variable {K : Type*} [Field K]

/-- The coordinates `(0, t, 0, 0, 0, t, t, t, 0, 0, 0)` of the star datum. -/
def starCoords (t : K) : Fin 11 → K := ![0, t, 0, 0, 0, t, t, t, 0, 0, 0]

/-- `starCoords t` are the coordinates of `starData t`. -/
theorem initialOfCoords_starCoords (t : K) : initialOfCoords (starCoords t) = starData t := rfl

variable (α : Fin 9 → K) (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0) (t : K)
include h0 h1 h2

private theorem star_lowerB :
    lowerBVal α (starCoords t) = ![(starN α).eval t, (starN α).eval t, (starN α).eval t, 0] := by
  ext ℓ
  fin_cases ℓ <;>
    simp [lowerBVal, homogVal_eq_hv, hv, extend, lowerVecVal, starCoords, starN, h0, h1, h2] <;>
    ring

private theorem star_lowerA :
    lowerAVal α (starCoords t) = ![(starD α).eval t, (starD α).eval t, (starD α).eval t, 1] := by
  ext ℓ
  fin_cases ℓ <;>
    simp [lowerAVal, lowerBVal, homogVal_eq_hv, hv, extend, lowerVecVal, starCoords, starD,
      h0, h1, h2] <;>
    ring

/-- **The cross polynomial on the star curve**: in the gauge `α₀ = α₂ = 0`, `α₁ = 1`,
`eval_{σ(t)} C₁₂(Q_α) = H_α(t)` for every `t`, with factor exactly `1` and no
nondegeneracy hypothesis. -/
theorem crossPoly_star :
    eval (starCoords t) (crossPoly (equation α) 0 1) = (starH α).eval t := by
  rw [eval_crossPoly_equation]
  simp only [crossVal, upperBVal, upperAVal, upperNVal, upperDVal, star_lowerB α h0 h1 h2,
    star_lowerA α h0 h1 h2, homogVal_eq_hv]
  simp [hv, extend, starCoords, h0, h1, h2]
  simp only [starH, starL, starM, starE, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Fin.sum_univ_eight, sum_range_succ, sum_range_zero, Polynomial.eval_ofNat]
  norm_num [Nat.choose, h0, h1, h2]
  generalize (starN α).eval t = n
  generalize (starD α).eval t = d
  ring

/-- **Generic agreement forces `H_α = 0`** in the normalized gauge, over an infinite field.
No regularity of the star points is needed. -/
theorem starH_eq_zero_of_genericAgree [Infinite K] (h : GenericAgree (equation α)) :
    starH α = 0 := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_zero, ← crossPoly_star α h0 h1 h2 t]
  exact (cross_eval_eq_zero_of_genericAgree (equation_multiAffine α) h _).1

/-- **Normalized necessity**: in characteristic `0`, in the gauge `α₀ = α₂ = 0`, `α₁ = 1`,
generic agreement forces `α₄ = 0`, `α₅ = α₃²`, `α₆ = 0`, `α₇ = α₃³`, `α₈ = 0`.
Scope: normalized gauge only; reduction of a general `α` to this gauge is open. -/
theorem normalized_of_genericAgree [CharZero K] (h : GenericAgree (equation α)) :
    α 4 = 0 ∧ α 5 = α 3 ^ 2 ∧ α 6 = 0 ∧ α 7 = α 3 ^ 3 ∧ α 8 = 0 :=
  haveI : Infinite K := Infinite.of_injective _ Nat.cast_injective
  normalized_of_starH_eq_zero α h0 h1 h2 (starH_eq_zero_of_genericAgree α h0 h1 h2 h)

omit h0 h1 h2

/-- The `3 × 7` catalecticant matrix `Cat(α)_{ij} = α_{i+j}`. -/
def catalecticant (α : Fin 9 → K) : Matrix (Fin 3) (Fin 7) K :=
  fun i j ↦ α ⟨i + j, by have := i.isLt; have := j.isLt; omega⟩

/-- **Rank in the normalized consistent case**: if `α₀ = α₂ = α₄ = α₆ = α₈ = 0`, `α₁ = 1`,
`α₅ = α₃²`, `α₇ = α₃³`, the catalecticant has rank at most `2` (row `2` is `α₃` times row
`0`). -/
theorem catalecticant_rank_le_two_of_normalized (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0)
    (h4 : α 4 = 0) (h5 : α 5 = α 3 ^ 2) (h6 : α 6 = 0) (h7 : α 7 = α 3 ^ 3) (h8 : α 8 = 0) :
    (catalecticant α).rank ≤ 2 := by
  let P : Matrix (Fin 3) (Fin 2) K := !![1, 0; 0, 1; α 3, 0]
  let R : Matrix (Fin 2) (Fin 7) K := fun i j ↦ catalecticant α (Fin.castLE (by omega) i) j
  have hPR : catalecticant α = P * R := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [P, R, catalecticant, h0, h1, h2, h4, h5, h6, h7, h8] <;> first | rfl | ring
  rw [hPR]
  exact (Matrix.rank_mul_le_left P R).trans (by simpa using Matrix.rank_le_width P)

end Star

/-! ## Roots of multiplicity `2`–`6` at the origin -/

section Scaling

variable {A : Type*} [CommRing A]

omit [CommRing A] in
private theorem lowerVecVal_update (z : Fin 11 → A) (c c' : A) (ℓ : Fin 4) :
    update (lowerVecVal z c ℓ) 7 c' = lowerVecVal z c' ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]

/-- The lower slope with last pair `(1, 0)`. -/
private theorem lowerAVal_eq_last (a : Fin 9 → A) (z : Fin 11 → A) (ℓ : Fin 4) :
    lowerAVal a z ℓ = homogVal a (lowerVecVal z 1 ℓ) (update 1 7 0) := by
  have h := homogVal_update_seven a (lowerVecVal z 1 ℓ) 1 1 1
  rw [lowerVecVal_update, lowerVecVal_update, show update (1 : Fin 8 → A) 7 1 = 1 by simp] at h
  rw [lowerAVal, lowerBVal, h]
  ring

private theorem lowerBVal_coeff (c : A) (a : Fin 9 → A) (z : Fin 11 → A) (ℓ : Fin 4) :
    lowerBVal (fun k ↦ c * a k) z ℓ = c * lowerBVal a z ℓ :=
  homogVal_coeff_mul c a _ _

private theorem lowerAVal_coeff (c : A) (a : Fin 9 → A) (z : Fin 11 → A) (ℓ : Fin 4) :
    lowerAVal (fun k ↦ c * a k) z ℓ = c * lowerAVal a z ℓ := by
  rw [lowerAVal_eq_last, lowerAVal_eq_last, homogVal_coeff_mul]

/-- The pair weights `(1, 1, 1, 1, s, s, s, 1)` of an upper face. -/
private def upperW (s : A) : Fin 8 → A := ![1, 1, 1, 1, s, s, s, 1]

private theorem prod_upperW (s : A) : ∏ j, upperW s j = s ^ 3 := by
  simp [upperW, Fin.prod_univ_eight]; ring

/-- `b'_i` has degree `4` in the coefficients. -/
theorem upperBVal_coeff (c : A) (a : Fin 9 → A) (z : Fin 11 → A) (i : Fin 4) :
    upperBVal (fun k ↦ c * a k) z i = c ^ 4 * upperBVal a z i := by
  have hn : upperNVal (fun k ↦ c * a k) z 0 i = fun j ↦ upperW c j * upperNVal a z 0 i j := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNVal, upperW, lowerBVal_coeff]
  have hd : upperDVal (fun k ↦ c * a k) z 1 i = fun j ↦ upperW c j * upperDVal a z 1 i j := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDVal, upperW, lowerAVal_coeff]
  rw [upperBVal, hn, hd, homogVal_coeff_mul, homogVal_pair_mul, prod_upperW, upperBVal]
  ring

/-- `a'_i` has degree `4` in the coefficients. -/
theorem upperAVal_coeff (c : A) (a : Fin 9 → A) (z : Fin 11 → A) (i : Fin 4) :
    upperAVal (fun k ↦ c * a k) z i = c ^ 4 * upperAVal a z i := by
  have hn : upperNVal (fun k ↦ c * a k) z 1 i = fun j ↦ upperW c j * upperNVal a z 1 i j := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNVal, upperW, lowerBVal_coeff]
  have hd : upperDVal (fun k ↦ c * a k) z 0 i = fun j ↦ upperW c j * upperDVal a z 0 i j := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDVal, upperW, lowerAVal_coeff]
  rw [upperAVal, hn, hd, homogVal_coeff_mul, homogVal_pair_mul, prod_upperW, upperAVal]
  ring

/-- **Homogeneity in the coefficients**: `c_ij(λ a, z) = λ⁸ c_ij(a, z)`. -/
theorem crossVal_coeff_smul (c : A) (a : Fin 9 → A) (z : Fin 11 → A) (i j : Fin 4) :
    crossVal (fun k ↦ c * a k) z i j = c ^ 8 * crossVal a z i j := by
  simp only [crossVal, upperBVal_coeff, upperAVal_coeff]
  ring

variable {a : Fin 9 → A} {k : ℕ} (ha : ∀ j : Fin 9, (j : ℕ) < k + 1 → a j = 0) (t : A)
  (z : Fin 11 → A)
include ha

private theorem lowerBVal_smul (ℓ : Fin 4) :
    lowerBVal a (fun i ↦ t * z i) ℓ = t ^ (k + 1) * lowerBVal (weightShift a (k + 1) t) z ℓ := by
  rw [lowerBVal, lowerBVal, ← homogVal_weight ha]
  congr 1
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]

private theorem lowerAVal_smul (ℓ : Fin 4) :
    lowerAVal a (fun i ↦ t * z i) ℓ = t ^ k * lowerAVal (weightShift a (k + 1) t) z ℓ := by
  have h := homogVal_weight_last (m := k + 1) (by omega) ha t (lowerVecVal z 1 ℓ)
    (update 1 7 0) (by simp)
  rw [Nat.add_sub_cancel] at h
  rw [lowerAVal_eq_last, lowerAVal_eq_last, ← h]
  congr 1
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]

private theorem upperBVal_smul (i : Fin 4) :
    upperBVal a (fun i ↦ t * z i) i =
      t ^ (4 * k + 1) * upperBVal (weightShift a (k + 1) t) z i := by
  have hn : upperNVal a (fun i ↦ t * z i) 0 i =
      fun j ↦ upperW (t ^ k) j * (t * upperNVal (weightShift a (k + 1) t) z 0 i j) := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNVal, upperW, lowerBVal_smul ha] <;> ring
  have hd : upperDVal a (fun i ↦ t * z i) 1 i =
      fun j ↦ upperW (t ^ k) j * upperDVal (weightShift a (k + 1) t) z 1 i j := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDVal, upperW, lowerAVal_smul ha]
  rw [upperBVal, hn, hd, homogVal_pair_mul, prod_upperW, homogVal_weight ha, upperBVal]
  ring

private theorem upperAVal_smul (i : Fin 4) :
    upperAVal a (fun i ↦ t * z i) i =
      t ^ (4 * k) * upperAVal (weightShift a (k + 1) t) z i := by
  have hn : upperNVal a (fun i ↦ t * z i) 1 i =
      fun j ↦ upperW (t ^ k) j * update (fun j ↦ t * upperNVal (weightShift a (k + 1) t) z 1 i j)
        7 (upperNVal (weightShift a (k + 1) t) z 1 i 7) j := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNVal, upperW, lowerBVal_smul ha] <;> ring
  have hd : upperDVal a (fun i ↦ t * z i) 0 i =
      fun j ↦ upperW (t ^ k) j * upperDVal (weightShift a (k + 1) t) z 0 i j := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDVal, upperW, lowerAVal_smul ha]
  rw [upperAVal, hn, hd, homogVal_pair_mul, prod_upperW,
    homogVal_weight_last (by omega) ha t _ _ (by fin_cases i <;> simp [upperDVal]), upperAVal]
  simp only [Nat.add_sub_cancel]
  ring

omit ha in
/-- **Weighted homogeneity of the cross value**: if `1 ≤ m` and `a_k = 0` for `k < m`, then
`c_ij(a, t z) = t^(8m-7) c_ij(weightShift a m t, z)`. A ring identity; no division. -/
theorem crossVal_smul {m : ℕ} (hm : 1 ≤ m) (ha : ∀ j : Fin 9, (j : ℕ) < m → a j = 0)
    (i j : Fin 4) :
    crossVal a (fun i ↦ t * z i) i j = t ^ (8 * m - 7) * crossVal (weightShift a m t) z i j := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [crossVal, upperBVal_smul ha, upperAVal_smul ha]
  rw [show 8 * (k + 1) - 7 = 8 * k + 1 by omega]
  ring

end Scaling

section Elementary

variable {K : Type*} [Field K]

/-- **The weight shift at `t = 0`**: `weightShift a m 0 = a_m · elem m`. -/
theorem weightShift_zero (a : Fin 9 → K) (m : Fin 9) :
    weightShift a (m : ℕ) 0 = fun k ↦ a m * elem m k := by
  ext k
  simp only [weightShift, elem]
  by_cases hk : k = m
  · subst hk; simp
  · have : (k : ℕ) ≠ m := fun h ↦ hk (Fin.ext h)
    split_ifs with h
    · rw [zero_pow (by omega)]; ring
    · ring

/-- The coordinates `(1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1)` of `puncturedOneData`. -/
def puncturedCoords : Fin 11 → K := ![1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem elem_crossVal_two :
    crossVal (elem 2 : Fin 9 → K) puncturedCoords 0 1 = -1000188 := by
  simp [crossVal, upperBVal, upperAVal, upperNVal, upperDVal, lowerAVal, lowerBVal,
    homogVal_eq_hv, hv, extend, elem, lowerVecVal, puncturedCoords]
  norm_num

private theorem elem_crossVal_three :
    crossVal (elem 3 : Fin 9 → K) puncturedCoords 0 1 = -218662500 := by
  simp [crossVal, upperBVal, upperAVal, upperNVal, upperDVal, lowerAVal, lowerBVal,
    homogVal_eq_hv, hv, extend, elem, lowerVecVal, puncturedCoords]
  norm_num

private theorem elem_crossVal_four :
    crossVal (elem 4 : Fin 9 → K) puncturedCoords 0 1 = -434109375 := by
  simp [crossVal, upperBVal, upperAVal, upperNVal, upperDVal, lowerAVal, lowerBVal,
    homogVal_eq_hv, hv, extend, elem, lowerVecVal, puncturedCoords]
  norm_num

private theorem elem_crossVal_five :
    crossVal (elem 5 : Fin 9 → K) puncturedCoords 0 1 = -9501786 := by
  simp [crossVal, upperBVal, upperAVal, upperNVal, upperDVal, lowerAVal, lowerBVal,
    homogVal_eq_hv, hv, extend, elem, lowerVecVal, puncturedCoords]
  norm_num

private theorem elem_crossVal_six :
    crossVal (elem 6 : Fin 9 → K) puncturedCoords 0 1 = -1029 := by
  simp [crossVal, upperBVal, upperAVal, upperNVal, upperDVal, lowerAVal, lowerBVal,
    homogVal_eq_hv, hv, extend, elem, lowerVecVal, puncturedCoords]
  norm_num

/-- **Elementary cross values at the punctured datum**: `c₀₁(e_m, v₀)` for `m = 2, …, 6`
(any field; the values are integers). -/
theorem elem_crossVal :
    crossVal (elem 2 : Fin 9 → K) puncturedCoords 0 1 = -1000188 ∧
      crossVal (elem 3 : Fin 9 → K) puncturedCoords 0 1 = -218662500 ∧
      crossVal (elem 4 : Fin 9 → K) puncturedCoords 0 1 = -434109375 ∧
      crossVal (elem 5 : Fin 9 → K) puncturedCoords 0 1 = -9501786 ∧
      crossVal (elem 6 : Fin 9 → K) puncturedCoords 0 1 = -1029 :=
  ⟨elem_crossVal_two, elem_crossVal_three, elem_crossVal_four, elem_crossVal_five,
    elem_crossVal_six⟩

private theorem elem_crossVal_ne_zero [CharZero K] (m : Fin 9) (hm : 2 ≤ (m : ℕ) ∧ (m : ℕ) ≤ 6) :
    crossVal (elem m : Fin 9 → K) puncturedCoords 0 1 ≠ 0 := by
  obtain ⟨e2, e3, e4, e5, e6⟩ := elem_crossVal (K := K)
  obtain ⟨h1, h2⟩ := hm
  fin_cases m <;> simp at h1 h2 <;> simp only [Fin.reduceFinMk] <;>
    first | (rw [e2]; norm_num) | (rw [e3]; norm_num) | (rw [e4]; norm_num) |
      (rw [e5]; norm_num) | (rw [e6]; norm_num)

open Polynomial in
/-- **No generic agreement for a root of multiplicity `2`–`6` at the origin**: in
characteristic `0`, if `α_k = 0` for `k < m`, `α_m ≠ 0` and `2 ≤ m ≤ 6`, then `Q_α` has no
generic agreement; `α_{m+1}, …, α₈` are arbitrary.
Scope: exactly the class `α₀ = … = α_{m-1} = 0 ≠ α_m`, `2 ≤ m ≤ 6`. Roots of `q` elsewhere
(gauge transport), multiplicity `7` or `8`, Conjecture S8 and BHCC are not covered. -/
theorem not_genericAgree_of_order [CharZero K] (α : Fin 9 → K) (m : Fin 9)
    (hm : 2 ≤ (m : ℕ) ∧ (m : ℕ) ≤ 6) (hz : ∀ k : Fin 9, (k : ℕ) < m → α k = 0) (hα : α m ≠ 0) :
    ¬ GenericAgree (equation α) := by
  intro h
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set R : K[X] := crossVal (weightShift (fun k ↦ C (α k)) m Polynomial.X) (fun k ↦ C (puncturedCoords k)) 0 1
    with hRdef
  have hR : ∀ t, R.eval t = crossVal (weightShift α m t) puncturedCoords 0 1 := by
    intro t
    rw [hRdef, ← Polynomial.coe_evalRingHom, crossVal_map]
    congr 1
    · ext k; rw [weightShift_map]; simp
    · ext k; simp
  have hR0 : R.eval 0 ≠ 0 := by
    rw [hR, weightShift_zero, crossVal_coeff_smul]
    exact mul_ne_zero (pow_ne_zero _ hα) (elem_crossVal_ne_zero m hm)
  have hvan : Polynomial.X ^ (8 * (m : ℕ) - 7) * R = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hR,
      ← crossVal_smul t puncturedCoords (by omega) hz, ← eval_crossPoly_equation]
    exact (cross_eval_eq_zero_of_genericAgree (equation_multiAffine α) h _).1
  have hR' : R = 0 := (mul_eq_zero.mp hvan).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  exact hR0 (by rw [hR', Polynomial.eval_zero])

end Elementary

/-! ## Gauge equivariance -/

section Gauge

variable {A : Type*} [CommRing A]

/-- **Gauge relation** for `g = (a b; c d)`: `homogVal α' (n, e) = homogVal α (a n + b e, c n + d e)`
for all pairs. Project-local: the Möbius action on the coefficient vector of `Q_α`. -/
def GaugeRel (a b c d : A) (α α' : Fin 9 → A) : Prop :=
  ∀ n e : Fin 8 → A, homogVal α' n e =
    homogVal α (fun i ↦ a * n i + b * e i) (fun i ↦ c * n i + d * e i)

/-- Translation `transl(r, α)_k = ∑_j C(8-k, j) r^j α_{k+j}`. -/
def transl (r : A) (α : Fin 9 → A) : Fin 9 → A :=
  fun k ↦ ∑ j ∈ range (8 - (k : ℕ) + 1), ((8 - (k : ℕ)).choose j : A) * (r ^ j * extend α (k + j))

/-- Shear `shear(c, α)_k = ∑_i C(k, i) c^(k-i) α_i`. -/
def shear (c : A) (α : Fin 9 → A) : Fin 9 → A :=
  fun k ↦ ∑ i ∈ range ((k : ℕ) + 1), ((k : ℕ).choose i : A) * (c ^ ((k : ℕ) - i) * extend α i)

private theorem extend_card (α : Fin 9 → A) (S : Finset (Fin 8)) :
    extend α S.card = α (cardIdx S) := by
  have hS : S.card < 9 := Nat.lt_succ_of_le (by simpa using S.card_le_univ)
  simp only [extend, hS, ↓reduceDIte]; rfl

/-- **Translation of the numerators**: `homogVal α (n + r e, e) = homogVal (transl r α) (n, e)`. -/
theorem homogVal_transl (r : A) (α : Fin 9 → A) (n e : Fin 8 → A) :
    homogVal α (fun i ↦ n i + r * e i) e = homogVal (transl r α) n e := by
  have step1 : ∀ S : Finset (Fin 8),
      α (cardIdx S) * ((∏ i ∈ S, (n i + r * e i)) * ∏ i ∈ Sᶜ, e i) =
        ∑ T ∈ S.powerset, α (cardIdx S) * r ^ (S \ T).card *
          ((∏ i ∈ T, n i) * ∏ i ∈ Tᶜ, e i) := by
    intro S
    rw [prod_add, sum_mul, mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [mem_powerset] at hT
    rw [prod_mul_distrib, prod_const]
    have hu : (∏ i ∈ S \ T, e i) * ∏ i ∈ Sᶜ, e i = ∏ i ∈ Tᶜ, e i := by
      rw [← prod_union]
      · congr 1
        ext i
        simp only [mem_union, mem_sdiff, mem_compl]
        constructor
        · rintro (⟨-, h⟩ | h)
          · exact h
          · exact fun hi ↦ h (hT hi)
        · intro h
          by_cases hi : i ∈ S
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr hi
      · rw [disjoint_left]
        intro i hi hi'
        exact (mem_compl.mp hi') (mem_sdiff.mp hi).1
    rw [← hu]
    ring
  rw [homogVal, homogVal, sum_congr rfl fun S _ ↦ step1 S,
    sum_comm' (t' := univ) (s' := fun T ↦ univ.filter (T ⊆ ·)) (by intro S T; simp)]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← sum_mul]
  congr 1
  rw [sum_nbij' (fun S ↦ S \ T) (fun U ↦ T ∪ U) (t := Tᶜ.powerset)
      (g := fun U ↦ extend α (T.card + U.card) * r ^ U.card)]
  · rw [sum_powerset_apply_card (fun m ↦ extend α (T.card + m) * r ^ m), card_compl,
      Fintype.card_fin, transl]
    simp only [cardIdx, nsmul_eq_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  · intro S _
    simp only [mem_powerset]
    intro i hi
    simp only [mem_sdiff] at hi
    exact mem_compl.mpr hi.2
  · intro U _
    simp
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact union_sdiff_of_subset hS
  · intro U hU
    simp only [mem_powerset] at hU
    ext i
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h
      exact ⟨Or.inr h, fun h' ↦ (mem_compl.mp (hU h)) h'⟩
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    rw [add_comm, card_sdiff_add_card_eq_card hS, extend_card]

/-- **Complement symmetry**: `homogVal α (n, e) = homogVal (rev α) (e, n)`. -/
theorem homogVal_rev (α : Fin 9 → A) (n e : Fin 8 → A) :
    homogVal α n e = homogVal (fun k ↦ α k.rev) e n := by
  rw [homogVal, homogVal]
  refine Fintype.sum_bijective compl compl_involutive.bijective _ _ fun S ↦ ?_
  have : (cardIdx Sᶜ).rev = cardIdx S := by
    ext
    simp only [cardIdx, Fin.val_rev, card_compl, Fintype.card_fin]
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  rw [this, compl_compl]
  ring

private theorem rev_shear (c : A) (α : Fin 9 → A) :
    (fun k ↦ shear c α k.rev) = transl c (fun k ↦ α k.rev) := by
  ext k
  fin_cases k <;>
    simp [shear, transl, extend, sum_range_succ, Fin.rev] <;> norm_num [Nat.choose] <;> ring

/-- **Translation is a gauge**: `GaugeRel 1 r 0 1 α (transl r α)`. -/
theorem gaugeRel_transl (r : A) (α : Fin 9 → A) : GaugeRel 1 r 0 1 α (transl r α) := by
  intro n e
  rw [← homogVal_transl]
  congr 1 <;> ext i <;> ring

/-- **Shear is a gauge**: `GaugeRel 1 0 c 1 α (shear c α)`. -/
theorem gaugeRel_shear (c : A) (α : Fin 9 → A) : GaugeRel 1 0 c 1 α (shear c α) := by
  intro n e
  rw [homogVal_rev (shear c α), rev_shear, ← homogVal_transl, homogVal_rev (fun k ↦ α k.rev)]
  simp only [Fin.rev_rev]
  congr 1 <;> ext i <;> ring

/-- The diagonal polynomial `q_α(s) = ∑_k C(8, k) α_k s^k`. -/
noncomputable def diagPoly (α : Fin 9 → A) : Polynomial A :=
  ∑ k : Fin 9, Polynomial.C ((Nat.choose 8 k : A) * α k) * Polynomial.X ^ (k : ℕ)

/-- `transl(r, α)₀ = q_α(r)`. -/
theorem transl_zero (r : A) (α : Fin 9 → A) : transl r α 0 = (diagPoly α).eval r := by
  simp [transl, diagPoly, Fin.sum_univ_succ, sum_range_succ, extend]
  ring

/-- The three lowest shear values. -/
theorem shear_low (c : A) (α : Fin 9 → A) :
    shear c α 0 = α 0 ∧ shear c α 1 = α 1 + c * α 0 ∧
      shear c α 2 = α 2 + 2 * c * α 1 + c ^ 2 * α 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [shear, sum_range_succ, extend] <;> ring

end Gauge

/-! ### Homogeneous certificate values -/

section Homogeneous

variable {A : Type*} [CommRing A] (a : Fin 9 → A) (n e : Fin 11 → A)

/-- Homogeneous lower constant term: pairs `(n_k, e_k)`, last pair `(0, 1)`. -/
def lowerBH (ℓ : Fin 4) : A := homogVal a (lowerVecVal n 0 ℓ) (lowerVecVal e 1 ℓ)

/-- Homogeneous lower slope: pairs `(n_k, e_k)`, last pair `(1, 0)`. -/
def lowerAH (ℓ : Fin 4) : A := homogVal a (lowerVecVal n 1 ℓ) (lowerVecVal e 0 ℓ)

/-- Numerators of the homogeneous upper-face pairs. -/
def upperNH (c : A) : Fin 4 → Fin 8 → A :=
  ![![n 1, n 5, n 6, n 7, -lowerBH a n e 0, -lowerBH a n e 1, -lowerBH a n e 2, c],
    ![n 2, n 5, n 8, n 9, -lowerBH a n e 0, -lowerBH a n e 1, -lowerBH a n e 3, c],
    ![n 3, n 6, n 8, n 10, -lowerBH a n e 0, -lowerBH a n e 2, -lowerBH a n e 3, c],
    ![n 4, n 7, n 9, n 10, -lowerBH a n e 1, -lowerBH a n e 2, -lowerBH a n e 3, c]]

/-- Denominators of the homogeneous upper-face pairs. -/
def upperDH (c : A) : Fin 4 → Fin 8 → A :=
  ![![e 1, e 5, e 6, e 7, lowerAH a n e 0, lowerAH a n e 1, lowerAH a n e 2, c],
    ![e 2, e 5, e 8, e 9, lowerAH a n e 0, lowerAH a n e 1, lowerAH a n e 3, c],
    ![e 3, e 6, e 8, e 10, lowerAH a n e 0, lowerAH a n e 2, lowerAH a n e 3, c],
    ![e 4, e 7, e 9, e 10, lowerAH a n e 1, lowerAH a n e 2, lowerAH a n e 3, c]]

/-- Homogeneous upper constant term (last pair `(0, 1)`). -/
def upperBH (i : Fin 4) : A := homogVal a (upperNH a n e 0 i) (upperDH a n e 1 i)

/-- Homogeneous upper slope (last pair `(1, 0)`). -/
def upperAH (i : Fin 4) : A := homogVal a (upperNH a n e 1 i) (upperDH a n e 0 i)

/-- Homogeneous cross value `c^H_ij = b'^H_i a'^H_j - b'^H_j a'^H_i`. Project-local: the
gauge-equivariant form of `crossVal`. -/
def crossValH (i j : Fin 4) : A :=
  upperBH a n e i * upperAH a n e j - upperBH a n e j * upperAH a n e i

omit [CommRing A] in
private theorem upperNH_update [CommRing A] (c c' : A) (i : Fin 4) :
    update (upperNH a n e c i) 7 c' = upperNH a n e c' i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNH]

omit [CommRing A] in
private theorem upperDH_update [CommRing A] (c c' : A) (i : Fin 4) :
    update (upperDH a n e c i) 7 c' = upperDH a n e c' i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDH]

/-- **Affine coordinates**: `c_ij(α, z) = c^H_ij(α, z, 1)`. -/
theorem crossVal_eq_crossValH (z : Fin 11 → A) (i j : Fin 4) :
    crossVal a z i j = crossValH a z 1 i j := by
  have hB : ∀ ℓ, lowerBVal a z ℓ = lowerBH a z 1 ℓ := fun ℓ ↦ by
    rw [lowerBVal, lowerBH]
    congr 1
    fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have hA : ∀ ℓ, lowerAVal a z ℓ = lowerAH a z 1 ℓ := fun ℓ ↦ by
    rw [lowerAVal_eq_last, lowerAH]
    congr 1
    fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have hN : ∀ c i, upperNVal a z c i = upperNH a z 1 c i := fun c i ↦ by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNVal, upperNH, hB]
  have hD : ∀ c i, upperDVal a z c i = upperDH a z 1 c i := fun c i ↦ by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDVal, upperDH, hA]
  simp only [crossVal, crossValH, upperBVal, upperAVal, upperBH, upperAH, hN, hD]

section GaugeH

variable {a b c d : A} {α α' : Fin 9 → A} (hg : GaugeRel a b c d α α')
include hg

private theorem lowerBH_gauge (ℓ : Fin 4) :
    lowerBH α' n e ℓ = d * lowerBH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) ℓ +
      b * lowerAH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) ℓ := by
  rw [lowerBH, hg, lowerBH, lowerAH]
  have h := homogVal_update_seven α (lowerVecVal (fun k ↦ a * n k + b * e k) 0 ℓ)
    (lowerVecVal (fun k ↦ c * n k + d * e k) 0 ℓ) b d
  rw [lowerVecVal_update, lowerVecVal_update, lowerVecVal_update, lowerVecVal_update,
    lowerVecVal_update, lowerVecVal_update] at h
  rw [show (fun i ↦ a * lowerVecVal n 0 ℓ i + b * lowerVecVal e 1 ℓ i) =
      lowerVecVal (fun k ↦ a * n k + b * e k) b ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal],
    show (fun i ↦ c * lowerVecVal n 0 ℓ i + d * lowerVecVal e 1 ℓ i) =
      lowerVecVal (fun k ↦ c * n k + d * e k) d ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal], h]
  ring

private theorem lowerAH_gauge (ℓ : Fin 4) :
    lowerAH α' n e ℓ = c * lowerBH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) ℓ +
      a * lowerAH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) ℓ := by
  rw [lowerAH, hg, lowerBH, lowerAH]
  have h := homogVal_update_seven α (lowerVecVal (fun k ↦ a * n k + b * e k) 0 ℓ)
    (lowerVecVal (fun k ↦ c * n k + d * e k) 0 ℓ) a c
  rw [lowerVecVal_update, lowerVecVal_update, lowerVecVal_update, lowerVecVal_update,
    lowerVecVal_update, lowerVecVal_update] at h
  rw [show (fun i ↦ a * lowerVecVal n 1 ℓ i + b * lowerVecVal e 0 ℓ i) =
      lowerVecVal (fun k ↦ a * n k + b * e k) a ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal],
    show (fun i ↦ c * lowerVecVal n 1 ℓ i + d * lowerVecVal e 0 ℓ i) =
      lowerVecVal (fun k ↦ c * n k + d * e k) c ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal], h]
  ring

private theorem upperH_gauge (x y : A) (i : Fin 4) :
    homogVal α' (upperNH α' n e x i) (upperDH α' n e y i) =
      (a * d - b * c) ^ 3 *
        homogVal α (upperNH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k)
          (a * x + b * y) i)
          (upperDH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) (c * x + d * y) i) := by
  rw [hg, ← prod_upperW, ← homogVal_pair_mul]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperNH, upperDH, upperW, lowerBH_gauge n e hg, lowerAH_gauge n e hg] <;> ring

/-- **Equivariance of the cross value**: under `GaugeRel a b c d α α'`,
`c^H_ij(α', n, e) = Δ⁷ c^H_ij(α, a n + b e, c n + d e)` with `Δ = a d - b c`. A ring identity. -/
theorem crossValH_gauge (i j : Fin 4) :
    crossValH α' n e i j = (a * d - b * c) ^ 7 *
      crossValH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) i j := by
  have key : ∀ (x y : A) (i : Fin 4),
      homogVal α' (upperNH α' n e x i) (upperDH α' n e y i) =
        (a * d - b * c) ^ 3 * ((a * x + b * y) *
          upperAH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) i +
          (c * x + d * y) *
          upperBH α (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) i) := by
    intro x y i
    rw [upperH_gauge n e hg, upperAH, upperBH, ← upperNH_update _ _ _ 0 (a * x + b * y),
      ← upperDH_update _ _ _ 0 (c * x + d * y), homogVal_update_seven, upperNH_update,
      upperNH_update, upperDH_update, upperDH_update]
  simp only [crossValH, upperBH, upperAH, key]
  ring

end GaugeH

/-- The pair weights of lower face `ℓ` (last weight `1`). -/
def lowerWeight (w : Fin 11 → A) (ℓ : Fin 4) : A := ∏ k, lowerVecVal w 1 ℓ k

/-- The pair weights of upper face `i`: raw weights, the three entering lower-face weights,
and last weight `1`. -/
def upperWeightVec (w : Fin 11 → A) : Fin 4 → Fin 8 → A :=
  ![![w 1, w 5, w 6, w 7, lowerWeight w 0, lowerWeight w 1, lowerWeight w 2, 1],
    ![w 2, w 5, w 8, w 9, lowerWeight w 0, lowerWeight w 1, lowerWeight w 3, 1],
    ![w 3, w 6, w 8, w 10, lowerWeight w 0, lowerWeight w 2, lowerWeight w 3, 1],
    ![w 4, w 7, w 9, w 10, lowerWeight w 1, lowerWeight w 2, lowerWeight w 3, 1]]

/-- The total weight `Π_i(w)` of upper face `i`. -/
def upperWeight (w : Fin 11 → A) (i : Fin 4) : A := ∏ k, upperWeightVec w i k

private theorem upperH_pair (w : Fin 11 → A) (x y : A) (i : Fin 4) :
    homogVal a (upperNH a (fun k ↦ w k * n k) (fun k ↦ w k * e k) x i)
        (upperDH a (fun k ↦ w k * n k) (fun k ↦ w k * e k) y i) =
      upperWeight w i * homogVal a (upperNH a n e x i) (upperDH a n e y i) := by
  have hB : ∀ ℓ, lowerBH a (fun k ↦ w k * n k) (fun k ↦ w k * e k) ℓ =
      lowerWeight w ℓ * lowerBH a n e ℓ := fun ℓ ↦ by
    rw [lowerBH, lowerBH, lowerWeight, ← homogVal_pair_mul]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have hA : ∀ ℓ, lowerAH a (fun k ↦ w k * n k) (fun k ↦ w k * e k) ℓ =
      lowerWeight w ℓ * lowerAH a n e ℓ := fun ℓ ↦ by
    rw [lowerAH, lowerAH, lowerWeight, ← homogVal_pair_mul]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  rw [upperWeight, ← homogVal_pair_mul]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperNH, upperDH, upperWeightVec, hB, hA]

/-- **Pairwise scaling of the cross value**:
`c^H_ij(α, w n, w e) = Π_i(w) Π_j(w) c^H_ij(α, n, e)`. -/
theorem crossValH_pair_mul (w : Fin 11 → A) (i j : Fin 4) :
    crossValH a (fun k ↦ w k * n k) (fun k ↦ w k * e k) i j =
      upperWeight w i * upperWeight w j * crossValH a n e i j := by
  simp only [crossValH, upperBH, upperAH, upperH_pair]
  ring

end Homogeneous

/-! ### Cross vanishing -/

section CrossVanish

variable {K : Type*} [Field K]

/-- **Cross vanishing**: `c₀₁(α, z) = 0` for every `z`. Project-local: the gauge-invariant
consequence of generic agreement used for necessity. -/
def CrossVanish (α : Fin 9 → K) : Prop := ∀ z : Fin 11 → K, crossVal α z 0 1 = 0

/-- **Generic agreement gives cross vanishing** (infinite field). -/
theorem crossVanish_of_genericAgree [Infinite K] {α : Fin 9 → K}
    (h : GenericAgree (equation α)) : CrossVanish α := fun z ↦ by
  rw [← eval_crossPoly_equation]
  exact (cross_eval_eq_zero_of_genericAgree (equation_multiAffine α) h z).1

/-- Cross vanishing is invariant under scalar multiples. -/
theorem crossVanish_smul {α : Fin 9 → K} (s : K) (h : CrossVanish α) :
    CrossVanish (fun k ↦ s * α k) := fun z ↦ by
  rw [crossVal_coeff_smul, h z, mul_zero]

/-- **Cross vanishing is gauge invariant**: over an infinite field, if `c ≠ 0` or `d ≠ 0` and
`GaugeRel a b c d α α'`, then `CrossVanish α → CrossVanish α'`. No hypothesis on `Δ`,
regularity or poles. -/
theorem crossVanish_gauge [Infinite K] {a b c d : K} {α α' : Fin 9 → K} (hcd : c ≠ 0 ∨ d ≠ 0)
    (hg : GaugeRel a b c d α α') (h : CrossVanish α) : CrossVanish α' := by
  have hP : (∏ k : Fin 11, (MvPolynomial.C c * X k + MvPolynomial.C d) :
      MvPolynomial (Fin 11) K) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _ hk
    have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hk
    have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) hk
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero, mul_zero,
      zero_add, mul_one] at h0 h1
    rcases hcd with hc | hd
    · exact hc (by rw [h0, add_zero] at h1; exact h1)
    · exact hd h0
  have hC : crossPoly (equation α') 0 1 = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hP fun z hz ↦ ?_
    rw [map_prod] at hz
    have hl : ∀ k, c * z k + d ≠ 0 := fun k ↦ by
      have := Finset.prod_ne_zero_iff.mp hz k (mem_univ _)
      simpa using this
    rw [eval_crossPoly_equation, crossVal_eq_crossValH, crossValH_gauge _ _ hg]
    have e1 : (fun k ↦ a * z k + b * (1 : Fin 11 → K) k) =
        fun k ↦ (c * z k + d) * ((a * z k + b) / (c * z k + d)) := by
      ext k
      rw [Pi.one_apply, mul_one, mul_div_cancel₀ _ (hl k)]
    have e2 : (fun k ↦ c * z k + d * (1 : Fin 11 → K) k) =
        fun k ↦ (c * z k + d) * (1 : Fin 11 → K) k := by
      ext k; simp
    rw [e1, e2, crossValH_pair_mul, ← crossVal_eq_crossValH, h, mul_zero, mul_zero]
  intro z
  rw [← eval_crossPoly_equation, hC, map_zero]

/-- **Star necessity from cross vanishing**: over an infinite field, in the gauge
`α₀ = α₂ = 0`, `α₁ = 1`, `CrossVanish α` forces `H_α = 0`. -/
theorem starH_eq_zero_of_crossVanish [Infinite K] (α : Fin 9 → K) (h0 : α 0 = 0)
    (h1 : α 1 = 1) (h2 : α 2 = 0) (h : CrossVanish α) : starH α = 0 := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_zero, ← crossPoly_star α h0 h1 h2 t, eval_crossPoly_equation]
  exact h _

open Polynomial in
/-- **No cross vanishing for a root of multiplicity `2`–`6` at the origin** (characteristic
`0`): if `α_k = 0` for `k < m`, `α_m ≠ 0` and `2 ≤ m ≤ 6`, then `¬ CrossVanish α`. -/
theorem not_crossVanish_of_order [CharZero K] (α : Fin 9 → K) (m : Fin 9)
    (hm : 2 ≤ (m : ℕ) ∧ (m : ℕ) ≤ 6) (hz : ∀ k : Fin 9, (k : ℕ) < m → α k = 0) (hα : α m ≠ 0) :
    ¬ CrossVanish α := by
  intro h
  set R : K[X] := crossVal (weightShift (fun k ↦ C (α k)) m Polynomial.X)
    (fun k ↦ C (puncturedCoords k)) 0 1 with hRdef
  have hR : ∀ t, R.eval t = crossVal (weightShift α m t) puncturedCoords 0 1 := by
    intro t
    rw [hRdef, ← Polynomial.coe_evalRingHom, crossVal_map]
    congr 1
    · ext k; rw [weightShift_map]; simp
    · ext k; simp
  have hR0 : R.eval 0 ≠ 0 := by
    rw [hR, weightShift_zero, crossVal_coeff_smul]
    exact mul_ne_zero (pow_ne_zero _ hα) (elem_crossVal_ne_zero m hm)
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hvan : Polynomial.X ^ (8 * (m : ℕ) - 7) * R = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hR,
      ← crossVal_smul t puncturedCoords (by omega) hz]
    exact h _
  have hR' : R = 0 := (mul_eq_zero.mp hvan).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  exact hR0 (by rw [hR', Polynomial.eval_zero])

end CrossVanish

/-! ### Catalecticant factorizations -/

section Catalecticant

variable {K : Type*} [Field K]

/-- `U_n(r)_{ip} = C(n-1-i, p-i) r^(p-i)` for `i ≤ p`, else `0`. -/
def translMat (n : ℕ) (r : K) : Matrix (Fin n) (Fin n) K :=
  fun i p ↦ if (i : ℕ) ≤ p then ((n - 1 - i).choose (p - i) : K) * r ^ ((p : ℕ) - i) else 0

/-- `L_n(c)_{ip} = C(i, p) c^(i-p)` for `p ≤ i`, else `0`. -/
def shearMat (n : ℕ) (c : K) : Matrix (Fin n) (Fin n) K :=
  fun i p ↦ if (p : ℕ) ≤ i then ((i : ℕ).choose p : K) * c ^ ((i : ℕ) - p) else 0

/-- **Catalecticant of a translation**: `Cat(transl(r, α)) = U₃(r) Cat(α) U₇(r)ᵀ`. -/
theorem catalecticant_transl (r : K) (α : Fin 9 → K) :
    catalecticant (transl r α) = translMat 3 r * catalecticant α * (translMat 7 r).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, translMat, catalecticant, transl, sum_range_succ,
      extend] <;> norm_num [Nat.choose] <;> ring

/-- **Catalecticant of a shear**: `Cat(shear(c, α)) = L₃(c) Cat(α) L₇(c)ᵀ`. -/
theorem catalecticant_shear (c : K) (α : Fin 9 → K) :
    catalecticant (shear c α) = shearMat 3 c * catalecticant α * (shearMat 7 c).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, shearMat, catalecticant, shear, sum_range_succ,
      extend] <;> norm_num [Nat.choose] <;> ring

/-- `transl(-r, ·)` inverts `transl(r, ·)`. -/
theorem transl_neg_transl (r : K) (α : Fin 9 → K) : transl (-r) (transl r α) = α := by
  ext k
  fin_cases k <;> simp [transl, sum_range_succ, extend] <;> norm_num [Nat.choose] <;> ring

/-- `shear(-c, ·)` inverts `shear(c, ·)`. -/
theorem shear_neg_shear (c : K) (α : Fin 9 → K) : shear (-c) (shear c α) = α := by
  ext k
  fin_cases k <;> simp [shear, sum_range_succ, extend] <;> norm_num [Nat.choose] <;> ring

private theorem rank_catalecticant_transl_le (r : K) (α : Fin 9 → K) :
    (catalecticant (transl r α)).rank ≤ (catalecticant α).rank := by
  rw [catalecticant_transl]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem rank_catalecticant_shear_le (c : K) (α : Fin 9 → K) :
    (catalecticant (shear c α)).rank ≤ (catalecticant α).rank := by
  rw [catalecticant_shear]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem rank_catalecticant_smul_le (s : K) (α : Fin 9 → K) :
    (catalecticant (fun k ↦ s * α k)).rank ≤ (catalecticant α).rank := by
  have : catalecticant (fun k ↦ s * α k) =
      Matrix.diagonal (fun _ ↦ s) * catalecticant α := by
    ext i j
    simp [catalecticant, Matrix.diagonal_mul]
  rw [this]
  exact Matrix.rank_mul_le_right _ _

/-- **Rank invariance under translation**. -/
theorem rank_catalecticant_transl (r : K) (α : Fin 9 → K) :
    (catalecticant (transl r α)).rank = (catalecticant α).rank := by
  refine le_antisymm (rank_catalecticant_transl_le r α) ?_
  have := rank_catalecticant_transl_le (-r) (transl r α)
  rwa [transl_neg_transl] at this

/-- **Rank invariance under shear**. -/
theorem rank_catalecticant_shear (c : K) (α : Fin 9 → K) :
    (catalecticant (shear c α)).rank = (catalecticant α).rank := by
  refine le_antisymm (rank_catalecticant_shear_le c α) ?_
  have := rank_catalecticant_shear_le (-c) (shear c α)
  rwa [shear_neg_shear] at this

/-- **Rank invariance under a nonzero scalar**. -/
theorem rank_catalecticant_smul {s : K} (hs : s ≠ 0) (α : Fin 9 → K) :
    (catalecticant (fun k ↦ s * α k)).rank = (catalecticant α).rank := by
  refine le_antisymm (rank_catalecticant_smul_le s α) ?_
  have := rank_catalecticant_smul_le s⁻¹ (fun k ↦ s * α k)
  simp only [← mul_assoc, inv_mul_cancel₀ hs, one_mul] at this
  exact this

end Catalecticant

/-! ### The necessity half of Conjecture S8 -/

section Necessity

variable {K : Type*} [Field K]

/-- **No generic agreement for pure powers** (infinite field). -/
theorem not_purePower_of_genericAgree [Infinite K] {α : Fin 9 → K}
    (h : GenericAgree (equation α)) : ¬ PurePower α := by
  intro hp
  obtain ⟨g, hg, hgz⟩ := h
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  exact purePower_no_regular hp _ (hgz z hz).1

private theorem diagPoly_coeff (α : Fin 9 → K) (k : Fin 9) :
    (diagPoly α).coeff k = (Nat.choose 8 k : K) * α k := by
  rw [diagPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    have : (k : ℕ) ≠ j := fun h ↦ hj (Fin.ext h).symm
    simp [this]
  · simp

private theorem rank_le_two_of_low_zero (α : Fin 9 → K)
    (hlow : ∀ k : Fin 9, (k : ℕ) < 7 → α k = 0) : (catalecticant α).rank ≤ 2 := by
  let P : Matrix (Fin 3) (Fin 2) K := !![0, 0; 1, 0; 0, 1]
  let R : Matrix (Fin 2) (Fin 7) K := fun i j ↦ catalecticant α i.succ j
  have hPR : catalecticant α = P * R := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · simp [P, R, catalecticant]
      exact hlow _ (by simp)
    · simp [P, R, catalecticant]
    · simp [P, R, catalecticant]
  rw [hPR]
  exact (Matrix.rank_mul_le_left P R).trans (by simpa using Matrix.rank_le_width P)

/-- **Necessity half of Conjecture S8**: over an algebraically closed field of characteristic
`0`, generic agreement of `Q_α` forces `rank Cat(α) ≤ 2` and `α` not a pure power.
Scope: the "only if" direction for `GenericAgree` as defined. Sufficiency, the S8 iff and
BHCC are not addressed. -/
theorem catalecticant_rank_le_two_of_genericAgree [IsAlgClosed K] [CharZero K]
    {α : Fin 9 → K} (h : GenericAgree (equation α)) :
    (catalecticant α).rank ≤ 2 ∧ ¬ PurePower α := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hpp := not_purePower_of_genericAgree h
  refine ⟨?_, hpp⟩
  have hcv := crossVanish_of_genericAgree h
  have hk : ∃ k : Fin 9, 1 ≤ (k : ℕ) ∧ α k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hpp
    refine ⟨α 0, 0, 1, fun k ↦ ?_⟩
    by_cases hk0 : (k : ℕ) = 0
    · have : k = 0 := Fin.ext hk0
      subst this; simp
    · rw [hcon k (by omega), zero_pow hk0]; ring
  obtain ⟨k, hk1, hαk⟩ := hk
  have hdeg : (diagPoly α).degree ≠ 0 := by
    intro hd
    have hnd : (diagPoly α).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (p := diagPoly α) (n := k) (by omega)
    rw [diagPoly_coeff] at hc
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') hαk hc
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  set α' := transl r α with hα'
  have h0' : α' 0 = 0 := by rw [hα', transl_zero]; exact hr
  have hcv' : CrossVanish α' :=
    crossVanish_gauge (Or.inr one_ne_zero) (gaugeRel_transl r α) hcv
  rw [← rank_catalecticant_transl r α]
  by_cases hlow : ∀ k : Fin 9, (k : ℕ) < 7 → α' k = 0
  · exact rank_le_two_of_low_zero α' hlow
  push Not at hlow
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < 7, α' ⟨m, by omega⟩ ≠ 0 := by
    obtain ⟨k, hk, hne⟩ := hlow
    exact ⟨k, hk, hne⟩
  obtain ⟨hm7, hmne⟩ := Nat.find_spec hex
  have hbelow : ∀ k : Fin 9, (k : ℕ) < Nat.find hex → α' k = 0 := by
    intro k hk
    by_contra hne
    exact Nat.find_min hex hk ⟨by omega, hne⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have e : (⟨Nat.find hex, by omega⟩ : Fin 9) = 0 := Fin.ext h0
    rw [e] at hmne
    exact hmne h0'
  by_cases hm1 : Nat.find hex = 1
  · have hu : α' 1 ≠ 0 := by
      have := hmne
      rwa [show (⟨Nat.find hex, by omega⟩ : Fin 9) = 1 from Fin.ext hm1] at this
    set u := α' 1 with hu_def
    set cc := -α' 2 / (2 * u) with hcc
    set α'' := shear cc α' with hα''
    obtain ⟨s0, s1, s2⟩ := shear_low cc α'
    rw [← hα''] at s0 s1 s2
    have e0 : α'' 0 = 0 := by rw [s0, h0']
    have e1 : α'' 1 = u := by rw [s1, h0', mul_zero, add_zero]
    have e2 : α'' 2 = 0 := by
      rw [s2, h0', mul_zero, add_zero, hcc]
      field_simp
      ring
    set β : Fin 9 → K := fun k ↦ u⁻¹ * α'' k with hβ
    have b0 : β 0 = 0 := by simp [hβ, e0]
    have b1 : β 1 = 1 := by simp [hβ, e1, hu]
    have b2 : β 2 = 0 := by simp [hβ, e2]
    have hcvβ : CrossVanish β :=
      crossVanish_smul u⁻¹ (crossVanish_gauge (Or.inr one_ne_zero) (gaugeRel_shear cc α') hcv')
    obtain ⟨b4, b5, b6, b7, b8⟩ :=
      normalized_of_starH_eq_zero β b0 b1 b2 (starH_eq_zero_of_crossVanish β b0 b1 b2 hcvβ)
    have hrk := catalecticant_rank_le_two_of_normalized β b0 b1 b2 b4 b5 b6 b7 b8
    have hβu : (fun k ↦ u * β k) = α'' := by
      ext k
      simp only [hβ, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    rw [← rank_catalecticant_shear cc α', ← hα'', ← hβu, rank_catalecticant_smul hu]
    exact hrk
  · exfalso
    have hm2 : 2 ≤ Nat.find hex := by omega
    exact not_crossVanish_of_order α' ⟨Nat.find hex, by omega⟩ ⟨hm2, by show Nat.find hex ≤ 6; omega⟩
      hbelow hmne hcv'

end Necessity

/-! ## Sufficiency, part 1: two-power generic agreement -/

section TwoPowerGeneric

variable {K : Type*} [Field K]

/-- **A constant fixed point is a regular agreeing datum**: if `Q` is multi-affine, the
constant face `F_x` with last entry `x` is a zero of `Q` and the slope at `F_x` is nonzero,
then every face of the constant datum is `F_x`; so any face predicate holding at `F_x` holds
on all eight faces, and the datum agrees. -/
theorem const_facesSat_agree {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {x : K}
    (hx : Q (update (face x x x x x x x) 7 x) = 0) (hs : slope Q (face x x x x x x x) ≠ 0)
    {R : (Fin 8 → K) → Prop} (hR : R (face x x x x x x x)) :
    (initialOfCoords fun _ : Fin 11 ↦ x).FacesSat Q R ∧
      (initialOfCoords fun _ : Fin 11 ↦ x).Agree Q := by
  have hsol : solve Q (face x x x x x x x) = x := ((solve_spec hQ _ hs x).mp hx).symm
  simp only [Initial.FacesSat, Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃,
    Initial.top₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
    Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    initialOfCoords, hsol]
  exact ⟨⟨hR, hR, hR, hR, hR, hR, hR, hR⟩, trivial, trivial, trivial⟩

private theorem twoPower_swap (a b u u' w w' : K) :
    twoPower a b u u' w w' = twoPower b a w w' u u' := by
  funext f; simp only [twoPower]; ring

/-- **Numerator chart preserved**: on a face satisfying `twoPowerReg`, with `b ≠ 0` and
`u w' − u' w ≠ 0`, the solved value has nonzero Möbius numerator `u · solve + u'`. -/
theorem twoPower_solve_num {a b u u' w w' : K} (hb : b ≠ 0) (hdet : u * w' - u' * w ≠ 0)
    {p q r s t m n : K} (h : twoPowerReg a b u u' w w' (face p q r s t m n)) :
    u * solve (twoPower a b u u' w w') (face p q r s t m n) + u' ≠ 0 := by
  have h' : twoPowerReg b a w w' u u' (face p q r s t m n) :=
    ⟨fun j ↦ (h.1 j).symm, by rw [← twoPower_swap]; exact h.2⟩
  rw [twoPower_swap]
  exact twoPower_solve_den hb (fun h0 ↦ hdet (by linear_combination -h0)) h'

/-- **The two-power domain polynomial**
`g = regPoly(twoPower a b u u' w w') · ∏_{k<11} (u X_k + u')(w X_k + w')`. -/
noncomputable def twoPowerDomainPoly (a b u u' w w' : K) : MvPolynomial (Fin 11) K :=
  regPoly (twoPower a b u u' w w') *
    ∏ k : Fin 11, (C u * X k + C u') * (C w * X k + C w')

private theorem twoPowerReg_face {a b u u' w w' p q r s t m n : K}
    (hp : u * p + u' ≠ 0 ∧ w * p + w' ≠ 0) (hq : u * q + u' ≠ 0 ∧ w * q + w' ≠ 0)
    (hr : u * r + u' ≠ 0 ∧ w * r + w' ≠ 0) (hs : u * s + u' ≠ 0 ∧ w * s + w' ≠ 0)
    (ht : u * t + u' ≠ 0 ∧ w * t + w' ≠ 0) (hm : u * m + u' ≠ 0 ∧ w * m + w' ≠ 0)
    (hn : u * n + u' ≠ 0 ∧ w * n + w' ≠ 0)
    (hsl : slope (twoPower a b u u' w w') (face p q r s t m n) ≠ 0) :
    twoPowerReg a b u u' w w' (face p q r s t m n) :=
  ⟨fun j ↦ by fin_cases j <;> simpa [face], hsl⟩

/-- **Two-power forms agree generically** (any field): if `a, b ≠ 0`, `u w' − u' w ≠ 0` and
some `x` satisfies `a (u x + u')⁸ + b (w x + w')⁸ = 0`, then the two-power model has generic
agreement, with witness `twoPowerDomainPoly`. -/
theorem twoPower_genericAgree {a b u u' w w' : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdet : u * w' - u' * w ≠ 0) {x : K}
    (hx : a * (u * x + u') ^ 8 + b * (w * x + w') ^ 8 = 0) :
    GenericAgree (twoPower a b u u' w w') := by
  have hQ := twoPower_multiAffine a b u u' w w'
  refine ⟨twoPowerDomainPoly a b u u' w w', ?_, fun z hz ↦ ?_⟩
  · set A := u * x + u'
    set B := w * x + w'
    have hdetAB : u * w' - u' * w = u * B - w * A := by simp only [A, B]; ring
    have hA : A ≠ 0 := fun h0 ↦ by
      have hB : B = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.mp
        ((mul_eq_zero.mp (by rw [h0] at hx; simpa using hx)).resolve_left hb)
      exact hdet (by rw [hdetAB, h0, hB]; ring)
    have hB : B ≠ 0 := fun h0 ↦ by
      have hA' : A = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.mp
        ((mul_eq_zero.mp (by rw [h0] at hx; simpa using hx)).resolve_left ha)
      exact hA hA'
    have hval : twoPower a b u u' w w' (update (face x x x x x x x) 7 x) = 0 := by
      rw [← hx]; simp [twoPower, Fin.prod_univ_eight, face, update, A, B]; ring
    have hsl : slope (twoPower a b u u' w w') (face x x x x x x x) ≠ 0 := by
      rw [twoPower_slope]
      intro h0
      apply mul_ne_zero (mul_ne_zero hb (pow_ne_zero 7 hB)) hdet
      rw [hdetAB]
      linear_combination u * hx - A * h0
    have hreg := (const_facesSat_agree hQ hval hsl (R := fun f ↦ slope _ f ≠ 0) hsl).1
    have hG := (eval_regPoly_ne_zero_iff hQ _).mpr hreg
    intro h0
    have := congrArg (MvPolynomial.eval fun _ : Fin 11 ↦ x) h0
    rw [twoPowerDomainPoly, map_mul, map_zero, map_prod] at this
    refine mul_ne_zero hG (prod_ne_zero_iff.mpr fun k _ ↦ ?_) this
    simpa using mul_ne_zero hA hB
  · rw [twoPowerDomainPoly, map_mul] at hz
    have hG := left_ne_zero_of_mul hz
    have hP := right_ne_zero_of_mul hz
    rw [map_prod, prod_ne_zero_iff] at hP
    have hz' : ∀ k, u * z k + u' ≠ 0 ∧ w * z k + w' ≠ 0 := fun k ↦ by
      have := hP k (mem_univ _)
      simp only [map_mul, map_add, eval_C, eval_X] at this
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
    have hreg := (eval_regPoly_ne_zero_iff hQ z).mp hG
    refine ⟨hreg, twoPower_agree ha hb hdet ?_⟩
    obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hreg
    simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, initialOfCoords] at l1 l2 l3 l4
    have r1 := twoPowerReg_face (hz' 0) (hz' 1) (hz' 2) (hz' 3) (hz' 5) (hz' 6) (hz' 8) l1
    have r2 := twoPowerReg_face (hz' 0) (hz' 1) (hz' 2) (hz' 4) (hz' 5) (hz' 7) (hz' 9) l2
    have r3 := twoPowerReg_face (hz' 0) (hz' 1) (hz' 3) (hz' 4) (hz' 6) (hz' 7) (hz' 10) l3
    have r4 := twoPowerReg_face (hz' 0) (hz' 2) (hz' 3) (hz' 4) (hz' 8) (hz' 9) (hz' 10) l4
    have s1 := And.intro (twoPower_solve_num hb hdet r1) (twoPower_solve_den ha hdet r1)
    have s2 := And.intro (twoPower_solve_num hb hdet r2) (twoPower_solve_den ha hdet r2)
    have s3 := And.intro (twoPower_solve_num hb hdet r3) (twoPower_solve_den ha hdet r3)
    have s4 := And.intro (twoPower_solve_num hb hdet r4) (twoPower_solve_den ha hdet r4)
    simp only [Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      initialOfCoords] at u1 u2 u3 u4 ⊢
    exact ⟨r1, r2, r3, r4,
      twoPowerReg_face (hz' 1) (hz' 5) (hz' 6) (hz' 7) s1 s2 s3 u1,
      twoPowerReg_face (hz' 2) (hz' 5) (hz' 8) (hz' 9) s1 s2 s4 u2,
      twoPowerReg_face (hz' 3) (hz' 6) (hz' 8) (hz' 10) s1 s3 s4 u3,
      twoPowerReg_face (hz' 4) (hz' 7) (hz' 9) (hz' 10) s2 s3 s4 u4⟩

end TwoPowerGeneric

/-! ### Normal forms -/

section NormalForms

variable {A : Type*} [CommRing A]

/-- **Two-power coefficient vector** `a u^k u'^(8-k) + b w^k w'^(8-k)` (the coefficient
hypothesis of `equation_twoPower`). Project-local normal form for Conjecture S8. -/
def twoPowerVec (a b u u' w w' : A) : Fin 9 → A :=
  fun k ↦ a * u ^ (k : ℕ) * u' ^ (8 - (k : ℕ)) + b * w ^ (k : ℕ) * w' ^ (8 - (k : ℕ))

/-- **Tangent coefficient vector**
`κ (k w u^(k-1) u'^(8-k) + (8-k) w' u^k u'^(7-k))` (natural subtraction in the exponents,
`k` and `8 - k` cast from `ℕ`): the `ε`-derivative of `κ (u + ε w)^k (u' + ε w')^(8-k)`.
Project-local normal form for Conjecture S8; shared literally with `SymmetricOcticTangent`. -/
def tangentCoeff (κ u u' w w' : A) : Fin 9 → A :=
  fun k ↦ κ * (((k : ℕ) : A) * w * u ^ ((k : ℕ) - 1) * u' ^ (8 - (k : ℕ)) +
    ((8 - (k : ℕ) : ℕ) : A) * w' * u ^ (k : ℕ) * u' ^ (7 - (k : ℕ)))

/-- **Translation of a two-power vector**: `(u, u') ↦ (u, u' + r u)`, `(w, w') ↦ (w, w' + r w)`. -/
theorem transl_twoPowerVec (r a b u u' w w' : A) :
    transl r (twoPowerVec a b u u' w w') = twoPowerVec a b u (u' + r * u) w (w' + r * w) := by
  ext k
  fin_cases k <;> simp [transl, twoPowerVec, sum_range_succ, extend] <;> norm_num [Nat.choose] <;>
    ring

/-- **Shear of a two-power vector**: `(u, u') ↦ (u + c u', u')`, `(w, w') ↦ (w + c w', w')`. -/
theorem shear_twoPowerVec (c a b u u' w w' : A) :
    shear c (twoPowerVec a b u u' w w') = twoPowerVec a b (u + c * u') u' (w + c * w') w' := by
  ext k
  fin_cases k <;> simp [shear, twoPowerVec, sum_range_succ, extend] <;> norm_num [Nat.choose] <;>
    ring

/-- **Translation of a tangent vector**: `(u, u') ↦ (u, u' + r u)`, `(w, w') ↦ (w, w' + r w)`. -/
theorem transl_tangentCoeff (r κ u u' w w' : A) :
    transl r (tangentCoeff κ u u' w w') = tangentCoeff κ u (u' + r * u) w (w' + r * w) := by
  ext k
  fin_cases k <;> simp [transl, tangentCoeff, sum_range_succ, extend] <;> norm_num [Nat.choose] <;>
    ring

/-- **Shear of a tangent vector**: `(u, u') ↦ (u + c u', u')`, `(w, w') ↦ (w + c w', w')`. -/
theorem shear_tangentCoeff (c κ u u' w w' : A) :
    shear c (tangentCoeff κ u u' w w') = tangentCoeff κ (u + c * u') u' (w + c * w') w' := by
  ext k
  fin_cases k <;> simp [shear, tangentCoeff, sum_range_succ, extend] <;> norm_num [Nat.choose] <;>
    ring

/-- Scalars on a two-power vector. -/
theorem smul_twoPowerVec (s a b u u' w w' : A) :
    (fun k ↦ s * twoPowerVec a b u u' w w' k) = twoPowerVec (s * a) (s * b) u u' w w' := by
  ext k; simp only [twoPowerVec]; ring

/-- Scalars on a tangent vector. -/
theorem smul_tangentCoeff (s κ u u' w w' : A) :
    (fun k ↦ s * tangentCoeff κ u u' w w' k) = tangentCoeff (s * κ) u u' w w' := by
  ext k; simp only [tangentCoeff]; ring

end NormalForms

section TwoPowerForm

variable {K : Type*} [Field K]

/-- **Two-power normal form**: `α = twoPowerVec a b u u' w w'` with `a, b ≠ 0` and
`u w' − u' w ≠ 0`. -/
def TwoPowerForm (α : Fin 9 → K) : Prop :=
  ∃ a b u u' w w' : K, a ≠ 0 ∧ b ≠ 0 ∧ u * w' - u' * w ≠ 0 ∧ α = twoPowerVec a b u u' w w'

/-- **Tangent normal form**: `α = tangentCoeff κ u u' w w'` with `κ ≠ 0` and
`u w' − u' w ≠ 0`. -/
def TangentForm (α : Fin 9 → K) : Prop :=
  ∃ κ u u' w w' : K, κ ≠ 0 ∧ u * w' - u' * w ≠ 0 ∧ α = tangentCoeff κ u u' w w'

/-- `TwoPowerForm` is stable under translation. -/
theorem twoPowerForm_transl {α : Fin 9 → K} (r : K) (h : TwoPowerForm α) :
    TwoPowerForm (transl r α) := by
  obtain ⟨a, b, u, u', w, w', ha, hb, hdet, rfl⟩ := h
  exact ⟨a, b, u, u' + r * u, w, w' + r * w, ha, hb, by convert hdet using 1; ring,
    transl_twoPowerVec r a b u u' w w'⟩

/-- `TwoPowerForm` is stable under shear. -/
theorem twoPowerForm_shear {α : Fin 9 → K} (c : K) (h : TwoPowerForm α) :
    TwoPowerForm (shear c α) := by
  obtain ⟨a, b, u, u', w, w', ha, hb, hdet, rfl⟩ := h
  exact ⟨a, b, u + c * u', u', w + c * w', w', ha, hb, by convert hdet using 1; ring,
    shear_twoPowerVec c a b u u' w w'⟩

/-- `TwoPowerForm` is stable under a nonzero scalar. -/
theorem twoPowerForm_smul {α : Fin 9 → K} {s : K} (hs : s ≠ 0) (h : TwoPowerForm α) :
    TwoPowerForm (fun k ↦ s * α k) := by
  obtain ⟨a, b, u, u', w, w', ha, hb, hdet, rfl⟩ := h
  exact ⟨s * a, s * b, u, u', w, w', mul_ne_zero hs ha, mul_ne_zero hs hb, hdet,
    smul_twoPowerVec s a b u u' w w'⟩

/-- `TangentForm` is stable under translation. -/
theorem tangentForm_transl {α : Fin 9 → K} (r : K) (h : TangentForm α) :
    TangentForm (transl r α) := by
  obtain ⟨κ, u, u', w, w', hκ, hdet, rfl⟩ := h
  exact ⟨κ, u, u' + r * u, w, w' + r * w, hκ, by convert hdet using 1; ring,
    transl_tangentCoeff r κ u u' w w'⟩

/-- `TangentForm` is stable under shear. -/
theorem tangentForm_shear {α : Fin 9 → K} (c : K) (h : TangentForm α) :
    TangentForm (shear c α) := by
  obtain ⟨κ, u, u', w, w', hκ, hdet, rfl⟩ := h
  exact ⟨κ, u + c * u', u', w + c * w', w', hκ, by convert hdet using 1; ring,
    shear_tangentCoeff c κ u u' w w'⟩

/-- `TangentForm` is stable under a nonzero scalar. -/
theorem tangentForm_smul {α : Fin 9 → K} {s : K} (hs : s ≠ 0) (h : TangentForm α) :
    TangentForm (fun k ↦ s * α k) := by
  obtain ⟨κ, u, u', w, w', hκ, hdet, rfl⟩ := h
  exact ⟨s * κ, u, u', w, w', mul_ne_zero hs hκ, hdet, smul_tangentCoeff s κ u u' w w'⟩

/-- **Two-power normal forms agree generically**: over an algebraically closed field of
characteristic `0`, `TwoPowerForm α` implies `GenericAgree (equation α)`. Scope: the
two-power branch of S8 sufficiency only. -/
theorem genericAgree_of_twoPowerForm [IsAlgClosed K] [CharZero K] {α : Fin 9 → K}
    (h : TwoPowerForm α) : GenericAgree (equation α) := by
  obtain ⟨a, b, u, u', w, w', ha, hb, hdet, rfl⟩ := h
  rw [equation_twoPower (α := twoPowerVec a b u u' w w') (fun k ↦ rfl)]
  obtain ⟨p₀, hp₀⟩ := IsAlgClosed.exists_pow_nat_eq (-b / a) (n := 8) (by norm_num)
  have hne : ∃ p : K, p ^ 8 = -b / a ∧ u - w * p ≠ 0 := by
    by_cases h0 : u - w * p₀ = 0
    · refine ⟨-p₀, by rw [neg_pow, hp₀]; norm_num, fun h1 ↦ ?_⟩
      have hu : u = 0 := by
        have : (2 : K) * u = 0 := by linear_combination h0 + h1
        simpa using this
      have hp : p₀ ≠ 0 := by
        rintro rfl
        rw [zero_pow (by norm_num)] at hp₀
        exact div_ne_zero (neg_ne_zero.mpr hb) ha hp₀.symm
      have hw : w = 0 := by
        rw [hu] at h0
        have : w * p₀ = 0 := by linear_combination -h0
        exact (mul_eq_zero.mp this).resolve_right hp
      exact hdet (by rw [hu, hw]; ring)
    · exact ⟨p₀, hp₀, h0⟩
  obtain ⟨p, hp, hD⟩ := hne
  refine twoPower_genericAgree ha hb hdet (x := (w' * p - u') / (u - w * p)) ?_
  have e1 : u * ((w' * p - u') / (u - w * p)) + u' = (u * w' - u' * w) * p / (u - w * p) := by
    rw [eq_div_iff hD, add_mul, mul_assoc, div_mul_cancel₀ _ hD]; ring
  have e2 : w * ((w' * p - u') / (u - w * p)) + w' = (u * w' - u' * w) / (u - w * p) := by
    rw [eq_div_iff hD, add_mul, mul_assoc, div_mul_cancel₀ _ hD]; ring
  rw [e1, e2, div_pow, div_pow, mul_pow, hp]
  field_simp
  ring

end TwoPowerForm

/-! ### The Sylvester normal form -/

section Sylvester

variable {K : Type*} [Field K]

/-- **Minors of a rank-`≤ 2` catalecticant**: every `3 × 3` minor on rows `0, 1, 2` vanishes. -/
theorem catalecticant_minor_eq_zero {α : Fin 9 → K} (h : (catalecticant α).rank ≤ 2)
    (c : Fin 3 → Fin 7) : ((catalecticant α).submatrix id c).det = 0 := by
  by_contra hne
  have hu : IsUnit ((catalecticant α).submatrix id c) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
  have h3 := Matrix.rank_of_isUnit _ hu
  have := Matrix.rank_submatrix_le (catalecticant α) id c
  rw [h3, Fintype.card_fin] at this
  omega

/-- **No order `2`–`6` under rank `≤ 2`**: if `rank Cat(α) ≤ 2`, `2 ≤ m ≤ 6` and `α_k = 0`
for `k < m`, then `α_m = 0` (the minor on columns `m-2, m-1, m` is `-α_m³`). -/
theorem not_order_of_rank_le_two {α : Fin 9 → K} (h : (catalecticant α).rank ≤ 2) (m : Fin 9)
    (hm : 2 ≤ (m : ℕ) ∧ (m : ℕ) ≤ 6) (hz : ∀ k : Fin 9, (k : ℕ) < m → α k = 0) : α m = 0 := by
  obtain ⟨h1, h2⟩ := hm
  have z0 : α 0 = 0 := hz 0 (by simp; omega)
  have z1 : α 1 = 0 := hz 1 (by simp; omega)
  fin_cases m <;> simp at h1 h2 ⊢
  · have := catalecticant_minor_eq_zero h ![0, 1, 2]
    simpa [Matrix.det_fin_three, catalecticant, z0, z1] using this
  · have z2 : α 2 = 0 := hz 2 (by simp)
    have := catalecticant_minor_eq_zero h ![1, 2, 3]
    simpa [Matrix.det_fin_three, catalecticant, z0, z1, z2] using this
  · have z2 : α 2 = 0 := hz 2 (by simp)
    have z3 : α 3 = 0 := hz 3 (by simp)
    have := catalecticant_minor_eq_zero h ![2, 3, 4]
    simpa [Matrix.det_fin_three, catalecticant, z0, z1, z2, z3] using this
  · have z2 : α 2 = 0 := hz 2 (by simp)
    have z3 : α 3 = 0 := hz 3 (by simp)
    have z4 : α 4 = 0 := hz 4 (by simp)
    have := catalecticant_minor_eq_zero h ![3, 4, 5]
    simpa [Matrix.det_fin_three, catalecticant, z0, z1, z2, z3, z4] using this
  · have z2 : α 2 = 0 := hz 2 (by simp)
    have z3 : α 3 = 0 := hz 3 (by simp)
    have z4 : α 4 = 0 := hz 4 (by simp)
    have z5 : α 5 = 0 := hz 5 (by simp)
    have := catalecticant_minor_eq_zero h ![4, 5, 6]
    simpa [Matrix.det_fin_three, catalecticant, z0, z1, z2, z3, z4, z5] using this

/-- **Normalized rank-`≤ 2` vectors**: if `rank Cat(α) ≤ 2`, `α₀ = α₂ = 0` and `α₁ = 1`, then
`α₄ = 0`, `α₅ = α₃²`, `α₆ = 0`, `α₇ = α₃³`, `α₈ = 0` (converse of
`catalecticant_rank_le_two_of_normalized`). -/
theorem eq_normalized_of_rank_le_two {α : Fin 9 → K} (h : (catalecticant α).rank ≤ 2)
    (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0) :
    α 4 = 0 ∧ α 5 = α 3 ^ 2 ∧ α 6 = 0 ∧ α 7 = α 3 ^ 3 ∧ α 8 = 0 := by
  have hm : ∀ j : Fin 7, ((catalecticant α).submatrix id ![0, 1, j]).det = 0 :=
    fun j ↦ catalecticant_minor_eq_zero h _
  have e2 := hm 2
  have e3 := hm 3
  have e4 := hm 4
  have e5 := hm 5
  have e6 := hm 6
  simp [Matrix.det_fin_three, catalecticant, h0, h1, h2] at e2 e3 e4 e5 e6
  exact ⟨e2, by linear_combination -e3, by linear_combination -e4 + α 3 * e2,
    by linear_combination -e5 - α 3 * e3, by linear_combination -e6 + α 3 * (-e4 + α 3 * e2)⟩

/-- **Sylvester normal form**: over an algebraically closed field of characteristic `0`, if
`rank Cat(α) ≤ 2` and `α` is not a pure power, then `α` is in two-power or tangent normal
form. Scope: the normal-form half of S8 sufficiency; generic agreement of the tangent branch,
the S8 iff and BHCC are not addressed here. -/
theorem twoPowerForm_or_tangentForm [IsAlgClosed K] [CharZero K] {α : Fin 9 → K}
    (hr : (catalecticant α).rank ≤ 2) (hpp : ¬ PurePower α) :
    TwoPowerForm α ∨ TangentForm α := by
  have hk : ∃ k : Fin 9, 1 ≤ (k : ℕ) ∧ α k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hpp
    refine ⟨α 0, 0, 1, fun k ↦ ?_⟩
    by_cases hk0 : (k : ℕ) = 0
    · have : k = 0 := Fin.ext hk0
      subst this; simp
    · rw [hcon k (by omega), zero_pow hk0]; ring
  obtain ⟨k, hk1, hαk⟩ := hk
  have hdeg : (diagPoly α).degree ≠ 0 := by
    intro hd
    have hnd : (diagPoly α).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (p := diagPoly α) (n := k) (by omega)
    rw [diagPoly_coeff] at hc
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') hαk hc
  obtain ⟨r, hr0⟩ := IsAlgClosed.exists_root _ hdeg
  set α' := transl r α with hα'
  have h0' : α' 0 = 0 := by rw [hα', transl_zero]; exact hr0
  have hr' : (catalecticant α').rank ≤ 2 := by rw [hα', rank_catalecticant_transl]; exact hr
  have hback : α = transl (-r) α' := (transl_neg_transl r α).symm
  -- reduce both forms to `α'`
  suffices hs : TwoPowerForm α' ∨ TangentForm α' by
    rw [hback]
    exact hs.imp (twoPowerForm_transl _) (tangentForm_transl _)
  by_cases hlow : ∀ k : Fin 9, (k : ℕ) < 8 → α' k = 0
  · exfalso
    apply hpp
    refine ⟨α' 8, 1, -r, fun k ↦ ?_⟩
    have hv : α' = twoPowerVec (α' 8) 0 1 0 0 0 := by
      ext j
      fin_cases j <;> simp [twoPowerVec] <;> exact hlow _ (by simp)
    rw [hback, hv, transl_twoPowerVec]
    simp [twoPowerVec]
  push Not at hlow
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < 8, α' ⟨m, by omega⟩ ≠ 0 := by
    obtain ⟨k, hk, hne⟩ := hlow
    exact ⟨k, hk, hne⟩
  obtain ⟨hm8, hmne⟩ := Nat.find_spec hex
  have hbelow : ∀ k : Fin 9, (k : ℕ) < Nat.find hex → α' k = 0 := by
    intro k hk
    by_contra hne
    exact Nat.find_min hex hk ⟨by omega, hne⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have e : (⟨Nat.find hex, by omega⟩ : Fin 9) = 0 := Fin.ext h0
    rw [e] at hmne
    exact hmne h0'
  have hm26 : ¬ (2 ≤ Nat.find hex ∧ Nat.find hex ≤ 6) := fun hm ↦
    hmne (not_order_of_rank_le_two hr' ⟨Nat.find hex, by omega⟩ hm hbelow)
  by_cases hm1 : Nat.find hex = 1
  · -- order one: shear and normalize
    have hu : α' 1 ≠ 0 := by
      have := hmne
      rwa [show (⟨Nat.find hex, by omega⟩ : Fin 9) = 1 from Fin.ext hm1] at this
    set u := α' 1 with hu_def
    set cc := -α' 2 / (2 * u) with hcc
    set α'' := shear cc α' with hα''
    obtain ⟨s0, s1, s2⟩ := shear_low cc α'
    rw [← hα''] at s0 s1 s2
    have e0 : α'' 0 = 0 := by rw [s0, h0']
    have e1 : α'' 1 = u := by rw [s1, h0', mul_zero, add_zero]
    have e2 : α'' 2 = 0 := by
      rw [s2, h0', mul_zero, add_zero, hcc]
      field_simp
      ring
    have hback' : α' = shear (-cc) α'' := (shear_neg_shear cc α').symm
    set β : Fin 9 → K := fun k ↦ u⁻¹ * α'' k with hβ
    have hβu : α'' = fun k ↦ u * β k := by
      ext k
      simp only [hβ, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    suffices hs : TwoPowerForm β ∨ TangentForm β by
      rw [hback', hβu]
      exact hs.imp (fun h ↦ twoPowerForm_shear _ (twoPowerForm_smul hu h))
        (fun h ↦ tangentForm_shear _ (tangentForm_smul hu h))
    have b0 : β 0 = 0 := by simp [hβ, e0]
    have b1 : β 1 = 1 := by simp [hβ, e1, hu]
    have b2 : β 2 = 0 := by simp [hβ, e2]
    have hrβ : (catalecticant β).rank ≤ 2 := by
      rw [hβ, rank_catalecticant_smul (inv_ne_zero hu), hα'', rank_catalecticant_shear]
      exact hr'
    obtain ⟨b4, b5, b6, b7, b8⟩ := eq_normalized_of_rank_le_two hrβ b0 b1 b2
    by_cases ht : β 3 = 0
    · right
      refine ⟨1, 0, 1, 1, 0, one_ne_zero, by norm_num, ?_⟩
      ext j
      fin_cases j <;> simp [tangentCoeff, b0, b1, b2, b4, b5, b6, b7, b8, ht]
    · left
      obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (β 3) (n := 2) (by norm_num)
      have hσ0 : σ ≠ 0 := by rintro rfl; exact ht (by rw [← hσ]; ring)
      refine ⟨1 / (2 * σ), -1 / (2 * σ), σ, 1, -σ, 1, by simp [hσ0], by simp [hσ0],
        by intro h; apply hσ0; linear_combination h / 2, ?_⟩
      ext j
      fin_cases j <;> simp [twoPowerVec, b0, b1, b2, b4, b5, b6, b7, b8] <;> field_simp <;>
        (try rw [← hσ]) <;> ring
  · -- order seven: tangent at infinity
    have hm7 : Nat.find hex = 7 := by omega
    right
    have z : ∀ k : Fin 9, (k : ℕ) < 7 → α' k = 0 := fun k hk ↦ hbelow k (by omega)
    have h7 : α' 7 ≠ 0 := by
      have := hmne
      rwa [show (⟨Nat.find hex, by omega⟩ : Fin 9) = 7 from Fin.ext hm7] at this
    refine ⟨1, 1, 0, α' 8 / 8, α' 7, one_ne_zero, by simpa using h7, ?_⟩
    ext j
    fin_cases j <;> simp [tangentCoeff] <;> first | exact z _ (by simp) | field_simp

end Sylvester

end IntegrableSystems.CubeType.SymmetricOctic
