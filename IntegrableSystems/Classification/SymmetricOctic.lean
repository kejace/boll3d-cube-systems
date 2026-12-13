module

public import IntegrableSystems.Classification.PlusClass
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The fully symmetric multi-affine octic: exact probes toward Conjecture S8

For `α : Fin 9 → K` the symmetric octic is `Q_α(f) = ∑_{S ⊆ Fin 8} α_{|S|} ∏_{i ∈ S} f i`.

* `equation_multiAffine`, `equation_add`, `equation_smul`: basic structure.
* `equation_of_purePower`, `purePower_no_regular`: if `α_k = c u^k w^(8-k)` then `Q_α` factors
  and no initial datum is eight-slope regular (any field).
* `equation_twoPower`, `twoPowerForm_agree`: `α_k = a u^k u'^(8-k) + b w^k w'^(8-k)` gives
  `twoPower`, hence agreement on the explicit `twoPowerReg` domain (`a b ≠ 0`, `uw' − u'w ≠ 0`).
* `elementary_probe`, `elementary_probe_tops`: for `e₂, …, e₆` over `ℚ`, `puncturedOneData`
  is eight-slope regular and `top₁ ≠ top₂` (kernel evaluation).
* Star probe in the gauge `α₀ = α₂ = 0`, `α₁ = 1`: `star_tops`, `star_agree_imp`
  (agreement at a nondegenerate star point `t` gives `H_α(t) = 0`), `starH_coeff` (the
  coefficients of `T⁰ … T⁸`), `normalized_of_starH_eq_zero` (`H_α = 0` forces
  `α₄ = α₆ = α₈ = 0`, `α₅ = α₃²`, `α₇ = α₃³`; characteristic `0`), `starH_reference`.

Scope: ingredients only. Not Conjecture S8, not necessity for general α (the
generic-agreement → star bridge, gauge normalization, multiplicities 2–7 are open), not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.SymmetricOctic

open Function Finset

variable {K : Type*} [Field K]

/-! ## The equation -/

/-- The subset size as an index into the coefficient vector. -/
def cardIdx (S : Finset (Fin 8)) : Fin 9 :=
  ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩

/-- The fully symmetric multi-affine octic `∑_S α_{|S|} ∏_{i∈S} f i`. -/
def equation (α : Fin 9 → K) (f : Fin 8 → K) : K :=
  ∑ S : Finset (Fin 8), α (cardIdx S) * ∏ i ∈ S, f i

/-- `Q_α` is affine in coordinate `i`, with explicit coefficients. -/
private theorem equation_update (α : Fin 9 → K) (f : Fin 8 → K) (i : Fin 8) (y : K) :
    equation α (update f i y) =
      (∑ S : Finset (Fin 8), if i ∈ S then 0 else α (cardIdx S) * ∏ j ∈ S, f j) +
        y * ∑ S : Finset (Fin 8), if i ∈ S then α (cardIdx S) * ∏ j ∈ S \ {i}, f j else 0 := by
  rw [equation, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h : i ∈ S
  · simp only [h, ite_true, prod_update_of_mem h]; ring
  · simp only [h, ite_false, prod_update_of_notMem h]; ring

/-- **Multi-affinity** of the symmetric octic. -/
theorem equation_multiAffine (α : Fin 9 → K) : MultiAffine (equation α) := by
  intro f i y
  rw [equation_update, equation_update, equation_update]
  ring

/-- **Linearity in the coefficients** (sum). -/
theorem equation_add (α α' : Fin 9 → K) (f : Fin 8 → K) :
    equation (α + α') f = equation α f + equation α' f := by
  simp only [equation, Pi.add_apply, add_mul, sum_add_distrib]

/-- **Linearity in the coefficients** (scalar). -/
theorem equation_smul (c : K) (α : Fin 9 → K) (f : Fin 8 → K) :
    equation (c • α) f = c * equation α f := by
  simp only [equation, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-! ## The excluded class: pure powers -/

/-- `α` is a pure eighth power: `α_k = c u^k w^(8-k)`. -/
def PurePower (α : Fin 9 → K) : Prop :=
  ∃ c u w : K, ∀ k : Fin 9, α k = c * u ^ (k : ℕ) * w ^ (8 - (k : ℕ))

/-- **Pure powers factor**: `Q_α(f) = c ∏ (u fᵢ + w)`. -/
theorem equation_of_purePower {α : Fin 9 → K} {c u w : K}
    (h : ∀ k : Fin 9, α k = c * u ^ (k : ℕ) * w ^ (8 - (k : ℕ))) (f : Fin 8 → K) :
    equation α f = c * ∏ i, (u * f i + w) := by
  rw [prod_add, powerset_univ, equation, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [h, prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (subset_univ S),
    card_univ, Fintype.card_fin]
  simp only [cardIdx]
  ring

private theorem purePower_slope {c u w : K} (a b d e g m n : K) :
    slope (fun f : Fin 8 → K ↦ c * ∏ i, (u * f i + w)) (face a b d e g m n) =
      c * u * ((u * a + w) * (u * b + w) * (u * d + w) * (u * e + w) * (u * g + w) *
        (u * m + w) * (u * n + w)) := by
  simp [slope, Fin.prod_univ_eight, face, update]
  ring

private theorem purePower_zero {c u w : K} (a b d e g m n : K) :
    (fun f : Fin 8 → K ↦ c * ∏ i, (u * f i + w)) (update (face a b d e g m n) 7 0) =
      c * w * ((u * a + w) * (u * b + w) * (u * d + w) * (u * e + w) * (u * g + w) *
        (u * m + w) * (u * n + w)) := by
  simp [Fin.prod_univ_eight, face, update]
  ring

/-- **Pure powers have an empty eight-slope regular domain** (any field). -/
theorem purePower_no_regular {α : Fin 9 → K} (hα : PurePower α) (v : Initial K) :
    ¬ v.EightSlopeRegular (equation α) := by
  obtain ⟨c, u, w, h⟩ := hα
  have hQ : equation α = fun f ↦ c * ∏ i, (u * f i + w) :=
    funext (equation_of_purePower h)
  rintro ⟨l1, -, -, -, u1, -, -, -⟩
  rw [hQ] at l1 u1
  simp only [Initial.faceLower₁₂₃] at l1
  simp only [Initial.faceUpper₁] at u1
  rw [purePower_slope] at l1 u1
  have hx : u * v.x₁₂₃ (equation α) + w = 0 := by
    have hu : u ≠ 0 := fun hu ↦ l1 (by simp [hu])
    rw [Initial.x₁₂₃, solve, hQ, Initial.faceLower₁₂₃, purePower_slope, purePower_zero]
    generalize (u * v.x + w) * (u * v.x₁ + w) * (u * v.x₂ + w) * (u * v.x₃ + w) *
      (u * v.x₁₂ + w) * (u * v.x₁₃ + w) * (u * v.x₂₃ + w) = P at l1 ⊢
    have hcP : c * P ≠ 0 := fun h0 ↦ l1 (by rw [mul_right_comm, h0, zero_mul])
    have e : -(c * w * P) / (c * u * P) = -w / u := by
      rw [div_eq_div_iff (by rw [mul_right_comm]; exact mul_ne_zero hcP hu) hu]; ring
    rw [e, mul_div_assoc', mul_div_cancel_left₀ _ hu]
    ring
  exact u1 (by rw [hQ] at hx; rw [hx]; ring)

/-! ## Sums of two powers -/

/-- **Two-power normal form**: `Q_α = twoPower a b u u' w w'`. -/
theorem equation_twoPower {α : Fin 9 → K} {a b u u' w w' : K}
    (h : ∀ k : Fin 9, α k = a * u ^ (k : ℕ) * u' ^ (8 - (k : ℕ)) +
      b * w ^ (k : ℕ) * w' ^ (8 - (k : ℕ))) :
    equation α = twoPower a b u u' w w' := by
  funext f
  have hα : α = (fun k : Fin 9 ↦ a * u ^ (k : ℕ) * u' ^ (8 - (k : ℕ))) +
      fun k : Fin 9 ↦ b * w ^ (k : ℕ) * w' ^ (8 - (k : ℕ)) := funext h
  rw [hα, equation_add, equation_of_purePower (fun _ ↦ rfl),
    equation_of_purePower (fun _ ↦ rfl), twoPower]

/-- **Agreement in the generic rank-two branch** on the explicit `twoPowerReg` domain. -/
theorem twoPowerForm_agree {α : Fin 9 → K} {a b u u' w w' : K}
    (h : ∀ k : Fin 9, α k = a * u ^ (k : ℕ) * u' ^ (8 - (k : ℕ)) +
      b * w ^ (k : ℕ) * w' ^ (8 - (k : ℕ)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hdet : u * w' - u' * w ≠ 0) {v : Initial K}
    (hR : v.FacesSat (twoPower a b u u' w w') (twoPowerReg a b u u' w w')) :
    v.Agree (equation α) := by
  rw [equation_twoPower h]
  exact twoPower_agree ha hb hdet hR

/-! ## Elementary symmetric equations `e₂, …, e₆` fail at one regular datum -/

/-- The coefficient vector of the elementary symmetric function `e_m`. -/
def elem (m : Fin 9) : Fin 9 → K := fun k ↦ if k = m then 1 else 0

/-- The datum with `x₁ = 0` and the other ten initial values equal to `1`. -/
def puncturedOneData : Initial ℚ := ⟨1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

/-- **Elementary probes.** For `m ∈ {2, …, 6}`, over `ℚ`, `puncturedOneData` is eight-slope
regular for `e_m`, has `top₁ ≠ top₂`, and does not satisfy `Agree`. Kernel evaluation. -/
theorem elementary_probe (m : Fin 9) (hm : 2 ≤ (m : ℕ) ∧ (m : ℕ) ≤ 6) :
    puncturedOneData.EightSlopeRegular (equation (elem m)) ∧
      puncturedOneData.top₁ (equation (elem m)) ≠ puncturedOneData.top₂ (equation (elem m)) ∧
      ¬ puncturedOneData.Agree (equation (elem m)) := by
  obtain ⟨h1, h2⟩ := hm
  fin_cases m <;> simp at h1 h2 <;>
    simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.Agree] <;> decide +kernel

/-- The explicit tops of the elementary probes (the chapter's table). Kernel evaluation. -/
theorem elementary_probe_tops :
    (puncturedOneData.top₁ (equation (elem 2)) = -1 / 6 ∧
      puncturedOneData.top₂ (equation (elem 2)) = -19 / 16) ∧
    (puncturedOneData.top₁ (equation (elem 3)) = 71 / 99 ∧
      puncturedOneData.top₂ (equation (elem 3)) = -1 / 69) ∧
    (puncturedOneData.top₁ (equation (elem 4)) = 99 / 71 ∧
      puncturedOneData.top₂ (equation (elem 4)) = 18 / 53) ∧
    (puncturedOneData.top₁ (equation (elem 5)) = -6 ∧
      puncturedOneData.top₂ (equation (elem 5)) = 73 / 143) ∧
    (puncturedOneData.top₁ (equation (elem 6)) = 1 / 15 ∧
      puncturedOneData.top₂ (equation (elem 6)) = 11 / 18) := by
  decide +kernel

/-! ## The star probe in the normalized gauge -/

open Polynomial

/-- The star datum `(0, t, 0, 0, 0, t, t, t, 0, 0, 0)`. -/
def starData (t : K) : Initial K := ⟨0, t, 0, 0, 0, t, t, t, 0, 0, 0⟩

/-- `N = 3T + β T³` with `β = α₃`. -/
noncomputable def starN (α : Fin 9 → K) : K[X] := 3 * X + C (α 3) * X ^ 3

/-- `D = 1 + 3β T² + γ T³` with `β = α₃`, `γ = α₄`. -/
noncomputable def starD (α : Fin 9 → K) : K[X] := 1 + 3 * C (α 3) * X ^ 2 + C (α 4) * X ^ 3

/-- `M = T D² − 2 N D + β T N²`. -/
noncomputable def starM (α : Fin 9 → K) : K[X] :=
  X * starD α ^ 2 - 2 * starN α * starD α + C (α 3) * X * starN α ^ 2

/-- `L = D² + β (N² − 2 T N D) + γ T N²`. -/
noncomputable def starL (α : Fin 9 → K) : K[X] :=
  starD α ^ 2 + C (α 3) * (starN α ^ 2 - 2 * X * starN α * starD α) +
    C (α 4) * X * starN α ^ 2

/-- `E_k = ∑_{j ≤ 3, j ≤ k} C(3,j) C(4,k−j) T^{k−j} (−N)^j D^{3−j}`. -/
noncomputable def starE (α : Fin 9 → K) (k : ℕ) : K[X] :=
  ∑ j ∈ range 4, if j ≤ k then
    ((Nat.choose 3 j * Nat.choose 4 (k - j) : ℕ) : K[X]) * X ^ (k - j) * (-starN α) ^ j *
      starD α ^ (3 - j) else 0

/-- `H_α = L ∑_k α_k E_k − M ∑_k α_{k+1} E_k`. -/
noncomputable def starH (α : Fin 9 → K) : K[X] :=
  starL α * ∑ k : Fin 8, C (α k.castSucc) * starE α k -
    starM α * ∑ k : Fin 8, C (α k.succ) * starE α k

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The star polynomial is triangular** in the normalized gauge `α₀ = α₂ = 0`, `α₁ = 1`:
its coefficients of `T⁰, …, T³` vanish and those of `T⁴, …, T⁸` are as displayed. -/
theorem starH_coeff (α : Fin 9 → K) (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0) :
    (starH α).coeff 0 = 0 ∧ (starH α).coeff 1 = 0 ∧ (starH α).coeff 2 = 0 ∧
      (starH α).coeff 3 = 0 ∧ (starH α).coeff 4 = 132 * α 4 ∧
      (starH α).coeff 5 = 32 * (α 5 - α 3 ^ 2) ∧
      (starH α).coeff 6 = 948 * α 3 * α 4 - 396 * α 6 ∧
      (starH α).coeff 7 = -608 * α 3 ^ 3 + 444 * α 4 ^ 2 + 1040 * α 3 * α 5 - 432 * α 7 ∧
      (starH α).coeff 8 =
        1200 * α 3 ^ 2 * α 4 - 62 * α 4 * α 5 - 168 * α 3 * α 6 - 135 * α 8 := by
  simp only [starH, starL, starM, starE, starN, starD, Fin.sum_univ_eight, sum_range_succ,
    sum_range_zero]
  norm_num [h0, h1, h2, Nat.choose]
  ring_nf
  simp only [coeff_add, coeff_sub, coeff_neg, ← C_pow, coeff_mul_C, coeff_X_pow,
    coeff_mul_X_pow', coeff_X, coeff_C, coeff_mul_ofNat, coeff_one]
  norm_num
  constructorm* _ ∧ _ <;> ring

/-- **Normalized necessity from the star probe**: in characteristic `0`, with
`α₀ = α₂ = 0`, `α₁ = 1`, the vanishing of `H_α` forces `α₄ = 0`, `α₅ = α₃²`, `α₆ = 0`,
`α₇ = α₃³`, `α₈ = 0`. -/
theorem normalized_of_starH_eq_zero [CharZero K] (α : Fin 9 → K) (h0 : α 0 = 0)
    (h1 : α 1 = 1) (h2 : α 2 = 0) (hH : starH α = 0) :
    α 4 = 0 ∧ α 5 = α 3 ^ 2 ∧ α 6 = 0 ∧ α 7 = α 3 ^ 3 ∧ α 8 = 0 := by
  obtain ⟨-, -, -, -, c4, c5, c6, c7, c8⟩ := starH_coeff α h0 h1 h2
  rw [hH, coeff_zero] at c4 c5 c6 c7 c8
  have e4 : α 4 = 0 := by
    have := c4.symm; simpa using this
  have e5 : α 5 = α 3 ^ 2 := by
    have : α 5 - α 3 ^ 2 = 0 := by
      have := c5.symm; simpa using this
    exact sub_eq_zero.mp this
  have e6 : α 6 = 0 := by
    rw [e4] at c6
    have : (396 : K) * α 6 = 0 := by linear_combination c6
    simpa using this
  have e7 : α 7 = α 3 ^ 3 := by
    rw [e4, e5] at c7
    have : (432 : K) * (α 7 - α 3 ^ 3) = 0 := by linear_combination c7
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have e8 : α 8 = 0 := by
    rw [e4, e6] at c8
    have : (135 : K) * α 8 = 0 := by linear_combination c8
    simpa using this
  exact ⟨e4, e5, e6, e7, e8⟩

/-! ### Evaluation of the octic by recursion on the first coordinate -/

private theorem powerset_map' {α β : Type*} [DecidableEq β] (s : Finset α) (f : α ↪ β) :
    (s.map f).powerset = s.powerset.map (mapEmbedding f).toEmbedding := by
  ext t
  simp only [mem_powerset, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    subset_map_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

/-- `∑_S β_{|S|} ∏_{i∈S} f i`, computed by splitting off the first coordinate. -/
private def esum : (n : ℕ) → (ℕ → K) → (Fin n → K) → K
  | 0, β, _ => β 0
  | n + 1, β, f => esum n β (fun i ↦ f i.succ) + f 0 * esum n (fun k ↦ β (k + 1)) (fun i ↦ f i.succ)

private theorem sum_eq_esum : ∀ (n : ℕ) (β : ℕ → K) (f : Fin n → K),
    ∑ S : Finset (Fin n), β S.card * ∏ i ∈ S, f i = esum n β f
  | 0, β, f => by
    rw [← powerset_univ, univ_eq_empty, powerset_empty, sum_singleton]; simp [esum]
  | n + 1, β, f => by
    rw [← powerset_univ, Fin.univ_succ, cons_eq_insert, sum_powerset_insert (by simp),
      powerset_map', sum_map, sum_map, esum, ← sum_eq_esum n, ← sum_eq_esum n, mul_sum]
    congr 1
    · refine sum_congr rfl fun T _ ↦ ?_
      simp [card_map, prod_map]
    · refine sum_congr rfl fun T _ ↦ ?_
      rw [card_insert_of_notMem (by simp), prod_insert (by simp)]
      simp [card_map, prod_map]; ring

/-- The coefficient vector extended by zero to `ℕ`. -/
private def extend (α : Fin 9 → K) (k : ℕ) : K := if h : k < 9 then α ⟨k, h⟩ else 0

private theorem extend_zero (α : Fin 9 → K) : extend α 0 = α 0 := rfl
private theorem extend_one (α : Fin 9 → K) : extend α 1 = α 1 := rfl
private theorem extend_two (α : Fin 9 → K) : extend α 2 = α 2 := rfl
private theorem extend_three (α : Fin 9 → K) : extend α 3 = α 3 := rfl
private theorem extend_four (α : Fin 9 → K) : extend α 4 = α 4 := rfl
private theorem extend_five (α : Fin 9 → K) : extend α 5 = α 5 := rfl
private theorem extend_six (α : Fin 9 → K) : extend α 6 = α 6 := rfl
private theorem extend_seven (α : Fin 9 → K) : extend α 7 = α 7 := rfl
private theorem extend_eight (α : Fin 9 → K) : extend α 8 = α 8 := rfl

private theorem equation_eq_esum (α : Fin 9 → K) (f : Fin 8 → K) :
    equation α f = esum 8 (extend α) f := by
  rw [← sum_eq_esum, equation]
  refine sum_congr rfl fun S _ ↦ ?_
  have hS : S.card < 9 := Nat.lt_succ_of_le (by simpa using S.card_le_univ)
  congr 1
  simp only [extend, hS, ↓reduceDIte]
  rfl

private theorem equation_face (α : Fin 9 → K) (a b c d e g h y : K) :
    equation α (Function.update (face a b c d e g h) 7 y) =
      esum 8 (extend α) ![a, b, c, d, e, g, h, y] := by
  rw [equation_eq_esum]
  congr 1
  ext i; fin_cases i <;> simp [face, Function.update]

/-! ### The star curve -/

/-- The lower faces of the star datum: `Q = N(t) + y D(t)`. -/
private theorem star_lower (α : Fin 9 → K) (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0)
    (t y : K) :
    equation α (Function.update (face 0 t 0 0 t t 0) 7 y) =
      (starN α).eval t + y * (starD α).eval t := by
  rw [equation_face]
  simp [esum, extend_zero, extend_one, extend_two, extend_three, extend_four, extend_five,
    extend_six, extend_seven, extend_eight, starN, starD, h0, h1, h2]
  ring

private theorem star_zero (α : Fin 9 → K) (h0 : α 0 = 0) (h1 : α 1 = 1) (y : K) :
    equation α (Function.update (face 0 0 0 0 0 0 0) 7 y) = y := by
  rw [equation_face]
  simp [esum, extend_zero, extend_one, extend_two, extend_three, extend_four, extend_five,
    extend_six, extend_seven, extend_eight, h0, h1]

private theorem star_upper₂ (α : Fin 9 → K) (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0)
    (t r y : K) :
    equation α (Function.update (face 0 t 0 0 r r 0) 7 y) =
      (t + 2 * r + α 3 * t * r ^ 2) +
        y * (1 + α 3 * (2 * t * r + r ^ 2) + α 4 * t * r ^ 2) := by
  rw [equation_face]
  simp [esum, extend_zero, extend_one, extend_two, extend_three, extend_four, extend_five,
    extend_six, extend_seven, extend_eight, h0, h1, h2]
  ring

/-- `E_k` evaluated at `t`, with `N(t) = n` and `D(t) = d`. -/
private def starEval (t n d : K) (k : ℕ) : K :=
  ∑ j ∈ range 4, if j ≤ k then
    ((Nat.choose 3 j * Nat.choose 4 (k - j) : ℕ) : K) * t ^ (k - j) * (-n) ^ j * d ^ (3 - j)
    else 0

private theorem starE_eval (α : Fin 9 → K) (k : ℕ) (t : K) :
    (starE α k).eval t = starEval t ((starN α).eval t) ((starD α).eval t) k := by
  simp only [starE, starEval, eval_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- The upper face shifted in direction 1: `D³ Q = ∑ α_k E_k + y ∑ α_{k+1} E_k`. -/
private theorem star_upper₁ (α : Fin 9 → K) (t n d y : K) (hd : d ≠ 0) :
    d ^ 3 * equation α (Function.update (face t t t t (-n / d) (-n / d) (-n / d)) 7 y) =
      ∑ k : Fin 8, α k.castSucc * starEval t n d k +
        y * ∑ k : Fin 8, α k.succ * starEval t n d k := by
  rw [equation_face]
  simp [esum, extend_zero, extend_one, extend_two, extend_three, extend_four, extend_five,
    extend_six, extend_seven, extend_eight, Fin.sum_univ_eight, starEval, sum_range_succ,
    Nat.choose]
  field_simp
  ring

/-- **Tops along the star curve.** With `α₀ = α₂ = 0`, `α₁ = 1`, `D(t) ≠ 0`, `L(t) ≠ 0`
and `∑ α_{k+1} E_k(t) ≠ 0`: the three lower faces through direction 1 give `r = −N/D`, the
face `234` gives `0`, `top₂ = −M/L` and `top₁ = −∑ α_k E_k / ∑ α_{k+1} E_k` at `t`. -/
theorem star_tops (α : Fin 9 → K) (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0) (t : K)
    (hD : (starD α).eval t ≠ 0) (hL : (starL α).eval t ≠ 0)
    (hS : ∑ k : Fin 8, α k.succ * (starE α k).eval t ≠ 0) :
    (starData t).x₁₂₃ (equation α) = -(starN α).eval t / (starD α).eval t ∧
      (starData t).x₁₂₄ (equation α) = -(starN α).eval t / (starD α).eval t ∧
      (starData t).x₁₃₄ (equation α) = -(starN α).eval t / (starD α).eval t ∧
      (starData t).x₂₃₄ (equation α) = 0 ∧
      (starData t).top₂ (equation α) = -(starM α).eval t / (starL α).eval t ∧
      (starData t).top₁ (equation α) =
        -(∑ k : Fin 8, α k.castSucc * (starE α k).eval t) /
          ∑ k : Fin 8, α k.succ * (starE α k).eval t := by
  have hlow : solve (equation α) (face 0 t 0 0 t t 0) =
      -(starN α).eval t / (starD α).eval t := by
    simp only [solve, slope, star_lower α h0 h1 h2]
    congr 1 <;> ring
  have h123 : (starData t).x₁₂₃ (equation α) = -(starN α).eval t / (starD α).eval t := hlow
  have h124 : (starData t).x₁₂₄ (equation α) = -(starN α).eval t / (starD α).eval t := hlow
  have h134 : (starData t).x₁₃₄ (equation α) = -(starN α).eval t / (starD α).eval t := hlow
  have h234 : (starData t).x₂₃₄ (equation α) = 0 := by
    show solve (equation α) (face 0 0 0 0 0 0 0) = 0
    simp [solve, slope, star_zero α h0 h1]
  refine ⟨h123, h124, h134, h234, ?_, ?_⟩
  · simp only [Initial.top₂, Initial.faceUpper₂, h123, h124, h234]
    show solve (equation α) (face 0 t 0 0 _ _ 0) = _
    simp only [solve, slope, star_upper₂ α h0 h1 h2]
    simp only [starL, starM, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_ofNat] at hL ⊢
    generalize (starN α).eval t = n at hL ⊢
    generalize (starD α).eval t = d at hD hL ⊢
    rw [div_eq_div_iff _ hL]
    · field_simp
      ring
    · intro h0'
      apply hL
      have : (1 + α 3 * (2 * t * (-n / d) + (-n / d) ^ 2) + α 4 * t * (-n / d) ^ 2) * d ^ 2 =
          d ^ 2 + α 3 * (n ^ 2 - 2 * t * n * d) + α 4 * t * n ^ 2 := by
        field_simp; ring
      rw [← this]
      linear_combination d ^ 2 * h0'
  · simp only [Initial.top₁, Initial.faceUpper₁, h123, h124, h134]
    show solve (equation α) (face t t t t _ _ _) = _
    simp only [starE_eval] at hS ⊢
    generalize (starN α).eval t = n at hS ⊢
    generalize (starD α).eval t = d at hD hS ⊢
    have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hD
    have e : ∀ y, equation α (Function.update (face t t t t (-n / d) (-n / d) (-n / d)) 7 y) =
        (∑ k : Fin 8, α k.castSucc * starEval t n d k +
          y * ∑ k : Fin 8, α k.succ * starEval t n d k) / d ^ 3 := fun y ↦ by
      rw [← star_upper₁ α t n d y hD, mul_div_cancel_left₀ _ hd3]
    simp only [solve, slope, e]
    rw [div_eq_div_iff _ hS]
    · field_simp
      ring
    · field_simp
      ring_nf
      exact mul_ne_zero hS (pow_ne_zero 3 (inv_ne_zero hD))

/-- **Star agreement forces `H_α(t) = 0`** under the nondegeneracy hypotheses of
`star_tops`. -/
theorem star_agree_imp (α : Fin 9 → K) (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0) (t : K)
    (hD : (starD α).eval t ≠ 0) (hL : (starL α).eval t ≠ 0)
    (hS : ∑ k : Fin 8, α k.succ * (starE α k).eval t ≠ 0)
    (hA : (starData t).Agree (equation α)) : (starH α).eval t = 0 := by
  obtain ⟨-, -, -, -, t2, t1⟩ := star_tops α h0 h1 h2 t hD hL hS
  have h := hA.1
  rw [t1, t2, neg_div, neg_div, neg_inj, div_eq_div_iff hS hL] at h
  simp only [starH, eval_sub, eval_mul, eval_finsetSum, eval_C]
  linear_combination h

/-- **The rank-two reference model has zero star polynomial**: if moreover
`(α₄, …, α₈) = (0, β², 0, β³, 0)` then `H_α = 0`. -/
theorem starH_reference (α : Fin 9 → K) (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0)
    (h4 : α 4 = 0) (h5 : α 5 = α 3 ^ 2) (h6 : α 6 = 0) (h7 : α 7 = α 3 ^ 3) (h8 : α 8 = 0) :
    starH α = 0 := by
  simp only [starH, starL, starM, starE, starN, starD, Fin.sum_univ_eight, sum_range_succ,
    sum_range_zero]
  norm_num [h0, h1, h2, h4, h5, h6, h7, h8, Nat.choose]
  ring

end IntegrableSystems.CubeType.SymmetricOctic
