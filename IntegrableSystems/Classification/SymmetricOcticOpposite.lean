module

public import IntegrableSystems.Classification.SymmetricOcticBridges

/-!
# The opposite slice of the symmetric octic: normalized `β = 0`

For `α : Fin 9 → K` and `β : K` the opposite slice is
`Q_{α,β} = Q_α + β·O`, with `Q_α = equation α` the symmetric octic and
`O(f) = (f₀ - f₇)(f₁ - f₆)(f₂ - f₅)(f₃ - f₄)` the product over the four antipodal pairs.

* `oppositeProduct`, `oppEquation`, `oppEquation_multiAffine`, `oppEquation_zero`.
* Probes `oppProbeOne t = (0; t, 0, 0, 0; 0, …, 0)` and `oppProbeTwo = (0; 1, 2, 0, 0; 0, …, 0)`
  with the exact cross values `crossPoly_oppProbeOne` (every `t`) and `crossPoly_oppProbeTwo`
  (branch `α₃ = 0`), in the gauge `α₀ = α₂ = 0`, `α₁ = 1`.
* `beta_eq_zero_of_cross`: vanishing of `C₁₂` at the four probe points forces `β = 0`,
  `α₄ = 0`, `α₅ = α₃²` (only `2 ≠ 0`, `3 ≠ 0`; no agreement hypothesis).
* `beta_eq_zero_of_genericAgree` (characteristic `0`) and `normalized_of_oppGenericAgree`.

Scope: the normalized gauge `α₀ = α₂ = 0`, `α₁ = 1` only. The gauge reduction for the summand
`β·O`, the root-order strata and the S3.S iff are open; `GenericAgree` is never transported along
a gauge here. Not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.SymmetricOctic

open Function Finset MvPolynomial

variable {K : Type*} [Field K]

/-! ## The opposite slice -/

/-- The product over the four antipodal pairs `(0,7), (1,6), (2,5), (3,4)`. -/
def oppositeProduct (f : Fin 8 → K) : K := (f 0 - f 7) * (f 1 - f 6) * (f 2 - f 5) * (f 3 - f 4)

/-- The opposite slice `Q_{α,β} = Q_α + β·O`. -/
def oppEquation (α : Fin 9 → K) (β : K) (f : Fin 8 → K) : K :=
  equation α f + β * oppositeProduct f

/-- **Multi-affinity** of the opposite slice. -/
theorem oppEquation_multiAffine (α : Fin 9 → K) (β : K) : MultiAffine (oppEquation α β) := by
  intro f i y
  simp only [oppEquation]
  rw [equation_multiAffine α f i y]
  have hO : oppositeProduct (update f i y) = oppositeProduct (update f i 0) +
      y * (oppositeProduct (update f i 1) - oppositeProduct (update f i 0)) := by
    fin_cases i <;> simp [oppositeProduct, update] <;> ring
  rw [hO]
  ring

/-- **`β = 0` is the symmetric octic**. -/
theorem oppEquation_zero (α : Fin 9 → K) : oppEquation α 0 = equation α := by
  funext f
  simp [oppEquation]

/-! ## Recursive evaluation (private copy of the `Bridges` evaluator) -/

section Eval

variable {A : Type*} [CommRing A]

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

end Eval

private theorem equation_eq_hv (α : Fin 9 → K) (f : Fin 8 → K) :
    equation α f = hv 8 (extend α) f 1 := by
  rw [← sum_eq_hv, equation]
  refine sum_congr rfl fun S _ ↦ ?_
  have hS : S.card < 9 := Nat.lt_succ_of_le (by simpa using S.card_le_univ)
  congr 1
  · simp only [extend, hS, ↓reduceDIte]; rfl
  · rw [prod_ite, filter_mem_eq_inter, univ_inter]
    simp

/-! ## Probes -/

/-- The first probe `(0; t, 0, 0, 0; 0, …, 0)` (only `x₁ = t`). -/
def oppProbeOne (t : K) : Fin 11 → K := ![0, t, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The second probe `(0; 1, 2, 0, 0; 0, …, 0)`. -/
def oppProbeTwo : Fin 11 → K := ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0]

section Probes

variable (α : Fin 9 → K) (β : K) (h0 : α 0 = 0) (h1 : α 1 = 1) (h2 : α 2 = 0)
include h0 h1 h2

private theorem probeOne_lower (t : K) (ℓ : Fin 4) :
    oppEquation α β (update ((initialOfCoords (oppProbeOne t)).lowerFace ℓ) 7 0) =
        ![t, t, t, 0] ℓ ∧
      slope (oppEquation α β) ((initialOfCoords (oppProbeOne t)).lowerFace ℓ) = 1 := by
  fin_cases ℓ <;>
    simp [slope, oppEquation, equation_eq_hv, hv, extend, oppositeProduct, initialOfCoords,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, oppProbeOne, h0, h1, h2]

/-- **Cross value on the first probe**: in the gauge `α₀ = α₂ = 0`, `α₁ = 1`, for every `t`,
`C₁₂(P₁(t)) = (3α₄ - β)t⁴ + 2(α₃² - α₅)t⁵ + α₃(β - α₄)t⁶`. -/
theorem crossPoly_oppProbeOne (t : K) :
    eval (oppProbeOne t) (crossPoly (oppEquation α β) 0 1) =
      (3 * α 4 - β) * t ^ 4 + 2 * (α 3 ^ 2 - α 5) * t ^ 5 + α 3 * (β - α 4) * t ^ 6 := by
  have hQ := oppEquation_multiAffine α β
  have hl := probeOne_lower α β h0 h1 h2 t
  have hreg : ∀ i k, slope (oppEquation α β)
      ((initialOfCoords (oppProbeOne t)).lowerFace (upperLow i k)) ≠ 0 :=
    fun i k ↦ by rw [(hl _).2]; exact one_ne_zero
  have hs : ∀ ℓ, solve (oppEquation α β) ((initialOfCoords (oppProbeOne t)).lowerFace ℓ) =
      -![t, t, t, 0] ℓ := fun ℓ ↦ by rw [solve, (hl ℓ).1, (hl ℓ).2, div_one]
  have hU0 : (initialOfCoords (oppProbeOne t)).upperFace (oppEquation α β) 0 =
      face t 0 0 0 (-t) (-t) (-t) := by
    have e0 : solve (oppEquation α β) (initialOfCoords (oppProbeOne t)).faceLower₁₂₃ = -t := hs 0
    have e1 : solve (oppEquation α β) (initialOfCoords (oppProbeOne t)).faceLower₁₂₄ = -t := hs 1
    have e2 : solve (oppEquation α β) (initialOfCoords (oppProbeOne t)).faceLower₁₃₄ = -t := hs 2
    simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Matrix.cons_val_zero, e0, e1, e2]
    rfl
  have hU1 : (initialOfCoords (oppProbeOne t)).upperFace (oppEquation α β) 1 =
      face 0 0 0 0 (-t) (-t) 0 := by
    have e0 : solve (oppEquation α β) (initialOfCoords (oppProbeOne t)).faceLower₁₂₃ = -t := hs 0
    have e1 : solve (oppEquation α β) (initialOfCoords (oppProbeOne t)).faceLower₁₂₄ = -t := hs 1
    have e3 : solve (oppEquation α β) (initialOfCoords (oppProbeOne t)).faceLower₂₃₄ = 0 := by
      rw [show (0 : K) = -![t, t, t, 0] 3 by simp]; exact hs 3
    simp only [Initial.upperFace, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₂₃₄,
      Matrix.cons_val_one, e0, e1, e3]
    rfl
  have hD : ∀ i, ∏ k, slope (oppEquation α β)
      ((initialOfCoords (oppProbeOne t)).lowerFace (upperLow i k)) = 1 :=
    fun i ↦ by simp [(hl _).2]
  rw [crossPoly, map_sub, map_mul, map_mul, eval_upperB hQ _ _ (hreg 0),
    eval_upperB hQ _ _ (hreg 1), eval_upperA hQ _ _ (hreg 0), eval_upperA hQ _ _ (hreg 1),
    hD, hD, hU0, hU1]
  simp [slope, oppEquation, equation_eq_hv, hv, extend, oppositeProduct, face, h0, h1, h2]
  ring

private theorem probeTwo_lower (h3 : α 3 = 0) (ℓ : Fin 4) :
    oppEquation α β (update ((initialOfCoords oppProbeTwo).lowerFace ℓ) 7 0) =
        ![3, 3, 1, 2] ℓ ∧
      slope (oppEquation α β) ((initialOfCoords oppProbeTwo).lowerFace ℓ) = 1 := by
  fin_cases ℓ <;>
    simp [slope, oppEquation, equation_eq_hv, hv, extend, oppositeProduct, initialOfCoords,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, oppProbeTwo, h0, h1, h2, h3] <;> norm_num

/-- **Cross value on the second probe** (branch `α₃ = 0`): in the gauge `α₀ = α₂ = α₃ = 0`,
`α₁ = 1`, `C₁₂(P₂) = 27β - 81α₄ + 162α₅ + 162β(β - α₄)`. -/
theorem crossPoly_oppProbeTwo (h3 : α 3 = 0) :
    eval oppProbeTwo (crossPoly (oppEquation α β) 0 1) =
      27 * β - 81 * α 4 + 162 * α 5 + 162 * β * (β - α 4) := by
  have hQ := oppEquation_multiAffine α β
  have hl := probeTwo_lower α β h0 h1 h2 h3
  have hreg : ∀ i k, slope (oppEquation α β)
      ((initialOfCoords oppProbeTwo).lowerFace (upperLow i k)) ≠ 0 :=
    fun i k ↦ by rw [(hl _).2]; exact one_ne_zero
  have hs : ∀ ℓ, solve (oppEquation α β) ((initialOfCoords oppProbeTwo).lowerFace ℓ) =
      -![3, 3, 1, 2] ℓ := fun ℓ ↦ by rw [solve, (hl ℓ).1, (hl ℓ).2, div_one]
  have e0 : solve (oppEquation α β) (initialOfCoords (L := K) oppProbeTwo).faceLower₁₂₃ = -3 :=
    hs 0
  have e1 : solve (oppEquation α β) (initialOfCoords (L := K) oppProbeTwo).faceLower₁₂₄ = -3 :=
    hs 1
  have e2 : solve (oppEquation α β) (initialOfCoords (L := K) oppProbeTwo).faceLower₁₃₄ = -1 :=
    hs 2
  have e3 : solve (oppEquation α β) (initialOfCoords (L := K) oppProbeTwo).faceLower₂₃₄ = -2 :=
    hs 3
  have hU0 : (initialOfCoords oppProbeTwo).upperFace (oppEquation α β) 0 =
      face 1 0 0 0 (-3) (-3) (-1) := by
    simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Matrix.cons_val_zero, e0, e1, e2]
    rfl
  have hU1 : (initialOfCoords oppProbeTwo).upperFace (oppEquation α β) 1 =
      face 2 0 0 0 (-3) (-3) (-2) := by
    simp only [Initial.upperFace, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₂₃₄,
      Matrix.cons_val_one, e0, e1, e3]
    rfl
  have hD : ∀ i, ∏ k, slope (oppEquation α β)
      ((initialOfCoords oppProbeTwo).lowerFace (upperLow i k)) = 1 :=
    fun i ↦ by simp [(hl _).2]
  rw [crossPoly, map_sub, map_mul, map_mul, eval_upperB hQ _ _ (hreg 0),
    eval_upperB hQ _ _ (hreg 1), eval_upperA hQ _ _ (hreg 0), eval_upperA hQ _ _ (hreg 1),
    hD, hD, hU0, hU1]
  simp [slope, oppEquation, equation_eq_hv, hv, extend, oppositeProduct, face, h0, h1, h2, h3]
  ring

/-- **Normalized opposite slice from cross vanishing**: if `2 ≠ 0`, `3 ≠ 0` and `C₁₂` of
`Q_{α,β}` vanishes at `P₁(1)`, `P₁(-1)`, `P₁(2)` and `P₂`, then `β = 0`, `α₄ = 0` and
`α₅ = α₃²`. No agreement hypothesis (so a gauge reduction transporting cross vanishing can
feed it). -/
theorem beta_eq_zero_of_cross (h2K : (2 : K) ≠ 0) (h3K : (3 : K) ≠ 0)
    (hp : eval (oppProbeOne 1) (crossPoly (oppEquation α β) 0 1) = 0)
    (hm : eval (oppProbeOne (-1)) (crossPoly (oppEquation α β) 0 1) = 0)
    (ht : eval (oppProbeOne 2) (crossPoly (oppEquation α β) 0 1) = 0)
    (hP : eval oppProbeTwo (crossPoly (oppEquation α β) 0 1) = 0) :
    β = 0 ∧ α 4 = 0 ∧ α 5 = α 3 ^ 2 := by
  rw [crossPoly_oppProbeOne α β h0 h1 h2] at hp hm ht
  -- `c₁ = 2(α₃² - α₅)`, `c₂ = α₃(β - α₄)`, `c₀ = 3α₄ - β`
  have h4K : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2K h2K
  have h48K : (48 : K) ≠ 0 := by
    rw [show (48 : K) = 2 * 2 * 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2K h2K) h2K) h2K) h3K
  have hc1 : α 5 = α 3 ^ 2 := by
    have : (4 : K) * (α 3 ^ 2 - α 5) = 0 := by linear_combination hp - hm
    linear_combination -(mul_eq_zero.mp this).resolve_left h4K
  have hc2 : α 3 * (β - α 4) = 0 := by
    have : (48 : K) * (α 3 * (β - α 4)) = 0 := by linear_combination ht - 24 * hp + 8 * hm
    exact (mul_eq_zero.mp this).resolve_left h48K
  have hc0 : β = 3 * α 4 := by linear_combination -hp + hc2 - 2 * hc1
  have h972K : (972 : K) ≠ 0 := by
    rw [show (972 : K) = 2 * 2 * 3 * 3 * 3 * 3 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero h2K h2K) h3K) h3K) h3K) h3K) h3K
  have h4 : α 4 = 0 := by
    by_contra h4
    have hα3 : α 3 = 0 := by
      have : α 3 * (2 * α 4) = 0 := by linear_combination hc2 - α 3 * hc0
      exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero h2K h4)
    rw [crossPoly_oppProbeTwo α β h0 h1 h2 hα3] at hP
    have : (972 : K) * α 4 ^ 2 = 0 := by
      linear_combination hP + (-(27 : K) - 162 * β - 324 * α 4) * hc0 - 162 * hc1 -
        162 * α 3 * hα3
    exact h4 (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left h972K))
  exact ⟨by rw [hc0, h4, mul_zero], h4, hc1⟩

/-- **Normalized opposite slice: `β = 0`**. In characteristic `0`, in the gauge
`α₀ = α₂ = 0`, `α₁ = 1`, generic agreement of `Q_{α,β}` forces `β = 0`.
Scope: normalized gauge only; the gauge reduction for `β·O` is open. -/
theorem beta_eq_zero_of_genericAgree [CharZero K] (h : GenericAgree (oppEquation α β)) :
    β = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hc := fun z ↦ (cross_eval_eq_zero_of_genericAgree (oppEquation_multiAffine α β) h z).1
  exact (beta_eq_zero_of_cross α β h0 h1 h2 two_ne_zero (by norm_num) (hc _) (hc _) (hc _)
    (hc _)).1

/-- **Normalized necessity on the opposite slice**: in characteristic `0`, in the gauge
`α₀ = α₂ = 0`, `α₁ = 1`, generic agreement of `Q_{α,β}` forces `β = 0`, `α₄ = α₆ = α₈ = 0`,
`α₅ = α₃²`, `α₇ = α₃³`. Scope: normalized gauge only. -/
theorem normalized_of_oppGenericAgree [CharZero K] (h : GenericAgree (oppEquation α β)) :
    β = 0 ∧ α 4 = 0 ∧ α 5 = α 3 ^ 2 ∧ α 6 = 0 ∧ α 7 = α 3 ^ 3 ∧ α 8 = 0 := by
  have hβ := beta_eq_zero_of_genericAgree α β h0 h1 h2 h
  subst hβ
  rw [oppEquation_zero] at h
  exact ⟨rfl, normalized_of_genericAgree α h0 h1 h2 h⟩

end Probes

end IntegrableSystems.CubeType.SymmetricOctic

