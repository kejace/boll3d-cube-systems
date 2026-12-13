module

public import IntegrableSystems.Classification.CubeTypeU0R2
public import IntegrableSystems.Classification.PlusClass
public import IntegrableSystems.Classification.LinearCube
public import IntegrableSystems.Classification.CubeTypeN2Linear
public import IntegrableSystems.Classification.CubeTypeU0ConstSlope

/-!
# Top of affine rank-one cube equations

Blueprint chapter `Classification_CubeTypeU0TopAffine`.

* `affine_eightSlopeRegular`, `affineRankOne_top₁_eq`: for `Q = γ + linear b` with `b₇ ≠ 0` every
  datum is eight-slope regular, and for rank-one `b` the top `top₁` is an explicit affine form in
  the eleven initial values divided by `b₇²`.
* `affineRankOne_top₁_update_x`, `affineRankOne_top₁_sub_of_sameBasePairs`: differences of tops
  when only the base, or only the singletons, change.
* `coeff_single_ne_zero_of_mem_vars`, `coeff_slopePoly_single_eq_zero`: coefficient facts for
  polynomials of total degree `≤ 1`.

Scope: explicit computations for the top `top₁` with the fixed face order. No independence
predicate is used here. Nothing here is an O2-E separation, a classification of `U₀` in higher
degree, N2 or O2, and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial Function

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — affine rank-one tops -/

section AffineTop

/-- **Regularity of an affine equation**: with `b₇ ≠ 0` every datum is eight-slope regular for
`γ + linear b` (all slopes equal `b₇`). Project-local (chapter `Classification_CubeTypeU0TopAffine`). -/
theorem affine_eightSlopeRegular (γ : K) {b : Fin 8 → K} (h7 : b 7 ≠ 0) (v : Initial K) :
    v.EightSlopeRegular (fun f ↦ γ + linear b f) :=
  eightSlopeRegular_of_slope_eq h7 (slope_affineLinear γ b) v

/-- **Top of an affine rank-one equation**: for `b₇ ≠ 0` and rank-one `b`, the top `top₁` of
`γ + linear b` is an explicit affine form divided by `b₇²`. Statement about the fixed face order and
`top₁` only; not a classification. Project-local (chapter `Classification_CubeTypeU0TopAffine`). -/
theorem affineRankOne_top₁_eq (γ : K) {b : Fin 8 → K} (h7 : b 7 ≠ 0) (hb : RankOne b)
    (v : Initial K) :
    v.top₁ (fun f ↦ γ + linear b f) =
      (b 0 * (b 4 + b 5 + b 6) * v.x + b 1 * (b 4 + b 5) * v.x₁ + b 2 * (b 4 + b 5) * v.x₂ +
        b 2 * (b 5 + b 6) * v.x₃ + b 3 * (b 5 + b 6) * v.x₄ + b 4 ^ 2 * v.x₁₂ +
        b 4 * b 5 * v.x₁₃ + b 5 ^ 2 * v.x₁₄ + b 4 * b 6 * v.x₂₃ + b 5 * b 6 * v.x₂₄ +
        b 6 ^ 2 * v.x₃₄ + γ * (b 4 + b 5 + b 6 - b 7)) / b 7 ^ 2 := by
  obtain ⟨r1, r2, r3, r0⟩ := hb
  simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, solve_affineLinear h7,
    linear_solve, face, Matrix.cons_val]
  rw [eq_div_iff (pow_ne_zero 2 h7)]
  field_simp
  apply mul_left_cancel₀ h7
  linear_combination (-b 7 * v.x₁₂) * r1 + (-b 5 * v.x₃ - b 7 * v.x₁₃) * r2 +
    (b 4 * v.x₃ - b 7 * v.x₁₄) * r3 + (-b 7 * v.x₁) * r0

/-- **Base difference of affine rank-one tops**: changing only the base `x` to `z` shifts `top₁`
by `b₀ (b₄ + b₅ + b₆) (z − x) / b₇²`. Project-local (chapter `Classification_CubeTypeU0TopAffine`). -/
theorem affineRankOne_top₁_update_x (γ : K) {b : Fin 8 → K} (h7 : b 7 ≠ 0) (hb : RankOne b)
    (v : Initial K) (z : K) :
    ({ v with x := z } : Initial K).top₁ (fun f ↦ γ + linear b f) -
        v.top₁ (fun f ↦ γ + linear b f) =
      b 0 * (b 4 + b 5 + b 6) * (z - v.x) / b 7 ^ 2 := by
  rw [affineRankOne_top₁_eq γ h7 hb, affineRankOne_top₁_eq γ h7 hb]
  field_simp
  ring

/-- **Singleton difference of affine rank-one tops**: for data with the same base and the same six
pair values, `b₇² (top₁ v − top₁ w)` is the explicit linear form in the singleton differences.
Project-local (chapter `Classification_CubeTypeU0TopAffine`). -/
theorem affineRankOne_top₁_sub_of_sameBasePairs (γ : K) {b : Fin 8 → K} (h7 : b 7 ≠ 0)
    (hb : RankOne b) {v w : Initial K} (h0 : v.x = w.x) (h12 : v.x₁₂ = w.x₁₂)
    (h13 : v.x₁₃ = w.x₁₃) (h14 : v.x₁₄ = w.x₁₄) (h23 : v.x₂₃ = w.x₂₃) (h24 : v.x₂₄ = w.x₂₄)
    (h34 : v.x₃₄ = w.x₃₄) :
    b 7 ^ 2 * (v.top₁ (fun f ↦ γ + linear b f) - w.top₁ (fun f ↦ γ + linear b f)) =
      b 1 * (b 4 + b 5) * (v.x₁ - w.x₁) + b 2 * (b 4 + b 5) * (v.x₂ - w.x₂) +
        b 2 * (b 5 + b 6) * (v.x₃ - w.x₃) + b 3 * (b 5 + b 6) * (v.x₄ - w.x₄) := by
  rw [affineRankOne_top₁_eq γ h7 hb, affineRankOne_top₁_eq γ h7 hb, h0, h12, h13, h14, h23, h24,
    h34]
  field_simp
  ring

end AffineTop

/-! ## Coefficients in total degree one -/

section CoeffDegOne

/-- **Linear coefficients in total degree one**: if `totalDegree R ≤ 1` and `Xᵢ` occurs in `R`, then
the coefficient of `Xᵢ` is nonzero. Project-local (chapter `Classification_CubeTypeU0TopAffine`). -/
theorem coeff_single_ne_zero_of_mem_vars {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1)
    {i : Fin 8} (hi : i ∈ R.vars) : R.coeff (Finsupp.single i 1) ≠ 0 := by
  classical
  obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).mp hi
  have hsum : ∑ k ∈ m.support, m k ≤ 1 := (le_totalDegree hm).trans hd
  have hmi : m i = 1 := by
    have h1 : m i ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) him).trans hsum
    have h2 : m i ≠ 0 := Finsupp.mem_support_iff.mp him
    omega
  have hm' : m = Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [hmi]
    · simp only [Finsupp.single_apply, Ne.symm hj, ↓reduceIte]
      by_contra hne
      have hjs : j ∈ m.support := Finsupp.mem_support_iff.mpr hne
      have hsub : ({i, j} : Finset (Fin 8)) ⊆ m.support := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact him
        · exact hjs
      have h3 := Finset.sum_le_sum_of_subset (f := fun k ↦ m k) hsub
      rw [Finset.sum_pair (Ne.symm hj)] at h3
      have : m j ≠ 0 := hne
      omega
  rw [← hm']
  exact mem_support_iff.mp hm

/-- **No linear slope terms in total degree one**: for multi-affine `R` with `totalDegree R ≤ 1`,
every coefficient of `Xᵢ` in `slopePoly R` vanishes. Project-local
(chapter `Classification_CubeTypeU0TopAffine`). -/
theorem coeff_slopePoly_single_eq_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hd : R.totalDegree ≤ 1) (i : Fin 8) : (slopePoly R).coeff (Finsupp.single i 1) = 0 := by
  have he : slopePoly R = bsDiff 7 R := rfl
  by_cases h0 : slopePoly R = 0
  · rw [h0]
    simp
  · have h := totalDegree_bsDiff_add_one_le (affIn_of_polyMA hR 7) (he ▸ h0)
    rw [← he] at h
    apply coeff_eq_zero_of_totalDegree_lt
    simp
    omega

end CoeffDegOne

end

end IntegrableSystems.CubeType
