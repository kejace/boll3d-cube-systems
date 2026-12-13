module

public import IntegrableSystems.Classification.CubeTypeTop
public import Mathlib.Tactic.NormNum

/-!
# Classification of linear cube-type equations

A linear eight-point equation `∑ bᵥ xᵥ = 0` on the three-cube, with the same
coefficients on all eight three-faces of the four-cube under the lexicographic face
identification, is consistent exactly when its coefficient tensor has rank one.

In weight order `(x, x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, x₁₂₃)` and with `b₇ ≠ 0` (unique
solvability for the last vertex), the conditions are
`b₁ b₇ = b₄ b₅`, `b₂ b₇ = b₄ b₆`, `b₃ b₇ = b₅ b₆` and `b₀ b₇ = b₁ b₆`.
The regular rank-one vectors (`b₇ ≠ 0` together with these conditions) are exactly
`κ (t₁t₂t₃, t₂t₃, t₁t₃, t₁t₂, t₃, t₂, t₁, 1)` with `κ ≠ 0` (`rankOne_iff_param` in
`Classification/CubeTypeN2Linear`, which also proves `genericAgree_linear_iff` over an
infinite field). A scaling of the lattice values onto the mixed-difference equation of
`Examples/MixedDifference` is expected but is not proved in the library.

Necessity uses four unit-vector data points. Linear equations need no regularity
beyond `b₇ ≠ 0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function

variable {K : Type*} [Field K]

/-- The linear polynomial `∑ bᵢ fᵢ` in weight order. -/
def linear (b : Fin 8 → K) (f : Fin 8 → K) : K :=
  b 0 * f 0 + b 1 * f 1 + b 2 * f 2 + b 3 * f 3 + b 4 * f 4 + b 5 * f 5 + b 6 * f 6 +
    b 7 * f 7

theorem linear_multiAffine (b : Fin 8 → K) : MultiAffine (linear b) := by
  intro f i y
  fin_cases i <;> simp [linear, update] <;> ring

theorem linear_solve (b : Fin 8 → K) (f : Fin 8 → K) :
    solve (linear b) f = -(b 0 * f 0 + b 1 * f 1 + b 2 * f 2 + b 3 * f 3 + b 4 * f 4 +
      b 5 * f 5 + b 6 * f 6) / b 7 := by
  simp [solve, slope, linear, update]

/-- The rank-one conditions on the coefficients, given `b₇ ≠ 0`. -/
def RankOne (b : Fin 8 → K) : Prop :=
  b 1 * b 7 = b 4 * b 5 ∧ b 2 * b 7 = b 4 * b 6 ∧ b 3 * b 7 = b 5 * b 6 ∧
    b 0 * b 7 = b 1 * b 6

/-- Sufficiency: rank-one coefficients give agreement for all data. -/
theorem linear_agree_of_rankOne (b : Fin 8 → K) (h7 : b 7 ≠ 0) (hb : RankOne b)
    (v : Initial K) : v.Agree (linear b) := by
  obtain ⟨h1, h2, h3, h0⟩ := hb
  have e1 : b 1 = b 4 * b 5 / b 7 := by field_simp; linear_combination h1
  have e2 : b 2 = b 4 * b 6 / b 7 := by field_simp; linear_combination h2
  have e3 : b 3 = b 5 * b 6 / b 7 := by field_simp; linear_combination h3
  have e0 : b 0 = b 4 * b 5 * b 6 / b 7 ^ 2 := by
    field_simp
    linear_combination b 7 * h0 + b 6 * h1
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, linear_solve, face,
    Matrix.cons_val]
  rw [e0, e1, e2, e3]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Unit data: the value one at a single weight-one or weight-two site. -/
def unitX₁ : Initial K := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def unitX₁₂ : Initial K := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
def unitX₂₃ : Initial K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
def unitX₃₄ : Initial K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

section Probes

variable (b : Fin 8 → K) (h7 : b 7 ≠ 0)
include h7

theorem unitX₁₂_consequence (h : (unitX₁₂ : Initial K).Agree (linear b)) :
    b 1 * b 7 = b 4 * b 5 := by
  have h13 := h.2.1
  simp only [Initial.top₁, Initial.top₃, Initial.faceUpper₁, Initial.faceUpper₃,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, linear_solve, face,
    unitX₁₂, Matrix.cons_val] at h13
  field_simp at h13
  linear_combination -h13

theorem unitX₂₃_consequence (h : (unitX₂₃ : Initial K).Agree (linear b)) :
    b 2 * b 7 = b 4 * b 6 := by
  have h12 := h.1
  simp only [Initial.top₁, Initial.top₂, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, linear_solve, face,
    unitX₂₃, Matrix.cons_val] at h12
  field_simp at h12
  linear_combination h12

theorem unitX₃₄_consequence (h : (unitX₃₄ : Initial K).Agree (linear b)) :
    b 3 * b 7 = b 5 * b 6 := by
  have h13 := h.2.1
  simp only [Initial.top₁, Initial.top₃, Initial.faceUpper₁, Initial.faceUpper₃,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, linear_solve, face,
    unitX₃₄, Matrix.cons_val] at h13
  field_simp at h13
  linear_combination h13

theorem unitX₁_consequence (h : (unitX₁ : Initial K).Agree (linear b)) :
    b 0 * b 7 = b 1 * b 6 := by
  have h12 := h.1
  simp only [Initial.top₁, Initial.top₂, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, linear_solve, face,
    unitX₁, Matrix.cons_val] at h12
  field_simp at h12
  linear_combination -h12

end Probes

/-- **Classification of linear cube equations.** With `b₇ ≠ 0`, agreement of the four
computed tops for all data holds exactly for rank-one coefficient tensors. -/
theorem linear_agree_iff (b : Fin 8 → K) (h7 : b 7 ≠ 0) :
    (∀ v : Initial K, v.Agree (linear b)) ↔ RankOne b :=
  ⟨fun h ↦ ⟨unitX₁₂_consequence b h7 (h _), unitX₂₃_consequence b h7 (h _),
      unitX₃₄_consequence b h7 (h _), unitX₁_consequence b h7 (h _)⟩,
    fun hb v ↦ linear_agree_of_rankOne b h7 hb v⟩

end IntegrableSystems.CubeType
