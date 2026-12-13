module

public import IntegrableSystems.Classification.CubeTypeTop
public import Mathlib.Tactic.NormNum

/-!
# No tetrahedron-type independence for cube-type equations

For the bilinear BKP equation the common top value of the four-cube is
`(x₁₂ x₃₄ - x₁₃ x₂₄ + x₁₄ x₂₃) / x` (`BKP.consistent`). It does not depend on the four
weight-one values. This is the cube-type analogue of the tetrahedron property of the
ABS quad equations.

No such independence is forced by four-dimensional consistency. For the discrete
Schwarzian BKP equation (Adler–Bobenko–Suris 2003, eq. (74), with denominators
cleared) two exact rational data sets differ only in `x₁`. In each data set all four
computed top values agree and every denominator is nonzero, but the two common top
values differ.

These are exact evaluations at two data points. They are not a proof that the
Schwarzian BKP equation is consistent for all data.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function

variable {K : Type*} [Field K]

/-- The discrete Schwarzian BKP polynomial in weight order
`(x, x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, x₁₂₃)`:
`(x₁-x₃)(x₂-x₁₂₃)(x₁₃-x₁₂)(x₂₃-x) - (x-x₁₃)(x₁₂-x₂₃)(x₃-x₂)(x₁₂₃-x₁)`. -/
def schwarzianBKP (f : Fin 8 → K) : K :=
  (f 1 - f 3) * (f 2 - f 7) * (f 5 - f 4) * (f 6 - f 0) -
    (f 0 - f 5) * (f 4 - f 6) * (f 3 - f 2) * (f 7 - f 1)

/-- The Schwarzian BKP polynomial is affine in each vertex value. -/
theorem schwarzianBKP_multiAffine : MultiAffine (schwarzianBKP (K := K)) := by
  intro f i y
  fin_cases i <;> simp [schwarzianBKP, update] <;> ring

/-- First data set. -/
def sampleA : Initial ℚ := ⟨-2, -3, 1, 6, -1, 5, 3, 0, -1, -3, -4⟩

/-- Second data set: only `x₁` differs from `sampleA`. -/
def sampleB : Initial ℚ := { sampleA with x₁ := -2 }

theorem sampleB_eq : sampleB = { sampleA with x₁ := -2 } := rfl

/-- All lower and upper slopes are nonzero for the first data set, and the four
computed tops agree. -/
theorem sampleA_regular :
    slope schwarzianBKP sampleA.faceLower₁₂₃ ≠ 0 ∧
    slope schwarzianBKP sampleA.faceLower₁₂₄ ≠ 0 ∧
    slope schwarzianBKP sampleA.faceLower₁₃₄ ≠ 0 ∧
    slope schwarzianBKP sampleA.faceLower₂₃₄ ≠ 0 ∧
    slope schwarzianBKP (sampleA.faceUpper₁ schwarzianBKP) ≠ 0 ∧
    slope schwarzianBKP (sampleA.faceUpper₂ schwarzianBKP) ≠ 0 ∧
    slope schwarzianBKP (sampleA.faceUpper₃ schwarzianBKP) ≠ 0 ∧
    slope schwarzianBKP (sampleA.faceUpper₄ schwarzianBKP) ≠ 0 := by
  norm_num [slope, solve, schwarzianBKP, sampleA, face, update, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃,
    Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄]

theorem sampleA_tops :
    sampleA.top₁ schwarzianBKP = 19 / 17 ∧ sampleA.top₂ schwarzianBKP = 19 / 17 ∧
    sampleA.top₃ schwarzianBKP = 19 / 17 ∧ sampleA.top₄ schwarzianBKP = 19 / 17 := by
  norm_num [slope, solve, schwarzianBKP, sampleA, face, update, Initial.top₁,
    Initial.top₂, Initial.top₃, Initial.top₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃,
    Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄]

theorem sampleB_regular :
    slope schwarzianBKP sampleB.faceLower₁₂₃ ≠ 0 ∧
    slope schwarzianBKP sampleB.faceLower₁₂₄ ≠ 0 ∧
    slope schwarzianBKP sampleB.faceLower₁₃₄ ≠ 0 ∧
    slope schwarzianBKP sampleB.faceLower₂₃₄ ≠ 0 ∧
    slope schwarzianBKP (sampleB.faceUpper₁ schwarzianBKP) ≠ 0 ∧
    slope schwarzianBKP (sampleB.faceUpper₂ schwarzianBKP) ≠ 0 ∧
    slope schwarzianBKP (sampleB.faceUpper₃ schwarzianBKP) ≠ 0 ∧
    slope schwarzianBKP (sampleB.faceUpper₄ schwarzianBKP) ≠ 0 := by
  norm_num [slope, solve, schwarzianBKP, sampleB, sampleA, face, update,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
    Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄]

theorem sampleB_tops :
    sampleB.top₁ schwarzianBKP = 3 / 4 ∧ sampleB.top₂ schwarzianBKP = 3 / 4 ∧
    sampleB.top₃ schwarzianBKP = 3 / 4 ∧ sampleB.top₄ schwarzianBKP = 3 / 4 := by
  norm_num [slope, solve, schwarzianBKP, sampleB, sampleA, face, update, Initial.top₁,
    Initial.top₂, Initial.top₃, Initial.top₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃,
    Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄]

/-- **No tetrahedron-type independence.** For the Schwarzian BKP equation there are
regular data sets differing only in the weight-one value `x₁` on which the four
computed tops agree, with different common values. -/
theorem schwarzianBKP_top_depends_on_x₁ :
    ∃ v : Initial ℚ, ∃ a : ℚ,
      v.Agree schwarzianBKP ∧ ({ v with x₁ := a } : Initial ℚ).Agree schwarzianBKP ∧
      v.top₁ schwarzianBKP ≠ ({ v with x₁ := a } : Initial ℚ).top₁ schwarzianBKP := by
  refine ⟨sampleA, -2, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := sampleA_tops
    exact ⟨h1.trans h2.symm, h1.trans h3.symm, h1.trans h4.symm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := sampleB_tops
    exact ⟨h1.trans h2.symm, h1.trans h3.symm, h1.trans h4.symm⟩
  · rw [← sampleB_eq, sampleA_tops.1, sampleB_tops.1]
    norm_num

/-- **No tetrahedron-type independence, regular version.** The data sets in
`schwarzianBKP_top_depends_on_x₁` can be chosen so that, in addition, both are
eight-slope regular: all four lower and all four upper slopes are nonzero. -/
theorem schwarzianBKP_top_depends_on_x₁_regular :
    ∃ v : Initial ℚ, ∃ a : ℚ,
      v.Agree schwarzianBKP ∧ ({ v with x₁ := a } : Initial ℚ).Agree schwarzianBKP ∧
      v.top₁ schwarzianBKP ≠ ({ v with x₁ := a } : Initial ℚ).top₁ schwarzianBKP ∧
      (slope schwarzianBKP v.faceLower₁₂₃ ≠ 0 ∧
        slope schwarzianBKP v.faceLower₁₂₄ ≠ 0 ∧
        slope schwarzianBKP v.faceLower₁₃₄ ≠ 0 ∧
        slope schwarzianBKP v.faceLower₂₃₄ ≠ 0 ∧
        slope schwarzianBKP (v.faceUpper₁ schwarzianBKP) ≠ 0 ∧
        slope schwarzianBKP (v.faceUpper₂ schwarzianBKP) ≠ 0 ∧
        slope schwarzianBKP (v.faceUpper₃ schwarzianBKP) ≠ 0 ∧
        slope schwarzianBKP (v.faceUpper₄ schwarzianBKP) ≠ 0) ∧
      (slope schwarzianBKP ({ v with x₁ := a } : Initial ℚ).faceLower₁₂₃ ≠ 0 ∧
        slope schwarzianBKP ({ v with x₁ := a } : Initial ℚ).faceLower₁₂₄ ≠ 0 ∧
        slope schwarzianBKP ({ v with x₁ := a } : Initial ℚ).faceLower₁₃₄ ≠ 0 ∧
        slope schwarzianBKP ({ v with x₁ := a } : Initial ℚ).faceLower₂₃₄ ≠ 0 ∧
        slope schwarzianBKP (({ v with x₁ := a } : Initial ℚ).faceUpper₁ schwarzianBKP) ≠ 0 ∧
        slope schwarzianBKP (({ v with x₁ := a } : Initial ℚ).faceUpper₂ schwarzianBKP) ≠ 0 ∧
        slope schwarzianBKP (({ v with x₁ := a } : Initial ℚ).faceUpper₃ schwarzianBKP) ≠ 0 ∧
        slope schwarzianBKP (({ v with x₁ := a } : Initial ℚ).faceUpper₄ schwarzianBKP) ≠ 0) := by
  refine ⟨sampleA, -2, ?_, ?_, ?_, sampleA_regular, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := sampleA_tops
    exact ⟨h1.trans h2.symm, h1.trans h3.symm, h1.trans h4.symm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := sampleB_tops
    exact ⟨h1.trans h2.symm, h1.trans h3.symm, h1.trans h4.symm⟩
  · rw [← sampleB_eq, sampleA_tops.1, sampleB_tops.1]
    norm_num
  · rw [← sampleB_eq]
    exact sampleB_regular

end IntegrableSystems.CubeType
