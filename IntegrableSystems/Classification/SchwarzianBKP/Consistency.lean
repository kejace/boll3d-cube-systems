module

public import IntegrableSystems.Classification.CubeTypeCounterexample
public import IntegrableSystems.Classification.SchwarzianBKP.Path1
public import IntegrableSystems.Classification.SchwarzianBKP.Path2
public import IntegrableSystems.Classification.SchwarzianBKP.Path3
public import IntegrableSystems.Classification.SchwarzianBKP.Path4

/-!
# Four-dimensional consistency of the discrete Schwarzian BKP equation

The discrete Schwarzian BKP equation (Adler–Bobenko–Suris 2003, eq. (74);
Konopelchenko–Schief) with cleared denominators,
`(x₁-x₃)(x₂-x₁₂₃)(x₁₃-x₁₂)(x₂₃-x) = (x-x₁₃)(x₁₂-x₂₃)(x₃-x₂)(x₁₂₃-x₁)`,
is consistent on the four-cube: on the exact regular domain where all eight face
slopes are nonzero, the four computed top values agree and equal
`topNum / topDen`, a ratio of two explicit polynomials with 144 terms each.

Each path is reduced to the common top by two polynomial identities
(`upD_path₁`, …, `upN_path₄`, checked by `ring`): the homogenized slope and constant
term of the path factor as `pathFactor * topDen` and `pathFactor * topNum`. The path
factor is a product of six differences, so it is nonzero exactly where the upper
slope is nonzero.

Tsarev–Wolf (2008) checked this consistency with FORM. Here it is kernel-checked.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function SchwarzianBKP

variable {K : Type*} [Field K]

theorem schwarzianBKP_face (a b c d e f g y : K) :
    schwarzianBKP (update (face a b c d e f g) 7 y) = S8 a b c d e f g y := by
  simp [schwarzianBKP, S8, face, update]

theorem slope_face (a b c d e f g : K) :
    slope schwarzianBKP (face a b c d e f g) = lowD a b c d e f g := by
  simp only [slope, schwarzianBKP_face, lowD]

theorem solve_face (a b c d e f g : K) :
    solve schwarzianBKP (face a b c d e f g) = lowN a b c d e f g / lowD a b c d e f g := by
  simp only [solve, slope_face, schwarzianBKP_face, lowN, neg_div]

/-- Homogenization of an upper face whose last three inputs are fractions. -/
theorem upper_hom (a b c d n1 d1 n2 d2 n3 d3 : K) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) :
    slope schwarzianBKP (face a b c d (n1 / d1) (n2 / d2) (n3 / d3)) * (d1 * d2 * d3) =
        upD a b c d n1 d1 n2 d2 n3 d3 ∧
      -schwarzianBKP (update (face a b c d (n1 / d1) (n2 / d2) (n3 / d3)) 7 0) *
          (d1 * d2 * d3) = upN a b c d n1 d1 n2 d2 n3 d3 := by
  rw [slope_face, schwarzianBKP_face]
  simp only [lowD, upD, upN, hom3, S8]
  constructor <;> field_simp <;> ring

/-- The solved top of an upper face with fractional intermediates. -/
theorem solve_upper (a b c d n1 d1 n2 d2 n3 d3 : K) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0)
    (h3 : d3 ≠ 0) :
    solve schwarzianBKP (face a b c d (n1 / d1) (n2 / d2) (n3 / d3)) =
      upN a b c d n1 d1 n2 d2 n3 d3 / upD a b c d n1 d1 n2 d2 n3 d3 := by
  obtain ⟨hD, hN⟩ := upper_hom a b c d n1 d1 n2 d2 n3 d3 h1 h2 h3
  have hd : d1 * d2 * d3 ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  rw [← hD, ← hN, solve, mul_div_mul_right _ _ hd, neg_div]

/-- Cancelling the path factor. -/
theorem ratio_cancel {N D g Nr Dr : K} (hD : D = g * Dr) (hN : N = g * Nr) (hne : D ≠ 0) :
    N / D = Nr / Dr := by
  have hg : g ≠ 0 := fun h ↦ hne (by rw [hD, h, zero_mul])
  rw [hD, hN, mul_div_mul_left _ _ hg]

namespace Initial

variable (v : Initial K)

/-- The exact regular domain: all eight face slopes are nonzero. -/
def SchwarzianRegular : Prop :=
  slope schwarzianBKP v.faceLower₁₂₃ ≠ 0 ∧ slope schwarzianBKP v.faceLower₁₂₄ ≠ 0 ∧
  slope schwarzianBKP v.faceLower₁₃₄ ≠ 0 ∧ slope schwarzianBKP v.faceLower₂₃₄ ≠ 0 ∧
  slope schwarzianBKP (v.faceUpper₁ schwarzianBKP) ≠ 0 ∧
  slope schwarzianBKP (v.faceUpper₂ schwarzianBKP) ≠ 0 ∧
  slope schwarzianBKP (v.faceUpper₃ schwarzianBKP) ≠ 0 ∧
  slope schwarzianBKP (v.faceUpper₄ schwarzianBKP) ≠ 0

/-- The common top value `topNum / topDen` at the eleven initial values. -/
def schwarzianTop : K :=
  topNum v.x v.x₁ v.x₂ v.x₃ v.x₄ v.x₁₂ v.x₁₃ v.x₁₄ v.x₂₃ v.x₂₄ v.x₃₄ /
    topDen v.x v.x₁ v.x₂ v.x₃ v.x₄ v.x₁₂ v.x₁₃ v.x₁₄ v.x₂₃ v.x₂₄ v.x₃₄

end Initial

theorem upper_ne {a b c d n1 d1 n2 d2 n3 d3 : K} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0)
    (h3 : d3 ≠ 0) (hs : slope schwarzianBKP (face a b c d (n1 / d1) (n2 / d2) (n3 / d3)) ≠ 0) :
    upD a b c d n1 d1 n2 d2 n3 d3 ≠ 0 := by
  rw [← (upper_hom a b c d n1 d1 n2 d2 n3 d3 h1 h2 h3).1]
  exact mul_ne_zero hs (mul_ne_zero (mul_ne_zero h1 h2) h3)

section Paths

variable (v : Initial K) (hv : v.SchwarzianRegular)
include hv

theorem top₁_schwarzian : v.top₁ schwarzianBKP = v.schwarzianTop := by
  obtain ⟨l123, l124, l134, -, u1, -, -, -⟩ := hv
  simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    slope_face] at l123 l124 l134
  simp only [Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, solve_face] at u1
  simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, solve_face,
    solve_upper _ _ _ _ _ _ _ _ _ _ l123 l124 l134, Initial.schwarzianTop]
  exact ratio_cancel (upD_path1 ..) (upN_path1 ..) (upper_ne l123 l124 l134 u1)

theorem top₂_schwarzian : v.top₂ schwarzianBKP = v.schwarzianTop := by
  obtain ⟨l123, l124, -, l234, -, u2, -, -⟩ := hv
  simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄,
    slope_face] at l123 l124 l234
  simp only [Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄, solve_face] at u2
  simp only [Initial.top₂, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄, solve_face,
    solve_upper _ _ _ _ _ _ _ _ _ _ l123 l124 l234, Initial.schwarzianTop]
  exact ratio_cancel (upD_path2 ..) (upN_path2 ..) (upper_ne l123 l124 l234 u2)

theorem top₃_schwarzian : v.top₃ schwarzianBKP = v.schwarzianTop := by
  obtain ⟨l123, -, l134, l234, -, -, u3, -⟩ := hv
  simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    slope_face] at l123 l134 l234
  simp only [Initial.faceUpper₃, Initial.x₁₂₃, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_face] at u3
  simp only [Initial.top₃, Initial.faceUpper₃, Initial.x₁₂₃, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_face,
    solve_upper _ _ _ _ _ _ _ _ _ _ l123 l134 l234, Initial.schwarzianTop]
  exact ratio_cancel (upD_path3 ..) (upN_path3 ..) (upper_ne l123 l134 l234 u3)

theorem top₄_schwarzian : v.top₄ schwarzianBKP = v.schwarzianTop := by
  obtain ⟨-, l124, l134, l234, -, -, -, u4⟩ := hv
  simp only [Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    slope_face] at l124 l134 l234
  simp only [Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_face] at u4
  simp only [Initial.top₄, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_face,
    solve_upper _ _ _ _ _ _ _ _ _ _ l124 l134 l234, Initial.schwarzianTop]
  exact ratio_cancel (upD_path4 ..) (upN_path4 ..) (upper_ne l124 l134 l234 u4)

/-- **Four-dimensional consistency of the Schwarzian BKP equation.** On the exact
regular domain the four computed top values agree. -/
theorem schwarzianBKP_agree : v.Agree schwarzianBKP :=
  ⟨(top₁_schwarzian v hv).trans (top₂_schwarzian v hv).symm,
    (top₁_schwarzian v hv).trans (top₃_schwarzian v hv).symm,
    (top₁_schwarzian v hv).trans (top₄_schwarzian v hv).symm⟩

end Paths

end IntegrableSystems.CubeType
