module

public import IntegrableSystems.Classification.SchwarzianBKP.Defs

/-!
# Schwarzian BKP: the path through the upper face shifted in direction 1

Factored polynomial proof of `upD_path1` and `upN_path1`: pulling out the five linear
factors `(x₁₂ - x₁₄) * (x₁₃ - x₁₄) * (x₁ - x₂) * (x₁ - x₃) * (x₁ - x₄)` reduces the
degree-12 identity to a small degree-6/7 `ring` check.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.SchwarzianBKP

variable {K : Type*} [CommRing K]

private theorem lowD_uv (a b c d e f g : K) :
    lowD a b c d e f g = -((b - d) * (f - e) * (g - a)) - (a - f) * (e - g) * (d - c) := by
  simp only [lowD, S8]
  ring

private theorem lowN_uv (a b c d e f g : K) :
    lowN a b c d e f g = -c * ((b - d) * (f - e) * (g - a)) - b * ((a - f) * (e - g) * (d - c)) := by
  simp only [lowN, S8]
  ring

private theorem upD_compact (a b c d n1 d1 n2 d2 n3 d3 : K) :
    upD a b c d n1 d1 n2 d2 n3 d3 =
      -(b - d) * (n2 * d1 - n1 * d2) * (n3 - a * d3) -
        (a * d2 - n2) * (n1 * d3 - n3 * d1) * (d - c) := by
  simp only [upD, hom3, S8]
  ring

private theorem upN_compact (a b c d n1 d1 n2 d2 n3 d3 : K) :
    upN a b c d n1 d1 n2 d2 n3 d3 =
      -c * (b - d) * (n2 * d1 - n1 * d2) * (n3 - a * d3) -
        b * (a * d2 - n2) * (n1 * d3 - n3 * d1) * (d - c) := by
  simp only [upN, hom3, S8]
  ring

private theorem upD_factor_step (x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₄ x₃₄ x U1p V1 V2 V3 : K) :
    -(x₁₂ - x₁₄) *
        ((-x₂ * ((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) - x₁ * V2) *
          (-((x₁ - x₃) * U1p) - V1) -
         (-x₂ * ((x₁ - x₃) * U1p) - x₁ * V1) *
          (-((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) - V2)) *
        ((-x₃ * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) - x₁ * V3) -
          x₁ * (-((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) - V3)) -
      (x₁ * (-((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) - V2) -
        (-x₂ * ((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) - x₁ * V2)) *
        ((-x₂ * ((x₁ - x₃) * U1p) - x₁ * V1) *
          (-((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) - V3) -
         (-x₃ * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) - x₁ * V3) *
          (-((x₁ - x₃) * U1p) - V1)) *
        (x₁₄ - x₁₃) =
    (x₁₂ - x₁₄) * (x₁₃ - x₁₄) * (x₁ - x₂) * (x₁ - x₃) * (x₁ - x₄) *
      ((((x₁ - x₃) * U1p) * V2 - ((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) * V1) * (x₃₄ - x) +
        ((x₂ - x₃) * U1p * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) +
          (x₂ - x₁) * U1p * V3 + V1 * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x))) * (x₂₄ - x)) := by
  ring

private theorem upN_factor_step (x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₄ x₃₄ x U1p V1 V2 V3 : K) :
    -x₁₃ * (x₁₂ - x₁₄) *
        ((-x₂ * ((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) - x₁ * V2) *
          (-((x₁ - x₃) * U1p) - V1) -
         (-x₂ * ((x₁ - x₃) * U1p) - x₁ * V1) *
          (-((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) - V2)) *
        ((-x₃ * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) - x₁ * V3) -
          x₁ * (-((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) - V3)) -
      x₁₂ * (x₁ * (-((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) - V2) -
        (-x₂ * ((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) - x₁ * V2)) *
        ((-x₂ * ((x₁ - x₃) * U1p) - x₁ * V1) *
          (-((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) - V3) -
         (-x₃ * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) - x₁ * V3) *
          (-((x₁ - x₃) * U1p) - V1)) *
        (x₁₄ - x₁₃) =
    (x₁₂ - x₁₄) * (x₁₃ - x₁₄) * (x₁ - x₂) * (x₁ - x₃) * (x₁ - x₄) *
      (x₁₃ * ((((x₁ - x₃) * U1p) * V2 - ((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) * V1) * (x₃₄ - x)) +
        x₁₂ * (((x₂ - x₃) * U1p * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) +
          (x₂ - x₁) * U1p * V3 + V1 * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x))) * (x₂₄ - x))) := by
  ring

theorem upD_path1 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    upD x₁ x₁₂ x₁₃ x₁₄ (lowN x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowD x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowN x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowD x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowN x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowD x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) =
      pathFactor₁ x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ * topDen x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  rw [upD_compact, lowN_uv, lowD_uv, lowN_uv, lowD_uv, lowN_uv, lowD_uv]
  have h1 : (x₁ - x₃) * (x₁₃ - x₁₂) * (x₂₃ - x) = (x₁ - x₃) * ((x₁₃ - x₁₂) * (x₂₃ - x)) := mul_assoc _ _ _
  rw [h1, upD_factor_step, pathFactor₁]
  have hcore :
      ((((x₁ - x₃) * ((x₁₃ - x₁₂) * (x₂₃ - x))) * ((x - x₁₄) * (x₁₂ - x₂₄) * (x₄ - x₂)) -
        ((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) * ((x - x₁₃) * (x₁₂ - x₂₃) * (x₃ - x₂))) * (x₃₄ - x) +
      ((x₂ - x₃) * ((x₁₃ - x₁₂) * (x₂₃ - x)) * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) +
        (x₂ - x₁) * ((x₁₃ - x₁₂) * (x₂₃ - x)) * ((x - x₁₄) * (x₁₃ - x₃₄) * (x₄ - x₃)) +
        ((x - x₁₃) * (x₁₂ - x₂₃) * (x₃ - x₂)) * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x))) * (x₂₄ - x)) =
      (x₁₂ - x₁₃) * topDen x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
    simp only [topDen]
    ring
  rw [hcore]
  ring

theorem upN_path1 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    upN x₁ x₁₂ x₁₃ x₁₄ (lowN x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowD x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowN x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowD x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowN x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowD x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) =
      pathFactor₁ x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ * topNum x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  rw [upN_compact, lowN_uv, lowD_uv, lowN_uv, lowD_uv, lowN_uv, lowD_uv]
  have h1 : (x₁ - x₃) * (x₁₃ - x₁₂) * (x₂₃ - x) = (x₁ - x₃) * ((x₁₃ - x₁₂) * (x₂₃ - x)) := mul_assoc _ _ _
  rw [h1, upN_factor_step, pathFactor₁]
  have hcore :
      (x₁₃ * ((((x₁ - x₃) * ((x₁₃ - x₁₂) * (x₂₃ - x))) * ((x - x₁₄) * (x₁₂ - x₂₄) * (x₄ - x₂)) -
        ((x₁ - x₄) * (x₁₄ - x₁₂) * (x₂₄ - x)) * ((x - x₁₃) * (x₁₂ - x₂₃) * (x₃ - x₂))) * (x₃₄ - x)) +
      x₁₂ * (((x₂ - x₃) * ((x₁₃ - x₁₂) * (x₂₃ - x)) * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x)) +
        (x₂ - x₁) * ((x₁₃ - x₁₂) * (x₂₃ - x)) * ((x - x₁₄) * (x₁₃ - x₃₄) * (x₄ - x₃)) +
        ((x - x₁₃) * (x₁₂ - x₂₃) * (x₃ - x₂)) * ((x₁ - x₄) * (x₁₄ - x₁₃) * (x₃₄ - x))) * (x₂₄ - x))) =
      (x₁₂ - x₁₃) * topNum x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
    simp only [topNum]
    ring
  rw [hcore]
  ring

end IntegrableSystems.CubeType.SchwarzianBKP
