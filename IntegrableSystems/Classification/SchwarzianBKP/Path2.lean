module

public import IntegrableSystems.Classification.SchwarzianBKP.Defs
import IntegrableSystems.Classification.SchwarzianBKP.Path1

/-!
# Schwarzian BKP: the path through the upper face shifted in direction 2

Derived from `Path1` by the transposition `1 ↔ 2`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.SchwarzianBKP

variable {K : Type*} [CommRing K]

private theorem lowD_swap_bc (a b c d e f g : K) :
    lowD a c b d e g f = -lowD a b c d e f g := by
  simp only [lowD, S8]; ring

private theorem lowN_swap_bc (a b c d e f g : K) :
    lowN a c b d e g f = -lowN a b c d e f g := by
  simp only [lowN, S8]; ring

private theorem upD_neg12 (a b c d n1 d1 n2 d2 n3 d3 : K) :
    upD a b c d (-n1) (-d1) (-n2) (-d2) n3 d3 = upD a b c d n1 d1 n2 d2 n3 d3 := by
  simp only [upD, hom3, S8]; ring

private theorem upN_neg12 (a b c d n1 d1 n2 d2 n3 d3 : K) :
    upN a b c d (-n1) (-d1) (-n2) (-d2) n3 d3 = upN a b c d n1 d1 n2 d2 n3 d3 := by
  simp only [upN, hom3, S8]; ring

private theorem topDen_swap12 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    topDen x x₂ x₁ x₃ x₄ x₁₂ x₂₃ x₂₄ x₁₃ x₁₄ x₃₄ =
      -topDen x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  simp only [topDen]; ring

private theorem topNum_swap12 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    topNum x x₂ x₁ x₃ x₄ x₁₂ x₂₃ x₂₄ x₁₃ x₁₄ x₃₄ =
      -topNum x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  simp only [topNum]; ring

theorem upD_path2 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    upD x₂ x₁₂ x₂₃ x₂₄ (lowN x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowD x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowN x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowD x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowN x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) (lowD x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) =
      pathFactor₂ x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ * topDen x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  have h := upD_path1 x x₂ x₁ x₃ x₄ x₁₂ x₂₃ x₂₄ x₁₃ x₁₄ x₃₄
  rw [lowN_swap_bc x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃, lowD_swap_bc x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃,
    lowN_swap_bc x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄, lowD_swap_bc x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄,
    upD_neg12, topDen_swap12] at h
  rw [h, pathFactor₁, pathFactor₂]
  ring

theorem upN_path2 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    upN x₂ x₁₂ x₂₃ x₂₄ (lowN x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowD x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowN x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowD x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowN x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) (lowD x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) =
      pathFactor₂ x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ * topNum x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  have h := upN_path1 x x₂ x₁ x₃ x₄ x₁₂ x₂₃ x₂₄ x₁₃ x₁₄ x₃₄
  rw [lowN_swap_bc x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃, lowD_swap_bc x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃,
    lowN_swap_bc x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄, lowD_swap_bc x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄,
    upN_neg12, topNum_swap12] at h
  rw [h, pathFactor₁, pathFactor₂]
  ring

end IntegrableSystems.CubeType.SchwarzianBKP
