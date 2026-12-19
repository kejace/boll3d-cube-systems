module

public import IntegrableSystems.Classification.SchwarzianBKP.Defs
import IntegrableSystems.Classification.SchwarzianBKP.Path1

/-!
# Schwarzian BKP: the path through the upper face shifted in direction 3

Derived from `Path1` by the 3-cycle `(1 → 3 → 2 → 1)`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.SchwarzianBKP

variable {K : Type*} [CommRing K]

private theorem lowD_cycle (a b c d e f g : K) :
    lowD a d b c f g e = lowD a b c d e f g := by
  simp only [lowD, S8]; ring

private theorem lowN_cycle (a b c d e f g : K) :
    lowN a d b c f g e = lowN a b c d e f g := by
  simp only [lowN, S8]; ring

private theorem lowD_swap_bc (a b c d e f g : K) :
    lowD a c b d e g f = -lowD a b c d e f g := by
  simp only [lowD, S8]; ring

private theorem lowN_swap_bc (a b c d e f g : K) :
    lowN a c b d e g f = -lowN a b c d e f g := by
  simp only [lowN, S8]; ring

private theorem upD_neg23 (a b c d n1 d1 n2 d2 n3 d3 : K) :
    upD a b c d n1 d1 (-n2) (-d2) (-n3) (-d3) = upD a b c d n1 d1 n2 d2 n3 d3 := by
  simp only [upD, hom3, S8]; ring

private theorem upN_neg23 (a b c d n1 d1 n2 d2 n3 d3 : K) :
    upN a b c d n1 d1 (-n2) (-d2) (-n3) (-d3) = upN a b c d n1 d1 n2 d2 n3 d3 := by
  simp only [upN, hom3, S8]; ring

private theorem topDen_cyc132 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    topDen x x₃ x₁ x₂ x₄ x₁₃ x₂₃ x₃₄ x₁₂ x₁₄ x₂₄ =
      topDen x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  simp only [topDen]; ring

private theorem topNum_cyc132 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    topNum x x₃ x₁ x₂ x₄ x₁₃ x₂₃ x₃₄ x₁₂ x₁₄ x₂₄ =
      topNum x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  simp only [topNum]; ring

theorem upD_path3 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    upD x₃ x₁₃ x₂₃ x₃₄ (lowN x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowD x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowN x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowD x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowN x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) (lowD x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) =
      pathFactor₃ x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ * topDen x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  have h := upD_path1 x x₃ x₁ x₂ x₄ x₁₃ x₂₃ x₃₄ x₁₂ x₁₄ x₂₄
  rw [lowN_cycle x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃, lowD_cycle x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃,
    lowN_swap_bc x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄, lowD_swap_bc x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄,
    lowN_swap_bc x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄, lowD_swap_bc x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄,
    upD_neg23, topDen_cyc132] at h
  rw [h, pathFactor₁, pathFactor₃]
  ring

theorem upN_path3 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    upN x₃ x₁₃ x₂₃ x₃₄ (lowN x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowD x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃) (lowN x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowD x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowN x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) (lowD x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) =
      pathFactor₃ x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ * topNum x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  have h := upN_path1 x x₃ x₁ x₂ x₄ x₁₃ x₂₃ x₃₄ x₁₂ x₁₄ x₂₄
  rw [lowN_cycle x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃, lowD_cycle x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃,
    lowN_swap_bc x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄, lowD_swap_bc x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄,
    lowN_swap_bc x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄, lowD_swap_bc x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄,
    upN_neg23, topNum_cyc132] at h
  rw [h, pathFactor₁, pathFactor₃]
  ring

end IntegrableSystems.CubeType.SchwarzianBKP
