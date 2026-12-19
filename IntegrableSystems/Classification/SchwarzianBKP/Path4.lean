module

public import IntegrableSystems.Classification.SchwarzianBKP.Defs
import IntegrableSystems.Classification.SchwarzianBKP.Path1

/-!
# Schwarzian BKP: the path through the upper face shifted in direction 4

Derived from `Path1` by the 4-cycle `(1 → 4 → 3 → 2 → 1)`.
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

private theorem topDen_cyc1432 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    topDen x x₄ x₁ x₂ x₃ x₁₄ x₂₄ x₃₄ x₁₂ x₁₃ x₂₃ =
      -topDen x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  simp only [topDen]; ring

private theorem topNum_cyc1432 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    topNum x x₄ x₁ x₂ x₃ x₁₄ x₂₄ x₃₄ x₁₂ x₁₃ x₂₃ =
      -topNum x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  simp only [topNum]; ring

theorem upD_path4 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    upD x₄ x₁₄ x₂₄ x₃₄ (lowN x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowD x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowN x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowD x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowN x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) (lowD x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) =
      pathFactor₄ x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ * topDen x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  have h := upD_path1 x x₄ x₁ x₂ x₃ x₁₄ x₂₄ x₃₄ x₁₂ x₁₃ x₂₃
  rw [lowN_cycle x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄, lowD_cycle x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄,
    lowN_cycle x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄, lowD_cycle x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄,
    lowN_cycle x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄, lowD_cycle x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄,
    topDen_cyc1432] at h
  rw [h, pathFactor₁, pathFactor₄]
  ring

theorem upN_path4 (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    upN x₄ x₁₄ x₂₄ x₃₄ (lowN x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowD x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (lowN x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowD x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (lowN x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) (lowD x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄) =
      pathFactor₄ x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ * topNum x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ := by
  have h := upN_path1 x x₄ x₁ x₂ x₃ x₁₄ x₂₄ x₃₄ x₁₂ x₁₃ x₂₃
  rw [lowN_cycle x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄, lowD_cycle x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄,
    lowN_cycle x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄, lowD_cycle x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄,
    lowN_cycle x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄, lowD_cycle x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄,
    topNum_cyc1432] at h
  rw [h, pathFactor₁, pathFactor₄]
  ring

end IntegrableSystems.CubeType.SchwarzianBKP
