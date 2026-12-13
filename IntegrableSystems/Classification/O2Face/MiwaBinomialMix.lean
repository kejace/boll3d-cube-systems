module

public import IntegrableSystems.Classification.O2Face.FaceBinomial
public import IntegrableSystems.Classification.O2Face.FaceMiwa8

/-!
# The eleven-coordinate Miwa–binomial chart

The slots are `0,1,2,3,12,13,23,123`, as in `face`. The two facets
normal to direction 4 carry the same arbitrary antipodal bilinear form.
The other six carry `B₁₂₃₇(1)`. No relation among the four Miwa
coefficients is needed. Only its leading coefficient must be nonzero
when using the rational solver.

The conceptual proof is multiplicative: the six transverse binomials
say that the ratios of corresponding layer coordinates have vanishing
square minors. Such ratios are a product of three directional factors
and one common factor. Their products on antipodal pairs are therefore
equal. All four terms of the Miwa form acquire the same factor, so its
vanishing is preserved. The chart theorem below also checks the actual
four rational solves used by `FaceDefs`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function MvPolynomial IntegrableSystems.CubeType
open IntegrableSystems.CubeType.QuarticBinomials
open IntegrableSystems.CubeType.O2Param

noncomputable section

variable {K : Type*} [Field K]

/-- The six square minors of a three-cube in weight-ordered slots. -/
def GaugeSquares (t : Fin 8 → K) : Prop :=
  t 0 * t 4 = t 1 * t 2 ∧ t 0 * t 5 = t 1 * t 3 ∧
  t 0 * t 6 = t 2 * t 3 ∧ t 3 * t 7 = t 5 * t 6 ∧
  t 2 * t 7 = t 4 * t 6 ∧ t 1 * t 7 = t 4 * t 5

/-- Products on all four antipodal pairs coincide. -/
def AntipodalRatios (t : Fin 8 → K) : Prop :=
  t 1 * t 6 = t 0 * t 7 ∧ t 2 * t 5 = t 0 * t 7 ∧
  t 3 * t 4 = t 0 * t 7

/-- The unique multiplicative extension of the four initial ratios. -/
def gaugeExtension (s p q r : K) : Fin 8 → K :=
  ![s, p, q, r, p * q / s, p * r / s, q * r / s, p * q * r / s ^ 2]

theorem gaugeExtension_squares (s p q r : K) (hs : s ≠ 0) :
    GaugeSquares (gaugeExtension s p q r) := by
  dsimp [GaugeSquares, gaugeExtension]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

/-- Exact ratio characterization, with no choice of roots or characteristic restriction. -/
theorem gaugeSquares_iff_extension (t : Fin 8 → K) (h0 : t 0 ≠ 0) (h1 : t 1 ≠ 0) :
    GaugeSquares t ↔ t = gaugeExtension (t 0) (t 1) (t 2) (t 3) := by
  constructor
  · rintro ⟨h4, h5, h6, _, _, h7⟩
    have e4 : t 4 = t 1 * t 2 / t 0 := (eq_div_iff h0).2 (by simpa [mul_comm] using h4)
    have e5 : t 5 = t 1 * t 3 / t 0 := (eq_div_iff h0).2 (by simpa [mul_comm] using h5)
    have e6 : t 6 = t 2 * t 3 / t 0 := (eq_div_iff h0).2 (by simpa [mul_comm] using h6)
    have e7 : t 7 = t 1 * t 2 * t 3 / t 0 ^ 2 := by
      calc
        t 7 = t 4 * t 5 / t 1 := (eq_div_iff h1).2 (by simpa [mul_comm] using h7)
        _ = _ := by rw [e4, e5]; field_simp
    funext i
    fin_cases i <;> simp [gaugeExtension, e4, e5, e6, e7]
  · intro h
    rw [h]
    exact gaugeExtension_squares _ _ _ _ h0

theorem gaugeSquares_antipodal {t : Fin 8 → K} (h : GaugeSquares t)
    (h0 : t 0 ≠ 0) (h1 : t 1 ≠ 0) : AntipodalRatios t := by
  rw [(gaugeSquares_iff_extension t h0 h1).1 h]
  dsimp [AntipodalRatios, gaugeExtension]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- Every antipodal bilinear form transforms by one common multiplier. -/
theorem miwa_gauge_identity (a b c d : K) (x t : Fin 8 → K)
    (h : AntipodalRatios t) :
    miwa a b c d (fun i ↦ t i * x i) = (t 0 * t 7) * miwa a b c d x := by
  obtain ⟨h1, h2, h3⟩ := h
  calc
    _ = a * (t 0 * t 7) * (x 0 * x 7) + b * (t 1 * t 6) * (x 1 * x 6) +
        c * (t 2 * t 5) * (x 2 * x 5) + d * (t 3 * t 4) * (x 3 * x 4) := by
      dsimp [miwa]; ring
    _ = _ := by rw [h1, h2, h3]; dsimp [miwa]; ring

/-- The ratio criterion implies preservation of an arbitrary fixed Miwa equation. -/
theorem miwa_top_of_gaugeSquares (a b c d : K) (x y : Fin 8 → K)
    (hx : ∀ i, x i ≠ 0) (ht : GaugeSquares (fun i ↦ y i / x i))
    (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) (hM : miwa a b c d x = 0) :
    miwa a b c d y = 0 := by
  have h := miwa_gauge_identity a b c d x (fun i ↦ y i / x i)
    (gaugeSquares_antipodal ht (div_ne_zero hy0 (hx 0)) (div_ne_zero hy1 (hx 1)))
  simpa [div_mul_cancel₀ _ (hx _), hM] using h

/-- A transverse `B₁₂₃₇(1)` is exactly a square minor of layer ratios. -/
theorem binomial_ratio_square (x0 x1 x2 x12 y0 y1 y2 y12 : K)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h12 : x12 ≠ 0) :
    y0 / x0 * (y12 / x12) = y1 / x1 * (y2 / x2) ↔
      x0 * x12 * y1 * y2 = x1 * x2 * y0 * y12 := by
  field_simp
  constructor <;> intro h <;> linear_combination -h

/-- The `MBBB` placement, in lower-face order `123,124,134,234`. -/
def miwaBinomialSystem (a b c d : K) : Face8System K :=
  face4System ![miwa a b c d, evalP (binomialPoly 15 1),
    evalP (binomialPoly 15 1), evalP (binomialPoly 15 1)]

private theorem bin15_eval (f : Fin 8 → K) :
    evalP (binomialPoly 15 (1 : K)) f =
      f 1 * f 2 * f 3 * f 7 - f 0 * f 4 * f 5 * f 6 := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]
  ring

private theorem bin15_slope (f : Fin 8 → K) :
    slope (evalP (binomialPoly 15 (1 : K))) f = f 1 * f 2 * f 3 := by
  simp [slope, bin15_eval, update]

private theorem bin15_solve (f : Fin 8 → K) :
    solve (evalP (binomialPoly 15 (1 : K))) f =
      f 0 * f 4 * f 5 * f 6 / (f 1 * f 2 * f 3) := by
  rw [solve, bin15_slope, bin15_eval]
  simp [update]

/-- All eleven initial coordinates are independent, subject only to open guards.
The weight-two guards are needed by the upper binomial slopes. -/
def MiwaBinomialRegular (a : K) (v : Initial K) : Prop :=
  a ≠ 0 ∧ v.x ≠ 0 ∧ v.x₁ ≠ 0 ∧ v.x₂ ≠ 0 ∧ v.x₃ ≠ 0 ∧ v.x₄ ≠ 0 ∧
  v.x₁₂ ≠ 0 ∧ v.x₁₃ ≠ 0 ∧ v.x₁₄ ≠ 0 ∧ v.x₂₃ ≠ 0 ∧ v.x₂₄ ≠ 0 ∧ v.x₃₄ ≠ 0

/-- The closed top formula, with `x₁₂₃` computed on the bottom Miwa facet. -/
def miwaBinomialTop (a b c d : K) (v : Initial K) : K :=
  solve (miwa a b c d) v.faceLower₁₂₃ * v.x ^ 2 * v.x₁₄ * v.x₂₄ * v.x₃₄ /
    (v.x₁ * v.x₂ * v.x₃ * v.x₄ ^ 2)

/-- All four actual rational upper solves equal the advertised closed formula. -/
theorem miwaBinomial_all_tops (a b c d : K) (v : Initial K)
    (hv : MiwaBinomialRegular a v) (i : Fin 4) :
    v.topS (miwaBinomialSystem a b c d) i = miwaBinomialTop a b c d v := by
  obtain ⟨ha, h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := hv
  fin_cases i <;>
    simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, miwaBinomialSystem, face4System, oppFace, face,
      miwa_solve, bin15_solve, miwaBinomialTop] <;>
    field_simp

theorem miwaBinomial_regular (a b c d : K) (v : Initial K)
    (hv : MiwaBinomialRegular a v) :
    v.EightSlopeRegularS (miwaBinomialSystem a b c d) := by
  obtain ⟨ha, h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := hv
  constructor
  · intro i
    fin_cases i <;>
      simp [miwaBinomialSystem, face4System, Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face,
        miwa_slope, bin15_slope, ha, h0, h1, h2, h3, h4]
  · intro i
    fin_cases i <;>
      simp [miwaBinomialSystem, face4System, oppFace, Initial.upperFaceS,
        face, miwa_slope, bin15_slope, ha, h4, h12, h13, h14, h23, h24, h34]

theorem miwaBinomial_agree (a b c d : K) (v : Initial K)
    (hv : MiwaBinomialRegular a v) : v.AgreeS (miwaBinomialSystem a b c d) := by
  unfold Initial.AgreeS
  simp only [miwaBinomial_all_tops a b c d v hv, and_self]

/-- A nonempty principal open chart, over any field, in the repository's
`GenericAgreeS` sense. Its eleven coordinates are freely chosen. -/
theorem miwaBinomial_genericAgreeS (a b c d : K) (ha : a ≠ 0) :
    GenericAgreeS (miwaBinomialSystem a b c d) := by
  classical
  refine ⟨∏ k : Fin 11, X k, Finset.prod_ne_zero_iff.mpr (fun k _ ↦ X_ne_zero k), ?_⟩
  intro z hz
  have h : ∀ k, z k ≠ 0 := by
    rw [map_prod] at hz
    intro k
    simpa only [eval_X] using Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ k)
  have hv : MiwaBinomialRegular a (initialOfCoords z) :=
    ⟨ha, h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10⟩
  exact ⟨miwaBinomial_regular a b c d _ hv, miwaBinomial_agree a b c d _ hv⟩

/-- The top Miwa polynomial vanishes on the configuration filled by all four solves. -/
theorem miwaBinomial_top_miwa (a b c d : K) (v : Initial K)
    (hv : MiwaBinomialRegular a v) :
    miwa a b c d (update (v.upperFaceS (miwaBinomialSystem a b c d) 3) 7
      (miwaBinomialTop a b c d v)) = 0 := by
  rw [← miwaBinomial_all_tops a b c d v hv 3]
  have hr := (miwaBinomial_regular a b c d v hv).2 3
  exact (solve_spec (miwa_multiAffine a b c d) _ hr _).2 rfl

/-- The two completed layers of the solved four-cube. -/
def miwaBinomialBottomLayer (a b c d : K) (v : Initial K) : Fin 8 → K :=
  update v.faceLower₁₂₃ 7 (solve (miwa a b c d) v.faceLower₁₂₃)
def miwaBinomialTopLayer (a b c d : K) (v : Initial K) : Fin 8 → K :=
  update (v.upperFaceS (miwaBinomialSystem a b c d) 3) 7 (miwaBinomialTop a b c d v)

/-- On the nonzero layer chart, the actual solved ratios have rank one. -/
theorem miwaBinomial_layer_ratio (a b c d : K) (v : Initial K)
    (hv : MiwaBinomialRegular a v)
    (h123 : solve (miwa a b c d) v.faceLower₁₂₃ ≠ 0) :
    (fun i ↦ miwaBinomialTopLayer a b c d v i / miwaBinomialBottomLayer a b c d v i) =
      gaugeExtension (v.x₄ / v.x) (v.x₁₄ / v.x₁) (v.x₂₄ / v.x₂) (v.x₃₄ / v.x₃) := by
  obtain ⟨ha, h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := hv
  funext i
  fin_cases i <;>
    simp [miwaBinomialTopLayer, miwaBinomialBottomLayer, miwaBinomialTop,
      gaugeExtension, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, miwaBinomialSystem, face4System, face, update, bin15_solve] <;>
    field_simp
  exact div_self h123

/-- All six square identities hold for the ratios of the completed layers. -/
theorem miwaBinomial_layer_squares (a b c d : K) (v : Initial K)
    (hv : MiwaBinomialRegular a v)
    (h123 : solve (miwa a b c d) v.faceLower₁₂₃ ≠ 0) :
    GaugeSquares (fun i ↦ miwaBinomialTopLayer a b c d v i /
      miwaBinomialBottomLayer a b c d v i) := by
  rw [miwaBinomial_layer_ratio a b c d v hv h123]
  exact gaugeExtension_squares _ _ _ _ (div_ne_zero hv.2.2.2.2.2.1 hv.2.1)

/-- The original `M₁,₋₁` witness: coefficients `(1,-1,1,-1)`. -/
theorem miwaBinomial_M_one_neg_one (v : Initial K)
    (hv : MiwaBinomialRegular (1 : K) v) :
    v.AgreeS (miwaBinomialSystem 1 (-1) 1 (-1)) ∧
      miwa 1 (-1) 1 (-1)
        (update (v.upperFaceS (miwaBinomialSystem 1 (-1) 1 (-1)) 3) 7
          (miwaBinomialTop 1 (-1) 1 (-1) v)) = 0 :=
  ⟨miwaBinomial_agree _ _ _ _ v hv, miwaBinomial_top_miwa _ _ _ _ v hv⟩

end

end IntegrableSystems.CubeType.O2Face
