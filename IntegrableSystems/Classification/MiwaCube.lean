module

public import IntegrableSystems.Classification.CubeTypeTop
public import IntegrableSystems.Classification.CubeTypeCertificates
public import Mathlib.Tactic.NormNum

/-!
# Classification of the four-coefficient Miwa cube equations

The Miwa family is the antipodal-pair ansatz on the three-cube,
`c₁ x x₁₂₃ + c₂ x₁ x₂₃ + c₃ x₂ x₁₃ + c₄ x₃ x₁₂ = 0`,
with the same constant coefficients on all eight three-faces of the four-cube under
the lexicographic face identification (`Fin.insertNth` order). It is not symmetric
under the cube group, so it lies outside the Tsarev–Wolf classification of fully
symmetric multiaffine cube equations.

The slope in the last vertex is `c₁` times the base value of the face, so the regular
domain is `c₁ ≠ 0` together with nonzero base values `x, x₁, x₂, x₃, x₄`.

**Theorem** (`miwa_agree_iff_full`). If `c₁ ≠ 0`, the four computed tops agree for all
regular data if and only if `c₂ = c₄` and `c₃ = -c₄`. Up to the free coefficient `c₁`
this is the bilinear BKP equation `x x₁₂₃ - x₁ x₂₃ + x₂ x₁₃ - x₃ x₁₂ = 0`
(`BKP.consistent`). For `c₁ = 0` there is no regular datum. The earlier
`miwa_agree_iff` assumes in addition `c₂, c₃ ≠ 0`.

Necessity uses exact data points. The first two give the polynomial consequences
`c₂ (c₃ + c₄) = 0` and `c₃ (c₂ + c₃) = 0`; the edge probes `probe₃`, `probe₄` rule out
the remaining patterns `c₁ x x₁₂₃ + c₄ x₃ x₁₂` and `c₁ x x₁₂₃ + c₂ x₁ x₂₃`.

**Generic form** (`miwa_genericAgree_iff_full`). Over an infinite field,
`GenericAgree (miwa c₁ c₂ c₃ c₄)` iff `c₁ ≠ 0`, `c₂ = c₄` and `c₃ = -c₄`; eight-slope
regularity of `miwa` is `c₁ ≠ 0` plus base regularity (`miwa_eightSlopeRegular_iff_full`). It is the three-dimensional analogue of the four-dimensional opposite-vertex
classification in `OppositeVertex4`. Direction-dependent coefficients are not covered.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function

variable {K : Type*} [Field K]

/-- The Miwa polynomial in weight order `(x, x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, x₁₂₃)`. -/
def miwa (c₁ c₂ c₃ c₄ : K) (f : Fin 8 → K) : K :=
  c₁ * f 0 * f 7 + c₂ * f 1 * f 6 + c₃ * f 2 * f 5 + c₄ * f 3 * f 4

theorem miwa_multiAffine (c₁ c₂ c₃ c₄ : K) : MultiAffine (miwa c₁ c₂ c₃ c₄) := by
  intro f i y
  fin_cases i <;> simp [miwa, update] <;> ring

theorem miwa_slope (c₁ c₂ c₃ c₄ : K) (f : Fin 8 → K) :
    slope (miwa c₁ c₂ c₃ c₄) f = c₁ * f 0 := by
  simp [slope, miwa, update]

theorem miwa_solve (c₁ c₂ c₃ c₄ : K) (f : Fin 8 → K) :
    solve (miwa c₁ c₂ c₃ c₄) f = -(c₂ * f 1 * f 6 + c₃ * f 2 * f 5 + c₄ * f 3 * f 4) /
      (c₁ * f 0) := by
  rw [solve, miwa_slope]
  simp [miwa, update]

/-- Regular data: every face base value is nonzero. -/
def BaseRegular (v : Initial K) : Prop :=
  v.x ≠ 0 ∧ v.x₁ ≠ 0 ∧ v.x₂ ≠ 0 ∧ v.x₃ ≠ 0 ∧ v.x₄ ≠ 0

/-- Sufficiency: the BKP sign pattern is consistent on all regular data. -/
theorem miwa_agree_of_bkp (c₁ μ : K) (hc : c₁ ≠ 0) (v : Initial K) (hv : BaseRegular v) :
    v.Agree (miwa c₁ μ (-μ) μ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hv
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, miwa_solve, face]
  simp only [Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- First probe point: bases one, `x₂₄ = x₃₄ = 1`, other weight-two values zero. -/
def probe₁ : Initial K := ⟨1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1⟩

/-- Second probe point: bases one, `x₁₄ = x₂₄ = 1`, other weight-two values zero. -/
def probe₂ : Initial K := ⟨1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0⟩

theorem probe₁_regular : BaseRegular (probe₁ : Initial K) := by
  simp [BaseRegular, probe₁]

theorem probe₂_regular : BaseRegular (probe₂ : Initial K) := by
  simp [BaseRegular, probe₂]

theorem probe₁_tops (c₁ c₂ c₃ c₄ : K) (hc : c₁ ≠ 0) :
    (probe₁ : Initial K).top₁ (miwa c₁ c₂ c₃ c₄) = 0 ∧
      (probe₁ : Initial K).top₄ (miwa c₁ c₂ c₃ c₄) = c₂ * (c₃ + c₄) / c₁ ^ 2 := by
  simp only [Initial.top₁, Initial.top₄, Initial.faceUpper₁, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, miwa_solve, face,
    probe₁, Matrix.cons_val]
  constructor
  · simp
  · field_simp
    ring

theorem probe₂_tops (c₁ c₂ c₃ c₄ : K) (hc : c₁ ≠ 0) :
    (probe₂ : Initial K).top₁ (miwa c₁ c₂ c₃ c₄) = 0 ∧
      (probe₂ : Initial K).top₄ (miwa c₁ c₂ c₃ c₄) = c₃ * (c₂ + c₃) / c₁ ^ 2 := by
  simp only [Initial.top₁, Initial.top₄, Initial.faceUpper₁, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, miwa_solve, face,
    probe₂, Matrix.cons_val]
  constructor
  · simp
  · field_simp
    ring

/-- At the first probe, agreement of the first and fourth tops forces
`c₂ (c₃ + c₄) = 0`. -/
theorem probe₁_consequence (c₁ c₂ c₃ c₄ : K) (hc : c₁ ≠ 0)
    (h : (probe₁ : Initial K).Agree (miwa c₁ c₂ c₃ c₄)) : c₂ * (c₃ + c₄) = 0 := by
  have h14 := h.2.2
  rw [(probe₁_tops c₁ c₂ c₃ c₄ hc).1, (probe₁_tops c₁ c₂ c₃ c₄ hc).2] at h14
  exact (div_eq_zero_iff.mp h14.symm).resolve_right (pow_ne_zero 2 hc)

/-- At the second probe, agreement of the first and fourth tops forces
`c₃ (c₂ + c₃) = 0`. -/
theorem probe₂_consequence (c₁ c₂ c₃ c₄ : K) (hc : c₁ ≠ 0)
    (h : (probe₂ : Initial K).Agree (miwa c₁ c₂ c₃ c₄)) : c₃ * (c₂ + c₃) = 0 := by
  have h14 := h.2.2
  rw [(probe₂_tops c₁ c₂ c₃ c₄ hc).1, (probe₂_tops c₁ c₂ c₃ c₄ hc).2] at h14
  exact (div_eq_zero_iff.mp h14.symm).resolve_right (pow_ne_zero 2 hc)

/-- **Classification of the Miwa family.** For nonzero `c₁, c₂, c₃`, agreement of the
four tops on all regular data holds exactly for the BKP sign pattern. -/
theorem miwa_agree_iff (c₁ c₂ c₃ c₄ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (∀ v : Initial K, BaseRegular v → v.Agree (miwa c₁ c₂ c₃ c₄)) ↔
      c₂ = c₄ ∧ c₃ = -c₄ := by
  constructor
  · intro h
    have e₁ := probe₁_consequence c₁ c₂ c₃ c₄ hc₁ (h _ probe₁_regular)
    have e₂ := probe₂_consequence c₁ c₂ c₃ c₄ hc₁ (h _ probe₂_regular)
    have h34 : c₃ + c₄ = 0 := (mul_eq_zero.mp e₁).resolve_left hc₂
    have h23 : c₂ + c₃ = 0 := (mul_eq_zero.mp e₂).resolve_left hc₃
    exact ⟨by linear_combination h23 - h34, by linear_combination h34⟩
  · rintro ⟨h24, h34⟩ v hv
    rw [h24, h34]
    exact miwa_agree_of_bkp c₁ c₄ hc₁ v hv

/-! ## Edge cases: `c₂ = 0` or `c₃ = 0` -/

/-- Third probe point: all eleven initial values one except `x₃₄ = 2`. -/
def probe₃ : Initial K := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2⟩

/-- Fourth probe point: all eleven initial values one except `x₁₂ = 2`. -/
def probe₄ : Initial K := ⟨1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1⟩

theorem probe₃_regular : BaseRegular (probe₃ : Initial K) := by
  simp [BaseRegular, probe₃]

theorem probe₄_regular : BaseRegular (probe₄ : Initial K) := by
  simp [BaseRegular, probe₄]

/-- Case `c₂ = c₃ = 0`: at the third probe the first and fourth tops are
`c₄² / c₁²` and `2 c₄² / c₁²`. -/
theorem probe₃_tops (c₁ c₄ : K) (hc : c₁ ≠ 0) :
    (probe₃ : Initial K).top₁ (miwa c₁ 0 0 c₄) = c₄ ^ 2 / c₁ ^ 2 ∧
      (probe₃ : Initial K).top₄ (miwa c₁ 0 0 c₄) = 2 * c₄ ^ 2 / c₁ ^ 2 := by
  simp only [Initial.top₁, Initial.top₄, Initial.faceUpper₁, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, miwa_solve, face,
    probe₃, Matrix.cons_val]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Case `c₃ = c₄ = 0`: at the fourth probe the first and fourth tops are
`2 c₂² / c₁²` and `c₂² / c₁²`. -/
theorem probe₄_tops (c₁ c₂ : K) (hc : c₁ ≠ 0) :
    (probe₄ : Initial K).top₁ (miwa c₁ c₂ 0 0) = 2 * c₂ ^ 2 / c₁ ^ 2 ∧
      (probe₄ : Initial K).top₄ (miwa c₁ c₂ 0 0) = c₂ ^ 2 / c₁ ^ 2 := by
  simp only [Initial.top₁, Initial.top₄, Initial.faceUpper₁, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, miwa_solve, face,
    probe₄, Matrix.cons_val]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **Classification of the Miwa family, all edge cases.** For `c₁ ≠ 0`, over any
field, agreement of the four tops on all regular data holds exactly for the BKP sign
pattern; no hypothesis on `c₂, c₃`. -/
theorem miwa_agree_iff_full (c₁ c₂ c₃ c₄ : K) (hc₁ : c₁ ≠ 0) :
    (∀ v : Initial K, BaseRegular v → v.Agree (miwa c₁ c₂ c₃ c₄)) ↔
      c₂ = c₄ ∧ c₃ = -c₄ := by
  constructor
  · intro h
    have e₁ := probe₁_consequence c₁ c₂ c₃ c₄ hc₁ (h _ probe₁_regular)
    have e₂ := probe₂_consequence c₁ c₂ c₃ c₄ hc₁ (h _ probe₂_regular)
    by_cases hc₂ : c₂ = 0
    · subst hc₂
      have hc₃ : c₃ = 0 := by
        have : c₃ ^ 2 = 0 := by linear_combination e₂
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      subst hc₃
      by_cases hc₄ : c₄ = 0
      · subst hc₄; simp
      · exfalso
        have h14 := (h _ probe₃_regular).2.2
        rw [(probe₃_tops c₁ c₄ hc₁).1, (probe₃_tops c₁ c₄ hc₁).2] at h14
        have hne : c₄ ^ 2 / c₁ ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hc₄) (pow_ne_zero 2 hc₁)
        exact hne (by linear_combination -h14)
    · by_cases hc₃ : c₃ = 0
      · subst hc₃
        have hc₄ : c₄ = 0 := by
          have : c₂ * c₄ = 0 := by linear_combination e₁
          exact (mul_eq_zero.mp this).resolve_left hc₂
        subst hc₄
        exfalso
        have h14 := (h _ probe₄_regular).2.2
        rw [(probe₄_tops c₁ c₂ hc₁).1, (probe₄_tops c₁ c₂ hc₁).2] at h14
        have hne : c₂ ^ 2 / c₁ ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hc₂) (pow_ne_zero 2 hc₁)
        exact hne (by linear_combination h14)
      · exact (miwa_agree_iff c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃).mp h
  · rintro ⟨h24, h34⟩ v hv
    rw [h24, h34]
    exact miwa_agree_of_bkp c₁ c₄ hc₁ v hv

/-! ## Generic agreement of the Miwa family -/

/-- Every face slope of `miwa` is `c₁` times the face base, so eight-slope regularity
is `c₁ ≠ 0` together with base regularity. -/
theorem miwa_eightSlopeRegular_iff_full (c₁ c₂ c₃ c₄ : K) (v : Initial K) :
    v.EightSlopeRegular (miwa c₁ c₂ c₃ c₄) ↔ c₁ ≠ 0 ∧ BaseRegular v := by
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, miwa_slope, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, Matrix.cons_val_zero,
    BaseRegular, ne_eq, mul_eq_zero, not_or]
  tauto

/-- **Generic agreement of the Miwa family.** Over an infinite field, the tops of
`miwa c₁ c₂ c₃ c₄` agree on a nonempty principal open subset of the eight-slope regular
domain iff `c₁ ≠ 0` and the coefficients follow the BKP sign pattern. -/
theorem miwa_genericAgree_iff_full [Infinite K] (c₁ c₂ c₃ c₄ : K) :
    GenericAgree (miwa c₁ c₂ c₃ c₄) ↔ c₁ ≠ 0 ∧ c₂ = c₄ ∧ c₃ = -c₄ := by
  have hQ := miwa_multiAffine c₁ c₂ c₃ c₄
  constructor
  · intro h
    have hG := ((genericAgree_iff hQ).mp h).1
    obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hG
    have hc₁ := ((miwa_eightSlopeRegular_iff_full c₁ c₂ c₃ c₄ _).mp
      ((eval_regPoly_ne_zero_iff hQ z₀).mp hz₀)).1
    refine ⟨hc₁, (miwa_agree_iff_full c₁ c₂ c₃ c₄ hc₁).mp fun v hv ↦ ?_⟩
    obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
    let z : Fin 11 → K := ![x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄]
    have hv' : initialOfCoords z = ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := rfl
    rw [← hv'] at hv ⊢
    have hz : MvPolynomial.eval z (regPoly (miwa c₁ c₂ c₃ c₄)) ≠ 0 :=
      (eval_regPoly_ne_zero_iff hQ z).mpr
        ((miwa_eightSlopeRegular_iff_full c₁ c₂ c₃ c₄ _).mpr ⟨hc₁, hv⟩)
    exact (agree_iff_cross_eval hQ hz).mpr (cross_eval_eq_zero_of_genericAgree hQ h z)
  · rintro ⟨hc₁, h24, h34⟩
    refine ⟨regPoly (miwa c₁ c₂ c₃ c₄), ?_, fun z hz ↦ ?_⟩
    · rw [← exists_eval_ne_zero_iff]
      refine ⟨fun _ ↦ 1, (eval_regPoly_ne_zero_iff hQ _).mpr
        ((miwa_eightSlopeRegular_iff_full c₁ c₂ c₃ c₄ _).mpr ⟨hc₁, ?_⟩)⟩
      simp [BaseRegular, initialOfCoords]
    · have hr := (eval_regPoly_ne_zero_iff hQ z).mp hz
      have hb := ((miwa_eightSlopeRegular_iff_full c₁ c₂ c₃ c₄ _).mp hr).2
      refine ⟨hr, ?_⟩
      rw [h24, h34]
      exact miwa_agree_of_bkp c₁ c₄ hc₁ _ hb

end IntegrableSystems.CubeType
