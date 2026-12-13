module

public import IntegrableSystems.Classification.MiwaCube
public import IntegrableSystems.Classification.CubeTypeConsistentOn
public import IntegrableSystems.Classification.CubeTypeCounterexample

/-!
# The discrete BKP equation: generic agreement and four-dimensional consistency

ABS 2003, eq. (76): `τ τᵢⱼₖ - τᵢ τⱼₖ + τⱼ τᵢₖ - τₖ τᵢⱼ = 0`. In the library weight order this
is `miwa 1 (-1) 1 (-1)`, with the same constants on all eight three-faces of the four-cube
(lexicographic face identification). The all-plus form is `miwa 1 1 1 1`.

* `miwa_eightSlopeRegular_iff`: for `c₁ ≠ 0`, eight-slope regularity is base-regularity.
* `miwa_genericAgree_of_bkp`, `tauBKP_genericAgree`: generic agreement over any field.
* `tauBKP_consistentOn`: `Cube.ConsistentOn` on the eight-slope regular domain, any field.
* `miwa_genericAgree_iff`: over an infinite field, for nonzero `c₁, c₂, c₃`, generic agreement
  holds iff `c₂ = c₄` and `c₃ = -c₄`.
* `miwa_allPlus_not_genericAgree`, `miwa_allPlus_not_consistentOn`: the all-plus form fails
  (infinite field, `2 ≠ 0`).
* `tauBKP_top₁` … `tauBKP_top₄`: for `x ≠ 0` and `xᵢ ≠ 0`, the `i`-th top of (76) is
  `(x₁₂ x₃₄ - x₁₃ x₂₄ + x₁₄ x₂₃) / x` (ABS (77) with its last monomial `τ₂₃ τ₃₄` corrected to
  `τ₁₄ τ₂₃`); `tauBKP_top₁_indep`: the top does not depend on the singletons.
* `abs77_printed_fails`: at `abs77Packet` (any field) the datum is regular and agreeing, and
  the printed left side of (77) equals `1`; the printed (77) is a misprint.
* `schwarzianBKP_top_base`, `schwarzianBKP_top_base_ne`: for the Schwarzian BKP polynomial
  (`2 ≠ 0`, `3 ≠ 0`) the packet `sbkpBasePacket x` is regular and agreeing with common top
  `4 - x`, so that top depends on the base.

Scope: the forward test only (the last vertex is solved for); equation (76) with constant
coefficients on all eight faces, and one Schwarzian BKP packet family. No classification of
tetrahedron-type equations, solvability at other vertices or classification of the class N1
is claimed. Not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-- **Regularity of Miwa data is base-regularity**: for `c₁ ≠ 0`, the eight slopes are
`c₁ x` (four lower faces) and `c₁ xᵢ` (upper face `i`). -/
theorem miwa_eightSlopeRegular_iff {c₁ : K} (c₂ c₃ c₄ : K) (hc : c₁ ≠ 0) (v : Initial K) :
    v.EightSlopeRegular (miwa c₁ c₂ c₃ c₄) ↔ BaseRegular v := by
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, miwa_slope, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, BaseRegular,
    Matrix.cons_val_zero, ne_eq, mul_eq_zero, hc, false_or]
  tauto

/-- **Generic agreement of the BKP sign pattern** over any field, witness `x x₁ x₂ x₃ x₄`. -/
theorem miwa_genericAgree_of_bkp (c₁ μ : K) (hc : c₁ ≠ 0) :
    GenericAgree (miwa c₁ μ (-μ) μ) := by
  refine ⟨X 0 * X 1 * X 2 * X 3 * X 4, fun h0 ↦ ?_, fun z hz ↦ ?_⟩
  · have := congrArg (MvPolynomial.eval fun _ ↦ (1 : K)) h0
    simp at this
  · have hb : BaseRegular (initialOfCoords z) := by
      simp only [map_mul, eval_X, ne_eq, mul_eq_zero, not_or] at hz
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hz
      exact ⟨h0, h1, h2, h3, h4⟩
    exact ⟨(miwa_eightSlopeRegular_iff _ _ _ hc _).mpr hb, miwa_agree_of_bkp c₁ μ hc _ hb⟩

/-- **Generic agreement of the discrete BKP equation** (ABS 2003, eq. (76)), any field. -/
theorem tauBKP_genericAgree : GenericAgree (miwa (1 : K) (-1) 1 (-1)) := by
  simpa using miwa_genericAgree_of_bkp (1 : K) (-1) one_ne_zero

/-- **Four-dimensional consistency of the discrete BKP equation** (ABS 2003, eq. (76)) on the
eight-slope regular domain, over any field (forward test). -/
theorem tauBKP_consistentOn :
    Cube.ConsistentOn (cubeEquation (miwa (1 : K) (-1) 1 (-1))) fun _ a ↦
      (Initial.ofCube a).EightSlopeRegular (miwa (1 : K) (-1) 1 (-1)) := by
  intro p a ha
  refine consistentOn_good (miwa_multiAffine _ _ _ _) p a ⟨ha, ?_⟩
  have hb := (miwa_eightSlopeRegular_iff _ _ _ one_ne_zero _).mp ha
  simpa using miwa_agree_of_bkp (1 : K) (-1) one_ne_zero _ hb

/-- **Generic agreement classification of the Miwa family**: over an infinite field, for
nonzero `c₁, c₂, c₃`, generic agreement holds iff `c₂ = c₄` and `c₃ = -c₄`. -/
theorem miwa_genericAgree_iff [Infinite K] {c₁ c₂ c₃ : K} (c₄ : K) (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    GenericAgree (miwa c₁ c₂ c₃ c₄) ↔ c₂ = c₄ ∧ c₃ = -c₄ := by
  constructor
  · intro h
    have hag := fun v hv ↦ agree_of_genericAgree (miwa_multiAffine c₁ c₂ c₃ c₄) h v
      ((miwa_eightSlopeRegular_iff _ _ _ hc₁ v).mpr hv)
    exact (miwa_agree_iff c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃).mp hag
  · rintro ⟨rfl, rfl⟩
    exact miwa_genericAgree_of_bkp c₁ c₂ hc₁

/-- **The all-plus form is not generically agreeing** (infinite field, `2 ≠ 0`). -/
theorem miwa_allPlus_not_genericAgree [Infinite K] (h2 : (2 : K) ≠ 0) :
    ¬ GenericAgree (miwa (1 : K) 1 1 1) := by
  intro h
  have := ((miwa_genericAgree_iff (1 : K) one_ne_zero one_ne_zero one_ne_zero).mp h).2
  apply h2
  linear_combination this

/-- **The all-plus form is not four-dimensionally consistent** on its (nonempty) eight-slope
regular domain (infinite field, `2 ≠ 0`; forward test). -/
theorem miwa_allPlus_not_consistentOn [Infinite K] (h2 : (2 : K) ≠ 0) :
    ¬ Cube.ConsistentOn (cubeEquation (miwa (1 : K) 1 1 1)) fun _ a ↦
      (Initial.ofCube a).EightSlopeRegular (miwa (1 : K) 1 1 1) := by
  intro hc
  refine miwa_allPlus_not_genericAgree h2
    ((genericAgree_iff_consistentOn_regular (miwa_multiAffine _ _ _ _)).mpr ⟨⟨Initial.toCube
      probe₁, ?_⟩, hc⟩)
  rw [Initial.ofCube_toCube]
  exact (miwa_eightSlopeRegular_iff _ _ _ one_ne_zero _).mpr probe₁_regular

/-! ## The top vertex and ABS (77) -/

/-- **The top of τ-dBKP, face 1** (ABS 2003, eq. (77), corrected): for `x ≠ 0`, `x₁ ≠ 0`,
`top₁ = (x₁₂ x₃₄ - x₁₃ x₂₄ + x₁₄ x₂₃) / x`. -/
theorem tauBKP_top₁ (v : Initial K) (h0 : v.x ≠ 0) (h1 : v.x₁ ≠ 0) :
    v.top₁ (miwa (1 : K) (-1) 1 (-1)) = (v.x₁₂ * v.x₃₄ - v.x₁₃ * v.x₂₄ + v.x₁₄ * v.x₂₃) / v.x := by
  simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, miwa_solve, face,
    Matrix.cons_val]
  field_simp
  ring

/-- **The top of τ-dBKP, face 2** (ABS 2003, eq. (77), corrected): for `x ≠ 0`, `x₂ ≠ 0`. -/
theorem tauBKP_top₂ (v : Initial K) (h0 : v.x ≠ 0) (h2 : v.x₂ ≠ 0) :
    v.top₂ (miwa (1 : K) (-1) 1 (-1)) = (v.x₁₂ * v.x₃₄ - v.x₁₃ * v.x₂₄ + v.x₁₄ * v.x₂₃) / v.x := by
  simp only [Initial.top₂, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄, miwa_solve, face,
    Matrix.cons_val]
  field_simp
  ring

/-- **The top of τ-dBKP, face 3** (ABS 2003, eq. (77), corrected): for `x ≠ 0`, `x₃ ≠ 0`. -/
theorem tauBKP_top₃ (v : Initial K) (h0 : v.x ≠ 0) (h3 : v.x₃ ≠ 0) :
    v.top₃ (miwa (1 : K) (-1) 1 (-1)) = (v.x₁₂ * v.x₃₄ - v.x₁₃ * v.x₂₄ + v.x₁₄ * v.x₂₃) / v.x := by
  simp only [Initial.top₃, Initial.faceUpper₃, Initial.x₁₂₃, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, miwa_solve, face,
    Matrix.cons_val]
  field_simp
  ring

/-- **The top of τ-dBKP, face 4** (ABS 2003, eq. (77), corrected): for `x ≠ 0`, `x₄ ≠ 0`. -/
theorem tauBKP_top₄ (v : Initial K) (h0 : v.x ≠ 0) (h4 : v.x₄ ≠ 0) :
    v.top₄ (miwa (1 : K) (-1) 1 (-1)) = (v.x₁₂ * v.x₃₄ - v.x₁₃ * v.x₂₄ + v.x₁₄ * v.x₂₃) / v.x := by
  simp only [Initial.top₄, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, miwa_solve, face,
    Matrix.cons_val]
  field_simp
  ring

/-- **Singleton independence of the τ-dBKP top**: data with the same base and pair values
have the same first top (where `x ≠ 0` and both first singletons are nonzero). -/
theorem tauBKP_top₁_indep (v w : Initial K) (hx : v.x = w.x) (h₁₂ : v.x₁₂ = w.x₁₂)
    (h₁₃ : v.x₁₃ = w.x₁₃) (h₁₄ : v.x₁₄ = w.x₁₄) (h₂₃ : v.x₂₃ = w.x₂₃) (h₂₄ : v.x₂₄ = w.x₂₄)
    (h₃₄ : v.x₃₄ = w.x₃₄) (h0 : v.x ≠ 0) (hv : v.x₁ ≠ 0) (hw : w.x₁ ≠ 0) :
    v.top₁ (miwa (1 : K) (-1) 1 (-1)) = w.top₁ (miwa (1 : K) (-1) 1 (-1)) := by
  rw [tauBKP_top₁ v h0 hv, tauBKP_top₁ w (hx ▸ h0) hw, hx, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄]

/-- The packet refuting the printed ABS (77): base and singletons `1`, `x₁₄ = x₂₃ = 1`,
other pairs `0`. -/
def abs77Packet : Initial K := ⟨1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0⟩

/-- **The printed ABS (77) is false**: at `abs77Packet` (any field) the datum is eight-slope
regular for τ-dBKP, all four tops agree, and the printed left side
`x top₁ - x₁₂ x₃₄ + x₁₃ x₂₄ - x₂₃ x₃₄` equals `1`. -/
theorem abs77_printed_fails :
    (abs77Packet : Initial K).EightSlopeRegular (miwa (1 : K) (-1) 1 (-1)) ∧
      (abs77Packet : Initial K).Agree (miwa (1 : K) (-1) 1 (-1)) ∧
      (abs77Packet : Initial K).x * (abs77Packet : Initial K).top₁ (miwa (1 : K) (-1) 1 (-1)) -
          (abs77Packet : Initial K).x₁₂ * (abs77Packet : Initial K).x₃₄ +
          (abs77Packet : Initial K).x₁₃ * (abs77Packet : Initial K).x₂₄ -
          (abs77Packet : Initial K).x₂₃ * (abs77Packet : Initial K).x₃₄ = 1 := by
  have hb : BaseRegular (abs77Packet : Initial K) := by
    simp [BaseRegular, abs77Packet]
  refine ⟨(miwa_eightSlopeRegular_iff _ _ _ one_ne_zero _).mpr hb, ?_, ?_⟩
  · simpa using miwa_agree_of_bkp (1 : K) (-1) one_ne_zero _ hb
  · rw [tauBKP_top₁ _ one_ne_zero one_ne_zero]
    simp [abs77Packet]

/-- The Schwarzian BKP base packet `(x, 0, 1, 2, 3, 0, 1, 2, 2, 3, 4)`, with free base `x`. -/
def sbkpBasePacket (x : K) : Initial K := ⟨x, 0, 1, 2, 3, 0, 1, 2, 2, 3, 4⟩

private theorem six_ne_zero_of (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (6 : K) ≠ 0 := by
  have : (6 : K) = 2 * 3 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h3

/-- Lower faces of `sbkpBasePacket x`: slopes `(2, 6, 6, 2)`, solves `(2-x, 3-x, 4-x, 5-x)`. -/
private theorem sbkpBasePacket_lower (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : K) :
    slope schwarzianBKP (sbkpBasePacket x).faceLower₁₂₃ = 2 ∧
      slope schwarzianBKP (sbkpBasePacket x).faceLower₁₂₄ = 6 ∧
      slope schwarzianBKP (sbkpBasePacket x).faceLower₁₃₄ = 6 ∧
      slope schwarzianBKP (sbkpBasePacket x).faceLower₂₃₄ = 2 ∧
      (sbkpBasePacket x).x₁₂₃ schwarzianBKP = 2 - x ∧
      (sbkpBasePacket x).x₁₂₄ schwarzianBKP = 3 - x ∧
      (sbkpBasePacket x).x₁₃₄ schwarzianBKP = 4 - x ∧
      (sbkpBasePacket x).x₂₃₄ schwarzianBKP = 5 - x := by
  have h6 := six_ne_zero_of h2 h3
  simp only [sbkpBasePacket, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    solve, slope, schwarzianBKP, face, update]
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> field_simp <;> ring

/-- Upper faces of `sbkpBasePacket x` after the lower solves: slopes `(2, 6, 6, 2)`, all
solves `4 - x`. -/
private theorem sbkpBasePacket_upper (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : K) :
    slope schwarzianBKP (face 0 0 1 2 (2 - x) (3 - x) (4 - x)) = 2 ∧
      solve schwarzianBKP (face 0 0 1 2 (2 - x) (3 - x) (4 - x)) = 4 - x ∧
      slope schwarzianBKP (face 1 0 2 3 (2 - x) (3 - x) (5 - x)) = 6 ∧
      solve schwarzianBKP (face 1 0 2 3 (2 - x) (3 - x) (5 - x)) = 4 - x ∧
      slope schwarzianBKP (face 2 1 2 4 (2 - x) (4 - x) (5 - x)) = 6 ∧
      solve schwarzianBKP (face 2 1 2 4 (2 - x) (4 - x) (5 - x)) = 4 - x ∧
      slope schwarzianBKP (face 3 2 3 4 (3 - x) (4 - x) (5 - x)) = 2 ∧
      solve schwarzianBKP (face 3 2 3 4 (3 - x) (4 - x) (5 - x)) = 4 - x := by
  have h6 := six_ne_zero_of h2 h3
  simp only [solve, slope, schwarzianBKP, face, update]
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> field_simp <;> ring

/-- **The Schwarzian BKP top depends on the base** (`2 ≠ 0`, `3 ≠ 0`): for every `x`, the
packet `sbkpBasePacket x` is eight-slope regular, the four tops agree, and the common top is
`4 - x` (all four tops are `4 - x`). -/
theorem schwarzianBKP_top_base (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : K) :
    (sbkpBasePacket x).EightSlopeRegular schwarzianBKP ∧
      (sbkpBasePacket x).Agree schwarzianBKP ∧
      (sbkpBasePacket x).top₁ schwarzianBKP = 4 - x := by
  have h6 := six_ne_zero_of h2 h3
  obtain ⟨s₁, s₂, s₃, s₄, e₁, e₂, e₃, e₄⟩ := sbkpBasePacket_lower h2 h3 x
  obtain ⟨u₁, t₁, u₂, t₂, u₃, t₃, u₄, t₄⟩ := sbkpBasePacket_upper h2 h3 x
  have hU₁ : (sbkpBasePacket x).faceUpper₁ schwarzianBKP = face 0 0 1 2 (2 - x) (3 - x) (4 - x) := by
    rw [Initial.faceUpper₁, e₁, e₂, e₃]; rfl
  have hU₂ : (sbkpBasePacket x).faceUpper₂ schwarzianBKP = face 1 0 2 3 (2 - x) (3 - x) (5 - x) := by
    rw [Initial.faceUpper₂, e₁, e₂, e₄]; rfl
  have hU₃ : (sbkpBasePacket x).faceUpper₃ schwarzianBKP = face 2 1 2 4 (2 - x) (4 - x) (5 - x) := by
    rw [Initial.faceUpper₃, e₁, e₃, e₄]; rfl
  have hU₄ : (sbkpBasePacket x).faceUpper₄ schwarzianBKP = face 3 2 3 4 (3 - x) (4 - x) (5 - x) := by
    rw [Initial.faceUpper₄, e₂, e₃, e₄]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show slope _ _ ≠ 0; rw [s₁]; exact h2
  · show slope _ _ ≠ 0; rw [s₂]; exact h6
  · show slope _ _ ≠ 0; rw [s₃]; exact h6
  · show slope _ _ ≠ 0; rw [s₄]; exact h2
  · show slope _ _ ≠ 0; rw [hU₁, u₁]; exact h2
  · show slope _ _ ≠ 0; rw [hU₂, u₂]; exact h6
  · show slope _ _ ≠ 0; rw [hU₃, u₃]; exact h6
  · show slope _ _ ≠ 0; rw [hU₄, u₄]; exact h2
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hU₁, hU₂,
      hU₃, hU₄, t₁, t₂, t₃, t₄, and_self]
  · rw [Initial.top₁, hU₁, t₁]

/-- **No base independence for Schwarzian BKP** (`2 ≠ 0`, `3 ≠ 0`): the packets with bases
`0` and `1` differ only in the base, are both regular and agreeing
(`schwarzianBKP_top_base`), and have different first tops. -/
theorem schwarzianBKP_top_base_ne (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (sbkpBasePacket (0 : K)).top₁ schwarzianBKP ≠ (sbkpBasePacket (1 : K)).top₁ schwarzianBKP := by
  rw [(schwarzianBKP_top_base h2 h3 0).2.2, (schwarzianBKP_top_base h2 h3 1).2.2]
  intro h
  exact one_ne_zero (by linear_combination h : (1 : K) = 0)

end IntegrableSystems.CubeType
