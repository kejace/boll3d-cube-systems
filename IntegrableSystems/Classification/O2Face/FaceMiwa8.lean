module

public import IntegrableSystems.Classification.O2Face.FaceDefs
public import IntegrableSystems.Classification.O2Param.ParamMiwa

/-!
# O2-F: Complete 8-Face Non-Autonomous Miwa / Bilinear Classification

Extends `O2Param.ParamMiwa` (4 opposite-equal faces, 15 bilinear equations, 7-dimensional cocycle
torus) to ALL **8 independent faces** of the 4-cube (`miwa8FaceSystem aL bL cL aU bU cU`, placing
`miwa 1 (aL ℓ) (bL ℓ) (cL ℓ)` on lower face `ℓ` and `miwa 1 (aU i) (bU i) (cU i)` on upper face
`i`):

## Main unconditional results (ZERO `sorry`, ZERO `native_decide`, standard axioms only)

* `Miwa21Eqs`: the exact system of **21 bilinear equations** governing 4-cube consistency of
  `miwa8FaceSystem aL bL cL aU bU cU`.
* `miwa8FaceSystem_genericAgreeS_of_eqs`: sufficiency over **any** field `K`.
* `miwa8FaceSystem_eqs_of_genericAgreeS` & `miwa8FaceSystem_genericAgreeS_iff`: over **any**
  infinite field `K`, `GenericAgreeS (miwa8FaceSystem aL bL cL aU bU cU) ↔ Miwa21Eqs aL bL cL aU bU cU`.
* `Miwa8Cocycle`: the exact **10-dimensional cocycle + weight-1 vertex-gauge factorization**:
  - Lower face `ℓ` with triple `(i, j, k)`:
    `(aL ℓ, bL ℓ, cL ℓ) = (μL u_i φ_{ij} φ_{ik}, -μL u_j φ_{ij} φ_{jk}, μL u_k φ_{ik} φ_{jk})`,
  - Upper face `m` with triple `(i, j, k)`:
    `(aU m, bU m, cU m) = (μU u_m⁻¹ φ_{ij} φ_{ik}, -μU u_m⁻¹ φ_{ij} φ_{jk}, μU u_m⁻¹ φ_{ik} φ_{jk})`,
  for nonzero `μL, μU, u₀, u₁, u₂, u₃, φ₀₁, φ₀₂, φ₀₃, φ₁₂, φ₁₃, φ₂₃ : K`.
* **`miwa21Eqs_nonzero_iff_cocycle`** & **`miwa8FaceSystem_nonzero_iff_cocycle`**: exact iff
  characterization on the nonzero torus over **any** field `K` (resp. any infinite field `K`),
  requiring NO algebraic closure!
* **Pure 8-face phenomenon (`miwa8FaceSystem_twoModuli_genericAgreeS`)**: placing `miwa 1 rL (-rL) rL`
  on all 4 lower faces and `miwa 1 rU (-rU) rU` on all 4 upper faces satisfies `GenericAgreeS` for
  **completely independent** `rL, rU : K`!
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function MvPolynomial IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param

section Field

variable {K : Type*} [Field K]

/-! ## 8-face Miwa system and regularity -/

/-- The 8-face non-autonomous Miwa system placing `miwa 1 (aL ℓ) (bL ℓ) (cL ℓ)` on lower face `ℓ`
and `miwa 1 (aU i) (bU i) (cU i)` on upper face `i`. -/
def miwa8FaceSystem (aL bL cL aU bU cU : Fin 4 → K) : Face8System K where
  lower ℓ := miwa 1 (aL ℓ) (bL ℓ) (cL ℓ)
  upper i := miwa 1 (aU i) (bU i) (cU i)

theorem miwa8FaceSystem_multiAffine (aL bL cL aU bU cU : Fin 4 → K) :
    (miwa8FaceSystem aL bL cL aU bU cU).MultiAffine :=
  ⟨fun _ ↦ miwa_multiAffine _ _ _ _, fun _ ↦ miwa_multiAffine _ _ _ _⟩

/-- Eight-slope regularity of `miwa8FaceSystem` is equivalent to `BaseRegular v`. -/
theorem miwa8FaceSystem_eightSlopeRegularS_iff (aL bL cL aU bU cU : Fin 4 → K) (v : Initial K) :
    v.EightSlopeRegularS (miwa8FaceSystem aL bL cL aU bU cU) ↔ BaseRegular v := by
  simp only [Initial.EightSlopeRegularS, miwa8FaceSystem, miwa_slope, one_mul, BaseRegular]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨hl 0, hu 0, hu 1, hu 2, hu 3⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ <;> simpa [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
    · fin_cases i <;> simpa [Initial.upperFaceS, face]

/-! ## Exact 21-equation classification -/

/-- The exact system of 21 bilinear equations governing 4-cube consistency of `miwa8FaceSystem`. -/
def Miwa21Eqs (aL bL cL aU bU cU : Fin 4 → K) : Prop :=
  (aL 0 * cU 1 + aL 1 * bU 1 = 0) ∧
  (aL 2 * aU 0 - aL 3 * aU 1 = 0) ∧
  (aL 1 * bU 0 - bL 0 * cU 1 = 0) ∧
  (aL 0 * cU 0 - bL 1 * bU 1 = 0) ∧
  (aU 1 * bL 3 + cL 0 * cU 1 = 0) ∧
  (aU 1 * cL 3 + bU 1 * cL 1 = 0) ∧
  (bL 0 * cU 0 + bL 1 * bU 0 = 0) ∧
  (aU 0 * bL 2 + cL 0 * cU 0 = 0) ∧
  (aU 0 * cL 2 + bU 0 * cL 1 = 0) ∧
  (aL 0 * cU 2 + aL 2 * bU 2 = 0) ∧
  (aL 3 * aU 2 + bL 0 * cU 2 = 0) ∧
  (aL 2 * aU 0 - cL 0 * cU 2 = 0) ∧
  (aL 1 * bU 0 - aU 2 * bL 3 = 0) ∧
  (aL 0 * cU 0 - bL 2 * bU 2 = 0) ∧
  (aU 2 * cL 3 + bU 2 * cL 2 = 0) ∧
  (aL 1 * cU 3 + aL 2 * bU 3 = 0) ∧
  (aL 3 * aU 3 + bL 1 * cU 3 = 0) ∧
  (aU 3 * bL 3 + bL 2 * bU 3 = 0) ∧
  (aL 2 * aU 0 - cL 1 * cU 3 = 0) ∧
  (aL 1 * bU 0 - bU 3 * cL 2 = 0) ∧
  (aL 0 * cU 0 - aU 3 * cL 3 = 0)

/-- Pointwise agreement on `BaseRegular` data from the 21 bilinear equations (any field). -/
theorem miwa8FaceSystem_agreeS_of_eqs {aL bL cL aU bU cU : Fin 4 → K}
    (h : Miwa21Eqs aL bL cL aU bU cU) (v : Initial K) (hv : BaseRegular v) :
    v.AgreeS (miwa8FaceSystem aL bL cL aU bU cU) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
    e19, e20, e21⟩ := h
  obtain ⟨h0, h1, h2, h3, h4⟩ := hv
  obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
  simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
    Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, miwa8FaceSystem, miwa_solve, face, Matrix.cons_val, one_mul]
    at h0 h1 h2 h3 h4 ⊢
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination
      (-x₁ ^ 2 * x₂₃ * x₂₄) * e1 + (x₁ * x₁₂ * x₂ * x₃₄) * e2 +
      (x₁ * x₁₃ * x₂ * x₂₄) * e3 + (x₁ * x₁₄ * x₂ * x₂₃) * e4 +
      (-x₁ * x₁₂ * x₂₄ * x₃) * e5 + (-x₁ * x₁₂ * x₂₃ * x₄) * e6 +
      (x₁₃ * x₁₄ * x₂ ^ 2) * e7 + (x₁₂ * x₁₄ * x₂ * x₃) * e8 +
      (x₁₂ * x₁₃ * x₂ * x₄) * e9
  · field_simp
    linear_combination
      (-x₁ ^ 2 * x₂₃ * x₃₄) * e10 + (-x₁ * x₁₃ * x₂ * x₃₄) * e11 +
      (x₁ * x₁₂ * x₃ * x₃₄) * e12 + (x₁ * x₁₃ * x₂₄ * x₃) * e13 +
      (x₁ * x₁₄ * x₂₃ * x₃) * e14 + (-x₁ * x₁₃ * x₂₃ * x₄) * e15 +
      (x₁₃ * x₁₄ * x₂ * x₃) * e7 + (x₁₂ * x₁₄ * x₃ ^ 2) * e8 +
      (x₁₂ * x₁₃ * x₃ * x₄) * e9
  · field_simp
    linear_combination
      (-x₁ ^ 2 * x₂₄ * x₃₄) * e16 + (-x₁ * x₁₄ * x₂ * x₃₄) * e17 +
      (-x₁ * x₁₄ * x₂₄ * x₃) * e18 + (x₁ * x₁₂ * x₃₄ * x₄) * e19 +
      (x₁ * x₁₃ * x₂₄ * x₄) * e20 + (x₁ * x₁₄ * x₂₃ * x₄) * e21 +
      (x₁₃ * x₁₄ * x₂ * x₄) * e7 + (x₁₂ * x₁₄ * x₃ * x₄) * e8 +
      (x₁₂ * x₁₃ * x₄ ^ 2) * e9

/-- **Sufficiency** (over any field `K`): `Miwa21Eqs` implies `GenericAgreeS`. -/
theorem miwa8FaceSystem_genericAgreeS_of_eqs {aL bL cL aU bU cU : Fin 4 → K}
    (h : Miwa21Eqs aL bL cL aU bU cU) :
    GenericAgreeS (miwa8FaceSystem aL bL cL aU bU cU) := by
  refine ⟨X 0 * X 1 * X 2 * X 3 * X 4, ?_, fun z hz ↦ ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
    simp at this
  · simp only [map_mul, eval_X, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hz
    have hb : BaseRegular (initialOfCoords z) := ⟨h0, h1, h2, h3, h4⟩
    exact ⟨(miwa8FaceSystem_eightSlopeRegularS_iff aL bL cL aU bU cU _).mpr hb,
      miwa8FaceSystem_agreeS_of_eqs h _ hb⟩

private def w2Probe8 (p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄ : K) : Initial K :=
  ⟨1, 1, 1, 1, 1, p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄⟩

private theorem miwa8FaceSystem_agreeS_of_genericAgreeS [Infinite K]
    {aL bL cL aU bU cU : Fin 4 → K} (h : GenericAgreeS (miwa8FaceSystem aL bL cL aU bU cU))
    (v : Initial K) (hv : BaseRegular v) : v.AgreeS (miwa8FaceSystem aL bL cL aU bU cU) := by
  by_contra hne
  exact not_genericAgreeS_of_regular_disagree (miwa8FaceSystem_multiAffine aL bL cL aU bU cU) v
    ((miwa8FaceSystem_eightSlopeRegularS_iff aL bL cL aU bU cU v).mpr hv) hne h

/-- **Necessity** (over any infinite field `K`): `GenericAgreeS (miwa8FaceSystem ...)` implies
all 21 bilinear equations, each isolated by a sparse pair probe. -/
theorem miwa8FaceSystem_eqs_of_genericAgreeS [Infinite K] {aL bL cL aU bU cU : Fin 4 → K}
    (h : GenericAgreeS (miwa8FaceSystem aL bL cL aU bU cU)) :
    Miwa21Eqs aL bL cL aU bU cU := by
  have probe : ∀ p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄ : K,
      (w2Probe8 p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄).AgreeS (miwa8FaceSystem aL bL cL aU bU cU) :=
    fun p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄ ↦
      miwa8FaceSystem_agreeS_of_genericAgreeS h _ (by simp [BaseRegular, w2Probe8])
  have h1 := (probe 0 0 0 1 1 0).1
  have h2 := (probe 1 0 0 0 0 1).1
  have h3 := (probe 0 1 0 0 1 0).1
  have h4 := (probe 0 0 1 1 0 0).1
  have h5 := (probe 1 0 0 0 1 0).1
  have h6 := (probe 1 0 0 1 0 0).1
  have h7 := (probe 0 1 1 0 0 0).1
  have h8 := (probe 1 0 1 0 0 0).1
  have h9 := (probe 1 1 0 0 0 0).1
  have h10 := (probe 0 0 0 1 0 1).2.1
  have h11 := (probe 0 1 0 0 0 1).2.1
  have h12 := (probe 1 0 0 0 0 1).2.1
  have h13 := (probe 0 1 0 0 1 0).2.1
  have h14 := (probe 0 0 1 1 0 0).2.1
  have h15 := (probe 0 1 0 1 0 0).2.1
  have h16 := (probe 0 0 0 0 1 1).2.2
  have h17 := (probe 0 0 1 0 0 1).2.2
  have h18 := (probe 0 0 1 0 1 0).2.2
  have h19 := (probe 1 0 0 0 0 1).2.2
  have h20 := (probe 0 1 0 0 1 0).2.2
  have h21 := (probe 0 0 1 1 0 0).2.2
  simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    miwa8FaceSystem, miwa_solve, face, w2Probe8, Matrix.cons_val]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination -h5
  · linear_combination -h6
  · linear_combination h7
  · linear_combination h8
  · linear_combination h9
  · linear_combination -h10
  · linear_combination -h11
  · linear_combination h12
  · linear_combination h13
  · linear_combination h14
  · linear_combination -h15
  · linear_combination -h16
  · linear_combination -h17
  · linear_combination -h18
  · linear_combination h19
  · linear_combination h20
  · linear_combination h21

/-- **Exact 21-equation classification of 8-face Miwa systems** (any infinite field). -/
theorem miwa8FaceSystem_genericAgreeS_iff [Infinite K] (aL bL cL aU bU cU : Fin 4 → K) :
    GenericAgreeS (miwa8FaceSystem aL bL cL aU bU cU) ↔ Miwa21Eqs aL bL cL aU bU cU :=
  ⟨miwa8FaceSystem_eqs_of_genericAgreeS, miwa8FaceSystem_genericAgreeS_of_eqs⟩

/-! ## Exact 10-dimensional cocycle + weight-1 gauge factorization -/

/-- The exact 8-face Miwa cocycle-gauge factorization of all 24 coefficients in terms of nonzero
lower/upper global scales `μL, μU`, weight-1 vertex gauges `u₀, u₁, u₂, u₃`, and six edge weights
`φ_{ij}` (`0 ≤ i < j ≤ 3`). -/
def Miwa8Cocycle (aL bL cL aU bU cU : Fin 4 → K) : Prop :=
  ∃ (μL μU u₀ u₁ u₂ u₃ φ₀₁ φ₀₂ φ₀₃ φ₁₂ φ₁₃ φ₂₃ : K),
    μL ≠ 0 ∧ μU ≠ 0 ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₃ ≠ 0 ∧
    φ₀₁ ≠ 0 ∧ φ₀₂ ≠ 0 ∧ φ₀₃ ≠ 0 ∧ φ₁₂ ≠ 0 ∧ φ₁₃ ≠ 0 ∧ φ₂₃ ≠ 0 ∧
    -- Lower faces `0:(0,1,2), 1:(0,1,3), 2:(0,2,3), 3:(1,2,3)`
    aL 0 = μL * u₀ * φ₀₁ * φ₀₂ ∧ bL 0 = -μL * u₁ * φ₀₁ * φ₁₂ ∧ cL 0 = μL * u₂ * φ₀₂ * φ₁₂ ∧
    aL 1 = μL * u₀ * φ₀₁ * φ₀₃ ∧ bL 1 = -μL * u₁ * φ₀₁ * φ₁₃ ∧ cL 1 = μL * u₃ * φ₀₃ * φ₁₃ ∧
    aL 2 = μL * u₀ * φ₀₂ * φ₀₃ ∧ bL 2 = -μL * u₂ * φ₀₂ * φ₂₃ ∧ cL 2 = μL * u₃ * φ₀₃ * φ₂₃ ∧
    aL 3 = μL * u₁ * φ₁₂ * φ₁₃ ∧ bL 3 = -μL * u₂ * φ₁₂ * φ₂₃ ∧ cL 3 = μL * u₃ * φ₁₃ * φ₂₃ ∧
    -- Upper faces `0:(1,2,3), 1:(0,2,3), 2:(0,1,3), 3:(0,1,2)`
    aU 0 = μU * u₀⁻¹ * φ₁₂ * φ₁₃ ∧ bU 0 = -μU * u₀⁻¹ * φ₁₂ * φ₂₃ ∧ cU 0 = μU * u₀⁻¹ * φ₁₃ * φ₂₃ ∧
    aU 1 = μU * u₁⁻¹ * φ₀₂ * φ₀₃ ∧ bU 1 = -μU * u₁⁻¹ * φ₀₂ * φ₂₃ ∧ cU 1 = μU * u₁⁻¹ * φ₀₃ * φ₂₃ ∧
    aU 2 = μU * u₂⁻¹ * φ₀₁ * φ₀₃ ∧ bU 2 = -μU * u₂⁻¹ * φ₀₁ * φ₁₃ ∧ cU 2 = μU * u₂⁻¹ * φ₀₃ * φ₁₃ ∧
    aU 3 = μU * u₃⁻¹ * φ₀₁ * φ₀₂ ∧ bU 3 = -μU * u₃⁻¹ * φ₀₁ * φ₁₂ ∧ cU 3 = μU * u₃⁻¹ * φ₀₂ * φ₁₂

/-- **Exact 8-face Miwa cocycle-gauge theorem on the nonzero torus** (over **any** field `K`,
without algebraic closure). -/
theorem miwa21Eqs_nonzero_iff_cocycle {aL bL cL aU bU cU : Fin 4 → K}
    (hnzL : ∀ f : Fin 4, aL f ≠ 0 ∧ bL f ≠ 0 ∧ cL f ≠ 0)
    (hnzU : ∀ f : Fin 4, aU f ≠ 0 ∧ bU f ≠ 0 ∧ cU f ≠ 0) :
    Miwa21Eqs aL bL cL aU bU cU ↔ Miwa8Cocycle aL bL cL aU bU cU := by
  constructor
  · intro h
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
      e19, e20, e21⟩ := h
    have haL0 := (hnzL 0).1; have hbL0 := (hnzL 0).2.1; have hcL0 := (hnzL 0).2.2
    have haL1 := (hnzL 1).1; have hbL1 := (hnzL 1).2.1; have hcL1 := (hnzL 1).2.2
    have haL2 := (hnzL 2).1; have hbL2 := (hnzL 2).2.1; have hcL2 := (hnzL 2).2.2
    have haL3 := (hnzL 3).1; have hbL3 := (hnzL 3).2.1; have hcL3 := (hnzL 3).2.2
    have haU0 := (hnzU 0).1; have hbU0 := (hnzU 0).2.1; have hcU0 := (hnzU 0).2.2
    have haU1 := (hnzU 1).1; have hbU1 := (hnzU 1).2.1; have hcU1 := (hnzU 1).2.2
    have haU2 := (hnzU 2).1; have hbU2 := (hnzU 2).2.1; have hcU2 := (hnzU 2).2.2
    have haU3 := (hnzU 3).1; have hbU3 := (hnzU 3).2.1; have hcU3 := (hnzU 3).2.2
    set μU : K := -aU 3 * bU 3 / cU 3
    have hμU : μU ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr haU3) hbU3) hcU3
    set φ₀₂ : K := -cU 3 / bU 3
    have hφ₀₂ : φ₀₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hcU3) hbU3
    set φ₁₂ : K := cU 3 / aU 3
    have hφ₁₂ : φ₁₂ ≠ 0 := div_ne_zero hcU3 haU3
    set u₂ : K := -(μU * cU 2) / (aU 2 * bU 2)
    have hu₂ : u₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hμU hcU2)) (mul_ne_zero haU2 hbU2)
    set φ₀₃ : K := aU 2 * u₂ / μU
    have hφ₀₃ : φ₀₃ ≠ 0 := div_ne_zero (mul_ne_zero haU2 hu₂) hμU
    set φ₁₃ : K := -bU 2 * u₂ / μU
    have hφ₁₃ : φ₁₃ ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hbU2) hu₂) hμU
    set u₁ : K := μU * φ₀₂ * φ₀₃ / aU 1
    have hu₁ : u₁ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hμU hφ₀₂) hφ₀₃) haU1
    set φ₂₃ : K := -bU 1 * u₁ / (μU * φ₀₂)
    have hφ₂₃ : φ₂₃ ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hbU1) hu₁) (mul_ne_zero hμU hφ₀₂)
    set u₀ : K := μU * φ₁₂ * φ₁₃ / aU 0
    have hu₀ : u₀ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hμU hφ₁₂) hφ₁₃) haU0
    set μL : K := aL 0 / (u₀ * φ₀₂)
    have hμL : μL ≠ 0 := div_ne_zero haL0 (mul_ne_zero hu₀ hφ₀₂)
    have haU3_eq : aU 3 = μU * (1 : K)⁻¹ * 1 * φ₀₂ := by simp only [μU, φ₀₂]; field_simp
    have hbU3_eq : bU 3 = -μU * (1 : K)⁻¹ * 1 * φ₁₂ := by simp only [μU, φ₁₂]; field_simp
    have hcU3_eq : cU 3 = μU * (1 : K)⁻¹ * φ₀₂ * φ₁₂ := by simp only [μU, φ₀₂, φ₁₂]; field_simp
    have haU2_eq : aU 2 = μU * u₂⁻¹ * 1 * φ₀₃ := by simp only [φ₀₃]; field_simp
    have hbU2_eq : bU 2 = -μU * u₂⁻¹ * 1 * φ₁₃ := by simp only [φ₁₃]; field_simp
    have hcU2_eq : cU 2 = μU * u₂⁻¹ * φ₀₃ * φ₁₃ := by simp only [u₂, φ₀₃, φ₁₃]; field_simp
    have haU1_eq : aU 1 = μU * u₁⁻¹ * φ₀₂ * φ₀₃ := by simp only [u₁]; field_simp
    have hbU1_eq : bU 1 = -μU * u₁⁻¹ * φ₀₂ * φ₂₃ := by simp only [φ₂₃]; field_simp
    have haU0_eq : aU 0 = μU * u₀⁻¹ * φ₁₂ * φ₁₃ := by simp only [u₀]; field_simp
    have haL0_eq : aL 0 = μL * u₀ * 1 * φ₀₂ := by simp only [μL]; field_simp
    -- Remaining 14 equalities by 1-equation topological propagation from `Miwa21Eqs`!
    have haL2_eq : aL 2 = μL * u₀ * φ₀₂ * φ₀₃ := by
      apply mul_right_cancel₀ hbU2
      rw [show aL 2 * bU 2 = -(aL 0 * cU 2) by linear_combination e10, haL0_eq, hcU2_eq, hbU2_eq]
      field_simp
    have hcL0_eq : cL 0 = μL * u₂ * φ₀₂ * φ₁₂ := by
      apply mul_right_cancel₀ hcU2
      rw [show cL 0 * cU 2 = aL 2 * aU 0 by linear_combination -e12, haL2_eq, haU0_eq, hcU2_eq]
      field_simp
    have haL1_eq : aL 1 = μL * u₀ * 1 * φ₀₃ := by
      apply mul_right_cancel₀ hcU3
      rw [show aL 1 * cU 3 = -(aL 2 * bU 3) by linear_combination e16, haL2_eq, hbU3_eq, hcU3_eq]
      field_simp
    have hcL1_eq : cL 1 = μL * 1 * φ₀₃ * φ₁₃ := by
      apply mul_right_cancel₀ hcU3
      rw [show cL 1 * cU 3 = aL 2 * aU 0 by linear_combination -e19, haL2_eq, haU0_eq, hcU3_eq]
      field_simp
    have hcU1_eq : cU 1 = μU * u₁⁻¹ * φ₀₃ * φ₂₃ := by
      apply mul_left_cancel₀ haL0
      rw [show aL 0 * cU 1 = -(aL 1 * bU 1) by linear_combination e1, haL0_eq, haL1_eq, hbU1_eq]
      field_simp
    have haL3_eq : aL 3 = μL * u₁ * φ₁₂ * φ₁₃ := by
      apply mul_right_cancel₀ haU1
      rw [show aL 3 * aU 1 = aL 2 * aU 0 by linear_combination -e2, haL2_eq, haU0_eq, haU1_eq]
      field_simp
    have hbL3_eq : bL 3 = -μL * u₂ * φ₁₂ * φ₂₃ := by
      apply mul_left_cancel₀ haU1
      rw [show aU 1 * bL 3 = -(cL 0 * cU 1) by linear_combination e5, haU1_eq, hcL0_eq, hcU1_eq]
      field_simp
    have hcL3_eq : cL 3 = μL * 1 * φ₁₃ * φ₂₃ := by
      apply mul_left_cancel₀ haU1
      rw [show aU 1 * cL 3 = -(bU 1 * cL 1) by linear_combination e6, haU1_eq, hbU1_eq, hcL1_eq]
      field_simp
    have hbL0_eq : bL 0 = -μL * u₁ * 1 * φ₁₂ := by
      apply mul_right_cancel₀ hcU2
      rw [show bL 0 * cU 2 = -(aL 3 * aU 2) by linear_combination e11, haL3_eq, haU2_eq, hcU2_eq]
      field_simp
    have hbU0_eq : bU 0 = -μU * u₀⁻¹ * φ₁₂ * φ₂₃ := by
      apply mul_left_cancel₀ haL1
      rw [show aL 1 * bU 0 = aU 2 * bL 3 by linear_combination e13, haL1_eq, haU2_eq, hbL3_eq]
      field_simp
    have hcL2_eq : cL 2 = μL * 1 * φ₀₃ * φ₂₃ := by
      apply mul_left_cancel₀ hbU2
      rw [show bU 2 * cL 2 = -(aU 2 * cL 3) by linear_combination e15, hbU2_eq, haU2_eq, hcL3_eq]
      field_simp
    have hbL1_eq : bL 1 = -μL * u₁ * 1 * φ₁₃ := by
      apply mul_right_cancel₀ hcU3
      rw [show bL 1 * cU 3 = -(aL 3 * aU 3) by linear_combination e17, haL3_eq, haU3_eq, hcU3_eq]
      field_simp
    have hbL2_eq : bL 2 = -μL * u₂ * φ₀₂ * φ₂₃ := by
      apply mul_right_cancel₀ hbU3
      rw [show bL 2 * bU 3 = -(aU 3 * bL 3) by linear_combination e18, haU3_eq, hbL3_eq, hbU3_eq]
      field_simp
    have hcU0_eq : cU 0 = μU * u₀⁻¹ * φ₁₃ * φ₂₃ := by
      apply mul_left_cancel₀ haL0
      rw [show aL 0 * cU 0 = aU 3 * cL 3 by linear_combination e21, haL0_eq, haU3_eq, hcL3_eq]
      field_simp
    exact ⟨μL, μU, u₀, u₁, u₂, 1, 1, φ₀₂, φ₀₃, φ₁₂, φ₁₃, φ₂₃,
      hμL, hμU, hu₀, hu₁, hu₂, one_ne_zero, one_ne_zero, hφ₀₂, hφ₀₃, hφ₁₂, hφ₁₃, hφ₂₃,
      haL0_eq, hbL0_eq, hcL0_eq, haL1_eq, hbL1_eq, hcL1_eq, haL2_eq, hbL2_eq, hcL2_eq,
      haL3_eq, hbL3_eq, hcL3_eq, haU0_eq, hbU0_eq, hcU0_eq, haU1_eq, hbU1_eq, hcU1_eq,
      haU2_eq, hbU2_eq, hcU2_eq, haU3_eq, hbU3_eq, hcU3_eq⟩
  · rintro ⟨μL, μU, u₀, u₁, u₂, u₃, φ₀₁, φ₀₂, φ₀₃, φ₁₂, φ₁₃, φ₂₃,
      -, -, hu₀, hu₁, hu₂, hu₃, -, -, -, -, -, -,
      haL0, hbL0, hcL0, haL1, hbL1, hcL1, haL2, hbL2, hcL2, haL3, hbL3, hcL3,
      haU0, hbU0, hcU0, haU1, hbU1, hcU1, haU2, hbU2, hcU2, haU3, hbU3, hcU3⟩
    rw [Miwa21Eqs, haL0, hbL0, hcL0, haL1, hbL1, hcL1, haL2, hbL2, hcL2, haL3, hbL3, hcL3,
      haU0, hbU0, hcU0, haU1, hbU1, hcU1, haU2, hbU2, hcU2, haU3, hbU3, hcU3]
    refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
      by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
      by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
      by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
      by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
      by field_simp; ring⟩

/-- **Exact cocycle-gauge characterization of nonzero 8-face Miwa systems** (infinite field,
NO algebraic closure needed!). -/
theorem miwa8FaceSystem_nonzero_iff_cocycle [Infinite K] {aL bL cL aU bU cU : Fin 4 → K}
    (hnzL : ∀ f : Fin 4, aL f ≠ 0 ∧ bL f ≠ 0 ∧ cL f ≠ 0)
    (hnzU : ∀ f : Fin 4, aU f ≠ 0 ∧ bU f ≠ 0 ∧ cU f ≠ 0) :
    GenericAgreeS (miwa8FaceSystem aL bL cL aU bU cU) ↔ Miwa8Cocycle aL bL cL aU bU cU :=
  (miwa8FaceSystem_genericAgreeS_iff aL bL cL aU bU cU).trans
    (miwa21Eqs_nonzero_iff_cocycle hnzL hnzU)

/-- **Pure 8-face phenomenon (independent lower/upper Miwa moduli)**: placing `miwa 1 rL (-rL) rL`
on all 4 lower faces and `miwa 1 rU (-rU) rU` on all 4 upper faces satisfies `GenericAgreeS` for
**any** `rL, rU : K` over **any** field `K` (even when `rL ≠ rU`, impossible for 4-face opposite-equal
Miwa!). -/
theorem miwa8FaceSystem_twoModuli_genericAgreeS (rL rU : K) :
    GenericAgreeS (miwa8FaceSystem (fun _ ↦ rL) (fun _ ↦ -rL) (fun _ ↦ rL)
      (fun _ ↦ rU) (fun _ ↦ -rU) (fun _ ↦ rU)) := by
  apply miwa8FaceSystem_genericAgreeS_of_eqs
  simp only [Miwa21Eqs]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring⟩

end Field

end IntegrableSystems.CubeType.O2Face
