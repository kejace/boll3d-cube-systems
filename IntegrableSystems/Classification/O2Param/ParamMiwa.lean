module

public import IntegrableSystems.Classification.O2Param.ParamDefs
public import IntegrableSystems.Classification.MiwaCube

/-!
# O2-P: Parameterized Miwa / Bilinear Classification on the 4-Cube

We classify direction-dependent 4-face Miwa systems `miwaFaceSystem a b c`, where opposite pairs
of 3-faces carry the same normalized antipodal-pair rule
`miwa 1 (a f) (b f) (c f) = X₀ X₇ + a_f X₁ X₆ + b_f X₂ X₅ + c_f X₃ X₄`.

## Main results

* `Miwa15Eqs`: the exact system of 15 binomial equations among `(a f, b f, c f)_{f : Fin 4}`.
* `miwaFaceSystem_genericAgreeS_of_eqs`: sufficiency over **any** field `K`.
* `miwaFaceSystem_genericAgreeS_iff`: over any infinite field `K`,
  `GenericAgreeS (miwaFaceSystem a b c) ↔ Miwa15Eqs a b c`.
* `miwa15Eqs_nonzero_iff_cocycle` & `miwaFaceSystem_nonzero_iff_cocycle`: when every coefficient
  `a f, b f, c f` is nonzero, over **any** field `K` (no algebraic closure needed), `Miwa15Eqs`
  holds iff the coefficients factor as a 2-cocycle
  `a_f = μ φ_{ij} φ_{ik}`, `b_f = -μ φ_{ij} φ_{jk}`, `c_f = μ φ_{ik} φ_{jk}`
  for nonzero `μ, φ_{ij} : K`.
* `paramMiwa_cocycle_paramGenericAgree`: for any `μ : K` and `φ : A → A → K`,
  `cocycleMiwa μ φ` satisfies `ParamGenericAgree` over any field `K`.
* `djmMiwa`: Date–Jimbo–Miwa discrete BKP equation with the standard BKP sign pattern
  `(+1, -1, +1, -1)` (`μ = -1`, `φ u v = (u - v) / (u + v)`). Proved:
  `djmMiwa_paramGenericAgreeOn` (on `{α | ∀ i < j, α i + α j ≠ 0}`),
  `djmMiwa_s3Covariant` (with `σ = 1`),
  `djmMiwa_signedReflCovariant` (with `ε = ![-1, -1, -1]`), and
  `djmMiwa_diag_degenerate` (collapses to a 2-term binomial at `a = b`).
* `smoothDiagMiwa`: non-degenerate smooth-at-diagonal parametric Miwa rule (`φ u v = u + v`),
  satisfying `ParamGenericAgree` everywhere and reducing on the diagonal `a = b = c` to
  `miwa 1 (4 a²) (-4 a²) (4 a²)`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Param

open Function MvPolynomial IntegrableSystems.CubeType

section Field

variable {A K : Type*} [Field K]

/-! ## 4-face parameterized Miwa systems and rules -/

/-- A 4-face Miwa system placing `miwa 1 (a f) (b f) (c f)` on lower face `f` and its opposite
upper face `oppFace f`. -/
def miwaFaceSystem (a b c : Fin 4 → K) : FaceSystem K where
  lower ℓ := miwa 1 (a ℓ) (b ℓ) (c ℓ)
  upper i := miwa 1 (a (oppFace i)) (b (oppFace i)) (c (oppFace i))

/-- A parametric Miwa rule `P u v w = miwa (c0 u v w) (c1 u v w) (c2 u v w) (c3 u v w)`. -/
def miwaParamRule (c0 c1 c2 c3 : A → A → A → K) : ParamRule A K :=
  fun u v w ↦ miwa (c0 u v w) (c1 u v w) (c2 u v w) (c3 u v w)

theorem miwaFaceSystem_multiAffine (a b c : Fin 4 → K) :
    (miwaFaceSystem a b c).MultiAffine :=
  ⟨fun _ ↦ miwa_multiAffine _ _ _ _, fun _ ↦ miwa_multiAffine _ _ _ _⟩

theorem miwaParamRule_multiAffine (c0 c1 c2 c3 : A → A → A → K) :
    ParamMultiAffine (miwaParamRule c0 c1 c2 c3) :=
  fun _ _ _ ↦ miwa_multiAffine _ _ _ _

/-- Eight-slope regularity of `miwaFaceSystem a b c` is equivalent to `BaseRegular v`. -/
theorem miwaFaceSystem_eightSlopeRegularS_iff (a b c : Fin 4 → K) (v : Initial K) :
    v.EightSlopeRegularS (miwaFaceSystem a b c) ↔ BaseRegular v := by
  simp only [Initial.EightSlopeRegularS, miwaFaceSystem, miwa_slope, one_mul, BaseRegular]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨hl 0, hu 0, hu 1, hu 2, hu 3⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ <;> simpa [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
    · fin_cases i <;> simpa [Initial.upperFaceS, face]

/-! ## Exact 15-equation classification -/

/-- The exact system of 15 binomial equations governing 4-cube consistency of `miwaFaceSystem`. -/
def Miwa15Eqs (a b c : Fin 4 → K) : Prop :=
  (a 0 * a 3 + c 0 * b 1 = 0) ∧
  (a 0 * b 3 + b 0 * b 2 = 0) ∧
  (a 0 * c 1 + b 1 * a 2 = 0) ∧
  (a 0 * c 2 + a 1 * b 2 = 0) ∧
  (a 1 * c 3 + b 1 * c 2 = 0) ∧
  (b 0 * a 2 + c 0 * a 1 = 0) ∧
  (b 0 * c 1 + a 1 * a 3 = 0) ∧
  (b 0 * c 2 - a 1 * b 3 = 0) ∧
  (c 0 * c 1 - a 2 * a 3 = 0) ∧
  (c 0 * c 2 + a 2 * b 3 = 0) ∧
  (c 1 * b 2 + a 2 * c 3 = 0) ∧
  (a 0 * c 3 - b 1 * b 2 = 0) ∧
  (b 0 * c 3 + b 1 * b 3 = 0) ∧
  (c 0 * c 3 + b 2 * a 3 = 0) ∧
  (c 1 * b 3 + c 2 * a 3 = 0)

/-- Pointwise agreement on `BaseRegular` data from the 15 binomial equations (any field). -/
theorem miwaFaceSystem_agreeS_of_eqs {a b c : Fin 4 → K} (h : Miwa15Eqs a b c)
    (v : Initial K) (hv : BaseRegular v) : v.AgreeS (miwaFaceSystem a b c) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := h
  obtain ⟨h0, h1, h2, h3, h4⟩ := hv
  obtain ⟨x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄⟩ := v
  simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
    Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, miwaFaceSystem, oppFace, miwa_solve, face, Matrix.cons_val,
    one_mul] at h0 h1 h2 h3 h4 ⊢
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination
      (x₁₂ * x₁₃ * x₂ * x₄) * e15 + (x₁₂ * x₁₄ * x₂ * x₃) * e14 +
      (-x₁ * x₁₂ * x₂₃ * x₄) * e11 + (-x₁ * x₁₂ * x₂₄ * x₃) * e10 +
      (x₁₃ * x₁₄ * x₂ ^ 2) * e13 + (-x₁ * x₁₃ * x₂ * x₂₄) * e8 +
      (x₁ * x₁₄ * x₂ * x₂₃) * e12 + (-x₁ ^ 2 * x₂₃ * x₂₄) * e4
  · field_simp
    linear_combination
      (x₁₂ * x₁₃ * x₃ * x₄) * e15 + (x₁₂ * x₁₄ * x₃ ^ 2) * e14 +
      (-x₁ * x₁₂ * x₃ * x₃₄) * e9 + (x₁₃ * x₁₄ * x₂ * x₃) * e13 +
      (-x₁ * x₁₃ * x₂₃ * x₄) * e5 + (-x₁ * x₁₃ * x₂ * x₃₄) * e7 +
      (x₁ * x₁₄ * x₂₃ * x₃) * e12 + (-x₁ ^ 2 * x₂₃ * x₃₄) * e3
  · field_simp
    linear_combination
      (x₁₂ * x₁₃ * x₄ ^ 2) * e15 + (x₁₂ * x₁₄ * x₃ * x₄) * e14 +
      (-x₁ * x₁₂ * x₃₄ * x₄) * e9 + (x₁₃ * x₁₄ * x₂ * x₄) * e13 +
      (-x₁ * x₁₃ * x₂₄ * x₄) * e8 + (-x₁ * x₁₄ * x₂₄ * x₃) * e2 +
      (-x₁ * x₁₄ * x₂ * x₃₄) * e1 + (-x₁ ^ 2 * x₂₄ * x₃₄) * e6

/-- **Sufficiency** (over any field `K`): `Miwa15Eqs a b c` implies `GenericAgreeS`. -/
theorem miwaFaceSystem_genericAgreeS_of_eqs {a b c : Fin 4 → K} (h : Miwa15Eqs a b c) :
    GenericAgreeS (miwaFaceSystem a b c) := by
  refine ⟨X 0 * X 1 * X 2 * X 3 * X 4, ?_, fun z hz ↦ ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
    simp at this
  · simp only [map_mul, eval_X, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hz
    have hb : BaseRegular (initialOfCoords z) := ⟨h0, h1, h2, h3, h4⟩
    exact ⟨(miwaFaceSystem_eightSlopeRegularS_iff a b c _).mpr hb,
      miwaFaceSystem_agreeS_of_eqs h _ hb⟩

/-- Sparse probe helper: all five base values equal `1`, weight-two values given explicitly. -/
private def w2Probe (p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄ : K) : Initial K :=
  ⟨1, 1, 1, 1, 1, p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄⟩

private theorem w2Probe_regular (p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄ : K) :
    (w2Probe p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄).EightSlopeRegularS (miwaFaceSystem a b c) := by
  rw [miwaFaceSystem_eightSlopeRegularS_iff]
  simp [BaseRegular, w2Probe]

/-- Over an infinite field, `GenericAgreeS (miwaFaceSystem a b c)` implies `AgreeS` at every
`BaseRegular` probe. -/
private theorem miwaFaceSystem_agreeS_of_genericAgreeS [Infinite K] {a b c : Fin 4 → K}
    (h : GenericAgreeS (miwaFaceSystem a b c)) (v : Initial K) (hv : BaseRegular v) :
    v.AgreeS (miwaFaceSystem a b c) := by
  by_contra hne
  exact not_genericAgreeS_of_regular_disagree (miwaFaceSystem_multiAffine a b c) v
    ((miwaFaceSystem_eightSlopeRegularS_iff a b c v).mpr hv) hne h

/-- **Necessity** (over any infinite field `K`): `GenericAgreeS (miwaFaceSystem a b c)` implies
all 15 binomial equations, each isolated by a sparse pair probe. -/
theorem miwaFaceSystem_eqs_of_genericAgreeS [Infinite K] {a b c : Fin 4 → K}
    (h : GenericAgreeS (miwaFaceSystem a b c)) : Miwa15Eqs a b c := by
  have probe : ∀ p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄ : K,
      (w2Probe p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄).AgreeS (miwaFaceSystem a b c) :=
    fun p₁₂ p₁₃ p₁₄ p₂₃ p₂₄ p₃₄ ↦
      miwaFaceSystem_agreeS_of_genericAgreeS h _ (by simp [BaseRegular, w2Probe])
  have h1 := (probe 0 0 1 0 0 1).2.2
  have h2 := (probe 0 0 1 0 1 0).2.2
  have h3 := (probe 0 0 0 1 0 1).2.1
  have h4 := (probe 0 0 0 1 1 0).1
  have h5 := (probe 0 1 0 1 0 0).2.1
  have h6 := (probe 0 0 0 0 1 1).2.2
  have h7 := (probe 0 1 0 0 0 1).2.1
  have h8 := (probe 0 1 0 0 1 0).1
  have h9 := (probe 1 0 0 0 0 1).2.1
  have h10 := (probe 1 0 0 0 1 0).1
  have h11 := (probe 1 0 0 1 0 0).1
  have h12 := (probe 0 0 1 1 0 0).1
  have h13 := (probe 0 1 1 0 0 0).1
  have h14 := (probe 1 0 1 0 0 0).1
  have h15 := (probe 1 1 0 0 0 0).1
  simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    miwaFaceSystem, oppFace, miwa_solve, face, w2Probe, Matrix.cons_val]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h1
  · linear_combination -h2
  · linear_combination -h3
  · linear_combination -h4
  · linear_combination -h5
  · linear_combination -h6
  · linear_combination -h7
  · linear_combination -h8
  · linear_combination -h9
  · linear_combination -h10
  · linear_combination -h11
  · linear_combination h12
  · linear_combination h13
  · linear_combination h14
  · linear_combination h15

/-- **Exact 15-equation classification of 4-face Miwa systems** (infinite field). -/
theorem miwaFaceSystem_genericAgreeS_iff [Infinite K] (a b c : Fin 4 → K) :
    GenericAgreeS (miwaFaceSystem a b c) ↔ Miwa15Eqs a b c :=
  ⟨miwaFaceSystem_eqs_of_genericAgreeS, miwaFaceSystem_genericAgreeS_of_eqs⟩

/-! ## Exact cocycle factorization theorem -/

/-- The 2-cocycle factorization of the 12 Miwa face coefficients in terms of nonzero
`μ` and edge weights `φ_{ij}` (`0 ≤ i < j ≤ 3`). -/
def MiwaCocycle (a b c : Fin 4 → K) : Prop :=
  ∃ (μ φ₀₁ φ₀₂ φ₀₃ φ₁₂ φ₁₃ φ₂₃ : K),
    μ ≠ 0 ∧ φ₀₁ ≠ 0 ∧ φ₀₂ ≠ 0 ∧ φ₀₃ ≠ 0 ∧ φ₁₂ ≠ 0 ∧ φ₁₃ ≠ 0 ∧ φ₂₃ ≠ 0 ∧
    a 0 = μ * φ₀₁ * φ₀₂ ∧ b 0 = -μ * φ₀₁ * φ₁₂ ∧ c 0 = μ * φ₀₂ * φ₁₂ ∧
    a 1 = μ * φ₀₁ * φ₀₃ ∧ b 1 = -μ * φ₀₁ * φ₁₃ ∧ c 1 = μ * φ₀₃ * φ₁₃ ∧
    a 2 = μ * φ₀₂ * φ₀₃ ∧ b 2 = -μ * φ₀₂ * φ₂₃ ∧ c 2 = μ * φ₀₃ * φ₂₃ ∧
    a 3 = μ * φ₁₂ * φ₁₃ ∧ b 3 = -μ * φ₁₂ * φ₂₃ ∧ c 3 = μ * φ₁₃ * φ₂₃

/-- **Exact cocycle factorization of `Miwa15Eqs` on the nonzero torus** (over **any** field `K`,
without algebraic closure). -/
theorem miwa15Eqs_nonzero_iff_cocycle {a b c : Fin 4 → K}
    (hnz : ∀ f : Fin 4, a f ≠ 0 ∧ b f ≠ 0 ∧ c f ≠ 0) :
    Miwa15Eqs a b c ↔ MiwaCocycle a b c := by
  constructor
  · intro h
    obtain ⟨e1, e2, e3, e4, -, e6, -, -, -, -, -, e12, -, -, -⟩ := h
    have ha0 := (hnz 0).1; have hb0 := (hnz 0).2.1; have hc0 := (hnz 0).2.2
    have ha1 := (hnz 1).1; have hb1 := (hnz 1).2.1
    have hb2 := (hnz 2).2.1
    set μ : K := -a 0 * b 0 / c 0
    have hμ : μ ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha0) hb0) hc0
    refine ⟨μ, 1, -c 0 / b 0, a 1 / μ, c 0 / a 0, -b 1 / μ, -b 2 / a 0,
      hμ, one_ne_zero, div_ne_zero (neg_ne_zero.mpr hc0) hb0, div_ne_zero ha1 hμ,
      div_ne_zero hc0 ha0, div_ne_zero (neg_ne_zero.mpr hb1) hμ,
      div_ne_zero (neg_ne_zero.mpr hb2) ha0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [μ]; field_simp
    · simp only [μ]; field_simp
    · simp only [μ]; field_simp
    · simp only [μ]; field_simp
    · simp only [μ]; field_simp
    · simp only [μ]; field_simp; linear_combination b 0 * e3 - b 1 * e6
    · simp only [μ]; field_simp; linear_combination e6
    · simp only [μ]; field_simp
    · simp only [μ]; field_simp; linear_combination e4
    · simp only [μ]; field_simp; linear_combination e1
    · simp only [μ]; field_simp; linear_combination e2
    · simp only [μ]; field_simp; linear_combination e12
  · rintro ⟨μ, φ₀₁, φ₀₂, φ₀₃, φ₁₂, φ₁₃, φ₂₃, -, -, -, -, -, -, -,
      ha0, hb0, hc0, ha1, hb1, hc1, ha2, hb2, hc2, ha3, hb3, hc3⟩
    rw [Miwa15Eqs, ha0, hb0, hc0, ha1, hb1, hc1, ha2, hb2, hc2, ha3, hb3, hc3]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **Exact cocycle characterization of nonzero 4-face Miwa systems** (infinite field). -/
theorem miwaFaceSystem_nonzero_iff_cocycle [Infinite K] {a b c : Fin 4 → K}
    (hnz : ∀ f : Fin 4, a f ≠ 0 ∧ b f ≠ 0 ∧ c f ≠ 0) :
    GenericAgreeS (miwaFaceSystem a b c) ↔ MiwaCocycle a b c :=
  (miwaFaceSystem_genericAgreeS_iff a b c).trans (miwa15Eqs_nonzero_iff_cocycle hnz)

/-! ## Parametric cocycle Miwa family -/

/-- The parametric cocycle Miwa rule built from a scalar `μ : K` and a 2-variable function
`φ : A → A → K`. -/
def cocycleMiwa (μ : K) (φ : A → A → K) : ParamRule A K :=
  fun a b c ↦ miwa 1 (μ * φ a b * φ a c) (-μ * φ a b * φ b c) (μ * φ a c * φ b c)

/-- **Universal parametric consistency of `cocycleMiwa`**: for any `μ : K` and any
`φ : A → A → K`, over **any** field `K`, `cocycleMiwa μ φ` satisfies `ParamGenericAgree`. -/
theorem paramMiwa_cocycle_paramGenericAgree (μ : K) (φ : A → A → K) :
    ParamGenericAgree (cocycleMiwa μ φ) := by
  intro α
  let a : Fin 4 → K := ![μ * φ (α 0) (α 1) * φ (α 0) (α 2), μ * φ (α 0) (α 1) * φ (α 0) (α 3),
    μ * φ (α 0) (α 2) * φ (α 0) (α 3), μ * φ (α 1) (α 2) * φ (α 1) (α 3)]
  let b : Fin 4 → K := ![-μ * φ (α 0) (α 1) * φ (α 1) (α 2), -μ * φ (α 0) (α 1) * φ (α 1) (α 3),
    -μ * φ (α 0) (α 2) * φ (α 2) (α 3), -μ * φ (α 1) (α 2) * φ (α 2) (α 3)]
  let c : Fin 4 → K := ![μ * φ (α 0) (α 2) * φ (α 1) (α 2), μ * φ (α 0) (α 3) * φ (α 1) (α 3),
    μ * φ (α 0) (α 3) * φ (α 2) (α 3), μ * φ (α 1) (α 3) * φ (α 2) (α 3)]
  have hsys : paramSystem (cocycleMiwa μ φ) α = miwaFaceSystem a b c := by
    unfold paramSystem miwaFaceSystem
    congr 1
    · funext ℓ; fin_cases ℓ <;> rfl
    · funext i; fin_cases i <;> rfl
  rw [hsys]
  apply miwaFaceSystem_genericAgreeS_of_eqs
  simp only [Miwa15Eqs, a, b, c, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ## Positive control: Date–Jimbo–Miwa discrete BKP -/

/-- **Date–Jimbo–Miwa discrete BKP** with the standard BKP sign pattern `(+1, -1, +1, -1)`
(arising from `cocycleMiwa (-1) (fun u v ↦ (u - v) / (u + v))` cleared by `(a+b)(a+c)(b+c)`):
`(a+b)(a+c)(b+c) X₀ X₇ - (a-b)(a-c)(b+c) X₁ X₆ + (a-b)(b-c)(a+c) X₂ X₅ - (a-c)(b-c)(a+b) X₃ X₄`.
This sign choice makes `djmMiwa` simultaneously `S₃`-covariant (`σ = 1`) and signed-reflection
covariant (`ε = ![-1, -1, -1]`). -/
def djmMiwa : ParamRule K K :=
  fun a b c ↦
    miwa ((a + b) * (a + c) * (b + c))
      (-((a - b) * (a - c) * (b + c)))
      ((a - b) * (b - c) * (a + c))
      (-((a - c) * (b - c) * (a + b)))

/-- On `{α | ∀ i < j, α i + α j ≠ 0}`, `djmMiwa` satisfies `ParamGenericAgreeOn` (any field). -/
theorem djmMiwa_paramGenericAgreeOn :
    ParamGenericAgreeOn (fun α : Fin 4 → K ↦ ∀ i j : Fin 4, i < j → α i + α j ≠ 0)
      (djmMiwa (K := K)) := by
  intro α hα
  let s : K → K → K → K := fun a b c ↦ (a + b) * (a + c) * (b + c)
  let φ : K → K → K := fun u v ↦ (u - v) / (u + v)
  have hs : ∀ ℓ : Fin 4,
      s (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2)) ≠ 0 := by
    intro ℓ
    fin_cases ℓ <;>
      exact mul_ne_zero (mul_ne_zero (hα _ _ (by decide)) (hα _ _ (by decide)))
        (hα _ _ (by decide))
  have hface : ∀ (a b c : K), a + b ≠ 0 → a + c ≠ 0 → b + c ≠ 0 →
      djmMiwa a b c = fun f ↦ s a b c * cocycleMiwa (-1) φ a b c f := by
    intro a b c hab hac hbc
    funext f
    simp only [djmMiwa, cocycleMiwa, miwa, s, φ]
    field_simp
  have hsys : paramSystem (djmMiwa (K := K)) α =
      paramSystem (fun a b c f ↦ s a b c * cocycleMiwa (-1) φ a b c f) α := by
    unfold paramSystem
    congr 1
    · funext ℓ
      fin_cases ℓ <;> exact hface _ _ _ (hα _ _ (by decide)) (hα _ _ (by decide)) (hα _ _ (by decide))
    · funext i
      fin_cases i <;> exact hface _ _ _ (hα _ _ (by decide)) (hα _ _ (by decide)) (hα _ _ (by decide))
  rw [hsys, paramSystem_scale_genericAgreeS hs]
  exact paramMiwa_cocycle_paramGenericAgree (-1) φ α

/-- Date–Jimbo–Miwa discrete BKP is `S₃`-covariant with trivial character `σ = 1`. -/
theorem djmMiwa_s3Covariant : S3Covariant (djmMiwa (K := K)) 1 := by
  refine ⟨fun a b c f ↦ ?_, fun a b c f ↦ ?_, fun a b c f ↦ ?_⟩
  · simp [djmMiwa, miwa, swapPerm12]; ring
  · simp [djmMiwa, miwa, swapPerm13]; ring
  · simp [djmMiwa, miwa, swapPerm23]; ring

/-- Date–Jimbo–Miwa discrete BKP is signed-reflection covariant with sign character `(-1, -1, -1)`:
reflecting direction `k` and negating `α_k` negates the equation. -/
theorem djmMiwa_signedReflCovariant : SignedReflCovariant (djmMiwa (K := K)) ![-1, -1, -1] := by
  refine ⟨fun a b c f ↦ ?_, fun a b c f ↦ ?_, fun a b c f ↦ ?_⟩
  · simp [djmMiwa, miwa, reflPerm1]; ring
  · simp [djmMiwa, miwa, reflPerm2]; ring
  · simp [djmMiwa, miwa, reflPerm3]; ring

/-- On the partial diagonal `a = b`, `djmMiwa` degenerates to a 2-term binomial, dropping
`X₁ X₆` and `X₂ X₅`. -/
theorem djmMiwa_diag_degenerate (a c : K) (f : Fin 8 → K) :
    djmMiwa a a c f = 2 * a * (a + c) ^ 2 * (f 0 * f 7) - 2 * a * (a - c) ^ 2 * (f 3 * f 4) := by
  simp only [djmMiwa, miwa]
  ring

/-! ## Smooth-at-diagonal non-gauge parameterized Miwa rule -/

/-- Smooth-at-diagonal parameterized Miwa rule `cocycleMiwa 1 (fun u v ↦ u + v)`. -/
def smoothDiagMiwa : ParamRule K K :=
  cocycleMiwa 1 (fun u v : K ↦ u + v)

/-- `smoothDiagMiwa` satisfies unrestricted `ParamGenericAgree` over any field `K`. -/
theorem smoothDiagMiwa_paramGenericAgree : ParamGenericAgree (smoothDiagMiwa (K := K)) :=
  paramMiwa_cocycle_paramGenericAgree 1 (fun u v : K ↦ u + v)

/-- On the full diagonal `a = b = c`, `smoothDiagMiwa` remains non-degenerate (for `2 a ≠ 0`),
evaluating to `miwa 1 (4 a²) (-4 a²) (4 a²)`. -/
theorem smoothDiagMiwa_diag (a : K) :
    smoothDiagMiwa a a a = miwa 1 (4 * a ^ 2) (-(4 * a ^ 2)) (4 * a ^ 2) := by
  funext f
  simp only [smoothDiagMiwa, cocycleMiwa, miwa]
  ring

end Field

end IntegrableSystems.CubeType.O2Param
