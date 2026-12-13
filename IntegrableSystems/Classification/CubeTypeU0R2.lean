module

public import IntegrableSystems.Classification.CubeTypeU0CoinFour
public import IntegrableSystems.Classification.CubeTypeU0TypeA
public import IntegrableSystems.Classification.CubeTypeU0TypeC
public import IntegrableSystems.Classification.CubeTypeU0SpanIff
public import IntegrableSystems.Classification.CubeTypeN2SquareCover

/-!
# The reduction R2 and the degree-two `U₀` iff

Blueprint chapter `Classification_CubeTypeU0R2`.

* `totalDegree_slopePoly_le_one`, `slopePoly_eq_affine_of_totalDegree_le_two`: in total degree
  `≤ 2` the slope of a multi-affine `R` is affine in `X₀, …, X₆`.
* `slopeCoeffs_eq_zero_of_genericAgree`, `slopePoly_mem_span_of_genericAgree` (R2): with full
  support, irreducibility and generic agreement the slope lies in `span{1, X₀, X₂}`; a pure
  composition of the slope-type exclusions (types A, B, C, Slope46, coincident, raw).
* `U0QuadNF`, `genericAgree_iff_u0QuadNF`: generic agreement in the degree-`≤ 2` full-support
  stratum is equivalent to one of three explicit branch forms.
* `u0Full`, `n2FullObligation_u0Full`, `genericAgree_iff_strata_quadratic`: the N2 cover with the
  stratum `u = 0` given by the degree-`≤ 2` normal forms; total degree `≥ 3` is a restatement.

Scope: total degree `≤ 2` only; no separation of the branch forms (O2-E). Nothing here classifies
`U₀` in higher degree, N2 or O2, and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## The slope is affine -/

/-- A coefficient of a variable that does not occur vanishes. -/
private theorem r2_coeff_single_of_notMem {p : MvPolynomial (Fin 8) K} {j : Fin 8}
    (hj : j ∉ p.vars) : p.coeff (Finsupp.single j 1) = 0 := by
  by_contra h
  exact hj ((mem_vars_iff_mem_support j).mpr ⟨Finsupp.single j 1, mem_support_iff.mpr h, by simp⟩)

/-- **Degree of the slope**: for multi-affine `R` of total degree `≤ 2`, the slope has total
degree `≤ 1`. Project-local (chapter `Classification_CubeTypeU0R2`). -/
theorem totalDegree_slopePoly_le_one {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) : (slopePoly R).totalDegree ≤ 1 := by
  have he : slopePoly R = bsDiff 7 R := rfl
  by_cases h0 : slopePoly R = 0
  · rw [h0, totalDegree_zero]
    exact zero_le_one
  · have := totalDegree_bsDiff_add_one_le (affIn_of_polyMA hR 7) (he ▸ h0)
    rw [he]
    omega

/-- **Affine slope**: for multi-affine `R` of total degree `≤ 2`,
`slopePoly R = s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₄ X₄ + s₅ X₅ + s₆ X₆ + s₇` (no `X₇` term).
Project-local (chapter `Classification_CubeTypeU0R2`). -/
theorem slopePoly_eq_affine_of_totalDegree_le_two {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) :
    ∃ s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ : K, slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 +
      C s₃ * X 3 + C s₄ * X 4 + C s₅ * X 5 + C s₆ * X 6 + C s₇ := by
  have h7 : (slopePoly R).coeff (Finsupp.single 7 1) = 0 :=
    r2_coeff_single_of_notMem fun h ↦ by simpa using vars_slopePoly_subset R h
  refine ⟨(slopePoly R).coeff (Finsupp.single 0 1), (slopePoly R).coeff (Finsupp.single 1 1),
    (slopePoly R).coeff (Finsupp.single 2 1), (slopePoly R).coeff (Finsupp.single 3 1),
    (slopePoly R).coeff (Finsupp.single 4 1), (slopePoly R).coeff (Finsupp.single 5 1),
    (slopePoly R).coeff (Finsupp.single 6 1), (slopePoly R).coeff 0, ?_⟩
  conv_lhs => rw [eq_C_add_sum_of_totalDegree_le_one (totalDegree_slopePoly_le_one hR hd)]
  rw [Fin.sum_univ_eight, h7, C_0]
  ring

/-! ## The reduction R2 -/

/-- **Slope coefficients vanish**: for `R` irreducible, multi-affine, of total degree `≤ 2`, with
full support and generic agreement over an infinite field, and slope
`s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₄ X₄ + s₅ X₅ + s₆ X₆ + s₇`, the coefficients `s₁, s₃, s₄, s₅, s₆`
vanish. Composition of the exclusions of types A, B, C, Slope46, coincident and raw. Not a
classification of `U₀`, N2 or O2; not BHCC. -/
theorem slopeCoeffs_eq_zero_of_genericAgree [Infinite K] {R : MvPolynomial (Fin 8) K}
    {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ : K} (hirr : Irreducible R) (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₄ * X 4 +
      C s₅ * X 5 + C s₆ * X 6 + C s₇)
    (h : GenericAgree (evalP R)) : s₁ = 0 ∧ s₃ = 0 ∧ s₄ = 0 ∧ s₅ = 0 ∧ s₆ = 0 := by
  -- Step 1: `s₅ = 0` (types A, B, C).
  have h5 : s₅ = 0 := by
    by_contra h5
    by_cases h4 : s₄ = 0
    · have hs' : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 +
          C s₅ * X 5 + C s₆ * X 6 + C s₇ := by
        rw [hs, h4, C_0]
        ring
      exact typeA_false hirr hR hd hv hs' h5 h
    by_cases h6 : s₆ = 0
    · have hs' : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 +
          C s₄ * X 4 + C s₅ * X 5 + C s₇ := by
        rw [hs, h6, C_0]
        ring
      exact typeB_false hirr hR hd hv hs' h5 h
    exact typeC_false hirr hR hd hs (mul_ne_zero (mul_ne_zero h4 h5) h6) h
  -- Step 2: `s₄ = 0` (Slope46, coincident `s₄`).
  have h4 : s₄ = 0 := by
    by_contra h4
    by_cases h36 : s₃ ≠ 0 ∨ s₆ ≠ 0
    · have hs' : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 +
          C s₄ * X 4 + C s₆ * X 6 + C s₇ := by
        rw [hs, h5, C_0]
        ring
      exact slope46_false hirr hR hv hs' h4 h36 h
    obtain ⟨h3, h6⟩ : s₃ = 0 ∧ s₆ = 0 := by
      simpa only [not_or, not_not] using h36
    have hs' : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₄ * X 4 + C s₇ := by
      rw [hs, h3, h5, h6, C_0]
      ring
    exact coinFour_false hirr hR hd hv hs' h4 h
  -- Step 3: `s₆ = 0` (Slope64, coincident `s₆`).
  have h6 : s₆ = 0 := by
    by_contra h6
    by_cases h1 : s₁ = 0
    · have hs' : slopePoly R = C s₀ * X 0 + C s₂ * X 2 + C s₃ * X 3 + C s₆ * X 6 + C s₇ := by
        rw [hs, h1, h4, h5, C_0]
        ring
      exact coinSix_false hirr hR hd hv hs' h6 h
    have hs' : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 +
        C s₄ * X 4 + C s₆ * X 6 + C s₇ := by
      rw [hs, h5, C_0]
      ring
    exact slope64_false hirr hR hv hs' h6 (Or.inl h1) h
  -- Step 4: the raw slope.
  have hs' : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇ := by
    rw [hs, h4, h5, h6, C_0]
    ring
  have hm : ∀ j : Fin 8, j ∈ R.vars := fun j ↦ by
    rw [hv]
    exact Finset.mem_univ _
  exact ⟨rawSlope_one_eq_zero hirr hR hd (hm 4) (hm 6) hs' h,
    rawSlope_three_eq_zero hirr hR hd (hm 4) (hm 6) hs' h, h4, h5, h6⟩

/-- **R2**: for `R` irreducible, multi-affine, of total degree `≤ 2`, with full support and
generic agreement over an infinite field, `slopePoly R = s₀ X₀ + s₂ X₂ + s₇`. Not a classification
of `U₀`, N2 or O2; not BHCC. -/
theorem slopePoly_mem_span_of_genericAgree [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (h : GenericAgree (evalP R)) :
    ∃ s₀ s₂ s₇ : K, slopePoly R = C s₀ * X 0 + C s₂ * X 2 + C s₇ := by
  obtain ⟨s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, hs⟩ := slopePoly_eq_affine_of_totalDegree_le_two hR hd
  obtain ⟨h1, h3, h4, h5, h6⟩ := slopeCoeffs_eq_zero_of_genericAgree hirr hR hd hv hs h
  exact ⟨s₀, s₂, s₇, by rw [hs, h1, h3, h4, h5, h6, C_0]; ring⟩

/-! ## The degree-two `U₀` iff -/

/-- **Degree-two `U₀` normal form**: the slope is `s₀ X₀ + s₂ X₂ + s₇` and one of the constant,
base (translated Miwa) or edge branches of `genericAgree_iff_of_slope_mem_span` holds. Syntactic;
project-local (chapter `Classification_CubeTypeU0R2`). -/
def U0QuadNF (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s₀ s₂ s₇ : K, slopePoly R = C s₀ * X 0 + C s₂ * X 2 + C s₇ ∧
    ((s₀ = 0 ∧ s₂ = 0 ∧ s₇ ≠ 0 ∧ R.totalDegree ≤ 1 ∧
          RankOne (fun i ↦ R.coeff (Finsupp.single i 1))) ∨
        (s₂ = 0 ∧ s₀ ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ R = u0Transl (s₇ / s₀)
          (C s₀ * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4)) ∨
        (s₂ ≠ 0 ∧ s₀ ≠ 0 ∧ C s₂ * R = u0EdgeQuad s₀ s₂ s₇))

/-- **Degree-two `U₀` iff**: for `R` irreducible, multi-affine, of total degree `≤ 2`, with full
support, over an infinite field, generic agreement holds iff `U0QuadNF R`. No separation of the
branch forms (O2-E). Not a classification of `U₀` in higher degree, not N2/O2, not BHCC. -/
theorem genericAgree_iff_u0QuadNF [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ) :
    GenericAgree (evalP R) ↔ U0QuadNF R := by
  constructor
  · intro h
    obtain ⟨s₀, s₂, s₇, hs⟩ := slopePoly_mem_span_of_genericAgree hirr hR hd hv h
    exact ⟨s₀, s₂, s₇, hs, (genericAgree_iff_of_slope_mem_span hirr hR hd hv hs).mp h⟩
  · rintro ⟨s₀, s₂, s₇, hs, hb⟩
    exact (genericAgree_iff_of_slope_mem_span hirr hR hd hv hs).mpr hb

/-! ## The cover with the degree-two `U₀` stratum -/

/-- **Full-support predicate**: `U0QuadNF` in total degree `≤ 2`, generic agreement itself in
total degree `≥ 3` (a restatement; higher degree is not classified). Project-local (chapter
`Classification_CubeTypeU0R2`). -/
def u0Full (R : MvPolynomial (Fin 8) K) : Prop :=
  (R.totalDegree ≤ 2 ∧ U0QuadNF R) ∨ (2 < R.totalDegree ∧ GenericAgree (evalP R))

/-- **Full-support obligation for `u0Full`** (infinite field). The degree-`≥ 3` part is a
restatement, not a classification. Not N2/O2/BHCC. -/
theorem n2FullObligation_u0Full [Infinite K] : N2FullObligation (u0Full (K := K)) := by
  intro R hirr hR hv
  have hv' : R.vars = Finset.univ := by
    rw [hv]
    rfl
  by_cases hd : R.totalDegree ≤ 2
  · rw [genericAgree_iff_u0QuadNF hirr hR hd hv']
    constructor
    · exact fun hn ↦ Or.inl ⟨hd, hn⟩
    · rintro (⟨-, hn⟩ | ⟨hlt, -⟩)
      · exact hn
      · omega
  · constructor
    · exact fun hg ↦ Or.inr ⟨by omega, hg⟩
    · rintro (⟨hd', -⟩ | ⟨-, hg⟩)
      · exact absurd hd' hd
      · exact hg

/-- **Strata cover with the degree-two `U₀` normal forms** (`K` algebraically closed of
characteristic `0`, `P` multi-affine). In the stratum `u = 0` this is the explicit normal form
`U0QuadNF` in total degree `≤ 2`; in total degree `≥ 3` it is a restatement, not a
classification. No separation (O2-E). Not an N2 or O2 classification; not BHCC. -/
theorem genericAgree_iff_strata_quadratic [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    GenericAgree (evalP P) ↔
      ∃ (u : Fin 8) (A R : MvPolynomial (Fin 8) K), P = A * R ∧ A.degreeOf 7 = 0 ∧
        Irreducible R ∧ R.vars = principalSupport u ∧
        strataForm u0Full SqOneNF MidNF SqThreeNF u R ∧
        ∃ v : Initial K, v.EightSlopeRegular (evalP P) := by
  have : Infinite K := IsAlgClosed.instInfinite
  exact genericAgree_iff_strata_of_full hP n2FullObligation_u0Full

end

end IntegrableSystems.CubeType
