module

public import IntegrableSystems.Classification.CubeTypeN2Symmetry
public import IntegrableSystems.Classification.CubeTypeTwistCharacters

/-!
# Direction-dependent face systems: candidate predicates for S3.N3

A *face system* puts its own equation on each of the eight 3-faces of the 4-cube (four lower
faces `ℓ`, four upper faces `i`), every face read in increasing-direction order and solved for
local slot `7`. The forward test, its regular domain and generic agreement are copied from the
single-equation versions (`Initial.Agree`, `Initial.EightSlopeRegular`, `GenericAgree`).

* `FaceSystem`, `FaceSystem.const`, `FaceSystem.MultiAffine`; `Initial.lowerSolveS`,
  `Initial.upperFaceS`, `Initial.topS`, `Initial.AgreeS`, `Initial.EightSlopeRegularS`,
  `GenericAgreeS`; constant systems reduce to the library notions (`genericAgreeS_const_iff`).
* The certificate polynomials of a system (`lowerBS`, …, `regPolyS`, `crossPolyS`), their
  evaluation, and the criterion `genericAgreeS_iff` with the obstruction
  `not_genericAgreeS_of_regular_disagree`.
* Candidate (α), relabelling: `FaceSystem.relabel`, `RelabelAgree`, `relabelAgree_const_iff`.
* Candidate (β), direction phases: `dirPhase`, `FaceSystem.dirTwist` (β-local),
  `FaceSystem.dirGauge` (β-gauge); `dirTwist_twoPower_counterexample` (β-local separates from
  generic agreement over `ℚ`).
* Comparison: the swapped edge-content product has no regular datum for any scalar phase
  (`not_eightSlopeRegularS_dirTwist_edgeContentSwap`, …), so relabelling is not contained in the
  direction-phase variants (`relabel_not_subset_dirPhase`).
* The gauge reading collapses: `genericAgreeS_dirGauge_iff` (multi-affine `Q`, all `m t ≠ 0`,
  any field), via the lattice gauge `Initial.gaugeScale`.

Scope: forward test on the 4-cube for direction-dependent face systems; every predicate is a
candidate definition, not the project's chosen definition. No classification of any variant,
not O2-F, not O2, no BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — face systems -/

/-- A face system: an equation on each lower face `ℓ` (`123, 124, 134, 234`) and each upper
face `i` (shifted in direction `i + 1`). Candidate definition for direction-dependent
consistency (S3.N3), not the project's chosen definition. -/
structure FaceSystem (K : Type*) where
  /-- Equation on lower face `ℓ`. -/
  lower : Fin 4 → (Fin 8 → K) → K
  /-- Equation on upper face `i`. -/
  upper : Fin 4 → (Fin 8 → K) → K

variable {K : Type*} [Field K]

namespace FaceSystem

/-- The constant system: the same equation `Q` on all eight faces. Project-local. -/
def const (Q : (Fin 8 → K) → K) : FaceSystem K := ⟨fun _ ↦ Q, fun _ ↦ Q⟩

/-- All eight face equations are multi-affine. Project-local. -/
def MultiAffine (S : FaceSystem K) : Prop :=
  (∀ ℓ, CubeType.MultiAffine (S.lower ℓ)) ∧ ∀ i, CubeType.MultiAffine (S.upper i)

end FaceSystem

namespace Initial

variable (S : FaceSystem K) (v : Initial K)

/-- The solved weight-three value of lower face `ℓ` of a system. Project-local. -/
def lowerSolveS (ℓ : Fin 4) : K := solve (S.lower ℓ) (v.lowerFace ℓ)

/-- The four upper faces of a system, with its solved lower values. Project-local. -/
def upperFaceS : Fin 4 → Fin 8 → K :=
  ![face v.x₁ v.x₁₂ v.x₁₃ v.x₁₄ (v.lowerSolveS S 0) (v.lowerSolveS S 1) (v.lowerSolveS S 2),
    face v.x₂ v.x₁₂ v.x₂₃ v.x₂₄ (v.lowerSolveS S 0) (v.lowerSolveS S 1) (v.lowerSolveS S 3),
    face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (v.lowerSolveS S 0) (v.lowerSolveS S 2) (v.lowerSolveS S 3),
    face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (v.lowerSolveS S 1) (v.lowerSolveS S 2) (v.lowerSolveS S 3)]

/-- The computed top of upper face `i` of a system. Project-local. -/
def topS (i : Fin 4) : K := solve (S.upper i) (v.upperFaceS S i)

/-- Agreement of the four tops of a system. Candidate definition (forward test of a face
system), not the project's chosen definition. -/
def AgreeS : Prop :=
  v.topS S 0 = v.topS S 1 ∧ v.topS S 0 = v.topS S 2 ∧ v.topS S 0 = v.topS S 3

/-- Nonzero slope on all eight faces of a system. Project-local. -/
def EightSlopeRegularS : Prop :=
  (∀ ℓ, slope (S.lower ℓ) (v.lowerFace ℓ) ≠ 0) ∧ ∀ i, slope (S.upper i) (v.upperFaceS S i) ≠ 0

end Initial

/-- **Generic agreement of a face system**: some nonzero `g` such that every point with
`g(z) ≠ 0` is eight-slope regular and agrees for `S`. Candidate definition of
direction-dependent consistency, not the project's chosen definition. -/
def GenericAgreeS (S : FaceSystem K) : Prop :=
  ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z : Fin 11 → K, eval z g ≠ 0 →
    (initialOfCoords z).EightSlopeRegularS S ∧ (initialOfCoords z).AgreeS S

section Const

variable (Q : (Fin 8 → K) → K) (v : Initial K)

/-- The upper faces of a constant system are the library's upper faces. -/
theorem upperFaceS_const (i : Fin 4) :
    v.upperFaceS (FaceSystem.const Q) i = v.upperFace Q i := by
  fin_cases i <;> rfl

/-- Agreement of a constant system is the library's agreement. -/
theorem agreeS_const_iff : v.AgreeS (FaceSystem.const Q) ↔ v.Agree Q := Iff.rfl

/-- Regularity of a constant system is the library's eight-slope regularity. -/
theorem eightSlopeRegularS_const_iff :
    v.EightSlopeRegularS (FaceSystem.const Q) ↔ v.EightSlopeRegular Q := by
  rw [eightSlopeRegular_iff]
  simp only [Initial.EightSlopeRegularS, upperFaceS_const]
  rfl

/-- **Constant systems**: generic agreement of `const Q` is generic agreement of `Q` (any
field, any `Q`). -/
theorem genericAgreeS_const_iff : GenericAgreeS (FaceSystem.const Q) ↔ GenericAgree Q := by
  simp only [GenericAgreeS, GenericAgree, eightSlopeRegularS_const_iff, agreeS_const_iff]

end Const

/-! ## The certificate polynomials of a face system -/

noncomputable section Certificates

variable (S : FaceSystem K)

/-- Constant term of lower face `ℓ` of a system in its last value. -/
def lowerBS (ℓ : Fin 4) : MvPolynomial (Fin 11) K := homog (S.lower ℓ) (lowerVec 0 ℓ) 1

/-- Slope of lower face `ℓ` of a system in its last value. -/
def lowerAS (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  homog (S.lower ℓ) (lowerVec 1 ℓ) 1 - lowerBS S ℓ

/-- Numerators of the seven upper-face pairs of a system, last entry `c`. -/
def upperNS (c : MvPolynomial (Fin 11) K) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 1, X 5, X 6, X 7, -lowerBS S 0, -lowerBS S 1, -lowerBS S 2, c],
    ![X 2, X 5, X 8, X 9, -lowerBS S 0, -lowerBS S 1, -lowerBS S 3, c],
    ![X 3, X 6, X 8, X 10, -lowerBS S 0, -lowerBS S 2, -lowerBS S 3, c],
    ![X 4, X 7, X 9, X 10, -lowerBS S 1, -lowerBS S 2, -lowerBS S 3, c]]

/-- Denominators of the seven upper-face pairs of a system, last entry `c`. -/
def upperDS (c : MvPolynomial (Fin 11) K) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![1, 1, 1, 1, lowerAS S 0, lowerAS S 1, lowerAS S 2, c],
    ![1, 1, 1, 1, lowerAS S 0, lowerAS S 1, lowerAS S 3, c],
    ![1, 1, 1, 1, lowerAS S 0, lowerAS S 2, lowerAS S 3, c],
    ![1, 1, 1, 1, lowerAS S 1, lowerAS S 2, lowerAS S 3, c]]

/-- Cleared constant term of upper face `i` of a system. -/
def upperBS (i : Fin 4) : MvPolynomial (Fin 11) K :=
  homog (S.upper i) (upperNS S 0 i) (upperDS S 1 i)

/-- Cleared slope of upper face `i` of a system. -/
def upperAS (i : Fin 4) : MvPolynomial (Fin 11) K :=
  homog (S.upper i) (upperNS S 1 i) (upperDS S 0 i)

/-- The regularity polynomial of a system. -/
def regPolyS : MvPolynomial (Fin 11) K := (∏ ℓ, lowerAS S ℓ) * ∏ i, upperAS S i

/-- The cross polynomial `C_ij` of a system. -/
def crossPolyS (i j : Fin 4) : MvPolynomial (Fin 11) K :=
  upperBS S i * upperAS S j - upperBS S j * upperAS S i

variable {S}

private theorem lowerFace_updateS (z : Fin 11 → K) (ℓ : Fin 4) (c : MvPolynomial (Fin 11) K) :
    update ((initialOfCoords z).lowerFace ℓ) 7 (eval z c) =
      fun j ↦ eval z (lowerVec c ℓ j) := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, lowerVec, initialOfCoords]

/-- Evaluation of the lower constant term of a system. -/
theorem eval_lowerBS (hS : S.MultiAffine) (z : Fin 11 → K) (ℓ : Fin 4) :
    eval z (lowerBS S ℓ) = S.lower ℓ (update ((initialOfCoords z).lowerFace ℓ) 7 0) := by
  have h := lowerFace_updateS z ℓ 0
  rw [map_zero] at h
  rw [lowerBS, eval_homog, h]
  simp only [Pi.one_apply, map_one]
  exact homog_one (hS.1 ℓ) _

/-- Evaluation of the lower slope of a system. -/
theorem eval_lowerAS (hS : S.MultiAffine) (z : Fin 11 → K) (ℓ : Fin 4) :
    eval z (lowerAS S ℓ) = slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) := by
  have h := lowerFace_updateS z ℓ 1
  rw [map_one] at h
  rw [lowerAS, map_sub, eval_lowerBS hS, slope, eval_homog, h]
  simp only [Pi.one_apply, map_one]
  congr 1
  exact homog_one (hS.1 ℓ) _

private theorem upperNS_eval (z : Fin 11 → K) (i : Fin 4) (c : MvPolynomial (Fin 11) K) :
    (fun j ↦ eval z (upperNS S c i j)) =
      update (fun j ↦ eval z (upperNS S 0 i j)) 7 (eval z c) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNS]

private theorem upperDS_eval (z : Fin 11 → K) (i : Fin 4) (c : MvPolynomial (Fin 11) K) :
    (fun j ↦ eval z (upperDS S c i j)) =
      update (fun j ↦ eval z (upperDS S 0 i j)) 7 (eval z c) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDS]

private theorem upper_scaledS (hS : S.MultiAffine) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k, slope (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0)
    (c : K) :
    homog (S.upper i) (update (fun j ↦ eval z (upperNS S 0 i j)) 7 c)
        (update (fun j ↦ eval z (upperDS S 0 i j)) 7 1) =
      (∏ k, slope (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k))) *
        S.upper i (update ((initialOfCoords z).upperFaceS S i) 7 c) := by
  have h0 := hreg 0
  have h1 := hreg 1
  have h2 := hreg 2
  rw [homog_scaled (hS.2 i) (f := update ((initialOfCoords z).upperFaceS S i) 7 c)]
  · congr 1
    fin_cases i <;> simp [Fin.prod_univ_eight, Fin.prod_univ_three, upperDS, upperLow,
      eval_lowerAS hS]
  · fin_cases i <;> intro j <;> fin_cases j <;> simp_all [upperDS, upperLow, eval_lowerAS hS]
  · fin_cases i <;> intro j <;> fin_cases j <;>
      simp_all [upperNS, upperDS, upperLow, eval_lowerAS hS, eval_lowerBS hS,
        Initial.upperFaceS, Initial.lowerSolveS, face, solve, mul_div_cancel₀, initialOfCoords]

/-- Evaluation of the upper constant term of a system, under nonzero entering lower slopes. -/
theorem eval_upperBS (hS : S.MultiAffine) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k,
      slope (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    eval z (upperBS S i) =
      (∏ k, slope (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k))) *
        S.upper i (update ((initialOfCoords z).upperFaceS S i) 7 0) := by
  rw [upperBS, eval_homog, upperNS_eval, upperDS_eval, map_zero, map_one,
    upper_scaledS hS z i hreg]

/-- Evaluation of the upper slope of a system, under nonzero entering lower slopes. -/
theorem eval_upperAS (hS : S.MultiAffine) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k,
      slope (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    eval z (upperAS S i) =
      (∏ k, slope (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k))) *
        slope (S.upper i) ((initialOfCoords z).upperFaceS S i) := by
  rw [upperAS, eval_homog, upperNS_eval, upperDS_eval, map_zero, map_one, homog_update_seven,
    upper_scaledS hS z i hreg, upper_scaledS hS z i hreg, slope]
  ring

/-- The computed top of upper face `i` of a system is `-eval Bp_i / eval Ap_i`. -/
theorem solve_upperFaceS_eq (hS : S.MultiAffine) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k,
      slope (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    solve (S.upper i) ((initialOfCoords z).upperFaceS S i) =
      -eval z (upperBS S i) / eval z (upperAS S i) := by
  rw [eval_upperBS hS z i hreg, eval_upperAS hS z i hreg, solve, neg_div, neg_div,
    mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hreg k)]

/-- **The regularity polynomial of a system**: `eval z G_S ≠ 0` iff the datum is eight-slope
regular for `S`. -/
theorem eval_regPolyS_ne_zero_iff (hS : S.MultiAffine) (z : Fin 11 → K) :
    eval z (regPolyS S) ≠ 0 ↔ (initialOfCoords z).EightSlopeRegularS S := by
  rw [Initial.EightSlopeRegularS, regPolyS, map_mul, map_prod, map_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, eval_lowerAS hS]
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨hl, fun i ↦ ?_⟩
    have := hu i
    rw [eval_upperAS hS z i fun k ↦ hl _] at this
    exact right_ne_zero_of_mul this
  · rintro ⟨hl, hu⟩
    refine ⟨hl, fun i ↦ ?_⟩
    rw [eval_upperAS hS z i fun k ↦ hl _]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl _) (hu i)

/-- **Agreement of a system at a regular point** iff its three cross polynomials vanish
there. -/
theorem agreeS_iff_cross_eval (hS : S.MultiAffine) {z : Fin 11 → K}
    (hz : eval z (regPolyS S) ≠ 0) :
    (initialOfCoords z).AgreeS S ↔
      eval z (crossPolyS S 0 1) = 0 ∧ eval z (crossPolyS S 0 2) = 0 ∧
        eval z (crossPolyS S 0 3) = 0 := by
  have hr := (eval_regPolyS_ne_zero_iff hS z).mp hz
  have hA : ∀ i, eval z (upperAS S i) ≠ 0 := fun i ↦ by
    rw [eval_upperAS hS z i fun k ↦ hr.1 _]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr.1 _) (hr.2 i)
  have key : ∀ j, (initialOfCoords z).topS S 0 = (initialOfCoords z).topS S j ↔
      eval z (crossPolyS S 0 j) = 0 := fun j ↦ by
    rw [Initial.topS, Initial.topS, solve_upperFaceS_eq hS z 0 fun k ↦ hr.1 _,
      solve_upperFaceS_eq hS z j fun k ↦ hr.1 _, crossPolyS, map_sub, map_mul, map_mul, neg_div,
      neg_div, neg_inj, div_eq_div_iff (hA 0) (hA j), sub_eq_zero]
  exact Iff.and (key 1) (Iff.and (key 2) (key 3))

/-- **Exact polynomial criterion for generic agreement of a system**: over an infinite field,
for multi-affine `S`, `GenericAgreeS S` iff `G_S ≠ 0` and its three cross polynomials are
zero. Scope: a criterion only. -/
theorem genericAgreeS_iff [Infinite K] (hS : S.MultiAffine) :
    GenericAgreeS S ↔ regPolyS S ≠ 0 ∧ crossPolyS S 0 1 = 0 ∧ crossPolyS S 0 2 = 0 ∧
      crossPolyS S 0 3 = 0 := by
  constructor
  · rintro ⟨g, hg, hgz⟩
    have hG : ∀ z, eval z g ≠ 0 → eval z (regPolyS S) ≠ 0 := fun z hz ↦
      (eval_regPolyS_ne_zero_iff hS z).mpr (hgz z hz).1
    have hC : ∀ z, eval z g ≠ 0 → eval z (crossPolyS S 0 1) = 0 ∧
        eval z (crossPolyS S 0 2) = 0 ∧ eval z (crossPolyS S 0 3) = 0 := fun z hz ↦
      (agreeS_iff_cross_eval hS (hG z hz)).mp (hgz z hz).2
    obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hg
    refine ⟨fun h ↦ hG z₀ hz₀ (by rw [h, map_zero]), ?_, ?_, ?_⟩
    · exact eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ (hC z hz).1
    · exact eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ (hC z hz).2.1
    · exact eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ (hC z hz).2.2
  · rintro ⟨hG, h1, h2, h3⟩
    refine ⟨regPolyS S, hG, fun z hz ↦ ⟨(eval_regPolyS_ne_zero_iff hS z).mp hz, ?_⟩⟩
    rw [agreeS_iff_cross_eval hS hz, h1, h2, h3, map_zero]
    exact ⟨rfl, rfl, rfl⟩

/-- **A regular disagreeing datum excludes generic agreement of a system** (infinite field,
multi-affine `S`). -/
theorem not_genericAgreeS_of_regular_disagree [Infinite K] (hS : S.MultiAffine) (v : Initial K)
    (hr : v.EightSlopeRegularS S) (hne : ¬ v.AgreeS S) : ¬ GenericAgreeS S := by
  intro h
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  obtain ⟨-, h1, h2, h3⟩ := (genericAgreeS_iff hS).mp h
  have hG : eval z (regPolyS S) ≠ 0 := (eval_regPolyS_ne_zero_iff hS z).mpr hr
  refine hne ((agreeS_iff_cross_eval hS hG).mpr ?_)
  rw [h1, h2, h3, map_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- Generic agreement of a system gives an eight-slope regular datum (infinite field). -/
theorem exists_regularS_of_genericAgreeS [Infinite K] (h : GenericAgreeS S) :
    ∃ v : Initial K, v.EightSlopeRegularS S := by
  obtain ⟨g, hg, hgz⟩ := h
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  exact ⟨_, (hgz z hz).1⟩

end Certificates

/-! ## Candidate (α): relabelling -/

namespace FaceSystem

/-- The relabelled system: lower face `ℓ` carries `f ↦ Q (f ∘ πL ℓ)`, upper face `i` carries
`f ↦ Q (f ∘ πU i)`. Candidate definition (variant α, relabelling), not the project's chosen
definition. -/
def relabel (Q : (Fin 8 → K) → K) (πL πU : Fin 4 → Equiv.Perm (Fin 8)) : FaceSystem K :=
  ⟨fun ℓ f ↦ Q (f ∘ πL ℓ), fun i f ↦ Q (f ∘ πU i)⟩

end FaceSystem

/-- Generic agreement of a relabelled system. Candidate definition (variant α, relabelling),
not the project's chosen definition. -/
def RelabelAgree (Q : (Fin 8 → K) → K) (πL πU : Fin 4 → Equiv.Perm (Fin 8)) : Prop :=
  GenericAgreeS (FaceSystem.relabel Q πL πU)

omit [Field K] in
/-- A constant relabelling assignment is the constant system of the relabelled equation. -/
theorem relabel_const (Q : (Fin 8 → K) → K) (π : Equiv.Perm (Fin 8)) :
    FaceSystem.relabel Q (fun _ ↦ π) (fun _ ↦ π) = FaceSystem.const fun f ↦ Q (f ∘ π) := rfl

/-- **Constant assignments reduce to generic agreement** of the relabelled equation. -/
theorem relabelAgree_const_iff (Q : (Fin 8 → K) → K) (π : Equiv.Perm (Fin 8)) :
    RelabelAgree Q (fun _ ↦ π) (fun _ ↦ π) ↔ GenericAgree fun f ↦ Q (f ∘ π) := by
  rw [RelabelAgree, relabel_const, genericAgreeS_const_iff]

/-! ## Candidate (β): direction phases -/

/-- The direction triples of the four lower faces `012, 013, 023, 123`. -/
def lowerTriple : Fin 4 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]

/-- The direction triples of the four upper faces `123, 023, 013, 012` (complement of `i`). -/
def upperTriple : Fin 4 → Fin 3 → Fin 4 := ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]

/-- The direction phase of a triple: at local slot `e`, the product of `m t` over the
directions `t` of `e`. Candidate ingredient (variant β), not the project's chosen definition. -/
def dirPhase (m : Fin 4 → K) (T : Fin 3 → Fin 4) : Fin 8 → K :=
  ![1, m (T 0), m (T 1), m (T 2), m (T 0) * m (T 1), m (T 0) * m (T 2), m (T 1) * m (T 2),
    m (T 0) * m (T 1) * m (T 2)]

namespace FaceSystem

/-- The direction-twisted system: each face carries the value twist of `Q` by the phase of its
direction triple only. Candidate definition (variant β-local), not the project's chosen
definition. -/
def dirTwist (Q : (Fin 8 → K) → K) (m : Fin 4 → K) : FaceSystem K :=
  ⟨fun ℓ ↦ twist (dirPhase m (lowerTriple ℓ)) Q, fun i ↦ twist (dirPhase m (upperTriple i)) Q⟩

/-- The gauge system: as `dirTwist`, with the base point `e_i` of upper face `i` contributing
`m i` (lattice gauge `u(v) = m^v w(v)`). Candidate definition (variant β-gauge), not the
project's chosen definition. -/
def dirGauge (Q : (Fin 8 → K) → K) (m : Fin 4 → K) : FaceSystem K :=
  ⟨fun ℓ ↦ twist (dirPhase m (lowerTriple ℓ)) Q,
    fun i ↦ twist (fun e ↦ m i * dirPhase m (upperTriple i) e) Q⟩

end FaceSystem

/-- The trivial phase is `1`. -/
theorem dirPhase_one (T : Fin 3 → Fin 4) : dirPhase (1 : Fin 4 → K) T = 1 := by
  ext e; fin_cases e <;> simp [dirPhase]

/-- The trivial direction twist is the constant system. -/
theorem dirTwist_one (Q : (Fin 8 → K) → K) :
    FaceSystem.dirTwist Q (1 : Fin 4 → K) = FaceSystem.const Q := by
  simp only [FaceSystem.dirTwist, dirPhase_one, twist_one, FaceSystem.const]

/-- The trivial gauge is the constant system. -/
theorem dirGauge_one (Q : (Fin 8 → K) → K) :
    FaceSystem.dirGauge Q (1 : Fin 4 → K) = FaceSystem.const Q := by
  have h : ∀ i : Fin 4, (fun e ↦ (1 : Fin 4 → K) i * dirPhase 1 (upperTriple i) e) = 1 :=
    fun i ↦ funext fun e ↦ by simp [dirPhase_one]
  unfold FaceSystem.dirGauge FaceSystem.const
  congr 1
  · funext ℓ; rw [dirPhase_one, twist_one]
  · funext i; rw [h i, twist_one]

namespace FaceSystem

/-- Direction twists of a multi-affine equation are multi-affine systems. -/
theorem multiAffine_dirTwist {Q : (Fin 8 → K) → K} (hQ : CubeType.MultiAffine Q)
    (m : Fin 4 → K) : (dirTwist Q m).MultiAffine :=
  ⟨fun _ ↦ multiAffine_twist _ hQ, fun _ ↦ multiAffine_twist _ hQ⟩

/-- Gauge systems of a multi-affine equation are multi-affine systems. -/
theorem multiAffine_dirGauge {Q : (Fin 8 → K) → K} (hQ : CubeType.MultiAffine Q)
    (m : Fin 4 → K) : (dirGauge Q m).MultiAffine :=
  ⟨fun _ ↦ multiAffine_twist _ hQ, fun _ ↦ multiAffine_twist _ hQ⟩

private theorem multiAffine_comp {Q : (Fin 8 → K) → K} (hQ : CubeType.MultiAffine Q)
    (π : Equiv.Perm (Fin 8)) : CubeType.MultiAffine fun f ↦ Q (f ∘ π) := by
  intro f j y
  simp only [update_comp_equiv]
  exact hQ _ _ _

/-- Relabelled systems of a multi-affine equation are multi-affine systems. -/
theorem multiAffine_relabel {Q : (Fin 8 → K) → K} (hQ : CubeType.MultiAffine Q)
    (πL πU : Fin 4 → Equiv.Perm (Fin 8)) : (relabel Q πL πU).MultiAffine :=
  ⟨fun ℓ ↦ multiAffine_comp hQ (πL ℓ), fun i ↦ multiAffine_comp hQ (πU i)⟩

end FaceSystem

/-! ## β-local separates from generic agreement -/

section Separation

/-- The equation `∏ (1 + f_j) - 1`. -/
private abbrev Q₀ : (Fin 8 → ℚ) → ℚ := twoPower 1 (-1) 1 1 0 1

private theorem q₀_twist_face (χ : Fin 8 → ℚ) (p q r s t u n y : ℚ) :
    twist χ Q₀ (update (face p q r s t u n) 7 y) =
      (1 + χ 0 * p) * (1 + χ 1 * q) * (1 + χ 2 * r) * (1 + χ 3 * s) * (1 + χ 4 * t) *
        (1 + χ 5 * u) * (1 + χ 6 * n) * (1 + χ 7 * y) - 1 := by
  simp [twist, twoPower, Fin.prod_univ_eight, face, update]
  ring

private theorem q₀_slope (χ : Fin 8 → ℚ) (p q r s t u n : ℚ) :
    slope (twist χ Q₀) (face p q r s t u n) =
      (1 + χ 0 * p) * (1 + χ 1 * q) * (1 + χ 2 * r) * (1 + χ 3 * s) * (1 + χ 4 * t) *
        (1 + χ 5 * u) * (1 + χ 6 * n) * χ 7 := by
  rw [slope, q₀_twist_face, q₀_twist_face]
  ring

private theorem q₀_solve (χ : Fin 8 → ℚ) (p q r s t u n : ℚ) :
    solve (twist χ Q₀) (face p q r s t u n) =
      -((1 + χ 0 * p) * (1 + χ 1 * q) * (1 + χ 2 * r) * (1 + χ 3 * s) * (1 + χ 4 * t) *
        (1 + χ 5 * u) * (1 + χ 6 * n) - 1) /
      ((1 + χ 0 * p) * (1 + χ 1 * q) * (1 + χ 2 * r) * (1 + χ 3 * s) * (1 + χ 4 * t) *
        (1 + χ 5 * u) * (1 + χ 6 * n) * χ 7) := by
  rw [solve, q₀_slope, q₀_twist_face, mul_zero, add_zero, mul_one]

/-- The separating datum: `x₁ = 1`, all other values `0`. -/
private def sepDatum : Initial ℚ := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private abbrev sepM : Fin 4 → ℚ := ![2, 1, 1, 1]

private abbrev sepSys : FaceSystem ℚ := FaceSystem.dirTwist Q₀ sepM

private theorem sep_lowerFace :
    sepDatum.lowerFace 0 = face 0 1 0 0 0 0 0 ∧ sepDatum.lowerFace 1 = face 0 1 0 0 0 0 0 ∧
      sepDatum.lowerFace 2 = face 0 1 0 0 0 0 0 ∧ sepDatum.lowerFace 3 = face 0 0 0 0 0 0 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem sep_lower :
    sepDatum.lowerSolveS sepSys 0 = -1 / 3 ∧ sepDatum.lowerSolveS sepSys 1 = -1 / 3 ∧
      sepDatum.lowerSolveS sepSys 2 = -1 / 3 ∧ sepDatum.lowerSolveS sepSys 3 = 0 := by
  obtain ⟨l0, l1, l2, l3⟩ := sep_lowerFace
  simp only [Initial.lowerSolveS, FaceSystem.dirTwist, l0, l1, l2, l3, q₀_solve]
  simp [dirPhase, lowerTriple]
  norm_num

private theorem sep_upperFace :
    sepDatum.upperFaceS sepSys 0 = face 1 0 0 0 (-1 / 3) (-1 / 3) (-1 / 3) ∧
      sepDatum.upperFaceS sepSys 1 = face 0 0 0 0 (-1 / 3) (-1 / 3) 0 ∧
      sepDatum.upperFaceS sepSys 2 = face 0 0 0 0 (-1 / 3) (-1 / 3) 0 ∧
      sepDatum.upperFaceS sepSys 3 = face 0 0 0 0 (-1 / 3) (-1 / 3) 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := sep_lower
  refine ⟨?_, ?_, ?_, ?_⟩
  · show face 1 0 0 0 (sepDatum.lowerSolveS sepSys 0) (sepDatum.lowerSolveS sepSys 1)
      (sepDatum.lowerSolveS sepSys 2) = _
    rw [h0, h1, h2]
  · show face 0 0 0 0 (sepDatum.lowerSolveS sepSys 0) (sepDatum.lowerSolveS sepSys 1)
      (sepDatum.lowerSolveS sepSys 3) = _
    rw [h0, h1, h3]
  · show face 0 0 0 0 (sepDatum.lowerSolveS sepSys 0) (sepDatum.lowerSolveS sepSys 2)
      (sepDatum.lowerSolveS sepSys 3) = _
    rw [h0, h2, h3]
  · show face 0 0 0 0 (sepDatum.lowerSolveS sepSys 1) (sepDatum.lowerSolveS sepSys 2)
      (sepDatum.lowerSolveS sepSys 3) = _
    rw [h1, h2, h3]

private theorem sep_regular_tops :
    sepDatum.EightSlopeRegularS sepSys ∧ sepDatum.topS sepSys 0 = 11 / 16 ∧
      sepDatum.topS sepSys 1 = 4 := by
  obtain ⟨l0, l1, l2, l3⟩ := sep_lowerFace
  obtain ⟨u0, u1, u2, u3⟩ := sep_upperFace
  have hl : ∀ ℓ : Fin 4,
      slope (twist (dirPhase sepM (lowerTriple ℓ)) Q₀) (sepDatum.lowerFace ℓ) ≠ 0 := by
    intro ℓ
    fin_cases ℓ
    · show slope (twist (dirPhase sepM (lowerTriple 0)) Q₀) (sepDatum.lowerFace 0) ≠ 0
      rw [l0, q₀_slope]; norm_num [dirPhase, lowerTriple]
    · show slope (twist (dirPhase sepM (lowerTriple 1)) Q₀) (sepDatum.lowerFace 1) ≠ 0
      rw [l1, q₀_slope]; norm_num [dirPhase, lowerTriple]
    · show slope (twist (dirPhase sepM (lowerTriple 2)) Q₀) (sepDatum.lowerFace 2) ≠ 0
      rw [l2, q₀_slope]; norm_num [dirPhase, lowerTriple]
    · show slope (twist (dirPhase sepM (lowerTriple 3)) Q₀) (sepDatum.lowerFace 3) ≠ 0
      rw [l3, q₀_slope]; norm_num [dirPhase, lowerTriple]
  have hu : ∀ i : Fin 4,
      slope (twist (dirPhase sepM (upperTriple i)) Q₀) (sepDatum.upperFaceS sepSys i) ≠ 0 := by
    intro i
    fin_cases i
    · show slope (twist (dirPhase sepM (upperTriple 0)) Q₀) (sepDatum.upperFaceS sepSys 0) ≠ 0
      rw [u0, q₀_slope]; norm_num [dirPhase, upperTriple]
    · show slope (twist (dirPhase sepM (upperTriple 1)) Q₀) (sepDatum.upperFaceS sepSys 1) ≠ 0
      rw [u1, q₀_slope]; norm_num [dirPhase, upperTriple]
    · show slope (twist (dirPhase sepM (upperTriple 2)) Q₀) (sepDatum.upperFaceS sepSys 2) ≠ 0
      rw [u2, q₀_slope]; norm_num [dirPhase, upperTriple]
    · show slope (twist (dirPhase sepM (upperTriple 3)) Q₀) (sepDatum.upperFaceS sepSys 3) ≠ 0
      rw [u3, q₀_slope]; norm_num [dirPhase, upperTriple]
  refine ⟨⟨hl, hu⟩, ?_, ?_⟩
  · show solve (twist (dirPhase sepM (upperTriple 0)) Q₀) (sepDatum.upperFaceS sepSys 0) = _
    rw [u0, q₀_solve]; norm_num [dirPhase, upperTriple]
  · show solve (twist (dirPhase sepM (upperTriple 1)) Q₀) (sepDatum.upperFaceS sepSys 1) = _
    rw [u1, q₀_solve]; norm_num [dirPhase, upperTriple]

/-- **β-local separates from generic agreement**: over `ℚ`, `Q₀ = twoPower 1 (-1) 1 1 0 1`
(i.e. `∏ (1 + f_j) - 1`) has generic agreement, while its direction twist by `m = (2, 1, 1, 1)`
has no generic agreement as a face system (the datum `x₁ = 1`, all other values `0`, is
eight-slope regular with tops `11/16 ≠ 4`). Scope: one explicit packet; candidate variant
β-local only. -/
theorem dirTwist_twoPower_counterexample :
    GenericAgree (twoPower (1 : ℚ) (-1) 1 1 0 1) ∧
      ¬ GenericAgreeS (FaceSystem.dirTwist (twoPower (1 : ℚ) (-1) 1 1 0 1) ![2, 1, 1, 1]) := by
  refine ⟨checkerboard_twist_counterexample.1, ?_⟩
  obtain ⟨hreg, ht0, ht1⟩ := sep_regular_tops
  refine not_genericAgreeS_of_regular_disagree
    (FaceSystem.multiAffine_dirTwist (twoPower_multiAffine _ _ _ _ _ _) _) sepDatum hreg ?_
  rintro ⟨h, -, -⟩
  rw [ht0, ht1] at h
  norm_num at h

end Separation

/-! ## Comparison: relabelling is not contained in the direction phases -/

section EdgeSwap

/-- The swapped edge-content product `(f₄ - f₂)(f₇ - f₅)` (the `T₁₂`-image of `edgeContent`).
Project-local counterexample for the comparison of candidate variants. -/
abbrev edgeContentSwap : (Fin 8 → K) → K := fun f ↦ edgeContent (f ∘ Symmetry.gen 1)

private theorem swapTwist_slope (χ : Fin 8 → K) (a b c d e f g : K) :
    slope (twist χ edgeContentSwap) (face a b c d e f g) = χ 7 * (χ 4 * e - χ 2 * c) := by
  simp [slope, twist, edgeContent_comp_gen_one, face, update]
  ring

private theorem swapTwist_solve (χ : Fin 8 → K) {a b c d e f g : K}
    (h : χ 7 * (χ 4 * e - χ 2 * c) ≠ 0) :
    solve (twist χ edgeContentSwap) (face a b c d e f g) = χ 5 * f / χ 7 := by
  have h7 : χ 7 ≠ 0 := left_ne_zero_of_mul h
  have he : χ 4 * e - χ 2 * c ≠ 0 := right_ne_zero_of_mul h
  rw [solve, swapTwist_slope]
  simp only [twist, edgeContent_comp_gen_one, face, update]
  simp
  field_simp

/-- **The swapped edge-content product has no regular datum for any direction twist**, over
every field and for every `m` (no hypothesis on `m` is needed: a nonzero lower slope forces
`m₀ m₁ m₂ ≠ 0`). Lower face `0` solves `x₁₂₃ = x₁₃ / m₁`, and the slope of upper face `0` then
vanishes. -/
theorem not_eightSlopeRegularS_dirTwist_edgeContentSwap (m : Fin 4 → K) (v : Initial K) :
    ¬ v.EightSlopeRegularS (FaceSystem.dirTwist edgeContentSwap m) := by
  rintro ⟨hl, hu⟩
  have h0 : slope (twist (dirPhase m (lowerTriple 0)) edgeContentSwap)
      (face v.x v.x₁ v.x₂ v.x₃ v.x₁₂ v.x₁₃ v.x₂₃) ≠ 0 := hl 0
  rw [swapTwist_slope] at h0
  have e : v.lowerSolveS (FaceSystem.dirTwist edgeContentSwap m) 0 =
      dirPhase m (lowerTriple 0) 5 * v.x₁₃ / dirPhase m (lowerTriple 0) 7 :=
    swapTwist_solve _ h0
  have hU : slope (twist (dirPhase m (upperTriple 0)) edgeContentSwap)
      (face v.x₁ v.x₁₂ v.x₁₃ v.x₁₄ (v.lowerSolveS (FaceSystem.dirTwist edgeContentSwap m) 0)
        (v.lowerSolveS (FaceSystem.dirTwist edgeContentSwap m) 1)
        (v.lowerSolveS (FaceSystem.dirTwist edgeContentSwap m) 2)) ≠ 0 := hu 0
  rw [swapTwist_slope, e] at hU
  simp only [dirPhase, lowerTriple, upperTriple, Matrix.cons_val] at h0 hU
  have hm : m 0 * m 1 * m 2 ≠ 0 := left_ne_zero_of_mul h0
  have hm0 : m 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hm)
  have hm1 : m 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hm)
  have hm2 : m 2 ≠ 0 := right_ne_zero_of_mul hm
  apply hU
  field_simp
  ring

/-- **The swapped edge-content product has no regular datum for any gauge system**, over
every field and for every `m`. -/
theorem not_eightSlopeRegularS_dirGauge_edgeContentSwap (m : Fin 4 → K) (v : Initial K) :
    ¬ v.EightSlopeRegularS (FaceSystem.dirGauge edgeContentSwap m) := by
  rintro ⟨hl, hu⟩
  have h0 : slope (twist (dirPhase m (lowerTriple 0)) edgeContentSwap)
      (face v.x v.x₁ v.x₂ v.x₃ v.x₁₂ v.x₁₃ v.x₂₃) ≠ 0 := hl 0
  rw [swapTwist_slope] at h0
  have e : v.lowerSolveS (FaceSystem.dirGauge edgeContentSwap m) 0 =
      dirPhase m (lowerTriple 0) 5 * v.x₁₃ / dirPhase m (lowerTriple 0) 7 :=
    swapTwist_solve _ h0
  have hU : slope (twist (fun e ↦ m 0 * dirPhase m (upperTriple 0) e) edgeContentSwap)
      (face v.x₁ v.x₁₂ v.x₁₃ v.x₁₄ (v.lowerSolveS (FaceSystem.dirGauge edgeContentSwap m) 0)
        (v.lowerSolveS (FaceSystem.dirGauge edgeContentSwap m) 1)
        (v.lowerSolveS (FaceSystem.dirGauge edgeContentSwap m) 2)) ≠ 0 := hu 0
  rw [swapTwist_slope, e] at hU
  simp only [dirPhase, lowerTriple, upperTriple, Matrix.cons_val] at h0 hU
  have hm : m 0 * m 1 * m 2 ≠ 0 := left_ne_zero_of_mul h0
  have hm0 : m 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hm)
  have hm1 : m 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hm)
  have hm2 : m 2 ≠ 0 := right_ne_zero_of_mul hm
  apply hU
  field_simp
  ring

/-- Over an infinite field, no direction twist of the swapped edge-content product has
generic agreement as a face system. -/
theorem not_genericAgreeS_dirTwist_edgeContentSwap [Infinite K] (m : Fin 4 → K) :
    ¬ GenericAgreeS (FaceSystem.dirTwist edgeContentSwap m) := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_regularS_of_genericAgreeS h
  exact not_eightSlopeRegularS_dirTwist_edgeContentSwap m v hv

/-- Over an infinite field, no gauge system of the swapped edge-content product has generic
agreement as a face system. -/
theorem not_genericAgreeS_dirGauge_edgeContentSwap [Infinite K] (m : Fin 4 → K) :
    ¬ GenericAgreeS (FaceSystem.dirGauge edgeContentSwap m) := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_regularS_of_genericAgreeS h
  exact not_eightSlopeRegularS_dirGauge_edgeContentSwap m v hv

/-- The constant `T₁₂` relabelling of the swapped edge-content product has generic agreement
(any field): it is the constant system of `edgeContent`. -/
theorem relabelAgree_edgeContentSwap :
    RelabelAgree (edgeContentSwap (K := K)) (fun _ ↦ Symmetry.gen 1)
      (fun _ ↦ Symmetry.gen 1) := by
  rw [relabelAgree_const_iff]
  exact genericAgree_edgeContent

/-- **Relabelling is not contained in the direction-phase variants**: over an infinite field
there is a multi-affine `Q` (the swapped edge-content product) with a relabelling assignment
of generic agreement, while no scalar direction phase `m` (either reading) gives a system with
generic agreement. Scope: compares candidate variants α, β-local, β-gauge; not a
classification. -/
theorem relabel_not_subset_dirPhase [Infinite K] :
    ∃ Q : (Fin 8 → K) → K, MultiAffine Q ∧
      RelabelAgree Q (fun _ ↦ Symmetry.gen 1) (fun _ ↦ Symmetry.gen 1) ∧
      ∀ m : Fin 4 → K, ¬ GenericAgreeS (FaceSystem.dirTwist Q m) ∧
        ¬ GenericAgreeS (FaceSystem.dirGauge Q m) :=
  ⟨edgeContentSwap, FaceSystem.multiAffine_comp edgeContent_multiAffine _,
    relabelAgree_edgeContentSwap,
    fun m ↦ ⟨not_genericAgreeS_dirTwist_edgeContentSwap m,
      not_genericAgreeS_dirGauge_edgeContentSwap m⟩⟩

end EdgeSwap

/-! ## The gauge reading collapses to generic agreement -/

section Gauge

/-- The lattice gauge of a datum: each of the eleven values is multiplied by `m^v`, the product
of `m t` over the directions `t` of its vertex. Project-local. -/
def Initial.gaugeScale (m : Fin 4 → K) (w : Initial K) : Initial K :=
  ⟨w.x, m 0 * w.x₁, m 1 * w.x₂, m 2 * w.x₃, m 3 * w.x₄, m 0 * m 1 * w.x₁₂, m 0 * m 2 * w.x₁₃,
    m 0 * m 3 * w.x₁₄, m 1 * m 2 * w.x₂₃, m 1 * m 3 * w.x₂₄, m 2 * m 3 * w.x₃₄⟩

variable {Q : (Fin 8 → K) → K}

private theorem twist_update_seven (χ : Fin 8 → K) (f : Fin 8 → K) (y : K) :
    (fun j ↦ χ j * update f 7 y j) = update (fun j ↦ χ j * f j) 7 (χ 7 * y) := by
  ext j
  by_cases hj : j = 7
  · subst hj; simp
  · simp [update_of_ne hj]

private theorem twist_slope_eq (hQ : MultiAffine Q) (χ f : Fin 8 → K) :
    slope (twist χ Q) f = χ 7 * slope Q (fun j ↦ χ j * f j) := by
  simp only [slope, twist, twist_update_seven, mul_one, mul_zero]
  rw [hQ _ 7 (χ 7)]
  ring

private theorem twist_solve_eq (hQ : MultiAffine Q) (χ f : Fin 8 → K) :
    solve (twist χ Q) f = solve Q (fun j ↦ χ j * f j) / χ 7 := by
  rw [solve, solve, twist_slope_eq hQ, div_div, mul_comm (χ 7)]
  simp only [twist, twist_update_seven, mul_zero]

private theorem gauge_lowerFace (m : Fin 4 → K) (w : Initial K) (ℓ : Fin 4) :
    (fun j ↦ dirPhase m (lowerTriple ℓ) j * w.lowerFace ℓ j) =
      (w.gaugeScale m).lowerFace ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [dirPhase, lowerTriple, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, Initial.gaugeScale]

private theorem gauge_lowerSolve (hQ : MultiAffine Q) (m : Fin 4 → K) (w : Initial K)
    (ℓ : Fin 4) :
    w.lowerSolveS (FaceSystem.dirGauge Q m) ℓ =
      solve Q ((w.gaugeScale m).lowerFace ℓ) / dirPhase m (lowerTriple ℓ) 7 := by
  rw [Initial.lowerSolveS, ← gauge_lowerFace]
  exact twist_solve_eq hQ _ _

private theorem gauge_upperFace (hQ : MultiAffine Q) {m : Fin 4 → K} (hm : ∀ t, m t ≠ 0)
    (w : Initial K) (i : Fin 4) :
    (fun j ↦ (m i * dirPhase m (upperTriple i) j) * w.upperFaceS (FaceSystem.dirGauge Q m) i j) =
      (w.gaugeScale m).upperFace Q i := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [dirPhase, upperTriple, lowerTriple, Initial.upperFaceS, gauge_lowerSolve hQ,
      Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
      Initial.lowerFace, face, Initial.gaugeScale] <;>
    field_simp <;> simp

private theorem gauge_regular_iff (hQ : MultiAffine Q) {m : Fin 4 → K} (hm : ∀ t, m t ≠ 0)
    (w : Initial K) :
    w.EightSlopeRegularS (FaceSystem.dirGauge Q m) ↔ (w.gaugeScale m).EightSlopeRegular Q := by
  have hl : ∀ ℓ, slope ((FaceSystem.dirGauge Q m).lower ℓ) (w.lowerFace ℓ) =
      dirPhase m (lowerTriple ℓ) 7 * slope Q ((w.gaugeScale m).lowerFace ℓ) := fun ℓ ↦ by
    rw [show (FaceSystem.dirGauge Q m).lower ℓ = twist (dirPhase m (lowerTriple ℓ)) Q from rfl,
      twist_slope_eq hQ, ← gauge_lowerFace]
  have hu : ∀ i, slope ((FaceSystem.dirGauge Q m).upper i)
      (w.upperFaceS (FaceSystem.dirGauge Q m) i) =
      (m i * dirPhase m (upperTriple i) 7) * slope Q ((w.gaugeScale m).upperFace Q i) :=
    fun i ↦ by
      rw [show (FaceSystem.dirGauge Q m).upper i =
          twist (fun e ↦ m i * dirPhase m (upperTriple i) e) Q from rfl,
        twist_slope_eq hQ, ← gauge_upperFace hQ hm]
  have hc : ∀ ℓ, dirPhase m (lowerTriple ℓ) 7 ≠ 0 := by
    intro ℓ; fin_cases ℓ <;> simp [dirPhase, lowerTriple, hm]
  have hd : ∀ i, m i * dirPhase m (upperTriple i) 7 ≠ 0 := by
    intro i; fin_cases i <;> simp [dirPhase, upperTriple, hm]
  rw [eightSlopeRegular_iff]
  simp only [Initial.EightSlopeRegularS, hl, hu]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨fun ℓ ↦ right_ne_zero_of_mul (a ℓ), fun i ↦ right_ne_zero_of_mul (b i)⟩,
    fun ⟨a, b⟩ ↦ ⟨fun ℓ ↦ mul_ne_zero (hc ℓ) (a ℓ), fun i ↦ mul_ne_zero (hd i) (b i)⟩⟩

private theorem gauge_topS (hQ : MultiAffine Q) {m : Fin 4 → K} (hm : ∀ t, m t ≠ 0)
    (w : Initial K) (i : Fin 4) :
    w.topS (FaceSystem.dirGauge Q m) i =
      solve Q ((w.gaugeScale m).upperFace Q i) / (m 0 * m 1 * m 2 * m 3) := by
  have hden : m i * dirPhase m (upperTriple i) 7 = m 0 * m 1 * m 2 * m 3 := by
    fin_cases i <;> simp [dirPhase, upperTriple] <;> ring
  rw [Initial.topS, show (FaceSystem.dirGauge Q m).upper i =
      twist (fun e ↦ m i * dirPhase m (upperTriple i) e) Q from rfl,
    twist_solve_eq hQ, ← gauge_upperFace hQ hm, ← hden]

private theorem gauge_agree_iff (hQ : MultiAffine Q) {m : Fin 4 → K} (hm : ∀ t, m t ≠ 0)
    (w : Initial K) :
    w.AgreeS (FaceSystem.dirGauge Q m) ↔ (w.gaugeScale m).Agree Q := by
  have hM : m 0 * m 1 * m 2 * m 3 ≠ 0 := by simp [hm]
  simp only [Initial.AgreeS, gauge_topS hQ hm, div_left_inj' hM]
  rfl

/-- The coordinate scales of `Initial.gaugeScale`, in the field order of `initialOfCoords`. -/
private def gaugeCoord (m : Fin 4 → K) : Fin 11 → K :=
  ![1, m 0, m 1, m 2, m 3, m 0 * m 1, m 0 * m 2, m 0 * m 3, m 1 * m 2, m 1 * m 3, m 2 * m 3]

private theorem initialOfCoords_gauge (m : Fin 4 → K) (z : Fin 11 → K) :
    initialOfCoords (fun k ↦ gaugeCoord m k * z k) = (initialOfCoords z).gaugeScale m := by
  simp [initialOfCoords, gaugeCoord, Initial.gaugeScale, mul_assoc]

private theorem gaugeCoord_ne_zero {m : Fin 4 → K} (hm : ∀ t, m t ≠ 0) (k : Fin 11) :
    gaugeCoord m k ≠ 0 := by
  fin_cases k <;> simp [gaugeCoord, hm]

private theorem eval_bind₁_scale (u z : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    eval z (bind₁ (fun k ↦ C (u k) * X k) p) = eval (fun k ↦ u k * z k) p := by
  rw [show MvPolynomial.eval z = eval₂Hom (RingHom.id K) z from rfl, eval₂Hom_bind₁]
  simp

private theorem bind₁_scale_scale {s t : Fin 11 → K} (hst : ∀ k, t k * s k = 1)
    (p : MvPolynomial (Fin 11) K) :
    bind₁ (fun k ↦ C (t k) * X k) (bind₁ (fun k ↦ C (s k) * X k) p) = p := by
  rw [bind₁_bind₁]
  have : (fun k ↦ bind₁ (fun k ↦ C (t k) * X k) (C (s k) * X k)) = X := by
    funext k
    rw [map_mul, bind₁_C_right, bind₁_X_right, ← mul_assoc, ← C_mul, mul_comm, mul_comm (s k), hst,
      C_1, mul_one]
  rw [this, bind₁_X_left, AlgHom.id_apply]

/-- A locus statement moves along an invertible coordinate scaling (any field). -/
private theorem exists_locus_transfer {P R : Initial K → Prop} {s t : Fin 11 → K}
    (hst : ∀ k, t k * s k = 1)
    (hPR : ∀ z, R (initialOfCoords z) ↔ P (initialOfCoords fun k ↦ s k * z k))
    (h : ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z, eval z g ≠ 0 → P (initialOfCoords z)) :
    ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z, eval z g ≠ 0 → R (initialOfCoords z) := by
  obtain ⟨g, hg0, hgz⟩ := h
  refine ⟨bind₁ (fun k ↦ C (s k) * X k) g, fun h0 ↦ hg0 ?_, fun z hz ↦ ?_⟩
  · rw [← bind₁_scale_scale hst g, h0, map_zero]
  · rw [eval_bind₁_scale] at hz
    exact (hPR z).mpr (hgz _ hz)

/-- **β-gauge with scaling phases is generic agreement**: for multi-affine `Q` and `m` with all
entries nonzero, over any field, the gauge system `dirGauge Q m` has generic agreement iff `Q`
has. So the gauge reading of candidate variant β is an equivalence statement, not a new
consistency notion. Scalar phases only (no translation or Möbius phases). -/
theorem genericAgreeS_dirGauge_iff (hQ : MultiAffine Q) {m : Fin 4 → K} (hm : ∀ t, m t ≠ 0) :
    GenericAgreeS (FaceSystem.dirGauge Q m) ↔ GenericAgree Q := by
  have key : ∀ w : Initial K,
      (w.EightSlopeRegularS (FaceSystem.dirGauge Q m) ∧ w.AgreeS (FaceSystem.dirGauge Q m)) ↔
        ((w.gaugeScale m).EightSlopeRegular Q ∧ (w.gaugeScale m).Agree Q) := fun w ↦ by
    rw [gauge_regular_iff hQ hm, gauge_agree_iff hQ hm]
  have hst : ∀ k, (gaugeCoord m k)⁻¹ * gaugeCoord m k = 1 := fun k ↦
    inv_mul_cancel₀ (gaugeCoord_ne_zero hm k)
  have hts : ∀ k, gaugeCoord m k * (gaugeCoord m k)⁻¹ = 1 := fun k ↦
    mul_inv_cancel₀ (gaugeCoord_ne_zero hm k)
  constructor
  · intro h
    refine exists_locus_transfer (R := fun v ↦ v.EightSlopeRegular Q ∧ v.Agree Q)
      (P := fun w ↦ w.EightSlopeRegularS (FaceSystem.dirGauge Q m) ∧
        w.AgreeS (FaceSystem.dirGauge Q m))
      (s := fun k ↦ (gaugeCoord m k)⁻¹) (t := gaugeCoord m) hts (fun z ↦ ?_) h
    rw [key, ← initialOfCoords_gauge]
    simp only [← mul_assoc, hts, one_mul]
  · intro h
    exact exists_locus_transfer (P := fun v ↦ v.EightSlopeRegular Q ∧ v.Agree Q)
      (R := fun w ↦ w.EightSlopeRegularS (FaceSystem.dirGauge Q m) ∧
        w.AgreeS (FaceSystem.dirGauge Q m))
      (s := gaugeCoord m) (t := fun k ↦ (gaugeCoord m k)⁻¹) hst
      (fun z ↦ by rw [key, initialOfCoords_gauge]) h

end Gauge

end IntegrableSystems.CubeType
