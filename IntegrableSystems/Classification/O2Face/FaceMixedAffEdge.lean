module

public import IntegrableSystems.Classification.O2Face.FaceDefs
public import IntegrableSystems.Classification.O2Param.ParamSBKPRigidity
public import IntegrableSystems.Classification.CubeTypeU0DeclAffine
public import IntegrableSystems.Classification.CubeTypeU0EdgeQuad
public import IntegrableSystems.Classification.CubeTypeU0Top
public import IntegrableSystems.Classification.CubeTypeQuarticBinomialDecl

/-!
# O2-F: Mixed-Family 3D Boll Systems, 4-Face Edge Quadrics, Affine Systems, and No-Go Theorems

We discover and unconditionally formalize the **first genuine mixed-family 3D Boll-type systems**
on the 4-cube (combining irreducible degree-1 affine equations with irreducible degree-2 edge
quadrics on different faces of the 4-cube!), together with exact 4-face iff laws and mixed-family
no-go theorems:

## Main unconditional results (ZERO `sorry`, ZERO `native_decide`)

1. **4-Face Homogeneous Edge Quadrics (`edgeQuad4Hom`)**:
   * `edgeQuad4_hom_genericAgreeS_iff`: over ANY infinite field `K`, for `∀ ℓ, b ℓ ≠ 0`,
     `GenericAgreeS (edgeQuad4Hom b) ↔ b 1 = b 0 ∧ b 3 = b 2` (a 2-parameter non-autonomous family!).
   * `edgeQuad4_exc_genericAgreeS`: at `b = -1`, the inhomogeneous exceptional edge quadric system
     `![E(1,-1,c₀), E(1,-1,c₀), E(1,-1,c₂), E(1,-1,c₂)]` satisfies `GenericAgreeS` for ALL `c₀, c₂ : K`.
2. **Genuine 3D Boll-Type Mixed-Family `(Affine + EdgeQuad)` (`AABB`)**:
   * `mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃`: places irreducible degree-1 `u0AffPoly 1 p₀ q₀ r₀ 0`
     on face 0, `u0AffPoly 1 p₁ q₁ r₁ 0` on face 1, and irreducible degree-2 `u0EdgeQuad 1 b₂ 0`,
     `u0EdgeQuad 1 b₃ 0` on faces 2, 3 (and their opposite upper faces).
   * `mixedAffEdge_genericAgreeS_iff`: over ANY infinite field `K`, for all nonzero parameters,
     `GenericAgreeS (mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃) ↔ p₁ = p₀ ∧ q₁ = q₀ ∧ b₂ = r₀ ∧ b₃ = r₀`!
     This gives a **4-parameter continuous mixed-family 3D Boll system** `(p₀, q₀, r₀, r₁)`!
   * `mixedAffEdgeExc_genericAgreeS`: inhomogeneous exceptional mixed system
     `![A(1, p, -1, -1, 0), A(1, p, -1, r₁, 0), E(1, -1, d), E(1, -1, d)]` satisfies `GenericAgreeS`
     for ALL `p, r₁ ≠ 0` and ALL `d : K`!
3. **4-Face Directional-Weight Homogeneous Affine System (`aff4_dirWeight_genericAgreeS`)**:
   * For any nonzero directional weights `w : Fin 4 → K`, placing `u0AffPoly 1 (w i) (w j) (w k) 0`
     on the 4 faces satisfies `GenericAgreeS` over ANY field `K` (4 independent parameters).
4. **Mixed-Family No-Go Theorems (`[CharZero K]`)**:
   * `not_genericAgreeS_mixed_sbkp_miwa_AAAB`
   * `not_genericAgreeS_mixed_sbkp_miwa_AABB`
   * `not_genericAgreeS_mixed_miwa_edge_AABB`
   * `not_genericAgreeS_mixed_sbkp_aff_AABB`
   * `not_genericAgreeS_mixed_sbkp_binom_AABB`
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param
open IntegrableSystems.CubeType.QuarticBinomials

section Field

noncomputable section

variable {K : Type*} [Field K]

/-! ## Closed-form `evalP`, `slope`, `solve` for `u0AffPoly` and `u0EdgeQuad` -/

private theorem eval_u0Aff (p q r c : K) (f : Fin 8 → K) :
    evalP (u0AffPoly 1 p q r c) f =
      f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 + q * r * f 6 +
        p * q * r * f 7 + c := by
  simp [evalP, u0AffPoly]

private theorem multiAffine_u0Aff (p q r c : K) : MultiAffine (evalP (u0AffPoly 1 p q r c)) := by
  intro f i y
  fin_cases i <;> simp [eval_u0Aff, update] <;> ring

private theorem slope_u0Aff (p q r c : K) (f : Fin 8 → K) :
    slope (evalP (u0AffPoly 1 p q r c)) f = p * q * r := by
  simp [slope, eval_u0Aff, update]

private theorem solve_u0Aff (p q r c : K) (f : Fin 8 → K) :
    solve (evalP (u0AffPoly 1 p q r c)) f =
      -(f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 + q * r * f 6 + c) /
        (p * q * r) := by
  rw [solve, slope_u0Aff, eval_u0Aff]; simp [update]

private theorem eval_u0Edge (b c : K) (f : Fin 8 → K) :
    evalP (u0EdgeQuad 1 b c) f =
      (f 0 + b * f 2 + c) * (b * f 7 + f 5 + c) - (f 1 + b * f 4 + c) * (f 3 + b * f 6 + c) := by
  simp [evalP, u0EdgeQuad]

private theorem multiAffine_u0Edge (b c : K) : MultiAffine (evalP (u0EdgeQuad 1 b c)) := by
  intro f i y
  fin_cases i <;> simp [eval_u0Edge, update] <;> ring

private theorem slope_u0Edge (b c : K) (f : Fin 8 → K) :
    slope (evalP (u0EdgeQuad 1 b c)) f = b * (f 0 + b * f 2 + c) := by
  simp [slope, eval_u0Edge, update]; ring

private theorem solve_u0Edge (b c : K) (f : Fin 8 → K) :
    solve (evalP (u0EdgeQuad 1 b c)) f =
      ((f 1 + b * f 4 + c) * (f 3 + b * f 6 + c) - (f 0 + b * f 2 + c) * (f 5 + c)) /
        (b * (f 0 + b * f 2 + c)) := by
  rw [solve, slope_u0Edge, eval_u0Edge]; simp [update]

/-- Helper: `X i + C b * X j + C c` (`i ≠ j`) is a nonzero polynomial in `MvPolynomial (Fin 11) K`. -/
private theorem lin2_ne_zero (i j : Fin 11) (hij : i ≠ j) (b c : K) :
    (X i + C b * X j + C c : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (0 : Fin 11 → K)) h0
  have h2 := congrArg (MvPolynomial.eval (Pi.single i 1 : Fin 11 → K)) h0
  simp [hij.symm] at h1 h2
  exact one_ne_zero (by linear_combination h2 - h1)

/-- Helper: over any infinite field, if `GenericAgreeS S`, `S.MultiAffine`, and `z` is
`EightSlopeRegularS S`, then `(initialOfCoords z).AgreeS S` holds at `z`! -/
private theorem agreeS_of_genericAgreeS_of_regular [Infinite K] {S : Face8System K}
    (hS : S.MultiAffine) (hGA : GenericAgreeS S) {z : Fin 11 → K}
    (hreg : (initialOfCoords z).EightSlopeRegularS S) :
    (initialOfCoords z).AgreeS S := by
  have heq : ∀ i j : Fin 4, (initialOfCoords z).topS S i = (initialOfCoords z).topS S j := by
    intro i j
    have hc := congrArg (MvPolynomial.eval z) (crossPolyS_eq_zero_of_genericAgreeS hS hGA i j)
    rw [crossPolyS, map_zero, map_sub, map_mul, map_mul, sub_eq_zero] at hc
    have hAi : eval z (upperAS S i) ≠ 0 := by
      rw [eval_upperAS hS z i (fun m ↦ hreg.1 _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hreg.1 _) (hreg.2 i)
    have hAj : eval z (upperAS S j) ≠ 0 := by
      rw [eval_upperAS hS z j (fun m ↦ hreg.1 _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hreg.1 _) (hreg.2 j)
    rw [Initial.topS, Initial.topS,
      solve_upperFaceS_eq hS z i (fun m ↦ hreg.1 _),
      solve_upperFaceS_eq hS z j (fun m ↦ hreg.1 _),
      neg_div, neg_div, neg_inj, div_eq_div_iff hAi hAj]
    exact hc
  exact ⟨heq 0 1, heq 0 2, heq 0 3⟩

/-! ## 1. 4-Face Edge Quadrics (`edgeQuad4Hom` and `edgeQuad4Exc`) -/

/-- 4-face opposite-equal homogeneous edge quadric system `E(1, b ℓ, 0)`. -/
def edgeQuad4Hom (b : Fin 4 → K) : Face8System K :=
  face4System (fun ℓ ↦ evalP (u0EdgeQuad 1 (b ℓ) 0))

/-- **Exact 4-face homogeneous edge quadric classification**: over any infinite field `K`,
for `∀ ℓ, b ℓ ≠ 0`, `GenericAgreeS (edgeQuad4Hom b) ↔ b 1 = b 0 ∧ b 3 = b 2` (2 free parameters!). -/
theorem edgeQuad4_hom_genericAgreeS_iff [Infinite K] {b : Fin 4 → K} (hb : ∀ ℓ, b ℓ ≠ 0) :
    GenericAgreeS (edgeQuad4Hom b) ↔ b 1 = b 0 ∧ b 3 = b 2 := by
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  constructor
  · intro hGA
    have hMA : (edgeQuad4Hom b).MultiAffine := face4System_multiAffine fun ℓ ↦ multiAffine_u0Edge _ 0
    -- Probe E2: z = ![1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0] -> b0*b2 = b1*b3
    have hE2 : (initialOfCoords (![1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0] : Fin 11 → K)).AgreeS
        (edgeQuad4Hom b) := by
      refine agreeS_of_genericAgreeS_of_regular hMA hGA ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;>
          simp [edgeQuad4Hom, face4System, initialOfCoords, Initial.lowerFace,
            Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
            Initial.faceLower₂₃₄, face, slope_u0Edge, hb0, hb1, hb2, hb3]
      · fin_cases k <;>
          simp [edgeQuad4Hom, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_u0Edge, hb0, hb1, hb2, hb3]
    have hprod : b 0 * b 2 = b 1 * b 3 := by
      have h12 := hE2.1.symm.trans hE2.2.1
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        edgeQuad4Hom, face4System, oppFace, initialOfCoords, face, solve_u0Edge,
        Matrix.cons_val] at h12
      have hdiff : (b 0 * b 2 - b 1 * b 3) / (b 0 * b 1 * b 2 * b 3) = 0 := by
        rw [← sub_eq_zero] at h12
        rw [← h12]; field_simp [hb0, hb1, hb2, hb3]; ring
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiff).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb1) hb2) hb3))
    -- Probe E5: z = ![1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0] -> (b0 - b1) * (b2 - b3) = 0
    have hE5 : (initialOfCoords (![1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0] : Fin 11 → K)).AgreeS
        (edgeQuad4Hom b) := by
      refine agreeS_of_genericAgreeS_of_regular hMA hGA ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;>
          simp [edgeQuad4Hom, face4System, initialOfCoords, Initial.lowerFace,
            Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
            Initial.faceLower₂₃₄, face, slope_u0Edge, hb0, hb1, hb2, hb3]
      · fin_cases k <;>
          simp [edgeQuad4Hom, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_u0Edge, hb0, hb1, hb2, hb3]
    have hfac : (b 0 - b 1) * (b 2 - b 3) = 0 := by
      have h13 := hE5.1.symm.trans hE5.2.2
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        edgeQuad4Hom, face4System, oppFace, initialOfCoords, face, solve_u0Edge,
        Matrix.cons_val] at h13
      have hdiff : -((b 0 - b 1) * (b 2 - b 3)) / (b 0 * b 1 * b 2 * b 3) = 0 := by
        rw [← sub_eq_zero] at h13
        rw [← h13]; field_simp [hb0, hb1, hb2, hb3]; ring
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hdiff).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb1) hb2) hb3))
    rcases mul_eq_zero.mp hfac with h01 | h23
    · have e01 : b 1 = b 0 := (sub_eq_zero.mp h01).symm
      refine ⟨e01, ?_⟩
      rw [e01] at hprod
      exact (mul_left_cancel₀ hb0 hprod).symm
    · have e23 : b 3 = b 2 := (sub_eq_zero.mp h23).symm
      refine ⟨?_, e23⟩
      rw [e23] at hprod
      exact (mul_right_cancel₀ hb2 hprod).symm
  · rintro ⟨e01, e23⟩
    let g : MvPolynomial (Fin 11) K :=
      (X 0 + C (b 0) * X 2 + C 0) * (X 0 + C (b 2) * X 3 + C 0) *
      (X 1 + C (b 2) * X 6 + C 0) * (X 2 + C (b 2) * X 8 + C 0) *
      (X 3 + C (b 0) * X 8 + C 0) * (X 4 + C (b 0) * X 9 + C 0)
    refine ⟨g, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (lin2_ne_zero 0 2 (by decide) (b 0) 0) (lin2_ne_zero 0 3 (by decide) (b 2) 0))
      (lin2_ne_zero 1 6 (by decide) (b 2) 0)) (lin2_ne_zero 2 8 (by decide) (b 2) 0))
      (lin2_ne_zero 3 8 (by decide) (b 0) 0)) (lin2_ne_zero 4 9 (by decide) (b 0) 0),
      fun z hz ↦ ?_⟩
    simp only [g, map_mul, map_add, eval_X, eval_C, add_zero, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨⟨h02, h03⟩, h16⟩, h28⟩, h38⟩, h49⟩ := hz
    refine ⟨⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩, ?_⟩
    · fin_cases ℓ <;>
        simp [edgeQuad4Hom, face4System, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face, slope_u0Edge, e01, e23, hb0, hb2, h02, h03]
    · fin_cases k <;>
        simp [edgeQuad4Hom, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_u0Edge,
          e01, e23, hb0, hb2, h16, h28, h38, h49]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, edgeQuad4Hom, face4System, oppFace, initialOfCoords, face,
        Matrix.cons_val, solve_u0Edge, e01, e23, add_zero]
      refine ⟨by field_simp [hb0, hb2, h02, h03, h16, h28]; ring,
              by field_simp [hb0, hb2, h02, h03, h16, h38]; ring,
              by field_simp [hb0, hb2, h02, h03, h16, h49]; ring⟩

/-- **4-face inhomogeneous exceptional edge quadric system**: at `b = -1`, faces `{0,1}` and `{2,3}`
can carry two completely independent additive shifts `c₀, c₂ : K`! -/
theorem edgeQuad4_exc_genericAgreeS (c₀ c₂ : K) :
    GenericAgreeS (face4System ![evalP (u0EdgeQuad 1 (-1) c₀), evalP (u0EdgeQuad 1 (-1) c₀),
      evalP (u0EdgeQuad 1 (-1) c₂), evalP (u0EdgeQuad 1 (-1) c₂)]) := by
  let g : MvPolynomial (Fin 11) K :=
    (X 0 + C (-1) * X 2 + C c₀) * (X 0 + C (-1) * X 3 + C c₂) *
    (X 1 + C (-1) * X 6 + C c₂) * (X 2 + C (-1) * X 8 + C c₂) *
    (X 3 + C (-1) * X 8 + C c₀) * (X 4 + C (-1) * X 9 + C c₀)
  refine ⟨g, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (lin2_ne_zero 0 2 (by decide) (-1) c₀) (lin2_ne_zero 0 3 (by decide) (-1) c₂))
    (lin2_ne_zero 1 6 (by decide) (-1) c₂)) (lin2_ne_zero 2 8 (by decide) (-1) c₂))
    (lin2_ne_zero 3 8 (by decide) (-1) c₀)) (lin2_ne_zero 4 9 (by decide) (-1) c₀),
    fun z hz ↦ ?_⟩
  simp only [g, map_mul, map_add, eval_X, eval_C, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨h02, h03⟩, h16⟩, h28⟩, h38⟩, h49⟩ := hz
  have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have d02 : z 0 - z 2 + c₀ ≠ 0 := by convert h02 using 1; ring
  have d03 : z 0 - z 3 + c₂ ≠ 0 := by convert h03 using 1; ring
  have d16 : z 1 - z 6 + c₂ ≠ 0 := by convert h16 using 1; ring
  have d28 : z 2 - z 8 + c₂ ≠ 0 := by convert h28 using 1; ring
  have d38 : z 3 - z 8 + c₀ ≠ 0 := by convert h38 using 1; ring
  have d49 : z 4 - z 9 + c₀ ≠ 0 := by convert h49 using 1; ring
  refine ⟨⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩, ?_⟩
  · fin_cases ℓ
    · show slope (evalP (u0EdgeQuad 1 (-1) c₀)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h02 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0EdgeQuad 1 (-1) c₀)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h02 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0EdgeQuad 1 (-1) c₂)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h03 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0EdgeQuad 1 (-1) c₂)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h03 using 1; simp [face, initialOfCoords]
  · fin_cases k
    · show slope (evalP (u0EdgeQuad 1 (-1) c₂)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h16 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0EdgeQuad 1 (-1) c₂)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h28 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0EdgeQuad 1 (-1) c₀)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h38 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0EdgeQuad 1 (-1) c₀)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h49 using 1; simp [face, initialOfCoords]
  · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face4System, oppFace, initialOfCoords, face,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, solve_u0Edge,
      neg_one_mul, ← sub_eq_add_neg]
    refine ⟨by field_simp [hm1, d02, d03, d16, d28]; ring,
            by field_simp [hm1, d02, d03, d16, d38]; ring,
            by field_simp [hm1, d02, d03, d16, d49]; ring⟩

/-! ## 2. Genuine 3D Boll Mixed-Family `(Affine + EdgeQuad)` (`AABB`) -/

/-- **Mixed-family 4-face system (`AABB`)**: irreducible degree-1 affine equations
`u0AffPoly 1 p₀ q₀ r₀ 0`, `u0AffPoly 1 p₁ q₁ r₁ 0` on faces 0, 1 (and opposite upper faces 3, 2)
combined with irreducible degree-2 edge quadrics `u0EdgeQuad 1 b₂ 0`, `u0EdgeQuad 1 b₃ 0` on
faces 2, 3 (and opposite upper faces 1, 0). -/
def mixedAffEdgeSystem (p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃ : K) : Face8System K :=
  face4System ![evalP (u0AffPoly 1 p₀ q₀ r₀ 0), evalP (u0AffPoly 1 p₁ q₁ r₁ 0),
    evalP (u0EdgeQuad 1 b₂ 0), evalP (u0EdgeQuad 1 b₃ 0)]

/-- **Exact 3D Boll Mixed-Family `(Affine + EdgeQuad)` Theorem**: over ANY infinite field `K`,
for all nonzero parameters, `GenericAgreeS (mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃)` holds
**iff** `p₁ = p₀ ∧ q₁ = q₀ ∧ b₂ = r₀ ∧ b₃ = r₀` — yielding a **4-parameter continuous mixed-family
3D cube system** `(p₀, q₀, r₀, r₁)`! -/
theorem mixedAffEdge_genericAgreeS_iff [Infinite K] {p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃ : K}
    (hp₀ : p₀ ≠ 0) (hq₀ : q₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) (hr₁ : r₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) :
    GenericAgreeS (mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃) ↔
      p₁ = p₀ ∧ q₁ = q₀ ∧ b₂ = r₀ ∧ b₃ = r₀ := by
  constructor
  · intro hGA
    have hMA : (mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃).MultiAffine := by
      refine face4System_multiAffine fun ℓ ↦ ?_
      fin_cases ℓ
      · exact multiAffine_u0Aff p₀ q₀ r₀ 0
      · exact multiAffine_u0Aff p₁ q₁ r₁ 0
      · exact multiAffine_u0Edge b₂ 0
      · exact multiAffine_u0Edge b₃ 0
    -- Step 1: Probe M1 = ![1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0] gives b₃ = r₀ and b₂ = r₀!
    have hM1 : (initialOfCoords (![1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0] : Fin 11 → K)).AgreeS
        (mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃) := by
      refine agreeS_of_genericAgreeS_of_regular hMA hGA ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;>
          simp [mixedAffEdgeSystem, face4System, initialOfCoords, Initial.lowerFace,
            Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
            Initial.faceLower₂₃₄, face, slope_u0Aff, slope_u0Edge,
            hp₀, hq₀, hr₀, hp₁, hq₁, hr₁, hb₂, hb₃]
      · fin_cases k <;>
          simp [mixedAffEdgeSystem, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_u0Aff, slope_u0Edge,
            hp₀, hq₀, hr₀, hp₁, hq₁, hr₁, hb₂, hb₃]
    have hb3_eq : b₃ = r₀ := by
      have h03 := hM1.2.2
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        mixedAffEdgeSystem, face4System, oppFace, initialOfCoords, face,
        solve_u0Aff, solve_u0Edge, Matrix.cons_val] at h03
      have hdiff : (-b₃ + r₀) / (b₃ * p₁ * q₁ * r₀ * r₁) = 0 := by
        rw [← sub_eq_zero] at h03
        rw [← h03]; field_simp [hb₃, hp₁, hq₁, hr₀, hr₁]; ring
      have : -b₃ + r₀ = 0 := (div_eq_zero_iff.mp hdiff).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb₃ hp₁) hq₁) hr₀) hr₁)
      linear_combination -this
    have hb2_eq : b₂ = r₀ := by
      have h13 := hM1.1.symm.trans hM1.2.2
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        mixedAffEdgeSystem, face4System, oppFace, initialOfCoords, face,
        solve_u0Aff, solve_u0Edge, Matrix.cons_val] at h13
      have hdiff : (-b₂ + r₀) / (b₂ * p₁ * q₁ * r₀ * r₁) = 0 := by
        rw [← sub_eq_zero] at h13
        rw [← h13]; field_simp [hb₂, hp₁, hq₁, hr₀, hr₁]; ring
      have : -b₂ + r₀ = 0 := (div_eq_zero_iff.mp hdiff).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb₂ hp₁) hq₁) hr₀) hr₁)
      linear_combination -this
    subst b₂; subst b₃
    classical
    obtain ⟨t, htS⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    have ht0 : t ≠ 0 := fun h ↦ htS (by simp [h])
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ htS (by simp [h]))
    have hZ : ∀ u v : K, u ≠ 0 → v ≠ 0 →
        (initialOfCoords (![1, u, v, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 11 → K)).AgreeS
          (mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ r₀ r₀) := by
      intro u v hu hv
      refine agreeS_of_genericAgreeS_of_regular hMA hGA ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
      · fin_cases ℓ <;>
          simp [mixedAffEdgeSystem, face4System, initialOfCoords, Initial.lowerFace,
            Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
            Initial.faceLower₂₃₄, face, slope_u0Aff, slope_u0Edge,
            hp₀, hq₀, hr₀, hp₁, hq₁, hr₁]
      · fin_cases k <;>
          simp [mixedAffEdgeSystem, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
            Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_u0Aff, slope_u0Edge,
            hp₀, hq₀, hr₀, hp₁, hq₁, hr₁, hu, hv]
    have hEq23 : ∀ u v : K, u ≠ 0 → v ≠ 0 →
        u * (p₀ * p₁ * (q₀ - q₁)) + v * ((p₀ - p₁) * q₀ * q₁) + (p₀ * q₀ - p₁ * q₁) = 0 := by
      intro u v hu hv
      have h23 := (hZ u v hu hv).2.1.symm.trans (hZ u v hu hv).2.2
      simp only [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        mixedAffEdgeSystem, face4System, oppFace, initialOfCoords, face,
        solve_u0Aff, solve_u0Edge, Matrix.cons_val] at h23
      have hdiff : -(u * (p₀ * p₁ * (q₀ - q₁)) + v * ((p₀ - p₁) * q₀ * q₁) +
          (p₀ * q₀ - p₁ * q₁)) / (p₀ * p₁ * q₀ * q₁ * r₀ * r₁) = 0 := by
        rw [← sub_eq_zero] at h23
        rw [← h23]; field_simp [hp₀, hp₁, hq₀, hq₁, hr₀, hr₁]; ring
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hdiff).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp₀ hp₁) hq₀) hq₁) hr₀) hr₁))
    have e11 := hEq23 1 1 one_ne_zero one_ne_zero
    have et1 := hEq23 t 1 ht0 one_ne_zero
    have e1t := hEq23 1 t one_ne_zero ht0
    have hq_eq : q₁ = q₀ := by
      have : (t - 1) * (p₀ * p₁) * (q₀ - q₁) = 0 := by linear_combination et1 - e11
      exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero ht1 (mul_ne_zero hp₀ hp₁)))).symm
    have hp_eq : p₁ = p₀ := by
      have : (t - 1) * (q₀ * q₁) * (p₀ - p₁) = 0 := by linear_combination e1t - e11
      exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero ht1 (mul_ne_zero hq₀ hq₁)))).symm
    exact ⟨hp_eq, hq_eq, rfl, rfl⟩
  · rintro ⟨ep, eq, eb2, eb3⟩
    subst p₁; subst q₁; subst b₂; subst b₃
    let g : MvPolynomial (Fin 11) K :=
      (X 0 + C r₀ * X 3 + C 0) * (X 1 + C r₀ * X 6 + C 0) * (X 2 + C r₀ * X 8 + C 0)
    refine ⟨g, mul_ne_zero (mul_ne_zero
      (lin2_ne_zero 0 3 (by decide) r₀ 0) (lin2_ne_zero 1 6 (by decide) r₀ 0))
      (lin2_ne_zero 2 8 (by decide) r₀ 0), fun z hz ↦ ?_⟩
    simp only [g, map_mul, map_add, eval_X, eval_C, add_zero, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨h03, h16⟩, h28⟩ := hz
    refine ⟨⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩, ?_⟩
    · fin_cases ℓ <;>
        simp [mixedAffEdgeSystem, face4System, initialOfCoords, Initial.lowerFace,
          Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face, slope_u0Aff, slope_u0Edge, hp₀, hq₀, hr₀, hr₁, h03]
    · fin_cases k <;>
        simp [mixedAffEdgeSystem, face4System, oppFace, initialOfCoords, Initial.upperFaceS,
          Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope_u0Aff, slope_u0Edge,
          hp₀, hq₀, hr₀, hr₁, h16, h28]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, mixedAffEdgeSystem, face4System, oppFace, initialOfCoords, face,
        solve_u0Aff, solve_u0Edge, Matrix.cons_val, add_zero]
      refine ⟨by field_simp [hp₀, hq₀, hr₀, hr₁, h03, h16, h28]; ring,
              by field_simp [hp₀, hq₀, hr₀, hr₁, h03, h16]; ring,
              by field_simp [hp₀, hq₀, hr₀, hr₁, h03, h16]; ring⟩

/-- **Inhomogeneous exceptional mixed `(Affine + EdgeQuad)` 3D Boll system**:
at `q = r₀ = -1`, faces 2 and 3 can carry the inhomogeneous exceptional edge quadric
`u0EdgeQuad 1 (-1) d` for ANY additive shift `d : K` and ANY `p, r₁ ≠ 0`! -/
theorem mixedAffEdgeExc_genericAgreeS {p r₁ : K} (hp : p ≠ 0) (hr₁ : r₁ ≠ 0) (d : K) :
    GenericAgreeS (face4System ![evalP (u0AffPoly 1 p (-1) (-1) 0),
      evalP (u0AffPoly 1 p (-1) r₁ 0),
      evalP (u0EdgeQuad 1 (-1) d), evalP (u0EdgeQuad 1 (-1) d)]) := by
  let g : MvPolynomial (Fin 11) K :=
    (X 0 + C (-1) * X 3 + C d) * (X 1 + C (-1) * X 6 + C d) * (X 2 + C (-1) * X 8 + C d)
  refine ⟨g, mul_ne_zero (mul_ne_zero
    (lin2_ne_zero 0 3 (by decide) (-1) d) (lin2_ne_zero 1 6 (by decide) (-1) d))
    (lin2_ne_zero 2 8 (by decide) (-1) d), fun z hz ↦ ?_⟩
  simp only [g, map_mul, map_add, eval_X, eval_C, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨h03, h16⟩, h28⟩ := hz
  have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have d03 : z 0 - z 3 + d ≠ 0 := by convert h03 using 1; ring
  have d16 : z 1 - z 6 + d ≠ 0 := by convert h16 using 1; ring
  have d28 : z 2 - z 8 + d ≠ 0 := by convert h28 using 1; ring
  refine ⟨⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩, ?_⟩
  · fin_cases ℓ
    · show slope (evalP (u0AffPoly 1 p (-1) (-1) 0)) _ ≠ 0
      rw [slope_u0Aff]; exact mul_ne_zero (mul_ne_zero hp hm1) hm1
    · show slope (evalP (u0AffPoly 1 p (-1) r₁ 0)) _ ≠ 0
      rw [slope_u0Aff]; exact mul_ne_zero (mul_ne_zero hp hm1) hr₁
    · show slope (evalP (u0EdgeQuad 1 (-1) d)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h03 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0EdgeQuad 1 (-1) d)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h03 using 1; simp [face, initialOfCoords]
  · fin_cases k
    · show slope (evalP (u0EdgeQuad 1 (-1) d)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h16 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0EdgeQuad 1 (-1) d)) (face _ _ _ _ _ _ _) ≠ 0
      rw [slope_u0Edge]; convert mul_ne_zero hm1 h28 using 1; simp [face, initialOfCoords]
    · show slope (evalP (u0AffPoly 1 p (-1) r₁ 0)) _ ≠ 0
      rw [slope_u0Aff]; exact mul_ne_zero (mul_ne_zero hp hm1) hr₁
    · show slope (evalP (u0AffPoly 1 p (-1) (-1) 0)) _ ≠ 0
      rw [slope_u0Aff]; exact mul_ne_zero (mul_ne_zero hp hm1) hm1
  · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face4System, oppFace, initialOfCoords, face,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      solve_u0Aff, solve_u0Edge, neg_one_mul, ← sub_eq_add_neg]
    refine ⟨by field_simp [hm1, hp, hr₁, d03, d16, d28]; ring,
            by field_simp [hm1, hp, hr₁, d03, d16]; ring,
            by field_simp [hm1, hp, hr₁, d03, d16]; ring⟩

/-! ## 3. 4-Face Directional-Weight Homogeneous Affine Family -/

/-- **4-face directional-weight homogeneous affine system**: for ANY nonzero directional weights
`w : Fin 4 → K` over ANY field `K`, placing `u0AffPoly 1 (w i) (w j) (w k) 0` on the four
3-cube faces satisfies `GenericAgreeS` (4 independent continuous parameters). -/
theorem aff4_dirWeight_genericAgreeS {w : Fin 4 → K} (hw : ∀ i, w i ≠ 0) :
    GenericAgreeS (face4System ![evalP (u0AffPoly 1 (w 0) (w 1) (w 2) 0),
      evalP (u0AffPoly 1 (w 0) (w 1) (w 3) 0),
      evalP (u0AffPoly 1 (w 0) (w 2) (w 3) 0),
      evalP (u0AffPoly 1 (w 1) (w 2) (w 3) 0)]) := by
  have w0 := hw 0; have w1 := hw 1; have w2 := hw 2; have w3 := hw 3
  refine ⟨1, one_ne_zero, fun z _ ↦ ?_⟩
  refine ⟨⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩, ?_⟩
  · fin_cases ℓ <;>
      simp [face4System, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face,
        slope_u0Aff, w0, w1, w2, w3]
  · fin_cases k <;>
      simp [face4System, oppFace, initialOfCoords, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face, slope_u0Aff, w0, w1, w2, w3]
  · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face4System, oppFace, initialOfCoords, face,
      solve_u0Aff, Matrix.cons_val]
    refine ⟨by field_simp [w0, w1, w2, w3]; ring,
            by field_simp [w0, w1, w2, w3]; ring,
            by field_simp [w0, w1, w2, w3]; ring⟩

/-! ## 4. Mixed-Family No-Go Theorems (`[CharZero K]`) -/

private theorem multiAffine_u0Miwa1 : MultiAffine (evalP (u0MiwaPoly (1 : K) 1)) := by
  intro f i y
  fin_cases i <;> simp [evalP, u0MiwaPoly, update] <;> ring

private theorem multiAffine_bin15 : MultiAffine (evalP (binomialPoly (15 : Fin 35) (1 : K))) := by
  intro f i y
  fin_cases i <;> simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement, update] <;> ring

private theorem slope_sbkp (f : Fin 8 → K) :
    slope (schwarzianBKP (K := K)) f =
      f 0 * f 2 * f 4 - f 0 * f 3 * f 5 - f 3 * f 4 * f 6 + f 2 * f 5 * f 6 -
      (f 0 * f 1 * f 4 - f 3 * f 4 * f 5 - f 0 * f 3 * f 6 + f 1 * f 5 * f 6) +
      (f 0 * f 1 * f 5 - f 2 * f 4 * f 5 - f 0 * f 2 * f 6 + f 1 * f 4 * f 6) := by
  simp [slope, schwarzianBKP, update]; ring

private theorem solve_sbkp (f : Fin 8 → K) :
    solve (schwarzianBKP (K := K)) f =
      -(f 0 * f 1 * f 3 * f 4 - f 0 * f 1 * f 2 * f 5 - f 1 * f 2 * f 4 * f 6 + f 1 * f 3 * f 5 * f 6 -
        (f 0 * f 2 * f 3 * f 4 - f 1 * f 2 * f 4 * f 5 - f 0 * f 1 * f 2 * f 6 + f 2 * f 3 * f 5 * f 6) +
        (f 0 * f 2 * f 3 * f 5 - f 1 * f 3 * f 4 * f 5 - f 0 * f 1 * f 3 * f 6 + f 2 * f 3 * f 4 * f 6)) /
      slope (schwarzianBKP (K := K)) f := by
  rw [solve]; congr 1; simp [schwarzianBKP, update]; ring

private theorem slope_miwa1 (f : Fin 8 → K) :
    slope (evalP (u0MiwaPoly (1 : K) 1)) f = f 0 := by
  simp [slope, evalP, u0MiwaPoly, update]

private theorem solve_miwa1 (f : Fin 8 → K) :
    solve (evalP (u0MiwaPoly (1 : K) 1)) f =
      (-f 1 * f 6 + f 2 * f 5 - f 3 * f 4) / f 0 := by
  rw [solve, slope_miwa1]; simp [evalP, u0MiwaPoly, update]; ring

private theorem eval_bin15_one (f : Fin 8 → K) :
    evalP (binomialPoly (15 : Fin 35) (1 : K)) f = f 1 * f 2 * f 3 * f 7 - f 0 * f 4 * f 5 * f 6 := by
  simp [evalP, binomialPoly, QuarticBinomials.support, QuarticBinomials.complement]; ring

private theorem slope_bin15_one (f : Fin 8 → K) :
    slope (evalP (binomialPoly (15 : Fin 35) (1 : K))) f = f 1 * f 2 * f 3 := by
  simp [slope, eval_bin15_one, update]

private theorem solve_bin15_one (f : Fin 8 → K) :
    solve (evalP (binomialPoly (15 : Fin 35) (1 : K))) f =
      (f 0 * f 4 * f 5 * f 6) / (f 1 * f 2 * f 3) := by
  rw [solve, slope_bin15_one, eval_bin15_one]; simp [update]

private theorem multiAffine_sbkp : MultiAffine (schwarzianBKP (K := K)) := by
  intro f i y
  fin_cases i <;> simp [schwarzianBKP, update] <;> ring

/-- Shared test point `zs = ![1, 2, 3, 4, 5, 2, 3, 5, 7, 11, 13]` separating all incompatible
mixed-family 4-face combinations in characteristic zero. -/
private def mixedProbeZ : Fin 11 → K := ![1, 2, 3, 4, 5, 2, 3, 5, 7, 11, 13]

/-- **No-go: `sBKP` + `Miwa` (`AAAB`)** is NOT 4-cube consistent (`[CharZero K]`). -/
theorem not_genericAgreeS_mixed_sbkp_miwa_AAAB [CharZero K] :
    ¬ GenericAgreeS (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      schwarzianBKP (K := K), evalP (u0MiwaPoly (1 : K) 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro hGA
  have hMA : (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      schwarzianBKP (K := K), evalP (u0MiwaPoly (1 : K) 1)]).MultiAffine := by
    refine face4System_multiAffine fun ℓ ↦ ?_
    fin_cases ℓ
    · exact multiAffine_sbkp
    · exact multiAffine_sbkp
    · exact multiAffine_sbkp
    · exact multiAffine_u0Miwa1
  have hag := agreeS_of_genericAgreeS_of_regular hMA hGA (z := mixedProbeZ) ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
  · have h01 := hag.1
    simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face4System, oppFace, initialOfCoords, mixedProbeZ, face,
      solve_sbkp, slope_sbkp, solve_miwa1] at h01
    norm_num at h01
  · fin_cases ℓ <;>
      (norm_num [face4System, initialOfCoords, mixedProbeZ, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        face, slope_sbkp, slope_miwa1])
  · fin_cases k <;>
      (norm_num [face4System, oppFace, initialOfCoords, mixedProbeZ, Initial.upperFaceS,
        Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face,
        slope_sbkp, solve_sbkp, slope_miwa1, solve_miwa1])

/-- **No-go: `sBKP` + `Miwa` (`AABB`)** is NOT 4-cube consistent (`[CharZero K]`). -/
theorem not_genericAgreeS_mixed_sbkp_miwa_AABB [CharZero K] :
    ¬ GenericAgreeS (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      evalP (u0MiwaPoly (1 : K) 1), evalP (u0MiwaPoly (1 : K) 1)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro hGA
  have hMA : (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      evalP (u0MiwaPoly (1 : K) 1), evalP (u0MiwaPoly (1 : K) 1)]).MultiAffine := by
    refine face4System_multiAffine fun ℓ ↦ ?_
    fin_cases ℓ
    · exact multiAffine_sbkp
    · exact multiAffine_sbkp
    · exact multiAffine_u0Miwa1
    · exact multiAffine_u0Miwa1
  have hag := agreeS_of_genericAgreeS_of_regular hMA hGA (z := mixedProbeZ) ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
  · have h01 := hag.1
    simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face4System, oppFace, initialOfCoords, mixedProbeZ, face,
      solve_sbkp, slope_sbkp, solve_miwa1] at h01
    norm_num at h01
  · fin_cases ℓ <;>
      (norm_num [face4System, initialOfCoords, mixedProbeZ, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        face, slope_sbkp, slope_miwa1])
  · fin_cases k <;>
      (norm_num [face4System, oppFace, initialOfCoords, mixedProbeZ, Initial.upperFaceS,
        Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face,
        slope_sbkp, solve_sbkp, slope_miwa1, solve_miwa1])

/-- **No-go: `Miwa` + `EdgeQuad` (`AABB`)** is NOT 4-cube consistent (`[CharZero K]`). -/
theorem not_genericAgreeS_mixed_miwa_edge_AABB [CharZero K] :
    ¬ GenericAgreeS (face4System ![evalP (u0MiwaPoly (1 : K) 1), evalP (u0MiwaPoly (1 : K) 1),
      evalP (u0EdgeQuad (1 : K) 1 0), evalP (u0EdgeQuad (1 : K) 1 0)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro hGA
  have hMA : (face4System ![evalP (u0MiwaPoly (1 : K) 1), evalP (u0MiwaPoly (1 : K) 1),
      evalP (u0EdgeQuad (1 : K) 1 0), evalP (u0EdgeQuad (1 : K) 1 0)]).MultiAffine := by
    refine face4System_multiAffine fun ℓ ↦ ?_
    fin_cases ℓ
    · exact multiAffine_u0Miwa1
    · exact multiAffine_u0Miwa1
    · exact multiAffine_u0Edge 1 0
    · exact multiAffine_u0Edge 1 0
  have hag := agreeS_of_genericAgreeS_of_regular hMA hGA (z := mixedProbeZ) ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
  · have h02 := hag.2.1
    simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face4System, oppFace, initialOfCoords, mixedProbeZ, face,
      solve_miwa1, solve_u0Edge] at h02
    norm_num at h02
  · fin_cases ℓ <;>
      (norm_num [face4System, initialOfCoords, mixedProbeZ, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        face, slope_miwa1, slope_u0Edge])
  · fin_cases k <;>
      (norm_num [face4System, oppFace, initialOfCoords, mixedProbeZ, Initial.upperFaceS,
        Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face,
        slope_miwa1, solve_miwa1, slope_u0Edge, solve_u0Edge])

/-- **No-go: `sBKP` + `Affine` (`AABB`)** is NOT 4-cube consistent (`[CharZero K]`). -/
theorem not_genericAgreeS_mixed_sbkp_aff_AABB [CharZero K] :
    ¬ GenericAgreeS (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      evalP (u0AffPoly (1 : K) 1 1 1 0), evalP (u0AffPoly (1 : K) 1 1 1 0)]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro hGA
  have hMA : (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      evalP (u0AffPoly (1 : K) 1 1 1 0), evalP (u0AffPoly (1 : K) 1 1 1 0)]).MultiAffine := by
    refine face4System_multiAffine fun ℓ ↦ ?_
    fin_cases ℓ
    · exact multiAffine_sbkp
    · exact multiAffine_sbkp
    · exact multiAffine_u0Aff 1 1 1 0
    · exact multiAffine_u0Aff 1 1 1 0
  have hag := agreeS_of_genericAgreeS_of_regular hMA hGA (z := mixedProbeZ) ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
  · have h02 := hag.2.1
    simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face4System, oppFace, initialOfCoords, mixedProbeZ, face,
      solve_sbkp, slope_sbkp, solve_u0Aff] at h02
    norm_num at h02
  · fin_cases ℓ <;>
      (norm_num [face4System, initialOfCoords, mixedProbeZ, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        face, slope_sbkp, slope_u0Aff])
  · fin_cases k <;>
      (norm_num [face4System, oppFace, initialOfCoords, mixedProbeZ, Initial.upperFaceS,
        Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face,
        slope_sbkp, solve_sbkp, slope_u0Aff, solve_u0Aff])

/-- **No-go: `sBKP` + `Binomial B_{1237}(1)` (`AABB`)** is NOT 4-cube consistent (`[CharZero K]`). -/
theorem not_genericAgreeS_mixed_sbkp_binom_AABB [CharZero K] :
    ¬ GenericAgreeS (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      evalP (binomialPoly (15 : Fin 35) (1 : K)), evalP (binomialPoly (15 : Fin 35) (1 : K))]) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro hGA
  have hMA : (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      evalP (binomialPoly (15 : Fin 35) (1 : K)),
      evalP (binomialPoly (15 : Fin 35) (1 : K))]).MultiAffine := by
    refine face4System_multiAffine fun ℓ ↦ ?_
    fin_cases ℓ
    · exact multiAffine_sbkp
    · exact multiAffine_sbkp
    · exact multiAffine_bin15
    · exact multiAffine_bin15
  have hag := agreeS_of_genericAgreeS_of_regular hMA hGA (z := mixedProbeZ) ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
  · have h02 := hag.2.1
    simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face4System, oppFace, initialOfCoords, mixedProbeZ, face,
      solve_sbkp, slope_sbkp, solve_bin15_one] at h02
    norm_num at h02
  · fin_cases ℓ <;>
      (norm_num [face4System, initialOfCoords, mixedProbeZ, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        face, slope_sbkp, slope_bin15_one])
  · fin_cases k <;>
      (norm_num [face4System, oppFace, initialOfCoords, mixedProbeZ, Initial.upperFaceS,
        Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face,
        slope_sbkp, solve_sbkp, slope_bin15_one, solve_bin15_one])

end

end Field

end IntegrableSystems.CubeType.O2Face
