module

public import IntegrableSystems.Classification.O2Param.ParamDefs

/-!
# O2-P: Polynomial-Parameter Specialization Bridge to the Unconditional O2 Classification

For a polynomial parametric 8-vertex rule `c : PolyParamRule K`, assigning a 3-variable polynomial
coefficient `c S ∈ K[α, β, γ]` to each squarefree vertex subset `S ⊆ Fin 8`, the cleared cross
polynomials `paramCrossPoly (evalParamPoly (polyParamEval c)) α i j` depend polynomially on the
4-tuple of spectral parameters `α : Fin 4 → K` at every fixed initial datum `z : Fin 11 → K`.

Consequently, over any infinite field `K`:

* **Zariski-to-everywhere vanishing (`paramPoly_crossPoly_eq_zero_of_zariski`)**: if
  `ParamZariskiGenericAgree` holds on `{h(α) ≠ 0}` for some nonzero `h ∈ K[α₀, α₁, α₂, α₃]`,
  then the three cleared cross polynomials `C₀₁, C₀₂, C₀₃` vanish identically for **every**
  `α : Fin 4 → K`, including on the diagonal `α = (a, a, a, a)`.
* **Diagonal specialization (`paramPoly_diag_specialization_genericAgree`)**: whenever the
  diagonal specialization `P₀ = polyParamEval c a a a` is non-degenerate
  (`regPoly (evalP P₀) ≠ 0`, equivalently `∃ v, v.EightSlopeRegular (evalP P₀)`), `GenericAgree`
  holds for `evalP P₀`.
* **Bridge to O2 (`paramPoly_diag_specialization_irrClass`, `paramPoly_diag_specialization_o2List`)**:
  over any algebraically closed field of characteristic zero, every non-degenerate diagonal
  specialization lands in `O2List (IrrList (K := K))` up to `U0DeclEquiv`, and if it is
  irreducible of full support, it satisfies `O2Thm5Statement.IrrClass`.
* **Pointwise diagonal specialization (`paramPoly_pointwise_diag_irrClass`,
  `paramPoly_pointwise_diag_o2List`)**: direct corollaries of `genericAgree_diag_of_mem` and
  `O2MainProof`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Param

open Function Finset MvPolynomial IntegrableSystems.CubeType

/-! ## Polynomial parametric rules -/

/-- A polynomial parametric rule: assigns a polynomial coefficient `c_S(α, β, γ)` to each
squarefree monomial `∏_{v ∈ S} X_v`. -/
abbrev PolyParamRule (K : Type*) [CommSemiring K] := Finset (Fin 8) → MvPolynomial (Fin 3) K

noncomputable section

variable {K : Type*} [Field K]

/-- Evaluate a `PolyParamRule` at `(a, b, d)` to an 8-variable multiaffine polynomial. -/
def polyParamEval (c : PolyParamRule K) (a b d : K) : MvPolynomial (Fin 8) K :=
  ∑ S : Finset (Fin 8), C (eval ![a, b, d] (c S)) * ∏ v ∈ S, X v

private theorem degreeOf_prod_X_eq_zero {S : Finset (Fin 8)} {w : Fin 8} (hw : w ∉ S) :
    (∏ v ∈ S, (X v : MvPolynomial (Fin 8) K)).degreeOf w = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [degreeOf_one]
  | @insert u T hu ih =>
    have hwu : w ≠ u := fun h ↦ hw (h ▸ mem_insert_self u T)
    have hwT : w ∉ T := fun h ↦ hw (mem_insert_of_mem h)
    rw [prod_insert hu]
    have hle := degreeOf_mul_le w (X u : MvPolynomial (Fin 8) K) (∏ v ∈ T, X v)
    simp only [degreeOf_X, hwu, ↓reduceIte, ih hwT, add_zero] at hle
    exact Nat.le_zero.mp hle

private theorem degreeOf_prod_X_le_one (S : Finset (Fin 8)) (w : Fin 8) :
    (∏ v ∈ S, (X v : MvPolynomial (Fin 8) K)).degreeOf w ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [degreeOf_one]
  | @insert u T hu ih =>
    rw [prod_insert hu]
    refine (degreeOf_mul_le w (X u : MvPolynomial (Fin 8) K) (∏ v ∈ T, X v)).trans ?_
    by_cases hwu : w = u
    · subst hwu
      simp [degreeOf_prod_X_eq_zero hu]
    · simp [degreeOf_X, hwu, ih]

/-- Every specialization `polyParamEval c a b d` is multiaffine (`PolyMA`). -/
theorem polyMA_polyParamEval (c : PolyParamRule K) (a b d : K) :
    PolyMA (polyParamEval c a b d) := by
  intro w
  unfold polyParamEval
  refine (degreeOf_sum_le w _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ w _).trans (degreeOf_prod_X_le_one S w)

/-- A polynomial parametric rule satisfies `ParamPolyMA`. -/
theorem paramPolyMA_polyParamEval (c : PolyParamRule K) : ParamPolyMA (polyParamEval c) :=
  fun a b d ↦ polyMA_polyParamEval c a b d

/-- The pointwise evaluation of a polynomial parametric rule satisfies `ParamMultiAffine`. -/
theorem paramMultiAffine_polyParamEval (c : PolyParamRule K) :
    ParamMultiAffine (evalParamPoly (polyParamEval c)) :=
  paramMultiAffine_of_polyMA (paramPolyMA_polyParamEval c)

/-! ## Polynomial dependence of `paramCrossPoly` on the spectral parameters `α` -/

/-- The polynomial in `K[α₀, α₁, α₂, α₃]` evaluating to `P(α_{tr 0}, α_{tr 1}, α_{tr 2})(1_S)`. -/
def polyBoolVal (c : PolyParamRule K) (tr : Fin 3 → Fin 4) (S : Finset (Fin 8)) :
    MvPolynomial (Fin 4) K :=
  ∑ T : Finset (Fin 8), rename tr (c T) * C (∏ v ∈ T, boolVec (K := K) S v)

omit [Field K] in
private theorem comp_fin3_eq_vec {α : Fin 4 → K} (tr : Fin 3 → Fin 4) :
    α ∘ tr = ![α (tr 0), α (tr 1), α (tr 2)] := by
  ext k
  fin_cases k <;> rfl

theorem eval_polyBoolVal (c : PolyParamRule K) (tr : Fin 3 → Fin 4) (S : Finset (Fin 8))
    (α : Fin 4 → K) :
    eval α (polyBoolVal c tr S) =
      evalParamPoly (polyParamEval c) (α (tr 0)) (α (tr 1)) (α (tr 2)) (boolVec S) := by
  simp only [polyBoolVal, evalParamPoly, polyParamEval, evalP, map_sum, map_mul, map_prod,
    eval_rename, eval_C, eval_X, comp_fin3_eq_vec]

/-- Boolean homogenization over `MvPolynomial (Fin 4) K` along face direction triple `tr`. -/
def polyHomog (c : PolyParamRule K) (tr : Fin 3 → Fin 4)
    (n d : Fin 8 → MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  ∑ S : Finset (Fin 8), polyBoolVal c tr S * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))

theorem eval_polyHomog (c : PolyParamRule K) (tr : Fin 3 → Fin 4)
    (n d : Fin 8 → MvPolynomial (Fin 4) K) (α : Fin 4 → K) :
    eval α (polyHomog c tr n d) =
      homog (evalParamPoly (polyParamEval c) (α (tr 0)) (α (tr 1)) (α (tr 2)))
        (fun j ↦ eval α (n j)) (fun j ↦ eval α (d j)) := by
  simp only [polyHomog, homog, map_sum, map_mul, map_prod, map_sub, eval_polyBoolVal,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Lower-face constant term as a polynomial in `α` at fixed initial datum `z`. -/
def paramLowerBPoly (c : PolyParamRule K) (z : Fin 11 → K) (ℓ : Fin 4) :
    MvPolynomial (Fin 4) K :=
  polyHomog c (lowerTriple ℓ) (fun j ↦ C (eval z (lowerVec 0 ℓ j))) (fun _ ↦ 1)

/-- Lower-face slope as a polynomial in `α` at fixed initial datum `z`. -/
def paramLowerAPoly (c : PolyParamRule K) (z : Fin 11 → K) (ℓ : Fin 4) :
    MvPolynomial (Fin 4) K :=
  polyHomog c (lowerTriple ℓ) (fun j ↦ C (eval z (lowerVec 1 ℓ j))) (fun _ ↦ 1) -
    paramLowerBPoly c z ℓ

/-- Upper-face numerator entries as polynomials in `α` at fixed initial datum `z`. -/
def paramUpperNPoly (c : PolyParamRule K) (z : Fin 11 → K) (v : MvPolynomial (Fin 4) K) :
    Fin 4 → Fin 8 → MvPolynomial (Fin 4) K :=
  ![![C (z 1), C (z 5), C (z 6), C (z 7), -paramLowerBPoly c z 0, -paramLowerBPoly c z 1,
      -paramLowerBPoly c z 2, v],
    ![C (z 2), C (z 5), C (z 8), C (z 9), -paramLowerBPoly c z 0, -paramLowerBPoly c z 1,
      -paramLowerBPoly c z 3, v],
    ![C (z 3), C (z 6), C (z 8), C (z 10), -paramLowerBPoly c z 0, -paramLowerBPoly c z 2,
      -paramLowerBPoly c z 3, v],
    ![C (z 4), C (z 7), C (z 9), C (z 10), -paramLowerBPoly c z 1, -paramLowerBPoly c z 2,
      -paramLowerBPoly c z 3, v]]

/-- Upper-face denominator entries as polynomials in `α` at fixed initial datum `z`. -/
def paramUpperDPoly (c : PolyParamRule K) (z : Fin 11 → K) (v : MvPolynomial (Fin 4) K) :
    Fin 4 → Fin 8 → MvPolynomial (Fin 4) K :=
  ![![1, 1, 1, 1, paramLowerAPoly c z 0, paramLowerAPoly c z 1, paramLowerAPoly c z 2, v],
    ![1, 1, 1, 1, paramLowerAPoly c z 0, paramLowerAPoly c z 1, paramLowerAPoly c z 3, v],
    ![1, 1, 1, 1, paramLowerAPoly c z 0, paramLowerAPoly c z 2, paramLowerAPoly c z 3, v],
    ![1, 1, 1, 1, paramLowerAPoly c z 1, paramLowerAPoly c z 2, paramLowerAPoly c z 3, v]]

/-- Upper-face cleared constant term as a polynomial in `α` at fixed `z`. -/
def paramUpperBPoly (c : PolyParamRule K) (z : Fin 11 → K) (i : Fin 4) :
    MvPolynomial (Fin 4) K :=
  polyHomog c (upperTriple i) (paramUpperNPoly c z 0 i) (paramUpperDPoly c z 1 i)

/-- Upper-face cleared slope as a polynomial in `α` at fixed `z`. -/
def paramUpperAPoly (c : PolyParamRule K) (z : Fin 11 → K) (i : Fin 4) :
    MvPolynomial (Fin 4) K :=
  polyHomog c (upperTriple i) (paramUpperNPoly c z 1 i) (paramUpperDPoly c z 0 i)

/-- The cleared cross polynomial `C_{ij}(α; z)` viewed as a polynomial in `α ∈ K⁴` for fixed `z`. -/
def paramCrossPolyAlpha (c : PolyParamRule K) (z : Fin 11 → K) (i j : Fin 4) :
    MvPolynomial (Fin 4) K :=
  paramUpperBPoly c z i * paramUpperAPoly c z j - paramUpperBPoly c z j * paramUpperAPoly c z i

theorem eval_paramLowerBPoly (c : PolyParamRule K) (z : Fin 11 → K) (ℓ : Fin 4) (α : Fin 4 → K) :
    eval α (paramLowerBPoly c z ℓ) =
      eval z (lowerBS (paramSystem (evalParamPoly (polyParamEval c)) α) ℓ) := by
  rw [paramLowerBPoly, eval_polyHomog, lowerBS, eval_homog]
  simp only [paramSystem, eval_C, map_one, Pi.one_apply]

theorem eval_paramLowerAPoly (c : PolyParamRule K) (z : Fin 11 → K) (ℓ : Fin 4) (α : Fin 4 → K) :
    eval α (paramLowerAPoly c z ℓ) =
      eval z (lowerAS (paramSystem (evalParamPoly (polyParamEval c)) α) ℓ) := by
  rw [paramLowerAPoly, map_sub, eval_polyHomog, eval_paramLowerBPoly, lowerAS, map_sub, eval_homog]
  simp only [paramSystem, eval_C, map_one, Pi.one_apply]

private theorem eval_paramUpperNPoly (c : PolyParamRule K) (z : Fin 11 → K) (i : Fin 4)
    (α : Fin 4 → K) (v : MvPolynomial (Fin 4) K) (v' : MvPolynomial (Fin 11) K)
    (hv : eval α v = eval z v') :
    (fun j ↦ eval α (paramUpperNPoly c z v i j)) =
      fun j ↦ eval z (upperNS (paramSystem (evalParamPoly (polyParamEval c)) α) v' i j) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [paramUpperNPoly, upperNS, eval_paramLowerBPoly, hv]

private theorem eval_paramUpperDPoly (c : PolyParamRule K) (z : Fin 11 → K) (i : Fin 4)
    (α : Fin 4 → K) (v : MvPolynomial (Fin 4) K) (v' : MvPolynomial (Fin 11) K)
    (hv : eval α v = eval z v') :
    (fun j ↦ eval α (paramUpperDPoly c z v i j)) =
      fun j ↦ eval z (upperDS (paramSystem (evalParamPoly (polyParamEval c)) α) v' i j) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [paramUpperDPoly, upperDS, eval_paramLowerAPoly, hv]

theorem eval_paramUpperBPoly (c : PolyParamRule K) (z : Fin 11 → K) (i : Fin 4) (α : Fin 4 → K) :
    eval α (paramUpperBPoly c z i) =
      eval z (upperBS (paramSystem (evalParamPoly (polyParamEval c)) α) i) := by
  rw [paramUpperBPoly, eval_polyHomog, upperBS, eval_homog]
  rw [eval_paramUpperNPoly c z i α 0 0 (by simp), eval_paramUpperDPoly c z i α 1 1 (by simp)]
  rfl

theorem eval_paramUpperAPoly (c : PolyParamRule K) (z : Fin 11 → K) (i : Fin 4) (α : Fin 4 → K) :
    eval α (paramUpperAPoly c z i) =
      eval z (upperAS (paramSystem (evalParamPoly (polyParamEval c)) α) i) := by
  rw [paramUpperAPoly, eval_polyHomog, upperAS, eval_homog]
  rw [eval_paramUpperNPoly c z i α 1 1 (by simp), eval_paramUpperDPoly c z i α 0 0 (by simp)]
  rfl

/-- **Polynomiality in `α`**: at any fixed initial datum `z : Fin 11 → K`, the function
`α ↦ eval z (paramCrossPoly (evalParamPoly (polyParamEval c)) α i j)` is the evaluation of
the explicit polynomial `paramCrossPolyAlpha c z i j ∈ MvPolynomial (Fin 4) K`. -/
theorem eval_paramCrossPolyAlpha (c : PolyParamRule K) (z : Fin 11 → K) (i j : Fin 4)
    (α : Fin 4 → K) :
    eval α (paramCrossPolyAlpha c z i j) =
      eval z (paramCrossPoly (evalParamPoly (polyParamEval c)) α i j) := by
  rw [paramCrossPolyAlpha, paramCrossPoly, crossPolyS, map_sub, map_mul, map_mul, map_sub, map_mul,
    map_mul, eval_paramUpperBPoly, eval_paramUpperBPoly, eval_paramUpperAPoly,
    eval_paramUpperAPoly]

/-- Existential form of polynomiality of `paramCrossPoly` in `α`. -/
theorem exists_poly_paramCrossPoly_eval (c : PolyParamRule K) (z : Fin 11 → K) (i j : Fin 4) :
    ∃ F : MvPolynomial (Fin 4) K, ∀ α : Fin 4 → K,
      eval α F = eval z (paramCrossPoly (evalParamPoly (polyParamEval c)) α i j) :=
  ⟨paramCrossPolyAlpha c z i j, eval_paramCrossPolyAlpha c z i j⟩

/-! ## Specialization Bridge -/

/-- On the diagonal `α = (a, a, a, a)`, `paramRegPoly` equals `regPoly` of the diagonal rule. -/
theorem paramRegPoly_const {A : Type*} (P : ParamRule A K) (a : A) :
    paramRegPoly P (fun _ ↦ a) = regPoly (P a a a) := rfl

/-- On the diagonal `α = (a, a, a, a)`, `paramCrossPoly` equals `crossPoly` of the diagonal rule. -/
theorem paramCrossPoly_const {A : Type*} (P : ParamRule A K) (a : A) (i j : Fin 4) :
    paramCrossPoly P (fun _ ↦ a) i j = crossPoly (P a a a) i j := rfl

/-- **Zariski-generic agreement forces the cleared cross polynomials to vanish identically at
every `α : Fin 4 → K`** (over any infinite field `K`). -/
theorem paramPoly_crossPoly_eq_zero_of_zariski [Infinite K] (c : PolyParamRule K)
    (hZ : ParamZariskiGenericAgree (evalParamPoly (polyParamEval c))) (α : Fin 4 → K) :
    paramCrossPoly (evalParamPoly (polyParamEval c)) α 0 1 = 0 ∧
      paramCrossPoly (evalParamPoly (polyParamEval c)) α 0 2 = 0 ∧
      paramCrossPoly (evalParamPoly (polyParamEval c)) α 0 3 = 0 := by
  obtain ⟨h, hh, hGA⟩ := hZ
  have hMA := paramMultiAffine_polyParamEval c
  have hvan : ∀ (j : Fin 4), (∀ β, eval β h ≠ 0 →
      paramCrossPoly (evalParamPoly (polyParamEval c)) β 0 j = 0) →
      paramCrossPoly (evalParamPoly (polyParamEval c)) α 0 j = 0 := by
    intro j hj
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero, ← eval_paramCrossPolyAlpha c z 0 j α]
    have hF : paramCrossPolyAlpha c z 0 j = 0 := by
      refine eq_zero_of_eval_eq_zero_on_nonzero_locus hh fun β hβ ↦ ?_
      rw [eval_paramCrossPolyAlpha, hj β hβ, map_zero]
    rw [hF, map_zero]
  refine ⟨hvan 1 ?_, hvan 2 ?_, hvan 3 ?_⟩
  · intro β hβ; exact ((paramGenericAgreeS_iff hMA β).mp (hGA β hβ)).2.1
  · intro β hβ; exact ((paramGenericAgreeS_iff hMA β).mp (hGA β hβ)).2.2.1
  · intro β hβ; exact ((paramGenericAgreeS_iff hMA β).mp (hGA β hβ)).2.2.2

/-- **Polynomial-parameter diagonal specialization (`GenericAgree`)**: over any infinite field `K`,
if `polyParamEval c` satisfies `ParamZariskiGenericAgree` and the diagonal specialization
`P₀ = polyParamEval c a a a` has nonzero regularity polynomial, then `GenericAgree (evalP P₀)`. -/
theorem paramPoly_diag_specialization_genericAgree [Infinite K] (c : PolyParamRule K)
    (hZ : ParamZariskiGenericAgree (evalParamPoly (polyParamEval c))) (a : K)
    (hreg : regPoly (evalP (polyParamEval c a a a)) ≠ 0) :
    GenericAgree (evalP (polyParamEval c a a a)) := by
  have hC := paramPoly_crossPoly_eq_zero_of_zariski c hZ (fun _ ↦ a)
  simp only [paramCrossPoly_const, evalParamPoly] at hC
  exact (genericAgree_iff (multiAffine_evalP (polyMA_polyParamEval c a a a))).mpr
    ⟨hreg, hC.1, hC.2.1, hC.2.2⟩

/-- **Polynomial-parameter diagonal specialization via an eight-slope regular datum**:
equivalent formulation assuming `∃ v : Initial K, v.EightSlopeRegular (evalP P₀)`. -/
theorem paramPoly_diag_specialization_genericAgree_of_regular [Infinite K] (c : PolyParamRule K)
    (hZ : ParamZariskiGenericAgree (evalParamPoly (polyParamEval c))) (a : K)
    (hreg : ∃ v : Initial K, v.EightSlopeRegular (evalP (polyParamEval c a a a))) :
    GenericAgree (evalP (polyParamEval c a a a)) := by
  obtain ⟨v, hv⟩ := hreg
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  have hG : regPoly (evalP (polyParamEval c a a a)) ≠ 0 := by
    refine exists_eval_ne_zero_iff.mp ⟨z, ?_⟩
    exact (eval_regPoly_ne_zero_iff (multiAffine_evalP (polyMA_polyParamEval c a a a)) z).mpr hv
  exact paramPoly_diag_specialization_genericAgree c hZ a hG

end

end IntegrableSystems.CubeType.O2Param
