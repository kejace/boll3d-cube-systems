module

public import IntegrableSystems.Classification.CubeTypeN2Squares
public import IntegrableSystems.Classification.BollSystems
public import IntegrableSystems.Classification.CubeTypeN2CACPairFree

/-!
# The face polynomial of an outer square stratum

Blueprint chapter `Classification_CubeTypeN2SquareBoll`.

* `sqOneEmb`, `sqQuadOne` (and `sqThreeEmb`, `sqQuadThree`): the four-variable face polynomial
  `q_R(a, b, c, d) = R(0, a, 0, 0, b, c, 0, d)` of an eight-variable `R` (resp.
  `R(0, 0, 0, a, 0, b, c, d)`).
* `eval_sqQuadOne`, `q4Slope_sqQuadOne`, `q4Solve_sqQuadOne`: its evaluation, slope and solve.
* `single_sqQuadOne_consistent_iff`, `genericAgree_iff_single_sqQuadOne`: the single system of
  `q_R` is the quad rule `sqRuleOne R`; so generic agreement of `R` with support in
  `{1, 4, 5, 7}` is Boll consistency of `single q_R`; `genericAgree_iff_single_sqQuadThree`
  likewise for `{3, 5, 6, 7}`.
* `rename_sqQuadOne`, `degreeOf_sqQuadOne`, `mem_vars_sqQuadOne`, `irreducible_sqQuadOne`,
  `cacInput_sqQuadOne` (and the `Three` versions): for support in the square, `R` is recovered
  from `q_R`, and multi-affinity, irreducibility and full support transfer to `q_R`.
* `sqQuadOne_rename_gen_two`: the reversal `Symmetry.gen 2` exchanges the two face polynomials
  up to the slot swap `quadSwap12`.

Scope: a bridge only. No square stratum is classified; N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — square face polynomials -/

/-- The positions `1, 4, 5, 7` of the square `{1, 4, 5, 7}`. Project-local. -/
def sqOneEmb : Fin 4 → Fin 8 := ![1, 4, 5, 7]

/-- The positions `3, 5, 6, 7` of the square `{3, 5, 6, 7}`. Project-local. -/
def sqThreeEmb : Fin 4 → Fin 8 := ![3, 5, 6, 7]

/-- The face polynomial of the square `{1, 4, 5, 7}`: positions outside the square set to `0`,
positions `1, 4, 5, 7` renamed to `X₀, …, X₃`. Project-local. -/
def sqQuadOne (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 4) K :=
  aeval ![0, X 0, 0, 0, X 1, X 2, 0, X 3] R

/-- The face polynomial of the square `{3, 5, 6, 7}`. Project-local. -/
def sqQuadThree (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 4) K :=
  aeval ![0, 0, 0, X 0, 0, X 1, X 2, X 3] R

private theorem sb_eval_aeval {σ τ : Type*} (f : σ → MvPolynomial τ K) (x : τ → K)
    (R : MvPolynomial σ K) : eval x (aeval f R) = eval (fun i ↦ eval x (f i)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

/-- **Evaluation of the face polynomial** of `{1, 4, 5, 7}`. Project-local. -/
theorem eval_sqQuadOne (R : MvPolynomial (Fin 8) K) (a b c d : K) :
    eval ![a, b, c, d] (sqQuadOne R) = eval ![0, a, 0, 0, b, c, 0, d] R := by
  have h : (fun i ↦ eval ![a, b, c, d] ((![0, X 0, 0, 0, X 1, X 2, 0, X 3] :
      Fin 8 → MvPolynomial (Fin 4) K) i)) = ![0, a, 0, 0, b, c, 0, d] := by
    funext i
    fin_cases i <;> simp
  rw [sqQuadOne, sb_eval_aeval, h]

/-- **Evaluation of the face polynomial** of `{3, 5, 6, 7}`. Project-local. -/
theorem eval_sqQuadThree (R : MvPolynomial (Fin 8) K) (a b c d : K) :
    eval ![a, b, c, d] (sqQuadThree R) = eval ![0, 0, 0, a, 0, b, c, d] R := by
  have h : (fun i ↦ eval ![a, b, c, d] ((![0, 0, 0, X 0, 0, X 1, X 2, X 3] :
      Fin 8 → MvPolynomial (Fin 4) K) i)) = ![0, 0, 0, a, 0, b, c, d] := by
    funext i
    fin_cases i <;> simp
  rw [sqQuadThree, sb_eval_aeval, h]

private theorem sb_update_face_one (a b c y : K) :
    update (face 0 a 0 0 b c 0) 7 y = ![0, a, 0, 0, b, c, 0, y] := by
  funext j
  fin_cases j <;> rfl

private theorem sb_update_face_three (a b c y : K) :
    update (face 0 0 0 a 0 b c) 7 y = ![0, 0, 0, a, 0, b, c, y] := by
  funext j
  fin_cases j <;> rfl

/-- **Slope of the face polynomial** of `{1, 4, 5, 7}`: the slope of `R` at the face datum.
Project-local. -/
theorem q4Slope_sqQuadOne (R : MvPolynomial (Fin 8) K) (a b c : K) :
    q4Slope (sqQuadOne R) a b c = slope (evalP R) (face 0 a 0 0 b c 0) := by
  rw [q4Slope, slope, evalP, evalP, eval_sqQuadOne, eval_sqQuadOne, sb_update_face_one,
    sb_update_face_one]

/-- **Solve of the face polynomial** of `{1, 4, 5, 7}`: the quad rule `sqRuleOne R`.
Project-local. -/
theorem q4Solve_sqQuadOne (R : MvPolynomial (Fin 8) K) (a b c : K) :
    q4Solve (sqQuadOne R) a b c = sqRuleOne R () () a b c := by
  rw [q4Solve, q4Slope_sqQuadOne, sqRuleOne, solve, evalP, eval_sqQuadOne, sb_update_face_one]

private theorem sb_q4Slope_sqQuadThree (R : MvPolynomial (Fin 8) K) (a b c : K) :
    q4Slope (sqQuadThree R) a b c = slope (evalP R) (face 0 0 0 a 0 b c) := by
  rw [q4Slope, slope, evalP, evalP, eval_sqQuadThree, eval_sqQuadThree, sb_update_face_three,
    sb_update_face_three]

private theorem sb_q4Solve_sqQuadThree (R : MvPolynomial (Fin 8) K) (a b c : K) :
    q4Solve (sqQuadThree R) a b c = sqRuleThree R () () a b c := by
  rw [q4Solve, sb_q4Slope_sqQuadThree, sqRuleThree, solve, evalP, eval_sqQuadThree,
    sb_update_face_three]

/-- **The single system of `q_R` is the quad rule of `R`**: Boll consistency of
`single (sqQuadOne R)` is consistency of `sqRuleOne R` on its nonempty six-slope regular domain
(any field, any `R`). Project-local bridge. -/
theorem single_sqQuadOne_consistent_iff (R : MvPolynomial (Fin 8) K) :
    (BollSystem.single (sqQuadOne R)).Consistent ↔
      (∃ d, sqAdmOne R d) ∧ (sqRuleOne R).ConsistentOn (sqAdmOne R) := by
  have h1 : (fun (_ _ : Unit) a b c ↦ q4Solve (sqQuadOne R) a b c) = sqRuleOne R := by
    funext u v a b c
    rw [q4Solve_sqQuadOne]
  have h2 : (fun (_ _ : Unit) a b c ↦ q4Slope (sqQuadOne R) a b c ≠ 0) =
      fun _ _ a b c ↦ slope (evalP R) (face 0 a 0 0 b c 0) ≠ 0 := by
    funext u v a b c
    rw [q4Slope_sqQuadOne]
  rw [bollConsistent_iff_quadConsistentOn, h1, h2]
  rfl

/-- **Generic agreement on `{1, 4, 5, 7}` is Boll consistency of `single q_R`**: over an
infinite field, for multi-affine `R` with `R.vars ⊆ {1, 4, 5, 7}`. Scope: a bridge only; no
square stratum is classified. -/
theorem genericAgree_iff_single_sqQuadOne [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hMA : PolyMA R) (hR : R.vars ⊆ principalSupport 1) :
    GenericAgree (evalP R) ↔ (BollSystem.single (sqQuadOne R)).Consistent := by
  rw [genericAgree_sq_one_iff hMA hR, single_sqQuadOne_consistent_iff]

/-- The single system of `sqQuadThree R` is the quad rule `sqRuleThree R`. -/
private theorem sb_single_sqQuadThree_consistent_iff (R : MvPolynomial (Fin 8) K) :
    (BollSystem.single (sqQuadThree R)).Consistent ↔
      (∃ d, sqAdmThree R d) ∧ (sqRuleThree R).ConsistentOn (sqAdmThree R) := by
  have h1 : (fun (_ _ : Unit) a b c ↦ q4Solve (sqQuadThree R) a b c) = sqRuleThree R := by
    funext u v a b c
    rw [sb_q4Solve_sqQuadThree]
  have h2 : (fun (_ _ : Unit) a b c ↦ q4Slope (sqQuadThree R) a b c ≠ 0) =
      fun _ _ a b c ↦ slope (evalP R) (face 0 0 0 a 0 b c) ≠ 0 := by
    funext u v a b c
    rw [sb_q4Slope_sqQuadThree]
  rw [bollConsistent_iff_quadConsistentOn, h1, h2]
  rfl

/-- **Generic agreement on `{3, 5, 6, 7}` is Boll consistency of `single (sqQuadThree R)`**:
over an infinite field, for multi-affine `R` with `R.vars ⊆ {3, 5, 6, 7}`. Scope: a bridge
only; no square stratum is classified. -/
theorem genericAgree_iff_single_sqQuadThree [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hMA : PolyMA R) (hR : R.vars ⊆ principalSupport 3) :
    GenericAgree (evalP R) ↔ (BollSystem.single (sqQuadThree R)).Consistent := by
  rw [genericAgree_sq_three_iff hMA hR, sb_single_sqQuadThree_consistent_iff]

/-! ## Recovering `R`: rename, degrees, variables, irreducibility -/

private theorem sb_sqOneEmb_injective : Injective (sqOneEmb : Fin 4 → Fin 8) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sqOneEmb]

/-- `sqQuadOne` is a left inverse of `rename sqOneEmb` on all polynomials. -/
private theorem sb_sqQuadOne_rename (p : MvPolynomial (Fin 4) K) :
    sqQuadOne (rename sqOneEmb p) = p := by
  have h : ((![0, X 0, 0, 0, X 1, X 2, 0, X 3] : Fin 8 → MvPolynomial (Fin 4) K) ∘ sqOneEmb) =
      X := by
    funext i
    fin_cases i <;> rfl
  rw [sqQuadOne, aeval_rename, h, aeval_X_left_apply]

private theorem sb_range (hR : (R : MvPolynomial (Fin 8) K).vars ⊆ principalSupport 1) :
    (R.vars : Set (Fin 8)) ⊆ Set.range sqOneEmb := by
  intro v hv
  have hv' := hR hv
  fin_cases v <;> simp [principalSupport] at hv' <;>
    first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩

/-- **Recovering `R` from its face polynomial**: for `R.vars ⊆ {1, 4, 5, 7}`,
`rename sqOneEmb (sqQuadOne R) = R`. Project-local. -/
theorem rename_sqQuadOne {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 1) :
    rename sqOneEmb (sqQuadOne R) = R := by
  obtain ⟨p, rfl⟩ := exists_rename_eq_of_vars_subset_range R sqOneEmb sb_sqOneEmb_injective
    (sb_range hR)
  rw [sb_sqQuadOne_rename]

/-- **Degrees of the face polynomial**: for `R.vars ⊆ {1, 4, 5, 7}`, the degree of `q_R` in `i`
is the degree of `R` in `sqOneEmb i`. Project-local. -/
theorem degreeOf_sqQuadOne {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 1)
    (i : Fin 4) : (sqQuadOne R).degreeOf i = R.degreeOf (sqOneEmb i) := by
  conv_rhs => rw [← rename_sqQuadOne hR]
  exact (degreeOf_rename_of_injective sb_sqOneEmb_injective i).symm

/-- **Variables of the face polynomial**: for `R.vars ⊆ {1, 4, 5, 7}`,
`i ∈ vars q_R ↔ sqOneEmb i ∈ vars R`. Project-local. -/
theorem mem_vars_sqQuadOne {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 1)
    (i : Fin 4) : i ∈ (sqQuadOne R).vars ↔ sqOneEmb i ∈ R.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero, degreeOf_sqQuadOne hR]

/-- **Irreducibility transfers to the face polynomial**: for irreducible `R` with
`R.vars ⊆ {1, 4, 5, 7}`, `sqQuadOne R` is irreducible. (The support hypothesis is needed:
`sqQuadOne (X₀ + X₁X₄) = X₀X₁`.) Project-local. -/
theorem irreducible_sqQuadOne {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 1)
    (hirr : Irreducible R) : Irreducible (sqQuadOne R) := by
  have hRe := rename_sqQuadOne hR
  refine irreducible_iff.mpr ⟨fun hu ↦ hirr.not_isUnit ?_, fun g h hgh ↦ ?_⟩
  · rw [← hRe]
    exact hu.map _
  · have hR' : R = rename sqOneEmb g * rename sqOneEmb h := by
      rw [← map_mul, ← hgh, hRe]
    rcases hirr.isUnit_or_isUnit hR' with hg | hh
    · left
      rw [← sb_sqQuadOne_rename g]
      exact hg.map _
    · right
      rw [← sb_sqQuadOne_rename h]
      exact hh.map _

/-- **The CAC input bundle**: for irreducible multi-affine `R` with `R.vars = {1, 4, 5, 7}`, the
face polynomial `q_R` is multi-affine, irreducible and has all four variables. Project-local. -/
theorem cacInput_sqQuadOne {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 1) :
    (∀ i, (sqQuadOne R).degreeOf i ≤ 1) ∧ Irreducible (sqQuadOne R) ∧
      ∀ i, i ∈ (sqQuadOne R).vars := by
  refine ⟨fun i ↦ ?_, irreducible_sqQuadOne hv.le hirr, fun i ↦ ?_⟩
  · rw [degreeOf_sqQuadOne hv.le]
    exact hMA _
  · rw [mem_vars_sqQuadOne hv.le, hv]
    fin_cases i <;> decide

/-! ## The square `{3, 5, 6, 7}` through the reversal `Symmetry.gen 2` -/

/-- **The reversal exchanges the two face polynomials**: `q_{ρR} = quadSwap12 (sqQuadThree R)`
for `ρ = Symmetry.gen 2` (any `R`). Project-local. -/
theorem sqQuadOne_rename_gen_two (R : MvPolynomial (Fin 8) K) :
    sqQuadOne (rename (Symmetry.gen 2) R) = quadSwap12 (sqQuadThree R) := by
  rw [sqQuadOne, aeval_rename, quadSwap12, sqQuadThree, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext j
  fin_cases j <;> simp [Symmetry.gen, Symmetry.genFun, Equiv.swap_apply_of_ne_of_ne]

private theorem sb_sqThreeEmb_injective : Injective (sqThreeEmb : Fin 4 → Fin 8) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sqThreeEmb]

private theorem sb_sqQuadThree_rename (p : MvPolynomial (Fin 4) K) :
    sqQuadThree (rename sqThreeEmb p) = p := by
  have h : ((![0, 0, 0, X 0, 0, X 1, X 2, X 3] : Fin 8 → MvPolynomial (Fin 4) K) ∘
      sqThreeEmb) = X := by
    funext i
    fin_cases i <;> rfl
  rw [sqQuadThree, aeval_rename, h, aeval_X_left_apply]

private theorem sb_range_three
    (hR : (R : MvPolynomial (Fin 8) K).vars ⊆ principalSupport 3) :
    (R.vars : Set (Fin 8)) ⊆ Set.range sqThreeEmb := by
  intro v hv
  have hv' := hR hv
  fin_cases v <;> simp [principalSupport] at hv' <;>
    first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩

/-- **Recovering `R`** on `{3, 5, 6, 7}`: `rename sqThreeEmb (sqQuadThree R) = R`.
Project-local. -/
theorem rename_sqQuadThree {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 3) :
    rename sqThreeEmb (sqQuadThree R) = R := by
  obtain ⟨p, rfl⟩ := exists_rename_eq_of_vars_subset_range R sqThreeEmb
    sb_sqThreeEmb_injective (sb_range_three hR)
  rw [sb_sqQuadThree_rename]

/-- **Degrees of the face polynomial** on `{3, 5, 6, 7}`. Project-local. -/
theorem degreeOf_sqQuadThree {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 3)
    (i : Fin 4) : (sqQuadThree R).degreeOf i = R.degreeOf (sqThreeEmb i) := by
  conv_rhs => rw [← rename_sqQuadThree hR]
  exact (degreeOf_rename_of_injective sb_sqThreeEmb_injective i).symm

/-- **Variables of the face polynomial** on `{3, 5, 6, 7}`. Project-local. -/
theorem mem_vars_sqQuadThree {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 3)
    (i : Fin 4) : i ∈ (sqQuadThree R).vars ↔ sqThreeEmb i ∈ R.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero, degreeOf_sqQuadThree hR]

/-- **Irreducibility transfers** to `sqQuadThree R` for `R.vars ⊆ {3, 5, 6, 7}`.
Project-local. -/
theorem irreducible_sqQuadThree {R : MvPolynomial (Fin 8) K}
    (hR : R.vars ⊆ principalSupport 3) (hirr : Irreducible R) :
    Irreducible (sqQuadThree R) := by
  have hRe := rename_sqQuadThree hR
  refine irreducible_iff.mpr ⟨fun hu ↦ hirr.not_isUnit ?_, fun g h hgh ↦ ?_⟩
  · rw [← hRe]
    exact hu.map _
  · have hR' : R = rename sqThreeEmb g * rename sqThreeEmb h := by
      rw [← map_mul, ← hgh, hRe]
    rcases hirr.isUnit_or_isUnit hR' with hg | hh
    · left
      rw [← sb_sqQuadThree_rename g]
      exact hg.map _
    · right
      rw [← sb_sqQuadThree_rename h]
      exact hh.map _

/-- **The CAC input bundle** on `{3, 5, 6, 7}`: for irreducible multi-affine `R` with
`R.vars = {3, 5, 6, 7}`, `sqQuadThree R` is multi-affine, irreducible and has all four
variables. Project-local. -/
theorem cacInput_sqQuadThree {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hMA : PolyMA R) (hv : R.vars = principalSupport 3) :
    (∀ i, (sqQuadThree R).degreeOf i ≤ 1) ∧ Irreducible (sqQuadThree R) ∧
      ∀ i, i ∈ (sqQuadThree R).vars := by
  refine ⟨fun i ↦ ?_, irreducible_sqQuadThree hv.le hirr, fun i ↦ ?_⟩
  · rw [degreeOf_sqQuadThree hv.le]
    exact hMA _
  · rw [mem_vars_sqQuadThree hv.le, hv]
    fin_cases i <;> decide

end

end IntegrableSystems.CubeType
