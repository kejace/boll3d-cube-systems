module

public import IntegrableSystems.Classification.CubeTypeN2HomQuadRed

/-!
# Content times a rank-one linear factor: the face polynomials of an arbitrary content

Blueprint chapter `Classification_CubeTypeN2ProdFaces`.

* `lowerSub`, `upperSub`, `prodLower`, `prodUpper`: a content `A` substituted into the eight
  faces of the initial datum, as polynomials in the eleven initial values (`upperSub` uses the
  values solved from `linear b`); `prodLower_linPoly`, `prodUpper_linPoly` recover `redLower`,
  `redUpper`; `eval_prodLower`, `eval_prodUpper` (any field).
* `exists_facesSat_prod_iff` (`K` infinite): the face datum iff the eight face polynomials are
  nonzero; `prodLower_ne_zero_iff`: for `A` free of `X₇` the lower ones are nonzero iff `A ≠ 0`.
* `genericAgree_mul_linPoly_iff` (`K` infinite, `A` free of `X₇`, `A * linPoly b` multi-affine):
  generic agreement iff `b₇ ≠ 0`, `RankOne b`, `A ≠ 0` and the four `prodUpper A b i ≠ 0`.
  Degree-free: `A` is an arbitrary content.
* `baseFace`, `prodUpper_single_seven`, `genericAgree_mul_X_seven_iff`: the vertex factor `X₇`
  (GA iff `A(X₀, X₁, X₂, X₃, 0, 0, 0, 0) ≠ 0`); examples `X₀X₁X₇` (GA), `X₀X₄X₇` (not GA).

Scope: a content `A` free of `X₇` times a rank-one linear factor, over an infinite field. Not
proved here: an explicit list of the quadratic `A` satisfying the upper conditions for each
support of `b`, products with a quadratic `X₇`-factor, any statement modulo the declared
relation, N2/O2-completeness, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — face polynomials of a content -/

section Subs

/-- The substitution of lower face `j`: the seven known slots and `0` in slot `7`.
Project-local. -/
def lowerSub (j : Fin 4) : Fin 8 → MvPolynomial (Fin 11) K :=
  ![X (lowerIdx j 0), X (lowerIdx j 1), X (lowerIdx j 2), X (lowerIdx j 3), X (lowerIdx j 4),
    X (lowerIdx j 5), X (lowerIdx j 6), 0]

/-- The substitution of upper face `i` computed with `linear b`: four initial slots, three
solved values, and `0` in slot `7`. Project-local. -/
def upperSub (b : Fin 8 → K) (i : Fin 4) : Fin 8 → MvPolynomial (Fin 11) K :=
  ![X (upperIdx i 0), X (upperIdx i 1), X (upperIdx i 2), X (upperIdx i 3),
    redSolved b (upperLow i 0), redSolved b (upperLow i 1), redSolved b (upperLow i 2), 0]

/-- A content `A` on lower face `j`, as a polynomial in the eleven initial values.
Project-local. -/
def prodLower (A : MvPolynomial (Fin 8) K) (j : Fin 4) : MvPolynomial (Fin 11) K :=
  aeval (lowerSub j) A

/-- A content `A` on upper face `i` computed with `linear b`, as a polynomial in the eleven
initial values. Project-local. -/
def prodUpper (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K) (i : Fin 4) :
    MvPolynomial (Fin 11) K :=
  aeval (upperSub b i) A

private theorem npf_aeval_linPoly (a : Fin 8 → K) (σ : Fin 8 → MvPolynomial (Fin 11) K) :
    aeval σ (linPoly a) = ∑ s, C (a s) * σ s := by
  simp [linPoly, algebraMap_eq]

/-- Linear contents recover `redLower`. Project-local. -/
theorem prodLower_linPoly (a : Fin 8 → K) (j : Fin 4) : prodLower (linPoly a) j = redLower a j := by
  rw [prodLower, npf_aeval_linPoly, Fin.sum_univ_eight]
  simp [lowerSub, redLower]

/-- Linear contents recover `redUpper`. Project-local. -/
theorem prodUpper_linPoly (a b : Fin 8 → K) (i : Fin 4) :
    prodUpper (linPoly a) b i = redUpper a b i := by
  rw [prodUpper, npf_aeval_linPoly, Fin.sum_univ_eight]
  simp [upperSub, redUpper]

private theorem npf_eval_aeval (σ : Fin 8 → MvPolynomial (Fin 11) K) (z : Fin 11 → K)
    (A : MvPolynomial (Fin 8) K) :
    eval z (aeval σ A) = evalP A (fun s ↦ eval z (σ s)) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [evalP]
  | add p q hp hq => simp [evalP] at hp hq ⊢; rw [hp, hq]
  | mul_X p s hp => simp only [evalP] at hp ⊢; rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

private theorem npf_eval_redSolved (b : Fin 8 → K) (z : Fin 11 → K) (j : Fin 4) :
    eval z (redSolved b j) = solve (linear b) ((initialOfCoords z).lowerFace j) := by
  rw [linear_solve, redSolved, map_neg, map_mul, eval_C, eval_redLower]
  have h7 : (initialOfCoords z).lowerFace j 7 = 0 := by
    fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
  rw [linear, h7, div_eq_inv_mul]
  ring

/-- Evaluation of `prodLower A j` is `evalP A` on lower face `j`. Project-local. -/
theorem eval_prodLower (A : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (j : Fin 4) :
    eval z (prodLower A j) = evalP A ((initialOfCoords z).lowerFace j) := by
  rw [prodLower, npf_eval_aeval]
  congr 1
  funext s
  fin_cases j <;> fin_cases s <;>
    simp [lowerSub, lowerIdx, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]

/-- Evaluation of `prodUpper A b i` is `evalP A` on upper face `i` computed with `linear b`.
Project-local. -/
theorem eval_prodUpper (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K) (z : Fin 11 → K)
    (i : Fin 4) :
    eval z (prodUpper A b i) = evalP A ((initialOfCoords z).upperFace (linear b) i) := by
  rw [prodUpper, npf_eval_aeval]
  congr 1
  funext s
  fin_cases i <;> fin_cases s <;>
    simp [upperSub, upperIdx, upperLow, npf_eval_redSolved, Initial.upperFace,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.lowerFace, face,
      initialOfCoords]

end Subs

/-! ## The criterion -/

section Criterion

private theorem npf_facesSat_iff (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K) (z : Fin 11 → K) :
    (initialOfCoords z).FacesSat (linear b) (fun F ↦ evalP A F ≠ 0) ↔
      (∀ j, eval z (prodLower A j) ≠ 0) ∧ ∀ i, eval z (prodUpper A b i) ≠ 0 := by
  simp only [eval_prodLower, eval_prodUpper, Fin.forall_fin_succ, Initial.FacesSat]
  simp [Initial.lowerFace, Initial.upperFace, and_assoc]

/-- **The face condition as eight nonzero polynomials** (`K` infinite). Project-local. -/
theorem exists_facesSat_prod_iff [Infinite K] (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K) :
    (∃ z : Fin 11 → K, (initialOfCoords z).FacesSat (linear b) (fun F ↦ evalP A F ≠ 0)) ↔
      (∀ j, prodLower A j ≠ 0) ∧ ∀ i, prodUpper A b i ≠ 0 := by
  simp only [npf_facesSat_iff]
  constructor
  · rintro ⟨z, hl, hu⟩
    exact ⟨fun j h ↦ hl j (by rw [h, map_zero]), fun i h ↦ hu i (by rw [h, map_zero])⟩
  · rintro ⟨hl, hu⟩
    have hp : (∏ j, prodLower A j) * ∏ i, prodUpper A b i ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hl j)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i)
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hp
    rw [map_mul, map_prod, map_prod] at hz
    exact ⟨z, fun j ↦ Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz) j (mem_univ j),
      fun i ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) i (mem_univ i)⟩

private theorem npf_aeval_congr {L : Type*} [CommRing L] [Algebra K L] {σ τ : Fin 8 → L}
    (A : MvPolynomial (Fin 8) K) (h : ∀ s ∈ A.vars, σ s = τ s) : aeval σ A = aeval τ A := by
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i c hi hc
  exact h i ((mem_vars_iff_mem_support i).mpr ⟨c, mem_support_iff.mpr hc, hi⟩)

/-- Injective extensions of the lower-face index maps. -/
private def npf_lowerEmb (j : Fin 4) : Fin 8 → Fin 11 :=
  ![lowerIdx j 0, lowerIdx j 1, lowerIdx j 2, lowerIdx j 3, lowerIdx j 4, lowerIdx j 5,
    lowerIdx j 6, ![4, 3, 2, 1] j]

private theorem npf_lowerEmb_injective (j : Fin 4) : Injective (npf_lowerEmb j) := by
  fin_cases j <;> decide

private theorem npf_prodLower_eq_rename {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (j : Fin 4) : prodLower A j = rename (npf_lowerEmb j) A := by
  rw [prodLower, npf_aeval_congr A (τ := fun s ↦ X (npf_lowerEmb j s))]
  · rw [← aeval_X_left_apply (rename (npf_lowerEmb j) A), aeval_rename]
    rfl
  intro s hs
  have hs7 : s ≠ 7 := fun h ↦ hA (h ▸ hs)
  fin_cases j <;> fin_cases s <;> simp_all [lowerSub, npf_lowerEmb, lowerIdx]

/-- **Lower faces**: for `A` free of `X₇`, `prodLower A j ≠ 0` iff `A ≠ 0` (any field).
Project-local. -/
theorem prodLower_ne_zero_iff {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (j : Fin 4) : prodLower A j ≠ 0 ↔ A ≠ 0 := by
  rw [npf_prodLower_eq_rename hA j, Ne, Ne, ← map_zero (rename (npf_lowerEmb j)),
    (rename_injective _ (npf_lowerEmb_injective j)).eq_iff]

private theorem npf_evalP_update_seven {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (f : Fin 8 → K) (y : K) : evalP A (update f 7 y) = evalP A f := by
  simp only [evalP, ← coe_aeval_eq_eval]
  apply npf_aeval_congr A
  intro s hs
  have hs7 : s ≠ 7 := fun h ↦ hA (h ▸ hs)
  simp [update, hs7]

/-- **Content times a rank-one linear factor** (`K` infinite; `A` free of `X₇`; the product
multi-affine): generic agreement iff `b₇ ≠ 0`, `RankOne b`, `A ≠ 0` and the four upper face
polynomials are nonzero. Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_mul_linPoly_iff [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : (7 : Fin 8) ∉ A.vars) (b : Fin 8 → K) (hMA : PolyMA (A * linPoly b)) :
    GenericAgree (evalP (A * linPoly b)) ↔
      b 7 ≠ 0 ∧ RankOne b ∧ A ≠ 0 ∧ ∀ i, prodUpper A b i ≠ 0 := by
  have key : evalP (A * linPoly b) = fun f ↦ evalP A f * (0 + linear b f) := by
    rw [evalP_mul, evalP_linPoly]
    simp only [zero_add]
  have hGF : MultiAffine fun f ↦ evalP A f * (0 + linear b f) := key ▸ multiAffine_evalP hMA
  rw [key, genericAgree_mul_affine_iff 0 b (npf_evalP_update_seven hA) hGF]
  simp only [zero_add]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hex : (∃ v : Initial K, v.FacesSat (linear b) (fun F ↦ evalP A F ≠ 0)) ↔
      ∃ z : Fin 11 → K, (initialOfCoords z).FacesSat (linear b) (fun F ↦ evalP A F ≠ 0) := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
      exact ⟨z, hv⟩
    · rintro ⟨z, hz⟩
      exact ⟨_, hz⟩
  have hlow : (∀ j, prodLower A j ≠ 0) ↔ A ≠ 0 :=
    ⟨fun h ↦ (prodLower_ne_zero_iff hA 0).mp (h 0), fun h j ↦ (prodLower_ne_zero_iff hA j).mpr h⟩
  rw [hex, exists_facesSat_prod_iff, hlow]

end Criterion

/-! ## The vertex factor -/

section Vertex

/-- The content on the base face: slots `4, 5, 6, 7` set to `0`,
`A(X₀, X₁, X₂, X₃, 0, 0, 0, 0)`. Project-local. -/
def baseFace (A : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval ![X 0, X 1, X 2, X 3, 0, 0, 0, 0] A

/-- Injective extensions of the upper-face index maps. -/
private def npf_upperEmb (i : Fin 4) : Fin 8 → Fin 11 :=
  ![upperIdx i 0, upperIdx i 1, upperIdx i 2, upperIdx i 3,
    ![0, 0, 0, 0] i, ![2, 1, 1, 1] i, ![3, 3, 2, 2] i, ![4, 4, 4, 3] i]

private theorem npf_upperEmb_injective (i : Fin 4) : Injective (npf_upperEmb i) := by
  fin_cases i <;> decide

/-- **Upper faces for the vertex factor** `b = l e₇` (`l ≠ 0`): `prodUpper A b i ≠ 0` iff
`baseFace A ≠ 0`. Project-local. -/
theorem prodUpper_single_seven (A : MvPolynomial (Fin 8) K) {l : K} (_hl : l ≠ 0) (i : Fin 4) :
    prodUpper A (Pi.single 7 l) i ≠ 0 ↔ baseFace A ≠ 0 := by
  -- `l ≠ 0` keeps `b` a regular vertex factor; the solved values vanish for every `l`.
  have hsol : ∀ j, redSolved (Pi.single 7 l : Fin 8 → K) j = 0 := fun j ↦ by
    simp [redSolved, redLower]
  have heq : prodUpper A (Pi.single 7 l) i = rename (npf_upperEmb i) (baseFace A) := by
    have hs : upperSub (Pi.single 7 l) i =
        fun s ↦ rename (npf_upperEmb i) (![X 0, X 1, X 2, X 3, 0, 0, 0, 0] s) := by
      funext s
      fin_cases s <;> simp [upperSub, hsol, npf_upperEmb]
    rw [prodUpper, baseFace, ← AlgHom.comp_apply, comp_aeval, hs]
  rw [heq, Ne, Ne, ← map_zero (rename (npf_upperEmb i)),
    (rename_injective _ (npf_upperEmb_injective i)).eq_iff]

private theorem npf_linPoly_single (u : Fin 8) (c : K) :
    linPoly (Pi.single u c) = C c * X u := by
  rw [linPoly, Finset.sum_eq_single u]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

private theorem npf_polyMA_mul_X_seven {A : MvPolynomial (Fin 8) K} (hA : (7 : Fin 8) ∉ A.vars)
    (hMA : PolyMA A) : PolyMA (A * X 7) := fun v ↦ by
  have h7 : A.degreeOf 7 = 0 := by
    by_contra h
    exact hA (mem_vars_iff_degreeOf_ne_zero.mpr h)
  refine (degreeOf_mul_le v A (X 7)).trans ?_
  rw [degreeOf_X]
  by_cases hv : v = 7
  · subst hv
    simp [h7]
  · simpa [hv] using hMA v

/-- **The vertex factor** (`K` infinite; `A` multi-affine and free of `X₇`): `A · X₇` has
generic agreement iff `baseFace A ≠ 0`. Not modulo the declared relation, not N2/O2, not
BHCC. -/
theorem genericAgree_mul_X_seven_iff [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : (7 : Fin 8) ∉ A.vars) (hMA : PolyMA A) :
    GenericAgree (evalP (A * X 7)) ↔ baseFace A ≠ 0 := by
  have e : (X 7 : MvPolynomial (Fin 8) K) = linPoly (Pi.single 7 1) := by
    simp [npf_linPoly_single]
  have hPMA := npf_polyMA_mul_X_seven hA hMA
  rw [e] at hPMA ⊢
  rw [genericAgree_mul_linPoly_iff hA _ hPMA]
  have hr : RankOne (Pi.single 7 1 : Fin 8 → K) := by simp [RankOne]
  simp only [prodUpper_single_seven A one_ne_zero]
  constructor
  · rintro ⟨-, -, -, h⟩
    exact h 0
  · intro h
    refine ⟨by simp, hr, fun hA0 ↦ h (by rw [hA0, baseFace, map_zero]), fun _ ↦ h⟩

private theorem npf_seven_notMem_vars_X_mul_X {u w : Fin 8} (hu : u ≠ 7) (hw : w ≠ 7) :
    (7 : Fin 8) ∉ (X u * X w : MvPolynomial (Fin 8) K).vars := fun h ↦ by
  have := vars_mul (X u : MvPolynomial (Fin 8) K) (X w) h
  simp [vars_X] at this
  rcases this with h | h
  · exact hu h.symm
  · exact hw h.symm

private theorem npf_polyMA_X_mul_X {u w : Fin 8} (huw : u ≠ w) :
    PolyMA (X u * X w : MvPolynomial (Fin 8) K) := fun v ↦ by
  rw [degreeOf_mul_eq (X_ne_zero _) (X_ne_zero _), degreeOf_X, degreeOf_X]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) huw
  all_goals omega

/-- **Example**: over an infinite field `X₀ X₁ X₇` has generic agreement. Project-local. -/
theorem genericAgree_X_zero_mul_X_one_mul_X_seven [Infinite K] :
    GenericAgree (evalP (X 0 * X 1 * X 7 : MvPolynomial (Fin 8) K)) := by
  rw [genericAgree_mul_X_seven_iff (npf_seven_notMem_vars_X_mul_X (by decide) (by decide))
    (npf_polyMA_X_mul_X (by decide))]
  simp [baseFace, X_ne_zero]

/-- **Example**: over an infinite field `X₀ X₄ X₇` has no generic agreement. Project-local. -/
theorem not_genericAgree_X_zero_mul_X_four_mul_X_seven [Infinite K] :
    ¬ GenericAgree (evalP (X 0 * X 4 * X 7 : MvPolynomial (Fin 8) K)) := by
  rw [genericAgree_mul_X_seven_iff (npf_seven_notMem_vars_X_mul_X (by decide) (by decide))
    (npf_polyMA_X_mul_X (by decide))]
  simp [baseFace]

end Vertex

end

end IntegrableSystems.CubeType
