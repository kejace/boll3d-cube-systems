module

public import IntegrableSystems.Classification.CubeTypeU0BaseSlope
public import IntegrableSystems.Classification.CubeTypeN2Linear

/-!
# The constant-slope branch of `U₀` in total degree `≤ 2`

The constant-slope branch is `slopePoly R = C c` with `c ≠ 0`. Under `PolyMA R`, total degree
`≤ 2` and generic agreement over an infinite field, all pair coefficients vanish, so `R` is
affine-linear and the branch is the affine rank-one family (`genericAgree_affineLinear_iff`).

This settles one slope-support branch of `U₀` in total degree `≤ 2` only. It does not classify
`U₀`, N2 or O2, and it is not a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — constant-slope branch -/

/-- **Constant slope: agreement at every packet.** Over an infinite field, a multi-affine `R`
with constant nonzero slope that generically agrees agrees at every packet. Project-local. -/
theorem agree_of_constSlope [Infinite K] {R : MvPolynomial (Fin 8) K} {c : K} (hR : PolyMA R)
    (hs : slopePoly R = C c) (hc : c ≠ 0) (h : GenericAgree (evalP R)) (v : Initial K) :
    v.Agree (evalP R) :=
  agree_of_genericAgree (multiAffine_evalP hR) h v
    (eightSlopeRegular_of_slope_eq hc (fun F ↦ by rw [← eval_slopePoly, hs, eval_C]) v)

/-- The general quadratic `k + ∑ ℓᵢ yᵢ + ∑_{i<j} q_{ij} yᵢ yⱼ` in seven arguments, over any
commutative ring (only the entries `q i j` with `i < j` are used). -/
def csB {A : Type*} [CommRing A] (k : A) (l : Fin 7 → A) (q : Fin 7 → Fin 7 → A)
    (y₀ y₁ y₂ y₃ y₄ y₅ y₆ : A) : A :=
  k + l 0 * y₀ + l 1 * y₁ + l 2 * y₂ + l 3 * y₃ + l 4 * y₄ + l 5 * y₅ + l 6 * y₆ +
    q 0 1 * y₀ * y₁ + q 0 2 * y₀ * y₂ + q 0 3 * y₀ * y₃ + q 0 4 * y₀ * y₄ + q 0 5 * y₀ * y₅ +
    q 0 6 * y₀ * y₆ + q 1 2 * y₁ * y₂ + q 1 3 * y₁ * y₃ + q 1 4 * y₁ * y₄ + q 1 5 * y₁ * y₅ +
    q 1 6 * y₁ * y₆ + q 2 3 * y₂ * y₃ + q 2 4 * y₂ * y₄ + q 2 5 * y₂ * y₅ + q 2 6 * y₂ * y₆ +
    q 3 4 * y₃ * y₄ + q 3 5 * y₃ * y₅ + q 3 6 * y₃ * y₆ + q 4 5 * y₄ * y₅ + q 4 6 * y₄ * y₆ +
    q 5 6 * y₅ * y₆

/-- The polynomial `csB` with coefficients `k, ℓ, q` in the variables `X₀, …, X₆`. -/
def csPoly (k : K) (l : Fin 7 → K) (q : Fin 7 → Fin 7 → K) : MvPolynomial (Fin 8) K :=
  csB (C k) (fun i ↦ C (l i)) (fun i j ↦ C (q i j)) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6)

/-- Evaluation of `csPoly` is `csB` of the first seven values. -/
theorem eval_csPoly (k : K) (l : Fin 7 → K) (q : Fin 7 → Fin 7 → K) (f : Fin 8 → K) :
    eval f (csPoly k l q) = csB k l q (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
  simp [csPoly, csB]

/-- The slope-one expansion: a multi-affine `R` of total degree `≤ 2` with `slopePoly R = C 1`
is `X₇ + csPoly k ℓ q`. -/
private theorem eq_X_seven_add_csPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hdeg : R.totalDegree ≤ 2) (hs : slopePoly R = C 1) :
    ∃ (k : K) (l : Fin 7 → K) (q : Fin 7 → Fin 7 → K), R = X 7 + csPoly k l q := by
  have hR7 := eq_X_seven_mul_slopePoly_add hR
  rw [hs, C_1, mul_one] at hR7
  have hPd : (constPoly R).totalDegree ≤ 2 := by
    rw [eq_sub_of_add_eq' hR7.symm]
    exact (totalDegree_sub _ _).trans (max_le hdeg (by rw [totalDegree_X]; omega))
  have hv : (constPoly R).vars ⊆ {0, 1, 2, 3, 4, 5, 6} := fun i hi ↦ by
    have h7 := (Finset.mem_erase.mp (vars_constPoly_subset R hi)).1
    revert h7
    fin_cases i <;> simp
  obtain ⟨c, hc, hP⟩ := exists_multilinear_expansion {0, 1, 2, 3, 4, 5, 6} (constPoly R)
    (fun j _ ↦ affIn_of_polyMA (polyMA_constPoly hR) j) hv
  have hc' : c = fun T ↦ if T.card ≤ 2 then c T else 0 := by
    funext T
    split_ifs with hT
    · rfl
    · exact hc T (by omega)
  rw [hc'] at hP
  simp only [Finset.sum_powerset_insert (show (0 : Fin 8) ∉ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) by
      decide),
    Finset.sum_powerset_insert (show (1 : Fin 8) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 8)) by decide),
    Finset.sum_powerset_insert (show (2 : Fin 8) ∉ ({3, 4, 5, 6} : Finset (Fin 8)) by decide),
    Finset.sum_powerset_insert (show (3 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8)) by decide),
    Finset.sum_powerset_insert (show (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8)) by decide),
    Finset.sum_powerset_insert (show (5 : Fin 8) ∉ ({6} : Finset (Fin 8)) by decide),
    show ({6} : Finset (Fin 8)).powerset = {∅, {6}} by decide,
    Finset.sum_pair (show (∅ : Finset (Fin 8)) ≠ {6} by decide)] at hP
  simp (config := { decide := true }) only [Finset.prod_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.prod_singleton, Finset.prod_empty, Finset.insert_empty] at hP
  refine ⟨c ∅, fun i ↦ c {Fin.castSucc i}, fun i j ↦ c {Fin.castSucc i, Fin.castSucc j}, ?_⟩
  conv_lhs => rw [hR7, hP]
  simp [csPoly, csB]
  ring

/-- Scaling commutes with the slope polynomial. -/
theorem slopePoly_C_mul (a : K) (R : MvPolynomial (Fin 8) K) :
    slopePoly (C a * R) = C a * slopePoly R := by
  simp only [slopePoly, map_mul, aeval_C, algebraMap_eq]
  ring

/-- **Normalisation and expansion** (constant-slope branch). For `PolyMA R`, total degree `≤ 2`
and `slopePoly R = C c` with `c ≠ 0`, the normalised `R' = C c⁻¹ * R` is multi-affine of total
degree `≤ 2` with slope `C 1`, generically agrees iff `R` does, and equals
`X₇ + csPoly k ℓ q = X₇ + k + ∑ ℓᵢ Xᵢ + ∑_{i<j≤6} q_{ij} Xᵢ Xⱼ` for some scalars. Not a
classification of `U₀`. -/
theorem constSlope_expansion {R : MvPolynomial (Fin 8) K} {c : K} (hR : PolyMA R)
    (hdeg : R.totalDegree ≤ 2) (hs : slopePoly R = C c) (hc : c ≠ 0) :
    PolyMA (C c⁻¹ * R) ∧ (C c⁻¹ * R).totalDegree ≤ 2 ∧ slopePoly (C c⁻¹ * R) = C 1 ∧
      (GenericAgree (evalP (C c⁻¹ * R)) ↔ GenericAgree (evalP R)) ∧
      ∃ (k : K) (l : Fin 7 → K) (q : Fin 7 → Fin 7 → K), C c⁻¹ * R = X 7 + csPoly k l q := by
  have hMA : PolyMA (C c⁻¹ * R) := fun v ↦ (degreeOf_C_mul_le _ _ _).trans (hR v)
  have hd : (C c⁻¹ * R).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdeg)
  have hs' : slopePoly (C c⁻¹ * R) = C 1 := by
    rw [slopePoly_C_mul, hs, ← C_mul, inv_mul_cancel₀ hc]
  refine ⟨hMA, hd, hs', ?_, eq_X_seven_add_csPoly hMA hd hs'⟩
  have : evalP (C c⁻¹ * R) = fun f ↦ c⁻¹ * evalP R f := by
    funext f; simp [evalP]
  rw [this, Symmetry.genericAgree_smul_iff (inv_ne_zero hc)]

/-! ## The top values in the slope-one normal form -/

/-- Top value through upper face `1`, slope one: `-B(x₁, x₁₂, x₁₃, x₁₄, x₁₂₃, x₁₂₄, x₁₃₄)` with
`x_F = -B(lower face F)`. -/
def csT₁ {A : Type*} [CommRing A] (k : A) (l : Fin 7 → A) (q : Fin 7 → Fin 7 → A)
    (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : A) : A :=
  -csB k l q x₁ x₁₂ x₁₃ x₁₄ (-csB k l q x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃)
    (-csB k l q x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (-csB k l q x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄)

/-- Top value through upper face `2`, slope one. -/
def csT₂ {A : Type*} [CommRing A] (k : A) (l : Fin 7 → A) (q : Fin 7 → Fin 7 → A)
    (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : A) : A :=
  -csB k l q x₂ x₁₂ x₂₃ x₂₄ (-csB k l q x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃)
    (-csB k l q x x₁ x₂ x₄ x₁₂ x₁₄ x₂₄) (-csB k l q x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄)

/-- Top value through upper face `3`, slope one. -/
def csT₃ {A : Type*} [CommRing A] (k : A) (l : Fin 7 → A) (q : Fin 7 → Fin 7 → A)
    (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : A) : A :=
  -csB k l q x₃ x₁₃ x₂₃ x₃₄ (-csB k l q x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃)
    (-csB k l q x x₁ x₃ x₄ x₁₃ x₁₄ x₃₄) (-csB k l q x x₂ x₃ x₄ x₂₃ x₂₄ x₃₄)

/-- Ring homs commute with `csB`. -/
theorem map_csB {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : A) (l : Fin 7 → A)
    (q : Fin 7 → Fin 7 → A) (y₀ y₁ y₂ y₃ y₄ y₅ y₆ : A) :
    φ (csB k l q y₀ y₁ y₂ y₃ y₄ y₅ y₆) =
      csB (φ k) (fun i ↦ φ (l i)) (fun i j ↦ φ (q i j)) (φ y₀) (φ y₁) (φ y₂) (φ y₃) (φ y₄)
        (φ y₅) (φ y₆) := by
  simp [csB]

/-- Ring homs commute with `csT₁`. -/
theorem map_csT₁ {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : A) (l : Fin 7 → A)
    (q : Fin 7 → Fin 7 → A) (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : A) :
    φ (csT₁ k l q x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄) =
      csT₁ (φ k) (fun i ↦ φ (l i)) (fun i j ↦ φ (q i j)) (φ x) (φ x₁) (φ x₂) (φ x₃) (φ x₄)
        (φ x₁₂) (φ x₁₃) (φ x₁₄) (φ x₂₃) (φ x₂₄) (φ x₃₄) := by
  simp only [csT₁, map_neg, map_csB]

/-- Ring homs commute with `csT₂`. -/
theorem map_csT₂ {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : A) (l : Fin 7 → A)
    (q : Fin 7 → Fin 7 → A) (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : A) :
    φ (csT₂ k l q x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄) =
      csT₂ (φ k) (fun i ↦ φ (l i)) (fun i j ↦ φ (q i j)) (φ x) (φ x₁) (φ x₂) (φ x₃) (φ x₄)
        (φ x₁₂) (φ x₁₃) (φ x₁₄) (φ x₂₃) (φ x₂₄) (φ x₃₄) := by
  simp only [csT₂, map_neg, map_csB]

/-- Ring homs commute with `csT₃`. -/
theorem map_csT₃ {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : A) (l : Fin 7 → A)
    (q : Fin 7 → Fin 7 → A) (x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : A) :
    φ (csT₃ k l q x x₁ x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄) =
      csT₃ (φ k) (fun i ↦ φ (l i)) (fun i j ↦ φ (q i j)) (φ x) (φ x₁) (φ x₂) (φ x₃) (φ x₄)
        (φ x₁₂) (φ x₁₃) (φ x₁₄) (φ x₂₃) (φ x₂₄) (φ x₃₄) := by
  simp only [csT₃, map_neg, map_csB]

private theorem solve_csPoly (k : K) (l : Fin 7 → K) (q : Fin 7 → Fin 7 → K) (f : Fin 8 → K) :
    solve (evalP (X 7 + csPoly k l q)) f =
      -csB k l q (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
  simp [solve, slope, evalP, eval_csPoly, update]

/-- In the slope-one normal form, agreement at every packet gives `T₁ = T₂` and `T₁ = T₃` at
every point of `K¹¹`. -/
theorem csT_eq_of_agree {k : K} {l : Fin 7 → K} {q : Fin 7 → Fin 7 → K}
    (h : ∀ v : Initial K, v.Agree (evalP (X 7 + csPoly k l q))) (z : Fin 11 → K) :
    csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₂ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) ∧
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₃ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) := by
  obtain ⟨h12, h13, -⟩ := h ⟨z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7, z 8, z 9, z 10⟩
  simp only [Initial.top₁, Initial.top₂, Initial.top₃, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.faceUpper₃, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    solve_csPoly] at h12 h13
  simp only [face] at h12 h13
  exact ⟨by simpa [csT₁, csT₂] using h12, by simpa [csT₁, csT₃] using h13⟩

/-- **Transfer of `T₁ = T₂`**: over an infinite field, the identity on `K¹¹` is a polynomial
identity, so it holds after any ring hom `K →+* A` at any point of `A¹¹`. -/
theorem csT₁₂_map [Infinite K] {k : K} {l : Fin 7 → K} {q : Fin 7 → Fin 7 → K}
    (h : ∀ z : Fin 11 → K,
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₂ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10))
    {A : Type*} [CommRing A] (φ : K →+* A) (w : Fin 11 → A) :
    csT₁ (φ k) (fun i ↦ φ (l i)) (fun i j ↦ φ (q i j)) (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
        (w 7) (w 8) (w 9) (w 10) =
      csT₂ (φ k) (fun i ↦ φ (l i)) (fun i j ↦ φ (q i j)) (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
        (w 6) (w 7) (w 8) (w 9) (w 10) := by
  set p : MvPolynomial (Fin 11) K :=
    csT₁ (C k) (fun i ↦ C (l i)) (fun i j ↦ C (q i j)) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6)
        (X 7) (X 8) (X 9) (X 10) -
      csT₂ (C k) (fun i ↦ C (l i)) (fun i j ↦ C (q i j)) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
        (X 6) (X 7) (X 8) (X 9) (X 10) with hp_def
  have hp : p = 0 := MvPolynomial.funext fun z ↦ by
    simp only [hp_def, map_sub, map_csT₁, map_csT₂, eval_C, eval_X, map_zero]
    exact sub_eq_zero.mpr (h z)
  have := congrArg (eval₂Hom φ w) hp
  simp only [hp_def, map_sub, map_csT₁, map_csT₂, eval₂Hom_C, eval₂Hom_X', map_zero] at this
  exact sub_eq_zero.mp this

/-- **Transfer of `T₁ = T₃`** (as `csT₁₂_map`). -/
theorem csT₁₃_map [Infinite K] {k : K} {l : Fin 7 → K} {q : Fin 7 → Fin 7 → K}
    (h : ∀ z : Fin 11 → K,
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₃ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10))
    {A : Type*} [CommRing A] (φ : K →+* A) (w : Fin 11 → A) :
    csT₁ (φ k) (fun i ↦ φ (l i)) (fun i j ↦ φ (q i j)) (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
        (w 7) (w 8) (w 9) (w 10) =
      csT₃ (φ k) (fun i ↦ φ (l i)) (fun i j ↦ φ (q i j)) (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
        (w 6) (w 7) (w 8) (w 9) (w 10) := by
  set p : MvPolynomial (Fin 11) K :=
    csT₁ (C k) (fun i ↦ C (l i)) (fun i j ↦ C (q i j)) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6)
        (X 7) (X 8) (X 9) (X 10) -
      csT₃ (C k) (fun i ↦ C (l i)) (fun i j ↦ C (q i j)) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
        (X 6) (X 7) (X 8) (X 9) (X 10) with hp_def
  have hp : p = 0 := MvPolynomial.funext fun z ↦ by
    simp only [hp_def, map_sub, map_csT₁, map_csT₃, eval_C, eval_X, map_zero]
    exact sub_eq_zero.mpr (h z)
  have := congrArg (eval₂Hom φ w) hp
  simp only [hp_def, map_sub, map_csT₁, map_csT₃, eval₂Hom_C, eval₂Hom_X', map_zero] at this
  exact sub_eq_zero.mp this

/-! ## The triangular chain

Coefficients of `T₁ - T₂` and `T₁ - T₃` are read off after transferring the identities to
`MvPolynomial (Fin 11) K` with the unused coordinates set to `0`: a squarefree monomial
`∏_{i ∈ V} xᵢ` has coefficient `eval 0 (∂_V P)`; for `xᵢ xⱼ² xₖ` (total degree `4`, the maximum)
the coefficient of `t²` in `g(t) = (∂ᵢ∂ₖ P)(t eⱼ)` is `g(1) - g(0) - g'(0)`. Both are
characteristic-free. -/

/-- Reduce an extracted coefficient identity `H` (with the listed earlier zeros) and close the
goal `q i j = 0` from it. -/
local macro "cs_close " H:ident " [" zs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [csT₁, csT₂, csT₃, csB, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, sub_self, map_zero, $zs,*] at $H:ident
    simp only [map_add, map_sub, map_neg, map_mul, Derivation.leibniz, pderiv_X, pderiv_C,
      smul_eq_mul, eval_X, eval_C, Pi.zero_apply, Pi.single_apply, map_zero] at $H:ident
    norm_num at $H:ident
    first
      | exact $H
      | exact neg_eq_zero.mp $H
      | linear_combination (exp := 2) $H
      | linear_combination (exp := 2) -$H
      | linear_combination (exp := 3) $H
      | linear_combination (exp := 3) -$H
      | linear_combination (exp := 1) $H
      | linear_combination (exp := 1) -$H))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- Steps (S1)–(S7) of the blueprint list. -/
private theorem cs_chain₁ [Infinite K] {k : K} {l : Fin 7 → K} {q : Fin 7 → Fin 7 → K}
    (h12 : ∀ z : Fin 11 → K,
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₂ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10)) :
    q 4 6 = 0 ∧ q 5 6 = 0 ∧ q 0 6 = 0 ∧ q 1 6 = 0 ∧ q 3 4 = 0 ∧ q 2 5 = 0 ∧ q 2 4 = 0 := by
  -- (S1) `x₁₂ x₂₃² x₃₄`
  have s1 : q 4 6 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, 0, 0, X 5, 0, 0, X 8, 0, X 10]
    have H' := congrArg (fun P ↦ MvPolynomial.eval ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
      (pderiv 5 (pderiv 10 P)) - MvPolynomial.eval 0 (pderiv 5 (pderiv 10 P)) -
      MvPolynomial.eval 0 (pderiv 8 (pderiv 5 (pderiv 10 P)))) H
    cs_close H' [mul_zero]
  -- (S2) `x₁₄² x₂₄ x₃₄`
  have s2 : q 5 6 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, 0, 0, 0, 0, X 7, 0, X 9, X 10]
    have H' := congrArg (fun P ↦ MvPolynomial.eval ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
      (pderiv 9 (pderiv 10 P)) - MvPolynomial.eval 0 (pderiv 9 (pderiv 10 P)) -
      MvPolynomial.eval 0 (pderiv 7 (pderiv 9 (pderiv 10 P)))) H
    cs_close H' [s1]
  -- (S3) `x x₁ x₃₄`
  have s3 : q 0 6 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![X 0, X 1, 0, 0, 0, 0, 0, 0, 0, 0, X 10]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 0 (pderiv 1 (pderiv 10 P)))) H
    cs_close H' [s1, s2]
  -- (S4) `x₁ x₁₂ x₃₄`
  have s4 : q 1 6 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, X 1, 0, 0, 0, X 5, 0, 0, 0, 0, X 10]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 1 (pderiv 5 (pderiv 10 P)))) H
    cs_close H' [s1, s2, s3]
  -- (S5) `x₃ x₁₂ x₁₄`
  have s5 : q 3 4 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, X 3, 0, X 5, 0, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 3 (pderiv 5 (pderiv 7 P)))) H
    cs_close H' [s1, s2, s3, s4]
  -- (S6) `x₂ x₁₃ x₁₄`
  have s6 : q 2 5 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, X 2, 0, 0, 0, X 6, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 2 (pderiv 6 (pderiv 7 P)))) H
    cs_close H' [s1, s2, s3, s4, s5]
  -- (S7) `x₂ x₁₂ x₂₃`
  have s7 : q 2 4 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, X 2, 0, 0, X 5, 0, 0, X 8, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 2 (pderiv 5 (pderiv 8 P)))) H
    cs_close H' [s1, s2, s3, s4, s5, s6]
  exact ⟨s1, s2, s3, s4, s5, s6, s7⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- Steps (S8)–(S14) of the blueprint list. -/
private theorem cs_chain₂ [Infinite K] {k : K} {l : Fin 7 → K} {q : Fin 7 → Fin 7 → K}
    (h12 : ∀ z : Fin 11 → K,
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₂ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10))
    (s1 : q 4 6 = 0) (s2 : q 5 6 = 0) (s3 : q 0 6 = 0) (s4 : q 1 6 = 0) (s5 : q 3 4 = 0)
    (s6 : q 2 5 = 0) (s7 : q 2 4 = 0) :
    q 2 6 = 0 ∧ q 3 6 = 0 ∧ q 3 5 = 0 ∧ q 0 5 = 0 ∧ q 0 4 = 0 ∧ q 0 1 = 0 ∧ q 1 2 = 0 := by
  -- (S8) `x₃ x₁₃ x₃₄`
  have s8 : q 2 6 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, X 3, 0, 0, X 6, 0, 0, 0, X 10]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 3 (pderiv 6 (pderiv 10 P)))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7]
  -- (S9) `x₄ x₁₄ x₃₄`
  have s9 : q 3 6 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, 0, X 4, 0, 0, X 7, 0, 0, X 10]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 4 (pderiv 7 (pderiv 10 P)))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8]
  -- (S10) `x₄ x₁₄²`
  have s10 : q 3 5 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, 0, X 4, 0, 0, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
      (pderiv 4 P) - MvPolynomial.eval 0 (pderiv 4 P) -
      MvPolynomial.eval 0 (pderiv 7 (pderiv 4 P))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9]
  -- (S11) `x x₁ x₁₄`
  have s11 : q 0 5 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![X 0, X 1, 0, 0, 0, 0, 0, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 0 (pderiv 1 (pderiv 7 P)))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  -- (S12) `x x₁ x₁₂`
  have s12 : q 0 4 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![X 0, X 1, 0, 0, 0, X 5, 0, 0, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 0 (pderiv 1 (pderiv 5 P)))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  -- (S13) `x₁ x₁₂`
  have s13 : q 0 1 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, X 1, 0, 0, 0, X 5, 0, 0, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 1 (pderiv 5 P))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  -- (S14) `x₁₂ x₁₃`
  have s14 : q 1 2 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, 0, 0, X 5, X 6, 0, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 5 (pderiv 6 P))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
  exact ⟨s8, s9, s10, s11, s12, s13, s14⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- Steps (S15)–(S21) of the blueprint list. -/
private theorem cs_chain₃ [Infinite K] {k : K} {l : Fin 7 → K} {q : Fin 7 → Fin 7 → K}
    (h12 : ∀ z : Fin 11 → K,
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₂ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10))
    (h13 : ∀ z : Fin 11 → K,
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₃ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10))
    (s1 : q 4 6 = 0) (s2 : q 5 6 = 0) (s3 : q 0 6 = 0) (s4 : q 1 6 = 0) (s5 : q 3 4 = 0)
    (s6 : q 2 5 = 0) (s7 : q 2 4 = 0) (s8 : q 2 6 = 0) (s9 : q 3 6 = 0) (s10 : q 3 5 = 0)
    (s11 : q 0 5 = 0) (s12 : q 0 4 = 0) (s13 : q 0 1 = 0) (s14 : q 1 2 = 0) :
    q 1 3 = 0 ∧ q 4 5 = 0 ∧ q 2 3 = 0 ∧ q 1 5 = 0 ∧ q 0 3 = 0 ∧ q 1 4 = 0 ∧ q 0 2 = 0 := by
  -- (S15) `x₁₂ x₁₄`
  have s15 : q 1 3 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, 0, 0, X 5, 0, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 5 (pderiv 7 P))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  -- (S16) `T₁ - T₃`, `x₁₂² x₁₃ x₁₄`
  have s16 : q 4 5 = 0 := by
    have H := csT₁₃_map h13 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, 0, 0, X 5, X 6, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
      (pderiv 6 (pderiv 7 P)) - MvPolynomial.eval 0 (pderiv 6 (pderiv 7 P)) -
      MvPolynomial.eval 0 (pderiv 5 (pderiv 6 (pderiv 7 P)))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  -- (S17) `x₁₃ x₁₄`
  have s17 : q 2 3 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, 0, 0, 0, 0, 0, X 6, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 6 (pderiv 7 P))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  -- (S18) `T₁ - T₃`, `x₁ x₁₂ x₁₄`
  have s18 : q 1 5 = 0 := by
    have H := csT₁₃_map h13 (A := MvPolynomial (Fin 11) K) C
      ![0, X 1, 0, 0, 0, X 5, 0, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 1 (pderiv 5 (pderiv 7 P)))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  -- (S19) `x₁ x₁₄`
  have s19 : q 0 3 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, X 1, 0, 0, 0, 0, 0, X 7, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 1 (pderiv 7 P))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17,
      s18]
  -- (S20) `T₁ - T₃`, `x₁ x₁₂²`
  have s20 : q 1 4 = 0 := by
    have H := csT₁₃_map h13 (A := MvPolynomial (Fin 11) K) C
      ![0, X 1, 0, 0, 0, X 5, 0, 0, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
      (pderiv 1 P) - MvPolynomial.eval 0 (pderiv 1 P) -
      MvPolynomial.eval 0 (pderiv 5 (pderiv 1 P))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17,
      s18, s19]
  -- (S21) `x₁ x₁₃`
  have s21 : q 0 2 = 0 := by
    have H := csT₁₂_map h12 (A := MvPolynomial (Fin 11) K) C
      ![0, X 1, 0, 0, 0, 0, X 6, 0, 0, 0, 0]
    have H' := congrArg (fun P ↦ MvPolynomial.eval 0 (pderiv 1 (pderiv 6 P))) H
    cs_close H' [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17,
      s18, s19, s20]
  exact ⟨s15, s16, s17, s18, s19, s20, s21⟩

/-- **The triangular chain**: in the slope-one normal form, `T₁ = T₂` and `T₁ = T₃` on `K¹¹`
(infinite field) force every pair coefficient `q i j` (`i < j`) to vanish. Characteristic-free. -/
theorem cs_pair_eq_zero [Infinite K] {k : K} {l : Fin 7 → K} {q : Fin 7 → Fin 7 → K}
    (h12 : ∀ z : Fin 11 → K,
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₂ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10))
    (h13 : ∀ z : Fin 11 → K,
      csT₁ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) =
        csT₃ k l q (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10))
    (i j : Fin 7) (hij : i < j) : q i j = 0 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := cs_chain₁ h12
  obtain ⟨s8, s9, s10, s11, s12, s13, s14⟩ := cs_chain₂ h12 s1 s2 s3 s4 s5 s6 s7
  obtain ⟨s15, s16, s17, s18, s19, s20, s21⟩ :=
    cs_chain₃ h12 h13 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
  fin_cases i <;> fin_cases j <;> first | assumption | exact absurd hij (by decide)

/-! ## Project-local Mathlib supplement — polynomials of total degree `≤ 1` -/

private theorem eq_single_of_sum_le_one {σ : Type*} [DecidableEq σ] {m : σ →₀ ℕ} (hm : m ≠ 0)
    (h : (m.sum fun _ e ↦ e) ≤ 1) : ∃ i, m = Finsupp.single i 1 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
  have hi' : i ∈ m.support := Finsupp.mem_support_iff.mpr hi
  have hle : ∀ j ∈ m.support, m j ≤ m.sum fun _ e ↦ e := fun j hj ↦
    Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hj
  have hmi : m i = 1 := by have := hle i hi'; simp at hi; omega
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hmi]
  · simp only [Finsupp.single_apply, show ¬i = j from Ne.symm hji, ↓reduceIte]
    by_contra hj
    have hj' : j ∈ m.support := Finsupp.mem_support_iff.mpr hj
    have h2 : m i + m j ≤ m.sum fun _ e ↦ e := by
      have := Finset.sum_le_sum_of_subset (f := fun j ↦ m j)
        (show ({i, j} : Finset σ) ⊆ m.support by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
      rwa [Finset.sum_pair (Ne.symm hji)] at this
    omega

/-- **Affine form of a polynomial of total degree `≤ 1`**: `R = C (coeff 0 R) + ∑ᵢ C bᵢ Xᵢ` with
`bᵢ` the coefficient of the monomial `Xᵢ`. Project-local. -/
theorem eq_C_add_sum_of_totalDegree_le_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    {R : MvPolynomial σ K} (h : R.totalDegree ≤ 1) :
    R = C (R.coeff 0) + ∑ i, C (R.coeff (Finsupp.single i 1)) * X i := by
  ext m
  rw [show ∀ p q : MvPolynomial σ K, (p + q).coeff m = p.coeff m + q.coeff m from fun _ _ ↦ rfl,
    coeff_C, coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [show ¬(0 = m) from Ne.symm hm, ↓reduceIte, zero_add]
    by_cases hs : ∃ i, m = Finsupp.single i 1
    · obtain ⟨i, rfl⟩ := hs
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hc : ¬(Finsupp.single j 1 = Finsupp.single i 1) :=
          fun hc ↦ hji (Finsupp.single_left_injective one_ne_zero hc)
        simp only [hc, ↓reduceIte, mul_zero]
      · simp
    · have h0 : R.coeff m = 0 := by
        by_contra hc
        exact hs (eq_single_of_sum_le_one hm ((le_totalDegree (mem_support_iff.mpr hc)).trans h))
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hc : ¬(Finsupp.single i 1 = m) := fun e ↦ hs ⟨i, e.symm⟩
      simp only [hc, ↓reduceIte, mul_zero]

/-! ## The constant-slope branch -/

/-- In the slope-one normal form, generic agreement forces the affine form
`X₇ + k + ∑ ℓᵢ Xᵢ`. -/
private theorem cs_affine [Infinite K] {k : K} {l : Fin 7 → K} {q : Fin 7 → Fin 7 → K}
    (h : ∀ v : Initial K, v.Agree (evalP (X 7 + csPoly k l q))) :
    X 7 + csPoly k l q = X 7 + C k + ∑ i : Fin 7, C (l i) * X (Fin.castSucc i) := by
  have hq := cs_pair_eq_zero (fun z ↦ (csT_eq_of_agree h z).1) (fun z ↦ (csT_eq_of_agree h z).2)
  have z : ∀ i j : Fin 7, i < j → C (q i j) = (0 : MvPolynomial (Fin 8) K) :=
    fun i j hij ↦ by rw [hq i j hij, C_0]
  simp only [csPoly, csB, z _ _ (by decide : (0 : Fin 7) < 1), z _ _ (by decide : (0 : Fin 7) < 2),
    z _ _ (by decide : (0 : Fin 7) < 3), z _ _ (by decide : (0 : Fin 7) < 4),
    z _ _ (by decide : (0 : Fin 7) < 5), z _ _ (by decide : (0 : Fin 7) < 6),
    z _ _ (by decide : (1 : Fin 7) < 2), z _ _ (by decide : (1 : Fin 7) < 3),
    z _ _ (by decide : (1 : Fin 7) < 4), z _ _ (by decide : (1 : Fin 7) < 5),
    z _ _ (by decide : (1 : Fin 7) < 6), z _ _ (by decide : (2 : Fin 7) < 3),
    z _ _ (by decide : (2 : Fin 7) < 4), z _ _ (by decide : (2 : Fin 7) < 5),
    z _ _ (by decide : (2 : Fin 7) < 6), z _ _ (by decide : (3 : Fin 7) < 4),
    z _ _ (by decide : (3 : Fin 7) < 5), z _ _ (by decide : (3 : Fin 7) < 6),
    z _ _ (by decide : (4 : Fin 7) < 5), z _ _ (by decide : (4 : Fin 7) < 6),
    z _ _ (by decide : (5 : Fin 7) < 6), zero_mul, add_zero, Fin.sum_univ_seven]
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  rw [show (Fin.castSucc (2 : Fin 7) : Fin 8) = 2 from rfl,
    show (Fin.castSucc (3 : Fin 7) : Fin 8) = 3 from rfl,
    show (Fin.castSucc (4 : Fin 7) : Fin 8) = 4 from rfl,
    show (Fin.castSucc (5 : Fin 7) : Fin 8) = 5 from rfl,
    show (Fin.castSucc (6 : Fin 7) : Fin 8) = 6 from rfl]
  ring

private theorem totalDegree_affine_le_one (k : K) (l : Fin 7 → K) :
    (X 7 + C k + ∑ i : Fin 7, C (l i) * X (Fin.castSucc i) : MvPolynomial (Fin 8) K).totalDegree
      ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [totalDegree_X]
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

/-- **All pair coefficients vanish** (constant-slope branch): over an infinite field, a
multi-affine `R` of total degree `≤ 2` with `slopePoly R = C c`, `c ≠ 0`, that generically agrees
has total degree `≤ 1`. Proved by the 21-step triangular chain (`cs_pair_eq_zero`),
characteristic-free. Settles one slope-support branch of `U₀` in degree `≤ 2` only; not a
classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem totalDegree_le_one_of_constSlope [Infinite K] {R : MvPolynomial (Fin 8) K} {c : K}
    (hR : PolyMA R) (hdeg : R.totalDegree ≤ 2) (hs : slopePoly R = C c) (hc : c ≠ 0)
    (h : GenericAgree (evalP R)) : R.totalDegree ≤ 1 := by
  obtain ⟨hMA, -, hs', hGA, k, l, q, hE⟩ := constSlope_expansion hR hdeg hs hc
  have hag := agree_of_constSlope hMA hs' one_ne_zero (hGA.mpr h)
  rw [hE] at hag
  have h1 : (C c⁻¹ * R).totalDegree ≤ 1 := by
    rw [hE, cs_affine hag]
    exact totalDegree_affine_le_one k l
  have hR' : R = C c * (C c⁻¹ * R) := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  rw [hR']
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h1)

/-- **The pair–pair cubes** (constant slope one): over an infinite field, a multi-affine `R` of
total degree `≤ 2` with `slopePoly R = C 1` that generically agrees has vanishing coefficients
of `X₄X₆`, `X₅X₆` and `X₄X₅` (here obtained from `totalDegree_le_one_of_constSlope`; the cubes are
steps (S1), (S2), (S16) of its chain). Not a classification of `U₀`. -/
theorem constSlope_pairPair_eq_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hdeg : R.totalDegree ≤ 2) (hs : slopePoly R = C 1) (h : GenericAgree (evalP R)) :
    R.coeff (Finsupp.single 4 1 + Finsupp.single 6 1) = 0 ∧
      R.coeff (Finsupp.single 5 1 + Finsupp.single 6 1) = 0 ∧
      R.coeff (Finsupp.single 4 1 + Finsupp.single 5 1) = 0 := by
  have h1 := totalDegree_le_one_of_constSlope hR hdeg hs one_ne_zero h
  have key : ∀ i j : Fin 8, R.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := fun i j ↦ by
    by_contra hc
    have := le_totalDegree (mem_support_iff.mpr hc)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl] at this
    omega
  exact ⟨key 4 6, key 5 6, key 4 5⟩

/-- Evaluation of a polynomial of total degree `≤ 1` as an affine-linear equation. -/
theorem evalP_eq_affineLinear {R : MvPolynomial (Fin 8) K} (h : R.totalDegree ≤ 1) :
    evalP R = fun f ↦ R.coeff 0 + linear (fun i ↦ R.coeff (Finsupp.single i 1)) f := by
  funext f
  conv_lhs => rw [evalP, eq_C_add_sum_of_totalDegree_le_one h]
  simp [linear, Fin.sum_univ_eight]

/-- **The constant-slope branch in total degree `≤ 2`**: over an infinite field, for a
multi-affine `R` of total degree `≤ 2` with `slopePoly R = C c`, `c ≠ 0`, generic agreement holds
iff `R` has total degree `≤ 1` and its linear coefficients `bᵢ = coeff (Xᵢ) R` are rank one. This
settles one slope-support branch of `U₀` in degree `≤ 2` only; it does not classify `U₀`, N2 or
O2 and is not a BHCC result. -/
theorem genericAgree_iff_rankOne_of_constSlope [Infinite K] {R : MvPolynomial (Fin 8) K} {c : K}
    (hR : PolyMA R) (hdeg : R.totalDegree ≤ 2) (hs : slopePoly R = C c) (hc : c ≠ 0) :
    GenericAgree (evalP R) ↔
      R.totalDegree ≤ 1 ∧ RankOne (fun i ↦ R.coeff (Finsupp.single i 1)) := by
  have hb7 : ∀ h1 : R.totalDegree ≤ 1, R.coeff (Finsupp.single 7 1) ≠ 0 := fun h1 ↦ by
    have e := slope_affineLinear (R.coeff 0) (fun i ↦ R.coeff (Finsupp.single i 1)) 0
    rw [← evalP_eq_affineLinear h1, ← eval_slopePoly, hs, eval_C] at e
    rw [← e]; exact hc
  constructor
  · intro h
    have h1 := totalDegree_le_one_of_constSlope hR hdeg hs hc h
    rw [evalP_eq_affineLinear h1, genericAgree_affineLinear_iff] at h
    exact ⟨h1, h.2⟩
  · rintro ⟨h1, hr⟩
    rw [evalP_eq_affineLinear h1, genericAgree_affineLinear_iff]
    exact ⟨hb7 h1, hr⟩

end

end IntegrableSystems.CubeType
