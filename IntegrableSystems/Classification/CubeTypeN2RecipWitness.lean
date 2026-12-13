module

public import IntegrableSystems.Classification.CubeTypeN2HomCubic
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport

/-!
# The full reciprocal: a pole-avoiding witness and transport of GA

Blueprint chapter `Classification_CubeTypeN2RecipWitness`.

* `evalP_faceRecip_univ`: the full reciprocal `P* = faceRecip univ P` evaluates to the residual
  of the complementary coefficient family `invC (recover P)`.
* `lowerB_evalP_ne_zero`, `upperB_evalP_ne_zero`: for `P` multi-affine, irreducible, with
  `vars P = univ` (`K` infinite), the four lower and the four upper constant terms of
  `evalP P` are nonzero polynomials (private Facts 1–2: `P|_{X₇=0} ≠ 0`, `Δ_k ≠ 0`,
  `∂_k P ≠ 0`; private backward solving in the backward coordinates of each upper face).
* `exists_nonzero_regular_of_genericAgree`: under GA such a `P` has an eight-slope regular
  datum with all nineteen `poleValues` nonzero (the pole-avoiding witness for `x ↦ 1/x`).
* `genericAgree_faceRecip_univ`: GA of `evalP P` passes to `evalP (faceRecip univ P)`.

Scope: one direction only (GA of `P` ⇒ GA of `P*`), under the explicit hypotheses
irreducible and full support (`P = X₇` shows some hypothesis is needed). Not claimed: the
converse, irreducibility of `P*`, any classification, anything modulo the declared relation,
N2/O2-completeness, or any statement about BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the full reciprocal and its witness -/

/-- **The full reciprocal as coefficient inversion**:
`evalP (faceRecip univ P) = residual (invC (recover P))`. Project-local. -/
theorem evalP_faceRecip_univ (P : MvPolynomial (Fin 8) K) :
    evalP (faceRecip Finset.univ P) = Multiaffine.residual (invC (Multiaffine.recover P)) := by
  have hc : Multiaffine.recover (faceRecip Finset.univ P) = invC (Multiaffine.recover P) := by
    funext T
    simp only [recover_faceRecip, Finset.subset_univ, ite_true, invC,
      Finset.compl_eq_univ_sdiff]
  funext f
  rw [evalP, ← Multiaffine.polynomial_recover _ (polyMA_faceRecip Finset.univ P),
    Multiaffine.eval_polynomial, hc]

/-- A unit polynomial has degree `0` in every variable. -/
private theorem nrw_degreeOf_isUnit {p : MvPolynomial (Fin 8) K} (hp : IsUnit p) (n : Fin 8) :
    p.degreeOf n = 0 := by
  obtain ⟨q, hq⟩ := hp.exists_right_inv
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have := congrArg (degreeOf n) hq
  rw [degreeOf_mul_eq hp0 hq0, ← C_1, degreeOf_C] at this
  omega

/-- **Fact 1**: for `P` multi-affine, irreducible, of full support, `P|_{X₇=0} ≠ 0`. -/
private theorem nrw_constPoly_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hirr : Irreducible P) (hv : P.vars = Finset.univ) : constPoly P ≠ 0 := by
  intro h0
  have e := eq_X_seven_mul_slopePoly_add hP
  rw [h0, add_zero] at e
  have h0v : (0 : Fin 8) ∈ P.vars := by rw [hv]; exact Finset.mem_univ _
  have h7v : (7 : Fin 8) ∈ P.vars := by rw [hv]; exact Finset.mem_univ _
  rw [mem_vars_iff_degreeOf_ne_zero] at h0v h7v
  rcases hirr.isUnit_or_isUnit e with hu | hu
  · have := nrw_degreeOf_isUnit hu 7
    rw [degreeOf_X] at this
    simp at this
  · have hS : slopePoly P ≠ 0 := hu.ne_zero
    apply h0v
    rw [e, degreeOf_mul_eq (X_ne_zero 7) hS, nrw_degreeOf_isUnit hu 0, degreeOf_X]
    simp

/-- The lower-face slot maps `Fin 8 → Fin 11` (slot `7` sent to the unused coordinate
`4 - ℓ`). -/
private def nrw_L : Fin 4 → Fin 8 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8, 4], ![0, 1, 2, 4, 5, 7, 9, 3], ![0, 1, 3, 4, 6, 7, 10, 2],
    ![0, 2, 3, 4, 8, 9, 10, 1]]

private theorem nrw_L_injective (ℓ : Fin 4) : Injective (nrw_L ℓ) := by
  fin_cases ℓ <;> decide

private theorem nrw_lowerFace_L (z : Fin 11 → K) (ℓ : Fin 4) :
    update ((initialOfCoords z).lowerFace ℓ) 7 0 = update (z ∘ nrw_L ℓ) 7 0 := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, nrw_L]

omit [Field K] in
/-- A point `w` of `Fin 11` with prescribed values at an injective image of `Fin 8`. -/
private theorem nrw_exists_comp {c : Fin 8 → Fin 11} (hc : Injective c) (y : Fin 8 → K) :
    ∃ w : Fin 11 → K, w ∘ c = y :=
  ⟨y ∘ invFun c, by rw [comp_assoc, invFun_comp hc, comp_id]⟩

/-- **The lower constant terms do not vanish** for an irreducible multi-affine `P` of full
support over an infinite field. Project-local. -/
theorem lowerB_evalP_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hirr : Irreducible P) (hv : P.vars = Finset.univ) (ℓ : Fin 4) :
    lowerB (evalP P) ℓ ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr (nrw_constPoly_ne_zero hP hirr hv)
  obtain ⟨w, hw⟩ := nrw_exists_comp (nrw_L_injective ℓ) y
  refine exists_eval_ne_zero_iff.mp ⟨w, ?_⟩
  rw [eval_lowerB (multiAffine_evalP hP), nrw_lowerFace_L, hw, ← eval_constPoly]
  exact hy

/-! ### Fact 2 and backward solving -/

private theorem nrw_split_nm {P : MvPolynomial (Fin 8) K} {k w : Fin 8} (hw : w = k ∨ w = 7) :
    w ∉ (splitA₀ P k).vars ∧ w ∉ (splitA₁ P k).vars ∧ w ∉ (splitB₀ P k).vars ∧
      w ∉ (splitB₁ P k).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := P) (t := k)
  have key : ∀ p : MvPolynomial (Fin 8) K, p.vars ⊆ (P.vars.erase k).erase 7 → w ∉ p.vars :=
    fun p h hm ↦ by
      have := h hm
      rcases hw with rfl | rfl <;> simp at this
  exact ⟨key _ h1, key _ h2, key _ h3, key _ h4⟩

/-- **Fact 2 (determinant)**: `Δ_k ≠ 0` for `k ≠ 7`. -/
private theorem nrw_det_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hirr : Irreducible P) (hv : P.vars = Finset.univ) {k : Fin 8} (hk : k ≠ 7) :
    splitA₀ P k * splitB₁ P k - splitA₁ P k * splitB₀ P k ≠ 0 := by
  have h7 : P.degreeOf 7 = 1 := by
    have h1 := hP 7
    have h0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hv]; exact Finset.mem_univ (7 : Fin 8))
    omega
  exact splitDet_ne_zero hirr hP h7 hk (by rw [hv]; exact Finset.mem_univ k)

/-- **Fact 2 (partial derivative)**: `β + δ X₇ = ∂_k P ≠ 0` for `k ≠ 7`. -/
private theorem nrw_deriv_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hv : P.vars = Finset.univ) {k : Fin 8} (hk : k ≠ 7) :
    splitB₁ P k + splitA₁ P k * X 7 ≠ 0 := by
  intro h0
  obtain ⟨a0, a1, b0, b1⟩ := nrw_split_nm (P := P) (k := k) (w := 7) (Or.inr rfl)
  obtain ⟨e0, e1⟩ := eq_zero_of_add_X_mul_eq_zero b1 a1 (by rw [← h0]; ring)
  have hkv : k ∈ P.vars := by rw [hv]; exact Finset.mem_univ k
  rw [eq_split hP hk, e0, e1] at hkv
  simp only [zero_mul, add_zero] at hkv
  obtain ⟨A0, -, B0, -⟩ := nrw_split_nm (P := P) (k := k) (w := k) (Or.inl rfl)
  rcases Finset.mem_union.mp (vars_add_subset _ _ hkv) with h | h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
    · exact A0 h'
    · rw [vars_X] at h'; exact hk (Finset.mem_singleton.mp h')
  · exact B0 h

/-- Evaluation of a multi-affine `P` along the split in slots `k, 7`. -/
private theorem nrw_eval_split {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {k : Fin 8}
    (hk : k ≠ 7) (f : Fin 8 → K) (u s : K) :
    evalP P (update (update f k u) 7 s) =
      (eval f (splitA₀ P k) + eval f (splitA₁ P k) * u) * s +
        (eval f (splitB₀ P k) + eval f (splitB₁ P k) * u) := by
  obtain ⟨a0, a1, b0, b1⟩ := nrw_split_nm (P := P) (k := k) (w := 7) (Or.inr rfl)
  obtain ⟨a0', a1', b0', b1'⟩ := nrw_split_nm (P := P) (k := k) (w := k) (Or.inl rfl)
  have ev : ∀ p : MvPolynomial (Fin 8) K, k ∉ p.vars → (7 : Fin 8) ∉ p.vars →
      eval (update (update f k u) 7 s) p = eval f p := fun p hk' h7 ↦ by
    rw [eval_update_of_notMem_vars h7, eval_update_of_notMem_vars hk']
  rw [evalP]
  conv_lhs => rw [eq_split hP hk]
  simp only [map_add, map_mul, eval_X, ev _ a0' a0, ev _ a1' a1, ev _ b0' b0, ev _ b1' b1,
    update_self, update_of_ne hk]

/-- **Backward solving**: with `Δ_k(f) ≠ 0` and `(β + δ t)(f) ≠ 0`, some value `u` in slot `k`
makes the slope nonzero and the solved value `t`. -/
private theorem nrw_backward {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {k : Fin 8}
    (hk : k ≠ 7) (f : Fin 8 → K) (t : K)
    (hΔ : eval f (splitA₀ P k * splitB₁ P k - splitA₁ P k * splitB₀ P k) ≠ 0)
    (hβ : eval f (splitB₁ P k) + eval f (splitA₁ P k) * t ≠ 0) :
    ∃ u, slope (evalP P) (update f k u) ≠ 0 ∧ solve (evalP P) (update f k u) = t := by
  have e := nrw_eval_split hP hk f
  set a0 := eval f (splitA₀ P k)
  set a1 := eval f (splitA₁ P k)
  set b0 := eval f (splitB₀ P k)
  set b1 := eval f (splitB₁ P k)
  have hΔ' : a0 * b1 - a1 * b0 ≠ 0 := by simpa [a0, a1, b0, b1] using hΔ
  refine ⟨-(b0 + a0 * t) / (b1 + a1 * t), ?_⟩
  have hs : slope (evalP P) (update f k (-(b0 + a0 * t) / (b1 + a1 * t))) =
      (a0 * b1 - a1 * b0) / (b1 + a1 * t) := by
    rw [slope, e, e]
    field_simp
    ring
  have hc : evalP P (update (update f k (-(b0 + a0 * t) / (b1 + a1 * t))) 7 0) =
      -((a0 * b1 - a1 * b0) * t) / (b1 + a1 * t) := by
    rw [e]
    field_simp
    ring
  refine ⟨by rw [hs]; exact div_ne_zero hΔ' hβ, ?_⟩
  rw [solve, hc, hs]
  field_simp

/-- Evaluation of `β + δ X₇` at a point with slots `k, 7` swapped. -/
private theorem nrw_eval_deriv_swap {P : MvPolynomial (Fin 8) K} {k : Fin 8} (hk : k ≠ 7)
    (g : Fin 8 → K) :
    eval (g ∘ Equiv.swap k 7) (splitB₁ P k + splitA₁ P k * X 7) =
      eval g (splitB₁ P k) + eval g (splitA₁ P k) * g k := by
  obtain ⟨-, a1, -, b1⟩ := nrw_split_nm (P := P) (k := k) (w := 7) (Or.inr rfl)
  obtain ⟨-, a1', -, b1'⟩ := nrw_split_nm (P := P) (k := k) (w := k) (Or.inl rfl)
  rw [Equiv.comp_swap_eq_update, map_add, map_mul, eval_X, eval_update_of_notMem_vars b1',
    eval_update_of_notMem_vars b1, eval_update_of_notMem_vars a1',
    eval_update_of_notMem_vars a1, update_of_ne hk.symm, update_self]

private theorem nrw_rename_ne_zero {c : Fin 8 → Fin 11} (hc : Injective c)
    {p : MvPolynomial (Fin 8) K} (hp : p ≠ 0) : rename c p ≠ 0 := by
  intro h
  apply hp
  apply rename_injective c hc
  rw [h, map_zero]

/-! ### Backward coordinates of the upper faces -/

/-- Backward coordinate `b(i, k)` for the `k`-th entering lower face of upper face `i`. -/
private def nrw_b : Fin 4 → Fin 3 → Fin 11 :=
  ![![8, 9, 10], ![6, 7, 10], ![5, 7, 9], ![5, 6, 8]]

/-- The slot of `b(i, k)` in lower face `upperLow i k`. -/
private def nrw_s : Fin 4 → Fin 3 → Fin 8 :=
  ![![6, 6, 6], ![5, 5, 6], ![4, 5, 5], ![4, 4, 4]]

/-- Upper face `i` read off coordinates: four raw entries, the three backward coordinates
(as targets), slot `7` sent to `0`. -/
private def nrw_U : Fin 4 → Fin 8 → Fin 11 :=
  ![![1, 5, 6, 7, 8, 9, 10, 0], ![2, 5, 8, 9, 6, 7, 10, 0], ![3, 6, 8, 10, 5, 7, 9, 0],
    ![4, 7, 9, 10, 5, 6, 8, 0]]

/-- Replace the three backward coordinates of upper face `i` by `u`. -/
private def nrw_upd (i : Fin 4) (w : Fin 11 → K) (u : Fin 3 → K) : Fin 11 → K :=
  update (update (update w (nrw_b i 0) (u 0)) (nrw_b i 1) (u 1)) (nrw_b i 2) (u 2)

private theorem nrw_s_ne (i : Fin 4) (k : Fin 3) : nrw_s i k ≠ 7 := by
  fin_cases i <;> fin_cases k <;> decide

private theorem nrw_U_injective (i : Fin 4) : Injective (nrw_U i) := by
  fin_cases i <;> decide

omit [Field K] in
private theorem nrw_upd_L (i : Fin 4) (k : Fin 3) (w : Fin 11 → K) (u : Fin 3 → K) :
    nrw_upd i w u ∘ nrw_L (upperLow i k) = update (w ∘ nrw_L (upperLow i k)) (nrw_s i k) (u k) := by
  fin_cases i <;> fin_cases k <;> funext j <;> fin_cases j <;>
    simp [nrw_upd, nrw_L, nrw_b, nrw_s, upperLow, update]

private theorem nrw_upperFace (Q : (Fin 8 → K) → K) (i : Fin 4) (w : Fin 11 → K)
    (u : Fin 3 → K)
    (h : ∀ k, solve Q ((initialOfCoords (nrw_upd i w u)).lowerFace (upperLow i k)) =
      w (nrw_b i k)) :
    update ((initialOfCoords (nrw_upd i w u)).upperFace Q i) 7 0 = update (w ∘ nrw_U i) 7 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp_all [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
      Initial.lowerFace, upperLow, face, initialOfCoords, nrw_upd, nrw_U, nrw_b, update]

/-- **The upper constant terms do not vanish** for an irreducible multi-affine `P` of full
support over an infinite field. Project-local. -/
theorem upperB_evalP_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hirr : Irreducible P) (hv : P.vars = Finset.univ) (i : Fin 4) :
    upperB (evalP P) i ≠ 0 := by
  have hQ := multiAffine_evalP hP
  set L : Fin 3 → Fin 8 → Fin 11 := fun k ↦ nrw_L (upperLow i k) with hL
  set s : Fin 3 → Fin 8 := nrw_s i with hs
  have hΦ : rename (nrw_U i) (constPoly P) *
      ((∏ k, rename (L k) (splitA₀ P (s k) * splitB₁ P (s k) - splitA₁ P (s k) * splitB₀ P (s k))) *
        ∏ k, rename (L k ∘ Equiv.swap (s k) 7) (splitB₁ P (s k) + splitA₁ P (s k) * X 7)) ≠ 0 := by
    refine mul_ne_zero (nrw_rename_ne_zero (nrw_U_injective i)
      (nrw_constPoly_ne_zero hP hirr hv)) (mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ nrw_rename_ne_zero (nrw_L_injective _)
        (nrw_det_ne_zero hP hirr hv (nrw_s_ne i k))
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ nrw_rename_ne_zero
        ((nrw_L_injective _).comp (Equiv.injective _)) (nrw_deriv_ne_zero hP hv (nrw_s_ne i k))
  obtain ⟨w, hw⟩ := exists_eval_ne_zero_iff.mpr hΦ
  simp only [map_mul, map_prod, eval_rename, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at hw
  obtain ⟨hU, hΔ, hβ⟩ := hw
  have hb : ∀ k, ∃ u, slope (evalP P) (update (w ∘ L k) (s k) u) ≠ 0 ∧
      solve (evalP P) (update (w ∘ L k) (s k) u) = w (nrw_b i k) := fun k ↦ by
    refine nrw_backward hP (nrw_s_ne i k) _ _ (hΔ k) ?_
    have e := hβ k
    rw [← comp_assoc, nrw_eval_deriv_swap (nrw_s_ne i k)] at e
    have hLs : (w ∘ L k) (s k) = w (nrw_b i k) := by
      simp only [hL, hs, comp_apply]
      congr 1
      fin_cases i <;> fin_cases k <;> decide
    rwa [hLs] at e
  choose u hu using hb
  have hlow : ∀ k, slope (evalP P) ((initialOfCoords (nrw_upd i w u)).lowerFace (upperLow i k)) =
        slope (evalP P) (update (w ∘ L k) (s k) (u k)) ∧
      solve (evalP P) ((initialOfCoords (nrw_upd i w u)).lowerFace (upperLow i k)) =
        solve (evalP P) (update (w ∘ L k) (s k) (u k)) := fun k ↦ by
    rw [← slope_update_seven_zero, nrw_lowerFace_L, slope_update_seven_zero,
      ← solve_update_seven_zero, nrw_lowerFace_L (nrw_upd i w u), solve_update_seven_zero,
      nrw_upd_L]
    exact ⟨rfl, rfl⟩
  have hreg : ∀ k, slope (evalP P)
      ((initialOfCoords (nrw_upd i w u)).lowerFace (upperLow i k)) ≠ 0 := fun k ↦ by
    rw [(hlow k).1]; exact (hu k).1
  refine exists_eval_ne_zero_iff.mp ⟨nrw_upd i w u, ?_⟩
  rw [eval_upperB hQ _ i hreg, nrw_upperFace _ i w u fun k ↦ by rw [(hlow k).2]; exact (hu k).2]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hreg k) ?_
  rw [← eval_constPoly]
  exact hU

/-! ### The witness and the transport -/

/-- **GA of an irreducible full-support form gives a nonzero regular datum**: some datum is
eight-slope regular for `evalP P` with all nineteen `poleValues` nonzero. Project-local. -/
theorem exists_nonzero_regular_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hirr : Irreducible P) (hv : P.vars = Finset.univ)
    (h : GenericAgree (evalP P)) :
    ∃ v : Initial K, v.EightSlopeRegular (evalP P) ∧ ∀ x ∈ v.poleValues (evalP P), x ≠ 0 := by
  have hQ := multiAffine_evalP hP
  obtain ⟨g, hg, hgz⟩ := h
  have hΦ : g * ((∏ ℓ, lowerB (evalP P) ℓ) * ((∏ i, upperB (evalP P) i) *
      ∏ j : Fin 11, (X j : MvPolynomial (Fin 11) K))) ≠ 0 :=
    mul_ne_zero hg (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ lowerB_evalP_ne_zero hP hirr hv ℓ)
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ upperB_evalP_ne_zero hP hirr hv i)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero j)))
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hΦ
  simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at hz
  obtain ⟨hgz', hB, hB', hX⟩ := hz
  have hreg := (hgz z hgz').1
  have hr := (eightSlopeRegular_iff _).mp hreg
  have hlow : ∀ ℓ, solve (evalP P) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [solve, ← eval_lowerB hQ]
    exact div_ne_zero (neg_ne_zero.mpr (hB ℓ)) (hr.1 ℓ)
  have hup : ∀ i, solve (evalP P) ((initialOfCoords z).upperFace (evalP P) i) ≠ 0 := fun i ↦ by
    have e := hB' i
    rw [eval_upperB hQ z i fun k ↦ hr.1 _] at e
    rw [solve]
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul e)) (hr.2 i)
  refine ⟨initialOfCoords z, hreg, ?_⟩
  simp only [Initial.poleValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6, hX 7, hX 8, hX 9, hX 10,
    hlow 0, hlow 1, hlow 2, hlow 3, hup 0, hup 1, hup 2, hup 3⟩

/-- **GA passes to the full reciprocal**: for `P` multi-affine, irreducible, with
`vars P = univ` over an infinite field, `GenericAgree (evalP P)` implies
`GenericAgree (evalP (faceRecip univ P))`. One direction only. Project-local. -/
theorem genericAgree_faceRecip_univ [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hirr : Irreducible P) (hv : P.vars = Finset.univ) (h : GenericAgree (evalP P)) :
    GenericAgree (evalP (faceRecip Finset.univ P)) := by
  have e : evalP P = Multiaffine.residual (Multiaffine.recover P) := by
    funext f
    rw [evalP, ← Multiaffine.eval_polynomial, Multiaffine.polynomial_recover P hP]
  have hw := exists_nonzero_regular_of_genericAgree hP hirr hv h
  rw [e] at h hw
  rw [evalP_faceRecip_univ]
  exact genericAgree_residual_invC h hw

end IntegrableSystems.CubeType
