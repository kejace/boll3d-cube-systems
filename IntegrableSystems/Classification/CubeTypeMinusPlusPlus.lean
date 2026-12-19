module

public import IntegrableSystems.Classification.CubeTypeSymmetry
public import IntegrableSystems.Classification.CubeTypeCertificates
public import IntegrableSystems.Classification.PlusClass
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The sign class `(−++)`: constant data, the Möbius normal forms, first exclusions

Tsarev–Wolf's Theorem 2 for the 13-dimensional sign class `(−++)`
(`Signed ![true, false, false]`), sufficiency side and first exclusions:

* (A) constant data: `mpp_const_zero` (a `(−++)`-signed residual vanishes on constant
  vectors when `2 ≠ 0`), the diagonal slope polynomial `mppSPoly` with `mpp_slope_const`,
  `mpp_const_regular_agree`, and the reduction `mpp_regPoly_ne_zero` /
  `mpp_genericAgree_iff` (generic agreement iff the three cross polynomials vanish, when
  `mppSPoly c ≠ 0`, over an infinite field with `2 ≠ 0`).
* (B) `tetraPower_one_const_witness`, `exists_mob_nonvanishing`,
  `tetraPower_one_genericAgree` (Möbius images of (11)₊, `a ≠ 0`, `u w' − u' w ≠ 0`, explicit
  witness polynomial, nonempty domain), `tw12_genericAgree` ((12)_σ, `σ² = 1`).
* (C) `linPower` (Möbius images of (12)₊), `linPower_multiAffine`, `linPower_solveConj`,
  `linPower_agree`, `linPower_genericAgree`.
* (D) `mppEquation α τ` (bipartite part `α ∈ K¹⁰`, diagonal part `τ ∈ K³`), its coefficient
  vector `mppCoeff` (`residual_mppCoeff`, `mppCoeff_signed`), the kernel-checked values at
  the orbit representatives `mppCoeff_rep`, and the decomposition
  `signed_mpp_iff_coordinates` / `signed_mpp_residual_eq` (`2 ≠ 0`).
* (E) `mppQ2` (`= mppEquation` with `α₀₂ = 1`) and `not_genericAgree_mppQ2`: no nonzero
  multiple agrees generically (infinite field, `2 ≠ 0`, `3 ≠ 0`), via the explicit datum
  `mppQ2Coords`.

Scope: sufficiency results for explicit members and a reduction lemma. The necessity half
of Tsarev–Wolf Theorem 2 for `(−++)` is open. Everything concerns 4D agreement of a 3D cube
equation; nothing here is a statement about BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

-- Elaborate these large polynomial certificates sequentially to bound peak memory.
set_option Elab.async false

open Function MvPolynomial Multiaffine IntegrableSystems.CubeType.Symmetry

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — multi-affinity of residuals and constant data -/

/-- Every coefficient vector gives a multi-affine cube equation. Project-local: the bridge
between `Multiaffine.residual` and the cube-type `MultiAffine` predicate. -/
theorem residual_multiAffine (c : Coefficients (Fin 8) K) : MultiAffine (residual c) := by
  intro f i y
  have key : ∀ (S : Finset (Fin 8)) (y : K), Multiaffine.monomial S (update f i y) =
      if i ∈ S then y * ∏ j ∈ S \ {i}, f j else ∏ j ∈ S, f j := by
    intro S y
    split_ifs with h
    · exact Finset.prod_update_of_mem h _ _
    · exact Finset.prod_update_of_notMem h _ _
  simp only [residual, key]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> ring

/-- On a constant face with nonzero slope, a cube equation vanishing on the constant
vector solves to the constant. -/
private theorem solve_const {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {x : K}
    (h0 : Q (fun _ ↦ x) = 0) (hs : slope Q (face x x x x x x x) ≠ 0) :
    solve Q (face x x x x x x x) = x := by
  have e : update (face x x x x x x x) 7 x = fun _ ↦ x := by
    ext j; fin_cases j <;> rfl
  rw [← e] at h0
  exact ((solve_spec hQ _ hs x).mp h0).symm

/-- If a constant face solves to its constant, every face of the constant datum is that
constant face. -/
private theorem const_facesSat {Q : (Fin 8 → K) → K} {R : (Fin 8 → K) → Prop} {x : K}
    (hs : solve Q (face x x x x x x x) = x) (hR : R (face x x x x x x x)) :
    (initialOfCoords fun _ : Fin 11 ↦ x).FacesSat Q R := by
  simp only [Initial.FacesSat, initialOfCoords, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
    Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.x₂₃₄, hs]
  exact ⟨hR, hR, hR, hR, hR, hR, hR, hR⟩

/-- If a constant face solves to its constant, the constant datum agrees. -/
private theorem const_agree {Q : (Fin 8 → K) → K} {x : K}
    (hs : solve Q (face x x x x x x x) = x) :
    (initialOfCoords fun _ : Fin 11 ↦ x).Agree Q := by
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    initialOfCoords, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
    Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.x₂₃₄, hs, and_self]

/-! ## (A) Constant data in the class `(−++)` -/

/-- **Constant vectors are zeros** of a `(−++)`-signed residual (`2 ≠ 0`): the constant
vector is fixed by `g₀`, whose sign is `−`. -/
theorem mpp_const_zero (h2 : (2 : K) ≠ 0) {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) (x : K) : residual c (fun _ ↦ x) = 0 := by
  have h := residual_comp_gen c 0 (fun _ ↦ x)
  have e : (fun S : Finset (Fin 8) ↦ c (S.map (gen 0).toEmbedding)) = fun S ↦ -1 * c S := by
    funext S; rw [hc 0 S]; simp [signVal]
  rw [e, residual_mul_left] at h
  have hc' : ((fun _ : Fin 8 ↦ x) ∘ gen 0) = fun _ ↦ x := rfl
  rw [hc'] at h
  have h' : (2 : K) * residual c (fun _ ↦ x) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left h2

/-- The diagonal slope polynomial `s_c(X) = ∑_{S ∋ 7} c_S X^{|S|-1}`. -/
noncomputable def mppSPoly (c : Coefficients (Fin 8) K) : Polynomial K :=
  ∑ S : Finset (Fin 8),
    if (7 : Fin 8) ∈ S then Polynomial.C (c S) * Polynomial.X ^ (S.card - 1) else 0

/-- The slope of a residual on a constant face is the diagonal slope polynomial there. -/
theorem mpp_slope_const (c : Coefficients (Fin 8) K) (x : K) :
    slope (residual c) (face x x x x x x x) = (mppSPoly c).eval x := by
  simp only [slope, residual, mppSPoly, Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases h : (7 : Fin 8) ∈ S
  · rw [Multiaffine.monomial, Multiaffine.monomial, Finset.prod_update_of_mem h,
      Finset.prod_update_of_mem h]
    simp only [h, ↓reduceIte]
    have hp : ∏ j ∈ S \ {7}, face x x x x x x x j = x ^ (S.card - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ x), Finset.prod_const,
        Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h]
      intro j hj
      have hj7 : j ≠ 7 := by simpa using (Finset.mem_sdiff.mp hj).2
      fin_cases j <;> simp_all [face]
    rw [hp]
    simp
  · rw [Multiaffine.monomial, Multiaffine.monomial, Finset.prod_update_of_notMem h,
      Finset.prod_update_of_notMem h]
    simp only [h, ↓reduceIte]
    simp

/-- **Constant data are regular and agree** for a `(−++)`-signed residual at a non-root
of `mppSPoly c` (`2 ≠ 0`); every face solves to the constant. -/
theorem mpp_const_regular_agree (h2 : (2 : K) ≠ 0) {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) {x : K} (hs : (mppSPoly c).eval x ≠ 0) :
    (initialOfCoords fun _ : Fin 11 ↦ x).EightSlopeRegular (residual c) ∧
      (initialOfCoords fun _ : Fin 11 ↦ x).Agree (residual c) ∧
      solve (residual c) (face x x x x x x x) = x := by
  have hsl : slope (residual c) (face x x x x x x x) ≠ 0 := by
    rwa [mpp_slope_const]
  have hsol := solve_const (residual_multiAffine c) (mpp_const_zero h2 hc x) hsl
  exact ⟨const_facesSat hsol hsl, const_agree hsol, hsol⟩

/-- A nonzero polynomial over an infinite field has a non-root. -/
private theorem exists_eval_ne_zero_of_ne_zero [Infinite K] {p : Polynomial K} (hp : p ≠ 0) :
    ∃ x, p.eval x ≠ 0 := by
  by_contra! H
  exact hp (Polynomial.funext fun r ↦ by simp [H r])

/-- **The regularity polynomial is nonzero** for a `(−++)`-signed residual with
`mppSPoly c ≠ 0` (infinite field, `2 ≠ 0`). -/
theorem mpp_regPoly_ne_zero [Infinite K] (h2 : (2 : K) ≠ 0) {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) (hs : mppSPoly c ≠ 0) :
    regPoly (residual c) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hs
  intro h
  have := (eval_regPoly_ne_zero_iff (residual_multiAffine c) (fun _ ↦ x)).mpr
    (mpp_const_regular_agree h2 hc hx).1
  rw [h, map_zero] at this
  exact this rfl

/-- **Reduction to cross vanishing** in the class `(−++)`: with `mppSPoly c ≠ 0` (infinite
field, `2 ≠ 0`), generic agreement is equivalent to `C₁₂ = C₁₃ = C₁₄ = 0`. -/
theorem mpp_genericAgree_iff [Infinite K] (h2 : (2 : K) ≠ 0) {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) (hs : mppSPoly c ≠ 0) :
    GenericAgree (residual c) ↔ crossPoly (residual c) 0 1 = 0 ∧
      crossPoly (residual c) 0 2 = 0 ∧ crossPoly (residual c) 0 3 = 0 := by
  rw [genericAgree_iff (residual_multiAffine c)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mpp_regPoly_ne_zero h2 hc hs, h⟩⟩

/-! ## Project-local Mathlib supplement — face conditions from entry conditions -/

/-- A face predicate built from a condition on the seven entries and a nonzero slope holds
on all eight faces once the eleven values and the four lower solves satisfy the condition
and the datum is eight-slope regular. -/
private theorem facesSat_of_entries {Q : (Fin 8 → K) → K} {R : (Fin 8 → K) → Prop}
    {P : K → Prop} (hRP : ∀ F, (∀ j : Fin 7, P (F j.castSucc)) → slope Q F ≠ 0 → R F)
    {v : Initial K} (h0 : P v.x) (h1 : P v.x₁) (h2 : P v.x₂) (h3 : P v.x₃) (h4 : P v.x₄)
    (h12 : P v.x₁₂) (h13 : P v.x₁₃) (h14 : P v.x₁₄) (h23 : P v.x₂₃) (h24 : P v.x₂₄)
    (h34 : P v.x₃₄) (h123 : P (v.x₁₂₃ Q)) (h124 : P (v.x₁₂₄ Q)) (h134 : P (v.x₁₃₄ Q))
    (h234 : P (v.x₂₃₄ Q)) (hreg : v.EightSlopeRegular Q) : v.FacesSat Q R := by
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hreg
  refine ⟨hRP _ (fun j ↦ ?_) l1, hRP _ (fun j ↦ ?_) l2, hRP _ (fun j ↦ ?_) l3,
    hRP _ (fun j ↦ ?_) l4, hRP _ (fun j ↦ ?_) u1, hRP _ (fun j ↦ ?_) u2,
    hRP _ (fun j ↦ ?_) u3, hRP _ (fun j ↦ ?_) u4⟩ <;>
    fin_cases j <;>
    simpa [face, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄]

/-- The lower solves in certificate form: `x_ℓ = -B_ℓ / A_ℓ`. -/
private theorem solve_lowerFace_eq {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (z : Fin 11 → K) (ℓ : Fin 4) :
    solve Q ((initialOfCoords z).lowerFace ℓ) = -eval z (lowerB Q ℓ) / eval z (lowerA Q ℓ) := by
  rw [solve, eval_lowerB hQ, eval_lowerA hQ]

private theorem const_lowerFace (x : K) (ℓ : Fin 4) :
    (initialOfCoords fun _ : Fin 11 ↦ x).lowerFace ℓ = face x x x x x x x := by
  fin_cases ℓ <;> rfl

/-- At constant data solving to the constant, `B_ℓ = -x A_ℓ`. -/
private theorem const_lowerB {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {x : K}
    (hsol : solve Q (face x x x x x x x) = x) (hsl : slope Q (face x x x x x x x) ≠ 0)
    (ℓ : Fin 4) :
    eval (fun _ ↦ x) (lowerB Q ℓ) = -x * eval (fun _ ↦ x) (lowerA Q ℓ) := by
  rw [eval_lowerB hQ, eval_lowerA hQ, const_lowerFace]
  rw [solve, div_eq_iff hsl] at hsol
  linear_combination -hsol

/-- The Möbius numerator of a lower solve, in certificate form. -/
private theorem mob_lower {A B u u' : K} (hA : A ≠ 0) :
    u * (-B / A) + u' = (u' * A - u * B) / A := by
  field_simp
  ring

/-! ## (B) Generic agreement of the Möbius images of (11)₊ and of (12)_σ -/

/-- **Constant witness for the tetrahedral Möbius model** `tetraPower a 1 u u' w w'`: at a
constant datum `x` with `u x + u' ≠ 0`, `w x + w' ≠ 0` (and `a ≠ 0`, `u w' − u' w ≠ 0`), all
eight faces satisfy `tetraPowerReg`, the datum is eight-slope regular and agrees, every
face solves to `x`, and the face slope is `a U³ W³ (u w' − u' w)`. -/
theorem tetraPower_one_const_witness {a u u' w w' x : K} (ha : a ≠ 0)
    (hdet : u * w' - u' * w ≠ 0) (hU : u * x + u' ≠ 0) (hW : w * x + w' ≠ 0) :
    (initialOfCoords fun _ : Fin 11 ↦ x).FacesSat (tetraPower a 1 u u' w w')
        (tetraPowerReg a 1 u u' w w') ∧
      (initialOfCoords fun _ : Fin 11 ↦ x).EightSlopeRegular (tetraPower a 1 u u' w w') ∧
      (initialOfCoords fun _ : Fin 11 ↦ x).Agree (tetraPower a 1 u u' w w') ∧
      solve (tetraPower a 1 u u' w w') (face x x x x x x x) = x ∧
      slope (tetraPower a 1 u u' w w') (face x x x x x x x) =
        a * (u * x + u') ^ 3 * (w * x + w') ^ 3 * (u * w' - u' * w) := by
  have hsl : slope (tetraPower a 1 u u' w w') (face x x x x x x x) =
      a * (u * x + u') ^ 3 * (w * x + w') ^ 3 * (u * w' - u' * w) := by
    rw [tetraPower_slope]; ring
  have hne : slope (tetraPower a 1 u u' w w') (face x x x x x x x) ≠ 0 := by
    rw [hsl]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hU))
      (pow_ne_zero _ hW)) hdet
  have h0 : tetraPower a 1 u u' w w' (fun _ ↦ x) = 0 := by
    simp only [tetraPower]; ring
  have hsol := solve_const (tetraPower_multiAffine a 1 u u' w w') h0 hne
  have hR : tetraPowerReg a 1 u u' w w' (face x x x x x x x) :=
    ⟨fun j ↦ by fin_cases j <;> simp [face, hU, hW], hne⟩
  exact ⟨const_facesSat hsol hR, const_facesSat hsol hne, const_agree hsol, hsol, hsl⟩

/-- **A common non-root of two independent linear forms** over an infinite field. -/
theorem exists_mob_nonvanishing [Infinite K] {u u' w w' : K} (hdet : u * w' - u' * w ≠ 0) :
    ∃ x : K, (u * x + u') * (w * x + w') ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({-u' / u, -w' / w} : Finset K)
  refine ⟨x, mul_ne_zero ?_ ?_⟩
  · intro h
    by_cases hu : u = 0
    · apply hdet; subst hu; simp at h; simp [h]
    · exact hx (by simp [eq_div_iff hu]; left; linear_combination h)
  · intro h
    by_cases hw : w = 0
    · apply hdet; subst hw; simp at h; simp [h]
    · exact hx (by simp [eq_div_iff hw]; right; linear_combination h)

/-- **Generic agreement of the Möbius images of (11)₊**: over an infinite field, if `a ≠ 0`
and `u w' − u' w ≠ 0`, `tetraPower a 1 u u' w w'` agrees generically. Witness: `regPoly`
times the Möbius numerators and denominators of the eleven values and of the four lower
solves (cleared by `A_ℓ`). -/
theorem tetraPower_one_genericAgree [Infinite K] {a u u' w w' : K} (ha : a ≠ 0)
    (hdet : u * w' - u' * w ≠ 0) : GenericAgree (tetraPower a 1 u u' w w') := by
  set Q := tetraPower a 1 u u' w w' with hQdef
  have hQ : MultiAffine Q := tetraPower_multiAffine a 1 u u' w w'
  refine ⟨regPoly Q * (∏ k : Fin 11, (C u * X k + C u') * (C w * X k + C w')) *
      ∏ ℓ : Fin 4, (C u' * lowerA Q ℓ - C u * lowerB Q ℓ) *
        (C w' * lowerA Q ℓ - C w * lowerB Q ℓ), ?_, fun z hz ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_mob_nonvanishing hdet
    obtain ⟨hU, hW⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨-, hreg, -, hsol, hsl⟩ := tetraPower_one_const_witness ha hdet hU hW
    have hsl' : slope Q (face x x x x x x x) ≠ 0 := by
      rw [hsl]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hU))
        (pow_ne_zero _ hW)) hdet
    have hA : ∀ ℓ, eval (fun _ ↦ x) (lowerA Q ℓ) ≠ 0 := fun ℓ ↦ by
      rw [eval_lowerA hQ, const_lowerFace]; exact hsl'
    intro h0
    have := congrArg (MvPolynomial.eval fun _ ↦ x) h0
    simp only [map_mul, map_prod, map_sub, map_add, eval_C, eval_X, map_zero,
      const_lowerB hQ hsol hsl'] at this
    have hG := (eval_regPoly_ne_zero_iff hQ (fun _ ↦ x)).mpr hreg
    refine mul_ne_zero (mul_ne_zero hG (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx))
      (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ?_) this
    have e1 : u' * eval (fun _ ↦ x) (lowerA Q ℓ) - u * (-x * eval (fun _ ↦ x) (lowerA Q ℓ)) =
        eval (fun _ ↦ x) (lowerA Q ℓ) * (u * x + u') := by ring
    have e2 : w' * eval (fun _ ↦ x) (lowerA Q ℓ) - w * (-x * eval (fun _ ↦ x) (lowerA Q ℓ)) =
        eval (fun _ ↦ x) (lowerA Q ℓ) * (w * x + w') := by ring
    rw [e1, e2]
    exact mul_ne_zero (mul_ne_zero (hA ℓ) hU) (mul_ne_zero (hA ℓ) hW)
  · simp only [map_mul, map_prod, map_sub, map_add, eval_C, eval_X] at hz
    obtain ⟨⟨hG, hk⟩, hl⟩ := mul_ne_zero_iff.mp hz |>.imp_left mul_ne_zero_iff.mp
    have hreg := (eval_regPoly_ne_zero_iff hQ z).mp hG
    have hk' := fun k ↦ mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hk k (Finset.mem_univ _))
    have hl' := fun ℓ ↦ mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hl ℓ (Finset.mem_univ _))
    have hA : ∀ ℓ, eval z (lowerA Q ℓ) ≠ 0 := fun ℓ ↦ by
      rw [eval_lowerA hQ]; exact ((eightSlopeRegular_iff _).mp hreg).1 ℓ
    have hlow : ∀ ℓ, u * solve Q ((initialOfCoords z).lowerFace ℓ) + u' ≠ 0 ∧
        w * solve Q ((initialOfCoords z).lowerFace ℓ) + w' ≠ 0 := fun ℓ ↦ by
      rw [solve_lowerFace_eq hQ, neg_div, ← neg_div, mob_lower (hA ℓ), mob_lower (hA ℓ)]
      exact ⟨div_ne_zero (hl' ℓ).1 (hA ℓ), div_ne_zero (hl' ℓ).2 (hA ℓ)⟩
    have hR : (initialOfCoords z).FacesSat Q (tetraPowerReg a 1 u u' w w') :=
      facesSat_of_entries (P := fun y ↦ u * y + u' ≠ 0 ∧ w * y + w' ≠ 0)
        (fun F hF hs ↦ ⟨hF, hs⟩) (hk' 0) (hk' 1) (hk' 2) (hk' 3) (hk' 4) (hk' 5) (hk' 6)
        (hk' 7) (hk' 8) (hk' 9) (hk' 10) (hlow 0) (hlow 1) (hlow 2) (hlow 3) hreg
    exact ⟨hreg, tetraPower_agree ha one_ne_zero hdet hR⟩

/-- The slope of a linear cube equation is its last coefficient. -/
private theorem linear_slope (b f : Fin 8 → K) : slope (linear b) f = b 7 := by
  simp [slope, linear, update]

/-- **Generic agreement of Tsarev–Wolf (12)_σ** (`σ² = 1`), witness `g = 1`: every datum is
eight-slope regular (all slopes are `1`) and agrees. -/
theorem tw12_genericAgree {σ : K} (hσ : σ ^ 2 = 1) :
    GenericAgree (linear ![-σ, 1, 1, 1, -σ, -σ, -σ, 1]) := by
  refine ⟨1, one_ne_zero, fun z _ ↦ ⟨?_, tw12_agree hσ _⟩⟩
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, linear_slope]
  simp

/-! ## (C) The Möbius images of (12)₊ -/

/-- The signs `ε = (−1, 1, 1, 1, −1, −1, −1, 1)` of (12)₊ (odd vertices `+`, even `−`). -/
def linSign : Fin 8 → K := ![-1, 1, 1, 1, -1, -1, -1, 1]

/-- **Möbius images of (12)₊**: `a ∑_i ε_i (u f_i + u') ∏_{j ≠ i} (w f_j + w')`, the
denominator-cleared transport of `∑ ε_i f_i` by `y ↦ (u y + u')/(w y + w')`. -/
def linPower (a u u' w w' : K) (f : Fin 8 → K) : K :=
  a * ∑ i, linSign i * (u * f i + u') * ∏ j, if j = i then 1 else (w * f j + w')

/-- The face condition for `linPower`: nonzero Möbius denominators at the seven given
entries, and nonzero slope. -/
def linPowerReg (a u u' w w' : K) (F : Fin 8 → K) : Prop :=
  (∀ j : Fin 7, w * F j.castSucc + w' ≠ 0) ∧ slope (linPower a u u' w w') F ≠ 0

theorem linPower_multiAffine (a u u' w w' : K) : MultiAffine (linPower a u u' w w') := by
  intro f i y
  let F (j : Fin 8) (z : K) :=
    linSign j * (u * update f i z j + u') *
      ∏ k : Fin 8, if k = j then 1 else (w * update f i z k + w')
  have hF (j : Fin 8) : F j y = F j 0 + y * (F j 1 - F j 0) := by
    dsimp only [F]
    by_cases hji : j = i
    · subst j
      have hp (z : K) :
          (∏ k : Fin 8, if k = i then 1 else (w * update f i z k + w')) =
            ∏ k : Fin 8, if k = i then 1 else (w * f k + w') := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hki : k = i
        · simp only [hki, ↓reduceIte]
        · simp only [Function.update_of_ne hki]
      simp only [hp, Function.update_self]
      ring
    · have hp (z : K) :
          (∏ k : Fin 8, if k = j then 1 else (w * update f i z k + w')) =
            (w * z + w') *
              ∏ k ∈ Finset.univ.erase i, if k = j then 1 else (w * f k + w') := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k : Fin 8 ↦ if k = j then 1 else (w * update f i z k + w'))
          (Finset.mem_univ i)]
        simp only [ite_eq_right (Ne.symm hji), Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro k hk
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      simp only [hp, Function.update_of_ne hji]
      ring
  change a * (∑ j, F j y) =
    a * (∑ j, F j 0) + y * (a * (∑ j, F j 1) - a * (∑ j, F j 0))
  have hs : (∑ j, F j y) = (∑ j, F j 0) + y * ((∑ j, F j 1) - ∑ j, F j 0) := by
    calc
      _ = ∑ j, (F j 0 + y * (F j 1 - F j 0)) :=
        Finset.sum_congr rfl (fun j _ ↦ hF j)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hs]
  ring

/-- The product `P = ∏_{k<7} V_k` of the seven Möbius denominators of a face. -/
private def linP (w w' p q r s t m n : K) : K :=
  (w * p + w') * (w * q + w') * (w * r + w') * (w * s + w') * (w * t + w') * (w * m + w') *
    (w * n + w')

/-- `R = ∑_{i<7} ε_i U_i ∏_{k<7, k≠i} V_k`. -/
private def linR (u u' w w' p q r s t m n : K) : K :=
  -(u * p + u') * ((w * q + w') * (w * r + w') * (w * s + w') * (w * t + w') * (w * m + w') *
      (w * n + w')) +
    (u * q + u') * ((w * p + w') * (w * r + w') * (w * s + w') * (w * t + w') *
      (w * m + w') * (w * n + w')) +
    (u * r + u') * ((w * p + w') * (w * q + w') * (w * s + w') * (w * t + w') *
      (w * m + w') * (w * n + w')) +
    (u * s + u') * ((w * p + w') * (w * q + w') * (w * r + w') * (w * t + w') *
      (w * m + w') * (w * n + w')) -
    (u * t + u') * ((w * p + w') * (w * q + w') * (w * r + w') * (w * s + w') *
      (w * m + w') * (w * n + w')) -
    (u * m + u') * ((w * p + w') * (w * q + w') * (w * r + w') * (w * s + w') *
      (w * t + w') * (w * n + w')) -
    (u * n + u') * ((w * p + w') * (w * q + w') * (w * r + w') * (w * s + w') *
      (w * t + w') * (w * m + w'))

private theorem linPower_update_face (a u u' w w' p q r s t m n y : K) :
    linPower a u u' w w' (update (face p q r s t m n) 7 y) =
      a * ((u * y + u') * linP w w' p q r s t m n + (w * y + w') * linR u u' w w' p q r s t m n) := by
  simp only [linPower, Fin.sum_univ_eight, Fin.prod_univ_eight, linSign, linP, linR]
  simp [face, update]
  left
  ring

private theorem linPower_slope (a u u' w w' p q r s t m n : K) :
    slope (linPower a u u' w w') (face p q r s t m n) =
      a * (linP w w' p q r s t m n * u + linR u u' w w' p q r s t m n * w) := by
  rw [slope, linPower_update_face, linPower_update_face]; ring

private theorem linPower_solve (a u u' w w' p q r s t m n : K) (ha : a ≠ 0) :
    solve (linPower a u u' w w') (face p q r s t m n) =
      -(linP w w' p q r s t m n * u' + linR u u' w w' p q r s t m n * w') /
        (linP w w' p q r s t m n * u + linR u u' w w' p q r s t m n * w) := by
  rw [solve, linPower_slope, linPower_update_face, neg_div, neg_div,
    show a * ((u * 0 + u') * linP w w' p q r s t m n +
        (w * 0 + w') * linR u u' w w' p q r s t m n) =
      a * (linP w w' p q r s t m n * u' + linR u u' w w' p q r s t m n * w') by ring,
    mul_div_mul_left _ _ ha]

/-- The scalar core of the conjugacy (as in `PlusClass`): the root of
`A (u y + u') + B (w y + w') = 0` has nonzero Möbius denominator and `ρ y = −B/A`. -/
private theorem mob_root' {A B u u' w w' : K} (hA : A ≠ 0) (hdet : u * w' - u' * w ≠ 0)
    (hs : A * u + B * w ≠ 0) :
    w * (-(A * u' + B * w') / (A * u + B * w)) + w' ≠ 0 ∧
      mobRatio u u' w w' (-(A * u' + B * w') / (A * u + B * w)) = -B / A := by
  have hden : w * (-(A * u' + B * w') / (A * u + B * w)) + w' =
      A * (u * w' - u' * w) / (A * u + B * w) := by
    rw [mul_div_assoc', div_add' _ _ _ hs]; congr 1; ring
  have hnum : u * (-(A * u' + B * w') / (A * u + B * w)) + u' =
      -B * (u * w' - u' * w) / (A * u + B * w) := by
    rw [mul_div_assoc', div_add' _ _ _ hs]; congr 1; ring
  have hne : A * (u * w' - u' * w) / (A * u + B * w) ≠ 0 :=
    div_ne_zero (mul_ne_zero hA hdet) hs
  refine ⟨hden ▸ hne, ?_⟩
  rw [mobRatio, hden, hnum, div_div_div_cancel_right₀ hs, mul_div_mul_right _ _ hdet]

private theorem linP_ne_zero {w w' p q r s t m n : K}
    (h : ∀ j : Fin 7, w * face p q r s t m n j.castSucc + w' ≠ 0) :
    linP w w' p q r s t m n ≠ 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6
  simp only [face] at h0 h1 h2 h3 h4 h5 h6
  simp only [linP]
  simp_all

/-- On a face satisfying `linPowerReg`, the solved value has nonzero Möbius denominator. -/
theorem linPower_solve_den {a u u' w w' : K} (ha : a ≠ 0) (hdet : u * w' - u' * w ≠ 0)
    {p q r s t m n : K} (h : linPowerReg a u u' w w' (face p q r s t m n)) :
    w * solve (linPower a u u' w w') (face p q r s t m n) + w' ≠ 0 := by
  have hs := h.2
  rw [linPower_slope] at hs
  rw [linPower_solve _ _ _ _ _ _ _ _ _ _ _ _ ha]
  exact (mob_root' (linP_ne_zero h.1) hdet (right_ne_zero_of_mul hs)).1

/-- **Solve-conjugacy**: `linPower a u u' w w'` is conjugate to (12)₊ by
`mobRatio u u' w w'` on faces satisfying `linPowerReg` (`a ≠ 0`, `u w' − u' w ≠ 0`). -/
theorem linPower_solveConj {a u u' w w' : K} (ha : a ≠ 0) (hdet : u * w' - u' * w ≠ 0) :
    SolveConj (linPower a u u' w w') (linear ![-1, 1, 1, 1, -1, -1, -1, 1])
      (mobRatio u u' w w') (linPowerReg a u u' w w') := by
  intro p q r s t m n h
  have hs := h.2
  rw [linPower_slope] at hs
  have hp : w * p + w' ≠ 0 := by simpa [face] using h.1 0
  have hq : w * q + w' ≠ 0 := by simpa [face] using h.1 1
  have hr : w * r + w' ≠ 0 := by simpa [face] using h.1 2
  have hs' : w * s + w' ≠ 0 := by simpa [face] using h.1 3
  have ht : w * t + w' ≠ 0 := by simpa [face] using h.1 4
  have hm : w * m + w' ≠ 0 := by simpa [face] using h.1 5
  have hn : w * n + w' ≠ 0 := by simpa [face] using h.1 6
  rw [linPower_solve _ _ _ _ _ _ _ _ _ _ _ _ ha,
    (mob_root' (linP_ne_zero h.1) hdet (right_ne_zero_of_mul hs)).2, linear_solve]
  show -linR u u' w w' p q r s t m n / linP w w' p q r s t m n =
    -(-1 * mobRatio u u' w w' p + 1 * mobRatio u u' w w' q + 1 * mobRatio u u' w w' r +
      1 * mobRatio u u' w w' s + -1 * mobRatio u u' w w' t + -1 * mobRatio u u' w w' m +
      -1 * mobRatio u u' w w' n) / 1
  rw [neg_div, neg_div, div_one, neg_inj, div_eq_iff (linP_ne_zero h.1)]
  simp only [mobRatio, linP, linR]
  generalize w * p + w' = Vp at *
  generalize w * q + w' = Vq at *
  generalize w * r + w' = Vr at *
  generalize w * s + w' = Vs at *
  generalize w * t + w' = Vt at *
  generalize w * m + w' = Vm at *
  generalize w * n + w' = Vn at *
  field_simp
  ring

/-- **4D consistency of the Möbius images of (12)₊** on data satisfying `linPowerReg` on all
eight faces (`a ≠ 0`, `u w' − u' w ≠ 0`). -/
theorem linPower_agree {a u u' w w' : K} (ha : a ≠ 0) (hdet : u * w' - u' * w ≠ 0)
    {v : Initial K} (hR : v.FacesSat (linPower a u u' w w') (linPowerReg a u u' w w')) :
    v.Agree (linPower a u u' w w') := by
  have hR' := hR
  obtain ⟨-, -, -, -, u1, u2, u3, u4⟩ := hR'
  exact Initial.agree_of_solveConj (linPower_solveConj ha hdet) hR (mobRatio_injOn hdet)
    (linPower_solve_den ha hdet u1) (linPower_solve_den ha hdet u2)
    (linPower_solve_den ha hdet u3) (linPower_solve_den ha hdet u4)
    (tw12_agree (σ := 1) (by norm_num) _)

/-- **Generic agreement of the Möbius images of (12)₊**: over an infinite field, if `a ≠ 0`
and `u w' − u' w ≠ 0`, `linPower a u u' w w'` agrees generically. Witness: `regPoly` times
the Möbius denominators `w X_k + w'` of the eleven values; nonzero at a constant datum. -/
theorem linPower_genericAgree [Infinite K] {a u u' w w' : K} (ha : a ≠ 0)
    (hdet : u * w' - u' * w ≠ 0) : GenericAgree (linPower a u u' w w') := by
  set Q := linPower a u u' w w' with hQdef
  have hQ : MultiAffine Q := linPower_multiAffine a u u' w w'
  refine ⟨regPoly Q * ∏ k : Fin 11, (C w * X k + C w'), ?_, fun z hz ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_mob_nonvanishing hdet
    obtain ⟨hU, hW⟩ := mul_ne_zero_iff.mp hx
    have hsl : slope Q (face x x x x x x x) = a * (w * x + w') ^ 6 * (u * w' - u' * w) := by
      rw [hQdef, linPower_slope]; simp only [linP, linR]; ring
    have hne : slope Q (face x x x x x x x) ≠ 0 := by
      rw [hsl]; exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hW)) hdet
    have h0 : Q (fun _ ↦ x) = 0 := by
      simp only [hQdef, linPower, Fin.sum_univ_eight, Fin.prod_univ_eight, linSign]
      simp only [Fin.isValue, Matrix.cons_val, ↓reduceIte, Fin.reduceEq, mul_one, one_mul]
      ring
    have hsol := solve_const hQ h0 hne
    have hG := (eval_regPoly_ne_zero_iff hQ (fun _ ↦ x)).mpr (const_facesSat hsol hne)
    intro h
    have := congrArg (MvPolynomial.eval fun _ ↦ x) h
    simp only [map_mul, map_prod, map_add, eval_C, eval_X, map_zero] at this
    exact mul_ne_zero hG (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hW) this
  · simp only [map_mul, map_prod, map_add, eval_C, eval_X] at hz
    obtain ⟨hG, hk⟩ := mul_ne_zero_iff.mp hz
    have hreg := (eval_regPoly_ne_zero_iff hQ z).mp hG
    have hk' := fun k ↦ Finset.prod_ne_zero_iff.mp hk k (Finset.mem_univ _)
    have hRP : ∀ F, (∀ j : Fin 7, w * F j.castSucc + w' ≠ 0) → slope Q F ≠ 0 →
        linPowerReg a u u' w w' F := fun F hF hs ↦ ⟨hF, hs⟩
    obtain ⟨l1, l2, l3, l4, -⟩ := hreg
    have hl : ∀ {p q r s t m n : K}, w * p + w' ≠ 0 → w * q + w' ≠ 0 → w * r + w' ≠ 0 →
        w * s + w' ≠ 0 → w * t + w' ≠ 0 → w * m + w' ≠ 0 → w * n + w' ≠ 0 →
        slope Q (face p q r s t m n) ≠ 0 →
        w * solve Q (face p q r s t m n) + w' ≠ 0 := by
      intro p q r s t m n hp hq hr hs ht hm hn hsl
      exact linPower_solve_den ha hdet
        ⟨fun j ↦ by fin_cases j <;> simpa [face], hsl⟩
    have hR : (initialOfCoords z).FacesSat Q (linPowerReg a u u' w w') :=
      facesSat_of_entries (P := fun y ↦ w * y + w' ≠ 0) hRP (hk' 0) (hk' 1) (hk' 2) (hk' 3)
        (hk' 4) (hk' 5) (hk' 6) (hk' 7) (hk' 8) (hk' 9) (hk' 10)
        (hl (hk' 0) (hk' 1) (hk' 2) (hk' 3) (hk' 5) (hk' 6) (hk' 8) l1)
        (hl (hk' 0) (hk' 1) (hk' 2) (hk' 4) (hk' 5) (hk' 7) (hk' 9) l2)
        (hl (hk' 0) (hk' 1) (hk' 3) (hk' 4) (hk' 6) (hk' 7) (hk' 10) l3)
        (hl (hk' 0) (hk' 2) (hk' 3) (hk' 4) (hk' 8) (hk' 9) (hk' 10) l4)
        ((eval_regPoly_ne_zero_iff hQ z).mp hG)
    exact ⟨(eval_regPoly_ne_zero_iff hQ z).mp hG, linPower_agree ha hdet hR⟩

/-! ## (D) Bipartite and diagonal parts of the class `(−++)` -/

/-- The elementary symmetric polynomials `e₀, …, e₄` of four values (`e_k = 0` for `k > 4`). -/
def esymm4 (a b c d : K) : ℕ → K
  | 0 => 1
  | 1 => a + b + c + d
  | 2 => a * b + a * c + a * d + b * c + b * d + c * d
  | 3 => a * b * c + a * b * d + a * c * d + b * c * d
  | 4 => a * b * c * d
  | _ => 0

/-- The ten index pairs `i < j ≤ 4`, in the order `01, 02, 03, 12, 04, 13, 14, 23, 24, 34`. -/
def mppPairs : Fin 10 → ℕ × ℕ :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The even values `X = (f₀, f₄, f₅, f₆)`. -/
def mppX (f : Fin 8 → K) : Fin 4 → K := ![f 0, f 4, f 5, f 6]

/-- The opposite odd values `Y = (f₇, f₃, f₂, f₁)`; `(X_i, Y_i)` are the space diagonals. -/
def mppY (f : Fin 8 → K) : Fin 4 → K := ![f 7, f 3, f 2, f 1]

/-- `e_k(X)` and `e_k(Y)`. -/
def mppEX (f : Fin 8 → K) (k : ℕ) : K := esymm4 (mppX f 0) (mppX f 1) (mppX f 2) (mppX f 3) k

/-- `e_k(Y)`. -/
def mppEY (f : Fin 8 → K) (k : ℕ) : K := esymm4 (mppY f 0) (mppY f 1) (mppY f 2) (mppY f 3) k

/-- **The `(−++)` coordinates**: the bipartite part
`∑_{i<j} α_{ij} (e_i(X) e_j(Y) − e_j(X) e_i(Y))` plus the diagonal part
`∑_i (u + v (X_i + Y_i) + w X_i Y_i) ∏_{j ≠ i} (X_j − Y_j)`, `τ = (u, v, w)`. -/
def mppEquation (α : Fin 10 → K) (τ : Fin 3 → K) (f : Fin 8 → K) : K :=
  (∑ k, α k * (mppEX f (mppPairs k).1 * mppEY f (mppPairs k).2 -
      mppEX f (mppPairs k).2 * mppEY f (mppPairs k).1)) +
    ∑ i : Fin 4, (τ 0 + τ 1 * (mppX f i + mppY f i) + τ 2 * (mppX f i * mppY f i)) *
      ∏ j : Fin 4, if j = i then 1 else mppX f j - mppY f j

/-- The monomial expansions of the thirteen coordinate polynomials (generated; the
representation `residual_mppCoeff` is checked by `ring`). -/
def mppTerms : Fin 13 → List (Finset (Fin 8) × ℤ) :=
  ![[({0}, -1), ({1}, 1), ({2}, 1), ({3}, 1), ({4}, -1), ({5}, -1), ({6}, -1), ({7}, 1)],
    [({0, 4}, -1), ({0, 5}, -1), ({0, 6}, -1), ({1, 2}, 1), ({1, 3}, 1), ({1, 7}, 1),
      ({2, 3}, 1), ({2, 7}, 1), ({3, 7}, 1), ({4, 5}, -1), ({4, 6}, -1), ({5, 6}, -1)],
    [({0, 4, 5}, -1), ({0, 4, 6}, -1), ({0, 5, 6}, -1), ({1, 2, 3}, 1), ({1, 2, 7}, 1),
      ({1, 3, 7}, 1), ({2, 3, 7}, 1), ({4, 5, 6}, -1)],
    [({0, 1, 2}, 1), ({0, 1, 3}, 1), ({0, 1, 4}, -1), ({0, 1, 5}, -1), ({0, 1, 6}, -1),
      ({0, 1, 7}, 1), ({0, 2, 3}, 1), ({0, 2, 4}, -1), ({0, 2, 5}, -1), ({0, 2, 6}, -1),
      ({0, 2, 7}, 1), ({0, 3, 4}, -1), ({0, 3, 5}, -1), ({0, 3, 6}, -1), ({0, 3, 7}, 1),
      ({0, 4, 7}, -1), ({0, 5, 7}, -1), ({0, 6, 7}, -1), ({1, 2, 4}, 1), ({1, 2, 5}, 1),
      ({1, 2, 6}, 1), ({1, 3, 4}, 1), ({1, 3, 5}, 1), ({1, 3, 6}, 1), ({1, 4, 5}, -1),
      ({1, 4, 6}, -1), ({1, 4, 7}, 1), ({1, 5, 6}, -1), ({1, 5, 7}, 1), ({1, 6, 7}, 1),
      ({2, 3, 4}, 1), ({2, 3, 5}, 1), ({2, 3, 6}, 1), ({2, 4, 5}, -1), ({2, 4, 6}, -1),
      ({2, 4, 7}, 1), ({2, 5, 6}, -1), ({2, 5, 7}, 1), ({2, 6, 7}, 1), ({3, 4, 5}, -1),
      ({3, 4, 6}, -1), ({3, 4, 7}, 1), ({3, 5, 6}, -1), ({3, 5, 7}, 1), ({3, 6, 7}, 1),
      ({4, 5, 7}, -1), ({4, 6, 7}, -1), ({5, 6, 7}, -1)],
    [({0, 4, 5, 6}, -1), ({1, 2, 3, 7}, 1)],
    [({0, 1, 2, 3}, 1), ({0, 1, 2, 7}, 1), ({0, 1, 3, 7}, 1), ({0, 1, 4, 5}, -1),
      ({0, 1, 4, 6}, -1), ({0, 1, 5, 6}, -1), ({0, 2, 3, 7}, 1), ({0, 2, 4, 5}, -1),
      ({0, 2, 4, 6}, -1), ({0, 2, 5, 6}, -1), ({0, 3, 4, 5}, -1), ({0, 3, 4, 6}, -1),
      ({0, 3, 5, 6}, -1), ({0, 4, 5, 7}, -1), ({0, 4, 6, 7}, -1), ({0, 5, 6, 7}, -1),
      ({1, 2, 3, 4}, 1), ({1, 2, 3, 5}, 1), ({1, 2, 3, 6}, 1), ({1, 2, 4, 7}, 1),
      ({1, 2, 5, 7}, 1), ({1, 2, 6, 7}, 1), ({1, 3, 4, 7}, 1), ({1, 3, 5, 7}, 1),
      ({1, 3, 6, 7}, 1), ({1, 4, 5, 6}, -1), ({2, 3, 4, 7}, 1), ({2, 3, 5, 7}, 1),
      ({2, 3, 6, 7}, 1), ({2, 4, 5, 6}, -1), ({3, 4, 5, 6}, -1), ({4, 5, 6, 7}, -1)],
    [({0, 1, 2, 3, 7}, 1), ({0, 1, 4, 5, 6}, -1), ({0, 2, 4, 5, 6}, -1), ({0, 3, 4, 5, 6}, -1),
      ({0, 4, 5, 6, 7}, -1), ({1, 2, 3, 4, 7}, 1), ({1, 2, 3, 5, 7}, 1), ({1, 2, 3, 6, 7}, 1)],
    [({0, 1, 2, 3, 4}, 1), ({0, 1, 2, 3, 5}, 1), ({0, 1, 2, 3, 6}, 1), ({0, 1, 2, 4, 5}, -1),
      ({0, 1, 2, 4, 6}, -1), ({0, 1, 2, 4, 7}, 1), ({0, 1, 2, 5, 6}, -1), ({0, 1, 2, 5, 7}, 1),
      ({0, 1, 2, 6, 7}, 1), ({0, 1, 3, 4, 5}, -1), ({0, 1, 3, 4, 6}, -1), ({0, 1, 3, 4, 7}, 1),
      ({0, 1, 3, 5, 6}, -1), ({0, 1, 3, 5, 7}, 1), ({0, 1, 3, 6, 7}, 1), ({0, 1, 4, 5, 7}, -1),
      ({0, 1, 4, 6, 7}, -1), ({0, 1, 5, 6, 7}, -1), ({0, 2, 3, 4, 5}, -1), ({0, 2, 3, 4, 6}, -1),
      ({0, 2, 3, 4, 7}, 1), ({0, 2, 3, 5, 6}, -1), ({0, 2, 3, 5, 7}, 1), ({0, 2, 3, 6, 7}, 1),
      ({0, 2, 4, 5, 7}, -1), ({0, 2, 4, 6, 7}, -1), ({0, 2, 5, 6, 7}, -1), ({0, 3, 4, 5, 7}, -1),
      ({0, 3, 4, 6, 7}, -1), ({0, 3, 5, 6, 7}, -1), ({1, 2, 3, 4, 5}, 1), ({1, 2, 3, 4, 6}, 1),
      ({1, 2, 3, 5, 6}, 1), ({1, 2, 4, 5, 6}, -1), ({1, 2, 4, 5, 7}, 1), ({1, 2, 4, 6, 7}, 1),
      ({1, 2, 5, 6, 7}, 1), ({1, 3, 4, 5, 6}, -1), ({1, 3, 4, 5, 7}, 1), ({1, 3, 4, 6, 7}, 1),
      ({1, 3, 5, 6, 7}, 1), ({1, 4, 5, 6, 7}, -1), ({2, 3, 4, 5, 6}, -1), ({2, 3, 4, 5, 7}, 1),
      ({2, 3, 4, 6, 7}, 1), ({2, 3, 5, 6, 7}, 1), ({2, 4, 5, 6, 7}, -1), ({3, 4, 5, 6, 7}, -1)],
    [({0, 1, 2, 3, 4, 7}, 1), ({0, 1, 2, 3, 5, 7}, 1), ({0, 1, 2, 3, 6, 7}, 1),
      ({0, 1, 2, 4, 5, 6}, -1), ({0, 1, 3, 4, 5, 6}, -1), ({0, 1, 4, 5, 6, 7}, -1),
      ({0, 2, 3, 4, 5, 6}, -1), ({0, 2, 4, 5, 6, 7}, -1), ({0, 3, 4, 5, 6, 7}, -1),
      ({1, 2, 3, 4, 5, 7}, 1), ({1, 2, 3, 4, 6, 7}, 1), ({1, 2, 3, 5, 6, 7}, 1)],
    [({0, 1, 2, 3, 4, 5, 6}, -1), ({0, 1, 2, 3, 4, 5, 7}, 1), ({0, 1, 2, 3, 4, 6, 7}, 1),
      ({0, 1, 2, 3, 5, 6, 7}, 1), ({0, 1, 2, 4, 5, 6, 7}, -1), ({0, 1, 3, 4, 5, 6, 7}, -1),
      ({0, 2, 3, 4, 5, 6, 7}, -1), ({1, 2, 3, 4, 5, 6, 7}, 1)],
    [({0, 1, 2}, 1), ({0, 1, 3}, 1), ({0, 1, 4}, -1), ({0, 1, 5}, -1), ({0, 2, 3}, 1),
      ({0, 2, 4}, -1), ({0, 2, 6}, -1), ({0, 3, 5}, -1), ({0, 3, 6}, -1), ({0, 4, 5}, 1),
      ({0, 4, 6}, 1), ({0, 5, 6}, 1), ({1, 2, 3}, -1), ({1, 2, 4}, 1), ({1, 2, 7}, -1),
      ({1, 3, 5}, 1), ({1, 3, 7}, -1), ({1, 4, 5}, -1), ({1, 4, 7}, 1), ({1, 5, 7}, 1),
      ({2, 3, 6}, 1), ({2, 3, 7}, -1), ({2, 4, 6}, -1), ({2, 4, 7}, 1), ({2, 6, 7}, 1),
      ({3, 5, 6}, -1), ({3, 5, 7}, 1), ({3, 6, 7}, 1), ({4, 5, 6}, 1), ({4, 5, 7}, -1),
      ({4, 6, 7}, -1), ({5, 6, 7}, -1)],
    [({0, 1, 2, 3}, 2), ({0, 1, 4, 5}, -2), ({0, 2, 4, 6}, -2), ({0, 3, 5, 6}, -2),
      ({0, 4, 5, 6}, 4), ({1, 2, 3, 7}, -4), ({1, 2, 4, 7}, 2), ({1, 3, 5, 7}, 2),
      ({2, 3, 6, 7}, 2), ({4, 5, 6, 7}, -2)],
    [({0, 1, 2, 3, 4}, 1), ({0, 1, 2, 3, 5}, 1), ({0, 1, 2, 3, 6}, 1), ({0, 1, 2, 3, 7}, -1),
      ({0, 1, 2, 4, 5}, -1), ({0, 1, 2, 4, 6}, -1), ({0, 1, 2, 4, 7}, 1), ({0, 1, 3, 4, 5}, -1),
      ({0, 1, 3, 5, 6}, -1), ({0, 1, 3, 5, 7}, 1), ({0, 1, 4, 5, 6}, 1), ({0, 1, 4, 5, 7}, -1),
      ({0, 2, 3, 4, 6}, -1), ({0, 2, 3, 5, 6}, -1), ({0, 2, 3, 6, 7}, 1), ({0, 2, 4, 5, 6}, 1),
      ({0, 2, 4, 6, 7}, -1), ({0, 3, 4, 5, 6}, 1), ({0, 3, 5, 6, 7}, -1), ({0, 4, 5, 6, 7}, 1),
      ({1, 2, 3, 4, 7}, -1), ({1, 2, 3, 5, 7}, -1), ({1, 2, 3, 6, 7}, -1), ({1, 2, 4, 5, 7}, 1),
      ({1, 2, 4, 6, 7}, 1), ({1, 3, 4, 5, 7}, 1), ({1, 3, 5, 6, 7}, 1), ({1, 4, 5, 6, 7}, -1),
      ({2, 3, 4, 6, 7}, 1), ({2, 3, 5, 6, 7}, 1), ({2, 4, 5, 6, 7}, -1), ({3, 4, 5, 6, 7}, -1)]]

/-- The thirteen coordinates `(α, τ)` as one vector. -/
def mppParam (α : Fin 10 → K) (τ : Fin 3 → K) : Fin 13 → K :=
  ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, α 7, α 8, α 9, τ 0, τ 1, τ 2]

/-- The coefficient vector of `mppEquation α τ`. -/
def mppCoeff (α : Fin 10 → K) (τ : Fin 3 → K) : Coefficients (Fin 8) K :=
  fun S ↦ ∑ k, mppParam α τ k * ((ofList (mppTerms k) S : ℤ) : K)

private theorem ofList_perm {L₁ L₂ : List (Finset (Fin 8) × ℤ)} (h : L₁.Perm L₂)
    (S : Finset (Fin 8)) : ofList L₁ S = ofList L₂ S :=
  (h.map _).sum_eq

private theorem ofList_scale (c : ℤ) (L : List (Finset (Fin 8) × ℤ)) (S : Finset (Fin 8)) :
    c * ofList L S = ofList (L.map fun p ↦ (p.1, c * p.2)) S := by
  induction L with
  | nil => simp [ofList]
  | cons p L ih =>
    simp only [ofList, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih, mul_ite, mul_zero]

private theorem ofList_act (i : Fin 3) (L : List (Finset (Fin 8) × ℤ)) (S : Finset (Fin 8)) :
    ofList L (act i S) = ofList (L.map fun p ↦ (p.1.map (gen i).symm.toEmbedding, p.2)) S := by
  let e : Finset (Fin 8) ≃ Finset (Fin 8) := Equiv.finsetCongr (gen i)
  have he : act i S = e S := rfl
  simp only [he, ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  have hiff : p.1 = e S ↔ e.symm p.1 = S :=
    ⟨fun h ↦ by rw [h, e.symm_apply_apply], fun h ↦ by rw [← h, e.apply_symm_apply]⟩
  simp only [Function.comp_apply, hiff]
  rfl

private theorem perm_of_nodup_subset {α : Type*} [DecidableEq α] {L₁ L₂ : List α}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (h12 : L₁.all (· ∈ L₂) = true) (h21 : L₂.all (· ∈ L₁) = true) :
    L₁.Perm L₂ :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr fun x ↦
    ⟨fun hx ↦ by simpa using List.all_eq_true.mp h12 x hx,
     fun hx ↦ by simpa using List.all_eq_true.mp h21 x hx⟩

/-- Each coordinate polynomial is `(−++)`-signed (decided by the kernel). -/
theorem mppTerms_act : ∀ (k : Fin 13) (i : Fin 3) (S : Finset (Fin 8)),
    ofList (mppTerms k) (act i S) =
      intSign ((![true, false, false] : Fin 3 → Bool) i) * ofList (mppTerms k) S := by
  intro k i S
  rw [ofList_act, ofList_scale]
  refine ofList_perm ?_ S
  have h1 : ∀ (k : Fin 13) (i : Fin 3),
      ((mppTerms k).map fun p ↦ (p.1.map (gen i).symm.toEmbedding, p.2)).Nodup := by decide +kernel
  have h2 : ∀ (k : Fin 13) (i : Fin 3),
      ((mppTerms k).map fun p ↦ (p.1, intSign ((![true, false, false] : Fin 3 → Bool) i) * p.2)).Nodup := by
    decide +kernel
  have h12 : ∀ (k : Fin 13) (i : Fin 3),
      (((mppTerms k).map fun p ↦ (p.1.map (gen i).symm.toEmbedding, p.2)).all
        (· ∈ (mppTerms k).map fun p ↦ (p.1, intSign ((![true, false, false] : Fin 3 → Bool) i) * p.2))) = true := by
    decide +kernel
  have h21 : ∀ (k : Fin 13) (i : Fin 3),
      (((mppTerms k).map fun p ↦ (p.1, intSign ((![true, false, false] : Fin 3 → Bool) i) * p.2)).all
        (· ∈ (mppTerms k).map fun p ↦ (p.1.map (gen i).symm.toEmbedding, p.2))) = true := by
    decide +kernel
  exact perm_of_nodup_subset (h1 k i) (h2 k i) (h12 k i) (h21 k i)

/-- The coefficient vector of `mppEquation α τ` is `(−++)`-signed. -/
theorem mppCoeff_signed (α : Fin 10 → K) (τ : Fin 3 → K) :
    Signed ![true, false, false] (mppCoeff α τ) := by
  intro i S
  change ∑ k, mppParam α τ k * ((ofList (mppTerms k) (act i S) : ℤ) : K) = _
  simp only [mppTerms_act, Int.cast_mul, signVal_eq_intSign, mppCoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem residual_sum_smul (θ : Fin 13 → K) (g : Fin 13 → Coefficients (Fin 8) K)
    (f : Fin 8 → K) :
    residual (fun S ↦ ∑ k, θ k * g k S) f = ∑ k, θ k * residual (g k) f := by
  simp only [residual, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring

private theorem residual_mppTerm_bipartite (k : Fin 10) (f : Fin 8 → K) :
    residual (fun S ↦ ((ofList (mppTerms (Fin.castLE (by decide) k)) S : ℤ) : K)) f =
      mppEX f (mppPairs k).1 * mppEY f (mppPairs k).2 -
        mppEX f (mppPairs k).2 * mppEY f (mppPairs k).1 := by
  fin_cases k <;>
    (rw [residual_ofList];
     dsimp [mppTerms, mppPairs, mppEX, mppEY, mppX, mppY, esymm4, Fin.castLE];
     simp only [List.map, List.sum_cons, List.sum_nil,
       Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
       Fin.reduceEq, or_self, or_false, false_or, not_false_eq_true,
       Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.reduceNeg];
     ring)

private theorem residual_mppTerm_diag0 (f : Fin 8 → K) :
    residual (fun S ↦ ((ofList (mppTerms 10) S : ℤ) : K)) f =
      ∑ i : Fin 4, ∏ j : Fin 4, if j = i then 1 else mppX f j - mppY f j := by
  simp only [residual_ofList, mppTerms, mppX, mppY, Fin.sum_univ_four, Fin.prod_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    List.map, List.sum_cons, List.sum_nil,
    Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, or_false, false_or, not_false_eq_true, ite_true, ite_false,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.reduceNeg]
  ring

private theorem residual_mppTerm_diag1 (f : Fin 8 → K) :
    residual (fun S ↦ ((ofList (mppTerms 11) S : ℤ) : K)) f =
      ∑ i : Fin 4, (mppX f i + mppY f i) *
        ∏ j : Fin 4, if j = i then 1 else mppX f j - mppY f j := by
  simp only [residual_ofList, mppTerms, mppX, mppY, Fin.sum_univ_four, Fin.prod_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    List.map, List.sum_cons, List.sum_nil,
    Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, or_false, false_or, not_false_eq_true, ite_true, ite_false,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.reduceNeg]
  ring

private theorem residual_mppTerm_diag2 (f : Fin 8 → K) :
    residual (fun S ↦ ((ofList (mppTerms 12) S : ℤ) : K)) f =
      ∑ i : Fin 4, (mppX f i * mppY f i) *
        ∏ j : Fin 4, if j = i then 1 else mppX f j - mppY f j := by
  simp only [residual_ofList, mppTerms, mppX, mppY, Fin.sum_univ_four, Fin.prod_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    List.map, List.sum_cons, List.sum_nil,
    Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, or_false, false_or, not_false_eq_true, ite_true, ite_false,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.reduceNeg]
  ring

/-- **The coefficient vector `mppCoeff α τ` represents `mppEquation α τ`.** -/
theorem residual_mppCoeff (α : Fin 10 → K) (τ : Fin 3 → K) (f : Fin 8 → K) :
    residual (mppCoeff α τ) f = mppEquation α τ f := by
  rw [show mppCoeff α τ = fun S ↦ ∑ k, mppParam α τ k *
      (fun S ↦ ((ofList (mppTerms k) S : ℤ) : K)) S from rfl, residual_sum_smul]
  have h13 :
      ∑ k : Fin 13, mppParam α τ k * residual (fun S ↦ ((ofList (mppTerms k) S : ℤ) : K)) f =
        (∑ k : Fin 10, α k * residual (fun S ↦ ((ofList (mppTerms (Fin.castLE (by decide) k)) S : ℤ) : K)) f) +
        τ 0 * residual (fun S ↦ ((ofList (mppTerms 10) S : ℤ) : K)) f +
        τ 1 * residual (fun S ↦ ((ofList (mppTerms 11) S : ℤ) : K)) f +
        τ 2 * residual (fun S ↦ ((ofList (mppTerms 12) S : ℤ) : K)) f := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h10 : (∑ k : Fin 10, mppParam α τ k.castSucc.castSucc.castSucc *
          residual (fun S ↦ ((ofList (mppTerms k.castSucc.castSucc.castSucc) S : ℤ) : K)) f) =
        ∑ k : Fin 10, α k *
          residual (fun S ↦ ((ofList (mppTerms (Fin.castLE (by decide) k)) S : ℤ) : K)) f := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.castSucc.castSucc.castSucc = Fin.castLE (by decide) k := rfl
      have hp : mppParam α τ (Fin.castLE (by decide) k) = α k := by fin_cases k <;> rfl
      rw [hk, hp]
    rw [h10]
    rfl
  rw [h13]
  simp_rw [residual_mppTerm_bipartite, residual_mppTerm_diag0, residual_mppTerm_diag1,
    residual_mppTerm_diag2]
  rw [mppEquation, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_assoc, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The coefficients of the thirteen coordinate polynomials at the thirteen orbit
representatives of `mppTable` (row = representative, column = coordinate). -/
def mppRepMat : Fin 13 → Fin 13 → ℤ :=
  ![![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 4, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]]

theorem mppTerms_rep : ∀ j : Fin 13,
    (fun k ↦ ofList (mppTerms k) (mppTable.rep j)) = mppRepMat j := by
  decide +kernel

/-- **The `(−++)` coordinates at the orbit representatives** (kernel-checked; equal to the
chapter's candidate table): `(−α₀₁, −α₀₂, α₁₂ + u, −α₁₂, −α₀₃ + u, α₁₃ + 2v, α₁₃,
−α₀₄ + 4v, α₂₃ + w, α₁₄ − w, −α₂₃, α₂₄, −α₃₄)`. -/
theorem mppCoeff_rep (α : Fin 10 → K) (τ : Fin 3 → K) :
    (fun j : Fin 13 ↦ mppCoeff α τ (mppTable.rep j)) =
      ![-α 0, -α 1, α 3 + τ 0, -α 3, -α 2 + τ 0, α 5 + 2 * τ 1, α 5, -α 4 + 4 * τ 1,
        α 7 + τ 2, α 6 - τ 2, -α 7, α 8, -α 9] := by
  funext j
  have h : ∀ k, ofList (mppTerms k) (mppTable.rep j) = mppRepMat j k :=
    fun k ↦ congrFun (mppTerms_rep j) k
  change ∑ k, mppParam α τ k * ((ofList (mppTerms k) (mppTable.rep j) : ℤ) : K) = _
  simp only [h]
  fin_cases j <;> simp [Fin.sum_univ_succ, mppRepMat, mppParam] <;> ring

/-- The inverse of the coordinate map, read off the thirteen representatives (`2 ≠ 0`). -/
def mppCoords (c : Coefficients (Fin 8) K) : (Fin 10 → K) × (Fin 3 → K) :=
  let r : Fin 13 → K := fun j ↦ c (mppTable.rep j)
  (![-r 0, -r 1, r 2 + r 3 - r 4, -r 3, 4 * ((r 5 - r 6) / 2) - r 7, r 6,
      r 9 + (r 8 + r 10), -r 10, r 11, -r 12],
    ![r 2 + r 3, (r 5 - r 6) / 2, r 8 + r 10])

theorem mppCoords_mppCoeff (h2 : (2 : K) ≠ 0) (α : Fin 10 → K) (τ : Fin 3 → K) :
    mppCoords (mppCoeff α τ) = (α, τ) := by
  have e : ∀ j : Fin 13, mppCoeff α τ (mppTable.rep j) =
      ![-α 0, -α 1, α 3 + τ 0, -α 3, -α 2 + τ 0, α 5 + 2 * τ 1, α 5, -α 4 + 4 * τ 1,
        α 7 + τ 2, α 6 - τ 2, -α 7, α 8, -α 9] j := fun j ↦ congrFun (mppCoeff_rep α τ) j
  simp only [mppCoords, e]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> simp
  all_goals field_simp
  ring

/-- Two `(−++)`-signed vectors agreeing at the thirteen representatives are equal. -/
theorem mpp_eq_of_rep (h2 : (2 : K) ≠ 0) {c d : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) (hd : Signed ![true, false, false] d)
    (h : ∀ j : Fin 13, c (mppTable.rep j) = d (mppTable.rep j)) : c = d := by
  funext S
  rw [← OrbitTable.lift_rep mppTable_valid c hc (Or.inl h2) S,
    ← OrbitTable.lift_rep mppTable_valid d hd (Or.inl h2) S]
  congr 1
  funext j
  exact h j

theorem mppCoeff_mppCoords (h2 : (2 : K) ≠ 0) {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) :
    mppCoeff (mppCoords c).1 (mppCoords c).2 = c := by
  refine mpp_eq_of_rep h2 (mppCoeff_signed _ _) hc fun j ↦ ?_
  rw [congrFun (mppCoeff_rep _ _) j]
  fin_cases j <;> simp [mppCoords]
  all_goals field_simp
  ring

/-- **Decomposition of the class `(−++)`** (`2 ≠ 0`): a coefficient vector is
`(−++)`-signed iff it is the coefficient vector `mppCoeff α τ` of `mppEquation α τ`
(`residual_mppCoeff`) for exactly one `(α, τ) ∈ K¹⁰ × K³`. -/
theorem signed_mpp_iff_coordinates (h2 : (2 : K) ≠ 0) (c : Coefficients (Fin 8) K) :
    Signed ![true, false, false] c ↔
      ∃! p : (Fin 10 → K) × (Fin 3 → K), c = mppCoeff p.1 p.2 := by
  constructor
  · intro hc
    refine ⟨mppCoords c, (mppCoeff_mppCoords h2 hc).symm, fun p hp ↦ ?_⟩
    rw [hp, mppCoords_mppCoeff h2]
  · rintro ⟨p, hp, -⟩
    exact hp ▸ mppCoeff_signed _ _

/-- **Functional form of the decomposition** (infinite field, `2 ≠ 0`): every
`(−++)`-signed residual is `mppEquation α τ` for exactly one `(α, τ)`. -/
theorem signed_mpp_residual_eq [Infinite K] (h2 : (2 : K) ≠ 0) {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) :
    ∃! p : (Fin 10 → K) × (Fin 3 → K), residual c = mppEquation p.1 p.2 := by
  have hinj : ∀ d : Coefficients (Fin 8) K, residual c = residual d → c = d := fun d h ↦
    polynomial_injective (MvPolynomial.funext fun x ↦ by rw [eval_polynomial, eval_polynomial, h])
  obtain ⟨p, hp, huniq⟩ := (signed_mpp_iff_coordinates h2 c).mp hc
  refine ⟨p, ?_, fun q hq ↦ huniq q (hinj _ ?_)⟩
  · funext f; rw [hp, residual_mppCoeff]
  · funext f; rw [hq, residual_mppCoeff]

/-! ## (E) First exclusion: degree two -/

/-- The degree-two member `Q₂ = e₂(f₁, f₂, f₃, f₇) − e₂(f₀, f₄, f₅, f₆)`. -/
def mppQ2 (f : Fin 8 → K) : K :=
  (f 1 * f 2 + f 1 * f 3 + f 1 * f 7 + f 2 * f 3 + f 2 * f 7 + f 3 * f 7) -
    (f 0 * f 4 + f 0 * f 5 + f 0 * f 6 + f 4 * f 5 + f 4 * f 6 + f 5 * f 6)

/-- `Q₂` is the `(−++)` member with `α₀₂ = 1` and all other coordinates zero. -/
theorem mppQ2_eq_mppEquation :
    (mppQ2 : (Fin 8 → K) → K) = mppEquation (Pi.single 1 1) 0 := by
  funext f
  simp [mppQ2, mppEquation, Pi.single_apply, mppPairs, mppEX, mppEY,
    esymm4, mppX, mppY]
  ring

theorem mppQ2_multiAffine : MultiAffine (mppQ2 (K := K)) := by
  intro f i y
  fin_cases i <;> simp [mppQ2, update] <;> ring

private theorem mppQ2_slope (a b c d e f g : K) :
    slope mppQ2 (face a b c d e f g) = b + c + d := by
  simp [slope, mppQ2, face, update]
  ring

private theorem mppQ2_solve (a b c d e f g : K) :
    solve mppQ2 (face a b c d e f g) =
      -(b * c + b * d + c * d - (a * e + a * f + a * g + e * f + e * g + f * g)) /
        (b + c + d) := by
  rw [solve, mppQ2_slope]
  congr 2
  simp [mppQ2, face, update]

/-- The exclusion datum `(x; x₁, x₂, x₃, x₄; x₁₂, …, x₃₄) = (0; 1, 1, 1, 2; 1, …, 1)`. -/
def mppQ2Coords : Fin 11 → K := ![0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1]

/-- At the exclusion datum (`2 ≠ 0`, `3 ≠ 0`) `Q₂` is eight-slope regular (slopes `3, 4, 4,
4` below and `3` above) and the tops of the faces shifted in directions `1` and `4` are
`−5/4 ≠ −7/4`. -/
theorem mppQ2_data (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (initialOfCoords (mppQ2Coords (K := K))).EightSlopeRegular mppQ2 ∧
      ¬ (initialOfCoords (mppQ2Coords (K := K))).Agree mppQ2 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have e3 : (1 : K) + 1 + 1 = 3 := by norm_num
  have e4 : (1 : K) + 1 + 2 = 4 := by norm_num
  have l123 : (initialOfCoords (mppQ2Coords (K := K))).x₁₂₃ mppQ2 = 0 := by
    simp [Initial.x₁₂₃, Initial.faceLower₁₂₃, initialOfCoords, mppQ2Coords, mppQ2_solve]
  have lw : ∀ ℓ : K, ℓ = -(1 * 1 + 1 * 2 + 1 * 2 - (0 * 1 + 0 * 1 + 0 * 1 + 1 * 1 + 1 * 1 + 1 * 1))
      / (1 + 1 + 2) → ℓ = -1 / 2 := by
    intro ℓ h; rw [h, e4]; field_simp; norm_num
  have l124 : (initialOfCoords (mppQ2Coords (K := K))).x₁₂₄ mppQ2 = -1 / 2 := by
    apply lw
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, initialOfCoords, mppQ2Coords, mppQ2_solve]
    simp
  have l134 : (initialOfCoords (mppQ2Coords (K := K))).x₁₃₄ mppQ2 = -1 / 2 := by
    apply lw
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, initialOfCoords, mppQ2Coords, mppQ2_solve]
    simp
  have l234 : (initialOfCoords (mppQ2Coords (K := K))).x₂₃₄ mppQ2 = -1 / 2 := by
    apply lw
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, initialOfCoords, mppQ2Coords, mppQ2_solve]
    simp
  have t1 : (initialOfCoords (mppQ2Coords (K := K))).top₁ mppQ2 = -5 / 4 := by
    simp only [Initial.top₁, Initial.faceUpper₁, l123, l124, l134, mppQ2_solve]
    simp [initialOfCoords, mppQ2Coords]
    rw [e3]; field_simp; norm_num
  have t4 : (initialOfCoords (mppQ2Coords (K := K))).top₄ mppQ2 = -7 / 4 := by
    simp only [Initial.top₄, Initial.faceUpper₄, l124, l134, l234, mppQ2_solve]
    simp [initialOfCoords, mppQ2Coords]
    rw [e3]; field_simp; norm_num
  refine ⟨?_, fun h ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, mppQ2_slope, initialOfCoords, mppQ2Coords] <;>
      simp only [e3, e4] <;> assumption
  · have h14 := h.2.2
    rw [t1, t4] at h14
    have h' : (-5 : K) / 4 * 4 = -7 / 4 * 4 := by rw [h14]
    rw [div_mul_cancel₀ _ h4, div_mul_cancel₀ _ h4] at h'
    exact h2 (by linear_combination h')

/-- **No nonzero multiple of `Q₂` agrees generically** (infinite field, `2 ≠ 0`, `3 ≠ 0`):
at the exclusion datum `mppQ2Coords` the cross polynomials would vanish
(`cross_eval_eq_zero_of_genericAgree`), forcing agreement at a regular point, but the tops
`−5/4` and `−7/4` differ. -/
theorem not_genericAgree_mppQ2 [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {l : K}
    (hl : l ≠ 0) : ¬ GenericAgree (fun f ↦ l * mppQ2 f) := by
  rw [genericAgree_smul_iff hl]
  intro h
  obtain ⟨hreg, hna⟩ := mppQ2_data h2 h3
  have hz := (eval_regPoly_ne_zero_iff mppQ2_multiAffine _).mpr hreg
  exact hna ((agree_iff_cross_eval mppQ2_multiAffine hz).mpr
    (cross_eval_eq_zero_of_genericAgree mppQ2_multiAffine h _))

end IntegrableSystems.CubeType
