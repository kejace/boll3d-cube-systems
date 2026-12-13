module

public import IntegrableSystems.Classification.CubeTypeN2HomQuadRed
public import IntegrableSystems.Classification.CubeTypeN2SquareBoll
public import IntegrableSystems.Classification.CubeTypeN2CACPairFree
public import IntegrableSystems.Classification.CubeTypeN2CACRecip
public import IntegrableSystems.Classification.CubeTypeN2MiddleConverse
public import IntegrableSystems.Classification.CubeTypeN2T1Close
public import IntegrableSystems.Classification.CubeTypeN2Linear
public import IntegrableSystems.BHCC.MultiaffineFactor
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# The homogeneous cubic rung on the squares: face reciprocity and cubic face forms

Blueprint chapter `Classification_CubeTypeN2HomCubic`.

* `faceRecip`, `recover_faceRecip`, `polyMA_faceRecip`, `vars_faceRecip_subset`,
  `faceRecip_faceRecip` (any field): the face reciprocal `∑_{S ⊆ U} R_S X^{U \ S}`, its
  coefficients, multi-affinity and involution.
* `sqQuadOne_faceRecip`, `sqQuadThree_faceRecip`, `genericAgree_faceRecip_one_iff`,
  `genericAgree_faceRecip_three_iff`: on the outer squares the face reciprocal is the common
  Möbius reciprocal of the face polynomial, so GA is invariant (`K` infinite, `R` irreducible
  with `vars R` the square).
* `midQ_faceRecip`, `vRecip`, `mul_vEv_inv`, `vBr_vRecip`, `eq_of_eq_of_ne_zero4`,
  `midNF_faceRecip`, `genericAgree_faceRecip_two`: on the middle square the reciprocal acts on
  the frame of the five normal forms `MidNF`; GA passes to the reciprocal (`K` algebraically
  closed, one direction).
* `sqIdx`, `sqEmb`, `faceVec`, `faceLin`, `faceCub`, `HomCubNF` and their basic lemmas: the
  linear and cubic face forms; `faceRecip_faceCub` (the cubic form is the reciprocal of the
  linear one), `irreducible_faceCub`, `ne_zero_of_irreducible_faceCub`,
  `genericAgree_faceLin_iff`, `genericAgree_faceCub_outer_iff`, `genericAgree_faceCub_mid`,
  `genericAgree_faceCub_mid_iff`. The blueprint's `principalSupport k.succ` (ill-typed:
  `Fin 4` vs `Fin 8`) is `principalSupport (sqIdx k)` with `sqIdx = ![1, 2, 3]`.
* `eq_faceCub_of_isHomogeneous`, `eq_zero_of_isHomogeneous_of_card_lt`,
  `genericAgree_iff_homCubNF`, `irreducible_genericAgree_iff_homCubNF`, `homCubNF_iff_param`,
  `genericAgree_faceCub_one`, `not_genericAgree_faceCub_two`: the classification.

Scope: over `K` algebraically closed, the irreducible multi-affine homogeneous cubic GA forms
whose variables are not all eight slots are exactly `κ · faceCub k (st, s, t, 1)`,
`κ, s, t ≠ 0`, on one of the three squares. Not claimed: the full-support (U₀) cubic stratum
(excluded by the explicit hypothesis `P.vars ≠ univ`), reducible cubic forms, a classification
modulo the declared relation (O2-E), N2/O2 completeness, or any BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — face reciprocity -/

section Recip

/-- **The face reciprocal** `∑_{S ⊆ U} R_S X^{U \ S}` of `R` on the slot set `U`.
Project-local. -/
def faceRecip (U : Finset (Fin 8)) (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  ∑ S ∈ U.powerset, C (Multiaffine.recover R S) * ∏ v ∈ U \ S, X v

/-- The face reciprocal as the multi-affine polynomial of a coefficient family. -/
private theorem nhc_faceRecip_eq (U : Finset (Fin 8)) (R : MvPolynomial (Fin 8) K) :
    faceRecip U R = Multiaffine.polynomial
      (fun T ↦ if T ⊆ U then Multiaffine.recover R (U \ T) else 0) := by
  unfold faceRecip Multiaffine.polynomial
  rw [← Finset.sum_subset (Finset.subset_univ U.powerset) (fun T _ hT ↦ by
    rw [mem_powerset] at hT
    simp [hT])]
  symm
  refine Finset.sum_nbij' (fun T ↦ U \ T) (fun S ↦ U \ S) ?_ ?_ ?_ ?_ ?_
  · intro T _
    simp
  · intro S _
    simp
  · intro T hT
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · intro T hT
    have hT' := mem_powerset.mp hT
    simp only [hT', ite_true, Finset.sdiff_sdiff_eq_self hT']

/-- **Coefficients of the face reciprocal**: `(faceRecip U R)_T = R_{U \ T}` for `T ⊆ U`, and
`0` otherwise. Project-local. -/
theorem recover_faceRecip (U : Finset (Fin 8)) (R : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) :
    Multiaffine.recover (faceRecip U R) T =
      if T ⊆ U then Multiaffine.recover R (U \ T) else 0 := by
  rw [nhc_faceRecip_eq, Multiaffine.recover_polynomial]

/-- **The face reciprocal is multi-affine.** Project-local. -/
theorem polyMA_faceRecip (U : Finset (Fin 8)) (R : MvPolynomial (Fin 8) K) :
    PolyMA (faceRecip U R) := by
  intro v
  rw [nhc_faceRecip_eq]
  exact Multiaffine.degreeOf_polynomial_le_one _ v

/-- A multi-affine polynomial whose coefficient family is supported on subsets of `U` has its
variables in `U`. -/
private theorem nhc_vars_polynomial_subset {c : Multiaffine.Coefficients (Fin 8) K}
    {U : Finset (Fin 8)} (hc : ∀ T, c T ≠ 0 → T ⊆ U) : (Multiaffine.polynomial c).vars ⊆ U := by
  intro v hv
  rw [mem_vars_iff_mem_support] at hv
  obtain ⟨d, hd, hvd⟩ := hv
  rw [mem_support_iff] at hd
  by_cases hsf : ∀ w, d w ≤ 1
  · rw [← Multiaffine.squarefreeExponent_support_eq d hsf,
      Multiaffine.coeff_polynomial_squarefree] at hd
    exact hc _ hd hvd
  · exact absurd (Multiaffine.coeff_polynomial_of_not_squarefree c d hsf) hd

/-- **The variables of the face reciprocal lie in `U`.** Project-local. -/
theorem vars_faceRecip_subset (U : Finset (Fin 8)) (R : MvPolynomial (Fin 8) K) :
    (faceRecip U R).vars ⊆ U := by
  rw [nhc_faceRecip_eq]
  refine nhc_vars_polynomial_subset fun T hT ↦ ?_
  by_contra h
  simp [h] at hT

/-- A coefficient of `R` outside the variable set vanishes. -/
private theorem nhc_recover_eq_zero {R : MvPolynomial (Fin 8) K} {U T : Finset (Fin 8)}
    (hU : R.vars ⊆ U) (hT : ¬ T ⊆ U) : Multiaffine.recover R T = 0 := by
  by_contra h
  apply hT
  intro v hv
  apply hU
  rw [mem_vars_iff_mem_support]
  exact ⟨_, mem_support_iff.mpr h, by rw [Multiaffine.squarefreeExponent_support]; exact hv⟩

/-- **The face reciprocal is an involution** on multi-affine `R` with `vars R ⊆ U`.
Project-local. -/
theorem faceRecip_faceRecip {U : Finset (Fin 8)} {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hU : R.vars ⊆ U) : faceRecip U (faceRecip U R) = R := by
  conv_rhs => rw [← Multiaffine.polynomial_recover R hR]
  rw [nhc_faceRecip_eq]
  congr 1
  funext T
  rw [recover_faceRecip]
  by_cases hT : T ⊆ U
  · simp only [hT, Finset.sdiff_subset, ite_true, Finset.sdiff_sdiff_eq_self hT]
  · simp only [hT, ite_false, nhc_recover_eq_zero hU hT]

/-! ### The outer squares -/

private theorem nhc_mapDomain_sfE {e : Fin 4 → Fin 8} (he : Injective e) (S : Finset (Fin 4)) :
    Finsupp.mapDomain e (Multiaffine.squarefreeExponent S) =
      Multiaffine.squarefreeExponent (S.image e) := by
  ext v
  by_cases hv : v ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hv
    rw [Finsupp.mapDomain_apply_of_injective he, Multiaffine.squarefreeExponent_apply,
      Multiaffine.squarefreeExponent_apply]
    simp [he.mem_finset_image]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hv, Multiaffine.squarefreeExponent_apply]
    simp only [mem_image]
    rw [ite_eq_right]
    rintro ⟨x, -, rfl⟩
    exact hv ⟨x, rfl⟩

private theorem nhc_recover_rename {e : Fin 4 → Fin 8} (he : Injective e)
    (p : MvPolynomial (Fin 4) K) (S : Finset (Fin 4)) :
    Multiaffine.recover (rename e p) (S.image e) = Multiaffine.recover p S := by
  simp only [Multiaffine.recover]
  rw [← nhc_mapDomain_sfE he, coeff_rename_mapDomain e he]

/-- The reciprocal pullback as a multi-affine polynomial with complemented coefficients
(copy of a private lemma of `CubeTypeN2CACRecip`). -/
private theorem nhc_mobPull4_recip_eq (q : MvPolynomial (Fin 4) K) :
    mobPull4 q 0 1 1 0 =
      Multiaffine.polynomial fun S ↦ q.coeff (Multiaffine.squarefreeExponent Sᶜ) := by
  simp only [mobPull4, quadPull, Multiaffine.polynomial, map_zero, map_one, zero_mul, zero_add,
    one_mul, add_zero, Finset.prod_const_one, mul_one]
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ compl_involutive) _ _ fun T ↦ by simp

private theorem nhc_sqOneEmb_injective : Injective (sqOneEmb : Fin 4 → Fin 8) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sqOneEmb]

private theorem nhc_sqThreeEmb_injective : Injective (sqThreeEmb : Fin 4 → Fin 8) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sqThreeEmb]

private theorem nhc_principalSupport_one :
    principalSupport 1 = (Finset.univ : Finset (Fin 4)).image sqOneEmb := by decide

private theorem nhc_principalSupport_three :
    principalSupport 3 = (Finset.univ : Finset (Fin 4)).image sqThreeEmb := by decide

private theorem nhc_recover_sqQuadOne {P : MvPolynomial (Fin 8) K}
    (hP : P.vars ⊆ principalSupport 1) (S : Finset (Fin 4)) :
    Multiaffine.recover (sqQuadOne P) S = Multiaffine.recover P (S.image sqOneEmb) := by
  conv_rhs => rw [← rename_sqQuadOne hP]
  rw [nhc_recover_rename nhc_sqOneEmb_injective]

private theorem nhc_recover_sqQuadThree {P : MvPolynomial (Fin 8) K}
    (hP : P.vars ⊆ principalSupport 3) (S : Finset (Fin 4)) :
    Multiaffine.recover (sqQuadThree P) S = Multiaffine.recover P (S.image sqThreeEmb) := by
  conv_rhs => rw [← rename_sqQuadThree hP]
  rw [nhc_recover_rename nhc_sqThreeEmb_injective]

/-- **On `{1, 4, 5, 7}` the face reciprocal is the common Möbius reciprocal** of the face
polynomial. Project-local. -/
theorem sqQuadOne_faceRecip {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 1) :
    sqQuadOne (faceRecip (principalSupport 1) R) = mobPull4 (sqQuadOne R) 0 1 1 0 := by
  have hP := vars_faceRecip_subset (principalSupport 1) R
  have hMA : ∀ i, (sqQuadOne (faceRecip (principalSupport 1) R)).degreeOf i ≤ 1 := fun i ↦ by
    rw [degreeOf_sqQuadOne hP]
    exact polyMA_faceRecip _ R _
  rw [← Multiaffine.polynomial_recover _ hMA, nhc_mobPull4_recip_eq]
  congr 1
  funext S
  change _ = Multiaffine.recover (sqQuadOne R) Sᶜ
  rw [nhc_recover_sqQuadOne hP, nhc_recover_sqQuadOne hR, recover_faceRecip,
    nhc_principalSupport_one, ite_eq_left (Finset.image_subset_image (Finset.subset_univ S)),
    ← Finset.image_sdiff _ _ nhc_sqOneEmb_injective, Finset.compl_eq_univ_sdiff]

/-- **On `{3, 5, 6, 7}` the face reciprocal is the common Möbius reciprocal** of the face
polynomial. Project-local. -/
theorem sqQuadThree_faceRecip {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 3) :
    sqQuadThree (faceRecip (principalSupport 3) R) = mobPull4 (sqQuadThree R) 0 1 1 0 := by
  have hP := vars_faceRecip_subset (principalSupport 3) R
  have hMA : ∀ i, (sqQuadThree (faceRecip (principalSupport 3) R)).degreeOf i ≤ 1 := fun i ↦ by
    rw [degreeOf_sqQuadThree hP]
    exact polyMA_faceRecip _ R _
  rw [← Multiaffine.polynomial_recover _ hMA, nhc_mobPull4_recip_eq]
  congr 1
  funext S
  change _ = Multiaffine.recover (sqQuadThree R) Sᶜ
  rw [nhc_recover_sqQuadThree hP, nhc_recover_sqQuadThree hR, recover_faceRecip,
    nhc_principalSupport_three, ite_eq_left (Finset.image_subset_image (Finset.subset_univ S)),
    ← Finset.image_sdiff _ _ nhc_sqThreeEmb_injective, Finset.compl_eq_univ_sdiff]

/-- **Face reciprocity on `{1, 4, 5, 7}`**: over an infinite field, for irreducible multi-affine
`R` with `vars R = {1, 4, 5, 7}`, `R` is GA iff its face reciprocal is. Project-local. -/
theorem genericAgree_faceRecip_one_iff [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hv : R.vars = principalSupport 1) :
    GenericAgree (evalP (faceRecip (principalSupport 1) R)) ↔ GenericAgree (evalP R) := by
  obtain ⟨hq, hqirr, hqv⟩ := cacInput_sqQuadOne hirr hR hv
  rw [genericAgree_iff_single_sqQuadOne (polyMA_faceRecip _ R) (vars_faceRecip_subset _ R),
    sqQuadOne_faceRecip hv.le, genericAgree_iff_single_sqQuadOne hR hv.le]
  exact single_mobPull4_consistent_iff_of_det hq hqirr hqv (by norm_num)

/-- **Face reciprocity on `{3, 5, 6, 7}`**: over an infinite field, for irreducible multi-affine
`R` with `vars R = {3, 5, 6, 7}`, `R` is GA iff its face reciprocal is. Project-local. -/
theorem genericAgree_faceRecip_three_iff [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hv : R.vars = principalSupport 3) :
    GenericAgree (evalP (faceRecip (principalSupport 3) R)) ↔ GenericAgree (evalP R) := by
  obtain ⟨hq, hqirr, hqv⟩ := cacInput_sqQuadThree hirr hR hv
  rw [genericAgree_iff_single_sqQuadThree (polyMA_faceRecip _ R) (vars_faceRecip_subset _ R),
    sqQuadThree_faceRecip hv.le, genericAgree_iff_single_sqQuadThree hR hv.le]
  exact single_mobPull4_consistent_iff_of_det hq hqirr hqv (by norm_num)

end Recip

/-! ## The middle square -/

section Middle

/-- **The face reciprocal on the middle square** inverts the four face values:
`midQ R* a b c d = a b c d · midQ R a⁻¹ b⁻¹ c⁻¹ d⁻¹` for nonzero `a, b, c, d`. Project-local. -/
theorem midQ_faceRecip {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hv : R.vars ⊆ principalSupport 2) {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    midQ (faceRecip (principalSupport 2) R) a b c d = a * b * c * d * midQ R a⁻¹ b⁻¹ c⁻¹ d⁻¹ := by
  set p : Fin 8 → K := ![0, 0, a, 0, b, 0, c, d] with hp
  have hp' : (![0, 0, a⁻¹, 0, b⁻¹, 0, c⁻¹, d⁻¹] : Fin 8 → K) = fun v ↦ (p v)⁻¹ := by
    funext v
    fin_cases v <;> simp [p]
  rw [midQ_eq, midQ_eq, hp']
  conv_rhs => rw [eq_sum_powerset_of_vars_subset hR hv]
  simp only [faceRecip, map_sum, map_mul, eval_C, eval_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS' := mem_powerset.mp hS
  have hU : ∏ v ∈ principalSupport 2, p v = a * b * c * d := by
    rw [show principalSupport 2 = ({2, 4, 6, 7} : Finset (Fin 8)) from rfl]
    simp [p, Finset.prod_insert]
    ring
  have hne : ∀ v ∈ principalSupport 2, p v ≠ 0 := by
    intro v hv
    fin_cases v <;> simp_all [principalSupport, p]
  have hSne : ∏ v ∈ S, p v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦ hne v (hS' hv)
  have hsd := Finset.prod_sdiff hS' (f := p)
  rw [Finset.prod_inv_distrib, ← hU, ← hsd]
  field_simp
  rfl

/-- **The reciprocal frame** `vRecip ℓ = (ℓ₁ - ℓ₀, ℓ₁)`. Project-local. -/
def vRecip (ℓ : Fin 2 → K) : Fin 2 → K := ![ℓ 1 - ℓ 0, ℓ 1]

/-- **Affine forms under `x ↦ 1/x`**: `x · ℓ̂(x⁻¹) = (vRecip ℓ)^(x)`. Project-local. -/
theorem mul_vEv_inv (ℓ : Fin 2 → K) {x : K} (hx : x ≠ 0) : x * vEv ℓ x⁻¹ = vEv (vRecip ℓ) x := by
  simp only [vEv, vRecip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-- **The bracket changes sign under the reciprocal frame.** Project-local. -/
theorem vBr_vRecip (ℓ n : Fin 2 → K) : vBr (vRecip ℓ) (vRecip n) = -vBr ℓ n := by
  simp only [vBr, vRecip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- An affine function of one variable agreeing with another off `0` agrees everywhere
(`K` infinite). -/
private theorem nhc_affine_ext [Infinite K] {f g : K → K}
    (hf : ∀ x, f x = f 0 + x * (f 1 - f 0)) (hg : ∀ x, g x = g 0 + x * (g 1 - g 0))
    (h : ∀ x, x ≠ 0 → f x = g x) : ∀ x, f x = g x := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have h1 := h 1 one_ne_zero
  have ht' := h t ht.1
  have h0 : f 0 = g 0 := by
    rw [hf t, hg t, h1] at ht'
    have hm : (f 0 - g 0) * (1 - t) = 0 := by linear_combination ht'
    rcases mul_eq_zero.mp hm with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h).symm ht.2
  intro x
  rw [hf x, hg x, h0, h1]

/-- **Extension from nonzero points**: over an infinite field, two functions of four arguments,
affine in each argument, that agree whenever all four arguments are nonzero agree everywhere.
Slotwise affinity is stated as interpolation through the values at `0` and `1`. Project-local. -/
theorem eq_of_eq_of_ne_zero4 [Infinite K] {F G : K → K → K → K → K}
    (hF₀ : ∀ a b c d, F a b c d = F 0 b c d + a * (F 1 b c d - F 0 b c d))
    (hF₁ : ∀ a b c d, F a b c d = F a 0 c d + b * (F a 1 c d - F a 0 c d))
    (hF₂ : ∀ a b c d, F a b c d = F a b 0 d + c * (F a b 1 d - F a b 0 d))
    (hF₃ : ∀ a b c d, F a b c d = F a b c 0 + d * (F a b c 1 - F a b c 0))
    (hG₀ : ∀ a b c d, G a b c d = G 0 b c d + a * (G 1 b c d - G 0 b c d))
    (hG₁ : ∀ a b c d, G a b c d = G a 0 c d + b * (G a 1 c d - G a 0 c d))
    (hG₂ : ∀ a b c d, G a b c d = G a b 0 d + c * (G a b 1 d - G a b 0 d))
    (hG₃ : ∀ a b c d, G a b c d = G a b c 0 + d * (G a b c 1 - G a b c 0))
    (h : ∀ a b c d, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → F a b c d = G a b c d) :
    ∀ a b c d, F a b c d = G a b c d := by
  have s1 : ∀ b c d, b ≠ 0 → c ≠ 0 → d ≠ 0 → ∀ a, F a b c d = G a b c d :=
    fun b c d hb hc hd ↦ nhc_affine_ext (f := fun a ↦ F a b c d) (g := fun a ↦ G a b c d)
      (fun a ↦ hF₀ a b c d) (fun a ↦ hG₀ a b c d) fun a ha ↦ h a b c d ha hb hc hd
  have s2 : ∀ c d, c ≠ 0 → d ≠ 0 → ∀ a b, F a b c d = G a b c d :=
    fun c d hc hd a ↦ nhc_affine_ext (f := fun b ↦ F a b c d) (g := fun b ↦ G a b c d)
      (fun b ↦ hF₁ a b c d) (fun b ↦ hG₁ a b c d) fun b hb ↦ s1 b c d hb hc hd a
  have s3 : ∀ d, d ≠ 0 → ∀ a b c, F a b c d = G a b c d :=
    fun d hd a b ↦ nhc_affine_ext (f := fun c ↦ F a b c d) (g := fun c ↦ G a b c d)
      (fun c ↦ hF₂ a b c d) (fun c ↦ hG₂ a b c d) fun c hc ↦ s2 c d hc hd a b
  exact fun a b c ↦ nhc_affine_ext (f := fun d ↦ F a b c d) (g := fun d ↦ G a b c d)
    (fun d ↦ hF₃ a b c d) (fun d ↦ hG₃ a b c d) fun d hd ↦ s3 d hd a b c

/-- Transfer of a slotwise-affine description of `midQ R` to the face reciprocal. -/
private theorem nhc_midQ_transfer [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hv : R.vars ⊆ principalSupport 2) {G G' : K → K → K → K → K}
    (hq : ∀ a b c d, midQ R a b c d = G a b c d)
    (hG₀ : ∀ a b c d, G' a b c d = G' 0 b c d + a * (G' 1 b c d - G' 0 b c d))
    (hG₁ : ∀ a b c d, G' a b c d = G' a 0 c d + b * (G' a 1 c d - G' a 0 c d))
    (hG₂ : ∀ a b c d, G' a b c d = G' a b 0 d + c * (G' a b 1 d - G' a b 0 d))
    (hG₃ : ∀ a b c d, G' a b c d = G' a b c 0 + d * (G' a b c 1 - G' a b c 0))
    (hGG : ∀ a b c d, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      a * b * c * d * G a⁻¹ b⁻¹ c⁻¹ d⁻¹ = G' a b c d) :
    ∀ a b c d, midQ (faceRecip (principalSupport 2) R) a b c d = G' a b c d := by
  have hR' := polyMA_faceRecip (principalSupport 2) R
  refine eq_of_eq_of_ne_zero4 (midQ_affine₁ hR') (midQ_affine₂ hR') (midQ_affine₃ hR')
    (midQ_affine₄ hR') hG₀ hG₁ hG₂ hG₃ fun a b c d ha hb hc hd ↦ ?_
  rw [midQ_faceRecip hR hv ha hb hc hd, hq, hGG a b c d ha hb hc hd]

/-- **The five middle normal forms are stable under the face reciprocal** (`K` infinite), with
frame `(vRecip ℓ, vRecip n)` and the same alternative and constants. Project-local. -/
theorem midNF_faceRecip [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hv : R.vars ⊆ principalSupport 2) (h : MidNF R) :
    MidNF (faceRecip (principalSupport 2) R) := by
  obtain ⟨ℓ, n, hbr, h1 | h2 | h3 | h4 | h5⟩ := h
  all_goals refine ⟨vRecip ℓ, vRecip n, by rw [vBr_vRecip]; exact neg_ne_zero.mpr hbr, ?_⟩
  · obtain ⟨A, B, hA, hB, hq⟩ := h1
    refine Or.inl ⟨A, B, hA, hB, nhc_midQ_transfer hR hv hq ?_ ?_ ?_ ?_ ?_⟩
    all_goals first
      | (intro a b c d ha hb hc hd
         simp only [← mul_vEv_inv ℓ ha, ← mul_vEv_inv n ha, ← mul_vEv_inv ℓ hb,
           ← mul_vEv_inv n hb, ← mul_vEv_inv ℓ hc, ← mul_vEv_inv n hc, ← mul_vEv_inv ℓ hd,
           ← mul_vEv_inv n hd]
         ring)
      | (intro a b c d
         simp only [vEv]
         ring)
  · obtain ⟨A, B, hA, hB, hq⟩ := h2
    refine Or.inr (Or.inl ⟨A, B, hA, hB, nhc_midQ_transfer hR hv hq ?_ ?_ ?_ ?_ ?_⟩)
    all_goals first
      | (intro a b c d ha hb hc hd
         simp only [← mul_vEv_inv ℓ ha, ← mul_vEv_inv n ha, ← mul_vEv_inv ℓ hb,
           ← mul_vEv_inv n hb, ← mul_vEv_inv ℓ hc, ← mul_vEv_inv n hc, ← mul_vEv_inv ℓ hd,
           ← mul_vEv_inv n hd]
         ring)
      | (intro a b c d
         simp only [vEv]
         ring)
  · obtain ⟨A, B, hA, hB, hq⟩ := h3
    refine Or.inr (Or.inr (Or.inl ⟨A, B, hA, hB, nhc_midQ_transfer hR hv hq ?_ ?_ ?_ ?_ ?_⟩))
    all_goals first
      | (intro a b c d ha hb hc hd
         simp only [← mul_vEv_inv ℓ ha, ← mul_vEv_inv n ha, ← mul_vEv_inv ℓ hb,
           ← mul_vEv_inv n hb, ← mul_vEv_inv ℓ hc, ← mul_vEv_inv n hc, ← mul_vEv_inv ℓ hd,
           ← mul_vEv_inv n hd]
         ring)
      | (intro a b c d
         simp only [vEv]
         ring)
  · obtain ⟨A, B, hA, hB, hq⟩ := h4
    refine Or.inr (Or.inr (Or.inr (Or.inl
      ⟨A, B, hA, hB, nhc_midQ_transfer hR hv hq ?_ ?_ ?_ ?_ ?_⟩)))
    all_goals first
      | (intro a b c d ha hb hc hd
         simp only [← mul_vEv_inv ℓ ha, ← mul_vEv_inv n ha, ← mul_vEv_inv ℓ hb,
           ← mul_vEv_inv n hb, ← mul_vEv_inv ℓ hc, ← mul_vEv_inv n hc, ← mul_vEv_inv ℓ hd,
           ← mul_vEv_inv n hd]
         ring)
      | (intro a b c d
         simp only [vEv]
         ring)
  · obtain ⟨γ, la, lb, lc, ld, ha0, hb0, hc0, hd0, hl, hq⟩ := h5
    refine Or.inr (Or.inr (Or.inr (Or.inr
      ⟨γ, la, lb, lc, ld, ha0, hb0, hc0, hd0, hl, nhc_midQ_transfer hR hv hq ?_ ?_ ?_ ?_ ?_⟩)))
    all_goals first
      | (intro a b c d ha hb hc hd
         simp only [← mul_vEv_inv ℓ ha, ← mul_vEv_inv n ha, ← mul_vEv_inv ℓ hb,
           ← mul_vEv_inv n hb, ← mul_vEv_inv ℓ hc, ← mul_vEv_inv n hc, ← mul_vEv_inv ℓ hd,
           ← mul_vEv_inv n hd]
         ring)
      | (intro a b c d
         simp only [vEv]
         ring)

/-- **Face reciprocity on the middle square** (one direction): over an algebraically closed
field, if an irreducible multi-affine `R` with `vars R = {2, 4, 6, 7}` is GA, so is its face
reciprocal. Project-local. -/
theorem genericAgree_faceRecip_two [IsAlgClosed K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hv : R.vars = principalSupport 2)
    (h : GenericAgree (evalP R)) : GenericAgree (evalP (faceRecip (principalSupport 2) R)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  exact genericAgree_of_midNF (polyMA_faceRecip _ R) (vars_faceRecip_subset _ R)
    (midNF_faceRecip hR hv.le (midNF_of_genericAgree hirr hR hv h))

end Middle

/-! ## Cubic and linear face forms -/

section Forms

/-- The vertex `k + 1 ∈ {1, 2, 3}` of the square `U_{k+1}`, as a slot of `Fin 8` (the blueprint's
`principalSupport (k + 1)`). Project-local. -/
def sqIdx : Fin 3 → Fin 8 := ![1, 2, 3]

/-- The square `U_{k+1}` listed as (vertex, neighbour, neighbour, `x₁₂₃`). Project-local. -/
def sqEmb : Fin 3 → Fin 4 → Fin 8 := ![![1, 4, 5, 7], ![2, 4, 6, 7], ![3, 5, 6, 7]]

/-- The coefficient vector `∑ᵢ rᵢ e_{sqEmb k i}` of the linear face form. Project-local. -/
def faceVec (k : Fin 3) (r : Fin 4 → K) : Fin 8 → K :=
  ![![0, r 0, 0, 0, r 1, r 2, 0, r 3], ![0, 0, r 0, 0, r 1, 0, r 2, r 3],
    ![0, 0, 0, r 0, 0, r 1, r 2, r 3]] k

/-- **The linear face form** `∑ᵢ rᵢ X_{eᵢ}` on the square `U_{k+1}`. Project-local. -/
def faceLin (k : Fin 3) (r : Fin 4 → K) : MvPolynomial (Fin 8) K := linPoly (faceVec k r)

/-- **The cubic face form** `∑ᵢ rᵢ ∏_{j ≠ i} X_{eⱼ}` on the square `U_{k+1}`. Project-local. -/
def faceCub (k : Fin 3) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, X (sqEmb k j)

/-- **The homogeneous cubic normal form**: a cubic face form with nonzero coefficients and
`r₀ r₃ = r₁ r₂`. Project-local. -/
def HomCubNF (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (k : Fin 3) (r : Fin 4 → K), (∀ i, r i ≠ 0) ∧ r 0 * r 3 = r 1 * r 2 ∧ P = faceCub k r

/-- **The square as the image of its listing**: `U_{k+1} = image (sqEmb k)`. Project-local. -/
theorem principalSupport_succ (k : Fin 3) :
    principalSupport (sqIdx k) = Finset.univ.image (sqEmb k) := by
  fin_cases k <;> decide

private theorem nhc_sqEmb_injective (k : Fin 3) : Injective (sqEmb k) := by
  fin_cases k <;> decide

/-- The support `U \ {eᵢ}` of the `i`-th monomial of the cubic face form. -/
private def nhc_cubSet (k : Fin 3) (i : Fin 4) : Finset (Fin 8) :=
  (Finset.univ.erase i).image (sqEmb k)

private theorem nhc_mem_cubSet {k : Fin 3} {i j : Fin 4} :
    sqEmb k j ∈ nhc_cubSet k i ↔ j ≠ i := by
  rw [nhc_cubSet, (nhc_sqEmb_injective k).mem_finset_image, mem_erase]
  simp

private theorem nhc_cubSet_injective (k : Fin 3) : Injective (nhc_cubSet k) := by
  intro i i' h
  by_contra hne
  have hm : sqEmb k i ∈ nhc_cubSet k i' := nhc_mem_cubSet.mpr hne
  rw [← h, nhc_mem_cubSet] at hm
  exact hm rfl

private theorem nhc_single_injective (k : Fin 3) :
    Injective (fun i ↦ ({sqEmb k i} : Finset (Fin 8))) := by
  intro i i' h
  exact nhc_sqEmb_injective k (Finset.singleton_injective h)

private theorem nhc_faceCub_eq (k : Fin 3) (r : Fin 4 → K) :
    faceCub k r = ∑ i, C (r i) * ∏ v ∈ nhc_cubSet k i, X v := by
  simp only [faceCub, nhc_cubSet]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_image fun x _ y _ h ↦ nhc_sqEmb_injective k h]

private theorem nhc_linSum_eq (k : Fin 3) (r : Fin 4 → K) :
    ∑ i, C (r i) * X (sqEmb k i) =
      ∑ i, C (r i) * ∏ v ∈ ({sqEmb k i} : Finset (Fin 8)), (X v : MvPolynomial (Fin 8) K) := by
  simp

private theorem nhc_faceLin_eq (k : Fin 3) (r : Fin 4 → K) :
    faceLin k r = ∑ i, C (r i) * X (sqEmb k i) := by
  fin_cases k <;>
    simp [faceLin, linPoly, faceVec, sqEmb, Fin.sum_univ_eight, Fin.sum_univ_four]

private theorem nhc_faceVec_sqEmb (k : Fin 3) (r : Fin 4 → K) (i : Fin 4) :
    faceVec k r (sqEmb k i) = r i := by
  fin_cases k <;> fin_cases i <;> rfl

private theorem nhc_coeff_sum (r : Fin 4 → K) (T : Fin 4 → Finset (Fin 8)) (d : Fin 8 →₀ ℕ) :
    (∑ i, C (r i) * ∏ v ∈ T i, X v).coeff d =
      ∑ i, if Multiaffine.squarefreeExponent (T i) = d then r i else 0 := by
  simp only [coeff_sum, Multiaffine.prod_X_eq_monomial, coeff_C_mul, coeff_monomial, mul_ite,
    mul_one, mul_zero]

private theorem nhc_coeff_sum_self {T : Fin 4 → Finset (Fin 8)} (hT : Injective T)
    (r : Fin 4 → K) (i : Fin 4) :
    (∑ i, C (r i) * ∏ v ∈ T i, X v).coeff (Multiaffine.squarefreeExponent (T i)) = r i := by
  rw [nhc_coeff_sum]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff, hT.eq_iff]
  simp

private theorem nhc_vars_sum {T : Fin 4 → Finset (Fin 8)} (hT : Injective T) {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) : (∑ i, C (r i) * ∏ v ∈ T i, X v).vars = Finset.univ.biUnion T := by
  ext v
  rw [mem_vars_iff_mem_support, mem_biUnion]
  constructor
  · rintro ⟨d, hd, hv⟩
    rw [mem_support_iff, nhc_coeff_sum] at hd
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hdi : Multiaffine.squarefreeExponent (T i) = d := by
      by_contra h
      simp [h] at hi
    subst hdi
    rw [Multiaffine.squarefreeExponent_support] at hv
    exact ⟨i, mem_univ _, hv⟩
  · rintro ⟨i, -, hv⟩
    exact ⟨_, mem_support_iff.mpr (by rw [nhc_coeff_sum_self hT]; exact hr i),
      by rw [Multiaffine.squarefreeExponent_support]; exact hv⟩

private theorem nhc_faceRecip_sum (U : Finset (Fin 8)) {T : Fin 4 → Finset (Fin 8)}
    (hT : ∀ i, T i ⊆ U) (r : Fin 4 → K) :
    faceRecip U (∑ i, C (r i) * ∏ v ∈ T i, X v) = ∑ i, C (r i) * ∏ v ∈ U \ T i, X v := by
  have hrec : ∀ S, Multiaffine.recover (∑ i, C (r i) * ∏ v ∈ T i, X v) S =
      ∑ i, if T i = S then r i else 0 := fun S ↦ by
    rw [Multiaffine.recover, nhc_coeff_sum]
    simp only [Multiaffine.squarefreeExponent_injective.eq_iff]
  simp only [faceRecip, hrec, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ∀ S, C (if T i = S then r i else 0) * ∏ v ∈ U \ S, (X v : MvPolynomial (Fin 8) K) =
      if T i = S then C (r i) * ∏ v ∈ U \ T i, X v else 0 := fun S ↦ by
    split_ifs with hS
    · rw [hS]
    · simp
  simp only [h]
  rw [Finset.sum_ite_eq]
  simp [hT i]

private theorem nhc_sdiff_cubSet (k : Fin 3) (i : Fin 4) :
    principalSupport (sqIdx k) \ nhc_cubSet k i = {sqEmb k i} := by
  fin_cases k <;> fin_cases i <;> decide

private theorem nhc_sdiff_single (k : Fin 3) (i : Fin 4) :
    principalSupport (sqIdx k) \ {sqEmb k i} = nhc_cubSet k i := by
  fin_cases k <;> fin_cases i <;> decide

private theorem nhc_cubSet_subset (k : Fin 3) (i : Fin 4) :
    nhc_cubSet k i ⊆ principalSupport (sqIdx k) := by
  fin_cases k <;> fin_cases i <;> decide

private theorem nhc_single_subset (k : Fin 3) (i : Fin 4) :
    ({sqEmb k i} : Finset (Fin 8)) ⊆ principalSupport (sqIdx k) := by
  fin_cases k <;> fin_cases i <;> decide

/-- **The face reciprocal of the cubic face form is the linear face form.** Project-local. -/
theorem faceRecip_faceCub (k : Fin 3) (r : Fin 4 → K) :
    faceRecip (principalSupport (sqIdx k)) (faceCub k r) = faceLin k r := by
  rw [nhc_faceCub_eq, nhc_faceRecip_sum _ (nhc_cubSet_subset k), nhc_faceLin_eq]
  simp [nhc_sdiff_cubSet]

private theorem nhc_faceCub_eq_recip (k : Fin 3) (r : Fin 4 → K) :
    faceCub k r = faceRecip (principalSupport (sqIdx k)) (faceLin k r) := by
  rw [nhc_faceLin_eq, nhc_linSum_eq, nhc_faceRecip_sum _ (nhc_single_subset k), nhc_faceCub_eq]
  simp [nhc_sdiff_single]

/-- **The cubic face form is multi-affine.** Project-local. -/
theorem polyMA_faceCub (k : Fin 3) (r : Fin 4 → K) : PolyMA (faceCub k r) := by
  rw [nhc_faceCub_eq_recip]
  exact polyMA_faceRecip _ _

/-- **The cubic face form is homogeneous of degree three.** Project-local. -/
theorem isHomogeneous_faceCub (k : Fin 3) (r : Fin 4 → K) : (faceCub k r).IsHomogeneous 3 := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have h := IsHomogeneous.prod (Finset.univ.erase i) (fun j ↦ (X (sqEmb k j) :
    MvPolynomial (Fin 8) K)) (fun _ ↦ 1) fun j _ ↦ isHomogeneous_X K _
  have hc : ∑ j ∈ Finset.univ.erase i, (fun _ ↦ 1) j = 3 := by
    simp [Finset.card_erase_of_mem]
  rw [hc] at h
  exact h.C_mul _

/-- **Variables of the cubic face form**: with nonzero coefficients, the whole square.
Project-local. -/
theorem vars_faceCub {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    (faceCub k r).vars = principalSupport (sqIdx k) := by
  rw [nhc_faceCub_eq, nhc_vars_sum (nhc_cubSet_injective k) hr]
  fin_cases k <;> decide

private theorem nhc_faceCub_expand (k : Fin 3) (r : Fin 4 → K) :
    faceCub k r =
      C (r 0) * (X (sqEmb k 1) * X (sqEmb k 2) * X (sqEmb k 3)) +
      C (r 1) * (X (sqEmb k 0) * X (sqEmb k 2) * X (sqEmb k 3)) +
      C (r 2) * (X (sqEmb k 0) * X (sqEmb k 1) * X (sqEmb k 3)) +
      C (r 3) * (X (sqEmb k 0) * X (sqEmb k 1) * X (sqEmb k 2)) := by
  rw [faceCub, Fin.sum_univ_four,
    show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
    show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
    show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
  simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    Finset.prod_singleton]
  ring

private theorem nhc_not_isUnit_of_totalDegree_ne_zero {F : MvPolynomial (Fin 8) K}
    (h : F.totalDegree ≠ 0) : ¬ IsUnit F := by
  intro hu
  obtain ⟨r, -, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  exact h (totalDegree_C r)

/-- **The cubic face forms with nonzero coefficients are irreducible** (any field; finite factor
test `BHCC.irreducible_iff_not_splitRankOne`). Project-local. -/
theorem irreducible_faceCub {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    Irreducible (faceCub k r) := by
  have hinj := nhc_cubSet_injective k
  have hf0 : faceCub k r ≠ 0 := fun h ↦ hr 0 (by
    have h0 := nhc_coeff_sum_self hinj r 0
    rw [← nhc_faceCub_eq, h] at h0
    simpa using h0.symm)
  have hdeg : (faceCub k r).totalDegree = 3 := (isHomogeneous_faceCub k r).totalDegree hf0
  have hu : ¬ IsUnit (faceCub k r) := nhc_not_isUnit_of_totalDegree_ne_zero (by omega)
  rw [BHCC.irreducible_iff_not_splitRankOne hf0 hu (polyMA_faceCub k r), vars_faceCub hr]
  intro A hA hAne hAU hsr
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨y, hyU, hyA⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hA hAU)
  rw [principalSupport_succ, mem_image] at hyU
  obtain ⟨l, -, rfl⟩ := hyU
  have hxU := hA hx
  rw [principalSupport_succ, mem_image] at hxU
  obtain ⟨j, -, rfl⟩ := hxU
  rw [nhc_faceCub_eq] at hsr
  have h := hsr (Multiaffine.squarefreeExponent (nhc_cubSet k j))
    (Multiaffine.squarefreeExponent (nhc_cubSet k l))
  rw [nhc_coeff_sum_self hinj, nhc_coeff_sum_self hinj] at h
  have hmix : (∑ i, C (r i) * ∏ v ∈ nhc_cubSet k i, X v).coeff
      ((Multiaffine.squarefreeExponent (nhc_cubSet k j)).filter (· ∈ A) +
        (Multiaffine.squarefreeExponent (nhc_cubSet k l)).filter (· ∉ A)) = 0 := by
    rw [nhc_coeff_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
    intro hi
    have h1 := congrArg (· (sqEmb k j)) hi
    have h2 := congrArg (· (sqEmb k l)) hi
    simp only [Finsupp.add_apply, Finsupp.filter_apply, Multiaffine.squarefreeExponent_apply,
      nhc_mem_cubSet, hx, hyA] at h1 h2
    simp at h1 h2
    subst h1
    exact hyA (h2 ▸ hx)
  rw [hmix, zero_mul] at h
  exact mul_ne_zero (hr j) (hr l) h

/-- **Conversely, an irreducible cubic face form has nonzero coefficients.** Project-local. -/
theorem ne_zero_of_irreducible_faceCub {k : Fin 3} {r : Fin 4 → K}
    (h : Irreducible (faceCub k r)) (i : Fin 4) : r i ≠ 0 := by
  intro h0
  have hexp := nhc_faceCub_expand k r
  obtain ⟨g, hg⟩ : ∃ g, faceCub k r = X (sqEmb k i) * g := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨C (r 1) * (X (sqEmb k 2) * X (sqEmb k 3)) + C (r 2) * (X (sqEmb k 1) *
        X (sqEmb k 3)) + C (r 3) * (X (sqEmb k 1) * X (sqEmb k 2)), by
          rw [hexp, h0, map_zero]; ring⟩
    · exact ⟨C (r 0) * (X (sqEmb k 2) * X (sqEmb k 3)) + C (r 2) * (X (sqEmb k 0) *
        X (sqEmb k 3)) + C (r 3) * (X (sqEmb k 0) * X (sqEmb k 2)), by
          rw [hexp, h0, map_zero]; ring⟩
    · exact ⟨C (r 0) * (X (sqEmb k 1) * X (sqEmb k 3)) + C (r 1) * (X (sqEmb k 0) *
        X (sqEmb k 3)) + C (r 3) * (X (sqEmb k 0) * X (sqEmb k 1)), by
          rw [hexp, h0, map_zero]; ring⟩
    · exact ⟨C (r 0) * (X (sqEmb k 1) * X (sqEmb k 2)) + C (r 1) * (X (sqEmb k 0) *
        X (sqEmb k 2)) + C (r 2) * (X (sqEmb k 0) * X (sqEmb k 1)), by
          rw [hexp, h0, map_zero]; ring⟩
  have hdeg : (faceCub k r).totalDegree = 3 := (isHomogeneous_faceCub k r).totalDegree h.ne_zero
  rcases h.isUnit_or_isUnit hg with hX | hgu
  · exact nhc_not_isUnit_of_totalDegree_ne_zero (by rw [totalDegree_X]; omega) hX
  · obtain ⟨c, -, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hgu
    have hle : (faceCub k r).totalDegree ≤ 1 := by
      rw [hg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_C]
    omega

/-- **GA of the linear face forms** (`K` infinite): `r₃ ≠ 0` and `r₀ r₃ = r₁ r₂`.
Project-local. -/
theorem genericAgree_faceLin_iff [Infinite K] (k : Fin 3) (r : Fin 4 → K) :
    GenericAgree (evalP (faceLin k r)) ↔ r 3 ≠ 0 ∧ r 0 * r 3 = r 1 * r 2 := by
  rw [faceLin, evalP_linPoly, genericAgree_linear_iff]
  fin_cases k <;> simp [faceVec, RankOne]

/-- **The linear face forms with nonzero coefficients are irreducible** (any field).
Project-local. -/
theorem irreducible_faceLin {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    Irreducible (faceLin k r) := by
  have hc : (faceLin k r).coeff (Finsupp.single (sqEmb k 0) 1) = r 0 := by
    rw [faceLin, coeff_linPoly, nhc_faceVec_sqEmb]
  have hne : faceLin k r ≠ 0 := fun h ↦ hr 0 (by rw [← hc, h]; simp)
  have hh : (faceLin k r).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X _ s
  refine irreducible_of_totalDegree_eq_one (hh.totalDegree hne) fun x hx ↦ ?_
  have hx0 := hx (Finsupp.single (sqEmb k 0) 1)
  rw [hc] at hx0
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ hr 0 ?_
  rw [h0, zero_dvd_iff] at hx0
  exact hx0

/-- **Variables of the linear face form**: with nonzero coefficients, the whole square.
Project-local. -/
theorem vars_faceLin {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    (faceLin k r).vars = principalSupport (sqIdx k) := by
  rw [nhc_faceLin_eq, nhc_linSum_eq, nhc_vars_sum (nhc_single_injective k) hr]
  fin_cases k <;> decide

/-- **GA of the cubic face forms on the outer squares** (`K` infinite, nonzero coefficients):
`r₀ r₃ = r₁ r₂`. Project-local. -/
theorem genericAgree_faceCub_outer_iff [Infinite K] {k : Fin 3} (hk : k = 0 ∨ k = 2)
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    GenericAgree (evalP (faceCub k r)) ↔ r 0 * r 3 = r 1 * r 2 := by
  have hirr := irreducible_faceCub (k := k) hr
  have hMA := polyMA_faceCub k r
  have hv := vars_faceCub (k := k) hr
  have hrec := faceRecip_faceCub k r
  rcases hk with rfl | rfl
  · rw [← genericAgree_faceRecip_one_iff hirr hMA hv]
    change GenericAgree (evalP (faceRecip (principalSupport (sqIdx 0)) _)) ↔ _
    rw [hrec, genericAgree_faceLin_iff]
    simp [hr 3]
  · rw [← genericAgree_faceRecip_three_iff hirr hMA hv]
    change GenericAgree (evalP (faceRecip (principalSupport (sqIdx 2)) _)) ↔ _
    rw [hrec, genericAgree_faceLin_iff]
    simp [hr 3]

/-- **The middle cubic face forms with `r₀ r₃ = r₁ r₂` are GA** (`K` infinite): the fifth
middle normal form with `ℓ = (1, 1)`, `n = (0, 1)`, `γ = 0`. Project-local. -/
theorem genericAgree_faceCub_mid [Infinite K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (h : r 0 * r 3 = r 1 * r 2) : GenericAgree (evalP (faceCub 1 r)) := by
  refine genericAgree_of_midNF (polyMA_faceCub 1 r) (vars_faceCub (k := 1) hr).le
    ⟨![1, 1], ![0, 1], by simp [vBr], Or.inr (Or.inr (Or.inr (Or.inr
      ⟨0, r 0, r 1, r 2, r 3, hr 0, hr 1, hr 2, hr 3, h, fun a b c d ↦ ?_⟩)))⟩
  rw [midQ_eq, nhc_faceCub_expand]
  simp [sqEmb, vEv]

/-- **GA of the middle cubic face forms** (`K` algebraically closed, nonzero coefficients):
`r₀ r₃ = r₁ r₂`. Project-local. -/
theorem genericAgree_faceCub_mid_iff [IsAlgClosed K] {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    GenericAgree (evalP (faceCub 1 r)) ↔ r 0 * r 3 = r 1 * r 2 := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine ⟨fun hG ↦ ?_, genericAgree_faceCub_mid hr⟩
  have h := genericAgree_faceRecip_two (irreducible_faceCub hr) (polyMA_faceCub 1 r)
    (vars_faceCub (k := 1) hr) hG
  have hrec := faceRecip_faceCub 1 r
  change faceRecip (principalSupport 2) _ = _ at hrec
  rw [hrec] at h
  exact ((genericAgree_faceLin_iff 1 r).mp h).2

end Forms

/-! ## The classification on the squares -/

section Main

private theorem nhc_degree_sfE (S : Finset (Fin 8)) :
    (Multiaffine.squarefreeExponent S).degree = S.card := by
  rw [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Multiaffine.squarefreeExponent_apply, ite_eq_left hv]

private theorem nhc_erase_eq_cubSet (k : Fin 3) (i : Fin 4) :
    (principalSupport (sqIdx k)).erase (sqEmb k i) = nhc_cubSet k i := by
  rw [← Finset.sdiff_singleton_eq_erase, nhc_sdiff_single]

private theorem nhc_card_three (k : Fin 3) :
    ∀ T ∈ (principalSupport (sqIdx k)).powerset, T.card = 3 → ∃ j, T = nhc_cubSet k j := by
  intro T hT hc
  have hTU := mem_powerset.mp hT
  have hU : (principalSupport (sqIdx k)).card = 4 := by fin_cases k <;> rfl
  have h1 : (principalSupport (sqIdx k) \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hTU, hU, hc]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  have hxU : x ∈ principalSupport (sqIdx k) := (Finset.mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
  rw [principalSupport_succ, mem_image] at hxU
  obtain ⟨j, -, rfl⟩ := hxU
  refine ⟨j, ?_⟩
  rw [← nhc_erase_eq_cubSet, ← Finset.sdiff_singleton_eq_erase, ← hx,
    Finset.sdiff_sdiff_eq_self hTU]

/-- **Homogeneous cubics on a square** are cubic face forms, with coefficients
`rᵢ = R_{U \ {eᵢ}}`. Project-local. -/
theorem eq_faceCub_of_isHomogeneous {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hh : R.IsHomogeneous 3) (k : Fin 3) (hv : R.vars ⊆ principalSupport (sqIdx k)) :
    R = faceCub k (fun i ↦ Multiaffine.recover R ((principalSupport (sqIdx k)).erase (sqEmb k i))) := by
  calc R = Multiaffine.polynomial (Multiaffine.recover R) :=
        (Multiaffine.polynomial_recover R hR).symm
    _ = Multiaffine.polynomial (Multiaffine.recover (faceCub k (fun i ↦
          Multiaffine.recover R ((principalSupport (sqIdx k)).erase (sqEmb k i))))) := by
        congr 1
        funext T
        rw [nhc_faceCub_eq]
        simp only [Multiaffine.recover]
        rw [nhc_coeff_sum]
        simp only [Multiaffine.squarefreeExponent_injective.eq_iff, nhc_erase_eq_cubSet]
        by_cases hT : ∃ j, T = nhc_cubSet k j
        · obtain ⟨j, rfl⟩ := hT
          simp only [(nhc_cubSet_injective k).eq_iff]
          simp
        · push Not at hT
          rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ absurd h.symm (hT i)]
          by_cases hTU : T ⊆ principalSupport (sqIdx k)
          · have hc : T.card ≠ 3 := fun hc ↦ by
              obtain ⟨j, hj⟩ := nhc_card_three k T (mem_powerset.mpr hTU) hc
              exact hT j hj
            exact hh.coeff_eq_zero (by rw [nhc_degree_sfE]; exact hc)
          · exact nhc_recover_eq_zero hv hTU
    _ = _ := Multiaffine.polynomial_recover _ (polyMA_faceCub k _)

/-- **Homogeneous forms on small supports vanish**: a multi-affine homogeneous form of degree
`d` with variables in `S`, `|S| < d`, is zero. Project-local. -/
theorem eq_zero_of_isHomogeneous_of_card_lt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {d : ℕ} (hh : R.IsHomogeneous d) {S : Finset (Fin 8)} (hv : R.vars ⊆ S) (hS : S.card < d) :
    R = 0 := by
  rw [eq_sum_powerset_of_vars_subset hR hv]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have hc := Finset.card_le_card (mem_powerset.mp hT)
  have h0 : Multiaffine.recover R T = 0 :=
    hh.coeff_eq_zero (by rw [nhc_degree_sfE]; omega)
  rw [h0, map_zero, zero_mul]

/-- The square case of the classification. -/
private theorem nhc_homCubNF_of_square [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hP : PolyMA P) (hh : P.IsHomogeneous 3) (k : Fin 3)
    (hv : P.vars = principalSupport (sqIdx k)) (hG : GenericAgree (evalP P)) : HomCubNF P := by
  obtain ⟨r, rfl⟩ : ∃ r, P = faceCub k r := ⟨_, eq_faceCub_of_isHomogeneous hP hh k hv.le⟩
  have hr := ne_zero_of_irreducible_faceCub hirr
  have : Infinite K := IsAlgClosed.instInfinite
  refine ⟨k, r, hr, ?_, rfl⟩
  fin_cases k
  · exact (genericAgree_faceCub_outer_iff (Or.inl rfl) hr).mp hG
  · exact (genericAgree_faceCub_mid_iff hr).mp hG
  · exact (genericAgree_faceCub_outer_iff (Or.inr rfl) hr).mp hG

/-- **Irreducible homogeneous cubic GA forms off the full support** (`K` algebraically
closed): for irreducible multi-affine homogeneous cubic `P` with `vars P ≠ univ`, GA iff
`HomCubNF P`. The full-support (U₀) stratum is excluded by `hu`. Project-local. -/
theorem genericAgree_iff_homCubNF [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hP : PolyMA P) (hh : P.IsHomogeneous 3) (hu : P.vars ≠ Finset.univ) :
    GenericAgree (evalP P) ↔ HomCubNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  constructor
  · intro hG
    obtain ⟨u, hu'⟩ := vars_eq_principalSupport_of_genericAgree hirr hP hG
    fin_cases u
    · exact absurd hu' hu
    · exact nhc_homCubNF_of_square hirr hP hh 0 hu' hG
    · exact nhc_homCubNF_of_square hirr hP hh 1 hu' hG
    · exact nhc_homCubNF_of_square hirr hP hh 2 hu' hG
    all_goals exact (hirr.ne_zero
      (eq_zero_of_isHomogeneous_of_card_lt hP hh hu'.le (by decide))).elim
  · rintro ⟨k, r, hr, hrel, rfl⟩
    fin_cases k
    · exact (genericAgree_faceCub_outer_iff (Or.inl rfl) hr).mpr hrel
    · exact genericAgree_faceCub_mid hr hrel
    · exact (genericAgree_faceCub_outer_iff (Or.inr rfl) hr).mpr hrel

/-- **The exact list** (`K` algebraically closed): a multi-affine homogeneous cubic is
irreducible, GA and not of full support iff it is in `HomCubNF`. Project-local. -/
theorem irreducible_genericAgree_iff_homCubNF [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 3) :
    (Irreducible P ∧ GenericAgree (evalP P) ∧ P.vars ≠ Finset.univ) ↔ HomCubNF P := by
  refine ⟨fun ⟨hirr, hG, hu⟩ ↦ (genericAgree_iff_homCubNF hirr hP hh hu).mp hG, fun h ↦ ?_⟩
  obtain ⟨k, r, hr, hrel, rfl⟩ := h
  have hirr := irreducible_faceCub (k := k) hr
  have hu : (faceCub k r).vars ≠ Finset.univ := by
    rw [vars_faceCub hr]
    fin_cases k <;> decide
  exact ⟨hirr, (genericAgree_iff_homCubNF hirr hP hh hu).mpr ⟨k, r, hr, hrel, rfl⟩, hu⟩

private theorem nhc_C_mul_faceCub (κ : K) (k : Fin 3) (r : Fin 4 → K) :
    C κ * faceCub k r = faceCub k (fun i ↦ κ * r i) := by
  simp only [faceCub, Finset.mul_sum, ← mul_assoc, ← C_mul]

/-- **Parametrized list**: `HomCubNF P` iff `P = κ · faceCub k (st, s, t, 1)` with
`κ, s, t ≠ 0`. Project-local. -/
theorem homCubNF_iff_param {P : MvPolynomial (Fin 8) K} :
    HomCubNF P ↔ ∃ (k : Fin 3) (κ s t : K), κ ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧
      P = C κ * faceCub k ![s * t, s, t, 1] := by
  constructor
  · rintro ⟨k, r, hr, hrel, rfl⟩
    refine ⟨k, r 3, r 1 / r 3, r 2 / r 3, hr 3, div_ne_zero (hr 1) (hr 3),
      div_ne_zero (hr 2) (hr 3), ?_⟩
    rw [nhc_C_mul_faceCub]
    congr 1
    funext i
    have h3 := hr 3
    fin_cases i <;> simp
    · field_simp
      linear_combination hrel
    · field_simp
    · field_simp
  · rintro ⟨k, κ, s, t, hκ, hs, ht, rfl⟩
    refine ⟨k, fun i ↦ κ * ![s * t, s, t, 1] i, fun i ↦ ?_, ?_, nhc_C_mul_faceCub κ k _⟩
    · fin_cases i <;> simp [hκ, hs, ht]
    · simp
      ring

/-- **Example**: `faceCub k (1, 1, 1, 1)` is GA for every square (`K` infinite).
Project-local. -/
theorem genericAgree_faceCub_one [Infinite K] (k : Fin 3) :
    GenericAgree (evalP (faceCub k (![1, 1, 1, 1] : Fin 4 → K))) := by
  have hr : ∀ i, (![1, 1, 1, 1] : Fin 4 → K) i ≠ 0 := by
    intro i
    fin_cases i <;> simp
  fin_cases k
  · exact (genericAgree_faceCub_outer_iff (Or.inl rfl) hr).mpr (by simp)
  · exact genericAgree_faceCub_mid hr (by simp)
  · exact (genericAgree_faceCub_outer_iff (Or.inr rfl) hr).mpr (by simp)

/-- **Example**: on the outer squares `faceCub k (1, 1, 1, 2)` is not GA (`K` infinite;
`r₀ r₃ = 2 ≠ 1 = r₁ r₂`). Project-local. -/
theorem not_genericAgree_faceCub_two [Infinite K] (h2 : (2 : K) ≠ 0) {k : Fin 3}
    (hk : k = 0 ∨ k = 2) : ¬ GenericAgree (evalP (faceCub k (![1, 1, 1, 2] : Fin 4 → K))) := by
  have hr : ∀ i, (![1, 1, 1, 2] : Fin 4 → K) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [h2]
  rw [genericAgree_faceCub_outer_iff hk hr]
  intro h
  have h1 : (1 : K) = 0 := by
    change (1 : K) * 2 = 1 * 1 at h
    linear_combination h
  exact one_ne_zero h1

end Main

end

end IntegrableSystems.CubeType
