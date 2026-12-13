module

public import IntegrableSystems.Classification.CubeTypeN2ProdPair

/-!
# A content of any degree times a face pairing

Blueprint chapter `Classification_CubeTypeN2ProdPairGen`.

* `pairSub`, `pairUpperGen`: the content `A` on upper face `u` of the face pairing
  `homFace l i`, cleared of the denominator `z_{p'}` by a monomial substitution;
  `polyMA_mul_homFace_iff` (`l ≠ 0`, `A ≠ 0`: the product is multi-affine iff `A` is and avoids
  the square); `eval_pairUpperGen` (`A` homogeneous of degree `d`: evaluation is
  `z_{p'}^d · evalP A` on the upper face).
* `genericAgree_mul_homFace_iff` (`K` infinite, `l ≠ 0`, `A` homogeneous off the square, the
  product multi-affine): generic agreement iff `A ≠ 0` and the four cleared polynomials are
  nonzero; `genericAgree_mul_C_mul_homFace_iff` (a nonzero multiple of the pairing).
* `compTrip`, `compPair`, `resFace`: the mirror pairing (the face pairing reflected across the
  direction normal to its square) and its first resonant face; `vars_compPair`,
  `isHomogeneous_compPair`, `pairUpperGen_resFace_compPair` (the resonance).
* `pairUpperGen_ne_zero_iff` (any field; `A` multi-affine off the square): the four cleared
  polynomials are nonzero iff `A` is not a multiple of `compPair l i` (coefficient route, the
  exponent table decided by kernel computation).
* `genericAgree_mul_homFace_iff_compPair` (`K` infinite): generic agreement iff `A` is not a
  multiple of the mirror pairing; `not_genericAgree_compPair_mul_homFace` (example).

Scope: over any infinite field, a homogeneous content of any degree times a face pairing (or a
nonzero multiple of one, for the cleared-polynomial form). Not proved here: the shape theorem for
rung `m = 4` (that every reducible quartic GA form has an `X₇`-factor that is linear, a face
pairing or a cubic face form), the analogous criterion for a content times `faceCub`, irreducible
quartics (full support, `U₀` degree `4`), any statement modulo the declared relation,
N2/O2-completeness, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — a homogeneous content times a face pairing -/

section Basic

/-- **The upper substitution** of pairing `i` on upper face `u`: slot `s < 4` goes to
`pairDen i u * X (upperIdx u s)`, slot `pairSlot i` to `-(l · pairNum i u)`, the rest to `0`.
Project-local. -/
def pairSub (l : K) (i : Fin 9) (u : Fin 4) : Fin 8 → MvPolynomial (Fin 11) K :=
  fun s ↦ if h : (s : ℕ) < 4 then pairDen i u * X (upperIdx u ⟨s, h⟩)
    else if s = pairSlot i then -(C l * pairNum i u) else 0

/-- **The cleared upper polynomial** of a content `A` for pairing `i` on upper face `u`.
Project-local. -/
def pairUpperGen (l : K) (i : Fin 9) (A : MvPolynomial (Fin 8) K) (u : Fin 4) :
    MvPolynomial (Fin 11) K :=
  aeval (pairSub l i u) A

private theorem nppg_degreeOf_zero {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

private theorem nppg_X (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem nppg_C (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem nppg_mul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  by_cases hv : v ∈ S
  · rw [nppg_degreeOf_zero fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [nppg_degreeOf_zero fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem nppg_add {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

private theorem nppg_trip_ne (i : Fin 9) :
    (pairTrip i 0).castSucc ≠ (7 : Fin 8) ∧ pairTrip i 1 ≠ pairTrip i 2 := by
  fin_cases i <;> decide

private theorem nppg_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  classical
  obtain ⟨h0, h12⟩ := nppg_trip_ne i
  rw [homFace_eq_pair]
  have hA := nppg_mul (nppg_X (K := K) (pairTrip i 0).castSucc) (nppg_X 7)
    (Finset.disjoint_singleton.mpr h0)
  have hB := nppg_mul (nppg_mul (nppg_C l) (nppg_X (pairTrip i 1).castSucc)
    (Finset.disjoint_empty_left _)) (nppg_X (pairTrip i 2).castSucc)
    (by simpa using (Fin.castSucc_injective _).ne h12)
  exact (nppg_add hA hB).1

private theorem nppg_homFace_ne_zero {l : K} (hl : l ≠ 0) (i : Fin 9) : homFace l i ≠ 0 := by
  intro h
  have := vars_homFace hl i
  rw [h, vars_0] at this
  exact absurd this.symm (Finset.insert_ne_empty _ _)

/-- **Multi-affine products with a face pairing** (`l ≠ 0`, `A ≠ 0`): `A * homFace l i` is
multi-affine iff `A` is multi-affine and avoids the square. Project-local. -/
theorem polyMA_mul_homFace_iff {l : K} (hl : l ≠ 0) (i : Fin 9) {A : MvPolynomial (Fin 8) K}
    (hA0 : A ≠ 0) :
    PolyMA (A * homFace l i) ↔ PolyMA A ∧ ∀ s ∈ (homFace l i).vars, s ∉ A.vars := by
  have hH := nppg_homFace_ne_zero hl i
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun s hs hsA ↦ ?_⟩
    · have := h v
      rw [degreeOf_mul_eq hA0 hH] at this
      omega
    · have h3 := h s
      rw [degreeOf_mul_eq hA0 hH] at h3
      have h1 := mem_vars_iff_degreeOf_ne_zero.mp hsA
      have h2 := mem_vars_iff_degreeOf_ne_zero.mp hs
      omega
  · rintro ⟨hMA, hA⟩ v
    refine (degreeOf_mul_le v _ _).trans ?_
    by_cases hv : v ∈ (homFace l i).vars
    · rw [nppg_degreeOf_zero (hA v hv), zero_add]
      exact nppg_polyMA_homFace l i v
    · rw [nppg_degreeOf_zero hv, add_zero]
      exact hMA v

end Basic

/-! ## Evaluating the cleared polynomial -/

section Eval

private theorem nppg_eval_aeval (σ : Fin 8 → MvPolynomial (Fin 11) K) (z : Fin 11 → K)
    (A : MvPolynomial (Fin 8) K) :
    eval z (aeval σ A) = evalP A (fun s ↦ eval z (σ s)) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [evalP]
  | add p q hp hq => simp [evalP] at hp hq ⊢; rw [hp, hq]
  | mul_X p s hp => simp only [evalP] at hp ⊢; rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

private theorem nppg_eval_congr {σ : Type*} {A : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A := by
  apply eval₂_congr
  intro i c hi hc
  exact h i ((mem_vars_iff_mem_support i).mpr ⟨c, mem_support_iff.mpr hc, hi⟩)

private theorem nppg_eval_smul {σ : Type*} {A : MvPolynomial σ K} {d : ℕ}
    (hh : A.IsHomogeneous d) (δ : K) (F : σ → K) :
    eval (fun s ↦ δ * F s) A = δ ^ d * eval F A := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd := hh (mem_support_iff.mp hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd]
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  ring

private theorem nppg_upper_low (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (u : Fin 4) (s : ℕ)
    (h : s < 4) :
    (initialOfCoords z).upperFace Q u ⟨s, by omega⟩ = z (upperIdx u ⟨s, h⟩) := by
  interval_cases s <;> fin_cases u <;> rfl

private theorem nppg_upper_solved (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (u : Fin 4)
    (e : Fin 3) :
    (initialOfCoords z).upperFace Q u ⟨4 + e, by omega⟩ =
      solve Q ((initialOfCoords z).lowerFace (upperLow u e)) := by
  fin_cases u <;> fin_cases e <;> rfl

private theorem nppg_lower (z : Fin 11 → K) (j : Fin 4) (k : Fin 7) :
    (initialOfCoords z).lowerFace j k.castSucc = z (lowerIdx j k) := by
  fin_cases j <;> fin_cases k <;> rfl

private theorem nppg_pairSlot (i : Fin 9) : pairSlot i = ⟨4 + pairLow i, by omega⟩ := by
  fin_cases i <;> rfl

private theorem nppg_off_square (i : Fin 9) (s : Fin 8) (h4 : 4 ≤ (s : ℕ))
    (ht : s ≠ pairSlot i) :
    s ∈ ({(pairTrip i 0).castSucc, (pairTrip i 1).castSucc, (pairTrip i 2).castSucc, 7} :
      Finset (Fin 8)) := by
  revert s
  fin_cases i <;> decide

/-- The slotwise identity behind `eval_pairUpperGen`: off the square, the substitution
evaluates to `z_{p'}` times the upper face value. Project-local. -/
private theorem nppg_eval_pairSub {l : K} (hl : l ≠ 0) (i : Fin 9) (z : Fin 11 → K) (u : Fin 4)
    (hz : eval z (pairDen i u) ≠ 0) (s : Fin 8) (hs : s ∉ (homFace l i).vars) :
    eval z (pairSub l i u s) =
      eval z (pairDen i u) * (initialOfCoords z).upperFace (evalP (homFace l i)) u s := by
  rw [vars_homFace hl] at hs
  by_cases h4 : (s : ℕ) < 4
  · have e := nppg_upper_low (evalP (homFace l i)) z u s h4
    simp only [Fin.eta] at e
    simp [pairSub, h4, e]
  · by_cases ht : s = pairSlot i
    · subst ht
      have hw : eval z (pairSub l i u (pairSlot i)) = -(l * eval z (pairNum i u)) := by
        simp [pairSub, h4]
      rw [hw, nppg_pairSlot i, nppg_upper_solved]
      have hz' : z (lowerIdx (upperLow u (pairLow i)) (pairTrip i 0)) ≠ 0 := by
        simpa [pairDen] using hz
      have hp : (initialOfCoords z).lowerFace (upperLow u (pairLow i))
          (pairTrip i 0).castSucc ≠ 0 := by
        rwa [nppg_lower]
      rw [solve_homFace l i hp, nppg_lower, nppg_lower, nppg_lower]
      simp only [pairDen, pairNum, eval_X, map_mul]
      field_simp
    · exact absurd (nppg_off_square i s (by omega) ht) hs

/-- **Evaluating the cleared polynomial** (`l ≠ 0`, `A` homogeneous of degree `d` and off the
square, `z_{p'} ≠ 0`): `z_{p'}^d · evalP A` on upper face `u`. Project-local. -/
theorem eval_pairUpperGen {l : K} (hl : l ≠ 0) (i : Fin 9) {A : MvPolynomial (Fin 8) K} {d : ℕ}
    (hh : A.IsHomogeneous d) (hA : ∀ s ∈ (homFace l i).vars, s ∉ A.vars) {z : Fin 11 → K}
    (u : Fin 4) (hz : eval z (pairDen i u) ≠ 0) :
    eval z (pairUpperGen l i A u) =
      eval z (pairDen i u) ^ d * evalP A ((initialOfCoords z).upperFace (evalP (homFace l i)) u) := by
  rw [pairUpperGen, nppg_eval_aeval, evalP, evalP, ← nppg_eval_smul hh]
  exact nppg_eval_congr fun s hs ↦
    nppg_eval_pairSub hl i z u hz s fun h ↦ hA s h hs

end Eval

/-! ## The criterion -/

section Criterion

private theorem nppg_seven_mem {l : K} (hl : l ≠ 0) (i : Fin 9) :
    (7 : Fin 8) ∈ (homFace l i).vars := by
  rw [vars_homFace hl]; simp

private theorem nppg_upperFace_mul {A R : (Fin 8 → K) → K} (hA : ∀ f y, A (update f 7 y) = A f)
    {v : Initial K} (l1 : slope (fun f ↦ A f * R f) v.faceLower₁₂₃ ≠ 0)
    (l2 : slope (fun f ↦ A f * R f) v.faceLower₁₂₄ ≠ 0)
    (l3 : slope (fun f ↦ A f * R f) v.faceLower₁₃₄ ≠ 0)
    (l4 : slope (fun f ↦ A f * R f) v.faceLower₂₃₄ ≠ 0) (u : Fin 4) :
    v.upperFace (fun f ↦ A f * R f) u = v.upperFace R u := by
  have e1 : v.x₁₂₃ (fun f ↦ A f * R f) = v.x₁₂₃ R := solve_mul_of_slope_ne_zero hA l1
  have e2 : v.x₁₂₄ (fun f ↦ A f * R f) = v.x₁₂₄ R := solve_mul_of_slope_ne_zero hA l2
  have e3 : v.x₁₃₄ (fun f ↦ A f * R f) = v.x₁₃₄ R := solve_mul_of_slope_ne_zero hA l3
  have e4 : v.x₂₃₄ (fun f ↦ A f * R f) = v.x₂₃₄ R := solve_mul_of_slope_ne_zero hA l4
  fin_cases u <;>
    simp only [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, e1, e2, e3, e4]

/-- **A homogeneous content times a face pairing** (`K` infinite, `l ≠ 0`, `A` homogeneous and
off the square, the product multi-affine): generic agreement iff `A ≠ 0` and the four cleared
upper polynomials are nonzero. Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_mul_homFace_iff [Infinite K] {l : K} (hl : l ≠ 0) (i : Fin 9)
    {A : MvPolynomial (Fin 8) K} {d : ℕ} (hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (homFace l i).vars, s ∉ A.vars) (hMA : PolyMA (A * homFace l i)) :
    GenericAgree (evalP (A * homFace l i)) ↔ A ≠ 0 ∧ ∀ u, pairUpperGen l i A u ≠ 0 := by
  have h7 : (7 : Fin 8) ∉ A.vars := hA 7 (nppg_seven_mem hl i)
  have hA7 : ∀ f y, evalP A (update f 7 y) = evalP A f :=
    evalP_update_seven (nppg_degreeOf_zero h7)
  have key : evalP (A * homFace l i) = fun f ↦ evalP A f * evalP (homFace l i) f :=
    evalP_mul A _
  have hAR : MultiAffine fun f ↦ evalP A f * evalP (homFace l i) f :=
    key ▸ multiAffine_evalP hMA
  have hR : GenericAgree (evalP (homFace l i)) :=
    genericAgree_of_homQuadNF ⟨1, one_ne_zero, Or.inr (Or.inr ⟨l, hl, i, by simp⟩)⟩
  have hz7 : ∀ (z : Fin 11 → K) (u : Fin 4),
      eval z (pairDen i u) = (initialOfCoords z).lowerFace (upperLow u (pairLow i))
        (pairTrip i 0).castSucc := fun z u ↦ by
    rw [nppg_lower]; simp [pairDen]
  constructor
  · intro hG
    have hA0 : A ≠ 0 := fun h ↦ ne_zero_of_genericAgree_evalP hG (by rw [h, zero_mul])
    refine ⟨hA0, fun u hu ↦ ?_⟩
    rw [key, genericAgree_mul_iff hA7 (multiAffine_evalP (nppg_polyMA_homFace l i)) hAR] at hG
    obtain ⟨-, v, l1, l2, l3, l4, u1, u2, u3, u4⟩ := hG
    obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
    set v := initialOfCoords z
    have hlow : ∀ j, slope (fun f ↦ evalP A f * evalP (homFace l i) f) (v.lowerFace j) ≠ 0 := by
      intro j; fin_cases j
      exacts [l1, l2, l3, l4]
    have hup : ∀ u, slope (fun f ↦ evalP A f * evalP (homFace l i) f)
        (v.upperFace (fun f ↦ evalP A f * evalP (homFace l i) f) u) ≠ 0 := by
      intro u; fin_cases u
      exacts [u1, u2, u3, u4]
    have hδ : eval z (pairDen i u) ≠ 0 := by
      have := hlow (upperLow u (pairLow i))
      rw [slope_mul_of_indep hA7, slope_homFace] at this
      rw [hz7]
      exact right_ne_zero_of_mul this
    have e := congrArg (MvPolynomial.eval z) hu
    rw [eval_pairUpperGen hl i hh hA u hδ, map_zero] at e
    have hα := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hδ)
    have := hup u
    rw [nppg_upperFace_mul hA7 l1 l2 l3 l4, slope_mul_of_indep hA7, hα, zero_mul] at this
    exact this rfl
  rintro ⟨hA0, hU⟩
  rw [key, genericAgree_mul_iff hA7 (multiAffine_evalP (nppg_polyMA_homFace l i)) hAR]
  refine ⟨hR, ?_⟩
  -- a point where all coordinates, the lower values and the cleared upper values are nonzero
  have hlow : ∀ j, prodLower A j ≠ 0 := fun j ↦ (prodLower_ne_zero_iff h7 j).mpr hA0
  have hg : ((∏ k, X k) * (∏ j, prodLower A j) * ∏ u, pairUpperGen l i A u :
      MvPolynomial (Fin 11) K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow j))
      (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hU u)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  rw [map_mul, map_mul, map_prod, map_prod, map_prod] at hz
  have hzk : ∀ k, z k ≠ 0 := fun k ↦ by
    have := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz)) k
      (mem_univ k)
    simpa using this
  have hzl : ∀ j, evalP A ((initialOfCoords z).lowerFace j) ≠ 0 := fun j ↦ by
    rw [← eval_prodLower]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz)) j
      (mem_univ j)
  have hzu : ∀ u, evalP A ((initialOfCoords z).upperFace (evalP (homFace l i)) u) ≠ 0 :=
    fun u ↦ by
      have hδ : eval z (pairDen i u) ≠ 0 := by simpa [pairDen] using hzk _
      have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) u (mem_univ u)
      rw [eval_pairUpperGen hl i hh hA u hδ] at this
      exact right_ne_zero_of_mul this
  have hAN : (initialOfCoords z).AllNonzero :=
    ⟨hzk 0, hzk 1, hzk 2, hzk 3, hzk 4, hzk 5, hzk 6, hzk 7, hzk 8, hzk 9, hzk 10⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := eightSlopeRegular_homFace hl i hAN
  set v := initialOfCoords z
  have s1 : slope (fun f ↦ evalP A f * evalP (homFace l i) f) v.faceLower₁₂₃ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 0) r1
  have s2 : slope (fun f ↦ evalP A f * evalP (homFace l i) f) v.faceLower₁₂₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 1) r2
  have s3 : slope (fun f ↦ evalP A f * evalP (homFace l i) f) v.faceLower₁₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 2) r3
  have s4 : slope (fun f ↦ evalP A f * evalP (homFace l i) f) v.faceLower₂₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 3) r4
  have rr : ∀ u, slope (evalP (homFace l i)) (v.upperFace (evalP (homFace l i)) u) ≠ 0 := by
    intro u; fin_cases u
    exacts [r5, r6, r7, r8]
  have hup : ∀ u, slope (fun f ↦ evalP A f * evalP (homFace l i) f)
      (v.upperFace (fun f ↦ evalP A f * evalP (homFace l i) f) u) ≠ 0 := fun u ↦ by
    rw [nppg_upperFace_mul hA7 s1 s2 s3 s4, slope_mul_of_indep hA7]
    exact mul_ne_zero (hzu u) (rr u)
  exact ⟨v, s1, s2, s3, s4, hup 0, hup 1, hup 2, hup 3⟩

private theorem nppg_polyMA_of_C_mul {κ : K} (hκ : κ ≠ 0) {P : MvPolynomial (Fin 8) K}
    (h : PolyMA (C κ * P)) : PolyMA P := fun v ↦ by
  have e : P = C κ⁻¹ * (C κ * P) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  rw [e]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  exact h v

/-- **Scaled form** (`K` infinite, `κ, l ≠ 0`): the criterion of
`genericAgree_mul_homFace_iff` for `A * (C κ * homFace l i)`. Project-local. -/
theorem genericAgree_mul_C_mul_homFace_iff [Infinite K] {κ l : K} (hκ : κ ≠ 0) (hl : l ≠ 0)
    (i : Fin 9) {A : MvPolynomial (Fin 8) K} {d : ℕ} (hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (homFace l i).vars, s ∉ A.vars) (hMA : PolyMA (A * (C κ * homFace l i))) :
    GenericAgree (evalP (A * (C κ * homFace l i))) ↔ A ≠ 0 ∧ ∀ u, pairUpperGen l i A u ≠ 0 := by
  have e : A * (C κ * homFace l i) = C κ * (A * homFace l i) := by ring
  rw [e] at hMA ⊢
  have ev : evalP (C κ * (A * homFace l i)) = fun f ↦ κ * evalP (A * homFace l i) f := by
    funext f; simp [evalP]
  rw [ev, Symmetry.genericAgree_smul_iff hκ,
    genericAgree_mul_homFace_iff hl i hh hA (nppg_polyMA_of_C_mul hκ hMA)]

end Criterion

/-! ## The mirror pairing -/

section Mirror

/-- The triples `(k, a, b)` of the mirror pairings: `compPair l i = X_k X_t + l X_a X_b` with
`t = pairSlot i`. Project-local. -/
def compTrip : Fin 9 → Fin 3 → Fin 8 :=
  ![![0, 2, 3], ![2, 0, 3], ![3, 0, 2], ![0, 1, 3], ![1, 0, 3], ![3, 0, 1], ![0, 1, 2],
    ![1, 0, 2], ![2, 0, 1]]

/-- **The mirror pairing**: `homFace l i` reflected across the direction normal to its square.
Project-local. -/
def compPair (l : K) (i : Fin 9) : MvPolynomial (Fin 8) K :=
  X (compTrip i 0) * X (pairSlot i) + C l * X (compTrip i 1) * X (compTrip i 2)

/-- The first upper face on which the mirror pairing is resonant. Project-local. -/
def resFace : Fin 9 → Fin 4 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]

private theorem nppg_vars_pair {l : K} (hl : l ≠ 0) {p q r w : Fin 8} (hpq : p ≠ q)
    (hpr : p ≠ r) (hpw : p ≠ w) (hqr : q ≠ r) (hqw : q ≠ w) (hrw : r ≠ w) :
    (X p * X q + C l * X r * X w : MvPolynomial (Fin 8) K).vars = {p, q, r, w} := by
  classical
  have e1 : (X p * X q : MvPolynomial (Fin 8) K) =
      monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
    simp [X]
  have e2 : (C l * X r * X w : MvPolynomial (Fin 8) K) =
      monomial (Finsupp.single r 1 + Finsupp.single w 1) l := by
    simp [X, C_mul_monomial]
  have v1 : (X p * X q : MvPolynomial (Fin 8) K).vars = {p, q} := by
    rw [e1, vars_monomial one_ne_zero, Finsupp.support_single_add_single hpq one_ne_zero
      one_ne_zero]
  have v2 : (C l * X r * X w : MvPolynomial (Fin 8) K).vars = {r, w} := by
    rw [e2, vars_monomial hl, Finsupp.support_single_add_single hrw one_ne_zero one_ne_zero]
  rw [vars_add_of_disjoint, v1, v2]
  · ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  · rw [v1, v2]
    simp only [Finset.disjoint_insert_left, Finset.mem_insert, Finset.mem_singleton,
      Finset.disjoint_singleton_left, not_or]
    exact ⟨⟨hpr, hpw⟩, hqr, hqw⟩

private theorem nppg_comp_ne (i : Fin 9) :
    compTrip i 0 ≠ pairSlot i ∧ compTrip i 0 ≠ compTrip i 1 ∧ compTrip i 0 ≠ compTrip i 2 ∧
      pairSlot i ≠ compTrip i 1 ∧ pairSlot i ≠ compTrip i 2 ∧ compTrip i 1 ≠ compTrip i 2 ∧
        ({compTrip i 0, pairSlot i, compTrip i 1, compTrip i 2} : Finset (Fin 8)) =
          {compTrip i 0, compTrip i 1, compTrip i 2, pairSlot i} := by
  fin_cases i <;> decide

/-- **The variables of the mirror pairing** (`l ≠ 0`): the four slots off the square.
Project-local. -/
theorem vars_compPair {l : K} (hl : l ≠ 0) (i : Fin 9) :
    (compPair l i).vars = {compTrip i 0, compTrip i 1, compTrip i 2, pairSlot i} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, e⟩ := nppg_comp_ne i
  rw [compPair, nppg_vars_pair hl h1 h2 h3 h4 h5 h6, e]

/-- **The mirror pairing is a quadratic form** (any `l`). Project-local. -/
theorem isHomogeneous_compPair (l : K) (i : Fin 9) : (compPair l i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    (((isHomogeneous_C _ l).mul (isHomogeneous_X K _)).mul (isHomogeneous_X K _))

/-- **The resonance**: the cleared upper polynomial of the mirror pairing vanishes on upper face
`resFace i`. Project-local. -/
theorem pairUpperGen_resFace_compPair (l : K) (i : Fin 9) :
    pairUpperGen l i (compPair l i) (resFace i) = 0 := by
  fin_cases i <;>
    simp [pairUpperGen, compPair, compTrip, pairSub, pairSlot, resFace, pairDen, pairNum,
      pairTrip, pairLow, upperLow, lowerIdx, upperIdx] <;> ring

end Mirror

/-! ## Which contents fail: the multiples of the mirror pairing -/

section Resonance

/-- The four slots off the square of pairing `i`. -/
private def nppg_O (i : Fin 9) : Finset (Fin 8) :=
  {compTrip i 0, compTrip i 1, compTrip i 2, pairSlot i}

private def nppg_P (i : Fin 9) : Finset (Fin 8) := {compTrip i 0, pairSlot i}

private def nppg_Q (i : Fin 9) : Finset (Fin 8) := {compTrip i 1, compTrip i 2}

/-- The exponent of the monomial `pairSub l i u v` (`v` off the square). -/
private def nppg_eps (i : Fin 9) (u : Fin 4) (v : Fin 8) : Fin 11 →₀ ℕ :=
  if h : (v : ℕ) < 4 then
    Finsupp.single (lowerIdx (upperLow u (pairLow i)) (pairTrip i 0)) 1 +
      Finsupp.single (upperIdx u ⟨v, h⟩) 1
  else Finsupp.single (lowerIdx (upperLow u (pairLow i)) (pairTrip i 1)) 1 +
    Finsupp.single (lowerIdx (upperLow u (pairLow i)) (pairTrip i 2)) 1

/-- `nppg_eps` as a plain function, for kernel computation. -/
private def nppg_epsF (i : Fin 9) (u : Fin 4) (v : Fin 8) (x : Fin 11) : ℕ :=
  if h : (v : ℕ) < 4 then
    (if lowerIdx (upperLow u (pairLow i)) (pairTrip i 0) = x then 1 else 0) +
      (if upperIdx u ⟨v, h⟩ = x then 1 else 0)
  else (if lowerIdx (upperLow u (pairLow i)) (pairTrip i 1) = x then 1 else 0) +
    (if lowerIdx (upperLow u (pairLow i)) (pairTrip i 2) = x then 1 else 0)

/-- The coefficient of the monomial `pairSub l i u v`. -/
private def nppg_kap (l : K) (v : Fin 8) : K := if (v : ℕ) < 4 then 1 else -l

private theorem nppg_eps_apply (i : Fin 9) (u : Fin 4) (v : Fin 8) (x : Fin 11) :
    nppg_eps i u v x = nppg_epsF i u v x := by
  by_cases h : (v : ℕ) < 4 <;> simp [nppg_eps, nppg_epsF, h, Finsupp.single_apply]

/-- **The exponent table** (kernel computation over the `36` pairs `(i, u)` and all pairs of
subsets of the off-square slots): distinct subsets have distinct image exponents, except for
the pair `{k, t}`, `{a, b}`. -/
private theorem nppg_G : ∀ (i : Fin 9) (u : Fin 4), ∀ T ∈ (nppg_O i).powerset,
    ∀ T' ∈ (nppg_O i).powerset,
      (∀ x, ∑ v ∈ T, nppg_epsF i u v x = ∑ v ∈ T', nppg_epsF i u v x) →
        T = T' ∨ (T = nppg_P i ∧ T' = nppg_Q i) ∨ (T = nppg_Q i ∧ T' = nppg_P i) := by
  decide +kernel

private theorem nppg_eps_inj (i : Fin 9) (u : Fin 4) {T T' : Finset (Fin 8)}
    (hT : T ∈ (nppg_O i).powerset) (hT' : T' ∈ (nppg_O i).powerset)
    (h : ∑ v ∈ T, nppg_eps i u v = ∑ v ∈ T', nppg_eps i u v) :
    T = T' ∨ (T = nppg_P i ∧ T' = nppg_Q i) ∨ (T = nppg_Q i ∧ T' = nppg_P i) := by
  refine nppg_G i u T hT T' hT' fun x ↦ ?_
  have := congrArg (fun e : Fin 11 →₀ ℕ ↦ e x) h
  simpa only [Finsupp.finsetSum_apply, nppg_eps_apply] using this

private theorem nppg_O_slot (i : Fin 9) :
    ∀ s ∈ nppg_O i, ¬ (s : ℕ) < 4 → s = pairSlot i := by
  fin_cases i <;> decide

private theorem nppg_pairSub_monomial (l : K) (i : Fin 9) (u : Fin 4) :
    ∀ s ∈ nppg_O i, pairSub l i u s = monomial (nppg_eps i u s) (nppg_kap l s) := by
  intro s hs
  by_cases h : (s : ℕ) < 4
  · rw [pairSub, dif_pos h, nppg_eps, dif_pos h, nppg_kap, if_pos h, pairDen, X, X,
      monomial_mul_monomial,one_mul]
  · have ht := nppg_O_slot i s hs h
    rw [pairSub, dif_neg h, if_pos ht, nppg_eps, dif_neg h, nppg_kap, if_neg h, pairNum, X, X,
      monomial_mul_monomial,one_mul, C_mul_monomial, mul_one, map_neg]

private theorem nppg_prod_monomial {ι : Type*} (T : Finset ι) (ε : ι → Fin 11 →₀ ℕ)
    (κ : ι → K) :
    ∏ v ∈ T, (monomial (ε v) (κ v) : MvPolynomial (Fin 11) K) =
      monomial (∑ v ∈ T, ε v) (∏ v ∈ T, κ v) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [prod_insert ha, prod_insert ha, sum_insert ha, ih, monomial_mul_monomial]

private theorem nppg_coeff_aeval {O : Finset (Fin 8)} {σ : Fin 8 → MvPolynomial (Fin 11) K}
    {ε : Fin 8 → Fin 11 →₀ ℕ} {κ : Fin 8 → K} (hσ : ∀ s ∈ O, σ s = monomial (ε s) (κ s))
    (c : Finset (Fin 8) → K) (m : Fin 11 →₀ ℕ) :
    (aeval σ (∑ T ∈ O.powerset, C (c T) * ∏ v ∈ T, X v)).coeff m =
      ∑ T ∈ O.powerset, if ∑ v ∈ T, ε v = m then c T * ∏ v ∈ T, κ v else 0 := by
  classical
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [map_mul, aeval_C, map_prod,
    Finset.prod_congr rfl fun v hv ↦ (aeval_X σ v).trans (hσ v (Finset.mem_powerset.mp hT hv)),
    nppg_prod_monomial, algebraMap_eq, C_mul_monomial, coeff_monomial]

private theorem nppg_facts (i : Fin 9) :
    nppg_P i ∈ (nppg_O i).powerset ∧ nppg_Q i ∈ (nppg_O i).powerset ∧ nppg_P i ≠ nppg_Q i ∧
      compTrip i 0 ≠ pairSlot i ∧ compTrip i 1 ≠ compTrip i 2 ∧
        ((compTrip i 0 : Fin 8) : ℕ) < 4 ∧ ¬ ((pairSlot i : Fin 8) : ℕ) < 4 ∧
          ((compTrip i 1 : Fin 8) : ℕ) < 4 ∧ ((compTrip i 2 : Fin 8) : ℕ) < 4 := by
  fin_cases i <;> decide

private theorem nppg_off (i : Fin 9) : ∀ s : Fin 8,
    s ∉ ({(pairTrip i 0).castSucc, (pairTrip i 1).castSucc, (pairTrip i 2).castSucc, 7} :
      Finset (Fin 8)) → s ∈ nppg_O i := by
  fin_cases i <;> decide

private theorem nppg_kap_prod_ne_zero {l : K} (hl : l ≠ 0) (T : Finset (Fin 8)) :
    ∏ v ∈ T, nppg_kap l v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
    unfold nppg_kap
    split_ifs
    exacts [one_ne_zero, neg_ne_zero.mpr hl]

/-- A vanishing cleared polynomial forces a multiple of the mirror pairing. -/
private theorem nppg_eq_of_zero {l : K} (hl : l ≠ 0) (i : Fin 9) {A : MvPolynomial (Fin 8) K}
    (hMA : PolyMA A) (hA : ∀ s ∈ (homFace l i).vars, s ∉ A.vars) {u : Fin 4}
    (h0 : pairUpperGen l i A u = 0) : ∃ c : K, A = C c * compPair l i := by
  classical
  have hsub : A.vars ⊆ nppg_O i := fun s hs ↦
    nppg_off i s (by rw [← vars_homFace hl]; exact fun h ↦ hA s h hs)
  have hexp := eq_sum_powerset_of_vars_subset hMA hsub
  set c : Finset (Fin 8) → K := fun T ↦ Multiaffine.recover A T with hc
  have hexp' : A = ∑ T ∈ (nppg_O i).powerset, C (c T) * ∏ v ∈ T, X v := hexp
  have hco : ∀ T0 : Finset (Fin 8), ∑ T ∈ (nppg_O i).powerset,
      (if ∑ v ∈ T, nppg_eps i u v = ∑ v ∈ T0, nppg_eps i u v then
        c T * ∏ v ∈ T, nppg_kap l v else 0) = 0 := by
    intro T0
    have := nppg_coeff_aeval (O := nppg_O i) (nppg_pairSub_monomial l i u) c
      (∑ v ∈ T0, nppg_eps i u v)
    rw [← hexp'] at this
    rw [← this]
    change (pairUpperGen l i A u).coeff _ = 0
    rw [h0]
    rfl
  obtain ⟨hP, hQ, hPQ, hkt, hab, hk4, ht4, ha4, hb4⟩ := nppg_facts i
  have hz : ∀ T0 ∈ (nppg_O i).powerset, T0 ≠ nppg_P i → T0 ≠ nppg_Q i → c T0 = 0 := by
    intro T0 hT0 h1 h2
    have e := hco T0
    rw [Finset.sum_eq_single T0, if_pos rfl] at e
    · exact (mul_eq_zero.mp e).resolve_right (nppg_kap_prod_ne_zero hl T0)
    · intro T hT hne
      rw [if_neg]
      intro he
      rcases nppg_eps_inj i u hT hT0 he with h | ⟨-, h⟩ | ⟨-, h⟩
      exacts [hne h, h2 h, h1 h]
    · exact fun h ↦ absurd hT0 h
  have hzero : ∀ (g : Finset (Fin 8) → K), ∀ T ∈ (nppg_O i).powerset,
      T ≠ nppg_P i ∧ T ≠ nppg_Q i → c T * g T = 0 := fun g T hT h ↦ by
    rw [hz T hT h.1 h.2, zero_mul]
  have two : ∀ T0, (if ∑ v ∈ nppg_P i, nppg_eps i u v = ∑ v ∈ T0, nppg_eps i u v then
      c (nppg_P i) * ∏ v ∈ nppg_P i, nppg_kap l v else 0) +
      (if ∑ v ∈ nppg_Q i, nppg_eps i u v = ∑ v ∈ T0, nppg_eps i u v then
      c (nppg_Q i) * ∏ v ∈ nppg_Q i, nppg_kap l v else 0) = 0 := by
    intro T0
    have e := hco T0
    rw [Finset.sum_eq_add (nppg_P i) (nppg_Q i) hPQ] at e
    · exact e
    · intro T hT h
      split_ifs
      · exact hzero (fun T ↦ ∏ v ∈ T, nppg_kap l v) T hT h
      · rfl
    · exact fun h ↦ absurd hP h
    · exact fun h ↦ absurd hQ h
  have kP : ∏ v ∈ nppg_P i, nppg_kap l v = -l := by
    rw [nppg_P, Finset.prod_pair hkt, nppg_kap, nppg_kap, if_pos hk4, if_neg ht4, one_mul]
  have kQ : ∏ v ∈ nppg_Q i, nppg_kap l v = 1 := by
    rw [nppg_Q, Finset.prod_pair hab, nppg_kap, nppg_kap, if_pos ha4, if_pos hb4, one_mul]
  have hcQ : c (nppg_Q i) = l * c (nppg_P i) := by
    have eP := two (nppg_P i)
    have eQ := two (nppg_Q i)
    rw [kP, kQ, if_pos rfl] at eP
    rw [kP, kQ, if_pos rfl] at eQ
    by_cases he : ∑ v ∈ nppg_Q i, nppg_eps i u v = ∑ v ∈ nppg_P i, nppg_eps i u v
    · rw [if_pos he] at eP
      linear_combination eP
    · rw [if_neg he] at eP
      rw [if_neg (Ne.symm he)] at eQ
      have h1 : c (nppg_P i) = 0 :=
        (mul_eq_zero.mp (by simpa using eP)).resolve_right (neg_ne_zero.mpr hl)
      rw [h1, mul_zero]
      simpa using eQ
  refine ⟨c (nppg_P i), ?_⟩
  rw [hexp', Finset.sum_eq_add (nppg_P i) (nppg_Q i) hPQ]
  · rw [hcQ, nppg_P, nppg_Q, Finset.prod_pair hkt, Finset.prod_pair hab, compPair, C_mul]
    ring
  · intro T hT h
    rw [hz T hT h.1 h.2, C_0, zero_mul]
  · exact fun h ↦ absurd hP h
  · exact fun h ↦ absurd hQ h

/-- **Which contents fail** (`l ≠ 0`, `A` multi-affine off the square, any field): the four
cleared upper polynomials are nonzero iff `A` is not a multiple of the mirror pairing.
Project-local. -/
theorem pairUpperGen_ne_zero_iff {l : K} (hl : l ≠ 0) (i : Fin 9) {A : MvPolynomial (Fin 8) K}
    (hMA : PolyMA A) (hA : ∀ s ∈ (homFace l i).vars, s ∉ A.vars) :
    (∀ u, pairUpperGen l i A u ≠ 0) ↔ ∀ c : K, A ≠ C c * compPair l i := by
  constructor
  · intro h c hc
    apply h (resFace i)
    rw [hc, pairUpperGen, map_mul,
      show aeval (pairSub l i (resFace i)) (compPair l i) = 0 from
        pairUpperGen_resFace_compPair l i, mul_zero]
  · intro h u hu
    obtain ⟨c, hc⟩ := nppg_eq_of_zero hl i hMA hA hu
    exact h c hc

end Resonance

/-! ## The explicit criterion -/

section Explicit

/-- **Content times face pairing, explicit form** (`K` infinite, `l ≠ 0`, `A` homogeneous and
off the square, the product multi-affine): generic agreement iff `A` is not a multiple of the
mirror pairing. Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_mul_homFace_iff_compPair [Infinite K] {l : K} (hl : l ≠ 0) (i : Fin 9)
    {A : MvPolynomial (Fin 8) K} {d : ℕ} (hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (homFace l i).vars, s ∉ A.vars) (hMA : PolyMA (A * homFace l i)) :
    GenericAgree (evalP (A * homFace l i)) ↔ ∀ c : K, A ≠ C c * compPair l i := by
  rw [genericAgree_mul_homFace_iff hl i hh hA hMA]
  constructor
  · rintro ⟨hA0, hU⟩
    exact (pairUpperGen_ne_zero_iff hl i ((polyMA_mul_homFace_iff hl i hA0).mp hMA).1 hA).mp hU
  · intro h
    have hA0 : A ≠ 0 := by simpa using h 0
    exact ⟨hA0,
      (pairUpperGen_ne_zero_iff hl i ((polyMA_mul_homFace_iff hl i hA0).mp hMA).1 hA).mpr h⟩

private theorem nppg_polyMA_compPair (l : K) (i : Fin 9) : PolyMA (compPair l i) := by
  classical
  obtain ⟨h1, -, -, -, -, h6, -⟩ := nppg_comp_ne i
  rw [compPair]
  have hA := nppg_mul (nppg_X (K := K) (compTrip i 0)) (nppg_X (pairSlot i))
    (Finset.disjoint_singleton.mpr h1)
  have hB := nppg_mul (nppg_mul (nppg_C l) (nppg_X (compTrip i 1))
    (Finset.disjoint_empty_left _)) (nppg_X (compTrip i 2))
    (by simpa using h6)
  exact (nppg_add hA hB).1

private theorem nppg_comp_disjoint (i : Fin 9) :
    ∀ s ∈ ({(pairTrip i 0).castSucc, (pairTrip i 1).castSucc, (pairTrip i 2).castSucc, 7} :
      Finset (Fin 8)),
      s ∉ ({compTrip i 0, compTrip i 1, compTrip i 2, pairSlot i} : Finset (Fin 8)) := by
  fin_cases i <;> decide

/-- **The mirror pairing kills generic agreement** (`K` infinite, `l ≠ 0`):
`compPair l i * homFace l i` is a multi-affine quartic product of two nonzero factors without
generic agreement. Project-local. -/
theorem not_genericAgree_compPair_mul_homFace [Infinite K] {l : K} (hl : l ≠ 0) (i : Fin 9) :
    ¬ GenericAgree (evalP (compPair l i * homFace l i)) := by
  have hA : ∀ s ∈ (homFace l i).vars, s ∉ (compPair l i).vars := by
    rw [vars_homFace hl, vars_compPair hl]
    exact nppg_comp_disjoint i
  have hne : compPair l i ≠ 0 := by
    intro h
    have := vars_compPair hl i
    rw [h, vars_0] at this
    exact absurd this.symm (Finset.insert_ne_empty _ _)
  have hMA := (polyMA_mul_homFace_iff hl i hne).mpr ⟨nppg_polyMA_compPair l i, hA⟩
  rw [genericAgree_mul_homFace_iff_compPair hl i (isHomogeneous_compPair l i) hA hMA]
  intro h
  exact h 1 (by rw [C_1, one_mul])

end Explicit

end

end IntegrableSystems.CubeType
