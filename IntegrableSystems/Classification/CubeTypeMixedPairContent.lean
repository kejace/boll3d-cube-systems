module

public import IntegrableSystems.Classification.CubeTypeHomRedPairCover
public import IntegrableSystems.Classification.CubeTypeOddSupportComplete

/-!
# Generic agreement of arbitrary (mixed-degree) content times a face pairing

For any multiaffine content `A` off the square of the face pairing `homFace l i` (`l ≠ 0`),
over any infinite field, `A * homFace l i` generically agrees iff `A` is not a scalar multiple of
the mirror pairing `compPair l i`. The homogeneity hypothesis of the existing criterion
`genericAgree_mul_homFace_iff_compPair` is removed: the upper face values are homogeneous of
degree one in the initial data, so a common scaling of a point where the cleared polynomials
`pairUpperGen` do not vanish produces a regular point for arbitrary content.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedPairContent

open Function Finset MvPolynomial
open HomRedSqPull OddSupportComplete

noncomputable section

variable {K : Type*} [Field K]

private theorem eval_congr_vars {A : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun s hs _ ↦ by simpa using h s hs) rfl

private theorem upper_low (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (u : Fin 4) (s : ℕ)
    (h : s < 4) :
    (initialOfCoords z).upperFace Q u ⟨s, by omega⟩ = z (upperIdx u ⟨s, h⟩) := by
  interval_cases s <;> fin_cases u <;> rfl

private theorem upper_solved (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (u : Fin 4) (e : Fin 3) :
    (initialOfCoords z).upperFace Q u ⟨4 + e, by omega⟩ =
      solve Q ((initialOfCoords z).lowerFace (upperLow u e)) := by
  fin_cases u <;> fin_cases e <;> rfl

private theorem lower_idx (z : Fin 11 → K) (j : Fin 4) (k : Fin 7) :
    (initialOfCoords z).lowerFace j k.castSucc = z (lowerIdx j k) := by
  fin_cases j <;> fin_cases k <;> rfl

private theorem pairSlot_eq (i : Fin 9) : pairSlot i = ⟨4 + pairLow i, by omega⟩ := by
  fin_cases i <;> rfl

private theorem off_square (i : Fin 9) (s : Fin 8) (h4 : 4 ≤ (s : ℕ)) (ht : s ≠ pairSlot i) :
    s ∈ ({(pairTrip i 0).castSucc, (pairTrip i 1).castSucc, (pairTrip i 2).castSucc, 7} :
      Finset (Fin 8)) := by
  revert s
  fin_cases i <;> decide

/-- On a slot off the square, the cleared substitution is the denominator times the upper face
value. No homogeneity is used. -/
private theorem eval_pairSub {l : K} (hl : l ≠ 0) (i : Fin 9) (z : Fin 11 → K) (u : Fin 4)
    (hz : eval z (pairDen i u) ≠ 0) (s : Fin 8) (hs : s ∉ (homFace l i).vars) :
    eval z (pairSub l i u s) =
      eval z (pairDen i u) * (initialOfCoords z).upperFace (evalP (homFace l i)) u s := by
  rw [vars_homFace hl] at hs
  by_cases h4 : (s : ℕ) < 4
  · have e := upper_low (evalP (homFace l i)) z u s h4
    simp only [Fin.eta] at e
    simp [pairSub, h4, e]
  · by_cases ht : s = pairSlot i
    · subst ht
      have hw : eval z (pairSub l i u (pairSlot i)) = -(l * eval z (pairNum i u)) := by
        simp [pairSub, h4]
      rw [hw, pairSlot_eq i, upper_solved]
      have hp : (initialOfCoords z).lowerFace (upperLow u (pairLow i))
          (pairTrip i 0).castSucc ≠ 0 := by
        rw [lower_idx]; simpa [pairDen] using hz
      rw [solve_homFace l i hp, lower_idx, lower_idx, lower_idx]
      have hz0 : z (lowerIdx (upperLow u (pairLow i)) (pairTrip i 0)) ≠ 0 := by
        simpa [pairDen] using hz
      simp only [pairDen, pairNum, eval_X, map_mul]
      field_simp
    · exact absurd (off_square i s (by omega) ht) hs

/-- Upper face values off the square are homogeneous of degree one in the initial data. -/
private theorem upperFace_scale {l : K} (hl : l ≠ 0) (i : Fin 9) (z : Fin 11 → K)
    (hz : ∀ k, z k ≠ 0) {t : K} (ht : t ≠ 0) (u : Fin 4) (s : Fin 8)
    (hs : s ∉ (homFace l i).vars) :
    (initialOfCoords (fun k ↦ t * z k)).upperFace (evalP (homFace l i)) u s =
      t * (initialOfCoords z).upperFace (evalP (homFace l i)) u s := by
  rw [vars_homFace hl] at hs
  by_cases h4 : (s : ℕ) < 4
  · have e := upper_low (evalP (homFace l i)) z u s h4
    have e' := upper_low (evalP (homFace l i)) (fun k ↦ t * z k) u s h4
    simp only [Fin.eta] at e e'
    rw [e, e']
  · by_cases hps : s = pairSlot i
    · subst hps
      rw [pairSlot_eq i, upper_solved, upper_solved]
      have hp : (initialOfCoords z).lowerFace (upperLow u (pairLow i))
          (pairTrip i 0).castSucc ≠ 0 := by rw [lower_idx]; exact hz _
      have hp' : (initialOfCoords (fun k ↦ t * z k)).lowerFace (upperLow u (pairLow i))
          (pairTrip i 0).castSucc ≠ 0 := by rw [lower_idx]; exact mul_ne_zero ht (hz _)
      rw [solve_homFace l i hp, solve_homFace l i hp', lower_idx, lower_idx, lower_idx,
        lower_idx, lower_idx, lower_idx]
      have := hz (lowerIdx (upperLow u (pairLow i)) (pairTrip i 0))
      field_simp
    · exact absurd (off_square i s (by omega) hps) hs

private theorem lowerFace_scale (z : Fin 11 → K) (t : K) (j : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).lowerFace j =
      fun s ↦ t * (initialOfCoords z).lowerFace j s := by
  funext s
  fin_cases j <;> fin_cases s <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords]

private theorem upperFace_mul' {A R : (Fin 8 → K) → K} (hA : ∀ f y, A (update f 7 y) = A f)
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

private theorem eval_line (A : MvPolynomial (Fin 8) K) (c : Fin 8 → K) (t : K) :
    eval (fun _ : Fin 1 ↦ t) (aeval (fun s ↦ C (c s) * X 0) A) = evalP A (fun s ↦ c s * t) := by
  rw [eval_aeval_eq]
  simp [evalP]

private theorem polyMA_homFace' (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  intro v
  rcases eq_or_ne l 0 with rfl | hl
  · fin_cases i <;> simp [homFace] <;>
      exact (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X]; split_ifs <;> omega)
  · have := (polyMA_mul_homFace_iff hl i (one_ne_zero (α := MvPolynomial (Fin 8) K))).mpr
      ⟨fun w ↦ by simp, fun s _ ↦ by simp⟩ v
    simpa using this

/-- **Sufficiency for arbitrary content.** If `A` is not a scalar multiple of the mirror
pairing, `A * homFace l i` generically agrees. -/
theorem genericAgree_of_not_compPair [Infinite K] {l : K} (hl : l ≠ 0) (i : Fin 9)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hdis : ∀ s ∈ (homFace l i).vars, s ∉ A.vars)
    (hc : ∀ c : K, A ≠ C c * compPair l i) : GenericAgree (evalP (A * homFace l i)) := by
  have hA0 : A ≠ 0 := by simpa using hc 0
  have h7 : (7 : Fin 8) ∉ A.vars := hdis 7 (by rw [vars_homFace hl]; simp)
  have hA7 : ∀ f y, evalP A (update f 7 y) = evalP A f :=
    evalP_update_seven (by
      by_contra h0; exact h7 (mem_vars_iff_degreeOf_ne_zero.mpr h0))
  have hMA : PolyMA (A * homFace l i) := (polyMA_mul_homFace_iff hl i hA0).mpr ⟨hA, hdis⟩
  have key : evalP (A * homFace l i) = fun f ↦ evalP A f * evalP (homFace l i) f :=
    evalP_mul A _
  have hAR : MultiAffine fun f ↦ evalP A f * evalP (homFace l i) f :=
    key ▸ multiAffine_evalP hMA
  have hR : GenericAgree (evalP (homFace l i)) :=
    genericAgree_of_homQuadNF ⟨1, one_ne_zero, Or.inr (Or.inr ⟨l, hl, i, by simp⟩)⟩
  have hU := (pairUpperGen_ne_zero_iff hl i hA hdis).mpr hc
  rw [key, genericAgree_mul_iff hA7 (multiAffine_evalP (polyMA_homFace' l i)) hAR]
  refine ⟨hR, ?_⟩
  -- a point where the coordinates, lower values and cleared upper values are nonzero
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
  set H := evalP (homFace l i)
  have hzl : ∀ j, evalP A ((initialOfCoords z).lowerFace j) ≠ 0 := fun j ↦ by
    rw [← eval_prodLower]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz)) j
      (mem_univ j)
  have hzu : ∀ u, evalP A (fun s ↦ (initialOfCoords z).upperFace H u s *
      eval z (pairDen i u)) ≠ 0 := fun u ↦ by
    have hδ : eval z (pairDen i u) ≠ 0 := by simpa [pairDen] using hzk _
    have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) u (mem_univ u)
    rw [pairUpperGen, eval_aeval_eq] at h
    rw [evalP]
    rwa [eval_congr_vars (g := fun s ↦ eval z (pairSub l i u s)) fun s hs ↦ by
      rw [eval_pairSub hl i z u hδ s fun h ↦ hdis s h hs, mul_comm]]
  -- a common scaling `t` keeping every value nonzero
  let Rt : MvPolynomial (Fin 1) K := X 0 *
    (∏ u, aeval (fun s ↦ C ((initialOfCoords z).upperFace H u s) * X 0) A) *
    ∏ j, aeval (fun s ↦ C ((initialOfCoords z).lowerFace j s) * X 0) A
  have hRt : Rt ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (X_ne_zero 0) (Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ eval z (pairDen i u), by
        rw [eval_line]; exact hzu u⟩
    · exact exists_eval_ne_zero_iff.mp ⟨fun _ ↦ 1, by
        rw [eval_line]; simpa using hzl j⟩
  obtain ⟨tv, htv⟩ := exists_eval_ne_zero_iff.mpr hRt
  simp only [Rt, map_mul, map_prod, eval_X] at htv
  have htv' : ∀ x : Fin 1, tv x = tv 0 := fun x ↦ by fin_cases x; rfl
  have htf : tv = fun _ ↦ tv 0 := funext htv'
  rw [htf] at htv
  set t := tv 0
  have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul htv)
  have hup_t : ∀ u, evalP A (fun s ↦ (initialOfCoords z).upperFace H u s * t) ≠ 0 := fun u ↦ by
    have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul htv)) u
      (mem_univ u)
    rwa [eval_line] at this
  have hlow_t : ∀ j, evalP A (fun s ↦ (initialOfCoords z).lowerFace j s * t) ≠ 0 := fun j ↦ by
    have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul htv) j (mem_univ j)
    rwa [eval_line] at this
  -- the scaled point
  set z' : Fin 11 → K := fun k ↦ t * z k
  have hzk' : ∀ k, z' k ≠ 0 := fun k ↦ mul_ne_zero ht0 (hzk k)
  have hzl' : ∀ j, evalP A ((initialOfCoords z').lowerFace j) ≠ 0 := fun j ↦ by
    rw [lowerFace_scale]
    convert hlow_t j using 2
    funext s; ring
  have hzu' : ∀ u, evalP A ((initialOfCoords z').upperFace H u) ≠ 0 := fun u ↦ by
    have e : evalP A ((initialOfCoords z').upperFace H u) =
        evalP A (fun s ↦ (initialOfCoords z).upperFace H u s * t) :=
      eval_congr_vars fun s hs ↦ by
        rw [upperFace_scale hl i z hzk ht0 u s fun h ↦ hdis s h hs, mul_comm]
    rw [e]; exact hup_t u
  have hAN : (initialOfCoords z').AllNonzero :=
    ⟨hzk' 0, hzk' 1, hzk' 2, hzk' 3, hzk' 4, hzk' 5, hzk' 6, hzk' 7, hzk' 8, hzk' 9, hzk' 10⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := eightSlopeRegular_homFace hl i hAN
  set v := initialOfCoords z'
  have s1 : slope (fun f ↦ evalP A f * H f) v.faceLower₁₂₃ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl' 0) r1
  have s2 : slope (fun f ↦ evalP A f * H f) v.faceLower₁₂₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl' 1) r2
  have s3 : slope (fun f ↦ evalP A f * H f) v.faceLower₁₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl' 2) r3
  have s4 : slope (fun f ↦ evalP A f * H f) v.faceLower₂₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl' 3) r4
  have rr : ∀ u, slope H (v.upperFace H u) ≠ 0 := by
    intro u; fin_cases u
    exacts [r5, r6, r7, r8]
  have hup : ∀ u, slope (fun f ↦ evalP A f * H f)
      (v.upperFace (fun f ↦ evalP A f * H f) u) ≠ 0 := fun u ↦ by
    rw [upperFace_mul' hA7 s1 s2 s3 s4, slope_mul_of_indep hA7]
    exact mul_ne_zero (hzu' u) (rr u)
  exact ⟨v, s1, s2, s3, s4, hup 0, hup 1, hup 2, hup 3⟩

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {κ : K} (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)),
    Or.inl ⟨κ, hκ, ?_⟩⟩
  ext f
  simp [evalP]

/-- **Exact generic agreement for arbitrary content on a face pairing.** For every multiaffine
`A` off the square of `homFace l i` (`l ≠ 0`), over any infinite field, with no homogeneity
hypothesis: generic agreement iff `A` is not a scalar multiple of the mirror pairing. -/
theorem genericAgree_mixed_pair_product_iff [Infinite K] {l : K} (hl : l ≠ 0) (i : Fin 9)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) :
    GenericAgree (evalP (A * homFace l i)) ↔ ∀ c : K, A ≠ C c * compPair l i := by
  have hdis : ∀ s ∈ (homFace l i).vars, s ∉ A.vars :=
    fun s hs hm ↦ mem_compl.mp (hU hm) (vars_homFace_subset l i hs)
  refine ⟨fun hG c hc ↦ ?_, genericAgree_of_not_compPair hl i hA hdis⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ne_zero_of_genericAgree_evalP hG (by rw [hc, C_0, zero_mul, zero_mul])
  · apply not_genericAgree_compPair_mul_homFace (K := K) hl i
    have hQ : PolyMA (compPair l i * homFace l i) := by
      have hP : PolyMA (A * homFace l i) := by
        by_cases hz : A = 0
        · simp [hz, PolyMA]
        · exact (polyMA_mul_homFace_iff hl i hz).mpr ⟨hA, hdis⟩
      rw [hc, mul_assoc] at hP
      intro v
      have e : compPair l i * homFace l i = C c⁻¹ * (C c * (compPair l i * homFace l i)) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
      rw [e]
      exact (degreeOf_C_mul_le _ v _).trans (hP v)
    have hs := declared_scalar hQ hc0
    rw [hc, mul_assoc] at hG
    exact (genericAgree_iff_of_u0DeclEquiv hs).mpr hG

end

end IntegrableSystems.CubeType.MixedPairContent
