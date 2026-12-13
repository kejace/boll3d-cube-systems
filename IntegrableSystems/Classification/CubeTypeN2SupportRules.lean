module

public import IntegrableSystems.Classification.CubeTypeN2T0Global
public import IntegrableSystems.Classification.CubeTypeN2MoveTwo

/-!
# N2 supports: the remaining cover rules and the support reduction

Blueprint chapter `Classification_CubeTypeN2SupportRules`.

* `mem_vars_rename_gen_two_iff`, `irreducible_rename_gen_two`, `polyMA_rename_gen_two`,
  `genericAgree_rename_gen_two`: the reversal `ρ = Symmetry.gen 2` preserves the standing
  hypotheses.
* `six_mem_vars_of_three_mem_vars` (rule (e)), `not_genericAgree_vars_567`: the reversals of
  rule (b) and of the support `{4, 5, 7}`.
* `upperDetAt`, `eval_upperDetAt`: the cleared split determinant `D_u` at an upper face;
  `upperDetAt_ne_zero_four`, `upperDetAt_ne_zero_one`, `upperDetAt_ne_zero_of_vars_sub_0257`,
  `upperDetAt_ne_zero_of_vars_sub_23567`: nondegenerate upper faces are realized;
  `exists_regular_upperDetAt`: at a regular datum.
* `not_genericAgree_of_move_one`: Move I.
* Cover rules (c) `five_mem_vars_of_one_mem_vars`, (f) `five_mem_vars_of_three_mem_vars`,
  (a) `one_mem_vars_of_zero_mem_vars`, (g) `three_mem_vars_of_zero_mem_vars`,
  (d) `four_mem_vars_of_two_mem_vars`, (d′) `six_mem_vars_of_two_mem_vars`.
* `vars_eq_principalSupport_or_seven`: the support reduction, a generically agreeing
  irreducible multi-affine `R` (infinite field) has a principal support or `{1, …, 7}`.

Scope: cover rules and the support reduction only. No stratum is classified; T1, the N2 cover,
O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — reversal transport -/

section Reversal

variable {R : MvPolynomial (Fin 8) K}

private theorem degreeOf_rename_gen_two (R : MvPolynomial (Fin 8) K) (j : Fin 8) :
    (rename (Symmetry.gen 2) R).degreeOf (Symmetry.gen 2 j) = R.degreeOf j :=
  degreeOf_rename_of_injective (Symmetry.gen 2).injective j

private theorem gen_two_gen_two (j : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 j) = j :=
  Symmetry.genFun_genFun 2 j

/-- **Variables of the reversal**: `j ∈ vars (ρ R) ↔ ρ j ∈ vars R`. Project-local. -/
theorem mem_vars_rename_gen_two_iff (R : MvPolynomial (Fin 8) K) (j : Fin 8) :
    j ∈ (rename (Symmetry.gen 2) R).vars ↔ Symmetry.gen 2 j ∈ R.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero, ← degreeOf_rename_gen_two R,
    gen_two_gen_two]

/-- The reversal of an irreducible polynomial is irreducible. Project-local. -/
theorem irreducible_rename_gen_two (hirr : Irreducible R) :
    Irreducible (rename (Symmetry.gen 2) R) :=
  (MulEquiv.irreducible_iff (renameEquiv K (Symmetry.gen 2)).toMulEquiv).mpr hirr

/-- The reversal of a multi-affine polynomial is multi-affine. Project-local. -/
theorem polyMA_rename_gen_two (hR : PolyMA R) : PolyMA (rename (Symmetry.gen 2) R) := fun v ↦ by
  rw [← gen_two_gen_two v, degreeOf_rename_gen_two]
  exact hR _

/-- The reversal preserves generic agreement. Project-local. -/
theorem genericAgree_rename_gen_two (h : GenericAgree (evalP R)) :
    GenericAgree (evalP (rename (Symmetry.gen 2) R)) := by
  have hev : evalP (rename (Symmetry.gen 2) R) = fun f ↦ evalP R (f ∘ Symmetry.gen 2) := by
    funext f
    rw [evalP, eval_rename]
    rfl
  rw [hev]
  exact (genericAgree_comp_gen_two_iff (evalP R)).mpr h

/-- **Rule (e)**: over an infinite field, an irreducible multi-affine `R` with generic agreement
and `3 ∈ vars R` has `6 ∈ vars R` (rule (b) for the reversal). One cover rule. -/
theorem six_mem_vars_of_three_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h3 : (3 : Fin 8) ∈ R.vars) : (6 : Fin 8) ∈ R.vars := by
  have h1 : (1 : Fin 8) ∈ (rename (Symmetry.gen 2) R).vars := by
    rw [mem_vars_rename_gen_two_iff]; exact h3
  have := four_mem_vars_of_one_mem_vars (irreducible_rename_gen_two hirr)
    (polyMA_rename_gen_two hR) (genericAgree_rename_gen_two h) h1
  rwa [mem_vars_rename_gen_two_iff] at this

/-- **Support `{5, 6, 7}` is excluded**: over an infinite field, no irreducible multi-affine
`R` with `vars R = {5, 6, 7}` has generic agreement (the reversal of `{4, 5, 7}`). -/
theorem not_genericAgree_vars_567 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = {5, 6, 7}) : ¬ GenericAgree (evalP R) := by
  intro h
  refine not_genericAgree_vars_457 (irreducible_rename_gen_two hirr) (polyMA_rename_gen_two hR)
    ?_ (genericAgree_rename_gen_two h)
  ext j
  rw [mem_vars_rename_gen_two_iff, hv]
  fin_cases j <;> decide

end Reversal

/-! ## Project-local Mathlib supplement — nondegenerate upper faces at regular data -/

noncomputable section UpperAt

variable {R : MvPolynomial (Fin 8) K}

/-- The **cleared upper determinant at slot `u`**: the cleared split determinant `D_u` at upper
face `i` (`upperDet` is the case `u = 6`). Project-local. -/
def upperDetAt (R : MvPolynomial (Fin 8) K) (u : Fin 8) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  upperSplit R (splitA₀ R u) i * upperSplit R (splitB₁ R u) i -
    upperSplit R (splitA₁ R u) i * upperSplit R (splitB₀ R u) i

private theorem not_mem_split {t w : Fin 8} (hw : w = t ∨ w = 7) :
    w ∉ (splitA₀ R t).vars ∧ w ∉ (splitA₁ R t).vars ∧ w ∉ (splitB₀ R t).vars ∧
      w ∉ (splitB₁ R t).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := t)
  have hw' : w ∉ (R.vars.erase t).erase 7 := by rcases hw with rfl | rfl <;> simp
  exact ⟨fun h ↦ hw' (h1 h), fun h ↦ hw' (h2 h), fun h ↦ hw' (h3 h), fun h ↦ hw' (h4 h)⟩

private theorem eval_update_notMem {P : MvPolynomial (Fin 8) K} {w : Fin 8} (hP : w ∉ P.vars)
    (f : Fin 8 → K) (s : K) : eval (update f w s) P = eval f P :=
  evalP_congr_vars (P := P) fun v hv ↦ update_of_ne (fun h ↦ hP (by rw [← h]; exact hv)) _ _

/-- **Evaluation of the cleared upper determinant at slot `u`**: with the three entering lower
slopes nonzero, `eval z Ũᵢ = cᵢ(z)² D_u(Uᵢ(z))`. Project-local. -/
theorem eval_upperDetAt (hR : PolyMA R) (z : Fin 11 → K) (u : Fin 8) (i : Fin 4)
    (hreg : ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    eval z (upperDetAt R u i) =
      (∏ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k))) ^ 2 *
        eval ((initialOfCoords z).upperFace (evalP R) i)
          (splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u) := by
  obtain ⟨h1, h2, h3, h4⟩ := not_mem_split (R := R) (t := u) (w := 7) (Or.inr rfl)
  rw [upperDetAt, map_sub, map_mul, map_mul, eval_upperSplit hR (polyMA_splitA₀ R u) z i hreg,
    eval_upperSplit hR (polyMA_splitA₁ R u) z i hreg,
    eval_upperSplit hR (polyMA_splitB₀ R u) z i hreg,
    eval_upperSplit hR (polyMA_splitB₁ R u) z i hreg]
  simp only [evalP, map_sub, map_mul, eval_update_notMem h1, eval_update_notMem h2,
    eval_update_notMem h3, eval_update_notMem h4]
  ring

/-- The denominator `A₁ X_m + B₁` of a slot root, renamed by a face map `c` with `c t = m`, is
nonzero when `D_t ≠ 0`. -/
private theorem splitH_ne_zero {t : Fin 8} {c : Fin 8 → Fin 11} (hc : Injective c) {m : Fin 11}
    (hct : c t = m) (hD : splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t ≠ 0) :
    rename c (splitA₁ R t) * X m + rename c (splitB₁ R t) ≠ 0 := by
  obtain ⟨-, ha, -, hb⟩ := not_mem_split (R := R) (t := t) (w := t) (Or.inl rfl)
  have nm : ∀ P : MvPolynomial (Fin 8) K, t ∉ P.vars → m ∉ (rename c P).vars := by
    intro P hP hm
    obtain ⟨v, hv, hcv⟩ := Finset.mem_image.mp (vars_rename c P hm)
    rw [← hct] at hcv
    exact hP (by rw [← hc hcv]; exact hv)
  intro h0
  obtain ⟨e1, e2⟩ := eq_zero_of_add_X_mul_eq_zero (nm _ hb) (nm _ ha) (by rw [← h0]; ring)
  apply hD
  have hA : splitA₁ R t = 0 := rename_injective c hc (by rw [e2, map_zero])
  have hB : splitB₁ R t = 0 := rename_injective c hc (by rw [e1, map_zero])
  rw [hA, hB]
  ring

/-- **Shared realization core**: solving slot `t` of the three lower faces entering `Uᵢ` (face
maps `c k`, solved coordinates `m k`) for the targets `p (m k)` realizes `Uᵢ` as the renaming
`cU` of a parameter point, so `D_u ≠ 0` gives `Ũᵢ ≠ 0`. -/
private theorem upperDetAt_ne_zero_core [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h7 : R.degreeOf 7 = 1) {t u : Fin 8} (ht : t ≠ 7) (htR : t ∈ R.vars) (hu : u ≠ 7)
    (huR : u ∈ R.vars) (i : Fin 4) (m : Fin 3 → Fin 11) (c : Fin 3 → Fin 8 → Fin 11)
    (cU : Fin 8 → Fin 11) (Φ : (Fin 11 → K) → (Fin 3 → K) → Fin 11 → K)
    (hc : ∀ k, Injective (c k)) (hcU : Injective cU) (hct : ∀ k, c k t = m k)
    (hL : ∀ (p : Fin 11 → K) k v, v ≠ 7 →
      (initialOfCoords p).lowerFace (upperLow i k) v = p (c k v))
    (hLz : ∀ p r k, (initialOfCoords (Φ p r)).lowerFace (upperLow i k) =
      update ((initialOfCoords p).lowerFace (upperLow i k)) t (r k))
    (hU : ∀ p r, (∀ k, solve (evalP R) ((initialOfCoords (Φ p r)).lowerFace (upperLow i k)) =
        p (m k)) → ∀ v, v ≠ 7 → (initialOfCoords (Φ p r)).upperFace (evalP R) i v = p (cU v)) :
    upperDetAt R u i ≠ 0 := by
  have hDt0 := splitDet_ne_zero hirr hR h7 ht htR
  have hDu0 := splitDet_ne_zero hirr hR h7 hu huR
  obtain ⟨-, ha7, -, hb7⟩ := not_mem_split (R := R) (t := t) (w := 7) (Or.inr rfl)
  have hJ : rename cU (splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u) *
      ((∏ k, rename (c k) (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t)) *
        ∏ k, (rename (c k) (splitA₁ R t) * X (m k) + rename (c k) (splitB₁ R t))) ≠ 0 :=
    mul_ne_zero (rename_ne_zero_of_injective hcU hDu0) (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ rename_ne_zero_of_injective (hc k) hDt0)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ splitH_ne_zero (hc k) (hct k) hDt0))
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr hJ
  rw [map_mul, map_mul, map_prod, map_prod] at hp
  have hpU := left_ne_zero_of_mul hp
  have hpD := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (right_ne_zero_of_mul hp))
  have hpH := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hp))
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → Fin 8 → K,
      ∀ k, (initialOfCoords p).lowerFace (upperLow i k) = f k := ⟨_, fun _ ↦ rfl⟩
  have hfL : ∀ k v, v ≠ 7 → p (c k v) = f k v := fun k v hv ↦ by rw [← hf]; exact (hL p k v hv).symm
  have hfD : ∀ k, eval (f k) (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t) ≠ 0 :=
    fun k ↦ by
      rw [← eval_rename_of_eq (c := c k) (z := p) fun v hv ↦
        hfL k v (mem_vars_splitDet hv).2.1]
      exact hpD k (Finset.mem_univ k)
  have hfH : ∀ k, eval (f k) (splitA₁ R t) * p (m k) + eval (f k) (splitB₁ R t) ≠ 0 :=
    fun k ↦ by
      have e1 : eval p (rename (c k) (splitA₁ R t)) = eval (f k) (splitA₁ R t) :=
        eval_rename_of_eq fun v hv ↦ hfL k v fun h ↦ ha7 (by rw [← h]; exact hv)
      have e2 : eval p (rename (c k) (splitB₁ R t)) = eval (f k) (splitB₁ R t) :=
        eval_rename_of_eq fun v hv ↦ hfL k v fun h ↦ hb7 (by rw [← h]; exact hv)
      have := hpH k (Finset.mem_univ k)
      rw [map_add, map_mul, eval_X, e1, e2] at this
      exact this
  obtain ⟨r, hr⟩ : ∃ r : Fin 3 → K, ∀ k, r k = slotRoot R t (f k) (p (m k)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hsl : ∀ k,
      slope (evalP R) ((initialOfCoords (Φ p r)).lowerFace (upperLow i k)) ≠ 0 := fun k ↦ by
    rw [hLz, hf, hr, slope_update_slotRoot hR ht _ (hfH k)]
    exact div_ne_zero (hfD k) (hfH k)
  have hso : ∀ k,
      solve (evalP R) ((initialOfCoords (Φ p r)).lowerFace (upperLow i k)) = p (m k) :=
    fun k ↦ by rw [hLz, hf, hr]; exact solve_update_slotRoot hR ht _ (hfH k) (hfD k)
  intro h0
  have e := eval_upperDetAt hR (Φ p r) u i hsl
  rw [h0, map_zero] at e
  rcases mul_eq_zero.mp e.symm with h1 | h1
  · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsl k) h1
  · apply hpU
    rw [eval_rename_of_eq fun v hv ↦ (hU p r hso v (mem_vars_splitDet hv).2.1).symm]
    exact h1

set_option maxHeartbeats 800000 in
/-- **The realization of `U₄`**: over an infinite field, for irreducible multi-affine `R` with
`deg₇ R = 1` and `4 ∈ vars R`, the cleared determinant `D_u` at upper face `U₄` is nonzero for
every `u ≠ 7` in `vars R`. Project-local. -/
theorem upperDetAt_ne_zero_four [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h7 : R.degreeOf 7 = 1) (h4 : (4 : Fin 8) ∈ R.vars) {u : Fin 8} (hu : u ≠ 7)
    (huR : u ∈ R.vars) : upperDetAt R u 3 ≠ 0 := by
  refine upperDetAt_ne_zero_core hirr hR h7 (t := 4) (by decide) h4 hu huR 3 ![5, 6, 8]
    ![![0, 1, 2, 4, 5, 7, 9, 3], ![0, 1, 3, 4, 6, 7, 10, 2], ![0, 2, 3, 4, 8, 9, 10, 1]]
    ![4, 7, 9, 10, 5, 6, 8, 0]
    (fun p r ↦ update (update (update p 5 (r 0)) 6 (r 1)) 8 (r 2))
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · intro p k v hv
    fin_cases k <;> fin_cases v <;> first
      | exact absurd rfl hv
      | simp [upperLow, Initial.lowerFace, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
          Initial.faceLower₂₃₄, face, initialOfCoords]
  · intro p r k
    fin_cases k <;> funext v <;> fin_cases v <;>
      simp [upperLow, Initial.lowerFace, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face, initialOfCoords]
  · intro p r hs v hv
    set z := update (update (update p 5 (r 0)) 6 (r 1)) 8 (r 2) with hz
    have h0 : solve (evalP R) (initialOfCoords z).faceLower₁₂₄ = p 5 := hs 0
    have h1 : solve (evalP R) (initialOfCoords z).faceLower₁₃₄ = p 6 := hs 1
    have h2 : solve (evalP R) (initialOfCoords z).faceLower₂₃₄ = p 8 := hs 2
    change (initialOfCoords z).faceUpper₄ (evalP R) v = _
    rw [Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, h0, h1, h2]
    fin_cases v <;> first
      | exact absurd rfl hv
      | simp [hz, face, initialOfCoords]

set_option maxHeartbeats 800000 in
/-- **The realization of `U₁`**: over an infinite field, for irreducible multi-affine `R` with
`deg₇ R = 1` and `6 ∈ vars R`, the cleared determinant `D_u` at upper face `U₁` is nonzero for
every `u ≠ 7` in `vars R`. Project-local. -/
theorem upperDetAt_ne_zero_one [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h7 : R.degreeOf 7 = 1) (h6 : (6 : Fin 8) ∈ R.vars) {u : Fin 8} (hu : u ≠ 7)
    (huR : u ∈ R.vars) : upperDetAt R u 0 ≠ 0 := by
  refine upperDetAt_ne_zero_core hirr hR h7 (t := 6) (by decide) h6 hu huR 0 ![8, 9, 10]
    ![![0, 1, 2, 3, 5, 6, 8, 4], ![0, 1, 2, 4, 5, 7, 9, 3], ![0, 1, 3, 4, 6, 7, 10, 2]]
    ![1, 5, 6, 7, 8, 9, 10, 0]
    (fun p r ↦ update (update (update p 8 (r 0)) 9 (r 1)) 10 (r 2))
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · intro p k v hv
    fin_cases k <;> fin_cases v <;> first
      | exact absurd rfl hv
      | simp [upperLow, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, face, initialOfCoords]
  · intro p r k
    fin_cases k <;> funext v <;> fin_cases v <;>
      simp [upperLow, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, face, initialOfCoords]
  · intro p r hs v hv
    set z := update (update (update p 8 (r 0)) 9 (r 1)) 10 (r 2) with hz
    have h0 : solve (evalP R) (initialOfCoords z).faceLower₁₂₃ = p 8 := hs 0
    have h1 : solve (evalP R) (initialOfCoords z).faceLower₁₂₄ = p 9 := hs 1
    have h2 : solve (evalP R) (initialOfCoords z).faceLower₁₃₄ = p 10 := hs 2
    change (initialOfCoords z).faceUpper₁ (evalP R) v = _
    rw [Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, h0, h1, h2]
    fin_cases v <;> first
      | exact absurd rfl hv
      | simp [hz, face, initialOfCoords]

/-- **A regular datum with a nondegenerate upper face**: over an infinite field, for multi-affine
`R` with generic agreement and `Ũᵢ ≠ 0` at slot `u`, some eight-slope regular datum has
`D_u(Uᵢ) ≠ 0`. Project-local. -/
theorem exists_regular_upperDetAt [Infinite K] (hR : PolyMA R) (h : GenericAgree (evalP R))
    {u : Fin 8} {i : Fin 4} (hD : upperDetAt R u i ≠ 0) :
    ∃ z, (initialOfCoords z).EightSlopeRegular (evalP R) ∧
      eval ((initialOfCoords z).upperFace (evalP R) i)
        (splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u) ≠ 0 := by
  obtain ⟨g, hg, hgz⟩ := h
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hg hD)
  rw [map_mul] at hz
  have hr := (hgz z (left_ne_zero_of_mul hz)).1
  have hl := ((eightSlopeRegular_iff _).mp hr).1
  have hz' := right_ne_zero_of_mul hz
  rw [eval_upperDetAt hR z u i fun _ ↦ hl _] at hz'
  exact ⟨z, hr, right_ne_zero_of_mul hz'⟩

end UpperAt

/-! ## Move I and the cover rules (c), (f) -/

section MoveOne

variable {R : MvPolynomial (Fin 8) K}

/-- **Move I**: over an infinite field, for multi-affine `R` with generic agreement, let `z` be
eight-slope regular with `D_u(Uᵢ(z)) ≠ 0`. If varying coordinate `k` moves `Uᵢ` only in slot
`u` and leaves `Uⱼ` fixed (at the positions of `vars R` other than `7`), this is
contradictory. Project-local. -/
theorem not_genericAgree_of_move_one [Infinite K] (hR : PolyMA R) (h : GenericAgree (evalP R))
    {z : Fin 11 → K} (hz : (initialOfCoords z).EightSlopeRegular (evalP R)) {u : Fin 8}
    (hu : u ≠ 7) {i j : Fin 4} (k : Fin 11)
    (hD : eval ((initialOfCoords z).upperFace (evalP R) i)
      (splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u) ≠ 0)
    (hi : ∀ s, ∀ v ∈ R.vars, v ≠ 7 → (initialOfCoords (update z k s)).upperFace (evalP R) i v =
      update ((initialOfCoords z).upperFace (evalP R) i) u s v)
    (hj : ∀ s, ∀ v ∈ R.vars, v ≠ 7 → (initialOfCoords (update z k s)).upperFace (evalP R) j v =
      (initialOfCoords z).upperFace (evalP R) j v) : False := by
  have hQ := multiAffine_evalP hR
  obtain ⟨s, hs, hzs⟩ := exists_update_regular hQ hz k (Set.finite_singleton (z k))
  set f := (initialOfCoords z).upperFace (evalP R) i with hf
  have hr := (eightSlopeRegular_iff _).mp hz
  have hr' := (eightSlopeRegular_iff _).mp hzs
  have hi0 : ∀ v ∈ R.vars, v ≠ 7 → f v = update f u (z k) v := by
    intro v hv hv7
    have := hi (z k) v hv hv7
    rwa [update_eq_self] at this
  have e1 := solve_upperFace_eq_of_genericAgree hQ h _ hr.1 (hr.2 i) (hr.2 j)
  have e2 := solve_upperFace_eq_of_genericAgree hQ h _ hr'.1 (hr'.2 i) (hr'.2 j)
  have hsl : slope (evalP R) (update f u (z k)) ≠ 0 := by
    rw [← slope_congr_vars hi0]; exact hr.2 i
  have hsl' : slope (evalP R) (update f u s) ≠ 0 := by
    rw [← slope_congr_vars (hi s)]; exact hr'.2 i
  have he : solve (evalP R) (update f u s) = solve (evalP R) (update f u (z k)) := by
    rw [← solve_congr_vars (hi s), ← solve_congr_vars hi0, e2, e1, solve_congr_vars (hj s)]
  exact hs (solve_update_split_inj hR hu hD hsl' hsl he)

set_option maxHeartbeats 800000 in
/-- **Rule (c)**: over an infinite field, an irreducible multi-affine `R` with generic
agreement and `1 ∈ vars R` has `5 ∈ vars R`. One cover rule. -/
theorem five_mem_vars_of_one_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h1 : (1 : Fin 8) ∈ R.vars) : (5 : Fin 8) ∈ R.vars := by
  by_contra h5
  have h4 := four_mem_vars_of_one_mem_vars hirr hR h h1
  have h7 := degreeOf_seven_of_genericAgree hR h
  obtain ⟨z, hz, hD⟩ := exists_regular_upperDetAt hR h
    (upperDetAt_ne_zero_four hirr hR h7 h4 (u := 1) (by decide) h1)
  have hw2 : ∀ s, (initialOfCoords (update z 7 s)).x₁₂₄ (evalP R) =
      (initialOfCoords z).x₁₂₄ (evalP R) := by
    intro s
    rw [Initial.x₁₂₄, Initial.x₁₂₄]
    refine solve_congr_vars fun v hv _ ↦ ?_
    fin_cases v
    all_goals first
      | (simp [Initial.faceLower₁₂₄, face, initialOfCoords]; done)
      | exact absurd hv h5
  have hw3 : ∀ s, (initialOfCoords (update z 7 s)).x₁₃₄ (evalP R) =
      (initialOfCoords z).x₁₃₄ (evalP R) := by
    intro s
    rw [Initial.x₁₃₄, Initial.x₁₃₄]
    refine solve_congr_vars fun v hv _ ↦ ?_
    fin_cases v
    all_goals first
      | (simp [Initial.faceLower₁₃₄, face, initialOfCoords]; done)
      | exact absurd hv h5
  refine not_genericAgree_of_move_one hR h hz (u := 1) (by decide) (i := 3) (j := 1) 7 hD ?_ ?_
  · intro s v _ _
    change (initialOfCoords (update z 7 s)).faceUpper₄ (evalP R) v =
      update ((initialOfCoords z).faceUpper₄ (evalP R)) 1 s v
    rw [Initial.faceUpper₄, Initial.faceUpper₄, hw2 s, hw3 s]
    fin_cases v <;> simp [Initial.x₂₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
  · intro s v _ _
    change (initialOfCoords (update z 7 s)).faceUpper₂ (evalP R) v =
      (initialOfCoords z).faceUpper₂ (evalP R) v
    rw [Initial.faceUpper₂, Initial.faceUpper₂, hw2 s]
    fin_cases v <;> simp [Initial.x₁₂₃, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₂₃₄, face, initialOfCoords]

/-- **Rule (f)**: over an infinite field, an irreducible multi-affine `R` with generic
agreement and `3 ∈ vars R` has `5 ∈ vars R` (rule (c) for the reversal). One cover rule. -/
theorem five_mem_vars_of_three_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h3 : (3 : Fin 8) ∈ R.vars) : (5 : Fin 8) ∈ R.vars := by
  have h1 : (1 : Fin 8) ∈ (rename (Symmetry.gen 2) R).vars := by
    rw [mem_vars_rename_gen_two_iff]; exact h3
  have := five_mem_vars_of_one_mem_vars (irreducible_rename_gen_two hirr)
    (polyMA_rename_gen_two hR) (genericAgree_rename_gen_two h) h1
  rwa [mem_vars_rename_gen_two_iff] at this

end MoveOne

/-! ## The realization of `U₁` on `{0, 2, 5, 7}` and rules (a), (g) -/

noncomputable section RuleA

variable {R : MvPolynomial (Fin 8) K}

private theorem seven_notMem_slopePoly (hR : PolyMA R) : (7 : Fin 8) ∉ (slopePoly R).vars := by
  rw [slopePoly_eq_split hR (t := 0) (by decide)]
  obtain ⟨a0, a1, -, -⟩ := not_mem_split (R := R) (t := 0) (w := 7) (Or.inr rfl)
  intro h
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h | h
  · exact a0 h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
    · exact a1 h
    · rw [vars_X] at h
      simp at h

private theorem eval_rename_slopePoly (hR : PolyMA R) {c : Fin 8 → Fin 11} {z : Fin 11 → K}
    {L : Fin 8 → K} (hc : ∀ v, v ≠ 7 → z (c v) = L v) :
    eval z (rename c (slopePoly R)) = slope (evalP R) L := by
  rw [eval_rename_of_eq fun v hv ↦ hc v fun h ↦ seven_notMem_slopePoly hR (by rw [← h]; exact hv),
    eval_slopePoly]

set_option maxHeartbeats 1600000 in
/-- **The realization of `U₁` on `{0, 2, 5, 7}`**: over an infinite field, for irreducible
multi-affine `R` with `deg₇ R = 1`, `vars R ⊆ {0, 2, 5, 7}` and `0 ∈ vars R`, the cleared
determinant `D₀` at upper face `U₁` is nonzero. Proved by sweeping `x₁₄` (which moves `w₂`)
instead of the cleared substitution of the blueprint. Project-local. -/
theorem upperDetAt_ne_zero_of_vars_sub_0257 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h7 : R.degreeOf 7 = 1) (hvars : R.vars ⊆ {0, 2, 5, 7}) (h0 : (0 : Fin 8) ∈ R.vars) :
    upperDetAt R 0 0 ≠ 0 := by
  intro hU
  have hD0 := splitDet_ne_zero hirr hR h7 (t := 0) (by decide) h0
  have h7R : (7 : Fin 8) ∈ R.vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
  have hS0 := slopePoly_ne_zero_of_mem hR h7R
  have hv25 : ∀ v ∈ (splitA₀ R 0 * splitB₁ R 0 - splitA₁ R 0 * splitB₀ R 0).vars,
      v = 2 ∨ v = 5 := by
    intro v hv
    obtain ⟨hv0, hv7, hvR⟩ := mem_vars_splitDet hv
    have := hvars hvR
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd rfl hv0
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hv7
  -- the three entering slopes as polynomials in the coordinates
  set H₀ : MvPolynomial (Fin 11) K := rename ![0, 1, 2, 3, 5, 6, 8, 4] (slopePoly R) *
    rename ![0, 1, 2, 4, 5, 7, 9, 3] (slopePoly R) *
    rename ![0, 1, 3, 4, 6, 7, 10, 2] (slopePoly R) with hH₀
  have hH₀0 : H₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (rename_ne_zero_of_injective (by decide) hS0)
      (rename_ne_zero_of_injective (by decide) hS0)) (rename_ne_zero_of_injective (by decide) hS0)
  have hsl : ∀ z, eval z H₀ ≠ 0 →
      ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 0 k)) ≠ 0 := by
    intro z hz k
    rw [hH₀, map_mul, map_mul] at hz
    have e0 : eval z (rename ![0, 1, 2, 3, 5, 6, 8, 4] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₁₂₃ := eval_rename_slopePoly hR fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₁₂₃, face, initialOfCoords]
    have e1 : eval z (rename ![0, 1, 2, 4, 5, 7, 9, 3] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₁₂₄ := eval_rename_slopePoly hR fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    have e2 : eval z (rename ![0, 1, 3, 4, 6, 7, 10, 2] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₁₃₄ := eval_rename_slopePoly hR fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₁₃₄, face, initialOfCoords]
    rw [e0, e1, e2] at hz
    fin_cases k
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul hz)
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    · exact right_ne_zero_of_mul hz
  have hzero : ∀ z, eval z H₀ ≠ 0 → eval ((initialOfCoords z).upperFace (evalP R) 0)
      (splitA₀ R 0 * splitB₁ R 0 - splitA₁ R 0 * splitB₀ R 0) = 0 := by
    intro z hz
    have e := eval_upperDetAt hR z 0 0 (hsl z hz)
    rw [hU, map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsl z hz k))
  have hpos2 : ∀ z : Fin 11 → K, (initialOfCoords z).upperFace (evalP R) 0 2 = z 6 := by
    intro z; simp [Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords]
  apply hD0
  by_cases h5 : (5 : Fin 8) ∈ R.vars
  · have hD5 := splitDet_ne_zero hirr hR h7 (t := 5) (by decide) h5
    have hD57 : (7 : Fin 8) ∉ (splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5).vars :=
      fun hv ↦ (mem_vars_splitDet hv).2.1 rfl
    set H := H₀ * rename ![0, 1, 2, 4, 5, 7, 9, 3]
      (splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5) with hH
    have hH0 : H ≠ 0 := mul_ne_zero hH₀0 (rename_ne_zero_of_injective (by decide) hD5)
    have hL : ∀ (z : Fin 11 → K) s, (initialOfCoords (update z 7 s)).faceLower₁₂₄ =
        update (initialOfCoords z).faceLower₁₂₄ 5 s := by
      intro z s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    have hHH₀ : ∀ z, eval z H ≠ 0 → eval z H₀ ≠ 0 := fun z hz ↦ by
      rw [hH, map_mul] at hz; exact left_ne_zero_of_mul hz
    have sweep : ∀ z, eval z H ≠ 0 → ∀ a, eval (update ((initialOfCoords z).upperFace
        (evalP R) 0) 5 a) (splitA₀ R 0 * splitB₁ R 0 - splitA₁ R 0 * splitB₀ R 0) = 0 := by
      intro z hz a
      have hzD : eval (initialOfCoords z).faceLower₁₂₄
          (splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5) ≠ 0 := by
        have hz' := hz
        rw [hH, map_mul] at hz'
        have hz'' := right_ne_zero_of_mul hz'
        rwa [eval_rename_of_eq (L := (initialOfCoords z).faceLower₁₂₄) fun v hv ↦ by
          have hv7 : v ≠ 7 := fun h ↦ hD57 (by rw [← h]; exact hv)
          fin_cases v <;> first | exact absurd rfl hv7 |
            simp [Initial.faceLower₁₂₄, face, initialOfCoords]] at hz''
      refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz 7)
        (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 5 s)) ?_
        (fun s hs ↦ ?_) a
      · intro s hs s' hs' he
        have hr := hsl _ (hHH₀ _ hs) 1
        have hr' := hsl _ (hHH₀ _ hs') 1
        change slope (evalP R) (initialOfCoords (update z 7 s)).faceLower₁₂₄ ≠ 0 at hr
        change slope (evalP R) (initialOfCoords (update z 7 s')).faceLower₁₂₄ ≠ 0 at hr'
        rw [hL] at hr hr'
        exact solve_update_split_inj hR (by decide) hzD hr hr' he
      · rw [← hzero _ (hHH₀ _ hs)]
        refine evalP_congr_vars fun v hv ↦ ?_
        rcases hv25 v hv with rfl | rfl
        · rw [update_of_ne (by decide), hpos2, hpos2, update_of_ne (by decide)]
        · rw [update_self]
          show _ = (initialOfCoords (update z 7 s)).x₁₂₄ (evalP R)
          rw [Initial.x₁₂₄, hL]
    refine eq_zero_of_forall_eval_comp hH0 {2} (c := ![0, 1, 6, 2, 3, 4, 5, 7]) (by decide)
      fun z hz p hp ↦ ?_
    rw [← sweep z hz (p 5)]
    refine evalP_congr_vars fun v hv ↦ ?_
    rcases hv25 v hv with rfl | rfl
    · rw [update_of_ne (by decide), hpos2, hp 2 (by simp)]
      rfl
    · rw [update_self]
  · refine eq_zero_of_forall_eval_comp hH₀0 {2} (c := ![0, 1, 6, 2, 3, 4, 5, 7]) (by decide)
      fun z hz p hp ↦ ?_
    rw [← hzero z hz]
    refine evalP_congr_vars fun v hv ↦ ?_
    rcases hv25 v hv with rfl | rfl
    · rw [hpos2, hp 2 (by simp)]
      rfl
    · exact absurd (mem_vars_splitDet hv).2.2 h5

set_option maxHeartbeats 800000 in
/-- Move I along `x₁` for rule (a): with `1 ∉ vars R`, a nonzero `Ũ₁` at slot `0` is
contradictory. -/
private theorem false_of_upperDetAt_zero_zero [Infinite K] (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h1 : (1 : Fin 8) ∉ R.vars) (hD : upperDetAt R 0 0 ≠ 0) :
    False := by
  obtain ⟨z, hz, hDz⟩ := exists_regular_upperDetAt hR h hD
  have hw : ∀ s, (initialOfCoords (update z 1 s)).x₁₂₃ (evalP R) =
        (initialOfCoords z).x₁₂₃ (evalP R) ∧
      (initialOfCoords (update z 1 s)).x₁₂₄ (evalP R) = (initialOfCoords z).x₁₂₄ (evalP R) ∧
      (initialOfCoords (update z 1 s)).x₁₃₄ (evalP R) = (initialOfCoords z).x₁₃₄ (evalP R) := by
    intro s
    refine ⟨?_, ?_, ?_⟩
    · rw [Initial.x₁₂₃, Initial.x₁₂₃]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | (simp [Initial.faceLower₁₂₃, face, initialOfCoords]; done)
        | exact absurd hv h1
    · rw [Initial.x₁₂₄, Initial.x₁₂₄]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | (simp [Initial.faceLower₁₂₄, face, initialOfCoords]; done)
        | exact absurd hv h1
    · rw [Initial.x₁₃₄, Initial.x₁₃₄]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | (simp [Initial.faceLower₁₃₄, face, initialOfCoords]; done)
        | exact absurd hv h1
  refine not_genericAgree_of_move_one hR h hz (u := 0) (by decide) (i := 0) (j := 1) 1 hDz ?_ ?_
  · intro s v _ _
    change (initialOfCoords (update z 1 s)).faceUpper₁ (evalP R) v =
      update ((initialOfCoords z).faceUpper₁ (evalP R)) 0 s v
    obtain ⟨e1, e2, e3⟩ := hw s
    rw [Initial.faceUpper₁, Initial.faceUpper₁, e1, e2, e3]
    fin_cases v <;> simp [face, initialOfCoords]
  · intro s v _ _
    change (initialOfCoords (update z 1 s)).faceUpper₂ (evalP R) v =
      (initialOfCoords z).faceUpper₂ (evalP R) v
    obtain ⟨e1, e2, -⟩ := hw s
    rw [Initial.faceUpper₂, Initial.faceUpper₂, e1, e2]
    fin_cases v <;> simp [Initial.x₂₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]

set_option maxHeartbeats 800000 in
/-- Move I along `x₄` for rule (a): with `3 ∉ vars R`, a nonzero `Ũ₄` at slot `0` is
contradictory. -/
private theorem false_of_upperDetAt_zero_three [Infinite K] (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h3 : (3 : Fin 8) ∉ R.vars) (hD : upperDetAt R 0 3 ≠ 0) :
    False := by
  obtain ⟨z, hz, hDz⟩ := exists_regular_upperDetAt hR h hD
  have hw : ∀ s, (initialOfCoords (update z 4 s)).x₁₂₄ (evalP R) =
        (initialOfCoords z).x₁₂₄ (evalP R) ∧
      (initialOfCoords (update z 4 s)).x₁₃₄ (evalP R) = (initialOfCoords z).x₁₃₄ (evalP R) ∧
      (initialOfCoords (update z 4 s)).x₂₃₄ (evalP R) = (initialOfCoords z).x₂₃₄ (evalP R) := by
    intro s
    refine ⟨?_, ?_, ?_⟩
    · rw [Initial.x₁₂₄, Initial.x₁₂₄]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | (simp [Initial.faceLower₁₂₄, face, initialOfCoords]; done)
        | exact absurd hv h3
    · rw [Initial.x₁₃₄, Initial.x₁₃₄]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | (simp [Initial.faceLower₁₃₄, face, initialOfCoords]; done)
        | exact absurd hv h3
    · rw [Initial.x₂₃₄, Initial.x₂₃₄]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | (simp [Initial.faceLower₂₃₄, face, initialOfCoords]; done)
        | exact absurd hv h3
  refine not_genericAgree_of_move_one hR h hz (u := 0) (by decide) (i := 3) (j := 0) 4 hDz ?_ ?_
  · intro s v _ _
    change (initialOfCoords (update z 4 s)).faceUpper₄ (evalP R) v =
      update ((initialOfCoords z).faceUpper₄ (evalP R)) 0 s v
    obtain ⟨e1, e2, e3⟩ := hw s
    rw [Initial.faceUpper₄, Initial.faceUpper₄, e1, e2, e3]
    fin_cases v <;> simp [face, initialOfCoords]
  · intro s v _ _
    change (initialOfCoords (update z 4 s)).faceUpper₁ (evalP R) v =
      (initialOfCoords z).faceUpper₁ (evalP R) v
    obtain ⟨e1, e2, -⟩ := hw s
    rw [Initial.faceUpper₁, Initial.faceUpper₁, e1, e2]
    fin_cases v <;> simp [Initial.x₁₂₃, Initial.faceLower₁₂₃, face, initialOfCoords]

/-- **Rule (a)**: over an infinite field, an irreducible multi-affine `R` with generic
agreement and `0 ∈ vars R` has `1 ∈ vars R`. One cover rule. -/
theorem one_mem_vars_of_zero_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h0 : (0 : Fin 8) ∈ R.vars) : (1 : Fin 8) ∈ R.vars := by
  by_contra h1
  have h7 := degreeOf_seven_of_genericAgree hR h
  by_cases h6 : (6 : Fin 8) ∈ R.vars
  · exact false_of_upperDetAt_zero_zero hR h h1
      (upperDetAt_ne_zero_one hirr hR h7 h6 (by decide) h0)
  have h3 : (3 : Fin 8) ∉ R.vars := fun h3 ↦ h6 (six_mem_vars_of_three_mem_vars hirr hR h h3)
  by_cases h4 : (4 : Fin 8) ∈ R.vars
  · exact false_of_upperDetAt_zero_three hR h h3
      (upperDetAt_ne_zero_four hirr hR h7 h4 (by decide) h0)
  refine false_of_upperDetAt_zero_zero hR h h1
    (upperDetAt_ne_zero_of_vars_sub_0257 hirr hR h7 (fun v hv ↦ ?_) h0)
  fin_cases v
  all_goals first
    | decide
    | exact absurd hv h1
    | exact absurd hv h3
    | exact absurd hv h4
    | exact absurd hv h6

/-- **Rule (g)**: over an infinite field, an irreducible multi-affine `R` with generic
agreement and `0 ∈ vars R` has `3 ∈ vars R` (rule (a) for the reversal). One cover rule. -/
theorem three_mem_vars_of_zero_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h0 : (0 : Fin 8) ∈ R.vars) : (3 : Fin 8) ∈ R.vars := by
  have h0' : (0 : Fin 8) ∈ (rename (Symmetry.gen 2) R).vars := by
    rw [mem_vars_rename_gen_two_iff]; exact h0
  have := one_mem_vars_of_zero_mem_vars (irreducible_rename_gen_two hirr)
    (polyMA_rename_gen_two hR) (genericAgree_rename_gen_two h) h0'
  rwa [mem_vars_rename_gen_two_iff] at this

end RuleA

/-! ## The realization of `U₂` on `{2, 3, 5, 6, 7}` and rules (d), (d′) -/

noncomputable section RuleD

variable {R : MvPolynomial (Fin 8) K}

/-- **Sweep**: if moving coordinate `k` moves slot `t` of the face `L` and so moves only position
`pos` of `G` (through the solve of `L`), and `P` vanishes at `G z` on the good locus of `H`, then
`P` vanishes at `G z` with any value at `pos` (an infinite field, `D_t(L z) ≠ 0` on the locus). -/
private theorem sweep_slot [Infinite K] (hR : PolyMA R) {H : MvPolynomial (Fin 11) K}
    {P : MvPolynomial (Fin 8) K} {t pos : Fin 8} (ht : t ≠ 7) {k : Fin 11}
    {L G : (Fin 11 → K) → Fin 8 → K} (hL : ∀ z s, L (update z k s) = update (L z) t s)
    (hG : ∀ z s, ∀ v ∈ P.vars,
      G (update z k s) v = update (G z) pos (solve (evalP R) (L (update z k s))) v)
    (hsl : ∀ z, eval z H ≠ 0 → slope (evalP R) (L z) ≠ 0)
    (hDt : ∀ z, eval z H ≠ 0 →
      eval (L z) (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t) ≠ 0)
    (hzero : ∀ z, eval z H ≠ 0 → eval (G z) P = 0) :
    ∀ z, eval z H ≠ 0 → ∀ a, eval (update (G z) pos a) P = 0 := by
  intro z hz a
  refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz k)
    (φ := fun s ↦ solve (evalP R) (update (L z) t s)) ?_ (fun s hs ↦ ?_) a
  · intro s hs s' hs' he
    have hr := hsl _ hs
    have hr' := hsl _ hs'
    rw [hL] at hr hr'
    exact solve_update_split_inj hR ht (hDt z hz) hr hr' he
  · rw [← hzero _ hs]
    refine evalP_congr_vars fun v hv ↦ ?_
    rw [hG z s v hv, hL]

set_option maxHeartbeats 1600000 in
/-- **The realization of `U₂` on `{2, 3, 5, 6, 7}`**: over an infinite field, for irreducible
multi-affine `R` with `deg₇ R = 1`, `vars R ⊆ {2, 3, 5, 6, 7}` and `2 ∈ vars R`, the cleared
determinant `D₂` at upper face `U₂` is nonzero. Proved by sweeping `x₁₄` (moving `w₂`) and
`x₃₄` (moving `w₄`) instead of the double cleared substitution of the blueprint. -/
theorem upperDetAt_ne_zero_of_vars_sub_23567 [Infinite K] (hirr : Irreducible R)
    (hR : PolyMA R) (h7 : R.degreeOf 7 = 1) (hvars : R.vars ⊆ {2, 3, 5, 6, 7})
    (h2 : (2 : Fin 8) ∈ R.vars) : upperDetAt R 2 1 ≠ 0 := by
  intro hU
  have hD2 := splitDet_ne_zero hirr hR h7 (t := 2) (by decide) h2
  have h7R : (7 : Fin 8) ∈ R.vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
  have hS0 := slopePoly_ne_zero_of_mem hR h7R
  have hv356 : ∀ v ∈ (splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2).vars,
      v = 3 ∨ v = 5 ∨ v = 6 := by
    intro v hv
    obtain ⟨hv2, hv7, hvR⟩ := mem_vars_splitDet hv
    have := hvars hvR
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hv2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hv7
  -- the three entering slopes and the two sweep determinants as polynomials in the coordinates
  have hDt : ∀ t : Fin 8, t ≠ 7 → ∀ c : Fin 8 → Fin 11, Injective c → (t ∈ R.vars →
      rename c (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t) ≠ 0) := by
    intro t ht c hc htR
    exact rename_ne_zero_of_injective hc (splitDet_ne_zero hirr hR h7 ht htR)
  set H₀ : MvPolynomial (Fin 11) K := rename ![0, 1, 2, 3, 5, 6, 8, 4] (slopePoly R) *
    rename ![0, 1, 2, 4, 5, 7, 9, 3] (slopePoly R) *
    rename ![0, 2, 3, 4, 8, 9, 10, 1] (slopePoly R) with hH₀
  set H₅ : MvPolynomial (Fin 11) K := if (5 : Fin 8) ∈ R.vars then
    rename ![0, 1, 2, 4, 5, 7, 9, 3] (splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5)
    else 1 with hH₅
  set H₆ : MvPolynomial (Fin 11) K := if (6 : Fin 8) ∈ R.vars then
    rename ![0, 2, 3, 4, 8, 9, 10, 1] (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6)
    else 1 with hH₆
  set H := H₀ * H₅ * H₆ with hH
  have hH0 : H ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (rename_ne_zero_of_injective (by decide) hS0)
      (rename_ne_zero_of_injective (by decide) hS0)) (rename_ne_zero_of_injective (by decide) hS0))
      ?_) ?_
    · rw [hH₅]; split_ifs with h5
      · exact hDt 5 (by decide) _ (by decide) h5
      · exact one_ne_zero
    · rw [hH₆]; split_ifs with h6
      · exact hDt 6 (by decide) _ (by decide) h6
      · exact one_ne_zero
  have hHH₀ : ∀ z, eval z H ≠ 0 → eval z H₀ ≠ 0 := fun z hz ↦ by
    rw [hH, map_mul, map_mul] at hz; exact left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hHH₅ : ∀ z, eval z H ≠ 0 → eval z H₅ ≠ 0 := fun z hz ↦ by
    rw [hH, map_mul, map_mul] at hz; exact right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hHH₆ : ∀ z, eval z H ≠ 0 → eval z H₆ ≠ 0 := fun z hz ↦ by
    rw [hH, map_mul] at hz; exact right_ne_zero_of_mul hz
  have hsl : ∀ z, eval z H₀ ≠ 0 →
      ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 1 k)) ≠ 0 := by
    intro z hz k
    rw [hH₀, map_mul, map_mul] at hz
    have e0 : eval z (rename ![0, 1, 2, 3, 5, 6, 8, 4] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₁₂₃ := eval_rename_slopePoly hR fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₁₂₃, face, initialOfCoords]
    have e1 : eval z (rename ![0, 1, 2, 4, 5, 7, 9, 3] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₁₂₄ := eval_rename_slopePoly hR fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    have e2 : eval z (rename ![0, 2, 3, 4, 8, 9, 10, 1] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₂₃₄ := eval_rename_slopePoly hR fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₂₃₄, face, initialOfCoords]
    rw [e0, e1, e2] at hz
    fin_cases k
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul hz)
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    · exact right_ne_zero_of_mul hz
  have hzero : ∀ z, eval z H ≠ 0 → eval ((initialOfCoords z).upperFace (evalP R) 1)
      (splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2) = 0 := by
    intro z hz
    have e := eval_upperDetAt hR z 2 1 (hsl z (hHH₀ z hz))
    rw [hU, map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsl z (hHH₀ z hz) k))
  -- Stage I: sweep `x₁₄`, moving `w₂` (position 5 of `U₂`).
  have stageI : ∀ z, eval z H ≠ 0 → ∀ a, eval (update ((initialOfCoords z).upperFace
      (evalP R) 1) 5 a) (splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2) = 0 := by
    by_cases h5 : (5 : Fin 8) ∈ R.vars
    · refine sweep_slot hR (t := 5) (by decide) (k := 7)
        (L := fun z ↦ (initialOfCoords z).faceLower₁₂₄) ?_ ?_ ?_ ?_ hzero
      · intro z s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
      · intro z s v _
        fin_cases v <;> simp [Initial.upperFace, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄,
          Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₂₃₄, face, initialOfCoords]
      · exact fun z hz ↦ hsl z (hHH₀ z hz) 1
      · intro z hz
        have hz5 := hHH₅ z hz
        simp only [hH₅, h5, ↓reduceIte] at hz5
        rwa [eval_rename_of_eq (L := (initialOfCoords z).faceLower₁₂₄) fun v hv ↦ by
          have hv7 : v ≠ 7 := (mem_vars_splitDet hv).2.1
          fin_cases v <;> first | exact absurd rfl hv7 |
            simp [Initial.faceLower₁₂₄, face, initialOfCoords]] at hz5
    · intro z hz a
      rw [← hzero z hz]
      refine evalP_congr_vars fun v hv ↦ update_of_ne ?_ _ _
      rintro rfl
      exact h5 (mem_vars_splitDet hv).2.2
  -- Stage II: sweep `x₃₄`, moving `w₄` (position 6 of `U₂`).
  have stageII : ∀ z, eval z H ≠ 0 → ∀ a b, eval (update (update ((initialOfCoords z).upperFace
      (evalP R) 1) 5 a) 6 b) (splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2) = 0 := by
    intro z hz a
    by_cases h6 : (6 : Fin 8) ∈ R.vars
    · refine sweep_slot hR (t := 6) (by decide) (k := 10)
        (L := fun z ↦ (initialOfCoords z).faceLower₂₃₄)
        (G := fun z ↦ update ((initialOfCoords z).upperFace (evalP R) 1) 5 a) ?_ ?_ ?_ ?_
        (fun z hz ↦ stageI z hz a) z hz
      · intro z s; funext i; fin_cases i <;> simp [Initial.faceLower₂₃₄, face, initialOfCoords]
      · intro z s v _
        fin_cases v <;> simp [Initial.upperFace, Initial.faceUpper₂, Initial.x₁₂₃,
          Initial.x₁₂₄, Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, face,
          initialOfCoords]
      · exact fun z hz ↦ hsl z (hHH₀ z hz) 2
      · intro z hz
        have hz6 := hHH₆ z hz
        simp only [hH₆, h6, ↓reduceIte] at hz6
        rwa [eval_rename_of_eq (L := (initialOfCoords z).faceLower₂₃₄) fun v hv ↦ by
          have hv7 : v ≠ 7 := (mem_vars_splitDet hv).2.1
          fin_cases v <;> first | exact absurd rfl hv7 |
            simp [Initial.faceLower₂₃₄, face, initialOfCoords]] at hz6
    · intro b
      rw [← stageI z hz a]
      refine evalP_congr_vars fun v hv ↦ update_of_ne ?_ _ _
      rintro rfl
      exact h6 (mem_vars_splitDet hv).2.2
  apply hD2
  refine eq_zero_of_forall_eval_comp hH0 {3} (c := ![0, 1, 2, 9, 3, 4, 5, 6]) (by decide)
    fun z hz p hp ↦ ?_
  rw [← stageII z hz (p 5) (p 6)]
  refine evalP_congr_vars fun v hv ↦ ?_
  rcases hv356 v hv with rfl | rfl | rfl
  · rw [update_of_ne (by decide), update_of_ne (by decide), hp 3 (by simp)]
    simp [Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords]
  · rw [update_of_ne (by decide), update_self]
  · rw [update_self]

set_option maxHeartbeats 800000 in
/-- **Rule (d)**: over an infinite field, an irreducible multi-affine `R` with generic
agreement and `2 ∈ vars R` has `4 ∈ vars R`. One cover rule. -/
theorem four_mem_vars_of_two_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h2 : (2 : Fin 8) ∈ R.vars) : (4 : Fin 8) ∈ R.vars := by
  by_contra h4
  have h7 := degreeOf_seven_of_genericAgree hR h
  have h1 : (1 : Fin 8) ∉ R.vars := fun h1 ↦ h4 (four_mem_vars_of_one_mem_vars hirr hR h h1)
  have h0 : (0 : Fin 8) ∉ R.vars := fun h0 ↦ h1 (one_mem_vars_of_zero_mem_vars hirr hR h h0)
  have hvars : R.vars ⊆ {2, 3, 5, 6, 7} := fun v hv ↦ by
    fin_cases v
    all_goals first
      | decide
      | exact absurd hv h0
      | exact absurd hv h1
      | exact absurd hv h4
  obtain ⟨z, hz, hD⟩ := exists_regular_upperDetAt hR h
    (upperDetAt_ne_zero_of_vars_sub_23567 hirr hR h7 hvars h2)
  have hw4 : ∀ s, (initialOfCoords (update z 8 s)).x₂₃₄ (evalP R) =
      (initialOfCoords z).x₂₃₄ (evalP R) := by
    intro s
    rw [Initial.x₂₃₄, Initial.x₂₃₄]
    refine solve_congr_vars fun v hv _ ↦ ?_
    fin_cases v
    all_goals first
      | (simp [Initial.faceLower₂₃₄, face, initialOfCoords]; done)
      | exact absurd hv h4
  refine not_genericAgree_of_move_one hR h hz (u := 2) (by decide) (i := 1) (j := 0) 8 hD ?_ ?_
  · intro s v hv _
    change (initialOfCoords (update z 8 s)).faceUpper₂ (evalP R) v =
      update ((initialOfCoords z).faceUpper₂ (evalP R)) 2 s v
    rw [Initial.faceUpper₂, Initial.faceUpper₂, hw4 s]
    fin_cases v
    all_goals first
      | exact absurd hv h4
      | simp [Initial.x₁₂₄, Initial.faceLower₁₂₄, face, initialOfCoords]
  · intro s v hv _
    change (initialOfCoords (update z 8 s)).faceUpper₁ (evalP R) v =
      (initialOfCoords z).faceUpper₁ (evalP R) v
    rw [Initial.faceUpper₁, Initial.faceUpper₁]
    fin_cases v
    all_goals first
      | exact absurd hv h4
      | simp [Initial.x₁₂₄, Initial.x₁₃₄, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, face,
          initialOfCoords]

/-- **Rule (d′)**: over an infinite field, an irreducible multi-affine `R` with generic
agreement and `2 ∈ vars R` has `6 ∈ vars R` (rule (d) for the reversal). One cover rule. -/
theorem six_mem_vars_of_two_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h2 : (2 : Fin 8) ∈ R.vars) : (6 : Fin 8) ∈ R.vars := by
  have h2' : (2 : Fin 8) ∈ (rename (Symmetry.gen 2) R).vars := by
    rw [mem_vars_rename_gen_two_iff]; exact h2
  have := four_mem_vars_of_two_mem_vars (irreducible_rename_gen_two hirr)
    (polyMA_rename_gen_two hR) (genericAgree_rename_gen_two h) h2'
  rwa [mem_vars_rename_gen_two_iff] at this

end RuleD

/-! ## The support reduction -/

section Support

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
/-- The finite combinatorics of the support reduction: a support containing `7` that satisfies
the cover rules (a)–(h′) and avoids the excluded intervals is principal or `{1, …, 7}`. -/
private theorem support_comb : ∀ S : Finset (Fin 8), 7 ∈ S →
    (0 ∈ S → 1 ∈ S) → (0 ∈ S → 3 ∈ S) → (1 ∈ S → 4 ∈ S) → (3 ∈ S → 6 ∈ S) →
    (1 ∈ S → 5 ∈ S) → (3 ∈ S → 5 ∈ S) → (2 ∈ S → 4 ∈ S) → (2 ∈ S → 6 ∈ S) →
    (1 ∈ S → 6 ∈ S → 2 ∈ S) → (3 ∈ S → 4 ∈ S → 2 ∈ S) →
    ¬ (S ⊆ {1, 2, 4, 5, 6, 7} ∧ 1 ∈ S ∧ 2 ∈ S ∧ 6 ∈ S) →
    ¬ (S ⊆ {2, 3, 4, 5, 6, 7} ∧ 2 ∈ S ∧ 3 ∈ S ∧ 4 ∈ S) →
    ¬ (S ⊆ {4, 5, 6, 7} ∧ 4 ∈ S ∧ 6 ∈ S) → ¬ (S ⊆ {2, 4, 5, 6, 7} ∧ 2 ∈ S ∧ 5 ∈ S) →
    S ≠ {4, 5, 7} → S ≠ {5, 6, 7} →
    (∃ u, S = principalSupport u) ∨ S = {1, 2, 3, 4, 5, 6, 7} := by
  decide

/-- **Support reduction**: over an infinite field, an irreducible multi-affine `R` with generic
agreement has a principal support or the support `{1, …, 7}`. Not a classification of any
stratum; the principal strata, T1 on `{1, …, 7}`, the N2 cover, O2 and BHCC stay open. -/
theorem vars_eq_principalSupport_or_seven [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h : GenericAgree (evalP R)) :
    (∃ u, R.vars = principalSupport u) ∨ R.vars = {1, 2, 3, 4, 5, 6, 7} := by
  have h7 := degreeOf_seven_of_genericAgree hR h
  exact support_comb R.vars (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
    (one_mem_vars_of_zero_mem_vars hirr hR h) (three_mem_vars_of_zero_mem_vars hirr hR h)
    (four_mem_vars_of_one_mem_vars hirr hR h) (six_mem_vars_of_three_mem_vars hirr hR h)
    (five_mem_vars_of_one_mem_vars hirr hR h) (five_mem_vars_of_three_mem_vars hirr hR h)
    (four_mem_vars_of_two_mem_vars hirr hR h) (six_mem_vars_of_two_mem_vars hirr hR h)
    (two_mem_vars_of_one_six_mem_vars hirr hR h) (two_mem_vars_of_three_four_mem_vars hirr hR h)
    (fun ⟨hs, h1, h2, h6⟩ ↦ not_genericAgree_of_flatten hirr hR hs h1 h2 h6 h)
    (fun ⟨hs, h2, h3, h4⟩ ↦ not_genericAgree_of_flatten_rev hirr hR hs h2 h3 h4 h)
    (fun ⟨hs, h4, h6⟩ ↦ not_genericAgree_of_vars_sub_4567 hirr hR hs h4 h6 h)
    (fun ⟨hs, h2, h5⟩ ↦ not_genericAgree_of_vars_sub_24567 hirr hR hs h2 h5 h)
    (fun hv ↦ not_genericAgree_vars_457 hirr hR hv h)
    (fun hv ↦ not_genericAgree_vars_567 hirr hR hv h)

end Support

end IntegrableSystems.CubeType
