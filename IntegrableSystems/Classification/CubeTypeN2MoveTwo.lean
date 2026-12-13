module

public import IntegrableSystems.Classification.CubeTypeN2Coincide

/-!
# N2 support: the move-II supports and cover rule (h)

Forward test only (vertex `7` solved), for irreducible polynomial cube equations
`R ∈ K[X₀, …, X₇]` of degree at most one in every variable (`PolyMA`), over an infinite field
(blueprint chapter `Classification_CubeTypeN2MoveTwo`).

* `faceMap`, `faceMap_injective`, `eval_rename_faceMap`: the coordinate maps of the four lower
  faces, and evaluation of a renamed polynomial at a lower face.
* `not_genericAgree_of_vars_sub_4567`, `not_genericAgree_vars_4567`: no generic agreement when
  `vars R ⊆ {4,5,6,7}` with `4, 6 ∈ vars R`; in particular the support `{4,5,6,7}` is excluded.
* `not_genericAgree_of_vars_sub_24567`, `not_genericAgree_vars_24567`: no generic agreement when
  `vars R ⊆ {2,4,5,6,7}` with `2, 5 ∈ vars R`; in particular the support `{2,4,5,6,7}`.
* `two_mem_vars_of_one_six_mem_vars`: cover rule (h), `1, 6 ∈ vars R → 2 ∈ vars R` under generic
  agreement; `two_mem_vars_of_three_four_mem_vars`: its reversal (h′), `3, 4 ∈ vars R → 2 ∈ vars R`;
  `not_genericAgree_vars_14567`, `not_genericAgree_vars_34567`, `not_genericAgree_vars_134567`.

Scope: support exclusions over infinite fields for irreducible multi-affine `R` only. The cover
rules (a), (c)–(g) and the support `{1, …, 7}` stay open, so the support statement is still open.
Not an N2 classification, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — face coordinate maps -/

section FaceMap

/-- The coordinates read by the lower faces `123, 124, 134, 234`: position `i < 7` of lower face
`ℓ` is the coordinate `faceMap ℓ i` of the initial datum; position `7` goes to a coordinate not on
the face (so that the map is injective). -/
def faceMap : Fin 4 → Fin 8 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8, 4], ![0, 1, 2, 4, 5, 7, 9, 3], ![0, 1, 3, 4, 6, 7, 10, 2],
    ![0, 2, 3, 4, 8, 9, 10, 1]]

/-- Each face coordinate map is injective (a finite check). -/
theorem faceMap_injective (ℓ : Fin 4) : Injective (faceMap ℓ) := by
  fin_cases ℓ <;> decide

/-- **Renaming along a face map**: for `7 ∉ vars P`, evaluating `rename (faceMap ℓ) P` at the
coordinates `z` is evaluating `P` at lower face `ℓ` of the datum `initialOfCoords z`. -/
theorem eval_rename_faceMap {P : MvPolynomial (Fin 8) K} (hP : (7 : Fin 8) ∉ P.vars)
    (z : Fin 11 → K) (ℓ : Fin 4) :
    eval z (rename (faceMap ℓ) P) = eval ((initialOfCoords z).lowerFace ℓ) P := by
  refine eval_rename_of_eq fun v hv ↦ ?_
  fin_cases ℓ <;> fin_cases v
  all_goals first
    | (simp [faceMap, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]; done)
    | exact absurd hv hP

end FaceMap

/-! ## Move II -/

section MoveTwo

variable {R : MvPolynomial (Fin 8) K}

set_option maxHeartbeats 1600000 in
/-- **Supports inside `{4,5,6,7}` through `4` and `6`**: over an infinite field, no irreducible
multi-affine `R` with `vars R ⊆ {4,5,6,7}` and `4, 6 ∈ vars R` has generic agreement. A support
exclusion only; not an N2 classification. -/
theorem not_genericAgree_of_vars_sub_4567 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars ⊆ {4, 5, 6, 7}) (h4 : (4 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) :
    ¬ GenericAgree (evalP R) := by
  intro h
  have hQ := multiAffine_evalP hR
  have h7 := degreeOf_seven_of_genericAgree hR h
  obtain ⟨D, hD_def⟩ : ∃ D, D = splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6 :=
    ⟨_, rfl⟩
  obtain ⟨D₄, hD₄_def⟩ : ∃ D, D = splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4 :=
    ⟨_, rfl⟩
  have hD : D ≠ 0 := by rw [hD_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h6
  have hD₄ : D₄ ≠ 0 := by rw [hD₄_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h4
  have hD7 : (7 : Fin 8) ∉ D.vars := fun hv ↦ (mem_vars_splitDet (hD_def ▸ hv)).2.1 rfl
  have hD₄7 : (7 : Fin 8) ∉ D₄.vars := fun hv ↦ (mem_vars_splitDet (hD₄_def ▸ hv)).2.1 rfl
  -- `D₆` reads only positions `4, 5`.
  have hDc : ∀ p q : Fin 8 → K, p 4 = q 4 → p 5 = q 5 → eval p D = eval q D := by
    intro p q e4 e5
    refine evalP_congr_vars (P := D) fun v hv ↦ ?_
    obtain ⟨hv6, hv7, hvR⟩ := mem_vars_splitDet (hD_def ▸ hv)
    have hvR' := hvars hvR
    fin_cases v
    all_goals first
      | exact e4
      | exact e5
      | exact absurd rfl hv6
      | exact absurd rfl hv7
      | exact absurd hvR' (by decide)
  -- Step 1: at a regular datum with `D₆(top₁ face) ≠ 0`, `w₃ = w₄`.
  have step1 : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      eval ((initialOfCoords z).faceUpper₁ (evalP R)) D ≠ 0 →
        (initialOfCoords z).x₁₃₄ (evalP R) = (initialOfCoords z).x₂₃₄ (evalP R) := by
    intro z hz hDz
    have hg6 : update ((initialOfCoords z).faceUpper₁ (evalP R)) 6
        ((initialOfCoords z).x₁₃₄ (evalP R)) = (initialOfCoords z).faceUpper₁ (evalP R) := by
      rw [update_eq_self_iff]; simp [Initial.faceUpper₁, face]
    have hc : ∀ v ∈ R.vars, v ≠ 7 → update ((initialOfCoords z).faceUpper₁ (evalP R)) 6
        ((initialOfCoords z).x₂₃₄ (evalP R)) v = (initialOfCoords z).faceUpper₂ (evalP R) v := by
      intro v hv hv7
      have hvR' := hvars hv
      fin_cases v
      all_goals first
        | exact absurd rfl hv7
        | exact absurd hvR' (by decide)
        | simp [Initial.faceUpper₁, Initial.faceUpper₂, face]
    have ha := (agree_of_genericAgree hQ h _ hz).1
    have hu : slope (evalP R) (update ((initialOfCoords z).faceUpper₁ (evalP R)) 6
        ((initialOfCoords z).x₁₃₄ (evalP R))) ≠ 0 := by
      rw [hg6]; exact hz.2.2.2.2.1
    have hu' : slope (evalP R) (update ((initialOfCoords z).faceUpper₁ (evalP R)) 6
        ((initialOfCoords z).x₂₃₄ (evalP R))) ≠ 0 := by
      rw [slope_congr_vars hc]; exact hz.2.2.2.2.2.1
    have e : solve (evalP R) (update ((initialOfCoords z).faceUpper₁ (evalP R)) 6
        ((initialOfCoords z).x₁₃₄ (evalP R))) = solve (evalP R)
          (update ((initialOfCoords z).faceUpper₁ (evalP R)) 6
            ((initialOfCoords z).x₂₃₄ (evalP R))) := by
      rw [hg6, solve_congr_vars hc]; exact ha
    exact solve_update_split_inj hR (by decide) (by rw [← hD_def]; exact hDz) hu hu' e
  -- Step 2: vary `x₂₃`; `w₁` sweeps out the line at position `4`.
  set H₁ := regPoly (evalP R) * rename (faceMap 3) D₄ * rename (faceMap 0) D with hH₁
  have hgood₁ : ∀ z, eval z H₁ ≠ 0 → (initialOfCoords z).EightSlopeRegular (evalP R) ∧
      eval (initialOfCoords z).faceLower₂₃₄ D₄ ≠ 0 ∧
        eval (initialOfCoords z).faceLower₁₂₃ D ≠ 0 := by
    intro z hz
    rw [hH₁, map_mul, map_mul] at hz
    refine ⟨(eval_regPoly_ne_zero_iff hQ z).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
      ?_, ?_⟩
    · have := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
      rw [eval_rename_faceMap hD₄7] at this
      exact this
    · have := right_ne_zero_of_mul hz
      rw [eval_rename_faceMap hD7] at this
      exact this
  have step2 : ∀ z, eval z H₁ ≠ 0 → ∀ a,
      eval (update ((initialOfCoords z).faceUpper₁ (evalP R)) 4 a) D = 0 := by
    intro z hz
    obtain ⟨hzr, hz3, hz0⟩ := hgood₁ z hz
    have hL0 : ∀ s, (initialOfCoords (update z 8 s)).faceLower₁₂₃ =
        update (initialOfCoords z).faceLower₁₂₃ 6 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₃, face, initialOfCoords]
    have hL3 : ∀ s, (initialOfCoords (update z 8 s)).faceLower₂₃₄ =
        update (initialOfCoords z).faceLower₂₃₄ 4 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₂₃₄, face, initialOfCoords]
    have hL1 : ∀ s, (initialOfCoords (update z 8 s)).faceLower₁₂₄ =
        (initialOfCoords z).faceLower₁₂₄ := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    have hL2 : ∀ s, (initialOfCoords (update z 8 s)).faceLower₁₃₄ =
        (initialOfCoords z).faceLower₁₃₄ := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₃₄, face, initialOfCoords]
    have hF : ∀ s, (initialOfCoords (update z 8 s)).faceUpper₁ (evalP R) =
        update ((initialOfCoords z).faceUpper₁ (evalP R)) 4
          (solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 6 s)) := by
      intro s
      have hx1 : (initialOfCoords (update z 8 s)).x₁₂₃ (evalP R) =
          solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 6 s) := by
        rw [Initial.x₁₂₃, hL0]
      have hx2 : (initialOfCoords (update z 8 s)).x₁₂₄ (evalP R) =
          (initialOfCoords z).x₁₂₄ (evalP R) := by
        rw [Initial.x₁₂₄, Initial.x₁₂₄, hL1]
      have hx3 : (initialOfCoords (update z 8 s)).x₁₃₄ (evalP R) =
          (initialOfCoords z).x₁₃₄ (evalP R) := by
        rw [Initial.x₁₃₄, Initial.x₁₃₄, hL2]
      simp only [Initial.faceUpper₁, hx1, hx2, hx3]
      funext i; fin_cases i <;> simp [face, initialOfCoords]
    have hinj₄ : Set.InjOn
        (fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₂₃₄ 4 s))
        {s | (initialOfCoords (update z 8 s)).EightSlopeRegular (evalP R)} := by
      intro s hs s' hs' he
      have hr := hs.2.2.2.1
      have hr' := hs'.2.2.2.1
      rw [hL3] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD₄_def]; exact hz3) hr hr' he
    have hinj₀ : Set.InjOn
        (fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 6 s))
        {s | (initialOfCoords (update z 8 s)).EightSlopeRegular (evalP R)} := by
      intro s hs s' hs' he
      have hr := hs.1
      have hr' := hs'.1
      rw [hL0] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD_def]; exact hz0) hr hr' he
    have hfin : {s | s ∈ {s | (initialOfCoords (update z 8 s)).EightSlopeRegular (evalP R)} ∧
        solve (evalP R) (update (initialOfCoords z).faceLower₂₃₄ 4 s) =
          (initialOfCoords z).x₁₃₄ (evalP R)}.Finite :=
      Set.Subsingleton.finite fun s hs s' hs' ↦ hinj₄ hs.1 hs'.1 (hs.2.trans hs'.2.symm)
    refine eval_update_eq_zero_of_injOn ((infinite_update_regular hQ hzr 8).sdiff hfin)
      (hinj₀.mono Set.sdiff_subset) fun s hs ↦ ?_
    by_contra hne
    refine hs.2 ⟨hs.1, ?_⟩
    have e := step1 _ hs.1 (by rw [hF]; exact hne)
    rw [Initial.x₁₃₄, Initial.x₂₃₄, hL2, hL3] at e
    exact e.symm
  -- Step 3: vary `x₂₄`; `w₂` sweeps out the line at position `5`.
  set H₂ := H₁ * rename (faceMap 1) D with hH₂
  have step3 : ∀ z, eval z H₂ ≠ 0 → ∀ a b,
      eval (update (update ((initialOfCoords z).faceUpper₁ (evalP R)) 4 a) 5 b) D = 0 := by
    intro z hz a
    rw [hH₂, map_mul] at hz
    have hz1 := left_ne_zero_of_mul hz
    have hz2 := right_ne_zero_of_mul hz
    rw [eval_rename_faceMap hD7] at hz2
    have hL : ∀ s, (initialOfCoords (update z 9 s)).faceLower₁₂₄ =
        update (initialOfCoords z).faceLower₁₂₄ 6 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz1 9)
      (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 6 s)) ?_
      fun s hs ↦ ?_
    · intro s hs s' hs' he
      have hr := (hgood₁ _ hs).1.2.1
      have hr' := (hgood₁ _ hs').1.2.1
      rw [hL] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD_def]; exact hz2) hr hr' he
    · refine (hDc _ _ (by simp) ?_).trans (step2 _ hs a)
      simp [Initial.faceUpper₁, Initial.x₁₂₄, hL, face]
  -- Conclusion: `D₆` vanishes everywhere.
  have hH₂0 : H₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ((genericAgree_iff hQ).mp h).1
      (rename_ne_zero_of_injective (faceMap_injective 3) hD₄))
      (rename_ne_zero_of_injective (faceMap_injective 0) hD))
      (rename_ne_zero_of_injective (faceMap_injective 1) hD)
  apply hD
  refine eq_zero_of_forall_eval_comp hH₂0 ∅ (faceMap_injective 0) fun z hz p _ ↦ ?_
  exact (hDc p (update (update ((initialOfCoords z).faceUpper₁ (evalP R)) 4 (p 4)) 5 (p 5))
    (by simp) (by simp)).trans (step3 z hz _ _)

/-- **The support `{4,5,6,7}` is excluded**: over an infinite field, no irreducible multi-affine
`R` with `vars R = {4,5,6,7}` has generic agreement. Not an N2 classification. -/
theorem not_genericAgree_vars_4567 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars = {4, 5, 6, 7}) : ¬ GenericAgree (evalP R) :=
  not_genericAgree_of_vars_sub_4567 hirr hR hvars.le (by rw [hvars]; decide)
    (by rw [hvars]; decide)

set_option maxHeartbeats 1600000 in
/-- **Supports inside `{2,4,5,6,7}` through `2` and `5`**: over an infinite field, no irreducible
multi-affine `R` with `vars R ⊆ {2,4,5,6,7}` and `2, 5 ∈ vars R` has generic agreement. A
support exclusion only; not an N2 classification. -/
theorem not_genericAgree_of_vars_sub_24567 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars ⊆ {2, 4, 5, 6, 7}) (h2 : (2 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) :
    ¬ GenericAgree (evalP R) := by
  intro h
  have hQ := multiAffine_evalP hR
  have h7 := degreeOf_seven_of_genericAgree hR h
  obtain ⟨D, hD_def⟩ : ∃ D, D = splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5 :=
    ⟨_, rfl⟩
  obtain ⟨D₂, hD₂_def⟩ : ∃ D, D = splitA₀ R 2 * splitB₁ R 2 - splitA₁ R 2 * splitB₀ R 2 :=
    ⟨_, rfl⟩
  have hD : D ≠ 0 := by rw [hD_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h5
  have hD₂ : D₂ ≠ 0 := by rw [hD₂_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h2
  have hD7 : (7 : Fin 8) ∉ D.vars := fun hv ↦ (mem_vars_splitDet (hD_def ▸ hv)).2.1 rfl
  have hD₂7 : (7 : Fin 8) ∉ D₂.vars := fun hv ↦ (mem_vars_splitDet (hD₂_def ▸ hv)).2.1 rfl
  -- `D₅` reads only positions `2, 4, 6`.
  have hDc : ∀ p q : Fin 8 → K, p 2 = q 2 → p 4 = q 4 → p 6 = q 6 → eval p D = eval q D := by
    intro p q e2 e4 e6
    refine evalP_congr_vars (P := D) fun v hv ↦ ?_
    obtain ⟨hv5, hv7, hvR⟩ := mem_vars_splitDet (hD_def ▸ hv)
    have hvR' := hvars hvR
    fin_cases v
    all_goals first
      | exact e2
      | exact e4
      | exact e6
      | exact absurd rfl hv5
      | exact absurd rfl hv7
      | exact absurd hvR' (by decide)
  -- Step 1: at a regular datum with `D₅(top₂ face) ≠ 0`, `w₂ = w₃`.
  have step1 : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      eval ((initialOfCoords z).faceUpper₂ (evalP R)) D ≠ 0 →
        (initialOfCoords z).x₁₂₄ (evalP R) = (initialOfCoords z).x₁₃₄ (evalP R) := by
    intro z hz hDz
    have hg5 : update ((initialOfCoords z).faceUpper₂ (evalP R)) 5
        ((initialOfCoords z).x₁₂₄ (evalP R)) = (initialOfCoords z).faceUpper₂ (evalP R) := by
      rw [update_eq_self_iff]; simp [Initial.faceUpper₂, face]
    have hc : ∀ v ∈ R.vars, v ≠ 7 → update ((initialOfCoords z).faceUpper₂ (evalP R)) 5
        ((initialOfCoords z).x₁₃₄ (evalP R)) v = (initialOfCoords z).faceUpper₃ (evalP R) v := by
      intro v hv hv7
      have hvR' := hvars hv
      fin_cases v
      all_goals first
        | exact absurd rfl hv7
        | exact absurd hvR' (by decide)
        | simp [Initial.faceUpper₂, Initial.faceUpper₃, face, initialOfCoords]
    have ha := (agree_of_genericAgree hQ h _ hz)
    have hu : slope (evalP R) (update ((initialOfCoords z).faceUpper₂ (evalP R)) 5
        ((initialOfCoords z).x₁₂₄ (evalP R))) ≠ 0 := by
      rw [hg5]; exact hz.2.2.2.2.2.1
    have hu' : slope (evalP R) (update ((initialOfCoords z).faceUpper₂ (evalP R)) 5
        ((initialOfCoords z).x₁₃₄ (evalP R))) ≠ 0 := by
      rw [slope_congr_vars hc]; exact hz.2.2.2.2.2.2.1
    have e : solve (evalP R) (update ((initialOfCoords z).faceUpper₂ (evalP R)) 5
        ((initialOfCoords z).x₁₂₄ (evalP R))) = solve (evalP R)
          (update ((initialOfCoords z).faceUpper₂ (evalP R)) 5
            ((initialOfCoords z).x₁₃₄ (evalP R))) := by
      rw [hg5, solve_congr_vars hc]; exact ha.1.symm.trans ha.2.1
    exact solve_update_split_inj hR (by decide) (by rw [← hD_def]; exact hDz) hu hu' e
  -- Step 2: vary `x₂`; `w₁` sweeps out the line at position `4`.
  set H₁ := regPoly (evalP R) * rename (faceMap 1) D₂ * rename (faceMap 0) D₂ with hH₁
  have hgood₁ : ∀ z, eval z H₁ ≠ 0 → (initialOfCoords z).EightSlopeRegular (evalP R) ∧
      eval (initialOfCoords z).faceLower₁₂₄ D₂ ≠ 0 ∧
        eval (initialOfCoords z).faceLower₁₂₃ D₂ ≠ 0 := by
    intro z hz
    rw [hH₁, map_mul, map_mul] at hz
    refine ⟨(eval_regPoly_ne_zero_iff hQ z).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
      ?_, ?_⟩
    · have := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
      rw [eval_rename_faceMap hD₂7] at this
      exact this
    · have := right_ne_zero_of_mul hz
      rw [eval_rename_faceMap hD₂7] at this
      exact this
  have step2 : ∀ z, eval z H₁ ≠ 0 → ∀ a,
      eval (update ((initialOfCoords z).faceUpper₂ (evalP R)) 4 a) D = 0 := by
    intro z hz
    obtain ⟨hzr, hz1, hz0⟩ := hgood₁ z hz
    have hL0 : ∀ s, (initialOfCoords (update z 2 s)).faceLower₁₂₃ =
        update (initialOfCoords z).faceLower₁₂₃ 2 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₃, face, initialOfCoords]
    have hL1 : ∀ s, (initialOfCoords (update z 2 s)).faceLower₁₂₄ =
        update (initialOfCoords z).faceLower₁₂₄ 2 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    have hL2 : ∀ s, (initialOfCoords (update z 2 s)).faceLower₁₃₄ =
        (initialOfCoords z).faceLower₁₃₄ := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₃₄, face, initialOfCoords]
    have hx4 : ∀ s, (initialOfCoords (update z 2 s)).x₂₃₄ (evalP R) =
        (initialOfCoords z).x₂₃₄ (evalP R) := by
      intro s
      rw [Initial.x₂₃₄, Initial.x₂₃₄]
      refine solve_congr_vars fun v hv _ ↦ ?_
      have hvR' := hvars hv
      fin_cases v
      all_goals first
        | exact absurd hvR' (by decide)
        | simp [Initial.faceLower₂₃₄, face, initialOfCoords]
    have hinj₁ : Set.InjOn
        (fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 2 s))
        {s | (initialOfCoords (update z 2 s)).EightSlopeRegular (evalP R)} := by
      intro s hs s' hs' he
      have hr := hs.2.1
      have hr' := hs'.2.1
      rw [hL1] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD₂_def]; exact hz1) hr hr' he
    have hinj₀ : Set.InjOn
        (fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 2 s))
        {s | (initialOfCoords (update z 2 s)).EightSlopeRegular (evalP R)} := by
      intro s hs s' hs' he
      have hr := hs.1
      have hr' := hs'.1
      rw [hL0] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD₂_def]; exact hz0) hr hr' he
    have hfin : {s | s ∈ {s | (initialOfCoords (update z 2 s)).EightSlopeRegular (evalP R)} ∧
        solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 2 s) =
          (initialOfCoords z).x₁₃₄ (evalP R)}.Finite :=
      Set.Subsingleton.finite fun s hs s' hs' ↦ hinj₁ hs.1 hs'.1 (hs.2.trans hs'.2.symm)
    refine eval_update_eq_zero_of_injOn ((infinite_update_regular hQ hzr 2).sdiff hfin)
      (hinj₀.mono Set.sdiff_subset) fun s hs ↦ ?_
    by_contra hne
    refine hs.2 ⟨hs.1, ?_⟩
    have hcong : eval (update ((initialOfCoords z).faceUpper₂ (evalP R)) 4
        (solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 2 s))) D =
        eval ((initialOfCoords (update z 2 s)).faceUpper₂ (evalP R)) D :=
      hDc _ _ (by simp [Initial.faceUpper₂, face, initialOfCoords])
        (by simp [Initial.faceUpper₂, Initial.x₁₂₃, hL0, face])
        (by simp [Initial.faceUpper₂, hx4, face])
    have e := step1 _ hs.1 (by rw [← hcong]; exact hne)
    rw [Initial.x₁₂₄, Initial.x₁₃₄, hL1, hL2] at e
    exact e
  -- Step 3: vary `x₃`; `w₄` sweeps out the line at position `6`.
  set H₂ := H₁ * rename (faceMap 3) D₂ with hH₂
  have step3 : ∀ z, eval z H₂ ≠ 0 → ∀ a b,
      eval (update (update ((initialOfCoords z).faceUpper₂ (evalP R)) 4 a) 6 b) D = 0 := by
    intro z hz a
    rw [hH₂, map_mul] at hz
    have hz1 := left_ne_zero_of_mul hz
    have hz2 := right_ne_zero_of_mul hz
    rw [eval_rename_faceMap hD₂7] at hz2
    have hL : ∀ s, (initialOfCoords (update z 3 s)).faceLower₂₃₄ =
        update (initialOfCoords z).faceLower₂₃₄ 2 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₂₃₄, face, initialOfCoords]
    refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz1 3)
      (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₂₃₄ 2 s)) ?_
      fun s hs ↦ ?_
    · intro s hs s' hs' he
      have hr := (hgood₁ _ hs).1.2.2.2.1
      have hr' := (hgood₁ _ hs').1.2.2.2.1
      rw [hL] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD₂_def]; exact hz2) hr hr' he
    · refine (hDc _ _ ?_ (by simp) ?_).trans (step2 _ hs a)
      · simp [Initial.faceUpper₂, face, initialOfCoords]
      · simp [Initial.faceUpper₂, Initial.x₂₃₄, hL, face]
  -- Step 4: vary `x₂₃`, the entry at position `2`.
  have step4 : ∀ z, eval z H₂ ≠ 0 → ∀ a b c, eval (update (update (update
      ((initialOfCoords z).faceUpper₂ (evalP R)) 4 a) 6 b) 2 c) D = 0 := by
    intro z hz a b
    refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz 8) (φ := fun s ↦ s)
      (fun _ _ _ _ he ↦ he) fun s hs ↦ ?_
    refine (hDc _ _ ?_ (by simp) (by simp)).trans (step3 _ hs a b)
    simp [Initial.faceUpper₂, face, initialOfCoords]
  -- Conclusion: `D₅` vanishes everywhere.
  have hH₂0 : H₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ((genericAgree_iff hQ).mp h).1
      (rename_ne_zero_of_injective (faceMap_injective 1) hD₂))
      (rename_ne_zero_of_injective (faceMap_injective 0) hD₂))
      (rename_ne_zero_of_injective (faceMap_injective 3) hD₂)
  apply hD
  refine eq_zero_of_forall_eval_comp hH₂0 ∅ (faceMap_injective 0) fun z hz p _ ↦ ?_
  exact (hDc p (update (update (update ((initialOfCoords z).faceUpper₂ (evalP R)) 4 (p 4)) 6
    (p 6)) 2 (p 2)) (by simp) (by simp) (by simp)).trans (step4 z hz _ _ _)

/-- **The support `{2,4,5,6,7}` is excluded**: over an infinite field, no irreducible
multi-affine `R` with `vars R = {2,4,5,6,7}` has generic agreement. Not an N2
classification. -/
theorem not_genericAgree_vars_24567 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars = {2, 4, 5, 6, 7}) : ¬ GenericAgree (evalP R) :=
  not_genericAgree_of_vars_sub_24567 hirr hR hvars.le (by rw [hvars]; decide)
    (by rw [hvars]; decide)

end MoveTwo

/-! ## Cover rule (h) and its reversal -/

section RuleH

variable {R : MvPolynomial (Fin 8) K}

set_option maxHeartbeats 1600000 in
/-- **Cover rule (h)**: over an infinite field, if an irreducible multi-affine `R` with generic
agreement has `X₁` and `X₆` among its variables, then it also has `X₂`. One cover rule of the
support ledger; the support statement stays open; not an N2 classification. -/
theorem two_mem_vars_of_one_six_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h1 : (1 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) :
    (2 : Fin 8) ∈ R.vars := by
  by_contra h2
  have h4 := four_mem_vars_of_one_mem_vars hirr hR h h1
  have hQ := multiAffine_evalP hR
  have h7 := degreeOf_seven_of_genericAgree hR h
  obtain ⟨D, hD_def⟩ : ∃ D, D = splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6 :=
    ⟨_, rfl⟩
  obtain ⟨D₁, hD₁_def⟩ : ∃ D, D = splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1 :=
    ⟨_, rfl⟩
  obtain ⟨D₄, hD₄_def⟩ : ∃ D, D = splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4 :=
    ⟨_, rfl⟩
  have hD : D ≠ 0 := by rw [hD_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h6
  have hD₁ : D₁ ≠ 0 := by rw [hD₁_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h1
  have hD₄ : D₄ ≠ 0 := by rw [hD₄_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h4
  have hD₁7 : (7 : Fin 8) ∉ D₁.vars := fun hv ↦ (mem_vars_splitDet (hD₁_def ▸ hv)).2.1 rfl
  have hD₄7 : (7 : Fin 8) ∉ D₄.vars := fun hv ↦ (mem_vars_splitDet (hD₄_def ▸ hv)).2.1 rfl
  -- `D₆` reads only positions `0, 1, 3, 4, 5`.
  have hDc : ∀ p q : Fin 8 → K, p 0 = q 0 → p 1 = q 1 → p 3 = q 3 → p 4 = q 4 → p 5 = q 5 →
      eval p D = eval q D := by
    intro p q e0 e1 e3 e4 e5
    refine evalP_congr_vars (P := D) fun v hv ↦ ?_
    obtain ⟨hv6, hv7, hvR⟩ := mem_vars_splitDet (hD_def ▸ hv)
    fin_cases v
    all_goals first
      | exact e0
      | exact e1
      | exact e3
      | exact e4
      | exact e5
      | exact absurd rfl hv6
      | exact absurd rfl hv7
      | exact absurd hvR h2
  -- Step 1: at a regular datum with `D₁(L₂₃₄) ≠ 0`, `D₆` vanishes at the `top₃` face.
  have step1 : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      eval (initialOfCoords z).faceLower₂₃₄ D₁ ≠ 0 →
        eval ((initialOfCoords z).faceUpper₃ (evalP R)) D = 0 := by
    intro z hz hDz
    by_contra hne
    have hL3 : ∀ s, (initialOfCoords (update z 2 s)).faceLower₂₃₄ =
        update (initialOfCoords z).faceLower₂₃₄ 1 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₂₃₄, face, initialOfCoords]
    have hw1 : ∀ s, (initialOfCoords (update z 2 s)).x₁₂₃ (evalP R) =
        (initialOfCoords z).x₁₂₃ (evalP R) := by
      intro s
      rw [Initial.x₁₂₃, Initial.x₁₂₃]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | exact absurd hv h2
        | simp [Initial.faceLower₁₂₃, face, initialOfCoords]
    have hw2 : ∀ s, (initialOfCoords (update z 2 s)).x₁₂₄ (evalP R) =
        (initialOfCoords z).x₁₂₄ (evalP R) := by
      intro s
      rw [Initial.x₁₂₄, Initial.x₁₂₄]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | exact absurd hv h2
        | simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    have hF1 : ∀ s, (initialOfCoords (update z 2 s)).faceUpper₁ (evalP R) =
        (initialOfCoords z).faceUpper₁ (evalP R) := by
      intro s
      simp only [Initial.faceUpper₁, hw1, hw2]
      funext i
      fin_cases i <;> simp [Initial.x₁₃₄, Initial.faceLower₁₃₄, face, initialOfCoords]
    have hF3 : ∀ s, (initialOfCoords (update z 2 s)).faceUpper₃ (evalP R) =
        update ((initialOfCoords z).faceUpper₃ (evalP R)) 6
          (solve (evalP R) (update (initialOfCoords z).faceLower₂₃₄ 1 s)) := by
      intro s
      have hx : (initialOfCoords (update z 2 s)).x₂₃₄ (evalP R) =
          solve (evalP R) (update (initialOfCoords z).faceLower₂₃₄ 1 s) := by
        rw [Initial.x₂₃₄, hL3]
      simp only [Initial.faceUpper₃, hw1, hx]
      funext i
      fin_cases i <;> simp [Initial.x₁₃₄, Initial.faceLower₁₃₄, face, initialOfCoords]
    have hT : ∀ t, (initialOfCoords (update z 2 t)).EightSlopeRegular (evalP R) →
        solve (evalP R) (update ((initialOfCoords z).faceUpper₃ (evalP R)) 6
          (solve (evalP R) (update (initialOfCoords z).faceLower₂₃₄ 1 t))) =
            (initialOfCoords z).top₁ (evalP R) := by
      intro t ht
      have ha := (agree_of_genericAgree hQ h _ ht).2.1
      rw [Initial.top₁, Initial.top₃, hF1, hF3] at ha
      exact ha.symm
    have hu : ∀ t, (initialOfCoords (update z 2 t)).EightSlopeRegular (evalP R) →
        slope (evalP R) (update ((initialOfCoords z).faceUpper₃ (evalP R)) 6
          (solve (evalP R) (update (initialOfCoords z).faceLower₂₃₄ 1 t))) ≠ 0 := by
      intro t ht
      have := ht.2.2.2.2.2.2.1
      rw [hF3] at this
      exact this
    obtain ⟨s, hs, s', hs', hss'⟩ := (infinite_update_regular hQ hz 2).nontrivial
    have hw4 := solve_update_split_inj hR (by decide : (6 : Fin 8) ≠ 7)
      (f := (initialOfCoords z).faceUpper₃ (evalP R)) (by rw [← hD_def]; exact hne)
      (hu s hs) (hu s' hs') ((hT s hs).trans (hT s' hs').symm)
    have hr := hs.2.2.2.1
    have hr' := hs'.2.2.2.1
    rw [hL3] at hr hr'
    exact hss' (solve_update_split_inj hR (by decide) (by rw [← hD₁_def]; exact hDz) hr hr' hw4)
  -- Step 2: vary `x₁₂`; `w₁` sweeps out the line at position `4`.
  set H₁ := regPoly (evalP R) * rename (faceMap 3) D₁ * rename (faceMap 0) D₄ with hH₁
  have hgood₁ : ∀ z, eval z H₁ ≠ 0 → (initialOfCoords z).EightSlopeRegular (evalP R) ∧
      eval (initialOfCoords z).faceLower₂₃₄ D₁ ≠ 0 ∧
        eval (initialOfCoords z).faceLower₁₂₃ D₄ ≠ 0 := by
    intro z hz
    rw [hH₁, map_mul, map_mul] at hz
    refine ⟨(eval_regPoly_ne_zero_iff hQ z).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
      ?_, ?_⟩
    · have := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
      rw [eval_rename_faceMap hD₁7] at this
      exact this
    · have := right_ne_zero_of_mul hz
      rw [eval_rename_faceMap hD₄7] at this
      exact this
  have hH₁0 : H₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((genericAgree_iff hQ).mp h).1
      (rename_ne_zero_of_injective (faceMap_injective 3) hD₁))
      (rename_ne_zero_of_injective (faceMap_injective 0) hD₄)
  have step2 : ∀ z, eval z H₁ ≠ 0 → ∀ a,
      eval (update ((initialOfCoords z).faceUpper₃ (evalP R)) 4 a) D = 0 := by
    intro z hz
    obtain ⟨hzr, hz3, hz0⟩ := hgood₁ z hz
    have hL0 : ∀ s, (initialOfCoords (update z 5 s)).faceLower₁₂₃ =
        update (initialOfCoords z).faceLower₁₂₃ 4 s := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₃, face, initialOfCoords]
    have hL2 : ∀ s, (initialOfCoords (update z 5 s)).faceLower₁₃₄ =
        (initialOfCoords z).faceLower₁₃₄ := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₃₄, face, initialOfCoords]
    have hL3 : ∀ s, (initialOfCoords (update z 5 s)).faceLower₂₃₄ =
        (initialOfCoords z).faceLower₂₃₄ := by
      intro s; funext i; fin_cases i <;> simp [Initial.faceLower₂₃₄, face, initialOfCoords]
    refine eval_update_eq_zero_of_injOn (infinite_update_regular hQ hzr 5)
      (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₃ 4 s)) ?_
      fun s hs ↦ ?_
    · intro s hs s' hs' he
      have hr := hs.1
      have hr' := hs'.1
      rw [hL0] at hr hr'
      exact solve_update_split_inj hR (by decide) (by rw [← hD₄_def]; exact hz0) hr hr' he
    · refine (hDc _ _ ?_ ?_ ?_ ?_ ?_).trans (step1 _ hs (by rw [hL3]; exact hz3))
      · simp [Initial.faceUpper₃, face, initialOfCoords]
      · simp [Initial.faceUpper₃, face, initialOfCoords]
      · simp [Initial.faceUpper₃, face, initialOfCoords]
      · simp [Initial.faceUpper₃, Initial.x₁₂₃, hL0, face]
      · simp [Initial.faceUpper₃, Initial.x₁₃₄, hL2, face]
  -- The read map: positions `0, 1, 3` of the `top₃` face are the coordinates `3, 6, 10`.
  have hc : Injective (![3, 6, 0, 10, 1, 2, 4, 5] : Fin 8 → Fin 11) := by decide
  apply hD
  by_cases h5 : (5 : Fin 8) ∈ R.vars
  · -- Step 3: vary `x₁₄`; `w₃` sweeps out the line at position `5`.
    obtain ⟨D₅, hD₅_def⟩ : ∃ D, D = splitA₀ R 5 * splitB₁ R 5 - splitA₁ R 5 * splitB₀ R 5 :=
      ⟨_, rfl⟩
    have hD₅ : D₅ ≠ 0 := by rw [hD₅_def]; exact splitDet_ne_zero hirr hR h7 (by decide) h5
    have hD₅7 : (7 : Fin 8) ∉ D₅.vars := fun hv ↦ (mem_vars_splitDet (hD₅_def ▸ hv)).2.1 rfl
    set H₂ := H₁ * rename (faceMap 2) D₅ with hH₂
    have step3 : ∀ z, eval z H₂ ≠ 0 → ∀ a b,
        eval (update (update ((initialOfCoords z).faceUpper₃ (evalP R)) 4 a) 5 b) D = 0 := by
      intro z hz a
      rw [hH₂, map_mul] at hz
      have hz1 := left_ne_zero_of_mul hz
      have hz2 := right_ne_zero_of_mul hz
      rw [eval_rename_faceMap hD₅7] at hz2
      have hL : ∀ s, (initialOfCoords (update z 7 s)).faceLower₁₃₄ =
          update (initialOfCoords z).faceLower₁₃₄ 5 s := by
        intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₃₄, face, initialOfCoords]
      refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz1 7)
        (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₃₄ 5 s)) ?_
        fun s hs ↦ ?_
      · intro s hs s' hs' he
        have hr := (hgood₁ _ hs).1.2.2.1
        have hr' := (hgood₁ _ hs').1.2.2.1
        rw [hL] at hr hr'
        exact solve_update_split_inj hR (by decide) (by rw [← hD₅_def]; exact hz2) hr hr' he
      · refine (hDc _ _ ?_ ?_ ?_ (by simp) ?_).trans (step2 _ hs a)
        · simp [Initial.faceUpper₃, face, initialOfCoords]
        · simp [Initial.faceUpper₃, face, initialOfCoords]
        · simp [Initial.faceUpper₃, face, initialOfCoords]
        · simp [Initial.faceUpper₃, Initial.x₁₃₄, hL, face]
    have hH₂0 : H₂ ≠ 0 :=
      mul_ne_zero hH₁0 (rename_ne_zero_of_injective (faceMap_injective 2) hD₅)
    refine eq_zero_of_forall_eval_comp hH₂0 {0, 1, 3} hc fun z hz p hp ↦ ?_
    refine (hDc p (update (update ((initialOfCoords z).faceUpper₃ (evalP R)) 4 (p 4)) 5 (p 5))
      ?_ ?_ ?_ (by simp) (by simp)).trans (step3 z hz _ _)
    · rw [hp 0 (by simp)]; simp [Initial.faceUpper₃, face, initialOfCoords]
    · rw [hp 1 (by simp)]; simp [Initial.faceUpper₃, face, initialOfCoords]
    · rw [hp 3 (by simp)]; simp [Initial.faceUpper₃, face, initialOfCoords]
  · -- `5 ∉ vars R`: `D₆` does not read position `5`.
    have hDc' : ∀ p q : Fin 8 → K, p 0 = q 0 → p 1 = q 1 → p 3 = q 3 → p 4 = q 4 →
        eval p D = eval q D := by
      intro p q e0 e1 e3 e4
      refine evalP_congr_vars (P := D) fun v hv ↦ ?_
      obtain ⟨hv6, hv7, hvR⟩ := mem_vars_splitDet (hD_def ▸ hv)
      fin_cases v
      all_goals first
        | exact e0
        | exact e1
        | exact e3
        | exact e4
        | exact absurd rfl hv6
        | exact absurd rfl hv7
        | exact absurd hvR h2
        | exact absurd hvR h5
    refine eq_zero_of_forall_eval_comp hH₁0 {0, 1, 3} hc fun z hz p hp ↦ ?_
    refine (hDc' p (update ((initialOfCoords z).faceUpper₃ (evalP R)) 4 (p 4))
      ?_ ?_ ?_ (by simp)).trans (step2 z hz _)
    · rw [hp 0 (by simp)]; simp [Initial.faceUpper₃, face, initialOfCoords]
    · rw [hp 1 (by simp)]; simp [Initial.faceUpper₃, face, initialOfCoords]
    · rw [hp 3 (by simp)]; simp [Initial.faceUpper₃, face, initialOfCoords]

/-- **Cover rule (h′)**, the reversal of rule (h): over an infinite field, if an irreducible
multi-affine `R` with generic agreement has `X₃` and `X₄` among its variables, then it also has
`X₂` (image of `two_mem_vars_of_one_six_mem_vars` under `ρ = Symmetry.gen 2`). -/
theorem two_mem_vars_of_three_four_mem_vars [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (h : GenericAgree (evalP R)) (h3 : (3 : Fin 8) ∈ R.vars) (h4 : (4 : Fin 8) ∈ R.vars) :
    (2 : Fin 8) ∈ R.vars := by
  set ρ : Fin 8 → Fin 8 := ⇑(Symmetry.gen 2) with hρ
  have hρρ : ∀ j, ρ (ρ j) = j := Symmetry.genFun_genFun 2
  have hρi : Injective ρ := (Symmetry.gen 2).injective
  set R' := rename ρ R with hR'_def
  have hdeg : ∀ j, R'.degreeOf (ρ j) = R.degreeOf j := fun j ↦ degreeOf_rename_of_injective hρi j
  have hmem : ∀ j, j ∈ R.vars → ρ j ∈ R'.vars := fun j hj ↦
    mem_vars_iff_degreeOf_ne_zero.mpr (by rw [hdeg]; exact mem_vars_iff_degreeOf_ne_zero.mp hj)
  have hirr' : Irreducible R' :=
    (MulEquiv.irreducible_iff (renameEquiv K (Symmetry.gen 2)).toMulEquiv).mpr hirr
  have hR' : PolyMA R' := fun v ↦ by rw [← hρρ v, hdeg]; exact hR _
  have hev : evalP R' = fun f ↦ evalP R (f ∘ Symmetry.gen 2) := by
    funext f
    rw [evalP, hR'_def, eval_rename]
    rfl
  have h' : GenericAgree (evalP R') := by
    rw [hev]
    exact (genericAgree_comp_gen_two_iff (evalP R)).mpr h
  have h2' := two_mem_vars_of_one_six_mem_vars hirr' hR' h' (hmem 3 h3) (hmem 4 h4)
  refine mem_vars_iff_degreeOf_ne_zero.mpr ?_
  rw [← hdeg 2]
  exact mem_vars_iff_degreeOf_ne_zero.mp h2'

/-- **The support `{1,4,5,6,7}` is excluded** (rule (h)), over an infinite field, for irreducible
multi-affine `R`. Not an N2 classification. -/
theorem not_genericAgree_vars_14567 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars = {1, 4, 5, 6, 7}) : ¬ GenericAgree (evalP R) := fun h ↦ by
  have h2 := two_mem_vars_of_one_six_mem_vars hirr hR h (by rw [hvars]; decide)
    (by rw [hvars]; decide)
  rw [hvars] at h2
  exact absurd h2 (by decide)

/-- **The support `{3,4,5,6,7}` is excluded** (rule (h′)), over an infinite field, for irreducible
multi-affine `R`. Not an N2 classification. -/
theorem not_genericAgree_vars_34567 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars = {3, 4, 5, 6, 7}) : ¬ GenericAgree (evalP R) := fun h ↦ by
  have h2 := two_mem_vars_of_three_four_mem_vars hirr hR h (by rw [hvars]; decide)
    (by rw [hvars]; decide)
  rw [hvars] at h2
  exact absurd h2 (by decide)

/-- **The support `{1,3,4,5,6,7}` is excluded** (rule (h)), over an infinite field, for
irreducible multi-affine `R`. Not an N2 classification. -/
theorem not_genericAgree_vars_134567 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars = {1, 3, 4, 5, 6, 7}) : ¬ GenericAgree (evalP R) := fun h ↦ by
  have h2 := two_mem_vars_of_one_six_mem_vars hirr hR h (by rw [hvars]; decide)
    (by rw [hvars]; decide)
  rw [hvars] at h2
  exact absurd h2 (by decide)

end RuleH

end IntegrableSystems.CubeType
