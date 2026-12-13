module

public import IntegrableSystems.Classification.CubeTypeN2T0Global

/-!
# N2 support `{1, …, 7}`, class T1: the diagonal slopes are nonzero

Blueprint chapter `Classification_CubeTypeN2T1`.

* `t1Clear123`: the cleared substitution of the value `x₁₂₃` (placeholder coordinate `15`),
  followed by the double cleared substitution `t0Sub` of `x₁, x₂`.
* `splitPair_top`: `(constPoly R, slopePoly R)` is a split pair in every other variable of `R`.
* `t1Clear123_ne_zero`, `eval_t1Clear123`, `t1Clear123_factor_ne_zero`: nonvanishing and
  evaluation of the clearing.
* `diag₅₆_slopePoly_ne_zero_of_genericAgree`, `diag₄₅_slopePoly_ne_zero_of_genericAgree`: for an
  irreducible multi-affine `R` with `vars R = {1, …, 7}` and generic agreement, neither diagonal
  restriction of the slope polynomial vanishes.

Scope: necessary nonvanishing only. The common projective diagonal root identity, the T1
exclusion, the support theorem, N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — clearing the value `x₁₂₃` -/

noncomputable section Clear

variable (R : MvPolynomial (Fin 8) K)

/-- **Clearing `x₁₂₃` and the two lower singles**: substitute `X₁₅ = -C₀/S` read on the lower
face `123` (cleared by the denominator), then `x₁` and `x₂` as in `t0Sub`. Project-local. -/
def t1Clear123 (P : MvPolynomial (Fin 16) K) : MvPolynomial (Fin 16) K :=
  t0Sub R (hsub P 15 (rename t0c₁₂₃ (constPoly R)) (rename t0c₁₂₃ (slopePoly R)))

variable {R}

/-- **The top split pair**: for an irreducible multi-affine `R` with `deg₇ R = 1` and a variable
`w ≠ 7` of `R`, `(C₀, S) = (constPoly R, slopePoly R)` is a split pair in `X_w` (determinant the
split determinant `D_w`). Project-local. -/
theorem splitPair_top (hirr : Irreducible R) (hR : PolyMA R) (h7 : R.degreeOf 7 = 1) {w : Fin 8}
    (hw7 : w ≠ 7) (hw : w ∈ R.vars) : SplitPair w (constPoly R) (slopePoly R) := by
  obtain ⟨a0, a1, b0, b1⟩ := vars_split_subset (R := R) (t := w)
  have nm : ∀ p : MvPolynomial (Fin 8) K, p.vars ⊆ (R.vars.erase w).erase 7 → w ∉ p.vars :=
    fun p hp hm ↦ by simpa using hp hm
  refine ⟨_, _, _, _, nm _ b0, nm _ b1, nm _ a0, nm _ a1, ?_, ?_,
    splitDet_ne_zero hirr hR h7 hw7 hw⟩
  · rw [constPoly_eq_split hR hw7]; ring
  · rw [slopePoly_eq_split hR hw7]; ring

private theorem affIn_rename₁₂₃ {F : MvPolynomial (Fin 8) K} (hF : PolyMA F) (j : Fin 8) :
    AffIn (t0c₁₂₃ j) (rename t0c₁₂₃ F) :=
  affIn_rename t0c₁₂₃_injective (affIn_of_polyMA hF j)

private theorem affIn_hsub₁₂ (hR : PolyMA R) {P : MvPolynomial (Fin 16) K}
    (h1 : (1 : Fin 16) ∉ P.vars) (h2 : (2 : Fin 16) ∉ P.vars) :
    AffIn 1 (hsub P 15 (rename t0c₁₂₃ (constPoly R)) (rename t0c₁₂₃ (slopePoly R))) ∧
      AffIn 2 (hsub P 15 (rename t0c₁₂₃ (constPoly R)) (rename t0c₁₂₃ (slopePoly R))) :=
  ⟨affIn_hsub_of_coef h1 (affIn_rename₁₂₃ (polyMA_constPoly hR) 1)
      (affIn_rename₁₂₃ (polyMA_slopePoly hR) 1),
    affIn_hsub_of_coef h2 (affIn_rename₁₂₃ (polyMA_constPoly hR) 2)
      (affIn_rename₁₂₃ (polyMA_slopePoly hR) 2)⟩

/-- **Nonvanishing of the clearing**: for an irreducible multi-affine `R` with
`vars R = {1, …, 7}` and `P ≠ 0` affine in `X₁₅` with `vars P ⊆ {5, 6, 7, 15}` or
`vars P ⊆ {6, 8, 10, 11, 15}`, `t1Clear123 R P ≠ 0`. Project-local. -/
theorem t1Clear123_ne_zero (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7}) {P : MvPolynomial (Fin 16) K} (hP : AffIn 15 P)
    (hsupp : P.vars ⊆ {5, 6, 7, 15} ∨ P.vars ⊆ {6, 8, 10, 11, 15}) (hP0 : P ≠ 0) :
    t1Clear123 R P ≠ 0 := by
  have h7 := degreeOf_seven_of_full hR hvars
  have hm : ∀ w : Fin 8, w ≠ 0 → w ∈ R.vars := fun w hw ↦ by
    rw [hvars]; fin_cases w <;> simp_all
  have nmP : ∀ {s : Finset (Fin 16)}, P.vars ⊆ s → ∀ {k : Fin 16}, k ∉ s → k ∉ P.vars :=
    fun hs _ hk h ↦ hk (hs h)
  have nmc : ∀ {k : Fin 16}, (∀ i, t0c₁₂₃ i ≠ k) → ∀ F : MvPolynomial (Fin 8) K,
      k ∉ (rename t0c₁₂₃ F).vars := fun hk F ↦ notMem_vars_rename_of_forall_ne hk F
  have s₂ := t0_splitPair₂ hirr hR hvars (w := 5) (by decide) (by decide) (hm 5 (by decide))
  have n9N : (9 : Fin 16) ∉ (t0N₁ R).vars := notMem_vars_rename_of_forall_ne (by decide) _
  have n9h : (9 : Fin 16) ∉ (t0h₁ R).vars := notMem_vars_rename_of_forall_ne (by decide) _
  rcases hsupp with hs | hs
  · obtain ⟨a1, a2⟩ := affIn_hsub₁₂ hR (nmP hs (by decide)) (nmP hs (by decide))
    have sp : SplitPair (8 : Fin 16) (rename t0c₁₂₃ (constPoly R))
        (rename t0c₁₂₃ (slopePoly R)) :=
      splitPair_rename t0c₁₂₃_injective
        (splitPair_top hirr hR h7 (w := 6) (by decide) (hm 6 (by decide)))
    exact t0Sub_ne_zero a1 a2 (k₁ := 4) (k₂ := 9)
      (notMem_vars_hsub (nmP hs (by decide)) (nmc (by decide) _) (nmc (by decide) _))
      (notMem_vars_hsub (nmP hs (by decide)) (nmc (by decide) _) (nmc (by decide) _)) n9N n9h
      (t0_splitPair₁ hirr hR hvars (w := 3) (by decide) (by decide) (hm 3 (by decide))) s₂
      (hsub_ne_zero hP (nmP hs (by decide)) sp hP0)
  · obtain ⟨a1, a2⟩ := affIn_hsub₁₂ hR (nmP hs (by decide)) (nmP hs (by decide))
    have sp : SplitPair (1 : Fin 16) (rename t0c₁₂₃ (constPoly R))
        (rename t0c₁₂₃ (slopePoly R)) :=
      splitPair_rename t0c₁₂₃_injective
        (splitPair_top hirr hR h7 (w := 1) (by decide) (hm 1 (by decide)))
    exact t0Sub_ne_zero a1 a2 (k₁ := 7) (k₂ := 9)
      (notMem_vars_hsub (nmP hs (by decide)) (nmc (by decide) _) (nmc (by decide) _))
      (notMem_vars_hsub (nmP hs (by decide)) (nmc (by decide) _) (nmc (by decide) _)) n9N n9h
      (t0_splitPair₁ hirr hR hvars (w := 5) (by decide) (by decide) (hm 5 (by decide))) s₂
      (hsub_ne_zero hP (nmP hs (by decide)) sp hP0)

private theorem t0h_ne_zero {z : Fin 16 → K} (hz : eval z (t0RegPoly R) ≠ 0) :
    eval z (t0h₁ R) ≠ 0 ∧ eval z (t0h₂ R) ≠ 0 := by
  simp only [t0RegPoly, map_mul, ne_eq, mul_eq_zero, not_or] at hz
  exact ⟨hz.1.1.1.1.1.1.1, hz.1.1.1.1.1.1.2⟩

private theorem eval_slope₁₂₃ (z : Fin 16 → K) :
    eval (t0Pt R z) (rename t0c₁₂₃ (slopePoly R)) =
      slope (evalP R) (t0Datum R z).faceLower₁₂₃ := by
  rw [t0Datum_faceLower₁₂₃, slope_update_seven_zero, ← eval_slopePoly, ← eval_rename]

private theorem slope₁₂₃_ne_zero (hR : PolyMA R) {z : Fin 16 → K}
    (hz : eval z (t0RegPoly R) ≠ 0) : slope (evalP R) (t0Datum R z).faceLower₁₂₃ ≠ 0 := by
  have := (t0Datum_spec hR hz).1 0
  change slope _ (t0Datum R z).faceLower₁₂₃ ≠ 0 at this
  exact this

/-- **Evaluation of the clearing**: for multi-affine `R`, `P` affine in `X₁₅` and free of
`X₁, X₂`, and `H(z) ≠ 0`, `t1Clear123 R P` at `z` is `h₁ h₂ slope F(v_z.L₁₂₃)` times `P` at
`z[15 ↦ x₁₂₃(v_z)]`. Project-local. -/
theorem eval_t1Clear123 (hR : PolyMA R) {P : MvPolynomial (Fin 16) K} (hP : AffIn 15 P)
    (h1 : (1 : Fin 16) ∉ P.vars) (h2 : (2 : Fin 16) ∉ P.vars) {z : Fin 16 → K}
    (hz : eval z (t0RegPoly R) ≠ 0) :
    eval z (t1Clear123 R P) = eval z (t0h₁ R) * eval z (t0h₂ R) *
      slope (evalP R) (t0Datum R z).faceLower₁₂₃ *
        eval (update z 15 ((t0Datum R z).x₁₂₃ (evalP R))) P := by
  obtain ⟨hh₁, hh₂⟩ := t0h_ne_zero hz
  obtain ⟨a1, a2⟩ := affIn_hsub₁₂ hR h1 h2
  have hs0 : eval (t0Pt R z) (rename t0c₁₂₃ (slopePoly R)) ≠ 0 := by
    rw [eval_slope₁₂₃]; exact slope₁₂₃_ne_zero hR hz
  have hdx : -eval (t0Pt R z) (rename t0c₁₂₃ (constPoly R)) /
      eval (t0Pt R z) (rename t0c₁₂₃ (slopePoly R)) = (t0Datum R z).x₁₂₃ (evalP R) := by
    rw [Initial.x₁₂₃, t0Datum_faceLower₁₂₃, solve_update_seven_zero, solve, eval_rename,
      eval_rename, eval_constPoly, eval_slopePoly]
  rw [t1Clear123, eval_t0Sub a1 a2 hh₁ hh₂, eval_hsub hP hs0, hdx, eval_slope₁₂₃]
  have e : eval (update (t0Pt R z) 15 ((t0Datum R z).x₁₂₃ (evalP R))) P =
      eval (update z 15 ((t0Datum R z).x₁₂₃ (evalP R))) P := by
    rw [t0Pt, update_comm (by decide : (1 : Fin 16) ≠ 15),
      update_comm (by decide : (2 : Fin 16) ≠ 15), eval_update_of_notMem_vars h1,
      eval_update_of_notMem_vars h2]
  rw [e]
  ring

/-- The factor `h₁ h₂ slope F(v_z.L₁₂₃)` of `eval_t1Clear123` is nonzero on `{H ≠ 0}`.
Project-local. -/
theorem t1Clear123_factor_ne_zero (hR : PolyMA R) {z : Fin 16 → K}
    (hz : eval z (t0RegPoly R) ≠ 0) :
    eval z (t0h₁ R) * eval z (t0h₂ R) * slope (evalP R) (t0Datum R z).faceLower₁₂₃ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (t0h_ne_zero hz).1 (t0h_ne_zero hz).2) (slope₁₂₃_ne_zero hR hz)

end Clear

/-! ## The diagonal slopes -/

noncomputable section Diag

/-- Slots of `A = ∂₆ S` (`1, 2, 3, 4 ↦ x₁₂, x₁₃, x₁₄, u`). -/
private def t1πA : Fin 8 → Fin 16 := ![0, 5, 6, 7, 15, 1, 2, 3]
/-- Slots of `B = diag₅₆ C₀` (`1, …, 5 ↦ x₁₃, x₂₃, x₃₄, u, f`). -/
private def t1πB : Fin 8 → Fin 16 := ![0, 6, 8, 10, 15, 11, 1, 2]

private theorem t1πA_injective : Injective t1πA := by decide
private theorem t1πB_injective : Injective t1πB := by decide

/-- **The `(ef)`-diagonal slope is nonzero**: over an infinite field, an irreducible
multi-affine `R` with `vars R = {1, …, 7}` and generic agreement has `diag₅₆ (slopePoly R) ≠ 0`.
Scope: necessary nonvanishing only; the common diagonal root identity, the T1 exclusion, N2, O2
and BHCC stay open. Project-local. -/
theorem diag₅₆_slopePoly_ne_zero_of_genericAgree [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
    (hG : GenericAgree (evalP R)) : diag₅₆ (slopePoly R) ≠ 0 := by
  intro hd
  have hSm := polyMA_slopePoly hR
  have hCm := polyMA_constPoly hR
  have n7S : (7 : Fin 8) ∉ (slopePoly R).vars := fun h ↦ by
    simpa using vars_slopePoly_subset R h
  obtain ⟨eS, n5A⟩ := eq_mul_of_diag₅₆_eq_zero hSm n7S hd
  set A := splitB₁ (slopePoly R) 6 with hA
  have vA : ∀ v ∈ A.vars, v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := fun v hv ↦ by
    have h1 := (vars_split_subset (R := slopePoly R) (t := 6)).2.2.2 hv
    have h2 := vars_slopePoly_subset R (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
    rw [hvars] at h2
    have h5 : v ≠ 5 := fun h ↦ n5A (h ▸ hv)
    simp only [Finset.mem_erase] at h1 h2
    exact (by decide : ∀ v : Fin 8, v ≠ 6 → v ≠ 5 → v ≠ 7 →
      v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) → v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)
      v h1.2.1 h5 h2.1 h2.2
  have hA0 : A ≠ 0 := fun h ↦ slopePoly_ne_zero_of_full hR hvars (by rw [eS, h, mul_zero])
  have aA : AffIn 4 A := affIn_of_polyMA (polyMA_splitB₁ _ 6) 4
  set B := diag₅₆ (constPoly R) with hB
  have vB : ∀ v ∈ B.vars, v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := fun v hv ↦ by
    have hsub : B.vars ⊆ (constPoly R).vars.erase 6 ∪ (X 5 : MvPolynomial (Fin 8) K).vars :=
      vars_aeval_update_subset 6 (X 5) (constPoly R)
    rcases Finset.mem_union.mp (hsub hv) with h | h
    · have h6 := (Finset.mem_erase.mp h).1
      have h2 := vars_constPoly_subset R (Finset.mem_of_mem_erase h)
      rw [hvars] at h2
      simp only [Finset.mem_erase] at h2
      exact (by decide : ∀ v : Fin 8, v ≠ 6 → v ≠ 7 →
        v ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8)) → v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5)
        v h6 h2.1 h2.2
    · rw [vars_X, Finset.mem_singleton] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have aB : AffIn 4 B :=
    AffIn.aeval_update (u := 6) (c := X 5) (by decide) (by rw [vars_X]; decide)
      (affIn_of_polyMA hCm 4)
  have hB0 : B ≠ 0 := by
    intro h0
    apply (tdiag_ne_zero_of_genericAgree hirr hR hvars hG).1
    have hdR : diag₅₆ R = 0 := by
      rw [eq_X_seven_mul_slopePoly_add hR, map_add, map_mul, hd, mul_zero, zero_add]
      exact h0
    apply MvPolynomial.funext
    intro p
    rw [map_zero, eval_tdiag]
    have hq : update (update (update p 5 (p 4)) 6 (p 4)) 6
        (update (update p 5 (p 4)) 6 (p 4) 5) = update (update p 5 (p 4)) 6 (p 4) := by
      rw [update_of_ne (by decide : (5 : Fin 8) ≠ 6), update_self, update_idem]
    rw [← hq, ← eval_diag₅₆, hdR, map_zero]
  set PA := rename t1πA A with hPA
  set PB := rename t1πB B with hPB
  have hPA0 : PA ≠ 0 := fun h ↦ hA0 (rename_injective _ t1πA_injective (by rw [← hPA, h, map_zero]))
  have hPB0 : PB ≠ 0 := fun h ↦ hB0 (rename_injective _ t1πB_injective (by rw [← hPB, h, map_zero]))
  have aPA : AffIn 15 PA := affIn_rename t1πA_injective aA
  have aPB : AffIn 15 PB := affIn_rename t1πB_injective aB
  have vPA : PA.vars ⊆ {5, 6, 7, 15} := fun k hk ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename t1πA A hk)
    rcases vA v hv with rfl | rfl | rfl | rfl <;> decide
  have vPB : PB.vars ⊆ {6, 8, 10, 11, 15} := fun k hk ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename t1πB B hk)
    rcases vB v hv with rfl | rfl | rfl | rfl | rfl <;> decide
  have nA : ∀ {k : Fin 16}, k ∉ ({5, 6, 7, 15} : Finset (Fin 16)) → k ∉ PA.vars :=
    fun hk h ↦ hk (vPA h)
  have nB : ∀ {k : Fin 16}, k ∉ ({6, 8, 10, 11, 15} : Finset (Fin 16)) → k ∉ PB.vars :=
    fun hk h ↦ hk (vPB h)
  have hH := t0RegPoly_ne_zero hirr hR hvars
  have hcA := t1Clear123_ne_zero hirr hR hvars aPA (Or.inl vPA) hPA0
  have hcB := t1Clear123_ne_zero hirr hR hvars aPB (Or.inr vPB) hPB0
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hH hcA) hcB)
  rw [map_mul, map_mul] at hz
  have hz0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hzA := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hzB := right_ne_zero_of_mul hz
  rw [eval_t1Clear123 hR aPA (nA (by decide)) (nA (by decide)) hz0] at hzA
  rw [eval_t1Clear123 hR aPB (nB (by decide)) (nB (by decide)) hz0] at hzB
  have eA := right_ne_zero_of_mul hzA
  have eB := right_ne_zero_of_mul hzB
  obtain ⟨hl, h134, h234, -, h124⟩ := t0Datum_spec hR hz0
  have wp := const_mul_slope_eq_of_genericAgree (multiAffine_evalP hR) hG _ hl 0 2
  change evalP R (update ((t0Datum R z).faceUpper₁ (evalP R)) 7 0) *
      slope _ ((t0Datum R z).faceUpper₃ (evalP R)) =
    evalP R (update ((t0Datum R z).faceUpper₃ (evalP R)) 7 0) *
      slope _ ((t0Datum R z).faceUpper₁ (evalP R)) at wp
  have U1 : eval ((t0Datum R z).faceUpper₁ (evalP R)) A =
      eval (update z 15 ((t0Datum R z).x₁₂₃ (evalP R))) PA := by
    rw [hPA, eval_rename]
    refine eval_eq_of_slots4 vA ?_ ?_ ?_ ?_ <;>
      simp [t1πA, Initial.faceUpper₁, face, t0Datum, initialOfCoords, t0Pt_apply_of_ne]
  have U3 : eval ((t0Datum R z).faceUpper₃ (evalP R)) (constPoly R) =
      eval (update z 15 ((t0Datum R z).x₁₂₃ (evalP R))) PB := by
    have e1 : eval ((t0Datum R z).faceUpper₃ (evalP R)) (constPoly R) =
        eval ((t0Datum R z).faceUpper₃ (evalP R)) B := by
      rw [hB, eval_diag₅₆, update_eq_self_iff.mpr]
      simp [Initial.faceUpper₃, face, h134, h234]
    rw [e1, hPB, eval_rename]
    refine evalP_congr_vars (P := B) fun v hv ↦ ?_
    rcases vB v hv with rfl | rfl | rfl | rfl | rfl <;>
      simp [t1πB, Initial.faceUpper₃, face, h134] <;>
      simp [t0Datum, initialOfCoords, t0Pt_apply_of_ne]
  have S3 : slope (evalP R) ((t0Datum R z).faceUpper₃ (evalP R)) = 0 := by
    rw [← eval_slopePoly, eS, map_mul, map_sub, eval_X, eval_X]
    simp [Initial.faceUpper₃, face, h134, h234]
  have S1 : slope (evalP R) ((t0Datum R z).faceUpper₁ (evalP R)) =
      (z 11 - (t0Datum R z).x₁₂₄ (evalP R)) *
        eval (update z 15 ((t0Datum R z).x₁₂₃ (evalP R))) PA := by
    rw [← eval_slopePoly, eS, map_mul, map_sub, eval_X, eval_X, U1]
    simp [Initial.faceUpper₁, face, h134]
  rw [S3, S1, mul_zero, ← eval_constPoly, U3] at wp
  exact mul_ne_zero eB (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h124)) eA) wp.symm

/-- **The `(de)`-diagonal slope is nonzero**: under the hypotheses of
`diag₅₆_slopePoly_ne_zero_of_genericAgree`, `diag₄₅ (slopePoly R) ≠ 0` (the image of the
`(ef)` case under the reversal `ρ = Symmetry.gen 2`, through the factorization
`eq_mul_of_diag₄₅_eq_zero`). Scope: necessary nonvanishing only; the common diagonal root
identity, the T1 exclusion, N2, O2 and BHCC stay open. Project-local. -/
theorem diag₄₅_slopePoly_ne_zero_of_genericAgree [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
    (hG : GenericAgree (evalP R)) : diag₄₅ (slopePoly R) ≠ 0 := by
  intro hd
  set ρ := Symmetry.gen 2 with hρ
  have hρi : Injective ρ := ρ.injective
  have hρρ : ∀ j, ρ (ρ j) = j := Symmetry.genFun_genFun 2
  set R' := rename ρ R with hR'_def
  have hdeg : ∀ j, R'.degreeOf (ρ j) = R.degreeOf j := fun j ↦ degreeOf_rename_of_injective hρi j
  have hirr' : Irreducible R' :=
    (MulEquiv.irreducible_iff (renameEquiv K ρ).toMulEquiv).mpr hirr
  have hR' : PolyMA R' := fun v ↦ by rw [← hρρ v, hdeg]; exact hR _
  have hvars' : R'.vars = {1, 2, 3, 4, 5, 6, 7} := by
    ext j
    rw [mem_vars_iff_degreeOf_ne_zero, ← hρρ j, hdeg, ← mem_vars_iff_degreeOf_ne_zero, hvars]
    fin_cases j <;> decide
  have hev : evalP R' = fun f ↦ evalP R (f ∘ ρ) := by
    funext f
    rw [evalP, hR'_def, eval_rename]
    rfl
  have hG' : GenericAgree (evalP R') := by
    rw [hev]
    exact (genericAgree_comp_gen_two_iff (evalP R)).mpr hG
  have hupd : ∀ (x : Fin 8 → K) (c : K), update x 7 c ∘ ρ = update (x ∘ ρ) 7 c := fun x c ↦ by
    funext i
    by_cases hi : i = 7
    · subst hi; simp [hρ]; rfl
    · have : ρ i ≠ 7 := fun h ↦ hi (by rw [← hρρ i, h]; rfl)
      simp [update_of_ne hi, update_of_ne this]
  have hS' : slopePoly R' = rename ρ (slopePoly R) := by
    apply MvPolynomial.funext
    intro x
    rw [eval_slopePoly, eval_rename, eval_slopePoly, slope, slope, hev]
    simp only [hupd]
  have n7S : (7 : Fin 8) ∉ (slopePoly R).vars := fun h ↦ by
    simpa using vars_slopePoly_subset R h
  obtain ⟨eS, -⟩ := eq_mul_of_diag₄₅_eq_zero (polyMA_slopePoly hR) n7S hd
  apply diag₅₆_slopePoly_ne_zero_of_genericAgree hirr' hR' hvars' hG'
  have e5 : ρ 5 = 5 := rfl
  have e4 : ρ 4 = 6 := rfl
  have hX : diag₅₆ (X 5 - X 6 : MvPolynomial (Fin 8) K) = 0 := by
    simp [diag₅₆]
  rw [hS', eS, map_mul, map_mul, map_sub, rename_X, rename_X, e5, e4, hX, zero_mul]

end Diag

end IntegrableSystems.CubeType
