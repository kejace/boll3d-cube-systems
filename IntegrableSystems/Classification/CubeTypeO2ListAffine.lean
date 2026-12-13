module

public import IntegrableSystems.Classification.CubeTypeO2ListMiwa
public import IntegrableSystems.Classification.CubeTypeN2HomQuadRed

/-!
# Rank-one affine members of the expected O2 list are pole-rich

Notes `docs/conjectures/o2-mixed-content-cover.md` §12.

* `poleRich_affine`: `γ + linear b` with `b₇ ≠ 0`, `b` rank one and `b₄, b₅ ≠ 0` is pole-rich (any
  infinite field). The nineteen values are affine functions of the data with nonzero linear part
  (the tops have the coefficient `−b₄²/b₇²`, `−b₄b₅/b₇²` or `−b₅²/b₇²` at the second initial slot of
  their face, by the rank-one relation `b₁b₇ = b₄b₅`), so a generic datum avoids any finite set.
* `genericAgree_cubePull_affine`: every common Möbius image of a full-support rank-one affine
  member of `ExpectedBase` is GA.

Not claimed: edge quadrics, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListAffine

open Function Finset MvPolynomial
open O2MainConditional O2ListGA MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- The lower solved value of `γ + linear b`, as a polynomial in the eleven coordinates. -/
def lowP (γ : K) (b : Fin 8 → K) (j : Fin 4) : MvPolynomial (Fin 11) K :=
  C (-(b 7)⁻¹) * (C γ + redLower b j)

/-- The top of `γ + linear b` on upper face `i`, as a polynomial. -/
def topP (γ : K) (b : Fin 8 → K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  C (-(b 7)⁻¹) * (C (γ - γ * (b 7)⁻¹ * (b 4 + b 5 + b 6)) + redUpper b b i)

private theorem solve_aff (γ : K) (b : Fin 8 → K) (F : Fin 8 → K) :
    solve (fun f ↦ γ + linear b f) F = -(γ + b 0 * F 0 + b 1 * F 1 + b 2 * F 2 + b 3 * F 3 +
      b 4 * F 4 + b 5 * F 5 + b 6 * F 6) / b 7 := by
  simp [solve, slope, linear, update]
  ring_nf

private theorem slope_aff (γ : K) (b : Fin 8 → K) (F : Fin 8 → K) :
    slope (fun f ↦ γ + linear b f) F = b 7 := by
  simp [slope, linear, update]

theorem eval_lowP (γ : K) {b : Fin 8 → K} (z : Fin 11 → K) (j : Fin 4) :
    eval z (lowP γ b j) = solve (fun f ↦ γ + linear b f) ((initialOfCoords z).lowerFace j) := by
  rw [solve_aff]
  fin_cases j <;>
    simp [lowP, redLower, lowerIdx, Initial.lowerFace, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords] <;>
    ring

theorem eval_topP (γ : K) {b : Fin 8 → K} (hb7 : b 7 ≠ 0) (z : Fin 11 → K) (i : Fin 4) :
    eval z (topP γ b i) =
      solve (fun f ↦ γ + linear b f) ((initialOfCoords z).upperFace (fun f ↦ γ + linear b f) i) := by
  rw [solve_aff]
  fin_cases i <;>
    simp [topP, redUpper, redSolved, redLower, lowerIdx, upperIdx, upperLow, Initial.upperFace,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords,
      solve_aff] <;>
    field_simp <;> ring

private theorem eval_zero_redUpper (b : Fin 8 → K) (i : Fin 4) :
    eval (fun _ ↦ 0) (redUpper b b i) = 0 := by
  simp [redUpper, redSolved, redLower]

private theorem eval_zero_redLower (b : Fin 8 → K) (j : Fin 4) :
    eval (fun _ ↦ 0) (redLower b j) = 0 := by
  simp [redLower]

/-- The tops have a nonzero linear part (rank-one relation `b₁b₇ = b₄b₅`). -/
theorem redUpper_ne_zero {b : Fin 8 → K} (hb7 : b 7 ≠ 0) (hb : RankOne b) (hb4 : b 4 ≠ 0)
    (hb5 : b 5 ≠ 0) (i : Fin 4) : redUpper b b i ≠ 0 := by
  have h1 : b 1 * b 7 = b 4 * b 5 := hb.1
  intro h0
  fin_cases i
  · have e := congrArg (MvPolynomial.eval (Pi.single (5 : Fin 11) (1 : K))) h0
    simp [redUpper, redSolved, redLower, lowerIdx, upperIdx, upperLow] at e
    field_simp at e
    have : b 4 ^ 2 = 0 := by first | linear_combination -e + h1 | linear_combination e - h1
    exact hb4 (pow_eq_zero_iff (by norm_num) |>.mp this)
  · have e := congrArg (MvPolynomial.eval (Pi.single (5 : Fin 11) (1 : K))) h0
    simp [redUpper, redSolved, redLower, lowerIdx, upperIdx, upperLow] at e
    field_simp at e
    have : b 4 ^ 2 = 0 := by first | linear_combination -e + h1 | linear_combination e - h1
    exact hb4 (pow_eq_zero_iff (by norm_num) |>.mp this)
  · have e := congrArg (MvPolynomial.eval (Pi.single (6 : Fin 11) (1 : K))) h0
    simp [redUpper, redSolved, redLower, lowerIdx, upperIdx, upperLow] at e
    field_simp at e
    have : b 4 * b 5 = 0 := by first | linear_combination -e + h1 | linear_combination e - h1
    exact (mul_ne_zero hb4 hb5) this
  · have e := congrArg (MvPolynomial.eval (Pi.single (7 : Fin 11) (1 : K))) h0
    simp [redUpper, redSolved, redLower, lowerIdx, upperIdx, upperLow] at e
    field_simp at e
    have : b 5 ^ 2 = 0 := by first | linear_combination -e + h1 | linear_combination e - h1
    exact hb5 (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- The nonconstancy step: `C c * (C d + H) − C s ≠ 0` when `c ≠ 0`, `H ≠ 0`, `H(0) = 0`. -/
private theorem ne_C_of_affine {c d s : K} {H : MvPolynomial (Fin 11) K} (hc : c ≠ 0)
    (hH : H ≠ 0) (h0 : eval (fun _ ↦ 0) H = 0) : C c * (C d + H) - C s ≠ 0 := by
  intro h
  have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h
  simp only [map_sub, map_mul, map_add, eval_C, h0, add_zero, map_zero] at e0
  apply hH
  have : C c * H = 0 := by
    have h' : C c * (C d + H) = C s := sub_eq_zero.mp h
    rw [mul_add, ← C_mul] at h'
    have hs : s = c * d := by linear_combination -e0
    rw [hs] at h'
    simpa using h'
  exact (mul_eq_zero.mp this).resolve_left (by simpa using hc)

/-- **Rank-one affine rules are pole-rich** (any infinite field). -/
theorem poleRich_affine [Infinite K] {γ : K} {b : Fin 8 → K} (hb7 : b 7 ≠ 0) (hb : RankOne b)
    (hb4 : b 4 ≠ 0) (hb5 : b 5 ≠ 0) : PoleRich (fun f ↦ γ + linear b f) := by
  classical
  intro S
  have hc : -(b 7)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb7)
  have hL : ∀ j s, lowP γ b j - C s ≠ 0 := fun j s ↦
    ne_C_of_affine hc ((redLower_ne_zero_iff b j).mpr ⟨4, by decide, hb4⟩) (eval_zero_redLower b j)
  have hT : ∀ i s, topP γ b i - C s ≠ 0 := fun i s ↦
    ne_C_of_affine hc (redUpper_ne_zero hb7 hb hb4 hb5 i) (eval_zero_redUpper b i)
  have hX : ∀ (k : Fin 11) (s : K), (X k : MvPolynomial (Fin 11) K) - C s ≠ 0 := fun k s h ↦ by
    have := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ s + 1)) h
    simp at this
  have hG : (∏ s ∈ S, ((∏ k, ((X k : MvPolynomial (Fin 11) K) - C s)) *
      (∏ j, (lowP γ b j - C s)) * ∏ i, (topP γ b i - C s))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun s _ ↦ mul_ne_zero (mul_ne_zero
      (prod_ne_zero_iff.mpr fun k _ ↦ hX k s) (prod_ne_zero_iff.mpr fun j _ ↦ hL j s))
      (prod_ne_zero_iff.mpr fun i _ ↦ hT i s)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hG
  have hzs : ∀ s ∈ S, (∀ k, z k ≠ s) ∧ (∀ j, eval z (lowP γ b j) ≠ s) ∧
      (∀ i, eval z (topP γ b i) ≠ s) := fun s hs ↦ by
    rw [map_prod] at hz
    have h := prod_ne_zero_iff.mp hz s hs
    simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at h
    refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · exact prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h)) k (mem_univ k)
        (sub_eq_zero.mpr hk)
    · exact prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul h)) j (mem_univ j)
        (sub_eq_zero.mpr hj)
    · exact prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (mem_univ i) (sub_eq_zero.mpr hi)
  have hs7 : ∀ F, slope (fun f ↦ γ + linear b f) F ≠ 0 := fun F ↦ by rw [slope_aff]; exact hb7
  refine ⟨initialOfCoords z, ⟨hs7 _, hs7 _, hs7 _, hs7 _, hs7 _, hs7 _, hs7 _, hs7 _⟩,
    fun x hx hxS ↦ ?_⟩
  obtain ⟨hk, hj, hi⟩ := hzs x hxS
  have lj : ∀ j, solve (fun f ↦ γ + linear b f) ((initialOfCoords z).lowerFace j) ≠ x :=
    fun j ↦ by rw [← eval_lowP]; exact hj j
  have ti : ∀ i, solve (fun f ↦ γ + linear b f)
      ((initialOfCoords z).upperFace (fun f ↦ γ + linear b f) i) ≠ x :=
    fun i ↦ by rw [← eval_topP γ hb7]; exact hi i
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hk 0 h.symm
  · exact hk 1 h.symm
  · exact hk 2 h.symm
  · exact hk 3 h.symm
  · exact hk 4 h.symm
  · exact hk 5 h.symm
  · exact hk 6 h.symm
  · exact hk 7 h.symm
  · exact hk 8 h.symm
  · exact hk 9 h.symm
  · exact hk 10 h.symm
  · exact lj 0 h.symm
  · exact lj 1 h.symm
  · exact lj 2 h.symm
  · exact lj 3 h.symm
  · exact ti 0 h.symm
  · exact ti 1 h.symm
  · exact ti 2 h.symm
  · exact ti 3 h.symm

/-- **Every common Möbius image of a full-support rank-one affine member of `ExpectedBase` is
GA** (characteristic `0`). -/
theorem genericAgree_cubePull_affine [CharZero K] {γ : K} {b : Fin 8 → K} (hb7 : b 7 ≠ 0)
    (hb : RankOne b) (hv : (C γ + linPoly b : MvPolynomial (Fin 8) K).vars = Finset.univ)
    (hMA : PolyMA (C γ + linPoly b : MvPolynomial (Fin 8) K)) {g : K × K × K × K}
    (hg : gdet g ≠ 0) {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (C a * cubePull (C γ + linPoly b) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have e : evalP (C γ + linPoly b : MvPolynomial (Fin 8) K) = fun f ↦ γ + linear b f := by
    funext f; rw [← evalP_linPoly]; simp [evalP]
  have hbv : ∀ v, b v ≠ 0 := fun v hv0 ↦ by
    have hmem : v ∈ (C γ + linPoly b : MvPolynomial (Fin 8) K).vars := by rw [hv]; exact mem_univ v
    have hsub : (C γ + linPoly b : MvPolynomial (Fin 8) K).vars ⊆ Finset.univ.erase v := by
      refine (vars_add_subset _ _).trans (union_subset (by simp) ?_)
      intro w hw
      obtain ⟨u, -, hu⟩ := mem_biUnion.mp (vars_sum_subset _ _ hw)
      by_cases hbu : b u = 0
      · simp [hbu] at hu
      · have hwu : w = u := by
          rw [vars_C_mul _ hbu, vars_X] at hu
          exact mem_singleton.mp hu
        exact mem_erase.mpr ⟨fun h ↦ hbu (hwu ▸ h ▸ hv0), mem_univ w⟩
    exact (mem_erase.mp (hsub hmem)).1 rfl
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inl ⟨γ, b, rfl, hb7, hb, hv⟩)) hMA
    (by rw [e]; exact poleRich_affine hb7 hb (hbv 4) (hbv 5)) hg ha)

end

end IntegrableSystems.CubeType.O2ListAffine
