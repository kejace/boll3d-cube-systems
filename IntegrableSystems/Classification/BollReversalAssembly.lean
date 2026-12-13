module

public import IntegrableSystems.Classification.BollReversalOpen
public import IntegrableSystems.Classification.BollCornerDet
public import IntegrableSystems.Classification.BollLemma36

/-!
# S3.N2-CAC (ii), even half: reversal from three corner determinants

Blueprint chapter `Classification_BollReversalAssembly`.

* `exists_regular_revGood_revImage_ne_zero` (infinite `K`): for multi-affine `q` with
  `single q` consistent and `Δ₀₃, Δ₁₃, Δ₂₃ ≠ 0`, every nonempty principal open set contains a
  regular datum `d` with `RevGood q (revImage q d)`.
* `single_quadReverse_consistent_of_cornerDet`: under the same hypotheses the reversed single
  system is consistent.
* `single_quadReverse_consistent_of_irreducible`, `single_quadReverse_consistent_of_nondegIn`:
  the corner determinants are nonzero for irreducible `q` in which every variable occurs, in
  particular under the odd-half hypotheses of `BollLemma36`.
* `reversalIrredQuad = X₃ - X₁`: irreducible, multi-affine, `single` consistent, but its
  reversal has no regular datum. Irreducibility alone does not suffice for reversal.

Scope: reversal of consistency for `Δ₀₃, Δ₁₃, Δ₂₃ ≠ 0`. No tetrahedron property is proved here,
and no existence of a quad satisfying the hypotheses is claimed. Not an N2, O2 or CAC
classification result; BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial Function

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — locally rational corner determinants -/

omit [Field K] in
private theorem vec_comp' (a b c d : (Fin 4 → K) → K) (z : Fin 4 → K) :
    (fun j ↦ (![a, b, c, d] : Fin 4 → (Fin 4 → K) → K) j z) = ![a z, b z, c z, d z] := by
  funext j
  fin_cases j <;> rfl

private theorem ratAt_q4OppDet (q : MvPolynomial (Fin 4) K) {y : Fin 4 → K}
    {a b : (Fin 4 → K) → K} (ha : RatAt y a) (hb : RatAt y b) :
    RatAt y (fun z ↦ q4OppDet q (a z) (b z)) := by
  refine (RatAt.eval_comp (cornerDetPoly q 0 3)
    (ratAt_vec (ratAt_const y 0) ha hb (ratAt_const y 0))).congr fun z ↦ ?_
  rw [vec_comp', eval_cornerDetPoly_zero_three]
  rfl

private theorem ratAt_q4Biquad01 (q : MvPolynomial (Fin 4) K) {y : Fin 4 → K}
    {a b : (Fin 4 → K) → K} (ha : RatAt y a) (hb : RatAt y b) :
    RatAt y (fun z ↦ q4Biquad01 q (a z) (b z)) := by
  refine (RatAt.eval_comp (cornerDetPoly q 2 3)
    (ratAt_vec ha hb (ratAt_const y 0) (ratAt_const y 0))).congr fun z ↦ ?_
  rw [vec_comp', eval_cornerDetPoly_two_three]
  rfl

/-! ## The assembly -/

/-- **A dense set of reversible forward data** (infinite `K`). For multi-affine `q` with
`single q` consistent and `Δ₀₃, Δ₁₃, Δ₂₃ ≠ 0`, every nonzero `F` has a nonzero value at some
regular datum `d` of `single q` with `RevGood q (revImage q d)`. Project-local. -/
theorem exists_regular_revGood_revImage_ne_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (h03 : cornerDetPoly q 0 3 ≠ 0) (h13 : cornerDetPoly q 1 3 ≠ 0)
    (h23 : cornerDetPoly q 2 3 ≠ 0) {F : MvPolynomial (Fin 4) K} (hF : F ≠ 0) :
    ∃ d, eval d F ≠ 0 ∧ (BollSystem.single q).Regular d ∧ RevGood q (revImage q d) := by
  set S := BollSystem.single q with hS
  have hMA : ∀ j i, (S.face j).degreeOf i ≤ 1 := fun j i ↦ by
    rw [hS, BollSystem.face_single]; exact hq i
  have hR : S.clrRegPoly ≠ 0 := BollSystem.clrRegPoly_ne_zero hMA hc.1
  let g : Fin 8 → (Fin 4 → K) → K :=
    ![fun z ↦ q4OppDet q (z 1) (z 2), fun z ↦ q4OppDet q (z 2) (z 3),
      fun z ↦ q4OppDet q (z 1) (z 3), fun z ↦ q4Biquad01 q (z 0) (z 1),
      fun z ↦ q4OppDet q (S.x₁₃ z) (S.x₂₃ z), fun z ↦ q4OppDet q (S.x₁₂ z) (S.x₁₃ z),
      fun z ↦ q4OppDet q (S.x₁₂ z) (S.x₂₃ z), fun z ↦ q4Biquad01 q (z 2) (S.x₁₂ z)]
  have hg : ∀ k, ∃ y, RatAt y (g k) ∧ g k y ≠ 0 := by
    intro k
    fin_cases k
    · obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.2 h03
      refine ⟨y, ?_, ?_⟩
      · exact ratAt_q4OppDet q (ratAt_coord y 1) (ratAt_coord y 2)
      · show q4OppDet q (y 1) (y 2) ≠ 0
        rwa [eval_cornerDetPoly_zero_three] at hy
    · obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 0 3] ![![0, 2, 3, 1]]
        (by intro i; fin_cases i; decide) (by intro i; fin_cases i; exact h03)
      refine ⟨f, ratAt_q4OppDet q (ratAt_coord f 2) (ratAt_coord f 3), ?_⟩
      have := hf 0
      change eval (f ∘ ![0, 2, 3, 1]) (cornerDetPoly q 0 3) ≠ 0 at this
      rw [eval_cornerDetPoly_zero_three] at this
      exact this
    · obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 0 3] ![![0, 1, 3, 2]]
        (by intro i; fin_cases i; decide) (by intro i; fin_cases i; exact h03)
      refine ⟨f, ratAt_q4OppDet q (ratAt_coord f 1) (ratAt_coord f 3), ?_⟩
      have := hf 0
      change eval (f ∘ ![0, 1, 3, 2]) (cornerDetPoly q 0 3) ≠ 0 at this
      rw [eval_cornerDetPoly_zero_three] at this
      exact this
    · obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.2 h23
      refine ⟨y, ?_, ?_⟩
      · exact ratAt_q4Biquad01 q (ratAt_coord y 0) (ratAt_coord y 1)
      · show q4Biquad01 q (y 0) (y 1) ≠ 0
        rwa [eval_cornerDetPoly_two_three] at hy
    · obtain ⟨d, s1, s2, h⟩ := exists_oppDet_x₁₃_x₂₃ hq h03 h13
      refine ⟨d, ratAt_q4OppDet q (ratAt_q4Solve q (ratAt_coord d 0) (ratAt_coord d 1)
        (ratAt_coord d 3) s1) (ratAt_q4Solve q (ratAt_coord d 0) (ratAt_coord d 2)
        (ratAt_coord d 3) s2), h⟩
    · obtain ⟨d, s1, s2, h⟩ := exists_oppDet_x₁₂_x₁₃ hq h03 h23
      refine ⟨d, ratAt_q4OppDet q (ratAt_q4Solve q (ratAt_coord d 0) (ratAt_coord d 1)
        (ratAt_coord d 2) s1) (ratAt_q4Solve q (ratAt_coord d 0) (ratAt_coord d 1)
        (ratAt_coord d 3) s2), h⟩
    · obtain ⟨d, s1, s2, h⟩ := exists_oppDet_x₁₂_x₂₃ hq h03 h13 h23
      refine ⟨d, ratAt_q4OppDet q (ratAt_q4Solve q (ratAt_coord d 0) (ratAt_coord d 1)
        (ratAt_coord d 2) s1) (ratAt_q4Solve q (ratAt_coord d 0) (ratAt_coord d 2)
        (ratAt_coord d 3) s2), h⟩
    · obtain ⟨d, s1, h⟩ := exists_biquad01_x₂_x₁₂ hq h13 h23
      refine ⟨d, ratAt_q4Biquad01 q (ratAt_coord d 2) (ratAt_q4Solve q (ratAt_coord d 0)
        (ratAt_coord d 1) (ratAt_coord d 2) s1), h⟩
  obtain ⟨z, hz, hgz⟩ := exists_common_ne_zero g hg (mul_ne_zero hF hR)
  rw [map_mul] at hz
  have hreg : S.Regular z :=
    (BollSystem.regular_iff_eval_clrRegPoly_ne_zero hMA z).2 (right_ne_zero_of_mul hz)
  exact ⟨z, left_ne_zero_of_mul hz, hreg, revGood_revImage hq hc hreg (hgz 0) (hgz 1) (hgz 2)
    (hgz 3) (hgz 4) (hgz 5) (hgz 6) (hgz 7)⟩

/-- **Reversal from three corner determinants** (infinite `K`). For multi-affine `q` with
`single q` consistent and `Δ₀₃, Δ₁₃, Δ₂₃ ≠ 0`, `single (quadReverse q)` is consistent.
Project-local (Boll Lemma 3.6, even half). -/
theorem single_quadReverse_consistent_of_cornerDet [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (h03 : cornerDetPoly q 0 3 ≠ 0) (h13 : cornerDetPoly q 1 3 ≠ 0)
    (h23 : cornerDetPoly q 2 3 ≠ 0) :
    (BollSystem.single (quadReverse q)).Consistent := by
  obtain ⟨d, -, -, hd⟩ :=
    exists_regular_revGood_revImage_ne_zero hq hc h03 h13 h23 (one_ne_zero (α := MvPolynomial (Fin 4) K))
  exact single_quadReverse_consistent_of_exists_revGood hq hc ⟨_, hd⟩

/-- **Reversal for irreducible quads in which every variable occurs** (infinite `K`).
Project-local. The hypothesis on the variables cannot be dropped (`reversalIrredQuad`). -/
theorem single_quadReverse_consistent_of_irreducible [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) :
    (BollSystem.single (quadReverse q)).Consistent :=
  single_quadReverse_consistent_of_cornerDet hq hc
    (cornerDetPoly_ne_zero_of_irreducible hq hirr (by decide) (hv 0) (hv 3))
    (cornerDetPoly_ne_zero_of_irreducible hq hirr (by decide) (hv 1) (hv 3))
    (cornerDetPoly_ne_zero_of_irreducible hq hirr (by decide) (hv 2) (hv 3))

/-- **Reversal under the odd-half hypotheses** (infinite `K`): `NondegIn (swapDetP q) 0 3` and
`biquad03P q ≠ 0`. No existence of such `q` is claimed. Project-local. -/
theorem single_quadReverse_consistent_of_nondegIn [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hh : NondegIn (swapDetP q) 0 3) (hk0 : biquad03P q ≠ 0) :
    (BollSystem.single (quadReverse q)).Consistent := by
  obtain ⟨hirr, hdeg⟩ := irreducible_of_nondegIn hq hh hk0
  refine single_quadReverse_consistent_of_irreducible hq hirr (fun i ↦ ?_) hc
  exact mem_vars_iff_degreeOf_ne_zero.2 (by rw [hdeg i]; exact one_ne_zero)

/-! ## Irreducibility alone does not suffice -/

/-- The irreducible quad `X₃ - X₁` (slots `0, 2` missing): consistent, but its reversal has
no regular datum. Project-local counterexample. -/
def reversalIrredQuad : MvPolynomial (Fin 4) K := X 3 - X 1

private theorem irreducible_of_totalDegree_le_one' {p : MvPolynomial (Fin 4) K}
    (hle : p.totalDegree ≤ 1) (x y : Fin 4 → K) (hxy : eval x p ≠ eval y p) :
    Irreducible p := by
  have hp0 : p.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hxy
    rw [h0]
    simp
  have hp : p ≠ 0 := by rintro rfl; simp at hxy
  have hC (a : MvPolynomial (Fin 4) K) (ha : a ≠ 0) (h : a.totalDegree = 0) : IsUnit a := by
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have hc : a.coeff 0 ≠ 0 := by
      intro hc
      rw [hc, map_zero] at h
      exact ha h
    rw [h]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  refine irreducible_iff.mpr ⟨fun hu ↦ hp0 ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have := totalDegree_mul_of_isDomain hp hv0
    rw [hv, totalDegree_one] at this
    omega
  · subst hab
    have ha : a ≠ 0 := left_ne_zero_of_mul hp
    have hb : b ≠ 0 := right_ne_zero_of_mul hp
    have := totalDegree_mul_of_isDomain ha hb
    rcases Nat.eq_zero_or_pos a.totalDegree with h | h
    · exact Or.inl (hC a ha h)
    · exact Or.inr (hC b hb (by omega))

private theorem totalDegree_reversalIrredQuad :
    (reversalIrredQuad : MvPolynomial (Fin 4) K).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp [totalDegree_X])

/-- `X₃ - X₁` is irreducible. Project-local. -/
theorem reversalIrredQuad_irreducible : Irreducible (reversalIrredQuad : MvPolynomial (Fin 4) K) :=
  irreducible_of_totalDegree_le_one' totalDegree_reversalIrredQuad 0 ![0, 0, 0, 1]
    (by simp [reversalIrredQuad])

/-- `X₃ - X₁` is multi-affine. Project-local. -/
theorem reversalIrredQuad_degreeOf (i : Fin 4) :
    (reversalIrredQuad : MvPolynomial (Fin 4) K).degreeOf i ≤ 1 :=
  (degreeOf_le_totalDegree _ i).trans totalDegree_reversalIrredQuad

private theorem q4Slope_reversalIrredQuad (a b c : K) :
    q4Slope (reversalIrredQuad : MvPolynomial (Fin 4) K) a b c = 1 := by
  simp [q4Slope, reversalIrredQuad]

private theorem q4Solve_reversalIrredQuad (a b c : K) :
    q4Solve (reversalIrredQuad : MvPolynomial (Fin 4) K) a b c = b := by
  rw [q4Solve, q4Slope_reversalIrredQuad]
  simp [reversalIrredQuad]

/-- The single system of `X₃ - X₁` is consistent (any field). Project-local. -/
theorem reversalIrredQuad_consistent :
    (BollSystem.single (reversalIrredQuad : MvPolynomial (Fin 4) K)).Consistent := by
  have hreg : ∀ d, (BollSystem.single (reversalIrredQuad : MvPolynomial (Fin 4) K)).Regular d :=
    fun d ↦ by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [BollSystem.single, q4Slope_reversalIrredQuad] <;> exact one_ne_zero
  refine ⟨⟨0, hreg 0⟩, fun d _ ↦ ?_⟩
  simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.x₁₂,
    BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single, q4Solve_reversalIrredQuad]
  exact ⟨trivial, trivial⟩

/-- The reversal of `X₃ - X₁` has no regular datum, so its single system is not consistent
(any field). Project-local counterexample: irreducibility alone does not give reversal. -/
theorem reversalIrredQuad_reverse_not_consistent :
    ¬ (BollSystem.single (quadReverse (reversalIrredQuad : MvPolynomial (Fin 4) K))).Consistent := by
  rintro ⟨⟨d, h1, -⟩, -⟩
  apply h1
  simp [BollSystem.single, q4Slope, eval_quadReverse, reversalIrredQuad]

end

end IntegrableSystems.CubeType
