module

public import IntegrableSystems.Classification.BollSystemClear

/-!
# S3.N2-CAC (ii), even half: cube reversal of a single quad

Blueprint chapter `Classification_BollReversal`.

The even half of Boll's Lemma 3.6 would follow from the odd half applied to the reversed cube
(`x ↔ x₁₂₃`, `xᵢ ↔ x_{jk}`), whose single-equation system is `single (quadReverse q)` with
`quadReverse q (a, b, c, d) = q (d, c, b, a)`.

* `quadReverse`, `eval_quadReverse`, `degreeOf_quadReverse`, `quadReverse_quadReverse`,
  `q4Slope_quadReverse`, `q4Solve_quadReverse`: the reversed quad; its last slot is slot `0`
  of `q`.
* `reversalCounterQuad K = X₃ (X₀ + X₁ + X₂)`: `single` of it is consistent (every solve is `0`),
  while `single` of its reversal is regular at `(1; 1, 1, t)` with tops `2 + 2t`, `3 + t`, `3 + t`,
  hence not consistent for `t ∉ {0, 1}` (`reversalCounterQuad_reverse_not_consistent`,
  `exists_consistent_not_quadReverse`).
* `BollSystem.faces_of_clrCross`: if both cleared crosses of a multi-affine system vanish, the
  `B̄`-top is a root of `Ā` and `C̄` wherever the lower slopes and the `B̄` slope are nonzero.
* `revX₁ … revDatum`, `RevGood` (conditions g0–g6), `single_quadReverse_x₂₃/x₁₃/topA`,
  `single_revDatum`, `single_quadReverse_agree_of_revGood`: pointwise agreement of the reversed
  tops on the reversal-good set, for multi-affine `q` with both crosses of `single q` zero.
* `single_quadReverse_consistent_of_dense` (`Infinite K`): `single q` consistent and the
  density hypothesis "every nonzero `F` is nonzero at some reversal-good point" imply
  `single (quadReverse q)` consistent.

Scope: the unconditional implication "`q` multi-affine and `single q` consistent ⇒
`single (quadReverse q)` consistent" is **false**. The counterexample is reducible, so it is not a
Boll quad, and it fails the BollLemma36 nondegeneracy; nothing here says anything about irreducible
or nondegenerate quads. The bridge is conditional on the stated density hypothesis; whether a
nondegeneracy condition (e.g. the BollLemma36 `NondegIn` hypotheses) implies it is open. Not an
N2, O2 or CAC classification result; BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Reversal -/

/-- The reversed quad `q̃(a, b, c, d) = q(d, c, b, a)`: the single-equation system of the
reversed cube. Project-local (Boll Lemma 3.6, even half). -/
def quadReverse (q : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.rev q

/-- Evaluation of the reversed quad. Project-local. -/
theorem eval_quadReverse (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (quadReverse q) = eval (y ∘ Fin.rev) q :=
  eval_rename _ _ _

/-- Degrees of the reversed quad. Project-local. -/
theorem degreeOf_quadReverse (q : MvPolynomial (Fin 4) K) (i : Fin 4) :
    (quadReverse q).degreeOf i = q.degreeOf (Fin.rev i) := by
  conv_lhs => rw [← Fin.rev_rev i]
  exact degreeOf_rename_of_injective Fin.rev_injective _

/-- Reversal is an involution. Project-local. -/
theorem quadReverse_quadReverse (q : MvPolynomial (Fin 4) K) :
    quadReverse (quadReverse q) = q := by
  rw [quadReverse, quadReverse, rename_rename]
  have h : (Fin.rev ∘ Fin.rev : Fin 4 → Fin 4) = id := funext Fin.rev_rev
  rw [h, rename_id_apply]

private theorem rev_vec (a b c t : K) :
    (![a, b, c, t] : Fin 4 → K) ∘ Fin.rev = Function.update ![0, c, b, a] 0 t := by
  funext j
  fin_cases j <;> rfl

/-- The last-slot slope of the reversed quad is the slot-`0` slope of `q`. Project-local. -/
theorem q4Slope_quadReverse (q : MvPolynomial (Fin 4) K) (a b c : K) :
    q4Slope (quadReverse q) a b c = slotSlope q 0 ![0, c, b, a] := by
  rw [q4Slope, slotSlope, eval_quadReverse, eval_quadReverse, rev_vec, rev_vec]

/-- The last-slot solve of the reversed quad is the slot-`0` solve of `q`. Project-local. -/
theorem q4Solve_quadReverse (q : MvPolynomial (Fin 4) K) (a b c : K) :
    q4Solve (quadReverse q) a b c = slotSolve q 0 ![0, c, b, a] := by
  rw [q4Solve, slotSolve, q4Slope_quadReverse, eval_quadReverse, rev_vec]

/-! ## Reversal does not preserve consistency -/

variable (K) in
/-- The counterexample quad `X₃ (X₀ + X₁ + X₂)`, i.e. `d (a + b + c)`. Project-local. -/
def reversalCounterQuad : MvPolynomial (Fin 4) K :=
  X 3 * (X 0 + X 1 + X 2)

private theorem counterSum_ne_zero : (X 0 + X 1 + X 2 : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have e := congrArg (eval ![1, 0, 0, 0]) h
  simp at e

private theorem degreeOf_counterSum (i : Fin 4) :
    (X 0 + X 1 + X 2 : MvPolynomial (Fin 4) K).degreeOf i = if i = 3 then 0 else 1 := by
  classical
  have hle : (X 0 + X 1 + X 2 : MvPolynomial (Fin 4) K).degreeOf i ≤
      if i = 3 then 0 else 1 := by
    refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
      (max_le ?_ ?_)) ?_) <;> rw [degreeOf_X] <;> fin_cases i <;> simp
  split_ifs with h
  · exact Nat.le_zero.mp (by simpa [h] using hle)
  · refine le_antisymm (by simpa [h] using hle) ?_
    have hm : Finsupp.single i 1 ∈ (X 0 + X 1 + X 2 : MvPolynomial (Fin 4) K).support := by
      rw [mem_support_iff]
      fin_cases i <;> simp_all [coeff_X, Finsupp.single_eq_single_iff]
    simpa using monomial_le_degreeOf i hm

/-- Every variable occurs in `reversalCounterQuad` with degree one. Project-local. -/
theorem reversalCounterQuad_degreeOf (i : Fin 4) :
    (reversalCounterQuad K).degreeOf i = 1 := by
  classical
  rw [reversalCounterQuad, degreeOf_mul_eq (X_ne_zero _) counterSum_ne_zero,
    degreeOf_counterSum, degreeOf_X]
  fin_cases i <;> simp

private theorem eval_counter (y : Fin 4 → K) :
    eval y (reversalCounterQuad K) = y 3 * (y 0 + y 1 + y 2) := by
  simp [reversalCounterQuad]

private theorem q4Slope_counter (a b c : K) :
    q4Slope (reversalCounterQuad K) a b c = a + b + c := by
  simp [q4Slope, eval_counter]

private theorem q4Solve_counter (a b c : K) : q4Solve (reversalCounterQuad K) a b c = 0 := by
  simp [q4Solve, eval_counter]

/-- `single (reversalCounterQuad K)` is consistent: every solve is `0`, and `(-1; 1, 1, 1)` is
regular. Project-local. -/
theorem reversalCounterQuad_consistent :
    (BollSystem.single (reversalCounterQuad K)).Consistent := by
  refine ⟨⟨![-1, 1, 1, 1], ?_⟩, fun d _ ↦ ?_⟩
  · simp only [BollSystem.Regular, BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃,
      BollSystem.x₂₃, q4Slope_counter, q4Solve_counter]
    norm_num
  · simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.single,
      q4Solve_counter]
    simp

private theorem eval_counter_rev (y : Fin 4 → K) :
    eval y (quadReverse (reversalCounterQuad K)) = y 0 * (y 3 + y 2 + y 1) := by
  rw [eval_quadReverse, eval_counter]
  rfl

private theorem q4Slope_counter_rev (a b c : K) :
    q4Slope (quadReverse (reversalCounterQuad K)) a b c = a := by
  simp [q4Slope, eval_counter_rev]
  ring

private theorem q4Solve_counter_rev {a : K} (ha : a ≠ 0) (b c : K) :
    q4Solve (quadReverse (reversalCounterQuad K)) a b c = -(b + c) := by
  rw [q4Solve, q4Slope_counter_rev, eval_counter_rev]
  simp only [Matrix.cons_val]
  field_simp
  ring

/-- `single` of the reversed counterexample at `(1; 1, 1, t)`, `t ≠ 0`: regular, with tops
`2 + 2t`, `3 + t`, `3 + t`. Project-local. -/
theorem reversalCounterQuad_reverse_packet {t : K} (ht : t ≠ 0) :
    (BollSystem.single (quadReverse (reversalCounterQuad K))).Regular ![1, 1, 1, t] ∧
      (BollSystem.single (quadReverse (reversalCounterQuad K))).topA ![1, 1, 1, t] = 2 + 2 * t ∧
      (BollSystem.single (quadReverse (reversalCounterQuad K))).topB ![1, 1, 1, t] = 3 + t ∧
      (BollSystem.single (quadReverse (reversalCounterQuad K))).topC ![1, 1, 1, t] = 3 + t := by
  simp only [BollSystem.Regular, BollSystem.topA, BollSystem.topB, BollSystem.topC,
    BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃, q4Slope_counter_rev,
    Matrix.cons_val, q4Solve_counter_rev one_ne_zero, q4Solve_counter_rev ht]
  refine ⟨⟨one_ne_zero, one_ne_zero, one_ne_zero, ht, one_ne_zero, one_ne_zero⟩, ?_, ?_, ?_⟩ <;>
    ring

/-- For `t ∉ {0, 1}`, `single` of the reversed counterexample is not consistent. Project-local. -/
theorem reversalCounterQuad_reverse_not_consistent {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ¬ (BollSystem.single (quadReverse (reversalCounterQuad K))).Consistent := by
  intro hc
  obtain ⟨hreg, hA, hB, -⟩ := reversalCounterQuad_reverse_packet ht0
  have e := (hc.2 _ hreg).1
  rw [hA, hB] at e
  exact ht1 (by linear_combination e)

/-- **Reversal does not preserve consistency.** Over an infinite field there is a quad with every
degree one whose `single` system is consistent, while `single` of its reversal has a regular
datum and is not consistent. Project-local. -/
theorem exists_consistent_not_quadReverse [Infinite K] :
    ∃ q : MvPolynomial (Fin 4) K, (∀ i, q.degreeOf i = 1) ∧ (BollSystem.single q).Consistent ∧
      (∃ d, (BollSystem.single (quadReverse q)).Regular d) ∧
      ¬ (BollSystem.single (quadReverse q)).Consistent := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  exact ⟨reversalCounterQuad K, reversalCounterQuad_degreeOf, reversalCounterQuad_consistent,
    ⟨_, (reversalCounterQuad_reverse_packet ht.1).1⟩,
    reversalCounterQuad_reverse_not_consistent ht.1 ht.2⟩

/-! ## Two cross identities put the `B̄`-top on `Ā` and `C̄` -/

omit [Field K] in
private theorem update_last (a b c t y : K) :
    Function.update ![a, b, c, t] 3 y = ![a, b, c, y] := by
  funext j
  fin_cases j <;> rfl

private theorem eval_q4_affine {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (a b c t : K) : eval ![a, b, c, t] q = q4Slope q a b c * t + q4B q a b c := by
  have h := eval_update_affine hq 3 ![a, b, c, 0] t
  rw [update_last, update_last] at h
  rw [h, q4B, q4Slope, slotSlope, update_last, update_last]

/-- If both cleared crosses of `S` vanish, the `B̄`-top satisfies the faces `Ā` and `C̄` wherever
the three lower slopes and the `B̄` slope are nonzero; no `Ā`/`C̄` slope is assumed nonzero.
Project-local (Boll Lemma 3.6, even half). -/
theorem BollSystem.faces_of_clrCross (S : BollSystem K)
    (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    (hAB : S.clrCrossAB = 0) (hBC : S.clrCrossBC = 0) {p : Fin 4 → K}
    (hA : q4Slope S.A (p 0) (p 1) (p 2) ≠ 0) (hB : q4Slope S.B (p 0) (p 2) (p 3) ≠ 0)
    (hC : q4Slope S.C (p 0) (p 1) (p 3) ≠ 0)
    (hSB : q4Slope S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) ≠ 0) :
    eval ![p 3, S.x₁₃ p, S.x₂₃ p, S.topB p] S.Ab = 0 ∧
      eval ![p 2, S.x₁₂ p, S.x₂₃ p, S.topB p] S.Cb = 0 := by
  have hAb : ∀ i, S.Ab.degreeOf i ≤ 1 := hMA 3
  have hCb : ∀ i, S.Cb.degreeOf i ≤ 1 := hMA 5
  obtain ⟨eCA, eSA, eCB, eSB, eCC, eSC⟩ := BollSystem.eval_clrUpper hMA p hA hB hC
  have e1 := congrArg (eval p) hAB
  have e2 := congrArg (eval p) hBC
  rw [BollSystem.clrCrossAB, map_sub, map_mul, map_mul, map_zero, eCA, eSA, eCB, eSB] at e1
  rw [BollSystem.clrCrossBC, map_sub, map_mul, map_mul, map_zero, eCB, eSB, eCC, eSC] at e2
  rw [eval_q4_affine hAb, eval_q4_affine hCb, BollSystem.topB, q4Solve_eq_q4B]
  have hD : q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.B (p 0) (p 2) (p 3) *
      q4Slope S.C (p 0) (p 1) (p 3) ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have h1 : q4B S.Ab (p 3) (S.x₁₃ p) (S.x₂₃ p) * q4Slope S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) -
      q4B S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) * q4Slope S.Ab (p 3) (S.x₁₃ p) (S.x₂₃ p) = 0 := by
    have : q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.B (p 0) (p 2) (p 3) *
        q4Slope S.C (p 0) (p 1) (p 3) * q4Slope S.C (p 0) (p 1) (p 3) *
        (q4B S.Ab (p 3) (S.x₁₃ p) (S.x₂₃ p) * q4Slope S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) -
          q4B S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) * q4Slope S.Ab (p 3) (S.x₁₃ p) (S.x₂₃ p)) = 0 := by
      linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hD hC)
  have h2 : q4B S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) * q4Slope S.Cb (p 2) (S.x₁₂ p) (S.x₂₃ p) -
      q4B S.Cb (p 2) (S.x₁₂ p) (S.x₂₃ p) * q4Slope S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) = 0 := by
    have : q4Slope S.A (p 0) (p 1) (p 2) * q4Slope S.B (p 0) (p 2) (p 3) *
        q4Slope S.C (p 0) (p 1) (p 3) * q4Slope S.A (p 0) (p 1) (p 2) *
        (q4B S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p) * q4Slope S.Cb (p 2) (S.x₁₂ p) (S.x₂₃ p) -
          q4B S.Cb (p 2) (S.x₁₂ p) (S.x₂₃ p) * q4Slope S.Bb (p 1) (S.x₁₂ p) (S.x₁₃ p)) = 0 := by
      linear_combination e2
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hD hA)
  constructor
  · field_simp
    linear_combination h1
  · field_simp
    linear_combination -h2

/-! ## The recovered datum and the reversal-good set -/

omit [Field K] in
private theorem update_first (a b c t u : K) :
    Function.update ![a, b, c, t] 0 u = ![u, b, c, t] := by
  funext j
  fin_cases j <;> rfl

omit [Field K] in
private theorem update_third (a b c t u : K) :
    Function.update ![a, b, c, t] 2 u = ![a, b, u, t] := by
  funext j
  fin_cases j <;> rfl

private theorem eval_slotSolve_zero {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {b c t : K} (hs : slotSlope q 0 ![0, b, c, t] ≠ 0) :
    eval ![slotSolve q 0 ![0, b, c, t], b, c, t] q = 0 := by
  rw [← update_first 0 b c t]
  exact (eval_update_eq_zero_iff hq hs _).2 rfl

private theorem eq_slotSolve_zero {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {b c t : K} (hs : slotSlope q 0 ![0, b, c, t] ≠ 0) {u : K} (h : eval ![u, b, c, t] q = 0) :
    u = slotSolve q 0 ![0, b, c, t] := by
  rw [← update_first 0 b c t] at h
  exact (eval_update_eq_zero_iff hq hs _).1 h

private theorem eval_slotSolve_two {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b t : K} (hs : slotSlope q 2 ![a, b, 0, t] ≠ 0) :
    eval ![a, b, slotSolve q 2 ![a, b, 0, t], t] q = 0 := by
  rw [← update_third a b 0 t]
  exact (eval_update_eq_zero_iff hq hs _).2 rfl

private theorem eq_slotSolve_two {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b t : K} (hs : slotSlope q 2 ![a, b, 0, t] ≠ 0) {u : K} (h : eval ![a, b, u, t] q = 0) :
    u = slotSolve q 2 ![a, b, 0, t] := by
  rw [← update_third a b 0 t] at h
  exact (eval_update_eq_zero_iff hq hs _).1 h

/-- Recovered `x₁` from `B̄(·, x₁₂, x₁₃, x₁₂₃)`, for a reversed datum
`y = (x₁₂₃; x₂₃, x₁₃, x₁₂)`. Project-local. -/
def revX₁ (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) : K :=
  slotSolve q 0 ![0, y 3, y 2, y 0]

/-- Recovered `x₂` from `C̄(·, x₁₂, x₂₃, x₁₂₃)`. Project-local. -/
def revX₂ (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) : K :=
  slotSolve q 0 ![0, y 3, y 1, y 0]

/-- Recovered `x` from `A(·, x₁, x₂, x₁₂)`. Project-local. -/
def revX (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) : K :=
  slotSolve q 0 ![0, revX₁ q y, revX₂ q y, y 3]

/-- Recovered `x₃` from `C(x, x₁, ·, x₁₃)`, solved in slot `2`. Project-local. -/
def revX₃ (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) : K :=
  slotSolve q 2 ![revX q y, revX₁ q y, 0, y 2]

/-- The recovered forward datum `(x; x₁, x₂, x₃)`. Project-local. -/
def revDatum (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) : Fin 4 → K :=
  ![revX q y, revX₁ q y, revX₂ q y, revX₃ q y]

/-- The reversal-good condition (g0)–(g6) on a reversed datum. Project-local. -/
def RevGood (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) : Prop :=
  (BollSystem.single (quadReverse q)).Regular y ∧
    slotSlope q 2 ![revX q y, revX₁ q y, 0, y 2] ≠ 0 ∧
    q4Slope q (revX q y) (revX₁ q y) (revX₂ q y) ≠ 0 ∧
    q4Slope q (revX q y) (revX₁ q y) (revX₃ q y) ≠ 0 ∧
    q4Slope q (revX q y) (revX₂ q y) (revX₃ q y) ≠ 0 ∧
    q4Slope q (revX₁ q y) (y 3) (y 2) ≠ 0 ∧
    slotSlope q 2 ![revX₂ q y, y 3, 0, y 0] ≠ 0

/-- The reversed system reads `x₂₃ = revX₁`. Project-local. -/
theorem single_quadReverse_x₂₃ (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    (BollSystem.single (quadReverse q)).x₂₃ y = revX₁ q y := by
  show q4Solve (quadReverse q) (y 0) (y 2) (y 3) = _
  rw [q4Solve_quadReverse]
  rfl

/-- The reversed system reads `x₁₃ = revX₂`. Project-local. -/
theorem single_quadReverse_x₁₃ (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    (BollSystem.single (quadReverse q)).x₁₃ y = revX₂ q y := by
  show q4Solve (quadReverse q) (y 0) (y 1) (y 3) = _
  rw [q4Solve_quadReverse]
  rfl

/-- The reversed system reads `topA = revX`. Project-local. -/
theorem single_quadReverse_topA (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    (BollSystem.single (quadReverse q)).topA y = revX q y := by
  show q4Solve (quadReverse q) (y 3) ((BollSystem.single (quadReverse q)).x₁₃ y)
    ((BollSystem.single (quadReverse q)).x₂₃ y) = _
  rw [single_quadReverse_x₁₃, single_quadReverse_x₂₃, q4Solve_quadReverse]
  rfl

private theorem hMA_single {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
  rw [BollSystem.face_single]
  exact hq i

/-- **The forward system at the recovered datum.** For multi-affine `q` with both cleared
crosses of `single q` zero and `RevGood q y`, the forward system started at `revDatum q y`
reads `x₁₂ = y₃`, `x₁₃ = y₂`, `x₂₃ = y₁`, `top_B̄ = y₀`, and `Ā(x₃, y₂, y₁, y₀) = 0`.
Project-local. -/
theorem single_revDatum {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hAB : (BollSystem.single q).clrCrossAB = 0) (hBC : (BollSystem.single q).clrCrossBC = 0)
    {y : Fin 4 → K} (h : RevGood q y) :
    (BollSystem.single q).x₁₂ (revDatum q y) = y 3 ∧
      (BollSystem.single q).x₁₃ (revDatum q y) = y 2 ∧
      (BollSystem.single q).x₂₃ (revDatum q y) = y 1 ∧
      (BollSystem.single q).topB (revDatum q y) = y 0 ∧
      eval ![revX₃ q y, y 2, y 1, y 0] q = 0 := by
  obtain ⟨⟨-, r2, r3, r4, -, -⟩, g1, g2, g3, g4, g5, g6⟩ := h
  have s2 : slotSlope q 0 ![0, y 3, y 2, y 0] ≠ 0 := by
    rw [← q4Slope_quadReverse]; exact r2
  have s3 : slotSlope q 0 ![0, y 3, y 1, y 0] ≠ 0 := by
    rw [← q4Slope_quadReverse]; exact r3
  have s4 : slotSlope q 0 ![0, revX₁ q y, revX₂ q y, y 3] ≠ 0 := by
    rw [single_quadReverse_x₁₃, single_quadReverse_x₂₃] at r4
    rw [← q4Slope_quadReverse]; exact r4
  have e1 : eval ![revX q y, revX₁ q y, revX₂ q y, y 3] q = 0 := eval_slotSolve_zero hq s4
  have hx12 : (BollSystem.single q).x₁₂ (revDatum q y) = y 3 :=
    ((eval_q4_eq_zero_iff hq g2 _).1 e1).symm
  have e2 : eval ![revX q y, revX₁ q y, revX₃ q y, y 2] q = 0 := eval_slotSolve_two hq g1
  have hx13 : (BollSystem.single q).x₁₃ (revDatum q y) = y 2 :=
    ((eval_q4_eq_zero_iff hq g3 _).1 e2).symm
  have e3 : eval ![revX₁ q y, y 3, y 2, y 0] q = 0 := eval_slotSolve_zero hq s2
  have hT : (BollSystem.single q).topB (revDatum q y) = y 0 := by
    show q4Solve q (revX₁ q y) ((BollSystem.single q).x₁₂ (revDatum q y))
      ((BollSystem.single q).x₁₃ (revDatum q y)) = y 0
    rw [hx12, hx13]
    exact ((eval_q4_eq_zero_iff hq g5 _).1 e3).symm
  have g5' : q4Slope (BollSystem.single q).Bb (revDatum q y 1)
      ((BollSystem.single q).x₁₂ (revDatum q y)) ((BollSystem.single q).x₁₃ (revDatum q y)) ≠
        0 := by
    rw [hx12, hx13]; exact g5
  obtain ⟨f1, f2⟩ := (BollSystem.single q).faces_of_clrCross (hMA_single hq) hAB hBC
    (p := revDatum q y) g2 g4 g3 g5'
  rw [hx13, hT] at f1
  rw [hx12, hT] at f2
  change eval ![revX₃ q y, y 2, (BollSystem.single q).x₂₃ (revDatum q y), y 0] q = 0 at f1
  change eval ![revX₂ q y, y 3, (BollSystem.single q).x₂₃ (revDatum q y), y 0] q = 0 at f2
  have e5 : eval ![revX₂ q y, y 3, y 1, y 0] q = 0 := eval_slotSolve_zero hq s3
  have hx23 : (BollSystem.single q).x₂₃ (revDatum q y) = y 1 :=
    (eq_slotSolve_two hq g6 f2).trans (eq_slotSolve_two hq g6 e5).symm
  refine ⟨hx12, hx13, hx23, hT, ?_⟩
  rw [hx23] at f1
  exact f1

/-- **Pointwise agreement of the reversed tops.** Under the hypotheses of `single_revDatum`, the
three tops of `single (quadReverse q)` at `y` agree (all equal `revX q y`). Project-local. -/
theorem single_quadReverse_agree_of_revGood {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1)
    (hAB : (BollSystem.single q).clrCrossAB = 0) (hBC : (BollSystem.single q).clrCrossBC = 0)
    {y : Fin 4 → K} (h : RevGood q y) :
    (BollSystem.single (quadReverse q)).topA y = (BollSystem.single (quadReverse q)).topB y ∧
      (BollSystem.single (quadReverse q)).topB y = (BollSystem.single (quadReverse q)).topC y := by
  obtain ⟨-, -, hx23, -, hK⟩ := single_revDatum hq hAB hBC h
  obtain ⟨⟨r1, -, -, -, r5, r6⟩, g1, -, -, g4, -, -⟩ := h
  have s1 : slotSlope q 0 ![0, y 2, y 1, y 0] ≠ 0 := by
    rw [← q4Slope_quadReverse]; exact r1
  have hy12 : (BollSystem.single (quadReverse q)).x₁₂ y = revX₃ q y := by
    show q4Solve (quadReverse q) (y 0) (y 1) (y 2) = _
    rw [q4Solve_quadReverse]
    exact (eq_slotSolve_zero hq s1 hK).symm
  have hA := single_quadReverse_topA q y
  have hB : (BollSystem.single (quadReverse q)).topB y = revX q y := by
    rw [hy12, single_quadReverse_x₁₃] at r5
    have s5 : slotSlope q 0 ![0, revX₂ q y, revX₃ q y, y 1] ≠ 0 := by
      rw [← q4Slope_quadReverse]; exact r5
    show q4Solve (quadReverse q) (y 1) ((BollSystem.single (quadReverse q)).x₁₂ y)
      ((BollSystem.single (quadReverse q)).x₁₃ y) = _
    rw [q4Solve_quadReverse, hy12, single_quadReverse_x₁₃]
    refine (eq_slotSolve_zero hq s5 ?_).symm
    have e := (eval_q4_eq_zero_iff hq g4 (q4Solve q (revX q y) (revX₂ q y) (revX₃ q y))).2 rfl
    have hx23' : q4Solve q (revX q y) (revX₂ q y) (revX₃ q y) = y 1 := hx23
    rwa [hx23'] at e
  have hC : (BollSystem.single (quadReverse q)).topC y = revX q y := by
    rw [hy12, single_quadReverse_x₂₃] at r6
    have s6 : slotSlope q 0 ![0, revX₁ q y, revX₃ q y, y 2] ≠ 0 := by
      rw [← q4Slope_quadReverse]; exact r6
    show q4Solve (quadReverse q) (y 2) ((BollSystem.single (quadReverse q)).x₁₂ y)
      ((BollSystem.single (quadReverse q)).x₂₃ y) = _
    rw [q4Solve_quadReverse, hy12, single_quadReverse_x₂₃]
    exact (eq_slotSolve_zero hq s6 (eval_slotSolve_two hq g1)).symm
  exact ⟨hA.trans hB.symm, hB.trans hC.symm⟩

/-! ## The conditional bridge -/

/-- **Conditional reversal bridge.** Over an infinite field, if `q` is multi-affine, `single q` is
consistent, and the reversal-good set meets every nonempty principal open set `{F ≠ 0}`, then
`single (quadReverse q)` is consistent. The density hypothesis is assumed, not derived.
Project-local (Boll Lemma 3.6, even half). -/
theorem single_quadReverse_consistent_of_dense [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hD : ∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ y, eval y F ≠ 0 ∧ RevGood q y) :
    (BollSystem.single (quadReverse q)).Consistent := by
  have hq' : ∀ i, (quadReverse q).degreeOf i ≤ 1 := fun i ↦ by
    rw [degreeOf_quadReverse]; exact hq _
  have hMA' := hMA_single hq'
  obtain ⟨hAB, hBC⟩ := BollSystem.clrCross_eq_zero_of_consistent (hMA_single hq) hc
  rw [BollSystem.consistent_iff_clrCross hMA']
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := hD 1 one_ne_zero
    exact ⟨y, hy.1⟩
  · by_contra hF
    obtain ⟨y, hy, hg⟩ := hD _ hF
    obtain ⟨hSA, hSB, -, eA, eB, -⟩ := BollSystem.tops_eq_of_regular hMA' hg.1
    have e := (single_quadReverse_agree_of_revGood hq hAB hBC hg).1
    rw [eA, eB, div_eq_div_iff hSA hSB] at e
    apply hy
    rw [BollSystem.clrCrossAB, map_sub, map_mul, map_mul]
    linear_combination -e
  · by_contra hF
    obtain ⟨y, hy, hg⟩ := hD _ hF
    obtain ⟨-, hSB, hSC, -, eB, eC⟩ := BollSystem.tops_eq_of_regular hMA' hg.1
    have e := (single_quadReverse_agree_of_revGood hq hAB hBC hg).2
    rw [eB, eC, div_eq_div_iff hSB hSC] at e
    apply hy
    rw [BollSystem.clrCrossBC, map_sub, map_mul, map_mul]
    linear_combination -e

end

end IntegrableSystems.CubeType
