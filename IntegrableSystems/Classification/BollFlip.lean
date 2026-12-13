module

public import IntegrableSystems.Classification.CubeTypeN2CACDiag
public import IntegrableSystems.Classification.CubeTypeN2Flatten
public import IntegrableSystems.Classification.CubeTypeN2Residual
public import IntegrableSystems.BHCC.IrreducibleConverse4

/-!
# S3.N2-Boll: Boll's flipped system, an obstruction, the swap determinant and the density step

Blueprint chapter `Classification_BollFlip`.

* `BollSystem.flipSys`, `BollSystem.flipDatum`: the flipped system (Boll 2010, system (5)) of a
  Boll system `S` with tetrahedron witnesses `K, K̄` (vertex fields `x₁ ↔ x₁₃`, `x₂ ↔ x₂₃`
  exchanged), and the forward datum map `d ↦ (x, x₁₃, x₂₃, x₃)`.
* `BollSystem.flipSys_q4Slope_*`, `BollSystem.flipSys_q4Solve_*`: slopes and solves of the
  flipped faces.
* `BollSystem.mem_vars_of_flipSys_regular`, `BollSystem.not_flipSys_consistent`: a flipped
  regular datum forces `1 ∈ vars B` and `1 ∈ vars C`.
* `bollFlipDegen` and its lemmas: a consistent system with the tetrahedron property whose faces
  and witnesses are `BollQuad`, yet whose flip is not consistent. So Boll's flip theorem
  (Theorem 3.5) read literally with the project's `BollQuad` faces (which may miss a variable)
  is false; the project form adds the active-slot hypotheses `1 ∈ vars B`, `1 ∈ vars C`.
* `q4SwapDet`, `swapDetPoly`, `slotSlope_one_mul_q4Slope`, `slotSolve_one_q4Solve`,
  `q4Solve_injOn`, `exists_q4SwapDet_ne_zero_of_irreducible`, `swapDetPoly_ne_zero`: the swap
  determinant of a multiaffine face and the exchange of slots `1` and `3`.
* `BollSystem.eq_zero_of_eval_flipDatum`, `BollSystem.exists_eval_flipDatum_ne_zero`: the
  forward density step (a polynomial vanishing on the image of a principal open set under
  `flipDatum` is zero).
* `BollSystem.flipSys_regular_flipDatum`, `BollSystem.flip_good_locus`,
  `BollSystem.flipSys_exists_regular`: recovery at a good datum, and nonzero polynomials `H, G`
  cutting out a good locus, so the flipped system has a regular datum; the regularity polynomial
  `R` of `S` enters as a hypothesis. Agreement of the flipped tops on every flipped-regular datum
  (thm:bf_main) needs the cleared polynomials of `BollSystemClear` and is not proved here.

Scope: infrastructure for Boll's flip and a counterexample to its literal reading; not a
classification. N2-CAC, N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial Function

noncomputable section

variable {K : Type*} [Field K]

/-! ## Vector helpers -/

omit [Field K] in
private theorem upd3 (a b c t y : K) : update ![a, b, c, t] 3 y = ![a, b, c, y] := by
  funext j
  fin_cases j <;> rfl

omit [Field K] in
private theorem upd1 (a b c t y : K) : update ![a, t, b, c] 1 y = ![a, y, b, c] := by
  funext j
  fin_cases j <;> rfl

private theorem eval_aeval_vec4 (x : Fin 4 → K) (a b c e : MvPolynomial (Fin 4) K)
    (q : MvPolynomial (Fin 4) K) :
    eval x (aeval ![a, b, c, e] q) = eval ![eval x a, eval x b, eval x c, eval x e] q := by
  have h : eval x (aeval ![a, b, c, e] q) = eval (fun i ↦ eval x (![a, b, c, e] i)) q := by
    rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact aeval_bind₁ _ _ _
  rw [h]
  congr 2
  funext j
  fin_cases j <;> rfl

/-! ## The flipped system -/

namespace BollSystem

variable (S : BollSystem K)

/-- Boll's flipped system (system (5)): faces `K(y,y₁₂,y₁,y₂)`, `B(y,y₂₃,y₃,y₂)`,
`C(y,y₁₃,y₃,y₁)`, `K̄(y₁₃,y₂₃,y₃,y₁₂₃)`, `B̄(y₁₃,y₁₂,y₁,y₁₂₃)`, `C̄(y₂₃,y₁₂,y₂,y₁₂₃)` in the
argument order of `BollSystem`. Project-local. -/
def flipSys (Kp Kb : MvPolynomial (Fin 4) K) : BollSystem K where
  A := rename (![0, 3, 1, 2] : Fin 4 → Fin 4) Kp
  B := rename (![0, 3, 2, 1] : Fin 4 → Fin 4) S.B
  C := rename (![0, 3, 2, 1] : Fin 4 → Fin 4) S.C
  Ab := rename (![1, 2, 0, 3] : Fin 4 → Fin 4) Kb
  Bb := rename (![2, 1, 0, 3] : Fin 4 → Fin 4) S.Bb
  Cb := rename (![2, 1, 0, 3] : Fin 4 → Fin 4) S.Cb

/-- The forward datum map `(x; x₁, x₂, x₃) ↦ (x; x₁₃, x₂₃, x₃)`. Project-local. -/
def flipDatum (d : Fin 4 → K) : Fin 4 → K := ![d 0, S.x₁₃ d, S.x₂₃ d, d 3]

variable {S} {Kp Kb : MvPolynomial (Fin 4) K}

private theorem eval_flipA (a b c t : K) :
    eval ![a, b, c, t] (S.flipSys Kp Kb).A = eval ![a, t, b, c] Kp := by
  simp only [flipSys, eval_rename]
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem eval_flipB (a b c t : K) :
    eval ![a, b, c, t] (S.flipSys Kp Kb).B = eval ![a, t, c, b] S.B := by
  simp only [flipSys, eval_rename]
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem eval_flipC (a b c t : K) :
    eval ![a, b, c, t] (S.flipSys Kp Kb).C = eval ![a, t, c, b] S.C := by
  simp only [flipSys, eval_rename]
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem eval_flipAb (a b c t : K) :
    eval ![a, b, c, t] (S.flipSys Kp Kb).Ab = eval ![b, c, a, t] Kb := by
  simp only [flipSys, eval_rename]
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem eval_flipBb (a b c t : K) :
    eval ![a, b, c, t] (S.flipSys Kp Kb).Bb = eval ![c, b, a, t] S.Bb := by
  simp only [flipSys, eval_rename]
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem eval_flipCb (a b c t : K) :
    eval ![a, b, c, t] (S.flipSys Kp Kb).Cb = eval ![c, b, a, t] S.Cb := by
  simp only [flipSys, eval_rename]
  congr 2
  funext j
  fin_cases j <;> rfl

/-- Slope of the flipped face `A'`: the slot-`1` slope of `K`. Project-local. -/
theorem flipSys_q4Slope_A (a b c : K) :
    q4Slope (S.flipSys Kp Kb).A a b c = slotSlope Kp 1 ![a, 0, b, c] := by
  simp only [q4Slope, slotSlope, eval_flipA, upd1]

/-- Slope of the flipped face `B'`: the slot-`1` slope of `B`. Project-local. -/
theorem flipSys_q4Slope_B (a b c : K) :
    q4Slope (S.flipSys Kp Kb).B a b c = slotSlope S.B 1 ![a, 0, c, b] := by
  simp only [q4Slope, slotSlope, eval_flipB, upd1]

/-- Slope of the flipped face `C'`: the slot-`1` slope of `C`. Project-local. -/
theorem flipSys_q4Slope_C (a b c : K) :
    q4Slope (S.flipSys Kp Kb).C a b c = slotSlope S.C 1 ![a, 0, c, b] := by
  simp only [q4Slope, slotSlope, eval_flipC, upd1]

/-- Slope of the flipped face `Ā'`. Project-local. -/
theorem flipSys_q4Slope_Ab (a b c : K) :
    q4Slope (S.flipSys Kp Kb).Ab a b c = q4Slope Kb b c a := by
  simp only [q4Slope, eval_flipAb]

/-- Slope of the flipped face `B̄'`. Project-local. -/
theorem flipSys_q4Slope_Bb (a b c : K) :
    q4Slope (S.flipSys Kp Kb).Bb a b c = q4Slope S.Bb c b a := by
  simp only [q4Slope, eval_flipBb]

/-- Slope of the flipped face `C̄'`. Project-local. -/
theorem flipSys_q4Slope_Cb (a b c : K) :
    q4Slope (S.flipSys Kp Kb).Cb a b c = q4Slope S.Cb c b a := by
  simp only [q4Slope, eval_flipCb]

/-- Solve of the flipped face `A'`. Project-local. -/
theorem flipSys_q4Solve_A (a b c : K) :
    q4Solve (S.flipSys Kp Kb).A a b c = slotSolve Kp 1 ![a, 0, b, c] := by
  rw [q4Solve, slotSolve, flipSys_q4Slope_A, eval_flipA, upd1]

/-- Solve of the flipped face `B'`. Project-local. -/
theorem flipSys_q4Solve_B (a b c : K) :
    q4Solve (S.flipSys Kp Kb).B a b c = slotSolve S.B 1 ![a, 0, c, b] := by
  rw [q4Solve, slotSolve, flipSys_q4Slope_B, eval_flipB, upd1]

/-- Solve of the flipped face `C'`. Project-local. -/
theorem flipSys_q4Solve_C (a b c : K) :
    q4Solve (S.flipSys Kp Kb).C a b c = slotSolve S.C 1 ![a, 0, c, b] := by
  rw [q4Solve, slotSolve, flipSys_q4Slope_C, eval_flipC, upd1]

/-- Solve of the flipped face `Ā'`. Project-local. -/
theorem flipSys_q4Solve_Ab (a b c : K) :
    q4Solve (S.flipSys Kp Kb).Ab a b c = q4Solve Kb b c a := by
  rw [q4Solve, q4Solve, flipSys_q4Slope_Ab, eval_flipAb]

/-- Solve of the flipped face `B̄'`. Project-local. -/
theorem flipSys_q4Solve_Bb (a b c : K) :
    q4Solve (S.flipSys Kp Kb).Bb a b c = q4Solve S.Bb c b a := by
  rw [q4Solve, q4Solve, flipSys_q4Slope_Bb, eval_flipBb]

/-- Solve of the flipped face `C̄'`. Project-local. -/
theorem flipSys_q4Solve_Cb (a b c : K) :
    q4Solve (S.flipSys Kp Kb).Cb a b c = q4Solve S.Cb c b a := by
  rw [q4Solve, q4Solve, flipSys_q4Slope_Cb, eval_flipCb]

/-! ## The obstruction -/

private theorem slotSlope_eq_zero_of_notMem {q : MvPolynomial (Fin 4) K} {i : Fin 4}
    (h : i ∉ q.vars) (p : Fin 4 → K) : slotSlope q i p = 0 := by
  rw [slotSlope, eval_update_of_notMem_vars h, eval_update_of_notMem_vars h, sub_self]

/-- A regular datum of the flipped system forces the exchanged variable `x₁`/`x₂` (slot `1`)
to occur in `B` and in `C`. No hypothesis on `S`, `K`, `K̄`. -/
theorem mem_vars_of_flipSys_regular {e : Fin 4 → K} (h : (S.flipSys Kp Kb).Regular e) :
    1 ∈ S.B.vars ∧ 1 ∈ S.C.vars := by
  obtain ⟨-, hB, hC, -⟩ := h
  rw [flipSys_q4Slope_B] at hB
  rw [flipSys_q4Slope_C] at hC
  exact ⟨Classical.byContradiction fun h ↦ hB (slotSlope_eq_zero_of_notMem h _),
    Classical.byContradiction fun h ↦ hC (slotSlope_eq_zero_of_notMem h _)⟩

/-- If slot `1` is missing from `B` or `C`, the flipped system has no regular datum, so it is
not consistent. -/
theorem not_flipSys_consistent (h : 1 ∉ S.B.vars ∨ 1 ∉ S.C.vars) :
    ¬(S.flipSys Kp Kb).Consistent := by
  rintro ⟨⟨e, he⟩, -⟩
  have := mem_vars_of_flipSys_regular he
  tauto

end BollSystem

/-! ## A counterexample to the literal flip theorem -/

/-- `ℓ = X₃ - X₂`. Project-local. -/
def bollFlipL : MvPolynomial (Fin 4) K := X 3 - X 2

/-- `m = X₃ - X₁ - X₂`. Project-local. -/
def bollFlipM : MvPolynomial (Fin 4) K := X 3 - X 1 - X 2

/-- The system `(ℓ, m, ℓ, ℓ, m, ℓ)`: consistent with the tetrahedron property, but its face
`C = ℓ` misses `X₁`. Project-local counterexample. -/
def bollFlipDegen : BollSystem K :=
  ⟨bollFlipL, bollFlipM, bollFlipL, bollFlipL, bollFlipM, bollFlipL⟩

private theorem q4Slope_L (a b c : K) :
    q4Slope (bollFlipL : MvPolynomial (Fin 4) K) a b c = 1 := by
  simp [q4Slope, bollFlipL]

private theorem q4Solve_L (a b c : K) :
    q4Solve (bollFlipL : MvPolynomial (Fin 4) K) a b c = c := by
  rw [q4Solve, q4Slope_L]
  simp [bollFlipL]

private theorem q4Slope_M (a b c : K) :
    q4Slope (bollFlipM : MvPolynomial (Fin 4) K) a b c = 1 := by
  simp [q4Slope, bollFlipM]

private theorem q4Solve_M (a b c : K) :
    q4Solve (bollFlipM : MvPolynomial (Fin 4) K) a b c = b + c := by
  rw [q4Solve, q4Slope_M]
  simp [bollFlipM]
  ring

/-- Every datum of `bollFlipDegen` is regular (all six slopes are `1`). -/
theorem bollFlipDegen_regular (d : Fin 4 → K) : (bollFlipDegen : BollSystem K).Regular d := by
  simp [BollSystem.Regular, bollFlipDegen, q4Slope_L, q4Slope_M]

/-- `bollFlipDegen` is consistent: every top is `x₂ + x₃`. -/
theorem bollFlipDegen_consistent : (bollFlipDegen : BollSystem K).Consistent := by
  refine ⟨⟨0, bollFlipDegen_regular 0⟩, fun d _ ↦ ?_⟩
  simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.x₁₂, BollSystem.x₁₃,
    BollSystem.x₂₃, bollFlipDegen, q4Solve_L, q4Solve_M]
  exact ⟨trivial, trivial⟩

/-- The tetrahedron relations of `bollFlipDegen` with `K = K̄ = m`, at every datum. -/
theorem bollFlipDegen_tetra (d : Fin 4 → K) :
    eval ![d 0, (bollFlipDegen : BollSystem K).x₁₂ d, bollFlipDegen.x₁₃ d, bollFlipDegen.x₂₃ d]
        bollFlipM = 0 ∧
      eval ![d 1, d 2, d 3, (bollFlipDegen : BollSystem K).topA d] bollFlipM = 0 := by
  simp only [BollSystem.topA, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃, bollFlipDegen,
    q4Solve_L, q4Solve_M]
  simp [bollFlipM]

private theorem one_notMem_vars_L :
    (1 : Fin 4) ∉ (bollFlipL : MvPolynomial (Fin 4) K).vars := by
  intro h
  unfold bollFlipL at h
  have := vars_sub_subset (p := (X 3 : MvPolynomial (Fin 4) K)) (q := X 2) h
  simp [vars_X] at this

/-- The flip of `bollFlipDegen` with witnesses `m, m` is not consistent (its face `C = ℓ` misses
`X₁`). So the literal flip theorem with `BollQuad` faces is false. -/
theorem bollFlipDegen_not_flip :
    ¬((bollFlipDegen : BollSystem K).flipSys bollFlipM bollFlipM).Consistent :=
  BollSystem.not_flipSys_consistent (Or.inr one_notMem_vars_L)

/-! ## The swap determinant -/

/-- `q(a,1,c,0) q(a,0,c,1) - q(a,0,c,0) q(a,1,c,1)`. Project-local. -/
def q4SwapDet (q : MvPolynomial (Fin 4) K) (a c : K) : K :=
  eval ![a, 1, c, 0] q * eval ![a, 0, c, 1] q - eval ![a, 0, c, 0] q * eval ![a, 1, c, 1] q

/-- The swap determinant as a polynomial in the datum variables `X₀`, `X₃`. Project-local. -/
def swapDetPoly (q : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  aeval ![X 0, 1, X 3, 0] q * aeval ![X 0, 0, X 3, 1] q -
    aeval ![X 0, 0, X 3, 0] q * aeval ![X 0, 1, X 3, 1] q

/-- Evaluation of the swap determinant polynomial. Project-local. -/
theorem eval_swapDetPoly (q : MvPolynomial (Fin 4) K) (d : Fin 4 → K) :
    eval d (swapDetPoly q) = q4SwapDet q (d 0) (d 3) := by
  rw [swapDetPoly, map_sub, map_mul, map_mul, eval_aeval_vec4, eval_aeval_vec4,
    eval_aeval_vec4, eval_aeval_vec4]
  simp [q4SwapDet]

private theorem exists_bilin {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (a c : K) : ∃ p r s t : K, ∀ u v, eval ![a, u, c, v] q =
      (1 - u) * (1 - v) * p + u * (1 - v) * r + (1 - u) * v * s + u * v * t := by
  refine ⟨eval ![a, 0, c, 0] q, eval ![a, 1, c, 0] q, eval ![a, 0, c, 1] q,
    eval ![a, 1, c, 1] q, fun u v ↦ ?_⟩
  have h3 : ∀ u v, eval ![a, u, c, v] q =
      (eval ![a, u, c, 1] q - eval ![a, u, c, 0] q) * v + eval ![a, u, c, 0] q := by
    intro u v
    have := eval_update_affine hq 3 ![a, u, c, 0] v
    simpa only [slotSlope, upd3] using this
  have h1 : ∀ u w, eval ![a, u, c, w] q =
      (eval ![a, 1, c, w] q - eval ![a, 0, c, w] q) * u + eval ![a, 0, c, w] q := by
    intro u w
    have := eval_update_affine hq 1 ![a, 0, c, w] u
    simpa only [slotSlope, upd1] using this
  rw [h3 u v, h1 u 1, h1 u 0]
  ring

/-- The four affine pieces of a multiaffine `q(a, u, c, v)` in the two slots `1`, `3`. -/
private theorem exists_swap_forms {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (a c : K) : ∃ p r s t : K,
      (∀ u, q4Slope q a u c = (1 - u) * (s - p) + u * (t - r)) ∧
      (∀ u, eval ![a, u, c, 0] q = (1 - u) * p + u * r) ∧
      (∀ v, slotSlope q 1 ![a, 0, c, v] = (1 - v) * (r - p) + v * (t - s)) ∧
      (∀ v, eval ![a, 0, c, v] q = (1 - v) * p + v * s) ∧
      q4SwapDet q a c = r * s - p * t := by
  obtain ⟨p, r, s, t, h⟩ := exists_bilin hq a c
  refine ⟨p, r, s, t, fun u ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · simp only [q4Slope, h]; ring
  · rw [h]; ring
  · simp only [slotSlope, upd1, h]; ring
  · rw [h]; ring
  · simp only [q4SwapDet, h]; ring

/-- **Swap identity (a)**: for multiaffine `q` with `s = q4Slope q a u c ≠ 0` and
`v = q4Solve q a u c`, the slot-`1` slope at `(a, ·, c, v)` times `s` is the swap
determinant. Project-local. -/
theorem slotSlope_one_mul_q4Slope {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {a u c : K} (hs : q4Slope q a u c ≠ 0) :
    slotSlope q 1 ![a, 0, c, q4Solve q a u c] * q4Slope q a u c = q4SwapDet q a c := by
  obtain ⟨p, r, s, t, e1, e2, eS, -, eΔ⟩ := exists_swap_forms hq a c
  rw [eS, eΔ, q4Solve, e2, e1]
  rw [e1] at hs
  field_simp
  ring

/-- **Swap identity (b)**: with nonzero swap determinant, the slot-`1` solve at
`(a, ·, c, q4Solve q a u c)` recovers `u`. Project-local. -/
theorem slotSolve_one_q4Solve {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {a u c : K} (hs : q4Slope q a u c ≠ 0) (hΔ : q4SwapDet q a c ≠ 0) :
    slotSolve q 1 ![a, 0, c, q4Solve q a u c] = u := by
  have hm := slotSlope_one_mul_q4Slope hq hs
  have hss : slotSlope q 1 ![a, 0, c, q4Solve q a u c] ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    exact hΔ hm.symm
  rw [slotSolve, div_eq_iff hss, upd1]
  obtain ⟨p, r, s, t, e1, e2, eS, e0, -⟩ := exists_swap_forms hq a c
  rw [eS, e0, q4Solve, e2, e1]
  rw [e1] at hs
  field_simp
  ring

/-- **Swap identity (c)**: with nonzero swap determinant, `u ↦ q4Solve q a u c` is injective on
the nonzero-slope locus. Project-local. -/
theorem q4Solve_injOn {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) {a c : K}
    (hΔ : q4SwapDet q a c ≠ 0) :
    Set.InjOn (fun u ↦ q4Solve q a u c) {u | q4Slope q a u c ≠ 0} := by
  intro u hu w hw huw
  obtain ⟨p, r, s, t, e1, e2, -, -, eΔ⟩ := exists_swap_forms hq a c
  change q4Slope q a u c ≠ 0 at hu
  change q4Slope q a w c ≠ 0 at hw
  simp only [q4Solve, e1, e2] at hu hw huw
  rw [div_eq_div_iff hu hw] at huw
  have hΔ' : r * s - p * t ≠ 0 := eΔ ▸ hΔ
  have key : (u - w) * (r * s - p * t) = 0 := by
    linear_combination -huw
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hΔ')

/-! ## Irreducibility forces a nonzero swap determinant -/

private theorem notMem_vars_aeval_update4 {k u : Fin 4} {c G : MvPolynomial (Fin 4) K}
    (hG : k ∉ G.vars ∨ k = u) (hc : k ∉ c.vars) :
    k ∉ (aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · rcases hG with hG | rfl
    · exact hG (Finset.mem_of_mem_erase h')
    · exact Finset.notMem_erase _ _ h'
  · exact hc h'

private theorem degreeOf_eq_zero_of_notMem4 {k : Fin 4} {G : MvPolynomial (Fin 4) K}
    (h : k ∉ G.vars) : G.degreeOf k = 0 := by
  by_contra h'; exact h (mem_vars_iff_degreeOf_ne_zero.mpr h')

/-- **Irreducibility forces a nonzero swap determinant**: over an infinite field, a multiaffine
irreducible `q` with slots `1` and `3` among its variables has `q4SwapDet q a c ≠ 0` for some
`a, c`. Project-local (split determinant of `BHCC.splitDet_ne_zero_of_irreducible`, `t = 3`,
`u = 1`). -/
theorem exists_q4SwapDet_ne_zero_of_irreducible [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (h1 : 1 ∈ q.vars) (h3 : 3 ∈ q.vars) :
    ∃ a c : K, q4SwapDet q a c ≠ 0 := by
  classical
  set t : Fin 4 := 3
  set u : Fin 4 := 1
  have hu : u ≠ t := by decide
  set sub : Fin 4 → MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K →
      MvPolynomial (Fin 4) K := fun w c G ↦ aeval (update X w c) G with hsub
  set H₀ := sub t 0 q
  set H₁ := sub t 1 q - H₀
  set B₀ := sub u 0 H₀
  set B₁ := sub u 1 H₀ - B₀
  set A₀ := sub u 0 H₁
  set A₁ := sub u 1 H₁ - A₀
  have hAt := affIn_of_degreeOf_le_one (hq t)
  have hAu := affIn_of_degreeOf_le_one (hq u)
  have hPsplit : q = H₀ + X t * H₁ := hAt.eq_coef
  have hH₀u : AffIn u H₀ := hAu.aeval_update hu (by simp)
  have hH₁u : AffIn u H₁ :=
    (hAu.aeval_update hu (by simp)).sub (hAu.aeval_update hu (by simp))
  have hH₀ : H₀ = B₀ + X u * B₁ := hH₀u.eq_coef
  have hH₁ : H₁ = A₀ + X u * A₁ := hH₁u.eq_coef
  have hR : q = (A₀ + A₁ * X u) * X t + (B₀ + B₁ * X u) := by
    rw [hPsplit, hH₀, hH₁]; ring
  have ntH₀ : t ∉ H₀.vars := notMem_vars_aeval_update4 (Or.inr rfl) (by simp)
  have nsub {k : Fin 4} {p q : MvPolynomial (Fin 4) K} (hp : k ∉ p.vars)
      (hq : k ∉ q.vars) : k ∉ (p - q).vars := fun h ↦
    (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq
  have ntH₁ : t ∉ H₁.vars := nsub (notMem_vars_aeval_update4 (Or.inr rfl) (by simp)) ntH₀
  have nt (G : MvPolynomial (Fin 4) K) (hG : t ∉ G.vars) (c : K) :
      t ∉ (sub u (C c) G).vars := notMem_vars_aeval_update4 (Or.inl hG) (by simp)
  have nu (G : MvPolynomial (Fin 4) K) (c : K) : u ∉ (sub u (C c) G).vars :=
    notMem_vars_aeval_update4 (Or.inr rfl) (by simp)
  have hC0 : (0 : MvPolynomial (Fin 4) K) = C 0 := by simp
  have hC1 : (1 : MvPolynomial (Fin 4) K) = C 1 := by simp
  have tB₀ : t ∉ B₀.vars := by simp only [B₀]; rw [hC0]; exact nt _ ntH₀ 0
  have tA₀ : t ∉ A₀.vars := by simp only [A₀]; rw [hC0]; exact nt _ ntH₁ 0
  have tB₁ : t ∉ B₁.vars := nsub (by rw [hC1]; exact nt _ ntH₀ 1) tB₀
  have tA₁ : t ∉ A₁.vars := nsub (by rw [hC1]; exact nt _ ntH₁ 1) tA₀
  have uB₀ : u ∉ B₀.vars := by simp only [B₀]; rw [hC0]; exact nu _ 0
  have uA₀ : u ∉ A₀.vars := by simp only [A₀]; rw [hC0]; exact nu _ 0
  have uB₁ : u ∉ B₁.vars := nsub (by rw [hC1]; exact nu _ 1) uB₀
  have uA₁ : u ∉ A₁.vars := nsub (by rw [hC1]; exact nu _ 1) uA₀
  have hdegt : q.degreeOf t = 1 :=
    le_antisymm (hq t) (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp h3))
  have hdet := BHCC.splitDet_ne_zero_of_irreducible hu (degreeOf_eq_zero_of_notMem4 uA₀)
    (degreeOf_eq_zero_of_notMem4 uA₁) (degreeOf_eq_zero_of_notMem4 uB₀)
    (degreeOf_eq_zero_of_notMem4 tA₀) (degreeOf_eq_zero_of_notMem4 tA₁)
    (degreeOf_eq_zero_of_notMem4 tB₀) (degreeOf_eq_zero_of_notMem4 tB₁) hR hirr hdegt h1
  obtain ⟨f, hf⟩ := exists_eval_ne_zero_iff.mpr hdet
  refine ⟨f 0, f 2, fun h0 ↦ hf ?_⟩
  have hev (G : MvPolynomial (Fin 4) K) (htG : t ∉ G.vars) (huG : u ∉ G.vars) (a b : K) :
      eval (update (update f t a) u b) G = eval f G := by
    rw [eval_update_of_notMem_vars huG, eval_update_of_notMem_vars htG]
  have hval (a b : K) : eval ![f 0, b, f 2, a] q =
      (eval f A₀ + eval f A₁ * b) * a + (eval f B₀ + eval f B₁ * b) := by
    have hvec : ![f 0, b, f 2, a] = update (update f t a) u b := by
      funext j
      fin_cases j <;> simp [t, u]
    have hut : (update (update f t a) u b) t = a := by
      rw [update_of_ne (Ne.symm hu), update_self]
    rw [hvec]
    conv_lhs => rw [hR]
    simp only [map_add, map_mul, eval_X, update_self, hut, hev _ tA₀ uA₀, hev _ tA₁ uA₁,
      hev _ tB₀ uB₀, hev _ tB₁ uB₁]
  rw [q4SwapDet, hval, hval, hval, hval] at h0
  rw [map_sub, map_mul, map_mul]
  linear_combination h0

/-- The swap determinant polynomial of an irreducible multiaffine `q` with slots `1`, `3` active
is nonzero (infinite `K`). Project-local. -/
theorem swapDetPoly_ne_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (h1 : 1 ∈ q.vars) (h3 : 3 ∈ q.vars) :
    swapDetPoly q ≠ 0 := by
  obtain ⟨a, c, h⟩ := exists_q4SwapDet_ne_zero_of_irreducible hq hirr h1 h3
  refine exists_eval_ne_zero_iff.mp ⟨![a, 0, 0, c], ?_⟩
  rw [eval_swapDetPoly]
  simpa using h

/-! ## The forward density step -/

namespace BollSystem

variable {S : BollSystem K}

private theorem flipDatum_update_one (d : Fin 4 → K) (t : K) :
    S.flipDatum (update d 1 t) = update (S.flipDatum d) 1 (q4Solve S.C (d 0) t (d 3)) := by
  funext j
  fin_cases j <;> simp [flipDatum, x₁₃, x₂₃]

private theorem flipDatum_update_two (d : Fin 4 → K) (t : K) :
    S.flipDatum (update d 2 t) = update (S.flipDatum d) 2 (q4Solve S.B (d 0) t (d 3)) := by
  funext j
  fin_cases j <;> simp [flipDatum, x₁₃, x₂₃]

private theorem infinite_line [Infinite K] {H : MvPolynomial (Fin 4) K} {d : Fin 4 → K}
    (hd : eval d H ≠ 0) (k : Fin 4) : {t : K | eval (update d k t) H ≠ 0}.Infinite := by
  have := (eval_update_zeros_finite_gen hd k).infinite_compl
  simpa only [Set.compl_ofPred] using this

/-- **Forward density**: over an infinite field, with `B, C` multiaffine and a nonzero `H` on
whose nonvanishing locus the lower `C`, `B` slopes and swap determinants are nonzero, a
polynomial vanishing at `flipDatum d` for every `d` with `H(d) ≠ 0` is zero. Only original
coordinates are varied. Project-local. -/
theorem eq_zero_of_eval_flipDatum [Infinite K] (hB : ∀ i, S.B.degreeOf i ≤ 1)
    (hC : ∀ i, S.C.degreeOf i ≤ 1) {H P : MvPolynomial (Fin 4) K} (hH : H ≠ 0)
    (hgood : ∀ d, eval d H ≠ 0 → q4Slope S.C (d 0) (d 1) (d 3) ≠ 0 ∧
      q4Slope S.B (d 0) (d 2) (d 3) ≠ 0 ∧ q4SwapDet S.C (d 0) (d 3) ≠ 0 ∧
      q4SwapDet S.B (d 0) (d 3) ≠ 0)
    (hP : ∀ d, eval d H ≠ 0 → eval (S.flipDatum d) P = 0) : P = 0 := by
  classical
  have step1 : ∀ d, eval d H ≠ 0 → ∀ y, eval (update (S.flipDatum d) 1 y) P = 0 := by
    intro d hd y
    refine eval_update_eq_zero_of_injOn (infinite_line hd 1)
      (φ := fun t ↦ q4Solve S.C (d 0) t (d 3)) ?_ ?_ y
    · intro t ht w hw htw
      refine q4Solve_injOn hC (hgood d hd).2.2.1 ?_ ?_ htw
      · simpa [update_apply] using (hgood _ ht).1
      · simpa [update_apply] using (hgood _ hw).1
    · intro t ht
      rw [← flipDatum_update_one]
      exact hP _ ht
  have step2 : ∀ d, eval d H ≠ 0 → ∀ y z,
      eval (update (update (S.flipDatum d) 1 y) 2 z) P = 0 := by
    intro d hd y z
    refine eval_update_eq_zero_of_injOn (infinite_line hd 2)
      (φ := fun t ↦ q4Solve S.B (d 0) t (d 3)) ?_ ?_ z
    · intro t ht w hw htw
      refine q4Solve_injOn hB (hgood d hd).2.2.2 ?_ ?_ htw
      · simpa [update_apply] using (hgood _ ht).2.1
      · simpa [update_apply] using (hgood _ hw).2.1
    · intro t ht
      have := step1 _ ht y
      rwa [flipDatum_update_two, update_comm (by decide : (2 : Fin 4) ≠ 1)] at this
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hH fun d hd ↦ ?_
  have := step2 d hd (d 1) (d 2)
  convert this using 3
  funext j
  fin_cases j <;> simp [flipDatum]

/-- **Forward density, existence form**: a nonzero `P` is nonzero at `flipDatum d` for some `d`
with `H(d) ≠ 0`. Project-local. -/
theorem exists_eval_flipDatum_ne_zero [Infinite K] (hB : ∀ i, S.B.degreeOf i ≤ 1)
    (hC : ∀ i, S.C.degreeOf i ≤ 1) {H P : MvPolynomial (Fin 4) K} (hH : H ≠ 0)
    (hgood : ∀ d, eval d H ≠ 0 → q4Slope S.C (d 0) (d 1) (d 3) ≠ 0 ∧
      q4Slope S.B (d 0) (d 2) (d 3) ≠ 0 ∧ q4SwapDet S.C (d 0) (d 3) ≠ 0 ∧
      q4SwapDet S.B (d 0) (d 3) ≠ 0) (hP : P ≠ 0) :
    ∃ d, eval d H ≠ 0 ∧ eval (S.flipDatum d) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (eq_zero_of_eval_flipDatum hB hC hH hgood h)

end BollSystem

/-! ## The counterexample has `BollQuad` faces -/

private theorem irreducible_of_totalDegree_le_one {p : MvPolynomial (Fin 4) K}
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

private theorem bollQuad_of_totalDegree_le_one {p : MvPolynomial (Fin 4) K}
    (hle : p.totalDegree ≤ 1) (x y : Fin 4 → K) (hxy : eval x p ≠ eval y p) : BollQuad p :=
  ⟨irreducible_of_totalDegree_le_one hle x y hxy,
    fun i ↦ (degreeOf_le_totalDegree p i).trans hle⟩

private theorem totalDegree_L : (bollFlipL : MvPolynomial (Fin 4) K).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp [totalDegree_X])

private theorem totalDegree_M : (bollFlipM : MvPolynomial (Fin 4) K).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (by simp [totalDegree_X]))
    (by simp [totalDegree_X]))

/-- `ℓ = X₃ - X₂` is a `BollQuad` (irreducible of total degree one, multiaffine). -/
theorem bollFlipL_bollQuad : BollQuad (bollFlipL : MvPolynomial (Fin 4) K) :=
  bollQuad_of_totalDegree_le_one totalDegree_L 0 ![0, 0, 0, 1] (by simp [bollFlipL])

/-- `m = X₃ - X₁ - X₂` is a `BollQuad`. -/
theorem bollFlipM_bollQuad : BollQuad (bollFlipM : MvPolynomial (Fin 4) K) :=
  bollQuad_of_totalDegree_le_one totalDegree_M 0 ![0, 0, 0, 1] (by simp [bollFlipM])

/-- Every face of `bollFlipDegen` and both witnesses are `BollQuad`: the counterexample to the
literal flip theorem lies inside Boll's class as read with the project's `BollQuad`. -/
theorem bollFlipDegen_bollQuad :
    (∀ j, BollQuad ((bollFlipDegen : BollSystem K).face j)) ∧
      BollQuad (bollFlipM : MvPolynomial (Fin 4) K) := by
  refine ⟨fun j ↦ ?_, bollFlipM_bollQuad⟩
  fin_cases j
  · exact bollFlipL_bollQuad
  · exact bollFlipM_bollQuad
  · exact bollFlipL_bollQuad
  · exact bollFlipL_bollQuad
  · exact bollFlipM_bollQuad
  · exact bollFlipL_bollQuad

/-- `bollFlipDegen` has the tetrahedron property (`BollSystem.Tetrahedron`) with `K = K̄ = m`. -/
theorem bollFlipDegen_tetrahedron : (bollFlipDegen : BollSystem K).Tetrahedron :=
  ⟨bollFlipM, bollFlipM, bollFlipM_bollQuad.1.ne_zero, bollFlipM_bollQuad.1.ne_zero,
    bollFlipM_bollQuad.2, bollFlipM_bollQuad.2, fun d _ ↦ bollFlipDegen_tetra d⟩

/-! ## Recovery at a good datum and a good locus for the flip -/

namespace BollSystem

variable {S : BollSystem K} {Kp Kb : MvPolynomial (Fin 4) K}

@[simp] private theorem flipDatum_zero (d : Fin 4 → K) : S.flipDatum d 0 = d 0 := rfl
@[simp] private theorem flipDatum_one (d : Fin 4 → K) : S.flipDatum d 1 = S.x₁₃ d := rfl
@[simp] private theorem flipDatum_two (d : Fin 4 → K) : S.flipDatum d 2 = S.x₂₃ d := rfl
@[simp] private theorem flipDatum_three (d : Fin 4 → K) : S.flipDatum d 3 = d 3 := rfl

/-- **Recovery at a good datum**: for an `S`-regular `d` with nonzero swap determinants of
`B, C`, nonzero `K̄` slope at `(x₁, x₂, x₃)` and nonzero slot-`1` slope of `K` at
`(x, ·, x₁₃, x₂₃)`, the flipped system recovers `x₁, x₂, x₁₂` from `e = flipDatum d`, `e` is
regular for the flipped system and its three tops agree. Project-local. -/
theorem flipSys_regular_flipDatum (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    (hKp : ∀ i, Kp.degreeOf i ≤ 1) (hKb : ∀ i, Kb.degreeOf i ≤ 1) (hc : S.Consistent)
    (hT : ∀ d, S.Regular d → eval ![d 0, S.x₁₂ d, S.x₁₃ d, S.x₂₃ d] Kp = 0 ∧
      eval ![d 1, d 2, d 3, S.topA d] Kb = 0)
    {d : Fin 4 → K} (hd : S.Regular d) (hΔB : q4SwapDet S.B (d 0) (d 3) ≠ 0)
    (hΔC : q4SwapDet S.C (d 0) (d 3) ≠ 0) (hKbs : q4Slope Kb (d 1) (d 2) (d 3) ≠ 0)
    (hKps : slotSlope Kp 1 ![d 0, 0, S.x₁₃ d, S.x₂₃ d] ≠ 0) :
    (S.flipSys Kp Kb).x₁₃ (S.flipDatum d) = d 1 ∧ (S.flipSys Kp Kb).x₂₃ (S.flipDatum d) = d 2 ∧
      (S.flipSys Kp Kb).x₁₂ (S.flipDatum d) = S.x₁₂ d ∧
      (S.flipSys Kp Kb).Regular (S.flipDatum d) ∧
      (S.flipSys Kp Kb).topA (S.flipDatum d) = (S.flipSys Kp Kb).topB (S.flipDatum d) ∧
      (S.flipSys Kp Kb).topB (S.flipDatum d) = (S.flipSys Kp Kb).topC (S.flipDatum d) := by
  have hB' : ∀ i, S.B.degreeOf i ≤ 1 := hMA 1
  have hC' : ∀ i, S.C.degreeOf i ≤ 1 := hMA 2
  obtain ⟨sA, sB, sC, sAb, sBb, sCb⟩ := hd
  have e13 : (S.flipSys Kp Kb).x₁₃ (S.flipDatum d) = d 1 := by
    rw [x₁₃, flipSys_q4Solve_C, flipDatum_zero, flipDatum_one, flipDatum_three, x₁₃]
    exact slotSolve_one_q4Solve hC' sC hΔC
  have e23 : (S.flipSys Kp Kb).x₂₃ (S.flipDatum d) = d 2 := by
    rw [x₂₃, flipSys_q4Solve_B, flipDatum_zero, flipDatum_two, flipDatum_three, x₂₃]
    exact slotSolve_one_q4Solve hB' sB hΔB
  have e12 : (S.flipSys Kp Kb).x₁₂ (S.flipDatum d) = S.x₁₂ d := by
    rw [x₁₂, flipSys_q4Solve_A, flipDatum_zero, flipDatum_one, flipDatum_two]
    symm
    refine (eval_update_eq_zero_iff hKp hKps _).mp ?_
    rw [upd1]
    exact (hT d ⟨sA, sB, sC, sAb, sBb, sCb⟩).1
  have tB : (S.flipSys Kp Kb).topB (S.flipDatum d) = S.topB d := by
    rw [topB, flipSys_q4Solve_Bb, e12, e13, flipDatum_one, topB]
  have tC : (S.flipSys Kp Kb).topC (S.flipDatum d) = S.topC d := by
    rw [topC, flipSys_q4Solve_Cb, e12, e23, flipDatum_two, topC]
  have tA : (S.flipSys Kp Kb).topA (S.flipDatum d) = q4Solve Kb (d 1) (d 2) (d 3) := by
    rw [topA, flipSys_q4Solve_Ab, e13, e23, flipDatum_three]
  have hcons := hc.2 d ⟨sA, sB, sC, sAb, sBb, sCb⟩
  have hKbv := (hT d ⟨sA, sB, sC, sAb, sBb, sCb⟩).2
  have hKsol : q4Solve Kb (d 1) (d 2) (d 3) = S.topA d :=
    ((eval_q4_eq_zero_iff hKb hKbs _).mp hKbv).symm
  refine ⟨e13, e23, e12, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [flipSys_q4Slope_A, flipDatum_zero, flipDatum_one, flipDatum_two]
    exact hKps
  · rw [flipSys_q4Slope_B, flipDatum_zero, flipDatum_two, flipDatum_three]
    intro h0
    have := slotSlope_one_mul_q4Slope hB' sB
    rw [← x₂₃, h0, zero_mul] at this
    exact hΔB this.symm
  · rw [flipSys_q4Slope_C, flipDatum_zero, flipDatum_one, flipDatum_three]
    intro h0
    have := slotSlope_one_mul_q4Slope hC' sC
    rw [← x₁₃, h0, zero_mul] at this
    exact hΔC this.symm
  · rw [flipSys_q4Slope_Ab, e13, e23, flipDatum_three]
    exact hKbs
  · rw [flipSys_q4Slope_Bb, e12, e13, flipDatum_one]
    exact sBb
  · rw [flipSys_q4Slope_Cb, e12, e23, flipDatum_two]
    exact sCb
  · rw [tA, tB, hKsol]
    exact hcons.1
  · rw [tB, tC]
    exact hcons.2

omit [Field K] in
private theorem upd3' (p : Fin 4 → K) (y : K) : update p 3 y = ![p 0, p 1, p 2, y] := by
  funext j
  fin_cases j <;> simp

omit [Field K] in
private theorem upd1' (p : Fin 4 → K) (y : K) : update p 1 y = ![p 0, y, p 2, p 3] := by
  funext j
  fin_cases j <;> simp

private theorem mem_vars_three_of_q4Slope {q : MvPolynomial (Fin 4) K} {a b c : K}
    (h : q4Slope q a b c ≠ 0) : 3 ∈ q.vars := by
  refine Classical.byContradiction fun h3 ↦ h ?_
  have := slotSlope_eq_zero_of_notMem h3 ![a, b, c, 0]
  rwa [slotSlope, upd3, upd3] at this

/-- A multiaffine polynomial with zero slope in slot `k` everywhere and vanishing on `X_k = 0`
is zero (infinite `K`). -/
private theorem eq_zero_of_slot [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (k : Fin 4) (hs : ∀ p, slotSlope q k p = 0)
    (h0 : ∀ p, eval (update p k 0) q = 0) : q = 0 := by
  apply MvPolynomial.funext
  intro x
  have := eval_update_affine hq k x (x k)
  rw [update_eq_self] at this
  rw [this, hs, h0, map_zero]
  ring

/-- **A good locus for the flip**: over an infinite field, for a consistent multiaffine `S`
with nonzero multiaffine tetrahedron witnesses `K, K̄` (relations `hT` on regular data), `B`
and `C` irreducible with slot `1` active, and a nonzero `R` whose nonvanishing forces
`S`-regularity, there are nonzero `H` and `G` such that `H(d) ≠ 0` gives the four hypotheses
of the density step, and `H(d) ≠ 0`, `G(flipDatum d) ≠ 0` give a flipped-regular datum
`flipDatum d` with three equal tops. Project-local. -/
theorem flip_good_locus [Infinite K] (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    (hKp : ∀ i, Kp.degreeOf i ≤ 1) (hKb : ∀ i, Kb.degreeOf i ≤ 1) (hKp0 : Kp ≠ 0)
    (hKb0 : Kb ≠ 0) (hc : S.Consistent)
    (hT : ∀ d, S.Regular d → eval ![d 0, S.x₁₂ d, S.x₁₃ d, S.x₂₃ d] Kp = 0 ∧
      eval ![d 1, d 2, d 3, S.topA d] Kb = 0)
    (hBirr : Irreducible S.B) (hCirr : Irreducible S.C) (hB1 : 1 ∈ S.B.vars)
    (hC1 : 1 ∈ S.C.vars) {R : MvPolynomial (Fin 4) K} (hR0 : R ≠ 0)
    (hR : ∀ d, eval d R ≠ 0 → S.Regular d) :
    ∃ H G : MvPolynomial (Fin 4) K, H ≠ 0 ∧ G ≠ 0 ∧
      (∀ d, eval d H ≠ 0 → q4Slope S.C (d 0) (d 1) (d 3) ≠ 0 ∧
        q4Slope S.B (d 0) (d 2) (d 3) ≠ 0 ∧ q4SwapDet S.C (d 0) (d 3) ≠ 0 ∧
        q4SwapDet S.B (d 0) (d 3) ≠ 0) ∧
      ∀ d, eval d H ≠ 0 → eval (S.flipDatum d) G ≠ 0 →
        (S.flipSys Kp Kb).Regular (S.flipDatum d) ∧
        (S.flipSys Kp Kb).topA (S.flipDatum d) = (S.flipSys Kp Kb).topB (S.flipDatum d) ∧
        (S.flipSys Kp Kb).topB (S.flipDatum d) = (S.flipSys Kp Kb).topC (S.flipDatum d) := by
  classical
  have hB' : ∀ i, S.B.degreeOf i ≤ 1 := hMA 1
  have hC' : ∀ i, S.C.degreeOf i ≤ 1 := hMA 2
  -- active slot 3
  obtain ⟨d₀, hd₀⟩ := exists_eval_ne_zero_iff.mpr hR0
  obtain ⟨-, sB₀, sC₀, -⟩ := hR d₀ hd₀
  have hB3 := mem_vars_three_of_q4Slope sB₀
  have hC3 := mem_vars_three_of_q4Slope sC₀
  set H₀ := R * swapDetPoly S.B * swapDetPoly S.C with hH₀
  have hH₀0 : H₀ ≠ 0 := mul_ne_zero (mul_ne_zero hR0 (swapDetPoly_ne_zero hB' hBirr hB1 hB3))
    (swapDetPoly_ne_zero hC' hCirr hC1 hC3)
  have hH₀good : ∀ d, eval d H₀ ≠ 0 → S.Regular d ∧ q4SwapDet S.B (d 0) (d 3) ≠ 0 ∧
      q4SwapDet S.C (d 0) (d 3) ≠ 0 := by
    intro d hd
    simp only [hH₀, map_mul, eval_swapDetPoly] at hd
    exact ⟨hR d (left_ne_zero_of_mul (left_ne_zero_of_mul hd)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hd), right_ne_zero_of_mul hd⟩
  have hH₀dens : ∀ d, eval d H₀ ≠ 0 → q4Slope S.C (d 0) (d 1) (d 3) ≠ 0 ∧
      q4Slope S.B (d 0) (d 2) (d 3) ≠ 0 ∧ q4SwapDet S.C (d 0) (d 3) ≠ 0 ∧
      q4SwapDet S.B (d 0) (d 3) ≠ 0 := by
    intro d hd
    obtain ⟨⟨-, sB, sC, -⟩, hΔB, hΔC⟩ := hH₀good d hd
    exact ⟨sC, sB, hΔC, hΔB⟩
  -- the `K̄` slope
  set M := cacP Kb (X 1) (X 2) (X 3) with hM
  have evM : ∀ d, eval d M = q4Slope Kb (d 1) (d 2) (d 3) := fun d ↦ by simp [hM]
  have hM0 : M ≠ 0 := by
    intro hM0
    have hs : ∀ p, slotSlope Kb 3 p = 0 := by
      intro p
      have := evM ![0, p 0, p 1, p 2]
      rw [hM0, map_zero] at this
      rw [slotSlope, upd3', upd3']
      exact this.symm
    set J := cacB Kb (X 1) (X 2) (X 3) with hJ
    have hJ0 : J = 0 := by
      refine eq_zero_of_eval_eq_zero_on_nonzero_locus hR0 fun d hd ↦ ?_
      have hKbv := (hT d (hR d hd)).2
      have := eval_update_affine hKb 3 ![d 1, d 2, d 3, 0] (S.topA d)
      rw [upd3, hKbv, hs, zero_mul, zero_add, upd3] at this
      simp [hJ, q4B, ← this]
    refine hKb0 (eq_zero_of_slot hKb 3 hs fun p ↦ ?_)
    have := congrArg (MvPolynomial.eval ![0, p 0, p 1, p 2]) hJ0
    simpa [hJ, q4B, upd3'] using this
  -- the `K` slope
  set G := cacP (S.flipSys Kp Kb).A (X 0) (X 1) (X 2) with hG
  have evG : ∀ e, eval e G = slotSlope Kp 1 ![e 0, 0, e 1, e 2] := fun e ↦ by
    simp [hG, flipSys_q4Slope_A]
  have hG0 : G ≠ 0 := by
    intro hG0
    have hs : ∀ p, slotSlope Kp 1 p = 0 := by
      intro p
      have := evG ![p 0, p 2, p 3, 0]
      rw [hG0, map_zero] at this
      simp only [slotSlope, upd1'] at this ⊢
      exact this.symm
    set J := cacB (S.flipSys Kp Kb).A (X 0) (X 1) (X 2) with hJ
    have evJ : ∀ e, eval e J = eval ![e 0, 0, e 1, e 2] Kp := fun e ↦ by
      simp [hJ, q4B, eval_flipA]
    have hJ0 : J = 0 := by
      refine eq_zero_of_eval_flipDatum hB' hC' hH₀0 hH₀dens fun d hd ↦ ?_
      have hKpv := (hT d (hH₀good d hd).1).1
      have := eval_update_affine hKp 1 ![d 0, 0, S.x₁₃ d, S.x₂₃ d] (S.x₁₂ d)
      rw [upd1, hKpv, hs, zero_mul, zero_add, upd1] at this
      rw [evJ]
      simpa using this.symm
    refine hKp0 (eq_zero_of_slot hKp 1 hs fun p ↦ ?_)
    have := evJ ![p 0, p 2, p 3, 0]
    rw [hJ0, map_zero] at this
    rw [upd1']
    simpa using this.symm
  have split : ∀ d, eval d (H₀ * M) ≠ 0 → eval d H₀ ≠ 0 ∧ eval d M ≠ 0 := fun d hd ↦ by
    rw [map_mul] at hd
    exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  refine ⟨H₀ * M, G, mul_ne_zero hH₀0 hM0, hG0, fun d hd ↦ hH₀dens d (split d hd).1,
    fun d hd hGd ↦ ?_⟩
  obtain ⟨hreg, hΔB, hΔC⟩ := hH₀good d (split d hd).1
  have hKbs : q4Slope Kb (d 1) (d 2) (d 3) ≠ 0 := by
    rw [← evM]; exact (split d hd).2
  have hKps : slotSlope Kp 1 ![d 0, 0, S.x₁₃ d, S.x₂₃ d] ≠ 0 := by
    rw [evG] at hGd; simpa using hGd
  obtain ⟨-, -, -, h⟩ :=
    flipSys_regular_flipDatum hMA hKp hKb hc hT hreg hΔB hΔC hKbs hKps
  exact h

/-- **The flipped system has a regular datum** under the hypotheses of `flip_good_locus`.
Project-local. -/
theorem flipSys_exists_regular [Infinite K] (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1)
    (hKp : ∀ i, Kp.degreeOf i ≤ 1) (hKb : ∀ i, Kb.degreeOf i ≤ 1) (hKp0 : Kp ≠ 0)
    (hKb0 : Kb ≠ 0) (hc : S.Consistent)
    (hT : ∀ d, S.Regular d → eval ![d 0, S.x₁₂ d, S.x₁₃ d, S.x₂₃ d] Kp = 0 ∧
      eval ![d 1, d 2, d 3, S.topA d] Kb = 0)
    (hBirr : Irreducible S.B) (hCirr : Irreducible S.C) (hB1 : 1 ∈ S.B.vars)
    (hC1 : 1 ∈ S.C.vars) {R : MvPolynomial (Fin 4) K} (hR0 : R ≠ 0)
    (hR : ∀ d, eval d R ≠ 0 → S.Regular d) : ∃ e, (S.flipSys Kp Kb).Regular e := by
  obtain ⟨H, G, hH, hG, hgood, hok⟩ :=
    flip_good_locus hMA hKp hKb hKp0 hKb0 hc hT hBirr hCirr hB1 hC1 hR0 hR
  obtain ⟨d, hd, hGd⟩ := exists_eval_flipDatum_ne_zero (hMA 1) (hMA 2) hH hgood hG
  exact ⟨_, (hok d hd hGd).1⟩

end BollSystem

end

end IntegrableSystems.CubeType
