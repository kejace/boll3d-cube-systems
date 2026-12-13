module

public import IntegrableSystems.Classification.CubeTypeN2CACTetra

/-!
# S3.N2-CAC (i): the four binomial (multiplicative) CAC single equations

Blueprint chapter `Classification_CubeTypeN2CACMonomial`.

The multiplicative rules `x₁₂ = c x^r x₁^s x₂^t` (`s, t = ±1`, `r = -st`), cleared:

* `monoQuadA c = X₀X₃ - c X₁X₂` (rule `d = c bc/a`), `monoQuadB k = k X₀X₁X₂X₃ + 1`
  (rule `d = -1/(k abc)`), `monoQuadC c = X₂X₃ - c X₀X₁` (rule `d = c ab/c`),
  `monoQuadD c = X₁X₃ - c X₀X₂` (rule `d = c ac/b`).
* `monoQuadC_*`, `monoQuadD_*`: regular locus, lower values and tops; consistency and the
  tetrahedron property (witnesses `K = K̄ = monoQuadD c`), over any field.
* `monoQuadA_*`, `monoQuadB_*`: regular locus, lower values and tops; consistency over any
  field, no tetrahedron property over an infinite field.
* `monoQuad*_bollQuad`: each of the four is an irreducible multiaffine quad.

Scope: sufficiency and tetrahedron type of these four explicit families only. No necessity
statement, no pairwise inequivalence; not a CAC, N2, O2 or BHCC classification.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The four binomial quads -/

/-- `X₀X₃ - c X₁X₂`, the rule `d = c bc/a` (`monoQuadA 1 = bilinQuad`). Project-local
multiplicative CAC member. -/
def monoQuadA (c : K) : MvPolynomial (Fin 4) K := X 0 * X 3 - C c * X 1 * X 2

/-- `k X₀X₁X₂X₃ + 1`, the rule `d = -1/(k abc)`. Project-local multiplicative CAC member. -/
def monoQuadB (k : K) : MvPolynomial (Fin 4) K := C k * X 0 * X 1 * X 2 * X 3 + 1

/-- `X₂X₃ - c X₀X₁`, the rule `d = c ab/c`. Project-local multiplicative CAC member. -/
def monoQuadC (c : K) : MvPolynomial (Fin 4) K := X 2 * X 3 - C c * X 0 * X 1

/-- `X₁X₃ - c X₀X₂`, the rule `d = c ac/b`. Project-local multiplicative CAC member. -/
def monoQuadD (c : K) : MvPolynomial (Fin 4) K := X 1 * X 3 - C c * X 0 * X 2

/-! ## Binomial coefficient patterns -/

/-- The squarefree coefficient pattern `a₁ [S = S₁] + a₂ [S = S₂]`. -/
private def binom (S₁ S₂ : Finset (Fin 4)) (a₁ a₂ : K) : Multiaffine.Coefficients (Fin 4) K :=
  fun S ↦ (if S = S₁ then a₁ else 0) + (if S = S₂ then a₂ else 0)

private theorem monoQuadD_eq (c : K) :
    monoQuadD c = Multiaffine.polynomial (binom {1, 3} {0, 2} 1 (-c)) := by
  simp only [Multiaffine.polynomial, binom, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadD, Finset.prod_insert]
  ring

private theorem monoQuadD_degreeOf (c : K) (i : Fin 4) : (monoQuadD c).degreeOf i ≤ 1 := by
  rw [monoQuadD_eq]
  exact Multiaffine.degreeOf_polynomial_le_one _ _

private theorem monoQuadD_ne_zero (c : K) : monoQuadD c ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![0, 1, 0, 1]) h
  simp [monoQuadD] at this

/-! ## `monoQuadC`: the rule `d = c ab/c` -/

private theorem monoQuadC_q4Slope (c a b e : K) : q4Slope (monoQuadC c) a b e = e := by
  simp [q4Slope, monoQuadC]

private theorem monoQuadC_q4Solve (c a b e : K) :
    q4Solve (monoQuadC c) a b e = c * a * b / e := by
  rw [q4Solve, monoQuadC_q4Slope]
  simp [monoQuadC]

/-- The regular data of `single (monoQuadC c)`, `c ≠ 0`, are those with `x x₁ x₂ x₃ ≠ 0`.
Project-local. -/
theorem monoQuadC_regular_iff {c : K} (hc : c ≠ 0) (d : Fin 4 → K) :
    (BollSystem.single (monoQuadC c)).Regular d ↔ d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0 ∧ d 3 ≠ 0 := by
  simp only [BollSystem.Regular, BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃,
    BollSystem.x₂₃, monoQuadC_q4Slope, monoQuadC_q4Solve, ne_eq, div_eq_zero_iff,
    mul_eq_zero, hc, false_or, not_or]
  tauto

/-- The lower values and the three tops of `single (monoQuadC c)` at a regular datum; the tops all
equal `c x₁x₃ / x₂`. Project-local. -/
theorem monoQuadC_tops {c : K} (hc : c ≠ 0) {d : Fin 4 → K}
    (hd : (BollSystem.single (monoQuadC c)).Regular d) :
    (BollSystem.single (monoQuadC c)).x₁₂ d = c * d 0 * d 1 / d 2 ∧
      (BollSystem.single (monoQuadC c)).x₁₃ d = c * d 0 * d 1 / d 3 ∧
      (BollSystem.single (monoQuadC c)).x₂₃ d = c * d 0 * d 2 / d 3 ∧
      (BollSystem.single (monoQuadC c)).topA d = c * d 1 * d 3 / d 2 ∧
      (BollSystem.single (monoQuadC c)).topB d = c * d 1 * d 3 / d 2 ∧
      (BollSystem.single (monoQuadC c)).topC d = c * d 1 * d 3 / d 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := (monoQuadC_regular_iff hc d).1 hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.x₁₂,
      BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single, monoQuadC_q4Solve]
  all_goals field_simp

/-- `single (monoQuadC c)`, `c ≠ 0`, is consistent over any field. Project-local. -/
theorem monoQuadC_consistent {c : K} (hc : c ≠ 0) :
    (BollSystem.single (monoQuadC c)).Consistent := by
  refine ⟨⟨![1, 1, 1, 1], (monoQuadC_regular_iff hc _).2 (by simp)⟩, fun d hd ↦ ?_⟩
  obtain ⟨-, -, -, hA, hB, hC⟩ := monoQuadC_tops hc hd
  exact ⟨hA.trans hB.symm, hB.trans hC.symm⟩

/-- `single (monoQuadC c)`, `c ≠ 0`, has the tetrahedron property over any field, with both
witnesses `X₁X₃ - c X₀X₂`. Project-local. -/
theorem monoQuadC_tetrahedron {c : K} (hc : c ≠ 0) :
    (BollSystem.single (monoQuadC c)).Tetrahedron := by
  refine ⟨X 1 * X 3 - C c * X 0 * X 2, X 1 * X 3 - C c * X 0 * X 2, monoQuadD_ne_zero c,
    monoQuadD_ne_zero c, monoQuadD_degreeOf c, monoQuadD_degreeOf c, fun d hd ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := (monoQuadC_regular_iff hc d).1 hd
  obtain ⟨h12, h13, h23, hA, -, -⟩ := monoQuadC_tops hc hd
  rw [h12, h13, h23, hA]
  constructor <;> simp <;> field_simp <;> ring

/-! ## `monoQuadD`: the rule `d = c ac/b` -/

private theorem monoQuadD_q4Slope (c a b e : K) : q4Slope (monoQuadD c) a b e = b := by
  simp [q4Slope, monoQuadD]

private theorem monoQuadD_q4Solve (c a b e : K) :
    q4Solve (monoQuadD c) a b e = c * a * e / b := by
  rw [q4Solve, monoQuadD_q4Slope]
  simp [monoQuadD]

/-- The regular data of `single (monoQuadD c)`, `c ≠ 0`, are those with `x x₁ x₂ x₃ ≠ 0`.
Project-local. -/
theorem monoQuadD_regular_iff {c : K} (hc : c ≠ 0) (d : Fin 4 → K) :
    (BollSystem.single (monoQuadD c)).Regular d ↔ d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0 ∧ d 3 ≠ 0 := by
  simp only [BollSystem.Regular, BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃,
    BollSystem.x₂₃, monoQuadD_q4Slope, monoQuadD_q4Solve, ne_eq, div_eq_zero_iff,
    mul_eq_zero, hc, false_or, not_or]
  tauto

/-- The lower values and the three tops of `single (monoQuadD c)` at a regular datum; the tops all
equal `c x₁x₃ / x₂`. Project-local. -/
theorem monoQuadD_tops {c : K} (hc : c ≠ 0) {d : Fin 4 → K}
    (hd : (BollSystem.single (monoQuadD c)).Regular d) :
    (BollSystem.single (monoQuadD c)).x₁₂ d = c * d 0 * d 2 / d 1 ∧
      (BollSystem.single (monoQuadD c)).x₁₃ d = c * d 0 * d 3 / d 1 ∧
      (BollSystem.single (monoQuadD c)).x₂₃ d = c * d 0 * d 3 / d 2 ∧
      (BollSystem.single (monoQuadD c)).topA d = c * d 1 * d 3 / d 2 ∧
      (BollSystem.single (monoQuadD c)).topB d = c * d 1 * d 3 / d 2 ∧
      (BollSystem.single (monoQuadD c)).topC d = c * d 1 * d 3 / d 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := (monoQuadD_regular_iff hc d).1 hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.x₁₂,
      BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single, monoQuadD_q4Solve]
  all_goals field_simp

/-- `single (monoQuadD c)`, `c ≠ 0`, is consistent over any field. Project-local. -/
theorem monoQuadD_consistent {c : K} (hc : c ≠ 0) :
    (BollSystem.single (monoQuadD c)).Consistent := by
  refine ⟨⟨![1, 1, 1, 1], (monoQuadD_regular_iff hc _).2 (by simp)⟩, fun d hd ↦ ?_⟩
  obtain ⟨-, -, -, hA, hB, hC⟩ := monoQuadD_tops hc hd
  exact ⟨hA.trans hB.symm, hB.trans hC.symm⟩

/-- `single (monoQuadD c)`, `c ≠ 0`, has the tetrahedron property over any field, with both
witnesses `X₁X₃ - c X₀X₂`. Project-local. -/
theorem monoQuadD_tetrahedron {c : K} (hc : c ≠ 0) :
    (BollSystem.single (monoQuadD c)).Tetrahedron := by
  refine ⟨X 1 * X 3 - C c * X 0 * X 2, X 1 * X 3 - C c * X 0 * X 2, monoQuadD_ne_zero c,
    monoQuadD_ne_zero c, monoQuadD_degreeOf c, monoQuadD_degreeOf c, fun d hd ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := (monoQuadD_regular_iff hc d).1 hd
  obtain ⟨h12, h13, h23, hA, -, -⟩ := monoQuadD_tops hc hd
  rw [h12, h13, h23, hA]
  constructor <;> simp <;> field_simp <;> ring

/-! ## `monoQuadA`: the rule `d = c bc/a` -/

private theorem monoQuadA_q4Slope (c a b e : K) : q4Slope (monoQuadA c) a b e = a := by
  simp [q4Slope, monoQuadA]

private theorem monoQuadA_q4Solve (c a b e : K) :
    q4Solve (monoQuadA c) a b e = c * b * e / a := by
  rw [q4Solve, monoQuadA_q4Slope]
  simp [monoQuadA]

/-- The regular data of `single (monoQuadA c)` are those with `x x₁ x₂ x₃ ≠ 0` (any `c`).
Project-local. -/
theorem monoQuadA_regular_iff (c : K) (d : Fin 4 → K) :
    (BollSystem.single (monoQuadA c)).Regular d ↔ d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0 ∧ d 3 ≠ 0 := by
  simp only [BollSystem.Regular, BollSystem.single, monoQuadA_q4Slope]
  tauto

/-- The lower values and the three tops of `single (monoQuadA c)` at a regular datum; the tops all
equal `c³ x₁x₂x₃ / x²`. Project-local. -/
theorem monoQuadA_tops (c : K) {d : Fin 4 → K}
    (hd : (BollSystem.single (monoQuadA c)).Regular d) :
    (BollSystem.single (monoQuadA c)).x₁₂ d = c * d 1 * d 2 / d 0 ∧
      (BollSystem.single (monoQuadA c)).x₁₃ d = c * d 1 * d 3 / d 0 ∧
      (BollSystem.single (monoQuadA c)).x₂₃ d = c * d 2 * d 3 / d 0 ∧
      (BollSystem.single (monoQuadA c)).topA d = c ^ 3 * d 1 * d 2 * d 3 / d 0 ^ 2 ∧
      (BollSystem.single (monoQuadA c)).topB d = c ^ 3 * d 1 * d 2 * d 3 / d 0 ^ 2 ∧
      (BollSystem.single (monoQuadA c)).topC d = c ^ 3 * d 1 * d 2 * d 3 / d 0 ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := (monoQuadA_regular_iff c d).1 hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.x₁₂,
      BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single, monoQuadA_q4Solve]
  all_goals field_simp

/-- `single (monoQuadA c)` is consistent over any field (for every `c`; the chapter states
`c ≠ 0`). Project-local. -/
theorem monoQuadA_consistent (c : K) : (BollSystem.single (monoQuadA c)).Consistent := by
  refine ⟨⟨![1, 1, 1, 1], (monoQuadA_regular_iff c _).2 (by simp)⟩, fun d hd ↦ ?_⟩
  obtain ⟨-, -, -, hA, hB, hC⟩ := monoQuadA_tops c hd
  exact ⟨hA.trans hB.symm, hB.trans hC.symm⟩

omit [Field K] in
private theorem update_three'' (a b c t y : K) :
    Function.update ![a, b, c, t] 3 y = ![a, b, c, y] := by
  funext j
  fin_cases j <;> rfl

/-- A nonzero multiaffine `Kb` cannot vanish at `(y₀, y₁, y₂, s t)` for two values `s 1 ≠ s a`
whenever `y₀y₁y₂ ≠ 0`: shared engine of the two non-tetrahedron proofs. -/
private theorem kb_eq_zero_of_two_tops [Infinite K] (Kb : MvPolynomial (Fin 4) K)
    (hdeg : ∀ i, Kb.degreeOf i ≤ 1)
    (h : ∀ y : Fin 4 → K, y 0 ≠ 0 → y 1 ≠ 0 → y 2 ≠ 0 → ∃ s₁ s₂ : K, s₁ ≠ s₂ ∧
      MvPolynomial.eval ![y 0, y 1, y 2, s₁] Kb = 0 ∧
        MvPolynomial.eval ![y 0, y 1, y 2, s₂] Kb = 0) : Kb = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X 0 * X 1 * X 2) ?_ fun y hy ↦ ?_
  · intro h0
    have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
    simp at this
  · simp only [map_mul, eval_X, mul_ne_zero_iff] at hy
    obtain ⟨⟨hy0, hy1⟩, hy2⟩ := hy
    obtain ⟨s₁, s₂, hne, e1, e2⟩ := h y hy0 hy1 hy2
    have aff : ∀ s, MvPolynomial.eval ![y 0, y 1, y 2, s] Kb =
        slotSlope Kb 3 ![y 0, y 1, y 2, 0] * s + MvPolynomial.eval ![y 0, y 1, y 2, 0] Kb := by
      intro s
      have := eval_update_affine hdeg 3 ![y 0, y 1, y 2, 0] s
      rwa [update_three'', update_three''] at this
    rw [aff] at e1 e2
    have hm : slotSlope Kb 3 ![y 0, y 1, y 2, 0] = 0 := by
      have : slotSlope Kb 3 ![y 0, y 1, y 2, 0] * (s₁ - s₂) = 0 := by
        linear_combination e1 - e2
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
    have hp : MvPolynomial.eval ![y 0, y 1, y 2, 0] Kb = 0 := by
      linear_combination e1 - s₁ * hm
    have hy' : y = ![y 0, y 1, y 2, y 3] := by
      funext j
      fin_cases j <;> rfl
    rw [hy', aff, hm, hp]
    ring

/-- Over an infinite field there is `a ∉ {0, 1, -1}`, i.e. `a ≠ 0` and `a² ≠ 1`. -/
private theorem exists_sq_ne_one [Infinite K] : ∃ a : K, a ≠ 0 ∧ a ^ 2 - 1 ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨ha0, ha1, ha2⟩ := ha
  refine ⟨a, ha0, fun h' ↦ ?_⟩
  have : (a - 1) * (a + 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 this with h'' | h''
  · exact ha1 (by linear_combination h'')
  · exact ha2 (by linear_combination h'')

/-- Over an infinite field `single (monoQuadA c)`, `c ≠ 0`, has no tetrahedron property: at fixed
`x₁, x₂, x₃` the top `c³ x₁x₂x₃/x²` takes two different values. Project-local. -/
theorem monoQuadA_not_tetrahedron [Infinite K] {c : K} (hc : c ≠ 0) :
    ¬(BollSystem.single (monoQuadA c)).Tetrahedron := by
  rintro ⟨_Kp, Kb, -, hKb, -, hdeg, h⟩
  obtain ⟨a, ha0, ha⟩ := exists_sq_ne_one (K := K)
  refine hKb (kb_eq_zero_of_two_tops Kb hdeg fun y hy0 hy1 hy2 ↦ ?_)
  have hreg : ∀ t : K, t ≠ 0 →
      (BollSystem.single (monoQuadA c)).Regular ![t, y 0, y 1, y 2] := fun t ht ↦
    (monoQuadA_regular_iff c _).2 (by simp [ht, hy0, hy1, hy2])
  refine ⟨c ^ 3 * y 0 * y 1 * y 2 / 1 ^ 2, c ^ 3 * y 0 * y 1 * y 2 / a ^ 2, ?_, ?_, ?_⟩
  · intro heq
    have e : c ^ 3 * y 0 * y 1 * y 2 / 1 ^ 2 - c ^ 3 * y 0 * y 1 * y 2 / a ^ 2 =
        c ^ 3 * y 0 * y 1 * y 2 * (a ^ 2 - 1) / a ^ 2 := by
      field_simp
    rw [sub_eq_zero.2 heq] at e
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc)
      hy0) hy1) hy2) ha) (pow_ne_zero 2 ha0) e.symm
  · have := (h _ (hreg 1 one_ne_zero)).2
    rwa [(monoQuadA_tops c (hreg 1 one_ne_zero)).2.2.2.1] at this
  · have := (h _ (hreg a ha0)).2
    rwa [(monoQuadA_tops c (hreg a ha0)).2.2.2.1] at this

/-! ## `monoQuadB`: the rule `d = -1/(k abc)` -/

private theorem monoQuadB_q4Slope (k a b e : K) : q4Slope (monoQuadB k) a b e = k * a * b * e := by
  simp [q4Slope, monoQuadB]

private theorem monoQuadB_q4Solve (k a b e : K) :
    q4Solve (monoQuadB k) a b e = -1 / (k * a * b * e) := by
  rw [q4Solve, monoQuadB_q4Slope]
  simp [monoQuadB]

/-- The regular data of `single (monoQuadB k)`, `k ≠ 0`, are those with `x x₁ x₂ x₃ ≠ 0`.
Project-local. -/
theorem monoQuadB_regular_iff {k : K} (hk : k ≠ 0) (d : Fin 4 → K) :
    (BollSystem.single (monoQuadB k)).Regular d ↔ d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0 ∧ d 3 ≠ 0 := by
  simp only [BollSystem.Regular, BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃,
    BollSystem.x₂₃, monoQuadB_q4Slope, monoQuadB_q4Solve, ne_eq, div_eq_zero_iff,
    mul_eq_zero, hk, neg_eq_zero, one_ne_zero, false_or, not_or]
  tauto

/-- The lower values and the three tops of `single (monoQuadB k)` at a regular datum; the tops all
equal `-k x² x₁x₂x₃`. Project-local. -/
theorem monoQuadB_tops {k : K} (hk : k ≠ 0) {d : Fin 4 → K}
    (hd : (BollSystem.single (monoQuadB k)).Regular d) :
    (BollSystem.single (monoQuadB k)).x₁₂ d = -1 / (k * d 0 * d 1 * d 2) ∧
      (BollSystem.single (monoQuadB k)).x₁₃ d = -1 / (k * d 0 * d 1 * d 3) ∧
      (BollSystem.single (monoQuadB k)).x₂₃ d = -1 / (k * d 0 * d 2 * d 3) ∧
      (BollSystem.single (monoQuadB k)).topA d = -k * d 0 ^ 2 * d 1 * d 2 * d 3 ∧
      (BollSystem.single (monoQuadB k)).topB d = -k * d 0 ^ 2 * d 1 * d 2 * d 3 ∧
      (BollSystem.single (monoQuadB k)).topC d = -k * d 0 ^ 2 * d 1 * d 2 * d 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := (monoQuadB_regular_iff hk d).1 hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.x₁₂,
      BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single, monoQuadB_q4Solve]
  all_goals field_simp

/-- `single (monoQuadB k)`, `k ≠ 0`, is consistent over any field. Project-local. -/
theorem monoQuadB_consistent {k : K} (hk : k ≠ 0) :
    (BollSystem.single (monoQuadB k)).Consistent := by
  refine ⟨⟨![1, 1, 1, 1], (monoQuadB_regular_iff hk _).2 (by simp)⟩, fun d hd ↦ ?_⟩
  obtain ⟨-, -, -, hA, hB, hC⟩ := monoQuadB_tops hk hd
  exact ⟨hA.trans hB.symm, hB.trans hC.symm⟩

/-- Over an infinite field `single (monoQuadB k)`, `k ≠ 0`, has no tetrahedron property: at fixed
`x₁, x₂, x₃` the top `-k x² x₁x₂x₃` takes two different values. Project-local. -/
theorem monoQuadB_not_tetrahedron [Infinite K] {k : K} (hk : k ≠ 0) :
    ¬(BollSystem.single (monoQuadB k)).Tetrahedron := by
  rintro ⟨_Kp, Kb, -, hKb, -, hdeg, h⟩
  obtain ⟨a, ha0, ha⟩ := exists_sq_ne_one (K := K)
  refine hKb (kb_eq_zero_of_two_tops Kb hdeg fun y hy0 hy1 hy2 ↦ ?_)
  have hreg : ∀ t : K, t ≠ 0 →
      (BollSystem.single (monoQuadB k)).Regular ![t, y 0, y 1, y 2] := fun t ht ↦
    (monoQuadB_regular_iff hk _).2 (by simp [ht, hy0, hy1, hy2])
  refine ⟨-k * 1 ^ 2 * y 0 * y 1 * y 2, -k * a ^ 2 * y 0 * y 1 * y 2, ?_, ?_, ?_⟩
  · intro heq
    have : k * y 0 * y 1 * y 2 * (a ^ 2 - 1) = 0 := by linear_combination heq
    simp [hk, hy0, hy1, hy2, ha] at this
  · have := (h _ (hreg 1 one_ne_zero)).2
    rwa [(monoQuadB_tops hk (hreg 1 one_ne_zero)).2.2.2.1] at this
  · have := (h _ (hreg a ha0)).2
    rwa [(monoQuadB_tops hk (hreg a ha0)).2.2.2.1] at this

/-! ## Project-local Mathlib supplement — irreducibility of binomial quads

A binomial `a₁ m(S₁) + a₂ m(S₂)` with complementary squarefree supports fails the rank-one test
along every proper nonempty split (the helpers repeat the private ones of
`CubeTypeN2CACTetra` with field coefficients instead of integer patterns). -/

private theorem sfe_filter_add {n : ℕ} (A S S' : Finset (Fin n)) :
    (Multiaffine.squarefreeExponent S).filter (· ∈ A) +
        (Multiaffine.squarefreeExponent S').filter (· ∉ A) =
      Multiaffine.squarefreeExponent (S ∩ A ∪ S' \ A) := by
  ext v
  by_cases hA : v ∈ A <;> by_cases hS : v ∈ S <;> by_cases hS' : v ∈ S' <;>
    simp [Multiaffine.squarefreeExponent_apply, hA, hS, hS']

private theorem irreducible_binom (S₁ S₂ : Finset (Fin 4)) {a₁ a₂ : K} (h1 : a₁ ≠ 0)
    (h2 : a₂ ≠ 0) (h12 : S₁ ≠ S₂) (hcov : ∀ i, i ∈ S₁ ∨ i ∈ S₂)
    (htest : ∀ A : Finset (Fin 4), A ≠ ∅ → A ≠ Finset.univ →
      S₁ ∩ A ∪ S₂ \ A ≠ S₁ ∧ S₁ ∩ A ∪ S₂ \ A ≠ S₂) :
    Irreducible (Multiaffine.polynomial (binom S₁ S₂ a₁ a₂)) := by
  have c1 : binom S₁ S₂ a₁ a₂ S₁ = a₁ := by simp [binom, h12]
  have c2 : binom S₁ S₂ a₁ a₂ S₂ = a₂ := by simp [binom, Ne.symm h12]
  have hco := Multiaffine.coeff_polynomial_squarefree (binom S₁ S₂ a₁ a₂)
  have hsupp : ∀ i, ∃ S, i ∈ S ∧
      (Multiaffine.polynomial (binom S₁ S₂ a₁ a₂)).coeff (Multiaffine.squarefreeExponent S) ≠ 0 := by
    intro i
    rcases hcov i with h | h
    · exact ⟨S₁, h, by rw [hco, c1]; exact h1⟩
    · exact ⟨S₂, h, by rw [hco, c2]; exact h2⟩
  have hvars : (Multiaffine.polynomial (binom S₁ S₂ a₁ a₂)).vars = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i ↦ ?_
    obtain ⟨S, hiS, hS⟩ := hsupp i
    rw [MvPolynomial.mem_vars_iff_mem_support]
    refine ⟨Multiaffine.squarefreeExponent S, MvPolynomial.mem_support_iff.2 hS, ?_⟩
    rw [Multiaffine.squarefreeExponent_support]
    exact hiS
  have hf : Multiaffine.polynomial (binom S₁ S₂ a₁ a₂) ≠ 0 := by
    intro h
    obtain ⟨S, -, hS⟩ := hsupp 0
    rw [h] at hS
    simp at hS
  have hfu : ¬IsUnit (Multiaffine.polynomial (binom S₁ S₂ a₁ a₂)) := by
    intro hu
    obtain ⟨S, hiS, hS⟩ := hsupp 0
    have hne : Multiaffine.squarefreeExponent S ≠ 0 := by
      intro h0
      have := Multiaffine.squarefreeExponent_support S
      rw [h0, Finsupp.support_zero] at this
      rw [← this] at hiS
      simp at hiS
    exact hS ((MvPolynomial.isUnit_iff.mp hu).2 _ hne).eq_zero
  rw [BHCC.irreducible_iff_not_splitRankOne hf hfu (Multiaffine.degreeOf_polynomial_le_one _),
    hvars]
  intro A _ hAne hAu hA
  obtain ⟨hT1, hT2⟩ := htest A (Finset.nonempty_iff_ne_empty.mp hAne) hAu
  have h := hA (Multiaffine.squarefreeExponent S₁) (Multiaffine.squarefreeExponent S₂)
  rw [sfe_filter_add, sfe_filter_add, hco, hco, hco, hco, c1, c2] at h
  have h0 : binom S₁ S₂ a₁ a₂ (S₁ ∩ A ∪ S₂ \ A) = 0 := by simp [binom, hT1, hT2]
  rw [h0, zero_mul] at h
  exact mul_ne_zero h1 h2 h

private theorem monoQuadA_eq (c : K) :
    monoQuadA c = Multiaffine.polynomial (binom {0, 3} {1, 2} 1 (-c)) := by
  simp only [Multiaffine.polynomial, binom, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadA, Finset.prod_insert]
  ring

private theorem monoQuadB_eq (k : K) :
    monoQuadB k = Multiaffine.polynomial (binom {0, 1, 2, 3} ∅ k 1) := by
  simp only [Multiaffine.polynomial, binom, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadB, Finset.prod_insert]
  ring

private theorem monoQuadC_eq (c : K) :
    monoQuadC c = Multiaffine.polynomial (binom {2, 3} {0, 1} 1 (-c)) := by
  simp only [Multiaffine.polynomial, binom, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadC, Finset.prod_insert]
  ring

/-- `monoQuadA c = X₀X₃ - c X₁X₂`, `c ≠ 0`, is an irreducible multiaffine quad over every field,
by the rank-one test. Project-local N2-CAC member. -/
theorem monoQuadA_bollQuad {c : K} (hc : c ≠ 0) : BollQuad (monoQuadA c) := by
  rw [monoQuadA_eq]
  exact ⟨irreducible_binom _ _ one_ne_zero (neg_ne_zero.2 hc) (by decide) (by decide)
    (by decide), Multiaffine.degreeOf_polynomial_le_one _⟩

/-- `monoQuadB k = k X₀X₁X₂X₃ + 1`, `k ≠ 0`, is an irreducible multiaffine quad over every field,
by the rank-one test. Project-local N2-CAC member. -/
theorem monoQuadB_bollQuad {k : K} (hk : k ≠ 0) : BollQuad (monoQuadB k) := by
  rw [monoQuadB_eq]
  exact ⟨irreducible_binom _ _ hk one_ne_zero (by decide) (by decide) (by decide),
    Multiaffine.degreeOf_polynomial_le_one _⟩

/-- `monoQuadC c = X₂X₃ - c X₀X₁`, `c ≠ 0`, is an irreducible multiaffine quad over every field,
by the rank-one test. Project-local N2-CAC member. -/
theorem monoQuadC_bollQuad {c : K} (hc : c ≠ 0) : BollQuad (monoQuadC c) := by
  rw [monoQuadC_eq]
  exact ⟨irreducible_binom _ _ one_ne_zero (neg_ne_zero.2 hc) (by decide) (by decide)
    (by decide), Multiaffine.degreeOf_polynomial_le_one _⟩

/-- `monoQuadD c = X₁X₃ - c X₀X₂`, `c ≠ 0`, is an irreducible multiaffine quad over every field,
by the rank-one test. Project-local N2-CAC member. -/
theorem monoQuadD_bollQuad {c : K} (hc : c ≠ 0) : BollQuad (monoQuadD c) := by
  rw [monoQuadD_eq]
  exact ⟨irreducible_binom _ _ one_ne_zero (neg_ne_zero.2 hc) (by decide) (by decide)
    (by decide), Multiaffine.degreeOf_polynomial_le_one _⟩

end

end IntegrableSystems.CubeType
