module

public import IntegrableSystems.Classification.CubeTypeN2CACDiag
public import IntegrableSystems.BHCC.MultiaffineFactor

/-!
# S3.N2-CAC: the tetrahedron property of the affine and bilinear examples

Blueprint chapter `Classification_CubeTypeN2CACTetra`.

Write `S_{αβδ} = BollSystem.single (affQuad α β (-(α * β)) δ)` (consistent by
`affQuad_consistent_iff`) and `k = αβ(α + β)`.

* `affQuad_wave_lower`, `affQuad_wave_topA`: the lower values and the top `topA` of `S_{αβδ}`,
  `topA = -k x + α² x₁ + αβ x₂ + β² x₃ + (α + β + 1)δ`.
* `affQuad_not_tetrahedron`: over an infinite field, `k ≠ 0` rules out the tetrahedron property
  (the top then takes every value as `x` varies, so the odd witness vanishes identically).
* `affQuad_tetrahedron`: over any field, `k = 0` gives explicit affine witnesses.
* `affQuad_tetrahedron_iff`: over an infinite field, `S_{αβδ}` has the tetrahedron property iff
  `αβ(α + β) = 0`, in every characteristic.
* `bilinQuad = X₀X₃ - X₁X₂`, `bilinQuad_regular_iff`, `bilinQuad_tops`,
  `bilinQuad_consistent`, `bilinQuad_not_tetrahedron`: the rule `ad = bc` is a consistent
  single system without the tetrahedron property (infinite field, any characteristic).
* `bilinQuad_bollQuad`: `bilinQuad` is irreducible and multiaffine over every field.

Scope: decides the tetrahedron predicate for these two explicit families only. Not a CAC
classification; N2-CAC (ii), N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Linear polynomials -/

private theorem totalDegree_C_mul_X_le (a : K) (i : Fin 4) :
    (C a * X i : MvPolynomial (Fin 4) K).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by simp [totalDegree_X])

private theorem degreeOf_lin_le (c : Fin 4 → K) (e : K) (i : Fin 4) :
    (C (c 0) * X 0 + C (c 1) * X 1 + C (c 2) * X 2 + C (c 3) * X 3 + C e :
      MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := by
  refine (degreeOf_le_totalDegree _ _).trans ?_
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_C_mul_X_le _ _)))
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_C_mul_X_le _ _)))
  exact (totalDegree_add _ _).trans
    (max_le (totalDegree_C_mul_X_le _ _) (totalDegree_C_mul_X_le _ _))

/-! ## The affine family -/

private theorem affQuad_q4Slope' (α β γ δ a b c : K) : q4Slope (affQuad α β γ δ) a b c = 1 := by
  simp [q4Slope, affQuad]

private theorem affQuad_q4Solve' (α β γ δ a b c : K) :
    q4Solve (affQuad α β γ δ) a b c = γ * a + α * b + β * c + δ := by
  rw [q4Solve, affQuad_q4Slope']
  simp [affQuad]
  ring

private theorem affQuad_regular' (α β γ δ : K) (d : Fin 4 → K) :
    (BollSystem.single (affQuad α β γ δ)).Regular d := by
  simp only [BollSystem.Regular, BollSystem.single, affQuad_q4Slope']
  exact ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero⟩

/-- The lower values of the consistent affine rule `d = -αβ a + αb + βc + δ`. Project-local. -/
theorem affQuad_wave_lower (α β δ : K) (d : Fin 4 → K) :
    (BollSystem.single (affQuad α β (-(α * β)) δ)).x₁₂ d =
        -(α * β) * d 0 + α * d 1 + β * d 2 + δ ∧
      (BollSystem.single (affQuad α β (-(α * β)) δ)).x₁₃ d =
        -(α * β) * d 0 + α * d 1 + β * d 3 + δ ∧
      (BollSystem.single (affQuad α β (-(α * β)) δ)).x₂₃ d =
        -(α * β) * d 0 + α * d 2 + β * d 3 + δ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single,
      affQuad_q4Solve']

/-- The top of the consistent affine rule:
`topA = -αβ(α + β) x + α² x₁ + αβ x₂ + β² x₃ + (α + β + 1)δ`. Project-local. -/
theorem affQuad_wave_topA (α β δ : K) (d : Fin 4 → K) :
    (BollSystem.single (affQuad α β (-(α * β)) δ)).topA d =
      -(α * β * (α + β)) * d 0 + α ^ 2 * d 1 + α * β * d 2 + β ^ 2 * d 3 +
        (α + β + 1) * δ := by
  simp only [BollSystem.topA, BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single,
    affQuad_q4Solve']
  ring

/-- Over an infinite field the consistent affine rule with `αβ(α + β) ≠ 0` has no tetrahedron
property: its top takes every value as `x` varies. Project-local. -/
theorem affQuad_not_tetrahedron [Infinite K] {α β : K} (δ : K) (hk : α * β * (α + β) ≠ 0) :
    ¬(BollSystem.single (affQuad α β (-(α * β)) δ)).Tetrahedron := by
  rintro ⟨_Kp, Kb, -, hKb, -, -, h⟩
  apply hKb
  apply MvPolynomial.funext
  intro y
  set τ := α ^ 2 * y 0 + α * β * y 1 + β ^ 2 * y 2 + (α + β + 1) * δ with hτ
  set d : Fin 4 → K := ![(τ - y 3) / (α * β * (α + β)), y 0, y 1, y 2] with hd
  have key := (h d (affQuad_regular' _ _ _ _ d)).2
  have htop : (BollSystem.single (affQuad α β (-(α * β)) δ)).topA d = y 3 := by
    rw [affQuad_wave_topA]
    simp only [hd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hdiv : α * β * (α + β) * ((τ - y 3) / (α * β * (α + β))) = τ - y 3 :=
      mul_div_cancel₀ _ hk
    linear_combination -hdiv - hτ
  have hv : ![d 1, d 2, d 3, (BollSystem.single (affQuad α β (-(α * β)) δ)).topA d] = y := by
    rw [htop]
    funext i
    fin_cases i <;> rfl
  rw [hv] at key
  rw [key, map_zero]

/-- Over any field the consistent affine rule with `αβ(α + β) = 0` has the tetrahedron property,
with explicit affine witnesses. Project-local. -/
theorem affQuad_tetrahedron {α β : K} (δ : K) (hk : α * β * (α + β) = 0) :
    (BollSystem.single (affQuad α β (-(α * β)) δ)).Tetrahedron := by
  have hKb : (C (-α ^ 2) * X 0 + C (-(α * β)) * X 1 + C (-β ^ 2) * X 2 + C 1 * X 3 +
      C (-((α + β + 1) * δ)) : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![0, 0, 0, (α + β + 1) * δ + 1]) h0
    simp at this
  have hodd : ∀ d : Fin 4 → K, MvPolynomial.eval
      ![d 1, d 2, d 3, (BollSystem.single (affQuad α β (-(α * β)) δ)).topA d]
      (C (-α ^ 2) * X 0 + C (-(α * β)) * X 1 + C (-β ^ 2) * X 2 + C 1 * X 3 +
        C (-((α + β + 1) * δ))) = 0 := by
    intro d
    rw [affQuad_wave_topA]
    simp
    linear_combination (-(d 0)) * hk
  have hdKb := degreeOf_lin_le ![-α ^ 2, -(α * β), -β ^ 2, 1] (-((α + β + 1) * δ))
  rcases mul_eq_zero.1 hk with hab | hab
  · rcases mul_eq_zero.1 hab with ha | hb
    · -- `α = 0`: `x₁₃ = x₂₃`.
      subst ha
      refine ⟨C 0 * X 0 + C 0 * X 1 + C (-1) * X 2 + C 1 * X 3 + C 0, _, ?_, hKb,
        degreeOf_lin_le ![0, 0, -1, 1] 0, hdKb,
        fun d _ ↦ ⟨?_, hodd d⟩⟩
      · intro h0
        have := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) h0
        simp at this
      · obtain ⟨-, h13, h23⟩ := affQuad_wave_lower 0 β δ d
        rw [h13, h23]
        simp
    · -- `β = 0`: `x₁₂ = x₁₃`.
      subst hb
      refine ⟨C 0 * X 0 + C 1 * X 1 + C (-1) * X 2 + C 0 * X 3 + C 0, _, ?_, hKb,
        degreeOf_lin_le ![0, 1, -1, 0] 0, hdKb,
        fun d _ ↦ ⟨?_, hodd d⟩⟩
      · intro h0
        have := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0
        simp at this
      · obtain ⟨h12, h13, -⟩ := affQuad_wave_lower α 0 δ d
        rw [h12, h13]
        simp
  · -- `β = -α`: `x₁₂ - x₁₃ + x₂₃ = α² x + δ`.
    have hb : β = -α := by linear_combination hab
    subst hb
    refine ⟨C (-α ^ 2) * X 0 + C 1 * X 1 + C (-1) * X 2 + C 1 * X 3 + C (-δ), _, ?_, hKb,
      degreeOf_lin_le ![-α ^ 2, 1, -1, 1] (-δ), hdKb, fun d _ ↦ ⟨?_, hodd d⟩⟩
    · intro h0
      have := congrArg (MvPolynomial.eval ![0, 0, 0, δ + 1]) h0
      simp at this
    · obtain ⟨h12, h13, h23⟩ := affQuad_wave_lower α (-α) δ d
      rw [h12, h13, h23]
      simp
      ring

/-- Over an infinite field the consistent affine rule `d = -αβ a + αb + βc + δ` has the
tetrahedron property iff `αβ(α + β) = 0`, in every characteristic. Project-local. -/
theorem affQuad_tetrahedron_iff [Infinite K] (α β δ : K) :
    (BollSystem.single (affQuad α β (-(α * β)) δ)).Tetrahedron ↔ α * β * (α + β) = 0 :=
  ⟨fun h ↦ by_contra fun hk ↦ affQuad_not_tetrahedron δ hk h, affQuad_tetrahedron δ⟩

/-! ## The bilinear rule `ad = bc` -/

/-- The bilinear quad `X₀X₃ - X₁X₂`, the rule `ad = bc`. Project-local example of a consistent
single equation without the tetrahedron property. -/
def bilinQuad : MvPolynomial (Fin 4) K := X 0 * X 3 - X 1 * X 2

private theorem bilinQuad_q4Slope (a b c : K) : q4Slope (bilinQuad (K := K)) a b c = a := by
  simp [q4Slope, bilinQuad]

private theorem bilinQuad_q4Solve (a b c : K) :
    q4Solve (bilinQuad (K := K)) a b c = b * c / a := by
  rw [q4Solve, bilinQuad_q4Slope]
  simp [bilinQuad]

/-- The regular data of `single bilinQuad` are those with `x x₁ x₂ x₃ ≠ 0`. Project-local. -/
theorem bilinQuad_regular_iff (d : Fin 4 → K) :
    (BollSystem.single (bilinQuad (K := K))).Regular d ↔ d 0 * d 1 * d 2 * d 3 ≠ 0 := by
  simp only [BollSystem.Regular, BollSystem.single, bilinQuad_q4Slope, mul_ne_zero_iff]
  tauto

/-- The lower values and the three tops of `single bilinQuad` at a regular datum; the tops all
equal `x₁x₂x₃ / x²`. Project-local. -/
theorem bilinQuad_tops {d : Fin 4 → K} (hd : (BollSystem.single (bilinQuad (K := K))).Regular d) :
    (BollSystem.single (bilinQuad (K := K))).x₁₂ d = d 1 * d 2 / d 0 ∧
      (BollSystem.single (bilinQuad (K := K))).x₁₃ d = d 1 * d 3 / d 0 ∧
      (BollSystem.single (bilinQuad (K := K))).x₂₃ d = d 2 * d 3 / d 0 ∧
      (BollSystem.single (bilinQuad (K := K))).topA d = d 1 * d 2 * d 3 / d 0 ^ 2 ∧
      (BollSystem.single (bilinQuad (K := K))).topB d = d 1 * d 2 * d 3 / d 0 ^ 2 ∧
      (BollSystem.single (bilinQuad (K := K))).topC d = d 1 * d 2 * d 3 / d 0 ^ 2 := by
  have h := (bilinQuad_regular_iff d).1 hd
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.x₁₂,
      BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single, bilinQuad_q4Solve]
  all_goals field_simp

/-- `single bilinQuad` is consistent over any field. Project-local. -/
theorem bilinQuad_consistent : (BollSystem.single (bilinQuad (K := K))).Consistent := by
  refine ⟨⟨![1, 1, 1, 1], (bilinQuad_regular_iff _).2 (by simp)⟩, fun d hd ↦ ?_⟩
  obtain ⟨-, -, -, hA, hB, hC⟩ := bilinQuad_tops hd
  exact ⟨hA.trans hB.symm, hB.trans hC.symm⟩

omit [Field K] in
private theorem update_three' (a b c t y : K) :
    Function.update ![a, b, c, t] 3 y = ![a, b, c, y] := by
  funext j
  fin_cases j <;> rfl

/-- Over an infinite field `single bilinQuad` has no tetrahedron property: at fixed
`x₁, x₂, x₃` the top `x₁x₂x₃/x²` takes two different values, so the multiaffine odd witness
vanishes wherever `x₁x₂x₃ ≠ 0`. Project-local. -/
theorem bilinQuad_not_tetrahedron [Infinite K] :
    ¬(BollSystem.single (bilinQuad (K := K))).Tetrahedron := by
  classical
  rintro ⟨_Kp, Kb, -, hKb, -, hdeg, h⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨ha0, ha1, ha2⟩ := ha
  apply hKb
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X 0 * X 1 * X 2) ?_ fun y hy ↦ ?_
  · intro h0
    have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
    simp at this
  · simp only [map_mul, eval_X, mul_ne_zero_iff] at hy
    obtain ⟨⟨hy0, hy1⟩, hy2⟩ := hy
    have hreg : ∀ t : K, t ≠ 0 →
        (BollSystem.single (bilinQuad (K := K))).Regular ![t, y 0, y 1, y 2] := fun t ht ↦
      (bilinQuad_regular_iff _).2 (by simp [ht, hy0, hy1, hy2])
    have aff : ∀ s, MvPolynomial.eval ![y 0, y 1, y 2, s] Kb =
        slotSlope Kb 3 ![y 0, y 1, y 2, 0] * s + MvPolynomial.eval ![y 0, y 1, y 2, 0] Kb := by
      intro s
      have := eval_update_affine hdeg 3 ![y 0, y 1, y 2, 0] s
      rwa [update_three', update_three'] at this
    have e1 : MvPolynomial.eval ![y 0, y 1, y 2, y 0 * y 1 * y 2 / 1 ^ 2] Kb = 0 := by
      have := (h _ (hreg 1 one_ne_zero)).2
      rwa [(bilinQuad_tops (hreg 1 one_ne_zero)).2.2.2.1] at this
    have e2 : MvPolynomial.eval ![y 0, y 1, y 2, y 0 * y 1 * y 2 / a ^ 2] Kb = 0 := by
      have := (h _ (hreg a ha0)).2
      rwa [(bilinQuad_tops (hreg a ha0)).2.2.2.1] at this
    rw [aff] at e1 e2
    have hne : y 0 * y 1 * y 2 / 1 ^ 2 - y 0 * y 1 * y 2 / a ^ 2 ≠ 0 := by
      have ha' : a ^ 2 - 1 ≠ 0 := by
        intro h'
        have : (a - 1) * (a + 1) = 0 := by linear_combination h'
        rcases mul_eq_zero.1 this with h'' | h''
        · exact ha1 (by linear_combination h'')
        · exact ha2 (by linear_combination h'')
      have : y 0 * y 1 * y 2 / 1 ^ 2 - y 0 * y 1 * y 2 / a ^ 2 =
          y 0 * y 1 * y 2 * (a ^ 2 - 1) / a ^ 2 := by
        field_simp
      rw [this]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hy1) hy2) ha')
        (pow_ne_zero 2 ha0)
    have hm : slotSlope Kb 3 ![y 0, y 1, y 2, 0] = 0 := by
      have : slotSlope Kb 3 ![y 0, y 1, y 2, 0] *
          (y 0 * y 1 * y 2 / 1 ^ 2 - y 0 * y 1 * y 2 / a ^ 2) = 0 := by
        linear_combination e1 - e2
      exact (mul_eq_zero.1 this).resolve_right hne
    have hp : MvPolynomial.eval ![y 0, y 1, y 2, 0] Kb = 0 := by
      linear_combination e1 - (y 0 * y 1 * y 2 / 1 ^ 2) * hm
    have hy' : y = ![y 0, y 1, y 2, y 3] := by
      funext j
      fin_cases j <;> rfl
    rw [hy', aff, hm, hp]
    ring

/-! ## Project-local Mathlib supplement — irreducibility of the bilinear quad

The integer-pattern rank-one test below repeats the private helpers of
`CubeTypeN2CACExamples` (they are not exported there). -/

/-- The multiaffine polynomial with integer squarefree coefficient pattern `z`. -/
private abbrev patPoly' {n : ℕ} (z : Finset (Fin n) → ℤ) : MvPolynomial (Fin n) K :=
  Multiaffine.polynomial fun S ↦ (z S : K)

private theorem patPoly'_coeff {n : ℕ} (z : Finset (Fin n) → ℤ) (S : Finset (Fin n)) :
    (patPoly' (K := K) z).coeff (Multiaffine.squarefreeExponent S) = z S :=
  Multiaffine.coeff_polynomial_squarefree _ S

private theorem squarefreeExponent_filter_add' {n : ℕ} (A S S' : Finset (Fin n)) :
    (Multiaffine.squarefreeExponent S).filter (· ∈ A) +
        (Multiaffine.squarefreeExponent S').filter (· ∉ A) =
      Multiaffine.squarefreeExponent (S ∩ A ∪ S' \ A) := by
  ext v
  by_cases hA : v ∈ A <;> by_cases hS : v ∈ S <;> by_cases hS' : v ∈ S' <;>
    simp [Multiaffine.squarefreeExponent_apply, hA, hS, hS']

private theorem squarefreeExponent_empty' {n : ℕ} :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin n)) = 0 := by
  ext v
  simp [Multiaffine.squarefreeExponent_apply]

private theorem int_cast_ne_zero_of_sq' {x : ℤ} (hx : x = 1 ∨ x = -1) : (x : K) ≠ 0 := by
  rcases hx with rfl | rfl <;> simp

private theorem irreducible_patPoly' {n : ℕ} (z : Finset (Fin n) → ℤ) (hz0 : z ∅ = 0)
    (hcov : ∀ i, ∃ S, i ∈ S ∧ (z S = 1 ∨ z S = -1))
    (htest : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ Finset.univ → ∃ S S' : Finset (Fin n),
      (z S * z S' = 1 ∨ z S * z S' = -1) ∧ z (S ∩ A ∪ S' \ A) * z (S' ∩ A ∪ S \ A) = 0)
    (i₀ : Fin n) : Irreducible (patPoly' (K := K) z) := by
  have hvars : (patPoly' (K := K) z).vars = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i ↦ ?_
    obtain ⟨S, hiS, hS⟩ := hcov i
    rw [MvPolynomial.mem_vars_iff_mem_support]
    refine ⟨Multiaffine.squarefreeExponent S, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, patPoly'_coeff]
      exact int_cast_ne_zero_of_sq' hS
    · rw [Multiaffine.squarefreeExponent_support]
      exact hiS
  have hf : patPoly' (K := K) z ≠ 0 := by
    obtain ⟨S, -, hS⟩ := hcov i₀
    intro h
    have := patPoly'_coeff (K := K) z S
    rw [h] at this
    exact int_cast_ne_zero_of_sq' hS (by simpa using this.symm)
  have hfu : ¬IsUnit (patPoly' (K := K) z) := by
    intro hu
    have h0 := (MvPolynomial.isUnit_iff.mp hu).1
    rw [← squarefreeExponent_empty', patPoly'_coeff, hz0, Int.cast_zero] at h0
    exact not_isUnit_zero h0
  rw [BHCC.irreducible_iff_not_splitRankOne hf hfu (Multiaffine.degreeOf_polynomial_le_one _),
    hvars]
  intro A _ hAne hAu hA
  obtain ⟨S, S', hSS, hT⟩ := htest A (Finset.nonempty_iff_ne_empty.mp hAne) hAu
  have h := hA (Multiaffine.squarefreeExponent S) (Multiaffine.squarefreeExponent S')
  rw [squarefreeExponent_filter_add', squarefreeExponent_filter_add', patPoly'_coeff,
    patPoly'_coeff, patPoly'_coeff, patPoly'_coeff, ← Int.cast_mul, ← Int.cast_mul, hT,
    Int.cast_zero] at h
  exact int_cast_ne_zero_of_sq' hSS h

/-- The squarefree coefficient pattern of `bilinQuad`. -/
private def zBilin (S : Finset (Fin 4)) : ℤ :=
  (if S = {0, 3} then 1 else 0) + (if S = {1, 2} then -1 else 0)

private theorem bilinQuad_eq_patPoly : bilinQuad (K := K) = patPoly' zBilin := by
  simp only [patPoly', Multiaffine.polynomial, zBilin, Int.cast_add, Int.cast_ite, Int.cast_one,
    Int.cast_neg, Int.cast_zero, map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [bilinQuad, Finset.prod_insert]
  ring

/-- `bilinQuad = X₀X₃ - X₁X₂` is irreducible and multiaffine (a `BollQuad`) over every field, by
the rank-one test. Project-local N2-CAC example. -/
theorem bilinQuad_bollQuad : BollQuad (bilinQuad (K := K)) := by
  rw [bilinQuad_eq_patPoly]
  refine ⟨irreducible_patPoly' zBilin (by decide) ?_ ?_ 0,
    Multiaffine.degreeOf_polynomial_le_one _⟩
  · decide
  · decide

end

end IntegrableSystems.CubeType
