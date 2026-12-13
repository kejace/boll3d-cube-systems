module

public import IntegrableSystems.Classification.CubeTypeSymmetry
public import IntegrableSystems.Classification.CubeTypeU0DeclBridge
public import IntegrableSystems.BHCC.MultiaffineFactor

/-!
# The confluent Schwarzian BKP rule: definition, lattice translation, irreducibility

`sBKP_c = sBKP + c·Q₃ + c²·Q₂` (assessment `docs/conjectures/o2-mixed-irreducible-assessment.md`
§5.3), with `sBKP` the library Schwarzian BKP polynomial (`bkpTerms`, weight order), `Q₃` the
24 cubic terms `F(P₈ − P₄)` and `Q₂ = ½F²P₄` (lists checked by
`scripts/cas/o2mixed_irred/confluent_sbkp.py`).

* `sBKPc c`: the multiaffine polynomial with squarefree coefficients `coeffC c`; `polyMA_sBKPc`,
  `coeff_sBKPc`.
* `eval_sBKPc_two_mul`: the **lattice translation identity**
  `sBKP_{2a}(f) = sBKP(f_v + a·|v|)`, `|v|` the lattice weight `wtK = (0,1,1,1,2,2,2,3)`;
  `evalP_sBKPc` (with `a = c/2` when `2 ≠ 0`); `sBKPc_eq_aeval` (the polynomial form, infinite `K`).
* `sBKPc_translate`: translation invariance; `rename_gen_two_sBKPc`: `ρ(sBKP_c) = −sBKP_c`.
* `irreducible_sBKPc`, `vars_sBKPc`, `absIrreducible_sBKPc`: irreducible (absolutely) with all eight
  variables over **every** field and for **every** `c`, by the finite rank-one test
  `BHCC.irreducible_iff_not_splitRankOne`.

Scope: properties of one explicit family. Generic agreement is in `CubeTypeConfluentSBKPAgree`,
the declared-class statement in `CubeTypeConfluentSBKPClass`. Not a classification of mixed
rules, not O2-complete, no BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConfluentSBKP

open Finset MvPolynomial Multiaffine Symmetry

noncomputable section

variable {K : Type*} [Field K]

/-- The 24 cubic terms `Q₃ = F(P₈ − P₄)` of the confluent rule. -/
def q3Terms : List (Finset (Fin 8) × ℤ) :=
  [({0, 1, 4}, -1), ({0, 2, 4}, 1), ({1, 3, 4}, -1), ({2, 3, 4}, 1),
    ({0, 1, 5}, 1), ({1, 2, 5}, 1), ({0, 3, 5}, -1), ({2, 3, 5}, -1),
    ({2, 4, 5}, -1), ({3, 4, 5}, 1), ({0, 2, 6}, -1), ({1, 2, 6}, -1),
    ({0, 3, 6}, 1), ({1, 3, 6}, 1), ({1, 4, 6}, 1), ({3, 4, 6}, -1),
    ({1, 5, 6}, -1), ({2, 5, 6}, 1), ({1, 4, 7}, 1), ({2, 4, 7}, -1),
    ({1, 5, 7}, -1), ({3, 5, 7}, 1), ({2, 6, 7}, 1), ({3, 6, 7}, -1)]

/-- The six quadratic terms `Q₂ = ½F²P₄ = (X₁−X₂)X₄ + (X₃−X₁)X₅ + (X₂−X₃)X₆`. -/
def q2Terms : List (Finset (Fin 8) × ℤ) :=
  [({1, 4}, 1), ({2, 4}, -1), ({1, 5}, -1), ({3, 5}, 1), ({2, 6}, 1), ({3, 6}, -1)]

/-- The lattice weight `|v|` of the vertices in weight order. -/
def wtK (K : Type*) [Field K] : Fin 8 → K := ![0, 1, 1, 1, 2, 2, 2, 3]

/-- The squarefree coefficients of the confluent rule. -/
def coeffC (c : K) : Coefficients (Fin 8) K := fun S ↦
  (ofList bkpTerms S : K) + c * (ofList q3Terms S : K) + c ^ 2 * (ofList q2Terms S : K)

/-- **The confluent Schwarzian BKP rule** `sBKP + c·Q₃ + c²·Q₂`. -/
def sBKPc (c : K) : MvPolynomial (Fin 8) K := Multiaffine.polynomial (coeffC c)

theorem polyMA_sBKPc (c : K) : PolyMA (sBKPc c) := degreeOf_polynomial_le_one _

theorem coeff_sBKPc (c : K) (S : Finset (Fin 8)) :
    (sBKPc c).coeff (squarefreeExponent S) = coeffC c S :=
  coeff_polynomial_squarefree _ _

private theorem residual_coeffC (c : K) (f : Fin 8 → K) :
    residual (coeffC c) f = residual (fun S ↦ ((ofList bkpTerms S : ℤ) : K)) f +
      c * residual (fun S ↦ ((ofList q3Terms S : ℤ) : K)) f +
      c ^ 2 * residual (fun S ↦ ((ofList q2Terms S : ℤ) : K)) f := by
  unfold Multiaffine.residual
  simp only [coeffC, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- The explicit evaluation of `sBKPc c`. -/
theorem eval_sBKPc (c : K) (f : Fin 8 → K) :
    eval f (sBKPc c) = schwarzianBKP f +
      c * (-(f 0 * f 1 * f 4) + f 0 * f 2 * f 4 - f 1 * f 3 * f 4 + f 2 * f 3 * f 4 +
        f 0 * f 1 * f 5 + f 1 * f 2 * f 5 - f 0 * f 3 * f 5 - f 2 * f 3 * f 5 -
        f 2 * f 4 * f 5 + f 3 * f 4 * f 5 - f 0 * f 2 * f 6 - f 1 * f 2 * f 6 +
        f 0 * f 3 * f 6 + f 1 * f 3 * f 6 + f 1 * f 4 * f 6 - f 3 * f 4 * f 6 -
        f 1 * f 5 * f 6 + f 2 * f 5 * f 6 + f 1 * f 4 * f 7 - f 2 * f 4 * f 7 -
        f 1 * f 5 * f 7 + f 3 * f 5 * f 7 + f 2 * f 6 * f 7 - f 3 * f 6 * f 7) +
      c ^ 2 * ((f 1 - f 2) * f 4 + (f 3 - f 1) * f 5 + (f 2 - f 3) * f 6) := by
  rw [sBKPc, eval_polynomial, residual_coeffC, residual_ofList, residual_ofList,
    residual_ofList]
  simp [bkpTerms, q3Terms, q2Terms, schwarzianBKP, Finset.prod_insert, Finset.mem_insert]
  ring

/-- **The lattice translation identity**: `sBKP_{2a}(f) = sBKP(f_v + a·|v|)`. -/
theorem eval_sBKPc_two_mul (a : K) (f : Fin 8 → K) :
    eval f (sBKPc (2 * a)) = schwarzianBKP (fun v ↦ f v + a * wtK K v) := by
  rw [eval_sBKPc]
  simp only [schwarzianBKP, wtK]
  simp
  ring

/-- The lattice translation identity with `a = c / 2`. -/
theorem evalP_sBKPc (h2 : (2 : K) ≠ 0) (c : K) :
    evalP (sBKPc c) = fun f ↦ schwarzianBKP (fun v ↦ f v + c / 2 * wtK K v) := by
  funext f
  have hc : c = 2 * (c / 2) := by field_simp
  simp only [evalP]
  conv_lhs => rw [hc]
  exact eval_sBKPc_two_mul _ f

/-- `sBKPc 0` is the library Schwarzian BKP polynomial. -/
theorem eval_sBKPc_zero (f : Fin 8 → K) : eval f (sBKPc (0 : K)) = schwarzianBKP f := by
  rw [eval_sBKPc]; ring

/-- **Translation invariance**: `sBKP_c(f + t) = sBKP_c(f)`. -/
theorem sBKPc_translate (c t : K) (f : Fin 8 → K) :
    eval (fun v ↦ f v + t) (sBKPc c) = eval f (sBKPc c) := by
  rw [eval_sBKPc, eval_sBKPc]
  simp only [schwarzianBKP]
  ring

/-- The polynomial form of the lattice translation identity (infinite `K`):
`sBKP_{2a} = sBKP(X_v + a·|v|)`. -/
theorem sBKPc_eq_aeval [Infinite K] (a : K) :
    sBKPc (2 * a) = aeval (fun v ↦ X v + C (a * wtK K v)) (sBKPc (0 : K)) := by
  refine MvPolynomial.funext fun f ↦ ?_
  rw [eval_sBKPc_two_mul, eval_aeval_eq, eval_sBKPc_zero]
  congr 1
  funext v
  simp

/-- **`ρ = Symmetry.gen 2` negates the rule** (infinite `K`). -/
theorem rename_gen_two_sBKPc [Infinite K] (c : K) :
    rename (Symmetry.gen 2) (sBKPc c) = C (-1) * sBKPc c := by
  refine MvPolynomial.funext fun f ↦ ?_
  rw [eval_rename, map_mul, eval_C, eval_sBKPc, eval_sBKPc]
  simp only [schwarzianBKP, Function.comp_apply]
  simp [Symmetry.gen, Symmetry.genFun]
  ring

/-! ## Irreducibility by the rank-one test -/

private theorem sqf_filter_add (A S S' : Finset (Fin 8)) :
    (squarefreeExponent S).filter (· ∈ A) + (squarefreeExponent S').filter (· ∉ A) =
      squarefreeExponent (S ∩ A ∪ S' \ A) := by
  ext v
  by_cases hA : v ∈ A <;> by_cases hS : v ∈ S <;> by_cases hS' : v ∈ S' <;>
    simp [squarefreeExponent_apply, hA, hS, hS']

/-- A coefficient read off the three integer tables. -/
private theorem coeffC_eq (c : K) {S : Finset (Fin 8)} {b : ℤ} (hb : ofList bkpTerms S = b)
    (h3 : ofList q3Terms S = 0) (h2 : ofList q2Terms S = 0) : coeffC c S = b := by
  simp [coeffC, hb, h3, h2]

/-- One rank-one witness: for `i ∈ A ↔ j ∉ A`, the minor of `X_r X_i` and `X_r X_j` is
`±1 ≠ 0` while one of its swapped monomials is `X_r X_i X_j`, absent. -/
private theorem not_splitRankOne_edge (c : K) {A r : Finset (Fin 8)} {i j : Fin 8}
    (hi : i ∉ r) (hj : j ∉ r) (hij : i ≠ j) (hA : i ∈ A ↔ j ∉ A)
    (hne : coeffC c (insert i r) * coeffC c (insert j r) ≠ 0)
    (h0 : coeffC c (insert i (insert j r)) = 0) : ¬BHCC.SplitRankOne A (sBKPc c) := by
  intro h
  have e := h (squarefreeExponent (insert i r)) (squarefreeExponent (insert j r))
  rw [sqf_filter_add, sqf_filter_add, coeff_sBKPc, coeff_sBKPc, coeff_sBKPc, coeff_sBKPc] at e
  have hset : (insert i r ∩ A ∪ insert j r \ A = insert i (insert j r)) ∨
      (insert j r ∩ A ∪ insert i r \ A = insert i (insert j r)) := by
    by_cases hiA : i ∈ A
    · left
      have hjA := hA.mp hiA
      ext v
      simp only [mem_union, mem_inter, mem_sdiff, mem_insert]
      constructor
      · rintro (⟨h1 | h1, -⟩ | ⟨h1 | h1, -⟩) <;> tauto
      · rintro (rfl | rfl | hv)
        · exact Or.inl ⟨Or.inl rfl, hiA⟩
        · exact Or.inr ⟨Or.inl rfl, hjA⟩
        · by_cases hvA : v ∈ A
          · exact Or.inl ⟨Or.inr hv, hvA⟩
          · exact Or.inr ⟨Or.inr hv, hvA⟩
    · right
      have hjA : j ∈ A := by by_contra hc; exact hiA (hA.mpr hc)
      ext v
      simp only [mem_union, mem_inter, mem_sdiff, mem_insert]
      constructor
      · rintro (⟨h1 | h1, -⟩ | ⟨h1 | h1, -⟩) <;> tauto
      · rintro (rfl | rfl | hv)
        · exact Or.inr ⟨Or.inl rfl, hiA⟩
        · exact Or.inl ⟨Or.inl rfl, hjA⟩
        · by_cases hvA : v ∈ A
          · exact Or.inl ⟨Or.inr hv, hvA⟩
          · exact Or.inr ⟨Or.inr hv, hvA⟩
  rcases hset with hs | hs
  · rw [hs, h0, zero_mul] at e
    exact hne e
  · rw [hs, h0, mul_zero] at e
    exact hne e

/-- The two-component split `{0, 4, 5, 6} | {1, 2, 3, 7}`. -/
private theorem not_splitRankOne_even (c : K) {A : Finset (Fin 8)}
    (hA : A = {0, 4, 5, 6} ∨ A = {1, 2, 3, 7}) : ¬BHCC.SplitRankOne A (sBKPc c) := by
  intro h
  have e := h (squarefreeExponent {0, 1, 3, 4}) (squarefreeExponent {0, 1, 2, 5})
  rw [sqf_filter_add, sqf_filter_add, coeff_sBKPc, coeff_sBKPc, coeff_sBKPc, coeff_sBKPc] at e
  have h1 : coeffC c {0, 1, 3, 4} = ((1 : ℤ) : K) := coeffC_eq c (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2 : coeffC c {0, 1, 2, 5} = ((-1 : ℤ) : K) := coeffC_eq c (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have z1 : coeffC c {0, 1, 2, 4} = ((0 : ℤ) : K) := coeffC_eq c (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have z2 : coeffC c {0, 1, 3, 5} = ((0 : ℤ) : K) := coeffC_eq c (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rcases hA with rfl | rfl
  · rw [show ({0, 1, 3, 4} ∩ {0, 4, 5, 6} ∪ {0, 1, 2, 5} \ {0, 4, 5, 6} : Finset (Fin 8)) =
        {0, 1, 2, 4} by decide, z1, h1, h2] at e
    simp at e
  · rw [show ({0, 1, 3, 4} ∩ {1, 2, 3, 7} ∪ {0, 1, 2, 5} \ {1, 2, 3, 7} : Finset (Fin 8)) =
        {0, 1, 3, 5} by decide, z2, h1, h2] at e
    simp at e

set_option maxRecDepth 20000 in
/-- The splits not separating a spanning-forest edge are the two components. -/
private theorem split_cases : ∀ A : Finset (Fin 8), A ≠ ∅ → A ≠ univ →
    ((0 ∈ A ↔ 4 ∉ A) ∨ (0 ∈ A ↔ 5 ∉ A) ∨ (0 ∈ A ↔ 6 ∉ A) ∨ (1 ∈ A ↔ 2 ∉ A) ∨
      (1 ∈ A ↔ 3 ∉ A) ∨ (1 ∈ A ↔ 7 ∉ A)) ∨ (A = {0, 4, 5, 6} ∨ A = {1, 2, 3, 7}) := by
  decide

/-- **The confluent rule has all eight variables** (every field, every `c`). -/
theorem vars_sBKPc (c : K) : (sBKPc c).vars = univ := by
  refine Finset.eq_univ_of_forall fun i ↦ ?_
  rw [mem_vars_iff_mem_support]
  have key : ∀ S : Finset (Fin 8), i ∈ S → ofList bkpTerms S = 1 ∨ ofList bkpTerms S = -1 →
      ofList q3Terms S = 0 →
      ofList q2Terms S = 0 → i ∈ (sBKPc c).vars := by
    intro S hiS hb h3 h2
    rw [mem_vars_iff_mem_support]
    refine ⟨squarefreeExponent S, ?_, by rw [squarefreeExponent_support]; exact hiS⟩
    rw [mem_support_iff, coeff_sBKPc, coeffC_eq c rfl h3 h2]
    rcases hb with hb | hb <;> rw [hb] <;> simp
  rw [← mem_vars_iff_mem_support]
  fin_cases i
  · exact key {0, 1, 3, 4} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key {0, 1, 3, 4} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key {0, 2, 3, 4} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key {0, 1, 3, 4} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key {0, 1, 3, 4} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key {0, 1, 2, 5} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key {0, 1, 2, 6} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key {0, 1, 4, 7} (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sBKPc_ne_zero (c : K) : sBKPc c ≠ 0 := by
  intro h
  have := vars_sBKPc c
  rw [h, vars_0] at this
  exact absurd (this ▸ mem_univ (0 : Fin 8)) (Finset.notMem_empty _)

/-- **Irreducibility** of the confluent rule over every field, for every `c`. -/
theorem irreducible_sBKPc (c : K) : Irreducible (sBKPc c) := by
  have hfu : ¬IsUnit (sBKPc c) := by
    intro hu
    have h0 := (MvPolynomial.isUnit_iff.mp hu).1
    have e : squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
      ext v; simp [squarefreeExponent_apply]
    rw [← e, coeff_sBKPc, coeffC_eq c (b := 0) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)] at h0
    simp at h0
  rw [BHCC.irreducible_iff_not_splitRankOne (sBKPc_ne_zero c) hfu (polyMA_sBKPc c),
    vars_sBKPc]
  intro A _ hAne hAu
  have hA0 : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hAne
  rcases split_cases A hA0 hAu with h | h
  · have v1 : coeffC c {0, 1, 3, 4} * coeffC c {0, 1, 2, 5} ≠ 0 := by
      rw [coeffC_eq c (b := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel),
        coeffC_eq c (b := -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
      simp
    rcases h with h | h | h | h | h | h
    · refine not_splitRankOne_edge c (r := {1, 2, 5}) (by decide) (by decide) (by decide) h ?_ ?_
      · rw [coeffC_eq c (b := -1) (by decide +kernel) (by decide +kernel) (by decide +kernel),
          coeffC_eq c (b := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
      · rw [coeffC_eq c (b := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
    · refine not_splitRankOne_edge c (r := {1, 3, 4}) (by decide) (by decide) (by decide) h ?_ ?_
      · rw [coeffC_eq c (b := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel),
          coeffC_eq c (b := -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
      · rw [coeffC_eq c (b := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
    · refine not_splitRankOne_edge c (r := {1, 4, 7}) (by decide) (by decide) (by decide) h ?_ ?_
      · rw [coeffC_eq c (b := -1) (by decide +kernel) (by decide +kernel) (by decide +kernel),
          coeffC_eq c (b := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
      · rw [coeffC_eq c (b := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
    · refine not_splitRankOne_edge c (r := {0, 3, 4}) (by decide) (by decide) (by decide) h ?_ ?_
      · rw [coeffC_eq c (b := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel),
          coeffC_eq c (b := -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
      · rw [coeffC_eq c (b := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
    · refine not_splitRankOne_edge c (r := {0, 2, 5}) (by decide) (by decide) (by decide) h ?_ ?_
      · rw [coeffC_eq c (b := -1) (by decide +kernel) (by decide +kernel) (by decide +kernel),
          coeffC_eq c (b := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
      · rw [coeffC_eq c (b := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
    · refine not_splitRankOne_edge c (r := {0, 2, 6}) (by decide) (by decide) (by decide) h ?_ ?_
      · rw [coeffC_eq c (b := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel),
          coeffC_eq c (b := -1) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
      · rw [coeffC_eq c (b := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
        simp
  · exact not_splitRankOne_even c h

/-- **Absolute irreducibility**: irreducible after any field extension. -/
theorem absIrreducible_sBKPc (c : K) : BHCC.AbsIrreducible (sBKPc c) :=
  (BHCC.absIrreducible_iff_irreducible_of_multiaffine (polyMA_sBKPc c)).mpr (irreducible_sBKPc c)

end

end IntegrableSystems.CubeType.ConfluentSBKP
