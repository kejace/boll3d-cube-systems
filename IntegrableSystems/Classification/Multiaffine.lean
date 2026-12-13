module

public import IntegrableSystems.Cube.Basic
public import IntegrableSystems.Geometry.SingleSite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The full finite-site multiaffine ansatz and its local completion domain

Every finite subset of the sites indexes one squarefree monomial, including the
empty support for the constant coefficient. The resulting residual is affine in
each missing field value. Over a field its slope is exactly the unique-completion
criterion; zero slope gives either all values or none.

This is the ansatz and local-regularity foundation for coefficient searches.
It proves no bounded classification, multidimensional consistency, or impossibility
result. In particular the coefficient count does not identify coefficients under
symmetry, normalization, or changes of field variable.
-/

@[expose] public section

namespace IntegrableSystems.Multiaffine

open scoped BigOperators

noncomputable section

variable {Site K : Type*} [DecidableEq Site]

section Ring

variable [CommRing K]

/-- One coefficient for every squarefree support, including the empty support. -/
abbrev Coefficients (Site K : Type*) := Finset Site → K

/-- A squarefree monomial in the actual site field. -/
def monomial (s : Finset Site) (f : Configuration Site K) : K := ∏ v ∈ s, f v

/-- A monomial omitting the missing site is independent of its inserted value. -/
theorem monomial_fill_of_notMem (s : Finset Site) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) (y : K) (hv : v ∉ s) :
    monomial s (SingleSite.fill a y) = monomial s (SingleSite.fill a 0) := by
  apply Finset.prod_congr rfl
  intro w hw
  have hne : w ≠ v := by rintro rfl; exact hv hw
  simp [SingleSite.fill, hne]

/-- A monomial containing the missing site has exactly one factor of its value. -/
theorem monomial_fill_of_mem (s : Finset Site) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) (y : K) (hv : v ∈ s) :
    monomial s (SingleSite.fill a y) =
      y * monomial (s.erase v) (SingleSite.fill a 0) := by
  rw [monomial, ← Finset.mul_prod_erase s (SingleSite.fill a y) hv, SingleSite.fill_at]
  rw [show (∏ w ∈ s.erase v, SingleSite.fill a y w) =
      monomial (s.erase v) (SingleSite.fill a 0) from
    monomial_fill_of_notMem (s.erase v) v a y (Finset.notMem_erase v s)]

/-- Evaluation at zero and one recovers the affine dependence of each monomial. -/
theorem monomial_fill_affine (s : Finset Site) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) (y : K) :
    monomial s (SingleSite.fill a y) =
      (monomial s (SingleSite.fill a 1) - monomial s (SingleSite.fill a 0)) * y +
        monomial s (SingleSite.fill a 0) := by
  by_cases hv : v ∈ s
  · simp only [monomial_fill_of_mem s v a _ hv]
    ring
  · simp only [monomial_fill_of_notMem s v a _ hv]
    ring

variable [Fintype Site]

/-- The complete squarefree ansatz, with every finite support included once. -/
def residual (c : Coefficients Site K) (f : Configuration Site K) : K :=
  ∑ s : Finset Site, c s * monomial s f

/-- The actual multivariate polynomial with precisely these squarefree coefficients. -/
def polynomial (c : Coefficients Site K) : MvPolynomial Site K :=
  ∑ s : Finset Site, MvPolynomial.C (c s) * ∏ v ∈ s, MvPolynomial.X v

omit [DecidableEq Site] in
/-- Polynomial evaluation is the concrete residual used by the completion theorems. -/
theorem eval_polynomial (c : Coefficients Site K) (f : Configuration Site K) :
    MvPolynomial.eval f (polynomial c) = residual c f := by
  simp [polynomial, residual, monomial]

/-- The coefficients are the parameters of this equation family. -/
def equation : EquationFamily Site (Coefficients Site K) K := fun c f ↦ residual c f = 0

/-- The actual constant term in the missing value. -/
def constantTerm (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) : K :=
  residual c (SingleSite.fill a 0)

/-- The actual affine coefficient, recovered from evaluations at one and zero. -/
def slope (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) : K :=
  residual c (SingleSite.fill a 1) - residual c (SingleSite.fill a 0)

/-- The full ansatz is affine in each actual missing-site value, over every
commutative ring. The coefficients are derived from the residual, not assumed. -/
theorem residual_fill_affine (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) (y : K) :
    residual c (SingleSite.fill a y) = slope c v a * y + constantTerm c v a := by
  have ht (s : Finset Site) : c s * monomial s (SingleSite.fill a y) =
      (c s * monomial s (SingleSite.fill a 1) -
        c s * monomial s (SingleSite.fill a 0)) * y +
          c s * monomial s (SingleSite.fill a 0) := by
    rw [monomial_fill_affine s v a y]
    ring
  simp only [residual, slope, constantTerm, ht, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_sub_distrib]

/-- The slope can also be computed directly by erasing the missing site from
exactly the supports that contain it. -/
theorem slope_eq_erased (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) :
    slope c v a = ∑ s : Finset Site,
      if v ∈ s then c s * monomial (s.erase v) (SingleSite.fill a 0) else 0 := by
  unfold slope residual
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hv : v ∈ s
  · simp only [ite_eq_left hv, monomial_fill_of_mem s v a _ hv]
    ring
  · simp only [ite_eq_right hv, monomial_fill_of_notMem s v a _ hv]
    ring

end Ring

section Field

variable [Fintype Site] [Field K]

/-- The explicit missing-value formula. Its solvability theorem uses precisely
the nonzero-slope domain; totalized division is not a singular-case assertion. -/
def missingValue (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) : K :=
  -constantTerm c v a / slope c v a

/-- On the exact regular domain, the residual equation is equivalent to its
explicit rational missing-value formula. -/
theorem fill_residual_zero_iff (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) (hs : slope c v a ≠ 0) (y : K) :
    residual c (SingleSite.fill a y) = 0 ↔ y = missingValue c v a :=
  SingleSite.residual_zero_iff (residual c) a (slope c v a) (constantTerm c v a)
    (residual_fill_affine c v a) hs y

/-- The nonzero slope is necessary and sufficient for a unique missing value. -/
theorem unique_value_iff (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) :
    (∃! y, residual c (SingleSite.fill a y) = 0) ↔ slope c v a ≠ 0 :=
  SingleSite.residual_unique_iff (residual c) a (slope c v a) (constantTerm c v a)
    (residual_fill_affine c v a)

/-- The same exact criterion holds for the full shared completion problem.
Selecting an admissibility predicate does not alter its completion relation. -/
theorem unique_completion_iff (v : Site)
    (admissible : Coefficients Site K → Configuration (SingleSite.InputSite v) K → Prop)
    (c : Coefficients Site K) (a : Configuration (SingleSite.InputSite v) K) :
    (SingleSite.problem equation v admissible).HasUniqueCompletion c a ↔ slope c v a ≠ 0 :=
  SingleSite.affine_unique_completion_iff residual v admissible c a
    (slope c v a) (constantTerm c v a) (residual_fill_affine c v a)

/-- Every prescribed field in the exact local regular domain has one completion.
This is one-site solvability, not multidimensional cube consistency. -/
theorem regular_consistent (v : Site) :
    (SingleSite.problem (equation (K := K)) v (fun c a ↦ slope c v a ≠ 0)).Consistent := by
  intro c a hs
  exact (unique_completion_iff v _ c a).mpr hs

/-- With zero slope, the constant term is the only remaining condition. -/
theorem singular_fill_iff (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) (hs : slope c v a = 0) (y : K) :
    residual c (SingleSite.fill a y) = 0 ↔ constantTerm c v a = 0 :=
  SingleSite.residual_singular_iff (residual c) a (slope c v a) (constantTerm c v a)
    (residual_fill_affine c v a) hs y

/-- Every value is a completion exactly when both affine coefficients vanish. -/
theorem singular_all_iff (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) (hs : slope c v a = 0) :
    (∀ y, residual c (SingleSite.fill a y) = 0) ↔ constantTerm c v a = 0 := by
  simp only [singular_fill_iff c v a hs]
  simp

/-- No value completes the data exactly when the zero-slope constant is nonzero. -/
theorem singular_none_iff (c : Coefficients Site K) (v : Site)
    (a : Configuration (SingleSite.InputSite v) K) (hs : slope c v a = 0) :
    (¬ ∃ y, residual c (SingleSite.fill a y) = 0) ↔ constantTerm c v a ≠ 0 := by
  simp only [singular_fill_iff c v a hs]
  simp

end Field

/-- Number of scalar coefficient slots before imposing symmetry or normalization. -/
theorem coefficient_count (Site : Type*) [Fintype Site] :
    Fintype.card (Finset Site) = 2 ^ Fintype.card Site := Fintype.card_finset

/-- On an `n`-cube, all squarefree supports give `2^(2^n)` coefficient slots. -/
theorem cube_coefficient_count (n : ℕ) :
    Fintype.card (Finset (Cube.Vertex n)) = 2 ^ (2 ^ n) := by
  simp [Fintype.card_finset, Cube.Vertex]

/-- The unrestricted multiaffine four-cube ansatz has exactly 65,536 coefficients. -/
theorem four_cube_coefficient_count : Fintype.card (Finset (Cube.Vertex 4)) = 65536 := by
  rw [cube_coefficient_count]
  norm_num

end

end IntegrableSystems.Multiaffine
