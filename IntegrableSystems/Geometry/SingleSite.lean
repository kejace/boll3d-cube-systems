module

public import IntegrableSystems.Geometry.Problem
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Completion at an arbitrary missing site

The prescribed field is indexed by every site except the chosen missing one. For a
residual affine in that missing value, the nonzero coefficient is exactly the domain
of unique completion. A zero coefficient leaves either every value or no value as a
solution. These local statements do not assert multidimensional consistency or genericity.
-/

@[expose] public section

namespace IntegrableSystems.SingleSite

variable {Site P K : Type*}

/-- All sites other than the one being solved for. -/
abbrev InputSite (v : Site) := {w : Site // w ≠ v}

/-- Insert one missing value into a field prescribed at every other site. -/
def fill [DecidableEq Site] {v : Site} (a : Configuration (InputSite v) K)
    (y : K) : Configuration Site K :=
  fun w ↦ if h : w = v then y else a ⟨w, h⟩

@[simp]
theorem fill_at [DecidableEq Site] {v : Site} (a : Configuration (InputSite v) K)
    (y : K) : fill a y v = y := by
  simp [fill]

@[simp]
theorem fill_other [DecidableEq Site] {v : Site} (a : Configuration (InputSite v) K)
    (y : K) (w : InputSite v) : fill a y w.val = a w := by
  simp [fill, w.property]

/-- The local completion problem has all other sites as its prescribed inputs. -/
def problem (Q : EquationFamily Site P K) (v : Site)
    (admissible : P → Configuration (InputSite v) K → Prop) :
    CompletionProblem Site (InputSite v) P K where
  input := ⟨Subtype.val, Subtype.val_injective⟩
  equation := Q
  admissible := admissible

/-- Every extension of the prescribed field is obtained by inserting its missing value. -/
theorem eq_fill [DecidableEq Site] {v : Site} (a : Configuration (InputSite v) K)
    (f : Configuration Site K) (h : ∀ w : InputSite v, f w.val = a w) :
    f = fill a (f v) := by
  funext w
  by_cases hw : w = v
  · subst w
    simp
  · simpa [fill, hw] using h ⟨w, hw⟩

/-- Full local completion is equivalent to solving uniquely for the one missing value. -/
theorem unique_completion_iff [DecidableEq Site] (Q : EquationFamily Site P K) (v : Site)
    (admissible : P → Configuration (InputSite v) K → Prop) (p : P)
    (a : Configuration (InputSite v) K) :
    (problem Q v admissible).HasUniqueCompletion p a ↔ ∃! y, Q p (fill a y) := by
  constructor
  · rintro ⟨f, hf, hu⟩
    have he : f = fill a (f v) := eq_fill a f hf.1
    refine ⟨f v, ?_, ?_⟩
    · simpa only [← he] using (show Q p f from hf.2)
    · intro y hy
      have hh : fill a y = f := hu _ ⟨fun w ↦ fill_other a y w, hy⟩
      simpa using congrFun hh v
  · rintro ⟨y, hy, hu⟩
    refine ⟨fill a y, ⟨fun w ↦ fill_other a y w, hy⟩, ?_⟩
    intro f hf
    have he : f = fill a (f v) := eq_fill a f hf.1
    have hm : f v = y := hu _ (by simpa only [← he] using (show Q p f from hf.2))
    simpa only [hm] using he

section Field

variable [Field K]

/-- The explicit root of an affine residual with nonzero coefficient. -/
theorem affine_zero_iff (c b y : K) (hc : c ≠ 0) :
    c * y + b = 0 ↔ y = -b / c := by
  rw [eq_div_iff_mul_eq hc]
  constructor <;> intro h <;> linear_combination h

/-- An affine scalar equation has exactly one solution precisely when its coefficient is nonzero. -/
theorem affine_unique_iff (c b : K) : (∃! y, c * y + b = 0) ↔ c ≠ 0 := by
  constructor
  · rintro ⟨y, hy, hu⟩ hc
    have hb : b = 0 := by simpa [hc] using hy
    have h0 : (0 : K) = y := hu 0 (by simp [hc, hb])
    have h1 : (1 : K) = y := hu 1 (by simp [hc, hb])
    exact zero_ne_one (h0.trans h1.symm)
  · intro hc
    exact ⟨-b / c, (affine_zero_iff c b _ hc).mpr rfl,
      fun y hy ↦ (affine_zero_iff c b y hc).mp hy⟩

variable [DecidableEq Site]

/-- An affine residual determines the missing value explicitly on its nonzero chart. -/
theorem residual_zero_iff {v : Site} (R : Configuration Site K → K)
    (a : Configuration (InputSite v) K) (c b : K)
    (h : ∀ y, R (fill a y) = c * y + b) (hc : c ≠ 0) (y : K) :
    R (fill a y) = 0 ↔ y = -b / c := by
  rw [h y]
  exact affine_zero_iff c b y hc

/-- The one missing value is uniquely solvable exactly on the nonzero coefficient chart. -/
theorem residual_unique_iff {v : Site} (R : Configuration Site K → K)
    (a : Configuration (InputSite v) K) (c b : K)
    (h : ∀ y, R (fill a y) = c * y + b) :
    (∃! y, R (fill a y) = 0) ↔ c ≠ 0 := by
  simpa only [h] using affine_unique_iff c b

/-- With zero coefficient, every missing value solves exactly when the constant is zero. -/
theorem residual_singular_iff {v : Site} (R : Configuration Site K → K)
    (a : Configuration (InputSite v) K) (c b : K)
    (h : ∀ y, R (fill a y) = c * y + b) (hc : c = 0) (y : K) :
    R (fill a y) = 0 ↔ b = 0 := by
  rw [h y, hc, zero_mul, zero_add]

/-- The scalar coefficient criterion also characterizes unique completion of the full field. -/
theorem affine_unique_completion_iff (R : P → Configuration Site K → K) (v : Site)
    (admissible : P → Configuration (InputSite v) K → Prop) (p : P)
    (a : Configuration (InputSite v) K) (c b : K)
    (h : ∀ y, R p (fill a y) = c * y + b) :
    (problem (fun p f ↦ R p f = 0) v admissible).HasUniqueCompletion p a ↔ c ≠ 0 :=
  (unique_completion_iff _ v admissible p a).trans (residual_unique_iff (R p) a c b h)

end Field

end IntegrableSystems.SingleSite
