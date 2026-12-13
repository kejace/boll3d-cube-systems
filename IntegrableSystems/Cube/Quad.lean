module

public import IntegrableSystems.Cube.Basic
public import IntegrableSystems.Geometry.Configuration
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Local consistency for scalar quad update rules

Parameters label coordinate directions. Four freely chosen initial fields determine the three
lower faces; the three upper faces must then agree. `ConsistentOn` exposes the admissible domain
rather than silently treating division by zero as a geometric solution.
-/

@[expose] public section

namespace IntegrableSystems

/-- An oriented quad rule: two parameters, base vertex, and two adjacent vertices. -/
abbrev QuadRule (P K : Type*) := P → P → K → K → K → K

/-- Direction parameters and independent fields on the lower layers of a three-cube. -/
abbrev QuadData (P K : Type*) :=
  StencilData (Fin 3 → P) (Cube.InitialVertex 2) K

namespace QuadData

variable {P K : Type*}

/-- Assemble the four independent fields in the usual quad-equation notation. -/
abbrev ofValues (p₁ p₂ p₃ : P) (x x₁ x₂ x₃ : K) : QuadData P K :=
  ⟨![p₁, p₂, p₃], fun v ↦
    if v.val 0 then x₁ else if v.val 1 then x₂ else if v.val 2 then x₃ else x⟩

/-- Parameter in the first coordinate direction. -/
abbrev p₁ (d : QuadData P K) : P := d.parameter 0
/-- Parameter in the second coordinate direction. -/
abbrev p₂ (d : QuadData P K) : P := d.parameter 1
/-- Parameter in the third coordinate direction. -/
abbrev p₃ (d : QuadData P K) : P := d.parameter 2

/-- Field at the base vertex. -/
abbrev x (d : QuadData P K) : K := d.field ⟨![false, false, false], by decide⟩
/-- Field one step in the first coordinate direction. -/
abbrev x₁ (d : QuadData P K) : K := d.field ⟨![true, false, false], by decide⟩
/-- Field one step in the second coordinate direction. -/
abbrev x₂ (d : QuadData P K) : K := d.field ⟨![false, true, false], by decide⟩
/-- Field one step in the third coordinate direction. -/
abbrev x₃ (d : QuadData P K) : K := d.field ⟨![false, false, true], by decide⟩

@[simp]
theorem ofValues_p₁ (a b c : P) (s u v w : K) : (ofValues a b c s u v w).p₁ = a := rfl

@[simp]
theorem ofValues_p₂ (a b c : P) (s u v w : K) : (ofValues a b c s u v w).p₂ = b := rfl

@[simp]
theorem ofValues_p₃ (a b c : P) (s u v w : K) : (ofValues a b c s u v w).p₃ = c := rfl

@[simp]
theorem ofValues_x (a b c : P) (s u v w : K) : (ofValues a b c s u v w).x = s := rfl

@[simp]
theorem ofValues_x₁ (a b c : P) (s u v w : K) : (ofValues a b c s u v w).x₁ = u := rfl

@[simp]
theorem ofValues_x₂ (a b c : P) (s u v w : K) : (ofValues a b c s u v w).x₂ = v := rfl

@[simp]
theorem ofValues_x₃ (a b c : P) (s u v w : K) : (ofValues a b c s u v w).x₃ = w := rfl

/-- The three direction parameters and four lower-layer fields determine all quad data. -/
@[ext]
theorem ext {d e : QuadData P K} (hp₁ : d.p₁ = e.p₁) (hp₂ : d.p₂ = e.p₂)
    (hp₃ : d.p₃ = e.p₃) (hx : d.x = e.x) (hx₁ : d.x₁ = e.x₁)
    (hx₂ : d.x₂ = e.x₂) (hx₃ : d.x₃ = e.x₃) : d = e := by
  have hp : d.parameter = e.parameter := by
    funext i
    fin_cases i
    · exact hp₁
    · exact hp₂
    · exact hp₃
  have hf : d.field = e.field := by
    funext ⟨v, hv⟩
    obtain ⟨b₀, b₁, b₂, rfl⟩ : ∃ b₀ b₁ b₂, v = ![b₀, b₁, b₂] :=
      ⟨v 0, v 1, v 2, by ext i; fin_cases i <;> rfl⟩
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp_all [x, x₁, x₂, x₃]
    all_goals exact False.elim (absurd hv (by decide))
  cases d
  cases e
  cases hp
  cases hf
  rfl

/-- Reading and supplying the seven coordinates recovers the parameterized initial field. -/
@[simp]
theorem ofValues_coordinates (d : QuadData P K) :
    ofValues d.p₁ d.p₂ d.p₃ d.x d.x₁ d.x₂ d.x₃ = d := by
  apply ext <;> rfl

variable {P K : Type*} (d : QuadData P K) (r : QuadRule P K)

def x₁₂ : K := r d.p₁ d.p₂ d.x d.x₁ d.x₂
def x₁₃ : K := r d.p₁ d.p₃ d.x d.x₁ d.x₃
def x₂₃ : K := r d.p₂ d.p₃ d.x d.x₂ d.x₃

def top₁ : K := r d.p₂ d.p₃ d.x₁ (d.x₁₂ r) (d.x₁₃ r)
def top₂ : K := r d.p₁ d.p₃ d.x₂ (d.x₁₂ r) (d.x₂₃ r)
def top₃ : K := r d.p₁ d.p₂ d.x₃ (d.x₁₃ r) (d.x₂₃ r)

/-- Agreement of all three upper-face computations. -/
def Consistent : Prop := d.top₁ r = d.top₂ r ∧ d.top₁ r = d.top₃ r

end QuadData

/-- Local cube consistency on an explicitly specified set of independent initial data.

This predicate alone does not assert that the domain is nonempty, open, or dense. Concrete
examples must supply domain information separately; an empty domain is not evidence of
integrability. -/
def QuadRule.ConsistentOn {P K : Type*} (r : QuadRule P K)
    (admissible : QuadData P K → Prop) : Prop :=
  ∀ d, admissible d → d.Consistent r

end IntegrableSystems
