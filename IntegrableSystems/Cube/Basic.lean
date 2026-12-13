module

public import IntegrableSystems.Geometry.Configuration
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# A relation-based specification for arbitrary-dimensional scalar cube equations

This is a specification, not an existence theorem. It does not impose multiaffinity,
nonlinearity, genericity, or an essential-dimension condition. Those are separate requirements
for a proposed answer to Bobenko's problem. `QuadCompletion` connects the specialized
`Quad` API to this specification in dimension two, with explicit face-solvability domains.
-/

@[expose] public section

namespace IntegrableSystems.Cube

abbrev Vertex (n : ℕ) := Fin n → Bool

/-- Hamming weight, used to specify the freely prescribed lower layers. -/
def weight {n : ℕ} (v : Vertex n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => v i = true).card

/-- Parameters label directions; the relation uses all vertices of an `n`-cube. -/
abbrev Equation (n : ℕ) (P K : Type*) :=
  (Fin n → P) → Configuration (Vertex n) K → Prop

/-- The prescribed sites in the forward consistency test for an `n`-cube equation. -/
abbrev InitialVertex (n : ℕ) := {v : Vertex (n + 1) // weight v < n}

/-- Initial fields on the layers of weight strictly less than `n` in an `(n+1)`-cube. -/
abbrev InitialData (n : ℕ) (K : Type*) := Configuration (InitialVertex n) K

/-- Put the same oriented equation on each of the `2(n+1)` faces. -/
def SatisfiesFaces {n : ℕ} {P K : Type*} (Q : Equation n P K)
    (p : Fin (n + 1) → P) (f : Vertex (n + 1) → K) : Prop :=
  ∀ (i : Fin (n + 1)) (b : Bool),
    Q (fun j => p (i.succAbove j)) (fun v => f (Fin.insertNth i b v))

/-- Unique full-cube completion on a separately specified admissible set of initial data.

An empty admissible set satisfies this predicate vacuously. Genericity and one-face
solvability must be proved separately before interpreting this as an integrable system.
-/
def ConsistentOn {n : ℕ} {P K : Type*} (Q : Equation n P K)
    (admissible : (Fin (n + 1) → P) → InitialData n K → Prop) : Prop :=
  ∀ p a, admissible p a → ∃! f : Vertex (n + 1) → K,
    (∀ v : {v : Vertex (n + 1) // weight v < n}, f v.val = a v) ∧
      SatisfiesFaces Q p f

end IntegrableSystems.Cube
