module

public import IntegrableSystems.Geometry.Configuration
public import Mathlib.Logic.Embedding.Basic

/-!
# Parameterized completion problems on specified stencils

A completion problem distinguishes full sites from prescribed sites, retaining their
incidence embedding. Its equation family and admissible initial data are independent
predicates. Unique completion is meaningful for cubes, octahedra, and other stencils
without identifying their geometries or claiming that an admissible domain is nonempty.

Comparison requires equivalences preserving the incidence, equations, and domains.
Equality of the numbers of sites supplies none of those mathematical identifications.
-/

@[expose] public section

namespace IntegrableSystems

/-- Relations on full field assignments, indexed by model parameters. -/
abbrev EquationFamily (V P K : Type*) := P → Configuration V K → Prop

/-- A stencil, prescribed sites, equation family, and domain of initial data. -/
structure CompletionProblem (V I P K : Type*) where
  input : I ↪ V
  equation : EquationFamily V P K
  admissible : P → Configuration I K → Prop

namespace CompletionProblem

variable {V I P K W J Q L : Type*}

/-- A solution extends the prescribed data and satisfies the full equation family. -/
def Solves (A : CompletionProblem V I P K) (p : P) (a : Configuration I K)
    (f : Configuration V K) : Prop :=
  (∀ i, f (A.input i) = a i) ∧ A.equation p f

/-- The full solution set of an individual completion problem. -/
def Solutions (A : CompletionProblem V I P K) (p : P) (a : Configuration I K) :=
  {f : Configuration V K // A.Solves p a f}

/-- Existence and uniqueness of a full solution for the specified initial data. -/
def HasUniqueCompletion (A : CompletionProblem V I P K) (p : P)
    (a : Configuration I K) : Prop := ∃! f, A.Solves p a f

/-- Every admissible initial assignment has exactly one full completion.
Nonemptiness or genericity of the domain remains a separate obligation. -/
def Consistent (A : CompletionProblem V I P K) : Prop :=
  ∀ p a, A.admissible p a → A.HasUniqueCompletion p a

/-- Specialize the parameter space while pulling back exactly the same equation and domain. -/
def specialize (A : CompletionProblem V I P K) (parameters : Q → P) :
    CompletionProblem V I Q K where
  input := A.input
  equation q := A.equation (parameters q)
  admissible q := A.admissible (parameters q)

/-- Any parameter specialization preserves unique completion on the pulled-back domain. -/
theorem consistent_specialize (A : CompletionProblem V I P K) (parameters : Q → P)
    (h : A.Consistent) : (A.specialize parameters).Consistent :=
  fun q a ha ↦ h (parameters q) a ha

/-- A surjective reparameterization retains the complete consistency assertion. -/
theorem specialize_consistent_iff (A : CompletionProblem V I P K) (parameters : Q → P)
    (hs : Function.Surjective parameters) :
    (A.specialize parameters).Consistent ↔ A.Consistent := by
  constructor
  · intro h p a ha
    obtain ⟨q, rfl⟩ := hs p
    exact h q a ha
  · exact consistent_specialize A parameters

/-- A mathematical identification of two completion families, including their domains. -/
structure Equivalence (A : CompletionProblem V I P K) (B : CompletionProblem W J Q L) where
  parameters : P ≃ Q
  sites : V ≃ W
  inputs : I ≃ J
  values : K ≃ L
  incidence : ∀ i, sites (A.input i) = B.input (inputs i)
  equations : ∀ p f, A.equation p f ↔
    B.equation (parameters p) (Configuration.transport sites values f)
  domains : ∀ p a, A.admissible p a ↔
    B.admissible (parameters p) (Configuration.transport inputs values a)

namespace Equivalence

variable {A : CompletionProblem V I P K} {B : CompletionProblem W J Q L}

/-- An incidence-preserving comparison transports exactly the complete solutions. -/
theorem solves_iff (e : A.Equivalence B) (p : P) (a : Configuration I K)
    (f : Configuration V K) :
    A.Solves p a f ↔ B.Solves (e.parameters p)
      (Configuration.transport e.inputs e.values a)
      (Configuration.transport e.sites e.values f) := by
  constructor
  · rintro ⟨hi, he⟩
    refine ⟨?_, (e.equations p f).mp he⟩
    intro j
    obtain ⟨i, rfl⟩ := e.inputs.surjective j
    rw [← e.incidence i]
    simpa using congrArg e.values (hi i)
  · rintro ⟨hi, he⟩
    refine ⟨?_, (e.equations p f).mpr he⟩
    intro i
    apply e.values.injective
    have h := hi (e.inputs i)
    rw [← e.incidence i] at h
    simpa using h

/-- The comparison identifies complete solution sets, even when completion is not unique. -/
def solutionsEquiv (e : A.Equivalence B) (p : P) (a : Configuration I K) :
    A.Solutions p a ≃ B.Solutions (e.parameters p)
      (Configuration.transport e.inputs e.values a) :=
  (Configuration.transport e.sites e.values).subtypeEquiv (e.solves_iff p a)

/-- Unique completion is invariant under the specified equivalence of problems. -/
theorem unique_completion_iff (e : A.Equivalence B) (p : P) (a : Configuration I K) :
    A.HasUniqueCompletion p a ↔ B.HasUniqueCompletion (e.parameters p)
      (Configuration.transport e.inputs e.values a) :=
  (Configuration.transport e.sites e.values).existsUnique_congr (e.solves_iff p a)

/-- Consistency transfers in both directions because domains and initial data are preserved. -/
theorem consistent_iff (e : A.Equivalence B) : A.Consistent ↔ B.Consistent := by
  constructor
  · intro h q b hb
    let p := e.parameters.symm q
    let a := (Configuration.transport e.inputs e.values).symm b
    have ha : A.admissible p a := (e.domains p a).mpr (by simpa [p, a] using hb)
    simpa [p, a] using (e.unique_completion_iff p a).mp (h p a ha)
  · intro h p a ha
    exact (e.unique_completion_iff p a).mpr (h _ _ ((e.domains p a).mp ha))

end Equivalence

/-- Transport the whole problem, including the incidence embedding and admissibility predicate. -/
def transport (A : CompletionProblem V I P K) (parameters : P ≃ Q) (sites : V ≃ W)
    (inputs : I ≃ J) (values : K ≃ L) : CompletionProblem W J Q L where
  input := (inputs.symm.toEmbedding.trans A.input).trans sites.toEmbedding
  equation q g := A.equation (parameters.symm q) ((Configuration.transport sites values).symm g)
  admissible q b :=
    A.admissible (parameters.symm q) ((Configuration.transport inputs values).symm b)

/-- Canonical evidence that transport preserves all the mathematical data of the problem. -/
def transportEquivalence (A : CompletionProblem V I P K) (parameters : P ≃ Q)
    (sites : V ≃ W) (inputs : I ≃ J) (values : K ≃ L) :
    A.Equivalence (A.transport parameters sites inputs values) where
  parameters := parameters
  sites := sites
  inputs := inputs
  values := values
  incidence := by intro i; simp [transport]
  equations := by intro p f; simp [transport]
  domains := by intro p a; simp [transport]

/-- Relabeling parameters, sites, prescribed sites, and field coordinates preserves consistency. -/
theorem transport_consistent_iff (A : CompletionProblem V I P K) (parameters : P ≃ Q)
    (sites : V ≃ W) (inputs : I ≃ J) (values : K ≃ L) :
    (A.transport parameters sites inputs values).Consistent ↔ A.Consistent :=
  (A.transportEquivalence parameters sites inputs values).consistent_iff.symm

end CompletionProblem
end IntegrableSystems
