module

public import Mathlib.Logic.Equiv.Basic

/-!
# Fields and parameters on indexed stencils

The index type records the sites of a stencil. A site can be a vertex, edge, face,
or a named coordinate role. Incidence and prescribed-site information belong to a
completion problem, rather than to the field assignment itself.
-/

@[expose] public section

namespace IntegrableSystems

/-- A field on a specified collection of sites. -/
abbrev Configuration (Site K : Type*) := Site → K

/-- Parameters and a field assignment, shared by parameterized local models. -/
structure StencilData (Param Site K : Type*) where
  parameter : Param
  field : Configuration Site K

namespace Configuration

variable {V W K L : Type*}

/-- Relabel sites and change field coordinates by equivalences. -/
def transport (sites : V ≃ W) (values : K ≃ L) :
    Configuration V K ≃ Configuration W L := Equiv.arrowCongr sites values

@[simp]
theorem transport_apply (sites : V ≃ W) (values : K ≃ L)
    (f : Configuration V K) (w : W) :
    transport sites values f w = values (f (sites.symm w)) := rfl

/-- Restrict an assignment along an incidence map. -/
def restrict (incidence : W → V) (f : Configuration V K) : Configuration W K :=
  f ∘ incidence

@[simp]
theorem restrict_apply (incidence : W → V) (f : Configuration V K) (w : W) :
    restrict incidence f w = f (incidence w) := rfl

end Configuration

namespace StencilData

variable {P Q V W K L : Type*}

/-- Transport a parameterized field without changing its information content. -/
def transport (parameters : P ≃ Q) (sites : V ≃ W) (values : K ≃ L) :
    StencilData P V K ≃ StencilData Q W L where
  toFun d := ⟨parameters d.parameter, Configuration.transport sites values d.field⟩
  invFun d := ⟨parameters.symm d.parameter,
    (Configuration.transport sites values).symm d.field⟩
  left_inv d := by simp
  right_inv d := by simp

end StencilData

end IntegrableSystems
