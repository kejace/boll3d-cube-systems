module

public import IntegrableSystems.Cube.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto

/-!
# Finite four-cube combinatorics for three-dimensional equations

This module enumerates the eight three-dimensional faces in the coordinate convention
used by the BKP equation. It makes no consistency assertion about the face relation.
-/

@[expose] public section

namespace IntegrableSystems.Cube.Triple

variable {K : Type*}

/-- An oriented relation on the eight vertices of a three-cube, in weight order. -/
abbrev Relation (K : Type*) := K → K → K → K → K → K → K → K → Prop

/-- Regard a parameter-free eight-vertex relation as a cube equation. -/
def equation (Q : Relation K) : Equation 3 Unit K :=
  fun _ f ↦ Q (f ![false, false, false]) (f ![true, false, false])
    (f ![false, true, false]) (f ![false, false, true])
    (f ![true, true, false]) (f ![true, false, true])
    (f ![false, true, true]) (f ![true, true, true])

/-- Every four-cube vertex is the tuple of its four Boolean coordinates. -/
theorem vertex_eta (v : Vertex 4) : v = ![v 0, v 1, v 2, v 3] := by
  ext i
  fin_cases i <;> rfl

private theorem insert_one (b x y z : Bool) :
    Fin.insertNth 1 b ![x, y, z] = ![x, b, y, z] := by
  ext i
  fin_cases i <;> rfl

private theorem insert_two (b x y z : Bool) :
    Fin.insertNth 2 b ![x, y, z] = ![x, y, b, z] := by
  ext i
  fin_cases i <;> rfl

private theorem insert_three (b x y z : Bool) :
    Fin.insertNth 3 b ![x, y, z] = ![x, y, z, b] := by
  ext i
  fin_cases i <;> rfl

/-- The eight oriented three-faces: four lower faces followed by four upper faces. -/
theorem satisfiesFaces_iff (Q : Relation K) (p : Fin 4 → Unit) (f : Vertex 4 → K) :
    SatisfiesFaces (equation Q) p f ↔
      Q (f ![false, false, false, false]) (f ![true, false, false, false])
        (f ![false, true, false, false]) (f ![false, false, true, false])
        (f ![true, true, false, false]) (f ![true, false, true, false])
        (f ![false, true, true, false]) (f ![true, true, true, false]) ∧
      Q (f ![false, false, false, false]) (f ![true, false, false, false])
        (f ![false, true, false, false]) (f ![false, false, false, true])
        (f ![true, true, false, false]) (f ![true, false, false, true])
        (f ![false, true, false, true]) (f ![true, true, false, true]) ∧
      Q (f ![false, false, false, false]) (f ![true, false, false, false])
        (f ![false, false, true, false]) (f ![false, false, false, true])
        (f ![true, false, true, false]) (f ![true, false, false, true])
        (f ![false, false, true, true]) (f ![true, false, true, true]) ∧
      Q (f ![false, false, false, false]) (f ![false, true, false, false])
        (f ![false, false, true, false]) (f ![false, false, false, true])
        (f ![false, true, true, false]) (f ![false, true, false, true])
        (f ![false, false, true, true]) (f ![false, true, true, true]) ∧
      Q (f ![true, false, false, false]) (f ![true, true, false, false])
        (f ![true, false, true, false]) (f ![true, false, false, true])
        (f ![true, true, true, false]) (f ![true, true, false, true])
        (f ![true, false, true, true]) (f ![true, true, true, true]) ∧
      Q (f ![false, true, false, false]) (f ![true, true, false, false])
        (f ![false, true, true, false]) (f ![false, true, false, true])
        (f ![true, true, true, false]) (f ![true, true, false, true])
        (f ![false, true, true, true]) (f ![true, true, true, true]) ∧
      Q (f ![false, false, true, false]) (f ![true, false, true, false])
        (f ![false, true, true, false]) (f ![false, false, true, true])
        (f ![true, true, true, false]) (f ![true, false, true, true])
        (f ![false, true, true, true]) (f ![true, true, true, true]) ∧
      Q (f ![false, false, false, true]) (f ![true, false, false, true])
        (f ![false, true, false, true]) (f ![false, false, true, true])
        (f ![true, true, false, true]) (f ![true, false, true, true])
        (f ![false, true, true, true]) (f ![true, true, true, true]) := by
  simp [SatisfiesFaces, equation, Fin.forall_fin_succ, Bool.forall_bool,
    insert_one, insert_two, insert_three]
  tauto

end IntegrableSystems.Cube.Triple
