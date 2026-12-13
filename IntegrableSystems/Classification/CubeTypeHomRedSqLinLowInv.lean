module

public import IntegrableSystems.Classification.CubeTypeHomRedSqLinLow

/-!
# The square kernel with linear and quadratic content: inversion across the two shapes

Blueprint chapter `Classification_CubeTypeHomRedSqLinLowInv` (queue Q18, O2-E (b2)).

* Degree two: `u0DeclEquiv_sqLinLin_inv` (any field, given a pole witness),
  `u0DeclEquiv_sqLinLin_cubCub_iff` (characteristic zero, given a pole witness).
* Degree three: `u0DeclEquiv_sqQuadM_inv` (any field, given a pole witness),
  `u0DeclEquiv_sqQuadM_antiSqQuadM_iff` (characteristic zero, given a pole witness).

Within each degree the two shapes are one class modulo `U0DeclEquiv` once a pole witness
exists; existence of the witness is not claimed. Not a classification of reducible forms, not
O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqLinLowInv

open MvPolynomial
open IntegrableSystems.CubeType.HomRedSqLinLow
open IntegrableSystems.CubeType.HomRedSqLinCub (SLCData SLCOrbit)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Degree two -/

section Lin

/-- **Degree-two inversion is a declared step given a pole witness** (any field): with a
witness `MobiusPoleWitness (evalP (sqLinLin k r a)) 0 1 v`, `sqLinLin k r a ~ cubCub k r a`.
Project-local; existence of the witness is not claimed; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqLinLin_inv {k : Fin 3} {r a : Fin 4 → K} (_hd : SLCData r a)
    (hw : ∃ v, MobiusPoleWitness (evalP (sqLinLin k r a)) 0 1 v) :
    U0DeclEquiv (evalP (sqLinLin k r a)) (evalP (cubCub k r a)) := by
  have h1 := u0DeclStep_cubePull_const (polyMA_sqLinLin k r a)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet]) hw
  rw [cubePull_anti_sqLinLin] at h1
  exact Relation.EqvGen.rel _ _ h1

/-- **Across the two degree-two shapes** (characteristic zero, both data, a pole witness):
`sqLinLin k r a ~ cubCub k' r' a'` iff `SLCOrbit k r a k' r' a'`. Project-local; existence of
the witness is not claimed; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqLinLin_cubCub_iff [CharZero K] {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) (hd' : SLCData r' a')
    (hw : ∃ v, MobiusPoleWitness (evalP (sqLinLin k r a)) 0 1 v) :
    U0DeclEquiv (evalP (sqLinLin k r a)) (evalP (cubCub k' r' a')) ↔
      SLCOrbit k r a k' r' a' := by
  have hinv := u0DeclEquiv_sqLinLin_inv hd hw
  constructor
  · intro h
    exact (u0DeclEquiv_cubCub_iff hd hd').mp
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hinv) h)
  · intro h
    exact Relation.EqvGen.trans _ _ _ hinv (u0DeclEquiv_of_slcOrbit_cubCub h)

end Lin

/-! ## Degree three -/

section Quad

/-- **Degree-three inversion is a declared step given a pole witness** (any field): with a
witness `MobiusPoleWitness (evalP (sqQuadM k r q)) 0 1 v`, `sqQuadM k r q ~ antiSqQuadM k r q`.
Project-local; existence of the witness is not claimed; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqQuadM_inv {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (hw : ∃ v, MobiusPoleWitness (evalP (sqQuadM k r q)) 0 1 v) :
    U0DeclEquiv (evalP (sqQuadM k r q)) (evalP (antiSqQuadM k r q)) := by
  obtain ⟨-, -, hsym, hdiag, hU, -⟩ := hd
  have h1 := u0DeclStep_cubePull_const (polyMA_sqQuadM r hU)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet]) hw
  rw [cubePull_anti_sqQuadM r hsym hdiag hU] at h1
  exact Relation.EqvGen.rel _ _ h1

/-- **Across the two degree-three shapes** (characteristic zero, both data, a pole witness):
`sqQuadM k r q ~ antiSqQuadM k' r' q'` iff `SQMOrbit k r q k' r' q'`. Project-local; existence
of the witness is not claimed; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqQuadM_antiSqQuadM_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (hd' : SQMData k' r' q')
    (hw : ∃ v, MobiusPoleWitness (evalP (sqQuadM k r q)) 0 1 v) :
    U0DeclEquiv (evalP (sqQuadM k r q)) (evalP (antiSqQuadM k' r' q')) ↔
      SQMOrbit k r q k' r' q' := by
  have hinv := u0DeclEquiv_sqQuadM_inv hd hw
  constructor
  · intro h
    exact (u0DeclEquiv_antiSqQuadM_iff hd hd').mp
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hinv) h)
  · intro h
    exact Relation.EqvGen.trans _ _ _ hinv (u0DeclEquiv_of_sqmOrbit_anti hd h)

end Quad

end

end IntegrableSystems.CubeType.HomRedSqLinLowInv
