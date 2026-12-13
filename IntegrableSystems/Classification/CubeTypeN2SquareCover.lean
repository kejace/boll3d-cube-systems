module

public import IntegrableSystems.Classification.CubeTypeN2CACNecessity
public import IntegrableSystems.Classification.CubeTypeN2SquareLeaf
public import IntegrableSystems.Classification.CubeTypeN2CACTetraLeaf
public import IntegrableSystems.Classification.CubeTypeN2CoverDischarge

/-!
# The outer squares classified, and the N2 cover with only the full-support stratum open

Blueprint chapter `Classification_CubeTypeN2SquareCover`.

* `genericAgree_iff_cacLeaf_sqQuadOne`, `genericAgree_iff_cacLeaf_sqQuadThree`: on the outer
  squares `{1, 4, 5, 7}` and `{3, 5, 6, 7}`, generic agreement of an irreducible multi-affine `R`
  is equivalent to the face polynomial being a CAC leaf.
* `SqOneNF`, `SqThreeNF`, `genericAgree_iff_sqOneNF`, `genericAgree_iff_sqThreeNF`: explicit
  cube-level normal forms of the outer squares.
* `N2FullObligation`, `n2OuterObligations_of_full`, `genericAgree_iff_strata_of_full`: the outer
  obligations reduced to the (open) full-support stratum `u = 0`.
* `genericAgree_iff_strata_squares`: normal-form cover of the strata `u ≠ 0`; its `u = 0` branch
  is a restatement.
* `tetrahedron_sqQuadOne_iff`, `tetrahedron_sqQuadThree_iff`: which outer-square equations have
  Boll's tetrahedron property.

Scope: `K` algebraically closed of characteristic `0`; `vars R` equal to the square; normal forms
up to a common Möbius map of the four square variables; no pairwise non-equivalence of the forms
(O2-E), nothing about the full-support stratum. Not an N2 or O2 classification; not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the outer squares classified -/

/-- **Outer square `{1, 4, 5, 7}`: generic agreement iff a CAC leaf** (`K` algebraically closed of
characteristic `0`, `R` irreducible, multi-affine, `vars R` the square). Project-local composition
(chapter `Classification_CubeTypeN2SquareCover`); not N2/O2/BHCC. -/
theorem genericAgree_iff_cacLeaf_sqQuadOne [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 1) :
    GenericAgree (evalP R) ↔ CACLeaf (sqQuadOne R) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hq, hi, hvq⟩ := cacInput_sqQuadOne hirr hMA hv
  rw [genericAgree_iff_single_sqQuadOne hMA hv.le, single_consistent_iff_cacLeaf hq hi hvq]

/-- **Outer square `{3, 5, 6, 7}`: generic agreement iff a CAC leaf** (`K` algebraically closed of
characteristic `0`, `R` irreducible, multi-affine, `vars R` the square). Project-local composition
(chapter `Classification_CubeTypeN2SquareCover`); not N2/O2/BHCC. -/
theorem genericAgree_iff_cacLeaf_sqQuadThree [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 3) :
    GenericAgree (evalP R) ↔ CACLeaf (sqQuadThree R) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hq, hi, hvq⟩ := cacInput_sqQuadThree hirr hMA hv
  rw [genericAgree_iff_single_sqQuadThree hMA hv.le, single_consistent_iff_cacLeaf hq hi hvq]

/-- **Cube-level normal form on `{1, 4, 5, 7}`** (syntactic): `R` is the rename of a common Möbius
pullback of a CAC normal form. Project-local (chapter `Classification_CubeTypeN2SquareCover`). -/
def SqOneNF (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ u v w z : K, u * z - v * w ≠ 0 ∧ ∃ N : MvPolynomial (Fin 4) K, CACNormalForm N ∧
    R = rename sqOneEmb (mobPull4 N u v w z)

/-- **Cube-level normal form on `{3, 5, 6, 7}`** (syntactic): `R` is the rename of a common Möbius
pullback of a CAC normal form. Project-local (chapter `Classification_CubeTypeN2SquareCover`). -/
def SqThreeNF (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ u v w z : K, u * z - v * w ≠ 0 ∧ ∃ N : MvPolynomial (Fin 4) K, CACNormalForm N ∧
    R = rename sqThreeEmb (mobPull4 N u v w z)

/-- **Outer square `{1, 4, 5, 7}` classified by explicit normal forms** (`K` algebraically closed of
characteristic `0`; normal forms up to a common Möbius map, not separated). Project-local
(chapter `Classification_CubeTypeN2SquareCover`); not N2/O2/BHCC. -/
theorem genericAgree_iff_sqOneNF [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 1) :
    GenericAgree (evalP R) ↔ SqOneNF R := by
  rw [genericAgree_iff_cacLeaf_sqQuadOne hirr hMA hv, cacLeaf_sqQuadOne_iff hv.le hMA]
  rfl

/-- **Outer square `{3, 5, 6, 7}` classified by explicit normal forms** (`K` algebraically closed of
characteristic `0`; normal forms up to a common Möbius map, not separated). Project-local
(chapter `Classification_CubeTypeN2SquareCover`); not N2/O2/BHCC. -/
theorem genericAgree_iff_sqThreeNF [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 3) :
    GenericAgree (evalP R) ↔ SqThreeNF R := by
  rw [genericAgree_iff_cacLeaf_sqQuadThree hirr hMA hv, cacLeaf_sqQuadThree_iff hv.le hMA]
  rfl

/-! ## The N2 cover with only the full-support stratum open -/

/-- **Full-support obligation** (a hypothesis, not a theorem): the classification of the stratum
`u = 0` by `N₀`. Open. Project-local (chapter `Classification_CubeTypeN2SquareCover`). -/
def N2FullObligation (N₀ : MvPolynomial (Fin 8) K → Prop) : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, Irreducible R → PolyMA R →
    R.vars = principalSupport 0 → (GenericAgree (evalP R) ↔ N₀ R)

/-- **Outer obligations reduced to the full-support stratum** (`K` algebraically closed of
characteristic `0`): the squares `u = 1, 3` are discharged by `SqOneNF`, `SqThreeNF`. Conditional
on the open `u = 0` obligation. Project-local; not N2/O2/BHCC. -/
theorem n2OuterObligations_of_full [IsAlgClosed K] [CharZero K]
    {N₀ : MvPolynomial (Fin 8) K → Prop} (h : N2FullObligation N₀) :
    N2OuterObligations N₀ SqOneNF SqThreeNF := fun _R hirr hMA ↦
  ⟨h _ hirr hMA, genericAgree_iff_sqOneNF hirr hMA, genericAgree_iff_sqThreeNF hirr hMA⟩

/-- **N2 cover conditional on the full-support stratum alone** (`K` algebraically closed of
characteristic `0`): the strata `u = 1, 2, 3` are given by `SqOneNF`, `MidNF`, `SqThreeNF`.
Conditional on the open `u = 0` obligation; not an N2 classification. Project-local. -/
theorem genericAgree_iff_strata_of_full [IsAlgClosed K] [CharZero K]
    {N₀ : MvPolynomial (Fin 8) K → Prop} {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : N2FullObligation N₀) :
    GenericAgree (evalP P) ↔
      ∃ (u : Fin 8) (A R : MvPolynomial (Fin 8) K), P = A * R ∧ A.degreeOf 7 = 0 ∧
        Irreducible R ∧ R.vars = principalSupport u ∧ strataForm N₀ SqOneNF MidNF SqThreeNF u R ∧
        ∃ v : Initial K, v.EightSlopeRegular (evalP P) :=
  genericAgree_iff_strata_of_outer hP (n2OuterObligations_of_full h)

/-- **Normal-form cover of the strata `u ≠ 0`** (`K` algebraically closed of characteristic `0`,
`P` multi-affine): the strata `u = 1, 3` by `SqOneNF`, `SqThreeNF`, `u = 2` by `MidNF`, `u = 4, 5, 6`
by `EdgeForm`, `u = 7` by `VertexForm`. The `u = 0` branch is generic agreement of `R` itself — a
restatement, not a classification. Normal forms are up to common Möbius maps of the square
variables, with no separation (O2-E). Not an N2 or O2 classification; not BHCC. -/
theorem genericAgree_iff_strata_squares [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    GenericAgree (evalP P) ↔
      ∃ (u : Fin 8) (A R : MvPolynomial (Fin 8) K), P = A * R ∧ A.degreeOf 7 = 0 ∧
        Irreducible R ∧ R.vars = principalSupport u ∧
        strataForm (fun R ↦ GenericAgree (evalP R)) SqOneNF MidNF SqThreeNF u R ∧
        ∃ v : Initial K, v.EightSlopeRegular (evalP P) :=
  genericAgree_iff_strata_of_full hP fun _ _ _ _ ↦ Iff.rfl

/-! ## The tetrahedron property on the outer squares -/

/-- **Tetrahedron property on `{1, 4, 5, 7}`** (`K` algebraically closed of characteristic `0`,
generic agreement assumed): it holds iff some common Möbius pullback of the face polynomial is a
`CACTetraForm`. Project-local composition; not N2/O2/BHCC. -/
theorem tetrahedron_sqQuadOne_iff [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 1) (hG : GenericAgree (evalP R)) :
    (BollSystem.single (sqQuadOne R)).Tetrahedron ↔
      ∃ u v w z : K, u * z - v * w ≠ 0 ∧ CACTetraForm (mobPull4 (sqQuadOne R) u v w z) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hq, hi, hvq⟩ := cacInput_sqQuadOne hirr hMA hv
  exact tetrahedron_iff_of_cacLeaf hq hi hvq ((genericAgree_iff_cacLeaf_sqQuadOne hirr hMA hv).1 hG)

/-- **Tetrahedron property on `{3, 5, 6, 7}`** (`K` algebraically closed of characteristic `0`,
generic agreement assumed): it holds iff some common Möbius pullback of the face polynomial is a
`CACTetraForm`. Project-local composition; not N2/O2/BHCC. -/
theorem tetrahedron_sqQuadThree_iff [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hMA : PolyMA R)
    (hv : R.vars = principalSupport 3) (hG : GenericAgree (evalP R)) :
    (BollSystem.single (sqQuadThree R)).Tetrahedron ↔
      ∃ u v w z : K, u * z - v * w ≠ 0 ∧ CACTetraForm (mobPull4 (sqQuadThree R) u v w z) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hq, hi, hvq⟩ := cacInput_sqQuadThree hirr hMA hv
  exact tetrahedron_iff_of_cacLeaf hq hi hvq
    ((genericAgree_iff_cacLeaf_sqQuadThree hirr hMA hv).1 hG)

end

end IntegrableSystems.CubeType
