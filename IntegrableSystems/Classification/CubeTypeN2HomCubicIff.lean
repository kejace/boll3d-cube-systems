module

public import IntegrableSystems.Classification.CubeTypeN2HomCubic
public import IntegrableSystems.Classification.CubeTypeN2HomCubicRed
public import IntegrableSystems.Classification.CubeTypeN2ProdPair

/-!
# Homogeneous cubic GA forms off the full irreducible case; the ends of the ladder

Blueprint chapter `Classification_CubeTypeN2HomCubicIff`.

* `genericAgree_of_homCubRedNF` (`K` infinite): both reducible shapes `HomCubRedNF` are GA.
* `not_homCubNF_and_homCubRedNF` (any field): the irreducible and reducible normal forms are
  disjoint.
* `genericAgree_iff_homCubic` (`K` algebraically closed of characteristic `0`): a multi-affine
  homogeneous cubic `P` that is not both irreducible and supported on all eight slots is GA iff
  `HomCubNF P ∨ HomCubRedNF P`.
* `homCubic_trichotomy`, `genericAgree_iff_homCubRedNF`: the trichotomy for homogeneous cubic GA
  forms, and the iff for reducible ones.
* `eq_C_mul_prod_X_of_isHomogeneous_eight` (any field), `not_genericAgree_of_isHomogeneous_eight`,
  `not_genericAgree_of_isHomogeneous_of_lt`, `not_genericAgree_of_isHomogeneous_zero` (`K`
  infinite): the rungs `m = 0` and `m ≥ 8` of the homogeneous ladder are empty.

Scope: over `K̄` of characteristic `0`, the homogeneous cubic GA forms are exactly
`HomCubNF ∪ HomCubRedNF` among those that are not irreducible with full support; over any
infinite field, rungs `m = 0` and `m ≥ 8` are empty. Not proved here: the irreducible cubics on
the full support (the `U₀` stratum in total degree `3`), an explicit list of the contents of
shape (i), rungs `4 ≤ m ≤ 7`, any statement modulo the declared relation, N2/O2-completeness, or
a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The cubic rung -/

section Cubic

/-- **Sufficiency of both reducible shapes** (`K` infinite): a multi-affine `P` with
`HomCubRedNF P` is GA. Project-local. -/
theorem genericAgree_of_homCubRedNF [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : HomCubRedNF P) : GenericAgree (evalP P) := by
  rcases h with ⟨A, b, -, hA7, hA0, hb7, hb, hu, rfl⟩ | ⟨a, κ, l, i, hκ, hl, ha0, -, rfl⟩
  · exact genericAgree_of_homCubRedNF_left hA7 hA0 hb7 hb hu hP
  · exact (genericAgree_linPoly_mul_C_mul_homFace_iff hκ hl i a hP).mpr ha0

/-- **The two normal forms are disjoint** (any field). Project-local. -/
theorem not_homCubNF_and_homCubRedNF {P : MvPolynomial (Fin 8) K} :
    ¬ (HomCubNF P ∧ HomCubRedNF P) := by
  rintro ⟨⟨k, r, hr, -, rfl⟩, h⟩
  exact not_irreducible_of_homCubRedNF h (irreducible_faceCub hr)

/-- **Homogeneous cubic GA forms, the full irreducible case excluded** (`K` algebraically
closed of characteristic `0`): for multi-affine homogeneous cubic `P` not both irreducible and
of full support, GA iff `HomCubNF P ∨ HomCubRedNF P`. Not the `U₀` stratum, not modulo the
declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_iff_homCubic [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 3) (hfull : ¬ (Irreducible P ∧ P.vars = Finset.univ)) :
    GenericAgree (evalP P) ↔ HomCubNF P ∨ HomCubRedNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  constructor
  · intro hG
    by_cases hirr : Irreducible P
    · exact Or.inl ((genericAgree_iff_homCubNF hirr hP hh fun hu ↦ hfull ⟨hirr, hu⟩).mp hG)
    · exact Or.inr (homCubRedNF_of_genericAgree hP hh hirr hG)
  · rintro (h | h)
    · exact ((irreducible_genericAgree_iff_homCubNF hP hh).mpr h).2.1
    · exact genericAgree_of_homCubRedNF hP h

/-- **Trichotomy** (`K` algebraically closed of characteristic `0`): a multi-affine homogeneous
cubic GA form is in `HomCubNF`, in `HomCubRedNF`, or irreducible of full support.
Project-local. -/
theorem homCubic_trichotomy [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 3) (h : GenericAgree (evalP P)) :
    HomCubNF P ∨ HomCubRedNF P ∨ (Irreducible P ∧ P.vars = Finset.univ) := by
  by_cases hfull : Irreducible P ∧ P.vars = Finset.univ
  · exact Or.inr (Or.inr hfull)
  · rcases (genericAgree_iff_homCubic hP hh hfull).mp h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')

/-- **The reducible iff** (`K` algebraically closed of characteristic `0`): a reducible
multi-affine homogeneous cubic is GA iff `HomCubRedNF P`. Project-local. -/
theorem genericAgree_iff_homCubRedNF [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 3) (hred : ¬ Irreducible P) :
    GenericAgree (evalP P) ↔ HomCubRedNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  exact ⟨homCubRedNF_of_genericAgree hP hh hred, genericAgree_of_homCubRedNF hP⟩

end Cubic

/-! ## The ends of the ladder -/

section Ends

private theorem nhci_degree_sfE (S : Finset (Fin 8)) :
    (Multiaffine.squarefreeExponent S).degree = S.card := by
  rw [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Multiaffine.squarefreeExponent_apply, ite_eq_left hv]

/-- **Multi-affine homogeneous forms of degree eight** (any field): `P = c ∏ X_s` with `c` the
coefficient at the full set. Project-local. -/
theorem eq_C_mul_prod_X_of_isHomogeneous_eight {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hh : P.IsHomogeneous 8) :
    P = C (Multiaffine.recover P Finset.univ) * ∏ s : Fin 8, X s := by
  conv_lhs => rw [eq_sum_powerset_of_vars_subset hP (Finset.subset_univ P.vars)]
  rw [Finset.sum_eq_single Finset.univ]
  · intro T _ hT
    have hc : T.card ≠ 8 := fun hc ↦ hT (Finset.card_eq_iff_eq_univ T |>.mp (by simpa using hc))
    have h0 : Multiaffine.recover P T = 0 :=
      hh.coeff_eq_zero (by rw [nhci_degree_sfE]; exact hc)
    rw [h0, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h

/-- **The rung `m = 8` is empty** (`K` infinite). Project-local. -/
theorem not_genericAgree_of_isHomogeneous_eight [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 8) : ¬ GenericAgree (evalP P) := by
  rw [eq_C_mul_prod_X_of_isHomogeneous_eight hP hh]
  exact not_genericAgree_C_mul_prod_X _

/-- **The rungs `m > 8` are empty** (`K` infinite). Project-local. -/
theorem not_genericAgree_of_isHomogeneous_of_lt [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {d : ℕ} (hh : P.IsHomogeneous d) (hd : 8 < d) :
    ¬ GenericAgree (evalP P) := fun h ↦
  ne_zero_of_genericAgree_evalP h
    (eq_zero_of_isHomogeneous_of_card_lt hP hh (Finset.subset_univ _) (by simpa using hd))

/-- **The rung `m = 0` is empty** (`K` infinite). Project-local. -/
theorem not_genericAgree_of_isHomogeneous_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 0) : ¬ GenericAgree (evalP P) := by
  intro h
  have h7 := degreeOf_seven_of_genericAgree hP h
  have hle : P.degreeOf 7 ≤ P.totalDegree := degreeOf_le_totalDegree P 7
  have h0 : P.totalDegree = 0 := by
    by_cases hP0 : P = 0
    · rw [hP0, totalDegree_zero]
    · exact hh.totalDegree hP0
  omega

end Ends

end

end IntegrableSystems.CubeType
