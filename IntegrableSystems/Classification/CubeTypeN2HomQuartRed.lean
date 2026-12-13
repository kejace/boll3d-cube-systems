module

public import IntegrableSystems.Classification.CubeTypeN2ProdPairGen
public import IntegrableSystems.Classification.CubeTypeN2HomCubicIff

/-!
# Reducible homogeneous quartic forms: the three shapes

Blueprint chapter `Classification_CubeTypeN2HomQuartRed`.

* `isHomogeneous_of_mul_one_three`, `isHomogeneous_of_mul_two_two` (any field): the factors of
  a homogeneous quartic of degrees `(1, 3)` and `(2, 2)` are homogeneous.
* `exists_factor_of_not_irreducible_quartic` (any field): a reducible multi-affine homogeneous
  quartic with `deg₇ = 1` is `A * linPoly b` (`A` a nonzero cubic free of `X₇`, `b₇ ≠ 0`),
  `A * Q` (`A` a nonzero quadratic free of `X₇`, `Q` an irreducible multi-affine quadratic with
  `deg₇ Q = 1`), or `linPoly a * R` (`a ≠ 0`, `a₇ = 0`, `R` an irreducible multi-affine cubic
  with `deg₇ R = 1`).
* `HomQuartRedNF`: the three reducible shapes (content times rank-one linear factor; content
  off the face times a scaled face pairing, the content not a multiple of `compPair`; linear
  factor times a cubic face form `HomCubNF`, vanishing on its support).
* `genericAgree_mul_C_mul_homFace_iff_compPair` (`K` infinite): `A * (C κ * homFace l i)` is GA
  iff `A` is not a multiple of the mirror pairing.
* `homQuartRedNF_of_genericAgree` (`K` algebraically closed of characteristic `0`): a reducible
  multi-affine homogeneous quartic GA form satisfies `HomQuartRedNF`; the Miwa and edge
  quadrics are excluded since they use every slot.
* `not_irreducible_of_homQuartRedNF` (any field): the three shapes are reducible.
* `vars_eq_univ_of_irreducible_genericAgree` (`K` infinite): an irreducible multi-affine
  homogeneous GA form of degree `m ≥ 4` has full support.

Scope: over `K̄` of characteristic `0`, every reducible multi-affine homogeneous quartic GA form
is in `HomQuartRedNF`. Shapes (i) and (ii) are GA under multi-affinity of the product over any
infinite field (`genericAgree_of_homCubRedNF_left`, which allows a content of any degree, and
`genericAgree_mul_C_mul_homFace_iff_compPair`); sufficiency of shape (iii) is in
`CubeTypeN2ProdCubGen` (not imported here), and the iff for reducible quartics is not stated
here. Irreducible GA forms of degree `≥ 4` have full support, i.e. lie in the `U₀` stratum,
which is not classified here (not `U₀` in degree four). Not proved here: any statement modulo
the declared relation, N2/O2-completeness, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — reducible homogeneous quartics -/

section Factors

private theorem nhqr_hc_of_isHomogeneous {H : MvPolynomial (Fin 8) K} {n : ℕ}
    (hH : H.IsHomogeneous n) (k : ℕ) :
    homogeneousComponent k H = if k = n then H else 0 :=
  homogeneousComponent_of_mem hH

private theorem nhqr_hc_mul (k : ℕ) {F G : MvPolynomial (Fin 8) K} {i j : ℕ}
    (hF : F.IsHomogeneous i) (hG : G.IsHomogeneous j) :
    homogeneousComponent k (F * G) = if k = i + j then F * G else 0 :=
  nhqr_hc_of_isHomogeneous (hF.mul hG) k

/-- **Factors of a homogeneous quartic, degrees `(1, 3)`**: if `F` has total degree one, `G`
total degree three and `F * G` is homogeneous of degree four, then `F` and `G` are homogeneous.
Project-local (Mathlib has no "factors of homogeneous polynomials are homogeneous"). -/
theorem isHomogeneous_of_mul_one_three {F G : MvPolynomial (Fin 8) K} (hF : F.totalDegree = 1)
    (hG : G.totalDegree = 3) (h : (F * G).IsHomogeneous 4) :
    F.IsHomogeneous 1 ∧ G.IsHomogeneous 3 := by
  set F0 := homogeneousComponent 0 F
  set F1 := homogeneousComponent 1 F
  set G0 := homogeneousComponent 0 G
  set G1 := homogeneousComponent 1 G
  set G2 := homogeneousComponent 2 G
  set G3 := homogeneousComponent 3 G
  have hF0 : F0.IsHomogeneous 0 := homogeneousComponent_isHomogeneous 0 F
  have hF1 : F1.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 F
  have hG0 : G0.IsHomogeneous 0 := homogeneousComponent_isHomogeneous 0 G
  have hG1 : G1.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 G
  have hG2 : G2.IsHomogeneous 2 := homogeneousComponent_isHomogeneous 2 G
  have hG3 : G3.IsHomogeneous 3 := homogeneousComponent_isHomogeneous 3 G
  have eF : F = F0 + F1 := by
    conv_lhs => rw [← sum_homogeneousComponent F, hF]
    simp [Finset.sum_range_succ, F0, F1]
  have eG : G = G0 + G1 + G2 + G3 := by
    conv_lhs => rw [← sum_homogeneousComponent G, hG]
    simp [Finset.sum_range_succ, G0, G1, G2, G3]
  have eFG : F * G = F0 * G0 + F0 * G1 + F0 * G2 + F0 * G3 + F1 * G0 + F1 * G1 + F1 * G2 +
      F1 * G3 := by
    rw [eF, eG]; ring
  have hc : ∀ k, k ≠ 4 → homogeneousComponent k (F * G) = 0 := fun k hk ↦ by
    rw [nhqr_hc_of_isHomogeneous h k]; simp [hk]
  have comp : ∀ k, homogeneousComponent k (F * G) =
      (if k = 0 then F0 * G0 else 0) + (if k = 1 then F0 * G1 else 0) +
      (if k = 2 then F0 * G2 else 0) + (if k = 3 then F0 * G3 else 0) +
      (if k = 1 then F1 * G0 else 0) + (if k = 2 then F1 * G1 else 0) +
      (if k = 3 then F1 * G2 else 0) + (if k = 4 then F1 * G3 else 0) := fun k ↦ by
    rw [eFG]
    simp only [map_add, nhqr_hc_mul k hF0 hG0, nhqr_hc_mul k hF0 hG1, nhqr_hc_mul k hF0 hG2,
      nhqr_hc_mul k hF0 hG3, nhqr_hc_mul k hF1 hG0, nhqr_hc_mul k hF1 hG1,
      nhqr_hc_mul k hF1 hG2, nhqr_hc_mul k hF1 hG3]
  have c0 : F0 * G0 = 0 := by simpa using (comp 0).symm.trans (hc 0 (by norm_num))
  have c1 : F0 * G1 + F1 * G0 = 0 := by simpa using (comp 1).symm.trans (hc 1 (by norm_num))
  have c2 : F0 * G2 + F1 * G1 = 0 := by simpa using (comp 2).symm.trans (hc 2 (by norm_num))
  have c3 : F0 * G3 + F1 * G2 = 0 := by simpa using (comp 3).symm.trans (hc 3 (by norm_num))
  have hF1ne : F1 ≠ 0 := by
    intro h1
    have : F.totalDegree ≤ 0 := by rw [eF, h1, add_zero]; exact hF0.totalDegree_le
    omega
  have hG3ne : G3 ≠ 0 := by
    intro h3
    have : G.totalDegree ≤ 2 := by
      rw [eG, h3, add_zero]
      refine (totalDegree_add _ _).trans (max_le ?_ hG2.totalDegree_le)
      refine (totalDegree_add _ _).trans (max_le ?_ (hG1.totalDegree_le.trans (by norm_num)))
      exact hG0.totalDegree_le.trans (Nat.zero_le _)
    omega
  have hF0z : F0 = 0 := by
    by_contra hne
    have g0 : G0 = 0 := (mul_eq_zero.mp c0).resolve_left hne
    rw [g0, mul_zero, add_zero] at c1
    have g1 : G1 = 0 := (mul_eq_zero.mp c1).resolve_left hne
    rw [g1, mul_zero, add_zero] at c2
    have g2 : G2 = 0 := (mul_eq_zero.mp c2).resolve_left hne
    rw [g2, mul_zero, add_zero] at c3
    exact hG3ne ((mul_eq_zero.mp c3).resolve_left hne)
  rw [hF0z, zero_mul, zero_add] at c1 c2 c3
  have g0 : G0 = 0 := (mul_eq_zero.mp c1).resolve_left hF1ne
  have g1 : G1 = 0 := (mul_eq_zero.mp c2).resolve_left hF1ne
  have g2 : G2 = 0 := (mul_eq_zero.mp c3).resolve_left hF1ne
  refine ⟨?_, ?_⟩
  · rw [eF, hF0z, zero_add]; exact hF1
  · rw [eG, g0, g1, g2, zero_add, zero_add, zero_add]; exact hG3

/-- **Factors of a homogeneous quartic, degrees `(2, 2)`**: if `F` and `G` have total degree two
and `F * G` is homogeneous of degree four, then both are homogeneous of degree two.
Project-local (Mathlib has no "factors of homogeneous polynomials are homogeneous"). -/
theorem isHomogeneous_of_mul_two_two {F G : MvPolynomial (Fin 8) K} (hF : F.totalDegree = 2)
    (hG : G.totalDegree = 2) (h : (F * G).IsHomogeneous 4) :
    F.IsHomogeneous 2 ∧ G.IsHomogeneous 2 := by
  set F0 := homogeneousComponent 0 F
  set F1 := homogeneousComponent 1 F
  set F2 := homogeneousComponent 2 F
  set G0 := homogeneousComponent 0 G
  set G1 := homogeneousComponent 1 G
  set G2 := homogeneousComponent 2 G
  have hF0 : F0.IsHomogeneous 0 := homogeneousComponent_isHomogeneous 0 F
  have hF1 : F1.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 F
  have hF2 : F2.IsHomogeneous 2 := homogeneousComponent_isHomogeneous 2 F
  have hG0 : G0.IsHomogeneous 0 := homogeneousComponent_isHomogeneous 0 G
  have hG1 : G1.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 G
  have hG2 : G2.IsHomogeneous 2 := homogeneousComponent_isHomogeneous 2 G
  have eF : F = F0 + F1 + F2 := by
    conv_lhs => rw [← sum_homogeneousComponent F, hF]
    simp [Finset.sum_range_succ, F0, F1, F2]
  have eG : G = G0 + G1 + G2 := by
    conv_lhs => rw [← sum_homogeneousComponent G, hG]
    simp [Finset.sum_range_succ, G0, G1, G2]
  have eFG : F * G = F0 * G0 + F0 * G1 + F0 * G2 + F1 * G0 + F1 * G1 + F1 * G2 + F2 * G0 +
      F2 * G1 + F2 * G2 := by
    rw [eF, eG]; ring
  have hc : ∀ k, k ≠ 4 → homogeneousComponent k (F * G) = 0 := fun k hk ↦ by
    rw [nhqr_hc_of_isHomogeneous h k]; simp [hk]
  have comp : ∀ k, homogeneousComponent k (F * G) =
      (if k = 0 then F0 * G0 else 0) + (if k = 1 then F0 * G1 else 0) +
      (if k = 2 then F0 * G2 else 0) + (if k = 1 then F1 * G0 else 0) +
      (if k = 2 then F1 * G1 else 0) + (if k = 3 then F1 * G2 else 0) +
      (if k = 2 then F2 * G0 else 0) + (if k = 3 then F2 * G1 else 0) +
      (if k = 4 then F2 * G2 else 0) := fun k ↦ by
    rw [eFG]
    simp only [map_add, nhqr_hc_mul k hF0 hG0, nhqr_hc_mul k hF0 hG1, nhqr_hc_mul k hF0 hG2,
      nhqr_hc_mul k hF1 hG0, nhqr_hc_mul k hF1 hG1, nhqr_hc_mul k hF1 hG2,
      nhqr_hc_mul k hF2 hG0, nhqr_hc_mul k hF2 hG1, nhqr_hc_mul k hF2 hG2]
  have c0 : F0 * G0 = 0 := by simpa using (comp 0).symm.trans (hc 0 (by norm_num))
  have c1 : F0 * G1 + F1 * G0 = 0 := by simpa using (comp 1).symm.trans (hc 1 (by norm_num))
  have c2 : F0 * G2 + F1 * G1 + F2 * G0 = 0 := by
    simpa using (comp 2).symm.trans (hc 2 (by norm_num))
  have c3 : F1 * G2 + F2 * G1 = 0 := by simpa using (comp 3).symm.trans (hc 3 (by norm_num))
  have top : ∀ {H : MvPolynomial (Fin 8) K}, H.totalDegree = 2 →
      H = homogeneousComponent 0 H + homogeneousComponent 1 H + homogeneousComponent 2 H →
      homogeneousComponent 2 H ≠ 0 := fun {H} hH eH h2 ↦ by
    have : H.totalDegree ≤ 1 := by
      rw [eH, h2, add_zero]
      refine (totalDegree_add _ _).trans (max_le ?_
        (homogeneousComponent_isHomogeneous 1 H).totalDegree_le)
      exact (homogeneousComponent_isHomogeneous 0 H).totalDegree_le.trans (Nat.zero_le _)
    omega
  have hF2ne : F2 ≠ 0 := top hF eF
  have hG2ne : G2 ≠ 0 := top hG eG
  have hF0z : F0 = 0 := by
    by_contra hne
    have g0 : G0 = 0 := (mul_eq_zero.mp c0).resolve_left hne
    rw [g0, mul_zero, add_zero] at c1 c2
    have g1 : G1 = 0 := (mul_eq_zero.mp c1).resolve_left hne
    rw [g1, mul_zero, add_zero] at c2
    exact hG2ne ((mul_eq_zero.mp c2).resolve_left hne)
  rw [hF0z, zero_mul, zero_add] at c1 c2
  have hG0z : G0 = 0 := by
    by_contra hne
    have f1 : F1 = 0 := (mul_eq_zero.mp c1).resolve_right hne
    rw [f1, zero_mul, zero_add] at c2
    exact hF2ne ((mul_eq_zero.mp c2).resolve_right hne)
  rw [hG0z, mul_zero, add_zero] at c2
  have h11 : F1 = 0 ∧ G1 = 0 := by
    rcases mul_eq_zero.mp c2 with f1 | g1
    · rw [f1, zero_mul, zero_add] at c3
      exact ⟨f1, (mul_eq_zero.mp c3).resolve_left hF2ne⟩
    · rw [g1, mul_zero, add_zero] at c3
      exact ⟨(mul_eq_zero.mp c3).resolve_right hG2ne, g1⟩
  refine ⟨?_, ?_⟩
  · rw [eF, hF0z, h11.1, zero_add, zero_add]; exact hF2
  · rw [eG, hG0z, h11.2, zero_add, zero_add]; exact hG2

end Factors

/-! ## Splitting a reducible quartic -/

section Split

private theorem nhqr_degreeOf_linPoly_pos {a : Fin 8 → K} {s : Fin 8} (hs : a s ≠ 0) :
    1 ≤ (linPoly a).degreeOf s := by
  have hm : Finsupp.single s 1 ∈ (linPoly a).support := by
    rw [mem_support_iff, coeff_linPoly]; exact hs
  simpa using monomial_le_degreeOf s hm

private theorem nhqr_coeff_linPoly_of_ne {a : Fin 8 → K} {m : Fin 8 →₀ ℕ}
    (hm : ∀ s, m ≠ Finsupp.single s 1) : (linPoly a).coeff m = 0 := by
  simp only [linPoly, coeff_sum, coeff_C_mul, coeff_X]
  exact Finset.sum_eq_zero fun s _ ↦ by
    have : ¬ Finsupp.single s 1 = m := fun h ↦ hm s h.symm
    simp [this]

private theorem nhqr_degreeOf_linPoly_eq_zero {a : Fin 8 → K} {s : Fin 8} (hs : a s = 0) :
    (linPoly a).degreeOf s = 0 := by
  refine Nat.le_zero.mp (degreeOf_le_iff.mpr fun m hm ↦ ?_)
  rw [mem_support_iff] at hm
  by_cases h1 : ∃ t, m = Finsupp.single t 1
  · obtain ⟨t, rfl⟩ := h1
    rw [coeff_linPoly] at hm
    by_cases hts : t = s
    · subst hts; exact absurd hs hm
    · rw [Finsupp.single_eq_of_ne (Ne.symm hts)]
  · push Not at h1
    exact absurd (nhqr_coeff_linPoly_of_ne h1) hm

private theorem nhqr_eq_zero_of_degreeOf_linPoly {a : Fin 8 → K} {s : Fin 8}
    (hs : (linPoly a).degreeOf s = 0) : a s = 0 := by
  by_contra h
  have := nhqr_degreeOf_linPoly_pos h
  omega

private theorem nhqr_isHomogeneous_linPoly (a : Fin 8 → K) : (linPoly a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X (a s) s

private theorem nhqr_linPoly_ne_zero {a : Fin 8 → K} (ha : a ≠ 0) : linPoly a ≠ 0 := by
  intro h
  apply ha
  funext s
  rw [← coeff_linPoly a s, h]
  simp

private theorem nhqr_not_isUnit_of_totalDegree_ne_zero {F : MvPolynomial (Fin 8) K}
    (h : F.totalDegree ≠ 0) : ¬ IsUnit F := by
  intro hu
  obtain ⟨r, -, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  exact h (totalDegree_C r)

private theorem nhqr_totalDegree_ne_zero {H : MvPolynomial (Fin 8) K} (hH0 : H ≠ 0)
    (hHu : ¬ IsUnit H) : H.totalDegree ≠ 0 := by
  intro hd
  apply hHu
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  rw [hd]
  refine (Ne.isUnit fun hc ↦ hH0 ?_).map C
  rw [hd, hc, C_0]

private theorem nhqr_notMem_vars {P : MvPolynomial (Fin 8) K} {s : Fin 8}
    (h : P.degreeOf s = 0) : s ∉ P.vars := fun hs ↦
  (mem_vars_iff_degreeOf_ne_zero.mp hs) h

private theorem nhqr_degreeOf_eq_zero {P : MvPolynomial (Fin 8) K} {s : Fin 8}
    (h : s ∉ P.vars) : P.degreeOf s = 0 := by
  by_contra hne
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr hne)

/-- The three alternatives of the split (private abbreviation). -/
private def nhqr_Split (P : MvPolynomial (Fin 8) K) : Prop :=
  (∃ (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K), b 7 ≠ 0 ∧ A.IsHomogeneous 3 ∧ A ≠ 0 ∧
      (7 : Fin 8) ∉ A.vars ∧ P = A * linPoly b) ∨
    (∃ A Q : MvPolynomial (Fin 8) K, A.IsHomogeneous 2 ∧ A ≠ 0 ∧ (7 : Fin 8) ∉ A.vars ∧
      Irreducible Q ∧ PolyMA Q ∧ Q.IsHomogeneous 2 ∧ Q.degreeOf 7 = 1 ∧ P = A * Q) ∨
    (∃ (a : Fin 8 → K) (R : MvPolynomial (Fin 8) K), a ≠ 0 ∧ a 7 = 0 ∧ Irreducible R ∧
      PolyMA R ∧ R.IsHomogeneous 3 ∧ R.degreeOf 7 = 1 ∧ P = linPoly a * R)

/-- The `(2, 2)` case with `X₇` in the second factor. -/
private theorem nhqr_split_two_two {F G : MvPolynomial (Fin 8) K} (hP : PolyMA (F * G))
    (hF0 : F ≠ 0) (hG0 : G ≠ 0) (hFh : F.IsHomogeneous 2) (hGh : G.IsHomogeneous 2)
    (hF7 : F.degreeOf 7 = 0) (hG7 : G.degreeOf 7 = 1) : nhqr_Split (F * G) := by
  have hGMA : PolyMA G := polyMA_right_of_mul hF0 hG0 hP
  by_cases hGi : Irreducible G
  · exact Or.inr (Or.inl ⟨F, G, hFh, hF0, nhqr_notMem_vars hF7, hGi, hGMA, hGh, hG7, rfl⟩)
  · obtain ⟨c, d, hc7, hd7, -, hcd⟩ :=
      exists_linPoly_mul_of_not_irreducible hGMA hGh hG0 hG7 hGi
    have hc0 : linPoly c ≠ 0 := by rintro hc; exact hG0 (by rw [hcd, hc, zero_mul])
    refine Or.inl ⟨F * linPoly c, d, hd7, hFh.mul (nhqr_isHomogeneous_linPoly c),
      mul_ne_zero hF0 hc0, nhqr_notMem_vars ?_, by rw [hcd, mul_assoc]⟩
    rw [degreeOf_mul_eq hF0 hc0, hF7, zero_add]
    exact nhqr_degreeOf_linPoly_eq_zero hc7

/-- **Splitting a reducible quartic**: a multi-affine, homogeneous quartic, non-irreducible `P`
with `deg₇ P = 1` is `A * linPoly b` (`A` a nonzero cubic free of `X₇`, `b₇ ≠ 0`), `A * Q`
(`A` a nonzero quadratic free of `X₇`, `Q` an irreducible multi-affine homogeneous quadratic
with `deg₇ Q = 1`), or `linPoly a * R` (`a ≠ 0`, `a₇ = 0`, `R` an irreducible multi-affine
homogeneous cubic with `deg₇ R = 1`) (any field). Project-local. -/
theorem exists_factor_of_not_irreducible_quartic {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hh : P.IsHomogeneous 4) (hP0 : P ≠ 0) (h7 : P.degreeOf 7 = 1) (hred : ¬ Irreducible P) :
    (∃ (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K), b 7 ≠ 0 ∧ A.IsHomogeneous 3 ∧ A ≠ 0 ∧
        (7 : Fin 8) ∉ A.vars ∧ P = A * linPoly b) ∨
      (∃ A Q : MvPolynomial (Fin 8) K, A.IsHomogeneous 2 ∧ A ≠ 0 ∧ (7 : Fin 8) ∉ A.vars ∧
        Irreducible Q ∧ PolyMA Q ∧ Q.IsHomogeneous 2 ∧ Q.degreeOf 7 = 1 ∧ P = A * Q) ∨
      (∃ (a : Fin 8 → K) (R : MvPolynomial (Fin 8) K), a ≠ 0 ∧ a 7 = 0 ∧ Irreducible R ∧
        PolyMA R ∧ R.IsHomogeneous 3 ∧ R.degreeOf 7 = 1 ∧ P = linPoly a * R) := by
  show nhqr_Split P
  have hdeg : P.totalDegree = 4 := hh.totalDegree hP0
  have hPu : ¬ IsUnit P := nhqr_not_isUnit_of_totalDegree_ne_zero (F := P) (by omega)
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨F₀, G₀, hFG₀, hFu₀, hGu₀⟩ := hred hPu
  have hF₀0 : F₀ ≠ 0 := by rintro rfl; exact hP0 (by rw [hFG₀, zero_mul])
  have hG₀0 : G₀ ≠ 0 := by rintro rfl; exact hP0 (by rw [hFG₀, mul_zero])
  have hsum₀ := totalDegree_mul_of_isDomain hF₀0 hG₀0
  have hF₀' := nhqr_totalDegree_ne_zero hF₀0 hFu₀
  have hG₀' := nhqr_totalDegree_ne_zero hG₀0 hGu₀
  -- normalise to `totalDegree F ≤ 2`
  obtain ⟨F, G, rfl, hF0, hG0, hF1, hF2, hFG⟩ : ∃ F G : MvPolynomial (Fin 8) K, P = F * G ∧
      F ≠ 0 ∧ G ≠ 0 ∧ 1 ≤ F.totalDegree ∧ F.totalDegree ≤ 2 ∧
      F.totalDegree + G.totalDegree = 4 := by
    rw [← hFG₀] at hsum₀
    rcases Nat.lt_or_ge F₀.totalDegree 3 with hlt | hge
    · exact ⟨F₀, G₀, hFG₀, hF₀0, hG₀0, by omega, by omega, by omega⟩
    · exact ⟨G₀, F₀, by rw [hFG₀, mul_comm], hG₀0, hF₀0, by omega, by omega, by omega⟩
  have h7s : F.degreeOf 7 + G.degreeOf 7 = 1 := by rw [← degreeOf_mul_eq hF0 hG0]; exact h7
  rcases Nat.eq_or_lt_of_le hF1 with hF1' | hF2'
  · -- degrees `(1, 3)`
    obtain ⟨hFh, hGh⟩ := isHomogeneous_of_mul_one_three hF1'.symm (by omega) hh
    set f : Fin 8 → K := fun s ↦ F.coeff (Finsupp.single s 1)
    have eF : F = linPoly f := eq_linPoly_of_isHomogeneous_one hFh
    have hGMA : PolyMA G := polyMA_right_of_mul hF0 hG0 hP
    have hf0 : f ≠ 0 := by
      rintro hf
      apply hF0
      rw [eF, hf]
      simp [linPoly]
    rcases Nat.eq_zero_or_pos (F.degreeOf 7) with hF7 | hF7
    · have hf7 : f 7 = 0 := nhqr_eq_zero_of_degreeOf_linPoly (by rw [← eF]; exact hF7)
      have hG7 : G.degreeOf 7 = 1 := by omega
      by_cases hGi : Irreducible G
      · exact Or.inr (Or.inr ⟨f, G, hf0, hf7, hGi, hGMA, hGh, hG7, by rw [← eF]⟩)
      · rcases exists_factor_of_not_irreducible_cubic hGMA hGh hG0 hG7 hGi with
          ⟨A', b, hb7, hA'h, hA'0, hA'7, hG⟩ | ⟨a', Q, ha'0, ha'7, hQi, hQMA, hQh, hQ7, hG⟩
        · refine Or.inl ⟨F * A', b, hb7, hFh.mul hA'h, mul_ne_zero hF0 hA'0,
            nhqr_notMem_vars ?_, by rw [hG, mul_assoc]⟩
          rw [degreeOf_mul_eq hF0 hA'0, hF7, nhqr_degreeOf_eq_zero hA'7]
        · have hL0 := nhqr_linPoly_ne_zero ha'0
          refine Or.inr (Or.inl ⟨F * linPoly a', Q, hFh.mul (nhqr_isHomogeneous_linPoly a'),
            mul_ne_zero hF0 hL0, nhqr_notMem_vars ?_, hQi, hQMA, hQh, hQ7,
            by rw [hG, mul_assoc]⟩)
          rw [degreeOf_mul_eq hF0 hL0, hF7, nhqr_degreeOf_linPoly_eq_zero ha'7]
    · have hf7 : f 7 ≠ 0 := by
        intro h0
        have := nhqr_degreeOf_linPoly_eq_zero h0
        rw [← eF] at this
        omega
      have hG7 : G.degreeOf 7 = 0 := by omega
      exact Or.inl ⟨G, f, hf7, hGh, hG0, nhqr_notMem_vars hG7, by rw [mul_comm, ← eF]⟩
  · -- degrees `(2, 2)`
    obtain ⟨hFh, hGh⟩ := isHomogeneous_of_mul_two_two (by omega) (by omega) hh
    rcases Nat.eq_zero_or_pos (F.degreeOf 7) with hF7 | hF7
    · exact nhqr_split_two_two hP hF0 hG0 hFh hGh hF7 (by omega)
    · have := nhqr_split_two_two (F := G) (G := F) (by rw [mul_comm]; exact hP) hG0 hF0 hGh hFh
        (by omega) (by omega)
      rwa [mul_comm] at this

end Split

/-! ## The shape theorem -/

section Shape

/-- **The three reducible shapes**: (i) a nonzero cubic content `A` free of `X₇` times a
rank-one linear factor `linPoly b` with the four upper face polynomials nonzero; (ii) a
quadratic content `A` off the face times a nonzero multiple of a face pairing, `A` not a
multiple of the mirror pairing; (iii) a linear factor `linPoly a` vanishing on the support of a
cubic face form `R`, times `R`. Syntactic; project-local. -/
def HomQuartRedNF (P : MvPolynomial (Fin 8) K) : Prop :=
  (∃ (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K), A.IsHomogeneous 3 ∧ (7 : Fin 8) ∉ A.vars ∧
      A ≠ 0 ∧ b 7 ≠ 0 ∧ RankOne b ∧ (∀ u, prodUpper A b u ≠ 0) ∧ P = A * linPoly b) ∨
    (∃ (A : MvPolynomial (Fin 8) K) (κ l : K) (i : Fin 9), κ ≠ 0 ∧ l ≠ 0 ∧ A.IsHomogeneous 2 ∧
      (∀ s ∈ (homFace l i).vars, s ∉ A.vars) ∧ (∀ c : K, A ≠ C c * compPair l i) ∧
      P = A * (C κ * homFace l i)) ∨
    (∃ (a : Fin 8 → K) (R : MvPolynomial (Fin 8) K), a ≠ 0 ∧ HomCubNF R ∧
      (∀ s ∈ R.vars, a s = 0) ∧ P = linPoly a * R)

private theorem nhqr_C_mul_homFace_ne_zero {κ l : K} (hκ : κ ≠ 0) (hl : l ≠ 0) (i : Fin 9) :
    C κ * homFace l i ≠ 0 :=
  mul_ne_zero (by rwa [Ne, C_eq_zero]) (irreducible_homFace hl i).ne_zero

/-- **The face-pairing criterion with a scale** (`K` infinite, `κ, l ≠ 0`, `A` homogeneous and
off the face, the product multi-affine): `A * (C κ * homFace l i)` is GA iff `A` is not a
multiple of the mirror pairing `compPair l i`. Project-local. -/
theorem genericAgree_mul_C_mul_homFace_iff_compPair [Infinite K] {κ l : K} (hκ : κ ≠ 0)
    (hl : l ≠ 0) (i : Fin 9) {A : MvPolynomial (Fin 8) K} {d : ℕ} (hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (homFace l i).vars, s ∉ A.vars) (hMA : PolyMA (A * (C κ * homFace l i))) :
    GenericAgree (evalP (A * (C κ * homFace l i))) ↔ ∀ c : K, A ≠ C c * compPair l i := by
  rw [genericAgree_mul_C_mul_homFace_iff hκ hl i hh hA hMA]
  have hQ0 := nhqr_C_mul_homFace_ne_zero hκ hl i
  constructor
  · rintro ⟨hA0, hU⟩
    exact (pairUpperGen_ne_zero_iff hl i (polyMA_left_of_mul hA0 hQ0 hMA) hA).mp hU
  · intro h
    have hA0 : A ≠ 0 := by simpa using h 0
    exact ⟨hA0, (pairUpperGen_ne_zero_iff hl i (polyMA_left_of_mul hA0 hQ0 hMA) hA).mpr h⟩

private theorem nhqr_exists_degreeOf_pos {A : MvPolynomial (Fin 8) K} {n : ℕ}
    (hA : A.IsHomogeneous n) (hn : n ≠ 0) (hA0 : A ≠ 0) : ∃ s, 1 ≤ A.degreeOf s := by
  obtain ⟨m, hm⟩ : A.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hA0)
  have hd := hA (mem_support_iff.mp hm)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hd
    exact hn hd.symm
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨s, (Nat.one_le_iff_ne_zero.mpr hs).trans (monomial_le_degreeOf s hm)⟩

/-- **Shape of reducible homogeneous quartic GA forms** (`K` algebraically closed of
characteristic `0`; `P` multi-affine, homogeneous of degree `4`, not irreducible): generic
agreement implies `HomQuartRedNF P`. Not the full-support irreducible quartics, not modulo the
declared relation, not N2/O2, not BHCC. -/
theorem homQuartRedNF_of_genericAgree [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 4)
    (hred : ¬ Irreducible P) (h : GenericAgree (evalP P)) : HomQuartRedNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hP0 := ne_zero_of_genericAgree_evalP h
  have h7 := degreeOf_seven_of_genericAgree hP h
  rcases exists_factor_of_not_irreducible_quartic hP hh hP0 h7 hred with
    ⟨A, b, hb7, hAh, hA0, hA7, rfl⟩ | ⟨A, Q, hAh, hA0, hA7, hQi, hQMA, hQh, hQ7, rfl⟩ |
      ⟨a, R, ha0, ha7, hRi, hRMA, hRh, hR7, rfl⟩
  · obtain ⟨-, hb, -, hu⟩ := (genericAgree_mul_linPoly_iff hA7 b hP).mp h
    exact Or.inl ⟨A, b, hAh, hA7, hA0, hb7, hb, hu, rfl⟩
  · have hQ0 : Q ≠ 0 := hQi.ne_zero
    have hGA := h
    have key : evalP (A * Q) = fun f ↦ evalP A f * evalP Q f := evalP_mul A Q
    have hG7 : ∀ f y, evalP A (update f 7 y) = evalP A f := fun f y ↦
      eval_update_of_notMem_vars hA7 f y
    have hAR : MultiAffine fun f ↦ evalP A f * evalP Q f := key ▸ multiAffine_evalP hP
    rw [key] at h
    have hQg := ((genericAgree_mul_iff hG7 (multiAffine_evalP hQMA) hAR).mp h).1
    obtain ⟨s, hs⟩ := nhqr_exists_degreeOf_pos hAh two_ne_zero hA0
    obtain ⟨κ, hκ, ⟨c, d, hc, hd, rfl⟩ | ⟨c, d, hc, hd, rfl⟩ | ⟨l, hl, i, rfl⟩⟩ :=
      (irreducible_genericAgree_iff_homQuadNF hQMA hQh).mp ⟨hQi, hQg⟩
    · exfalso
      have := degreeOf_eq_zero_of_mul hA0 hQ0 hP (s := s) (by
        rw [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hκ)]
        exact one_le_degreeOf_u0MiwaPoly hc hd s)
      omega
    · exfalso
      have := degreeOf_eq_zero_of_mul hA0 hQ0 hP (s := s) (by
        rw [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hκ)]
        exact one_le_degreeOf_u0EdgeQuad hc hd s)
      omega
    · have hAf : ∀ t ∈ (homFace l i).vars, t ∉ A.vars := fun t ht ↦ by
        apply nhqr_notMem_vars
        apply degreeOf_eq_zero_of_mul hA0 hQ0 hP
        rw [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hκ)]
        exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp ht)
      exact Or.inr (Or.inl ⟨A, κ, l, i, hκ, hl, hAh, hAf,
        (genericAgree_mul_C_mul_homFace_iff_compPair hκ hl i hAh hAf hP).mp hGA, rfl⟩)
  · have hL0 := nhqr_linPoly_ne_zero ha0
    have hR0 : R ≠ 0 := hRi.ne_zero
    have key : evalP (linPoly a * R) = fun f ↦ linear a f * evalP R f := by
      rw [evalP_mul, evalP_linPoly]
    have hG7 : ∀ f y, linear a (update f 7 y) = linear a f := by
      intro f y
      simp [linear, update, ha7]
    have hAR : MultiAffine fun f ↦ linear a f * evalP R f := key ▸ multiAffine_evalP hP
    rw [key] at h
    have hRg := ((genericAgree_mul_iff hG7 (multiAffine_evalP hRMA) hAR).mp h).1
    obtain ⟨s, hs⟩ : ∃ s, a s ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ha0 (funext hc)
    have hRs : s ∉ R.vars := nhqr_notMem_vars
      (degreeOf_eq_zero_of_mul hR0 hL0 (by rw [mul_comm]; exact hP)
        (nhqr_degreeOf_linPoly_pos hs))
    have hu : R.vars ≠ Finset.univ := fun hu ↦ hRs (hu ▸ Finset.mem_univ s)
    refine Or.inr (Or.inr ⟨a, R, ha0, (genericAgree_iff_homCubNF hRi hRMA hRh hu).mp hRg,
      fun t ht ↦ ?_, rfl⟩)
    apply nhqr_eq_zero_of_degreeOf_linPoly
    apply degreeOf_eq_zero_of_mul hL0 hR0 hP
    exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp ht)

end Shape

/-! ## Reducibility of the shapes; full support of irreducible forms -/

section Irred

/-- **The three shapes are reducible** (any field). Project-local. -/
theorem not_irreducible_of_homQuartRedNF {P : MvPolynomial (Fin 8) K} (h : HomQuartRedNF P) :
    ¬ Irreducible P := by
  intro hP
  have hlin : ∀ {a : Fin 8 → K}, a ≠ 0 → ¬ IsUnit (linPoly a) := fun ha ↦
    nhqr_not_isUnit_of_totalDegree_ne_zero (by
      rw [(nhqr_isHomogeneous_linPoly _).totalDegree (nhqr_linPoly_ne_zero ha)]; norm_num)
  rcases h with ⟨A, b, hAh, -, hA0, hb7, -, -, rfl⟩ | ⟨A, κ, l, i, -, hl, hAh, -, hc, rfl⟩ |
      ⟨a, R, ha0, ⟨k, r, hr, -, rfl⟩, -, rfl⟩
  · have hb0 : b ≠ 0 := fun h ↦ hb7 (by rw [h]; rfl)
    rcases hP.isUnit_or_isUnit rfl with hu | hu
    · exact nhqr_not_isUnit_of_totalDegree_ne_zero (by rw [hAh.totalDegree hA0]; norm_num) hu
    · exact hlin hb0 hu
  · have hA0 : A ≠ 0 := by simpa using hc 0
    rcases hP.isUnit_or_isUnit rfl with hu | hu
    · exact nhqr_not_isUnit_of_totalDegree_ne_zero (by rw [hAh.totalDegree hA0]; norm_num) hu
    · exact (irreducible_homFace hl i).not_isUnit (isUnit_of_mul_isUnit_right hu)
  · rcases hP.isUnit_or_isUnit rfl with hu | hu
    · exact hlin ha0 hu
    · exact (irreducible_faceCub hr).not_isUnit hu

private theorem nhqr_degree_sfE (S : Finset (Fin 8)) :
    (Multiaffine.squarefreeExponent S).degree = S.card := by
  rw [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Multiaffine.squarefreeExponent_apply, ite_eq_left hv]

/-- A multi-affine homogeneous quartic on four slots is a monomial, hence reducible. -/
private theorem nhqr_not_irreducible_of_card_four {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hh : P.IsHomogeneous 4) {U : Finset (Fin 8)} (hv : P.vars ⊆ U) (hU : U.card = 4) :
    ¬ Irreducible P := by
  intro hirr
  have eP : P = C (Multiaffine.recover P U) * ∏ v ∈ U, X v := by
    conv_lhs => rw [eq_sum_powerset_of_vars_subset hP hv]
    rw [Finset.sum_eq_single U]
    · intro T hT hTU
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hT, hTU⟩)
      have h0 : Multiaffine.recover P T = 0 :=
        hh.coeff_eq_zero (by rw [nhqr_degree_sfE]; omega)
      rw [h0, map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h
  obtain ⟨e, he⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  set c := Multiaffine.recover P U
  have eP' : P = X e * (C c * ∏ v ∈ U.erase e, X v) := by
    rw [eP, ← Finset.mul_prod_erase U (fun v ↦ (X v : MvPolynomial (Fin 8) K)) he]; ring
  have hR0 : C c * ∏ v ∈ U.erase e, X v ≠ 0 := by
    intro h0
    exact hirr.ne_zero (by rw [eP', h0, mul_zero])
  have hRh : (C c * ∏ v ∈ U.erase e, (X v : MvPolynomial (Fin 8) K)).IsHomogeneous
      (0 + ∑ v ∈ U.erase e, 1) :=
    (isHomogeneous_C _ c).mul (IsHomogeneous.prod _ _ _ fun v _ ↦ isHomogeneous_X K v)
  have hcard : 0 + ∑ v ∈ U.erase e, 1 = 3 := by
    rw [zero_add, ← Finset.card_eq_sum_ones, Finset.card_erase_of_mem he, hU]
  rw [hcard] at hRh
  rcases hirr.isUnit_or_isUnit eP' with hu | hu
  · exact nhqr_not_isUnit_of_totalDegree_ne_zero (by rw [totalDegree_X]; norm_num) hu
  · exact nhqr_not_isUnit_of_totalDegree_ne_zero (by rw [hRh.totalDegree hR0]; norm_num) hu

/-- **Irreducible homogeneous GA forms of degree at least four have full support** (`K`
infinite): an irreducible multi-affine homogeneous `P` of degree `m ≥ 4` with `evalP P` GA has
`vars P = univ`. They form the `U₀` stratum, not classified here. Project-local. -/
theorem vars_eq_univ_of_irreducible_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hP : PolyMA P) {m : ℕ} (hh : P.IsHomogeneous m) (hm : 4 ≤ m)
    (hG : GenericAgree (evalP P)) : P.vars = Finset.univ := by
  obtain ⟨u, hu⟩ := vars_eq_principalSupport_of_genericAgree hirr hP hG
  have small : ∀ U : Finset (Fin 8), P.vars = U → U.card = 4 → P.vars = Finset.univ :=
    fun U hU hc ↦ by
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · exact (nhqr_not_irreducible_of_card_four hP hh hU.le hc hirr).elim
      · exact (hirr.ne_zero (eq_zero_of_isHomogeneous_of_card_lt hP hh hU.le
          (by omega))).elim
  fin_cases u
  · exact hu
  · exact small _ hu rfl
  · exact small _ hu rfl
  · exact small _ hu rfl
  all_goals exact (hirr.ne_zero
    (eq_zero_of_isHomogeneous_of_card_lt hP hh hu.le (by
      refine lt_of_lt_of_le ?_ hm; decide))).elim

end Irred

end

end IntegrableSystems.CubeType
