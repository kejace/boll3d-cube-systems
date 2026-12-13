module

public import IntegrableSystems.Classification.CubeTypeN2RecipWitness
public import IntegrableSystems.Classification.CubeTypeN2RecipIrred
public import IntegrableSystems.Classification.CubeTypeN2HomRedIff

/-!
# Reciprocity of the homogeneous rungs and the rungs `m = 6, 7`

With `P* = faceRecip univ P`:

* `genericAgree_faceRecip_univ_iff`: for `P` multi-affine, irreducible, of full support over an
  infinite field, `evalP P*` is GA iff `evalP P` is.
* `irreducible_genericAgree_iff_recip`: the irreducible homogeneous GA forms of degree `m ≥ 4`
  are exactly the reciprocals of the irreducible full-support homogeneous GA forms of degree
  `8 - m`.
* `irreducible_genericAgree_sextic_iff` (`K` algebraically closed, characteristic zero): the
  irreducible homogeneous sextic GA forms are the `R*` with `R` a full-support `HomQuadNF` quadric.
* `irreducible_genericAgree_septic_iff` (`K` infinite): the irreducible homogeneous septic GA
  forms are the `(linPoly b)*` with every `b i ≠ 0` and `RankOne b`.
* `genericAgree_iff_homSextic`, `genericAgree_iff_homSeptic` (`K` algebraically closed,
  characteristic zero): all homogeneous multi-affine GA forms of degree 6, resp. 7, are
  `HomRedNF` or the reciprocals above.

Scope (rem:n2hrc_scope): explicit lists of homogeneous multi-affine GA forms in degrees 6 and 7
only. Degrees 3, 4, 5 are only transferred (degree 5 ↔ 3, degree 4 closed under `P ↦ P*`); their
irreducible full-support strata (`U₀`) stay open. These are statements about homogeneous forms,
not a classification of general `Q`, not modulo the declared relation, not about the `U₀` strata,
not N2/O2-complete, and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Finset MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — reciprocity of the homogeneous rungs -/

section HomRecip

/-- **Reciprocity of GA**: for `P` multi-affine, irreducible, of full support over an infinite
field, `evalP (faceRecip univ P)` is GA iff `evalP P` is. Project-local; not a classification. -/
theorem genericAgree_faceRecip_univ_iff [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hirr : Irreducible P) (hv : P.vars = Finset.univ) :
    GenericAgree (evalP (faceRecip Finset.univ P)) ↔ GenericAgree (evalP P) := by
  refine ⟨fun h ↦ ?_, genericAgree_faceRecip_univ hP hirr hv⟩
  have h' := genericAgree_faceRecip_univ (polyMA_faceRecip univ P)
    (irreducible_faceRecip_univ hP hirr hv) (vars_faceRecip_univ hP hirr hv) h
  rwa [faceRecip_faceRecip hP (subset_univ _)] at h'

/-- **Irreducible homogeneous GA forms of degree `m ≥ 4` are reciprocals** of the irreducible
full-support homogeneous GA forms of degree `8 - m`. Project-local; not modulo the declared
relation, not N2/O2, not BHCC. -/
theorem irreducible_genericAgree_iff_recip [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {m : ℕ} (hh : P.IsHomogeneous m) (hm : 4 ≤ m) :
    (Irreducible P ∧ GenericAgree (evalP P)) ↔ ∃ R : MvPolynomial (Fin 8) K, PolyMA R ∧
      R.IsHomogeneous (8 - m) ∧ Irreducible R ∧ R.vars = Finset.univ ∧
      GenericAgree (evalP R) ∧ P = faceRecip Finset.univ R := by
  constructor
  · rintro ⟨hirr, hG⟩
    have hv := vars_eq_univ_of_irreducible_genericAgree hirr hP hh hm hG
    refine ⟨faceRecip univ P, polyMA_faceRecip univ P, isHomogeneous_faceRecip_univ hP hh,
      irreducible_faceRecip_univ hP hirr hv, vars_faceRecip_univ hP hirr hv,
      genericAgree_faceRecip_univ hP hirr hv hG, (faceRecip_faceRecip hP (subset_univ _)).symm⟩
  · rintro ⟨R, hR, -, hRirr, hRv, hRG, rfl⟩
    exact ⟨irreducible_faceRecip_univ hR hRirr hRv, genericAgree_faceRecip_univ hR hRirr hRv hRG⟩

/-- **The irreducible rung `m = 6`**: over `K` algebraically closed of characteristic zero, the
irreducible homogeneous sextic GA forms are the reciprocals of the full-support `HomQuadNF`
quadrics. Project-local; not modulo the declared relation, not N2/O2, not BHCC. -/
theorem irreducible_genericAgree_sextic_iff [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 6) :
    (Irreducible P ∧ GenericAgree (evalP P)) ↔ ∃ R : MvPolynomial (Fin 8) K, PolyMA R ∧
      R.IsHomogeneous 2 ∧ HomQuadNF R ∧ R.vars = Finset.univ ∧
      P = faceRecip Finset.univ R := by
  have : Infinite K := IsAlgClosed.instInfinite
  rw [irreducible_genericAgree_iff_recip hP hh (by norm_num)]
  constructor
  · rintro ⟨R, hR, hRh, hRirr, hRv, hRG, rfl⟩
    exact ⟨R, hR, hRh, (irreducible_genericAgree_iff_homQuadNF hR hRh).mp ⟨hRirr, hRG⟩, hRv, rfl⟩
  · rintro ⟨R, hR, hRh, hNF, hRv, rfl⟩
    obtain ⟨hRirr, hRG⟩ := (irreducible_genericAgree_iff_homQuadNF hR hRh).mpr hNF
    exact ⟨R, hR, hRh, hRirr, hRv, hRG, rfl⟩

private theorem nhrc_degreeOf_linPoly_pos {a : Fin 8 → K} {s : Fin 8} (hs : a s ≠ 0) :
    1 ≤ (linPoly a).degreeOf s := by
  have hm : Finsupp.single s 1 ∈ (linPoly a).support := by
    rw [mem_support_iff, coeff_linPoly]; exact hs
  simpa using monomial_le_degreeOf s hm

private theorem nhrc_coeff_linPoly_of_ne {a : Fin 8 → K} {m : Fin 8 →₀ ℕ}
    (hm : ∀ s, m ≠ Finsupp.single s 1) : (linPoly a).coeff m = 0 := by
  simp only [linPoly, coeff_sum, coeff_C_mul, coeff_X]
  exact Finset.sum_eq_zero fun s _ ↦ by
    have : ¬ Finsupp.single s 1 = m := fun h ↦ hm s h.symm
    simp [this]

private theorem nhrc_degreeOf_linPoly_eq_zero {a : Fin 8 → K} {s : Fin 8} (hs : a s = 0) :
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
    exact absurd (nhrc_coeff_linPoly_of_ne h1) hm

/-- The variables of `linPoly a` are the indices of its nonzero coefficients. -/
private theorem nhrc_mem_vars_linPoly (a : Fin 8 → K) (s : Fin 8) :
    s ∈ (linPoly a).vars ↔ a s ≠ 0 := by
  rw [mem_vars_iff_degreeOf_ne_zero]
  constructor
  · intro h hs; exact h (nhrc_degreeOf_linPoly_eq_zero hs)
  · intro hs; have := nhrc_degreeOf_linPoly_pos hs; omega

private theorem nhrc_vars_linPoly_eq_univ_iff (a : Fin 8 → K) :
    (linPoly a).vars = Finset.univ ↔ ∀ i, a i ≠ 0 := by
  rw [Finset.eq_univ_iff_forall]
  exact forall_congr' fun i ↦ nhrc_mem_vars_linPoly a i

private theorem nhrc_isHomogeneous_linPoly (a : Fin 8 → K) : (linPoly a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X (a s) s

private theorem nhrc_polyMA_linPoly (a : Fin 8 → K) : PolyMA (linPoly a) := fun v ↦
  (degreeOf_le_totalDegree _ v).trans (nhrc_isHomogeneous_linPoly a).totalDegree_le

private theorem nhrc_linPoly_ne_zero {a : Fin 8 → K} (ha : a ≠ 0) : linPoly a ≠ 0 := by
  intro h
  apply ha
  funext s
  rw [← coeff_linPoly a s, h]
  simp

private theorem nhrc_not_isUnit_of_totalDegree_ne_zero {F : MvPolynomial (Fin 8) K}
    (h : F.totalDegree ≠ 0) : ¬ IsUnit F := by
  intro hu
  obtain ⟨r, -, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  exact h (totalDegree_C r)

private theorem nhrc_isUnit_of_totalDegree_eq_zero {H : MvPolynomial (Fin 8) K} (hH0 : H ≠ 0)
    (hd : H.totalDegree = 0) : IsUnit H := by
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  rw [hd]
  refine (Ne.isUnit fun hc ↦ hH0 ?_).map C
  rw [hd, hc, C_0]

/-- A nonzero linear form `linPoly a` is irreducible. -/
private theorem nhrc_irreducible_linPoly {a : Fin 8 → K} (ha : a ≠ 0) :
    Irreducible (linPoly a) := by
  have hd : (linPoly a).totalDegree = 1 :=
    (nhrc_isHomogeneous_linPoly a).totalDegree (nhrc_linPoly_ne_zero ha)
  refine ⟨nhrc_not_isUnit_of_totalDegree_ne_zero (by omega), fun F G hFG ↦ ?_⟩
  have hF0 : F ≠ 0 := by rintro rfl; exact nhrc_linPoly_ne_zero ha (by rw [hFG, zero_mul])
  have hG0 : G ≠ 0 := by rintro rfl; exact nhrc_linPoly_ne_zero ha (by rw [hFG, mul_zero])
  have hsum := totalDegree_mul_of_isDomain hF0 hG0
  rw [← hFG, hd] at hsum
  rcases Nat.eq_zero_or_pos F.totalDegree with h | h
  · exact Or.inl (nhrc_isUnit_of_totalDegree_eq_zero hF0 h)
  · exact Or.inr (nhrc_isUnit_of_totalDegree_eq_zero hG0 (by omega))

/-- **The irreducible rung `m = 7`**: over an infinite field, the irreducible homogeneous septic
GA forms are the reciprocals `(linPoly b)*` with every `b i ≠ 0` and `RankOne b`. Project-local;
not modulo the declared relation, not N2/O2, not BHCC. -/
theorem irreducible_genericAgree_septic_iff [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 7) :
    (Irreducible P ∧ GenericAgree (evalP P)) ↔ ∃ b : Fin 8 → K, (∀ i, b i ≠ 0) ∧ RankOne b ∧
      P = faceRecip Finset.univ (linPoly b) := by
  rw [irreducible_genericAgree_iff_recip hP hh (by norm_num)]
  constructor
  · rintro ⟨R, -, hRh, -, hRv, hRG, rfl⟩
    have hRh1 : R.IsHomogeneous 1 := hRh
    rw [eq_linPoly_of_isHomogeneous_one hRh1] at hRv hRG ⊢
    rw [evalP_linPoly, genericAgree_linear_iff] at hRG
    exact ⟨_, (nhrc_vars_linPoly_eq_univ_iff _).mp hRv, hRG.2, rfl⟩
  · rintro ⟨b, hb, hR1, rfl⟩
    have hb0 : b ≠ 0 := fun h ↦ hb 0 (by rw [h, Pi.zero_apply])
    refine ⟨linPoly b, nhrc_polyMA_linPoly b, nhrc_isHomogeneous_linPoly b,
      nhrc_irreducible_linPoly hb0, (nhrc_vars_linPoly_eq_univ_iff b).mpr hb, ?_, rfl⟩
    rw [evalP_linPoly, genericAgree_linear_iff]
    exact ⟨hb 7, hR1⟩

/-- **All homogeneous sextic GA forms** (`K` algebraically closed of characteristic zero): the
reducible-or-not-full-support normal forms `HomRedNF 6` and the reciprocals of full-support
`HomQuadNF` quadrics. Project-local; not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_iff_homSextic [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 6) :
    GenericAgree (evalP P) ↔ HomRedNF 6 P ∨ ∃ R : MvPolynomial (Fin 8) K, PolyMA R ∧
      R.IsHomogeneous 2 ∧ HomQuadNF R ∧ R.vars = Finset.univ ∧
      P = faceRecip Finset.univ R := by
  constructor
  · intro hG
    by_cases hfull : Irreducible P ∧ P.vars = Finset.univ
    · exact Or.inr ((irreducible_genericAgree_sextic_iff hP hh).mp ⟨hfull.1, hG⟩)
    · exact Or.inl ((genericAgree_iff_homRedNF hP hh hfull).mp hG)
  · rintro (h | h)
    · exact genericAgree_of_homRedNF hP h
    · exact ((irreducible_genericAgree_sextic_iff hP hh).mpr h).2

/-- **All homogeneous septic GA forms** (`K` algebraically closed of characteristic zero): the
normal forms `HomRedNF 7` and the reciprocals `(linPoly b)*` with every `b i ≠ 0` and
`RankOne b`. Project-local; not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_iff_homSeptic [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 7) :
    GenericAgree (evalP P) ↔ HomRedNF 7 P ∨ ∃ b : Fin 8 → K, (∀ i, b i ≠ 0) ∧ RankOne b ∧
      P = faceRecip Finset.univ (linPoly b) := by
  have : Infinite K := IsAlgClosed.instInfinite
  constructor
  · intro hG
    by_cases hfull : Irreducible P ∧ P.vars = Finset.univ
    · exact Or.inr ((irreducible_genericAgree_septic_iff hP hh).mp ⟨hfull.1, hG⟩)
    · exact Or.inl ((genericAgree_iff_homRedNF hP hh hfull).mp hG)
  · rintro (h | h)
    · exact genericAgree_of_homRedNF hP h
    · exact ((irreducible_genericAgree_septic_iff hP hh).mpr h).2

end HomRecip

end IntegrableSystems.CubeType
