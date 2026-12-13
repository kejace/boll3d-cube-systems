module

public import IntegrableSystems.Classification.CubeTypeU0RawFace
public import IntegrableSystems.Classification.CubeTypeU0RawShape
public import IntegrableSystems.Classification.CubeTypeU0SpanIff

/-!
# Slope reduction, raw case III: assembly and the raw-slope iff

Blueprint chapter `Classification_CubeTypeU0RawCase`.

A *raw slope* is `slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇`.

* `slopePoly_rename_gen_two`, `constPoly_rename_gen_two`, `totalDegree_rename_gen_two`: the
  reversal `ρ = Symmetry.gen 2` commutes with slope, constant part and total degree.
* `rawSlope_one_eq_zero`, `rawSlope_three_eq_zero`: under the standing hypotheses a raw slope has
  `s₁ = s₃ = 0`.
* `genericAgree_iff_of_rawSlope`: the raw-slope iff (the raw case of R2).
* `slopeFour_normalize`: normalising a slope with `s₄ ≠ 0` to `s₄ = 1`.

Scope: the raw supports of R2 only (`s₄ = s₅ = s₆ = 0`). Nothing here classifies `U₀`, N2 or O2,
and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — raw-case assembly -/

section Reversal

/-- Renaming along an injective map commutes with a substitution (the value is renamed). -/
private theorem rc_rename_aeval_update {ρ : Fin 8 → Fin 8} (hρ : Injective ρ) (i : Fin 8)
    (c P : MvPolynomial (Fin 8) K) :
    rename ρ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) (ρ i) (rename ρ c)) (rename ρ P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X, rename_X]
  by_cases hki : k = i
  · subst hki; rw [update_self, update_self]
  · rw [update_of_ne hki, update_of_ne (hρ.ne hki), rename_X]

/-- **The slope commutes with the reversal** `ρ = Symmetry.gen 2` (which fixes `7`).
Project-local bookkeeping for the raw reduction. -/
theorem slopePoly_rename_gen_two (R : MvPolynomial (Fin 8) K) :
    slopePoly (rename (Symmetry.gen 2) R) = rename (Symmetry.gen 2) (slopePoly R) := by
  rw [slopePoly, slopePoly, map_sub, rc_rename_aeval_update (Symmetry.gen 2).injective,
    rc_rename_aeval_update (Symmetry.gen 2).injective, map_one, map_zero]
  rfl

/-- **The constant part commutes with the reversal** `ρ = Symmetry.gen 2`. Project-local
bookkeeping for the raw reduction. -/
theorem constPoly_rename_gen_two (R : MvPolynomial (Fin 8) K) :
    constPoly (rename (Symmetry.gen 2) R) = rename (Symmetry.gen 2) (constPoly R) := by
  rw [constPoly, constPoly, rc_rename_aeval_update (Symmetry.gen 2).injective, map_zero]
  rfl

/-- **The reversal preserves total degree.** Project-local bookkeeping for the raw reduction. -/
theorem totalDegree_rename_gen_two (R : MvPolynomial (Fin 8) K) :
    (rename (Symmetry.gen 2) R).totalDegree = R.totalDegree :=
  totalDegree_renameEquiv (Symmetry.gen 2) R

end Reversal

section Assembly

/-- **`s₁ = 0` for a raw slope**: for irreducible multi-affine `R` of total degree `≤ 2` with
`4, 6 ∈ vars R`, raw slope `s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₇` and generic agreement (infinite
field), `s₁ = 0`. Not a classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem rawSlope_one_eq_zero [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (h4 : (4 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h : GenericAgree (evalP R)) : s₁ = 0 := by
  by_contra h1
  obtain ⟨hs', hMA, hv, hdeg, hirr', hGA⟩ := rawSlope_normalize h1 hs
  have hR' := hMA.mpr hR
  have hd' : (C s₁⁻¹ * R).totalDegree ≤ 2 := hdeg ▸ hd
  have hirr'' := hirr'.mpr hirr
  have h' := hGA.mpr h
  have h4' : (4 : Fin 8) ∈ (C s₁⁻¹ * R).vars := hv ▸ h4
  have h6' : (6 : Fin 8) ∈ (C s₁⁻¹ * R).vars := hv ▸ h6
  exact rawSlope_false_of_faces hirr'' hR' hd' h4' h6' hs' h'
    (rawFace_one hR' hs' h' hirr'' h6') (rawMix_one hR' hs' h' hd' h6')
    (rawMix_two hR' hs' h' hd' h6')

/-- **`s₃ = 0` for a raw slope** (same hypotheses as `rawSlope_one_eq_zero`), by applying it to
the reversal `ρ R`, whose slope swaps `s₁` and `s₃`. Not a classification of `U₀`, N2 or O2, and
not a BHCC result. -/
theorem rawSlope_three_eq_zero [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₇ : K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (h4 : (4 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇)
    (h : GenericAgree (evalP R)) : s₃ = 0 := by
  have hs' : slopePoly (rename (Symmetry.gen 2) R) =
      C s₀ * X 0 + C s₃ * X 1 + C s₂ * X 2 + C s₁ * X 3 + C s₇ := by
    rw [slopePoly_rename_gen_two, hs]
    simp only [map_add, map_mul, rename_C, rename_X]
    have e0 : Symmetry.gen 2 0 = 0 := rfl
    have e1 : Symmetry.gen 2 1 = 3 := rfl
    have e2 : Symmetry.gen 2 2 = 2 := rfl
    have e3 : Symmetry.gen 2 3 = 1 := rfl
    rw [e0, e1, e2, e3]
    ring
  exact rawSlope_one_eq_zero (irreducible_rename_gen_two hirr) (polyMA_rename_gen_two hR)
    ((totalDegree_rename_gen_two R).symm ▸ hd) ((mem_vars_rename_gen_two_iff R 4).mpr h6)
    ((mem_vars_rename_gen_two_iff R 6).mpr h4) hs' (genericAgree_rename_gen_two h)

/-- **`U₀` in total degree `≤ 2` with a raw slope.** For irreducible multi-affine `R` of total
degree `≤ 2` with full support and raw slope `s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₇`: generic
agreement iff `s₁ = s₃ = 0` and one of the constant, base (translated Miwa) or edge branches of
`genericAgree_iff_of_slope_mem_span` holds. The raw case of R2 only (`s₄ = s₅ = s₆ = 0`); not a
classification of `U₀`, N2 or O2; not BHCC. -/
theorem genericAgree_iff_of_rawSlope [Infinite K] {R : MvPolynomial (Fin 8) K}
    {s₀ s₁ s₂ s₃ s₇ : K} (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2)
    (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₇) :
    GenericAgree (evalP R) ↔ s₁ = 0 ∧ s₃ = 0 ∧
      ((s₀ = 0 ∧ s₂ = 0 ∧ s₇ ≠ 0 ∧ R.totalDegree ≤ 1 ∧
          RankOne (fun i ↦ R.coeff (Finsupp.single i 1))) ∨
        (s₂ = 0 ∧ s₀ ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ R = u0Transl (s₇ / s₀)
          (C s₀ * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4)) ∨
        (s₂ ≠ 0 ∧ s₀ ≠ 0 ∧ C s₂ * R = u0EdgeQuad s₀ s₂ s₇)) := by
  have h4 : (4 : Fin 8) ∈ R.vars := by rw [hv]; exact Finset.mem_univ _
  have h6 : (6 : Fin 8) ∈ R.vars := by rw [hv]; exact Finset.mem_univ _
  have hspan : s₁ = 0 → s₃ = 0 → slopePoly R = C s₀ * X 0 + C s₂ * X 2 + C s₇ := by
    rintro rfl rfl
    rw [hs, C_0]
    ring
  constructor
  · intro h
    have h1 := rawSlope_one_eq_zero hirr hR hd h4 h6 hs h
    have h3 := rawSlope_three_eq_zero hirr hR hd h4 h6 hs h
    exact ⟨h1, h3, (genericAgree_iff_of_slope_mem_span hirr hR hd hv (hspan h1 h3)).mp h⟩
  · rintro ⟨h1, h3, hr⟩
    exact (genericAgree_iff_of_slope_mem_span hirr hR hd hv (hspan h1 h3)).mpr hr

/-- **Normalising `s₄`** of a slope `s₀ X₀ + s₁ X₁ + s₂ X₂ + s₃ X₃ + s₄ X₄ + s₆ X₆ + s₇` with
`s₄ ≠ 0`: the multiple `C s₄⁻¹ * R` has `s₄ = 1`, and multi-affinity, support, total degree,
irreducibility and generic agreement are unchanged. Project-local (bookkeeping for the
`s₄ ≠ 0` reduction). -/
theorem slopeFour_normalize {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₄ s₆ s₇ : K}
    (h4 : s₄ ≠ 0)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + C s₄ * X 4 +
      C s₆ * X 6 + C s₇) :
    slopePoly (C s₄⁻¹ * R) = C (s₀ / s₄) * X 0 + C (s₁ / s₄) * X 1 + C (s₂ / s₄) * X 2 +
        C (s₃ / s₄) * X 3 + X 4 + C (s₆ / s₄) * X 6 + C (s₇ / s₄) ∧
      (PolyMA (C s₄⁻¹ * R) ↔ PolyMA R) ∧ (C s₄⁻¹ * R).vars = R.vars ∧
      (C s₄⁻¹ * R).totalDegree = R.totalDegree ∧
      (Irreducible (C s₄⁻¹ * R) ↔ Irreducible R) ∧
      (GenericAgree (evalP (C s₄⁻¹ * R)) ↔ GenericAgree (evalP R)) := by
  have hi : s₄⁻¹ ≠ 0 := inv_ne_zero h4
  refine ⟨?_, ?_, vars_C_mul _ hi R, ?_, ?_, ?_⟩
  · rw [slopePoly_C_mul, hs]
    simp only [div_eq_mul_inv, map_mul]
    have hc : C s₄⁻¹ * (C s₄ : MvPolynomial (Fin 8) K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h4, C_1]
    linear_combination (X 4 : MvPolynomial (Fin 8) K) * hc
  · have e : ∀ v, (C s₄⁻¹ * R).degreeOf v = R.degreeOf v := fun v ↦
      degreeOf_C_mul v _ (mem_nonZeroDivisors_of_ne_zero hi)
    exact ⟨fun h v ↦ e v ▸ h v, fun h v ↦ (e v).symm ▸ h v⟩
  · by_cases hR : R = 0
    · rw [hR, mul_zero]
    · rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hi) hR, totalDegree_C, zero_add]
  · exact irreducible_isUnit_mul ((Ne.isUnit hi).map C)
  · have e : evalP (C s₄⁻¹ * R) = fun f ↦ s₄⁻¹ * evalP R f := by
      funext f
      simp [evalP]
    rw [e, Symmetry.genericAgree_smul_iff hi]

end Assembly

end

end IntegrableSystems.CubeType
