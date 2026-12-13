module

public import IntegrableSystems.Classification.CubeTypeN2Cover
public import IntegrableSystems.Classification.CubeTypeN2T1Close
public import IntegrableSystems.Classification.CubeTypeN2MiddleConverse

/-!
# The N2 cover with the support and middle-stratum obligations discharged

The conditional cover `genericAgree_iff_strata` takes `N2OpenObligations` (support, and the
classification of the strata `u ∈ {0, 1, 2, 3}`) as a hypothesis.

* `n2OpenObligations_of_strata`, `genericAgree_iff_strata_of_strata`: over an infinite field the
  support field is a theorem (`vars_eq_principalSupport_of_genericAgree`), so only the strata
  classification `N2StrataObligations` remains as a hypothesis.
* `n2StrataObligations_of_outer`, `genericAgree_iff_strata_of_outer`: over an algebraically
  closed field the middle stratum `u = 2` is classified by `MidNF` (`genericAgree_iff_midNF`),
  so only the outer obligations `N2OuterObligations` (`u = 0, 1, 3`) remain.

Scope: the hypotheses `u = 0, 1, 3` are open; this is a conditional cover, not an N2
classification. Forward test only; not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — N2 cover discharge -/

section Discharge

variable (N₀ N₁ N₂ N₃ : MvPolynomial (Fin 8) K → Prop)

/-- **Strata obligations** (a hypothesis, not a theorem): the `classify` field of
`N2OpenObligations`, the classification of the strata `u ∈ {0, 1, 2, 3}` by `N₀, …, N₃`. -/
def N2StrataObligations : Prop :=
  ∀ u : Fin 8, u.val ≤ 3 → ∀ R : MvPolynomial (Fin 8) K, Irreducible R → PolyMA R →
    R.vars = principalSupport u → (GenericAgree (evalP R) ↔ strataForm N₀ N₁ N₂ N₃ u R)

/-- **Outer obligations** (a hypothesis, not a theorem): the classification of the full-support
stratum `u = 0` by `N₀` and of the outer squares `u = 1, 3` by `N₁`, `N₃`. These are open. -/
def N2OuterObligations : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, Irreducible R → PolyMA R →
    (R.vars = principalSupport 0 → (GenericAgree (evalP R) ↔ N₀ R)) ∧
    (R.vars = principalSupport 1 → (GenericAgree (evalP R) ↔ N₁ R)) ∧
    (R.vars = principalSupport 3 → (GenericAgree (evalP R) ↔ N₃ R))

variable {N₀ N₁ N₂ N₃}

/-- **Support discharged**: over an infinite field the strata obligations give the full
`N2OpenObligations` (the support field is `vars_eq_principalSupport_of_genericAgree`). -/
theorem n2OpenObligations_of_strata [Infinite K] (h : N2StrataObligations N₀ N₁ N₂ N₃) :
    N2OpenObligations N₀ N₁ N₂ N₃ where
  support _R hirr hR _ hG := vars_eq_principalSupport_of_genericAgree hirr hR hG
  classify := h

/-- **N2 cover under the strata obligations alone** (infinite `K`): the conclusion of
`genericAgree_iff_strata` with the support hypothesis removed. Conditional on the open strata
classifications; not an N2 classification. -/
theorem genericAgree_iff_strata_of_strata [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (h : N2StrataObligations N₀ N₁ N₂ N₃) :
    GenericAgree (evalP P) ↔
      ∃ (u : Fin 8) (A R : MvPolynomial (Fin 8) K), P = A * R ∧ A.degreeOf 7 = 0 ∧
        Irreducible R ∧ R.vars = principalSupport u ∧ strataForm N₀ N₁ N₂ N₃ u R ∧
        ∃ v : Initial K, v.EightSlopeRegular (evalP P) :=
  genericAgree_iff_strata hP (n2OpenObligations_of_strata h)

/-- **Middle stratum discharged**: over an algebraically closed field the outer obligations
give the strata obligations with `N₂ = MidNF` (`genericAgree_iff_midNF`). -/
theorem n2StrataObligations_of_outer [IsAlgClosed K] (h : N2OuterObligations N₀ N₁ N₃) :
    N2StrataObligations N₀ N₁ MidNF N₃ := by
  intro u hu R hirr hR hv
  obtain ⟨h0, h1, h3⟩ := h R hirr hR
  fin_cases u
  · exact h0 hv
  · exact h1 hv
  · exact genericAgree_iff_midNF hirr hR hv
  · exact h3 hv
  all_goals simp at hu

/-- **N2 cover under the outer obligations alone** (algebraically closed `K`): support and the
middle stratum are discharged; the remaining hypotheses `u = 0, 1, 3` are open. Conditional;
not an N2 classification. -/
theorem genericAgree_iff_strata_of_outer [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (h : N2OuterObligations N₀ N₁ N₃) :
    GenericAgree (evalP P) ↔
      ∃ (u : Fin 8) (A R : MvPolynomial (Fin 8) K), P = A * R ∧ A.degreeOf 7 = 0 ∧
        Irreducible R ∧ R.vars = principalSupport u ∧ strataForm N₀ N₁ MidNF N₃ u R ∧
        ∃ v : Initial K, v.EightSlopeRegular (evalP P) :=
  haveI : Infinite K := IsAlgClosed.instInfinite
  genericAgree_iff_strata_of_strata hP (n2StrataObligations_of_outer h)

end Discharge

end IntegrableSystems.CubeType
