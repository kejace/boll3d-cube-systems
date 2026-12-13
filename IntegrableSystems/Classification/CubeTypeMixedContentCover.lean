module

public import IntegrableSystems.Classification.CubeTypeN2SquareCover

/-!
# The mixed content cover (O2M-C): factor step and the mirror obstruction

Blueprint node `thm:o2m_reducible_cover`; notes `docs/conjectures/o2-mixed-content-cover.md`.

* `MixedContentNF`, `genericAgree_iff_mixedContentNF`: over an algebraically closed field of
  characteristic `0`, a multi-affine `P` of **any degrees** that is not both irreducible and of
  full support has generic agreement iff `P = A * R` with nonzero content `A` free of `X₇` and
  disjoint from `R`, `R` irreducible on a principal support `U_u`, `u ≠ 0`, in the kernel normal
  form of its stratum (`SqOneNF`, `MidNF`, `SqThreeNF`, `EdgeForm`, `VertexForm`), and an
  eight-slope-regular datum for `P` (the content guard, still implicit). No homogeneity is used:
  this is the degree-free N2 cover `genericAgree_iff_strata_squares` with the full-support branch
  excluded.
* `mirOne`, `mirTwo`, `mirThree`, `not_genericAgree_mirOne` (etc.): the **mirror obstruction**
  for every square kernel, any degree: if `R` lives on the square `U_u` (`u = 1, 2, 3`), then
  `c · mir_u(R) · R` has no eight-slope-regular datum, hence no generic agreement. This is the
  necessity half of the face guard "`A` is not a scalar multiple of the mirror of `R`"; for the
  face pairings and cubic faces it was known (`MixedPairContent`, `MixedCubContent`).

Not claimed: the sufficiency half of the face guard for general square kernels, the explicit edge
and vertex guards beyond the existing linear cases, anything modulo the declared relation, O2,
BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedContentCover

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The factor step in any degree -/

/-- **Mixed content normal form**: content times an irreducible kernel on a principal support
`U_u` with `u ≠ 0`, in the normal form of its stratum, with a regular datum (the implicit
content guard). The `u = 0` slot of `strataForm` is `False`. -/
def MixedContentNF (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (u : Fin 8) (A R : MvPolynomial (Fin 8) K), u ≠ 0 ∧ P = A * R ∧ A ≠ 0 ∧
    (7 : Fin 8) ∉ A.vars ∧ (∀ s ∈ R.vars, s ∉ A.vars) ∧ Irreducible R ∧ PolyMA R ∧
    R.vars = principalSupport u ∧ strataForm (fun _ ↦ False) SqOneNF MidNF SqThreeNF u R ∧
    ∃ v : Initial K, v.EightSlopeRegular (evalP P)

private theorem strataForm_congr {N N' : MvPolynomial (Fin 8) K → Prop} {u : Fin 8}
    (hu : u ≠ 0) (R : MvPolynomial (Fin 8) K) :
    strataForm N SqOneNF MidNF SqThreeNF u R ↔ strataForm N' SqOneNF MidNF SqThreeNF u R := by
  fin_cases u
  · exact absurd rfl hu
  all_goals exact Iff.rfl

/-- A polynomial of degree zero in every variable is a constant. -/
private theorem eq_C_of_degreeOf_eq_zero {A : MvPolynomial (Fin 8) K}
    (h : ∀ v, A.degreeOf v = 0) : A = C (A.coeff 0) := by
  rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_eq_zero_iff]
  intro m hm x
  have := monomial_le_degreeOf x hm
  rw [h x] at this
  omega

/-- **Factor step, any degree** (`K` algebraically closed of characteristic `0`, `P`
multi-affine, not irreducible of full support): generic agreement iff the mixed content normal
form. Composition of `genericAgree_iff_strata_squares` with the exclusion of `u = 0`. -/
theorem genericAgree_iff_mixedContentNF [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hred : ¬ (Irreducible P ∧ P.vars = Finset.univ)) :
    GenericAgree (evalP P) ↔ MixedContentNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  constructor
  · intro h
    have hP0 := ne_zero_of_genericAgree_evalP h
    obtain ⟨u, A, R, rfl, hA7, hRi, hRv, hform, hreg⟩ :=
      (genericAgree_iff_strata_squares hP).mp h
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hP0
    have hR0 : R ≠ 0 := hRi.ne_zero
    have hdeg : ∀ v, A.degreeOf v + R.degreeOf v ≤ 1 := fun v ↦ by
      rw [← degreeOf_mul_eq hA0 hR0]; exact hP v
    have hdis : ∀ s ∈ R.vars, s ∉ A.vars := fun s hs hsA ↦ by
      have h1 := mem_vars_iff_degreeOf_ne_zero.mp hs
      have h2 := mem_vars_iff_degreeOf_ne_zero.mp hsA
      have := hdeg s
      omega
    have hu : u ≠ 0 := by
      rintro rfl
      apply hred
      have hAd : ∀ v, A.degreeOf v = 0 := fun v ↦ by
        by_contra hv
        exact hdis v (by rw [hRv]; exact Finset.mem_univ v)
          (mem_vars_iff_degreeOf_ne_zero.mpr hv)
      have eA := eq_C_of_degreeOf_eq_zero hAd
      have hc : A.coeff 0 ≠ 0 := fun hc ↦ hA0 (by rw [eA, hc, C_0])
      rw [eA]
      exact ⟨(irreducible_isUnit_mul ((Ne.isUnit hc).map C)).mpr hRi, by
        rw [vars_C_mul _ hc, hRv]; rfl⟩
    refine ⟨u, A, R, hu, rfl, hA0, fun h7 ↦ (mem_vars_iff_degreeOf_ne_zero.mp h7) hA7, hdis,
      hRi, fun v ↦ by have := hdeg v; omega, hRv, (strataForm_congr hu R).mp hform, hreg⟩
  · rintro ⟨u, A, R, hu, rfl, -, hA7, -, hRi, -, hRv, hform, hreg⟩
    refine (genericAgree_iff_strata_squares hP).mpr ⟨u, A, R, rfl, ?_, hRi, hRv,
      (strataForm_congr hu R).mp hform, hreg⟩
    by_contra h7
    exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h7)

/-! ## The mirror obstruction for square kernels, any degree -/

private theorem eval_congr_vars {A : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun s hs _ ↦ by simpa using h s hs) rfl

/-- **The mirror step on one pair of faces.** Let `Q = c · rename σ R · R`, with `σ` sending no
variable of `R` to `7`. If on a regular lower face `L` the solved datum of `R` is reproduced on
the face `U` through `σ` (so the content `rename σ R` of `U` is `R` at the solved point of `L`),
then the slope of `Q` on `U` vanishes. -/
theorem slope_eq_zero_of_mirror {R : MvPolynomial (Fin 8) K} {σ : Fin 8 → Fin 8} {c : K}
    (hPMA : PolyMA (C c * rename σ R * R)) (hσ : ∀ s ∈ R.vars, σ s ≠ 7) {L U : Fin 8 → K}
    (hU : ∀ s ∈ R.vars,
      U (σ s) = update L 7 (solve (evalP (C c * rename σ R * R)) L) s)
    (hL : slope (evalP (C c * rename σ R * R)) L ≠ 0) :
    slope (evalP (C c * rename σ R * R)) U = 0 := by
  set Q := evalP (C c * rename σ R * R) with hQdef
  have hQ : ∀ f, Q f = c * eval (f ∘ σ) R * eval f R := fun f ↦ by
    simp [hQdef, evalP, eval_rename]
  have hupd : ∀ (f : Fin 8 → K) (y : K), eval (update f 7 y ∘ σ) R = eval (f ∘ σ) R :=
    fun f y ↦ eval_congr_vars fun s hs ↦ by simp [update_of_ne (hσ s hs)]
  set s0 := solve Q L
  have hsol : Q (update L 7 s0) = 0 := (solve_spec (multiAffine_evalP hPMA) L hL s0).mpr rfl
  have hslL : slope Q L =
      c * eval (L ∘ σ) R * (eval (update L 7 1) R - eval (update L 7 0) R) := by
    rw [slope, hQ, hQ, hupd, hupd]; ring
  have ha : c * eval (L ∘ σ) R ≠ 0 := fun ha ↦ hL (by rw [hslL, ha, zero_mul])
  have hm0 : eval (update L 7 s0) R = 0 := by
    rw [hQ, hupd] at hsol
    exact (mul_eq_zero.mp hsol).resolve_left ha
  have hm : eval (U ∘ σ) R = 0 := by
    rw [← hm0]; exact eval_congr_vars fun s hs ↦ hU s hs
  rw [slope, hQ, hQ, hupd, hupd, hm]; ring

private theorem not_genericAgree_of_no_regular [Infinite K] {Q : (Fin 8 → K) → K}
    (h : ∀ v : Initial K, ¬ v.EightSlopeRegular Q) : ¬ GenericAgree Q := by
  rintro ⟨g, hg, hreg⟩
  apply hg
  apply MvPolynomial.funext
  intro z
  by_contra hz
  exact h _ (hreg z (by simpa using hz)).1

/-- Mirror map of the square `{1, 4, 5, 7}`: the involution `1 ↔ 0`, `4 ↔ 2`, `5 ↔ 3`, `7 ↔ 6`. -/
def mirOneMap : Fin 8 → Fin 8 := ![1, 0, 4, 5, 2, 3, 7, 6]

/-- Mirror map of the square `{2, 4, 6, 7}`: the involution `2 ↔ 0`, `4 ↔ 1`, `6 ↔ 3`, `7 ↔ 5`. -/
def mirTwoMap : Fin 8 → Fin 8 := ![2, 4, 0, 6, 1, 7, 3, 5]

/-- Mirror map of the square `{3, 5, 6, 7}`: the involution `3 ↔ 0`, `5 ↔ 1`, `6 ↔ 2`, `7 ↔ 4`. -/
def mirThreeMap : Fin 8 → Fin 8 := ![3, 5, 6, 0, 7, 1, 2, 4]

/-- **Mirror obstruction on `{1, 4, 5, 7}`** (any infinite field, any degree): `c · mir₁(R) · R`
has no generic agreement. Upper face `1` against lower face `134`. -/
theorem not_genericAgree_mirOne [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : R.vars ⊆ {1, 4, 5, 7}) (c : K) (hPMA : PolyMA (C c * rename mirOneMap R * R)) :
    ¬ GenericAgree (evalP (C c * rename mirOneMap R * R)) := by
  refine not_genericAgree_of_no_regular fun v hv ↦ ?_
  have hσ : ∀ s ∈ R.vars, mirOneMap s ≠ 7 := fun s hs ↦ by
    have := hR hs; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> decide
  refine hv.2.2.2.2.1 (slope_eq_zero_of_mirror hPMA hσ (fun s hs ↦ ?_) hv.2.2.1)
  have := hR hs; simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- **Mirror obstruction on `{2, 4, 6, 7}`**: upper face `2` against lower face `124`. -/
theorem not_genericAgree_mirTwo [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : R.vars ⊆ {2, 4, 6, 7}) (c : K) (hPMA : PolyMA (C c * rename mirTwoMap R * R)) :
    ¬ GenericAgree (evalP (C c * rename mirTwoMap R * R)) := by
  refine not_genericAgree_of_no_regular fun v hv ↦ ?_
  have hσ : ∀ s ∈ R.vars, mirTwoMap s ≠ 7 := fun s hs ↦ by
    have := hR hs; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> decide
  refine hv.2.2.2.2.2.1 (slope_eq_zero_of_mirror hPMA hσ (fun s hs ↦ ?_) hv.2.1)
  have := hR hs; simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- **Mirror obstruction on `{3, 5, 6, 7}`**: upper face `3` against lower face `123`. -/
theorem not_genericAgree_mirThree [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : R.vars ⊆ {3, 5, 6, 7}) (c : K) (hPMA : PolyMA (C c * rename mirThreeMap R * R)) :
    ¬ GenericAgree (evalP (C c * rename mirThreeMap R * R)) := by
  refine not_genericAgree_of_no_regular fun v hv ↦ ?_
  have hσ : ∀ s ∈ R.vars, mirThreeMap s ≠ 7 := fun s hs ↦ by
    have := hR hs; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> decide
  refine hv.2.2.2.2.2.2.1 (slope_eq_zero_of_mirror hPMA hσ (fun s hs ↦ ?_) hv.1)
  have := hR hs; simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl <;> rfl

end

end IntegrableSystems.CubeType.MixedContentCover
