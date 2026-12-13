module

public import IntegrableSystems.Classification.CubeTypeMixedEdgeGuard

/-!
# O2M-C with explicit guards on the squares and the vertex

Notes `docs/conjectures/o2-mixed-content-cover.md`.

`genericAgree_iff_guardedNF`: over an algebraically closed field of characteristic `0`, a
multi-affine `P` (any degrees) that is not both irreducible and of full support is GA iff
`P = A * R` with `A` free of `X₇` and of the variables of `R`, `R` an irreducible kernel on a
principal support `U_u`, `u ≠ 0`, in the normal form of its stratum, and the kernel guard:

* `u = 1, 2, 3` (squares): `A` is not a scalar multiple of the mirror `rename mir_u R`;
* `u = 7` (vertex `l X₇ + m`): `A(X₀, …, X₃, t, t, t) ≠ 0`, `t = -m/l`;
* `u = 4, 5, 6` (Möbius edges `a X_e X₇ + b X₇ + c X_e + d`): the four cleared collision
  residues `edgeRes` are nonzero (on paper: `A` outside the collision ideals).

Not claimed: the declared quotient, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedContentGuard

open Function Finset MvPolynomial
open MixedContentCover MixedSquareGuard MixedEdgeGuard

noncomputable section

variable {K : Type*} [Field K]

/-- The explicit kernel guard of the stratum `u`. -/
def KernelGuard (u : Fin 8) (A R : MvPolynomial (Fin 8) K) : Prop :=
  if u = 1 then ∀ c : K, A ≠ C c * rename mirOneMap R
  else if u = 2 then ∀ c : K, A ≠ C c * rename mirTwoMap R
  else if u = 3 then ∀ c : K, A ≠ C c * rename mirThreeMap R
  else if u = 4 then ∃ a b c d : K, a * d - b * c ≠ 0 ∧
    R = C a * X 4 * X 7 + C b * X 7 + C c * X 4 + C d ∧
    ∀ i, edgeRes a b c d 5 6 (fTFour i 5) (fTFour i 6) A ≠ 0
  else if u = 5 then ∃ a b c d : K, a * d - b * c ≠ 0 ∧
    R = C a * X 5 * X 7 + C b * X 7 + C c * X 5 + C d ∧
    ∀ i, edgeRes a b c d 4 6 (fTFive i 4) (fTFive i 6) A ≠ 0
  else if u = 6 then ∃ a b c d : K, a * d - b * c ≠ 0 ∧
    R = C a * X 6 * X 7 + C b * X 7 + C c * X 6 + C d ∧
    ∀ i, edgeRes a b c d 4 5 (fTSix i 4) (fTSix i 5) A ≠ 0
  else ∀ l m : K, R = C l * X 7 + C m → vtxRes (-m / l) A ≠ 0

/-- **Guarded mixed content normal form.** -/
def GuardedNF (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (u : Fin 8) (A R : MvPolynomial (Fin 8) K), u ≠ 0 ∧ P = A * R ∧
    (7 : Fin 8) ∉ A.vars ∧ (∀ s ∈ R.vars, s ∉ A.vars) ∧ Irreducible R ∧ PolyMA R ∧
    R.vars = principalSupport u ∧ strataForm (fun _ ↦ False) SqOneNF MidNF SqThreeNF u R ∧
    KernelGuard u A R

private theorem sub_compl {A : MvPolynomial (Fin 8) K} {S Cs : Finset (Fin 8)}
    (hA7 : (7 : Fin 8) ∉ A.vars) (hdis : ∀ s ∈ S, s ∉ A.vars)
    (hcov : ∀ s : Fin 8, s ≠ 7 → s ∉ S → s ∈ Cs) : A.vars ⊆ Cs := fun s hs ↦
  hcov s (fun h ↦ hA7 (h ▸ hs)) fun h ↦ hdis s h hs

/-- **The kernel guard is the regularity condition** (`K` infinite; `R` GA on `U_u`, `u ≠ 0`,
and in the vertex case of vertex form). -/
theorem genericAgree_mul_iff_kernelGuard [Infinite K] {u : Fin 8} (hu : u ≠ 0)
    {A R : MvPolynomial (Fin 8) K} (hAMA : PolyMA A) (hA7 : (7 : Fin 8) ∉ A.vars)
    (hdis : ∀ s ∈ R.vars, s ∉ A.vars) (hR : Irreducible R) (hRMA : PolyMA R)
    (hRv : R.vars = principalSupport u) (hRga : GenericAgree (evalP R))
    (hV : u = 7 → VertexForm R) (hE : ∀ e : Fin 8, u = e → (e = 4 ∨ e = 5 ∨ e = 6) →
      EdgeForm e R) :
    GenericAgree (evalP (A * R)) ↔ KernelGuard u A R := by
  have hdis' : ∀ s ∈ A.vars, s ∉ R.vars := fun s hs hR' ↦ hdis s hR' hs
  have hARMA := polyMA_mul_of_disjoint hAMA hRMA hdis'
  have hA7' : A.degreeOf 7 = 0 := by
    by_contra h; exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h)
  have hreg : GenericAgree (evalP (A * R)) ↔ ∃ v : Initial K, v.EightSlopeRegular (evalP (A * R)) :=
    by rw [genericAgree_evalP_mul_iff hA7' hRMA hARMA]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hRga, h⟩⟩
  fin_cases u
  · exact absurd rfl hu
  · simp only [KernelGuard]
    exact genericAgree_mul_sqOne_iff hR hRMA hRv hRga hAMA
      (sub_compl hA7 (fun s hs ↦ hdis s (hRv ▸ hs)) (by decide))
  · simp only [KernelGuard]
    exact genericAgree_mul_sqTwo_iff hR hRMA hRv hRga hAMA
      (sub_compl hA7 (fun s hs ↦ hdis s (hRv ▸ hs)) (by decide))
  · simp only [KernelGuard]
    exact genericAgree_mul_sqThree_iff hR hRMA hRv hRga hAMA
      (sub_compl hA7 (fun s hs ↦ hdis s (hRv ▸ hs)) (by decide))
  · simp only [KernelGuard]
    obtain ⟨a, b, c, d, hdet, rfl⟩ := hE 4 rfl (by decide)
    have hAe : (4 : Fin 8) ∉ A.vars := hdis 4 (by rw [hRv]; decide)
    constructor
    · intro h; exact ⟨a, b, c, d, hdet, rfl, (genericAgree_mul_edgeFour_iff hdet hAMA hAe hA7).mp h⟩
    · rintro ⟨a', b', c', d', hdet', he', hg⟩
      rw [he']; exact (genericAgree_mul_edgeFour_iff hdet' hAMA hAe hA7).mpr hg
  · simp only [KernelGuard]
    obtain ⟨a, b, c, d, hdet, rfl⟩ := hE 5 rfl (by decide)
    have hAe : (5 : Fin 8) ∉ A.vars := hdis 5 (by rw [hRv]; decide)
    constructor
    · intro h; exact ⟨a, b, c, d, hdet, rfl, (genericAgree_mul_edgeFive_iff hdet hAMA hAe hA7).mp h⟩
    · rintro ⟨a', b', c', d', hdet', he', hg⟩
      rw [he']; exact (genericAgree_mul_edgeFive_iff hdet' hAMA hAe hA7).mpr hg
  · simp only [KernelGuard]
    obtain ⟨a, b, c, d, hdet, rfl⟩ := hE 6 rfl (by decide)
    have hAe : (6 : Fin 8) ∉ A.vars := hdis 6 (by rw [hRv]; decide)
    constructor
    · intro h; exact ⟨a, b, c, d, hdet, rfl, (genericAgree_mul_edgeSix_iff hdet hAMA hAe hA7).mp h⟩
    · rintro ⟨a', b', c', d', hdet', he', hg⟩
      rw [he']; exact (genericAgree_mul_edgeSix_iff hdet' hAMA hAe hA7).mpr hg
  · simp only [KernelGuard]
    obtain ⟨l, m, hl, rfl⟩ := hV rfl
    rw [genericAgree_mul_vertex_iff hl hAMA hA7]
    simp only [Fin.reduceFinMk, Fin.isValue]
    constructor
    · intro h l' m' e
      have e7 := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff (Finsupp.single 7 1)) e
      have e0 := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff 0) e
      have h01 : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single 7 1 := fun h0 ↦ by
        have := congrArg (fun f ↦ f 7) h0; simp at this
      simp [coeff_X, coeff_C, h01] at e7 e0
      rw [← e7, ← e0]; exact h
    · intro h; exact h l m rfl

/-- The kernel of a nonzero stratum in normal form is GA. -/
theorem genericAgree_of_strata [IsAlgClosed K] [CharZero K] {u : Fin 8} (hu : u ≠ 0)
    {R : MvPolynomial (Fin 8) K} (hR : Irreducible R) (hRMA : PolyMA R)
    (hRv : R.vars = principalSupport u)
    (hform : strataForm (fun _ ↦ False) SqOneNF MidNF SqThreeNF u R) :
    GenericAgree (evalP R) := by
  fin_cases u
  · exact absurd rfl hu
  · exact (genericAgree_iff_sqOneNF hR hRMA hRv).mpr hform
  · exact (genericAgree_iff_midNF hR hRMA hRv).mpr hform
  · exact (genericAgree_iff_sqThreeNF hR hRMA hRv).mpr hform
  · exact genericAgree_of_edgeForm (by decide) hform
  · exact genericAgree_of_edgeForm (by decide) hform
  · exact genericAgree_of_edgeForm (by decide) hform
  · exact genericAgree_of_vertexForm hform

private theorem polyMA_left {A R : MvPolynomial (Fin 8) K} (h : PolyMA (A * R)) (hR : R ≠ 0)
    (hA : A ≠ 0) : PolyMA A := fun v ↦ by
  have := h v
  rw [degreeOf_mul_eq hA hR] at this
  omega

/-- **O2M-C with explicit guards** (`K` algebraically closed of characteristic `0`): a
multi-affine `P` of any degrees, not both irreducible and of full support, is GA iff it is in
`GuardedNF`. -/
theorem genericAgree_iff_guardedNF [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hred : ¬ (Irreducible P ∧ P.vars = Finset.univ)) :
    GenericAgree (evalP P) ↔ GuardedNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  constructor
  · intro h
    obtain ⟨u, A, R, hu, rfl, hA0, hA7, hdis, hR, hRMA, hRv, hform, hreg⟩ :=
      (genericAgree_iff_mixedContentNF hP hred).mp h
    have hA7' : A.degreeOf 7 = 0 := by
      by_contra h0; exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h0)
    have hRga := ((genericAgree_evalP_mul_iff hA7' hRMA hP).mp h).1
    have hAMA := polyMA_left hP hR.ne_zero hA0
    refine ⟨u, A, R, hu, rfl, hA7, hdis, hR, hRMA, hRv, hform,
      (genericAgree_mul_iff_kernelGuard hu hAMA hA7 hdis hR hRMA hRv hRga ?_ ?_).mp h⟩
    · rintro rfl; exact hform
    · rintro e rfl (rfl | rfl | rfl) <;> exact hform
  · rintro ⟨u, A, R, hu, rfl, hA7, hdis, hR, hRMA, hRv, hform, hg⟩
    have hAMA : PolyMA A := by
      by_cases hA0 : A = 0
      · subst hA0; intro v; simp
      · exact polyMA_left hP hR.ne_zero hA0
    refine (genericAgree_mul_iff_kernelGuard hu hAMA hA7 hdis hR hRMA hRv
      (genericAgree_of_strata hu hR hRMA hRv hform) ?_ ?_).mpr hg
    · rintro rfl; exact hform
    · rintro e rfl (rfl | rfl | rfl) <;> exact hform

end

end IntegrableSystems.CubeType.MixedContentGuard
