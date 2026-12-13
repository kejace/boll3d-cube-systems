module

public import IntegrableSystems.Classification.CubeTypeN2HomRedSplit
public import IntegrableSystems.Classification.CubeTypeN2ProdCubGen

/-!
# Homogeneous GA forms of any degree: the reducible iff

Blueprint chapter `Classification_CubeTypeN2HomRedIff`.

* `HomRedCubGA`: the cubic-face shape `HomRedCub` together with the content condition
  `A ∉ K · compCub k r`.
* `homRedCubGA_of_homRedCub`, `genericAgree_of_homRedCubGA` (`K` algebraically closed, `P`
  multi-affine): a GA cubic-face form satisfies the content condition, and the content condition
  suffices for GA.
* `HomRedNF`: the linear, pairing, or content-conditioned cubic-face shape.
* `genericAgree_of_homRedNF` (`K` algebraically closed) and `genericAgree_iff_homRedNF` (`K`
  algebraically closed of characteristic `0`, `P` multi-affine and homogeneous of degree `m`,
  not irreducible with full support): generic agreement iff `HomRedNF m P`, in every degree `m`.
* `homRedCubGA_iff_homRedCub` (any field, `m ≠ 6`): the content condition is automatic.
* `homRedCub_compCub_mul_faceCub` (`K` algebraically closed): at `m = 6` it is genuine, witnessed
  by `compCub k r * faceCub k r`.
* `homQuartRedNF_iff_homRedNF`: the rung `m = 4` agrees with `HomQuartRedNF`.

Scope: every degree `m`, off the irreducible full-support forms. Not proved here: any statement
about the irreducible full-support forms (`U₀`, any degree), any statement modulo the declared
relation, an explicit description of the linear shape's content condition
(`prodUpper A b u ≠ 0` stays implicit), N2/O2-completeness, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The cubic-face shape with its content condition -/

section CubGA

/-- **Cubic-face shape with the content condition in degree `m`**: `HomRedCub m P` with the
content `A` not a multiple of the mirror cubic `compCub k r`. Syntactic; project-local. -/
def HomRedCubGA (m : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (A : MvPolynomial (Fin 8) K) (k : Fin 3) (r : Fin 4 → K), (∀ i, r i ≠ 0) ∧
    r 0 * r 3 = r 1 * r 2 ∧ A.IsHomogeneous (m - 3) ∧ A ≠ 0 ∧
    (∀ s ∈ (faceCub k r).vars, s ∉ A.vars) ∧ (∀ c : K, A ≠ C c * compCub k r) ∧
    P = A * faceCub k r

/-- **A GA cubic-face form satisfies the content condition** (`K` algebraically closed, `P`
multi-affine). Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem homRedCubGA_of_homRedCub [IsAlgClosed K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {m : ℕ} (h : HomRedCub m P) (hG : GenericAgree (evalP P)) : HomRedCubGA m P := by
  obtain ⟨A, k, r, hr, hrel, hAh, hA0, hdis, rfl⟩ := h
  exact ⟨A, k, r, hr, hrel, hAh, hA0, hdis,
    (genericAgree_mul_faceCub_iff_compCub_of_rel hr hrel hAh hdis hP).mp hG, rfl⟩

/-- **The content condition suffices** (`K` algebraically closed, `P` multi-affine):
`HomRedCubGA m P` implies that `evalP P` is GA. Not modulo the declared relation, not N2/O2, not
BHCC. -/
theorem genericAgree_of_homRedCubGA [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {m : ℕ} (h : HomRedCubGA m P) : GenericAgree (evalP P) := by
  obtain ⟨A, k, r, hr, hrel, hAh, -, hdis, hc, rfl⟩ := h
  exact (genericAgree_mul_faceCub_iff_compCub_of_rel hr hrel hAh hdis hP).mpr hc

end CubGA

/-! ## The assembled iff in every degree -/

section Main

/-- **Reducible normal forms in degree `m`**: the linear shape, the pairing shape, or the
cubic-face shape with its content condition. Syntactic; project-local. -/
def HomRedNF (m : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  HomRedLin m P ∨ HomRedPair m P ∨ HomRedCubGA m P

/-- **The normal forms are GA** (`K` algebraically closed, `P` multi-affine). Not modulo the
declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_of_homRedNF [IsAlgClosed K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {m : ℕ} (h : HomRedNF m P) : GenericAgree (evalP P) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rcases h with h | h | h
  · exact genericAgree_of_homRedLin hP h
  · exact genericAgree_of_homRedPair hP h
  · exact genericAgree_of_homRedCubGA hP h

/-- **Homogeneous GA forms of degree `m` off the irreducible full-support case** (`K`
algebraically closed of characteristic `0`, `P` multi-affine and homogeneous of degree `m`, not
irreducible with full support): generic agreement iff `HomRedNF m P`. Not `U₀`, not modulo the
declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_iff_homRedNF [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {m : ℕ} (hh : P.IsHomogeneous m)
    (hfull : ¬ (Irreducible P ∧ P.vars = Finset.univ)) :
    GenericAgree (evalP P) ↔ HomRedNF m P := by
  refine ⟨fun hG ↦ ?_, genericAgree_of_homRedNF hP⟩
  rcases homRedShape_of_genericAgree hP hh hG with h | h | h | h
  · exact absurd h hfull
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (homRedCubGA_of_homRedCub hP h hG))

end Main

/-! ## Where the content condition matters -/

section Six

/-- **The content condition is automatic unless `m = 6`** (any field): for `m ≠ 6`,
`HomRedCubGA m P ↔ HomRedCub m P`. Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem homRedCubGA_iff_homRedCub {P : MvPolynomial (Fin 8) K} {m : ℕ} (hm : m ≠ 6) :
    HomRedCubGA m P ↔ HomRedCub m P := by
  constructor
  · rintro ⟨A, k, r, hr, hrel, hAh, hA0, hdis, -, rfl⟩
    exact ⟨A, k, r, hr, hrel, hAh, hA0, hdis, rfl⟩
  · rintro ⟨A, k, r, hr, hrel, hAh, hA0, hdis, rfl⟩
    refine ⟨A, k, r, hr, hrel, hAh, hA0, hdis, fun c hc ↦ hm ?_, rfl⟩
    have h3 : A.IsHomogeneous 3 := by
      rw [hc, show (3 : ℕ) = 0 + 3 from rfl]
      exact (isHomogeneous_C _ c).mul (isHomogeneous_compCub k r)
    have := hAh.inj_right h3 hA0
    omega

private theorem nhri_mirEmb_injective (k : Fin 3) : Injective (mirEmb k) := by
  fin_cases k <;> decide

/-- The mirror cubic is multi-affine (copied from the private `npcg_polyMA_compCub`, reproved
through degree bounds). -/
private theorem nhri_polyMA_compCub (k : Fin 3) (r : Fin 4 → K) : PolyMA (compCub k r) := by
  classical
  intro v
  unfold compCub
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (degreeOf_C_mul_le _ v _).trans ((degreeOf_prod_le v _ _).trans ?_)
  simp only [degreeOf_X]
  rw [Finset.sum_boole, Nat.cast_id]
  exact Finset.card_le_one.mpr fun a ha b hb ↦
    nhri_mirEmb_injective k ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

/-- The square and the mirror slots are disjoint (copied from the private
`npcg_comp_disjoint`). -/
private theorem nhri_comp_disjoint (k : Fin 3) :
    ∀ s ∈ principalSupport (sqIdx k), s ∉ (Finset.univ.image (mirEmb k) : Finset (Fin 8)) := by
  fin_cases k <;> decide

/-- The mirror cubic is nonzero (copied from the private `npcg_compCub_ne_zero`). -/
private theorem nhri_compCub_ne_zero {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    compCub k r ≠ 0 := by
  intro h
  have := vars_compCub (k := k) hr
  rw [h, vars_0] at this
  exact absurd this.symm (Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty

/-- **At `m = 6` the content condition is genuine** (`K` algebraically closed, all `rᵢ ≠ 0`,
`r₀ r₃ = r₁ r₂`): `compCub k r * faceCub k r` has the cubic-face shape in degree `6` but not the
shape with the content condition. Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem homRedCub_compCub_mul_faceCub [IsAlgClosed K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2) :
    HomRedCub 6 (compCub k r * faceCub k r) ∧ ¬ HomRedCubGA 6 (compCub k r * faceCub k r) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hdis : ∀ s ∈ (faceCub k r).vars, s ∉ (compCub k r).vars := by
    rw [vars_faceCub hr, vars_compCub hr]
    exact nhri_comp_disjoint k
  have hMA : PolyMA (compCub k r * faceCub k r) :=
    (polyMA_mul_faceCub_iff hr (nhri_compCub_ne_zero hr)).mpr ⟨nhri_polyMA_compCub k r, hdis⟩
  exact ⟨⟨compCub k r, k, r, hr, hrel, isHomogeneous_compCub k r, nhri_compCub_ne_zero hr,
    hdis, rfl⟩, fun h ↦ not_genericAgree_compCub_mul_faceCub hr
      (genericAgree_of_homRedCubGA hMA h)⟩

end Six

/-! ## Consistency with the rung `m = 4` -/

section Quartic

/-- **The rung `m = 4` agrees with `HomQuartRedNF`** (`K` algebraically closed of
characteristic `0`, `P` multi-affine, homogeneous of degree `4`, not irreducible with full
support). Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem homQuartRedNF_iff_homRedNF [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 4) (hfull : ¬ (Irreducible P ∧ P.vars = Finset.univ)) :
    HomQuartRedNF P ↔ HomRedNF 4 P :=
  (genericAgree_iff_homQuartic hP hh hfull).symm.trans (genericAgree_iff_homRedNF hP hh hfull)

end Quartic

end

end IntegrableSystems.CubeType
