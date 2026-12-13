module

public import IntegrableSystems.Classification.BollReversalAssembly
public import IntegrableSystems.Classification.BollEvenWitness

/-!
# S3.N2-CAC (ii), Boll Lemma 3.6 assembled: tetrahedron property under four conditions

Blueprint chapter `Classification_BollTetraAssembly`.

* `cornerDetPoly_ne_zero_of_nondegIn` (any field): the two forward nondegeneracy conditions give
  the three corner determinants `Δ₀₃, Δ₁₃, Δ₂₃ ≠ 0`.
* `single_dense_revImage_of_nondegIn` (`Infinite K`): the density hypothesis of
  `single_tetrahedron_of_dense`, from the forward conditions.
* `single_tetrahedron_of_nondegIn` (`Infinite K`): `single q` consistent and the four
  `NondegIn` conditions (two forward, two reversed) give the tetrahedron property.
* `not_nondegIn_of_not_tetrahedron`: its contrapositive.

Scope: composition of proved results only. The four conditions are explicit hypotheses; the
reversed ones are not derived from the forward ones, and the four may be jointly unsatisfiable
for consistent `single q` (no example is known), so the theorem may be vacuous. This is not an
N2, O2 or CAC classification result, and BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — Boll Lemma 3.6 assembly -/

/-- **Corner determinants from the forward conditions.** For multi-affine `q` with
`NondegIn (swapDetP q) 0 3` and `NondegIn (biquad03P q) 3 4`, the corner determinants
`Δ₀₃, Δ₁₃, Δ₂₃` are nonzero. Any field. Project-local (Boll Lemma 3.6 assembly). -/
theorem cornerDetPoly_ne_zero_of_nondegIn {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hh : NondegIn (swapDetP q) 0 3)
    (hk : NondegIn (biquad03P q) 3 4) :
    cornerDetPoly q 0 3 ≠ 0 ∧ cornerDetPoly q 1 3 ≠ 0 ∧ cornerDetPoly q 2 3 ≠ 0 := by
  classical
  have hk0 : biquad03P q ≠ 0 := by
    intro h0
    have h2 := hk.1
    rw [h0, degreeOf_zero] at h2
    exact absurd h2 (by decide)
  obtain ⟨hirr, hdeg⟩ := irreducible_of_nondegIn hq hh hk0
  have hv : ∀ i, i ∈ q.vars := fun i ↦ by
    rw [mem_vars_iff_degreeOf_ne_zero, hdeg i]; exact one_ne_zero
  exact ⟨cornerDetPoly_ne_zero_of_irreducible hq hirr (by decide) (hv 0) (hv 3),
    cornerDetPoly_ne_zero_of_irreducible hq hirr (by decide) (hv 1) (hv 3),
    cornerDetPoly_ne_zero_of_irreducible hq hirr (by decide) (hv 2) (hv 3)⟩

/-- **Density for the reversed cube.** Under the forward conditions, every nonzero `F` has a
nonvanishing point `d` where `single q` is regular and `single (quadReverse q)` is regular at
`revImage q d` (the `hD` hypothesis of `single_tetrahedron_of_dense`). Project-local. -/
theorem single_dense_revImage_of_nondegIn [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hh : NondegIn (swapDetP q) 0 3) (hk : NondegIn (biquad03P q) 3 4) :
    ∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ d, eval d F ≠ 0 ∧
      (BollSystem.single q).Regular d ∧
      (BollSystem.single (quadReverse q)).Regular (revImage q d) := by
  intro F hF
  obtain ⟨h03, h13, h23⟩ := cornerDetPoly_ne_zero_of_nondegIn hq hh hk
  obtain ⟨d, hFd, hd, hg⟩ := exists_regular_revGood_revImage_ne_zero hq hc h03 h13 h23 hF
  exact ⟨d, hFd, hd, hg.1⟩

/-- **Tetrahedron property under four nondegeneracy conditions** (Boll Lemma 3.6, composed).
For infinite `K`, multi-affine `q` with `single q` consistent and the four explicit `NondegIn`
conditions (two on `q`, two on `quadReverse q`), `single q` has the tetrahedron property.
Project-local; the four conditions may be jointly unsatisfiable, and this is not an N2, O2 or
CAC classification. -/
theorem single_tetrahedron_of_nondegIn [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hh : NondegIn (swapDetP q) 0 3) (hk : NondegIn (biquad03P q) 3 4)
    (hh' : NondegIn (swapDetP (quadReverse q)) 0 3)
    (hk' : NondegIn (biquad03P (quadReverse q)) 3 4) :
    (BollSystem.single q).Tetrahedron := by
  obtain ⟨h03, h13, h23⟩ := cornerDetPoly_ne_zero_of_nondegIn hq hh hk
  exact single_tetrahedron_of_dense hq hc
    (single_quadReverse_consistent_of_cornerDet hq hc h03 h13 h23)
    (single_dense_revImage_of_nondegIn hq hc hh hk) hh hk hh' hk'

/-- **Degenerate-branch reduction.** A consistent multi-affine `single q` (infinite `K`) without
the tetrahedron property fails at least one of the four `NondegIn` conditions. It does not say
which one fails, nor that a failure forces a normal form. Project-local. -/
theorem not_nondegIn_of_not_tetrahedron [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (ht : ¬ (BollSystem.single q).Tetrahedron) :
    ¬ NondegIn (swapDetP q) 0 3 ∨ ¬ NondegIn (biquad03P q) 3 4 ∨
      ¬ NondegIn (swapDetP (quadReverse q)) 0 3 ∨
      ¬ NondegIn (biquad03P (quadReverse q)) 3 4 := by
  by_contra hn
  simp only [not_or, not_not] at hn
  obtain ⟨hh, hk, hh', hk'⟩ := hn
  exact ht (single_tetrahedron_of_nondegIn hq hc hh hk hh' hk')

end

end IntegrableSystems.CubeType
