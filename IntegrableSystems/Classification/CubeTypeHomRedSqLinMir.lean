module

public import IntegrableSystems.Classification.CubeTypeHomRedLinWitness
public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace
public import IntegrableSystems.Classification.CubeTypeHomRedSqLinLow
public import IntegrableSystems.Classification.CubeTypeHomRedDecl
public import IntegrableSystems.Classification.CubeTypeHomRedLinPull
public import IntegrableSystems.Classification.CubeTypeN2ProdFaces

/-!
# Square-linear kernels with full mirror content

Blueprint chapter `Classification_CubeTypeHomRedSqLinMir` (queue Q18, O2-E (b2)).

* `sqLinMir k r = faceLin k r · X_{M_k}` with `M_k = mirSet k` the mirror of the square
  (degree five); `mirSet_compl`, `polyMA_sqLinMir`, and the anti-diagonal pullback
  `cubePull_sqLinMir_anti` (`= β⁵ γ³ · faceCub k r`), any field.
* `exists_mobiusPoleWitness_sqLinMir` (`K` infinite, `r₀ ≠ 0`, generic agreement) and the
  inversion `u0DeclEquiv_sqLinMir_faceCub`.
* `u0DeclEquiv_faceCub_sqLinMir_iff`, `u0DeclEquiv_sqLinMir_iff` (characteristic zero, all
  coefficients nonzero, generic agreement of the `sqLinMir` sides): the `CubAlt` classes of
  `u0DeclEquiv_faceCub_iff`.
* `genericAgree_sqLinMir_iff` (`K` infinite, all `rᵢ ≠ 0`): generic agreement iff
  `r₀ r₃ = r₁ r₂`.

Scope: one kind of the reducible list (square-linear kernel with full mirror content).
Not O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqLinMir

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_mul_of_disjoint cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull (facePull_linPoly)
open IntegrableSystems.CubeType.HomRedDecl (mono)
open IntegrableSystems.CubeType.HomRedSqLinLow (mirSet)
open IntegrableSystems.CubeType.HomRedLinWitness (exists_mobiusPoleWitness_linKernel)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the kind and its pullback -/

section Pull

/-- **Square-linear kernel with full mirror content** `faceLin k r · X_{mirSet k}` (degree
five). Project-local (Q18). -/
def sqLinMir (k : Fin 3) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  faceLin k r * mono (mirSet k)

/-- **The mirror is the complement of the square**: `mirSet k = (image (sqEmb k))ᶜ`. Finite
check. Project-local (Q18). -/
theorem mirSet_compl (k : Fin 3) : mirSet k = (Finset.univ.image (sqEmb k))ᶜ := by
  fin_cases k <;> decide

private theorem hslm_seven_notMem (k : Fin 3) : (7 : Fin 8) ∉ mirSet k := by
  fin_cases k <;> decide

private theorem hslm_card (k : Fin 3) : (mirSet k).card = 4 := by
  fin_cases k <;> decide

private theorem hslm_disjoint (k : Fin 3) : Disjoint (Finset.univ.image (sqEmb k)) (mirSet k) := by
  rw [mirSet_compl]; exact disjoint_compl_right

private theorem hslm_union_compl (k : Fin 3) :
    (Finset.univ.image (sqEmb k) ∪ mirSet k)ᶜ = ∅ := by
  rw [mirSet_compl, Finset.union_compl, compl_univ]

private theorem hslm_sqEmb_injective (k : Fin 3) : Injective (sqEmb k) := by
  fin_cases k <;> decide

/-- Copy of the private `hrl_polyMA_linPoly` (HomRedLinPull). -/
private theorem hslm_polyMA_linPoly (a : Fin 8 → K) : PolyMA (linPoly a) := fun v ↦ by
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  rw [degreeOf_X]; split_ifs <;> omega

private theorem hslm_vars_faceLin (k : Fin 3) (r : Fin 4 → K) :
    (faceLin k r).vars ⊆ Finset.univ.image (sqEmb k) := by
  refine (vars_sum_subset _ _).trans ?_
  intro v hv
  obtain ⟨s, -, hs⟩ := mem_biUnion.mp hv
  by_cases h0 : faceVec k r s = 0
  · simp [h0] at hs
  · rw [vars_C_mul _ h0, vars_X, mem_singleton] at hs
    rw [hs]
    by_contra hn
    apply h0
    fin_cases k <;> fin_cases s <;> first | rfl | exact absurd (by decide) hn

private theorem hslm_mono_eq (S : Finset (Fin 8)) :
    (mono S : MvPolynomial (Fin 8) K) = monomial (Multiaffine.squarefreeExponent S) 1 := by
  rw [mono, Multiaffine.prod_X_eq_monomial]

private theorem hslm_vars_mono (S : Finset (Fin 8)) : (mono S : MvPolynomial (Fin 8) K).vars ⊆ S := by
  rw [hslm_mono_eq, vars_monomial one_ne_zero, Multiaffine.squarefreeExponent_support]

private theorem hslm_polyMA_faceLin (k : Fin 3) (r : Fin 4 → K) : PolyMA (faceLin k r) :=
  hslm_polyMA_linPoly _

/-- **The kind is multi-affine**. Any field. Project-local (Q18). -/
theorem polyMA_sqLinMir (k : Fin 3) (r : Fin 4 → K) : PolyMA (sqLinMir k r) :=
  polyMA_mul_of_disjoint (hslm_polyMA_faceLin k r) (HomRedDecl.polyMA_mono _)
    (hslm_vars_faceLin k r) (hslm_vars_mono _) (hslm_disjoint k)

private theorem hslm_facePull_mono (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    facePull S μ (mono S) = ∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1) := by
  rw [hslm_mono_eq, facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq S.powerset S]
  simp

private theorem hslm_faceVec_sqEmb (k : Fin 3) (r : Fin 4 → K) (i : Fin 4) :
    faceVec k r (sqEmb k i) = r i := by
  fin_cases k <;> fin_cases i <;> rfl

private theorem hslm_facePull_faceLin (k : Fin 3) (r : Fin 4 → K) (β γ : K) :
    facePull (Finset.univ.image (sqEmb k)) (fun _ ↦ ((0 : K), β, γ, (0 : K))) (faceLin k r) =
      C (β * γ ^ 3) * faceCub k r := by
  rw [faceLin, facePull_linPoly, sum_image fun a _ b _ h ↦ hslm_sqEmb_injective k h, faceCub,
    mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : (Finset.univ.image (sqEmb k)).erase (sqEmb k i) =
      (Finset.univ.erase i).image (sqEmb k) := by
    rw [image_erase (hslm_sqEmb_injective k)]
  rw [he, prod_image fun a _ b _ h ↦ hslm_sqEmb_injective k h, hslm_faceVec_sqEmb]
  simp only [map_zero, zero_mul, zero_add, add_zero]
  rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  simp only [map_mul, map_pow]
  ring

/-- **The anti-diagonal pullback**:
`cubePull (sqLinMir k r) (0, β, γ, 0) = β⁵ γ³ · faceCub k r`. Any field. Project-local (Q18). -/
theorem cubePull_sqLinMir_anti (k : Fin 3) (r : Fin 4 → K) (β γ : K) :
    cubePull (sqLinMir k r) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 5 * γ ^ 3) * faceCub k r := by
  rw [sqLinMir, cubePull_mul_of_disjoint (hslm_polyMA_faceLin k r) (HomRedDecl.polyMA_mono _)
    (hslm_vars_faceLin k r) (hslm_vars_mono _) (hslm_disjoint k), hslm_union_compl,
    prod_empty, mul_one, hslm_facePull_faceLin, hslm_facePull_mono]
  simp only [map_zero, zero_mul, zero_add]
  rw [prod_const, hslm_card]
  simp only [map_mul, map_pow]
  ring

end Pull

/-! ## Project-local Mathlib supplement — the witness and the inversion -/

section Witness

private theorem hslm_vars_seven (k : Fin 3) :
    (7 : Fin 8) ∉ (mono (mirSet k) : MvPolynomial (Fin 8) K).vars := fun h ↦
  hslm_seven_notMem k (hslm_vars_mono _ h)

/-- Copy of the private `hlw_faceVec_ne` (HomRedLinWitness). -/
private theorem hslm_faceVec_ne {r : Fin 4 → K} (hr : r 0 ≠ 0) (k : Fin 3) :
    ∃ s, s ≠ 7 ∧ faceVec k r s ≠ 0 := by
  fin_cases k
  · exact ⟨1, by decide, by simpa [faceVec] using hr⟩
  · exact ⟨2, by decide, by simpa [faceVec] using hr⟩
  · exact ⟨3, by decide, by simpa [faceVec] using hr⟩

/-- **Pole witness** for the square-linear kernel with full mirror content (`K` infinite,
`r₀ ≠ 0`, generic agreement): adapted from the private `hlw_sq_witness` (HomRedLinWitness) with
content `X_{mirSet k}`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem exists_mobiusPoleWitness_sqLinMir [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : r 0 ≠ 0) (hGA : GenericAgree (evalP (sqLinMir k r))) :
    ∃ v, MobiusPoleWitness (evalP (sqLinMir k r)) 0 1 v := by
  have hMA := polyMA_sqLinMir k r
  rw [sqLinMir, faceLin, mul_comm] at hMA hGA ⊢
  exact exists_mobiusPoleWitness_linKernel (hslm_vars_seven k) hMA hGA (hslm_faceVec_ne hr k)

/-- **Inversion to the cubic face form** (`K` infinite, `r₀ ≠ 0`, generic agreement):
`sqLinMir k r ~ faceCub k r` via the constant pullback `(0, 1, 1, 0)`. Not O2-complete, not
BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_sqLinMir_faceCub [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : r 0 ≠ 0) (hGA : GenericAgree (evalP (sqLinMir k r))) :
    U0DeclEquiv (evalP (sqLinMir k r)) (evalP (faceCub k r)) := by
  have h1 := u0DeclStep_cubePull_const (polyMA_sqLinMir k r)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet])
    (exists_mobiusPoleWitness_sqLinMir hr hGA)
  rw [cubePull_sqLinMir_anti, one_pow, one_pow, one_mul, C_1, one_mul] at h1
  exact Relation.EqvGen.rel _ _ h1

end Witness

/-! ## The classes modulo the declared relation -/

section Iff

/-- **Cubic face forms against the kind** (characteristic zero, all `rᵢ, r'ᵢ ≠ 0`, generic
agreement of `sqLinMir k' r'`): `faceCub k r ~ sqLinMir k' r'` iff the relation of
`u0DeclEquiv_faceCub_iff`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_faceCub_sqLinMir_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, r' i ≠ 0) (hGA' : GenericAgree (evalP (sqLinMir k' r'))) :
    U0DeclEquiv (evalP (faceCub k r)) (evalP (sqLinMir k' r')) ↔
      ∃ t : K, t ≠ 0 ∧ ∃ k'' s, CubAlt k r k'' s ∧ k' = k'' ∧ r' = fun i ↦ t * s i := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have h' := u0DeclEquiv_sqLinMir_faceCub (hr' 0) hGA'
  rw [← u0DeclEquiv_faceCub_iff hr hr']
  exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h h',
    fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ h')⟩

/-- **The kind modulo the declared relation** (characteristic zero, all `rᵢ, r'ᵢ ≠ 0`, generic
agreement of both forms): `sqLinMir k r ~ sqLinMir k' r'` iff the relation of
`u0DeclEquiv_faceCub_iff`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_sqLinMir_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, r' i ≠ 0) (hGA : GenericAgree (evalP (sqLinMir k r)))
    (hGA' : GenericAgree (evalP (sqLinMir k' r'))) :
    U0DeclEquiv (evalP (sqLinMir k r)) (evalP (sqLinMir k' r')) ↔
      ∃ t : K, t ≠ 0 ∧ ∃ k'' s, CubAlt k r k'' s ∧ k' = k'' ∧ r' = fun i ↦ t * s i := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have h := u0DeclEquiv_sqLinMir_faceCub (hr 0) hGA
  rw [← u0DeclEquiv_faceCub_sqLinMir_iff hr hr' hGA']
  exact ⟨fun h₁ ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h₁,
    fun h₁ ↦ Relation.EqvGen.trans _ _ _ h h₁⟩

end Iff

/-! ## Generic agreement of the kind -/

section GA

private theorem hslm_rankOne_iff (k : Fin 3) (r : Fin 4 → K) :
    RankOne (faceVec k r) ↔ r 0 * r 3 = r 1 * r 2 := by
  fin_cases k <;> simp [RankOne, faceVec]

private theorem hslm_prodUpper_ne {k : Fin 3} {r : Fin 4 → K} (h0 : r 0 ≠ 0) (h3 : r 3 ≠ 0)
    (i : Fin 4) : prodUpper (mono (mirSet k)) (faceVec k r) i ≠ 0 := by
  have h7 : faceVec k r 7 ≠ 0 := by fin_cases k <;> exact h3
  have hS : ∀ j, redSolved (faceVec k r) j ≠ 0 := fun j ↦ by
    rw [redSolved, neg_ne_zero]
    exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero h7))
      ((redLower_ne_zero_iff _ j).mpr (hslm_faceVec_ne h0 k))
  simp only [prodUpper, mono, map_prod, aeval_X]
  refine prod_ne_zero_iff.mpr fun u hu ↦ ?_
  have h7u : u ≠ 7 := fun h ↦ hslm_seven_notMem k (h ▸ hu)
  fin_cases u
  · exact X_ne_zero _
  · exact X_ne_zero _
  · exact X_ne_zero _
  · exact X_ne_zero _
  · exact hS _
  · exact hS _
  · exact hS _
  · exact absurd rfl h7u

/-- **Generic agreement of the kind** (`K` infinite, all `rᵢ ≠ 0`):
`GenericAgree (sqLinMir k r)` iff `r₀ r₃ = r₁ r₂`. By `genericAgree_mul_linPoly_iff` with
content `X_{mirSet k}`; every upper content polynomial is a product of nonzero factors. Not
O2-complete, not BHCC. Project-local (Q18). -/
theorem genericAgree_sqLinMir_iff [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) : GenericAgree (evalP (sqLinMir k r)) ↔ r 0 * r 3 = r 1 * r 2 := by
  have hMA := polyMA_sqLinMir k r
  rw [sqLinMir, faceLin, mul_comm] at hMA ⊢
  rw [genericAgree_mul_linPoly_iff (hslm_vars_seven k) _ hMA, hslm_rankOne_iff]
  have h7 : faceVec k r 7 ≠ 0 := by fin_cases k <;> exact hr 3
  have hA : (mono (mirSet k) : MvPolynomial (Fin 8) K) ≠ 0 :=
    prod_ne_zero_iff.mpr fun u _ ↦ X_ne_zero u
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨h7, h, hA, hslm_prodUpper_ne (hr 0) (hr 3)⟩⟩

end GA

end

end IntegrableSystems.CubeType.HomRedSqLinMir
