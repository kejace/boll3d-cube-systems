module

public import IntegrableSystems.Classification.CubeTypeHomRedSqMono
public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace

/-!
# Face pairings with full monomial content modulo the declared relation

Blueprint chapter `Classification_CubeTypeHomRedSqMonoTop` (queue Q18, O2-E (b2)).

* `cubePull_sqMono_top`: the anti-diagonal pullback of `sqMono l i U_i` is a multiple of the
  bare face pairing `homFace l⁻¹ i`.
* `mobiusPoleWitness_sqMono_top`: the all-ones pole witness (any field).
* `u0DeclEquiv_sqMono_top_inv`: `sqMono l i U_i ~ C l · homFace l⁻¹ i` (any field).
* `u0DeclEquiv_sqMono_top_homFace_iff`, `u0DeclEquiv_sqMono_top_iff`: the classification
  (characteristic zero).

Scope: one kind of the reducible list (face pairing × content `X_{U_i}` of degree four).
Not a classification of reducible forms, not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqMonoTop

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedSqPull
open IntegrableSystems.CubeType.HomRedSqMono

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — face pairings with full monomial content -/

section Pull

private theorem hsmt_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

private theorem hsmt_facts (i : Fin 9) :
    sqU i ∈ sqFace i ∧ (7 : Fin 8) ∈ sqFace i ∧ sqV i ∈ sqFace i ∧ sqW i ∈ sqFace i ∧
      sqU i ≠ 7 ∧ sqV i ≠ sqW i ∧ sqV i ≠ 7 ∧ sqW i ≠ 7 := by
  revert i; decide

private theorem hsmt_card_compl (i : Fin 9) : (sqFace i)ᶜ.card = 4 := by revert i; decide

private theorem hsmt_homFaceStar (l : K) (i : Fin 9) (hl : l ≠ 0) :
    homFaceStar l i = C l * homFace l⁻¹ i := by
  have e1 : homFaceStar l i = X (sqV i) * X (sqW i) + C l * X (sqU i) * X 7 := by
    fin_cases i <;> rfl
  rw [e1, hsmt_homFace_uvw, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hl, C_1]
  ring

/-- **The anti-diagonal pullback of the full-content kind**: for `l ≠ 0`,
`cubePull (sqMono l i U_i) (0, β, γ, 0) = β⁶ γ² l · homFace l⁻¹ i`. Any field. Project-local
(face-pairing kernel with content `X_{U_i}`). -/
theorem cubePull_sqMono_top {l : K} (hl : l ≠ 0) (i : Fin 9) (β γ : K) :
    cubePull (sqMono l i (sqFace i)ᶜ) (fun _ ↦ (0, β, γ, 0)) =
      C (β ^ 6 * γ ^ 2 * l) * homFace l⁻¹ i := by
  rw [cubePull_sqMono l i (subset_refl _), facePull_homFace_d0, hsmt_homFaceStar l i hl,
    Finset.sdiff_self, prod_empty, mul_one]
  simp only [map_zero, zero_mul, zero_add, add_zero, zero_pow two_ne_zero]
  rw [prod_const, hsmt_card_compl]
  simp only [map_mul, map_pow]
  ring

end Pull

/-! ## Project-local Mathlib supplement — the all-ones witness -/

section Witness

private theorem hsmt_eval_update (l : K) (i : Fin 9) {S : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) (f : Fin 8 → K) (y : K) :
    evalP (sqMono l i S) (update f 7 y) =
      (f (sqU i) * y + l * f (sqV i) * f (sqW i)) * ∏ s ∈ S, f s := by
  obtain ⟨-, h7, -, -, hu, -, hv, hw⟩ := hsmt_facts i
  simp only [evalP, sqMono, hsmt_homFace_uvw, eval_mul, eval_add, eval_X, eval_C, map_prod,
    update_self, update_of_ne hu, update_of_ne hv, update_of_ne hw]
  rw [prod_congr rfl fun s hs ↦
    update_of_ne (fun h : s = 7 ↦ mem_compl.mp (hS hs) (h ▸ h7)) y f]

private theorem hsmt_face_ne {l : K} (hl : l ≠ 0) (i : Fin 9) {S : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) (f : Fin 8 → K) (hf : ∀ k, k ≠ 7 → f k ≠ 0) :
    slope (evalP (sqMono l i S)) f ≠ 0 ∧ solve (evalP (sqMono l i S)) f ≠ 0 := by
  obtain ⟨-, h7, -, -, hu, -, hv, hw⟩ := hsmt_facts i
  have hP : ∏ s ∈ S, f s ≠ 0 :=
    prod_ne_zero_iff.mpr fun s hs ↦ hf s fun h ↦ mem_compl.mp (hS hs) (h ▸ h7)
  have hsl : slope (evalP (sqMono l i S)) f = f (sqU i) * ∏ s ∈ S, f s := by
    rw [slope, hsmt_eval_update l i hS, hsmt_eval_update l i hS]; ring
  have hsl0 : slope (evalP (sqMono l i S)) f ≠ 0 := by
    rw [hsl]; exact mul_ne_zero (hf _ hu) hP
  refine ⟨hsl0, ?_⟩
  rw [solve, hsmt_eval_update l i hS]
  refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ?_ hP)) hsl0
  simp only [mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero hl (hf _ hv)) (hf _ hw)

private theorem hsmt_face_entries {a b c d e f g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∀ k, k ≠ 7 → face a b c d e f g k ≠ 0 := by
  intro k hk
  fin_cases k <;> simp_all [face]

/-- **The all-ones datum is a pole-avoiding witness** for `sqMono l i U_i` and the Möbius map
with `(a, c) = (0, 1)` (any field, `l ≠ 0`). Project-local (face-pairing kernel with content
`X_{U_i}`). -/
theorem mobiusPoleWitness_sqMono_top {l : K} (hl : l ≠ 0) (i : Fin 9) :
    MobiusPoleWitness (evalP (sqMono l i (sqFace i)ᶜ)) 0 1 HomRedSqMono.onesInitial := by
  have hS : (sqFace i)ᶜ ⊆ (sqFace i)ᶜ := subset_refl _
  have o : (1 : K) ≠ 0 := one_ne_zero
  have L := hsmt_face_ne hl i hS _ (hsmt_face_entries o o o o o o o)
  set z := solve (evalP (sqMono l i (sqFace i)ᶜ)) (face 1 1 1 1 1 1 1) with hz_def
  have U := hsmt_face_ne hl i hS _ (hsmt_face_entries o o o o L.2 L.2 L.2)
  set t := solve (evalP (sqMono l i (sqFace i)ᶜ)) (face 1 1 1 1 z z z) with ht_def
  refine ⟨⟨L.1, L.1, L.1, L.1, U.1, U.1, U.1, U.1⟩, fun x hx ↦ ?_⟩
  have hall : ∀ y ∈ ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, z, z, z, z, t, t, t, t] : List K),
      y ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨o, o, o, o, o, o, o, o, o, o, o, L.2, L.2, L.2, L.2, U.2, U.2, U.2, U.2⟩
  have := hall x hx
  simpa using this

/-- **Inversion to the bare face pairing** (any field, `l ≠ 0`):
`sqMono l i U_i ~ C l · homFace l⁻¹ i` under the declared relation, via the constant pullback
`(0, 1, 1, 0)` with the all-ones witness. Project-local. -/
theorem u0DeclEquiv_sqMono_top_inv {l : K} (hl : l ≠ 0) (i : Fin 9) :
    U0DeclEquiv (evalP (sqMono l i (sqFace i)ᶜ)) (evalP (C l * homFace l⁻¹ i)) := by
  have h1 := u0DeclStep_cubePull_const (polyMA_sqMono l i (subset_refl (sqFace i)ᶜ))
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet])
    ⟨_, mobiusPoleWitness_sqMono_top hl i⟩
  rw [cubePull_sqMono_top hl i, one_pow, one_pow, one_mul, one_mul] at h1
  exact Relation.EqvGen.rel _ _ h1

end Witness

/-! ## Face pairings with full monomial content modulo the declared relation -/

section Iff

private theorem hsmt_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

/-- A nonzero scalar multiple is declared-equivalent to the original. -/
private theorem hsmt_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {κ : K} (hκ : κ ≠ 0) :
    U0DeclEquiv (evalP (C κ * P)) (evalP P) :=
  Relation.EqvGen.rel _ _
    ⟨multiAffine_evalP (hsmt_polyMA_C_mul hP κ), multiAffine_evalP hP,
      Or.inl ⟨κ⁻¹, inv_ne_zero hκ, by
        funext f
        simp only [evalP, eval_mul, eval_C]
        rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]⟩⟩

private theorem hsmt_scaled {κ l : K} (hκ : κ ≠ 0) (hl : l ≠ 0) (i : Fin 9) :
    U0DeclEquiv (evalP (C κ * sqMono l i (sqFace i)ᶜ)) (evalP (C l * homFace l⁻¹ i)) :=
  Relation.EqvGen.trans _ _ _
    (hsmt_C_mul (polyMA_sqMono l i (subset_refl (sqFace i)ᶜ)) hκ)
    (u0DeclEquiv_sqMono_top_inv hl i)

/-- **Classification against bare face pairings** (characteristic zero, all scalars nonzero):
`C κ · sqMono l i U_i ~ C κ' · homFace l' j` iff `l' = l⁻¹` and `j ∈ {i, rhoFace i}`.
Project-local (face-pairing kernel with content `X_{U_i}`); not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqMono_top_homFace_iff [CharZero K] {κ κ' l l' : K} (hκ : κ ≠ 0)
    (hκ' : κ' ≠ 0) (hl : l ≠ 0) (hl' : l' ≠ 0) (i j : Fin 9) :
    U0DeclEquiv (evalP (C κ * sqMono l i (sqFace i)ᶜ)) (evalP (C κ' * homFace l' j)) ↔
      l' = l⁻¹ ∧ (j = i ∨ j = rhoFace i) := by
  have hs := hsmt_scaled hκ hl i
  rw [← u0DeclEquiv_homFace_iff hl hκ' hl' i j]
  exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hs) h,
    fun h ↦ Relation.EqvGen.trans _ _ _ hs h⟩

/-- **Classification of the full-content kind** (characteristic zero, all scalars nonzero):
`C κ · sqMono l i U_i ~ C κ' · sqMono l' j U_j` iff `l' = l` and `j ∈ {i, rhoFace i}`.
Project-local (face-pairing kernel with content `X_{U_i}`); not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqMono_top_iff [CharZero K] {κ κ' l l' : K} (hκ : κ ≠ 0)
    (hκ' : κ' ≠ 0) (hl : l ≠ 0) (hl' : l' ≠ 0) (i j : Fin 9) :
    U0DeclEquiv (evalP (C κ * sqMono l i (sqFace i)ᶜ)) (evalP (C κ' * sqMono l' j (sqFace j)ᶜ)) ↔
      l' = l ∧ (j = i ∨ j = rhoFace i) := by
  have hs' := hsmt_scaled hκ' hl' j
  have e : U0DeclEquiv (evalP (C κ * sqMono l i (sqFace i)ᶜ))
      (evalP (C κ' * sqMono l' j (sqFace j)ᶜ)) ↔
      U0DeclEquiv (evalP (C κ * sqMono l i (sqFace i)ᶜ)) (evalP (C l' * homFace l'⁻¹ j)) :=
    ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h hs',
      fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hs')⟩
  rw [e, u0DeclEquiv_sqMono_top_homFace_iff hκ hl' hl (inv_ne_zero hl') i j, inv_inj]

end Iff

end

end IntegrableSystems.CubeType.HomRedSqMonoTop
