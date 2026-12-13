module

public import IntegrableSystems.Classification.CubeTypeHomRedSqPull
public import IntegrableSystems.Classification.CubeTypeN2ProdPairGen
public import IntegrableSystems.Classification.CubeTypeHomRedSqQuadRes

/-!
# Face pairings with cubic content: inversion of the linear kind

Blueprint chapter `Classification_CubeTypeHomRedSqPullInv` (queue Q18, O2-E (b2)).

* `antiSq_eq`: the anti-diagonal shape is `l` times the face pairing with parameter `l⁻¹` and
  general multi-affine cubic content on `U_i`.
* `exists_mobiusPoleWitness_sqLin`: every face-pairing datum with linear content has a Möbius
  pole witness at `(a, c) = (0, 1)` (`K` infinite).
* `u0DeclEquiv_sqLin_inv`: `sqLin l i a ~ antiSq l i a` (`K` infinite).
* `u0DeclEquiv_antiSq_iff`, `u0DeclEquiv_sqLin_antiSq_iff`: the classification of the cubic
  content kind modulo `U0DeclEquiv` (characteristic zero, no witness hypothesis).

Scope: one kind of the reducible list (face pairing × cubic content on `U_i`). Not a
classification of reducible forms, not O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqPullInv

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedSqPull

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the cubic-content kind -/

section Kind

/-- Copy of the private `HomRedSqMono.hsm_homFaceStar`:
`homFaceStar l i = C l * homFace l⁻¹ i` for `l ≠ 0`. -/
private theorem hspi_homFaceStar (l : K) (i : Fin 9) (hl : l ≠ 0) :
    homFaceStar l i = C l * homFace l⁻¹ i := by
  have e1 : homFaceStar l i = X (sqV i) * X (sqW i) + C l * X (sqU i) * X 7 := by
    fin_cases i <;> rfl
  have e2 : homFace l⁻¹ i = X (sqU i) * X 7 + C l⁻¹ * X (sqV i) * X (sqW i) := by
    fin_cases i <;> rfl
  rw [e1, e2, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hl, C_1]
  ring

/-- **The cubic-content kind** (any field, `l ≠ 0`): `antiSq l i a` is `l` times the face pairing
with parameter `l⁻¹` and the general multi-affine cubic content on `U_i`. Project-local (Q18);
not O2-complete, not BHCC. -/
theorem antiSq_eq {l : K} (hl : l ≠ 0) (i : Fin 9) (a : Fin 8 → K) :
    antiSq l i a = C l * (homFace l⁻¹ i *
      ∑ s ∈ (sqFace i)ᶜ, C (a s) * ∏ t ∈ (sqFace i)ᶜ.erase s, X t) := by
  rw [antiSq, hspi_homFaceStar l i hl, mul_assoc]

end Kind

/-! ## Project-local Mathlib supplement — pole witnesses for linear content -/

section Witness

/-- Copy of the private `HomRedSqQuadRes.hsqr_homFace_uvw`. -/
private theorem hspi_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

/-- Copy of the private `HomRedSqQuadRes.hsqr_facts`. -/
private theorem hspi_facts (i : Fin 9) :
    (7 : Fin 8) ∈ sqFace i ∧ sqU i ≠ 7 ∧ sqV i ≠ 7 ∧ sqW i ≠ 7 := by
  revert i; decide

/-- Linear content vanishing on the face does not see the top slot (adapted from the private
`HomRedSqQuadRes.hsqr_eval_quadPoly_update`). -/
private theorem hspi_eval_linPoly_update {i : Fin 9} {a : Fin 8 → K}
    (ha : ∀ s ∈ sqFace i, a s = 0) (f : Fin 8 → K) (y : K) :
    eval (update f 7 y) (linPoly a) = eval f (linPoly a) := by
  have h7 := (hspi_facts i).1
  simp only [linPoly, map_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s = 7
  · subst hs; simp [ha _ h7]
  · simp only [eval_mul, eval_C, eval_X, update_of_ne hs]

/-- Evaluation along the top slot (adapted from `HomRedSqQuadRes.eval_sqQuad_update`). -/
private theorem hspi_eval_update (l : K) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ sqFace i, a s = 0) (f : Fin 8 → K) (y : K) :
    evalP (sqLin l i a) (update f 7 y) =
      (f (sqU i) * y + l * f (sqV i) * f (sqW i)) * eval f (linPoly a) := by
  obtain ⟨-, hu, hv, hw⟩ := hspi_facts i
  rw [evalP, sqLin, eval_mul, hspi_eval_linPoly_update ha, hspi_homFace_uvw]
  simp only [eval_add, eval_mul, eval_X, eval_C, update_self, update_of_ne hu,
    update_of_ne hv, update_of_ne hw]

/-- The slope (adapted from the private `HomRedSqQuadRes.hsqr_slope`). -/
private theorem hspi_slope (l : K) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ sqFace i, a s = 0) (f : Fin 8 → K) :
    slope (evalP (sqLin l i a)) f = f (sqU i) * eval f (linPoly a) := by
  rw [slope, hspi_eval_update l i ha, hspi_eval_update l i ha]; ring

/-- Nonzero solved value from a nonzero slope (adapted from the private
`HomRedSqQuadRes.hsqr_face_ne` and `hsqr_solve_ne`). -/
private theorem hspi_solve_ne {l : K} (hl : l ≠ 0) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ sqFace i, a s = 0) (f : Fin 8 → K)
    (hf : ∀ k, k ≠ 7 → f k ≠ 0) (hs : slope (evalP (sqLin l i a)) f ≠ 0) :
    solve (evalP (sqLin l i a)) f ≠ 0 := by
  obtain ⟨-, -, hv, hw⟩ := hspi_facts i
  have hB : eval f (linPoly a) ≠ 0 := by
    rw [hspi_slope l i ha] at hs; exact right_ne_zero_of_mul hs
  rw [solve, hspi_eval_update l i ha]
  refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ?_ hB)) hs
  simp only [mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero hl (hf _ hv)) (hf _ hw)

/-- Copy of the private `HomRedSqQuadRes.hsqr_face_entries'`. -/
private theorem hspi_face_entries {a b c d e f g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∀ k, k ≠ 7 → face a b c d e f g k ≠ 0 := by
  intro k hk
  fin_cases k <;> simp_all [face]

/-- On a regular packet with nonzero initial values, all nineteen values are nonzero (adapted
from the private `HomRedSqQuadRes.hsqr_poles`). -/
private theorem hspi_poles {l : K} (hl : l ≠ 0) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ sqFace i, a s = 0) (v : Initial K) (h : v.AllNonzero)
    (hreg : v.EightSlopeRegular (evalP (sqLin l i a))) :
    ∀ x ∈ v.poleValues (evalP (sqLin l i a)), x ≠ 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a12, a13, a14, a23, a24, a34⟩ := h
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hreg
  have l1 := hspi_solve_ne hl i ha _ (hspi_face_entries a0 a1 a2 a3 a12 a13 a23) r1
  have l2 := hspi_solve_ne hl i ha _ (hspi_face_entries a0 a1 a2 a4 a12 a14 a24) r2
  have l3 := hspi_solve_ne hl i ha _ (hspi_face_entries a0 a1 a3 a4 a13 a14 a34) r3
  have l4 := hspi_solve_ne hl i ha _ (hspi_face_entries a0 a2 a3 a4 a23 a24 a34) r4
  have u1 := hspi_solve_ne hl i ha _ (hspi_face_entries a1 a12 a13 a14 l1 l2 l3) r5
  have u2 := hspi_solve_ne hl i ha _ (hspi_face_entries a2 a12 a23 a24 l1 l2 l4) r6
  have u3 := hspi_solve_ne hl i ha _ (hspi_face_entries a3 a13 a23 a34 l1 l3 l4) r7
  have u4 := hspi_solve_ne hl i ha _ (hspi_face_entries a4 a14 a24 a34 l2 l3 l4) r8
  intro x hx
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **A pole witness for every face-pairing datum with linear content** (`K` infinite,
`SqLData l i a`): a generic packet is eight-slope regular (generic agreement of
`linPoly a · homFace l i`) and avoids the pole `x = 0`. Project-local (Q18); not O2-complete,
not BHCC. -/
theorem exists_mobiusPoleWitness_sqLin [Infinite K] {l : K} {i : Fin 9} {a : Fin 8 → K}
    (hd : SqLData l i a) : ∃ v, MobiusPoleWitness (evalP (sqLin l i a)) 0 1 v := by
  obtain ⟨hl, ha, ha0⟩ := hd
  have hMA : PolyMA (linPoly a * homFace l i) := by
    rw [mul_comm]; exact polyMA_sqLin l i ha
  have hGA := (genericAgree_linPoly_mul_homFace_iff hl i a hMA).mpr ha0
  rw [mul_comm] at hGA
  obtain ⟨g, hg, hgood⟩ := hGA
  have hg' : g * ∏ k : Fin 11, (X k : MvPolynomial (Fin 11) K) ≠ 0 :=
    mul_ne_zero hg (prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k)
  obtain ⟨z, hz⟩ : ∃ z : Fin 11 → K, eval z (g * ∏ k : Fin 11, X k) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg' (MvPolynomial.funext fun z ↦ by rw [hcon z, map_zero])
  rw [eval_mul, eval_prod] at hz
  have h0 : ∀ k, z k ≠ 0 := fun k ↦ by
    have := (prod_ne_zero_iff.mp (right_ne_zero_of_mul hz)) k (mem_univ k)
    simpa using this
  have hreg := (hgood z (left_ne_zero_of_mul hz)).1
  refine ⟨initialOfCoords z, hreg, fun x hx ↦ ?_⟩
  have := hspi_poles hl i ha (initialOfCoords z)
    ⟨h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10⟩ hreg x hx
  simpa using this

end Witness

/-! ## Inversion and classification -/

section Inv

/-- **Inversion** (`K` infinite, `SqLData l i a`): `sqLin l i a ~ antiSq l i a` under
`U0DeclEquiv`, by the constant pullback `(0, 1, 1, 0)` with the witness of
`exists_mobiusPoleWitness_sqLin`. Project-local (Q18); not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqLin_inv [Infinite K] {l : K} {i : Fin 9} {a : Fin 8 → K}
    (hd : SqLData l i a) :
    U0DeclEquiv (evalP (sqLin l i a)) (evalP (antiSq l i a)) := by
  have h1 := u0DeclStep_cubePull_const (polyMA_sqLin l i hd.2.1)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet])
    (exists_mobiusPoleWitness_sqLin hd)
  rw [cubePull_sqLin_anti l i hd.2.1] at h1
  simp only [one_pow, mul_one, C_1, one_mul] at h1
  exact Relation.EqvGen.rel _ _ h1

/-- **The cubic-content kind, classified** (characteristic zero, both data, no witness
hypothesis): `antiSq l i a ~ antiSq l' i' b` iff `SQOrbit l i a l' i' b`. Project-local (Q18);
not O2-complete, not BHCC. -/
theorem u0DeclEquiv_antiSq_iff [CharZero K] {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K}
    (hd : SqLData l i a) (hd' : SqLData l' i' b) :
    U0DeclEquiv (evalP (antiSq l i a)) (evalP (antiSq l' i' b)) ↔ SQOrbit l i a l' i' b := by
  have h1 := u0DeclEquiv_sqLin_inv hd
  have h2 := u0DeclEquiv_sqLin_inv hd'
  rw [← u0DeclEquiv_sqLin_iff hd hd']
  constructor
  · intro h
    exact Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ h2))
  · intro h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1)
      (Relation.EqvGen.trans _ _ _ h h2)

/-- **Linear against cubic content** (characteristic zero, both data, no witness hypothesis):
`sqLin l i a ~ antiSq l' i' b` iff `SQOrbit l i a l' i' b`. Project-local (Q18); not
O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqLin_antiSq_iff [CharZero K] {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K}
    (hd : SqLData l i a) (hd' : SqLData l' i' b) :
    U0DeclEquiv (evalP (sqLin l i a)) (evalP (antiSq l' i' b)) ↔ SQOrbit l i a l' i' b := by
  have h2 := u0DeclEquiv_sqLin_inv hd'
  rw [← u0DeclEquiv_sqLin_iff hd hd']
  constructor
  · intro h
    exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ h2)
  · intro h
    exact Relation.EqvGen.trans _ _ _ h h2

end Inv

end

end IntegrableSystems.CubeType.HomRedSqPullInv
