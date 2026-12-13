module

public import IntegrableSystems.Classification.CubeTypeHomRedSqQuad

/-!
# Face pairings with quadratic content: pole witnesses and resonant content

Blueprint chapter `Classification_CubeTypeHomRedSqQuadRes` (queue Q18 k2, O2-E (b2)).

Scope: Möbius pole witnesses (with `(a, c) = (0, 1)`) for the face pairings with quadratic
content `sqQuad l i q = homFace l i · quadPoly q`, one kind of the reducible list. The witness is
an explicit hypothesis of the inversion step of that kind; it is produced here for the all-ones
datum under explicit nondegeneracy conditions. Not a classification of reducible forms, not
O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqQuadRes

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedSqQuad
open IntegrableSystems.CubeType.HomRedSqMono (onesInitial)
open IntegrableSystems.CubeType.HomRedQuadPull (quadPoly coeff_quadPoly facePull_quadPoly)
open IntegrableSystems.CubeType.HomRedFactor (facePull)
open IntegrableSystems.CubeType.HomRedEdgeQuad (rowSum quadTot)
open IntegrableSystems.CubeType.HomRedSqPull (sqFace sqPerm sqSign sqU sqV sqW)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — pole witnesses for quadratic content -/

section Eval

private theorem hsqr_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

private theorem hsqr_facts (i : Fin 9) :
    (7 : Fin 8) ∈ sqFace i ∧ sqU i ≠ 7 ∧ sqV i ≠ 7 ∧ sqW i ≠ 7 := by
  revert i; decide

private theorem hsqr_eval_quadPoly_update {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (f : Fin 8 → K) (y : K) :
    eval (update f 7 y) (quadPoly q) = eval f (quadPoly q) := by
  have h7 := (hsqr_facts i).1
  simp only [quadPoly, map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hs7 : s ≠ 7 := fun h ↦ hs (h ▸ h7)
      have ht7 : t ≠ 7 := fun h ↦ ht (h ▸ h7)
      simp only [eval_mul, eval_C, eval_X, update_of_ne hs7, update_of_ne ht7]
  · rfl

/-- **Evaluation along the top slot**: `sqQuad l i q (update f 7 y) = (f_u y + l f_v f_w) · B(f)`
for `q` supported off the face of `i` (any field). Project-local (Q18). -/
theorem eval_sqQuad_update (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (f : Fin 8 → K) (y : K) :
    evalP (sqQuad l i q) (update f 7 y) =
      (f (sqU i) * y + l * f (sqV i) * f (sqW i)) * eval f (quadPoly q) := by
  obtain ⟨-, hu, hv, hw⟩ := hsqr_facts i
  rw [evalP, sqQuad, eval_mul, hsqr_eval_quadPoly_update hU, hsqr_homFace_uvw]
  simp only [eval_add, eval_mul, eval_X, eval_C, update_self, update_of_ne hu,
    update_of_ne hv, update_of_ne hw]

private theorem hsqr_slope (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (f : Fin 8 → K) :
    slope (evalP (sqQuad l i q)) f = f (sqU i) * eval f (quadPoly q) := by
  rw [slope, eval_sqQuad_update l i hU, eval_sqQuad_update l i hU]; ring

/-- On a face with nonzero entries and nonzero content, the slope and the solved value are
nonzero. -/
private theorem hsqr_face_ne {l : K} (hl : l ≠ 0) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (f : Fin 8 → K)
    (hf : ∀ k, k ≠ 7 → f k ≠ 0) (hB : eval f (quadPoly q) ≠ 0) :
    slope (evalP (sqQuad l i q)) f ≠ 0 ∧ solve (evalP (sqQuad l i q)) f ≠ 0 := by
  obtain ⟨-, hu, hv, hw⟩ := hsqr_facts i
  have hsl0 : slope (evalP (sqQuad l i q)) f ≠ 0 := by
    rw [hsqr_slope l i hU]; exact mul_ne_zero (hf _ hu) hB
  refine ⟨hsl0, ?_⟩
  rw [solve, eval_sqQuad_update l i hU]
  refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ?_ hB)) hsl0
  simp only [mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero hl (hf _ hv)) (hf _ hw)

/-- The solved value on a face with nonzero `f_u` and nonzero content is `-l f_v f_w / f_u`. -/
private theorem hsqr_solve_eq (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (f : Fin 8 → K)
    (hu0 : f (sqU i) ≠ 0) (hB : eval f (quadPoly q) ≠ 0) :
    solve (evalP (sqQuad l i q)) f = -(l * f (sqV i) * f (sqW i)) / f (sqU i) := by
  rw [solve, hsqr_slope l i hU, eval_sqQuad_update l i hU]
  field_simp
  ring

/-- Content at a point equal to `z` at `pairSlot i` and `1` elsewhere on `U_i`. -/
private theorem hsqr_eval_B {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hdiag : ∀ s, q s s = 0) (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i)
    (f : Fin 8 → K) (z : K) (hf : ∀ s, s ∉ sqFace i → f s = if s = pairSlot i then z else 1) :
    eval f (quadPoly q) = quadTot q + (z - 1) * rowSum q (pairSlot i) := by
  set m := pairSlot i
  have hterm : ∀ s t : Fin 8, (if s < t then q s t * (f s * f t) else 0) =
      (if s < t then q s t else 0) + (z - 1) * ((if s = m then (if m < t then q m t else 0)
        else 0) + (if t = m then (if s < m then q m s else 0) else 0)) := by
    intro s t
    by_cases hq : q s t = 0
    · have hq' : q t s = 0 := by rw [← hsym]; exact hq
      by_cases hs : s = m <;> by_cases ht : t = m
      · simp [hs, ht]
      · rw [hs] at hq; simp [hs, ht, hq]
      · rw [ht] at hq hq'; simp [hs, ht, hq, hq']
      · simp [hs, ht, hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      rw [hf s hs, hf t ht]
      by_cases hsm : s = m <;> by_cases htm : t = m
      · subst hsm; subst htm; simp
      · subst hsm; split_ifs <;> simp_all; ring
      · subst htm; split_ifs <;> simp_all [hsym m s]; ring
      · split_ifs <;> simp_all
  have hpair : ∀ t : Fin 8, (if m < t then q m t else 0) + (if t < m then q m t else 0) =
      q m t := by
    intro t
    rcases lt_trichotomy m t with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [hdiag]
    · simp [h, not_lt.mpr h.le]
  simp only [quadPoly, map_sum]
  have hev : ∀ s t : Fin 8, eval f (if s < t then C (q s t) * (X s * X t) else 0) =
      if s < t then q s t * (f s * f t) else 0 := by
    intro s t; split_ifs <;> simp
  simp only [hev, hterm, sum_add_distrib, ← mul_sum]
  rw [quadTot, rowSum, ← sum_congr rfl fun t _ ↦ hpair t, sum_add_distrib]
  congr 2
  rw [sum_comm]
  simp

end Eval

section Ones

private theorem hsqr_compl_slots :
    ∀ (i : Fin 9) (s : Fin 8), s ∉ sqFace i →
      (s.val < 4 ∧ s ≠ pairSlot i) ∨ (s = pairSlot i ∧ 4 ≤ s.val ∧ s.val < 7) := by
  decide

private theorem hsqr_face_low (z : K) :
    ∀ s : Fin 8, (s.val < 4 → face 1 1 1 1 z z z s = 1) ∧
      (4 ≤ s.val → s.val < 7 → face 1 1 1 1 z z z s = z) := by
  intro s; fin_cases s <;> simp [face]

private theorem hsqr_face_upper {i : Fin 9} (z : K) :
    ∀ s, s ∉ sqFace i → face 1 1 1 1 z z z s = if s = pairSlot i then z else 1 := by
  intro s hs
  rcases hsqr_compl_slots i s hs with ⟨h4, hne⟩ | ⟨heq, h4, h7⟩
  · simp only [hne, ↓reduceIte]; exact (hsqr_face_low z s).1 h4
  · simp only [heq, ↓reduceIte]; exact heq ▸ (hsqr_face_low z s).2 h4 h7

private theorem hsqr_face_entries {z : K} (hz : z ≠ 0) :
    ∀ k, k ≠ 7 → face 1 1 1 1 z z z k ≠ 0 := by
  intro k hk
  fin_cases k <;> simp_all [face]

private theorem hsqr_face_one : ∀ k : Fin 8, k ≠ 7 → face (1 : K) 1 1 1 1 1 1 k = 1 := by
  intro k hk
  fin_cases k <;> simp_all [face]

/-- **The all-ones witness** for `sqQuad l i q` and the Möbius map with `(a, c) = (0, 1)` (any
field; `l ≠ 0`, `q` symmetric with zero diagonal and supported off the face of `i`,
`quadTot q ≠ 0` and `quadTot q ≠ (1 + l) · rowSum q (pairSlot i)`). The zero-diagonal hypothesis
is needed: `rowSum` counts the diagonal while `quadPoly` does not. Project-local (Q18). -/
theorem mobiusPoleWitness_sqQuad_ones {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hl : l ≠ 0) (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hsupp : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (hτ : quadTot q ≠ 0)
    (hτ' : quadTot q ≠ (1 + l) * rowSum q (pairSlot i)) :
    MobiusPoleWitness (evalP (sqQuad l i q)) 0 1 onesInitial := by
  have o : (1 : K) ≠ 0 := one_ne_zero
  obtain ⟨-, hu, hv, hw⟩ := hsqr_facts i
  have hBL : eval (face 1 1 1 1 1 1 1 : Fin 8 → K) (quadPoly q) = quadTot q := by
    rw [hsqr_eval_B hsym hdiag hsupp _ 1 fun s hs ↦ by
      rw [hsqr_face_upper (i := i) (1 : K) s hs, ite_self]]
    ring
  have hBL0 : eval (face 1 1 1 1 1 1 1 : Fin 8 → K) (quadPoly q) ≠ 0 := hBL ▸ hτ
  have L := hsqr_face_ne hl i hsupp _ (hsqr_face_entries o) hBL0
  set z := solve (evalP (sqQuad l i q)) (face 1 1 1 1 1 1 1) with hz_def
  have hz : z = -l := by
    rw [hz_def, hsqr_solve_eq l i hsupp _ (hsqr_face_entries o _ hu) hBL0,
      hsqr_face_one _ hu, hsqr_face_one _ hv, hsqr_face_one _ hw]
    ring
  have hBU : eval (face 1 1 1 1 z z z : Fin 8 → K) (quadPoly q) ≠ 0 := by
    rw [hsqr_eval_B hsym hdiag hsupp _ z (hsqr_face_upper (i := i) z), hz]
    intro h
    exact hτ' (by linear_combination h)
  have U := hsqr_face_ne hl i hsupp _ (hsqr_face_entries L.2) hBU
  set t := solve (evalP (sqQuad l i q)) (face 1 1 1 1 z z z) with ht_def
  refine ⟨⟨L.1, L.1, L.1, L.1, U.1, U.1, U.1, U.1⟩, fun x hx ↦ ?_⟩
  have hall : ∀ y ∈ ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, z, z, z, z, t, t, t, t] : List K),
      y ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨o, o, o, o, o, o, o, o, o, o, o, L.2, L.2, L.2, L.2, U.2, U.2, U.2, U.2⟩
  have := hall x hx
  simpa using this

end Ones

section Crit

/-- **The resonant datum**: the symmetric datum with value `1` at the pair
`{compTrip i 0, pairSlot i}`, value `l` at `{compTrip i 1, compTrip i 2}` and `0` elsewhere, so
that `quadPoly (critQ l i) = compPair l i`. Project-local (Q18). -/
def critQ (l : K) (i : Fin 9) (s t : Fin 8) : K :=
  if (s = compTrip i 0 ∧ t = pairSlot i) ∨ (s = pairSlot i ∧ t = compTrip i 0) then 1
  else if (s = compTrip i 1 ∧ t = compTrip i 2) ∨ (s = compTrip i 2 ∧ t = compTrip i 1) then l
  else 0

private theorem hsqr_crit_facts (i : Fin 9) :
    compTrip i 0 ≠ pairSlot i ∧ compTrip i 1 ≠ compTrip i 2 ∧
      compTrip i 0 ∉ sqFace i ∧ pairSlot i ∉ sqFace i ∧ compTrip i 1 ∉ sqFace i ∧
        compTrip i 2 ∉ sqFace i := by
  revert i; decide

/-- **The content of the resonant datum is the mirror pairing**: `quadPoly (critQ l i) =
compPair l i`. Any field. Project-local (Q18). -/
theorem quadPoly_critQ (l : K) (i : Fin 9) : quadPoly (critQ l i) = compPair l i := by
  fin_cases i <;>
    simp [quadPoly, critQ, compPair, compTrip, pairSlot, Fin.sum_univ_eight] <;> ring

/-- **The resonant datum is a datum of the kind** (`l ≠ 0`). Any field. Project-local (Q18). -/
theorem sqQData_critQ {l : K} (hl : l ≠ 0) (i : Fin 9) : SqQData l i (critQ l i) := by
  obtain ⟨hkm, hab, hk, hm, ha, hb⟩ := hsqr_crit_facts i
  refine ⟨hl, fun s t ↦ ?_, fun s ↦ ?_, fun s t h ↦ ?_,
    ⟨compTrip i 0, pairSlot i, by simp [critQ]⟩⟩
  · have e1 : ((s = compTrip i 0 ∧ t = pairSlot i) ∨ (s = pairSlot i ∧ t = compTrip i 0)) ↔
        ((t = compTrip i 0 ∧ s = pairSlot i) ∨ (t = pairSlot i ∧ s = compTrip i 0)) := by
      tauto
    have e2 : ((s = compTrip i 1 ∧ t = compTrip i 2) ∨ (s = compTrip i 2 ∧ t = compTrip i 1)) ↔
        ((t = compTrip i 1 ∧ s = compTrip i 2) ∨ (t = compTrip i 2 ∧ s = compTrip i 1)) := by
      tauto
    simp only [critQ, e1, e2]
  · have e1 : ¬((s = compTrip i 0 ∧ s = pairSlot i) ∨ (s = pairSlot i ∧ s = compTrip i 0)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hkm (h1 ▸ h2)
      · exact hkm (h2 ▸ h1)
    have e2 : ¬((s = compTrip i 1 ∧ s = compTrip i 2) ∨
        (s = compTrip i 2 ∧ s = compTrip i 1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hab (h1 ▸ h2)
      · exact hab (h2 ▸ h1)
    simp only [critQ, e1, e2, ite_false]
  · unfold critQ at h
    split_ifs at h with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hk, hm⟩
      · exact ⟨hm, hk⟩
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb⟩
      · exact ⟨hb, ha⟩
    · exact absurd rfl h

private theorem hsqr_quadPoly_smul (c : K) (q : Fin 8 → Fin 8 → K) :
    quadPoly (fun s t ↦ c * q s t) = C c * quadPoly q := by
  simp only [quadPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp [C_mul, mul_assoc]

private theorem hsqr_isHomogeneous_quadPoly (q : Fin 8 → Fin 8 → K) :
    (quadPoly q).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ fun s _ ↦ IsHomogeneous.sum _ _ _ fun t _ ↦ ?_
  split_ifs
  · exact ((isHomogeneous_X K s).mul (isHomogeneous_X K t)).C_mul _
  · exact isHomogeneous_zero _ _ _

/-- The content is a multiple of the mirror pairing only for a multiple of the resonant datum. -/
private theorem hsqr_not_compPair {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hres : ∀ c : K, q ≠ fun s t ↦ c * critQ l i s t) :
    ∀ c : K, quadPoly q ≠ C c * compPair l i := by
  obtain ⟨hl, hsym, hdiag, -, -⟩ := hd
  obtain ⟨-, hcsym, hcdiag, -, -⟩ := sqQData_critQ hl i
  intro c h
  rw [← quadPoly_critQ, ← hsqr_quadPoly_smul] at h
  refine hres c (funext fun s ↦ funext fun t ↦ ?_)
  by_cases hst : s = t
  · subst hst; rw [hdiag, hcdiag, mul_zero]
  · have h1 := coeff_quadPoly hsym hst
    have h2 := coeff_quadPoly (q := fun s t ↦ c * critQ l i s t)
      (fun s t ↦ by rw [hcsym]) hst
    rw [h] at h1
    exact h1.symm.trans h2

private theorem hsqr_solve_ne {l : K} (hl : l ≠ 0) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (f : Fin 8 → K)
    (hf : ∀ k, k ≠ 7 → f k ≠ 0) (hs : slope (evalP (sqQuad l i q)) f ≠ 0) :
    solve (evalP (sqQuad l i q)) f ≠ 0 := by
  have hB : eval f (quadPoly q) ≠ 0 := by
    rw [hsqr_slope l i hU] at hs; exact right_ne_zero_of_mul hs
  exact (hsqr_face_ne hl i hU f hf hB).2

private theorem hsqr_face_entries' {a b c d e f g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∀ k, k ≠ 7 → face a b c d e f g k ≠ 0 := by
  intro k hk
  fin_cases k <;> simp_all [face]

/-- On a regular packet with nonzero initial values, all nineteen values are nonzero. -/
private theorem hsqr_poles {l : K} (hl : l ≠ 0) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (v : Initial K) (h : v.AllNonzero)
    (hreg : v.EightSlopeRegular (evalP (sqQuad l i q))) :
    ∀ x ∈ v.poleValues (evalP (sqQuad l i q)), x ≠ 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a12, a13, a14, a23, a24, a34⟩ := h
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hreg
  have l1 := hsqr_solve_ne hl i hU _ (hsqr_face_entries' a0 a1 a2 a3 a12 a13 a23) r1
  have l2 := hsqr_solve_ne hl i hU _ (hsqr_face_entries' a0 a1 a2 a4 a12 a14 a24) r2
  have l3 := hsqr_solve_ne hl i hU _ (hsqr_face_entries' a0 a1 a3 a4 a13 a14 a34) r3
  have l4 := hsqr_solve_ne hl i hU _ (hsqr_face_entries' a0 a2 a3 a4 a23 a24 a34) r4
  have u1 := hsqr_solve_ne hl i hU _ (hsqr_face_entries' a1 a12 a13 a14 l1 l2 l3) r5
  have u2 := hsqr_solve_ne hl i hU _ (hsqr_face_entries' a2 a12 a23 a24 l1 l2 l4) r6
  have u3 := hsqr_solve_ne hl i hU _ (hsqr_face_entries' a3 a13 a23 a34 l1 l3 l4) r7
  have u4 := hsqr_solve_ne hl i hU _ (hsqr_face_entries' a4 a14 a24 a34 l2 l3 l4) r8
  intro x hx
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **A pole witness for every non-resonant datum** (`K` infinite, `SqQData l i q`, `q` not a
pointwise multiple of the resonant datum `critQ l i`): a generic packet is eight-slope regular
(the content is not a multiple of the mirror pairing) and avoids the pole `x = 0`. The resonant
datum is one explicit line of data. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem exists_mobiusPoleWitness_sqQuad [Infinite K] {l : K} {i : Fin 9}
    {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hres : ∀ c : K, q ≠ fun s t ↦ c * critQ l i s t) :
    ∃ v, MobiusPoleWitness (evalP (sqQuad l i q)) 0 1 v := by
  have hl := hd.1
  have hU := hd.2.2.2.1
  have hMA : PolyMA (quadPoly q * homFace l i) := by
    rw [mul_comm]; exact polyMA_sqQuad l i hU
  have hA : ∀ s ∈ (homFace l i).vars, s ∉ (quadPoly q).vars := fun s hs hs' ↦
    mem_compl.mp (vars_quadPoly_subset_compl hU hs') (HomRedSqPull.vars_homFace_subset l i hs)
  have hGA := (genericAgree_mul_homFace_iff_compPair hl i (hsqr_isHomogeneous_quadPoly q) hA
    hMA).mpr (hsqr_not_compPair hd hres)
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
  have := hsqr_poles hl i hU (initialOfCoords z)
    ⟨h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10⟩ hreg x hx
  simpa using this

end Crit

section NoReg

/-- The quartic `N_p N_q D_r D_s + l N_r N_s D_p D_q` with `N = αX + β`, `D = γX + δ`. -/
private def resA (l α β γ δ p q r s : K) : K :=
  (α * p + β) * (α * q + β) * ((γ * r + δ) * (γ * s + δ)) +
    l * ((α * r + β) * (α * s + β)) * ((γ * p + δ) * (γ * q + δ))

private theorem hsqr_crit_slots (i : Fin 9) :
    compTrip i 0 < pairSlot i ∧ compTrip i 1 < compTrip i 2 ∧
      compTrip i 0 ≠ compTrip i 1 ∧ compTrip i 0 ≠ compTrip i 2 ∧
      pairSlot i ≠ compTrip i 1 ∧ pairSlot i ≠ compTrip i 2 ∧
      (sqFace i)ᶜ \ {compTrip i 0, pairSlot i} = {compTrip i 1, compTrip i 2} ∧
      (sqFace i)ᶜ \ {compTrip i 1, compTrip i 2} = {compTrip i 0, pairSlot i} ∧
      compTrip i 0 ≠ 7 ∧ pairSlot i ≠ 7 ∧ compTrip i 1 ≠ 7 ∧ compTrip i 2 ≠ 7 := by
  revert i; decide

private theorem hsqr_crit_supp {l : K} (hl : l ≠ 0) (i : Fin 9) :
    ∀ s t, critQ l i s t ≠ 0 → s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ := fun s t h ↦ by
  simpa only [mem_compl] using (sqQData_critQ hl i).2.2.2.1 s t h

private theorem hsqr_facePull_crit {l : K} (hl : l ≠ 0) (i : Fin 9) (α β γ δ : K) :
    facePull (sqFace i)ᶜ (fun _ ↦ (α, β, γ, δ)) (quadPoly (critQ l i)) =
      (C α * X (compTrip i 0) + C β) * (C α * X (pairSlot i) + C β) *
          ((C γ * X (compTrip i 1) + C δ) * (C γ * X (compTrip i 2) + C δ)) +
        C l * ((C α * X (compTrip i 1) + C β) * (C α * X (compTrip i 2) + C β)) *
          ((C γ * X (compTrip i 0) + C δ) * (C γ * X (pairSlot i) + C δ)) := by
  obtain ⟨hkm, hab, hka, hkb, hma, hmb, hd1, hd2, -⟩ := hsqr_crit_slots i
  rw [facePull_quadPoly (hsqr_crit_supp hl i) α β γ δ]
  set k := compTrip i 0
  set m := pairSlot i
  set a := compTrip i 1
  set b := compTrip i 2
  set P : Fin 8 → Fin 8 → MvPolynomial (Fin 8) K := fun s t ↦
    (C α * X s + C β) * (C α * X t + C β) * ∏ u ∈ (sqFace i)ᶜ \ {s, t}, (C γ * X u + C δ)
    with hP
  have hterm : ∀ s t : Fin 8, (if s < t then C (critQ l i s t) * ((C α * X s + C β) *
      (C α * X t + C β)) * ∏ u ∈ (sqFace i)ᶜ \ {s, t}, (C γ * X u + C δ) else 0) =
      (if t = m then (if s = k then P k m else 0) else 0) +
        (if t = b then (if s = a then C l * P a b else 0) else 0) := by
    intro s t
    have hc : critQ l i s t = if (s = k ∧ t = m) ∨ (s = m ∧ t = k) then 1
        else if (s = a ∧ t = b) ∨ (s = b ∧ t = a) then l else 0 := rfl
    rw [hc]
    by_cases hA : (s = k ∧ t = m) ∨ (s = m ∧ t = k)
    · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hkm, hmb, hP]
      · simp [not_lt.mpr hkm.le, hkm.ne', hma]
    · by_cases hB : (s = a ∧ t = b) ∨ (s = b ∧ t = a)
      · rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hab, hmb.symm, hP, mul_assoc, hma.symm]
        · simp [not_lt.mpr hab.le, hma.symm, hab.ne']
      · have e1 : (if t = m then (if s = k then P k m else 0) else 0) = 0 := by
          by_cases h1 : t = m
          · simp only [h1, ↓reduceIte, ite_eq_right_iff]
            exact fun h2 ↦ absurd (Or.inl ⟨h2, h1⟩) hA
          · simp only [h1, ↓reduceIte]
        have e2 : (if t = b then (if s = a then C l * P a b else 0) else 0) = 0 := by
          by_cases h1 : t = b
          · simp only [h1, ↓reduceIte, ite_eq_right_iff]
            exact fun h2 ↦ absurd (Or.inl ⟨h2, h1⟩) hB
          · simp only [h1, ↓reduceIte]
        rw [e1, e2, add_zero]
        simp only [hA, hB, ↓reduceIte, map_zero, zero_mul, ite_self]
  simp only [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hP, hd1, hd2,
    prod_pair hab.ne, prod_pair hkm.ne]
  ring

private theorem hsqr_eval_crit {l : K} (hl : l ≠ 0) (i : Fin 9) (c α β γ δ : K)
    (f : Fin 8 → K) :
    evalP (C c * cubePull (sqQuad l i (critQ l i)) (fun _ ↦ (α, β, γ, δ))) f =
      c * resA l α β γ δ (f (sqU i)) (f 7) (f (sqV i)) (f (sqW i)) *
        resA l α β γ δ (f (compTrip i 0)) (f (pairSlot i)) (f (compTrip i 1))
          (f (compTrip i 2)) := by
  rw [evalP, eval_mul, eval_C, cubePull_sqQuad_facePull l i (sqQData_critQ hl i).2.2.2.1,
    eval_mul, HomRedSqPull.facePull_homFace, hsqr_facePull_crit hl]
  simp only [eval_add, eval_mul, eval_C, eval_X, resA]
  ring

private theorem hsqr_slope_crit {l : K} (hl : l ≠ 0) (i : Fin 9) (c α β γ δ : K)
    (f : Fin 8 → K) :
    slope (evalP (C c * cubePull (sqQuad l i (critQ l i)) (fun _ ↦ (α, β, γ, δ)))) f =
      c * (resA l α β γ δ (f (sqU i)) 1 (f (sqV i)) (f (sqW i)) -
          resA l α β γ δ (f (sqU i)) 0 (f (sqV i)) (f (sqW i))) *
        resA l α β γ δ (f (compTrip i 0)) (f (pairSlot i)) (f (compTrip i 1))
          (f (compTrip i 2)) := by
  obtain ⟨-, hu, hv, hw⟩ := hsqr_facts i
  obtain ⟨-, -, -, -, -, -, -, -, h0, hm, h1, h2⟩ := hsqr_crit_slots i
  rw [slope, hsqr_eval_crit hl, hsqr_eval_crit hl]
  simp only [update_self, update_of_ne hu, update_of_ne hv, update_of_ne hw, update_of_ne h0,
    update_of_ne hm, update_of_ne h1, update_of_ne h2]
  ring

/-- On a regular lower face, the solved value annihilates the kernel factor. -/
private theorem hsqr_lower_crit {l : K} (hl : l ≠ 0) (i : Fin 9) (c α β γ δ : K)
    (f : Fin 8 → K)
    (hs : slope (evalP (C c * cubePull (sqQuad l i (critQ l i)) (fun _ ↦ (α, β, γ, δ)))) f ≠ 0) :
    resA l α β γ δ (f (sqU i))
      (solve (evalP (C c * cubePull (sqQuad l i (critQ l i)) (fun _ ↦ (α, β, γ, δ)))) f)
      (f (sqV i)) (f (sqW i)) = 0 := by
  obtain ⟨-, hu, hv, hw⟩ := hsqr_facts i
  obtain ⟨-, -, -, -, -, -, -, -, h0, hm, h1, h2⟩ := hsqr_crit_slots i
  have haff : ∀ p y r s : K, resA l α β γ δ p y r s =
      resA l α β γ δ p 0 r s + y * (resA l α β γ δ p 1 r s - resA l α β γ δ p 0 r s) := by
    intro p y r s; simp only [resA]; ring
  have hs' := hs
  rw [hsqr_slope_crit hl] at hs'
  obtain ⟨hcD, hA2⟩ := mul_ne_zero_iff.mp hs'
  obtain ⟨hc, hD⟩ := mul_ne_zero_iff.mp hcD
  rw [haff, solve, hsqr_eval_crit hl, hsqr_slope_crit hl]
  simp only [update_self, update_of_ne hu, update_of_ne hv, update_of_ne hw, update_of_ne h0,
    update_of_ne hm, update_of_ne h1, update_of_ne h2]
  field_simp
  ring

/-- **No regular packet for resonant content** (any field, `l ≠ 0`, any scalar `c`, any constant
datum `g`, any packet `v`): `v` is not eight-slope regular for the scaled constant pullback of
`sqQuad l i (critQ l i)`. The value solved on a lower face annihilates the content on the upper
face `resFace i`. Project-local (Q18). -/
theorem not_eightSlopeRegular_crit {l : K} (hl : l ≠ 0) (i : Fin 9) (c : K)
    (g : K × K × K × K) (v : Initial K) :
    ¬ v.EightSlopeRegular (evalP (C c * cubePull (sqQuad l i (critQ l i)) (fun _ ↦ g))) := by
  obtain ⟨α, β, γ, δ⟩ := g
  have key : ∀ fL fU : Fin 8 → K,
      slope (evalP (C c * cubePull (sqQuad l i (critQ l i)) (fun _ ↦ (α, β, γ, δ)))) fL ≠ 0 →
      fU (compTrip i 0) = fL (sqU i) →
      fU (pairSlot i) =
        solve (evalP (C c * cubePull (sqQuad l i (critQ l i)) (fun _ ↦ (α, β, γ, δ)))) fL →
      fU (compTrip i 1) = fL (sqV i) → fU (compTrip i 2) = fL (sqW i) →
      slope (evalP (C c * cubePull (sqQuad l i (critQ l i)) (fun _ ↦ (α, β, γ, δ)))) fU = 0 := by
    intro fL fU hs e0 em e1 e2
    rw [hsqr_slope_crit hl, e0, em, e1, e2, hsqr_lower_crit hl i c α β γ δ fL hs, mul_zero]
  rintro ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
  fin_cases i
  · exact r5 (key _ _ r3 rfl rfl rfl rfl)
  · exact r5 (key _ _ r3 rfl rfl rfl rfl)
  · exact r5 (key _ _ r3 rfl rfl rfl rfl)
  · exact r6 (key _ _ r2 rfl rfl rfl rfl)
  · exact r6 (key _ _ r2 rfl rfl rfl rfl)
  · exact r6 (key _ _ r2 rfl rfl rfl rfl)
  · exact r7 (key _ _ r1 rfl rfl rfl rfl)
  · exact r7 (key _ _ r1 rfl rfl rfl rfl)
  · exact r7 (key _ _ r1 rfl rfl rfl rfl)

end NoReg

section Class

private theorem hsqr_crit_rho :
    ∀ (i : Fin 9) (s t : Fin 8),
      (((Symmetry.gen 2 s = compTrip i 0 ∧ Symmetry.gen 2 t = pairSlot i) ∨
          (Symmetry.gen 2 s = pairSlot i ∧ Symmetry.gen 2 t = compTrip i 0)) ↔
        ((s = compTrip (sqPerm i) 0 ∧ t = pairSlot (sqPerm i)) ∨
          (s = pairSlot (sqPerm i) ∧ t = compTrip (sqPerm i) 0))) ∧
      (((Symmetry.gen 2 s = compTrip i 1 ∧ Symmetry.gen 2 t = compTrip i 2) ∨
          (Symmetry.gen 2 s = compTrip i 2 ∧ Symmetry.gen 2 t = compTrip i 1)) ↔
        ((s = compTrip (sqPerm i) 1 ∧ t = compTrip (sqPerm i) 2) ∨
          (s = compTrip (sqPerm i) 2 ∧ t = compTrip (sqPerm i) 1))) := by
  decide

/-- **The reversal relabels the resonant datum**: `rename ρ (sqQuad l i (critQ l i)) =
sqQuad l (sqPerm i) (critQ l (sqPerm i))`. Any field. Project-local (Q18). -/
theorem rename_sqQuad_critQ {l : K} (hl : l ≠ 0) (i : Fin 9) :
    rename (Symmetry.gen 2) (sqQuad l i (critQ l i)) =
      sqQuad l (sqPerm i) (critQ l (sqPerm i)) := by
  rw [rename_sqQuad l i (sqQData_critQ hl i).2.1]
  congr 1
  funext s t
  simp only [critQ, (hsqr_crit_rho i s t).1, (hsqr_crit_rho i s t).2]

private theorem hsqr_crit_chi :
    ∀ i : Fin 9, (sqSign i : K) * (checkerboard (compTrip i 0) * checkerboard (pairSlot i)) = 1 ∧
      (sqSign i : K) * (checkerboard (compTrip i 1) * checkerboard (compTrip i 2)) = 1 := by
  intro i
  fin_cases i <;> simp [sqSign, checkerboard, compTrip, pairSlot]

/-- The checkerboard twist fixes the resonant datum. -/
private theorem hsqr_twist_crit {l : K} (i : Fin 9) :
    twist checkerboard (evalP (sqQuad l i (critQ l i))) = evalP (sqQuad l i (critQ l i)) := by
  rw [twist_sqQuad]
  congr 2
  funext s t
  obtain ⟨h1, h2⟩ := hsqr_crit_chi (K := K) i
  have c1 : (checkerboard (pairSlot i) : K) * checkerboard (compTrip i 0) =
      checkerboard (compTrip i 0) * checkerboard (pairSlot i) := mul_comm _ _
  have c2 : (checkerboard (compTrip i 2) : K) * checkerboard (compTrip i 1) =
      checkerboard (compTrip i 1) * checkerboard (compTrip i 2) := mul_comm _ _
  unfold critQ
  split_ifs with hA hB
  · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [mul_one, h1]
    · rw [mul_one, c1, h1]
  · rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ (checkerboard _), h2, one_mul]
    · rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ (checkerboard _), c2, h2, one_mul]
  · rw [mul_zero, mul_zero]

/-- The invariant of the declared class: a nonzero multiple of the resonant form at `i` or at
`sqPerm i`. -/
private def CritClass (l : K) (i : Fin 9) (Q : (Fin 8 → K) → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∃ j : Fin 9, (j = i ∨ j = sqPerm i) ∧
    Q = fun f ↦ c * evalP (sqQuad l j (critQ l j)) f

private theorem hsqr_sqPerm_sqPerm (i : Fin 9) : sqPerm (sqPerm i) = i := by
  fin_cases i <;> rfl

private theorem hsqr_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hsqr_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hsqr_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hsqr_evalP_C_mul (c : K) (P : MvPolynomial (Fin 8) K) :
    (fun f ↦ c * evalP P f) = evalP (C c * P) := by
  funext f; simp [evalP]

private theorem hsqr_polyMA_crit {l : K} (hl : l ≠ 0) (j : Fin 9) :
    PolyMA (sqQuad l j (critQ l j)) :=
  polyMA_sqQuad l j (sqQData_critQ hl j).2.2.2.1

private theorem hsqr_class_smul {l : K} {i : Fin 9} {Q : (Fin 8 → K) → K}
    (h : CritClass l i Q) {κ : K} (hκ : κ ≠ 0) : CritClass l i (fun f ↦ κ * Q f) := by
  obtain ⟨c, hc, j, hj, rfl⟩ := h
  exact ⟨κ * c, mul_ne_zero hκ hc, j, hj, by funext f; ring⟩

private theorem hsqr_class_rho {l : K} (hl : l ≠ 0) {i : Fin 9} {Q : (Fin 8 → K) → K}
    (h : CritClass l i Q) : CritClass l i (fun f ↦ Q (f ∘ Symmetry.gen 2)) := by
  obtain ⟨c, hc, j, hj, rfl⟩ := h
  refine ⟨c, hc, sqPerm j, ?_, ?_⟩
  · rcases hj with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (hsqr_sqPerm_sqPerm _)
  · funext f
    have := congrFun (evalP_rename_gen_two (sqQuad l j (critQ l j))) f
    rw [rename_sqQuad_critQ hl j] at this
    show c * evalP _ (f ∘ Symmetry.gen 2) = _
    rw [← this]

private theorem hsqr_class_twist {l : K} {i : Fin 9} {Q : (Fin 8 → K) → K}
    (h : CritClass l i Q) : CritClass l i (twist checkerboard Q) := by
  obtain ⟨c, hc, j, hj, rfl⟩ := h
  refine ⟨c, hc, j, hj, ?_⟩
  funext f
  have := congrFun (hsqr_twist_crit (l := l) j) f
  simp only [twist] at this ⊢
  rw [this]

omit [Field K] in
private theorem hsqr_rho_invol (Q : (Fin 8 → K) → K) :
    (fun f ↦ (fun g ↦ Q (g ∘ Symmetry.gen 2)) (f ∘ Symmetry.gen 2)) = Q := by
  funext f
  show Q ((f ∘ Symmetry.gen 2) ∘ Symmetry.gen 2) = Q f
  congr 1
  funext k
  simp [hsqr_rho_rho]

private theorem hsqr_twist_invol (Q : (Fin 8 → K) → K) :
    twist checkerboard (twist checkerboard Q) = Q := by
  funext f
  simp only [twist]
  congr 1
  funext k
  rw [← mul_assoc, hsqr_chi_sq, one_mul]

private theorem hsqr_class_not_reg {l : K} (hl : l ≠ 0) {i : Fin 9} {Q : (Fin 8 → K) → K}
    (h : CritClass l i Q) (v : Initial K) : ¬ v.EightSlopeRegular Q := by
  obtain ⟨c, hc, j, hj, rfl⟩ := h
  rw [hsqr_evalP_C_mul, ← cubePull_id (hsqr_polyMA_crit hl j)]
  exact not_eightSlopeRegular_crit hl j c _ v

private theorem hsqr_class_not_target [Infinite K] {l : K} (hl : l ≠ 0) {i : Fin 9}
    {Q Q' : (Fin 8 → K) → K} (hQ : MultiAffine Q) (h : CritClass l i Q') {a b c d : K}
    (hdet : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) (v : Initial K) :
    ¬ v.EightSlopeRegular Q := by
  obtain ⟨P, hP, rfl⟩ := exists_polyMA_evalP_of_multiAffine hQ
  obtain ⟨c0, hc0, j, hj, rfl⟩ := h
  have hS := hsqr_polyMA_crit hl j
  rw [hsqr_evalP_C_mul] at hg
  have h1 := eq_cubePull_of_gaugeRelG hP (hsqr_polyMA_C_mul hS c0) hg
  have h2 : cubePull (C c0 * sqQuad l j (critQ l j)) (fun _ ↦ gadj (a, b, c, d)) =
      C (∏ _k : Fin 8, gdet (a, b, c, d)) * P := by
    rw [h1, cubePull_cubePull hP]
    simp only [gmul_gadj]
    exact cubePull_scalar_all hP (fun _ ↦ gdet (a, b, c, d))
  have hdet' : gdet (a, b, c, d) ≠ 0 := by simpa [gdet] using hdet
  have hprod : (∏ _k : Fin 8, gdet (a, b, c, d)) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ hdet'
  have hPe : P = C ((∏ _k : Fin 8, gdet (a, b, c, d))⁻¹ * c0) *
      cubePull (sqQuad l j (critQ l j)) (fun _ ↦ gadj (a, b, c, d)) := by
    rw [map_mul, mul_assoc, ← cubePull_C_mul, h2, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hprod, map_one, one_mul]
  rw [hPe]
  exact not_eightSlopeRegular_crit hl j _ _ v

private theorem hsqr_step_iff [Infinite K] {l : K} (hl : l ≠ 0) {i : Fin 9}
    {Q Q' : (Fin 8 → K) → K} (h : U0DeclStep Q Q') : CritClass l i Q ↔ CritClass l i Q' := by
  obtain ⟨hQ, -, hs | ⟨a, b, c, d, hdet, hg, v, hv⟩ | hs | ⟨hs, -⟩⟩ := h
  · obtain ⟨κ, hκ, rfl⟩ := hs
    refine ⟨fun h ↦ hsqr_class_smul h hκ, fun h ↦ ?_⟩
    have := hsqr_class_smul h (inv_ne_zero hκ)
    convert this using 1
    funext f
    rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  · exact iff_of_false (fun h ↦ hsqr_class_not_reg hl h v hv.1)
      (fun h ↦ hsqr_class_not_target hl hQ h hdet hg v hv.1)
  · subst hs
    refine ⟨hsqr_class_rho hl, fun h ↦ ?_⟩
    have := hsqr_class_rho hl h
    rwa [hsqr_rho_invol] at this
  · subst hs
    refine ⟨hsqr_class_twist, fun h ↦ ?_⟩
    have := hsqr_class_twist h
    rwa [hsqr_twist_invol] at this

private theorem hsqr_equiv_iff [Infinite K] {l : K} (hl : l ≠ 0) {i : Fin 9}
    {Q Q' : (Fin 8 → K) → K} (h : U0DeclEquiv Q Q') : CritClass l i Q ↔ CritClass l i Q' := by
  induction h with
  | rel _ _ h => exact hsqr_step_iff hl h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem hsqr_scalar_step {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {c : K}
    (hc : c ≠ 0) : U0DeclStep (evalP P) (fun f ↦ c * evalP P f) := by
  refine ⟨multiAffine_evalP hP, ?_, Or.inl ⟨c, hc, rfl⟩⟩
  rw [hsqr_evalP_C_mul]
  exact multiAffine_evalP (hsqr_polyMA_C_mul hP c)

/-- **The declared class of the resonant datum** (`K` infinite, `l ≠ 0`): the forms declared
equivalent to `Q₀ = sqQuad l i (critQ l i)` are exactly the nonzero multiples of `Q₀` and of its
reversal `sqQuad l (sqPerm i) (critQ l (sqPerm i))`. No Möbius step touches this class (no
eight-slope-regular packet). One explicit line of data; not O2-complete, not BHCC.
Project-local (Q18). -/
theorem u0DeclEquiv_sqQuad_critQ_iff [Infinite K] {l : K} (hl : l ≠ 0) (i : Fin 9)
    (Q' : (Fin 8 → K) → K) :
    U0DeclEquiv (evalP (sqQuad l i (critQ l i))) Q' ↔
      ∃ c : K, c ≠ 0 ∧ (Q' = (fun f ↦ c * evalP (sqQuad l i (critQ l i)) f) ∨
        Q' = fun f ↦ c * evalP (sqQuad l (sqPerm i) (critQ l (sqPerm i))) f) := by
  constructor
  · intro h
    have h0 : CritClass l i (evalP (sqQuad l i (critQ l i))) :=
      ⟨1, one_ne_zero, i, Or.inl rfl, by funext f; rw [one_mul]⟩
    obtain ⟨c, hc, j, hj, rfl⟩ := (hsqr_equiv_iff hl h).mp h0
    rcases hj with rfl | rfl
    · exact ⟨c, hc, Or.inl rfl⟩
    · exact ⟨c, hc, Or.inr rfl⟩
  · rintro ⟨c, hc, rfl | rfl⟩
    · exact Relation.EqvGen.rel _ _ (hsqr_scalar_step (hsqr_polyMA_crit hl i) hc)
    · have hρ : U0DeclStep (evalP (sqQuad l i (critQ l i)))
          (evalP (sqQuad l (sqPerm i) (critQ l (sqPerm i)))) := by
        refine ⟨multiAffine_evalP (hsqr_polyMA_crit hl i),
          multiAffine_evalP (hsqr_polyMA_crit hl (sqPerm i)), Or.inr (Or.inr (Or.inl ?_))⟩
        rw [evalP_rename_gen_two, rename_sqQuad_critQ hl i]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hρ)
        (Relation.EqvGen.rel _ _ (hsqr_scalar_step (hsqr_polyMA_crit hl (sqPerm i)) hc))

end Class

section InvNot

private theorem hsqr_eval_crit0 (l : K) (i : Fin 9) (f : Fin 8 → K) :
    evalP (sqQuad l i (critQ l i)) f =
      (f (sqU i) * f 7 + l * f (sqV i) * f (sqW i)) *
        (f (compTrip i 0) * f (pairSlot i) + l * f (compTrip i 1) * f (compTrip i 2)) := by
  rw [evalP, sqQuad, quadPoly_critQ, hsqr_homFace_uvw, compPair]
  simp only [eval_mul, eval_add, eval_X, eval_C]

/-- **The inversion is not a declared step for resonant content** (`K` infinite, `l ≠ 0`,
`l² ≠ 1`): `sqQuad l i (critQ l i)` and `sqQuad l⁻¹ i (critQ l⁻¹ i)` are not declared
equivalent; checked at the indicator points of `{u, 7, k, t}` and `{u, 7, a, b}`. One explicit
line of data; not O2-complete, not BHCC. Project-local (Q18). -/
theorem not_u0DeclEquiv_sqQuad_critQ_inv [Infinite K] {l : K} (hl : l ≠ 0) (hl2 : l ^ 2 ≠ 1)
    (i : Fin 9) :
    ¬ U0DeclEquiv (evalP (sqQuad l i (critQ l i))) (evalP (sqQuad l⁻¹ i (critQ l⁻¹ i))) := by
  rw [u0DeclEquiv_sqQuad_critQ_iff hl]
  rintro ⟨c, hc, hR⟩
  have hli : l⁻¹ ≠ l := fun h ↦ hl2 (by
    have : l * l⁻¹ = 1 := mul_inv_cancel₀ hl
    rw [h] at this; rw [sq]; exact this)
  set e1 : Fin 8 → K := fun s ↦
    if s = sqU i ∨ s = 7 ∨ s = compTrip i 0 ∨ s = pairSlot i then 1 else 0
  set e2 : Fin 8 → K := fun s ↦
    if s = sqU i ∨ s = 7 ∨ s = compTrip i 1 ∨ s = compTrip i 2 then 1 else 0
  rcases hR with hR | hR
  · have h1 := congrFun hR e1
    have h2 := congrFun hR e2
    simp only [hsqr_eval_crit0] at h1 h2
    fin_cases i <;>
      simp [e1, e2, sqU, sqV, sqW, compTrip, pairSlot] at h1 h2 <;>
      subst h1 <;> simp at h2 <;> exact hli h2
  · have h1 := congrFun hR e1
    have h2 := congrFun hR e2
    simp only [hsqr_eval_crit0] at h1 h2
    fin_cases i <;>
      simp [e1, e2, sqU, sqV, sqW, compTrip, pairSlot, sqPerm, hl] at h1 h2
    -- only `i = 3` remains (`sqPerm 3 = 3`): the same comparison as for `Q₀`
    exact hli (by subst h1; simpa using h2)

end InvNot

end

end IntegrableSystems.CubeType.HomRedSqQuadRes
