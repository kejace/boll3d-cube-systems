module

public import IntegrableSystems.Classification.CubeTypeHomRedSqQuad

/-!
# Face pairings with quadratic content: inversion and the declared classes

Blueprint chapter `Classification_CubeTypeHomRedSqQuadInv` (queue Q18 k2, O2-E (b2)).

Scope: one kind of the reducible list, `sqQuad l i q = homFace l i · quadPoly q`, off the
exceptional stratum `SqNadm`. The declared orbit is `SQQOrbit` plus one inversion step
`(l, i, q) ↦ (l⁻¹, i, compData i q)`; orbit steps are declared steps, and the inversion is a
declared step *given a Möbius pole witness for the source* (an explicit hypothesis: it cannot be
dropped, resonant content). Characteristic zero where stated. Not a classification of reducible
forms, not O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqQuadInv

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedSqQuad
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedQuadPull
  (quadPoly coeff_quadPoly coeff_quadPoly_of_card_ne rename_quadPoly)
open IntegrableSystems.CubeType.HomRedEdgeQuad (antiQuadOn)
open IntegrableSystems.CubeType.HomRedSqPull
  (sqFace sqPerm sqSign homFaceStar sqU sqV sqW vars_homFace_subset mem_sqFace_sqPerm)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the complementary datum and the inversion -/

section Defs

/-- **The complementary datum**: `compData i q s t = q_{ab}` where `{a, b} = U_i \ {s, t}`, for
distinct `s, t ∈ U_i = (sqFace i)ᶜ`; otherwise `0`. Project-local (Q18). -/
def compData (i : Fin 9) (q : Fin 8 → Fin 8 → K) (s t : Fin 8) : K :=
  if s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ ∧ s ≠ t then
    ∑ a ∈ (sqFace i)ᶜ \ {s, t}, ∑ b ∈ (sqFace i)ᶜ \ {s, t}, if a < b then q a b else 0
  else 0

/-- **The inverted face-pairing orbit with quadratic content**: `SQQOrbit` of `(l, i, q)` or of
its inversion `(l⁻¹, i, compData i q)`. Project-local (Q18). -/
def SQQOrbitInv (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) (l' : K) (i' : Fin 9)
    (b : Fin 8 → Fin 8 → K) : Prop :=
  SQQOrbit l i q l' i' b ∨ SQQOrbit l⁻¹ i (compData i q) l' i' b

end Defs

section Helpers

private theorem hsqi_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

private theorem hsqi_homFaceStar_uvw (l : K) (i : Fin 9) :
    homFaceStar l i = X (sqV i) * X (sqW i) + C l * X (sqU i) * X 7 := by
  fin_cases i <;> rfl

private theorem hsqi_pair_ite {R : Type*} [CommRing R] (G : Fin 8 → Fin 8 → R)
    (hG : ∀ s t, G s t = G t s) {s t : Fin 8} (hst : s ≠ t) :
    (if s < t then G s t else 0) + (if t < s then G t s else 0) = G s t := by
  rcases lt_or_gt_of_ne hst with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le, hG s t]

private theorem hsqi_card_compl (i : Fin 9) : (sqFace i)ᶜ.card = 4 := by revert i; decide

private theorem hsqi_pair_sub {U : Finset (Fin 8)} {s t : Fin 8} (hs : s ∈ U) (ht : t ∈ U) :
    ({s, t} : Finset (Fin 8)) ⊆ U :=
  insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩

/-- The complement of a pair in `U_i` is a pair. -/
private theorem hsqi_exists_pair {i : Fin 9} {s t : Fin 8} (hs : s ∈ (sqFace i)ᶜ)
    (ht : t ∈ (sqFace i)ᶜ) (hst : s ≠ t) :
    ∃ x y, x ≠ y ∧ (sqFace i)ᶜ \ {s, t} = {x, y} := by
  refine card_eq_two.mp ?_
  rw [card_sdiff_of_subset (hsqi_pair_sub hs ht), hsqi_card_compl, card_pair hst]

/-- Complementation of pairs in `U_i` is an involution. -/
private theorem hsqi_comp_comp {i : Fin 9} {s t x y : Fin 8} (hs : s ∈ (sqFace i)ᶜ)
    (ht : t ∈ (sqFace i)ᶜ) (he : (sqFace i)ᶜ \ {s, t} = {x, y}) :
    (sqFace i)ᶜ \ {x, y} = {s, t} := by
  rw [← he, Finset.sdiff_sdiff_eq_self (hsqi_pair_sub hs ht)]

private theorem hsqi_mem_of_eq {i : Fin 9} {s t x y : Fin 8}
    (he : (sqFace i)ᶜ \ {s, t} = {x, y}) : x ∈ (sqFace i)ᶜ ∧ y ∈ (sqFace i)ᶜ := by
  have hx : x ∈ (sqFace i)ᶜ \ {s, t} := by rw [he]; simp
  have hy : y ∈ (sqFace i)ᶜ \ {s, t} := by rw [he]; simp
  exact ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩

private theorem hsqi_ne_of_eq {i : Fin 9} {s t x y : Fin 8} (hs : s ∈ (sqFace i)ᶜ)
    (ht : t ∈ (sqFace i)ᶜ) (hst : s ≠ t) (he : (sqFace i)ᶜ \ {s, t} = {x, y}) : x ≠ y := by
  intro hxy
  have := congrArg card he
  rw [card_sdiff_of_subset (hsqi_pair_sub hs ht), hsqi_card_compl, card_pair hst, hxy,
    pair_eq_singleton, card_singleton] at this
  omega

end Helpers

/-! ## Project-local Mathlib supplement — values of the complementary datum -/

section Values

/-- **The value of the complementary datum** at a pair with complement `{x, y}` (symmetric `q`).
Project-local (Q18). -/
theorem compData_of_pair {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    {s t x y : Fin 8} (hs : s ∈ (sqFace i)ᶜ) (ht : t ∈ (sqFace i)ᶜ) (hst : s ≠ t)
    (he : (sqFace i)ᶜ \ {s, t} = {x, y}) : compData i q s t = q x y := by
  have hxy := hsqi_ne_of_eq hs ht hst he
  rw [compData, if_pos ⟨hs, ht, hst⟩, he, sum_pair hxy, sum_pair hxy, sum_pair hxy]
  simp only [lt_irrefl, ite_false, zero_add, add_zero]
  exact hsqi_pair_ite q hsym hxy

/-- **The complementary datum vanishes off distinct pairs of `U_i`**. Project-local (Q18). -/
theorem compData_eq_zero {i : Fin 9} {q : Fin 8 → Fin 8 → K} {s t : Fin 8}
    (h : ¬ (s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ ∧ s ≠ t)) : compData i q s t = 0 := by
  rw [compData, if_neg h]

/-- **The complementary datum is symmetric**. Project-local (Q18). -/
theorem compData_symm (i : Fin 9) (q : Fin 8 → Fin 8 → K) (s t : Fin 8) :
    compData i q s t = compData i q t s := by
  by_cases h : s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ ∧ s ≠ t
  · rw [compData, compData, if_pos h, if_pos ⟨h.2.1, h.1, h.2.2.symm⟩, pair_comm]
  · rw [compData_eq_zero h, compData_eq_zero fun h' ↦ h ⟨h'.2.1, h'.1, h'.2.2.symm⟩]

/-- **The complementary datum has zero diagonal**. Project-local (Q18). -/
theorem compData_diag (i : Fin 9) (q : Fin 8 → Fin 8 → K) (s : Fin 8) : compData i q s s = 0 :=
  compData_eq_zero fun h ↦ h.2.2 rfl

/-- **The complementary datum is supported on pairs of `U_i`**. Project-local (Q18). -/
theorem compData_supp (i : Fin 9) (q : Fin 8 → Fin 8 → K) (s t : Fin 8)
    (h : compData i q s t ≠ 0) : s ∉ sqFace i ∧ t ∉ sqFace i := by
  by_contra h'
  refine h (compData_eq_zero fun h2 ↦ h' ?_)
  exact ⟨mem_compl.mp h2.1, mem_compl.mp h2.2.1⟩

/-- **The complementary datum is an involution** (`q` symmetric, zero diagonal, supported on
`U_i`). Project-local (Q18). -/
theorem compData_compData {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hdiag : ∀ s, q s s = 0) (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    compData i (compData i q) = q := by
  funext s t
  by_cases h : s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ ∧ s ≠ t
  · obtain ⟨hs, ht, hst⟩ := h
    obtain ⟨x, y, hxy, he⟩ := hsqi_exists_pair hs ht hst
    obtain ⟨hx, hy⟩ := hsqi_mem_of_eq he
    rw [compData_of_pair (compData_symm i q) hs ht hst he,
      compData_of_pair hsym hx hy hxy (hsqi_comp_comp hs ht he)]
  · rw [compData_eq_zero h]
    by_contra hq
    obtain ⟨h1, h2⟩ := hU s t (Ne.symm hq)
    refine h ⟨mem_compl.mpr h1, mem_compl.mpr h2, fun hst ↦ ?_⟩
    subst hst
    exact hq (hdiag s).symm

end Values

/-! ## Project-local Mathlib supplement — the anti-diagonal shape is an inverted member -/

section Anti

/-- An ordered pair sum over a four-element support is the sum over its six pairs. -/
private theorem hsqi_six {R : Type*} [CommRing R] {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (G : Fin 8 → Fin 8 → R)
    (hG : ∀ s t, G s t = G t s)
    (hsupp : ∀ s t, G s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    ∑ s, ∑ t, (if s < t then G s t else 0) =
      G a b + G a c + G a d + G b c + G b d + G c d := by
  have e1 : ∀ s, ∑ t, (if s < t then G s t else 0) =
      ∑ t ∈ ({a, b, c, d} : Finset (Fin 8)), (if s < t then G s t else 0) := fun s ↦
    (sum_subset (subset_univ _) fun t _ ht ↦ by
      split_ifs
      · by_contra h; exact ht (hsupp s t h).2
      · rfl).symm
  rw [sum_congr rfl fun s _ ↦ e1 s]
  rw [← sum_subset (subset_univ ({a, b, c, d} : Finset (Fin 8))) fun s _ hs ↦
    sum_eq_zero fun t _ ↦ by
      split_ifs
      · by_contra h; exact hs (hsupp s t h).1
      · rfl]
  simp only [sum_insert (show a ∉ ({b, c, d} : Finset (Fin 8)) by simp [hab, hac, had]),
    sum_insert (show b ∉ ({c, d} : Finset (Fin 8)) by simp [hbc, hbd]), sum_pair hcd,
    lt_irrefl, ite_false]
  linear_combination hsqi_pair_ite G hG hab + hsqi_pair_ite G hG hac + hsqi_pair_ite G hG had +
    hsqi_pair_ite G hG hbc + hsqi_pair_ite G hG hbd + hsqi_pair_ite G hG hcd

private theorem hsqi_sdiff_pairs {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset (Fin 8)) \ {a, b} = {c, d} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {a, c} = {b, d} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {a, d} = {b, c} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {b, c} = {a, d} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {b, d} = {a, c} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {c, d} = {a, b} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> simp only [mem_sdiff, mem_insert, mem_singleton] <;>
    constructor <;> intro h <;> aesop

private theorem hsqi_quadPoly_six {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    quadPoly q = C (q a b) * (X a * X b) + C (q a c) * (X a * X c) + C (q a d) * (X a * X d) +
      C (q b c) * (X b * X c) + C (q b d) * (X b * X d) + C (q c d) * (X c * X d) :=
  hsqi_six hab hac had hbc hbd hcd (fun s t ↦ C (q s t) * (X s * X t))
    (fun s t ↦ by simp only [hsym s t]; ring)
    (fun s t h ↦ hU s t fun hq ↦ h (by simp [hq]))

private theorem hsqi_antiQuadOn_six {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    antiQuadOn {a, b, c, d} q =
      C (q a b) * (X c * X d) + C (q a c) * (X b * X d) + C (q a d) * (X b * X c) +
      C (q b c) * (X a * X d) + C (q b d) * (X a * X c) + C (q c d) * (X a * X b) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsqi_sdiff_pairs hab hac had hbc hbd hcd
  rw [antiQuadOn, hsqi_six hab hac had hbc hbd hcd
    (fun s t ↦ C (q s t) * ∏ u ∈ ({a, b, c, d} : Finset (Fin 8)) \ {s, t}, X u)
    (fun s t ↦ by simp only [hsym s t, pair_comm])
    (fun s t h ↦ hU s t fun hq ↦ h (by simp [hq]))]
  simp only [e1, e2, e3, e4, e5, e6, prod_pair hab, prod_pair hac, prod_pair had, prod_pair hbc,
    prod_pair hbd, prod_pair hcd]

/-- The four slots of a face pairing, explicitly. -/
private theorem hsqi_four (i : Fin 9) : ∃ a b c d : Fin 8, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
    b ≠ d ∧ c ≠ d ∧ (sqFace i)ᶜ = {a, b, c, d} := by
  fin_cases i
  all_goals first
    | exact ⟨0, 2, 3, 6, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩
    | exact ⟨0, 1, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩
    | exact ⟨0, 1, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩

private theorem hsqi_suppU {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    ∀ s t, q s t ≠ 0 → s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ := fun s t h ↦ by
  simpa only [mem_compl] using hU s t h

/-- **The anti-diagonal content is the content of the complementary datum** (any field; `q`
symmetric and supported on pairs of `U_i`): `antiQuadOn U_i q = quadPoly (compData i q)`.
Project-local (Q18). -/
theorem antiQuadOn_eq_quadPoly_compData {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    antiQuadOn (sqFace i)ᶜ q = quadPoly (compData i q) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hE⟩ := hsqi_four i
  have hU' := hsqi_suppU hU
  have hUc := hsqi_suppU (compData_supp i q)
  rw [hE] at hU' hUc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsqi_sdiff_pairs hab hac had hbc hbd hcd
  have m : ∀ {x}, x ∈ ({a, b, c, d} : Finset (Fin 8)) → x ∈ (sqFace i)ᶜ := fun h ↦ hE ▸ h
  have ha : a ∈ (sqFace i)ᶜ := m (by simp)
  have hb : b ∈ (sqFace i)ᶜ := m (by simp)
  have hc : c ∈ (sqFace i)ᶜ := m (by simp)
  have hd : d ∈ (sqFace i)ᶜ := m (by simp)
  rw [hE, hsqi_antiQuadOn_six hab hac had hbc hbd hcd hsym hU',
    hsqi_quadPoly_six hab hac had hbc hbd hcd (compData_symm i q) hUc,
    compData_of_pair hsym ha hb hab (hE ▸ e1), compData_of_pair hsym ha hc hac (hE ▸ e2),
    compData_of_pair hsym ha hd had (hE ▸ e3), compData_of_pair hsym hb hc hbc (hE ▸ e4),
    compData_of_pair hsym hb hd hbd (hE ▸ e5), compData_of_pair hsym hc hd hcd (hE ▸ e6)]
  ring

/-- **The starred face pairing is a scaled inverted face pairing**: for `l ≠ 0`,
`homFaceStar l i = l · homFace l⁻¹ i`. Any field. Project-local (Q18). -/
theorem homFaceStar_eq {l : K} (hl : l ≠ 0) (i : Fin 9) :
    homFaceStar l i = C l * homFace l⁻¹ i := by
  have h : (C l * C l⁻¹ : MvPolynomial (Fin 8) K) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hl, C_1]
  rw [hsqi_homFaceStar_uvw, hsqi_homFace_uvw]
  linear_combination (-(X (sqV i) * X (sqW i) : MvPolynomial (Fin 8) K)) * h

/-- **The anti-diagonal shape is an inverted member**: for `l ≠ 0`, `q` symmetric and supported
on pairs of `U_i`, `antiSqQuad l i q = l · sqQuad l⁻¹ i (compData i q)`. Any field.
Project-local (Q18). -/
theorem antiSqQuad_eq {l : K} (hl : l ≠ 0) {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    antiSqQuad l i q = C l * sqQuad l⁻¹ i (compData i q) := by
  rw [antiSqQuad, sqQuad, homFaceStar_eq hl, antiQuadOn_eq_quadPoly_compData hsym hU, mul_assoc]

end Anti

/-! ## Project-local Mathlib supplement — closure of the inverted orbit -/

section Closed

private theorem hsqi_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hsqi_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

/-- `∏_{u ∈ U_i \ {s,t}} χ_u = χ_s χ_t` for distinct `s, t ∈ U_i`. -/
private theorem hsqi_prod_sdiff_chi (i : Fin 9) {s t : Fin 8} (hst : s ≠ t)
    (hs : s ∈ (sqFace i)ᶜ) (ht : t ∈ (sqFace i)ᶜ) :
    ∏ u ∈ (sqFace i)ᶜ \ {s, t}, (checkerboard u : K) = checkerboard s * checkerboard t := by
  have hU : ∏ u ∈ (sqFace i)ᶜ, (checkerboard u : K) = 1 := by
    have e : ∀ j : Fin 9, (sqFace j)ᶜ = ![{0, 2, 3, 6}, {0, 2, 3, 6}, {0, 2, 3, 6}, {0, 1, 3, 5},
        {0, 1, 3, 5}, {0, 1, 3, 5}, {0, 1, 2, 4}, {0, 1, 2, 4}, {0, 1, 2, 4}] j := by decide
    rw [e]
    fin_cases i <;> simp [checkerboard]
  have h2 := prod_sdiff (hsqi_pair_sub hs ht) (f := fun u ↦ (checkerboard u : K))
  rw [hU, prod_pair hst] at h2
  linear_combination (checkerboard s * checkerboard t : K) * h2 -
    (∏ u ∈ (sqFace i)ᶜ \ {s, t}, (checkerboard u : K)) *
      (checkerboard t * checkerboard t) * hsqi_chi_sq (K := K) s -
    (∏ u ∈ (sqFace i)ᶜ \ {s, t}, (checkerboard u : K)) * hsqi_chi_sq (K := K) t

private theorem hsqi_image_sdiff (i : Fin 9) (s t : Fin 8) :
    ((sqFace i)ᶜ \ {Symmetry.gen 2 s, Symmetry.gen 2 t}).image (Symmetry.gen 2) =
      (sqFace (sqPerm i))ᶜ \ {s, t} := by
  ext v
  simp only [mem_image, mem_sdiff, mem_compl, mem_insert, mem_singleton, mem_sqFace_sqPerm]
  constructor
  · rintro ⟨w, ⟨hw, hws⟩, rfl⟩
    refine ⟨by rwa [hsqi_rho_rho], fun h ↦ hws ?_⟩
    rcases h with h | h
    · left; rw [← h, hsqi_rho_rho]
    · right; rw [← h, hsqi_rho_rho]
  · rintro ⟨hv, hvs⟩
    refine ⟨Symmetry.gen 2 v, ⟨hv, fun h ↦ hvs ?_⟩, hsqi_rho_rho v⟩
    rcases h with h | h
    · left; rw [← hsqi_rho_rho v, h, hsqi_rho_rho]
    · right; rw [← hsqi_rho_rho v, h, hsqi_rho_rho]

private theorem hsqi_mem_perm (i : Fin 9) (s : Fin 8) :
    s ∈ (sqFace (sqPerm i))ᶜ ↔ Symmetry.gen 2 s ∈ (sqFace i)ᶜ := by
  simp only [mem_compl, mem_sqFace_sqPerm]

/-- **The complementary datum commutes with scalars**. Project-local (Q18). -/
theorem compData_smul (i : Fin 9) (t : K) (q : Fin 8 → Fin 8 → K) :
    compData i (fun s u ↦ t * q s u) = fun s u ↦ t * compData i q s u := by
  funext s u
  unfold compData
  split_ifs <;> simp [mul_sum, mul_ite]

/-- **The complementary datum commutes with the checkerboard** (`q` symmetric): the content
`χ_s χ_t q_{st}` has complementary datum `χ_s χ_t (compData i q)_{st}`. Project-local (Q18). -/
theorem compData_chi (i : Fin 9) {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) :
    compData i (fun s u ↦ checkerboard s * checkerboard u * q s u) =
      fun s u ↦ checkerboard s * checkerboard u * compData i q s u := by
  funext s t
  by_cases h : s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ ∧ s ≠ t
  · obtain ⟨hs, ht, hst⟩ := h
    obtain ⟨x, y, hxy, he⟩ := hsqi_exists_pair hs ht hst
    have hsym' : ∀ s u, (checkerboard s * checkerboard u * q s u : K) =
        checkerboard u * checkerboard s * q u s := fun s u ↦ by rw [hsym s u]; ring
    rw [compData_of_pair hsym' hs ht hst he, compData_of_pair hsym hs ht hst he]
    have hp := hsqi_prod_sdiff_chi (K := K) i hst hs ht
    rw [he, prod_pair hxy] at hp
    rw [hp]
  · rw [compData_eq_zero h, compData_eq_zero h, mul_zero]

/-- **The complementary datum commutes with the reversal** (`q` symmetric):
`compData (sqPerm i) (q ∘ (ρ × ρ)) = (compData i q) ∘ (ρ × ρ)`. Project-local (Q18). -/
theorem compData_rho (i : Fin 9) {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) :
    compData (sqPerm i) (fun s u ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 u)) =
      fun s u ↦ compData i q (Symmetry.gen 2 s) (Symmetry.gen 2 u) := by
  funext s t
  by_cases h : s ∈ (sqFace (sqPerm i))ᶜ ∧ t ∈ (sqFace (sqPerm i))ᶜ ∧ s ≠ t
  · obtain ⟨hs, ht, hst⟩ := h
    obtain ⟨x, y, hxy, he⟩ := hsqi_exists_pair hs ht hst
    have hsym' : ∀ s u, q (Symmetry.gen 2 s) (Symmetry.gen 2 u) =
        q (Symmetry.gen 2 u) (Symmetry.gen 2 s) := fun s u ↦ hsym _ _
    have he' : (sqFace i)ᶜ \ {Symmetry.gen 2 s, Symmetry.gen 2 t} =
        {Symmetry.gen 2 x, Symmetry.gen 2 y} := by
      have := congrArg (Finset.image (Symmetry.gen 2)) (hsqi_image_sdiff i s t)
      rw [image_image, he] at this
      simp only [comp_def, hsqi_rho_rho, image_id'] at this
      rw [this, image_insert, image_singleton]
    rw [compData_of_pair hsym' hs ht hst he,
      compData_of_pair hsym ((hsqi_mem_perm i s).mp hs) ((hsqi_mem_perm i t).mp ht)
        (fun h ↦ hst ((Symmetry.gen 2).injective h)) he']
  · rw [compData_eq_zero h, compData_eq_zero]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨(hsqi_mem_perm i s).mpr h1, (hsqi_mem_perm i t).mpr h2,
      fun h' ↦ h3 (congrArg _ h')⟩

/-- **The complementary datum of data of the kind is data of the kind** (with `l⁻¹`).
Project-local (Q18). -/
theorem sqQData_compData {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q) :
    SqQData l⁻¹ i (compData i q) := by
  obtain ⟨hl, hsym, hdiag, hU, s, t, hq⟩ := hd
  refine ⟨inv_ne_zero hl, compData_symm i q, compData_diag i q, compData_supp i q, ?_⟩
  obtain ⟨hs, ht⟩ := hsqi_suppU hU s t hq
  have hst : s ≠ t := fun h ↦ hq (h ▸ hdiag s)
  obtain ⟨x, y, hxy, he⟩ := hsqi_exists_pair hs ht hst
  obtain ⟨hx, hy⟩ := hsqi_mem_of_eq he
  exact ⟨x, y, by rwa [compData_of_pair hsym hx hy hxy (hsqi_comp_comp hs ht he)]⟩

/-- **The inversion preserves the complement of the exceptional stratum**. Project-local (Q18). -/
theorem not_sqNadm_compData {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hn : ¬ SqNadm l i q) : ¬ SqNadm l⁻¹ i (compData i q) := by
  obtain ⟨hl, hsym, hdiag, hU, -⟩ := hd
  rintro ⟨h1, h2⟩
  apply hn
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h
    · exact Or.inl (by rw [← inv_inv l, h, inv_one])
    · exact Or.inr (by rw [← inv_inv l, h, inv_neg, inv_one])
  · have hA := antiQuadOn_eq_quadPoly_compData hsym hU
    have hB := antiQuadOn_eq_quadPoly_compData (compData_symm i q) (compData_supp i q)
    rw [compData_compData hsym hdiag hU] at hB
    rw [hB, ← hA] at h2
    rcases h2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])

/-- **`SQQOrbitInv` preserves `SqQData`**. Project-local (Q18). -/
theorem sqQData_of_sqqOrbitInv {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (h : SQQOrbitInv l i q l' i' b) : SqQData l' i' b := by
  rcases h with h | h
  · exact sqQData_of_sqqOrbit hd h
  · exact sqQData_of_sqqOrbit (sqQData_compData hd) h

/-- **`SQQOrbitInv` preserves the complement of the exceptional stratum**. Project-local (Q18). -/
theorem not_sqNadm_of_sqqOrbitInv {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (h : SQQOrbitInv l i q l' i' b) (hn : ¬ SqNadm l i q) :
    ¬ SqNadm l' i' b := by
  rcases h with h | h
  · exact not_sqNadm_of_sqqOrbit hd h hn
  · exact not_sqNadm_of_sqqOrbit (sqQData_compData hd) h (not_sqNadm_compData hd hn)

/-- **The inversion maps the orbit into the inverted orbit**: if `SQQOrbit l i q l₂ i₂ b` then
`SQQOrbit l⁻¹ i (compData i q) l₂⁻¹ i₂ (compData i₂ b)` (`q` symmetric). Project-local (Q18). -/
theorem sqqOrbit_compData {l l₂ : K} {i i₂ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (h : SQQOrbit l i q l₂ i₂ b) :
    SQQOrbit l⁻¹ i (compData i q) l₂⁻¹ i₂ (compData i₂ b) := by
  have hsymρ : ∀ s t, q (Symmetry.gen 2 s) (Symmetry.gen 2 t) =
      q (Symmetry.gen 2 t) (Symmetry.gen 2 s) := fun s t ↦ hsym _ _
  obtain ⟨rfl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨rfl, r, hr, Or.inl ⟨rfl, compData_smul _ _ _⟩⟩
  · refine ⟨rfl, r, hr, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    rw [compData_smul, compData_chi _ hsym]
  · refine ⟨rfl, r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
    rw [compData_smul, compData_rho i hsym]
  · refine ⟨rfl, r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
    rw [compData_smul, compData_chi (sqPerm i) hsymρ, compData_rho i hsym]

end Closed

/-! ## Project-local Mathlib supplement — orbit and inversion steps are declared steps -/

section Steps

private theorem hsqi_quad_smul (t : K) (q : Fin 8 → Fin 8 → K) :
    quadPoly (fun s u ↦ t * q s u) = C t * quadPoly q := by
  simp only [quadPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · rw [map_mul, mul_assoc]
  · simp

private theorem hsqi_sqQuad_smul (l : K) (i : Fin 9) (t : K) (q : Fin 8 → Fin 8 → K) :
    sqQuad l i (fun s u ↦ t * q s u) = C t * sqQuad l i q := by
  rw [sqQuad, sqQuad, hsqi_quad_smul]; ring

private theorem hsqi_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

/-- A scalar step between multiples of a multi-affine polynomial. -/
private theorem hsqi_step_C {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {t : K} (ht : t ≠ 0) :
    U0DeclEquiv (evalP P) (evalP (C t * P)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP (hsqi_polyMA_C_mul hP t),
    Or.inl ⟨t, ht, by funext f; simp only [evalP, eval_mul, eval_C]⟩⟩

private theorem hsqi_step_smul {l : K} {i : Fin 9} {b : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, b s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) {t : K} (ht : t ≠ 0) :
    U0DeclEquiv (evalP (sqQuad l i b)) (evalP (sqQuad l i fun s u ↦ t * b s u)) := by
  rw [hsqi_sqQuad_smul]
  exact hsqi_step_C (polyMA_sqQuad l i hU) ht

private theorem hsqi_supp_chi {i : Fin 9} {b : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, b s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (c : K) :
    ∀ s t, c * (checkerboard s * checkerboard t * b s t) ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i :=
  fun s t h ↦ hU s t fun hb ↦ h (by simp [hb])

private theorem hsqi_supp_rho {i : Fin 9} {b : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, b s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    ∀ s t, b (Symmetry.gen 2 s) (Symmetry.gen 2 t) ≠ 0 →
      s ∉ sqFace (sqPerm i) ∧ t ∉ sqFace (sqPerm i) := fun s t hst ↦ by
  obtain ⟨h1, h2⟩ := hU _ _ hst
  exact ⟨fun h ↦ h1 ((mem_sqFace_sqPerm i s).mp h), fun h ↦ h2 ((mem_sqFace_sqPerm i t).mp h)⟩

private theorem hsqi_sqSign_sq (i : Fin 9) : (sqSign i : K) * sqSign i = 1 := by
  fin_cases i <;> simp [sqSign]

private theorem hsqi_sqSign_ne_zero (i : Fin 9) : (sqSign i : K) ≠ 0 := by
  fin_cases i <;> simp [sqSign]

/-- A checkerboard step followed by a scalar step. -/
private theorem hsqi_step_chi {l : K} {i : Fin 9} {b : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, b s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) {t : K} (ht : t ≠ 0) :
    U0DeclEquiv (evalP (sqQuad l i b))
      (evalP (sqQuad l i fun s u ↦ t * (checkerboard s * checkerboard u * b s u))) := by
  have h1 : U0DeclEquiv (evalP (sqQuad l i b))
      (evalP (sqQuad l i fun s u ↦ sqSign i * (checkerboard s * checkerboard u * b s u))) :=
    Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_sqQuad l i hU),
      multiAffine_evalP (polyMA_sqQuad l i (hsqi_supp_chi hU _)),
      Or.inr (Or.inr (Or.inr ⟨(twist_sqQuad l i b).symm, 1, one_ne_zero, fun f ↦ by
        -- the form is homogeneous of degree four, so the sign is `1`
        rw [one_mul]
        simp only [evalP, sqQuad, hsqi_homFace_uvw, quadPoly, map_mul, map_add, map_sum, eval_X,
          eval_C]
        refine congrArg₂ _ (by ring) (sum_congr rfl fun s _ ↦ sum_congr rfl fun u _ ↦ ?_)
        split_ifs <;> simp⟩))⟩
  have h2 := hsqi_step_smul (l := l) (hsqi_supp_chi hU (sqSign i))
    (mul_ne_zero ht (hsqi_sqSign_ne_zero (K := K) i))
  have e : (fun s u ↦ t * sqSign i * (sqSign i * (checkerboard s * checkerboard u * b s u))) =
      fun s u ↦ t * (checkerboard s * checkerboard u * b s u : K) := by
    funext s u
    linear_combination (t * (checkerboard s * checkerboard u * b s u)) * hsqi_sqSign_sq (K := K) i
  rw [e] at h2
  exact Relation.EqvGen.trans _ _ _ h1 h2

/-- A reversal step. -/
private theorem hsqi_step_rho {l : K} {i : Fin 9} {b : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, b s t = b t s) (hU : ∀ s t, b s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    U0DeclEquiv (evalP (sqQuad l i b))
      (evalP (sqQuad l (sqPerm i) fun s u ↦ b (Symmetry.gen 2 s) (Symmetry.gen 2 u))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_sqQuad l i hU),
    multiAffine_evalP (polyMA_sqQuad l (sqPerm i) (hsqi_supp_rho hU)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_sqQuad l i hsym])))⟩

/-- **Orbit steps are declared steps** (any field, `SqQData l i q`): `SQQOrbit l i q l' i' b`
implies `U0DeclEquiv (sqQuad l i q) (sqQuad l' i' b)`. Project-local (Q18). -/
theorem u0DeclEquiv_of_sqqOrbit {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (h : SQQOrbit l i q l' i' b) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' b)) := by
  obtain ⟨-, hsym, -, hU, -⟩ := hd
  obtain ⟨rfl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact hsqi_step_smul hU hr
  · exact hsqi_step_chi hU hr
  · exact Relation.EqvGen.trans _ _ _ (hsqi_step_rho hsym hU)
      (hsqi_step_smul (hsqi_supp_rho hU) hr)
  · exact Relation.EqvGen.trans _ _ _ (hsqi_step_rho hsym hU)
      (hsqi_step_chi (hsqi_supp_rho hU) hr)

/-- **The declared inversion step, given a witness** (any field, `SqQData l i q`, a Möbius pole
witness for the source at `(a, c) = (0, 1)`):
`sqQuad l i q ~ sqQuad l⁻¹ i (compData i q)` via the constant pullback `(0, 1, 1, 0)` and a scalar
step. The witness is an explicit hypothesis (it cannot be dropped: resonant content).
Project-local (Q18). -/
theorem u0DeclEquiv_sqQuad_inv {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hw : ∃ v, MobiusPoleWitness (evalP (sqQuad l i q)) 0 1 v) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l⁻¹ i (compData i q))) := by
  obtain ⟨hl, hsym, hdiag, hU, -⟩ := hd
  have h1 := u0DeclStep_cubePull_const (polyMA_sqQuad l i hU)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet]) hw
  rw [cubePull_sqQuad_anti l i hsym hdiag hU, one_pow, one_mul, map_one, one_mul,
    antiSqQuad_eq hl hsym hU] at h1
  have hM := polyMA_sqQuad l⁻¹ i (compData_supp i q)
  have h2 := hsqi_step_C (hsqi_polyMA_C_mul hM l) (inv_ne_zero hl)
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hl, C_1, one_mul] at h2
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) h2

/-- **Inverted orbit steps are declared steps, given a witness** (any field, `SqQData l i q`,
a Möbius pole witness for the source). Project-local (Q18). -/
theorem u0DeclEquiv_of_sqqOrbitInv {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hw : ∃ v, MobiusPoleWitness (evalP (sqQuad l i q)) 0 1 v)
    (h : SQQOrbitInv l i q l' i' b) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' b)) := by
  rcases h with h | h
  · exact u0DeclEquiv_of_sqqOrbit hd h
  · exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_sqQuad_inv hd hw)
      (u0DeclEquiv_of_sqqOrbit (sqQData_compData hd) h)

end Steps

/-! ## Project-local Mathlib supplement — identification of members -/

section Ident

private theorem hsqi_u7 (i : Fin 9) : sqU i ≠ 7 := by revert i; decide
private theorem hsqi_vw (i : Fin 9) : sqV i ≠ sqW i := by revert i; decide

private theorem hsqi_polyMA_add {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P + Q) := fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP v) (hQ v))

private theorem hsqi_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hsqi_polyMA_XX {s t : Fin 8} (hst : s ≠ t) :
    PolyMA (X s * X t : MvPolynomial (Fin 8) K) := by
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {s, t}
  rwa [IntegrableSystems.CubeType.HomRedDecl.mono, prod_pair hst] at this

private theorem hsqi_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  rw [hsqi_homFace_uvw, mul_assoc]
  exact hsqi_polyMA_add (hsqi_polyMA_XX (hsqi_u7 i))
    (hsqi_polyMA_C_mul (hsqi_polyMA_XX (hsqi_vw i)) l)

private theorem hsqi_polyMA_quadPoly (q : Fin 8 → Fin 8 → K) : PolyMA (quadPoly q) := by
  refine hsqi_polyMA_sum _ _ fun s _ ↦ hsqi_polyMA_sum _ _ fun t _ ↦ ?_
  split_ifs with h
  · exact hsqi_polyMA_C_mul (hsqi_polyMA_XX h.ne) _
  · intro v; simp

private theorem hsqi_coeff_homFace (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    (homFace l i).coeff (Multiaffine.squarefreeExponent S) =
      (if ({sqU i, 7} : Finset (Fin 8)) = S then 1 else 0) +
        (if ({sqV i, sqW i} : Finset (Fin 8)) = S then l else 0) := by
  have hm : homFace l i = monomial (Multiaffine.squarefreeExponent {sqU i, 7}) 1 +
      monomial (Multiaffine.squarefreeExponent {sqV i, sqW i}) l := by
    rw [hsqi_homFace_uvw, ← Multiaffine.prod_X_eq_monomial, prod_pair (hsqi_u7 i), mul_assoc,
      ← prod_pair (hsqi_vw i), Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]
  have hadd : ∀ (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ),
      (P + Q).coeff m = P.coeff m + Q.coeff m := fun P Q m ↦ by simp
  rw [hm, hadd, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

/-- Squarefree coefficients of `sqQuad`: the product of the two factor coefficients. -/
private theorem hsqi_coeff_sqQuad (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (S : Finset (Fin 8)) :
    (sqQuad l i q).coeff (Multiaffine.squarefreeExponent S) =
      ((if ({sqU i, 7} : Finset (Fin 8)) = S ∩ sqFace i then 1 else 0) +
        (if ({sqV i, sqW i} : Finset (Fin 8)) = S ∩ sqFace i then l else 0)) *
      (quadPoly q).coeff (Multiaffine.squarefreeExponent (S ∩ (sqFace i)ᶜ)) := by
  rw [sqQuad, coeff_mul_of_disjoint (hsqi_polyMA_homFace l i) (hsqi_polyMA_quadPoly q)
    (vars_homFace_subset l i) (vars_quadPoly_subset_compl hU) disjoint_compl_right S,
    if_pos (by rw [union_compl]; exact subset_univ _), hsqi_coeff_homFace]

private theorem hsqi_inter {A p V : Finset (Fin 8)} (hA : A ⊆ V) (hp : p ⊆ Vᶜ) :
    (A ∪ p) ∩ V = A ∧ (A ∪ p) ∩ Vᶜ = p := by
  constructor <;> ext k <;> simp only [mem_inter, mem_union, mem_compl] <;> constructor
  · rintro ⟨h | h, hk⟩
    · exact h
    · exact absurd hk (mem_compl.mp (hp h))
  · intro h; exact ⟨Or.inl h, hA h⟩
  · rintro ⟨h | h, hk⟩
    · exact absurd (hA h) hk
    · exact h
  · intro h; exact ⟨Or.inr h, mem_compl.mp (hp h)⟩

private theorem hsqi_subA (i : Fin 9) : ({sqU i, 7} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide
private theorem hsqi_subB (i : Fin 9) : ({sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide
private theorem hsqi_BA (i : Fin 9) : ({sqV i, sqW i} : Finset (Fin 8)) ≠ {sqU i, 7} := by
  revert i; decide

private theorem hsqi_coeffA (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i)
    {a b : Fin 8} (ha : a ∈ (sqFace i)ᶜ) (hb : b ∈ (sqFace i)ᶜ) (hab : a ≠ b) :
    (sqQuad l i q).coeff (Multiaffine.squarefreeExponent ({sqU i, 7} ∪ {a, b})) = q a b := by
  obtain ⟨e1, e2⟩ := hsqi_inter (hsqi_subA i) (hsqi_pair_sub ha hb)
  rw [hsqi_coeff_sqQuad l i hU, e1, e2, if_pos rfl, if_neg (hsqi_BA i), add_zero, one_mul,
    coeff_quadPoly hsym hab]

private theorem hsqi_coeffB (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i)
    {a b : Fin 8} (ha : a ∈ (sqFace i)ᶜ) (hb : b ∈ (sqFace i)ᶜ) (hab : a ≠ b) :
    (sqQuad l i q).coeff (Multiaffine.squarefreeExponent ({sqV i, sqW i} ∪ {a, b})) =
      l * q a b := by
  obtain ⟨e1, e2⟩ := hsqi_inter (hsqi_subB i) (hsqi_pair_sub ha hb)
  rw [hsqi_coeff_sqQuad l i hU, e1, e2, if_pos rfl, if_neg (hsqi_BA i).symm, zero_add,
    coeff_quadPoly hsym hab]

/-- The face-pairing label is determined by the two placements (finite check). -/
private theorem hsqi_label : ∀ i i' : Fin 9, ∀ s t : Fin 8, s ∉ sqFace i' → t ∉ sqFace i' →
    (({sqU i, 7} : Finset (Fin 8)) = ({sqU i', 7} ∪ {s, t}) ∩ sqFace i ∨
      ({sqV i, sqW i} : Finset (Fin 8)) = ({sqU i', 7} ∪ {s, t}) ∩ sqFace i) →
    (({sqU i, 7} : Finset (Fin 8)) = ({sqV i', sqW i'} ∪ {s, t}) ∩ sqFace i ∨
      ({sqV i, sqW i} : Finset (Fin 8)) = ({sqV i', sqW i'} ∪ {s, t}) ∩ sqFace i) → i' = i := by
  decide

private theorem hsqi_ite_ne {l : K} {P Q : Prop} [Decidable P] [Decidable Q] {x y : K}
    (h : x * (((if P then 1 else 0) + (if Q then l else 0)) * y) ≠ 0) : P ∨ Q := by
  by_contra h'
  push Not at h'
  rw [if_neg h'.1, if_neg h'.2] at h
  simp at h

/-- **Identification of members** (any field): for data of the kind, `sqQuad l' i' q'` is
`c · sqQuad l i q` iff `l' = l`, `i' = i` and `q' = c q` pointwise. Project-local (Q18). -/
theorem sqQuad_eq_C_mul_iff {l l' c : K} {i i' : Fin 9} {q q' : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hd' : SqQData l' i' q') :
    sqQuad l' i' q' = C c * sqQuad l i q ↔ l' = l ∧ i' = i ∧ ∀ s t, q' s t = c * q s t := by
  constructor
  · intro h
    obtain ⟨hl, hsym, hdiag, hU, -⟩ := hd
    obtain ⟨hl', hsym', hdiag', hU', s, t, hq'⟩ := hd'
    obtain ⟨hs, ht⟩ := hsqi_suppU hU' s t hq'
    have hst : s ≠ t := fun h ↦ hq' (h ▸ hdiag' s)
    have eA := congrArg
      (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({sqU i', 7} ∪ {s, t}))) h
    have eB := congrArg
      (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({sqV i', sqW i'} ∪ {s, t}))) h
    simp only [coeff_C_mul] at eA eB
    rw [hsqi_coeffA l' i' hsym' hU' hs ht hst, hsqi_coeff_sqQuad l i hU] at eA
    rw [hsqi_coeffB l' i' hsym' hU' hs ht hst, hsqi_coeff_sqQuad l i hU] at eB
    have pA := hsqi_ite_ne (eA ▸ hq')
    have pB := hsqi_ite_ne (eB ▸ mul_ne_zero hl' hq')
    have hii := hsqi_label i i' s t (mem_compl.mp hs) (mem_compl.mp ht) pA pB
    subst hii
    have hall : ∀ a b, q' a b = c * q a b := by
      intro a b
      by_cases g : a ∈ (sqFace i')ᶜ ∧ b ∈ (sqFace i')ᶜ ∧ a ≠ b
      · obtain ⟨ha, hb, hab⟩ := g
        have e := congrArg
          (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({sqU i', 7} ∪ {a, b}))) h
        simp only [coeff_C_mul] at e
        rwa [hsqi_coeffA l' i' hsym' hU' ha hb hab, hsqi_coeffA l i' hsym hU ha hb hab] at e
      · have z : ∀ r : Fin 8 → Fin 8 → K, (∀ s, r s s = 0) →
            (∀ s t, r s t ≠ 0 → s ∉ sqFace i' ∧ t ∉ sqFace i') → r a b = 0 := by
          intro r hr hrU
          by_contra hne
          obtain ⟨h1, h2⟩ := hrU a b hne
          refine g ⟨mem_compl.mpr h1, mem_compl.mpr h2, fun hab ↦ ?_⟩
          subst hab; exact hne (hr a)
        rw [z q' hdiag' hU', z q hdiag hU, mul_zero]
    refine ⟨?_, rfl, hall⟩
    have e2 := hsqi_coeffB l i' hsym hU hs ht hst
    rw [hsqi_coeff_sqQuad l i' hU] at e2
    rw [e2, hall s t] at eB
    have hc : c * q s t ≠ 0 := hall s t ▸ hq'
    apply mul_right_cancel₀ hc
    linear_combination eB
  · rintro ⟨rfl, rfl, h⟩
    have e : q' = fun s t ↦ c * q s t := funext fun s ↦ funext fun t ↦ h s t
    rw [e, hsqi_sqQuad_smul]

end Ident

/-! ## Face pairings with quadratic content modulo the declared relation -/

section Iff

private theorem hsqi_cond {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hb : SQQOrbit l i q l' i' b) (ε : Bool) :
    ∃ i'' b', SQQOrbit l i q l' i'' b' ∧
      cond ε (rename (Symmetry.gen 2) (sqQuad l' i' b)) (sqQuad l' i' b) = sqQuad l' i'' b' := by
  cases ε
  · exact ⟨i', b, hb, rfl⟩
  · exact ⟨_, _, sqqOrbit_rho hb, rename_sqQuad l' i' (sqQData_of_sqqOrbit hd hb).2.1⟩

private theorem hsqi_ne_of_smul {c : K} {q' b : Fin 8 → Fin 8 → K} (hq : ∃ s t, q' s t ≠ 0)
    (h : ∀ s t, q' s t = c * b s t) : c ≠ 0 := by
  obtain ⟨s, t, hst⟩ := hq
  intro hc
  exact hst (by rw [h, hc, zero_mul])

/-- **The forward direction** (characteristic zero, `SqQData l i q`, `SqQData l' i' q'`,
`¬ SqNadm l i q`): a declared equivalence between two members of the kind lies in the inverted
orbit. Project-local (Q18); one kind of the reducible list, not O2-complete, not BHCC. -/
theorem sqqOrbitInv_of_u0DeclEquiv [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q) (hd' : SqQData l' i' q')
    (hN : ¬ SqNadm l i q)
    (h : U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q'))) :
    SQQOrbitInv l i q l' i' q' := by
  obtain ⟨R, ⟨l2, i2, b2, hb2, rfl⟩, hc⟩ :=
    comOrbitSet_of_u0DeclEquiv (polyMA_of_sqqFamily hd) (twistClosed_sqqFamily hd hN)
      ⟨l, i, q, sqqOrbit_refl l i q, rfl⟩ h
  obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
  obtain ⟨i3, b3, hb3, hsrc⟩ := hsqi_cond hd hb2 ε
  rw [hsrc] at hE
  have hL := sqQData_of_sqqOrbit hd hb3
  have hs := hE ▸ signHom_sqQuad l' i' q'
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_sqQuad hL hg hκ hs with ⟨-, -, heq⟩ | ⟨-, -, heq⟩ | ⟨-, hN'⟩
  · rw [heq, ← mul_assoc, ← C_mul] at hE
    obtain ⟨rfl, rfl, hq⟩ := (sqQuad_eq_C_mul_iff hL hd').mp hE
    have e : q' = fun s t ↦ κ * (α ^ 4 * δ ^ 4) * b3 s t :=
      funext fun s ↦ funext fun t ↦ hq s t
    subst e
    exact Or.inl (sqqOrbit_smul hb3 (hsqi_ne_of_smul hd'.2.2.2.2 hq))
  · rw [heq, antiSqQuad_eq hL.1 hL.2.1 hL.2.2.2.1, ← mul_assoc, ← C_mul, ← mul_assoc,
      ← C_mul] at hE
    obtain ⟨rfl, rfl, hq⟩ := (sqQuad_eq_C_mul_iff (sqQData_compData hL) hd').mp hE
    have e : q' = fun s t ↦ _ := funext fun s ↦ funext fun t ↦ hq s t
    subst e
    exact Or.inr (sqqOrbit_smul (sqqOrbit_compData hd.2.1 hb3)
      (hsqi_ne_of_smul hd'.2.2.2.2 hq))
  · exact absurd hN' (not_sqNadm_of_sqqOrbit hd hb3 hN)

/-- **The declared classes of the kind, given a witness** (characteristic zero): for
`SqQData l i q`, `SqQData l' i' q'`, `¬ SqNadm l i q` and a Möbius pole witness for the source,
`sqQuad l i q ~ sqQuad l' i' q'` under `U0DeclEquiv` iff `SQQOrbitInv l i q l' i' q'`. The witness
is an explicit hypothesis (it cannot be dropped: resonant content). Project-local (Q18); one kind
of the reducible list, off the exceptional stratum; not a classification of reducible forms, not
O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqQuad_iff [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q) (hd' : SqQData l' i' q')
    (hN : ¬ SqNadm l i q) (hw : ∃ v, MobiusPoleWitness (evalP (sqQuad l i q)) 0 1 v) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q')) ↔ SQQOrbitInv l i q l' i' q' :=
  ⟨sqqOrbitInv_of_u0DeclEquiv hd hd' hN, u0DeclEquiv_of_sqqOrbitInv hd hw⟩

end Iff

end

end IntegrableSystems.CubeType.HomRedSqQuadInv
