module

public import IntegrableSystems.Classification.CubeTypeN2ProdFaces

/-!
# A linear content times a face pairing

Blueprint chapter `Classification_CubeTypeN2ProdPair`.

* `pairTrip`, `pairLow`, `pairSlot`: the nine face pairings as triples,
  `homFace l i = X_p X₇ + l X_q X_r`; `homFace_eq_pair`, `vars_homFace` (`l ≠ 0`: the square
  `{p, q, r, 7}`), `polyMA_linPoly_mul_homFace_iff` (`linPoly a * homFace l i` is multi-affine iff
  `a` vanishes on the square).
* `slope_homFace`, `solve_homFace`, `eightSlopeRegular_homFace`: data with nonzero initial values
  are eight-slope regular for a face pairing (`l ≠ 0`).
* `pairDen`, `pairNum`, `pairUpper`, `eval_pairUpper`, `pairUpper_ne_zero`: the content on the
  upper faces, cleared of the denominator `z_{p'}`, as a nonzero polynomial.
* `genericAgree_linPoly_mul_homFace_iff` (`K` infinite, `l ≠ 0`, the product multi-affine):
  generic agreement iff `a ≠ 0`; `genericAgree_linPoly_mul_C_mul_homFace_iff` (a nonzero multiple
  of the pairing), `genericAgree_X_zero_mul_homFace` (example).

Scope: a linear content times a nonzero multiple of a face pairing, over any infinite field.
Not proved here: contents of degree `≥ 2` times a face pairing, the shape theorem for reducible
homogeneous cubics (chapter `Classification_CubeTypeN2HomCubicRed`), any statement modulo the
declared relation, N2/O2-completeness, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — a linear content times a face pairing -/

section Basic

/-- The triples `(p, q, r)` of the face pairings: `homFace l i = X_p X₇ + l X_q X_r`.
Project-local. -/
def pairTrip : Fin 9 → Fin 3 → Fin 7 :=
  ![![1, 4, 5], ![4, 1, 5], ![5, 1, 4], ![2, 4, 6], ![4, 2, 6], ![6, 2, 4], ![3, 5, 6],
    ![5, 3, 6], ![6, 3, 5]]

/-- The entry of `upperLow` whose solved value sits in the slot off the square of pairing `i`.
Project-local. -/
def pairLow : Fin 9 → Fin 3 := ![2, 2, 2, 1, 1, 1, 0, 0, 0]

/-- The unique slot among `4, 5, 6` off the square of pairing `i` (`4 + pairLow i`).
Project-local. -/
def pairSlot : Fin 9 → Fin 8 := ![6, 6, 6, 5, 5, 5, 4, 4, 4]

/-- **The face pairing in triple form.** Project-local. -/
theorem homFace_eq_pair (l : K) (i : Fin 9) :
    homFace l i = X (pairTrip i 0).castSucc * X 7 +
      C l * X (pairTrip i 1).castSucc * X (pairTrip i 2).castSucc := by
  fin_cases i <;> rfl

private theorem npp_trip_ne (i : Fin 9) :
    (pairTrip i 0).castSucc ≠ (7 : Fin 8) ∧ (pairTrip i 1).castSucc ≠ (7 : Fin 8) ∧
      (pairTrip i 2).castSucc ≠ (7 : Fin 8) ∧ pairTrip i 0 ≠ pairTrip i 1 ∧
        pairTrip i 0 ≠ pairTrip i 2 ∧ pairTrip i 1 ≠ pairTrip i 2 := by
  fin_cases i <;> decide

private theorem npp_vars_pair {l : K} (hl : l ≠ 0) {p q r : Fin 8} (hp7 : p ≠ 7)
    (hq7 : q ≠ 7) (hr7 : r ≠ 7) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (X p * X 7 + C l * X q * X r : MvPolynomial (Fin 8) K).vars = {p, q, r, 7} := by
  classical
  have e1 : (X p * X 7 : MvPolynomial (Fin 8) K) =
      monomial (Finsupp.single p 1 + Finsupp.single 7 1) 1 := by
    simp [X]
  have e2 : (C l * X q * X r : MvPolynomial (Fin 8) K) =
      monomial (Finsupp.single q 1 + Finsupp.single r 1) l := by
    simp [X, C_mul_monomial]
  have v1 : (X p * X 7 : MvPolynomial (Fin 8) K).vars = {p, 7} := by
    rw [e1, vars_monomial one_ne_zero, Finsupp.support_single_add_single hp7 one_ne_zero
      one_ne_zero]
  have v2 : (C l * X q * X r : MvPolynomial (Fin 8) K).vars = {q, r} := by
    rw [e2, vars_monomial hl, Finsupp.support_single_add_single hqr one_ne_zero one_ne_zero]
  rw [vars_add_of_disjoint, v1, v2]
  · ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [v1, v2]
    simp only [Finset.disjoint_insert_left, Finset.mem_insert, Finset.mem_singleton,
      Finset.disjoint_singleton_left, not_or]
    exact ⟨⟨hpq, hpr⟩, Ne.symm hq7, Ne.symm hr7⟩

/-- **The variables of a face pairing** (`l ≠ 0`): `{p, q, r, 7}`. Project-local. -/
theorem vars_homFace {l : K} (hl : l ≠ 0) (i : Fin 9) :
    (homFace l i).vars = {(pairTrip i 0).castSucc, (pairTrip i 1).castSucc,
      (pairTrip i 2).castSucc, 7} := by
  obtain ⟨h0, h1, h2, h01, h02, h12⟩ := npp_trip_ne i
  rw [homFace_eq_pair]
  exact npp_vars_pair hl h0 h1 h2 (Fin.castSucc_injective _ |>.ne h01)
    (Fin.castSucc_injective _ |>.ne h02) (Fin.castSucc_injective _ |>.ne h12)

private theorem npp_degreeOf_zero {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

private theorem npp_X (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem npp_C (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem npp_mul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  by_cases hv : v ∈ S
  · rw [npp_degreeOf_zero fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [npp_degreeOf_zero fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem npp_add {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

private theorem npp_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  classical
  obtain ⟨h0, -, -, -, -, h12⟩ := npp_trip_ne i
  rw [homFace_eq_pair]
  have hA := npp_mul (npp_X (K := K) (pairTrip i 0).castSucc) (npp_X 7)
    (Finset.disjoint_singleton.mpr h0)
  have hB := npp_mul (npp_mul (npp_C l) (npp_X (pairTrip i 1).castSucc)
    (Finset.disjoint_empty_left _)) (npp_X (pairTrip i 2).castSucc)
    (by simpa using (Fin.castSucc_injective _).ne h12)
  exact (npp_add hA hB).1

private theorem npp_coeff_linPoly_of_ne {a : Fin 8 → K} {m : Fin 8 →₀ ℕ}
    (hm : ∀ s, m ≠ Finsupp.single s 1) : (linPoly a).coeff m = 0 := by
  have e : (linPoly a).coeff m = ∑ s, if Finsupp.single s 1 = m then a s else 0 := by
    simp [linPoly, coeff_C_mul, coeff_X]
  rw [e]
  exact Finset.sum_eq_zero fun s _ ↦ by rw [ite_eq_right (fun h ↦ hm s h.symm)]

private theorem npp_degreeOf_linPoly_pos {a : Fin 8 → K} {s : Fin 8} (hs : a s ≠ 0) :
    1 ≤ (linPoly a).degreeOf s := by
  have hm : Finsupp.single s 1 ∈ (linPoly a).support := by
    rw [mem_support_iff, coeff_linPoly]; exact hs
  simpa using monomial_le_degreeOf s hm

private theorem npp_degreeOf_linPoly_eq_zero {a : Fin 8 → K} {s : Fin 8} (hs : a s = 0) :
    (linPoly a).degreeOf s = 0 := by
  refine Nat.le_zero.mp (degreeOf_le_iff.mpr fun m hm ↦ ?_)
  rw [mem_support_iff] at hm
  by_cases h1 : ∃ t, m = Finsupp.single t 1
  · obtain ⟨t, rfl⟩ := h1
    rw [coeff_linPoly] at hm
    by_cases hts : t = s
    · subst hts; exact absurd hs hm
    · rw [Finsupp.single_eq_of_ne (Ne.symm hts)]
  · push Not at h1
    exact absurd (npp_coeff_linPoly_of_ne h1) hm

private theorem npp_degreeOf_linPoly_le (a : Fin 8 → K) (s : Fin 8) :
    (linPoly a).degreeOf s ≤ 1 := by
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [mem_support_iff] at hm
  by_cases h1 : ∃ t, m = Finsupp.single t 1
  · obtain ⟨t, rfl⟩ := h1
    rw [Finsupp.single_apply]
    split_ifs <;> omega
  · push Not at h1
    exact absurd (npp_coeff_linPoly_of_ne h1) hm

/-- **Multi-affine products** (`l ≠ 0`): `linPoly a * homFace l i` is multi-affine iff `a`
vanishes on the variables of the pairing. Project-local. -/
theorem polyMA_linPoly_mul_homFace_iff {l : K} (_hl : l ≠ 0) (i : Fin 9) (a : Fin 8 → K) :
    PolyMA (linPoly a * homFace l i) ↔ ∀ s ∈ (homFace l i).vars, a s = 0 := by
  -- `l ≠ 0` keeps the variables `{p, q, r, 7}` (`vars_homFace`); the iff holds for every `l`.
  constructor
  · intro h s hs
    by_contra has
    have hL : linPoly a ≠ 0 := fun h0 ↦ has (by rw [← coeff_linPoly a s, h0]; simp)
    have hH : homFace l i ≠ 0 := fun h0 ↦ by rw [h0, vars_0] at hs; simp at hs
    have h3 := h s
    rw [degreeOf_mul_eq hL hH] at h3
    have h1 := npp_degreeOf_linPoly_pos has
    have h2 := mem_vars_iff_degreeOf_ne_zero.mp hs
    omega
  · intro ha v
    refine (degreeOf_mul_le v _ _).trans ?_
    by_cases hv : v ∈ (homFace l i).vars
    · rw [npp_degreeOf_linPoly_eq_zero (ha v hv), zero_add]
      exact npp_polyMA_homFace l i v
    · rw [npp_degreeOf_zero hv, add_zero]
      exact npp_degreeOf_linPoly_le a v

end Basic

/-! ## The regular locus of a face pairing -/

section Regular

private theorem npp_evalP_homFace (l : K) (i : Fin 9) (F : Fin 8 → K) :
    evalP (homFace l i) F = F (pairTrip i 0).castSucc * F 7 +
      l * F (pairTrip i 1).castSucc * F (pairTrip i 2).castSucc := by
  simp [evalP, homFace_eq_pair]

/-- **Slope of a face pairing**: the slot `p` of the triple. Project-local. -/
theorem slope_homFace (l : K) (i : Fin 9) (F : Fin 8 → K) :
    slope (evalP (homFace l i)) F = F (pairTrip i 0).castSucc := by
  obtain ⟨h0, h1, h2, -⟩ := npp_trip_ne i
  simp only [slope, npp_evalP_homFace, update_self, update_of_ne h0, update_of_ne h1,
    update_of_ne h2]
  ring

private theorem npp_solve (l : K) (i : Fin 9) (F : Fin 8 → K) :
    solve (evalP (homFace l i)) F =
      -(l * F (pairTrip i 1).castSucc * F (pairTrip i 2).castSucc) / F (pairTrip i 0).castSucc := by
  obtain ⟨h0, h1, h2, -⟩ := npp_trip_ne i
  rw [solve, slope_homFace]
  simp only [npp_evalP_homFace, update_self, update_of_ne h0, update_of_ne h1,
    update_of_ne h2, mul_zero, zero_add]

/-- **Solved value of a face pairing**: `-l F_q F_r / F_p`. Project-local. -/
theorem solve_homFace (l : K) (i : Fin 9) {F : Fin 8 → K} (_hF : F (pairTrip i 0).castSucc ≠ 0) :
    solve (evalP (homFace l i)) F =
      -(l * F (pairTrip i 1).castSucc * F (pairTrip i 2).castSucc) / F (pairTrip i 0).castSucc :=
  -- the formula holds for every `F` (division by zero is `0`); `hF` marks the regular locus
  npp_solve l i F

/-- **Nonzero data are regular** for a face pairing (`l ≠ 0`). Project-local. -/
theorem eightSlopeRegular_homFace {l : K} (hl : l ≠ 0) (i : Fin 9) {v : Initial K}
    (hv : v.AllNonzero) : v.EightSlopeRegular (evalP (homFace l i)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hv
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_homFace, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
    Initial.x₁₃₄, Initial.x₂₃₄, npp_solve]
  fin_cases i <;>
    simp [pairTrip, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, *]

end Regular

/-! ## The upper face values of a linear content -/

section Upper

/-- The cleared denominator on upper face `u`: the slot `p` of the lower face feeding
`pairSlot i`. Project-local. -/
def pairDen (i : Fin 9) (u : Fin 4) : MvPolynomial (Fin 11) K :=
  X (lowerIdx (upperLow u (pairLow i)) (pairTrip i 0))

/-- The numerator `X_q X_r` of that lower face. Project-local. -/
def pairNum (i : Fin 9) (u : Fin 4) : MvPolynomial (Fin 11) K :=
  X (lowerIdx (upperLow u (pairLow i)) (pairTrip i 1)) *
    X (lowerIdx (upperLow u (pairLow i)) (pairTrip i 2))

/-- **The cleared upper face polynomial** of `linear a` for pairing `i` on upper face `u`.
Project-local. -/
def pairUpper (l : K) (i : Fin 9) (a : Fin 8 → K) (u : Fin 4) : MvPolynomial (Fin 11) K :=
  pairDen i u * (C (a 0) * X (upperIdx u 0) + C (a 1) * X (upperIdx u 1) +
    C (a 2) * X (upperIdx u 2) + C (a 3) * X (upperIdx u 3)) -
      C (l * a (pairSlot i)) * pairNum i u

private theorem npp_ha {l : K} (hl : l ≠ 0) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ (homFace l i).vars, a s = 0) :
    a (pairTrip i 0).castSucc = 0 ∧ a (pairTrip i 1).castSucc = 0 ∧
      a (pairTrip i 2).castSucc = 0 ∧ a 7 = 0 := by
  simp only [vars_homFace hl, Finset.mem_insert, Finset.mem_singleton] at ha
  exact ⟨ha _ (by simp), ha _ (by simp), ha _ (by simp), ha _ (by simp)⟩

/-- **Evaluating the cleared polynomial**: `z_{p'} · linear a` on upper face `u`.
Project-local. -/
theorem eval_pairUpper {l : K} (hl : l ≠ 0) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ (homFace l i).vars, a s = 0) {z : Fin 11 → K} (hz : ∀ k, z k ≠ 0)
    (u : Fin 4) :
    eval z (pairUpper l i a u) =
      eval z (pairDen i u) * linear a ((initialOfCoords z).upperFace (evalP (homFace l i)) u) := by
  obtain ⟨hp, hq, hr, h7⟩ := npp_ha hl i ha
  have z0 := hz 0
  have z1 := hz 1
  have z2 := hz 2
  have z3 := hz 3
  have z4 := hz 4
  have z5 := hz 5
  have z6 := hz 6
  have z7 := hz 7
  have z8 := hz 8
  have z9 := hz 9
  have z10 := hz 10
  fin_cases i <;> simp [pairTrip] at hp hq hr <;> fin_cases u <;>
    simp [pairUpper, pairDen, pairNum, pairTrip, pairLow, pairSlot, upperLow, lowerIdx,
      upperIdx, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, npp_solve,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face, initialOfCoords, linear, hp, hq, hr, h7] <;>
    field_simp <;> ring

private theorem npp_a456 (i : Fin 9) {a : Fin 8 → K} (hp : a (pairTrip i 0).castSucc = 0)
    (hq : a (pairTrip i 1).castSucc = 0) (hr : a (pairTrip i 2).castSucc = 0)
    (ht : a (pairSlot i) = 0) : a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 := by
  fin_cases i <;> simp [pairTrip, pairSlot] at hp hq hr ht ⊢ <;> simp [*]

/-- **The cleared polynomial is nonzero** (`l ≠ 0`, `a ≠ 0` vanishing on the square).
Project-local. -/
theorem pairUpper_ne_zero {l : K} (hl : l ≠ 0) (i : Fin 9) {a : Fin 8 → K} (ha0 : a ≠ 0)
    (ha : ∀ s ∈ (homFace l i).vars, a s = 0) (u : Fin 4) : pairUpper l i a u ≠ 0 := by
  intro h
  obtain ⟨hp, hq, hr, h7⟩ := npp_ha hl i ha
  by_cases ht : a (pairSlot i) = 0
  · obtain ⟨h4, h5, h6⟩ := npp_a456 i hp hq hr ht
    have hL : C (a 0) * X (upperIdx u 0) + C (a 1) * X (upperIdx u 1) +
        C (a 2) * X (upperIdx u 2) + C (a 3) * X (upperIdx u 3) =
          (0 : MvPolynomial (Fin 11) K) := by
      rw [pairUpper, ht, mul_zero, C_0, zero_mul, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (X_ne_zero _)
    have e := fun k ↦ congrArg (eval (Pi.single (upperIdx u k) (1 : K))) hL
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    apply ha0
    funext s
    fin_cases u <;> simp [upperIdx] at e0 e1 e2 e3 <;> fin_cases s <;>
      simp [*]
  · have e := congrArg (MvPolynomial.eval (update (fun _ ↦ (1 : K))
      (lowerIdx (upperLow u (pairLow i)) (pairTrip i 0)) 0)) h
    fin_cases i <;> simp [pairSlot] at ht <;> fin_cases u <;>
      simp [pairUpper, pairDen, pairNum, pairTrip, pairLow, upperLow, lowerIdx, update_apply,
        pairSlot, hl, ht] at e

end Upper

/-! ## The criterion -/

section Criterion

private theorem npp_linear_update_seven {a : Fin 8 → K} (h7 : a 7 = 0) (f : Fin 8 → K) (y : K) :
    linear a (update f 7 y) = linear a f := by
  simp [linear, h7]

private theorem npp_linPoly_ne_zero {a : Fin 8 → K} (ha0 : a ≠ 0) : linPoly a ≠ 0 := by
  intro h
  apply ha0
  funext s
  rw [← coeff_linPoly a s, h]
  simp

private theorem npp_seven_notMem {a : Fin 8 → K} (h7 : a 7 = 0) :
    (7 : Fin 8) ∉ (linPoly a).vars := fun h ↦
  mem_vars_iff_degreeOf_ne_zero.mp h (npp_degreeOf_linPoly_eq_zero h7)

/-- **A linear content times a face pairing** (`K` infinite, `l ≠ 0`, the product
multi-affine): generic agreement iff `a ≠ 0`. Not modulo the declared relation, not N2/O2, not
BHCC. -/
theorem genericAgree_linPoly_mul_homFace_iff [Infinite K] {l : K} (hl : l ≠ 0) (i : Fin 9)
    (a : Fin 8 → K) (hMA : PolyMA (linPoly a * homFace l i)) :
    GenericAgree (evalP (linPoly a * homFace l i)) ↔ a ≠ 0 := by
  constructor
  · rintro hG rfl
    apply ne_zero_of_genericAgree_evalP hG
    have : linPoly (0 : Fin 8 → K) = 0 := by simp [linPoly]
    rw [this, zero_mul]
  intro ha0
  have ha := (polyMA_linPoly_mul_homFace_iff hl i a).mp hMA
  obtain ⟨hp, hq, hr, h7⟩ := npp_ha hl i ha
  have key : evalP (linPoly a * homFace l i) =
      fun f ↦ linear a f * evalP (homFace l i) f := by
    rw [evalP_mul, evalP_linPoly]
  have hA7 := npp_linear_update_seven h7
  have hAR : MultiAffine fun f ↦ linear a f * evalP (homFace l i) f :=
    key ▸ multiAffine_evalP hMA
  rw [key, genericAgree_mul_iff hA7 (multiAffine_evalP (npp_polyMA_homFace l i)) hAR]
  refine ⟨genericAgree_of_homQuadNF ⟨1, one_ne_zero, Or.inr (Or.inr ⟨l, hl, i, by simp⟩)⟩, ?_⟩
  -- a point where all coordinates, the lower values and the cleared upper values are nonzero
  have hlow : ∀ j, redLower a j ≠ 0 := fun j ↦ by
    rw [← prodLower_linPoly]
    exact (prodLower_ne_zero_iff (npp_seven_notMem h7) j).mpr (npp_linPoly_ne_zero ha0)
  have hg : ((∏ k, X k) * (∏ j, redLower a j) * ∏ u, pairUpper l i a u :
      MvPolynomial (Fin 11) K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow j))
      (Finset.prod_ne_zero_iff.mpr fun u _ ↦ pairUpper_ne_zero hl i ha0 ha u)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  rw [map_mul, map_mul, map_prod, map_prod, map_prod] at hz
  have hzk : ∀ k, z k ≠ 0 := fun k ↦ by
    have := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz)) k
      (mem_univ k)
    simpa using this
  have hzl : ∀ j, linear a ((initialOfCoords z).lowerFace j) ≠ 0 := fun j ↦ by
    rw [← eval_redLower]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz)) j
      (mem_univ j)
  have hzu : ∀ u, linear a ((initialOfCoords z).upperFace (evalP (homFace l i)) u) ≠ 0 :=
    fun u ↦ by
      have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) u (mem_univ u)
      rw [eval_pairUpper hl i ha hzk u] at this
      exact right_ne_zero_of_mul this
  have hAN : (initialOfCoords z).AllNonzero :=
    ⟨hzk 0, hzk 1, hzk 2, hzk 3, hzk 4, hzk 5, hzk 6, hzk 7, hzk 8, hzk 9, hzk 10⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := eightSlopeRegular_homFace hl i hAN
  set v := initialOfCoords z
  have s1 : slope (fun f ↦ linear a f * evalP (homFace l i) f) v.faceLower₁₂₃ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 0) r1
  have s2 : slope (fun f ↦ linear a f * evalP (homFace l i) f) v.faceLower₁₂₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 1) r2
  have s3 : slope (fun f ↦ linear a f * evalP (homFace l i) f) v.faceLower₁₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 2) r3
  have s4 : slope (fun f ↦ linear a f * evalP (homFace l i) f) v.faceLower₂₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 3) r4
  have e1 := solve_mul_of_slope_ne_zero hA7 s1
  have e2 := solve_mul_of_slope_ne_zero hA7 s2
  have e3 := solve_mul_of_slope_ne_zero hA7 s3
  have e4 := solve_mul_of_slope_ne_zero hA7 s4
  refine ⟨v, s1, s2, s3, s4, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · rw [Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, e1, e2, e3,
      slope_mul_of_indep hA7]
    exact mul_ne_zero (hzu 0) r5
  · rw [Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₂₃₄, e1, e2, e4,
      slope_mul_of_indep hA7]
    exact mul_ne_zero (hzu 1) r6
  · rw [Initial.faceUpper₃, Initial.x₁₂₃, Initial.x₁₃₄, Initial.x₂₃₄, e1, e3, e4,
      slope_mul_of_indep hA7]
    exact mul_ne_zero (hzu 2) r7
  · rw [Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, e2, e3, e4,
      slope_mul_of_indep hA7]
    exact mul_ne_zero (hzu 3) r8

private theorem npp_polyMA_of_C_mul {κ : K} (hκ : κ ≠ 0) {P : MvPolynomial (Fin 8) K}
    (h : PolyMA (C κ * P)) : PolyMA P := fun v ↦ by
  have e : P = C κ⁻¹ * (C κ * P) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  rw [e]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  exact h v

/-- **Scaled form** (`K` infinite, `κ, l ≠ 0`, the product multi-affine): generic agreement of
`linPoly a * (C κ * homFace l i)` iff `a ≠ 0`. Project-local. -/
theorem genericAgree_linPoly_mul_C_mul_homFace_iff [Infinite K] {κ l : K} (hκ : κ ≠ 0)
    (hl : l ≠ 0) (i : Fin 9) (a : Fin 8 → K) (hMA : PolyMA (linPoly a * (C κ * homFace l i))) :
    GenericAgree (evalP (linPoly a * (C κ * homFace l i))) ↔ a ≠ 0 := by
  have e : linPoly a * (C κ * homFace l i) = C κ * (linPoly a * homFace l i) := by ring
  rw [e] at hMA ⊢
  have ev : evalP (C κ * (linPoly a * homFace l i)) =
      fun f ↦ κ * evalP (linPoly a * homFace l i) f := by
    funext f; simp [evalP]
  rw [ev, Symmetry.genericAgree_smul_iff hκ,
    genericAgree_linPoly_mul_homFace_iff hl i a (npp_polyMA_of_C_mul hκ hMA)]

private theorem npp_linPoly_single (u : Fin 8) (c : K) :
    linPoly (Pi.single u c) = C c * X u := by
  rw [linPoly, Finset.sum_eq_single u]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

/-- **Example** (`K` infinite, `l ≠ 0`): `X₀ · homFace l i` has generic agreement (slot `0`
lies on no square). Project-local. -/
theorem genericAgree_X_zero_mul_homFace [Infinite K] {l : K} (hl : l ≠ 0) (i : Fin 9) :
    GenericAgree (evalP (X 0 * homFace l i)) := by
  have e : (X 0 : MvPolynomial (Fin 8) K) = linPoly (Pi.single 0 1) := by
    simp [npp_linPoly_single]
  have h0 : (pairTrip i 0).castSucc ≠ (0 : Fin 8) ∧ (pairTrip i 1).castSucc ≠ (0 : Fin 8) ∧
      (pairTrip i 2).castSucc ≠ (0 : Fin 8) := by
    fin_cases i <;> decide
  have ha : ∀ s ∈ (homFace l i).vars, (Pi.single 0 1 : Fin 8 → K) s = 0 := by
    intro s hs
    rw [vars_homFace hl] at hs
    have hs0 : s ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
      · decide
    simp [hs0]
  rw [e, genericAgree_linPoly_mul_homFace_iff hl i _
    ((polyMA_linPoly_mul_homFace_iff hl i _).mpr ha)]
  intro h
  simpa using congrFun h 0

end Criterion

end

end IntegrableSystems.CubeType
