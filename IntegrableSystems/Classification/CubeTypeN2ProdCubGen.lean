module

public import IntegrableSystems.Classification.CubeTypeN2ProdPairGen
public import IntegrableSystems.Classification.CubeTypeN2HomCubic
public import IntegrableSystems.Classification.CubeTypeN2HomQuartRed

/-!
# A content of any degree times a cubic face form

Blueprint chapter `Classification_CubeTypeN2ProdCubGen`.

* `mirEmb`, `cubSlot`, `cubLow`, `cubTrip`: the off-square listing of the square of
  `faceCub k r` and the lower-face tables; `cubDen`, `cubNum`: the lower slope and the
  constant part of `faceCub k r` on the lower face feeding the off-square slot `cubSlot k`;
  `cubSub`, `cubUpperGen`: the content `A` on upper face `u`, cleared of the denominator.
* `slope_faceCub`, `solve_faceCub`; `polyMA_mul_faceCub_iff` (all `rᵢ ≠ 0`, `A ≠ 0`);
  `eval_cubDen` (the denominator is the lower slope itself), `eval_cubUpperGen` (arbitrary `r`,
  `A` homogeneous of degree `d` off the square, nonzero denominator: evaluation is
  `cubDen^d · evalP A` on the upper face).
* `genericAgree_mul_faceCub_iff` (`K` infinite, all `rᵢ ≠ 0`, `faceCub k r` generically agreeing,
  `A` homogeneous off the square, the product multi-affine): generic agreement iff `A ≠ 0` and
  the four cleared polynomials are nonzero; `genericAgree_mul_C_mul_faceCub_iff` (scaled).
* `compCub`, `cubResFace`: the mirror cubic (`faceCub` reflected across the direction normal to
  its square) and its first resonant face; `vars_compCub`, `isHomogeneous_compCub`,
  `cubUpperGen_resFace_compCub` (the resonance).
* `cubUpperGen_ne_zero_iff` (any field, all `rᵢ ≠ 0`, `A` multi-affine off the square): the
  four cleared polynomials are nonzero iff `A` is not a multiple of `compCub k r` (the
  substitution `Z_{L_m} ↦ 0` kills `cubNum` and makes the substitution monomial; exponent table
  decided by kernel computation).
* `genericAgree_mul_faceCub_iff_compCub`, `not_genericAgree_compCub_mul_faceCub` (a multi-affine
  sextic product of two nonzero factors without generic agreement),
  `genericAgree_linPoly_mul_faceCub` (linear contents never fail).
* The rung `m = 4`: `genericAgree_mul_faceCub_iff_compCub_of_rel` (`K` algebraically closed,
  `r₀r₃ = r₁r₂` replaces the GA hypothesis on `faceCub k r`); `genericAgree_of_homQuartRedNF`
  (the three shapes of `HomQuartRedNF` are GA); `genericAgree_iff_homQuartRedNF` (reducible
  multi-affine quartic forms, `K` algebraically closed of characteristic `0`) and
  `genericAgree_iff_homQuartic` (all multi-affine quartic forms except the irreducible ones with
  full support).

Scope: over an infinite field, for `faceCub k r` with nonzero coefficients that is itself
generically agreeing, and a homogeneous content `A` off the square with multi-affine product,
generic agreement of the product iff `A ∉ K · compCub k r`; among nonzero contents only degree-3
contents can fail (the zero content fails); nonzero linear contents never fail. The evaluation
lemma `eval_cubUpperGen` holds for arbitrary `r`. The rung `m = 4` is complete up to the
full-support irreducible quartics. Not proved here: `U₀` in degree `4` (the irreducible
full-support quartics), rungs `m ≥ 5`, any statement modulo the declared relation,
N2/O2-completeness, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — a homogeneous content times a cubic face form -/

section Basic

/-- The listing of the four slots off the square `sqEmb k`: its reflection across direction
`k + 1`. Project-local. -/
def mirEmb : Fin 3 → Fin 4 → Fin 8 := ![![0, 2, 3, 6], ![0, 1, 3, 5], ![0, 1, 2, 4]]

/-- The one slot of `{4, 5, 6}` off the square `sqEmb k`. Project-local. -/
def cubSlot : Fin 3 → Fin 8 := ![6, 5, 4]

/-- The entry of `upperLow u` whose lower face feeds slot `cubSlot k`. Project-local. -/
def cubLow : Fin 3 → Fin 3 := ![2, 1, 0]

/-- The three square slots `sqEmb k 0, 1, 2` as elements of `Fin 7`. Project-local. -/
def cubTrip : Fin 3 → Fin 3 → Fin 7 := ![![1, 4, 5], ![2, 4, 6], ![3, 5, 6]]

/-- **The cleared denominator**: the slope of `faceCub k r` on the lower face feeding slot
`cubSlot k` of upper face `u`, as a quadratic form in the initial coordinates. Project-local. -/
def cubDen (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) : MvPolynomial (Fin 11) K :=
  C (r 0) * X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 1)) *
      X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 2)) +
    C (r 1) * X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 0)) *
      X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 2)) +
    C (r 2) * X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 0)) *
      X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 1))

/-- **The numerator**: the constant part `r₃ L₀ L₁ L₂` of that lower face. Project-local. -/
def cubNum (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) : MvPolynomial (Fin 11) K :=
  C (r 3) * X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 0)) *
    X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 1)) *
      X (lowerIdx (upperLow u (cubLow k)) (cubTrip k 2))

/-- **The upper substitution** of `faceCub k r` on upper face `u`: slot `s < 4` goes to
`cubDen r k u * X (upperIdx u s)`, slot `cubSlot k` to `-cubNum r k u`, the rest to `0`.
Project-local. -/
def cubSub (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) : Fin 8 → MvPolynomial (Fin 11) K :=
  fun s ↦ if h : (s : ℕ) < 4 then cubDen r k u * X (upperIdx u ⟨s, h⟩)
    else if s = cubSlot k then -cubNum r k u else 0

/-- **The cleared upper polynomial** of a content `A` for `faceCub k r` on upper face `u`.
Project-local. -/
def cubUpperGen (r : Fin 4 → K) (k : Fin 3) (A : MvPolynomial (Fin 8) K) (u : Fin 4) :
    MvPolynomial (Fin 11) K :=
  aeval (cubSub r k u) A

private theorem npcg_cub_expand (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (X (e j) : MvPolynomial (Fin 8) K) =
      C (r 0) * (X (e 1) * X (e 2) * X (e 3)) +
      C (r 1) * (X (e 0) * X (e 2) * X (e 3)) +
      C (r 2) * (X (e 0) * X (e 1) * X (e 3)) +
      C (r 3) * (X (e 0) * X (e 1) * X (e 2)) := by
  rw [Fin.sum_univ_four,
    show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
    show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
    show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
  simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    Finset.prod_singleton]
  ring

private theorem npcg_faceCub_expand (k : Fin 3) (r : Fin 4 → K) :
    faceCub k r =
      C (r 0) * (X (sqEmb k 1) * X (sqEmb k 2) * X (sqEmb k 3)) +
      C (r 1) * (X (sqEmb k 0) * X (sqEmb k 2) * X (sqEmb k 3)) +
      C (r 2) * (X (sqEmb k 0) * X (sqEmb k 1) * X (sqEmb k 3)) +
      C (r 3) * (X (sqEmb k 0) * X (sqEmb k 1) * X (sqEmb k 2)) :=
  npcg_cub_expand (sqEmb k) r

private theorem npcg_sq_ne (k : Fin 3) :
    sqEmb k 3 = 7 ∧ sqEmb k 0 ≠ 7 ∧ sqEmb k 1 ≠ 7 ∧ sqEmb k 2 ≠ 7 := by
  fin_cases k <;> decide

private theorem npcg_evalP_faceCub (k : Fin 3) (r : Fin 4 → K) (F : Fin 8 → K) :
    evalP (faceCub k r) F =
      r 0 * (F (sqEmb k 1) * F (sqEmb k 2) * F (sqEmb k 3)) +
      r 1 * (F (sqEmb k 0) * F (sqEmb k 2) * F (sqEmb k 3)) +
      r 2 * (F (sqEmb k 0) * F (sqEmb k 1) * F (sqEmb k 3)) +
      r 3 * (F (sqEmb k 0) * F (sqEmb k 1) * F (sqEmb k 2)) := by
  rw [npcg_faceCub_expand]
  simp [evalP]

/-- **Slope of a cubic face form**: the quadratic form `r₀F₁F₂ + r₁F₀F₂ + r₂F₀F₁` in the
three square slots below `7`. Project-local. -/
theorem slope_faceCub (k : Fin 3) (r : Fin 4 → K) (F : Fin 8 → K) :
    slope (evalP (faceCub k r)) F = r 0 * F (sqEmb k 1) * F (sqEmb k 2) +
      r 1 * F (sqEmb k 0) * F (sqEmb k 2) + r 2 * F (sqEmb k 0) * F (sqEmb k 1) := by
  obtain ⟨h3, h0, h1, h2⟩ := npcg_sq_ne k
  simp only [slope, npcg_evalP_faceCub, h3, update_self, update_of_ne h0, update_of_ne h1,
    update_of_ne h2]
  ring

/-- **Solved value of a cubic face form**: `-(r₃F₀F₁F₂)` over the slope (any `F`; division
by `0` is `0`). Project-local. -/
theorem solve_faceCub (k : Fin 3) (r : Fin 4 → K) (F : Fin 8 → K) :
    solve (evalP (faceCub k r)) F = -(r 3 * F (sqEmb k 0) * F (sqEmb k 1) * F (sqEmb k 2)) /
      (r 0 * F (sqEmb k 1) * F (sqEmb k 2) + r 1 * F (sqEmb k 0) * F (sqEmb k 2) +
        r 2 * F (sqEmb k 0) * F (sqEmb k 1)) := by
  obtain ⟨h3, h0, h1, h2⟩ := npcg_sq_ne k
  rw [solve, slope_faceCub]
  simp only [npcg_evalP_faceCub, h3, update_self, update_of_ne h0, update_of_ne h1,
    update_of_ne h2]
  ring

private theorem npcg_degreeOf_zero {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

/-- **Multi-affine products with a cubic face form** (all `rᵢ ≠ 0`, `A ≠ 0`):
`A * faceCub k r` is multi-affine iff `A` is multi-affine and avoids the square.
Project-local. -/
theorem polyMA_mul_faceCub_iff {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hA0 : A ≠ 0) :
    PolyMA (A * faceCub k r) ↔ PolyMA A ∧ ∀ s ∈ (faceCub k r).vars, s ∉ A.vars := by
  have hH : faceCub k r ≠ 0 := (irreducible_faceCub hr).ne_zero
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun s hs hsA ↦ ?_⟩
    · have := h v
      rw [degreeOf_mul_eq hA0 hH] at this
      omega
    · have h3 := h s
      rw [degreeOf_mul_eq hA0 hH] at h3
      have h1 := mem_vars_iff_degreeOf_ne_zero.mp hsA
      have h2 := mem_vars_iff_degreeOf_ne_zero.mp hs
      omega
  · rintro ⟨hMA, hA⟩ v
    refine (degreeOf_mul_le v _ _).trans ?_
    by_cases hv : v ∈ (faceCub k r).vars
    · rw [npcg_degreeOf_zero (hA v hv), zero_add]
      exact polyMA_faceCub k r v
    · rw [npcg_degreeOf_zero hv, add_zero]
      exact hMA v

end Basic

/-! ## Evaluating the cleared polynomial -/

section Eval

private theorem npcg_eval_aeval (σ : Fin 8 → MvPolynomial (Fin 11) K) (z : Fin 11 → K)
    (A : MvPolynomial (Fin 8) K) :
    eval z (aeval σ A) = evalP A (fun s ↦ eval z (σ s)) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [evalP]
  | add p q hp hq => simp [evalP] at hp hq ⊢; rw [hp, hq]
  | mul_X p s hp => simp only [evalP] at hp ⊢; rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

private theorem npcg_eval_congr {σ : Type*} {A : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A := by
  apply eval₂_congr
  intro i c hi hc
  exact h i ((mem_vars_iff_mem_support i).mpr ⟨c, mem_support_iff.mpr hc, hi⟩)

private theorem npcg_eval_smul {σ : Type*} {A : MvPolynomial σ K} {d : ℕ}
    (hh : A.IsHomogeneous d) (δ : K) (F : σ → K) :
    eval (fun s ↦ δ * F s) A = δ ^ d * eval F A := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd := hh (mem_support_iff.mp hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd]
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  ring

private theorem npcg_upper_low (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (u : Fin 4) (s : ℕ)
    (h : s < 4) :
    (initialOfCoords z).upperFace Q u ⟨s, by omega⟩ = z (upperIdx u ⟨s, h⟩) := by
  interval_cases s <;> fin_cases u <;> rfl

private theorem npcg_upper_solved (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (u : Fin 4)
    (e : Fin 3) :
    (initialOfCoords z).upperFace Q u ⟨4 + e, by omega⟩ =
      solve Q ((initialOfCoords z).lowerFace (upperLow u e)) := by
  fin_cases u <;> fin_cases e <;> rfl

private theorem npcg_lower (z : Fin 11 → K) (j : Fin 4) (k : Fin 7) :
    (initialOfCoords z).lowerFace j k.castSucc = z (lowerIdx j k) := by
  fin_cases j <;> fin_cases k <;> rfl

private theorem npcg_trip (k : Fin 3) :
    sqEmb k 0 = (cubTrip k 0).castSucc ∧ sqEmb k 1 = (cubTrip k 1).castSucc ∧
      sqEmb k 2 = (cubTrip k 2).castSucc := by
  fin_cases k <;> decide

private theorem npcg_cubSlot (k : Fin 3) : cubSlot k = ⟨4 + cubLow k, by omega⟩ := by
  fin_cases k <;> rfl

/-- **Evaluating the denominator**: the slope of `faceCub k r` on the lower face feeding slot
`cubSlot k` of upper face `u`. Project-local. -/
theorem eval_cubDen (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) (z : Fin 11 → K) :
    eval z (cubDen r k u) =
      slope (evalP (faceCub k r)) ((initialOfCoords z).lowerFace (upperLow u (cubLow k))) := by
  obtain ⟨e0, e1, e2⟩ := npcg_trip k
  rw [slope_faceCub, e0, e1, e2, npcg_lower, npcg_lower, npcg_lower]
  simp [cubDen]

private theorem npcg_coeff_sum (r : Fin 4 → K) (T : Fin 4 → Finset (Fin 8)) (d : Fin 8 →₀ ℕ) :
    (∑ i, C (r i) * ∏ v ∈ T i, X v).coeff d =
      ∑ i, if Multiaffine.squarefreeExponent (T i) = d then r i else 0 := by
  simp only [coeff_sum, Multiaffine.prod_X_eq_monomial, coeff_C_mul, coeff_monomial, mul_ite,
    mul_one, mul_zero]

private theorem npcg_coeff_sum_self {T : Fin 4 → Finset (Fin 8)} (hT : Injective T)
    (r : Fin 4 → K) (i : Fin 4) :
    (∑ i, C (r i) * ∏ v ∈ T i, X v).coeff (Multiaffine.squarefreeExponent (T i)) = r i := by
  rw [npcg_coeff_sum]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff, hT.eq_iff]
  simp

/-- A monomial with nonzero coefficient puts its support into the variables (any other
coefficients). -/
private theorem npcg_mem_vars_sum {T : Fin 4 → Finset (Fin 8)} (hT : Injective T)
    {r : Fin 4 → K} {i : Fin 4} (hri : r i ≠ 0) {v : Fin 8} (hv : v ∈ T i) :
    v ∈ (∑ i, C (r i) * ∏ v ∈ T i, X v).vars := by
  rw [mem_vars_iff_mem_support]
  exact ⟨_, mem_support_iff.mpr (by rw [npcg_coeff_sum_self hT]; exact hri),
    by rw [Multiaffine.squarefreeExponent_support]; exact hv⟩

/-- The support `U \ {eᵢ}` of the `i`-th monomial of the cubic face form. -/
private def npcg_sqSet (k : Fin 3) (i : Fin 4) : Finset (Fin 8) :=
  (Finset.univ.erase i).image (sqEmb k)

private theorem npcg_sqEmb_injective (k : Fin 3) : Injective (sqEmb k) := by
  fin_cases k <;> decide

private theorem npcg_sqSet_injective (k : Fin 3) : Injective (npcg_sqSet k) := by
  fin_cases k <;> decide

private theorem npcg_faceCub_eq (k : Fin 3) (r : Fin 4 → K) :
    faceCub k r = ∑ i, C (r i) * ∏ v ∈ npcg_sqSet k i, X v := by
  simp only [faceCub, npcg_sqSet]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_image fun x _ y _ h ↦ npcg_sqEmb_injective k h]

/-- A square slot of a monomial with nonzero coefficient is a variable of `faceCub k r`
(any `r`). -/
private theorem npcg_mem_vars_faceCub {k : Fin 3} {r : Fin 4 → K} {i : Fin 4} (hri : r i ≠ 0)
    {v : Fin 8} (hv : v ∈ npcg_sqSet k i) : v ∈ (faceCub k r).vars := by
  rw [npcg_faceCub_eq]
  exact npcg_mem_vars_sum (npcg_sqSet_injective k) hri hv

/-- The slots `≥ 4` other than `cubSlot k`: either `7`, in the support of the first three
monomials, or a solved slot `4 + e` in the support of the last one. -/
private theorem npcg_sq_slots : ∀ (k : Fin 3) (s : Fin 8), 4 ≤ (s : ℕ) → s ≠ cubSlot k →
    (s = 7 ∧ s ∈ npcg_sqSet k 0 ∧ s ∈ npcg_sqSet k 1 ∧ s ∈ npcg_sqSet k 2) ∨
      ((∃ e : Fin 3, s = ⟨4 + e, by omega⟩) ∧ s ∈ npcg_sqSet k 3) := by
  decide

/-- The slotwise identity behind `eval_cubUpperGen` (any `r`). -/
private theorem npcg_eval_cubSub {k : Fin 3} {r : Fin 4 → K}
    (z : Fin 11 → K) (u : Fin 4) (hz : eval z (cubDen r k u) ≠ 0) (s : Fin 8)
    (hs : s ∉ (faceCub k r).vars) :
    eval z (cubSub r k u s) =
      eval z (cubDen r k u) * (initialOfCoords z).upperFace (evalP (faceCub k r)) u s := by
  by_cases h4 : (s : ℕ) < 4
  · have e := npcg_upper_low (evalP (faceCub k r)) z u s h4
    simp only [Fin.eta] at e
    simp [cubSub, h4, e]
  · by_cases ht : s = cubSlot k
    · subst ht
      have hw : eval z (cubSub r k u (cubSlot k)) = -eval z (cubNum r k u) := by
        simp [cubSub, h4]
      rw [hw, npcg_cubSlot k, npcg_upper_solved, solve_faceCub, ← slope_faceCub,
        ← eval_cubDen]
      obtain ⟨e0, e1, e2⟩ := npcg_trip k
      rw [e0, e1, e2, npcg_lower, npcg_lower, npcg_lower]
      simp only [cubNum, eval_X, eval_C, map_mul]
      field_simp
    · have h0 : cubSub r k u s = 0 := by simp [cubSub, h4, ht]
      rcases npcg_sq_slots k s (by omega) ht with ⟨rfl, h70, h71, h72⟩ | ⟨⟨e, rfl⟩, h3⟩
      · -- `δ ≠ 0` forces some `rᵢ ≠ 0` (`i ≤ 2`), and then `7` is a variable of `faceCub`
        exfalso
        apply hz
        by_cases hr0 : r 0 = 0
        · by_cases hr1 : r 1 = 0
          · by_cases hr2 : r 2 = 0
            · simp [cubDen, hr0, hr1, hr2]
            · exact absurd (npcg_mem_vars_faceCub hr2 h72) hs
          · exact absurd (npcg_mem_vars_faceCub hr1 h71) hs
        · exact absurd (npcg_mem_vars_faceCub hr0 h70) hs
      · -- a solved square slot: a variable of `faceCub` if `r₃ ≠ 0`, solved value `0` if `r₃ = 0`
        by_cases hr3 : r 3 = 0
        · rw [h0, npcg_upper_solved, solve_faceCub, hr3]
          simp
        · exact absurd (npcg_mem_vars_faceCub hr3 h3) hs

/-- **Evaluating the cleared polynomial** (any `r`, `A` homogeneous of degree `d` and off the
square, nonzero denominator): `cubDen^d · evalP A` on upper face `u`. Project-local. -/
theorem eval_cubUpperGen {r : Fin 4 → K} {k : Fin 3}
    {A : MvPolynomial (Fin 8) K} {d : ℕ}
    (hh : A.IsHomogeneous d) (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars) {z : Fin 11 → K}
    (u : Fin 4) (hz : eval z (cubDen r k u) ≠ 0) :
    eval z (cubUpperGen r k A u) = eval z (cubDen r k u) ^ d *
      evalP A ((initialOfCoords z).upperFace (evalP (faceCub k r)) u) := by
  rw [cubUpperGen, npcg_eval_aeval, evalP, evalP, ← npcg_eval_smul hh]
  exact npcg_eval_congr fun s hs ↦
    npcg_eval_cubSub z u hz s fun h ↦ hA s h hs

end Eval

/-! ## The criterion -/

section Criterion

private theorem npcg_seven_mem {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    (7 : Fin 8) ∈ (faceCub k r).vars := by
  rw [vars_faceCub hr]; fin_cases k <;> decide

private theorem npcg_upperFace_mul {A R : (Fin 8 → K) → K} (hA : ∀ f y, A (update f 7 y) = A f)
    {v : Initial K} (l1 : slope (fun f ↦ A f * R f) v.faceLower₁₂₃ ≠ 0)
    (l2 : slope (fun f ↦ A f * R f) v.faceLower₁₂₄ ≠ 0)
    (l3 : slope (fun f ↦ A f * R f) v.faceLower₁₃₄ ≠ 0)
    (l4 : slope (fun f ↦ A f * R f) v.faceLower₂₃₄ ≠ 0) (u : Fin 4) :
    v.upperFace (fun f ↦ A f * R f) u = v.upperFace R u := by
  have e1 : v.x₁₂₃ (fun f ↦ A f * R f) = v.x₁₂₃ R := solve_mul_of_slope_ne_zero hA l1
  have e2 : v.x₁₂₄ (fun f ↦ A f * R f) = v.x₁₂₄ R := solve_mul_of_slope_ne_zero hA l2
  have e3 : v.x₁₃₄ (fun f ↦ A f * R f) = v.x₁₃₄ R := solve_mul_of_slope_ne_zero hA l3
  have e4 : v.x₂₃₄ (fun f ↦ A f * R f) = v.x₂₃₄ R := solve_mul_of_slope_ne_zero hA l4
  fin_cases u <;>
    simp only [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, e1, e2, e3, e4]

/-- **A homogeneous content times a cubic face form** (`K` infinite, all `rᵢ ≠ 0`,
`faceCub k r` generically agreeing, `A` homogeneous and off the square, the product
multi-affine): generic agreement iff `A ≠ 0` and the four cleared upper polynomials are
nonzero. Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_mul_faceCub_iff [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hR : GenericAgree (evalP (faceCub k r)))
    {A : MvPolynomial (Fin 8) K} {d : ℕ} (hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars) (hMA : PolyMA (A * faceCub k r)) :
    GenericAgree (evalP (A * faceCub k r)) ↔ A ≠ 0 ∧ ∀ u, cubUpperGen r k A u ≠ 0 := by
  have h7 : (7 : Fin 8) ∉ A.vars := hA 7 (npcg_seven_mem hr)
  have hA7 : ∀ f y, evalP A (update f 7 y) = evalP A f :=
    evalP_update_seven (npcg_degreeOf_zero h7)
  have key : evalP (A * faceCub k r) = fun f ↦ evalP A f * evalP (faceCub k r) f :=
    evalP_mul A _
  have hAR : MultiAffine fun f ↦ evalP A f * evalP (faceCub k r) f :=
    key ▸ multiAffine_evalP hMA
  constructor
  · intro hG
    have hA0 : A ≠ 0 := fun h ↦ ne_zero_of_genericAgree_evalP hG (by rw [h, zero_mul])
    refine ⟨hA0, fun u hu ↦ ?_⟩
    rw [key, genericAgree_mul_iff hA7 (multiAffine_evalP (polyMA_faceCub k r)) hAR] at hG
    obtain ⟨-, v, l1, l2, l3, l4, u1, u2, u3, u4⟩ := hG
    obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
    set v := initialOfCoords z
    have hlow : ∀ j, slope (fun f ↦ evalP A f * evalP (faceCub k r) f) (v.lowerFace j) ≠ 0 := by
      intro j; fin_cases j
      exacts [l1, l2, l3, l4]
    have hup : ∀ u, slope (fun f ↦ evalP A f * evalP (faceCub k r) f)
        (v.upperFace (fun f ↦ evalP A f * evalP (faceCub k r) f) u) ≠ 0 := by
      intro u; fin_cases u
      exacts [u1, u2, u3, u4]
    have hδ : eval z (cubDen r k u) ≠ 0 := by
      have := hlow (upperLow u (cubLow k))
      rw [slope_mul_of_indep hA7] at this
      rw [eval_cubDen]
      exact right_ne_zero_of_mul this
    have e := congrArg (MvPolynomial.eval z) hu
    rw [eval_cubUpperGen hh hA u hδ, map_zero] at e
    have hα := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hδ)
    have := hup u
    rw [npcg_upperFace_mul hA7 l1 l2 l3 l4, slope_mul_of_indep hA7, hα, zero_mul] at this
    exact this rfl
  rintro ⟨hA0, hU⟩
  rw [key, genericAgree_mul_iff hA7 (multiAffine_evalP (polyMA_faceCub k r)) hAR]
  refine ⟨hR, ?_⟩
  -- a point in the certificate locus of `faceCub k r` where the lower values and the cleared
  -- upper values are nonzero
  obtain ⟨gR, hgR0, hgR⟩ := hR
  have hlow : ∀ j, prodLower A j ≠ 0 := fun j ↦ (prodLower_ne_zero_iff h7 j).mpr hA0
  have hg : (gR * (∏ j, prodLower A j) * ∏ u, cubUpperGen r k A u :
      MvPolynomial (Fin 11) K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hgR0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow j))
      (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hU u)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  rw [map_mul, map_mul, map_prod, map_prod] at hz
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, -⟩ := hgR z (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  set v := initialOfCoords z
  have hzl : ∀ j, evalP A (v.lowerFace j) ≠ 0 := fun j ↦ by
    rw [← eval_prodLower]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz)) j
      (mem_univ j)
  have rl : ∀ j, slope (evalP (faceCub k r)) (v.lowerFace j) ≠ 0 := by
    intro j; fin_cases j
    exacts [r1, r2, r3, r4]
  have hzu : ∀ u, evalP A (v.upperFace (evalP (faceCub k r)) u) ≠ 0 :=
    fun u ↦ by
      have hδ : eval z (cubDen r k u) ≠ 0 := by
        rw [eval_cubDen]; exact rl _
      have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) u (mem_univ u)
      rw [eval_cubUpperGen hh hA u hδ] at this
      exact right_ne_zero_of_mul this
  have s1 : slope (fun f ↦ evalP A f * evalP (faceCub k r) f) v.faceLower₁₂₃ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 0) r1
  have s2 : slope (fun f ↦ evalP A f * evalP (faceCub k r) f) v.faceLower₁₂₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 1) r2
  have s3 : slope (fun f ↦ evalP A f * evalP (faceCub k r) f) v.faceLower₁₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 2) r3
  have s4 : slope (fun f ↦ evalP A f * evalP (faceCub k r) f) v.faceLower₂₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7]; exact mul_ne_zero (hzl 3) r4
  have rr : ∀ u, slope (evalP (faceCub k r)) (v.upperFace (evalP (faceCub k r)) u) ≠ 0 := by
    intro u; fin_cases u
    exacts [r5, r6, r7, r8]
  have hup : ∀ u, slope (fun f ↦ evalP A f * evalP (faceCub k r) f)
      (v.upperFace (fun f ↦ evalP A f * evalP (faceCub k r) f) u) ≠ 0 := fun u ↦ by
    rw [npcg_upperFace_mul hA7 s1 s2 s3 s4, slope_mul_of_indep hA7]
    exact mul_ne_zero (hzu u) (rr u)
  exact ⟨v, s1, s2, s3, s4, hup 0, hup 1, hup 2, hup 3⟩

private theorem npcg_polyMA_of_C_mul {κ : K} (hκ : κ ≠ 0) {P : MvPolynomial (Fin 8) K}
    (h : PolyMA (C κ * P)) : PolyMA P := fun v ↦ by
  have e : P = C κ⁻¹ * (C κ * P) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  rw [e]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  exact h v

/-- **Scaled form** (`K` infinite, `κ ≠ 0`): the criterion of `genericAgree_mul_faceCub_iff`
for `A * (C κ * faceCub k r)`. Project-local. -/
theorem genericAgree_mul_C_mul_faceCub_iff [Infinite K] {κ : K} (hκ : κ ≠ 0) {k : Fin 3}
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hR : GenericAgree (evalP (faceCub k r)))
    {A : MvPolynomial (Fin 8) K} {d : ℕ} (hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars) (hMA : PolyMA (A * (C κ * faceCub k r))) :
    GenericAgree (evalP (A * (C κ * faceCub k r))) ↔ A ≠ 0 ∧ ∀ u, cubUpperGen r k A u ≠ 0 := by
  have e : A * (C κ * faceCub k r) = C κ * (A * faceCub k r) := by ring
  rw [e] at hMA ⊢
  have ev : evalP (C κ * (A * faceCub k r)) = fun f ↦ κ * evalP (A * faceCub k r) f := by
    funext f; simp [evalP]
  rw [ev, Symmetry.genericAgree_smul_iff hκ,
    genericAgree_mul_faceCub_iff hr hR hh hA (npcg_polyMA_of_C_mul hκ hMA)]

end Criterion

/-! ## The mirror cubic -/

section Mirror

/-- **The mirror cubic**: `faceCub k r` with the square listing `sqEmb k` replaced by the
off-square listing `mirEmb k`. Project-local. -/
def compCub (k : Fin 3) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, X (mirEmb k j)

/-- The first upper face on which the mirror cubic is resonant. Project-local. -/
def cubResFace : Fin 3 → Fin 4 := ![0, 1, 2]

private theorem npcg_mirEmb_injective (k : Fin 3) : Injective (mirEmb k) := by
  fin_cases k <;> decide

/-- The support `O \ {mᵢ}` of the `i`-th monomial of the mirror cubic. -/
private def npcg_cubSet (k : Fin 3) (i : Fin 4) : Finset (Fin 8) :=
  (Finset.univ.erase i).image (mirEmb k)

private theorem npcg_mem_cubSet {k : Fin 3} {i j : Fin 4} :
    mirEmb k j ∈ npcg_cubSet k i ↔ j ≠ i := by
  rw [npcg_cubSet, (npcg_mirEmb_injective k).mem_finset_image, mem_erase]
  simp

private theorem npcg_cubSet_injective (k : Fin 3) : Injective (npcg_cubSet k) := by
  intro i i' h
  by_contra hne
  have hm : mirEmb k i ∈ npcg_cubSet k i' := npcg_mem_cubSet.mpr hne
  rw [← h, npcg_mem_cubSet] at hm
  exact hm rfl

private theorem npcg_compCub_eq (k : Fin 3) (r : Fin 4 → K) :
    compCub k r = ∑ i, C (r i) * ∏ v ∈ npcg_cubSet k i, X v := by
  simp only [compCub, npcg_cubSet]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_image fun x _ y _ h ↦ npcg_mirEmb_injective k h]

private theorem npcg_vars_sum {T : Fin 4 → Finset (Fin 8)} (hT : Injective T) {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) : (∑ i, C (r i) * ∏ v ∈ T i, X v).vars = Finset.univ.biUnion T := by
  ext v
  rw [mem_vars_iff_mem_support, mem_biUnion]
  constructor
  · rintro ⟨d, hd, hv⟩
    rw [mem_support_iff, npcg_coeff_sum] at hd
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hdi : Multiaffine.squarefreeExponent (T i) = d := by
      by_contra h
      simp [h] at hi
    subst hdi
    rw [Multiaffine.squarefreeExponent_support] at hv
    exact ⟨i, mem_univ _, hv⟩
  · rintro ⟨i, -, hv⟩
    exact ⟨_, mem_support_iff.mpr (by rw [npcg_coeff_sum_self hT]; exact hr i),
      by rw [Multiaffine.squarefreeExponent_support]; exact hv⟩

/-- **Variables of the mirror cubic** (all `rᵢ ≠ 0`): the four slots off the square.
Project-local. -/
theorem vars_compCub {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    (compCub k r).vars = Finset.univ.image (mirEmb k) := by
  rw [npcg_compCub_eq, npcg_vars_sum (npcg_cubSet_injective k) hr]
  fin_cases k <;> decide

/-- **The mirror cubic is a cubic form** (any `r`). Project-local. -/
theorem isHomogeneous_compCub (k : Fin 3) (r : Fin 4 → K) : (compCub k r).IsHomogeneous 3 := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have h := IsHomogeneous.prod (Finset.univ.erase i) (fun j ↦ (X (mirEmb k j) :
    MvPolynomial (Fin 8) K)) (fun _ ↦ 1) fun j _ ↦ isHomogeneous_X K _
  have hc : ∑ j ∈ Finset.univ.erase i, (fun _ ↦ 1) j = 3 := by
    simp [Finset.card_erase_of_mem]
  rw [hc] at h
  exact h.C_mul _

/-- **The resonance**: the cleared upper polynomial of the mirror cubic vanishes on upper face
`cubResFace k` (any `r`). Project-local. -/
theorem cubUpperGen_resFace_compCub (k : Fin 3) (r : Fin 4 → K) :
    cubUpperGen r k (compCub k r) (cubResFace k) = 0 := by
  rw [cubUpperGen, compCub, npcg_cub_expand]
  fin_cases k <;>
    simp [cubSub, mirEmb, cubSlot, cubResFace, cubDen, cubNum, cubTrip, cubLow, upperLow,
      lowerIdx, upperIdx] <;> ring

end Mirror

/-! ## Which contents fail: the multiples of the mirror cubic -/

section Resonance

/-- The three off-square slots below `4`. -/
private def npcg_O3 (k : Fin 3) : Finset (Fin 8) := {mirEmb k 0, mirEmb k 1, mirEmb k 2}

/-- The three lower coordinates `L₀, L₁, L₂` feeding slot `cubSlot k` of upper face `u`. -/
private def npcg_L (k : Fin 3) (u : Fin 4) (m : Fin 3) : Fin 11 :=
  lowerIdx (upperLow u (cubLow k)) (cubTrip k m)

/-- The coordinate read by slot `v < 4` of upper face `u`. -/
private def npcg_rho (u : Fin 4) (v : Fin 8) : Fin 11 :=
  if h : (v : ℕ) < 4 then upperIdx u ⟨v, h⟩ else 0

/-- The substitution `Z_{L_m} ↦ 0`. -/
private def npcg_phi (k : Fin 3) (u : Fin 4) (m : Fin 3) : Fin 11 → MvPolynomial (Fin 11) K :=
  fun i ↦ if i = npcg_L k u m then 0 else X i

/-- The two indices other than `m`. -/
private def npcg_o1 : Fin 3 → Fin 3 := ![1, 0, 0]

private def npcg_o2 : Fin 3 → Fin 3 := ![2, 2, 1]

/-- The exponent of the monomial `φ_m (cubSub r k u v)`. -/
private def npcg_eps (k : Fin 3) (u : Fin 4) (m : Fin 3) (v : Fin 8) : Fin 11 →₀ ℕ :=
  Finsupp.single (npcg_L k u (npcg_o1 m)) 1 + Finsupp.single (npcg_L k u (npcg_o2 m)) 1 +
    Finsupp.single (npcg_rho u v) 1

/-- `npcg_eps` as a plain function, for kernel computation. -/
private def npcg_epsF (k : Fin 3) (u : Fin 4) (m : Fin 3) (v : Fin 8) (x : Fin 11) : ℕ :=
  (if npcg_L k u (npcg_o1 m) = x then 1 else 0) + (if npcg_L k u (npcg_o2 m) = x then 1 else 0) +
    (if npcg_rho u v = x then 1 else 0)

/-- The coefficient of the monomial `φ_m (cubSub r k u v)`. -/
private def npcg_kap (k : Fin 3) (u : Fin 4) (m : Fin 3) (r : Fin 4 → K) (v : Fin 8) : K :=
  if npcg_rho u v = npcg_L k u m then 0 else r m.castSucc

private theorem npcg_eps_apply (k : Fin 3) (u : Fin 4) (m : Fin 3) (v : Fin 8) (x : Fin 11) :
    npcg_eps k u m v x = npcg_epsF k u m v x := by
  simp [npcg_eps, npcg_epsF, Finsupp.single_apply]

/-- **The exponent table** (kernel computation over all `(k, u, m)` and all pairs of subsets of
the three off-square slots below `4`): distinct subsets have distinct image exponents. -/
private theorem npcg_G : ∀ (k : Fin 3) (u : Fin 4) (m : Fin 3), ∀ T ∈ (npcg_O3 k).powerset,
    ∀ T' ∈ (npcg_O3 k).powerset,
      (∀ x, ∑ v ∈ T, npcg_epsF k u m v x = ∑ v ∈ T', npcg_epsF k u m v x) → T = T' := by
  decide +kernel

private theorem npcg_eps_inj (k : Fin 3) (u : Fin 4) (m : Fin 3) {T T' : Finset (Fin 8)}
    (hT : T ∈ (npcg_O3 k).powerset) (hT' : T' ∈ (npcg_O3 k).powerset)
    (h : ∑ v ∈ T, npcg_eps k u m v = ∑ v ∈ T', npcg_eps k u m v) : T = T' := by
  refine npcg_G k u m T hT T' hT' fun x ↦ ?_
  have := congrArg (fun e : Fin 11 →₀ ℕ ↦ e x) h
  simpa only [Finsupp.finsetSum_apply, npcg_eps_apply] using this

private theorem npcg_L_ne : ∀ (k : Fin 3) (u : Fin 4),
    npcg_L k u 0 ≠ npcg_L k u 1 ∧ npcg_L k u 0 ≠ npcg_L k u 2 ∧ npcg_L k u 1 ≠ npcg_L k u 2 := by
  decide

private theorem npcg_O3_lt : ∀ (k : Fin 3), ∀ s ∈ npcg_O3 k, (s : ℕ) < 4 := by
  decide

private theorem npcg_phi_den (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) (m : Fin 3) :
    aeval (npcg_phi k u m) (cubDen r k u) =
      monomial (Finsupp.single (npcg_L k u (npcg_o1 m)) 1 +
        Finsupp.single (npcg_L k u (npcg_o2 m)) 1) (r m.castSucc) := by
  obtain ⟨h01, h02, h12⟩ := npcg_L_ne k u
  simp only [npcg_L] at h01 h02 h12
  have hm : ∀ (a b : Fin 11) (c : K), (C c * X a * X b : MvPolynomial (Fin 11) K) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) c := fun a b c ↦ by
    rw [X, X, mul_assoc, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]
  rw [← hm]
  fin_cases m <;>
    simp [cubDen, npcg_phi, npcg_L, npcg_o1, npcg_o2, h01, h02, h12, Ne.symm h01, Ne.symm h02,
      Ne.symm h12]

private theorem npcg_phi_sub (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) (m : Fin 3) :
    ∀ s ∈ npcg_O3 k, aeval (npcg_phi k u m) (cubSub r k u s) =
      monomial (npcg_eps k u m s) (npcg_kap k u m r s) := by
  intro s hs
  have h := npcg_O3_lt k s hs
  have hρ : npcg_rho u s = upperIdx u ⟨s, h⟩ := by simp [npcg_rho, h]
  rw [cubSub, dif_pos h, map_mul, npcg_phi_den, aeval_X, npcg_eps, npcg_kap, hρ]
  by_cases he : upperIdx u ⟨s, h⟩ = npcg_L k u m
  · simp [npcg_phi, he]
  · simp only [npcg_phi, if_neg he, X, monomial_mul_monomial, mul_one]

private theorem npcg_prod_monomial {ι : Type*} (T : Finset ι) (ε : ι → Fin 11 →₀ ℕ)
    (κ : ι → K) :
    ∏ v ∈ T, (monomial (ε v) (κ v) : MvPolynomial (Fin 11) K) =
      monomial (∑ v ∈ T, ε v) (∏ v ∈ T, κ v) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [prod_insert ha, prod_insert ha, sum_insert ha, ih, monomial_mul_monomial]

private theorem npcg_coeff_aeval {O : Finset (Fin 8)} {σ : Fin 8 → MvPolynomial (Fin 11) K}
    {ε : Fin 8 → Fin 11 →₀ ℕ} {κ : Fin 8 → K} (hσ : ∀ s ∈ O, σ s = monomial (ε s) (κ s))
    (c : Finset (Fin 8) → K) (m : Fin 11 →₀ ℕ) :
    (aeval σ (∑ T ∈ O.powerset, C (c T) * ∏ v ∈ T, X v)).coeff m =
      ∑ T ∈ O.powerset, if ∑ v ∈ T, ε v = m then c T * ∏ v ∈ T, κ v else 0 := by
  classical
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [map_mul, aeval_C, map_prod,
    Finset.prod_congr rfl fun v hv ↦ (aeval_X σ v).trans (hσ v (Finset.mem_powerset.mp hT hv)),
    npcg_prod_monomial, algebraMap_eq, C_mul_monomial, coeff_monomial]

private theorem npcg_aeval_aeval (φ : Fin 11 → MvPolynomial (Fin 11) K)
    (σ : Fin 8 → MvPolynomial (Fin 11) K) (P : MvPolynomial (Fin 8) K) :
    aeval φ (aeval σ P) = aeval (fun s ↦ aeval φ (σ s)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

/-- **The kill lemma**: after `Z_{L_m} ↦ 0`, a vanishing cleared polynomial of a content
supported on the three off-square slots below `4` has zero coefficient on every subset avoiding
`L_m`. -/
private theorem npcg_kill {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (k : Fin 3) (u : Fin 4)
    (m : Fin 3) (e : Finset (Fin 8) → K)
    (h : aeval (npcg_phi (K := K) k u m)
      (aeval (cubSub r k u) (∑ T ∈ (npcg_O3 k).powerset, C (e T) * ∏ v ∈ T, X v)) = 0)
    {T0 : Finset (Fin 8)} (hT0 : T0 ∈ (npcg_O3 k).powerset)
    (hv : ∀ v ∈ T0, npcg_rho u v ≠ npcg_L k u m) : e T0 = 0 := by
  classical
  rw [npcg_aeval_aeval] at h
  have hc := npcg_coeff_aeval (npcg_phi_sub r k u m) e (∑ v ∈ T0, npcg_eps k u m v)
  have h0 : (0 : MvPolynomial (Fin 11) K).coeff (∑ v ∈ T0, npcg_eps k u m v) = 0 := by simp
  rw [h, h0, Finset.sum_eq_single T0, if_pos rfl] at hc
  · refine (mul_eq_zero.mp hc.symm).resolve_right ?_
    refine Finset.prod_ne_zero_iff.mpr fun v hvT ↦ ?_
    rw [npcg_kap, if_neg (hv v hvT)]
    exact hr _
  · intro T hT hne
    rw [if_neg]
    exact fun he ↦ hne (npcg_eps_inj k u m hT hT0 he)
  · exact fun h ↦ absurd hT0 h

/-- Resonance of upper face `u`: the three off-square slots below `4` read `L₀, L₁, L₂` in
order. -/
private def npcg_res (k : Fin 3) (u : Fin 4) : Prop :=
  ∀ i : Fin 3, npcg_rho u (mirEmb k i.castSucc) = npcg_L k u i

private instance (k : Fin 3) (u : Fin 4) : Decidable (npcg_res k u) := by
  unfold npcg_res; infer_instance

/-- **Resonance table**: each upper face is resonant or misses some `L_m` entirely. -/
private theorem npcg_cases : ∀ (k : Fin 3) (u : Fin 4),
    npcg_res k u ∨ ∃ m, ∀ v ∈ npcg_O3 k, npcg_rho u v ≠ npcg_L k u m := by
  decide

/-- **Goodness table**: every proper subset of the three slots misses some `L_m`. -/
private theorem npcg_good : ∀ (k : Fin 3) (u : Fin 4), ∀ T0 ∈ (npcg_O3 k).powerset,
    T0 ≠ npcg_O3 k → ∃ m, ∀ v ∈ T0, npcg_rho u v ≠ npcg_L k u m := by
  decide +kernel

private theorem npcg_off (k : Fin 3) : ∀ s : Fin 8,
    s ∉ principalSupport (sqIdx k) → s ∈ insert (cubSlot k) (npcg_O3 k) := by
  fin_cases k <;> decide

private theorem npcg_slot (k : Fin 3) :
    cubSlot k ∉ npcg_O3 k ∧ ¬ ((cubSlot k : Fin 8) : ℕ) < 4 := by
  fin_cases k <;> decide

private theorem npcg_O3_eq (k : Fin 3) :
    mirEmb k 0 ≠ mirEmb k 1 ∧ mirEmb k 0 ≠ mirEmb k 2 ∧ mirEmb k 1 ≠ mirEmb k 2 ∧
      (npcg_O3 k).erase (mirEmb k 0) = {mirEmb k 1, mirEmb k 2} ∧
      (npcg_O3 k).erase (mirEmb k 1) = {mirEmb k 0, mirEmb k 2} ∧
      (npcg_O3 k).erase (mirEmb k 2) = {mirEmb k 0, mirEmb k 1} := by
  fin_cases k <;> decide

private theorem npcg_phi_num (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) (m : Fin 3) :
    aeval (npcg_phi (K := K) k u m) (cubNum r k u) = 0 := by
  fin_cases m <;> simp [cubNum, npcg_phi, npcg_L]

private theorem npcg_den_ne_zero {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (k : Fin 3) (u : Fin 4) :
    cubDen r k u ≠ 0 := by
  intro h
  have := npcg_phi_den r k u 0
  rw [h, map_zero, eq_comm, monomial_eq_zero] at this
  exact hr _ this

private theorem npcg_cubSub_lt (r : Fin 4 → K) (k : Fin 3) (u : Fin 4) :
    ∀ s ∈ npcg_O3 k, cubSub r k u s = cubDen r k u * X (npcg_rho u s) := by
  intro s hs
  have h := npcg_O3_lt k s hs
  simp [cubSub, npcg_rho, h]

/-- The coefficients of the quadratic part `B` of the mirror cubic, `compCub = r₃ X_aX_bX_c +
X_t B`. -/
private def npcg_bco (k : Fin 3) (r : Fin 4 → K) (T : Finset (Fin 8)) : K :=
  ∑ i : Fin 3, if T = (npcg_O3 k).erase (mirEmb k i.castSucc) then r i.castSucc else 0

/-- The quadratic part `B` of the mirror cubic. -/
private def npcg_B (k : Fin 3) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i : Fin 3, C (r i.castSucc) * ∏ v ∈ (npcg_O3 k).erase (mirEmb k i.castSucc), X v

private theorem npcg_bco_sum (k : Fin 3) (r : Fin 4 → K) :
    ∑ T ∈ (npcg_O3 k).powerset, C (npcg_bco k r T) * ∏ v ∈ T, X v = npcg_B k r := by
  classical
  simp only [npcg_bco, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, npcg_B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ∀ T : Finset (Fin 8),
      C (if T = (npcg_O3 k).erase (mirEmb k i.castSucc) then r i.castSucc else 0) *
        ∏ v ∈ T, (X v : MvPolynomial (Fin 8) K) =
      if (npcg_O3 k).erase (mirEmb k i.castSucc) = T then
        C (r i.castSucc) * ∏ v ∈ (npcg_O3 k).erase (mirEmb k i.castSucc), X v else 0 := by
    intro T
    by_cases hT : T = (npcg_O3 k).erase (mirEmb k i.castSucc)
    · rw [if_pos hT, if_pos hT.symm, hT]
    · rw [if_neg hT, if_neg (Ne.symm hT), C_0, zero_mul]
  simp only [h]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_powerset.mpr (Finset.erase_subset _ _))]

private theorem npcg_split (k : Fin 3) (r : Fin 4 → K) :
    compCub k r = C (r 3) * ∏ v ∈ npcg_O3 k, X v + X (cubSlot k) * npcg_B k r := by
  obtain ⟨h01, h02, h12, e0, e1, e2⟩ := npcg_O3_eq k
  have hc : mirEmb k 3 = cubSlot k := by fin_cases k <;> rfl
  rw [compCub, npcg_cub_expand, npcg_B, Fin.sum_univ_three]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = 2 from rfl, e0, e1,
    e2, Finset.prod_pair h01, Finset.prod_pair h02, Finset.prod_pair h12, hc]
  rw [npcg_O3, Finset.prod_insert (show mirEmb k 0 ∉ ({mirEmb k 1, mirEmb k 2} : Finset (Fin 8))
      by simp [h01, h02]), Finset.prod_pair h12]
  ring

private theorem npcg_res_facts (r : Fin 4 → K) {k : Fin 3} {u : Fin 4} (hres : npcg_res k u) :
    aeval (cubSub r k u) (∏ v ∈ npcg_O3 k, (X v : MvPolynomial (Fin 8) K)) = cubDen r k u ^ 3 *
      (X (npcg_L k u 0) * X (npcg_L k u 1) * X (npcg_L k u 2)) ∧
    aeval (cubSub r k u) (npcg_B k r) = cubDen r k u ^ 3 := by
  obtain ⟨h01, h02, h12, e0, e1, e2⟩ := npcg_O3_eq k
  have m0 : mirEmb k 0 ∈ npcg_O3 k := by simp [npcg_O3]
  have m1 : mirEmb k 1 ∈ npcg_O3 k := by simp [npcg_O3]
  have m2 : mirEmb k 2 ∈ npcg_O3 k := by simp [npcg_O3]
  have s0 := npcg_cubSub_lt r k u _ m0
  have s1 := npcg_cubSub_lt r k u _ m1
  have s2 := npcg_cubSub_lt r k u _ m2
  have r0 := hres 0
  have r1 := hres 1
  have r2 := hres 2
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = 2 from rfl] at r0 r1 r2
  rw [r0] at s0
  rw [r1] at s1
  rw [r2] at s2
  have hD : cubDen r k u = C (r 0) * X (npcg_L k u 1) * X (npcg_L k u 2) +
      C (r 1) * X (npcg_L k u 0) * X (npcg_L k u 2) +
      C (r 2) * X (npcg_L k u 0) * X (npcg_L k u 1) := rfl
  constructor
  · rw [npcg_O3, Finset.prod_insert (show mirEmb k 0 ∉ ({mirEmb k 1, mirEmb k 2} : Finset (Fin 8))
      by simp [h01, h02]), Finset.prod_pair h12, map_mul, map_mul, aeval_X, aeval_X, aeval_X,
      s0, s1, s2]
    ring
  · rw [npcg_B, Fin.sum_univ_three]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = 2 from rfl, e0, e1,
      e2, Finset.prod_pair h01, Finset.prod_pair h02, Finset.prod_pair h12, map_add, map_mul,
      aeval_C, aeval_X, s0, s1, s2, algebraMap_eq]
    linear_combination -(cubDen r k u) ^ 2 * hD

/-- A vanishing cleared polynomial forces a multiple of the mirror cubic. -/
private theorem npcg_eq_of_zero {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hMA : PolyMA A) (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars)
    {u : Fin 4} (h0 : cubUpperGen r k A u = 0) : ∃ c : K, A = C c * compCub k r := by
  classical
  obtain ⟨ht, ht4⟩ := npcg_slot k
  have hsub : A.vars ⊆ insert (cubSlot k) (npcg_O3 k) := fun s hs ↦
    npcg_off k s (by rw [← vars_faceCub hr]; exact fun h ↦ hA s h hs)
  have hexp := eq_sum_powerset_of_vars_subset hMA hsub
  set c : Finset (Fin 8) → K := fun T ↦ Multiaffine.recover A T with hc
  set A0 : MvPolynomial (Fin 8) K := ∑ T ∈ (npcg_O3 k).powerset, C (c T) * ∏ v ∈ T, X v
    with hA0def
  set A1 : MvPolynomial (Fin 8) K :=
    ∑ T ∈ (npcg_O3 k).powerset, C (c (insert (cubSlot k) T)) * ∏ v ∈ T, X v with hA1def
  have hsplit : A = A0 + X (cubSlot k) * A1 := by
    refine hexp.trans ?_
    rw [Finset.sum_powerset_insert ht, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_insert fun h ↦ ht (Finset.mem_powerset.mp hT h)]
    ring
  set M : MvPolynomial (Fin 11) K := X (npcg_L k u 0) * X (npcg_L k u 1) * X (npcg_L k u 2)
    with hMdef
  have hN : cubNum r k u = C (r 3) * M := by simp only [cubNum, hMdef, npcg_L]; ring
  have hσt : cubSub r k u (cubSlot k) = -(C (r 3) * M) := by
    rw [← hN]; simp [cubSub, ht4]
  have hmain : aeval (cubSub r k u) A0 - C (r 3) * M * aeval (cubSub r k u) A1 = 0 := by
    have := h0
    rw [cubUpperGen, hsplit, map_add, map_mul, aeval_X, hσt] at this
    linear_combination this
  have hkill0 : ∀ m, ∀ T0 ∈ (npcg_O3 k).powerset, (∀ v ∈ T0, npcg_rho u v ≠ npcg_L k u m) →
      c T0 = 0 := by
    intro m T0 hT0 hv
    refine npcg_kill hr k u m c ?_ hT0 hv
    have := congrArg (aeval (npcg_phi (K := K) k u m)) hmain
    rw [map_sub, map_mul, ← hN, npcg_phi_num, zero_mul, sub_zero, map_zero] at this
    exact this
  have hA0 : A0 = C (c (npcg_O3 k)) * ∏ v ∈ npcg_O3 k, X v := by
    rw [hA0def, Finset.sum_eq_single (npcg_O3 k)]
    · intro T hT hne
      obtain ⟨m, hm⟩ := npcg_good k u T hT hne
      rw [hkill0 m T hT hm, C_0, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_powerset_self _) h
  have hM0 : M ≠ 0 := mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)
  have hr3 : (C (r 3) : MvPolynomial (Fin 11) K) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact hr 3
  rcases npcg_cases k u with hres | ⟨m, hm⟩
  · obtain ⟨hP, hB⟩ := npcg_res_facts r hres
    set α := c (npcg_O3 k) with hα
    have h1 : C (r 3) * aeval (cubSub r k u) A1 = C α * cubDen r k u ^ 3 := by
      have := hmain
      rw [hA0, map_mul, aeval_C, hP, algebraMap_eq] at this
      apply mul_left_cancel₀ hM0
      linear_combination -this
    set c1 : Finset (Fin 8) → K := fun T ↦ c (insert (cubSlot k) T) - α / r 3 * npcg_bco k r T
      with hc1def
    have hA1' : ∑ T ∈ (npcg_O3 k).powerset, C (c1 T) * ∏ v ∈ T, X v =
        A1 - C (α / r 3) * npcg_B k r := by
      rw [← npcg_bco_sum, Finset.mul_sum, hA1def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [hc1def, C_sub, C_mul]
      ring
    have hz1 : aeval (cubSub r k u) (∑ T ∈ (npcg_O3 k).powerset, C (c1 T) * ∏ v ∈ T, X v) = 0 := by
      rw [hA1', map_sub, map_mul, aeval_C, hB, algebraMap_eq]
      apply mul_left_cancel₀ hr3
      rw [mul_zero, mul_sub, h1, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (hr 3), sub_self]
    have hk1 : ∀ T0 ∈ (npcg_O3 k).powerset, T0 ≠ npcg_O3 k → c1 T0 = 0 := fun T0 hT0 hne ↦ by
      obtain ⟨m, hm⟩ := npcg_good k u T0 hT0 hne
      exact npcg_kill hr k u m c1 (by rw [hz1, map_zero]) hT0 hm
    have hA1'' : ∑ T ∈ (npcg_O3 k).powerset, C (c1 T) * ∏ v ∈ T, X v =
        C (c1 (npcg_O3 k)) * ∏ v ∈ npcg_O3 k, X v := by
      rw [Finset.sum_eq_single (npcg_O3 k)]
      · intro T hT hne
        rw [hk1 T hT hne, C_0, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_powerset_self _) h
    have hc1 : c1 (npcg_O3 k) = 0 := by
      have := hz1
      rw [hA1'', map_mul, aeval_C, hP, algebraMap_eq] at this
      rcases mul_eq_zero.mp this with h | h
      · exact C_eq_zero.mp h
      · exact absurd h (mul_ne_zero (pow_ne_zero _ (npcg_den_ne_zero hr k u)) hM0)
    have hA1 : A1 = C (α / r 3) * npcg_B k r := by
      refine sub_eq_zero.mp ?_
      rw [← hA1', hA1'', hc1, C_0, zero_mul]
    refine ⟨α / r 3, ?_⟩
    rw [hsplit, hA0, hA1, npcg_split]
    have e : (C α : MvPolynomial (Fin 8) K) = C (α / r 3) * C (r 3) := by rw [← C_mul, div_mul_cancel₀ _ (hr 3)]
    rw [e]
    ring
  · have hα : c (npcg_O3 k) = 0 := hkill0 m _ (Finset.mem_powerset_self _) hm
    have hA0z : A0 = 0 := by rw [hA0, hα, C_0, zero_mul]
    have hz : aeval (cubSub r k u) A1 = 0 := by
      have := hmain
      rw [hA0z, map_zero, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hr3 hM0)
    have hA1z : A1 = 0 := by
      rw [hA1def]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [npcg_kill hr k u m (fun T ↦ c (insert (cubSlot k) T)) (by rw [← hA1def, hz, map_zero])
        hT (fun v hv ↦ hm v (Finset.mem_powerset.mp hT hv)), C_0, zero_mul]
    exact ⟨0, by rw [hsplit, hA0z, hA1z, C_0]; ring⟩

/-- **Which contents fail** (all `rᵢ ≠ 0`, `A` multi-affine off the square, any field): the
four cleared upper polynomials are nonzero iff `A` is not a multiple of the mirror cubic.
(Homogeneity is not needed by the proof.) Project-local. -/
theorem cubUpperGen_ne_zero_iff {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A : MvPolynomial (Fin 8) K} {d : ℕ} (hMA : PolyMA A) (_hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars) :
    (∀ u, cubUpperGen r k A u ≠ 0) ↔ ∀ c : K, A ≠ C c * compCub k r := by
  constructor
  · intro h c hc
    apply h (cubResFace k)
    rw [hc, cubUpperGen, map_mul,
      show aeval (cubSub r k (cubResFace k)) (compCub k r) = 0 from
        cubUpperGen_resFace_compCub k r, mul_zero]
  · intro h u hu
    obtain ⟨c, hc⟩ := npcg_eq_of_zero hr hMA hA hu
    exact h c hc

end Resonance

/-! ## The explicit criterion -/

section Explicit

/-- **Content times cubic face form, explicit form** (`K` infinite, all `rᵢ ≠ 0`, `faceCub k r`
generically agreeing, `A` homogeneous and off the square, the product multi-affine): generic
agreement iff `A` is not a multiple of the mirror cubic. Not modulo the declared relation, not
N2/O2, not BHCC. -/
theorem genericAgree_mul_faceCub_iff_compCub [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hR : GenericAgree (evalP (faceCub k r)))
    {A : MvPolynomial (Fin 8) K} {d : ℕ} (hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars) (hMA : PolyMA (A * faceCub k r)) :
    GenericAgree (evalP (A * faceCub k r)) ↔ ∀ c : K, A ≠ C c * compCub k r := by
  rw [genericAgree_mul_faceCub_iff hr hR hh hA hMA]
  constructor
  · rintro ⟨hA0, hU⟩
    exact (cubUpperGen_ne_zero_iff hr ((polyMA_mul_faceCub_iff hr hA0).mp hMA).1 hh hA).mp hU
  · intro h
    have hA0 : A ≠ 0 := by simpa using h 0
    exact ⟨hA0,
      (cubUpperGen_ne_zero_iff hr ((polyMA_mul_faceCub_iff hr hA0).mp hMA).1 hh hA).mpr h⟩

private theorem npcg_polyMA_compCub (k : Fin 3) (r : Fin 4 → K) : PolyMA (compCub k r) := by
  intro v
  rw [npcg_compCub_eq]
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [mem_support_iff, npcg_coeff_sum] at hm
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hdi : Multiaffine.squarefreeExponent (npcg_cubSet k i) = m := by
    by_contra h
    simp [h] at hi
  rw [← hdi]
  exact Multiaffine.squarefreeExponent_le_one _ _

private theorem npcg_comp_disjoint (k : Fin 3) :
    ∀ s ∈ principalSupport (sqIdx k), s ∉ (Finset.univ.image (mirEmb k) : Finset (Fin 8)) := by
  fin_cases k <;> decide

private theorem npcg_compCub_ne_zero {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    compCub k r ≠ 0 := by
  intro h
  have := vars_compCub (k := k) hr
  rw [h, vars_0] at this
  exact absurd this.symm (Finset.image_nonempty.mpr Finset.univ_nonempty).ne_empty

/-- **The mirror cubic kills generic agreement** (`K` infinite, all `rᵢ ≠ 0`):
`compCub k r * faceCub k r` is a multi-affine sextic product of two nonzero factors without
generic agreement. Project-local. -/
theorem not_genericAgree_compCub_mul_faceCub [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) : ¬ GenericAgree (evalP (compCub k r * faceCub k r)) := by
  intro hG
  have hA : ∀ s ∈ (faceCub k r).vars, s ∉ (compCub k r).vars := by
    rw [vars_faceCub hr, vars_compCub hr]
    exact npcg_comp_disjoint k
  have hMA := (polyMA_mul_faceCub_iff hr (npcg_compCub_ne_zero hr)).mpr
    ⟨npcg_polyMA_compCub k r, hA⟩
  have h7 : (7 : Fin 8) ∉ (compCub k r).vars := hA 7 (npcg_seven_mem hr)
  have hA7 : ∀ f y, evalP (compCub k r) (update f 7 y) = evalP (compCub k r) f :=
    evalP_update_seven (npcg_degreeOf_zero h7)
  have key : evalP (compCub k r * faceCub k r) =
      fun f ↦ evalP (compCub k r) f * evalP (faceCub k r) f := evalP_mul _ _
  have hAR : MultiAffine fun f ↦ evalP (compCub k r) f * evalP (faceCub k r) f :=
    key ▸ multiAffine_evalP hMA
  have hR : GenericAgree (evalP (faceCub k r)) := by
    have := hG
    rw [key, genericAgree_mul_iff hA7 (multiAffine_evalP (polyMA_faceCub k r)) hAR] at this
    exact this.1
  rw [genericAgree_mul_faceCub_iff_compCub hr hR (isHomogeneous_compCub k r) hA hMA] at hG
  exact hG 1 (by rw [C_1, one_mul])

private theorem npcg_coeff_linPoly_of_ne {a : Fin 8 → K} {m : Fin 8 →₀ ℕ}
    (hm : ∀ s, m ≠ Finsupp.single s 1) : (linPoly a).coeff m = 0 := by
  have e : (linPoly a).coeff m = ∑ s, if Finsupp.single s 1 = m then a s else 0 := by
    simp [linPoly, coeff_C_mul, coeff_X]
  rw [e]
  exact Finset.sum_eq_zero fun s _ ↦ by rw [ite_eq_right (fun h ↦ hm s h.symm)]

private theorem npcg_degreeOf_linPoly_eq_zero {a : Fin 8 → K} {s : Fin 8} (hs : a s = 0) :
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
    exact absurd (npcg_coeff_linPoly_of_ne h1) hm

private theorem npcg_degreeOf_linPoly_le (a : Fin 8 → K) (s : Fin 8) :
    (linPoly a).degreeOf s ≤ 1 := by
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [mem_support_iff] at hm
  by_cases h1 : ∃ t, m = Finsupp.single t 1
  · obtain ⟨t, rfl⟩ := h1
    rw [Finsupp.single_apply]
    split_ifs <;> omega
  · push Not at h1
    exact absurd (npcg_coeff_linPoly_of_ne h1) hm

private theorem npcg_linPoly_ne_zero {a : Fin 8 → K} (ha0 : a ≠ 0) : linPoly a ≠ 0 := by
  intro h
  apply ha0
  funext s
  rw [← coeff_linPoly a s, h]
  simp

private theorem npcg_isHomogeneous_linPoly (a : Fin 8 → K) : (linPoly a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X (a s) s

/-- **Linear contents never fail** (`K` infinite, all `rᵢ ≠ 0`, `faceCub k r` generically
agreeing, `a ≠ 0` vanishing on the square): `linPoly a * faceCub k r` generically agrees.
Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_linPoly_mul_faceCub [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hR : GenericAgree (evalP (faceCub k r))) {a : Fin 8 → K}
    (ha : a ≠ 0) (has : ∀ s ∈ (faceCub k r).vars, a s = 0) :
    GenericAgree (evalP (linPoly a * faceCub k r)) := by
  have hA : ∀ s ∈ (faceCub k r).vars, s ∉ (linPoly a).vars := fun s hs h ↦
    mem_vars_iff_degreeOf_ne_zero.mp h (npcg_degreeOf_linPoly_eq_zero (has s hs))
  have hL0 := npcg_linPoly_ne_zero ha
  have hMA := (polyMA_mul_faceCub_iff hr hL0).mpr ⟨npcg_degreeOf_linPoly_le a, hA⟩
  rw [genericAgree_mul_faceCub_iff_compCub hr hR (npcg_isHomogeneous_linPoly a) hA hMA]
  intro c hc
  by_cases hc0 : c = 0
  · rw [hc0, C_0, zero_mul] at hc
    exact hL0 hc
  · have h3 : (linPoly a).IsHomogeneous 3 := hc ▸ (isHomogeneous_compCub k r).C_mul c
    exact absurd ((npcg_isHomogeneous_linPoly a).inj_right h3 hL0) (by norm_num)

end Explicit

/-! ## Application: the rung `m = 4` -/

section Quartic

private theorem npcg_genericAgree_faceCub [IsAlgClosed K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2) :
    GenericAgree (evalP (faceCub k r)) :=
  ((irreducible_genericAgree_iff_homCubNF (polyMA_faceCub k r) (isHomogeneous_faceCub k r)).mpr
    ⟨k, r, hr, hrel, rfl⟩).2.1

/-- **The criterion for a normal-form cubic factor** (`K` algebraically closed, all `rᵢ ≠ 0`,
`r₀r₃ = r₁r₂`, `A` homogeneous off the square, the product multi-affine): generic agreement iff
`A` is not a multiple of the mirror cubic. Not modulo the declared relation, not N2/O2, not
BHCC. -/
theorem genericAgree_mul_faceCub_iff_compCub_of_rel [IsAlgClosed K] {k : Fin 3}
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2)
    {A : MvPolynomial (Fin 8) K} {d : ℕ} (hh : A.IsHomogeneous d)
    (hA : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars) (hMA : PolyMA (A * faceCub k r)) :
    GenericAgree (evalP (A * faceCub k r)) ↔ ∀ c : K, A ≠ C c * compCub k r := by
  have : Infinite K := IsAlgClosed.instInfinite
  exact genericAgree_mul_faceCub_iff_compCub hr (npcg_genericAgree_faceCub hr hrel) hh hA hMA

/-- **The three quartic shapes are generically agreeing** (`K` algebraically closed, `P`
multi-affine): `HomQuartRedNF P` implies generic agreement. Not modulo the declared relation,
not N2/O2, not BHCC. -/
theorem genericAgree_of_homQuartRedNF [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (h : HomQuartRedNF P) : GenericAgree (evalP P) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rcases h with ⟨A, b, -, hA7, hA0, hb7, hb, hu, rfl⟩ |
      ⟨A, κ, l, i, hκ, hl, hh, hA, hc, rfl⟩ | ⟨a, R, ha, ⟨k, r, hr, hrel, rfl⟩, has, rfl⟩
  · exact (genericAgree_mul_linPoly_iff hA7 b hP).mpr ⟨hb7, hb, hA0, hu⟩
  · exact (genericAgree_mul_C_mul_homFace_iff_compPair hκ hl i hh hA hP).mpr hc
  · exact genericAgree_linPoly_mul_faceCub hr (npcg_genericAgree_faceCub hr hrel) ha has

/-- **The rung `m = 4`, reducible quartics** (`K` algebraically closed of characteristic `0`,
`P` multi-affine, homogeneous of degree `4`, not irreducible): generic agreement iff
`HomQuartRedNF P`. Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_iff_homQuartRedNF [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 4)
    (hred : ¬ Irreducible P) : GenericAgree (evalP P) ↔ HomQuartRedNF P :=
  ⟨homQuartRedNF_of_genericAgree hP hh hred, genericAgree_of_homQuartRedNF hP⟩

/-- **The rung `m = 4`, assembled** (`K` algebraically closed of characteristic `0`, `P`
multi-affine, homogeneous of degree `4`, not irreducible with full support): generic agreement
iff `HomQuartRedNF P`. The full-support irreducible quartics (`U₀` in degree `4`) are excluded.
Not modulo the declared relation, not N2/O2, not BHCC. -/
theorem genericAgree_iff_homQuartic [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 4)
    (hfull : ¬ (Irreducible P ∧ P.vars = Finset.univ)) :
    GenericAgree (evalP P) ↔ HomQuartRedNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  by_cases hirr : Irreducible P
  · refine ⟨fun hG ↦ ?_, genericAgree_of_homQuartRedNF hP⟩
    exact absurd ⟨hirr, vars_eq_univ_of_irreducible_genericAgree hirr hP hh le_rfl hG⟩ hfull
  · exact genericAgree_iff_homQuartRedNF hP hh hirr

end Quartic

end

end IntegrableSystems.CubeType
