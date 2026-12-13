module

public import IntegrableSystems.Classification.CubeTypeN2CACRecip
public import IntegrableSystems.Classification.CubeTypeN2CACRegular
public import IntegrableSystems.Classification.CubeTypeN2CACX2
public import IntegrableSystems.Classification.BollReversalAssembly

/-!
# Pair-free monomial supports: split slices after the reciprocal pullback

Blueprint chapter `Classification_CubeTypeN2CACPairFree`.

* `irreducible_quadReverse`, `mem_vars_quadReverse` (any field): reversal preserves
  irreducibility and full support.
* `single_mobPull4_consistent_iff_of_det` (infinite `K`): for multi-affine irreducible `q` with
  all four variables and `u z - v w ≠ 0`, consistency of `single (mobPull4 q u v w z)` is
  equivalent to consistency of `single q` (source hypotheses only).
* `eval_rev_recip_of_noPair13`, `eval_rev_recip_of_noPair23` (any field): for `{1,3}`- resp.
  `{2,3}`-free multi-affine `q` (`q_T = 0` whenever `T ⊇ {i,j}`), the reversed reciprocal
  pullback `quadReverse (mobPull4 q 0 1 1 0)` has a `c`- resp. `b`-split slice at `a = 0`.
* `not_single_consistent_of_noPair13`, `not_single_consistent_of_noPair23` (infinite `K`): no
  irreducible full-support consistent `q` is `{1,3}`- resp. `{2,3}`-free with nonzero cofactor
  minor `q_{023} q_3 - q_{03} q_{23}` resp. `q_{013} q_3 - q_{03} q_{13}` (explicit hypothesis).
* `eval_recip_of_noPair01`, `eval_recip_of_noPair02`, `not_single_consistent_of_noPair01`,
  `not_single_consistent_of_noPair02`: the same for `{0,1}`- resp. `{0,2}`-free `q`, via the
  `b`- resp. `c`-split slice of `mobPull4 q 0 1 1 0` at `a = 0` (minors `q_{023} q_0 - q_{03} q_{02}`
  resp. `q_{013} q_0 - q_{03} q_{01}`).
* `eval_recip_of_noPair03`: for `{0,3}`-free `q` the slice of `mobPull4 q 0 1 1 0` at `a = 0` is
  `d`-split (T1 shape at `(0, 0)`); a reduction identity only, T1 is not excluded.
* `quadSwap12`, `single_swap12_consistent_iff` (any field): relabelling the cube directions
  `1 ↔ 3` (slots `1 ↔ 2` of the quad) preserves consistency of the single system.

Scope: the nonzero minors are explicit hypotheses; zero minors (fully split slices), the pair
`{1,2}` and the `{0,3}` exclusion (T1) are not treated. Not a CAC, N2 or O2 classification, and
not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — reversal and common Möbius transport -/

/-- **Reversal preserves irreducibility** (any field): `quadReverse` is renaming along the
permutation `Fin.rev`, an algebra automorphism. Project-local. -/
theorem irreducible_quadReverse {q : MvPolynomial (Fin 4) K} (h : Irreducible q) :
    Irreducible (quadReverse q) :=
  (MulEquiv.irreducible_iff
    (renameEquiv K (Fin.revPerm : Equiv.Perm (Fin 4))).toMulEquiv).2 h

/-- **Reversal preserves full support** (any field). Project-local. -/
theorem mem_vars_quadReverse {q : MvPolynomial (Fin 4) K} (hv : ∀ i, i ∈ q.vars) (i : Fin 4) :
    i ∈ (quadReverse q).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_quadReverse]
  exact mem_vars_iff_degreeOf_ne_zero.1 (hv _)

/-- **Consistency under common Möbius maps, source hypotheses only** (infinite `K`): for
multi-affine irreducible `q` with all four variables and `u z - v w ≠ 0`. Project-local. -/
theorem single_mobPull4_consistent_iff_of_det [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) {u v w z : K}
    (hdet : u * z - v * w ≠ 0) :
    (BollSystem.single (mobPull4 q u v w z)).Consistent ↔ (BollSystem.single q).Consistent :=
  have h := irreducible_mobPull4_of_det hq hirr hv hdet
  single_mobPull4_consistent_iff_of_irreducible hq hirr hv hdet h.1 h.2

/-! ## Evaluation of the reciprocal pullback -/

private theorem pf_sum16 {M : Type*} [AddCommMonoid M] (f : Finset (Fin 4) → M) :
    ∑ S : Finset (Fin 4), f S = f ∅ + f {3} + (f {2} + f {2, 3}) +
      (f {1} + f {1, 3} + (f {1, 2} + f {1, 2, 3})) +
      (f {0} + f {0, 3} + (f {0, 2} + f {0, 2, 3}) +
        (f {0, 1} + f {0, 1, 3} + (f {0, 1, 2} + f {0, 1, 2, 3}))) := by
  have h3 : ∀ g : Finset (Fin 4) → M,
      ∑ t ∈ ({3} : Finset (Fin 4)).powerset, g t = g ∅ + g {3} := by
    intro g
    rw [show ({3} : Finset (Fin 4)) = insert 3 ∅ from rfl,
      Finset.sum_powerset_insert (Finset.notMem_empty _)]
    simp
  rw [← Finset.powerset_univ, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sum_powerset_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    Finset.sum_powerset_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_powerset_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), h3,
    Finset.insert_empty]

/-- The reciprocal pullback evaluates as `∑_S q_S ∏_{i ∉ S} yᵢ` (any `q`). -/
private theorem pf_eval_recip (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (mobPull4 q 0 1 1 0) = ∑ S : Finset (Fin 4),
      q.coeff (Multiaffine.squarefreeExponent S) * ∏ i, (if i ∈ S then 1 else y i) := by
  simp [mobPull4, quadPull, map_sum, map_prod, Finset.prod_ite, Finset.filter_not,
    ← Finset.compl_eq_univ_sdiff]

/-- The sixteen-term expansion of the reciprocal pullback at `(y₀, y₁, y₂, y₃)`. -/
private theorem pf_eval_recip4 (q : MvPolynomial (Fin 4) K) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (mobPull4 q 0 1 1 0) =
      q.coeff (Multiaffine.squarefreeExponent ∅) * (y₀ * y₁ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {3}) * (y₀ * y₁ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {2}) * (y₀ * y₁ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {2, 3}) * (y₀ * y₁) +
      q.coeff (Multiaffine.squarefreeExponent {1}) * (y₀ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {1, 3}) * (y₀ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {1, 2}) * (y₀ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {1, 2, 3}) * y₀ +
      q.coeff (Multiaffine.squarefreeExponent {0}) * (y₁ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 3}) * (y₁ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {0, 2}) * (y₁ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}) * y₁ +
      q.coeff (Multiaffine.squarefreeExponent {0, 1}) * (y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}) * y₂ +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 2}) * y₃ +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 2, 3}) := by
  rw [pf_eval_recip, pf_sum16]
  simp [Fin.prod_univ_four]
  ring

private theorem pf_rev_vec (b c d : K) : (![0, b, c, d] : Fin 4 → K) ∘ Fin.rev = ![d, c, b, 0] := by
  funext i
  fin_cases i <;> rfl

/-- The reciprocal pullback of an irreducible full-support consistent quad is again one. -/
private theorem pf_recip_data [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) :
    Irreducible (mobPull4 q 0 1 1 0) ∧ (∀ i, i ∈ (mobPull4 q 0 1 1 0).vars) ∧
      (BollSystem.single (mobPull4 q 0 1 1 0)).Consistent :=
  ⟨irreducible_mobPull4_recip hq hirr hv, mem_vars_mobPull4_recip hq hirr hv,
    (single_mobPull4_consistent_iff_of_det hq hirr hv (by simp)).2 hc⟩

/-! ## The `{1,3}`- and `{2,3}`-free slices and exclusions -/

/-- **`{1,3}`-free slice** of the reversed reciprocal pullback at `a = 0` (a `c`-split slice).
Project-local (chapter `Classification_CubeTypeN2CACPairFree`). -/
theorem eval_rev_recip_of_noPair13 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h13 : ∀ T : Finset (Fin 4), 1 ∈ T → 3 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (b c d : K) :
    eval ![0, b, c, d] (quadReverse (mobPull4 q 0 1 1 0)) = (0 + 1 * c) *
      (q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}) +
        q.coeff (Multiaffine.squarefreeExponent {0, 3}) * b +
        (q.coeff (Multiaffine.squarefreeExponent {2, 3}) +
          q.coeff (Multiaffine.squarefreeExponent {3}) * b) * d) := by
  have _ := hq
  rw [eval_quadReverse, pf_rev_vec, pf_eval_recip4, h13 {1, 3} (by simp) (by simp),
    h13 {0, 1, 3} (by simp) (by simp), h13 {1, 2, 3} (by simp) (by simp),
    h13 {0, 1, 2, 3} (by simp) (by simp)]
  ring

/-- **`{2,3}`-free slice** of the reversed reciprocal pullback at `a = 0` (a `b`-split slice).
Project-local. -/
theorem eval_rev_recip_of_noPair23 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h23 : ∀ T : Finset (Fin 4), 2 ∈ T → 3 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (b c d : K) :
    eval ![0, b, c, d] (quadReverse (mobPull4 q 0 1 1 0)) = (0 + 1 * b) *
      (q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}) +
        q.coeff (Multiaffine.squarefreeExponent {0, 3}) * c +
        (q.coeff (Multiaffine.squarefreeExponent {1, 3}) +
          q.coeff (Multiaffine.squarefreeExponent {3}) * c) * d) := by
  have _ := hq
  rw [eval_quadReverse, pf_rev_vec, pf_eval_recip4, h23 {2, 3} (by simp) (by simp),
    h23 {0, 2, 3} (by simp) (by simp), h23 {1, 2, 3} (by simp) (by simp),
    h23 {0, 1, 2, 3} (by simp) (by simp)]
  ring

private theorem pf_rev_recip_data [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) :
    (∀ i, (quadReverse (mobPull4 q 0 1 1 0)).degreeOf i ≤ 1) ∧
      Irreducible (quadReverse (mobPull4 q 0 1 1 0)) ∧
      (∀ i, i ∈ (quadReverse (mobPull4 q 0 1 1 0)).vars) ∧
      (BollSystem.single (quadReverse (mobPull4 q 0 1 1 0))).Consistent := by
  obtain ⟨hirr', hv', hc'⟩ := pf_recip_data hq hirr hv hc
  exact ⟨fun i ↦ by rw [degreeOf_quadReverse]; exact mobPull4_degreeOf_le q 0 1 1 0 _,
    irreducible_quadReverse hirr', mem_vars_quadReverse hv',
    single_quadReverse_consistent_of_irreducible (mobPull4_degreeOf_le q 0 1 1 0) hirr' hv' hc'⟩

/-- **No `{1,3}`-free consistent quad with a nondegenerate last-slot slope** (infinite `K`): an
irreducible multi-affine `q` with all four variables, consistent single system and no monomial
containing `X₁X₃` has `q_{023} q_3 - q_{03} q_{23} = 0` (the family `R₁` with `det M ≠ 0`).
Project-local (CAC split-slice exclusion; the zero-minor case is not treated). -/
theorem not_single_consistent_of_noPair13 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent)
    (h13 : ∀ T : Finset (Fin 4), 1 ∈ T → 3 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (hδ : q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {3}) -
      q.coeff (Multiaffine.squarefreeExponent {0, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {2, 3}) ≠ 0) : False := by
  obtain ⟨hp, hirr', hv', hc'⟩ := pf_rev_recip_data hq hirr hv hc
  exact not_single_consistent_of_cSplit hp hirr' hv' hc' (Or.inr one_ne_zero) hδ
    (eval_rev_recip_of_noPair13 hq h13)

/-- **No `{2,3}`-free consistent quad with a nondegenerate last-slot slope** (infinite `K`):
`q_{013} q_3 - q_{03} q_{13} = 0`. Project-local. -/
theorem not_single_consistent_of_noPair23 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent)
    (h23 : ∀ T : Finset (Fin 4), 2 ∈ T → 3 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (hδ : q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {3}) -
      q.coeff (Multiaffine.squarefreeExponent {0, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {1, 3}) ≠ 0) : False := by
  obtain ⟨hp, hirr', hv', hc'⟩ := pf_rev_recip_data hq hirr hv hc
  exact not_single_consistent_of_bSplit hp hirr' hv' hc' (Or.inr one_ne_zero) hδ
    (eval_rev_recip_of_noPair23 hq h23)

/-! ## The `{0,1}`- and `{0,2}`-free slices and exclusions -/

/-- **`{0,1}`-free slice** of the reciprocal pullback at `a = 0` (a `b`-split slice).
Project-local. -/
theorem eval_recip_of_noPair01 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h01 : ∀ T : Finset (Fin 4), 0 ∈ T → 1 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (b c d : K) :
    eval ![0, b, c, d] (mobPull4 q 0 1 1 0) = (0 + 1 * b) *
      (q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}) +
        q.coeff (Multiaffine.squarefreeExponent {0, 3}) * c +
        (q.coeff (Multiaffine.squarefreeExponent {0, 2}) +
          q.coeff (Multiaffine.squarefreeExponent {0}) * c) * d) := by
  have _ := hq
  rw [pf_eval_recip4, h01 {0, 1} (by simp) (by simp), h01 {0, 1, 3} (by simp) (by simp),
    h01 {0, 1, 2} (by simp) (by simp), h01 {0, 1, 2, 3} (by simp) (by simp)]
  ring

/-- **`{0,2}`-free slice** of the reciprocal pullback at `a = 0` (a `c`-split slice).
Project-local. -/
theorem eval_recip_of_noPair02 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h02 : ∀ T : Finset (Fin 4), 0 ∈ T → 2 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (b c d : K) :
    eval ![0, b, c, d] (mobPull4 q 0 1 1 0) = (0 + 1 * c) *
      (q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}) +
        q.coeff (Multiaffine.squarefreeExponent {0, 3}) * b +
        (q.coeff (Multiaffine.squarefreeExponent {0, 1}) +
          q.coeff (Multiaffine.squarefreeExponent {0}) * b) * d) := by
  have _ := hq
  rw [pf_eval_recip4, h02 {0, 2} (by simp) (by simp), h02 {0, 2, 3} (by simp) (by simp),
    h02 {0, 1, 2} (by simp) (by simp), h02 {0, 1, 2, 3} (by simp) (by simp)]
  ring

/-- **No `{0,1}`-free consistent quad with a nondegenerate minor** (infinite `K`): an irreducible
multi-affine `q` with all four variables, consistent single system and no monomial containing
`X₀X₁` has `q_{023} q_0 - q_{03} q_{02} = 0`. Project-local (CAC split-slice exclusion; the
zero-minor case is not treated). -/
theorem not_single_consistent_of_noPair01 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent)
    (h01 : ∀ T : Finset (Fin 4), 0 ∈ T → 1 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (hδ : q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {0}) -
      q.coeff (Multiaffine.squarefreeExponent {0, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {0, 2}) ≠ 0) : False := by
  obtain ⟨hirr', hv', hc'⟩ := pf_recip_data hq hirr hv hc
  exact not_single_consistent_of_bSplit (mobPull4_degreeOf_le q 0 1 1 0) hirr' hv' hc'
    (Or.inr one_ne_zero) hδ (eval_recip_of_noPair01 hq h01)

/-- **No `{0,2}`-free consistent quad with a nondegenerate minor** (infinite `K`):
`q_{013} q_0 - q_{03} q_{01} = 0`. Project-local. -/
theorem not_single_consistent_of_noPair02 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent)
    (h02 : ∀ T : Finset (Fin 4), 0 ∈ T → 2 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (hδ : q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {0}) -
      q.coeff (Multiaffine.squarefreeExponent {0, 3}) *
        q.coeff (Multiaffine.squarefreeExponent {0, 1}) ≠ 0) : False := by
  obtain ⟨hirr', hv', hc'⟩ := pf_recip_data hq hirr hv hc
  exact not_single_consistent_of_cSplit (mobPull4_degreeOf_le q 0 1 1 0) hirr' hv' hc'
    (Or.inr one_ne_zero) hδ (eval_recip_of_noPair02 hq h02)

/-! ## The `{0,3}`-free slice (reduction identity only) -/

/-- **`{0,3}`-free slice** of the reciprocal pullback at `a = 0` (a `d`-split slice, the T1
shape at `(a₀, d₀) = (0, 0)`; reduction identity only, T1 is not excluded here). Project-local. -/
theorem eval_recip_of_noPair03 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h03 : ∀ T : Finset (Fin 4), 0 ∈ T → 3 ∈ T → q.coeff (Multiaffine.squarefreeExponent T) = 0)
    (b c d : K) :
    eval ![0, b, c, d] (mobPull4 q 0 1 1 0) =
      (q.coeff (Multiaffine.squarefreeExponent {0, 1, 2}) +
        q.coeff (Multiaffine.squarefreeExponent {0, 2}) * b +
        q.coeff (Multiaffine.squarefreeExponent {0, 1}) * c +
        q.coeff (Multiaffine.squarefreeExponent {0}) * b * c) * (d - 0) := by
  have _ := hq
  rw [pf_eval_recip4, h03 {0, 3} (by simp) (by simp), h03 {0, 2, 3} (by simp) (by simp),
    h03 {0, 1, 3} (by simp) (by simp), h03 {0, 1, 2, 3} (by simp) (by simp)]
  ring

/-! ## The direction relabelling `1 ↔ 3` -/

/-- The slot swap `q(a, b, c, d) ↦ q(a, c, b, d)`: relabelling the cube directions `1 ↔ 3`.
Project-local (chapter `Classification_CubeTypeN2CACPairFree`). -/
def quadSwap12 (q : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  rename (Equiv.swap (1 : Fin 4) 2) q

private theorem pf_eval_swap (q : MvPolynomial (Fin 4) K) (a b c t : K) :
    eval ![a, b, c, t] (quadSwap12 q) = eval ![a, c, b, t] q := by
  have h : (![a, b, c, t] : Fin 4 → K) ∘ Equiv.swap (1 : Fin 4) 2 = ![a, c, b, t] := by
    funext i
    fin_cases i <;> rfl
  rw [quadSwap12, eval_rename, h]

private theorem pf_slope_swap (q : MvPolynomial (Fin 4) K) (a b c : K) :
    q4Slope (quadSwap12 q) a b c = q4Slope q a c b := by
  rw [q4Slope, q4Slope, pf_eval_swap, pf_eval_swap]

private theorem pf_solve_swap (q : MvPolynomial (Fin 4) K) (a b c : K) :
    q4Solve (quadSwap12 q) a b c = q4Solve q a c b := by
  rw [q4Solve, q4Solve, pf_slope_swap, pf_eval_swap]

private theorem pf_swap_swap (q : MvPolynomial (Fin 4) K) : quadSwap12 (quadSwap12 q) = q := by
  rw [quadSwap12, quadSwap12, rename_rename]
  have h : (Equiv.swap (1 : Fin 4) 2 ∘ Equiv.swap (1 : Fin 4) 2 : Fin 4 → Fin 4) = id :=
    funext fun i ↦ Equiv.swap_apply_self _ _ _
  rw [h, rename_id_apply]

/-- The relabelled datum `(x; x₁, x₂, x₃) ↦ (x; x₃, x₂, x₁)`. -/
private def pfSwapDatum (d : Fin 4 → K) : Fin 4 → K := ![d 0, d 3, d 2, d 1]

omit [Field K] in
private theorem pfSwapDatum_invol (d : Fin 4 → K) : pfSwapDatum (pfSwapDatum d) = d := by
  funext i
  fin_cases i <;> rfl

private theorem pf_swap_regular (q : MvPolynomial (Fin 4) K) (d : Fin 4 → K) :
    (BollSystem.single (quadSwap12 q)).Regular (pfSwapDatum d) ↔
      (BollSystem.single q).Regular d := by
  simp only [BollSystem.Regular, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃,
    BollSystem.single, pfSwapDatum, pf_slope_swap, pf_solve_swap, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  tauto

private theorem pf_swap_tops (q : MvPolynomial (Fin 4) K) (d : Fin 4 → K) :
    (BollSystem.single (quadSwap12 q)).topA (pfSwapDatum d) = (BollSystem.single q).topB d ∧
    (BollSystem.single (quadSwap12 q)).topB (pfSwapDatum d) = (BollSystem.single q).topA d ∧
    (BollSystem.single (quadSwap12 q)).topC (pfSwapDatum d) = (BollSystem.single q).topC d := by
  simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.x₁₂,
    BollSystem.x₁₃, BollSystem.x₂₃, BollSystem.single, pfSwapDatum, pf_solve_swap,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  exact ⟨rfl, rfl, rfl⟩

private theorem pf_swap_consistent {q : MvPolynomial (Fin 4) K}
    (hc : (BollSystem.single q).Consistent) :
    (BollSystem.single (quadSwap12 q)).Consistent := by
  obtain ⟨⟨d, hd⟩, hag⟩ := hc
  refine ⟨⟨pfSwapDatum d, (pf_swap_regular q d).2 hd⟩, fun d' hd' ↦ ?_⟩
  rw [← pfSwapDatum_invol d'] at hd' ⊢
  obtain ⟨h1, h2⟩ := hag _ ((pf_swap_regular q _).1 hd')
  obtain ⟨eA, eB, eC⟩ := pf_swap_tops q (pfSwapDatum d')
  rw [eA, eB, eC]
  exact ⟨h1.symm, h1.trans h2⟩

/-- **Relabelling the cube directions `1 ↔ 3`** (any field): `single (quadSwap12 q)` is
consistent iff `single q` is. Project-local. -/
theorem single_swap12_consistent_iff (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single (quadSwap12 q)).Consistent ↔ (BollSystem.single q).Consistent :=
  ⟨fun h ↦ pf_swap_swap q ▸ pf_swap_consistent h, pf_swap_consistent⟩

end

end IntegrableSystems.CubeType
