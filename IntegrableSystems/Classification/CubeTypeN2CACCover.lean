module

public import IntegrableSystems.Classification.CubeTypeN2CACPairFree
public import IntegrableSystems.Classification.CubeTypeN2CACSlice
public import IntegrableSystems.Classification.CubeTypeN2CACMonomial
public import IntegrableSystems.Classification.CubeTypeN2CACFixed
public import IntegrableSystems.Classification.CubeTypeN2CACTranslate
public import IntegrableSystems.Classification.BollTetraAssembly
public import IntegrableSystems.Classification.CubeTypeN2CACT1Placement
public import IntegrableSystems.Classification.CubeTypeN2CACConstSlice

/-!
# The CAC normal-form list and the leaf predicate

Blueprint chapter `Classification_CubeTypeN2CACCover`.

* `CACNormalForm`: a nonzero multiple of the affine rule `affQuad α β (-(αβ)) δ` or of one of
  the four binomials `monoQuadA/B/C/D t`, `t ≠ 0`.
* `CACLeaf q`: some common Möbius pullback `mobPull4 q u v w z`, `uz - vw ≠ 0`, is a normal form.
* `cacNormalForm_quadReverse`, `cacNormalForm_quadSwap12`: the list is closed under reversal
  (full support needed for the affine form) and the slot swap.
* `bilin_split_of_det_zero`: a bilinear form with zero determinant splits.
* `single_consistent_of_cacLeaf` (infinite `K`): leaves are consistent (sufficiency).
* `quadReverse_mobPull4` (any `q`), `cacLeaf_of_mobPull4`, `cacLeaf_of_quadReverse`: the leaf
  predicate descends along common pullbacks and reversal.
* `swapDet_recip_eq_zero`, `biquad03_recip_eq_zero` (infinite `K`): a vanishing determinant of
  the slice at infinity gives one of the reciprocal `mobPull4 q 0 1 1 0` at `0`.
* `exists_split_slice_of_not_nondegIn` (algebraically closed `K`): the entry reduction to a
  finite base value `a₀` with an identically vanishing swap or diagonal determinant.
* `not_single_consistent_of_dSplit`, `not_single_consistent_of_dSplit_inf` (characteristic `0`):
  the T1 node is empty, for a finite `d`-root and for a constant nonzero `d`-factor.
* `opposite_slice_split_of_zero_plane`, `opposite_slope_split_of_const_slice` (characteristic
  `0`): a zero plane `q(0, b, c, d₀) ≡ 0` splits the opposite slice, a `d`-free base slice splits
  the opposite slope, as `a (u₀ + u₁ b)(v₀ + v₁ c)` with nonzero factors.
* `fullSplit_mobPull4_fix0` (any field): `mobPull4 q u 0 w z` keeps a fully split slice at `0`.

Scope: definitions, closure, sufficiency, transfer, the entry reduction, the T1 node (finite and
constant `d`-factor), the two opposite-slice splits and the normalisation. The fully split node
(`cacLeaf_of_fullSplit`) and necessity (`cacLeaf_of_not_nondegIn`) are NOT proved here. Not a
CAC, N2 or O2 classification, and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The list -/

/-- **CAC normal forms**: a nonzero multiple of the affine rule `d = -αβ a + α b + β c + δ` or of
a binomial `monoQuadA/B/C/D t`, `t ≠ 0`. Project-local (chapter
`Classification_CubeTypeN2CACCover`). -/
def CACNormalForm (p : MvPolynomial (Fin 4) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ((∃ α β δ : K, p = C κ * affQuad α β (-(α * β)) δ) ∨
    (∃ t : K, t ≠ 0 ∧ p = C κ * monoQuadA t) ∨ (∃ t : K, t ≠ 0 ∧ p = C κ * monoQuadB t) ∨
    (∃ t : K, t ≠ 0 ∧ p = C κ * monoQuadC t) ∨ (∃ t : K, t ≠ 0 ∧ p = C κ * monoQuadD t))

/-- **CAC leaf**: a common Möbius image of a normal form. Project-local. -/
def CACLeaf (q : MvPolynomial (Fin 4) K) : Prop :=
  ∃ u v w z : K, u * z - v * w ≠ 0 ∧ CACNormalForm (mobPull4 q u v w z)

/-! ## Project-local Mathlib supplement — closure of the list -/

private theorem cv_not_mem_vars_affQuad {κ α β δ : K} :
    (0 : Fin 4) ∉ (C κ * affQuad α β 0 δ).vars := by
  intro h
  have h2 := Finset.mem_of_subset (vars_mul _ _) h
  simp only [affQuad, map_zero, zero_mul, sub_zero, vars_C, Finset.empty_union] at h2
  have h4 : ∀ (a : K) (i : Fin 4), (C a * X i : MvPolynomial (Fin 4) K).vars ⊆ {i} := fun a i ↦
    (vars_mul _ _).trans (by simp [vars_X])
  replace h2 := vars_sub_subset _ h2
  rw [Finset.mem_union] at h2
  rcases h2 with h2 | h2
  swap; · simp at h2
  replace h2 := vars_sub_subset _ h2
  rw [Finset.mem_union] at h2
  rcases h2 with h2 | h2
  swap; · simpa using h4 _ _ h2
  replace h2 := vars_sub_subset _ h2
  rw [Finset.mem_union] at h2
  rcases h2 with h2 | h2
  · simp [vars_X] at h2
  · simpa using h4 _ _ h2

private theorem cv_rev_monoQuadA (t : K) : quadReverse (monoQuadA t) = monoQuadA t := by
  simp only [quadReverse, monoQuadA, map_sub, map_mul, rename_X, rename_C]
  simp [Fin.rev]; ring

private theorem cv_rev_monoQuadB (t : K) : quadReverse (monoQuadB t) = monoQuadB t := by
  simp only [quadReverse, monoQuadB, map_add, map_one, map_mul, rename_X, rename_C]
  simp [Fin.rev]; ring

private theorem cv_rev_monoQuadC {t : K} (ht : t ≠ 0) :
    quadReverse (monoQuadC t) = C (-t) * monoQuadC t⁻¹ := by
  simp only [quadReverse, monoQuadC, map_sub, map_mul, rename_X, rename_C]
  have h : C t * C t⁻¹ = (1 : MvPolynomial (Fin 4) K) := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  simp [Fin.rev]
  linear_combination (-(X 0 * X 1 : MvPolynomial (Fin 4) K)) * h

private theorem cv_rev_monoQuadD {t : K} (ht : t ≠ 0) :
    quadReverse (monoQuadD t) = C (-t) * monoQuadD t⁻¹ := by
  simp only [quadReverse, monoQuadD, map_sub, map_mul, rename_X, rename_C]
  have h : C t * C t⁻¹ = (1 : MvPolynomial (Fin 4) K) := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  simp [Fin.rev]
  linear_combination (-(X 0 * X 2 : MvPolynomial (Fin 4) K)) * h

private theorem cv_rev_affQuad {α β γ δ : K} (hg : γ ≠ 0) : quadReverse (affQuad α β γ δ) =
    C (-γ) * affQuad (-β * γ⁻¹) (-α * γ⁻¹) γ⁻¹ (-δ * γ⁻¹) := by
  simp only [quadReverse, affQuad, map_sub, map_mul, rename_X, rename_C]
  have h : C γ * C γ⁻¹ = (1 : MvPolynomial (Fin 4) K) := by
    rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  simp [Fin.rev]
  linear_combination (-(X 0 - C β * X 1 - C α * X 2 - C δ : MvPolynomial (Fin 4) K)) * h

private theorem cv_rev_C_mul (κ : K) (f : MvPolynomial (Fin 4) K) :
    quadReverse (C κ * f) = C κ * quadReverse f := by
  rw [quadReverse, map_mul, rename_C, quadReverse]

/-- **Closure of the list under reversal** (any field): a normal form in which every variable
occurs reverses to a normal form. Project-local. -/
theorem cacNormalForm_quadReverse {p : MvPolynomial (Fin 4) K} (h : CACNormalForm p)
    (hv : ∀ i, i ∈ p.vars) : CACNormalForm (quadReverse p) := by
  obtain ⟨κ, hκ, ⟨α, β, δ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩ := h
  · have hg : -(α * β) ≠ 0 := by
      intro h0
      have := hv 0
      rw [h0] at this
      exact cv_not_mem_vars_affQuad this
    refine ⟨κ * -(-(α * β)), mul_ne_zero hκ (neg_ne_zero.2 hg),
      Or.inl ⟨-β * (-(α * β))⁻¹, -α * (-(α * β))⁻¹, -δ * (-(α * β))⁻¹, ?_⟩⟩
    have e : -(-β * (-(α * β))⁻¹ * (-α * (-(α * β))⁻¹)) = (-(α * β))⁻¹ := by
      have hab : α * β ≠ 0 := fun h0 ↦ hg (by rw [h0, neg_zero])
      field_simp
    rw [e, cv_rev_C_mul, cv_rev_affQuad hg, ← mul_assoc, ← map_mul]
  · exact ⟨κ, hκ, Or.inr (Or.inl ⟨t, ht, by rw [cv_rev_C_mul, cv_rev_monoQuadA]⟩)⟩
  · exact ⟨κ, hκ, Or.inr (Or.inr (Or.inl ⟨t, ht, by rw [cv_rev_C_mul, cv_rev_monoQuadB]⟩))⟩
  · refine ⟨κ * -t, mul_ne_zero hκ (neg_ne_zero.2 ht),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨t⁻¹, inv_ne_zero ht, ?_⟩)))⟩
    rw [cv_rev_C_mul, cv_rev_monoQuadC ht, ← mul_assoc, ← map_mul]
  · refine ⟨κ * -t, mul_ne_zero hκ (neg_ne_zero.2 ht),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨t⁻¹, inv_ne_zero ht, ?_⟩)))⟩
    rw [cv_rev_C_mul, cv_rev_monoQuadD ht, ← mul_assoc, ← map_mul]

private theorem cv_swap_C_mul (κ : K) (f : MvPolynomial (Fin 4) K) :
    quadSwap12 (C κ * f) = C κ * quadSwap12 f := by
  rw [quadSwap12, map_mul, rename_C, quadSwap12]

private theorem cv_swap_affQuad (α β γ δ : K) :
    quadSwap12 (affQuad α β γ δ) = affQuad β α γ δ := by
  simp only [quadSwap12, affQuad, map_sub, map_mul, rename_X, rename_C]
  simp [Equiv.swap_apply_of_ne_of_ne]; ring

private theorem cv_swap_monoQuadA (t : K) : quadSwap12 (monoQuadA t) = monoQuadA t := by
  simp only [quadSwap12, monoQuadA, map_sub, map_mul, rename_X, rename_C]
  simp [Equiv.swap_apply_of_ne_of_ne]; ring

private theorem cv_swap_monoQuadB (t : K) : quadSwap12 (monoQuadB t) = monoQuadB t := by
  simp only [quadSwap12, monoQuadB, map_add, map_one, map_mul, rename_X, rename_C]
  simp [Equiv.swap_apply_of_ne_of_ne]; ring

private theorem cv_swap_monoQuadC (t : K) : quadSwap12 (monoQuadC t) = monoQuadD t := by
  simp only [quadSwap12, monoQuadC, monoQuadD, map_sub, map_mul, rename_X, rename_C]
  simp [Equiv.swap_apply_of_ne_of_ne]

private theorem cv_swap_monoQuadD (t : K) : quadSwap12 (monoQuadD t) = monoQuadC t := by
  simp only [quadSwap12, monoQuadC, monoQuadD, map_sub, map_mul, rename_X, rename_C]
  simp [Equiv.swap_apply_of_ne_of_ne]

/-- **Closure of the list under the slot swap `1 ↔ 2`** (any field; no support hypothesis is
needed). Project-local. -/
theorem cacNormalForm_quadSwap12 {p : MvPolynomial (Fin 4) K} (h : CACNormalForm p) :
    CACNormalForm (quadSwap12 p) := by
  obtain ⟨κ, hκ, ⟨α, β, δ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩ := h
  · exact ⟨κ, hκ, Or.inl ⟨β, α, δ, by rw [cv_swap_C_mul, cv_swap_affQuad, mul_comm α β]⟩⟩
  · exact ⟨κ, hκ, Or.inr (Or.inl ⟨t, ht, by rw [cv_swap_C_mul, cv_swap_monoQuadA]⟩)⟩
  · exact ⟨κ, hκ, Or.inr (Or.inr (Or.inl ⟨t, ht, by rw [cv_swap_C_mul, cv_swap_monoQuadB]⟩))⟩
  · exact ⟨κ, hκ, Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, by
      rw [cv_swap_C_mul, cv_swap_monoQuadC]⟩)))⟩
  · exact ⟨κ, hκ, Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, by
      rw [cv_swap_C_mul, cv_swap_monoQuadD]⟩)))⟩

/-! ## Project-local Mathlib supplement — degenerate bilinear forms -/

/-- **A degenerate bilinear cofactor splits** (any field): `αδ - βγ = 0` gives
`α + βx + (γ + δx)y = (u₀ + u₁x)(v₀ + v₁y)`. Project-local. -/
theorem bilin_split_of_det_zero {α β γ δ : K} (h : α * δ - β * γ = 0) :
    ∃ u₀ u₁ v₀ v₁ : K, ∀ x y : K,
      α + β * x + (γ + δ * x) * y = (u₀ + u₁ * x) * (v₀ + v₁ * y) := by
  by_cases hα : α = 0
  · subst hα
    by_cases hβ : β = 0
    · subst hβ
      exact ⟨γ, δ, 0, 1, fun x y ↦ by ring⟩
    · have hγ : γ = 0 := by
        have : β * γ = 0 := by linear_combination -h
        exact (mul_eq_zero.1 this).resolve_left hβ
      subst hγ
      refine ⟨0, β, 1, δ / β, fun x y ↦ ?_⟩
      field_simp
      ring
  · refine ⟨α, β, 1, γ / α, fun x y ↦ ?_⟩
    have hδ : δ = β * γ / α := by
      field_simp
      linear_combination h
    rw [hδ]
    field_simp

/-! ## Sufficiency -/

/-- **Sufficiency of the leaf predicate** (infinite `K`): a multi-affine irreducible `q` with all
four variables that is a common Möbius image of a normal form has a consistent single system.
Project-local. -/
theorem single_consistent_of_cacLeaf [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (h : CACLeaf q) : (BollSystem.single q).Consistent := by
  obtain ⟨u, v, w, z, hdet, κ, hκ, hn⟩ := h
  rw [← single_mobPull4_consistent_iff_of_det hq hirr hv hdet]
  rcases hn with ⟨α, β, δ, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩ <;>
    rw [e, single_C_mul_consistent_iff hκ]
  · exact (affQuad_consistent_iff _ _ _ _).2 rfl
  · exact monoQuadA_consistent t
  · exact monoQuadB_consistent ht
  · exact monoQuadC_consistent ht
  · exact monoQuadD_consistent ht

/-! ## Project-local Mathlib supplement — reversal commutes with common pullbacks -/

private theorem cv_sfe_map_rev (T : Finset (Fin 4)) :
    Multiaffine.squarefreeExponent (T.map Fin.revPerm.toEmbedding) =
      Finsupp.mapDomain Fin.rev (Multiaffine.squarefreeExponent T) := by
  ext j
  obtain ⟨k, rfl⟩ : ∃ k, j = Fin.rev k := ⟨j.rev, (Fin.rev_rev j).symm⟩
  rw [Finsupp.mapDomain_apply_of_injective Fin.rev_injective,
    Multiaffine.squarefreeExponent_apply, Multiaffine.squarefreeExponent_apply]
  simp

/-- **Reversal commutes with common Möbius pullbacks** (any field, any `q`). Project-local. -/
theorem quadReverse_mobPull4 (q : MvPolynomial (Fin 4) K) (u v w z : K) :
    quadReverse (mobPull4 q u v w z) = mobPull4 (quadReverse q) u v w z := by
  classical
  simp only [quadReverse, mobPull4, quadPull, map_sum, map_mul, map_prod, map_add, rename_C,
    rename_X]
  refine Fintype.sum_equiv (Equiv.finsetCongr Fin.revPerm) _ _ fun T ↦ ?_
  simp only [Equiv.finsetCongr_apply]
  rw [cv_sfe_map_rev, coeff_rename_mapDomain _ Fin.rev_injective, Finset.prod_map]
  congr 1
  have e : (T.map Fin.revPerm.toEmbedding)ᶜ = Tᶜ.map Fin.revPerm.toEmbedding := by
    ext j
    obtain ⟨k, rfl⟩ : ∃ k, j = Fin.rev k := ⟨j.rev, (Fin.rev_rev j).symm⟩
    simp
  rw [e, Finset.prod_map]
  rfl

/-! ## Transport of the leaf predicate -/

/-- **The leaf predicate descends along common pullbacks** (multi-affine `q`, any field).
Project-local. -/
theorem cacLeaf_of_mobPull4 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z : K} (hdet : u * z - v * w ≠ 0) (h : CACLeaf (mobPull4 q u v w z)) : CACLeaf q := by
  obtain ⟨u', v', w', z', hdet', hn⟩ := h
  rw [mobPull4_mobPull4 hq] at hn
  refine ⟨_, _, _, _, ?_, hn⟩
  have e : (u * u' + v * w') * (w * v' + z * z') - (u * v' + v * z') * (w * u' + z * w') =
      (u * z - v * w) * (u' * z' - v' * w') := by ring
  rw [e]
  exact mul_ne_zero hdet hdet'

/-- **The leaf predicate descends along reversal** (multi-affine irreducible `q` with all four
variables, any field). Project-local. -/
theorem cacLeaf_of_quadReverse {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) (h : CACLeaf (quadReverse q)) : CACLeaf q := by
  obtain ⟨u, v, w, z, hdet, hn⟩ := h
  rw [← quadReverse_mobPull4] at hn
  have hp := (irreducible_mobPull4_of_det hq hirr hv hdet).2
  have := cacNormalForm_quadReverse hn (mem_vars_quadReverse hp)
  rw [quadReverse_quadReverse] at this
  exact ⟨u, v, w, z, hdet, this⟩

/-! ## Project-local Mathlib supplement — coefficient expansions (copied from `PairFree`) -/

private theorem cv_sum16 {M : Type*} [AddCommMonoid M] (f : Finset (Fin 4) → M) :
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

/-- The sixteen-term expansion of a multi-affine `q` at `(y₀, y₁, y₂, y₃)`. -/
private theorem cv_eval4 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] q =
      q.coeff (Multiaffine.squarefreeExponent ∅) +
      q.coeff (Multiaffine.squarefreeExponent {3}) * y₃ +
      q.coeff (Multiaffine.squarefreeExponent {2}) * y₂ +
      q.coeff (Multiaffine.squarefreeExponent {2, 3}) * (y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {1}) * y₁ +
      q.coeff (Multiaffine.squarefreeExponent {1, 3}) * (y₁ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {1, 2}) * (y₁ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {1, 2, 3}) * (y₁ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0}) * y₀ +
      q.coeff (Multiaffine.squarefreeExponent {0, 3}) * (y₀ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 2}) * (y₀ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {0, 2, 3}) * (y₀ * y₂ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1}) * (y₀ * y₁) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 3}) * (y₀ * y₁ * y₃) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 2}) * (y₀ * y₁ * y₂) +
      q.coeff (Multiaffine.squarefreeExponent {0, 1, 2, 3}) * (y₀ * y₁ * y₂ * y₃) := by
  conv_lhs => rw [← Multiaffine.polynomial_recover q hq]
  simp only [Multiaffine.polynomial, Multiaffine.recover, map_sum, map_mul, map_prod, eval_C,
    eval_X]
  rw [cv_sum16]
  simp
  ring

/-- The reciprocal pullback evaluates as `∑_S q_S ∏_{i ∉ S} yᵢ` (any `q`). -/
private theorem cv_eval_recip (q : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (mobPull4 q 0 1 1 0) = ∑ S : Finset (Fin 4),
      q.coeff (Multiaffine.squarefreeExponent S) * ∏ i, (if i ∈ S then 1 else y i) := by
  simp [mobPull4, quadPull, map_sum, map_prod, Finset.prod_ite, Finset.filter_not,
    ← Finset.compl_eq_univ_sdiff]

/-- The sixteen-term expansion of the reciprocal pullback at `(y₀, y₁, y₂, y₃)`. -/
private theorem cv_eval_recip4 (q : MvPolynomial (Fin 4) K) (y₀ y₁ y₂ y₃ : K) :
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
  rw [cv_eval_recip, cv_sum16]
  simp [Fin.prod_univ_four]
  ring

private theorem cv_eval_slope0 (q : MvPolynomial (Fin 4) K) (b c d : K) :
    eval ![0, b, c, d] (slotSlopePoly q 0) = eval ![1, b, c, d] q - eval ![0, b, c, d] q := by
  have e : ∀ y : K, Function.update ![0, b, c, d] 0 y = ![y, b, c, d] := by
    intro y; funext j; fin_cases j <;> rfl
  rw [eval_slotSlopePoly, slotSlope, e, e]

private theorem cv_quad_coeffs [Infinite K] {a₀ a₁ a₂ : K}
    (h : ∀ c : K, a₀ + a₁ * c + a₂ * c ^ 2 = 0) : a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have h0 := h 0
  have h1 := h 1
  have h2 := h t
  have e0 : a₀ = 0 := by simpa using h0
  have e2 : a₂ * (t * (t - 1)) = 0 := by linear_combination h2 - t * h1 + (t - 1) * h0
  have e2' : a₂ = 0 := by
    rcases mul_eq_zero.1 e2 with h' | h'
    · exact h'
    · exact absurd h' (mul_ne_zero ht.1 (sub_ne_zero.2 ht.2))
  refine ⟨e0, ?_, e2'⟩
  linear_combination h1 - h0 - e2'

/-! ## A root at infinity becomes the root `0` of the reciprocal -/

/-- **Swap determinant at infinity** (infinite `K`, multi-affine `q`): if the swap determinant of
the slice at infinity `slotSlopePoly q 0` vanishes identically at `0`, so does the swap
determinant of the reciprocal `q* = mobPull4 q 0 1 1 0` at `0`. Project-local. -/
theorem swapDet_recip_eq_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (h : ∀ c, q4SwapDet (slotSlopePoly q 0) 0 c = 0) (c : K) :
    q4SwapDet (mobPull4 q 0 1 1 0) 0 c = 0 := by
  set k : Finset (Fin 4) → K := fun S ↦ q.coeff (Multiaffine.squarefreeExponent S) with hk
  have hL : ∀ c, q4SwapDet (slotSlopePoly q 0) 0 c =
      (k {0, 1} * k {0, 3} - k {0} * k {0, 1, 3}) +
      (k {0, 1} * k {0, 2, 3} + k {0, 1, 2} * k {0, 3} - k {0} * k {0, 1, 2, 3} -
        k {0, 2} * k {0, 1, 3}) * c +
      (k {0, 1, 2} * k {0, 2, 3} - k {0, 2} * k {0, 1, 2, 3}) * c ^ 2 := by
    intro c
    simp only [q4SwapDet, cv_eval_slope0, cv_eval4 hq, hk]
    ring
  obtain ⟨h0, h1, h2⟩ := cv_quad_coeffs fun c ↦ (hL c).symm.trans (h c)
  have hS : q4SwapDet (mobPull4 q 0 1 1 0) 0 c =
      (k {0, 1, 2} * k {0, 2, 3} - k {0, 2} * k {0, 1, 2, 3}) +
      (k {0, 1} * k {0, 2, 3} + k {0, 1, 2} * k {0, 3} - k {0} * k {0, 1, 2, 3} -
        k {0, 2} * k {0, 1, 3}) * c +
      (k {0, 1} * k {0, 3} - k {0} * k {0, 1, 3}) * c ^ 2 := by
    simp only [q4SwapDet, cv_eval_recip4, hk]
    ring
  rw [hS, h0, h1, h2]
  ring

/-- **Diagonal determinant at infinity** (infinite `K`, multi-affine `q`): the `q4Biquad03`
analogue of `swapDet_recip_eq_zero`. Project-local. -/
theorem biquad03_recip_eq_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (h : ∀ d, q4Biquad03 (slotSlopePoly q 0) 0 d = 0) (d : K) :
    q4Biquad03 (mobPull4 q 0 1 1 0) 0 d = 0 := by
  set k : Finset (Fin 4) → K := fun S ↦ q.coeff (Multiaffine.squarefreeExponent S) with hk
  have hL : ∀ d, q4Biquad03 (slotSlopePoly q 0) 0 d =
      (k {0, 1} * k {0, 2} - k {0} * k {0, 1, 2}) +
      (k {0, 1} * k {0, 2, 3} + k {0, 1, 3} * k {0, 2} - k {0} * k {0, 1, 2, 3} -
        k {0, 3} * k {0, 1, 2}) * d +
      (k {0, 1, 3} * k {0, 2, 3} - k {0, 3} * k {0, 1, 2, 3}) * d ^ 2 := by
    intro d
    simp only [q4Biquad03, cv_eval_slope0, cv_eval4 hq, hk]
    ring
  obtain ⟨h0, h1, h2⟩ := cv_quad_coeffs fun d ↦ (hL d).symm.trans (h d)
  have hS : q4Biquad03 (mobPull4 q 0 1 1 0) 0 d =
      (k {0, 1, 3} * k {0, 2, 3} - k {0, 3} * k {0, 1, 2, 3}) +
      (k {0, 1} * k {0, 2, 3} + k {0, 1, 3} * k {0, 2} - k {0} * k {0, 1, 2, 3} -
        k {0, 3} * k {0, 1, 2}) * d +
      (k {0, 1} * k {0, 2} - k {0} * k {0, 1, 2}) * d ^ 2 := by
    simp only [q4Biquad03, cv_eval_recip4, hk]
    ring
  rw [hS, h0, h1, h2]
  ring

/-! ## The entry reduction -/

/-- Data carried through the entry reduction: multi-affine, irreducible, full support,
consistent. -/
private def CvGood (p : MvPolynomial (Fin 4) K) : Prop :=
  (∀ i, p.degreeOf i ≤ 1) ∧ Irreducible p ∧ (∀ i, i ∈ p.vars) ∧ (BollSystem.single p).Consistent

private theorem cv_good_recip [Infinite K] {p : MvPolynomial (Fin 4) K} (hp : CvGood p) :
    CvGood (mobPull4 p 0 1 1 0) ∧ (CACLeaf (mobPull4 p 0 1 1 0) → CACLeaf p) := by
  obtain ⟨hq, hirr, hv, hc⟩ := hp
  have hdet : (0 : K) * 0 - 1 * 1 ≠ 0 := by simp
  exact ⟨⟨mobPull4_degreeOf_le p 0 1 1 0, irreducible_mobPull4_recip hq hirr hv,
    mem_vars_mobPull4_recip hq hirr hv,
    (single_mobPull4_consistent_iff_of_det hq hirr hv hdet).2 hc⟩, cacLeaf_of_mobPull4 hq hdet⟩

/-- The entry reduction for one quad: a failed condition on `q₁` itself. -/
private theorem cv_entry_one [IsAlgClosed K] {q₁ : MvPolynomial (Fin 4) K} (hg : CvGood q₁)
    (h : ¬ NondegIn (swapDetP q₁) 0 3 ∨ ¬ NondegIn (biquad03P q₁) 3 4) :
    ∃ p : MvPolynomial (Fin 4) K, CvGood p ∧ (CACLeaf p → CACLeaf q₁) ∧
      ∃ a₀ : K, (∀ c, q4SwapDet p a₀ c = 0) ∨ (∀ d, q4Biquad03 p a₀ d = 0) := by
  have hq := hg.1
  obtain ⟨hg', hleaf⟩ := cv_good_recip hg
  rcases h with h | h
  · rcases swapDet_root_of_not_nondegIn hq h with ⟨a₀, ha⟩ | hinf
    · exact ⟨q₁, hg, id, a₀, Or.inl ha⟩
    · exact ⟨_, hg', hleaf, 0, Or.inl (swapDet_recip_eq_zero hq hinf)⟩
  · rcases biquad03_root_of_not_nondegIn hq h with ⟨a₀, ha⟩ | hinf
    · exact ⟨q₁, hg, id, a₀, Or.inr ha⟩
    · exact ⟨_, hg', hleaf, 0, Or.inr (biquad03_recip_eq_zero hq hinf)⟩

/-- **Entry of the ¬NondegIn branch** (algebraically closed `K`): if one of the four
nondegeneracy conditions on `q` or `quadReverse q` fails, there is a multi-affine irreducible
full-support consistent `p` whose leaf property implies that of `q` and a finite base value `a₀`
at which the swap or diagonal determinant of `p` vanishes identically. Project-local; it does not
prove `CACLeaf q`. -/
theorem exists_split_slice_of_not_nondegIn [IsAlgClosed K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent)
    (h : ¬ NondegIn (swapDetP q) 0 3 ∨ ¬ NondegIn (biquad03P q) 3 4 ∨
      ¬ NondegIn (swapDetP (quadReverse q)) 0 3 ∨ ¬ NondegIn (biquad03P (quadReverse q)) 3 4) :
    ∃ p : MvPolynomial (Fin 4) K, (∀ i, p.degreeOf i ≤ 1) ∧ Irreducible p ∧ (∀ i, i ∈ p.vars) ∧
      (BollSystem.single p).Consistent ∧ (CACLeaf p → CACLeaf q) ∧
      ∃ a₀ : K, (∀ c, q4SwapDet p a₀ c = 0) ∨ (∀ d, q4Biquad03 p a₀ d = 0) := by
  have hg : CvGood q := ⟨hq, hirr, hv, hc⟩
  have key : ∀ q₁ : MvPolynomial (Fin 4) K, CvGood q₁ → (CACLeaf q₁ → CACLeaf q) →
      (¬ NondegIn (swapDetP q₁) 0 3 ∨ ¬ NondegIn (biquad03P q₁) 3 4) →
      ∃ p : MvPolynomial (Fin 4) K, (∀ i, p.degreeOf i ≤ 1) ∧ Irreducible p ∧
        (∀ i, i ∈ p.vars) ∧ (BollSystem.single p).Consistent ∧ (CACLeaf p → CACLeaf q) ∧
        ∃ a₀ : K, (∀ c, q4SwapDet p a₀ c = 0) ∨ (∀ d, q4Biquad03 p a₀ d = 0) := by
    intro q₁ hg₁ hl₁ h₁
    obtain ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hpl, ha⟩ := cv_entry_one hg₁ h₁
    exact ⟨p, hp1, hp2, hp3, hp4, hl₁ ∘ hpl, ha⟩
  rcases h with h | h | h | h
  · exact key q hg id (Or.inl h)
  · exact key q hg id (Or.inr h)
  all_goals
    refine key (quadReverse q) ⟨fun i ↦ by rw [degreeOf_quadReverse]; exact hq _,
      irreducible_quadReverse hirr, mem_vars_quadReverse hv,
      single_quadReverse_consistent_of_irreducible hq hirr hv hc⟩
      (cacLeaf_of_quadReverse hq hirr hv) ?_
  · exact Or.inl h
  · exact Or.inr h

/-! ## The node T1 -/

/-- **T1 is empty, finite top root** (characteristic `0`): a multi-affine irreducible `q` with
all four variables and a consistent single system has no slice `q(a₀, b, c, d) = ℓ(b, c)(d - d₀)`
with `ℓ` bilinear of nonzero determinant. Project-local. -/
theorem not_single_consistent_of_dSplit [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ d₀ l₀ l₁ l₂ l₃ : K}
    (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * (d - d₀)) :
    False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_cases had : a₀ = d₀
  · subst had
    exact not_single_consistent_of_dSplit_diag hq hirr hv hc hl hs
  · obtain ⟨κ, hκ, hQ⟩ := t1_mono_slice hq hirr hv hc hl hs
    exact not_single_consistent_of_dSplit_offDiag hq hirr hv hc hκ had hl hQ hs

/-- **T1 is empty, constant `d`-factor** (characteristic `0`): no slice
`q(a₀, b, c, d) = m₀ ℓ(b, c)` with `m₀ ≠ 0` and `ℓ` bilinear of nonzero determinant.
Project-local. -/
theorem not_single_consistent_of_dSplit_inf [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ m₀ l₀ l₁ l₂ l₃ : K} (hm : m₀ ≠ 0)
    (hl : l₀ * l₃ - l₁ * l₂ ≠ 0)
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b + l₂ * c + l₃ * b * c) * m₀) :
    False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hdet : (1 - a₀) * 1 - a₀ * (-1) ≠ 0 := by ring_nf; exact one_ne_zero
  obtain ⟨hirr', hv'⟩ := irreducible_mobPull4_of_det hq hirr hv hdet
  have hc' := (single_mobPull4_consistent_iff_of_det hq hirr hv hdet).2 hc
  have hl' : (-m₀ * (l₀ + l₁ * a₀ + l₂ * a₀ + l₃ * a₀ ^ 2)) *
      (-m₀ * (l₀ - l₁ * (1 - a₀) - l₂ * (1 - a₀) + l₃ * (1 - a₀) ^ 2)) -
      (-m₀ * (-l₀ + l₁ * (1 - a₀) - l₂ * a₀ + l₃ * (1 - a₀) * a₀)) *
      (-m₀ * (-l₀ - l₁ * a₀ + l₂ * (1 - a₀) + l₃ * a₀ * (1 - a₀))) ≠ 0 := by
    have e : (-m₀ * (l₀ + l₁ * a₀ + l₂ * a₀ + l₃ * a₀ ^ 2)) *
        (-m₀ * (l₀ - l₁ * (1 - a₀) - l₂ * (1 - a₀) + l₃ * (1 - a₀) ^ 2)) -
        (-m₀ * (-l₀ + l₁ * (1 - a₀) - l₂ * a₀ + l₃ * (1 - a₀) * a₀)) *
        (-m₀ * (-l₀ - l₁ * a₀ + l₂ * (1 - a₀) + l₃ * a₀ * (1 - a₀))) =
        m₀ ^ 2 * (l₀ * l₃ - l₁ * l₂) := by ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 hm) hl
  refine not_single_consistent_of_dSplit (mobPull4_degreeOf_le q _ _ _ _) hirr' hv' hc' hl'
    (a₀ := 0) (d₀ := 1) fun b c d ↦ ?_
  rw [eval_mobPull4_of_dSplit_inf hq hs]
  ring

/-! ## Opposite slices -/

omit [Field K] in
private theorem cv_rev_vec (y₀ y₁ y₂ y₃ : K) : ![y₀, y₁, y₂, y₃] ∘ Fin.rev = ![y₃, y₂, y₁, y₀] := by
  funext j
  fin_cases j <;> rfl

/-- The reversal, its multi-affinity, irreducibility, support and consistency. -/
private theorem cv_good_rev [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) (hc : (BollSystem.single q).Consistent) :
    (∀ i, (quadReverse q).degreeOf i ≤ 1) ∧ Irreducible (quadReverse q) ∧
      (∀ i, i ∈ (quadReverse q).vars) ∧ (BollSystem.single (quadReverse q)).Consistent :=
  ⟨fun i ↦ by rw [degreeOf_quadReverse]; exact hq _, irreducible_quadReverse hirr,
    mem_vars_quadReverse hv, single_quadReverse_consistent_of_irreducible hq hirr hv hc⟩

/-- **A zero plane through the base root splits the opposite slice** (characteristic `0`): if
`q(0, b, c, d₀) = 0` for all `b, c`, then `q(a, b, c, d₀) = a (u₀ + u₁ b)(v₀ + v₁ c)` with both
factors nonzero. Project-local. -/
theorem opposite_slice_split_of_zero_plane [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {d₀ : K}
    (hz : ∀ b c : K, eval ![0, b, c, d₀] q = 0) :
    ∃ u₀ u₁ v₀ v₁ : K, (u₀ ≠ 0 ∨ u₁ ≠ 0) ∧ (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧
      ∀ a b c : K, eval ![a, b, c, d₀] q = a * (u₀ + u₁ * b) * (v₀ + v₁ * c) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set r₀ := eval ![1, 0, 0, d₀] q with hr₀
  set r₁ := eval ![1, 1, 0, d₀] q - r₀ with hr₁
  set r₂ := eval ![1, 0, 1, d₀] q - r₀ with hr₂
  set r₃ := eval ![1, 1, 1, d₀] q - eval ![1, 1, 0, d₀] q - eval ![1, 0, 1, d₀] q + r₀ with hr₃
  have hR : ∀ a b c : K, eval ![a, b, c, d₀] q = a * (r₀ + r₁ * b + r₂ * c + r₃ * b * c) := by
    intro a b c
    have h := hz b c
    simp only [hr₀, hr₁, hr₂, hr₃, cv_eval4 hq] at h ⊢
    linear_combination (1 - a) * h
  by_cases hdet : r₀ * r₃ - r₁ * r₂ = 0
  · obtain ⟨u₀, u₁, v₀, v₁, hsplit⟩ := bilin_split_of_det_zero hdet
    have key : ∀ a b c : K, eval ![a, b, c, d₀] q = a * (u₀ + u₁ * b) * (v₀ + v₁ * c) := by
      intro a b c
      rw [hR, show r₀ + r₁ * b + r₂ * c + r₃ * b * c = r₀ + r₁ * b + (r₂ + r₃ * b) * c by ring,
        hsplit]
      ring
    refine ⟨u₀, u₁, v₀, v₁, ?_, ?_, key⟩
    · by_contra hU
      push Not at hU
      refine false_of_slice3_zero hq hirr hv (t := d₀) fun a b c ↦ ?_
      rw [key, hU.1, hU.2]
      ring
    · by_contra hV
      push Not at hV
      refine false_of_slice3_zero hq hirr hv (t := d₀) fun a b c ↦ ?_
      rw [key, hV.1, hV.2]
      ring
  · exfalso
    obtain ⟨hq', hirr', hv', hc'⟩ := cv_good_rev hq hirr hv hc
    have hl : r₀ * r₃ - r₂ * r₁ ≠ 0 := by rwa [mul_comm r₂ r₁]
    refine not_single_consistent_of_dSplit hq' hirr' hv' hc' hl (a₀ := d₀) (d₀ := 0)
      fun b c d ↦ ?_
    rw [eval_quadReverse, cv_rev_vec, hR]
    ring

private theorem cv_bilin_zero {s₀ s₁ s₂ s₃ : K}
    (h : ∀ x y : K, s₀ + s₁ * x + s₂ * y + s₃ * x * y = 0) :
    s₀ = 0 ∧ s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 := by
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  refine ⟨by linear_combination h00, by linear_combination h10 - h00,
    by linear_combination h01 - h00, by linear_combination h11 - h10 - h01 + h00⟩

/-- **A `d`-free base slice splits the opposite slope** (characteristic `0`): if
`q4Slope q 0 b c = 0` for all `b, c`, then `q4Slope q a b c = a (u₀ + u₁ b)(v₀ + v₁ c)` with both
factors nonzero. Project-local. -/
theorem opposite_slope_split_of_const_slice [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) (hz : ∀ b c : K, q4Slope q 0 b c = 0) :
    ∃ u₀ u₁ v₀ v₁ : K, (u₀ ≠ 0 ∨ u₁ ≠ 0) ∧ (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧
      ∀ a b c : K, q4Slope q a b c = a * (u₀ + u₁ * b) * (v₀ + v₁ * c) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set s₀ := q4Slope q 1 0 0 with hs₀
  set s₁ := q4Slope q 1 1 0 - s₀ with hs₁
  set s₂ := q4Slope q 1 0 1 - s₀ with hs₂
  set s₃ := q4Slope q 1 1 1 - q4Slope q 1 1 0 - q4Slope q 1 0 1 + s₀ with hs₃
  have hS : ∀ a b c : K, q4Slope q a b c = a * (s₀ + s₁ * b + s₂ * c + s₃ * b * c) := by
    intro a b c
    have h := hz b c
    simp only [hs₀, hs₁, hs₂, hs₃, q4Slope, cv_eval4 hq] at h ⊢
    linear_combination (1 - a) * h
  have hdet : (0 : K) * 0 - 1 * 1 ≠ 0 := by simp
  have hqs := mobPull4_degreeOf_le q 0 1 1 0
  have hirrs := irreducible_mobPull4_recip hq hirr hv
  have hvs := mem_vars_mobPull4_recip hq hirr hv
  have hcs := (single_mobPull4_consistent_iff_of_det hq hirr hv hdet).2 hc
  have hQ : ∀ a b c : K, eval ![a, b, c, 0] (mobPull4 q 0 1 1 0) =
      s₃ + s₂ * b + s₁ * c + s₀ * b * c := by
    intro a b c
    have h00 := hz 0 0
    have h10 := hz 1 0
    have h01 := hz 0 1
    have h11 := hz 1 1
    simp only [hs₀, hs₁, hs₂, hs₃, q4Slope, cv_eval4 hq, cv_eval_recip4] at h00 h10 h01 h11 ⊢
    linear_combination (a - 1) * ((h11 - h10 - h01 + h00) + (h01 - h00) * b +
      (h10 - h00) * c + h00 * b * c)
  by_cases hd : s₀ * s₃ - s₁ * s₂ = 0
  · obtain ⟨u₀, u₁, v₀, v₁, hsplit⟩ := bilin_split_of_det_zero hd
    have hS' : ∀ x y : K, s₀ + s₁ * x + s₂ * y + s₃ * x * y = (u₀ + u₁ * x) * (v₀ + v₁ * y) := by
      intro x y
      rw [show s₀ + s₁ * x + s₂ * y + s₃ * x * y = s₀ + s₁ * x + (s₂ + s₃ * x) * y by ring,
        hsplit]
    have hne : ¬ ∀ x y : K, s₀ + s₁ * x + s₂ * y + s₃ * x * y = 0 := by
      intro h0
      obtain ⟨e₀, e₁, e₂, e₃⟩ := cv_bilin_zero h0
      refine false_of_slice3_zero hqs hirrs hvs (t := 0) fun a b c ↦ ?_
      rw [hQ, e₀, e₁, e₂, e₃]
      ring
    refine ⟨u₀, u₁, v₀, v₁, ?_, ?_, fun a b c ↦ by rw [hS, hS']; ring⟩
    · by_contra hU
      push Not at hU
      exact hne fun x y ↦ by rw [hS', hU.1, hU.2]; ring
    · by_contra hV
      push Not at hV
      exact hne fun x y ↦ by rw [hS', hV.1, hV.2]; ring
  · exfalso
    obtain ⟨hq', hirr', hv', hc'⟩ := cv_good_rev hqs hirrs hvs hcs
    have hl : s₃ * s₀ - s₁ * s₂ ≠ 0 := by rwa [mul_comm s₃ s₀]
    refine not_single_consistent_of_dSplit_inf hq' hirr' hv' hc' one_ne_zero hl (a₀ := 0)
      fun b c d ↦ ?_
    rw [eval_quadReverse, cv_rev_vec, hQ]
    ring

/-! ## Normalisation fixing the base root -/

/-- A common pullback evaluates as `∑_S q_S ∏ᵢ (uyᵢ + v or wyᵢ + z)` (any `q`). -/
private theorem cv_eval_mob (q : MvPolynomial (Fin 4) K) (u v w z : K) (y : Fin 4 → K) :
    eval y (mobPull4 q u v w z) = ∑ S : Finset (Fin 4),
      q.coeff (Multiaffine.squarefreeExponent S) *
        ∏ i, (if i ∈ S then u * y i + v else w * y i + z) := by
  simp [mobPull4, quadPull, map_sum, map_prod, Finset.prod_ite, Finset.filter_not,
    ← Finset.compl_eq_univ_sdiff, mul_assoc]

/-- **Normalisation fixing the base root** (any field, multi-affine `q`): the pullback
`mobPull4 q u 0 w z` of a fully split slice at `a = 0` is again fully split at `a = 0`, with the
factors transformed by `(l₀, l₁) ↦ (l₀ z, l₀ w + l₁ u)`. Project-local. -/
theorem fullSplit_mobPull4_fix0 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {l₀ l₁ m₀ m₁ n₀ n₁ : K}
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = (l₀ + l₁ * b) * (m₀ + m₁ * c) * (n₀ + n₁ * d))
    (u w z b c d : K) :
    eval ![0, b, c, d] (mobPull4 q u 0 w z) = z * (l₀ * z + (l₀ * w + l₁ * u) * b) *
      (m₀ * z + (m₀ * w + m₁ * u) * c) * (n₀ * z + (n₀ * w + n₁ * u) * d) := by
  have h : ∀ b c d : K, _ := fun b c d ↦ (cv_eval4 hq 0 b c d).symm.trans (hs b c d)
  have h000 := h 0 0 0
  have h001 := h 0 0 1
  have h010 := h 0 1 0
  have h011 := h 0 1 1
  have h100 := h 1 0 0
  have h101 := h 1 0 1
  have h110 := h 1 1 0
  have h111 := h 1 1 1
  have e0 : q.coeff (Multiaffine.squarefreeExponent ∅) = l₀ * m₀ * n₀ := by
    linear_combination h000
  have e3 : q.coeff (Multiaffine.squarefreeExponent {3}) = l₀ * m₀ * n₁ := by
    linear_combination h001 - h000
  have e2 : q.coeff (Multiaffine.squarefreeExponent {2}) = l₀ * m₁ * n₀ := by
    linear_combination h010 - h000
  have e23 : q.coeff (Multiaffine.squarefreeExponent {2, 3}) = l₀ * m₁ * n₁ := by
    linear_combination h011 - h010 - h001 + h000
  have e1 : q.coeff (Multiaffine.squarefreeExponent {1}) = l₁ * m₀ * n₀ := by
    linear_combination h100 - h000
  have e13 : q.coeff (Multiaffine.squarefreeExponent {1, 3}) = l₁ * m₀ * n₁ := by
    linear_combination h101 - h100 - h001 + h000
  have e12 : q.coeff (Multiaffine.squarefreeExponent {1, 2}) = l₁ * m₁ * n₀ := by
    linear_combination h110 - h100 - h010 + h000
  have e123 : q.coeff (Multiaffine.squarefreeExponent {1, 2, 3}) = l₁ * m₁ * n₁ := by
    linear_combination h111 - h110 - h101 - h011 + h100 + h010 + h001 - h000
  rw [cv_eval_mob, cv_sum16]
  simp [Fin.prod_univ_four]
  rw [e0, e3, e2, e23, e1, e13, e12, e123]
  ring

end

end IntegrableSystems.CubeType
