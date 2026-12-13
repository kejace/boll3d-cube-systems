module

public import IntegrableSystems.Classification.CubeTypeN2CACCover
public import IntegrableSystems.Classification.CubeTypeN2CACLeaves
public import IntegrableSystems.Classification.CubeTypeN2CACX2
public import IntegrableSystems.Classification.CubeTypeN2CACT1

/-!
# S3.N2-CAC (f): fully split slices — the case-II leaves

Blueprint chapter `Classification_CubeTypeN2CACFullSplitII`.

* `mobPull4_one_zero_zero_one`, `cacLeaf_of_cacNormalForm`, `quadSwap12_mobPull4`,
  `cacLeaf_of_quadSwap12`: transport tools (the identity pullback, the slot swap commutes with
  common pullbacks and preserves leaves).
* `cacLeaf_of_mono_slice0` (infinite `K`): a monomial slice `q(a, b, c, 0) = κ abc` gives a leaf.
* `cacLeaf_caseII_zero_inf` (characteristic `0`): leaf C, root at infinity.
* `not_single_consistent_caseII_l0m0` (characteristic `0`): the case `l₀ = m₀ = 0`, `u₀ v₀ ≠ 0`
  is empty (its pullback by `y ↦ y/(1 - τy)` is the excluded family `N0`).
* `cacLeaf_caseII_u0m0`, `cacLeaf_caseII_l0v0` (characteristic `0`): leaf C up to a Möbius map
  fixing `0`, and its mirror under `b ↔ c`; the placement on the slice is a hypothesis.

Method: over an infinite field consistency kills the cleared cross polynomials; at data with one
coordinate `0` they factor, and one factor vanishes identically. Pullback identities are proved
off the pole locus and extended by `eq_zero_of_eval_eq_zero_on_nonzero_locus`.

Scope: case-II leaves in coefficient form and transport tools; no CAC, N2 or O2 classification,
and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — transport tools -/

/-- **The identity common pullback** (multi-affine `q`, any field): `mobPull4 q 1 0 0 1 = q`.
Project-local (chapter `Classification_CubeTypeN2CACFullSplitII`). -/
theorem mobPull4_one_zero_zero_one {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    mobPull4 q 1 0 0 1 = q := by
  conv_rhs => rw [← Multiaffine.polynomial_recover q hq]
  simp [mobPull4, quadPull, Multiaffine.polynomial, Multiaffine.recover]

/-- **Normal forms are leaves** (multi-affine `q`, any field). Project-local. -/
theorem cacLeaf_of_cacNormalForm {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h : CACNormalForm q) : CACLeaf q :=
  ⟨1, 0, 0, 1, by simp, by rwa [mobPull4_one_zero_zero_one hq]⟩

private theorem f2_sfe_map_swap (T : Finset (Fin 4)) :
    Multiaffine.squarefreeExponent (T.map (Equiv.swap (1 : Fin 4) 2).toEmbedding) =
      Finsupp.mapDomain (Equiv.swap (1 : Fin 4) 2) (Multiaffine.squarefreeExponent T) := by
  ext j
  obtain ⟨k, rfl⟩ : ∃ k, j = Equiv.swap (1 : Fin 4) 2 k :=
    ⟨Equiv.swap (1 : Fin 4) 2 j, (Equiv.swap_apply_self _ _ _).symm⟩
  rw [Finsupp.mapDomain_apply_of_injective (Equiv.injective _),
    Multiaffine.squarefreeExponent_apply, Multiaffine.squarefreeExponent_apply]
  simp

/-- **The slot swap commutes with common Möbius pullbacks** (any field, any `q`).
Project-local. -/
theorem quadSwap12_mobPull4 (q : MvPolynomial (Fin 4) K) (u v w z : K) :
    quadSwap12 (mobPull4 q u v w z) = mobPull4 (quadSwap12 q) u v w z := by
  classical
  simp only [quadSwap12, mobPull4, quadPull, map_sum, map_mul, map_prod, map_add, rename_C,
    rename_X]
  refine Fintype.sum_equiv (Equiv.finsetCongr (Equiv.swap (1 : Fin 4) 2)) _ _ fun T ↦ ?_
  simp only [Equiv.finsetCongr_apply]
  rw [f2_sfe_map_swap, coeff_rename_mapDomain _ (Equiv.injective _), Finset.prod_map]
  congr 1
  have e : (T.map (Equiv.swap (1 : Fin 4) 2).toEmbedding)ᶜ =
      Tᶜ.map (Equiv.swap (1 : Fin 4) 2).toEmbedding := by
    ext j
    obtain ⟨k, rfl⟩ : ∃ k, j = Equiv.swap (1 : Fin 4) 2 k :=
      ⟨Equiv.swap (1 : Fin 4) 2 j, (Equiv.swap_apply_self _ _ _).symm⟩
    simp
  rw [e, Finset.prod_map]
  rfl

private theorem f2_swap_swap (q : MvPolynomial (Fin 4) K) : quadSwap12 (quadSwap12 q) = q := by
  rw [quadSwap12, quadSwap12, rename_rename]
  have h : (Equiv.swap (1 : Fin 4) 2 ∘ Equiv.swap (1 : Fin 4) 2 : Fin 4 → Fin 4) = id :=
    funext fun i ↦ Equiv.swap_apply_self _ _ _
  rw [h, rename_id_apply]

/-- **The slot swap preserves leaves** (any field; the multi-affinity hypothesis is kept for the
planned call sites). Project-local. -/
theorem cacLeaf_of_quadSwap12 {q : MvPolynomial (Fin 4) K} (_hq : ∀ i, q.degreeOf i ≤ 1)
    (h : CACLeaf (quadSwap12 q)) : CACLeaf q := by
  obtain ⟨u, v, w, z, hdet, hn⟩ := h
  rw [← quadSwap12_mobPull4] at hn
  have := cacNormalForm_quadSwap12 hn
  rw [f2_swap_swap] at this
  exact ⟨u, v, w, z, hdet, this⟩

/-! ## The affine leaf -/

/-- **The affine leaf** (infinite `K`): a multi-affine `q` with consistent single system and a
monomial slice `q(a, b, c, 0) = κ abc`, `κ ≠ 0`, is a leaf. Project-local (S3.N2-CAC (f),
case II, `u₀ = v₀ = 0`). -/
theorem cacLeaf_of_mono_slice0 [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {κ : K} (hκ : κ ≠ 0)
    (hQ : ∀ a b c : K, eval ![a, b, c, 0] q = κ * a * b * c) : CACLeaf q := by
  obtain ⟨α, β, δ, e⟩ := single_consistent_affine_of_mono_slice hq hc hκ (a₀ := 0)
    fun a b c ↦ by rw [hQ]; ring
  exact ⟨0, 1, 1, 0, by simp, κ, hκ, Or.inl ⟨α, β, δ, e⟩⟩

/-! ## Project-local Mathlib supplement — slices and cross evaluations -/

/-- **A vanishing slice in any slot is impossible** (infinite `K`): `false_of_slice3_zero` for
`q` renamed along `Equiv.swap j 3`. -/
private theorem f2_false_of_slice_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) (j : Fin 4)
    {t : K} (h : ∀ y : Fin 4 → K, y j = t → eval y q = 0) : False := by
  set σ := Equiv.swap j 3 with hσ
  have hdeg : ∀ i, (rename σ q).degreeOf i = q.degreeOf (σ i) := fun i ↦ by
    conv_lhs => rw [← Equiv.swap_apply_self j 3 i]
    exact degreeOf_rename_of_injective (Equiv.injective _) _
  refine false_of_slice3_zero (q := rename σ q) (fun i ↦ by rw [hdeg]; exact hq _)
    ((MulEquiv.irreducible_iff (renameEquiv K σ).toMulEquiv).2 hirr)
    (fun i ↦ by
      rw [mem_vars_iff_degreeOf_ne_zero, hdeg]
      exact mem_vars_iff_degreeOf_ne_zero.1 (hv _)) (t := t) fun a b c ↦ ?_
  rw [eval_rename]
  apply h
  simp [hσ]

private theorem f2_hMA {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
  fin_cases j <;> exact hq i

/-- The three cleared cross polynomials of a consistent multi-affine single system vanish at
every datum. -/
private theorem f2_cross [Infinite K] {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) (p : Fin 4 → K) :
    eval p (BollSystem.single q).clrCrossAB = 0 ∧ eval p (BollSystem.single q).clrCrossBC = 0 ∧
      eval p (BollSystem.single q).clrCrossAC = 0 := by
  obtain ⟨h1, h2⟩ := BollSystem.clrCross_eq_zero_of_consistent (f2_hMA hq) hc
  have h3 := BollSystem.clrCrossAC_eq_zero_of_consistent (f2_hMA hq) hc
  rw [h1, h2, h3, map_zero]
  exact ⟨rfl, rfl, rfl⟩

private theorem f2_crossAB_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossAB =
      cacClear (cacB q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) -
        cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) :=
  rfl

private theorem f2_crossBC_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossBC =
      cacClear (cacB q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) *
          cacClear (cacP q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) -
        cacClear (cacB q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 1 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 1 3) (cacD q 0 1 3) :=
  rfl

private theorem f2_crossAC_eq (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).clrCrossAC =
      cacClear (cacB q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) -
        cacClear (cacB q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3) *
          cacClear (cacP q) 3 (cacN q 0 1 3) (cacD q 0 1 3) (cacN q 0 2 3) (cacD q 0 2 3) :=
  rfl

/-- Reduce an evaluated cross polynomial of an explicit `single q` to a polynomial identity in
the parameters (no `mul_eq_zero` split). -/
local macro "f2_simp " h:ident : tactic => `(tactic| (
  simp only [f2_crossAB_eq, f2_crossBC_eq, f2_crossAC_eq, map_sub, map_mul, eval_cacClear,
    eval_cacB, eval_cacP, eval_cacN, eval_cacD, eval_X, map_zero, map_one, q4B, q4Slope] at $h:ident
  simp [-mul_eq_zero] at $h:ident))

/-! ## Leaf C: root at infinity -/

/-- The explicit leaf-C family `cd(l(l₀ + l₁b) + a(e₀ + e₁b)) + kab(n₀ + n₁c)`. -/
private def f2PolyC (l l₀ l₁ e₀ e₁ k n₀ n₁ : K) : MvPolynomial (Fin 4) K :=
  X 2 * X 3 * (C l * (C l₀ + C l₁ * X 1) + X 0 * (C e₀ + C e₁ * X 1)) +
    C k * X 0 * X 1 * (C n₀ + C n₁ * X 2)

/-- The AB cross of the leaf-C family at `x₂ = 0`. -/
private theorem f2_C_AB [Infinite K] {l l₀ l₁ e₀ e₁ k n₀ n₁ : K}
    (hq : ∀ i, (f2PolyC l l₀ l₁ e₀ e₁ k n₀ n₁).degreeOf i ≤ 1)
    (hc : (BollSystem.single (f2PolyC l l₀ l₁ e₀ e₁ k n₀ n₁)).Consistent) (x x₁ x₃ : K) :
    k ^ 4 * x ^ 3 * x₁ ^ 3 * x₃ ^ 2 * n₀ ^ 2 * (l * l₀ + x * e₀) * (l * l₁ + x₁ * e₁) *
      (n₀ + n₁ * x₃) ^ 2 = 0 := by
  have h := (f2_cross hq hc ![x, x₁, 0, x₃]).1
  simp only [f2PolyC] at h
  f2_simp h
  linear_combination h

/-- The BC cross of the leaf-C family with `l₁ = e₁ = 0` at `x₃ = 0`. -/
private theorem f2_C_BC [Infinite K] {l l₀ e₀ k n₀ n₁ : K}
    (hq : ∀ i, (f2PolyC l l₀ 0 e₀ 0 k n₀ n₁).degreeOf i ≤ 1)
    (hc : (BollSystem.single (f2PolyC l l₀ 0 e₀ 0 k n₀ n₁)).Consistent) (x x₁ x₂ : K) :
    k ^ 4 * l * n₀ ^ 2 * n₁ * x ^ 3 * x₁ ^ 2 * x₂ ^ 2 * (x₂ - x₁) * (n₀ + n₁ * x₂) * l₀ *
      (l * l₀ + x * e₀) = 0 := by
  have h := (f2_cross hq hc ![x, x₁, x₂, 0]).2.1
  simp only [f2PolyC] at h
  f2_simp h
  linear_combination h

private theorem f2_eval_polyC (l l₀ l₁ e₀ e₁ k n₀ n₁ : K) (y : Fin 4 → K) :
    eval y (f2PolyC l l₀ l₁ e₀ e₁ k n₀ n₁) = y 2 * y 3 * (l * (l₀ + l₁ * y 1) +
      y 0 * (e₀ + e₁ * y 1)) + k * y 0 * y 1 * (n₀ + n₁ * y 2) := by
  simp [f2PolyC]

omit [Field K] in
private theorem f2_vec (y : Fin 4 → K) : y = ![y 0, y 1, y 2, y 3] := by
  funext i
  fin_cases i <;> rfl

/-- A nonzero affine form is nonzero at `1` or `2` (characteristic `0`). -/
private theorem f2_exists_ne [CharZero K] {u₀ u₁ : K} (h : u₀ ≠ 0 ∨ u₁ ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ u₀ + u₁ * t ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 := hc 1 one_ne_zero
  have h2 := hc 2 two_ne_zero
  rcases h with h | h
  · exact h (by linear_combination 2 * h1 - h2)
  · exact h (by linear_combination h2 - h1)

/-- **Leaf C, root at infinity** (characteristic `0`): a multi-affine irreducible `q` with all
four variables and consistent single system with
`q(a,b,c,d) = cd(l(l₀ + l₁b) + a(e₀ + e₁b)) + kab(n₀ + n₁c)`, `l, k ≠ 0`, is a leaf; in fact
`q = l l₀ · monoQuadC(-k n₀/(l l₀))`. Project-local (S3.N2-CAC (f), case II); concerns this
displayed family only. -/
theorem cacLeaf_caseII_zero_inf [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {l k l₀ l₁ e₀ e₁ n₀ n₁ : K}
    (hl : l ≠ 0) (hk : k ≠ 0)
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = c * d * (l * (l₀ + l₁ * b) + a * (e₀ + e₁ * b)) +
      k * a * b * (n₀ + n₁ * c)) : CACLeaf q := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hqP : q = f2PolyC l l₀ l₁ e₀ e₁ k n₀ n₁ := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [f2_eval_polyC, f2_vec y, hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  -- Nondegeneracy from irreducibility.
  have hn₀ : n₀ ≠ 0 := by
    intro h0
    refine f2_false_of_slice_zero hq hirr hv 2 (t := 0) fun y hy ↦ ?_
    rw [hqP, f2_eval_polyC, hy, h0]
    ring
  have hle : l * l₀ ≠ 0 ∨ e₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    refine f2_false_of_slice_zero hq hirr hv 1 (t := 0) fun y hy ↦ ?_
    rw [hqP, f2_eval_polyC, hy]
    linear_combination y 2 * y 3 * h0.1 + y 2 * y 3 * y 0 * h0.2
  -- AB cross at `x₂ = 0`: `l₁ = e₁ = 0`.
  subst hqP
  obtain ⟨x, hx, hA⟩ := f2_exists_ne hle
  obtain ⟨x₃, hx₃, hN⟩ := f2_exists_ne (Or.inl hn₀ : n₀ ≠ 0 ∨ n₁ ≠ 0)
  have hA' : l * l₀ + x * e₀ ≠ 0 := by rwa [mul_comm x]
  have AB1 := f2_C_AB hq hc x 1 x₃
  have AB2 := f2_C_AB hq hc x 2 x₃
  simp [hk, hx, hx₃, hn₀, hA', hN] at AB1 AB2
  have he₁ : e₁ = 0 := by linear_combination AB2 - AB1
  have hl₁ : l₁ = 0 := by
    subst he₁
    simpa [hl] using AB1
  subst he₁ hl₁
  -- BC cross at `x₃ = 0`: `l₀ ≠ 0` and `n₁ = 0`.
  have hl₀ : l₀ ≠ 0 := by
    intro h0
    refine f2_false_of_slice_zero hq hirr hv 0 (t := 0) fun y hy ↦ ?_
    rw [f2_eval_polyC, hy, h0]
    ring
  obtain ⟨x', hx', hA₂⟩ := f2_exists_ne (Or.inl (mul_ne_zero hl hl₀) : l * l₀ ≠ 0 ∨ e₀ ≠ 0)
  have hA₂' : l * l₀ + x' * e₀ ≠ 0 := by rwa [mul_comm x']
  obtain ⟨x₂, hx₂, hN₂⟩ := f2_exists_ne (Or.inl hn₀ : n₀ ≠ 0 ∨ n₁ ≠ 0)
  have BC := f2_C_BC hq hc x' (2 * x₂) x₂
  have hd : x₂ - 2 * x₂ ≠ 0 := by
    intro h0
    exact hx₂ (by linear_combination -h0)
  simp [hk, hl, hn₀, hx', hx₂, hd, hN₂, hl₀, hA₂'] at BC
  subst BC
  -- The remaining family: `e₀ = 0` and the normal form.
  have hP : f2PolyC l l₀ 0 e₀ 0 k n₀ 0 =
      C (l * l₀) * X 2 * X 3 + C (k * n₀) * X 0 * X 1 + C e₀ * X 0 * X 2 * X 3 := by
    simp only [f2PolyC, map_mul, map_zero]
    ring
  rw [hP] at hc
  have he₀ := eq_zero_of_single_consistent_cdab (mul_ne_zero hk hn₀) hc
  subst he₀
  have hll : l * l₀ ≠ 0 := mul_ne_zero hl hl₀
  refine cacLeaf_of_cacNormalForm hq ⟨l * l₀, hll, Or.inr (Or.inr (Or.inr (Or.inl
    ⟨-(k * n₀) / (l * l₀), div_ne_zero (neg_ne_zero.2 (mul_ne_zero hk hn₀)) hll, ?_⟩)))⟩
  have hC : C (l * l₀) * C (-(k * n₀) / (l * l₀)) = (C (-(k * n₀)) : MvPolynomial (Fin 4) K) := by
    rw [← map_mul]
    congr 1
    field_simp
  rw [hP, monoQuadC]
  simp only [map_zero, zero_mul, add_zero, map_neg, map_mul] at hC ⊢
  linear_combination (X 0 * X 1 : MvPolynomial (Fin 4) K) * hC

/-! ## The empty leaf `l₀ = m₀ = 0` -/

/-- The explicit family `ν bcd + κ a(u₀ + u₁b)(v₀ + v₁c) + ad(e₀ + e₁b + e₂c + e₃bc)`. -/
private def f2PolyD (ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃ : K) : MvPolynomial (Fin 4) K :=
  C ν * X 1 * X 2 * X 3 + C κ * X 0 * (C u₀ + C u₁ * X 1) * (C v₀ + C v₁ * X 2) +
    X 0 * X 3 * (C e₀ + C e₁ * X 1 + C e₂ * X 2 + C e₃ * X 1 * X 2)

/-- The BC cross of the family `f2PolyD` at `x₂ = 0`. -/
private theorem f2_D_BC [Infinite K] {ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃ : K}
    (hq : ∀ i, (f2PolyD ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃).degreeOf i ≤ 1)
    (hc : (BollSystem.single (f2PolyD ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃)).Consistent) (x x₁ x₃ : K) :
    κ ^ 3 * ν * u₀ * v₀ * x ^ 3 * x₁ * (u₀ + u₁ * x₁) * (v₀ + v₁ * x₃) *
      (u₀ * (e₀ - κ * u₁ * v₀) + (u₀ * e₁ - κ * u₁ ^ 2 * v₀) * x₁) *
      (v₀ * (ν * x₁ * x₃ + κ * x * (u₀ + u₁ * x₁) * (v₀ + v₁ * x₃) +
        x * (e₀ + e₁ * x₁ + e₂ * x₃ + e₃ * x₁ * x₃)) -
        (v₀ + v₁) * κ * x * (u₀ + u₁ * x₁) * (v₀ + v₁ * x₃)) = 0 := by
  have h := (f2_cross hq hc ![x, x₁, 0, x₃]).2.1
  simp only [f2PolyD] at h
  f2_simp h
  linear_combination h

/-- The AC cross of the family `f2PolyD` at `x₂ = 0`. -/
private theorem f2_D_AC [Infinite K] {ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃ : K}
    (hq : ∀ i, (f2PolyD ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃).degreeOf i ≤ 1)
    (hc : (BollSystem.single (f2PolyD ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃)).Consistent) (x x₁ x₃ : K) :
    κ ^ 3 * ν * u₀ * v₀ * x ^ 3 * x₃ * (u₀ + u₁ * x₁) * (v₀ + v₁ * x₃) *
      (v₀ * (e₀ - κ * u₀ * v₁) + (v₀ * e₂ - κ * u₀ * v₁ ^ 2) * x₃) *
      (u₀ * (ν * x₁ * x₃ + κ * x * (u₀ + u₁ * x₁) * (v₀ + v₁ * x₃) +
        x * (e₀ + e₁ * x₁ + e₂ * x₃ + e₃ * x₁ * x₃)) -
        (u₀ + u₁) * κ * x * (u₀ + u₁ * x₁) * (v₀ + v₁ * x₃)) = 0 := by
  have h := (f2_cross hq hc ![x, x₁, 0, x₃]).2.2
  simp only [f2PolyD] at h
  f2_simp h
  linear_combination h

private theorem f2_eval_polyD (ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃ : K) (y : Fin 4 → K) :
    eval y (f2PolyD ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃) = ν * y 1 * y 2 * y 3 +
      κ * y 0 * (u₀ + u₁ * y 1) * (v₀ + v₁ * y 2) +
      y 0 * y 3 * (e₀ + e₁ * y 1 + e₂ * y 2 + e₃ * y 1 * y 2) := by
  simp [f2PolyD]

private theorem f2_ne_of_eval {f : MvPolynomial (Fin 4) K} (p : Fin 4 → K) (h : eval p f ≠ 0) :
    f ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])

/-- If `F · (r₀ + r₁ X_j)` vanishes at every point and `F ≠ 0`, then `r₀ = r₁ = 0`
(infinite `K`). -/
private theorem f2_lin_zero_of_prod [Infinite K] {r₀ r₁ : K} (j : Fin 4)
    {F : MvPolynomial (Fin 4) K} (hF : F ≠ 0)
    (h : ∀ p : Fin 4 → K, eval p F * (r₀ + r₁ * p j) = 0) : r₀ = 0 ∧ r₁ = 0 := by
  have hP : F * (C r₀ + C r₁ * X j) = 0 := by
    refine MvPolynomial.funext fun p ↦ ?_
    simpa using h p
  have hR := (mul_eq_zero.1 hP).resolve_left hF
  have h0 := congrArg (eval (fun _ ↦ 0)) hR
  have h1 := congrArg (eval (fun _ ↦ 1)) hR
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

/-- **The case-II leaf `l₀ = m₀ = 0`, `u₀ v₀ ≠ 0` is empty** (characteristic `0`): for a
multi-affine irreducible `q` with all four variables and
`q(a,b,c,d) = ν bcd + κ a(u₀ + u₁b)(v₀ + v₁c) + ad(e₀ + e₁b + e₂c + e₃bc)`, `ν, κ, u₀, v₀ ≠ 0`,
the single system is not consistent. Project-local (S3.N2-CAC (f), case II); concerns this
displayed family only. -/
theorem not_single_consistent_caseII_l0m0 [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    {ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃ : K} (hν : ν ≠ 0) (hκ : κ ≠ 0) (hu : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * b * c * d +
      κ * a * (u₀ + u₁ * b) * (v₀ + v₁ * c) + a * d * (e₀ + e₁ * b + e₂ * c + e₃ * b * c)) :
    ¬ (BollSystem.single q).Consistent := by
  intro hc
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hqP : q = f2PolyD ν κ u₀ u₁ v₀ v₁ e₀ e₁ e₂ e₃ := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [f2_eval_polyD, f2_vec y, hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hqD := hqP ▸ hq
  have hcD := hqP ▸ hc
  -- The common nonzero factors of the two crosses.
  set U : MvPolynomial (Fin 4) K := C u₀ + C u₁ * X 1 with hU
  set V : MvPolynomial (Fin 4) K := C v₀ + C v₁ * X 3 with hV
  set Q : MvPolynomial (Fin 4) K := C ν * X 1 * X 3 + C κ * X 0 * U * V +
    X 0 * (C e₀ + C e₁ * X 1 + C e₂ * X 3 + C e₃ * X 1 * X 3) with hQ
  have hUne : U ≠ 0 := f2_ne_of_eval 0 (by simpa [hU] using hu)
  have hVne : V ≠ 0 := f2_ne_of_eval 0 (by simpa [hV] using hv₀)
  have hcst : (C (κ ^ 3 * ν * u₀ * v₀) : MvPolynomial (Fin 4) K) ≠ 0 :=
    f2_ne_of_eval 0 (by simp [hκ, hν, hu, hv₀])
  have hX0 : (X 0 : MvPolynomial (Fin 4) K) ^ 3 ≠ 0 := pow_ne_zero 3 (X_ne_zero 0)
  -- BC cross: `u₀ (e₀ - κ u₁ v₀) = 0` and `u₀ e₁ = κ u₁² v₀`.
  have hGB : C v₀ * Q - C ((v₀ + v₁) * κ) * X 0 * U * V ≠ 0 :=
    f2_ne_of_eval ![0, 1, 0, 1] (by simp [hQ, hU, hV, hν, hv₀])
  obtain ⟨rB₀, rB₁⟩ := f2_lin_zero_of_prod (r₀ := u₀ * (e₀ - κ * u₁ * v₀))
    (r₁ := u₀ * e₁ - κ * u₁ ^ 2 * v₀) 1
    (F := C (κ ^ 3 * ν * u₀ * v₀) * X 0 ^ 3 * X 1 * U * V *
      (C v₀ * Q - C ((v₀ + v₁) * κ) * X 0 * U * V))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcst hX0) (X_ne_zero 1))
      hUne) hVne) hGB) fun p ↦ by
      have h := f2_D_BC hqD hcD (p 0) (p 1) (p 3)
      simp only [hQ, hU, hV, map_mul, map_add, map_sub, map_pow, eval_C, eval_X]
      linear_combination h
  -- AC cross: `v₀ (e₀ - κ u₀ v₁) = 0` and `v₀ e₂ = κ u₀ v₁²`.
  have hGA : C u₀ * Q - C ((u₀ + u₁) * κ) * X 0 * U * V ≠ 0 :=
    f2_ne_of_eval ![0, 1, 0, 1] (by simp [hQ, hU, hV, hν, hu])
  obtain ⟨rA₀, rA₁⟩ := f2_lin_zero_of_prod (r₀ := v₀ * (e₀ - κ * u₀ * v₁))
    (r₁ := v₀ * e₂ - κ * u₀ * v₁ ^ 2) 3
    (F := C (κ ^ 3 * ν * u₀ * v₀) * X 0 ^ 3 * X 3 * U * V *
      (C u₀ * Q - C ((u₀ + u₁) * κ) * X 0 * U * V))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcst hX0) (X_ne_zero 3))
      hUne) hVne) hGA) fun p ↦ by
      have h := f2_D_AC hqD hcD (p 0) (p 1) (p 3)
      simp only [hQ, hU, hV, map_mul, map_add, map_sub, map_pow, eval_C, eval_X]
      linear_combination h
  -- Normalise the parameters: `u₁ = τ u₀`, `v₁ = τ v₀`, `e₀ = κ' τ`, `e₁ = e₂ = κ' τ²`.
  clear_value U V Q
  clear hGA hGB hqD hcD
  obtain ⟨τ, rfl⟩ : ∃ τ, u₁ = τ * u₀ := ⟨u₁ / u₀, by field_simp⟩
  have he₀ : e₀ = κ * τ * u₀ * v₀ :=
    (mul_eq_zero.1 rB₀).resolve_left hu |> fun h ↦ by linear_combination h
  subst he₀
  have hv₁ : v₁ = τ * v₀ := by
    have : v₀ * (u₀ * (κ * (τ * v₀ - v₁))) = 0 := by linear_combination rA₀
    have h' := ((mul_eq_zero.1 this).resolve_left hv₀)
    have h'' := (mul_eq_zero.1 h').resolve_left hu
    have h''' := (mul_eq_zero.1 h'').resolve_left hκ
    linear_combination -h'''
  subst hv₁
  have he₁ : e₁ = κ * τ ^ 2 * u₀ * v₀ := by
    have : u₀ * (e₁ - κ * τ ^ 2 * u₀ * v₀) = 0 := by linear_combination rB₁
    linear_combination (mul_eq_zero.1 this).resolve_left hu
  have he₂ : e₂ = κ * τ ^ 2 * u₀ * v₀ := by
    have : v₀ * (e₂ - κ * τ ^ 2 * u₀ * v₀) = 0 := by linear_combination rA₁
    linear_combination (mul_eq_zero.1 this).resolve_left hv₀
  subst he₁ he₂
  -- The pullback `y ↦ y/(1 - τy)` is the excluded family `N0`.
  have hdet : (1 : K) * 1 - 0 * (-τ) ≠ 0 := by simp
  have hc' := (single_mobPull4_consistent_iff_of_det hq hirr hv hdet).2 hc
  have hp : mobPull4 q 1 0 (-τ) 1 = C (κ * u₀ * v₀) * X 0 + X 1 * X 2 * X 3 *
      (C ν + C (e₃ - ν * τ - κ * u₀ * v₀ * τ ^ 3) * X 0) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (C (-τ) * X 0 + 1) *
      (C (-τ) * X 1 + 1) * (C (-τ) * X 2 + 1) * (C (-τ) * X 3 + 1))
      (f2_ne_of_eval 0 (by simp)) fun y hy ↦ ?_
    simp only [map_mul, map_add, map_one, eval_C, eval_X] at hy
    have h0 : -τ * y 0 + 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hy))
    have h1 : -τ * y 1 + 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hy))
    have h2 : -τ * y 2 + 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have h3 : -τ * y 3 + 1 ≠ 0 := right_ne_zero_of_mul hy
    have hy' : ∀ i, -τ * y i + 1 ≠ 0 := fun i ↦ by fin_cases i <;> assumption
    rw [map_sub, eval_mobPull4_of_ne hq hy', Fin.prod_univ_four]
    rw [f2_vec (fun i ↦ mobMap 1 0 (-τ) 1 (y i)), hs]
    simp only [mobMap, map_add, map_mul, eval_C, eval_X, map_sub, one_mul, add_zero]
    have h0' : -(τ * y 0) + 1 ≠ 0 := by rwa [← neg_mul]
    have h1' : -(τ * y 1) + 1 ≠ 0 := by rwa [← neg_mul]
    have h2' : -(τ * y 2) + 1 ≠ 0 := by rwa [← neg_mul]
    have h3' : -(τ * y 3) + 1 ≠ 0 := by rwa [← neg_mul]
    field_simp
    ring
  rw [hp] at hc'
  exact not_single_consistent_N0 hν (mul_ne_zero (mul_ne_zero hκ hu) hv₀) hc'

/-! ## Leaf C up to a Möbius map fixing `0`, and its mirror -/

/-- **Leaf C, `u₀ = m₀ = 0`** (characteristic `0`): a multi-affine irreducible `q` with all four
variables and consistent single system with
`q(a,b,c,d) = ν(l₀ + l₁b)cd + κab(v₀ + v₁c) + ad(e₀ + e₁b + e₂c + e₃bc)`, `ν, κ ≠ 0`, and a
placement `(μ₀, μ₁) ≠ 0` on the slice `c = 0`, is a leaf. Project-local (S3.N2-CAC (f),
case II); concerns this displayed family only. -/
theorem cacLeaf_caseII_u0m0 [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν κ l₀ l₁ v₀ v₁ e₀ e₁ e₂ e₃ : K} (hν : ν ≠ 0)
    (hκ : κ ≠ 0)
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * (l₀ + l₁ * b) * c * d +
      κ * a * b * (v₀ + v₁ * c) + a * d * (e₀ + e₁ * b + e₂ * c + e₃ * b * c))
    (hP : ∃ μ₀ μ₁ : K, (μ₀ ≠ 0 ∨ μ₁ ≠ 0) ∧
      ∀ a b : K, μ₀ * eval ![a, b, 0, 0] q + μ₁ * q4Slope q a b 0 = 0) : CACLeaf q := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hV : v₀ ≠ 0 ∨ v₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    refine false_of_slice3_zero hq hirr hv (t := 0) fun a b c ↦ ?_
    rw [hs, h0.1, h0.2]
    ring
  obtain ⟨μ₀, μ₁, hμ, hP⟩ := hP
  have p10 := hP 1 0
  have p11 := hP 1 1
  simp only [q4Slope, hs] at p10 p11
  by_cases hμ₁ : μ₁ = 0
  · -- The affine leaf.
    subst hμ₁
    have hμ₀ : μ₀ ≠ 0 := hμ.resolve_right (not_not.2 rfl)
    have hv₀ : v₀ = 0 := by
      have : (μ₀ * κ) * v₀ = 0 := by linear_combination p11
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hμ₀ hκ)
    subst hv₀
    have hv₁ : v₁ ≠ 0 := hV.resolve_left (not_not.2 rfl)
    exact cacLeaf_of_mono_slice0 hq hc (mul_ne_zero hκ hv₁) fun a b c ↦ by rw [hs]; ring
  have he₀ : e₀ = 0 := by
    have : μ₁ * e₀ = 0 := by linear_combination p10
    exact (mul_eq_zero.1 this).resolve_left hμ₁
  subst he₀
  by_cases he₁ : e₁ = 0
  · -- Leaf C directly.
    subst he₁
    exact cacLeaf_caseII_zero_inf hq hirr hv hc hν hκ (l₀ := l₀) (l₁ := l₁) (e₀ := e₂)
      (e₁ := e₃) (n₀ := v₀) (n₁ := v₁) fun a b c d ↦ by rw [hs]; ring
  -- Leaf C after the pullback `y ↦ s y/(y + 1)`, `s = -κ v₀/e₁`.
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    subst h0
    have : μ₁ * e₁ = 0 := by linear_combination p11
    exact (mul_eq_zero.1 this).elim hμ₁ he₁
  obtain ⟨s, rfl⟩ : ∃ s, v₀ = -(e₁ * s) / κ := ⟨-(κ * v₀) / e₁, by field_simp⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hv₀
  have hdet : s * 1 - 0 * 1 ≠ 0 := by simpa using hs0
  obtain ⟨hirr', hv'⟩ := irreducible_mobPull4_of_det hq hirr hv hdet
  have hc' := (single_mobPull4_consistent_iff_of_det hq hirr hv hdet).2 hc
  have hp : mobPull4 q s 0 1 1 = f2PolyC (ν * s ^ 2) l₀ (l₀ + l₁ * s)
      (s ^ 2 * (ν * l₀ + e₂ * s))
      (s ^ 2 * (ν * (l₀ + l₁ * s) + κ * (-(e₁ * s) / κ + v₁ * s) + e₁ * s + e₂ * s +
        e₃ * s ^ 2)) (κ * s ^ 2) (-(e₁ * s) / κ) (-(e₁ * s) / κ + v₁ * s) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (X 0 + 1) * (X 1 + 1) * (X 2 + 1) *
      (X 3 + 1)) (f2_ne_of_eval 0 (by simp)) fun y hy ↦ ?_
    simp only [map_mul, map_add, map_one, eval_X] at hy
    have h0 : y 0 + 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have h1 : y 1 + 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have h2 : y 2 + 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have h3 : y 3 + 1 ≠ 0 := right_ne_zero_of_mul hy
    have hy' : ∀ i, 1 * y i + 1 ≠ 0 := fun i ↦ by
      rw [one_mul]
      fin_cases i <;> assumption
    rw [map_sub, eval_mobPull4_of_ne hq hy', Fin.prod_univ_four]
    rw [f2_vec (fun i ↦ mobMap s 0 1 1 (y i)), hs, f2_eval_polyC]
    simp only [mobMap, one_mul, add_zero]
    field_simp
    ring
  have hL := cacLeaf_caseII_zero_inf (mobPull4_degreeOf_le q _ _ _ _) hirr' hv' hc'
    (mul_ne_zero hν (pow_ne_zero 2 hs0)) (mul_ne_zero hκ (pow_ne_zero 2 hs0))
    (l₀ := l₀) (l₁ := l₀ + l₁ * s) (e₀ := s ^ 2 * (ν * l₀ + e₂ * s))
    (e₁ := s ^ 2 * (ν * (l₀ + l₁ * s) + κ * (-(e₁ * s) / κ + v₁ * s) + e₁ * s + e₂ * s +
      e₃ * s ^ 2)) (n₀ := -(e₁ * s) / κ) (n₁ := -(e₁ * s) / κ + v₁ * s)
    fun a b c d ↦ by
      rw [hp, f2_eval_polyC]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact cacLeaf_of_mobPull4 hq hdet hL

/-- **Leaf D, `l₀ = v₀ = 0`** (characteristic `0`): the mirror of `cacLeaf_caseII_u0m0` under the
slot swap `b ↔ c`, for `q(a,b,c,d) = ν(m₀ + m₁c)bd + κac(u₀ + u₁b) + ad(e₀ + e₁b + e₂c + e₃bc)`
with a placement on the slice `b = 0`. Project-local (S3.N2-CAC (f), case II); concerns this
displayed family only. -/
theorem cacLeaf_caseII_l0v0 [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν κ m₀ m₁ u₀ u₁ e₀ e₁ e₂ e₃ : K} (hν : ν ≠ 0)
    (hκ : κ ≠ 0)
    (hs : ∀ a b c d : K, eval ![a, b, c, d] q = ν * (m₀ + m₁ * c) * b * d +
      κ * a * c * (u₀ + u₁ * b) + a * d * (e₀ + e₁ * b + e₂ * c + e₃ * b * c))
    (hP : ∃ μ₀ μ₁ : K, (μ₀ ≠ 0 ∨ μ₁ ≠ 0) ∧
      ∀ a c : K, μ₀ * eval ![a, 0, c, 0] q + μ₁ * q4Slope q a 0 c = 0) : CACLeaf q := by
  obtain ⟨μ₀, μ₁, hμ, hP⟩ := hP
  refine cacLeaf_of_quadSwap12 hq (cacLeaf_caseII_u0m0 (degreeOf_quadSwap12 hq)
    (irreducible_quadSwap12 hirr) (mem_vars_quadSwap12 hv) ((single_swap12_consistent_iff q).2 hc)
    hν hκ (l₀ := m₀) (l₁ := m₁) (v₀ := u₀) (v₁ := u₁) (e₀ := e₀) (e₁ := e₂) (e₂ := e₁) (e₃ := e₃)
    (fun a b c d ↦ by rw [eval_quadSwap12, hs]; ring) ⟨μ₀, μ₁, hμ, fun a b ↦ ?_⟩)
  have e := hP a b
  simpa only [q4Slope, eval_quadSwap12] using e

end

end IntegrableSystems.CubeType
