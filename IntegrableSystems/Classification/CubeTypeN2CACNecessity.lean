module

public import IntegrableSystems.Classification.CubeTypeN2CACFullSplit
public import IntegrableSystems.Classification.CubeTypeN2CACFullSplitII
public import IntegrableSystems.Classification.CubeTypeN2CACNondegEmpty

/-!
# S3.N2-CAC (f): necessity on the ¬NondegIn branch — assembly

Blueprint chapter `Classification_CubeTypeN2CACNecessity`.

* `root_placement_of_affine_pencil` (any field): the root-placement lemma in an affine pencil.
* `cacLeaf_of_fullSplit` (characteristic `0`): a fully split slice `q(0, b, c, d) = L(b) M(c) N(d)`
  of a consistent, irreducible, full-support multi-affine `q` gives `CACLeaf q`.
* `cacLeaf_of_not_nondegIn` (algebraically closed, characteristic `0`): necessity on the
  ¬NondegIn branch (four slice shapes; nonzero cofactor determinant is excluded by X2/T1, zero
  determinant gives a fully split slice, translated to `a = 0`).
* `single_consistent_iff_cacLeaf` (algebraically closed, characteristic `0`): the single-`q` CAC
  classification — consistent iff a common Möbius image of a listed normal form.

Scope: single-`q` CAC classification only (one `q` on all six faces, common Möbius group, `K`
algebraically closed of characteristic `0`, irreducible multi-affine `q` with all four
variables); not N2, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The root-placement lemma -/

/-- A nonzero affine form takes a nonzero value at `0` or `1`. -/
private theorem nc_affine_ne {u₀ u₁ : K} (h : u₀ ≠ 0 ∨ u₁ ≠ 0) : ∃ b : K, u₀ + u₁ * b ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have h0 := hc 0
  have h1 := hc 1
  rcases h with h | h
  · exact h (by linear_combination h0)
  · exact h (by linear_combination h1 - h0)

/-- **Root placement in an affine pencil** (any field): if
`s (ν l₀ (m₀ + m₁ c) + a A(c)) + n a κ u₀ (v₀ + v₁ c) = 0` for all `a, c`, with `ν, κ ≠ 0` and
nonzero `(m₀, m₁)`, `(v₀, v₁)`, `(s, n)`, then `u₀ = 0`, or `l₀ = 0` and `A` is a multiple of
`v₀ + v₁ c`. Project-local (S3.N2-CAC fully split placements). -/
theorem root_placement_of_affine_pencil {ν κ l₀ m₀ m₁ u₀ v₀ v₁ s n : K} {A : K → K}
    (hν : ν ≠ 0) (hκ : κ ≠ 0) (hM : m₀ ≠ 0 ∨ m₁ ≠ 0) (hV : v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hsn : s ≠ 0 ∨ n ≠ 0)
    (h : ∀ a c : K, s * (ν * l₀ * (m₀ + m₁ * c) + a * A c) +
      n * a * (κ * u₀ * (v₀ + v₁ * c)) = 0) :
    u₀ = 0 ∨ (l₀ = 0 ∧ ∃ ρ : K, ∀ c : K, A c = ρ * (v₀ + v₁ * c)) := by
  by_cases hu : u₀ = 0
  · exact Or.inl hu
  right
  obtain ⟨h1, h2⟩ := root_coeffs_of_affine_pencil (D := fun c ↦ κ * u₀ * (v₀ + v₁ * c)) hν hM h
  obtain ⟨c₀, hc₀⟩ := nc_affine_ne hV
  have hs : s ≠ 0 := by
    intro hs0
    have hn : n ≠ 0 := hsn.resolve_left (not_not.2 hs0)
    have e := h2 c₀
    simp only [hs0, zero_mul, zero_add] at e
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn hκ) hu) hc₀ (by linear_combination e)
  refine ⟨(mul_eq_zero.1 h1).resolve_left hs, -(n * κ * u₀) / s, fun c ↦ ?_⟩
  have e := h2 c
  field_simp
  linear_combination e

/-! ## Fully split slices -/

/-- **Case II** (`d`-root at `0`): `q(0, b, c, d) = ν L(b) M(c) d` gives a leaf. -/
private theorem nc_cacLeaf_caseII [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν l₀ l₁ m₀ m₁ : K} (hν : ν ≠ 0)
    (hl : l₀ ≠ 0 ∨ l₁ ≠ 0) (hm : m₀ ≠ 0 ∨ m₁ ≠ 0)
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c) * d) :
    CACLeaf q := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨u₀, u₁, v₀, v₁, hU, hV, hQ⟩ := opposite_slice_split_of_zero_plane hq hirr hv hc
    (d₀ := 0) fun b c ↦ by rw [hs]; ring
  have hQ' : ∀ a b c : K, eval ![a, b, c, 0] q = 1 * a * (u₀ + u₁ * b) * (v₀ + v₁ * c) :=
    fun a b c ↦ by rw [hQ]; ring
  obtain ⟨e₀, e₁, e₂, e₃, hE⟩ := exists_eval_fullSplit_II hq hs hQ'
  obtain ⟨μ₀, μ₁, hμ, hP1⟩ := constRoot_slot1_of_fullSplit_II hq hirr hv hc hν one_ne_zero hl hm
    hU hV hs hQ'
  obtain ⟨μ₀', μ₁', hμ', hP2⟩ := constRoot_slot2_of_fullSplit_II hq hirr hv hc hν one_ne_zero hl
    hm hU hV hs hQ'
  have r1 := root_placement_of_affine_pencil (s := μ₁) (n := μ₀) (A := fun c ↦ e₀ + e₂ * c)
    (ν := ν) (κ := 1) (l₀ := l₀) (m₀ := m₀) (m₁ := m₁) (u₀ := u₀) (v₀ := v₀) (v₁ := v₁)
    hν one_ne_zero hm hV hμ.symm fun a c ↦ by
      have e := hP1 a c
      simp only [q4Slope, hE] at e
      linear_combination e
  have r2 := root_placement_of_affine_pencil (s := μ₁') (n := μ₀') (A := fun b ↦ e₀ + e₁ * b)
    (ν := ν) (κ := 1) (l₀ := m₀) (m₀ := l₀) (m₁ := l₁) (u₀ := v₀) (v₀ := u₀) (v₁ := u₁)
    hν one_ne_zero hl hU hμ'.symm fun a b ↦ by
      have e := hP2 a b
      simp only [q4Slope, hE] at e
      linear_combination e
  by_cases hu₀ : u₀ = 0 <;> by_cases hv₀ : v₀ = 0
  · -- `u₀ = v₀ = 0`: the affine leaf.
    subst hu₀ hv₀
    have hu₁ : u₁ ≠ 0 := hU.resolve_left (not_not.2 rfl)
    have hv₁ : v₁ ≠ 0 := hV.resolve_left (not_not.2 rfl)
    exact cacLeaf_of_mono_slice0 hq hc (mul_ne_zero hu₁ hv₁) fun a b c ↦ by rw [hQ]; ring
  · -- `u₀ = 0`, `v₀ ≠ 0`: `m₀ = 0`, leaf C.
    subst hu₀
    obtain ⟨hm₀, -⟩ := r2.resolve_left hv₀
    subst hm₀
    have hm₁ : m₁ ≠ 0 := hm.resolve_left (not_not.2 rfl)
    have hu₁ : u₁ ≠ 0 := hU.resolve_left (not_not.2 rfl)
    exact cacLeaf_caseII_u0m0 hq hirr hv hc (mul_ne_zero hν hm₁) hu₁ (l₀ := l₀) (l₁ := l₁)
      (v₀ := v₀) (v₁ := v₁) (e₀ := e₀) (e₁ := e₁)
      (e₂ := e₂) (e₃ := e₃) (fun a b c d ↦ by rw [hE]; ring) ⟨μ₀', μ₁', hμ', hP2⟩
  · -- `u₀ ≠ 0`, `v₀ = 0`: `l₀ = 0`, leaf D.
    subst hv₀
    obtain ⟨hl₀, -⟩ := r1.resolve_left hu₀
    subst hl₀
    have hl₁ : l₁ ≠ 0 := hl.resolve_left (not_not.2 rfl)
    have hv₁ : v₁ ≠ 0 := hV.resolve_left (not_not.2 rfl)
    exact cacLeaf_caseII_l0v0 hq hirr hv hc (mul_ne_zero hν hl₁) hv₁ (m₀ := m₀) (m₁ := m₁)
      (u₀ := u₀) (u₁ := u₁) (e₀ := e₀) (e₁ := e₁)
      (e₂ := e₂) (e₃ := e₃) (fun a b c d ↦ by rw [hE]; ring) ⟨μ₀, μ₁, hμ, hP1⟩
  · -- `u₀ v₀ ≠ 0`: `l₀ = m₀ = 0`, empty.
    obtain ⟨hl₀, -⟩ := r1.resolve_left hu₀
    obtain ⟨hm₀, -⟩ := r2.resolve_left hv₀
    subst hl₀ hm₀
    have hl₁ : l₁ ≠ 0 := hl.resolve_left (not_not.2 rfl)
    have hm₁ : m₁ ≠ 0 := hm.resolve_left (not_not.2 rfl)
    exact absurd hc (not_single_consistent_caseII_l0m0 hq hirr hv
      (mul_ne_zero (mul_ne_zero hν hl₁) hm₁) one_ne_zero hu₀ hv₀ (u₁ := u₁) (v₁ := v₁)
      (e₀ := e₀) (e₁ := e₁)
      (e₂ := e₂) (e₃ := e₃) fun a b c d ↦ by rw [hE]; ring)

/-- **Case I** (`d`-root at `∞`): `q(0, b, c, d) = ν L(b) M(c)` gives a leaf. -/
private theorem nc_cacLeaf_caseI [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {ν l₀ l₁ m₀ m₁ : K} (hν : ν ≠ 0)
    (hl : l₀ ≠ 0 ∨ l₁ ≠ 0) (hm : m₀ ≠ 0 ∨ m₁ ≠ 0)
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = ν * (l₀ + l₁ * b) * (m₀ + m₁ * c)) :
    CACLeaf q := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨u₀, u₁, v₀, v₁, hU, hV, hQ⟩ := opposite_slope_split_of_const_slice hq hirr hv hc
    fun b c ↦ by rw [q4Slope, hs, hs]; ring
  have hQ' : ∀ a b c : K, q4Slope q a b c = 1 * a * (u₀ + u₁ * b) * (v₀ + v₁ * c) :=
    fun a b c ↦ by rw [hQ]; ring
  obtain ⟨e₀, e₁, e₂, e₃, hE⟩ := exists_eval_fullSplit_I hq hs hQ'
  obtain ⟨μ₀, μ₁, hμ, hP1⟩ := constRoot_slot1_of_fullSplit_I hq hirr hv hc hν one_ne_zero hl hm
    hU hV hs hQ'
  obtain ⟨μ₀', μ₁', hμ', hP2⟩ := constRoot_slot2_of_fullSplit_I hq hirr hv hc hν one_ne_zero hl
    hm hU hV hs hQ'
  have r1 := root_placement_of_affine_pencil (s := μ₀) (n := μ₁) (A := fun c ↦ e₀ + e₂ * c)
    (ν := ν) (κ := 1) (l₀ := l₀) (m₀ := m₀) (m₁ := m₁) (u₀ := u₀) (v₀ := v₀) (v₁ := v₁)
    hν one_ne_zero hm hV hμ fun a c ↦ by
      have e := hP1 a c
      simp only [hQ', hE] at e
      linear_combination e
  have r2 := root_placement_of_affine_pencil (s := μ₀') (n := μ₁') (A := fun b ↦ e₀ + e₁ * b)
    (ν := ν) (κ := 1) (l₀ := m₀) (m₀ := l₀) (m₁ := l₁) (u₀ := v₀) (v₀ := u₀) (v₁ := u₁)
    hν one_ne_zero hl hU hμ' fun a b ↦ by
      have e := hP2 a b
      simp only [hQ', hE] at e
      linear_combination e
  by_cases hu₀ : u₀ = 0 <;> by_cases hv₀ : v₀ = 0
  · -- `u₀ = v₀ = 0`: both roots at `∞`, leaf B.
    subst hu₀ hv₀
    have hu₁ : u₁ ≠ 0 := hU.resolve_left (not_not.2 rfl)
    have hv₁ : v₁ ≠ 0 := hV.resolve_left (not_not.2 rfl)
    exact cacLeaf_caseI_inf_inf hq hirr hv hc hν (mul_ne_zero hu₁ hv₁) hl hm (e₀ := e₀)
      (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) fun a b c d ↦ by rw [hE]; ring
  · -- `u₀ = 0`, `v₀ ≠ 0`: `m₀ = 0`, `e₀ = 0`, empty.
    subst hu₀
    obtain ⟨hm₀, ρ, hρ⟩ := r2.resolve_left hv₀
    subst hm₀
    have he₀ : e₀ = 0 := by simpa using hρ 0
    subst he₀
    have hm₁ : m₁ ≠ 0 := hm.resolve_left (not_not.2 rfl)
    have hu₁ : u₁ ≠ 0 := hU.resolve_left (not_not.2 rfl)
    exact absurd hc (not_single_consistent_caseI_inf_fin hq hirr hv (mul_ne_zero hν hm₁) hu₁
      hl hV (e₁ := e₂) (e₂ := e₁) (e₃ := e₃) fun a b c d ↦ by rw [hE]; ring)
  · -- `u₀ ≠ 0`, `v₀ = 0`: `l₀ = 0`, `e₀ = 0`, empty.
    subst hv₀
    obtain ⟨hl₀, ρ, hρ⟩ := r1.resolve_left hu₀
    subst hl₀
    have he₀ : e₀ = 0 := by simpa using hρ 0
    subst he₀
    have hl₁ : l₁ ≠ 0 := hl.resolve_left (not_not.2 rfl)
    have hv₁ : v₁ ≠ 0 := hV.resolve_left (not_not.2 rfl)
    exact absurd hc (not_single_consistent_caseI_fin_inf hq hirr hv (mul_ne_zero hν hl₁) hv₁
      hm hU (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) fun a b c d ↦ by rw [hE]; ring)
  · -- `u₀ v₀ ≠ 0`: `l₀ = m₀ = 0`, leaf A.
    obtain ⟨hl₀, -⟩ := r1.resolve_left hu₀
    obtain ⟨hm₀, -⟩ := r2.resolve_left hv₀
    subst hl₀ hm₀
    have hl₁ : l₁ ≠ 0 := hl.resolve_left (not_not.2 rfl)
    have hm₁ : m₁ ≠ 0 := hm.resolve_left (not_not.2 rfl)
    exact cacLeaf_of_slice0_bc hq hirr hv hc (mul_ne_zero (mul_ne_zero hν hl₁) hm₁)
      fun b c d ↦ by rw [hs]; ring

/-- **Fully split slices give leaves** (characteristic `0`): for a consistent, irreducible,
multi-affine `q` with all four variables and `q(0, b, c, d) = L(b) M(c) N(d)` with three nonzero
affine factors, `q` is a CAC leaf. Project-local (S3.N2-CAC (f), the fully split node);
single-`q` CAC only, not N2/O2/BHCC. -/
theorem cacLeaf_of_fullSplit [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {l₀ l₁ m₀ m₁ n₀ n₁ : K} (hl : l₀ ≠ 0 ∨ l₁ ≠ 0)
    (hm : m₀ ≠ 0 ∨ m₁ ≠ 0) (hn : n₀ ≠ 0 ∨ n₁ ≠ 0)
    (hs : ∀ b c d : K, eval ![0, b, c, d] q = (l₀ + l₁ * b) * (m₀ + m₁ * c) * (n₀ + n₁ * d)) :
    CACLeaf q := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_cases hn₀ : n₀ = 0
  · subst hn₀
    have hn₁ : n₁ ≠ 0 := hn.resolve_left (not_not.2 rfl)
    exact nc_cacLeaf_caseII hq hirr hv hc hn₁ hl hm fun b c d ↦ by rw [hs]; ring
  · set w := -n₁ / n₀ with hw
    have hdet : (1 : K) * 1 - 0 * w ≠ 0 := by simp
    obtain ⟨hirr', hv'⟩ := irreducible_mobPull4_of_det hq hirr hv hdet
    have hc' := (single_mobPull4_consistent_iff_of_det hq hirr hv hdet).2 hc
    have h11 : (1 : K) * 1 ≠ 0 := by simp
    refine cacLeaf_of_mobPull4 hq hdet (nc_cacLeaf_caseI (mobPull4_degreeOf_le q _ _ _ _)
      hirr' hv' hc' hn₀ (fullSplit_factor_ne_zero (w := w) hl h11)
      (fullSplit_factor_ne_zero (w := w) hm h11)
      fun b c d ↦ ?_)
    rw [fullSplit_mobPull4_fix0 hq hs]
    have e : n₀ * w + n₁ * 1 = 0 := by rw [hw]; field_simp; ring
    rw [e]
    ring

/-! ## Necessity on the ¬NondegIn branch -/

/-- **A vanishing slice in any slot is impossible** (infinite `K`): `false_of_slice3_zero` for
`q` renamed along `Equiv.swap j 3` (copied from `FullSplit`). -/
private theorem nc_false_of_slice_zero [Infinite K] {q : MvPolynomial (Fin 4) K}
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

/-- The base slice `q(a₀, ·, ·, ·)` does not vanish identically (infinite `K`). -/
private theorem nc_slice0_false [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) {a₀ : K}
    (h : ∀ b c d : K, eval ![a₀, b, c, d] q = 0) : False :=
  nc_false_of_slice_zero hq hirr hv 0 (t := a₀) fun y hy ↦ by
    rw [show y = ![y 0, y 1, y 2, y 3] by funext i; fin_cases i <;> rfl, hy]
    exact h _ _ _

/-- **Translation of a fully split slice to `a₀ = 0`** (characteristic `0`): a fully split slice
at any base value `a₀` gives a leaf (the factors are automatically nonzero). -/
private theorem nc_cacLeaf_of_fullSplit_at [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent) {a₀ l₀ l₁ m₀ m₁ n₀ n₁ : K}
    (hs : ∀ b c d : K, eval ![a₀, b, c, d] q = (l₀ + l₁ * b) * (m₀ + m₁ * c) * (n₀ + n₁ * d)) :
    CACLeaf q := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hne : ∀ {r₀ r₁ : K}, (r₀ ≠ 0 ∨ r₁ ≠ 0) → (r₀ + r₁ * a₀ ≠ 0 ∨ r₁ ≠ 0) := by
    intro r₀ r₁ h
    by_cases h₁ : r₁ = 0
    · subst h₁
      exact Or.inl (by simpa using h.resolve_right (not_not.2 rfl))
    · exact Or.inr h₁
  have hl : l₀ ≠ 0 ∨ l₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact nc_slice0_false hq hirr hv fun b c d ↦ by rw [hs, h0.1, h0.2]; ring
  have hm : m₀ ≠ 0 ∨ m₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact nc_slice0_false hq hirr hv fun b c d ↦ by rw [hs, h0.1, h0.2]; ring
  have hn : n₀ ≠ 0 ∨ n₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact nc_slice0_false hq hirr hv fun b c d ↦ by rw [hs, h0.1, h0.2]; ring
  have hdet : (1 : K) * 1 - a₀ * 0 ≠ 0 := by simp
  obtain ⟨hirr', hv'⟩ := irreducible_mobPull4_of_det hq hirr hv hdet
  have hc' := (single_mobPull4_consistent_iff_of_det hq hirr hv hdet).2 hc
  refine cacLeaf_of_mobPull4 hq hdet (cacLeaf_of_fullSplit (mobPull4_degreeOf_le q _ _ _ _)
    hirr' hv' hc' (hne hl) (hne hm) (hne hn) fun b c d ↦ ?_)
  rw [eval_mobPull4_of_ne hq (fun i ↦ by simp)]
  have e : (fun i ↦ mobMap 1 a₀ 0 1 (![0, b, c, d] i)) = ![a₀, b + a₀, c + a₀, d + a₀] := by
    funext i
    fin_cases i <;> simp [mobMap, add_comm]
  rw [e, hs]
  simp
  ring

/-- **CAC necessity on the ¬NondegIn branch** (algebraically closed `K` of characteristic `0`):
a consistent, irreducible, multi-affine `q` with all four variables for which one of the four
nondegeneracy conditions on `q` or `quadReverse q` fails is a CAC leaf. Project-local (S3.N2-CAC
(f) assembly); single-`q` CAC only, not N2/O2/BHCC. -/
theorem cacLeaf_of_not_nondegIn [IsAlgClosed K] [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (hc : (BollSystem.single q).Consistent)
    (h : ¬ NondegIn (swapDetP q) 0 3 ∨ ¬ NondegIn (biquad03P q) 3 4 ∨
      ¬ NondegIn (swapDetP (quadReverse q)) 0 3 ∨ ¬ NondegIn (biquad03P (quadReverse q)) 3 4) :
    CACLeaf q := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨p, hp, hpirr, hpv, hpc, hleaf, a₀, ha⟩ :=
    exists_split_slice_of_not_nondegIn hq hirr hv hc h
  refine hleaf ?_
  have hL : ∀ {l₀ l₁ : K} {F : K → K → K → K}, (∀ b c d : K, eval ![a₀, b, c, d] p =
      (l₀ + l₁ * b) * F b c d) → l₀ ≠ 0 ∨ l₁ ≠ 0 := by
    intro l₀ l₁ F hs
    by_contra h0
    push Not at h0
    exact nc_slice0_false hp hpirr hpv fun b c d ↦ by rw [hs, h0.1, h0.2]; ring
  have hLc : ∀ {l₀ l₁ : K} {F : K → K → K → K}, (∀ b c d : K, eval ![a₀, b, c, d] p =
      (l₀ + l₁ * c) * F b c d) → l₀ ≠ 0 ∨ l₁ ≠ 0 := by
    intro l₀ l₁ F hs
    by_contra h0
    push Not at h0
    exact nc_slice0_false hp hpirr hpv fun b c d ↦ by rw [hs, h0.1, h0.2]; ring
  rcases ha with ha | ha
  · rcases slice_split_of_swapDet hp ha with
      ⟨l₀, l₁, m₀₀, m₀₁, m₁₀, m₁₁, hs⟩ | ⟨l₀₀, l₀₁, l₁₀, l₁₁, m₀, m₁, hs⟩
    · -- (S1) `L(b) (m₀₀ + m₀₁ c + (m₁₀ + m₁₁ c) d)`.
      by_cases hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ = 0
      · obtain ⟨u₀, u₁, v₀, v₁, hsp⟩ := bilin_split_of_det_zero hδ
        exact nc_cacLeaf_of_fullSplit_at hp hpirr hpv hpc (l₀ := l₀) (l₁ := l₁) (m₀ := u₀)
          (m₁ := u₁) (n₀ := v₀) (n₁ := v₁) fun b c d ↦ by rw [hs, hsp]; ring
      · exact (not_single_consistent_of_bSplit hp hpirr hpv hpc (hL hs) hδ hs).elim
    · -- (S2) `(l₀₀ + l₀₁ c + (l₁₀ + l₁₁ c) b) (m₀ + m₁ d)`.
      by_cases hδ : l₀₀ * l₁₁ - l₀₁ * l₁₀ = 0
      · obtain ⟨u₀, u₁, v₀, v₁, hsp⟩ := bilin_split_of_det_zero hδ
        exact nc_cacLeaf_of_fullSplit_at hp hpirr hpv hpc (l₀ := v₀) (l₁ := v₁) (m₀ := u₀)
          (m₁ := u₁) (n₀ := m₀) (n₁ := m₁) fun b c d ↦ by rw [hs, hsp]; ring
      · exfalso
        have hl' : l₀₀ * l₁₁ - l₁₀ * l₀₁ ≠ 0 := by
          rwa [mul_comm l₁₀ l₀₁]
        by_cases hm₁ : m₁ = 0
        · subst hm₁
          have hm₀ : m₀ ≠ 0 := by
            intro hm₀
            subst hm₀
            exact nc_slice0_false hp hpirr hpv fun b c d ↦ by rw [hs]; ring
          exact not_single_consistent_of_dSplit_inf hp hpirr hpv hpc hm₀ hl'
            (l₀ := l₀₀) (l₁ := l₁₀) (l₂ := l₀₁) (l₃ := l₁₁) fun b c d ↦ by rw [hs]; ring
        · refine not_single_consistent_of_dSplit hp hpirr hpv hpc (d₀ := -m₀ / m₁)
            (l₀ := m₁ * l₀₀) (l₁ := m₁ * l₁₀) (l₂ := m₁ * l₀₁) (l₃ := m₁ * l₁₁) ?_
            fun b c d ↦ by rw [hs]; field_simp; ring
          have e : m₁ * l₀₀ * (m₁ * l₁₁) - m₁ * l₁₀ * (m₁ * l₀₁) =
              m₁ ^ 2 * (l₀₀ * l₁₁ - l₁₀ * l₀₁) := by ring
          rw [e]
          exact mul_ne_zero (pow_ne_zero 2 hm₁) hl'
  · rcases slice_split_of_bcDet hp ha with
      ⟨l₀, l₁, m₀₀, m₀₁, m₁₀, m₁₁, hs⟩ | ⟨l₀, l₁, m₀₀, m₀₁, m₁₀, m₁₁, hs⟩
    · -- (S3) `L(b) (m₀₀ + m₀₁ d + (m₁₀ + m₁₁ d) c)`.
      by_cases hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ = 0
      · obtain ⟨u₀, u₁, v₀, v₁, hsp⟩ := bilin_split_of_det_zero hδ
        exact nc_cacLeaf_of_fullSplit_at hp hpirr hpv hpc (l₀ := l₀) (l₁ := l₁) (m₀ := v₀)
          (m₁ := v₁) (n₀ := u₀) (n₁ := u₁) fun b c d ↦ by rw [hs, hsp]; ring
      · have hδ' : m₀₀ * m₁₁ - m₁₀ * m₀₁ ≠ 0 := by rwa [mul_comm m₁₀ m₀₁]
        exact (not_single_consistent_of_bSplit hp hpirr hpv hpc (hL hs) hδ'
          (m₀₁ := m₁₀) (m₁₀ := m₀₁) fun b c d ↦ by rw [hs]; ring).elim
    · -- (S4) `L(c) (m₀₀ + m₀₁ d + (m₁₀ + m₁₁ d) b)`.
      by_cases hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ = 0
      · obtain ⟨u₀, u₁, v₀, v₁, hsp⟩ := bilin_split_of_det_zero hδ
        exact nc_cacLeaf_of_fullSplit_at hp hpirr hpv hpc (l₀ := v₀) (l₁ := v₁) (m₀ := l₀)
          (m₁ := l₁) (n₀ := u₀) (n₁ := u₁) fun b c d ↦ by rw [hs, hsp]; ring
      · have hδ' : m₀₀ * m₁₁ - m₁₀ * m₀₁ ≠ 0 := by rwa [mul_comm m₁₀ m₀₁]
        exact (not_single_consistent_of_cSplit hp hpirr hpv hpc (hLc hs) hδ'
          (m₀₁ := m₁₀) (m₁₀ := m₀₁) fun b c d ↦ by rw [hs]; ring).elim

/-- **Single-`q` CAC classification** (algebraically closed `K` of characteristic `0`): for an
irreducible multi-affine `q` with all four variables, the single system (one `q` on all six
faces) is consistent iff `q` is a common Möbius image of a listed normal form. Project-local
(S3.N2-CAC); this is single-`q` CAC with the common Möbius group only — not the N2 cover, not
O2, not BHCC. -/
theorem single_consistent_iff_cacLeaf [IsAlgClosed K] [CharZero K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) :
    (BollSystem.single q).Consistent ↔ CACLeaf q := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  refine ⟨fun hc ↦ ?_, single_consistent_of_cacLeaf hq hirr hv⟩
  by_cases h : ¬ NondegIn (swapDetP q) 0 3 ∨ ¬ NondegIn (biquad03P q) 3 4 ∨
      ¬ NondegIn (swapDetP (quadReverse q)) 0 3 ∨ ¬ NondegIn (biquad03P (quadReverse q)) 3 4
  · exact cacLeaf_of_not_nondegIn hq hirr hv hc h
  · push Not at h
    exact absurd hc (not_single_consistent_of_four_nondegIn hq h.1 h.2.1 h.2.2.1 h.2.2.2)

end

end IntegrableSystems.CubeType
