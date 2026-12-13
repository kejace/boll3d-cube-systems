module

public import IntegrableSystems.Classification.CubeTypeU0Top

/-!
# Separation of the degree-two `U₀` normal forms (polynomial half)

Blueprint chapter `Classification_CubeTypeU0Separate`.

* `slotPull`, `gdet`: the homogenized Möbius pullback in one slot of a multi-affine polynomial.
* `polyMA_slotPull`, `slotPull_slotPull_adj`, `slotPull_scalar`: the basic slot identities.
* `pairCoeff`, `pairRank`, `PairRankLE`: the two-slot flattening ranks.
* `pairRank_slotPull_le`, `pairRank_slotPull`, `pairRank_rename`: invariance under invertible
  slot maps and injective renamings.
* `pairRankLE_two_of_totalDegree_le_one`, `pairRankLE_three_u0MiwaPoly`,
  `not_pairRankLE_two_u0MiwaPoly`, `not_pairRankLE_three_u0EdgeQuad`: the values `2`, `3`, `4`.
* `MobStep`, `MobEquiv`, `MobEquiv.polyMA`, `MobEquiv.pairRankLE_iff`, `mobEquiv_C_mul`: the
  slot-and-permutation relation and its invariant.
* `not_mobEquiv_affine_miwa`, `not_mobEquiv_affine_edge`, `not_mobEquiv_miwa_edge`: pairwise
  separation of the three branch representatives.

Scope: an invariant of the orbit relation of `(GL₂)⁸ ⋊ S₈` on multi-affine polynomials in eight
variables and its values on the three degree-`≤ 2` branch representatives. Nothing here is a
classification of the (1a) strata modulo `G`, a statement in total degree `≥ 3`, N2/O2-complete, or
a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — slot actions and pair ranks -/

section Slot

/-- **Slot action**: `(c X_k + d) bsZ_k P + (a X_k + b) bsDiff_k P` for `g = (a, b, c, d)`; for
multi-affine `P` the homogenized pullback by `x_k ↦ (a x_k + b)/(c x_k + d)`. Project-local. -/
def slotPull (k : Fin 8) (g : K × K × K × K) (P : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K :=
  (C g.2.2.1 * X k + C g.2.2.2) * bsZ k P + (C g.1 * X k + C g.2.1) * bsDiff k P

/-- The determinant `a d - b c` of `g = (a, b, c, d)`. Project-local. -/
def gdet (g : K × K × K × K) : K := g.1 * g.2.2.2 - g.2.1 * g.2.2.1

private theorem us_nm_add {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p + q).vars := fun h ↦
  (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem us_nm_mul {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦
  (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

private theorem us_nm_C {k : Fin 8} (c : K) : k ∉ (C c : MvPolynomial (Fin 8) K).vars := by
  simp [vars_C]

private theorem us_nm_X {k w : Fin 8} (h : k ≠ w) : k ∉ (X w : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

private theorem us_nm_lin {i k : Fin 8} (h : i ≠ k) (c d : K) :
    i ∉ (C c * X k + C d : MvPolynomial (Fin 8) K).vars :=
  us_nm_add (us_nm_mul (us_nm_C c) (us_nm_X h)) (us_nm_C d)

private theorem us_aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
    (hc : j ∉ c.vars) (hd : i ∉ d.vars) (P : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) j d) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) j d)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c) P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X]
  by_cases hki : k = i
  · subst hki
    rw [update_of_ne hij, aeval_X, update_self, aeval_update_eq_self hc]
  · by_cases hkj : k = j
    · subst hkj
      rw [update_self, aeval_update_eq_self hd, update_of_ne hki, aeval_X, update_self]
    · rw [update_of_ne hkj, update_of_ne hki, aeval_X, aeval_X, update_of_ne hki,
        update_of_ne hkj]

private theorem us_bsZ_comm {i j : Fin 8} (hij : i ≠ j) (P : MvPolynomial (Fin 8) K) :
    bsZ i (bsZ j P) = bsZ j (bsZ i P) :=
  us_aeval_update_comm hij (by simp) (by simp) P

private theorem us_bsDiff_comm {i j : Fin 8} (hij : i ≠ j) (P : MvPolynomial (Fin 8) K) :
    bsDiff i (bsDiff j P) = bsDiff j (bsDiff i P) := by
  simp only [bsDiff, map_sub]
  rw [us_aeval_update_comm hij (c := 1) (d := 1) (by simp) (by simp),
    us_aeval_update_comm hij (c := 1) (d := 0) (by simp) (by simp),
    us_aeval_update_comm hij (c := 0) (d := 1) (by simp) (by simp),
    us_aeval_update_comm hij (c := 0) (d := 0) (by simp) (by simp)]
  abel

private theorem us_bsZ_add (i : Fin 8) (P Q : MvPolynomial (Fin 8) K) :
    bsZ i (P + Q) = bsZ i P + bsZ i Q := map_add _ _ _

private theorem us_bsZ_mul (i : Fin 8) (P Q : MvPolynomial (Fin 8) K) :
    bsZ i (P * Q) = bsZ i P * bsZ i Q := map_mul _ _ _

private theorem us_bsZ_C (i : Fin 8) (c : K) : bsZ i (C c : MvPolynomial (Fin 8) K) = C c := by
  simp [bsZ]

private theorem us_bsZ_X_ne {i k : Fin 8} (h : k ≠ i) : bsZ i (X k : MvPolynomial (Fin 8) K) = X k := by
  simp [bsZ, update_of_ne h]

private theorem us_bsDiff_add (i : Fin 8) (P Q : MvPolynomial (Fin 8) K) :
    bsDiff i (P + Q) = bsDiff i P + bsDiff i Q := by
  simp only [bsDiff, map_add]; ring

private theorem us_bsDiff_mul_left {i : Fin 8} {F : MvPolynomial (Fin 8) K} (hF : i ∉ F.vars)
    (G : MvPolynomial (Fin 8) K) : bsDiff i (F * G) = F * bsDiff i G := by
  simp only [bsDiff, map_mul, aeval_update_eq_self hF]; ring

private theorem us_bsZ_C_mul (i : Fin 8) (c : K) (F : MvPolynomial (Fin 8) K) :
    bsZ i (C c * F) = C c * bsZ i F := by
  rw [us_bsZ_mul, us_bsZ_C]

private theorem us_bsDiff_C_mul (i : Fin 8) (c : K) (F : MvPolynomial (Fin 8) K) :
    bsDiff i (C c * F) = C c * bsDiff i F :=
  us_bsDiff_mul_left (us_nm_C c) F

/-- `bsZ_k (F₀ + X_k F₁) = F₀` for `F₀, F₁` free of `X_k`. -/
private theorem us_bsZ_split {k : Fin 8} {F₀ : MvPolynomial (Fin 8) K} (h₀ : k ∉ F₀.vars)
    (F₁ : MvPolynomial (Fin 8) K) : bsZ k (F₀ + X k * F₁) = F₀ := by
  simp only [bsZ, map_add, map_mul, aeval_X, update_self, zero_mul, add_zero,
    aeval_update_eq_self h₀]

/-- `bsDiff_k (F₀ + X_k F₁) = F₁` for `F₀, F₁` free of `X_k`. -/
private theorem us_bsDiff_split {k : Fin 8} {F₀ F₁ : MvPolynomial (Fin 8) K} (h₀ : k ∉ F₀.vars)
    (h₁ : k ∉ F₁.vars) : bsDiff k (F₀ + X k * F₁) = F₁ := by
  simp only [bsDiff, map_add, map_mul, aeval_X, update_self, aeval_update_eq_self h₀,
    aeval_update_eq_self h₁]
  ring

private theorem us_slotPull_split (k : Fin 8) (g : K × K × K × K) (P : MvPolynomial (Fin 8) K) :
    slotPull k g P = (C g.2.2.2 * bsZ k P + C g.2.1 * bsDiff k P) +
      X k * (C g.2.2.1 * bsZ k P + C g.1 * bsDiff k P) := by
  rw [slotPull]; ring

private theorem us_nm_comb (k : Fin 8) (x y : K) (P : MvPolynomial (Fin 8) K) :
    k ∉ (C x * bsZ k P + C y * bsDiff k P).vars :=
  us_nm_add (us_nm_mul (us_nm_C x) (self_notMem_vars_bsZ k P))
    (us_nm_mul (us_nm_C y) (self_notMem_vars_bsDiff k P))

private theorem us_bsZ_slotPull (k : Fin 8) (g : K × K × K × K) (P : MvPolynomial (Fin 8) K) :
    bsZ k (slotPull k g P) = C g.2.2.2 * bsZ k P + C g.2.1 * bsDiff k P := by
  rw [us_slotPull_split]; exact us_bsZ_split (us_nm_comb k _ _ P) _

private theorem us_bsDiff_slotPull (k : Fin 8) (g : K × K × K × K) (P : MvPolynomial (Fin 8) K) :
    bsDiff k (slotPull k g P) = C g.2.2.1 * bsZ k P + C g.1 * bsDiff k P := by
  rw [us_slotPull_split]; exact us_bsDiff_split (us_nm_comb k _ _ P) (us_nm_comb k _ _ P)

private theorem us_bsZ_slotPull_ne {i k : Fin 8} (hik : i ≠ k) (g : K × K × K × K)
    (P : MvPolynomial (Fin 8) K) : bsZ i (slotPull k g P) = slotPull k g (bsZ i P) := by
  simp only [slotPull, us_bsZ_add, us_bsZ_mul, us_bsZ_C, us_bsZ_X_ne hik.symm]
  rw [us_bsZ_comm hik, ← bsDiff_bsZ_comm hik.symm]

private theorem us_bsDiff_slotPull_ne {i k : Fin 8} (hik : i ≠ k) (g : K × K × K × K)
    (P : MvPolynomial (Fin 8) K) : bsDiff i (slotPull k g P) = slotPull k g (bsDiff i P) := by
  simp only [slotPull, us_bsDiff_add, us_bsDiff_mul_left (us_nm_lin hik _ _)]
  rw [bsDiff_bsZ_comm hik, us_bsDiff_comm hik]

private theorem us_affIn_slotPull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (k j : Fin 8)
    (g : K × K × K × K) : AffIn j (slotPull k g P) := by
  by_cases hjk : j = k
  · subst hjk
    rw [us_slotPull_split]
    exact ⟨_, _, us_nm_comb j _ _ P, us_nm_comb j _ _ P, rfl⟩
  · have h0 : AffIn j (bsZ k P) := (affIn_of_polyMA hP j).bsZ hjk
    have h1 : AffIn j (bsDiff k P) := (affIn_of_polyMA hP j).bsDiff hjk
    rw [slotPull]
    exact (h0.mul_left (us_nm_lin hjk _ _)).add (h1.mul_left (us_nm_lin hjk _ _))

/-- **Slot actions keep multi-affinity.** Project-local. -/
theorem polyMA_slotPull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (k : Fin 8)
    (g : K × K × K × K) : PolyMA (slotPull k g P) :=
  fun j ↦ (us_affIn_slotPull hP k j g).degreeOf_le_one

/-- **Adjugate inversion** of a slot action: `slotPull_k(g*, slotPull_k(g, P)) = det g · P`.
Project-local. -/
theorem slotPull_slotPull_adj {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (k : Fin 8)
    (g : K × K × K × K) :
    slotPull k (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (slotPull k g P) = C (gdet g) * P := by
  rw [slotPull, us_bsZ_slotPull, us_bsDiff_slotPull]
  conv_rhs => rw [(affIn_of_polyMA hP k).eq_bsZ_add]
  simp only [gdet, map_sub, map_mul, map_neg]
  ring

/-- **Scalar slot action**: `slotPull_k((κ, 0, 0, κ), P) = κ P`. Project-local. -/
theorem slotPull_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (k : Fin 8) (κ : K) :
    slotPull k (κ, 0, 0, κ) P = C κ * P := by
  conv_rhs => rw [(affIn_of_polyMA hP k).eq_bsZ_add]
  simp only [slotPull, map_zero, zero_mul, zero_add, add_zero]
  ring

end Slot

section PairRank

/-- The four **pair coefficients** of `P` at slots `i, j`:
`P = Q_∅ + X_i Q_i + X_j Q_j + X_i X_j Q_{ij}`. Project-local. -/
def pairCoeff (i j : Fin 8) (P : MvPolynomial (Fin 8) K) : Fin 4 → MvPolynomial (Fin 8) K :=
  ![bsZ i (bsZ j P), bsDiff i (bsZ j P), bsZ i (bsDiff j P), bsDiff i (bsDiff j P)]

/-- The **pair rank**: the dimension of the span of the four pair coefficients (the flattening rank
along slots `{i, j}`). Project-local. -/
def pairRank (i j : Fin 8) (P : MvPolynomial (Fin 8) K) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range (pairCoeff i j P)))

/-- Every pair rank of `P` is at most `n`. Project-local. -/
def PairRankLE (n : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ i j : Fin 8, i ≠ j → pairRank i j P ≤ n

private instance us_finite_span {ι : Type*} [Finite ι] (v : ι → MvPolynomial (Fin 8) K) :
    Module.Finite K (Submodule.span K (Set.range v)) :=
  Module.Finite.span_of_finite K (Set.finite_range v)

private theorem us_finrank_le_of_mem {ι ι' : Type*} [Finite ι] {v : ι → MvPolynomial (Fin 8) K}
    {w : ι' → MvPolynomial (Fin 8) K}
    (h : ∀ n, w n ∈ Submodule.span K (Set.range v)) :
    Module.finrank K (Submodule.span K (Set.range w)) ≤
      Module.finrank K (Submodule.span K (Set.range v)) :=
  Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))

private theorem us_mem2 (v : Fin 4 → MvPolynomial (Fin 8) K) (m m' : Fin 4) (x y : K) :
    C x * v m + C y * v m' ∈ Submodule.span K (Set.range v) := by
  rw [C_mul', C_mul']
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m', rfl⟩))

/-- The slot action as a `K`-linear map. -/
private def us_slotL (k : Fin 8) (g : K × K × K × K) :
    MvPolynomial (Fin 8) K →ₗ[K] MvPolynomial (Fin 8) K where
  toFun := slotPull k g
  map_add' P Q := by
    simp only [slotPull, bsZ, bsDiff, map_add]; ring
  map_smul' c P := by
    simp only [slotPull, bsZ, bsDiff, smul_eq_C_mul, map_mul, aeval_C, algebraMap_eq,
      RingHom.id_apply]
    ring

/-- **Monotonicity of pair ranks under any slot map** (no determinant condition). Project-local. -/
theorem pairRank_slotPull_le {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {i j : Fin 8}
    (hij : i ≠ j) (k : Fin 8) (g : K × K × K × K) :
    pairRank i j (slotPull k g P) ≤ pairRank i j P := by
  have _ := hP
  unfold pairRank
  by_cases hki : k = i
  · subst hki
    refine us_finrank_le_of_mem fun n ↦ ?_
    fin_cases n
    · show bsZ k (bsZ j (slotPull k g P)) ∈ _
      rw [us_bsZ_comm hij, us_bsZ_slotPull, us_bsZ_add, us_bsZ_C_mul, us_bsZ_C_mul,
        ← us_bsZ_comm hij, ← bsDiff_bsZ_comm hij]
      exact us_mem2 (pairCoeff k j P) 0 1 _ _
    · show bsDiff k (bsZ j (slotPull k g P)) ∈ _
      rw [bsDiff_bsZ_comm hij, us_bsDiff_slotPull, us_bsZ_add, us_bsZ_C_mul, us_bsZ_C_mul,
        ← us_bsZ_comm hij, ← bsDiff_bsZ_comm hij]
      exact us_mem2 (pairCoeff k j P) 0 1 _ _
    · show bsZ k (bsDiff j (slotPull k g P)) ∈ _
      rw [← bsDiff_bsZ_comm hij.symm, us_bsZ_slotPull, us_bsDiff_add, us_bsDiff_C_mul,
        us_bsDiff_C_mul, bsDiff_bsZ_comm hij.symm, us_bsDiff_comm hij.symm]
      exact us_mem2 (pairCoeff k j P) 2 3 _ _
    · show bsDiff k (bsDiff j (slotPull k g P)) ∈ _
      rw [us_bsDiff_comm hij, us_bsDiff_slotPull, us_bsDiff_add, us_bsDiff_C_mul,
        us_bsDiff_C_mul, bsDiff_bsZ_comm hij.symm, us_bsDiff_comm hij.symm]
      exact us_mem2 (pairCoeff k j P) 2 3 _ _
  by_cases hkj : k = j
  · subst hkj
    refine us_finrank_le_of_mem fun n ↦ ?_
    fin_cases n
    · show bsZ i (bsZ k (slotPull k g P)) ∈ _
      rw [us_bsZ_slotPull, us_bsZ_add, us_bsZ_C_mul, us_bsZ_C_mul]
      exact us_mem2 (pairCoeff i k P) 0 2 _ _
    · show bsDiff i (bsZ k (slotPull k g P)) ∈ _
      rw [us_bsZ_slotPull, us_bsDiff_add, us_bsDiff_C_mul, us_bsDiff_C_mul]
      exact us_mem2 (pairCoeff i k P) 1 3 _ _
    · show bsZ i (bsDiff k (slotPull k g P)) ∈ _
      rw [us_bsDiff_slotPull, us_bsZ_add, us_bsZ_C_mul, us_bsZ_C_mul]
      exact us_mem2 (pairCoeff i k P) 0 2 _ _
    · show bsDiff i (bsDiff k (slotPull k g P)) ∈ _
      rw [us_bsDiff_slotPull, us_bsDiff_add, us_bsDiff_C_mul, us_bsDiff_C_mul]
      exact us_mem2 (pairCoeff i k P) 1 3 _ _
  · have e : pairCoeff i j (slotPull k g P) = us_slotL k g ∘ pairCoeff i j P := by
      have hik : i ≠ k := fun h ↦ hki h.symm
      have hjk : j ≠ k := fun h ↦ hkj h.symm
      funext n
      fin_cases n
      · show bsZ i (bsZ j (slotPull k g P)) = slotPull k g (bsZ i (bsZ j P))
        rw [us_bsZ_slotPull_ne hjk, us_bsZ_slotPull_ne hik]
      · show bsDiff i (bsZ j (slotPull k g P)) = slotPull k g (bsDiff i (bsZ j P))
        rw [us_bsZ_slotPull_ne hjk, us_bsDiff_slotPull_ne hik]
      · show bsZ i (bsDiff j (slotPull k g P)) = slotPull k g (bsZ i (bsDiff j P))
        rw [us_bsDiff_slotPull_ne hjk, us_bsZ_slotPull_ne hik]
      · show bsDiff i (bsDiff j (slotPull k g P)) = slotPull k g (bsDiff i (bsDiff j P))
        rw [us_bsDiff_slotPull_ne hjk, us_bsDiff_slotPull_ne hik]
    rw [e, Set.range_comp, ← Submodule.map_span]
    exact Submodule.finrank_map_le _ _

/-- **Invariance of pair ranks under an invertible slot map.** Project-local. -/
theorem pairRank_slotPull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {i j : Fin 8}
    (hij : i ≠ j) (k : Fin 8) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    pairRank i j (slotPull k g P) = pairRank i j P := by
  refine le_antisymm (pairRank_slotPull_le hP hij k g) ?_
  have h1 := polyMA_slotPull hP k g
  have h2 := polyMA_slotPull h1 k (g.2.2.2, -g.2.1, -g.2.2.1, g.1)
  have e : slotPull k ((gdet g)⁻¹, 0, 0, (gdet g)⁻¹)
      (slotPull k (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (slotPull k g P)) = P := by
    rw [slotPull_scalar h2, slotPull_slotPull_adj hP, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg,
      map_one, one_mul]
  calc pairRank i j P = pairRank i j (slotPull k ((gdet g)⁻¹, 0, 0, (gdet g)⁻¹)
      (slotPull k (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (slotPull k g P))) := by rw [e]
    _ ≤ pairRank i j (slotPull k (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (slotPull k g P)) :=
      pairRank_slotPull_le h2 hij k _
    _ ≤ pairRank i j (slotPull k g P) := pairRank_slotPull_le h1 hij k _

/-- **Invariance of pair ranks under an injective renaming.** Project-local. -/
theorem pairRank_rename {σ : Fin 8 → Fin 8} (hσ : Injective σ) (i j : Fin 8)
    (P : MvPolynomial (Fin 8) K) : pairRank (σ i) (σ j) (rename σ P) = pairRank i j P := by
  have e : pairCoeff (σ i) (σ j) (rename σ P) =
      (rename σ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K).toLinearMap ∘
        pairCoeff i j P := by
    funext n
    fin_cases n
    · show bsZ (σ i) (bsZ (σ j) (rename σ P)) = rename σ (bsZ i (bsZ j P))
      rw [← rename_bsZ hσ, ← rename_bsZ hσ]
    · show bsDiff (σ i) (bsZ (σ j) (rename σ P)) = rename σ (bsDiff i (bsZ j P))
      rw [← rename_bsZ hσ, ← rename_bsDiff hσ]
    · show bsZ (σ i) (bsDiff (σ j) (rename σ P)) = rename σ (bsZ i (bsDiff j P))
      rw [← rename_bsDiff hσ, ← rename_bsZ hσ]
    · show bsDiff (σ i) (bsDiff (σ j) (rename σ P)) = rename σ (bsDiff i (bsDiff j P))
      rw [← rename_bsDiff hσ, ← rename_bsDiff hσ]
  rw [pairRank, pairRank, e, Set.range_comp, ← Submodule.map_span]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (rename_injective σ hσ) _).symm

end PairRank

/-! ## Project-local Mathlib supplement — the three pair-rank values -/

section Values

private theorem us_bsDiff_C (i : Fin 8) (c : K) : bsDiff i (C c : MvPolynomial (Fin 8) K) = 0 := by
  simp [bsDiff]

private theorem us_bsDiff_eq_C {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1) (i : Fin 8) :
    ∃ c : K, bsDiff i R = C c := by
  by_cases h0 : bsDiff i R = 0
  · exact ⟨0, by rw [h0, map_zero]⟩
  have hA : AffIn i R := affIn_of_degreeOf_le_one ((degreeOf_le_totalDegree R i).trans hd)
  have h1 := totalDegree_bsDiff_add_one_le hA h0
  exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩

private theorem us_finrank_le_of_zero {v : Fin 4 → MvPolynomial (Fin 8) K} {n : Fin 4}
    (h : v n = 0) : Module.finrank K (Submodule.span K (Set.range v)) ≤ 3 := by
  refine (us_finrank_le_of_mem (v := fun t : Fin 3 ↦ v (n.succAbove t)) fun m ↦ ?_).trans
    ((finrank_range_le_card _).trans (by simp))
  by_cases hm : m = n
  · rw [hm, h]; exact Submodule.zero_mem _
  · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hm
    exact Submodule.subset_span ⟨t, rfl⟩

/-- **Affine branch**: a polynomial of total degree `≤ 1` has every pair rank `≤ 2`.
Project-local. -/
theorem pairRankLE_two_of_totalDegree_le_one {P : MvPolynomial (Fin 8) K}
    (hd : P.totalDegree ≤ 1) : PairRankLE 2 P := by
  intro i j hij
  obtain ⟨ci, hci⟩ := us_bsDiff_eq_C hd i
  obtain ⟨cj, hcj⟩ := us_bsDiff_eq_C hd j
  refine (us_finrank_le_of_mem (v := ![bsZ i (bsZ j P), 1]) fun m ↦ ?_).trans
    ((finrank_range_le_card _).trans (by simp))
  have h1 : (1 : MvPolynomial (Fin 8) K) ∈ Submodule.span K (Set.range ![bsZ i (bsZ j P), 1]) :=
    Submodule.subset_span ⟨1, rfl⟩
  fin_cases m
  · exact Submodule.subset_span ⟨0, rfl⟩
  · show bsDiff i (bsZ j P) ∈ _
    rw [bsDiff_bsZ_comm hij, hci, us_bsZ_C, ← mul_one (C ci), C_mul']
    exact Submodule.smul_mem _ _ h1
  · show bsZ i (bsDiff j P) ∈ _
    rw [hcj, us_bsZ_C, ← mul_one (C cj), C_mul']
    exact Submodule.smul_mem _ _ h1
  · show bsDiff i (bsDiff j P) ∈ _
    rw [hcj, us_bsDiff_C]
    exact Submodule.zero_mem _

private theorem us_miwa_zero (a b : K) (i j : Fin 8) (hij : i ≠ j) :
    ∃ n, pairCoeff i j (u0MiwaPoly a b) n = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (refine ⟨3, ?_⟩; simp [pairCoeff, bsZ, bsDiff, u0MiwaPoly]; done)
    | (refine ⟨1, ?_⟩; simp [pairCoeff, bsZ, bsDiff, u0MiwaPoly])

/-- **Miwa branch, upper bound**: every pair rank of `u0MiwaPoly a b` is `≤ 3`. Project-local. -/
theorem pairRankLE_three_u0MiwaPoly (a b : K) : PairRankLE 3 (u0MiwaPoly a b) := by
  intro i j hij
  obtain ⟨n, hn⟩ := us_miwa_zero a b i j hij
  exact us_finrank_le_of_zero hn

private theorem us_le_finrank {m : ℕ} {v : Fin 4 → MvPolynomial (Fin 8) K}
    {w : Fin m → MvPolynomial (Fin 8) K} (hw : LinearIndependent K w)
    (h : ∀ t, w t ∈ Submodule.span K (Set.range v)) :
    m ≤ Module.finrank K (Submodule.span K (Set.range v)) := by
  have := us_finrank_le_of_mem h
  rwa [finrank_span_eq_card hw, Fintype.card_fin] at this

/-- **Miwa branch, lower bound**: for `a ≠ 0 ≠ b` the pair rank of `u0MiwaPoly a b` at `(0, 1)` is
`≥ 3`. Project-local. -/
theorem not_pairRankLE_two_u0MiwaPoly {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ PairRankLE 2 (u0MiwaPoly a b) := by
  intro h
  have h01 := h 0 1 (by decide)
  unfold pairRank at h01
  set v := pairCoeff 0 1 (u0MiwaPoly a b) with hv
  have e0 : v 0 = C b * X 3 * X 4 - C b * X 2 * X 5 := by
    simp [hv, pairCoeff, bsZ, u0MiwaPoly]; ring
  have e1 : v 1 = C a * X 7 := by
    simp [hv, pairCoeff, bsZ, bsDiff, u0MiwaPoly]
  have e2 : v 2 = C b * X 6 := by
    simp [hv, pairCoeff, bsZ, bsDiff, u0MiwaPoly]
  have hli : LinearIndependent K ![v 0, v 1, v 2] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    rw [Fin.sum_univ_three] at hg
    have k7 := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → K)) hg
    have k6 := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 0, 0, 1, 0] : Fin 8 → K)) hg
    have k25 := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 0, 1, 0, 0] : Fin 8 → K)) hg
    simp [e0, e1, e2, smul_eval] at k7 k6 k25
    have g1 : g 1 = 0 := by simpa [ha] using k7
    have g2 : g 2 = 0 := by simpa [hb] using k6
    have g0 : g 0 = 0 := by simpa [hb] using k25
    intro i
    fin_cases i <;> assumption
  have := us_le_finrank (v := v) hli fun t ↦ by
    fin_cases t
    exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
      Submodule.subset_span ⟨2, rfl⟩]
  omega

/-- **Edge branch**: for `a ≠ 0 ≠ b` the pair rank of `u0EdgeQuad a b c` at `(0, 5)` is `4`.
Project-local. -/
theorem not_pairRankLE_three_u0EdgeQuad {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    ¬ PairRankLE 3 (u0EdgeQuad a b c) := by
  intro h
  have h05 := h 0 5 (by decide)
  unfold pairRank at h05
  set v := pairCoeff 0 5 (u0EdgeQuad a b c) with hv
  have e0 : v 0 = (C b * X 2 + C c) * (C b * X 7 + C c) -
      (C a * X 1 + C b * X 4 + C c) * (C a * X 3 + C b * X 6 + C c) := by
    simp [hv, pairCoeff, bsZ, u0EdgeQuad]
  have e1 : v 1 = C a * (C b * X 7 + C c) := by
    simp [hv, pairCoeff, bsZ, bsDiff, u0EdgeQuad]; ring
  have e2 : v 2 = C a * (C b * X 2 + C c) := by
    simp [hv, pairCoeff, bsZ, bsDiff, u0EdgeQuad]; ring
  have e3 : v 3 = C a * C a := by
    simp [hv, pairCoeff, bsZ, bsDiff, u0EdgeQuad]; ring
  have hli : LinearIndependent K v := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have key : ∀ x : Fin 8 → K, g 0 * eval x (v 0) + g 1 * eval x (v 1) + g 2 * eval x (v 2) +
        g 3 * eval x (v 3) = 0 := fun x ↦ by
      have := congrArg (MvPolynomial.eval x) hg
      rwa [Fin.sum_univ_four, map_add, map_add, map_add, smul_eval, smul_eval, smul_eval,
        smul_eval, map_zero] at this
    have k0 := key ![0, 0, 0, 0, 0, 0, 0, 0]
    have k1 := key ![0, 1, 0, 0, 0, 0, 0, 0]
    have k3 := key ![0, 0, 0, 1, 0, 0, 0, 0]
    have k13 := key ![0, 1, 0, 1, 0, 0, 0, 0]
    have k7 := key ![0, 0, 0, 0, 0, 0, 0, 1]
    have k2 := key ![0, 0, 1, 0, 0, 0, 0, 0]
    simp only [e0, e1, e2, e3, map_add, map_sub, map_mul, eval_X, eval_C, Matrix.cons_val]
      at k0 k1 k3 k13 k7 k2
    have g0 : a ^ 2 * g 0 = 0 := by linear_combination -k13 + k1 + k3 - k0
    have g0' : g 0 = 0 := (mul_eq_zero.mp g0).resolve_left (pow_ne_zero 2 ha)
    have g1 : a * b * g 1 = 0 := by linear_combination k7 - k0 - b * c * g0'
    have g1' : g 1 = 0 := (mul_eq_zero.mp g1).resolve_left (mul_ne_zero ha hb)
    have g2 : a * b * g 2 = 0 := by linear_combination k2 - k0 - b * c * g0'
    have g2' : g 2 = 0 := (mul_eq_zero.mp g2).resolve_left (mul_ne_zero ha hb)
    have g3 : a ^ 2 * g 3 = 0 := by linear_combination k0 - a * c * g1' - a * c * g2'
    have g3' : g 3 = 0 := (mul_eq_zero.mp g3).resolve_left (pow_ne_zero 2 ha)
    intro i
    fin_cases i <;> assumption
  have := us_le_finrank (v := v) hli fun t ↦ Submodule.subset_span ⟨t, rfl⟩
  omega

end Values

/-! ## Project-local Mathlib supplement — the slot-and-permutation relation -/

section Relation

/-- **One generating step** of the slot-and-permutation relation on multi-affine polynomials: an
invertible slot action or an injective renaming. The multi-affinity guard on the source is
essential (without it the relation collapses through non-multi-affine intermediates).
Project-local. -/
inductive MobStep : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K → Prop
  | slot (k : Fin 8) (g : K × K × K × K) (hg : gdet g ≠ 0) {P : MvPolynomial (Fin 8) K}
      (hP : PolyMA P) : MobStep P (slotPull k g P)
  | perm {σ : Fin 8 → Fin 8} (hσ : Injective σ) {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
      MobStep P (rename σ P)

/-- **Slot-and-permutation equivalence**: the equivalence relation generated by `MobStep` (the
orbit relation of `(GL₂)⁸ ⋊ S₈` on multi-affine polynomials). Project-local. -/
def MobEquiv : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K → Prop :=
  Relation.EqvGen MobStep

private theorem us_polyMA_rename {σ : Fin 8 → Fin 8} (hσ : Injective σ)
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) : PolyMA (rename σ P) := fun v ↦ by
  obtain ⟨w, rfl⟩ := Finite.surjective_of_injective hσ v
  exact (affIn_rename hσ (affIn_of_polyMA hP w)).degreeOf_le_one

private theorem us_step_polyMA {P P' : MvPolynomial (Fin 8) K} (h : MobStep P P') :
    PolyMA P ∧ PolyMA P' := by
  cases h with
  | slot k g _ hP => exact ⟨hP, polyMA_slotPull hP k g⟩
  | perm hσ hP => exact ⟨hP, us_polyMA_rename hσ hP⟩

private theorem us_step_iff {P P' : MvPolynomial (Fin 8) K} (h : MobStep P P') (n : ℕ) :
    PairRankLE n P ↔ PairRankLE n P' := by
  cases h with
  | slot k g hg hP =>
    constructor
    · intro h i j hij
      rw [pairRank_slotPull hP hij k hg]
      exact h i j hij
    · intro h i j hij
      rw [← pairRank_slotPull hP hij k hg]
      exact h i j hij
  | perm hσ hP =>
    rename_i σ P
    constructor
    · intro h i j hij
      obtain ⟨i', rfl⟩ := Finite.surjective_of_injective hσ i
      obtain ⟨j', rfl⟩ := Finite.surjective_of_injective hσ j
      rw [pairRank_rename hσ]
      exact h i' j' fun e ↦ hij (e ▸ rfl)
    · intro h i j hij
      rw [← pairRank_rename hσ]
      exact h _ _ (hσ.ne hij)

private theorem us_equiv_polyMA_iff {P P' : MvPolynomial (Fin 8) K} (h : MobEquiv P P') :
    PolyMA P ↔ PolyMA P' := by
  induction h with
  | rel x y hs => exact iff_of_true (us_step_polyMA hs).1 (us_step_polyMA hs).2
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem us_equiv_iff {P P' : MvPolynomial (Fin 8) K} (h : MobEquiv P P') (n : ℕ) :
    PairRankLE n P ↔ PairRankLE n P' := by
  induction h with
  | rel x y hs => exact us_step_iff hs n
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Multi-affinity is transported along the relation.** Project-local. -/
theorem MobEquiv.polyMA {P P' : MvPolynomial (Fin 8) K} (h : MobEquiv P P') (hP : PolyMA P) :
    PolyMA P' :=
  (us_equiv_polyMA_iff h).mp hP

/-- **Invariance of the pair-rank bounds along the relation.** (The bound holds without `hP`; the
hypothesis is kept for the chapter's statement.) Project-local. -/
theorem MobEquiv.pairRankLE_iff {P P' : MvPolynomial (Fin 8) K} (h : MobEquiv P P')
    (hP : PolyMA P) (n : ℕ) : PairRankLE n P ↔ PairRankLE n P' :=
  have _ := hP
  us_equiv_iff h n

/-- **Scalars are in the relation**: `P ~ κ P` for `κ ≠ 0`. Project-local. -/
theorem mobEquiv_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {κ : K} (hκ : κ ≠ 0) :
    MobEquiv P (C κ * P) := by
  have hs := MobStep.slot 0 (κ, 0, 0, κ) (by simp [gdet, hκ]) hP
  rw [slotPull_scalar hP] at hs
  exact Relation.EqvGen.rel _ _ hs

private theorem us_polyMA_of_totalDegree {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1) :
    PolyMA R := fun v ↦ (degreeOf_le_totalDegree R v).trans hd

private theorem us_pairRankLE_mono {m n : ℕ} {P : MvPolynomial (Fin 8) K} (h : PairRankLE m P)
    (hmn : m ≤ n) : PairRankLE n P := fun i j hij ↦ (h i j hij).trans hmn

private theorem us_affIn_mono2 {m n : Fin 8} (hmn : m ≠ n) (a : K) (j : Fin 8) :
    AffIn j (C a * X m * X n : MvPolynomial (Fin 8) K) := by
  by_cases hm : j = m
  · subst hm
    exact ⟨0, C a * X n, by simp, us_nm_mul (us_nm_C a) (us_nm_X hmn), by ring⟩
  by_cases hn : j = n
  · subst hn
    exact ⟨0, C a * X m, by simp, us_nm_mul (us_nm_C a) (us_nm_X hmn.symm), by ring⟩
  exact affIn_of_notMem (us_nm_mul (us_nm_mul (us_nm_C a) (us_nm_X hm)) (us_nm_X hn))

private theorem us_polyMA_u0MiwaPoly (a b : K) : PolyMA (u0MiwaPoly a b) := fun j ↦
  ((((us_affIn_mono2 (by decide) a j).add (us_affIn_mono2 (by decide) b j)).sub
    (us_affIn_mono2 (by decide) b j)).add (us_affIn_mono2 (by decide) b j)).degreeOf_le_one

/-- **Separation (i)**: no affine polynomial is related to a Miwa representative. Project-local;
not a classification modulo the declared O2 relation (see chapter
`Classification_CubeTypeU0SeparateMain`). -/
theorem not_mobEquiv_affine_miwa {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) : ¬ MobEquiv R (u0MiwaPoly a b) := fun h ↦
  not_pairRankLE_two_u0MiwaPoly ha hb
    ((h.pairRankLE_iff (us_polyMA_of_totalDegree hd) 2).mp
      (pairRankLE_two_of_totalDegree_le_one hd))

/-- **Separation (ii)**: no affine polynomial is related to a scaled edge representative.
Project-local. -/
theorem not_mobEquiv_affine_edge {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1)
    {κ a b : K} (c : K) (hκ : κ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ MobEquiv R (C κ * u0EdgeQuad a b c) := fun h ↦ by
  have hE : MobEquiv R (u0EdgeQuad a b c) :=
    Relation.EqvGen.trans _ _ _ h
      (Relation.EqvGen.symm _ _ (mobEquiv_C_mul (polyMA_u0EdgeQuad a b c) hκ))
  exact not_pairRankLE_three_u0EdgeQuad ha hb c
    (us_pairRankLE_mono ((hE.pairRankLE_iff (us_polyMA_of_totalDegree hd) 2).mp
      (pairRankLE_two_of_totalDegree_le_one hd)) (by norm_num))

/-- **Separation (iii)**: no Miwa representative is related to a scaled edge representative.
Project-local. -/
theorem not_mobEquiv_miwa_edge {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {κ a' b' : K} (c : K)
    (hκ : κ ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    ¬ MobEquiv (u0MiwaPoly a b) (C κ * u0EdgeQuad a' b' c) := fun h ↦ by
  have _ := ha
  have _ := hb
  have hE : MobEquiv (u0MiwaPoly a b) (u0EdgeQuad a' b' c) :=
    Relation.EqvGen.trans _ _ _ h
      (Relation.EqvGen.symm _ _ (mobEquiv_C_mul (polyMA_u0EdgeQuad a' b' c) hκ))
  exact not_pairRankLE_three_u0EdgeQuad ha' hb' c
    ((hE.pairRankLE_iff (us_polyMA_u0MiwaPoly a b) 3).mp (pairRankLE_three_u0MiwaPoly a b))

end Relation

end

end IntegrableSystems.CubeType
