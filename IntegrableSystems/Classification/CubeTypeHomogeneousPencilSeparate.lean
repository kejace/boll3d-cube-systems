module

public import IntegrableSystems.Classification.CubeTypeHomogeneousCubicSeparate
public import IntegrableSystems.Classification.CubeTypeHomogeneousQuadMobClasses

/-!
# Slot pencils separate the face-cubic, face-pairing and affine classes

Blueprint chapter `Classification_CubeTypeHomogeneousPencilSeparate`.

For a slot `k`, the slot pencil of `P` is the span of `bsZ k P` and `bsDiff k P`. Two properties
of it are invariant under `MobEquiv` on multi-affine polynomials: being *split* (some slot pencil
has dimension at most one) and having a *two-point pencil* (some slot pencil contains two
linearly independent members all of whose slot pencils have dimension at most one). They separate
the face cubics (equivalently `X 1 + X 4 + X 5 + X 7`), the face pairings (`X 1 X 7 + X 4 X 5`)
and the affine class (`∑ᵢ Xᵢ`, every irreducible GA septic). With the earlier results this gives
five pairwise inequivalent homogeneous representatives.

Scope: the relation is `MobEquiv`; the declared relation enters only through
`mobEquiv_of_u0DeclEquiv` (infinite field). Nothing here identifies parameters or placements inside
one family modulo the declared relation, treats the full-support cubic, quartic or quintic strata,
or proves O2 or BHCC. No invariance of degree, irreducibility or generic agreement under arbitrary
Möbius maps is used.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

open Function (Injective update)

variable {K : Type*} [Field K]

noncomputable section

/-! ## Project-local Mathlib supplement — slot pencils -/

section Pencil

/-- **Slot pencil**: the span of `bsZ k P` and `bsDiff k P`. Project-local (chapter
`Classification_CubeTypeHomogeneousPencilSeparate`). -/
def slotSpan (k : Fin 8) (P : MvPolynomial (Fin 8) K) : Submodule K (MvPolynomial (Fin 8) K) :=
  Submodule.span K {bsZ k P, bsDiff k P}

/-- **Slot rank**: the dimension of the slot pencil. Project-local. -/
def slotRank (k : Fin 8) (P : MvPolynomial (Fin 8) K) : ℕ :=
  Module.finrank K (slotSpan k P)

/-- **Slot-rank-one**: every slot pencil has dimension at most one. Project-local. -/
def SlotRankOne (R : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j, slotRank j R ≤ 1

/-- **Split**: some slot pencil has dimension at most one. Project-local. -/
def SlotSplit (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ k, slotRank k P ≤ 1

/-- **Two-point pencil**: some slot pencil contains two linearly independent slot-rank-one
members. Project-local. -/
def PencilTwo (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ k, ∃ R ∈ slotSpan k P, ∃ R' ∈ slotSpan k P,
    LinearIndependent K ![R, R'] ∧ SlotRankOne R ∧ SlotRankOne R'

private instance hps_finite_slotSpan (k : Fin 8) (P : MvPolynomial (Fin 8) K) :
    Module.Finite K (slotSpan k P) :=
  Module.Finite.span_of_finite K (Set.toFinite _)

private theorem hps_finrank_pair_le_one_of_right {x y : MvPolynomial (Fin 8) K} (hy : y = 0) :
    Module.finrank K (Submodule.span K ({x, y} : Set (MvPolynomial (Fin 8) K))) ≤ 1 := by
  rw [hy, Set.pair_comm, Submodule.span_insert_zero]
  exact (finrank_span_le_card _).trans (by simp)

private theorem hps_finrank_pair_le_one_of_left {x y : MvPolynomial (Fin 8) K} (hx : x = 0) :
    Module.finrank K (Submodule.span K ({x, y} : Set (MvPolynomial (Fin 8) K))) ≤ 1 := by
  rw [hx, Submodule.span_insert_zero]
  exact (finrank_span_le_card _).trans (by simp)

private theorem hps_finrank_pair_eq_two {x y : MvPolynomial (Fin 8) K}
    (h : LinearIndependent K ![x, y]) :
    Module.finrank K (Submodule.span K ({x, y} : Set (MvPolynomial (Fin 8) K))) = 2 := by
  have e := finrank_span_eq_card h
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at e
  simpa using e

/-- Linearly independent slot coefficients force slot rank two. -/
private theorem hps_not_slotRank_le_one {j : Fin 8} {R : MvPolynomial (Fin 8) K}
    (h : LinearIndependent K ![bsZ j R, bsDiff j R]) : ¬ slotRank j R ≤ 1 := by
  rw [slotRank, slotSpan, hps_finrank_pair_eq_two h]
  omega

/-- A nonzero `2 × 2` evaluation minor gives linear independence. -/
private theorem hps_linInd_of_eval {A B : MvPolynomial (Fin 8) K} (x y : Fin 8 → K)
    (h : eval x A * eval y B - eval y A * eval x B ≠ 0) : LinearIndependent K ![A, B] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 := congrArg (eval x) hst
  have e2 := congrArg (eval y) hst
  simp only [map_add, smul_eval, map_zero] at e1 e2
  constructor
  · refine (mul_eq_zero.mp (?_ : s * (eval x A * eval y B - eval y A * eval x B) = 0)).resolve_right h
    linear_combination eval y B * e1 - eval x B * e2
  · refine (mul_eq_zero.mp (?_ : t * (eval x A * eval y B - eval y A * eval x B) = 0)).resolve_right h
    linear_combination eval x A * e2 - eval y A * e1

end Pencil

/-! ## Project-local Mathlib supplement — slot actions on slot pencils -/

section SlotInv

private theorem hps_nm_add {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p + q).vars := fun h ↦
  (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem hps_nm_mul {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦
  (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

private theorem hps_nm_C {k : Fin 8} (c : K) : k ∉ (C c : MvPolynomial (Fin 8) K).vars := by
  simp [vars_C]

private theorem hps_nm_X {k w : Fin 8} (h : k ≠ w) : k ∉ (X w : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

private theorem hps_nm_lin {i k : Fin 8} (h : i ≠ k) (c d : K) :
    i ∉ (C c * X k + C d : MvPolynomial (Fin 8) K).vars :=
  hps_nm_add (hps_nm_mul (hps_nm_C c) (hps_nm_X h)) (hps_nm_C d)

private theorem hps_aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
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
    rw [Function.update_of_ne hij, aeval_X, Function.update_self, aeval_update_eq_self hc]
  · by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, aeval_update_eq_self hd, Function.update_of_ne hki, aeval_X,
        Function.update_self]
    · rw [Function.update_of_ne hkj, Function.update_of_ne hki, aeval_X, aeval_X,
        Function.update_of_ne hki, Function.update_of_ne hkj]

private theorem hps_bsZ_comm {i j : Fin 8} (hij : i ≠ j) (P : MvPolynomial (Fin 8) K) :
    bsZ i (bsZ j P) = bsZ j (bsZ i P) :=
  hps_aeval_update_comm hij (by simp) (by simp) P

private theorem hps_bsDiff_comm {i j : Fin 8} (hij : i ≠ j) (P : MvPolynomial (Fin 8) K) :
    bsDiff i (bsDiff j P) = bsDiff j (bsDiff i P) := by
  simp only [bsDiff, map_sub]
  rw [hps_aeval_update_comm hij (c := 1) (d := 1) (by simp) (by simp),
    hps_aeval_update_comm hij (c := 1) (d := 0) (by simp) (by simp),
    hps_aeval_update_comm hij (c := 0) (d := 1) (by simp) (by simp),
    hps_aeval_update_comm hij (c := 0) (d := 0) (by simp) (by simp)]
  abel

private theorem hps_bsZ_add (i : Fin 8) (P Q : MvPolynomial (Fin 8) K) :
    bsZ i (P + Q) = bsZ i P + bsZ i Q := map_add _ _ _

private theorem hps_bsZ_mul (i : Fin 8) (P Q : MvPolynomial (Fin 8) K) :
    bsZ i (P * Q) = bsZ i P * bsZ i Q := map_mul _ _ _

private theorem hps_bsZ_C (i : Fin 8) (c : K) :
    bsZ i (C c : MvPolynomial (Fin 8) K) = C c := by
  simp [bsZ]

private theorem hps_bsZ_X_ne {i k : Fin 8} (h : k ≠ i) :
    bsZ i (X k : MvPolynomial (Fin 8) K) = X k := by
  simp [bsZ, Function.update_of_ne h]

private theorem hps_bsDiff_add (i : Fin 8) (P Q : MvPolynomial (Fin 8) K) :
    bsDiff i (P + Q) = bsDiff i P + bsDiff i Q := by
  simp only [bsDiff, map_add]; ring

private theorem hps_bsDiff_mul_left {i : Fin 8} {F : MvPolynomial (Fin 8) K} (hF : i ∉ F.vars)
    (G : MvPolynomial (Fin 8) K) : bsDiff i (F * G) = F * bsDiff i G := by
  simp only [bsDiff, map_mul, aeval_update_eq_self hF]; ring

private theorem hps_bsZ_split {k : Fin 8} {F₀ : MvPolynomial (Fin 8) K} (h₀ : k ∉ F₀.vars)
    (F₁ : MvPolynomial (Fin 8) K) : bsZ k (F₀ + X k * F₁) = F₀ := by
  simp only [bsZ, map_add, map_mul, aeval_X, Function.update_self, zero_mul, add_zero,
    aeval_update_eq_self h₀]

private theorem hps_bsDiff_split {k : Fin 8} {F₀ F₁ : MvPolynomial (Fin 8) K} (h₀ : k ∉ F₀.vars)
    (h₁ : k ∉ F₁.vars) : bsDiff k (F₀ + X k * F₁) = F₁ := by
  simp only [bsDiff, map_add, map_mul, aeval_X, Function.update_self, aeval_update_eq_self h₀,
    aeval_update_eq_self h₁]
  ring

private theorem hps_slotPull_split (k : Fin 8) (g : K × K × K × K) (P : MvPolynomial (Fin 8) K) :
    slotPull k g P = (C g.2.2.2 * bsZ k P + C g.2.1 * bsDiff k P) +
      X k * (C g.2.2.1 * bsZ k P + C g.1 * bsDiff k P) := by
  rw [slotPull]; ring

private theorem hps_nm_comb (k : Fin 8) (x y : K) (P : MvPolynomial (Fin 8) K) :
    k ∉ (C x * bsZ k P + C y * bsDiff k P).vars :=
  hps_nm_add (hps_nm_mul (hps_nm_C x) (self_notMem_vars_bsZ k P))
    (hps_nm_mul (hps_nm_C y) (self_notMem_vars_bsDiff k P))

private theorem hps_bsZ_slotPull (k : Fin 8) (g : K × K × K × K) (P : MvPolynomial (Fin 8) K) :
    bsZ k (slotPull k g P) = C g.2.2.2 * bsZ k P + C g.2.1 * bsDiff k P := by
  rw [hps_slotPull_split]; exact hps_bsZ_split (hps_nm_comb k _ _ P) _

private theorem hps_bsDiff_slotPull (k : Fin 8) (g : K × K × K × K)
    (P : MvPolynomial (Fin 8) K) :
    bsDiff k (slotPull k g P) = C g.2.2.1 * bsZ k P + C g.1 * bsDiff k P := by
  rw [hps_slotPull_split]; exact hps_bsDiff_split (hps_nm_comb k _ _ P) (hps_nm_comb k _ _ P)

private theorem hps_bsZ_slotPull_ne {i k : Fin 8} (hik : i ≠ k) (g : K × K × K × K)
    (P : MvPolynomial (Fin 8) K) : bsZ i (slotPull k g P) = slotPull k g (bsZ i P) := by
  simp only [slotPull, hps_bsZ_add, hps_bsZ_mul, hps_bsZ_C, hps_bsZ_X_ne hik.symm]
  rw [hps_bsZ_comm hik, ← bsDiff_bsZ_comm hik.symm]

private theorem hps_bsDiff_slotPull_ne {i k : Fin 8} (hik : i ≠ k) (g : K × K × K × K)
    (P : MvPolynomial (Fin 8) K) : bsDiff i (slotPull k g P) = slotPull k g (bsDiff i P) := by
  simp only [slotPull, hps_bsDiff_add, hps_bsDiff_mul_left (hps_nm_lin hik _ _)]
  rw [bsDiff_bsZ_comm hik, hps_bsDiff_comm hik]

/-- **The slot action as a `K`-linear map** (the existing `slotPull` bundled). Project-local. -/
def slotPullL (k : Fin 8) (g : K × K × K × K) :
    MvPolynomial (Fin 8) K →ₗ[K] MvPolynomial (Fin 8) K where
  toFun := slotPull k g
  map_add' P Q := by
    simp only [slotPull, bsZ, bsDiff, map_add]; ring
  map_smul' c P := by
    simp only [slotPull, bsZ, bsDiff, smul_eq_C_mul, map_mul, aeval_C, algebraMap_eq,
      RingHom.id_apply]
    ring

/-- `slotPullL` evaluates to `slotPull`. Project-local. -/
theorem slotPullL_apply (k : Fin 8) (g : K × K × K × K) (P : MvPolynomial (Fin 8) K) :
    slotPullL k g P = slotPull k g P := rfl

private theorem hps_mem_slotSpan_comb (k : Fin 8) (P : MvPolynomial (Fin 8) K) (x y : K) :
    C x * bsZ k P + C y * bsDiff k P ∈ slotSpan k P := by
  rw [C_mul', C_mul']
  exact Submodule.mem_span_pair.mpr ⟨x, y, rfl⟩

private theorem hps_slotSpan_slotPull_le (k : Fin 8) (g : K × K × K × K)
    (P : MvPolynomial (Fin 8) K) : slotSpan k (slotPull k g P) ≤ slotSpan k P := by
  rw [slotSpan, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨by rw [hps_bsZ_slotPull]; exact hps_mem_slotSpan_comb k P _ _,
    by rw [hps_bsDiff_slotPull]; exact hps_mem_slotSpan_comb k P _ _⟩

/-- **Lemma (a)**: an invertible slot action on slot `k` does not change the slot-`k` pencil.
(No multi-affinity is needed.) Project-local. -/
theorem slotSpan_slotPull_self (k : Fin 8) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (P : MvPolynomial (Fin 8) K) : slotSpan k (slotPull k g P) = slotSpan k P := by
  refine le_antisymm (hps_slotSpan_slotPull_le k g P) ?_
  obtain ⟨a, b, c, d⟩ := g
  have hdet : C (gdet (a, b, c, d))⁻¹ * (C a * C d - C b * C c) = (1 : MvPolynomial (Fin 8) K) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul]
    simp only [gdet] at hg ⊢
    rw [inv_mul_cancel₀ hg, map_one]
  have hZ := hps_bsZ_slotPull k (a, b, c, d) P
  have hD := hps_bsDiff_slotPull k (a, b, c, d) P
  dsimp only at hZ hD
  rw [slotSpan, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  constructor
  · have e : bsZ k P = C ((gdet (a, b, c, d))⁻¹ * a) * bsZ k (slotPull k (a, b, c, d) P) +
        C (-((gdet (a, b, c, d))⁻¹ * b)) * bsDiff k (slotPull k (a, b, c, d) P) := by
      rw [hZ, hD]
      simp only [map_mul, map_neg]
      linear_combination (-(bsZ k P)) * hdet
    rw [e]; exact hps_mem_slotSpan_comb k _ _ _
  · have e : bsDiff k P = C (-((gdet (a, b, c, d))⁻¹ * c)) * bsZ k (slotPull k (a, b, c, d) P) +
        C ((gdet (a, b, c, d))⁻¹ * d) * bsDiff k (slotPull k (a, b, c, d) P) := by
      rw [hZ, hD]
      simp only [map_mul, map_neg]
      linear_combination (-(bsDiff k P)) * hdet
    rw [e]; exact hps_mem_slotSpan_comb k _ _ _

/-- **Lemma (b)**: for `i ≠ k`, the slot-`i` pencil of `slotPull k g P` is the image of the
slot-`i` pencil of `P` under the slot action. Project-local. -/
theorem slotSpan_slotPull_ne {i k : Fin 8} (hik : i ≠ k) (g : K × K × K × K)
    (P : MvPolynomial (Fin 8) K) :
    slotSpan i (slotPull k g P) = (slotSpan i P).map (slotPullL k g) := by
  rw [slotSpan, slotSpan, Submodule.map_span, Set.image_pair, slotPullL_apply, slotPullL_apply,
    hps_bsZ_slotPull_ne hik, hps_bsDiff_slotPull_ne hik]

private theorem hps_slotRank_slotPull_le (i k : Fin 8) (g : K × K × K × K)
    (P : MvPolynomial (Fin 8) K) : slotRank i (slotPull k g P) ≤ slotRank i P := by
  unfold slotRank
  by_cases hik : i = k
  · subst hik
    exact Submodule.finrank_mono (hps_slotSpan_slotPull_le i g P)
  · rw [slotSpan_slotPull_ne hik]
    exact Submodule.finrank_map_le _ _

/-- **Lemma (c)**: slot ranks are invariant under invertible slot actions on multi-affine
polynomials. Project-local. -/
theorem slotRank_slotPull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (i k : Fin 8)
    {g : K × K × K × K} (hg : gdet g ≠ 0) : slotRank i (slotPull k g P) = slotRank i P := by
  refine le_antisymm (hps_slotRank_slotPull_le i k g P) ?_
  have h1 := polyMA_slotPull hP k g
  have h2 := polyMA_slotPull h1 k (g.2.2.2, -g.2.1, -g.2.2.1, g.1)
  have e : slotPull k ((gdet g)⁻¹, 0, 0, (gdet g)⁻¹)
      (slotPull k (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (slotPull k g P)) = P := by
    rw [slotPull_scalar h2, slotPull_slotPull_adj hP, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg,
      map_one, one_mul]
  calc slotRank i P = slotRank i (slotPull k ((gdet g)⁻¹, 0, 0, (gdet g)⁻¹)
      (slotPull k (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (slotPull k g P))) := by rw [e]
    _ ≤ slotRank i (slotPull k (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (slotPull k g P)) :=
      hps_slotRank_slotPull_le i k _ _
    _ ≤ slotRank i (slotPull k g P) := hps_slotRank_slotPull_le i k _ _

/-- **Lemma (d), spans**: renaming maps the slot-`i` pencil onto the slot-`σ i` pencil.
Project-local. -/
theorem slotSpan_rename {σ : Fin 8 → Fin 8} (hσ : Injective σ) (i : Fin 8)
    (P : MvPolynomial (Fin 8) K) :
    slotSpan (σ i) (rename σ P) =
      (slotSpan i P).map (rename σ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K).toLinearMap := by
  rw [slotSpan, slotSpan, Submodule.map_span, Set.image_pair]
  simp only [AlgHom.toLinearMap_apply, rename_bsZ hσ, rename_bsDiff hσ]

/-- **Lemma (d)**: slot ranks are invariant under injective renamings. Project-local. -/
theorem slotRank_rename {σ : Fin 8 → Fin 8} (hσ : Injective σ) (i : Fin 8)
    (P : MvPolynomial (Fin 8) K) : slotRank (σ i) (rename σ P) = slotRank i P := by
  rw [slotRank, slotRank, slotSpan_rename hσ]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (rename_injective σ hσ) _).symm

end SlotInv

/-! ## Project-local Mathlib supplement — the two pencil invariants -/

section Invariant

private theorem hps_polyMA_bsZ {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (i : Fin 8) :
    PolyMA (bsZ i P) := fun j ↦ by
  by_cases hji : j = i
  · subst hji; exact (affIn_of_notMem (self_notMem_vars_bsZ j P)).degreeOf_le_one
  · exact ((affIn_of_polyMA hP j).bsZ hji).degreeOf_le_one

private theorem hps_polyMA_bsDiff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (i : Fin 8) :
    PolyMA (bsDiff i P) := fun j ↦ by
  by_cases hji : j = i
  · subst hji; exact (affIn_of_notMem (self_notMem_vars_bsDiff j P)).degreeOf_le_one
  · exact ((affIn_of_polyMA hP j).bsDiff hji).degreeOf_le_one

private theorem hps_polyMA_comb {x y : MvPolynomial (Fin 8) K} (hx : PolyMA x) (hy : PolyMA y)
    (a b : K) : PolyMA (a • x + b • y) := fun v ↦ by
  rw [smul_eq_C_mul, smul_eq_C_mul]
  exact (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ v a).trans (hx v))
    ((degreeOf_C_mul_le _ v b).trans (hy v)))

private theorem hps_polyMA_of_mem {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P) {k : Fin 8}
    (hR : R ∈ slotSpan k P) : PolyMA R := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hR
  exact hps_polyMA_comb (hps_polyMA_bsZ hP k) (hps_polyMA_bsDiff hP k) a b

private theorem hps_slotPull_zero (k : Fin 8) (g : K × K × K × K) :
    slotPull k g (0 : MvPolynomial (Fin 8) K) = 0 := by
  simp [slotPull, bsZ, bsDiff]

private theorem hps_eq_zero_of_slotPull {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (k : Fin 8)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (h : slotPull k g R = 0) : R = 0 := by
  have e := slotPull_slotPull_adj hR k g
  rw [h, hps_slotPull_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (fun hc ↦ hg (C_eq_zero.mp hc))

private theorem hps_linInd_slotPull {R R' : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hR' : PolyMA R') (k : Fin 8) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (h : LinearIndependent K ![R, R']) :
    LinearIndependent K ![slotPull k g R, slotPull k g R'] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  apply h s t
  apply hps_eq_zero_of_slotPull (hps_polyMA_comb hR hR' s t) k hg
  rw [← slotPullL_apply, map_add, map_smul, map_smul, slotPullL_apply, slotPullL_apply]
  exact hst

private theorem hps_slotRankOne_slotPull {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (k : Fin 8)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (h : SlotRankOne R) :
    SlotRankOne (slotPull k g R) := fun j ↦ by
  rw [slotRank_slotPull hR j k hg]; exact h j

private theorem hps_slotRankOne_rename {σ : Fin 8 → Fin 8} (hσ : Injective σ)
    {R : MvPolynomial (Fin 8) K} (h : SlotRankOne R) : SlotRankOne (rename σ R) := fun j ↦ by
  obtain ⟨j', rfl⟩ := Finite.surjective_of_injective hσ j
  rw [slotRank_rename hσ]; exact h j'

private theorem hps_pencilTwo_slotPull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (k : Fin 8)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (h : PencilTwo P) : PencilTwo (slotPull k g P) := by
  obtain ⟨i, R, hR, R', hR', hli, h1, h1'⟩ := h
  by_cases hik : i = k
  · subst hik
    exact ⟨i, R, by rwa [slotSpan_slotPull_self i hg], R', by rwa [slotSpan_slotPull_self i hg],
      hli, h1, h1'⟩
  · have pR := hps_polyMA_of_mem hP hR
    have pR' := hps_polyMA_of_mem hP hR'
    refine ⟨i, slotPull k g R, ?_, slotPull k g R', ?_, hps_linInd_slotPull pR pR' k hg hli,
      hps_slotRankOne_slotPull pR k hg h1, hps_slotRankOne_slotPull pR' k hg h1'⟩
    · rw [slotSpan_slotPull_ne hik]; exact Submodule.mem_map_of_mem hR
    · rw [slotSpan_slotPull_ne hik]; exact Submodule.mem_map_of_mem hR'

private theorem hps_pencilTwo_rename {σ : Fin 8 → Fin 8} (hσ : Injective σ)
    {P : MvPolynomial (Fin 8) K} (h : PencilTwo P) : PencilTwo (rename σ P) := by
  obtain ⟨i, R, hR, R', hR', hli, h1, h1'⟩ := h
  refine ⟨σ i, rename σ R, ?_, rename σ R', ?_, ?_, hps_slotRankOne_rename hσ h1,
    hps_slotRankOne_rename hσ h1'⟩
  · rw [slotSpan_rename hσ]; exact Submodule.mem_map_of_mem hR
  · rw [slotSpan_rename hσ]; exact Submodule.mem_map_of_mem hR'
  · rw [LinearIndependent.pair_iff] at hli ⊢
    intro s t hst
    apply hli s t
    apply rename_injective σ hσ
    simp only [smul_eq_C_mul] at hst ⊢
    simpa only [map_add, map_mul, rename_C, map_zero] using hst

private theorem hps_slotPull_inverse {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (k : Fin 8)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    slotPull k ((gdet g)⁻¹, 0, 0, (gdet g)⁻¹)
      (slotPull k (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (slotPull k g P)) = P := by
  rw [slotPull_scalar (polyMA_slotPull (polyMA_slotPull hP k g) k _), slotPull_slotPull_adj hP,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg, map_one, one_mul]

private theorem hps_gdet_adj (g : K × K × K × K) :
    gdet (g.2.2.2, -g.2.1, -g.2.2.1, g.1) = gdet g := by
  simp only [gdet]; ring

private theorem hps_gdet_scalar {κ : K} (h : κ ≠ 0) : gdet (κ, 0, 0, κ) ≠ 0 := by
  simp [gdet, h]

private theorem hps_pencilTwo_slotPull_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (k : Fin 8) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    PencilTwo (slotPull k g P) ↔ PencilTwo P := by
  refine ⟨fun h ↦ ?_, hps_pencilTwo_slotPull hP k hg⟩
  have h1 := polyMA_slotPull hP k g
  have h2 := hps_pencilTwo_slotPull h1 k (g := (g.2.2.2, -g.2.1, -g.2.2.1, g.1))
    (by rwa [hps_gdet_adj]) h
  have h3 := hps_pencilTwo_slotPull (polyMA_slotPull h1 k _) k
    (hps_gdet_scalar (inv_ne_zero hg)) h2
  rwa [hps_slotPull_inverse hP k hg] at h3

private theorem hps_rename_inverse {σ : Fin 8 → Fin 8} (hσ : Injective σ) :
    ∃ τ : Fin 8 → Fin 8, Injective τ ∧ ∀ P : MvPolynomial (Fin 8) K, rename τ (rename σ P) = P := by
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  refine ⟨e.symm, e.symm.injective, fun P ↦ ?_⟩
  rw [rename_rename]
  have : (e.symm ∘ σ) = id := funext fun x ↦ e.symm_apply_apply x
  rw [this, rename_id_apply]

private theorem hps_pencilTwo_rename_iff {σ : Fin 8 → Fin 8} (hσ : Injective σ)
    (P : MvPolynomial (Fin 8) K) : PencilTwo (rename σ P) ↔ PencilTwo P := by
  refine ⟨fun h ↦ ?_, hps_pencilTwo_rename hσ⟩
  obtain ⟨τ, hτ, e⟩ := hps_rename_inverse (K := K) hσ
  have := hps_pencilTwo_rename hτ h
  rwa [e] at this

private theorem hps_slotSplit_slotPull_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (k : Fin 8) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    SlotSplit (slotPull k g P) ↔ SlotSplit P :=
  exists_congr fun i ↦ by rw [slotRank_slotPull hP i k hg]

private theorem hps_slotSplit_rename_iff {σ : Fin 8 → Fin 8} (hσ : Injective σ)
    (P : MvPolynomial (Fin 8) K) : SlotSplit (rename σ P) ↔ SlotSplit P := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨i', rfl⟩ := Finite.surjective_of_injective hσ i
    exact ⟨i', by rwa [slotRank_rename hσ] at hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨σ i, by rwa [slotRank_rename hσ]⟩

private theorem hps_step_iff {P P' : MvPolynomial (Fin 8) K} (h : MobStep P P') :
    (SlotSplit P ↔ SlotSplit P') ∧ (PencilTwo P ↔ PencilTwo P') := by
  cases h with
  | slot k g hg hP =>
    exact ⟨(hps_slotSplit_slotPull_iff hP k hg).symm, (hps_pencilTwo_slotPull_iff hP k hg).symm⟩
  | perm hσ hP =>
    exact ⟨(hps_slotSplit_rename_iff hσ _).symm, (hps_pencilTwo_rename_iff hσ _).symm⟩

private theorem hps_equiv_iff {P P' : MvPolynomial (Fin 8) K} (h : MobEquiv P P') :
    (SlotSplit P ↔ SlotSplit P') ∧ (PencilTwo P ↔ PencilTwo P') := by
  induction h with
  | rel x y hs => exact hps_step_iff hs
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

/-- **Splitness is a `MobEquiv` invariant** (every generating step already carries
multi-affinity, so no extra hypothesis is needed). Project-local. -/
theorem MobEquiv.slotSplit_iff {P P' : MvPolynomial (Fin 8) K} (h : MobEquiv P P') :
    SlotSplit P ↔ SlotSplit P' :=
  (hps_equiv_iff h).1

/-- **Having a two-point pencil is a `MobEquiv` invariant.** Project-local. -/
theorem MobEquiv.pencilTwo_iff {P P' : MvPolynomial (Fin 8) K} (h : MobEquiv P P') :
    PencilTwo P ↔ PencilTwo P' :=
  (hps_equiv_iff h).2

end Invariant

/-! ## The three representatives -/

section Reps

private theorem hps_slotRankOne_of_dichotomy {R : MvPolynomial (Fin 8) K}
    (h : ∀ j, bsZ j R = 0 ∨ bsDiff j R = 0) : SlotRankOne R := fun j ↦
  (h j).elim hps_finrank_pair_le_one_of_left hps_finrank_pair_le_one_of_right

private theorem hps_bsZ_homFace : bsZ 7 (homFace (1 : K) 0) = X 4 * X 5 := by
  simp [bsZ, homFace]

private theorem hps_bsDiff_homFace : bsDiff 7 (homFace (1 : K) 0) = X 1 := by
  simp [bsDiff, homFace]

/-- **Lemma (i)**: the face pairing `X₁X₇ + X₄X₅` has a two-point pencil (at slot `7`), over
every field. Project-local. -/
theorem pencilTwo_homFace_one : PencilTwo (homFace (1 : K) 0) := by
  refine ⟨7, _, Submodule.subset_span (Set.mem_insert _ _), _,
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl), ?_, ?_, ?_⟩
  · rw [hps_bsZ_homFace, hps_bsDiff_homFace]
    refine hps_linInd_of_eval ![0, 0, 0, 0, 1, 1, 0, 0] ![0, 1, 0, 0, 0, 0, 0, 0] ?_
    simp
  · rw [hps_bsZ_homFace]
    refine hps_slotRankOne_of_dichotomy fun j ↦ ?_
    fin_cases j <;> simp [bsZ, bsDiff]
  · rw [hps_bsDiff_homFace]
    refine hps_slotRankOne_of_dichotomy fun j ↦ ?_
    fin_cases j <;> simp [bsZ, bsDiff]

/-- Every slot-rank-one member of a slot pencil of `X₁ + X₄ + X₅ + X₇` has no `bsZ` component. -/
private theorem hps_faceLinear_coef (k : Fin 8) (a b : K)
    (h : SlotRankOne (a • bsZ k (X 1 + X 4 + X 5 + X 7 : MvPolynomial (Fin 8) K) +
      b • bsDiff k (X 1 + X 4 + X 5 + X 7))) : a = 0 := by
  by_contra ha
  have ha2 : -(a * a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha ha)
  -- Test slot `j ∈ {1, 4}` away from `k`, at the points `0` and `e_m`; the minor is `-a²`.
  fin_cases k
  · refine hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 0, 0, 0, 1, 0, 0, 0] ?_) (h 1)
    simp only [eval_bsZ, eval_bsDiff, map_add, smul_eval]
    convert ha2 using 1; simp
  · refine hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 0, 0, 0, 0, 1, 0, 0] ?_) (h 4)
    simp only [eval_bsZ, eval_bsDiff, map_add, smul_eval]
    convert ha2 using 1; simp; ring
  · refine hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 0, 0, 0, 1, 0, 0, 0] ?_) (h 1)
    simp only [eval_bsZ, eval_bsDiff, map_add, smul_eval]
    convert ha2 using 1; simp
  · refine hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 0, 0, 0, 1, 0, 0, 0] ?_) (h 1)
    simp only [eval_bsZ, eval_bsDiff, map_add, smul_eval]
    convert ha2 using 1; simp
  · refine hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 0, 0, 0, 0, 1, 0, 0] ?_) (h 1)
    simp only [eval_bsZ, eval_bsDiff, map_add, smul_eval]
    convert ha2 using 1; simp; ring
  · refine hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 0, 0, 0, 1, 0, 0, 0] ?_) (h 1)
    simp only [eval_bsZ, eval_bsDiff, map_add, smul_eval]
    convert ha2 using 1; simp; ring
  · refine hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 0, 0, 0, 1, 0, 0, 0] ?_) (h 1)
    simp only [eval_bsZ, eval_bsDiff, map_add, smul_eval]
    convert ha2 using 1; simp
  · refine hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 0, 0, 0, 1, 0, 0, 0] ?_) (h 1)
    simp only [eval_bsZ, eval_bsDiff, map_add, smul_eval]
    convert ha2 using 1; simp; ring

/-- **Lemma (ii)**: the linear face form `X₁ + X₄ + X₅ + X₇` (Möbius equivalent to the face
cubics) has no two-point pencil, over every field. Project-local. -/
theorem not_pencilTwo_faceLinear :
    ¬ PencilTwo (X 1 + X 4 + X 5 + X 7 : MvPolynomial (Fin 8) K) := by
  rintro ⟨k, R, hR, R', hR', hli, h1, h1'⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hR
  obtain ⟨a', b', rfl⟩ := Submodule.mem_span_pair.mp hR'
  obtain rfl := hps_faceLinear_coef k a b h1
  obtain rfl := hps_faceLinear_coef k a' b' h1'
  have hne := hli.ne_zero 0
  rw [LinearIndependent.pair_iff] at hli
  obtain ⟨hb', hb⟩ := hli b' (-b) (by simp only [zero_smul, zero_add, smul_smul, neg_mul,
    mul_comm b' b, neg_smul, add_neg_cancel])
  obtain rfl := neg_eq_zero.mp hb
  simp at hne

/-- **Lemma (iii)**: the face pairing is split (slot `0`), over every field. Project-local. -/
theorem slotSplit_homFace_one : SlotSplit (homFace (1 : K) 0) :=
  ⟨0, hps_finrank_pair_le_one_of_right (by simp [bsDiff, homFace])⟩

/-- **Lemma (iii)**: the linear face form is split (slot `0`), over every field. Project-local. -/
theorem slotSplit_faceLinear : SlotSplit (X 1 + X 4 + X 5 + X 7 : MvPolynomial (Fin 8) K) :=
  ⟨0, hps_finrank_pair_le_one_of_right (by simp [bsDiff])⟩

/-- **Lemma (iv)**: the affine representative `∑ᵢ Xᵢ` is not split, over every field.
Project-local. -/
theorem not_slotSplit_u0Rep_affine : ¬ SlotSplit (u0Rep (K := K) .affine) := by
  rintro ⟨k, hk⟩
  fin_cases k
  · exact hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![0, 1, 0, 0, 0, 0, 0, 0]
      (by simp only [u0Rep, eval_bsZ, eval_bsDiff]; simp [Fin.sum_univ_eight])) hk
  all_goals exact hps_not_slotRank_le_one (hps_linInd_of_eval 0 ![1, 0, 0, 0, 0, 0, 0, 0]
      (by simp only [u0Rep, eval_bsZ, eval_bsDiff]; simp [Fin.sum_univ_eight])) hk

end Reps

/-! ## Face cubics, face pairings and the affine class are separate -/

section Separate

private theorem hps_homCubNF_linear {P : MvPolynomial (Fin 8) K} (hP : HomCubNF P) :
    MobEquiv P (X 1 + X 4 + X 5 + X 7) :=
  Relation.EqvGen.trans _ _ _ (mobEquiv_of_homCubNF hP) mobEquiv_faceCub_one_linear

/-- **Face cubics versus face pairings**: no listed homogeneous face cubic is `MobEquiv` to a
nonzero multiple of a face pairing, over every field. Project-local; about `MobEquiv` only. -/
theorem not_mobEquiv_homCubNF_homFace {P : MvPolynomial (Fin 8) K} (hP : HomCubNF P) {κ l : K}
    (hκ : κ ≠ 0) (hl : l ≠ 0) (i : Fin 9) : ¬ MobEquiv P (C κ * homFace l i) := fun h ↦
  not_pencilTwo_faceLinear ((MobEquiv.pencilTwo_iff
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hps_homCubNF_linear hP))
      (Relation.EqvGen.trans _ _ _ h (mobEquiv_C_mul_homFace_one hκ hl i)))).mpr
      pencilTwo_homFace_one)

/-- **Face cubics versus the affine class**, over every field. Project-local; about `MobEquiv`
only. -/
theorem not_mobEquiv_homCubNF_affine {P : MvPolynomial (Fin 8) K} (hP : HomCubNF P) :
    ¬ MobEquiv P (u0Rep .affine) := fun h ↦
  not_slotSplit_u0Rep_affine ((MobEquiv.slotSplit_iff
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hps_homCubNF_linear hP)) h)).mp
      slotSplit_faceLinear)

/-- **Face pairings versus the affine class**, for every nonzero scale and placement, over every
field. Project-local; about `MobEquiv` only. -/
theorem not_mobEquiv_homFace_affine {κ l : K} (hκ : κ ≠ 0) (hl : l ≠ 0) (i : Fin 9) :
    ¬ MobEquiv (C κ * homFace l i) (u0Rep .affine) := fun h ↦
  not_slotSplit_u0Rep_affine ((MobEquiv.slotSplit_iff
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (mobEquiv_C_mul_homFace_one hκ hl i))
      h)).mp slotSplit_homFace_one)

/-- **Face cubics versus septics**: over an infinite field, no listed face cubic is `MobEquiv` to
an irreducible homogeneous multi-affine GA septic. Project-local. -/
theorem not_mobEquiv_homCubNF_septic [Infinite K] {P Q : MvPolynomial (Fin 8) K}
    (hP : HomCubNF P) (hQ : PolyMA Q) (hh : Q.IsHomogeneous 7) (hirr : Irreducible Q)
    (hga : GenericAgree (evalP Q)) : ¬ MobEquiv P Q := fun h ↦
  not_mobEquiv_homCubNF_affine hP (Relation.EqvGen.trans _ _ _ h (septic_mobEquiv_affine hQ hh hirr hga))

/-- **Face pairings versus septics**: over an infinite field, no nonzero multiple of a face
pairing is `MobEquiv` to an irreducible homogeneous multi-affine GA septic. Project-local. -/
theorem not_mobEquiv_homFace_septic [Infinite K] {κ l : K} (hκ : κ ≠ 0) (hl : l ≠ 0) (i : Fin 9)
    {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (hh : Q.IsHomogeneous 7) (hirr : Irreducible Q)
    (hga : GenericAgree (evalP Q)) : ¬ MobEquiv (C κ * homFace l i) Q := fun h ↦
  not_mobEquiv_homFace_affine hκ hl i
    (Relation.EqvGen.trans _ _ _ h (septic_mobEquiv_affine hQ hh hirr hga))

end Separate

/-! ## Five pairwise inequivalent homogeneous representatives -/

section Five

/-- **The five homogeneous kinds** separated so far. Project-local. -/
inductive HomMobKind
  | miwa
  | edge
  | face
  | cubic
  | affine
  deriving DecidableEq

/-- **Representatives**: unit Miwa, unit edge, the face pairing `X₁X₇ + X₄X₅`, the canonical face
cubic, and `∑ᵢ Xᵢ`. Project-local. -/
def homMobRep : HomMobKind → MvPolynomial (Fin 8) K
  | .miwa => u0Rep .miwa
  | .edge => u0Rep .edge
  | .face => homFace 1 0
  | .cubic => faceCub 0 (fun _ ↦ 1)
  | .affine => u0Rep .affine

private theorem hps_polyMA_homFace : PolyMA (homFace (1 : K) 0) := by
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by fin_cases v <;> simp [degreeOf_X])
  · exact (degreeOf_mul_le v _ _).trans
      ((Nat.add_le_add_right (degreeOf_C_mul_le _ v (1 : K)) _).trans
        (by fin_cases v <;> simp [degreeOf_X]))

private theorem hps_polyMA_homMobRep (a : HomMobKind) : PolyMA (homMobRep (K := K) a) := by
  cases a
  case face => exact hps_polyMA_homFace
  case cubic => exact polyMA_faceCub 0 _
  case miwa => exact (u0Family_u0Rep (K := K) .miwa).polyMA
  case edge => exact (u0Family_u0Rep (K := K) .edge).polyMA
  case affine => exact (u0Family_u0Rep (K := K) .affine).polyMA

private theorem hps_homCubNF_faceCub : HomCubNF (faceCub (K := K) 0 (fun _ ↦ 1)) :=
  ⟨0, fun _ ↦ 1, fun _ ↦ one_ne_zero, rfl, rfl⟩

private theorem hps_not_u0 {k l : U0Kind} (hkl : k ≠ l) :
    ¬ MobEquiv (u0Rep (K := K) k) (u0Rep l) := fun h ↦ hkl ((mobEquiv_u0Rep_iff k l).mp h)

private theorem hps_not_quad {k l : HomQuadMobKind} (hkl : k ≠ l) :
    ¬ MobEquiv (homQuadMobRep (K := K) k) (homQuadMobRep l) := fun h ↦
  hkl ((mobEquiv_homQuadMobRep_iff k l).mp h)

/-- **Five kinds, `MobEquiv`**: the five representatives are pairwise inequivalent, over every
field. Project-local; about `MobEquiv` only. -/
theorem mobEquiv_homMobRep_iff (a b : HomMobKind) :
    MobEquiv (homMobRep (K := K) a) (homMobRep b) ↔ a = b := by
  have sym : ∀ {P Q : MvPolynomial (Fin 8) K}, ¬ MobEquiv P Q → ¬ MobEquiv Q P :=
    fun h h' ↦ h (Relation.EqvGen.symm _ _ h')
  have me : ¬ MobEquiv (homMobRep (K := K) .miwa) (homMobRep .edge) :=
    hps_not_u0 (k := .miwa) (l := .edge) (by decide)
  have ma : ¬ MobEquiv (homMobRep (K := K) .miwa) (homMobRep .affine) :=
    hps_not_u0 (k := .miwa) (l := .affine) (by decide)
  have ea : ¬ MobEquiv (homMobRep (K := K) .edge) (homMobRep .affine) :=
    hps_not_u0 (k := .edge) (l := .affine) (by decide)
  have fm : ¬ MobEquiv (homMobRep (K := K) .face) (homMobRep .miwa) :=
    hps_not_quad (k := .face) (l := .miwa) (by decide)
  have fe : ¬ MobEquiv (homMobRep (K := K) .face) (homMobRep .edge) :=
    hps_not_quad (k := .face) (l := .edge) (by decide)
  have cm : ¬ MobEquiv (homMobRep (K := K) .cubic) (homMobRep .miwa) :=
    not_mobEquiv_homCubNF_nonaffine hps_homCubNF_faceCub .miwa (by decide)
  have ce : ¬ MobEquiv (homMobRep (K := K) .cubic) (homMobRep .edge) :=
    not_mobEquiv_homCubNF_nonaffine hps_homCubNF_faceCub .edge (by decide)
  have cf : ¬ MobEquiv (homMobRep (K := K) .cubic) (homMobRep .face) := by
    have := not_mobEquiv_homCubNF_homFace (hps_homCubNF_faceCub (K := K)) one_ne_zero
      one_ne_zero 0
    rwa [map_one, one_mul] at this
  have ca : ¬ MobEquiv (homMobRep (K := K) .cubic) (homMobRep .affine) :=
    not_mobEquiv_homCubNF_affine hps_homCubNF_faceCub
  have fa : ¬ MobEquiv (homMobRep (K := K) .face) (homMobRep .affine) := by
    have := not_mobEquiv_homFace_affine (K := K) one_ne_zero one_ne_zero 0
    rwa [map_one, one_mul] at this
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.EqvGen.refl _⟩
  cases a <;> cases b
  case miwa.miwa | edge.edge | face.face | cubic.cubic | affine.affine => rfl
  case miwa.edge => exact absurd h me
  case edge.miwa => exact absurd h (sym me)
  case miwa.affine => exact absurd h ma
  case affine.miwa => exact absurd h (sym ma)
  case edge.affine => exact absurd h ea
  case affine.edge => exact absurd h (sym ea)
  case face.miwa => exact absurd h fm
  case miwa.face => exact absurd h (sym fm)
  case face.edge => exact absurd h fe
  case edge.face => exact absurd h (sym fe)
  case cubic.miwa => exact absurd h cm
  case miwa.cubic => exact absurd h (sym cm)
  case cubic.edge => exact absurd h ce
  case edge.cubic => exact absurd h (sym ce)
  case cubic.face => exact absurd h cf
  case face.cubic => exact absurd h (sym cf)
  case cubic.affine => exact absurd h ca
  case affine.cubic => exact absurd h (sym ca)
  case face.affine => exact absurd h fa
  case affine.face => exact absurd h (sym fa)

/-- **Five kinds, declared relation**: over an infinite field, the evaluations of the five
representatives are pairwise inequivalent under `U0DeclEquiv` (via `mobEquiv_of_u0DeclEquiv`).
Project-local. -/
theorem u0DeclEquiv_homMobRep_iff [Infinite K] (a b : HomMobKind) :
    U0DeclEquiv (evalP (homMobRep (K := K) a)) (evalP (homMobRep b)) ↔ a = b :=
  ⟨fun h ↦ (mobEquiv_homMobRep_iff a b).mp
      (mobEquiv_of_u0DeclEquiv (hps_polyMA_homMobRep a) (hps_polyMA_homMobRep b) h),
    by rintro rfl; exact Relation.EqvGen.refl _⟩

end Five

/-! ## The kind of an irreducible homogeneous GA polynomial -/

section Classification

/-- **Classification by kind**: over an algebraically closed field of characteristic zero, an
irreducible multi-affine homogeneous GA polynomial of degree `2`, of degree `3` missing a slot, or
of degree `6` or `7`, is `MobEquiv` to the representative of exactly one of the five kinds.
The full-support cubic stratum and degrees `4, 5` are excluded by hypothesis. Project-local; about
`MobEquiv`, not the declared relation, O2 or BHCC. -/
theorem homogeneous_classification_homMobKind [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {m : ℕ} (hP : PolyMA P) (hh : P.IsHomogeneous m)
    (hirr : Irreducible P) (hga : GenericAgree (evalP P))
    (hm : m = 2 ∨ (m = 3 ∧ P.vars ≠ Finset.univ) ∨ m = 6 ∨ m = 7) :
    ∃! a : HomMobKind, MobEquiv P (homMobRep a) := by
  suffices h : ∃ a, MobEquiv P (homMobRep a) by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha, fun b hb ↦ (mobEquiv_homMobRep_iff b a).mp
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hb) ha)⟩
  rcases hm with rfl | ⟨rfl, hv⟩ | rfl | rfl
  · obtain ⟨k, hk, -⟩ := homogeneous_quadric_classification_mobEquiv hP hh hirr hga
    cases k
    · exact ⟨.miwa, hk⟩
    · exact ⟨.edge, hk⟩
    · exact ⟨.face, hk⟩
  · exact ⟨.cubic, homogeneous_cubic_offFullSupport_mobEquiv hP hh hirr hga hv⟩
  all_goals
    obtain ⟨k, hk, -⟩ := homogeneous_highDegree_classification_mobEquiv hP hh (by norm_num) hirr hga
    cases k
    · exact ⟨.affine, hk⟩
    · exact ⟨.miwa, hk⟩
    · exact ⟨.edge, hk⟩

end Classification

end

end IntegrableSystems.CubeType
