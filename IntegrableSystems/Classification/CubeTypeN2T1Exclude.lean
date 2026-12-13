module

public import IntegrableSystems.Classification.CubeTypeN2T1

/-!
# N2 support `{1, …, 7}`, class T1: the case `δ₃ = 0` is excluded

Blueprint chapter `Classification_CubeTypeN2T1Exclude`.

* `deS`, `deC`: the `(de)` pair `m = (diag₄₅ S, diag₄₅ C)|_{X₁ = r}`; `deDelta`: its
  `X₃`-split determinant `δ₃`; `deNS`, `deNC`: the pair `n = m|_{X₃ = s}`; `deB = n_S C - n_C S`
  and `deB₁ = deB|_{X₅=1} - deB|_{X₅=0}`.
* `diag_wedge_deS`, `deS_wedge_three`: the two wedge identities (W1), (W2).
* `exists_deS_ne_zero`, `exists_nS_ne_zero`: choosing `r, s ∈ {0, 1}`.
* `deB_eq`, `deB₁_ne_zero`: `deB = (X₅ - X₄) deB₁` with `deB₁ ≠ 0` when `δ₃ = 0`.
* `deDatum`, `deRegPoly`, `deRegPoly_ne_zero`, `deDatum_spec`: the datum `Δ₃` (lower faces
  `123, 124` solve to `d`, `234` to `e`) and its regularity certificate.
* `not_genericAgree_of_deDelta_eq_zero`: Case II (`δ₃ = 0`) fails generic agreement;
  `deDelta_ne_zero_of_genericAgree`: generic agreement forces `δ₃ ≠ 0` (Case I).

Scope: Case II (`δ₃ = 0`) only. Case I (`δ₃ ≠ 0`), the support theorem, N2, O2 and BHCC stay
open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — substitutions of one variable -/

noncomputable section Subst

variable {σ : Type*} [DecidableEq σ]

/-- A variable survives a substitution `X_u ↦ c` only from `p` (if `≠ u`) or from `c`.
Project-local. -/
theorem notMem_vars_aeval_update {k u : σ} {c p : MvPolynomial σ K} (hp : k = u ∨ k ∉ p.vars)
    (hc : k ∉ c.vars) : k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) p).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c p h) with h' | h'
  · obtain ⟨hku, hkp⟩ := Finset.mem_erase.mp h'
    rcases hp with hp | hp
    · exact hku hp
    · exact hp hkp
  · exact hc h'

/-- The substitution `X_u ↦ C c` of a polynomial affine in `X_u`. Project-local. -/
theorem AffIn.aeval_update_C {u : σ} {G : MvPolynomial σ K} (hG : AffIn u G) (c : K) :
    aeval (update (X : σ → MvPolynomial σ K) u (C c)) G =
      aeval (update (X : σ → MvPolynomial σ K) u 0) G +
        C c * (aeval (update (X : σ → MvPolynomial σ K) u 1) G -
          aeval (update (X : σ → MvPolynomial σ K) u 0) G) := by
  obtain ⟨G₀, G₁, h0, h1, rfl⟩ := hG
  simp only [map_add, map_mul, aeval_X, update_self, aeval_update_eq_self h0,
    aeval_update_eq_self h1]
  ring

end Subst

/-! ## The `(de)` pair and its split determinant -/

noncomputable section Pair

variable (R : MvPolynomial (Fin 8) K)

/-- `deS R r = diag₄₅ (slopePoly R)|_{X₁ = r}`, the slope half of the `(de)` pair. -/
def deS (r : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (C r)) (diag₄₅ (slopePoly R))

/-- `deC R r = diag₄₅ (constPoly R)|_{X₁ = r}`, the constant half of the `(de)` pair. -/
def deC (r : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (C r)) (diag₄₅ (constPoly R))

/-- `δ₃ = m|_{X₃=0} ∧ m|_{X₃=1}` for the `(de)` pair `m = (deS, deC)`. -/
def deDelta (r : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 0) (deS R r) *
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 1) (deC R r) -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 1) (deS R r) *
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 0) (deC R r)

/-- `n_S = deS R r|_{X₃ = s}`. -/
def deNS (r s : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 (C s)) (deS R r)

/-- `n_C = deC R r|_{X₃ = s}`. -/
def deNC (r s : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 (C s)) (deC R r)

/-- `B = n_S C - n_C S`. -/
def deB (r s : K) : MvPolynomial (Fin 8) K :=
  deNS R r s * constPoly R - deNC R r s * slopePoly R

/-- `B₁ = B|_{X₅=1} - B|_{X₅=0}`, the `X₅`-coefficient of `B`. -/
def deB₁ (r s : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 1) (deB R r s) -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 0) (deB R r s)

variable {R}

/-- `diag₄₅` is the substitution `X₅ ↦ X₄`. -/
theorem diag₄₅_apply (P : MvPolynomial (Fin 8) K) :
    diag₄₅ P = aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 4)) P := rfl

private theorem nm_C {k : Fin 8} (c : K) : k ∉ (C c : MvPolynomial (Fin 8) K).vars := by
  simp

private theorem nm_X' {k w : Fin 8} (h : k ≠ w) : k ∉ (X w : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

private theorem nm_diag {k : Fin 8} (hk : k ≠ 4) {P : MvPolynomial (Fin 8) K}
    (h : k = 5 ∨ k ∉ P.vars) : k ∉ (diag₄₅ P).vars := by
  rw [diag₄₅_apply]; exact notMem_vars_aeval_update h (nm_X' hk)

private theorem seven_nm_slope : (7 : Fin 8) ∉ (slopePoly R).vars := fun h ↦ by
  simpa using vars_slopePoly_subset R h

private theorem seven_nm_const : (7 : Fin 8) ∉ (constPoly R).vars := fun h ↦ by
  simpa using vars_constPoly_subset R h

/-- **Variables of `deS`**: free of `X₁, X₅, X₇`. -/
theorem notMem_vars_deS (r : K) :
    (1 : Fin 8) ∉ (deS R r).vars ∧ (5 : Fin 8) ∉ (deS R r).vars ∧
      (7 : Fin 8) ∉ (deS R r).vars :=
  ⟨notMem_vars_aeval_update (Or.inl rfl) (nm_C r),
    notMem_vars_aeval_update (Or.inr (nm_diag (by decide) (Or.inl rfl))) (nm_C r),
    notMem_vars_aeval_update (Or.inr (nm_diag (by decide) (Or.inr seven_nm_slope))) (nm_C r)⟩

/-- **Variables of `deC`**: free of `X₁, X₅, X₇`. -/
theorem notMem_vars_deC (r : K) :
    (1 : Fin 8) ∉ (deC R r).vars ∧ (5 : Fin 8) ∉ (deC R r).vars ∧
      (7 : Fin 8) ∉ (deC R r).vars :=
  ⟨notMem_vars_aeval_update (Or.inl rfl) (nm_C r),
    notMem_vars_aeval_update (Or.inr (nm_diag (by decide) (Or.inl rfl))) (nm_C r),
    notMem_vars_aeval_update (Or.inr (nm_diag (by decide) (Or.inr seven_nm_const))) (nm_C r)⟩

private theorem affIn_diag {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {u : Fin 8} (hu : u ≠ 5)
    (hu4 : u ≠ 4) : AffIn u (diag₄₅ P) := by
  rw [diag₄₅_apply]; exact (affIn_of_polyMA hP u).aeval_update hu (nm_X' hu4)

private theorem affIn_sub1 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (r : K) :
    AffIn 3 (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (C r)) (diag₄₅ P)) :=
  (affIn_diag hP (by decide) (by decide)).aeval_update (by decide) (nm_C r)

/-- **`deS` is affine in `X₃`**. -/
theorem affIn_deS (hR : PolyMA R) (r : K) : AffIn 3 (deS R r) :=
  affIn_sub1 (polyMA_slopePoly hR) r

/-- **`deC` is affine in `X₃`**. -/
theorem affIn_deC (hR : PolyMA R) (r : K) : AffIn 3 (deC R r) :=
  affIn_sub1 (polyMA_constPoly hR) r

/-- **Variables of `n = m|_{X₃=s}`**: free of `X₁, X₃, X₅, X₇`. -/
theorem notMem_vars_deN (r s : K) {k : Fin 8} (hk : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) :
    k ∉ (deNS R r s).vars ∧ k ∉ (deNC R r s).vars := by
  obtain ⟨a1, a5, a7⟩ := notMem_vars_deS (R := R) r
  obtain ⟨b1, b5, b7⟩ := notMem_vars_deC (R := R) r
  refine ⟨notMem_vars_aeval_update ?_ (nm_C s), notMem_vars_aeval_update ?_ (nm_C s)⟩ <;>
    rcases hk with rfl | rfl | rfl | rfl <;> simp_all

/-! ### The two wedge identities -/

private theorem split1_nm :
    (1 : Fin 8) ∉ (splitA₀ R 1).vars ∧ (1 : Fin 8) ∉ (splitA₁ R 1).vars ∧
      (1 : Fin 8) ∉ (splitB₀ R 1).vars ∧ (1 : Fin 8) ∉ (splitB₁ R 1).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := 1)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    [have := h1 h; have := h2 h; have := h3 h; have := h4 h] <;> simp at this

/-- **(W1)**: `diag₄₅(S) deC - diag₄₅(C) deS = (r - X₁) diag₄₅ D₁`. -/
theorem diag_wedge_deS (hR : PolyMA R) (r : K) :
    diag₄₅ (slopePoly R) * deC R r - diag₄₅ (constPoly R) * deS R r =
      (C r - X 1) * diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) := by
  obtain ⟨a0, a1, b0, b1⟩ := split1_nm (R := R)
  have fix : ∀ {P : MvPolynomial (Fin 8) K}, (1 : Fin 8) ∉ P.vars →
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (C r)) (diag₄₅ P) = diag₄₅ P :=
    fun hP ↦ aeval_update_eq_self (nm_diag (by decide) (Or.inr hP)) _
  have d1 : diag₄₅ (X 1 : MvPolynomial (Fin 8) K) = X 1 := by
    rw [diag₄₅_apply, aeval_X, update_of_ne (by decide)]
  rw [deS, deC, slopePoly_eq_split hR (t := 1) (by decide),
    constPoly_eq_split hR (t := 1) (by decide)]
  simp only [map_add, map_mul, map_sub, d1, fix a0, fix a1, fix b0, fix b1, aeval_X,
    update_self]
  ring

/-- **(W2)**: `m ∧ n = (s - X₃) δ₃` for `n = m|_{X₃ = s}`. -/
theorem deS_wedge_three (hR : PolyMA R) (r s : K) :
    deS R r * deNC R r s - deC R r * deNS R r s = (C s - X 3) * deDelta R r := by
  have eS := (affIn_deS hR r).eq_coef
  have eC := (affIn_deC hR r).eq_coef
  rw [deNC, deNS, (affIn_deS hR r).aeval_update_C, (affIn_deC hR r).aeval_update_C, deDelta]
  set S0 := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 0) (deS R r)
  set S1 := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 1) (deS R r)
  set C0 := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 0) (deC R r)
  set C1 := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 1) (deC R r)
  rw [eS, eC]
  ring

/-! ### Choosing `r` and `s` -/

open Classical in
private theorem exists_ne_zero_of_affIn {u : Fin 8} {G : MvPolynomial (Fin 8) K}
    (hG : AffIn u G) (h0 : G ≠ 0) :
    ∃ c ∈ ({0, 1} : Finset K),
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) u (C c)) G ≠ 0 := by
  by_contra hc
  push Not at hc
  have e0 := hc 0 (by simp)
  have e1 := hc 1 (by simp)
  rw [hG.aeval_update_C] at e0 e1
  apply h0
  rw [hG.eq_coef]
  simp only [map_zero, map_one, zero_mul, add_zero, one_mul] at e0 e1
  rw [e0] at e1 ⊢
  simp only [sub_zero, zero_add] at e1 ⊢
  rw [e1, mul_zero]

open Classical in
/-- **Choosing `r`**: if `diag₄₅ S ≠ 0`, some `r ∈ {0, 1}` has `deS R r ≠ 0`. -/
theorem exists_deS_ne_zero (hR : PolyMA R) (h : diag₄₅ (slopePoly R) ≠ 0) :
    ∃ r ∈ ({0, 1} : Finset K), deS R r ≠ 0 :=
  exists_ne_zero_of_affIn (affIn_diag (polyMA_slopePoly hR) (by decide) (by decide)) h

open Classical in
/-- **Choosing `s`**: if `deS R r ≠ 0`, some `s ∈ {0, 1}` has `n_S = deS R r|_{X₃=s} ≠ 0`. -/
theorem exists_nS_ne_zero (hR : PolyMA R) {r : K} (h : deS R r ≠ 0) :
    ∃ s ∈ ({0, 1} : Finset K), deNS R r s ≠ 0 :=
  exists_ne_zero_of_affIn (affIn_deS hR r) h

/-! ### `B` is divisible by `X₅ - X₄` -/

/-- **`B = (X₅ - X₄) B₁`**: for multi-affine `R` with `diag₄₅ D₁ = 0`, `deS R r ≠ 0` and
`δ₃ = 0`, `diag₄₅ B = 0` and `B = (X₅ - X₄) B₁` for every `s`. -/
theorem deB_eq (hR : PolyMA R)
    (hD : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0) {r : K}
    (hm : deS R r ≠ 0) (hδ : deDelta R r = 0) (s : K) :
    diag₄₅ (deB R r s) = 0 ∧ deB R r s = (X 5 - X 4) * deB₁ R r s := by
  have w1 := diag_wedge_deS hR r
  rw [hD, mul_zero] at w1
  have w2 := deS_wedge_three hR r s
  rw [hδ, mul_zero] at w2
  have key : diag₄₅ (slopePoly R) * deNC R r s - diag₄₅ (constPoly R) * deNS R r s = 0 := by
    have : deS R r * (diag₄₅ (slopePoly R) * deNC R r s -
        diag₄₅ (constPoly R) * deNS R r s) = 0 := by
      linear_combination diag₄₅ (slopePoly R) * w2 + deNS R r s * w1
    exact (mul_eq_zero.mp this).resolve_left hm
  obtain ⟨n5S, n5C⟩ := notMem_vars_deN (R := R) r s (k := 5) (by decide)
  have fS : diag₄₅ (deNS R r s) = deNS R r s := by
    rw [diag₄₅_apply]; exact aeval_update_eq_self n5S _
  have fC : diag₄₅ (deNC R r s) = deNC R r s := by
    rw [diag₄₅_apply]; exact aeval_update_eq_self n5C _
  have hdB : diag₄₅ (deB R r s) = 0 := by
    rw [deB, map_sub, map_mul, map_mul, fS, fC]
    linear_combination -key
  have hA : AffIn 5 (deB R r s) :=
    ((affIn_of_polyMA (polyMA_constPoly hR) 5).mul_left n5S).sub
      ((affIn_of_polyMA (polyMA_slopePoly hR) 5).mul_left n5C)
  obtain ⟨B₀, B₁, h0, h1, hBe⟩ := hA
  have e1 : deB₁ R r s = B₁ := by
    rw [deB₁, hBe]
    simp only [map_add, map_mul, aeval_X, update_self, aeval_update_eq_self h0,
      aeval_update_eq_self h1]
    ring
  have hd : B₀ + X 4 * B₁ = 0 := by
    have := hdB
    rw [hBe, map_add, map_mul, diag₄₅_apply, diag₄₅_apply, diag₄₅_apply, aeval_X, update_self,
      aeval_update_eq_self h0, aeval_update_eq_self h1] at this
    exact this
  refine ⟨hdB, ?_⟩
  rw [e1, hBe]
  linear_combination hd

/-- **`B₁ ≠ 0`**: if moreover `R` is irreducible with `X₁, X₇ ∈ vars R` and `n_S ≠ 0`, then
`deB₁ R r s ≠ 0` (Lemma Γ, `false_of_common_diag_root`). -/
theorem deB₁_ne_zero (hirr : Irreducible R) (hR : PolyMA R) (h1 : (1 : Fin 8) ∈ R.vars)
    (h7 : (7 : Fin 8) ∈ R.vars)
    (hD : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0) {r s : K}
    (hm : deS R r ≠ 0) (hδ : deDelta R r = 0) (hn : deNS R r s ≠ 0) : deB₁ R r s ≠ 0 := by
  intro h0
  have e := (deB_eq hR hD hm hδ s).2
  rw [h0, mul_zero] at e
  have eB : deNS R r s * constPoly R - deNC R r s * slopePoly R = 0 := e
  obtain ⟨a1, b1⟩ := notMem_vars_deN (R := R) r s (k := 1) (by decide)
  obtain ⟨a5, b5⟩ := notMem_vars_deN (R := R) r s (k := 5) (by decide)
  obtain ⟨a7, b7⟩ := notMem_vars_deN (R := R) r s (k := 7) (by decide)
  exact false_of_common_diag_root hirr hR h1 h7 ⟨b1, b5, b7⟩ ⟨a1, a5, a7⟩ (Or.inr hn)
    (by rw [eB, map_zero]) (by rw [eB, map_zero])

end Pair

/-! ## Project-local Mathlib supplement — the datum `Δ₃` and its regularity certificate

Parameter ring `K[X₀, …, X₁₅]`: `0 … 10` the initial coordinates
`x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄` (the order of `initialOfCoords`), `11 = d`,
`12 = e`, `13, 14, 15` spare. -/

noncomputable section Datum

/-- Slots of the lower face `234` with top `e` (coordinate `12`). -/
def c₂₃₄e : Fin 8 → Fin 16 := ![0, 2, 3, 4, 8, 9, 10, 12]
/-- Slots of the upper face `U₂` (slots `5, 7` go to spare coordinates). -/
def cU₂ : Fin 8 → Fin 16 := ![2, 5, 8, 9, 11, 14, 12, 13]
/-- Slots of the upper face `U₃` (slots `5, 7` go to spare coordinates). -/
def cU₃ : Fin 8 → Fin 16 := ![3, 6, 8, 10, 11, 14, 12, 13]

theorem c₂₃₄e_injective : Injective c₂₃₄e := by decide
theorem cU₂_injective : Injective cU₂ := by decide
theorem cU₃_injective : Injective cU₃ := by decide

variable (R : MvPolynomial (Fin 8) K)

/-- Numerator of the slot-`u` root: `A₀ X₇ + B₀` (split of `R` at `u`). -/
def deRootN (u : Fin 8) : MvPolynomial (Fin 8) K := splitA₀ R u * X 7 + splitB₀ R u
/-- Denominator of the slot-`u` root: `A₁ X₇ + B₁` (split of `R` at `u`). -/
def deRootH (u : Fin 8) : MvPolynomial (Fin 8) K := splitA₁ R u * X 7 + splitB₁ R u
/-- The split determinant `D_u(R)`. -/
def deSplitD (u : Fin 8) : MvPolynomial (Fin 8) K :=
  splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u

/-- `N₁₃ = c₁₂₃ N₅`. -/
def deN₁₃ : MvPolynomial (Fin 16) K := rename t0c₁₂₃ (deRootN R 5)
/-- `h₁₃ = c₁₂₃ h₅`. -/
def deH₁₃ : MvPolynomial (Fin 16) K := rename t0c₁₂₃ (deRootH R 5)
/-- `N₁₄ = c₁₂₄ N₅`. -/
def deN₁₄ : MvPolynomial (Fin 16) K := rename t0c₁₂₄ (deRootN R 5)
/-- `h₁₄ = c₁₂₄ h₅`. -/
def deH₁₄ : MvPolynomial (Fin 16) K := rename t0c₁₂₄ (deRootH R 5)
/-- `N₃₄ = c₂₃₄ᵉ N₆`. -/
def deN₃₄ : MvPolynomial (Fin 16) K := rename c₂₃₄e (deRootN R 6)
/-- `h₃₄ = c₂₃₄ᵉ h₆`. -/
def deH₃₄ : MvPolynomial (Fin 16) K := rename c₂₃₄e (deRootH R 6)

/-- The point `z` with `x₃₄ = -N₃₄/h₃₄`, `x₁₃ = -N₁₃/h₁₃`, `x₁₄ = -N₁₄/h₁₄` (all read at `z`). -/
def dePt (z : Fin 16 → K) : Fin 16 → K :=
  update (update (update z 10 (-eval z (deN₃₄ R) / eval z (deH₃₄ R))) 6
    (-eval z (deN₁₃ R) / eval z (deH₁₃ R))) 7 (-eval z (deN₁₄ R) / eval z (deH₁₄ R))

/-- **The datum `Δ₃(z)`**: coordinates of `dePt R z`. Project-local. -/
def deDatum (z : Fin 16 → K) : Initial K :=
  initialOfCoords fun i : Fin 11 ↦ dePt R z (Fin.castLE (by norm_num) i)

/-- The triple cleared substitution `x₁₄`, then `x₁₃`, then `x₃₄` of `c₁₃₄ P` (F7, F8). -/
def deF7 (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (hsub (rename t0c₁₃₄ P) 7 (deN₁₄ R) (deH₁₄ R)) 6 (deN₁₃ R) (deH₁₃ R)) 10
    (deN₃₄ R) (deH₃₄ R)

/-- The double cleared substitution `x₃₄`, then `x₁₃` of `c_{U₃} P` (F11). -/
def deF11 (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (rename cU₃ P) 10 (deN₃₄ R) (deH₃₄ R)) 6 (deN₁₃ R) (deH₁₃ R)

/-- **The regularity certificate** `F1 ⋯ F11` of the datum `Δ₃`. Project-local. -/
def deRegPoly (r s : K) : MvPolynomial (Fin 16) K :=
  deH₁₃ R * deH₁₄ R * deH₃₄ R * rename t0c₁₂₃ (deSplitD R 5) * rename t0c₁₂₄ (deSplitD R 5) *
    rename c₂₃₄e (deSplitD R 6) * deF7 R (slopePoly R) * deF7 R R *
    rename cU₂ (diag₄₅ (slopePoly R)) * rename cU₂ (deS R r) * deF11 R (deB₁ R r s)

variable {R}

private theorem nm_mul' {σ : Type*} [DecidableEq σ] {k : σ} {p q : MvPolynomial σ K}
    (hp : k ∉ p.vars) (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦
  (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

private theorem nm_sub' {σ : Type*} [DecidableEq σ] {k : σ} {p q : MvPolynomial σ K}
    (hp : k ∉ p.vars) (hq : k ∉ q.vars) : k ∉ (p - q).vars := fun h ↦
  (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq

/-- The slot-`u` root data split in `X₇` with determinant `D_u`. Project-local. -/
theorem splitPair_seven_root (hirr : Irreducible R) (hR : PolyMA R) (h7 : R.degreeOf 7 = 1)
    {u : Fin 8} (hu7 : u ≠ 7) (hu : u ∈ R.vars) : SplitPair 7 (deRootN R u) (deRootH R u) := by
  obtain ⟨a0, a1, b0, b1⟩ := vars_split_subset (R := R) (t := u)
  have nm : ∀ p : MvPolynomial (Fin 8) K, p.vars ⊆ (R.vars.erase u).erase 7 →
      (7 : Fin 8) ∉ p.vars := fun p hp hm ↦ by simpa using hp hm
  refine ⟨splitB₀ R u, splitA₀ R u, splitB₁ R u, splitA₁ R u, nm _ b0, nm _ a0, nm _ b1,
    nm _ a1, by rw [deRootN]; ring, by rw [deRootH]; ring, ?_⟩
  intro h
  exact splitDet_ne_zero hirr hR h7 hu7 hu (by linear_combination h)

/-- `deB₁` is affine in `X₁` and `X₃`. Project-local. -/
theorem affIn_deB₁ (hR : PolyMA R) (r s : K) {k : Fin 8} (hk : k = 1 ∨ k = 3) :
    AffIn k (deB₁ R r s) := by
  have hk5 : k ≠ 5 := by rcases hk with rfl | rfl <;> decide
  obtain ⟨nS, nC⟩ := notMem_vars_deN (R := R) r s (k := k) (by rcases hk with rfl | rfl <;> simp)
  have hB : AffIn k (deB R r s) :=
    ((affIn_of_polyMA (polyMA_constPoly hR) k).mul_left nS).sub
      ((affIn_of_polyMA (polyMA_slopePoly hR) k).mul_left nC)
  exact (hB.aeval_update hk5 (by simp)).sub (hB.aeval_update hk5 (by simp))

/-- `deB₁` is free of `X₅` and `X₇`. Project-local. -/
theorem notMem_vars_deB₁ (r s : K) :
    (5 : Fin 8) ∉ (deB₁ R r s).vars ∧ (7 : Fin 8) ∉ (deB₁ R r s).vars := by
  obtain ⟨nS, nC⟩ := notMem_vars_deN (R := R) r s (k := 7) (by simp)
  have h7 : (7 : Fin 8) ∉ (deB R r s).vars :=
    nm_sub' (nm_mul' nS seven_nm_const) (nm_mul' nC seven_nm_slope)
  exact ⟨nm_sub' (notMem_vars_aeval_update (Or.inl rfl) (by simp))
      (notMem_vars_aeval_update (Or.inl rfl) (by simp)),
    nm_sub' (notMem_vars_aeval_update (Or.inr h7) (by simp))
      (notMem_vars_aeval_update (Or.inr h7) (by simp))⟩

section Full

variable (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
include hirr hR hvars

private theorem sp_slot {u w : Fin 8} (hu7 : u ≠ 7) (hw7 : w ≠ 7) (huw : u ≠ w) (hu0 : u ≠ 0)
    (hw0 : w ≠ 0) : SplitPair w (deRootN R u) (deRootH R u) :=
  splitPair_slot hirr hR hu7 hw7 huw (by rw [hvars]; fin_cases u <;> simp_all)
    (by rw [hvars]; fin_cases w <;> simp_all)

/-- **`deRegPoly ≠ 0`**: for irreducible multi-affine `R` with `vars R = {1, …, 7}`,
`deS R r ≠ 0` and `deB₁ R r s ≠ 0`. Project-local. -/
theorem deRegPoly_ne_zero {r s : K} (hm : deS R r ≠ 0) (hB : deB₁ R r s ≠ 0) :
    deRegPoly R r s ≠ 0 := by
  have h7 := degreeOf_seven_of_full hR hvars
  have hm' : ∀ w : Fin 8, w ≠ 0 → w ∈ R.vars := fun w hw ↦ by
    rw [hvars]; fin_cases w <;> simp_all
  have hS := slopePoly_ne_zero_of_full hR hvars
  have hR0 : R ≠ 0 := hirr.ne_zero
  have ren : ∀ {c : Fin 8 → Fin 16}, Injective c → ∀ {F : MvPolynomial (Fin 8) K}, F ≠ 0 →
      rename c F ≠ 0 := fun hc F hF h0 ↦ hF (rename_injective _ hc (by rw [h0, map_zero]))
  have nm : ∀ {c : Fin 8 → Fin 16} {k : Fin 16}, (∀ i, c i ≠ k) →
      ∀ F : MvPolynomial (Fin 8) K, k ∉ (rename c F).vars :=
    fun hk F ↦ notMem_vars_rename_of_forall_ne hk F
  have hD : ∀ u : Fin 8, u ≠ 7 → u ≠ 0 → deSplitD R u ≠ 0 := fun u hu7 hu0 ↦
    splitDet_ne_zero hirr hR h7 hu7 (hm' u hu0)
  -- split pairs of the root data
  have s14 : SplitPair (9 : Fin 16) (deN₁₄ R) (deH₁₄ R) :=
    splitPair_rename t0c₁₂₄_injective
      (sp_slot hirr hR hvars (u := 5) (w := 6) (by decide) (by decide) (by decide) (by decide)
        (by decide))
  have s13 : SplitPair (8 : Fin 16) (deN₁₃ R) (deH₁₃ R) :=
    splitPair_rename t0c₁₂₃_injective
      (sp_slot hirr hR hvars (u := 5) (w := 6) (by decide) (by decide) (by decide) (by decide)
        (by decide))
  have s13' : SplitPair (5 : Fin 16) (deN₁₃ R) (deH₁₃ R) :=
    splitPair_rename t0c₁₂₃_injective
      (sp_slot hirr hR hvars (u := 5) (w := 4) (by decide) (by decide) (by decide) (by decide)
        (by decide))
  have s34 : SplitPair (12 : Fin 16) (deN₃₄ R) (deH₃₄ R) :=
    splitPair_rename c₂₃₄e_injective
      (splitPair_seven_root hirr hR h7 (u := 6) (by decide) (hm' 6 (by decide)))
  have s34' : SplitPair (9 : Fin 16) (deN₃₄ R) (deH₃₄ R) :=
    splitPair_rename c₂₃₄e_injective
      (sp_slot hirr hR hvars (u := 6) (w := 5) (by decide) (by decide) (by decide) (by decide)
        (by decide))
  -- F7, F8
  have f7 : ∀ {P : MvPolynomial (Fin 8) K}, PolyMA P → P ≠ 0 → deF7 R P ≠ 0 := by
    intro P hP hP0
    have a : ∀ w : Fin 8, AffIn (t0c₁₃₄ w) (rename t0c₁₃₄ P) :=
      fun w ↦ affIn_rename t0c₁₃₄_injective (affIn_of_polyMA hP w)
    have i1 := hsub_ne_zero (a 5) (nm (k := 9) (by decide) P) s14 (ren t0c₁₃₄_injective hP0)
    have a6 : AffIn (6 : Fin 16) (hsub (rename t0c₁₃₄ P) 7 (deN₁₄ R) (deH₁₄ R)) :=
      affIn_hsub (by decide) (a 4) (nm (by decide) _) (nm (by decide) _)
    have i2 := hsub_ne_zero a6
      (notMem_vars_hsub (nm (k := 8) (by decide) P) (nm (by decide) _) (nm (by decide) _)) s13 i1
    have a10 : AffIn (10 : Fin 16) (hsub (hsub (rename t0c₁₃₄ P) 7 (deN₁₄ R) (deH₁₄ R)) 6
        (deN₁₃ R) (deH₁₃ R)) :=
      affIn_hsub (by decide) (affIn_hsub (by decide) (a 6) (nm (by decide) _) (nm (by decide) _))
        (nm (by decide) _) (nm (by decide) _)
    exact hsub_ne_zero a10 (notMem_vars_hsub (notMem_vars_hsub (nm (k := 12) (by decide) P)
      (nm (by decide) _) (nm (by decide) _)) (nm (by decide) _) (nm (by decide) _)) s34 i2
  -- F11
  have f11 : deF11 R (deB₁ R r s) ≠ 0 := by
    have a10 : AffIn (cU₃ 3) (rename cU₃ (deB₁ R r s)) :=
      affIn_rename cU₃_injective (affIn_deB₁ hR r s (Or.inr rfl))
    have a6 : AffIn (cU₃ 1) (rename cU₃ (deB₁ R r s)) :=
      affIn_rename cU₃_injective (affIn_deB₁ hR r s (Or.inl rfl))
    have i1 := hsub_ne_zero a10 (nm (k := 9) (by decide) _) s34' (ren cU₃_injective hB)
    have a6' : AffIn (6 : Fin 16) (hsub (rename cU₃ (deB₁ R r s)) 10 (deN₃₄ R) (deH₃₄ R)) :=
      affIn_hsub (by decide) a6 (nm (by decide) _) (nm (by decide) _)
    exact hsub_ne_zero a6' (notMem_vars_hsub (nm (k := 5) (by decide) _) (nm (by decide) _)
      (nm (by decide) _)) s13' i1
  have hdS : diag₄₅ (slopePoly R) ≠ 0 := fun h ↦ hm (by rw [deS, h, map_zero])
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero s13.h_ne_zero s14.h_ne_zero)
    s34.h_ne_zero) (ren t0c₁₂₃_injective (hD 5 (by decide) (by decide))))
    (ren t0c₁₂₄_injective (hD 5 (by decide) (by decide))))
    (ren c₂₃₄e_injective (hD 6 (by decide) (by decide))))
    (f7 (polyMA_slopePoly hR) hS)) (f7 hR hR0)) (ren cU₂_injective hdS))
    (ren cU₂_injective hm)) f11

end Full

/-! ### The datum on the regular locus -/

private theorem nmr {c : Fin 8 → Fin 16} {k : Fin 16} (hk : ∀ i, c i ≠ k)
    (F : MvPolynomial (Fin 8) K) : k ∉ (rename c F).vars :=
  notMem_vars_rename_of_forall_ne hk F

private theorem lower_slot' (hR : PolyMA R) {u : Fin 8} (hu : u ≠ 7) {c : Fin 8 → Fin 16}
    {t : Fin 16} (hc : c 7 = t) (z : Fin 16 → K) (hh : eval z (rename c (deRootH R u)) ≠ 0)
    (hD : eval z (rename c (deSplitD R u)) ≠ 0) :
    slope (evalP R) (update (z ∘ c) u (-eval z (rename c (deRootN R u)) /
        eval z (rename c (deRootH R u)))) ≠ 0 ∧
      solve (evalP R) (update (z ∘ c) u (-eval z (rename c (deRootN R u)) /
        eval z (rename c (deRootH R u)))) = z t := by
  have h7 : (z ∘ c) 7 = z t := by simp [hc]
  have hh' : eval (z ∘ c) (splitA₁ R u) * z t + eval (z ∘ c) (splitB₁ R u) ≠ 0 := by
    simpa [eval_rename, deRootH, hc] using hh
  have hD' : eval (z ∘ c) (splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u) ≠ 0 := by
    simpa [eval_rename, deSplitD] using hD
  have e : -eval z (rename c (deRootN R u)) / eval z (rename c (deRootH R u)) =
      slotRoot R u (z ∘ c) (z t) := by
    simp only [slotRoot, eval_rename, deRootN, deRootH, map_add, map_mul, eval_X, h7]
  rw [e]
  refine ⟨?_, solve_update_slotRoot hR hu _ hh' hD'⟩
  rw [slope_update_slotRoot hR hu _ hh']
  exact div_ne_zero hD' hh'

theorem dePt_comp₁₂₃ (z : Fin 16 → K) :
    dePt R z ∘ t0c₁₂₃ = update (z ∘ t0c₁₂₃) 5 (-eval z (deN₁₃ R) / eval z (deH₁₃ R)) := by
  funext j; fin_cases j <;> simp [dePt, t0c₁₂₃]

theorem dePt_comp₁₂₄ (z : Fin 16 → K) :
    dePt R z ∘ t0c₁₂₄ = update (z ∘ t0c₁₂₄) 5 (-eval z (deN₁₄ R) / eval z (deH₁₄ R)) := by
  funext j; fin_cases j <;> simp [dePt, t0c₁₂₄]

theorem dePt_comp₂₃₄ (z : Fin 16 → K) :
    dePt R z ∘ c₂₃₄e = update (z ∘ c₂₃₄e) 6 (-eval z (deN₃₄ R) / eval z (deH₃₄ R)) := by
  funext j; fin_cases j <;> simp [dePt, c₂₃₄e]

theorem deDatum_faceLower₁₂₃ (z : Fin 16 → K) :
    (deDatum R z).faceLower₁₂₃ = update (dePt R z ∘ t0c₁₂₃) 7 0 := by
  funext j; fin_cases j <;> rfl

theorem deDatum_faceLower₁₂₄ (z : Fin 16 → K) :
    (deDatum R z).faceLower₁₂₄ = update (dePt R z ∘ t0c₁₂₄) 7 0 := by
  funext j; fin_cases j <;> rfl

theorem deDatum_faceLower₁₃₄ (z : Fin 16 → K) :
    (deDatum R z).faceLower₁₃₄ = update (dePt R z ∘ t0c₁₃₄) 7 0 := by
  funext j; fin_cases j <;> rfl

theorem deDatum_faceLower₂₃₄ (z : Fin 16 → K) :
    (deDatum R z).faceLower₂₃₄ = update (dePt R z ∘ c₂₃₄e) 7 0 := by
  funext j; fin_cases j <;> rfl

/-- Evaluation of the triple cleared substitution. Project-local. -/
theorem eval_deF7 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {z : Fin 16 → K}
    (h13 : eval z (deH₁₃ R) ≠ 0) (h14 : eval z (deH₁₄ R) ≠ 0) (h34 : eval z (deH₃₄ R) ≠ 0) :
    eval z (deF7 R P) = eval z (deH₃₄ R) * (eval z (deH₁₃ R) *
      (eval z (deH₁₄ R) * eval (dePt R z ∘ t0c₁₃₄) P)) := by
  have a : ∀ w : Fin 8, AffIn (t0c₁₃₄ w) (rename t0c₁₃₄ P) :=
    fun w ↦ affIn_rename t0c₁₃₄_injective (affIn_of_polyMA hP w)
  have a6 : AffIn (6 : Fin 16) (hsub (rename t0c₁₃₄ P) 7 (deN₁₄ R) (deH₁₄ R)) :=
    affIn_hsub (by decide) (a 4) (nmr (by decide) _) (nmr (by decide) _)
  have a10 : AffIn (10 : Fin 16) (hsub (hsub (rename t0c₁₃₄ P) 7 (deN₁₄ R) (deH₁₄ R)) 6
      (deN₁₃ R) (deH₁₃ R)) :=
    affIn_hsub (by decide) (affIn_hsub (by decide) (a 6) (nmr (by decide) _) (nmr (by decide) _))
      (nmr (by decide) _) (nmr (by decide) _)
  have n10H13 : (10 : Fin 16) ∉ (deH₁₃ R).vars := nmr (by decide) _
  have n10N13 : (10 : Fin 16) ∉ (deN₁₃ R).vars := nmr (by decide) _
  have n10H14 : (10 : Fin 16) ∉ (deH₁₄ R).vars := nmr (by decide) _
  have n10N14 : (10 : Fin 16) ∉ (deN₁₄ R).vars := nmr (by decide) _
  have n6H14 : (6 : Fin 16) ∉ (deH₁₄ R).vars := nmr (by decide) _
  have n6N14 : (6 : Fin 16) ∉ (deN₁₄ R).vars := nmr (by decide) _
  have a7 : AffIn (7 : Fin 16) (rename t0c₁₃₄ P) := a 5
  rw [deF7, eval_hsub a10 h34,
    eval_hsub a6 (by rw [eval_update_of_notMem_vars n10H13]; exact h13),
    eval_hsub a7 (by
      rw [eval_update_of_notMem_vars n6H14, eval_update_of_notMem_vars n10H14]; exact h14)]
  simp only [eval_update_of_notMem_vars n10H13, eval_update_of_notMem_vars n10N13,
    eval_update_of_notMem_vars n6H14, eval_update_of_notMem_vars n10H14,
    eval_update_of_notMem_vars n6N14, eval_update_of_notMem_vars n10N14, eval_rename]
  rfl

/-- Evaluation of the double cleared substitution. Project-local. -/
theorem eval_deF11 {P : MvPolynomial (Fin 8) K} (h1 : AffIn 1 P) (h3 : AffIn 3 P)
    {z : Fin 16 → K} (h13 : eval z (deH₁₃ R) ≠ 0) (h34 : eval z (deH₃₄ R) ≠ 0) :
    eval z (deF11 R P) = eval z (deH₁₃ R) * (eval z (deH₃₄ R) *
      eval (update (update z 6 (-eval z (deN₁₃ R) / eval z (deH₁₃ R))) 10
        (-eval z (deN₃₄ R) / eval z (deH₃₄ R)) ∘ cU₃) P) := by
  have a10 : AffIn (10 : Fin 16) (rename cU₃ P) := affIn_rename cU₃_injective h3
  have a6 : AffIn (6 : Fin 16) (rename cU₃ P) := affIn_rename cU₃_injective h1
  have a6' : AffIn (6 : Fin 16) (hsub (rename cU₃ P) 10 (deN₃₄ R) (deH₃₄ R)) :=
    affIn_hsub (by decide) a6 (nmr (by decide) _) (nmr (by decide) _)
  have n6H34 : (6 : Fin 16) ∉ (deH₃₄ R).vars := nmr (by decide) _
  have n6N34 : (6 : Fin 16) ∉ (deN₃₄ R).vars := nmr (by decide) _
  rw [deF11, eval_hsub a6' h13,
    eval_hsub a10 (by rw [eval_update_of_notMem_vars n6H34]; exact h34)]
  simp only [eval_update_of_notMem_vars n6H34, eval_update_of_notMem_vars n6N34, eval_rename]

private theorem eval_congr_off57 {P : MvPolynomial (Fin 8) K} (h5 : (5 : Fin 8) ∉ P.vars)
    (h7 : (7 : Fin 8) ∉ P.vars) {f g : Fin 8 → K}
    (h : ∀ j : Fin 8, j ≠ 5 → j ≠ 7 → f j = g j) : eval f P = eval g P :=
  evalP_congr_vars (P := P) fun v hv ↦ h v (fun e ↦ h5 (e ▸ hv)) (fun e ↦ h7 (e ▸ hv))

private theorem agree_U₂ {z : Fin 16 → K} (e123 : (deDatum R z).x₁₂₃ (evalP R) = z 11)
    (e234 : (deDatum R z).x₂₃₄ (evalP R) = z 12) (j : Fin 8) (h5 : j ≠ 5) (h7 : j ≠ 7) :
    (z ∘ cU₂) j = (deDatum R z).faceUpper₂ (evalP R) j := by
  fin_cases j
  all_goals first
    | exact absurd rfl h5
    | exact absurd rfl h7
    | (simp [cU₂, Initial.faceUpper₂, face, e123, e234]; done)
    | simp [cU₂, Initial.faceUpper₂, face, deDatum, initialOfCoords, dePt]

private theorem agree_U₃ {z : Fin 16 → K} (e123 : (deDatum R z).x₁₂₃ (evalP R) = z 11)
    (e234 : (deDatum R z).x₂₃₄ (evalP R) = z 12) (j : Fin 8) (h5 : j ≠ 5) (h7 : j ≠ 7) :
    (update (update z 6 (-eval z (deN₁₃ R) / eval z (deH₁₃ R))) 10
        (-eval z (deN₃₄ R) / eval z (deH₃₄ R)) ∘ cU₃) j =
      (deDatum R z).faceUpper₃ (evalP R) j := by
  fin_cases j
  all_goals first
    | exact absurd rfl h5
    | exact absurd rfl h7
    | (simp [cU₃, Initial.faceUpper₃, face, e123, e234]; done)
    | simp [cU₃, Initial.faceUpper₃, face, deDatum, initialOfCoords, dePt]

/-- **The datum on the regular locus**: where `deRegPoly R r s (z) ≠ 0`, the four lower slopes
of `Q = evalP R` at `v = Δ₃(z)` are nonzero, `x₁₂₃ = x₁₂₄ = z₁₁`, `x₂₃₄ = z₁₂`, the slope at
`U₂`, `deS` at `U₂` and `deB₁` at `U₃` are nonzero, and `R` at `L₁₃₄[7 ↦ z₁₁]` is nonzero.
Project-local. -/
theorem deDatum_spec (hR : PolyMA R) {r s : K} {z : Fin 16 → K}
    (hz : eval z (deRegPoly R r s) ≠ 0) :
    (∀ ℓ, slope (evalP R) ((deDatum R z).lowerFace ℓ) ≠ 0) ∧
      (deDatum R z).x₁₂₃ (evalP R) = z 11 ∧ (deDatum R z).x₁₂₄ (evalP R) = z 11 ∧
      (deDatum R z).x₂₃₄ (evalP R) = z 12 ∧
      slope (evalP R) ((deDatum R z).faceUpper₂ (evalP R)) ≠ 0 ∧
      eval ((deDatum R z).faceUpper₂ (evalP R)) (deS R r) ≠ 0 ∧
      eval ((deDatum R z).faceUpper₃ (evalP R)) (deB₁ R r s) ≠ 0 ∧
      evalP R (update (deDatum R z).faceLower₁₃₄ 7 (z 11)) ≠ 0 := by
  simp only [deRegPoly, map_mul, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h13, h14⟩, h34⟩, hD13⟩, hD14⟩, hD34⟩, hF7⟩, hF8⟩, hF9⟩, hF10⟩, hF11⟩ := hz
  have hSm := polyMA_slopePoly hR
  rw [eval_deF7 hSm h13 h14 h34] at hF7
  rw [eval_deF7 hR h13 h14 h34] at hF8
  rw [eval_deF11 (affIn_deB₁ hR r s (Or.inl rfl)) (affIn_deB₁ hR r s (Or.inr rfl)) h13 h34]
    at hF11
  have s134 : eval (dePt R z ∘ t0c₁₃₄) (slopePoly R) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hF7))
  have r134 : eval (dePt R z ∘ t0c₁₃₄) R ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hF8))
  have b11 := right_ne_zero_of_mul (right_ne_zero_of_mul hF11)
  obtain ⟨l3, x3⟩ := lower_slot' hR (u := 5) (by decide) (c := t0c₁₂₃) (t := 11) rfl z h13 hD13
  obtain ⟨l4, x4⟩ := lower_slot' hR (u := 5) (by decide) (c := t0c₁₂₄) (t := 11) rfl z h14 hD14
  obtain ⟨l6, x6⟩ := lower_slot' hR (u := 6) (by decide) (c := c₂₃₄e) (t := 12) rfl z h34 hD34
  have e123 : (deDatum R z).x₁₂₃ (evalP R) = z 11 := by
    rw [Initial.x₁₂₃, deDatum_faceLower₁₂₃, solve_update_seven_zero, dePt_comp₁₂₃]; exact x3
  have e124 : (deDatum R z).x₁₂₄ (evalP R) = z 11 := by
    rw [Initial.x₁₂₄, deDatum_faceLower₁₂₄, solve_update_seven_zero, dePt_comp₁₂₄]; exact x4
  have e234 : (deDatum R z).x₂₃₄ (evalP R) = z 12 := by
    rw [Initial.x₂₃₄, deDatum_faceLower₂₃₄, solve_update_seven_zero, dePt_comp₂₃₄]; exact x6
  -- the upper face `U₂` read from `z ∘ cU₂`
  have u2 : ∀ {P : MvPolynomial (Fin 8) K}, (5 : Fin 8) ∉ P.vars → (7 : Fin 8) ∉ P.vars →
      eval z (rename cU₂ P) = eval ((deDatum R z).faceUpper₂ (evalP R)) P := by
    intro P h5 h7
    rw [eval_rename]
    exact eval_congr_off57 h5 h7 (agree_U₂ e123 e234)
  have hU2 : update ((deDatum R z).faceUpper₂ (evalP R)) 5
      ((deDatum R z).faceUpper₂ (evalP R) 4) = (deDatum R z).faceUpper₂ (evalP R) := by
    rw [update_eq_self_iff]
    simp [Initial.faceUpper₂, face, e123, e124]
  obtain ⟨-, d5, d7⟩ := notMem_vars_deS (R := R) r
  refine ⟨fun ℓ ↦ ?_, e123, e124, e234, ?_, ?_, ?_, ?_⟩
  · fin_cases ℓ
    · change slope _ (deDatum R z).faceLower₁₂₃ ≠ 0
      rw [deDatum_faceLower₁₂₃, slope_update_seven_zero, dePt_comp₁₂₃]; exact l3
    · change slope _ (deDatum R z).faceLower₁₂₄ ≠ 0
      rw [deDatum_faceLower₁₂₄, slope_update_seven_zero, dePt_comp₁₂₄]; exact l4
    · change slope _ (deDatum R z).faceLower₁₃₄ ≠ 0
      rw [deDatum_faceLower₁₃₄, slope_update_seven_zero, ← eval_slopePoly]; exact s134
    · change slope _ (deDatum R z).faceLower₂₃₄ ≠ 0
      rw [deDatum_faceLower₂₃₄, slope_update_seven_zero, dePt_comp₂₃₄]; exact l6
  · rw [u2 (nm_diag (by decide) (Or.inl rfl)) (nm_diag (by decide) (Or.inr seven_nm_slope)),
      eval_diag₄₅, hU2, eval_slopePoly] at hF9
    exact hF9
  · rwa [u2 d5 d7] at hF10
  · obtain ⟨b5, b7⟩ := notMem_vars_deB₁ (R := R) r s
    rw [eval_congr_off57 b5 b7 (g := (deDatum R z).faceUpper₃ (evalP R)) fun j hj5 hj7 ↦ ?_]
      at b11
    · exact b11
    · exact agree_U₃ e123 e234 j hj5 hj7
  · rw [deDatum_faceLower₁₃₄, update_idem, update_eq_self_iff.mpr]
    · exact r134
    · simp [dePt, t0c₁₃₄]

end Datum

/-! ## Case II -/

section CaseII

variable {R : MvPolynomial (Fin 8) K}

private theorem zero_nm_deN (h0 : (0 : Fin 8) ∉ R.vars) (r s : K) :
    (0 : Fin 8) ∉ (deNS R r s).vars ∧ (0 : Fin 8) ∉ (deNC R r s).vars := by
  have hS : (0 : Fin 8) ∉ (slopePoly R).vars := fun h ↦
    h0 (Finset.mem_of_mem_erase (vars_slopePoly_subset R h))
  have hC : (0 : Fin 8) ∉ (constPoly R).vars := fun h ↦
    h0 (Finset.mem_of_mem_erase (vars_constPoly_subset R h))
  exact ⟨notMem_vars_aeval_update (Or.inr (notMem_vars_aeval_update
      (Or.inr (nm_diag (by decide) (Or.inr hS))) (nm_C r))) (nm_C s),
    notMem_vars_aeval_update (Or.inr (notMem_vars_aeval_update
      (Or.inr (nm_diag (by decide) (Or.inr hC))) (nm_C r))) (nm_C s)⟩

/-- A polynomial in slots `2, 4, 6` only takes the same value on `U₂` and `U₃`. -/
private theorem eval_U₃_eq_U₂ {P : MvPolynomial (Fin 8) K} (h0 : (0 : Fin 8) ∉ P.vars)
    (h1 : (1 : Fin 8) ∉ P.vars) (h3 : (3 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h7 : (7 : Fin 8) ∉ P.vars) (Q : (Fin 8 → K) → K) (v : Initial K) :
    eval (v.faceUpper₃ Q) P = eval (v.faceUpper₂ Q) P := by
  refine evalP_congr_vars (P := P) fun j hj ↦ ?_
  fin_cases j
  · exact absurd hj h0
  · exact absurd hj h1
  · simp [Initial.faceUpper₂, Initial.faceUpper₃, face]
  · exact absurd hj h3
  · simp [Initial.faceUpper₂, Initial.faceUpper₃, face]
  · exact absurd hj h5
  · simp [Initial.faceUpper₂, Initial.faceUpper₃, face]
  · exact absurd hj h7

/-- **Case II (`δ₃ = 0`) is excluded**: over an infinite field, an irreducible multi-affine `R`
with `vars R = {1, …, 7}` and some `r` with `deS R r ≠ 0` and `deDelta R r = 0` fails generic
agreement. Scope: Case II only; Case I (`δ₃ ≠ 0`), the support theorem, N2, O2 and BHCC stay
open. Project-local. -/
theorem not_genericAgree_of_deDelta_eq_zero [Infinite K] (hirr : Irreducible R)
    (hR : PolyMA R) (hv : R.vars = {1, 2, 3, 4, 5, 6, 7}) {r : K} (hm : deS R r ≠ 0)
    (hδ : deDelta R r = 0) : ¬ GenericAgree (evalP R) := by
  intro hG
  have hD := (tdiag_ne_zero_of_genericAgree hirr hR hv hG).2.2
  obtain ⟨s, -, hn⟩ := exists_nS_ne_zero hR hm
  have h1 : (1 : Fin 8) ∈ R.vars := by rw [hv]; decide
  have h7 : (7 : Fin 8) ∈ R.vars := by rw [hv]; decide
  have h0 : (0 : Fin 8) ∉ R.vars := by rw [hv]; decide
  have hB1 := deB₁_ne_zero hirr hR h1 h7 hD hm hδ hn
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (deRegPoly_ne_zero hirr hR hv hm hB1)
  obtain ⟨hl, e123, e124, -, hS2, hm2, hb3, hR134⟩ := deDatum_spec hR hz
  set v := deDatum R z with hv_def
  have wp := const_mul_slope_eq_of_genericAgree (multiAffine_evalP hR) hG v hl 1 2
  change evalP R (update (v.faceUpper₂ (evalP R)) 7 0) * slope _ (v.faceUpper₃ (evalP R)) =
      evalP R (update (v.faceUpper₃ (evalP R)) 7 0) * slope _ (v.faceUpper₂ (evalP R)) at wp
  rw [← eval_constPoly, ← eval_constPoly, ← eval_slopePoly, ← eval_slopePoly] at wp
  rw [← eval_slopePoly] at hS2
  set U2 := v.faceUpper₂ (evalP R) with hU2_def
  set U3 := v.faceUpper₃ (evalP R) with hU3_def
  have hU2 : update U2 5 (U2 4) = U2 := by
    rw [update_eq_self_iff]
    simp [U2, Initial.faceUpper₂, face, e123, e124]
  have dg : ∀ P : MvPolynomial (Fin 8) K, eval U2 (diag₄₅ P) = eval U2 P := fun P ↦ by
    rw [eval_diag₄₅, hU2]
  have E1 := congrArg (MvPolynomial.eval U2) (diag_wedge_deS hR r)
  rw [hD, mul_zero, map_zero] at E1
  simp only [map_sub, map_mul, dg] at E1
  have E2 := congrArg (MvPolynomial.eval U2) (deS_wedge_three hR r s)
  rw [hδ, mul_zero, map_zero] at E2
  simp only [map_sub, map_mul] at E2
  have E3 := congrArg (MvPolynomial.eval U3) (deB_eq hR hD hm hδ s).2
  simp only [deB, map_sub, map_mul, eval_X] at E3
  obtain ⟨n0S, n0C⟩ := zero_nm_deN h0 r s
  obtain ⟨n1S, n1C⟩ := notMem_vars_deN (R := R) r s (k := 1) (by decide)
  obtain ⟨n3S, n3C⟩ := notMem_vars_deN (R := R) r s (k := 3) (by decide)
  obtain ⟨n5S, n5C⟩ := notMem_vars_deN (R := R) r s (k := 5) (by decide)
  obtain ⟨n7S, n7C⟩ := notMem_vars_deN (R := R) r s (k := 7) (by decide)
  rw [eval_U₃_eq_U₂ n0S n1S n3S n5S n7S, eval_U₃_eq_U₂ n0C n1C n3C n5C n7C] at E3
  have key : eval U2 (slopePoly R) * eval U2 (deS R r) *
      (eval U2 (deNS R r s) * eval U3 (constPoly R) -
        eval U2 (deNC R r s) * eval U3 (slopePoly R)) = 0 := by
    linear_combination (-(eval U2 (deS R r) * eval U2 (deNS R r s))) * wp +
      (-(eval U2 (slopePoly R) * eval U3 (slopePoly R))) * E2 +
      (-(eval U2 (deNS R r s) * eval U3 (slopePoly R))) * E1
  have hb : eval U2 (deNS R r s) * eval U3 (constPoly R) -
      eval U2 (deNC R r s) * eval U3 (slopePoly R) = 0 :=
    (mul_eq_zero.mp key).resolve_left (mul_ne_zero hS2 hm2)
  rw [hb] at E3
  have hx : U3 5 = U3 4 :=
    sub_eq_zero.mp ((mul_eq_zero.mp E3.symm).resolve_right hb3)
  have hx' : v.x₁₃₄ (evalP R) = z 11 := by
    rw [← e123]; exact hx
  have hs : slope (evalP R) v.faceLower₁₃₄ ≠ 0 := hl 2
  apply hR134
  exact (solve_spec (multiAffine_evalP hR) _ hs (z 11)).mpr hx'.symm

open Classical in
/-- **GenericAgree on the support `{1, …, 7}` forces Case I**: over an infinite field, an
irreducible multi-affine `R` with `vars R = {1, …, 7}` and generic agreement has some
`r ∈ {0, 1}` with `deS R r ≠ 0`, and every `r` with `deS R r ≠ 0` has `deDelta R r ≠ 0`.
Scope: Case I (`δ₃ ≠ 0`) itself, the support theorem, N2, O2 and BHCC stay open.
Project-local. -/
theorem deDelta_ne_zero_of_genericAgree [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = {1, 2, 3, 4, 5, 6, 7}) (hG : GenericAgree (evalP R)) :
    (∃ r ∈ ({0, 1} : Finset K), deS R r ≠ 0) ∧ ∀ r, deS R r ≠ 0 → deDelta R r ≠ 0 :=
  ⟨exists_deS_ne_zero hR (diag₄₅_slopePoly_ne_zero_of_genericAgree hirr hR hv hG),
    fun _ hm hδ ↦ not_genericAgree_of_deDelta_eq_zero hirr hR hv hm hδ hG⟩

end CaseII

end IntegrableSystems.CubeType
