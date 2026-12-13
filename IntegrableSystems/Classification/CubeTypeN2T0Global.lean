module

public import IntegrableSystems.Classification.CubeTypeN2T0
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# N2 support `{1, …, 7}`, class T0: global PL34 and the exclusion of T0

Blueprint chapter `Classification_CubeTypeN2T0Global`.

* Polynomial tools (any field, any variable type): `eq_zero_of_add_X_mul_eq_zero`,
  `sub_mul_ne_zero_of_det_ne_zero`, the cleared substitution `hsub` with `eval_hsub`,
  `hsub_ne_zero`, `eq_zero_of_hsub_eq_zero` (affinity `AffIn`, splittings `SplitPair`).
* `splitDet_rename_swap_ne_zero`, `splitPair_slot`: a slot root is a nondegenerate Möbius map
  in every other slot; `const_mul_slope_eq_of_genericAgree`: weak pair agreement.
* `t0RegPoly`, `t0RegPoly_ne_zero`, `t0Datum`, `t0Datum_spec`: the regularity certificate `H`
  and the datum with `x₁₃₄ = x₂₃₄ = f` on `{H ≠ 0}` (parameter ring `K[X₀, …, X₁₅]`).
* `t0_core_pl34`, `t0_global_pl34`: PL34 with a common third single, and globally under
  `D₃(P) = 0`.
* `t0_lemmaU`: Lemma U, `S'(p') C(q) = C'(p') S(q)`.
* `not_genericAgree_t0_of_mem_vars`: T0 with `X₇ ∈ vars P` and `D₃(P) = 0` fails generic
  agreement; `not_genericAgree_t0`: the T0 class with `D₃(P) = D₁(P') = 0`, by the reversal
  `ρ = Symmetry.gen 2` (`rename_gen_two_t0Form`, `splitDet_neg_rename`).
* `affIn_iff_degreeOf_le_one`: `AffIn u G ↔ deg_u G ≤ 1` for any variable type.
* `not_genericAgree_of_tdiag_eq_zero`, `tdiag_ne_zero_of_genericAgree`: the assembly — the T0
  part of the residual (`tdiag R = 0` with both diagonal conditions) is excluded, so a
  generically agreeing `R` with `vars R = {1, …, 7}` has `tdiag R ≠ 0` (class T1).
* `false_of_common_diag_root`: Lemma Γ, a closing lemma for T1 (`n₁ C - n₀ S` cannot vanish
  under both `X₅ ↦ X₄` and `X₅ ↦ X₆`); the T1 identity it needs is not proved here.

Scope: the residual T0 part is excluded (assembly proved). T1, the N2 cover, O2 and BHCC stay
open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — splitting off one variable -/

noncomputable section Tools

variable {σ : Type*} [DecidableEq σ]

private theorem nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

private theorem nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem nm_sub {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p - q).vars := fun h ↦ (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq

/-- **Lemma (Z)**: the substitution `X_k ↦ c` fixes a polynomial free of `X_k`.
Project-local. -/
theorem aeval_update_eq_self {k : σ} {p : MvPolynomial σ K} (hp : k ∉ p.vars)
    (c : MvPolynomial σ K) : aeval (update (X : σ → MvPolynomial σ K) k c) p = p := by
  conv_rhs => rw [← aeval_X_left_apply p]
  rw [aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ k := by
    rintro rfl
    exact hp ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

/-- Variables after the substitution `X_k ↦ c`. Project-local. -/
theorem vars_aeval_update_subset (k : σ) (c p : MvPolynomial σ K) :
    (aeval (update (X : σ → MvPolynomial σ K) k c) p).vars ⊆ p.vars.erase k ∪ c.vars := by
  rw [aeval_eq_bind₁]
  refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.mpr fun i hi ↦ ?_)
  by_cases hik : i = k
  · subst hik; rw [update_self]; exact Finset.subset_union_right
  · rw [update_of_ne hik, vars_X]
    exact Finset.singleton_subset_iff.mpr
      (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hik, hi⟩))

/-- Evaluation after the substitution `X_k ↦ c`. Project-local. -/
theorem eval_aeval_update (x : σ → K) (k : σ) (c p : MvPolynomial σ K) :
    eval x (aeval (update (X : σ → MvPolynomial σ K) k c) p) = eval (update x k (eval x c)) p := by
  have e : (fun i ↦ eval x (update (X : σ → MvPolynomial σ K) k c i)) = update x k (eval x c) := by
    funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [update_of_ne hik]
  rw [eval_aeval_eq, e]

/-- **Splitting off a variable**: `p + X_k q = 0` with `p, q` free of `X_k` forces
`p = q = 0`. Project-local. -/
theorem eq_zero_of_add_X_mul_eq_zero {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (_hq : k ∉ q.vars) (h : p + X k * q = 0) : p = 0 ∧ q = 0 := by
  have h0 := congrArg (aeval (update (X : σ → MvPolynomial σ K) k 0)) h
  rw [map_add, map_mul, aeval_X, update_self, zero_mul, add_zero, aeval_update_eq_self hp,
    map_zero] at h0
  subst h0
  rw [zero_add] at h
  exact ⟨rfl, (mul_eq_zero.mp h).resolve_left (X_ne_zero k)⟩

/-- Uniqueness of the splitting `p + X_k q`. Project-local. -/
theorem eq_of_add_X_mul_eq {k : σ} {p q p' q' : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) (hp' : k ∉ p'.vars) (hq' : k ∉ q'.vars)
    (h : p + X k * q = p' + X k * q') : p = p' ∧ q = q' := by
  have := eq_zero_of_add_X_mul_eq_zero (nm_sub hp hp') (nm_sub hq hq')
    (by linear_combination h)
  exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩

/-- **Independence lemma**: for `U, V, a₀, a₁, b₀, b₁` free of `X_k`, `(U, V) ≠ 0` and
`a₀ b₁ - a₁ b₀ ≠ 0`, `V (a₀ + a₁ X_k) - U (b₀ + b₁ X_k) ≠ 0`. Project-local. -/
theorem sub_mul_ne_zero_of_det_ne_zero {k : σ} {U V a₀ a₁ b₀ b₁ : MvPolynomial σ K}
    (hU : k ∉ U.vars) (hV : k ∉ V.vars) (ha₀ : k ∉ a₀.vars) (ha₁ : k ∉ a₁.vars)
    (hb₀ : k ∉ b₀.vars) (hb₁ : k ∉ b₁.vars) (hUV : U ≠ 0 ∨ V ≠ 0)
    (hdet : a₀ * b₁ - a₁ * b₀ ≠ 0) : V * (a₀ + a₁ * X k) - U * (b₀ + b₁ * X k) ≠ 0 := by
  intro h
  obtain ⟨e0, e1⟩ := eq_zero_of_add_X_mul_eq_zero (k := k) (p := V * a₀ - U * b₀)
    (q := V * a₁ - U * b₁) (nm_sub (nm_mul hV ha₀) (nm_mul hU hb₀))
    (nm_sub (nm_mul hV ha₁) (nm_mul hU hb₁)) (by linear_combination h)
  have hU0 : U * (a₀ * b₁ - a₁ * b₀) = 0 := by linear_combination a₁ * e0 - a₀ * e1
  have hV0 : V * (a₀ * b₁ - a₁ * b₀) = 0 := by linear_combination b₁ * e0 - b₀ * e1
  rcases hUV with hU' | hV'
  · exact hU' ((mul_eq_zero.mp hU0).resolve_right hdet)
  · exact hV' ((mul_eq_zero.mp hV0).resolve_right hdet)

/-! ## Project-local Mathlib supplement — the cleared substitution -/

/-- `G` is affine in `X_u`: `G = G₀ + X_u G₁` with `G₀, G₁` free of `X_u` (the form of
`deg_u G ≤ 1` used here). Project-local. -/
def AffIn (u : σ) (G : MvPolynomial σ K) : Prop :=
  ∃ G₀ G₁ : MvPolynomial σ K, u ∉ G₀.vars ∧ u ∉ G₁.vars ∧ G = G₀ + X u * G₁

/-- `(N, h)` split in `X_k`: `N = N₀ + X_k N₁`, `h = h₀ + X_k h₁` with all parts free of
`X_k` and `h₀ N₁ - h₁ N₀ ≠ 0`. Project-local. -/
def SplitPair (k : σ) (N h : MvPolynomial σ K) : Prop :=
  ∃ N₀ N₁ h₀ h₁ : MvPolynomial σ K, k ∉ N₀.vars ∧ k ∉ N₁.vars ∧ k ∉ h₀.vars ∧ k ∉ h₁.vars ∧
    N = N₀ + X k * N₁ ∧ h = h₀ + X k * h₁ ∧ h₀ * N₁ - h₁ * N₀ ≠ 0

/-- The **cleared substitution** `h G|_{X_u=0} - N (G|_{X_u=1} - G|_{X_u=0})`: `h` times `G`
at `X_u = -N/h`. Project-local. -/
def hsub (G : MvPolynomial σ K) (u : σ) (N h : MvPolynomial σ K) : MvPolynomial σ K :=
  h * aeval (update (X : σ → MvPolynomial σ K) u 0) G -
    N * (aeval (update (X : σ → MvPolynomial σ K) u 1) G -
      aeval (update (X : σ → MvPolynomial σ K) u 0) G)

theorem AffIn.eq_coef {u : σ} {G : MvPolynomial σ K} (hG : AffIn u G) :
    G = aeval (update (X : σ → MvPolynomial σ K) u 0) G +
      X u * (aeval (update (X : σ → MvPolynomial σ K) u 1) G -
        aeval (update (X : σ → MvPolynomial σ K) u 0) G) := by
  obtain ⟨G₀, G₁, h0, h1, rfl⟩ := hG
  simp only [map_add, map_mul, aeval_X, update_self, aeval_update_eq_self h0,
    aeval_update_eq_self h1]
  ring

theorem AffIn.eval_update {u : σ} {G : MvPolynomial σ K} (hG : AffIn u G) (x : σ → K) (y : K) :
    eval (update x u y) G = eval (update x u 0) G +
      y * (eval (update x u 1) G - eval (update x u 0) G) := by
  obtain ⟨G₀, G₁, h0, h1, rfl⟩ := hG
  simp only [map_add, map_mul, eval_X, update_self, eval_update_of_notMem_vars h0,
    eval_update_of_notMem_vars h1]
  ring

/-- **Evaluation of the cleared substitution** where `h(x) ≠ 0`. Project-local. -/
theorem eval_hsub {u : σ} {G N h : MvPolynomial σ K} (hG : AffIn u G) {x : σ → K}
    (hh : eval x h ≠ 0) :
    eval x (hsub G u N h) = eval x h * eval (update x u (-eval x N / eval x h)) G := by
  rw [hsub, map_sub, map_mul, map_mul, map_sub, eval_aeval_update, eval_aeval_update,
    hG.eval_update x (-eval x N / eval x h), map_zero, map_one]
  field_simp
  ring

private theorem nm_aeval {k u : σ} {c G : MvPolynomial σ K} (hG : k ∉ G.vars)
    (hc : k ∉ c.vars) : k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · exact hG (Finset.mem_of_mem_erase h')
  · exact hc h'

/-- **Nonvanishing of the cleared substitution**: `G ≠ 0` affine in `X_u`, free of `X_k`
(`k ≠ u`), and `(N, h)` split in `X_k` with nonzero determinant. Project-local. -/
theorem hsub_ne_zero {u k : σ} {G N h : MvPolynomial σ K} (hG : AffIn u G)
    (hkG : k ∉ G.vars) (hNh : SplitPair k N h) (hG0 : G ≠ 0) : hsub G u N h ≠ 0 := by
  obtain ⟨N₀, N₁, h₀, h₁, n0, n1, k0, k1, rfl, rfl, hdet⟩ := hNh
  set V := aeval (update (X : σ → MvPolynomial σ K) u 0) G with hV
  set U := aeval (update (X : σ → MvPolynomial σ K) u 1) G - V with hU
  have hV' : k ∉ V.vars := nm_aeval hkG (by simp)
  have hU' : k ∉ U.vars := nm_sub (nm_aeval hkG (by simp)) hV'
  have hUV : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hG0
    rw [hG.eq_coef, ← hV, ← hU, hc.1, hc.2]
    ring
  have := sub_mul_ne_zero_of_det_ne_zero hU' hV' k0 k1 n0 n1 hUV hdet
  intro hz
  apply this
  rw [← hz, hsub, ← hV, ← hU]
  ring

/-- **Reversal**: under the hypotheses of `hsub_ne_zero`, `hsub G u N h = 0` forces `G = 0`.
Project-local. -/
theorem eq_zero_of_hsub_eq_zero {u k : σ} {G N h : MvPolynomial σ K} (hG : AffIn u G)
    (hkG : k ∉ G.vars) (hNh : SplitPair k N h) (h0 : hsub G u N h = 0) :
    G = 0 := by
  by_contra hG0
  exact hsub_ne_zero hG hkG hNh hG0 h0

omit [DecidableEq σ] in
theorem affIn_of_notMem {u : σ} {G : MvPolynomial σ K} (h : u ∉ G.vars) : AffIn u G :=
  ⟨G, 0, h, by simp, by simp⟩

theorem AffIn.add {u : σ} {G G' : MvPolynomial σ K} (hG : AffIn u G) (hG' : AffIn u G') :
    AffIn u (G + G') := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hG
  obtain ⟨a', b', ha', hb', rfl⟩ := hG'
  exact ⟨a + a', b + b', nm_add ha ha', nm_add hb hb', by ring⟩

theorem AffIn.sub {u : σ} {G G' : MvPolynomial σ K} (hG : AffIn u G) (hG' : AffIn u G') :
    AffIn u (G - G') := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hG
  obtain ⟨a', b', ha', hb', rfl⟩ := hG'
  exact ⟨a - a', b - b', nm_sub ha ha', nm_sub hb hb', by ring⟩

theorem AffIn.mul_left {u : σ} {p G : MvPolynomial σ K} (hp : u ∉ p.vars) (hG : AffIn u G) :
    AffIn u (p * G) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hG
  exact ⟨p * a, p * b, nm_mul hp ha, nm_mul hp hb, by ring⟩

theorem AffIn.mul_right {u : σ} {p G : MvPolynomial σ K} (hp : u ∉ p.vars) (hG : AffIn u G) :
    AffIn u (G * p) := by
  rw [mul_comm]; exact hG.mul_left hp

theorem AffIn.aeval_update {u w : σ} {c G : MvPolynomial σ K} (hwu : w ≠ u) (hc : w ∉ c.vars)
    (hG : AffIn w G) : AffIn w (aeval (update (X : σ → MvPolynomial σ K) u c) G) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hG
  refine ⟨aeval (update (X : σ → MvPolynomial σ K) u c) a,
    aeval (update (X : σ → MvPolynomial σ K) u c) b, nm_aeval ha hc, nm_aeval hb hc, ?_⟩
  simp only [map_add, map_mul, aeval_X, update_of_ne hwu]

/-- Affinity in another variable survives the cleared substitution. Project-local. -/
theorem affIn_hsub {u w : σ} {G N h : MvPolynomial σ K} (hwu : w ≠ u) (hG : AffIn w G)
    (hN : w ∉ N.vars) (hh : w ∉ h.vars) : AffIn w (hsub G u N h) :=
  ((hG.aeval_update hwu (by simp)).mul_left hh).sub
    (((hG.aeval_update hwu (by simp)).sub (hG.aeval_update hwu (by simp))).mul_left hN)

/-- Affinity in a variable absent from `G` and present affinely in `N, h`. Project-local. -/
theorem affIn_hsub_of_coef {u w : σ} {G N h : MvPolynomial σ K} (hG : w ∉ G.vars)
    (hN : AffIn w N) (hh : AffIn w h) : AffIn w (hsub G u N h) :=
  (hh.mul_right (nm_aeval hG (by simp))).sub
    (hN.mul_right (nm_sub (nm_aeval hG (by simp)) (nm_aeval hG (by simp))))

/-- Variables of the cleared substitution. Project-local. -/
theorem notMem_vars_hsub {u k : σ} {G N h : MvPolynomial σ K} (hG : k ∉ G.vars)
    (hN : k ∉ N.vars) (hh : k ∉ h.vars) : k ∉ (hsub G u N h).vars :=
  nm_sub (nm_mul hh (nm_aeval hG (by simp)))
    (nm_mul hN (nm_sub (nm_aeval hG (by simp)) (nm_aeval hG (by simp))))

theorem SplitPair.h_ne_zero {k : σ} {N h : MvPolynomial σ K} (hNh : SplitPair k N h) : h ≠ 0 := by
  obtain ⟨N₀, N₁, h₀, h₁, -, -, k0, k1, -, rfl, hdet⟩ := hNh
  intro h0
  obtain ⟨e0, e1⟩ := eq_zero_of_add_X_mul_eq_zero k0 k1 h0
  exact hdet (by rw [e0, e1]; ring)

section Rename

variable {τ : Type*} [DecidableEq τ] {c : σ → τ}

omit [DecidableEq σ] in
private theorem nm_rename (hc : Injective c) {w : σ} {p : MvPolynomial σ K} (hp : w ∉ p.vars) :
    c w ∉ (rename c p).vars := by
  intro h
  obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp (vars_rename c p h)
  exact hp (hc hvw ▸ hv)

omit [DecidableEq σ] in
/-- Renaming keeps a polynomial free of variables outside the range of the renaming.
Project-local. -/
theorem notMem_vars_rename_of_forall_ne {k : τ} (hk : ∀ i, c i ≠ k) (p : MvPolynomial σ K) :
    k ∉ (rename c p).vars := by
  intro h
  obtain ⟨v, -, hvk⟩ := Finset.mem_image.mp (vars_rename c p h)
  exact hk v hvk

omit [DecidableEq σ] in
theorem affIn_rename (hc : Injective c) {w : σ} {G : MvPolynomial σ K} (hG : AffIn w G) :
    AffIn (c w) (rename c G) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hG
  exact ⟨rename c a, rename c b, nm_rename hc ha, nm_rename hc hb, by simp⟩

omit [DecidableEq σ] in
theorem splitPair_rename (hc : Injective c) {k : σ} {N h : MvPolynomial σ K}
    (hNh : SplitPair k N h) : SplitPair (c k) (rename c N) (rename c h) := by
  obtain ⟨N₀, N₁, h₀, h₁, n0, n1, k0, k1, rfl, rfl, hdet⟩ := hNh
  refine ⟨rename c N₀, rename c N₁, rename c h₀, rename c h₁, nm_rename hc n0,
    nm_rename hc n1, nm_rename hc k0, nm_rename hc k1, by simp, by simp, ?_⟩
  intro h0
  apply hdet
  apply rename_injective c hc
  rw [map_sub, map_mul, map_mul, h0, map_zero]

end Rename

/-! ## Project-local Mathlib supplement — `AffIn` is the degree bound -/

omit [DecidableEq σ] in
/-- `AffIn u G` gives Mathlib's degree bound `deg_u G ≤ 1`. Project-local (bridge from the split
form to `degreeOf`). -/
theorem AffIn.degreeOf_le_one {u : σ} {G : MvPolynomial σ K} (hG : AffIn u G) :
    G.degreeOf u ≤ 1 := by
  obtain ⟨G₀, G₁, h0, h1, rfl⟩ := hG
  have e0 : G₀.degreeOf u = 0 := by
    by_contra h; exact h0 (mem_vars_iff_degreeOf_ne_zero.mpr h)
  have e1 : G₁.degreeOf u = 0 := by
    by_contra h; exact h1 (mem_vars_iff_degreeOf_ne_zero.mpr h)
  refine (degreeOf_add_le _ _ _).trans (max_le (by omega) ((degreeOf_mul_le _ _ _).trans ?_))
  rw [degreeOf_X_self, e1]

/-- Mathlib's degree bound `deg_u G ≤ 1` gives the split form `AffIn u G`, for any variable
type (via `optionEquivLeft`). Project-local (bridge from `degreeOf` to the split form). -/
theorem affIn_of_degreeOf_le_one {u : σ} {G : MvPolynomial σ K} (h : G.degreeOf u ≤ 1) :
    AffIn u G := by
  set e := Equiv.optionSubtypeNe u with he
  rw [degreeOf_eq_natDegree] at h
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one h
  have hG : G = rename e (rename e.symm G) := by
    rw [rename_rename]
    have : (⇑e ∘ ⇑e.symm) = id := by funext j; simp
    rw [this, rename_id_apply]
  have h2 : rename e.symm G = (optionEquivLeft K {b // b ≠ u}).symm
      (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    rw [← hab, AlgEquiv.symm_apply_apply]
  have hC : ∀ p : MvPolynomial {b // b ≠ u} K,
      (optionEquivLeft K {b // b ≠ u}).symm (Polynomial.C p) = rename some p := fun p ↦ by
    rw [AlgEquiv.symm_apply_eq]
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, rename_X, optionEquivLeft_X_some]
  have hne : ∀ i : {b // b ≠ u}, (⇑e ∘ some) i ≠ u := fun i ↦ i.2
  refine ⟨rename (⇑e ∘ some) b, rename (⇑e ∘ some) a, notMem_vars_rename_of_forall_ne hne _,
    notMem_vars_rename_of_forall_ne hne _, ?_⟩
  rw [hG, h2, map_add, map_mul, hC, hC, optionEquivLeft_symm_X]
  simp only [map_add, map_mul, rename_rename, rename_X, he, Equiv.optionSubtypeNe_none]
  ring

/-- **`AffIn` is the degree bound**: `AffIn u G ↔ deg_u G ≤ 1`. Project-local (ties the split
predicate to Mathlib's `degreeOf`). -/
theorem affIn_iff_degreeOf_le_one {u : σ} {G : MvPolynomial σ K} :
    AffIn u G ↔ G.degreeOf u ≤ 1 :=
  ⟨AffIn.degreeOf_le_one, affIn_of_degreeOf_le_one⟩

end Tools

/-! ## Project-local Mathlib supplement — slot splittings of a multi-affine `R` -/

noncomputable section Slots

private theorem split_nm {R : MvPolynomial (Fin 8) K} {t w : Fin 8} (hw : w = t ∨ w = 7) :
    w ∉ (splitA₀ R t).vars ∧ w ∉ (splitA₁ R t).vars ∧ w ∉ (splitB₀ R t).vars ∧
      w ∉ (splitB₁ R t).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := t)
  have key : ∀ p : MvPolynomial (Fin 8) K, p.vars ⊆ (R.vars.erase t).erase 7 → w ∉ p.vars :=
    fun p h hm ↦ by
      have := h hm
      rcases hw with rfl | rfl <;> simp at this
  exact ⟨key _ h1, key _ h2, key _ h3, key _ h4⟩

private theorem nm_X {k w : Fin 8} (h : k ≠ w) : k ∉ (X w : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

/-- A multi-affine polynomial is affine in each variable. Project-local. -/
theorem affIn_of_polyMA {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (t : Fin 8) :
    AffIn t R :=
  affIn_of_degreeOf_le_one (hR t)

/-- **A slot root is a nondegenerate Möbius map in every other slot**: for the swap
`τ = (u 7)`, `D_w(rename τ R) ≠ 0`. Project-local. -/
theorem splitDet_rename_swap_ne_zero {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) {u w : Fin 8} (hw7 : w ≠ 7) (huw : u ≠ w) (hu : u ∈ R.vars)
    (hw : w ∈ R.vars) :
    splitA₀ (rename (Equiv.swap u 7) R) w * splitB₁ (rename (Equiv.swap u 7) R) w -
      splitA₁ (rename (Equiv.swap u 7) R) w * splitB₀ (rename (Equiv.swap u 7) R) w ≠ 0 := by
  set τ := Equiv.swap u 7 with hτ
  have hτi : Injective τ := τ.injective
  set R' := rename τ R with hR'_def
  have hdeg : ∀ j, R'.degreeOf (τ j) = R.degreeOf j := fun j ↦ degreeOf_rename_of_injective hτi j
  have hirr' : Irreducible R' :=
    (MulEquiv.irreducible_iff (renameEquiv K τ).toMulEquiv).mpr hirr
  have hR' : PolyMA R' := fun v ↦ by
    rw [← τ.apply_symm_apply v, hdeg]; exact hR _
  have h7' : R'.degreeOf 7 = 1 := by
    have h1 := hR u
    have h0 := mem_vars_iff_degreeOf_ne_zero.mp hu
    rw [← Equiv.swap_apply_left u 7, ← hτ, hdeg]
    omega
  have hw' : w ∈ R'.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, ← Equiv.swap_apply_of_ne_of_ne huw.symm hw7, ← hτ, hdeg]
    exact mem_vars_iff_degreeOf_ne_zero.mp hw
  exact splitDet_ne_zero hirr' hR' h7' hw7 hw'

/-- **The slot-`u` root data split in slot `w`**: `N = A₀ X₇ + B₀`, `h = A₁ X₇ + B₁` (the
`X_u`-free part and the `X_u`-coefficient of `R`) split in `X_w` with nonzero determinant.
Project-local. -/
theorem splitPair_slot {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hR : PolyMA R)
    {u w : Fin 8} (hu7 : u ≠ 7) (hw7 : w ≠ 7) (huw : u ≠ w) (hu : u ∈ R.vars)
    (hw : w ∈ R.vars) :
    SplitPair w (splitA₀ R u * X 7 + splitB₀ R u) (splitA₁ R u * X 7 + splitB₁ R u) := by
  have hD := splitDet_rename_swap_ne_zero hirr hR hw7 huw hu hw
  set τ := Equiv.swap u 7 with hτ
  have hτi : Injective τ := τ.injective
  set R' := rename τ R with hR'_def
  have hR' : PolyMA R' := fun v ↦ by
    rw [← τ.apply_symm_apply v, degreeOf_rename_of_injective hτi]; exact hR _
  have hτu : τ 7 = u := Equiv.swap_apply_right u 7
  have hτw : τ w = w := Equiv.swap_apply_of_ne_of_ne huw.symm hw7
  have hττ : rename τ R' = R := by
    rw [hR'_def, rename_rename]
    have : (⇑τ ∘ ⇑τ) = id := by funext j; simp [hτ]
    rw [this, rename_id_apply]
  have e := congrArg (rename τ) (eq_split hR' hw7)
  rw [hττ] at e
  simp only [map_add, map_mul, rename_X, hτu, hτw] at e
  obtain ⟨a0, a1, b0, b1⟩ := split_nm (R := R') (t := w) (w := 7) (Or.inr rfl)
  obtain ⟨a0w, a1w, b0w, b1w⟩ := split_nm (R := R') (t := w) (w := w) (Or.inl rfl)
  obtain ⟨A0, A1, B0, B1⟩ := split_nm (R := R) (t := u) (w := u) (Or.inl rfl)
  have nu : ∀ p : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ p.vars → u ∉ (rename τ p).vars :=
    fun p hp ↦ hτu ▸ nm_rename hτi hp
  have nw : ∀ p : MvPolynomial (Fin 8) K, w ∉ p.vars → w ∉ (rename τ p).vars :=
    fun p hp ↦ hτw ▸ nm_rename hτi hp
  have e2 := eq_split hR hu7
  obtain ⟨hN, hh⟩ := eq_of_add_X_mul_eq (k := u)
    (p := splitA₀ R u * X 7 + splitB₀ R u) (q := splitA₁ R u * X 7 + splitB₁ R u)
    (p' := rename τ (splitB₀ R' w) + X w * rename τ (splitB₁ R' w))
    (q' := rename τ (splitA₀ R' w) + X w * rename τ (splitA₁ R' w))
    (nm_add (nm_mul A0 (nm_X hu7)) B0) (nm_add (nm_mul A1 (nm_X hu7)) B1)
    (nm_add (nu _ b0) (nm_mul (nm_X huw) (nu _ b1)))
    (nm_add (nu _ a0) (nm_mul (nm_X huw) (nu _ a1)))
    (by linear_combination e - e2)
  refine ⟨_, _, _, _, nw _ b0w, nw _ b1w, nw _ a0w, nw _ a1w, hN, hh, ?_⟩
  intro h0
  apply hD
  apply rename_injective τ hτi
  rw [map_sub, map_mul, map_mul, map_zero, ← h0]

/-- A multi-affine polynomial involving `X₇` has a nonzero slope polynomial. Project-local. -/
theorem slopePoly_ne_zero_of_mem {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h7 : (7 : Fin 8) ∈ R.vars) : slopePoly R ≠ 0 := by
  intro h0
  rw [slopePoly_eq_split hR (by decide : (1 : Fin 8) ≠ 7)] at h0
  obtain ⟨a0, a1, -, -⟩ := split_nm (R := R) (t := 1) (w := 1) (Or.inl rfl)
  obtain ⟨-, -, b0, b1⟩ := split_nm (R := R) (t := 1) (w := 7) (Or.inr rfl)
  obtain ⟨e0, e1⟩ := eq_zero_of_add_X_mul_eq_zero a0 a1 (by rw [← h0]; ring)
  rw [eq_split hR (by decide : (1 : Fin 8) ≠ 7), e0, e1] at h7
  simp only [zero_mul, zero_add] at h7
  exact nm_add b0 (nm_mul b1 (nm_X (by decide))) h7

/-- A multi-affine polynomial is `X₇ S + C` (slope and constant polynomials). Project-local. -/
theorem eq_X_seven_mul_slopePoly_add {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    R = X 7 * slopePoly R + constPoly R := by
  conv_lhs => rw [eq_split hR (by decide : (0 : Fin 8) ≠ 7)]
  rw [slopePoly_eq_split hR (t := 0) (by decide), constPoly_eq_split hR (t := 0) (by decide)]
  ring

end Slots

/-! ## Project-local Mathlib supplement — weak pair agreement -/

/-- **Weak pair agreement**: under generic agreement, at a datum with four nonzero lower
slopes, `Q(U_i[7 ↦ 0]) slope Q(U_j) = Q(U_j[7 ↦ 0]) slope Q(U_i)` for all upper faces; no
upper slope is assumed nonzero. Project-local. -/
theorem const_mul_slope_eq_of_genericAgree [Infinite K] {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (h : GenericAgree Q) (v : Initial K)
    (hl : ∀ ℓ, slope Q (v.lowerFace ℓ) ≠ 0) (i j : Fin 4) :
    Q (update (v.upperFace Q i) 7 0) * slope Q (v.upperFace Q j) =
      Q (update (v.upperFace Q j) 7 0) * slope Q (v.upperFace Q i) := by
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  have hc := congrArg (MvPolynomial.eval z) (crossPoly_eq_zero_of_genericAgree hQ h i j)
  rw [crossPoly, map_sub, map_mul, map_mul, map_zero, eval_upperB hQ z i fun _ ↦ hl _,
    eval_upperB hQ z j fun _ ↦ hl _, eval_upperA hQ z i fun _ ↦ hl _,
    eval_upperA hQ z j fun _ ↦ hl _] at hc
  have hP : ∀ k, (∏ m, slope Q ((initialOfCoords z).lowerFace (upperLow k m))) ≠ 0 :=
    fun k ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hl _
  have key : ((∏ m, slope Q ((initialOfCoords z).lowerFace (upperLow i m))) *
      ∏ m, slope Q ((initialOfCoords z).lowerFace (upperLow j m))) *
      (Q (update ((initialOfCoords z).upperFace Q i) 7 0) *
          slope Q ((initialOfCoords z).upperFace Q j) -
        Q (update ((initialOfCoords z).upperFace Q j) 7 0) *
          slope Q ((initialOfCoords z).upperFace Q i)) = 0 := by
    linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (mul_ne_zero (hP i) (hP j)))

/-! ## Project-local Mathlib supplement — the datum `Φ` and its regularity certificate

Parameter ring `K[X₀, …, X₁₅]`: `0 … 10` the initial coordinates
`x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄` (the order of `initialOfCoords`), `11` the
target `f`, `12, 13, 14` the auxiliary `y₁, y₂, y₃`, `15` the symbol `d`. -/

noncomputable section Phi

/-- Slots of the lower face `123` in the parameter ring (slot `7 ↦ f`). -/
def t0c₁₂₃ : Fin 8 → Fin 16 := ![0, 1, 2, 3, 5, 6, 8, 11]
/-- Slots of the lower face `124` in the parameter ring (slot `7 ↦ f`). -/
def t0c₁₂₄ : Fin 8 → Fin 16 := ![0, 1, 2, 4, 5, 7, 9, 11]
/-- Slots of the lower face `134` in the parameter ring (slot `7 ↦ f`). -/
def t0c₁₃₄ : Fin 8 → Fin 16 := ![0, 1, 3, 4, 6, 7, 10, 11]
/-- Slots of the lower face `234` in the parameter ring (slot `7 ↦ f`). -/
def t0c₂₃₄ : Fin 8 → Fin 16 := ![0, 2, 3, 4, 8, 9, 10, 11]

theorem t0c₁₂₃_injective : Injective t0c₁₂₃ := by decide
theorem t0c₁₂₄_injective : Injective t0c₁₂₄ := by decide
theorem t0c₁₃₄_injective : Injective t0c₁₃₄ := by decide
theorem t0c₂₃₄_injective : Injective t0c₂₃₄ := by decide

variable (R : MvPolynomial (Fin 8) K)

/-- Numerator of the slot-1 root: the `X₁`-free part `A₀ X₇ + B₀` of `R`. -/
def slotN : MvPolynomial (Fin 8) K := splitA₀ R 1 * X 7 + splitB₀ R 1
/-- Denominator of the slot-1 root: the `X₁`-coefficient `A₁ X₇ + B₁` of `R`. -/
def slotH : MvPolynomial (Fin 8) K := splitA₁ R 1 * X 7 + splitB₁ R 1
/-- The split determinant `D₁(R)`. -/
def slotD : MvPolynomial (Fin 8) K := splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1

/-- `N₁ = (A₀ f + B₀)|_{L₁₃₄}`. -/
def t0N₁ : MvPolynomial (Fin 16) K := rename t0c₁₃₄ (slotN R)
/-- `h₁ = (A₁ f + B₁)|_{L₁₃₄}`. -/
def t0h₁ : MvPolynomial (Fin 16) K := rename t0c₁₃₄ (slotH R)
/-- `N₂ = (A₀ f + B₀)|_{L₂₃₄}`. -/
def t0N₂ : MvPolynomial (Fin 16) K := rename t0c₂₃₄ (slotN R)
/-- `h₂ = (A₁ f + B₁)|_{L₂₃₄}`. -/
def t0h₂ : MvPolynomial (Fin 16) K := rename t0c₂₃₄ (slotH R)

/-- The double cleared substitution `x₁ = -N₁/h₁`, then `x₂ = -N₂/h₂`. -/
def t0Sub (G : MvPolynomial (Fin 16) K) : MvPolynomial (Fin 16) K :=
  hsub (hsub G 1 (t0N₁ R) (t0h₁ R)) 2 (t0N₂ R) (t0h₂ R)

/-- **The regularity certificate** `H = h₁ h₂ J₁ J₂ s₁₂₃ w₁₂₃ s₁₂₄ w₁₂₄`. Project-local. -/
def t0RegPoly : MvPolynomial (Fin 16) K :=
  t0h₁ R * t0h₂ R * rename t0c₁₃₄ (slotD R) * rename t0c₂₃₄ (slotD R) *
    t0Sub R (rename t0c₁₂₃ (slopePoly R)) * t0Sub R (rename t0c₁₂₃ R) *
    t0Sub R (rename t0c₁₂₄ (slopePoly R)) * t0Sub R (rename t0c₁₂₄ R)

/-- The point `z` with `x₁ = -N₁(z)/h₁(z)` and `x₂ = -N₂(z)/h₂(z)`. -/
def t0Pt (z : Fin 16 → K) : Fin 16 → K :=
  update (update z 2 (-eval z (t0N₂ R) / eval z (t0h₂ R))) 1 (-eval z (t0N₁ R) / eval z (t0h₁ R))

/-- **The datum `v_z`**: coordinates of `t0Pt R z`. Project-local. -/
def t0Datum (z : Fin 16 → K) : Initial K :=
  initialOfCoords fun i : Fin 11 ↦ t0Pt R z (Fin.castLE (by norm_num) i)

variable {R}

private theorem two_nm_N₁ : (2 : Fin 16) ∉ (t0N₁ R).vars :=
  notMem_vars_rename_of_forall_ne (by decide) _
private theorem two_nm_h₁ : (2 : Fin 16) ∉ (t0h₁ R).vars :=
  notMem_vars_rename_of_forall_ne (by decide) _

/-- Evaluation of the double cleared substitution. Project-local. -/
theorem eval_t0Sub {G : MvPolynomial (Fin 16) K} (h1 : AffIn 1 G) (h2 : AffIn 2 G)
    {z : Fin 16 → K} (hh₁ : eval z (t0h₁ R) ≠ 0) (hh₂ : eval z (t0h₂ R) ≠ 0) :
    eval z (t0Sub R G) = eval z (t0h₁ R) * eval z (t0h₂ R) * eval (t0Pt R z) G := by
  rw [t0Sub, eval_hsub (affIn_hsub (by decide) h2 two_nm_N₁ two_nm_h₁) hh₂,
    eval_hsub h1 (by rwa [eval_update_of_notMem_vars two_nm_h₁]),
    eval_update_of_notMem_vars two_nm_h₁, eval_update_of_notMem_vars two_nm_N₁, t0Pt]
  ring

/-- Nonvanishing of the double cleared substitution. Project-local. -/
theorem t0Sub_ne_zero {G : MvPolynomial (Fin 16) K} (h1 : AffIn 1 G) (h2 : AffIn 2 G)
    {k₁ k₂ : Fin 16} (hk₁ : k₁ ∉ G.vars) (hk₂ : k₂ ∉ G.vars) (hk₂N : k₂ ∉ (t0N₁ R).vars)
    (hk₂h : k₂ ∉ (t0h₁ R).vars) (s₁ : SplitPair k₁ (t0N₁ R) (t0h₁ R))
    (s₂ : SplitPair k₂ (t0N₂ R) (t0h₂ R)) (hG : G ≠ 0) : t0Sub R G ≠ 0 :=
  hsub_ne_zero (affIn_hsub (by decide) h2 two_nm_N₁ two_nm_h₁) (notMem_vars_hsub hk₂ hk₂N hk₂h)
    s₂ (hsub_ne_zero h1 hk₁ s₁ hG)

/-- Reversal of the double cleared substitution. Project-local. -/
theorem eq_zero_of_t0Sub_eq_zero {G : MvPolynomial (Fin 16) K} (h1 : AffIn 1 G)
    (h2 : AffIn 2 G) {k₁ k₂ : Fin 16} (hk₁ : k₁ ∉ G.vars) (hk₂ : k₂ ∉ G.vars)
    (hk₂N : k₂ ∉ (t0N₁ R).vars) (hk₂h : k₂ ∉ (t0h₁ R).vars)
    (s₁ : SplitPair k₁ (t0N₁ R) (t0h₁ R)) (s₂ : SplitPair k₂ (t0N₂ R) (t0h₂ R))
    (h0 : t0Sub R G = 0) : G = 0 := by
  by_contra hG
  exact t0Sub_ne_zero h1 h2 hk₁ hk₂ hk₂N hk₂h s₁ s₂ hG h0

section Full

variable (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
include hirr hR hvars

theorem t0_splitPair₁ {w : Fin 8} (hw7 : w ≠ 7) (hw1 : w ≠ 1) (hw : w ∈ R.vars) :
    SplitPair (t0c₁₃₄ w) (t0N₁ R) (t0h₁ R) :=
  splitPair_rename t0c₁₃₄_injective
    (splitPair_slot hirr hR (by decide) hw7 (Ne.symm hw1) (by rw [hvars]; decide) hw)

theorem t0_splitPair₂ {w : Fin 8} (hw7 : w ≠ 7) (hw1 : w ≠ 1) (hw : w ∈ R.vars) :
    SplitPair (t0c₂₃₄ w) (t0N₂ R) (t0h₂ R) :=
  splitPair_rename t0c₂₃₄_injective
    (splitPair_slot hirr hR (by decide) hw7 (Ne.symm hw1) (by rw [hvars]; decide) hw)

omit hirr in
theorem degreeOf_seven_of_full : R.degreeOf 7 = 1 := by
  have h1 := hR 7
  have h0 := mem_vars_iff_degreeOf_ne_zero.mp (show (7 : Fin 8) ∈ R.vars by rw [hvars]; decide)
  omega

omit hirr in
theorem slopePoly_ne_zero_of_full : slopePoly R ≠ 0 :=
  slopePoly_ne_zero_of_mem hR (by rw [hvars]; decide)

/-- **`H ≠ 0`**. Project-local. -/
theorem t0RegPoly_ne_zero : t0RegPoly R ≠ 0 := by
  have hm : ∀ w : Fin 8, w ≠ 0 → w ∈ R.vars := fun w hw ↦ by
    rw [hvars]; fin_cases w <;> simp_all
  have hS := slopePoly_ne_zero_of_full hR hvars
  have hR0 : R ≠ 0 := hirr.ne_zero
  have sa' := t0_splitPair₁ hirr hR hvars (w := 5) (by decide) (by decide) (hm 5 (by decide))
  have sa := t0_splitPair₁ hirr hR hvars (w := 4) (by decide) (by decide) (hm 4 (by decide))
  have sb' := t0_splitPair₂ hirr hR hvars (w := 5) (by decide) (by decide) (hm 5 (by decide))
  have sb := t0_splitPair₂ hirr hR hvars (w := 4) (by decide) (by decide) (hm 4 (by decide))
  have hD : slotD R ≠ 0 := splitDet_ne_zero hirr hR (degreeOf_seven_of_full hR hvars)
    (by decide) (hm 1 (by decide))
  have ren : ∀ {c : Fin 8 → Fin 16}, Injective c → ∀ {F : MvPolynomial (Fin 8) K}, F ≠ 0 →
      rename c F ≠ 0 := fun hc F hF h0 ↦ hF (rename_injective _ hc (by rw [h0, map_zero]))
  have nm : ∀ {c : Fin 8 → Fin 16} {k : Fin 16}, (∀ i, c i ≠ k) →
      ∀ F : MvPolynomial (Fin 8) K, k ∉ (rename c F).vars :=
    fun hk F ↦ notMem_vars_rename_of_forall_ne hk F
  have a3 : ∀ {F : MvPolynomial (Fin 8) K}, PolyMA F → ∀ w : Fin 8,
      AffIn (t0c₁₂₃ w) (rename t0c₁₂₃ F) :=
    fun hF w ↦ affIn_rename t0c₁₂₃_injective (affIn_of_polyMA hF w)
  have a4 : ∀ {F : MvPolynomial (Fin 8) K}, PolyMA F → ∀ w : Fin 8,
      AffIn (t0c₁₂₄ w) (rename t0c₁₂₄ F) :=
    fun hF w ↦ affIn_rename t0c₁₂₄_injective (affIn_of_polyMA hF w)
  have hSm := polyMA_slopePoly hR
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero sa'.h_ne_zero sb'.h_ne_zero) (ren t0c₁₃₄_injective hD))
    (ren t0c₂₃₄_injective hD)) ?_) ?_) ?_) ?_
  · exact t0Sub_ne_zero (a3 hSm 1) (a3 hSm 2) (nm (by decide) _) (nm (by decide) _)
      (nm (by decide) _) (nm (by decide) _) sa' sb' (ren t0c₁₂₃_injective hS)
  · exact t0Sub_ne_zero (a3 hR 1) (a3 hR 2) (nm (by decide) _) (nm (by decide) _)
      (nm (by decide) _) (nm (by decide) _) sa' sb' (ren t0c₁₂₃_injective hR0)
  · exact t0Sub_ne_zero (a4 hSm 1) (a4 hSm 2) (nm (by decide) _) (nm (by decide) _)
      (nm (by decide) _) (nm (by decide) _) sa sb (ren t0c₁₂₄_injective hS)
  · exact t0Sub_ne_zero (a4 hR 1) (a4 hR 2) (nm (by decide) _) (nm (by decide) _)
      (nm (by decide) _) (nm (by decide) _) sa sb (ren t0c₁₂₄_injective hR0)

end Full

theorem slope_update_seven_zero (Q : (Fin 8 → K) → K) (g : Fin 8 → K) :
    slope Q (update g 7 0) = slope Q g := by simp [slope]

theorem solve_update_seven_zero (Q : (Fin 8 → K) → K) (g : Fin 8 → K) :
    solve Q (update g 7 0) = solve Q g := by simp [solve, slope_update_seven_zero]

theorem t0Datum_faceLower₁₂₃ (z : Fin 16 → K) :
    (t0Datum R z).faceLower₁₂₃ = update (t0Pt R z ∘ t0c₁₂₃) 7 0 := by
  funext j; fin_cases j <;> rfl

theorem t0Datum_faceLower₁₂₄ (z : Fin 16 → K) :
    (t0Datum R z).faceLower₁₂₄ = update (t0Pt R z ∘ t0c₁₂₄) 7 0 := by
  funext j; fin_cases j <;> rfl

theorem t0Datum_faceLower₁₃₄ (z : Fin 16 → K) :
    (t0Datum R z).faceLower₁₃₄ = update (t0Pt R z ∘ t0c₁₃₄) 7 0 := by
  funext j; fin_cases j <;> rfl

theorem t0Datum_faceLower₂₃₄ (z : Fin 16 → K) :
    (t0Datum R z).faceLower₂₃₄ = update (t0Pt R z ∘ t0c₂₃₄) 7 0 := by
  funext j; fin_cases j <;> rfl

theorem t0Pt_comp₁₃₄ (z : Fin 16 → K) :
    t0Pt R z ∘ t0c₁₃₄ = update (z ∘ t0c₁₃₄) 1 (-eval z (t0N₁ R) / eval z (t0h₁ R)) := by
  funext j; fin_cases j <;> simp [t0Pt, t0c₁₃₄]

theorem t0Pt_comp₂₃₄ (z : Fin 16 → K) :
    t0Pt R z ∘ t0c₂₃₄ = update (z ∘ t0c₂₃₄) 1 (-eval z (t0N₂ R) / eval z (t0h₂ R)) := by
  funext j; fin_cases j <;> simp [t0Pt, t0c₂₃₄]

theorem t0Pt_apply_of_ne {z : Fin 16 → K} {j : Fin 16} (h1 : j ≠ 1) (h2 : j ≠ 2) :
    t0Pt R z j = z j := by
  rw [t0Pt, update_of_ne h1, update_of_ne h2]

private theorem slotRoot_eq {c : Fin 8 → Fin 16} (hc : c 7 = 11) (z : Fin 16 → K) :
    slotRoot R 1 (z ∘ c) (z 11) = -eval z (rename c (slotN R)) / eval z (rename c (slotH R)) := by
  have : (z ∘ c) 7 = z 11 := by simp [hc]
  simp only [slotRoot, eval_rename, slotN, slotH, map_add, map_mul, eval_X, this]

private theorem lower_slot (hR : PolyMA R) {c : Fin 8 → Fin 16} (hc : c 7 = 11) (z : Fin 16 → K)
    (hh : eval z (rename c (slotH R)) ≠ 0) (hD : eval z (rename c (slotD R)) ≠ 0) :
    slope (evalP R) (update (z ∘ c) 1 (-eval z (rename c (slotN R)) /
        eval z (rename c (slotH R)))) ≠ 0 ∧
      solve (evalP R) (update (z ∘ c) 1 (-eval z (rename c (slotN R)) /
        eval z (rename c (slotH R)))) = z 11 := by
  have h7 : (z ∘ c) 7 = z 11 := by simp [hc]
  have hh' : eval (z ∘ c) (splitA₁ R 1) * z 11 + eval (z ∘ c) (splitB₁ R 1) ≠ 0 := by
    simpa [eval_rename, slotH, hc] using hh
  have hD' : eval (z ∘ c) (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) ≠ 0 := by
    simpa [eval_rename, slotD] using hD
  rw [← slotRoot_eq hc]
  refine ⟨?_, solve_update_slotRoot hR (by decide) _ hh' hD'⟩
  rw [slope_update_slotRoot hR (by decide) _ hh']
  exact div_ne_zero hD' hh'

/-- **The datum on the regular locus**: where `H(z) ≠ 0`, the four lower slopes of
`evalP R` at `v_z` are nonzero, `x₁₃₄ = x₂₃₄ = f`, `x₁₂₃ ≠ f` and `x₁₂₄ ≠ f`.
Project-local. -/
theorem t0Datum_spec (hR : PolyMA R) {z : Fin 16 → K} (hz : eval z (t0RegPoly R) ≠ 0) :
    (∀ ℓ, slope (evalP R) ((t0Datum R z).lowerFace ℓ) ≠ 0) ∧
      (t0Datum R z).x₁₃₄ (evalP R) = z 11 ∧ (t0Datum R z).x₂₃₄ (evalP R) = z 11 ∧
      (t0Datum R z).x₁₂₃ (evalP R) ≠ z 11 ∧ (t0Datum R z).x₁₂₄ (evalP R) ≠ z 11 := by
  simp only [t0RegPoly, map_mul, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨hh₁, hh₂⟩, hJ₁⟩, hJ₂⟩, hs₃⟩, hw₃⟩, hs₄⟩, hw₄⟩ := hz
  have hSm := polyMA_slopePoly hR
  have ev : ∀ {c : Fin 8 → Fin 16}, Injective c → c 1 = 1 → c 2 = 2 →
      ∀ {F : MvPolynomial (Fin 8) K}, PolyMA F →
      eval z (t0Sub R (rename c F)) = eval z (t0h₁ R) * eval z (t0h₂ R) *
        eval (t0Pt R z ∘ c) F := fun hc h1 h2 F hF ↦ by
    rw [eval_t0Sub (h1 ▸ affIn_rename hc (affIn_of_polyMA hF 1))
      (h2 ▸ affIn_rename hc (affIn_of_polyMA hF 2)) hh₁ hh₂, eval_rename]
  have hhh : eval z (t0h₁ R) * eval z (t0h₂ R) ≠ 0 := mul_ne_zero hh₁ hh₂
  rw [ev t0c₁₂₃_injective rfl rfl hSm] at hs₃
  rw [ev t0c₁₂₃_injective rfl rfl hR] at hw₃
  rw [ev t0c₁₂₄_injective rfl rfl hSm] at hs₄
  rw [ev t0c₁₂₄_injective rfl rfl hR] at hw₄
  have hs₃' := right_ne_zero_of_mul hs₃
  have hw₃' := right_ne_zero_of_mul hw₃
  have hs₄' := right_ne_zero_of_mul hs₄
  have hw₄' := right_ne_zero_of_mul hw₄
  rw [eval_slopePoly] at hs₃' hs₄'
  obtain ⟨l3, x3⟩ := lower_slot hR (c := t0c₁₃₄) rfl z hh₁ hJ₁
  obtain ⟨l4, x4⟩ := lower_slot hR (c := t0c₂₃₄) rfl z hh₂ hJ₂
  have hQ := multiAffine_evalP hR
  have top : ∀ {c : Fin 8 → Fin 16}, c 7 = 11 →
      slope (evalP R) (t0Pt R z ∘ c) ≠ 0 → eval (t0Pt R z ∘ c) R ≠ 0 →
      solve (evalP R) (update (t0Pt R z ∘ c) 7 0) ≠ z 11 := fun {c} hc hs hw he ↦ by
    rw [solve_update_seven_zero] at he
    have := (solve_spec hQ _ hs (z 11)).mpr he.symm
    apply hw
    have e7 : t0Pt R z (c 7) = z 11 := by rw [hc]; exact t0Pt_apply_of_ne (by decide) (by decide)
    rwa [show update (t0Pt R z ∘ c) 7 (z 11) = t0Pt R z ∘ c by
      rw [update_eq_self_iff]; exact e7.symm] at this
  refine ⟨fun ℓ ↦ ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · rw [Initial.x₁₂₃, t0Datum_faceLower₁₂₃]; exact top rfl hs₃' hw₃'
  · rw [Initial.x₁₂₄, t0Datum_faceLower₁₂₄]; exact top rfl hs₄' hw₄'
  · fin_cases ℓ
    · change slope _ (t0Datum R z).faceLower₁₂₃ ≠ 0
      rwa [t0Datum_faceLower₁₂₃, slope_update_seven_zero]
    · change slope _ (t0Datum R z).faceLower₁₂₄ ≠ 0
      rwa [t0Datum_faceLower₁₂₄, slope_update_seven_zero]
    · change slope _ (t0Datum R z).faceLower₁₃₄ ≠ 0
      rw [t0Datum_faceLower₁₃₄, slope_update_seven_zero, t0Pt_comp₁₃₄, t0N₁, t0h₁]
      exact l3
    · change slope _ (t0Datum R z).faceLower₂₃₄ ≠ 0
      rw [t0Datum_faceLower₂₃₄, slope_update_seven_zero, t0Pt_comp₂₃₄, t0N₂, t0h₂]
      exact l4
  · rw [Initial.x₁₃₄, t0Datum_faceLower₁₃₄, solve_update_seven_zero, t0Pt_comp₁₃₄, t0N₁, t0h₁]
    exact x3
  · rw [Initial.x₂₃₄, t0Datum_faceLower₂₃₄, solve_update_seven_zero, t0Pt_comp₂₃₄, t0N₂, t0h₂]
    exact x4

end Phi

/-! ## Project-local Mathlib supplement — global PL34 -/

noncomputable section PL34

/-- `E(p; q) = S(p) C(q) - C(p) S(q)` for the slope and constant polynomials of `P`. -/
def t0E (P : MvPolynomial (Fin 8) K) (p q : Fin 8 → K) : K :=
  eval p (slopePoly P) * eval q (constPoly P) - eval p (constPoly P) * eval q (slopePoly P)

theorem vars_slopePoly_subset (P : MvPolynomial (Fin 8) K) :
    (slopePoly P).vars ⊆ P.vars.erase 7 := by
  refine (vars_sub_subset _).trans (Finset.union_subset ?_ ?_) <;>
  exact (vars_aeval_update_subset _ _ _).trans (by simp)

theorem vars_constPoly_subset (P : MvPolynomial (Fin 8) K) :
    (constPoly P).vars ⊆ P.vars.erase 7 :=
  (vars_aeval_update_subset _ _ _).trans (by simp)

variable {P P' : MvPolynomial (Fin 8) K}

theorem t0Form_const (U : Fin 8 → K) :
    evalP (t0Form P P') (update U 7 0) =
      (U 4 - U 5) * eval U (constPoly P) + (U 5 - U 6) * eval U (constPoly P') := by
  rw [eval_t0Form, eval_constPoly, eval_constPoly, update_of_ne (by decide : (4 : Fin 8) ≠ 7),
    update_of_ne (by decide : (5 : Fin 8) ≠ 7), update_of_ne (by decide : (6 : Fin 8) ≠ 7)]

theorem t0Form_slope (U : Fin 8 → K) :
    slope (evalP (t0Form P P')) U =
      (U 4 - U 5) * eval U (slopePoly P) + (U 5 - U 6) * eval U (slopePoly P') := by
  rw [eval_slopePoly, eval_slopePoly, slope, slope, slope, eval_t0Form, eval_t0Form]
  simp only [update_of_ne (by decide : (4 : Fin 8) ≠ 7),
    update_of_ne (by decide : (5 : Fin 8) ≠ 7), update_of_ne (by decide : (6 : Fin 8) ≠ 7)]
  ring

/-- The slope and constant polynomials of `P` (free of `X₄, X₅`) read slots `0, 1, 2, 3, 6`. -/
theorem slots_of_P {F : MvPolynomial (Fin 8) K} (hF : F.vars ⊆ P.vars.erase 7)
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars) {v : Fin 8} (hv : v ∈ F.vars) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 6 := by
  have := hF hv
  rw [Finset.mem_erase] at this
  fin_cases v <;> simp_all

theorem eval_eq_of_slots {F : MvPolynomial (Fin 8) K}
    (hs : ∀ v ∈ F.vars, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 6) {f g : Fin 8 → K}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h6 : f 6 = g 6) :
    eval f F = eval g F :=
  evalP_congr_vars (P := F) fun v hv ↦ by
    rcases hs v hv with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **PL34, common third single**: under the standing T0 hypotheses and generic agreement,
`E(p; q) = 0` whenever `p, q` agree in slots `3` and `6`. Project-local. -/
theorem t0_core_pl34 [Infinite K] (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars)
    (hirr : Irreducible (t0Form P P')) (hvars : (t0Form P P').vars = {1, 2, 3, 4, 5, 6, 7})
    (h : GenericAgree (evalP (t0Form P P'))) {p q : Fin 8 → K} (h3 : p 3 = q 3)
    (h6 : p 6 = q 6) : t0E P p q = 0 := by
  have hR := polyMA_t0Form hP hP' h4 h5 h5' h6'
  have sS := fun v hv ↦ slots_of_P (vars_slopePoly_subset P) h4 h5 (v := v) hv
  have sC := fun v hv ↦ slots_of_P (vars_constPoly_subset P) h4 h5 (v := v) hv
  set e3 : Fin 8 → Fin 16 := ![3, 6, 8, 10, 0, 0, 11, 0] with he3
  set e4 : Fin 8 → Fin 16 := ![4, 7, 9, 10, 0, 0, 11, 0] with he4
  have hE : rename e3 (slopePoly P) * rename e4 (constPoly P) -
      rename e3 (constPoly P) * rename e4 (slopePoly P) = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus (t0RegPoly_ne_zero hirr hR hvars)
      fun z hz ↦ ?_
    obtain ⟨hl, h134, h234, h123, h124⟩ := t0Datum_spec hR hz
    set v := t0Datum (t0Form P P') z with hv
    have wp := const_mul_slope_eq_of_genericAgree (multiAffine_evalP hR) h v hl 2 3
    change evalP (t0Form P P') (update (v.faceUpper₃ _) 7 0) * slope _ (v.faceUpper₄ _) =
      evalP (t0Form P P') (update (v.faceUpper₄ _) 7 0) * slope _ (v.faceUpper₃ _) at wp
    rw [t0Form_const, t0Form_const, t0Form_slope, t0Form_slope] at wp
    simp only [Initial.faceUpper₃, Initial.faceUpper₄, face, Matrix.cons_val, h134, h234,
      sub_self, zero_mul, add_zero] at wp
    have c3 : ∀ F : MvPolynomial (Fin 8) K, (∀ w ∈ F.vars, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 6) →
        eval z (rename e3 F) = eval (face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (v.x₁₂₃ (evalP (t0Form P P')))
          (z 11) (z 11)) F := fun F hF ↦ by
      rw [eval_rename]
      refine eval_eq_of_slots hF ?_ ?_ ?_ ?_ ?_ <;>
        simp [face, he3, hv, t0Datum, initialOfCoords, t0Pt_apply_of_ne]
    have c4 : ∀ F : MvPolynomial (Fin 8) K, (∀ w ∈ F.vars, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 6) →
        eval z (rename e4 F) = eval (face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (v.x₁₂₄ (evalP (t0Form P P')))
          (z 11) (z 11)) F := fun F hF ↦ by
      rw [eval_rename]
      refine eval_eq_of_slots hF ?_ ?_ ?_ ?_ ?_ <;>
        simp [face, he4, hv, t0Datum, initialOfCoords, t0Pt_apply_of_ne]
    rw [map_sub, map_mul, map_mul, c3 _ sS, c3 _ sC, c4 _ sS, c4 _ sC]
    have hd := sub_ne_zero.mpr h123
    have he := sub_ne_zero.mpr h124
    have key : (v.x₁₂₃ (evalP (t0Form P P')) - z 11) * (v.x₁₂₄ (evalP (t0Form P P')) - z 11) *
        (eval (face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (v.x₁₂₃ (evalP (t0Form P P'))) (z 11) (z 11))
            (slopePoly P) *
          eval (face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (v.x₁₂₄ (evalP (t0Form P P'))) (z 11) (z 11))
            (constPoly P) -
        eval (face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (v.x₁₂₃ (evalP (t0Form P P'))) (z 11) (z 11))
            (constPoly P) *
          eval (face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (v.x₁₂₄ (evalP (t0Form P P'))) (z 11) (z 11))
            (slopePoly P)) = 0 := by
      simp only [face] at wp ⊢
      linear_combination -wp
    exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero hd he)
  have := congrArg (MvPolynomial.eval ![0, 0, 0, p 0, q 0, 0, p 1, q 1, p 2, q 2, p 3, p 6, 0, 0, 0, 0]) hE
  rw [map_sub, map_mul, map_mul, map_zero, eval_rename, eval_rename, eval_rename,
    eval_rename] at this
  rw [t0E, ← this, eval_eq_of_slots sS (f := p) rfl rfl rfl rfl rfl]
  congr 1
  · congr 1 <;> refine eval_eq_of_slots (by assumption) ?_ ?_ ?_ ?_ ?_ <;> simp [he3, he4, h3, h6]
  · congr 1 <;> refine eval_eq_of_slots (by assumption) ?_ ?_ ?_ ?_ ?_ <;> simp [he3, he4, h3, h6]

/-- **Rank one in slot 3**: `E(p[3 ↦ s]; p[3 ↦ s']) = (s' - s) D₃(P)(p)`. Project-local. -/
theorem t0E_update_three (hP : PolyMA P) (p : Fin 8 → K) (s s' : K) :
    t0E P (update p 3 s) (update p 3 s') =
      (s' - s) * eval p (splitA₀ P 3 * splitB₁ P 3 - splitA₁ P 3 * splitB₀ P 3) := by
  obtain ⟨a0, a1, b0, b1⟩ := split_nm (R := P) (t := 3) (w := 3) (Or.inl rfl)
  rw [t0E, slopePoly_eq_split hP (t := 3) (by decide), constPoly_eq_split hP (t := 3) (by decide)]
  simp only [map_add, map_mul, map_sub, eval_X, update_self, eval_update_of_notMem_vars a0,
    eval_update_of_notMem_vars a1, eval_update_of_notMem_vars b0, eval_update_of_notMem_vars b1]
  ring

private theorem eval_eq_of_ne_seven {F : MvPolynomial (Fin 8) K} (hF : (7 : Fin 8) ∉ F.vars)
    {f g : Fin 8 → K} (h : ∀ v, v ≠ 7 → f v = g v) : eval f F = eval g F :=
  evalP_congr_vars (P := F) fun v hv ↦ h v fun h7 ↦ hF (h7 ▸ hv)

/-- **Global PL34**: under the standing T0 hypotheses, generic agreement and `D₃(P) = 0`,
`E(p; q) = 0` whenever `p, q` agree in slot `6`. Project-local. -/
theorem t0_global_pl34 [Infinite K] (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars)
    (hirr : Irreducible (t0Form P P')) (hvars : (t0Form P P').vars = {1, 2, 3, 4, 5, 6, 7})
    (h : GenericAgree (evalP (t0Form P P')))
    (hD : splitA₀ P 3 * splitB₁ P 3 - splitA₁ P 3 * splitB₀ P 3 = 0) {p q : Fin 8 → K}
    (h6 : p 6 = q 6) : t0E P p q = 0 := by
  by_cases hS : slopePoly P = 0
  · simp [t0E, hS]
  have n7S : (7 : Fin 8) ∉ (slopePoly P).vars := fun h ↦ by
    simpa using vars_slopePoly_subset P h
  have n7C : (7 : Fin 8) ∉ (constPoly P).vars := fun h ↦ by
    simpa using vars_constPoly_subset P h
  set pm : Fin 8 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 15] with hpm
  set qm : Fin 8 → Fin 16 := ![7, 8, 9, 10, 11, 12, 6, 14] with hqm
  set tm : Fin 8 → Fin 16 := ![0, 1, 2, 10, 4, 5, 6, 15] with htm
  have htm_inj : Injective tm := by rw [htm]; decide
  have hE : rename pm (slopePoly P) * rename qm (constPoly P) -
      rename pm (constPoly P) * rename qm (slopePoly P) = 0 := by
    have hprod : rename tm (slopePoly P) * (rename pm (slopePoly P) * rename qm (constPoly P) -
        rename pm (constPoly P) * rename qm (slopePoly P)) = 0 := by
      apply MvPolynomial.funext
      intro x
      have ht : x ∘ tm = update (x ∘ pm) 3 ((x ∘ qm) 3) := by
        funext j; fin_cases j <;> simp [htm, hpm, hqm]
      have e1 : t0E P (x ∘ tm) (x ∘ qm) = 0 :=
        t0_core_pl34 hP hP' h4 h5 h5' h6' hirr hvars h (by rw [ht]; simp)
          (by rw [ht]; simp [hpm, hqm])
      have e2 : t0E P (x ∘ pm) (x ∘ tm) = 0 := by
        have := t0E_update_three hP (x ∘ pm) ((x ∘ pm) 3) ((x ∘ qm) 3)
        rw [update_eq_self, hD, map_zero, mul_zero] at this
        rw [ht, this]
      simp only [map_mul, map_sub, map_zero, eval_rename]
      simp only [t0E] at e1 e2
      linear_combination (eval (x ∘ pm) (slopePoly P)) * e1 +
        (eval (x ∘ qm) (slopePoly P)) * e2
    exact (mul_eq_zero.mp hprod).resolve_left fun h0 ↦
      hS (rename_injective _ htm_inj (by rw [h0, map_zero]))
  have := congrArg
    (MvPolynomial.eval ![p 0, p 1, p 2, p 3, p 4, p 5, p 6, q 0, q 1, q 2, q 3, q 4, q 5, 0, 0, 0])
    hE
  rw [map_sub, map_mul, map_mul, map_zero, eval_rename, eval_rename, eval_rename,
    eval_rename] at this
  rw [t0E, ← this]
  have ep : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      eval p F = eval (![p 0, p 1, p 2, p 3, p 4, p 5, p 6, q 0, q 1, q 2, q 3, q 4, q 5, 0, 0, 0]
        ∘ pm) F := fun F hF ↦ eval_eq_of_ne_seven hF fun v hv ↦ by
    fin_cases v <;> simp_all
  have eq : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      eval q F = eval (![p 0, p 1, p 2, p 3, p 4, p 5, p 6, q 0, q 1, q 2, q 3, q 4, q 5, 0, 0, 0]
        ∘ qm) F := fun F hF ↦ eval_eq_of_ne_seven hF fun v hv ↦ by
    fin_cases v <;> simp_all
  rw [ep _ n7S, ep _ n7C, eq _ n7S, eq _ n7C]

end PL34

/-! ## Project-local Mathlib supplement — Lemma U -/

noncomputable section LemmaU

variable {P P' : MvPolynomial (Fin 8) K}

private theorem notMem_zero_of_mul {F : MvPolynomial (Fin 8) K} {i j : Fin 8} (hij : i ≠ j)
    (h : (0 : Fin 8) ∉ ((X i - X j) * F).vars) : (0 : Fin 8) ∉ F.vars := by
  intro hF
  apply h
  have hX : (X i - X j : MvPolynomial (Fin 8) K) ≠ 0 :=
    sub_ne_zero.mpr fun e ↦ hij (X_injective e)
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq hX hF0]
  have := mem_vars_iff_degreeOf_ne_zero.mp hF
  omega

/-- Under the standing T0 hypotheses with `vars R = {1, …, 7}`, `P` and `P'` are free of
`X₀`. Project-local. -/
theorem notMem_zero_of_t0 (h5 : (5 : Fin 8) ∉ P.vars) (h5' : (5 : Fin 8) ∉ P'.vars)
    (hvars : (t0Form P P').vars = {1, 2, 3, 4, 5, 6, 7}) :
    (0 : Fin 8) ∉ P.vars ∧ (0 : Fin 8) ∉ P'.vars := by
  have h0R : (0 : Fin 8) ∉ (t0Form P P').vars := by rw [hvars]; decide
  have sub : ∀ c : Fin 8, c ≠ 0 →
      (0 : Fin 8) ∉ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X c))
        (t0Form P P')).vars := fun c hc h ↦ by
    rcases Finset.mem_union.mp (vars_aeval_update_subset _ _ _ h) with h' | h'
    · exact h0R (Finset.mem_of_mem_erase h')
    · rw [vars_X] at h'; exact hc (Finset.mem_singleton.mp h').symm
  constructor
  · have e : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6)) (t0Form P P') =
        (X 4 - X 6) * P := by
      simp only [t0Form, map_add, map_mul, map_sub, aeval_X, update_self,
        update_of_ne (by decide : (4 : Fin 8) ≠ 5), update_of_ne (by decide : (6 : Fin 8) ≠ 5),
        aeval_update_eq_self h5, aeval_update_eq_self h5']
      ring
    exact notMem_zero_of_mul (by decide) (e ▸ sub 6 (by decide))
  · have e : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 4)) (t0Form P P') =
        (X 4 - X 6) * P' := by
      simp only [t0Form, map_add, map_mul, map_sub, aeval_X, update_self,
        update_of_ne (by decide : (4 : Fin 8) ≠ 5), update_of_ne (by decide : (6 : Fin 8) ≠ 5),
        aeval_update_eq_self h5, aeval_update_eq_self h5']
      ring
    exact notMem_zero_of_mul (by decide) (e ▸ sub 4 (by decide))

/-- Slots of `P'` (`1, 2, 3, 4`, entry `4 ↦ d`). -/
def t0π' : Fin 8 → Fin 16 := ![0, 5, 6, 7, 15, 3, 10, 13]
/-- Slots of `q₀ = (y₁, y₂, y₃, f)`. -/
def t0πq : Fin 8 → Fin 16 := ![0, 12, 13, 14, 3, 5, 11, 10]
/-- Slots of `q₄ = (a', b', c, f)`. -/
def t0e₄ : Fin 8 → Fin 16 := ![4, 7, 9, 10, 0, 1, 11, 2]

theorem t0π'_injective : Injective t0π' := by decide
theorem t0e₄_injective : Injective t0e₄ := by decide

variable (P P') in
/-- `W(p'; q₀) = S'(p') C(q₀) - C'(p') S(q₀)` with `p' = (x₁₂, a, a', d)`. -/
def t0W : MvPolynomial (Fin 16) K :=
  rename t0π' (slopePoly P') * rename t0πq (constPoly P) -
    rename t0π' (constPoly P') * rename t0πq (slopePoly P)

/-- `G = hsub(W, d, C_R|_{L₁₂₃}, S_R|_{L₁₂₃})`: `W` with `d` cleared at `x₁₂₃`. -/
def t0G (R : MvPolynomial (Fin 8) K) (P P' : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 16) K :=
  hsub (t0W P P') 15 (rename t0c₁₂₃ (constPoly R)) (rename t0c₁₂₃ (slopePoly R))

theorem notMem_vars_t0W {k : Fin 16} (h1 : ∀ i, t0π' i ≠ k) (h2 : ∀ i, t0πq i ≠ k) :
    k ∉ (t0W P P').vars :=
  nm_sub (nm_mul (notMem_vars_rename_of_forall_ne h1 _) (notMem_vars_rename_of_forall_ne h2 _))
    (nm_mul (notMem_vars_rename_of_forall_ne h1 _) (notMem_vars_rename_of_forall_ne h2 _))

theorem slots4 {F G : MvPolynomial (Fin 8) K} (hF : F.vars ⊆ G.vars.erase 7) {a b c d : Fin 8}
    (hG : ∀ v ∈ G.vars, v ≠ 7 → v = a ∨ v = b ∨ v = c ∨ v = d) :
    ∀ v ∈ F.vars, v = a ∨ v = b ∨ v = c ∨ v = d := fun v hv ↦ by
  have := Finset.mem_erase.mp (hF hv)
  exact hG v this.2 this.1

theorem eval_eq_of_slots4 {F : MvPolynomial (Fin 8) K} {a b c d : Fin 8}
    (hs : ∀ v ∈ F.vars, v = a ∨ v = b ∨ v = c ∨ v = d) {f g : Fin 8 → K}
    (ha : f a = g a) (hb : f b = g b) (hc : f c = g c) (hd : f d = g d) :
    eval f F = eval g F :=
  evalP_congr_vars (P := F) fun v hv ↦ by
    rcases hs v hv with rfl | rfl | rfl | rfl <;> assumption

theorem affIn_t0W (hP' : PolyMA P') : AffIn 15 (t0W P P') := by
  have a := fun {F : MvPolynomial (Fin 8) K} (hF : PolyMA F) ↦
    (affIn_rename t0π'_injective (affIn_of_polyMA hF 4) : AffIn (t0π' 4) (rename t0π' F))
  exact ((a (polyMA_slopePoly hP')).mul_right (notMem_vars_rename_of_forall_ne (by decide) _)).sub
    ((a (polyMA_constPoly hP')).mul_right (notMem_vars_rename_of_forall_ne (by decide) _))

/-- **Lemma U on the locus**: at `z` with `H(z) ≠ 0` and `S(q₄)(z) ≠ 0`, the cleared
polynomial `G` vanishes at the datum point. Project-local. -/
theorem t0_lemmaU_locus [Infinite K] (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars)
    (hirr : Irreducible (t0Form P P')) (hvars : (t0Form P P').vars = {1, 2, 3, 4, 5, 6, 7})
    (h : GenericAgree (evalP (t0Form P P')))
    (hD : splitA₀ P 3 * splitB₁ P 3 - splitA₁ P 3 * splitB₀ P 3 = 0)
    {z : Fin 16 → K} (hz : eval z (t0RegPoly (t0Form P P')) ≠ 0)
    (hq : eval z (rename t0e₄ (slopePoly P)) ≠ 0) :
    eval (t0Pt (t0Form P P') z) (t0G (t0Form P P') P P') = 0 := by
  have hR := polyMA_t0Form hP hP' h4 h5 h5' h6'
  have hQ := multiAffine_evalP hR
  obtain ⟨h0, h0'⟩ := notMem_zero_of_t0 h5 h5' hvars
  have gP : ∀ v ∈ P.vars, v ≠ 7 → v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 6 := fun v hv h7 ↦ by
    fin_cases v <;> simp_all
  have gP' : ∀ v ∈ P'.vars, v ≠ 7 → v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := fun v hv h7 ↦ by
    fin_cases v <;> simp_all
  have sS := slots4 (vars_slopePoly_subset P) gP
  have sC := slots4 (vars_constPoly_subset P) gP
  have sS' := slots4 (vars_slopePoly_subset P') gP'
  have sC' := slots4 (vars_constPoly_subset P') gP'
  obtain ⟨hl, h134, h234, h123, h124⟩ := t0Datum_spec hR hz
  have hs123 : eval (t0Pt (t0Form P P') z) (rename t0c₁₂₃ (slopePoly (t0Form P P'))) ≠ 0 := by
    have := hl 0
    change slope _ (t0Datum (t0Form P P') z).faceLower₁₂₃ ≠ 0 at this
    rwa [t0Datum_faceLower₁₂₃, slope_update_seven_zero, ← eval_slopePoly, ← eval_rename] at this
  have hdx : -eval (t0Pt (t0Form P P') z) (rename t0c₁₂₃ (constPoly (t0Form P P'))) /
      eval (t0Pt (t0Form P P') z) (rename t0c₁₂₃ (slopePoly (t0Form P P'))) =
      (t0Datum (t0Form P P') z).x₁₂₃ (evalP (t0Form P P')) := by
    rw [Initial.x₁₂₃, t0Datum_faceLower₁₂₃, solve_update_seven_zero, solve, eval_rename,
      eval_rename, eval_constPoly, eval_slopePoly]
  rw [t0G, eval_hsub (affIn_t0W hP') hs123, hdx]
  apply mul_eq_zero_of_right
  rw [t0W, map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename]
  have u1 : ∀ F : MvPolynomial (Fin 8) K, (∀ v ∈ F.vars, v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) →
      eval (update (t0Pt (t0Form P P') z) 15
        ((t0Datum (t0Form P P') z).x₁₂₃ (evalP (t0Form P P'))) ∘ t0π') F =
      eval ((t0Datum (t0Form P P') z).faceUpper₁ (evalP (t0Form P P'))) F := fun F hF ↦ by
    refine eval_eq_of_slots4 hF ?_ ?_ ?_ ?_ <;>
      simp [t0π', Initial.faceUpper₁, face, t0Datum, initialOfCoords]
  have u4 : eval z (rename t0e₄ (slopePoly P)) =
      eval ((t0Datum (t0Form P P') z).faceUpper₄ (evalP (t0Form P P'))) (slopePoly P) := by
    rw [eval_rename]
    refine eval_eq_of_slots4 sS ?_ ?_ ?_ ?_
    rotate_left 3
    · simpa [t0e₄, Initial.faceUpper₄, face] using h234.symm
    all_goals simp [t0e₄, Initial.faceUpper₄, face, t0Datum, initialOfCoords, t0Pt_apply_of_ne]
  rw [u1 _ sS', u1 _ sC']
  rw [u4] at hq
  set U₁ := (t0Datum (t0Form P P') z).faceUpper₁ (evalP (t0Form P P')) with hU₁
  set U₄ := (t0Datum (t0Form P P') z).faceUpper₄ (evalP (t0Form P P')) with hU₄
  set Q₀ := update (t0Pt (t0Form P P') z) 15
    ((t0Datum (t0Form P P') z).x₁₂₃ (evalP (t0Form P P'))) ∘ t0πq with hQ₀
  have q6 : Q₀ 6 = z 11 := by
    simp [hQ₀, t0πq, t0Pt_apply_of_ne]
  have a14 : U₁ 6 = z 11 := by simp [hU₁, Initial.faceUpper₁, face, h134]
  have a46 : U₄ 6 = z 11 := by simp [hU₄, Initial.faceUpper₄, face, h234]
  have a45 : U₄ 5 = z 11 := by simp [hU₄, Initial.faceUpper₄, face, h134]
  have a44 : U₄ 4 = (t0Datum (t0Form P P') z).x₁₂₄ (evalP (t0Form P P')) := by
    simp [hU₄, Initial.faceUpper₄, face]
  have a15 : U₁ 5 = (t0Datum (t0Form P P') z).x₁₂₄ (evalP (t0Form P P')) := by
    simp [hU₁, Initial.faceUpper₁, face]
  have a14' : U₁ 4 = (t0Datum (t0Form P P') z).x₁₂₃ (evalP (t0Form P P')) := by
    simp [hU₁, Initial.faceUpper₁, face]
  have wp := const_mul_slope_eq_of_genericAgree hQ h _ hl 0 3
  change evalP (t0Form P P') (update U₁ 7 0) * slope _ U₄ =
    evalP (t0Form P P') (update U₄ 7 0) * slope _ U₁ at wp
  rw [t0Form_const, t0Form_const, t0Form_slope, t0Form_slope, a14, a46, a45, a44, a15,
    a14'] at wp
  have e14 := t0_global_pl34 hP hP' h4 h5 h5' h6' hirr hvars h hD (p := U₁) (q := U₄)
    (by rw [a14, a46])
  have e40 := t0_global_pl34 hP hP' h4 h5 h5' h6' hirr hvars h hD (p := U₄) (q := Q₀)
    (by rw [a46, q6])
  have hef := sub_ne_zero.mpr h124
  rw [t0E] at e14 e40
  generalize (t0Datum (t0Form P P') z).x₁₂₃ (evalP (t0Form P P')) = d at wp
  generalize (t0Datum (t0Form P P') z).x₁₂₄ (evalP (t0Form P P')) = e at wp hef
  generalize z 11 = f at wp hef
  generalize eval U₁ (slopePoly P) = S1 at wp e14 ⊢
  generalize eval U₁ (constPoly P) = C1 at wp e14 ⊢
  generalize eval U₁ (slopePoly P') = S1' at wp ⊢
  generalize eval U₁ (constPoly P') = C1' at wp ⊢
  generalize eval U₄ (slopePoly P) = S4 at wp e14 e40 hq ⊢
  generalize eval U₄ (constPoly P) = C4 at wp e14 e40 ⊢
  generalize eval U₄ (slopePoly P') = S4' at wp ⊢
  generalize eval U₄ (constPoly P') = C4' at wp ⊢
  generalize eval Q₀ (slopePoly P) = S0 at e40 ⊢
  generalize eval Q₀ (constPoly P) = C0 at e40 ⊢
  have hX : (e - f) ^ 2 * (C1' * S4 - C4 * S1') = 0 := by
    linear_combination wp + (e - f) * (d - e) * e14
  have hX0 : C1' * S4 - C4 * S1' = 0 :=
    (mul_eq_zero.mp hX).resolve_left (pow_ne_zero 2 hef)
  have hW : S4 * (S1' * C0 - C1' * S0) = 0 := by
    linear_combination S1' * e40 - S0 * hX0
  exact (mul_eq_zero.mp hW).resolve_left hq

/-- **Lemma U**: under the standing T0 hypotheses, generic agreement, `D₃(P) = 0` and
`X₇ ∈ vars P`, `S'(p') C(q) = C'(p') S(q)` for all `p', q`. Project-local. -/
theorem t0_lemmaU [Infinite K] (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars)
    (hirr : Irreducible (t0Form P P')) (hvars : (t0Form P P').vars = {1, 2, 3, 4, 5, 6, 7})
    (h : GenericAgree (evalP (t0Form P P')))
    (hD : splitA₀ P 3 * splitB₁ P 3 - splitA₁ P 3 * splitB₀ P 3 = 0)
    (h7 : (7 : Fin 8) ∈ P.vars) (p' q : Fin 8 → K) :
    eval p' (slopePoly P') * eval q (constPoly P) -
      eval p' (constPoly P') * eval q (slopePoly P) = 0 := by
  have hR := polyMA_t0Form hP hP' h4 h5 h5' h6'
  obtain ⟨h0, h0'⟩ := notMem_zero_of_t0 h5 h5' hvars
  have gP : ∀ v ∈ P.vars, v ≠ 7 → v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 6 := fun v hv h7 ↦ by
    fin_cases v <;> simp_all
  have gP' : ∀ v ∈ P'.vars, v ≠ 7 → v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := fun v hv h7 ↦ by
    fin_cases v <;> simp_all
  have sS := slots4 (vars_slopePoly_subset P) gP
  have sC := slots4 (vars_constPoly_subset P) gP
  have sS' := slots4 (vars_slopePoly_subset P') gP'
  have sC' := slots4 (vars_constPoly_subset P') gP'
  have hS := slopePoly_ne_zero_of_mem hP h7
  have hH := t0RegPoly_ne_zero hirr hR hvars
  have hS4 : rename t0e₄ (slopePoly P) ≠ 0 := fun h0 ↦
    hS (rename_injective _ t0e₄_injective (by rw [h0, map_zero]))
  have hG1 : AffIn 1 (t0G (t0Form P P') P P') :=
    affIn_hsub_of_coef (notMem_vars_t0W (by decide) (by decide))
      (affIn_rename t0c₁₂₃_injective (affIn_of_polyMA (polyMA_constPoly hR) 1))
      (affIn_rename t0c₁₂₃_injective (affIn_of_polyMA (polyMA_slopePoly hR) 1))
  have hG2 : AffIn 2 (t0G (t0Form P P') P P') :=
    affIn_hsub_of_coef (notMem_vars_t0W (by decide) (by decide))
      (affIn_rename t0c₁₂₃_injective (affIn_of_polyMA (polyMA_constPoly hR) 2))
      (affIn_rename t0c₁₂₃_injective (affIn_of_polyMA (polyMA_slopePoly hR) 2))
  have hΩ : t0Sub (t0Form P P') (t0G (t0Form P P') P P') = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hH hS4) fun z hz ↦ ?_
    rw [map_mul] at hz
    have hz1 := left_ne_zero_of_mul hz
    have hz2 := right_ne_zero_of_mul hz
    have hh : eval z (t0h₁ (t0Form P P')) ≠ 0 ∧ eval z (t0h₂ (t0Form P P')) ≠ 0 := by
      have := hz1
      simp only [t0RegPoly, map_mul, ne_eq, mul_eq_zero, not_or] at this
      exact ⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2⟩
    rw [eval_t0Sub hG1 hG2 hh.1 hh.2,
      t0_lemmaU_locus hP hP' h4 h5 h5' h6' hirr hvars h hD hz1 hz2, mul_zero]
  have nm := fun {k : Fin 16} (hk : ∀ i, t0c₁₂₃ i ≠ k) (F : MvPolynomial (Fin 8) K) ↦
    notMem_vars_rename_of_forall_ne hk F
  have hGz : t0G (t0Form P P') P P' = 0 :=
    eq_zero_of_t0Sub_eq_zero hG1 hG2 (k₁ := 4) (k₂ := 9)
      (notMem_vars_hsub (notMem_vars_t0W (by decide) (by decide)) (nm (by decide) _)
        (nm (by decide) _))
      (notMem_vars_hsub (notMem_vars_t0W (by decide) (by decide)) (nm (by decide) _)
        (nm (by decide) _))
      (notMem_vars_rename_of_forall_ne (by decide) _)
      (notMem_vars_rename_of_forall_ne (by decide) _)
      (t0_splitPair₁ hirr hR hvars (w := 3) (by decide) (by decide) (by rw [hvars]; decide))
      (t0_splitPair₂ hirr hR hvars (w := 5) (by decide) (by decide) (by rw [hvars]; decide)) hΩ
  have sp6 : SplitPair (6 : Fin 8) (constPoly (t0Form P P')) (slopePoly (t0Form P P')) := by
    obtain ⟨a0, a1, b0, b1⟩ := split_nm (R := t0Form P P') (t := 6) (w := 6) (Or.inl rfl)
    refine ⟨_, _, _, _, b0, b1, a0, a1, ?_, ?_,
      splitDet_ne_zero hirr hR (degreeOf_seven_of_full hR hvars) (by decide)
        (by rw [hvars]; decide)⟩
    · rw [constPoly_eq_split hR (t := 6) (by decide)]; ring
    · rw [slopePoly_eq_split hR (t := 6) (by decide)]; ring
  have hW0 : t0W P P' = 0 :=
    eq_zero_of_hsub_eq_zero (affIn_t0W hP') (k := 8) (notMem_vars_t0W (by decide) (by decide))
      (splitPair_rename t0c₁₂₃_injective sp6) hGz
  set x : Fin 16 → K :=
    ![0, 0, 0, 0, 0, p' 1, p' 2, p' 3, 0, 0, 0, q 6, q 1, q 2, q 3, p' 4] with hx
  have := congrArg (MvPolynomial.eval x) hW0
  rw [t0W, map_sub, map_mul, map_mul, map_zero, eval_rename, eval_rename, eval_rename,
    eval_rename] at this
  rw [← this]
  have e1 : ∀ F : MvPolynomial (Fin 8) K, (∀ v ∈ F.vars, v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) →
      eval p' F = eval (x ∘ t0π') F := fun F hF ↦
    eval_eq_of_slots4 hF (by simp [hx, t0π']) (by simp [hx, t0π']) (by simp [hx, t0π'])
      (by simp [hx, t0π'])
  have e2 : ∀ F : MvPolynomial (Fin 8) K, (∀ v ∈ F.vars, v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 6) →
      eval q F = eval (x ∘ t0πq) F := fun F hF ↦
    eval_eq_of_slots4 hF (by simp [hx, t0πq]) (by simp [hx, t0πq]) (by simp [hx, t0πq])
      (by simp [hx, t0πq])
  rw [e1 _ sS', e1 _ sC', e2 _ sS, e2 _ sC]

end LemmaU

/-! ## The exclusion of T0 when `P` involves `X₇` -/

section Exclusion

variable {P P' : MvPolynomial (Fin 8) K}

private theorem not_isUnit_of_eval {A : MvPolynomial (Fin 8) K} {x y : Fin 8 → K}
    (h : eval x A ≠ eval y A) : ¬ IsUnit A := fun hu ↦ by
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  apply h
  rw [hr, eval_C, eval_C]

private theorem vars_eq_empty_of_isUnit {A : MvPolynomial (Fin 8) K} (hu : IsUnit A) :
    A.vars = ∅ := by
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  rw [hr, vars_C]

/-- **T0 exclusion when `P` involves `X₇`**: over an infinite field, for `P, P'` multi-affine
with `X₄, X₅ ∉ vars P`, `X₅, X₆ ∉ vars P'`, an irreducible T0 form
`R = (X₄ - X₅) P + (X₅ - X₆) P'` with `vars R = {1, …, 7}`, `X₇ ∈ vars P` and `D₃(P) = 0`
fails generic agreement. Scope: this subclass of T0 (the mirror case `X₇ ∉ vars P` is
`not_genericAgree_t0`); T1, the N2 cover, O2 and BHCC stay open. Project-local. -/
theorem not_genericAgree_t0_of_mem_vars [Infinite K] (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars)
    (hirr : Irreducible (t0Form P P')) (hvars : (t0Form P P').vars = {1, 2, 3, 4, 5, 6, 7})
    (h7 : (7 : Fin 8) ∈ P.vars)
    (hD : splitA₀ P 3 * splitB₁ P 3 - splitA₁ P 3 * splitB₀ P 3 = 0) :
    ¬ GenericAgree (evalP (t0Form P P')) := by
  intro hG
  have U := t0_lemmaU hP hP' h4 h5 h5' h6' hirr hvars hG hD h7
  have hS := slopePoly_ne_zero_of_mem hP h7
  obtain ⟨q₀, hq₀⟩ := exists_eval_ne_zero_iff.mpr hS
  set σ := eval q₀ (slopePoly P) with hσ
  set κ := eval q₀ (constPoly P) with hκ
  have hCσ : (C σ : MvPolynomial (Fin 8) K) ≠ 0 := by simpa using hq₀
  have hP'eq : C σ * constPoly P' = C κ * slopePoly P' := by
    apply MvPolynomial.funext
    intro p'
    have := U p' q₀
    simp only [map_mul, eval_C]
    linear_combination -this
  have eP := eq_X_seven_mul_slopePoly_add hP
  have eP' := eq_X_seven_mul_slopePoly_add hP'
  have hX45 : ¬ IsUnit (X 4 - X 5 : MvPolynomial (Fin 8) K) :=
    not_isUnit_of_eval (x := fun _ ↦ 0) (y := fun i ↦ if i = 4 then 1 else 0) (by simp)
  by_cases hS' : slopePoly P' = 0
  · have hC' : constPoly P' = 0 := by
      rw [hS', mul_zero] at hP'eq
      exact (mul_eq_zero.mp hP'eq).resolve_left hCσ
    have hP'0 : P' = 0 := by rw [eP', hS', hC', mul_zero, add_zero]
    have hR : t0Form P P' = (X 4 - X 5) * P := by rw [t0Form, hP'0, mul_zero, add_zero]
    rw [hR] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · exact hX45 hu
    · have := vars_eq_empty_of_isUnit hu
      rw [this] at h7
      simp at h7
  obtain ⟨p₀, hp₀⟩ := exists_eval_ne_zero_iff.mpr hS'
  have hPeq : C σ * constPoly P = C κ * slopePoly P := by
    apply MvPolynomial.funext
    intro q
    have u := U p₀ q
    have e0 := congrArg (MvPolynomial.eval p₀) hP'eq
    simp only [map_mul, eval_C] at e0 ⊢
    have key : eval p₀ (slopePoly P') * (σ * eval q (constPoly P) - κ * eval q (slopePoly P)) = 0 := by
      linear_combination σ * u + eval q (slopePoly P) * e0
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hp₀)
  set T := (X 4 - X 5) * slopePoly P + (X 5 - X 6) * slopePoly P' with hT
  have hσ0 : σ ≠ 0 := hq₀
  have hfac : t0Form P P' = (X 7 + C (κ / σ)) * T := by
    have e : C σ * t0Form P P' = C σ * ((X 7 + C (κ / σ)) * T) := by
      have hc : C σ * C (κ / σ) = (C κ : MvPolynomial (Fin 8) K) := by
        rw [← C_mul, mul_div_cancel₀ _ hσ0]
      rw [t0Form, hT]
      linear_combination (C σ * (X 4 - X 5)) * eP + (X 4 - X 5) * hPeq +
        (C σ * (X 5 - X 6)) * eP' + (X 5 - X 6) * hP'eq -
        (X 4 * slopePoly P - X 5 * slopePoly P + X 5 * slopePoly P' - X 6 * slopePoly P') * hc
    exact mul_left_cancel₀ hCσ e
  rw [hfac] at hirr hvars
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact not_isUnit_of_eval (x := fun _ ↦ 0) (y := fun _ ↦ 1) (by simp) hu
  · have h1 : (1 : Fin 8) ∈ ((X 7 + C (κ / σ)) * T).vars := by rw [hvars]; decide
    have := vars_mul (X 7 + C (κ / σ)) T h1
    rw [vars_eq_empty_of_isUnit hu, Finset.union_empty] at this
    have := vars_add_subset _ _ this
    simp at this

/-- **Uniqueness of the one-variable split**. Project-local. -/
theorem split_unique {F : MvPolynomial (Fin 8) K} (hF : PolyMA F) {t : Fin 8} (ht : t ≠ 7)
    {a₀ a₁ b₀ b₁ : MvPolynomial (Fin 8) K} (ha₀ : t ∉ a₀.vars ∧ (7 : Fin 8) ∉ a₀.vars)
    (ha₁ : t ∉ a₁.vars ∧ (7 : Fin 8) ∉ a₁.vars) (hb₀ : t ∉ b₀.vars ∧ (7 : Fin 8) ∉ b₀.vars)
    (hb₁ : t ∉ b₁.vars ∧ (7 : Fin 8) ∉ b₁.vars)
    (h : F = (a₀ + a₁ * X t) * X 7 + (b₀ + b₁ * X t)) :
    a₀ = splitA₀ F t ∧ a₁ = splitA₁ F t ∧ b₀ = splitB₀ F t ∧ b₁ = splitB₁ F t := by
  obtain ⟨A0, A1, B0, B1⟩ := split_nm (R := F) (t := t) (w := t) (Or.inl rfl)
  obtain ⟨A0', A1', B0', B1'⟩ := split_nm (R := F) (t := t) (w := 7) (Or.inr rfl)
  have n7 : (7 : Fin 8) ∉ (X t : MvPolynomial (Fin 8) K).vars := nm_X (Ne.symm ht)
  obtain ⟨e1, e2⟩ := eq_of_add_X_mul_eq (k := 7)
    (nm_add hb₀.2 (nm_mul hb₁.2 n7)) (nm_add ha₀.2 (nm_mul ha₁.2 n7))
    (nm_add B0' (nm_mul B1' n7)) (nm_add A0' (nm_mul A1' n7))
    (by linear_combination (eq_split hF ht).symm.trans h |>.symm)
  obtain ⟨f1, f2⟩ := eq_of_add_X_mul_eq (k := t) hb₀.1 hb₁.1 B0 B1 (by linear_combination e1)
  obtain ⟨g1, g2⟩ := eq_of_add_X_mul_eq (k := t) ha₀.1 ha₁.1 A0 A1 (by linear_combination e2)
  exact ⟨g1, g2, f1, f2⟩

/-- **Split determinants under a renaming fixing `7` and a sign**:
`D_{e t}(-rename e F) = rename e (D_t F)`. Project-local. -/
theorem splitDet_neg_rename {F : MvPolynomial (Fin 8) K} (hF : PolyMA F) (e : Equiv.Perm (Fin 8))
    (he : e 7 = 7) {t : Fin 8} (ht : t ≠ 7) :
    splitA₀ (-rename e F) (e t) * splitB₁ (-rename e F) (e t) -
      splitA₁ (-rename e F) (e t) * splitB₀ (-rename e F) (e t) =
      rename e (splitA₀ F t * splitB₁ F t - splitA₁ F t * splitB₀ F t) := by
  have hei : Injective e := e.injective
  have het : e t ≠ 7 := fun h ↦ ht (hei (h.trans he.symm))
  have hG : PolyMA (-rename e F) := fun v ↦ by
    rw [degreeOf_neg, ← e.apply_symm_apply v, degreeOf_rename_of_injective hei]; exact hF _
  obtain ⟨a0, a1, b0, b1⟩ := split_nm (R := F) (t := t) (w := t) (Or.inl rfl)
  obtain ⟨a0', a1', b0', b1'⟩ := split_nm (R := F) (t := t) (w := 7) (Or.inr rfl)
  have n : ∀ p : MvPolynomial (Fin 8) K, t ∉ p.vars → (7 : Fin 8) ∉ p.vars →
      e t ∉ (-rename e p).vars ∧ (7 : Fin 8) ∉ (-rename e p).vars := fun p h1 h2 ↦ by
    rw [vars_neg]
    exact ⟨nm_rename hei h1, he ▸ nm_rename hei h2⟩
  obtain ⟨u0, u1, v0, v1⟩ := split_unique hG het (n _ a0 a0') (n _ a1 a1') (n _ b0 b0')
    (n _ b1 b1') (by
      conv_lhs => rw [eq_split hF ht]
      simp only [map_add, map_mul, rename_X, he]
      ring)
  rw [← u0, ← u1, ← v0, ← v1]
  simp only [map_sub, map_mul]
  ring

/-- **The reversal maps the T0 form to a T0 form**: `ρ R = t0Form (-ρ P') (-ρ P)` for
`ρ = Symmetry.gen 2`. Project-local. -/
theorem rename_gen_two_t0Form (P P' : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (t0Form P P') =
      t0Form (-rename (Symmetry.gen 2) P') (-rename (Symmetry.gen 2) P) := by
  have e4 : (Symmetry.gen 2) 4 = 6 := rfl
  have e5 : (Symmetry.gen 2) 5 = 5 := rfl
  have e6 : (Symmetry.gen 2) 6 = 4 := rfl
  simp only [t0Form, map_add, map_mul, map_sub, rename_X, e4, e5, e6]
  ring

/-- **T0 exclusion (stretch)**: over an infinite field, for the standing T0 hypotheses, an
irreducible T0 form `R` with `vars R = {1, …, 7}`, `D₃(P) = 0` and `D₁(P') = 0` fails generic
agreement. The case `X₇ ∉ vars P` is transported by the reversal `ρ = Symmetry.gen 2`.
Scope: the T0 class only (as parameterized here); T1, the N2 cover, O2 and BHCC stay open.
Project-local. -/
theorem not_genericAgree_t0 [Infinite K] (hP : PolyMA P) (hP' : PolyMA P')
    (h4 : (4 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars)
    (h5' : (5 : Fin 8) ∉ P'.vars) (h6' : (6 : Fin 8) ∉ P'.vars)
    (hirr : Irreducible (t0Form P P')) (hvars : (t0Form P P').vars = {1, 2, 3, 4, 5, 6, 7})
    (hD : splitA₀ P 3 * splitB₁ P 3 - splitA₁ P 3 * splitB₀ P 3 = 0)
    (hD' : splitA₀ P' 1 * splitB₁ P' 1 - splitA₁ P' 1 * splitB₀ P' 1 = 0) :
    ¬ GenericAgree (evalP (t0Form P P')) := by
  by_cases h7 : (7 : Fin 8) ∈ P.vars
  · exact not_genericAgree_t0_of_mem_vars hP hP' h4 h5 h5' h6' hirr hvars h7 hD
  intro hG
  set ρ := Symmetry.gen 2 with hρ
  have hρi : Injective ρ := ρ.injective
  have hρρ : ∀ j, ρ (ρ j) = j := Symmetry.genFun_genFun 2
  have h7' : (7 : Fin 8) ∈ P'.vars := by
    have h7R : (7 : Fin 8) ∈ (t0Form P P').vars := by rw [hvars]; decide
    by_contra h7'
    refine nm_add (nm_mul (nm_sub (nm_X (by decide)) (nm_X (by decide))) h7)
      (nm_mul (nm_sub (nm_X (by decide)) (nm_X (by decide))) h7') h7R
  have pma : ∀ {F : MvPolynomial (Fin 8) K}, PolyMA F → PolyMA (-rename ρ F) := fun hF v ↦ by
    rw [degreeOf_neg, ← hρρ v, degreeOf_rename_of_injective hρi]; exact hF _
  have nmr : ∀ {F : MvPolynomial (Fin 8) K} {j : Fin 8}, j ∉ F.vars →
      ρ j ∉ (-rename ρ F).vars := fun hj ↦ by rw [vars_neg]; exact nm_rename hρi hj
  have hdeg : ∀ j, (rename ρ (t0Form P P')).degreeOf (ρ j) = (t0Form P P').degreeOf j :=
    fun j ↦ degreeOf_rename_of_injective hρi j
  rw [rename_gen_two_t0Form] at hdeg
  have hirr' : Irreducible (t0Form (-rename ρ P') (-rename ρ P)) := by
    rw [← rename_gen_two_t0Form]
    exact (MulEquiv.irreducible_iff (renameEquiv K ρ).toMulEquiv).mpr hirr
  have hvars' : (t0Form (-rename ρ P') (-rename ρ P)).vars = {1, 2, 3, 4, 5, 6, 7} := by
    ext j
    rw [mem_vars_iff_degreeOf_ne_zero, ← hρρ j, hdeg, ← mem_vars_iff_degreeOf_ne_zero, hvars]
    fin_cases j <;> decide
  have hG' : GenericAgree (evalP (t0Form (-rename ρ P') (-rename ρ P))) := by
    have hev : evalP (t0Form (-rename ρ P') (-rename ρ P)) =
        fun f ↦ evalP (t0Form P P') (f ∘ ρ) := by
      funext f
      rw [← rename_gen_two_t0Form, evalP, eval_rename]
      rfl
    rw [hev]
    exact (genericAgree_comp_gen_two_iff (evalP (t0Form P P'))).mpr hG
  have hD3 : splitA₀ (-rename ρ P') 3 * splitB₁ (-rename ρ P') 3 -
      splitA₁ (-rename ρ P') 3 * splitB₀ (-rename ρ P') 3 = 0 := by
    have := splitDet_neg_rename hP' ρ rfl (t := 1) (by decide)
    rw [hD', map_zero] at this
    exact this
  exact not_genericAgree_t0_of_mem_vars (pma hP') (pma hP) (nmr h6') (nmr h5') (nmr h5)
    (nmr h4) hirr' hvars' (by
      rw [vars_neg, mem_vars_iff_degreeOf_ne_zero]
      change (rename ρ P').degreeOf (ρ 7) ≠ 0
      rw [degreeOf_rename_of_injective hρi]
      exact mem_vars_iff_degreeOf_ne_zero.mp h7')
    hD3 hG'

/-! ## The T0 part of the N2 residual is excluded -/

/-- **Assembly of the T0 exclusion**: over an infinite field, an irreducible multi-affine `R`
with `vars R = {1, …, 7}`, `tdiag R = 0`, `diag₅₆ D₃(R) = 0` and `diag₄₅ D₁(R) = 0` fails
generic agreement (T0 normal form `eq_tripleDiag_form`, `tripleDiag_diag_iff`,
`not_genericAgree_t0`). Scope: the T0 part of the residual only; T1, the N2 cover, O2 and
BHCC stay open. Project-local. -/
theorem not_genericAgree_of_tdiag_eq_zero [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
    (hT : tdiag R = 0)
    (h3 : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0)
    (h1 : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0) :
    ¬ GenericAgree (evalP R) := by
  obtain ⟨P, P', hP, hP', h4, h5, h5', h6', rfl⟩ := eq_tripleDiag_form hR hT
  have hd := tripleDiag_diag_iff hP hP' h4 h5 h5' h6'
  exact not_genericAgree_t0 hP hP' h4 h5 h5' h6' hirr hvars (hd.1.mp h3) (hd.2.mp h1)

/-- **Generic agreement on the full support lies in T1**: over an infinite field, an
irreducible multi-affine `R` with `vars R = {1, …, 7}` and generic agreement has
`tdiag R ≠ 0`, `diag₅₆ D₃(R) = 0` and `diag₄₅ D₁(R) = 0`. Scope: excludes the T0 part of the
residual; T1 itself, the N2 cover, O2 and BHCC stay open. Project-local. -/
theorem tdiag_ne_zero_of_genericAgree [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
    (hG : GenericAgree (evalP R)) :
    tdiag R ≠ 0 ∧
      diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0 ∧
      diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0 := by
  have h3 : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0 := by
    by_contra h
    exact not_genericAgree_vars_full_of_nondeg hirr hR hvars (Or.inl h) hG
  have h1 : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0 := by
    by_contra h
    exact not_genericAgree_vars_full_of_nondeg hirr hR hvars (Or.inr h) hG
  exact ⟨fun hT ↦ not_genericAgree_of_tdiag_eq_zero hirr hR hvars hT h3 h1 hG, h3, h1⟩

/-! ## Lemma Γ: a common diagonal root is impossible -/

/-- **Lemma Γ**: for an irreducible multi-affine `R` with `X₁, X₇ ∈ vars R`, slope `S` and
constant `C`, and `n₀, n₁` free of `X₁, X₅, X₇`, not both zero, the polynomial
`B = n₁ C - n₀ S` cannot vanish under both substitutions `X₅ ↦ X₄` and `X₅ ↦ X₆`.
Scope: a closing lemma for the T1 class; the identity it needs (T1 exclusion), the N2 cover,
O2 and BHCC stay open. Project-local. -/
theorem false_of_common_diag_root {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h1 : (1 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars)
    {n₀ n₁ : MvPolynomial (Fin 8) K}
    (hn₀ : (1 : Fin 8) ∉ n₀.vars ∧ (5 : Fin 8) ∉ n₀.vars ∧ (7 : Fin 8) ∉ n₀.vars)
    (hn₁ : (1 : Fin 8) ∉ n₁.vars ∧ (5 : Fin 8) ∉ n₁.vars ∧ (7 : Fin 8) ∉ n₁.vars)
    (hn : n₀ ≠ 0 ∨ n₁ ≠ 0)
    (h54 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 4))
      (n₁ * constPoly R - n₀ * slopePoly R) = 0)
    (h56 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6))
      (n₁ * constPoly R - n₀ * slopePoly R) = 0) :
    False := by
  set S := slopePoly R with hS
  set C := constPoly R with hC
  -- Step 1: `B = 0`
  have hB : AffIn 5 (n₁ * C - n₀ * S) :=
    ((affIn_of_polyMA (polyMA_constPoly hR) 5).mul_left hn₁.2.1).sub
      ((affIn_of_polyMA (polyMA_slopePoly hR) 5).mul_left hn₀.2.1)
  obtain ⟨B₀, B₁, b0, b1, hBe⟩ := hB
  have sub : ∀ c : Fin 8, c ≠ 5 →
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X c)) (n₁ * C - n₀ * S) =
        B₀ + X c * B₁ := fun c _ ↦ by
    rw [hBe, map_add, map_mul, aeval_X, update_self, aeval_update_eq_self b0,
      aeval_update_eq_self b1]
  rw [sub 4 (by decide)] at h54
  rw [sub 6 (by decide)] at h56
  have hX46 : (X 4 - X 6 : MvPolynomial (Fin 8) K) ≠ 0 :=
    sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne (by decide))
  have hB₁ : B₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination h54 - h56 : (X 4 - X 6) * B₁ = 0)).resolve_left hX46
  have hB₀ : B₀ = 0 := by rw [hB₁, mul_zero, add_zero] at h54; exact h54
  have hnC : n₁ * C = n₀ * S := by
    have := hBe
    rw [hB₀, hB₁, mul_zero, add_zero] at this
    exact sub_eq_zero.mp this
  -- Step 2: `n₁ R = S (n₁ X₇ + n₀)`
  have eR := eq_X_seven_mul_slopePoly_add hR
  have hfac : n₁ * R = S * (n₁ * X 7 + n₀) := by
    rw [← hS, ← hC] at eR
    linear_combination n₁ * eR + hnC
  -- Step 3: primality
  have hR0 : R ≠ 0 := hirr.ne_zero
  have key : ∀ {F : MvPolynomial (Fin 8) K} {j : Fin 8}, R ∣ F → F ≠ 0 → j ∉ F.vars →
      j ∈ R.vars → False := fun {F} {j} hd hF hjF hjR ↦ by
    obtain ⟨q, rfl⟩ := hd
    have hq : q ≠ 0 := by rintro rfl; exact hF (mul_zero R)
    apply hjF
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq hR0 hq]
    have := mem_vars_iff_degreeOf_ne_zero.mp hjR
    omega
  have hdvd : R ∣ S * (n₁ * X 7 + n₀) := hfac ▸ dvd_mul_left R n₁
  rcases hirr.prime.dvd_or_dvd hdvd with hd | hd
  · refine key hd (slopePoly_ne_zero_of_mem hR h7) (fun h ↦ ?_) h7
    have := vars_slopePoly_subset R h
    simp at this
  · have hm0 : n₁ * X 7 + n₀ ≠ 0 := by
      intro h0
      obtain ⟨e0, e1⟩ := eq_zero_of_add_X_mul_eq_zero (k := 7) hn₀.2.2 hn₁.2.2
        (by linear_combination h0)
      rcases hn with h | h
      · exact h e0
      · exact h e1
    refine key hd hm0 ?_ h1
    exact nm_add (nm_mul hn₁.1 (nm_X (by decide))) hn₀.1

end Exclusion

end IntegrableSystems.CubeType
