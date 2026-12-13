module

public import IntegrableSystems.Classification.CubeTypeHomRedLinWitness
public import IntegrableSystems.Classification.CubeTypeHomRedLinPull
public import IntegrableSystems.Classification.CubeTypeHomRedDecl
public import IntegrableSystems.Classification.CubeTypeN2Linear
public import IntegrableSystems.Classification.CubeTypeU0DeclParams
public import IntegrableSystems.Classification.CubeTypeU0DeclBridge
public import IntegrableSystems.Classification.CubeTypeDeclSound
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# The bare edge kernel and its inverse

Blueprint chapter `Classification_CubeTypeHomRedEdgeBare` (queue Q18, O2-E (b2)).

* `bareEdge e p = p X_e + X₇` (the edge kernel with content of degree `0`), its inverse
  `antiBare e p = (X_e + p X₇) · ∏_{u ∉ {e,7}} X_u` (content of degree `6`) and the orbit
  `BEOrbit`.
* `polyMA_bareEdge`, `cubePull_bareEdge_anti`, `genericAgree_bareEdge`: basic facts.
* `u0DeclEquiv_bareEdge_antiBare`, `genericAgree_antiBare` (`K` infinite): inversion.
* `signHom_pull_bareEdge` (characteristic zero): sign-homogeneous pullbacks are `c · bareEdge` or
  `c · antiBare`.
* `rename_bareEdge`, `signHom_bareEdge`, `twist_C_bareEdge`, `twist_C_antiBare`, `beFamily`,
  `polyMA_of_beFamily`, `twistClosed_beFamily`: the twist-closed family.
* `u0DeclEquiv_bareEdge_iff`, `u0DeclEquiv_antiBare_iff`, `u0DeclEquiv_bareEdge_antiBare_iff`
  (characteristic zero): each equivalence holds iff `BEOrbit e p e' p'`.

Scope: one kind of the reducible list (`e ∈ {4,5,6}`, `p ≠ 0`); not O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedEdgeBare

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedDecl (mono cubePull_mono polyMA_mono)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the bare edge kernel -/

section Defs

/-- **The bare edge kernel** `p X_e + X₇` (edge kernel with content of degree `0`).
Project-local (Q18). -/
def bareEdge (e : Fin 8) (p : K) : MvPolynomial (Fin 8) K := C p * X e + X 7

/-- **The inverse of the bare edge** `(X_e + p X₇) · ∏_{u ∉ {e,7}} X_u` (content of degree `6`).
Project-local (Q18). -/
def antiBare (e : Fin 8) (p : K) : MvPolynomial (Fin 8) K :=
  (X e + C p * X 7) * mono ({e, 7}ᶜ : Finset (Fin 8))

/-- **The bare edge orbit**: `e' ∈ {e, ρ e}` and `p' = ± p`. Project-local (Q18). -/
def BEOrbit (e : Fin 8) (p : K) (e' : Fin 8) (p' : K) : Prop :=
  (e' = e ∨ e' = Symmetry.gen 2 e) ∧ (p' = p ∨ p' = -p)

/-- The coefficient vector of the bare edge. -/
private def beVec (e : Fin 8) (p : K) : Fin 8 → K := fun s ↦ if s = e then p else if s = 7 then 1 else 0

private theorem bareEdge_eq_linPoly {e : Fin 8} (he : e ≠ 7) (p : K) :
    bareEdge e p = linPoly (beVec e p) := by
  fin_cases e <;> first | exact absurd rfl he | simp [bareEdge, beVec, linPoly, Fin.sum_univ_eight]

/-- Copy of the private `hrl_polyMA_linPoly` (HomRedLinPull): linear forms are multi-affine. -/
private theorem heb_polyMA_linPoly (a : Fin 8 → K) : PolyMA (linPoly a) := fun v ↦ by
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  rw [degreeOf_X]; split_ifs <;> omega

/-- **The bare edge is multi-affine** (`e ≠ 7`). Project-local. -/
theorem polyMA_bareEdge {e : Fin 8} (he : e ≠ 7) (p : K) : PolyMA (bareEdge e p) := by
  rw [bareEdge_eq_linPoly he]; exact heb_polyMA_linPoly _

/-- Cube pullbacks are additive. -/
private theorem heb_cubePull_add (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp only [cubePull, MvPolynomial.coeff_add, map_add, add_mul, sum_add_distrib]

private theorem heb_mono_single (k : Fin 8) : (mono {k} : MvPolynomial (Fin 8) K) = X k := by
  rw [mono, prod_singleton]

/-- **The pullback of the bare edge by a common datum**. -/
private theorem heb_cubePull (e : Fin 8) (p α β γ δ : K) :
    cubePull (bareEdge e p) (fun _ ↦ (α, β, γ, δ)) =
      C p * ((C α * X e + C β) * ∏ k ∈ ({e}ᶜ : Finset (Fin 8)), (C γ * X k + C δ)) +
        (C α * X 7 + C β) * ∏ k ∈ ({7}ᶜ : Finset (Fin 8)), (C γ * X k + C δ) := by
  rw [bareEdge, ← heb_mono_single e, ← heb_mono_single 7, heb_cubePull_add, cubePull_C_mul,
    cubePull_mono, cubePull_mono, prod_singleton, prod_singleton]
  simp [heb_mono_single]

private theorem heb_compl7 {e : Fin 8} (he : e ≠ 7) :
    ({7}ᶜ : Finset (Fin 8)) = insert e ({e, 7}ᶜ : Finset (Fin 8)) := by
  ext k; simp only [mem_compl, mem_singleton, mem_insert]
  constructor
  · intro h; by_cases hk : k = e
    · exact Or.inl hk
    · exact Or.inr (by tauto)
  · rintro (rfl | h)
    · exact he
    · tauto

private theorem heb_complE {e : Fin 8} (he : e ≠ 7) :
    ({e}ᶜ : Finset (Fin 8)) = insert 7 ({e, 7}ᶜ : Finset (Fin 8)) := by
  ext k; simp only [mem_compl, mem_singleton, mem_insert]
  constructor
  · intro h; by_cases hk : k = 7
    · exact Or.inl hk
    · exact Or.inr (by tauto)
  · rintro (rfl | h)
    · exact fun h ↦ he h.symm
    · tauto

private theorem heb_mono_compl7 {e : Fin 8} (he : e ≠ 7) :
    (mono ({7}ᶜ : Finset (Fin 8)) : MvPolynomial (Fin 8) K) = X e * mono ({e, 7}ᶜ) := by
  rw [mono, heb_compl7 he, prod_insert (by simp), mono]

private theorem heb_mono_complE {e : Fin 8} (he : e ≠ 7) :
    (mono ({e}ᶜ : Finset (Fin 8)) : MvPolynomial (Fin 8) K) = X 7 * mono ({e, 7}ᶜ) := by
  rw [mono, heb_complE he, prod_insert (by simp), mono]

private theorem heb_prod_anti (S : Finset (Fin 8)) (γ : K) :
    ∏ k ∈ S, (C γ * X k + C 0 : MvPolynomial (Fin 8) K) = C γ ^ S.card * mono S := by
  simp only [map_zero, add_zero]
  rw [prod_mul_distrib, prod_const, mono]

private theorem heb_card_compl1 (k : Fin 8) : ({k}ᶜ : Finset (Fin 8)).card = 7 := by
  rw [card_compl, card_singleton]; rfl

/-- **The pullback of a bare edge with `δ = 0`**:
`γ⁷ ((p + 1) α ∏ X + β · antiBare e p)`. -/
private theorem heb_cubePull_d0 {e : Fin 8} (he : e ≠ 7) (p α β γ : K) :
    cubePull (bareEdge e p) (fun _ ↦ (α, β, γ, 0)) =
      C (γ ^ 7) * (C ((p + 1) * α) * (X e * X 7 * mono ({e, 7}ᶜ)) + C β * antiBare e p) := by
  rw [heb_cubePull, heb_prod_anti, heb_prod_anti, heb_card_compl1, heb_card_compl1,
    heb_mono_complE he, heb_mono_compl7 he, antiBare]
  simp only [map_mul, map_add, map_pow, map_one]
  ring

/-- **Anti-diagonal pullback of the bare edge**: `cubePull (bareEdge e p) (0, β, γ, 0) =
β γ⁷ · antiBare e p` (`e ≠ 7`, any field). Project-local. -/
theorem cubePull_bareEdge_anti {e : Fin 8} (he : e ≠ 7) (p β γ : K) :
    cubePull (bareEdge e p) (fun _ ↦ (0, β, γ, 0)) = C (β * γ ^ 7) * antiBare e p := by
  rw [heb_cubePull_d0 he]
  simp only [mul_zero, map_zero, zero_mul, zero_add, map_mul]
  ring

/-- **The bare edge is generically agreeing** (`e ∈ {4,5,6}`, any `p`): it is a linear form with
rank-one coefficients and `b₇ = 1`. Project-local. -/
theorem genericAgree_bareEdge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K) :
    GenericAgree (evalP (bareEdge e p)) := by
  have he7 : e ≠ 7 := by rcases he with rfl | rfl | rfl <;> decide
  rw [bareEdge_eq_linPoly he7, evalP_linPoly]
  refine genericAgree_linear_of_rankOne
    (by simp [beVec, show (7 : Fin 8) ≠ e from fun h ↦ he7 h.symm]) ?_
  rcases he with rfl | rfl | rfl <;> simp [RankOne, beVec]

end Defs

/-! ## Project-local Mathlib supplement — inversion of the bare edge -/

section Inversion

/-- **The bare edge is equivalent to its inverse** (`K` infinite, `e ∈ {4,5,6}`, `p ≠ 0`): the
pullback by `(0, 1, 1, 0)` is a declared step. Project-local; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_bareEdge_antiBare [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {p : K} (hp : p ≠ 0) : U0DeclEquiv (evalP (bareEdge e p)) (evalP (antiBare e p)) := by
  have he7 : e ≠ 7 := by rcases he with rfl | rfl | rfl <;> decide
  have h1 : bareEdge e p = 1 * linPoly (beVec e p) := by rw [one_mul, bareEdge_eq_linPoly he7]
  have hv : ∃ v, MobiusPoleWitness (evalP (bareEdge e p)) 0 1 v := by
    rw [h1]
    refine HomRedLinWitness.exists_mobiusPoleWitness_linKernel (by simp) ?_ ?_ ⟨e, he7, ?_⟩
    · rw [← h1]; exact polyMA_bareEdge he7 p
    · rw [← h1]; exact genericAgree_bareEdge he p
    · simp [beVec, hp]
  have hs := u0DeclStep_cubePull_const (polyMA_bareEdge he7 p)
    (g := ((0 : K), 1, 1, 0)) (by simp [gdet]) hv
  rw [cubePull_bareEdge_anti he7, one_pow, mul_one, map_one, one_mul] at hs
  exact Relation.EqvGen.rel _ _ hs

/-- **The inverse of the bare edge is generically agreeing** (`K` infinite, `e ∈ {4,5,6}`,
`p ≠ 0`). Project-local; not O2-complete, not BHCC. -/
theorem genericAgree_antiBare [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {p : K}
    (hp : p ≠ 0) : GenericAgree (evalP (antiBare e p)) :=
  (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_bareEdge_antiBare he hp)).mp
    (genericAgree_bareEdge he p)

end Inversion

/-! ## Project-local Mathlib supplement — sign-homogeneous pullbacks of the bare edge -/

section Shapes

open IntegrableSystems.CubeType.HomRedLinPull (ParityPure parityPure_of_signHom parityPure_C_mul_iff)

/-- Copy of the private `hrl_coeff_prod_affine` (HomRedLinPull), on all eight slots: squarefree
coefficients of a product of affine factors in distinct variables. -/
private theorem heb_coeff_prod (A B : Fin 8 → K) (W : Finset (Fin 8)) :
    (∏ k, (C (A k) * X k + C (B k) : MvPolynomial (Fin 8) K)).coeff
        (Multiaffine.squarefreeExponent W) = ∏ k, if k ∈ W then A k else B k := by
  rw [prod_add, coeff_sum]
  have e : ∀ t : Finset (Fin 8), (∏ k ∈ t, (C (A k) * X k : MvPolynomial (Fin 8) K)) *
      ∏ k ∈ univ \ t, C (B k) =
        monomial (Multiaffine.squarefreeExponent t) ((∏ k ∈ t, A k) * ∏ k ∈ univ \ t, B k) := by
    intro t
    rw [prod_mul_distrib, ← map_prod, ← map_prod, Multiaffine.prod_X_eq_monomial,
      C_mul_monomial, mul_one, mul_comm, C_mul_monomial, mul_comm (∏ k ∈ univ \ t, B k)]
  simp only [e, coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  rw [sum_ite_eq' univ.powerset W, if_pos (mem_powerset.mpr (subset_univ W)), prod_ite]
  congr 1
  · congr 1; ext k; simp
  · congr 1; ext k; simp

private theorem heb_prod_split (e : Fin 8) (α β γ δ : K) :
    (C α * X e + C β) * ∏ k ∈ ({e}ᶜ : Finset (Fin 8)), (C γ * X k + C δ) =
      ∏ k, (C (if k = e then α else γ) * X k + C (if k = e then β else δ) :
        MvPolynomial (Fin 8) K) := by
  rw [← mul_prod_erase univ _ (mem_univ e), ← compl_singleton]
  simp only [↓reduceIte]
  congr 1
  refine prod_congr rfl fun k hk ↦ ?_
  have : k ≠ e := by simpa using hk
  simp [this]

/-- **Squarefree coefficients of a pullback of the bare edge** by a common datum. -/
private theorem heb_coeff (e : Fin 8) (p α β γ δ : K) (W : Finset (Fin 8)) :
    (cubePull (bareEdge e p) (fun _ ↦ (α, β, γ, δ))).coeff (Multiaffine.squarefreeExponent W) =
      p * (∏ k, if k ∈ W then (if k = e then α else γ) else (if k = e then β else δ)) +
        ∏ k, if k ∈ W then (if k = 7 then α else γ) else (if k = 7 then β else δ) := by
  rw [heb_cubePull, heb_prod_split e, heb_prod_split 7, MvPolynomial.coeff_add, coeff_C_mul,
    heb_coeff_prod, heb_coeff_prod]

/-- The eight coefficients used by the shape argument (`e ∈ {4,5,6}`). -/
private theorem heb_coeffs {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p α β γ δ : K) :
    let c : Finset (Fin 8) → K := fun W ↦
      (cubePull (bareEdge e p) (fun _ ↦ (α, β, γ, δ))).coeff (Multiaffine.squarefreeExponent W)
    c ∅ = (p + 1) * β * δ ^ 7 ∧ c {0} = (p + 1) * β * γ * δ ^ 6 ∧
      c {e} = p * α * δ ^ 7 + β * γ * δ ^ 6 ∧ c {7} = p * β * γ * δ ^ 6 + α * δ ^ 7 ∧
      c {e, 7} = (p + 1) * α * γ * δ ^ 6 ∧ c {e, 0} = p * α * γ * δ ^ 6 + β * γ ^ 2 * δ ^ 5 ∧
      c univ = (p + 1) * α * γ ^ 7 ∧ c {e}ᶜ = p * β * γ ^ 7 + α * γ ^ 6 * δ := by
  intro c
  simp only [c, heb_coeff]
  rcases he with rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.prod_univ_eight] <;> ring

/-- The diagonal-type pullback (`γ = 0`) when its constant term vanishes. -/
private theorem heb_cubePull_c0 (e : Fin 8) {p β : K} (hb : (p + 1) * β = 0) (α δ : K) :
    cubePull (bareEdge e p) (fun _ ↦ (α, β, 0, δ)) = C (α * δ ^ 7) * bareEdge e p := by
  have hC : (C ((p + 1) * β) : MvPolynomial (Fin 8) K) = 0 := by rw [hb, map_zero]
  simp only [map_mul, map_add, map_one] at hC
  rw [heb_cubePull, bareEdge]
  simp only [map_zero, zero_mul, zero_add, prod_const, heb_card_compl1, map_mul, map_pow]
  linear_combination (C δ ^ 7) * hC

private theorem heb_ne_zero {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    e ≠ 7 ∧ e ≠ 0 := by
  rcases he with rfl | rfl | rfl <;> decide

/-- **Sign-homogeneous pullbacks of the bare edge** (characteristic zero, `e ∈ {4,5,6}`,
`p ≠ 0`): if `gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (bareEdge e p) g` is sign-homogeneous, the
pullback is `c · bareEdge e p` or `c · antiBare e p` for some `c ≠ 0`. Project-local; not
O2-complete, not BHCC. -/
theorem signHom_pull_bareEdge [CharZero K] {e : Fin 8} {p : K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hp : p ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (bareEdge e p) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (bareEdge e p) (fun _ ↦ g) = C c * bareEdge e p ∨
      cubePull (bareEdge e p) (fun _ ↦ g) = C c * antiBare e p) := by
  obtain ⟨he7, he0⟩ := heb_ne_zero he
  have hMA : PolyMA (C κ * cubePull (bareEdge e p) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg
  obtain ⟨c0, cu, ce, c7, ce7, ceu, cU, cEc⟩ := heb_coeffs he p α β γ δ
  beta_reduce at c0 cu ce c7 ce7 ceu cU cEc
  have k1 : ∀ k : Fin 8, ({k} : Finset (Fin 8)).card = 1 := fun k ↦ card_singleton k
  have k2 : ({e, 7} : Finset (Fin 8)).card = 2 := card_pair he7
  have k2' : ({e, 0} : Finset (Fin 8)).card = 2 := card_pair he0
  have k8 : (univ : Finset (Fin 8)).card = 8 := by rw [card_univ, Fintype.card_fin]
  have k7 : ({e}ᶜ : Finset (Fin 8)).card = 7 := heb_card_compl1 e
  have hcd : γ = 0 ∨ δ = 0 := by
    by_contra h
    push Not at h
    obtain ⟨hγ, hδ⟩ := h
    have hb : (p + 1) * β = 0 := by
      by_contra hne
      have := hPP ∅ {0} (by rw [c0]; exact mul_ne_zero hne (pow_ne_zero _ hδ))
        (by rw [cu]; exact mul_ne_zero (mul_ne_zero hne hγ) (pow_ne_zero _ hδ))
      rw [k1, card_empty] at this
      exact absurd this (by decide)
    have ha : (p + 1) * α = 0 := by
      by_contra hne
      have h0 : (p + 1) * α * γ * δ ^ 6 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hne hγ) (pow_ne_zero _ hδ)
      have hc1 : p * α * δ ^ 7 + β * γ * δ ^ 6 = 0 := by
        by_contra h1
        have := hPP {e, 7} {e} (by rw [ce7]; exact h0) (by rw [ce]; exact h1)
        rw [k2, k1] at this
        exact absurd this (by decide)
      have hc2 : p * β * γ * δ ^ 6 + α * δ ^ 7 = 0 := by
        by_contra h1
        have := hPP {e, 7} {7} (by rw [ce7]; exact h0) (by rw [c7]; exact h1)
        rw [k2, k1] at this
        exact absurd this (by decide)
      have e1 : p * α * δ + β * γ = 0 := by
        have : δ ^ 6 * (p * α * δ + β * γ) = 0 := by linear_combination hc1
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hδ)
      have e2 : p * β * γ + α * δ = 0 := by
        have : δ ^ 6 * (p * β * γ + α * δ) = 0 := by linear_combination hc2
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hδ)
      have hp1 : p - 1 = 0 := by
        have : (p - 1) * ((p + 1) * α * δ) = 0 := by linear_combination p * e1 - e2
        exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hne hδ)
      obtain rfl : p = 1 := by linear_combination hp1
      have hβ : β = 0 := by
        have : (2 : K) * β = 0 := by linear_combination hb
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      have hα : α ≠ 0 := fun h ↦ hne (by rw [h, mul_zero])
      subst hβ
      exact mul_ne_zero hα hδ (by linear_combination e2)
    have hp1 : p + 1 = 0 := by
      by_contra hne
      have hα : α = 0 := (mul_eq_zero.mp ha).resolve_left hne
      have hβ : β = 0 := (mul_eq_zero.mp hb).resolve_left hne
      exact hg (by rw [hα, hβ]; ring)
    obtain rfl : p = -1 := by linear_combination hp1
    have hc1 : -1 * α * δ ^ 7 + β * γ * δ ^ 6 ≠ 0 := by
      intro h
      have : δ ^ 6 * (α * δ - β * γ) = 0 := by linear_combination -h
      exact hg ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hδ))
    have hc2 : -1 * α * γ * δ ^ 6 + β * γ ^ 2 * δ ^ 5 ≠ 0 := by
      intro h
      have : (γ * δ ^ 5) * (α * δ - β * γ) = 0 := by linear_combination -h
      exact hg ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hγ (pow_ne_zero _ hδ)))
    have := hPP {e} {e, 0} (by rw [ce]; exact hc1) (by rw [ceu]; exact hc2)
    rw [k1, k2'] at this
    exact absurd this (by decide)
  rcases hcd with rfl | rfl
  · have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hb : (p + 1) * β = 0 := by
      by_contra hne
      have := hPP {7} ∅ (by rw [c7]; simp [hα, hδ])
        (by rw [c0]; exact mul_ne_zero hne (pow_ne_zero _ hδ))
      rw [k1, card_empty] at this
      exact absurd this (by decide)
    exact ⟨α * δ ^ 7, mul_ne_zero hα (pow_ne_zero _ hδ), Or.inl (heb_cubePull_c0 e hb α δ)⟩
  · have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have ha : (p + 1) * α = 0 := by
      by_contra hne
      have := hPP univ {e}ᶜ (by rw [cU]; exact mul_ne_zero hne (pow_ne_zero _ hγ))
        (by rw [cEc]; simp [hp, hβ, hγ])
      rw [k8, k7] at this
      exact absurd this (by decide)
    refine ⟨β * γ ^ 7, mul_ne_zero hβ (pow_ne_zero _ hγ), Or.inr ?_⟩
    rw [heb_cubePull_d0 he7, ha, map_zero, zero_mul, zero_add, ← mul_assoc, ← C_mul, mul_comm β]

end Shapes

/-! ## Project-local Mathlib supplement — the twist-closed bare edge family -/

section Closed

/-- Copy of the private `hrl_rho_rho` (HomRedLinPull): the reversal is an involution. -/
private theorem heb_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem heb_rho_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Symmetry.gen 2 e = 4 ∨ Symmetry.gen 2 e = 5 ∨ Symmetry.gen 2 e = 6 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem heb_ne7 {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

/-- **Renaming the bare edge by the reversal**: `rename ρ (bareEdge e p) = bareEdge (ρ e) p`.
Project-local. -/
theorem rename_bareEdge (e : Fin 8) (p : K) :
    rename (Symmetry.gen 2) (bareEdge e p) = bareEdge (Symmetry.gen 2 e) p := by
  have h7 : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  simp only [bareEdge, map_add, map_mul, rename_C, rename_X, h7]

/-- **The bare edge is sign-homogeneous** (`ε = -1`). Project-local. -/
theorem signHom_bareEdge (e : Fin 8) (p : K) : SignHom (evalP (bareEdge e p)) :=
  ⟨-1, fun f ↦ by simp [evalP, bareEdge]; ring⟩

/-- **The checkerboard twist of a scaled bare edge** (`e ∈ {4,5,6}`):
`twist χ (c · bareEdge e q) = -c · bareEdge e (-q)`. Project-local. -/
theorem twist_C_bareEdge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (c q : K) :
    twist checkerboard (evalP (C c * bareEdge e q)) = evalP (C (-c) * bareEdge e (-q)) := by
  funext f
  rcases he with rfl | rfl | rfl <;> simp [twist, evalP, bareEdge, checkerboard] <;> ring

private theorem heb_compl_eq {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    ({e, 7}ᶜ : Finset (Fin 8)) =
      if e = 4 then {0, 1, 2, 3, 5, 6} else if e = 5 then {0, 1, 2, 3, 4, 6}
        else {0, 1, 2, 3, 4, 5} := by
  rcases he with rfl | rfl | rfl <;> decide

/-- **The checkerboard twist of a scaled inverse bare edge** (`e ∈ {4,5,6}`):
`twist χ (c · antiBare e q) = -c · antiBare e (-q)`. Project-local. -/
theorem twist_C_antiBare {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (c q : K) :
    twist checkerboard (evalP (C c * antiBare e q)) = evalP (C (-c) * antiBare e (-q)) := by
  funext f
  have hc := heb_compl_eq he
  rcases he with rfl | rfl | rfl <;>
    · simp only [↓reduceIte, Fin.reduceEq] at hc
      simp [twist, evalP, antiBare, mono, hc, checkerboard]

/-- **The bare edge family** of `(e, p)`: the bare edges with data in `BEOrbit e p`.
Project-local. -/
def beFamily (e : Fin 8) (p : K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ e' q, BEOrbit e p e' q ∧ R = bareEdge e' q

private theorem heb_orbit_data {e e' : Fin 8} {p q : K} (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0)
    (h : BEOrbit e p e' q) : (e' = 4 ∨ e' = 5 ∨ e' = 6) ∧ q ≠ 0 := by
  obtain ⟨h1 | h1, h2 | h2⟩ := h <;> subst h1 h2
  · exact ⟨he, hp⟩
  · exact ⟨he, neg_ne_zero.mpr hp⟩
  · exact ⟨heb_rho_edge he, hp⟩
  · exact ⟨heb_rho_edge he, neg_ne_zero.mpr hp⟩

private theorem heb_orbit_refl (e : Fin 8) (p : K) : BEOrbit e p e p := ⟨Or.inl rfl, Or.inl rfl⟩

private theorem heb_orbit_rho {e e' : Fin 8} {p q : K} (h : BEOrbit e p e' q) :
    BEOrbit e p (Symmetry.gen 2 e') q := by
  obtain ⟨h1 | h1, h2⟩ := h
  · exact ⟨Or.inr (by rw [h1]), h2⟩
  · exact ⟨Or.inl (by rw [h1, heb_rho_rho]), h2⟩

private theorem heb_orbit_neg {e e' : Fin 8} {p q : K} (h : BEOrbit e p e' q) :
    BEOrbit e p e' (-q) := by
  obtain ⟨h1, h2 | h2⟩ := h
  · exact ⟨h1, Or.inr (by rw [h2])⟩
  · exact ⟨h1, Or.inl (by rw [h2, neg_neg])⟩

/-- **Members of the bare edge family are multi-affine**. Project-local. -/
theorem polyMA_of_beFamily {e : Fin 8} {p : K} (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0)
    (R : MvPolynomial (Fin 8) K) (hR : beFamily e p R) : PolyMA R := by
  obtain ⟨e', q, hb, rfl⟩ := hR
  exact polyMA_bareEdge (heb_ne7 (heb_orbit_data he hp hb).1) q

private theorem heb_cond {e e' : Fin 8} {p q : K} (hb : BEOrbit e p e' q) (ε : Bool) :
    ∃ e'', BEOrbit e p e'' q ∧
      cond ε (rename (Symmetry.gen 2) (bareEdge e' q)) (bareEdge e' q) = bareEdge e'' q := by
  cases ε
  · exact ⟨e', hb, rfl⟩
  · exact ⟨_, heb_orbit_rho hb, rename_bareEdge e' q⟩

/-- **The bare edge family is twist-closed** (characteristic zero, `e ∈ {4,5,6}`, `p ≠ 0`).
Project-local. -/
theorem twistClosed_beFamily [CharZero K] {e : Fin 8} {p : K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hp : p ≠ 0) : TwistClosed (beFamily e p) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨e', q, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨e'', hb', hsrc⟩ := heb_cond hb ε
  rw [hsrc] at hsign ht
  obtain ⟨he3, hq⟩ := heb_orbit_data he hp hb'
  have hne7 := heb_ne7 he3
  refine ⟨_, ⟨e'', -q, heb_orbit_neg hb', rfl⟩, ?_⟩
  obtain ⟨c, hc, heq | heq⟩ := signHom_pull_bareEdge he3 hq hg hκ hsign
  · rw [heq, ← mul_assoc, ← C_mul, twist_C_bareEdge he3] at ht
    refine ⟨-(κ * c), neg_ne_zero.mpr (mul_ne_zero hκ hc), false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_bareEdge hne7 _)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · rw [heq, ← mul_assoc, ← C_mul, twist_C_antiBare he3] at ht
    refine ⟨-(κ * c), neg_ne_zero.mpr (mul_ne_zero hκ hc), false, (0, 1, 1, 0), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_bareEdge_anti hne7 _ 1 1]
    simp only [one_pow, mul_one, map_one, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end Closed

/-! ## The bare edge and its inverse modulo the declared relation -/

section Iff

private theorem heb_step_rho {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (q : K) :
    U0DeclEquiv (evalP (bareEdge e q)) (evalP (bareEdge (Symmetry.gen 2 e) q)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_bareEdge (heb_ne7 he) q),
    multiAffine_evalP (polyMA_bareEdge (heb_ne7 (heb_rho_edge he)) q),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_bareEdge])))⟩

private theorem heb_step_neg {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (q : K) :
    U0DeclEquiv (evalP (bareEdge e q)) (evalP (bareEdge e (-q))) := by
  have he7 := heb_ne7 he
  have hMA : PolyMA (C (-1) * bareEdge e (-q)) := by
    rw [← cubePull_id (polyMA_bareEdge he7 (-q)), ← cubePull_C_mul]
    exact polyMA_cubePull _ _
  have ht : twist checkerboard (evalP (bareEdge e q)) = evalP (C (-1) * bareEdge e (-q)) := by
    have h := twist_C_bareEdge he 1 q
    rw [map_one, one_mul] at h
    exact h
  have s1 : U0DeclEquiv (evalP (bareEdge e q)) (evalP (C (-1) * bareEdge e (-q))) :=
    Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_bareEdge he7 q), multiAffine_evalP hMA,
      Or.inr (Or.inr (Or.inr ⟨ht.symm, -1, by norm_num, fun f ↦ by
        simp [evalP, bareEdge]; ring⟩))⟩
  have s2 : U0DeclEquiv (evalP (C (-1) * bareEdge e (-q))) (evalP (bareEdge e (-q))) :=
    Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hMA, multiAffine_evalP (polyMA_bareEdge he7 (-q)),
      Or.inl ⟨-1, by norm_num, by funext f; simp [evalP]⟩⟩
  exact Relation.EqvGen.trans _ _ _ s1 s2

private theorem heb_eval_bareEdge (e : Fin 8) (q : K) (u : Fin 8) :
    eval (fun k : Fin 8 ↦ if k = u then (1 : K) else 0) (bareEdge e q) =
      (if e = u then q else 0) + if (7 : Fin 8) = u then 1 else 0 := by
  simp [bareEdge]

private theorem heb_eval_antiBare_seven {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (q : K) :
    eval (fun k : Fin 8 ↦ if k = 7 then (1 : K) else 0) (antiBare e q) = 0 := by
  have h0 : (0 : Fin 8) ∈ ({e, 7}ᶜ : Finset (Fin 8)) := by
    rcases he with rfl | rfl | rfl <;> decide
  rw [antiBare, mono, map_mul, map_prod]
  refine mul_eq_zero_of_right _ (prod_eq_zero h0 ?_)
  simp

/-- **Bare edges modulo the declared relation** (characteristic zero): for `e, e' ∈ {4,5,6}` and
`p, p' ≠ 0`, `p X_e + X₇ ~ p' X_{e'} + X₇` iff `BEOrbit e p e' p'`. Project-local; one kind of the
reducible list, not O2-complete, not BHCC. -/
theorem u0DeclEquiv_bareEdge_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (he' : e' = 4 ∨ e' = 5 ∨ e' = 6) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    U0DeclEquiv (evalP (bareEdge e p)) (evalP (bareEdge e' p')) ↔ BEOrbit e p e' p' := by
  constructor
  · intro h
    obtain ⟨R, ⟨e2, q2, hb2, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_beFamily he hp)
      (twistClosed_beFamily he hp) ⟨e, p, heb_orbit_refl e p, rfl⟩ h
    obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
    obtain ⟨e3, hb3, hsrc⟩ := heb_cond hb2 ε
    rw [hsrc] at hE
    obtain ⟨he3, hq3⟩ := heb_orbit_data he hp hb3
    have hsign : SignHom (evalP (C κ * cubePull (bareEdge e3 q2) (fun _ ↦ g))) :=
      hE ▸ signHom_bareEdge e' p'
    have he'7 := heb_ne7 he'
    have he37 := heb_ne7 he3
    obtain ⟨c, hc, heq | heq⟩ := signHom_pull_bareEdge he3 hq3 hg hκ hsign
    · rw [heq, ← mul_assoc, ← C_mul] at hE
      have e7 := congrArg (MvPolynomial.eval (fun k : Fin 8 ↦ if k = 7 then (1 : K) else 0)) hE
      have ee := congrArg (MvPolynomial.eval (fun k : Fin 8 ↦ if k = e' then (1 : K) else 0)) hE
      rw [map_mul, eval_C, heb_eval_bareEdge, heb_eval_bareEdge] at e7 ee
      simp only [he'7, he37, ↓reduceIte, zero_add, mul_one, Ne.symm he'7] at e7 ee
      by_cases h3 : e3 = e'
      · subst h3
        simp only [↓reduceIte, add_zero] at ee
        rw [← e7, one_mul] at ee
        rw [ee]
        exact hb3
      · simp only [h3, ↓reduceIte, add_zero, mul_zero] at ee
        exact absurd ee hp'
    · exfalso
      rw [heq, ← mul_assoc, ← C_mul] at hE
      have e7 := congrArg (MvPolynomial.eval (fun k : Fin 8 ↦ if k = 7 then (1 : K) else 0)) hE
      rw [map_mul, heb_eval_antiBare_seven he3, mul_zero, heb_eval_bareEdge] at e7
      simp [he'7] at e7
  · rintro ⟨h1 | h1, h2 | h2⟩ <;> rw [h1, h2]
    · exact Relation.EqvGen.refl _
    · exact heb_step_neg he p
    · exact heb_step_rho he p
    · exact Relation.EqvGen.trans _ _ _ (heb_step_rho he p) (heb_step_neg (heb_rho_edge he) p)

/-- **Inverse bare edges modulo the declared relation** (characteristic zero): for
`e, e' ∈ {4,5,6}` and `p, p' ≠ 0`, `antiBare e p ~ antiBare e' p'` iff `BEOrbit e p e' p'`.
Project-local; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_antiBare_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (he' : e' = 4 ∨ e' = 5 ∨ e' = 6) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    U0DeclEquiv (evalP (antiBare e p)) (evalP (antiBare e' p')) ↔ BEOrbit e p e' p' := by
  have i1 := u0DeclEquiv_bareEdge_antiBare he hp
  have i2 := u0DeclEquiv_bareEdge_antiBare he' hp'
  rw [← u0DeclEquiv_bareEdge_iff he he' hp hp']
  constructor
  · intro h
    exact Relation.EqvGen.trans _ _ _ i1 (Relation.EqvGen.trans _ _ _ h
      (Relation.EqvGen.symm _ _ i2))
  · intro h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ i1)
      (Relation.EqvGen.trans _ _ _ h i2)

/-- **A bare edge against an inverse bare edge** (characteristic zero): for `e, e' ∈ {4,5,6}` and
`p, p' ≠ 0`, `bareEdge e p ~ antiBare e' p'` iff `BEOrbit e p e' p'`. Project-local; not
O2-complete, not BHCC. -/
theorem u0DeclEquiv_bareEdge_antiBare_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (he' : e' = 4 ∨ e' = 5 ∨ e' = 6) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    U0DeclEquiv (evalP (bareEdge e p)) (evalP (antiBare e' p')) ↔ BEOrbit e p e' p' := by
  have i2 := u0DeclEquiv_bareEdge_antiBare he' hp'
  rw [← u0DeclEquiv_bareEdge_iff he he' hp hp']
  constructor
  · intro h
    exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ i2)
  · intro h
    exact Relation.EqvGen.trans _ _ _ h i2

end Iff

end

end IntegrableSystems.CubeType.HomRedEdgeBare
