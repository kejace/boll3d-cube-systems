module

public import IntegrableSystems.Classification.CubeTypeHomRedVertex
public import IntegrableSystems.Classification.CubeTypeHomRedFactor

/-!
# Linear content rigidity: the vertex kernel with any linear content and the edge kernel

Blueprint chapter `Classification_CubeTypeHomRedLinPull` (queue Q18).

* `ParityPure`, `parityPure_of_signHom`, `parityPure_C_mul_iff`, `parityPure_right_of_mul`,
  `parityPure_left_of_mul`: parity-pure polynomials (all nonzero squarefree coefficients have
  supports of one parity).
* `facePull_linPoly`, `coeff_facePull_linPoly`: face pullbacks of linear forms and the
  division-free coefficient identity `γ δ c_W = γ^|W| δ^(|U|-|W|) (Δ A_W + β γ σ)`.
* `c_eq_zero_or_d_eq_zero_of_parityPure`: rigidity (`|U| ≥ 3`, characteristic zero).
* `antiLinAll`, `cubePull_vertexLin_facePull`, `cubePull_vertexLin_diag_all`,
  `cubePull_vertexLin_anti_all`, `signHom_pull_vertexLin_all`: vertex pullbacks with any linear
  content and their sign-homogeneous shapes.
* `twist_antiLinAll`, `polyMA_of_vlFamily_all`, `twistClosed_vlFamily_all`,
  `u0DeclEquiv_vertexLin_iff_all`: the vertex family is twist-closed and `X₇ · L_a ~ X₇ · L_{a'}`
  iff `VLOrbit a a'` (any nonzero `a`, `a'` with `a₇ = a'₇ = 0`).
* `edgeLin`, `antiEdge`, `LinEData`, `ELOrbit`, `polyMA_edgeLin`, `rename_edgeLin`,
  `signHom_edgeLin`, `twist_edgeLin`, `twist_antiEdge`, `linEData_of_elOrbit`, `elOrbit_smul`,
  `elOrbit_negchi`, `elOrbit_rho`: edge quadrics `(p X_e + X₇) · L` and their orbit.
* `facePull_edgeKernel`, `cubePull_edgeLin_facePull`, `cubePull_edgeLin_diag`,
  `cubePull_edgeLin_anti`, `cubePull_edgeLin_exceptional`, `signHom_pull_edgeLin`: edge
  pullbacks and their sign-homogeneous shapes (stated on the image).
* `elFamily`, `polyMA_of_elFamily`, `twistClosed_elFamily`, `u0DeclEquiv_edgeLin_iff`: the edge
  family is twist-closed and two edge quadrics are declared-equivalent iff their data lie in one
  `ELOrbit`.

Scope: kinds of the reducible list (vertex kernel × any nonzero linear content; top-edge kernel
`p X_e + X₇`, `e ∈ {4,5,6}`, × nonzero linear content on the other six slots). Not a
classification of reducible forms (square kernels, other edges, higher-degree content stay open),
not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedLinPull

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — parity-pure polynomials -/

section Parity

/-- **Parity purity**: all nonzero squarefree coefficients sit at supports of one parity.
Project-local (Q18 linear content rigidity). -/
def ParityPure (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ S T : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S) ≠ 0 →
    P.coeff (Multiaffine.squarefreeExponent T) ≠ 0 → (Even S.card ↔ Even T.card)

/-- **Sign-homogeneity gives parity purity** (characteristic zero, multi-affine). Project-local. -/
theorem parityPure_of_signHom [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : SignHom (evalP P)) : ParityPure P := by
  obtain ⟨ε, hε⟩ := h
  intro S T hS hT
  have tS := coeff_signHom hP hε S
  have tT := coeff_signHom hP hε T
  have eS : (-1 : K) ^ S.card = ε := mul_right_cancel₀ hS tS
  have eT : (-1 : K) ^ T.card = ε := mul_right_cancel₀ hT tT
  have hm1 : (-1 : K) ≠ 1 := by
    intro h
    have : (2 : K) = 0 := by linear_combination -h
    exact two_ne_zero this
  rcases Nat.even_or_odd S.card with h1 | h1 <;> rcases Nat.even_or_odd T.card with h2 | h2
  · exact iff_of_true h1 h2
  · rw [h1.neg_one_pow] at eS; rw [h2.neg_one_pow] at eT
    exact absurd (eT.trans eS.symm) hm1
  · rw [h1.neg_one_pow] at eS; rw [h2.neg_one_pow] at eT
    exact absurd (eS.trans eT.symm) hm1
  · exact iff_of_false (Nat.not_even_iff_odd.mpr h1) (Nat.not_even_iff_odd.mpr h2)

/-- **Parity purity is invariant under nonzero scalars**. Project-local. -/
theorem parityPure_C_mul_iff {P : MvPolynomial (Fin 8) K} {κ : K} (hκ : κ ≠ 0) :
    ParityPure (C κ * P) ↔ ParityPure P := by
  simp only [ParityPure, coeff_C_mul, ne_eq, mul_eq_zero, hκ, false_or]

/-- A nonzero multi-affine polynomial has a nonzero squarefree coefficient. -/
private theorem hrl_exists_coeff_ne {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h : A ≠ 0) :
    ∃ S : Finset (Fin 8), A.coeff (Multiaffine.squarefreeExponent S) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [← Multiaffine.polynomial_recover A hA, Multiaffine.polynomial_eq_sum_monomial]
  simp [Multiaffine.recover, hc]

/-- A squarefree coefficient at a support leaving `U` vanishes when `vars A ⊆ U`. -/
private theorem hrl_coeff_eq_zero_of_vars {A : MvPolynomial (Fin 8) K} {U : Finset (Fin 8)}
    (hAU : A.vars ⊆ U) {S : Finset (Fin 8)} (hS : ¬ S ⊆ U) :
    A.coeff (Multiaffine.squarefreeExponent S) = 0 := by
  by_contra h
  obtain ⟨k, hkS, hkU⟩ := not_subset.mp hS
  apply hkU
  apply hAU
  refine (mem_vars_iff_mem_support k).mpr ⟨_, mem_support_iff.mpr h, ?_⟩
  rw [Multiaffine.squarefreeExponent_support]
  exact hkS

/-- **Parity purity passes to the right factor** of a product on disjoint slots. Project-local. -/
theorem parityPure_right_of_mul {A B : MvPolynomial (Fin 8) K} {U V : Finset (Fin 8)}
    (hA : PolyMA A) (hB : PolyMA B) (hAU : A.vars ⊆ U) (hBV : B.vars ⊆ V) (hUV : Disjoint U V)
    (h : ParityPure (A * B)) (hA0 : A ≠ 0) : ParityPure B := by
  obtain ⟨T, hT⟩ := hrl_exists_coeff_ne hA hA0
  have hTU : T ⊆ U := by
    by_contra hc; exact hT (hrl_coeff_eq_zero_of_vars hAU hc)
  have key : ∀ S : Finset (Fin 8), B.coeff (Multiaffine.squarefreeExponent S) ≠ 0 →
      (A * B).coeff (Multiaffine.squarefreeExponent (S ∪ T)) ≠ 0 ∧
        (S ∪ T).card = S.card + T.card := by
    intro S hS
    have hSV : S ⊆ V := by
      by_contra hc; exact hS (hrl_coeff_eq_zero_of_vars hBV hc)
    have hd : Disjoint S T := disjoint_of_subset_left hSV (disjoint_of_subset_right hTU hUV.symm)
    have h1 : (S ∪ T) ∩ U = T := by
      ext k
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hk | hk, hkU⟩
        · exact absurd (hSV hk) (disjoint_left.mp hUV hkU)
        · exact hk
      · intro hk; exact ⟨Or.inr hk, hTU hk⟩
    have h2 : (S ∪ T) ∩ V = S := by
      ext k
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hk | hk, hkV⟩
        · exact hk
        · exact absurd hkV (disjoint_left.mp hUV (hTU hk))
      · intro hk; exact ⟨Or.inl hk, hSV hk⟩
    have hsub : S ∪ T ⊆ U ∪ V := by
      rw [union_comm U V]; exact union_subset_union hSV hTU
    refine ⟨?_, card_union_of_disjoint hd⟩
    rw [coeff_mul_of_disjoint hA hB hAU hBV hUV, ite_eq_left_of_eq_true _ _ (eq_true hsub), h1, h2]
    exact mul_ne_zero hT hS
  intro S S' hS hS'
  obtain ⟨c1, e1⟩ := key S hS
  obtain ⟨c2, e2⟩ := key S' hS'
  have := h _ _ c1 c2
  rw [e1, e2, Nat.even_add, Nat.even_add] at this
  tauto

/-- **Parity purity passes to the left factor** of a product on disjoint slots. Project-local. -/
theorem parityPure_left_of_mul {A B : MvPolynomial (Fin 8) K} {U V : Finset (Fin 8)}
    (hA : PolyMA A) (hB : PolyMA B) (hAU : A.vars ⊆ U) (hBV : B.vars ⊆ V) (hUV : Disjoint U V)
    (h : ParityPure (A * B)) (hB0 : B ≠ 0) : ParityPure A :=
  parityPure_right_of_mul hB hA hBV hAU hUV.symm (by rwa [mul_comm]) hB0

end Parity

/-! ## Project-local Mathlib supplement — face pullbacks of linear forms -/

section Coeff

/-- Squarefree coefficients of a product of affine factors in distinct variables. -/
private theorem hrl_coeff_prod_affine (T W : Finset (Fin 8)) (p q : Fin 8 → K) :
    (∏ k ∈ T, (C (p k) * X k + C (q k) : MvPolynomial (Fin 8) K)).coeff
        (Multiaffine.squarefreeExponent W) =
      if W ⊆ T then (∏ k ∈ W, p k) * ∏ k ∈ T \ W, q k else 0 := by
  rw [prod_add, coeff_sum]
  have e : ∀ t : Finset (Fin 8), (∏ k ∈ t, (C (p k) * X k : MvPolynomial (Fin 8) K)) *
      ∏ k ∈ T \ t, C (q k) =
        monomial (Multiaffine.squarefreeExponent t) ((∏ k ∈ t, p k) * ∏ k ∈ T \ t, q k) := by
    intro t
    rw [prod_mul_distrib, ← map_prod, ← map_prod, Multiaffine.prod_X_eq_monomial,
      C_mul_monomial, mul_one, mul_comm, C_mul_monomial, mul_comm (∏ k ∈ T \ t, q k)]
  simp only [e, coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  rw [sum_ite_eq' T.powerset W]
  simp only [mem_powerset]

/-- The squarefree exponent of a singleton. -/
private theorem hrl_sqExp_singleton (k : Fin 8) :
    Multiaffine.squarefreeExponent ({k} : Finset (Fin 8)) = Finsupp.single k 1 := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases h : v = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Squarefree coefficients of a linear form. -/
private theorem hrl_coeff_linPoly (a : Fin 8 → K) (S : Finset (Fin 8)) :
    (linPoly a).coeff (Multiaffine.squarefreeExponent S) =
      ∑ s, if ({s} : Finset (Fin 8)) = S then a s else 0 := by
  rw [linPoly, coeff_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [X, C_mul_monomial, mul_one, ← hrl_sqExp_singleton, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

/-- **Face pullback of a linear form**:
`facePull U g (∑ a_s X_s) = ∑_{s ∈ U} a_s (α X_s + β) ∏_{t ∈ U, t ≠ s} (γ X_t + δ)`. Any field.
Project-local. -/
theorem facePull_linPoly (U : Finset (Fin 8)) (a : Fin 8 → K) (α β γ δ : K) :
    facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a) =
      ∑ s ∈ U, C (a s) * (C α * X s + C β) * ∏ t ∈ U.erase s, (C γ * X t + C δ) := by
  rw [facePull]
  simp only [hrl_coeff_linPoly, map_sum, sum_mul]
  rw [sum_comm, ← Fintype.sum_ite_mem U]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [apply_ite C, map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset {s}]
  by_cases hs : s ∈ U
  · simp [hs, sdiff_singleton_eq_erase]
  · simp [hs]

/-- A product with one distinguished factor. -/
private theorem hrl_prod_one (T : Finset (Fin 8)) (s : Fin 8) (x y : K) :
    ∏ k ∈ T, (if k = s then x else y) = if s ∈ T then x * y ^ (T.card - 1) else y ^ T.card := by
  by_cases hs : s ∈ T
  · simp only [hs, ↓reduceIte]
    rw [← mul_prod_erase T _ hs, prod_congr rfl fun k hk ↦
      (by simp [ne_of_mem_erase hk] : (if k = s then x else y) = y),
      prod_const, card_erase_of_mem hs]
    simp
  · simp only [hs, ↓reduceIte]
    rw [prod_congr rfl fun k hk ↦ (by
      have : k ≠ s := fun h ↦ hs (h ▸ hk)
      simp [this] : (if k = s then x else y) = y), prod_const]

/-- One summand of `facePull_linPoly` as a product over `U`. -/
private theorem hrl_term (U : Finset (Fin 8)) {s : Fin 8} (hs : s ∈ U) (α β γ δ : K) :
    (C α * X s + C β) * ∏ t ∈ U.erase s, (C γ * X t + C δ) =
      ∏ k ∈ U, (C (if k = s then α else γ) * X k + C (if k = s then β else δ) :
        MvPolynomial (Fin 8) K) := by
  rw [← mul_prod_erase U _ hs]
  simp only [↓reduceIte]
  congr 1
  exact prod_congr rfl fun t ht ↦ by simp [ne_of_mem_erase ht]

/-- The per-summand coefficient identity behind `coeff_facePull_linPoly`. -/
private theorem hrl_term_coeff {U W : Finset (Fin 8)} (hW : W ⊆ U) {s : Fin 8} (hs : s ∈ U)
    (α β γ δ : K) :
    γ * δ * ((if s ∈ W then α * γ ^ (W.card - 1) else γ ^ W.card) *
        (if s ∈ U \ W then β * δ ^ ((U \ W).card - 1) else δ ^ (U \ W).card)) =
      γ ^ W.card * δ ^ (U.card - W.card) * (if s ∈ W then α * δ else β * γ) := by
  rw [← card_sdiff_of_subset hW]
  by_cases hsW : s ∈ W
  · have h2 : s ∉ U \ W := fun h ↦ (mem_sdiff.mp h).2 hsW
    simp only [hsW, h2, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m, W.card = m + 1 :=
      ⟨W.card - 1, by have := card_pos.mpr ⟨s, hsW⟩; omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring
  · have h2 : s ∈ U \ W := mem_sdiff.mpr ⟨hs, hsW⟩
    simp only [hsW, h2, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m, (U \ W).card = m + 1 :=
      ⟨(U \ W).card - 1, by have := card_pos.mpr ⟨s, h2⟩; omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring

/-- **The division-free coefficient identity** for a face pullback of a linear form vanishing off
`U`: for `W ⊆ U`, `γ δ c_W = γ^|W| δ^(|U| - |W|) (Δ A_W + β γ σ)` with `A_W = ∑_{s ∈ W} a_s`,
`σ = ∑_s a_s`, `Δ = gdet g`. Any field. Project-local. -/
theorem coeff_facePull_linPoly {U : Finset (Fin 8)} {a : Fin 8 → K} (ha : ∀ s, s ∉ U → a s = 0)
    (α β γ δ : K) {W : Finset (Fin 8)} (hW : W ⊆ U) :
    γ * δ * (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a)).coeff
        (Multiaffine.squarefreeExponent W) =
      γ ^ W.card * δ ^ (U.card - W.card) *
        (gdet (α, β, γ, δ) * ∑ s ∈ W, a s + β * γ * ∑ s, a s) := by
  set c := γ ^ W.card * δ ^ (U.card - W.card)
  rw [facePull_linPoly, coeff_sum, mul_sum]
  have key : ∀ s ∈ U, γ * δ * (C (a s) * (C α * X s + C β) *
      ∏ t ∈ U.erase s, (C γ * X t + C δ)).coeff (Multiaffine.squarefreeExponent W) =
        c * (β * γ * a s) + c * (if s ∈ W then (α * δ - β * γ) * a s else 0) := by
    intro s hs
    rw [mul_assoc (C (a s)), hrl_term U hs, coeff_C_mul, hrl_coeff_prod_affine,
      ite_eq_left_of_eq_true _ _ (eq_true hW), hrl_prod_one, hrl_prod_one, mul_left_comm,
      hrl_term_coeff hW hs]
    split_ifs <;> ring
  rw [sum_congr rfl key, sum_add_distrib]
  simp only [← mul_sum]
  rw [sum_ite_mem, inter_eq_right.mpr hW, ← mul_sum,
    sum_subset (subset_univ U) fun s _ hs ↦ ha s hs, gdet]
  ring

end Coeff

/-! ## Project-local Mathlib supplement — the rigidity lemma -/

section Rigid

/-- **Rigidity** (characteristic zero): if `|U| ≥ 3`, `a ≠ 0` vanishes off `U`, `gdet g ≠ 0` and the
face pullback of `linPoly a` on `U` by the common datum `g = (α, β, γ, δ)` is parity-pure, then
`γ = 0` or `δ = 0`. Project-local (Q18 linear content rigidity). -/
theorem c_eq_zero_or_d_eq_zero_of_parityPure [CharZero K] {U : Finset (Fin 8)} (hU : 3 ≤ U.card)
    {a : Fin 8 → K} (ha : ∀ s, s ∉ U → a s = 0) (ha0 : a ≠ 0) {α β γ δ : K}
    (hg : gdet (α, β, γ, δ) ≠ 0)
    (hP : ParityPure (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a))) : γ = 0 ∨ δ = 0 := by
  by_contra hcd
  push Not at hcd
  obtain ⟨hγ, hδ⟩ := hcd
  set Δ := gdet (α, β, γ, δ) with hΔ
  set c : Finset (Fin 8) → K := fun W ↦
    (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent W)
    with hc
  set D : Finset (Fin 8) → K := fun W ↦ Δ * ∑ s ∈ W, a s + β * γ * ∑ s, a s with hDdef
  have hD : ∀ W, W ⊆ U → (c W = 0 ↔ D W = 0) := by
    intro W hW
    have e := coeff_facePull_linPoly ha α β γ δ hW
    have hp : γ ^ W.card * δ ^ (U.card - W.card) ≠ 0 := mul_ne_zero (pow_ne_zero _ hγ)
      (pow_ne_zero _ hδ)
    constructor
    · intro h0
      have : γ ^ W.card * δ ^ (U.card - W.card) * D W = 0 := by
        rw [← e]; simp only [hc] at h0; rw [h0, mul_zero]
      exact (mul_eq_zero.mp this).resolve_left hp
    · intro h0
      have : γ * δ * c W = 0 := by
        simp only [hc]; rw [e]; simp only [hDdef] at h0; rw [h0, mul_zero]
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hγ hδ)
  have hpar : ∀ E O : Finset (Fin 8), Even E.card → ¬ Even O.card → c E ≠ 0 → c O = 0 := by
    intro E O hE hO hcE
    by_contra hcO
    exact hO ((hP E O hcE hcO).mp hE)
  obtain ⟨s, hs⟩ := Function.ne_iff.mp ha0
  have hsU : s ∈ U := by by_contra h; exact hs (ha s h)
  have h2 : 1 < (U.erase s).card := by rw [card_erase_of_mem hsU]; omega
  obtain ⟨t, ht, u, hu, htu⟩ := one_lt_card.mp h2
  have hts : t ≠ s := ne_of_mem_erase ht
  have hus : u ≠ s := ne_of_mem_erase hu
  have htU : t ∈ U := mem_of_mem_erase ht
  have huU : u ∈ U := mem_of_mem_erase hu
  -- the eight sets
  have sstu : ({s, t, u} : Finset (Fin 8)) ⊆ U := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  have ss : ({s} : Finset (Fin 8)) ⊆ U := singleton_subset_iff.mpr hsU
  have st : ({t} : Finset (Fin 8)) ⊆ U := singleton_subset_iff.mpr htU
  have su : ({u} : Finset (Fin 8)) ⊆ U := singleton_subset_iff.mpr huU
  have sst : ({s, t} : Finset (Fin 8)) ⊆ U := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have ssu : ({s, u} : Finset (Fin 8)) ⊆ U := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have stu : ({t, u} : Finset (Fin 8)) ⊆ U := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have se : (∅ : Finset (Fin 8)) ⊆ U := empty_subset U
  have cstu : ¬ Even ({s, t, u} : Finset (Fin 8)).card := by
    rw [card_eq_three.mpr ⟨s, t, u, hts.symm, hus.symm, htu, rfl⟩]; decide
  have cs : ∀ k : Fin 8, ¬ Even ({k} : Finset (Fin 8)).card := fun k ↦ by
    rw [card_singleton]; decide
  have cst : Even ({s, t} : Finset (Fin 8)).card := by rw [card_pair hts.symm]; decide
  have csu : Even ({s, u} : Finset (Fin 8)).card := by rw [card_pair hus.symm]; decide
  have ctu : Even ({t, u} : Finset (Fin 8)).card := by rw [card_pair htu]; decide
  have ce : Even (∅ : Finset (Fin 8)).card := by rw [card_empty]; decide
  have Dstu : D {s, t, u} = Δ * (a s + a t + a u) + β * γ * ∑ s, a s := by
    simp only [hDdef]
    rw [sum_insert (by simp [hts.symm, hus.symm]), sum_pair htu, add_assoc]
  have Dst : D {s, t} = Δ * (a s + a t) + β * γ * ∑ s, a s := by
    simp only [hDdef]; rw [sum_pair hts.symm]
  have Dsu : D {s, u} = Δ * (a s + a u) + β * γ * ∑ s, a s := by
    simp only [hDdef]; rw [sum_pair hus.symm]
  have Dtu : D {t, u} = Δ * (a t + a u) + β * γ * ∑ s, a s := by
    simp only [hDdef]; rw [sum_pair htu]
  have Dk : ∀ k : Fin 8, D {k} = Δ * a k + β * γ * ∑ s, a s := fun k ↦ by
    simp only [hDdef]; rw [sum_singleton]
  have De : D ∅ = β * γ * ∑ s, a s := by simp only [hDdef]; rw [sum_empty, mul_zero, zero_add]
  have hfin : (2 : K) * Δ * a s = 0 := by
    by_cases hE : c {s, t} = 0 ∧ c {s, u} = 0 ∧ c {t, u} = 0 ∧ c ∅ = 0
    · obtain ⟨e1, e2, e3, e4⟩ := hE
      have f1 := (hD _ sst).mp e1
      have f2 := (hD _ ssu).mp e2
      have f3 := (hD _ stu).mp e3
      have f4 := (hD _ se).mp e4
      rw [Dst] at f1; rw [Dsu] at f2; rw [Dtu] at f3; rw [De] at f4
      linear_combination f1 + f2 - f3 - f4
    · obtain ⟨E, hEe, hEc⟩ : ∃ E : Finset (Fin 8), Even E.card ∧ c E ≠ 0 := by
        by_contra hn
        push Not at hn
        exact hE ⟨hn _ cst, hn _ csu, hn _ ctu, hn _ ce⟩
      have f1 := (hD _ sstu).mp (hpar E _ hEe cstu hEc)
      have f2 := (hD _ ss).mp (hpar E _ hEe (cs s) hEc)
      have f3 := (hD _ st).mp (hpar E _ hEe (cs t) hEc)
      have f4 := (hD _ su).mp (hpar E _ hEe (cs u) hEc)
      rw [Dstu] at f1; rw [Dk] at f2 f3 f4
      linear_combination f1 + f2 - f3 - f4
  exact mul_ne_zero (mul_ne_zero two_ne_zero hg) hs hfin

end Rigid

/-! ## Project-local Mathlib supplement — vertex pullbacks with any linear content -/

section VertexPull

open IntegrableSystems.CubeType.HomRedVertex (vertexLin)

private theorem hrl_polyMA_linPoly (a : Fin 8 → K) : PolyMA (linPoly a) := fun v ↦ by
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  rw [degreeOf_X]; split_ifs <;> omega

private theorem hrl_vars_linPoly {U : Finset (Fin 8)} {a : Fin 8 → K}
    (ha : ∀ s, s ∉ U → a s = 0) : (linPoly a).vars ⊆ U := by
  refine (vars_sum_subset _ _).trans ?_
  intro v hv
  simp only [mem_biUnion, mem_univ, true_and] at hv
  obtain ⟨s, hs⟩ := hv
  by_cases has : a s = 0
  · simp [has] at hs
  · rw [vars_C_mul _ has, vars_X] at hs
    rw [mem_singleton.mp hs]
    by_contra h
    exact has (ha s h)

private theorem hrl_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hrl_polyMA_affine (k : Fin 8) (c d : K) :
    PolyMA (C c * X k + C d : MvPolynomial (Fin 8) K) := fun v ↦
  (hrl_degreeOf_affine v k c d).trans (by split_ifs <;> omega)

private theorem hrl_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := hrl_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem hrl_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem hrl_coeff_affine_one (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent {k}) = c := by
  have hne : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  rw [hrl_sqExp_singleton]
  simp [MvPolynomial.coeff_C, hne]

private theorem hrl_coeff_affine_zero (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent ∅) = d := by
  rw [hrl_sqExp_empty]
  simp [MvPolynomial.coeff_C]

/-- The face pullback on one slot of an affine factor. -/
private theorem hrl_facePull_affine (k : Fin 8) (c d : K) (μ : Fin 8 → K × K × K × K) :
    facePull {k} μ (C c * X k + C d) =
      C (c * (μ k).1 + d * (μ k).2.2.1) * X k + C (c * (μ k).2.1 + d * (μ k).2.2.2) := by
  have hpow : ({k} : Finset (Fin 8)).powerset = {∅, {k}} := Finset.val_inj.mp rfl
  rw [facePull, hpow, sum_insert (by simp), sum_singleton, hrl_coeff_affine_one,
    hrl_coeff_affine_zero, sdiff_empty, sdiff_self]
  simp only [bot_eq_empty, prod_empty, prod_singleton, mul_one, map_add, map_mul]
  ring

private theorem hrl_card_seven : ({7}ᶜ : Finset (Fin 8)).card = 7 := by decide

private theorem hrl_off_seven {a : Fin 8 → K} (h7 : a 7 = 0) :
    ∀ s, s ∉ ({7}ᶜ : Finset (Fin 8)) → a s = 0 := fun s hs ↦ by
  rw [mem_compl, not_not, mem_singleton] at hs
  rw [hs, h7]

private theorem hrl_linPoly_compl {a : Fin 8 → K} (h7 : a 7 = 0) :
    linPoly a = ∑ s ∈ ({7}ᶜ : Finset (Fin 8)), C (a s) * X s := by
  rw [linPoly]
  refine (sum_subset (subset_univ _) fun s _ hs ↦ ?_).symm
  rw [hrl_off_seven h7 s hs, map_zero, zero_mul]

/-- **The anti-diagonal shape with any linear content**:
`∑_{s ≠ 7} a_s ∏_{t ∉ {s, 7}} X_t`. Project-local (shape (ii) of `signHom_pull_vertexLin_all`). -/
def antiLinAll (a : Fin 8 → K) : MvPolynomial (Fin 8) K :=
  ∑ s ∈ ({7}ᶜ : Finset (Fin 8)), C (a s) * ∏ t ∈ ({7}ᶜ : Finset (Fin 8)).erase s, X t

/-- **Vertex pullbacks via the face pullback**: for `a₇ = 0`,
`cubePull (X₇ L) g = (α X₇ + β) · facePull U₇ g L`. Any field. Project-local. -/
theorem cubePull_vertexLin_facePull {a : Fin 8 → K} (h7 : a 7 = 0) (α β γ δ : K) :
    cubePull (vertexLin a) (fun _ ↦ (α, β, γ, δ)) =
      (C α * X 7 + C β) * facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (linPoly a) := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 + C 0 := by simp
  have hA : PolyMA (X 7 : MvPolynomial (Fin 8) K) := hX ▸ hrl_polyMA_affine 7 1 0
  have hAU : (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} := hX ▸ hrl_vars_affine 7 1 0
  rw [vertexLin, cubePull_mul_of_disjoint hA (hrl_polyMA_linPoly a) hAU
    (hrl_vars_linPoly (hrl_off_seven h7)) disjoint_compl_right, union_compl, compl_univ,
    prod_empty, mul_one, hX, hrl_facePull_affine]
  simp

/-- **Diagonal vertex pullback, any linear content**: for `a₇ = 0`,
`cubePull (X₇ L) (α, 0, 0, δ) = α² δ⁶ · X₇ L`. Project-local. -/
theorem cubePull_vertexLin_diag_all {a : Fin 8 → K} (h7 : a 7 = 0) (α δ : K) :
    cubePull (vertexLin a) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 2 * δ ^ 6) * vertexLin a := by
  rw [cubePull_vertexLin_facePull h7, facePull_linPoly, vertexLin, hrl_linPoly_compl h7]
  have e : ∀ s ∈ ({7}ᶜ : Finset (Fin 8)),
      ∏ t ∈ ({7}ᶜ : Finset (Fin 8)).erase s, (C 0 * X t + C δ : MvPolynomial (Fin 8) K) =
        C δ ^ 6 := fun s hs ↦ by
    simp only [map_zero, zero_mul, zero_add]
    rw [prod_const, card_erase_of_mem hs, hrl_card_seven]
  rw [sum_congr rfl fun s hs ↦ by rw [e s hs]]
  simp only [mul_sum, map_zero, add_zero, map_mul, map_pow]
  exact sum_congr rfl fun s _ ↦ by ring

/-- **Anti-diagonal vertex pullback, any linear content**: for `a₇ = 0`,
`cubePull (X₇ L) (0, β, γ, 0) = β² γ⁶ · antiLinAll a`. Project-local. -/
theorem cubePull_vertexLin_anti_all {a : Fin 8 → K} (h7 : a 7 = 0) (β γ : K) :
    cubePull (vertexLin a) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 2 * γ ^ 6) * antiLinAll a := by
  rw [cubePull_vertexLin_facePull h7, facePull_linPoly, antiLinAll]
  have e : ∀ s ∈ ({7}ᶜ : Finset (Fin 8)),
      ∏ t ∈ ({7}ᶜ : Finset (Fin 8)).erase s, (C γ * X t + C 0 : MvPolynomial (Fin 8) K) =
        C γ ^ 6 * ∏ t ∈ ({7}ᶜ : Finset (Fin 8)).erase s, X t := fun s hs ↦ by
    simp only [map_zero, add_zero]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hs, hrl_card_seven]
  rw [sum_congr rfl fun s hs ↦ by rw [e s hs]]
  simp only [mul_sum, map_zero, zero_mul, zero_add, map_mul, map_pow]
  exact sum_congr rfl fun s _ ↦ by ring

/-- Coefficients of a face pullback of a linear form, summand by summand. -/
private theorem hrl_coeff_facePull_raw {U W : Finset (Fin 8)} (hW : W ⊆ U) (a : Fin 8 → K)
    (α β γ δ : K) :
    (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent W) =
      ∑ s ∈ U, a s * ((if s ∈ W then α * γ ^ (W.card - 1) else γ ^ W.card) *
        (if s ∈ U \ W then β * δ ^ ((U \ W).card - 1) else δ ^ (U \ W).card)) := by
  rw [facePull_linPoly, coeff_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [mul_assoc (C (a s)), hrl_term U hs, coeff_C_mul, hrl_coeff_prod_affine,
    ite_eq_left_of_eq_true _ _ (eq_true hW), hrl_prod_one, hrl_prod_one]

/-- The singleton coefficient of the face factor when `γ = 0`. -/
private theorem hrl_coeff_c0 (a : Fin 8 → K) (α β δ : K) {s : Fin 8} (hs : s ≠ 7) :
    (facePull {7}ᶜ (fun _ ↦ (α, β, 0, δ)) (linPoly a)).coeff
        (Multiaffine.squarefreeExponent {s}) = a s * (α * δ ^ 6) := by
  have hsU : s ∈ ({7}ᶜ : Finset (Fin 8)) := by simpa using hs
  have hsub : ({s} : Finset (Fin 8)) ⊆ {7}ᶜ := singleton_subset_iff.mpr hsU
  rw [hrl_coeff_facePull_raw hsub, sum_eq_single s]
  · have h1 : s ∉ ({7}ᶜ : Finset (Fin 8)) \ {s} := by simp
    have hc : (({7}ᶜ : Finset (Fin 8)) \ {s}).card = 6 := by
      rw [card_sdiff_of_subset hsub, hrl_card_seven, card_singleton]
    simp [h1, hc]
  · intro b _ hb
    have : b ∉ ({s} : Finset (Fin 8)) := by simpa using hb
    simp [this]
  · intro h; exact absurd hsU h

/-- The co-singleton coefficient of the face factor when `δ = 0`. -/
private theorem hrl_coeff_d0 (a : Fin 8 → K) (α β γ : K) {s : Fin 8} (hs : s ≠ 7) :
    (facePull {7}ᶜ (fun _ ↦ (α, β, γ, 0)) (linPoly a)).coeff
        (Multiaffine.squarefreeExponent (({7}ᶜ : Finset (Fin 8)) \ {s})) = a s * (β * γ ^ 6) := by
  have hsU : s ∈ ({7}ᶜ : Finset (Fin 8)) := by simpa using hs
  have hsub : ({s} : Finset (Fin 8)) ⊆ {7}ᶜ := singleton_subset_iff.mpr hsU
  have hdd : ({7}ᶜ : Finset (Fin 8)) \ (({7}ᶜ : Finset (Fin 8)) \ {s}) = {s} := by
    ext k
    simp only [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨h1, h⟩
    · rintro rfl; exact ⟨hsU, fun h ↦ h.2 rfl⟩
  have hc : (({7}ᶜ : Finset (Fin 8)) \ {s}).card = 6 := by
    rw [card_sdiff_of_subset hsub, hrl_card_seven, card_singleton]
  rw [hrl_coeff_facePull_raw sdiff_subset, hdd, hc, sum_eq_single s]
  · have h1 : s ∉ ({7}ᶜ : Finset (Fin 8)) \ {s} := by simp
    simp [h1, mul_comm]
  · intro b hb hbs
    have h1 : b ∈ ({7}ᶜ : Finset (Fin 8)) \ {s} := mem_sdiff.mpr ⟨hb, by simpa using hbs⟩
    simp [hbs]
  · intro h; exact absurd hsU h

/-- Squarefree coefficients of `(α X₇ + β) · F` with `vars F ⊆ U₇`, at `T` and at `T ∪ {7}`. -/
private theorem hrl_coeff_seven_mul {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
    (hFv : F.vars ⊆ {7}ᶜ) (α β : K) {T : Finset (Fin 8)} (hT : T ⊆ {7}ᶜ) :
    ((C α * X 7 + C β) * F).coeff (Multiaffine.squarefreeExponent T) =
        β * F.coeff (Multiaffine.squarefreeExponent T) ∧
      ((C α * X 7 + C β) * F).coeff (Multiaffine.squarefreeExponent (insert 7 T)) =
        α * F.coeff (Multiaffine.squarefreeExponent T) := by
  have h7 : (7 : Fin 8) ∉ T := fun h ↦ by simpa using hT h
  have e1 : T ∩ {7} = ∅ := by
    ext k; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
    rintro hk rfl; exact h7 hk
  have e2 : T ∩ {7}ᶜ = T := inter_eq_left.mpr hT
  have e3 : insert 7 T ∩ {7} = {7} := by
    ext k; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
  have e4 : insert 7 T ∩ {7}ᶜ = T := by
    ext k; simp only [mem_inter, mem_insert, mem_compl, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h; exact ⟨Or.inr h, fun h' ↦ h7 (h' ▸ h)⟩
  have hc := coeff_mul_of_disjoint (hrl_polyMA_affine 7 α β) hF (hrl_vars_affine 7 α β) hFv
    disjoint_compl_right (K := K)
  rw [hc, hc, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)),
    ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1, e2, e3, e4,
    hrl_coeff_affine_zero, hrl_coeff_affine_one]
  exact ⟨rfl, rfl⟩

/-- Parity purity of `(α X₇ + β) · F` kills one of `β F_T`, `α F_T`. -/
private theorem hrl_parity_seven {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
    (hFv : F.vars ⊆ {7}ᶜ) {α β : K} (hP : ParityPure ((C α * X 7 + C β) * F))
    {T : Finset (Fin 8)} (hT : T ⊆ {7}ᶜ) :
    β * F.coeff (Multiaffine.squarefreeExponent T) = 0 ∨
      α * F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  obtain ⟨c1, c2⟩ := hrl_coeff_seven_mul hF hFv α β hT
  by_contra h
  push Not at h
  have h7 : (7 : Fin 8) ∉ T := fun h ↦ by simpa using hT h
  have := hP T (insert 7 T) (c1 ▸ h.1) (c2 ▸ h.2)
  rw [card_insert_of_notMem h7, Nat.even_add_one] at this
  tauto

/-- **Sign-homogeneous vertex pullbacks, any linear content** (characteristic zero): if `a₇ = 0`,
`a ≠ 0`, `gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (X₇ L) g` is sign-homogeneous, then either
`β = γ = 0` and the pullback is `α² δ⁶ · X₇ L`, or `α = δ = 0` and it is `β² γ⁶ · antiLinAll a`.
Project-local. -/
theorem signHom_pull_vertexLin_all [CharZero K] {a : Fin 8 → K} (h7 : a 7 = 0) (ha : a ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (vertexLin a) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0 ∧
        cubePull (vertexLin a) (fun _ ↦ g) = C (g.1 ^ 2 * g.2.2.2 ^ 6) * vertexLin a) ∨
      (g.1 = 0 ∧ g.2.2.2 = 0 ∧
        cubePull (vertexLin a) (fun _ ↦ g) = C (g.2.1 ^ 2 * g.2.2.1 ^ 6) * antiLinAll a) := by
  have hMA : PolyMA (C κ * cubePull (vertexLin a) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg ⊢
  rw [cubePull_vertexLin_facePull h7] at hPP
  set F := facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (linPoly a) with hFdef
  have hF : PolyMA F := polyMA_facePull _ _ _
  have hFv : F.vars ⊆ {7}ᶜ := vars_facePull_subset _ _ _
  have hA0 : (C α * X 7 + C β : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h
    have h1 : α = 0 := by simpa [h] using (hrl_coeff_affine_one 7 α β).symm
    have h0 : β = 0 := by simpa [h] using (hrl_coeff_affine_zero 7 α β).symm
    apply hg
    rw [h1, h0]; ring
  have hFP : ParityPure F := parityPure_right_of_mul (hrl_polyMA_affine 7 α β) hF
    (hrl_vars_affine 7 α β) hFv disjoint_compl_right hPP hA0
  have hcd := c_eq_zero_or_d_eq_zero_of_parityPure (by rw [hrl_card_seven]; omega)
    (hrl_off_seven h7) ha (α := α) (β := β) (γ := γ) (δ := δ) (by simpa [gdet] using hg) hFP
  obtain ⟨s, hs0⟩ := Function.ne_iff.mp ha
  have hs0 : a s ≠ 0 := hs0
  have hs7 : s ≠ 7 := fun h ↦ hs0 (h ▸ h7)
  rcases hcd with hc | hd
  · subst hc
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hsub : ({s} : Finset (Fin 8)) ⊆ {7}ᶜ := singleton_subset_iff.mpr (by simpa using hs7)
    rcases hrl_parity_seven hF hFv hPP hsub with h0 | h0 <;>
      rw [hFdef, hrl_coeff_c0 a α β δ hs7] at h0
    · have hβ : β = 0 := by simpa [hs0, hα, hδ] using h0
      subst hβ
      exact Or.inl ⟨rfl, rfl, cubePull_vertexLin_diag_all h7 α δ⟩
    · exact absurd h0 (by simp [hs0, hα, hδ])
  · subst hd
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    rcases hrl_parity_seven hF hFv hPP (sdiff_subset (t := {s})) with h0 | h0 <;>
      rw [hFdef, hrl_coeff_d0 a α β γ hs7] at h0
    · exact absurd h0 (by simp [hs0, hβ, hγ])
    · have hα : α = 0 := by simpa [hs0, hβ, hγ] using h0
      subst hα
      exact Or.inr ⟨rfl, rfl, cubePull_vertexLin_anti_all h7 β γ⟩

end VertexPull

/-! ## Project-local Mathlib supplement — the vertex family with any linear content -/

section VertexClosed

open IntegrableSystems.CubeType.HomRedVertex (vertexLin VLOrbit vlFamily polyMA_vertexLin
  rename_vertexLin signHom_vertexLin twist_vertexLin)

private theorem hrl_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hrl_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hrl_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hrl_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

/-- `∏_{t ∈ U₇ \ {s}} χ_t = -χ_s` for `s ≠ 7`. -/
private theorem hrl_prod_erase_chi {s : Fin 8} (hs : s ∈ ({7}ᶜ : Finset (Fin 8))) :
    ∏ t ∈ ({7}ᶜ : Finset (Fin 8)).erase s, (checkerboard t : K) = -checkerboard s := by
  have hU : ∏ t ∈ ({7}ᶜ : Finset (Fin 8)), (checkerboard t : K) = -1 := by
    have h := prod_compl_mul_prod ({7} : Finset (Fin 8)) (fun t ↦ (checkerboard t : K))
    rw [prod_singleton, Fin.prod_univ_eight] at h
    simp only [checkerboard] at h ⊢
    norm_num at h
    linear_combination -h
  have h2 := mul_prod_erase _ (fun t ↦ (checkerboard t : K)) hs
  rw [hU] at h2
  linear_combination (checkerboard s : K) * h2 -
    (∏ t ∈ ({7}ᶜ : Finset (Fin 8)).erase s, (checkerboard t : K)) * hrl_chi_sq (K := K) s

/-- **The checkerboard twist of the anti-diagonal shape**:
`twist χ (antiLinAll b) = antiLinAll (-χ b)`. Any field. Project-local. -/
theorem twist_antiLinAll (b : Fin 8 → K) :
    twist checkerboard (evalP (antiLinAll b)) =
      evalP (antiLinAll fun s ↦ -(checkerboard s * b s)) := by
  funext f
  simp only [twist, evalP, antiLinAll, map_sum, map_mul, eval_C, map_prod, eval_X]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [prod_mul_distrib, hrl_prod_erase_chi hs]
  ring

private theorem hrl_vl_seven {a b : Fin 8 → K} (h7 : a 7 = 0) (h : VLOrbit a b) : b 7 = 0 := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · simp [h7]
  · simp [h7]
  · show r * a (Symmetry.gen 2 7) = 0
    rw [show a (Symmetry.gen 2 7) = 0 from h7, mul_zero]
  · show r * (checkerboard 7 * a (Symmetry.gen 2 7)) = 0
    rw [show a (Symmetry.gen 2 7) = 0 from h7]; ring

private theorem hrl_vl_ne {a b : Fin 8 → K} (ha : a ≠ 0) (h : VLOrbit a b) : b ≠ 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp ha
  have hs : a s ≠ 0 := hs
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · intro h; exact mul_ne_zero hr hs (congrFun h s)
  · intro h; exact mul_ne_zero hr (mul_ne_zero (hrl_chi_ne_zero s) hs) (congrFun h s)
  · intro h
    have := congrFun h (Symmetry.gen 2 s)
    simp only [hrl_rho_rho, Pi.zero_apply] at this
    exact mul_ne_zero hr hs this
  · intro h
    have := congrFun h (Symmetry.gen 2 s)
    simp only [hrl_rho_rho, Pi.zero_apply] at this
    exact mul_ne_zero hr (mul_ne_zero (hrl_chi_ne_zero _) hs) this

private theorem hrl_vl_refl (a : Fin 8 → K) : VLOrbit a a :=
  ⟨1, one_ne_zero, Or.inl (by funext s; ring)⟩

private theorem hrl_vl_smul {a b : Fin 8 → K} (h : VLOrbit a b) {t : K} (ht : t ≠ 0) :
    VLOrbit a fun s ↦ t * b s := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inl (by funext s; ring)⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inl (by funext s; ring))⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inl (by funext s; ring)))⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inr (by funext s; ring)))⟩

private theorem hrl_vl_rho {a b : Fin 8 → K} (h : VLOrbit a b) :
    VLOrbit a fun s ↦ b (Symmetry.gen 2 s) := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨r, hr, Or.inr (Or.inr (Or.inl rfl))⟩
  · refine ⟨r, hr, Or.inr (Or.inr (Or.inr ?_))⟩
    funext s; simp only [hrl_chi_rho]
  · refine ⟨r, hr, Or.inl ?_⟩
    funext s; simp only [hrl_rho_rho]
  · refine ⟨r, hr, Or.inr (Or.inl ?_)⟩
    funext s; simp only [hrl_rho_rho, hrl_chi_rho]

private theorem hrl_vl_negchi {a b : Fin 8 → K} (h : VLOrbit a b) :
    VLOrbit a fun s ↦ -(checkerboard s * b s) := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inl (by funext s; ring))⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inl ?_⟩
    funext s
    linear_combination (-r * a s) * hrl_chi_sq (K := K) s
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inr (by funext s; ring)))⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inl ?_))⟩
    funext s
    linear_combination (-r * a (Symmetry.gen 2 s)) * hrl_chi_sq (K := K) s

/-- **Members of the vertex family are multi-affine** for any `a` with `a₇ = 0`. Project-local. -/
theorem polyMA_of_vlFamily_all {a : Fin 8 → K} (h7 : a 7 = 0) (R : MvPolynomial (Fin 8) K)
    (hR : vlFamily a R) : PolyMA R := by
  obtain ⟨b, hb, rfl⟩ := hR
  exact polyMA_vertexLin (hrl_vl_seven h7 hb)

private theorem hrl_twist_C_vertexLin (c : K) (b : Fin 8 → K) :
    twist checkerboard (evalP (C c * vertexLin b)) =
      evalP (C c * vertexLin fun s ↦ -(checkerboard s * b s)) := by
  funext f
  simp [twist, evalP, vertexLin, linPoly, Fin.sum_univ_eight, checkerboard]
  ring

private theorem hrl_twist_C_antiLinAll (c : K) (b : Fin 8 → K) :
    twist checkerboard (evalP (C c * antiLinAll b)) =
      evalP (C c * antiLinAll fun s ↦ -(checkerboard s * b s)) := by
  funext f
  have h := congrFun (twist_antiLinAll b) f
  simp only [twist, evalP, eval_mul, eval_C] at h ⊢
  rw [h]

private theorem hrl_cond {a b : Fin 8 → K} (hb : VLOrbit a b) (e : Bool) :
    ∃ b', VLOrbit a b' ∧ cond e (rename (Symmetry.gen 2) (vertexLin b)) (vertexLin b) =
      vertexLin b' := by
  cases e
  · exact ⟨b, hb, rfl⟩
  · exact ⟨_, hrl_vl_rho hb, rename_vertexLin b⟩

/-- **The vertex family is twist-closed, any linear content** (characteristic zero, `a₇ = 0`,
`a ≠ 0`). Project-local. -/
theorem twistClosed_vlFamily_all [CharZero K] {a : Fin 8 → K} (h7 : a 7 = 0) (ha : a ≠ 0) :
    TwistClosed (vlFamily a) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hRP
  obtain ⟨b', hb', hsrc⟩ := hrl_cond hb e
  rw [hsrc] at hsign ht
  have n7 := hrl_vl_seven h7 (hrl_vl_negchi hb')
  refine ⟨_, ⟨_, hrl_vl_negchi hb', rfl⟩, ?_⟩
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexLin_all (hrl_vl_seven h7 hb') (hrl_vl_ne ha hb') hg hκ hsign with
    ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 2 * δ ^ 6 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hrl_twist_C_vertexLin] at ht
    refine ⟨κ * (α ^ 2 * δ ^ 6), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_vertexLin n7)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · simp only at h1 h2 heq
    subst h1 h2
    rw [heq, ← mul_assoc, ← C_mul, hrl_twist_C_antiLinAll, C_mul, mul_assoc,
      ← cubePull_vertexLin_anti_all n7] at ht
    refine ⟨κ, hκ, false, (0, β, γ, 0), hg, ?_⟩
    rw [Bool.cond_false]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end VertexClosed

/-! ## Vertex quadrics with any linear content modulo the declared relation -/

section VertexIff

open IntegrableSystems.CubeType.HomRedVertex (vertexLin VLOrbit vlFamily polyMA_vertexLin
  rename_vertexLin signHom_vertexLin twist_vertexLin)

private theorem hrl_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hrl_vertexLin_smul (t : K) (b : Fin 8 → K) :
    vertexLin (fun s ↦ t * b s) = C t * vertexLin b := by
  simp only [vertexLin, linPoly, C_mul, mul_sum]
  exact sum_congr rfl fun s _ ↦ by ring

private theorem hrl_step_smul {b : Fin 8 → K} (h7 : b 7 = 0) {t : K} (ht : t ≠ 0) :
    U0DeclEquiv (evalP (vertexLin b)) (evalP (vertexLin fun s ↦ t * b s)) := by
  rw [hrl_vertexLin_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexLin h7),
    multiAffine_evalP (hrl_polyMA_C_mul (polyMA_vertexLin h7) t), Or.inl ⟨t, ht, ?_⟩⟩
  funext f
  simp [evalP]

private theorem hrl_step_rho {b : Fin 8 → K} (h7 : b 7 = 0) :
    U0DeclEquiv (evalP (vertexLin b)) (evalP (vertexLin fun s ↦ b (Symmetry.gen 2 s))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexLin h7),
    multiAffine_evalP (polyMA_vertexLin (by exact h7 : b (Symmetry.gen 2 7) = 0)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_vertexLin])))⟩

private theorem hrl_step_twist {b : Fin 8 → K} (h7 : b 7 = 0) :
    U0DeclEquiv (evalP (vertexLin b))
      (evalP (vertexLin fun s ↦ -(checkerboard s * b s))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexLin h7),
    multiAffine_evalP (polyMA_vertexLin (by simp [h7])),
    Or.inr (Or.inr (Or.inr ⟨(twist_vertexLin b).symm, 1, one_ne_zero, fun f ↦ by
      simp [evalP, vertexLin, linPoly, Fin.sum_univ_eight]; ring⟩))⟩

/-- The coefficient of `X_s X₇` in a vertex quadric. -/
private theorem hrl_coeff_vertexLin_pair {b : Fin 8 → K} (h7 : b 7 = 0) {s : Fin 8}
    (hs : s ≠ 7) :
    (vertexLin b).coeff (Multiaffine.squarefreeExponent (insert 7 {s})) = b s := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 + C 0 := by simp
  have hsub : ({s} : Finset (Fin 8)) ⊆ {7}ᶜ := singleton_subset_iff.mpr (by simpa using hs)
  rw [vertexLin, hX, (hrl_coeff_seven_mul (hrl_polyMA_linPoly b)
    (hrl_vars_linPoly (hrl_off_seven h7)) 1 0 hsub).2, one_mul, hrl_coeff_linPoly,
    sum_eq_single s]
  · simp
  · intro t _ ht
    have : ({t} : Finset (Fin 8)) ≠ {s} := fun h ↦ ht (singleton_injective h)
    simp [this]
  · simp

/-- `antiLinAll` vanishes at the indicator of `{u, 7}`. -/
private theorem hrl_eval_antiLinAll_pair (b : Fin 8 → K) (u : Fin 8) :
    eval (fun k : Fin 8 ↦ if k = u ∨ k = 7 then (1 : K) else 0) (antiLinAll b) = 0 := by
  rw [antiLinAll, map_sum]
  refine sum_eq_zero fun s hs ↦ ?_
  rw [map_mul, map_prod]
  have hc : 1 < ((({7}ᶜ : Finset (Fin 8)).erase s).erase u).card := by
    have h1 := card_erase_of_mem hs
    rw [hrl_card_seven] at h1
    have h2 := pred_card_le_card_erase (s := ({7}ᶜ : Finset (Fin 8)).erase s) (a := u)
    omega
  obtain ⟨t, ht, -⟩ := (one_lt_card.mp hc)
  have htu : t ≠ u := ne_of_mem_erase ht
  have ht7 : t ≠ 7 := by
    have := mem_of_mem_erase (mem_of_mem_erase ht)
    simpa using this
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_of_mem_erase ht) ?_)
  simp [htu, ht7]

/-- **Vertex quadrics with any linear content modulo the declared relation** (characteristic
zero): for `a₇ = a'₇ = 0`, `a ≠ 0`, `a' ≠ 0`, `X₇ · L_a` and `X₇ · L_{a'}` are declared-equivalent
iff `a'` is a nonzero multiple of `a`, `χ a`, `a ∘ ρ` or `χ (a ∘ ρ)`. Project-local; one kind of
the reducible list, not a classification of reducible forms, not a BHCC statement. -/
theorem u0DeclEquiv_vertexLin_iff_all [CharZero K] {a a' : Fin 8 → K} (h7 : a 7 = 0)
    (h7' : a' 7 = 0) (ha : a ≠ 0) (ha' : a' ≠ 0) :
    U0DeclEquiv (evalP (vertexLin a)) (evalP (vertexLin a')) ↔ VLOrbit a a' := by
  constructor
  · intro h
    obtain ⟨R, ⟨b, hb, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_vlFamily_all h7)
      (twistClosed_vlFamily_all h7 ha) ⟨a, hrl_vl_refl a, rfl⟩ h
    obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
    obtain ⟨b', hb', hsrc⟩ := hrl_cond hb e
    rw [hsrc] at hE
    have b7 := hrl_vl_seven h7 hb'
    have hsign : SignHom (evalP (C κ * cubePull (vertexLin b') (fun _ ↦ g))) :=
      hE ▸ signHom_vertexLin a'
    obtain ⟨α, β, γ, δ⟩ := g
    rcases signHom_pull_vertexLin_all b7 (hrl_vl_ne ha hb') hg hκ hsign with
      ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
    · simp only at h1 h2 heq
      subst h1 h2
      simp only [gdet, mul_zero, sub_zero] at hg
      have hc : κ * (α ^ 2 * δ ^ 6) ≠ 0 := by
        simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
      rw [heq, ← mul_assoc, ← C_mul] at hE
      have hab : a' = fun s ↦ κ * (α ^ 2 * δ ^ 6) * b' s := by
        funext s
        by_cases hs : s = 7
        · subst hs; simp [h7', b7]
        · have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (insert 7 {s}))) hE
          simp only [coeff_C_mul] at e1
          rwa [hrl_coeff_vertexLin_pair h7' hs, hrl_coeff_vertexLin_pair b7 hs] at e1
      rw [hab]
      exact hrl_vl_smul hb' hc
    · simp only at h1 h2 heq
      subst h1 h2
      rw [heq] at hE
      exfalso
      obtain ⟨u, hu⟩ := Function.ne_iff.mp ha'
      have hu : a' u ≠ 0 := hu
      have hu7 : u ≠ 7 := fun h ↦ hu (h ▸ h7')
      have e1 := congrArg
        (MvPolynomial.eval (fun k : Fin 8 ↦ if k = u ∨ k = 7 then (1 : K) else 0)) hE
      rw [map_mul, map_mul, hrl_eval_antiLinAll_pair, mul_zero, mul_zero, vertexLin, map_mul,
        hrl_linPoly_compl h7', map_sum, sum_eq_single u] at e1
      · simp [hu7] at e1
        exact hu e1
      · intro t _ ht
        simp only [ht, false_or, map_mul, eval_C, eval_X]
        split_ifs with h
        · rw [h, h7', zero_mul]
        · rw [mul_zero]
      · intro h; exact absurd (by simpa using hu7) h
  · have h7c : (fun s ↦ -(checkerboard s * a s)) 7 = 0 := by simp [h7]
    have h7r : (fun s ↦ a (Symmetry.gen 2 s)) 7 = 0 := h7
    have h7rc : (fun s ↦ -(checkerboard s * a (Symmetry.gen 2 s))) 7 = 0 := by
      show -(checkerboard 7 * a (Symmetry.gen 2 7)) = 0
      rw [show a (Symmetry.gen 2 7) = 0 from h7, mul_zero, neg_zero]
    rintro ⟨t, ht, rfl | rfl | rfl | rfl⟩
    · exact hrl_step_smul h7 ht
    · have e : (fun s ↦ t * (checkerboard s * a s)) =
          fun s ↦ -t * (fun s ↦ -(checkerboard s * a s)) s := by funext s; ring
      rw [e]
      exact Relation.EqvGen.trans _ _ _ (hrl_step_twist h7)
        (hrl_step_smul (b := fun s ↦ -(checkerboard s * a s)) h7c (neg_ne_zero.mpr ht))
    · exact Relation.EqvGen.trans _ _ _ (hrl_step_rho h7)
        (hrl_step_smul (b := fun s ↦ a (Symmetry.gen 2 s)) h7r ht)
    · have e : (fun s ↦ t * (checkerboard s * a (Symmetry.gen 2 s))) =
          fun s ↦ -t * (fun s ↦ -(checkerboard s * (fun s ↦ a (Symmetry.gen 2 s)) s)) s := by
        funext s; ring
      rw [e]
      exact Relation.EqvGen.trans _ _ _ (hrl_step_rho h7)
        (Relation.EqvGen.trans _ _ _ (hrl_step_twist (b := fun s ↦ a (Symmetry.gen 2 s)) h7r)
          (hrl_step_smul (b := fun s ↦ -(checkerboard s * a (Symmetry.gen 2 s))) h7rc
            (neg_ne_zero.mpr ht)))

end VertexIff

/-! ## Project-local Mathlib supplement — edge quadrics with linear content -/

section Edge

open IntegrableSystems.CubeType.HomRedVertex (VLOrbit)

/-- **Edge quadrics with linear content** `(p X_e + X₇) · ∑_s a_s X_s`. Project-local (Q18). -/
def edgeLin (e : Fin 8) (p : K) (a : Fin 8 → K) : MvPolynomial (Fin 8) K :=
  (C p * X e + X 7) * linPoly a

/-- **The anti-diagonal edge shape** `(X_e + p X₇) · ∑_{s ∉ {e,7}} a_s ∏_{t ∉ {s,e,7}} X_t`.
Project-local. -/
def antiEdge (e : Fin 8) (p : K) (a : Fin 8 → K) : MvPolynomial (Fin 8) K :=
  (X e + C p * X 7) *
    ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), C (a s) * ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, X t

/-- **Edge data**: `e ∈ {4,5,6}`, `p ≠ 0`, `a_e = a₇ = 0`, `a ≠ 0`. Project-local. -/
def LinEData (e : Fin 8) (p : K) (a : Fin 8 → K) : Prop :=
  (e = 4 ∨ e = 5 ∨ e = 6) ∧ p ≠ 0 ∧ a e = 0 ∧ a 7 = 0 ∧ a ≠ 0

/-- **The edge orbit**: `(e', q, b)` is `(e, p, t a)`, `(e, -p, t χ a)`, `(ρ e, p, t (a ∘ ρ))` or
`(ρ e, -p, t χ (a ∘ ρ))` for some `t ≠ 0`. Project-local. -/
def ELOrbit (e : Fin 8) (p : K) (a : Fin 8 → K) (e' : Fin 8) (q : K) (b : Fin 8 → K) : Prop :=
  ∃ t : K, t ≠ 0 ∧
    ((e' = e ∧ q = p ∧ b = fun s ↦ t * a s) ∨
      (e' = e ∧ q = -p ∧ b = fun s ↦ t * (checkerboard s * a s)) ∨
      (e' = Symmetry.gen 2 e ∧ q = p ∧ b = fun s ↦ t * a (Symmetry.gen 2 s)) ∨
      (e' = Symmetry.gen 2 e ∧ q = -p ∧ b = fun s ↦ t * (checkerboard s * a (Symmetry.gen 2 s))))

/-- The edge kernel `C k11 X_e X₇ + C ke X_e + C k7 X₇ + C k0`, written to expose its degrees. -/
private theorem hrl_kernel_eq (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) =
      (C k11 * X e + C k7) * (C 1 * X 7 + C 0) + (C ke * X e + C k0) := by
  simp only [map_one, map_zero, one_mul, add_zero]; ring

private theorem hrl_polyMA_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    PolyMA (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) := by
  rw [hrl_kernel_eq]
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_mul_le v _ _).trans ?_)
    ((hrl_degreeOf_affine v e ke k0).trans (by split_ifs <;> omega)))
  have h1 := hrl_degreeOf_affine v e k11 k7
  have h2 := hrl_degreeOf_affine v 7 (1 : K) 0
  by_cases hv : e = v
  · have : ¬ (7 : Fin 8) = v := fun h ↦ he (hv.trans h.symm)
    simp only [hv, this, ↓reduceIte] at h1 h2 ⊢
    omega
  · simp only [hv, ↓reduceIte] at h1
    split_ifs at h2 <;> omega

private theorem hrl_vars_kernel (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).vars ⊆
      {e, 7} := by
  rw [hrl_kernel_eq]
  refine (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset ?_ ?_))
    ((hrl_vars_affine e ke k0).trans ?_))
  · exact (hrl_vars_affine e k11 k7).trans (by simp)
  · exact (hrl_vars_affine 7 1 0).trans (by simp)
  · simp

private theorem hrl_edge_kernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K) = C 0 * X e * X 7 + C p * X e + C 1 * X 7 + C 0 := by
  simp

private theorem hrl_linPoly_sub {U : Finset (Fin 8)} {a : Fin 8 → K}
    (ha : ∀ s, s ∉ U → a s = 0) : linPoly a = ∑ s ∈ U, C (a s) * X s := by
  rw [linPoly]
  refine (sum_subset (subset_univ _) fun s _ hs ↦ ?_).symm
  rw [ha s hs, map_zero, zero_mul]

private theorem hrl_off_edge {e : Fin 8} {a : Fin 8 → K} (hae : a e = 0) (h7 : a 7 = 0) :
    ∀ s, s ∉ ({e, 7}ᶜ : Finset (Fin 8)) → a s = 0 := fun s hs ↦ by
  rw [mem_compl, not_not, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact hae
  · exact h7

private theorem hrl_card_edge {e : Fin 8} (he : e ≠ 7) : ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by
  rw [card_compl, card_pair he]; rfl

/-- **Edge quadrics are multi-affine** (`e ≠ 7`, `a_e = a₇ = 0`). Project-local. -/
theorem polyMA_edgeLin {e : Fin 8} (he : e ≠ 7) (p : K) {a : Fin 8 → K} (hae : a e = 0)
    (h7 : a 7 = 0) : PolyMA (edgeLin e p a) := by
  rw [edgeLin, hrl_edge_kernel]
  exact polyMA_mul_of_disjoint (hrl_polyMA_kernel he _ _ _ _) (hrl_polyMA_linPoly a)
    (hrl_vars_kernel e _ _ _ _) (hrl_vars_linPoly (hrl_off_edge hae h7)) disjoint_compl_right

/-- **Renaming an edge quadric by the reversal**: `rename ρ (edgeLin e p a) =
edgeLin (ρ e) p (a ∘ ρ)`. Project-local. -/
theorem rename_edgeLin (e : Fin 8) (p : K) (a : Fin 8 → K) :
    rename (Symmetry.gen 2) (edgeLin e p a) =
      edgeLin (Symmetry.gen 2 e) p fun s ↦ a (Symmetry.gen 2 s) := by
  have h7 : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  simp only [edgeLin, linPoly, map_mul, map_add, map_sum, rename_C, rename_X, h7]
  congr 1
  exact Fintype.sum_equiv (Symmetry.gen 2) _ _ fun s ↦ by rw [hrl_rho_rho]

/-- **Edge quadrics are sign-homogeneous** (`ε = 1`). Project-local. -/
theorem signHom_edgeLin (e : Fin 8) (p : K) (a : Fin 8 → K) : SignHom (evalP (edgeLin e p a)) := by
  refine ⟨1, fun f ↦ ?_⟩
  simp [evalP, edgeLin, linPoly, Fin.sum_univ_eight]
  ring

/-- **The checkerboard twist of an edge quadric** (`e ∈ {4,5,6}`):
`twist χ (edgeLin e p a) = edgeLin e (-p) (-χ a)`. Project-local. -/
theorem twist_edgeLin {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K) (a : Fin 8 → K) :
    twist checkerboard (evalP (edgeLin e p a)) =
      evalP (edgeLin e (-p) fun s ↦ -(checkerboard s * a s)) := by
  funext f
  rcases he with rfl | rfl | rfl <;>
    · simp [twist, evalP, edgeLin, linPoly, Fin.sum_univ_eight, checkerboard]
      ring

/-- `∏_{t ∈ U_e \ {s}} χ_t = -χ_s` for `e ∈ {4,5,6}`, `s ∉ {e, 7}`. -/
private theorem hrl_prod_erase_chi_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {s : Fin 8}
    (hs : s ∈ ({e, 7}ᶜ : Finset (Fin 8))) :
    ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, (checkerboard t : K) = -checkerboard s := by
  have he7 : e ≠ 7 := by rcases he with rfl | rfl | rfl <;> decide
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have hU : ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)), (checkerboard t : K) = -1 := by
    have huniv : ∏ t, (checkerboard t : K) = 1 := by
      simp [Fin.prod_univ_eight, checkerboard]
    have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
    have h := prod_compl_mul_prod ({e, 7} : Finset (Fin 8)) (fun t ↦ (checkerboard t : K))
    rw [prod_pair he7, hce, hc7, huniv] at h
    linear_combination -h
  have h2 := mul_prod_erase _ (fun t ↦ (checkerboard t : K)) hs
  rw [hU] at h2
  linear_combination (checkerboard s : K) * h2 -
    (∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, (checkerboard t : K)) * hrl_chi_sq (K := K) s

/-- **The checkerboard twist of the anti-diagonal edge shape** (`e ∈ {4,5,6}`):
`twist χ (antiEdge e p a) = antiEdge e (-p) (-χ a)`. Project-local. -/
theorem twist_antiEdge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K) (a : Fin 8 → K) :
    twist checkerboard (evalP (antiEdge e p a)) =
      evalP (antiEdge e (-p) fun s ↦ -(checkerboard s * a s)) := by
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
  funext f
  simp only [twist, evalP, antiEdge, map_sum, map_mul, map_add, eval_C, map_prod, eval_X, hce,
    hc7]
  have hsum : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s * ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s,
      (checkerboard t * f t) =
        ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), -(checkerboard s * a s) *
          ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, f t := by
    refine sum_congr rfl fun s hs ↦ ?_
    rw [prod_mul_distrib, hrl_prod_erase_chi_edge he hs]
    ring
  rw [hsum]
  ring

private theorem hrl_el_vl {e e' : Fin 8} {p q : K} {a b : Fin 8 → K} (h : ELOrbit e p a e' q b) :
    VLOrbit a b := by
  obtain ⟨t, ht, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := h
  · exact ⟨t, ht, Or.inl rfl⟩
  · exact ⟨t, ht, Or.inr (Or.inl rfl)⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr rfl))⟩

private theorem hrl_rho_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Symmetry.gen 2 e = 4 ∨ Symmetry.gen 2 e = 5 ∨ Symmetry.gen 2 e = 6 := by
  rcases he with rfl | rfl | rfl <;> decide

/-- **`ELOrbit` preserves `LinEData`**. Project-local. -/
theorem linEData_of_elOrbit {e e' : Fin 8} {p q : K} {a b : Fin 8 → K} (ha : LinEData e p a)
    (h : ELOrbit e p a e' q b) : LinEData e' q b := by
  obtain ⟨he, hp, hae, h7, ha0⟩ := ha
  have hvl := hrl_el_vl h
  refine ⟨?_, ?_, ?_, hrl_vl_seven h7 hvl, hrl_vl_ne ha0 hvl⟩ <;>
    obtain ⟨t, ht, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact he
  · exact he
  · exact hrl_rho_edge he
  · exact hrl_rho_edge he
  · exact hp
  · exact neg_ne_zero.mpr hp
  · exact hp
  · exact neg_ne_zero.mpr hp
  · simp [hae]
  · simp [hae]
  · simp [hrl_rho_rho, hae]
  · simp [hrl_rho_rho, hae]

/-- **`ELOrbit` is closed under nonzero scalars** on the coefficient vector. Project-local. -/
theorem elOrbit_smul {e e' : Fin 8} {p q : K} {a b : Fin 8 → K} (h : ELOrbit e p a e' q b) {t : K}
    (ht : t ≠ 0) : ELOrbit e p a e' q fun s ↦ t * b s := by
  obtain ⟨r, hr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inl ⟨rfl, rfl, by funext s; ring⟩⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inl ⟨rfl, rfl, by funext s; ring⟩)⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by funext s; ring⟩))⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by funext s; ring⟩))⟩

/-- **`ELOrbit` is closed under the twist** `(e', q, b) ↦ (e', -q, -χ b)`. Project-local. -/
theorem elOrbit_negchi {e e' : Fin 8} {p q : K} {a b : Fin 8 → K} (h : ELOrbit e p a e' q b) :
    ELOrbit e p a e' (-q) fun s ↦ -(checkerboard s * b s) := by
  obtain ⟨r, hr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inl ⟨rfl, rfl, by funext s; ring⟩)⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inl ⟨rfl, neg_neg _, ?_⟩⟩
    funext s
    linear_combination (-r * a s) * hrl_chi_sq (K := K) s
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by funext s; ring⟩))⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inl ⟨rfl, neg_neg _, ?_⟩))⟩
    funext s
    linear_combination (-r * a (Symmetry.gen 2 s)) * hrl_chi_sq (K := K) s

/-- **`ELOrbit` is closed under the reversal** `(e', q, b) ↦ (ρ e', q, b ∘ ρ)`. Project-local. -/
theorem elOrbit_rho {e e' : Fin 8} {p q : K} {a b : Fin 8 → K} (h : ELOrbit e p a e' q b) :
    ELOrbit e p a (Symmetry.gen 2 e') q fun s ↦ b (Symmetry.gen 2 s) := by
  obtain ⟨r, hr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  · refine ⟨r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))⟩
    funext s; simp only [hrl_chi_rho]
  · refine ⟨r, hr, Or.inl ⟨hrl_rho_rho e, rfl, ?_⟩⟩
    funext s; simp only [hrl_rho_rho]
  · refine ⟨r, hr, Or.inr (Or.inl ⟨hrl_rho_rho e, rfl, ?_⟩)⟩
    funext s; simp only [hrl_rho_rho, hrl_chi_rho]

private theorem hrl_el_refl (e : Fin 8) (p : K) (a : Fin 8 → K) : ELOrbit e p a e p a :=
  ⟨1, one_ne_zero, Or.inl ⟨rfl, rfl, by funext s; ring⟩⟩

/-- **The face pullback of the edge kernel** `p X_e + X₇` on `{e, 7}` (`e ≠ 7`). Any field.
Project-local. -/
theorem facePull_edgeKernel {e : Fin 8} (he : e ≠ 7) (p α β γ δ : K) :
    facePull {e, 7} (fun _ ↦ (α, β, γ, δ)) (C p * X e + X 7) =
      C ((p + 1) * α * γ) * X e * X 7 + C (p * α * δ + β * γ) * X e +
        C (p * β * γ + α * δ) * X 7 + C ((p + 1) * β * δ) := by
  have hA : (C p * X e + X 7 : MvPolynomial (Fin 8) K) =
      linPoly (fun s ↦ if s = e then p else if s = 7 then 1 else 0) := by
    fin_cases e <;> first | exact absurd rfl he | simp [linPoly, Fin.sum_univ_eight]
  have e1 : ({e, 7} : Finset (Fin 8)).erase e = {7} := erase_insert (by simp [he])
  have e2 : ({e, 7} : Finset (Fin 8)).erase 7 = {e} := by
    rw [erase_insert_of_ne he, erase_singleton]; rfl
  have h7e : ¬ (7 : Fin 8) = e := fun h ↦ he h.symm
  rw [hA, facePull_linPoly, sum_pair he, e1, e2, prod_singleton, prod_singleton]
  simp only [h7e, ↓reduceIte, map_add, map_mul, map_one]
  ring

private theorem hrl_polyMA_edgeKernel {e : Fin 8} (he : e ≠ 7) (p : K) :
    PolyMA (C p * X e + X 7 : MvPolynomial (Fin 8) K) := by
  rw [hrl_edge_kernel]; exact hrl_polyMA_kernel he _ _ _ _

private theorem hrl_vars_edgeKernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K).vars ⊆ {e, 7} := by
  rw [hrl_edge_kernel]; exact hrl_vars_kernel e _ _ _ _

/-- **Edge pullbacks via the face pullback**: for `e ≠ 7`, `a_e = a₇ = 0`,
`cubePull (edgeLin e p a) g = K_g · facePull U_e g L`. Any field. Project-local. -/
theorem cubePull_edgeLin_facePull {e : Fin 8} (he : e ≠ 7) (p : K) {a : Fin 8 → K}
    (hae : a e = 0) (h7 : a 7 = 0) (α β γ δ : K) :
    cubePull (edgeLin e p a) (fun _ ↦ (α, β, γ, δ)) =
      (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * δ + β * γ) * X e +
        C (p * β * γ + α * δ) * X 7 + C ((p + 1) * β * δ)) *
        facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (linPoly a) := by
  rw [edgeLin, cubePull_mul_of_disjoint (hrl_polyMA_edgeKernel he p) (hrl_polyMA_linPoly a)
    (hrl_vars_edgeKernel e p) (hrl_vars_linPoly (hrl_off_edge hae h7)) disjoint_compl_right,
    union_compl, compl_univ, prod_empty, mul_one, facePull_edgeKernel he]

/-- **Diagonal edge pullback**: `cubePull (edgeLin e p a) (α, 0, 0, δ) = α² δ⁶ · edgeLin e p a`.
Project-local. -/
theorem cubePull_edgeLin_diag {e : Fin 8} (he : e ≠ 7) (p : K) {a : Fin 8 → K} (hae : a e = 0)
    (h7 : a 7 = 0) (α δ : K) :
    cubePull (edgeLin e p a) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 2 * δ ^ 6) * edgeLin e p a := by
  rw [cubePull_edgeLin_facePull he p hae h7, facePull_linPoly, edgeLin,
    hrl_linPoly_sub (hrl_off_edge hae h7)]
  have hpr : ∀ s ∈ ({e, 7}ᶜ : Finset (Fin 8)),
      ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, (C 0 * X t + C δ : MvPolynomial (Fin 8) K) =
        C δ ^ 5 := fun s hs ↦ by
    simp only [map_zero, zero_mul, zero_add]
    rw [prod_const, card_erase_of_mem hs, hrl_card_edge he]
  rw [sum_congr rfl fun s hs ↦ by rw [hpr s hs]]
  simp only [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_add, map_zero, map_pow, mul_zero, zero_mul, add_zero]
  ring

/-- **Anti-diagonal edge pullback**: `cubePull (edgeLin e p a) (0, β, γ, 0) =
β² γ⁶ · antiEdge e p a`. Project-local. -/
theorem cubePull_edgeLin_anti {e : Fin 8} (he : e ≠ 7) (p : K) {a : Fin 8 → K} (hae : a e = 0)
    (h7 : a 7 = 0) (β γ : K) :
    cubePull (edgeLin e p a) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 2 * γ ^ 6) * antiEdge e p a := by
  rw [cubePull_edgeLin_facePull he p hae h7, facePull_linPoly, antiEdge]
  have hpr : ∀ s ∈ ({e, 7}ᶜ : Finset (Fin 8)),
      ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, (C γ * X t + C 0 : MvPolynomial (Fin 8) K) =
        C γ ^ 5 * ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, X t := fun s hs ↦ by
    simp only [map_zero, add_zero]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hs, hrl_card_edge he]
  rw [sum_congr rfl fun s hs ↦ by rw [hpr s hs]]
  simp only [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_zero, map_pow, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- **Non-diagonal data with sign-homogeneous pullbacks**: for `e ≠ 7`, `a_e = a₇ = 0`,
`∑ a_s = 0`, `cubePull (edgeLin e (-1) a) (α, β, 0, δ) = α² δ⁶ · edgeLin e (-1) a`. Project-local. -/
theorem cubePull_edgeLin_exceptional {e : Fin 8} (he : e ≠ 7) {a : Fin 8 → K} (hae : a e = 0)
    (h7 : a 7 = 0) (hσ : ∑ s, a s = 0) (α β δ : K) :
    cubePull (edgeLin e (-1) a) (fun _ ↦ (α, β, 0, δ)) = C (α ^ 2 * δ ^ 6) * edgeLin e (-1) a := by
  rw [cubePull_edgeLin_facePull he (-1) hae h7, facePull_linPoly, edgeLin,
    hrl_linPoly_sub (hrl_off_edge hae h7)]
  have hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0 := by
    rw [sum_subset (subset_univ _) fun s _ hs ↦ hrl_off_edge hae h7 s hs]; exact hσ
  have hpr : ∀ s ∈ ({e, 7}ᶜ : Finset (Fin 8)),
      ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, (C 0 * X t + C δ : MvPolynomial (Fin 8) K) =
        C δ ^ 5 := fun s hs ↦ by
    simp only [map_zero, zero_mul, zero_add]
    rw [prod_const, card_erase_of_mem hs, hrl_card_edge he]
  rw [sum_congr rfl fun s hs ↦ by rw [hpr s hs]]
  have hsplit : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), C (a s) * (C α * X s + C β) * C δ ^ 5 =
      ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), C (α * δ ^ 5) * (C (a s) * X s) +
        C (β * δ ^ 5) * C (∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) := by
    rw [map_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [map_mul, map_pow]
    ring
  rw [hsplit, hU]
  simp only [map_zero, mul_zero, add_zero, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_zero, map_pow, map_one, map_neg, neg_add_cancel, zero_mul, add_zero,
    zero_add]
  ring

end Edge

/-! ## Project-local Mathlib supplement — sign-homogeneous edge pullbacks -/

section EdgeShapes

/-- The anti-diagonal analogue of `cubePull_edgeLin_exceptional` (`δ = 0`, `p = -1`, `σ = 0`). -/
private theorem hrl_cubePull_edgeLin_exceptional_anti {e : Fin 8} (he : e ≠ 7) {a : Fin 8 → K}
    (hae : a e = 0) (h7 : a 7 = 0) (hσ : ∑ s, a s = 0) (α β γ : K) :
    cubePull (edgeLin e (-1) a) (fun _ ↦ (α, β, γ, 0)) =
      C (β ^ 2 * γ ^ 6) * antiEdge e (-1) a := by
  rw [cubePull_edgeLin_facePull he (-1) hae h7, facePull_linPoly, antiEdge]
  have hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0 := by
    rw [sum_subset (subset_univ _) fun s _ hs ↦ hrl_off_edge hae h7 s hs]; exact hσ
  have hpr : ∀ s ∈ ({e, 7}ᶜ : Finset (Fin 8)),
      C (a s) * (C α * X s + C β) *
        ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, (C γ * X t + C 0 : MvPolynomial (Fin 8) K) =
        C (α * γ ^ 5) * (C (a s) * ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)), X t) +
          C (β * γ ^ 5) * (C (a s) * ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, X t) :=
    fun s hs ↦ by
      simp only [map_zero, add_zero]
      rw [prod_mul_distrib, prod_const, card_erase_of_mem hs, hrl_card_edge he,
        ← mul_prod_erase _ (fun t ↦ (X t : MvPolynomial (Fin 8) K)) hs]
      simp only [map_mul, map_pow]
      ring
  rw [sum_congr rfl hpr, sum_add_distrib, ← mul_sum, ← sum_mul, ← map_sum, hU]
  simp only [map_zero, zero_mul, mul_zero, zero_add, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_zero, map_pow, map_one, map_neg, neg_add_cancel, zero_mul,
    add_zero, zero_add]
  ring

private theorem hrl_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

/-- Squarefree coefficients of the edge kernel. -/
private theorem hrl_coeff_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K)
    (S : Finset (Fin 8)) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent S) =
      (if ({e, 7} : Finset (Fin 8)) = S then k11 else 0) +
        (if ({e} : Finset (Fin 8)) = S then ke else 0) +
        (if ({7} : Finset (Fin 8)) = S then k7 else 0) + (if ∅ = S then k0 else 0) := by
  have hX : ∀ k : Fin 8, (X k : MvPolynomial (Fin 8) K) =
      monomial (Multiaffine.squarefreeExponent {k}) 1 := fun k ↦ by
    rw [← Multiaffine.prod_X_eq_monomial, prod_singleton]
  have hXX : (X e * X 7 : MvPolynomial (Fin 8) K) =
      monomial (Multiaffine.squarefreeExponent {e, 7}) 1 := by
    rw [← Multiaffine.prod_X_eq_monomial, prod_pair he]
  have hC : ∀ c : K, (C c : MvPolynomial (Fin 8) K) =
      monomial (Multiaffine.squarefreeExponent ∅) c := fun c ↦ by
    rw [hrl_sqExp_empty]; rfl
  rw [mul_assoc, hXX, hX e, hX 7, hC k0, C_mul_monomial, C_mul_monomial, C_mul_monomial,
    mul_one, mul_one, mul_one, hrl_coeff_add, hrl_coeff_add, hrl_coeff_add, coeff_monomial,
    coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

/-- `(X ∪ T) ∩ Y = X` and `(X ∪ T) ∩ Yᶜ = T` for `X ⊆ Y`, `T ⊆ Yᶜ`. -/
private theorem hrl_union_inter {Y X T : Finset (Fin 8)} (hX : X ⊆ Y) (hT : T ⊆ Yᶜ) :
    (X ∪ T) ∩ Y = X ∧ (X ∪ T) ∩ Yᶜ = T := by
  constructor <;> ext k <;> simp only [mem_inter, mem_union, mem_compl] <;>
    have h1 := @hX k <;> have h2 := @hT k <;> simp only [mem_compl] at h2 <;> tauto

/-- Coefficients of `Q · F` for the edge kernel `Q` and `vars F ⊆ U_e`. -/
private theorem hrl_coeff_kernel_mul {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hFv : F.vars ⊆ {e, 7}ᶜ) (k11 ke k7 k0 : K) {X' T : Finset (Fin 8)}
    (hX : X' ⊆ {e, 7}) (hT : T ⊆ {e, 7}ᶜ) :
    ((C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0) * F).coeff
        (Multiaffine.squarefreeExponent (X' ∪ T)) =
      (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent X') * F.coeff (Multiaffine.squarefreeExponent T) := by
  obtain ⟨e1, e2⟩ := hrl_union_inter hX hT
  rw [coeff_mul_of_disjoint (hrl_polyMA_kernel he _ _ _ _) hF (hrl_vars_kernel e _ _ _ _) hFv
    disjoint_compl_right, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1,
    e2]

private theorem hrl_kc_empty {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent ∅) = k0 := by
  rw [hrl_coeff_kernel he]; simp

private theorem hrl_kc_e {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {e}) = ke := by
  rw [hrl_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {e} := fun h ↦ by
    have : (7 : Fin 8) ∈ ({e} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this).symm
  have h2 : ({7} : Finset (Fin 8)) ≠ {e} := fun h ↦ he (singleton_injective h).symm
  simp [h1, h2]

private theorem hrl_kc_7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {7}) = k7 := by
  rw [hrl_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {7} := fun h ↦ by
    have : e ∈ ({7} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this)
  have h2 : ({e} : Finset (Fin 8)) ≠ {7} := fun h ↦ he (singleton_injective h)
  simp [h1, h2]

private theorem hrl_kc_e7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {e, 7}) = k11 := by
  have h1 : ({e} : Finset (Fin 8)) ≠ {e, 7} := fun h ↦ by
    have : (7 : Fin 8) ∈ ({e} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this).symm
  have h2 : ({7} : Finset (Fin 8)) ≠ {e, 7} := fun h ↦ by
    have : e ∈ ({7} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this)
  have h3 : (∅ : Finset (Fin 8)) ≠ {e, 7} := fun h ↦ by
    have : e ∈ (∅ : Finset (Fin 8)) := h ▸ by simp
    simp at this
  rw [hrl_coeff_kernel he]
  simp [h1, h2, h3]

/-- General coefficients of a face pullback: at `∅`, `U`, `{s}` (`γ = 0`), `U \ {s}` (`δ = 0`). -/
private theorem hrl_fc_empty (U : Finset (Fin 8)) (a : Fin 8 → K) (α β γ δ : K) :
    (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent ∅) =
      (∑ s ∈ U, a s) * (β * δ ^ (U.card - 1)) := by
  rw [hrl_coeff_facePull_raw (empty_subset U), sum_mul]
  refine sum_congr rfl fun s hs ↦ ?_
  simp [hs]

private theorem hrl_fc_full (U : Finset (Fin 8)) (a : Fin 8 → K) (α β γ δ : K) :
    (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent U) =
      (∑ s ∈ U, a s) * (α * γ ^ (U.card - 1)) := by
  rw [hrl_coeff_facePull_raw subset_rfl, sum_mul]
  refine sum_congr rfl fun s hs ↦ ?_
  simp [hs]

private theorem hrl_fc_c0 {U : Finset (Fin 8)} (a : Fin 8 → K) (α β δ : K) {s : Fin 8}
    (hsU : s ∈ U) :
    (facePull U (fun _ ↦ (α, β, 0, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent {s}) =
      a s * (α * δ ^ (U.card - 1)) := by
  have hsub : ({s} : Finset (Fin 8)) ⊆ U := singleton_subset_iff.mpr hsU
  rw [hrl_coeff_facePull_raw hsub, sum_eq_single s]
  · have h1 : s ∉ U \ {s} := by simp
    have hc : (U \ {s}).card = U.card - 1 := by
      rw [card_sdiff_of_subset hsub, card_singleton]
    simp [h1, hc]
  · intro b _ hb
    have : b ∉ ({s} : Finset (Fin 8)) := by simpa using hb
    simp [this]
  · intro h; exact absurd hsU h

private theorem hrl_fc_d0 {U : Finset (Fin 8)} (a : Fin 8 → K) (α β γ : K) {s : Fin 8}
    (hsU : s ∈ U) :
    (facePull U (fun _ ↦ (α, β, γ, 0)) (linPoly a)).coeff
        (Multiaffine.squarefreeExponent (U \ {s})) = a s * (β * γ ^ (U.card - 1)) := by
  have hsub : ({s} : Finset (Fin 8)) ⊆ U := singleton_subset_iff.mpr hsU
  have hdd : U \ (U \ {s}) = {s} := by
    ext k
    simp only [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨h1, h⟩
    · rintro rfl; exact ⟨hsU, fun h ↦ h.2 rfl⟩
  have hc : (U \ {s}).card = U.card - 1 := by
    rw [card_sdiff_of_subset hsub, card_singleton]
  rw [hrl_coeff_facePull_raw sdiff_subset, hdd, hc, sum_eq_single s]
  · have h1 : s ∉ U \ {s} := by simp
    simp [h1, mul_comm]
  · intro b hb hbs
    have h1 : b ∈ U \ {s} := mem_sdiff.mpr ⟨hb, by simpa using hbs⟩
    simp [hbs]
  · intro h; exact absurd hsU h

/-- Parity purity of `Q · F` compares the sizes of two supports with nonzero product
coefficients. -/
private theorem hrl_parity_kernel {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hFv : F.vars ⊆ {e, 7}ᶜ) {k11 ke k7 k0 : K}
    (hP : ParityPure ((C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0) * F))
    {X1 T1 X2 T2 : Finset (Fin 8)} (hX1 : X1 ⊆ {e, 7}) (hT1 : T1 ⊆ {e, 7}ᶜ)
    (hX2 : X2 ⊆ {e, 7}) (hT2 : T2 ⊆ {e, 7}ᶜ)
    (h1 : (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent X1) * F.coeff (Multiaffine.squarefreeExponent T1) ≠ 0)
    (h2 : (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent X2) * F.coeff (Multiaffine.squarefreeExponent T2) ≠ 0) :
    Even (X1.card + T1.card) ↔ Even (X2.card + T2.card) := by
  have d1 : Disjoint X1 T1 := disjoint_of_subset_left hX1 (disjoint_of_subset_right hT1
    disjoint_compl_right)
  have d2 : Disjoint X2 T2 := disjoint_of_subset_left hX2 (disjoint_of_subset_right hT2
    disjoint_compl_right)
  have := hP (X1 ∪ T1) (X2 ∪ T2)
    (by rw [hrl_coeff_kernel_mul he hF hFv _ _ _ _ hX1 hT1]; exact h1)
    (by rw [hrl_coeff_kernel_mul he hF hFv _ _ _ _ hX2 hT2]; exact h2)
  rwa [card_union_of_disjoint d1, card_union_of_disjoint d2] at this

/-- **Sign-homogeneous edge pullbacks** (characteristic zero): for `LinEData e p a`,
`gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (edgeLin e p a) g` sign-homogeneous, the pullback is
`c · edgeLin e p a` or `c · antiEdge e p a` for some `c ≠ 0` (a statement on the image, not on
`g`: see `cubePull_edgeLin_exceptional`). Project-local. -/
theorem signHom_pull_edgeLin [CharZero K] {e : Fin 8} {p : K} {a : Fin 8 → K}
    (hd : LinEData e p a) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (edgeLin e p a) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (edgeLin e p a) (fun _ ↦ g) = C c * edgeLin e p a ∨
      cubePull (edgeLin e p a) (fun _ ↦ g) = C c * antiEdge e p a) := by
  obtain ⟨he3, hp, hae, h7, ha0⟩ := hd
  have he : e ≠ 7 := by rcases he3 with rfl | rfl | rfl <;> decide
  have hMA : PolyMA (C κ * cubePull (edgeLin e p a) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg
  rw [cubePull_edgeLin_facePull he p hae h7] at hPP
  set F := facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (linPoly a) with hFdef
  have hF : PolyMA F := polyMA_facePull _ _ _
  have hFv : F.vars ⊆ {e, 7}ᶜ := vars_facePull_subset _ _ _
  have hQ0 : (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * δ + β * γ) * X e +
      C (p * β * γ + α * δ) * X 7 + C ((p + 1) * β * δ) : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro hQ
    have c1 : (p + 1) * α * γ = 0 := by
      have h := hrl_kc_e7 he ((p + 1) * α * γ) (p * α * δ + β * γ)
        (p * β * γ + α * δ) ((p + 1) * β * δ)
      rw [hQ] at h; rw [← h]; simp
    have c2 : p * α * δ + β * γ = 0 := by
      have h := hrl_kc_e he ((p + 1) * α * γ) (p * α * δ + β * γ)
        (p * β * γ + α * δ) ((p + 1) * β * δ)
      rw [hQ] at h; rw [← h]; simp
    have h0 : p * (α * δ - β * γ) ^ 2 = 0 := by
      linear_combination (p * β * γ + α * δ) * c2 - ((p + 1) * β * δ) * c1
    exact mul_ne_zero hp (pow_ne_zero 2 hg) h0
  have hFP : ParityPure F := parityPure_right_of_mul (hrl_polyMA_kernel he _ _ _ _) hF
    (hrl_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hQ0
  have hcd := c_eq_zero_or_d_eq_zero_of_parityPure (by rw [hrl_card_edge he]; omega)
    (hrl_off_edge hae h7) ha0 (α := α) (β := β) (γ := γ) (δ := δ) (by simpa [gdet] using hg) hFP
  obtain ⟨s, hs0⟩ := Function.ne_iff.mp ha0
  have hs0 : a s ≠ 0 := hs0
  have hsU : s ∈ ({e, 7}ᶜ : Finset (Fin 8)) := by
    by_contra h; exact hs0 (hrl_off_edge hae h7 s h)
  have hsub : ({s} : Finset (Fin 8)) ⊆ {e, 7}ᶜ := singleton_subset_iff.mpr hsU
  have hcU := hrl_card_edge he
  have hσ : ∀ hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0, ∑ s, a s = 0 := fun hU ↦ by
    rw [← sum_subset (subset_univ _) fun s _ hs ↦ hrl_off_edge hae h7 s hs]; exact hU
  have s7 : ({7} : Finset (Fin 8)) ⊆ {e, 7} := by simp
  have se : ({e} : Finset (Fin 8)) ⊆ {e, 7} := by simp
  rcases hcd with hc | hd
  · subst hc
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have fs := hrl_fc_c0 (U := {e, 7}ᶜ) a α β δ hsU
    have f0 := hrl_fc_empty ({e, 7}ᶜ : Finset (Fin 8)) a α β 0 δ
    rw [hcU] at fs f0
    have hE : (C ((p + 1) * α * 0) * X e * X 7 + C (p * α * δ + β * 0) * X e +
        C (p * β * 0 + α * δ) * X 7 + C ((p + 1) * β * δ) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent {7}) * F.coeff (Multiaffine.squarefreeExponent {s}) ≠
          0 := by
      rw [hrl_kc_7 he, hFdef, fs]; simp [hα, hδ, hs0]
    have o1 : (p + 1) * β * δ * (a s * (α * δ ^ 5)) = 0 := by
      by_contra hne
      have := hrl_parity_kernel he hF hFv hPP s7 hsub (empty_subset _) hsub hE
        (by rw [hrl_kc_empty he, hFdef, fs]; exact hne)
      simp at this
    have o2 : (p * β * 0 + α * δ) * ((∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) * (β * δ ^ 5)) =
        0 := by
      by_contra hne
      have := hrl_parity_kernel he hF hFv hPP s7 hsub s7 (empty_subset _) hE
        (by rw [hrl_kc_7 he, hFdef, f0]; exact hne)
      simp at this
    have hc : α ^ 2 * δ ^ 6 ≠ 0 := by simp [hα, hδ]
    by_cases hβ : β = 0
    · subst hβ
      exact ⟨_, hc, Or.inl (cubePull_edgeLin_diag he p hae h7 α δ)⟩
    · have hp1 : p + 1 = 0 := by
        have : (p + 1) * (β * δ ^ 6 * α * a s) = 0 := by linear_combination o1
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hδ, hα, hs0])
      have hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0 := by
        have : (∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) * (α * β * δ ^ 6) = 0 := by
          linear_combination o2
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hδ, hα])
      obtain rfl : p = -1 := by linear_combination hp1
      exact ⟨_, hc, Or.inl (cubePull_edgeLin_exceptional he hae h7 (hσ hU) α β δ)⟩
  · subst hd
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have fs := hrl_fc_d0 (U := {e, 7}ᶜ) a α β γ hsU
    have fU := hrl_fc_full ({e, 7}ᶜ : Finset (Fin 8)) a α β γ 0
    rw [hcU] at fs fU
    have hsd : ({e, 7}ᶜ : Finset (Fin 8)) \ {s} ⊆ {e, 7}ᶜ := sdiff_subset
    have hc5 : (({e, 7}ᶜ : Finset (Fin 8)) \ {s}).card = 5 := by
      rw [card_sdiff_of_subset hsub, hcU, card_singleton]
    have hE : (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * 0 + β * γ) * X e +
        C (p * β * γ + α * 0) * X 7 + C ((p + 1) * β * 0) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent {e}) *
          F.coeff (Multiaffine.squarefreeExponent (({e, 7}ᶜ : Finset (Fin 8)) \ {s})) ≠ 0 := by
      rw [hrl_kc_e he, hFdef, fs]; simp [hβ, hγ, hs0]
    have o1 : (p + 1) * α * γ * (a s * (β * γ ^ 5)) = 0 := by
      by_contra hne
      have := hrl_parity_kernel he hF hFv hPP se hsd subset_rfl hsd hE
        (by rw [hrl_kc_e7 he, hFdef, fs]; exact hne)
      rw [hc5, card_pair he, card_singleton] at this
      exact absurd this (by decide)
    have o2 : (p * β * γ + α * 0) * ((∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) * (α * γ ^ 5)) =
        0 := by
      by_contra hne
      have := hrl_parity_kernel he hF hFv hPP se hsd s7 subset_rfl hE
        (by rw [hrl_kc_7 he, hFdef, fU]; exact hne)
      rw [hc5, hcU, card_singleton, card_singleton] at this
      exact absurd this (by decide)
    have hc : β ^ 2 * γ ^ 6 ≠ 0 := by simp [hβ, hγ]
    by_cases hα : α = 0
    · subst hα
      exact ⟨_, hc, Or.inr (cubePull_edgeLin_anti he p hae h7 β γ)⟩
    · have hp1 : p + 1 = 0 := by
        have : (p + 1) * (α * γ ^ 6 * β * a s) = 0 := by linear_combination o1
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hγ, hα, hs0])
      have hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0 := by
        have : (∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) * (p * α * β * γ ^ 6) = 0 := by
          linear_combination o2
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hγ, hα, hp])
      obtain rfl : p = -1 := by linear_combination hp1
      exact ⟨_, hc, Or.inr (hrl_cubePull_edgeLin_exceptional_anti he hae h7 (hσ hU) α β γ)⟩

end EdgeShapes

/-! ## Project-local Mathlib supplement — the twist-closed edge family -/

section EdgeClosed

/-- **The edge family** of `(e, p, a)`: the edge quadrics of the data in `ELOrbit e p a`.
Project-local. -/
def elFamily (e : Fin 8) (p : K) (a : Fin 8 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ e' q b, ELOrbit e p a e' q b ∧ R = edgeLin e' q b

private theorem hrl_lin_ne7 {e : Fin 8} {p : K} {a : Fin 8 → K} (hd : LinEData e p a) : e ≠ 7 := by
  rcases hd.1 with rfl | rfl | rfl <;> decide

/-- **Members of the edge family are multi-affine** (for `LinEData e p a`). Project-local. -/
theorem polyMA_of_elFamily {e : Fin 8} {p : K} {a : Fin 8 → K} (hd : LinEData e p a)
    (R : MvPolynomial (Fin 8) K) (hR : elFamily e p a R) : PolyMA R := by
  obtain ⟨e', q, b, hb, rfl⟩ := hR
  have hd' := linEData_of_elOrbit hd hb
  exact polyMA_edgeLin (hrl_lin_ne7 hd') q hd'.2.2.1 hd'.2.2.2.1

private theorem hrl_twist_C_edgeLin {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (c p : K)
    (b : Fin 8 → K) :
    twist checkerboard (evalP (C c * edgeLin e p b)) =
      evalP (C c * edgeLin e (-p) fun s ↦ -(checkerboard s * b s)) := by
  funext f
  have h := congrFun (twist_edgeLin he p b) f
  simp only [twist, evalP, eval_mul, eval_C] at h ⊢
  rw [h]

private theorem hrl_twist_C_antiEdge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (c p : K)
    (b : Fin 8 → K) :
    twist checkerboard (evalP (C c * antiEdge e p b)) =
      evalP (C c * antiEdge e (-p) fun s ↦ -(checkerboard s * b s)) := by
  funext f
  have h := congrFun (twist_antiEdge he p b) f
  simp only [twist, evalP, eval_mul, eval_C] at h ⊢
  rw [h]

private theorem hrl_el_cond {e e' : Fin 8} {p q : K} {a b : Fin 8 → K}
    (hb : ELOrbit e p a e' q b) (ε : Bool) :
    ∃ e'' b', ELOrbit e p a e'' q b' ∧
      cond ε (rename (Symmetry.gen 2) (edgeLin e' q b)) (edgeLin e' q b) = edgeLin e'' q b' := by
  cases ε
  · exact ⟨e', b, hb, rfl⟩
  · exact ⟨_, _, elOrbit_rho hb, rename_edgeLin e' q b⟩

/-- **The edge family is twist-closed** (characteristic zero, `LinEData e p a`). Project-local. -/
theorem twistClosed_elFamily [CharZero K] {e : Fin 8} {p : K} {a : Fin 8 → K}
    (hd : LinEData e p a) : TwistClosed (elFamily e p a) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨e', q, b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨e'', b', hb', hsrc⟩ := hrl_el_cond hb ε
  rw [hsrc] at hsign ht
  have hL := linEData_of_elOrbit hd hb'
  have hLn := linEData_of_elOrbit hd (elOrbit_negchi hb')
  have he3 := hL.1
  obtain ⟨-, -, n_e, n7, -⟩ := hLn
  have hne7 := hrl_lin_ne7 hL
  refine ⟨_, ⟨e'', -q, _, elOrbit_negchi hb', rfl⟩, ?_⟩
  obtain ⟨c, hc, heq | heq⟩ := signHom_pull_edgeLin hL hg hκ hsign
  · rw [heq, ← mul_assoc, ← C_mul, hrl_twist_C_edgeLin he3] at ht
    refine ⟨κ * c, mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_edgeLin hne7 _ n_e n7)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · rw [heq, ← mul_assoc, ← C_mul, hrl_twist_C_antiEdge he3] at ht
    refine ⟨κ * c, mul_ne_zero hκ hc, false, (0, 1, 1, 0), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_edgeLin_anti hne7 _ n_e n7 1 1]
    simp only [one_pow, mul_one, map_one, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end EdgeClosed

/-! ## Edge quadrics with linear content modulo the declared relation -/

section EdgeIff

private theorem hrl_edgeLin_smul (e : Fin 8) (p t : K) (b : Fin 8 → K) :
    edgeLin e p (fun s ↦ t * b s) = C t * edgeLin e p b := by
  simp only [edgeLin, linPoly, C_mul, mul_sum]
  exact sum_congr rfl fun s _ ↦ by ring

private theorem hrl_estep_smul {e : Fin 8} (he : e ≠ 7) (p : K) {b : Fin 8 → K} (hbe : b e = 0)
    (h7 : b 7 = 0) {t : K} (ht : t ≠ 0) :
    U0DeclEquiv (evalP (edgeLin e p b)) (evalP (edgeLin e p fun s ↦ t * b s)) := by
  rw [hrl_edgeLin_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_edgeLin he p hbe h7),
    multiAffine_evalP (hrl_polyMA_C_mul (polyMA_edgeLin he p hbe h7) t), Or.inl ⟨t, ht, ?_⟩⟩
  funext f
  simp [evalP]

private theorem hrl_estep_rho {e : Fin 8} (he : e ≠ 7) (hρe : Symmetry.gen 2 e ≠ 7) (p : K)
    {b : Fin 8 → K} (hbe : b e = 0) (h7 : b 7 = 0) :
    U0DeclEquiv (evalP (edgeLin e p b))
      (evalP (edgeLin (Symmetry.gen 2 e) p fun s ↦ b (Symmetry.gen 2 s))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_edgeLin he p hbe h7),
    multiAffine_evalP (polyMA_edgeLin hρe p (by simp only [hrl_rho_rho]; exact hbe)
      (by exact h7 : b (Symmetry.gen 2 7) = 0)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_edgeLin])))⟩

private theorem hrl_estep_twist {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {b : Fin 8 → K} (hbe : b e = 0) (h7 : b 7 = 0) :
    U0DeclEquiv (evalP (edgeLin e p b))
      (evalP (edgeLin e (-p) fun s ↦ -(checkerboard s * b s))) := by
  have he : e ≠ 7 := by rcases he3 with rfl | rfl | rfl <;> decide
  exact Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_edgeLin he p hbe h7),
    multiAffine_evalP (polyMA_edgeLin he (-p) (by simp [hbe]) (by simp [h7])),
    Or.inr (Or.inr (Or.inr ⟨(twist_edgeLin he3 p b).symm, 1, one_ne_zero, fun f ↦ by
      simp [evalP, edgeLin, linPoly, Fin.sum_univ_eight]; ring⟩))⟩

/-- The coefficient of `linPoly b` at a singleton. -/
private theorem hrl_coeff_linPoly_single (b : Fin 8 → K) (s : Fin 8) :
    (linPoly b).coeff (Multiaffine.squarefreeExponent {s}) = b s := by
  rw [hrl_coeff_linPoly, sum_eq_single s]
  · simp
  · intro t _ ht
    have : ({t} : Finset (Fin 8)) ≠ {s} := fun h ↦ ht (singleton_injective h)
    simp [this]
  · simp

/-- Coefficients of an edge quadric at `X' ∪ T`. -/
private theorem hrl_coeff_edgeLin {e : Fin 8} (he : e ≠ 7) (q : K) {b : Fin 8 → K}
    (hbe : b e = 0) (h7 : b 7 = 0) {X' T : Finset (Fin 8)} (hX : X' ⊆ {e, 7})
    (hT : T ⊆ {e, 7}ᶜ) :
    (edgeLin e q b).coeff (Multiaffine.squarefreeExponent (X' ∪ T)) =
      (C 0 * X e * X 7 + C q * X e + C 1 * X 7 + C 0 : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent X') * (linPoly b).coeff (Multiaffine.squarefreeExponent T) := by
  rw [edgeLin, hrl_edge_kernel]
  exact hrl_coeff_kernel_mul he (hrl_polyMA_linPoly b) (hrl_vars_linPoly (hrl_off_edge hbe h7))
    _ _ _ _ hX hT

/-- An edge quadric has coefficient `b_s` at `{7, s}` for every `s ≠ 7`. -/
private theorem hrl_coeff_edgeLin_7 {e : Fin 8} (he : e ≠ 7) (q : K) {b : Fin 8 → K}
    (hbe : b e = 0) (h7 : b 7 = 0) {s : Fin 8} (hs : s ≠ 7) :
    (edgeLin e q b).coeff (Multiaffine.squarefreeExponent ({7} ∪ {s})) = b s := by
  by_cases hse : s = e
  · subst hse
    have hset : ({7} ∪ {s} : Finset (Fin 8)) = {s, 7} ∪ ∅ := by
      ext k; simp only [mem_union, mem_singleton, mem_insert, notMem_empty, or_false]; tauto
    rw [hset, hrl_coeff_edgeLin he q hbe h7 subset_rfl (empty_subset _), hrl_kc_e7 he, hbe,
      zero_mul]
  · have hsU : ({s} : Finset (Fin 8)) ⊆ {e, 7}ᶜ := singleton_subset_iff.mpr (by simp [hse, hs])
    rw [hrl_coeff_edgeLin he q hbe h7 (by simp) hsU, hrl_kc_7 he, hrl_coeff_linPoly_single,
      one_mul]

/-- `antiEdge` vanishes at the indicator of `{u, 7}`. -/
private theorem hrl_eval_antiEdge_pair {e : Fin 8} (he : e ≠ 7) (p : K) (b : Fin 8 → K)
    (u : Fin 8) :
    eval (fun k : Fin 8 ↦ if k = u ∨ k = 7 then (1 : K) else 0) (antiEdge e p b) = 0 := by
  rw [antiEdge, map_mul, map_sum]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun s hs ↦ ?_)
  rw [map_mul, map_prod]
  have hc : 0 < ((({e, 7}ᶜ : Finset (Fin 8)).erase s).erase u).card := by
    have h1 := card_erase_of_mem hs
    rw [hrl_card_edge he] at h1
    have h2 := pred_card_le_card_erase (s := ({e, 7}ᶜ : Finset (Fin 8)).erase s) (a := u)
    omega
  obtain ⟨t, ht⟩ := card_pos.mp hc
  have htu : t ≠ u := ne_of_mem_erase ht
  have ht7 : t ≠ 7 := by
    have := mem_of_mem_erase (mem_of_mem_erase ht)
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at this
    exact this.2
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_of_mem_erase ht) ?_)
  simp [htu, ht7]

/-- **Edge quadrics with linear content modulo the declared relation** (characteristic zero):
for `LinEData e p a` and `LinEData e' q b`, `(p X_e + X₇) L_a` and `(q X_{e'} + X₇) L_b` are
declared-equivalent iff `(e', q, b)` lies in `ELOrbit e p a`. Project-local; one kind of the
reducible list (top-edge kernel × linear content), not a classification of reducible forms, not a
BHCC statement. -/
theorem u0DeclEquiv_edgeLin_iff [CharZero K] {e e' : Fin 8} {p q : K} {a b : Fin 8 → K}
    (hd : LinEData e p a) (hd' : LinEData e' q b) :
    U0DeclEquiv (evalP (edgeLin e p a)) (evalP (edgeLin e' q b)) ↔ ELOrbit e p a e' q b := by
  constructor
  · intro h
    obtain ⟨R, ⟨e2, q2, b2, hb2, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_elFamily hd)
      (twistClosed_elFamily hd) ⟨e, p, a, hrl_el_refl e p a, rfl⟩ h
    obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
    obtain ⟨e3, b3, hb3, hsrc⟩ := hrl_el_cond hb2 ε
    rw [hsrc] at hE
    have hL3 := linEData_of_elOrbit hd hb3
    have hsign : SignHom (evalP (C κ * cubePull (edgeLin e3 q2 b3) (fun _ ↦ g))) :=
      hE ▸ signHom_edgeLin e' q b
    have he3 := hrl_lin_ne7 hL3
    obtain ⟨-, -, b3e, b37, -⟩ := hL3
    have he' := hrl_lin_ne7 hd'
    obtain ⟨-, hq, hbe, hb7, hb0⟩ := hd'
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hb0
    have hu : b u ≠ 0 := hu
    have hu7 : u ≠ 7 := fun h ↦ hu (h ▸ hb7)
    have hue : u ≠ e' := fun h ↦ hu (h ▸ hbe)
    obtain ⟨c, hc, heq | heq⟩ := signHom_pull_edgeLin (linEData_of_elOrbit hd hb3) hg hκ hsign
    · rw [heq, ← mul_assoc, ← C_mul] at hE
      have ht : κ * c ≠ 0 := mul_ne_zero hκ hc
      have hbb : b = fun s ↦ κ * c * b3 s := by
        funext s
        by_cases hs : s = 7
        · subst hs; rw [hb7, b37, mul_zero]
        · have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({7} ∪ {s}))) hE
          simp only [coeff_C_mul] at e1
          rwa [hrl_coeff_edgeLin_7 he' q hbe hb7 hs, hrl_coeff_edgeLin_7 he3 q2 b3e b37 hs] at e1
      have hb3u : b3 u ≠ 0 := fun h ↦ hu (by rw [hbb]; simp [h])
      have hue3 : u ≠ e3 := fun h ↦ hb3u (h ▸ b3e)
      have huU' : ({u} : Finset (Fin 8)) ⊆ {e', 7}ᶜ := singleton_subset_iff.mpr (by simp [hue, hu7])
      have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({e'} ∪ {u}))) hE
      simp only [coeff_C_mul] at e1
      rw [hrl_coeff_edgeLin he' q hbe hb7 (by simp) huU', hrl_kc_e he',
        hrl_coeff_linPoly_single] at e1
      by_cases hee : e' = e3
      · subst hee
        rw [hrl_coeff_edgeLin he3 q2 b3e b37 (by simp) huU', hrl_kc_e he3,
          hrl_coeff_linPoly_single, hbb] at e1
        have hqq : q = q2 := by
          have : (q - q2) * (κ * c * b3 u) = 0 := by linear_combination e1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero ht hb3u))
        subst hqq
        rw [hbb]
        exact elOrbit_smul hb3 ht
      · exfalso
        have hsub : ({e'} ∪ {u} : Finset (Fin 8)) ⊆ {e3, 7}ᶜ := by
          intro k hk
          simp only [mem_union, mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [hee, he', hue3, hu7]
        have hset : ({e'} ∪ {u} : Finset (Fin 8)) = ∅ ∪ ({e'} ∪ {u}) := (empty_union _).symm
        rw [hset, hrl_coeff_edgeLin he3 q2 b3e b37 (empty_subset _) hsub, hrl_kc_empty he3,
          zero_mul, mul_zero] at e1
        exact mul_ne_zero hq hu e1
    · exfalso
      rw [heq] at hE
      have e1 := congrArg
        (MvPolynomial.eval (fun k : Fin 8 ↦ if k = u ∨ k = 7 then (1 : K) else 0)) hE
      rw [map_mul, map_mul, hrl_eval_antiEdge_pair he3, mul_zero, mul_zero, edgeLin, map_mul,
        hrl_linPoly_sub (hrl_off_edge hbe hb7), map_sum, sum_eq_single u] at e1
      · simp [hu7, Ne.symm hue, he'] at e1
        exact hu e1
      · intro t ht htu
        have ht7 : t ≠ 7 := by
          simp only [mem_compl, mem_insert, mem_singleton, not_or] at ht; exact ht.2
        simp [htu, ht7]
      · intro h; exact absurd (by simp [hue, hu7]) h
  · obtain ⟨he3, hp, hae, h7, -⟩ := hd
    have he : e ≠ 7 := by rcases he3 with rfl | rfl | rfl <;> decide
    have hρ3 := hrl_rho_edge he3
    have hρe : Symmetry.gen 2 e ≠ 7 := by rcases hρ3 with h | h | h <;> rw [h] <;> decide
    have hce : (fun s ↦ -(checkerboard s * a s)) e = 0 := by simp [hae]
    have hc7 : (fun s ↦ -(checkerboard s * a s)) 7 = 0 := by simp [h7]
    have hre : (fun s ↦ a (Symmetry.gen 2 s)) (Symmetry.gen 2 e) = 0 := by
      simp only [hrl_rho_rho]; exact hae
    have hr7 : (fun s ↦ a (Symmetry.gen 2 s)) 7 = 0 := h7
    have hrce : (fun s ↦ -(checkerboard s * a (Symmetry.gen 2 s))) (Symmetry.gen 2 e) = 0 := by
      simp only [hrl_rho_rho, hae, mul_zero, neg_zero]
    have hrc7 : (fun s ↦ -(checkerboard s * a (Symmetry.gen 2 s))) 7 = 0 := by
      show -(checkerboard 7 * a (Symmetry.gen 2 7)) = 0
      rw [show a (Symmetry.gen 2 7) = 0 from h7, mul_zero, neg_zero]
    rintro ⟨t, ht, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;>
      rw [h1, h2, h3]
    · exact hrl_estep_smul he p hae h7 ht
    · have eq : (fun s ↦ t * (checkerboard s * a s)) =
          fun s ↦ -t * (fun s ↦ -(checkerboard s * a s)) s := by funext s; ring
      rw [eq]
      exact Relation.EqvGen.trans _ _ _ (hrl_estep_twist he3 p hae h7)
        (hrl_estep_smul he (-p) hce hc7 (neg_ne_zero.mpr ht))
    · exact Relation.EqvGen.trans _ _ _ (hrl_estep_rho he hρe p hae h7)
        (hrl_estep_smul (b := fun s ↦ a (Symmetry.gen 2 s)) hρe p hre hr7 ht)
    · have eq : (fun s ↦ t * (checkerboard s * a (Symmetry.gen 2 s))) =
          fun s ↦ -t * (fun s ↦ -(checkerboard s * (fun s ↦ a (Symmetry.gen 2 s)) s)) s := by
        funext s; ring
      rw [eq]
      exact Relation.EqvGen.trans _ _ _ (hrl_estep_rho he hρe p hae h7)
        (Relation.EqvGen.trans _ _ _
          (hrl_estep_twist (b := fun s ↦ a (Symmetry.gen 2 s)) hρ3 p hre hr7)
          (hrl_estep_smul (b := fun s ↦ -(checkerboard s * a (Symmetry.gen 2 s))) hρe (-p) hrce
            hrc7 (neg_ne_zero.mpr ht)))

end EdgeIff

end

end IntegrableSystems.CubeType.HomRedLinPull
