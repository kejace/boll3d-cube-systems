module

public import IntegrableSystems.Classification.CubeTypeHomRedLinPull

/-!
# Face-pairing kernels with linear content, and the edge refinement

Blueprint chapter `Classification_CubeTypeHomRedSqPull` (queue Q18).

* `signHom_pull_edgeLin_refined`: the sign-homogeneous edge pullbacks of
  `HomRedLinPull.signHom_pull_edgeLin`, with the parameter conditions and the exact scalars.
* `cubePull_ne_zero`, `facePull_ne_zero`: cube and face pullbacks of nonzero multi-affine
  polynomials under invertible data are nonzero.
* `sqFace`, `sqPerm`, `sqSign`, `sqLin`, `SqLData`, `homFaceStar`, `antiSq`, `SQOrbit` and their
  elementary facts (`vars_homFace_subset`, `polyMA_sqLin`, `mem_sqFace_sqPerm`, `rename_sqLin`,
  `signHom_sqLin`, `twist_sqLin`, `twist_antiSq`, `sqLData_of_sqOrbit`, `sqOrbit_*`).
* `sqU`, `sqV`, `sqW`, `facePull_homFace`, `cubePull_sqLin_facePull`, `facePull_homFace_c0`,
  `facePull_homFace_d0`, `cubePull_sqLin_diag`, `cubePull_sqLin_anti`, `signHom_pull_sqLin`:
  face-pairing pullbacks and their sign-homogeneous shapes.
* `sqFamily`, `polyMA_of_sqFamily`, `twistClosed_sqFamily`, `u0DeclEquiv_sqLin_iff`: the
  face-pairing family is twist-closed and `homFace l i · L_a ~ homFace l' i' · L_b` iff
  `SQOrbit l i a l' i' b`.

Scope: kinds of the reducible list (face pairing × nonzero linear content off its face). Not a
classification of reducible forms, not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqPull

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint cubePull_eq_facePull_mul)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul
    parityPure_left_of_mul facePull_linPoly c_eq_zero_or_d_eq_zero_of_parityPure edgeLin antiEdge
    LinEData cubePull_edgeLin_facePull cubePull_edgeLin_diag cubePull_edgeLin_anti
    cubePull_edgeLin_exceptional)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — copied coefficient helpers (from `HomRedLinPull`) -/

section Helpers

/-- Squarefree coefficients of a product of affine factors in distinct variables. -/
private theorem hsq_coeff_prod_affine (T W : Finset (Fin 8)) (p q : Fin 8 → K) :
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

/-- A product with one distinguished factor. -/
private theorem hsq_prod_one (T : Finset (Fin 8)) (s : Fin 8) (x y : K) :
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
private theorem hsq_term (U : Finset (Fin 8)) {s : Fin 8} (hs : s ∈ U) (α β γ δ : K) :
    (C α * X s + C β) * ∏ t ∈ U.erase s, (C γ * X t + C δ) =
      ∏ k ∈ U, (C (if k = s then α else γ) * X k + C (if k = s then β else δ) :
        MvPolynomial (Fin 8) K) := by
  rw [← mul_prod_erase U _ hs]
  simp only [↓reduceIte]
  congr 1
  exact prod_congr rfl fun t ht ↦ by simp [ne_of_mem_erase ht]

/-- Coefficients of a face pullback of a linear form, summand by summand. -/
private theorem hsq_coeff_facePull_raw {U W : Finset (Fin 8)} (hW : W ⊆ U) (a : Fin 8 → K)
    (α β γ δ : K) :
    (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent W) =
      ∑ s ∈ U, a s * ((if s ∈ W then α * γ ^ (W.card - 1) else γ ^ W.card) *
        (if s ∈ U \ W then β * δ ^ ((U \ W).card - 1) else δ ^ (U \ W).card)) := by
  rw [facePull_linPoly, coeff_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [mul_assoc (C (a s)), hsq_term U hs, coeff_C_mul, hsq_coeff_prod_affine,
    ite_eq_left_of_eq_true _ _ (eq_true hW), hsq_prod_one, hsq_prod_one]

private theorem hsq_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hsq_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := hsq_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem hsq_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

/-- A squarefree coefficient at a support leaving `U` vanishes when `vars A ⊆ U`. -/
private theorem hsq_coeff_eq_zero_of_vars {A : MvPolynomial (Fin 8) K} {U : Finset (Fin 8)}
    (hAU : A.vars ⊆ U) {S : Finset (Fin 8)} (hS : ¬ S ⊆ U) :
    A.coeff (Multiaffine.squarefreeExponent S) = 0 := by
  by_contra h
  obtain ⟨k, hkS, hkU⟩ := not_subset.mp hS
  apply hkU
  apply hAU
  refine (mem_vars_iff_mem_support k).mpr ⟨_, mem_support_iff.mpr h, ?_⟩
  rw [Multiaffine.squarefreeExponent_support]
  exact hkS

end Helpers

/-! ## Project-local Mathlib supplement — the edge refinement -/

section EdgeRefined

/-- The edge kernel `C k11 X_e X₇ + C ke X_e + C k7 X₇ + C k0`, written to expose its degrees. -/
private theorem hsq_kernel_eq (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) =
      (C k11 * X e + C k7) * (C 1 * X 7 + C 0) + (C ke * X e + C k0) := by
  simp only [map_one, map_zero, one_mul, add_zero]; ring

private theorem hsq_polyMA_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    PolyMA (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) := by
  rw [hsq_kernel_eq]
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_mul_le v _ _).trans ?_)
    ((hsq_degreeOf_affine v e ke k0).trans (by split_ifs <;> omega)))
  have h1 := hsq_degreeOf_affine v e k11 k7
  have h2 := hsq_degreeOf_affine v 7 (1 : K) 0
  by_cases hv : e = v
  · have : ¬ (7 : Fin 8) = v := fun h ↦ he (hv.trans h.symm)
    simp only [hv, this, ↓reduceIte] at h1 h2 ⊢
    omega
  · simp only [hv, ↓reduceIte] at h1
    split_ifs at h2 <;> omega

private theorem hsq_vars_kernel (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).vars ⊆
      {e, 7} := by
  rw [hsq_kernel_eq]
  refine (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset ?_ ?_))
    ((hsq_vars_affine e ke k0).trans ?_))
  · exact (hsq_vars_affine e k11 k7).trans (by simp)
  · exact (hsq_vars_affine 7 1 0).trans (by simp)
  · simp

private theorem hsq_off_edge {e : Fin 8} {a : Fin 8 → K} (hae : a e = 0) (h7 : a 7 = 0) :
    ∀ s, s ∉ ({e, 7}ᶜ : Finset (Fin 8)) → a s = 0 := fun s hs ↦ by
  rw [mem_compl, not_not, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact hae
  · exact h7

private theorem hsq_card_edge {e : Fin 8} (he : e ≠ 7) : ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by
  rw [card_compl, card_pair he]; rfl

/-- The anti-diagonal analogue of `cubePull_edgeLin_exceptional` (`δ = 0`, `p = -1`, `σ = 0`). -/
private theorem hsq_cubePull_edgeLin_exceptional_anti {e : Fin 8} (he : e ≠ 7) {a : Fin 8 → K}
    (hae : a e = 0) (h7 : a 7 = 0) (hσ : ∑ s, a s = 0) (α β γ : K) :
    cubePull (edgeLin e (-1) a) (fun _ ↦ (α, β, γ, 0)) =
      C (β ^ 2 * γ ^ 6) * antiEdge e (-1) a := by
  rw [cubePull_edgeLin_facePull he (-1) hae h7, facePull_linPoly, antiEdge]
  have hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0 := by
    rw [sum_subset (subset_univ _) fun s _ hs ↦ hsq_off_edge hae h7 s hs]; exact hσ
  have hpr : ∀ s ∈ ({e, 7}ᶜ : Finset (Fin 8)),
      C (a s) * (C α * X s + C β) *
        ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, (C γ * X t + C 0 : MvPolynomial (Fin 8) K) =
        C (α * γ ^ 5) * (C (a s) * ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)), X t) +
          C (β * γ ^ 5) * (C (a s) * ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, X t) :=
    fun s hs ↦ by
      simp only [map_zero, add_zero]
      rw [prod_mul_distrib, prod_const, card_erase_of_mem hs, hsq_card_edge he,
        ← mul_prod_erase _ (fun t ↦ (X t : MvPolynomial (Fin 8) K)) hs]
      simp only [map_mul, map_pow]
      ring
  rw [sum_congr rfl hpr, sum_add_distrib, ← mul_sum, ← sum_mul, ← map_sum, hU]
  simp only [map_zero, zero_mul, mul_zero, zero_add, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_zero, map_pow, map_one, map_neg, neg_add_cancel, zero_mul,
    add_zero, zero_add]
  ring

private theorem hsq_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

/-- Squarefree coefficients of the edge kernel. -/
private theorem hsq_coeff_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K)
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
    rw [hsq_sqExp_empty]; rfl
  rw [mul_assoc, hXX, hX e, hX 7, hC k0, C_mul_monomial, C_mul_monomial, C_mul_monomial,
    mul_one, mul_one, mul_one, hsq_coeff_add, hsq_coeff_add, hsq_coeff_add, coeff_monomial,
    coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

/-- `(X ∪ T) ∩ Y = X` and `(X ∪ T) ∩ Yᶜ = T` for `X ⊆ Y`, `T ⊆ Yᶜ`. -/
private theorem hsq_union_inter {Y X T : Finset (Fin 8)} (hX : X ⊆ Y) (hT : T ⊆ Yᶜ) :
    (X ∪ T) ∩ Y = X ∧ (X ∪ T) ∩ Yᶜ = T := by
  constructor <;> ext k <;> simp only [mem_inter, mem_union, mem_compl] <;>
    have h1 := @hX k <;> have h2 := @hT k <;> simp only [mem_compl] at h2 <;> tauto

/-- Coefficients of `Q · F` for the edge kernel `Q` and `vars F ⊆ U_e`. -/
private theorem hsq_coeff_kernel_mul {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hFv : F.vars ⊆ {e, 7}ᶜ) (k11 ke k7 k0 : K) {X' T : Finset (Fin 8)}
    (hX : X' ⊆ {e, 7}) (hT : T ⊆ {e, 7}ᶜ) :
    ((C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0) * F).coeff
        (Multiaffine.squarefreeExponent (X' ∪ T)) =
      (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent X') * F.coeff (Multiaffine.squarefreeExponent T) := by
  obtain ⟨e1, e2⟩ := hsq_union_inter hX hT
  rw [coeff_mul_of_disjoint (hsq_polyMA_kernel he _ _ _ _) hF (hsq_vars_kernel e _ _ _ _) hFv
    disjoint_compl_right, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1,
    e2]

private theorem hsq_kc_empty {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent ∅) = k0 := by
  rw [hsq_coeff_kernel he]; simp

private theorem hsq_kc_e {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {e}) = ke := by
  rw [hsq_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {e} := fun h ↦ by
    have : (7 : Fin 8) ∈ ({e} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this).symm
  have h2 : ({7} : Finset (Fin 8)) ≠ {e} := fun h ↦ he (singleton_injective h).symm
  simp [h1, h2]

private theorem hsq_kc_7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {7}) = k7 := by
  rw [hsq_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {7} := fun h ↦ by
    have : e ∈ ({7} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this)
  have h2 : ({e} : Finset (Fin 8)) ≠ {7} := fun h ↦ he (singleton_injective h)
  simp [h1, h2]

private theorem hsq_kc_e7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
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
  rw [hsq_coeff_kernel he]
  simp [h1, h2, h3]

private theorem hsq_fc_empty (U : Finset (Fin 8)) (a : Fin 8 → K) (α β γ δ : K) :
    (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent ∅) =
      (∑ s ∈ U, a s) * (β * δ ^ (U.card - 1)) := by
  rw [hsq_coeff_facePull_raw (empty_subset U), sum_mul]
  refine sum_congr rfl fun s hs ↦ ?_
  simp [hs]

private theorem hsq_fc_full (U : Finset (Fin 8)) (a : Fin 8 → K) (α β γ δ : K) :
    (facePull U (fun _ ↦ (α, β, γ, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent U) =
      (∑ s ∈ U, a s) * (α * γ ^ (U.card - 1)) := by
  rw [hsq_coeff_facePull_raw subset_rfl, sum_mul]
  refine sum_congr rfl fun s hs ↦ ?_
  simp [hs]

private theorem hsq_fc_c0 {U : Finset (Fin 8)} (a : Fin 8 → K) (α β δ : K) {s : Fin 8}
    (hsU : s ∈ U) :
    (facePull U (fun _ ↦ (α, β, 0, δ)) (linPoly a)).coeff (Multiaffine.squarefreeExponent {s}) =
      a s * (α * δ ^ (U.card - 1)) := by
  have hsub : ({s} : Finset (Fin 8)) ⊆ U := singleton_subset_iff.mpr hsU
  rw [hsq_coeff_facePull_raw hsub, sum_eq_single s]
  · have h1 : s ∉ U \ {s} := by simp
    have hc : (U \ {s}).card = U.card - 1 := by
      rw [card_sdiff_of_subset hsub, card_singleton]
    simp [h1, hc]
  · intro b _ hb
    have : b ∉ ({s} : Finset (Fin 8)) := by simpa using hb
    simp [this]
  · intro h; exact absurd hsU h

private theorem hsq_fc_d0 {U : Finset (Fin 8)} (a : Fin 8 → K) (α β γ : K) {s : Fin 8}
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
  rw [hsq_coeff_facePull_raw sdiff_subset, hdd, hc, sum_eq_single s]
  · have h1 : s ∉ U \ {s} := by simp
    simp [h1, mul_comm]
  · intro b hb hbs
    have h1 : b ∈ U \ {s} := mem_sdiff.mpr ⟨hb, by simpa using hbs⟩
    simp [hbs]
  · intro h; exact absurd hsU h

/-- Parity purity of `Q · F` compares the sizes of two supports with nonzero product
coefficients. -/
private theorem hsq_parity_kernel {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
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
    (by rw [hsq_coeff_kernel_mul he hF hFv _ _ _ _ hX1 hT1]; exact h1)
    (by rw [hsq_coeff_kernel_mul he hF hFv _ _ _ _ hX2 hT2]; exact h2)
  rwa [card_union_of_disjoint d1, card_union_of_disjoint d2] at this

/-- **Sign-homogeneous edge pullbacks, refined** (characteristic zero): for `LinEData e p a`,
`gdet (α, β, γ, δ) ≠ 0`, `κ ≠ 0` and `κ · cubePull (edgeLin e p a) (α, β, γ, δ)`
sign-homogeneous, either `γ = 0`, `β (p + 1) = 0`, `β σ = 0` and the pullback is
`α² δ⁶ · edgeLin e p a`, or `δ = 0`, `α (p + 1) = 0`, `α σ = 0` and the pullback is
`β² γ⁶ · antiEdge e p a` (`σ = ∑ a_s`). Project-local (refines
`HomRedLinPull.signHom_pull_edgeLin`). -/
theorem signHom_pull_edgeLin_refined [CharZero K] {e : Fin 8} {p : K} {a : Fin 8 → K}
    (hd : LinEData e p a) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (edgeLin e p a) (fun _ ↦ (α, β, γ, δ))))) :
    (γ = 0 ∧ β * (p + 1) = 0 ∧ β * ∑ s, a s = 0 ∧
        cubePull (edgeLin e p a) (fun _ ↦ (α, β, γ, δ)) = C (α ^ 2 * δ ^ 6) * edgeLin e p a) ∨
      (δ = 0 ∧ α * (p + 1) = 0 ∧ α * ∑ s, a s = 0 ∧
        cubePull (edgeLin e p a) (fun _ ↦ (α, β, γ, δ)) = C (β ^ 2 * γ ^ 6) * antiEdge e p a) := by
  obtain ⟨he3, hp, hae, h7, ha0⟩ := hd
  have he : e ≠ 7 := by rcases he3 with rfl | rfl | rfl <;> decide
  have hMA : PolyMA (C κ * cubePull (edgeLin e p a) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  simp only [gdet] at hg
  rw [cubePull_edgeLin_facePull he p hae h7] at hPP
  set F := facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (linPoly a) with hFdef
  have hF : PolyMA F := polyMA_facePull _ _ _
  have hFv : F.vars ⊆ {e, 7}ᶜ := vars_facePull_subset _ _ _
  have hQ0 : (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * δ + β * γ) * X e +
      C (p * β * γ + α * δ) * X 7 + C ((p + 1) * β * δ) : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro hQ
    have c1 : (p + 1) * α * γ = 0 := by
      have h := hsq_kc_e7 he ((p + 1) * α * γ) (p * α * δ + β * γ)
        (p * β * γ + α * δ) ((p + 1) * β * δ)
      rw [hQ] at h; rw [← h]; simp
    have c2 : p * α * δ + β * γ = 0 := by
      have h := hsq_kc_e he ((p + 1) * α * γ) (p * α * δ + β * γ)
        (p * β * γ + α * δ) ((p + 1) * β * δ)
      rw [hQ] at h; rw [← h]; simp
    have h0 : p * (α * δ - β * γ) ^ 2 = 0 := by
      linear_combination (p * β * γ + α * δ) * c2 - ((p + 1) * β * δ) * c1
    exact mul_ne_zero hp (pow_ne_zero 2 hg) h0
  have hFP : ParityPure F := parityPure_right_of_mul (hsq_polyMA_kernel he _ _ _ _) hF
    (hsq_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hQ0
  have hcd := c_eq_zero_or_d_eq_zero_of_parityPure (by rw [hsq_card_edge he]; omega)
    (hsq_off_edge hae h7) ha0 (α := α) (β := β) (γ := γ) (δ := δ) (by simpa [gdet] using hg) hFP
  obtain ⟨s, hs0⟩ := Function.ne_iff.mp ha0
  have hs0 : a s ≠ 0 := hs0
  have hsU : s ∈ ({e, 7}ᶜ : Finset (Fin 8)) := by
    by_contra h; exact hs0 (hsq_off_edge hae h7 s h)
  have hsub : ({s} : Finset (Fin 8)) ⊆ {e, 7}ᶜ := singleton_subset_iff.mpr hsU
  have hcU := hsq_card_edge he
  have hσ : ∀ hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0, ∑ s, a s = 0 := fun hU ↦ by
    rw [← sum_subset (subset_univ _) fun s _ hs ↦ hsq_off_edge hae h7 s hs]; exact hU
  have s7 : ({7} : Finset (Fin 8)) ⊆ {e, 7} := by simp
  have se : ({e} : Finset (Fin 8)) ⊆ {e, 7} := by simp
  rcases hcd with hc | hd
  · subst hc
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have fs := hsq_fc_c0 (U := {e, 7}ᶜ) a α β δ hsU
    have f0 := hsq_fc_empty ({e, 7}ᶜ : Finset (Fin 8)) a α β 0 δ
    rw [hcU] at fs f0
    have hE : (C ((p + 1) * α * 0) * X e * X 7 + C (p * α * δ + β * 0) * X e +
        C (p * β * 0 + α * δ) * X 7 + C ((p + 1) * β * δ) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent {7}) * F.coeff (Multiaffine.squarefreeExponent {s}) ≠
          0 := by
      rw [hsq_kc_7 he, hFdef, fs]; simp [hα, hδ, hs0]
    have o1 : (p + 1) * β * δ * (a s * (α * δ ^ 5)) = 0 := by
      by_contra hne
      have := hsq_parity_kernel he hF hFv hPP s7 hsub (empty_subset _) hsub hE
        (by rw [hsq_kc_empty he, hFdef, fs]; exact hne)
      simp at this
    have o2 : (p * β * 0 + α * δ) * ((∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) * (β * δ ^ 5)) =
        0 := by
      by_contra hne
      have := hsq_parity_kernel he hF hFv hPP s7 hsub s7 (empty_subset _) hE
        (by rw [hsq_kc_7 he, hFdef, f0]; exact hne)
      simp at this
    by_cases hβ : β = 0
    · subst hβ
      exact Or.inl ⟨rfl, by ring, by ring, cubePull_edgeLin_diag he p hae h7 α δ⟩
    · have hp1 : p + 1 = 0 := by
        have : (p + 1) * (β * δ ^ 6 * α * a s) = 0 := by linear_combination o1
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hδ, hα, hs0])
      have hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0 := by
        have : (∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) * (α * β * δ ^ 6) = 0 := by
          linear_combination o2
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hδ, hα])
      obtain rfl : p = -1 := by linear_combination hp1
      refine Or.inl ⟨rfl, by ring, by rw [hσ hU, mul_zero], ?_⟩
      exact cubePull_edgeLin_exceptional he hae h7 (hσ hU) α β δ
  · subst hd
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have fs := hsq_fc_d0 (U := {e, 7}ᶜ) a α β γ hsU
    have fU := hsq_fc_full ({e, 7}ᶜ : Finset (Fin 8)) a α β γ 0
    rw [hcU] at fs fU
    have hsd : ({e, 7}ᶜ : Finset (Fin 8)) \ {s} ⊆ {e, 7}ᶜ := sdiff_subset
    have hc5 : (({e, 7}ᶜ : Finset (Fin 8)) \ {s}).card = 5 := by
      rw [card_sdiff_of_subset hsub, hcU, card_singleton]
    have hE : (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * 0 + β * γ) * X e +
        C (p * β * γ + α * 0) * X 7 + C ((p + 1) * β * 0) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent {e}) *
          F.coeff (Multiaffine.squarefreeExponent (({e, 7}ᶜ : Finset (Fin 8)) \ {s})) ≠ 0 := by
      rw [hsq_kc_e he, hFdef, fs]; simp [hβ, hγ, hs0]
    have o1 : (p + 1) * α * γ * (a s * (β * γ ^ 5)) = 0 := by
      by_contra hne
      have := hsq_parity_kernel he hF hFv hPP se hsd subset_rfl hsd hE
        (by rw [hsq_kc_e7 he, hFdef, fs]; exact hne)
      rw [hc5, card_pair he, card_singleton] at this
      exact absurd this (by decide)
    have o2 : (p * β * γ + α * 0) * ((∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) * (α * γ ^ 5)) =
        0 := by
      by_contra hne
      have := hsq_parity_kernel he hF hFv hPP se hsd s7 subset_rfl hE
        (by rw [hsq_kc_7 he, hFdef, fU]; exact hne)
      rw [hc5, hcU, card_singleton, card_singleton] at this
      exact absurd this (by decide)
    by_cases hα : α = 0
    · subst hα
      exact Or.inr ⟨rfl, by ring, by ring, cubePull_edgeLin_anti he p hae h7 β γ⟩
    · have hp1 : p + 1 = 0 := by
        have : (p + 1) * (α * γ ^ 6 * β * a s) = 0 := by linear_combination o1
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hγ, hα, hs0])
      have hU : ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s = 0 := by
        have : (∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)), a s) * (p * α * β * γ ^ 6) = 0 := by
          linear_combination o2
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hγ, hα, hp])
      obtain rfl : p = -1 := by linear_combination hp1
      refine Or.inr ⟨rfl, by ring, by rw [hσ hU, mul_zero], ?_⟩
      exact hsq_cubePull_edgeLin_exceptional_anti he hae h7 (hσ hU) α β γ

end EdgeRefined

/-! ## Project-local Mathlib supplement — nonvanishing of pullbacks -/

section NeZero

/-- **Cube pullbacks under invertible data are nonzero** (any field): for `P` multi-affine,
`P ≠ 0` and `gdet g ≠ 0`, `cubePull P (fun _ ↦ g) ≠ 0`. Project-local. -/
theorem cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) : cubePull P (fun _ ↦ g) ≠ 0 := by
  intro h
  have key := cubePull_cubePull hP (fun _ ↦ g) (fun _ ↦ gadj g)
  simp only [gmul_gadj] at key
  rw [cubePull_scalar_all hP (fun _ ↦ gdet g), h] at key
  have hz : cubePull (0 : MvPolynomial (Fin 8) K) (fun _ ↦ gadj g) = 0 := by
    simp [cubePull]
  rw [hz] at key
  have hc : C (∏ _k : Fin 8, gdet g) * P ≠ 0 :=
    mul_ne_zero (by rw [Ne, C_eq_zero]; exact prod_ne_zero_iff.mpr fun _ _ ↦ hg) h0
  exact hc key.symm

/-- **Face pullbacks under invertible data are nonzero** (any field): for `P` multi-affine,
`P ≠ 0`, `vars P ⊆ U` and `gdet g ≠ 0`, `facePull U (fun _ ↦ g) P ≠ 0`. Project-local. -/
theorem facePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
    {U : Finset (Fin 8)} (hPU : P.vars ⊆ U) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    facePull U (fun _ ↦ g) P ≠ 0 := by
  intro h
  apply cubePull_ne_zero hP h0 hg
  rw [cubePull_eq_facePull_mul U _ P fun S hS ↦ hsq_coeff_eq_zero_of_vars hPU hS, h, zero_mul]

end NeZero

/-! ## Project-local Mathlib supplement — face-pairing kernels with linear content -/

section Defs

/-- **The face of the face pairing `i`**: `{1,4,5,7}`, `{2,4,6,7}` or `{3,5,6,7}`. Project-local. -/
def sqFace : Fin 9 → Finset (Fin 8) :=
  ![{1, 4, 5, 7}, {1, 4, 5, 7}, {1, 4, 5, 7}, {2, 4, 6, 7}, {2, 4, 6, 7}, {2, 4, 6, 7},
    {3, 5, 6, 7}, {3, 5, 6, 7}, {3, 5, 6, 7}]

/-- **The relabelling of the face pairings under the reversal** `ρ`:
`(0 6)(1 8)(2 7)(4 5)`. Project-local. -/
def sqPerm : Fin 9 → Fin 9 := ![6, 8, 7, 3, 5, 4, 0, 2, 1]

/-- **The twist sign of the face pairing `i`**: `χ_{u_i} χ₇`. Project-local. -/
def sqSign : Fin 9 → K := ![1, -1, -1, 1, -1, -1, 1, -1, -1]

/-- **Face-pairing cubics with linear content** `homFace l i · ∑_s a_s X_s`. Project-local (Q18). -/
def sqLin (l : K) (i : Fin 9) (a : Fin 8 → K) : MvPolynomial (Fin 8) K :=
  homFace l i * linPoly a

/-- **Face-pairing data**: `l ≠ 0`, `a` vanishes on the face of `i`, `a ≠ 0`. Project-local. -/
def SqLData (l : K) (i : Fin 9) (a : Fin 8 → K) : Prop :=
  l ≠ 0 ∧ (∀ s ∈ sqFace i, a s = 0) ∧ a ≠ 0

/-- **The complementary face pairing** `X_v X_w + l X_u X₇` inside the face of `i`.
Project-local. -/
def homFaceStar (l : K) : Fin 9 → MvPolynomial (Fin 8) K :=
  ![X 4 * X 5 + C l * X 1 * X 7, X 1 * X 5 + C l * X 4 * X 7, X 1 * X 4 + C l * X 5 * X 7,
    X 4 * X 6 + C l * X 2 * X 7, X 2 * X 6 + C l * X 4 * X 7, X 2 * X 4 + C l * X 6 * X 7,
    X 5 * X 6 + C l * X 3 * X 7, X 3 * X 6 + C l * X 5 * X 7, X 3 * X 5 + C l * X 6 * X 7]

/-- **The anti-diagonal face-pairing shape**
`homFaceStar l i · ∑_{s ∉ V_i} a_s ∏_{t ∉ V_i, t ≠ s} X_t` (degree five). Project-local. -/
def antiSq (l : K) (i : Fin 9) (a : Fin 8 → K) : MvPolynomial (Fin 8) K :=
  homFaceStar l i * ∑ s ∈ (sqFace i)ᶜ, C (a s) * ∏ t ∈ (sqFace i)ᶜ.erase s, X t

/-- **The face-pairing orbit**: `l' = l` and `(i', b)` is `(i, t a)`, `(i, t χ a)`,
`(sqPerm i, t (a ∘ ρ))` or `(sqPerm i, t χ (a ∘ ρ))` for some `t ≠ 0`. Project-local. -/
def SQOrbit (l : K) (i : Fin 9) (a : Fin 8 → K) (l' : K) (i' : Fin 9) (b : Fin 8 → K) : Prop :=
  l' = l ∧ ∃ t : K, t ≠ 0 ∧
    ((i' = i ∧ b = fun s ↦ t * a s) ∨
      (i' = i ∧ b = fun s ↦ t * (checkerboard s * a s)) ∨
      (i' = sqPerm i ∧ b = fun s ↦ t * a (Symmetry.gen 2 s)) ∨
      (i' = sqPerm i ∧ b = fun s ↦ t * (checkerboard s * a (Symmetry.gen 2 s))))

end Defs

section Basic

private theorem hsq_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hsq_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hsq_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hsq_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

private theorem hsq_sqPerm_sqPerm (i : Fin 9) : sqPerm (sqPerm i) = i := by
  fin_cases i <;> rfl

private theorem hsq_sqSign_ne_zero (i : Fin 9) : (sqSign i : K) ≠ 0 := by
  fin_cases i <;> simp [sqSign]

/-- **The reversal maps faces to faces**: `s ∈ V_{sqPerm i} ↔ ρ s ∈ V_i`. Project-local. -/
theorem mem_sqFace_sqPerm (i : Fin 9) (s : Fin 8) :
    s ∈ sqFace (sqPerm i) ↔ Symmetry.gen 2 s ∈ sqFace i := by
  revert i s; decide

/-- The complements of the faces, explicitly. -/
private def sqComp : Fin 9 → Finset (Fin 8) :=
  ![{0, 2, 3, 6}, {0, 2, 3, 6}, {0, 2, 3, 6}, {0, 1, 3, 5}, {0, 1, 3, 5}, {0, 1, 3, 5},
    {0, 1, 2, 4}, {0, 1, 2, 4}, {0, 1, 2, 4}]

private theorem hsq_compl (i : Fin 9) : (sqFace i)ᶜ = sqComp i := by revert i; decide

private theorem hsq_X (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem hsq_C (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem hsq_degreeOf_zero {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

private theorem hsq_mul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (union_subset_union hP.2 hQ.2)⟩
  by_cases hv : v ∈ S
  · rw [hsq_degreeOf_zero fun h ↦ disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [hsq_degreeOf_zero fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem hsq_add {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T :=
  ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (union_subset_union hP.2 hQ.2)⟩

/-- A pair-of-pairs quadric `X p X q + l X r X s` with `p ≠ q`, `r ≠ s`. -/
private theorem hsq_quad (l : K) {p q r s : Fin 8} (hpq : p ≠ q) (hrs : r ≠ s) :
    PolyMA (X p * X q + C l * X r * X s : MvPolynomial (Fin 8) K) ∧
      (X p * X q + C l * X r * X s : MvPolynomial (Fin 8) K).vars ⊆ {p, q, r, s} := by
  have hA := hsq_mul (hsq_X (K := K) p) (hsq_X q) (disjoint_singleton.mpr hpq)
  have hB := hsq_mul (hsq_mul (hsq_C l) (hsq_X r) (disjoint_empty_left _)) (hsq_X s)
    (by simpa using hrs)
  refine ⟨(hsq_add hA hB).1, (hsq_add hA hB).2.trans ?_⟩
  intro v hv
  simp only [mem_union, mem_singleton, notMem_empty, false_or, mem_insert] at hv ⊢
  tauto

private theorem hsq_homFace (l : K) (i : Fin 9) :
    PolyMA (homFace l i) ∧ (homFace l i).vars ⊆ sqFace i := by
  fin_cases i
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 1) (q := 7) (r := 4) (s := 5) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 4) (q := 7) (r := 1) (s := 5) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 5) (q := 7) (r := 1) (s := 4) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 2) (q := 7) (r := 4) (s := 6) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 4) (q := 7) (r := 2) (s := 6) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 6) (q := 7) (r := 2) (s := 4) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 3) (q := 7) (r := 5) (s := 6) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 5) (q := 7) (r := 3) (s := 6) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩
  · obtain ⟨h1, h2⟩ := hsq_quad l (p := 6) (q := 7) (r := 3) (s := 5) (by decide) (by decide)
    exact ⟨h1, h2.trans (by decide)⟩

/-- **The face pairing lives on its face**: `vars (homFace l i) ⊆ V_i`. Any field. Project-local. -/
theorem vars_homFace_subset (l : K) (i : Fin 9) : (homFace l i).vars ⊆ sqFace i :=
  (hsq_homFace l i).2

private theorem hsq_polyMA_linPoly (a : Fin 8 → K) : PolyMA (linPoly a) := fun v ↦ by
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  rw [degreeOf_X]; split_ifs <;> omega

private theorem hsq_vars_linPoly {U : Finset (Fin 8)} {a : Fin 8 → K}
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

private theorem hsq_off_face {i : Fin 9} {a : Fin 8 → K} (ha : ∀ s ∈ sqFace i, a s = 0) :
    ∀ s, s ∉ (sqFace i)ᶜ → a s = 0 := fun s hs ↦ ha s (by simpa using hs)

/-- **Face-pairing cubics are multi-affine** (`a` vanishing on `V_i`). Any field. Project-local. -/
theorem polyMA_sqLin (l : K) (i : Fin 9) {a : Fin 8 → K} (ha : ∀ s ∈ sqFace i, a s = 0) :
    PolyMA (sqLin l i a) :=
  polyMA_mul_of_disjoint (hsq_homFace l i).1 (hsq_polyMA_linPoly a) (hsq_homFace l i).2
    (hsq_vars_linPoly (hsq_off_face ha)) disjoint_compl_right

private theorem hsq_rename_homFace (l : K) (i : Fin 9) :
    rename (Symmetry.gen 2) (homFace l i) = homFace l (sqPerm i) := by
  have g1 : Symmetry.gen 2 (1 : Fin 8) = 3 := rfl
  have g2 : Symmetry.gen 2 (2 : Fin 8) = 2 := rfl
  have g3 : Symmetry.gen 2 (3 : Fin 8) = 1 := rfl
  have g4 : Symmetry.gen 2 (4 : Fin 8) = 6 := rfl
  have g5 : Symmetry.gen 2 (5 : Fin 8) = 5 := rfl
  have g6 : Symmetry.gen 2 (6 : Fin 8) = 4 := rfl
  have g7 : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  fin_cases i <;>
    simp [homFace, sqPerm, map_add, map_mul, rename_X, g1, g2, g3, g4, g5, g6, g7] <;>
    ring

/-- **Renaming a face-pairing cubic by the reversal**:
`rename ρ (sqLin l i a) = sqLin l (sqPerm i) (a ∘ ρ)`. Any field. Project-local. -/
theorem rename_sqLin (l : K) (i : Fin 9) (a : Fin 8 → K) :
    rename (Symmetry.gen 2) (sqLin l i a) =
      sqLin l (sqPerm i) fun s ↦ a (Symmetry.gen 2 s) := by
  rw [sqLin, map_mul, hsq_rename_homFace, sqLin]
  congr 1
  simp only [linPoly, map_sum, map_mul, rename_C, rename_X]
  exact Fintype.sum_equiv (Symmetry.gen 2) _ _ fun s ↦ by rw [hsq_rho_rho]

/-- **Face-pairing cubics are sign-homogeneous** (`ε = -1`). Any field. Project-local. -/
theorem signHom_sqLin (l : K) (i : Fin 9) (a : Fin 8 → K) : SignHom (evalP (sqLin l i a)) := by
  refine ⟨-1, fun f ↦ ?_⟩
  fin_cases i <;>
    · simp [evalP, sqLin, homFace, linPoly, Fin.sum_univ_eight]
      ring

/-- **The checkerboard twist of a face-pairing cubic**:
`twist χ (sqLin l i a) = sqLin l i (ε_i χ a)`. Any field. Project-local. -/
theorem twist_sqLin (l : K) (i : Fin 9) (a : Fin 8 → K) :
    twist checkerboard (evalP (sqLin l i a)) =
      evalP (sqLin l i fun s ↦ sqSign i * (checkerboard s * a s)) := by
  funext f
  fin_cases i <;>
    simp [twist, evalP, sqLin, homFace, linPoly, Fin.sum_univ_eight, checkerboard, sqSign] <;>
    ring

private theorem hsq_twist_homFaceStar (l : K) (i : Fin 9) (f : Fin 8 → K) :
    MvPolynomial.eval (fun j ↦ checkerboard j * f j) (homFaceStar l i) =
      sqSign i * MvPolynomial.eval f (homFaceStar l i) := by
  fin_cases i <;> simp [homFaceStar, checkerboard, sqSign] <;> ring

/-- `∏_{t ∉ V_i, t ≠ s} χ_t = χ_s` for `s ∉ V_i`. -/
private theorem hsq_prod_erase_chi (i : Fin 9) {s : Fin 8} (hs : s ∈ (sqFace i)ᶜ) :
    ∏ t ∈ (sqFace i)ᶜ.erase s, (checkerboard t : K) = checkerboard s := by
  have hU : ∏ t ∈ (sqFace i)ᶜ, (checkerboard t : K) = 1 := by
    rw [hsq_compl]
    fin_cases i <;> simp [sqComp, checkerboard]
  have h2 := mul_prod_erase _ (fun t ↦ (checkerboard t : K)) hs
  rw [hU] at h2
  linear_combination (checkerboard s : K) * h2 -
    (∏ t ∈ (sqFace i)ᶜ.erase s, (checkerboard t : K)) * hsq_chi_sq (K := K) s

/-- **The checkerboard twist of the anti-diagonal face-pairing shape**:
`twist χ (antiSq l i a) = antiSq l i (ε_i χ a)`. Any field. Project-local. -/
theorem twist_antiSq (l : K) (i : Fin 9) (a : Fin 8 → K) :
    twist checkerboard (evalP (antiSq l i a)) =
      evalP (antiSq l i fun s ↦ sqSign i * (checkerboard s * a s)) := by
  funext f
  simp only [twist, evalP, antiSq, eval_mul, hsq_twist_homFaceStar, map_sum, eval_C, map_prod,
    eval_X]
  have hsum : ∑ s ∈ (sqFace i)ᶜ, a s * ∏ t ∈ (sqFace i)ᶜ.erase s, (checkerboard t * f t) =
      ∑ s ∈ (sqFace i)ᶜ, checkerboard s * a s * ∏ t ∈ (sqFace i)ᶜ.erase s, f t := by
    refine sum_congr rfl fun s hs ↦ ?_
    rw [prod_mul_distrib, hsq_prod_erase_chi i hs]
    ring
  rw [hsum]
  simp only [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  ring

private theorem hsq_ne_of_orbit {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K} (ha : a ≠ 0)
    (h : SQOrbit l i a l' i' b) : b ≠ 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp ha
  have hs : a s ≠ 0 := hs
  obtain ⟨-, r, hr, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h
  · intro h; exact mul_ne_zero hr hs (congrFun h s)
  · intro h; exact mul_ne_zero hr (mul_ne_zero (hsq_chi_ne_zero s) hs) (congrFun h s)
  · intro h
    have := congrFun h (Symmetry.gen 2 s)
    simp only [hsq_rho_rho, Pi.zero_apply] at this
    exact mul_ne_zero hr hs this
  · intro h
    have := congrFun h (Symmetry.gen 2 s)
    simp only [hsq_rho_rho, Pi.zero_apply] at this
    exact mul_ne_zero hr (mul_ne_zero (hsq_chi_ne_zero _) hs) this

/-- **`SQOrbit` preserves `SqLData`**. Project-local. -/
theorem sqLData_of_sqOrbit {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K} (ha : SqLData l i a)
    (h : SQOrbit l i a l' i' b) : SqLData l' i' b := by
  obtain ⟨hl, hV, ha0⟩ := ha
  refine ⟨h.1 ▸ hl, ?_, hsq_ne_of_orbit ha0 h⟩
  obtain ⟨-, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · intro s hs; simp [hV s hs]
  · intro s hs; simp [hV s hs]
  · intro s hs; simp [hV _ ((mem_sqFace_sqPerm i s).mp hs)]
  · intro s hs; simp [hV _ ((mem_sqFace_sqPerm i s).mp hs)]

/-- **`SQOrbit` is reflexive**. Project-local. -/
theorem sqOrbit_refl (l : K) (i : Fin 9) (a : Fin 8 → K) : SQOrbit l i a l i a :=
  ⟨rfl, 1, one_ne_zero, Or.inl ⟨rfl, by funext s; ring⟩⟩

/-- **`SQOrbit` is closed under nonzero scalars** on the coefficient vector. Project-local. -/
theorem sqOrbit_smul {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K} (h : SQOrbit l i a l' i' b)
    {t : K} (ht : t ≠ 0) : SQOrbit l i a l' i' fun s ↦ t * b s := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, t * r, mul_ne_zero ht hr, Or.inl ⟨rfl, by funext s; ring⟩⟩
  · exact ⟨hl, t * r, mul_ne_zero ht hr, Or.inr (Or.inl ⟨rfl, by funext s; ring⟩)⟩
  · exact ⟨hl, t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inl ⟨rfl, by funext s; ring⟩))⟩
  · exact ⟨hl, t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inr ⟨rfl, by funext s; ring⟩))⟩

/-- **`SQOrbit` is closed under the checkerboard** `b ↦ χ b`. Project-local. -/
theorem sqOrbit_chi {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K} (h : SQOrbit l i a l' i' b) :
    SQOrbit l i a l' i' fun s ↦ checkerboard s * b s := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, r, hr, Or.inr (Or.inl ⟨rfl, by funext s; ring⟩)⟩
  · refine ⟨hl, r, hr, Or.inl ⟨rfl, ?_⟩⟩
    funext s
    linear_combination (r * a s) * hsq_chi_sq (K := K) s
  · exact ⟨hl, r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, by funext s; ring⟩))⟩
  · refine ⟨hl, r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
    funext s
    linear_combination (r * a (Symmetry.gen 2 s)) * hsq_chi_sq (K := K) s

/-- **`SQOrbit` is closed under the reversal** `(i', b) ↦ (sqPerm i', b ∘ ρ)`. Project-local. -/
theorem sqOrbit_rho {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K} (h : SQOrbit l i a l' i' b) :
    SQOrbit l i a l' (sqPerm i') fun s ↦ b (Symmetry.gen 2 s) := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · refine ⟨hl, r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
    funext s; simp only [hsq_chi_rho]
  · refine ⟨hl, r, hr, Or.inl ⟨hsq_sqPerm_sqPerm i, ?_⟩⟩
    funext s; simp only [hsq_rho_rho]
  · refine ⟨hl, r, hr, Or.inr (Or.inl ⟨hsq_sqPerm_sqPerm i, ?_⟩)⟩
    funext s; simp only [hsq_rho_rho, hsq_chi_rho]

end Basic

/-! ## Project-local Mathlib supplement — face-pairing pullbacks -/

section Pull

/-- **The paired slot `u_i`** of the face pairing `i` (`homFace l i = X_{u_i} X₇ + l X_{v_i} X_{w_i}`).
Project-local. -/
def sqU : Fin 9 → Fin 8 := ![1, 4, 5, 2, 4, 6, 3, 5, 6]

/-- **The first slot `v_i`** of the second pair of the face pairing `i`. Project-local. -/
def sqV : Fin 9 → Fin 8 := ![4, 1, 1, 4, 2, 2, 5, 3, 3]

/-- **The second slot `w_i`** of the second pair of the face pairing `i`. Project-local. -/
def sqW : Fin 9 → Fin 8 := ![5, 5, 4, 6, 6, 4, 6, 6, 5]

private theorem hsq_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

private theorem hsq_homFaceStar_uvw (l : K) (i : Fin 9) :
    homFaceStar l i = X (sqV i) * X (sqW i) + C l * X (sqU i) * X 7 := by
  fin_cases i <;> rfl

private theorem hsq_u7 (i : Fin 9) : sqU i ≠ 7 := by revert i; decide
private theorem hsq_vw (i : Fin 9) : sqV i ≠ sqW i := by revert i; decide
private theorem hsq_sub1 (i : Fin 9) : ({sqU i, 7} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide
private theorem hsq_sub2 (i : Fin 9) : ({sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide
private theorem hsq_sd1 (i : Fin 9) :
    sqFace i \ {sqU i, 7} = ({sqV i, sqW i} : Finset (Fin 8)) := by
  revert i; decide
private theorem hsq_sd2 (i : Fin 9) :
    sqFace i \ {sqV i, sqW i} = ({sqU i, 7} : Finset (Fin 8)) := by
  revert i; decide
private theorem hsq_card_compl (i : Fin 9) : (sqFace i)ᶜ.card = 4 := by revert i; decide

private theorem hsq_linPoly_sub {U : Finset (Fin 8)} {a : Fin 8 → K}
    (ha : ∀ s, s ∉ U → a s = 0) : linPoly a = ∑ s ∈ U, C (a s) * X s := by
  rw [linPoly]
  refine (sum_subset (subset_univ _) fun s _ hs ↦ ?_).symm
  rw [ha s hs, map_zero, zero_mul]

private theorem hsq_facePull_add (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (F G : MvPolynomial (Fin 8) K) :
    facePull U μ (F + G) = facePull U μ F + facePull U μ G := by
  simp only [facePull, hsq_coeff_add, map_add, add_mul, sum_add_distrib]

private theorem hsq_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

private theorem hsq_homFace_monomial (l : K) (i : Fin 9) :
    homFace l i = monomial (Multiaffine.squarefreeExponent {sqU i, 7}) 1 +
      monomial (Multiaffine.squarefreeExponent {sqV i, sqW i}) l := by
  rw [hsq_homFace_uvw, ← Multiaffine.prod_X_eq_monomial, prod_pair (hsq_u7 i), mul_assoc,
    ← prod_pair (hsq_vw i), Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

/-- **The face pullback of a face pairing on its face**, any datum. Any field. Project-local. -/
theorem facePull_homFace (l : K) (i : Fin 9) (α β γ δ : K) :
    facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i) =
      (C α * X (sqU i) + C β) * (C α * X 7 + C β) *
          ((C γ * X (sqV i) + C δ) * (C γ * X (sqW i) + C δ)) +
        C l * ((C α * X (sqV i) + C β) * (C α * X (sqW i) + C β)) *
          ((C γ * X (sqU i) + C δ) * (C γ * X 7 + C δ)) := by
  rw [hsq_homFace_monomial, hsq_facePull_add, hsq_facePull_monomial (hsq_sub1 i),
    hsq_facePull_monomial (hsq_sub2 i), hsq_sd1, hsq_sd2, prod_pair (hsq_u7 i),
    prod_pair (hsq_vw i), prod_pair (hsq_vw i), prod_pair (hsq_u7 i), map_one, one_mul]

/-- **Face-pairing pullbacks via face pullbacks**: for `a` vanishing on `V_i`,
`cubePull (sqLin l i a) g = facePull V_i g (homFace l i) · facePull V_iᶜ g L`. Any field.
Project-local. -/
theorem cubePull_sqLin_facePull (l : K) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ sqFace i, a s = 0) (g : K × K × K × K) :
    cubePull (sqLin l i a) (fun _ ↦ g) =
      facePull (sqFace i) (fun _ ↦ g) (homFace l i) *
        facePull (sqFace i)ᶜ (fun _ ↦ g) (linPoly a) := by
  rw [sqLin, cubePull_mul_of_disjoint (hsq_homFace l i).1 (hsq_polyMA_linPoly a)
    (hsq_homFace l i).2 (hsq_vars_linPoly (hsq_off_face ha)) disjoint_compl_right,
    union_compl, compl_univ, prod_empty, mul_one]

/-- **The face pullback of a face pairing at `γ = 0`**:
`δ² (α² q + α β (X_u + X₇ + l X_v + l X_w) + β² (1 + l))`. Any field. Project-local. -/
theorem facePull_homFace_c0 (l : K) (i : Fin 9) (α β δ : K) :
    facePull (sqFace i) (fun _ ↦ (α, β, 0, δ)) (homFace l i) =
      C (δ ^ 2) * (C (α ^ 2) * homFace l i +
        C (α * β) * (X (sqU i) + X 7 + C l * X (sqV i) + C l * X (sqW i)) +
          C (β ^ 2 * (1 + l))) := by
  rw [facePull_homFace, hsq_homFace_uvw]
  simp only [map_zero, zero_mul, zero_add, map_mul, map_pow, map_add, map_one]
  ring

/-- **The face pullback of a face pairing at `δ = 0`**:
`γ² (β² q* + α β E_i + α² (1 + l) X_{V_i})` with
`E_i = X_v X_w (X_u + X₇) + l X_u X₇ (X_v + X_w)`. Any field. Project-local. -/
theorem facePull_homFace_d0 (l : K) (i : Fin 9) (α β γ : K) :
    facePull (sqFace i) (fun _ ↦ (α, β, γ, 0)) (homFace l i) =
      C (γ ^ 2) * (C (β ^ 2) * homFaceStar l i +
        C (α * β) * (X (sqV i) * X (sqW i) * (X (sqU i) + X 7) +
          C l * X (sqU i) * X 7 * (X (sqV i) + X (sqW i))) +
        C (α ^ 2 * (1 + l)) * (X (sqU i) * X (sqV i) * X (sqW i) * X 7)) := by
  rw [facePull_homFace, hsq_homFaceStar_uvw]
  simp only [map_zero, add_zero, map_mul, map_pow, map_add, map_one]
  ring

/-- **Diagonal face-pairing pullback**: for `a` vanishing on `V_i`,
`cubePull (sqLin l i a) (α, 0, 0, δ) = α³ δ⁵ · sqLin l i a`. Any field. Project-local. -/
theorem cubePull_sqLin_diag (l : K) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ sqFace i, a s = 0) (α δ : K) :
    cubePull (sqLin l i a) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 3 * δ ^ 5) * sqLin l i a := by
  rw [cubePull_sqLin_facePull l i ha, facePull_homFace_c0, facePull_linPoly, sqLin,
    hsq_linPoly_sub (hsq_off_face ha)]
  have hpr : ∀ s ∈ (sqFace i)ᶜ,
      ∏ t ∈ (sqFace i)ᶜ.erase s, (C 0 * X t + C δ : MvPolynomial (Fin 8) K) = C δ ^ 3 :=
    fun s hs ↦ by
      simp only [map_zero, zero_mul, zero_add]
      rw [prod_const, card_erase_of_mem hs, hsq_card_compl]
  rw [sum_congr rfl fun s hs ↦ by rw [hpr s hs]]
  simp only [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_add, map_zero, map_pow, mul_zero, zero_mul, add_zero]
  ring

/-- **Anti-diagonal face-pairing pullback**: for `a` vanishing on `V_i`,
`cubePull (sqLin l i a) (0, β, γ, 0) = β³ γ⁵ · antiSq l i a`. Any field. Project-local. -/
theorem cubePull_sqLin_anti (l : K) (i : Fin 9) {a : Fin 8 → K}
    (ha : ∀ s ∈ sqFace i, a s = 0) (β γ : K) :
    cubePull (sqLin l i a) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 3 * γ ^ 5) * antiSq l i a := by
  rw [cubePull_sqLin_facePull l i ha, facePull_homFace_d0, facePull_linPoly, antiSq]
  have hpr : ∀ s ∈ (sqFace i)ᶜ,
      ∏ t ∈ (sqFace i)ᶜ.erase s, (C γ * X t + C 0 : MvPolynomial (Fin 8) K) =
        C γ ^ 3 * ∏ t ∈ (sqFace i)ᶜ.erase s, X t := fun s hs ↦ by
    simp only [map_zero, add_zero]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hs, hsq_card_compl]
  rw [sum_congr rfl fun s hs ↦ by rw [hpr s hs]]
  simp only [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_zero, map_pow, zero_mul, add_zero, zero_add, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  ring

end Pull

/-! ## Project-local Mathlib supplement — sign-homogeneous face-pairing pullbacks -/

section Shapes

private theorem hsq_prod_split {V S : Finset (Fin 8)} (hS : S ⊆ V)
    (f g : Fin 8 → MvPolynomial (Fin 8) K) :
    (∏ k ∈ S, f k) * ∏ k ∈ V \ S, g k = ∏ k ∈ V, if k ∈ S then f k else g k := by
  rw [← prod_sdiff hS, mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_sdiff.mp hk).2]
  · exact prod_congr rfl fun k hk ↦ by simp [hk]

private theorem hsq_coeff_homFace (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    (homFace l i).coeff (Multiaffine.squarefreeExponent S) =
      (if ({sqU i, 7} : Finset (Fin 8)) = S then 1 else 0) +
        (if ({sqV i, sqW i} : Finset (Fin 8)) = S then l else 0) := by
  rw [hsq_homFace_monomial, hsq_coeff_add, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

/-- Squarefree coefficients of the face pullback of a face pairing. -/
private theorem hsq_coeff_facePull_homFace (l : K) (i : Fin 9) (α β γ δ : K)
    {W : Finset (Fin 8)} (hW : W ⊆ sqFace i) :
    (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
        (Multiaffine.squarefreeExponent W) =
      (∏ k ∈ W, if k ∈ ({sqU i, 7} : Finset (Fin 8)) then α else γ) *
          (∏ k ∈ sqFace i \ W, if k ∈ ({sqU i, 7} : Finset (Fin 8)) then β else δ) +
        l * ((∏ k ∈ W, if k ∈ ({sqV i, sqW i} : Finset (Fin 8)) then α else γ) *
          (∏ k ∈ sqFace i \ W, if k ∈ ({sqV i, sqW i} : Finset (Fin 8)) then β else δ)) := by
  have key : ∀ S ∈ (sqFace i).powerset,
      (C ((homFace l i).coeff (Multiaffine.squarefreeExponent S)) *
          (∏ k ∈ S, (C α * X k + C β)) *
          ∏ k ∈ sqFace i \ S, (C γ * X k + C δ) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent W) =
        (homFace l i).coeff (Multiaffine.squarefreeExponent S) *
          ((∏ k ∈ W, if k ∈ S then α else γ) * ∏ k ∈ sqFace i \ W, if k ∈ S then β else δ) := by
    intro S hS
    rw [mul_assoc, coeff_C_mul, hsq_prod_split (mem_powerset.mp hS)]
    have e : ∀ k, (if k ∈ S then C α * X k + C β else C γ * X k + C δ :
        MvPolynomial (Fin 8) K) =
          C (if k ∈ S then α else γ) * X k + C (if k ∈ S then β else δ) := fun k ↦ by
      split_ifs <;> rfl
    simp only [e]
    rw [hsq_coeff_prod_affine, ite_eq_left_of_eq_true _ _ (eq_true hW)]
  rw [facePull, coeff_sum, sum_congr rfl key]
  simp only [hsq_coeff_homFace, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
  rw [sum_ite_eq, sum_ite_eq]
  simp only [mem_powerset, hsq_sub1 i, hsq_sub2 i, ↓reduceIte]

private theorem hsq_sd7 (i : Fin 9) :
    sqFace i \ {7} = ({sqU i, sqV i, sqW i} : Finset (Fin 8)) := by revert i; decide
private theorem hsq_sduvw (i : Fin 9) :
    sqFace i \ {sqU i, sqV i, sqW i} = ({7} : Finset (Fin 8)) := by revert i; decide
private theorem hsq_mem_facts (i : Fin 9) :
    sqU i ∉ ({sqV i, sqW i} : Finset (Fin 8)) ∧ (7 : Fin 8) ∉ ({sqV i, sqW i} : Finset (Fin 8)) ∧
      sqV i ∉ ({sqU i, 7} : Finset (Fin 8)) ∧ sqW i ∉ ({sqU i, 7} : Finset (Fin 8)) ∧
      sqU i ∉ ({sqV i, sqW i} : Finset (Fin 8)) ∧ sqU i ≠ sqV i ∧ sqU i ≠ sqW i ∧
      sqV i ≠ 7 ∧ sqW i ≠ 7 := by
  revert i; decide
private theorem hsq_sub7 (i : Fin 9) : ({7} : Finset (Fin 8)) ⊆ sqFace i := by revert i; decide
private theorem hsq_subuvw (i : Fin 9) :
    ({sqU i, sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i := by revert i; decide
private theorem hsq_card_uvw (i : Fin 9) :
    ({sqU i, sqV i, sqW i} : Finset (Fin 8)).card = 3 := by revert i; decide

private theorem hsq_pair_ne (i : Fin 9) :
    ({sqV i, sqW i} : Finset (Fin 8)) ≠ {sqU i, 7} := by revert i; decide

private theorem hsq_homFace_ne_zero (l : K) (i : Fin 9) : homFace l i ≠ 0 := by
  intro h
  have := hsq_coeff_homFace l i {sqU i, 7}
  rw [h] at this
  simp [hsq_pair_ne i] at this

private theorem hsq_linPoly_ne_zero {a : Fin 8 → K} (ha : a ≠ 0) : linPoly a ≠ 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp ha
  intro h
  exact hs (by rw [← coeff_linPoly a s, h]; simp)

/-- **Sign-homogeneous face-pairing pullbacks** (characteristic zero): for `SqLData l i a`,
`gdet (α, β, γ, δ) ≠ 0`, `κ ≠ 0` and `κ · cubePull (sqLin l i a) (α, β, γ, δ)` sign-homogeneous,
either `γ = β = 0` and the pullback is `α³ δ⁵ · sqLin l i a`, or `δ = α = 0` and it is
`β³ γ⁵ · antiSq l i a`. Project-local. -/
theorem signHom_pull_sqLin [CharZero K] {l : K} {i : Fin 9} {a : Fin 8 → K}
    (hd : SqLData l i a) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (sqLin l i a) (fun _ ↦ (α, β, γ, δ))))) :
    (γ = 0 ∧ β = 0 ∧
        cubePull (sqLin l i a) (fun _ ↦ (α, β, γ, δ)) = C (α ^ 3 * δ ^ 5) * sqLin l i a) ∨
      (δ = 0 ∧ α = 0 ∧
        cubePull (sqLin l i a) (fun _ ↦ (α, β, γ, δ)) = C (β ^ 3 * γ ^ 5) * antiSq l i a) := by
  obtain ⟨-, hV, ha0⟩ := hd
  have hMA : PolyMA (C κ * cubePull (sqLin l i a) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  rw [cubePull_sqLin_facePull l i hV] at hPP
  set A := facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i) with hAdef
  set B := facePull (sqFace i)ᶜ (fun _ ↦ (α, β, γ, δ)) (linPoly a) with hBdef
  have hA : PolyMA A := polyMA_facePull _ _ _
  have hB : PolyMA B := polyMA_facePull _ _ _
  have hAv : A.vars ⊆ sqFace i := vars_facePull_subset _ _ _
  have hBv : B.vars ⊆ (sqFace i)ᶜ := vars_facePull_subset _ _ _
  have hA0 : A ≠ 0 := facePull_ne_zero (hsq_homFace l i).1 (hsq_homFace_ne_zero l i)
    (hsq_homFace l i).2 hg
  have hB0 : B ≠ 0 := facePull_ne_zero (hsq_polyMA_linPoly a) (hsq_linPoly_ne_zero ha0)
    (hsq_vars_linPoly (hsq_off_face hV)) hg
  have hBP : ParityPure B :=
    parityPure_right_of_mul hA hB hAv hBv disjoint_compl_right hPP hA0
  have hAP : ParityPure A :=
    parityPure_left_of_mul hA hB hAv hBv disjoint_compl_right hPP hB0
  have hcd := c_eq_zero_or_d_eq_zero_of_parityPure (by rw [hsq_card_compl]; omega)
    (hsq_off_face hV) ha0 hg hBP
  simp only [gdet] at hg
  obtain ⟨m1, m2, m3, m4, -, n1, n2, n3, n4⟩ := hsq_mem_facts i
  have hu7 := hsq_u7 i
  have hvw := hsq_vw i
  have mu : sqU i ∈ ({sqU i, 7} : Finset (Fin 8)) := mem_insert_self _ _
  have m7 : (7 : Fin 8) ∈ ({sqU i, 7} : Finset (Fin 8)) := by simp
  have mv : sqV i ∈ ({sqV i, sqW i} : Finset (Fin 8)) := mem_insert_self _ _
  have mw : sqW i ∈ ({sqV i, sqW i} : Finset (Fin 8)) := by simp
  rcases hcd with hc | hd
  · subst hc
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have c2 := hsq_coeff_facePull_homFace l i α β 0 δ (hsq_sub1 i)
    have c1 := hsq_coeff_facePull_homFace l i α β 0 δ (hsq_sub7 i)
    rw [hsq_sd1] at c2
    rw [hsq_sd7] at c1
    simp [prod_insert, n1, n2, n3, n4, hu7, hvw, n1.symm, n2.symm, n3.symm, n4.symm, hu7.symm,
      hvw.symm] at c1 c2
    have hβ : β = 0 := by
      by_contra hβ
      have := hAP {sqU i, 7} {7} (by rw [← hAdef] at c2; rw [c2]; simp [hα, hδ])
        (by rw [← hAdef] at c1; rw [c1]; simp [hα, hβ, hδ])
      rw [card_pair hu7, card_singleton] at this
      exact absurd this (by decide)
    subst hβ
    exact Or.inl ⟨rfl, rfl, cubePull_sqLin_diag l i hV α δ⟩
  · subst hd
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have c2 := hsq_coeff_facePull_homFace l i α β γ 0 (hsq_sub2 i)
    have c3 := hsq_coeff_facePull_homFace l i α β γ 0 (hsq_subuvw i)
    rw [hsq_sd2] at c2
    rw [hsq_sduvw] at c3
    simp [prod_insert, n1, n2, n3, n4, hu7, hvw, n1.symm, n2.symm, n3.symm, n4.symm, hu7.symm,
      hvw.symm] at c2 c3
    have hα : α = 0 := by
      by_contra hα
      have := hAP {sqV i, sqW i} {sqU i, sqV i, sqW i}
        (by rw [← hAdef] at c2; rw [c2]; simp [hβ, hγ])
        (by rw [← hAdef] at c3; rw [c3]; simp [hα, hβ, hγ])
      rw [card_pair hvw, hsq_card_uvw] at this
      exact absurd this (by decide)
    subst hα
    exact Or.inr ⟨rfl, rfl, cubePull_sqLin_anti l i hV β γ⟩

end Shapes

/-! ## Project-local Mathlib supplement — the twist-closed face-pairing family -/

section Closed

/-- **The face-pairing family** of `(l, i, a)`: the face-pairing cubics of the data in
`SQOrbit l i a`. Project-local. -/
def sqFamily (l : K) (i : Fin 9) (a : Fin 8 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ l' i' b, SQOrbit l i a l' i' b ∧ R = sqLin l' i' b

/-- **Members of the face-pairing family are multi-affine** (for `SqLData l i a`). Project-local. -/
theorem polyMA_of_sqFamily {l : K} {i : Fin 9} {a : Fin 8 → K} (hd : SqLData l i a)
    (R : MvPolynomial (Fin 8) K) (hR : sqFamily l i a R) : PolyMA R := by
  obtain ⟨l', i', b, hb, rfl⟩ := hR
  exact polyMA_sqLin l' i' (sqLData_of_sqOrbit hd hb).2.1

private theorem hsq_twist_C_sqLin (c l : K) (i : Fin 9) (b : Fin 8 → K) :
    twist checkerboard (evalP (C c * sqLin l i b)) =
      evalP (C c * sqLin l i fun s ↦ sqSign i * (checkerboard s * b s)) := by
  funext f
  have h := congrFun (twist_sqLin l i b) f
  simp only [twist, evalP, eval_mul, eval_C] at h ⊢
  rw [h]

private theorem hsq_twist_C_antiSq (c l : K) (i : Fin 9) (b : Fin 8 → K) :
    twist checkerboard (evalP (C c * antiSq l i b)) =
      evalP (C c * antiSq l i fun s ↦ sqSign i * (checkerboard s * b s)) := by
  funext f
  have h := congrFun (twist_antiSq l i b) f
  simp only [twist, evalP, eval_mul, eval_C] at h ⊢
  rw [h]

private theorem hsq_cond {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K}
    (hb : SQOrbit l i a l' i' b) (ε : Bool) :
    ∃ i'' b', SQOrbit l i a l' i'' b' ∧
      cond ε (rename (Symmetry.gen 2) (sqLin l' i' b)) (sqLin l' i' b) = sqLin l' i'' b' := by
  cases ε
  · exact ⟨i', b, hb, rfl⟩
  · exact ⟨_, _, sqOrbit_rho hb, rename_sqLin l' i' b⟩

/-- **The face-pairing family is twist-closed** (characteristic zero, `SqLData l i a`).
Project-local. -/
theorem twistClosed_sqFamily [CharZero K] {l : K} {i : Fin 9} {a : Fin 8 → K}
    (hd : SqLData l i a) : TwistClosed (sqFamily l i a) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨l', i', b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨i'', b', hb', hsrc⟩ := hsq_cond hb ε
  rw [hsrc] at hsign ht
  have hL := sqLData_of_sqOrbit hd hb'
  have horb : SQOrbit l i a l' i'' fun s ↦ sqSign i'' * (checkerboard s * b' s) :=
    sqOrbit_smul (sqOrbit_chi hb') (hsq_sqSign_ne_zero i'')
  have hV'' := (sqLData_of_sqOrbit hd horb).2.1
  refine ⟨_, ⟨l', i'', _, horb, rfl⟩, ?_⟩
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_sqLin hL hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 3 * δ ^ 5 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hsq_twist_C_sqLin] at ht
    refine ⟨κ * (α ^ 3 * δ ^ 5), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_sqLin l' i'' hV'')]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · subst h1 h2
    simp only [gdet, zero_mul, zero_sub, ne_eq, neg_eq_zero] at hg
    have hc : β ^ 3 * γ ^ 5 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hsq_twist_C_antiSq] at ht
    refine ⟨κ * (β ^ 3 * γ ^ 5), mul_ne_zero hκ hc, false, (0, 1, 1, 0), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_sqLin_anti l' i'' hV'' 1 1]
    simp only [one_pow, mul_one, map_one, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end Closed

/-! ## Face-pairing cubics with linear content modulo the declared relation -/

section Iff

private theorem hsq_sqSign_sq (i : Fin 9) : (sqSign i : K) * sqSign i = 1 := by
  fin_cases i <;> simp [sqSign]

private theorem hsq_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hsq_sqLin_smul (l t : K) (i : Fin 9) (b : Fin 8 → K) :
    sqLin l i (fun s ↦ t * b s) = C t * sqLin l i b := by
  simp only [sqLin, linPoly, C_mul, mul_sum]
  exact sum_congr rfl fun s _ ↦ by ring

private theorem hsq_step_smul (l : K) (i : Fin 9) {b : Fin 8 → K}
    (hb : ∀ s ∈ sqFace i, b s = 0) {t : K} (ht : t ≠ 0) :
    U0DeclEquiv (evalP (sqLin l i b)) (evalP (sqLin l i fun s ↦ t * b s)) := by
  rw [hsq_sqLin_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_sqLin l i hb),
    multiAffine_evalP (hsq_polyMA_C_mul (polyMA_sqLin l i hb) t), Or.inl ⟨t, ht, ?_⟩⟩
  funext f
  simp [evalP]

private theorem hsq_rho_face {i : Fin 9} {b : Fin 8 → K} (hb : ∀ s ∈ sqFace i, b s = 0) :
    ∀ s ∈ sqFace (sqPerm i), (fun s ↦ b (Symmetry.gen 2 s)) s = 0 := fun s hs ↦
  hb _ ((mem_sqFace_sqPerm i s).mp hs)

private theorem hsq_twist_face {i : Fin 9} {b : Fin 8 → K} (hb : ∀ s ∈ sqFace i, b s = 0) :
    ∀ s ∈ sqFace i, (fun s ↦ sqSign i * (checkerboard s * b s)) s = 0 := fun s hs ↦ by
  simp [hb s hs]

private theorem hsq_step_rho (l : K) (i : Fin 9) {b : Fin 8 → K}
    (hb : ∀ s ∈ sqFace i, b s = 0) :
    U0DeclEquiv (evalP (sqLin l i b))
      (evalP (sqLin l (sqPerm i) fun s ↦ b (Symmetry.gen 2 s))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_sqLin l i hb),
    multiAffine_evalP (polyMA_sqLin l (sqPerm i) (hsq_rho_face hb)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_sqLin])))⟩

private theorem hsq_step_twist (l : K) (i : Fin 9) {b : Fin 8 → K}
    (hb : ∀ s ∈ sqFace i, b s = 0) :
    U0DeclEquiv (evalP (sqLin l i b))
      (evalP (sqLin l i fun s ↦ sqSign i * (checkerboard s * b s))) := by
  obtain ⟨ε, hε⟩ := signHom_sqLin l i b
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_sqLin l i hb),
    multiAffine_evalP (polyMA_sqLin l i (hsq_twist_face hb)),
    Or.inr (Or.inr (Or.inr ⟨(twist_sqLin l i b).symm, ?_⟩))⟩
  -- the sign of a face-pairing cubic is `-1`
  refine ⟨-1, by norm_num, fun f ↦ ?_⟩
  fin_cases i <;>
    simp [evalP, sqLin, homFace, linPoly, Fin.sum_univ_eight] <;> ring

/-- The squarefree exponent of a singleton. -/
private theorem hsq_sqExp_singleton (k : Fin 8) :
    Multiaffine.squarefreeExponent ({k} : Finset (Fin 8)) = Finsupp.single k 1 := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases h : v = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Squarefree coefficients of a linear form. -/
private theorem hsq_coeff_linPoly (a : Fin 8 → K) (S : Finset (Fin 8)) :
    (linPoly a).coeff (Multiaffine.squarefreeExponent S) =
      ∑ s, if ({s} : Finset (Fin 8)) = S then a s else 0 := by
  rw [linPoly, coeff_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [X, C_mul_monomial, mul_one, ← hsq_sqExp_singleton, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hsq_coeff_linPoly_single (b : Fin 8 → K) (s : Fin 8) :
    (linPoly b).coeff (Multiaffine.squarefreeExponent {s}) = b s := by
  rw [hsq_coeff_linPoly, sum_eq_single s]
  · simp
  · intro t _ ht
    have : ({t} : Finset (Fin 8)) ≠ {s} := fun h ↦ ht (singleton_injective h)
    simp [this]
  · simp

/-- Squarefree coefficients of a face-pairing cubic split along the face. -/
private theorem hsq_coeff_sqLin (l : K) (i : Fin 9) {b : Fin 8 → K}
    (hb : ∀ s ∈ sqFace i, b s = 0) (S : Finset (Fin 8)) :
    (sqLin l i b).coeff (Multiaffine.squarefreeExponent S) =
      (homFace l i).coeff (Multiaffine.squarefreeExponent (S ∩ sqFace i)) *
        (linPoly b).coeff (Multiaffine.squarefreeExponent (S ∩ (sqFace i)ᶜ)) := by
  rw [sqLin, coeff_mul_of_disjoint (hsq_homFace l i).1 (hsq_polyMA_linPoly b) (hsq_homFace l i).2
    (hsq_vars_linPoly (hsq_off_face hb)) disjoint_compl_right, union_compl,
    ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _))]

private theorem hsq_set_u7s :
    ∀ (i : Fin 9) (s : Fin 8), s ∉ sqFace i →
      ({sqU i, 7, s} : Finset (Fin 8)) ∩ sqFace i = {sqU i, 7} ∧
        ({sqU i, 7, s} : Finset (Fin 8)) ∩ (sqFace i)ᶜ = {s} := by decide

private theorem hsq_set_vws :
    ∀ (i : Fin 9) (s : Fin 8), s ∉ sqFace i →
      ({sqV i, sqW i, s} : Finset (Fin 8)) ∩ sqFace i = {sqV i, sqW i} ∧
        ({sqV i, sqW i, s} : Finset (Fin 8)) ∩ (sqFace i)ᶜ = {s} := by decide

private theorem hsq_set_no1 :
    ∀ (i i3 : Fin 9) (s : Fin 8),
      ({sqU i, 7, s} : Finset (Fin 8)) ∩ sqFace i3 ≠ {sqV i3, sqW i3} := by decide

private theorem hsq_set_no2 :
    ∀ (i i3 : Fin 9) (s : Fin 8), s ∉ sqFace i →
      ({sqV i, sqW i, s} : Finset (Fin 8)) ∩ sqFace i3 ≠ {sqU i3, 7} := by decide

private theorem hsq_set_label :
    ∀ (i i3 : Fin 9) (s : Fin 8), s ∉ sqFace i →
      ({sqU i, 7, s} : Finset (Fin 8)) ∩ sqFace i3 = {sqU i3, 7} →
      ({sqV i, sqW i, s} : Finset (Fin 8)) ∩ sqFace i3 = {sqV i3, sqW i3} → i = i3 := by
  decide

private theorem hsq_coeff_u7s (l : K) (i : Fin 9) {b : Fin 8 → K}
    (hb : ∀ s ∈ sqFace i, b s = 0) {s : Fin 8} (hs : s ∉ sqFace i) :
    (sqLin l i b).coeff (Multiaffine.squarefreeExponent {sqU i, 7, s}) = b s := by
  obtain ⟨e1, e2⟩ := hsq_set_u7s i s hs
  rw [hsq_coeff_sqLin l i hb, e1, e2, hsq_coeff_linPoly_single, hsq_coeff_homFace]
  simp [hsq_pair_ne i]

private theorem hsq_coeff_vws (l : K) (i : Fin 9) {b : Fin 8 → K}
    (hb : ∀ s ∈ sqFace i, b s = 0) {s : Fin 8} (hs : s ∉ sqFace i) :
    (sqLin l i b).coeff (Multiaffine.squarefreeExponent {sqV i, sqW i, s}) = l * b s := by
  obtain ⟨e1, e2⟩ := hsq_set_vws i s hs
  rw [hsq_coeff_sqLin l i hb, e1, e2, hsq_coeff_linPoly_single, hsq_coeff_homFace]
  simp [(hsq_pair_ne i).symm]

/-- A nonzero coefficient of a face-pairing cubic meets the face in one of the two pairs. -/
private theorem hsq_coeff_ne (l : K) (i : Fin 9) {b : Fin 8 → K}
    (hb : ∀ s ∈ sqFace i, b s = 0) {S : Finset (Fin 8)}
    (h : (sqLin l i b).coeff (Multiaffine.squarefreeExponent S) ≠ 0) :
    S ∩ sqFace i = {sqU i, 7} ∨ S ∩ sqFace i = {sqV i, sqW i} := by
  rw [hsq_coeff_sqLin l i hb, hsq_coeff_homFace] at h
  by_contra hc
  push Not at hc
  apply h
  simp [Ne.symm hc.1, Ne.symm hc.2]

private theorem hsq_eval_two_sqLin (l : K) (i : Fin 9) (b f : Fin 8 → K) :
    eval (fun k ↦ 2 * f k) (sqLin l i b) = 8 * eval f (sqLin l i b) := by
  have hL : ∑ k, b k * (2 * f k) = 2 * ∑ k, b k * f k := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  simp only [sqLin, hsq_homFace_uvw, linPoly, eval_mul, eval_add, eval_X, eval_C, map_sum, hL]
  ring

private theorem hsq_eval_two_antiSq (l : K) (i : Fin 9) (b f : Fin 8 → K) :
    eval (fun k ↦ 2 * f k) (antiSq l i b) = 32 * eval f (antiSq l i b) := by
  have hS : ∑ s ∈ (sqFace i)ᶜ, b s * ∏ t ∈ (sqFace i)ᶜ.erase s, (2 * f t) =
      8 * ∑ s ∈ (sqFace i)ᶜ, b s * ∏ t ∈ (sqFace i)ᶜ.erase s, f t := by
    rw [mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hs, hsq_card_compl]
    ring
  simp only [antiSq, hsq_homFaceStar_uvw, eval_mul, eval_add, eval_X, eval_C, map_sum,
    map_prod, hS]
  ring

/-- **Face-pairing cubics with linear content modulo the declared relation** (characteristic
zero): for `SqLData l i a` and `SqLData l' i' b`, `homFace l i · L_a` and `homFace l' i' · L_b`
are declared-equivalent iff `(l', i', b)` lies in `SQOrbit l i a`. In particular `l` and the
kernel label up to `sqPerm` are invariants. Project-local; one kind of the reducible list (face
pairing × nonzero linear content off its face), not a classification of reducible forms, not a
BHCC statement. -/
theorem u0DeclEquiv_sqLin_iff [CharZero K] {l l' : K} {i i' : Fin 9} {a b : Fin 8 → K}
    (hd : SqLData l i a) (hd' : SqLData l' i' b) :
    U0DeclEquiv (evalP (sqLin l i a)) (evalP (sqLin l' i' b)) ↔ SQOrbit l i a l' i' b := by
  constructor
  · intro h
    obtain ⟨R, ⟨l2, i2, b2, hb2, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_sqFamily hd)
      (twistClosed_sqFamily hd) ⟨l, i, a, sqOrbit_refl l i a, rfl⟩ h
    obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
    obtain ⟨i3, b3, hb3, hsrc⟩ := hsq_cond hb2 ε
    rw [hsrc] at hE
    have hL3 := sqLData_of_sqOrbit hd hb3
    have hsign : SignHom (evalP (C κ * cubePull (sqLin l2 i3 b3) (fun _ ↦ g))) :=
      hE ▸ signHom_sqLin l' i' b
    obtain ⟨hl', hbV, hb0⟩ := hd'
    have hb3V := hL3.2.1
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hb0
    have hs : b s ≠ 0 := hs
    have hsV : s ∉ sqFace i' := fun h ↦ hs (hbV s h)
    obtain ⟨α, β, γ, δ⟩ := g
    rcases signHom_pull_sqLin hL3 hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
    · rw [heq, ← mul_assoc, ← C_mul] at hE
      subst h1 h2
      simp only [gdet, mul_zero, sub_zero] at hg
      set t := κ * (α ^ 3 * δ ^ 5) with ht_def
      have ht : t ≠ 0 := mul_ne_zero hκ (by
        simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg])
      have hcoef : ∀ S : Finset (Fin 8),
          (sqLin l' i' b).coeff (Multiaffine.squarefreeExponent S) =
            t * (sqLin l2 i3 b3).coeff (Multiaffine.squarefreeExponent S) := fun S ↦ by
        rw [hE, coeff_C_mul]
      have e1 := hcoef {sqU i', 7, s}
      have e2 := hcoef {sqV i', sqW i', s}
      rw [hsq_coeff_u7s l' i' hbV hsV] at e1
      rw [hsq_coeff_vws l' i' hbV hsV] at e2
      have n1 : (sqLin l2 i3 b3).coeff
          (Multiaffine.squarefreeExponent {sqU i', 7, s}) ≠ 0 := fun h0 ↦ hs (by
        rw [e1, h0, mul_zero])
      have n2 : (sqLin l2 i3 b3).coeff
          (Multiaffine.squarefreeExponent {sqV i', sqW i', s}) ≠ 0 := fun h0 ↦
        mul_ne_zero hl' hs (by rw [e2, h0, mul_zero])
      have c1 := (hsq_coeff_ne l2 i3 hb3V n1).resolve_right (hsq_set_no1 i' i3 s)
      have c2 := (hsq_coeff_ne l2 i3 hb3V n2).resolve_left (hsq_set_no2 i' i3 s hsV)
      obtain rfl := hsq_set_label i' i3 s hsV c1 c2
      have hbb : b = fun k ↦ t * b3 k := by
        funext k
        by_cases hk : k ∈ sqFace i'
        · rw [hbV k hk, hb3V k hk, mul_zero]
        · have ek := hcoef {sqU i', 7, k}
          rwa [hsq_coeff_u7s l' i' hbV hk, hsq_coeff_u7s l2 i' hb3V hk] at ek
      rw [hsq_coeff_vws l2 i' hb3V hsV] at e2
      have hll : l' = l2 := by
        have hb3s : b s = t * b3 s := congrFun hbb s
        have : (l' - l2) * b s = 0 := by rw [hb3s] at e2 ⊢; linear_combination e2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs)
      rw [hll, hbb]
      exact sqOrbit_smul hb3 ht
    · exfalso
      rw [heq, ← mul_assoc, ← C_mul] at hE
      set c := κ * (β ^ 3 * γ ^ 5)
      have hz : ∀ f : Fin 8 → K, eval f (sqLin l' i' b) = 0 := fun f ↦ by
        have h1 := congrArg (MvPolynomial.eval (fun k ↦ 2 * f k)) hE
        have h0 := congrArg (MvPolynomial.eval f) hE
        rw [hsq_eval_two_sqLin, eval_mul, hsq_eval_two_antiSq, eval_C] at h1
        rw [eval_mul, eval_C] at h0
        have : (24 : K) * eval f (sqLin l' i' b) = 0 := by
          linear_combination (-1 : K) * h1 + 32 * h0
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have h0 : sqLin l' i' b = 0 := MvPolynomial.funext fun f ↦ by rw [hz f, map_zero]
      exact mul_ne_zero (hsq_homFace_ne_zero l' i') (hsq_linPoly_ne_zero hb0) h0
  · obtain ⟨-, hV, -⟩ := hd
    rintro ⟨hl, t, ht, ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ <;> subst l' i'
    · exact hsq_step_smul l i hV ht
    · have eq : (fun s ↦ t * (checkerboard s * a s)) =
          fun s ↦ (t * sqSign i) * (fun s ↦ sqSign i * (checkerboard s * a s)) s := by
        funext s
        linear_combination (-(t * (checkerboard s * a s))) * hsq_sqSign_sq (K := K) i
      rw [eq]
      exact Relation.EqvGen.trans _ _ _ (hsq_step_twist l i hV)
        (hsq_step_smul l i (hsq_twist_face hV) (mul_ne_zero ht (hsq_sqSign_ne_zero i)))
    · exact Relation.EqvGen.trans _ _ _ (hsq_step_rho l i hV)
        (hsq_step_smul l (sqPerm i) (hsq_rho_face hV) ht)
    · have eq : (fun s ↦ t * (checkerboard s * a (Symmetry.gen 2 s))) =
          fun s ↦ (t * sqSign (sqPerm i)) *
            (fun s ↦ sqSign (sqPerm i) *
              (checkerboard s * (fun s ↦ a (Symmetry.gen 2 s)) s)) s := by
        funext s
        linear_combination (-(t * (checkerboard s * a (Symmetry.gen 2 s)))) *
          hsq_sqSign_sq (K := K) (sqPerm i)
      rw [eq]
      exact Relation.EqvGen.trans _ _ _ (hsq_step_rho l i hV)
        (Relation.EqvGen.trans _ _ _ (hsq_step_twist l (sqPerm i) (hsq_rho_face hV))
          (hsq_step_smul l (sqPerm i) (hsq_twist_face (hsq_rho_face hV))
            (mul_ne_zero ht (hsq_sqSign_ne_zero _))))

end Iff

end

end IntegrableSystems.CubeType.HomRedSqPull
