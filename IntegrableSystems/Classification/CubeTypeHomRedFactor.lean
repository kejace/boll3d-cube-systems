module

public import IntegrableSystems.Classification.CubeTypeU0DeclParams

/-!
# Cube pullbacks of products on disjoint slots and free slots

Blueprint chapter `Classification_CubeTypeHomRedFactor` (queue Q18 infrastructure).

* `facePull`, `polyMA_facePull`, `vars_facePull_subset`: face pullbacks on a slot set `U`.
* `cubePull_eq_facePull_mul` (F1): restriction of a cube pullback to the coefficient support.
* `coeff_mul_of_disjoint`, `polyMA_mul_of_disjoint`: products of multi-affine factors on disjoint
  slots.
* `cubePull_mul_of_disjoint` (F2), `cubePull_mul_cubePull` (F3): the pullback acts factorwise.
* `FreeSlot`, `freeSlot_cubePull`, `freeSlot_rename`, `freeSlot_cubePull_iff`: free slots are
  preserved by invertible pullbacks and moved by renamings.

Scope: infrastructure only (face pullbacks, factorwise pullback identities, free slots). No
classification statement, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedFactor

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — face pullbacks -/

section FacePull

/-- **Face pullback** on the slots `U`: the cube pullback formula restricted to subsets of `U`.
Project-local infrastructure (not a classification). -/
def facePull (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) (F : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K :=
  ∑ S ∈ U.powerset, C (F.coeff (Multiaffine.squarefreeExponent S)) *
    (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) * ∏ k ∈ U \ S, (C (μ k).2.2.1 * X k + C (μ k).2.2.2)

private theorem hrf_degreeOf_affine (v k : Fin 8) (a b : K) :
    (C a * X k + C b : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v a).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hrf_degreeOf_prod_le (v : Fin 8) (T : Finset (Fin 8))
    (g : Fin 8 → MvPolynomial (Fin 8) K) (hg : ∀ k, (g k).degreeOf v ≤ if k = v then 1 else 0) :
    (∏ k ∈ T, g k).degreeOf v ≤ if v ∈ T then 1 else 0 := by
  refine (degreeOf_prod_le v T g).trans ?_
  refine (sum_le_sum fun k _ ↦ hg k).trans ?_
  rw [sum_ite_eq']

/-- Degree bound of a face pullback: at most one on `U`, zero off `U`. -/
private theorem hrf_degreeOf_facePull (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (F : MvPolynomial (Fin 8) K) (v : Fin 8) :
    (facePull U μ F).degreeOf v ≤ if v ∈ U then 1 else 0 := by
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S hS ↦ ?_)
  have hSU : S ⊆ U := mem_powerset.mp hS
  refine (degreeOf_mul_le v _ _).trans ?_
  have h1 := (degreeOf_C_mul_le (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) v
    (F.coeff (Multiaffine.squarefreeExponent S))).trans
    (hrf_degreeOf_prod_le v S _ fun k ↦ hrf_degreeOf_affine v k _ _)
  have h2 := hrf_degreeOf_prod_le v (U \ S) _ fun k ↦
    hrf_degreeOf_affine v k (μ k).2.2.1 (μ k).2.2.2
  by_cases hv : v ∈ U
  · by_cases hvS : v ∈ S
    · simp only [hv, hvS, mem_sdiff, not_true_eq_false, and_false, ↓reduceIte] at h1 h2 ⊢
      omega
    · simp only [hv, hvS, mem_sdiff, not_false_eq_true, and_self, ↓reduceIte] at h1 h2 ⊢
      omega
  · have hvS : v ∉ S := fun h ↦ hv (hSU h)
    simp only [hv, hvS, mem_sdiff, false_and, ↓reduceIte] at h1 h2 ⊢
    omega

/-- **Face pullbacks are multi-affine**. Project-local infrastructure. -/
theorem polyMA_facePull (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (F : MvPolynomial (Fin 8) K) : PolyMA (facePull U μ F) := fun v ↦
  (hrf_degreeOf_facePull U μ F v).trans (by split_ifs <;> omega)

/-- **Face pullbacks live on their slots**: `vars (facePull U μ F) ⊆ U`. Project-local. -/
theorem vars_facePull_subset (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (F : MvPolynomial (Fin 8) K) : (facePull U μ F).vars ⊆ U := by
  intro v hv
  by_contra hvU
  have h := hrf_degreeOf_facePull U μ F v
  simp only [hvU, ↓reduceIte] at h
  obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) d hd
  exact (Finsupp.mem_support_iff.mp hvd) (Nat.le_zero.mp this)

end FacePull

/-! ## Project-local Mathlib supplement — (F1) restriction to the support -/

section F1

/-- **(F1)** If the squarefree coefficients of `F` vanish off `U`, the cube pullback is the face
pullback on `U` times the `w X + z` factors off `U`. Project-local infrastructure. -/
theorem cubePull_eq_facePull_mul (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (F : MvPolynomial (Fin 8) K)
    (hF : ∀ S : Finset (Fin 8), ¬ S ⊆ U → F.coeff (Multiaffine.squarefreeExponent S) = 0) :
    cubePull F μ = facePull U μ F * ∏ k ∈ Uᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [cubePull, facePull, sum_mul, ← sum_subset (subset_univ U.powerset)]
  · refine sum_congr rfl fun S hS ↦ ?_
    have hSU : S ⊆ U := mem_powerset.mp hS
    have hc : Sᶜ = (U \ S) ∪ Uᶜ := by
      ext k
      simp only [mem_compl, mem_union, mem_sdiff]
      constructor
      · intro hk; by_cases hkU : k ∈ U
        · exact Or.inl ⟨hkU, hk⟩
        · exact Or.inr hkU
      · rintro (⟨_, hk⟩ | hk)
        · exact hk
        · exact fun h ↦ hk (hSU h)
    have hd : Disjoint (U \ S) Uᶜ := disjoint_left.mpr fun k hk hk' ↦
      (mem_compl.mp hk') (mem_sdiff.mp hk).1
    rw [hc, prod_union hd]
    ring
  · intro S _ hS
    rw [hF S (fun h ↦ hS (mem_powerset.mpr h))]
    simp

end F1

/-! ## Project-local Mathlib supplement — products on disjoint slots -/

section CoeffMul

/-- A squarefree coefficient at a support leaving `U` vanishes when `vars A ⊆ U`. -/
private theorem hrf_coeff_eq_zero_of_vars {A : MvPolynomial (Fin 8) K} {U : Finset (Fin 8)}
    (hAU : A.vars ⊆ U) {S : Finset (Fin 8)} (hS : ¬ S ⊆ U) :
    A.coeff (Multiaffine.squarefreeExponent S) = 0 := by
  by_contra h
  obtain ⟨k, hkS, hkU⟩ := not_subset.mp hS
  apply hkU
  apply hAU
  refine (mem_vars_iff_mem_support k).mpr ⟨_, mem_support_iff.mpr h, ?_⟩
  rw [Multiaffine.squarefreeExponent_support]
  exact hkS

/-- A multi-affine polynomial with `vars A ⊆ U` is the sum of its squarefree terms on `U`. -/
private theorem hrf_eq_sum_powerset {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    {U : Finset (Fin 8)} (hAU : A.vars ⊆ U) :
    A = ∑ S ∈ U.powerset,
      monomial (Multiaffine.squarefreeExponent S) (A.coeff (Multiaffine.squarefreeExponent S)) := by
  conv_lhs => rw [← Multiaffine.polynomial_recover A hA, Multiaffine.polynomial_eq_sum_monomial]
  symm
  refine sum_subset (subset_univ _) fun S _ hS ↦ ?_
  have h : A.coeff (Multiaffine.squarefreeExponent S) = 0 :=
    hrf_coeff_eq_zero_of_vars hAU fun h ↦ hS (mem_powerset.mpr h)
  simp only [h, monomial_zero]

/-- Squarefree exponents add on disjoint supports. -/
private theorem hrf_sqExp_union {S T : Finset (Fin 8)} (h : Disjoint S T) :
    Multiaffine.squarefreeExponent S + Multiaffine.squarefreeExponent T =
      Multiaffine.squarefreeExponent (S ∪ T) := by
  ext k
  simp only [Finsupp.add_apply, Multiaffine.squarefreeExponent_apply, mem_union]
  by_cases hS : k ∈ S
  · have hT : k ∉ T := disjoint_left.mp h hS
    simp [hS, hT]
  · by_cases hT : k ∈ T <;> simp [hS, hT]

/-- The union of subsets of disjoint `U`, `V` determines its two parts. -/
private theorem hrf_union_eq_iff {U V S S' T' : Finset (Fin 8)} (hUV : Disjoint U V)
    (hS' : S' ⊆ U) (hT' : T' ⊆ V) :
    S' ∪ T' = S ↔ (S ⊆ U ∪ V ∧ S' = S ∩ U ∧ T' = S ∩ V) := by
  constructor
  · rintro rfl
    refine ⟨union_subset_union hS' hT', ?_, ?_⟩
    · ext k
      simp only [mem_inter, mem_union]
      constructor
      · intro hk; exact ⟨Or.inl hk, hS' hk⟩
      · rintro ⟨hk | hk, hkU⟩
        · exact hk
        · exact absurd (hT' hk) (disjoint_left.mp hUV hkU)
    · ext k
      simp only [mem_inter, mem_union]
      constructor
      · intro hk; exact ⟨Or.inr hk, hT' hk⟩
      · rintro ⟨hk | hk, hkV⟩
        · exact absurd hkV (disjoint_left.mp hUV (hS' hk))
        · exact hk
  · rintro ⟨hS, rfl, rfl⟩
    rw [← inter_union_distrib_left, inter_eq_left.mpr hS]

/-- **Coefficients of a product on disjoint slots**: for multi-affine `A`, `B` with
`vars A ⊆ U`, `vars B ⊆ V`, `U ∩ V = ∅`, the squarefree coefficient of `A * B` at `S` is
`A_{S ∩ U} B_{S ∩ V}` when `S ⊆ U ∪ V` and `0` otherwise. Project-local infrastructure. -/
theorem coeff_mul_of_disjoint {A B : MvPolynomial (Fin 8) K} {U V : Finset (Fin 8)}
    (hA : PolyMA A) (hB : PolyMA B) (hAU : A.vars ⊆ U) (hBV : B.vars ⊆ V) (hUV : Disjoint U V)
    (S : Finset (Fin 8)) :
    (A * B).coeff (Multiaffine.squarefreeExponent S) =
      if S ⊆ U ∪ V then
        A.coeff (Multiaffine.squarefreeExponent (S ∩ U)) *
          B.coeff (Multiaffine.squarefreeExponent (S ∩ V))
      else 0 := by
  conv_lhs => rw [hrf_eq_sum_powerset hA hAU, hrf_eq_sum_powerset hB hBV, sum_mul_sum, coeff_sum]
  have hterm : ∀ S' ∈ U.powerset, ∀ T' ∈ V.powerset,
      (monomial (Multiaffine.squarefreeExponent S') (A.coeff (Multiaffine.squarefreeExponent S')) *
        monomial (Multiaffine.squarefreeExponent T')
          (B.coeff (Multiaffine.squarefreeExponent T'))).coeff (Multiaffine.squarefreeExponent S) =
      if S ⊆ U ∪ V then
        (if T' = S ∩ V then (if S' = S ∩ U then
          A.coeff (Multiaffine.squarefreeExponent S') *
            B.coeff (Multiaffine.squarefreeExponent T') else 0) else 0)
      else 0 := by
    intro S' hS' T' hT'
    have hS'U := mem_powerset.mp hS'
    have hT'V := mem_powerset.mp hT'
    have hd : Disjoint S' T' := disjoint_of_subset_left hS'U (disjoint_of_subset_right hT'V hUV)
    rw [monomial_mul_monomial, coeff_monomial, hrf_sqExp_union hd]
    simp only [Multiaffine.squarefreeExponent_injective.eq_iff, hrf_union_eq_iff hUV hS'U hT'V]
    by_cases h1 : S ⊆ U ∪ V <;> by_cases h2 : S' = S ∩ U <;> by_cases h3 : T' = S ∩ V <;>
      simp [h1, h2, h3]
  rw [sum_congr rfl fun S' hS' ↦ (coeff_sum _ _ _).trans
    (sum_congr rfl fun T' hT' ↦ hterm S' hS' T' hT')]
  by_cases h1 : S ⊆ U ∪ V
  · simp [h1, sum_ite_eq', inter_subset_right]
  · simp [h1]

/-- **Products on disjoint slots are multi-affine**. Project-local infrastructure. -/
theorem polyMA_mul_of_disjoint {A B : MvPolynomial (Fin 8) K} {U V : Finset (Fin 8)}
    (hA : PolyMA A) (hB : PolyMA B) (hAU : A.vars ⊆ U) (hBV : B.vars ⊆ V)
    (hUV : Disjoint U V) : PolyMA (A * B) := by
  intro v
  refine (degreeOf_mul_le v A B).trans ?_
  have h0 : ∀ (P : MvPolynomial (Fin 8) K), v ∉ P.vars → P.degreeOf v = 0 := fun P hv ↦
    Nat.le_zero.mp (degreeOf_le_iff.mpr fun d hd ↦ by
      rw [mem_support_notMem_vars_zero hd hv])
  by_cases hvU : v ∈ U
  · have := h0 B fun h ↦ disjoint_left.mp hUV hvU (hBV h)
    have := hA v
    omega
  · have := h0 A fun h ↦ hvU (hAU h)
    have := hB v
    omega

end CoeffMul

/-! ## Project-local Mathlib supplement — (F2), (F3) pullbacks of products -/

section F2

/-- Face pullback of a product on disjoint slots is the product of the face pullbacks. -/
private theorem hrf_facePull_mul {A B : MvPolynomial (Fin 8) K} {U V : Finset (Fin 8)}
    (hA : PolyMA A) (hB : PolyMA B) (hAU : A.vars ⊆ U) (hBV : B.vars ⊆ V) (hUV : Disjoint U V)
    (μ : Fin 8 → K × K × K × K) :
    facePull (U ∪ V) μ (A * B) = facePull U μ A * facePull V μ B := by
  rw [facePull, facePull, facePull, sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun S ↦ (S ∩ U, S ∩ V)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S', T'⟩ h
    simp only [mem_product, mem_powerset] at h ⊢
    exact union_subset_union h.1 h.2
  · intro S h
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · rintro ⟨S', T'⟩ h
    simp only [mem_product, mem_powerset] at h
    obtain ⟨_, h1, h2⟩ := (hrf_union_eq_iff (S := S' ∪ T') hUV h.1 h.2).mp rfl
    simp only [← h1, ← h2]
  · intro S h
    exact (hrf_union_eq_iff hUV inter_subset_right inter_subset_right).mpr
      ⟨mem_powerset.mp h, rfl, rfl⟩
  · rintro ⟨S', T'⟩ h
    simp only [mem_product, mem_powerset] at h
    obtain ⟨hS'U, hT'V⟩ := h
    obtain ⟨hsub, h1, h2⟩ := (hrf_union_eq_iff (S := S' ∪ T') hUV hS'U hT'V).mp rfl
    have hd : Disjoint S' T' := disjoint_of_subset_left hS'U (disjoint_of_subset_right hT'V hUV)
    have hd2 : Disjoint (U \ S') (V \ T') :=
      disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hUV)
    have hc : (U ∪ V) \ (S' ∪ T') = (U \ S') ∪ (V \ T') := by
      ext k
      have hk1 : k ∈ U → k ∉ V := fun h ↦ disjoint_left.mp hUV h
      have hk2 : k ∈ S' → k ∈ U := fun h ↦ hS'U h
      have hk3 : k ∈ T' → k ∈ V := fun h ↦ hT'V h
      simp only [mem_sdiff, mem_union]
      tauto
    simp only
    rw [coeff_mul_of_disjoint hA hB hAU hBV hUV]
    simp only [hsub, ↓reduceIte]
    rw [← h1, ← h2, hc, prod_union hd,
      prod_union hd2, map_mul]
    ring

/-- **(F2) The pullback of a product on disjoint slots**:
`cubePull (A B) μ = facePull U μ A · facePull V μ B · ∏_{k ∉ U ∪ V} (w_k X_k + z_k)`.
Project-local infrastructure (not a classification). -/
theorem cubePull_mul_of_disjoint {A B : MvPolynomial (Fin 8) K} {U V : Finset (Fin 8)}
    (hA : PolyMA A) (hB : PolyMA B) (hAU : A.vars ⊆ U) (hBV : B.vars ⊆ V) (hUV : Disjoint U V)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (A * B) μ = facePull U μ A * facePull V μ B *
      ∏ k ∈ (U ∪ V)ᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [cubePull_eq_facePull_mul (U ∪ V) μ (A * B) fun S hS ↦ by
      rw [coeff_mul_of_disjoint hA hB hAU hBV hUV]; simp [hS],
    hrf_facePull_mul hA hB hAU hBV hUV]

/-- **(F3) Division-free form**:
`cubePull A μ · cubePull B μ = cubePull (A B) μ · ∏_k (w_k X_k + z_k)`.
Project-local infrastructure (not a classification). -/
theorem cubePull_mul_cubePull {A B : MvPolynomial (Fin 8) K} {U V : Finset (Fin 8)}
    (hA : PolyMA A) (hB : PolyMA B) (hAU : A.vars ⊆ U) (hBV : B.vars ⊆ V) (hUV : Disjoint U V)
    (μ : Fin 8 → K × K × K × K) :
    cubePull A μ * cubePull B μ =
      cubePull (A * B) μ * ∏ k, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  set g : Fin 8 → MvPolynomial (Fin 8) K := fun k ↦ C (μ k).2.2.1 * X k + C (μ k).2.2.2
  rw [cubePull_eq_facePull_mul U μ A fun S hS ↦ hrf_coeff_eq_zero_of_vars hAU hS,
    cubePull_eq_facePull_mul V μ B fun S hS ↦ hrf_coeff_eq_zero_of_vars hBV hS,
    cubePull_mul_of_disjoint hA hB hAU hBV hUV]
  have hU : Uᶜ = V ∪ (U ∪ V)ᶜ := by
    ext k
    have : k ∈ U → k ∉ V := fun h ↦ disjoint_left.mp hUV h
    simp only [mem_compl, mem_union]
    tauto
  have hV : Vᶜ = U ∪ (U ∪ V)ᶜ := by
    ext k
    have : k ∈ U → k ∉ V := fun h ↦ disjoint_left.mp hUV h
    simp only [mem_compl, mem_union]
    tauto
  have hdU : Disjoint V (U ∪ V)ᶜ := disjoint_left.mpr fun k hk hk' ↦
    (mem_compl.mp hk') (mem_union_right _ hk)
  have hdV : Disjoint U (U ∪ V)ᶜ := disjoint_left.mpr fun k hk hk' ↦
    (mem_compl.mp hk') (mem_union_left _ hk)
  have hall : ∏ k, g k = (∏ k ∈ U, g k) * (∏ k ∈ V, g k) * ∏ k ∈ (U ∪ V)ᶜ, g k := by
    rw [← prod_union hUV, ← prod_mul_prod_compl (U ∪ V)]
  rw [hU, hV, prod_union hdU, prod_union hdV, hall]
  ring

end F2

/-! ## Project-local Mathlib supplement — free slots -/

section Free

/-- **Free slot**: `P = (c X_k + d) · P₀` with `(c, d) ≠ 0` and `X_k` absent from `P₀`.
Project-local infrastructure (not a classification). -/
def FreeSlot (k : Fin 8) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (c d : K) (P₀ : MvPolynomial (Fin 8) K), (c ≠ 0 ∨ d ≠ 0) ∧ k ∉ P₀.vars ∧
    P = (C c * X k + C d) * P₀

/-- Variables lie in `U` when the degree vanishes off `U`. -/
private theorem hrf_vars_subset_of_degreeOf {P : MvPolynomial (Fin 8) K} {U : Finset (Fin 8)}
    (h : ∀ v, v ∉ U → P.degreeOf v = 0) : P.vars ⊆ U := by
  intro v hv
  by_contra hvU
  obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp (Nat.le_of_eq (h v hvU))) d hd
  exact (Finsupp.mem_support_iff.mp hvd) (Nat.le_zero.mp this)

private theorem hrf_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem hrf_sqExp_singleton (k : Fin 8) :
    Multiaffine.squarefreeExponent ({k} : Finset (Fin 8)) = Finsupp.single k 1 := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases h : v = k
  · simp [h]
  · simp [h, Ne.symm h]

private theorem hrf_coeff_affine_one (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff (Finsupp.single k 1) = c := by
  have hne : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [MvPolynomial.coeff_C, hne]

private theorem hrf_coeff_affine_zero (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff 0 = d := by
  simp [MvPolynomial.coeff_C]

/-- The face pullback on one slot of an affine factor. -/
private theorem hrf_facePull_affine (k : Fin 8) (c d : K) (μ : Fin 8 → K × K × K × K) :
    facePull {k} μ (C c * X k + C d) =
      C (c * (μ k).1 + d * (μ k).2.2.1) * X k + C (c * (μ k).2.1 + d * (μ k).2.2.2) := by
  have hpow : ({k} : Finset (Fin 8)).powerset = {∅, {k}} := Finset.val_inj.mp rfl
  rw [facePull, hpow, sum_insert (by simp), sum_singleton, hrf_sqExp_empty,
    hrf_sqExp_singleton, hrf_coeff_affine_one, hrf_coeff_affine_zero, sdiff_empty, sdiff_self]
  simp only [bot_eq_empty, prod_empty, prod_singleton, mul_one, map_add, map_mul]
  ring

/-- **Pullbacks preserve free slots**: if `P` is multi-affine, `gdet (μ k) ≠ 0` and `k` is free
for `P`, then `k` is free for `cubePull P μ`. Project-local infrastructure. -/
theorem freeSlot_cubePull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {μ : Fin 8 → K × K × K × K} {k : Fin 8} (hμ : gdet (μ k) ≠ 0) (hfree : FreeSlot k P) :
    FreeSlot k (cubePull P μ) := by
  obtain ⟨c, d, P₀, hcd, hk, rfl⟩ := hfree
  by_cases hP₀ : P₀ = 0
  · subst hP₀
    refine ⟨1, 0, 0, Or.inl one_ne_zero, by simp, ?_⟩
    simp [cubePull]
  have hL : (C c * X k + C d : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h
    have h1 := hrf_coeff_affine_one k c d
    have h0 := hrf_coeff_affine_zero k c d
    rw [h] at h1 h0
    simp only [AddMonoidAlgebra.coeff_zero] at h1 h0
    rcases hcd with hc | hd
    · exact hc h1.symm
    · exact hd h0.symm
  have hLMA : PolyMA (C c * X k + C d : MvPolynomial (Fin 8) K) := fun v ↦
    (hrf_degreeOf_affine v k c d).trans (by split_ifs <;> omega)
  have hP₀MA : PolyMA P₀ := fun v ↦ by
    have := hP v
    rw [degreeOf_mul_eq hL hP₀] at this
    omega
  have hLvars : (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} :=
    hrf_vars_subset_of_degreeOf fun v hv ↦ by
      have := hrf_degreeOf_affine v k c d
      have hkv : ¬ k = v := fun h ↦ hv (mem_singleton.mpr h.symm)
      simp only [hkv, ↓reduceIte] at this
      omega
  have hP₀vars : P₀.vars ⊆ {k}ᶜ := fun v hv ↦
    mem_compl.mpr fun h ↦ hk (mem_singleton.mp h ▸ hv)
  rw [cubePull_mul_of_disjoint hLMA hP₀MA hLvars hP₀vars disjoint_compl_right μ, union_compl,
    compl_univ, prod_empty, mul_one, hrf_facePull_affine]
  refine ⟨_, _, _, ?_, fun h ↦ (mem_compl.mp (vars_facePull_subset _ μ P₀ h)) (mem_singleton_self k),
    rfl⟩
  by_contra hcon
  have h1 : c * (μ k).1 + d * (μ k).2.2.1 = 0 := by
    by_contra h; exact hcon (Or.inl h)
  have h2 : c * (μ k).2.1 + d * (μ k).2.2.2 = 0 := by
    by_contra h; exact hcon (Or.inr h)
  have hg : gdet (μ k) = (μ k).1 * (μ k).2.2.2 - (μ k).2.1 * (μ k).2.2.1 := rfl
  have hc : c * gdet (μ k) = 0 := by
    rw [hg]; linear_combination (μ k).2.2.2 * h1 - (μ k).2.2.1 * h2
  have hd : d * gdet (μ k) = 0 := by
    rw [hg]; linear_combination (μ k).1 * h2 - (μ k).2.1 * h1
  rcases hcd with hc0 | hd0
  · exact hc0 ((mul_eq_zero.mp hc).resolve_right hμ)
  · exact hd0 ((mul_eq_zero.mp hd).resolve_right hμ)

/-- **Renaming moves free slots**: `k` free for `P` gives `σ k` free for `rename σ P`.
Project-local infrastructure. -/
theorem freeSlot_rename (σ : Equiv.Perm (Fin 8)) {k : Fin 8} {P : MvPolynomial (Fin 8) K}
    (hfree : FreeSlot k P) : FreeSlot (σ k) (rename σ P) := by
  obtain ⟨c, d, P₀, hcd, hk, rfl⟩ := hfree
  refine ⟨c, d, rename σ P₀, hcd, fun h ↦ ?_, ?_⟩
  · obtain ⟨j, hj, hjk⟩ := mem_image.mp (vars_rename σ P₀ h)
    exact hk (σ.injective hjk ▸ hj)
  · simp [map_mul, rename_X]

/-- A nonzero scalar factor can be absorbed: `k` free for `C κ * P` gives `k` free for `P`. -/
private theorem hrf_freeSlot_of_C_mul {k : Fin 8} {P : MvPolynomial (Fin 8) K} {κ : K}
    (hκ : κ ≠ 0) (h : FreeSlot k (C κ * P)) : FreeSlot k P := by
  obtain ⟨c, d, P₀, hcd, hk, hP⟩ := h
  refine ⟨c, d, C κ⁻¹ * P₀, hcd, by rwa [vars_C_mul _ (inv_ne_zero hκ)], ?_⟩
  calc P = C κ⁻¹ * (C κ * P) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
    _ = (C c * X k + C d) * (C κ⁻¹ * P₀) := by rw [hP]; ring

/-- **Free slots modulo invertible pullbacks**: for multi-affine `P` and all slot determinants
nonzero, `k` is free for `cubePull P μ` iff it is free for `P`. Project-local infrastructure. -/
theorem freeSlot_cubePull_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {μ : Fin 8 → K × K × K × K} (hμ : ∀ j, gdet (μ j) ≠ 0) (k : Fin 8) :
    FreeSlot k (cubePull P μ) ↔ FreeSlot k P := by
  constructor
  · intro h
    have h2 := freeSlot_cubePull (polyMA_cubePull P μ) (μ := fun j ↦ gadj (μ j))
      (by rw [gdet_gadj]; exact hμ k) h
    rw [cubePull_cubePull hP] at h2
    simp only [gmul_gadj] at h2
    rw [cubePull_scalar_all hP (fun j ↦ gdet (μ j))] at h2
    exact hrf_freeSlot_of_C_mul (prod_ne_zero_iff.mpr fun j _ ↦ hμ j) h2
  · exact freeSlot_cubePull hP (hμ k)

end Free

end

end IntegrableSystems.CubeType.HomRedFactor
