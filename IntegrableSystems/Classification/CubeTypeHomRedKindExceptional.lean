module

public import IntegrableSystems.Classification.CubeTypeHomRedSqStab
public import IntegrableSystems.Classification.CubeTypeHomRedEdgeCubExc

/-!
# Any-degree rigidity for exceptional homogeneous kinds

Project-local inputs for Q18 assembly: the target homogeneous degree is arbitrary.
These lemmas do not assert exceptional-family closure, coverage, or classification.
Blueprint: `Classification_CubeTypeHomRedKindExceptional`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedKindExceptional

open Function Finset MvPolynomial
open HomRedFactor (facePull cubePull_mul_of_disjoint)
open HomRedSqPull (sqFace sqU sqV sqW vars_homFace_subset)
open HomRedQuadPull (quadPoly)
open HomRedSqQuad (sqQuad SqQData vars_quadPoly_subset_compl sqQuad_ne_zero polyMA_sqQuad)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — arbitrary-degree face splitting -/

/-- Local copy of `HomRedSqStab.hss_polyMA_add` for the face-factor expansion. -/
private theorem hkx_polyMA_add {P Q : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hQ : PolyMA Q) : PolyMA (P + Q) :=
  fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP v) (hQ v))

/-- Local copy of `HomRedSqStab.hss_polyMA_sum` for the quadratic content. -/
private theorem hkx_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) :=
  fun v ↦ (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

/-- Local copy of `HomRedSqStab.hss_polyMA_C_mul` for both factors. -/
private theorem hkx_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

/-- Local copy of `HomRedSqStab.hss_polyMA_XX`, using the public monomial API. -/
private theorem hkx_polyMA_XX {s t : Fin 8} (hst : s ≠ t) :
    PolyMA (X s * X t : MvPolynomial (Fin 8) K) := by
  have := HomRedDecl.polyMA_mono (K := K) {s, t}
  rwa [HomRedDecl.mono, prod_pair hst] at this

/-- Local copy of `HomRedSqStab.hss_polyMA_homFace`, with its finite-slot facts inlined. -/
private theorem hkx_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  have hface : homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
    fin_cases i <;> rfl
  have hu : sqU i ≠ 7 := (by decide : ∀ j : Fin 9, sqU j ≠ 7) i
  have hvw : sqV i ≠ sqW i := (by decide : ∀ j : Fin 9, sqV j ≠ sqW j) i
  rw [hface, mul_assoc]
  exact hkx_polyMA_add (hkx_polyMA_XX hu) (hkx_polyMA_C_mul (hkx_polyMA_XX hvw) l)

/-- Local copy of `HomRedSqStab.hss_polyMA_quadPoly` for disjoint-factor pullback. -/
private theorem hkx_polyMA_quadPoly (q : Fin 8 → Fin 8 → K) : PolyMA (quadPoly q) := by
  refine hkx_polyMA_sum _ _ fun s _ ↦ hkx_polyMA_sum _ _ fun t _ ↦ ?_
  split_ifs with h
  · exact hkx_polyMA_C_mul (hkx_polyMA_XX h.ne) _
  · intro v; simp

/-- Local copy of `HomRedSqStab.hss_cubePull_parMu_ne_zero`, by adjugate inversion. -/
private theorem hkx_cubePull_parMu_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : P ≠ 0) {A B : K × K × K × K} (hA : gdet A ≠ 0) (hB : gdet B ≠ 0) :
    cubePull P (parMu A B) ≠ 0 := by
  intro h
  have key := cubePull_cubePull hP (parMu A B) (parMu (gadj A) (gadj B))
  have hμ : (fun k ↦ gmul (parMu A B k) (parMu (gadj A) (gadj B) k)) =
      fun k ↦ (gdet (parMu A B k), 0, 0, gdet (parMu A B k)) := by
    funext k; fin_cases k <;> simp [parMu, gmul_gadj]
  rw [hμ, cubePull_scalar_all hP (fun k ↦ gdet (parMu A B k)), h] at key
  have hz : cubePull (0 : MvPolynomial (Fin 8) K) (parMu (gadj A) (gadj B)) = 0 := by
    simp [cubePull]
  rw [hz] at key
  have hd : (∏ k, gdet (parMu A B k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ by fin_cases k <;> simpa [parMu]
  exact mul_ne_zero (by rwa [Ne, C_eq_zero]) h0 key.symm

/-- Project-local any-degree version of the square/quadratic face-factor splitting theorem. -/
theorem isHomogeneous_facePull_of_cubePull_sqQuad_any_degree {l κ : K} {i : Fin 9}
    {q : Fin 8 → Fin 8 → K} {A B : K × K × K × K} {m : ℕ}
    (hd : SqQData l i q) (hκ : κ ≠ 0) (hA : gdet A ≠ 0) (hB : gdet B ≠ 0)
    (hh : (C κ * cubePull (sqQuad l i q) (parMu A B)).IsHomogeneous m) :
    (facePull (sqFace i) (parMu A B) (homFace l i)).IsHomogeneous 2 := by
  have hU := hd.2.2.2.1
  set F := facePull (sqFace i) (parMu A B) (homFace l i)
  set G := facePull (sqFace i)ᶜ (parMu A B) (quadPoly q)
  have hcube : cubePull (sqQuad l i q) (parMu A B) = F * G := by
    rw [sqQuad, cubePull_mul_of_disjoint (hkx_polyMA_homFace l i) (hkx_polyMA_quadPoly q)
      (vars_homFace_subset l i) (vars_quadPoly_subset_compl hU) disjoint_compl_right,
      union_compl, compl_univ, prod_empty, mul_one]
  have hne : F * G ≠ 0 := by
    rw [← hcube]
    exact hkx_cubePull_parMu_ne_zero (polyMA_sqQuad l i hU) (sqQuad_ne_zero hd) hA hB
  have hFG : (F * G).IsHomogeneous m := by
    rw [hcube] at hh
    intro d hd
    apply hh
    rw [coeff_C_mul]
    exact mul_ne_zero hκ hd
  obtain ⟨hF0, hG0⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨a, b, -, hF, -⟩ := isHomogeneous_of_mul hF0 hG0 hFG
  have ha := HomRedSqStab.isHomogeneous_two_of_facePull_homFace hd.1 hA hB hF
  rwa [ha] at hF

#print axioms isHomogeneous_facePull_of_cubePull_sqQuad_any_degree

/-! ## Project-local Mathlib supplement — arbitrary-degree exceptional diagonal rigidity -/

open HomRedVertexCub (cubSets cubPoly CubData)
open HomRedEdgeCubExc (excQ excQ_eq excQ_ne_zero)

/-- Local copy of `HomRedEdgeCubExc.hex_ne7` for the three permitted edges. -/
private theorem hkx_ne7 {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

/-- Local copy of `HomRedEdgeCubExc.hex_sqExp_empty` for the kernel constant coefficient. -/
private theorem hkx_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

/-- Local copy of `HomRedEdgeCubExc.hex_coeff_add` avoiding the deprecated coefficient API. -/
private theorem hkx_coeff_add (P Q : MvPolynomial (Fin 8) K) (d : Fin 8 →₀ ℕ) :
    (P + Q).coeff d = P.coeff d + Q.coeff d := by simp

/-- Local copy of `HomRedEdgeCubExc.hex_coeff_kernel`, expanding the four squarefree terms. -/
private theorem hkx_coeff_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K)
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
    rw [hkx_sqExp_empty]; rfl
  rw [mul_assoc, hXX, hX e, hX 7, hC k0, C_mul_monomial, C_mul_monomial, C_mul_monomial,
    mul_one, mul_one, mul_one, hkx_coeff_add, hkx_coeff_add, hkx_coeff_add, coeff_monomial,
    coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

/-- Local copy of `HomRedEdgeCubExc.hex_kc_empty` for the constant term. -/
private theorem hkx_kc_empty {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent ∅) = k0 := by
  rw [hkx_coeff_kernel he]; simp

/-- Local copy of `HomRedEdgeCubExc.hex_kc_7` for the top-slot linear term. -/
private theorem hkx_kc_7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {7}) = k7 := by
  rw [hkx_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {7} := fun h ↦ by
    have : e ∈ ({7} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this)
  have h2 : ({e} : Finset (Fin 8)) ≠ {7} := fun h ↦ he (singleton_injective h)
  simp [h1, h2]

/-- Local copy of `HomRedEdgeCubExc.hex_kc_e7` for the quadratic kernel term. -/
private theorem hkx_kc_e7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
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
  rw [hkx_coeff_kernel he]
  simp [h1, h2, h3]

/-- Local copy of `HomRedEdgeCubExc.hex_degree_sqExp` for homogeneous coefficient comparison. -/
private theorem hkx_degree_sqExp (U : Finset (Fin 8)) :
    Finsupp.degree (Multiaffine.squarefreeExponent U) = U.card := by
  rw [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [Multiaffine.squarefreeExponent_apply, hi]

/-- Project-local any-degree strengthening of exceptional odd-slot diagonal rigidity. -/
theorem diag_of_isHomogeneous_excQ_any_degree {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hcd : CubData f)
    {ι : K × K × K × K} (hι : gdet ι ≠ 0) {m : ℕ} (h : (excQ e f ι).IsHomogeneous m) :
    ι.2.1 = 0 ∧ ι.2.2.1 = 0 := by
  have he7 := hkx_ne7 he
  have hne := excQ_ne_zero he hsupp hcd hι
  rw [excQ_eq he hsupp] at h hne
  obtain ⟨hK0, hF0⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨i, j, -, hK, -⟩ := isHomogeneous_of_mul hK0 hF0 h
  have hdeg : ∀ S : Finset (Fin 8), (C (-ι.2.2.1) * X e * X 7 + C (-ι.2.2.2) * X e + C ι.1 * X 7 +
      C ι.2.1 : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) ≠ 0 →
      S.card = i := fun S hS ↦ by
    by_contra hne
    exact hS (hK.coeff_eq_zero (by rw [hkx_degree_sqExp]; exact hne))
  obtain ⟨a, b, c, d⟩ := ι
  simp only [gdet] at hι ⊢
  have hb : b ≠ 0 → i = 0 := fun hb ↦ by
    have := hdeg ∅ (by rw [hkx_kc_empty he7]; exact hb); simpa using this.symm
  have ha : a ≠ 0 → i = 1 := fun ha ↦ by
    have := hdeg {7} (by rw [hkx_kc_7 he7]; exact ha); simpa using this.symm
  have hc : c ≠ 0 → i = 2 := fun hc ↦ by
    have := hdeg {e, 7} (by rw [hkx_kc_e7 he7]; exact neg_ne_zero.mpr hc)
    rw [card_pair he7] at this; exact this.symm
  have hb0 : b = 0 := by
    by_contra hb'
    have hi := hb hb'
    have ha0 : a = 0 := by by_contra h'; have := ha h'; omega
    have hc0 : c = 0 := by by_contra h'; have := hc h'; omega
    exact hι (by rw [ha0, hc0]; ring)
  refine ⟨hb0, ?_⟩
  by_contra hc'
  have hi := hc hc'
  have ha0 : a = 0 := by by_contra h'; have := ha h'; omega
  exact hι (by rw [ha0, hb0]; ring)

#print axioms diag_of_isHomogeneous_excQ_any_degree

/-! ## Project-local Mathlib supplement — pair sums at arbitrary homogeneous degree -/

open HomRedEdgeCub (edgeCub pairE facePull_cubPoly_edge cubePull_edgeCub_facePull)
open HomRedEdgeCubStrat (hStrat ECStrat)

/-- Local copy of `HomRedEdgeCubStrat.hes_card` for cubic supports. -/
private theorem hkx_card {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S.card = 3 :=
  (mem_powersetCard.mp hS).2

/-- Local copy of `HomRedEdgeCubStrat.hes_card_edge` for the six content slots. -/
private theorem hkx_card_edge {e : Fin 8} (he : e ≠ 7) :
    ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by
  rw [card_compl, card_pair he]; rfl

/-- Local copy of `HomRedEdgeCubStrat.hes_subU`, with its support lemma inlined. -/
private theorem hkx_subU {e : Fin 8} {S : Finset (Fin 8)} (hS : S ∈ cubSets) (heS : e ∉ S) :
    S ⊆ ({e, 7}ᶜ : Finset (Fin 8)) := by
  intro k hk
  have h7 := (mem_powersetCard.mp hS).1 hk
  simp only [mem_compl, mem_singleton] at h7
  simp only [mem_compl, mem_insert, mem_singleton, not_or]
  exact ⟨fun h ↦ heS (h ▸ hk), h7⟩

/-- Common-datum specialization of `HomRedEdgeCubStrat.hes_eval_facePull`, via the public API. -/
private theorem hkx_eval_facePull {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (α β γ δ : K) (x : Fin 8 → K) :
    eval x (facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f)) =
      ∑ S ∈ cubSets, f S * (∏ k ∈ S, (α * x k + β)) *
        ∏ k ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ S, (γ * x k + δ) := by
  rw [facePull_cubPoly_edge hsupp]
  simp only [map_sum, map_mul, map_prod, map_add, eval_C, eval_X]

/-- Local copy of `HomRedEdgeCubStrat.hes_eval_smul`, already valid in arbitrary degree. -/
private theorem hkx_eval_smul {F : MvPolynomial (Fin 8) K} {n : ℕ} (hF : F.IsHomogeneous n)
    (t : K) (x : Fin 8 → K) : eval (fun k ↦ t * x k) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdeg := hF.degree_eq_sum_deg_support hd
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [← hdeg]
  ring

/-- Local copy of `HomRedEdgeCubStrat.hes_prod_ite` for the two-value evaluation. -/
private theorem hkx_prod_ite (A T : Finset (Fin 8)) (p q : K) :
    ∏ k ∈ A, (if k ∈ T then p else q) = p ^ (A ∩ T).card * q ^ (A \ T).card := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, filter_notMem_eq_sdiff]

/-- Project-local pair-sum vanishing for content pulls homogeneous in any degree at `σ = 0`. -/
theorem pairE_eq_zero_of_isHomogeneous_facePull_any_degree [CharZero K] {e : Fin 8}
    (he : e = 4 ∨ e = 5 ∨ e = 6) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0)
    (hσ : α * δ + β * γ = 0) {m : ℕ}
    (hH : (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, δ)) (cubPoly f)).IsHomogeneous m)
    {T : Finset (Fin 8)} (hT : T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2)) :
    pairE f T = 0 := by
  have he7 := hkx_ne7 he
  simp only [gdet] at hg
  obtain ⟨hTU, hT2⟩ := mem_powersetCard.mp hT
  have hγ : γ ≠ 0 := by rintro rfl; apply hg; linear_combination hσ
  have hδ : δ ≠ 0 := by rintro rfl; apply hg; linear_combination -hσ
  have hα : α ≠ 0 := by rintro rfl; apply hg; linear_combination -hσ
  have hβ : β = -(α * δ / γ) := by field_simp; linear_combination hσ
  subst hβ
  set U : Finset (Fin 8) := {e, 7}ᶜ with hU
  set a : K := -(α * δ / γ) with ha
  set x0 : Fin 8 → K := fun k ↦ if k ∈ T then -(δ / γ) else δ / γ with hx0
  set F := facePull U (fun _ ↦ (α, a, γ, δ)) (cubPoly f) with hF
  have hval : ∀ t : K, eval (fun k ↦ t * x0 k) F =
      ∑ S ∈ cubSets, f S * ((∏ k ∈ S, (α * (t * x0 k) + a)) *
        ∏ k ∈ U \ S, (γ * (t * x0 k) + δ)) := by
    intro t
    rw [hF, hkx_eval_facePull hsupp]
    exact sum_congr rfl fun S _ ↦ by ring
  have hzero1 : eval x0 F = 0 := by
    have := hval 1
    simp only [one_mul] at this
    rw [this]
    refine sum_eq_zero fun S hS ↦ ?_
    have hn : ¬ S ⊆ T := fun h ↦ by
      have := card_le_card h
      rw [hkx_card hS, hT2] at this
      omega
    obtain ⟨k, hkS, hkT⟩ := not_subset.mp hn
    rw [prod_eq_zero (i := k) hkS (by simp only [hx0, ite_eq_right hkT, ha]; field_simp; ring),
      zero_mul, mul_zero]
  have hzt : ∀ t : K, ∑ S ∈ cubSets, f S * ((∏ k ∈ S, (α * (t * x0 k) + a)) *
      ∏ k ∈ U \ S, (γ * (t * x0 k) + δ)) = 0 := by
    intro t
    rw [← hval, hkx_eval_smul hH, hzero1, mul_zero]
  have hline : ∀ S ∈ cubSets, S ⊆ U → ∀ t : K,
      (∏ k ∈ S, (α * (t * x0 k) + a)) * ∏ k ∈ U \ S, (γ * (t * x0 k) + δ) =
        (a * (1 + t)) ^ (S ∩ T).card * (a * (1 - t)) ^ (3 - (S ∩ T).card) *
          ((δ * (1 - t)) ^ (2 - (S ∩ T).card) * (δ * (1 + t)) ^ (1 + (S ∩ T).card)) := by
    intro S hS hSU t
    have e1 : ∏ k ∈ S, (α * (t * x0 k) + a) =
        ∏ k ∈ S, (if k ∈ T then a * (1 + t) else a * (1 - t)) :=
      prod_congr rfl fun k _ ↦ by
        simp only [hx0, ha]; split_ifs <;> field_simp <;> ring
    have e2 : ∏ k ∈ U \ S, (γ * (t * x0 k) + δ) =
        ∏ k ∈ U \ S, (if k ∈ T then δ * (1 - t) else δ * (1 + t)) :=
      prod_congr rfl fun k _ ↦ by
        simp only [hx0]; split_ifs <;> field_simp <;> ring
    have c1 := card_sdiff_add_card_inter S T
    have c2 := card_sdiff_add_card_inter T S
    have c3 := card_sdiff_add_card_inter (U \ S) T
    have hUS : (U \ S).card = 3 := by
      rw [card_sdiff_of_subset hSU, hkx_card_edge he7, hkx_card hS]
    have hi : (U \ S) ∩ T = T \ S := by
      ext k
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hTU h1, h2⟩, h1⟩
    rw [inter_comm] at c2
    rw [hkx_card hS] at c1
    rw [hT2] at c2
    rw [hUS, hi] at c3
    rw [e1, e2, hkx_prod_ite, hkx_prod_ite, hi]
    have d1 : (S \ T).card = 3 - (S ∩ T).card := by omega
    have d2 : (T \ S).card = 2 - (S ∩ T).card := by omega
    have d3 : ((U \ S) \ T).card = 1 + (S ∩ T).card := by omega
    rw [d1, d2, d3]
  have hcomb : ∀ S ∈ cubSets, f S * ((1 / 24 : K) *
      ((∏ k ∈ S, (α * ((0 : K) * x0 k) + a)) * ∏ k ∈ U \ S, (γ * ((0 : K) * x0 k) + δ)) +
      (-1 / 120 : K) *
      ((∏ k ∈ S, (α * ((2 : K) * x0 k) + a)) * ∏ k ∈ U \ S, (γ * ((2 : K) * x0 k) + δ)) +
      (1 / 1920 : K) *
      ((∏ k ∈ S, (α * ((3 : K) * x0 k) + a)) * ∏ k ∈ U \ S, (γ * ((3 : K) * x0 k) + δ))) =
      a ^ 3 * δ ^ 3 * (if T ⊆ S then f S else 0) := by
    intro S hS
    by_cases hf : f S = 0
    · simp [hf]
    have hSU := hkx_subU hS fun h ↦ hf (hsupp S hS h)
    rw [hline S hS hSU, hline S hS hSU, hline S hS hSU]
    have hj : (S ∩ T).card ≤ 2 := hT2 ▸ card_le_card inter_subset_right
    have hTS : T ⊆ S ↔ (S ∩ T).card = 2 := by
      constructor
      · intro h; rw [inter_eq_right.mpr h, hT2]
      · intro h
        exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by rw [h, hT2]))
    simp only [hTS]
    obtain ⟨j, hjj⟩ : ∃ j, (S ∩ T).card = j := ⟨_, rfl⟩
    rw [hjj] at hj ⊢
    interval_cases j <;> norm_num <;> first | (right; ring) | ring
  have htot := congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg ((1 / 24 : K) * ·) (hzt 0)) (congrArg ((-1 / 120 : K) * ·) (hzt 2)))
    (congrArg ((1 / 1920 : K) * ·) (hzt 3))
  simp only [mul_zero, add_zero, mul_sum, ← sum_add_distrib] at htot
  rw [sum_congr rfl (g := fun S ↦ a ^ 3 * δ ^ 3 * (if T ⊆ S then f S else 0)) fun S hS ↦ by
    rw [← hcomb S hS]; ring] at htot
  rw [← mul_sum, ← sum_filter] at htot
  have ha0 : a ^ 3 * δ ^ 3 ≠ 0 := by
    simp only [ha]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hα hδ) hγ)))
      (pow_ne_zero _ hδ)
  rw [pairE]
  exact (mul_eq_zero.mp htot).resolve_left ha0

#print axioms pairE_eq_zero_of_isHomogeneous_facePull_any_degree

/-! ## Project-local Mathlib supplement — exclusion of every homogeneous degree -/

/-- Local copy of `HomRedEdgeCubStrat.hes_edgeCub_ne_zero` from a nonzero content coefficient. -/
private theorem hkx_edgeCub_ne_zero {e : Fin 8} (he : e ≠ 7) (p : K)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hf : CubData f) : edgeCub e p f ≠ 0 := by
  obtain ⟨S, hS, hfS⟩ := hf
  have heS : e ∉ S := fun h ↦ hfS (hsupp S hS h)
  intro h
  have := HomRedEdgeCub.coeff_edgeCub_seven he p hsupp hS heS
  rw [h] at this
  exact hfS (by simpa using this.symm)

/-- Project-local exclusion of all homogeneous degrees for residual stratum pulls at `σ = 0`. -/
theorem not_isHomogeneous_pull_edgeCub_strat_any_degree [CharZero K] {e : Fin 8} {p : K}
    {f : Finset (Fin 8) → K} (hd : ECStrat e p f) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hσ : g.1 * g.2.2.2 + g.2.1 * g.2.2.1 = 0) {m : ℕ} :
    ¬ (cubePull (edgeCub e p f) (fun _ ↦ g)).IsHomogeneous m := by
  intro hH
  obtain ⟨he3, hp2, hsupp, hf, -, hns⟩ := hd
  have he := hkx_ne7 he3
  have hne := HomRedSqPull.cubePull_ne_zero (HomRedEdgeCub.polyMA_edgeCub he p hsupp)
    (hkx_edgeCub_ne_zero he p hsupp hf) hg
  obtain ⟨α, β, γ, δ⟩ := g
  have hg0 := hg
  simp only [gdet] at hg hσ
  have hγ : γ ≠ 0 := by rintro rfl; apply hg; linear_combination hσ
  have hδ : δ ≠ 0 := by rintro rfl; apply hg; linear_combination -hσ
  have hα : α ≠ 0 := by rintro rfl; apply hg; linear_combination -hσ
  have hβ : β ≠ 0 := by rintro rfl; apply hg; linear_combination hσ
  rw [cubePull_edgeCub_facePull he p hsupp] at hH hne
  obtain ⟨hQ0, hF0⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨i, j, -, hKh, hFh⟩ := isHomogeneous_of_mul hQ0 hF0 hH
  have hp : p = 1 ∨ p = -1 := by
    have : (p - 1) * (p + 1) = 0 := by linear_combination hp2
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  rcases hp with rfl | rfl
  · have hdeg : ∀ S : Finset (Fin 8),
        (C (((1 : K) + 1) * α * γ) * X e * X 7 + C (1 * α * δ + β * γ) * X e +
          C (1 * β * γ + α * δ) * X 7 + C ((1 + 1) * β * δ) :
            MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) ≠ 0 →
          S.card = i := fun S hS ↦ by
      by_contra hne
      exact hS (hKh.coeff_eq_zero (by rw [hkx_degree_sqExp]; exact hne))
    have h2 : (1 + 1 : K) ≠ 0 := by norm_num
    have hi0 := hdeg ∅ (by
      rw [hkx_kc_empty he]
      exact mul_ne_zero (mul_ne_zero h2 hβ) hδ)
    have hi2 := hdeg {e, 7} (by
      rw [hkx_kc_e7 he]
      exact mul_ne_zero (mul_ne_zero h2 hα) hγ)
    rw [card_empty] at hi0
    rw [card_pair he] at hi2
    omega
  · have hfneg : hStrat (-1) f = f := by funext S; simp [hStrat]
    rw [hfneg] at hns
    apply hns
    intro T hT
    exact pairE_eq_zero_of_isHomogeneous_facePull_any_degree he3 hsupp hg0 hσ hFh hT

#print axioms not_isHomogeneous_pull_edgeCub_strat_any_degree

end

end IntegrableSystems.CubeType.HomRedKindExceptional
