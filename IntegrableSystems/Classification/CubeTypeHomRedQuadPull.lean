module

public import IntegrableSystems.Classification.CubeTypeHomRedLinPull

/-!
# Quadratic content rigidity: the vertex kernel with quadratic content

Blueprint chapter `Classification_CubeTypeHomRedQuadPull` (queue Q18, O2-E (b2)).

Scope: one kind of the reducible list (vertex kernel `X₇` × a nonzero quadratic form in the
slots `0, …, 6`), characteristic zero for the rigidity statements; classes are coefficient
vectors up to scalar, the checkerboard `χ` and the reversal `ρ`. Not a classification of
reducible forms, not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedQuadPull

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — quadratic content -/

section Defs

/-- **The quadratic form** `∑_{s<t} q_{st} X_s X_t`. Project-local (Q18 reducible list). -/
def quadPoly (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  ∑ s, ∑ t, if s < t then C (q s t) * (X s * X t) else 0

/-- **Quadratic data**: `q` symmetric, zero diagonal, zero row `7`, and some entry nonzero.
Project-local. -/
def QuadData (q : Fin 8 → Fin 8 → K) : Prop :=
  (∀ s t, q s t = q t s) ∧ (∀ s, q s s = 0) ∧ (∀ s, q s 7 = 0) ∧ ∃ s t, q s t ≠ 0

/-- **The vertex cubic with quadratic content** `X₇ · quadPoly q`. Project-local. -/
def vertexQuad (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K := X 7 * quadPoly q

/-- **The anti-diagonal shape** `∑_{s<t} q_{st} X_{U₇ \ {s,t}}`. Project-local. -/
def antiQuad (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  ∑ s, ∑ t, if s < t then C (q s t) * ∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ {s, t}, X u else 0

/-- **The four-element orbit** of quadratic data: a nonzero scalar times `q`, `χ ⊗ χ · q`,
`q ∘ (ρ × ρ)` or `χ ⊗ χ · q ∘ (ρ × ρ)`. Project-local. -/
def VQOrbit (q q' : Fin 8 → Fin 8 → K) : Prop :=
  ∃ r : K, r ≠ 0 ∧ ((q' = fun s t ↦ r * q s t) ∨
    (q' = fun s t ↦ r * (checkerboard s * checkerboard t * q s t)) ∨
    (q' = fun s t ↦ r * q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) ∨
    (q' = fun s t ↦ r * (checkerboard s * checkerboard t *
      q (Symmetry.gen 2 s) (Symmetry.gen 2 t))))

/-- **The vertex family with quadratic content**. Project-local. -/
def vqFamily (q : Fin 8 → Fin 8 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ q', VQOrbit q q' ∧ R = vertexQuad q'

end Defs

section Basic

private theorem hqp_XX {s t : Fin 8} (hst : s ≠ t) (c : K) :
    C c * (X s * X t : MvPolynomial (Fin 8) K) =
      monomial (Multiaffine.squarefreeExponent {s, t}) c := by
  rw [← prod_pair hst, Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hqp_quadPoly_monomial (q : Fin 8 → Fin 8 → K) :
    quadPoly q = ∑ s, ∑ t, if s < t then
      monomial (Multiaffine.squarefreeExponent {s, t}) (q s t) else 0 := by
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · exact hqp_XX h.ne _
  · rfl

private theorem hqp_coeff_quadPoly_raw (q : Fin 8 → Fin 8 → K) (S : Finset (Fin 8)) :
    (quadPoly q).coeff (Multiaffine.squarefreeExponent S) =
      ∑ s, ∑ t, if s < t ∧ ({s, t} : Finset (Fin 8)) = S then q s t else 0 := by
  rw [hqp_quadPoly_monomial, coeff_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [coeff_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs with h1 h2 h2
  · rw [coeff_monomial, if_pos (by rw [h2.2])]
  · rw [coeff_monomial, if_neg]
    intro h; exact h2 ⟨h1, Multiaffine.squarefreeExponent_injective h⟩
  · exact absurd h2.1 h1
  · simp

private theorem hqp_pair_eq {a b s t : Fin 8} (hab : a ≠ b)
    (h : ({a, b} : Finset (Fin 8)) = {s, t}) : (a = s ∧ b = t) ∨ (a = t ∧ b = s) := by
  have ha : a ∈ ({s, t} : Finset (Fin 8)) := h ▸ mem_insert_self a {b}
  have hb : b ∈ ({s, t} : Finset (Fin 8)) := h ▸ mem_insert_of_mem (mem_singleton_self b)
  have hs : s ∈ ({a, b} : Finset (Fin 8)) := h ▸ mem_insert_self s {t}
  have ht : t ∈ ({a, b} : Finset (Fin 8)) := h ▸ mem_insert_of_mem (mem_singleton_self t)
  simp only [mem_insert, mem_singleton] at ha hb hs ht
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

/-- **The squarefree coefficient of `quadPoly q` at a pair** `{s,t}`, `s ≠ t`, is `q_{st}`
(symmetric `q`). Any field. Project-local. -/
theorem coeff_quadPoly {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) {s t : Fin 8}
    (hst : s ≠ t) :
    (quadPoly q).coeff (Multiaffine.squarefreeExponent {s, t}) = q s t := by
  rw [hqp_coeff_quadPoly_raw]
  have e : ∀ a b : Fin 8, (if a < b ∧ ({a, b} : Finset (Fin 8)) = {s, t} then q a b else 0) =
      (if a = s then (if b = t then (if s < t then q s t else 0) else 0) else 0) +
        (if a = t then (if b = s then (if t < s then q s t else 0) else 0) else 0) := by
    intro a b
    by_cases h : a < b ∧ ({a, b} : Finset (Fin 8)) = {s, t}
    · rw [if_pos h]
      rcases hqp_pair_eq h.1.ne h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [h.1, hst, not_lt.mpr h.1.le]
      · simp [h.1, hst, not_lt.mpr h.1.le, hsym a b]
    · rw [if_neg h]
      by_cases has : a = s <;> by_cases hbt : b = t <;> by_cases hat : a = t <;>
        by_cases hbs : b = s <;> simp_all [pair_comm]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rcases lt_or_gt_of_ne hst with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

/-- **Squarefree coefficients of `quadPoly q` vanish off pairs**. Any field. Project-local. -/
theorem coeff_quadPoly_of_card_ne (q : Fin 8 → Fin 8 → K) {S : Finset (Fin 8)}
    (hS : S.card ≠ 2) : (quadPoly q).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  rw [hqp_coeff_quadPoly_raw]
  refine sum_eq_zero fun s _ ↦ sum_eq_zero fun t _ ↦ ?_
  rw [if_neg]
  rintro ⟨h1, rfl⟩
  exact hS (card_pair h1.ne)

private theorem hqp_polyMA_add {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P + Q) := fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP v) (hQ v))

private theorem hqp_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hqp_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hqp_polyMA_quadPoly (q : Fin 8 → Fin 8 → K) : PolyMA (quadPoly q) := by
  refine hqp_polyMA_sum _ _ fun s _ ↦ hqp_polyMA_sum _ _ fun t _ ↦ ?_
  split_ifs with h
  · have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {s, t}
    rw [IntegrableSystems.CubeType.HomRedDecl.mono, prod_pair h.ne] at this
    exact hqp_polyMA_C_mul this _
  · intro v; simp

/-- **Variables of `quadPoly q`** lie in `U₇` when the row `7` of `q` vanishes. Project-local. -/
theorem vars_quadPoly_subset {q : Fin 8 → Fin 8 → K} (h7 : ∀ s, q s 7 = 0) :
    (quadPoly q).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun s _ ↦ ?_)
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun t _ ↦ ?_)
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · have ht7 : t ≠ 7 := fun e ↦ hq (e ▸ h7 s)
      have hs7 : s ≠ 7 := fun e ↦ by
        subst e; exact absurd h (not_lt.mpr (Fin.le_last t))
      rw [vars_C_mul _ hq]
      refine (vars_mul _ _).trans (union_subset ?_ ?_) <;> rw [vars_X]
      · simpa [eq_comm] using hs7
      · simpa [eq_comm] using ht7
  · simp

private theorem hqp_X7_polyMA : PolyMA (X 7 : MvPolynomial (Fin 8) K) := by
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {7}
  rwa [IntegrableSystems.CubeType.HomRedDecl.mono, prod_singleton] at this

/-- **Vertex cubics with quadratic content are multi-affine** when the row `7` of `q` vanishes.
Project-local. -/
theorem polyMA_vertexQuad {q : Fin 8 → Fin 8 → K} (h7 : ∀ s, q s 7 = 0) :
    PolyMA (vertexQuad q) :=
  polyMA_mul_of_disjoint hqp_X7_polyMA (hqp_polyMA_quadPoly q) (by rw [vars_X])
    (vars_quadPoly_subset h7) disjoint_compl_right

/-- Swapping the order of a strictly ordered double sum. -/
private theorem hqp_sum_swap {M : Type*} [AddCommMonoid M] (F : Fin 8 → Fin 8 → M) :
    (∑ s, ∑ t, if s < t then F s t else 0) = ∑ s, ∑ t, if t < s then F t s else 0 :=
  sum_comm

/-- A strictly ordered double sum of a symmetric summand does not see a relabelling. -/
private theorem hqp_sum_perm {M : Type*} [AddCommMonoid M] (σ : Fin 8 → Fin 8)
    (hσ : Injective σ) (F : Fin 8 → Fin 8 → M) (hF : ∀ s t, F s t = F t s) :
    (∑ s, ∑ t, if σ s < σ t then F s t else 0) = ∑ s, ∑ t, if s < t then F s t else 0 := by
  have e : ∀ s t, (if σ s < σ t then F s t else 0) =
      (if s < t then (if σ s < σ t then F s t else 0) else 0) +
        (if t < s then (if σ s < σ t then F s t else 0) else 0) := by
    intro s t
    rcases lt_trichotomy s t with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]
  rw [sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ e s t]
  simp only [sum_add_distrib]
  rw [show (∑ x, ∑ y, if y < x then (if σ x < σ y then F x y else 0) else 0) =
      ∑ x, ∑ y, if x < y then (if σ y < σ x then F y x else 0) else 0 from sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases h : s < t
  · have hne : σ s ≠ σ t := hσ.ne h.ne
    rcases lt_or_gt_of_ne hne with h' | h'
    · simp [h, h', not_lt.mpr h'.le]
    · simp [h, h', not_lt.mpr h'.le, hF s t]
  · simp [h]

private theorem hqp_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hqp_rho_inj : Injective (Symmetry.gen 2 : Fin 8 → Fin 8) :=
  (Symmetry.gen 2).injective

/-- **Renaming by the reversal**: `rename ρ (quadPoly q) = quadPoly (q ∘ (ρ × ρ))` for
symmetric `q`. Project-local. -/
theorem rename_quadPoly {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) :
    rename (Symmetry.gen 2) (quadPoly q) =
      quadPoly fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t) := by
  simp only [quadPoly, map_sum, apply_ite (rename _), map_zero, map_mul, rename_C, rename_X]
  rw [← Equiv.sum_comp (Symmetry.gen 2)]
  conv_lhs => enter [2, s]; rw [← Equiv.sum_comp (Symmetry.gen 2)]
  simp only [hqp_rho_rho]
  exact hqp_sum_perm _ hqp_rho_inj _ fun s t ↦ by
    rw [hsym]; ring

/-- **Renaming a vertex cubic by the reversal**. Project-local. -/
theorem rename_vertexQuad {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) :
    rename (Symmetry.gen 2) (vertexQuad q) =
      vertexQuad fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t) := by
  rw [vertexQuad, map_mul, rename_X, rename_quadPoly hsym, vertexQuad]
  rfl

/-- **Vertex cubics are sign-homogeneous** (`ε = -1`; homogeneous of degree three).
Project-local. -/
theorem signHom_vertexQuad (q : Fin 8 → Fin 8 → K) : SignHom (evalP (vertexQuad q)) := by
  refine ⟨-1, fun f ↦ ?_⟩
  simp only [evalP, vertexQuad, quadPoly, map_mul, map_sum, eval_X, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp <;> ring

private theorem hqp_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hqp_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

private theorem hqp_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hqp_chi_seven : (checkerboard 7 : K) = -1 := by simp [checkerboard]

/-- **The checkerboard twist of a vertex cubic**: `twist χ (X₇ B_q) = X₇ B_{q^{-χ}}`,
`q^{-χ}_{st} = -χ_s χ_t q_{st}`. Project-local. -/
theorem twist_vertexQuad (q : Fin 8 → Fin 8 → K) :
    twist checkerboard (evalP (vertexQuad q)) =
      evalP (vertexQuad fun s t ↦ -(checkerboard s * checkerboard t * q s t)) := by
  funext f
  simp only [twist, evalP, vertexQuad, quadPoly, map_mul, map_sum, eval_X, mul_sum, hqp_chi_seven]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · simp only [map_mul, eval_C, eval_X]; ring
  · simp

/-- `∏_{u ∈ U₇ \ {s,t}} χ_u = -χ_s χ_t` for distinct `s, t ≠ 7`. -/
private theorem hqp_prod_sdiff_chi {s t : Fin 8} (hst : s ≠ t) (hs : s ≠ 7) (ht : t ≠ 7) :
    ∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ {s, t}, (checkerboard u : K) =
      -(checkerboard s * checkerboard t) := by
  have hU : ∏ u ∈ ({7}ᶜ : Finset (Fin 8)), (checkerboard u : K) = -1 := by
    have h := prod_compl_mul_prod ({7} : Finset (Fin 8)) (fun t ↦ (checkerboard t : K))
    rw [prod_singleton, Fin.prod_univ_eight] at h
    simp only [checkerboard] at h ⊢
    norm_num at h
    linear_combination -h
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ {7}ᶜ := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simpa
  have h2 := prod_sdiff hsub (f := fun u ↦ (checkerboard u : K))
  rw [hU, prod_pair hst] at h2
  linear_combination (checkerboard s * checkerboard t : K) * h2 -
    (∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ {s, t}, (checkerboard u : K)) *
      (checkerboard t * checkerboard t) * hqp_chi_sq (K := K) s -
    (∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ {s, t}, (checkerboard u : K)) * hqp_chi_sq (K := K) t

/-- **The checkerboard twist of the anti-diagonal shape** (row `7` of `q` zero):
`twist χ (antiQuad q) = antiQuad q^{-χ}`. Project-local. -/
theorem twist_antiQuad {q : Fin 8 → Fin 8 → K} (h7 : ∀ s, q s 7 = 0) :
    twist checkerboard (evalP (antiQuad q)) =
      evalP (antiQuad fun s t ↦ -(checkerboard s * checkerboard t * q s t)) := by
  funext f
  simp only [twist, evalP, antiQuad, map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · simp only [map_mul, eval_C, map_prod, eval_X]
    by_cases ht : t = 7
    · subst ht; simp [h7]
    · have hs : s ≠ 7 := fun e ↦ by
        subst e; exact absurd h (not_lt.mpr (Fin.le_last t))
      rw [prod_mul_distrib, hqp_prod_sdiff_chi h.ne hs ht]
      ring
  · simp

/-- **`VQOrbit` preserves `QuadData`**. Project-local. -/
theorem quadData_of_vqOrbit {q q' : Fin 8 → Fin 8 → K} (hq : QuadData q) (h : VQOrbit q q') :
    QuadData q' := by
  obtain ⟨hsym, hdiag, h7, s, t, hst⟩ := hq
  have r7 : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨fun a b ↦ by simp only [hsym a b], fun a ↦ by simp [hdiag],
      fun a ↦ by simp [h7], s, t, mul_ne_zero hr hst⟩
  · refine ⟨fun a b ↦ by simp only [hsym a b]; ring, fun a ↦ by simp [hdiag],
      fun a ↦ by simp [h7], s, t, ?_⟩
    exact mul_ne_zero hr (mul_ne_zero (mul_ne_zero (hqp_chi_ne_zero s) (hqp_chi_ne_zero t)) hst)
  · refine ⟨fun a b ↦ by simp only [hsym (Symmetry.gen 2 a)], fun a ↦ by simp [hdiag],
      fun a ↦ by simp [r7, h7], Symmetry.gen 2 s, Symmetry.gen 2 t, ?_⟩
    simp only [hqp_rho_rho]; exact mul_ne_zero hr hst
  · refine ⟨fun a b ↦ by simp only [hsym (Symmetry.gen 2 a)]; ring, fun a ↦ by simp [hdiag],
      fun a ↦ by simp [r7, h7], Symmetry.gen 2 s, Symmetry.gen 2 t, ?_⟩
    simp only [hqp_rho_rho, hqp_chi_rho]
    exact mul_ne_zero hr (mul_ne_zero (mul_ne_zero (hqp_chi_ne_zero s) (hqp_chi_ne_zero t)) hst)

end Basic

/-! ## Project-local Mathlib supplement — face pullbacks of quadratic forms -/

section Coeff

/-- **The pair weight** `h_a(W) = α δ` if `a ∈ W`, `β γ` otherwise. Project-local. -/
def quadW (α β γ δ : K) (W : Finset (Fin 8)) (a : Fin 8) : K :=
  if a ∈ W then α * δ else β * γ

/-- **The reduced coefficient** `E_W = ∑_{s<t} q_{st} h_s(W) h_t(W)`
(`= α²δ² Q₂(W) + αβγδ Q₁(W) + β²γ² Q₀(W)`). Project-local. -/
def quadE (q : Fin 8 → Fin 8 → K) (α β γ δ : K) (W : Finset (Fin 8)) : K :=
  ∑ s, ∑ t, if s < t then q s t * quadW α β γ δ W s * quadW α β γ δ W t else 0

private theorem hqp_facePull_sum {ι : Type*} (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K) :
    facePull U μ (∑ i ∈ I, F i) = ∑ i ∈ I, facePull U μ (F i) := by
  simp only [facePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem hqp_facePull_zero (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    facePull U μ (0 : MvPolynomial (Fin 8) K) = 0 := by
  simp [facePull]

private theorem hqp_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

/-- **Face pullback of a quadratic form** supported on pairs in `U`:
`facePull U g (∑_{s<t} q_{st} X_s X_t) = ∑_{s<t} q_{st} (αX_s+β)(αX_t+β) ∏_{U \ {s,t}} (γX_u+δ)`.
Any field. Project-local. -/
theorem facePull_quadPoly {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (α β γ δ : K) :
    facePull U (fun _ ↦ (α, β, γ, δ)) (quadPoly q) =
      ∑ s, ∑ t, if s < t then C (q s t) * ((C α * X s + C β) * (C α * X t + C β)) *
        ∏ u ∈ U \ {s, t}, (C γ * X u + C δ) else 0 := by
  rw [hqp_quadPoly_monomial, hqp_facePull_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [hqp_facePull_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq, hqp_facePull_zero]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ U := by
        intro k hk; simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      rw [hqp_facePull_monomial hsub, prod_pair h.ne]
  · exact hqp_facePull_zero _ _

/-- Squarefree coefficients of a product of affine factors in distinct variables. -/
private theorem hqp_coeff_prod_affine (T W : Finset (Fin 8)) (p r : Fin 8 → K) :
    (∏ k ∈ T, (C (p k) * X k + C (r k) : MvPolynomial (Fin 8) K)).coeff
        (Multiaffine.squarefreeExponent W) =
      if W ⊆ T then (∏ k ∈ W, p k) * ∏ k ∈ T \ W, r k else 0 := by
  rw [prod_add, coeff_sum]
  have e : ∀ t : Finset (Fin 8), (∏ k ∈ t, (C (p k) * X k : MvPolynomial (Fin 8) K)) *
      ∏ k ∈ T \ t, C (r k) =
        monomial (Multiaffine.squarefreeExponent t) ((∏ k ∈ t, p k) * ∏ k ∈ T \ t, r k) := by
    intro t
    rw [prod_mul_distrib, ← map_prod, ← map_prod, Multiaffine.prod_X_eq_monomial,
      C_mul_monomial, mul_one, mul_comm, C_mul_monomial, mul_comm (∏ k ∈ T \ t, r k)]
  simp only [e, coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  rw [sum_ite_eq' T.powerset W]
  simp only [mem_powerset]

/-- Split a product over `U` into its `W` and `U \ W` parts. -/
private theorem hqp_prod_split {U W : Finset (Fin 8)} (hW : W ⊆ U) (p r : Fin 8 → K) :
    (∏ k ∈ W, p k) * ∏ k ∈ U \ W, r k = ∏ k ∈ U, (if k ∈ W then p k else r k) := by
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hW, filter_not, filter_mem_eq_inter,
    inter_eq_right.mpr hW]

/-- The per-summand coefficient identity behind `coeff_facePull_quadPoly`. -/
private theorem hqp_term_coeff {U W : Finset (Fin 8)} (hW : W ⊆ U) {s t : Fin 8} (hst : s ≠ t)
    (hs : s ∈ U) (ht : t ∈ U) (α β γ δ : K) :
    γ ^ 2 * δ ^ 2 * (((C α * X s + C β) * (C α * X t + C β)) *
        ∏ u ∈ U \ {s, t}, (C γ * X u + C δ) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent W) =
      γ ^ W.card * δ ^ (U.card - W.card) * quadW α β γ δ W s * quadW α β γ δ W t := by
  set p : Fin 8 → K := fun k ↦ if k = s ∨ k = t then α else γ
  set r : Fin 8 → K := fun k ↦ if k = s ∨ k = t then β else δ
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ U := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hprod : ((C α * X s + C β) * (C α * X t + C β)) * ∏ u ∈ U \ {s, t}, (C γ * X u + C δ) =
      ∏ k ∈ U, (C (p k) * X k + C (r k) : MvPolynomial (Fin 8) K) := by
    rw [← prod_sdiff hsub, prod_pair hst, mul_comm]
    congr 1
    · exact prod_congr rfl fun k hk ↦ by
        have : ¬ (k = s ∨ k = t) := by
          simpa [mem_sdiff, mem_insert, mem_singleton] using (mem_sdiff.mp hk).2
        simp [p, r, this]
    · simp [p, r, hst.symm]
  rw [hprod, hqp_coeff_prod_affine, if_pos hW, hqp_prod_split hW]
  set m : Fin 8 → K := fun k ↦ if k ∈ W then p k else r k
  set n : Fin 8 → K := fun k ↦ if k ∈ W then γ else δ
  have hn : ∏ k ∈ U, n k = γ ^ W.card * δ ^ (U.card - W.card) := by
    rw [← hqp_prod_split hW (fun _ ↦ γ) (fun _ ↦ δ), prod_const, prod_const,
      card_sdiff_of_subset hW]
  have hts : t ∈ U.erase s := mem_erase.mpr ⟨hst.symm, ht⟩
  have hmn : ∏ k ∈ (U.erase s).erase t, m k = ∏ k ∈ (U.erase s).erase t, n k :=
    prod_congr rfl fun k hk ↦ by
      have h1 := ne_of_mem_erase hk
      have h2 := ne_of_mem_erase (mem_of_mem_erase hk)
      simp [m, n, p, r, h1, h2]
  rw [← hn, ← mul_prod_erase U _ hs, ← mul_prod_erase U _ hs, ← mul_prod_erase _ _ hts,
    ← mul_prod_erase _ _ hts, hmn]
  simp only [m, n, p, r, quadW, true_or, or_true, if_true]
  split_ifs <;> ring

/-- **The division-free coefficient identity** for a face pullback of a quadratic form
supported on pairs in `U`: for `W ⊆ U`, `γ² δ² c_W = γ^|W| δ^(|U| - |W|) E_W`. Any field.
Project-local. -/
theorem coeff_facePull_quadPoly {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (α β γ δ : K) {W : Finset (Fin 8)} (hW : W ⊆ U) :
    γ ^ 2 * δ ^ 2 * (facePull U (fun _ ↦ (α, β, γ, δ)) (quadPoly q)).coeff
        (Multiaffine.squarefreeExponent W) =
      γ ^ W.card * δ ^ (U.card - W.card) * quadE q α β γ δ W := by
  rw [facePull_quadPoly hU, quadE, coeff_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [coeff_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      rw [mul_assoc (C (q s t)), coeff_C_mul, mul_left_comm,
        hqp_term_coeff hW h.ne hs ht]
      ring
  · simp

end Coeff

/-! ## Project-local Mathlib supplement — the five-slot certificate -/

section Cert

private theorem hqp_quadW_eq (α β γ δ : K) (W : Finset (Fin 8)) (a : Fin 8) :
    quadW α β γ δ W a = β * γ + (α * δ - β * γ) * (if a ∈ W then 1 else 0) := by
  unfold quadW; split_ifs <;> ring

private theorem hqp_ind_insert {a x : Fin 8} {B : Finset (Fin 8)} (hx : x ∉ B) :
    (if a ∈ insert x B then (1 : K) else 0) =
      (if a = x then 1 else 0) + (if a ∈ B then 1 else 0) := by
  by_cases h1 : a = x
  · subst h1; simp [hx]
  · simp [h1]

private theorem hqp_ind_singleton (a x : Fin 8) :
    (if a ∈ ({x} : Finset (Fin 8)) then (1 : K) else 0) = if a = x then 1 else 0 := by
  simp

private theorem hqp_ind_empty (a : Fin 8) :
    (if a ∈ (∅ : Finset (Fin 8)) then (1 : K) else 0) = 0 := by
  simp

/-- Extraction of `q_{st}` from the ordered pair sum. -/
private theorem hqp_sum_pair {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) {s t : Fin 8}
    (hst : s ≠ t) (c : K) :
    (∑ a, ∑ b, if a < b then q a b * (c * ((if a = s then 1 else 0) * (if b = t then 1 else 0) +
      (if a = t then 1 else 0) * (if b = s then 1 else 0))) else 0) = c * q s t := by
  have e : ∀ a b : Fin 8, (if a < b then q a b * (c * ((if a = s then 1 else 0) *
      (if b = t then 1 else 0) + (if a = t then 1 else 0) * (if b = s then 1 else 0))) else 0) =
        (if a = s then (if b = t then (if s < t then c * q s t else 0) else 0) else 0) +
          (if a = t then (if b = s then (if t < s then c * q s t else 0) else 0) else 0) := by
    intro a b
    by_cases has : a = s <;> by_cases hbt : b = t <;> by_cases hat : a = t <;>
      by_cases hbs : b = s <;> by_cases hab : a < b <;> simp_all <;> ring
  rw [sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ e a b]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rcases lt_or_gt_of_ne hst with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

private theorem hqp_cert_even {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (α β γ δ : K) {s t u v w : Fin 8} (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v) (hsw : s ≠ w)
    (htu : t ≠ u) (htv : t ≠ v) (htw : t ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let E := quadE q α β γ δ
    E ∅ + E {s, t} - E {s, u} - E {s, v} - E {s, w} - E {t, u} - E {t, v} - E {t, w} +
        E {u, v} + E {u, w} + E {v, w} + E {s, t, u, v} + E {s, t, u, w} + E {s, t, v, w} -
        E {s, u, v, w} - E {t, u, v, w} =
      4 * (α * δ - β * γ) ^ 2 * q s t := by
  intro E
  rw [← hqp_sum_pair hsym hst]
  simp only [E, quadE, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a < b
  · simp only [hab, if_true, hqp_quadW_eq]
    simp (disch := simp [hst, hsu, hsv, hsw, htu, htv, htw, huv, huw, hvw]) only
      [hqp_ind_insert, hqp_ind_singleton, hqp_ind_empty]
    ring
  · simp [hab]

private theorem hqp_cert_odd {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (α β γ δ : K) {s t u v w : Fin 8} (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v) (hsw : s ≠ w)
    (htu : t ≠ u) (htv : t ≠ v) (htw : t ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let E := quadE q α β γ δ
    E {s} + E {t} - E {u} - E {v} - E {w} - E {s, t, u} - E {s, t, v} - E {s, t, w} +
        E {s, u, v} + E {s, u, w} + E {s, v, w} + E {t, u, v} + E {t, u, w} + E {t, v, w} -
        E {u, v, w} - E {s, t, u, v, w} =
      -4 * (α * δ - β * γ) ^ 2 * q s t := by
  intro E
  rw [← hqp_sum_pair hsym hst]
  simp only [E, quadE, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a < b
  · simp only [hab, if_true, hqp_quadW_eq]
    simp (disch := simp [hst, hsu, hsv, hsw, htu, htv, htw, huv, huw, hvw]) only
      [hqp_ind_insert, hqp_ind_singleton, hqp_ind_empty]
    ring
  · simp [hab]

/-- **The five-slot certificate**: for distinct `s, t, u, v, w`, `T = {u,v,w}`,
`A = {s,t,u,v,w}` and each parity `e`, `∑_{B ⊆ A, |B| ≡ e} (-1)^{|B ∩ T|} E_B = (-1)^e 4 Δ² q_{st}`
(the 16 terms written out; first conjunct `e = 0`, second `e = 1`). A polynomial identity;
any field, symmetric `q`. Project-local. -/
theorem quad_certificate {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (α β γ δ : K) {s t u v w : Fin 8} (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v) (hsw : s ≠ w)
    (htu : t ≠ u) (htv : t ≠ v) (htw : t ≠ w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (let E := quadE q α β γ δ;
      E ∅ + E {s, t} - E {s, u} - E {s, v} - E {s, w} - E {t, u} - E {t, v} - E {t, w} +
        E {u, v} + E {u, w} + E {v, w} + E {s, t, u, v} + E {s, t, u, w} + E {s, t, v, w} -
        E {s, u, v, w} - E {t, u, v, w} =
      4 * (α * δ - β * γ) ^ 2 * q s t) ∧
    (let E := quadE q α β γ δ;
      E {s} + E {t} - E {u} - E {v} - E {w} - E {s, t, u} - E {s, t, v} - E {s, t, w} +
        E {s, u, v} + E {s, u, w} + E {s, v, w} + E {t, u, v} + E {t, u, w} + E {t, v, w} -
        E {u, v, w} - E {s, t, u, v, w} =
      -4 * (α * δ - β * γ) ^ 2 * q s t) :=
  ⟨hqp_cert_even hsym α β γ δ hst hsu hsv hsw htu htv htw huv huw hvw,
    hqp_cert_odd hsym α β γ δ hst hsu hsv hsw htu htv htw huv huw hvw⟩

end Cert

/-! ## Project-local Mathlib supplement — the rigidity lemma -/

section Rigid

/-- **Rigidity with quadratic content** (characteristic zero): if `|U| ≥ 5`, `q ≠ 0` is symmetric
with zero diagonal and supported on pairs in `U`, `gdet g ≠ 0`, and the face pullback of
`quadPoly q` on `U` by the common datum `g = (α, β, γ, δ)` is parity-pure, then `γ = 0` or
`δ = 0`. Project-local (Q18 quadratic content rigidity). -/
theorem c_eq_zero_or_d_eq_zero_of_parityPure_quad [CharZero K] {U : Finset (Fin 8)}
    (hU : 5 ≤ U.card) {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hdiag : ∀ s, q s s = 0) (hsupp : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hq0 : q ≠ 0)
    {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0)
    (hP : ParityPure (facePull U (fun _ ↦ (α, β, γ, δ)) (quadPoly q))) : γ = 0 ∨ δ = 0 := by
  by_contra hcd
  push Not at hcd
  obtain ⟨hγ, hδ⟩ := hcd
  set c : Finset (Fin 8) → K := fun W ↦
    (facePull U (fun _ ↦ (α, β, γ, δ)) (quadPoly q)).coeff (Multiaffine.squarefreeExponent W)
    with hc
  have hD : ∀ W, W ⊆ U → c W = 0 → quadE q α β γ δ W = 0 := by
    intro W hW h0
    have e := coeff_facePull_quadPoly hsupp α β γ δ hW
    have hp : γ ^ W.card * δ ^ (U.card - W.card) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ hδ)
    have : γ ^ W.card * δ ^ (U.card - W.card) * quadE q α β γ δ W = 0 := by
      rw [← e]; simp only [hc] at h0; rw [h0, mul_zero]
    exact (mul_eq_zero.mp this).resolve_left hp
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hq0
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hs
  have hqst : q s t ≠ 0 := ht
  have hst : s ≠ t := fun h ↦ hqst (h ▸ hdiag s)
  obtain ⟨hsU, htU⟩ := hsupp s t hqst
  have h3 : 2 < ((U.erase s).erase t).card := by
    have h1 := card_erase_of_mem hsU
    have h2 := card_erase_of_mem (mem_erase.mpr ⟨hst.symm, htU⟩)
    omega
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := two_lt_card.mp h3
  have hut : u ≠ t := ne_of_mem_erase hu
  have hus : u ≠ s := ne_of_mem_erase (mem_of_mem_erase hu)
  have huU : u ∈ U := mem_of_mem_erase (mem_of_mem_erase hu)
  have hvt : v ≠ t := ne_of_mem_erase hv
  have hvs : v ≠ s := ne_of_mem_erase (mem_of_mem_erase hv)
  have hvU : v ∈ U := mem_of_mem_erase (mem_of_mem_erase hv)
  have hwt : w ≠ t := ne_of_mem_erase hw
  have hws : w ≠ s := ne_of_mem_erase (mem_of_mem_erase hw)
  have hwU : w ∈ U := mem_of_mem_erase (mem_of_mem_erase hw)
  have hsu := hus.symm
  have hsv := hvs.symm
  have hsw := hws.symm
  have htu := hut.symm
  have htv := hvt.symm
  have htw := hwt.symm
  have hA : ∀ B : Finset (Fin 8), B ⊆ {s, t, u, v, w} → B ⊆ U := fun B hB ↦
    hB.trans (by simp [insert_subset_iff, hsU, htU, huU, hvU, hwU])
  obtain ⟨hev, hod⟩ := quad_certificate hsym α β γ δ hst hsu hsv hsw htu htv htw huv huw hvw
  simp only at hev hod
  have hfin : (4 : K) * (α * δ - β * γ) ^ 2 * q s t = 0 := by
    by_cases hE : ∀ W, W ⊆ U → Even W.card → c W = 0
    · have z : ∀ B, B ⊆ {s, t, u, v, w} → Even B.card → quadE q α β γ δ B = 0 :=
        fun B h1 h2 ↦ hD B (hA B h1) (hE B (hA B h1) h2)
      rw [← hev,
        z ∅ (by simp) (by simp),
        z {s, t} (by simp [insert_subset_iff]) (by simp [hst]),
        z {s, u} (by simp [insert_subset_iff]) (by simp [hsu]),
        z {s, v} (by simp [insert_subset_iff]) (by simp [hsv]),
        z {s, w} (by simp [insert_subset_iff]) (by simp [hsw]),
        z {t, u} (by simp [insert_subset_iff]) (by simp [htu]),
        z {t, v} (by simp [insert_subset_iff]) (by simp [htv]),
        z {t, w} (by simp [insert_subset_iff]) (by simp [htw]),
        z {u, v} (by simp [insert_subset_iff]) (by simp [huv]),
        z {u, w} (by simp [insert_subset_iff]) (by simp [huw]),
        z {v, w} (by simp [insert_subset_iff]) (by simp [hvw]),
        z {s, t, u, v} (by simp [insert_subset_iff])
          (by simp [hst, hsu, hsv, htu, htv, huv, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, t, u, w} (by simp [insert_subset_iff])
          (by simp [hst, hsu, hsw, htu, htw, huw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, t, v, w} (by simp [insert_subset_iff])
          (by simp [hst, hsv, hsw, htv, htw, hvw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, u, v, w} (by simp [insert_subset_iff])
          (by simp [hsu, hsv, hsw, huv, huw, hvw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {t, u, v, w} (by simp [insert_subset_iff])
          (by simp [htu, htv, htw, huv, huw, hvw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff])]
      ring
    · push Not at hE
      obtain ⟨E0, hE0U, hE0e, hE0c⟩ := hE
      have z : ∀ B, B ⊆ {s, t, u, v, w} → ¬ Even B.card → quadE q α β γ δ B = 0 := by
        intro B h1 h2
        refine hD B (hA B h1) ?_
        by_contra hcB
        exact h2 ((hP E0 B hE0c hcB).mp hE0e)
      have hod' := hod
      rw [z {s} (by simp) (by simp),
        z {t} (by simp) (by simp),
        z {u} (by simp) (by simp),
        z {v} (by simp) (by simp),
        z {w} (by simp) (by simp),
        z {s, t, u} (by simp [insert_subset_iff])
          (by simp [hst, hsu, htu, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, t, v} (by simp [insert_subset_iff])
          (by simp [hst, hsv, htv, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, t, w} (by simp [insert_subset_iff])
          (by simp [hst, hsw, htw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, u, v} (by simp [insert_subset_iff])
          (by simp [hsu, hsv, huv, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, u, w} (by simp [insert_subset_iff])
          (by simp [hsu, hsw, huw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, v, w} (by simp [insert_subset_iff])
          (by simp [hsv, hsw, hvw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {t, u, v} (by simp [insert_subset_iff])
          (by simp [htu, htv, huv, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {t, u, w} (by simp [insert_subset_iff])
          (by simp [htu, htw, huw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {t, v, w} (by simp [insert_subset_iff])
          (by simp [htv, htw, hvw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {u, v, w} (by simp [insert_subset_iff])
          (by simp [huv, huw, hvw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff]),
        z {s, t, u, v, w} subset_rfl
          (by simp [hst, hsu, hsv, hsw, htu, htv, htw, huv, huw, hvw, card_insert_of_notMem, Nat.even_iff, Nat.odd_iff])]
        at hod'
      linear_combination hod'
  have hΔ : α * δ - β * γ ≠ 0 := by simpa [gdet] using hg
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hΔ)) hqst hfin

end Rigid

/-! ## Project-local Mathlib supplement — vertex pullbacks with quadratic content -/

section VertexPull

/-- The coefficient weight of slot `k` in the summand of the pair `{a, b}` at the support `W`. -/
private def hqpM (α β γ δ : K) (W : Finset (Fin 8)) (a b k : Fin 8) : K :=
  if k ∈ W then (if k = a ∨ k = b then α else γ) else (if k = a ∨ k = b then β else δ)

private theorem hqpM_comm (α β γ δ : K) (W : Finset (Fin 8)) (a b k : Fin 8) :
    hqpM α β γ δ W a b k = hqpM α β γ δ W b a k := by
  simp only [hqpM, or_comm]

private theorem hqp_term_coeff_raw {U W : Finset (Fin 8)} (hW : W ⊆ U) {s t : Fin 8}
    (hst : s ≠ t) (hs : s ∈ U) (ht : t ∈ U) (α β γ δ : K) :
    (((C α * X s + C β) * (C α * X t + C β)) *
        ∏ u ∈ U \ {s, t}, (C γ * X u + C δ) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent W) = ∏ k ∈ U, hqpM α β γ δ W s t k := by
  set p : Fin 8 → K := fun k ↦ if k = s ∨ k = t then α else γ
  set r : Fin 8 → K := fun k ↦ if k = s ∨ k = t then β else δ
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ U := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hprod : ((C α * X s + C β) * (C α * X t + C β)) * ∏ u ∈ U \ {s, t}, (C γ * X u + C δ) =
      ∏ k ∈ U, (C (p k) * X k + C (r k) : MvPolynomial (Fin 8) K) := by
    rw [← prod_sdiff hsub, prod_pair hst, mul_comm]
    congr 1
    · exact prod_congr rfl fun k hk ↦ by
        have : ¬ (k = s ∨ k = t) := by
          simpa [mem_sdiff, mem_insert, mem_singleton] using (mem_sdiff.mp hk).2
        simp [p, r, this]
    · simp [p, r, hst.symm]
  rw [hprod, hqp_coeff_prod_affine, if_pos hW, hqp_prod_split hW]
  rfl

private theorem hqp_coeff_facePull_raw {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (α β γ δ : K) {W : Finset (Fin 8)} (hW : W ⊆ U) :
    (facePull U (fun _ ↦ (α, β, γ, δ)) (quadPoly q)).coeff (Multiaffine.squarefreeExponent W) =
      ∑ a, ∑ b, if a < b then q a b * ∏ k ∈ U, hqpM α β γ δ W a b k else 0 := by
  rw [facePull_quadPoly hU, coeff_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [coeff_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  split_ifs with h
  · by_cases hq : q a b = 0
    · simp [hq]
    · obtain ⟨ha, hb⟩ := hU a b hq
      rw [mul_assoc (C _), coeff_C_mul, hqp_term_coeff_raw hW h.ne ha hb]
  · simp

private theorem hqp_prod_M_pair {U W : Finset (Fin 8)} {s t a b : Fin 8} (hst : s ≠ t)
    (hs : s ∈ U) (ht : t ∈ U) (hab : (a = s ∧ b = t) ∨ (a = t ∧ b = s)) (α β γ δ : K) :
    ∏ k ∈ U, hqpM α β γ δ W a b k = hqpM α β γ δ W a b s * hqpM α β γ δ W a b t *
      ∏ k ∈ (U.erase s).erase t, (if k ∈ W then γ else δ) := by
  have hts : t ∈ U.erase s := mem_erase.mpr ⟨hst.symm, ht⟩
  rw [← mul_prod_erase U _ hs, ← mul_prod_erase _ _ hts, mul_assoc]
  congr 2
  refine prod_congr rfl fun k hk ↦ ?_
  have h1 := ne_of_mem_erase hk
  have h2 := ne_of_mem_erase (mem_of_mem_erase hk)
  have : ¬ (k = a ∨ k = b) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  simp only [hqpM, this, if_false]

private theorem hqp_prod_M_zero {U W : Finset (Fin 8)} {a b k : Fin 8} (hk : k ∈ U)
    (hka : k ≠ a) (hkb : k ≠ b) (α β γ δ : K) (h0 : (if k ∈ W then γ else δ) = 0) :
    ∏ j ∈ U, hqpM α β γ δ W a b j = 0 :=
  prod_eq_zero hk (by simp only [hqpM, hka, hkb, or_self, if_false]; exact h0)

private theorem hqp_M_point {U W : Finset (Fin 8)} {s t : Fin 8} (hst : s ≠ t) (hs : s ∈ U)
    (ht : t ∈ U) (α β γ δ : K)
    (hz : ∀ k ∈ ({s, t} : Finset (Fin 8)), (if k ∈ W then γ else δ) = 0) (a b : Fin 8) :
    ∏ k ∈ U, hqpM α β γ δ W a b k =
      (hqpM α β γ δ W s t s * hqpM α β γ δ W s t t *
        ∏ k ∈ (U.erase s).erase t, (if k ∈ W then γ else δ)) *
      ((if a = s then 1 else 0) * (if b = t then 1 else 0) +
        (if a = t then 1 else 0) * (if b = s then 1 else 0)) := by
  by_cases h1 : a = s ∧ b = t
  · obtain ⟨rfl, rfl⟩ := h1
    rw [hqp_prod_M_pair hst hs ht (Or.inl ⟨rfl, rfl⟩)]
    simp [hst, Ne.symm hst]
  by_cases h2 : a = t ∧ b = s
  · obtain ⟨rfl, rfl⟩ := h2
    rw [hqp_prod_M_pair hst hs ht (Or.inr ⟨rfl, rfl⟩), hqpM_comm _ _ _ _ _ b a b,
      hqpM_comm _ _ _ _ _ b a a]
    simp [hst, Ne.symm hst]
  have hi : ((if a = s then (1 : K) else 0) * (if b = t then 1 else 0) +
      (if a = t then 1 else 0) * (if b = s then 1 else 0)) = 0 := by
    by_cases ha : a = s <;> by_cases hb : b = t <;> by_cases ha' : a = t <;>
      by_cases hb' : b = s <;> simp_all
  rw [hi, mul_zero]
  by_cases hsab : s = a ∨ s = b
  · have hta : t ≠ a := by
      rintro rfl; rcases hsab with rfl | rfl
      · exact hst rfl
      · exact h2 ⟨rfl, rfl⟩
    have htb : t ≠ b := by
      rintro rfl; rcases hsab with rfl | rfl
      · exact h1 ⟨rfl, rfl⟩
      · exact hst rfl
    exact hqp_prod_M_zero ht hta htb _ _ _ _ (hz t (by simp))
  · push Not at hsab
    exact hqp_prod_M_zero hs hsab.1 hsab.2 _ _ _ _ (hz s (by simp))

/-- The coefficient of a face pullback of a quadratic form at a support `W` that sees only the
pair `{s, t}`. -/
private theorem hqp_coeff_single {U W : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hW : W ⊆ U)
    {s t : Fin 8} (hst : s ≠ t) (hs : s ∈ U) (ht : t ∈ U) (α β γ δ : K)
    (hz : ∀ k ∈ ({s, t} : Finset (Fin 8)), (if k ∈ W then γ else δ) = 0) :
    (facePull U (fun _ ↦ (α, β, γ, δ)) (quadPoly q)).coeff (Multiaffine.squarefreeExponent W) =
      (hqpM α β γ δ W s t s * hqpM α β γ δ W s t t *
        ∏ k ∈ (U.erase s).erase t, (if k ∈ W then γ else δ)) * q s t := by
  rw [hqp_coeff_facePull_raw hU α β γ δ hW, ← hqp_sum_pair hsym hst]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a < b
  · simp only [hab, if_true]
    rw [hqp_M_point hst hs ht α β γ δ hz a b]
  · simp only [hab, if_false]

private theorem hqp_card_seven : ({7}ᶜ : Finset (Fin 8)).card = 7 := by decide

private theorem hqp_card_rest {s t : Fin 8} (hst : s ≠ t) (hs : s ≠ 7) (ht : t ≠ 7) :
    (((({7}ᶜ : Finset (Fin 8)).erase s).erase t)).card = 5 := by
  have hsU : s ∈ ({7}ᶜ : Finset (Fin 8)) := by simpa using hs
  have htU : t ∈ (({7}ᶜ : Finset (Fin 8)).erase s) := mem_erase.mpr ⟨hst.symm, by simpa using ht⟩
  rw [card_erase_of_mem htU, card_erase_of_mem hsU, hqp_card_seven]

private theorem hqp_erase_erase (U : Finset (Fin 8)) (s t : Fin 8) :
    (U.erase s).erase t = U \ {s, t} := by
  ext k; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]; tauto

private theorem hqp_supp7 {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (h7 : ∀ s, q s 7 = 0) :
    ∀ s t, q s t ≠ 0 → s ∈ ({7}ᶜ : Finset (Fin 8)) ∧ t ∈ ({7}ᶜ : Finset (Fin 8)) := by
  intro s t h
  refine ⟨?_, ?_⟩
  · simp only [mem_compl, mem_singleton]
    rintro rfl; exact h (by rw [hsym]; exact h7 t)
  · simp only [mem_compl, mem_singleton]
    rintro rfl; exact h (h7 s)

/-- The pair coefficient of the face factor when `γ = 0`. -/
private theorem hqp_coeff_c0 {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (h7 : ∀ s, q s 7 = 0) (α β δ : K) {s t : Fin 8} (hst : s ≠ t) (hs : s ≠ 7) (ht : t ≠ 7) :
    (facePull {7}ᶜ (fun _ ↦ (α, β, 0, δ)) (quadPoly q)).coeff
        (Multiaffine.squarefreeExponent {s, t}) = α ^ 2 * δ ^ 5 * q s t := by
  have hsU : s ∈ ({7}ᶜ : Finset (Fin 8)) := by simpa using hs
  have htU : t ∈ ({7}ᶜ : Finset (Fin 8)) := by simpa using ht
  have hW : ({s, t} : Finset (Fin 8)) ⊆ {7}ᶜ := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  rw [hqp_coeff_single hsym (hqp_supp7 hsym h7) hW hst hsU htU α β 0 δ (fun k hk ↦ by simp [hk])]
  have hrest : ∏ k ∈ (({7}ᶜ : Finset (Fin 8)).erase s).erase t,
      (if k ∈ ({s, t} : Finset (Fin 8)) then (0 : K) else δ) = δ ^ 5 := by
    rw [prod_congr rfl fun k hk ↦ by
      have h1 := ne_of_mem_erase hk
      have h2 := ne_of_mem_erase (mem_of_mem_erase hk)
      have : k ∉ ({s, t} : Finset (Fin 8)) := by simp [h1, h2]
      rw [if_neg this], prod_const, hqp_card_rest hst hs ht]
  have e1 : hqpM α β 0 δ {s, t} s t s = α := by simp [hqpM]
  have e2 : hqpM α β 0 δ {s, t} s t t = α := by simp [hqpM]
  rw [hrest, e1, e2]
  ring

/-- The co-pair coefficient of the face factor when `δ = 0`. -/
private theorem hqp_coeff_d0 {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (h7 : ∀ s, q s 7 = 0) (α β γ : K) {s t : Fin 8} (hst : s ≠ t) (hs : s ≠ 7) (ht : t ≠ 7) :
    (facePull {7}ᶜ (fun _ ↦ (α, β, γ, 0)) (quadPoly q)).coeff
        (Multiaffine.squarefreeExponent (({7}ᶜ : Finset (Fin 8)) \ {s, t})) =
      β ^ 2 * γ ^ 5 * q s t := by
  have hsU : s ∈ ({7}ᶜ : Finset (Fin 8)) := by simpa using hs
  have htU : t ∈ ({7}ᶜ : Finset (Fin 8)) := by simpa using ht
  rw [hqp_coeff_single hsym (hqp_supp7 hsym h7) sdiff_subset hst hsU htU α β γ 0
    (fun k hk ↦ by simp [hk])]
  have hrest : ∏ k ∈ (({7}ᶜ : Finset (Fin 8)).erase s).erase t,
      (if k ∈ ({7}ᶜ : Finset (Fin 8)) \ {s, t} then γ else (0 : K)) = γ ^ 5 := by
    rw [prod_congr rfl fun k hk ↦ by
      have h1 := ne_of_mem_erase hk
      have h2 := ne_of_mem_erase (mem_of_mem_erase hk)
      have h3 := mem_of_mem_erase (mem_of_mem_erase hk)
      have : k ∈ ({7}ᶜ : Finset (Fin 8)) \ {s, t} := by simp_all
      rw [if_pos this], prod_const, hqp_card_rest hst hs ht]
  have e1 : hqpM α β γ 0 (({7}ᶜ : Finset (Fin 8)) \ {s, t}) s t s = β := by simp [hqpM]
  have e2 : hqpM α β γ 0 (({7}ᶜ : Finset (Fin 8)) \ {s, t}) s t t = β := by simp [hqpM]
  rw [hrest, e1, e2]
  ring

private theorem hqp_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hqp_polyMA_affine (k : Fin 8) (c d : K) :
    PolyMA (C c * X k + C d : MvPolynomial (Fin 8) K) := fun v ↦
  (hqp_degreeOf_affine v k c d).trans (by split_ifs <;> omega)

private theorem hqp_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := hqp_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem hqp_sqExp_singleton (k : Fin 8) :
    Multiaffine.squarefreeExponent ({k} : Finset (Fin 8)) = Finsupp.single k 1 := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases h : v = k
  · simp [h]
  · simp [h, Ne.symm h]

private theorem hqp_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem hqp_coeff_affine_one (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent {k}) = c := by
  have hne : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  rw [hqp_sqExp_singleton]
  simp [MvPolynomial.coeff_C, hne]

private theorem hqp_coeff_affine_zero (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent ∅) = d := by
  rw [hqp_sqExp_empty]
  simp [MvPolynomial.coeff_C]

private theorem hqp_facePull_affine (k : Fin 8) (c d : K) (μ : Fin 8 → K × K × K × K) :
    facePull {k} μ (C c * X k + C d) =
      C (c * (μ k).1 + d * (μ k).2.2.1) * X k + C (c * (μ k).2.1 + d * (μ k).2.2.2) := by
  have hpow : ({k} : Finset (Fin 8)).powerset = {∅, {k}} := Finset.val_inj.mp rfl
  rw [facePull, hpow, sum_insert (by simp), sum_singleton, hqp_coeff_affine_one,
    hqp_coeff_affine_zero, sdiff_empty, sdiff_self]
  simp only [bot_eq_empty, prod_empty, prod_singleton, mul_one, map_add, map_mul]
  ring

/-- **Vertex pullbacks via the face pullback**: for `q` with zero row `7`,
`cubePull (X₇ B_q) g = (α X₇ + β) · facePull U₇ g B_q`. Any field. Project-local. -/
theorem cubePull_vertexQuad_facePull {q : Fin 8 → Fin 8 → K} (h7 : ∀ s, q s 7 = 0)
    (α β γ δ : K) :
    cubePull (vertexQuad q) (fun _ ↦ (α, β, γ, δ)) =
      (C α * X 7 + C β) * facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (quadPoly q) := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 + C 0 := by simp
  have hA : PolyMA (X 7 : MvPolynomial (Fin 8) K) := hX ▸ hqp_polyMA_affine 7 1 0
  have hAU : (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} := hX ▸ hqp_vars_affine 7 1 0
  rw [vertexQuad, cubePull_mul_of_disjoint hA (hqp_polyMA_quadPoly q) hAU
    (vars_quadPoly_subset h7) disjoint_compl_right, union_compl, compl_univ,
    prod_empty, mul_one, hX, hqp_facePull_affine]
  simp

/-- **Diagonal vertex pullback**: for `q` symmetric with zero row `7`,
`cubePull (X₇ B_q) (α, 0, 0, δ) = α³ δ⁵ · X₇ B_q`. Project-local. -/
theorem cubePull_vertexQuad_diag {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (h7 : ∀ s, q s 7 = 0) (α δ : K) :
    cubePull (vertexQuad q) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 3 * δ ^ 5) * vertexQuad q := by
  rw [cubePull_vertexQuad_facePull h7, facePull_quadPoly (hqp_supp7 hsym h7), vertexQuad,
    quadPoly]
  simp only [mul_sum, map_zero, zero_mul, zero_add, add_zero]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hqp_supp7 hsym h7 s t hq
      have hs7 : s ≠ 7 := by simpa using hs
      have ht7 : t ≠ 7 := by simpa using ht
      have hc : (({7}ᶜ : Finset (Fin 8)) \ {s, t}).card = 5 := by
        rw [← hqp_card_rest h.ne hs7 ht7, hqp_erase_erase]
      rw [prod_const, hc]
      simp only [map_mul, map_pow]
      ring
  · simp

/-- **Anti-diagonal vertex pullback**: for `q` symmetric with zero row `7`,
`cubePull (X₇ B_q) (0, β, γ, 0) = β³ γ⁵ · antiQuad q`. Project-local. -/
theorem cubePull_vertexQuad_anti {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (h7 : ∀ s, q s 7 = 0) (β γ : K) :
    cubePull (vertexQuad q) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 3 * γ ^ 5) * antiQuad q := by
  rw [cubePull_vertexQuad_facePull h7, facePull_quadPoly (hqp_supp7 hsym h7), antiQuad]
  simp only [mul_sum, map_zero, zero_mul, zero_add, add_zero]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hqp_supp7 hsym h7 s t hq
      have hs7 : s ≠ 7 := by simpa using hs
      have ht7 : t ≠ 7 := by simpa using ht
      have hc : (({7}ᶜ : Finset (Fin 8)) \ {s, t}).card = 5 := by
        rw [← hqp_card_rest h.ne hs7 ht7, hqp_erase_erase]
      rw [prod_mul_distrib, prod_const, hc]
      simp only [map_mul, map_pow]
      ring
  · simp

/-- Squarefree coefficients of `(α X₇ + β) · F` with `vars F ⊆ U₇`, at `T` and at `T ∪ {7}`. -/
private theorem hqp_coeff_seven_mul {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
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
  have hc := coeff_mul_of_disjoint (hqp_polyMA_affine 7 α β) hF (hqp_vars_affine 7 α β) hFv
    disjoint_compl_right (K := K)
  rw [hc, hc, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)),
    ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1, e2, e3, e4,
    hqp_coeff_affine_zero, hqp_coeff_affine_one]
  exact ⟨rfl, rfl⟩

/-- Parity purity of `(α X₇ + β) · F` kills one of `β F_T`, `α F_T`. -/
private theorem hqp_parity_seven {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
    (hFv : F.vars ⊆ {7}ᶜ) {α β : K} (hP : ParityPure ((C α * X 7 + C β) * F))
    {T : Finset (Fin 8)} (hT : T ⊆ {7}ᶜ) :
    β * F.coeff (Multiaffine.squarefreeExponent T) = 0 ∨
      α * F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  obtain ⟨c1, c2⟩ := hqp_coeff_seven_mul hF hFv α β hT
  by_contra h
  push Not at h
  have h7 : (7 : Fin 8) ∉ T := fun h ↦ by simpa using hT h
  have := hP T (insert 7 T) (c1 ▸ h.1) (c2 ▸ h.2)
  rw [card_insert_of_notMem h7, Nat.even_add_one] at this
  tauto

/-- **Sign-homogeneous vertex pullbacks with quadratic content** (characteristic zero): for
`QuadData q`, `gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (X₇ B_q) g` sign-homogeneous, either
`β = γ = 0` and the pullback is `α³ δ⁵ · X₇ B_q`, or `α = δ = 0` and it is
`β³ γ⁵ · antiQuad q`. Project-local. -/
theorem signHom_pull_vertexQuad [CharZero K] {q : Fin 8 → Fin 8 → K} (hq : QuadData q)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (vertexQuad q) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0 ∧
        cubePull (vertexQuad q) (fun _ ↦ g) = C (g.1 ^ 3 * g.2.2.2 ^ 5) * vertexQuad q) ∨
      (g.1 = 0 ∧ g.2.2.2 = 0 ∧
        cubePull (vertexQuad q) (fun _ ↦ g) = C (g.2.1 ^ 3 * g.2.2.1 ^ 5) * antiQuad q) := by
  obtain ⟨hsym, hdiag, h7, s, t, hqst⟩ := hq
  have hMA : PolyMA (C κ * cubePull (vertexQuad q) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg ⊢
  rw [cubePull_vertexQuad_facePull h7] at hPP
  set F := facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (quadPoly q) with hFdef
  have hF : PolyMA F := polyMA_facePull _ _ _
  have hFv : F.vars ⊆ {7}ᶜ := vars_facePull_subset _ _ _
  have hA0 : (C α * X 7 + C β : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h
    have h1 : α = 0 := by simpa [h] using (hqp_coeff_affine_one 7 α β).symm
    have h0 : β = 0 := by simpa [h] using (hqp_coeff_affine_zero 7 α β).symm
    apply hg
    rw [h1, h0]; ring
  have hFP : ParityPure F := parityPure_right_of_mul (hqp_polyMA_affine 7 α β) hF
    (hqp_vars_affine 7 α β) hFv disjoint_compl_right hPP hA0
  have hq0 : q ≠ 0 := fun h ↦ hqst (by rw [h]; rfl)
  have hcd := c_eq_zero_or_d_eq_zero_of_parityPure_quad (by rw [hqp_card_seven]; omega)
    hsym hdiag (hqp_supp7 hsym h7) hq0 (α := α) (β := β) (γ := γ) (δ := δ)
    (by simpa [gdet] using hg) hFP
  have hst : s ≠ t := fun h ↦ hqst (h ▸ hdiag s)
  obtain ⟨hsU, htU⟩ := hqp_supp7 hsym h7 s t hqst
  have hs7 : s ≠ 7 := by simpa using hsU
  have ht7 : t ≠ 7 := by simpa using htU
  rcases hcd with hc | hd
  · subst hc
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hsub : ({s, t} : Finset (Fin 8)) ⊆ {7}ᶜ := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    rcases hqp_parity_seven hF hFv hPP hsub with h0 | h0 <;>
      rw [hFdef, hqp_coeff_c0 hsym h7 α β δ hst hs7 ht7] at h0
    · have hβ : β = 0 := by simpa [hqst, hα, hδ] using h0
      subst hβ
      exact Or.inl ⟨rfl, rfl, cubePull_vertexQuad_diag hsym h7 α δ⟩
    · exact absurd h0 (by simp [hqst, hα, hδ])
  · subst hd
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    rcases hqp_parity_seven hF hFv hPP (sdiff_subset (t := {s, t})) with h0 | h0 <;>
      rw [hFdef, hqp_coeff_d0 hsym h7 α β γ hst hs7 ht7] at h0
    · exact absurd h0 (by simp [hqst, hβ, hγ])
    · have hα : α = 0 := by simpa [hqst, hβ, hγ] using h0
      subst hα
      exact Or.inr ⟨rfl, rfl, cubePull_vertexQuad_anti hsym h7 β γ⟩

end VertexPull

/-! ## Project-local Mathlib supplement — the vertex family with quadratic content -/

section VertexClosed

private theorem hqp_vq_refl (q : Fin 8 → Fin 8 → K) : VQOrbit q q :=
  ⟨1, one_ne_zero, Or.inl (by funext s t; ring)⟩

private theorem hqp_vq_smul {q b : Fin 8 → Fin 8 → K} (h : VQOrbit q b) {c : K} (hc : c ≠ 0) :
    VQOrbit q fun s t ↦ c * b s t := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨c * r, mul_ne_zero hc hr, Or.inl (by funext s t; ring)⟩
  · exact ⟨c * r, mul_ne_zero hc hr, Or.inr (Or.inl (by funext s t; ring))⟩
  · exact ⟨c * r, mul_ne_zero hc hr, Or.inr (Or.inr (Or.inl (by funext s t; ring)))⟩
  · exact ⟨c * r, mul_ne_zero hc hr, Or.inr (Or.inr (Or.inr (by funext s t; ring)))⟩

private theorem hqp_vq_rho {q b : Fin 8 → Fin 8 → K} (h : VQOrbit q b) :
    VQOrbit q fun s t ↦ b (Symmetry.gen 2 s) (Symmetry.gen 2 t) := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨r, hr, Or.inr (Or.inr (Or.inl rfl))⟩
  · refine ⟨r, hr, Or.inr (Or.inr (Or.inr ?_))⟩
    funext s t; simp only [hqp_chi_rho]
  · refine ⟨r, hr, Or.inl ?_⟩
    funext s t; simp only [hqp_rho_rho]
  · refine ⟨r, hr, Or.inr (Or.inl ?_)⟩
    funext s t; simp only [hqp_rho_rho, hqp_chi_rho]

private theorem hqp_vq_negchi {q b : Fin 8 → Fin 8 → K} (h : VQOrbit q b) :
    VQOrbit q fun s t ↦ -(checkerboard s * checkerboard t * b s t) := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inl (by funext s t; ring))⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inl ?_⟩
    funext s t
    linear_combination (-r * q s t * (checkerboard t * checkerboard t)) * hqp_chi_sq (K := K) s +
      (-r * q s t) * hqp_chi_sq (K := K) t
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inr (by funext s t; ring)))⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inl ?_))⟩
    funext s t
    linear_combination
      (-r * q (Symmetry.gen 2 s) (Symmetry.gen 2 t) * (checkerboard t * checkerboard t)) *
        hqp_chi_sq (K := K) s + (-r * q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) *
          hqp_chi_sq (K := K) t

/-- **Members of the vertex family are multi-affine** (for `QuadData q`). Project-local. -/
theorem polyMA_of_vqFamily {q : Fin 8 → Fin 8 → K} (hq : QuadData q) (R : MvPolynomial (Fin 8) K)
    (hR : vqFamily q R) : PolyMA R := by
  obtain ⟨b, hb, rfl⟩ := hR
  exact polyMA_vertexQuad (quadData_of_vqOrbit hq hb).2.2.1

private theorem hqp_twist_C {P P' : MvPolynomial (Fin 8) K}
    (h : twist checkerboard (evalP P) = evalP P') (c : K) :
    twist checkerboard (evalP (C c * P)) = evalP (C c * P') := by
  funext f
  have := congrFun h f
  simp only [twist, evalP, eval_mul, eval_C] at this ⊢
  rw [this]

private theorem hqp_cond {q b : Fin 8 → Fin 8 → K} (hq : QuadData q) (hb : VQOrbit q b)
    (e : Bool) :
    ∃ b', VQOrbit q b' ∧ cond e (rename (Symmetry.gen 2) (vertexQuad b)) (vertexQuad b) =
      vertexQuad b' := by
  cases e
  · exact ⟨b, hb, rfl⟩
  · exact ⟨_, hqp_vq_rho hb, rename_vertexQuad (quadData_of_vqOrbit hq hb).1⟩

/-- **The vertex family with quadratic content is twist-closed** (characteristic zero,
`QuadData q`). Project-local. -/
theorem twistClosed_vqFamily [CharZero K] {q : Fin 8 → Fin 8 → K} (hq : QuadData q) :
    TwistClosed (vqFamily q) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hRP
  obtain ⟨b', hb', hsrc⟩ := hqp_cond hq hb e
  rw [hsrc] at hsign ht
  have hd' := quadData_of_vqOrbit hq (hqp_vq_negchi hb')
  refine ⟨_, ⟨_, hqp_vq_negchi hb', rfl⟩, ?_⟩
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexQuad (quadData_of_vqOrbit hq hb') hg hκ hsign with
    ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 3 * δ ^ 5 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hqp_twist_C (twist_vertexQuad b')] at ht
    refine ⟨κ * (α ^ 3 * δ ^ 5), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_vertexQuad hd'.2.2.1)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · simp only at h1 h2 heq
    subst h1 h2
    rw [heq, ← mul_assoc, ← C_mul,
      hqp_twist_C (twist_antiQuad (quadData_of_vqOrbit hq hb').2.2.1), C_mul, mul_assoc,
      ← cubePull_vertexQuad_anti hd'.1 hd'.2.2.1] at ht
    refine ⟨κ, hκ, false, (0, β, γ, 0), hg, ?_⟩
    rw [Bool.cond_false]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end VertexClosed

/-! ## Vertex cubics with quadratic content modulo the declared relation -/

section VertexIff

private theorem hqp_vertexQuad_smul (c : K) (b : Fin 8 → Fin 8 → K) :
    vertexQuad (fun s t ↦ c * b s t) = C c * vertexQuad b := by
  simp only [vertexQuad, quadPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · rw [C_mul]; ring
  · simp

private theorem hqp_neg_vertexQuad (b : Fin 8 → Fin 8 → K) (f : Fin 8 → K) :
    evalP (vertexQuad b) (fun j ↦ -f j) = -1 * evalP (vertexQuad b) f := by
  simp only [evalP, vertexQuad, quadPoly, map_mul, map_sum, eval_X, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp <;> ring

private theorem hqp_step_smul {b : Fin 8 → Fin 8 → K} (h7 : ∀ s, b s 7 = 0) {c : K}
    (hc : c ≠ 0) :
    U0DeclEquiv (evalP (vertexQuad b)) (evalP (vertexQuad fun s t ↦ c * b s t)) := by
  rw [hqp_vertexQuad_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexQuad h7),
    multiAffine_evalP (hqp_polyMA_C_mul (polyMA_vertexQuad h7) c), Or.inl ⟨c, hc, ?_⟩⟩
  funext f
  simp [evalP]

private theorem hqp_step_rho {b : Fin 8 → Fin 8 → K} (hsym : ∀ s t, b s t = b t s)
    (h7 : ∀ s, b s 7 = 0) :
    U0DeclEquiv (evalP (vertexQuad b))
      (evalP (vertexQuad fun s t ↦ b (Symmetry.gen 2 s) (Symmetry.gen 2 t))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexQuad h7),
    multiAffine_evalP (polyMA_vertexQuad (fun s ↦ by exact h7 (Symmetry.gen 2 s))),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_vertexQuad hsym])))⟩

private theorem hqp_step_twist {b : Fin 8 → Fin 8 → K} (h7 : ∀ s, b s 7 = 0) :
    U0DeclEquiv (evalP (vertexQuad b))
      (evalP (vertexQuad fun s t ↦ -(checkerboard s * checkerboard t * b s t))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexQuad h7),
    multiAffine_evalP (polyMA_vertexQuad (fun s ↦ by simp [h7])),
    Or.inr (Or.inr (Or.inr ⟨(twist_vertexQuad b).symm, -1, by norm_num,
      hqp_neg_vertexQuad b⟩))⟩

/-- The coefficient of `X_s X_t X₇` in a vertex cubic. -/
private theorem hqp_coeff_vertexQuad_pair {b : Fin 8 → Fin 8 → K} (hsym : ∀ s t, b s t = b t s)
    (h7 : ∀ s, b s 7 = 0) {s t : Fin 8} (hst : s ≠ t) (hs : s ≠ 7) (ht : t ≠ 7) :
    (vertexQuad b).coeff (Multiaffine.squarefreeExponent (insert 7 {s, t})) = b s t := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 + C 0 := by simp
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ {7}ᶜ := by
    intro k hk; simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simpa
  rw [vertexQuad, hX, (hqp_coeff_seven_mul (hqp_polyMA_quadPoly b) (vars_quadPoly_subset h7) 1 0
    hsub).2, one_mul, coeff_quadPoly hsym hst]

/-- `antiQuad` has no squarefree coefficient at supports of size below five. -/
private theorem hqp_coeff_antiQuad_small (b : Fin 8 → Fin 8 → K) {S : Finset (Fin 8)}
    (hS : S.card < 5) : (antiQuad b).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  rw [antiQuad, coeff_sum]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [coeff_sum]
  refine sum_eq_zero fun c _ ↦ ?_
  split_ifs
  · rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, if_neg]
    intro h
    have h1 := congrArg card (Multiaffine.squarefreeExponent_injective h)
    have h2 := le_card_sdiff ({a, c} : Finset (Fin 8)) ({7}ᶜ : Finset (Fin 8))
    have h3 := card_le_two (a := a) (b := c)
    rw [hqp_card_seven] at h2
    omega
  · simp

/-- **Vertex cubics with quadratic content modulo the declared relation** (characteristic zero):
for `QuadData q` and `QuadData q'`, `X₇ · B_q` and `X₇ · B_{q'}` are declared-equivalent iff
`VQOrbit q q'` (a nonzero multiple of `q`, `χ ⊗ χ · q`, `q ∘ (ρ × ρ)` or `χ ⊗ χ · q ∘ (ρ × ρ)`).
Project-local; one kind of the reducible list, not a classification of reducible forms, not
O2-complete, not a BHCC statement. -/
theorem u0DeclEquiv_vertexQuad_iff [CharZero K] {q q' : Fin 8 → Fin 8 → K} (hq : QuadData q)
    (hq' : QuadData q') :
    U0DeclEquiv (evalP (vertexQuad q)) (evalP (vertexQuad q')) ↔ VQOrbit q q' := by
  constructor
  · intro h
    obtain ⟨R, ⟨b, hb, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_vqFamily hq)
      (twistClosed_vqFamily hq) ⟨q, hqp_vq_refl q, rfl⟩ h
    obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
    obtain ⟨b', hb', hsrc⟩ := hqp_cond hq hb e
    rw [hsrc] at hE
    have hdb := quadData_of_vqOrbit hq hb'
    have hsign : SignHom (evalP (C κ * cubePull (vertexQuad b') (fun _ ↦ g))) :=
      hE ▸ signHom_vertexQuad q'
    obtain ⟨hsym', hdiag', h7', s0, t0, hq0⟩ := hq'
    obtain ⟨α, β, γ, δ⟩ := g
    rcases signHom_pull_vertexQuad hdb hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
    · simp only at h1 h2 heq
      subst h1 h2
      simp only [gdet, mul_zero, sub_zero] at hg
      have hc : κ * (α ^ 3 * δ ^ 5) ≠ 0 := by
        simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
      rw [heq, ← mul_assoc, ← C_mul] at hE
      have hab : q' = fun s t ↦ κ * (α ^ 3 * δ ^ 5) * b' s t := by
        funext s t
        by_cases hst : s = t
        · subst hst; simp [hdiag', hdb.2.1]
        by_cases ht : t = 7
        · subst ht; simp [h7', hdb.2.2.1]
        by_cases hs : s = 7
        · subst hs; rw [hsym', h7', hdb.1, hdb.2.2.1, mul_zero]
        have e1 := congrArg
          (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (insert 7 {s, t}))) hE
        simp only [coeff_C_mul] at e1
        rwa [hqp_coeff_vertexQuad_pair hsym' h7' hst hs ht,
          hqp_coeff_vertexQuad_pair hdb.1 hdb.2.2.1 hst hs ht] at e1
      rw [hab]
      exact hqp_vq_smul hb' hc
    · simp only at h1 h2 heq
      subst h1 h2
      rw [heq] at hE
      exfalso
      have hst : s0 ≠ t0 := fun h ↦ hq0 (h ▸ hdiag' s0)
      have ht : t0 ≠ 7 := fun h ↦ hq0 (h ▸ h7' s0)
      have hs : s0 ≠ 7 := fun h ↦ hq0 (by rw [h, hsym']; exact h7' t0)
      have e1 := congrArg
        (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (insert 7 {s0, t0}))) hE
      simp only [coeff_C_mul] at e1
      rw [hqp_coeff_vertexQuad_pair hsym' h7' hst hs ht, hqp_coeff_antiQuad_small, mul_zero,
        mul_zero] at e1
      · exact hq0 e1
      · have : (insert 7 ({s0, t0} : Finset (Fin 8))).card ≤ 3 :=
          (card_insert_le _ _).trans (by have := card_le_two (a := s0) (b := t0); omega)
        omega
  · have dchi := quadData_of_vqOrbit hq (hqp_vq_negchi (hqp_vq_refl q))
    have drho := quadData_of_vqOrbit hq (hqp_vq_rho (hqp_vq_refl q))
    have drc := quadData_of_vqOrbit hq (hqp_vq_negchi (hqp_vq_rho (hqp_vq_refl q)))
    obtain ⟨hsym, -, h7, -⟩ := hq
    clear hq'
    rintro ⟨r, hr, rfl | rfl | rfl | rfl⟩
    · exact hqp_step_smul h7 hr
    · have e : (fun s t ↦ r * (checkerboard s * checkerboard t * q s t)) =
          fun s t ↦ -r * (fun s t ↦ -(checkerboard s * checkerboard t * q s t)) s t := by
        funext s t; ring
      rw [e]
      exact Relation.EqvGen.trans _ _ _ (hqp_step_twist h7)
        (hqp_step_smul dchi.2.2.1 (neg_ne_zero.mpr hr))
    · exact Relation.EqvGen.trans _ _ _ (hqp_step_rho hsym h7)
        (hqp_step_smul (b := fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t))
          drho.2.2.1 hr)
    · have e : (fun s t ↦ r * (checkerboard s * checkerboard t *
            q (Symmetry.gen 2 s) (Symmetry.gen 2 t))) =
          fun s t ↦ -r * (fun s t ↦ -(checkerboard s * checkerboard t *
            (fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) s t)) s t := by
        funext s t; ring
      rw [e]
      exact Relation.EqvGen.trans _ _ _ (hqp_step_rho hsym h7)
        (Relation.EqvGen.trans _ _ _
          (hqp_step_twist (b := fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) drho.2.2.1)
          (hqp_step_smul (b := fun s t ↦ -(checkerboard s * checkerboard t *
            (fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) s t)) drc.2.2.1
            (neg_ne_zero.mpr hr)))

end VertexIff

end

end IntegrableSystems.CubeType.HomRedQuadPull
