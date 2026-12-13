module

public import IntegrableSystems.Classification.CubeTypeHomRedQuadPull

/-!
# The top-edge kernel with quadratic content

Blueprint chapter `Classification_CubeTypeHomRedEdgeQuad` (queue Q18, O2-E (b2)).

Scope: one kind of the reducible list, the cubic forms `(p X_e + X₇) · B` with `e ∈ {4,5,6}`,
`p ≠ 0` and `B` a nonzero quadratic form in the six slots `U_e = univ \ {e, 7}` (top-edge
kernel × quadratic content); characteristic zero where stated. Classes are `(e, p, q)` up to a
nonzero scalar on `q`, the reversal `ρ` on `(e, q)`, and the checkerboard `χ ⊗ χ` on `q` jointly
with `p ↦ -p`. Not a classification of reducible forms, not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedEdgeQuad

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul
    facePull_edgeKernel)
open IntegrableSystems.CubeType.HomRedQuadPull
  (quadPoly coeff_quadPoly coeff_quadPoly_of_card_ne rename_quadPoly facePull_quadPoly
    c_eq_zero_or_d_eq_zero_of_parityPure_quad)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — edge quadrics with quadratic content -/

section Defs

/-- **Row sums** `r_s = ∑_t q_{st}` of a coefficient matrix. Project-local (Q18). -/
def rowSum (q : Fin 8 → Fin 8 → K) (s : Fin 8) : K := ∑ t, q s t

/-- **The pair total** `τ = ∑_{s<t} q_{st}`. Project-local (Q18). -/
def quadTot (q : Fin 8 → Fin 8 → K) : K := ∑ s, ∑ t, if s < t then q s t else 0

/-- **Edge cubics with quadratic content** `(p X_e + X₇) · quadPoly q`. Project-local (Q18). -/
def edgeQuad (e : Fin 8) (p : K) (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  (C p * X e + X 7) * quadPoly q

/-- **The anti-diagonal quadratic shape on `U`**: `∑_{s<t} q_{st} X_{U \ {s,t}}`.
Project-local (Q18). -/
def antiQuadOn (U : Finset (Fin 8)) (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  ∑ s, ∑ t, if s < t then C (q s t) * ∏ u ∈ U \ {s, t}, X u else 0

/-- **The anti-diagonal edge shape** `(X_e + p X₇) · antiQuadOn U_e q` (degree five).
Project-local (Q18). -/
def antiEdgeQuad (e : Fin 8) (p : K) (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  (X e + C p * X 7) * antiQuadOn {e, 7}ᶜ q

/-- **Edge data with quadratic content**: `e ∈ {4,5,6}`, `p ≠ 0`, `q` symmetric with zero
diagonal and zero rows `e`, `7`, and some entry nonzero. Project-local (Q18). -/
def QuadEData (e : Fin 8) (p : K) (q : Fin 8 → Fin 8 → K) : Prop :=
  (e = 4 ∨ e = 5 ∨ e = 6) ∧ p ≠ 0 ∧ (∀ s t, q s t = q t s) ∧ (∀ s, q s s = 0) ∧
    (∀ s, q s e = 0) ∧ (∀ s, q s 7 = 0) ∧ ∃ s t, q s t ≠ 0

/-- **The edge orbit with quadratic content**: `(e', p', q')` is `(e, p, c q)`,
`(e, -p, c χ⊗χ q)`, `(ρ e, p, c q ∘ (ρ × ρ))` or `(ρ e, -p, c χ⊗χ q ∘ (ρ × ρ))`, `c ≠ 0`.
Project-local (Q18). -/
def EQOrbit (e : Fin 8) (p : K) (q : Fin 8 → Fin 8 → K) (e' : Fin 8) (p' : K)
    (q' : Fin 8 → Fin 8 → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧
    ((e' = e ∧ p' = p ∧ q' = fun s t ↦ c * q s t) ∨
      (e' = e ∧ p' = -p ∧ q' = fun s t ↦ c * (checkerboard s * checkerboard t * q s t)) ∨
      (e' = Symmetry.gen 2 e ∧ p' = p ∧
        q' = fun s t ↦ c * q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) ∨
      (e' = Symmetry.gen 2 e ∧ p' = -p ∧
        q' = fun s t ↦ c * (checkerboard s * checkerboard t *
          q (Symmetry.gen 2 s) (Symmetry.gen 2 t))))

/-- **The edge family with quadratic content**: the edge cubics of the data in
`EQOrbit e p q`. Project-local (Q18). -/
def eqFamily (e : Fin 8) (p : K) (q : Fin 8 → Fin 8 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ e' p' q', EQOrbit e p q e' p' q' ∧ R = edgeQuad e' p' q'

end Defs

section Helpers

private theorem heq_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem heq_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := heq_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem heq_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem heq_kernel_eq (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) =
      (C k11 * X e + C k7) * (C 1 * X 7 + C 0) + (C ke * X e + C k0) := by
  simp only [map_one, map_zero, one_mul, add_zero]; ring

private theorem heq_polyMA_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    PolyMA (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) := by
  rw [heq_kernel_eq]
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_mul_le v _ _).trans ?_)
    ((heq_degreeOf_affine v e ke k0).trans (by split_ifs <;> omega)))
  have h1 := heq_degreeOf_affine v e k11 k7
  have h2 := heq_degreeOf_affine v 7 (1 : K) 0
  by_cases hv : e = v
  · have : ¬ (7 : Fin 8) = v := fun h ↦ he (hv.trans h.symm)
    simp only [hv, this, ↓reduceIte] at h1 h2 ⊢
    omega
  · simp only [hv, ↓reduceIte] at h1
    split_ifs at h2 <;> omega

private theorem heq_vars_kernel (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).vars ⊆
      {e, 7} := by
  rw [heq_kernel_eq]
  refine (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset ?_ ?_))
    ((heq_vars_affine e ke k0).trans ?_))
  · exact (heq_vars_affine e k11 k7).trans (by simp)
  · exact (heq_vars_affine 7 1 0).trans (by simp)
  · simp

private theorem heq_edge_kernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K) = C 0 * X e * X 7 + C p * X e + C 1 * X 7 + C 0 := by
  simp

private theorem heq_polyMA_edgeKernel {e : Fin 8} (he : e ≠ 7) (p : K) :
    PolyMA (C p * X e + X 7 : MvPolynomial (Fin 8) K) := by
  rw [heq_edge_kernel]; exact heq_polyMA_kernel he _ _ _ _

private theorem heq_vars_edgeKernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K).vars ⊆ {e, 7} := by
  rw [heq_edge_kernel]; exact heq_vars_kernel e _ _ _ _

private theorem heq_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

/-- Squarefree coefficients of the edge kernel. -/
private theorem heq_coeff_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K)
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
    rw [heq_sqExp_empty]; rfl
  rw [mul_assoc, hXX, hX e, hX 7, hC k0, C_mul_monomial, C_mul_monomial, C_mul_monomial,
    mul_one, mul_one, mul_one, heq_coeff_add, heq_coeff_add, heq_coeff_add, coeff_monomial,
    coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem heq_union_inter {Y X T : Finset (Fin 8)} (hX : X ⊆ Y) (hT : T ⊆ Yᶜ) :
    (X ∪ T) ∩ Y = X ∧ (X ∪ T) ∩ Yᶜ = T := by
  constructor <;> ext k <;> simp only [mem_inter, mem_union, mem_compl] <;>
    have h1 := @hX k <;> have h2 := @hT k <;> simp only [mem_compl] at h2 <;> tauto

/-- Coefficients of `Q · F` for the edge kernel `Q` and `vars F ⊆ U_e`. -/
private theorem heq_coeff_kernel_mul {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hFv : F.vars ⊆ {e, 7}ᶜ) (k11 ke k7 k0 : K) {X' T : Finset (Fin 8)}
    (hX : X' ⊆ {e, 7}) (hT : T ⊆ {e, 7}ᶜ) :
    ((C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0) * F).coeff
        (Multiaffine.squarefreeExponent (X' ∪ T)) =
      (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent X') * F.coeff (Multiaffine.squarefreeExponent T) := by
  obtain ⟨e1, e2⟩ := heq_union_inter hX hT
  rw [coeff_mul_of_disjoint (heq_polyMA_kernel he _ _ _ _) hF (heq_vars_kernel e _ _ _ _) hFv
    disjoint_compl_right, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1,
    e2]

private theorem heq_kc_empty {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent ∅) = k0 := by
  rw [heq_coeff_kernel he]; simp

private theorem heq_kc_e {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {e}) = ke := by
  rw [heq_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {e} := fun h ↦ by
    have : (7 : Fin 8) ∈ ({e} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this).symm
  have h2 : ({7} : Finset (Fin 8)) ≠ {e} := fun h ↦ he (singleton_injective h).symm
  simp [h1, h2]

private theorem heq_kc_7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {7}) = k7 := by
  rw [heq_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {7} := fun h ↦ by
    have : e ∈ ({7} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this)
  have h2 : ({e} : Finset (Fin 8)) ≠ {7} := fun h ↦ he (singleton_injective h)
  simp [h1, h2]

private theorem heq_kc_e7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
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
  rw [heq_coeff_kernel he]
  simp [h1, h2, h3]

private theorem heq_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem heq_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem heq_polyMA_quadPoly (q : Fin 8 → Fin 8 → K) : PolyMA (quadPoly q) := by
  refine heq_polyMA_sum _ _ fun s _ ↦ heq_polyMA_sum _ _ fun t _ ↦ ?_
  split_ifs with h
  · have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {s, t}
    rw [IntegrableSystems.CubeType.HomRedDecl.mono, prod_pair h.ne] at this
    exact heq_polyMA_C_mul this _
  · intro v; simp

private theorem heq_vars_quadPoly {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) : (quadPoly q).vars ⊆ U := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun s _ ↦ ?_)
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun t _ ↦ ?_)
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      rw [vars_C_mul _ hq]
      refine (vars_mul _ _).trans (union_subset ?_ ?_) <;> rw [vars_X]
      · exact singleton_subset_iff.mpr hs
      · exact singleton_subset_iff.mpr ht
  · simp

/-- Zero rows `e`, `7` and symmetry put the support of `q` in `U_e`. -/
private theorem heq_supp {e : Fin 8} {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hqe : ∀ s, q s e = 0) (hq7 : ∀ s, q s 7 = 0) :
    ∀ s t, q s t ≠ 0 → s ∈ ({e, 7}ᶜ : Finset (Fin 8)) ∧ t ∈ ({e, 7}ᶜ : Finset (Fin 8)) := by
  intro s t h
  simp only [mem_compl, mem_insert, mem_singleton, not_or]
  refine ⟨⟨fun h' ↦ h ?_, fun h' ↦ h ?_⟩, ⟨fun h' ↦ h ?_, fun h' ↦ h ?_⟩⟩
  · rw [hsym, h']; exact hqe t
  · rw [hsym, h']; exact hq7 t
  · rw [h']; exact hqe s
  · rw [h']; exact hq7 s

private theorem heq_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem heq_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem heq_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

private theorem heq_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem heq_rho_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Symmetry.gen 2 e = 4 ∨ Symmetry.gen 2 e = 5 ∨ Symmetry.gen 2 e = 6 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem heq_ne7 {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem heq_card_edge {e : Fin 8} (he : e ≠ 7) :
    ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by
  rw [card_compl, card_pair he]; rfl

/-- `∑_s ∑_t G s t = ∑_{s<t} (G s t + G t s)` when the diagonal of `G` vanishes. -/
private theorem heq_sum_split {M : Type*} [AddCommMonoid M] (G : Fin 8 → Fin 8 → M)
    (hG : ∀ s, G s s = 0) :
    ∑ s, ∑ t, G s t = ∑ s, ∑ t, if s < t then G s t + G t s else 0 := by
  have e : ∀ s t, G s t = (if s < t then G s t else 0) + (if t < s then G s t else 0) := by
    intro s t
    rcases lt_trichotomy s t with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [hG]
    · simp [h, not_lt.mpr h.le]
  rw [sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ e s t]
  simp only [sum_add_distrib]
  rw [show (∑ s, ∑ t, if t < s then G s t else 0) = ∑ s, ∑ t, if s < t then G t s else 0 from
    sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

end Helpers

/-! ## Elementary facts -/

section Basic

/-- **The coefficient of `X₇ X_s X_t`** in an edge cubic with quadratic content is `q_{st}`
(`s ≠ t` in `U_e`). Any field. Project-local. -/
theorem coeff_edgeQuad_seven {e : Fin 8} (he : e ≠ 7) (p : K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hqe : ∀ s, q s e = 0) (hq7 : ∀ s, q s 7 = 0) {s t : Fin 8}
    (hst : s ≠ t) (hs : s ∈ ({e, 7}ᶜ : Finset (Fin 8))) (ht : t ∈ ({e, 7}ᶜ : Finset (Fin 8))) :
    (edgeQuad e p q).coeff (Multiaffine.squarefreeExponent ({7} ∪ {s, t})) = q s t := by
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ {e, 7}ᶜ :=
    insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
  rw [edgeQuad, heq_edge_kernel, heq_coeff_kernel_mul he (heq_polyMA_quadPoly q)
    (heq_vars_quadPoly (heq_supp hsym hqe hq7)) _ _ _ _ (by simp) hsub, heq_kc_7 he,
    coeff_quadPoly hsym hst, one_mul]

/-- **The coefficient of `X_e X_s X_t`** in an edge cubic with quadratic content is `p q_{st}`
(`s ≠ t` in `U_e`). Any field. Project-local. -/
theorem coeff_edgeQuad_edge {e : Fin 8} (he : e ≠ 7) (p : K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hqe : ∀ s, q s e = 0) (hq7 : ∀ s, q s 7 = 0) {s t : Fin 8}
    (hst : s ≠ t) (hs : s ∈ ({e, 7}ᶜ : Finset (Fin 8))) (ht : t ∈ ({e, 7}ᶜ : Finset (Fin 8))) :
    (edgeQuad e p q).coeff (Multiaffine.squarefreeExponent ({e} ∪ {s, t})) = p * q s t := by
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ {e, 7}ᶜ :=
    insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
  rw [edgeQuad, heq_edge_kernel, heq_coeff_kernel_mul he (heq_polyMA_quadPoly q)
    (heq_vars_quadPoly (heq_supp hsym hqe hq7)) _ _ _ _ (by simp) hsub, heq_kc_e he,
    coeff_quadPoly hsym hst]

/-- **Edge cubics with quadratic content are multi-affine** (`e ≠ 7`, `q` symmetric with zero
rows `e`, `7`). Project-local. -/
theorem polyMA_edgeQuad {e : Fin 8} (he : e ≠ 7) (p : K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hqe : ∀ s, q s e = 0) (hq7 : ∀ s, q s 7 = 0) :
    PolyMA (edgeQuad e p q) :=
  polyMA_mul_of_disjoint (heq_polyMA_edgeKernel he p) (heq_polyMA_quadPoly q)
    (heq_vars_edgeKernel e p) (heq_vars_quadPoly (heq_supp hsym hqe hq7)) disjoint_compl_right

/-- **Edge cubics with quadratic content are sign-homogeneous** (`ε = -1`; homogeneous of
degree three). Project-local. -/
theorem signHom_edgeQuad (e : Fin 8) (p : K) (q : Fin 8 → Fin 8 → K) :
    SignHom (evalP (edgeQuad e p q)) := by
  refine ⟨-1, fun f ↦ ?_⟩
  simp only [evalP, edgeQuad, quadPoly, map_mul, map_add, map_sum, eval_X, eval_C, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp <;> ring

/-- **Renaming by the reversal**: `rename ρ (edgeQuad e p q) = edgeQuad (ρ e) p (q ∘ (ρ × ρ))`
for symmetric `q`. Project-local. -/
theorem rename_edgeQuad (e : Fin 8) (p : K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) :
    rename (Symmetry.gen 2) (edgeQuad e p q) =
      edgeQuad (Symmetry.gen 2 e) p fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t) := by
  have h7 : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  rw [edgeQuad, map_mul, rename_quadPoly hsym, edgeQuad]
  simp only [map_add, map_mul, rename_C, rename_X, h7]

/-- **The checkerboard twist of an edge cubic** (`e ∈ {4,5,6}`):
`twist χ (edgeQuad e p q) = edgeQuad e (-p) q^χ`, `q^χ_{st} = -χ_s χ_t q_{st}`. Project-local. -/
theorem twist_edgeQuad {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    (q : Fin 8 → Fin 8 → K) :
    twist checkerboard (evalP (edgeQuad e p q)) =
      evalP (edgeQuad e (-p) fun s t ↦ -(checkerboard s * checkerboard t * q s t)) := by
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
  funext f
  simp only [twist, evalP, edgeQuad, quadPoly, map_mul, map_add, map_sum, eval_X, eval_C, mul_sum,
    hce, hc7]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · simp only [map_mul, eval_C, eval_X]; ring
  · simp

/-- `∏_{u ∈ U_e \ {s,t}} χ_u = -χ_s χ_t` for `e ∈ {4,5,6}` and distinct `s, t ∈ U_e`. -/
private theorem heq_prod_sdiff_chi {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {s t : Fin 8}
    (hst : s ≠ t) (hs : s ∈ ({e, 7}ᶜ : Finset (Fin 8))) (ht : t ∈ ({e, 7}ᶜ : Finset (Fin 8))) :
    ∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ {s, t}, (checkerboard u : K) =
      -(checkerboard s * checkerboard t) := by
  have he7 := heq_ne7 he
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have hU : ∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), (checkerboard u : K) = -1 := by
    have huniv : ∏ u, (checkerboard u : K) = 1 := by
      simp [Fin.prod_univ_eight, checkerboard]
    have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
    have h := prod_compl_mul_prod ({e, 7} : Finset (Fin 8)) (fun u ↦ (checkerboard u : K))
    rw [prod_pair he7, hce, hc7, huniv] at h
    linear_combination -h
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ {e, 7}ᶜ :=
    insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
  have h2 := prod_sdiff hsub (f := fun u ↦ (checkerboard u : K))
  rw [hU, prod_pair hst] at h2
  linear_combination (checkerboard s * checkerboard t : K) * h2 -
    (∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ {s, t}, (checkerboard u : K)) *
      (checkerboard t * checkerboard t) * heq_chi_sq (K := K) s -
    (∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ {s, t}, (checkerboard u : K)) * heq_chi_sq (K := K) t

/-- **The checkerboard twist of the anti-diagonal edge shape** (`e ∈ {4,5,6}`, `q` symmetric
with zero rows `e`, `7`): `twist χ (antiEdgeQuad e p q) = antiEdgeQuad e (-p) q^χ`.
Project-local. -/
theorem twist_antiEdgeQuad {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) (hqe : ∀ s, q s e = 0)
    (hq7 : ∀ s, q s 7 = 0) :
    twist checkerboard (evalP (antiEdgeQuad e p q)) =
      evalP (antiEdgeQuad e (-p) fun s t ↦ -(checkerboard s * checkerboard t * q s t)) := by
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
  funext f
  have hA : eval (fun j ↦ checkerboard j * f j) (antiQuadOn {e, 7}ᶜ q) =
      eval f (antiQuadOn {e, 7}ᶜ fun s t ↦ -(checkerboard s * checkerboard t * q s t)) := by
    simp only [antiQuadOn, map_sum]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · simp only [map_mul, eval_C, map_prod, eval_X]
      by_cases hq : q s t = 0
      · simp [hq]
      · obtain ⟨hs, ht⟩ := heq_supp hsym hqe hq7 s t hq
        rw [prod_mul_distrib, heq_prod_sdiff_chi he h.ne hs ht]
        ring
    · simp
  simp only [twist, evalP, antiEdgeQuad, eval_mul] at hA ⊢
  rw [hA]
  simp only [map_add, map_mul, eval_X, eval_C, hce, hc7]
  ring

/-- **`EQOrbit` preserves `QuadEData`**. Project-local. -/
theorem quadEData_of_eqOrbit {e e' : Fin 8} {p p' : K} {q q' : Fin 8 → Fin 8 → K}
    (hd : QuadEData e p q) (h : EQOrbit e p q e' p' q') : QuadEData e' p' q' := by
  obtain ⟨he, hp, hsym, hdiag, hqe, hq7, s, t, hst⟩ := hd
  have r7 : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  obtain ⟨c, hc, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨he, hp, fun a b ↦ by simp only [hsym a b], fun a ↦ by simp [hdiag],
      fun a ↦ by simp [hqe], fun a ↦ by simp [hq7], s, t, mul_ne_zero hc hst⟩
  · refine ⟨he, neg_ne_zero.mpr hp, fun a b ↦ by simp only [hsym a b]; ring,
      fun a ↦ by simp [hdiag], fun a ↦ by simp [hqe], fun a ↦ by simp [hq7], s, t, ?_⟩
    exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero (heq_chi_ne_zero s) (heq_chi_ne_zero t)) hst)
  · refine ⟨heq_rho_edge he, hp, fun a b ↦ by simp only [hsym (Symmetry.gen 2 a)],
      fun a ↦ by simp [hdiag], fun a ↦ by simp [heq_rho_rho, hqe], fun a ↦ by simp [r7, hq7],
      Symmetry.gen 2 s, Symmetry.gen 2 t, ?_⟩
    simp only [heq_rho_rho]; exact mul_ne_zero hc hst
  · refine ⟨heq_rho_edge he, neg_ne_zero.mpr hp,
      fun a b ↦ by simp only [hsym (Symmetry.gen 2 a)]; ring, fun a ↦ by simp [hdiag],
      fun a ↦ by simp [heq_rho_rho, hqe], fun a ↦ by simp [r7, hq7],
      Symmetry.gen 2 s, Symmetry.gen 2 t, ?_⟩
    simp only [heq_rho_rho, heq_chi_rho]
    exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero (heq_chi_ne_zero s) (heq_chi_ne_zero t)) hst)

/-- **The row sums add up to twice the pair total**: `∑_s r_s = 2 τ` (`q` symmetric with zero
diagonal). Any field. Project-local. -/
theorem sum_rowSum {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hdiag : ∀ s, q s s = 0) : ∑ s, rowSum q s = 2 * quadTot q := by
  simp only [rowSum, quadTot]
  rw [heq_sum_split q hdiag, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · rw [← hsym s t]; ring
  · simp

end Basic

/-! ## Project-local Mathlib supplement — boundary face pullbacks of quadratic forms -/

section Boundary

private theorem heq_erase_erase (U : Finset (Fin 8)) (s t : Fin 8) :
    (U.erase s).erase t = U \ {s, t} := by
  ext k; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]; tauto

/-- **Face pullback of quadratic content at `γ = 0`**: for `q` symmetric with zero diagonal and
supported on pairs in `U`, `facePull U (α, β, 0, δ) B = δ^(|U|-2) (α² B + α β L_r + β² τ)`.
Any field. Project-local. -/
theorem facePull_quadPoly_c0 {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (α β δ : K) :
    facePull U (fun _ ↦ (α, β, 0, δ)) (quadPoly q) =
      C (δ ^ (U.card - 2)) * (C (α ^ 2) * quadPoly q + C (α * β) * linPoly (rowSum q) +
        C (β ^ 2 * quadTot q)) := by
  have hL : linPoly (rowSum q) = ∑ s, ∑ t, if s < t then C (q s t) * (X s + X t) else 0 := by
    simp only [linPoly, rowSum, map_sum, sum_mul]
    rw [heq_sum_split (fun s t ↦ C (q s t) * X s) (fun s ↦ by simp [hdiag])]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · rw [← hsym s t]; ring
    · rfl
  have hT : (C (β ^ 2 * quadTot q) : MvPolynomial (Fin 8) K) =
      ∑ s, ∑ t, if s < t then C (β ^ 2) * C (q s t) else 0 := by
    rw [quadTot, map_mul, map_sum, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  rw [facePull_quadPoly hU, hL, hT, quadPoly]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ U :=
        insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
      have hc : (U \ {s, t}).card = U.card - 2 := by
        rw [card_sdiff_of_subset hsub, card_pair h.ne]
      simp only [map_zero, zero_mul, zero_add]
      rw [prod_const, hc]
      simp only [map_mul, map_pow]
      ring
  · simp

/-- **Face pullback of quadratic content at `δ = 0`**: for `q` symmetric with zero diagonal and
supported on pairs in `U`, `facePull U (α, β, γ, 0) B =
γ^(|U|-2) (β² antiQuadOn U q + α β ∑_u r_u X_{U \ {u}} + α² τ X_U)`. Any field. Project-local. -/
theorem facePull_quadPoly_d0 {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (α β γ : K) :
    facePull U (fun _ ↦ (α, β, γ, 0)) (quadPoly q) =
      C (γ ^ (U.card - 2)) * (C (β ^ 2) * antiQuadOn U q +
        C (α * β) * ∑ u, C (rowSum q u) * ∏ k ∈ U \ {u}, X k +
        C (α ^ 2 * quadTot q) * ∏ k ∈ U, X k) := by
  have hR : (∑ u, C (rowSum q u) * ∏ k ∈ U \ {u}, X k : MvPolynomial (Fin 8) K) =
      ∑ s, ∑ t, if s < t then C (q s t) * (∏ k ∈ U \ {s}, X k + ∏ k ∈ U \ {t}, X k)
        else 0 := by
    simp only [rowSum, map_sum, sum_mul]
    rw [heq_sum_split (fun s t ↦ C (q s t) * ∏ k ∈ U \ {s}, X k) (fun s ↦ by simp [hdiag])]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · rw [← hsym s t]; ring
    · rfl
  have hT : (C (α ^ 2 * quadTot q) * ∏ k ∈ U, X k : MvPolynomial (Fin 8) K) =
      ∑ s, ∑ t, if s < t then C (α ^ 2) * C (q s t) * ∏ k ∈ U, X k else 0 := by
    rw [quadTot, map_mul, map_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [map_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  rw [facePull_quadPoly hU, hR, hT, antiQuadOn]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ U :=
        insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
      have hc : (U \ {s, t}).card = U.card - 2 := by
        rw [card_sdiff_of_subset hsub, card_pair h.ne]
      have hts : t ∈ U.erase s := mem_erase.mpr ⟨h.ne.symm, ht⟩
      have hst : s ∈ U.erase t := mem_erase.mpr ⟨h.ne, hs⟩
      have hUs : (∏ k ∈ U \ {s}, X k : MvPolynomial (Fin 8) K) =
          X t * ∏ k ∈ U \ {s, t}, X k := by
        rw [sdiff_singleton_eq_erase, ← mul_prod_erase _ (fun k ↦ (X k : MvPolynomial (Fin 8) K))
          hts, heq_erase_erase]
      have hUt : (∏ k ∈ U \ {t}, X k : MvPolynomial (Fin 8) K) =
          X s * ∏ k ∈ U \ {s, t}, X k := by
        rw [sdiff_singleton_eq_erase, ← mul_prod_erase _ (fun k ↦ (X k : MvPolynomial (Fin 8) K))
          hst, heq_erase_erase, pair_comm]
      have hUU : (∏ k ∈ U, X k : MvPolynomial (Fin 8) K) =
          X s * (X t * ∏ k ∈ U \ {s, t}, X k) := by
        rw [← mul_prod_erase _ (fun k ↦ (X k : MvPolynomial (Fin 8) K)) hs,
          ← sdiff_singleton_eq_erase, hUs]
      simp only [map_zero, add_zero]
      rw [prod_mul_distrib, prod_const, hc, hUs, hUt, hUU]
      simp only [map_mul, map_pow]
      ring
  · simp

end Boundary

/-! ## Project-local Mathlib supplement — edge pullbacks with quadratic content -/

section Pull

/-- **Edge pullbacks via the face pullback**: for `e ≠ 7` and `q` symmetric with zero rows `e`,
`7`, `cubePull (edgeQuad e p q) g = K_g · facePull U_e g B` with the edge kernel `K_g` of
`facePull_edgeKernel`. Any field. Project-local. -/
theorem cubePull_edgeQuad_facePull {e : Fin 8} (he : e ≠ 7) (p : K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hqe : ∀ s, q s e = 0) (hq7 : ∀ s, q s 7 = 0)
    (α β γ δ : K) :
    cubePull (edgeQuad e p q) (fun _ ↦ (α, β, γ, δ)) =
      (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * δ + β * γ) * X e +
        C (p * β * γ + α * δ) * X 7 + C ((p + 1) * β * δ)) *
        facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (quadPoly q) := by
  rw [edgeQuad, cubePull_mul_of_disjoint (heq_polyMA_edgeKernel he p) (heq_polyMA_quadPoly q)
    (heq_vars_edgeKernel e p) (heq_vars_quadPoly (heq_supp hsym hqe hq7)) disjoint_compl_right,
    union_compl, compl_univ, prod_empty, mul_one, facePull_edgeKernel he]

private theorem heq_card_four {e : Fin 8} (he : e ≠ 7) :
    ({e, 7}ᶜ : Finset (Fin 8)).card - 2 = 4 := by
  rw [heq_card_edge he]

/-- **Diagonal edge pullback**: `cubePull (edgeQuad e p q) (α, 0, 0, δ) = α³ δ⁵ · edgeQuad e p q`.
Any field. Project-local. -/
theorem cubePull_edgeQuad_diag {e : Fin 8} (he : e ≠ 7) (p : K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0) (hqe : ∀ s, q s e = 0)
    (hq7 : ∀ s, q s 7 = 0) (α δ : K) :
    cubePull (edgeQuad e p q) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 3 * δ ^ 5) * edgeQuad e p q := by
  rw [cubePull_edgeQuad_facePull he p hsym hqe hq7,
    facePull_quadPoly_c0 hsym hdiag (heq_supp hsym hqe hq7), heq_card_four he, edgeQuad]
  simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  simp only [map_mul, map_pow]
  ring

/-- **Anti-diagonal edge pullback**: `cubePull (edgeQuad e p q) (0, β, γ, 0) =
β³ γ⁵ · antiEdgeQuad e p q`. Any field. Project-local. -/
theorem cubePull_edgeQuad_anti {e : Fin 8} (he : e ≠ 7) (p : K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0) (hqe : ∀ s, q s e = 0)
    (hq7 : ∀ s, q s 7 = 0) (β γ : K) :
    cubePull (edgeQuad e p q) (fun _ ↦ (0, β, γ, 0)) =
      C (β ^ 3 * γ ^ 5) * antiEdgeQuad e p q := by
  rw [cubePull_edgeQuad_facePull he p hsym hqe hq7,
    facePull_quadPoly_d0 hsym hdiag (heq_supp hsym hqe hq7), heq_card_four he, antiEdgeQuad]
  simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  simp only [map_mul, map_pow]
  ring

/-- **The exceptional stratum at `γ = 0`**: for `e ≠ 7`, `q` symmetric with zero diagonal and
zero rows `e`, `7`, all row sums zero and `τ = 0`,
`cubePull (edgeQuad e (-1) q) (α, β, 0, δ) = α³ δ⁵ · edgeQuad e (-1) q`. Any field.
Project-local. -/
theorem cubePull_edgeQuad_exceptional {e : Fin 8} (he : e ≠ 7) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0) (hqe : ∀ s, q s e = 0)
    (hq7 : ∀ s, q s 7 = 0) (hr : ∀ s, rowSum q s = 0) (hτ : quadTot q = 0) (α β δ : K) :
    cubePull (edgeQuad e (-1) q) (fun _ ↦ (α, β, 0, δ)) =
      C (α ^ 3 * δ ^ 5) * edgeQuad e (-1) q := by
  have hL : linPoly (rowSum q) = 0 := by simp [linPoly, hr]
  rw [cubePull_edgeQuad_facePull he (-1) hsym hqe hq7,
    facePull_quadPoly_c0 hsym hdiag (heq_supp hsym hqe hq7), heq_card_four he, edgeQuad, hL, hτ]
  simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, neg_add_cancel]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- **The exceptional stratum at `δ = 0`**: under the hypotheses of
`cubePull_edgeQuad_exceptional`, `cubePull (edgeQuad e (-1) q) (α, β, γ, 0) =
β³ γ⁵ · antiEdgeQuad e (-1) q`. Any field. Project-local. -/
theorem cubePull_edgeQuad_exceptional_anti {e : Fin 8} (he : e ≠ 7) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0) (hqe : ∀ s, q s e = 0)
    (hq7 : ∀ s, q s 7 = 0) (hr : ∀ s, rowSum q s = 0) (hτ : quadTot q = 0) (α β γ : K) :
    cubePull (edgeQuad e (-1) q) (fun _ ↦ (α, β, γ, 0)) =
      C (β ^ 3 * γ ^ 5) * antiEdgeQuad e (-1) q := by
  have hR : (∑ u, C (rowSum q u) * ∏ k ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ {u}, X k :
      MvPolynomial (Fin 8) K) = 0 := by simp [hr]
  rw [cubePull_edgeQuad_facePull he (-1) hsym hqe hq7,
    facePull_quadPoly_d0 hsym hdiag (heq_supp hsym hqe hq7), heq_card_four he, antiEdgeQuad, hR,
    hτ]
  simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, neg_add_cancel]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

end Pull

/-! ## Project-local Mathlib supplement — sign-homogeneous edge pullbacks -/

section Shapes

private theorem heq_coeff_prodX (S T : Finset (Fin 8)) :
    (∏ k ∈ S, X k : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent T) =
      if S = T then 1 else 0 := by
  rw [Multiaffine.prod_X_eq_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem heq_coeff_C_ne (c : K) {S : Finset (Fin 8)} (hS : S ≠ ∅) :
    (C c : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  rw [coeff_C, if_neg]
  intro h
  apply hS
  apply Multiaffine.squarefreeExponent_injective
  rw [heq_sqExp_empty]; exact h.symm

private theorem heq_coeff_linPoly (a : Fin 8 → K) (S : Finset (Fin 8)) :
    (linPoly a).coeff (Multiaffine.squarefreeExponent S) =
      ∑ s, if ({s} : Finset (Fin 8)) = S then a s else 0 := by
  rw [linPoly, coeff_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [show (X s : MvPolynomial (Fin 8) K) = ∏ k ∈ {s}, X k from (prod_singleton _ _).symm,
    coeff_C_mul, heq_coeff_prodX]
  split_ifs <;> simp

private theorem heq_coeff_linPoly_single (a : Fin 8 → K) (u : Fin 8) :
    (linPoly a).coeff (Multiaffine.squarefreeExponent {u}) = a u := by
  rw [heq_coeff_linPoly, sum_eq_single u]
  · simp
  · intro t _ ht
    have : ({t} : Finset (Fin 8)) ≠ {u} := fun h ↦ ht (singleton_injective h)
    simp [this]
  · simp

private theorem heq_coeff_linPoly_pair (a : Fin 8 → K) {s t : Fin 8} (hst : s ≠ t) :
    (linPoly a).coeff (Multiaffine.squarefreeExponent {s, t}) = 0 := by
  rw [heq_coeff_linPoly]
  refine sum_eq_zero fun u _ ↦ ?_
  rw [if_neg]
  intro h
  have := congrArg card h
  rw [card_singleton, card_pair hst] at this
  omega

/-- The coefficient of `antiQuadOn U q` at `U \ W` is that of `quadPoly q` at `W` (`W ⊆ U`). -/
private theorem heq_coeff_antiQuadOn {U W : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hW : W ⊆ U) :
    (antiQuadOn U q).coeff (Multiaffine.squarefreeExponent (U \ W)) =
      (quadPoly q).coeff (Multiaffine.squarefreeExponent W) := by
  simp only [antiQuadOn, quadPoly, coeff_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ U :=
        insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
      rw [show (X s * X t : MvPolynomial (Fin 8) K) = ∏ k ∈ {s, t}, X k from
        (prod_pair h.ne).symm, coeff_C_mul, coeff_C_mul, heq_coeff_prodX, heq_coeff_prodX]
      by_cases hw : ({s, t} : Finset (Fin 8)) = W
      · subst hw; simp
      · rw [if_neg hw, if_neg]
        intro h'
        apply hw
        rw [← Finset.sdiff_sdiff_eq_self hsub, h', Finset.sdiff_sdiff_eq_self hW]
  · simp

private theorem heq_coeff_R (U : Finset (Fin 8)) (r : Fin 8 → K) (T : Finset (Fin 8)) :
    (∑ u, C (r u) * ∏ k ∈ U \ {u}, X k : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent T) = ∑ u, if U \ {u} = T then r u else 0 := by
  rw [coeff_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [coeff_C_mul, heq_coeff_prodX]
  split_ifs <;> simp

private theorem heq_coeff_R_single {U : Finset (Fin 8)} (r : Fin 8 → K)
    (hr : ∀ u, u ∉ U → r u = 0) {u : Fin 8} (hu : u ∈ U) :
    (∑ u, C (r u) * ∏ k ∈ U \ {u}, X k : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent (U \ {u})) = r u := by
  rw [heq_coeff_R, sum_eq_single u]
  · simp
  · intro v _ hv
    by_cases hvU : v ∈ U
    · rw [if_neg]
      intro h
      have : v ∉ U \ {v} := by simp
      rw [h] at this
      exact this (mem_sdiff.mpr ⟨hvU, by simpa using hv⟩)
    · simp [hr v hvU]
  · simp

private theorem heq_coeff_R_pair {U : Finset (Fin 8)} (r : Fin 8 → K) {s t : Fin 8}
    (hst : s ≠ t) (hs : s ∈ U) (ht : t ∈ U) :
    (∑ u, C (r u) * ∏ k ∈ U \ {u}, X k : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent (U \ {s, t})) = 0 := by
  rw [heq_coeff_R]
  refine sum_eq_zero fun u _ ↦ ?_
  rw [if_neg]
  intro h
  have h1 : s ∉ U \ {u} := by rw [h]; simp
  have h2 : t ∉ U \ {u} := by rw [h]; simp
  simp only [mem_sdiff, mem_singleton, not_and, not_not] at h1 h2
  exact hst ((h1 hs).trans (h2 ht).symm)

private theorem heq_Fc0_pair {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (α β δ : K) {s t : Fin 8} (hst : s ≠ t) :
    (facePull U (fun _ ↦ (α, β, 0, δ)) (quadPoly q)).coeff
        (Multiaffine.squarefreeExponent {s, t}) = δ ^ (U.card - 2) * (α ^ 2 * q s t) := by
  rw [facePull_quadPoly_c0 hsym hdiag hU, coeff_C_mul, heq_coeff_add, heq_coeff_add, coeff_C_mul,
    coeff_C_mul, coeff_quadPoly hsym hst, heq_coeff_linPoly_pair _ hst,
    heq_coeff_C_ne _ (insert_ne_empty s {t})]
  ring

private theorem heq_Fc0_single {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (α β δ : K) (u : Fin 8) :
    (facePull U (fun _ ↦ (α, β, 0, δ)) (quadPoly q)).coeff
        (Multiaffine.squarefreeExponent {u}) = δ ^ (U.card - 2) * (α * β * rowSum q u) := by
  rw [facePull_quadPoly_c0 hsym hdiag hU, coeff_C_mul, heq_coeff_add, heq_coeff_add, coeff_C_mul,
    coeff_C_mul, coeff_quadPoly_of_card_ne q (by simp), heq_coeff_linPoly_single,
    heq_coeff_C_ne _ (singleton_ne_empty u)]
  ring

private theorem heq_Fd0_pair {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (α β γ : K) {s t : Fin 8} (hst : s ≠ t)
    (hs : s ∈ U) (ht : t ∈ U) :
    (facePull U (fun _ ↦ (α, β, γ, 0)) (quadPoly q)).coeff
        (Multiaffine.squarefreeExponent (U \ {s, t})) = γ ^ (U.card - 2) * (β ^ 2 * q s t) := by
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ U :=
    insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
  have hne : U ≠ U \ {s, t} := fun h ↦ by
    have : s ∈ U \ {s, t} := h ▸ hs
    simp at this
  rw [facePull_quadPoly_d0 hsym hdiag hU, coeff_C_mul, heq_coeff_add, heq_coeff_add, coeff_C_mul,
    coeff_C_mul, coeff_C_mul, heq_coeff_antiQuadOn hU hsub, coeff_quadPoly hsym hst,
    heq_coeff_R_pair _ hst hs ht, heq_coeff_prodX, if_neg hne]
  ring

private theorem heq_Fd0_single {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hr : ∀ u, u ∉ U → rowSum q u = 0) (α β γ : K)
    {u : Fin 8} (hu : u ∈ U) :
    (facePull U (fun _ ↦ (α, β, γ, 0)) (quadPoly q)).coeff
        (Multiaffine.squarefreeExponent (U \ {u})) = γ ^ (U.card - 2) * (α * β * rowSum q u) := by
  have hne : U ≠ U \ {u} := fun h ↦ by
    have : u ∈ U \ {u} := h ▸ hu
    simp at this
  rw [facePull_quadPoly_d0 hsym hdiag hU, coeff_C_mul, heq_coeff_add, heq_coeff_add, coeff_C_mul,
    coeff_C_mul, coeff_C_mul, heq_coeff_antiQuadOn hU (singleton_subset_iff.mpr hu),
    coeff_quadPoly_of_card_ne q (by simp), heq_coeff_R_single _ hr hu, heq_coeff_prodX,
    if_neg hne]
  ring

/-- Parity purity of `Q · F` compares the sizes of two supports with nonzero product
coefficients. -/
private theorem heq_parity_kernel {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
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
    (by rw [heq_coeff_kernel_mul he hF hFv _ _ _ _ hX1 hT1]; exact h1)
    (by rw [heq_coeff_kernel_mul he hF hFv _ _ _ _ hX2 hT2]; exact h2)
  rwa [card_union_of_disjoint d1, card_union_of_disjoint d2] at this

/-- Row sums vanish off `U_e` (zero rows `e`, `7`). -/
private theorem heq_rowSum_off {e : Fin 8} {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hqe : ∀ s, q s e = 0) (hq7 : ∀ s, q s 7 = 0) :
    ∀ u, u ∉ ({e, 7}ᶜ : Finset (Fin 8)) → rowSum q u = 0 := by
  intro u hu
  rw [mem_compl, not_not, mem_insert, mem_singleton] at hu
  refine sum_eq_zero fun t _ ↦ ?_
  rcases hu with rfl | rfl
  · rw [hsym]; exact hqe t
  · rw [hsym]; exact hq7 t

/-- **Sign-homogeneous edge pullbacks with quadratic content** (characteristic zero): for
`QuadEData e p q`, `gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (edgeQuad e p q) g` sign-homogeneous,
the pullback is `c · edgeQuad e p q` or `c · antiEdgeQuad e p q` for some `c ≠ 0` (a statement on
the image, not on `g`: see `cubePull_edgeQuad_exceptional`). Project-local. -/
theorem signHom_pull_edgeQuad [CharZero K] {e : Fin 8} {p : K} {q : Fin 8 → Fin 8 → K}
    (hd : QuadEData e p q) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (edgeQuad e p q) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (edgeQuad e p q) (fun _ ↦ g) = C c * edgeQuad e p q ∨
      cubePull (edgeQuad e p q) (fun _ ↦ g) = C c * antiEdgeQuad e p q) := by
  obtain ⟨he3, hp, hsym, hdiag, hqe, hq7, s, t, hqst⟩ := hd
  have he := heq_ne7 he3
  have hsupp := heq_supp hsym hqe hq7
  have hroff := heq_rowSum_off hsym hqe hq7
  have hMA : PolyMA (C κ * cubePull (edgeQuad e p q) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg
  rw [cubePull_edgeQuad_facePull he p hsym hqe hq7] at hPP
  set F := facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (quadPoly q) with hFdef
  have hF : PolyMA F := polyMA_facePull _ _ _
  have hFv : F.vars ⊆ {e, 7}ᶜ := vars_facePull_subset _ _ _
  have hQ0 : (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * δ + β * γ) * X e +
      C (p * β * γ + α * δ) * X 7 + C ((p + 1) * β * δ) : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro hQ
    have c1 : (p + 1) * α * γ = 0 := by
      have h := heq_kc_e7 he ((p + 1) * α * γ) (p * α * δ + β * γ)
        (p * β * γ + α * δ) ((p + 1) * β * δ)
      rw [hQ] at h; rw [← h]; simp
    have c2 : p * α * δ + β * γ = 0 := by
      have h := heq_kc_e he ((p + 1) * α * γ) (p * α * δ + β * γ)
        (p * β * γ + α * δ) ((p + 1) * β * δ)
      rw [hQ] at h; rw [← h]; simp
    have h0 : p * (α * δ - β * γ) ^ 2 = 0 := by
      linear_combination (p * β * γ + α * δ) * c2 - ((p + 1) * β * δ) * c1
    exact mul_ne_zero hp (pow_ne_zero 2 hg) h0
  have hFP : ParityPure F := parityPure_right_of_mul (heq_polyMA_kernel he _ _ _ _) hF
    (heq_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hQ0
  have hq0 : q ≠ 0 := fun h ↦ hqst (by rw [h]; rfl)
  have hcd := c_eq_zero_or_d_eq_zero_of_parityPure_quad (by rw [heq_card_edge he]; omega)
    hsym hdiag hsupp hq0 (α := α) (β := β) (γ := γ) (δ := δ) (by simpa [gdet] using hg) hFP
  have hst : s ≠ t := fun h ↦ hqst (h ▸ hdiag s)
  obtain ⟨hsU, htU⟩ := hsupp s t hqst
  have hpair : ({s, t} : Finset (Fin 8)) ⊆ {e, 7}ᶜ :=
    insert_subset_iff.mpr ⟨hsU, singleton_subset_iff.mpr htU⟩
  have hc4 := heq_card_four he
  have hτ : ∀ hr : ∀ u, rowSum q u = 0, quadTot q = 0 := fun hr ↦ by
    have h2 := sum_rowSum hsym hdiag
    simp only [hr, sum_const_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left two_ne_zero
  have s7 : ({7} : Finset (Fin 8)) ⊆ {e, 7} := by simp
  have se : ({e} : Finset (Fin 8)) ⊆ {e, 7} := by simp
  rcases hcd with hc | hd
  · subst hc
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have fst := heq_Fc0_pair hsym hdiag hsupp α β δ hst
    rw [hc4] at fst
    have hE : (C ((p + 1) * α * 0) * X e * X 7 + C (p * α * δ + β * 0) * X e +
        C (p * β * 0 + α * δ) * X 7 + C ((p + 1) * β * δ) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent {7}) * F.coeff (Multiaffine.squarefreeExponent {s, t}) ≠
          0 := by
      rw [heq_kc_7 he, hFdef, fst]; simp [hα, hδ, hqst]
    have o1 : (p + 1) * β * δ * (δ ^ 4 * (α ^ 2 * q s t)) = 0 := by
      by_contra hne
      have := heq_parity_kernel he hF hFv hPP s7 hpair (empty_subset _) hpair hE
        (by rw [heq_kc_empty he, hFdef, fst]; exact hne)
      rw [card_singleton, card_empty, card_pair hst] at this
      exact absurd this (by decide)
    have o2 : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), β * rowSum q u = 0 := by
      intro u hu
      have fu := heq_Fc0_single hsym hdiag hsupp α β δ u
      rw [hc4] at fu
      have hu1 : ({u} : Finset (Fin 8)) ⊆ {e, 7}ᶜ := singleton_subset_iff.mpr hu
      have : (p * β * 0 + α * δ) * (δ ^ 4 * (α * β * rowSum q u)) = 0 := by
        by_contra hne
        have := heq_parity_kernel he hF hFv hPP s7 hpair s7 hu1 hE
          (by rw [heq_kc_7 he, hFdef, fu]; exact hne)
        rw [card_singleton, card_singleton, card_pair hst] at this
        exact absurd this (by decide)
      have h' : (β * rowSum q u) * (α ^ 2 * δ ^ 5) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h').resolve_right (by simp [hα, hδ])
    have hc : α ^ 3 * δ ^ 5 ≠ 0 := by simp [hα, hδ]
    by_cases hβ : β = 0
    · subst hβ
      exact ⟨_, hc, Or.inl (cubePull_edgeQuad_diag he p hsym hdiag hqe hq7 α δ)⟩
    · have hp1 : p + 1 = 0 := by
        have : (p + 1) * (β * δ ^ 5 * α ^ 2 * q s t) = 0 := by linear_combination o1
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hδ, hα, hqst])
      have hr : ∀ u, rowSum q u = 0 := fun u ↦ by
        by_cases hu : u ∈ ({e, 7}ᶜ : Finset (Fin 8))
        · exact (mul_eq_zero.mp (o2 u hu)).resolve_left hβ
        · exact hroff u hu
      obtain rfl : p = -1 := by linear_combination hp1
      exact ⟨_, hc, Or.inl (cubePull_edgeQuad_exceptional he hsym hdiag hqe hq7 hr (hτ hr) α β δ)⟩
  · subst hd
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have fst := heq_Fd0_pair hsym hdiag hsupp α β γ hst hsU htU
    rw [hc4] at fst
    have hsd : ({e, 7}ᶜ : Finset (Fin 8)) \ {s, t} ⊆ {e, 7}ᶜ := sdiff_subset
    have hc4' : (({e, 7}ᶜ : Finset (Fin 8)) \ {s, t}).card = 4 := by
      rw [card_sdiff_of_subset hpair, card_pair hst, heq_card_edge he]
    have hE : (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * 0 + β * γ) * X e +
        C (p * β * γ + α * 0) * X 7 + C ((p + 1) * β * 0) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent {e}) *
          F.coeff (Multiaffine.squarefreeExponent (({e, 7}ᶜ : Finset (Fin 8)) \ {s, t})) ≠ 0 := by
      rw [heq_kc_e he, hFdef, fst]; simp [hβ, hγ, hqst]
    have o1 : (p + 1) * α * γ * (γ ^ 4 * (β ^ 2 * q s t)) = 0 := by
      by_contra hne
      have := heq_parity_kernel he hF hFv hPP se hsd subset_rfl hsd hE
        (by rw [heq_kc_e7 he, hFdef, fst]; exact hne)
      rw [hc4', card_pair he, card_singleton] at this
      exact absurd this (by decide)
    have o2 : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), α * rowSum q u = 0 := by
      intro u hu
      have fu := heq_Fd0_single hsym hdiag hsupp hroff α β γ hu
      rw [hc4] at fu
      have hu1 : ({e, 7}ᶜ : Finset (Fin 8)) \ {u} ⊆ {e, 7}ᶜ := sdiff_subset
      have hc5 : (({e, 7}ᶜ : Finset (Fin 8)) \ {u}).card = 5 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hu), card_singleton, heq_card_edge he]
      have : (p * α * 0 + β * γ) * (γ ^ 4 * (α * β * rowSum q u)) = 0 := by
        by_contra hne
        have := heq_parity_kernel he hF hFv hPP se hsd se hu1 hE
          (by rw [heq_kc_e he, hFdef, fu]; exact hne)
        rw [hc4', hc5, card_singleton] at this
        exact absurd this (by decide)
      have h' : (α * rowSum q u) * (β ^ 2 * γ ^ 5) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h').resolve_right (by simp [hβ, hγ])
    have hc : β ^ 3 * γ ^ 5 ≠ 0 := by simp [hβ, hγ]
    by_cases hα : α = 0
    · subst hα
      exact ⟨_, hc, Or.inr (cubePull_edgeQuad_anti he p hsym hdiag hqe hq7 β γ)⟩
    · have hp1 : p + 1 = 0 := by
        have : (p + 1) * (α * γ ^ 5 * β ^ 2 * q s t) = 0 := by linear_combination o1
        exact (mul_eq_zero.mp this).resolve_right (by simp [hβ, hγ, hα, hqst])
      have hr : ∀ u, rowSum q u = 0 := fun u ↦ by
        by_cases hu : u ∈ ({e, 7}ᶜ : Finset (Fin 8))
        · exact (mul_eq_zero.mp (o2 u hu)).resolve_left hα
        · exact hroff u hu
      obtain rfl : p = -1 := by linear_combination hp1
      exact ⟨_, hc, Or.inr
        (cubePull_edgeQuad_exceptional_anti he hsym hdiag hqe hq7 hr (hτ hr) α β γ)⟩

end Shapes

/-! ## Project-local Mathlib supplement — the twist-closed edge family with quadratic content -/

section Closed

/-- **`EQOrbit` is closed under nonzero scalars** on the coefficient matrix. Project-local. -/
theorem eqOrbit_smul {e e' : Fin 8} {p p' : K} {q b : Fin 8 → Fin 8 → K}
    (h : EQOrbit e p q e' p' b) {c : K} (hc : c ≠ 0) :
    EQOrbit e p q e' p' fun s t ↦ c * b s t := by
  obtain ⟨r, hr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨c * r, mul_ne_zero hc hr, Or.inl ⟨rfl, rfl, by funext s t; ring⟩⟩
  · exact ⟨c * r, mul_ne_zero hc hr, Or.inr (Or.inl ⟨rfl, rfl, by funext s t; ring⟩)⟩
  · exact ⟨c * r, mul_ne_zero hc hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by funext s t; ring⟩))⟩
  · exact ⟨c * r, mul_ne_zero hc hr, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by funext s t; ring⟩))⟩

/-- **`EQOrbit` is closed under the twist** `(e', p', b) ↦ (e', -p', -χ⊗χ b)`. Project-local. -/
theorem eqOrbit_negchi {e e' : Fin 8} {p p' : K} {q b : Fin 8 → Fin 8 → K}
    (h : EQOrbit e p q e' p' b) :
    EQOrbit e p q e' (-p') fun s t ↦ -(checkerboard s * checkerboard t * b s t) := by
  obtain ⟨r, hr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inl ⟨rfl, rfl, by funext s t; ring⟩)⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inl ⟨rfl, neg_neg _, ?_⟩⟩
    funext s t
    linear_combination (-r * q s t * (checkerboard t * checkerboard t)) * heq_chi_sq (K := K) s +
      (-r * q s t) * heq_chi_sq (K := K) t
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by funext s t; ring⟩))⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inl ⟨rfl, neg_neg _, ?_⟩))⟩
    funext s t
    linear_combination
      (-r * q (Symmetry.gen 2 s) (Symmetry.gen 2 t) * (checkerboard t * checkerboard t)) *
        heq_chi_sq (K := K) s + (-r * q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) *
          heq_chi_sq (K := K) t

/-- **`EQOrbit` is closed under the reversal** `(e', p', b) ↦ (ρ e', p', b ∘ (ρ × ρ))`.
Project-local. -/
theorem eqOrbit_rho {e e' : Fin 8} {p p' : K} {q b : Fin 8 → Fin 8 → K}
    (h : EQOrbit e p q e' p' b) :
    EQOrbit e p q (Symmetry.gen 2 e') p' fun s t ↦ b (Symmetry.gen 2 s) (Symmetry.gen 2 t) := by
  obtain ⟨r, hr, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  · refine ⟨r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))⟩
    funext s t; simp only [heq_chi_rho]
  · refine ⟨r, hr, Or.inl ⟨heq_rho_rho e, rfl, ?_⟩⟩
    funext s t; simp only [heq_rho_rho]
  · refine ⟨r, hr, Or.inr (Or.inl ⟨heq_rho_rho e, rfl, ?_⟩)⟩
    funext s t; simp only [heq_rho_rho, heq_chi_rho]

private theorem heq_eq_refl (e : Fin 8) (p : K) (q : Fin 8 → Fin 8 → K) : EQOrbit e p q e p q :=
  ⟨1, one_ne_zero, Or.inl ⟨rfl, rfl, by funext s t; ring⟩⟩

/-- **Members of the edge family are multi-affine** (for `QuadEData e p q`). Project-local. -/
theorem polyMA_of_eqFamily {e : Fin 8} {p : K} {q : Fin 8 → Fin 8 → K} (hd : QuadEData e p q)
    (R : MvPolynomial (Fin 8) K) (hR : eqFamily e p q R) : PolyMA R := by
  obtain ⟨e', p', b, hb, rfl⟩ := hR
  obtain ⟨he3, -, hsym, -, hqe, hq7, -⟩ := quadEData_of_eqOrbit hd hb
  exact polyMA_edgeQuad (heq_ne7 he3) p' hsym hqe hq7

private theorem heq_twist_C {P P' : MvPolynomial (Fin 8) K}
    (h : twist checkerboard (evalP P) = evalP P') (c : K) :
    twist checkerboard (evalP (C c * P)) = evalP (C c * P') := by
  funext f
  have := congrFun h f
  simp only [twist, evalP, eval_mul, eval_C] at this ⊢
  rw [this]

private theorem heq_cond {e e' : Fin 8} {p p' : K} {q b : Fin 8 → Fin 8 → K}
    (hd : QuadEData e p q) (hb : EQOrbit e p q e' p' b) (ε : Bool) :
    ∃ e'' b', EQOrbit e p q e'' p' b' ∧
      cond ε (rename (Symmetry.gen 2) (edgeQuad e' p' b)) (edgeQuad e' p' b) =
        edgeQuad e'' p' b' := by
  cases ε
  · exact ⟨e', b, hb, rfl⟩
  · exact ⟨_, _, eqOrbit_rho hb, rename_edgeQuad e' p' (quadEData_of_eqOrbit hd hb).2.2.1⟩

/-- **The edge family with quadratic content is twist-closed** (characteristic zero,
`QuadEData e p q`). Project-local. -/
theorem twistClosed_eqFamily [CharZero K] {e : Fin 8} {p : K} {q : Fin 8 → Fin 8 → K}
    (hd : QuadEData e p q) : TwistClosed (eqFamily e p q) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨e', p', b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨e'', b', hb', hsrc⟩ := heq_cond hd hb ε
  rw [hsrc] at hsign ht
  have hL := quadEData_of_eqOrbit hd hb'
  have hLn := quadEData_of_eqOrbit hd (eqOrbit_negchi hb')
  obtain ⟨he3, -, hsym', -, hqe', hq7', -⟩ := hL
  obtain ⟨-, -, nsym, ndiag, nqe, nq7, -⟩ := hLn
  have hne7 := heq_ne7 he3
  refine ⟨_, ⟨e'', -p', _, eqOrbit_negchi hb', rfl⟩, ?_⟩
  obtain ⟨c, hc, heq | heq⟩ := signHom_pull_edgeQuad (quadEData_of_eqOrbit hd hb') hg hκ hsign
  · rw [heq, ← mul_assoc, ← C_mul, heq_twist_C (twist_edgeQuad he3 p' b')] at ht
    refine ⟨κ * c, mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_edgeQuad hne7 _ nsym nqe nq7)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · rw [heq, ← mul_assoc, ← C_mul,
      heq_twist_C (twist_antiEdgeQuad he3 p' hsym' hqe' hq7')] at ht
    refine ⟨κ * c, mul_ne_zero hκ hc, false, (0, 1, 1, 0), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_edgeQuad_anti hne7 _ nsym ndiag nqe nq7 1 1]
    simp only [one_pow, mul_one, map_one, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end Closed

/-! ## Edge cubics with quadratic content modulo the declared relation -/

section Iff

private theorem heq_edgeQuad_smul (e : Fin 8) (p c : K) (b : Fin 8 → Fin 8 → K) :
    edgeQuad e p (fun s t ↦ c * b s t) = C c * edgeQuad e p b := by
  simp only [edgeQuad, quadPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · rw [C_mul]; ring
  · simp

private theorem heq_neg_edgeQuad (e : Fin 8) (p : K) (b : Fin 8 → Fin 8 → K) (f : Fin 8 → K) :
    evalP (edgeQuad e p b) (fun j ↦ -f j) = -1 * evalP (edgeQuad e p b) f := by
  simp only [evalP, edgeQuad, quadPoly, map_mul, map_add, map_sum, eval_X, eval_C, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · simp; ring
  · simp

private theorem heq_negchi_data {e : Fin 8} {b : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, b s t = b t s) (hqe : ∀ s, b s e = 0) (hq7 : ∀ s, b s 7 = 0) :
    (∀ s t, -(checkerboard s * checkerboard t * b s t) =
        -(checkerboard t * checkerboard s * b t s)) ∧
      (∀ s, -(checkerboard s * checkerboard e * b s e) = 0) ∧
      (∀ s, -(checkerboard s * checkerboard 7 * b s 7) = 0) :=
  ⟨fun s t ↦ by rw [hsym]; ring, fun s ↦ by simp [hqe], fun s ↦ by simp [hq7]⟩

private theorem heq_estep_smul {e : Fin 8} (he : e ≠ 7) (p : K) {b : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, b s t = b t s) (hqe : ∀ s, b s e = 0) (hq7 : ∀ s, b s 7 = 0) {c : K}
    (hc : c ≠ 0) :
    U0DeclEquiv (evalP (edgeQuad e p b)) (evalP (edgeQuad e p fun s t ↦ c * b s t)) := by
  rw [heq_edgeQuad_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_edgeQuad he p hsym hqe hq7),
    multiAffine_evalP (heq_polyMA_C_mul (polyMA_edgeQuad he p hsym hqe hq7) c),
    Or.inl ⟨c, hc, ?_⟩⟩
  funext f
  simp [evalP]

private theorem heq_estep_rho {e : Fin 8} (he : e ≠ 7) (hρe : Symmetry.gen 2 e ≠ 7) (p : K)
    {b : Fin 8 → Fin 8 → K} (hsym : ∀ s t, b s t = b t s) (hqe : ∀ s, b s e = 0)
    (hq7 : ∀ s, b s 7 = 0) :
    U0DeclEquiv (evalP (edgeQuad e p b))
      (evalP (edgeQuad (Symmetry.gen 2 e) p fun s t ↦ b (Symmetry.gen 2 s) (Symmetry.gen 2 t))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_edgeQuad he p hsym hqe hq7),
    multiAffine_evalP (polyMA_edgeQuad hρe p (fun s t ↦ hsym _ _)
      (fun s ↦ by simp only [heq_rho_rho]; exact hqe _) (fun s ↦ by exact hq7 _)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_edgeQuad e p hsym])))⟩

private theorem heq_estep_twist {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {b : Fin 8 → Fin 8 → K} (hsym : ∀ s t, b s t = b t s) (hqe : ∀ s, b s e = 0)
    (hq7 : ∀ s, b s 7 = 0) :
    U0DeclEquiv (evalP (edgeQuad e p b))
      (evalP (edgeQuad e (-p) fun s t ↦ -(checkerboard s * checkerboard t * b s t))) := by
  have he := heq_ne7 he3
  obtain ⟨n1, n2, n3⟩ := heq_negchi_data hsym hqe hq7
  exact Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_edgeQuad he p hsym hqe hq7),
    multiAffine_evalP (polyMA_edgeQuad he (-p) n1 n2 n3),
    Or.inr (Or.inr (Or.inr ⟨(twist_edgeQuad he3 p b).symm, -1, by norm_num,
      heq_neg_edgeQuad e p b⟩))⟩

/-- The coefficient of `X₇ X_s X_t` (`s ≠ t`, both `≠ 7`) is `q_{st}`, also when `s` or `t`
is `e`. -/
private theorem heq_coeff_seven_gen {e : Fin 8} (he : e ≠ 7) (p : K) {b : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, b s t = b t s) (hqe : ∀ s, b s e = 0) (hq7 : ∀ s, b s 7 = 0) {s t : Fin 8}
    (hst : s ≠ t) (hs7 : s ≠ 7) (ht7 : t ≠ 7) :
    (edgeQuad e p b).coeff (Multiaffine.squarefreeExponent ({7} ∪ {s, t})) = b s t := by
  have hF := heq_polyMA_quadPoly b
  have hFv := heq_vars_quadPoly (heq_supp hsym hqe hq7)
  by_cases hse : s = e
  · subst hse
    have htU : ({t} : Finset (Fin 8)) ⊆ {s, 7}ᶜ :=
      singleton_subset_iff.mpr (by simp [hst.symm, ht7])
    have hset : ({7} ∪ {s, t} : Finset (Fin 8)) = {s, 7} ∪ {t} := by
      ext k; simp only [mem_union, mem_singleton, mem_insert]; tauto
    rw [hset, edgeQuad, heq_edge_kernel, heq_coeff_kernel_mul he hF hFv _ _ _ _ subset_rfl htU,
      heq_kc_e7 he, zero_mul, hsym, hqe]
  by_cases hte : t = e
  · subst hte
    have hsU : ({s} : Finset (Fin 8)) ⊆ {t, 7}ᶜ :=
      singleton_subset_iff.mpr (by simp [hst, hs7])
    have hset : ({7} ∪ {s, t} : Finset (Fin 8)) = {t, 7} ∪ {s} := by
      ext k; simp only [mem_union, mem_singleton, mem_insert]; tauto
    rw [hset, edgeQuad, heq_edge_kernel, heq_coeff_kernel_mul he hF hFv _ _ _ _ subset_rfl hsU,
      heq_kc_e7 he, zero_mul, hqe]
  exact coeff_edgeQuad_seven he p hsym hqe hq7 hst (by simp [hse, hs7]) (by simp [hte, ht7])

private theorem heq_polyMA_antiQuadOn (U : Finset (Fin 8)) (b : Fin 8 → Fin 8 → K) :
    PolyMA (antiQuadOn U b) := by
  refine heq_polyMA_sum _ _ fun s _ ↦ heq_polyMA_sum _ _ fun t _ ↦ ?_
  split_ifs
  · have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) (U \ {s, t})
    rw [IntegrableSystems.CubeType.HomRedDecl.mono] at this
    exact heq_polyMA_C_mul this _
  · intro v; simp

private theorem heq_vars_antiQuadOn (U : Finset (Fin 8)) (b : Fin 8 → Fin 8 → K) :
    (antiQuadOn U b).vars ⊆ U := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun s _ ↦ ?_)
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun t _ ↦ ?_)
  split_ifs
  · by_cases hq : b s t = 0
    · simp [hq]
    · rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one, vars_monomial hq,
        Multiaffine.squarefreeExponent_support]
      exact sdiff_subset
  · simp

private theorem heq_coeff_antiQuadOn_small {e : Fin 8} (he : e ≠ 7) (b : Fin 8 → Fin 8 → K)
    {S : Finset (Fin 8)} (hS : S.card < 4) :
    (antiQuadOn {e, 7}ᶜ b).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  simp only [antiQuadOn, coeff_sum]
  refine sum_eq_zero fun a _ ↦ sum_eq_zero fun c _ ↦ ?_
  split_ifs
  · rw [coeff_C_mul, heq_coeff_prodX, if_neg, mul_zero]
    intro h
    have h1 := congrArg card h
    have h2 := le_card_sdiff ({a, c} : Finset (Fin 8)) ({e, 7}ᶜ : Finset (Fin 8))
    have h3 := card_le_two (a := a) (b := c)
    rw [heq_card_edge he] at h2
    omega
  · simp

/-- `antiEdgeQuad` has no squarefree coefficient at supports of size at most three. -/
private theorem heq_coeff_antiEdgeQuad_small {e : Fin 8} (he : e ≠ 7) (p : K)
    (b : Fin 8 → Fin 8 → K) {T : Finset (Fin 8)} (hT : T.card ≤ 3) :
    (antiEdgeQuad e p b).coeff (Multiaffine.squarefreeExponent T) = 0 := by
  have hk : (X e + C p * X 7 : MvPolynomial (Fin 8) K) =
      C 0 * X e * X 7 + C 1 * X e + C p * X 7 + C 0 := by simp
  rw [antiEdgeQuad, hk, coeff_mul_of_disjoint (heq_polyMA_kernel he _ _ _ _)
    (heq_polyMA_antiQuadOn _ _) (heq_vars_kernel e _ _ _ _) (heq_vars_antiQuadOn _ _)
    disjoint_compl_right]
  split_ifs
  · rw [heq_coeff_antiQuadOn_small he b
      (lt_of_le_of_lt (card_le_card inter_subset_left) (by omega)), mul_zero]
  · rfl

/-- **Edge cubics with quadratic content modulo the declared relation** (characteristic zero):
for `QuadEData e p q` and `QuadEData e' p' q'`, `(p X_e + X₇) B_q` and `(p' X_{e'} + X₇) B_{q'}`
are declared-equivalent iff `(e', p', q')` lies in `EQOrbit e p q` (classes `(e, p, q)` up to a
nonzero scalar on `q`, `ρ` on `(e, q)`, and `χ ⊗ χ` on `q` with `p ↦ -p`). Project-local; one
kind of the reducible list (top-edge kernel × quadratic content), not a classification of
reducible forms, not O2-complete, not a BHCC statement. -/
theorem u0DeclEquiv_edgeQuad_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    {q q' : Fin 8 → Fin 8 → K} (hd : QuadEData e p q) (hd' : QuadEData e' p' q') :
    U0DeclEquiv (evalP (edgeQuad e p q)) (evalP (edgeQuad e' p' q')) ↔
      EQOrbit e p q e' p' q' := by
  constructor
  · intro h
    obtain ⟨R, ⟨e2, p2, b2, hb2, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_eqFamily hd)
      (twistClosed_eqFamily hd) ⟨e, p, q, heq_eq_refl e p q, rfl⟩ h
    obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
    obtain ⟨e3, b3, hb3, hsrc⟩ := heq_cond hd hb2 ε
    rw [hsrc] at hE
    have hsign : SignHom (evalP (C κ * cubePull (edgeQuad e3 p2 b3) (fun _ ↦ g))) :=
      hE ▸ signHom_edgeQuad e' p' q'
    obtain ⟨he33, -, hsym3, hdiag3, hqe3, hq73, -⟩ := quadEData_of_eqOrbit hd hb3
    have he3 := heq_ne7 he33
    obtain ⟨he'3, hp', hsym', hdiag', hqe', hq7', s0, t0, h0⟩ := hd'
    have he' := heq_ne7 he'3
    have hst0 : s0 ≠ t0 := fun h ↦ h0 (h ▸ hdiag' s0)
    obtain ⟨hs0, ht0⟩ := heq_supp hsym' hqe' hq7' s0 t0 h0
    obtain ⟨c, hc, heq | heq⟩ := signHom_pull_edgeQuad (quadEData_of_eqOrbit hd hb3) hg hκ hsign
    · rw [heq, ← mul_assoc, ← C_mul] at hE
      have ht : κ * c ≠ 0 := mul_ne_zero hκ hc
      have hbb : q' = fun s t ↦ κ * c * b3 s t := by
        funext s t
        by_cases hst : s = t
        · subst hst; simp [hdiag', hdiag3]
        by_cases hs : s = 7
        · subst hs; rw [hsym', hq7', hsym3, hq73, mul_zero]
        by_cases ht7 : t = 7
        · subst ht7; rw [hq7', hq73, mul_zero]
        have e1 := congrArg
          (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({7} ∪ {s, t}))) hE
        simp only [coeff_C_mul] at e1
        rwa [heq_coeff_seven_gen he' p' hsym' hqe' hq7' hst hs ht7,
          heq_coeff_seven_gen he3 p2 hsym3 hqe3 hq73 hst hs ht7] at e1
      have hb30 : b3 s0 t0 ≠ 0 := fun h ↦ h0 (by rw [hbb]; simp [h])
      obtain ⟨hs3, ht3⟩ := heq_supp hsym3 hqe3 hq73 s0 t0 hb30
      have e1 := congrArg
        (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({e'} ∪ {s0, t0}))) hE
      simp only [coeff_C_mul] at e1
      rw [coeff_edgeQuad_edge he' p' hsym' hqe' hq7' hst0 hs0 ht0] at e1
      by_cases hee : e' = e3
      · subst hee
        rw [coeff_edgeQuad_edge he3 p2 hsym3 hqe3 hq73 hst0 hs3 ht3, hbb] at e1
        have hpp : p' = p2 := by
          have : (p' - p2) * (κ * c * b3 s0 t0) = 0 := by linear_combination e1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero ht hb30))
        subst hpp
        rw [hbb]
        exact eqOrbit_smul hb3 ht
      · exfalso
        have he'U : e' ∈ ({e3, 7}ᶜ : Finset (Fin 8)) := by simp [hee, he']
        have hsub : ({e'} ∪ {s0, t0} : Finset (Fin 8)) ⊆ {e3, 7}ᶜ :=
          union_subset (singleton_subset_iff.mpr he'U)
            (insert_subset_iff.mpr ⟨hs3, singleton_subset_iff.mpr ht3⟩)
        have hset : ({e'} ∪ {s0, t0} : Finset (Fin 8)) = ∅ ∪ ({e'} ∪ {s0, t0}) :=
          (empty_union _).symm
        rw [hset, edgeQuad, heq_edge_kernel, heq_coeff_kernel_mul he3 (heq_polyMA_quadPoly b3)
          (heq_vars_quadPoly (heq_supp hsym3 hqe3 hq73)) _ _ _ _ (empty_subset _) hsub,
          heq_kc_empty he3, zero_mul, mul_zero] at e1
        exact mul_ne_zero hp' h0 e1
    · exfalso
      rw [heq] at hE
      have e1 := congrArg
        (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({7} ∪ {s0, t0}))) hE
      simp only [coeff_C_mul] at e1
      rw [coeff_edgeQuad_seven he' p' hsym' hqe' hq7' hst0 hs0 ht0,
        heq_coeff_antiEdgeQuad_small he3 p2 b3 ((card_union_le _ _).trans
          (by have := card_le_two (a := s0) (b := t0); simp only [card_singleton]; omega)),
        mul_zero, mul_zero] at e1
      exact h0 e1
  · obtain ⟨he3, hp, hsym, hdiag, hqe, hq7, -⟩ := hd
    have he := heq_ne7 he3
    have hρ3 := heq_rho_edge he3
    have hρe := heq_ne7 hρ3
    obtain ⟨n1, n2, n3⟩ := heq_negchi_data hsym hqe hq7
    have r1 : ∀ s t, q (Symmetry.gen 2 s) (Symmetry.gen 2 t) =
        q (Symmetry.gen 2 t) (Symmetry.gen 2 s) := fun s t ↦ hsym _ _
    have r2 : ∀ s, q (Symmetry.gen 2 s) (Symmetry.gen 2 (Symmetry.gen 2 e)) = 0 := fun s ↦ by
      simp only [heq_rho_rho]; exact hqe _
    have r3 : ∀ s, q (Symmetry.gen 2 s) (Symmetry.gen 2 7) = 0 := fun s ↦ hq7 _
    obtain ⟨m1, m2, m3⟩ := heq_negchi_data (b := fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t))
      r1 r2 r3
    rintro ⟨c, hc, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;>
      rw [h1, h2, h3]
    · exact heq_estep_smul he p hsym hqe hq7 hc
    · have eq : (fun s t ↦ c * (checkerboard s * checkerboard t * q s t)) =
          fun s t ↦ -c * (fun s t ↦ -(checkerboard s * checkerboard t * q s t)) s t := by
        funext s t; ring
      rw [eq]
      exact Relation.EqvGen.trans _ _ _ (heq_estep_twist he3 p hsym hqe hq7)
        (heq_estep_smul he (-p) n1 n2 n3 (neg_ne_zero.mpr hc))
    · exact Relation.EqvGen.trans _ _ _ (heq_estep_rho he hρe p hsym hqe hq7)
        (heq_estep_smul (b := fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) hρe p r1 r2 r3
          hc)
    · have eq : (fun s t ↦ c * (checkerboard s * checkerboard t *
            q (Symmetry.gen 2 s) (Symmetry.gen 2 t))) =
          fun s t ↦ -c * (fun s t ↦ -(checkerboard s * checkerboard t *
            (fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) s t)) s t := by
        funext s t; ring
      rw [eq]
      exact Relation.EqvGen.trans _ _ _ (heq_estep_rho he hρe p hsym hqe hq7)
        (Relation.EqvGen.trans _ _ _
          (heq_estep_twist (b := fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) hρ3 p
            r1 r2 r3)
          (heq_estep_smul (b := fun s t ↦ -(checkerboard s * checkerboard t *
            (fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t)) s t)) hρe (-p) m1 m2 m3
            (neg_ne_zero.mpr hc)))

end Iff

end

end IntegrableSystems.CubeType.HomRedEdgeQuad
