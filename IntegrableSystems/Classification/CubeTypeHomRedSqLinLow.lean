module

public import IntegrableSystems.Classification.CubeTypeHomRedSqLinCub
public import IntegrableSystems.Classification.CubeTypeHomRedSqQuad

/-!
# The square kernel with linear and quadratic content

Blueprint chapter `Classification_CubeTypeHomRedSqLinLow` (queue Q18, O2-E (b2)).

* Degree two: `sqLinLin k r a = faceLin k r · mirLin k a` and its inversion partner
  `cubCub k r a = faceCub k r · compCub k a`; identities (`polyMA_*`, `signHom_*`,
  `cubePull_anti_*`, `rename_*`, `cubePull_checkerMu_*`, any field), rigidity
  `signHom_pull_sqLinLin`, `signHom_pull_cubCub` (characteristic zero, image form),
  recognition `slcOrbit_of_sqLinLin_eq`, `sqLinLin_ne_cubCub` (any field), and the classes
  `twistClosed_sllFamily`, `u0DeclEquiv_of_slcOrbit_sqLinLin`, `u0DeclEquiv_sqLinLin_iff`
  (characteristic zero, no witness hypothesis).
* Degree three: `sqQuadM k r q = faceLin k r · quadPoly q` and its inversion partner
  `antiSqQuadM k r q = faceCub k r · antiQuadOn (mirSet k) q`, data `SQMData`, orbit
  `SQMOrbit`; identities (any field), rigidity `signHom_pull_sqQuadM`,
  `signHom_pull_antiSqQuadM` (characteristic zero), recognition `sqmOrbit_of_sqQuadM_eq`,
  `sqQuadM_ne_antiSqQuadM` (any field), and the classes `twistClosed_sqmFamily`,
  `u0DeclEquiv_of_sqmOrbit`, `u0DeclEquiv_sqQuadM_iff` (characteristic zero, no witness).

Scope: two kinds of the reducible lists (square kernel × linear content in degree 2, square
kernel × quadratic content in degree 3), characteristic zero where stated. Not a
classification of reducible forms, not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqLinLow

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul
    parityPure_left_of_mul c_eq_zero_or_d_eq_zero_of_parityPure)
open IntegrableSystems.CubeType.HomRedSqPull (facePull_ne_zero)
open IntegrableSystems.CubeType.HomRedSqLinCub
  (mirLin SLCData chiV chiM rhoK swap12 SLCOrbit slcData_of_slcOrbit)
open IntegrableSystems.CubeType.HomRedQuadPull
  (quadPoly coeff_quadPoly coeff_quadPoly_of_card_ne rename_quadPoly)
open IntegrableSystems.CubeType.HomRedEdgeQuad
  (rowSum quadTot antiQuadOn sum_rowSum facePull_quadPoly_c0 facePull_quadPoly_d0)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — square kernel with low-degree content -/

section Defs

/-- **Square-linear kernel with linear content** `faceLin k r · mirLin k a` (degree two).
Project-local (Q18). -/
def sqLinLin (k : Fin 3) (r a : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  faceLin k r * mirLin k a

/-- **Its inversion partner** `faceCub k r · compCub k a` (degree six). Project-local. -/
def cubCub (k : Fin 3) (r a : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  faceCub k r * compCub k a

/-- **The degree-two family** of `(k, r, a)`: nonzero multiples of either shape at orbit
data. Project-local. -/
def sllFamily (k : Fin 3) (r a : Fin 4 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∃ k' r' a', SLCOrbit k r a k' r' a' ∧
    (R = C κ * sqLinLin k' r' a' ∨ R = C κ * cubCub k' r' a')

end Defs

/-! ### Forms along a listing (copied from `HomRedSqLinCub`, private there) -/

section Listing

/-- Linear form along a listing. -/
private def lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i, C (r i) * X (e i)

/-- Cubic form along a listing. -/
private def cub4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i, C (r i) * ∏ j ∈ univ.erase i, X (e j)

private theorem hsll_cub4_eq {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    cub4 e r = ∑ i, C (r i) * ∏ s ∈ (univ.image e).erase (e i), X s := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← image_erase he, prod_image fun x _ y _ h ↦ he h]

private theorem hsll_lin4_mono (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    lin4 e r = ∑ i, monomial (Multiaffine.squarefreeExponent {e i}) (r i) := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← prod_singleton X (e i), Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hsll_cub4_mono {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    cub4 e r = ∑ i, monomial (Multiaffine.squarefreeExponent ((univ.image e).erase (e i))) (r i) := by
  rw [hsll_cub4_eq he]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hsll_polyMA_monomial (A : Finset (Fin 8)) (c : K) :
    PolyMA (monomial (Multiaffine.squarefreeExponent A) c) := fun v ↦ by
  classical
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [support_monomial] at hm
  split_ifs at hm
  · simp at hm
  · rw [mem_singleton.mp hm]; exact Multiaffine.squarefreeExponent_le_one A v

private theorem hsll_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hsll_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hsll_vars_monomial (A : Finset (Fin 8)) (c : K) :
    (monomial (Multiaffine.squarefreeExponent A) c).vars ⊆ A := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [vars_monomial hc, Multiaffine.squarefreeExponent_support]

private theorem hsll_vars_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    {U : Finset (Fin 8)} (h : ∀ i ∈ I, (F i).vars ⊆ U) : (∑ i ∈ I, F i).vars ⊆ U :=
  (vars_sum_subset I F).trans (Finset.biUnion_subset.mpr h)

private theorem hsll_polyMA_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) : PolyMA (lin4 e r) := by
  rw [hsll_lin4_mono]
  exact hsll_polyMA_sum _ _ fun i _ ↦ hsll_polyMA_monomial _ _

private theorem hsll_polyMA_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    PolyMA (cub4 e r) := by
  rw [hsll_cub4_mono he]
  exact hsll_polyMA_sum _ _ fun i _ ↦ hsll_polyMA_monomial _ _

private theorem hsll_vars_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    (lin4 e r).vars ⊆ univ.image e := by
  rw [hsll_lin4_mono]
  exact hsll_vars_sum _ _ fun i _ ↦ (hsll_vars_monomial _ _).trans
    (singleton_subset_iff.mpr (mem_image_of_mem e (mem_univ i)))

private theorem hsll_vars_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    (cub4 e r).vars ⊆ univ.image e := by
  rw [hsll_cub4_mono he]
  exact hsll_vars_sum _ _ fun i _ ↦ (hsll_vars_monomial _ _).trans (erase_subset _ _)

private theorem hsll_facePull_sum {ι : Type*} (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K) :
    facePull U μ (∑ i ∈ I, F i) = ∑ i ∈ I, facePull U μ (F i) := by
  simp only [facePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem hsll_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

private theorem hsll_facePull_lin4 {e : Fin 4 → Fin 8} (r : Fin 4 → K)
    (μ : Fin 8 → K × K × K × K) :
    facePull (univ.image e) μ (lin4 e r) =
      ∑ i, C (r i) * (C (μ (e i)).1 * X (e i) + C (μ (e i)).2.1) *
        ∏ k ∈ (univ.image e).erase (e i), (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [hsll_lin4_mono, hsll_facePull_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hsll_facePull_monomial (singleton_subset_iff.mpr (mem_image_of_mem e (mem_univ i))),
    prod_singleton, sdiff_singleton_eq_erase]

private theorem hsll_facePull_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (μ : Fin 8 → K × K × K × K) :
    facePull (univ.image e) μ (cub4 e r) =
      ∑ i, C (r i) * (∏ k ∈ (univ.image e).erase (e i), (C (μ k).1 * X k + C (μ k).2.1)) *
        (C (μ (e i)).2.2.1 * X (e i) + C (μ (e i)).2.2.2) := by
  rw [hsll_cub4_mono he, hsll_facePull_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hsll_facePull_monomial (erase_subset _ _),
    sdiff_erase_self (mem_image_of_mem e (mem_univ i)), prod_singleton]

private theorem hsll_facePull_cub4_dual {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (α β γ δ : K) :
    facePull (univ.image e) (fun _ ↦ (α, β, γ, δ)) (cub4 e r) =
      facePull (univ.image e) (fun _ ↦ (γ, δ, α, β)) (lin4 e r) := by
  rw [hsll_facePull_cub4 he, hsll_facePull_lin4]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

private theorem hsll_anti_lin4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    facePull (univ.image e) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) (lin4 e r) =
      cub4 e r := by
  rw [hsll_facePull_lin4, hsll_cub4_eq he]
  simp

private theorem hsll_anti_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    facePull (univ.image e) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) (cub4 e r) =
      lin4 e r := by
  rw [hsll_facePull_cub4 he]
  simp [lin4]

private theorem hsll_prod_erase_sign (c : Fin 4 → K) (hc : ∏ j, c j = 1)
    (hsq : ∀ j, c j * c j = 1) (i : Fin 4) : ∏ j ∈ univ.erase i, c j = c i := by
  have h := mul_prod_erase univ c (mem_univ i)
  rw [hc] at h
  calc ∏ j ∈ univ.erase i, c j = c i * (c i * ∏ j ∈ univ.erase i, c j) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = c i := by rw [h, mul_one]

private theorem hsll_checker_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    facePull (univ.image e) checkerMu (lin4 e r) =
      lin4 e (fun i ↦ checkerboard (e i) * r i) := by
  rw [hsll_facePull_lin4]
  simp only [checkerMu, lin4, map_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, C_1, prod_const_one, mul_one, add_zero]
  ring

private theorem hsll_checker_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (hc : ∏ j, (checkerboard (e j) : K) = 1) :
    facePull (univ.image e) checkerMu (cub4 e r) =
      cub4 e (fun i ↦ checkerboard (e i) * r i) := by
  rw [hsll_facePull_cub4 he, hsll_cub4_eq he]
  simp only [checkerMu, map_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, C_1, mul_one, add_zero, prod_mul_distrib]
  have hs : ∀ j, (checkerboard (e j) : K) * checkerboard (e j) = 1 := fun j ↦ by
    generalize e j = t; fin_cases t <;> simp [checkerboard]
  have hp : ∏ s ∈ (univ.image e).erase (e i), (C (checkerboard s) : MvPolynomial (Fin 8) K) =
      C (checkerboard (e i)) := by
    rw [← map_prod, ← image_erase he, prod_image fun x _ y _ h ↦ he h,
      hsll_prod_erase_sign (fun j ↦ (checkerboard (e j) : K)) hc hs i]
  rw [hp]
  ring

private theorem hsll_rename_lin4 (σ : Fin 8 → Fin 8) (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    rename σ (lin4 e r) = lin4 (σ ∘ e) r := by
  simp [lin4, map_sum, rename_X]

private theorem hsll_rename_cub4 (σ : Fin 8 → Fin 8) (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    rename σ (cub4 e r) = cub4 (σ ∘ e) r := by
  simp [cub4, map_sum, map_prod, rename_X]

private theorem hsll_lin4_perm (e : Fin 4 → Fin 8) (r : Fin 4 → K) (τ : Equiv.Perm (Fin 4)) :
    lin4 (e ∘ τ) (r ∘ τ) = lin4 e r :=
  Equiv.sum_comp τ (fun i ↦ C (r i) * X (e i))

private theorem hsll_cub4_perm {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (τ : Equiv.Perm (Fin 4)) : cub4 (e ∘ τ) (r ∘ τ) = cub4 e r := by
  have he' : Injective (e ∘ τ) := he.comp τ.injective
  rw [hsll_cub4_eq he', hsll_cub4_eq he]
  have him : univ.image (e ∘ τ) = univ.image e := by
    rw [← image_image, image_univ_equiv]
  rw [him]
  exact Equiv.sum_comp τ (fun i ↦ C (r i) * ∏ s ∈ (univ.image e).erase (e i), X s)

private theorem hsll_lin4_ne_zero {e : Fin 4 → Fin 8} (he : Injective e) {r : Fin 4 → K}
    (hr : r ≠ 0) : lin4 e r ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
  intro h
  have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {e i})) h
  simp only [hsll_lin4_mono, coeff_sum, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff, singleton_inj, he.eq_iff] at this
  rw [sum_ite_eq' univ i] at this
  exact hi (by simpa using this)

private theorem hsll_cub4_ne_zero {e : Fin 4 → Fin 8} (he : Injective e) {r : Fin 4 → K}
    (hr : r ≠ 0) : cub4 e r ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
  intro h
  have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ((univ.image e).erase (e i))))
    h
  have hinj : ∀ j, (univ.image e).erase (e j) = (univ.image e).erase (e i) ↔ i = j := by
    intro j
    constructor
    · intro hj
      by_contra hne
      have : e i ∈ (univ.image e).erase (e j) :=
        mem_erase.mpr ⟨fun h' ↦ hne (he h'), mem_image_of_mem e (mem_univ i)⟩
      rw [hj] at this
      simp at this
    · rintro rfl; rfl
  simp only [hsll_cub4_mono he, coeff_sum, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff, hinj] at this
  rw [sum_ite_eq univ i] at this
  exact hi (by simpa using this)

private theorem hsll_signHom_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) (f : Fin 8 → K) :
    eval (fun j ↦ -f j) (lin4 e r) = -eval f (lin4 e r) := by
  simp [lin4, map_sum, ← sum_neg_distrib]

private theorem hsll_signHom_cub4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) (f : Fin 8 → K) :
    eval (fun j ↦ -f j) (cub4 e r) = -eval f (cub4 e r) := by
  simp only [cub4, map_sum, map_mul, eval_C, map_prod, eval_X, prod_neg, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_erase_of_mem (mem_univ i)]
  simp
  ring

private theorem hsll_card_erase {e : Fin 4 → Fin 8} (he : Injective e) (i : Fin 4) :
    ((univ.image e).erase (e i)).card = 3 := by
  rw [card_erase_of_mem (mem_image_of_mem e (mem_univ i)), card_image_of_injective _ he]
  rfl

end Listing

/-! ### Per-square facts -/

section Square

private theorem hsll_sqEmb_inj (k : Fin 3) : Injective (sqEmb k) := by
  fin_cases k <;> decide

private theorem hsll_mirEmb_inj (k : Fin 3) : Injective (mirEmb k) := by
  fin_cases k <;> decide

private theorem hsll_disj (k : Fin 3) :
    Disjoint (univ.image (sqEmb k)) (univ.image (mirEmb k)) := by
  fin_cases k <;> decide

private theorem hsll_union (k : Fin 3) :
    (univ.image (sqEmb k) ∪ univ.image (mirEmb k))ᶜ = ∅ := by
  fin_cases k <;> decide

private theorem hsll_union_univ (k : Fin 3) :
    univ.image (sqEmb k) ∪ univ.image (mirEmb k) = univ := by
  fin_cases k <;> decide

private theorem hsll_faceLin_eq (k : Fin 3) (r : Fin 4 → K) : faceLin k r = lin4 (sqEmb k) r := by
  fin_cases k <;>
    simp [faceLin, linPoly, faceVec, lin4, sqEmb, Fin.sum_univ_eight, Fin.sum_univ_four]

private theorem hsll_faceCub_eq (k : Fin 3) (r : Fin 4 → K) : faceCub k r = cub4 (sqEmb k) r :=
  rfl

private theorem hsll_compCub_eq (k : Fin 3) (a : Fin 4 → K) : compCub k a = cub4 (mirEmb k) a :=
  rfl

private theorem hsll_mirLin_eq (k : Fin 3) (a : Fin 4 → K) : mirLin k a = lin4 (mirEmb k) a :=
  rfl

private theorem hsll_chi_sq (k : Fin 3) :
    ∏ j, (checkerboard (sqEmb k j) : K) = 1 ∧ ∏ j, (checkerboard (mirEmb k j) : K) = 1 := by
  fin_cases k <;> simp [Fin.prod_univ_four, checkerboard, sqEmb, mirEmb]

private theorem hsll_chiV_eq (k : Fin 3) (r : Fin 4 → K) :
    (fun i ↦ checkerboard (sqEmb k i) * r i) = chiV r := by
  funext i; fin_cases k <;> fin_cases i <;> simp [checkerboard, sqEmb, chiV]

private theorem hsll_chiM_eq (k : Fin 3) (a : Fin 4 → K) :
    (fun i ↦ checkerboard (mirEmb k i) * a i) = chiM a := by
  funext i; fin_cases k <;> fin_cases i <;> simp [checkerboard, mirEmb, chiM]

private theorem hsll_rho_sq (k : Fin 3) :
    Symmetry.gen 2 ∘ sqEmb k = sqEmb (rhoK k) ∘ Equiv.swap (1 : Fin 4) 2 := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

private theorem hsll_rho_mir (k : Fin 3) :
    Symmetry.gen 2 ∘ mirEmb k = mirEmb (rhoK k) ∘ Equiv.swap (1 : Fin 4) 2 := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

omit [Field K] in
private theorem hsll_swap12_eq (v : Fin 4 → K) : v ∘ Equiv.swap (1 : Fin 4) 2 = swap12 v := by
  funext i; fin_cases i <;> rfl

omit [Field K] in
private theorem hsll_swap12_swap12 (v : Fin 4 → K) : swap12 (swap12 v) = v := by
  funext i; fin_cases i <;> rfl

private theorem hsll_rename_lin4_rho (e e' : Fin 4 → Fin 8)
    (h : Symmetry.gen 2 ∘ e = e' ∘ Equiv.swap (1 : Fin 4) 2) (r : Fin 4 → K) :
    rename (Symmetry.gen 2) (lin4 e r) = lin4 e' (swap12 r) := by
  rw [hsll_rename_lin4, h, ← hsll_swap12_eq r,
    ← hsll_lin4_perm e' (r ∘ Equiv.swap (1 : Fin 4) 2) (Equiv.swap 1 2)]
  congr 1
  funext i
  simp

private theorem hsll_rename_cub4_rho {e e' : Fin 4 → Fin 8} (he' : Injective e')
    (h : Symmetry.gen 2 ∘ e = e' ∘ Equiv.swap (1 : Fin 4) 2) (r : Fin 4 → K) :
    rename (Symmetry.gen 2) (cub4 e r) = cub4 e' (swap12 r) := by
  rw [hsll_rename_cub4, h, ← hsll_swap12_eq r,
    ← hsll_cub4_perm he' (r ∘ Equiv.swap (1 : Fin 4) 2) (Equiv.swap 1 2)]
  congr 1
  funext i
  simp

private theorem hsll_polyMA_V (k : Fin 3) (r : Fin 4 → K) :
    PolyMA (lin4 (sqEmb k) r) ∧ (lin4 (sqEmb k) r).vars ⊆ univ.image (sqEmb k) ∧
      PolyMA (cub4 (sqEmb k) r) ∧ (cub4 (sqEmb k) r).vars ⊆ univ.image (sqEmb k) :=
  ⟨hsll_polyMA_lin4 _ r, hsll_vars_lin4 _ r, hsll_polyMA_cub4 (hsll_sqEmb_inj k) r,
    hsll_vars_cub4 (hsll_sqEmb_inj k) r⟩

private theorem hsll_polyMA_M (k : Fin 3) (a : Fin 4 → K) :
    PolyMA (lin4 (mirEmb k) a) ∧ (lin4 (mirEmb k) a).vars ⊆ univ.image (mirEmb k) ∧
      PolyMA (cub4 (mirEmb k) a) ∧ (cub4 (mirEmb k) a).vars ⊆ univ.image (mirEmb k) :=
  ⟨hsll_polyMA_lin4 _ a, hsll_vars_lin4 _ a, hsll_polyMA_cub4 (hsll_mirEmb_inj k) a,
    hsll_vars_cub4 (hsll_mirEmb_inj k) a⟩

private theorem hsll_cubePull_split (k : Fin 3) {A B : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hB : PolyMA B) (hAU : A.vars ⊆ univ.image (sqEmb k)) (hBV : B.vars ⊆ univ.image (mirEmb k))
    (μ : Fin 8 → K × K × K × K) :
    cubePull (A * B) μ =
      facePull (univ.image (sqEmb k)) μ A * facePull (univ.image (mirEmb k)) μ B := by
  rw [cubePull_mul_of_disjoint hA hB hAU hBV (hsll_disj k), hsll_union, prod_empty, mul_one]

private theorem hsll_sqLinLin_eq (k : Fin 3) (r a : Fin 4 → K) :
    sqLinLin k r a = lin4 (sqEmb k) r * lin4 (mirEmb k) a := by
  rw [sqLinLin, hsll_faceLin_eq, hsll_mirLin_eq]

private theorem hsll_cubCub_eq (k : Fin 3) (r a : Fin 4 → K) :
    cubCub k r a = cub4 (sqEmb k) r * cub4 (mirEmb k) a := rfl

private theorem hsll_cubePull_sqLinLin (k : Fin 3) (r a : Fin 4 → K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (sqLinLin k r a) μ = facePull (univ.image (sqEmb k)) μ (lin4 (sqEmb k) r) *
      facePull (univ.image (mirEmb k)) μ (lin4 (mirEmb k) a) := by
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hsll_polyMA_M (K := K) k a
  rw [hsll_sqLinLin_eq, hsll_cubePull_split k h1 h3 h2 h4]

private theorem hsll_cubePull_cubCub (k : Fin 3) (r a : Fin 4 → K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (cubCub k r a) μ = facePull (univ.image (sqEmb k)) μ (cub4 (sqEmb k) r) *
      facePull (univ.image (mirEmb k)) μ (cub4 (mirEmb k) a) := by
  obtain ⟨-, -, h1, h2⟩ := hsll_polyMA_V (K := K) k r
  obtain ⟨-, -, h3, h4⟩ := hsll_polyMA_M (K := K) k a
  rw [hsll_cubCub_eq, hsll_cubePull_split k h1 h3 h2 h4]

end Square

/-! ## Degree two: identities -/

section IdentLin

/-- **The degree-two shape is multi-affine** (any field). Project-local. -/
theorem polyMA_sqLinLin (k : Fin 3) (r a : Fin 4 → K) : PolyMA (sqLinLin k r a) := by
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hsll_polyMA_M (K := K) k a
  rw [hsll_sqLinLin_eq]
  exact polyMA_mul_of_disjoint h1 h3 h2 h4 (hsll_disj k)

/-- **The degree-six partner is multi-affine** (any field). Project-local. -/
theorem polyMA_cubCub (k : Fin 3) (r a : Fin 4 → K) : PolyMA (cubCub k r a) := by
  obtain ⟨-, -, h1, h2⟩ := hsll_polyMA_V (K := K) k r
  obtain ⟨-, -, h3, h4⟩ := hsll_polyMA_M (K := K) k a
  rw [hsll_cubCub_eq]
  exact polyMA_mul_of_disjoint h1 h3 h2 h4 (hsll_disj k)

/-- **The degree-two shape is sign-homogeneous** (`ε = 1`). Project-local. -/
theorem signHom_sqLinLin (k : Fin 3) (r a : Fin 4 → K) : SignHom (evalP (sqLinLin k r a)) := by
  refine ⟨1, fun f ↦ ?_⟩
  simp only [evalP, hsll_sqLinLin_eq, eval_mul, hsll_signHom_lin4]
  ring

/-- **The degree-six partner is sign-homogeneous** (`ε = 1`). Project-local. -/
theorem signHom_cubCub (k : Fin 3) (r a : Fin 4 → K) : SignHom (evalP (cubCub k r a)) := by
  refine ⟨1, fun f ↦ ?_⟩
  simp only [evalP, hsll_cubCub_eq, eval_mul, hsll_signHom_cub4]
  ring

/-- **Inversion**: the constant pull by `(0, 1, 1, 0)` sends `sqLinLin k r a` to
`cubCub k r a` (any field). Project-local. -/
theorem cubePull_anti_sqLinLin (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (sqLinLin k r a) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) = cubCub k r a := by
  rw [hsll_cubePull_sqLinLin, hsll_anti_lin4 (hsll_sqEmb_inj k),
    hsll_anti_lin4 (hsll_mirEmb_inj k), hsll_cubCub_eq]

/-- **Inversion**, reverse direction (any field). Project-local. -/
theorem cubePull_anti_cubCub (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (cubCub k r a) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) = sqLinLin k r a := by
  rw [hsll_cubePull_cubCub, hsll_anti_cub4 (hsll_sqEmb_inj k),
    hsll_anti_cub4 (hsll_mirEmb_inj k), hsll_sqLinLin_eq]

/-- **Reversal** on the degree-two shape (any field). Project-local. -/
theorem rename_sqLinLin (k : Fin 3) (r a : Fin 4 → K) :
    rename (Symmetry.gen 2) (sqLinLin k r a) = sqLinLin (rhoK k) (swap12 r) (swap12 a) := by
  rw [hsll_sqLinLin_eq, hsll_sqLinLin_eq, map_mul, hsll_rename_lin4_rho _ _ (hsll_rho_sq k),
    hsll_rename_lin4_rho _ _ (hsll_rho_mir k)]

/-- **Reversal** on the degree-six partner (any field). Project-local. -/
theorem rename_cubCub (k : Fin 3) (r a : Fin 4 → K) :
    rename (Symmetry.gen 2) (cubCub k r a) = cubCub (rhoK k) (swap12 r) (swap12 a) := by
  rw [hsll_cubCub_eq, hsll_cubCub_eq, map_mul,
    hsll_rename_cub4_rho (hsll_sqEmb_inj _) (hsll_rho_sq k),
    hsll_rename_cub4_rho (hsll_mirEmb_inj _) (hsll_rho_mir k)]

/-- **Checkerboard twist** on the degree-two shape (any field). Project-local. -/
theorem cubePull_checkerMu_sqLinLin (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (sqLinLin k r a) checkerMu = sqLinLin k (chiV r) (chiM a) := by
  rw [hsll_cubePull_sqLinLin, hsll_checker_lin4, hsll_checker_lin4, hsll_chiV_eq, hsll_chiM_eq,
    hsll_sqLinLin_eq]

/-- **Checkerboard twist** on the degree-six partner (any field). Project-local. -/
theorem cubePull_checkerMu_cubCub (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (cubCub k r a) checkerMu = cubCub k (chiV r) (chiM a) := by
  rw [hsll_cubePull_cubCub, hsll_checker_cub4 (hsll_sqEmb_inj k) _ (hsll_chi_sq k).1,
    hsll_checker_cub4 (hsll_mirEmb_inj k) _ (hsll_chi_sq k).2, hsll_chiV_eq, hsll_chiM_eq,
    hsll_cubCub_eq]

end IdentLin

/-! ## Degree two: rigidity -/

section RigidLin

/-- Coefficient vector of a listing linear form. -/
private def vec4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) : Fin 8 → K :=
  fun s ↦ ∑ j, if e j = s then r j else 0

private theorem hsll_linPoly_vec4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    linPoly (vec4 e r) = lin4 e r := by
  simp only [linPoly, vec4, map_sum, sum_mul, lin4]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [apply_ite C, ite_mul]

private theorem hsll_rigid_lin4 [CharZero K] {e : Fin 4 → Fin 8} (he : Injective e)
    {r : Fin 4 → K} (hr : r ≠ 0) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0)
    (hP : ParityPure (facePull (univ.image e) (fun _ ↦ (α, β, γ, δ)) (lin4 e r))) :
    γ = 0 ∨ δ = 0 := by
  rw [← hsll_linPoly_vec4] at hP
  refine c_eq_zero_or_d_eq_zero_of_parityPure (by rw [card_image_of_injective _ he]; simp)
    (fun s hs ↦ ?_) (fun h0 ↦ hr ?_) hg hP
  · refine sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd (mem_image_of_mem e (mem_univ j)) hs
  · funext i
    have := congrFun h0 (e i)
    simpa [vec4, he.eq_iff] using this

private theorem hsll_sfe_empty : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  simpa using Multiaffine.squarefreeExponent_support_eq (0 : Fin 8 →₀ ℕ) (by simp)

private theorem hsll_coeff_C (c : K) (S : Finset (Fin 8)) :
    (C c : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) =
      if ∅ = S then c else 0 := by
  rw [C_apply, ← hsll_sfe_empty, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hsll_coeff_prodX (A S : Finset (Fin 8)) :
    (∏ s ∈ A, X s : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) =
      if A = S then 1 else 0 := by
  rw [Multiaffine.prod_X_eq_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem coeff_add (m : Fin 8 →₀ ℕ) (P Q : MvPolynomial (Fin 8) K) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem hsll_coeff_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) (T : Finset (Fin 8)) :
    (lin4 e r).coeff (Multiaffine.squarefreeExponent T) =
      ∑ i, if ({e i} : Finset (Fin 8)) = T then r i else 0 := by
  rw [hsll_lin4_mono, coeff_sum]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hsll_coeff_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (T : Finset (Fin 8)) :
    (cub4 e r).coeff (Multiaffine.squarefreeExponent T) =
      ∑ i, if (univ.image e).erase (e i) = T then r i else 0 := by
  rw [hsll_cub4_mono he, coeff_sum]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hsll_sum_single {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (i₀ : Fin 4) : (∑ i, if ({e i} : Finset (Fin 8)) = {e i₀} then r i else 0) = r i₀ := by
  simp only [singleton_inj, he.eq_iff]
  rw [sum_ite_eq' univ i₀]
  simp

private theorem hsll_sum_erase {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (i₀ : Fin 4) :
    (∑ i, if (univ.image e).erase (e i) = (univ.image e).erase (e i₀) then r i else 0) = r i₀ := by
  have hinj : ∀ j, (univ.image e).erase (e j) = (univ.image e).erase (e i₀) ↔ j = i₀ := by
    intro j
    constructor
    · intro hj
      by_contra hne
      have : e i₀ ∈ (univ.image e).erase (e j) :=
        mem_erase.mpr ⟨fun h' ↦ hne (he h').symm, mem_image_of_mem e (mem_univ i₀)⟩
      rw [hj] at this
      simp at this
    · rintro rfl; rfl
  simp only [hinj]
  rw [sum_ite_eq' univ i₀]
  simp

private theorem hsll_parity_contra {P : MvPolynomial (Fin 8) K} (hP : ParityPure P)
    {S T : Finset (Fin 8)} (hS : P.coeff (Multiaffine.squarefreeExponent S) ≠ 0)
    (hpar : ¬ (Even S.card ↔ Even T.card)) : P.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  by_contra hT
  exact hpar (hP S T hS hT)

/-- Face pull of a listing linear form at `γ = 0`. -/
private theorem hsll_pull_c0 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (α β δ : K) :
    facePull (univ.image e) (fun _ ↦ (α, β, (0 : K), δ)) (lin4 e r) =
      C (α * δ ^ 3) * lin4 e r + C (β * δ ^ 3 * ∑ i, r i) := by
  rw [hsll_facePull_lin4, lin4]
  simp only [mul_sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, prod_const, hsll_card_erase he i, map_mul, map_pow]
  ring

/-- Face pull of a listing linear form at `δ = 0`. -/
private theorem hsll_pull_d0 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (α β γ : K) :
    facePull (univ.image e) (fun _ ↦ (α, β, γ, (0 : K))) (lin4 e r) =
      C (β * γ ^ 3) * cub4 e r + C (α * γ ^ 3 * ∑ i, r i) * ∏ s ∈ univ.image e, X s := by
  rw [hsll_facePull_lin4, hsll_cub4_eq he]
  simp only [mul_sum, sum_mul, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_prod_erase (univ.image e) X (mem_image_of_mem e (mem_univ i))]
  simp only [C_0, add_zero, prod_mul_distrib, prod_const, hsll_card_erase he i, map_mul, map_pow]
  ring

/-- **Refined rigidity of a listing linear form**: a parity-pure face pull is a multiple of
the form itself (`γ = 0`) or of its dual cubic (`δ = 0`). -/
private theorem hsll_lin4_pull [CharZero K] {e : Fin 4 → Fin 8} (he : Injective e)
    {r : Fin 4 → K} (hr : r ≠ 0) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0)
    (hP : ParityPure (facePull (univ.image e) (fun _ ↦ (α, β, γ, δ)) (lin4 e r))) :
    (γ = 0 ∧ facePull (univ.image e) (fun _ ↦ (α, β, γ, δ)) (lin4 e r) =
        C (α * δ ^ 3) * lin4 e r) ∨
      (δ = 0 ∧ facePull (univ.image e) (fun _ ↦ (α, β, γ, δ)) (lin4 e r) =
        C (β * γ ^ 3) * cub4 e r) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr
  have hi : r i₀ ≠ 0 := hi₀
  rcases hsll_rigid_lin4 he hr hg hP with rfl | rfl
  · simp only [gdet, mul_zero, sub_zero] at hg
    have hα := left_ne_zero_of_mul hg
    have hδ := right_ne_zero_of_mul hg
    refine Or.inl ⟨rfl, ?_⟩
    rw [hsll_pull_c0 he] at hP ⊢
    have h1 : (C (α * δ ^ 3) * lin4 e r + C (β * δ ^ 3 * ∑ i, r i)).coeff
        (Multiaffine.squarefreeExponent {e i₀}) ≠ 0 := by
      rw [coeff_add, coeff_C_mul, hsll_coeff_lin4, hsll_sum_single he, hsll_coeff_C,
        if_neg (singleton_ne_empty _).symm, add_zero]
      exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero 3 hδ)) hi
    have h2 := hsll_parity_contra hP h1 (T := ∅) (by simp)
    rw [coeff_add, coeff_C_mul, hsll_coeff_lin4, hsll_coeff_C, if_pos rfl] at h2
    simp only [singleton_ne_empty, if_false, sum_const_zero, mul_zero, zero_add] at h2
    rw [h2, C_0, add_zero]
  · simp only [gdet, mul_zero, zero_sub, ne_eq, neg_eq_zero] at hg
    have hβ := left_ne_zero_of_mul hg
    have hγ := right_ne_zero_of_mul hg
    refine Or.inr ⟨rfl, ?_⟩
    rw [hsll_pull_d0 he] at hP ⊢
    have hne : ∀ i, (univ.image e).erase (e i) ≠ univ.image e := fun i h ↦ by
      have := mem_image_of_mem e (mem_univ i)
      rw [← h] at this
      simp at this
    have h1 : (C (β * γ ^ 3) * cub4 e r + C (α * γ ^ 3 * ∑ i, r i) * ∏ s ∈ univ.image e, X s).coeff
        (Multiaffine.squarefreeExponent ((univ.image e).erase (e i₀))) ≠ 0 := by
      rw [coeff_add, coeff_C_mul, hsll_coeff_cub4 he, hsll_sum_erase he, coeff_C_mul,
        hsll_coeff_prodX, if_neg (hne i₀).symm, mul_zero, add_zero]
      exact mul_ne_zero (mul_ne_zero hβ (pow_ne_zero 3 hγ)) hi
    have h2 := hsll_parity_contra hP h1 (T := univ.image e) (by
      rw [hsll_card_erase he, card_image_of_injective _ he]; decide)
    rw [coeff_add, coeff_C_mul, hsll_coeff_cub4 he, coeff_C_mul, hsll_coeff_prodX, if_pos rfl,
      sum_eq_zero (fun i _ ↦ if_neg (hne i)), mul_zero, zero_add, mul_one] at h2
    rw [h2, C_0, zero_mul, add_zero]

private theorem hsll_ne_of_data {r a : Fin 4 → K} (hd : SLCData r a) : r ≠ 0 ∧ a ≠ 0 :=
  ⟨fun h ↦ hd.1 0 (congrFun h 0), hd.2.2⟩

private theorem hsll_gdet_swap {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) :
    gdet (γ, δ, α, β) ≠ 0 := by
  simp only [gdet] at hg ⊢
  intro h; exact hg (by linear_combination -h)

/-- **Rigidity in degree two** (characteristic zero): a sign-homogeneous common pull of
`sqLinLin k r a` is a nonzero multiple of `sqLinLin k r a` or of `cubCub k r a`.
Project-local. -/
theorem signHom_pull_sqLinLin [CharZero K] {k : Fin 3} {r a : Fin 4 → K} (hd : SLCData r a)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (sqLinLin k r a) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (sqLinLin k r a) (fun _ ↦ g) = C c * sqLinLin k r a ∨
      cubePull (sqLinLin k r a) (fun _ ↦ g) = C c * cubCub k r a) := by
  obtain ⟨α, β, γ, δ⟩ := g
  obtain ⟨hr, ha⟩ := hsll_ne_of_data hd
  have hMA : PolyMA (C κ * cubePull (sqLinLin k r a) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  rw [hsll_cubePull_sqLinLin] at hPP ⊢
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hsll_polyMA_M (K := K) k a
  have hA0 := facePull_ne_zero h1 (hsll_lin4_ne_zero (hsll_sqEmb_inj k) hr) h2 hg
  have hB0 := facePull_ne_zero h3 (hsll_lin4_ne_zero (hsll_mirEmb_inj k) ha) h4 hg
  have hAP := parityPure_left_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hsll_disj k) hPP hB0
  have hBP := parityPure_right_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hsll_disj k) hPP hA0
  rw [hsll_sqLinLin_eq, hsll_cubCub_eq]
  rcases hsll_lin4_pull (hsll_sqEmb_inj k) hr hg hAP with ⟨hγ, hA⟩ | ⟨hδ, hA⟩ <;>
    rcases hsll_lin4_pull (hsll_mirEmb_inj k) ha hg hBP with ⟨hγ', hB⟩ | ⟨hδ', hB⟩
  · subst hγ
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α * δ ^ 3 ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul hg) (pow_ne_zero 3 (right_ne_zero_of_mul hg))
    refine ⟨α * δ ^ 3 * (α * δ ^ 3), mul_ne_zero hc hc, Or.inl ?_⟩
    rw [hA, hB]; simp only [map_mul, map_pow]; ring
  · exact absurd (show gdet (α, β, γ, δ) = 0 by simp [gdet, hγ, hδ']) hg
  · exact absurd (show gdet (α, β, γ, δ) = 0 by simp [gdet, hδ, hγ']) hg
  · subst hδ
    simp only [gdet, mul_zero, zero_sub, ne_eq, neg_eq_zero] at hg
    have hc : β * γ ^ 3 ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul hg) (pow_ne_zero 3 (right_ne_zero_of_mul hg))
    refine ⟨β * γ ^ 3 * (β * γ ^ 3), mul_ne_zero hc hc, Or.inr ?_⟩
    rw [hA, hB]; simp only [map_mul, map_pow]; ring

/-- **Rigidity in degree two, partner source** (characteristic zero): a sign-homogeneous
common pull of `cubCub k r a` is a nonzero multiple of `cubCub k r a` or of
`sqLinLin k r a`. Project-local. -/
theorem signHom_pull_cubCub [CharZero K] {k : Fin 3} {r a : Fin 4 → K} (hd : SLCData r a)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (cubCub k r a) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (cubCub k r a) (fun _ ↦ g) = C c * cubCub k r a ∨
      cubePull (cubCub k r a) (fun _ ↦ g) = C c * sqLinLin k r a) := by
  obtain ⟨α, β, γ, δ⟩ := g
  obtain ⟨hr, ha⟩ := hsll_ne_of_data hd
  have hMA : PolyMA (C κ * cubePull (cubCub k r a) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  rw [hsll_cubePull_cubCub, hsll_facePull_cub4_dual (hsll_sqEmb_inj k),
    hsll_facePull_cub4_dual (hsll_mirEmb_inj k)] at hPP ⊢
  have hg' := hsll_gdet_swap hg
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hsll_polyMA_M (K := K) k a
  have hA0 := facePull_ne_zero h1 (hsll_lin4_ne_zero (hsll_sqEmb_inj k) hr) h2 hg'
  have hB0 := facePull_ne_zero h3 (hsll_lin4_ne_zero (hsll_mirEmb_inj k) ha) h4 hg'
  have hAP := parityPure_left_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hsll_disj k) hPP hB0
  have hBP := parityPure_right_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hsll_disj k) hPP hA0
  rw [hsll_sqLinLin_eq, hsll_cubCub_eq]
  rcases hsll_lin4_pull (hsll_sqEmb_inj k) hr hg' hAP with ⟨hγ, hA⟩ | ⟨hδ, hA⟩ <;>
    rcases hsll_lin4_pull (hsll_mirEmb_inj k) ha hg' hBP with ⟨hγ', hB⟩ | ⟨hδ', hB⟩
  · subst hγ
    simp only [gdet, zero_mul, zero_sub, ne_eq, neg_eq_zero] at hg
    have hc : γ * β ^ 3 ≠ 0 :=
      mul_ne_zero (right_ne_zero_of_mul hg) (pow_ne_zero 3 (left_ne_zero_of_mul hg))
    refine ⟨γ * β ^ 3 * (γ * β ^ 3), mul_ne_zero hc hc, Or.inr ?_⟩
    rw [hA, hB]; simp only [map_mul, map_pow]; ring
  · exact absurd (show gdet (α, β, γ, δ) = 0 by simp [gdet, hγ, hδ']) hg
  · exact absurd (show gdet (α, β, γ, δ) = 0 by simp [gdet, hδ, hγ']) hg
  · subst hδ
    simp only [gdet, zero_mul, sub_zero] at hg
    have hc : δ * α ^ 3 ≠ 0 :=
      mul_ne_zero (right_ne_zero_of_mul hg) (pow_ne_zero 3 (left_ne_zero_of_mul hg))
    refine ⟨δ * α ^ 3 * (δ * α ^ 3), mul_ne_zero hc hc, Or.inl ?_⟩
    rw [hA, hB]; simp only [map_mul, map_pow]; ring

end RigidLin

/-! ## Degree two: recognition -/

section RecogLin

private theorem hsll_coeff_sqLinLin (k : Fin 3) (r a : Fin 4 → K) (S : Finset (Fin 8)) :
    (sqLinLin k r a).coeff (Multiaffine.squarefreeExponent S) =
      (∑ i, if ({sqEmb k i} : Finset (Fin 8)) = S ∩ univ.image (sqEmb k) then r i else 0) *
        ∑ j, if ({mirEmb k j} : Finset (Fin 8)) = S ∩ univ.image (mirEmb k) then a j else 0 := by
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hsll_polyMA_M (K := K) k a
  rw [hsll_sqLinLin_eq, coeff_mul_of_disjoint h1 h3 h2 h4 (hsll_disj k), hsll_union_univ,
    if_pos (subset_univ _), hsll_coeff_lin4, hsll_coeff_lin4]

private theorem hsll_coeff_cubCub (k : Fin 3) (r a : Fin 4 → K) (S : Finset (Fin 8)) :
    (cubCub k r a).coeff (Multiaffine.squarefreeExponent S) =
      (∑ i, if (univ.image (sqEmb k)).erase (sqEmb k i) = S ∩ univ.image (sqEmb k)
          then r i else 0) *
        ∑ j, if (univ.image (mirEmb k)).erase (mirEmb k j) = S ∩ univ.image (mirEmb k)
          then a j else 0 := by
  obtain ⟨-, -, h1, h2⟩ := hsll_polyMA_V (K := K) k r
  obtain ⟨-, -, h3, h4⟩ := hsll_polyMA_M (K := K) k a
  rw [hsll_cubCub_eq, coeff_mul_of_disjoint h1 h3 h2 h4 (hsll_disj k), hsll_union_univ,
    if_pos (subset_univ _), hsll_coeff_cub4 (hsll_sqEmb_inj k), hsll_coeff_cub4 (hsll_mirEmb_inj k)]

private theorem hsll_G1 (k : Fin 3) (i j : Fin 4) :
    ({sqEmb k i, mirEmb k j} : Finset (Fin 8)) ∩ univ.image (sqEmb k) = {sqEmb k i} ∧
      ({sqEmb k i, mirEmb k j} : Finset (Fin 8)) ∩ univ.image (mirEmb k) = {mirEmb k j} := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private theorem hsll_G2 {k k' : Fin 3} (hk : k ≠ k') (j : Fin 4) :
    ∃ i, ∀ i', ({sqEmb k' i'} : Finset (Fin 8)) ≠
      ({sqEmb k i, mirEmb k j} : Finset (Fin 8)) ∩ univ.image (sqEmb k') := by
  revert hk
  fin_cases k <;> fin_cases k' <;> fin_cases j <;> decide

private theorem hsll_G3 (k k' : Fin 3) (j i : Fin 4) :
    ({sqEmb k' i} : Finset (Fin 8)) ≠
      ((univ.image (sqEmb k)).erase (sqEmb k 0) ∪ (univ.image (mirEmb k)).erase (mirEmb k j)) ∩
        univ.image (sqEmb k') := by
  fin_cases k <;> fin_cases k' <;> fin_cases j <;> fin_cases i <;> decide

private theorem hsll_G4 (k : Fin 3) (j : Fin 4) :
    ((univ.image (sqEmb k)).erase (sqEmb k 0) ∪ (univ.image (mirEmb k)).erase (mirEmb k j)) ∩
        univ.image (sqEmb k) = (univ.image (sqEmb k)).erase (sqEmb k 0) ∧
      ((univ.image (sqEmb k)).erase (sqEmb k 0) ∪ (univ.image (mirEmb k)).erase (mirEmb k j)) ∩
        univ.image (mirEmb k) = (univ.image (mirEmb k)).erase (mirEmb k j) := by
  fin_cases k <;> fin_cases j <;> decide

private theorem hsll_coeff_sqLinLin_ij (k : Fin 3) (r a : Fin 4 → K) (i j : Fin 4) :
    (sqLinLin k r a).coeff (Multiaffine.squarefreeExponent {sqEmb k i, mirEmb k j}) =
      r i * a j := by
  rw [hsll_coeff_sqLinLin, (hsll_G1 k i j).1, (hsll_G1 k i j).2,
    hsll_sum_single (hsll_sqEmb_inj k), hsll_sum_single (hsll_mirEmb_inj k)]

/-- **Recognition inside the degree-two shape** (any field): a nonzero multiple of
`sqLinLin k r a` equal to `sqLinLin k' r' a'` forces `k' = k`, `r' = t r`, `a' = s a`.
Project-local. -/
theorem slcOrbit_of_sqLinLin_eq {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    {c : K} (hc : c ≠ 0) (h : C c * sqLinLin k r a = sqLinLin k' r' a') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ a' = s • a := by
  obtain ⟨hr, -, ha⟩ := hd
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
  have hco : ∀ S : Finset (Fin 8), c * (sqLinLin k r a).coeff (Multiaffine.squarefreeExponent S) =
      (sqLinLin k' r' a').coeff (Multiaffine.squarefreeExponent S) := fun S ↦ by
    rw [← h, coeff_C_mul]
  have hkk : k' = k := by
    by_contra hne
    obtain ⟨i, hi⟩ := hsll_G2 (Ne.symm hne) j₀
    have e1 := hco {sqEmb k i, mirEmb k j₀}
    rw [hsll_coeff_sqLinLin_ij, hsll_coeff_sqLinLin,
      sum_eq_zero (fun i' _ ↦ if_neg (hi i')), zero_mul] at e1
    exact mul_ne_zero hc (mul_ne_zero (hr i) hj₀) e1
  subst hkk
  have hij : ∀ i j, c * (r i * a j) = r' i * a' j := fun i j ↦ by
    have := hco {sqEmb k' i, mirEmb k' j}
    rwa [hsll_coeff_sqLinLin_ij, hsll_coeff_sqLinLin_ij] at this
  have ha' : a' j₀ ≠ 0 := by
    intro h0
    have := hij 0 j₀
    rw [h0, mul_zero] at this
    exact mul_ne_zero hc (mul_ne_zero (hr 0) hj₀) this
  have hr' : ∀ i, r' i = (c * a j₀ / a' j₀) * r i := fun i ↦ by
    field_simp
    linear_combination -(hij i j₀)
  have ht : c * a j₀ / a' j₀ ≠ 0 := div_ne_zero (mul_ne_zero hc hj₀) ha'
  refine ⟨rfl, c * a j₀ / a' j₀, c / (c * a j₀ / a' j₀), ht, div_ne_zero hc ht,
    funext fun i ↦ by simp [hr' i], funext fun j ↦ ?_⟩
  have hj : a j₀ ≠ 0 := hj₀
  have e := hij 0 j
  rw [hr' 0] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  have h0 : r 0 ≠ 0 := hr 0
  rw [show c / (c * a j₀ / a' j₀) = a' j₀ / a j₀ by field_simp, div_mul_eq_mul_div,
    eq_div_iff hj]
  field_simp at e
  linear_combination -e

/-- **The two degree-two shapes are distinct** (any field): no nonzero multiple of
`cubCub k r a` equals `sqLinLin k' r' a'`. Project-local. -/
theorem sqLinLin_ne_cubCub {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    {c : K} (hc : c ≠ 0) : C c * cubCub k r a ≠ sqLinLin k' r' a' := by
  obtain ⟨hr, -, ha⟩ := hd
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
  intro h
  have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent
    ((univ.image (sqEmb k)).erase (sqEmb k 0) ∪ (univ.image (mirEmb k)).erase (mirEmb k j₀)))) h
  simp only [coeff_C_mul] at e1
  rw [hsll_coeff_cubCub, (hsll_G4 k j₀).1, (hsll_G4 k j₀).2,
    hsll_sum_erase (hsll_sqEmb_inj k), hsll_sum_erase (hsll_mirEmb_inj k), hsll_coeff_sqLinLin,
    sum_eq_zero (fun i _ ↦ if_neg (hsll_G3 k k' j₀ i)), zero_mul] at e1
  exact mul_ne_zero hc (mul_ne_zero (hr 0) hj₀) e1

private theorem hsll_anti_C (c : K) (P : MvPolynomial (Fin 8) K) :
    cubePull (C c * P) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) =
      C c * cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) :=
  cubePull_C_mul c P _

/-- **Recognition inside the degree-six partner** (any field). Project-local. -/
theorem slcOrbit_of_cubCub_eq {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    {c : K} (hc : c ≠ 0) (h : C c * cubCub k r a = cubCub k' r' a') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ a' = s • a := by
  have h' := congrArg (fun P ↦ cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K)))) h
  simp only [hsll_anti_C, cubePull_anti_cubCub] at h'
  exact slcOrbit_of_sqLinLin_eq hd hc h'

/-- **The two degree-two shapes are distinct**, exchanged (any field). Project-local. -/
theorem cubCub_ne_sqLinLin {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    {c : K} (hc : c ≠ 0) : C c * sqLinLin k r a ≠ cubCub k' r' a' := by
  intro h
  have h' := congrArg (fun P ↦ cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K)))) h
  simp only [hsll_anti_C, cubePull_anti_sqLinLin, cubePull_anti_cubCub] at h'
  exact sqLinLin_ne_cubCub hd hc h'

end RecogLin

/-! ## Degree two: the twist-closed family and the classes -/

section ClosedLin

/-- The two degree-two shapes indexed by a Boolean (`false`: `sqLinLin`, `true`: `cubCub`). -/
private def shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  cond b (cubCub k r a) (sqLinLin k r a)

private theorem hsll_polyMA_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    PolyMA (shp b k r a) := by
  cases b
  · exact polyMA_sqLinLin k r a
  · exact polyMA_cubCub k r a

private theorem hsll_signHom_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    SignHom (evalP (shp b k r a)) := by
  cases b
  · exact signHom_sqLinLin k r a
  · exact signHom_cubCub k r a

private theorem hsll_rename_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    rename (Symmetry.gen 2) (shp b k r a) = shp b (rhoK k) (swap12 r) (swap12 a) := by
  cases b
  · exact rename_sqLinLin k r a
  · exact rename_cubCub k r a

private theorem hsll_checker_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (shp b k r a) checkerMu = shp b k (chiV r) (chiM a) := by
  cases b
  · exact cubePull_checkerMu_sqLinLin k r a
  · exact cubePull_checkerMu_cubCub k r a

private theorem hsll_rigid_shp [CharZero K] (b : Bool) {k : Fin 3} {r a : Fin 4 → K}
    (hd : SLCData r a) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (shp b k r a) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ ∃ b'' : Bool, cubePull (shp b k r a) (fun _ ↦ g) = C c * shp b'' k r a := by
  cases b
  · obtain ⟨c, hc, h1 | h1⟩ := signHom_pull_sqLinLin hd hg hκ h
    · exact ⟨c, hc, false, h1⟩
    · exact ⟨c, hc, true, h1⟩
  · obtain ⟨c, hc, h1 | h1⟩ := signHom_pull_cubCub hd hg hκ h
    · exact ⟨c, hc, true, h1⟩
    · exact ⟨c, hc, false, h1⟩

private theorem hsll_chiV_smul (t : K) (r : Fin 4 → K) : chiV (t • r) = t • chiV r := by
  funext i; fin_cases i <;> simp [chiV]

private theorem hsll_chiM_smul (t : K) (r : Fin 4 → K) : chiM (t • r) = t • chiM r := by
  funext i; fin_cases i <;> simp [chiM]

private theorem hsll_swap12_smul (t : K) (r : Fin 4 → K) : swap12 (t • r) = t • swap12 r := by
  funext i; fin_cases i <;> simp [swap12]

private theorem hsll_chiV_chiV (r : Fin 4 → K) : chiV (chiV r) = r := by
  funext i; fin_cases i <;> simp [chiV]

private theorem hsll_chiM_chiM (r : Fin 4 → K) : chiM (chiM r) = r := by
  funext i; fin_cases i <;> simp [chiM]

private theorem hsll_swap12_chiV (r : Fin 4 → K) : swap12 (chiV r) = chiV (swap12 r) := by
  funext i; fin_cases i <;> simp [chiV, swap12]

private theorem hsll_swap12_chiM (r : Fin 4 → K) : swap12 (chiM r) = chiM (swap12 r) := by
  funext i; fin_cases i <;> simp [chiM, swap12]

private theorem hsll_rhoK_rhoK (k : Fin 3) : rhoK (rhoK k) = k := by
  fin_cases k <;> rfl

private theorem hsll_orbit_refl (k : Fin 3) (r a : Fin 4 → K) : SLCOrbit k r a k r a :=
  ⟨1, 1, one_ne_zero, one_ne_zero, Or.inl ⟨rfl, by simp, by simp⟩⟩

private theorem hsll_orbit_chi {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') : SLCOrbit k r a k' (chiV r') (chiM a') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨t, s, ht, hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, hsll_chiV_smul _ _, hsll_chiM_smul _ _⟩)
  · exact Or.inl ⟨rfl, by rw [hsll_chiV_smul, hsll_chiV_chiV],
      by rw [hsll_chiM_smul, hsll_chiM_chiM]⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hsll_chiV_smul _ _, hsll_chiM_smul _ _⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hsll_chiV_smul, hsll_chiV_chiV],
      by rw [hsll_chiM_smul, hsll_chiM_chiM]⟩))

private theorem hsll_orbit_rho {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') : SLCOrbit k r a (rhoK k') (swap12 r') (swap12 a') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨t, s, ht, hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hsll_swap12_smul _ _, hsll_swap12_smul _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hsll_swap12_smul, hsll_swap12_chiV],
      by rw [hsll_swap12_smul, hsll_swap12_chiM]⟩))
  · exact Or.inl ⟨hsll_rhoK_rhoK k, by rw [hsll_swap12_smul, hsll_swap12_swap12],
      by rw [hsll_swap12_smul, hsll_swap12_swap12]⟩
  · exact Or.inr (Or.inl ⟨hsll_rhoK_rhoK k,
      by rw [hsll_swap12_smul, hsll_swap12_chiV, hsll_swap12_swap12],
      by rw [hsll_swap12_smul, hsll_swap12_chiM, hsll_swap12_swap12]⟩)

private theorem hsll_orbit_smul {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    SLCOrbit k r a k' (u • r') (v • a') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨u * t, v * s, mul_ne_zero hu ht, mul_ne_zero hv hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩
  · exact Or.inr (Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩))

private theorem hsll_family_shp {k : Fin 3} {r a : Fin 4 → K} {R : MvPolynomial (Fin 8) K}
    (hR : sllFamily k r a R) :
    ∃ κ, κ ≠ 0 ∧ ∃ b k' r' a', SLCOrbit k r a k' r' a' ∧ R = C κ * shp b k' r' a' := by
  obtain ⟨κ, hκ, k', r', a', hb, rfl | rfl⟩ := hR
  · exact ⟨κ, hκ, false, k', r', a', hb, rfl⟩
  · exact ⟨κ, hκ, true, k', r', a', hb, rfl⟩

private theorem hsll_shp_family {k : Fin 3} {r a : Fin 4 → K} {κ : K} (hκ : κ ≠ 0) (b : Bool)
    {k' : Fin 3} {r' a' : Fin 4 → K} (hb : SLCOrbit k r a k' r' a') :
    sllFamily k r a (C κ * shp b k' r' a') := by
  cases b
  · exact ⟨κ, hκ, k', r', a', hb, Or.inl rfl⟩
  · exact ⟨κ, hκ, k', r', a', hb, Or.inr rfl⟩

/-- **Members of the degree-two family are multi-affine** (any field). Project-local. -/
theorem polyMA_of_sllFamily {k : Fin 3} {r a : Fin 4 → K} (R : MvPolynomial (Fin 8) K)
    (hR : sllFamily k r a R) : PolyMA R := by
  obtain ⟨κ, -, b, k', r', a', -, rfl⟩ := hsll_family_shp hR
  exact hsll_polyMA_C_mul (hsll_polyMA_shp b k' r' a') κ

private theorem hsll_reduce [CharZero K] {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) (hb : SLCOrbit k r a k' r' a') {t κ : K} (ht : t ≠ 0) (hκ : κ ≠ 0)
    (b ε : Bool) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (cond ε (rename (Symmetry.gen 2) (C t * shp b k' r' a'))
      (C t * shp b k' r' a')) (fun _ ↦ g)))) :
    ∃ c b'' k'' r'' a'', c ≠ 0 ∧ SLCOrbit k r a k'' r'' a'' ∧
      C κ * cubePull (cond ε (rename (Symmetry.gen 2) (C t * shp b k' r' a'))
        (C t * shp b k' r' a')) (fun _ ↦ g) = C c * shp b'' k'' r'' a'' := by
  have hsrc : ∃ k₁ r₁ a₁, SLCOrbit k r a k₁ r₁ a₁ ∧
      cond ε (rename (Symmetry.gen 2) (C t * shp b k' r' a')) (C t * shp b k' r' a') =
        C t * shp b k₁ r₁ a₁ := by
    cases ε
    · exact ⟨k', r', a', hb, rfl⟩
    · exact ⟨_, _, _, hsll_orbit_rho hb,
        by rw [Bool.cond_true, map_mul, rename_C, hsll_rename_shp]⟩
  obtain ⟨k₁, r₁, a₁, hb', hsrc⟩ := hsrc
  rw [hsrc, cubePull_C_mul, ← mul_assoc, ← C_mul] at hs ⊢
  have hD := slcData_of_slcOrbit hd hb'
  obtain ⟨c, hc, b'', hE⟩ := hsll_rigid_shp b hD hg (mul_ne_zero hκ ht) hs
  refine ⟨κ * t * c, b'', k₁, r₁, a₁, mul_ne_zero (mul_ne_zero hκ ht) hc, hb', ?_⟩
  rw [hE, ← mul_assoc, ← C_mul]

/-- **The degree-two family is twist-closed** (characteristic zero, `SLCData r a`).
Project-local. -/
theorem twistClosed_sllFamily [CharZero K] {k : Fin 3} {r a : Fin 4 → K} (hd : SLCData r a) :
    TwistClosed (sllFamily k r a) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨t, ht0, b, k', r', a', hb, rfl⟩ := hsll_family_shp hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨c, b'', k'', r'', a'', hc, horb, heq⟩ := hsll_reduce hd hb ht0 hκ b ε hg hsign
  rw [heq, twist_evalP_eq_evalP_cubePull (hsll_polyMA_C_mul (hsll_polyMA_shp _ _ _ _) c),
    show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
    cubePull_C_mul, hsll_checker_shp] at ht
  refine ⟨_, hsll_shp_family hc b'' (hsll_orbit_chi horb), 1, one_ne_zero, false, (1, 0, 0, 1),
    by simp [gdet], ?_⟩
  rw [Bool.cond_false, cubePull_id (hsll_polyMA_C_mul (hsll_polyMA_shp _ _ _ _) _), C_1,
    one_mul]
  exact MvPolynomial.funext fun x ↦ congrFun ht x

private theorem hsll_lin4_smul (e : Fin 4 → Fin 8) (t : K) (r : Fin 4 → K) :
    lin4 e (t • r) = C t * lin4 e r := by
  simp only [lin4, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private theorem hsll_cub4_smul (e : Fin 4 → Fin 8) (t : K) (r : Fin 4 → K) :
    cub4 e (t • r) = C t * cub4 e r := by
  simp only [cub4, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private theorem hsll_shp_smul (b : Bool) (k : Fin 3) (r a : Fin 4 → K) (t s : K) :
    shp b k (t • r) (s • a) = C (t * s) * shp b k r a := by
  cases b
  · simp only [shp, cond, hsll_sqLinLin_eq, hsll_lin4_smul, map_mul]; ring
  · simp only [shp, cond, hsll_cubCub_eq, hsll_cub4_smul, map_mul]; ring

private theorem hsll_neg_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) (f : Fin 8 → K) :
    evalP (shp b k r a) (fun j ↦ -f j) = 1 * evalP (shp b k r a) f := by
  cases b
  · simp only [shp, cond, evalP, hsll_sqLinLin_eq, eval_mul, hsll_signHom_lin4]
    ring
  · simp only [shp, cond, evalP, hsll_cubCub_eq, eval_mul, hsll_signHom_cub4]
    ring

private theorem hsll_step_smul (b : Bool) (k : Fin 3) (r a : Fin 4 → K) {t s : K} (ht : t ≠ 0)
    (hs : s ≠ 0) : U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b k (t • r) (s • a))) := by
  rw [hsll_shp_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hsll_polyMA_shp b k r a),
    multiAffine_evalP (hsll_polyMA_C_mul (hsll_polyMA_shp b k r a) _),
    Or.inl ⟨t * s, mul_ne_zero ht hs, ?_⟩⟩
  funext f
  simp [evalP]

private theorem hsll_step_rho (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b (rhoK k) (swap12 r) (swap12 a))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hsll_polyMA_shp b k r a),
    multiAffine_evalP (hsll_polyMA_shp _ _ _ _),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, hsll_rename_shp])))⟩

private theorem hsll_step_twist (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b k (chiV r) (chiM a))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hsll_polyMA_shp b k r a),
    multiAffine_evalP (hsll_polyMA_shp _ _ _ _),
    Or.inr (Or.inr (Or.inr ⟨by
      rw [twist_evalP_eq_evalP_cubePull (hsll_polyMA_shp b k r a),
        show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
        hsll_checker_shp], 1, one_ne_zero, hsll_neg_shp b k r a⟩))⟩

private theorem hsll_equiv_of_orbit (b : Bool) {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') :
    U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b k' r' a')) := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hsll_step_smul b _ r a ht hs
  · exact Relation.EqvGen.trans _ _ _ (hsll_step_twist b _ r a)
      (hsll_step_smul b _ _ _ ht hs)
  · exact Relation.EqvGen.trans _ _ _ (hsll_step_rho b _ r a)
      (hsll_step_smul b _ _ _ ht hs)
  · exact Relation.EqvGen.trans _ _ _ (hsll_step_rho b _ r a)
      (Relation.EqvGen.trans _ _ _ (hsll_step_twist b _ _ _) (hsll_step_smul b _ _ _ ht hs))

/-- **Orbit data give declared-equivalent degree-two shapes** (any field):
`SLCOrbit k r a k' r' a'` implies `sqLinLin k r a ~ sqLinLin k' r' a'`. Project-local. -/
theorem u0DeclEquiv_of_slcOrbit_sqLinLin {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') :
    U0DeclEquiv (evalP (sqLinLin k r a)) (evalP (sqLinLin k' r' a')) :=
  hsll_equiv_of_orbit false h

/-- **Orbit data give declared-equivalent degree-six partners** (any field). Project-local. -/
theorem u0DeclEquiv_of_slcOrbit_cubCub {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') :
    U0DeclEquiv (evalP (cubCub k r a)) (evalP (cubCub k' r' a')) :=
  hsll_equiv_of_orbit true h

private theorem hsll_recog_shp {b b'' : Bool} {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) {c : K} (hc : c ≠ 0) (h : C c * shp b'' k r a = shp b k' r' a') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ a' = s • a := by
  cases b <;> cases b''
  · exact slcOrbit_of_sqLinLin_eq hd hc h
  · exact absurd h (sqLinLin_ne_cubCub hd hc)
  · exact absurd h (cubCub_ne_sqLinLin hd hc)
  · exact slcOrbit_of_cubCub_eq hd hc h

private theorem hsll_iff_shp [CharZero K] (b : Bool) {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) :
    U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b k' r' a')) ↔ SLCOrbit k r a k' r' a' := by
  refine ⟨fun h ↦ ?_, hsll_equiv_of_orbit b⟩
  have h1 : evalP (C 1 * shp b k r a) = evalP (shp b k r a) := by rw [C_1, one_mul]
  rw [← h1] at h
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_sllFamily (k := k) (r := r) (a := a))
    (twistClosed_sllFamily hd) (hsll_shp_family one_ne_zero b (hsll_orbit_refl k r a)) h
  obtain ⟨t, ht, b1, k1, r1, a1, hb1, rfl⟩ := hsll_family_shp hR
  obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
  have hsign : SignHom (evalP (C κ * cubePull (cond e (rename (Symmetry.gen 2)
      (C t * shp b1 k1 r1 a1)) (C t * shp b1 k1 r1 a1)) (fun _ ↦ g))) :=
    hE ▸ hsll_signHom_shp b k' r' a'
  obtain ⟨c, b'', k'', r'', a'', hc, horb, heq⟩ := hsll_reduce hd hb1 ht hκ b1 e hg hsign
  rw [heq] at hE
  obtain ⟨rfl, u, v, hu, hv, rfl, rfl⟩ :=
    hsll_recog_shp (slcData_of_slcOrbit hd horb) hc hE.symm
  exact hsll_orbit_smul horb hu hv

/-- **The square kernel with linear content modulo the declared relation** (characteristic
zero, both data): `sqLinLin k r a ~ sqLinLin k' r' a'` iff `SLCOrbit k r a k' r' a'`. No
witness hypothesis. Project-local; one kind of the reducible list in degree two, not
O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqLinLin_iff [CharZero K] {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) (_hd' : SLCData r' a') :
    U0DeclEquiv (evalP (sqLinLin k r a)) (evalP (sqLinLin k' r' a')) ↔
      SLCOrbit k r a k' r' a' :=
  hsll_iff_shp false hd

/-- **The degree-six partner modulo the declared relation** (characteristic zero, both data).
Project-local; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_cubCub_iff [CharZero K] {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) (_hd' : SLCData r' a') :
    U0DeclEquiv (evalP (cubCub k r a)) (evalP (cubCub k' r' a')) ↔
      SLCOrbit k r a k' r' a' :=
  hsll_iff_shp true hd

end ClosedLin

/-! ## Degree three: definitions -/

section DefsQuad

/-- **The mirror square as a finset** `univ.image (mirEmb k)`. Project-local (Q18). -/
def mirSet (k : Fin 3) : Finset (Fin 8) := Finset.univ.image (mirEmb k)

/-- **Square-linear kernel with quadratic content** `faceLin k r · quadPoly q` (degree three).
Project-local. -/
def sqQuadM (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  faceLin k r * quadPoly q

/-- **Its inversion partner** `faceCub k r · antiQuadOn (mirSet k) q` (degree five).
Project-local. -/
def antiSqQuadM (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  faceCub k r * antiQuadOn (mirSet k) q

/-- **Data of the degree-three kind**: all `rᵢ ≠ 0`, `r₀ r₃ = r₁ r₂`, `q` symmetric with zero
diagonal, supported on pairs in the mirror square, and nonzero. Project-local. -/
def SQMData (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) : Prop :=
  (∀ i, r i ≠ 0) ∧ r 0 * r 3 = r 1 * r 2 ∧ (∀ s t, q s t = q t s) ∧ (∀ s, q s s = 0) ∧
    (∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) ∧ ∃ s t, q s t ≠ 0

/-- The checkerboard on quadratic content. Project-local. -/
def chiQ (q : Fin 8 → Fin 8 → K) : Fin 8 → Fin 8 → K :=
  fun s t ↦ checkerboard s * checkerboard t * q s t

/-- The reversal on quadratic content. Project-local. -/
def rhoQ (q : Fin 8 → Fin 8 → K) : Fin 8 → Fin 8 → K :=
  fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t)

/-- **The degree-three orbit** of `(k, r, q)` under scalars, the checkerboard and the reversal.
Project-local. -/
def SQMOrbit (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) (k' : Fin 3) (r' : Fin 4 → K)
    (q' : Fin 8 → Fin 8 → K) : Prop :=
  ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧
    ((k' = k ∧ r' = t • r ∧ q' = s • q) ∨ (k' = k ∧ r' = t • chiV r ∧ q' = s • chiQ q) ∨
      (k' = rhoK k ∧ r' = t • swap12 r ∧ q' = s • rhoQ q) ∨
      (k' = rhoK k ∧ r' = t • chiV (swap12 r) ∧ q' = s • chiQ (rhoQ q)))

/-- **The degree-three family**: nonzero multiples of either shape at orbit data.
Project-local. -/
def sqmFamily (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K)
    (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∃ k' r' q', SQMOrbit k r q k' r' q' ∧
    (R = C κ * sqQuadM k' r' q' ∨ R = C κ * antiSqQuadM k' r' q')

end DefsQuad

/-! ### Quadratic content on a face -/

section Content

private theorem hsqm_mono_set (A : Finset (Fin 8)) (c : K) :
    monomial (Multiaffine.squarefreeExponent A) c = C c * ∏ u ∈ A, (X u : MvPolynomial (Fin 8) K) := by
  rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hsqm_quad_mono (q : Fin 8 → Fin 8 → K) :
    quadPoly q = ∑ s, ∑ t, if s < t then
      monomial (Multiaffine.squarefreeExponent ({s, t} : Finset (Fin 8))) (q s t) else 0 := by
  rw [quadPoly]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · rw [hsqm_mono_set, prod_pair h.ne]
  · rfl

private theorem hsqm_anti_mono (U : Finset (Fin 8)) (q : Fin 8 → Fin 8 → K) :
    antiQuadOn U q = ∑ s, ∑ t, if s < t then
      monomial (Multiaffine.squarefreeExponent (U \ {s, t})) (q s t) else 0 := by
  rw [antiQuadOn]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · rw [hsqm_mono_set]
  · rfl

private theorem hsqm_polyMA_ite (p : Prop) [Decidable p] (A : Finset (Fin 8)) (c : K) :
    PolyMA (if p then monomial (Multiaffine.squarefreeExponent A) c else 0) := by
  split_ifs
  · exact hsll_polyMA_monomial _ _
  · intro v; simp

private theorem hsqm_polyMA_quad (q : Fin 8 → Fin 8 → K) : PolyMA (quadPoly q) := by
  rw [hsqm_quad_mono]
  exact hsll_polyMA_sum _ _ fun s _ ↦ hsll_polyMA_sum _ _ fun t _ ↦ hsqm_polyMA_ite _ _ _

private theorem hsqm_polyMA_anti (U : Finset (Fin 8)) (q : Fin 8 → Fin 8 → K) :
    PolyMA (antiQuadOn U q) := by
  rw [hsqm_anti_mono]
  exact hsll_polyMA_sum _ _ fun s _ ↦ hsll_polyMA_sum _ _ fun t _ ↦ hsqm_polyMA_ite _ _ _

private theorem hsqm_vars_quad {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) : (quadPoly q).vars ⊆ U := by
  rw [hsqm_quad_mono]
  refine hsll_vars_sum _ _ fun s _ ↦ hsll_vars_sum _ _ fun t _ ↦ ?_
  split_ifs
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      exact (hsll_vars_monomial _ _).trans (insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩)
  · simp

private theorem hsqm_vars_anti (U : Finset (Fin 8)) (q : Fin 8 → Fin 8 → K) :
    (antiQuadOn U q).vars ⊆ U := by
  rw [hsqm_anti_mono]
  refine hsll_vars_sum _ _ fun s _ ↦ hsll_vars_sum _ _ fun t _ ↦ ?_
  split_ifs
  · exact (hsll_vars_monomial _ _).trans sdiff_subset
  · simp

private theorem hsqm_facePull_zero (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    facePull U μ (0 : MvPolynomial (Fin 8) K) = 0 := by
  simp [facePull]

private theorem hsqm_chi_sq (u : Fin 8) : (checkerboard u : K) * checkerboard u = 1 := by
  fin_cases u <;> simp [checkerboard]

private theorem hsqm_checker_quad {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) :
    facePull U checkerMu (quadPoly q) = quadPoly (chiQ q) := by
  rw [hsqm_quad_mono, hsqm_quad_mono, hsll_facePull_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [hsll_facePull_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq, chiQ, hsqm_facePull_zero]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ U :=
        insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
      rw [hsll_facePull_monomial hsub, hsqm_mono_set, prod_pair h.ne, prod_pair h.ne]
      simp only [checkerMu, chiQ, C_0, zero_mul, zero_add, add_zero, C_1, prod_const_one,
        mul_one, map_mul]
      ring
  · exact hsqm_facePull_zero _ _

private theorem hsqm_checker_anti {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hχ : ∏ u ∈ U, (checkerboard u : K) = 1) :
    facePull U checkerMu (antiQuadOn U q) = antiQuadOn U (chiQ q) := by
  rw [hsqm_anti_mono, hsqm_anti_mono, hsll_facePull_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [hsll_facePull_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq, chiQ, hsqm_facePull_zero]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ U :=
        insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
      have hp : ∏ u ∈ U \ {s, t}, (checkerboard u : K) = checkerboard s * checkerboard t := by
        have h2 := prod_sdiff hsub (f := fun u ↦ (checkerboard u : K))
        rw [hχ, prod_pair h.ne] at h2
        linear_combination (checkerboard s * checkerboard t : K) * h2 -
          (∏ u ∈ U \ {s, t}, (checkerboard u : K)) *
            (checkerboard t * checkerboard t) * hsqm_chi_sq (K := K) s -
          (∏ u ∈ U \ {s, t}, (checkerboard u : K)) * hsqm_chi_sq (K := K) t
      rw [hsll_facePull_monomial sdiff_subset, hsqm_mono_set, Finset.sdiff_sdiff_eq_self hsub]
      simp only [checkerMu, chiQ, C_0, zero_mul, zero_add, add_zero, C_1, prod_const_one,
        mul_one, prod_mul_distrib]
      rw [← map_prod, hp, map_mul, map_mul, map_mul]
      ring
  · exact hsqm_facePull_zero _ _

private theorem hsqm_anti_quad {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) :
    facePull U (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) (quadPoly q) = antiQuadOn U q := by
  rw [facePull_quadPoly_d0 hsym hdiag hU]
  simp

end Content

/-! ### Degree-three shapes on the square -/

section SquareQuad

private theorem hsqm_mirSet (k : Fin 3) : mirSet k = univ.image (mirEmb k) := rfl

private theorem hsqm_card_mir (k : Fin 3) : (univ.image (mirEmb k)).card = 4 := by
  rw [card_image_of_injective _ (hsll_mirEmb_inj k)]; rfl

private theorem hsqm_sqQuadM_eq (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) :
    sqQuadM k r q = lin4 (sqEmb k) r * quadPoly q := by
  rw [sqQuadM, hsll_faceLin_eq]

private theorem hsqm_antiSqQuadM_eq (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) :
    antiSqQuadM k r q = cub4 (sqEmb k) r * antiQuadOn (univ.image (mirEmb k)) q := rfl

private theorem hsqm_cubePull_sqQuadM {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) (μ : Fin 8 → K × K × K × K) :
    cubePull (sqQuadM k r q) μ = facePull (univ.image (sqEmb k)) μ (lin4 (sqEmb k) r) *
      facePull (univ.image (mirEmb k)) μ (quadPoly q) := by
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  rw [hsqm_sqQuadM_eq, hsll_cubePull_split k h1 (hsqm_polyMA_quad q) h2 (hsqm_vars_quad hU)]

private theorem hsqm_cubePull_antiSqQuadM (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (antiSqQuadM k r q) μ = facePull (univ.image (sqEmb k)) μ (cub4 (sqEmb k) r) *
      facePull (univ.image (mirEmb k)) μ (antiQuadOn (univ.image (mirEmb k)) q) := by
  obtain ⟨-, -, h1, h2⟩ := hsll_polyMA_V (K := K) k r
  rw [hsqm_antiSqQuadM_eq, hsll_cubePull_split k h1 (hsqm_polyMA_anti _ q) h2
    (hsqm_vars_anti _ q)]

private theorem hsqm_rho_mem (k : Fin 3) (s : Fin 8) :
    s ∈ mirSet (rhoK k) ↔ Symmetry.gen 2 s ∈ mirSet k := by
  fin_cases k <;> fin_cases s <;> decide

private theorem hsqm_rho_rho (s : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 s) = s := by
  fin_cases s <;> rfl

private theorem hsqm_chi_rho (s : Fin 8) :
    (checkerboard (Symmetry.gen 2 s) : K) = checkerboard s := by
  fin_cases s <;> rfl

private theorem hsqm_chi_mir (k : Fin 3) : ∏ u ∈ univ.image (mirEmb k), (checkerboard u : K) = 1 := by
  rw [prod_image fun x _ y _ h ↦ hsll_mirEmb_inj k h]
  exact (hsll_chi_sq k).2

private theorem hsqm_parMu (A : K × K × K × K) : parMu A A = fun _ ↦ A := by
  funext i; fin_cases i <;> rfl

end SquareQuad

/-! ## Degree three: identities -/

section IdentQuad

/-- **The degree-three shape is multi-affine** (support clause, any field). Project-local. -/
theorem polyMA_sqQuadM {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) : PolyMA (sqQuadM k r q) := by
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  rw [hsqm_sqQuadM_eq]
  exact polyMA_mul_of_disjoint h1 (hsqm_polyMA_quad q) h2 (hsqm_vars_quad hU) (hsll_disj k)

/-- **The degree-five partner is multi-affine** (any field). Project-local. -/
theorem polyMA_antiSqQuadM (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) :
    PolyMA (antiSqQuadM k r q) := by
  obtain ⟨-, -, h1, h2⟩ := hsll_polyMA_V (K := K) k r
  rw [hsqm_antiSqQuadM_eq]
  exact polyMA_mul_of_disjoint h1 (hsqm_polyMA_anti _ q) h2 (hsqm_vars_anti _ q) (hsll_disj k)

private theorem hsqm_signHom_quad (q : Fin 8 → Fin 8 → K) (f : Fin 8 → K) :
    eval (fun j ↦ -f j) (quadPoly q) = eval f (quadPoly q) := by
  simp only [quadPoly, map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

private theorem hsqm_signHom_anti {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hU4 : U.card = 4) (f : Fin 8 → K) :
    eval (fun j ↦ -f j) (antiQuadOn U q) = eval f (antiQuadOn U q) := by
  simp only [antiQuadOn, map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ U :=
        insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
      have hc : (U \ {s, t}).card = 2 := by rw [card_sdiff_of_subset hsub, card_pair h.ne, hU4]
      simp only [map_mul, eval_C, map_prod, eval_X, prod_neg, hc]
      ring
  · simp

/-- **The degree-three shape is sign-homogeneous** (`ε = -1`). Project-local. -/
theorem signHom_sqQuadM (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) :
    SignHom (evalP (sqQuadM k r q)) := by
  refine ⟨-1, fun f ↦ ?_⟩
  simp only [evalP, hsqm_sqQuadM_eq, eval_mul, hsll_signHom_lin4, hsqm_signHom_quad]
  ring

/-- **The degree-five partner is sign-homogeneous** (`ε = -1`, support clause). Project-local. -/
theorem signHom_antiSqQuadM {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) :
    SignHom (evalP (antiSqQuadM k r q)) := by
  refine ⟨-1, fun f ↦ ?_⟩
  simp only [evalP, hsqm_antiSqQuadM_eq, eval_mul, hsll_signHom_cub4,
    hsqm_signHom_anti (U := univ.image (mirEmb k)) hU (hsqm_card_mir k)]
  ring

/-- **Inversion**: the constant pull by `(0, 1, 1, 0)` sends `sqQuadM k r q` to
`antiSqQuadM k r q` (`q` symmetric, zero diagonal, supported on the mirror square; any field).
Project-local. -/
theorem cubePull_anti_sqQuadM {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) :
    cubePull (sqQuadM k r q) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) =
      antiSqQuadM k r q := by
  rw [hsqm_cubePull_sqQuadM r hU, hsll_anti_lin4 (hsll_sqEmb_inj k),
    hsqm_anti_quad (U := univ.image (mirEmb k)) hsym hdiag hU,
    hsqm_antiSqQuadM_eq]

private theorem hsqm_gmul_anti :
    (fun _ : Fin 8 ↦ gmul ((0 : K), (1 : K), (1 : K), (0 : K)) ((0 : K), (1 : K), (1 : K), (0 : K))) =
      fun _ ↦ ((1 : K), (0 : K), (0 : K), (1 : K)) := by
  funext _; simp [gmul]

/-- **Inversion**, reverse direction (same hypotheses, any field). Project-local. -/
theorem cubePull_anti_antiSqQuadM {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) :
    cubePull (antiSqQuadM k r q) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) =
      sqQuadM k r q := by
  rw [← cubePull_anti_sqQuadM r hsym hdiag hU, cubePull_cubePull (polyMA_sqQuadM r hU),
    hsqm_gmul_anti, cubePull_id (polyMA_sqQuadM r hU)]

private theorem hsqm_supp_rho {k : Fin 3} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) :
    ∀ s t, rhoQ q s t ≠ 0 → s ∈ mirSet (rhoK k) ∧ t ∈ mirSet (rhoK k) := fun s t h ↦ by
  obtain ⟨hs, ht⟩ := hU _ _ h
  exact ⟨(hsqm_rho_mem k s).mpr hs, (hsqm_rho_mem k t).mpr ht⟩

private theorem hsqm_supp_chi {k : Fin 3} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) :
    ∀ s t, chiQ q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k := fun s t h ↦
  hU s t fun h0 ↦ h (by simp [chiQ, h0])

/-- **Reversal** on the degree-three shape (`q` symmetric, any field). Project-local. -/
theorem rename_sqQuadM (k : Fin 3) (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) :
    rename (Symmetry.gen 2) (sqQuadM k r q) = sqQuadM (rhoK k) (swap12 r) (rhoQ q) := by
  rw [hsqm_sqQuadM_eq, hsqm_sqQuadM_eq, map_mul, hsll_rename_lin4_rho _ _ (hsll_rho_sq k),
    rename_quadPoly hsym]
  rfl

/-- **Reversal** on the degree-five partner (`q` symmetric, zero diagonal, supported on the
mirror square; any field). Project-local. -/
theorem rename_antiSqQuadM (k : Fin 3) (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) :
    rename (Symmetry.gen 2) (antiSqQuadM k r q) =
      antiSqQuadM (rhoK k) (swap12 r) (rhoQ q) := by
  have h := cubePull_rename_gen_two (polyMA_sqQuadM r hU) ((0 : K), (1 : K), (1 : K), (0 : K))
    ((0 : K), (1 : K), (1 : K), (0 : K))
  rw [hsqm_parMu, cubePull_anti_sqQuadM r hsym hdiag hU, rename_sqQuadM k r hsym,
    cubePull_anti_sqQuadM (q := rhoQ q) (swap12 r) (fun s t ↦ hsym _ _) (fun s ↦ hdiag _)
      (hsqm_supp_rho hU)] at h
  exact h.symm

/-- **Checkerboard twist** on the degree-three shape (support clause, any field). Project-local. -/
theorem cubePull_checkerMu_sqQuadM {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) :
    cubePull (sqQuadM k r q) checkerMu = sqQuadM k (chiV r) (chiQ q) := by
  rw [hsqm_cubePull_sqQuadM r hU, hsll_checker_lin4, hsll_chiV_eq,
    hsqm_checker_quad (U := univ.image (mirEmb k)) hU,
    hsqm_sqQuadM_eq]

/-- **Checkerboard twist** on the degree-five partner (support clause, any field).
Project-local. -/
theorem cubePull_checkerMu_antiSqQuadM {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) :
    cubePull (antiSqQuadM k r q) checkerMu = antiSqQuadM k (chiV r) (chiQ q) := by
  rw [hsqm_cubePull_antiSqQuadM, hsll_checker_cub4 (hsll_sqEmb_inj k) _ (hsll_chi_sq k).1,
    hsll_chiV_eq, hsqm_checker_anti (U := univ.image (mirEmb k)) hU (hsqm_chi_mir k),
    hsqm_antiSqQuadM_eq]

private theorem hsqm_data_smul {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) {t s : K} (ht : t ≠ 0) (hs : s ≠ 0) : SQMData k (t • r) (s • q) := by
  obtain ⟨hr, hrel, hsym, hdiag, hU, s₀, t₀, h0⟩ := hd
  refine ⟨fun i ↦ by simp [hr i, ht], ?_, fun a b ↦ by simp [hsym a b], fun a ↦ by simp [hdiag a],
    fun a b h ↦ hU a b fun h' ↦ h (by simp [h']), s₀, t₀, by simp [hs, h0]⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination t ^ 2 * hrel

private theorem hsqm_data_chi {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) : SQMData k (chiV r) (chiQ q) := by
  obtain ⟨hr, hrel, hsym, hdiag, hU, s₀, t₀, h0⟩ := hd
  have hc : ∀ u, (checkerboard u : K) ≠ 0 := fun u h ↦ by
    have := hsqm_chi_sq (K := K) u; rw [h, zero_mul] at this; exact zero_ne_one this
  refine ⟨fun i ↦ by fin_cases i <;> simp [chiV, hr], by simp [chiV]; linear_combination hrel,
    fun a b ↦ by simp only [chiQ]; rw [hsym a b]; ring, fun a ↦ by simp [chiQ, hdiag a],
    hsqm_supp_chi hU, s₀, t₀, by simp [chiQ, hc, h0]⟩

private theorem hsqm_data_rho {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) : SQMData (rhoK k) (swap12 r) (rhoQ q) := by
  obtain ⟨hr, hrel, hsym, hdiag, hU, s₀, t₀, h0⟩ := hd
  refine ⟨fun i ↦ by fin_cases i <;> simp [swap12, hr], by simp [swap12]; linear_combination hrel,
    fun a b ↦ hsym _ _, fun a ↦ hdiag _, hsqm_supp_rho hU, Symmetry.gen 2 s₀, Symmetry.gen 2 t₀,
    by simp only [rhoQ, hsqm_rho_rho]; exact h0⟩

/-- **The degree-three orbit preserves the data** (any field). Project-local. -/
theorem sqmData_of_sqmOrbit {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (h : SQMOrbit k r q k' r' q') : SQMData k' r' q' := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hsqm_data_smul hd ht hs
  · exact hsqm_data_smul (hsqm_data_chi hd) ht hs
  · exact hsqm_data_smul (hsqm_data_rho hd) ht hs
  · exact hsqm_data_smul (hsqm_data_chi (hsqm_data_rho hd)) ht hs

end IdentQuad

/-! ## Degree three: rigidity -/

section RigidQuad

private theorem hsqm_exists_coeff_ne {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h : A ≠ 0) :
    ∃ S : Finset (Fin 8), A.coeff (Multiaffine.squarefreeExponent S) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [← Multiaffine.polynomial_recover A hA, Multiaffine.polynomial_eq_sum_monomial]
  simp [Multiaffine.recover, hc]

private theorem hsqm_coeff_linPoly (v : Fin 8 → K) (T : Finset (Fin 8)) :
    (linPoly v).coeff (Multiaffine.squarefreeExponent T) =
      ∑ s, if ({s} : Finset (Fin 8)) = T then v s else 0 := by
  simp only [linPoly, coeff_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← prod_singleton X s, ← hsqm_mono_set, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hsqm_single_ne_pair {s a b : Fin 8} (hab : a ≠ b) :
    ({s} : Finset (Fin 8)) ≠ {a, b} := fun h ↦ by
  have := congrArg card h
  rw [card_singleton, card_pair hab] at this
  exact absurd this (by decide)

private theorem hsqm_quad_ne_zero {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hdiag : ∀ s, q s s = 0) (hq : ∃ s t, q s t ≠ 0) : quadPoly q ≠ 0 := by
  obtain ⟨s₀, t₀, hq0⟩ := hq
  have hst : s₀ ≠ t₀ := fun h ↦ hq0 (by rw [h]; exact hdiag t₀)
  intro h
  have := coeff_quadPoly hsym hst
  rw [h] at this
  exact hq0 (by simpa using this.symm)

private theorem hsqm_coeff_anti_card {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hU4 : U.card = 4) {T : Finset (Fin 8)}
    (hT : T.card ≠ 2) : (antiQuadOn U q).coeff (Multiaffine.squarefreeExponent T) = 0 := by
  rw [hsqm_anti_mono, coeff_sum]
  refine sum_eq_zero fun s _ ↦ ?_
  rw [coeff_sum]
  refine sum_eq_zero fun t _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hU s t hq
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ U :=
        insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
      rw [coeff_monomial, if_neg]
      intro he
      rw [Multiaffine.squarefreeExponent_injective.eq_iff] at he
      apply hT
      rw [← he, card_sdiff_of_subset hsub, card_pair h.ne, hU4]
  · simp

private theorem hsqm_card_sdiff_single {U : Finset (Fin 8)} (hU4 : U.card = 4) (u : Fin 8) :
    3 ≤ (U \ {u}).card := by
  rw [sdiff_singleton_eq_erase]
  by_cases hu : u ∈ U
  · rw [card_erase_of_mem hu, hU4]
  · rw [erase_eq_self.mpr hu, hU4]; omega

private theorem hsqm_coeff_mid (U : Finset (Fin 8)) (w : Fin 8 → K) (T : Finset (Fin 8)) :
    (∑ u, C (w u) * ∏ k ∈ U \ {u}, (X k : MvPolynomial (Fin 8) K)).coeff
        (Multiaffine.squarefreeExponent T) = ∑ u, if U \ {u} = T then w u else 0 := by
  rw [coeff_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [coeff_C_mul, hsll_coeff_prodX]
  split_ifs <;> simp

private theorem hsqm_rowSum_out {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) {u : Fin 8} (hu : u ∉ U) : rowSum q u = 0 :=
  sum_eq_zero fun t _ ↦ by
    by_contra h
    exact hu (hU u t h).1

private theorem hsqm_quadTot_zero [CharZero K] {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0) (h0 : ∀ u, rowSum q u = 0) :
    quadTot q = 0 := by
  have := sum_rowSum hsym hdiag
  simp only [h0, sum_const_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left two_ne_zero

/-- **Content rigidity at `γ = 0`**: a parity-pure face pull of nonzero quadratic content on a
four-slot face is `α² δ²` times the content. -/
private theorem hsqm_quad_pull_c0 [CharZero K] {U : Finset (Fin 8)} (hU4 : U.card = 4)
    {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hq : ∃ s t, q s t ≠ 0) {α β δ : K}
    (hα : α ≠ 0) (hδ : δ ≠ 0)
    (hP : ParityPure (facePull U (fun _ ↦ (α, β, (0 : K), δ)) (quadPoly q))) :
    facePull U (fun _ ↦ (α, β, (0 : K), δ)) (quadPoly q) = C (α ^ 2 * δ ^ 2) * quadPoly q := by
  rw [facePull_quadPoly_c0 hsym hdiag hU, hU4] at hP ⊢
  obtain ⟨s₀, t₀, hq0⟩ := hq
  have hst : s₀ ≠ t₀ := fun h ↦ hq0 (by rw [h]; exact hdiag t₀)
  have hcoef : ∀ T : Finset (Fin 8),
      (C (δ ^ (4 - 2)) * (C (α ^ 2) * quadPoly q + C (α * β) * linPoly (rowSum q) +
        C (β ^ 2 * quadTot q))).coeff (Multiaffine.squarefreeExponent T) =
        δ ^ (4 - 2) * (α ^ 2 * (quadPoly q).coeff (Multiaffine.squarefreeExponent T) +
          α * β * (linPoly (rowSum q)).coeff (Multiaffine.squarefreeExponent T) +
          if ∅ = T then β ^ 2 * quadTot q else 0) := fun T ↦ by
    rw [coeff_C_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, hsll_coeff_C]
  have h1' : (C (δ ^ (4 - 2)) * (C (α ^ 2) * quadPoly q + C (α * β) * linPoly (rowSum q) +
      C (β ^ 2 * quadTot q))).coeff (Multiaffine.squarefreeExponent {s₀, t₀}) ≠ 0 := by
    rw [hcoef, coeff_quadPoly hsym hst, hsqm_coeff_linPoly,
      sum_eq_zero (fun s _ ↦ if_neg (hsqm_single_ne_pair hst)),
      if_neg (fun h ↦ by
        have := congrArg card h
        rw [card_empty, card_pair hst] at this
        exact absurd this (by decide)), mul_zero, add_zero, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hδ) (mul_ne_zero (pow_ne_zero 2 hα) hq0)
  have hrow : ∀ u, β * rowSum q u = 0 := fun u ↦ by
    have h2 := hsll_parity_contra hP h1' (T := {u})
      (by rw [card_pair hst, card_singleton]; decide)
    rw [hcoef, coeff_quadPoly_of_card_ne q (by rw [card_singleton]; decide), hsqm_coeff_linPoly,
      if_neg (singleton_ne_empty u).symm] at h2
    simp only [singleton_inj, sum_ite_eq', sum_ite_eq, mem_univ, if_true, mul_zero, zero_add,
      add_zero] at h2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hδ)) with h | h
    · rw [(mul_eq_zero.mp h).resolve_left hα, zero_mul]
    · rw [h, mul_zero]
  by_cases hβ : β = 0
  · subst hβ
    simp only [mul_zero, zero_mul, C_0, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, map_mul]
    norm_num
    ring
  · have h0 : ∀ u, rowSum q u = 0 := fun u ↦ (mul_eq_zero.mp (hrow u)).resolve_left hβ
    rw [hsqm_quadTot_zero hsym hdiag h0, show rowSum q = 0 from funext h0]
    simp only [linPoly, Pi.zero_apply, C_0, zero_mul, sum_const_zero, mul_zero, add_zero,
      map_mul]
    norm_num
    ring

/-- **Content rigidity at `δ = 0`**: a parity-pure face pull of nonzero quadratic content on a
four-slot face is `β² γ²` times the anti-diagonal content. -/
private theorem hsqm_quad_pull_d0 [CharZero K] {U : Finset (Fin 8)} (hU4 : U.card = 4)
    {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hq : ∃ s t, q s t ≠ 0) {α β γ : K}
    (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hP : ParityPure (facePull U (fun _ ↦ (α, β, γ, (0 : K))) (quadPoly q))) :
    facePull U (fun _ ↦ (α, β, γ, (0 : K))) (quadPoly q) =
      C (β ^ 2 * γ ^ 2) * antiQuadOn U q := by
  have hA0 : antiQuadOn U q ≠ 0 := by
    rw [← hsqm_anti_quad hsym hdiag hU]
    exact facePull_ne_zero (hsqm_polyMA_quad q) (hsqm_quad_ne_zero hsym hdiag hq)
      (hsqm_vars_quad hU) (by simp [gdet])
  obtain ⟨T, hT⟩ := hsqm_exists_coeff_ne (hsqm_polyMA_anti U q) hA0
  have hT2 : T.card = 2 := by
    by_contra h
    exact hT (hsqm_coeff_anti_card hU hU4 h)
  rw [facePull_quadPoly_d0 hsym hdiag hU, hU4] at hP ⊢
  have hcoef : ∀ T : Finset (Fin 8),
      (C (γ ^ (4 - 2)) * (C (β ^ 2) * antiQuadOn U q +
        C (α * β) * ∑ u, C (rowSum q u) * ∏ k ∈ U \ {u}, X k +
        C (α ^ 2 * quadTot q) * ∏ k ∈ U, X k)).coeff (Multiaffine.squarefreeExponent T) =
        γ ^ (4 - 2) * (β ^ 2 * (antiQuadOn U q).coeff (Multiaffine.squarefreeExponent T) +
          α * β * (∑ u, if U \ {u} = T then rowSum q u else 0) +
          α ^ 2 * quadTot q * (if U = T then 1 else 0)) := fun T ↦ by
    rw [coeff_C_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, hsqm_coeff_mid,
      hsll_coeff_prodX]
  have h1' : (C (γ ^ (4 - 2)) * (C (β ^ 2) * antiQuadOn U q +
        C (α * β) * ∑ u, C (rowSum q u) * ∏ k ∈ U \ {u}, X k +
        C (α ^ 2 * quadTot q) * ∏ k ∈ U, X k)).coeff (Multiaffine.squarefreeExponent T) ≠ 0 := by
    rw [hcoef, sum_eq_zero (fun u _ ↦ if_neg (fun h ↦ by
        have := hsqm_card_sdiff_single hU4 u
        rw [h, hT2] at this
        omega)),
      if_neg (fun h ↦ by rw [← h, hU4] at hT2; omega), mul_zero, mul_zero, add_zero, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hγ) (mul_ne_zero (pow_ne_zero 2 hβ) hT)
  have hrow : ∀ u ∈ U, α * rowSum q u = 0 := fun u hu ↦ by
    have hc3 : (U \ {u}).card = 3 := by
      rw [sdiff_singleton_eq_erase, card_erase_of_mem hu, hU4]
    have h2 := hsll_parity_contra hP h1' (T := U \ {u}) (by rw [hT2, hc3]; decide)
    rw [hcoef, hsqm_coeff_anti_card hU hU4 (by rw [hc3]; decide),
      if_neg (fun h ↦ by
        have := congrArg card h
        rw [hc3, hU4] at this
        omega),
      sum_eq_single u (fun u' _ hne ↦ if_neg (fun h ↦ by
        have hm : u ∈ U \ {u'} := mem_sdiff.mpr ⟨hu, by simpa using (Ne.symm hne)⟩
        rw [h] at hm
        simp at hm)) (by simp),
      if_pos rfl] at h2
    simp only [mul_zero, zero_add, add_zero] at h2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hγ)) with h | h
    · rw [(mul_eq_zero.mp h).resolve_right hβ, zero_mul]
    · rw [h, mul_zero]
  by_cases hα : α = 0
  · subst hα
    simp only [mul_zero, zero_mul, C_0, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, map_mul]
    norm_num
    ring
  · have h0 : ∀ u, rowSum q u = 0 := fun u ↦ by
      by_cases hu : u ∈ U
      · exact (mul_eq_zero.mp (hrow u hu)).resolve_left hα
      · exact hsqm_rowSum_out hU hu
    rw [hsqm_quadTot_zero hsym hdiag h0]
    simp only [h0, C_0, zero_mul, sum_const_zero, mul_zero, add_zero, map_mul]
    norm_num
    ring

/-- **Rigidity in degree three** (characteristic zero, `SQMData k r q`): a sign-homogeneous
common pull of `sqQuadM k r q` is a nonzero multiple of `sqQuadM k r q` or of
`antiSqQuadM k r q`. Project-local. -/
theorem signHom_pull_sqQuadM [CharZero K] {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (sqQuadM k r q) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (sqQuadM k r q) (fun _ ↦ g) = C c * sqQuadM k r q ∨
      cubePull (sqQuadM k r q) (fun _ ↦ g) = C c * antiSqQuadM k r q) := by
  obtain ⟨α, β, γ, δ⟩ := g
  obtain ⟨hr, -, hsym, hdiag, hU, hq⟩ := hd
  have hr0 : r ≠ 0 := fun h ↦ hr 0 (congrFun h 0)
  have hMA : PolyMA (C κ * cubePull (sqQuadM k r q) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  rw [hsqm_cubePull_sqQuadM r hU] at hPP ⊢
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  have hA0 := facePull_ne_zero h1 (hsll_lin4_ne_zero (hsll_sqEmb_inj k) hr0) h2 hg
  have hB0 := facePull_ne_zero (U := univ.image (mirEmb k)) (hsqm_polyMA_quad q)
    (hsqm_quad_ne_zero hsym hdiag hq) (hsqm_vars_quad hU) hg
  have hAP := parityPure_left_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hsll_disj k) hPP hB0
  have hBP := parityPure_right_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hsll_disj k) hPP hA0
  rw [hsqm_sqQuadM_eq, hsqm_antiSqQuadM_eq]
  rcases hsll_lin4_pull (hsll_sqEmb_inj k) hr0 hg hAP with ⟨hγ, hA⟩ | ⟨hδ, hA⟩
  · subst hγ
    simp only [gdet, mul_zero, sub_zero] at hg
    have hα := left_ne_zero_of_mul hg
    have hδ := right_ne_zero_of_mul hg
    rw [hA, hsqm_quad_pull_c0 (hsqm_card_mir k) hsym hdiag hU hq hα hδ hBP]
    refine ⟨α * δ ^ 3 * (α ^ 2 * δ ^ 2),
      mul_ne_zero (mul_ne_zero hα (pow_ne_zero 3 hδ))
        (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hδ)), Or.inl ?_⟩
    simp only [map_mul, map_pow]; ring
  · subst hδ
    simp only [gdet, mul_zero, zero_sub, ne_eq, neg_eq_zero] at hg
    have hβ := left_ne_zero_of_mul hg
    have hγ := right_ne_zero_of_mul hg
    rw [hA, hsqm_quad_pull_d0 (hsqm_card_mir k) hsym hdiag hU hq hβ hγ hBP]
    refine ⟨β * γ ^ 3 * (β ^ 2 * γ ^ 2),
      mul_ne_zero (mul_ne_zero hβ (pow_ne_zero 3 hγ))
        (mul_ne_zero (pow_ne_zero 2 hβ) (pow_ne_zero 2 hγ)), Or.inr ?_⟩
    simp only [map_mul, map_pow]; ring

private theorem hsqm_pull_anti_eq {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (α β γ δ : K) :
    cubePull (antiSqQuadM k r q) (fun _ ↦ (α, β, γ, δ)) =
      cubePull (sqQuadM k r q) (fun _ ↦ (γ, δ, α, β)) := by
  obtain ⟨-, -, hsym, hdiag, hU, -⟩ := hd
  rw [← cubePull_anti_sqQuadM r hsym hdiag hU, cubePull_cubePull (polyMA_sqQuadM r hU)]
  congr 1
  funext _
  simp [gmul]

/-- **Rigidity in degree three, partner source** (characteristic zero, `SQMData k r q`): a
sign-homogeneous common pull of `antiSqQuadM k r q` is a nonzero multiple of
`antiSqQuadM k r q` or of `sqQuadM k r q`. Project-local. -/
theorem signHom_pull_antiSqQuadM [CharZero K] {k : Fin 3} {r : Fin 4 → K}
    {q : Fin 8 → Fin 8 → K} (hd : SQMData k r q) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K}
    (hκ : κ ≠ 0) (h : SignHom (evalP (C κ * cubePull (antiSqQuadM k r q) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (antiSqQuadM k r q) (fun _ ↦ g) = C c * antiSqQuadM k r q ∨
      cubePull (antiSqQuadM k r q) (fun _ ↦ g) = C c * sqQuadM k r q) := by
  obtain ⟨α, β, γ, δ⟩ := g
  rw [hsqm_pull_anti_eq hd] at h ⊢
  obtain ⟨c, hc, h1 | h1⟩ := signHom_pull_sqQuadM hd (hsll_gdet_swap hg) hκ h
  · exact ⟨c, hc, Or.inr h1⟩
  · exact ⟨c, hc, Or.inl h1⟩

end RigidQuad

/-! ## Degree three: recognition -/

section RecogQuad

private theorem hsqm_coeff_sqQuadM {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k) (S : Finset (Fin 8)) :
    (sqQuadM k r q).coeff (Multiaffine.squarefreeExponent S) =
      (∑ i, if ({sqEmb k i} : Finset (Fin 8)) = S ∩ univ.image (sqEmb k) then r i else 0) *
        (quadPoly q).coeff (Multiaffine.squarefreeExponent (S ∩ univ.image (mirEmb k))) := by
  obtain ⟨h1, h2, -, -⟩ := hsll_polyMA_V (K := K) k r
  rw [hsqm_sqQuadM_eq, coeff_mul_of_disjoint h1 (hsqm_polyMA_quad q) h2
    (hsqm_vars_quad (U := univ.image (mirEmb k)) hU)
    (hsll_disj k), hsll_union_univ, if_pos (subset_univ _), hsll_coeff_lin4]

private theorem hsqm_coeff_antiSqQuadM (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K)
    (S : Finset (Fin 8)) :
    (antiSqQuadM k r q).coeff (Multiaffine.squarefreeExponent S) =
      (cub4 (sqEmb k) r).coeff (Multiaffine.squarefreeExponent (S ∩ univ.image (sqEmb k))) *
        (antiQuadOn (univ.image (mirEmb k)) q).coeff
          (Multiaffine.squarefreeExponent (S ∩ univ.image (mirEmb k))) := by
  obtain ⟨-, -, h1, h2⟩ := hsll_polyMA_V (K := K) k r
  rw [hsqm_antiSqQuadM_eq, coeff_mul_of_disjoint h1 (hsqm_polyMA_anti _ q) h2 (hsqm_vars_anti _ q)
    (hsll_disj k), hsll_union_univ, if_pos (subset_univ _)]

private theorem hsqm_G5 (k : Fin 3) (i : Fin 4) {j j' : Fin 4} (hj : j ≠ j') :
    ({sqEmb k i, mirEmb k j, mirEmb k j'} : Finset (Fin 8)) ∩ univ.image (sqEmb k) =
        {sqEmb k i} ∧
      ({sqEmb k i, mirEmb k j, mirEmb k j'} : Finset (Fin 8)) ∩ univ.image (mirEmb k) =
        {mirEmb k j, mirEmb k j'} := by
  revert hj
  fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases j' <;> decide

private theorem hsqm_G6 {k k' : Fin 3} (hk : k ≠ k') {j j' : Fin 4} (hj : j ≠ j') :
    ∃ i, (∀ i', ({sqEmb k' i'} : Finset (Fin 8)) ≠
        ({sqEmb k i, mirEmb k j, mirEmb k j'} : Finset (Fin 8)) ∩ univ.image (sqEmb k')) ∨
      (({sqEmb k i, mirEmb k j, mirEmb k j'} : Finset (Fin 8)) ∩ univ.image (mirEmb k')).card ≠ 2 := by
  revert hk hj
  fin_cases k <;> fin_cases k' <;> fin_cases j <;> fin_cases j' <;> decide

private theorem hsqm_coeff_ij {k : Fin 3} (r : Fin 4 → K) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hU : ∀ s t, q s t ≠ 0 → s ∈ mirSet k ∧ t ∈ mirSet k)
    (i : Fin 4) {j j' : Fin 4} (hj : j ≠ j') :
    (sqQuadM k r q).coeff (Multiaffine.squarefreeExponent
      ({sqEmb k i, mirEmb k j, mirEmb k j'} : Finset (Fin 8))) =
      r i * q (mirEmb k j) (mirEmb k j') := by
  rw [hsqm_coeff_sqQuadM r hU, (hsqm_G5 k i hj).1, (hsqm_G5 k i hj).2,
    hsll_sum_single (hsll_sqEmb_inj k),
    coeff_quadPoly hsym ((hsll_mirEmb_inj k).ne hj)]

/-- **Recognition inside the degree-three shape** (any field, both data): a nonzero multiple of
`sqQuadM k r q` equal to `sqQuadM k' r' q'` forces `k' = k`, `r' = t r`, `q' = s q`.
Project-local. -/
theorem sqmOrbit_of_sqQuadM_eq {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (hd' : SQMData k' r' q') {c : K} (hc : c ≠ 0)
    (h : C c * sqQuadM k r q = sqQuadM k' r' q') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ q' = s • q := by
  obtain ⟨hr, -, hsym, hdiag, hU, s₀, t₀, hq0⟩ := hd
  obtain ⟨-, -, hsym', hdiag', hU', -⟩ := hd'
  obtain ⟨hs₀, ht₀⟩ := hU s₀ t₀ hq0
  obtain ⟨j₀, -, rfl⟩ := mem_image.mp hs₀
  obtain ⟨j₀', -, rfl⟩ := mem_image.mp ht₀
  have hj : j₀ ≠ j₀' := fun h ↦ hq0 (by rw [h]; exact hdiag _)
  have hco : ∀ S : Finset (Fin 8), c * (sqQuadM k r q).coeff (Multiaffine.squarefreeExponent S) =
      (sqQuadM k' r' q').coeff (Multiaffine.squarefreeExponent S) := fun S ↦ by
    rw [← h, coeff_C_mul]
  have hkk : k' = k := by
    by_contra hne
    obtain ⟨i, hi | hi⟩ := hsqm_G6 (Ne.symm hne) hj
    · have e1 := hco {sqEmb k i, mirEmb k j₀, mirEmb k j₀'}
      rw [hsqm_coeff_ij r hsym hU i hj, hsqm_coeff_sqQuadM r' hU',
        sum_eq_zero (fun i' _ ↦ if_neg (hi i')), zero_mul] at e1
      exact mul_ne_zero hc (mul_ne_zero (hr i) hq0) e1
    · have e1 := hco {sqEmb k i, mirEmb k j₀, mirEmb k j₀'}
      rw [hsqm_coeff_ij r hsym hU i hj, hsqm_coeff_sqQuadM r' hU',
        coeff_quadPoly_of_card_ne q' hi, mul_zero] at e1
      exact mul_ne_zero hc (mul_ne_zero (hr i) hq0) e1
  subst hkk
  have hij : ∀ i {j j' : Fin 4}, j ≠ j' →
      c * (r i * q (mirEmb k' j) (mirEmb k' j')) = r' i * q' (mirEmb k' j) (mirEmb k' j') :=
    fun i j j' hjj ↦ by
      have := hco {sqEmb k' i, mirEmb k' j, mirEmb k' j'}
      rwa [hsqm_coeff_ij r hsym hU i hjj, hsqm_coeff_ij r' hsym' hU' i hjj] at this
  set u := q' (mirEmb k' j₀) (mirEmb k' j₀') with hu_def
  have hu : u ≠ 0 := by
    intro h0
    have := hij 0 hj
    rw [← hu_def, h0, mul_zero] at this
    exact mul_ne_zero hc (mul_ne_zero (hr 0) hq0) this
  set q₀ := q (mirEmb k' j₀) (mirEmb k' j₀')
  have ht : c * q₀ / u ≠ 0 := div_ne_zero (mul_ne_zero hc hq0) hu
  have hr' : ∀ i, r' i = (c * q₀ / u) * r i := fun i ↦ by
    have := hij i hj
    field_simp
    linear_combination -this
  have h0 : r 0 ≠ 0 := hr 0
  have hq' : ∀ x y, q' x y = (c / (c * q₀ / u)) * q x y := fun x y ↦ by
    by_cases hxy : q x y = 0 ∧ q' x y = 0
    · rw [hxy.1, hxy.2, mul_zero]
    · have hmem : x ∈ mirSet k' ∧ y ∈ mirSet k' := by
        by_cases hq : q x y = 0
        · exact hU' x y (fun h' ↦ hxy ⟨hq, h'⟩)
        · exact hU x y hq
      obtain ⟨j, -, rfl⟩ := mem_image.mp hmem.1
      obtain ⟨j', -, rfl⟩ := mem_image.mp hmem.2
      by_cases hjj : j = j'
      · subst hjj; rw [hdiag, hdiag', mul_zero]
      · have e := hij 0 hjj
        rw [hr' 0] at e
        rw [show c / (c * q₀ / u) = u / q₀ by field_simp]
        field_simp
        field_simp at e
        linear_combination -e
  exact ⟨rfl, c * q₀ / u, c / (c * q₀ / u), ht, div_ne_zero hc ht,
    funext fun i ↦ by simp [hr' i], funext fun x ↦ funext fun y ↦ by simp [hq' x y]⟩

private theorem hsqm_card_split (k : Fin 3) (S : Finset (Fin 8)) :
    S.card = (S ∩ univ.image (sqEmb k)).card + (S ∩ univ.image (mirEmb k)).card := by
  rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
    (disjoint_of_subset_right inter_subset_right (hsll_disj k))), ← inter_union_distrib_left,
    hsll_union_univ, inter_univ]

private theorem hsqm_lin4_card {e : Fin 4 → Fin 8} {r : Fin 4 → K} {T : Finset (Fin 8)}
    (h : (lin4 e r).coeff (Multiaffine.squarefreeExponent T) ≠ 0) : T.card = 1 := by
  by_contra hT
  apply h
  rw [hsll_coeff_lin4]
  exact sum_eq_zero fun i _ ↦ if_neg fun he ↦ hT (by rw [← he, card_singleton])

private theorem hsqm_cub4_card {e : Fin 4 → Fin 8} (he : Injective e) {r : Fin 4 → K}
    {T : Finset (Fin 8)} (h : (cub4 e r).coeff (Multiaffine.squarefreeExponent T) ≠ 0) :
    T.card = 3 := by
  by_contra hT
  apply h
  rw [hsll_coeff_cub4 he]
  exact sum_eq_zero fun i _ ↦ if_neg fun h' ↦ hT (by rw [← h', hsll_card_erase he])

private theorem hsqm_antiSqQuadM_ne_zero {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) : antiSqQuadM k r q ≠ 0 := by
  obtain ⟨hr, -, hsym, hdiag, hU, hq⟩ := hd
  have hr0 : r ≠ 0 := fun h ↦ hr 0 (congrFun h 0)
  rw [hsqm_antiSqQuadM_eq, ← hsqm_anti_quad (U := univ.image (mirEmb k)) hsym hdiag hU]
  exact mul_ne_zero (hsll_cub4_ne_zero (hsll_sqEmb_inj k) hr0)
    (facePull_ne_zero (hsqm_polyMA_quad q) (hsqm_quad_ne_zero hsym hdiag hq) (hsqm_vars_quad hU)
      (by simp [gdet]))

/-- **The two degree-three shapes are distinct** (any field, both data; degrees `3 ≠ 5`): no
nonzero multiple of `antiSqQuadM k r q` equals `sqQuadM k' r' q'`. Project-local. -/
theorem sqQuadM_ne_antiSqQuadM {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (hd' : SQMData k' r' q') {c : K} (hc : c ≠ 0) :
    C c * antiSqQuadM k r q ≠ sqQuadM k' r' q' := by
  obtain ⟨S, hS⟩ := hsqm_exists_coeff_ne (polyMA_antiSqQuadM k r q) (hsqm_antiSqQuadM_ne_zero hd)
  have hU := hd.2.2.2.2.1
  have hU' := hd'.2.2.2.2.1
  rw [hsqm_coeff_antiSqQuadM] at hS
  have h3 := hsqm_cub4_card (hsll_sqEmb_inj k) (left_ne_zero_of_mul hS)
  have h2 : (S ∩ univ.image (mirEmb k)).card = 2 := by
    by_contra h'
    exact right_ne_zero_of_mul hS (hsqm_coeff_anti_card hU (hsqm_card_mir k) h')
  have h5 : S.card = 5 := by rw [hsqm_card_split k S, h3, h2]
  intro h
  have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent S)) h
  simp only [coeff_C_mul] at e1
  rw [hsqm_coeff_antiSqQuadM] at e1
  have hz : (sqQuadM k' r' q').coeff (Multiaffine.squarefreeExponent S) = 0 := by
    by_contra hne
    rw [hsqm_coeff_sqQuadM r' hU'] at hne
    have hl : ∑ i, (if ({sqEmb k' i} : Finset (Fin 8)) = S ∩ univ.image (sqEmb k') then r' i
        else 0) = (lin4 (sqEmb k') r').coeff
          (Multiaffine.squarefreeExponent (S ∩ univ.image (sqEmb k'))) := (hsll_coeff_lin4 _ _ _).symm
    rw [hl] at hne
    have c1 := hsqm_lin4_card (left_ne_zero_of_mul hne)
    have c2 : (S ∩ univ.image (mirEmb k')).card = 2 := by
      by_contra h'
      exact right_ne_zero_of_mul hne (coeff_quadPoly_of_card_ne q' h')
    have := hsqm_card_split k' S
    omega
  rw [hz] at e1
  exact mul_ne_zero hc hS e1

private theorem hsqm_anti_C (c : K) (P : MvPolynomial (Fin 8) K) :
    cubePull (C c * P) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) =
      C c * cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) :=
  cubePull_C_mul c P _

/-- **Recognition inside the degree-five partner** (any field, both data). Project-local. -/
theorem sqmOrbit_of_antiSqQuadM_eq {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (hd' : SQMData k' r' q') {c : K} (hc : c ≠ 0)
    (h : C c * antiSqQuadM k r q = antiSqQuadM k' r' q') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ q' = s • q := by
  have h' := congrArg (fun P ↦ cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K)))) h
  simp only [hsqm_anti_C] at h'
  rw [cubePull_anti_antiSqQuadM r hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1,
    cubePull_anti_antiSqQuadM r' hd'.2.2.1 hd'.2.2.2.1 hd'.2.2.2.2.1] at h'
  exact sqmOrbit_of_sqQuadM_eq hd hd' hc h'

/-- **The two degree-three shapes are distinct**, exchanged (any field, both data).
Project-local. -/
theorem antiSqQuadM_ne_sqQuadM {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (hd' : SQMData k' r' q') {c : K} (hc : c ≠ 0) :
    C c * sqQuadM k r q ≠ antiSqQuadM k' r' q' := by
  intro h
  have h' := congrArg (fun P ↦ cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K)))) h
  simp only [hsqm_anti_C] at h'
  rw [cubePull_anti_sqQuadM r hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1,
    cubePull_anti_antiSqQuadM r' hd'.2.2.1 hd'.2.2.2.1 hd'.2.2.2.2.1] at h'
  exact sqQuadM_ne_antiSqQuadM hd hd' hc h'

end RecogQuad

/-! ## Degree three: the twist-closed family and the classes -/

section ClosedQuad

/-- The two degree-three shapes indexed by a Boolean (`false`: `sqQuadM`, `true`:
`antiSqQuadM`). -/
private def shq (b : Bool) (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) :
    MvPolynomial (Fin 8) K :=
  cond b (antiSqQuadM k r q) (sqQuadM k r q)

private theorem hsqm_polyMA_shq (b : Bool) {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) : PolyMA (shq b k r q) := by
  cases b
  · exact polyMA_sqQuadM r hd.2.2.2.2.1
  · exact polyMA_antiSqQuadM k r q

private theorem hsqm_signHom_shq (b : Bool) {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) : SignHom (evalP (shq b k r q)) := by
  cases b
  · exact signHom_sqQuadM k r q
  · exact signHom_antiSqQuadM r hd.2.2.2.2.1

private theorem hsqm_rename_shq (b : Bool) {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) :
    rename (Symmetry.gen 2) (shq b k r q) = shq b (rhoK k) (swap12 r) (rhoQ q) := by
  cases b
  · exact rename_sqQuadM k r hd.2.2.1
  · exact rename_antiSqQuadM k r hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1

private theorem hsqm_checker_shq (b : Bool) {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) : cubePull (shq b k r q) checkerMu = shq b k (chiV r) (chiQ q) := by
  cases b
  · exact cubePull_checkerMu_sqQuadM r hd.2.2.2.2.1
  · exact cubePull_checkerMu_antiSqQuadM r hd.2.2.2.2.1

private theorem hsqm_rigid_shq [CharZero K] (b : Bool) {k : Fin 3} {r : Fin 4 → K}
    {q : Fin 8 → Fin 8 → K} (hd : SQMData k r q) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K}
    (hκ : κ ≠ 0) (h : SignHom (evalP (C κ * cubePull (shq b k r q) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ ∃ b'' : Bool, cubePull (shq b k r q) (fun _ ↦ g) = C c * shq b'' k r q := by
  cases b
  · obtain ⟨c, hc, h1 | h1⟩ := signHom_pull_sqQuadM hd hg hκ h
    · exact ⟨c, hc, false, h1⟩
    · exact ⟨c, hc, true, h1⟩
  · obtain ⟨c, hc, h1 | h1⟩ := signHom_pull_antiSqQuadM hd hg hκ h
    · exact ⟨c, hc, true, h1⟩
    · exact ⟨c, hc, false, h1⟩

private theorem hsqm_chiQ_smul (t : K) (q : Fin 8 → Fin 8 → K) : chiQ (t • q) = t • chiQ q := by
  funext s u; simp only [chiQ, Pi.smul_apply, smul_eq_mul]; ring

private theorem hsqm_rhoQ_smul (t : K) (q : Fin 8 → Fin 8 → K) : rhoQ (t • q) = t • rhoQ q := by
  funext s u; simp [rhoQ]

private theorem hsqm_chiQ_chiQ (q : Fin 8 → Fin 8 → K) : chiQ (chiQ q) = q := by
  funext s u
  simp only [chiQ]
  linear_combination (checkerboard u * checkerboard u * q s u) * hsqm_chi_sq (K := K) s +
    q s u * hsqm_chi_sq (K := K) u

private theorem hsqm_rhoQ_rhoQ (q : Fin 8 → Fin 8 → K) : rhoQ (rhoQ q) = q := by
  funext s u; simp [rhoQ, hsqm_rho_rho]

private theorem hsqm_rhoQ_chiQ (q : Fin 8 → Fin 8 → K) : rhoQ (chiQ q) = chiQ (rhoQ q) := by
  funext s u; simp [rhoQ, chiQ, hsqm_chi_rho]

private theorem hsqm_orbit_refl (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K) :
    SQMOrbit k r q k r q :=
  ⟨1, 1, one_ne_zero, one_ne_zero, Or.inl ⟨rfl, by simp, by simp⟩⟩

private theorem hsqm_orbit_chi {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (h : SQMOrbit k r q k' r' q') : SQMOrbit k r q k' (chiV r') (chiQ q') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨t, s, ht, hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, hsll_chiV_smul _ _, hsqm_chiQ_smul _ _⟩)
  · exact Or.inl ⟨rfl, by rw [hsll_chiV_smul, hsll_chiV_chiV],
      by rw [hsqm_chiQ_smul, hsqm_chiQ_chiQ]⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hsll_chiV_smul _ _, hsqm_chiQ_smul _ _⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hsll_chiV_smul, hsll_chiV_chiV],
      by rw [hsqm_chiQ_smul, hsqm_chiQ_chiQ]⟩))

private theorem hsqm_orbit_rho {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (h : SQMOrbit k r q k' r' q') : SQMOrbit k r q (rhoK k') (swap12 r') (rhoQ q') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨t, s, ht, hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hsll_swap12_smul _ _, hsqm_rhoQ_smul _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hsll_swap12_smul, hsll_swap12_chiV],
      by rw [hsqm_rhoQ_smul, hsqm_rhoQ_chiQ]⟩))
  · exact Or.inl ⟨hsll_rhoK_rhoK k, by rw [hsll_swap12_smul, hsll_swap12_swap12],
      by rw [hsqm_rhoQ_smul, hsqm_rhoQ_rhoQ]⟩
  · exact Or.inr (Or.inl ⟨hsll_rhoK_rhoK k,
      by rw [hsll_swap12_smul, hsll_swap12_chiV, hsll_swap12_swap12],
      by rw [hsqm_rhoQ_smul, hsqm_rhoQ_chiQ, hsqm_rhoQ_rhoQ]⟩)

private theorem hsqm_orbit_smul {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (h : SQMOrbit k r q k' r' q') {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    SQMOrbit k r q k' (u • r') (v • q') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨u * t, v * s, mul_ne_zero hu ht, mul_ne_zero hv hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩
  · exact Or.inr (Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩))

private theorem hsqm_family_shq {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    {R : MvPolynomial (Fin 8) K} (hR : sqmFamily k r q R) :
    ∃ κ, κ ≠ 0 ∧ ∃ b k' r' q', SQMOrbit k r q k' r' q' ∧ R = C κ * shq b k' r' q' := by
  obtain ⟨κ, hκ, k', r', q', hb, rfl | rfl⟩ := hR
  · exact ⟨κ, hκ, false, k', r', q', hb, rfl⟩
  · exact ⟨κ, hκ, true, k', r', q', hb, rfl⟩

private theorem hsqm_shq_family {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K} {κ : K}
    (hκ : κ ≠ 0) (b : Bool) {k' : Fin 3} {r' : Fin 4 → K} {q' : Fin 8 → Fin 8 → K}
    (hb : SQMOrbit k r q k' r' q') : sqmFamily k r q (C κ * shq b k' r' q') := by
  cases b
  · exact ⟨κ, hκ, k', r', q', hb, Or.inl rfl⟩
  · exact ⟨κ, hκ, k', r', q', hb, Or.inr rfl⟩

/-- **Members of the degree-three family are multi-affine** (any field, `SQMData k r q`).
Project-local. -/
theorem polyMA_of_sqmFamily {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (R : MvPolynomial (Fin 8) K) (hR : sqmFamily k r q R) : PolyMA R := by
  obtain ⟨κ, -, b, k', r', q', hb, rfl⟩ := hsqm_family_shq hR
  exact hsll_polyMA_C_mul (hsqm_polyMA_shq b (sqmData_of_sqmOrbit hd hb)) κ

private theorem hsqm_reduce [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (hb : SQMOrbit k r q k' r' q') {t κ : K}
    (ht : t ≠ 0) (hκ : κ ≠ 0) (b ε : Bool) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (cond ε (rename (Symmetry.gen 2) (C t * shq b k' r' q'))
      (C t * shq b k' r' q')) (fun _ ↦ g)))) :
    ∃ c b'' k'' r'' q'', c ≠ 0 ∧ SQMOrbit k r q k'' r'' q'' ∧
      C κ * cubePull (cond ε (rename (Symmetry.gen 2) (C t * shq b k' r' q'))
        (C t * shq b k' r' q')) (fun _ ↦ g) = C c * shq b'' k'' r'' q'' := by
  have hsrc : ∃ k₁ r₁ q₁, SQMOrbit k r q k₁ r₁ q₁ ∧
      cond ε (rename (Symmetry.gen 2) (C t * shq b k' r' q')) (C t * shq b k' r' q') =
        C t * shq b k₁ r₁ q₁ := by
    cases ε
    · exact ⟨k', r', q', hb, rfl⟩
    · exact ⟨_, _, _, hsqm_orbit_rho hb,
        by rw [Bool.cond_true, map_mul, rename_C, hsqm_rename_shq b (sqmData_of_sqmOrbit hd hb)]⟩
  obtain ⟨k₁, r₁, q₁, hb', hsrc⟩ := hsrc
  rw [hsrc, cubePull_C_mul, ← mul_assoc, ← C_mul] at hs ⊢
  have hD := sqmData_of_sqmOrbit hd hb'
  obtain ⟨c, hc, b'', hE⟩ := hsqm_rigid_shq b hD hg (mul_ne_zero hκ ht) hs
  refine ⟨κ * t * c, b'', k₁, r₁, q₁, mul_ne_zero (mul_ne_zero hκ ht) hc, hb', ?_⟩
  rw [hE, ← mul_assoc, ← C_mul]

/-- **The degree-three family is twist-closed** (characteristic zero, `SQMData k r q`).
Project-local. -/
theorem twistClosed_sqmFamily [CharZero K] {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) : TwistClosed (sqmFamily k r q) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨t, ht0, b, k', r', q', hb, rfl⟩ := hsqm_family_shq hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨c, b'', k'', r'', q'', hc, horb, heq⟩ := hsqm_reduce hd hb ht0 hκ b ε hg hsign
  have hD := sqmData_of_sqmOrbit hd horb
  rw [heq, twist_evalP_eq_evalP_cubePull (hsll_polyMA_C_mul (hsqm_polyMA_shq _ hD) c),
    show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
    cubePull_C_mul, hsqm_checker_shq _ hD] at ht
  have hD' := sqmData_of_sqmOrbit hd (hsqm_orbit_chi horb)
  refine ⟨_, hsqm_shq_family hc b'' (hsqm_orbit_chi horb), 1, one_ne_zero, false, (1, 0, 0, 1),
    by simp [gdet], ?_⟩
  rw [Bool.cond_false, cubePull_id (hsll_polyMA_C_mul (hsqm_polyMA_shq _ hD') _), C_1, one_mul]
  exact MvPolynomial.funext fun x ↦ congrFun ht x

private theorem hsqm_quad_smul (s : K) (q : Fin 8 → Fin 8 → K) :
    quadPoly (s • q) = C s * quadPoly q := by
  simp only [quadPoly, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_ite, mul_zero,
    mul_assoc]

private theorem hsqm_anti_smul (U : Finset (Fin 8)) (s : K) (q : Fin 8 → Fin 8 → K) :
    antiQuadOn U (s • q) = C s * antiQuadOn U q := by
  simp only [antiQuadOn, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_ite, mul_zero,
    mul_assoc]

private theorem hsqm_shq_smul (b : Bool) (k : Fin 3) (r : Fin 4 → K) (q : Fin 8 → Fin 8 → K)
    (t s : K) : shq b k (t • r) (s • q) = C (t * s) * shq b k r q := by
  cases b
  · simp only [shq, cond, hsqm_sqQuadM_eq, hsll_lin4_smul, hsqm_quad_smul, map_mul]; ring
  · simp only [shq, cond, hsqm_antiSqQuadM_eq, hsll_cub4_smul, hsqm_anti_smul, map_mul]; ring

private theorem hsqm_neg_shq (b : Bool) {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (f : Fin 8 → K) :
    evalP (shq b k r q) (fun j ↦ -f j) = -1 * evalP (shq b k r q) f := by
  cases b
  · simp only [shq, cond, evalP, hsqm_sqQuadM_eq, eval_mul, hsll_signHom_lin4,
      hsqm_signHom_quad]
    ring
  · simp only [shq, cond, evalP, hsqm_antiSqQuadM_eq, eval_mul, hsll_signHom_cub4,
      hsqm_signHom_anti (U := univ.image (mirEmb k)) hd.2.2.2.2.1 (hsqm_card_mir k)]
    ring

private theorem hsqm_step_smul (b : Bool) {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) {t s : K} (ht : t ≠ 0) (hs : s ≠ 0) :
    U0DeclEquiv (evalP (shq b k r q)) (evalP (shq b k (t • r) (s • q))) := by
  rw [hsqm_shq_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hsqm_polyMA_shq b hd),
    multiAffine_evalP (hsll_polyMA_C_mul (hsqm_polyMA_shq b hd) _),
    Or.inl ⟨t * s, mul_ne_zero ht hs, ?_⟩⟩
  funext f
  simp [evalP]

private theorem hsqm_step_rho (b : Bool) {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) :
    U0DeclEquiv (evalP (shq b k r q)) (evalP (shq b (rhoK k) (swap12 r) (rhoQ q))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hsqm_polyMA_shq b hd),
    multiAffine_evalP (hsqm_polyMA_shq b (hsqm_data_rho hd)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, hsqm_rename_shq b hd])))⟩

private theorem hsqm_step_twist (b : Bool) {k : Fin 3} {r : Fin 4 → K} {q : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) :
    U0DeclEquiv (evalP (shq b k r q)) (evalP (shq b k (chiV r) (chiQ q))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hsqm_polyMA_shq b hd),
    multiAffine_evalP (hsqm_polyMA_shq b (hsqm_data_chi hd)),
    Or.inr (Or.inr (Or.inr ⟨by
      rw [twist_evalP_eq_evalP_cubePull (hsqm_polyMA_shq b hd),
        show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
        hsqm_checker_shq b hd], -1, neg_ne_zero.mpr one_ne_zero, hsqm_neg_shq b hd⟩))⟩

private theorem hsqm_equiv_of_orbit (b : Bool) {k k' : Fin 3} {r r' : Fin 4 → K}
    {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (h : SQMOrbit k r q k' r' q') :
    U0DeclEquiv (evalP (shq b k r q)) (evalP (shq b k' r' q')) := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hsqm_step_smul b hd ht hs
  · exact Relation.EqvGen.trans _ _ _ (hsqm_step_twist b hd)
      (hsqm_step_smul b (hsqm_data_chi hd) ht hs)
  · exact Relation.EqvGen.trans _ _ _ (hsqm_step_rho b hd)
      (hsqm_step_smul b (hsqm_data_rho hd) ht hs)
  · exact Relation.EqvGen.trans _ _ _ (hsqm_step_rho b hd)
      (Relation.EqvGen.trans _ _ _ (hsqm_step_twist b (hsqm_data_rho hd))
        (hsqm_step_smul b (hsqm_data_chi (hsqm_data_rho hd)) ht hs))

/-- **Orbit data give declared-equivalent degree-three shapes** (any field, `SQMData k r q`):
`SQMOrbit k r q k' r' q'` implies `sqQuadM k r q ~ sqQuadM k' r' q'`. Project-local. -/
theorem u0DeclEquiv_of_sqmOrbit {k k' : Fin 3} {r r' : Fin 4 → K} {q q' : Fin 8 → Fin 8 → K}
    (hd : SQMData k r q) (h : SQMOrbit k r q k' r' q') :
    U0DeclEquiv (evalP (sqQuadM k r q)) (evalP (sqQuadM k' r' q')) :=
  hsqm_equiv_of_orbit false hd h

/-- **Orbit data give declared-equivalent degree-five partners** (any field, `SQMData k r q`).
Project-local. -/
theorem u0DeclEquiv_of_sqmOrbit_anti {k k' : Fin 3} {r r' : Fin 4 → K}
    {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (h : SQMOrbit k r q k' r' q') :
    U0DeclEquiv (evalP (antiSqQuadM k r q)) (evalP (antiSqQuadM k' r' q')) :=
  hsqm_equiv_of_orbit true hd h

private theorem hsqm_recog_shq {b b'' : Bool} {k k' : Fin 3} {r r' : Fin 4 → K}
    {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (hd' : SQMData k' r' q') {c : K}
    (hc : c ≠ 0) (h : C c * shq b'' k r q = shq b k' r' q') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ q' = s • q := by
  cases b <;> cases b''
  · exact sqmOrbit_of_sqQuadM_eq hd hd' hc h
  · exact absurd h (sqQuadM_ne_antiSqQuadM hd hd' hc)
  · exact absurd h (antiSqQuadM_ne_sqQuadM hd hd' hc)
  · exact sqmOrbit_of_antiSqQuadM_eq hd hd' hc h

private theorem hsqm_iff_shq [CharZero K] (b : Bool) {k k' : Fin 3} {r r' : Fin 4 → K}
    {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (hd' : SQMData k' r' q') :
    U0DeclEquiv (evalP (shq b k r q)) (evalP (shq b k' r' q')) ↔ SQMOrbit k r q k' r' q' := by
  refine ⟨fun h ↦ ?_, hsqm_equiv_of_orbit b hd⟩
  have h1 : evalP (C 1 * shq b k r q) = evalP (shq b k r q) := by rw [C_1, one_mul]
  rw [← h1] at h
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_sqmFamily hd)
    (twistClosed_sqmFamily hd) (hsqm_shq_family one_ne_zero b (hsqm_orbit_refl k r q)) h
  obtain ⟨t, ht, b1, k1, r1, q1, hb1, rfl⟩ := hsqm_family_shq hR
  obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
  have hsign : SignHom (evalP (C κ * cubePull (cond e (rename (Symmetry.gen 2)
      (C t * shq b1 k1 r1 q1)) (C t * shq b1 k1 r1 q1)) (fun _ ↦ g))) :=
    hE ▸ hsqm_signHom_shq b hd'
  obtain ⟨c, b'', k'', r'', q'', hc, horb, heq⟩ := hsqm_reduce hd hb1 ht hκ b1 e hg hsign
  rw [heq] at hE
  obtain ⟨rfl, u, v, hu, hv, rfl, rfl⟩ :=
    hsqm_recog_shq (sqmData_of_sqmOrbit hd horb) hd' hc hE.symm
  exact hsqm_orbit_smul horb hu hv

/-- **The square kernel with quadratic content modulo the declared relation**
(characteristic zero, both data): `sqQuadM k r q ~ sqQuadM k' r' q'` iff
`SQMOrbit k r q k' r' q'`. No witness hypothesis. Project-local; one kind of the reducible
list in degree three, not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqQuadM_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (hd' : SQMData k' r' q') :
    U0DeclEquiv (evalP (sqQuadM k r q)) (evalP (sqQuadM k' r' q')) ↔ SQMOrbit k r q k' r' q' :=
  hsqm_iff_shq false hd hd'

/-- **The degree-five partner modulo the declared relation** (characteristic zero, both data).
Project-local; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_antiSqQuadM_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    {q q' : Fin 8 → Fin 8 → K} (hd : SQMData k r q) (hd' : SQMData k' r' q') :
    U0DeclEquiv (evalP (antiSqQuadM k r q)) (evalP (antiSqQuadM k' r' q')) ↔
      SQMOrbit k r q k' r' q' :=
  hsqm_iff_shq true hd hd'

end ClosedQuad

end

end IntegrableSystems.CubeType.HomRedSqLinLow
