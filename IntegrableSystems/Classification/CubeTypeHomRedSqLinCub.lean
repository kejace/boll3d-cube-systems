module

public import IntegrableSystems.Classification.CubeTypeHomRedSqMono

/-!
# The square kernel with cubic content and its inversion partner

Blueprint chapter `Classification_CubeTypeHomRedSqLinCub` (queue Q18, O2-E (b2)).

* `mirLin`, `sqLinCub`, `cubFaceLin`, `SLCData`, `chiV`, `chiM`, `rhoK`, `swap12`, `SLCOrbit`,
  `slcFamily`: the two shapes `faceLin k r · compCub k a` and `faceCub k r · mirLin k a`, their
  data and the orbit of the checkerboard and the reversal.
* `polyMA_sqLinCub`, `signHom_sqLinCub`, `cubePull_anti_sqLinCub`, `rename_sqLinCub`,
  `cubePull_checkerMu_sqLinCub` (and the `cubFaceLin` versions), `slcData_of_slcOrbit`:
  the identities (any field).
* `facePull_compCub_eq`, `facePull_faceCub_eq` (duality), `signHom_pull_sqLinCub`,
  `signHom_pull_cubFaceLin` (rigidity, characteristic zero).
* `cubePull_sqLinCub_diag/anti`, `cubePull_cubFaceLin_diag/anti` (shapes, any field);
  `slcOrbit_of_sqLinCub_eq`, `slcOrbit_of_cubFaceLin_eq`, `sqLinCub_ne_cubFaceLin`,
  `cubFaceLin_ne_sqLinCub` (recognition, any field).
* `polyMA_of_slcFamily`, `twistClosed_slcFamily` (characteristic zero).
* `u0DeclEquiv_of_slcOrbit` (+ `_cubFaceLin`, any field), `u0DeclEquiv_sqLinCub_iff`,
  `u0DeclEquiv_cubFaceLin_iff` (characteristic zero, no witness hypothesis).
* `u0DeclEquiv_sqLinCub_inv` (any field, given a pole witness),
  `u0DeclEquiv_sqLinCub_cubFaceLin_iff` (characteristic zero, given a pole witness).

Scope: one kind of the reducible quartic list (square kernel × cubic content on the mirror
square, and its common inversion partner), characteristic zero where stated. Not a
classification of reducible forms, not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqLinCub

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul
    parityPure_left_of_mul c_eq_zero_or_d_eq_zero_of_parityPure)
open IntegrableSystems.CubeType.HomRedSqPull (facePull_ne_zero)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — square kernel with cubic content -/

section Defs

/-- **The linear form on the mirror square** `∑ⱼ aⱼ X_{mⱼ}`. Project-local (Q18). -/
def mirLin (k : Fin 3) (a : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ j, C (a j) * X (mirEmb k j)

/-- **Square-linear kernel with cubic content** `faceLin k r · compCub k a`. Project-local. -/
def sqLinCub (k : Fin 3) (r a : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  faceLin k r * compCub k a

/-- **Its inversion partner** `faceCub k r · mirLin k a`. Project-local. -/
def cubFaceLin (k : Fin 3) (r a : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  faceCub k r * mirLin k a

/-- **Data of the kind**: all `rᵢ ≠ 0`, `r₀ r₃ = r₁ r₂`, `a ≠ 0`. Project-local. -/
def SLCData (r a : Fin 4 → K) : Prop :=
  (∀ i, r i ≠ 0) ∧ r 0 * r 3 = r 1 * r 2 ∧ a ≠ 0

/-- The checkerboard signs along the square listing. Project-local. -/
def chiV (r : Fin 4 → K) : Fin 4 → K := ![-r 0, r 1, r 2, -r 3]

/-- The checkerboard signs along the mirror listing. Project-local. -/
def chiM (a : Fin 4 → K) : Fin 4 → K := ![a 0, -a 1, -a 2, a 3]

/-- The reversal on square indices. Project-local. -/
def rhoK : Fin 3 → Fin 3 := ![2, 1, 0]

/-- Exchange of the listing indices `1, 2`. Project-local. -/
def swap12 (v : Fin 4 → K) : Fin 4 → K := ![v 0, v 2, v 1, v 3]

/-- **The orbit** of `(k, r, a)` under scalars, the checkerboard and the reversal.
Project-local. -/
def SLCOrbit (k : Fin 3) (r a : Fin 4 → K) (k' : Fin 3) (r' a' : Fin 4 → K) : Prop :=
  ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧
    ((k' = k ∧ r' = t • r ∧ a' = s • a) ∨ (k' = k ∧ r' = t • chiV r ∧ a' = s • chiM a) ∨
      (k' = rhoK k ∧ r' = t • swap12 r ∧ a' = s • swap12 a) ∨
      (k' = rhoK k ∧ r' = t • chiV (swap12 r) ∧ a' = s • chiM (swap12 a)))

/-- **The family** of `(k, r, a)`: nonzero multiples of either shape at orbit data.
Project-local. -/
def slcFamily (k : Fin 3) (r a : Fin 4 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∃ k' r' a', SLCOrbit k r a k' r' a' ∧
    (R = C κ * sqLinCub k' r' a' ∨ R = C κ * cubFaceLin k' r' a')

end Defs

/-! ### Forms along a listing -/

section Listing

/-- Linear form along a listing. -/
private def lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i, C (r i) * X (e i)

/-- Cubic form along a listing. -/
private def cub4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i, C (r i) * ∏ j ∈ univ.erase i, X (e j)

private theorem hslc_cub4_eq {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    cub4 e r = ∑ i, C (r i) * ∏ s ∈ (univ.image e).erase (e i), X s := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← image_erase he, prod_image fun x _ y _ h ↦ he h]

private theorem hslc_lin4_mono (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    lin4 e r = ∑ i, monomial (Multiaffine.squarefreeExponent {e i}) (r i) := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← prod_singleton X (e i), Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hslc_cub4_mono {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    cub4 e r = ∑ i, monomial (Multiaffine.squarefreeExponent ((univ.image e).erase (e i))) (r i) := by
  rw [hslc_cub4_eq he]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hslc_polyMA_monomial (A : Finset (Fin 8)) (c : K) :
    PolyMA (monomial (Multiaffine.squarefreeExponent A) c) := fun v ↦ by
  classical
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [support_monomial] at hm
  split_ifs at hm
  · simp at hm
  · rw [mem_singleton.mp hm]; exact Multiaffine.squarefreeExponent_le_one A v

private theorem hslc_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hslc_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hslc_vars_monomial (A : Finset (Fin 8)) (c : K) :
    (monomial (Multiaffine.squarefreeExponent A) c).vars ⊆ A := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [vars_monomial hc, Multiaffine.squarefreeExponent_support]

private theorem hslc_vars_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    {U : Finset (Fin 8)} (h : ∀ i ∈ I, (F i).vars ⊆ U) : (∑ i ∈ I, F i).vars ⊆ U :=
  (vars_sum_subset I F).trans (Finset.biUnion_subset.mpr h)

private theorem hslc_polyMA_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) : PolyMA (lin4 e r) := by
  rw [hslc_lin4_mono]
  exact hslc_polyMA_sum _ _ fun i _ ↦ hslc_polyMA_monomial _ _

private theorem hslc_polyMA_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    PolyMA (cub4 e r) := by
  rw [hslc_cub4_mono he]
  exact hslc_polyMA_sum _ _ fun i _ ↦ hslc_polyMA_monomial _ _

private theorem hslc_vars_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    (lin4 e r).vars ⊆ univ.image e := by
  rw [hslc_lin4_mono]
  exact hslc_vars_sum _ _ fun i _ ↦ (hslc_vars_monomial _ _).trans
    (singleton_subset_iff.mpr (mem_image_of_mem e (mem_univ i)))

private theorem hslc_vars_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    (cub4 e r).vars ⊆ univ.image e := by
  rw [hslc_cub4_mono he]
  exact hslc_vars_sum _ _ fun i _ ↦ (hslc_vars_monomial _ _).trans (erase_subset _ _)

private theorem hslc_facePull_sum {ι : Type*} (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K) :
    facePull U μ (∑ i ∈ I, F i) = ∑ i ∈ I, facePull U μ (F i) := by
  simp only [facePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem hslc_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

/-- Face pullback of a linear form along a listing. -/
private theorem hslc_facePull_lin4 {e : Fin 4 → Fin 8} (r : Fin 4 → K)
    (μ : Fin 8 → K × K × K × K) :
    facePull (univ.image e) μ (lin4 e r) =
      ∑ i, C (r i) * (C (μ (e i)).1 * X (e i) + C (μ (e i)).2.1) *
        ∏ k ∈ (univ.image e).erase (e i), (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [hslc_lin4_mono, hslc_facePull_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hslc_facePull_monomial (singleton_subset_iff.mpr (mem_image_of_mem e (mem_univ i))),
    prod_singleton, sdiff_singleton_eq_erase]

/-- Face pullback of a cubic form along a listing. -/
private theorem hslc_facePull_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (μ : Fin 8 → K × K × K × K) :
    facePull (univ.image e) μ (cub4 e r) =
      ∑ i, C (r i) * (∏ k ∈ (univ.image e).erase (e i), (C (μ k).1 * X k + C (μ k).2.1)) *
        (C (μ (e i)).2.2.1 * X (e i) + C (μ (e i)).2.2.2) := by
  rw [hslc_cub4_mono he, hslc_facePull_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hslc_facePull_monomial (erase_subset _ _),
    sdiff_erase_self (mem_image_of_mem e (mem_univ i)), prod_singleton]

/-- Constant face pullbacks: the cubic form is the dual-datum pullback of the linear form. -/
private theorem hslc_facePull_cub4_dual {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (α β γ δ : K) :
    facePull (univ.image e) (fun _ ↦ (α, β, γ, δ)) (cub4 e r) =
      facePull (univ.image e) (fun _ ↦ (γ, δ, α, β)) (lin4 e r) := by
  rw [hslc_facePull_cub4 he, hslc_facePull_lin4]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

private theorem hslc_anti_lin4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    facePull (univ.image e) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) (lin4 e r) =
      cub4 e r := by
  rw [hslc_facePull_lin4, hslc_cub4_eq he]
  simp

private theorem hslc_anti_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K) :
    facePull (univ.image e) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) (cub4 e r) =
      lin4 e r := by
  rw [hslc_facePull_cub4 he]
  simp [lin4]

private theorem hslc_prod_erase_sign (c : Fin 4 → K) (hc : ∏ j, c j = 1)
    (hsq : ∀ j, c j * c j = 1) (i : Fin 4) : ∏ j ∈ univ.erase i, c j = c i := by
  have h := mul_prod_erase univ c (mem_univ i)
  rw [hc] at h
  calc ∏ j ∈ univ.erase i, c j = c i * (c i * ∏ j ∈ univ.erase i, c j) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = c i := by rw [h, mul_one]

private theorem hslc_checker_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    facePull (univ.image e) checkerMu (lin4 e r) =
      lin4 e (fun i ↦ checkerboard (e i) * r i) := by
  rw [hslc_facePull_lin4]
  simp only [checkerMu, lin4, map_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, C_1, prod_const_one, mul_one, add_zero]
  ring

private theorem hslc_checker_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (hc : ∏ j, (checkerboard (e j) : K) = 1) :
    facePull (univ.image e) checkerMu (cub4 e r) =
      cub4 e (fun i ↦ checkerboard (e i) * r i) := by
  rw [hslc_facePull_cub4 he, hslc_cub4_eq he]
  simp only [checkerMu, map_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, C_1, mul_one, add_zero, prod_mul_distrib]
  have hs : ∀ j, (checkerboard (e j) : K) * checkerboard (e j) = 1 := fun j ↦ by
    generalize e j = t; fin_cases t <;> simp [checkerboard]
  have hp : ∏ s ∈ (univ.image e).erase (e i), (C (checkerboard s) : MvPolynomial (Fin 8) K) =
      C (checkerboard (e i)) := by
    rw [← map_prod, ← image_erase he, prod_image fun x _ y _ h ↦ he h,
      hslc_prod_erase_sign (fun j ↦ (checkerboard (e j) : K)) hc hs i]
  rw [hp]
  ring

private theorem hslc_rename_lin4 (σ : Fin 8 → Fin 8) (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    rename σ (lin4 e r) = lin4 (σ ∘ e) r := by
  simp [lin4, map_sum, rename_X]

private theorem hslc_rename_cub4 (σ : Fin 8 → Fin 8) (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    rename σ (cub4 e r) = cub4 (σ ∘ e) r := by
  simp [cub4, map_sum, map_prod, rename_X]

private theorem hslc_lin4_perm (e : Fin 4 → Fin 8) (r : Fin 4 → K) (τ : Equiv.Perm (Fin 4)) :
    lin4 (e ∘ τ) (r ∘ τ) = lin4 e r :=
  Equiv.sum_comp τ (fun i ↦ C (r i) * X (e i))

private theorem hslc_cub4_perm {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (τ : Equiv.Perm (Fin 4)) : cub4 (e ∘ τ) (r ∘ τ) = cub4 e r := by
  have he' : Injective (e ∘ τ) := he.comp τ.injective
  rw [hslc_cub4_eq he', hslc_cub4_eq he]
  have him : univ.image (e ∘ τ) = univ.image e := by
    rw [← image_image, image_univ_equiv]
  rw [him]
  exact Equiv.sum_comp τ (fun i ↦ C (r i) * ∏ s ∈ (univ.image e).erase (e i), X s)

private theorem hslc_lin4_ne_zero {e : Fin 4 → Fin 8} (he : Injective e) {r : Fin 4 → K}
    (hr : r ≠ 0) : lin4 e r ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
  intro h
  have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {e i})) h
  simp only [hslc_lin4_mono, coeff_sum, coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff,
    singleton_inj, he.eq_iff] at this
  rw [sum_ite_eq' univ i] at this
  exact hi (by simpa using this)

private theorem hslc_cub4_ne_zero {e : Fin 4 → Fin 8} (he : Injective e) {r : Fin 4 → K}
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
  simp only [hslc_cub4_mono he, coeff_sum, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff, hinj] at this
  rw [sum_ite_eq univ i] at this
  exact hi (by simpa using this)

private theorem hslc_signHom_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) (f : Fin 8 → K) :
    eval (fun j ↦ -f j) (lin4 e r) = -eval f (lin4 e r) := by
  simp [lin4, map_sum, ← sum_neg_distrib]

private theorem hslc_signHom_cub4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) (f : Fin 8 → K) :
    eval (fun j ↦ -f j) (cub4 e r) = -eval f (cub4 e r) := by
  simp only [cub4, map_sum, map_mul, eval_C, map_prod, eval_X, prod_neg, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_erase_of_mem (mem_univ i)]
  simp
  ring

end Listing

/-! ### Per-square facts -/

section Square

private theorem hslc_sqEmb_inj (k : Fin 3) : Injective (sqEmb k) := by
  fin_cases k <;> decide

private theorem hslc_mirEmb_inj (k : Fin 3) : Injective (mirEmb k) := by
  fin_cases k <;> decide

private theorem hslc_disj (k : Fin 3) :
    Disjoint (univ.image (sqEmb k)) (univ.image (mirEmb k)) := by
  fin_cases k <;> decide

private theorem hslc_union (k : Fin 3) :
    (univ.image (sqEmb k) ∪ univ.image (mirEmb k))ᶜ = ∅ := by
  fin_cases k <;> decide

private theorem hslc_faceLin_eq (k : Fin 3) (r : Fin 4 → K) : faceLin k r = lin4 (sqEmb k) r := by
  fin_cases k <;>
    simp [faceLin, linPoly, faceVec, lin4, sqEmb, Fin.sum_univ_eight, Fin.sum_univ_four]

private theorem hslc_faceCub_eq (k : Fin 3) (r : Fin 4 → K) : faceCub k r = cub4 (sqEmb k) r :=
  rfl

private theorem hslc_compCub_eq (k : Fin 3) (a : Fin 4 → K) : compCub k a = cub4 (mirEmb k) a :=
  rfl

private theorem hslc_mirLin_eq (k : Fin 3) (a : Fin 4 → K) : mirLin k a = lin4 (mirEmb k) a :=
  rfl

private theorem hslc_chi_sq (k : Fin 3) :
    ∏ j, (checkerboard (sqEmb k j) : K) = 1 ∧ ∏ j, (checkerboard (mirEmb k j) : K) = 1 := by
  fin_cases k <;> simp [Fin.prod_univ_four, checkerboard, sqEmb, mirEmb]

private theorem hslc_chiV_eq (k : Fin 3) (r : Fin 4 → K) :
    (fun i ↦ checkerboard (sqEmb k i) * r i) = chiV r := by
  funext i; fin_cases k <;> fin_cases i <;> simp [checkerboard, sqEmb, chiV]

private theorem hslc_chiM_eq (k : Fin 3) (a : Fin 4 → K) :
    (fun i ↦ checkerboard (mirEmb k i) * a i) = chiM a := by
  funext i; fin_cases k <;> fin_cases i <;> simp [checkerboard, mirEmb, chiM]

private theorem hslc_rho_sq (k : Fin 3) :
    Symmetry.gen 2 ∘ sqEmb k = sqEmb (rhoK k) ∘ Equiv.swap (1 : Fin 4) 2 := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

private theorem hslc_rho_mir (k : Fin 3) :
    Symmetry.gen 2 ∘ mirEmb k = mirEmb (rhoK k) ∘ Equiv.swap (1 : Fin 4) 2 := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

omit [Field K] in
private theorem hslc_swap12_eq (v : Fin 4 → K) : v ∘ Equiv.swap (1 : Fin 4) 2 = swap12 v := by
  funext i; fin_cases i <;> rfl

omit [Field K] in
private theorem hslc_swap12_swap12 (v : Fin 4 → K) : swap12 (swap12 v) = v := by
  funext i; fin_cases i <;> rfl

private theorem hslc_rename_lin4_rho (e e' : Fin 4 → Fin 8)
    (h : Symmetry.gen 2 ∘ e = e' ∘ Equiv.swap (1 : Fin 4) 2) (r : Fin 4 → K) :
    rename (Symmetry.gen 2) (lin4 e r) = lin4 e' (swap12 r) := by
  rw [hslc_rename_lin4, h, ← hslc_swap12_eq r,
    ← hslc_lin4_perm e' (r ∘ Equiv.swap (1 : Fin 4) 2) (Equiv.swap 1 2)]
  congr 1
  funext i
  simp

private theorem hslc_rename_cub4_rho {e e' : Fin 4 → Fin 8} (he' : Injective e')
    (h : Symmetry.gen 2 ∘ e = e' ∘ Equiv.swap (1 : Fin 4) 2) (r : Fin 4 → K) :
    rename (Symmetry.gen 2) (cub4 e r) = cub4 e' (swap12 r) := by
  rw [hslc_rename_cub4, h, ← hslc_swap12_eq r,
    ← hslc_cub4_perm he' (r ∘ Equiv.swap (1 : Fin 4) 2) (Equiv.swap 1 2)]
  congr 1
  funext i
  simp

private theorem hslc_polyMA_V (k : Fin 3) (r : Fin 4 → K) :
    PolyMA (lin4 (sqEmb k) r) ∧ (lin4 (sqEmb k) r).vars ⊆ univ.image (sqEmb k) ∧
      PolyMA (cub4 (sqEmb k) r) ∧ (cub4 (sqEmb k) r).vars ⊆ univ.image (sqEmb k) :=
  ⟨hslc_polyMA_lin4 _ r, hslc_vars_lin4 _ r, hslc_polyMA_cub4 (hslc_sqEmb_inj k) r,
    hslc_vars_cub4 (hslc_sqEmb_inj k) r⟩

private theorem hslc_polyMA_M (k : Fin 3) (a : Fin 4 → K) :
    PolyMA (lin4 (mirEmb k) a) ∧ (lin4 (mirEmb k) a).vars ⊆ univ.image (mirEmb k) ∧
      PolyMA (cub4 (mirEmb k) a) ∧ (cub4 (mirEmb k) a).vars ⊆ univ.image (mirEmb k) :=
  ⟨hslc_polyMA_lin4 _ a, hslc_vars_lin4 _ a, hslc_polyMA_cub4 (hslc_mirEmb_inj k) a,
    hslc_vars_cub4 (hslc_mirEmb_inj k) a⟩

private theorem hslc_cubePull_split (k : Fin 3) {A B : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hB : PolyMA B) (hAU : A.vars ⊆ univ.image (sqEmb k)) (hBV : B.vars ⊆ univ.image (mirEmb k))
    (μ : Fin 8 → K × K × K × K) :
    cubePull (A * B) μ = facePull (univ.image (sqEmb k)) μ A * facePull (univ.image (mirEmb k)) μ B := by
  rw [cubePull_mul_of_disjoint hA hB hAU hBV (hslc_disj k), hslc_union, prod_empty, mul_one]

private theorem hslc_sqLinCub_eq (k : Fin 3) (r a : Fin 4 → K) :
    sqLinCub k r a = lin4 (sqEmb k) r * cub4 (mirEmb k) a := by
  rw [sqLinCub, hslc_faceLin_eq, hslc_compCub_eq]

private theorem hslc_cubFaceLin_eq (k : Fin 3) (r a : Fin 4 → K) :
    cubFaceLin k r a = cub4 (sqEmb k) r * lin4 (mirEmb k) a := rfl

private theorem hslc_cubePull_sqLinCub (k : Fin 3) (r a : Fin 4 → K) (μ : Fin 8 → K × K × K × K) :
    cubePull (sqLinCub k r a) μ = facePull (univ.image (sqEmb k)) μ (lin4 (sqEmb k) r) *
      facePull (univ.image (mirEmb k)) μ (cub4 (mirEmb k) a) := by
  obtain ⟨h1, h2, -, -⟩ := hslc_polyMA_V (K := K) k r
  obtain ⟨-, -, h3, h4⟩ := hslc_polyMA_M (K := K) k a
  rw [hslc_sqLinCub_eq, hslc_cubePull_split k h1 h3 h2 h4]

private theorem hslc_cubePull_cubFaceLin (k : Fin 3) (r a : Fin 4 → K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (cubFaceLin k r a) μ = facePull (univ.image (sqEmb k)) μ (cub4 (sqEmb k) r) *
      facePull (univ.image (mirEmb k)) μ (lin4 (mirEmb k) a) := by
  obtain ⟨-, -, h1, h2⟩ := hslc_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hslc_polyMA_M (K := K) k a
  rw [hslc_cubFaceLin_eq, hslc_cubePull_split k h1 h3 h2 h4]

end Square

/-! ## Identities -/

section Ident

/-- **The square kernel with cubic content is multi-affine** (any field). Project-local. -/
theorem polyMA_sqLinCub (k : Fin 3) (r a : Fin 4 → K) : PolyMA (sqLinCub k r a) := by
  obtain ⟨h1, h2, -, -⟩ := hslc_polyMA_V (K := K) k r
  obtain ⟨-, -, h3, h4⟩ := hslc_polyMA_M (K := K) k a
  rw [hslc_sqLinCub_eq]
  exact polyMA_mul_of_disjoint h1 h3 h2 h4 (hslc_disj k)

/-- **The inversion partner is multi-affine** (any field). Project-local. -/
theorem polyMA_cubFaceLin (k : Fin 3) (r a : Fin 4 → K) : PolyMA (cubFaceLin k r a) := by
  obtain ⟨-, -, h1, h2⟩ := hslc_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hslc_polyMA_M (K := K) k a
  rw [hslc_cubFaceLin_eq]
  exact polyMA_mul_of_disjoint h1 h3 h2 h4 (hslc_disj k)

/-- **The square kernel with cubic content is sign-homogeneous** (degree 4, `ε = 1`).
Project-local. -/
theorem signHom_sqLinCub (k : Fin 3) (r a : Fin 4 → K) : SignHom (evalP (sqLinCub k r a)) := by
  refine ⟨1, fun f ↦ ?_⟩
  simp only [evalP, hslc_sqLinCub_eq, eval_mul, hslc_signHom_lin4, hslc_signHom_cub4]
  ring

/-- **The inversion partner is sign-homogeneous** (degree 4, `ε = 1`). Project-local. -/
theorem signHom_cubFaceLin (k : Fin 3) (r a : Fin 4 → K) :
    SignHom (evalP (cubFaceLin k r a)) := by
  refine ⟨1, fun f ↦ ?_⟩
  simp only [evalP, hslc_cubFaceLin_eq, eval_mul, hslc_signHom_lin4, hslc_signHom_cub4]
  ring

/-- **Inversion**: the constant pull by `(0, 1, 1, 0)` sends `sqLinCub k r a` to
`cubFaceLin k r a` (any field). Project-local. -/
theorem cubePull_anti_sqLinCub (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (sqLinCub k r a) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) =
      cubFaceLin k r a := by
  rw [hslc_cubePull_sqLinCub, hslc_anti_lin4 (hslc_sqEmb_inj k),
    hslc_anti_cub4 (hslc_mirEmb_inj k), hslc_cubFaceLin_eq]

/-- **Inversion**, reverse direction (any field). Project-local. -/
theorem cubePull_anti_cubFaceLin (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (cubFaceLin k r a) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) =
      sqLinCub k r a := by
  rw [hslc_cubePull_cubFaceLin, hslc_anti_cub4 (hslc_sqEmb_inj k),
    hslc_anti_lin4 (hslc_mirEmb_inj k), hslc_sqLinCub_eq]

/-- **Reversal** on the square kernel with cubic content (any field). Project-local. -/
theorem rename_sqLinCub (k : Fin 3) (r a : Fin 4 → K) :
    rename (Symmetry.gen 2) (sqLinCub k r a) = sqLinCub (rhoK k) (swap12 r) (swap12 a) := by
  rw [hslc_sqLinCub_eq, hslc_sqLinCub_eq, map_mul, hslc_rename_lin4_rho _ _ (hslc_rho_sq k),
    hslc_rename_cub4_rho (hslc_mirEmb_inj _) (hslc_rho_mir k)]

/-- **Reversal** on the inversion partner (any field). Project-local. -/
theorem rename_cubFaceLin (k : Fin 3) (r a : Fin 4 → K) :
    rename (Symmetry.gen 2) (cubFaceLin k r a) = cubFaceLin (rhoK k) (swap12 r) (swap12 a) := by
  rw [hslc_cubFaceLin_eq, hslc_cubFaceLin_eq, map_mul,
    hslc_rename_cub4_rho (hslc_sqEmb_inj _) (hslc_rho_sq k),
    hslc_rename_lin4_rho _ _ (hslc_rho_mir k)]

/-- **Checkerboard twist** on the square kernel with cubic content (any field). Project-local. -/
theorem cubePull_checkerMu_sqLinCub (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (sqLinCub k r a) checkerMu = sqLinCub k (chiV r) (chiM a) := by
  rw [hslc_cubePull_sqLinCub, hslc_checker_lin4,
    hslc_checker_cub4 (hslc_mirEmb_inj k) _ (hslc_chi_sq k).2, hslc_chiV_eq, hslc_chiM_eq,
    hslc_sqLinCub_eq]

/-- **Checkerboard twist** on the inversion partner (any field). Project-local. -/
theorem cubePull_checkerMu_cubFaceLin (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (cubFaceLin k r a) checkerMu = cubFaceLin k (chiV r) (chiM a) := by
  rw [hslc_cubePull_cubFaceLin, hslc_checker_cub4 (hslc_sqEmb_inj k) _ (hslc_chi_sq k).1,
    hslc_checker_lin4, hslc_chiV_eq, hslc_chiM_eq, hslc_cubFaceLin_eq]

private theorem hslc_data_smul {r a : Fin 4 → K} (hd : SLCData r a) {t s : K} (ht : t ≠ 0)
    (hs : s ≠ 0) : SLCData (t • r) (s • a) := by
  obtain ⟨hr, hrel, ha⟩ := hd
  refine ⟨fun i ↦ by simp [hr i, ht], ?_, by simp [ha, hs]⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination t ^ 2 * hrel

private theorem hslc_data_chi {r a : Fin 4 → K} (hd : SLCData r a) : SLCData (chiV r) (chiM a) := by
  obtain ⟨hr, hrel, ha⟩ := hd
  refine ⟨fun i ↦ by fin_cases i <;> simp [chiV, hr], by simp [chiV]; linear_combination hrel,
    fun h ↦ ha ?_⟩
  funext i
  have := congrFun h i
  fin_cases i <;> simpa [chiM] using this

private theorem hslc_data_swap {r a : Fin 4 → K} (hd : SLCData r a) :
    SLCData (swap12 r) (swap12 a) := by
  obtain ⟨hr, hrel, ha⟩ := hd
  refine ⟨fun i ↦ by fin_cases i <;> simp [swap12, hr], by simp [swap12]; linear_combination hrel,
    fun h ↦ ha ?_⟩
  funext i
  have := congrFun h i
  fin_cases i
  · simpa [swap12] using this
  · simpa [swap12] using congrFun h 2
  · simpa [swap12] using congrFun h 1
  · simpa [swap12] using this

/-- **The orbit preserves the data** (any field). Project-local. -/
theorem slcData_of_slcOrbit {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    (h : SLCOrbit k r a k' r' a') : SLCData r' a' := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact hslc_data_smul hd ht hs
  · exact hslc_data_smul (hslc_data_chi hd) ht hs
  · exact hslc_data_smul (hslc_data_swap hd) ht hs
  · exact hslc_data_smul (hslc_data_chi (hslc_data_swap hd)) ht hs

end Ident

/-! ## Rigidity -/

section Rigid

/-- **The face pull of the mirror cubic is a face pull of its linear dual** (any field).
Project-local. -/
theorem facePull_compCub_eq (k : Fin 3) (a : Fin 4 → K) (α β γ δ : K) :
    facePull (univ.image (mirEmb k)) (fun _ ↦ (α, β, γ, δ)) (compCub k a) =
      facePull (univ.image (mirEmb k)) (fun _ ↦ (γ, δ, α, β)) (mirLin k a) :=
  hslc_facePull_cub4_dual (hslc_mirEmb_inj k) a α β γ δ

/-- **The face pull of the face cubic is a face pull of the face linear form** (any field).
Project-local. -/
theorem facePull_faceCub_eq (k : Fin 3) (r : Fin 4 → K) (α β γ δ : K) :
    facePull (univ.image (sqEmb k)) (fun _ ↦ (α, β, γ, δ)) (faceCub k r) =
      facePull (univ.image (sqEmb k)) (fun _ ↦ (γ, δ, α, β)) (faceLin k r) := by
  rw [hslc_faceLin_eq]
  exact hslc_facePull_cub4_dual (hslc_sqEmb_inj k) r α β γ δ

/-- Coefficient vector of a listing linear form. -/
private def vec4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) : Fin 8 → K :=
  fun s ↦ ∑ j, if e j = s then r j else 0

private theorem hslc_linPoly_vec4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) :
    linPoly (vec4 e r) = lin4 e r := by
  simp only [linPoly, vec4, map_sum, sum_mul, lin4]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [apply_ite C, ite_mul]

private theorem hslc_rigid_lin4 [CharZero K] {e : Fin 4 → Fin 8} (he : Injective e)
    {r : Fin 4 → K} (hr : r ≠ 0) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0)
    (hP : ParityPure (facePull (univ.image e) (fun _ ↦ (α, β, γ, δ)) (lin4 e r))) :
    γ = 0 ∨ δ = 0 := by
  rw [← hslc_linPoly_vec4] at hP
  refine c_eq_zero_or_d_eq_zero_of_parityPure (by rw [card_image_of_injective _ he]; simp)
    (fun s hs ↦ ?_) (fun h0 ↦ hr ?_) hg hP
  · refine sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd (mem_image_of_mem e (mem_univ j)) hs
  · funext i
    have := congrFun h0 (e i)
    simpa [vec4, he.eq_iff] using this

private theorem hslc_finish {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) (h1 : γ = 0 ∨ δ = 0)
    (h2 : α = 0 ∨ β = 0) : (β = 0 ∧ γ = 0) ∨ (α = 0 ∧ δ = 0) := by
  simp only [gdet] at hg
  rcases h1 with rfl | rfl
  · have : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    exact Or.inl ⟨h2.resolve_left this, rfl⟩
  · have : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    exact Or.inr ⟨h2.resolve_right this, rfl⟩

private theorem hslc_gdet_swap {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) :
    gdet (γ, δ, α, β) ≠ 0 := by
  simp only [gdet] at hg ⊢
  intro h; exact hg (by linear_combination -h)

private theorem hslc_ne_of_data {r a : Fin 4 → K} (hd : SLCData r a) : r ≠ 0 ∧ a ≠ 0 :=
  ⟨fun h ↦ hd.1 0 (congrFun h 0), hd.2.2⟩

/-- **Rigidity for the square kernel with cubic content** (characteristic zero): a
sign-homogeneous common pull has diagonal or anti-diagonal datum. Project-local. -/
theorem signHom_pull_sqLinCub [CharZero K] {k : Fin 3} {r a : Fin 4 → K} (hd : SLCData r a)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (sqLinCub k r a) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
  obtain ⟨α, β, γ, δ⟩ := g
  obtain ⟨hr, ha⟩ := hslc_ne_of_data hd
  have hMA : PolyMA (C κ * cubePull (sqLinCub k r a) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  rw [hslc_cubePull_sqLinCub] at hPP
  obtain ⟨h1, h2, -, -⟩ := hslc_polyMA_V (K := K) k r
  obtain ⟨-, -, h3, h4⟩ := hslc_polyMA_M (K := K) k a
  have hA0 := facePull_ne_zero h1 (hslc_lin4_ne_zero (hslc_sqEmb_inj k) hr) h2 hg
  have hB0 := facePull_ne_zero h3 (hslc_cub4_ne_zero (hslc_mirEmb_inj k) ha) h4 hg
  have hAP := parityPure_left_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hslc_disj k) hPP hB0
  have hBP := parityPure_right_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hslc_disj k) hPP hA0
  rw [hslc_facePull_cub4_dual (hslc_mirEmb_inj k)] at hBP
  exact hslc_finish hg (hslc_rigid_lin4 (hslc_sqEmb_inj k) hr hg hAP)
    (hslc_rigid_lin4 (hslc_mirEmb_inj k) ha (hslc_gdet_swap hg) hBP)

/-- **Rigidity for the inversion partner** (characteristic zero). Project-local. -/
theorem signHom_pull_cubFaceLin [CharZero K] {k : Fin 3} {r a : Fin 4 → K} (hd : SLCData r a)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (cubFaceLin k r a) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
  obtain ⟨α, β, γ, δ⟩ := g
  obtain ⟨hr, ha⟩ := hslc_ne_of_data hd
  have hMA : PolyMA (C κ * cubePull (cubFaceLin k r a) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  rw [hslc_cubePull_cubFaceLin] at hPP
  obtain ⟨-, -, h1, h2⟩ := hslc_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hslc_polyMA_M (K := K) k a
  have hA0 := facePull_ne_zero h1 (hslc_cub4_ne_zero (hslc_sqEmb_inj k) hr) h2 hg
  have hB0 := facePull_ne_zero h3 (hslc_lin4_ne_zero (hslc_mirEmb_inj k) ha) h4 hg
  have hAP := parityPure_left_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hslc_disj k) hPP hB0
  have hBP := parityPure_right_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) (hslc_disj k) hPP hA0
  rw [hslc_facePull_cub4_dual (hslc_sqEmb_inj k)] at hAP
  exact hslc_finish hg (hslc_rigid_lin4 (hslc_mirEmb_inj k) ha hg hBP)
    (hslc_rigid_lin4 (hslc_sqEmb_inj k) hr (hslc_gdet_swap hg) hAP)

end Rigid

/-! ## Shapes of the rigid pulls -/

section Shapes

private theorem hslc_card_erase {e : Fin 4 → Fin 8} (he : Injective e) (i : Fin 4) :
    ((univ.image e).erase (e i)).card = 3 := by
  rw [card_erase_of_mem (mem_image_of_mem e (mem_univ i)), card_image_of_injective _ he]
  rfl

private theorem hslc_diag_lin4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (α δ : K) :
    facePull (univ.image e) (fun _ ↦ (α, (0 : K), (0 : K), δ)) (lin4 e r) =
      C (α * δ ^ 3) * lin4 e r := by
  rw [hslc_facePull_lin4, lin4, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, add_zero, prod_const, hslc_card_erase he i, map_mul,
    map_pow]
  ring

private theorem hslc_diag_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (α δ : K) :
    facePull (univ.image e) (fun _ ↦ (α, (0 : K), (0 : K), δ)) (cub4 e r) =
      C (α ^ 3 * δ) * cub4 e r := by
  rw [hslc_facePull_cub4 he, hslc_cub4_eq he, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, add_zero, prod_mul_distrib, prod_const,
    hslc_card_erase he i, map_mul, map_pow]
  ring

private theorem hslc_anti_lin4' {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (β γ : K) :
    facePull (univ.image e) (fun _ ↦ ((0 : K), β, γ, (0 : K))) (lin4 e r) =
      C (β * γ ^ 3) * cub4 e r := by
  rw [hslc_facePull_lin4, hslc_cub4_eq he, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, add_zero, prod_mul_distrib, prod_const,
    hslc_card_erase he i, map_mul, map_pow]
  ring

private theorem hslc_anti_cub4' {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (β γ : K) :
    facePull (univ.image e) (fun _ ↦ ((0 : K), β, γ, (0 : K))) (cub4 e r) =
      C (β ^ 3 * γ) * lin4 e r := by
  rw [hslc_facePull_cub4 he, lin4, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, add_zero, prod_const, hslc_card_erase he i, map_mul,
    map_pow]
  ring

/-- **Diagonal pull** of the square kernel with cubic content (any field). Project-local. -/
theorem cubePull_sqLinCub_diag (k : Fin 3) (r a : Fin 4 → K) (α δ : K) :
    cubePull (sqLinCub k r a) (fun _ ↦ (α, (0 : K), (0 : K), δ)) =
      C (α ^ 4 * δ ^ 4) * sqLinCub k r a := by
  rw [hslc_cubePull_sqLinCub, hslc_diag_lin4 (hslc_sqEmb_inj k),
    hslc_diag_cub4 (hslc_mirEmb_inj k), hslc_sqLinCub_eq]
  simp only [map_mul, map_pow]
  ring

/-- **Anti-diagonal pull** of the square kernel with cubic content (any field). Project-local. -/
theorem cubePull_sqLinCub_anti (k : Fin 3) (r a : Fin 4 → K) (β γ : K) :
    cubePull (sqLinCub k r a) (fun _ ↦ ((0 : K), β, γ, (0 : K))) =
      C (β ^ 4 * γ ^ 4) * cubFaceLin k r a := by
  rw [hslc_cubePull_sqLinCub, hslc_anti_lin4' (hslc_sqEmb_inj k),
    hslc_anti_cub4' (hslc_mirEmb_inj k), hslc_cubFaceLin_eq]
  simp only [map_mul, map_pow]
  ring

/-- **Diagonal pull** of the inversion partner (any field). Project-local. -/
theorem cubePull_cubFaceLin_diag (k : Fin 3) (r a : Fin 4 → K) (α δ : K) :
    cubePull (cubFaceLin k r a) (fun _ ↦ (α, (0 : K), (0 : K), δ)) =
      C (α ^ 4 * δ ^ 4) * cubFaceLin k r a := by
  rw [hslc_cubePull_cubFaceLin, hslc_diag_cub4 (hslc_sqEmb_inj k),
    hslc_diag_lin4 (hslc_mirEmb_inj k), hslc_cubFaceLin_eq]
  simp only [map_mul, map_pow]
  ring

/-- **Anti-diagonal pull** of the inversion partner (any field). Project-local. -/
theorem cubePull_cubFaceLin_anti (k : Fin 3) (r a : Fin 4 → K) (β γ : K) :
    cubePull (cubFaceLin k r a) (fun _ ↦ ((0 : K), β, γ, (0 : K))) =
      C (β ^ 4 * γ ^ 4) * sqLinCub k r a := by
  rw [hslc_cubePull_cubFaceLin, hslc_anti_cub4' (hslc_sqEmb_inj k),
    hslc_anti_lin4' (hslc_mirEmb_inj k), hslc_sqLinCub_eq]
  simp only [map_mul, map_pow]
  ring

end Shapes

/-! ## The twist-closed family -/

section Closed

/-- The two shapes indexed by a Boolean (`false`: `sqLinCub`, `true`: `cubFaceLin`). -/
private def shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  cond b (cubFaceLin k r a) (sqLinCub k r a)

private theorem hslc_polyMA_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    PolyMA (shp b k r a) := by
  cases b
  · exact polyMA_sqLinCub k r a
  · exact polyMA_cubFaceLin k r a

private theorem hslc_signHom_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    SignHom (evalP (shp b k r a)) := by
  cases b
  · exact signHom_sqLinCub k r a
  · exact signHom_cubFaceLin k r a

private theorem hslc_rename_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    rename (Symmetry.gen 2) (shp b k r a) = shp b (rhoK k) (swap12 r) (swap12 a) := by
  cases b
  · exact rename_sqLinCub k r a
  · exact rename_cubFaceLin k r a

private theorem hslc_checker_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    cubePull (shp b k r a) checkerMu = shp b k (chiV r) (chiM a) := by
  cases b
  · exact cubePull_checkerMu_sqLinCub k r a
  · exact cubePull_checkerMu_cubFaceLin k r a

private theorem hslc_diag_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) (α δ : K) :
    cubePull (shp b k r a) (fun _ ↦ (α, (0 : K), (0 : K), δ)) = C (α ^ 4 * δ ^ 4) * shp b k r a := by
  cases b
  · exact cubePull_sqLinCub_diag k r a α δ
  · exact cubePull_cubFaceLin_diag k r a α δ

private theorem hslc_anti_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) (β γ : K) :
    cubePull (shp b k r a) (fun _ ↦ ((0 : K), β, γ, (0 : K))) =
      C (β ^ 4 * γ ^ 4) * shp (!b) k r a := by
  cases b
  · exact cubePull_sqLinCub_anti k r a β γ
  · exact cubePull_cubFaceLin_anti k r a β γ

private theorem hslc_rigid_shp [CharZero K] (b : Bool) {k : Fin 3} {r a : Fin 4 → K}
    (hd : SLCData r a) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (shp b k r a) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
  cases b
  · exact signHom_pull_sqLinCub hd hg hκ h
  · exact signHom_pull_cubFaceLin hd hg hκ h

private theorem hslc_chiV_smul (t : K) (r : Fin 4 → K) : chiV (t • r) = t • chiV r := by
  funext i; fin_cases i <;> simp [chiV]

private theorem hslc_chiM_smul (t : K) (r : Fin 4 → K) : chiM (t • r) = t • chiM r := by
  funext i; fin_cases i <;> simp [chiM]

private theorem hslc_swap12_smul (t : K) (r : Fin 4 → K) : swap12 (t • r) = t • swap12 r := by
  funext i; fin_cases i <;> simp [swap12]

private theorem hslc_chiV_chiV (r : Fin 4 → K) : chiV (chiV r) = r := by
  funext i; fin_cases i <;> simp [chiV]

private theorem hslc_chiM_chiM (r : Fin 4 → K) : chiM (chiM r) = r := by
  funext i; fin_cases i <;> simp [chiM]

private theorem hslc_swap12_chiV (r : Fin 4 → K) : swap12 (chiV r) = chiV (swap12 r) := by
  funext i; fin_cases i <;> simp [chiV, swap12]

private theorem hslc_swap12_chiM (r : Fin 4 → K) : swap12 (chiM r) = chiM (swap12 r) := by
  funext i; fin_cases i <;> simp [chiM, swap12]

private theorem hslc_rhoK_rhoK (k : Fin 3) : rhoK (rhoK k) = k := by
  fin_cases k <;> rfl

private theorem hslc_orbit_refl (k : Fin 3) (r a : Fin 4 → K) : SLCOrbit k r a k r a :=
  ⟨1, 1, one_ne_zero, one_ne_zero, Or.inl ⟨rfl, by simp, by simp⟩⟩

private theorem hslc_orbit_chi {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') : SLCOrbit k r a k' (chiV r') (chiM a') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨t, s, ht, hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, hslc_chiV_smul _ _, hslc_chiM_smul _ _⟩)
  · exact Or.inl ⟨rfl, by rw [hslc_chiV_smul, hslc_chiV_chiV],
      by rw [hslc_chiM_smul, hslc_chiM_chiM]⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hslc_chiV_smul _ _, hslc_chiM_smul _ _⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hslc_chiV_smul, hslc_chiV_chiV],
      by rw [hslc_chiM_smul, hslc_chiM_chiM]⟩))

private theorem hslc_orbit_rho {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') : SLCOrbit k r a (rhoK k') (swap12 r') (swap12 a') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨t, s, ht, hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hslc_swap12_smul _ _, hslc_swap12_smul _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hslc_swap12_smul, hslc_swap12_chiV],
      by rw [hslc_swap12_smul, hslc_swap12_chiM]⟩))
  · exact Or.inl ⟨hslc_rhoK_rhoK k, by rw [hslc_swap12_smul, hslc_swap12_swap12],
      by rw [hslc_swap12_smul, hslc_swap12_swap12]⟩
  · exact Or.inr (Or.inl ⟨hslc_rhoK_rhoK k,
      by rw [hslc_swap12_smul, hslc_swap12_chiV, hslc_swap12_swap12],
      by rw [hslc_swap12_smul, hslc_swap12_chiM, hslc_swap12_swap12]⟩)

private theorem hslc_orbit_smul {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    SLCOrbit k r a k' (u • r') (v • a') := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  refine ⟨u * t, v * s, mul_ne_zero hu ht, mul_ne_zero hv hs, ?_⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩
  · exact Or.inr (Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, smul_smul _ _ _, smul_smul _ _ _⟩))

private theorem hslc_family_shp {k : Fin 3} {r a : Fin 4 → K} {R : MvPolynomial (Fin 8) K}
    (hR : slcFamily k r a R) :
    ∃ κ, κ ≠ 0 ∧ ∃ b k' r' a', SLCOrbit k r a k' r' a' ∧ R = C κ * shp b k' r' a' := by
  obtain ⟨κ, hκ, k', r', a', hb, rfl | rfl⟩ := hR
  · exact ⟨κ, hκ, false, k', r', a', hb, rfl⟩
  · exact ⟨κ, hκ, true, k', r', a', hb, rfl⟩

private theorem hslc_shp_family {k : Fin 3} {r a : Fin 4 → K} {κ : K} (hκ : κ ≠ 0) (b : Bool)
    {k' : Fin 3} {r' a' : Fin 4 → K} (hb : SLCOrbit k r a k' r' a') :
    slcFamily k r a (C κ * shp b k' r' a') := by
  cases b
  · exact ⟨κ, hκ, k', r', a', hb, Or.inl rfl⟩
  · exact ⟨κ, hκ, k', r', a', hb, Or.inr rfl⟩

/-- **Members of the family are multi-affine**. Project-local. -/
theorem polyMA_of_slcFamily {k : Fin 3} {r a : Fin 4 → K} (R : MvPolynomial (Fin 8) K)
    (hR : slcFamily k r a R) : PolyMA R := by
  obtain ⟨κ, -, b, k', r', a', -, rfl⟩ := hslc_family_shp hR
  exact hslc_polyMA_C_mul (hslc_polyMA_shp b k' r' a') κ

/-- The reduction of a sign-homogeneous common-orbit image of a family member. -/
private theorem hslc_reduce [CharZero K] {k k' : Fin 3} {r a r' a' : Fin 4 → K}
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
    · exact ⟨_, _, _, hslc_orbit_rho hb,
        by rw [Bool.cond_true, map_mul, rename_C, hslc_rename_shp]⟩
  obtain ⟨k₁, r₁, a₁, hb', hsrc⟩ := hsrc
  rw [hsrc, cubePull_C_mul, ← mul_assoc, ← C_mul] at hs ⊢
  have hD := slcData_of_slcOrbit hd hb'
  obtain ⟨α, β, γ, δ⟩ := g
  rcases hslc_rigid_shp b hD hg (mul_ne_zero hκ ht) hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    refine ⟨κ * t * (α ^ 4 * δ ^ 4), b, k₁, r₁, a₁, mul_ne_zero (mul_ne_zero hκ ht)
      (mul_ne_zero (pow_ne_zero 4 (left_ne_zero_of_mul hg))
        (pow_ne_zero 4 (right_ne_zero_of_mul hg))), hb', ?_⟩
    rw [hslc_diag_shp, ← mul_assoc, ← C_mul]
  · simp only at h1 h2
    subst h1 h2
    simp only [gdet, zero_mul, zero_sub, ne_eq, neg_eq_zero] at hg
    refine ⟨κ * t * (β ^ 4 * γ ^ 4), !b, k₁, r₁, a₁, mul_ne_zero (mul_ne_zero hκ ht)
      (mul_ne_zero (pow_ne_zero 4 (left_ne_zero_of_mul hg))
        (pow_ne_zero 4 (right_ne_zero_of_mul hg))), hb', ?_⟩
    rw [hslc_anti_shp, ← mul_assoc, ← C_mul]

/-- **The family is twist-closed** (characteristic zero, `SLCData r a`). Project-local. -/
theorem twistClosed_slcFamily [CharZero K] {k : Fin 3} {r a : Fin 4 → K} (hd : SLCData r a) :
    TwistClosed (slcFamily k r a) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨t, ht0, b, k', r', a', hb, rfl⟩ := hslc_family_shp hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨c, b'', k'', r'', a'', hc, horb, heq⟩ := hslc_reduce hd hb ht0 hκ b ε hg hsign
  rw [heq, twist_evalP_eq_evalP_cubePull (hslc_polyMA_C_mul (hslc_polyMA_shp _ _ _ _) c),
    show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
    cubePull_C_mul, hslc_checker_shp] at ht
  refine ⟨_, hslc_shp_family hc b'' (hslc_orbit_chi horb), 1, one_ne_zero, false, (1, 0, 0, 1),
    by simp [gdet], ?_⟩
  rw [Bool.cond_false, cubePull_id (hslc_polyMA_C_mul (hslc_polyMA_shp _ _ _ _) _), C_1,
    one_mul]
  exact MvPolynomial.funext fun x ↦ congrFun ht x

end Closed

/-! ## Recognition -/

section Recog

private theorem hslc_coeff_lin4 (e : Fin 4 → Fin 8) (r : Fin 4 → K) (T : Finset (Fin 8)) :
    (lin4 e r).coeff (Multiaffine.squarefreeExponent T) =
      ∑ i, if ({e i} : Finset (Fin 8)) = T then r i else 0 := by
  rw [hslc_lin4_mono, coeff_sum]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hslc_coeff_cub4 {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (T : Finset (Fin 8)) :
    (cub4 e r).coeff (Multiaffine.squarefreeExponent T) =
      ∑ i, if (univ.image e).erase (e i) = T then r i else 0 := by
  rw [hslc_cub4_mono he, coeff_sum]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hslc_sum_single {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
    (i₀ : Fin 4) : (∑ i, if ({e i} : Finset (Fin 8)) = {e i₀} then r i else 0) = r i₀ := by
  simp only [singleton_inj, he.eq_iff]
  rw [sum_ite_eq' univ i₀]
  simp

private theorem hslc_sum_erase {e : Fin 4 → Fin 8} (he : Injective e) (r : Fin 4 → K)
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

private theorem hslc_sum_zero {e : Fin 4 → Fin 8} (r : Fin 4 → K) {T : Finset (Fin 8)}
    (hT : ∀ i, ({e i} : Finset (Fin 8)) ≠ T) :
    (∑ i, if ({e i} : Finset (Fin 8)) = T then r i else 0) = 0 :=
  sum_eq_zero fun i _ ↦ if_neg (hT i)

private theorem hslc_union_univ (k : Fin 3) :
    univ.image (sqEmb k) ∪ univ.image (mirEmb k) = univ := by
  fin_cases k <;> decide

private theorem hslc_coeff_sqLinCub (k : Fin 3) (r a : Fin 4 → K) (S : Finset (Fin 8)) :
    (sqLinCub k r a).coeff (Multiaffine.squarefreeExponent S) =
      (∑ i, if ({sqEmb k i} : Finset (Fin 8)) = S ∩ univ.image (sqEmb k) then r i else 0) *
        ∑ j, if (univ.image (mirEmb k)).erase (mirEmb k j) = S ∩ univ.image (mirEmb k)
          then a j else 0 := by
  obtain ⟨h1, h2, -, -⟩ := hslc_polyMA_V (K := K) k r
  obtain ⟨-, -, h3, h4⟩ := hslc_polyMA_M (K := K) k a
  rw [hslc_sqLinCub_eq, coeff_mul_of_disjoint h1 h3 h2 h4 (hslc_disj k), hslc_union_univ,
    if_pos (subset_univ _), hslc_coeff_lin4, hslc_coeff_cub4 (hslc_mirEmb_inj k)]

private theorem hslc_coeff_cubFaceLin (k : Fin 3) (r a : Fin 4 → K) (S : Finset (Fin 8)) :
    (cubFaceLin k r a).coeff (Multiaffine.squarefreeExponent S) =
      (∑ i, if (univ.image (sqEmb k)).erase (sqEmb k i) = S ∩ univ.image (sqEmb k)
          then r i else 0) *
        ∑ j, if ({mirEmb k j} : Finset (Fin 8)) = S ∩ univ.image (mirEmb k) then a j else 0 := by
  obtain ⟨-, -, h1, h2⟩ := hslc_polyMA_V (K := K) k r
  obtain ⟨h3, h4, -, -⟩ := hslc_polyMA_M (K := K) k a
  rw [hslc_cubFaceLin_eq, coeff_mul_of_disjoint h1 h3 h2 h4 (hslc_disj k), hslc_union_univ,
    if_pos (subset_univ _), hslc_coeff_lin4, hslc_coeff_cub4 (hslc_sqEmb_inj k)]

private theorem hslc_F1 (k : Fin 3) (i j : Fin 4) :
    insert (sqEmb k i) ((univ.image (mirEmb k)).erase (mirEmb k j)) ∩ univ.image (sqEmb k) =
        {sqEmb k i} ∧
      insert (sqEmb k i) ((univ.image (mirEmb k)).erase (mirEmb k j)) ∩ univ.image (mirEmb k) =
        (univ.image (mirEmb k)).erase (mirEmb k j) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private theorem hslc_F2 (k : Fin 3) (i j : Fin 4) :
    insert (mirEmb k j) ((univ.image (sqEmb k)).erase (sqEmb k i)) ∩ univ.image (sqEmb k) =
        (univ.image (sqEmb k)).erase (sqEmb k i) ∧
      insert (mirEmb k j) ((univ.image (sqEmb k)).erase (sqEmb k i)) ∩ univ.image (mirEmb k) =
        {mirEmb k j} := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private theorem hslc_F3 {k k' : Fin 3} (hk : k ≠ k') (j i : Fin 4) :
    ({sqEmb k' i} : Finset (Fin 8)) ≠
      insert (sqEmb k 3) ((univ.image (mirEmb k)).erase (mirEmb k j)) ∩ univ.image (sqEmb k') := by
  revert hk
  fin_cases k <;> fin_cases k' <;> fin_cases j <;> fin_cases i <;> decide

private theorem hslc_F4 (k k' : Fin 3) (j i : Fin 4) :
    ({sqEmb k' i} : Finset (Fin 8)) ≠
      insert (mirEmb k j) ((univ.image (sqEmb k)).erase (sqEmb k 0)) ∩ univ.image (sqEmb k') := by
  fin_cases k <;> fin_cases k' <;> fin_cases j <;> fin_cases i <;> decide

private theorem hslc_coeff_sqLinCub_ij (k : Fin 3) (r a : Fin 4 → K) (i j : Fin 4) :
    (sqLinCub k r a).coeff (Multiaffine.squarefreeExponent
      (insert (sqEmb k i) ((univ.image (mirEmb k)).erase (mirEmb k j)))) = r i * a j := by
  rw [hslc_coeff_sqLinCub, (hslc_F1 k i j).1, (hslc_F1 k i j).2,
    hslc_sum_single (hslc_sqEmb_inj k), hslc_sum_erase (hslc_mirEmb_inj k)]

/-- **Recognition inside the square kernel shape** (any field): a nonzero multiple of
`sqLinCub k r a` equal to `sqLinCub k' r' a'` forces `k' = k`, `r' = t r`, `a' = s a`.
Project-local. -/
theorem slcOrbit_of_sqLinCub_eq {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    {c : K} (hc : c ≠ 0) (h : C c * sqLinCub k r a = sqLinCub k' r' a') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ a' = s • a := by
  obtain ⟨hr, -, ha⟩ := hd
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
  have hco : ∀ S : Finset (Fin 8), c * (sqLinCub k r a).coeff (Multiaffine.squarefreeExponent S) =
      (sqLinCub k' r' a').coeff (Multiaffine.squarefreeExponent S) := fun S ↦ by
    rw [← h, coeff_C_mul]
  have hkk : k' = k := by
    by_contra hne
    have e1 := hco (insert (sqEmb k 3) ((univ.image (mirEmb k)).erase (mirEmb k j₀)))
    rw [hslc_coeff_sqLinCub_ij, hslc_coeff_sqLinCub,
      hslc_sum_zero r' (hslc_F3 (Ne.symm hne) j₀), zero_mul] at e1
    exact mul_ne_zero hc (mul_ne_zero (hr 3) hj₀) e1
  subst hkk
  have hij : ∀ i j, c * (r i * a j) = r' i * a' j := fun i j ↦ by
    have := hco (insert (sqEmb k' i) ((univ.image (mirEmb k')).erase (mirEmb k' j)))
    rwa [hslc_coeff_sqLinCub_ij, hslc_coeff_sqLinCub_ij] at this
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

/-- **The two shapes are distinct** (any field): no nonzero multiple of `cubFaceLin k r a`
equals `sqLinCub k' r' a'`. Project-local. -/
theorem sqLinCub_ne_cubFaceLin {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    {c : K} (hc : c ≠ 0) : C c * cubFaceLin k r a ≠ sqLinCub k' r' a' := by
  obtain ⟨hr, -, ha⟩ := hd
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
  intro h
  have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent
    (insert (mirEmb k j₀) ((univ.image (sqEmb k)).erase (sqEmb k 0))))) h
  simp only [coeff_C_mul] at e1
  rw [hslc_coeff_cubFaceLin, (hslc_F2 k 0 j₀).1, (hslc_F2 k 0 j₀).2,
    hslc_sum_erase (hslc_sqEmb_inj k), hslc_sum_single (hslc_mirEmb_inj k), hslc_coeff_sqLinCub,
    hslc_sum_zero r' (hslc_F4 k k' j₀), zero_mul] at e1
  exact mul_ne_zero hc (mul_ne_zero (hr 0) hj₀) e1

private theorem hslc_anti_C (c : K) (P : MvPolynomial (Fin 8) K) :
    cubePull (C c * P) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) =
      C c * cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) :=
  cubePull_C_mul c P _

/-- **Recognition inside the inversion partner shape** (any field). Project-local. -/
theorem slcOrbit_of_cubFaceLin_eq {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    {c : K} (hc : c ≠ 0) (h : C c * cubFaceLin k r a = cubFaceLin k' r' a') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ a' = s • a := by
  have h' := congrArg (fun P ↦ cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K)))) h
  simp only [hslc_anti_C, cubePull_anti_cubFaceLin] at h'
  exact slcOrbit_of_sqLinCub_eq hd hc h'

/-- **The two shapes are distinct**, exchanged (any field). Project-local. -/
theorem cubFaceLin_ne_sqLinCub {k k' : Fin 3} {r a r' a' : Fin 4 → K} (hd : SLCData r a)
    {c : K} (hc : c ≠ 0) : C c * sqLinCub k r a ≠ cubFaceLin k' r' a' := by
  intro h
  have h' := congrArg (fun P ↦ cubePull P (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K)))) h
  simp only [hslc_anti_C, cubePull_anti_sqLinCub, cubePull_anti_cubFaceLin] at h'
  exact sqLinCub_ne_cubFaceLin hd hc h'

end Recog

/-! ## The kind modulo the declared relation -/

section Iff

private theorem hslc_lin4_smul (e : Fin 4 → Fin 8) (t : K) (r : Fin 4 → K) :
    lin4 e (t • r) = C t * lin4 e r := by
  simp only [lin4, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private theorem hslc_cub4_smul (e : Fin 4 → Fin 8) (t : K) (r : Fin 4 → K) :
    cub4 e (t • r) = C t * cub4 e r := by
  simp only [cub4, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private theorem hslc_shp_smul (b : Bool) (k : Fin 3) (r a : Fin 4 → K) (t s : K) :
    shp b k (t • r) (s • a) = C (t * s) * shp b k r a := by
  cases b
  · simp only [shp, cond, hslc_sqLinCub_eq, hslc_lin4_smul, hslc_cub4_smul, map_mul]; ring
  · simp only [shp, cond, hslc_cubFaceLin_eq, hslc_lin4_smul, hslc_cub4_smul, map_mul]; ring

private theorem hslc_neg_shp (b : Bool) (k : Fin 3) (r a : Fin 4 → K) (f : Fin 8 → K) :
    evalP (shp b k r a) (fun j ↦ -f j) = 1 * evalP (shp b k r a) f := by
  cases b
  · simp only [shp, cond, evalP, hslc_sqLinCub_eq, eval_mul, hslc_signHom_lin4,
      hslc_signHom_cub4]
    ring
  · simp only [shp, cond, evalP, hslc_cubFaceLin_eq, eval_mul, hslc_signHom_lin4,
      hslc_signHom_cub4]
    ring

private theorem hslc_step_smul (b : Bool) (k : Fin 3) (r a : Fin 4 → K) {t s : K} (ht : t ≠ 0)
    (hs : s ≠ 0) : U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b k (t • r) (s • a))) := by
  rw [hslc_shp_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hslc_polyMA_shp b k r a),
    multiAffine_evalP (hslc_polyMA_C_mul (hslc_polyMA_shp b k r a) _),
    Or.inl ⟨t * s, mul_ne_zero ht hs, ?_⟩⟩
  funext f
  simp [evalP]

private theorem hslc_step_rho (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b (rhoK k) (swap12 r) (swap12 a))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hslc_polyMA_shp b k r a),
    multiAffine_evalP (hslc_polyMA_shp _ _ _ _),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, hslc_rename_shp])))⟩

private theorem hslc_step_twist (b : Bool) (k : Fin 3) (r a : Fin 4 → K) :
    U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b k (chiV r) (chiM a))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hslc_polyMA_shp b k r a),
    multiAffine_evalP (hslc_polyMA_shp _ _ _ _),
    Or.inr (Or.inr (Or.inr ⟨by
      rw [twist_evalP_eq_evalP_cubePull (hslc_polyMA_shp b k r a),
        show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
        hslc_checker_shp], 1, one_ne_zero, hslc_neg_shp b k r a⟩))⟩

private theorem hslc_equiv_of_orbit (b : Bool) {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (h : SLCOrbit k r a k' r' a') :
    U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b k' r' a')) := by
  obtain ⟨t, s, ht, hs, h⟩ := h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hslc_step_smul b _ r a ht hs
  · exact Relation.EqvGen.trans _ _ _ (hslc_step_twist b _ r a)
      (hslc_step_smul b _ _ _ ht hs)
  · exact Relation.EqvGen.trans _ _ _ (hslc_step_rho b _ r a)
      (hslc_step_smul b _ _ _ ht hs)
  · exact Relation.EqvGen.trans _ _ _ (hslc_step_rho b _ r a)
      (Relation.EqvGen.trans _ _ _ (hslc_step_twist b _ _ _) (hslc_step_smul b _ _ _ ht hs))

/-- **Orbit data give declared-equivalent shapes** (any field): `SLCOrbit k r a k' r' a'`
implies `sqLinCub k r a ~ sqLinCub k' r' a'` under `U0DeclEquiv`. Project-local. -/
theorem u0DeclEquiv_of_slcOrbit {k k' : Fin 3} {r a r' a' : Fin 4 → K} (_hd : SLCData r a)
    (h : SLCOrbit k r a k' r' a') :
    U0DeclEquiv (evalP (sqLinCub k r a)) (evalP (sqLinCub k' r' a')) :=
  hslc_equiv_of_orbit false h

/-- **Orbit data give declared-equivalent inversion partners** (any field). Project-local. -/
theorem u0DeclEquiv_of_slcOrbit_cubFaceLin {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (_hd : SLCData r a) (h : SLCOrbit k r a k' r' a') :
    U0DeclEquiv (evalP (cubFaceLin k r a)) (evalP (cubFaceLin k' r' a')) :=
  hslc_equiv_of_orbit true h

private theorem hslc_recog_shp {b b'' : Bool} {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) {c : K} (hc : c ≠ 0) (h : C c * shp b'' k r a = shp b k' r' a') :
    k' = k ∧ ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ r' = t • r ∧ a' = s • a := by
  cases b <;> cases b''
  · exact slcOrbit_of_sqLinCub_eq hd hc h
  · exact absurd h (sqLinCub_ne_cubFaceLin hd hc)
  · exact absurd h (cubFaceLin_ne_sqLinCub hd hc)
  · exact slcOrbit_of_cubFaceLin_eq hd hc h

private theorem hslc_iff_shp [CharZero K] (b : Bool) {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) :
    U0DeclEquiv (evalP (shp b k r a)) (evalP (shp b k' r' a')) ↔ SLCOrbit k r a k' r' a' := by
  refine ⟨fun h ↦ ?_, hslc_equiv_of_orbit b⟩
  have h1 : evalP (C 1 * shp b k r a) = evalP (shp b k r a) := by rw [C_1, one_mul]
  rw [← h1] at h
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_slcFamily (k := k) (r := r) (a := a))
    (twistClosed_slcFamily hd) (hslc_shp_family one_ne_zero b (hslc_orbit_refl k r a)) h
  obtain ⟨t, ht, b1, k1, r1, a1, hb1, rfl⟩ := hslc_family_shp hR
  obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
  have hsign : SignHom (evalP (C κ * cubePull (cond e (rename (Symmetry.gen 2)
      (C t * shp b1 k1 r1 a1)) (C t * shp b1 k1 r1 a1)) (fun _ ↦ g))) :=
    hE ▸ hslc_signHom_shp b k' r' a'
  obtain ⟨c, b'', k'', r'', a'', hc, horb, heq⟩ := hslc_reduce hd hb1 ht hκ b1 e hg hsign
  rw [heq] at hE
  obtain ⟨rfl, u, v, hu, hv, rfl, rfl⟩ :=
    hslc_recog_shp (slcData_of_slcOrbit hd horb) hc hE.symm
  exact hslc_orbit_smul horb hu hv

/-- **The square kernel with cubic content modulo the declared relation** (characteristic
zero, both data): `sqLinCub k r a ~ sqLinCub k' r' a'` iff `SLCOrbit k r a k' r' a'`. No witness
hypothesis. Project-local; one kind of the reducible quartic list, not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqLinCub_iff [CharZero K] {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) (_hd' : SLCData r' a') :
    U0DeclEquiv (evalP (sqLinCub k r a)) (evalP (sqLinCub k' r' a')) ↔
      SLCOrbit k r a k' r' a' :=
  hslc_iff_shp false hd

/-- **The inversion partner modulo the declared relation** (characteristic zero, both data).
Project-local; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_cubFaceLin_iff [CharZero K] {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) (_hd' : SLCData r' a') :
    U0DeclEquiv (evalP (cubFaceLin k r a)) (evalP (cubFaceLin k' r' a')) ↔
      SLCOrbit k r a k' r' a' :=
  hslc_iff_shp true hd

end Iff

/-! ## Inversion inside the kind -/

section Inv

/-- **Inversion is a declared step given a pole witness** (any field): with a witness
`MobiusPoleWitness (evalP (sqLinCub k r a)) 0 1 v`, `sqLinCub k r a ~ cubFaceLin k r a`.
Project-local; existence of the witness is not claimed. -/
theorem u0DeclEquiv_sqLinCub_inv {k : Fin 3} {r a : Fin 4 → K} (_hd : SLCData r a)
    (hw : ∃ v, MobiusPoleWitness (evalP (sqLinCub k r a)) 0 1 v) :
    U0DeclEquiv (evalP (sqLinCub k r a)) (evalP (cubFaceLin k r a)) := by
  have h1 := u0DeclStep_cubePull_const (polyMA_sqLinCub k r a)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet]) hw
  rw [cubePull_anti_sqLinCub] at h1
  exact Relation.EqvGen.rel _ _ h1

/-- **Across the two shapes** (characteristic zero, both data, a pole witness):
`sqLinCub k r a ~ cubFaceLin k' r' a'` iff `SLCOrbit k r a k' r' a'`. Project-local; not
O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqLinCub_cubFaceLin_iff [CharZero K] {k k' : Fin 3} {r a r' a' : Fin 4 → K}
    (hd : SLCData r a) (hd' : SLCData r' a')
    (hw : ∃ v, MobiusPoleWitness (evalP (sqLinCub k r a)) 0 1 v) :
    U0DeclEquiv (evalP (sqLinCub k r a)) (evalP (cubFaceLin k' r' a')) ↔
      SLCOrbit k r a k' r' a' := by
  have hinv := u0DeclEquiv_sqLinCub_inv hd hw
  constructor
  · intro h
    exact (u0DeclEquiv_cubFaceLin_iff hd hd').mp
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hinv) h)
  · intro h
    exact Relation.EqvGen.trans _ _ _ hinv (u0DeclEquiv_of_slcOrbit_cubFaceLin hd h)

end Inv

end

end IntegrableSystems.CubeType.HomRedSqLinCub
