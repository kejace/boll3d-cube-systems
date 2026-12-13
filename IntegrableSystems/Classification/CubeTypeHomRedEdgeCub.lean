module

public import IntegrableSystems.Classification.CubeTypeHomRedVertexCub
public import IntegrableSystems.Classification.CubeTypeHomRedSqQuad

/-!
# The top-edge kernel with cubic content

Blueprint chapter `Classification_CubeTypeHomRedEdgeCub` (queue Q18, O2-E (b2)).

Scope: one kind of the reducible quartic list, the quartic forms `(p X_e + X₇) · C_f` with
`e ∈ {4,5,6}`, `p ≠ 0` and `C_f = ∑_{S} f_S X_S` a nonzero cubic form in the six slots
`U_e = univ \ {e, 7}` (top-edge kernel × cubic content); characteristic zero where stated. The data
condition `ECData` excludes exactly the stratum `p² = 1` with complement-(anti)symmetric content
(`EdgePal`), on which rigidity genuinely fails (`signHom_pull_palExample`). Not a classification of
reducible forms, not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedEdgeCub

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul
    parityPure_left_of_mul facePull_edgeKernel)
open IntegrableSystems.CubeType.HomRedVertexCub
  (cubSets cubPoly CubData chiS VCOrbit coeff_cubPoly rename_cubPoly cubData_of_vcOrbit)
open IntegrableSystems.CubeType.HomRedSqQuad (signHom_of_parityPure)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — edge quartics with cubic content -/

section Defs

/-- **The edge quartic with cubic content** `(p X_e + X₇) · cubPoly f`. Project-local (Q18). -/
def edgeCub (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  (C p * X e + X 7) * cubPoly f

/-- **The anti-diagonal cubic shape on `U_e`**: `∑_{S} f_S X_{U_e \ S}`. Project-local (Q18). -/
def antiCubOn (e : Fin 8) (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  ∑ S ∈ cubSets, C (f S) * ∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ S, X u

/-- **The anti-diagonal edge shape** `(X_e + p X₇) · antiCubOn e f`. Project-local (Q18). -/
def antiEdgeCub (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  (X e + C p * X 7) * antiCubOn e f

/-- **The complemented content** `f^*_S = f_{U_e \ S}` (zero on sets containing `e`).
Project-local (Q18). -/
def fstar (e : Fin 8) (f : Finset (Fin 8) → K) (S : Finset (Fin 8)) : K :=
  if e ∈ S then 0 else f (({e, 7}ᶜ : Finset (Fin 8)) \ S)

/-- **The pair sums** `E_T = ∑_{S ∈ 𝒯₃, T ⊆ S} f_S`. Project-local (Q18). -/
def pairE (f : Finset (Fin 8) → K) (T : Finset (Fin 8)) : K :=
  ∑ S ∈ cubSets.filter (T ⊆ ·), f S

/-- **Complement-(anti)symmetric content**: `f_{U_e \ S} = ε f_S` with `ε² = 1`.
Project-local (Q18). -/
def EdgePal (e : Fin 8) (f : Finset (Fin 8) → K) : Prop :=
  ∃ ε : K, ε ^ 2 = 1 ∧ ∀ S ∈ cubSets, e ∉ S → f (({e, 7}ᶜ : Finset (Fin 8)) \ S) = ε * f S

/-- **Edge data with cubic content**: `e ∈ {4,5,6}`, `p ≠ 0`, content supported in `U_e`, nonzero,
and off the stratum `p² = 1` with `EdgePal`. Project-local (Q18). -/
def ECData (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) : Prop :=
  (e = 4 ∨ e = 5 ∨ e = 6) ∧ p ≠ 0 ∧ (∀ S ∈ cubSets, e ∈ S → f S = 0) ∧ CubData f ∧
    ¬ (p ^ 2 = 1 ∧ EdgePal e f)

/-- **The four-element edge orbit**: scalar, checkerboard with `p ↦ -p`, reversal, and both.
Project-local (Q18). -/
def ECOrbit0 (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) (e' : Fin 8) (p' : K)
    (f' : Finset (Fin 8) → K) : Prop :=
  ∃ t : K, t ≠ 0 ∧
    ((e' = e ∧ p' = p ∧ ∀ S ∈ cubSets, f' S = t * f S) ∨
      (e' = e ∧ p' = -p ∧ ∀ S ∈ cubSets, f' S = t * (chiS S * f S)) ∨
      (e' = Symmetry.gen 2 e ∧ p' = p ∧ ∀ S ∈ cubSets, f' S = t * f (S.image (Symmetry.gen 2))) ∨
      (e' = Symmetry.gen 2 e ∧ p' = -p ∧
        ∀ S ∈ cubSets, f' S = t * (chiS S * f (S.image (Symmetry.gen 2)))))

/-- **The edge orbit with the inversion** `(p, f) ↦ (p⁻¹, f^*)`. Project-local (Q18). -/
def ECOrbit (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) (e' : Fin 8) (p' : K)
    (f' : Finset (Fin 8) → K) : Prop :=
  ECOrbit0 e p f e' p' f' ∨ ECOrbit0 e p⁻¹ (fstar e f) e' p' f'

/-- **The edge family with cubic content**. Project-local (Q18). -/
def ecFamily (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ e' p' f', ECOrbit e p f e' p' f' ∧ R = edgeCub e' p' f'

end Defs

section Helpers

private theorem hec_sub {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S ⊆ {7}ᶜ :=
  (mem_powersetCard.mp hS).1

private theorem hec_card {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S.card = 3 :=
  (mem_powersetCard.mp hS).2

private theorem hec_ne7 {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem hec_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hec_rho_seven : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl

private theorem hec_rho_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Symmetry.gen 2 e = 4 ∨ Symmetry.gen 2 e = 5 ∨ Symmetry.gen 2 e = 6 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem hec_card_edge {e : Fin 8} (he : e ≠ 7) :
    ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by
  rw [card_compl, card_pair he]; rfl

private theorem hec_subU {e : Fin 8} {S : Finset (Fin 8)} (hS : S ∈ cubSets) (heS : e ∉ S) :
    S ⊆ ({e, 7}ᶜ : Finset (Fin 8)) := by
  intro k hk
  have h7 := hec_sub hS hk
  simp only [mem_compl, mem_singleton] at h7
  simp only [mem_compl, mem_insert, mem_singleton, not_or]
  exact ⟨fun h ↦ heS (h ▸ hk), h7⟩

private theorem hec_compl_mem {e : Fin 8} (he : e ≠ 7) {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) :
    ({e, 7}ᶜ : Finset (Fin 8)) \ S ∈ cubSets ∧ e ∉ ({e, 7}ᶜ : Finset (Fin 8)) \ S := by
  refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, by simp⟩
  · intro k hk
    simp only [mem_sdiff, mem_compl, mem_insert, mem_singleton, not_or] at hk
    simp [hk.1.2]
  · rw [card_sdiff_of_subset (hec_subU hS heS), hec_card_edge he, hec_card hS]

private theorem hec_compl_compl {e : Fin 8} {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) :
    ({e, 7}ᶜ : Finset (Fin 8)) \ (({e, 7}ᶜ : Finset (Fin 8)) \ S) = S :=
  Finset.sdiff_sdiff_eq_self (hec_subU hS heS)

private theorem hec_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hec_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hec_polyMA_cubPoly (f : Finset (Fin 8) → K) : PolyMA (cubPoly f) := by
  refine hec_polyMA_sum _ _ fun S _ ↦ ?_
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) S
  rw [IntegrableSystems.CubeType.HomRedDecl.mono] at this
  exact hec_polyMA_C_mul this _

/-- With the support condition the cubic form lives in `U_e`. -/
private theorem hec_vars_cubPoly {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) : (cubPoly f).vars ⊆ {e, 7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S hS ↦ ?_)
  by_cases hf : f S = 0
  · simp [hf]
  have heS : e ∉ S := fun h ↦ hf (hsupp S hS h)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (hec_subU hS heS hs)

private theorem hec_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hec_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := hec_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem hec_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem hec_kernel_eq (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) =
      (C k11 * X e + C k7) * (C 1 * X 7 + C 0) + (C ke * X e + C k0) := by
  simp only [map_one, map_zero, one_mul, add_zero]; ring

private theorem hec_polyMA_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    PolyMA (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) := by
  rw [hec_kernel_eq]
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_mul_le v _ _).trans ?_)
    ((hec_degreeOf_affine v e ke k0).trans (by split_ifs <;> omega)))
  have h1 := hec_degreeOf_affine v e k11 k7
  have h2 := hec_degreeOf_affine v 7 (1 : K) 0
  by_cases hv : e = v
  · have : ¬ (7 : Fin 8) = v := fun h ↦ he (hv.trans h.symm)
    simp only [hv, this, ↓reduceIte] at h1 h2 ⊢
    omega
  · simp only [hv, ↓reduceIte] at h1
    split_ifs at h2 <;> omega

private theorem hec_vars_kernel (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).vars ⊆
      {e, 7} := by
  rw [hec_kernel_eq]
  refine (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset ?_ ?_))
    ((hec_vars_affine e ke k0).trans ?_))
  · exact (hec_vars_affine e k11 k7).trans (by simp)
  · exact (hec_vars_affine 7 1 0).trans (by simp)
  · simp

private theorem hec_edge_kernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K) = C 0 * X e * X 7 + C p * X e + C 1 * X 7 + C 0 := by
  simp

private theorem hec_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem hec_coeff_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K)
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
    rw [hec_sqExp_empty]; rfl
  rw [mul_assoc, hXX, hX e, hX 7, hC k0, C_mul_monomial, C_mul_monomial, C_mul_monomial,
    mul_one, mul_one, mul_one, hec_coeff_add, hec_coeff_add, hec_coeff_add, coeff_monomial,
    coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hec_union_inter {Y X T : Finset (Fin 8)} (hX : X ⊆ Y) (hT : T ⊆ Yᶜ) :
    (X ∪ T) ∩ Y = X ∧ (X ∪ T) ∩ Yᶜ = T := by
  constructor <;> ext k <;> simp only [mem_inter, mem_union, mem_compl] <;>
    have h1 := @hX k <;> have h2 := @hT k <;> simp only [mem_compl] at h2 <;> tauto

private theorem hec_coeff_kernel_mul {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hFv : F.vars ⊆ {e, 7}ᶜ) (k11 ke k7 k0 : K) {X' T : Finset (Fin 8)}
    (hX : X' ⊆ {e, 7}) (hT : T ⊆ {e, 7}ᶜ) :
    ((C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0) * F).coeff
        (Multiaffine.squarefreeExponent (X' ∪ T)) =
      (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent X') * F.coeff (Multiaffine.squarefreeExponent T) := by
  obtain ⟨e1, e2⟩ := hec_union_inter hX hT
  rw [coeff_mul_of_disjoint (hec_polyMA_kernel he _ _ _ _) hF (hec_vars_kernel e _ _ _ _) hFv
    disjoint_compl_right, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1,
    e2]

private theorem hec_kc_empty {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent ∅) = k0 := by
  rw [hec_coeff_kernel he]; simp

private theorem hec_kc_e {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {e}) = ke := by
  rw [hec_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {e} := fun h ↦ by
    have : (7 : Fin 8) ∈ ({e} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this).symm
  have h2 : ({7} : Finset (Fin 8)) ≠ {e} := fun h ↦ he (singleton_injective h).symm
  simp [h1, h2]

private theorem hec_kc_7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {7}) = k7 := by
  rw [hec_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {7} := fun h ↦ by
    have : e ∈ ({7} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this)
  have h2 : ({e} : Finset (Fin 8)) ≠ {7} := fun h ↦ he (singleton_injective h)
  simp [h1, h2]

private theorem hec_kc_e7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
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
  rw [hec_coeff_kernel he]
  simp [h1, h2, h3]

private theorem hec_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hec_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

private theorem hec_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hec_chiS_sq (S : Finset (Fin 8)) : (chiS S : K) * chiS S = 1 := by
  rw [chiS, ← prod_mul_distrib]
  exact prod_eq_one fun k _ ↦ hec_chi_sq k

private theorem hec_chiS_ne_zero (S : Finset (Fin 8)) : (chiS S : K) ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ ↦ hec_chi_ne_zero k

private theorem hec_rho_injOn (S : Finset (Fin 8)) :
    Set.InjOn (Symmetry.gen 2 : Fin 8 → Fin 8) S :=
  fun _ _ _ _ h ↦ (Symmetry.gen 2).injective h

private theorem hec_chiS_rho (S : Finset (Fin 8)) :
    (chiS (S.image (Symmetry.gen 2)) : K) = chiS S := by
  rw [chiS, prod_image (hec_rho_injOn S), chiS]
  exact prod_congr rfl fun k _ ↦ hec_chi_rho k

private theorem hec_mem_image_rho (A : Finset (Fin 8)) (k : Fin 8) :
    k ∈ A.image (Symmetry.gen 2) ↔ Symmetry.gen 2 k ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    rwa [hec_rho_rho]
  · intro h
    exact mem_image.mpr ⟨_, h, hec_rho_rho k⟩

private theorem hec_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  ext k; rw [hec_mem_image_rho, hec_mem_image_rho, hec_rho_rho]

private theorem hec_image_mem {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    S.image (Symmetry.gen 2) ∈ cubSets := by
  rw [cubSets, mem_powersetCard] at hS ⊢
  refine ⟨?_, by rw [card_image_of_injective _ (Symmetry.gen 2).injective, hS.2]⟩
  intro k hk
  rw [hec_mem_image_rho] at hk
  have := hS.1 hk
  simp only [mem_compl, mem_singleton] at this ⊢
  intro h; apply this; rw [h]; rfl

private theorem hec_image_sdiff (e : Fin 8) (S : Finset (Fin 8)) :
    (({Symmetry.gen 2 e, 7}ᶜ : Finset (Fin 8)) \ S.image (Symmetry.gen 2)).image
      (Symmetry.gen 2) = ({e, 7}ᶜ : Finset (Fin 8)) \ S := by
  ext k
  rw [hec_mem_image_rho]
  simp only [mem_sdiff, mem_compl, mem_insert, mem_singleton, hec_mem_image_rho, hec_rho_rho]
  have h1 : Symmetry.gen 2 k = Symmetry.gen 2 e ↔ k = e := (Symmetry.gen 2).injective.eq_iff
  have h2 : Symmetry.gen 2 k = 7 ↔ k = 7 := by
    rw [← hec_rho_seven]; exact (Symmetry.gen 2).injective.eq_iff
  rw [h1, h2]

/-- `∏_{u ∈ U_e} χ_u = -1` for `e ∈ {4,5,6}`. -/
private theorem hec_prod_U_chi {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    ∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), (checkerboard u : K) = -1 := by
  have he7 := hec_ne7 he
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have huniv : ∏ u, (checkerboard u : K) = 1 := by
    simp [Fin.prod_univ_eight, checkerboard]
  have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
  have h := prod_compl_mul_prod ({e, 7} : Finset (Fin 8)) (fun u ↦ (checkerboard u : K))
  rw [prod_pair he7, hce, hc7, huniv] at h
  linear_combination -h

/-- `χ(U_e \ S) = -χ(S)` for `S ⊆ U_e`, `e ∈ {4,5,6}`. -/
private theorem hec_chiS_sdiff {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {S : Finset (Fin 8)}
    (hS : S ⊆ ({e, 7}ᶜ : Finset (Fin 8))) :
    (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) = -chiS S := by
  have h2 : (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) * chiS S = -1 := by
    rw [chiS, chiS, prod_sdiff hS, hec_prod_U_chi he]
  linear_combination (chiS S : K) * h2 -
    (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) * hec_chiS_sq (K := K) S

end Helpers

/-! ## Elementary facts -/

section Basic

/-- **The coefficient of `X₇ X_S`** in an edge quartic is `f_S` (`S ∈ 𝒯₃`, `e ∉ S`, support
condition). Any field. Project-local. -/
theorem coeff_edgeCub_seven {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) :
    (edgeCub e p f).coeff (Multiaffine.squarefreeExponent ({7} ∪ S)) = f S := by
  rw [edgeCub, hec_edge_kernel, hec_coeff_kernel_mul he (hec_polyMA_cubPoly f)
    (hec_vars_cubPoly hsupp) _ _ _ _ (by simp) (hec_subU hS heS), hec_kc_7 he, coeff_cubPoly,
    if_pos hS, one_mul]

/-- **The coefficient of `X_e X_S`** in an edge quartic is `p f_S` (`S ∈ 𝒯₃`, `e ∉ S`, support
condition). Any field. Project-local. -/
theorem coeff_edgeCub_edge {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) :
    (edgeCub e p f).coeff (Multiaffine.squarefreeExponent ({e} ∪ S)) = p * f S := by
  rw [edgeCub, hec_edge_kernel, hec_coeff_kernel_mul he (hec_polyMA_cubPoly f)
    (hec_vars_cubPoly hsupp) _ _ _ _ (by simp) (hec_subU hS heS), hec_kc_e he, coeff_cubPoly,
    if_pos hS]

/-- **Edge quartics with cubic content are multi-affine** (`e ≠ 7`, support condition).
Project-local. -/
theorem polyMA_edgeCub {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) : PolyMA (edgeCub e p f) := by
  rw [edgeCub, hec_edge_kernel]
  exact polyMA_mul_of_disjoint (hec_polyMA_kernel he _ _ _ _) (hec_polyMA_cubPoly f)
    (hec_vars_kernel e _ _ _ _) (hec_vars_cubPoly hsupp) disjoint_compl_right

/-- **Edge quartics are sign-homogeneous** (`ε = 1`; homogeneous of degree four). Project-local. -/
theorem signHom_edgeCub (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) :
    SignHom (evalP (edgeCub e p f)) := by
  refine ⟨1, fun x ↦ ?_⟩
  simp only [evalP, edgeCub, cubPoly, map_mul, map_add, map_sum, eval_X, mul_sum, eval_C,
    map_prod]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_neg, hec_card hS]
  ring

/-- **Renaming by the reversal**: `rename ρ (edgeCub e p f) = edgeCub (ρ e) p (f ∘ ρ)`.
Any field. Project-local. -/
theorem rename_edgeCub (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) :
    rename (Symmetry.gen 2) (edgeCub e p f) =
      edgeCub (Symmetry.gen 2 e) p fun S ↦ f (S.image (Symmetry.gen 2)) := by
  rw [edgeCub, map_mul, rename_cubPoly, edgeCub]
  simp only [map_add, map_mul, rename_C, rename_X, hec_rho_seven]

/-- **The checkerboard twist of an edge quartic** (`e ∈ {4,5,6}`):
`twist χ (edgeCub e p f) = edgeCub e (-p) f^{-χ}`, `f^{-χ}_S = -χ(S) f_S`. Any field.
Project-local. -/
theorem twist_edgeCub {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    (f : Finset (Fin 8) → K) :
    twist checkerboard (evalP (edgeCub e p f)) =
      evalP (edgeCub e (-p) fun S ↦ -(chiS S * f S)) := by
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
  funext x
  simp only [twist, evalP, edgeCub, cubPoly, map_mul, map_add, map_sum, eval_X, mul_sum, eval_C,
    map_prod, hce, hc7, chiS, map_neg]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prod_mul_distrib]
  ring

end Basic

/-! ## Face pullbacks of edge quartics -/

section Pull

private theorem hec_facePull_sum {ι : Type*} (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K) :
    facePull U μ (∑ i ∈ I, F i) = ∑ i ∈ I, facePull U μ (F i) := by
  simp only [facePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem hec_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

private theorem hec_cubPoly_monomial (f : Finset (Fin 8) → K) :
    cubPoly f = ∑ S ∈ cubSets, monomial (Multiaffine.squarefreeExponent S) (f S) := by
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

/-- **Face pullback of the cubic form on `U_e`** by a common datum (support condition):
`∑_{S} f_S ∏_{S} (αX+β) ∏_{U_e \ S} (γX+δ)`. Any field. Project-local. -/
theorem facePull_cubPoly_edge {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (α β γ δ : K) :
    facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f) =
      ∑ S ∈ cubSets, C (f S) * (∏ k ∈ S, (C α * X k + C β)) *
        ∏ k ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ S, (C γ * X k + C δ) := by
  rw [hec_cubPoly_monomial, hec_facePull_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hf : f S = 0
  · rw [hf, monomial_zero]; simp [facePull]
  · exact hec_facePull_monomial (hec_subU hS fun h ↦ hf (hsupp S hS h)) _ _

private theorem hec_polyMA_edgeKernel {e : Fin 8} (he : e ≠ 7) (p : K) :
    PolyMA (C p * X e + X 7 : MvPolynomial (Fin 8) K) := by
  rw [hec_edge_kernel]; exact hec_polyMA_kernel he _ _ _ _

private theorem hec_vars_edgeKernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K).vars ⊆ {e, 7} := by
  rw [hec_edge_kernel]; exact hec_vars_kernel e _ _ _ _

/-- **Edge pullbacks via the face pullback**: `cubePull (edgeCub e p f) g = K_g · F` with the edge
kernel `K_g` of `facePull_edgeKernel` and `F = facePull U_e g (cubPoly f)` (support condition).
Any field. Project-local. -/
theorem cubePull_edgeCub_facePull {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (α β γ δ : K) :
    cubePull (edgeCub e p f) (fun _ ↦ (α, β, γ, δ)) =
      (C ((p + 1) * α * γ) * X e * X 7 + C (p * α * δ + β * γ) * X e +
        C (p * β * γ + α * δ) * X 7 + C ((p + 1) * β * δ)) *
        facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f) := by
  rw [edgeCub, cubePull_mul_of_disjoint (hec_polyMA_edgeKernel he p) (hec_polyMA_cubPoly f)
    (hec_vars_edgeKernel e p) (hec_vars_cubPoly hsupp) disjoint_compl_right,
    union_compl, compl_univ, prod_empty, mul_one, facePull_edgeKernel he]

private theorem hec_card_compl {e : Fin 8} (he : e ≠ 7) {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) : (({e, 7}ᶜ : Finset (Fin 8)) \ S).card = 3 := by
  rw [card_sdiff_of_subset (hec_subU hS heS), hec_card_edge he, hec_card hS]

private theorem hec_facePull_diag {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (α δ : K) :
    facePull {e, 7}ᶜ (fun _ ↦ (α, 0, 0, δ)) (cubPoly f) = C (α ^ 3 * δ ^ 3) * cubPoly f := by
  rw [facePull_cubPoly_edge hsupp, cubPoly, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hf : f S = 0
  · simp [hf]
  have hc := hec_card_compl he hS fun h ↦ hf (hsupp S hS h)
  simp only [map_zero, zero_mul, zero_add, add_zero]
  rw [prod_mul_distrib, prod_const, prod_const, hec_card hS, hc]
  simp only [map_mul, map_pow]
  ring

private theorem hec_facePull_anti {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (β γ : K) :
    facePull {e, 7}ᶜ (fun _ ↦ (0, β, γ, 0)) (cubPoly f) = C (β ^ 3 * γ ^ 3) * antiCubOn e f := by
  rw [facePull_cubPoly_edge hsupp, antiCubOn, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hf : f S = 0
  · simp [hf]
  have hc := hec_card_compl he hS fun h ↦ hf (hsupp S hS h)
  simp only [map_zero, zero_mul, zero_add, add_zero]
  rw [prod_mul_distrib, prod_const, prod_const, hec_card hS, hc]
  simp only [map_mul, map_pow]
  ring

/-- **Diagonal edge pullback**: `cubePull (edgeCub e p f) (α, 0, 0, δ) = α⁴ δ⁴ · edgeCub e p f`
(support condition). Any field. Project-local. -/
theorem cubePull_edgeCub_diag {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (α δ : K) :
    cubePull (edgeCub e p f) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 4 * δ ^ 4) * edgeCub e p f := by
  rw [cubePull_edgeCub_facePull he p hsupp, hec_facePull_diag he hsupp, edgeCub]
  simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero]
  simp only [map_mul, map_pow]
  ring

/-- **Scaled anti-diagonal edge pullback**: `cubePull (edgeCub e p f) (0, β, γ, 0) =
β⁴ γ⁴ · antiEdgeCub e p f` (support condition). Any field. Project-local. -/
theorem cubePull_edgeCub_antiScaled {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (β γ : K) :
    cubePull (edgeCub e p f) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 4 * γ ^ 4) * antiEdgeCub e p f := by
  rw [cubePull_edgeCub_facePull he p hsupp, hec_facePull_anti he hsupp, antiEdgeCub]
  simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero]
  simp only [map_mul, map_pow]
  ring

/-- **The anti-diagonal edge pullback**: `cubePull (edgeCub e p f) (0, 1, 1, 0) =
antiEdgeCub e p f` (support condition). Any field. Project-local. -/
theorem cubePull_edgeCub_anti {e : Fin 8} (he : e ≠ 7) {p : K} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) :
    cubePull (edgeCub e p f) (fun _ ↦ ((0 : K), 1, 1, 0)) = antiEdgeCub e p f := by
  rw [cubePull_edgeCub_antiScaled he p hsupp 1 1]
  simp

/-- `antiCubOn e f = cubPoly (fstar e f)` under the support condition. -/
private theorem hec_antiCubOn_eq {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) : antiCubOn e f = cubPoly (fstar e f) := by
  have h1 : antiCubOn e f = ∑ S ∈ cubSets.filter (fun S ↦ e ∉ S),
      C (f S) * ∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ S, X u := by
    rw [antiCubOn]
    refine (sum_filter_of_ne fun S hS hne ↦ ?_).symm
    intro h; exact hne (by rw [hsupp S hS h, C_0, zero_mul])
  have h2 : cubPoly (fstar e f) = ∑ S ∈ cubSets.filter (fun S ↦ e ∉ S),
      C (fstar e f S) * ∏ s ∈ S, X s := by
    rw [cubPoly]
    refine (sum_filter_of_ne fun S _ hne ↦ ?_).symm
    intro h; exact hne (by simp [fstar, h])
  rw [h1, h2]
  refine sum_nbij' (fun S ↦ ({e, 7}ᶜ : Finset (Fin 8)) \ S)
    (fun S ↦ ({e, 7}ᶜ : Finset (Fin 8)) \ S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, heS⟩ := mem_filter.mp hS
    exact mem_filter.mpr (hec_compl_mem he hS heS)
  · intro S hS
    obtain ⟨hS, heS⟩ := mem_filter.mp hS
    exact mem_filter.mpr (hec_compl_mem he hS heS)
  · intro S hS
    obtain ⟨hS, heS⟩ := mem_filter.mp hS
    exact hec_compl_compl hS heS
  · intro S hS
    obtain ⟨hS, heS⟩ := mem_filter.mp hS
    exact hec_compl_compl hS heS
  · intro S hS
    obtain ⟨hS, heS⟩ := mem_filter.mp hS
    simp only [fstar, if_neg (hec_compl_mem he hS heS).2, hec_compl_compl hS heS]

/-- **The anti-diagonal shape is an edge quartic**: `antiEdgeCub e p f = p · edgeCub e p⁻¹ f^*`
(`p ≠ 0`, support condition). Any field. Project-local. -/
theorem antiEdgeCub_eq {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {p : K} (hp : p ≠ 0)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) :
    antiEdgeCub e p f = C p * edgeCub e p⁻¹ (fstar e f) := by
  have hk : (X e + C p * X 7 : MvPolynomial (Fin 8) K) = C p * (C p⁻¹ * X e + X 7) := by
    rw [mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hp, C_1, one_mul]
  rw [antiEdgeCub, hec_antiCubOn_eq (hec_ne7 he) hsupp, edgeCub, ← mul_assoc, hk]

end Pull

/-! ## The orbit preserves the data -/

section Orbit

private theorem hec_pal_smul {e : Fin 8} (he : e ≠ 7) {f f' : Finset (Fin 8) → K} {t : K}
    (ht : t ≠ 0) (h1 : ∀ S ∈ cubSets, f' S = t * f S) (hP : EdgePal e f') : EdgePal e f := by
  obtain ⟨ε, hε, H⟩ := hP
  refine ⟨ε, hε, fun S hS heS ↦ ?_⟩
  have h := H S hS heS
  rw [h1 _ (hec_compl_mem he hS heS).1, h1 S hS] at h
  have : t * (f (({e, 7}ᶜ : Finset (Fin 8)) \ S) - ε * f S) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht)

private theorem hec_pal_chi {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6)
    {f f' : Finset (Fin 8) → K} {t : K} (ht : t ≠ 0)
    (h1 : ∀ S ∈ cubSets, f' S = t * (chiS S * f S)) (hP : EdgePal e f') : EdgePal e f := by
  have he := hec_ne7 he3
  obtain ⟨ε, hε, H⟩ := hP
  refine ⟨-ε, by rw [neg_sq]; exact hε, fun S hS heS ↦ ?_⟩
  have h := H S hS heS
  rw [h1 _ (hec_compl_mem he hS heS).1, h1 S hS, hec_chiS_sdiff he3 (hec_subU hS heS)] at h
  have : (t * chiS S) * (f (({e, 7}ᶜ : Finset (Fin 8)) \ S) - -ε * f S) = 0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
    (mul_ne_zero ht (hec_chiS_ne_zero S)))

private theorem hec_pal_rho {e : Fin 8} (he : e ≠ 7) {f f' : Finset (Fin 8) → K} {t : K}
    (ht : t ≠ 0) (h1 : ∀ S ∈ cubSets, f' S = t * f (S.image (Symmetry.gen 2)))
    (hP : EdgePal (Symmetry.gen 2 e) f') : EdgePal e f := by
  obtain ⟨ε, hε, H⟩ := hP
  refine ⟨ε, hε, fun S hS heS ↦ ?_⟩
  have hS' := hec_image_mem hS
  have heS' : Symmetry.gen 2 e ∉ S.image (Symmetry.gen 2) := by
    rw [hec_mem_image_rho, hec_rho_rho]; exact heS
  have hρe : Symmetry.gen 2 e ≠ 7 := fun h ↦ he (by rw [← hec_rho_rho e, h]; rfl)
  have h := H _ hS' heS'
  rw [h1 _ (hec_compl_mem hρe hS' heS').1, h1 _ hS', hec_image_sdiff, hec_image_image] at h
  have : t * (f (({e, 7}ᶜ : Finset (Fin 8)) \ S) - ε * f S) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht)

private theorem hec_pal_fstar {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hP : EdgePal e (fstar e f)) : EdgePal e f := by
  obtain ⟨ε, hε, H⟩ := hP
  refine ⟨ε, hε, fun S hS heS ↦ ?_⟩
  obtain ⟨_, hec⟩ := hec_compl_mem he hS heS
  have h := H S hS heS
  simp only [fstar, if_neg hec, if_neg heS, hec_compl_compl hS heS] at h
  linear_combination (-ε) * h - f (({e, 7}ᶜ : Finset (Fin 8)) \ S) * hε

private theorem hec_ecData_fstar {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECData e p f) : ECData e p⁻¹ (fstar e f) := by
  obtain ⟨he3, hp, hsupp, ⟨S, hS, hfS⟩, hns⟩ := hd
  have he := hec_ne7 he3
  have heS : e ∉ S := fun h ↦ hfS (hsupp S hS h)
  obtain ⟨hc, hec⟩ := hec_compl_mem he hS heS
  refine ⟨he3, inv_ne_zero hp, fun T _ hT ↦ by simp [fstar, hT], ⟨_, hc, ?_⟩,
    fun ⟨h1, h2⟩ ↦ hns ⟨?_, hec_pal_fstar he h2⟩⟩
  · rw [fstar, if_neg hec, hec_compl_compl hS heS]; exact hfS
  · rw [inv_pow] at h1; exact inv_eq_one.mp h1

private theorem hec_ecData_orbit0 {e e' : Fin 8} {p p' : K} {f f' : Finset (Fin 8) → K}
    (hd : ECData e p f) (h : ECOrbit0 e p f e' p' f') : ECData e' p' f' := by
  obtain ⟨he3, hp, hsupp, hcd, hns⟩ := hd
  have he := hec_ne7 he3
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨he3, hp, fun S hS heS ↦ by rw [h1 S hS, hsupp S hS heS, mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inl h1⟩, fun ⟨a, b⟩ ↦ hns ⟨a, hec_pal_smul he ht h1 b⟩⟩
  · exact ⟨he3, neg_ne_zero.mpr hp,
      fun S hS heS ↦ by rw [h1 S hS, hsupp S hS heS, mul_zero, mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inl h1)⟩,
      fun ⟨a, b⟩ ↦ hns ⟨by rwa [neg_sq] at a, hec_pal_chi he3 ht h1 b⟩⟩
  · exact ⟨hec_rho_edge he3, hp, fun S hS heS ↦ by
        rw [h1 S hS, hsupp _ (hec_image_mem hS) (by rwa [hec_mem_image_rho]), mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inr (Or.inl h1))⟩,
      fun ⟨a, b⟩ ↦ hns ⟨a, hec_pal_rho he ht h1 b⟩⟩
  · exact ⟨hec_rho_edge he3, neg_ne_zero.mpr hp, fun S hS heS ↦ by
        rw [h1 S hS, hsupp _ (hec_image_mem hS) (by rwa [hec_mem_image_rho]), mul_zero,
          mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inr (Or.inr h1))⟩,
      fun ⟨a, b⟩ ↦ hns ⟨by rwa [neg_sq] at a, hec_pal_rho he one_ne_zero
        (fun S _ ↦ (one_mul _).symm) (hec_pal_chi (hec_rho_edge he3) ht h1 b)⟩⟩

/-- **`ECOrbit` preserves `ECData`**. Any field. Project-local. -/
theorem ecData_of_ecOrbit {e e' : Fin 8} {p p' : K} {f f' : Finset (Fin 8) → K}
    (hd : ECData e p f) (h : ECOrbit e p f e' p' f') : ECData e' p' f' :=
  h.elim (hec_ecData_orbit0 hd) (hec_ecData_orbit0 (hec_ecData_fstar hd))

end Orbit

/-! ## Project-local Mathlib supplement — the pair certificate -/

section Cert

/-- The pair weights `λ = (2, -1, 2)`, indexed by `|T ∩ S|`. -/
private def hecLam : ℕ → K
  | 0 => 2
  | 1 => -1
  | _ => 2

private theorem hecLam0 : (hecLam 0 : K) = 2 := rfl
private theorem hecLam1 : (hecLam 1 : K) = -1 := rfl
private theorem hecLam2 : (hecLam 2 : K) = 2 := rfl
private theorem hecLam3 : (hecLam 3 : K) = 2 := rfl

/-- The two-subsets of a three-set `S' ⊆ U` are the `S'.erase w`, `w ∈ S'`. -/
private theorem hec_pairs {U S' : Finset (Fin 8)} (hS'U : S' ⊆ U) (hc : S'.card = 3) :
    (U.powersetCard 2).filter (· ⊆ S') = S'.image (fun w ↦ S'.erase w) := by
  ext T
  simp only [mem_filter, mem_powersetCard, mem_image]
  constructor
  · rintro ⟨⟨-, hT2⟩, hTS⟩
    have h1 : (S' \ T).card = 1 := by rw [card_sdiff_of_subset hTS, hc, hT2]
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    have hwS : w ∈ S' \ T := hw ▸ mem_singleton_self w
    refine ⟨w, (mem_sdiff.mp hwS).1, ?_⟩
    ext k
    simp only [mem_erase]
    constructor
    · rintro ⟨hkw, hk⟩
      by_contra hkT
      have h2 : k ∈ S' \ T := mem_sdiff.mpr ⟨hk, hkT⟩
      rw [hw] at h2
      exact hkw (mem_singleton.mp h2)
    · intro hk
      refine ⟨fun h ↦ ?_, hTS hk⟩
      subst h
      exact (mem_sdiff.mp hwS).2 hk
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨(erase_subset w S').trans hS'U, by rw [card_erase_of_mem hw, hc]⟩, erase_subset w S'⟩

/-- The column sums of the pair certificate. -/
private theorem hec_col {U S S' : Finset (Fin 8)} (hU : U.card = 6) (hSU : S ⊆ U)
    (hc : S.card = 3) (hS'U : S' ⊆ U) (hc' : S'.card = 3) :
    ∑ T ∈ (U.powersetCard 2).filter (· ⊆ S'), (hecLam (T ∩ S).card : K) =
      (if S' = S then 6 else 0) + (if S' = U \ S then 6 else 0) := by
  have hinj : Set.InjOn (fun w ↦ S'.erase w) ↑S' := by
    intro w _ w' hw' h
    simp only at h
    by_contra hne
    have h1 : w' ∈ S'.erase w := mem_erase.mpr ⟨Ne.symm hne, hw'⟩
    rw [h] at h1
    exact (mem_erase.mp h1).1 rfl
  rw [hec_pairs hS'U hc', sum_image hinj]
  have e : ∀ w ∈ S', (hecLam (S'.erase w ∩ S).card : K) =
      if w ∈ S then hecLam ((S' ∩ S).card - 1) else hecLam (S' ∩ S).card := by
    intro w hw
    rw [erase_inter]
    split_ifs with h
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hw, h⟩)]
    · rw [erase_eq_of_notMem (fun h' ↦ h (mem_inter.mp h').2)]
  rw [sum_congr rfl e, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hA : (S'.filter (· ∈ S)).card = (S' ∩ S).card := by rw [filter_mem_eq_inter]
  have hAB := card_filter_add_card_filter_not (s := S') (p := (· ∈ S))
  rw [hA, hc'] at hAB
  have hSS : S' = S ↔ (S' ∩ S).card = 3 := by
    constructor
    · rintro rfl; rw [inter_self, hc]
    · intro h
      have e1 : S' ∩ S = S' := eq_of_subset_of_card_le inter_subset_left (by rw [h, hc'])
      have e2 : S' ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by rw [h, hc])
      exact e1.symm.trans e2
  have hSc : S' = U \ S ↔ (S' ∩ S).card = 0 := by
    constructor
    · rintro rfl
      rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
      exact sdiff_disjoint
    · intro h
      rw [card_eq_zero, ← disjoint_iff_inter_eq_empty] at h
      have hsub : S' ⊆ U \ S := subset_sdiff.mpr ⟨hS'U, h⟩
      refine eq_of_subset_of_card_le hsub ?_
      rw [card_sdiff_of_subset hSU, hU, hc, hc']
  have hj3 : (S' ∩ S).card ≤ 3 := hc' ▸ card_le_card inter_subset_left
  have hB : (S'.filter (fun w ↦ ¬ w ∈ S)).card = 3 - (S' ∩ S).card := by omega
  rw [hB, hA]
  simp only [hSS, hSc]
  obtain ⟨j, hj⟩ : ∃ j, (S' ∩ S).card = j := ⟨_, rfl⟩
  rw [hj] at hj3 ⊢
  interval_cases j <;> simp [hecLam0, hecLam1, hecLam2, hecLam3] <;> norm_num

/-- The pointwise weight of a pair `T ⊆ U`. -/
private theorem hec_weight {U S T : Finset (Fin 8)} (hTU : T ⊆ U) (hT : T.card = 2) (x : K) :
    2 * (if T ⊆ S then x else 0) + 2 * (if T ⊆ U \ S then x else 0) -
      (if (T ∩ S).card = 1 then x else 0) = hecLam (T ∩ S).card * x := by
  have hj2 : (T ∩ S).card ≤ 2 := hT ▸ card_le_card inter_subset_left
  have i1 : T ⊆ S ↔ (T ∩ S).card = 2 := by
    constructor
    · intro h; rw [inter_eq_left.mpr h, hT]
    · intro h
      exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by rw [h, hT]))
  have i2 : T ⊆ U \ S ↔ (T ∩ S).card = 0 := by
    rw [subset_sdiff, card_eq_zero, ← disjoint_iff_inter_eq_empty]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTU, h⟩⟩
  simp only [i1, i2]
  obtain ⟨j, hj⟩ : ∃ j, (T ∩ S).card = j := ⟨_, rfl⟩
  rw [hj] at hj2 ⊢
  interval_cases j <;> simp [hecLam0, hecLam1, hecLam2] <;> ring

/-- **The pair certificate**: for `e ∈ {4,5,6}`, the support condition and a three-set
`S ⊆ U_e`, `6 (f_S + f_{S^c}) = 2 ∑_{T ⊆ S} E_T + 2 ∑_{T ⊆ S^c} E_T - ∑_{|T ∩ S| = 1} E_T` (pairs
`T ⊆ U_e`). A linear identity; any field. Project-local (Q18). -/
theorem pair_certificate {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) :
    6 * (f S + f (({e, 7}ᶜ : Finset (Fin 8)) \ S)) =
      2 * ∑ T ∈ S.powersetCard 2, pairE f T +
        2 * ∑ T ∈ (({e, 7}ᶜ : Finset (Fin 8)) \ S).powersetCard 2, pairE f T -
        ∑ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2).filter (fun T ↦ (T ∩ S).card = 1),
          pairE f T := by
  have he7 := hec_ne7 he
  set U : Finset (Fin 8) := {e, 7}ᶜ with hUdef
  have hSU : S ⊆ U := hec_subU hS heS
  have hU6 : U.card = 6 := hec_card_edge he7
  have hfilt : ∀ A : Finset (Fin 8), A ⊆ U →
      (U.powersetCard 2).filter (· ⊆ A) = A.powersetCard 2 := by
    intro A hA
    ext T
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, h2⟩, h⟩; exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨⟨h.trans hA, h2⟩, h⟩
  rw [← hfilt S hSU, ← hfilt (U \ S) sdiff_subset, sum_filter, sum_filter, sum_filter, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have hpt : ∀ T ∈ U.powersetCard 2,
      2 * (if T ⊆ S then pairE f T else 0) + 2 * (if T ⊆ U \ S then pairE f T else 0) -
        (if (T ∩ S).card = 1 then pairE f T else 0) = hecLam (T ∩ S).card * pairE f T := by
    intro T hT
    obtain ⟨hTU, hT2⟩ := mem_powersetCard.mp hT
    exact hec_weight hTU hT2 _
  rw [sum_congr rfl hpt]
  simp only [pairE, mul_sum, sum_filter]
  rw [sum_comm]
  have hcol : ∀ S' ∈ cubSets, (∑ T ∈ U.powersetCard 2,
      (hecLam (T ∩ S).card : K) * if T ⊆ S' then f S' else 0) =
      (if S' = S then 6 * f S' else 0) + (if S' = U \ S then 6 * f S' else 0) := by
    intro S' hS'
    by_cases heS' : e ∈ S'
    · have h0 := hsupp S' hS' heS'
      have n1 : S' ≠ S := fun h ↦ heS (h ▸ heS')
      have n2 : S' ≠ U \ S := fun h ↦ (hec_compl_mem he7 hS heS).2 (h ▸ heS')
      simp [h0, n1, n2]
    · have hc := hec_col (K := K) hU6 hSU (hec_card hS) (hec_subU hS' heS') (hec_card hS')
      rw [sum_filter] at hc
      have e1 : (∑ T ∈ U.powersetCard 2,
          (hecLam (T ∩ S).card : K) * if T ⊆ S' then f S' else 0) =
          (∑ T ∈ U.powersetCard 2, if T ⊆ S' then (hecLam (T ∩ S).card : K) else 0) * f S' := by
        rw [sum_mul]
        refine sum_congr rfl fun T _ ↦ ?_
        split_ifs <;> simp
      rw [e1, hc]
      split_ifs <;> ring
  rw [sum_congr rfl hcol, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos hS,
    if_pos (hec_compl_mem he7 hS heS).1]
  ring

/-- **The certificate kills the pair sums**: over characteristic zero, if `E_T = 0` for all pairs
`T ⊆ U_e`, then `f_{S^c} = -f_S` on the three-sets of `U_e`, so `EdgePal e f` (`ε = -1`).
Project-local (Q18). -/
theorem edgePal_of_pairE_eq_zero [CharZero K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (h : ∀ T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2, pairE f T = 0) : EdgePal e f := by
  refine ⟨-1, by norm_num, fun S hS heS ↦ ?_⟩
  have c := pair_certificate he hsupp hS heS
  have z1 : ∑ T ∈ S.powersetCard 2, pairE f T = 0 := sum_eq_zero fun T hT ↦
    h T (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hT).1.trans (hec_subU hS heS),
      (mem_powersetCard.mp hT).2⟩)
  have z2 : ∑ T ∈ (({e, 7}ᶜ : Finset (Fin 8)) \ S).powersetCard 2, pairE f T = 0 :=
    sum_eq_zero fun T hT ↦ h T (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hT).1.trans
      sdiff_subset, (mem_powersetCard.mp hT).2⟩)
  have z3 : ∑ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2).filter
      (fun T ↦ (T ∩ S).card = 1), pairE f T = 0 :=
    sum_eq_zero fun T hT ↦ h T (mem_filter.mp hT).1
  rw [z1, z2, z3] at c
  have h6 : (6 : K) ≠ 0 := by norm_num
  have h0 : (6 : K) * (f (({e, 7}ᶜ : Finset (Fin 8)) \ S) + f S) = 0 := by linear_combination c
  linear_combination (mul_eq_zero.mp h0).resolve_left h6

end Cert

/-! ## Project-local Mathlib supplement — parity of the content pullback -/

section Content

/-- The value of the content pullback at the point `-δ/γ` on `W`, `δ/γ` on `U_e \ W`. -/
private theorem hec_eval_y {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {α β γ δ : K} (hγ : γ ≠ 0) {W : Finset (Fin 8)}
    (hW : W ∈ cubSets) (heW : e ∉ W) :
    eval (fun k ↦ if k ∈ W then -(δ / γ) else if k ∈ ({e, 7}ᶜ : Finset (Fin 8)) then δ / γ else 0)
        (facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f)) =
      f W * ((α * -(δ / γ) + β) ^ 3 * (2 * δ) ^ 3) := by
  rw [facePull_cubPoly_edge hsupp]
  simp only [map_sum, map_mul, map_prod, map_add, eval_C, eval_X]
  rw [sum_eq_single W]
  · rw [prod_congr rfl (g := fun _ ↦ α * -(δ / γ) + β) (fun k hk ↦ by rw [if_pos hk]),
      prod_const, hec_card hW,
      prod_congr rfl (g := fun _ ↦ 2 * δ) (fun k hk ↦ by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hk
        rw [if_neg h2, if_pos h1]; field_simp; ring),
      prod_const, hec_card_compl he hW heW]
    ring
  · intro S hS hSW
    by_cases hf : f S = 0
    · simp [hf]
    have : ¬ W ⊆ S := fun h ↦
      hSW (eq_of_subset_of_card_le h (by rw [hec_card hS, hec_card hW])).symm
    obtain ⟨k, hkW, hkS⟩ := not_subset.mp this
    have hkU := hec_subU hW heW hkW
    rw [prod_eq_zero (i := k) (mem_sdiff.mpr ⟨hkU, hkS⟩) (by rw [if_pos hkW]; field_simp; ring),
      mul_zero]
  · intro h; exact absurd hW h

/-- **Palindromic content from an interior pull** (characteristic zero): if `Δ ≠ 0`, `γ ≠ 0`,
`δ ≠ 0` and the content pullback `facePull U_e g (cubPoly f)` is parity-pure, then `EdgePal e f`.
Project-local (Q18). -/
theorem edgePal_of_parityPure_facePull [CharZero K] {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f)
    {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hP : ParityPure (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, δ)) (cubPoly f))) :
    EdgePal e f := by
  have he := hec_ne7 he3
  obtain ⟨ε, hε⟩ := signHom_of_parityPure (polyMA_facePull _ _ _) hP
  have hc : (α * -(δ / γ) + β) ^ 3 * (2 * δ) ^ 3 ≠ 0 := by
    have h1 : α * -(δ / γ) + β ≠ 0 := by
      intro h
      apply hg
      simp only [gdet]
      have e1 : α * δ - β * γ = -γ * (α * -(δ / γ) + β) := by field_simp; ring
      rw [e1, h, mul_zero]
    exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ (mul_ne_zero two_ne_zero hδ))
  have key : ∀ V ∈ cubSets, e ∉ V → f (({e, 7}ᶜ : Finset (Fin 8)) \ V) = ε * f V := by
    intro V hV heV
    obtain ⟨hc', hec'⟩ := hec_compl_mem he hV heV
    have h : evalP (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, δ)) (cubPoly f))
        (fun k ↦ if k ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ V then -(δ / γ)
          else if k ∈ ({e, 7}ᶜ : Finset (Fin 8)) then δ / γ else 0) =
        ε * evalP (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, δ)) (cubPoly f))
          (fun k ↦ if k ∈ V then -(δ / γ)
            else if k ∈ ({e, 7}ᶜ : Finset (Fin 8)) then δ / γ else 0) := by
      rw [← hε]
      congr 1
      funext k
      by_cases hkV : k ∈ V
      · have hkU := hec_subU hV heV hkV
        simp only [mem_sdiff, hkV, hkU, not_true_eq_false, and_false, if_false, if_true,
          neg_neg]
      · by_cases hk : k ∈ ({e, 7}ᶜ : Finset (Fin 8))
        · simp only [mem_sdiff, hk, hkV, not_false_eq_true, and_self, if_true, if_false]
        · simp only [mem_sdiff, hk, hkV, false_and, if_false, neg_zero]
    simp only [evalP] at h
    rw [hec_eval_y he hsupp hγ hc' hec', hec_eval_y he hsupp hγ hV heV] at h
    have h2 : (f (({e, 7}ᶜ : Finset (Fin 8)) \ V) - ε * f V) *
        ((α * -(δ / γ) + β) ^ 3 * (2 * δ) ^ 3) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hc)
  obtain ⟨S, hS, hfS⟩ := hf
  have heS : e ∉ S := fun h ↦ hfS (hsupp S hS h)
  obtain ⟨hc', hec'⟩ := hec_compl_mem he hS heS
  have k2 := key _ hc' hec'
  rw [hec_compl_compl hS heS, key S hS heS] at k2
  refine ⟨ε, ?_, key⟩
  have h3 : (ε ^ 2 - 1) * f S = 0 := by linear_combination -k2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hfS)

/-- Squarefree coefficients of a product of affine factors in distinct variables. -/
private theorem hec_coeff_prod_affine (T W : Finset (Fin 8)) (p r : Fin 8 → K) :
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

private theorem hec_prod_split {M : Type*} [CommMonoid M] {U W : Finset (Fin 8)} (hW : W ⊆ U)
    (p r : Fin 8 → M) :
    (∏ k ∈ W, p k) * ∏ k ∈ U \ W, r k = ∏ k ∈ U, (if k ∈ W then p k else r k) := by
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hW, filter_not, filter_mem_eq_inter,
    inter_eq_right.mpr hW]

/-- The coefficient weight of slot `k` in the summand of `S` at the support `W`. -/
private def hecM (α β γ δ : K) (W S : Finset (Fin 8)) (k : Fin 8) : K :=
  if k ∈ W then (if k ∈ S then α else γ) else (if k ∈ S then β else δ)

private theorem hec_coeff_raw {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (α β γ δ : K) {W : Finset (Fin 8)}
    (hW : W ⊆ ({e, 7}ᶜ : Finset (Fin 8))) :
    (facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f)).coeff
        (Multiaffine.squarefreeExponent W) =
      ∑ S ∈ cubSets, f S * ∏ k ∈ ({e, 7}ᶜ : Finset (Fin 8)), hecM α β γ δ W S k := by
  rw [facePull_cubPoly_edge hsupp, coeff_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hf : f S = 0
  · simp [hf]
  have hSU := hec_subU hS fun h ↦ hf (hsupp S hS h)
  have hprod : (∏ k ∈ S, (C α * X k + C β)) *
      ∏ k ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ S, (C γ * X k + C δ) =
      ∏ k ∈ ({e, 7}ᶜ : Finset (Fin 8)), (C (if k ∈ S then α else γ) * X k +
        C (if k ∈ S then β else δ) : MvPolynomial (Fin 8) K) := by
    rw [hec_prod_split hSU]
    exact prod_congr rfl fun k _ ↦ by split_ifs <;> rfl
  rw [mul_assoc, coeff_C_mul, hprod, hec_coeff_prod_affine, if_pos hW, hec_prod_split hW]
  rfl

private theorem hec_prod_three {U S W : Finset (Fin 8)} (hS : S ⊆ U) (a b c : K) :
    ∏ k ∈ U, (if k ∈ S then a else if k ∈ W then b else c) =
      a ^ S.card * b ^ ((U ∩ W) \ S).card * c ^ (U \ (S ∪ W)).card := by
  rw [prod_ite, prod_ite, prod_const, prod_const, prod_const]
  have e1 : U.filter (fun k ↦ k ∈ S) = S := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hS]
  have e2 : (U.filter (fun k ↦ ¬ k ∈ S)).filter (fun k ↦ k ∈ W) = (U ∩ W) \ S := by
    ext k; simp only [mem_filter, mem_sdiff, mem_inter]; tauto
  have e3 : (U.filter (fun k ↦ ¬ k ∈ S)).filter (fun k ↦ ¬ k ∈ W) = U \ (S ∪ W) := by
    ext k; simp only [mem_filter, mem_sdiff, mem_union]; tauto
  rw [e1, e2, e3, mul_assoc]

/-- **`E` at a three-set is the coefficient**. Any field. Project-local. -/
theorem pairE_of_mem (f : Finset (Fin 8) → K) {S₀ : Finset (Fin 8)} (hS₀ : S₀ ∈ cubSets) :
    pairE f S₀ = f S₀ := by
  have e : cubSets.filter (S₀ ⊆ ·) = {S₀} := by
    ext S
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hS, hSS⟩
      exact (eq_of_subset_of_card_le hSS (by rw [hec_card hS, hec_card hS₀])).symm
    · rintro rfl; exact ⟨hS₀, subset_rfl⟩
  rw [pairE, e, sum_singleton]

/-- **Content pull coefficients at `γ = 0`**: for `W ⊆ U_e`,
`c_W = α^|W| β^(3-|W|) δ³ E_W`. Any field. Project-local. -/
theorem coeff_facePull_cubPoly_c0 {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (α β δ : K) {W : Finset (Fin 8)}
    (hW : W ⊆ ({e, 7}ᶜ : Finset (Fin 8))) :
    (facePull {e, 7}ᶜ (fun _ ↦ (α, β, 0, δ)) (cubPoly f)).coeff
        (Multiaffine.squarefreeExponent W) =
      α ^ W.card * β ^ (3 - W.card) * δ ^ 3 * pairE f W := by
  rw [hec_coeff_raw hsupp α β 0 δ hW, pairE, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hf : f S = 0
  · simp [hf]
  have heS : e ∉ S := fun h ↦ hf (hsupp S hS h)
  have hSU := hec_subU hS heS
  by_cases hWS : W ⊆ S
  · rw [if_pos hWS]
    have ee : ∀ k ∈ ({e, 7}ᶜ : Finset (Fin 8)), hecM α β 0 δ W S k =
        if k ∈ W then α else if k ∈ S then β else δ := by
      intro k _
      have := @hWS k
      unfold hecM; split_ifs <;> tauto
    rw [prod_congr rfl ee, hec_prod_three hW, inter_eq_right.mpr hSU, card_sdiff_of_subset hWS,
      hec_card hS, union_eq_right.mpr hWS, hec_card_compl he hS heS]
    ring
  · rw [if_neg hWS, mul_zero]
    obtain ⟨k, hkW, hkS⟩ := not_subset.mp hWS
    rw [prod_eq_zero (hW hkW) (by simp [hecM, hkS, hkW]), mul_zero]

/-- **Content pull coefficients at `δ = 0`**: for `W ⊆ U_e`,
`c_W = β^|U_e \ W| α^(3-|U_e \ W|) γ³ E_{U_e \ W}`. Any field. Project-local. -/
theorem coeff_facePull_cubPoly_d0 {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (α β γ : K) {W : Finset (Fin 8)}
    (hW : W ⊆ ({e, 7}ᶜ : Finset (Fin 8))) :
    (facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, 0)) (cubPoly f)).coeff
        (Multiaffine.squarefreeExponent W) =
      β ^ (({e, 7}ᶜ : Finset (Fin 8)) \ W).card *
        α ^ (3 - (({e, 7}ᶜ : Finset (Fin 8)) \ W).card) * γ ^ 3 *
        pairE f (({e, 7}ᶜ : Finset (Fin 8)) \ W) := by
  rw [hec_coeff_raw hsupp α β γ 0 hW, pairE, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hf : f S = 0
  · simp [hf]
  have heS : e ∉ S := fun h ↦ hf (hsupp S hS h)
  have hSU := hec_subU hS heS
  by_cases hWS : ({e, 7}ᶜ : Finset (Fin 8)) \ W ⊆ S
  · rw [if_pos hWS]
    have ee : ∀ k ∈ ({e, 7}ᶜ : Finset (Fin 8)), hecM α β γ 0 W S k =
        if k ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ W then β else if k ∈ S then α else γ := by
      intro k hk
      have := @hWS k
      simp only [mem_sdiff] at this
      unfold hecM; simp only [mem_sdiff]; split_ifs <;> tauto
    have e2 : (({e, 7}ᶜ : Finset (Fin 8)) ∩ S) \ (({e, 7}ᶜ : Finset (Fin 8)) \ W) =
        S \ (({e, 7}ᶜ : Finset (Fin 8)) \ W) := by rw [inter_eq_right.mpr hSU]
    have e3 : ({e, 7}ᶜ : Finset (Fin 8)) \ ((({e, 7}ᶜ : Finset (Fin 8)) \ W) ∪ S) =
        ({e, 7}ᶜ : Finset (Fin 8)) \ S := by rw [union_eq_right.mpr hWS]
    rw [prod_congr rfl ee, hec_prod_three sdiff_subset, e2, e3, card_sdiff_of_subset hWS,
      hec_card hS, hec_card_compl he hS heS]
    ring
  · rw [if_neg hWS, mul_zero]
    obtain ⟨k, hkW, hkS⟩ := not_subset.mp hWS
    obtain ⟨hkU, hkW'⟩ := mem_sdiff.mp hkW
    rw [prod_eq_zero hkU (by simp [hecM, hkS, hkW']), mul_zero]

/-- **Boundary pull at `γ = 0`**: if `α β δ ≠ 0` and the content pullback is parity-pure, all
pair sums `E_T` (`T ⊆ U_e`) vanish. Any field. Project-local (Q18). -/
theorem pairE_eq_zero_of_parityPure_c0 {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f)
    {α β δ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hP : ParityPure (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, 0, δ)) (cubPoly f))) :
    ∀ T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2, pairE f T = 0 := by
  have he := hec_ne7 he3
  obtain ⟨S0, hS0, hf0⟩ := hf
  have heS0 : e ∉ S0 := fun h ↦ hf0 (hsupp S0 hS0 h)
  have hS0U := hec_subU hS0 heS0
  have c3 : (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, 0, δ)) (cubPoly f)).coeff
      (Multiaffine.squarefreeExponent S0) ≠ 0 := by
    rw [coeff_facePull_cubPoly_c0 he hsupp α β δ hS0U, pairE_of_mem f hS0, hec_card hS0]
    simp [hα, hδ, hf0]
  intro T hT
  obtain ⟨hTU, hT2⟩ := mem_powersetCard.mp hT
  by_contra hE
  have c2 : (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, 0, δ)) (cubPoly f)).coeff
      (Multiaffine.squarefreeExponent T) ≠ 0 := by
    rw [coeff_facePull_cubPoly_c0 he hsupp α β δ hTU, hT2]
    simp [hα, hβ, hδ, hE]
  have := hP S0 T c3 c2
  rw [hec_card hS0, hT2] at this
  exact absurd this (by decide)

/-- **Boundary pull at `δ = 0`**: if `α β γ ≠ 0` and the content pullback is parity-pure, all
pair sums `E_T` (`T ⊆ U_e`) vanish. Any field. Project-local (Q18). -/
theorem pairE_eq_zero_of_parityPure_d0 {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f)
    {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hP : ParityPure (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, 0)) (cubPoly f))) :
    ∀ T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2, pairE f T = 0 := by
  have he := hec_ne7 he3
  obtain ⟨S0, hS0, hf0⟩ := hf
  have heS0 : e ∉ S0 := fun h ↦ hf0 (hsupp S0 hS0 h)
  have hS0U := hec_subU hS0 heS0
  have hW0 : ({e, 7}ᶜ : Finset (Fin 8)) \ S0 ⊆ {e, 7}ᶜ := sdiff_subset
  have c3 : (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, 0)) (cubPoly f)).coeff
      (Multiaffine.squarefreeExponent (({e, 7}ᶜ : Finset (Fin 8)) \ S0)) ≠ 0 := by
    rw [coeff_facePull_cubPoly_d0 he hsupp α β γ hW0, hec_compl_compl hS0 heS0,
      pairE_of_mem f hS0, hec_card hS0]
    simp [hβ, hγ, hf0]
  intro T hT
  obtain ⟨hTU, hT2⟩ := mem_powersetCard.mp hT
  by_contra hE
  have hWT : ({e, 7}ᶜ : Finset (Fin 8)) \ T ⊆ {e, 7}ᶜ := sdiff_subset
  have hTT : ({e, 7}ᶜ : Finset (Fin 8)) \ (({e, 7}ᶜ : Finset (Fin 8)) \ T) = T :=
    Finset.sdiff_sdiff_eq_self hTU
  have c4 : (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, 0)) (cubPoly f)).coeff
      (Multiaffine.squarefreeExponent (({e, 7}ᶜ : Finset (Fin 8)) \ T)) ≠ 0 := by
    rw [coeff_facePull_cubPoly_d0 he hsupp α β γ hWT, hTT, hT2]
    simp [hα, hβ, hγ, hE]
  have := hP _ _ c3 c4
  rw [hec_card_compl he hS0 heS0, card_sdiff_of_subset hTU, hec_card_edge he, hT2] at this
  exact absurd this (by decide)

end Content

/-! ## Project-local Mathlib supplement — rigidity -/

section Rigid

private theorem hec_cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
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

private theorem hec_edgeCub_ne_zero {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f) : edgeCub e p f ≠ 0 := by
  obtain ⟨S, hS, hfS⟩ := hf
  have heS : e ∉ S := fun h ↦ hfS (hsupp S hS h)
  intro h
  have := coeff_edgeCub_seven he p hsupp hS heS
  rw [h, MvPolynomial.coeff_zero] at this
  exact hfS this.symm

/-- A parity-pure edge kernel has its even coefficients zero or its odd coefficients zero. -/
private theorem hec_kernel_parity {e : Fin 8} (he : e ≠ 7) {k11 ke k7 k0 : K}
    (hP : ParityPure (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 :
      MvPolynomial (Fin 8) K)) :
    (k11 = 0 ∧ k0 = 0) ∨ (ke = 0 ∧ k7 = 0) := by
  by_contra hc
  rw [not_or, not_and_or, not_and_or] at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨S, hS, hSe⟩ : ∃ S : Finset (Fin 8), (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 +
      C k0 : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) ≠ 0 ∧
      Even S.card := by
    rcases h1 with h | h
    · exact ⟨{e, 7}, by rw [hec_kc_e7 he]; exact h, by rw [card_pair he]; decide⟩
    · exact ⟨∅, by rw [hec_kc_empty he]; exact h, by simp⟩
  obtain ⟨T, hT, hTo⟩ : ∃ T : Finset (Fin 8), (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 +
      C k0 : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent T) ≠ 0 ∧
      ¬ Even T.card := by
    rcases h2 with h | h
    · exact ⟨{e}, by rw [hec_kc_e he]; exact h, by simp⟩
    · exact ⟨{7}, by rw [hec_kc_7 he]; exact h, by simp⟩
  exact hTo ((hP S T hS hT).mp hSe)

/-- **Rigidity of edge quartics with cubic content** (characteristic zero): for `ECData e p f`,
`gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (edgeCub e p f) g` sign-homogeneous, either `β = γ = 0`
and the pullback is `α⁴ δ⁴ · edgeCub e p f`, or `α = δ = 0` and it is
`β⁴ γ⁴ · antiEdgeCub e p f`. Off the stratum `p² = 1` with palindromic content, which `ECData`
excludes. Project-local; one kind of the reducible quartic list (top-edge kernel × cubic content),
not O2-complete, not BHCC. -/
theorem signHom_pull_edgeCub [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECData e p f) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (edgeCub e p f) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0 ∧
        cubePull (edgeCub e p f) (fun _ ↦ g) = C (g.1 ^ 4 * g.2.2.2 ^ 4) * edgeCub e p f) ∨
      (g.1 = 0 ∧ g.2.2.2 = 0 ∧
        cubePull (edgeCub e p f) (fun _ ↦ g) = C (g.2.1 ^ 4 * g.2.2.1 ^ 4) * antiEdgeCub e p f) := by
  obtain ⟨he3, hp, hsupp, hf, hns⟩ := hd
  have he := hec_ne7 he3
  have hMA : PolyMA (C κ * cubePull (edgeCub e p f) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  have hne := hec_cubePull_ne_zero (polyMA_edgeCub he p hsupp)
    (hec_edgeCub_ne_zero he p hsupp hf) hg
  obtain ⟨α, β, γ, δ⟩ := g
  have hg0 := hg
  simp only [gdet] at hg ⊢
  rw [cubePull_edgeCub_facePull he p hsupp] at hPP hne
  have hF : PolyMA (facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f)) :=
    polyMA_facePull _ _ _
  have hFv : (facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f)).vars ⊆ {e, 7}ᶜ :=
    vars_facePull_subset _ _ _
  obtain ⟨hQ0, hF0⟩ := mul_ne_zero_iff.mp hne
  have hFP := parityPure_right_of_mul (hec_polyMA_kernel he _ _ _ _) hF
    (hec_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hQ0
  have hQP := parityPure_left_of_mul (hec_polyMA_kernel he _ _ _ _) hF
    (hec_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hF0
  have hK := hec_kernel_parity he hQP
  have hp1 : p + 1 = 0 → p ^ 2 = 1 := fun h1 ↦ by
    obtain rfl : p = -1 := by linear_combination h1
    norm_num
  by_cases hγ : γ = 0
  · subst hγ
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hk0 : (p + 1) * β * δ = 0 := by
      rcases hK with ⟨_, h0⟩ | ⟨h1, _⟩
      · exact h0
      · exfalso
        have : p * α * δ = 0 := by linear_combination h1
        simp [hp, hα, hδ] at this
    by_cases hβ : β = 0
    · subst hβ
      exact Or.inl ⟨rfl, rfl, cubePull_edgeCub_diag he p hsupp α δ⟩
    · exfalso
      have hpm : p + 1 = 0 := by
        have : (p + 1) * (β * δ) = 0 := by linear_combination hk0
        exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hβ hδ)
      exact hns ⟨hp1 hpm, edgePal_of_pairE_eq_zero he3 hsupp
        (pairE_eq_zero_of_parityPure_c0 he3 hsupp hf hα hβ hδ hFP)⟩
  by_cases hδ : δ = 0
  · subst hδ
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ' : γ ≠ 0 := hγ
    have hk11 : (p + 1) * α * γ = 0 := by
      rcases hK with ⟨h11, _⟩ | ⟨h1, _⟩
      · exact h11
      · exfalso
        have : β * γ = 0 := by linear_combination h1
        simp [hβ, hγ'] at this
    by_cases hα : α = 0
    · subst hα
      exact Or.inr ⟨rfl, rfl, cubePull_edgeCub_antiScaled he p hsupp β γ⟩
    · exfalso
      have hpm : p + 1 = 0 := by
        have : (p + 1) * (α * γ) = 0 := by linear_combination hk11
        exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hα hγ')
      exact hns ⟨hp1 hpm, edgePal_of_pairE_eq_zero he3 hsupp
        (pairE_eq_zero_of_parityPure_d0 he3 hsupp hf hα hβ hγ' hFP)⟩
  · exfalso
    have hpal := edgePal_of_parityPure_facePull he3 hsupp hf hg0 hγ hδ hFP
    have hpne : p ^ 2 ≠ 1 := fun h2 ↦ hns ⟨h2, hpal⟩
    rcases hK with ⟨h11, h0⟩ | ⟨h1, h7⟩
    · have hpm : p + 1 ≠ 0 := fun h1 ↦ hpne (hp1 h1)
      have hα : α = 0 := by
        have : (p + 1) * (α * γ) = 0 := by linear_combination h11
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hpm)).resolve_right hγ
      have hβ : β = 0 := by
        have : (p + 1) * (β * δ) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hpm)).resolve_right hδ
      exact hg (by rw [hα, hβ]; ring)
    · have : (p - 1) * (α * δ - β * γ) = 0 := by linear_combination h1 - h7
      have hpe : p - 1 = 0 := (mul_eq_zero.mp this).resolve_right hg
      exact hpne (by obtain rfl : p = 1 := by linear_combination hpe
                     norm_num)

end Rigid

/-! ## Project-local Mathlib supplement — recognition and the twist-closed family -/

section Closed

/-- The coefficient of `X₇ X_T` is `f_T` for every `T ∈ 𝒯₃` (support condition). -/
private theorem hec_coeff_seven_gen {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {T : Finset (Fin 8)} (hT : T ∈ cubSets) :
    (edgeCub e p f).coeff (Multiaffine.squarefreeExponent ({7} ∪ T)) = f T := by
  by_cases heT : e ∈ T
  · rw [hsupp T hT heT]
    have hset : ({7} ∪ T : Finset (Fin 8)) = {e, 7} ∪ T.erase e := by
      ext k
      by_cases hk : k = e
      · subst hk; simp [heT]
      · simp [hk]
    have hTU : T.erase e ⊆ ({e, 7}ᶜ : Finset (Fin 8)) := by
      intro k hk
      obtain ⟨hke, hkT⟩ := mem_erase.mp hk
      have h7 := hec_sub hT hkT
      simp only [mem_compl, mem_singleton] at h7
      simp only [mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨hke, h7⟩
    rw [hset, edgeCub, hec_edge_kernel, hec_coeff_kernel_mul he (hec_polyMA_cubPoly f)
      (hec_vars_cubPoly hsupp) _ _ _ _ subset_rfl hTU, hec_kc_e7 he, zero_mul]
  · exact coeff_edgeCub_seven he p hsupp hT heT

/-- **Recognition of edge quartics** (any field): for `ECData e p f`, `ECData e' p' f'` and
`edgeCub e' p' f' = c · edgeCub e p f`, `c ≠ 0`, `e' = e`, `p' = p` and `f' = c f` on the
three-sets. Project-local (Q18). -/
theorem eq_of_edgeCub_eq {e e' : Fin 8} {p p' : K} {f f' : Finset (Fin 8) → K}
    (hd : ECData e p f) (hd' : ECData e' p' f') {c : K}
    (h : edgeCub e' p' f' = C c * edgeCub e p f) :
    c ≠ 0 ∧ e' = e ∧ p' = p ∧ ∀ S ∈ cubSets, f' S = c * f S := by
  obtain ⟨he3, hp, hsupp, ⟨S0, hS0, hf0⟩, -⟩ := hd
  obtain ⟨he3', -, hsupp', hf', -⟩ := hd'
  have he := hec_ne7 he3
  have he' := hec_ne7 he3'
  have hc : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at h
    exact hec_edgeCub_ne_zero he' p' hsupp' hf' h
  have hff : ∀ S ∈ cubSets, f' S = c * f S := by
    intro S hS
    have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({7} ∪ S))) h
    simp only [coeff_C_mul] at e1
    rwa [hec_coeff_seven_gen he' p' hsupp' hS, hec_coeff_seven_gen he p hsupp hS] at e1
  have heS0 : e ∉ S0 := fun h ↦ hf0 (hsupp S0 hS0 h)
  have hf'0 : f' S0 ≠ 0 := by rw [hff S0 hS0]; exact mul_ne_zero hc hf0
  have he'S0 : e' ∉ S0 := fun h ↦ hf'0 (hsupp' S0 hS0 h)
  have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({e} ∪ S0))) h
  simp only [coeff_C_mul] at e1
  rw [coeff_edgeCub_edge he p hsupp hS0 heS0] at e1
  by_cases hee : e' = e
  · subst hee
    rw [coeff_edgeCub_edge he' p' hsupp' hS0 heS0, hff S0 hS0] at e1
    have h2 : (p' - p) * (c * f S0) = 0 := by linear_combination e1
    exact ⟨hc, rfl, sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hc hf0)),
      hff⟩
  · exfalso
    have heU : e ∈ ({e', 7}ᶜ : Finset (Fin 8)) := by
      simp only [mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨fun h ↦ hee h.symm, he⟩
    have hsub : ({e} ∪ S0 : Finset (Fin 8)) ⊆ {e', 7}ᶜ :=
      union_subset (singleton_subset_iff.mpr heU) (hec_subU hS0 he'S0)
    have hset : ({e} ∪ S0 : Finset (Fin 8)) = ∅ ∪ ({e} ∪ S0) := (empty_union _).symm
    rw [hset, edgeCub, hec_edge_kernel, hec_coeff_kernel_mul he' (hec_polyMA_cubPoly f')
      (hec_vars_cubPoly hsupp') _ _ _ _ (empty_subset _) hsub, hec_kc_empty he', zero_mul] at e1
    exact mul_ne_zero hc (mul_ne_zero hp hf0) e1.symm

private theorem hec_o0_smul {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) {c : K} (hc : c ≠ 0) :
    ECOrbit0 e q f e' p' fun S ↦ c * b S := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inl ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩)⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩))⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩))⟩

private theorem hec_o0_negchi {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q f e' (-p') fun S ↦ -(chiS S * b S) := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩)⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inl ⟨rfl, neg_neg _, fun S hS ↦ ?_⟩⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f S) * hec_chiS_sq (K := K) S
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inl ⟨rfl, neg_neg _, fun S hS ↦ ?_⟩))⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f (S.image (Symmetry.gen 2))) * hec_chiS_sq (K := K) S

private theorem hec_o0_rho {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q f (Symmetry.gen 2 e') p' fun S ↦ b (S.image (Symmetry.gen 2)) := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ h1 _ (hec_image_mem hS)⟩))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hec_image_mem hS), hec_chiS_rho]⟩))⟩
  · exact ⟨t, ht, Or.inl ⟨hec_rho_rho e, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hec_image_mem hS), hec_image_image]⟩⟩
  · exact ⟨t, ht, Or.inr (Or.inl ⟨hec_rho_rho e, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hec_image_mem hS), hec_chiS_rho, hec_image_image]⟩)⟩

private theorem hec_image_sdiff' (e : Fin 8) (S : Finset (Fin 8)) :
    (({Symmetry.gen 2 e, 7}ᶜ : Finset (Fin 8)) \ S).image (Symmetry.gen 2) =
      ({e, 7}ᶜ : Finset (Fin 8)) \ S.image (Symmetry.gen 2) := by
  have := hec_image_sdiff e (S.image (Symmetry.gen 2))
  rwa [hec_image_image] at this

private theorem hec_o0_fstar {e e' : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6) {q p' : K}
    {f b : Finset (Fin 8) → K} (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q⁻¹ (fstar e f) e' p'⁻¹ (fstar e' b) := by
  have he := hec_ne7 he3
  have hρ3 := hec_rho_edge he3
  have hρe := hec_ne7 hρ3
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · refine ⟨t, ht, Or.inl ⟨rfl, rfl, fun S hS ↦ ?_⟩⟩
    by_cases heS : e' ∈ S
    · simp [fstar, heS]
    · simp only [fstar, if_neg heS]
      exact h1 _ (hec_compl_mem he hS heS).1
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ⟨rfl, neg_inv.symm, fun S hS ↦ ?_⟩)⟩
    by_cases heS : e' ∈ S
    · simp [fstar, heS]
    · simp only [fstar, if_neg heS]
      rw [h1 _ (hec_compl_mem he hS heS).1, hec_chiS_sdiff he3 (hec_subU hS heS)]
      ring
  · refine ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ ?_⟩))⟩
    by_cases heS : Symmetry.gen 2 e ∈ S
    · have : e ∈ S.image (Symmetry.gen 2) := by rwa [hec_mem_image_rho]
      simp [fstar, heS, this]
    · have : e ∉ S.image (Symmetry.gen 2) := by rwa [hec_mem_image_rho]
      simp only [fstar, if_neg heS, if_neg this]
      rw [h1 _ (hec_compl_mem hρe hS heS).1, hec_image_sdiff']
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ⟨rfl, neg_inv.symm,
      fun S hS ↦ ?_⟩))⟩
    by_cases heS : Symmetry.gen 2 e ∈ S
    · have : e ∈ S.image (Symmetry.gen 2) := by rwa [hec_mem_image_rho]
      simp [fstar, heS, this]
    · have : e ∉ S.image (Symmetry.gen 2) := by rwa [hec_mem_image_rho]
      simp only [fstar, if_neg heS, if_neg this]
      rw [h1 _ (hec_compl_mem hρe hS heS).1, hec_image_sdiff',
        hec_chiS_sdiff hρ3 (hec_subU hS heS)]
      ring

private theorem hec_o0_congr {e e' : Fin 8} {q p' : K} {f g b : Finset (Fin 8) → K}
    (hfg : ∀ S ∈ cubSets, g S = f S) (h : ECOrbit0 e q g e' p' b) : ECOrbit0 e q f e' p' b := by
  obtain ⟨t, ht, ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩⟩ := h
  · exact ⟨t, ht, Or.inl ⟨h0, h2, fun S hS ↦ by rw [h1 S hS, hfg S hS]⟩⟩
  · exact ⟨t, ht, Or.inr (Or.inl ⟨h0, h2, fun S hS ↦ by rw [h1 S hS, hfg S hS]⟩)⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨h0, h2, fun S hS ↦ by
      rw [h1 S hS, hfg _ (hec_image_mem hS)]⟩))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨h0, h2, fun S hS ↦ by
      rw [h1 S hS, hfg _ (hec_image_mem hS)]⟩))⟩

private theorem hec_fstar_fstar {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) : ∀ S ∈ cubSets, fstar e (fstar e f) S = f S := by
  intro S hS
  by_cases heS : e ∈ S
  · simp [fstar, heS, hsupp S hS heS]
  · simp only [fstar, if_neg heS, if_neg (hec_compl_mem he hS heS).2, hec_compl_compl hS heS]

/-- **`ECOrbit` is closed under nonzero scalars**. Project-local. -/
theorem ecOrbit_smul {e e' : Fin 8} {p p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit e p f e' p' b) {c : K} (hc : c ≠ 0) : ECOrbit e p f e' p' fun S ↦ c * b S :=
  h.imp (fun h ↦ hec_o0_smul h hc) (fun h ↦ hec_o0_smul h hc)

/-- **`ECOrbit` is closed under the twist** `(e', p', b) ↦ (e', -p', -χ b)`. Project-local. -/
theorem ecOrbit_negchi {e e' : Fin 8} {p p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit e p f e' p' b) : ECOrbit e p f e' (-p') fun S ↦ -(chiS S * b S) :=
  h.imp hec_o0_negchi hec_o0_negchi

/-- **`ECOrbit` is closed under the reversal**. Project-local. -/
theorem ecOrbit_rho {e e' : Fin 8} {p p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit e p f e' p' b) :
    ECOrbit e p f (Symmetry.gen 2 e') p' fun S ↦ b (S.image (Symmetry.gen 2)) :=
  h.imp hec_o0_rho hec_o0_rho

/-- **`ECOrbit` is closed under the inversion** `(e', p', b) ↦ (e', p'⁻¹, b^*)`. Project-local. -/
theorem ecOrbit_inv {e e' : Fin 8} {p p' : K} {f b : Finset (Fin 8) → K} (hd : ECData e p f)
    (h : ECOrbit e p f e' p' b) : ECOrbit e p f e' p'⁻¹ (fstar e' b) := by
  obtain ⟨he3, -, hsupp, -, -⟩ := hd
  rcases h with h | h
  · exact Or.inr (hec_o0_fstar he3 h)
  · left
    have h2 := hec_o0_fstar he3 h
    rw [inv_inv] at h2
    exact hec_o0_congr (hec_fstar_fstar (hec_ne7 he3) hsupp) h2

private theorem hec_refl (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) : ECOrbit e p f e p f :=
  Or.inl ⟨1, one_ne_zero, Or.inl ⟨rfl, rfl, fun S _ ↦ by ring⟩⟩

/-- **Members of the edge family are multi-affine** (for `ECData e p f`). Project-local. -/
theorem polyMA_of_ecFamily {e : Fin 8} {p : K} {f : Finset (Fin 8) → K} (hd : ECData e p f)
    (R : MvPolynomial (Fin 8) K) (hR : ecFamily e p f R) : PolyMA R := by
  obtain ⟨e', p', b, hb, rfl⟩ := hR
  obtain ⟨he3, -, hsupp, -⟩ := ecData_of_ecOrbit hd hb
  exact polyMA_edgeCub (hec_ne7 he3) p' hsupp

private theorem hec_twist_C {P P' : MvPolynomial (Fin 8) K}
    (h : twist checkerboard (evalP P) = evalP P') (c : K) :
    twist checkerboard (evalP (C c * P)) = evalP (C c * P') := by
  funext x
  have := congrFun h x
  simp only [twist, evalP, eval_mul, eval_C] at this ⊢
  rw [this]

private theorem hec_cond {e e' : Fin 8} {p p' : K} {f b : Finset (Fin 8) → K}
    (hb : ECOrbit e p f e' p' b) (ε : Bool) :
    ∃ e'' b', ECOrbit e p f e'' p' b' ∧
      cond ε (rename (Symmetry.gen 2) (edgeCub e' p' b)) (edgeCub e' p' b) =
        edgeCub e'' p' b' := by
  cases ε
  · exact ⟨e', b, hb, rfl⟩
  · exact ⟨_, _, ecOrbit_rho hb, rename_edgeCub e' p' b⟩

/-- **The edge family with cubic content is twist-closed** (characteristic zero, `ECData e p f`).
Project-local; one kind of the reducible quartic list, not O2-complete, not BHCC. -/
theorem twistClosed_ecFamily [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECData e p f) : TwistClosed (ecFamily e p f) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨e', p', b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨e'', b', hb', hsrc⟩ := hec_cond hb ε
  rw [hsrc] at hsign ht
  have hd' := ecData_of_ecOrbit hd hb'
  obtain ⟨he3, hp', hsupp', -, -⟩ := ecData_of_ecOrbit hd hb'
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_edgeCub hd' hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 4 * δ ^ 4 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hec_twist_C (twist_edgeCub he3 p' b')] at ht
    have horb := ecOrbit_negchi hb'
    obtain ⟨he3n, -, hsuppn, -⟩ := ecData_of_ecOrbit hd horb
    refine ⟨_, ⟨e'', -p', _, horb, rfl⟩, ?_⟩
    refine ⟨κ * (α ^ 4 * δ ^ 4), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_edgeCub (hec_ne7 he3n) _ hsuppn)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, zero_mul, zero_sub, neg_ne_zero] at hg
    have hc : β ^ 4 * γ ^ 4 * p' ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg, hp']
    rw [heq, antiEdgeCub_eq he3 hp' hsupp', ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul,
      hec_twist_C (twist_edgeCub he3 _ _)] at ht
    have horb := ecOrbit_negchi (ecOrbit_inv hd hb')
    obtain ⟨he3n, -, hsuppn, -⟩ := ecData_of_ecOrbit hd horb
    refine ⟨_, ⟨e'', -p'⁻¹, _, horb, rfl⟩, ?_⟩
    refine ⟨κ * (β ^ 4 * γ ^ 4) * p', by rw [mul_assoc]; exact mul_ne_zero hκ hc, false,
      (1, 0, 0, 1),
      by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_edgeCub (hec_ne7 he3n) _ hsuppn)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end Closed

/-! ## Edge quartics with cubic content modulo the declared relation -/

section Iff

private theorem hec_o0_congr_tgt {e e' : Fin 8} {q p' : K} {f b b' : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) (hb : ∀ S ∈ cubSets, b' S = b S) : ECOrbit0 e q f e' p' b' := by
  obtain ⟨t, ht, ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩⟩ := h
  · exact ⟨t, ht, Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩⟩
  · exact ⟨t, ht, Or.inr (Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩)⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩))⟩

private theorem hec_orb_congr {e e' : Fin 8} {p p' : K} {f b b' : Finset (Fin 8) → K}
    (h : ECOrbit e p f e' p' b) (hb : ∀ S ∈ cubSets, b' S = b S) : ECOrbit e p f e' p' b' :=
  h.imp (fun h ↦ hec_o0_congr_tgt h hb) (fun h ↦ hec_o0_congr_tgt h hb)

/-- **Edge quartics with cubic content: declared equivalence gives the orbit** (characteristic
zero, `ECData` on both sides, no witness hypothesis). Project-local; not O2-complete, not BHCC. -/
theorem ecOrbit_of_u0DeclEquiv [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECData e p f) (hd' : ECData e' p' f')
    (h : U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f'))) :
    ECOrbit e p f e' p' f' := by
  obtain ⟨R, ⟨e2, p2, b2, hb2, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_ecFamily hd)
    (twistClosed_ecFamily hd) ⟨e, p, f, hec_refl e p f, rfl⟩ h
  obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
  obtain ⟨e3, b3, hb3, hsrc⟩ := hec_cond hb2 ε
  rw [hsrc] at hE
  have hsign : SignHom (evalP (C κ * cubePull (edgeCub e3 p2 b3) (fun _ ↦ g))) :=
    hE ▸ signHom_edgeCub e' p' f'
  have hd3 := ecData_of_ecOrbit hd hb3
  obtain ⟨he33, hp3, hsupp3, -, -⟩ := ecData_of_ecOrbit hd hb3
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_edgeCub hd3 hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    rw [heq, ← mul_assoc, ← C_mul] at hE
    obtain ⟨hc, rfl, rfl, hff⟩ := eq_of_edgeCub_eq hd3 hd' hE
    exact hec_orb_congr (ecOrbit_smul hb3 hc) hff
  · simp only at h1 h2 heq
    subst h1 h2
    rw [heq, antiEdgeCub_eq he33 hp3 hsupp3, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul] at hE
    have hinv := ecOrbit_inv hd hb3
    obtain ⟨hc, rfl, rfl, hff⟩ := eq_of_edgeCub_eq (ecData_of_ecOrbit hd hinv) hd' hE
    exact hec_orb_congr (ecOrbit_smul hinv hc) hff

private theorem hec_edgeCub_congr (e : Fin 8) (p : K) {b b' : Finset (Fin 8) → K}
    (h : ∀ S ∈ cubSets, b' S = b S) : edgeCub e p b' = edgeCub e p b := by
  unfold edgeCub cubPoly
  exact congrArg (_ * ·) (sum_congr rfl fun S hS ↦ by rw [h S hS])

private theorem hec_edgeCub_smul (e : Fin 8) (p c : K) (b : Finset (Fin 8) → K) :
    edgeCub e p (fun S ↦ c * b S) = C c * edgeCub e p b := by
  simp only [edgeCub, cubPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]; ring

private theorem hec_step_C {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {c : K} (hc : c ≠ 0) :
    U0DeclEquiv (evalP P) (evalP (C c * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (hec_polyMA_C_mul hP c), Or.inl ⟨c, hc, ?_⟩⟩
  funext x
  simp [evalP]

private theorem hec_step_smul {e : Fin 8} (he : e ≠ 7) (p : K) {b : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → b S = 0) {c : K} (hc : c ≠ 0) :
    U0DeclEquiv (evalP (edgeCub e p b)) (evalP (edgeCub e p fun S ↦ c * b S)) := by
  rw [hec_edgeCub_smul]
  exact hec_step_C (polyMA_edgeCub he p hsupp) hc

private theorem hec_supp_rho {e : Fin 8} {b : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → b S = 0) :
    ∀ S ∈ cubSets, Symmetry.gen 2 e ∈ S → b (S.image (Symmetry.gen 2)) = 0 :=
  fun S hS h ↦ hsupp _ (hec_image_mem hS) (by rwa [hec_mem_image_rho])

private theorem hec_supp_negchi {e : Fin 8} {b : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → b S = 0) :
    ∀ S ∈ cubSets, e ∈ S → -(chiS S * b S) = 0 :=
  fun S hS h ↦ by rw [hsupp S hS h, mul_zero, neg_zero]

private theorem hec_step_rho {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {b : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → b S = 0) :
    U0DeclEquiv (evalP (edgeCub e p b))
      (evalP (edgeCub (Symmetry.gen 2 e) p fun S ↦ b (S.image (Symmetry.gen 2)))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_edgeCub (hec_ne7 he3) p hsupp),
    multiAffine_evalP (polyMA_edgeCub (hec_ne7 (hec_rho_edge he3)) p (hec_supp_rho hsupp)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_edgeCub])))⟩

private theorem hec_neg_edgeCub (e : Fin 8) (p : K) (b : Finset (Fin 8) → K) (x : Fin 8 → K) :
    evalP (edgeCub e p b) (fun j ↦ -x j) = 1 * evalP (edgeCub e p b) x := by
  simp only [evalP, edgeCub, cubPoly, map_mul, map_add, map_sum, eval_X, mul_sum, eval_C,
    map_prod]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_neg, hec_card hS]
  ring

private theorem hec_step_twist {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {b : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → b S = 0) :
    U0DeclEquiv (evalP (edgeCub e p b)) (evalP (edgeCub e (-p) fun S ↦ -(chiS S * b S))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_edgeCub (hec_ne7 he3) p hsupp),
    multiAffine_evalP (polyMA_edgeCub (hec_ne7 he3) _ (hec_supp_negchi hsupp)),
    Or.inr (Or.inr (Or.inr ⟨(twist_edgeCub he3 p b).symm, 1, one_ne_zero,
      hec_neg_edgeCub e p b⟩))⟩

/-- **The four orbit steps are declared** (any field; `e ∈ {4,5,6}`, support condition):
`ECOrbit0 e p f e' p' f'` implies declared equivalence. Project-local. -/
theorem u0DeclEquiv_of_ecOrbit0 {e e' : Fin 8} {p p' : K} {f f' : Finset (Fin 8) → K}
    (he3 : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (h : ECOrbit0 e p f e' p' f') :
    U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f')) := by
  have he := hec_ne7 he3
  have hρ3 := hec_rho_edge he3
  have hρe := hec_ne7 hρ3
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · rw [hec_edgeCub_congr (b := fun S ↦ t * f S) _ _ h1]
    exact hec_step_smul he _ hsupp ht
  · rw [hec_edgeCub_congr (b' := f') (b := fun S ↦ -t * (fun S ↦ -(chiS S * f S)) S) _ _
      (fun S hS ↦ by rw [h1 S hS]; ring)]
    exact Relation.EqvGen.trans _ _ _ (hec_step_twist he3 _ hsupp)
      (hec_step_smul he _ (hec_supp_negchi hsupp) (neg_ne_zero.mpr ht))
  · rw [hec_edgeCub_congr (b := fun S ↦ t * (fun S ↦ f (S.image (Symmetry.gen 2))) S) _ _ h1]
    exact Relation.EqvGen.trans _ _ _ (hec_step_rho he3 _ hsupp)
      (hec_step_smul hρe _ (hec_supp_rho hsupp) ht)
  · rw [hec_edgeCub_congr (b' := f') (b := fun S ↦ -t * (fun S ↦ -(chiS S *
        (fun S ↦ f (S.image (Symmetry.gen 2))) S)) S) _ _ (fun S hS ↦ by rw [h1 S hS]; ring)]
    exact Relation.EqvGen.trans _ _ _ (hec_step_rho he3 _ hsupp)
      (Relation.EqvGen.trans _ _ _ (hec_step_twist hρ3 _ (hec_supp_rho hsupp))
        (hec_step_smul hρe _ (hec_supp_negchi (hec_supp_rho hsupp)) (neg_ne_zero.mpr ht)))

/-- **Inversion is a declared step given a pole witness** (any field, `ECData e p f`): with a
witness `MobiusPoleWitness (evalP (edgeCub e p f)) 0 1 v`, `edgeCub e p f ~ edgeCub e p⁻¹ f^*`.
Project-local; existence of the witness is not claimed. -/
theorem u0DeclEquiv_edgeCub_inv {e : Fin 8} {p : K} {f : Finset (Fin 8) → K} (hd : ECData e p f)
    (hw : ∃ v, MobiusPoleWitness (evalP (edgeCub e p f)) 0 1 v) :
    U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e p⁻¹ (fstar e f))) := by
  obtain ⟨he3, hp, hsupp, -, -⟩ := hd
  have he := hec_ne7 he3
  have h1 := u0DeclStep_cubePull_const (polyMA_edgeCub he p hsupp)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet]) hw
  rw [cubePull_edgeCub_anti he hsupp, antiEdgeCub_eq he3 hp hsupp] at h1
  have hsupp' : ∀ S ∈ cubSets, e ∈ S → fstar e f S = 0 := fun S _ h ↦ by simp [fstar, h]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
    (Relation.EqvGen.symm _ _ (hec_step_C (polyMA_edgeCub he _ hsupp') hp))

/-- **Edge quartics with cubic content modulo the declared relation** (characteristic zero,
`ECData` on both sides, a pole witness for the inversion step): `(p X_e + X₇) C_f` and
`(p' X_{e'} + X₇) C_{f'}` are declared-equivalent iff `ECOrbit e p f e' p' f'` (scalar,
checkerboard with `p ↦ -p`, reversal, and the inversion `(p, f) ↦ (p⁻¹, f^*)`). Off the excluded
stratum `p² = 1` with palindromic content. Project-local; one kind of the reducible quartic list
(top-edge kernel × cubic content), not a classification of reducible forms, not O2-complete, not a
BHCC statement. -/
theorem u0DeclEquiv_edgeCub_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECData e p f) (hd' : ECData e' p' f')
    (hw : ∃ v, MobiusPoleWitness (evalP (edgeCub e p f)) 0 1 v) :
    U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f')) ↔
      ECOrbit e p f e' p' f' := by
  refine ⟨ecOrbit_of_u0DeclEquiv hd hd', fun h ↦ ?_⟩
  obtain ⟨he3, -, hsupp, -, -⟩ := id hd
  rcases h with h | h
  · exact u0DeclEquiv_of_ecOrbit0 he3 hsupp h
  · have hsupp' : ∀ S ∈ cubSets, e ∈ S → fstar e f S = 0 := fun S _ h ↦ by simp [fstar, h]
    exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_edgeCub_inv hd hw)
      (u0DeclEquiv_of_ecOrbit0 he3 hsupp' h)

end Iff

/-! ## The excluded stratum -/

section Stratum

/-- **Palindromic content** on the excluded stratum (`e = 4`): `1` on `{0,1,2}` and on `{3,5,6}`,
`0` elsewhere. Project-local (Q18). -/
def palExample : Finset (Fin 8) → K := fun S ↦ if S = {0, 1, 2} ∨ S = {3, 5, 6} then 1 else 0

private theorem hec_pal_supp : ∀ S ∈ cubSets, (4 : Fin 8) ∈ S → (palExample S : K) = 0 := by
  intro S _ h
  simp only [palExample]
  rw [if_neg]
  rintro (rfl | rfl) <;> simp at h

private theorem hec_pal_sum {M : Type*} [AddCommMonoid M] (g : Finset (Fin 8) → M)
    (hg : ∀ S, ¬ (S = {0, 1, 2} ∨ S = {3, 5, 6}) → g S = 0) :
    ∑ S ∈ cubSets, g S = g {0, 1, 2} + g {3, 5, 6} := by
  have hA : ({0, 1, 2} : Finset (Fin 8)) ∈ cubSets := by decide
  have hB : ({3, 5, 6} : Finset (Fin 8)) ∈ cubSets := by decide
  have hAB : ({0, 1, 2} : Finset (Fin 8)) ≠ {3, 5, 6} := by decide
  rw [← sum_subset (s₁ := {{0, 1, 2}, {3, 5, 6}}) (by
      intro S hS
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl <;> assumption)
    (fun S _ hS ↦ hg S (by simpa only [mem_insert, mem_singleton] using hS)),
    sum_pair hAB]

private theorem hec_pal_F :
    facePull ({4, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ ((1 : K), (1 : K), (1 : K), (-1 : K)))
        (cubPoly palExample) =
      (X 0 + 1) * (X 1 + 1) * (X 2 + 1) * (X 3 - 1) * (X 5 - 1) * (X 6 - 1) +
        (X 0 - 1) * (X 1 - 1) * (X 2 - 1) * (X 3 + 1) * (X 5 + 1) * (X 6 + 1) := by
  rw [facePull_cubPoly_edge hec_pal_supp, hec_pal_sum]
  · have e1 : ({4, 7}ᶜ : Finset (Fin 8)) \ {0, 1, 2} = {3, 5, 6} := by decide
    have e2 : ({4, 7}ᶜ : Finset (Fin 8)) \ {3, 5, 6} = {0, 1, 2} := by decide
    rw [e1, e2]
    simp [palExample, prod_insert]
    ring
  · intro S hS
    simp [palExample, hS]

/-- **A sign-homogeneous pull off the edge family** (characteristic zero): on the excluded stratum
(`e = 4`, `p = 1`, palindromic content `palExample`), the pull by `g₀ = (1, 1, 1, -1)` is
sign-homogeneous. Project-local (Q18). -/
theorem signHom_pull_palExample [CharZero K] :
    SignHom (evalP (cubePull (edgeCub 4 1 palExample)
      (fun _ ↦ ((1 : K), (1 : K), (1 : K), (-1 : K))))) := by
  rw [cubePull_edgeCub_facePull (by decide) 1 hec_pal_supp, hec_pal_F]
  refine ⟨1, fun x ↦ ?_⟩
  simp only [evalP, map_mul, map_add, map_sub, eval_X, eval_C, map_one]
  ring

/-- **The pull is not homogeneous** (characteristic zero): its constant coefficient and its
coefficient at `X₀ ⋯ X₇` both equal `4`, so it is no scalar multiple of an edge quartic and the
rigidity theorem fails without the exclusion in `ECData`. Project-local (Q18). -/
theorem coeff_pull_palExample [CharZero K] :
    (cubePull (edgeCub 4 1 palExample) (fun _ ↦ ((1 : K), (1 : K), (1 : K), (-1 : K)))).coeff
        0 = 4 ∧
      (cubePull (edgeCub 4 1 palExample) (fun _ ↦ ((1 : K), (1 : K), (1 : K), (-1 : K)))).coeff
        (Multiaffine.squarefreeExponent Finset.univ) = 4 := by
  have he : (4 : Fin 8) ≠ 7 := by decide
  rw [cubePull_edgeCub_facePull he 1 hec_pal_supp]
  constructor
  · rw [hec_pal_F]
    change constantCoeff _ = _
    simp only [map_mul, map_add, map_sub, constantCoeff_X, constantCoeff_C, map_one]
    norm_num
  · have hu : (Finset.univ : Finset (Fin 8)) = {4, 7} ∪ {4, 7}ᶜ := (union_compl _).symm
    rw [hu, hec_coeff_kernel_mul he (polyMA_facePull _ _ _) (vars_facePull_subset _ _ _) _ _ _ _
      subset_rfl subset_rfl, hec_kc_e7 he, hec_coeff_raw hec_pal_supp 1 1 1 (-1) subset_rfl]
    have hM : ∀ S, ∏ k ∈ ({4, 7}ᶜ : Finset (Fin 8)), hecM (1 : K) 1 1 (-1) {4, 7}ᶜ S k = 1 :=
      fun S ↦ prod_eq_one fun k hk ↦ by simp only [hecM, if_pos hk]; split_ifs <;> rfl
    simp only [hM, mul_one]
    rw [hec_pal_sum]
    · simp [palExample]
      norm_num
    · intro S hS
      simp [palExample, hS]

end Stratum

end

end IntegrableSystems.CubeType.HomRedEdgeCub
