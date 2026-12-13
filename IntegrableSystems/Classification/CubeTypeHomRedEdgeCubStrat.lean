module

public import IntegrableSystems.Classification.CubeTypeHomRedEdgeCub
public import IntegrableSystems.Classification.CubeTypeHomRedSqQuadNadm

/-!
# The top-edge kernel with cubic content on the palindromic stratum

Blueprint chapter `Classification_CubeTypeHomRedEdgeCubStrat` (queue Q18, O2-E (b2)).

Scope: one kind of the reducible quartic list (top-edge kernel × cubic content), the forms
`(p X_e + X₇) · C_f` on the stratum `p² = 1` with complement-palindromic content (`EdgePal`) that
`ECData` excludes, minus the exceptional content space (all pair sums of `hStrat p f` vanish,
`h ∈ V`). Characteristic zero where stated. Not a classification of reducible forms, not
O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedEdgeCubStrat

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedEdgeCub
open IntegrableSystems.CubeType.HomRedSqQuadNadm (oddInv cubePull_checkerMu_const)
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul
    parityPure_left_of_mul facePull_edgeKernel)
open IntegrableSystems.CubeType.HomRedVertexCub
  (cubSets cubPoly CubData chiS coeff_cubPoly cubData_of_vcOrbit)
open IntegrableSystems.CubeType.HomRedSqQuad (signHom_of_parityPure)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the palindromic edge stratum -/

section Defs

/-- **The stratum-twisted content** `hStrat p f S = (-p)^{|S ∩ {1,2,3}|} f_S`. Project-local
(Q18). -/
def hStrat (p : K) (f : Finset (Fin 8) → K) (S : Finset (Fin 8)) : K :=
  (-p) ^ (S ∩ {1, 2, 3}).card * f S

/-- **The palindromic edge stratum** minus the exceptional content space: `e ∈ {4,5,6}`, `p² = 1`,
support condition, nonzero content, `EdgePal e f`, and some pair sum of `hStrat p f` nonzero.
Project-local (Q18). -/
def ECStrat (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) : Prop :=
  (e = 4 ∨ e = 5 ∨ e = 6) ∧ p ^ 2 = 1 ∧ (∀ S ∈ cubSets, e ∈ S → f S = 0) ∧ CubData f ∧
    EdgePal e f ∧ ¬ ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE (hStrat p f) T = 0

/-- **The odd-inverted content** `∑_S f_S c^{k_S} X_{S △ {1,2,3}}`. Project-local (Q18). -/
def oddContent (c : K) (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  ∑ S ∈ cubSets, C (f S * c ^ (S ∩ {1, 2, 3}).card) * ∏ u ∈ symmDiff S {1, 2, 3}, X u

/-- **The odd inversion** `Q_c = cubePull (edgeCub e p f) (oddInv c)`. Project-local (Q18). -/
def oddQ (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) (c : K) : MvPolynomial (Fin 8) K :=
  cubePull (edgeCub e p f) (oddInv c)

/-- **The stratum family**: edge quartics of the `ECOrbit0` orbit and their odd inversions.
Project-local (Q18). -/
def ecsFamily (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ e' p' f', ECOrbit0 e p f e' p' f' ∧
    (R = edgeCub e' p' f' ∨ ∃ c : K, c ≠ 0 ∧ R = oddQ e' p' f' c)

end Defs

section Helpers

private theorem hes_sub {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S ⊆ {7}ᶜ :=
  (mem_powersetCard.mp hS).1

private theorem hes_card {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S.card = 3 :=
  (mem_powersetCard.mp hS).2

private theorem hes_ne7 {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem hes_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hes_rho_seven : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl

private theorem hes_rho_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Symmetry.gen 2 e = 4 ∨ Symmetry.gen 2 e = 5 ∨ Symmetry.gen 2 e = 6 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem hes_card_edge {e : Fin 8} (he : e ≠ 7) :
    ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by
  rw [card_compl, card_pair he]; rfl

private theorem hes_subU {e : Fin 8} {S : Finset (Fin 8)} (hS : S ∈ cubSets) (heS : e ∉ S) :
    S ⊆ ({e, 7}ᶜ : Finset (Fin 8)) := by
  intro k hk
  have h7 := hes_sub hS hk
  simp only [mem_compl, mem_singleton] at h7
  simp only [mem_compl, mem_insert, mem_singleton, not_or]
  exact ⟨fun h ↦ heS (h ▸ hk), h7⟩

private theorem hes_compl_mem {e : Fin 8} (he : e ≠ 7) {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) :
    ({e, 7}ᶜ : Finset (Fin 8)) \ S ∈ cubSets ∧ e ∉ ({e, 7}ᶜ : Finset (Fin 8)) \ S := by
  refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, by simp⟩
  · intro k hk
    simp only [mem_sdiff, mem_compl, mem_insert, mem_singleton, not_or] at hk
    simp [hk.1.2]
  · rw [card_sdiff_of_subset (hes_subU hS heS), hes_card_edge he, hes_card hS]

private theorem hes_compl_compl {e : Fin 8} {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) :
    ({e, 7}ᶜ : Finset (Fin 8)) \ (({e, 7}ᶜ : Finset (Fin 8)) \ S) = S :=
  Finset.sdiff_sdiff_eq_self (hes_subU hS heS)

private theorem hes_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hes_chiS_sq (S : Finset (Fin 8)) : (chiS S : K) * chiS S = 1 := by
  rw [chiS, ← prod_mul_distrib]
  exact prod_eq_one fun k _ ↦ hes_chi_sq k

private theorem hes_mem_image_rho (A : Finset (Fin 8)) (k : Fin 8) :
    k ∈ A.image (Symmetry.gen 2) ↔ Symmetry.gen 2 k ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    rwa [hes_rho_rho]
  · intro h
    exact mem_image.mpr ⟨_, h, hes_rho_rho k⟩

private theorem hes_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  ext k; rw [hes_mem_image_rho, hes_mem_image_rho, hes_rho_rho]

private theorem hes_image_mem {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    S.image (Symmetry.gen 2) ∈ cubSets := by
  rw [cubSets, mem_powersetCard] at hS ⊢
  refine ⟨?_, by rw [card_image_of_injective _ (Symmetry.gen 2).injective, hS.2]⟩
  intro k hk
  rw [hes_mem_image_rho] at hk
  have := hS.1 hk
  simp only [mem_compl, mem_singleton] at this ⊢
  intro h; apply this; rw [h]; rfl

private theorem hes_image_sdiff (e : Fin 8) (S : Finset (Fin 8)) :
    (({Symmetry.gen 2 e, 7}ᶜ : Finset (Fin 8)) \ S.image (Symmetry.gen 2)).image
      (Symmetry.gen 2) = ({e, 7}ᶜ : Finset (Fin 8)) \ S := by
  ext k
  rw [hes_mem_image_rho]
  simp only [mem_sdiff, mem_compl, mem_insert, mem_singleton, hes_mem_image_rho, hes_rho_rho]
  have h1 : Symmetry.gen 2 k = Symmetry.gen 2 e ↔ k = e := (Symmetry.gen 2).injective.eq_iff
  have h2 : Symmetry.gen 2 k = 7 ↔ k = 7 := by
    rw [← hes_rho_seven]; exact (Symmetry.gen 2).injective.eq_iff
  rw [h1, h2]

private theorem hes_image_sdiff' (e : Fin 8) (S : Finset (Fin 8)) :
    (({Symmetry.gen 2 e, 7}ᶜ : Finset (Fin 8)) \ S).image (Symmetry.gen 2) =
      ({e, 7}ᶜ : Finset (Fin 8)) \ S.image (Symmetry.gen 2) := by
  have := hes_image_sdiff e (S.image (Symmetry.gen 2))
  rwa [hes_image_image] at this

private theorem hes_prod_U_chi {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    ∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), (checkerboard u : K) = -1 := by
  have he7 := hes_ne7 he
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have huniv : ∏ u, (checkerboard u : K) = 1 := by
    simp [Fin.prod_univ_eight, checkerboard]
  have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
  have h := prod_compl_mul_prod ({e, 7} : Finset (Fin 8)) (fun u ↦ (checkerboard u : K))
  rw [prod_pair he7, hce, hc7, huniv] at h
  linear_combination -h

private theorem hes_chiS_sdiff {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {S : Finset (Fin 8)}
    (hS : S ⊆ ({e, 7}ᶜ : Finset (Fin 8))) :
    (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) = -chiS S := by
  have h2 : (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) * chiS S = -1 := by
    rw [chiS, chiS, prod_sdiff hS, hes_prod_U_chi he]
  linear_combination (chiS S : K) * h2 -
    (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) * hes_chiS_sq (K := K) S

private theorem hes_chi_odd : ∀ s : Fin 8, s ≠ 7 →
    (checkerboard s : K) = if s ∈ ({1, 2, 3} : Finset (Fin 8)) then -1 else 1 := by
  intro s hs
  fin_cases s <;> simp [checkerboard] at hs ⊢

/-- On the three-sets, `χ(S) = (-1)^{|S ∩ {1,2,3}|}`. -/
private theorem hes_chiS_eq {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    (chiS S : K) = (-1) ^ (S ∩ {1, 2, 3}).card := by
  have h : ∀ s ∈ S, (checkerboard s : K) =
      if s ∈ ({1, 2, 3} : Finset (Fin 8)) then -1 else 1 := fun s hs ↦
    hes_chi_odd s (by simpa using hes_sub hS hs)
  rw [chiS, prod_congr rfl h, prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter]

private theorem hes_card_rho (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2) ∩ {1, 2, 3}).card = (S ∩ {1, 2, 3}).card := by
  have hO : ({1, 2, 3} : Finset (Fin 8)).image (Symmetry.gen 2) = {1, 2, 3} := by decide
  have e1 : S.image (Symmetry.gen 2) ∩ {1, 2, 3} = (S ∩ {1, 2, 3}).image (Symmetry.gen 2) := by
    rw [image_inter_of_injOn _ _ (fun _ _ _ _ h ↦ (Symmetry.gen 2).injective h), hO]
  rw [e1, card_image_of_injective _ (Symmetry.gen 2).injective]

private theorem hes_pairE_smul {g g' : Finset (Fin 8) → K} {t : K}
    (h : ∀ S ∈ cubSets, g' S = t * g S) (T : Finset (Fin 8)) : pairE g' T = t * pairE g T := by
  rw [pairE, pairE, mul_sum]
  exact sum_congr rfl fun S hS ↦ h S (mem_filter.mp hS).1

private theorem hes_pairE_rho (g : Finset (Fin 8) → K) (T : Finset (Fin 8)) :
    pairE (fun S ↦ g (S.image (Symmetry.gen 2))) T = pairE g (T.image (Symmetry.gen 2)) := by
  rw [pairE, pairE]
  refine sum_nbij' (fun S ↦ S.image (Symmetry.gen 2)) (fun S ↦ S.image (Symmetry.gen 2))
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hTS⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hes_image_mem hS, image_subset_image hTS⟩
  · intro S hS
    obtain ⟨hS, hTS⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨hes_image_mem hS, ?_⟩
    have := image_subset_image (f := Symmetry.gen 2) hTS
    rwa [hes_image_image] at this
  · intro S _; exact hes_image_image S
  · intro S _; exact hes_image_image S
  · intro S _; rfl

private theorem hes_pair_rho {e : Fin 8} {T : Finset (Fin 8)}
    (hT : T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2) :
    T.image (Symmetry.gen 2) ∈ ({Symmetry.gen 2 e, 7}ᶜ : Finset (Fin 8)).powersetCard 2 := by
  obtain ⟨hTU, hT2⟩ := mem_powersetCard.mp hT
  refine mem_powersetCard.mpr ⟨fun k hk ↦ ?_, by
    rw [card_image_of_injective _ (Symmetry.gen 2).injective, hT2]⟩
  rw [hes_mem_image_rho] at hk
  have := hTU hk
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at this ⊢
  refine ⟨fun h ↦ this.1 (by rw [h, hes_rho_rho]), fun h ↦ this.2 (by rw [h]; rfl)⟩

private theorem hes_edgeCub_congr (e : Fin 8) (p : K) {b b' : Finset (Fin 8) → K}
    (h : ∀ S ∈ cubSets, b' S = b S) : edgeCub e p b' = edgeCub e p b := by
  unfold edgeCub cubPoly
  exact congrArg (_ * ·) (sum_congr rfl fun S hS ↦ by rw [h S hS])

private theorem hes_edgeCub_smul (e : Fin 8) (p c : K) (b : Finset (Fin 8) → K) :
    edgeCub e p (fun S ↦ c * b S) = C c * edgeCub e p b := by
  simp only [edgeCub, cubPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]; ring

private theorem hes_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hes_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hes_polyMA_cubPoly (f : Finset (Fin 8) → K) : PolyMA (cubPoly f) := by
  refine hes_polyMA_sum _ _ fun S _ ↦ ?_
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) S
  rw [IntegrableSystems.CubeType.HomRedDecl.mono] at this
  exact hes_polyMA_C_mul this _

private theorem hes_vars_cubPoly {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) : (cubPoly f).vars ⊆ {e, 7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S hS ↦ ?_)
  by_cases hf : f S = 0
  · simp [hf]
  have heS : e ∉ S := fun h ↦ hf (hsupp S hS h)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (hes_subU hS heS hs)

private theorem hes_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hes_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := hes_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem hes_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem hes_kernel_eq (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) =
      (C k11 * X e + C k7) * (C 1 * X 7 + C 0) + (C ke * X e + C k0) := by
  simp only [map_one, map_zero, one_mul, add_zero]; ring

private theorem hes_polyMA_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    PolyMA (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) := by
  rw [hes_kernel_eq]
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_mul_le v _ _).trans ?_)
    ((hes_degreeOf_affine v e ke k0).trans (by split_ifs <;> omega)))
  have h1 := hes_degreeOf_affine v e k11 k7
  have h2 := hes_degreeOf_affine v 7 (1 : K) 0
  by_cases hv : e = v
  · have : ¬ (7 : Fin 8) = v := fun h ↦ he (hv.trans h.symm)
    simp only [hv, this, ↓reduceIte] at h1 h2 ⊢
    omega
  · simp only [hv, ↓reduceIte] at h1
    split_ifs at h2 <;> omega

private theorem hes_vars_kernel (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).vars ⊆
      {e, 7} := by
  rw [hes_kernel_eq]
  refine (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset ?_ ?_))
    ((hes_vars_affine e ke k0).trans ?_))
  · exact (hes_vars_affine e k11 k7).trans (by simp)
  · exact (hes_vars_affine 7 1 0).trans (by simp)
  · simp

private theorem hes_edge_kernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K) = C 0 * X e * X 7 + C p * X e + C 1 * X 7 + C 0 := by
  simp

private theorem hes_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem hes_coeff_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K)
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
    rw [hes_sqExp_empty]; rfl
  rw [mul_assoc, hXX, hX e, hX 7, hC k0, C_mul_monomial, C_mul_monomial, C_mul_monomial,
    mul_one, mul_one, mul_one, hes_coeff_add, hes_coeff_add, hes_coeff_add, coeff_monomial,
    coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hes_union_inter {Y X T : Finset (Fin 8)} (hX : X ⊆ Y) (hT : T ⊆ Yᶜ) :
    (X ∪ T) ∩ Y = X ∧ (X ∪ T) ∩ Yᶜ = T := by
  constructor <;> ext k <;> simp only [mem_inter, mem_union, mem_compl] <;>
    have h1 := @hX k <;> have h2 := @hT k <;> simp only [mem_compl] at h2 <;> tauto

private theorem hes_coeff_kernel_mul {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hFv : F.vars ⊆ {e, 7}ᶜ) (k11 ke k7 k0 : K) {X' T : Finset (Fin 8)}
    (hX : X' ⊆ {e, 7}) (hT : T ⊆ {e, 7}ᶜ) :
    ((C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0) * F).coeff
        (Multiaffine.squarefreeExponent (X' ∪ T)) =
      (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent X') * F.coeff (Multiaffine.squarefreeExponent T) := by
  obtain ⟨e1, e2⟩ := hes_union_inter hX hT
  rw [coeff_mul_of_disjoint (hes_polyMA_kernel he _ _ _ _) hF (hes_vars_kernel e _ _ _ _) hFv
    disjoint_compl_right, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1,
    e2]

private theorem hes_kc_empty {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent ∅) = k0 := by
  rw [hes_coeff_kernel he]; simp

private theorem hes_kc_e {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {e}) = ke := by
  rw [hes_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {e} := fun h ↦ by
    have : (7 : Fin 8) ∈ ({e} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this).symm
  have h2 : ({7} : Finset (Fin 8)) ≠ {e} := fun h ↦ he (singleton_injective h).symm
  simp [h1, h2]

private theorem hes_kc_7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {7}) = k7 := by
  rw [hes_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {7} := fun h ↦ by
    have : e ∈ ({7} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this)
  have h2 : ({e} : Finset (Fin 8)) ≠ {7} := fun h ↦ he (singleton_injective h)
  simp [h1, h2]

private theorem hes_kc_e7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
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
  rw [hes_coeff_kernel he]
  simp [h1, h2, h3]

private theorem hes_edgeCub_ne_zero {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f) : edgeCub e p f ≠ 0 := by
  obtain ⟨S, hS, hfS⟩ := hf
  have heS : e ∉ S := fun h ↦ hfS (hsupp S hS h)
  intro h
  have := coeff_edgeCub_seven he p hsupp hS heS
  rw [h, MvPolynomial.coeff_zero] at this
  exact hfS this.symm

private theorem hes_coeff_seven_gen {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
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
      have h7 := hes_sub hT hkT
      simp only [mem_compl, mem_singleton] at h7
      simp only [mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨hke, h7⟩
    rw [hset, edgeCub, hes_edge_kernel, hes_coeff_kernel_mul he (hes_polyMA_cubPoly f)
      (hes_vars_cubPoly hsupp) _ _ _ _ subset_rfl hTU, hes_kc_e7 he, zero_mul]
  · exact coeff_edgeCub_seven he p hsupp hT heT

private theorem hes_cubePull_add (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp [cubePull, add_mul, sum_add_distrib]

private theorem hes_cubePull_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (∑ i ∈ I, F i) μ = ∑ i ∈ I, cubePull (F i) μ := by
  simp only [cubePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem hes_cubePull_prod_X (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    cubePull (∏ k ∈ S, X k) μ = ∏ k, (if k ∈ S then C (μ k).1 * X k + C (μ k).2.1
      else C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  unfold cubePull
  rw [Finset.sum_eq_single S]
  · rw [Multiaffine.prod_X_eq_monomial, coeff_monomial]
    simp only [↓reduceIte, C_1, one_mul]
    rw [← prod_mul_prod_compl S]
    congr 1
    · exact prod_congr rfl fun k hk ↦ by simp [hk]
    · exact prod_congr rfl fun k hk ↦ by simp [(mem_compl.mp hk)]
  · intro T _ hT
    have hne : Multiaffine.squarefreeExponent S ≠ Multiaffine.squarefreeExponent T :=
      fun h ↦ hT (Multiaffine.squarefreeExponent_injective h).symm
    rw [Multiaffine.prod_X_eq_monomial, coeff_monomial]
    simp only [hne, ↓reduceIte, C_0, zero_mul]
  · intro h
    exact absurd (mem_univ S) h

/-- The odd inversion of a squarefree monomial. -/
private theorem hes_cubePull_prod_X_oddInv (A : Finset (Fin 8)) (c : K) :
    cubePull (∏ k ∈ A, X k) (oddInv c) =
      C (c ^ (A ∩ {1, 2, 3, 7}).card) * ∏ k ∈ symmDiff A {1, 2, 3, 7}, X k := by
  rw [hes_cubePull_prod_X]
  have h : ∀ k : Fin 8, (if k ∈ A then C (oddInv c k).1 * X k + C (oddInv c k).2.1
      else C (oddInv c k).2.2.1 * X k + C (oddInv c k).2.2.2 : MvPolynomial (Fin 8) K) =
      (if k ∈ A ∩ {1, 2, 3, 7} then C c else 1) *
        (if k ∈ symmDiff A {1, 2, 3, 7} then X k else 1) := by
    intro k
    fin_cases k <;> simp [oddInv, parMu, mem_symmDiff] <;> split_ifs <;> simp
  rw [prod_congr rfl fun k _ ↦ h k, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter,
    univ_inter, prod_const, map_pow]

end Helpers

/-! ## Elementary facts -/

section Basic

/-- **`ECOrbit0` preserves the stratum** (any field). Project-local (Q18). -/
theorem ecStrat_of_ecOrbit0 {e e' : Fin 8} {p p' : K} {f f' : Finset (Fin 8) → K}
    (hd : ECStrat e p f) (h : ECOrbit0 e p f e' p' f') : ECStrat e' p' f' := by
  obtain ⟨he3, hp2, hsupp, hcd, ⟨ε, hε, hpal⟩, hns⟩ := hd
  have he := hes_ne7 he3
  have hρ3 := hes_rho_edge he3
  have hρe := hes_ne7 hρ3
  obtain ⟨t, ht, ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩⟩ := h <;>
    subst e' p'
  · refine ⟨he3, hp2, fun S hS heS ↦ by rw [h1 S hS, hsupp S hS heS, mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inl h1⟩, ⟨ε, hε, fun S hS heS ↦ ?_⟩,
      fun hz ↦ hns fun T hT ↦ ?_⟩
    · rw [h1 _ (hes_compl_mem he hS heS).1, h1 S hS, hpal S hS heS]; ring
    · have := hz T hT
      rw [hes_pairE_smul (g := hStrat p f) (t := t)
        (fun S hS ↦ by simp only [hStrat]; rw [h1 S hS]; ring)] at this
      exact (mul_eq_zero.mp this).resolve_left ht
  · refine ⟨he3, by rw [neg_sq]; exact hp2,
      fun S hS heS ↦ by rw [h1 S hS, hsupp S hS heS, mul_zero, mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inl h1)⟩, ⟨-ε, by rw [neg_sq]; exact hε,
        fun S hS heS ↦ ?_⟩, fun hz ↦ hns fun T hT ↦ ?_⟩
    · rw [h1 _ (hes_compl_mem he hS heS).1, h1 S hS, hes_chiS_sdiff he3 (hes_subU hS heS),
        hpal S hS heS]; ring
    · have := hz T hT
      rw [hes_pairE_smul (g := hStrat p f) (t := t)
        (fun S hS ↦ by simp only [hStrat]; rw [h1 S hS, hes_chiS_eq hS, neg_neg, neg_pow p]
                       ring)] at this
      exact (mul_eq_zero.mp this).resolve_left ht
  · refine ⟨hρ3, hp2, fun S hS heS ↦ by
        rw [h1 S hS, hsupp _ (hes_image_mem hS) (by rwa [hes_mem_image_rho]), mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inr (Or.inl h1))⟩, ⟨ε, hε, fun S hS heS ↦ ?_⟩,
      fun hz ↦ hns fun T hT ↦ ?_⟩
    · have heS' : e ∉ S.image (Symmetry.gen 2) := by rwa [hes_mem_image_rho]
      rw [h1 _ (hes_compl_mem hρe hS heS).1, h1 S hS, hes_image_sdiff',
        hpal _ (hes_image_mem hS) heS']; ring
    · have := hz _ (hes_pair_rho hT)
      rw [hes_pairE_smul (g := fun S ↦ hStrat p f (S.image (Symmetry.gen 2))) (t := t)
        (fun S hS ↦ by simp only [hStrat]; rw [h1 S hS, hes_card_rho]; ring), hes_pairE_rho,
        hes_image_image] at this
      exact (mul_eq_zero.mp this).resolve_left ht
  · refine ⟨hρ3, by rw [neg_sq]; exact hp2, fun S hS heS ↦ by
        rw [h1 S hS, hsupp _ (hes_image_mem hS) (by rwa [hes_mem_image_rho]), mul_zero,
          mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inr (Or.inr h1))⟩,
      ⟨-ε, by rw [neg_sq]; exact hε, fun S hS heS ↦ ?_⟩, fun hz ↦ hns fun T hT ↦ ?_⟩
    · have heS' : e ∉ S.image (Symmetry.gen 2) := by rwa [hes_mem_image_rho]
      rw [h1 _ (hes_compl_mem hρe hS heS).1, h1 S hS, hes_image_sdiff',
        hpal _ (hes_image_mem hS) heS', hes_chiS_sdiff hρ3 (hes_subU hS heS)]; ring
    · have := hz _ (hes_pair_rho hT)
      rw [hes_pairE_smul (g := fun S ↦ hStrat p f (S.image (Symmetry.gen 2))) (t := t)
        (fun S hS ↦ by
          simp only [hStrat]
          rw [h1 S hS, hes_card_rho, hes_chiS_eq hS, neg_neg, neg_pow p]
          ring), hes_pairE_rho, hes_image_image] at this
      exact (mul_eq_zero.mp this).resolve_left ht

/-- **The complemented content on the stratum** (any field): with the support condition and
`f_{U_e \ S} = ε f_S`, `fstar e f = ε f` on the three-sets. Project-local (Q18). -/
theorem fstar_eq_of_edgePal {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {ε : K}
    (hε : ∀ S ∈ cubSets, e ∉ S → f (({e, 7}ᶜ : Finset (Fin 8)) \ S) = ε * f S) :
    ∀ S ∈ cubSets, fstar e f S = ε * f S := by
  intro S hS
  by_cases heS : e ∈ S
  · simp [fstar, heS, hsupp S hS heS]
  · rw [fstar, if_neg heS, hε S hS heS]

/-- **The anti-diagonal shape on the stratum is a scalar** (any field):
`antiEdgeCub e p f = (p ε) · edgeCub e p f` with `ε² = 1`. Project-local (Q18). -/
theorem antiEdgeCub_strat {e : Fin 8} {p : K} {f : Finset (Fin 8) → K} (hd : ECStrat e p f) :
    ∃ ε : K, ε ^ 2 = 1 ∧ antiEdgeCub e p f = C (p * ε) * edgeCub e p f := by
  obtain ⟨he3, hp2, hsupp, -, ⟨ε, hε, hpal⟩, -⟩ := hd
  have hp : p ≠ 0 := by rintro rfl; norm_num at hp2
  have hpinv : p⁻¹ = p := inv_eq_of_mul_eq_one_right (by linear_combination hp2)
  refine ⟨ε, hε, ?_⟩
  rw [antiEdgeCub_eq he3 hp hsupp, hpinv,
    hes_edgeCub_congr e p (b := fun S ↦ ε * f S) (fstar_eq_of_edgePal hsupp hpal),
    hes_edgeCub_smul, ← mul_assoc, ← C_mul]

private theorem hes_edgeCub_expand {e : Fin 8} (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) :
    edgeCub e p f = ∑ S ∈ cubSets, (C (p * f S) * ∏ k ∈ insert e S, X k +
      C (f S) * ∏ k ∈ insert 7 S, X k) := by
  rw [edgeCub, cubPoly, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases heS : e ∈ S
  · simp [hsupp S hS heS]
  · have h7S : (7 : Fin 8) ∉ S := fun h ↦ by simpa using hes_sub hS h
    rw [prod_insert heS, prod_insert h7S, C_mul]; ring

private theorem hes_set_e {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6) {S : Finset (Fin 8)}
    (heS : e ∉ S) (h7S : (7 : Fin 8) ∉ S) :
    insert e S ∩ {1, 2, 3, 7} = S ∩ {1, 2, 3} ∧
      symmDiff (insert e S) {1, 2, 3, 7} = insert e (insert 7 (symmDiff S {1, 2, 3})) ∧
      e ∉ insert 7 (symmDiff S {1, 2, 3}) ∧ (7 : Fin 8) ∉ symmDiff S {1, 2, 3} := by
  rcases he3 with rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try ext k) <;> (try fin_cases k) <;>
    simp [mem_symmDiff, heS, h7S]

private theorem hes_set_7 {S : Finset (Fin 8)} (h7S : (7 : Fin 8) ∉ S) :
    insert 7 S ∩ {1, 2, 3, 7} = insert 7 (S ∩ {1, 2, 3}) ∧
      symmDiff (insert 7 S) {1, 2, 3, 7} = symmDiff S {1, 2, 3} ∧
      (7 : Fin 8) ∉ S ∩ {1, 2, 3} := by
  refine ⟨?_, ?_, ?_⟩ <;> (try ext k) <;> (try fin_cases k) <;> simp [mem_symmDiff, h7S]

/-- **The odd inversion of an edge quartic** (any field, `e ∈ {4,5,6}`, support condition):
`oddQ e p f c = (p X_e X₇ + c) · oddContent c f`. Project-local (Q18). -/
theorem oddQ_eq {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (p c : K) :
    oddQ e p f c = (C p * X e * X 7 + C c) * oddContent c f := by
  rw [oddQ, hes_edgeCub_expand p hsupp, hes_cubePull_sum, oddContent, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases heS : e ∈ S
  · simp [hsupp S hS heS, hes_cubePull_add, cubePull_C_mul, cubePull]
  have h7S : (7 : Fin 8) ∉ S := fun h ↦ by simpa using hes_sub hS h
  obtain ⟨a1, a2, a3, a4⟩ := hes_set_e he heS h7S
  obtain ⟨b1, b2, b3⟩ := hes_set_7 h7S
  rw [hes_cubePull_add, cubePull_C_mul, cubePull_C_mul, hes_cubePull_prod_X_oddInv,
    hes_cubePull_prod_X_oddInv, a1, a2, b1, b2, prod_insert a3, prod_insert a4,
    card_insert_of_notMem b3]
  simp only [map_mul, map_pow]
  ring

/-- **Recognition of edge quartics from base data** (any field): `e, e' ∈ {4,5,6}`, `p ≠ 0`,
both support conditions, both contents nonzero, and `edgeCub e' p' f' = c · edgeCub e p f` give
`c ≠ 0`, `e' = e`, `p' = p`, `f' = c f` on the three-sets (the stratum is not excluded).
Project-local (Q18). -/
theorem eq_of_edgeCub_eq_base {e e' : Fin 8} {p p' : K} {f f' : Finset (Fin 8) → K}
    (he3 : e = 4 ∨ e = 5 ∨ e = 6) (he3' : e' = 4 ∨ e' = 5 ∨ e' = 6) (hp : p ≠ 0)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hsupp' : ∀ S ∈ cubSets, e' ∈ S → f' S = 0)
    (hf : CubData f) (hf' : CubData f') {c : K}
    (h : edgeCub e' p' f' = C c * edgeCub e p f) :
    c ≠ 0 ∧ e' = e ∧ p' = p ∧ ∀ S ∈ cubSets, f' S = c * f S := by
  obtain ⟨S0, hS0, hf0⟩ := hf
  have he := hes_ne7 he3
  have he' := hes_ne7 he3'
  have hc : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at h
    exact hes_edgeCub_ne_zero he' p' hsupp' hf' h
  have hff : ∀ S ∈ cubSets, f' S = c * f S := by
    intro S hS
    have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({7} ∪ S))) h
    simp only [coeff_C_mul] at e1
    rwa [hes_coeff_seven_gen he' p' hsupp' hS, hes_coeff_seven_gen he p hsupp hS] at e1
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
      union_subset (singleton_subset_iff.mpr heU) (hes_subU hS0 he'S0)
    have hset : ({e} ∪ S0 : Finset (Fin 8)) = ∅ ∪ ({e} ∪ S0) := (empty_union _).symm
    rw [hset, edgeCub, hes_edge_kernel, hes_coeff_kernel_mul he' (hes_polyMA_cubPoly f')
      (hes_vars_cubPoly hsupp') _ _ _ _ (empty_subset _) hsub, hes_kc_empty he', zero_mul] at e1
    exact mul_ne_zero hc (mul_ne_zero hp hf0) e1.symm

end Basic

/-! ## Project-local Mathlib supplement — separation from the off-stratum data -/

section Sep

private theorem hes_pal_smul {e : Fin 8} (he : e ≠ 7) {f f' : Finset (Fin 8) → K} {t : K}
    (ht : t ≠ 0) (h1 : ∀ S ∈ cubSets, f' S = t * f S) (hP : EdgePal e f') : EdgePal e f := by
  obtain ⟨ε, hε, H⟩ := hP
  refine ⟨ε, hε, fun S hS heS ↦ ?_⟩
  have h := H S hS heS
  rw [h1 _ (hes_compl_mem he hS heS).1, h1 S hS] at h
  have : t * (f (({e, 7}ᶜ : Finset (Fin 8)) \ S) - ε * f S) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht)

/-- **Stratum and off-stratum data are never declared-equivalent** (characteristic zero): for
`ECData e p f` and `ECStrat e' p' f'`, `edgeCub e p f ≁ edgeCub e' p' f'`. Project-local (Q18); one
kind of the reducible quartic list, not O2-complete, not BHCC. -/
theorem not_u0DeclEquiv_edgeCub_strat_of_ecData [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECData e p f) (hs : ECStrat e' p' f') :
    ¬ U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f')) := by
  intro h
  obtain ⟨he3', hp2', hsupp', hf', hpal', -⟩ := hs
  obtain ⟨R, ⟨e2, p2, b2, hb2, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_ecFamily hd)
    (twistClosed_ecFamily hd)
    ⟨e, p, f, Or.inl ⟨1, one_ne_zero, Or.inl ⟨rfl, rfl, fun S _ ↦ by ring⟩⟩, rfl⟩ h
  obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
  have hcond : ∃ e3 b3, ECOrbit e p f e3 p2 b3 ∧
      cond ε (rename (Symmetry.gen 2) (edgeCub e2 p2 b2)) (edgeCub e2 p2 b2) =
        edgeCub e3 p2 b3 := by
    cases ε
    · exact ⟨e2, b2, hb2, rfl⟩
    · exact ⟨_, _, ecOrbit_rho hb2, rename_edgeCub e2 p2 b2⟩
  obtain ⟨e3, b3, hb3, hsrc⟩ := hcond
  rw [hsrc] at hE
  have hsign : SignHom (evalP (C κ * cubePull (edgeCub e3 p2 b3) (fun _ ↦ g))) :=
    hE ▸ signHom_edgeCub e' p' f'
  have hd3 := ecData_of_ecOrbit hd hb3
  obtain ⟨he33, hp3, hsupp3, -, -⟩ := ecData_of_ecOrbit hd hb3
  have key : ∀ {e4 : Fin 8} {p4 : K} {b4 : Finset (Fin 8) → K}, ECData e4 p4 b4 → ∀ {c : K},
      edgeCub e' p' f' = C c * edgeCub e4 p4 b4 → False := by
    intro e4 p4 b4 hd4 c hE4
    obtain ⟨he4, hp4, hsupp4, hf4, hns4⟩ := hd4
    obtain ⟨hc, h1, h2, hff⟩ := eq_of_edgeCub_eq_base he4 he3' hp4 hsupp4 hsupp' hf4 hf' hE4
    rw [h1] at hpal'
    rw [h2] at hp2'
    exact hns4 ⟨hp2', hes_pal_smul (hes_ne7 he4) hc hff hpal'⟩
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_edgeCub hd3 hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    rw [heq, ← mul_assoc, ← C_mul] at hE
    exact key hd3 hE
  · simp only at h1 h2 heq
    subst h1 h2
    rw [heq, antiEdgeCub_eq he33 hp3 hsupp3, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul] at hE
    exact key (ecData_of_ecOrbit hd (ecOrbit_inv hd hb3)) hE

end Sep

/-! ## Project-local Mathlib supplement — interior evaluations -/

section Eval

private theorem hes_facePull_sum {ι : Type*} (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K) :
    facePull U μ (∑ i ∈ I, F i) = ∑ i ∈ I, facePull U μ (F i) := by
  simp only [facePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem hes_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

private theorem hes_cubPoly_monomial (f : Finset (Fin 8) → K) :
    cubPoly f = ∑ S ∈ cubSets, monomial (Multiaffine.squarefreeExponent S) (f S) := by
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

/-- The face pullback of the cubic content by a slot-dependent datum. -/
private theorem hes_facePull_cubPoly {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (μ : Fin 8 → K × K × K × K) :
    facePull {e, 7}ᶜ μ (cubPoly f) =
      ∑ S ∈ cubSets, C (f S) * (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ S, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [hes_cubPoly_monomial, hes_facePull_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hf : f S = 0
  · rw [hf, monomial_zero]; simp [facePull]
  · exact hes_facePull_monomial (hes_subU hS fun h ↦ hf (hsupp S hS h)) _ _

private theorem hes_eval_facePull {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) :
    eval x (facePull {e, 7}ᶜ μ (cubPoly f)) =
      ∑ S ∈ cubSets, f S * (∏ k ∈ S, ((μ k).1 * x k + (μ k).2.1)) *
        ∏ k ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ S, ((μ k).2.2.1 * x k + (μ k).2.2.2) := by
  rw [hes_facePull_cubPoly hsupp]
  simp only [map_sum, map_mul, map_prod, map_add, eval_C, eval_X]

/-- Sums over the three-sets through a pair `T ⊆ U_e`. -/
private theorem hes_sum_pairs {e : Fin 8} (he : e ≠ 7) {T : Finset (Fin 8)}
    (hT : T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2) (G : Finset (Fin 8) → K)
    (hG : ∀ S ∈ cubSets, G S ≠ 0 → S ⊆ ({e, 7}ᶜ : Finset (Fin 8)) ∧ T ⊆ S) :
    ∑ S ∈ cubSets, G S = ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ T, G (insert s T) := by
  obtain ⟨hTU, hT2⟩ := mem_powersetCard.mp hT
  symm
  refine sum_bij_ne_zero (fun s _ _ ↦ insert s T) ?_ ?_ ?_ ?_
  · intro s hs _
    obtain ⟨hsU, hsT⟩ := mem_sdiff.mp hs
    refine mem_powersetCard.mpr ⟨?_, by rw [card_insert_of_notMem hsT, hT2]⟩
    intro k hk
    have : k ∈ ({e, 7}ᶜ : Finset (Fin 8)) := by
      rcases mem_insert.mp hk with rfl | hk
      · exact hsU
      · exact hTU hk
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at this ⊢
    exact this.2
  · intro s hs _ s' hs' _ h
    have : s ∈ insert s' T := h ▸ mem_insert_self s T
    rcases mem_insert.mp this with h1 | h1
    · exact h1
    · exact absurd h1 (mem_sdiff.mp hs).2
  · intro S hS hG0
    obtain ⟨hSU, hTS⟩ := hG S hS hG0
    have h1 : (S \ T).card = 1 := by rw [card_sdiff_of_subset hTS, hes_card hS, hT2]
    obtain ⟨s, hs⟩ := card_eq_one.mp h1
    have hsS : s ∈ S \ T := hs ▸ mem_singleton_self s
    obtain ⟨hsS', hsT⟩ := mem_sdiff.mp hsS
    have heq : insert s T = S := by
      ext k
      simp only [mem_insert]
      constructor
      · rintro (rfl | hk)
        · exact hsS'
        · exact hTS hk
      · intro hk
        by_cases hkT : k ∈ T
        · exact Or.inr hkT
        · have : k ∈ S \ T := mem_sdiff.mpr ⟨hk, hkT⟩
          rw [hs] at this
          exact Or.inl (mem_singleton.mp this)
    refine ⟨s, mem_sdiff.mpr ⟨hSU hsS', hsT⟩, by rw [heq]; exact hG0, heq⟩
  · intro s _ _; rfl

/-- **Interior evaluation, slot-dependent datum** (characteristic zero): if `c_u, d_u, Δ_u ≠ 0` on
`U_e` and the content pullback by `μ` is parity-pure, then for every pair `T ⊆ U_e`,
`∑_{s ∈ U_e \ T} f_{T ∪ {s}} σ_s / (c_s d_s) = 0`. Project-local (Q18). -/
theorem pairW_eq_zero_of_parityPure [CharZero K] {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    {μ : Fin 8 → K × K × K × K}
    (hc : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), (μ u).2.2.1 ≠ 0)
    (hd : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), (μ u).2.2.2 ≠ 0)
    (hΔ : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), gdet (μ u) ≠ 0)
    (hP : ParityPure (facePull ({e, 7}ᶜ : Finset (Fin 8)) μ (cubPoly f)))
    {T : Finset (Fin 8)} (hT : T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2)) :
    ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ T, f (insert s T) *
      (((μ s).1 * (μ s).2.2.2 + (μ s).2.1 * (μ s).2.2.1) / ((μ s).2.2.1 * (μ s).2.2.2)) = 0 := by
  have he := hes_ne7 he3
  obtain ⟨hTU, hT2⟩ := mem_powersetCard.mp hT
  obtain ⟨ε, hε⟩ := signHom_of_parityPure (polyMA_facePull _ _ _) hP
  set U : Finset (Fin 8) := {e, 7}ᶜ with hU
  set x : Fin 8 → K := fun k ↦ if k ∈ T then -((μ k).2.2.2 / (μ k).2.2.1)
    else (μ k).2.2.2 / (μ k).2.2.1 with hx
  have hzT : ∀ u ∈ T, (μ u).2.2.1 * x u + (μ u).2.2.2 = 0 := by
    intro u hu
    simp only [hx, if_pos hu]
    field_simp [hc u (hTU hu)]
    ring
  have hneg : evalP (facePull U μ (cubPoly f)) (fun k ↦ -x k) = 0 := by
    simp only [evalP]
    rw [hes_eval_facePull hsupp]
    refine sum_eq_zero fun S hS ↦ ?_
    by_cases hf : f S = 0
    · simp [hf]
    have hSU := hes_subU hS fun h ↦ hf (hsupp S hS h)
    have hn : ¬ (U \ T ⊆ S) := fun h ↦ by
      have := card_le_card h
      rw [card_sdiff_of_subset hTU, hes_card_edge he, hT2, hes_card hS] at this
      omega
    obtain ⟨u, huT, huS⟩ := not_subset.mp hn
    obtain ⟨huU, huT'⟩ := mem_sdiff.mp huT
    rw [prod_eq_zero (i := u) (mem_sdiff.mpr ⟨huU, huS⟩), mul_zero]
    simp only [hx, if_neg huT']
    field_simp [hc u huU]
    ring
  have hzero : evalP (facePull U μ (cubPoly f)) x = 0 := by
    have := hε (fun j ↦ -x j)
    simp only [neg_neg] at this
    rw [this, hneg, mul_zero]
  simp only [evalP] at hzero
  rw [hes_eval_facePull hsupp, hes_sum_pairs he hT] at hzero
  swap
  · intro S hS hG
    have hf : f S ≠ 0 := fun h ↦ hG (by rw [h]; ring)
    refine ⟨hes_subU hS fun h ↦ hf (hsupp S hS h), fun u hu ↦ ?_⟩
    by_contra huS
    exact hG (by rw [prod_eq_zero (i := u) (mem_sdiff.mpr ⟨hTU hu, huS⟩) (hzT u hu), mul_zero])
  set A : K := ∏ k ∈ T, (-(gdet (μ k)) / (μ k).2.2.1) with hA
  set B : K := ∏ k ∈ U \ T, (2 * (μ k).2.2.2) with hB
  have hterm : ∀ s ∈ U \ T, f (insert s T) * (∏ k ∈ insert s T, ((μ k).1 * x k + (μ k).2.1)) *
      ∏ k ∈ U \ insert s T, ((μ k).2.2.1 * x k + (μ k).2.2.2) =
      (A * B / 2) * (f (insert s T) *
        (((μ s).1 * (μ s).2.2.2 + (μ s).2.1 * (μ s).2.2.1) / ((μ s).2.2.1 * (μ s).2.2.2))) := by
    intro s hs
    obtain ⟨hsU, hsT⟩ := mem_sdiff.mp hs
    have h1 : ∏ k ∈ T, ((μ k).1 * x k + (μ k).2.1) = A :=
      prod_congr rfl fun k hk ↦ by
        simp only [hx, if_pos hk, gdet]
        field_simp [hc k (hTU hk)]
        ring
    have h2 : ∏ k ∈ U \ insert s T, ((μ k).2.2.1 * x k + (μ k).2.2.2) =
        ∏ k ∈ (U \ T).erase s, (2 * (μ k).2.2.2) := by
      rw [sdiff_insert]
      refine prod_congr rfl fun k hk ↦ ?_
      obtain ⟨-, hk⟩ := mem_erase.mp hk
      obtain ⟨hkU, hkT⟩ := mem_sdiff.mp hk
      simp only [hx, if_neg hkT]
      field_simp [hc k hkU]
      ring
    have h3 : B = 2 * (μ s).2.2.2 * ∏ k ∈ (U \ T).erase s, (2 * (μ k).2.2.2) :=
      (mul_prod_erase _ (fun k ↦ 2 * (μ k).2.2.2) hs).symm
    rw [prod_insert hsT, h1, h2, h3]
    simp only [hx, if_neg hsT]
    field_simp [hc s hsU, hd s hsU]
  rw [sum_congr rfl hterm, ← mul_sum] at hzero
  have hAB : A * B / 2 ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ ?_) two_ne_zero
    · exact prod_ne_zero_iff.mpr fun k hk ↦
        div_ne_zero (neg_ne_zero.mpr (hΔ k (hTU hk))) (hc k (hTU hk))
    · exact prod_ne_zero_iff.mpr fun k hk ↦
        mul_ne_zero two_ne_zero (hd k (mem_sdiff.mp hk).1)
  exact (mul_eq_zero.mp hzero).resolve_left hAB

/-- `∑_{s ∈ U_e \ T} f_{T ∪ {s}} = E_T(f)` for a pair `T ⊆ U_e` (support condition). -/
private theorem hes_pairE_eq_sum {e : Fin 8} (he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {T : Finset (Fin 8)}
    (hT : T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2) :
    pairE f T = ∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ T, f (insert s T) := by
  rw [pairE, sum_filter, hes_sum_pairs he hT]
  · refine sum_congr rfl fun s _ ↦ ?_
    rw [if_pos (subset_insert s T)]
  · intro S hS hG
    by_cases hTS : T ⊆ S
    · rw [if_pos hTS] at hG
      exact ⟨hes_subU hS fun h ↦ hG (hsupp S hS h), hTS⟩
    · rw [if_neg hTS] at hG; exact absurd rfl hG

/-- **Interior evaluation, common datum** (characteristic zero): if `Δ, γ, δ ≠ 0` and the content
pullback by `g` is parity-pure, then `σ · E_T(f) = 0` for every pair `T ⊆ U_e`. Project-local
(Q18). -/
theorem sigma_mul_pairE_of_parityPure [CharZero K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {α β γ δ : K}
    (hg : gdet (α, β, γ, δ) ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hP : ParityPure (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, δ)) (cubPoly f)))
    {T : Finset (Fin 8)} (hT : T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2)) :
    (α * δ + β * γ) * pairE f T = 0 := by
  have h := pairW_eq_zero_of_parityPure he hsupp (μ := fun _ ↦ (α, β, γ, δ))
    (fun _ _ ↦ hγ) (fun _ _ ↦ hδ) (fun _ _ ↦ hg) hP hT
  simp only at h
  rw [← sum_mul, ← hes_pairE_eq_sum (hes_ne7 he) hsupp hT] at h
  have h2 : (α * δ + β * γ) * pairE f T = (γ * δ) * (pairE f T * ((α * δ + β * γ) / (γ * δ))) := by
    field_simp
  rw [h2, h, mul_zero]

private theorem hes_eval_smul {F : MvPolynomial (Fin 8) K} {n : ℕ} (hF : F.IsHomogeneous n)
    (t : K) (x : Fin 8 → K) : eval (fun k ↦ t * x k) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdeg := hF.degree_eq_sum_deg_support hd
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [← hdeg]
  ring

private theorem hes_prod_ite (A T : Finset (Fin 8)) (p q : K) :
    ∏ k ∈ A, (if k ∈ T then p else q) = p ^ (A ∩ T).card * q ^ (A \ T).card := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, filter_notMem_eq_sdiff]

/-- **Homogeneous content pulls at `σ = 0`** (characteristic zero): if `Δ ≠ 0`, `σ = 0` and the
content pullback by `g` is homogeneous of degree `3`, every pair sum `E_T(f)` vanishes.
Project-local (Q18). -/
theorem pairE_eq_zero_of_isHomogeneous_facePull [CharZero K] {e : Fin 8}
    (he : e = 4 ∨ e = 5 ∨ e = 6) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0)
    (hσ : α * δ + β * γ = 0)
    (hH : (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, δ)) (cubPoly f)).IsHomogeneous 3)
    {T : Finset (Fin 8)} (hT : T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2)) :
    pairE f T = 0 := by
  have he7 := hes_ne7 he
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
    rw [hF, hes_eval_facePull hsupp]
    exact sum_congr rfl fun S _ ↦ by ring
  have hzero1 : eval x0 F = 0 := by
    have := hval 1
    simp only [one_mul] at this
    rw [this]
    refine sum_eq_zero fun S hS ↦ ?_
    have hn : ¬ S ⊆ T := fun h ↦ by
      have := card_le_card h
      rw [hes_card hS, hT2] at this
      omega
    obtain ⟨k, hkS, hkT⟩ := not_subset.mp hn
    rw [prod_eq_zero (i := k) hkS (by simp only [hx0, if_neg hkT, ha]; field_simp; ring),
      zero_mul, mul_zero]
  have hzt : ∀ t : K, ∑ S ∈ cubSets, f S * ((∏ k ∈ S, (α * (t * x0 k) + a)) *
      ∏ k ∈ U \ S, (γ * (t * x0 k) + δ)) = 0 := by
    intro t
    rw [← hval, hes_eval_smul hH, hzero1, mul_zero]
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
      rw [card_sdiff_of_subset hSU, hes_card_edge he7, hes_card hS]
    have hi : (U \ S) ∩ T = T \ S := by
      ext k
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hTU h1, h2⟩, h1⟩
    rw [inter_comm] at c2
    rw [hes_card hS] at c1
    rw [hT2] at c2
    rw [hUS, hi] at c3
    rw [e1, e2, hes_prod_ite, hes_prod_ite, hi]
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
    have hSU := hes_subU hS fun h ↦ hf (hsupp S hS h)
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

end Eval

/-! ## Project-local Mathlib supplement — rigidity on the stratum -/

section Rigid

private theorem hes_cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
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

private theorem hes_kernel_parity {e : Fin 8} (he : e ≠ 7) {k11 ke k7 k0 : K}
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
    · exact ⟨{e, 7}, by rw [hes_kc_e7 he]; exact h, by rw [card_pair he]; decide⟩
    · exact ⟨∅, by rw [hes_kc_empty he]; exact h, by simp⟩
  obtain ⟨T, hT, hTo⟩ : ∃ T : Finset (Fin 8), (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 +
      C k0 : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent T) ≠ 0 ∧
      ¬ Even T.card := by
    rcases h2 with h | h
    · exact ⟨{e}, by rw [hes_kc_e he]; exact h, by simp⟩
    · exact ⟨{7}, by rw [hes_kc_7 he]; exact h, by simp⟩
  exact hTo ((hP S T hS hT).mp hSe)

private theorem hes_p_cases {p : K} (hp2 : p ^ 2 = 1) : p = 1 ∨ p = -1 := by
  have : (p - 1) * (p + 1) = 0 := by linear_combination hp2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

private theorem hes_hStrat_neg_one (f : Finset (Fin 8) → K) : hStrat (-1) f = f := by
  funext S; simp [hStrat]

/-- The common setup of a sign-homogeneous pull: kernel and content are parity-pure. -/
private theorem hes_pull_setup [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (he : e ≠ 7) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f) {α β γ δ : K}
    (hg : gdet (α, β, γ, δ) ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (edgeCub e p f) (fun _ ↦ (α, β, γ, δ))))) :
    ParityPure (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (α, β, γ, δ)) (cubPoly f)) ∧
      (((p + 1) * α * γ = 0 ∧ (p + 1) * β * δ = 0) ∨
        (p * α * δ + β * γ = 0 ∧ p * β * γ + α * δ = 0)) := by
  have hMA : PolyMA (C κ * cubePull (edgeCub e p f) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  have hne := hes_cubePull_ne_zero (polyMA_edgeCub he p hsupp)
    (hes_edgeCub_ne_zero he p hsupp hf) hg
  rw [cubePull_edgeCub_facePull he p hsupp] at hPP hne
  have hF : PolyMA (facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f)) :=
    polyMA_facePull _ _ _
  have hFv : (facePull {e, 7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f)).vars ⊆ {e, 7}ᶜ :=
    vars_facePull_subset _ _ _
  obtain ⟨hQ0, hF0⟩ := mul_ne_zero_iff.mp hne
  exact ⟨parityPure_right_of_mul (hes_polyMA_kernel he _ _ _ _) hF
    (hes_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hQ0,
    hes_kernel_parity he (parityPure_left_of_mul (hes_polyMA_kernel he _ _ _ _) hF
    (hes_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hF0)⟩

/-- **Sign-homogeneous pulls of stratum members** (characteristic zero, `ECStrat e p f`,
`gdet g ≠ 0`, `κ ≠ 0`): `g` is diagonal, anti-diagonal, or `σ = αδ + βγ = 0`. Project-local
(Q18); one kind of the reducible quartic list, not O2-complete, not BHCC. -/
theorem signHom_pull_edgeCub_strat [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECStrat e p f) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (edgeCub e p f) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) ∨
      g.1 * g.2.2.2 + g.2.1 * g.2.2.1 = 0 := by
  obtain ⟨he3, hp2, hsupp, hf, -, hns⟩ := hd
  have he := hes_ne7 he3
  obtain ⟨α, β, γ, δ⟩ := g
  obtain ⟨hFP, hK⟩ := hes_pull_setup he hsupp hf hg hκ h
  have hg0 := hg
  simp only [gdet] at hg ⊢
  rcases hes_p_cases hp2 with rfl | rfl
  · rcases hK with ⟨h11, h0⟩ | ⟨h1, -⟩
    · have h2 : (2 : K) ≠ 0 := two_ne_zero
      have hαγ : α * γ = 0 := by
        have : (2 : K) * (α * γ) = 0 := by linear_combination h11
        exact (mul_eq_zero.mp this).resolve_left h2
      have hβδ : β * δ = 0 := by
        have : (2 : K) * (β * δ) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left h2
      rcases mul_eq_zero.mp hαγ with hα | hγ
      · subst hα
        have hδ : δ = 0 := by
          rcases mul_eq_zero.mp hβδ with hβ | hδ
          · exact absurd (by rw [hβ]; ring) hg
          · exact hδ
        exact Or.inr (Or.inl ⟨rfl, hδ⟩)
      · subst hγ
        have hβ : β = 0 := by
          rcases mul_eq_zero.mp hβδ with hβ | hδ
          · exact hβ
          · exact absurd (by rw [hδ]; ring) hg
        exact Or.inl ⟨hβ, rfl⟩
    · exact Or.inr (Or.inr (by linear_combination h1))
  · rw [hes_hStrat_neg_one] at hns
    have hz : ¬ ∀ T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2, pairE f T = 0 := hns
    by_cases hγ : γ = 0
    · subst hγ
      have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
      have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
      by_cases hβ : β = 0
      · exact Or.inl ⟨hβ, rfl⟩
      · exact absurd (pairE_eq_zero_of_parityPure_c0 he3 hsupp hf hα hβ hδ hFP) hz
    by_cases hδ : δ = 0
    · subst hδ
      have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
      by_cases hα : α = 0
      · exact Or.inr (Or.inl ⟨hα, rfl⟩)
      · exact absurd (pairE_eq_zero_of_parityPure_d0 he3 hsupp hf hα hβ hγ hFP) hz
    push_neg at hz
    obtain ⟨T, hT, hTne⟩ := hz
    have := sigma_mul_pairE_of_parityPure he3 hsupp hg0 hγ hδ hFP hT
    exact Or.inr (Or.inr ((mul_eq_zero.mp this).resolve_right hTne))

private theorem hes_eval_kernel (e : Fin 8) (k11 ke k7 k0 : K) (x : Fin 8 → K) :
    eval x (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) =
      k11 * x e * x 7 + ke * x e + k7 * x 7 + k0 := by
  simp

/-- **Stratum pulls at `σ = 0` are not homogeneous** (characteristic zero, `ECStrat e p f`,
`gdet g ≠ 0`, `αδ + βγ = 0`). Project-local (Q18). -/
theorem not_isHomogeneous_pull_edgeCub_strat [CharZero K] {e : Fin 8} {p : K}
    {f : Finset (Fin 8) → K} (hd : ECStrat e p f) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hσ : g.1 * g.2.2.2 + g.2.1 * g.2.2.1 = 0) :
    ¬ (cubePull (edgeCub e p f) (fun _ ↦ g)).IsHomogeneous 4 := by
  intro hH
  obtain ⟨he3, hp2, hsupp, hf, -, hns⟩ := hd
  have he := hes_ne7 he3
  have hne := hes_cubePull_ne_zero (polyMA_edgeCub he p hsupp)
    (hes_edgeCub_ne_zero he p hsupp hf) hg
  obtain ⟨α, β, γ, δ⟩ := g
  have hg0 := hg
  simp only [gdet] at hg hσ
  have hγ : γ ≠ 0 := by rintro rfl; apply hg; linear_combination hσ
  have hδ : δ ≠ 0 := by rintro rfl; apply hg; linear_combination -hσ
  have hα : α ≠ 0 := by rintro rfl; apply hg; linear_combination -hσ
  have hβ : β ≠ 0 := by rintro rfl; apply hg; linear_combination hσ
  rw [cubePull_edgeCub_facePull he p hsupp] at hH hne
  obtain ⟨hQ0, hF0⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨i, j, hij, hKh, hFh⟩ := isHomogeneous_of_mul hQ0 hF0 hH
  rcases hes_p_cases hp2 with rfl | rfl
  · have ev := fun t ↦ hes_eval_smul hKh t (fun _ ↦ 1)
    simp only [hes_eval_kernel, mul_one] at ev
    have e0 := ev 0
    have e1 := ev 1
    simp only [one_pow, one_mul] at e1
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      have e2 := ev 0
      simp only [pow_zero, one_mul, zero_mul, mul_zero, add_zero, zero_add] at e2
      have : (2 : K) * (α * γ) = 0 := by linear_combination -e2 - 2 * hσ
      rcases mul_eq_zero.mp this with h | h
      · exact two_ne_zero h
      · rcases mul_eq_zero.mp h with h | h
        · exact hα h
        · exact hγ h
    · simp only [zero_pow hi.ne', zero_mul, mul_zero, add_zero, zero_add] at e0
      have : (2 : K) * (β * δ) = 0 := by linear_combination e0
      rcases mul_eq_zero.mp this with h | h
      · exact two_ne_zero h
      · rcases mul_eq_zero.mp h with h | h
        · exact hβ h
        · exact hδ h
  · have ev := fun t ↦ hes_eval_smul hKh t (fun k ↦ if k = 7 then 1 else 0)
    simp only [hes_eval_kernel, if_neg he, ↓reduceIte] at ev
    have e2 := ev 2
    have hΔ : -1 * β * γ + α * δ ≠ 0 := fun h ↦ hg (by linear_combination h)
    have h2i : (2 : K) ^ i = 2 := by
      have : ((2 : K) ^ i - 2) * (-1 * β * γ + α * δ) = 0 := by linear_combination -e2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hΔ)
    have hi : i = 1 := by
      have : ((2 ^ i : ℕ) : K) = ((2 ^ 1 : ℕ) : K) := by push_cast; rw [h2i]
      exact Nat.pow_right_injective (le_refl 2) (Nat.cast_injective this)
    have hj : j = 3 := by omega
    subst hj
    apply hns
    intro T hT
    rw [hes_hStrat_neg_one]
    exact pairE_eq_zero_of_isHomogeneous_facePull he3 hsupp hg0 hσ hFh hT

end Rigid

/-! ## Project-local Mathlib supplement — rigidity of the odd inversions -/

section QRigid

private theorem hes_polyMA_edgeKernel {e : Fin 8} (he : e ≠ 7) (p : K) :
    PolyMA (C p * X e + X 7 : MvPolynomial (Fin 8) K) := by
  rw [hes_edge_kernel]; exact hes_polyMA_kernel he _ _ _ _

private theorem hes_vars_edgeKernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K).vars ⊆ {e, 7} := by
  rw [hes_edge_kernel]; exact hes_vars_kernel e _ _ _ _

private theorem hes_facePull_add (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (P Q : MvPolynomial (Fin 8) K) : facePull U μ (P + Q) = facePull U μ P + facePull U μ Q := by
  simp only [facePull, MvPolynomial.coeff_add, map_add, add_mul, sum_add_distrib]

private theorem hes_C_mul_X (k : Fin 8) (a : K) :
    (C a * X k : MvPolynomial (Fin 8) K) = monomial (Multiaffine.squarefreeExponent {k}) a := by
  rw [show (X k : MvPolynomial (Fin 8) K) = ∏ j ∈ {k}, X j from (prod_singleton _ _).symm,
    Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

/-- The face pullback of the edge kernel by a slot-dependent datum. -/
private theorem hes_facePull_kernel {e : Fin 8} (he : e ≠ 7) (p : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull {e, 7} μ (C p * X e + X 7) =
      C p * ((C (μ e).1 * X e + C (μ e).2.1) * (C (μ 7).2.2.1 * X 7 + C (μ 7).2.2.2)) +
        (C (μ 7).1 * X 7 + C (μ 7).2.1) * (C (μ e).2.2.1 * X e + C (μ e).2.2.2) := by
  have h7 : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 := by rw [C_1, one_mul]
  have s1 : ({e, 7} : Finset (Fin 8)) \ {e} = {7} := by
    ext k; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · rintro rfl; exact ⟨Or.inr rfl, fun h ↦ he h.symm⟩
  have s2 : ({e, 7} : Finset (Fin 8)) \ {7} = {e} := by
    ext k; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · rintro rfl; exact ⟨Or.inl rfl, he⟩
  conv_lhs => rw [h7, hes_C_mul_X, hes_C_mul_X]
  rw [hes_facePull_add,
    hes_facePull_monomial (by simp) _ _, hes_facePull_monomial (by simp) _ _, s1, s2]
  simp only [prod_singleton, map_one, one_mul]
  ring

private theorem hes_oddInv_gmul (c : K) (g : K × K × K × K) (k : Fin 8) :
    gmul (oddInv c k) g = if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then
      (c * g.2.2.1, c * g.2.2.2, g.1, g.2.1) else g := by
  obtain ⟨α, β, γ, δ⟩ := g
  fin_cases k <;> simp [oddInv, parMu, gmul]

private theorem hes_gdet_oddInv {c : K} (hc : c ≠ 0) (k : Fin 8) : gdet (oddInv c k) ≠ 0 := by
  fin_cases k <;> simp [oddInv, parMu, gdet, hc]

private theorem hes_cubePull_ne_zero' {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
    {μ : Fin 8 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) : cubePull P μ ≠ 0 := by
  intro h
  have key := cubePull_cubePull hP μ (fun k ↦ gadj (μ k))
  simp only [gmul_gadj] at key
  rw [cubePull_scalar_all hP (fun k ↦ gdet (μ k)), h] at key
  have hz : cubePull (0 : MvPolynomial (Fin 8) K) (fun k ↦ gadj (μ k)) = 0 := by
    simp [cubePull]
  rw [hz] at key
  have hc : C (∏ k : Fin 8, gdet (μ k)) * P ≠ 0 :=
    mul_ne_zero (by rw [Ne, C_eq_zero]; exact prod_ne_zero_iff.mpr fun k _ ↦ hμ k) h0
  exact hc key.symm

/-- **Common pulls of the odd inversions** (any field): `cubePull Q_c g` is the kernel
`L_g = (pα² + cγ²) X_e X₇ + (pαβ + cγδ)(X_e + X₇) + (pβ² + cδ²)` times the content pullback by the
slot datum `gmul (oddInv c k) g` (`g` on the even slots, `(cγ, cδ, α, β)` on the odd slots).
Project-local (Q18). -/
theorem cubePull_oddQ_facePull {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (p c α β γ δ : K) :
    cubePull (oddQ e p f c) (fun _ ↦ (α, β, γ, δ)) =
      (C (p * α ^ 2 + c * γ ^ 2) * X e * X 7 + C (p * α * β + c * γ * δ) * X e +
        C (p * α * β + c * γ * δ) * X 7 + C (p * β ^ 2 + c * δ ^ 2)) *
        facePull {e, 7}ᶜ (fun k ↦ gmul (oddInv c k) (α, β, γ, δ)) (cubPoly f) := by
  have he7 := hes_ne7 he
  have heO : e ∉ ({1, 2, 3, 7} : Finset (Fin 8)) := by rcases he with rfl | rfl | rfl <;> decide
  rw [oddQ, cubePull_cubePull (polyMA_edgeCub he7 p hsupp), edgeCub,
    cubePull_mul_of_disjoint (hes_polyMA_edgeKernel he7 p) (hes_polyMA_cubPoly f)
    (hes_vars_edgeKernel e p) (hes_vars_cubPoly hsupp) disjoint_compl_right,
    union_compl, compl_univ, prod_empty, mul_one, hes_facePull_kernel he7,
    hes_oddInv_gmul, hes_oddInv_gmul, if_neg heO, if_pos (by decide)]
  congr 1
  simp only [map_add, map_mul, map_pow]
  ring

private theorem hes_O_sub : ∀ s : Fin 8, s ∈ ({1, 2, 3} : Finset (Fin 8)) →
    s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := by decide

private theorem hes_O_not : ∀ s : Fin 8, s ≠ 7 → s ∉ ({1, 2, 3} : Finset (Fin 8)) →
    s ∉ ({1, 2, 3, 7} : Finset (Fin 8)) := by decide

private theorem hes_w_odd {p c α β γ δ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hδ : δ ≠ 0) (h1 : p * α * β + c * γ * δ = 0) (F : K) :
    F * ((c * γ * β + c * δ * α) / (α * β)) =
      (α * δ + β * γ) / (γ * δ) * (-p * F) := by
  field_simp
  linear_combination (α * δ + β * γ) * F * h1

private theorem hes_w_even {α β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (F : K) :
    F * ((α * δ + β * γ) / (γ * δ)) = (α * δ + β * γ) / (γ * δ) * (1 * F) := by
  ring

/-- The weighted pair identity behind the odd-inversion rigidity. -/
private theorem hes_hStrat_insert {p : K} {f : Finset (Fin 8) → K} {T : Finset (Fin 8)}
    {u : Fin 8} (hu : u ∉ T) :
    hStrat p f (insert u T) = (-p) ^ (T ∩ {1, 2, 3}).card *
      ((if u ∈ ({1, 2, 3} : Finset (Fin 8)) then -p else 1) * f (insert u T)) := by
  simp only [hStrat]
  by_cases huO : u ∈ ({1, 2, 3} : Finset (Fin 8))
  · rw [insert_inter_of_mem huO, card_insert_of_notMem (fun h ↦ hu (mem_inter.mp h).1),
      if_pos huO, pow_succ]
    ring
  · rw [insert_inter_of_notMem huO, if_neg huO]
    ring

/-- **Sign-homogeneous pulls of the odd inversions** (characteristic zero, `ECStrat e p f`,
`c ≠ 0`, `gdet g ≠ 0`, `κ ≠ 0`): `g` is diagonal, anti-diagonal, or `σ = 0` with
`α² = ± c γ²`. Project-local (Q18). -/
theorem signHom_pull_oddQ [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECStrat e p f) {c : K} (hc : c ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K}
    (hκ : κ ≠ 0) (h : SignHom (evalP (C κ * cubePull (oddQ e p f c) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) ∨
      (g.1 * g.2.2.2 + g.2.1 * g.2.2.1 = 0 ∧
        (g.1 ^ 2 = c * g.2.2.1 ^ 2 ∨ g.1 ^ 2 = -c * g.2.2.1 ^ 2)) := by
  obtain ⟨he3, hp2, hsupp, hf, -, hns⟩ := hd
  have he := hes_ne7 he3
  have hp : p ≠ 0 := by rintro rfl; norm_num at hp2
  obtain ⟨α, β, γ, δ⟩ := g
  have hg0 := hg
  simp only [gdet] at hg ⊢
  -- parity purity of both factors
  have hMA : PolyMA (C κ * cubePull (oddQ e p f c) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  have hne : cubePull (oddQ e p f c) (fun _ ↦ (α, β, γ, δ)) ≠ 0 := by
    rw [oddQ, cubePull_cubePull (polyMA_edgeCub he p hsupp)]
    exact hes_cubePull_ne_zero' (polyMA_edgeCub he p hsupp) (hes_edgeCub_ne_zero he p hsupp hf)
      fun k ↦ by rw [gdet_gmul]; exact mul_ne_zero (hes_gdet_oddInv hc k) hg0
  rw [cubePull_oddQ_facePull he3 hsupp] at hPP hne
  set μ : Fin 8 → K × K × K × K := fun k ↦ gmul (oddInv c k) (α, β, γ, δ) with hμ
  have hF : PolyMA (facePull {e, 7}ᶜ μ (cubPoly f)) := polyMA_facePull _ _ _
  have hFv : (facePull {e, 7}ᶜ μ (cubPoly f)).vars ⊆ {e, 7}ᶜ := vars_facePull_subset _ _ _
  obtain ⟨hQ0, hF0⟩ := mul_ne_zero_iff.mp hne
  have hFP := parityPure_right_of_mul (hes_polyMA_kernel he _ _ _ _) hF
    (hes_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hQ0
  have hK := hes_kernel_parity he (parityPure_left_of_mul (hes_polyMA_kernel he _ _ _ _) hF
    (hes_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP hF0)
  -- boundary cases
  by_cases hγ : γ = 0
  · subst hγ
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    left
    refine ⟨?_, rfl⟩
    rcases hK with ⟨h11, -⟩ | ⟨h1, -⟩
    · exact absurd (by linear_combination h11) (mul_ne_zero hp (pow_ne_zero 2 hα))
    · have : p * α * β = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hp hα)
  by_cases hδ : δ = 0
  · subst hδ
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    right; left
    refine ⟨?_, rfl⟩
    rcases hK with ⟨-, h0⟩ | ⟨h1, -⟩
    · exact absurd (by linear_combination h0) (mul_ne_zero hp (pow_ne_zero 2 hβ))
    · have : p * β * α = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hp hβ)
  by_cases hα : α = 0
  · subst hα
    right; left
    refine ⟨rfl, ?_⟩
    rcases hK with ⟨h11, -⟩ | ⟨h1, -⟩
    · exact absurd (by linear_combination h11) (mul_ne_zero hc (pow_ne_zero 2 hγ))
    · have : c * γ * δ = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hc hγ)
  by_cases hβ : β = 0
  · subst hβ
    left
    refine ⟨rfl, ?_⟩
    rcases hK with ⟨-, h0⟩ | ⟨h1, -⟩
    · exact absurd (by linear_combination h0) (mul_ne_zero hc (pow_ne_zero 2 hδ))
    · have : c * δ * γ = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hc hδ)
  right; right
  have hpc : ∀ {a : K}, a = p * c * γ ^ 2 ∨ a = -(p * c * γ ^ 2) →
      a = c * γ ^ 2 ∨ a = -c * γ ^ 2 := by
    intro a ha
    rcases hes_p_cases hp2 with rfl | rfl
    · rcases ha with ha | ha
      · left; rw [ha]; ring
      · right; rw [ha]; ring
    · rcases ha with ha | ha
      · right; rw [ha]; ring
      · left; rw [ha]; ring
  rcases hK with ⟨h11, h0⟩ | ⟨h1, -⟩
  · have hsq : (α * δ - β * γ) * (α * δ + β * γ) = 0 := by
      linear_combination (δ ^ 2 * p) * h11 - (δ ^ 2 * α ^ 2) * hp2 - (γ ^ 2 * p) * h0 +
        (γ ^ 2 * β ^ 2) * hp2
    refine ⟨(mul_eq_zero.mp hsq).resolve_left hg, hpc (Or.inr ?_)⟩
    linear_combination p * h11 - α ^ 2 * hp2
  · -- interior with the odd coefficient zero: σ = 0 by the interior evaluation
    have hσ : α * δ + β * γ = 0 := by
      by_contra hσ
      apply hns
      intro T hT
      have hc' : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), (μ u).2.2.1 ≠ 0 := by
        intro u _; simp only [hμ, hes_oddInv_gmul]; split_ifs <;> assumption
      have hd' : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), (μ u).2.2.2 ≠ 0 := by
        intro u _; simp only [hμ, hes_oddInv_gmul]; split_ifs <;> assumption
      have hΔ' : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), gdet (μ u) ≠ 0 := by
        intro u _; simp only [hμ]; rw [gdet_gmul]; exact mul_ne_zero (hes_gdet_oddInv hc u) hg0
      have hW := pairW_eq_zero_of_parityPure he3 hsupp hc' hd' hΔ' hFP hT
      have hw : ∀ s ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ T, f (insert s T) *
          (((μ s).1 * (μ s).2.2.2 + (μ s).2.1 * (μ s).2.2.1) / ((μ s).2.2.1 * (μ s).2.2.2)) =
          ((α * δ + β * γ) / (γ * δ)) *
            ((if s ∈ ({1, 2, 3} : Finset (Fin 8)) then -p else 1) * f (insert s T)) := by
        intro s hs
        have hs7 : s ≠ 7 := by
          have := (mem_sdiff.mp hs).1
          simp only [mem_compl, mem_insert, mem_singleton, not_or] at this
          exact this.2
        simp only [hμ, hes_oddInv_gmul]
        by_cases hsO : s ∈ ({1, 2, 3} : Finset (Fin 8))
        · rw [if_pos (hes_O_sub s hsO), if_pos hsO]
          exact hes_w_odd hα hβ hγ hδ h1 _
        · rw [if_neg (hes_O_not s hs7 hsO), if_neg hsO]
          exact hes_w_even hγ hδ _
      rw [sum_congr rfl hw, ← mul_sum] at hW
      have hW2 := (mul_eq_zero.mp hW).resolve_left
        (div_ne_zero hσ (mul_ne_zero hγ hδ))
      have hsuppH : ∀ S ∈ cubSets, e ∈ S → hStrat p f S = 0 := fun S hS h ↦ by
        simp [hStrat, hsupp S hS h]
      rw [hes_pairE_eq_sum he hsuppH hT,
        sum_congr rfl fun s hs ↦ hes_hStrat_insert (mem_sdiff.mp hs).2,
        ← mul_sum, hW2, mul_zero]
    refine ⟨hσ, hpc (Or.inl ?_)⟩
    have hβ' : β = -(α * δ / γ) := by field_simp; linear_combination hσ
    rw [hβ'] at h1
    field_simp at h1
    have : δ * (c * γ ^ 2 - p * α ^ 2) = 0 := by linear_combination h1
    have h2 := (mul_eq_zero.mp this).resolve_left hδ
    linear_combination -p * h2 - α ^ 2 * hp2

end QRigid

/-! ## Project-local Mathlib supplement — twist identities and the twist-closed family -/

section Closed

open IntegrableSystems.CubeType.HomRedSqQuadNadm (gscale cubePull_scale_slots)

private theorem hes_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hes_chiS_rho (S : Finset (Fin 8)) :
    (chiS (S.image (Symmetry.gen 2)) : K) = chiS S := by
  rw [chiS, prod_image (fun _ _ _ _ h ↦ (Symmetry.gen 2).injective h), chiS]
  exact prod_congr rfl fun k _ ↦ hes_chi_rho k

private theorem hes_o0_smul {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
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

private theorem hes_o0_negchi {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q f e' (-p') fun S ↦ -(chiS S * b S) := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩)⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inl ⟨rfl, neg_neg _, fun S hS ↦ ?_⟩⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f S) * hes_chiS_sq (K := K) S
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inl ⟨rfl, neg_neg _, fun S hS ↦ ?_⟩))⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f (S.image (Symmetry.gen 2))) * hes_chiS_sq (K := K) S

private theorem hes_o0_rho {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q f (Symmetry.gen 2 e') p' fun S ↦ b (S.image (Symmetry.gen 2)) := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ h1 _ (hes_image_mem hS)⟩))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hes_image_mem hS), hes_chiS_rho]⟩))⟩
  · exact ⟨t, ht, Or.inl ⟨hes_rho_rho e, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hes_image_mem hS), hes_image_image]⟩⟩
  · exact ⟨t, ht, Or.inr (Or.inl ⟨hes_rho_rho e, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hes_image_mem hS), hes_chiS_rho, hes_image_image]⟩)⟩

private theorem hes_o0_refl (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) :
    ECOrbit0 e p f e p f :=
  ⟨1, one_ne_zero, Or.inl ⟨rfl, rfl, fun S _ ↦ by ring⟩⟩

/-- **Renaming an odd inversion by the reversal** (any field, `e ∈ {4,5,6}`, support condition).
Project-local (Q18). -/
theorem rename_oddQ {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (c : K) :
    rename (Symmetry.gen 2) (oddQ e p f c) =
      oddQ (Symmetry.gen 2 e) p (fun S ↦ f (S.image (Symmetry.gen 2))) c := by
  rw [oddQ, oddInv, ← cubePull_rename_gen_two (polyMA_edgeCub (hes_ne7 he) p hsupp),
    rename_edgeCub]
  rfl

/-- **The checkerboard pull of an edge quartic** (characteristic zero, `e ∈ {4,5,6}`):
`cubePull (edgeCub e p f) checkerMu = edgeCub e (-p) (-χ f)`. Project-local (Q18). -/
theorem cubePull_edgeCub_checkerMu [CharZero K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (p : K) {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) :
    cubePull (edgeCub e p f) checkerMu = edgeCub e (-p) fun S ↦ -(chiS S * f S) := by
  have h := twist_evalP_eq_evalP_cubePull (polyMA_edgeCub (hes_ne7 he) p hsupp)
    (checkerboard : Fin 8 → K)
  rw [twist_edgeCub he] at h
  exact MvPolynomial.funext fun x ↦ (congrFun h x).symm

/-- **The odd inversion twice** (any field): `cubePull Q_c (oddInv c) = c⁴ · edgeCub e p f`.
Project-local (Q18). -/
theorem oddQ_oddInv_self {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (c : K) :
    cubePull (oddQ e p f c) (oddInv c) = C (c ^ 4) * edgeCub e p f := by
  have hE := polyMA_edgeCub (hes_ne7 he) p hsupp
  have hm : (fun k ↦ gmul (oddInv c k) (oddInv c k)) = fun k ↦
      ((if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then c else 1), (0 : K), (0 : K),
        (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then c else 1)) := by
    funext k; fin_cases k <;> simp [oddInv, parMu, gmul]
  rw [oddQ, cubePull_cubePull hE, hm, cubePull_scalar_all hE]
  congr 2
  simp [Fin.prod_univ_eight]; ring

/-- **The odd inversion followed by its negative** (any field):
`cubePull Q_c (oddInv (-c)) = c⁴ · cubePull (edgeCub e p f) checkerMu`. Project-local (Q18). -/
theorem oddQ_oddInv_neg {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (c : K) :
    cubePull (oddQ e p f c) (oddInv (-c)) = C (c ^ 4) * cubePull (edgeCub e p f) checkerMu := by
  have hE := polyMA_edgeCub (hes_ne7 he) p hsupp
  have hm : (fun k ↦ gmul (oddInv c k) (oddInv (-c) k)) = fun k ↦
      gscale (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then -c else 1) (checkerMu k) := by
    funext k; fin_cases k <;> simp [oddInv, parMu, gmul, gscale, checkerMu, checkerboard]
  rw [oddQ, cubePull_cubePull hE, hm, cubePull_scale_slots]
  congr 2
  simp [Fin.prod_univ_eight]; ring

/-- **The checkerboard pull of an odd inversion** (any field): `cubePull Q_c checkerMu = Q_{-c}`.
Project-local (Q18). -/
theorem cubePull_oddQ_checkerMu {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (c : K) :
    cubePull (oddQ e p f c) checkerMu = oddQ e p f (-c) := by
  have hE := polyMA_edgeCub (hes_ne7 he) p hsupp
  have hm : (fun k ↦ gmul (oddInv c k) (checkerMu k)) = fun k ↦
      gscale (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then -1 else 1) (oddInv (-c) k) := by
    funext k; fin_cases k <;> simp [oddInv, parMu, gmul, gscale, checkerMu, checkerboard]
  rw [oddQ, cubePull_cubePull hE, hm, cubePull_scale_slots, oddQ]
  have : ∏ k : Fin 8, (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then (-1 : K) else 1) = 1 := by
    simp [Fin.prod_univ_eight]
  rw [this, C_1, one_mul]

/-- **Members of the stratum family are multi-affine** (`ECStrat e p f`). Project-local (Q18). -/
theorem polyMA_of_ecsFamily {e : Fin 8} {p : K} {f : Finset (Fin 8) → K} (hd : ECStrat e p f)
    (R : MvPolynomial (Fin 8) K) (hR : ecsFamily e p f R) : PolyMA R := by
  obtain ⟨e', p', f', hb, rfl | ⟨c, -, rfl⟩⟩ := hR
  · obtain ⟨he3, -, hsupp, -⟩ := ecStrat_of_ecOrbit0 hd hb
    exact polyMA_edgeCub (hes_ne7 he3) p' hsupp
  · exact polyMA_cubePull _ _

private theorem hes_comOrbit_of_twist [CharZero K] {R0 R'' P' : MvPolynomial (Fin 8) K}
    {κ l : K} (hκ : κ ≠ 0) (hl : l ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (ht : evalP P' = twist checkerboard (evalP (C κ * cubePull R0 (fun _ ↦ g))))
    (heq : cubePull (cubePull R0 (fun _ ↦ g)) checkerMu = C l * cubePull R'' (fun _ ↦ g)) :
    ComOrbit R'' P' := by
  have hCP : PolyMA (C κ * cubePull R0 (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  rw [twist_evalP_eq_evalP_cubePull hCP] at ht
  change evalP P' = evalP (cubePull _ checkerMu) at ht
  rw [cubePull_C_mul, heq, ← mul_assoc, ← C_mul] at ht
  exact ⟨κ * l, mul_ne_zero hκ hl, false, g, hg, by
    rw [Bool.cond_false]; exact MvPolynomial.funext fun x ↦ congrFun ht x⟩

/-- The twist step for one member datum. -/
private theorem hes_twist_member [CharZero K] {e e₂ : Fin 8} {p p₂ : K}
    {f f₂ : Finset (Fin 8) → K} (hd : ECStrat e p f) (hb : ECOrbit0 e p f e₂ p₂ f₂)
    {R0 P' : MvPolynomial (Fin 8) K}
    (hR0 : R0 = edgeCub e₂ p₂ f₂ ∨ ∃ c : K, c ≠ 0 ∧ R0 = oddQ e₂ p₂ f₂ c)
    {κ : K} (hκ : κ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hsign : SignHom (evalP (C κ * cubePull R0 (fun _ ↦ g))))
    (ht : evalP P' = twist checkerboard (evalP (C κ * cubePull R0 (fun _ ↦ g)))) :
    ∃ R', ecsFamily e p f R' ∧ ComOrbit R' P' := by
  have hd₂ := ecStrat_of_ecOrbit0 hd hb
  obtain ⟨he3, -, hsupp, -⟩ := ecStrat_of_ecOrbit0 hd hb
  have hE := polyMA_edgeCub (hes_ne7 he3) p₂ hsupp
  obtain ⟨α, β, γ, δ⟩ := g
  have hg0 := hg
  simp only [gdet] at hg
  have hall : α * δ + β * γ = 0 → α ≠ 0 ∧ γ ≠ 0 := fun hσ ↦
    ⟨by rintro rfl; apply hg; linear_combination -hσ,
      by rintro rfl; apply hg; linear_combination hσ⟩
  rcases hR0 with rfl | ⟨c, hc, rfl⟩
  · rcases signHom_pull_edgeCub_strat hd₂ hg0 hκ hsign with hdg | hdg | hσ
    · exact ⟨_, ⟨e₂, -p₂, _, hes_o0_negchi hb, Or.inl rfl⟩,
        hes_comOrbit_of_twist hκ one_ne_zero hg0 ht (by
          rw [cubePull_checker_comm hE (Or.inl hdg), cubePull_edgeCub_checkerMu he3 p₂ hsupp,
            C_1, one_mul])⟩
    · exact ⟨_, ⟨e₂, -p₂, _, hes_o0_negchi hb, Or.inl rfl⟩,
        hes_comOrbit_of_twist hκ one_ne_zero hg0 ht (by
          rw [cubePull_checker_comm hE (Or.inr hdg), cubePull_edgeCub_checkerMu he3 p₂ hsupp,
            C_1, one_mul])⟩
    · obtain ⟨hα, hγ⟩ := hall hσ
      exact ⟨_, ⟨e₂, p₂, f₂, hb,
          Or.inr ⟨(α / γ) ^ 2, pow_ne_zero _ (div_ne_zero hα hγ), rfl⟩⟩,
        hes_comOrbit_of_twist hκ (pow_ne_zero _ (div_ne_zero hγ hα)) hg0 ht (by
          rw [cubePull_checkerMu_const hE hα hγ hσ]; rfl)⟩
  · have hQ : PolyMA (oddQ e₂ p₂ f₂ c) := polyMA_cubePull _ _
    rcases signHom_pull_oddQ hd₂ hc hg0 hκ hsign with hdg | hdg | ⟨hσ, hsq⟩
    · exact ⟨_, ⟨e₂, p₂, f₂, hb, Or.inr ⟨-c, neg_ne_zero.mpr hc, rfl⟩⟩,
        hes_comOrbit_of_twist hκ one_ne_zero hg0 ht (by
          rw [cubePull_checker_comm hQ (Or.inl hdg), cubePull_oddQ_checkerMu he3 p₂ hsupp, C_1,
            one_mul])⟩
    · exact ⟨_, ⟨e₂, p₂, f₂, hb, Or.inr ⟨-c, neg_ne_zero.mpr hc, rfl⟩⟩,
        hes_comOrbit_of_twist hκ one_ne_zero hg0 ht (by
          rw [cubePull_checker_comm hQ (Or.inr hdg), cubePull_oddQ_checkerMu he3 p₂ hsupp, C_1,
            one_mul])⟩
    · obtain ⟨hα, hγ⟩ := hall hσ
      have hl : (γ / α) ^ 4 * c ^ 4 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (div_ne_zero hγ hα)) (pow_ne_zero _ hc)
      rcases hsq with hsq | hsq
      · have hcg : (α / γ) ^ 2 = c := by rw [div_pow, hsq]; field_simp
        exact ⟨_, ⟨e₂, p₂, f₂, hb, Or.inl rfl⟩,
          hes_comOrbit_of_twist hκ hl hg0 ht (by
            rw [cubePull_checkerMu_const hQ hα hγ hσ, hcg,
              oddQ_oddInv_self he3 p₂ hsupp, cubePull_C_mul, ← mul_assoc, ← C_mul])⟩
      · have hcg : (α / γ) ^ 2 = -c := by rw [div_pow, hsq]; field_simp
        exact ⟨_, ⟨e₂, -p₂, _, hes_o0_negchi hb, Or.inl rfl⟩,
          hes_comOrbit_of_twist hκ hl hg0 ht (by
            rw [cubePull_checkerMu_const hQ hα hγ hσ, hcg,
              oddQ_oddInv_neg he3 p₂ hsupp, cubePull_edgeCub_checkerMu he3 p₂ hsupp,
              cubePull_C_mul, ← mul_assoc, ← C_mul])⟩

/-- **The stratum family is twist-closed** (characteristic zero, `ECStrat e p f`). Project-local
(Q18); one kind of the reducible quartic list, not O2-complete, not BHCC. -/
theorem twistClosed_ecsFamily [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECStrat e p f) : TwistClosed (ecsFamily e p f) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨e', p', f', hb, hR⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨he3', -, hsupp', -⟩ := ecStrat_of_ecOrbit0 hd hb
  cases ε
  · exact hes_twist_member hd hb hR hκ hg hsign ht
  · rw [Bool.cond_true] at hsign ht
    refine hes_twist_member hd (hes_o0_rho hb) (R0 := rename (Symmetry.gen 2) R) ?_ hκ hg
      hsign ht
    rcases hR with rfl | ⟨c, hc, rfl⟩
    · exact Or.inl (rename_edgeCub _ _ _)
    · exact Or.inr ⟨c, hc, rename_oddQ he3' p' hsupp' c⟩

end Closed

/-! ## Edge quartics on the stratum modulo the declared relation -/

section Iff

private theorem hes_isHomogeneous_cubPoly (f : Finset (Fin 8) → K) :
    (cubPoly f).IsHomogeneous 3 := by
  refine IsHomogeneous.sum _ _ _ fun S hS ↦ ?_
  have h := IsHomogeneous.prod S (fun k ↦ (X k : MvPolynomial (Fin 8) K)) (fun _ ↦ 1)
    (fun k _ ↦ isHomogeneous_X K k)
  simp only [sum_const, smul_eq_mul, mul_one, hes_card hS] at h
  exact h.C_mul (f S)

private theorem hes_isHomogeneous_edgeCub (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) :
    (edgeCub e p f).IsHomogeneous 4 :=
  ((isHomogeneous_C_mul_X p e).add (isHomogeneous_X K 7)).mul (hes_isHomogeneous_cubPoly f)

private theorem hes_isHomogeneous_of_C_mul {P : MvPolynomial (Fin 8) K} {κ : K} (hκ : κ ≠ 0)
    {n : ℕ} (h : (C κ * P).IsHomogeneous n) : P.IsHomogeneous n := by
  have := h.C_mul κ⁻¹
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul] at this

/-- Odd inversions of stratum data are never homogeneous. -/
private theorem hes_not_isHomogeneous_oddQ {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6) {p : K}
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f)
    (hp : p ≠ 0) {c : K} (hc : c ≠ 0) (n : ℕ) : ¬ (oddQ e p f c).IsHomogeneous n := by
  intro hH
  have he := hes_ne7 he3
  have hne : oddQ e p f c ≠ 0 :=
    hes_cubePull_ne_zero' (polyMA_edgeCub he p hsupp) (hes_edgeCub_ne_zero he p hsupp hf)
      (hes_gdet_oddInv hc)
  rw [oddQ_eq he3 hsupp] at hH hne
  obtain ⟨hK0, hO0⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨i, j, -, hKh, -⟩ := isHomogeneous_of_mul hK0 hO0 hH
  have ev := fun t ↦ hes_eval_smul hKh t (fun _ ↦ 1)
  simp only [map_add, map_mul, eval_C, eval_X, mul_one] at ev
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have e0 := ev 0
    simp only [pow_zero, one_mul, mul_zero, zero_add] at e0
    exact hp (by linear_combination -e0)
  · have e0 := ev 0
    simp only [zero_pow hi.ne', zero_mul, mul_zero, zero_add] at e0
    exact hc e0

private theorem hes_o0_congr_tgt {e e' : Fin 8} {q p' : K} {f b b' : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) (hb : ∀ S ∈ cubSets, b' S = b S) : ECOrbit0 e q f e' p' b' := by
  obtain ⟨t, ht, ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩⟩ := h
  · exact ⟨t, ht, Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩⟩
  · exact ⟨t, ht, Or.inr (Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩)⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩))⟩

/-- Recognition from `edgeCub e' p' f' = c · edgeCub e₂ p₂ f₂` inside the orbit. -/
private theorem hes_orbit_of_eq {e e' e₂ : Fin 8} {p p' p₂ : K}
    {f f' f₂ : Finset (Fin 8) → K} (hd : ECStrat e p f) (hd' : ECStrat e' p' f')
    (hb : ECOrbit0 e p f e₂ p₂ f₂) {c : K} (h : edgeCub e' p' f' = C c * edgeCub e₂ p₂ f₂) :
    ECOrbit0 e p f e' p' f' := by
  obtain ⟨he3, hp2, hsupp, hf, -⟩ := ecStrat_of_ecOrbit0 hd hb
  obtain ⟨he3', -, hsupp', hf', -⟩ := hd'
  have hp : p₂ ≠ 0 := by rintro rfl; norm_num at hp2
  obtain ⟨hc, rfl, rfl, hff⟩ := eq_of_edgeCub_eq_base he3 he3' hp hsupp hsupp' hf hf' h
  exact hes_o0_congr_tgt (hes_o0_smul hb hc) hff

/-- The class step for one member datum. -/
private theorem hes_iff_member [CharZero K] {e e' e₂ : Fin 8} {p p' p₂ : K}
    {f f' f₂ : Finset (Fin 8) → K} (hd : ECStrat e p f) (hd' : ECStrat e' p' f')
    (hb : ECOrbit0 e p f e₂ p₂ f₂) {R0 : MvPolynomial (Fin 8) K}
    (hR0 : R0 = edgeCub e₂ p₂ f₂ ∨ ∃ c : K, c ≠ 0 ∧ R0 = oddQ e₂ p₂ f₂ c)
    {κ : K} (hκ : κ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hE : edgeCub e' p' f' = C κ * cubePull R0 (fun _ ↦ g)) : ECOrbit0 e p f e' p' f' := by
  have hd₂ := ecStrat_of_ecOrbit0 hd hb
  obtain ⟨he3, hp2, hsupp, hf, -⟩ := ecStrat_of_ecOrbit0 hd hb
  obtain ⟨he3', -, hsupp', -⟩ := id hd'
  have hp : p₂ ≠ 0 := by rintro rfl; norm_num at hp2
  have hE4 : (cubePull R0 (fun _ ↦ g)).IsHomogeneous 4 :=
    hes_isHomogeneous_of_C_mul hκ (hE ▸ hes_isHomogeneous_edgeCub e' p' f')
  have hsign : SignHom (evalP (C κ * cubePull R0 (fun _ ↦ g))) :=
    hE ▸ signHom_edgeCub e' p' f'
  have hE2 := polyMA_edgeCub (hes_ne7 he3) p₂ hsupp
  obtain ⟨α, β, γ, δ⟩ := g
  have hg0 := hg
  simp only [gdet] at hg
  rcases hR0 with rfl | ⟨c, hc, rfl⟩
  · rcases signHom_pull_edgeCub_strat hd₂ hg0 hκ hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hσ
    · simp only at h1 h2
      subst h1 h2
      rw [cubePull_edgeCub_diag (hes_ne7 he3) p₂ hsupp, ← mul_assoc, ← C_mul] at hE
      exact hes_orbit_of_eq hd hd' hb hE
    · simp only at h1 h2
      subst h1 h2
      obtain ⟨ε, -, hA⟩ := antiEdgeCub_strat hd₂
      rw [cubePull_edgeCub_antiScaled (hes_ne7 he3) p₂ hsupp, hA, ← mul_assoc, ← C_mul,
        ← mul_assoc, ← C_mul] at hE
      exact hes_orbit_of_eq hd hd' hb hE
    · exact absurd hE4 (not_isHomogeneous_pull_edgeCub_strat hd₂ hg0 hσ)
  · exfalso
    have hQ : PolyMA (oddQ e₂ p₂ f₂ c) := polyMA_cubePull _ _
    have hdg_case : ((β = 0 ∧ γ = 0) ∨ (α = 0 ∧ δ = 0)) → False := by
      intro hdg
      -- pull back by the adjugate: `Q_c` would be a scalar times an edge quartic
      have h1 := congrArg (fun P ↦ cubePull P (fun _ ↦ gadj (α, β, γ, δ))) hE
      rw [cubePull_C_mul, cubePull_cubePull hQ] at h1
      simp only [gmul_gadj] at h1
      rw [cubePull_scalar_all hQ (fun _ ↦ gdet (α, β, γ, δ)), ← mul_assoc, ← C_mul] at h1
      have hD : κ * ∏ _k : Fin 8, gdet (α, β, γ, δ) ≠ 0 :=
        mul_ne_zero hκ (prod_ne_zero_iff.mpr fun _ _ ↦ hg0)
      have hL : (cubePull (edgeCub e' p' f') (fun _ ↦ gadj (α, β, γ, δ))).IsHomogeneous 4 := by
        rcases hdg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [gadj, neg_zero]
          rw [cubePull_edgeCub_diag (hes_ne7 he3') p' hsupp']
          exact (hes_isHomogeneous_edgeCub e' p' f').C_mul _
        · simp only [gadj]
          rw [cubePull_edgeCub_antiScaled (hes_ne7 he3') p' hsupp']
          obtain ⟨ε, -, hA⟩ := antiEdgeCub_strat hd'
          rw [hA, ← mul_assoc, ← C_mul]
          exact (hes_isHomogeneous_edgeCub e' p' f').C_mul _
      rw [h1] at hL
      exact hes_not_isHomogeneous_oddQ he3 hsupp hf hp hc 4 (hes_isHomogeneous_of_C_mul hD hL)
    rcases signHom_pull_oddQ hd₂ hc hg0 hκ hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hσ, hsq⟩
    · exact hdg_case (Or.inl ⟨h1, h2⟩)
    · exact hdg_case (Or.inr ⟨h1, h2⟩)
    · have hα : α ≠ 0 := by rintro rfl; apply hg; linear_combination -hσ
      have hγ : γ ≠ 0 := by rintro rfl; apply hg; linear_combination hσ
      -- twist both sides
      have h1 := congrArg (fun P ↦ cubePull P checkerMu) hE
      rw [cubePull_edgeCub_checkerMu he3' p' hsupp', cubePull_C_mul,
        cubePull_checkerMu_const hQ hα hγ hσ] at h1
      have hL := hes_isHomogeneous_edgeCub (K := K) e' (-p') fun S ↦ -(chiS S * f' S)
      rw [h1] at hL
      have hl : κ * (γ / α) ^ 4 * c ^ 4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hκ (pow_ne_zero _ (div_ne_zero hγ hα))) (pow_ne_zero _ hc)
      rcases hsq with hsq | hsq
      · have hcg : (α / γ) ^ 2 = c := by rw [div_pow, hsq]; field_simp
        rw [hcg, oddQ_oddInv_self he3 p₂ hsupp, cubePull_C_mul, ← mul_assoc, ← C_mul,
          ← mul_assoc, ← C_mul] at hL
        exact not_isHomogeneous_pull_edgeCub_strat hd₂ hg0 hσ (hes_isHomogeneous_of_C_mul hl hL)
      · have hcg : (α / γ) ^ 2 = -c := by rw [div_pow, hsq]; field_simp
        rw [hcg, oddQ_oddInv_neg he3 p₂ hsupp, cubePull_edgeCub_checkerMu he3 p₂ hsupp,
          cubePull_C_mul, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul] at hL
        exact not_isHomogeneous_pull_edgeCub_strat (ecStrat_of_ecOrbit0 hd (hes_o0_negchi hb))
          hg0 hσ (hes_isHomogeneous_of_C_mul hl hL)

/-- **Declared equivalence on the stratum gives the orbit** (characteristic zero, `ECStrat` on
both sides, no witness hypothesis). Project-local (Q18); one kind of the reducible quartic list,
not O2-complete, not BHCC. -/
theorem ecOrbit0_of_u0DeclEquiv_strat [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECStrat e p f) (hd' : ECStrat e' p' f')
    (h : U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f'))) :
    ECOrbit0 e p f e' p' f' := by
  obtain ⟨R, ⟨e₂, p₂, f₂, hb, hR⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_ecsFamily hd)
    (twistClosed_ecsFamily hd) ⟨e, p, f, hes_o0_refl e p f, Or.inl rfl⟩ h
  obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
  obtain ⟨he3₂, -, hsupp₂, -⟩ := ecStrat_of_ecOrbit0 hd hb
  cases ε
  · exact hes_iff_member hd hd' hb hR hκ hg hE
  · rw [Bool.cond_true] at hE
    refine hes_iff_member hd hd' (hes_o0_rho hb) (R0 := rename (Symmetry.gen 2) R) ?_ hκ hg hE
    rcases hR with rfl | ⟨c, hc, rfl⟩
    · exact Or.inl (rename_edgeCub _ _ _)
    · exact Or.inr ⟨c, hc, rename_oddQ he3₂ p₂ hsupp₂ c⟩

/-- **Edge quartics with cubic content on the stratum modulo the declared relation**
(characteristic zero, `ECStrat` on both sides, no witness hypothesis): `(p X_e + X₇) C_f` and
`(p' X_{e'} + X₇) C_{f'}` are declared-equivalent iff `ECOrbit0 e p f e' p' f'` (scalar,
checkerboard with `p ↦ -p`, reversal). On the stratum `p² = 1` with palindromic content, minus the
exceptional content space. Project-local; one kind of the reducible quartic list (top-edge kernel
× cubic content), not a classification of reducible forms, not O2-complete, not a BHCC
statement. -/
theorem u0DeclEquiv_edgeCub_strat_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECStrat e p f) (hd' : ECStrat e' p' f') :
    U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f')) ↔
      ECOrbit0 e p f e' p' f' := by
  obtain ⟨he3, -, hsupp, -⟩ := id hd
  exact ⟨ecOrbit0_of_u0DeclEquiv_strat hd hd', u0DeclEquiv_of_ecOrbit0 he3 hsupp⟩

end Iff

end

end IntegrableSystems.CubeType.HomRedEdgeCubStrat
