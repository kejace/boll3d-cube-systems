module

public import IntegrableSystems.Classification.CubeTypeHomRedEdgeCubStrat

/-!
# The top-edge kernel with Möbius-covariant cubic content

Blueprint chapter `Classification_CubeTypeHomRedEdgeCubExc` (queue Q18, O2-E (b2)).

Scope: one kind of the reducible quartic list (top-edge kernel × cubic content), the exceptional
sub-stratum left open by `CubeTypeHomRedEdgeCubStrat`: `p² = 1` and all pair sums of
`hStrat p f` vanish. There the edge quartic `(-X_e + X₇) C_f` is Möbius-covariant
(`cubePull P g = Δ⁴ P`), and the twist-closed family consists of its odd-slot pulls. Characteristic
zero where stated. Not a classification of reducible forms, not O2-complete, not a BHCC
statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedEdgeCubExc

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedEdgeCub
open IntegrableSystems.CubeType.HomRedEdgeCubStrat
open IntegrableSystems.CubeType.HomRedSqQuadNadm (oddInv gscale cubePull_scale_slots)
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul
    parityPure_left_of_mul)
open IntegrableSystems.CubeType.HomRedVertexCub
  (cubSets cubPoly CubData chiS coeff_cubPoly cubData_of_vcOrbit)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the exceptional edge sub-stratum -/

section Defs

/-- **The exceptional sub-stratum** of edge quartics with cubic content: `e ∈ {4,5,6}`, `p² = 1`,
support condition, nonzero content, and all pair sums of `hStrat p f` zero. Project-local (Q18). -/
def ECExc (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) : Prop :=
  (e = 4 ∨ e = 5 ∨ e = 6) ∧ p ^ 2 = 1 ∧ (∀ S ∈ cubSets, e ∈ S → f S = 0) ∧ CubData f ∧
    ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE (hStrat p f) T = 0

/-- **The odd-slot pull** `cubePull (edgeCub e (-1) f) (parMu 1 ι)`. Project-local (Q18). -/
def excQ (e : Fin 8) (f : Finset (Fin 8) → K) (ι : K × K × K × K) : MvPolynomial (Fin 8) K :=
  cubePull (edgeCub e (-1) f) (parMu (1, 0, 0, 1) ι)

/-- **The admissible odd-slot matrices**: invertible, and scalar or of trace `0` with determinant
`± s²`. Project-local (Q18). -/
def ExcMat (ι : K × K × K × K) : Prop :=
  gdet ι ≠ 0 ∧ ((ι.2.1 = 0 ∧ ι.2.2.1 = 0 ∧ ι.1 = ι.2.2.2) ∨
    (ι.1 + ι.2.2.2 = 0 ∧ ∃ s : K, gdet ι = s ^ 2 ∨ gdet ι = -s ^ 2))

/-- **The exceptional family**: odd-slot pulls by admissible matrices of the `p = -1` members of
the `ECOrbit0` orbit. Project-local (Q18). -/
def excFamily (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ e' f' ι, ECOrbit0 e p f e' (-1) f' ∧ ExcMat ι ∧ R = excQ e' f' ι

end Defs

section Helpers

private theorem hex_sub {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S ⊆ {7}ᶜ :=
  (mem_powersetCard.mp hS).1

private theorem hex_card {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S.card = 3 :=
  (mem_powersetCard.mp hS).2

private theorem hex_ne7 {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem hex_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hex_rho_edge {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Symmetry.gen 2 e = 4 ∨ Symmetry.gen 2 e = 5 ∨ Symmetry.gen 2 e = 6 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem hex_card_edge {e : Fin 8} (he : e ≠ 7) :
    ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by
  rw [card_compl, card_pair he]; rfl

private theorem hex_subU {e : Fin 8} {S : Finset (Fin 8)} (hS : S ∈ cubSets) (heS : e ∉ S) :
    S ⊆ ({e, 7}ᶜ : Finset (Fin 8)) := by
  intro k hk
  have h7 := hex_sub hS hk
  simp only [mem_compl, mem_singleton] at h7
  simp only [mem_compl, mem_insert, mem_singleton, not_or]
  exact ⟨fun h ↦ heS (h ▸ hk), h7⟩

private theorem hex_compl_mem {e : Fin 8} (he : e ≠ 7) {S : Finset (Fin 8)} (hS : S ∈ cubSets)
    (heS : e ∉ S) :
    ({e, 7}ᶜ : Finset (Fin 8)) \ S ∈ cubSets ∧ e ∉ ({e, 7}ᶜ : Finset (Fin 8)) \ S := by
  refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, by simp⟩
  · intro k hk
    simp only [mem_sdiff, mem_compl, mem_insert, mem_singleton, not_or] at hk
    simp [hk.1.2]
  · rw [card_sdiff_of_subset (hex_subU hS heS), hex_card_edge he, hex_card hS]

private theorem hex_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hex_chiS_sq (S : Finset (Fin 8)) : (chiS S : K) * chiS S = 1 := by
  rw [chiS, ← prod_mul_distrib]
  exact prod_eq_one fun k _ ↦ hex_chi_sq k

private theorem hex_mem_image_rho (A : Finset (Fin 8)) (k : Fin 8) :
    k ∈ A.image (Symmetry.gen 2) ↔ Symmetry.gen 2 k ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    rwa [hex_rho_rho]
  · intro h
    exact mem_image.mpr ⟨_, h, hex_rho_rho k⟩

private theorem hex_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  ext k; rw [hex_mem_image_rho, hex_mem_image_rho, hex_rho_rho]

private theorem hex_image_mem {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    S.image (Symmetry.gen 2) ∈ cubSets := by
  rw [cubSets, mem_powersetCard] at hS ⊢
  refine ⟨?_, by rw [card_image_of_injective _ (Symmetry.gen 2).injective, hS.2]⟩
  intro k hk
  rw [hex_mem_image_rho] at hk
  have := hS.1 hk
  simp only [mem_compl, mem_singleton] at this ⊢
  intro h; apply this; rw [h]; rfl

private theorem hex_prod_U_chi {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) :
    ∏ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), (checkerboard u : K) = -1 := by
  have he7 := hex_ne7 he
  have hce : (checkerboard e : K) = 1 := by rcases he with rfl | rfl | rfl <;> simp [checkerboard]
  have huniv : ∏ u, (checkerboard u : K) = 1 := by
    simp [Fin.prod_univ_eight, checkerboard]
  have hc7 : (checkerboard 7 : K) = -1 := by simp [checkerboard]
  have h := prod_compl_mul_prod ({e, 7} : Finset (Fin 8)) (fun u ↦ (checkerboard u : K))
  rw [prod_pair he7, hce, hc7, huniv] at h
  linear_combination -h

private theorem hex_chiS_sdiff {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {S : Finset (Fin 8)}
    (hS : S ⊆ ({e, 7}ᶜ : Finset (Fin 8))) :
    (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) = -chiS S := by
  have h2 : (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) * chiS S = -1 := by
    rw [chiS, chiS, prod_sdiff hS, hex_prod_U_chi he]
  linear_combination (chiS S : K) * h2 -
    (chiS (({e, 7}ᶜ : Finset (Fin 8)) \ S) : K) * hex_chiS_sq (K := K) S

private theorem hex_chi_odd : ∀ s : Fin 8, s ≠ 7 →
    (checkerboard s : K) = if s ∈ ({1, 2, 3} : Finset (Fin 8)) then -1 else 1 := by
  intro s hs
  fin_cases s <;> simp [checkerboard] at hs ⊢

private theorem hex_chiS_eq {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    (chiS S : K) = (-1) ^ (S ∩ {1, 2, 3}).card := by
  have h : ∀ s ∈ S, (checkerboard s : K) =
      if s ∈ ({1, 2, 3} : Finset (Fin 8)) then -1 else 1 := fun s hs ↦
    hex_chi_odd s (by simpa using hex_sub hS hs)
  rw [chiS, prod_congr rfl h, prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter]

private theorem hex_card_rho (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2) ∩ {1, 2, 3}).card = (S ∩ {1, 2, 3}).card := by
  have hO : ({1, 2, 3} : Finset (Fin 8)).image (Symmetry.gen 2) = {1, 2, 3} := by decide
  have e1 : S.image (Symmetry.gen 2) ∩ {1, 2, 3} = (S ∩ {1, 2, 3}).image (Symmetry.gen 2) := by
    rw [image_inter_of_injOn _ _ (fun _ _ _ _ h ↦ (Symmetry.gen 2).injective h), hO]
  rw [e1, card_image_of_injective _ (Symmetry.gen 2).injective]

private theorem hex_pairE_smul {g g' : Finset (Fin 8) → K} {t : K}
    (h : ∀ S ∈ cubSets, g' S = t * g S) (T : Finset (Fin 8)) : pairE g' T = t * pairE g T := by
  rw [pairE, pairE, mul_sum]
  exact sum_congr rfl fun S hS ↦ h S (mem_filter.mp hS).1

private theorem hex_pairE_rho (g : Finset (Fin 8) → K) (T : Finset (Fin 8)) :
    pairE (fun S ↦ g (S.image (Symmetry.gen 2))) T = pairE g (T.image (Symmetry.gen 2)) := by
  rw [pairE, pairE]
  refine sum_nbij' (fun S ↦ S.image (Symmetry.gen 2)) (fun S ↦ S.image (Symmetry.gen 2))
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hTS⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hex_image_mem hS, image_subset_image hTS⟩
  · intro S hS
    obtain ⟨hS, hTS⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨hex_image_mem hS, ?_⟩
    have := image_subset_image (f := Symmetry.gen 2) hTS
    rwa [hex_image_image] at this
  · intro S _; exact hex_image_image S
  · intro S _; exact hex_image_image S
  · intro S _; rfl

private theorem hex_pair_rho {e : Fin 8} {T : Finset (Fin 8)}
    (hT : T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2) :
    T.image (Symmetry.gen 2) ∈ ({Symmetry.gen 2 e, 7}ᶜ : Finset (Fin 8)).powersetCard 2 := by
  obtain ⟨hTU, hT2⟩ := mem_powersetCard.mp hT
  refine mem_powersetCard.mpr ⟨fun k hk ↦ ?_, by
    rw [card_image_of_injective _ (Symmetry.gen 2).injective, hT2]⟩
  rw [hex_mem_image_rho] at hk
  have := hTU hk
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at this ⊢
  refine ⟨fun h ↦ this.1 (by rw [h, hex_rho_rho]), fun h ↦ this.2 (by rw [h]; rfl)⟩

private theorem hex_edgeCub_congr (e : Fin 8) (p : K) {b b' : Finset (Fin 8) → K}
    (h : ∀ S ∈ cubSets, b' S = b S) : edgeCub e p b' = edgeCub e p b := by
  unfold edgeCub cubPoly
  exact congrArg (_ * ·) (sum_congr rfl fun S hS ↦ by rw [h S hS])

private theorem hex_edgeCub_smul (e : Fin 8) (p c : K) (b : Finset (Fin 8) → K) :
    edgeCub e p (fun S ↦ c * b S) = C c * edgeCub e p b := by
  simp only [edgeCub, cubPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]; ring

private theorem hex_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hex_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hex_polyMA_cubPoly (f : Finset (Fin 8) → K) : PolyMA (cubPoly f) := by
  refine hex_polyMA_sum _ _ fun S _ ↦ ?_
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) S
  rw [IntegrableSystems.CubeType.HomRedDecl.mono] at this
  exact hex_polyMA_C_mul this _

private theorem hex_vars_cubPoly {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) : (cubPoly f).vars ⊆ {e, 7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S hS ↦ ?_)
  by_cases hf : f S = 0
  · simp [hf]
  have heS : e ∉ S := fun h ↦ hf (hsupp S hS h)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (hex_subU hS heS hs)

private theorem hex_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hex_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := hex_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem hex_kernel_eq (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) =
      (C k11 * X e + C k7) * (C 1 * X 7 + C 0) + (C ke * X e + C k0) := by
  simp only [map_one, map_zero, one_mul, add_zero]; ring

private theorem hex_polyMA_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    PolyMA (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K) := by
  rw [hex_kernel_eq]
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_mul_le v _ _).trans ?_)
    ((hex_degreeOf_affine v e ke k0).trans (by split_ifs <;> omega)))
  have h1 := hex_degreeOf_affine v e k11 k7
  have h2 := hex_degreeOf_affine v 7 (1 : K) 0
  by_cases hv : e = v
  · have : ¬ (7 : Fin 8) = v := fun h ↦ he (hv.trans h.symm)
    simp only [hv, this, ↓reduceIte] at h1 h2 ⊢
    omega
  · simp only [hv, ↓reduceIte] at h1
    split_ifs at h2 <;> omega

private theorem hex_vars_kernel (e : Fin 8) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).vars ⊆
      {e, 7} := by
  rw [hex_kernel_eq]
  refine (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset ?_ ?_))
    ((hex_vars_affine e ke k0).trans ?_))
  · exact (hex_vars_affine e k11 k7).trans (by simp)
  · exact (hex_vars_affine 7 1 0).trans (by simp)
  · simp

private theorem hex_edge_kernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K) = C 0 * X e * X 7 + C p * X e + C 1 * X 7 + C 0 := by
  simp

private theorem hex_polyMA_edgeKernel {e : Fin 8} (he : e ≠ 7) (p : K) :
    PolyMA (C p * X e + X 7 : MvPolynomial (Fin 8) K) := by
  rw [hex_edge_kernel]; exact hex_polyMA_kernel he _ _ _ _

private theorem hex_vars_edgeKernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K).vars ⊆ {e, 7} := by
  rw [hex_edge_kernel]; exact hex_vars_kernel e _ _ _ _

private theorem hex_edgeCub_ne_zero {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f) : edgeCub e p f ≠ 0 := by
  obtain ⟨S, hS, hfS⟩ := hf
  have heS : e ∉ S := fun h ↦ hfS (hsupp S hS h)
  intro h
  have := coeff_edgeCub_seven he p hsupp hS heS
  rw [h, MvPolynomial.coeff_zero] at this
  exact hfS this.symm

private theorem hex_cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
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

private theorem hex_p_cases {p : K} (hp2 : p ^ 2 = 1) : p = 1 ∨ p = -1 := by
  have : (p - 1) * (p + 1) = 0 := by linear_combination hp2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

private theorem hex_hStrat_neg_one (f : Finset (Fin 8) → K) : hStrat (-1) f = f := by
  funext S; simp [hStrat]

/-- Multi-affine polynomials with the same squarefree coefficients are equal. -/
private theorem hex_ext {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q)
    (h : ∀ T, P.coeff (Multiaffine.squarefreeExponent T) =
      Q.coeff (Multiaffine.squarefreeExponent T)) : P = Q := by
  ext d
  by_cases hd : ∀ v, d v ≤ 1
  · rw [← Multiaffine.squarefreeExponent_support_eq d hd]
    exact h _
  · simp only [not_forall, not_le] at hd
    obtain ⟨v, hv⟩ := hd
    have z : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → R.coeff d = 0 := by
      intro R hR
      by_contra hne
      have := (MvPolynomial.degreeOf_le_iff.mp (hR v)) d (mem_support_iff.mpr hne)
      omega
    rw [z P hP, z Q hQ]

/-- Anti-palindromy from vanishing pair sums (explicit sign `-1`). -/
private theorem hex_antipal [CharZero K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (h : ∀ T ∈ ({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2, pairE f T = 0) :
    ∀ S ∈ cubSets, e ∉ S → f (({e, 7}ᶜ : Finset (Fin 8)) \ S) = -1 * f S := by
  intro S hS heS
  have c := pair_certificate he hsupp hS heS
  have z1 : ∑ T ∈ S.powersetCard 2, pairE f T = 0 := sum_eq_zero fun T hT ↦
    h T (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hT).1.trans (hex_subU hS heS),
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

omit [Field K] in
/-- `parMu A B k` by parity. -/
private theorem hex_parMu_e {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (A B : K × K × K × K) :
    parMu A B e = A := by
  rcases he with rfl | rfl | rfl <;> rfl

end Helpers

/-! ## Elementary facts -/

section Basic

/-- **The exceptional sub-stratum is palindromic** (characteristic zero): `ECExc e p f` gives
`EdgePal e f` (sign `-1` for `p = -1`, `+1` for `p = 1`). Project-local (Q18). -/
theorem edgePal_of_ecExc [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECExc e p f) : EdgePal e f := by
  obtain ⟨he3, hp2, hsupp, -, hz⟩ := hd
  have he := hex_ne7 he3
  rcases hex_p_cases hp2 with rfl | rfl
  · have hsuppH : ∀ S ∈ cubSets, e ∈ S → hStrat 1 f S = 0 := fun S hS h ↦ by
      simp [hStrat, hsupp S hS h]
    have hA := hex_antipal he3 hsuppH hz
    refine ⟨1, one_pow 2, fun S hS heS ↦ ?_⟩
    have h1 := hA S hS heS
    simp only [hStrat] at h1
    rw [← hex_chiS_eq (hex_compl_mem he hS heS).1, ← hex_chiS_eq hS,
      hex_chiS_sdiff he3 (hex_subU hS heS)] at h1
    linear_combination (-(chiS S : K)) * h1 -
      (f (({e, 7}ᶜ : Finset (Fin 8)) \ S) - f S) * hex_chiS_sq (K := K) S
  · rw [hex_hStrat_neg_one] at hz
    exact ⟨-1, by norm_num, hex_antipal he3 hsupp hz⟩

/-- **`ECOrbit0` preserves the exceptional sub-stratum** (any field). Project-local (Q18). -/
theorem ecExc_of_ecOrbit0 {e e' : Fin 8} {p p' : K} {f f' : Finset (Fin 8) → K}
    (hd : ECExc e p f) (h : ECOrbit0 e p f e' p' f') : ECExc e' p' f' := by
  obtain ⟨he3, hp2, hsupp, hcd, hz⟩ := hd
  have hρ3 := hex_rho_edge he3
  obtain ⟨t, ht, ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩⟩ := h <;>
    subst e' p'
  · refine ⟨he3, hp2, fun S hS heS ↦ by rw [h1 S hS, hsupp S hS heS, mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inl h1⟩, fun T hT ↦ ?_⟩
    rw [hex_pairE_smul (g' := hStrat p f') (g := hStrat p f) (t := t)
      (fun S hS ↦ by simp only [hStrat]; rw [h1 S hS]; ring), hz T hT, mul_zero]
  · refine ⟨he3, by rw [neg_sq]; exact hp2,
      fun S hS heS ↦ by rw [h1 S hS, hsupp S hS heS, mul_zero, mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inl h1)⟩, fun T hT ↦ ?_⟩
    rw [hex_pairE_smul (g' := hStrat (-p) f') (g := hStrat p f) (t := t)
      (fun S hS ↦ by
        simp only [hStrat]; rw [h1 S hS, hex_chiS_eq hS, neg_neg, neg_pow p]; ring),
      hz T hT, mul_zero]
  · refine ⟨hρ3, hp2, fun S hS heS ↦ by
        rw [h1 S hS, hsupp _ (hex_image_mem hS) (by rwa [hex_mem_image_rho]), mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inr (Or.inl h1))⟩, fun T hT ↦ ?_⟩
    have hT' := hex_pair_rho hT
    rw [hex_rho_rho] at hT'
    rw [hex_pairE_smul (g' := hStrat p f')
      (g := fun S ↦ hStrat p f (S.image (Symmetry.gen 2))) (t := t)
      (fun S hS ↦ by simp only [hStrat]; rw [h1 S hS, hex_card_rho]; ring), hex_pairE_rho,
      hz _ hT', mul_zero]
  · refine ⟨hρ3, by rw [neg_sq]; exact hp2, fun S hS heS ↦ by
        rw [h1 S hS, hsupp _ (hex_image_mem hS) (by rwa [hex_mem_image_rho]), mul_zero,
          mul_zero],
      cubData_of_vcOrbit hcd ⟨t, ht, Or.inr (Or.inr (Or.inr h1))⟩, fun T hT ↦ ?_⟩
    have hT' := hex_pair_rho hT
    rw [hex_rho_rho] at hT'
    rw [hex_pairE_smul (g' := hStrat (-p) f')
      (g := fun S ↦ hStrat p f (S.image (Symmetry.gen 2))) (t := t)
      (fun S hS ↦ by
        simp only [hStrat]
        rw [h1 S hS, hex_card_rho, hex_chiS_eq hS, neg_neg, neg_pow p]
        ring), hex_pairE_rho, hz _ hT', mul_zero]

/-- **The trichotomy** (characteristic zero): an edge datum with cubic content (`e ∈ {4,5,6}`,
`p ≠ 0`, support condition, nonzero content) is `ECData`, `ECStrat` or `ECExc`. Project-local
(Q18). -/
theorem ecData_or_ecStrat_or_ecExc [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hcd : CubData f) : ECData e p f ∨ ECStrat e p f ∨ ECExc e p f := by
  by_cases h : p ^ 2 = 1 ∧ EdgePal e f
  · by_cases hall : ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE (hStrat p f) T = 0
    · exact Or.inr (Or.inr ⟨he, h.1, hsupp, hcd, hall⟩)
    · exact Or.inr (Or.inl ⟨he, h.1, hsupp, hcd, h.2, hall⟩)
  · exact Or.inl ⟨he, hp, hsupp, hcd, h⟩

end Basic

/-! ## Project-local Mathlib supplement — Möbius covariance -/

section Cov

/-- Double counting: `∑_{v ∈ U_e \ W} E_{W ∪ {v}} = (3 - |W|) E_W` for `W ⊆ U_e`. -/
private theorem hex_sum_insert {e : Fin 8} {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {W : Finset (Fin 8)} :
    ∑ v ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ W, pairE f (insert v W) =
      ((3 - W.card : ℕ) : K) * pairE f W := by
  simp only [pairE, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hf : f S = 0
  · simp [hf]
  have hSU := hex_subU hS fun h ↦ hf (hsupp S hS h)
  by_cases hWS : W ⊆ S
  · rw [if_pos hWS]
    have e1 : ∀ v ∈ ({e, 7}ᶜ : Finset (Fin 8)) \ W,
        (if insert v W ⊆ S then f S else 0) = if v ∈ S then f S else 0 := fun v _ ↦ by
      simp only [insert_subset_iff, hWS, and_true]
    have e2 : (({e, 7}ᶜ : Finset (Fin 8)) \ W) ∩ S = S \ W := by
      ext k; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hSU h1, h2⟩, h1⟩
    rw [sum_congr rfl e1, sum_ite_mem, e2, sum_const, card_sdiff_of_subset hWS, hex_card hS,
      nsmul_eq_mul]
  · rw [if_neg hWS, mul_zero]
    exact sum_eq_zero fun v _ ↦ if_neg fun h ↦ hWS ((subset_insert v W).trans h)

/-- The small pair sums vanish with the pair sums. -/
private theorem hex_pairE_small [CharZero K] {e : Fin 8} (_he : e ≠ 7) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hV : ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE f T = 0) :
    (∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), pairE f {u} = 0) ∧ pairE f ∅ = 0 := by
  have h1 : ∀ u ∈ ({e, 7}ᶜ : Finset (Fin 8)), pairE f {u} = 0 := by
    intro u hu
    have h := hex_sum_insert (K := K) (e := e) hsupp (f := f) (W := {u})
    rw [sum_eq_zero fun v hv ↦ hV _ ?_] at h
    · rw [card_singleton] at h
      norm_num at h
      exact h
    · obtain ⟨hvU, hvu⟩ := mem_sdiff.mp hv
      have hvu' : v ≠ u := fun h ↦ hvu (mem_singleton.mpr h)
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact hvU
        · rw [mem_singleton.mp hk]; exact hu
      · rw [card_insert_of_notMem (by simpa using hvu'), card_singleton]
  refine ⟨h1, ?_⟩
  have h := hex_sum_insert (K := K) (e := e) hsupp (f := f) (W := ∅)
  rw [sdiff_empty, sum_eq_zero fun v hv ↦ by rw [insert_empty]; exact h1 v hv] at h
  rw [card_empty] at h
  norm_num at h
  exact h

/-- **Translation invariance of the content** (characteristic zero, `e ∈ {4,5,6}`, support
condition, all pair sums zero): `facePull U_e (1, t, 0, 1) (cubPoly f) = cubPoly f`.
Project-local (Q18). -/
theorem facePull_cubPoly_transl [CharZero K] {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hV : ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE f T = 0) (t : K) :
    facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (1, t, 0, 1)) (cubPoly f) = cubPoly f := by
  have he7 := hex_ne7 he
  obtain ⟨hs1, hs0⟩ := hex_pairE_small he7 hsupp hV
  refine hex_ext (polyMA_facePull _ _ _) (hex_polyMA_cubPoly f) fun W ↦ ?_
  rw [coeff_cubPoly]
  by_cases hW : W ⊆ ({e, 7}ᶜ : Finset (Fin 8))
  · rw [coeff_facePull_cubPoly_c0 he7 hsupp 1 t 1 hW, one_pow, one_pow, one_mul, mul_one]
    have hc : W.card = 0 ∨ W.card = 1 ∨ W.card = 2 ∨ W.card = 3 ∨ 4 ≤ W.card := by omega
    have hnot : W.card ≠ 3 → W ∉ cubSets := fun h h' ↦ h (hex_card h')
    rcases hc with hc | hc | hc | hc | hc
    · rw [if_neg (hnot (by omega)), card_eq_zero.mp hc, hs0, mul_zero]
    · obtain ⟨u, rfl⟩ := card_eq_one.mp hc
      rw [hs1 u (hW (mem_singleton_self u)), mul_zero, if_neg (hnot (by rw [hc]; decide))]
    · rw [hV W (mem_powersetCard.mpr ⟨hW, hc⟩), mul_zero, if_neg (hnot (by rw [hc]; decide))]
    · have hWc : W ∈ cubSets := mem_powersetCard.mpr ⟨fun k hk ↦ by
        have := hW hk
        simp only [mem_compl, mem_insert, mem_singleton, not_or] at this
        simpa using this.2, hc⟩
      rw [if_pos hWc, pairE_of_mem f hWc, hc]
      simp
    · have hz : pairE f W = 0 := by
        refine sum_eq_zero fun S hS ↦ ?_
        obtain ⟨hS, hWS⟩ := mem_filter.mp hS
        have := card_le_card hWS
        rw [hex_card hS] at this
        omega
      rw [hz, mul_zero, if_neg (hnot (by omega))]
  · obtain ⟨k, hkW, hkU⟩ := not_subset.mp hW
    have hz : (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (1, t, 0, 1)) (cubPoly f)).coeff
        (Multiaffine.squarefreeExponent W) = 0 := by
      by_contra hne
      have hk : k ∈ (facePull ({e, 7}ᶜ : Finset (Fin 8)) (fun _ ↦ (1, t, 0, 1))
          (cubPoly f)).vars := by
        rw [mem_vars_iff_mem_support]
        refine ⟨_, mem_support_iff.mpr hne, ?_⟩
        rw [Finsupp.mem_support_iff, Multiaffine.squarefreeExponent_apply, if_pos hkW]
        exact one_ne_zero
      exact hkU (vars_facePull_subset _ _ _ hk)
    rw [hz]
    split_ifs with hWc
    · have heW : e ∈ W := by
        by_contra heW
        exact hW (hex_subU hWc heW)
      rw [hsupp W hWc heW]
    · rfl

/-- **Translation invariance of the edge quartic** (characteristic zero, `e ∈ {4,5,6}`, support
condition, all pair sums zero): `cubePull (edgeCub e (-1) f) (1, t, 0, 1) = edgeCub e (-1) f`.
Project-local (Q18). -/
theorem cubePull_edgeCub_transl [CharZero K] {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hV : ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE f T = 0) (t : K) :
    cubePull (edgeCub e (-1) f) (fun _ ↦ (1, t, 0, 1)) = edgeCub e (-1) f := by
  rw [cubePull_edgeCub_facePull (hex_ne7 he) (-1) hsupp 1 t 0 1,
    facePull_cubPoly_transl he hsupp hV t, edgeCub]
  congr 1
  simp

/-- The anti-diagonal pull of an anti-palindromic edge quartic. -/
private theorem hex_anti [CharZero K] {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hV : ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE f T = 0) (β γ : K) :
    cubePull (edgeCub e (-1) f) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 4 * γ ^ 4) * edgeCub e (-1) f := by
  have hfs := fstar_eq_of_edgePal hsupp (hex_antipal he hsupp hV)
  rw [cubePull_edgeCub_antiScaled (hex_ne7 he) (-1) hsupp,
    antiEdgeCub_eq he (neg_ne_zero.mpr one_ne_zero) hsupp, inv_neg, inv_one,
    hex_edgeCub_congr e (-1) (b := fun S ↦ -1 * f S) hfs, hex_edgeCub_smul]
  simp only [map_neg, map_one]
  ring

/-- **Möbius covariance** (characteristic zero, `e ∈ {4,5,6}`, support condition, all pair sums
zero, `gdet g ≠ 0`): `cubePull (edgeCub e (-1) f) g = Δ⁴ · edgeCub e (-1) f`. Project-local (Q18). -/
theorem cubePull_edgeCub_exc [CharZero K] {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hV : ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE f T = 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    cubePull (edgeCub e (-1) f) (fun _ ↦ g) = C (gdet g ^ 4) * edgeCub e (-1) f := by
  have hE := polyMA_edgeCub (hex_ne7 he) (-1) hsupp
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg ⊢
  by_cases hγ : γ = 0
  · subst hγ
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hfac : (α, β, (0 : K), δ) = gmul (α, 0, 0, δ) (1, β / α, 0, 1) := by
      simp only [gmul, Prod.mk.injEq]
      refine ⟨by ring, by field_simp; ring, by ring, by ring⟩
    rw [hfac, ← cubePull_cubePull hE, cubePull_edgeCub_diag (hex_ne7 he) (-1) hsupp,
      cubePull_C_mul, cubePull_edgeCub_transl he hsupp hV]
    congr 2
    ring
  · set b : K := -((α * δ - β * γ) / γ) with hb
    have hfac : (α, β, γ, δ) = gmul (gmul (1, α / γ, 0, 1) (0, b, γ, 0)) (1, δ / γ, 0, 1) := by
      simp only [gmul, Prod.mk.injEq, hb]
      refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by field_simp <;> ring⟩
    rw [hfac, ← cubePull_cubePull hE, ← cubePull_cubePull hE,
      cubePull_edgeCub_transl he hsupp hV, hex_anti he hsupp hV, cubePull_C_mul,
      cubePull_edgeCub_transl he hsupp hV]
    congr 2
    simp only [hb]
    field_simp

end Cov

/-! ## Project-local Mathlib supplement — odd-slot pulls -/

section Alg

private theorem hex_facePull_add (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (P Q : MvPolynomial (Fin 8) K) : facePull U μ (P + Q) = facePull U μ P + facePull U μ Q := by
  simp only [facePull, MvPolynomial.coeff_add, map_add, add_mul, sum_add_distrib]

private theorem hex_C_mul_X (k : Fin 8) (a : K) :
    (C a * X k : MvPolynomial (Fin 8) K) = monomial (Multiaffine.squarefreeExponent {k}) a := by
  rw [show (X k : MvPolynomial (Fin 8) K) = ∏ j ∈ {k}, X j from (prod_singleton _ _).symm,
    Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hex_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

private theorem hex_facePull_kernel {e : Fin 8} (he : e ≠ 7) (p : K)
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
  conv_lhs => rw [h7, hex_C_mul_X, hex_C_mul_X]
  rw [hex_facePull_add,
    hex_facePull_monomial (by simp) _ _, hex_facePull_monomial (by simp) _ _, s1, s2]
  simp only [prod_singleton, map_one, one_mul]
  ring

private theorem hex_gdet_parMu {ι : K × K × K × K} (hι : gdet ι ≠ 0) (k : Fin 8) :
    gdet (parMu (1, 0, 0, 1) ι k) ≠ 0 := by
  fin_cases k <;> first | exact hι | simp [parMu, gdet]

/-- **The odd-slot pull factors** (any field, `e ∈ {4,5,6}`, support condition): kernel
`-c X_e X₇ - d X_e + a X₇ + b` times the content pull on `U_e`. Project-local (Q18). -/
theorem excQ_eq {e : Fin 8} {f : Finset (Fin 8) → K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (ι : K × K × K × K) :
    excQ e f ι = (C (-ι.2.2.1) * X e * X 7 + C (-ι.2.2.2) * X e + C ι.1 * X 7 + C ι.2.1) *
      facePull ({e, 7}ᶜ : Finset (Fin 8)) (parMu (1, 0, 0, 1) ι) (cubPoly f) := by
  have he7 := hex_ne7 he
  rw [excQ, edgeCub, cubePull_mul_of_disjoint (hex_polyMA_edgeKernel he7 (-1))
    (hex_polyMA_cubPoly f) (hex_vars_edgeKernel e (-1)) (hex_vars_cubPoly hsupp)
    disjoint_compl_right, union_compl, compl_univ, prod_empty, mul_one, hex_facePull_kernel he7,
    hex_parMu_e he]
  congr 1
  obtain ⟨a, b, c, d⟩ := ι
  change C (-1) * ((C 1 * X e + C 0) * (C c * X 7 + C d)) +
    (C a * X 7 + C b) * (C 0 * X e + C 1) = _
  simp only [map_neg, map_one, map_zero]
  ring

/-- **Odd-slot pulls are nonzero** (any field, `CubData f`, `gdet ι ≠ 0`). Project-local (Q18). -/
theorem excQ_ne_zero {e : Fin 8} {f : Finset (Fin 8) → K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hcd : CubData f) {ι : K × K × K × K}
    (hι : gdet ι ≠ 0) : excQ e f ι ≠ 0 :=
  hex_cubePull_ne_zero (polyMA_edgeCub (hex_ne7 he) (-1) hsupp)
    (hex_edgeCub_ne_zero (hex_ne7 he) (-1) hsupp hcd) (hex_gdet_parMu hι)

/-- **The content factor of an odd-slot pull is nonzero** (any field, `CubData f`,
`gdet ι ≠ 0`). Project-local (Q18). -/
theorem facePull_excQ_ne_zero {e : Fin 8} {f : Finset (Fin 8) → K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hcd : CubData f) {ι : K × K × K × K}
    (hι : gdet ι ≠ 0) :
    facePull ({e, 7}ᶜ : Finset (Fin 8)) (parMu (1, 0, 0, 1) ι) (cubPoly f) ≠ 0 := by
  have h := excQ_ne_zero he hsupp hcd hι
  rw [excQ_eq he hsupp] at h
  exact right_ne_zero_of_mul h

/-- **The checkerboard pull of an odd-slot pull** (any field):
`cubePull (excQ e f ι) checkerMu = excQ e f (ι · ν)`, `ν = (-1, 0, 0, 1)`. Project-local (Q18). -/
theorem cubePull_excQ_checkerMu {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (ι : K × K × K × K) :
    cubePull (excQ e f ι) checkerMu = excQ e f (gmul ι (-1, 0, 0, 1)) := by
  rw [excQ, cubePull_cubePull (polyMA_edgeCub (hex_ne7 he) (-1) hsupp), excQ]
  congr 1
  funext k
  obtain ⟨a, b, c, d⟩ := ι
  fin_cases k <;> simp [parMu, checkerMu, checkerboard, gmul]

/-- **Renaming an odd-slot pull by the reversal** (any field). Project-local (Q18). -/
theorem rename_excQ {e : Fin 8} {f : Finset (Fin 8) → K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (ι : K × K × K × K) :
    rename (Symmetry.gen 2) (excQ e f ι) =
      excQ (Symmetry.gen 2 e) (fun S ↦ f (S.image (Symmetry.gen 2))) ι := by
  rw [excQ, ← cubePull_rename_gen_two (polyMA_edgeCub (hex_ne7 he) (-1) hsupp), rename_edgeCub]
  rfl

/-- **Scalar odd-slot pulls** (any field): `excQ e f (λ, 0, 0, λ) = λ⁴ · edgeCub e (-1) f`.
Project-local (Q18). -/
theorem excQ_scalar {e : Fin 8} {f : Finset (Fin 8) → K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (l : K) :
    excQ e f (l, 0, 0, l) = C (l ^ 4) * edgeCub e (-1) f := by
  have hE := polyMA_edgeCub (hex_ne7 he) (-1) hsupp
  have hm : parMu ((1 : K), (0 : K), (0 : K), (1 : K)) (l, 0, 0, l) = fun k ↦
      ((![1, l, l, l, 1, 1, 1, l] : Fin 8 → K) k, 0, 0, (![1, l, l, l, 1, 1, 1, l] : Fin 8 → K) k) := by
    funext k; fin_cases k <;> rfl
  rw [excQ, hm, cubePull_scalar_all hE, Fin.prod_univ_eight]
  congr 2
  simp only [Matrix.cons_val, one_mul, mul_one]
  ring

/-- **Trace-zero diagonal odd-slot pulls** (characteristic zero):
`excQ e f (-λ, 0, 0, λ) = λ⁴ · edgeCub e 1 (-χ f)`. Project-local (Q18). -/
theorem excQ_nu [CharZero K] {e : Fin 8} {f : Finset (Fin 8) → K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (l : K) :
    excQ e f (-l, 0, 0, l) = C (l ^ 4) * edgeCub e 1 (fun S ↦ -(chiS S * f S)) := by
  have hm : parMu ((1 : K), (0 : K), (0 : K), (1 : K)) (-l, 0, 0, l) = fun k ↦
      gscale ((![1, l, l, l, 1, 1, 1, l] : Fin 8 → K) k) (checkerMu k) := by
    funext k; fin_cases k <;> simp [parMu, gscale, checkerMu, checkerboard]
  rw [excQ, hm, cubePull_scale_slots, cubePull_edgeCub_checkerMu he (-1) hsupp, neg_neg,
    Fin.prod_univ_eight]
  congr 2
  simp only [Matrix.cons_val, one_mul, mul_one]
  ring

/-- **Constant pulls of odd-slot pulls conjugate** (characteristic zero, all pair sums zero,
`gdet g ≠ 0`): `cubePull (excQ e f ι) g = excQ e f (gadj g · ι · g)`, no scalar. Project-local
(Q18). -/
theorem cubePull_excQ_const [CharZero K] {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hV : ∀ T ∈ (({e, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE f T = 0)
    (ι : K × K × K × K) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    cubePull (excQ e f ι) (fun _ ↦ g) = excQ e f (gmul (gadj g) (gmul ι g)) := by
  have hE := polyMA_edgeCub (hex_ne7 he) (-1) hsupp
  set s : Fin 8 → K := ![1, gdet g, gdet g, gdet g, 1, 1, 1, gdet g] with hs
  have hprod : ∏ k, s k = gdet g ^ 4 := by
    rw [Fin.prod_univ_eight, hs]
    simp only [Matrix.cons_val, one_mul, mul_one]
    ring
  have hodd : gmul g (gmul (gadj g) (gmul ι g)) = gscale (gdet g) (gmul ι g) := by
    obtain ⟨a, b, c, d⟩ := ι
    obtain ⟨α, β, γ, δ⟩ := g
    simp only [gmul, gadj, gscale, gdet, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have heven : gmul g (1, 0, 0, 1) = gscale 1 (gmul (1, 0, 0, 1) g) := by
    obtain ⟨α, β, γ, δ⟩ := g
    simp [gmul, gscale]
  have key : (fun k ↦ gmul g (parMu (1, 0, 0, 1) (gmul (gadj g) (gmul ι g)) k)) =
      fun k ↦ gscale (s k) (gmul (parMu (1, 0, 0, 1) ι k) g) := by
    funext k; fin_cases k <;> first | exact heven | exact hodd
  have h1 : C (gdet g ^ 4) * excQ e f (gmul (gadj g) (gmul ι g)) =
      cubePull (edgeCub e (-1) f)
        (fun k ↦ gmul g (parMu (1, 0, 0, 1) (gmul (gadj g) (gmul ι g)) k)) := by
    rw [excQ, ← cubePull_C_mul, ← cubePull_edgeCub_exc he hsupp hV hg, cubePull_cubePull hE]
  have h2 : cubePull (excQ e f ι) (fun _ ↦ g) =
      cubePull (edgeCub e (-1) f) (fun k ↦ gmul (parMu (1, 0, 0, 1) ι k) g) := by
    rw [excQ, cubePull_cubePull hE]
  rw [key, cubePull_scale_slots, hprod, ← h2] at h1
  exact (mul_left_cancel₀ (by rw [Ne, C_eq_zero]; exact pow_ne_zero 4 hg) h1).symm

end Alg

/-! ## Project-local Mathlib supplement — rigidity of odd-slot pulls -/

section Rigid

private theorem hex_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem hex_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem hex_coeff_kernel {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K)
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
    rw [hex_sqExp_empty]; rfl
  rw [mul_assoc, hXX, hX e, hX 7, hC k0, C_mul_monomial, C_mul_monomial, C_mul_monomial,
    mul_one, mul_one, mul_one, hex_coeff_add, hex_coeff_add, hex_coeff_add, coeff_monomial,
    coeff_monomial, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hex_union_inter {Y X T : Finset (Fin 8)} (hX : X ⊆ Y) (hT : T ⊆ Yᶜ) :
    (X ∪ T) ∩ Y = X ∧ (X ∪ T) ∩ Yᶜ = T := by
  constructor <;> ext k <;> simp only [mem_inter, mem_union, mem_compl] <;>
    have h1 := @hX k <;> have h2 := @hT k <;> simp only [mem_compl] at h2 <;> tauto

private theorem hex_coeff_kernel_mul {e : Fin 8} (he : e ≠ 7) {F : MvPolynomial (Fin 8) K}
    (hF : PolyMA F) (hFv : F.vars ⊆ {e, 7}ᶜ) (k11 ke k7 k0 : K) {X' T : Finset (Fin 8)}
    (hX : X' ⊆ {e, 7}) (hT : T ⊆ {e, 7}ᶜ) :
    ((C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0) * F).coeff
        (Multiaffine.squarefreeExponent (X' ∪ T)) =
      (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
        (Multiaffine.squarefreeExponent X') * F.coeff (Multiaffine.squarefreeExponent T) := by
  obtain ⟨e1, e2⟩ := hex_union_inter hX hT
  rw [coeff_mul_of_disjoint (hex_polyMA_kernel he _ _ _ _) hF (hex_vars_kernel e _ _ _ _) hFv
    disjoint_compl_right, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1,
    e2]

private theorem hex_kc_empty {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent ∅) = k0 := by
  rw [hex_coeff_kernel he]; simp

private theorem hex_kc_e {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {e}) = ke := by
  rw [hex_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {e} := fun h ↦ by
    have : (7 : Fin 8) ∈ ({e} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this).symm
  have h2 : ({7} : Finset (Fin 8)) ≠ {e} := fun h ↦ he (singleton_injective h).symm
  simp [h1, h2]

private theorem hex_kc_7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
    (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 + C k0 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {7}) = k7 := by
  rw [hex_coeff_kernel he]
  have h1 : ({e, 7} : Finset (Fin 8)) ≠ {7} := fun h ↦ by
    have : e ∈ ({7} : Finset (Fin 8)) := h ▸ by simp
    exact he (mem_singleton.mp this)
  have h2 : ({e} : Finset (Fin 8)) ≠ {7} := fun h ↦ he (singleton_injective h)
  simp [h1, h2]

private theorem hex_kc_e7 {e : Fin 8} (he : e ≠ 7) (k11 ke k7 k0 : K) :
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
  rw [hex_coeff_kernel he]
  simp [h1, h2, h3]

private theorem hex_kernel_parity {e : Fin 8} (he : e ≠ 7) {k11 ke k7 k0 : K}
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
    · exact ⟨{e, 7}, by rw [hex_kc_e7 he]; exact h, by rw [card_pair he]; decide⟩
    · exact ⟨∅, by rw [hex_kc_empty he]; exact h, by simp⟩
  obtain ⟨T, hT, hTo⟩ : ∃ T : Finset (Fin 8), (C k11 * X e * X 7 + C ke * X e + C k7 * X 7 +
      C k0 : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent T) ≠ 0 ∧
      ¬ Even T.card := by
    rcases h2 with h | h
    · exact ⟨{e}, by rw [hex_kc_e he]; exact h, by simp⟩
    · exact ⟨{7}, by rw [hex_kc_7 he]; exact h, by simp⟩
  exact hTo ((hP S T hS hT).mp hSe)

private theorem hex_degree_sqExp (U : Finset (Fin 8)) :
    Finsupp.degree (Multiaffine.squarefreeExponent U) = U.card := by
  rw [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [Multiaffine.squarefreeExponent_apply, hi]

private theorem hex_kernel_polyMA_vars {e : Fin 8} (_he : e = 4 ∨ e = 5 ∨ e = 6)
    {f : Finset (Fin 8) → K} (ι : K × K × K × K) :
    PolyMA (facePull ({e, 7}ᶜ : Finset (Fin 8)) (parMu (1, 0, 0, 1) ι) (cubPoly f)) ∧
      (facePull ({e, 7}ᶜ : Finset (Fin 8)) (parMu (1, 0, 0, 1) ι) (cubPoly f)).vars ⊆
        {e, 7}ᶜ :=
  ⟨polyMA_facePull _ _ _, vars_facePull_subset _ _ _⟩

/-- **Sign-homogeneous odd-slot pulls** (characteristic zero, `CubData f`, `gdet ι ≠ 0`, `κ ≠ 0`):
`ι` is diagonal or anti-diagonal. Project-local (Q18). -/
theorem signHom_excQ [CharZero K] {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hcd : CubData f)
    {ι : K × K × K × K} (hι : gdet ι ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * excQ e f ι))) :
    (ι.2.1 = 0 ∧ ι.2.2.1 = 0) ∨ (ι.1 = 0 ∧ ι.2.2.2 = 0) := by
  have he7 := hex_ne7 he
  have hMA : PolyMA (C κ * excQ e f ι) := by
    rw [excQ, ← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  rw [excQ_eq he hsupp] at hPP
  obtain ⟨hF, hFv⟩ := hex_kernel_polyMA_vars he (f := f) ι
  rcases hex_kernel_parity he7 (parityPure_left_of_mul (hex_polyMA_kernel he7 _ _ _ _) hF
    (hex_vars_kernel e _ _ _ _) hFv disjoint_compl_right hPP
    (facePull_excQ_ne_zero he hsupp hcd hι)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, neg_eq_zero.mp h1⟩
  · exact Or.inr ⟨h2, neg_eq_zero.mp h1⟩

/-- **Homogeneous odd-slot pulls are diagonal** (any field, `CubData f`, `gdet ι ≠ 0`).
Project-local (Q18). -/
theorem diag_of_isHomogeneous_excQ {e : Fin 8} {f : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hcd : CubData f)
    {ι : K × K × K × K} (hι : gdet ι ≠ 0) (h : (excQ e f ι).IsHomogeneous 4) :
    ι.2.1 = 0 ∧ ι.2.2.1 = 0 := by
  have he7 := hex_ne7 he
  have hne := excQ_ne_zero he hsupp hcd hι
  rw [excQ_eq he hsupp] at h hne
  obtain ⟨hK0, hF0⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨i, j, -, hK, -⟩ := isHomogeneous_of_mul hK0 hF0 h
  have hdeg : ∀ S : Finset (Fin 8), (C (-ι.2.2.1) * X e * X 7 + C (-ι.2.2.2) * X e + C ι.1 * X 7 +
      C ι.2.1 : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) ≠ 0 →
      S.card = i := fun S hS ↦ by
    by_contra hne
    exact hS (hK.coeff_eq_zero (by rw [hex_degree_sqExp]; exact hne))
  obtain ⟨a, b, c, d⟩ := ι
  simp only [gdet] at hι ⊢
  have hb : b ≠ 0 → i = 0 := fun hb ↦ by
    have := hdeg ∅ (by rw [hex_kc_empty he7]; exact hb); simpa using this.symm
  have ha : a ≠ 0 → i = 1 := fun ha ↦ by
    have := hdeg {7} (by rw [hex_kc_7 he7]; exact ha); simpa using this.symm
  have hc : c ≠ 0 → i = 2 := fun hc ↦ by
    have := hdeg {e, 7} (by rw [hex_kc_e7 he7]; exact neg_ne_zero.mpr hc)
    rw [card_pair he7] at this; exact this.symm
  have hd : d ≠ 0 → i = 1 := fun hd ↦ by
    have := hdeg {e} (by rw [hex_kc_e he7]; exact neg_ne_zero.mpr hd); simpa using this.symm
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

private theorem hex_edgeCub_expand {e : Fin 8} (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) :
    edgeCub e p f = ∑ S ∈ cubSets, (C (p * f S) * ∏ k ∈ insert e S, X k +
      C (f S) * ∏ k ∈ insert 7 S, X k) := by
  rw [edgeCub, cubPoly, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases heS : e ∈ S
  · simp [hsupp S hS heS]
  · have h7S : (7 : Fin 8) ∉ S := fun h ↦ by simpa using hex_sub hS h
    rw [prod_insert heS, prod_insert h7S, C_mul]; ring

/-- The support of an edge quartic: each monomial contains exactly one of `e`, `7`. -/
private theorem hex_edgeCub_supp {e : Fin 8} (he : e ≠ 7) (p : K) {f : Finset (Fin 8) → K}
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) {W : Finset (Fin 8)}
    (hW : (edgeCub e p f).coeff (Multiaffine.squarefreeExponent W) ≠ 0) :
    (e ∈ W ∧ (7 : Fin 8) ∉ W) ∨ ((7 : Fin 8) ∈ W ∧ e ∉ W) := by
  by_contra hn
  apply hW
  rw [hex_edgeCub_expand p hsupp, coeff_sum]
  refine sum_eq_zero fun S hS ↦ ?_
  by_cases hf : f S = 0
  · simp [hf]
  have heS : e ∉ S := fun h ↦ hf (hsupp S hS h)
  have h7S : (7 : Fin 8) ∉ S := fun h ↦ by simpa using hex_sub hS h
  rw [hex_coeff_add, coeff_C_mul, coeff_C_mul, Multiaffine.prod_X_eq_monomial,
    Multiaffine.prod_X_eq_monomial, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]
  have c1 : ¬ insert e S = W := by
    rintro rfl
    exact hn (Or.inl ⟨mem_insert_self _ _, fun h ↦ by
      rcases mem_insert.mp h with h | h
      · exact he h.symm
      · exact h7S h⟩)
  have c2 : ¬ insert 7 S = W := by
    rintro rfl
    exact hn (Or.inr ⟨mem_insert_self _ _, fun h ↦ by
      rcases mem_insert.mp h with h | h
      · exact he h
      · exact heS h⟩)
  simp [c1, c2]

/-- A coefficient of the content factor lives on `U_e`. -/
private theorem hex_sub_of_coeff {U : Finset (Fin 8)} {F : MvPolynomial (Fin 8) K}
    (hFv : F.vars ⊆ U) {T : Finset (Fin 8)} (hT : F.coeff (Multiaffine.squarefreeExponent T) ≠ 0) :
    T ⊆ U := by
  intro k hk
  refine hFv ?_
  rw [mem_vars_iff_mem_support]
  refine ⟨_, mem_support_iff.mpr hT, ?_⟩
  rw [Finsupp.mem_support_iff, Multiaffine.squarefreeExponent_apply, if_pos hk]
  exact one_ne_zero

/-- A nonzero multi-affine polynomial has a nonzero squarefree coefficient. -/
private theorem hex_exists_coeff {F : MvPolynomial (Fin 8) K} (hF : PolyMA F) (h0 : F ≠ 0) :
    ∃ T : Finset (Fin 8), F.coeff (Multiaffine.squarefreeExponent T) ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h0 (hex_ext hF (fun v ↦ by simp) fun T ↦ by simp [hc T])

/-- **Odd-slot pulls that are edge quartics** (any field, `CubData f`, `gdet ι ≠ 0`,
`e' ∈ {4,5,6}`, support condition for `f'`): `excQ e f ι = κ · edgeCub e' p' f'` forces `e' = e`,
`ι` diagonal and `p' a = -d`. Project-local (Q18). -/
theorem excQ_eq_C_mul_edgeCub {e e' : Fin 8} {p' : K} {f f' : Finset (Fin 8) → K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hcd : CubData f)
    {ι : K × K × K × K} (hι : gdet ι ≠ 0) (he' : e' = 4 ∨ e' = 5 ∨ e' = 6)
    (hsupp' : ∀ S ∈ cubSets, e' ∈ S → f' S = 0) {κ : K}
    (h : excQ e f ι = C κ * edgeCub e' p' f') :
    e' = e ∧ ι.2.1 = 0 ∧ ι.2.2.1 = 0 ∧ p' * ι.1 = -ι.2.2.2 := by
  have he7 := hex_ne7 he
  have he7' := hex_ne7 he'
  have hF0 := facePull_excQ_ne_zero he hsupp hcd hι
  obtain ⟨hF, hFv⟩ := hex_kernel_polyMA_vars he (f := f) ι
  obtain ⟨T0, hT0⟩ := hex_exists_coeff hF hF0
  have hT0U := hex_sub_of_coeff hFv hT0
  have he0 : e ∉ T0 := fun h ↦ by simpa using hT0U h
  have h70 : (7 : Fin 8) ∉ T0 := fun h ↦ by simpa using hT0U h
  rw [excQ_eq he hsupp] at h
  -- coefficient comparison at `X' ∪ T0`
  have hcoef : ∀ X' : Finset (Fin 8), X' ⊆ {e, 7} →
      (C (-ι.2.2.1) * X e * X 7 + C (-ι.2.2.2) * X e + C ι.1 * X 7 + C ι.2.1 :
        MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent X') *
        (facePull ({e, 7}ᶜ : Finset (Fin 8)) (parMu (1, 0, 0, 1) ι) (cubPoly f)).coeff
          (Multiaffine.squarefreeExponent T0) =
      κ * (edgeCub e' p' f').coeff (Multiaffine.squarefreeExponent (X' ∪ T0)) := by
    intro X' hX'
    rw [← hex_coeff_kernel_mul he7 hF hFv _ _ _ _ hX' hT0U, h, coeff_C_mul]
  have hsupp2 : ∀ X' : Finset (Fin 8), X' ⊆ {e, 7} →
      (C (-ι.2.2.1) * X e * X 7 + C (-ι.2.2.2) * X e + C ι.1 * X 7 + C ι.2.1 :
        MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent X') ≠ 0 →
      (e' ∈ X' ∪ T0 ∧ (7 : Fin 8) ∉ X' ∪ T0) ∨ ((7 : Fin 8) ∈ X' ∪ T0 ∧ e' ∉ X' ∪ T0) := by
    intro X' hX' hne
    refine hex_edgeCub_supp he7' p' hsupp' fun h0 ↦ ?_
    have := hcoef X' hX'
    rw [h0, mul_zero] at this
    exact mul_ne_zero hne hT0 this
  obtain ⟨a, b, c, d⟩ := ι
  simp only [gdet] at hι
  simp only at hcoef hsupp2 ⊢
  have s1 : ({e} : Finset (Fin 8)) ⊆ {e, 7} := by simp
  have s7 : ({7} : Finset (Fin 8)) ⊆ {e, 7} := by simp
  -- `a ≠ 0` or `c ≠ 0` puts `e'` outside `T0`
  have hout : e' ∉ T0 := by
    by_cases ha : a = 0
    · have hc : c ≠ 0 := fun hc ↦ hι (by rw [ha, hc]; ring)
      rcases hsupp2 {e, 7} subset_rfl (by rw [hex_kc_e7 he7]; exact neg_ne_zero.mpr hc) with
        ⟨-, h7⟩ | ⟨-, h⟩
      · exact absurd (mem_union_left _ (by simp)) h7
      · exact fun h' ↦ h (mem_union_right _ h')
    · rcases hsupp2 {7} s7 (by rw [hex_kc_7 he7]; exact ha) with ⟨-, h7⟩ | ⟨-, h⟩
      · exact absurd (mem_union_left _ (by simp)) h7
      · exact fun h' ↦ h (mem_union_right _ h')
  have hb : b = 0 := by
    by_contra hb
    rcases hsupp2 ∅ (empty_subset _) (by rw [hex_kc_empty he7]; exact hb) with
      ⟨h, -⟩ | ⟨h, -⟩
    · rw [empty_union] at h; exact hout h
    · rw [empty_union] at h; exact h70 h
  have hd : d ≠ 0 := fun hd ↦ hι (by rw [hb, hd]; ring)
  have ha : a ≠ 0 := fun ha ↦ hι (by rw [hb, ha]; ring)
  have hee : e' = e := by
    rcases hsupp2 {e} s1 (by rw [hex_kc_e he7]; exact neg_ne_zero.mpr hd) with ⟨h, -⟩ | ⟨h, -⟩
    · rcases mem_union.mp h with h | h
      · exact mem_singleton.mp h
      · exact absurd h hout
    · rcases mem_union.mp h with h | h
      · exact absurd (mem_singleton.mp h).symm he7
      · exact absurd h h70
  subst hee
  have hc : c = 0 := by
    by_contra hc
    rcases hsupp2 {e', 7} subset_rfl (by rw [hex_kc_e7 he7]; exact neg_ne_zero.mpr hc) with
      ⟨-, h7⟩ | ⟨-, h⟩
    · exact h7 (mem_union_left _ (by simp))
    · exact h (mem_union_left _ (by simp))
  refine ⟨rfl, hb, hc, ?_⟩
  -- the `X₇` and `X_e` coefficients
  have c7 := hcoef {7} s7
  have ce := hcoef {e'} s1
  rw [hex_kc_7 he7] at c7
  rw [hex_kc_e he7] at ce
  have hne7 : (edgeCub e' p' f').coeff (Multiaffine.squarefreeExponent ({7} ∪ T0)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at c7; exact mul_ne_zero ha hT0 c7
  -- `T0` is a three-set
  have hT0c : T0 ∈ cubSets := by
    by_contra hT0c
    apply hne7
    rw [hex_edgeCub_expand p' hsupp', coeff_sum]
    refine sum_eq_zero fun S hS ↦ ?_
    rw [hex_coeff_add, coeff_C_mul, coeff_C_mul, Multiaffine.prod_X_eq_monomial,
      Multiaffine.prod_X_eq_monomial, coeff_monomial, coeff_monomial]
    simp only [Multiaffine.squarefreeExponent_injective.eq_iff]
    rw [← insert_eq]
    have c1 : ¬ insert e' S = insert 7 T0 := fun h' ↦ by
      have : e' ∈ (insert 7 T0 : Finset (Fin 8)) := h' ▸ mem_insert_self _ _
      rcases mem_insert.mp this with h | h
      · exact he7 h
      · exact hout h
    have c2 : ¬ insert 7 S = insert 7 T0 := fun h' ↦ by
      have h7S : (7 : Fin 8) ∉ S := fun h ↦ by simpa using hex_sub hS h
      apply hT0c
      have : T0 = S := by
        rw [← erase_insert h70, ← h', erase_insert h7S]
      exact this ▸ hS
    simp only [c1, c2, ite_false, mul_zero, add_zero]
  rw [← insert_eq] at c7 ce
  have e7 : (edgeCub e' p' f').coeff (Multiaffine.squarefreeExponent (insert 7 T0)) = f' T0 := by
    rw [insert_eq]; exact coeff_edgeCub_seven he7 p' hsupp' hT0c hout
  have ee : (edgeCub e' p' f').coeff (Multiaffine.squarefreeExponent (insert e' T0)) =
      p' * f' T0 := by
    rw [insert_eq]; exact coeff_edgeCub_edge he7 p' hsupp' hT0c hout
  rw [e7] at c7
  rw [ee] at ce
  have : (p' * a + d) * (facePull ({e', 7}ᶜ : Finset (Fin 8)) (parMu (1, 0, 0, 1) (a, b, c, d))
      (cubPoly f)).coeff (Multiaffine.squarefreeExponent T0) = 0 := by
    linear_combination p' * c7 - ce
  linear_combination (mul_eq_zero.mp this).resolve_right hT0

end Rigid

/-! ## Project-local Mathlib supplement — the twist-closed family -/

section Closed

private theorem hex_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hex_chiS_rho (S : Finset (Fin 8)) :
    (chiS (S.image (Symmetry.gen 2)) : K) = chiS S := by
  rw [chiS, prod_image (fun _ _ _ _ h ↦ (Symmetry.gen 2).injective h), chiS]
  exact prod_congr rfl fun k _ ↦ hex_chi_rho k

private theorem hex_o0_smul {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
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

private theorem hex_o0_negchi {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q f e' (-p') fun S ↦ -(chiS S * b S) := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩)⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inl ⟨rfl, neg_neg _, fun S hS ↦ ?_⟩⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f S) * hex_chiS_sq (K := K) S
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inl ⟨rfl, neg_neg _, fun S hS ↦ ?_⟩))⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f (S.image (Symmetry.gen 2))) * hex_chiS_sq (K := K) S

private theorem hex_o0_rho {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q f (Symmetry.gen 2 e') p' fun S ↦ b (S.image (Symmetry.gen 2)) := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ h1 _ (hex_image_mem hS)⟩))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hex_image_mem hS), hex_chiS_rho]⟩))⟩
  · exact ⟨t, ht, Or.inl ⟨hex_rho_rho e, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hex_image_mem hS), hex_image_image]⟩⟩
  · exact ⟨t, ht, Or.inr (Or.inl ⟨hex_rho_rho e, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (hex_image_mem hS), hex_chiS_rho, hex_image_image]⟩)⟩

private theorem hex_o0_refl (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) :
    ECOrbit0 e p f e p f :=
  ⟨1, one_ne_zero, Or.inl ⟨rfl, rfl, fun S _ ↦ by ring⟩⟩

private theorem hex_o0_congr_tgt {e e' : Fin 8} {q p' : K} {f b b' : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) (hb : ∀ S ∈ cubSets, b' S = b S) : ECOrbit0 e q f e' p' b' := by
  obtain ⟨t, ht, ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h2, h1⟩⟩ := h
  · exact ⟨t, ht, Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩⟩
  · exact ⟨t, ht, Or.inr (Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩)⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨h0, h2, fun S hS ↦ by rw [hb S hS, h1 S hS]⟩))⟩

/-- The data of an exceptional orbit member. -/
private theorem hex_member_data {e e₂ : Fin 8} {p : K} {f f₂ : Finset (Fin 8) → K}
    (hd : ECExc e p f) (hb : ECOrbit0 e p f e₂ (-1) f₂) :
    (e₂ = 4 ∨ e₂ = 5 ∨ e₂ = 6) ∧ (∀ S ∈ cubSets, e₂ ∈ S → f₂ S = 0) ∧ CubData f₂ ∧
      ∀ T ∈ (({e₂, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE f₂ T = 0 := by
  obtain ⟨he3, -, hsupp, hcd, hz⟩ := ecExc_of_ecOrbit0 hd hb
  rw [hex_hStrat_neg_one] at hz
  exact ⟨he3, hsupp, hcd, hz⟩

/-- **Admissible matrices are stable under conjugation** (any field, `gdet g ≠ 0`).
Project-local (Q18). -/
theorem excMat_conj {ι g : K × K × K × K} (hι : ExcMat ι) (hg : gdet g ≠ 0) :
    ExcMat (gmul (gadj g) (gmul ι g)) := by
  obtain ⟨hι0, hι⟩ := hι
  have hdet : gdet (gmul (gadj g) (gmul ι g)) = gdet g ^ 2 * gdet ι := by
    rw [gdet_gmul, gdet_gmul, gdet_gadj]; ring
  refine ⟨by rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hg) hι0, ?_⟩
  obtain ⟨a, b, c, d⟩ := ι
  obtain ⟨α, β, γ, δ⟩ := g
  rcases hι with ⟨hb, hc, had⟩ | ⟨htr, s, hs⟩
  · simp only at hb hc had
    subst hb hc had
    left
    simp only [gmul, gadj]
    refine ⟨by ring, by ring, by ring⟩
  · right
    simp only at htr
    refine ⟨?_, gdet (α, β, γ, δ) * s, ?_⟩
    · simp only [gmul, gadj]
      linear_combination (α * δ - β * γ) * htr
    · rw [hdet]
      rcases hs with hs | hs
      · left; rw [hs]; ring
      · right; rw [hs]; ring

/-- **Admissible diagonal or anti-diagonal matrices times `ν`** (any field). Project-local
(Q18). -/
theorem excMat_mul_nu {ι : K × K × K × K} (hι : ExcMat ι)
    (hda : (ι.2.1 = 0 ∧ ι.2.2.1 = 0) ∨ (ι.1 = 0 ∧ ι.2.2.2 = 0)) :
    ExcMat (gmul ι (-1, 0, 0, 1)) := by
  obtain ⟨a, b, c, d⟩ := ι
  obtain ⟨hι0, hι⟩ := hι
  simp only [ExcMat, gmul, gdet] at hι0 hι hda ⊢
  refine ⟨fun h ↦ hι0 (by linear_combination -h), ?_⟩
  rcases hι with ⟨hb, hc, had⟩ | ⟨htr, s, hs⟩
  · subst hb hc had
    right
    exact ⟨by ring, a, Or.inr (by ring)⟩
  · rcases hda with ⟨hb, hc⟩ | ⟨ha, hd⟩
    · subst hb hc
      left
      refine ⟨by ring, by ring, by linear_combination -htr⟩
    · subst ha hd
      right
      refine ⟨by ring, s, ?_⟩
      rcases hs with hs | hs
      · right; linear_combination -hs
      · left; linear_combination -hs

/-- **Members of the exceptional family are multi-affine**. Project-local (Q18). -/
theorem polyMA_of_excFamily {e : Fin 8} {p : K} {f : Finset (Fin 8) → K} (_hd : ECExc e p f) :
    ∀ R, excFamily e p f R → PolyMA R := by
  rintro R ⟨e', f', ι, -, -, rfl⟩
  exact polyMA_cubePull _ _

private theorem hex_excMat_one : ExcMat ((1 : K), (0 : K), (0 : K), (1 : K)) :=
  ⟨by simp [gdet], Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- **The edge quartic is a member** (characteristic zero, `ECExc e p f`). Project-local (Q18). -/
theorem edgeCub_mem_excFamily [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECExc e p f) : excFamily e p f (edgeCub e p f) := by
  obtain ⟨he3, hp2, hsupp, -, -⟩ := hd
  rcases hex_p_cases hp2 with rfl | rfl
  · have hb : ECOrbit0 e 1 f e (-1) fun S ↦ -(chiS S * f S) :=
      ⟨-1, by norm_num, Or.inr (Or.inl ⟨rfl, rfl, fun S _ ↦ by ring⟩)⟩
    have hsupp' : ∀ S ∈ cubSets, e ∈ S → -(chiS S * f S) = 0 := fun S hS h ↦ by
      rw [hsupp S hS h, mul_zero, neg_zero]
    refine ⟨e, _, (-1, 0, 0, 1), hb, ⟨by simp [gdet], Or.inr ⟨by ring, 1, Or.inr ?_⟩⟩, ?_⟩
    · simp [gdet]
    · rw [excQ_nu he3 hsupp' 1, one_pow, C_1, one_mul]
      congr 1
      funext S
      linear_combination (-f S) * hex_chiS_sq (K := K) S
  · refine ⟨e, f, (1, 0, 0, 1), hex_o0_refl e (-1) f, hex_excMat_one, ?_⟩
    rw [excQ_scalar he3 hsupp 1, one_pow, C_1, one_mul]

/-- The twist step for one member datum. -/
private theorem hex_twist_member [CharZero K] {e e₂ : Fin 8} {p : K}
    {f f₂ : Finset (Fin 8) → K} (hd : ECExc e p f) (hb : ECOrbit0 e p f e₂ (-1) f₂)
    {ι : K × K × K × K} (hιM : ExcMat ι) {κ : K} (hκ : κ ≠ 0) {g : K × K × K × K}
    (hg : gdet g ≠ 0) {P' : MvPolynomial (Fin 8) K}
    (hsign : SignHom (evalP (C κ * cubePull (excQ e₂ f₂ ι) (fun _ ↦ g))))
    (ht : evalP P' = twist checkerboard (evalP (C κ * cubePull (excQ e₂ f₂ ι) (fun _ ↦ g)))) :
    ∃ R', excFamily e p f R' ∧ ComOrbit R' P' := by
  obtain ⟨he3, hsupp, hcd, hV⟩ := hex_member_data hd hb
  rw [cubePull_excQ_const he3 hsupp hV ι hg] at hsign ht
  have hιM' := excMat_conj hιM hg
  generalize gmul (gadj g) (gmul ι g) = ι' at hsign ht hιM'
  have hda := signHom_excQ he3 hsupp hcd hιM'.1 hκ hsign
  refine ⟨excQ e₂ f₂ (gmul ι' (-1, 0, 0, 1)),
    ⟨e₂, f₂, _, hb, excMat_mul_nu hιM' hda, rfl⟩, ?_⟩
  have hCP : PolyMA (C κ * excQ e₂ f₂ ι') := by
    rw [excQ, ← cubePull_C_mul]; exact polyMA_cubePull _ _
  rw [twist_evalP_eq_evalP_cubePull hCP] at ht
  change evalP P' = evalP (cubePull _ checkerMu) at ht
  rw [cubePull_C_mul, cubePull_excQ_checkerMu he3 hsupp] at ht
  refine ⟨κ, hκ, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
  rw [Bool.cond_false, cubePull_id
    (show PolyMA (excQ e₂ f₂ (gmul ι' (-1, 0, 0, 1))) from polyMA_cubePull _ _)]
  exact MvPolynomial.funext fun x ↦ congrFun ht x

/-- **The exceptional family is twist-closed** (characteristic zero, `ECExc e p f`).
Project-local (Q18); one kind of the reducible quartic list, not O2-complete, not BHCC. -/
theorem twistClosed_excFamily [CharZero K] {e : Fin 8} {p : K} {f : Finset (Fin 8) → K}
    (hd : ECExc e p f) : TwistClosed (excFamily e p f) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨e₂, f₂, ι, hb, hιM, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨he3, hsupp, -, -⟩ := hex_member_data hd hb
  cases ε
  · exact hex_twist_member hd hb hιM hκ hg hsign ht
  · rw [Bool.cond_true, rename_excQ he3 hsupp] at hsign ht
    exact hex_twist_member hd (hex_o0_rho hb) hιM hκ hg hsign ht

end Closed

/-! ## Edge quartics with exceptional content modulo the declared relation -/

section Iff

private theorem hex_isHomogeneous_cubPoly (f : Finset (Fin 8) → K) :
    (cubPoly f).IsHomogeneous 3 := by
  refine IsHomogeneous.sum _ _ _ fun S hS ↦ ?_
  have h := IsHomogeneous.prod S (fun k ↦ (X k : MvPolynomial (Fin 8) K)) (fun _ ↦ 1)
    (fun k _ ↦ isHomogeneous_X K k)
  simp only [sum_const, smul_eq_mul, mul_one, hex_card hS] at h
  exact h.C_mul (f S)

private theorem hex_isHomogeneous_edgeCub (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) :
    (edgeCub e p f).IsHomogeneous 4 :=
  ((isHomogeneous_C_mul_X p e).add (isHomogeneous_X K 7)).mul (hex_isHomogeneous_cubPoly f)

private theorem hex_isHomogeneous_of_C_mul {P : MvPolynomial (Fin 8) K} {κ : K} (hκ : κ ≠ 0)
    {n : ℕ} (h : (C κ * P).IsHomogeneous n) : P.IsHomogeneous n := by
  have := h.C_mul κ⁻¹
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul] at this

/-- Recognition from `edgeCub e' p' f' = c · edgeCub e₂ p₂ f₂` inside the orbit. -/
private theorem hex_orbit_of_eq {e e' e₂ : Fin 8} {p p' p₂ : K}
    {f f' f₂ : Finset (Fin 8) → K} (hd : ECExc e p f) (he' : e' = 4 ∨ e' = 5 ∨ e' = 6)
    (hsupp' : ∀ S ∈ cubSets, e' ∈ S → f' S = 0) (hcd' : CubData f')
    (hb : ECOrbit0 e p f e₂ p₂ f₂) {c : K} (h : edgeCub e' p' f' = C c * edgeCub e₂ p₂ f₂) :
    ECOrbit0 e p f e' p' f' := by
  obtain ⟨he3, hp2, hsupp, hf, -⟩ := ecExc_of_ecOrbit0 hd hb
  have hp : p₂ ≠ 0 := by rintro rfl; norm_num at hp2
  obtain ⟨hc, rfl, rfl, hff⟩ := eq_of_edgeCub_eq_base he3 he' hp hsupp hsupp' hf hcd' h
  exact hex_o0_congr_tgt (hex_o0_smul hb hc) hff

/-- The class step for one member datum. -/
private theorem hex_iff_member [CharZero K] {e e' e₂ : Fin 8} {p p' : K}
    {f f' f₂ : Finset (Fin 8) → K} (hd : ECExc e p f) (he' : e' = 4 ∨ e' = 5 ∨ e' = 6)
    (hsupp' : ∀ S ∈ cubSets, e' ∈ S → f' S = 0) (hcd' : CubData f')
    (hb : ECOrbit0 e p f e₂ (-1) f₂) {ι : K × K × K × K} (hιM : ExcMat ι) {κ : K} (hκ : κ ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hE : edgeCub e' p' f' = C κ * cubePull (excQ e₂ f₂ ι) (fun _ ↦ g)) :
    ECOrbit0 e p f e' p' f' := by
  obtain ⟨he3, hsupp, hcd, hV⟩ := hex_member_data hd hb
  rw [cubePull_excQ_const he3 hsupp hV ι hg] at hE
  have hιM' := excMat_conj hιM hg
  generalize gmul (gadj g) (gmul ι g) = ι' at hE hιM'
  have hH : (excQ e₂ f₂ ι').IsHomogeneous 4 :=
    hex_isHomogeneous_of_C_mul hκ (hE ▸ hex_isHomogeneous_edgeCub e' p' f')
  obtain ⟨hb0, hc0⟩ := diag_of_isHomogeneous_excQ he3 hsupp hcd hιM'.1 hH
  obtain ⟨a, b, c, d⟩ := ι'
  simp only at hb0 hc0
  subst hb0 hc0
  obtain ⟨-, hM⟩ := hιM'
  rcases hM with ⟨-, -, had⟩ | ⟨htr, -⟩
  · simp only at had
    subst had
    rw [excQ_scalar he3 hsupp, ← mul_assoc, ← C_mul] at hE
    exact hex_orbit_of_eq hd he' hsupp' hcd' hb hE
  · simp only at htr
    have ha : a = -d := by linear_combination htr
    subst ha
    rw [excQ_nu he3 hsupp, ← mul_assoc, ← C_mul] at hE
    have hb' := hex_o0_negchi hb
    rw [neg_neg] at hb'
    exact hex_orbit_of_eq hd he' hsupp' hcd' hb' hE

/-- **Declared equivalence from exceptional data gives the orbit** (characteristic zero,
`ECExc e p f`; `e' ∈ {4,5,6}`, `p' ≠ 0`, support condition and nonzero content for `f'`; no witness
hypothesis). Project-local (Q18); one kind of the reducible quartic list, not O2-complete, not
BHCC. -/
theorem ecOrbit0_of_u0DeclEquiv_exc [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECExc e p f) (he' : e' = 4 ∨ e' = 5 ∨ e' = 6)
    (_hp' : p' ≠ 0) (hsupp' : ∀ S ∈ cubSets, e' ∈ S → f' S = 0) (hcd' : CubData f')
    (h : U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f'))) :
    ECOrbit0 e p f e' p' f' := by
  obtain ⟨R, ⟨e₂, f₂, ι, hb, hιM, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv
    (polyMA_of_excFamily hd) (twistClosed_excFamily hd) (edgeCub_mem_excFamily hd) h
  obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
  obtain ⟨he3, hsupp, -, -⟩ := hex_member_data hd hb
  cases ε
  · exact hex_iff_member hd he' hsupp' hcd' hb hιM hκ hg hE
  · rw [Bool.cond_true, rename_excQ he3 hsupp] at hE
    exact hex_iff_member hd he' hsupp' hcd' (hex_o0_rho hb) hιM hκ hg hE

/-- **Edge quartics with exceptional content modulo the declared relation** (characteristic zero,
`ECExc` on both sides, no witness hypothesis): declared-equivalent iff `ECOrbit0 e p f e' p' f'`
(scalar, checkerboard with `p ↦ -p`, reversal). Project-local; one kind of the reducible quartic
list (top-edge kernel × cubic content), not a classification of reducible forms, not
O2-complete, not a BHCC statement. -/
theorem u0DeclEquiv_edgeCub_exc_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECExc e p f) (hd' : ECExc e' p' f') :
    U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f')) ↔
      ECOrbit0 e p f e' p' f' := by
  obtain ⟨he3, -, hsupp, -⟩ := id hd
  obtain ⟨he3', hp2', hsupp', hcd', -⟩ := hd'
  have hp' : p' ≠ 0 := by rintro rfl; norm_num at hp2'
  exact ⟨ecOrbit0_of_u0DeclEquiv_exc hd he3' hp' hsupp' hcd', u0DeclEquiv_of_ecOrbit0 he3 hsupp⟩

/-- **Exceptional and stratum data are never declared-equivalent** (characteristic zero).
Project-local (Q18). -/
theorem not_u0DeclEquiv_edgeCub_exc_strat [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECExc e p f) (hs : ECStrat e' p' f') :
    ¬ U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f')) := by
  intro h
  obtain ⟨he3', hp2', hsupp', hcd', -, hns⟩ := hs
  have hp' : p' ≠ 0 := by rintro rfl; norm_num at hp2'
  exact hns (ecExc_of_ecOrbit0 hd
    (ecOrbit0_of_u0DeclEquiv_exc hd he3' hp' hsupp' hcd' h)).2.2.2.2

/-- **Off-stratum and exceptional data are never declared-equivalent** (characteristic zero).
Project-local (Q18). -/
theorem not_u0DeclEquiv_edgeCub_exc_of_ecData [CharZero K] {e e' : Fin 8} {p p' : K}
    {f f' : Finset (Fin 8) → K} (hd : ECData e p f) (hx : ECExc e' p' f') :
    ¬ U0DeclEquiv (evalP (edgeCub e p f)) (evalP (edgeCub e' p' f')) := by
  intro h
  obtain ⟨he3, hp, hsupp, hcd, hns⟩ := hd
  have hx2 := ecExc_of_ecOrbit0 hx
    (ecOrbit0_of_u0DeclEquiv_exc hx he3 hp hsupp hcd (Relation.EqvGen.symm _ _ h))
  exact hns ⟨hx2.2.1, edgePal_of_ecExc hx2⟩

end Iff

/-! ## Odd inversions with non-square parameter -/

section OddQ

/-- Odd-slot pulls compose with parity-constant pulls. -/
private theorem hex_excQ_parMu {e : Fin 8} {f : Finset (Fin 8) → K} (he : e = 4 ∨ e = 5 ∨ e = 6)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (ι μ : K × K × K × K) :
    cubePull (excQ e f ι) (parMu (1, 0, 0, 1) μ) = excQ e f (gmul ι μ) := by
  rw [excQ, cubePull_cubePull (polyMA_edgeCub (hex_ne7 he) (-1) hsupp), excQ]
  congr 1
  have h1 : gmul ((1 : K), (0 : K), (0 : K), (1 : K)) (1, 0, 0, 1) = (1, 0, 0, 1) := by
    simp [gmul]
  funext k
  fin_cases k <;> first | exact h1 | rfl

/-- **Odd inversions with a parameter that is not `± a square` are not in the class**
(characteristic zero, `ECExc e (-1) f`, `c ≠ 0`, `c ≠ ± s²` for all `s`). Project-local (Q18). -/
theorem not_u0DeclEquiv_oddQ_exc [CharZero K] {e : Fin 8} {f : Finset (Fin 8) → K}
    (hd : ECExc e (-1) f) {c : K} (hc : c ≠ 0) (hns : ∀ s : K, c ≠ s ^ 2 ∧ c ≠ -s ^ 2) :
    ¬ U0DeclEquiv (evalP (edgeCub e (-1) f)) (evalP (oddQ e (-1) f c)) := by
  intro h
  obtain ⟨he3, -, hsupp, hcd, -⟩ := id hd
  obtain ⟨R, ⟨e₂, f₂, ι, hb, hιM, rfl⟩, hcR⟩ := comOrbitSet_of_u0DeclEquiv
    (polyMA_of_excFamily hd) (twistClosed_excFamily hd) (edgeCub_mem_excFamily hd) h
  obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hcR
  -- reduce to an odd-slot pull of an orbit datum
  have key : ∀ {e₃ : Fin 8} {f₃ : Finset (Fin 8) → K}, ECOrbit0 e (-1) f e₃ (-1) f₃ →
      oddQ e (-1) f c = C κ * cubePull (excQ e₃ f₃ ι) (fun _ ↦ g) → False := by
    intro e₃ f₃ hb₃ hE₃
    obtain ⟨he₃, hsupp₃, hcd₃, hV₃⟩ := hex_member_data hd hb₃
    rw [cubePull_excQ_const he₃ hsupp₃ hV₃ ι hg] at hE₃
    have hιM' := excMat_conj hιM hg
    generalize gmul (gadj g) (gmul ι g) = ι' at hE₃ hιM'
    have hq : oddQ e (-1) f c = excQ e f (0, c, 1, 0) := rfl
    have h1 := congrArg (fun P ↦ cubePull P (parMu (1, 0, 0, 1) (gadj ι'))) hE₃
    rw [hq, hex_excQ_parMu he3 hsupp, cubePull_C_mul, hex_excQ_parMu he₃ hsupp₃, gmul_gadj,
      excQ_scalar he₃ hsupp₃, ← mul_assoc, ← C_mul] at h1
    have hdet : gdet (gmul (0, c, 1, 0) (gadj ι')) ≠ 0 := by
      rw [gdet_gmul, gdet_gadj]
      exact mul_ne_zero (by simp [gdet, hc]) hιM'.1
    obtain ⟨-, hk1, hk2, hk3⟩ := excQ_eq_C_mul_edgeCub he3 hsupp hcd hdet he₃ hsupp₃ h1
    obtain ⟨a, b, c', d⟩ := ι'
    simp only [gmul, gadj] at hk1 hk2 hk3
    have ha : a = 0 := by
      have : c * a = 0 := by linear_combination hk1
      exact (mul_eq_zero.mp this).resolve_left hc
    have hd0 : d = 0 := by linear_combination hk2
    have hbc : b = c * c' := by linear_combination -hk3
    subst ha hd0 hbc
    obtain ⟨hdet', hM⟩ := hιM'
    simp only [gdet] at hdet' hM
    have hc' : c' ≠ 0 := fun h0 ↦ hdet' (by rw [h0]; ring)
    rcases hM with ⟨h0, -, -⟩ | ⟨-, s, hs | hs⟩
    · exact hdet' (by rw [h0]; ring)
    · apply (hns (s / c')).2
      field_simp
      linear_combination -hs
    · apply (hns (s / c')).1
      field_simp
      linear_combination -hs
  cases ε
  · exact key hb hE
  · rw [Bool.cond_true, rename_excQ (hex_member_data hd hb).1 (hex_member_data hd hb).2.1] at hE
    exact key (hex_o0_rho hb) hE

end OddQ

end

end IntegrableSystems.CubeType.HomRedEdgeCubExc
