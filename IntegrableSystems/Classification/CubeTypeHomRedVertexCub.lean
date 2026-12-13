module

public import IntegrableSystems.Classification.CubeTypeHomRedQuadPull

/-!
# Cubic content rigidity: the vertex kernel with cubic content

Blueprint chapter `Classification_CubeTypeHomRedVertexCub` (queue Q18, O2-E (b2)).

Scope: one kind of the reducible quartic list (vertex kernel `X₇` × a nonzero cubic form in the
slots `0, …, 6`, squarefree monomials `X_S`, `S ⊆ U₇`, `|S| = 3`), characteristic zero for the
rigidity statements; classes are coefficient vectors (on the three-sets) up to scalar, the
checkerboard `χ` and the reversal `ρ`. Not a classification of reducible forms, not O2-complete,
not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedVertexCub

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — cubic content -/

section Defs

/-- **The three-element subsets of `U₇ = univ \ {7}`**. Project-local (Q18 reducible list). -/
def cubSets : Finset (Finset (Fin 8)) := ({7}ᶜ : Finset (Fin 8)).powersetCard 3

/-- **The cubic form** `∑_{S ∈ 𝒯₃} f_S X_S`. Project-local (Q18 reducible list). -/
def cubPoly (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  ∑ S ∈ cubSets, C (f S) * ∏ s ∈ S, X s

/-- **Cubic data**: some coefficient on a three-set is nonzero. Project-local. -/
def CubData (f : Finset (Fin 8) → K) : Prop := ∃ S ∈ cubSets, f S ≠ 0

/-- **The vertex quartic with cubic content** `X₇ · cubPoly f`. Project-local. -/
def vertexCub (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K := X 7 * cubPoly f

/-- **The anti-diagonal shape** `∑_{S ∈ 𝒯₃} f_S X_{U₇ \ S}`. Project-local. -/
def antiCub (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  ∑ S ∈ cubSets, C (f S) * ∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ S, X u

/-- **The checkerboard character of a set** `χ(S) = ∏_{s ∈ S} χ_s`. Project-local. -/
def chiS (S : Finset (Fin 8)) : K := ∏ s ∈ S, checkerboard s

/-- **The four-element orbit** of cubic data (on the three-sets): a nonzero scalar times `f`,
`χ · f`, `f ∘ ρ` or `χ · f ∘ ρ`. Project-local. -/
def VCOrbit (f f' : Finset (Fin 8) → K) : Prop :=
  ∃ t : K, t ≠ 0 ∧ ((∀ S ∈ cubSets, f' S = t * f S) ∨
    (∀ S ∈ cubSets, f' S = t * (chiS S * f S)) ∨
    (∀ S ∈ cubSets, f' S = t * f (S.image (Symmetry.gen 2))) ∨
    (∀ S ∈ cubSets, f' S = t * (chiS S * f (S.image (Symmetry.gen 2)))))

/-- **The vertex family with cubic content**. Project-local. -/
def vcFamily (f : Finset (Fin 8) → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ f', VCOrbit f f' ∧ R = vertexCub f'

end Defs

section Basic

private theorem hvc_sub {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S ⊆ {7}ᶜ :=
  (mem_powersetCard.mp hS).1

private theorem hvc_card {S : Finset (Fin 8)} (hS : S ∈ cubSets) : S.card = 3 :=
  (mem_powersetCard.mp hS).2

private theorem hvc_cubPoly_monomial (f : Finset (Fin 8) → K) :
    cubPoly f = ∑ S ∈ cubSets, monomial (Multiaffine.squarefreeExponent S) (f S) := by
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

/-- **The squarefree coefficients of `cubPoly f`**: `f_W` on three-sets `W ⊆ U₇`, zero otherwise.
Any field. Project-local. -/
theorem coeff_cubPoly (f : Finset (Fin 8) → K) (W : Finset (Fin 8)) :
    (cubPoly f).coeff (Multiaffine.squarefreeExponent W) = if W ∈ cubSets then f W else 0 := by
  rw [hvc_cubPoly_monomial, coeff_sum]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  rw [sum_ite_eq']

private theorem hvc_polyMA_add {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P + Q) := fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP v) (hQ v))

private theorem hvc_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hvc_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hvc_polyMA_cubPoly (f : Finset (Fin 8) → K) : PolyMA (cubPoly f) := by
  refine hvc_polyMA_sum _ _ fun S _ ↦ ?_
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) S
  rw [IntegrableSystems.CubeType.HomRedDecl.mono] at this
  exact hvc_polyMA_C_mul this _

/-- **Variables of `cubPoly f`** lie in `U₇`. Any field. Project-local. -/
theorem vars_cubPoly_subset (f : Finset (Fin 8) → K) : (cubPoly f).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S hS ↦ ?_)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (hvc_sub hS hs)

private theorem hvc_X7_polyMA : PolyMA (X 7 : MvPolynomial (Fin 8) K) := by
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {7}
  rwa [IntegrableSystems.CubeType.HomRedDecl.mono, prod_singleton] at this

/-- **Vertex quartics with cubic content are multi-affine**. Any field. Project-local. -/
theorem polyMA_vertexCub (f : Finset (Fin 8) → K) : PolyMA (vertexCub f) :=
  polyMA_mul_of_disjoint hvc_X7_polyMA (hvc_polyMA_cubPoly f) (by rw [vars_X])
    (vars_cubPoly_subset f) disjoint_compl_right

/-- `vertexCub f` only sees the values of `f` on the three-sets. -/
private theorem hvc_vertexCub_congr {f f' : Finset (Fin 8) → K}
    (h : ∀ S ∈ cubSets, f' S = f S) : vertexCub f' = vertexCub f := by
  unfold vertexCub cubPoly
  exact congrArg (X 7 * ·) (sum_congr rfl fun S hS ↦ by rw [h S hS])

private theorem hvc_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hvc_rho_injOn (S : Finset (Fin 8)) :
    Set.InjOn (Symmetry.gen 2 : Fin 8 → Fin 8) S :=
  fun _ _ _ _ h ↦ (Symmetry.gen 2).injective h

private theorem hvc_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  exact image_congr fun k _ ↦ hvc_rho_rho k

private theorem hvc_image_mem {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    S.image (Symmetry.gen 2) ∈ cubSets := by
  rw [cubSets, mem_powersetCard] at hS ⊢
  refine ⟨?_, by rw [card_image_of_injective _ (Symmetry.gen 2).injective, hS.2]⟩
  intro k hk
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hk
  have := hS.1 hs
  simp only [mem_compl, mem_singleton] at this ⊢
  intro h; apply this; rw [← hvc_rho_rho s, h]; rfl

/-- **Renaming the cubic form by the reversal**: `rename ρ (cubPoly f) = cubPoly (f ∘ ρ)`.
Any field. Project-local. -/
theorem rename_cubPoly (f : Finset (Fin 8) → K) :
    rename (Symmetry.gen 2) (cubPoly f) = cubPoly fun S ↦ f (S.image (Symmetry.gen 2)) := by
  simp only [cubPoly, map_sum, map_mul, rename_C, map_prod, rename_X]
  refine sum_nbij' (fun S ↦ S.image (Symmetry.gen 2)) (fun S ↦ S.image (Symmetry.gen 2))
    (fun S hS ↦ hvc_image_mem hS) (fun S hS ↦ hvc_image_mem hS)
    (fun S _ ↦ hvc_image_image S) (fun S _ ↦ hvc_image_image S) ?_
  intro S _
  rw [hvc_image_image, prod_image (hvc_rho_injOn S)]

/-- **Renaming a vertex quartic by the reversal**. Any field. Project-local. -/
theorem rename_vertexCub (f : Finset (Fin 8) → K) :
    rename (Symmetry.gen 2) (vertexCub f) =
      vertexCub fun S ↦ f (S.image (Symmetry.gen 2)) := by
  rw [vertexCub, map_mul, rename_X, rename_cubPoly, vertexCub]
  rfl

/-- **Vertex quartics are sign-homogeneous** (`ε = 1`; homogeneous of degree four).
Project-local. -/
theorem signHom_vertexCub (f : Finset (Fin 8) → K) : SignHom (evalP (vertexCub f)) := by
  refine ⟨1, fun x ↦ ?_⟩
  simp only [evalP, vertexCub, cubPoly, map_mul, map_sum, eval_X, mul_sum, eval_C, map_prod]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_neg, hvc_card hS]
  ring

private theorem hvc_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hvc_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

private theorem hvc_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hvc_chi_seven : (checkerboard 7 : K) = -1 := by simp [checkerboard]

private theorem hvc_chiS_sq (S : Finset (Fin 8)) : (chiS S : K) * chiS S = 1 := by
  rw [chiS, ← prod_mul_distrib]
  exact prod_eq_one fun k _ ↦ hvc_chi_sq k

private theorem hvc_chiS_ne_zero (S : Finset (Fin 8)) : (chiS S : K) ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ ↦ hvc_chi_ne_zero k

private theorem hvc_chiS_rho (S : Finset (Fin 8)) :
    (chiS (S.image (Symmetry.gen 2)) : K) = chiS S := by
  rw [chiS, prod_image (hvc_rho_injOn S), chiS]
  exact prod_congr rfl fun k _ ↦ hvc_chi_rho k

/-- **The checkerboard twist of a vertex quartic**: `twist χ (X₇ C_f) = X₇ C_{f^{-χ}}`,
`f^{-χ}_S = -χ(S) f_S`. Any field. Project-local. -/
theorem twist_vertexCub (f : Finset (Fin 8) → K) :
    twist checkerboard (evalP (vertexCub f)) =
      evalP (vertexCub fun S ↦ -(chiS S * f S)) := by
  funext x
  simp only [twist, evalP, vertexCub, cubPoly, map_mul, map_sum, eval_X, mul_sum, eval_C,
    map_prod, hvc_chi_seven, chiS]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prod_mul_distrib]
  ring

private theorem hvc_prod_U7_chi : ∏ u ∈ ({7}ᶜ : Finset (Fin 8)), (checkerboard u : K) = -1 := by
  have h := prod_compl_mul_prod ({7} : Finset (Fin 8)) (fun t ↦ (checkerboard t : K))
  rw [prod_singleton, Fin.prod_univ_eight] at h
  simp only [checkerboard] at h ⊢
  norm_num at h
  linear_combination -h

/-- `∏_{u ∈ U₇ \ S} χ_u = -χ(S)` for `S ⊆ U₇`. -/
private theorem hvc_prod_sdiff_chi {S : Finset (Fin 8)} (hS : S ⊆ {7}ᶜ) :
    ∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (checkerboard u : K) = -chiS S := by
  have h2 : (∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (checkerboard u : K)) * chiS S = -1 := by
    rw [chiS, prod_sdiff hS, hvc_prod_U7_chi]
  linear_combination (chiS S : K) * h2 -
    (∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (checkerboard u : K)) * hvc_chiS_sq (K := K) S

/-- **The checkerboard twist of the anti-diagonal shape**: `twist χ (antiCub f) = antiCub f^{-χ}`.
Any field. Project-local. -/
theorem twist_antiCub (f : Finset (Fin 8) → K) :
    twist checkerboard (evalP (antiCub f)) =
      evalP (antiCub fun S ↦ -(chiS S * f S)) := by
  funext x
  simp only [twist, evalP, antiCub, map_sum, map_mul, eval_C, map_prod, eval_X]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_mul_distrib, hvc_prod_sdiff_chi (hvc_sub hS)]
  ring

/-- **`VCOrbit` preserves `CubData`**. Any field. Project-local. -/
theorem cubData_of_vcOrbit {f f' : Finset (Fin 8) → K} (hf : CubData f) (h : VCOrbit f f') :
    CubData f' := by
  obtain ⟨S, hS, hfS⟩ := hf
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨S, hS, by rw [h1 S hS]; exact mul_ne_zero ht hfS⟩
  · exact ⟨S, hS, by rw [h1 S hS]; exact mul_ne_zero ht (mul_ne_zero (hvc_chiS_ne_zero S) hfS)⟩
  · refine ⟨S.image (Symmetry.gen 2), hvc_image_mem hS, ?_⟩
    rw [h1 _ (hvc_image_mem hS), hvc_image_image]
    exact mul_ne_zero ht hfS
  · refine ⟨S.image (Symmetry.gen 2), hvc_image_mem hS, ?_⟩
    rw [h1 _ (hvc_image_mem hS), hvc_image_image, hvc_chiS_rho]
    exact mul_ne_zero ht (mul_ne_zero (hvc_chiS_ne_zero S) hfS)

end Basic

/-! ## Project-local Mathlib supplement — the signed certificate -/

section Cert

/-- **The reduced coefficient** `E_W = ∑_{S ∈ 𝒯₃, S ⊆ W} f_S`. Project-local. -/
def cubE (f : Finset (Fin 8) → K) (W : Finset (Fin 8)) : K :=
  ∑ S ∈ cubSets.filter (· ⊆ W), f S

/-- **The certificate weights** `λ = (-3, 1, -1, 3)`, indexed by `|W ∩ S₀| ∈ {0, 1, 2, 3}`.
Project-local (Q18 cubic content rigidity). -/
def cubLam : ℕ → K
  | 0 => -3
  | 1 => 1
  | 2 => -1
  | _ => 3

private theorem hvc_lam0 : (cubLam 0 : K) = -3 := rfl
private theorem hvc_lam1 : (cubLam 1 : K) = 1 := rfl
private theorem hvc_lam2 : (cubLam 2 : K) = -1 := rfl
private theorem hvc_lam3 : (cubLam 3 : K) = 3 := rfl
private theorem hvc_lam4 : (cubLam 4 : K) = 3 := rfl

private theorem hvc_card_seven : ({7}ᶜ : Finset (Fin 8)).card = 7 := by decide

/-- The four-sets of `U₇` containing a three-set `S` are the `insert w S`, `w ∈ U₇ \ S`. -/
private theorem hvc_supsets {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    (({7}ᶜ : Finset (Fin 8)).powersetCard 4).filter (S ⊆ ·) =
      (({7}ᶜ : Finset (Fin 8)) \ S).image (fun w ↦ insert w S) := by
  ext W
  simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
  constructor
  · rintro ⟨⟨hWU, hW4⟩, hSW⟩
    have hc : (W \ S).card = 1 := by rw [card_sdiff_of_subset hSW, hW4, hvc_card hS]
    obtain ⟨w, hw⟩ := card_eq_one.mp hc
    have hwW : w ∈ W \ S := hw ▸ mem_singleton_self w
    refine ⟨w, ⟨hWU (mem_sdiff.mp hwW).1, (mem_sdiff.mp hwW).2⟩, ?_⟩
    rw [insert_eq, ← hw, union_comm, union_sdiff_of_subset hSW]
  · rintro ⟨w, ⟨hwU, hwS⟩, rfl⟩
    exact ⟨⟨insert_subset hwU (hvc_sub hS), by rw [card_insert_of_notMem hwS, hvc_card hS]⟩,
      subset_insert w S⟩

/-- The column sums of the certificate: `∑_{W ⊇ S} λ_{|W ∩ S₀|} = 12 [S = S₀]`. -/
private theorem hvc_count {S S₀ : Finset (Fin 8)} (hS : S ∈ cubSets) (hS₀ : S₀ ∈ cubSets) :
    ∑ W ∈ (({7}ᶜ : Finset (Fin 8)).powersetCard 4).filter (S ⊆ ·),
      (cubLam (W ∩ S₀).card : K) = if S = S₀ then 12 else 0 := by
  have hinj : Set.InjOn (fun w ↦ insert w S) ↑(({7}ᶜ : Finset (Fin 8)) \ S) := by
    intro w hw w' _ h
    have hwS : w ∉ S := (mem_sdiff.mp (mem_coe.mp hw)).2
    have hm : w ∈ insert w' S := by
      simp only at h; rw [← h]; exact mem_insert_self w S
    rcases mem_insert.mp hm with h' | h'
    · exact h'
    · exact absurd h' hwS
  rw [hvc_supsets hS, sum_image hinj]
  have e : ∀ w ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (cubLam (insert w S ∩ S₀).card : K) =
      if w ∈ S₀ then cubLam ((S ∩ S₀).card + 1) else cubLam (S ∩ S₀).card := by
    intro w hw
    have hwS : w ∉ S := (mem_sdiff.mp hw).2
    split_ifs with h
    · rw [insert_inter_of_mem h, card_insert_of_notMem (fun h' ↦ hwS (mem_inter.mp h').1)]
    · rw [insert_inter_of_notMem h]
  rw [sum_congr rfl e, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  set A := (({7}ᶜ : Finset (Fin 8)) \ S).filter (fun k ↦ k ∈ S₀) with hAdef
  set B := (({7}ᶜ : Finset (Fin 8)) \ S).filter (fun k ↦ ¬ k ∈ S₀) with hBdef
  have hAS : A = S₀ \ S := by
    ext k; simp only [hAdef, mem_filter, mem_sdiff]; constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨hvc_sub hS₀ h', h⟩, h'⟩
  have hA : A.card + (S₀ ∩ S).card = 3 := by
    rw [hAS, card_sdiff_add_card_inter, hvc_card hS₀]
  have h4 : (({7}ᶜ : Finset (Fin 8)) \ S).card = 4 := by
    rw [card_sdiff_of_subset (hvc_sub hS), hvc_card hS, hvc_card_seven]
  have hAB : A.card + B.card = 4 := by
    rw [hAdef, hBdef, card_filter_add_card_filter_not, h4]
  have hj : (S ∩ S₀).card = (S₀ ∩ S).card := by rw [inter_comm]
  have hj3 : (S₀ ∩ S).card ≤ 3 := hvc_card hS₀ ▸ card_le_card inter_subset_left
  rw [hj]
  obtain ⟨j, hjdef⟩ : ∃ j, (S₀ ∩ S).card = j := ⟨_, rfl⟩
  rw [hjdef] at hA hj3 ⊢
  have hAc : A.card = 3 - j := by omega
  have hBc : B.card = 1 + j := by omega
  rw [hAc, hBc]
  by_cases hj3' : j = 3
  · subst hj3'
    have e1 : S₀ ∩ S = S₀ :=
      eq_of_subset_of_card_le inter_subset_left (by rw [hjdef, hvc_card hS₀])
    have e2 : S₀ ∩ S = S :=
      eq_of_subset_of_card_le inter_subset_right (by rw [hjdef, hvc_card hS])
    rw [if_pos (e2.symm.trans e1)]
    norm_num [hvc_lam3, hvc_lam4]
  · have hne : S ≠ S₀ := by
      rintro rfl
      rw [inter_self, hvc_card hS] at hjdef
      exact hj3' hjdef.symm
    rw [if_neg hne]
    have hj2 : j ≤ 2 := by omega
    interval_cases j <;> norm_num [hvc_lam0, hvc_lam1, hvc_lam2, hvc_lam3]

/-- **The signed certificate**: for every three-set `S₀ ⊆ U₇`,
`12 f_{S₀} = ∑_{W ∈ 𝒯₄} λ_{|W ∩ S₀|} E_W` with `λ = (-3, 1, -1, 3)`. A linear identity; any
field. Project-local (Q18 cubic content rigidity). -/
theorem cub_certificate (f : Finset (Fin 8) → K) {S₀ : Finset (Fin 8)} (hS₀ : S₀ ∈ cubSets) :
    12 * f S₀ = ∑ W ∈ ({7}ᶜ : Finset (Fin 8)).powersetCard 4,
      cubLam (W ∩ S₀).card * cubE f W := by
  simp only [cubE, mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm]
  have e : ∀ S ∈ cubSets, (∑ W ∈ ({7}ᶜ : Finset (Fin 8)).powersetCard 4,
      if S ⊆ W then cubLam (W ∩ S₀).card * f S else 0) = (if S = S₀ then 12 else 0) * f S := by
    intro S hS
    rw [← hvc_count hS hS₀, sum_mul, sum_filter]
  rw [sum_congr rfl e]
  simp only [ite_mul, zero_mul, sum_ite_eq', hS₀, ite_true]

/-- **`E` at a three-set is the coefficient**. Any field. Project-local. -/
theorem cubE_of_mem (f : Finset (Fin 8) → K) {S₀ : Finset (Fin 8)} (hS₀ : S₀ ∈ cubSets) :
    cubE f S₀ = f S₀ := by
  have e : cubSets.filter (· ⊆ S₀) = {S₀} := by
    ext S
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hS, hSS⟩
      exact eq_of_subset_of_card_le hSS (by rw [hvc_card hS, hvc_card hS₀])
    · rintro rfl; exact ⟨hS₀, subset_rfl⟩
  rw [cubE, e, sum_singleton]

/-- **The certificate kills `f`**: over characteristic zero, if `E_W = 0` on all four-sets of
`U₇`, then `f` vanishes on all three-sets. Project-local. -/
theorem eq_zero_of_cubE_eq_zero [CharZero K] {f : Finset (Fin 8) → K}
    (h : ∀ W ∈ ({7}ᶜ : Finset (Fin 8)).powersetCard 4, cubE f W = 0) :
    ∀ S ∈ cubSets, f S = 0 := by
  intro S hS
  have e := cub_certificate f hS
  rw [sum_eq_zero fun W hW ↦ by rw [h W hW, mul_zero]] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

end Cert

/-! ## Project-local Mathlib supplement — face pullbacks of cubic forms -/

section Coeff

private theorem hvc_facePull_sum {ι : Type*} (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K) :
    facePull U μ (∑ i ∈ I, F i) = ∑ i ∈ I, facePull U μ (F i) := by
  simp only [facePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem hvc_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

/-- **Face pullback of the cubic form** on `U₇` by a common datum:
`∑_{S ∈ 𝒯₃} f_S ∏_{S} (αX+β) ∏_{U₇ \ S} (γX+δ)`. Any field. Project-local. -/
theorem facePull_cubPoly (f : Finset (Fin 8) → K) (α β γ δ : K) :
    facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f) =
      ∑ S ∈ cubSets, C (f S) * (∏ k ∈ S, (C α * X k + C β)) *
        ∏ k ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (C γ * X k + C δ) := by
  rw [hvc_cubPoly_monomial, hvc_facePull_sum]
  exact sum_congr rfl fun S hS ↦ hvc_facePull_monomial (hvc_sub hS) _ _

/-- Squarefree coefficients of a product of affine factors in distinct variables. -/
private theorem hvc_coeff_prod_affine (T W : Finset (Fin 8)) (p r : Fin 8 → K) :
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
private theorem hvc_prod_split {M : Type*} [CommMonoid M] {U W : Finset (Fin 8)} (hW : W ⊆ U)
    (p r : Fin 8 → M) :
    (∏ k ∈ W, p k) * ∏ k ∈ U \ W, r k = ∏ k ∈ U, (if k ∈ W then p k else r k) := by
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hW, filter_not, filter_mem_eq_inter,
    inter_eq_right.mpr hW]

/-- The coefficient weight of slot `k` in the summand of `S` at the support `W`. -/
private def hvcM (α β γ δ : K) (W S : Finset (Fin 8)) (k : Fin 8) : K :=
  if k ∈ W then (if k ∈ S then α else γ) else (if k ∈ S then β else δ)

private theorem hvc_coeff_facePull_raw (f : Finset (Fin 8) → K) (α β γ δ : K)
    {W : Finset (Fin 8)} (hW : W ⊆ {7}ᶜ) :
    (facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f)).coeff (Multiaffine.squarefreeExponent W) =
      ∑ S ∈ cubSets, f S * ∏ k ∈ ({7}ᶜ : Finset (Fin 8)), hvcM α β γ δ W S k := by
  rw [facePull_cubPoly, coeff_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hprod : (∏ k ∈ S, (C α * X k + C β)) *
      ∏ k ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (C γ * X k + C δ) =
      ∏ k ∈ ({7}ᶜ : Finset (Fin 8)), (C (if k ∈ S then α else γ) * X k +
        C (if k ∈ S then β else δ) : MvPolynomial (Fin 8) K) := by
    rw [hvc_prod_split (hvc_sub hS)]
    exact prod_congr rfl fun k _ ↦ by split_ifs <;> rfl
  rw [mul_assoc, coeff_C_mul, hprod, hvc_coeff_prod_affine, if_pos hW, hvc_prod_split hW]
  rfl

/-- `∏_{k ∈ U} (a if k ∈ S, else b if k ∈ W, else c)`. -/
private theorem hvc_prod_three {U S W : Finset (Fin 8)} (hS : S ⊆ U) (a b c : K) :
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

/-- **Face-pull coefficients of the cubic form when `β = 0`**: for `W ⊆ U₇`,
`c_W = α³ γ^(|W|-3) δ^(7-|W|) E_W`. Any field. Project-local. -/
theorem coeff_facePull_cubPoly_b0 (f : Finset (Fin 8) → K) (α γ δ : K) {W : Finset (Fin 8)}
    (hW : W ⊆ {7}ᶜ) :
    (facePull {7}ᶜ (fun _ ↦ (α, 0, γ, δ)) (cubPoly f)).coeff (Multiaffine.squarefreeExponent W) =
      α ^ 3 * γ ^ (W.card - 3) * δ ^ (7 - W.card) * cubE f W := by
  rw [hvc_coeff_facePull_raw f α 0 γ δ hW, cubE, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hSW : S ⊆ W
  · rw [if_pos hSW]
    have e : ∀ k ∈ ({7}ᶜ : Finset (Fin 8)), hvcM α 0 γ δ W S k =
        if k ∈ S then α else if k ∈ W then γ else δ := by
      intro k _
      have := @hSW k
      unfold hvcM; split_ifs <;> tauto
    rw [prod_congr rfl e, hvc_prod_three (hvc_sub hS), hvc_card hS,
      inter_eq_right.mpr hW, card_sdiff_of_subset hSW, hvc_card hS, union_eq_right.mpr hSW,
      card_sdiff_of_subset hW, hvc_card_seven]
    ring
  · rw [if_neg hSW, mul_zero]
    obtain ⟨k, hkS, hkW⟩ := not_subset.mp hSW
    rw [prod_eq_zero (hvc_sub hS hkS) (by simp [hvcM, hkS, hkW]), mul_zero]

/-- **Face-pull coefficients of the cubic form when `α = 0`**: for `W ⊆ U₇`,
`c_W = β³ γ^|W| δ^(4-|W|) E_{U₇ \ W}`. Any field. Project-local. -/
theorem coeff_facePull_cubPoly_a0 (f : Finset (Fin 8) → K) (β γ δ : K) {W : Finset (Fin 8)}
    (hW : W ⊆ {7}ᶜ) :
    (facePull {7}ᶜ (fun _ ↦ (0, β, γ, δ)) (cubPoly f)).coeff (Multiaffine.squarefreeExponent W) =
      β ^ 3 * γ ^ W.card * δ ^ (4 - W.card) * cubE f (({7}ᶜ : Finset (Fin 8)) \ W) := by
  rw [hvc_coeff_facePull_raw f 0 β γ δ hW, cubE, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hSW : S ⊆ ({7}ᶜ : Finset (Fin 8)) \ W
  · rw [if_pos hSW]
    have hd : Disjoint S W := (subset_sdiff.mp hSW).2
    have e : ∀ k ∈ ({7}ᶜ : Finset (Fin 8)), hvcM 0 β γ δ W S k =
        if k ∈ S then β else if k ∈ W then γ else δ := by
      intro k _
      have := fun h : k ∈ S ↦ disjoint_left.mp hd h
      unfold hvcM; split_ifs <;> tauto
    have e2 : (({7}ᶜ : Finset (Fin 8)) ∩ W) \ S = W := by
      rw [inter_eq_right.mpr hW]; exact sdiff_eq_self_of_disjoint hd.symm
    have e3 : (({7}ᶜ : Finset (Fin 8)) \ (S ∪ W)).card = 4 - W.card := by
      rw [card_sdiff_of_subset (union_subset (hvc_sub hS) hW), card_union_of_disjoint hd,
        hvc_card hS, hvc_card_seven]
      omega
    rw [prod_congr rfl e, hvc_prod_three (hvc_sub hS), hvc_card hS, e2, e3]
    ring
  · rw [if_neg hSW, mul_zero]
    have hnd : ¬ Disjoint S W := fun hd ↦ hSW (subset_sdiff.mpr ⟨hvc_sub hS, hd⟩)
    obtain ⟨k, hkS, hkW⟩ := not_disjoint_iff.mp hnd
    rw [prod_eq_zero (hvc_sub hS hkS) (by simp [hvcM, hkS, hkW]), mul_zero]

end Coeff

/-! ## Project-local Mathlib supplement — vertex pullbacks with cubic content -/

section VertexPull

private theorem hvc_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hvc_polyMA_affine (k : Fin 8) (c d : K) :
    PolyMA (C c * X k + C d : MvPolynomial (Fin 8) K) := fun v ↦
  (hvc_degreeOf_affine v k c d).trans (by split_ifs <;> omega)

private theorem hvc_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := hvc_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem hvc_sqExp_singleton (k : Fin 8) :
    Multiaffine.squarefreeExponent ({k} : Finset (Fin 8)) = Finsupp.single k 1 := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases h : v = k
  · simp [h]
  · simp [h, Ne.symm h]

private theorem hvc_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem hvc_coeff_affine_one (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent {k}) = c := by
  have hne : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  rw [hvc_sqExp_singleton]
  simp [MvPolynomial.coeff_C, hne]

private theorem hvc_coeff_affine_zero (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent ∅) = d := by
  rw [hvc_sqExp_empty]
  simp [MvPolynomial.coeff_C]

private theorem hvc_facePull_affine (k : Fin 8) (c d : K) (μ : Fin 8 → K × K × K × K) :
    facePull {k} μ (C c * X k + C d) =
      C (c * (μ k).1 + d * (μ k).2.2.1) * X k + C (c * (μ k).2.1 + d * (μ k).2.2.2) := by
  have hpow : ({k} : Finset (Fin 8)).powerset = {∅, {k}} := Finset.val_inj.mp rfl
  rw [facePull, hpow, sum_insert (by simp), sum_singleton, hvc_coeff_affine_one,
    hvc_coeff_affine_zero, sdiff_empty, sdiff_self]
  simp only [bot_eq_empty, prod_empty, prod_singleton, mul_one, map_add, map_mul]
  ring

/-- **Vertex pullbacks via the face pullback**:
`cubePull (X₇ C_f) g = (α X₇ + β) · facePull U₇ g C_f`. Any field. Project-local. -/
theorem cubePull_vertexCub_facePull (f : Finset (Fin 8) → K) (α β γ δ : K) :
    cubePull (vertexCub f) (fun _ ↦ (α, β, γ, δ)) =
      (C α * X 7 + C β) * facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f) := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 + C 0 := by simp
  have hA : PolyMA (X 7 : MvPolynomial (Fin 8) K) := hX ▸ hvc_polyMA_affine 7 1 0
  have hAU : (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} := hX ▸ hvc_vars_affine 7 1 0
  rw [vertexCub, cubePull_mul_of_disjoint hA (hvc_polyMA_cubPoly f) hAU
    (vars_cubPoly_subset f) disjoint_compl_right, union_compl, compl_univ,
    prod_empty, mul_one, hX, hvc_facePull_affine]
  simp

private theorem hvc_card_compl {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    (({7}ᶜ : Finset (Fin 8)) \ S).card = 4 := by
  rw [card_sdiff_of_subset (hvc_sub hS), hvc_card hS, hvc_card_seven]

/-- **Diagonal vertex pullback**: `cubePull (X₇ C_f) (α, 0, 0, δ) = α⁴ δ⁴ · X₇ C_f`.
Any field. Project-local. -/
theorem cubePull_vertexCub_diag (f : Finset (Fin 8) → K) (α δ : K) :
    cubePull (vertexCub f) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 4 * δ ^ 4) * vertexCub f := by
  rw [cubePull_vertexCub_facePull, facePull_cubPoly, vertexCub, cubPoly]
  simp only [mul_sum, map_zero, zero_mul, zero_add, add_zero]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_mul_distrib, prod_const, prod_const, hvc_card hS, hvc_card_compl hS]
  simp only [map_mul, map_pow]
  ring

/-- **Anti-diagonal vertex pullback**: `cubePull (X₇ C_f) (0, β, γ, 0) = β⁴ γ⁴ · antiCub f`.
Any field. Project-local. -/
theorem cubePull_vertexCub_anti (f : Finset (Fin 8) → K) (β γ : K) :
    cubePull (vertexCub f) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 4 * γ ^ 4) * antiCub f := by
  rw [cubePull_vertexCub_facePull, facePull_cubPoly, antiCub]
  simp only [mul_sum, map_zero, zero_mul, zero_add, add_zero]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_mul_distrib, prod_const, prod_const, hvc_card hS, hvc_card_compl hS]
  simp only [map_mul, map_pow]
  ring

/-- Squarefree coefficients of `(α X₇ + β) · F` with `vars F ⊆ U₇`, at `T` and at `T ∪ {7}`. -/
private theorem hvc_coeff_seven_mul {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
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
  have hc := coeff_mul_of_disjoint (hvc_polyMA_affine 7 α β) hF (hvc_vars_affine 7 α β) hFv
    disjoint_compl_right (K := K)
  rw [hc, hc, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)),
    ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1, e2, e3, e4,
    hvc_coeff_affine_zero, hvc_coeff_affine_one]
  exact ⟨rfl, rfl⟩

/-- Parity purity of `(α X₇ + β) · F` kills one of `β F_T`, `α F_T`. -/
private theorem hvc_parity_seven {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
    (hFv : F.vars ⊆ {7}ᶜ) {α β : K} (hP : ParityPure ((C α * X 7 + C β) * F))
    {T : Finset (Fin 8)} (hT : T ⊆ {7}ᶜ) :
    β * F.coeff (Multiaffine.squarefreeExponent T) = 0 ∨
      α * F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  obtain ⟨c1, c2⟩ := hvc_coeff_seven_mul hF hFv α β hT
  by_contra h
  push Not at h
  have h7 : (7 : Fin 8) ∉ T := fun h ↦ by simpa using hT h
  have := hP T (insert 7 T) (c1 ▸ h.1) (c2 ▸ h.2)
  rw [card_insert_of_notMem h7, Nat.even_add_one] at this
  tauto

/-- The coefficient of `X₇ X_S` in a vertex quartic. -/
private theorem hvc_coeff_vertexCub (f : Finset (Fin 8) → K) {S : Finset (Fin 8)}
    (hS : S ∈ cubSets) :
    (vertexCub f).coeff (Multiaffine.squarefreeExponent (insert 7 S)) = f S := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 + C 0 := by simp
  rw [vertexCub, hX, (hvc_coeff_seven_mul (hvc_polyMA_cubPoly f) (vars_cubPoly_subset f) 1 0
    (hvc_sub hS)).2, one_mul, coeff_cubPoly, if_pos hS]

private theorem hvc_vertexCub_ne_zero {f : Finset (Fin 8) → K} (hf : CubData f) :
    vertexCub f ≠ 0 := by
  obtain ⟨S, hS, hfS⟩ := hf
  intro h
  have := hvc_coeff_vertexCub f hS
  rw [h, MvPolynomial.coeff_zero] at this
  exact hfS this.symm

private theorem hvc_cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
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

private theorem hvc_eq_zero_of_coeff {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
    (h : ∀ T : Finset (Fin 8), F.coeff (Multiaffine.squarefreeExponent T) = 0) : F = 0 := by
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases hd : ∀ v, d v ≤ 1
  · rw [← Multiaffine.squarefreeExponent_support_eq d hd]; exact h _
  · push Not at hd
    obtain ⟨v, hv⟩ := hd
    by_contra hc
    have h1 := monomial_le_degreeOf v (mem_support_iff.mpr hc)
    have h2 := hF v
    omega

private theorem hvc_coeff_zero_of_vars {F : MvPolynomial (Fin 8) K} (hFv : F.vars ⊆ {7}ᶜ)
    {T : Finset (Fin 8)} (hT : (7 : Fin 8) ∈ T) :
    F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  by_contra hc
  have h7 : (7 : Fin 8) ∈ F.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, mem_support_iff.mpr hc, ?_⟩
    rw [Multiaffine.squarefreeExponent_support]; exact hT
  simpa using hFv h7

/-- **Sign-homogeneous vertex pullbacks with cubic content** (characteristic zero): for
`CubData f`, `gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (X₇ C_f) g` sign-homogeneous, either
`β = γ = 0` and the pullback is `α⁴ δ⁴ · X₇ C_f`, or `α = δ = 0` and it is
`β⁴ γ⁴ · antiCub f`. Project-local; one kind of the reducible quartic list. -/
theorem signHom_pull_vertexCub [CharZero K] {f : Finset (Fin 8) → K} (hf : CubData f)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (vertexCub f) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0 ∧
        cubePull (vertexCub f) (fun _ ↦ g) = C (g.1 ^ 4 * g.2.2.2 ^ 4) * vertexCub f) ∨
      (g.1 = 0 ∧ g.2.2.2 = 0 ∧
        cubePull (vertexCub f) (fun _ ↦ g) = C (g.2.1 ^ 4 * g.2.2.1 ^ 4) * antiCub f) := by
  have hMA : PolyMA (C κ * cubePull (vertexCub f) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  have hne := hvc_cubePull_ne_zero (polyMA_vertexCub f) (hvc_vertexCub_ne_zero hf) hg
  obtain ⟨S₀, hS₀, hf0⟩ := hf
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg ⊢
  rw [cubePull_vertexCub_facePull] at hPP hne
  set F := facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (cubPoly f) with hFdef
  have hF : PolyMA F := polyMA_facePull _ _ _
  have hFv : F.vars ⊆ {7}ᶜ := vars_facePull_subset _ _ _
  have hA0 : (C α * X 7 + C β : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h
    have h1 : α = 0 := by simpa [h] using (hvc_coeff_affine_one 7 α β).symm
    have h0 : β = 0 := by simpa [h] using (hvc_coeff_affine_zero 7 α β).symm
    apply hg
    rw [h1, h0]; ring
  have hFP : ParityPure F := parityPure_right_of_mul (hvc_polyMA_affine 7 α β) hF
    (hvc_vars_affine 7 α β) hFv disjoint_compl_right hPP hA0
  have hS₀U := hvc_sub hS₀
  have hodd : ¬ Even 3 := by decide
  have hev : Even 4 := by decide
  by_cases hβ : β = 0
  · subst hβ
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    by_cases hγ : γ = 0
    · subst hγ; exact Or.inl ⟨rfl, rfl, cubePull_vertexCub_diag f α δ⟩
    · exfalso
      have c3 : F.coeff (Multiaffine.squarefreeExponent S₀) ≠ 0 := by
        rw [hFdef, coeff_facePull_cubPoly_b0 f α γ δ hS₀U, cubE_of_mem f hS₀, hvc_card hS₀]
        simp [hα, hδ, hf0]
      have hE : ∀ W ∈ ({7}ᶜ : Finset (Fin 8)).powersetCard 4, cubE f W = 0 := by
        intro W hW
        obtain ⟨hWU, hW4⟩ := mem_powersetCard.mp hW
        by_contra hEW
        have c4 : F.coeff (Multiaffine.squarefreeExponent W) ≠ 0 := by
          rw [hFdef, coeff_facePull_cubPoly_b0 f α γ δ hWU, hW4]
          simp [hα, hγ, hδ, hEW]
        have := hFP S₀ W c3 c4
        rw [hvc_card hS₀, hW4] at this
        exact hodd (this.mpr hev)
      exact hf0 (eq_zero_of_cubE_eq_zero hE S₀ hS₀)
  · by_cases hα : α = 0
    · subst hα
      have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
      by_cases hδ : δ = 0
      · subst hδ; exact Or.inr ⟨rfl, rfl, cubePull_vertexCub_anti f β γ⟩
      · exfalso
        have hW₀U : ({7}ᶜ : Finset (Fin 8)) \ S₀ ⊆ {7}ᶜ := sdiff_subset
        have hW₀c := hvc_card_compl hS₀
        have hW₀W : ({7}ᶜ : Finset (Fin 8)) \ (({7}ᶜ : Finset (Fin 8)) \ S₀) = S₀ :=
          Finset.sdiff_sdiff_eq_self hS₀U
        have c4 : F.coeff (Multiaffine.squarefreeExponent (({7}ᶜ : Finset (Fin 8)) \ S₀)) ≠ 0 := by
          rw [hFdef, coeff_facePull_cubPoly_a0 f β γ δ hW₀U, hW₀W, cubE_of_mem f hS₀, hW₀c]
          simp [hβ, hγ, hf0]
        have hE : ∀ W ∈ ({7}ᶜ : Finset (Fin 8)).powersetCard 4, cubE f W = 0 := by
          intro W hW
          obtain ⟨hWU, hW4⟩ := mem_powersetCard.mp hW
          by_contra hEW
          have hTU : ({7}ᶜ : Finset (Fin 8)) \ W ⊆ {7}ᶜ := sdiff_subset
          have hTc : (({7}ᶜ : Finset (Fin 8)) \ W).card = 3 := by
            rw [card_sdiff_of_subset hWU, hW4, hvc_card_seven]
          have hTW : ({7}ᶜ : Finset (Fin 8)) \ (({7}ᶜ : Finset (Fin 8)) \ W) = W :=
            Finset.sdiff_sdiff_eq_self hWU
          have c3 : F.coeff (Multiaffine.squarefreeExponent (({7}ᶜ : Finset (Fin 8)) \ W)) ≠ 0 := by
            rw [hFdef, coeff_facePull_cubPoly_a0 f β γ δ hTU, hTW, hTc]
            simp [hβ, hγ, hδ, hEW]
          have := hFP _ _ c4 c3
          rw [hW₀c, hTc] at this
          exact hodd (this.mp hev)
        exact hf0 (eq_zero_of_cubE_eq_zero hE S₀ hS₀)
    · exfalso
      have hz : ∀ T : Finset (Fin 8), F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
        intro T
        by_cases hT : T ⊆ {7}ᶜ
        · rcases hvc_parity_seven hF hFv hPP hT with h0 | h0
          · exact (mul_eq_zero.mp h0).resolve_left hβ
          · exact (mul_eq_zero.mp h0).resolve_left hα
        · apply hvc_coeff_zero_of_vars hFv
          by_contra h7
          apply hT
          intro k hk
          simp only [mem_compl, mem_singleton]
          rintro rfl; exact h7 hk
      apply hne
      rw [hvc_eq_zero_of_coeff hF hz, mul_zero]

end VertexPull

/-! ## Project-local Mathlib supplement — the vertex family with cubic content -/

section VertexClosed

private theorem hvc_vc_refl (f : Finset (Fin 8) → K) : VCOrbit f f :=
  ⟨1, one_ne_zero, Or.inl fun S _ ↦ by ring⟩

private theorem hvc_vc_congr {f b b' : Finset (Fin 8) → K} (h : VCOrbit f b)
    (hb : ∀ S ∈ cubSets, b' S = b S) : VCOrbit f b' := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨t, ht, Or.inl fun S hS ↦ by rw [hb S hS, h1 S hS]⟩
  · exact ⟨t, ht, Or.inr (Or.inl fun S hS ↦ by rw [hb S hS, h1 S hS])⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl fun S hS ↦ by rw [hb S hS, h1 S hS]))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr fun S hS ↦ by rw [hb S hS, h1 S hS]))⟩

private theorem hvc_vc_smul {f b : Finset (Fin 8) → K} (h : VCOrbit f b) {c : K} (hc : c ≠ 0) :
    VCOrbit f fun S ↦ c * b S := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inl fun S hS ↦ by dsimp only; rw [h1 S hS]; ring⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inl fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring)⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inr (Or.inl fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring))⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inr (Or.inr fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring))⟩

private theorem hvc_vc_rho {f b : Finset (Fin 8) → K} (h : VCOrbit f b) :
    VCOrbit f fun S ↦ b (S.image (Symmetry.gen 2)) := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl fun S hS ↦ h1 _ (hvc_image_mem hS)))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr fun S hS ↦ by
      dsimp only; rw [h1 _ (hvc_image_mem hS), hvc_chiS_rho]))⟩
  · exact ⟨t, ht, Or.inl fun S hS ↦ by
      dsimp only; rw [h1 _ (hvc_image_mem hS), hvc_image_image]⟩
  · exact ⟨t, ht, Or.inr (Or.inl fun S hS ↦ by
      dsimp only; rw [h1 _ (hvc_image_mem hS), hvc_chiS_rho, hvc_image_image])⟩

private theorem hvc_vc_negchi {f b : Finset (Fin 8) → K} (h : VCOrbit f b) :
    VCOrbit f fun S ↦ -(chiS S * b S) := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring)⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inl fun S hS ↦ ?_⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f S) * hvc_chiS_sq (K := K) S
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inl fun S hS ↦ ?_))⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f (S.image (Symmetry.gen 2))) * hvc_chiS_sq (K := K) S

/-- **Members of the vertex family are multi-affine**. Any field. Project-local. -/
theorem polyMA_of_vcFamily (f : Finset (Fin 8) → K) (R : MvPolynomial (Fin 8) K)
    (hR : vcFamily f R) : PolyMA R := by
  obtain ⟨b, _, rfl⟩ := hR
  exact polyMA_vertexCub b

private theorem hvc_twist_C {P P' : MvPolynomial (Fin 8) K}
    (h : twist checkerboard (evalP P) = evalP P') (c : K) :
    twist checkerboard (evalP (C c * P)) = evalP (C c * P') := by
  funext f
  have := congrFun h f
  simp only [twist, evalP, eval_mul, eval_C] at this ⊢
  rw [this]

private theorem hvc_cond {f b : Finset (Fin 8) → K} (hb : VCOrbit f b) (e : Bool) :
    ∃ b', VCOrbit f b' ∧ cond e (rename (Symmetry.gen 2) (vertexCub b)) (vertexCub b) =
      vertexCub b' := by
  cases e
  · exact ⟨b, hb, rfl⟩
  · exact ⟨_, hvc_vc_rho hb, rename_vertexCub b⟩

/-- **The vertex family with cubic content is twist-closed** (characteristic zero, `CubData f`).
Project-local; one kind of the reducible quartic list. -/
theorem twistClosed_vcFamily [CharZero K] {f : Finset (Fin 8) → K} (hf : CubData f) :
    TwistClosed (vcFamily f) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hRP
  obtain ⟨b', hb', hsrc⟩ := hvc_cond hb e
  rw [hsrc] at hsign ht
  refine ⟨_, ⟨_, hvc_vc_negchi hb', rfl⟩, ?_⟩
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexCub (cubData_of_vcOrbit hf hb') hg hκ hsign with
    ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 4 * δ ^ 4 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hvc_twist_C (twist_vertexCub b')] at ht
    refine ⟨κ * (α ^ 4 * δ ^ 4), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_vertexCub _)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · simp only at h1 h2 heq
    subst h1 h2
    rw [heq, ← mul_assoc, ← C_mul, hvc_twist_C (twist_antiCub b'), C_mul, mul_assoc,
      ← cubePull_vertexCub_anti] at ht
    refine ⟨κ, hκ, false, (0, β, γ, 0), hg, ?_⟩
    rw [Bool.cond_false]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end VertexClosed

/-! ## Vertex quartics with cubic content modulo the declared relation -/

section VertexIff

private theorem hvc_vertexCub_smul (c : K) (b : Finset (Fin 8) → K) :
    vertexCub (fun S ↦ c * b S) = C c * vertexCub b := by
  simp only [vertexCub, cubPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]; ring

private theorem hvc_neg_vertexCub (b : Finset (Fin 8) → K) (x : Fin 8 → K) :
    evalP (vertexCub b) (fun j ↦ -x j) = 1 * evalP (vertexCub b) x := by
  simp only [evalP, vertexCub, cubPoly, map_mul, map_sum, eval_X, mul_sum, eval_C, map_prod]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_neg, hvc_card hS]
  ring

private theorem hvc_step_smul (b : Finset (Fin 8) → K) {c : K} (hc : c ≠ 0) :
    U0DeclEquiv (evalP (vertexCub b)) (evalP (vertexCub fun S ↦ c * b S)) := by
  rw [hvc_vertexCub_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexCub b),
    multiAffine_evalP (hvc_polyMA_C_mul (polyMA_vertexCub b) c), Or.inl ⟨c, hc, ?_⟩⟩
  funext x
  simp [evalP]

private theorem hvc_step_rho (b : Finset (Fin 8) → K) :
    U0DeclEquiv (evalP (vertexCub b))
      (evalP (vertexCub fun S ↦ b (S.image (Symmetry.gen 2)))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexCub b),
    multiAffine_evalP (polyMA_vertexCub _),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_vertexCub])))⟩

private theorem hvc_step_twist (b : Finset (Fin 8) → K) :
    U0DeclEquiv (evalP (vertexCub b)) (evalP (vertexCub fun S ↦ -(chiS S * b S))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexCub b),
    multiAffine_evalP (polyMA_vertexCub _),
    Or.inr (Or.inr (Or.inr ⟨(twist_vertexCub b).symm, 1, one_ne_zero, hvc_neg_vertexCub b⟩))⟩

private theorem hvc_vars_antiCub (b : Finset (Fin 8) → K) : (antiCub b).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S _ ↦ ?_)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (mem_sdiff.mp hs).1

/-- **Vertex quartics with cubic content modulo the declared relation** (characteristic zero):
for `CubData f` and `CubData f'`, `X₇ · C_f` and `X₇ · C_{f'}` are declared-equivalent iff
`VCOrbit f f'` (on the three-sets, a nonzero multiple of `f`, `χ · f`, `f ∘ ρ` or `χ · f ∘ ρ`).
No witness hypothesis. Project-local; one kind of the reducible quartic list (vertex kernel ×
cubic content), not a classification of reducible forms, not O2-complete, not a BHCC
statement. -/
theorem u0DeclEquiv_vertexCub_iff [CharZero K] {f f' : Finset (Fin 8) → K} (hf : CubData f)
    (hf' : CubData f') :
    U0DeclEquiv (evalP (vertexCub f)) (evalP (vertexCub f')) ↔ VCOrbit f f' := by
  constructor
  · intro h
    obtain ⟨R, ⟨b, hb, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_vcFamily f)
      (twistClosed_vcFamily hf) ⟨f, hvc_vc_refl f, rfl⟩ h
    obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
    obtain ⟨b', hb', hsrc⟩ := hvc_cond hb e
    rw [hsrc] at hE
    have hdb := cubData_of_vcOrbit hf hb'
    have hsign : SignHom (evalP (C κ * cubePull (vertexCub b') (fun _ ↦ g))) :=
      hE ▸ signHom_vertexCub f'
    obtain ⟨S₀, hS₀, hq0⟩ := hf'
    obtain ⟨α, β, γ, δ⟩ := g
    rcases signHom_pull_vertexCub hdb hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
    · simp only at h1 h2 heq
      subst h1 h2
      simp only [gdet, mul_zero, sub_zero] at hg
      have hc : κ * (α ^ 4 * δ ^ 4) ≠ 0 := by
        simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
      rw [heq, ← mul_assoc, ← C_mul] at hE
      refine hvc_vc_congr (hvc_vc_smul hb' hc) fun S hS ↦ ?_
      show f' S = κ * (α ^ 4 * δ ^ 4) * b' S
      have e1 := congrArg
        (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (insert 7 S))) hE
      simp only [coeff_C_mul] at e1
      rwa [hvc_coeff_vertexCub _ hS, hvc_coeff_vertexCub _ hS] at e1
    · simp only at h1 h2 heq
      subst h1 h2
      rw [heq] at hE
      exfalso
      have e1 := congrArg
        (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (insert 7 S₀))) hE
      simp only [coeff_C_mul] at e1
      rw [hvc_coeff_vertexCub _ hS₀,
        hvc_coeff_zero_of_vars (hvc_vars_antiCub b') (mem_insert_self 7 S₀), mul_zero,
        mul_zero] at e1
      exact hq0 e1
  · rintro ⟨t, ht, h1 | h1 | h1 | h1⟩
    · rw [hvc_vertexCub_congr h1]
      exact hvc_step_smul f ht
    · rw [hvc_vertexCub_congr (f' := f') (f := fun S ↦ -t * (fun S ↦ -(chiS S * f S)) S)
        (fun S hS ↦ by rw [h1 S hS]; ring)]
      exact Relation.EqvGen.trans _ _ _ (hvc_step_twist f)
        (hvc_step_smul _ (neg_ne_zero.mpr ht))
    · rw [hvc_vertexCub_congr (f := fun S ↦ t * (fun S ↦ f (S.image (Symmetry.gen 2))) S)
        (fun S hS ↦ h1 S hS)]
      exact Relation.EqvGen.trans _ _ _ (hvc_step_rho f) (hvc_step_smul _ ht)
    · rw [hvc_vertexCub_congr (f' := f') (f := fun S ↦ -t * (fun S ↦ -(chiS S *
          (fun S ↦ f (S.image (Symmetry.gen 2))) S)) S) (fun S hS ↦ by rw [h1 S hS]; ring)]
      exact Relation.EqvGen.trans _ _ _ (hvc_step_rho f)
        (Relation.EqvGen.trans _ _ _ (hvc_step_twist _) (hvc_step_smul _ (neg_ne_zero.mpr ht)))

end VertexIff

end

end IntegrableSystems.CubeType.HomRedVertexCub
