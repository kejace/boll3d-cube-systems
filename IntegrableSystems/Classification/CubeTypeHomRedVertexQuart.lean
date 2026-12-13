module

public import IntegrableSystems.Classification.CubeTypeHomRedVertexCub
public import IntegrableSystems.Classification.CubeTypeN2ProdFaces
public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace

/-!
# Quartic content: the vertex kernel with quartic content

Blueprint chapter `Classification_CubeTypeHomRedVertexQuart` (queue Q18, O2-E (b2)).

Scope: one kind of the reducible quintic list (vertex kernel `X₇` × a nonzero quartic form in
the slots `0, …, 6`, squarefree monomials `X_S`, `S ⊆ U₇`, `|S| = 4`). A port of
`CubeTypeHomRedVertexCub` from three-sets to four-sets, except the rigidity statement, which is
stated on the image (`signHom_pull_vertexQuart`): the pullback datum need not be diagonal
(`cubePull_vertexQuart_quartEx`). Characteristic zero for the rigidity statements. Not a
classification of reducible forms, not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedVertexQuart

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedVertexCub (chiS)
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — quartic content -/

section Defs

/-- **The four-element subsets of `U₇ = univ \ {7}`** (35 of them). Project-local (Q18). -/
def quartSets : Finset (Finset (Fin 8)) := ({7}ᶜ : Finset (Fin 8)).powersetCard 4

/-- **The quartic form** `∑_{S ∈ 𝒯₄} f_S X_S`. Project-local (Q18 reducible list). -/
def quartPoly (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  ∑ S ∈ quartSets, C (f S) * ∏ s ∈ S, X s

/-- **Quartic data**: some coefficient on a four-set is nonzero. Project-local. -/
def QuartData (f : Finset (Fin 8) → K) : Prop := ∃ S ∈ quartSets, f S ≠ 0

/-- **The vertex quintic with quartic content** `X₇ · quartPoly f`. Project-local. -/
def vertexQuart (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K := X 7 * quartPoly f

/-- **The anti-diagonal shape** `∑_{S ∈ 𝒯₄} f_S X_{U₇ \ S}` (degree three). Project-local. -/
def antiQuart (f : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  ∑ S ∈ quartSets, C (f S) * ∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ S, X u

/-- **The four-element orbit** of quartic data (on the four-sets): a nonzero scalar times `f`,
`χ · f`, `f ∘ ρ` or `χ · f ∘ ρ`. Project-local. -/
def VQOrbit (f f' : Finset (Fin 8) → K) : Prop :=
  ∃ t : K, t ≠ 0 ∧ ((∀ S ∈ quartSets, f' S = t * f S) ∨
    (∀ S ∈ quartSets, f' S = t * (chiS S * f S)) ∨
    (∀ S ∈ quartSets, f' S = t * f (S.image (Symmetry.gen 2))) ∨
    (∀ S ∈ quartSets, f' S = t * (chiS S * f (S.image (Symmetry.gen 2)))))

/-- **The vertex family with quartic content**. Project-local. -/
def vqFamily (f : Finset (Fin 8) → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ f', VQOrbit f f' ∧ R = vertexQuart f'

end Defs

section Basic

private theorem hvq_sub {S : Finset (Fin 8)} (hS : S ∈ quartSets) : S ⊆ {7}ᶜ :=
  (mem_powersetCard.mp hS).1

private theorem hvq_card {S : Finset (Fin 8)} (hS : S ∈ quartSets) : S.card = 4 :=
  (mem_powersetCard.mp hS).2

private theorem hvq_quartPoly_monomial (f : Finset (Fin 8) → K) :
    quartPoly f = ∑ S ∈ quartSets, monomial (Multiaffine.squarefreeExponent S) (f S) := by
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

/-- **The squarefree coefficients of `quartPoly f`**: `f_W` on four-sets `W ⊆ U₇`, zero
otherwise. Any field. Project-local. -/
theorem coeff_quartPoly (f : Finset (Fin 8) → K) (W : Finset (Fin 8)) :
    (quartPoly f).coeff (Multiaffine.squarefreeExponent W) =
      if W ∈ quartSets then f W else 0 := by
  rw [hvq_quartPoly_monomial, coeff_sum]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  rw [sum_ite_eq']

/-- Copy of the private `hvc_polyMA_sum` (HomRedVertexCub). -/
private theorem hvq_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

/-- Copy of the private `hvc_polyMA_C_mul` (HomRedVertexCub). -/
private theorem hvq_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hvq_polyMA_quartPoly (f : Finset (Fin 8) → K) : PolyMA (quartPoly f) := by
  refine hvq_polyMA_sum _ _ fun S _ ↦ ?_
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) S
  rw [IntegrableSystems.CubeType.HomRedDecl.mono] at this
  exact hvq_polyMA_C_mul this _

/-- **Variables of `quartPoly f`** lie in `U₇`. Any field. Project-local. -/
theorem vars_quartPoly_subset (f : Finset (Fin 8) → K) : (quartPoly f).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S hS ↦ ?_)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (hvq_sub hS hs)

private theorem hvq_X7_polyMA : PolyMA (X 7 : MvPolynomial (Fin 8) K) := by
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {7}
  rwa [IntegrableSystems.CubeType.HomRedDecl.mono, prod_singleton] at this

/-- **Vertex quintics with quartic content are multi-affine**. Any field. Project-local. -/
theorem polyMA_vertexQuart (f : Finset (Fin 8) → K) : PolyMA (vertexQuart f) :=
  polyMA_mul_of_disjoint hvq_X7_polyMA (hvq_polyMA_quartPoly f) (by rw [vars_X])
    (vars_quartPoly_subset f) disjoint_compl_right

/-- `vertexQuart f` only sees the values of `f` on the four-sets. -/
private theorem hvq_vertexQuart_congr {f f' : Finset (Fin 8) → K}
    (h : ∀ S ∈ quartSets, f' S = f S) : vertexQuart f' = vertexQuart f := by
  unfold vertexQuart quartPoly
  exact congrArg (X 7 * ·) (sum_congr rfl fun S hS ↦ by rw [h S hS])

private theorem hvq_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hvq_rho_injOn (S : Finset (Fin 8)) :
    Set.InjOn (Symmetry.gen 2 : Fin 8 → Fin 8) S :=
  fun _ _ _ _ h ↦ (Symmetry.gen 2).injective h

private theorem hvq_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  exact image_congr fun k _ ↦ hvq_rho_rho k

private theorem hvq_image_mem {S : Finset (Fin 8)} (hS : S ∈ quartSets) :
    S.image (Symmetry.gen 2) ∈ quartSets := by
  rw [quartSets, mem_powersetCard] at hS ⊢
  refine ⟨?_, by rw [card_image_of_injective _ (Symmetry.gen 2).injective, hS.2]⟩
  intro k hk
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hk
  have := hS.1 hs
  simp only [mem_compl, mem_singleton] at this ⊢
  intro h; apply this; rw [← hvq_rho_rho s, h]; rfl

/-- **Renaming the quartic form by the reversal**: `rename ρ (quartPoly f) = quartPoly (f ∘ ρ)`.
Any field. Project-local. -/
theorem rename_quartPoly (f : Finset (Fin 8) → K) :
    rename (Symmetry.gen 2) (quartPoly f) =
      quartPoly fun S ↦ f (S.image (Symmetry.gen 2)) := by
  simp only [quartPoly, map_sum, map_mul, rename_C, map_prod, rename_X]
  refine sum_nbij' (fun S ↦ S.image (Symmetry.gen 2)) (fun S ↦ S.image (Symmetry.gen 2))
    (fun S hS ↦ hvq_image_mem hS) (fun S hS ↦ hvq_image_mem hS)
    (fun S _ ↦ hvq_image_image S) (fun S _ ↦ hvq_image_image S) ?_
  intro S _
  rw [hvq_image_image, prod_image (hvq_rho_injOn S)]

/-- **Renaming a vertex quintic by the reversal**. Any field. Project-local. -/
theorem rename_vertexQuart (f : Finset (Fin 8) → K) :
    rename (Symmetry.gen 2) (vertexQuart f) =
      vertexQuart fun S ↦ f (S.image (Symmetry.gen 2)) := by
  rw [vertexQuart, map_mul, rename_X, rename_quartPoly, vertexQuart]
  rfl

/-- **Vertex quintics are sign-homogeneous** (`ε = -1`; homogeneous of degree five).
Project-local. -/
theorem signHom_vertexQuart (f : Finset (Fin 8) → K) : SignHom (evalP (vertexQuart f)) := by
  refine ⟨-1, fun x ↦ ?_⟩
  simp only [evalP, vertexQuart, quartPoly, map_mul, map_sum, eval_X, mul_sum, eval_C, map_prod]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_neg, hvq_card hS]
  ring

/-- Copy of the private `hvc_chi_sq` (HomRedVertexCub). -/
private theorem hvq_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

/-- Copy of the private `hvc_chi_ne_zero` (HomRedVertexCub). -/
private theorem hvq_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

/-- Copy of the private `hvc_chi_rho` (HomRedVertexCub). -/
private theorem hvq_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hvq_chi_seven : (checkerboard 7 : K) = -1 := by simp [checkerboard]

/-- Copy of the private `hvc_chiS_sq` (HomRedVertexCub). -/
private theorem hvq_chiS_sq (S : Finset (Fin 8)) : (chiS S : K) * chiS S = 1 := by
  rw [chiS, ← prod_mul_distrib]
  exact prod_eq_one fun k _ ↦ hvq_chi_sq k

/-- Copy of the private `hvc_chiS_ne_zero` (HomRedVertexCub). -/
private theorem hvq_chiS_ne_zero (S : Finset (Fin 8)) : (chiS S : K) ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ ↦ hvq_chi_ne_zero k

/-- Copy of the private `hvc_chiS_rho` (HomRedVertexCub). -/
private theorem hvq_chiS_rho (S : Finset (Fin 8)) :
    (chiS (S.image (Symmetry.gen 2)) : K) = chiS S := by
  rw [chiS, prod_image (hvq_rho_injOn S), chiS]
  exact prod_congr rfl fun k _ ↦ hvq_chi_rho k

/-- **The checkerboard twist of a vertex quintic**: `twist χ (X₇ Q_f) = X₇ Q_{f^{-χ}}`,
`f^{-χ}_S = -χ(S) f_S`. Any field. Project-local. -/
theorem twist_vertexQuart (f : Finset (Fin 8) → K) :
    twist checkerboard (evalP (vertexQuart f)) =
      evalP (vertexQuart fun S ↦ -(chiS S * f S)) := by
  funext x
  simp only [twist, evalP, vertexQuart, quartPoly, map_mul, map_sum, eval_X, mul_sum, eval_C,
    map_prod, hvq_chi_seven, chiS]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prod_mul_distrib]
  ring

/-- Copy of the private `hvc_prod_U7_chi` (HomRedVertexCub). -/
private theorem hvq_prod_U7_chi :
    ∏ u ∈ ({7}ᶜ : Finset (Fin 8)), (checkerboard u : K) = -1 := by
  have h := prod_compl_mul_prod ({7} : Finset (Fin 8)) (fun t ↦ (checkerboard t : K))
  rw [prod_singleton, Fin.prod_univ_eight] at h
  simp only [checkerboard] at h ⊢
  norm_num at h
  linear_combination -h

/-- Copy of the private `hvc_prod_sdiff_chi` (HomRedVertexCub). -/
private theorem hvq_prod_sdiff_chi {S : Finset (Fin 8)} (hS : S ⊆ {7}ᶜ) :
    ∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (checkerboard u : K) = -chiS S := by
  have h2 : (∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (checkerboard u : K)) * chiS S = -1 := by
    rw [chiS, prod_sdiff hS, hvq_prod_U7_chi]
  linear_combination (chiS S : K) * h2 -
    (∏ u ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (checkerboard u : K)) * hvq_chiS_sq (K := K) S

/-- **The checkerboard twist of the anti-diagonal shape**:
`twist χ (antiQuart f) = antiQuart f^{-χ}`. Any field. Project-local. -/
theorem twist_antiQuart (f : Finset (Fin 8) → K) :
    twist checkerboard (evalP (antiQuart f)) =
      evalP (antiQuart fun S ↦ -(chiS S * f S)) := by
  funext x
  simp only [twist, evalP, antiQuart, map_sum, map_mul, eval_C, map_prod, eval_X]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_mul_distrib, hvq_prod_sdiff_chi (hvq_sub hS)]
  ring

/-- **`VQOrbit` preserves `QuartData`**. Any field. Project-local. -/
theorem quartData_of_vqOrbit {f f' : Finset (Fin 8) → K} (hf : QuartData f) (h : VQOrbit f f') :
    QuartData f' := by
  obtain ⟨S, hS, hfS⟩ := hf
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨S, hS, by rw [h1 S hS]; exact mul_ne_zero ht hfS⟩
  · exact ⟨S, hS, by rw [h1 S hS]; exact mul_ne_zero ht (mul_ne_zero (hvq_chiS_ne_zero S) hfS)⟩
  · refine ⟨S.image (Symmetry.gen 2), hvq_image_mem hS, ?_⟩
    rw [h1 _ (hvq_image_mem hS), hvq_image_image]
    exact mul_ne_zero ht hfS
  · refine ⟨S.image (Symmetry.gen 2), hvq_image_mem hS, ?_⟩
    rw [h1 _ (hvq_image_mem hS), hvq_image_image, hvq_chiS_rho]
    exact mul_ne_zero ht (mul_ne_zero (hvq_chiS_ne_zero S) hfS)

end Basic

/-! ## Project-local Mathlib supplement — two double-count certificates -/

section Cert

/-- **The upper reduced coefficient** `E_W = ∑_{S ∈ 𝒯₄, S ⊆ W} f_S`. Project-local. -/
def quartE (f : Finset (Fin 8) → K) (W : Finset (Fin 8)) : K :=
  ∑ S ∈ quartSets with S ⊆ W, f S

/-- **The lower reduced coefficient** `F_W = ∑_{S ∈ 𝒯₄, S ∩ W = ∅} f_S`. Project-local. -/
def quartF (f : Finset (Fin 8) → K) (W : Finset (Fin 8)) : K :=
  ∑ S ∈ quartSets with Disjoint S W, f S

private theorem hvq_card_seven : ({7}ᶜ : Finset (Fin 8)).card = 7 := by decide

/-- Exchange of a double sum over four-sets. -/
private theorem hvq_swap {ι : Type*} (I : Finset ι) (P : ι → Finset (Fin 8) → Prop)
    [∀ i S, Decidable (P i S)] (f : Finset (Fin 8) → K) :
    ∑ i ∈ I, ∑ S ∈ quartSets with P i S, f S =
      ∑ S ∈ quartSets, ((I.filter fun i ↦ P i S).card : K) * f S := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The sets of size `|S| + 1` between `S` and `W` are the `insert w S`, `w ∈ W \ S`. -/
private theorem hvq_supsets {S W : Finset (Fin 8)} (hSW : S ⊆ W) :
    (W.powersetCard (S.card + 1)).filter (S ⊆ ·) = (W \ S).image (fun w ↦ insert w S) := by
  ext V
  simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
  constructor
  · rintro ⟨⟨hVW, hVc⟩, hSV⟩
    have hc : (V \ S).card = 1 := by rw [card_sdiff_of_subset hSV, hVc]; omega
    obtain ⟨w, hw⟩ := card_eq_one.mp hc
    have hwV : w ∈ V \ S := hw ▸ mem_singleton_self w
    refine ⟨w, ⟨hVW (mem_sdiff.mp hwV).1, (mem_sdiff.mp hwV).2⟩, ?_⟩
    rw [insert_eq, ← hw, union_comm, union_sdiff_of_subset hSV]
  · rintro ⟨w, ⟨hwW, hwS⟩, rfl⟩
    exact ⟨⟨insert_subset hwW hSW, card_insert_of_notMem hwS⟩, subset_insert w S⟩

private theorem hvq_insert_injOn (S T : Finset (Fin 8)) :
    Set.InjOn (fun w ↦ insert w S) ↑(T \ S) := by
  intro w hw w' _ h
  have hwS : w ∉ S := (mem_sdiff.mp (mem_coe.mp hw)).2
  have hm : w ∈ insert w' S := by
    simp only at h; rw [← h]; exact mem_insert_self w S
  rcases mem_insert.mp hm with h' | h'
  · exact h'
  · exact absurd h' hwS

/-- **First double-count certificate**: for `W ⊆ U₇` with `|W| = 6`,
`2 E_W = ∑_{V ⊆ W, |V| = 5} E_V`. A linear identity; any field. Project-local. -/
theorem quartE_six (f : Finset (Fin 8) → K) {W : Finset (Fin 8)} (hW : W ⊆ {7}ᶜ)
    (h6 : W.card = 6) :
    2 * quartE f W = ∑ V ∈ W.powersetCard 5, quartE f V := by
  have _hW := hW
  simp only [quartE]
  rw [hvq_swap, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hSW : S ⊆ W
  · rw [if_pos hSW]
    have e5 : (5 : ℕ) = S.card + 1 := by rw [hvq_card hS]
    rw [e5, hvq_supsets hSW, card_image_of_injOn (hvq_insert_injOn S W),
      card_sdiff_of_subset hSW, h6, hvq_card hS]
    norm_num
  · rw [if_neg hSW, mul_zero]
    have : (W.powersetCard 5).filter (fun V ↦ S ⊆ V) = ∅ := by
      refine filter_eq_empty_iff.mpr fun V hV hSV ↦ hSW (hSV.trans ?_)
      exact (mem_powersetCard.mp hV).1
    rw [this, card_empty, Nat.cast_zero, zero_mul]

/-- **Second double-count certificate**: for `v ∈ U₇`,
`2 F_{v} = ∑_{w ∈ U₇ \ {v}} F_{v,w}`. A linear identity; any field. Project-local. -/
theorem quartF_one (f : Finset (Fin 8) → K) {v : Fin 8} (hv : v ≠ 7) :
    2 * quartF f {v} = ∑ w ∈ ({7}ᶜ : Finset (Fin 8)).erase v, quartF f {v, w} := by
  simp only [quartF]
  rw [hvq_swap, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  simp only [disjoint_insert_right, disjoint_singleton_right]
  by_cases hvS : v ∈ S
  · rw [if_neg (not_not.mpr hvS), mul_zero]
    have : (({7}ᶜ : Finset (Fin 8)).erase v).filter (fun w ↦ v ∉ S ∧ w ∉ S) = ∅ :=
      filter_eq_empty_iff.mpr fun w _ h ↦ h.1 hvS
    rw [this, card_empty, Nat.cast_zero, zero_mul]
  · rw [if_pos hvS]
    have e : (({7}ᶜ : Finset (Fin 8)).erase v).filter (fun w ↦ v ∉ S ∧ w ∉ S) =
        (({7}ᶜ : Finset (Fin 8)).erase v) \ S := by
      ext w; simp only [mem_filter, mem_sdiff]; tauto
    have hsub : S ⊆ ({7}ᶜ : Finset (Fin 8)).erase v := fun s hs ↦
      mem_erase.mpr ⟨fun h ↦ hvS (h ▸ hs), hvq_sub hS hs⟩
    have hv7 : v ∈ ({7}ᶜ : Finset (Fin 8)) := by simpa using hv
    rw [e, card_sdiff_of_subset hsub, card_erase_of_mem hv7, hvq_card_seven, hvq_card hS]
    norm_num

/-- **`E` at a four-set is the coefficient**. Any field. Project-local. -/
theorem quartE_of_mem (f : Finset (Fin 8) → K) {S₀ : Finset (Fin 8)} (hS₀ : S₀ ∈ quartSets) :
    quartE f S₀ = f S₀ := by
  have e : quartSets.filter (· ⊆ S₀) = {S₀} := by
    ext S
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hS, hSS⟩
      exact eq_of_subset_of_card_le hSS (by rw [hvq_card hS, hvq_card hS₀])
    · rintro rfl; exact ⟨hS₀, subset_rfl⟩
  rw [quartE, e, sum_singleton]

/-- **`E` vanishes below size four**. Any field. Project-local. -/
theorem quartE_of_card_lt (f : Finset (Fin 8) → K) {W : Finset (Fin 8)} (hW : W.card < 4) :
    quartE f W = 0 := by
  refine sum_eq_zero fun S hS ↦ ?_
  obtain ⟨hS, hSW⟩ := mem_filter.mp hS
  have := card_le_card hSW
  rw [hvq_card hS] at this
  omega

/-- **`F` vanishes above size three** (on `U₇`). Any field. Project-local. -/
theorem quartF_of_card_gt (f : Finset (Fin 8) → K) {W : Finset (Fin 8)} (hW : W ⊆ {7}ᶜ)
    (h4 : 3 < W.card) : quartF f W = 0 := by
  refine sum_eq_zero fun S hS ↦ ?_
  obtain ⟨hS, hd⟩ := mem_filter.mp hS
  have := card_le_card (union_subset (hvq_sub hS) hW)
  rw [card_union_of_disjoint hd, hvq_card hS, hvq_card_seven] at this
  omega

/-- **`F` at a three-set is the coefficient of its complement**: `F_W = f_{U₇ \ W}`.
Any field. Project-local. -/
theorem quartF_of_card_three (f : Finset (Fin 8) → K) {W : Finset (Fin 8)} (hW : W ⊆ {7}ᶜ)
    (h3 : W.card = 3) : quartF f W = f (({7}ᶜ : Finset (Fin 8)) \ W) := by
  have hc : (({7}ᶜ : Finset (Fin 8)) \ W).card = 4 := by
    rw [card_sdiff_of_subset hW, h3, hvq_card_seven]
  have hm : ({7}ᶜ : Finset (Fin 8)) \ W ∈ quartSets :=
    mem_powersetCard.mpr ⟨sdiff_subset, hc⟩
  have e : quartSets.filter (fun S ↦ Disjoint S W) = {({7}ᶜ : Finset (Fin 8)) \ W} := by
    ext S
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hS, hd⟩
      exact eq_of_subset_of_card_le (subset_sdiff.mpr ⟨hvq_sub hS, hd⟩)
        (by rw [hc, hvq_card hS])
    · rintro rfl; exact ⟨hm, sdiff_disjoint⟩
  rw [quartF, e, sum_singleton]

end Cert

/-! ## Project-local Mathlib supplement — face pullbacks of quartic forms -/

section Coeff

/-- Copy of the private `hvc_facePull_sum` (HomRedVertexCub). -/
private theorem hvq_facePull_sum {ι : Type*} (U : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K) :
    facePull U μ (∑ i ∈ I, F i) = ∑ i ∈ I, facePull U μ (F i) := by
  simp only [facePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

/-- Copy of the private `hvc_facePull_monomial` (HomRedVertexCub). -/
private theorem hvq_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

/-- **Face pullback of the quartic form** on `U₇` by a common datum:
`∑_{S ∈ 𝒯₄} f_S ∏_{S} (αX+β) ∏_{U₇ \ S} (γX+δ)`. Any field. Project-local. -/
theorem facePull_quartPoly (f : Finset (Fin 8) → K) (α β γ δ : K) :
    facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (quartPoly f) =
      ∑ S ∈ quartSets, C (f S) * (∏ k ∈ S, (C α * X k + C β)) *
        ∏ k ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (C γ * X k + C δ) := by
  rw [hvq_quartPoly_monomial, hvq_facePull_sum]
  exact sum_congr rfl fun S hS ↦ hvq_facePull_monomial (hvq_sub hS) _ _

/-- Copy of the private `hvc_coeff_prod_affine` (HomRedVertexCub). -/
private theorem hvq_coeff_prod_affine (T W : Finset (Fin 8)) (p r : Fin 8 → K) :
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

/-- Copy of the private `hvc_prod_split` (HomRedVertexCub). -/
private theorem hvq_prod_split {M : Type*} [CommMonoid M] {U W : Finset (Fin 8)} (hW : W ⊆ U)
    (p r : Fin 8 → M) :
    (∏ k ∈ W, p k) * ∏ k ∈ U \ W, r k = ∏ k ∈ U, (if k ∈ W then p k else r k) := by
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hW, filter_not, filter_mem_eq_inter,
    inter_eq_right.mpr hW]

/-- Copy of the private `hvcM` (HomRedVertexCub): the weight of slot `k` in the summand of `S`
at the support `W`. -/
private def hvqM (α β γ δ : K) (W S : Finset (Fin 8)) (k : Fin 8) : K :=
  if k ∈ W then (if k ∈ S then α else γ) else (if k ∈ S then β else δ)

private theorem hvq_coeff_facePull_raw (f : Finset (Fin 8) → K) (α β γ δ : K)
    {W : Finset (Fin 8)} (hW : W ⊆ {7}ᶜ) :
    (facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (quartPoly f)).coeff
        (Multiaffine.squarefreeExponent W) =
      ∑ S ∈ quartSets, f S * ∏ k ∈ ({7}ᶜ : Finset (Fin 8)), hvqM α β γ δ W S k := by
  rw [facePull_quartPoly, coeff_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hprod : (∏ k ∈ S, (C α * X k + C β)) *
      ∏ k ∈ ({7}ᶜ : Finset (Fin 8)) \ S, (C γ * X k + C δ) =
      ∏ k ∈ ({7}ᶜ : Finset (Fin 8)), (C (if k ∈ S then α else γ) * X k +
        C (if k ∈ S then β else δ) : MvPolynomial (Fin 8) K) := by
    rw [hvq_prod_split (hvq_sub hS)]
    exact prod_congr rfl fun k _ ↦ by split_ifs <;> rfl
  rw [mul_assoc, coeff_C_mul, hprod, hvq_coeff_prod_affine, if_pos hW, hvq_prod_split hW]
  rfl

/-- Copy of the private `hvc_prod_three` (HomRedVertexCub). -/
private theorem hvq_prod_three {U S W : Finset (Fin 8)} (hS : S ⊆ U) (a b c : K) :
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

/-- **Face-pull coefficients of the quartic form when `β = 0`**: for `W ⊆ U₇`,
`c_W = α⁴ γ^(|W|-4) δ^(7-|W|) E_W` (`E_W = 0` for `|W| < 4`). Any field. Project-local. -/
theorem coeff_facePull_quartPoly_b0 (f : Finset (Fin 8) → K) (α γ δ : K) {W : Finset (Fin 8)}
    (hW : W ⊆ {7}ᶜ) :
    (facePull {7}ᶜ (fun _ ↦ (α, 0, γ, δ)) (quartPoly f)).coeff
        (Multiaffine.squarefreeExponent W) =
      α ^ 4 * γ ^ (W.card - 4) * δ ^ (7 - W.card) * quartE f W := by
  rw [hvq_coeff_facePull_raw f α 0 γ δ hW, quartE, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hSW : S ⊆ W
  · rw [if_pos hSW]
    have e : ∀ k ∈ ({7}ᶜ : Finset (Fin 8)), hvqM α 0 γ δ W S k =
        if k ∈ S then α else if k ∈ W then γ else δ := by
      intro k _
      have := @hSW k
      unfold hvqM; split_ifs <;> tauto
    rw [prod_congr rfl e, hvq_prod_three (hvq_sub hS), hvq_card hS,
      inter_eq_right.mpr hW, card_sdiff_of_subset hSW, hvq_card hS, union_eq_right.mpr hSW,
      card_sdiff_of_subset hW, hvq_card_seven]
    ring
  · rw [if_neg hSW, mul_zero]
    obtain ⟨k, hkS, hkW⟩ := not_subset.mp hSW
    rw [prod_eq_zero (hvq_sub hS hkS) (by simp [hvqM, hkS, hkW]), mul_zero]

/-- **Face-pull coefficients of the quartic form when `α = 0`**: for `W ⊆ U₇`,
`c_W = β⁴ γ^|W| δ^(3-|W|) F_W` (`F_W = 0` for `|W| > 3`). Any field. Project-local. -/
theorem coeff_facePull_quartPoly_a0 (f : Finset (Fin 8) → K) (β γ δ : K) {W : Finset (Fin 8)}
    (hW : W ⊆ {7}ᶜ) :
    (facePull {7}ᶜ (fun _ ↦ (0, β, γ, δ)) (quartPoly f)).coeff
        (Multiaffine.squarefreeExponent W) =
      β ^ 4 * γ ^ W.card * δ ^ (3 - W.card) * quartF f W := by
  rw [hvq_coeff_facePull_raw f 0 β γ δ hW, quartF, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases hd : Disjoint S W
  · rw [if_pos hd]
    have e : ∀ k ∈ ({7}ᶜ : Finset (Fin 8)), hvqM 0 β γ δ W S k =
        if k ∈ S then β else if k ∈ W then γ else δ := by
      intro k _
      have := fun h : k ∈ S ↦ disjoint_left.mp hd h
      unfold hvqM; split_ifs <;> tauto
    have e2 : (({7}ᶜ : Finset (Fin 8)) ∩ W) \ S = W := by
      rw [inter_eq_right.mpr hW]; exact sdiff_eq_self_of_disjoint hd.symm
    have e3 : (({7}ᶜ : Finset (Fin 8)) \ (S ∪ W)).card = 3 - W.card := by
      rw [card_sdiff_of_subset (union_subset (hvq_sub hS) hW), card_union_of_disjoint hd,
        hvq_card hS, hvq_card_seven]
      omega
    rw [prod_congr rfl e, hvq_prod_three (hvq_sub hS), hvq_card hS, e2, e3]
    ring
  · rw [if_neg hd, mul_zero]
    obtain ⟨k, hkS, hkW⟩ := not_disjoint_iff.mp hd
    rw [prod_eq_zero (hvq_sub hS hkS) (by simp [hvqM, hkS, hkW]), mul_zero]

end Coeff

/-! ## Project-local Mathlib supplement — vertex pullbacks with quartic content -/

section VertexPull

/-- Copy of the private `hvc_degreeOf_affine` (HomRedVertexCub). -/
private theorem hvq_degreeOf_affine (v k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v c).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem hvq_polyMA_affine (k : Fin 8) (c d : K) :
    PolyMA (C c * X k + C d : MvPolynomial (Fin 8) K) := fun v ↦
  (hvq_degreeOf_affine v k c d).trans (by split_ifs <;> omega)

private theorem hvq_vars_affine (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).vars ⊆ {k} := by
  intro v hv
  by_contra hvU
  have hkv : ¬ k = v := fun h ↦ hvU (mem_singleton.mpr h.symm)
  have h := hvq_degreeOf_affine v k c d
  simp only [hkv, ↓reduceIte] at h
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  have := (degreeOf_le_iff.mp h) m hm
  exact (Finsupp.mem_support_iff.mp hvm) (Nat.le_zero.mp this)

private theorem hvq_sqExp_singleton (k : Fin 8) :
    Multiaffine.squarefreeExponent ({k} : Finset (Fin 8)) = Finsupp.single k 1 := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases h : v = k
  · simp [h]
  · simp [h, Ne.symm h]

private theorem hvq_sqExp_empty :
    Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v; simp [Multiaffine.squarefreeExponent_apply]

private theorem hvq_coeff_affine_one (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent {k}) = c := by
  have hne : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  rw [hvq_sqExp_singleton]
  simp [MvPolynomial.coeff_C, hne]

private theorem hvq_coeff_affine_zero (k : Fin 8) (c d : K) :
    (C c * X k + C d : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent ∅) = d := by
  rw [hvq_sqExp_empty]
  simp [MvPolynomial.coeff_C]

private theorem hvq_facePull_affine (k : Fin 8) (c d : K) (μ : Fin 8 → K × K × K × K) :
    facePull {k} μ (C c * X k + C d) =
      C (c * (μ k).1 + d * (μ k).2.2.1) * X k + C (c * (μ k).2.1 + d * (μ k).2.2.2) := by
  have hpow : ({k} : Finset (Fin 8)).powerset = {∅, {k}} := Finset.val_inj.mp rfl
  rw [facePull, hpow, sum_insert (by simp), sum_singleton, hvq_coeff_affine_one,
    hvq_coeff_affine_zero, sdiff_empty, sdiff_self]
  simp only [bot_eq_empty, prod_empty, prod_singleton, mul_one, map_add, map_mul]
  ring

/-- **Vertex pullbacks via the face pullback**:
`cubePull (X₇ Q_f) g = (α X₇ + β) · facePull U₇ g Q_f`. Any field. Project-local. -/
theorem cubePull_vertexQuart_facePull (f : Finset (Fin 8) → K) (α β γ δ : K) :
    cubePull (vertexQuart f) (fun _ ↦ (α, β, γ, δ)) =
      (C α * X 7 + C β) * facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (quartPoly f) := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 + C 0 := by simp
  have hA : PolyMA (X 7 : MvPolynomial (Fin 8) K) := hX ▸ hvq_polyMA_affine 7 1 0
  have hAU : (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} := hX ▸ hvq_vars_affine 7 1 0
  rw [vertexQuart, cubePull_mul_of_disjoint hA (hvq_polyMA_quartPoly f) hAU
    (vars_quartPoly_subset f) disjoint_compl_right, union_compl, compl_univ,
    prod_empty, mul_one, hX, hvq_facePull_affine]
  simp

private theorem hvq_card_compl {S : Finset (Fin 8)} (hS : S ∈ quartSets) :
    (({7}ᶜ : Finset (Fin 8)) \ S).card = 3 := by
  rw [card_sdiff_of_subset (hvq_sub hS), hvq_card hS, hvq_card_seven]

/-- **Diagonal vertex pullback**: `cubePull (X₇ Q_f) (α, 0, 0, δ) = α⁵ δ³ · X₇ Q_f`.
Any field. Project-local. -/
theorem cubePull_vertexQuart_diag (f : Finset (Fin 8) → K) (α δ : K) :
    cubePull (vertexQuart f) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 5 * δ ^ 3) * vertexQuart f := by
  rw [cubePull_vertexQuart_facePull, facePull_quartPoly, vertexQuart, quartPoly]
  simp only [mul_sum, map_zero, zero_mul, zero_add, add_zero]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_mul_distrib, prod_const, prod_const, hvq_card hS, hvq_card_compl hS]
  simp only [map_mul, map_pow]
  ring

/-- **Anti-diagonal vertex pullback**: `cubePull (X₇ Q_f) (0, β, γ, 0) = β⁵ γ³ · antiQuart f`.
Any field. Project-local. -/
theorem cubePull_vertexQuart_anti (f : Finset (Fin 8) → K) (β γ : K) :
    cubePull (vertexQuart f) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 5 * γ ^ 3) * antiQuart f := by
  rw [cubePull_vertexQuart_facePull, facePull_quartPoly, antiQuart]
  simp only [mul_sum, map_zero, zero_mul, zero_add, add_zero]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_mul_distrib, prod_const, prod_const, hvq_card hS, hvq_card_compl hS]
  simp only [map_mul, map_pow]
  ring

/-- Copy of the private `hvc_coeff_seven_mul` (HomRedVertexCub). -/
private theorem hvq_coeff_seven_mul {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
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
  have hc := coeff_mul_of_disjoint (hvq_polyMA_affine 7 α β) hF (hvq_vars_affine 7 α β) hFv
    disjoint_compl_right (K := K)
  rw [hc, hc, union_compl, ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)),
    ite_eq_left_of_eq_true _ _ (eq_true (subset_univ _)), e1, e2, e3, e4,
    hvq_coeff_affine_zero, hvq_coeff_affine_one]
  exact ⟨rfl, rfl⟩

/-- Copy of the private `hvc_parity_seven` (HomRedVertexCub). -/
private theorem hvq_parity_seven {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
    (hFv : F.vars ⊆ {7}ᶜ) {α β : K} (hP : ParityPure ((C α * X 7 + C β) * F))
    {T : Finset (Fin 8)} (hT : T ⊆ {7}ᶜ) :
    β * F.coeff (Multiaffine.squarefreeExponent T) = 0 ∨
      α * F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  obtain ⟨c1, c2⟩ := hvq_coeff_seven_mul hF hFv α β hT
  by_contra h
  push Not at h
  have h7 : (7 : Fin 8) ∉ T := fun h ↦ by simpa using hT h
  have := hP T (insert 7 T) (c1 ▸ h.1) (c2 ▸ h.2)
  rw [card_insert_of_notMem h7, Nat.even_add_one] at this
  tauto

/-- The coefficient of `X₇ X_S` in a vertex quintic. -/
private theorem hvq_coeff_vertexQuart (f : Finset (Fin 8) → K) {S : Finset (Fin 8)}
    (hS : S ∈ quartSets) :
    (vertexQuart f).coeff (Multiaffine.squarefreeExponent (insert 7 S)) = f S := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * X 7 + C 0 := by simp
  rw [vertexQuart, hX, (hvq_coeff_seven_mul (hvq_polyMA_quartPoly f) (vars_quartPoly_subset f)
    1 0 (hvq_sub hS)).2, one_mul, coeff_quartPoly, if_pos hS]

private theorem hvq_vertexQuart_ne_zero {f : Finset (Fin 8) → K} (hf : QuartData f) :
    vertexQuart f ≠ 0 := by
  obtain ⟨S, hS, hfS⟩ := hf
  intro h
  have := hvq_coeff_vertexQuart f hS
  rw [h, MvPolynomial.coeff_zero] at this
  exact hfS this.symm

/-- Copy of the private `hvc_cubePull_ne_zero` (HomRedVertexCub). -/
private theorem hvq_cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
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

/-- Copy of the private `hvc_eq_zero_of_coeff` (HomRedVertexCub). -/
private theorem hvq_eq_zero_of_coeff {F : MvPolynomial (Fin 8) K} (hF : PolyMA F)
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

/-- Copy of the private `hvc_coeff_zero_of_vars` (HomRedVertexCub). -/
private theorem hvq_coeff_zero_of_vars {F : MvPolynomial (Fin 8) K} (hFv : F.vars ⊆ {7}ᶜ)
    {T : Finset (Fin 8)} (hT : (7 : Fin 8) ∈ T) :
    F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  by_contra hc
  have h7 : (7 : Fin 8) ∈ F.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, mem_support_iff.mpr hc, ?_⟩
    rw [Multiaffine.squarefreeExponent_support]; exact hT
  simpa using hFv h7

private theorem hvq_seven_mem_of_not_sub {T : Finset (Fin 8)} (hT : ¬ T ⊆ {7}ᶜ) :
    (7 : Fin 8) ∈ T := by
  by_contra h7
  apply hT
  intro k hk
  simp only [mem_compl, mem_singleton]
  rintro rfl; exact h7 hk

private theorem hvq_polyMA_antiQuart (f : Finset (Fin 8) → K) : PolyMA (antiQuart f) := by
  refine hvq_polyMA_sum _ _ fun S _ ↦ ?_
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K)
    (({7}ᶜ : Finset (Fin 8)) \ S)
  rw [IntegrableSystems.CubeType.HomRedDecl.mono] at this
  exact hvq_polyMA_C_mul this _

/-- **The squarefree coefficients of `antiQuart f`**: `f_{U₇ \ T}` on three-sets `T ⊆ U₇`,
zero otherwise. Any field. Project-local. -/
theorem coeff_antiQuart (f : Finset (Fin 8) → K) (T : Finset (Fin 8)) :
    (antiQuart f).coeff (Multiaffine.squarefreeExponent T) =
      if T ⊆ {7}ᶜ ∧ T.card = 3 then f (({7}ᶜ : Finset (Fin 8)) \ T) else 0 := by
  have e : antiQuart f = ∑ S ∈ quartSets,
      monomial (Multiaffine.squarefreeExponent (({7}ᶜ : Finset (Fin 8)) \ S)) (f S) := by
    refine sum_congr rfl fun S _ ↦ ?_
    rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]
  rw [e, coeff_sum]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  split_ifs with hT
  · have hm : ({7}ᶜ : Finset (Fin 8)) \ T ∈ quartSets := by
      refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset hT.1, hT.2, hvq_card_seven]
    rw [sum_eq_single (({7}ᶜ : Finset (Fin 8)) \ T)]
    · rw [if_pos (Finset.sdiff_sdiff_eq_self hT.1)]
    · intro S hS hne
      rw [if_neg]
      intro h
      apply hne
      rw [← h, Finset.sdiff_sdiff_eq_self (hvq_sub hS)]
    · intro h; exact absurd hm h
  · refine sum_eq_zero fun S hS ↦ ?_
    rw [if_neg]
    rintro rfl
    exact hT ⟨sdiff_subset, hvq_card_compl hS⟩

/-- **Rigidity on the image** (characteristic zero): for `QuartData f`, `gdet g ≠ 0`, `κ ≠ 0` and
`κ · cubePull (X₇ Q_f) g` sign-homogeneous, either `β = 0` and the pullback is
`α⁵ δ³ · X₇ Q_f`, or `α = 0` and it is `β⁵ γ³ · antiQuart f`. The datum need not be diagonal
(`cubePull_vertexQuart_quartEx`). Project-local; one kind of the reducible quintic list. -/
theorem signHom_pull_vertexQuart [CharZero K] {f : Finset (Fin 8) → K} (hf : QuartData f)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * cubePull (vertexQuart f) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧
        cubePull (vertexQuart f) (fun _ ↦ g) = C (g.1 ^ 5 * g.2.2.2 ^ 3) * vertexQuart f) ∨
      (g.1 = 0 ∧
        cubePull (vertexQuart f) (fun _ ↦ g) = C (g.2.1 ^ 5 * g.2.2.1 ^ 3) * antiQuart f) := by
  have hMA : PolyMA (C κ * cubePull (vertexQuart f) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA h)
  have hne := hvq_cubePull_ne_zero (polyMA_vertexQuart f) (hvq_vertexQuart_ne_zero hf) hg
  obtain ⟨S₀, hS₀, hf0⟩ := hf
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg ⊢
  rw [cubePull_vertexQuart_facePull] at hPP hne ⊢
  set F := facePull {7}ᶜ (fun _ ↦ (α, β, γ, δ)) (quartPoly f) with hFdef
  have hF : PolyMA F := polyMA_facePull _ _ _
  have hFv : F.vars ⊆ {7}ᶜ := vars_facePull_subset _ _ _
  have hA0 : (C α * X 7 + C β : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h
    have h1 : α = 0 := by simpa [h] using (hvq_coeff_affine_one 7 α β).symm
    have h0 : β = 0 := by simpa [h] using (hvq_coeff_affine_zero 7 α β).symm
    apply hg
    rw [h1, h0]; ring
  have hFP : ParityPure F := parityPure_right_of_mul (hvq_polyMA_affine 7 α β) hF
    (hvq_vars_affine 7 α β) hFv disjoint_compl_right hPP hA0
  have hS₀U := hvq_sub hS₀
  have hS₀c := hvq_card hS₀
  by_cases hβ : β = 0
  · subst hβ
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    left
    refine ⟨rfl, ?_⟩
    have c4 : F.coeff (Multiaffine.squarefreeExponent S₀) ≠ 0 := by
      rw [hFdef, coeff_facePull_quartPoly_b0 f α γ δ hS₀U, quartE_of_mem f hS₀, hS₀c]
      simp [hα, hδ, hf0]
    have hodd : ∀ T : Finset (Fin 8), ¬ Even T.card →
        F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
      intro T hTo
      by_contra hc
      have := hFP S₀ T c4 hc
      rw [hS₀c] at this
      exact hTo (this.mp (by decide))
    have hFeq : F = C (α ^ 4 * δ ^ 3) * quartPoly f := by
      rw [← sub_eq_zero]
      refine hvq_eq_zero_of_coeff (fun v ↦ (degreeOf_sub_le v _ _).trans
        (max_le (hF v) (hvq_polyMA_C_mul (hvq_polyMA_quartPoly f) _ v))) fun T ↦ ?_
      rw [coeff_sub, coeff_C_mul, coeff_quartPoly, sub_eq_zero]
      by_cases hT : T ⊆ {7}ᶜ
      · have hT7 : T.card ≤ 7 := hvq_card_seven ▸ card_le_card hT
        by_cases h4 : T.card = 4
        · have hm : T ∈ quartSets := mem_powersetCard.mpr ⟨hT, h4⟩
          rw [if_pos hm, hFdef, coeff_facePull_quartPoly_b0 f α γ δ hT, h4,
            quartE_of_mem f hm]
          ring
        rw [if_neg (fun hm ↦ h4 (hvq_card hm)), mul_zero]
        by_cases hlt : T.card < 4
        · rw [hFdef, coeff_facePull_quartPoly_b0 f α γ δ hT, quartE_of_card_lt f hlt, mul_zero]
        by_cases h6 : T.card = 6
        · rw [hFdef, coeff_facePull_quartPoly_b0 f α γ δ hT, h6]
          by_cases hγ : γ = 0
          · rw [hγ]; ring
          · have hE : quartE f T = 0 := by
              have h2 := quartE_six f hT h6
              rw [sum_eq_zero fun V hV ↦ ?_] at h2
              · exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
              obtain ⟨hVT, hV5⟩ := mem_powersetCard.mp hV
              have hc := hodd V (by rw [hV5]; decide)
              rw [hFdef, coeff_facePull_quartPoly_b0 f α γ δ (hVT.trans hT), hV5] at hc
              simpa [hα, hγ, hδ] using hc
            rw [hE, mul_zero]
        · exact hodd T (by
            have : T.card = 5 ∨ T.card = 7 := by omega
            rcases this with h | h <;> rw [h] <;> decide)
      · rw [hvq_coeff_zero_of_vars hFv (hvq_seven_mem_of_not_sub hT),
          if_neg (fun hm ↦ hT (hvq_sub hm)), mul_zero]
    rw [hFeq, vertexQuart]
    simp only [map_zero, add_zero, map_mul, map_pow]
    ring
  · by_cases hα : α = 0
    · subst hα
      have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
      right
      refine ⟨rfl, ?_⟩
      have hW₀U : ({7}ᶜ : Finset (Fin 8)) \ S₀ ⊆ {7}ᶜ := sdiff_subset
      have hW₀c := hvq_card_compl hS₀
      have c3 : F.coeff (Multiaffine.squarefreeExponent (({7}ᶜ : Finset (Fin 8)) \ S₀)) ≠ 0 := by
        rw [hFdef, coeff_facePull_quartPoly_a0 f β γ δ hW₀U, hW₀c,
          quartF_of_card_three f hW₀U hW₀c, Finset.sdiff_sdiff_eq_self hS₀U]
        simp [hβ, hγ, hf0]
      have hev : ∀ T : Finset (Fin 8), Even T.card →
          F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
        intro T hTe
        by_contra hc
        have := hFP _ T c3 hc
        rw [hW₀c] at this
        exact absurd (this.mpr hTe) (by decide)
      have hFeq : F = C (β ^ 4 * γ ^ 3) * antiQuart f := by
        rw [← sub_eq_zero]
        refine hvq_eq_zero_of_coeff (fun v ↦ (degreeOf_sub_le v _ _).trans
          (max_le (hF v) (hvq_polyMA_C_mul (hvq_polyMA_antiQuart f) _ v))) fun T ↦ ?_
        rw [coeff_sub, coeff_C_mul, coeff_antiQuart, sub_eq_zero]
        by_cases hT : T ⊆ {7}ᶜ
        · have hT7 : T.card ≤ 7 := hvq_card_seven ▸ card_le_card hT
          by_cases h3 : T.card = 3
          · rw [if_pos ⟨hT, h3⟩, hFdef, coeff_facePull_quartPoly_a0 f β γ δ hT, h3,
              quartF_of_card_three f hT h3]
            ring
          rw [if_neg (fun h ↦ h3 h.2), mul_zero]
          by_cases hgt : 3 < T.card
          · rw [hFdef, coeff_facePull_quartPoly_a0 f β γ δ hT, quartF_of_card_gt f hT hgt,
              mul_zero]
          by_cases h1 : T.card = 1
          · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
            have hv : v ≠ 7 := by simpa using hT (mem_singleton_self v)
            rw [hFdef, coeff_facePull_quartPoly_a0 f β γ δ hT, h1]
            by_cases hδ : δ = 0
            · rw [hδ]; ring
            · have hF1 : quartF f {v} = 0 := by
                have h2 := quartF_one f hv
                rw [sum_eq_zero fun w hw ↦ ?_] at h2
                · exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
                obtain ⟨hwv, hwU⟩ := mem_erase.mp hw
                have hsub : ({v, w} : Finset (Fin 8)) ⊆ {7}ᶜ :=
                  insert_subset (hT (mem_singleton_self v)) (singleton_subset_iff.mpr hwU)
                have hc2 : ({v, w} : Finset (Fin 8)).card = 2 :=
                  card_pair (Ne.symm hwv)
                have hc := hev {v, w} (by rw [hc2]; decide)
                rw [hFdef, coeff_facePull_quartPoly_a0 f β γ δ hsub, hc2] at hc
                simpa [hβ, hγ, hδ] using hc
              rw [hF1, mul_zero]
          · exact hev T (by
              have : T.card = 0 ∨ T.card = 2 := by omega
              rcases this with h | h <;> rw [h] <;> decide)
        · rw [hvq_coeff_zero_of_vars hFv (hvq_seven_mem_of_not_sub hT),
            if_neg (fun h ↦ hT h.1), mul_zero]
      rw [hFeq]
      simp only [map_zero, zero_mul, zero_add, map_mul, map_pow]
      ring
    · exfalso
      have hz : ∀ T : Finset (Fin 8), F.coeff (Multiaffine.squarefreeExponent T) = 0 := by
        intro T
        by_cases hT : T ⊆ {7}ᶜ
        · rcases hvq_parity_seven hF hFv hPP hT with h0 | h0
          · exact (mul_eq_zero.mp h0).resolve_left hβ
          · exact (mul_eq_zero.mp h0).resolve_left hα
        · exact hvq_coeff_zero_of_vars hFv (hvq_seven_mem_of_not_sub hT)
      apply hne
      rw [hvq_eq_zero_of_coeff hF hz, mul_zero]

end VertexPull

/-! ## Project-local Mathlib supplement — the vertex family with quartic content -/

section VertexClosed

private theorem hvq_vq_refl (f : Finset (Fin 8) → K) : VQOrbit f f :=
  ⟨1, one_ne_zero, Or.inl fun S _ ↦ by ring⟩

private theorem hvq_vq_congr {f b b' : Finset (Fin 8) → K} (h : VQOrbit f b)
    (hb : ∀ S ∈ quartSets, b' S = b S) : VQOrbit f b' := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨t, ht, Or.inl fun S hS ↦ by rw [hb S hS, h1 S hS]⟩
  · exact ⟨t, ht, Or.inr (Or.inl fun S hS ↦ by rw [hb S hS, h1 S hS])⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl fun S hS ↦ by rw [hb S hS, h1 S hS]))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr fun S hS ↦ by rw [hb S hS, h1 S hS]))⟩

private theorem hvq_vq_smul {f b : Finset (Fin 8) → K} (h : VQOrbit f b) {c : K} (hc : c ≠ 0) :
    VQOrbit f fun S ↦ c * b S := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inl fun S hS ↦ by dsimp only; rw [h1 S hS]; ring⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inl fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring)⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inr (Or.inl fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring))⟩
  · exact ⟨c * t, mul_ne_zero hc ht, Or.inr (Or.inr (Or.inr fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring))⟩

private theorem hvq_vq_rho {f b : Finset (Fin 8) → K} (h : VQOrbit f b) :
    VQOrbit f fun S ↦ b (S.image (Symmetry.gen 2)) := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl fun S hS ↦ h1 _ (hvq_image_mem hS)))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr fun S hS ↦ by
      dsimp only; rw [h1 _ (hvq_image_mem hS), hvq_chiS_rho]))⟩
  · exact ⟨t, ht, Or.inl fun S hS ↦ by
      dsimp only; rw [h1 _ (hvq_image_mem hS), hvq_image_image]⟩
  · exact ⟨t, ht, Or.inr (Or.inl fun S hS ↦ by
      dsimp only; rw [h1 _ (hvq_image_mem hS), hvq_chiS_rho, hvq_image_image])⟩

private theorem hvq_vq_negchi {f b : Finset (Fin 8) → K} (h : VQOrbit f b) :
    VQOrbit f fun S ↦ -(chiS S * b S) := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring)⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inl fun S hS ↦ ?_⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f S) * hvq_chiS_sq (K := K) S
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inl fun S hS ↦ ?_))⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f (S.image (Symmetry.gen 2))) * hvq_chiS_sq (K := K) S

/-- **Members of the vertex family are multi-affine**. Any field. Project-local. -/
theorem polyMA_of_vqFamily (f : Finset (Fin 8) → K) (R : MvPolynomial (Fin 8) K)
    (hR : vqFamily f R) : PolyMA R := by
  obtain ⟨b, _, rfl⟩ := hR
  exact polyMA_vertexQuart b

/-- Copy of the private `hvc_twist_C` (HomRedVertexCub). -/
private theorem hvq_twist_C {P P' : MvPolynomial (Fin 8) K}
    (h : twist checkerboard (evalP P) = evalP P') (c : K) :
    twist checkerboard (evalP (C c * P)) = evalP (C c * P') := by
  funext f
  have := congrFun h f
  simp only [twist, evalP, eval_mul, eval_C] at this ⊢
  rw [this]

private theorem hvq_cond {f b : Finset (Fin 8) → K} (hb : VQOrbit f b) (e : Bool) :
    ∃ b', VQOrbit f b' ∧ cond e (rename (Symmetry.gen 2) (vertexQuart b)) (vertexQuart b) =
      vertexQuart b' := by
  cases e
  · exact ⟨b, hb, rfl⟩
  · exact ⟨_, hvq_vq_rho hb, rename_vertexQuart b⟩

/-- **The vertex family with quartic content is twist-closed** (characteristic zero,
`QuartData f`). Uses only the image form of `signHom_pull_vertexQuart`. Project-local; one kind
of the reducible quintic list. -/
theorem twistClosed_vqFamily [CharZero K] {f : Finset (Fin 8) → K} (hf : QuartData f) :
    TwistClosed (vqFamily f) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hRP
  obtain ⟨b', hb', hsrc⟩ := hvq_cond hb e
  rw [hsrc] at hsign ht
  refine ⟨_, ⟨_, hvq_vq_negchi hb', rfl⟩, ?_⟩
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexQuart (quartData_of_vqOrbit hf hb') hg hκ hsign with
    ⟨h1, heq⟩ | ⟨h1, heq⟩
  · simp only at h1 heq
    subst h1
    simp only [gdet, zero_mul, sub_zero] at hg
    have hc : α ^ 5 * δ ^ 3 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hvq_twist_C (twist_vertexQuart b')] at ht
    refine ⟨κ * (α ^ 5 * δ ^ 3), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_vertexQuart _)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · simp only at h1 heq
    subst h1
    rw [heq, ← mul_assoc, ← C_mul, hvq_twist_C (twist_antiQuart b'), C_mul, mul_assoc,
      ← cubePull_vertexQuart_anti] at ht
    refine ⟨κ, hκ, false, (0, β, γ, 0), by simpa [gdet] using hg, ?_⟩
    rw [Bool.cond_false]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end VertexClosed

/-! ## Vertex quintics with quartic content modulo the declared relation -/

section VertexIff

private theorem hvq_vertexQuart_smul (c : K) (b : Finset (Fin 8) → K) :
    vertexQuart (fun S ↦ c * b S) = C c * vertexQuart b := by
  simp only [vertexQuart, quartPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]; ring

private theorem hvq_neg_vertexQuart (b : Finset (Fin 8) → K) (x : Fin 8 → K) :
    evalP (vertexQuart b) (fun j ↦ -x j) = -1 * evalP (vertexQuart b) x := by
  simp only [evalP, vertexQuart, quartPoly, map_mul, map_sum, eval_X, mul_sum, eval_C, map_prod]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prod_neg, hvq_card hS]
  ring

private theorem hvq_step_smul (b : Finset (Fin 8) → K) {c : K} (hc : c ≠ 0) :
    U0DeclEquiv (evalP (vertexQuart b)) (evalP (vertexQuart fun S ↦ c * b S)) := by
  rw [hvq_vertexQuart_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexQuart b),
    multiAffine_evalP (hvq_polyMA_C_mul (polyMA_vertexQuart b) c), Or.inl ⟨c, hc, ?_⟩⟩
  funext x
  simp [evalP]

private theorem hvq_step_rho (b : Finset (Fin 8) → K) :
    U0DeclEquiv (evalP (vertexQuart b))
      (evalP (vertexQuart fun S ↦ b (S.image (Symmetry.gen 2)))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexQuart b),
    multiAffine_evalP (polyMA_vertexQuart _),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_vertexQuart])))⟩

private theorem hvq_step_twist (b : Finset (Fin 8) → K) :
    U0DeclEquiv (evalP (vertexQuart b)) (evalP (vertexQuart fun S ↦ -(chiS S * b S))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexQuart b),
    multiAffine_evalP (polyMA_vertexQuart _),
    Or.inr (Or.inr (Or.inr ⟨(twist_vertexQuart b).symm, -1, by norm_num,
      hvq_neg_vertexQuart b⟩))⟩

private theorem hvq_vars_antiQuart (b : Finset (Fin 8) → K) : (antiQuart b).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S _ ↦ ?_)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (mem_sdiff.mp hs).1

/-- **Vertex quintics with quartic content modulo the declared relation** (characteristic zero):
for `QuartData f` and `QuartData f'`, `X₇ · Q_f` and `X₇ · Q_{f'}` are declared-equivalent iff
`VQOrbit f f'` (on the four-sets, a nonzero multiple of `f`, `χ · f`, `f ∘ ρ` or `χ · f ∘ ρ`).
No witness or GA hypothesis. Project-local; one kind of the reducible quintic list (vertex
kernel × quartic content), not a classification of reducible forms, not O2-complete, not a
BHCC statement. -/
theorem u0DeclEquiv_vertexQuart_iff [CharZero K] {f f' : Finset (Fin 8) → K} (hf : QuartData f)
    (hf' : QuartData f') :
    U0DeclEquiv (evalP (vertexQuart f)) (evalP (vertexQuart f')) ↔ VQOrbit f f' := by
  constructor
  · intro h
    obtain ⟨R, ⟨b, hb, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_vqFamily f)
      (twistClosed_vqFamily hf) ⟨f, hvq_vq_refl f, rfl⟩ h
    obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
    obtain ⟨b', hb', hsrc⟩ := hvq_cond hb e
    rw [hsrc] at hE
    have hdb := quartData_of_vqOrbit hf hb'
    have hsign : SignHom (evalP (C κ * cubePull (vertexQuart b') (fun _ ↦ g))) :=
      hE ▸ signHom_vertexQuart f'
    obtain ⟨S₀, hS₀, hq0⟩ := hf'
    obtain ⟨α, β, γ, δ⟩ := g
    rcases signHom_pull_vertexQuart hdb hg hκ hsign with ⟨h1, heq⟩ | ⟨h1, heq⟩
    · simp only at h1 heq
      subst h1
      simp only [gdet, zero_mul, sub_zero] at hg
      have hc : κ * (α ^ 5 * δ ^ 3) ≠ 0 := by
        simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
      rw [heq, ← mul_assoc, ← C_mul] at hE
      refine hvq_vq_congr (hvq_vq_smul hb' hc) fun S hS ↦ ?_
      show f' S = κ * (α ^ 5 * δ ^ 3) * b' S
      have e1 := congrArg
        (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (insert 7 S))) hE
      simp only [coeff_C_mul] at e1
      rwa [hvq_coeff_vertexQuart _ hS, hvq_coeff_vertexQuart _ hS] at e1
    · simp only at h1 heq
      subst h1
      rw [heq] at hE
      exfalso
      have e1 := congrArg
        (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (insert 7 S₀))) hE
      simp only [coeff_C_mul] at e1
      rw [hvq_coeff_vertexQuart _ hS₀,
        hvq_coeff_zero_of_vars (hvq_vars_antiQuart b') (mem_insert_self 7 S₀), mul_zero,
        mul_zero] at e1
      exact hq0 e1
  · rintro ⟨t, ht, h1 | h1 | h1 | h1⟩
    · rw [hvq_vertexQuart_congr h1]
      exact hvq_step_smul f ht
    · rw [hvq_vertexQuart_congr (f' := f') (f := fun S ↦ -t * (fun S ↦ -(chiS S * f S)) S)
        (fun S hS ↦ by rw [h1 S hS]; ring)]
      exact Relation.EqvGen.trans _ _ _ (hvq_step_twist f)
        (hvq_step_smul _ (neg_ne_zero.mpr ht))
    · rw [hvq_vertexQuart_congr (f := fun S ↦ t * (fun S ↦ f (S.image (Symmetry.gen 2))) S)
        (fun S hS ↦ h1 S hS)]
      exact Relation.EqvGen.trans _ _ _ (hvq_step_rho f) (hvq_step_smul _ ht)
    · rw [hvq_vertexQuart_congr (f' := f') (f := fun S ↦ -t * (fun S ↦ -(chiS S *
          (fun S ↦ f (S.image (Symmetry.gen 2))) S)) S) (fun S hS ↦ by rw [h1 S hS]; ring)]
      exact Relation.EqvGen.trans _ _ _ (hvq_step_rho f)
        (Relation.EqvGen.trans _ _ _ (hvq_step_twist _) (hvq_step_smul _ (neg_ne_zero.mpr ht)))

end VertexIff

/-! ## Generic agreement and a non-diagonal pull -/

section GA

private theorem hvq_baseFace (f : Finset (Fin 8) → K) :
    baseFace (quartPoly f) = C (f {0, 1, 2, 3}) * (X 0 * X 1 * X 2 * X 3) := by
  have hm : ({0, 1, 2, 3} : Finset (Fin 8)) ∈ quartSets := by decide
  rw [baseFace, quartPoly, map_sum, sum_eq_single ({0, 1, 2, 3} : Finset (Fin 8))]
  · simp [prod_insert, mul_assoc]
  · intro S hS hne
    obtain ⟨s, hsS, hs⟩ : ∃ s ∈ S, s ∉ ({0, 1, 2, 3} : Finset (Fin 8)) := by
      by_contra h
      push Not at h
      exact hne (eq_of_subset_of_card_le h (by rw [hvq_card hS]; decide))
    have h7 := hvq_sub hS hsS
    rw [map_mul, map_prod, prod_eq_zero hsS, mul_zero]
    fin_cases s <;> simp_all
  · intro h; exact absurd hm h

/-- **Generic agreement of vertex quintics with quartic content** (`K` infinite):
`GA (X₇ Q_f) ↔ f_{0,1,2,3} ≠ 0`. Not modulo the declared relation; project-local. -/
theorem genericAgree_vertexQuart_iff [Infinite K] (f : Finset (Fin 8) → K) :
    GenericAgree (evalP (vertexQuart f)) ↔ f {0, 1, 2, 3} ≠ 0 := by
  have h7 : (7 : Fin 8) ∉ (quartPoly f).vars := fun h ↦ by
    simpa using vars_quartPoly_subset f h
  rw [vertexQuart, mul_comm, genericAgree_mul_X_seven_iff h7 (hvq_polyMA_quartPoly f),
    hvq_baseFace]
  have hX : (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 8) K) ≠ 0 := by
    simp [X_ne_zero]
  constructor
  · intro h hc
    apply h
    rw [hc, C_0, zero_mul]
  · intro hc
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) hX

/-- Integer coefficients of `X₀ (X₁ - X₄) (X₂ - X₅) (X₃ - X₆)` on four-sets. -/
def hvqQz (S : Finset (Fin 8)) : ℤ :=
  if 7 ∉ S ∧ 0 ∈ S ∧ (1 ∈ S ↔ 4 ∉ S) ∧ (2 ∈ S ↔ 5 ∉ S) ∧ (3 ∈ S ↔ 6 ∉ S) then
    (-1) ^ (S ∩ {4, 5, 6}).card else 0

/-- **The coefficient vector of `X₀ (X₁ − X₄)(X₂ − X₅)(X₃ − X₆)`** on the four-sets: `±1` on the
eight sets `{0, a₁, a₂, a₃}`, `a_j ∈ {j, j+3}`, sign `(-1)^#{j : a_j = j+3}`, zero elsewhere.
Project-local (example showing that the rigidity datum need not be diagonal). -/
def quartEx (S : Finset (Fin 8)) : K := (hvqQz S : K)

private theorem hvq_qz_sum :
    ∀ W ∈ ({7}ᶜ : Finset (Fin 8)).powerset, 5 ≤ W.card →
      ∑ S ∈ quartSets with S ⊆ W, hvqQz S = 0 := by
  decide +kernel

private theorem hvq_quartE_quartEx {W : Finset (Fin 8)} (hW : W ⊆ {7}ᶜ) (h5 : 5 ≤ W.card) :
    quartE (quartEx (K := K)) W = 0 := by
  have := hvq_qz_sum W (mem_powerset.mpr hW) h5
  rw [quartE]
  simp only [quartEx]
  rw [← Int.cast_sum, this, Int.cast_zero]

/-- `quartEx` takes the value `1` at `{0, 1, 2, 3}`. -/
theorem quartEx_base : (quartEx {0, 1, 2, 3} : K) = 1 := by
  rw [quartEx]
  have : hvqQz {0, 1, 2, 3} = 1 := by decide
  rw [this, Int.cast_one]

/-- **The datum need not be diagonal**: for every `γ`,
`cubePull (X₇ Q_{quartEx}) (1, 0, γ, 1) = X₇ Q_{quartEx}`. Any field. Project-local. -/
theorem cubePull_vertexQuart_quartEx (γ : K) :
    cubePull (vertexQuart quartEx) (fun _ ↦ (1, 0, γ, 1)) = vertexQuart (quartEx (K := K)) := by
  rw [cubePull_vertexQuart_facePull]
  have hFeq : facePull {7}ᶜ (fun _ ↦ ((1 : K), (0 : K), γ, (1 : K))) (quartPoly quartEx) =
      quartPoly quartEx := by
    rw [← sub_eq_zero]
    refine hvq_eq_zero_of_coeff (fun v ↦ (degreeOf_sub_le v _ _).trans
      (max_le (polyMA_facePull _ _ _ v) (hvq_polyMA_quartPoly _ v))) fun T ↦ ?_
    rw [coeff_sub, coeff_quartPoly, sub_eq_zero]
    by_cases hT : T ⊆ {7}ᶜ
    · rw [coeff_facePull_quartPoly_b0 _ 1 γ 1 hT]
      by_cases h4 : T.card = 4
      · have hm : T ∈ quartSets := mem_powersetCard.mpr ⟨hT, h4⟩
        rw [if_pos hm, quartE_of_mem _ hm, h4]
        ring
      rw [if_neg (fun hm ↦ h4 (hvq_card hm))]
      by_cases hlt : T.card < 4
      · rw [quartE_of_card_lt _ hlt, mul_zero]
      · rw [hvq_quartE_quartEx hT (by omega), mul_zero]
    · rw [hvq_coeff_zero_of_vars (vars_facePull_subset _ _ _) (hvq_seven_mem_of_not_sub hT),
        if_neg (fun hm ↦ hT (hvq_sub hm))]
  rw [hFeq, vertexQuart]
  simp

/-- **The example is generically agreeing** (`K` infinite). Project-local. -/
theorem genericAgree_vertexQuart_quartEx [Infinite K] :
    GenericAgree (evalP (vertexQuart (quartEx (K := K)))) := by
  rw [genericAgree_vertexQuart_iff, quartEx_base]
  exact one_ne_zero

end GA

end

end IntegrableSystems.CubeType.HomRedVertexQuart
