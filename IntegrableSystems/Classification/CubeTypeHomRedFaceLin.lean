module

public import IntegrableSystems.Classification.CubeTypeHomRedEdgeBare
public import IntegrableSystems.Classification.CubeTypeHomRedSqLinMir
public import IntegrableSystems.Classification.CubeTypeHomRedLinWitness
public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace
public import IntegrableSystems.Classification.CubeTypeN2Linear
public import IntegrableSystems.Classification.CubeTypeDeclSound
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# The bare face-linear kernel and its inverse

Blueprint chapter `Classification_CubeTypeHomRedFaceLin` (queue Q18, O2-E (b2)).

* `cubMir k r = faceCub k r · X_{mirSet k}` (kind C×4, the inverse of the bare face-linear form
  `faceLin k r`, kind L×0), `antiLinPoly b = ∑ b_s X_{{s}ᶜ}` and the family `flFamily`.
* `cubMir_eq_sum`, `antiLinPoly_faceVec`, `polyMA_cubMir`, `cubePull_faceLin_anti`,
  `cubePull_cubMir_anti`: basic identities (any field).
* `genericAgree_faceLin_iff` (`K` infinite), `faceLin_eq_bareEdge_one`, `faceLin_eq_bareEdge_two`,
  `faceLin_eq_X_seven`: generic agreement and the zero patterns.
* `signHom_pull_linPoly`, `signHom_pull_faceLin` (characteristic zero): sign-homogeneous pullbacks
  of a linear form with an absent slot are `c · linPoly b` or `c · antiLinPoly b`.
* `signHom_faceLin`, `twist_C_faceLin`, `twist_C_cubMir`, `rename_rho_faceLin`, `rename_rho_cubMir`,
  `polyMA_of_flFamily`, `twistClosed_flFamily`; headline `u0DeclEquiv_faceLin_iff`
  (characteristic zero, all `rᵢ, r'ᵢ ≠ 0`; the right side of `u0DeclEquiv_faceCub_iff`).
* `exists_mobiusPoleWitness_faceLin`, `u0DeclEquiv_faceLin_cubMir`, `genericAgree_cubMir_of_faceLin`
  (`K` infinite), `u0DeclEquiv_faceLin_cubMir_iff`, `u0DeclEquiv_cubMir_iff` (characteristic zero).
* `not_u0DeclEquiv_faceLin_bareEdge`, `not_u0DeclEquiv_faceLin_X_seven` (characteristic zero).
* `genericAgree_cubMir_iff` (`K` infinite, all `rᵢ ≠ 0`): `GA (cubMir k r) ↔ r₀ r₃ = r₁ r₂`.

Scope: one kind of the reducible list; not a classification of reducible forms, not O2-complete,
not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedFaceLin

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedDecl (mono cubePull_mono polyMA_mono)
open IntegrableSystems.CubeType.HomRedSqLinLow (mirSet)
open IntegrableSystems.CubeType.HomRedSqLinMir (mirSet_compl)
open IntegrableSystems.CubeType.HomRedEdgeBare (bareEdge)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the bare face-linear kernel: definitions -/

section Defs

/-- **The inverse of the bare face-linear kernel** `faceCub k r · X_{mirSet k}` (kind C×4,
degree seven). Project-local (Q18). -/
def cubMir (k : Fin 3) (r : Fin 4 → K) : MvPolynomial (Fin 8) K := faceCub k r * mono (mirSet k)

/-- **The anti-linear form** `∑_s b_s X_{{s}ᶜ}` (the inverse shape of `linPoly b`).
Project-local (Q18). -/
def antiLinPoly (b : Fin 8 → K) : MvPolynomial (Fin 8) K := ∑ s, C (b s) * mono ({s}ᶜ)

private theorem hfl_mono_eq (S : Finset (Fin 8)) :
    (mono S : MvPolynomial (Fin 8) K) = monomial (Multiaffine.squarefreeExponent S) 1 := by
  rw [mono, Multiaffine.prod_X_eq_monomial]

private theorem hfl_coeff_mono (S T : Finset (Fin 8)) :
    (mono S : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent T) =
      if S = T then 1 else 0 := by
  simp only [hfl_mono_eq, coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hfl_mono_single (s : Fin 8) : (mono {s} : MvPolynomial (Fin 8) K) = X s := by
  rw [mono, prod_singleton]

private theorem hfl_linPoly_eq (b : Fin 8 → K) : linPoly b = ∑ s, C (b s) * mono {s} := by
  simp only [linPoly, hfl_mono_single]

/-- Squarefree coefficients of `linPoly b`. -/
private theorem hfl_coeff_linPoly (b : Fin 8 → K) (T : Finset (Fin 8)) :
    (linPoly b).coeff (Multiaffine.squarefreeExponent T) = ∑ s, if {s} = T then b s else 0 := by
  rw [hfl_linPoly_eq, coeff_sum]
  simp only [coeff_C_mul, hfl_coeff_mono, mul_ite, mul_one, mul_zero]

/-- Squarefree coefficients of `antiLinPoly b`. -/
private theorem hfl_coeff_antiLinPoly (b : Fin 8 → K) (T : Finset (Fin 8)) :
    (antiLinPoly b).coeff (Multiaffine.squarefreeExponent T) =
      ∑ s, if {s}ᶜ = T then b s else 0 := by
  rw [antiLinPoly, coeff_sum]
  simp only [coeff_C_mul, hfl_coeff_mono, mul_ite, mul_one, mul_zero]

private theorem hfl_coeff_linPoly_single (b : Fin 8 → K) (s : Fin 8) :
    (linPoly b).coeff (Multiaffine.squarefreeExponent {s}) = b s := by
  rw [hfl_coeff_linPoly, Fintype.sum_eq_single s]
  · simp
  · intro t ht; simp [ht]

private theorem hfl_coeff_antiLinPoly_compl (b : Fin 8 → K) (s : Fin 8) :
    (antiLinPoly b).coeff (Multiaffine.squarefreeExponent {s}ᶜ) = b s := by
  rw [hfl_coeff_antiLinPoly, Fintype.sum_eq_single s]
  · simp
  · intro t ht; simp [ht]

/-- A sum of scaled squarefree monomials is multi-affine. -/
private theorem hfl_polyMA_sum_mono (c : Fin 8 → K) (S : Fin 8 → Finset (Fin 8)) :
    PolyMA (∑ s, C (c s) * (mono (S s) : MvPolynomial (Fin 8) K)) := fun v ↦ by
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  exact (degreeOf_C_mul_le _ v _).trans (polyMA_mono _ v)

private theorem hfl_polyMA_linPoly (b : Fin 8 → K) : PolyMA (linPoly b) := by
  rw [hfl_linPoly_eq]; exact hfl_polyMA_sum_mono _ _

private theorem hfl_polyMA_antiLinPoly (b : Fin 8 → K) : PolyMA (antiLinPoly b) :=
  hfl_polyMA_sum_mono _ _

private theorem hfl_polyMA_faceLin (k : Fin 3) (r : Fin 4 → K) : PolyMA (faceLin k r) :=
  hfl_polyMA_linPoly _

private theorem hfl_sqEmb_injective (k : Fin 3) : Injective (sqEmb k) := by
  fin_cases k <;> decide

private theorem hfl_union (k : Fin 3) (i : Fin 4) :
    ((univ.erase i).image (sqEmb k) ∪ mirSet k : Finset (Fin 8)) = {sqEmb k i}ᶜ := by
  revert k i; decide

private theorem hfl_disj (k : Fin 3) (i : Fin 4) :
    Disjoint ((univ.erase i).image (sqEmb k)) (mirSet k) := by
  revert k i; decide

/-- **The inverse kind as a sum of co-singleton monomials**:
`cubMir k r = ∑ᵢ rᵢ X_{{sqEmb k i}ᶜ}`. Any field. Project-local (Q18). -/
theorem cubMir_eq_sum (k : Fin 3) (r : Fin 4 → K) :
    cubMir k r = ∑ i, C (r i) * mono ({sqEmb k i}ᶜ) := by
  rw [cubMir, faceCub, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← hfl_union k i]
  simp only [mono]
  rw [prod_union (hfl_disj k i), prod_image fun x _ y _ h ↦ hfl_sqEmb_injective k h]

/-- **The anti-linear form of the face vector is the inverse kind**:
`antiLinPoly (faceVec k r) = cubMir k r`. Any field. Project-local (Q18). -/
theorem antiLinPoly_faceVec (k : Fin 3) (r : Fin 4 → K) :
    antiLinPoly (faceVec k r) = cubMir k r := by
  rw [cubMir_eq_sum, antiLinPoly]
  fin_cases k <;> simp [faceVec, Fin.sum_univ_eight, Fin.sum_univ_four, sqEmb]

/-- **The inverse kind is multi-affine**. Any field. Project-local (Q18). -/
theorem polyMA_cubMir (k : Fin 3) (r : Fin 4 → K) : PolyMA (cubMir k r) := by
  rw [← antiLinPoly_faceVec]; exact hfl_polyMA_antiLinPoly _

/-- Cube pullbacks commute with finite sums. -/
private theorem hfl_cubePull_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin 8) K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (∑ i ∈ s, P i) μ = ∑ i ∈ s, cubePull (P i) μ := by
  simp only [cubePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

/-- **The pullback of a linear form by a common datum**. -/
private theorem hfl_cubePull_linPoly (b : Fin 8 → K) (α β γ δ : K) :
    cubePull (linPoly b) (fun _ ↦ (α, β, γ, δ)) =
      ∑ s, C (b s) * ((C α * X s + C β) * ∏ k ∈ ({s}ᶜ : Finset (Fin 8)), (C γ * X k + C δ)) := by
  rw [hfl_linPoly_eq, hfl_cubePull_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [cubePull_C_mul, cubePull_mono, prod_singleton]

private theorem hfl_card_compl1 (k : Fin 8) : ({k}ᶜ : Finset (Fin 8)).card = 7 := by
  rw [card_compl, card_singleton]; rfl

private theorem hfl_prod_anti (S : Finset (Fin 8)) (γ : K) :
    ∏ k ∈ S, (C γ * X k + C 0 : MvPolynomial (Fin 8) K) = C γ ^ S.card * mono S := by
  simp only [map_zero, add_zero]
  rw [prod_mul_distrib, prod_const, mono]

private theorem hfl_mono_univ (s : Fin 8) :
    (X s * mono ({s}ᶜ) : MvPolynomial (Fin 8) K) = mono univ := by
  rw [mono, mono, compl_singleton, mul_prod_erase univ (fun k ↦ (X k : MvPolynomial (Fin 8) K))
    (mem_univ s)]

/-- **The pullback of a linear form with `δ = 0`**:
`γ⁷ (α (∑ b) X_univ + β · antiLinPoly b)`. -/
private theorem hfl_cubePull_linPoly_d0 (b : Fin 8 → K) (α β γ : K) :
    cubePull (linPoly b) (fun _ ↦ (α, β, γ, 0)) =
      C (γ ^ 7) * (C (α * ∑ s, b s) * mono univ + C β * antiLinPoly b) := by
  rw [hfl_cubePull_linPoly, antiLinPoly]
  simp only [map_mul, map_sum, mul_sum, sum_mul, ← sum_add_distrib, mul_add]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [hfl_prod_anti, hfl_card_compl1, ← hfl_mono_univ s]
  simp only [map_pow]
  ring

/-- **The pullback of a linear form with `γ = 0`**: `δ⁷ (α · linPoly b + β ∑ b)`. -/
private theorem hfl_cubePull_linPoly_c0 (b : Fin 8 → K) (α β δ : K) :
    cubePull (linPoly b) (fun _ ↦ (α, β, 0, δ)) =
      C (δ ^ 7) * (C α * linPoly b + C (β * ∑ s, b s)) := by
  rw [hfl_cubePull_linPoly, linPoly]
  simp only [map_mul, map_sum, mul_sum, ← sum_add_distrib, mul_add]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [map_zero, zero_mul, zero_add, prod_const, hfl_card_compl1, map_pow]
  ring

/-- Anti-diagonal pullback of a linear form. -/
private theorem hfl_cubePull_linPoly_anti (b : Fin 8 → K) (β γ : K) :
    cubePull (linPoly b) (fun _ ↦ (0, β, γ, 0)) = C (β * γ ^ 7) * antiLinPoly b := by
  rw [hfl_cubePull_linPoly_d0]
  simp only [zero_mul, map_zero, zero_add, map_mul, map_pow]
  ring

/-- Anti-diagonal pullback of an anti-linear form. -/
private theorem hfl_cubePull_antiLinPoly_anti (b : Fin 8 → K) (β γ : K) :
    cubePull (antiLinPoly b) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 7 * γ) * linPoly b := by
  rw [antiLinPoly, hfl_cubePull_sum, linPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [cubePull_C_mul, cubePull_mono, compl_compl, prod_singleton]
  simp only [map_zero, zero_mul, zero_add, add_zero, prod_const, hfl_card_compl1, map_mul,
    map_pow]
  ring

/-- **Anti-diagonal pullback of the bare face-linear kernel**:
`cubePull (faceLin k r) (0, β, γ, 0) = β γ⁷ · cubMir k r`. Any field. Project-local (Q18). -/
theorem cubePull_faceLin_anti (k : Fin 3) (r : Fin 4 → K) (β γ : K) :
    cubePull (faceLin k r) (fun _ ↦ (0, β, γ, 0)) = C (β * γ ^ 7) * cubMir k r := by
  rw [faceLin, hfl_cubePull_linPoly_anti, antiLinPoly_faceVec]

/-- **Anti-diagonal pullback of the inverse kind**:
`cubePull (cubMir k r) (0, β, γ, 0) = β⁷ γ · faceLin k r`. Any field. Project-local (Q18). -/
theorem cubePull_cubMir_anti (k : Fin 3) (r : Fin 4 → K) (β γ : K) :
    cubePull (cubMir k r) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 7 * γ) * faceLin k r := by
  rw [← antiLinPoly_faceVec, hfl_cubePull_antiLinPoly_anti, faceLin]

/-- Copy of the private `hslm_rankOne_iff` (HomRedSqLinMir). -/
private theorem hfl_rankOne_iff (k : Fin 3) (r : Fin 4 → K) :
    RankOne (faceVec k r) ↔ r 0 * r 3 = r 1 * r 2 := by
  fin_cases k <;> simp [RankOne, faceVec]

private theorem hfl_faceVec_seven (k : Fin 3) (r : Fin 4 → K) : faceVec k r 7 = r 3 := by
  fin_cases k <;> rfl

/-- **Generic agreement of the bare face-linear kernel** (`K` infinite):
`GenericAgree (faceLin k r) ↔ r₃ ≠ 0 ∧ r₀ r₃ = r₁ r₂`. Project-local (Q18). -/
theorem genericAgree_faceLin_iff [Infinite K] (k : Fin 3) (r : Fin 4 → K) :
    GenericAgree (evalP (faceLin k r)) ↔ r 3 ≠ 0 ∧ r 0 * r 3 = r 1 * r 2 := by
  rw [faceLin, evalP_linPoly, genericAgree_linear_iff, hfl_rankOne_iff, hfl_faceVec_seven]

/-- **Zero pattern `r₀ = r₂ = 0`**: `faceLin k r = r₃ · bareEdge (sqEmb k 1) (r₁ / r₃)`. Any field.
Project-local (Q18). -/
theorem faceLin_eq_bareEdge_one (k : Fin 3) {r : Fin 4 → K} (h0 : r 0 = 0) (h2 : r 2 = 0)
    (h3 : r 3 ≠ 0) : faceLin k r = C (r 3) * bareEdge (sqEmb k 1) (r 1 / r 3) := by
  have e : (C (r 3) * C (r 1 / r 3) : MvPolynomial (Fin 8) K) = C (r 1) := by
    rw [← C_mul, mul_div_cancel₀ _ h3]
  fin_cases k <;>
    simp [faceLin, linPoly, faceVec, Fin.sum_univ_eight, bareEdge, sqEmb, h0, h2, mul_add,
      ← mul_assoc, e]

/-- **Zero pattern `r₀ = r₁ = 0`**: `faceLin k r = r₃ · bareEdge (sqEmb k 2) (r₂ / r₃)`. Any field.
Project-local (Q18). -/
theorem faceLin_eq_bareEdge_two (k : Fin 3) {r : Fin 4 → K} (h0 : r 0 = 0) (h1 : r 1 = 0)
    (h3 : r 3 ≠ 0) : faceLin k r = C (r 3) * bareEdge (sqEmb k 2) (r 2 / r 3) := by
  have e : (C (r 3) * C (r 2 / r 3) : MvPolynomial (Fin 8) K) = C (r 2) := by
    rw [← C_mul, mul_div_cancel₀ _ h3]
  fin_cases k <;>
    simp [faceLin, linPoly, faceVec, Fin.sum_univ_eight, bareEdge, sqEmb, h0, h1, mul_add,
      ← mul_assoc, e]

/-- **Zero pattern `r₀ = r₁ = r₂ = 0`**: `faceLin k r = r₃ · X₇`. Any field. Project-local (Q18). -/
theorem faceLin_eq_X_seven (k : Fin 3) {r : Fin 4 → K} (h0 : r 0 = 0) (h1 : r 1 = 0)
    (h2 : r 2 = 0) : faceLin k r = C (r 3) * X 7 := by
  fin_cases k <;> simp [faceLin, linPoly, faceVec, Fin.sum_univ_eight, h0, h1, h2]

end Defs

/-! ## Project-local Mathlib supplement — sign-homogeneous pullbacks of a linear form -/

section Shapes

open IntegrableSystems.CubeType.HomRedLinPull (parityPure_of_signHom parityPure_C_mul_iff)

private theorem hfl_univ_ne_compl (s : Fin 8) : (univ : Finset (Fin 8)) ≠ {s}ᶜ := by
  intro h
  have := mem_univ s
  rw [h] at this
  simp at this

private theorem hfl_coeff_linPoly_empty (b : Fin 8 → K) :
    (linPoly b).coeff (Multiaffine.squarefreeExponent ∅) = 0 := by
  rw [hfl_coeff_linPoly]
  exact sum_eq_zero fun s _ ↦ ite_eq_right (singleton_ne_empty s)

private theorem hfl_coeff_antiLinPoly_univ (b : Fin 8 → K) :
    (antiLinPoly b).coeff (Multiaffine.squarefreeExponent univ) = 0 := by
  rw [hfl_coeff_antiLinPoly]
  exact sum_eq_zero fun s _ ↦ ite_eq_right (hfl_univ_ne_compl s).symm

private theorem hfl_coeff_add (m : Fin 8 →₀ ℕ) (p q : MvPolynomial (Fin 8) K) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

private theorem hfl_mono_empty :(mono ∅ : MvPolynomial (Fin 8) K) = 1 := by
  rw [mono, prod_empty]

private theorem hfl_coeff_c0 (b : Fin 8 → K) (α β δ : K) (T : Finset (Fin 8)) :
    (cubePull (linPoly b) (fun _ ↦ (α, β, 0, δ))).coeff (Multiaffine.squarefreeExponent T) =
      δ ^ 7 * (α * (linPoly b).coeff (Multiaffine.squarefreeExponent T) +
        β * (∑ s, b s) * if ∅ = T then 1 else 0) := by
  rw [hfl_cubePull_linPoly_c0, ← mul_one (C (β * ∑ s, b s)), ← hfl_mono_empty, coeff_C_mul,
    hfl_coeff_add, coeff_C_mul, coeff_C_mul, hfl_coeff_mono]

private theorem hfl_coeff_d0 (b : Fin 8 → K) (α β γ : K) (T : Finset (Fin 8)) :
    (cubePull (linPoly b) (fun _ ↦ (α, β, γ, 0))).coeff (Multiaffine.squarefreeExponent T) =
      γ ^ 7 * (α * (∑ s, b s) * (if univ = T then 1 else 0) +
        β * (antiLinPoly b).coeff (Multiaffine.squarefreeExponent T)) := by
  rw [hfl_cubePull_linPoly_d0, coeff_C_mul, hfl_coeff_add, coeff_C_mul, coeff_C_mul,
    hfl_coeff_mono]

/-- **Sign-homogeneous pullbacks of a linear form with an absent slot** (characteristic zero): if
`b ≠ 0`, `b z = 0`, `gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (linPoly b) g` is sign-homogeneous,
the pullback is `c · linPoly b` or `c · antiLinPoly b` with `c ≠ 0`. Project-local (Q18); not
O2-complete, not BHCC. -/
theorem signHom_pull_linPoly [CharZero K] {b : Fin 8 → K} (hb : b ≠ 0) {z : Fin 8} (hz : b z = 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (linPoly b) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (linPoly b) (fun _ ↦ g) = C c * linPoly b ∨
      cubePull (linPoly b) (fun _ ↦ g) = C c * antiLinPoly b) := by
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hb
  replace hs₀ : b s₀ ≠ 0 := hs₀
  have hne : linPoly b ≠ 0 := by
    intro h
    have := hfl_coeff_linPoly_single b s₀
    rw [h] at this
    exact hs₀ (by simpa using this.symm)
  have habs : ∀ S : Finset (Fin 8), z ∈ S →
      (linPoly b).coeff (Multiaffine.squarefreeExponent S) = 0 := by
    intro S hS
    rw [hfl_coeff_linPoly]
    refine sum_eq_zero fun s _ ↦ ?_
    split_ifs with h
    · rw [← h, mem_singleton] at hS
      rw [← hS]; exact hz
    · rfl
  have hcd := c_eq_zero_or_d_eq_zero_of_signHom (hfl_polyMA_linPoly b) hne habs hg hκ hs
  have hMA : PolyMA (C κ * cubePull (linPoly b) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg hcd
  rcases hcd with rfl | rfl
  · have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hB : β * ∑ s, b s = 0 := by
      by_contra hB
      have := hPP {s₀} ∅
        (by rw [hfl_coeff_c0, hfl_coeff_linPoly_single,
              ite_eq_right (singleton_ne_empty s₀).symm]
            simp [hα, hδ, hs₀])
        (by rw [hfl_coeff_c0, hfl_coeff_linPoly_empty, ite_eq_left rfl]
            simp only [mul_zero, zero_add, mul_one]
            exact mul_ne_zero (pow_ne_zero _ hδ) hB)
      rw [card_singleton, card_empty] at this
      exact absurd this (by decide)
    refine ⟨α * δ ^ 7, mul_ne_zero hα (pow_ne_zero _ hδ), Or.inl ?_⟩
    rw [hfl_cubePull_linPoly_c0, hB, map_zero, add_zero, ← mul_assoc, ← C_mul, mul_comm α]
  · have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hB : α * ∑ s, b s = 0 := by
      by_contra hB
      have := hPP univ {s₀}ᶜ
        (by rw [hfl_coeff_d0, hfl_coeff_antiLinPoly_univ, ite_eq_left rfl]
            simp only [mul_zero, add_zero, mul_one]
            exact mul_ne_zero (pow_ne_zero _ hγ) hB)
        (by rw [hfl_coeff_d0, hfl_coeff_antiLinPoly_compl,
              ite_eq_right (hfl_univ_ne_compl s₀)]
            simp [hβ, hγ, hs₀])
      rw [card_univ, Fintype.card_fin, hfl_card_compl1] at this
      exact absurd this (by decide)
    refine ⟨β * γ ^ 7, mul_ne_zero hβ (pow_ne_zero _ hγ), Or.inr ?_⟩
    rw [hfl_cubePull_linPoly_d0, hB, map_zero, zero_mul, zero_add, ← mul_assoc, ← C_mul,
      mul_comm β]

private theorem hfl_faceVec_sqEmb (k : Fin 3) (r : Fin 4 → K) (i : Fin 4) :
    faceVec k r (sqEmb k i) = r i := by
  fin_cases k <;> fin_cases i <;> rfl

private theorem hfl_faceVec_zero (k : Fin 3) (r : Fin 4 → K) : faceVec k r 0 = 0 := by
  fin_cases k <;> rfl

private theorem hfl_faceVec_ne_zero (k : Fin 3) {r : Fin 4 → K} (hr : r ≠ 0) : faceVec k r ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
  intro h
  have := hfl_faceVec_sqEmb k r i
  rw [h] at this
  exact hi (by simpa using this.symm)

/-- **Sign-homogeneous pullbacks of the bare face-linear kernel** (characteristic zero, `r ≠ 0`):
the pullback is `c · faceLin k r` or `c · cubMir k r` with `c ≠ 0`. Project-local (Q18); not
O2-complete, not BHCC. -/
theorem signHom_pull_faceLin [CharZero K] {k : Fin 3} {r : Fin 4 → K} (hr : r ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (faceLin k r) (fun _ ↦ g)))) :
    ∃ c : K, c ≠ 0 ∧ (cubePull (faceLin k r) (fun _ ↦ g) = C c * faceLin k r ∨
      cubePull (faceLin k r) (fun _ ↦ g) = C c * cubMir k r) := by
  rw [← antiLinPoly_faceVec]
  exact signHom_pull_linPoly (hfl_faceVec_ne_zero k hr) (hfl_faceVec_zero k r) hg hκ hs

end Shapes

/-! ## Project-local Mathlib supplement — the twist-closed bare face-linear family -/

section Closed

/-- **The bare face-linear kernel is sign-homogeneous** (`ε = -1`). Project-local (Q18). -/
theorem signHom_faceLin (k : Fin 3) (r : Fin 4 → K) : SignHom (evalP (faceLin k r)) :=
  ⟨-1, fun f ↦ by simp [evalP, faceLin, linPoly, mul_neg, sum_neg_distrib]⟩

private theorem hfl_checker_sq (s : Fin 8) : (checkerboard s : K) * checkerboard s = 1 := by
  fin_cases s <;> simp [checkerboard]

private theorem hfl_prod_checker_compl (s : Fin 8) :
    ∏ k ∈ ({s}ᶜ : Finset (Fin 8)), (checkerboard k : K) = checkerboard s := by
  have h := mul_prod_erase univ (fun k ↦ (checkerboard k : K)) (mem_univ s)
  have h1 : ∏ k, (checkerboard k : K) = 1 := by
    simp [Fin.prod_univ_eight, checkerboard]
  rw [h1, ← compl_singleton] at h
  calc ∏ k ∈ ({s}ᶜ : Finset (Fin 8)), (checkerboard k : K)
      = (checkerboard s * checkerboard s) * ∏ k ∈ ({s}ᶜ : Finset (Fin 8)), (checkerboard k : K) := by
        rw [hfl_checker_sq, one_mul]
    _ = checkerboard s := by rw [mul_assoc, h, mul_one]

private theorem hfl_eval_linPoly_twist (b f : Fin 8 → K) :
    eval (fun j ↦ checkerboard j * f j) (linPoly b) =
      eval f (linPoly fun s ↦ checkerboard s * b s) := by
  simp only [linPoly, map_sum, map_mul, eval_C, eval_X]
  exact sum_congr rfl fun s _ ↦ by ring

private theorem hfl_eval_antiLinPoly_twist (b f : Fin 8 → K) :
    eval (fun j ↦ checkerboard j * f j) (antiLinPoly b) =
      eval f (antiLinPoly fun s ↦ checkerboard s * b s) := by
  simp only [antiLinPoly, mono, map_sum, map_mul, map_prod, eval_C, eval_X, prod_mul_distrib,
    hfl_prod_checker_compl]
  exact sum_congr rfl fun s _ ↦ by ring

private theorem hfl_faceVec_cubSgn (k : Fin 3) (r : Fin 4 → K) :
    (fun s ↦ checkerboard s * faceVec k r s) = faceVec k (cubSgn r) := by
  funext s
  fin_cases k <;> fin_cases s <;> simp [faceVec, cubSgn, checkerboard]

/-- **The checkerboard twist of a scaled bare face-linear kernel**:
`twist χ (c · faceLin k r) = c · faceLin k (cubSgn r)`. Any field. Project-local (Q18). -/
theorem twist_C_faceLin (k : Fin 3) (r : Fin 4 → K) (c : K) :
    twist checkerboard (evalP (C c * faceLin k r)) = evalP (C c * faceLin k (cubSgn r)) := by
  funext f
  simp only [twist, evalP, map_mul, eval_C, faceLin]
  rw [hfl_eval_linPoly_twist, hfl_faceVec_cubSgn]

/-- **The checkerboard twist of a scaled inverse kind**:
`twist χ (c · cubMir k r) = c · cubMir k (cubSgn r)`. Any field. Project-local (Q18). -/
theorem twist_C_cubMir (k : Fin 3) (r : Fin 4 → K) (c : K) :
    twist checkerboard (evalP (C c * cubMir k r)) = evalP (C c * cubMir k (cubSgn r)) := by
  funext f
  simp only [twist, evalP, map_mul, eval_C, ← antiLinPoly_faceVec]
  rw [hfl_eval_antiLinPoly_twist, hfl_faceVec_cubSgn]

/-- **The reversal on bare face-linear kernels**:
`rename ρ (faceLin k r) = faceLin (rhoSq k) (r ∘ swap 1 2)`. Any field. Project-local (Q18). -/
theorem rename_rho_faceLin (k : Fin 3) (r : Fin 4 → K) :
    rename (Symmetry.gen 2) (faceLin k r) = faceLin (rhoSq k) (r ∘ Equiv.swap 1 2) := by
  fin_cases k <;>
    simp [faceLin, linPoly, faceVec, Fin.sum_univ_eight, rhoSq, Symmetry.gen, Symmetry.genFun,
      Equiv.swap_apply_of_ne_of_ne] <;> ring

private theorem hfl_image_mirSet (k : Fin 3) :
    (mirSet k).image (Symmetry.gen 2) = mirSet (rhoSq k) := by
  fin_cases k <;> decide

/-- **The reversal on the inverse kind**:
`rename ρ (cubMir k r) = cubMir (rhoSq k) (r ∘ swap 1 2)`. Any field. Project-local (Q18). -/
theorem rename_rho_cubMir (k : Fin 3) (r : Fin 4 → K) :
    rename (Symmetry.gen 2) (cubMir k r) = cubMir (rhoSq k) (r ∘ Equiv.swap 1 2) := by
  rw [cubMir, map_mul, rename_rho_faceCub, HomRedDecl.rename_mono, hfl_image_mirSet, cubMir]

/-- **The bare face-linear family** of `(k, r)`: the kernels `faceLin k' s` with
`CubAlt k r k' s` (scalar-free). Project-local (Q18). -/
def flFamily (k : Fin 3) (r : Fin 4 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ k' s, CubAlt k r k' s ∧ R = faceLin k' s

/-- **Members of the bare face-linear family are multi-affine**. Project-local (Q18). -/
theorem polyMA_of_flFamily (k : Fin 3) (r : Fin 4 → K) (R : MvPolynomial (Fin 8) K)
    (hR : flFamily k r R) : PolyMA R := by
  obtain ⟨k', s, -, rfl⟩ := hR
  exact hfl_polyMA_faceLin k' s

/-- Copy of the private `hdf_cubSgn_cubSgn` (HomogeneousDeclFace). -/
private theorem hfl_cubSgn_cubSgn (r : Fin 4 → K) : cubSgn (cubSgn r) = r := by
  funext i; fin_cases i <;> simp [cubSgn]

/-- Copy of the private `hdf_cubSgn_comm` (HomogeneousDeclFace). -/
private theorem hfl_cubSgn_comm (r : Fin 4 → K) :
    cubSgn r ∘ Equiv.swap 1 2 = cubSgn (r ∘ Equiv.swap 1 2) := by
  funext i; fin_cases i <;> simp [cubSgn, Equiv.swap_apply_of_ne_of_ne]

/-- Copy of the private `hdf_cubSgn_swap` (HomogeneousDeclFace). -/
private theorem hfl_cubSgn_swap (r : Fin 4 → K) :
    cubSgn (r ∘ Equiv.swap 1 2) ∘ Equiv.swap 1 2 = cubSgn r := by
  rw [← hfl_cubSgn_comm]
  funext i; simp [Equiv.swap_apply_self]

omit [Field K] in
/-- Copy of the private `hdf_swap_swap` (HomogeneousDeclFace). -/
private theorem hfl_swap_swap (r : Fin 4 → K) : (r ∘ Equiv.swap 1 2) ∘ Equiv.swap 1 2 = r := by
  funext i; simp [Equiv.swap_apply_self]

/-- Copy of the private `hdf_cubAlt_ne_zero` (HomogeneousDeclFace). -/
private theorem hfl_cubAlt_ne_zero {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) {k' : Fin 3}
    {s : Fin 4 → K} (hA : CubAlt k r k' s) (i : Fin 4) : s i ≠ 0 := by
  rcases hA with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> fin_cases i <;> simp [cubSgn, hr]

/-- Copy of the private `hdf_cubAlt_sgn` (HomogeneousDeclFace). -/
private theorem hfl_cubAlt_sgn {k : Fin 3} {r : Fin 4 → K} {k' : Fin 3} {s : Fin 4 → K}
    (hA : CubAlt k r k' s) : CubAlt k r k' (cubSgn s) := by
  rcases hA with ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩
  · exact Or.inl ⟨h, Or.inr rfl⟩
  · exact Or.inl ⟨h, Or.inl (hfl_cubSgn_cubSgn r)⟩
  · exact Or.inr ⟨h, Or.inr rfl⟩
  · exact Or.inr ⟨h, Or.inl (hfl_cubSgn_cubSgn _)⟩

/-- Copy of the private `hdf_cubAlt_rho` (HomogeneousDeclFace). -/
private theorem hfl_cubAlt_rho {k : Fin 3} {r : Fin 4 → K} {k' : Fin 3} {s : Fin 4 → K}
    (hA : CubAlt k r k' s) : CubAlt k r (rhoSq k') (s ∘ Equiv.swap 1 2) := by
  rcases hA with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inr ⟨rfl, Or.inr (hfl_cubSgn_comm r)⟩
  · exact Or.inl ⟨rhoSq_rhoSq k, Or.inl (hfl_swap_swap r)⟩
  · exact Or.inl ⟨rhoSq_rhoSq k, Or.inr (hfl_cubSgn_swap r)⟩

/-- The `ρ`/`CubAlt` closure for the bare face-linear family (model: `hdf_cond_faceCub`). -/
private theorem hfl_cond {k : Fin 3} {r : Fin 4 → K} {R : MvPolynomial (Fin 8) K}
    (hR : flFamily k r R) (e : Bool) :
    ∃ k₁ s₁, CubAlt k r k₁ s₁ ∧ cond e (rename (Symmetry.gen 2) R) R = faceLin k₁ s₁ := by
  obtain ⟨k', s, hA, rfl⟩ := hR
  cases e
  · exact ⟨k', s, hA, rfl⟩
  · exact ⟨rhoSq k', s ∘ Equiv.swap 1 2, hfl_cubAlt_rho hA, rename_rho_faceLin k' s⟩

private theorem hfl_ne_zero_of_all {s : Fin 4 → K} (hs : ∀ i, s i ≠ 0) : s ≠ 0 :=
  fun h ↦ hs 0 (by rw [h]; rfl)

/-- **The bare face-linear family is twist-closed** (characteristic zero, all `r i ≠ 0`).
Project-local (Q18). -/
theorem twistClosed_flFamily [CharZero K] {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    TwistClosed (flFamily k r) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨k₁, s₁, hA, hsrc⟩ := hfl_cond hR ε
  rw [hsrc] at hsign ht
  have hs₁ := hfl_ne_zero_of_all (hfl_cubAlt_ne_zero hr hA)
  refine ⟨_, ⟨k₁, cubSgn s₁, hfl_cubAlt_sgn hA, rfl⟩, ?_⟩
  obtain ⟨c, hc, heq | heq⟩ := signHom_pull_faceLin hs₁ hg hκ hsign
  · rw [heq, ← mul_assoc, ← C_mul, twist_C_faceLin] at ht
    refine ⟨κ * c, mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (hfl_polyMA_faceLin _ _)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · rw [heq, ← mul_assoc, ← C_mul, twist_C_cubMir] at ht
    refine ⟨κ * c, mul_ne_zero hκ hc, false, (0, 1, 1, 0), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_faceLin_anti _ _ 1 1]
    simp only [one_pow, mul_one, map_one, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end Closed

/-! ## The bare face-linear kernel modulo the declared relation -/

section Iff

/-- Copy of the private `hdf_polyMA_rename` (HomogeneousDeclFace). -/
private theorem hfl_polyMA_rename {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  exact (affIn_rename (Symmetry.gen 2).injective (affIn_of_polyMA hP w)).degreeOf_le_one

/-- Copy of the private `hdf_u0DeclEquiv_C_mul` (HomogeneousDeclFace). -/
private theorem hfl_u0DeclEquiv_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {κ : K}
    (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  have hP' : PolyMA (C κ * P) := fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP hP',
    Or.inl ⟨κ, hκ, ?_⟩⟩
  funext f
  simp [evalP]

/-- Copy of the private `hdf_u0DeclEquiv_rename_rho` (HomogeneousDeclFace). -/
private theorem hfl_u0DeclEquiv_rename_rho {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    U0DeclEquiv (evalP P) (evalP (rename (Symmetry.gen 2) P)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP (hfl_polyMA_rename hP),
    Or.inr (Or.inr (Or.inl (by rw [← evalP_rename_gen_two])))⟩

/-- The checkerboard twist step from `faceLin k r` to `faceLin k (cubSgn r)` (model:
`hdf_twist_step_faceCub`). -/
private theorem hfl_twist_step (k : Fin 3) (r : Fin 4 → K) :
    U0DeclEquiv (evalP (faceLin k r)) (evalP (faceLin k (cubSgn r))) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (hfl_polyMA_faceLin k r),
    multiAffine_evalP (hfl_polyMA_faceLin k _), Or.inr (Or.inr (Or.inr ⟨?_, -1, by norm_num, ?_⟩))⟩
  · have h := twist_C_faceLin k r 1
    simp only [map_one, one_mul] at h
    exact h.symm
  · intro f
    simp [evalP, faceLin, linPoly, mul_neg, sum_neg_distrib]

private theorem hfl_faceLin_smul (k : Fin 3) (t : K) (s : Fin 4 → K) :
    faceLin k (fun i ↦ t * s i) = C t * faceLin k s := by
  fin_cases k <;> simp [faceLin, linPoly, faceVec, Fin.sum_univ_eight, mul_add, mul_assoc]

private theorem hfl_eval_faceLin (k : Fin 3) (r : Fin 4 → K) (u : Fin 8) :
    eval (fun j : Fin 8 ↦ if j = u then (1 : K) else 0) (faceLin k r) = faceVec k r u := by
  simp [faceLin, linPoly]

private theorem hfl_eval_cubMir_seven (k : Fin 3) (r : Fin 4 → K) :
    eval (fun j : Fin 8 ↦ if j = 7 then (1 : K) else 0) (cubMir k r) = 0 := by
  have h0 : (0 : Fin 8) ∈ mirSet k := by fin_cases k <;> decide
  rw [cubMir, mono, map_mul, map_prod]
  refine mul_eq_zero_of_right _ (prod_eq_zero h0 ?_)
  simp

private theorem hfl_faceVec_other {k k₁ : Fin 3} (h : k₁ ≠ k) (s : Fin 4 → K) :
    faceVec k₁ s (sqEmb k 0) = 0 := by
  fin_cases k <;> fin_cases k₁ <;> first | exact absurd rfl h | rfl

/-- A faceLin target in the common orbit of a nowhere-zero `faceLin k₁ s₁` is a scalar multiple
of it with the same square, and is never of the `cubMir` shape. -/
private theorem hfl_eq_of_pull [CharZero K] {k' k₁ : Fin 3} {r' s₁ : Fin 4 → K}
    (hr' : r' 0 ≠ 0 ∧ r' 3 ≠ 0) (hs₁ : ∀ i, s₁ i ≠ 0) {κ : K} (hκ : κ ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hE : faceLin k' r' = C κ * cubePull (faceLin k₁ s₁) (fun _ ↦ g)) :
    k' = k₁ ∧ ∃ t : K, t ≠ 0 ∧ r' = fun i ↦ t * s₁ i := by
  have hsign : SignHom (evalP (C κ * cubePull (faceLin k₁ s₁) (fun _ ↦ g))) :=
    hE ▸ signHom_faceLin k' r'
  obtain ⟨c, hc, heq | heq⟩ := signHom_pull_faceLin (hfl_ne_zero_of_all hs₁) hg hκ hsign
  · rw [heq, ← mul_assoc, ← C_mul] at hE
    have hk : k' = k₁ := by
      by_contra hne
      have e := congrArg (MvPolynomial.eval (fun j : Fin 8 ↦ if j = sqEmb k' 0 then (1 : K) else 0)) hE
      rw [map_mul, eval_C, hfl_eval_faceLin, hfl_eval_faceLin, hfl_faceVec_sqEmb,
        hfl_faceVec_other (Ne.symm hne), mul_zero] at e
      exact hr'.1 e
    subst hk
    refine ⟨rfl, κ * c, mul_ne_zero hκ hc, funext fun i ↦ ?_⟩
    have e := congrArg (MvPolynomial.eval (fun j : Fin 8 ↦ if j = sqEmb k' i then (1 : K) else 0)) hE
    rw [map_mul, eval_C, hfl_eval_faceLin, hfl_eval_faceLin, hfl_faceVec_sqEmb,
      hfl_faceVec_sqEmb] at e
    exact e
  · exfalso
    rw [heq, ← mul_assoc, ← C_mul] at hE
    have e := congrArg (MvPolynomial.eval (fun j : Fin 8 ↦ if j = 7 then (1 : K) else 0)) hE
    rw [map_mul, hfl_eval_cubMir_seven, mul_zero, hfl_eval_faceLin, hfl_faceVec_seven] at e
    exact hr'.2 e

/-- **Bare face-linear kernels modulo the declared relation** (characteristic zero, all
`r i, r' i ≠ 0`): `faceLin k r ~ faceLin k' r'` iff `(k', r') = (k'', t · s)` for some `t ≠ 0` and
one of the four representatives `CubAlt k r k'' s` (the right side of `u0DeclEquiv_faceCub_iff`).
No GA hypothesis. Project-local (Q18); one kind of the reducible list, not O2-complete, not BHCC. -/
theorem u0DeclEquiv_faceLin_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, r' i ≠ 0) :
    U0DeclEquiv (evalP (faceLin k r)) (evalP (faceLin k' r')) ↔
      ∃ t : K, t ≠ 0 ∧ ∃ k'' s, CubAlt k r k'' s ∧ k' = k'' ∧ r' = fun i ↦ t * s i := by
  constructor
  · intro h
    obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_flFamily k r)
      (twistClosed_flFamily hr) ⟨k, r, Or.inl ⟨rfl, Or.inl rfl⟩, rfl⟩ h
    obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
    obtain ⟨k₁, s₁, hA, hsrc⟩ := hfl_cond hR ε
    rw [hsrc] at hE
    obtain ⟨hk, t, ht, hrt⟩ := hfl_eq_of_pull ⟨hr' 0, hr' 3⟩ (hfl_cubAlt_ne_zero hr hA) hκ hg hE
    exact ⟨t, ht, k₁, s₁, hA, hk, hrt⟩
  · rintro ⟨t, ht, k'', s, hA, hk, hrs⟩
    rw [hk, hrs]
    have h1 : U0DeclEquiv (evalP (faceLin k r)) (evalP (faceLin k'' s)) := by
      rcases hA with ⟨hk', hs | hs⟩ | ⟨hk', hs | hs⟩ <;> rw [hk', hs]
      · exact Relation.EqvGen.refl _
      · exact hfl_twist_step k r
      · rw [← rename_rho_faceLin]
        exact hfl_u0DeclEquiv_rename_rho (hfl_polyMA_faceLin k r)
      · refine Relation.EqvGen.trans _ _ _ ?_ (hfl_twist_step _ _)
        rw [← rename_rho_faceLin]
        exact hfl_u0DeclEquiv_rename_rho (hfl_polyMA_faceLin k r)
    rw [hfl_faceLin_smul]
    exact Relation.EqvGen.trans _ _ _ h1 (hfl_u0DeclEquiv_C_mul (hfl_polyMA_faceLin _ _) ht)

end Iff

/-! ## The inverse kind C×4 -/

section Inverse

private theorem hfl_sqEmb_zero_ne_seven (k : Fin 3) : sqEmb k 0 ≠ 7 := by
  fin_cases k <;> decide

/-- **A pole witness for the bare face-linear kernel** (`K` infinite, `r₀ ≠ 0`, generically
agreeing): from `exists_mobiusPoleWitness_linKernel` with content `1`. Project-local (Q18). -/
theorem exists_mobiusPoleWitness_faceLin [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : r 0 ≠ 0)
    (hGA : GenericAgree (evalP (faceLin k r))) :
    ∃ v, MobiusPoleWitness (evalP (faceLin k r)) 0 1 v := by
  have h1 : faceLin k r = 1 * linPoly (faceVec k r) := by rw [one_mul, faceLin]
  rw [h1]
  refine HomRedLinWitness.exists_mobiusPoleWitness_linKernel (by simp) ?_ ?_
    ⟨sqEmb k 0, hfl_sqEmb_zero_ne_seven k, by rw [hfl_faceVec_sqEmb]; exact hr⟩
  · rw [← h1]; exact hfl_polyMA_faceLin k r
  · rw [← h1]; exact hGA

/-- **The bare face-linear kernel is equivalent to its inverse** (`K` infinite, `r₀ ≠ 0`,
generically agreeing): the pullback by `(0, 1, 1, 0)` is a declared step. Project-local (Q18); not
O2-complete, not BHCC. -/
theorem u0DeclEquiv_faceLin_cubMir [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : r 0 ≠ 0)
    (hGA : GenericAgree (evalP (faceLin k r))) :
    U0DeclEquiv (evalP (faceLin k r)) (evalP (cubMir k r)) := by
  have hs := u0DeclStep_cubePull_const (hfl_polyMA_faceLin k r)
    (g := ((0 : K), 1, 1, 0)) (by simp [gdet]) (exists_mobiusPoleWitness_faceLin hr hGA)
  rw [cubePull_faceLin_anti, one_pow, mul_one, map_one, one_mul] at hs
  exact Relation.EqvGen.rel _ _ hs

/-- **The inverse kind is generically agreeing** when the bare face-linear kernel is
(`K` infinite, `r₀ ≠ 0`). Project-local (Q18). -/
theorem genericAgree_cubMir_of_faceLin [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : r 0 ≠ 0)
    (hGA : GenericAgree (evalP (faceLin k r))) : GenericAgree (evalP (cubMir k r)) :=
  (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_faceLin_cubMir hr hGA)).mp hGA

private theorem hfl_faceLin_cubMir_of_q [CharZero K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hq : r 0 * r 3 = r 1 * r 2) :
    U0DeclEquiv (evalP (faceLin k r)) (evalP (cubMir k r)) :=
  u0DeclEquiv_faceLin_cubMir (hr 0) ((genericAgree_faceLin_iff k r).mpr ⟨hr 3, hq⟩)

/-- **A bare face-linear kernel against an inverse kind** (characteristic zero, all
`r i, r' i ≠ 0`, `r'₀ r'₃ = r'₁ r'₂`): `faceLin k r ~ cubMir k' r'` iff the right side of
`u0DeclEquiv_faceLin_iff`. Project-local (Q18); not O2-complete, not BHCC. -/
theorem u0DeclEquiv_faceLin_cubMir_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, r' i ≠ 0) (hq' : r' 0 * r' 3 = r' 1 * r' 2) :
    U0DeclEquiv (evalP (faceLin k r)) (evalP (cubMir k' r')) ↔
      ∃ t : K, t ≠ 0 ∧ ∃ k'' s, CubAlt k r k'' s ∧ k' = k'' ∧ r' = fun i ↦ t * s i := by
  have i2 := hfl_faceLin_cubMir_of_q (k := k') hr' hq'
  rw [← u0DeclEquiv_faceLin_iff hr hr']
  exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ i2),
    fun h ↦ Relation.EqvGen.trans _ _ _ h i2⟩

/-- **Inverse kinds modulo the declared relation** (characteristic zero, all `r i, r' i ≠ 0`,
`r₀ r₃ = r₁ r₂`, `r'₀ r'₃ = r'₁ r'₂`): `cubMir k r ~ cubMir k' r'` iff the right side of
`u0DeclEquiv_faceLin_iff`. Project-local (Q18); not O2-complete, not BHCC. -/
theorem u0DeclEquiv_cubMir_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, r' i ≠ 0) (hq : r 0 * r 3 = r 1 * r 2)
    (hq' : r' 0 * r' 3 = r' 1 * r' 2) :
    U0DeclEquiv (evalP (cubMir k r)) (evalP (cubMir k' r')) ↔
      ∃ t : K, t ≠ 0 ∧ ∃ k'' s, CubAlt k r k'' s ∧ k' = k'' ∧ r' = fun i ↦ t * s i := by
  have i1 := hfl_faceLin_cubMir_of_q (k := k) hr hq
  rw [← u0DeclEquiv_faceLin_cubMir_iff hr hr' hq']
  exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ i1 h,
    fun h ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ i1) h⟩

end Inverse

/-! ## Separation from the other faceLin patterns -/

section Sep

/-- A sign-homogeneous target that is nonzero at the indicator of `7` and zero at the indicator of
every face slot `sqEmb k₁ 0` is not declared-equivalent to a nowhere-zero `faceLin k r`. -/
private theorem hfl_not_u0DeclEquiv [CharZero K] {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {Q : MvPolynomial (Fin 8) K} (hQs : SignHom (evalP Q))
    (h7 : eval (fun j : Fin 8 ↦ if j = 7 then (1 : K) else 0) Q ≠ 0)
    (hface : ∀ k₁ : Fin 3, eval (fun j : Fin 8 ↦ if j = sqEmb k₁ 0 then (1 : K) else 0) Q = 0) :
    ¬ U0DeclEquiv (evalP (faceLin k r)) (evalP Q) := by
  intro h
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_flFamily k r)
    (twistClosed_flFamily hr) ⟨k, r, Or.inl ⟨rfl, Or.inl rfl⟩, rfl⟩ h
  obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
  obtain ⟨k₁, s₁, hA, hsrc⟩ := hfl_cond hR ε
  rw [hsrc] at hE
  have hs₁ := hfl_cubAlt_ne_zero hr hA
  have hsign : SignHom (evalP (C κ * cubePull (faceLin k₁ s₁) (fun _ ↦ g))) := hE ▸ hQs
  obtain ⟨c, hc, heq | heq⟩ := signHom_pull_faceLin (hfl_ne_zero_of_all hs₁) hg hκ hsign
  · rw [heq, ← mul_assoc, ← C_mul] at hE
    have e := hface k₁
    rw [hE, map_mul, eval_C, hfl_eval_faceLin, hfl_faceVec_sqEmb] at e
    exact mul_ne_zero (mul_ne_zero hκ hc) (hs₁ 0) e
  · rw [heq, ← mul_assoc, ← C_mul] at hE
    apply h7
    rw [hE, map_mul, hfl_eval_cubMir_seven, mul_zero]

/-- **A nowhere-zero bare face-linear kernel is not equivalent to a bare edge** (characteristic
zero, `e ∈ {4,5,6}`, any `p`). Project-local (Q18); not O2-complete, not BHCC. -/
theorem not_u0DeclEquiv_faceLin_bareEdge [CharZero K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K) :
    ¬ U0DeclEquiv (evalP (faceLin k r)) (evalP (bareEdge e p)) := by
  have he7 : e ≠ 7 := by rcases he with rfl | rfl | rfl <;> decide
  refine hfl_not_u0DeclEquiv hr (HomRedEdgeBare.signHom_bareEdge e p) ?_ fun k₁ ↦ ?_
  · simp [bareEdge, he7]
  · have h1 : e ≠ sqEmb k₁ 0 := by
      rcases he with rfl | rfl | rfl <;> fin_cases k₁ <;> decide
    have h2 : (7 : Fin 8) ≠ sqEmb k₁ 0 := (hfl_sqEmb_zero_ne_seven k₁).symm
    simp [bareEdge, h1, h2]

/-- **A nowhere-zero bare face-linear kernel is not equivalent to the vertex monomial `X₇`**
(characteristic zero). Project-local (Q18); not O2-complete, not BHCC. -/
theorem not_u0DeclEquiv_faceLin_X_seven [CharZero K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) : ¬ U0DeclEquiv (evalP (faceLin k r)) (evalP (X 7)) := by
  refine hfl_not_u0DeclEquiv hr ⟨-1, fun f ↦ by simp [evalP]⟩ (by simp) fun k₁ ↦ ?_
  have h2 : (7 : Fin 8) ≠ sqEmb k₁ 0 := (hfl_sqEmb_zero_ne_seven k₁).symm
  simp [h2]

end Sep

/-! ## Generic agreement of the inverse kind -/

section CubGA

private theorem hfl_sqEmb_three (k : Fin 3) : sqEmb k 3 = 7 := by
  fin_cases k <;> rfl

/-- At a point with `F₇ = 0`, only the term `r₃ X_{{7}ᶜ}` of `cubMir` survives. -/
private theorem hfl_eval_cubMir_of_seven (k : Fin 3) (r : Fin 4 → K) {F : Fin 8 → K}
    (hF7 : F 7 = 0) : eval F (cubMir k r) = r 3 * ∏ j ∈ ({7}ᶜ : Finset (Fin 8)), F j := by
  have hz : ∀ i : Fin 4, i ≠ 3 → eval F (C (r i) * mono ({sqEmb k i}ᶜ)) = 0 := fun i hi ↦ by
    rw [map_mul, mono, map_prod]
    refine mul_eq_zero_of_right _ (prod_eq_zero (i := 7) ?_ (by simp [hF7]))
    rw [mem_compl, mem_singleton]
    fin_cases k <;> fin_cases i <;> first | exact absurd rfl hi | decide
  rw [cubMir_eq_sum, map_sum, Fin.sum_univ_four, hz 0 (by decide), hz 1 (by decide),
    hz 2 (by decide), zero_add, zero_add, zero_add, map_mul, eval_C, mono, map_prod,
    hfl_sqEmb_three]
  simp

/-- **Pointwise nonvanishing of solved values** of `cubMir` (`r₃ ≠ 0`): on a face whose seven
entries are nonzero and whose slope is nonzero, the solved value is nonzero (the content cancels:
`x₇ = -r₃ x_{e₀} x_{e₁} x_{e₂} / q`). -/
private theorem hfl_solve_face_ne {k : Fin 3} {r : Fin 4 → K} (hr3 : r 3 ≠ 0) {a b c d e f g : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : slope (evalP (cubMir k r)) (face a b c d e f g) ≠ 0) :
    solve (evalP (cubMir k r)) (face a b c d e f g) ≠ 0 := by
  have h7 : face a b c d e f g 7 = 0 := rfl
  have hu : update (face a b c d e f g) 7 0 = face a b c d e f g := by
    rw [← h7, Function.update_eq_self]
  rw [solve, hu]
  refine div_ne_zero (neg_ne_zero.mpr ?_) hs
  simp only [evalP]
  rw [hfl_eval_cubMir_of_seven k r h7]
  refine mul_ne_zero hr3 (prod_ne_zero_iff.mpr fun j hj ↦ ?_)
  have hj7 : j ≠ 7 := by simpa using hj
  fin_cases j <;> first | exact absurd rfl hj7 | simpa [face]

/-- **A pole witness for the inverse kind** (`K` infinite, `r₃ ≠ 0`, generically agreeing):
a generic packet with all eleven initial values nonzero has all nineteen values nonzero. -/
private theorem hfl_witness_cubMir [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr3 : r 3 ≠ 0)
    (hGA : GenericAgree (evalP (cubMir k r))) :
    ∃ v, MobiusPoleWitness (evalP (cubMir k r)) 0 1 v := by
  obtain ⟨g, hg, hgood⟩ := hGA
  have hG : g * ∏ i : Fin 11, (X i : MvPolynomial (Fin 11) K) ≠ 0 :=
    mul_ne_zero hg (prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hG
  rw [map_mul, map_prod] at hz
  have h0 : ∀ i, z i ≠ 0 := fun i ↦ by
    simpa using prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) i (mem_univ i)
  obtain ⟨hreg, -⟩ := hgood z (left_ne_zero_of_mul hz)
  refine ⟨initialOfCoords z, hreg, ?_⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hreg
  set Q := evalP (cubMir k r) with hQ
  set v := initialOfCoords z with hv
  have l1 : v.x₁₂₃ Q ≠ 0 :=
    hfl_solve_face_ne hr3 (h0 0) (h0 1) (h0 2) (h0 3) (h0 5) (h0 6) (h0 8) s1
  have l2 : v.x₁₂₄ Q ≠ 0 :=
    hfl_solve_face_ne hr3 (h0 0) (h0 1) (h0 2) (h0 4) (h0 5) (h0 7) (h0 9) s2
  have l3 : v.x₁₃₄ Q ≠ 0 :=
    hfl_solve_face_ne hr3 (h0 0) (h0 1) (h0 3) (h0 4) (h0 6) (h0 7) (h0 10) s3
  have l4 : v.x₂₃₄ Q ≠ 0 :=
    hfl_solve_face_ne hr3 (h0 0) (h0 2) (h0 3) (h0 4) (h0 8) (h0 9) (h0 10) s4
  have t1 : v.top₁ Q ≠ 0 :=
    hfl_solve_face_ne hr3 (h0 1) (h0 5) (h0 6) (h0 7) l1 l2 l3 s5
  have t2 : v.top₂ Q ≠ 0 :=
    hfl_solve_face_ne hr3 (h0 2) (h0 5) (h0 8) (h0 9) l1 l2 l4 s6
  have t3 : v.top₃ Q ≠ 0 :=
    hfl_solve_face_ne hr3 (h0 3) (h0 6) (h0 8) (h0 10) l1 l3 l4 s7
  have t4 : v.top₄ Q ≠ 0 :=
    hfl_solve_face_ne hr3 (h0 4) (h0 7) (h0 9) (h0 10) l2 l3 l4 s8
  intro x hx
  rw [zero_sub, neg_ne_zero, one_mul]
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 _ | assumption

/-- **Generic agreement of the inverse kind** (`K` infinite, all `rᵢ ≠ 0`):
`GenericAgree (cubMir k r) ↔ r₀ r₃ = r₁ r₂`. The forward direction builds a pole witness for
`cubMir` pointwise and inverts by `(0, 1, 1, 0)`. Project-local (Q18); not O2-complete, not BHCC. -/
theorem genericAgree_cubMir_iff [Infinite K] {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    GenericAgree (evalP (cubMir k r)) ↔ r 0 * r 3 = r 1 * r 2 := by
  constructor
  · intro h
    have hs := u0DeclStep_cubePull_const (polyMA_cubMir k r)
      (g := ((0 : K), 1, 1, 0)) (by simp [gdet]) (hfl_witness_cubMir (hr 3) h)
    rw [cubePull_cubMir_anti, one_pow, mul_one, map_one, one_mul] at hs
    have hGA := (genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.rel _ _ hs)).mp h
    exact ((genericAgree_faceLin_iff k r).mp hGA).2
  · intro h
    exact genericAgree_cubMir_of_faceLin (hr 0) ((genericAgree_faceLin_iff k r).mpr ⟨hr 3, h⟩)

end CubGA

end

end IntegrableSystems.CubeType.HomRedFaceLin
