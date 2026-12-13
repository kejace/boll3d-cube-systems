module

public import IntegrableSystems.Classification.CubeTypeHomRedSqPull

/-!
# Face pairings with quadratic monomial content modulo the declared relation

Blueprint chapter `Classification_CubeTypeHomRedSqMono` (queue Q18, O2-E (b2)).

* `sqMono`, `SqMonoData`, `SqMonoOrbit`, `sqMonoFamily` and their elementary facts.
* `cubePull_sqMono`, `cubePull_sqMono_diag`, `cubePull_sqMono_anti`, `signHom_pull_sqMono`:
  the pullback shapes; sign-homogeneous pullbacks are diagonal or anti-diagonal.
* `polyMA_of_sqMonoFamily`, `twistClosed_sqMonoFamily`: the family is twist-closed.
* `onesInitial`, `mobiusPoleWitness_sqMono`, `u0DeclEquiv_sqMono_inv`: the inversion is a
  declared step (all-ones pole witness, any field).
* `u0DeclEquiv_sqMono_iff`: declared classes are the `SqMonoOrbit` orbits (characteristic zero).

Scope: one kind of the reducible list (face pairing × two-slot monomial content), characteristic
zero for the classification statements. Classes are the orbits of reversal and inversion
`(λ, i, S) ↦ (λ⁻¹, i, U_i \ S)`. Not a classification of reducible forms, not O2-complete, not a
BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqMono

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedSqPull
open IntegrableSystems.CubeType.HomRedLinPull
open IntegrableSystems.CubeType.HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — face pairings with monomial content -/

section Defs

/-- **Face pairings with monomial content** `homFace l i · ∏_{s ∈ S} X_s`. Project-local (Q18,
one kind of the reducible list). -/
def sqMono (l : K) (i : Fin 9) (S : Finset (Fin 8)) : MvPolynomial (Fin 8) K :=
  homFace l i * ∏ s ∈ S, X s

/-- **Data of the quadratic monomial kind**: `l ≠ 0`, `S` off the face of `i`, `|S| = 2`.
Project-local. -/
def SqMonoData (l : K) (i : Fin 9) (S : Finset (Fin 8)) : Prop :=
  l ≠ 0 ∧ S ⊆ (sqFace i)ᶜ ∧ S.card = 2

/-- **The orbit of reversal and inversion**: `(l', j, T)` is `(l, i, S)`, `(l, sqPerm i, ρ S)`,
`(l⁻¹, i, U_i \ S)` or `(l⁻¹, sqPerm i, ρ (U_i \ S))`, with `U_i = (sqFace i)ᶜ` and
`ρ = Symmetry.gen 2`. Project-local. -/
def SqMonoOrbit (l : K) (i : Fin 9) (S : Finset (Fin 8)) (l' : K) (j : Fin 9)
    (T : Finset (Fin 8)) : Prop :=
  (j = i ∧ l' = l ∧ T = S) ∨
    (j = sqPerm i ∧ l' = l ∧ T = S.image (Symmetry.gen 2)) ∨
    (j = i ∧ l' = l⁻¹ ∧ T = (sqFace i)ᶜ \ S) ∨
    (j = sqPerm i ∧ l' = l⁻¹ ∧ T = ((sqFace i)ᶜ \ S).image (Symmetry.gen 2))

/-- **The quadratic monomial family** of `(l, i, S)`: nonzero multiples of `sqMono l' j T` with
`(l', j, T)` in the orbit of `(l, i, S)`. Project-local. -/
def sqMonoFamily (l : K) (i : Fin 9) (S : Finset (Fin 8)) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ t : K, t ≠ 0 ∧ ∃ l' j T, SqMonoOrbit l i S l' j T ∧ R = C t * sqMono l' j T

end Defs

section Basic

private theorem hsm_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hsm_sqPerm_sqPerm (i : Fin 9) : sqPerm (sqPerm i) = i := by
  fin_cases i <;> rfl

private theorem hsm_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  rw [image_image]
  have : (Symmetry.gen 2 : Fin 8 → Fin 8) ∘ Symmetry.gen 2 = id := funext hsm_rho_rho
  rw [this, image_id]

private theorem hsm_image_compl (i : Fin 9) :
    (sqFace i)ᶜ.image (Symmetry.gen 2) = (sqFace (sqPerm i))ᶜ := by
  revert i; decide

private theorem hsm_card_compl (i : Fin 9) : (sqFace i)ᶜ.card = 4 := by revert i; decide

private theorem hsm_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

private theorem hsm_facts (i : Fin 9) :
    sqU i ∈ sqFace i ∧ (7 : Fin 8) ∈ sqFace i ∧ sqV i ∈ sqFace i ∧ sqW i ∈ sqFace i ∧
      sqU i ≠ 7 ∧ sqV i ≠ sqW i ∧ sqV i ≠ 7 ∧ sqW i ≠ 7 := by
  revert i; decide

private theorem hsm_polyMA_monomial (A : Finset (Fin 8)) (c : K) :
    PolyMA (monomial (Multiaffine.squarefreeExponent A) c) := fun v ↦ by
  classical
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [support_monomial] at hm
  split_ifs at hm
  · simp at hm
  · rw [mem_singleton.mp hm]; exact Multiaffine.squarefreeExponent_le_one A v

private theorem hsm_disj1 {i : Fin 9} {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ) :
    Disjoint ({sqU i, 7} : Finset (Fin 8)) S := by
  obtain ⟨h1, h2, -⟩ := hsm_facts i
  rw [disjoint_left]
  intro k hk hkS
  have := mem_compl.mp (hS hkS)
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl <;> contradiction

private theorem hsm_disj2 {i : Fin 9} {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ) :
    Disjoint ({sqV i, sqW i} : Finset (Fin 8)) S := by
  obtain ⟨-, -, h1, h2, -⟩ := hsm_facts i
  rw [disjoint_left]
  intro k hk hkS
  have := mem_compl.mp (hS hkS)
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl <;> contradiction

/-- `sqMono` as the sum of its two squarefree monomials. -/
private theorem hsm_sqMono_eq (l : K) (i : Fin 9) {S : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) :
    sqMono l i S = monomial (Multiaffine.squarefreeExponent ({sqU i, 7} ∪ S)) 1 +
      monomial (Multiaffine.squarefreeExponent ({sqV i, sqW i} ∪ S)) l := by
  obtain ⟨-, -, -, -, hu7, hvw, -⟩ := hsm_facts i
  have e : (monomial (Multiaffine.squarefreeExponent ({sqV i, sqW i} ∪ S)) l :
      MvPolynomial (Fin 8) K) =
      C l * monomial (Multiaffine.squarefreeExponent ({sqV i, sqW i} ∪ S)) 1 := by
    rw [C_mul_monomial, mul_one]
  rw [e, ← Multiaffine.prod_X_eq_monomial, ← Multiaffine.prod_X_eq_monomial,
    prod_union (hsm_disj1 hS), prod_union (hsm_disj2 hS), prod_pair hu7, prod_pair hvw, sqMono,
    hsm_homFace_uvw]
  ring

/-- **Quadratic monomial kinds are multi-affine** (`S` off the face). Any field. Project-local. -/
theorem polyMA_sqMono (l : K) (i : Fin 9) {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ) :
    PolyMA (sqMono l i S) := by
  rw [hsm_sqMono_eq l i hS]
  exact fun v ↦ (degreeOf_add_le v _ _).trans
    (max_le (hsm_polyMA_monomial _ _ v) (hsm_polyMA_monomial _ _ v))

private theorem hsm_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem hsm_coeff (l : K) (i : Fin 9) {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ)
    (W : Finset (Fin 8)) :
    (sqMono l i S).coeff (Multiaffine.squarefreeExponent W) =
      (if {sqU i, 7} ∪ S = W then 1 else 0) + (if {sqV i, sqW i} ∪ S = W then l else 0) := by
  rw [hsm_sqMono_eq l i hS, hsm_coeff_add, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hsm_seven_mem (i : Fin 9) (S : Finset (Fin 8)) :
    (7 : Fin 8) ∈ ({sqU i, 7} ∪ S : Finset (Fin 8)) := by simp

private theorem hsm_seven_notMem {i : Fin 9} {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ) :
    (7 : Fin 8) ∉ ({sqV i, sqW i} ∪ S : Finset (Fin 8)) := by
  obtain ⟨-, h7, -, -, -, -, hv, hw⟩ := hsm_facts i
  simp only [mem_union, mem_insert, mem_singleton, not_or]
  exact ⟨⟨hv.symm, hw.symm⟩, fun h ↦ mem_compl.mp (hS h) h7⟩

private theorem hsm_ne {i j : Fin 9} {S T : Finset (Fin 8)} (hT : T ⊆ (sqFace j)ᶜ) :
    ({sqV j, sqW j} ∪ T : Finset (Fin 8)) ≠ {sqU i, 7} ∪ S := fun h ↦
  hsm_seven_notMem hT (h ▸ hsm_seven_mem i S)

/-- **Quadratic monomial kinds are nonzero** (`S` off the face). Any field. Project-local. -/
theorem sqMono_ne_zero (l : K) (i : Fin 9) {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ) :
    sqMono l i S ≠ 0 := by
  intro h
  have := hsm_coeff l i hS ({sqU i, 7} ∪ S)
  rw [h] at this
  rw [if_pos rfl, if_neg (hsm_ne (i := i) (S := S) hS)] at this
  simp at this

/-- **Quadratic monomial kinds are sign-homogeneous** (`ε = (-1)^|S|`). Any field.
Project-local. -/
theorem signHom_sqMono (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    SignHom (evalP (sqMono l i S)) := by
  refine ⟨(-1) ^ S.card, fun f ↦ ?_⟩
  simp only [evalP, sqMono, hsm_homFace_uvw, eval_mul, eval_add, eval_X, eval_C, map_prod]
  rw [prod_neg]
  ring

private theorem hsm_rename_homFace (l : K) (i : Fin 9) :
    rename (Symmetry.gen 2) (homFace l i) = homFace l (sqPerm i) := by
  have g1 : Symmetry.gen 2 (1 : Fin 8) = 3 := rfl
  have g2 : Symmetry.gen 2 (2 : Fin 8) = 2 := rfl
  have g3 : Symmetry.gen 2 (3 : Fin 8) = 1 := rfl
  have g4 : Symmetry.gen 2 (4 : Fin 8) = 6 := rfl
  have g5 : Symmetry.gen 2 (5 : Fin 8) = 5 := rfl
  have g6 : Symmetry.gen 2 (6 : Fin 8) = 4 := rfl
  have g7 : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  fin_cases i <;>
    simp [homFace, sqPerm, map_add, map_mul, rename_X, g1, g2, g3, g4, g5, g6, g7] <;>
    ring

/-- **Renaming a quadratic monomial kind by the reversal**:
`rename ρ (sqMono l i S) = sqMono l (sqPerm i) (ρ S)`. Any field. Project-local. -/
theorem rename_sqMono (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    rename (Symmetry.gen 2) (sqMono l i S) =
      sqMono l (sqPerm i) (S.image (Symmetry.gen 2)) := by
  rw [sqMono, map_mul, hsm_rename_homFace, sqMono, map_prod,
    prod_image fun a _ b _ h ↦ (Symmetry.gen 2).injective h]
  simp only [rename_X]

private theorem hsm_twist_homFace (l : K) (i : Fin 9) (f : Fin 8 → K) :
    MvPolynomial.eval (fun j ↦ checkerboard j * f j) (homFace l i) =
      sqSign i * MvPolynomial.eval f (homFace l i) := by
  fin_cases i <;> simp [homFace, checkerboard, sqSign] <;> ring

/-- **The checkerboard twist of a quadratic monomial kind**:
`twist χ (sqMono l i S) = (ε_i ∏_{s ∈ S} χ_s) · sqMono l i S`. Any field. Project-local. -/
theorem twist_sqMono (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    twist checkerboard (evalP (sqMono l i S)) =
      evalP (C (sqSign i * ∏ s ∈ S, checkerboard s) * sqMono l i S) := by
  funext f
  simp only [twist, evalP, sqMono, eval_mul, hsm_twist_homFace, map_prod, eval_X, eval_C,
    prod_mul_distrib]
  ring

private theorem hsm_image_sub {i : Fin 9} {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ) :
    S.image (Symmetry.gen 2) ⊆ (sqFace (sqPerm i))ᶜ := by
  rw [← hsm_image_compl]; exact image_subset_image hS

private theorem hsm_card_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).card = S.card :=
  card_image_of_injective _ (Symmetry.gen 2).injective

private theorem hsm_card_sdiff {i : Fin 9} {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ)
    (hc : S.card = 2) : ((sqFace i)ᶜ \ S).card = 2 := by
  rw [card_sdiff_of_subset hS, hsm_card_compl, hc]

private theorem hsm_image_sdiff (i : Fin 9) (S : Finset (Fin 8)) :
    ((sqFace i)ᶜ \ S).image (Symmetry.gen 2) =
      (sqFace (sqPerm i))ᶜ \ S.image (Symmetry.gen 2) := by
  rw [image_sdiff _ _ (Symmetry.gen 2).injective, hsm_image_compl]

private theorem hsm_sdiff_sdiff {i : Fin 9} {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ) :
    (sqFace i)ᶜ \ ((sqFace i)ᶜ \ S) = S :=
  Finset.sdiff_sdiff_eq_self hS

/-- **`SqMonoOrbit` preserves `SqMonoData`**. Project-local. -/
theorem sqMonoData_of_orbit {l l' : K} {i j : Fin 9} {S T : Finset (Fin 8)}
    (hd : SqMonoData l i S) (h : SqMonoOrbit l i S l' j T) : SqMonoData l' j T := by
  obtain ⟨hl, hS, hc⟩ := hd
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hl, hS, hc⟩
  · exact ⟨hl, hsm_image_sub hS, by rw [hsm_card_image, hc]⟩
  · exact ⟨inv_ne_zero hl, sdiff_subset, hsm_card_sdiff hS hc⟩
  · exact ⟨inv_ne_zero hl, hsm_image_sub (i := i) sdiff_subset,
      by rw [hsm_card_image, hsm_card_sdiff hS hc]⟩

/-- **`SqMonoOrbit` is reflexive**. Project-local. -/
theorem sqMonoOrbit_refl (l : K) (i : Fin 9) (S : Finset (Fin 8)) : SqMonoOrbit l i S l i S :=
  Or.inl ⟨rfl, rfl, rfl⟩

/-- **`SqMonoOrbit` is closed under the reversal** `(j, T) ↦ (sqPerm j, ρ T)`. Project-local. -/
theorem sqMonoOrbit_rho {l l' : K} {i j : Fin 9} {S T : Finset (Fin 8)}
    (h : SqMonoOrbit l i S l' j T) :
    SqMonoOrbit l i S l' (sqPerm j) (T.image (Symmetry.gen 2)) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inl ⟨hsm_sqPerm_sqPerm i, rfl, hsm_image_image S⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hsm_sqPerm_sqPerm i, rfl, hsm_image_image _⟩))

/-- **`SqMonoOrbit` is closed under the inversion** `(l', j, T) ↦ (l'⁻¹, j, U_j \ T)` (for `S`
off the face of `i`). Project-local. -/
theorem sqMonoOrbit_inv {l l' : K} {i j : Fin 9} {S T : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) (h : SqMonoOrbit l i S l' j T) :
    SqMonoOrbit l i S l'⁻¹ j ((sqFace j)ᶜ \ T) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, (hsm_image_sdiff i S).symm⟩))
  · exact Or.inl ⟨rfl, inv_inv l, hsm_sdiff_sdiff hS⟩
  · refine Or.inr (Or.inl ⟨rfl, inv_inv l, ?_⟩)
    rw [hsm_image_sdiff]
    exact Finset.sdiff_sdiff_eq_self (hsm_image_sub hS)

end Basic

/-! ## Project-local Mathlib supplement — the two pullback shapes -/

section Pull

private theorem hsm_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  simpa [sqMono] using polyMA_sqMono l i (S := ∅) (empty_subset _)

private theorem hsm_homFace_ne_zero (l : K) (i : Fin 9) : homFace l i ≠ 0 := by
  simpa [sqMono] using sqMono_ne_zero l i (S := ∅) (empty_subset _)

private theorem hsm_polyMA_prodX (S : Finset (Fin 8)) :
    PolyMA (∏ s ∈ S, X s : MvPolynomial (Fin 8) K) := by
  rw [Multiaffine.prod_X_eq_monomial]; exact hsm_polyMA_monomial S 1

private theorem hsm_vars_prodX (S : Finset (Fin 8)) :
    (∏ s ∈ S, X s : MvPolynomial (Fin 8) K).vars ⊆ S := by
  rw [Multiaffine.prod_X_eq_monomial, vars_monomial one_ne_zero,
    Multiaffine.squarefreeExponent_support]

private theorem hsm_facePull_monomial {U A : Finset (Fin 8)} (hA : A ⊆ U) (c : K)
    (μ : Fin 8 → K × K × K × K) :
    facePull U μ (monomial (Multiaffine.squarefreeExponent A) c) =
      C c * (∏ k ∈ A, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ U \ A, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [facePull]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, apply_ite C,
    map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq U.powerset A]
  simp [hA]

private theorem hsm_facePull_prodX {U S : Finset (Fin 8)} (hS : S ⊆ U) (α β γ δ : K) :
    facePull U (fun _ ↦ (α, β, γ, δ)) (∏ s ∈ S, X s) =
      (∏ s ∈ S, (C α * X s + C β)) * ∏ t ∈ U \ S, (C γ * X t + C δ) := by
  rw [Multiaffine.prod_X_eq_monomial, hsm_facePull_monomial hS, map_one, one_mul]

private theorem hsm_cubePull_raw (l : K) (i : Fin 9) {S : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) (g : K × K × K × K) :
    cubePull (sqMono l i S) (fun _ ↦ g) =
      facePull (sqFace i) (fun _ ↦ g) (homFace l i) *
        facePull (sqFace i)ᶜ (fun _ ↦ g) (∏ s ∈ S, X s) := by
  rw [sqMono, cubePull_mul_of_disjoint (hsm_polyMA_homFace l i) (hsm_polyMA_prodX S)
    (vars_homFace_subset l i) ((hsm_vars_prodX S).trans hS) disjoint_compl_right,
    union_compl, compl_univ, prod_empty, mul_one]

/-- **Quadratic monomial pullbacks via the face pullback**: for `S ⊆ U_i`,
`cubePull (sqMono l i S) g = facePull V_i g (homFace l i) · ∏_S (α X + β) ∏_{U_i \ S} (γ X + δ)`.
Any field. Project-local. -/
theorem cubePull_sqMono (l : K) (i : Fin 9) {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ)
    (α β γ δ : K) :
    cubePull (sqMono l i S) (fun _ ↦ (α, β, γ, δ)) =
      facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i) *
        ((∏ s ∈ S, (C α * X s + C β)) * ∏ t ∈ (sqFace i)ᶜ \ S, (C γ * X t + C δ)) := by
  rw [hsm_cubePull_raw l i hS, hsm_facePull_prodX hS]

/-- **Diagonal pullback**: for `S ⊆ U_i`, `|S| = 2`,
`cubePull (sqMono l i S) (α, 0, 0, δ) = α⁴ δ⁴ · sqMono l i S`. Any field. Project-local. -/
theorem cubePull_sqMono_diag (l : K) (i : Fin 9) {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ)
    (hc : S.card = 2) (α δ : K) :
    cubePull (sqMono l i S) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 4 * δ ^ 4) * sqMono l i S := by
  rw [cubePull_sqMono l i hS, facePull_homFace_c0, sqMono]
  simp only [map_zero, zero_mul, zero_add, add_zero, mul_zero, zero_pow two_ne_zero, zero_mul]
  rw [prod_mul_distrib, prod_const, prod_const, hc, hsm_card_sdiff hS hc]
  simp only [map_mul, map_pow]
  ring

private theorem hsm_homFaceStar (l : K) (i : Fin 9) (hl : l ≠ 0) :
    homFaceStar l i = C l * homFace l⁻¹ i := by
  have e1 : homFaceStar l i = X (sqV i) * X (sqW i) + C l * X (sqU i) * X 7 := by
    fin_cases i <;> rfl
  rw [e1, hsm_homFace_uvw, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hl, C_1]
  ring

/-- **Anti-diagonal pullback**: for `S ⊆ U_i`, `|S| = 2`, `l ≠ 0`,
`cubePull (sqMono l i S) (0, β, γ, 0) = β⁴ γ⁴ l · sqMono l⁻¹ i (U_i \ S)`. Any field.
Project-local. -/
theorem cubePull_sqMono_anti {l : K} (hl : l ≠ 0) (i : Fin 9) {S : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) (hc : S.card = 2) (β γ : K) :
    cubePull (sqMono l i S) (fun _ ↦ (0, β, γ, 0)) =
      C (β ^ 4 * γ ^ 4 * l) * sqMono l⁻¹ i ((sqFace i)ᶜ \ S) := by
  rw [cubePull_sqMono l i hS, facePull_homFace_d0, sqMono, hsm_homFaceStar l i hl]
  simp only [map_zero, zero_mul, zero_add, add_zero, zero_pow two_ne_zero]
  rw [prod_mul_distrib, prod_const, prod_const, hc, hsm_card_sdiff hS hc]
  simp only [map_mul, map_pow]
  ring

end Pull

/-! ## Project-local Mathlib supplement — sign-homogeneous pullbacks -/

section Sign

private theorem hsm_coeff_prod_affine (T W : Finset (Fin 8)) (p q : Fin 8 → K) :
    (∏ k ∈ T, (C (p k) * X k + C (q k) : MvPolynomial (Fin 8) K)).coeff
        (Multiaffine.squarefreeExponent W) =
      if W ⊆ T then (∏ k ∈ W, p k) * ∏ k ∈ T \ W, q k else 0 := by
  rw [prod_add, coeff_sum]
  have e : ∀ t : Finset (Fin 8), (∏ k ∈ t, (C (p k) * X k : MvPolynomial (Fin 8) K)) *
      ∏ k ∈ T \ t, C (q k) =
        monomial (Multiaffine.squarefreeExponent t) ((∏ k ∈ t, p k) * ∏ k ∈ T \ t, q k) := by
    intro t
    rw [prod_mul_distrib, ← map_prod, ← map_prod, Multiaffine.prod_X_eq_monomial,
      C_mul_monomial, mul_one, mul_comm, C_mul_monomial, mul_comm (∏ k ∈ T \ t, q k)]
  simp only [e, coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  rw [sum_ite_eq' T.powerset W]
  simp only [mem_powerset]

private theorem hsm_prod_split {M : Type*} [CommMonoid M] {V S : Finset (Fin 8)} (hS : S ⊆ V)
    (f g : Fin 8 → M) :
    (∏ k ∈ S, f k) * ∏ k ∈ V \ S, g k = ∏ k ∈ V, if k ∈ S then f k else g k := by
  rw [← prod_sdiff hS, mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_sdiff.mp hk).2]
  · exact prod_congr rfl fun k hk ↦ by simp [hk]

/-- Squarefree coefficients of the content factor of a pullback. -/
private theorem hsm_coeff_content {U S W : Finset (Fin 8)} (hS : S ⊆ U) (hW : W ⊆ U)
    (α β γ δ : K) :
    ((∏ s ∈ S, (C α * X s + C β)) * ∏ t ∈ U \ S, (C γ * X t + C δ) :
        MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent W) =
      ∏ k ∈ U, if k ∈ W then (if k ∈ S then α else γ) else (if k ∈ S then β else δ) := by
  rw [hsm_prod_split hS]
  have e : ∀ k, (if k ∈ S then C α * X k + C β else C γ * X k + C δ :
      MvPolynomial (Fin 8) K) =
        C (if k ∈ S then α else γ) * X k + C (if k ∈ S then β else δ) := fun k ↦ by
    split_ifs <;> rfl
  simp only [e]
  rw [hsm_coeff_prod_affine, if_pos hW, hsm_prod_split hW]

/-- The parity rigidity of four affine factors in four distinct slots. -/
private theorem hsm_rigid {G : MvPolynomial (Fin 8) K} {s1 s2 t1 t2 : Fin 8}
    (h1 : s1 ≠ s2) (h2 : s1 ≠ t1) (h3 : s1 ≠ t2) (h4 : s2 ≠ t1) (h5 : s2 ≠ t2) (h6 : t1 ≠ t2)
    {α β γ δ : K} (hg : α * δ - β * γ ≠ 0) (hP : ParityPure G)
    (key : ∀ W : Finset (Fin 8), W ⊆ {s1, s2, t1, t2} →
      G.coeff (Multiaffine.squarefreeExponent W) =
        (if s1 ∈ W then α else β) * (if s2 ∈ W then α else β) *
          ((if t1 ∈ W then γ else δ) * (if t2 ∈ W then γ else δ))) :
    (β = 0 ∧ γ = 0) ∨ (α = 0 ∧ δ = 0) := by
  have par : ∀ W1 W2 : Finset (Fin 8), W1 ⊆ {s1, s2, t1, t2} → W2 ⊆ {s1, s2, t1, t2} →
      (if s1 ∈ W1 then α else β) * (if s2 ∈ W1 then α else β) *
          ((if t1 ∈ W1 then γ else δ) * (if t2 ∈ W1 then γ else δ)) ≠ 0 →
      (if s1 ∈ W2 then α else β) * (if s2 ∈ W2 then α else β) *
          ((if t1 ∈ W2 then γ else δ) * (if t2 ∈ W2 then γ else δ)) ≠ 0 →
      (Even W1.card ↔ Even W2.card) := fun W1 W2 hW1 hW2 n1 n2 ↦
    hP W1 W2 (by rw [key W1 hW1]; exact n1) (by rw [key W2 hW2]; exact n2)
  have hαβ : α * β = 0 := by
    by_contra h
    obtain ⟨hα, hβ⟩ := mul_ne_zero_iff.mp h
    by_cases hδ : δ = 0
    · have hγ : γ ≠ 0 := fun hγ ↦ hg (by rw [hδ, hγ]; ring)
      have := par {t1, t2} {s1, t1, t2} (by intro k; simp; tauto) (by intro k; simp; tauto)
        (by simp [h2, h3, h4, h5, hβ, hγ])
        (by simp [h1.symm, h4, h5, hα, hβ, hγ])
      rw [card_pair h6, card_insert_of_notMem (by simp [h2, h3]), card_pair h6] at this
      exact absurd this (by decide)
    · have := par ∅ {s1} (empty_subset _) (by intro k; simp; tauto)
        (by simp [hβ, hδ]) (by simp [h1.symm, h2.symm, h3.symm, hα, hβ, hδ])
      rw [card_empty, card_singleton] at this
      exact absurd this (by decide)
  have hγδ : γ * δ = 0 := by
    by_contra h
    obtain ⟨hγ, hδ⟩ := mul_ne_zero_iff.mp h
    by_cases hβ : β = 0
    · have hα : α ≠ 0 := fun hα ↦ hg (by rw [hβ, hα]; ring)
      have := par {s1, s2} {s1, s2, t1} (by intro k; simp; tauto) (by intro k; simp; tauto)
        (by simp [h2.symm, h3.symm, h4.symm, h5.symm, hα, hδ])
        (by simp [h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, hα, hγ, hδ])
      rw [card_pair h1, card_insert_of_notMem (by simp [h1, h2]), card_pair h4] at this
      exact absurd this (by decide)
    · have := par ∅ {t1} (empty_subset _) (by intro k; simp; tauto)
        (by simp [hβ, hδ]) (by simp [h2, h4, h6.symm, hβ, hγ, hδ])
      rw [card_empty, card_singleton] at this
      exact absurd this (by decide)
  rcases mul_eq_zero.mp hαβ with hα | hβ
  · have hβγ : β * γ ≠ 0 := fun h ↦ hg (by rw [hα, h]; ring)
    right
    exact ⟨hα, (mul_eq_zero.mp hγδ).resolve_left (right_ne_zero_of_mul hβγ)⟩
  · have hαδ : α * δ ≠ 0 := fun h ↦ hg (by rw [hβ, h]; ring)
    left
    exact ⟨hβ, (mul_eq_zero.mp hγδ).resolve_right (right_ne_zero_of_mul hαδ)⟩

/-- **Sign-homogeneous quadratic monomial pullbacks are diagonal or anti-diagonal**
(characteristic zero): for `SqMonoData l i S`, `gdet (α, β, γ, δ) ≠ 0`, `κ ≠ 0` and
`κ · cubePull (sqMono l i S) (α, β, γ, δ)` sign-homogeneous, `β = γ = 0` or `α = δ = 0`.
Project-local. -/
theorem signHom_pull_sqMono [CharZero K] {l : K} {i : Fin 9} {S : Finset (Fin 8)}
    (hd : SqMonoData l i S) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (sqMono l i S) (fun _ ↦ (α, β, γ, δ))))) :
    (β = 0 ∧ γ = 0) ∨ (α = 0 ∧ δ = 0) := by
  obtain ⟨-, hS, hc⟩ := hd
  have hMA : PolyMA (C κ * cubePull (sqMono l i S) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  rw [hsm_cubePull_raw l i hS] at hPP
  have hF0 : facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i) ≠ 0 :=
    facePull_ne_zero (hsm_polyMA_homFace l i) (hsm_homFace_ne_zero l i)
      (vars_homFace_subset l i) hg
  have hGP := parityPure_right_of_mul (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
    (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) disjoint_compl_right hPP hF0
  rw [hsm_facePull_prodX hS] at hGP
  obtain ⟨s1, s2, h12, rfl⟩ := card_eq_two.mp hc
  obtain ⟨t1, t2, ht12, hT⟩ := card_eq_two.mp (hsm_card_sdiff hS hc)
  have ht1 : t1 ∈ (sqFace i)ᶜ \ {s1, s2} := by rw [hT]; simp
  have ht2 : t2 ∈ (sqFace i)ᶜ \ {s1, s2} := by rw [hT]; simp
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ht1 ht2
  have hU : (sqFace i)ᶜ = {s1, s2, t1, t2} := by
    rw [← union_sdiff_of_subset hS, hT]
    ext k; simp; tauto
  simp only [gdet] at hg
  refine hsm_rigid h12 (Ne.symm ht1.2.1) (Ne.symm ht2.2.1) (Ne.symm ht1.2.2) (Ne.symm ht2.2.2)
    ht12 hg hGP fun W hW ↦ ?_
  rw [hsm_coeff_content hS (hU ▸ hW), hU]
  rw [prod_insert (by simp [h12, Ne.symm ht1.2.1, Ne.symm ht2.2.1]),
    prod_insert (by simp [Ne.symm ht1.2.2, Ne.symm ht2.2.2]),
    prod_insert (by simp [ht12]), prod_singleton]
  simp [h12, Ne.symm h12, ht1.2.1, ht1.2.2, ht2.2.1, ht2.2.2]
  ring_nf

end Sign

/-! ## Project-local Mathlib supplement — the twist-closed quadratic monomial family -/

section Closed

private theorem hsm_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

/-- **Members of the quadratic monomial family are multi-affine** (for `SqMonoData l i S`).
Project-local. -/
theorem polyMA_of_sqMonoFamily {l : K} {i : Fin 9} {S : Finset (Fin 8)} (hd : SqMonoData l i S)
    (R : MvPolynomial (Fin 8) K) (hR : sqMonoFamily l i S R) : PolyMA R := by
  obtain ⟨t, -, l', j, T, hb, rfl⟩ := hR
  exact hsm_polyMA_C_mul (polyMA_sqMono l' j (sqMonoData_of_orbit hd hb).2.1) t

private theorem hsm_sqSign_ne_zero (i : Fin 9) : (sqSign i : K) ≠ 0 := by
  fin_cases i <;> simp [sqSign]

private theorem hsm_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

private theorem hsm_twist_ne_zero (i : Fin 9) (S : Finset (Fin 8)) :
    (sqSign i * ∏ s ∈ S, checkerboard s : K) ≠ 0 :=
  mul_ne_zero (hsm_sqSign_ne_zero i) (prod_ne_zero_iff.mpr fun k _ ↦ hsm_chi_ne_zero k)

private theorem hsm_twist_C (c l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    twist checkerboard (evalP (C c * sqMono l i S)) =
      evalP (C (c * (sqSign i * ∏ s ∈ S, checkerboard s)) * sqMono l i S) := by
  funext f
  have h := congrFun (twist_sqMono l i S) f
  simp only [twist, evalP, eval_mul, eval_C] at h ⊢
  rw [h]
  ring

/-- The reduction of a sign-homogeneous common-orbit image of a family member. -/
private theorem hsm_reduce [CharZero K] {l l' t κ : K} {i j : Fin 9} {S T : Finset (Fin 8)}
    (hd : SqMonoData l i S) (hb : SqMonoOrbit l i S l' j T) (ht : t ≠ 0) (hκ : κ ≠ 0)
    (ε : Bool) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (cond ε (rename (Symmetry.gen 2) (C t * sqMono l' j T))
      (C t * sqMono l' j T)) (fun _ ↦ g)))) :
    ∃ c l'' j'' T'', c ≠ 0 ∧ SqMonoOrbit l i S l'' j'' T'' ∧
      C κ * cubePull (cond ε (rename (Symmetry.gen 2) (C t * sqMono l' j T))
        (C t * sqMono l' j T)) (fun _ ↦ g) = C c * sqMono l'' j'' T'' := by
  have hsrc : ∃ j' T', SqMonoOrbit l i S l' j' T' ∧
      cond ε (rename (Symmetry.gen 2) (C t * sqMono l' j T)) (C t * sqMono l' j T) =
        C t * sqMono l' j' T' := by
    cases ε
    · exact ⟨j, T, hb, rfl⟩
    · exact ⟨_, _, sqMonoOrbit_rho hb, by rw [Bool.cond_true, map_mul, rename_C, rename_sqMono]⟩
  obtain ⟨j', T', hb', hsrc⟩ := hsrc
  rw [hsrc, cubePull_C_mul, ← mul_assoc, ← C_mul] at hs ⊢
  have hD := sqMonoData_of_orbit hd hb'
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_sqMono hD hg (mul_ne_zero hκ ht) hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [gdet, mul_zero, sub_zero] at hg
    refine ⟨κ * t * (α ^ 4 * δ ^ 4), l', j', T', mul_ne_zero (mul_ne_zero hκ ht)
      (mul_ne_zero (pow_ne_zero 4 (left_ne_zero_of_mul hg))
        (pow_ne_zero 4 (right_ne_zero_of_mul hg))), hb', ?_⟩
    rw [cubePull_sqMono_diag l' j' hD.2.1 hD.2.2, ← mul_assoc, ← C_mul]
  · simp only [gdet, zero_mul, zero_sub, ne_eq, neg_eq_zero] at hg
    refine ⟨κ * t * (β ^ 4 * γ ^ 4 * l'), l'⁻¹, j', (sqFace j')ᶜ \ T',
      mul_ne_zero (mul_ne_zero hκ ht) (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 4 (left_ne_zero_of_mul hg)) (pow_ne_zero 4 (right_ne_zero_of_mul hg)))
        hD.1), sqMonoOrbit_inv hd.2.1 hb', ?_⟩
    rw [cubePull_sqMono_anti hD.1 j' hD.2.1 hD.2.2, ← mul_assoc, ← C_mul]

/-- **The quadratic monomial family is twist-closed** (characteristic zero,
`SqMonoData l i S`). Project-local. -/
theorem twistClosed_sqMonoFamily [CharZero K] {l : K} {i : Fin 9} {S : Finset (Fin 8)}
    (hd : SqMonoData l i S) : TwistClosed (sqMonoFamily l i S) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨t, ht0, l', j, T, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨c, l'', j'', T'', hc, horb, heq⟩ := hsm_reduce hd hb ht0 hκ ε hg hsign
  rw [heq, hsm_twist_C] at ht
  have hD := sqMonoData_of_orbit hd horb
  have hne := mul_ne_zero hc (hsm_twist_ne_zero (K := K) j'' T'')
  refine ⟨_, ⟨_, hne, l'', j'', T'', horb, rfl⟩, 1, one_ne_zero, false, (1, 0, 0, 1),
    by simp [gdet], ?_⟩
  rw [Bool.cond_false, cubePull_id (hsm_polyMA_C_mul (polyMA_sqMono l'' j'' hD.2.1) _), C_1,
    one_mul]
  exact MvPolynomial.funext fun x ↦ congrFun ht x

end Closed

/-! ## Project-local Mathlib supplement — a declared inversion step -/

section Witness

/-- **The all-ones initial datum** (eleven ones). Project-local. -/
def onesInitial : Initial K := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

private theorem hsm_eval_update (l : K) (i : Fin 9) {S : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) (f : Fin 8 → K) (y : K) :
    evalP (sqMono l i S) (update f 7 y) =
      (f (sqU i) * y + l * f (sqV i) * f (sqW i)) * ∏ s ∈ S, f s := by
  obtain ⟨-, h7, -, -, hu, -, hv, hw⟩ := hsm_facts i
  simp only [evalP, sqMono, hsm_homFace_uvw, eval_mul, eval_add, eval_X, eval_C, map_prod,
    update_self, update_of_ne hu, update_of_ne hv, update_of_ne hw]
  rw [prod_congr rfl fun s hs ↦
    update_of_ne (fun h : s = 7 ↦ mem_compl.mp (hS hs) (h ▸ h7)) y f]

/-- On a face with nonzero entries, the slope and the solved value are nonzero. -/
private theorem hsm_face_ne {l : K} (hl : l ≠ 0) (i : Fin 9) {S : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) (f : Fin 8 → K) (hf : ∀ k, k ≠ 7 → f k ≠ 0) :
    slope (evalP (sqMono l i S)) f ≠ 0 ∧ solve (evalP (sqMono l i S)) f ≠ 0 := by
  obtain ⟨-, h7, -, -, hu, -, hv, hw⟩ := hsm_facts i
  have hP : ∏ s ∈ S, f s ≠ 0 :=
    prod_ne_zero_iff.mpr fun s hs ↦ hf s fun h ↦ mem_compl.mp (hS hs) (h ▸ h7)
  have hsl : slope (evalP (sqMono l i S)) f = f (sqU i) * ∏ s ∈ S, f s := by
    rw [slope, hsm_eval_update l i hS, hsm_eval_update l i hS]; ring
  have hsl0 : slope (evalP (sqMono l i S)) f ≠ 0 := by
    rw [hsl]; exact mul_ne_zero (hf _ hu) hP
  refine ⟨hsl0, ?_⟩
  rw [solve, hsm_eval_update l i hS]
  refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ?_ hP)) hsl0
  simp only [mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero hl (hf _ hv)) (hf _ hw)

private theorem hsm_face_entries {a b c d e f g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∀ k, k ≠ 7 → face a b c d e f g k ≠ 0 := by
  intro k hk
  fin_cases k <;> simp_all [face]

/-- **The all-ones datum is a pole-avoiding witness** for `sqMono l i S` and the Möbius map
with `(a, c) = (0, 1)` (any field, `SqMonoData l i S`): every slope and every one of the nineteen
values is nonzero. Project-local. -/
theorem mobiusPoleWitness_sqMono {l : K} {i : Fin 9} {S : Finset (Fin 8)}
    (hd : SqMonoData l i S) :
    MobiusPoleWitness (evalP (sqMono l i S)) 0 1 onesInitial := by
  obtain ⟨hl, hS, -⟩ := hd
  have o : (1 : K) ≠ 0 := one_ne_zero
  have L := hsm_face_ne hl i hS _ (hsm_face_entries o o o o o o o)
  set z := solve (evalP (sqMono l i S)) (face 1 1 1 1 1 1 1) with hz_def
  have U := hsm_face_ne hl i hS _ (hsm_face_entries o o o o L.2 L.2 L.2)
  set t := solve (evalP (sqMono l i S)) (face 1 1 1 1 z z z) with ht_def
  refine ⟨⟨L.1, L.1, L.1, L.1, U.1, U.1, U.1, U.1⟩, fun x hx ↦ ?_⟩
  have hall : ∀ y ∈ ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, z, z, z, z, t, t, t, t] : List K),
      y ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨o, o, o, o, o, o, o, o, o, o, o, L.2, L.2, L.2, L.2, U.2, U.2, U.2, U.2⟩
  have := hall x hx
  simpa using this

/-- **A declared inversion step** (any field, `SqMonoData l i S`):
`sqMono l i S ~ sqMono l⁻¹ i (U_i \ S)` under the declared relation, via the constant pullback
`(0, 1, 1, 0)` with the all-ones witness and a scalar step. Project-local. -/
theorem u0DeclEquiv_sqMono_inv {l : K} {i : Fin 9} {S : Finset (Fin 8)}
    (hd : SqMonoData l i S) :
    U0DeclEquiv (evalP (sqMono l i S)) (evalP (sqMono l⁻¹ i ((sqFace i)ᶜ \ S))) := by
  obtain ⟨hl, hS, hc⟩ := hd
  have h1 := u0DeclStep_cubePull_const (polyMA_sqMono l i hS)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet])
    ⟨_, mobiusPoleWitness_sqMono ⟨hl, hS, hc⟩⟩
  rw [cubePull_sqMono_anti hl i hS hc, one_pow, one_mul, one_mul] at h1
  have hM := polyMA_sqMono l⁻¹ i (sdiff_subset (s := (sqFace i)ᶜ) (t := S))
  have h2 : U0DeclStep (evalP (C l * sqMono l⁻¹ i ((sqFace i)ᶜ \ S)))
      (evalP (sqMono l⁻¹ i ((sqFace i)ᶜ \ S))) :=
    ⟨multiAffine_evalP (hsm_polyMA_C_mul hM l), multiAffine_evalP hM,
      Or.inl ⟨l⁻¹, inv_ne_zero hl, by
        funext f
        simp only [evalP, eval_mul, eval_C]
        rw [← mul_assoc, inv_mul_cancel₀ hl, one_mul]⟩⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)

end Witness

/-! ## Face pairings with quadratic monomial content modulo the declared relation -/

section Iff

private theorem hsm_disj12 (i : Fin 9) :
    Disjoint ({sqU i, 7} : Finset (Fin 8)) {sqV i, sqW i} := by
  revert i; decide

private theorem hsm_label :
    ∀ i j : Fin 9, ({sqU i, 7} : Finset (Fin 8)) = {sqU j, 7} →
      ({sqV i, sqW i} : Finset (Fin 8)) = {sqV j, sqW j} → i = j := by
  decide

private theorem hsm_inter {i : Fin 9} {S : Finset (Fin 8)} (hS : S ⊆ (sqFace i)ᶜ) :
    ({sqU i, 7} ∪ S) ∩ ({sqV i, sqW i} ∪ S) = S := by
  ext k
  constructor
  · intro hk
    obtain ⟨h1, h2⟩ := mem_inter.mp hk
    rcases mem_union.mp h1 with h1 | h1
    · rcases mem_union.mp h2 with h2 | h2
      · exact absurd h2 (disjoint_left.mp (hsm_disj12 i) h1)
      · exact absurd h2 (disjoint_left.mp (hsm_disj1 hS) h1)
    · exact h1
  · intro hk
    exact mem_inter.mpr ⟨mem_union_right _ hk, mem_union_right _ hk⟩

/-- Identification: a nonzero multiple of a quadratic monomial kind determines its data. -/
private theorem hsm_ident {l l' c : K} {i j : Fin 9} {S T : Finset (Fin 8)}
    (hd : SqMonoData l i S) (hd' : SqMonoData l' j T)
    (h : sqMono l i S = C c * sqMono l' j T) : l = l' ∧ i = j ∧ S = T := by
  obtain ⟨hl, hS, -⟩ := hd
  obtain ⟨-, hT, -⟩ := hd'
  have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({sqU i, 7} ∪ S))) h
  have e2 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ({sqV i, sqW i} ∪ S))) h
  simp only [coeff_C_mul, hsm_coeff l i hS, hsm_coeff l' j hT] at e1 e2
  rw [if_pos trivial, if_neg (hsm_ne (i := i) (S := S) hS),
    if_neg (hsm_ne (i := i) (S := S) hT),
    add_zero, add_zero] at e1
  rw [if_pos trivial, if_neg (hsm_ne (i := i) (S := S) hS).symm,
    if_neg (hsm_ne (i := j) (S := T) hS).symm, zero_add, zero_add] at e2
  have hA : {sqU j, 7} ∪ T = ({sqU i, 7} ∪ S : Finset (Fin 8)) := by
    by_contra hA
    rw [if_neg hA, mul_zero] at e1
    exact one_ne_zero e1
  rw [if_pos hA, mul_one] at e1
  have hB : {sqV j, sqW j} ∪ T = ({sqV i, sqW i} ∪ S : Finset (Fin 8)) := by
    by_contra hB
    rw [if_neg hB, mul_zero] at e2
    exact hl e2
  rw [if_pos hB, ← e1, one_mul] at e2
  have hST : S = T := by
    rw [← hsm_inter hS, ← hsm_inter hT, hA, hB]
  subst hST
  have h1 : ({sqU i, 7} : Finset (Fin 8)) = {sqU j, 7} := by
    rw [← union_sdiff_cancel_right (hsm_disj1 hS), ← union_sdiff_cancel_right (hsm_disj1 hT),
      hA]
  have h2 : ({sqV i, sqW i} : Finset (Fin 8)) = {sqV j, sqW j} := by
    rw [← union_sdiff_cancel_right (hsm_disj2 hS), ← union_sdiff_cancel_right (hsm_disj2 hT),
      hB]
  exact ⟨e2, hsm_label i j h1 h2, rfl⟩

private theorem hsm_step_rho {l : K} {i : Fin 9} {S : Finset (Fin 8)}
    (hS : S ⊆ (sqFace i)ᶜ) :
    U0DeclEquiv (evalP (sqMono l i S))
      (evalP (sqMono l (sqPerm i) (S.image (Symmetry.gen 2)))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_sqMono l i hS),
    multiAffine_evalP (polyMA_sqMono l (sqPerm i) (hsm_image_sub hS)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_sqMono])))⟩

/-- **Face pairings with quadratic monomial content modulo the declared relation**
(characteristic zero): for `SqMonoData l i S` and `SqMonoData l' j T`,
`homFace l i · X_S` and `homFace l' j · X_T` are declared-equivalent iff `(l', j, T)` lies in the
orbit of `(l, i, S)` under reversal and inversion `(λ, i, S) ↦ (λ⁻¹, i, U_i \ S)`. In particular
`{l, l⁻¹}` and the kernel label up to `sqPerm` are invariants. Project-local; one kind of the
reducible list (face pairing × two-slot monomial content), not a classification of reducible
forms, not O2-complete, not a BHCC statement. -/
theorem u0DeclEquiv_sqMono_iff [CharZero K] {l l' : K} {i j : Fin 9} {S T : Finset (Fin 8)}
    (hd : SqMonoData l i S) (hd' : SqMonoData l' j T) :
    U0DeclEquiv (evalP (sqMono l i S)) (evalP (sqMono l' j T)) ↔
      SqMonoOrbit l i S l' j T := by
  constructor
  · intro h
    obtain ⟨R, ⟨t, ht, l2, j2, T2, hb2, rfl⟩, hc⟩ :=
      comOrbitSet_of_u0DeclEquiv (polyMA_of_sqMonoFamily hd) (twistClosed_sqMonoFamily hd)
        ⟨1, one_ne_zero, l, i, S, sqMonoOrbit_refl l i S, by rw [C_1, one_mul]⟩ h
    obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
    have hs := hE ▸ signHom_sqMono l' j T
    obtain ⟨c, l3, j3, T3, -, horb, heq⟩ := hsm_reduce hd hb2 ht hκ ε hg hs
    rw [heq] at hE
    obtain ⟨rfl, rfl, rfl⟩ := hsm_ident hd' (sqMonoData_of_orbit hd horb) hE
    exact horb
  · obtain ⟨hl, hS, hc⟩ := hd
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Relation.EqvGen.refl _
    · exact hsm_step_rho hS
    · exact u0DeclEquiv_sqMono_inv ⟨hl, hS, hc⟩
    · exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_sqMono_inv ⟨hl, hS, hc⟩)
        (hsm_step_rho sdiff_subset)

end Iff

end

end IntegrableSystems.CubeType.HomRedSqMono
