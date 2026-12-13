module

public import IntegrableSystems.Classification.CubeTypeHomRedEdgeQuad
public import IntegrableSystems.Classification.CubeTypeHomRedSqMono

/-!
# Face pairings with quadratic content

Blueprint chapter `Classification_CubeTypeHomRedSqQuad` (queue Q18 k2, O2-E (b2)).

Scope: one kind of the reducible list, the quartic forms `homFace l i · quadPoly q` (face pairing
× quadratic content in the four slots `U_i = (sqFace i)ᶜ`), `l ≠ 0`; characteristic zero where
stated. The parity analysis of their constant pullbacks: rigidity holds except exactly on the
stratum `l = ±1`, `αδ + βγ = 0`, `q` complement-symmetric or complement-antisymmetric
(`SqNadm`). Not the declared classification of the kind (no iff modulo `U0DeclEquiv` here), not a
classification of reducible forms, not O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqQuad

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint polyMA_mul_of_disjoint
    cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedLinPull
  (ParityPure parityPure_of_signHom parityPure_C_mul_iff parityPure_right_of_mul
    parityPure_left_of_mul)
open IntegrableSystems.CubeType.HomRedQuadPull
  (quadPoly coeff_quadPoly coeff_quadPoly_of_card_ne rename_quadPoly facePull_quadPoly
    quadE quadW coeff_facePull_quadPoly)
open IntegrableSystems.CubeType.HomRedEdgeQuad
  (rowSum quadTot antiQuadOn facePull_quadPoly_c0 facePull_quadPoly_d0)
open IntegrableSystems.CubeType.HomRedSqPull
  (sqFace sqPerm sqSign homFaceStar sqU sqV sqW vars_homFace_subset facePull_homFace
    facePull_homFace_c0 facePull_homFace_d0 facePull_ne_zero mem_sqFace_sqPerm)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — face pairings with quadratic content -/

section Defs

/-- **Face pairings with quadratic content** `homFace l i · quadPoly q`. Project-local (Q18). -/
def sqQuad (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  homFace l i * quadPoly q

/-- **The anti-diagonal shape** `homFaceStar l i · antiQuadOn U_i q`. Project-local (Q18). -/
def antiSqQuad (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) : MvPolynomial (Fin 8) K :=
  homFaceStar l i * antiQuadOn (sqFace i)ᶜ q

/-- **Data of the kind**: `l ≠ 0`, `q` symmetric with zero diagonal, supported on pairs off the
face of `i`, and nonzero. Project-local (Q18). -/
def SqQData (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) : Prop :=
  l ≠ 0 ∧ (∀ s t, q s t = q t s) ∧ (∀ s, q s s = 0) ∧
    (∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) ∧ ∃ s t, q s t ≠ 0

/-- **The exceptional stratum**: `l = ±1` and the content is complement-symmetric or
complement-antisymmetric (`antiQuadOn U_i q = ± quadPoly q`). Project-local (Q18). -/
def SqNadm (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) : Prop :=
  (l = 1 ∨ l = -1) ∧
    (antiQuadOn (sqFace i)ᶜ q = quadPoly q ∨ antiQuadOn (sqFace i)ᶜ q = -quadPoly q)

end Defs

section Helpers

private theorem hsqq_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

private theorem hsqq_homFaceStar_uvw (l : K) (i : Fin 9) :
    homFaceStar l i = X (sqV i) * X (sqW i) + C l * X (sqU i) * X 7 := by
  fin_cases i <;> rfl

private theorem hsqq_u7 (i : Fin 9) : sqU i ≠ 7 := by revert i; decide
private theorem hsqq_vw (i : Fin 9) : sqV i ≠ sqW i := by revert i; decide

private theorem hsqq_polyMA_add {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P + Q) := fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP v) (hQ v))

private theorem hsqq_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hsqq_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hsqq_polyMA_XX {s t : Fin 8} (hst : s ≠ t) :
    PolyMA (X s * X t : MvPolynomial (Fin 8) K) := by
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {s, t}
  rwa [IntegrableSystems.CubeType.HomRedDecl.mono, prod_pair hst] at this

private theorem hsqq_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  rw [hsqq_homFace_uvw, mul_assoc]
  exact hsqq_polyMA_add (hsqq_polyMA_XX (hsqq_u7 i))
    (hsqq_polyMA_C_mul (hsqq_polyMA_XX (hsqq_vw i)) l)

private theorem hsqq_polyMA_quadPoly (q : Fin 8 → Fin 8 → K) : PolyMA (quadPoly q) := by
  refine hsqq_polyMA_sum _ _ fun s _ ↦ hsqq_polyMA_sum _ _ fun t _ ↦ ?_
  split_ifs with h
  · exact hsqq_polyMA_C_mul (hsqq_polyMA_XX h.ne) _
  · intro v; simp

private theorem hsqq_supp {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    ∀ s t, q s t ≠ 0 → s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ := fun s t h ↦ by
  simpa only [mem_compl] using hU s t h

private theorem hsqq_vars_quadPoly {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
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

private theorem hsqq_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem hsqq_homFace_monomial (l : K) (i : Fin 9) :
    homFace l i = monomial (Multiaffine.squarefreeExponent {sqU i, 7}) 1 +
      monomial (Multiaffine.squarefreeExponent {sqV i, sqW i}) l := by
  rw [hsqq_homFace_uvw, ← Multiaffine.prod_X_eq_monomial, prod_pair (hsqq_u7 i), mul_assoc,
    ← prod_pair (hsqq_vw i), Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hsqq_coeff_homFace (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    (homFace l i).coeff (Multiaffine.squarefreeExponent S) =
      (if ({sqU i, 7} : Finset (Fin 8)) = S then 1 else 0) +
        (if ({sqV i, sqW i} : Finset (Fin 8)) = S then l else 0) := by
  rw [hsqq_homFace_monomial, hsqq_coeff_add, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hsqq_pair_ne (i : Fin 9) :
    ({sqV i, sqW i} : Finset (Fin 8)) ≠ {sqU i, 7} := by revert i; decide

private theorem hsqq_homFace_ne_zero (l : K) (i : Fin 9) : homFace l i ≠ 0 := by
  intro h
  have := hsqq_coeff_homFace l i {sqU i, 7}
  rw [h] at this
  simp [hsqq_pair_ne i] at this

private theorem hsqq_quadPoly_ne_zero {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hdiag : ∀ s, q s s = 0) (hq : ∃ s t, q s t ≠ 0) : quadPoly q ≠ 0 := by
  obtain ⟨s, t, hst⟩ := hq
  have hne : s ≠ t := fun h ↦ hst (h ▸ hdiag s)
  intro h
  have := coeff_quadPoly hsym hne
  rw [h] at this
  exact hst (by rw [← this]; simp)

private theorem hsqq_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hsqq_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hsqq_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

private theorem hsqq_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hsqq_sqPerm_sqPerm (i : Fin 9) : sqPerm (sqPerm i) = i := by
  fin_cases i <;> rfl

private theorem hsqq_sqSign_ne_zero (i : Fin 9) : (sqSign i : K) ≠ 0 := by
  fin_cases i <;> simp [sqSign]

private theorem hsqq_sqSign_sq (i : Fin 9) : (sqSign i : K) * sqSign i = 1 := by
  fin_cases i <;> simp [sqSign]

private theorem hsqq_card_compl (i : Fin 9) : (sqFace i)ᶜ.card = 4 := by revert i; decide

end Helpers

/-! ## Elementary facts -/

section Basic

/-- **Variables of the content** lie in `U_i` under the support clause. Any field. Project-local. -/
theorem vars_quadPoly_subset_compl {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) : (quadPoly q).vars ⊆ (sqFace i)ᶜ :=
  hsqq_vars_quadPoly (hsqq_supp hU)

/-- **Face pairings with quadratic content are multi-affine** (support clause). Any field.
Project-local. -/
theorem polyMA_sqQuad (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) : PolyMA (sqQuad l i q) :=
  polyMA_mul_of_disjoint (hsqq_polyMA_homFace l i) (hsqq_polyMA_quadPoly q)
    (vars_homFace_subset l i) (vars_quadPoly_subset_compl hU) disjoint_compl_right

/-- **Face pairings with quadratic content are nonzero** (`SqQData`). Any field. Project-local. -/
theorem sqQuad_ne_zero {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q) :
    sqQuad l i q ≠ 0 := by
  obtain ⟨-, hsym, hdiag, -, hq⟩ := hd
  exact mul_ne_zero (hsqq_homFace_ne_zero l i) (hsqq_quadPoly_ne_zero hsym hdiag hq)

/-- **Face pairings with quadratic content are sign-homogeneous** (`ε = 1`; homogeneous of degree
four). Any field. Project-local. -/
theorem signHom_sqQuad (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) :
    SignHom (evalP (sqQuad l i q)) := by
  refine ⟨1, fun f ↦ ?_⟩
  simp only [evalP, sqQuad, hsqq_homFace_uvw, quadPoly, map_mul, map_add, map_sum, eval_X,
    eval_C, mul_sum, one_mul]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

private theorem hsqq_rename_homFace (l : K) (i : Fin 9) :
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

/-- **Renaming by the reversal**: `rename ρ (sqQuad l i q) = sqQuad l (sqPerm i) (q ∘ (ρ × ρ))`
for symmetric `q`. Any field. Project-local. -/
theorem rename_sqQuad (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) :
    rename (Symmetry.gen 2) (sqQuad l i q) =
      sqQuad l (sqPerm i) fun s t ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 t) := by
  rw [sqQuad, map_mul, hsqq_rename_homFace, rename_quadPoly hsym, sqQuad]

private theorem hsqq_twist_homFace (l : K) (i : Fin 9) (f : Fin 8 → K) :
    MvPolynomial.eval (fun j ↦ checkerboard j * f j) (homFace l i) =
      sqSign i * MvPolynomial.eval f (homFace l i) := by
  fin_cases i <;> simp [homFace, checkerboard, sqSign] <;> ring

private theorem hsqq_twist_homFaceStar (l : K) (i : Fin 9) (f : Fin 8 → K) :
    MvPolynomial.eval (fun j ↦ checkerboard j * f j) (homFaceStar l i) =
      sqSign i * MvPolynomial.eval f (homFaceStar l i) := by
  fin_cases i <;> simp [homFaceStar, checkerboard, sqSign] <;> ring

/-- **The checkerboard twist of a face pairing with quadratic content**:
`twist χ (sqQuad l i q) = sqQuad l i q^χ`, `q^χ_{st} = sqSign i · χ_s χ_t q_{st}`. Any field.
Project-local. -/
theorem twist_sqQuad (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) :
    twist checkerboard (evalP (sqQuad l i q)) =
      evalP (sqQuad l i fun s t ↦ sqSign i * (checkerboard s * checkerboard t * q s t)) := by
  funext f
  simp only [twist, evalP, sqQuad, eval_mul, hsqq_twist_homFace, quadPoly, map_sum, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · simp only [map_mul, eval_C, eval_X]; ring
  · simp

/-- `∏_{u ∈ U_i \ {s,t}} χ_u = χ_s χ_t` for distinct `s, t ∈ U_i`. -/
private theorem hsqq_prod_sdiff_chi (i : Fin 9) {s t : Fin 8} (hst : s ≠ t)
    (hs : s ∈ (sqFace i)ᶜ) (ht : t ∈ (sqFace i)ᶜ) :
    ∏ u ∈ (sqFace i)ᶜ \ {s, t}, (checkerboard u : K) = checkerboard s * checkerboard t := by
  have hU : ∏ u ∈ (sqFace i)ᶜ, (checkerboard u : K) = 1 := by
    have e : ∀ j : Fin 9, (sqFace j)ᶜ = ![{0, 2, 3, 6}, {0, 2, 3, 6}, {0, 2, 3, 6}, {0, 1, 3, 5},
        {0, 1, 3, 5}, {0, 1, 3, 5}, {0, 1, 2, 4}, {0, 1, 2, 4}, {0, 1, 2, 4}] j := by decide
    rw [e]
    fin_cases i <;> simp [checkerboard]
  have hsub : ({s, t} : Finset (Fin 8)) ⊆ (sqFace i)ᶜ :=
    insert_subset_iff.mpr ⟨hs, singleton_subset_iff.mpr ht⟩
  have h2 := prod_sdiff hsub (f := fun u ↦ (checkerboard u : K))
  rw [hU, prod_pair hst] at h2
  linear_combination (checkerboard s * checkerboard t : K) * h2 -
    (∏ u ∈ (sqFace i)ᶜ \ {s, t}, (checkerboard u : K)) *
      (checkerboard t * checkerboard t) * hsqq_chi_sq (K := K) s -
    (∏ u ∈ (sqFace i)ᶜ \ {s, t}, (checkerboard u : K)) * hsqq_chi_sq (K := K) t

/-- **The checkerboard twist of the anti-diagonal shape** (support clause):
`twist χ (antiSqQuad l i q) = antiSqQuad l i q^χ`. Any field. Project-local. -/
theorem twist_antiSqQuad (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    twist checkerboard (evalP (antiSqQuad l i q)) =
      evalP (antiSqQuad l i fun s t ↦ sqSign i * (checkerboard s * checkerboard t * q s t)) := by
  funext f
  simp only [twist, evalP, antiSqQuad, eval_mul, hsqq_twist_homFaceStar, antiQuadOn, map_sum,
    mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · simp only [map_mul, eval_C, map_prod, eval_X]
    by_cases hq : q s t = 0
    · simp [hq]
    · obtain ⟨hs, ht⟩ := hsqq_supp hU s t hq
      rw [prod_mul_distrib, hsqq_prod_sdiff_chi i h.ne hs ht]
      ring
  · simp

end Basic

/-! ## Project-local Mathlib supplement — pullbacks of face pairings with quadratic content -/

section Pull

/-- **The pullback factors**: under the support clause,
`cubePull (sqQuad l i q) g = facePull V_i g (homFace l i) · facePull U_i g (quadPoly q)`. Any field.
Project-local. -/
theorem cubePull_sqQuad_facePull (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (g : K × K × K × K) :
    cubePull (sqQuad l i q) (fun _ ↦ g) =
      facePull (sqFace i) (fun _ ↦ g) (homFace l i) *
        facePull (sqFace i)ᶜ (fun _ ↦ g) (quadPoly q) := by
  rw [sqQuad, cubePull_mul_of_disjoint (hsqq_polyMA_homFace l i) (hsqq_polyMA_quadPoly q)
    (vars_homFace_subset l i) (vars_quadPoly_subset_compl hU) disjoint_compl_right,
    union_compl, compl_univ, prod_empty, mul_one]

/-- **Diagonal pullback**: `cubePull (sqQuad l i q) (α, 0, 0, δ) = α⁴ δ⁴ · sqQuad l i q` (`q`
symmetric, zero diagonal, support clause). Any field. Project-local. -/
theorem cubePull_sqQuad_diag (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (α δ : K) :
    cubePull (sqQuad l i q) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 4 * δ ^ 4) * sqQuad l i q := by
  rw [cubePull_sqQuad_facePull l i hU, facePull_homFace_c0,
    facePull_quadPoly_c0 hsym hdiag (hsqq_supp hU), hsqq_card_compl, sqQuad]
  simp only [mul_zero, zero_mul, add_zero, map_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  simp only [map_mul, map_pow]
  ring

/-- **Anti-diagonal pullback**: `cubePull (sqQuad l i q) (0, β, γ, 0) = β⁴ γ⁴ · antiSqQuad l i q`
(`q` symmetric, zero diagonal, support clause). Any field. Project-local. -/
theorem cubePull_sqQuad_anti (l : K) (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (β γ : K) :
    cubePull (sqQuad l i q) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 4 * γ ^ 4) * antiSqQuad l i q := by
  rw [cubePull_sqQuad_facePull l i hU, facePull_homFace_d0,
    facePull_quadPoly_d0 hsym hdiag (hsqq_supp hU), hsqq_card_compl, antiSqQuad]
  simp only [zero_mul, add_zero, map_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  simp only [map_mul, map_pow]
  ring

end Pull

/-! ## Project-local Mathlib supplement — parity of the kernel pull -/

section Kernel

/-- Squarefree coefficients of a product of affine factors in distinct variables. -/
private theorem hsqq_coeff_prod_affine (T W : Finset (Fin 8)) (p r : Fin 8 → K) :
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

private theorem hsqq_prod_split {V S : Finset (Fin 8)} (hS : S ⊆ V)
    (f g : Fin 8 → MvPolynomial (Fin 8) K) :
    (∏ k ∈ S, f k) * ∏ k ∈ V \ S, g k = ∏ k ∈ V, if k ∈ S then f k else g k := by
  rw [← prod_sdiff hS, mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_sdiff.mp hk).2]
  · exact prod_congr rfl fun k hk ↦ by simp [hk]

private theorem hsqq_sub1 (i : Fin 9) : ({sqU i, 7} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide
private theorem hsqq_sub2 (i : Fin 9) : ({sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide

/-- Squarefree coefficients of the face pullback of a face pairing. -/
private theorem hsqq_coeff_facePull_homFace (l : K) (i : Fin 9) (α β γ δ : K)
    {W : Finset (Fin 8)} (hW : W ⊆ sqFace i) :
    (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
        (Multiaffine.squarefreeExponent W) =
      (∏ k ∈ W, if k ∈ ({sqU i, 7} : Finset (Fin 8)) then α else γ) *
          (∏ k ∈ sqFace i \ W, if k ∈ ({sqU i, 7} : Finset (Fin 8)) then β else δ) +
        l * ((∏ k ∈ W, if k ∈ ({sqV i, sqW i} : Finset (Fin 8)) then α else γ) *
          (∏ k ∈ sqFace i \ W, if k ∈ ({sqV i, sqW i} : Finset (Fin 8)) then β else δ)) := by
  have key : ∀ S ∈ (sqFace i).powerset,
      (C ((homFace l i).coeff (Multiaffine.squarefreeExponent S)) *
          (∏ k ∈ S, (C α * X k + C β)) *
          ∏ k ∈ sqFace i \ S, (C γ * X k + C δ) : MvPolynomial (Fin 8) K).coeff
          (Multiaffine.squarefreeExponent W) =
        (homFace l i).coeff (Multiaffine.squarefreeExponent S) *
          ((∏ k ∈ W, if k ∈ S then α else γ) * ∏ k ∈ sqFace i \ W, if k ∈ S then β else δ) := by
    intro S hS
    rw [mul_assoc, coeff_C_mul, hsqq_prod_split (mem_powerset.mp hS)]
    have e : ∀ k, (if k ∈ S then C α * X k + C β else C γ * X k + C δ :
        MvPolynomial (Fin 8) K) =
          C (if k ∈ S then α else γ) * X k + C (if k ∈ S then β else δ) := fun k ↦ by
      split_ifs <;> rfl
    simp only [e]
    rw [hsqq_coeff_prod_affine, ite_eq_left_of_eq_true _ _ (eq_true hW)]
  rw [facePull, coeff_sum, sum_congr rfl key]
  simp only [hsqq_coeff_homFace, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
  rw [sum_ite_eq, sum_ite_eq]
  simp only [mem_powerset, hsqq_sub1 i, hsqq_sub2 i, ↓reduceIte]

private theorem hsqq_distinct (i : Fin 9) :
    sqU i ≠ 7 ∧ sqU i ≠ sqV i ∧ sqU i ≠ sqW i ∧ (7 : Fin 8) ≠ sqV i ∧ (7 : Fin 8) ≠ sqW i ∧
      sqV i ≠ sqW i := by
  revert i; decide

private theorem hsqq_subs (i : Fin 9) :
    (∅ : Finset (Fin 8)) ⊆ sqFace i ∧ ({sqU i} : Finset (Fin 8)) ⊆ sqFace i ∧
    ({sqV i} : Finset (Fin 8)) ⊆ sqFace i ∧ ({sqU i, 7} : Finset (Fin 8)) ⊆ sqFace i ∧
    ({sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i ∧ ({sqU i, sqV i} : Finset (Fin 8)) ⊆ sqFace i ∧
    ({sqU i, 7, sqV i} : Finset (Fin 8)) ⊆ sqFace i ∧
    ({sqU i, sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i ∧
    ({sqU i, 7, sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide

private theorem hsqq_sdiffs (i : Fin 9) :
    sqFace i \ ∅ = ({sqU i, 7, sqV i, sqW i} : Finset (Fin 8)) ∧
    sqFace i \ {sqU i} = ({7, sqV i, sqW i} : Finset (Fin 8)) ∧
    sqFace i \ {sqV i} = ({sqU i, 7, sqW i} : Finset (Fin 8)) ∧
    sqFace i \ {sqU i, 7} = ({sqV i, sqW i} : Finset (Fin 8)) ∧
    sqFace i \ {sqV i, sqW i} = ({sqU i, 7} : Finset (Fin 8)) ∧
    sqFace i \ {sqU i, sqV i} = ({7, sqW i} : Finset (Fin 8)) ∧
    sqFace i \ {sqU i, 7, sqV i} = ({sqW i} : Finset (Fin 8)) ∧
    sqFace i \ {sqU i, sqV i, sqW i} = ({7} : Finset (Fin 8)) ∧
    sqFace i \ {sqU i, 7, sqV i, sqW i} = (∅ : Finset (Fin 8)) := by
  revert i; decide

/-- The nine coefficients of the kernel pull used by the parity analysis. -/
private theorem hsqq_kernel_coeffs (l : K) (i : Fin 9) (α β γ δ : K) :
    let A := facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)
    A.coeff (Multiaffine.squarefreeExponent ∅) = (1 + l) * β ^ 2 * δ ^ 2 ∧
    A.coeff (Multiaffine.squarefreeExponent {sqU i}) = β * δ * (α * δ + l * (β * γ)) ∧
    A.coeff (Multiaffine.squarefreeExponent {sqV i}) = β * δ * (β * γ + l * (α * δ)) ∧
    A.coeff (Multiaffine.squarefreeExponent {sqU i, 7}) =
      (α * δ) ^ 2 + l * (β * γ) ^ 2 ∧
    A.coeff (Multiaffine.squarefreeExponent {sqV i, sqW i}) =
      (β * γ) ^ 2 + l * (α * δ) ^ 2 ∧
    A.coeff (Multiaffine.squarefreeExponent {sqU i, sqV i}) = (1 + l) * (α * δ) * (β * γ) ∧
    A.coeff (Multiaffine.squarefreeExponent {sqU i, 7, sqV i}) =
      α * γ * (α * δ + l * (β * γ)) ∧
    A.coeff (Multiaffine.squarefreeExponent {sqU i, sqV i, sqW i}) =
      α * γ * (β * γ + l * (α * δ)) ∧
    A.coeff (Multiaffine.squarefreeExponent {sqU i, 7, sqV i, sqW i}) =
      (1 + l) * α ^ 2 * γ ^ 2 := by
  intro A
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hsqq_distinct i
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hsqq_subs i
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hsqq_sdiffs i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s1, e1]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s2, e2]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s3, e3]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s4, e4]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s5, e5]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s6, e6]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s7, e7]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s8, e8]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqq_coeff_facePull_homFace l i α β γ δ s9, e9]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring

private theorem hsqq_eval_kernel (l : K) (i : Fin 9) (α β γ δ : K) (f : Fin 8 → K) :
    evalP (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)) f =
      (α * f (sqU i) + β) * (α * f 7 + β) * ((γ * f (sqV i) + δ) * (γ * f (sqW i) + δ)) +
        l * ((α * f (sqV i) + β) * (α * f (sqW i) + β)) *
          ((γ * f (sqU i) + δ) * (γ * f 7 + δ)) := by
  simp only [evalP, facePull_homFace, map_add, map_mul, eval_C, eval_X]

/-- **Parity of the kernel pull** (characteristic zero, `l ≠ 0`, `gdet g ≠ 0`): the face pullback
of `homFace l i` is parity-pure iff `β = γ = 0`, or `α = δ = 0`, or `α δ + β γ = 0` and `l = ±1`.
Project-local (Q18). -/
theorem parityPure_facePull_homFace_iff [CharZero K] {l : K} {i : Fin 9} {α β γ δ : K}
    (hl : l ≠ 0) (hg : gdet (α, β, γ, δ) ≠ 0) :
    ParityPure (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)) ↔
      (β = 0 ∧ γ = 0) ∨ (α = 0 ∧ δ = 0) ∨ (α * δ + β * γ = 0 ∧ (l = 1 ∨ l = -1)) := by
  simp only [gdet] at hg
  constructor
  · intro hP
    obtain ⟨c0, cu, cv, cu7, cvw, cuv, cu7v, cuvw, cV⟩ := hsqq_kernel_coeffs l i α β γ δ
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hsqq_distinct i
    have k0 : (∅ : Finset (Fin 8)).card = 0 := card_empty
    have k1 : ({sqU i} : Finset (Fin 8)).card = 1 := card_singleton _
    have k2 : ({sqV i} : Finset (Fin 8)).card = 1 := card_singleton _
    have k3 : ({sqU i, 7} : Finset (Fin 8)).card = 2 := card_pair d1
    have k4 : ({sqV i, sqW i} : Finset (Fin 8)).card = 2 := card_pair d6
    have k5 : ({sqU i, sqV i} : Finset (Fin 8)).card = 2 := card_pair d2
    have k6 : ({sqU i, 7, sqV i} : Finset (Fin 8)).card = 3 := by
      rw [card_insert_of_notMem (by simp [d1, d2]), card_pair d4]
    have k7 : ({sqU i, sqV i, sqW i} : Finset (Fin 8)).card = 3 := by
      rw [card_insert_of_notMem (by simp [d2, d3]), card_pair d6]
    have k8 : ({sqU i, 7, sqV i, sqW i} : Finset (Fin 8)).card = 4 := by
      rw [card_insert_of_notMem (by simp [d1, d2, d3]),
        card_insert_of_notMem (by simp [d4, d5]), card_pair d6]
    have hcase : (β * δ * (α * δ + l * (β * γ)) = 0 ∧ β * δ * (β * γ + l * (α * δ)) = 0 ∧
        α * γ * (α * δ + l * (β * γ)) = 0 ∧ α * γ * (β * γ + l * (α * δ)) = 0) ∨
        ((1 + l) * β ^ 2 * δ ^ 2 = 0 ∧ (α * δ) ^ 2 + l * (β * γ) ^ 2 = 0 ∧
          (β * γ) ^ 2 + l * (α * δ) ^ 2 = 0 ∧ (1 + l) * (α * δ) * (β * γ) = 0 ∧
          (1 + l) * α ^ 2 * γ ^ 2 = 0) := by
      rw [← c0, ← cu, ← cv, ← cu7, ← cvw, ← cuv, ← cu7v, ← cuvw, ← cV]
      by_cases hodd : (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
            (Multiaffine.squarefreeExponent {sqU i}) = 0 ∧
          (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
            (Multiaffine.squarefreeExponent {sqV i}) = 0 ∧
          (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
            (Multiaffine.squarefreeExponent {sqU i, 7, sqV i}) = 0 ∧
          (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
            (Multiaffine.squarefreeExponent {sqU i, sqV i, sqW i}) = 0
      · exact Or.inl hodd
      · right
        have ev : ∀ T : Finset (Fin 8), Even T.card →
            (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
              (Multiaffine.squarefreeExponent T) = 0 := fun T hT ↦ by
          by_contra hT0
          apply hodd
          refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hS0 <;>
            exact absurd ((hP _ _ hS0 hT0).mpr hT) (by simp only [k1, k2, k6, k7]; decide)
        exact ⟨ev _ (by rw [k0]; decide), ev _ (by rw [k3]; decide), ev _ (by rw [k4]; decide),
          ev _ (by rw [k5]; decide), ev _ (by rw [k8]; decide)⟩
    rcases hcase with ⟨o1, o2, o3, o4⟩ | ⟨e0, e1, e2, e3, e4⟩
    · by_cases h1 : α * δ + l * (β * γ) = 0 ∧ β * γ + l * (α * δ) = 0
      · have hx : α * δ ≠ 0 := fun hx ↦ by
          have hy : β * γ = 0 := by linear_combination h1.2 - l * hx
          exact hg (by rw [hx, hy]; ring)
        have hl2 : (l - 1) * (l + 1) = 0 := by
          have : α * δ * ((l - 1) * (l + 1)) = 0 := by linear_combination l * h1.2 - h1.1
          exact (mul_eq_zero.mp this).resolve_left hx
        rcases mul_eq_zero.mp hl2 with h | h
        · exact Or.inr (Or.inr ⟨by linear_combination h1.1 - β * γ * h,
            Or.inl (by linear_combination h)⟩)
        · exact absurd (by linear_combination h1.1 - β * γ * h : α * δ - β * γ = 0) hg
      · have hb : β * δ = 0 := by
          rcases not_and_or.mp h1 with h | h
          · exact (mul_eq_zero.mp o1).resolve_right h
          · exact (mul_eq_zero.mp o2).resolve_right h
        have ha : α * γ = 0 := by
          rcases not_and_or.mp h1 with h | h
          · exact (mul_eq_zero.mp o3).resolve_right h
          · exact (mul_eq_zero.mp o4).resolve_right h
        rcases mul_eq_zero.mp hb with hβ | hδ <;> rcases mul_eq_zero.mp ha with hα | hγ
        · exact absurd (by rw [hα, hβ]; ring) hg
        · exact Or.inl ⟨hβ, hγ⟩
        · exact Or.inr (Or.inl ⟨hα, hδ⟩)
        · exact absurd (by rw [hδ, hγ]; ring) hg
    · by_cases hl1 : l = -1
      · subst hl1
        have : (α * δ - β * γ) * (α * δ + β * γ) = 0 := by linear_combination e1
        exact Or.inr (Or.inr ⟨(mul_eq_zero.mp this).resolve_left hg, Or.inr rfl⟩)
      · have h1l : 1 + l ≠ 0 := fun h ↦ hl1 (by linear_combination h)
        have hxy : α * δ * (β * γ) = 0 := by
          have : (1 + l) * (α * δ * (β * γ)) = 0 := by linear_combination e3
          exact (mul_eq_zero.mp this).resolve_left h1l
        exfalso
        rcases mul_eq_zero.mp hxy with hx | hy
        · have h2 : l * (β * γ) ^ 2 = 0 := by linear_combination e1 - α * δ * hx
          have hy : β * γ = 0 :=
            (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h2).resolve_left hl)
          exact hg (by rw [hx, hy]; ring)
        · have h2 : (α * δ) ^ 2 = 0 := by linear_combination e1 - l * (β * γ) * hy
          have hx : α * δ = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
          exact hg (by rw [hx, hy]; ring)
  · intro h
    refine parityPure_of_signHom (polyMA_facePull _ _ _) ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hxy, hl1⟩
    · exact ⟨1, fun f ↦ by rw [hsqq_eval_kernel, hsqq_eval_kernel]; ring⟩
    · exact ⟨1, fun f ↦ by rw [hsqq_eval_kernel, hsqq_eval_kernel]; ring⟩
    · have hα : α ≠ 0 := fun hα ↦ hg (by
        have : β * γ = 0 := by rw [hα] at hxy; linear_combination hxy
        rw [hα, this]; ring)
      have hδ : δ = -(β * γ) / α := by field_simp; linear_combination hxy
      subst hδ
      rcases hl1 with rfl | rfl
      · exact ⟨1, fun f ↦ by rw [hsqq_eval_kernel, hsqq_eval_kernel]; field_simp; ring⟩
      · exact ⟨-1, fun f ↦ by rw [hsqq_eval_kernel, hsqq_eval_kernel]; field_simp; ring⟩

end Kernel

/-! ## Project-local Mathlib supplement — parity of four-slot quadratic content -/

section Content

private theorem hsqq_pair_ite {R : Type*} [CommRing R] (G : Fin 8 → Fin 8 → R)
    (hG : ∀ s t, G s t = G t s) {s t : Fin 8} (hst : s ≠ t) :
    (if s < t then G s t else 0) + (if t < s then G t s else 0) = G s t := by
  rcases lt_or_gt_of_ne hst with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le, hG s t]

/-- An ordered pair sum over a four-element support is the sum over its six pairs. -/
private theorem hsqq_six {R : Type*} [CommRing R] {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (G : Fin 8 → Fin 8 → R)
    (hG : ∀ s t, G s t = G t s)
    (hsupp : ∀ s t, G s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    ∑ s, ∑ t, (if s < t then G s t else 0) =
      G a b + G a c + G a d + G b c + G b d + G c d := by
  have e1 : ∀ s, ∑ t, (if s < t then G s t else 0) =
      ∑ t ∈ ({a, b, c, d} : Finset (Fin 8)), (if s < t then G s t else 0) := fun s ↦
    (sum_subset (subset_univ _) fun t _ ht ↦ by
      split_ifs
      · by_contra h; exact ht (hsupp s t h).2
      · rfl).symm
  rw [sum_congr rfl fun s _ ↦ e1 s]
  rw [← sum_subset (subset_univ ({a, b, c, d} : Finset (Fin 8))) fun s _ hs ↦
    sum_eq_zero fun t _ ↦ by
      split_ifs
      · by_contra h; exact hs (hsupp s t h).1
      · rfl]
  simp only [sum_insert (show a ∉ ({b, c, d} : Finset (Fin 8)) by simp [hab, hac, had]),
    sum_insert (show b ∉ ({c, d} : Finset (Fin 8)) by simp [hbc, hbd]), sum_pair hcd,
    lt_irrefl, ite_false]
  linear_combination hsqq_pair_ite G hG hab + hsqq_pair_ite G hG hac + hsqq_pair_ite G hG had +
    hsqq_pair_ite G hG hbc + hsqq_pair_ite G hG hbd + hsqq_pair_ite G hG hcd

private theorem hsqq_supp_of {R : Type*} [CommRing R] {q : Fin 8 → Fin 8 → K}
    {U : Finset (Fin 8)} (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (G : Fin 8 → Fin 8 → R)
    (hG : ∀ s t, q s t = 0 → G s t = 0) : ∀ s t, G s t ≠ 0 → s ∈ U ∧ t ∈ U :=
  fun s t h ↦ hU s t fun hq ↦ h (hG s t hq)

private theorem hsqq_quadE_six {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) (α β γ δ : K) (W : Finset (Fin 8)) :
    quadE q α β γ δ W =
      q a b * quadW α β γ δ W a * quadW α β γ δ W b +
      q a c * quadW α β γ δ W a * quadW α β γ δ W c +
      q a d * quadW α β γ δ W a * quadW α β γ δ W d +
      q b c * quadW α β γ δ W b * quadW α β γ δ W c +
      q b d * quadW α β γ δ W b * quadW α β γ δ W d +
      q c d * quadW α β γ δ W c * quadW α β γ δ W d :=
  hsqq_six hab hac had hbc hbd hcd (fun s t ↦ q s t * quadW α β γ δ W s * quadW α β γ δ W t)
    (fun s t ↦ by simp only [hsym s t]; ring)
    (hsqq_supp_of hU _ fun s t h ↦ by simp [h])

private theorem hsqq_quadPoly_six {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    quadPoly q = C (q a b) * (X a * X b) + C (q a c) * (X a * X c) + C (q a d) * (X a * X d) +
      C (q b c) * (X b * X c) + C (q b d) * (X b * X d) + C (q c d) * (X c * X d) :=
  hsqq_six hab hac had hbc hbd hcd (fun s t ↦ C (q s t) * (X s * X t))
    (fun s t ↦ by simp only [hsym s t]; ring)
    (hsqq_supp_of hU _ fun s t h ↦ by simp [h])

private theorem hsqq_quadTot_six {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    quadTot q = q a b + q a c + q a d + q b c + q b d + q c d :=
  hsqq_six hab hac had hbc hbd hcd q hsym (hsqq_supp_of hU _ fun _ _ h ↦ h)

private theorem hsqq_sdiff_pairs {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset (Fin 8)) \ {a, b} = {c, d} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {a, c} = {b, d} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {a, d} = {b, c} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {b, c} = {a, d} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {b, d} = {a, c} ∧
    ({a, b, c, d} : Finset (Fin 8)) \ {c, d} = {a, b} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> simp only [mem_sdiff, mem_insert, mem_singleton] <;>
    constructor <;> intro h <;> aesop

private theorem hsqq_antiQuadOn_six {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    antiQuadOn {a, b, c, d} q =
      C (q a b) * (X c * X d) + C (q a c) * (X b * X d) + C (q a d) * (X b * X c) +
      C (q b c) * (X a * X d) + C (q b d) * (X a * X c) + C (q c d) * (X a * X b) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsqq_sdiff_pairs hab hac had hbc hbd hcd
  rw [antiQuadOn, hsqq_six hab hac had hbc hbd hcd
    (fun s t ↦ C (q s t) * ∏ u ∈ ({a, b, c, d} : Finset (Fin 8)) \ {s, t}, X u)
    (fun s t ↦ by simp only [hsym s t, pair_comm])
    (hsqq_supp_of hU _ fun s t h ↦ by simp [h])]
  simp only [e1, e2, e3, e4, e5, e6, prod_pair hab, prod_pair hac, prod_pair had, prod_pair hbc,
    prod_pair hbd, prod_pair hcd]

private theorem hsqq_eval_content {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) (α β γ δ : K) (f : Fin 8 → K) :
    evalP (facePull {a, b, c, d} (fun _ ↦ (α, β, γ, δ)) (quadPoly q)) f =
      q a b * ((α * f a + β) * (α * f b + β)) * ((γ * f c + δ) * (γ * f d + δ)) +
      q a c * ((α * f a + β) * (α * f c + β)) * ((γ * f b + δ) * (γ * f d + δ)) +
      q a d * ((α * f a + β) * (α * f d + β)) * ((γ * f b + δ) * (γ * f c + δ)) +
      q b c * ((α * f b + β) * (α * f c + β)) * ((γ * f a + δ) * (γ * f d + δ)) +
      q b d * ((α * f b + β) * (α * f d + β)) * ((γ * f a + δ) * (γ * f c + δ)) +
      q c d * ((α * f c + β) * (α * f d + β)) * ((γ * f a + δ) * (γ * f b + δ)) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsqq_sdiff_pairs hab hac had hbc hbd hcd
  rw [facePull_quadPoly hU, hsqq_six hab hac had hbc hbd hcd
    (fun s t ↦ C (q s t) * ((C α * X s + C β) * (C α * X t + C β)) *
      ∏ u ∈ ({a, b, c, d} : Finset (Fin 8)) \ {s, t}, (C γ * X u + C δ))
    (fun s t ↦ by simp only [hsym s t, pair_comm]; ring)
    (hsqq_supp_of hU _ fun s t h ↦ by simp [h])]
  simp only [e1, e2, e3, e4, e5, e6, prod_pair hab, prod_pair hac, prod_pair had, prod_pair hbc,
    prod_pair hbd, prod_pair hcd, evalP, map_add, map_mul, eval_C, eval_X]

private theorem hsqq_coeff_prodX (S T : Finset (Fin 8)) :
    (∏ k ∈ S, X k : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent T) =
      if S = T then 1 else 0 := by
  rw [Multiaffine.prod_X_eq_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

/-- The coefficient of `antiQuadOn U q` at `U \ W` is that of `quadPoly q` at `W` (`W ⊆ U`). -/
private theorem hsqq_coeff_antiQuadOn {U W : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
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
        (prod_pair h.ne).symm, coeff_C_mul, coeff_C_mul, hsqq_coeff_prodX, hsqq_coeff_prodX]
      by_cases hw : ({s, t} : Finset (Fin 8)) = W
      · subst hw; simp
      · rw [if_neg hw, if_neg]
        intro h'
        apply hw
        rw [← Finset.sdiff_sdiff_eq_self hsub, h', Finset.sdiff_sdiff_eq_self hW]
  · simp

private theorem hsqq_anti_coeffs {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    (antiQuadOn {a, b, c, d} q).coeff (Multiaffine.squarefreeExponent {a, b}) = q c d ∧
    (antiQuadOn {a, b, c, d} q).coeff (Multiaffine.squarefreeExponent {a, c}) = q b d ∧
    (antiQuadOn {a, b, c, d} q).coeff (Multiaffine.squarefreeExponent {a, d}) = q b c := by
  obtain ⟨-, -, -, e4, e5, e6⟩ := hsqq_sdiff_pairs hab hac had hbc hbd hcd
  have s : ∀ {u v : Fin 8}, u ∈ ({a, b, c, d} : Finset (Fin 8)) →
      v ∈ ({a, b, c, d} : Finset (Fin 8)) → ({u, v} : Finset (Fin 8)) ⊆ {a, b, c, d} :=
    fun hu hv ↦ insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← e6, hsqq_coeff_antiQuadOn hU (s (by simp) (by simp)), coeff_quadPoly hsym hcd]
  · rw [← e5, hsqq_coeff_antiQuadOn hU (s (by simp) (by simp)), coeff_quadPoly hsym hbd]
  · rw [← e4, hsqq_coeff_antiQuadOn hU (s (by simp) (by simp)), coeff_quadPoly hsym hbc]

private theorem hsqq_anti_eq_iff {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    antiQuadOn {a, b, c, d} q = quadPoly q ↔ q c d = q a b ∧ q b d = q a c ∧ q b c = q a d := by
  constructor
  · intro h
    obtain ⟨c1, c2, c3⟩ := hsqq_anti_coeffs hab hac had hbc hbd hcd hsym hU
    rw [h, coeff_quadPoly hsym hab] at c1
    rw [h, coeff_quadPoly hsym hac] at c2
    rw [h, coeff_quadPoly hsym had] at c3
    exact ⟨c1.symm, c2.symm, c3.symm⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hsqq_antiQuadOn_six hab hac had hbc hbd hcd hsym hU,
      hsqq_quadPoly_six hab hac had hbc hbd hcd hsym hU, h1, h2, h3]
    ring

private theorem hsqq_anti_neg_iff {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8))) :
    antiQuadOn {a, b, c, d} q = -quadPoly q ↔
      q c d = -q a b ∧ q b d = -q a c ∧ q b c = -q a d := by
  constructor
  · intro h
    obtain ⟨c1, c2, c3⟩ := hsqq_anti_coeffs hab hac had hbc hbd hcd hsym hU
    rw [h, coeff_neg, coeff_quadPoly hsym hab] at c1
    rw [h, coeff_neg, coeff_quadPoly hsym hac] at c2
    rw [h, coeff_neg, coeff_quadPoly hsym had] at c3
    exact ⟨c1.symm, c2.symm, c3.symm⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hsqq_antiQuadOn_six hab hac had hbc hbd hcd hsym hU,
      hsqq_quadPoly_six hab hac had hbc hbd hcd hsym hU, h1, h2, h3]
    simp only [map_neg]
    ring

/-- Odd-coefficient algebra of four-slot content (`r_a, …, r_d` the row sums, `τ` the total). -/
private theorem hsqq_alg_odd [CharZero K] {x y A B C D E F : K} (hxy : x - y ≠ 0)
    (h1 : y * ((x - y) * (A + B + C) + y * (A + B + C + D + E + F)) = 0)
    (h2 : y * ((x - y) * (A + D + E) + y * (A + B + C + D + E + F)) = 0)
    (h3 : y * ((x - y) * (B + D + F) + y * (A + B + C + D + E + F)) = 0)
    (h4 : y * ((x - y) * (C + E + F) + y * (A + B + C + D + E + F)) = 0)
    (h5 : x * ((y - x) * (A + B + C) + x * (A + B + C + D + E + F)) = 0)
    (h6 : x * ((y - x) * (A + D + E) + x * (A + B + C + D + E + F)) = 0)
    (h7 : x * ((y - x) * (B + D + F) + x * (A + B + C + D + E + F)) = 0)
    (h8 : x * ((y - x) * (C + E + F) + x * (A + B + C + D + E + F)) = 0) :
    (F = A ∧ E = B ∧ D = C) ∧ (A + B + C + D + E + F = 0 ∨ x + y = 0) := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun h ↦ hxy (by rw [h]; ring)
    have r : ∀ r : K, y * ((0 - y) * r + y * (A + B + C + D + E + F)) = 0 →
        r = A + B + C + D + E + F := fun r h ↦ by
      have : y ^ 2 * ((A + B + C + D + E + F) - r) = 0 := by linear_combination h
      have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hy)
      linear_combination -this
    have ra := r _ h1
    have rb := r _ h2
    have rc := r _ h3
    have rd := r _ h4
    have hτ : 2 * (A + B + C + D + E + F) = 0 := by linear_combination -(ra + rb + rc + rd)
    have hτ' := (mul_eq_zero.mp hτ).resolve_left two
    refine ⟨⟨?_, ?_, ?_⟩, Or.inl hτ'⟩
    · linear_combination -(ra + rb - rc - rd) / 2
    · linear_combination -(ra + rc - rb - rd) / 2
    · linear_combination -(ra + rd - rb - rc) / 2
  by_cases hy : y = 0
  · subst hy
    have r : ∀ r : K, x * ((0 - x) * r + x * (A + B + C + D + E + F)) = 0 →
        r = A + B + C + D + E + F := fun r h ↦ by
      have : x ^ 2 * ((A + B + C + D + E + F) - r) = 0 := by linear_combination h
      have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx)
      linear_combination -this
    have ra := r _ h5
    have rb := r _ h6
    have rc := r _ h7
    have rd := r _ h8
    have hτ : 2 * (A + B + C + D + E + F) = 0 := by linear_combination -(ra + rb + rc + rd)
    have hτ' := (mul_eq_zero.mp hτ).resolve_left two
    refine ⟨⟨?_, ?_, ?_⟩, Or.inl hτ'⟩
    · linear_combination -(ra + rb - rc - rd) / 2
    · linear_combination -(ra + rc - rb - rd) / 2
    · linear_combination -(ra + rd - rb - rc) / 2
  have s : ∀ r : K, y * ((x - y) * r + y * (A + B + C + D + E + F)) = 0 →
      x * ((y - x) * r + x * (A + B + C + D + E + F)) = 0 →
      2 * r = A + B + C + D + E + F ∧ (x + y) * (A + B + C + D + E + F) = 0 := fun r hp hq ↦ by
    have p := (mul_eq_zero.mp hp).resolve_left hy
    have q := (mul_eq_zero.mp hq).resolve_left hx
    have : (x - y) * (2 * r - (A + B + C + D + E + F)) = 0 := by linear_combination p - q
    exact ⟨by linear_combination (mul_eq_zero.mp this).resolve_left hxy, by
      linear_combination p + q⟩
  obtain ⟨sa, hτ⟩ := s _ h1 h5
  obtain ⟨sb, -⟩ := s _ h2 h6
  obtain ⟨sc, -⟩ := s _ h3 h7
  obtain ⟨sd, -⟩ := s _ h4 h8
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · linear_combination -(sa + sb - sc - sd) / 4
  · linear_combination -(sa + sc - sb - sd) / 4
  · linear_combination -(sa + sd - sb - sc) / 4
  · rcases mul_eq_zero.mp hτ with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- Even-coefficient algebra of four-slot content. -/
private theorem hsqq_alg_even {x y A B C D E F : K} (hxy : x - y ≠ 0)
    (hq : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0 ∨ F ≠ 0)
    (h0 : y ^ 2 * (A + B + C + D + E + F) = 0)
    (hab : x ^ 2 * A + x * y * (B + C + D + E) + y ^ 2 * F = 0)
    (hcd : x ^ 2 * F + x * y * (B + C + D + E) + y ^ 2 * A = 0)
    (hac : x ^ 2 * B + x * y * (A + C + D + F) + y ^ 2 * E = 0)
    (hbd : x ^ 2 * E + x * y * (A + C + D + F) + y ^ 2 * B = 0)
    (had : x ^ 2 * C + x * y * (A + B + E + F) + y ^ 2 * D = 0)
    (hbc : x ^ 2 * D + x * y * (A + B + E + F) + y ^ 2 * C = 0) :
    x + y = 0 ∧ F = -A ∧ E = -B ∧ D = -C := by
  have hx : x ≠ 0 := by
    intro hx; subst hx
    have hy : y ≠ 0 := fun h ↦ hxy (by rw [h]; ring)
    have z : ∀ r : K, y ^ 2 * r = 0 → r = 0 := fun r h ↦
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hy)
    have zA := z A (by linear_combination hcd)
    have zB := z B (by linear_combination hbd)
    have zC := z C (by linear_combination hbc)
    have zD := z D (by linear_combination had)
    have zE := z E (by linear_combination hac)
    have zF := z F (by linear_combination hab)
    rcases hq with h | h | h | h | h | h <;> contradiction
  have hy : y ≠ 0 := by
    intro hy; subst hy
    have z : ∀ r : K, x ^ 2 * r = 0 → r = 0 := fun r h ↦
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hx)
    have zA := z A (by linear_combination hab)
    have zB := z B (by linear_combination hac)
    have zC := z C (by linear_combination had)
    have zD := z D (by linear_combination hbc)
    have zE := z E (by linear_combination hbd)
    have zF := z F (by linear_combination hcd)
    rcases hq with h | h | h | h | h | h <;> contradiction
  have hτ := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hy)
  have p : ∀ P Q : K, x ^ 2 * P + x * y * ((A + B + C + D + E + F) - P - Q) + y ^ 2 * Q = 0 →
      x * P - y * Q = 0 := fun P Q h ↦ by
    have : (x - y) * (x * P - y * Q) = 0 := by linear_combination h - x * y * hτ
    exact (mul_eq_zero.mp this).resolve_left hxy
  have pab := p A F (by linear_combination hab)
  have pcd := p F A (by linear_combination hcd)
  have pac := p B E (by linear_combination hac)
  have pbd := p E B (by linear_combination hbd)
  have pad := p C D (by linear_combination had)
  have pbc := p D C (by linear_combination hbc)
  have m : ∀ P Q : K, x * P - y * Q = 0 → x * Q - y * P = 0 → (x + y) * P = 0 ∧ (x + y) * Q = 0 :=
    fun P Q h1 h2 ↦ by
      have e1 : (x - y) * ((x + y) * P) = 0 := by linear_combination x * h1 + y * h2
      have e2 : (x - y) * ((x + y) * Q) = 0 := by linear_combination y * h1 + x * h2
      exact ⟨(mul_eq_zero.mp e1).resolve_left hxy, (mul_eq_zero.mp e2).resolve_left hxy⟩
  obtain ⟨mA, mF⟩ := m A F pab pcd
  obtain ⟨mB, mE⟩ := m B E pac pbd
  obtain ⟨mC, mD⟩ := m C D pad pbc
  have hs : x + y = 0 := by
    rcases hq with h | h | h | h | h | h
    · exact (mul_eq_zero.mp mA).resolve_right h
    · exact (mul_eq_zero.mp mB).resolve_right h
    · exact (mul_eq_zero.mp mC).resolve_right h
    · exact (mul_eq_zero.mp mD).resolve_right h
    · exact (mul_eq_zero.mp mE).resolve_right h
    · exact (mul_eq_zero.mp mF).resolve_right h
  have n : ∀ P Q : K, x * P - y * Q = 0 → Q = -P := fun P Q h ↦ by
    have : x * (P + Q) = 0 := by linear_combination h + Q * hs
    linear_combination (mul_eq_zero.mp this).resolve_left hx
  exact ⟨hs, n A F pab, n B E pac, n C D pad⟩

/-- **Parity of four-slot quadratic content** (characteristic zero): for `|U| = 4`, `q` symmetric
with zero diagonal, supported on pairs of `U` and nonzero, `gdet g ≠ 0`, `γ ≠ 0`, `δ ≠ 0`, the face
pullback of `quadPoly q` is parity-pure iff `α δ + β γ = 0` and `q` is complement-symmetric or
complement-antisymmetric, or `q` is complement-symmetric with total `0`. Project-local (Q18). -/
theorem parityPure_facePull_quadPoly_four_iff [CharZero K] {U : Finset (Fin 8)}
    {q : Fin 8 → Fin 8 → K} (hU4 : U.card = 4) (hsym : ∀ s t, q s t = q t s)
    (hdiag : ∀ s, q s s = 0) (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) (hq : ∃ s t, q s t ≠ 0)
    {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    ParityPure (facePull U (fun _ ↦ (α, β, γ, δ)) (quadPoly q)) ↔
      (α * δ + β * γ = 0 ∧ (antiQuadOn U q = quadPoly q ∨ antiQuadOn U q = -quadPoly q)) ∨
        (antiQuadOn U q = quadPoly q ∧ quadTot q = 0) := by
  simp only [gdet] at hg
  obtain ⟨a, T, haT, rfl, hT⟩ := card_eq_succ.mp hU4
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := card_eq_three.mp hT
  simp only [mem_insert, mem_singleton, not_or] at haT
  obtain ⟨hab, hac, had⟩ := haT
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hda : d ≠ a := Ne.symm had
  have hcb : c ≠ b := Ne.symm hbc
  have hdb : d ≠ b := Ne.symm hbd
  have hdc : d ≠ c := Ne.symm hcd
  have c3 : ∀ {u v w : Fin 8}, u ≠ v → u ≠ w → v ≠ w → ({u, v, w} : Finset (Fin 8)).card = 3 :=
    fun h1 h2 h3 ↦ by rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
  have hsub : ∀ S : Finset (Fin 8), (∀ k ∈ S, k = a ∨ k = b ∨ k = c ∨ k = d) →
      S ⊆ {a, b, c, d} := fun S h k hk ↦ by
    simp only [mem_insert, mem_singleton]; exact h k hk
  rw [hsqq_anti_eq_iff hab hac had hbc hbd hcd hsym hU,
    hsqq_anti_neg_iff hab hac had hbc hbd hcd hsym hU,
    hsqq_quadTot_six hab hac had hbc hbd hcd hsym hU]
  have hq6 : q a b ≠ 0 ∨ q a c ≠ 0 ∨ q a d ≠ 0 ∨ q b c ≠ 0 ∨ q b d ≠ 0 ∨ q c d ≠ 0 := by
    obtain ⟨s, t, hst⟩ := hq
    have hts : q t s ≠ 0 := by rwa [hsym]
    obtain ⟨hs, ht⟩ := hU s t hst
    simp only [mem_insert, mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
      first | exact absurd (hdiag _) hst | tauto
  constructor
  · intro hP
    have hcE : ∀ W ⊆ ({a, b, c, d} : Finset (Fin 8)),
        ((facePull {a, b, c, d} (fun _ ↦ (α, β, γ, δ)) (quadPoly q)).coeff
          (Multiaffine.squarefreeExponent W) ≠ 0 ↔ quadE q α β γ δ W ≠ 0) := by
      intro W hW
      have h := coeff_facePull_quadPoly hU α β γ δ hW
      have h1 : γ ^ 2 * δ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 2 hδ)
      have h2 : γ ^ W.card * δ ^ (({a, b, c, d} : Finset (Fin 8)).card - W.card) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ hδ)
      constructor
      · intro hc hE; rw [hE, mul_zero] at h; exact hc ((mul_eq_zero.mp h).resolve_left h1)
      · intro hE hc; rw [hc, mul_zero] at h; exact hE ((mul_eq_zero.mp h.symm).resolve_left h2)
    have hnm : ∀ S T : Finset (Fin 8), S ⊆ {a, b, c, d} → T ⊆ {a, b, c, d} →
        ¬ Even S.card → Even T.card → quadE q α β γ δ S = 0 ∨ quadE q α β γ δ T = 0 := by
      intro S T hS hT hSo hTe
      by_contra h
      push Not at h
      exact hSo ((hP _ _ ((hcE S hS).mpr h.1) ((hcE T hT).mpr h.2)).mpr hTe)
    have hE := hsqq_quadE_six hab hac had hbc hbd hcd hsym hU α β γ δ
    have hxy : α * δ - β * γ ≠ 0 := hg
    by_cases hodd : quadE q α β γ δ {a} = 0 ∧ quadE q α β γ δ {b} = 0 ∧
        quadE q α β γ δ {c} = 0 ∧ quadE q α β γ δ {d} = 0 ∧
        quadE q α β γ δ {b, c, d} = 0 ∧ quadE q α β γ δ {a, c, d} = 0 ∧
        quadE q α β γ δ {a, b, d} = 0 ∧ quadE q α β γ δ {a, b, c} = 0
    · obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := hodd
      simp only [hE, quadW, mem_insert, mem_singleton, hab, hac, had, hbc, hbd, hcd, hba,
        hca, hda, hcb, hdb, hdc, or_false, or_true, ite_true, ite_false]
        at o1 o2 o3 o4 o5 o6 o7 o8
      obtain ⟨⟨s1, s2, s3⟩, hτ | hs⟩ := hsqq_alg_odd (x := α * δ) (y := β * γ)
        (A := q a b) (B := q a c) (C := q a d) (D := q b c) (E := q b d) (F := q c d) hxy
        (by linear_combination o1) (by linear_combination o2) (by linear_combination o3)
        (by linear_combination o4) (by linear_combination o5) (by linear_combination o6)
        (by linear_combination o7) (by linear_combination o8)
      · exact Or.inr ⟨⟨s1, s2, s3⟩, hτ⟩
      · exact Or.inl ⟨hs, Or.inl ⟨s1, s2, s3⟩⟩
    · have ev : ∀ T : Finset (Fin 8), T ⊆ {a, b, c, d} → Even T.card →
          quadE q α β γ δ T = 0 := fun T hT hTe ↦ by
        by_contra hT0
        apply hodd
        have sub : ∀ S : Finset (Fin 8), S ⊆ {a, b, c, d} → ¬ Even S.card →
            quadE q α β γ δ S = 0 := fun S hS hSo ↦
          (hnm S T hS hT hSo hTe).resolve_right hT0
        have o1 : ¬ Even ({a} : Finset (Fin 8)).card := by rw [card_singleton]; decide
        have o2 : ¬ Even ({b} : Finset (Fin 8)).card := by rw [card_singleton]; decide
        have o3 : ¬ Even ({c} : Finset (Fin 8)).card := by rw [card_singleton]; decide
        have o4 : ¬ Even ({d} : Finset (Fin 8)).card := by rw [card_singleton]; decide
        have o5 : ¬ Even ({b, c, d} : Finset (Fin 8)).card := by rw [c3 hbc hbd hcd]; decide
        have o6 : ¬ Even ({a, c, d} : Finset (Fin 8)).card := by rw [c3 hac had hcd]; decide
        have o7 : ¬ Even ({a, b, d} : Finset (Fin 8)).card := by rw [c3 hab had hbd]; decide
        have o8 : ¬ Even ({a, b, c} : Finset (Fin 8)).card := by rw [c3 hab hac hbc]; decide
        exact ⟨sub _ (hsub _ (by simp)) o1, sub _ (hsub _ (by simp)) o2,
          sub _ (hsub _ (by simp)) o3, sub _ (hsub _ (by simp)) o4,
          sub _ (hsub _ (by simp)) o5, sub _ (hsub _ (by simp)) o6,
          sub _ (hsub _ (by simp)) o7, sub _ (hsub _ (by simp)) o8⟩
      have e0 := ev ∅ (empty_subset _) (by simp)
      have e1 := ev {a, b} (hsub _ (by simp)) (by rw [card_pair hab]; decide)
      have e2 := ev {c, d} (hsub _ (by simp)) (by rw [card_pair hcd]; decide)
      have e3 := ev {a, c} (hsub _ (by simp)) (by rw [card_pair hac]; decide)
      have e4 := ev {b, d} (hsub _ (by simp)) (by rw [card_pair hbd]; decide)
      have e5 := ev {a, d} (hsub _ (by simp)) (by rw [card_pair had]; decide)
      have e6 := ev {b, c} (hsub _ (by simp)) (by rw [card_pair hbc]; decide)
      simp only [hE, quadW, mem_insert, mem_singleton, notMem_empty, hab, hac, had, hbc, hbd,
        hcd, hba, hca, hda, hcb, hdb, hdc, or_false, or_true, ite_true, ite_false]
        at e0 e1 e2 e3 e4 e5 e6
      obtain ⟨hs, s1, s2, s3⟩ := hsqq_alg_even (x := α * δ) (y := β * γ)
        (A := q a b) (B := q a c) (C := q a d) (D := q b c) (E := q b d) (F := q c d) hxy hq6
        (by linear_combination e0) (by linear_combination e1) (by linear_combination e2)
        (by linear_combination e3) (by linear_combination e4) (by linear_combination e5)
        (by linear_combination e6)
      exact Or.inl ⟨hs, Or.inr ⟨s1, s2, s3⟩⟩
  · intro h
    refine parityPure_of_signHom (polyMA_facePull _ _ _) ?_
    have ev := hsqq_eval_content hab hac had hbc hbd hcd hsym hU α β γ δ
    rcases h with ⟨hs, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ | ⟨⟨h1, h2, h3⟩, hτ⟩
    · have hα : α ≠ 0 := fun hα ↦ hg (by
        have : β * γ = 0 := by rw [hα] at hs; linear_combination hs
        rw [hα, this]; ring)
      have hδ' : δ = -(β * γ) / α := by field_simp; linear_combination hs
      subst hδ'
      exact ⟨1, fun f ↦ by rw [ev, ev, h1, h2, h3]; field_simp; ring⟩
    · have hα : α ≠ 0 := fun hα ↦ hg (by
        have : β * γ = 0 := by rw [hα] at hs; linear_combination hs
        rw [hα, this]; ring)
      have hδ' : δ = -(β * γ) / α := by field_simp; linear_combination hs
      subst hδ'
      exact ⟨-1, fun f ↦ by rw [ev, ev, h1, h2, h3]; field_simp; ring⟩
    · have hC : q a d = -q a b - q a c := by
        have : (2 : K) * (q a b + q a c + q a d) = 0 := by
          rw [h1, h2, h3] at hτ; linear_combination hτ
        linear_combination (mul_eq_zero.mp this).resolve_left two_ne_zero
      exact ⟨1, fun f ↦ by rw [ev, ev, h1, h2, h3, hC]; ring⟩

end Content

/-! ## Project-local Mathlib supplement — sign-homogeneous pullbacks -/

section Shapes

/-- **Sign-homogeneous pullbacks of face pairings with quadratic content** (characteristic zero):
for `SqQData l i q`, `gdet (α, β, γ, δ) ≠ 0`, `κ ≠ 0` and `κ · cubePull (sqQuad l i q) g`
sign-homogeneous, either `γ = β = 0` and the pullback is `α⁴ δ⁴ · sqQuad l i q`, or `δ = α = 0`
and it is `β⁴ γ⁴ · antiSqQuad l i q`, or `α δ + β γ = 0` and `(l, i, q)` lies on the exceptional
stratum `SqNadm`. Project-local (Q18). -/
theorem signHom_pull_sqQuad [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (sqQuad l i q) (fun _ ↦ (α, β, γ, δ))))) :
    (γ = 0 ∧ β = 0 ∧
        cubePull (sqQuad l i q) (fun _ ↦ (α, β, γ, δ)) = C (α ^ 4 * δ ^ 4) * sqQuad l i q) ∨
      (δ = 0 ∧ α = 0 ∧
        cubePull (sqQuad l i q) (fun _ ↦ (α, β, γ, δ)) = C (β ^ 4 * γ ^ 4) * antiSqQuad l i q) ∨
      (α * δ + β * γ = 0 ∧ SqNadm l i q) := by
  obtain ⟨hl, hsym, hdiag, hU, hq⟩ := hd
  have hMA : PolyMA (C κ * cubePull (sqQuad l i q) (fun _ ↦ (α, β, γ, δ))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hPP := (parityPure_C_mul_iff hκ).mp (parityPure_of_signHom hMA hs)
  rw [cubePull_sqQuad_facePull l i hU] at hPP
  set A := facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i) with hAdef
  set B := facePull (sqFace i)ᶜ (fun _ ↦ (α, β, γ, δ)) (quadPoly q) with hBdef
  have hA : PolyMA A := polyMA_facePull _ _ _
  have hB : PolyMA B := polyMA_facePull _ _ _
  have hAv : A.vars ⊆ sqFace i := vars_facePull_subset _ _ _
  have hBv : B.vars ⊆ (sqFace i)ᶜ := vars_facePull_subset _ _ _
  have hA0 : A ≠ 0 := facePull_ne_zero (hsqq_polyMA_homFace l i) (hsqq_homFace_ne_zero l i)
    (vars_homFace_subset l i) hg
  have hB0 : B ≠ 0 := facePull_ne_zero (hsqq_polyMA_quadPoly q)
    (hsqq_quadPoly_ne_zero hsym hdiag hq) (vars_quadPoly_subset_compl hU) hg
  have hBP : ParityPure B :=
    parityPure_right_of_mul hA hB hAv hBv disjoint_compl_right hPP hA0
  have hAP : ParityPure A :=
    parityPure_left_of_mul hA hB hAv hBv disjoint_compl_right hPP hB0
  rcases (parityPure_facePull_homFace_iff hl hg).mp hAP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hxy, hl1⟩
  · exact Or.inl ⟨rfl, rfl, cubePull_sqQuad_diag l i hsym hdiag hU α δ⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, cubePull_sqQuad_anti l i hsym hdiag hU β γ⟩)
  · simp only [gdet] at hg
    have hy : β * γ ≠ 0 := fun h ↦ hg (by linear_combination hxy - 2 * h)
    have hx : α * δ ≠ 0 := fun h ↦ hg (by linear_combination 2 * h - hxy)
    have hγ : γ ≠ 0 := right_ne_zero_of_mul hy
    have hδ : δ ≠ 0 := right_ne_zero_of_mul hx
    have hc := (parityPure_facePull_quadPoly_four_iff (hsqq_card_compl i) hsym hdiag
      (hsqq_supp hU) hq (by simpa [gdet] using hg) hγ hδ).mp hBP
    refine Or.inr (Or.inr ⟨hxy, hl1, ?_⟩)
    rcases hc with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact Or.inl h

end Shapes

/-! ## Project-local Mathlib supplement — the exceptional stratum is genuine -/

section Nadm

/-- **Parity purity gives sign-homogeneity** (any field): a multi-affine parity-pure polynomial
evaluates to a sign-homogeneous function. Project-local (converse of `parityPure_of_signHom`). -/
theorem signHom_of_parityPure {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : ParityPure P) : SignHom (evalP P) := by
  have e : ∀ f : Fin 8 → K, evalP P f =
      ∑ S : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S) * ∏ v ∈ S, f v :=
    fun f ↦ by
      conv_lhs => rw [evalP, ← Multiaffine.polynomial_recover P hP]
      simp [Multiaffine.polynomial, Multiaffine.recover]
  by_cases h0 : ∃ S0 : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S0) ≠ 0
  · obtain ⟨S0, hS0⟩ := h0
    refine ⟨(-1) ^ S0.card, fun f ↦ ?_⟩
    rw [e, e, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hS : P.coeff (Multiaffine.squarefreeExponent S) = 0
    · simp [hS]
    · have hpar := h S S0 hS hS0
      have hpow : (-1 : K) ^ S.card = (-1) ^ S0.card := by
        rcases Nat.even_or_odd S0.card with h1 | h1
        · rw [h1.neg_one_pow, (hpar.mpr h1).neg_one_pow]
        · have h2 : Odd S.card :=
            Nat.not_even_iff_odd.mp fun h2 ↦ (Nat.not_even_iff_odd.mpr h1) (hpar.mp h2)
          rw [h1.neg_one_pow, h2.neg_one_pow]
      rw [prod_neg, hpow]
      ring
  · push Not at h0
    exact ⟨1, fun f ↦ by rw [e, e]; simp [h0]⟩

/-- **The exceptional stratum is genuine** (characteristic zero): for `SqQData l i q`,
`gdet g ≠ 0`, `α δ + β γ = 0` and `SqNadm l i q`, the pullback `cubePull (sqQuad l i q) g` is
sign-homogeneous; so case (iii) of `signHom_pull_sqQuad` cannot be removed. Project-local (Q18). -/
theorem signHom_pull_sqQuad_of_nadm [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) {α β γ δ : K} (hg : gdet (α, β, γ, δ) ≠ 0)
    (hxy : α * δ + β * γ = 0) (hn : SqNadm l i q) :
    SignHom (evalP (cubePull (sqQuad l i q) (fun _ ↦ (α, β, γ, δ)))) := by
  obtain ⟨hl, hsym, hdiag, hU, hq⟩ := hd
  have hg' := hg
  simp only [gdet] at hg'
  have hy : β * γ ≠ 0 := fun h ↦ hg' (by linear_combination hxy - 2 * h)
  have hx : α * δ ≠ 0 := fun h ↦ hg' (by linear_combination 2 * h - hxy)
  have hA := signHom_of_parityPure (polyMA_facePull _ _ _)
    ((parityPure_facePull_homFace_iff (i := i) hl hg).mpr (Or.inr (Or.inr ⟨hxy, hn.1⟩)))
  have hB := signHom_of_parityPure (polyMA_facePull _ _ _)
    ((parityPure_facePull_quadPoly_four_iff (hsqq_card_compl i) hsym hdiag (hsqq_supp hU) hq hg
      (right_ne_zero_of_mul hy) (right_ne_zero_of_mul hx)).mpr (Or.inl ⟨hxy, hn.2⟩))
  obtain ⟨ε1, h1⟩ := hA
  obtain ⟨ε2, h2⟩ := hB
  refine ⟨ε1 * ε2, fun f ↦ ?_⟩
  rw [cubePull_sqQuad_facePull l i hU, evalP_mul]
  simp only
  rw [h1, h2]
  ring

end Nadm

/-! ## Project-local Mathlib supplement — the face-pairing orbit with quadratic content -/

section Orbit

/-- **The face-pairing orbit with quadratic content**: `l' = l` and `(i', b)` is `(i, t q)`,
`(i, t χ⊗χ q)`, `(sqPerm i, t q ∘ (ρ × ρ))` or `(sqPerm i, t χ⊗χ (q ∘ (ρ × ρ)))` for some `t ≠ 0`.
Project-local (Q18). -/
def SQQOrbit (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) (l' : K) (i' : Fin 9)
    (b : Fin 8 → Fin 8 → K) : Prop :=
  l' = l ∧ ∃ t : K, t ≠ 0 ∧
    ((i' = i ∧ b = fun s u ↦ t * q s u) ∨
      (i' = i ∧ b = fun s u ↦ t * (checkerboard s * checkerboard u * q s u)) ∨
      (i' = sqPerm i ∧ b = fun s u ↦ t * q (Symmetry.gen 2 s) (Symmetry.gen 2 u)) ∨
      (i' = sqPerm i ∧ b = fun s u ↦
        t * (checkerboard s * checkerboard u * q (Symmetry.gen 2 s) (Symmetry.gen 2 u))))

/-- **The face-pairing family with quadratic content**: the members `sqQuad l' i' b` of the data
in `SQQOrbit l i q`. Project-local (Q18). -/
def sqqFamily (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ l' i' b, SQQOrbit l i q l' i' b ∧ R = sqQuad l' i' b

private theorem hsqq_ne_of_orbit {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hq : ∃ s u, q s u ≠ 0) (h : SQQOrbit l i q l' i' b) : ∃ s u, b s u ≠ 0 := by
  obtain ⟨s, u, hsu⟩ := hq
  obtain ⟨-, r, hr, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h
  · exact ⟨s, u, mul_ne_zero hr hsu⟩
  · exact ⟨s, u, mul_ne_zero hr (mul_ne_zero (mul_ne_zero (hsqq_chi_ne_zero s)
      (hsqq_chi_ne_zero u)) hsu)⟩
  · refine ⟨Symmetry.gen 2 s, Symmetry.gen 2 u, ?_⟩
    simp only [hsqq_rho_rho]; exact mul_ne_zero hr hsu
  · refine ⟨Symmetry.gen 2 s, Symmetry.gen 2 u, ?_⟩
    simp only [hsqq_rho_rho]
    exact mul_ne_zero hr (mul_ne_zero (mul_ne_zero (hsqq_chi_ne_zero _)
      (hsqq_chi_ne_zero _)) hsu)

/-- **`SQQOrbit` preserves `SqQData`**. Project-local (Q18). -/
theorem sqQData_of_sqqOrbit {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (h : SQQOrbit l i q l' i' b) : SqQData l' i' b := by
  obtain ⟨hl, hsym, hdiag, hU, hq⟩ := hd
  refine ⟨h.1 ▸ hl, ?_, ?_, ?_, hsqq_ne_of_orbit hq h⟩ <;>
    obtain ⟨-, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · intro s u; simp only [hsym s u]
  · intro s u; simp only [hsym s u]; ring
  · intro s u; simp only [hsym (Symmetry.gen 2 s)]
  · intro s u; simp only [hsym (Symmetry.gen 2 s)]; ring
  · intro s; simp [hdiag]
  · intro s; simp [hdiag]
  · intro s; simp [hdiag]
  · intro s; simp [hdiag]
  · intro s u hsu
    exact hU s u fun h ↦ hsu (by simp [h])
  · intro s u hsu
    exact hU s u fun h ↦ hsu (by simp [h])
  · intro s u hsu
    obtain ⟨h1, h2⟩ := hU (Symmetry.gen 2 s) (Symmetry.gen 2 u) fun h ↦ hsu (by simp [h])
    exact ⟨fun h ↦ h1 ((mem_sqFace_sqPerm i s).mp h), fun h ↦ h2 ((mem_sqFace_sqPerm i u).mp h)⟩
  · intro s u hsu
    obtain ⟨h1, h2⟩ := hU (Symmetry.gen 2 s) (Symmetry.gen 2 u) fun h ↦ hsu (by simp [h])
    exact ⟨fun h ↦ h1 ((mem_sqFace_sqPerm i s).mp h), fun h ↦ h2 ((mem_sqFace_sqPerm i u).mp h)⟩

/-- **`SQQOrbit` is closed under nonzero scalars**. Project-local (Q18). -/
theorem sqqOrbit_smul {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l' i' b) {t : K} (ht : t ≠ 0) :
    SQQOrbit l i q l' i' fun s u ↦ t * b s u := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, t * r, mul_ne_zero ht hr, Or.inl ⟨rfl, by funext s u; ring⟩⟩
  · exact ⟨hl, t * r, mul_ne_zero ht hr, Or.inr (Or.inl ⟨rfl, by funext s u; ring⟩)⟩
  · exact ⟨hl, t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inl ⟨rfl, by funext s u; ring⟩))⟩
  · exact ⟨hl, t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inr ⟨rfl, by funext s u; ring⟩))⟩

/-- **`SQQOrbit` is closed under the checkerboard** `b ↦ χ⊗χ b`. Project-local (Q18). -/
theorem sqqOrbit_chi {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l' i' b) :
    SQQOrbit l i q l' i' fun s u ↦ checkerboard s * checkerboard u * b s u := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, r, hr, Or.inr (Or.inl ⟨rfl, by funext s u; ring⟩)⟩
  · refine ⟨hl, r, hr, Or.inl ⟨rfl, ?_⟩⟩
    funext s u
    linear_combination (r * q s u * (checkerboard u * checkerboard u)) * hsqq_chi_sq (K := K) s +
      (r * q s u) * hsqq_chi_sq (K := K) u
  · exact ⟨hl, r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, by funext s u; ring⟩))⟩
  · refine ⟨hl, r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
    funext s u
    linear_combination
      (r * q (Symmetry.gen 2 s) (Symmetry.gen 2 u) * (checkerboard u * checkerboard u)) *
        hsqq_chi_sq (K := K) s + (r * q (Symmetry.gen 2 s) (Symmetry.gen 2 u)) *
          hsqq_chi_sq (K := K) u

/-- **`SQQOrbit` is closed under the reversal** `(i', b) ↦ (sqPerm i', b ∘ (ρ × ρ))`.
Project-local (Q18). -/
theorem sqqOrbit_rho {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l' i' b) :
    SQQOrbit l i q l' (sqPerm i') fun s u ↦ b (Symmetry.gen 2 s) (Symmetry.gen 2 u) := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · refine ⟨hl, r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
    funext s u; simp only [hsqq_chi_rho]
  · refine ⟨hl, r, hr, Or.inl ⟨hsqq_sqPerm_sqPerm i, ?_⟩⟩
    funext s u; simp only [hsqq_rho_rho]
  · refine ⟨hl, r, hr, Or.inr (Or.inl ⟨hsqq_sqPerm_sqPerm i, ?_⟩)⟩
    funext s u; simp only [hsqq_rho_rho, hsqq_chi_rho]

/-- **`SQQOrbit` is reflexive**. Project-local (Q18). -/
theorem sqqOrbit_refl (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) : SQQOrbit l i q l i q :=
  ⟨rfl, 1, one_ne_zero, Or.inl ⟨rfl, by funext s u; ring⟩⟩

private theorem hsqq_anti_smul (U : Finset (Fin 8)) (t : K) (q : Fin 8 → Fin 8 → K) :
    antiQuadOn U (fun s u ↦ t * q s u) = C t * antiQuadOn U q := by
  simp only [antiQuadOn, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · rw [map_mul, mul_assoc]
  · simp

private theorem hsqq_quad_smul (t : K) (q : Fin 8 → Fin 8 → K) :
    quadPoly (fun s u ↦ t * q s u) = C t * quadPoly q := by
  simp only [quadPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · rw [map_mul, mul_assoc]
  · simp

private theorem hsqq_nadm2_smul (U : Finset (Fin 8)) {t : K} (ht : t ≠ 0)
    (q : Fin 8 → Fin 8 → K) :
    (antiQuadOn U (fun s u ↦ t * q s u) = quadPoly (fun s u ↦ t * q s u) ∨
      antiQuadOn U (fun s u ↦ t * q s u) = -quadPoly (fun s u ↦ t * q s u)) ↔
      (antiQuadOn U q = quadPoly q ∨ antiQuadOn U q = -quadPoly q) := by
  have hC : (C t : MvPolynomial (Fin 8) K) ≠ 0 := by rwa [Ne, C_eq_zero]
  rw [hsqq_anti_smul, hsqq_quad_smul, ← mul_neg, mul_right_inj' hC, mul_right_inj' hC]

private theorem hsqq_phi_quad (q : Fin 8 → Fin 8 → K) :
    aeval (fun s ↦ C (checkerboard s) * X s) (quadPoly q) =
      quadPoly (fun s u ↦ checkerboard s * checkerboard u * q s u) := by
  simp only [quadPoly, map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · simp only [map_mul, aeval_X, aeval_C, MvPolynomial.algebraMap_eq]; ring
  · simp

private theorem hsqq_phi_anti (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    aeval (fun s ↦ C (checkerboard s) * X s) (antiQuadOn (sqFace i)ᶜ q) =
      antiQuadOn (sqFace i)ᶜ (fun s u ↦ checkerboard s * checkerboard u * q s u) := by
  simp only [antiQuadOn, map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun u _ ↦ ?_
  split_ifs with h
  · by_cases hq : q s u = 0
    · simp [hq]
    · obtain ⟨hs, hu⟩ := hsqq_supp hU s u hq
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_prod]
      simp only [aeval_X]
      rw [prod_mul_distrib, ← map_prod, hsqq_prod_sdiff_chi i h.ne hs hu]
      simp only [map_mul]
      ring
  · simp

private theorem hsqq_nadm2_chi (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    (antiQuadOn (sqFace i)ᶜ (fun s u ↦ checkerboard s * checkerboard u * q s u) =
        quadPoly (fun s u ↦ checkerboard s * checkerboard u * q s u) ∨
      antiQuadOn (sqFace i)ᶜ (fun s u ↦ checkerboard s * checkerboard u * q s u) =
        -quadPoly (fun s u ↦ checkerboard s * checkerboard u * q s u)) ↔
      (antiQuadOn (sqFace i)ᶜ q = quadPoly q ∨ antiQuadOn (sqFace i)ᶜ q = -quadPoly q) := by
  have key : ∀ q' : Fin 8 → Fin 8 → K,
      (∀ s t, q' s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) →
      (antiQuadOn (sqFace i)ᶜ q' = quadPoly q' ∨ antiQuadOn (sqFace i)ᶜ q' = -quadPoly q') →
      (antiQuadOn (sqFace i)ᶜ (fun s u ↦ checkerboard s * checkerboard u * q' s u) =
          quadPoly (fun s u ↦ checkerboard s * checkerboard u * q' s u) ∨
        antiQuadOn (sqFace i)ᶜ (fun s u ↦ checkerboard s * checkerboard u * q' s u) =
          -quadPoly (fun s u ↦ checkerboard s * checkerboard u * q' s u)) := by
    intro q' hU' h
    rw [← hsqq_phi_anti i hU', ← hsqq_phi_quad]
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, map_neg])
  constructor
  · intro h
    have hU' : ∀ s t, checkerboard s * checkerboard t * q s t ≠ 0 →
        s ∉ sqFace i ∧ t ∉ sqFace i := fun s t h ↦ hU s t fun hq ↦ h (by simp [hq])
    have e : (fun s u ↦ checkerboard s * checkerboard u *
        (checkerboard s * checkerboard u * q s u)) = q := by
      funext s u
      linear_combination (q s u * (checkerboard u * checkerboard u)) * hsqq_chi_sq (K := K) s +
        q s u * hsqq_chi_sq (K := K) u
    have := key _ hU' h
    rwa [e] at this
  · exact key q hU

/-- A strictly ordered double sum of a symmetric summand does not see a relabelling. -/
private theorem hsqq_sum_perm {M : Type*} [AddCommMonoid M] (σ : Fin 8 → Fin 8)
    (hσ : Injective σ) (F : Fin 8 → Fin 8 → M) (hF : ∀ s t, F s t = F t s) :
    (∑ s, ∑ t, if σ s < σ t then F s t else 0) = ∑ s, ∑ t, if s < t then F s t else 0 := by
  have e : ∀ s t, (if σ s < σ t then F s t else 0) =
      (if s < t then (if σ s < σ t then F s t else 0) else 0) +
        (if t < s then (if σ s < σ t then F s t else 0) else 0) := by
    intro s t
    rcases lt_trichotomy s t with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]
  rw [sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ e s t]
  simp only [sum_add_distrib]
  rw [show (∑ x, ∑ y, if y < x then (if σ x < σ y then F x y else 0) else 0) =
      ∑ x, ∑ y, if x < y then (if σ y < σ x then F y x else 0) else 0 from sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases h : s < t
  · have hne : σ s ≠ σ t := hσ.ne h.ne
    rcases lt_or_gt_of_ne hne with h' | h'
    · simp [h, h', not_lt.mpr h'.le]
    · simp [h, h', not_lt.mpr h'.le, hF s t]
  · simp [h]

private theorem hsqq_image_sdiff (i : Fin 9) (s t : Fin 8) :
    ((sqFace i)ᶜ \ {Symmetry.gen 2 s, Symmetry.gen 2 t}).image (Symmetry.gen 2) =
      (sqFace (sqPerm i))ᶜ \ {s, t} := by
  ext v
  simp only [mem_image, mem_sdiff, mem_compl, mem_insert, mem_singleton, mem_sqFace_sqPerm]
  constructor
  · rintro ⟨w, ⟨hw, hws⟩, rfl⟩
    refine ⟨by rwa [hsqq_rho_rho], fun h ↦ hws ?_⟩
    rcases h with h | h
    · left; rw [← h, hsqq_rho_rho]
    · right; rw [← h, hsqq_rho_rho]
  · rintro ⟨hv, hvs⟩
    refine ⟨Symmetry.gen 2 v, ⟨hv, fun h ↦ hvs ?_⟩, hsqq_rho_rho v⟩
    rcases h with h | h
    · left; rw [← hsqq_rho_rho v, h, hsqq_rho_rho]
    · right; rw [← hsqq_rho_rho v, h, hsqq_rho_rho]

private theorem hsqq_rename_anti (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) :
    rename (Symmetry.gen 2) (antiQuadOn (sqFace i)ᶜ q) =
      antiQuadOn (sqFace (sqPerm i))ᶜ fun s u ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 u) := by
  simp only [antiQuadOn, map_sum, apply_ite (rename _), map_zero, map_mul, rename_C, map_prod,
    rename_X]
  rw [← Equiv.sum_comp (Symmetry.gen 2)]
  conv_lhs => enter [2, s]; rw [← Equiv.sum_comp (Symmetry.gen 2)]
  have hp : ∀ s t : Fin 8, ∏ u ∈ (sqFace i)ᶜ \ {Symmetry.gen 2 s, Symmetry.gen 2 t},
      (X (Symmetry.gen 2 u) : MvPolynomial (Fin 8) K) =
        ∏ u ∈ (sqFace (sqPerm i))ᶜ \ {s, t}, X u := fun s t ↦ by
    rw [← hsqq_image_sdiff i s t, prod_image fun a _ b _ h ↦ (Symmetry.gen 2).injective h]
  simp only [hp]
  exact hsqq_sum_perm _ (Symmetry.gen 2).injective _ fun s t ↦ by rw [hsym, pair_comm]

private theorem hsqq_nadm2_rho (i : Fin 9) {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) :
    (antiQuadOn (sqFace (sqPerm i))ᶜ (fun s u ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 u)) =
        quadPoly (fun s u ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 u)) ∨
      antiQuadOn (sqFace (sqPerm i))ᶜ (fun s u ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 u)) =
        -quadPoly (fun s u ↦ q (Symmetry.gen 2 s) (Symmetry.gen 2 u))) ↔
      (antiQuadOn (sqFace i)ᶜ q = quadPoly q ∨ antiQuadOn (sqFace i)ᶜ q = -quadPoly q) := by
  have hinj := rename_injective (R := K) _ (Symmetry.gen 2).injective
  rw [← hsqq_rename_anti i hsym, ← rename_quadPoly hsym, ← map_neg, hinj.eq_iff, hinj.eq_iff]

/-- **`SQQOrbit` preserves the complement of the exceptional stratum**. Project-local (Q18). -/
theorem not_sqNadm_of_sqqOrbit {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (h : SQQOrbit l i q l' i' b) (hn : ¬ SqNadm l i q) :
    ¬ SqNadm l' i' b := by
  obtain ⟨-, hsym, -, hU, -⟩ := hd
  rintro ⟨h1, h2⟩
  apply hn
  obtain ⟨rfl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨h1, (hsqq_nadm2_smul _ hr q).mp h2⟩
  · exact ⟨h1, (hsqq_nadm2_chi _ hU).mp ((hsqq_nadm2_smul _ hr _).mp h2)⟩
  · exact ⟨h1, (hsqq_nadm2_rho _ hsym).mp ((hsqq_nadm2_smul _ hr _).mp h2)⟩
  · have hU' : ∀ s t, q (Symmetry.gen 2 s) (Symmetry.gen 2 t) ≠ 0 →
        s ∉ sqFace (sqPerm i) ∧ t ∉ sqFace (sqPerm i) := fun s t hst ↦ by
      obtain ⟨h1, h2⟩ := hU _ _ hst
      exact ⟨fun h ↦ h1 ((mem_sqFace_sqPerm i s).mp h), fun h ↦ h2 ((mem_sqFace_sqPerm i t).mp h)⟩
    exact ⟨h1, (hsqq_nadm2_rho i hsym).mp
      ((hsqq_nadm2_chi (sqPerm i) hU').mp ((hsqq_nadm2_smul _ hr _).mp h2))⟩

end Orbit

/-! ## Project-local Mathlib supplement — the family is closed off the exceptional stratum -/

section Closed

/-- **Members of the family are multi-affine** (for `SqQData l i q`). Project-local (Q18). -/
theorem polyMA_of_sqqFamily {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (R : MvPolynomial (Fin 8) K) (hR : sqqFamily l i q R) : PolyMA R := by
  obtain ⟨l', i', b, hb, rfl⟩ := hR
  exact polyMA_sqQuad l' i' (sqQData_of_sqqOrbit hd hb).2.2.2.1

private theorem hsqq_twist_C {P P' : MvPolynomial (Fin 8) K}
    (h : twist checkerboard (evalP P) = evalP P') (c : K) :
    twist checkerboard (evalP (C c * P)) = evalP (C c * P') := by
  funext f
  have := congrFun h f
  simp only [twist, evalP, eval_mul, eval_C] at this ⊢
  rw [this]

private theorem hsqq_cond {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hb : SQQOrbit l i q l' i' b) (ε : Bool) :
    ∃ i'' b', SQQOrbit l i q l' i'' b' ∧
      cond ε (rename (Symmetry.gen 2) (sqQuad l' i' b)) (sqQuad l' i' b) = sqQuad l' i'' b' := by
  cases ε
  · exact ⟨i', b, hb, rfl⟩
  · exact ⟨_, _, sqqOrbit_rho hb, rename_sqQuad l' i' (sqQData_of_sqqOrbit hd hb).2.1⟩

/-- **The family is twist-closed off the exceptional stratum** (characteristic zero,
`SqQData l i q`, `¬ SqNadm l i q`). Project-local (Q18). -/
theorem twistClosed_sqqFamily [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : ¬ SqNadm l i q) : TwistClosed (sqqFamily l i q) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨l', i', b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨i'', b', hb', hsrc⟩ := hsqq_cond hd hb ε
  rw [hsrc] at hsign ht
  have hL := sqQData_of_sqqOrbit hd hb'
  have horb : SQQOrbit l i q l' i''
      fun s u ↦ sqSign i'' * (checkerboard s * checkerboard u * b' s u) :=
    sqqOrbit_smul (sqqOrbit_chi hb') (hsqq_sqSign_ne_zero i'')
  have hL'' := sqQData_of_sqqOrbit hd horb
  refine ⟨_, ⟨l', i'', _, horb, rfl⟩, ?_⟩
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_sqQuad hL hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ | ⟨-, hN⟩
  · subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 4 * δ ^ 4 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hsqq_twist_C (twist_sqQuad l' i'' b')] at ht
    refine ⟨κ * (α ^ 4 * δ ^ 4), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_sqQuad l' i'' hL''.2.2.2.1)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · subst h1 h2
    simp only [gdet, zero_mul, zero_sub, ne_eq, neg_eq_zero] at hg
    have hc : β ^ 4 * γ ^ 4 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hsqq_twist_C (twist_antiSqQuad l' i'' hL.2.2.2.1)] at ht
    refine ⟨κ * (β ^ 4 * γ ^ 4), mul_ne_zero hκ hc, false, (0, 1, 1, 0), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_sqQuad_anti l' i'' hL''.2.1 hL''.2.2.1 hL''.2.2.2.1 1 1]
    simp only [one_pow, mul_one, map_one, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · exact absurd hN (not_sqNadm_of_sqqOrbit hd hb' hn)

end Closed

end

end IntegrableSystems.CubeType.HomRedSqQuad
