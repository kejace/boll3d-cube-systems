module

public import IntegrableSystems.Classification.CubeTypeHomRedKindExceptional
public import IntegrableSystems.Classification.CubeTypeHomRedKindVertex

/-!
# Homogeneous targets of the edge kernel with cubic content

Q18 family closure for homogeneous targets of arbitrary degree. The regular, stratified,
and exceptional content cases retain their existing coefficient orbits. These results concern
declared equivalence; they do not assert the full reducible cover or O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedEdgeCubClosure

open Function Finset MvPolynomial
open HomRedEdgeCub HomRedEdgeCubStrat HomRedEdgeCubExc
open HomRedVertexCub (cubSets cubPoly CubData chiS)
open HomRedKindVertex (signHom_of_isHomogeneous)
open HomRedKindExceptional

noncomputable section

variable {K : Type*} [Field K]

private theorem ne_seven {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem isHomogeneous_of_C_mul {P : MvPolynomial (Fin 8) K} {κ : K}
    (hκ : κ ≠ 0) {m : ℕ} (h : (C κ * P).IsHomogeneous m) : P.IsHomogeneous m := by
  intro d hd
  exact h (by rw [coeff_C_mul]; exact mul_ne_zero hκ hd)

private theorem squarefree_degree (S : Finset (Fin 8)) :
    (Multiaffine.squarefreeExponent S).degree = S.card := by
  simp [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support,
    Multiaffine.squarefreeExponent_apply]

/-- Slotwise diagonal pullbacks preserve homogeneous degree. -/
theorem isHomogeneous_cubePull_diagonal {P : MvPolynomial (Fin 8) K} {m : ℕ}
    (hh : P.IsHomogeneous m) (a d : Fin 8 → K) :
    (cubePull P (fun k ↦ (a k, 0, 0, d k))).IsHomogeneous m := by
  unfold cubePull
  refine IsHomogeneous.sum _ _ m fun S _ ↦ ?_
  by_cases hS : S.card = m
  · simp only [C_0, add_zero, zero_mul, zero_add]
    have hp : (∏ k ∈ S, C (a k) * X k : MvPolynomial (Fin 8) K).IsHomogeneous S.card := by
      simpa using IsHomogeneous.prod S (fun k ↦ C (a k) * X k) (fun _ ↦ 1)
        (fun k _ ↦ isHomogeneous_C_mul_X (a k) k)
    have hc : (∏ k ∈ Sᶜ, C (d k) : MvPolynomial (Fin 8) K).IsHomogeneous 0 := by
      simpa using IsHomogeneous.prod Sᶜ (fun k ↦ C (d k)) (fun _ ↦ 0)
        (fun k _ ↦ isHomogeneous_C (Fin 8) (d k))
    simpa [hS, mul_assoc] using (hp.mul hc).C_mul (P.coeff (Multiaffine.squarefreeExponent S))
  · rw [hh.coeff_eq_zero (by simpa only [squarefree_degree] using hS), C_0, zero_mul, zero_mul]
    exact isHomogeneous_zero _ _ _

/-- Slotwise anti-diagonal pullbacks complement homogeneous degree in eight variables. -/
theorem isHomogeneous_cubePull_antidiagonal {P : MvPolynomial (Fin 8) K} {m : ℕ}
    (hh : P.IsHomogeneous m) (b c : Fin 8 → K) :
    (cubePull P (fun k ↦ (0, b k, c k, 0))).IsHomogeneous (8 - m) := by
  unfold cubePull
  refine IsHomogeneous.sum _ _ (8 - m) fun S _ ↦ ?_
  by_cases hS : S.card = m
  · simp only [C_0, add_zero, zero_mul, zero_add]
    have hp : (∏ k ∈ Sᶜ, C (c k) * X k : MvPolynomial (Fin 8) K).IsHomogeneous (8 - m) := by
      simpa [card_compl, hS] using IsHomogeneous.prod Sᶜ (fun k ↦ C (c k) * X k)
        (fun _ ↦ 1) (fun k _ ↦ isHomogeneous_C_mul_X (c k) k)
    have hc : (∏ k ∈ S, C (b k) : MvPolynomial (Fin 8) K).IsHomogeneous 0 := by
      simpa using IsHomogeneous.prod S (fun k ↦ C (b k)) (fun _ ↦ 0)
        (fun k _ ↦ isHomogeneous_C (Fin 8) (b k))
    simpa [mul_assoc] using (hc.mul hp).C_mul (P.coeff (Multiaffine.squarefreeExponent S))
  · rw [hh.coeff_eq_zero (by simpa only [squarefree_degree] using hS), C_0, zero_mul, zero_mul]
    exact isHomogeneous_zero _ _ _

private theorem orbit0_refl (e : Fin 8) (p : K) (f : Finset (Fin 8) → K) :
    ECOrbit0 e p f e p f :=
  ⟨1, one_ne_zero, Or.inl ⟨rfl, rfl, fun S _ ↦ by ring⟩⟩

/-! Local finite-set identities and orbit operations shared by the stratum closures. -/

private theorem closure_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem closure_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem closure_chiS_sq (S : Finset (Fin 8)) : (chiS S : K) * chiS S = 1 := by
  rw [chiS, ← prod_mul_distrib]
  exact prod_eq_one fun k _ ↦ closure_chi_sq k

private theorem closure_mem_image_rho (A : Finset (Fin 8)) (k : Fin 8) :
    k ∈ A.image (Symmetry.gen 2) ↔ Symmetry.gen 2 k ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    rwa [closure_rho_rho]
  · intro h
    exact mem_image.mpr ⟨_, h, closure_rho_rho k⟩

private theorem closure_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  ext k; rw [closure_mem_image_rho, closure_mem_image_rho, closure_rho_rho]

private theorem closure_image_mem {S : Finset (Fin 8)} (hS : S ∈ cubSets) :
    S.image (Symmetry.gen 2) ∈ cubSets := by
  rw [cubSets, mem_powersetCard] at hS ⊢
  refine ⟨?_, by rw [card_image_of_injective _ (Symmetry.gen 2).injective, hS.2]⟩
  intro k hk
  rw [closure_mem_image_rho] at hk
  have := hS.1 hk
  simp only [mem_compl, mem_singleton] at this ⊢
  intro h; apply this; rw [h]; rfl

private theorem closure_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem closure_chiS_rho (S : Finset (Fin 8)) :
    (chiS (S.image (Symmetry.gen 2)) : K) = chiS S := by
  rw [chiS, prod_image (fun _ _ _ _ h ↦ (Symmetry.gen 2).injective h), chiS]
  exact prod_congr rfl fun k _ ↦ closure_chi_rho k

private theorem closure_o0_negchi {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q f e' (-p') fun S ↦ -(chiS S * b S) := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩)⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inl ⟨rfl, neg_neg _, fun S hS ↦ ?_⟩⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f S) * closure_chiS_sq (K := K) S
  · exact ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 S hS]; ring⟩))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inl ⟨rfl, neg_neg _, fun S hS ↦ ?_⟩))⟩
    dsimp only; rw [h1 S hS]
    linear_combination (-t * f (S.image (Symmetry.gen 2))) * closure_chiS_sq (K := K) S

private theorem closure_o0_rho {e e' : Fin 8} {q p' : K} {f b : Finset (Fin 8) → K}
    (h : ECOrbit0 e q f e' p' b) :
    ECOrbit0 e q f (Symmetry.gen 2 e') p' fun S ↦ b (S.image (Symmetry.gen 2)) := by
  obtain ⟨t, ht, ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩⟩ := h
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun S hS ↦ h1 _ (closure_image_mem hS)⟩))⟩
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (closure_image_mem hS), closure_chiS_rho]⟩))⟩
  · exact ⟨t, ht, Or.inl ⟨closure_rho_rho e, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (closure_image_mem hS), closure_image_image]⟩⟩
  · exact ⟨t, ht, Or.inr (Or.inl ⟨closure_rho_rho e, rfl, fun S hS ↦ by
      dsimp only; rw [h1 _ (closure_image_mem hS), closure_chiS_rho, closure_image_image]⟩)⟩

private theorem regular_cond {e e' : Fin 8} {p p' : K} {f b : Finset (Fin 8) → K}
    (hb : ECOrbit e p f e' p' b) (ε : Bool) :
    ∃ e'' b', ECOrbit e p f e'' p' b' ∧
      cond ε (rename (Symmetry.gen 2) (edgeCub e' p' b)) (edgeCub e' p' b) =
        edgeCub e'' p' b' := by
  cases ε
  · exact ⟨e', b, hb, rfl⟩
  · exact ⟨_, _, ecOrbit_rho hb, rename_edgeCub e' p' b⟩

/-- Every homogeneous target declared-equivalent to regular edge-cubic data stays in its
existing orbit, up to a nonzero scalar. The target degree is unrestricted. -/
theorem eq_edgeCub_of_u0DeclEquiv [CharZero K] {e : Fin 8} {p : K}
    {f : Finset (Fin 8) → K} (hd : ECData e p f) {P' : MvPolynomial (Fin 8) K}
    {m : ℕ} (hh : P'.IsHomogeneous m)
    (h : U0DeclEquiv (evalP (edgeCub e p f)) (evalP P')) :
    ∃ c e' p' f', c ≠ 0 ∧ ECOrbit e p f e' p' f' ∧ P' = C c * edgeCub e' p' f' := by
  obtain ⟨R, ⟨e₂, p₂, f₂, hb₂, rfl⟩, κ, hκ, ε, g, hg, hE⟩ :=
    comOrbitSet_of_u0DeclEquiv (polyMA_of_ecFamily hd) (twistClosed_ecFamily hd)
      ⟨e, p, f, Or.inl (orbit0_refl e p f), rfl⟩ h
  obtain ⟨e₃, f₃, hb₃, hsrc⟩ := regular_cond hb₂ ε
  rw [hsrc] at hE
  have hs : SignHom (evalP (C κ * cubePull (edgeCub e₃ p₂ f₃) (fun _ ↦ g))) :=
    hE ▸ signHom_of_isHomogeneous hh
  have hd₃ := ecData_of_ecOrbit hd hb₃
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_edgeCub hd₃ hg hκ hs with ⟨hβ, hγ, heq⟩ | ⟨hα, hδ, heq⟩
  · simp only at hβ hγ heq
    subst hβ hγ
    have ha : α ≠ 0 := fun hz ↦ hg (by simp [gdet, hz])
    have hd : δ ≠ 0 := fun hz ↦ hg (by simp [gdet, hz])
    refine ⟨κ * (α ^ 4 * δ ^ 4), e₃, p₂, f₃,
      mul_ne_zero hκ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)), hb₃, ?_⟩
    rw [hE, heq, ← mul_assoc, ← C_mul]
  · simp only at hα hδ heq
    subst hα hδ
    have hb : β ≠ 0 := fun hz ↦ hg (by simp [gdet, hz])
    have hc : γ ≠ 0 := fun hz ↦ hg (by simp [gdet, hz])
    refine ⟨κ * (β ^ 4 * γ ^ 4) * p₂, e₃, p₂⁻¹, fstar e₃ f₃,
      mul_ne_zero (mul_ne_zero hκ (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc))) hd₃.2.1,
      ecOrbit_inv hd hb₃, ?_⟩
    rw [hE, heq, antiEdgeCub_eq hd₃.1 hd₃.2.1 hd₃.2.2.1,
      ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]

private theorem exceptional_member [CharZero K] {e e₂ : Fin 8} {p : K}
    {f f₂ : Finset (Fin 8) → K} (hd : ECExc e p f)
    (hb : ECOrbit0 e p f e₂ (-1) f₂) {ι : K × K × K × K} (hιM : ExcMat ι)
    {κ : K} (hκ : κ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    {P' : MvPolynomial (Fin 8) K} {m : ℕ} (hh : P'.IsHomogeneous m)
    (hE : P' = C κ * cubePull (excQ e₂ f₂ ι) (fun _ ↦ g)) :
    ∃ c e' p' f', c ≠ 0 ∧ ECOrbit0 e p f e' p' f' ∧ P' = C c * edgeCub e' p' f' := by
  obtain ⟨he₃, _, hsupp, hcd, hV⟩ := ecExc_of_ecOrbit0 hd hb
  have hV' : ∀ T ∈ (({e₂, 7}ᶜ : Finset (Fin 8)).powersetCard 2), pairE f₂ T = 0 := by
    have hf : hStrat (-1) f₂ = f₂ := by funext S; norm_num [hStrat]
    rwa [hf] at hV
  rw [cubePull_excQ_const he₃ hsupp hV' ι hg] at hE
  have hιM' := excMat_conj hιM hg
  generalize gmul (gadj g) (gmul ι g) = ι' at hE hιM'
  have hH : (excQ e₂ f₂ ι').IsHomogeneous m := isHomogeneous_of_C_mul hκ (hE ▸ hh)
  obtain ⟨hb0, hc0⟩ := diag_of_isHomogeneous_excQ_any_degree he₃ hsupp hcd hιM'.1 hH
  obtain ⟨a, b, c, d⟩ := ι'
  simp only at hb0 hc0
  subst hb0 hc0
  have hd0 : d ≠ 0 := fun hz ↦ hιM'.1 (by simp [gdet, hz])
  rcases hιM'.2 with ⟨_, _, had⟩ | ⟨htr, _⟩
  · simp only at had
    subst a
    refine ⟨κ * d ^ 4, e₂, -1, f₂, mul_ne_zero hκ (pow_ne_zero _ hd0), hb, ?_⟩
    rw [hE, excQ_scalar he₃ hsupp, ← mul_assoc, ← C_mul]
  · simp only at htr
    have ha : a = -d := by linear_combination htr
    subst ha
    refine ⟨κ * d ^ 4, e₂, 1, (fun S ↦ -(chiS S * f₂ S)),
      mul_ne_zero hκ (pow_ne_zero _ hd0), by simpa using closure_o0_negchi hb, ?_⟩
    rw [hE, excQ_nu he₃ hsupp, ← mul_assoc, ← C_mul]

/-- Every homogeneous target declared-equivalent to exceptional edge-cubic data stays in its
four-operation orbit, up to a nonzero scalar. No target degree is prescribed. -/
theorem eq_edgeCub_of_u0DeclEquiv_exc [CharZero K] {e : Fin 8} {p : K}
    {f : Finset (Fin 8) → K} (hd : ECExc e p f) {P' : MvPolynomial (Fin 8) K}
    {m : ℕ} (hh : P'.IsHomogeneous m)
    (h : U0DeclEquiv (evalP (edgeCub e p f)) (evalP P')) :
    ∃ c e' p' f', c ≠ 0 ∧ ECOrbit0 e p f e' p' f' ∧ P' = C c * edgeCub e' p' f' := by
  obtain ⟨R, ⟨e₂, f₂, ι, hb, hιM, rfl⟩, κ, hκ, ε, g, hg, hE⟩ :=
    comOrbitSet_of_u0DeclEquiv (polyMA_of_excFamily hd) (twistClosed_excFamily hd)
      (edgeCub_mem_excFamily hd) h
  cases ε
  · exact exceptional_member hd hb hιM hκ hg hh hE
  · obtain ⟨he₃, _, hsupp, _⟩ := ecExc_of_ecOrbit0 hd hb
    rw [Bool.cond_true, rename_excQ he₃ hsupp] at hE
    exact exceptional_member hd (closure_o0_rho hb) hιM hκ hg hh hE

private theorem edgeCub_ne_zero {e : Fin 8} (he : e ≠ 7) (p : K)
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0)
    (hf : CubData f) : edgeCub e p f ≠ 0 := by
  obtain ⟨S, hS, hfS⟩ := hf
  have heS : e ∉ S := fun h ↦ hfS (hsupp S hS h)
  intro h
  have := coeff_edgeCub_seven he p hsupp hS heS
  rw [h, AddMonoidAlgebra.coeff_zero] at this
  exact hfS this.symm

private theorem eval_smul {F : MvPolynomial (Fin 8) K} {n : ℕ} (hF : F.IsHomogeneous n)
    (t : K) (x : Fin 8 → K) : eval (fun k ↦ t * x k) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdeg := hF.degree_eq_sum_deg_support hd
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [← hdeg]
  ring

/-- An odd inversion of nonzero edge-cubic content has no homogeneous degree. -/
theorem not_isHomogeneous_oddQ {e : Fin 8} (he₃ : e = 4 ∨ e = 5 ∨ e = 6) {p : K}
    {f : Finset (Fin 8) → K} (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f)
    (hp : p ≠ 0) {c : K} (hc : c ≠ 0) (m : ℕ) : ¬ (oddQ e p f c).IsHomogeneous m := by
  intro hH
  have hne : oddQ e p f c ≠ 0 := by
    intro hz
    have hInv := oddQ_oddInv_self he₃ p hsupp c
    have hn : C (c ^ 4) * edgeCub e p f ≠ 0 :=
      mul_ne_zero (by simpa using pow_ne_zero 4 hc) (edgeCub_ne_zero (ne_seven he₃) p hsupp hf)
    exact hn (by simpa [hz, cubePull] using hInv.symm)
  rw [oddQ_eq he₃ hsupp] at hH hne
  obtain ⟨hK0, hO0⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨i, j, _, hKh, _⟩ := isHomogeneous_of_mul hK0 hO0 hH
  have ev := fun t ↦ eval_smul hKh t (fun _ ↦ 1)
  simp only [map_add, map_mul, eval_C, eval_X, mul_one] at ev
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have e0 := ev 0
    simp only [pow_zero, one_mul, mul_zero, zero_add] at e0
    exact hp (by linear_combination -e0)
  · have e0 := ev 0
    simp only [zero_pow hi.ne', zero_mul, mul_zero, zero_add] at e0
    exact hc e0

private theorem stratum_member [CharZero K] {e e₂ : Fin 8} {p p₂ : K}
    {f f₂ : Finset (Fin 8) → K} (hd : ECStrat e p f)
    (hb : ECOrbit0 e p f e₂ p₂ f₂) {R : MvPolynomial (Fin 8) K}
    (hR : R = edgeCub e₂ p₂ f₂ ∨ ∃ c : K, c ≠ 0 ∧ R = oddQ e₂ p₂ f₂ c)
    {κ : K} (hκ : κ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    {P' : MvPolynomial (Fin 8) K} {m : ℕ} (hh : P'.IsHomogeneous m)
    (hE : P' = C κ * cubePull R (fun _ ↦ g)) :
    ∃ c e' p' f', c ≠ 0 ∧ ECOrbit0 e p f e' p' f' ∧ P' = C c * edgeCub e' p' f' := by
  have hd₂ := ecStrat_of_ecOrbit0 hd hb
  obtain ⟨he₃, hp2, hsupp, hf, _⟩ := ecStrat_of_ecOrbit0 hd hb
  have hp : p₂ ≠ 0 := by rintro rfl; norm_num at hp2
  have hH : (cubePull R (fun _ ↦ g)).IsHomogeneous m := isHomogeneous_of_C_mul hκ (hE ▸ hh)
  have hs : SignHom (evalP (C κ * cubePull R (fun _ ↦ g))) := hE ▸ signHom_of_isHomogeneous hh
  obtain ⟨α, β, γ, δ⟩ := g
  have hg0 := hg
  simp only [gdet] at hg
  rcases hR with rfl | ⟨c, hc, rfl⟩
  · rcases signHom_pull_edgeCub_strat hd₂ hg0 hκ hs with ⟨hβ, hγ⟩ | ⟨hα, hδ⟩ | hσ
    · simp only at hβ hγ
      subst hβ hγ
      have ha : α ≠ 0 := fun hz ↦ hg (by simp [hz])
      have hd : δ ≠ 0 := fun hz ↦ hg (by simp [hz])
      refine ⟨κ * (α ^ 4 * δ ^ 4), e₂, p₂, f₂,
        mul_ne_zero hκ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)), hb, ?_⟩
      rw [hE, cubePull_edgeCub_diag (ne_seven he₃) p₂ hsupp, ← mul_assoc, ← C_mul]
    · simp only at hα hδ
      subst hα hδ
      have hb0 : β ≠ 0 := fun hz ↦ hg (by simp [hz])
      have hc0 : γ ≠ 0 := fun hz ↦ hg (by simp [hz])
      obtain ⟨ε, hε, hA⟩ := antiEdgeCub_strat hd₂
      have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
      refine ⟨κ * (β ^ 4 * γ ^ 4) * (p₂ * ε), e₂, p₂, f₂,
        mul_ne_zero (mul_ne_zero hκ (mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hc0)))
          (mul_ne_zero hp hε0), hb, ?_⟩
      rw [hE, cubePull_edgeCub_antiScaled (ne_seven he₃) p₂ hsupp, hA,
        ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
    · exact absurd hH (not_isHomogeneous_pull_edgeCub_strat_any_degree hd₂ hg0 hσ)
  · exfalso
    have hQ : PolyMA (oddQ e₂ p₂ f₂ c) := polyMA_cubePull _ _
    have hdiag : ((β = 0 ∧ γ = 0) ∨ (α = 0 ∧ δ = 0)) → False := by
      intro hdg
      have h1 := congrArg (fun P ↦ cubePull P (fun _ ↦ gadj (α, β, γ, δ))) hE
      rw [cubePull_C_mul, cubePull_cubePull hQ] at h1
      simp only [gmul_gadj] at h1
      rw [cubePull_scalar_all hQ (fun _ ↦ gdet (α, β, γ, δ)), ← mul_assoc, ← C_mul] at h1
      have hD : κ * ∏ _k : Fin 8, gdet (α, β, γ, δ) ≠ 0 :=
        mul_ne_zero hκ (prod_ne_zero_iff.mpr fun _ _ ↦ hg0)
      obtain ⟨n, hL⟩ : ∃ n, (cubePull P' (fun _ ↦ gadj (α, β, γ, δ))).IsHomogeneous n := by
        rcases hdg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨m, by simpa [gadj] using
            isHomogeneous_cubePull_diagonal hh (fun _ ↦ δ) (fun _ ↦ α)⟩
        · exact ⟨8 - m, by simpa [gadj] using
            isHomogeneous_cubePull_antidiagonal hh (fun _ ↦ -β) (fun _ ↦ -γ)⟩
      rw [h1] at hL
      exact not_isHomogeneous_oddQ he₃ hsupp hf hp hc n (isHomogeneous_of_C_mul hD hL)
    rcases signHom_pull_oddQ hd₂ hc hg0 hκ hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hσ, hsq⟩
    · exact hdiag (Or.inl ⟨h1, h2⟩)
    · exact hdiag (Or.inr ⟨h1, h2⟩)
    · have hα : α ≠ 0 := by rintro rfl; apply hg; linear_combination -hσ
      have hγ : γ ≠ 0 := by rintro rfl; apply hg; linear_combination hσ
      have h1 := congrArg (fun P ↦ cubePull P checkerMu) hE
      rw [cubePull_C_mul, HomRedSqQuadNadm.cubePull_checkerMu_const hQ hα hγ hσ] at h1
      have hL : (cubePull P' checkerMu).IsHomogeneous m :=
        isHomogeneous_cubePull_diagonal hh checkerboard (fun _ ↦ 1)
      rw [h1] at hL
      have hl : κ * (γ / α) ^ 4 * c ^ 4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hκ (pow_ne_zero _ (div_ne_zero hγ hα))) (pow_ne_zero _ hc)
      rcases hsq with hsq | hsq
      · have hcg : (α / γ) ^ 2 = c := by rw [div_pow, hsq]; field_simp
        rw [hcg, oddQ_oddInv_self he₃ p₂ hsupp, cubePull_C_mul,
          ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul] at hL
        exact not_isHomogeneous_pull_edgeCub_strat_any_degree hd₂ hg0 hσ
          (isHomogeneous_of_C_mul hl hL)
      · have hcg : (α / γ) ^ 2 = -c := by rw [div_pow, hsq]; field_simp
        rw [hcg, oddQ_oddInv_neg he₃ p₂ hsupp, cubePull_edgeCub_checkerMu he₃ p₂ hsupp,
          cubePull_C_mul, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul] at hL
        exact not_isHomogeneous_pull_edgeCub_strat_any_degree
          (ecStrat_of_ecOrbit0 hd (closure_o0_negchi hb)) hg0 hσ (isHomogeneous_of_C_mul hl hL)

/-- Every homogeneous target declared-equivalent to stratified edge-cubic data stays in its
four-operation orbit, up to a nonzero scalar. Odd-inversion family members cannot escape into
any homogeneous degree. -/
theorem eq_edgeCub_of_u0DeclEquiv_strat [CharZero K] {e : Fin 8} {p : K}
    {f : Finset (Fin 8) → K} (hd : ECStrat e p f) {P' : MvPolynomial (Fin 8) K}
    {m : ℕ} (hh : P'.IsHomogeneous m)
    (h : U0DeclEquiv (evalP (edgeCub e p f)) (evalP P')) :
    ∃ c e' p' f', c ≠ 0 ∧ ECOrbit0 e p f e' p' f' ∧ P' = C c * edgeCub e' p' f' := by
  obtain ⟨R, ⟨e₂, p₂, f₂, hb, hR⟩, κ, hκ, ε, g, hg, hE⟩ :=
    comOrbitSet_of_u0DeclEquiv (polyMA_of_ecsFamily hd) (twistClosed_ecsFamily hd)
      ⟨e, p, f, orbit0_refl e p f, Or.inl rfl⟩ h
  cases ε
  · exact stratum_member hd hb hR hκ hg hh hE
  · rw [Bool.cond_true] at hE
    refine stratum_member hd (closure_o0_rho hb) (R := rename (Symmetry.gen 2) R) ?_ hκ hg hh hE
    obtain ⟨he₃, _, hsupp, _⟩ := ecStrat_of_ecOrbit0 hd hb
    rcases hR with rfl | ⟨c, hc, rfl⟩
    · exact Or.inl (rename_edgeCub _ _ _)
    · exact Or.inr ⟨c, hc, rename_oddQ he₃ p₂ hsupp c⟩

/-- Homogeneous-target closure for every nonzero edge kernel with cubic content. The existing
regular/stratified/exceptional trichotomy supplies the appropriate orbit; no exclusion condition
on the source data and no degree condition on the homogeneous target is required. -/
theorem eq_edgeCub_of_u0DeclEquiv_base [CharZero K] {e : Fin 8} {p : K}
    {f : Finset (Fin 8) → K} (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0)
    (hsupp : ∀ S ∈ cubSets, e ∈ S → f S = 0) (hf : CubData f)
    {P' : MvPolynomial (Fin 8) K} {m : ℕ} (hh : P'.IsHomogeneous m)
    (h : U0DeclEquiv (evalP (edgeCub e p f)) (evalP P')) :
    ∃ c e' p' f', c ≠ 0 ∧ ECOrbit e p f e' p' f' ∧ P' = C c * edgeCub e' p' f' := by
  rcases ecData_or_ecStrat_or_ecExc he hp hsupp hf with hd | hd | hd
  · exact eq_edgeCub_of_u0DeclEquiv hd hh h
  · obtain ⟨c, e', p', f', hc, hor, hEq⟩ := eq_edgeCub_of_u0DeclEquiv_strat hd hh h
    exact ⟨c, e', p', f', hc, Or.inl hor, hEq⟩
  · obtain ⟨c, e', p', f', hc, hor, hEq⟩ := eq_edgeCub_of_u0DeclEquiv_exc hd hh h
    exact ⟨c, e', p', f', hc, Or.inl hor, hEq⟩

end

end IntegrableSystems.CubeType.HomRedEdgeCubClosure
