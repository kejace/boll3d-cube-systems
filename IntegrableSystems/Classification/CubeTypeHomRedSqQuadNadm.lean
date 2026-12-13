module

public import IntegrableSystems.Classification.CubeTypeHomRedSqQuadInv
public import IntegrableSystems.Classification.CubeTypeHomRedSqQuadRes
public import IntegrableSystems.Classification.CubeTypeHomRedSqStab

/-!
# Face pairings with quadratic content: assembly and the exceptional stratum

Blueprint chapter `Classification_CubeTypeHomRedSqQuadNadm` (queue Q18 k2, O2-E (b2)).

Scope. (A) Off the exceptional stratum `SqNadm` and off resonant content (characteristic zero):
the witness-free iff for the declared classes of the kind `sqQuad l i q`, and the invariance of
the stratum. (B) On the stratum: a checkerboard twist of a sign-homogeneous common pull is an
odd-slot inversion, and the resulting lower bound on the mixed zero-even-pair row (explicit
witnesses): `sqQuad l i q` is declared-equivalent to the datum on the partner face pairing.
(C) Section `Upper`: the matching upper bound on that row (characteristic zero, no witness, no
`SqNadm` hypothesis) and the iffs (with explicit witnesses, and witness-free off resonance).
(D) Section `Rows`: on rows B (zero odd–even content) and aligned C (zero even-pair content,
`i` aligned) of the stratum, the lower bound by the `ζ`-partner (`ζ⁴ = -1`, characteristic
zero, explicit witnesses). (E) Section `RowA` (iter 1050): row A (`q 0 m_i ≠ 0`, odd–even
content nonzero) of the stratum: the witness-free iff, declared class = `SQQOrbit` (characteristic
zero). (F) Section `RowBC` (iter 1050): rows B and aligned C: the upper bound by the inverted
orbits of the datum and of its `ζ`-partners (characteristic zero, no witness). Not a
classification of reducible forms, not O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqQuadNadm

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedSqQuad
open IntegrableSystems.CubeType.HomRedSqQuadInv
open IntegrableSystems.CubeType.HomRedSqQuadRes
open IntegrableSystems.CubeType.HomRedFactor
  (facePull polyMA_facePull cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedQuadPull (quadPoly coeff_quadPoly)
open IntegrableSystems.CubeType.HomRedEdgeQuad (antiQuadOn)
open IntegrableSystems.CubeType.HomRedSqPull (sqFace sqPerm sqSign sqU sqV sqW)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — odd inversion and partner pairings -/

section Defs

/-- **Odd inversion**: identity on even slots, `x ↦ c / x` on odd slots. Project-local (Q18). -/
def oddInv (c : K) : Fin 8 → K × K × K × K := parMu (1, 0, 0, 1) (0, c, 1, 0)

/-- **The partner face pairing** (`1 ↔ 2`, `4 ↔ 5`, `7 ↔ 8`). Project-local (Q18). -/
def sqPartner : Fin 9 → Fin 9 := ![0, 2, 1, 3, 5, 4, 6, 8, 7]

/-- **First odd slot off the face of `i`**. Project-local (Q18). -/
def oddA : Fin 9 → Fin 8 := ![2, 2, 2, 1, 1, 1, 1, 1, 1]

/-- **Second odd slot off the face of `i`**. Project-local (Q18). -/
def oddB : Fin 9 → Fin 8 := ![3, 3, 3, 3, 3, 3, 2, 2, 2]

/-- **The odd swap of the content**: `q ∘ (ω × ω)` with `ω` the transposition of the two odd
slots off the face. Project-local (Q18). -/
def swapQ (i : Fin 9) (q : Fin 8 → Fin 8 → K) (s t : Fin 8) : K :=
  q (Equiv.swap (oddA i) (oddB i) s) (Equiv.swap (oddA i) (oddB i) t)

end Defs

/-! ## Project-local Mathlib supplement — assembly off the stratum -/

section Assembly

/-- **The witness-free iff** (characteristic zero, off the exceptional stratum, non-resonant
content): `sqQuad l i q ~ sqQuad l' i' q'` under `U0DeclEquiv` iff `SQQOrbitInv l i q l' i' q'`.
Project-local (Q18); one kind of the reducible list; not a classification of reducible forms, not
O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqQuad_iff_nonres [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q) (hd' : SqQData l' i' q')
    (hN : ¬ SqNadm l i q) (hres : ∀ c : K, q ≠ fun s t ↦ c * critQ l i s t) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q')) ↔
      SQQOrbitInv l i q l' i' q' :=
  haveI : Infinite K := CharZero.infinite K
  u0DeclEquiv_sqQuad_iff hd hd' hN (exists_mobiusPoleWitness_sqQuad hd hres)

/-- **The exceptional stratum is a union of declared classes within the kind** (characteristic
zero, no witness hypothesis). Project-local (Q18); not O2-complete, not BHCC. -/
theorem not_u0DeclEquiv_sqQuad_of_nadm [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q) (hd' : SqQData l' i' q')
    (hn : SqNadm l i q) (hn' : ¬ SqNadm l' i' q') :
    ¬ U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q')) := fun h ↦
  not_sqNadm_of_sqqOrbitInv hd' (sqqOrbitInv_of_u0DeclEquiv hd' hd hn' (Relation.EqvGen.symm _ _ h))
    hn' hn

end Assembly

/-! ## Project-local Mathlib supplement — the twist of a sign-homogeneous pull -/

section Twist

/-- **Scaling a slot datum** `(u, v, w, z) ↦ (s u, s v, s w, s z)`. Project-local (Q18). -/
def gscale (s : K) (g : K × K × K × K) : K × K × K × K :=
  (s * g.1, s * g.2.1, s * g.2.2.1, s * g.2.2.2)

private theorem hsqn_prod_scale (S : Finset (Fin 8)) (s a b : Fin 8 → K) :
    ∏ k ∈ S, (C (s k * a k) * X k + C (s k * b k) : MvPolynomial (Fin 8) K) =
      C (∏ k ∈ S, s k) * ∏ k ∈ S, (C (a k) * X k + C (b k)) := by
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul]; ring

/-- **Slot scaling**: pulling back by `gscale (s k) (μ k)` multiplies the cube pullback by
`∏ s_k` (any field, any polynomial). Project-local (Q18). -/
theorem cubePull_scale_slots (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K)
    (s : Fin 8 → K) :
    cubePull P (fun k ↦ gscale (s k) (μ k)) = C (∏ k, s k) * cubePull P μ := by
  simp only [cubePull, mul_sum, gscale]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [hsqn_prod_scale S s (fun k ↦ (μ k).1) (fun k ↦ (μ k).2.1),
    hsqn_prod_scale Sᶜ s (fun k ↦ (μ k).2.2.1) (fun k ↦ (μ k).2.2.2),
    ← prod_mul_prod_compl S s, map_mul]
  ring

/-- **The matrix identity**: for `α ≠ 0`, `γ ≠ 0`, `αδ + βγ = 0`,
`g · diag(-1, 1) = (-γ/α) · ((0, c), (1, 0)) · g` with `c = (α/γ)²`. Project-local (Q18). -/
theorem gmul_neg_one_eq {α β γ δ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) (hxy : α * δ + β * γ = 0) :
    gmul (α, β, γ, δ) (-1, 0, 0, 1) =
      gscale (-γ / α) (gmul (0, (α / γ) ^ 2, 1, 0) (α, β, γ, δ)) := by
  simp only [gmul, gscale, Prod.mk.injEq, zero_mul, mul_zero, add_zero, zero_add, one_mul,
    mul_one, div_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    linear_combination hxy
  · field_simp
  · field_simp
    linear_combination hxy

/-- **Twisting a common pull is an odd inversion** (any field, `P` multi-affine, `α ≠ 0`,
`γ ≠ 0`, `αδ + βγ = 0`, `g = (α, β, γ, δ)`):
`cubePull (cubePull P g) checkerMu = (γ/α)⁴ · cubePull (cubePull P (oddInv (α/γ)²)) g`.
Project-local (Q18). -/
theorem cubePull_checkerMu_const {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {α β γ δ : K}
    (hα : α ≠ 0) (hγ : γ ≠ 0) (hxy : α * δ + β * γ = 0) :
    cubePull (cubePull P (fun _ ↦ (α, β, γ, δ))) checkerMu =
      C ((γ / α) ^ 4) *
        cubePull (cubePull P (oddInv ((α / γ) ^ 2))) (fun _ ↦ (α, β, γ, δ)) := by
  rw [cubePull_cubePull hP, cubePull_cubePull hP (oddInv _)]
  set s : Fin 8 → K := ![1, -γ / α, -γ / α, -γ / α, 1, 1, 1, -γ / α] with hs
  have hprod : ∏ k, s k = (γ / α) ^ 4 := by
    rw [Fin.prod_univ_eight, hs]
    simp only [Matrix.cons_val, one_mul, mul_one]
    ring
  rw [← hprod, ← cubePull_scale_slots]
  congr 1
  have hodd := gmul_neg_one_eq hα hγ hxy
  have heven : gmul (α, β, γ, δ) (1, 0, 0, 1) = gscale 1 (gmul (1, 0, 0, 1) (α, β, γ, δ)) := by
    simp [gmul, gscale]
  funext k
  fin_cases k <;>
    simp only [checkerMu, checkerboard, oddInv, parMu, hs] <;>
    simpa using (by first | exact heven | exact hodd)

end Twist

/-! ## Project-local Mathlib supplement — balanced odd inversion of a face pairing -/

section Balanced

private theorem hsqn_cubePull_add (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp [cubePull, add_mul, sum_add_distrib]

private theorem hsqn_cubePull_prod_X (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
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

private theorem hsqn_prod_four {a b e f : Fin 8}
    (h : a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f) :
    (X a * X b * (X e * X f) : MvPolynomial (Fin 8) K) = ∏ k ∈ {a, b, e, f}, X k := by
  obtain ⟨hab, hae, haf, hbe, hbf, hef⟩ := h
  rw [prod_insert (by simp [hab, hae, haf]), prod_insert (by simp [hbe, hbf]),
    prod_insert (by simp [hef]), prod_singleton]
  ring

private theorem hsqn_term1 (p : K) (a b e f : Fin 8)
    (h : a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f) (μ : Fin 8 → K × K × K × K) :
    cubePull (X a * X b * (C p * (X e * X f))) μ = C p * ∏ k, (if k = a ∨ k = b ∨ k = e ∨ k = f
      then C (μ k).1 * X k + C (μ k).2.1 else C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [show (X a * X b * (C p * (X e * X f)) : MvPolynomial (Fin 8) K) =
      C p * (X a * X b * (X e * X f)) by ring, hsqn_prod_four h, cubePull_C_mul,
    hsqn_cubePull_prod_X]
  simp only [mem_insert, mem_singleton]

private theorem hsqn_term2 (κ p : K) (a b e f : Fin 8)
    (h : a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f) (μ : Fin 8 → K × K × K × K) :
    cubePull (C κ * X a * X b * (C p * (X e * X f))) μ =
      C κ * C p * ∏ k, (if k = a ∨ k = b ∨ k = e ∨ k = f
        then C (μ k).1 * X k + C (μ k).2.1 else C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [show (C κ * X a * X b * (C p * (X e * X f)) : MvPolynomial (Fin 8) K) =
      C κ * (X a * X b * (C p * (X e * X f))) by ring, cubePull_C_mul, hsqn_term1 p a b e f h,
    mul_assoc]

private theorem hsqn_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

private theorem hsqn_C_mul_homFace_inv {l : K} (hl : l ≠ 0) (j : Fin 9) :
    C l * homFace l⁻¹ j = C l * X (sqU j) * X 7 + X (sqV j) * X (sqW j) := by
  rw [hsqn_homFace_uvw, show C l * (X (sqU j) * X 7 + C l⁻¹ * X (sqV j) * X (sqW j)) =
      C l * X (sqU j) * X 7 + (C l * C l⁻¹) * X (sqV j) * X (sqW j) by ring, ← C_mul,
    mul_inv_cancel₀ hl, C_1, one_mul]

private theorem hsqn_face_partner : ∀ i : Fin 9, sqFace (sqPartner i) = sqFace i := by decide

private theorem hsqn_pair_partner : ∀ i : Fin 9, pairSlot (sqPartner i) = pairSlot i := by
  decide

private theorem hsqn_oddA_partner : ∀ i : Fin 9, oddA (sqPartner i) = oddA i := by decide

private theorem hsqn_oddB_partner : ∀ i : Fin 9, oddB (sqPartner i) = oddB i := by decide

private theorem hsqn_swap_zero : ∀ i : Fin 9, Equiv.swap (oddA i) (oddB i) 0 = 0 := by decide

private theorem hsqn_swap_pair :
    ∀ i : Fin 9, Equiv.swap (oddA i) (oddB i) (pairSlot i) = pairSlot i := by decide

private theorem hsqn_swap_face :
    ∀ i : Fin 9, ∀ s : Fin 8, Equiv.swap (oddA i) (oddB i) s ∈ sqFace i ↔ s ∈ sqFace i := by
  decide

/-- The content of the kind with zero even-pair and odd-pair entries, explicitly. -/
private theorem hsqn_quadPoly_four {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (he : q 0 (pairSlot i) = 0)
    (ho : q (oddA i) (oddB i) = 0) :
    quadPoly q = C (q 0 (oddA i)) * (X 0 * X (oddA i)) + C (q 0 (oddB i)) * (X 0 * X (oddB i)) +
      C (q (oddA i) (pairSlot i)) * (X (oddA i) * X (pairSlot i)) +
      C (q (oddB i) (pairSlot i)) * (X (oddB i) * X (pairSlot i)) := by
  have hz : ∀ s t, ¬ (s ∉ sqFace i ∧ t ∉ sqFace i) → q s t = 0 := fun s t h ↦ by
    by_contra h'; exact h (hU s t h')
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pairSlot, oddA, oddB, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at he ho hz ⊢ <;>
    simp (disch := decide) only [quadPoly, Fin.sum_univ_eight, Fin.reduceLT, ↓reduceIte, hz, he,
      ho, map_zero, zero_mul, add_zero, zero_add, Fin.isValue]

/-- The partner content, explicitly: `swapQ` exchanges the two odd slots. -/
private theorem hsqn_quadPoly_swap {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (he : q 0 (pairSlot i) = 0)
    (ho : q (oddA i) (oddB i) = 0) :
    quadPoly (swapQ i q) =
      C (q 0 (oddB i)) * (X 0 * X (oddA i)) + C (q 0 (oddA i)) * (X 0 * X (oddB i)) +
      C (q (oddB i) (pairSlot i)) * (X (oddA i) * X (pairSlot i)) +
      C (q (oddA i) (pairSlot i)) * (X (oddB i) * X (pairSlot i)) := by
  have hU' : ∀ s t, swapQ i q s t ≠ 0 →
      s ∉ sqFace (sqPartner i) ∧ t ∉ sqFace (sqPartner i) := fun s t h ↦ by
    obtain ⟨h1, h2⟩ := hU _ _ h
    rw [hsqn_face_partner]
    exact ⟨fun hs ↦ h1 ((hsqn_swap_face i s).2 hs), fun ht ↦ h2 ((hsqn_swap_face i t).2 ht)⟩
  have he' : swapQ i q 0 (pairSlot (sqPartner i)) = 0 := by
    rw [hsqn_pair_partner, swapQ, hsqn_swap_zero, hsqn_swap_pair, he]
  have ho' : swapQ i q (oddA (sqPartner i)) (oddB (sqPartner i)) = 0 := by
    rw [hsqn_oddA_partner, hsqn_oddB_partner, swapQ, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hsym, ho]
  rw [hsqn_quadPoly_four hU' he' ho', hsqn_oddA_partner, hsqn_oddB_partner, hsqn_pair_partner]
  simp only [swapQ, hsqn_swap_zero, hsqn_swap_pair, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- **Balanced odd inversion of a face pairing** (any field; `i` mixed, i.e.
`i ∈ {1, 2, 4, 5, 7, 8}` — stated by membership since `sqSign i = -1` is vacuous in
characteristic `2`; `l ≠ 0`; `q` with support off the face, zero even-pair entry `q 0 m_i` and
zero odd-pair entry `q a_i b_i`): `cubePull (sqQuad l i q) (oddInv c) =
c² l · sqQuad l⁻¹ (sqPartner i) (swapQ i q)`. Project-local (Q18). -/
theorem cubePull_sqQuad_oddInv {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hl : l ≠ 0)
    (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (he : q 0 (pairSlot i) = 0)
    (ho : q (oddA i) (oddB i) = 0) (c : K) :
    cubePull (sqQuad l i q) (oddInv c) =
      C (c ^ 2 * l) * sqQuad l⁻¹ (sqPartner i) (swapQ i q) := by
  rw [sqQuad, sqQuad, hsqn_quadPoly_four hU he ho, hsqn_quadPoly_swap hsym hU he ho, map_mul,
    mul_assoc (C _), ← mul_assoc (C l), hsqn_C_mul_homFace_inv hl, hsqn_homFace_uvw]
  simp only [add_mul, mul_add, hsqn_cubePull_add]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [sqU, sqV, sqW, oddA, oddB, pairSlot, sqPartner, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;>
    simp (disch := decide) only [hsqn_term1, hsqn_term2] <;>
    simp only [Fin.prod_univ_eight, oddInv, parMu, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
      map_zero, map_one, zero_mul, one_mul, zero_add, add_zero, map_pow] <;>
    ring

end Balanced

/-! ## Project-local Mathlib supplement — the declared lower bound on the stratum -/

section Chain

private theorem hsqn_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hsqn_step_C {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {t : K} (ht : t ≠ 0) :
    U0DeclEquiv (evalP P) (evalP (C t * P)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP (hsqn_polyMA_C_mul hP t),
    Or.inl ⟨t, ht, by funext f; simp only [evalP, eval_mul, eval_C]⟩⟩

/-- A sign-homogeneous function has a nonzero sign factor. -/
private theorem hsqn_signHom_ne {Q : (Fin 8 → K) → K} (h : SignHom Q) :
    ∃ ε : K, ε ≠ 0 ∧ ∀ f, Q (fun j ↦ -f j) = ε * Q f := by
  obtain ⟨ε, hε⟩ := h
  by_cases h0 : ε = 0
  · refine ⟨1, one_ne_zero, fun f ↦ ?_⟩
    have h1 : ∀ g, Q g = 0 := fun g ↦ by
      have := hε (fun j ↦ -g j)
      simp only [neg_neg, h0, zero_mul] at this
      exact this
    rw [h1, h1, mul_zero]
  · exact ⟨ε, h0, hε⟩

/-- **Odd inversion is declared on the stratum** (characteristic zero, `SqQData l i q`,
`SqNadm l i q`, `t ≠ 0`, `cubePull (sqQuad l i q) (oddInv t²) = κ · R'` with `R'` multi-affine
and `κ ≠ 0`, and explicit Möbius pole witnesses at `(t, 1)` for both sides):
`sqQuad l i q ~ R'` under `U0DeclEquiv`. Chain: common pull by `(t, 1, 1, -1/t)`, checkerboard
twist (sign-homogeneous on the stratum), common pull back, scalar. Project-local (Q18); a lower
bound on the stratum only; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_of_oddInv_pull [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    {t κ : K} {R' : MvPolynomial (Fin 8) K} (hd : SqQData l i q) (hn : SqNadm l i q)
    (ht : t ≠ 0) (hR' : PolyMA R') (hκ : κ ≠ 0)
    (hpull : cubePull (sqQuad l i q) (oddInv (t ^ 2)) = C κ * R')
    (hw : ∃ v, MobiusPoleWitness (evalP (sqQuad l i q)) t 1 v)
    (hw' : ∃ v, MobiusPoleWitness (evalP R') t 1 v) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP R') := by
  have hR : PolyMA (sqQuad l i q) := polyMA_sqQuad l i hd.2.2.2.1
  have hg : gdet ((t, 1, 1, -1 / t) : K × K × K × K) ≠ 0 := by
    simp only [gdet]
    field_simp
    norm_num
  have hxy : t * (-1 / t) + 1 * 1 = 0 := by field_simp; ring
  -- Step 1: R → H
  have h1 := u0DeclStep_cubePull_const hR (g := (t, 1, 1, -1 / t)) hg hw
  -- Step 2: H → twist H
  obtain ⟨ε, hε, hεH⟩ := hsqn_signHom_ne (signHom_pull_sqQuad_of_nadm hd hg hxy hn)
  have hH : PolyMA (cubePull (sqQuad l i q) (fun _ ↦ (t, 1, 1, -1 / t))) := polyMA_cubePull _ _
  have h2 : U0DeclStep (evalP (cubePull (sqQuad l i q) (fun _ ↦ (t, 1, 1, -1 / t))))
      (twist checkerboard (evalP (cubePull (sqQuad l i q) (fun _ ↦ (t, 1, 1, -1 / t))))) := by
    refine ⟨multiAffine_evalP hH, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, ε, hε, hεH⟩))⟩
    rw [twist_evalP_eq_evalP_cubePull hH]
    exact multiAffine_evalP (polyMA_cubePull _ _)
  have htw : twist checkerboard (evalP (cubePull (sqQuad l i q) (fun _ ↦ (t, 1, 1, -1 / t)))) =
      evalP (C ((1 / t) ^ 4 * κ) * cubePull R' (fun _ ↦ (t, 1, 1, -1 / t))) := by
    rw [twist_evalP_eq_evalP_cubePull hH]
    change evalP (cubePull _ checkerMu) = _
    rw [cubePull_checkerMu_const hR ht one_ne_zero hxy, div_one, hpull, cubePull_C_mul,
      ← mul_assoc, ← C_mul]
  rw [htw] at h2
  -- Step 3: R' → cubePull R' g, and the scalar step
  have h3 := u0DeclStep_cubePull_const hR' (g := (t, 1, 1, -1 / t)) hg hw'
  have h4 := hsqn_step_C (polyMA_cubePull R' (fun _ ↦ (t, 1, 1, -1 / t)))
    (mul_ne_zero (pow_ne_zero 4 (one_div_ne_zero ht)) hκ)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h2)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h3) h4)))

/-- **A common pole-free Möbius parameter** (`K` infinite): eight-slope regular packets `v` for
`Q` and `w` for `Q'` admit one `t ≠ 0` with pole witnesses at `(t, 1)` for both. Project-local
(Q18). -/
theorem exists_common_witness [Infinite K] {Q Q' : (Fin 8 → K) → K} {v w : Initial K}
    (hv : v.EightSlopeRegular Q) (hw : w.EightSlopeRegular Q') :
    ∃ t : K, t ≠ 0 ∧ MobiusPoleWitness Q t 1 v ∧ MobiusPoleWitness Q' t 1 w := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((0 :: (v.poleValues Q ++ w.poleValues Q')).toFinset)
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append, not_or] at ht
  obtain ⟨h0, hv', hw'⟩ := ht
  refine ⟨t, h0, ⟨hv, fun x hx ↦ ?_⟩, ⟨hw, fun x hx ↦ ?_⟩⟩
  · rw [one_mul, sub_ne_zero]; rintro rfl; exact hv' hx
  · rw [one_mul, sub_ne_zero]; rintro rfl; exact hw' hx

private theorem hsqn_oddA_mem : ∀ i : Fin 9, oddA i ∈ (sqFace i)ᶜ := by decide

private theorem hsqn_oddB_mem : ∀ i : Fin 9, oddB i ∈ (sqFace i)ᶜ := by decide

private theorem hsqn_oddA_ne : ∀ i : Fin 9, oddA i ≠ oddB i := by decide

private theorem hsqn_sdiff_odd :
    ∀ i : Fin 9, (sqFace i)ᶜ \ {oddA i, oddB i} = {0, pairSlot i} := by decide

/-- On the stratum, a zero even-pair entry forces a zero odd-pair entry. -/
private theorem hsqn_odd_zero {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hn : SqNadm l i q) (he : q 0 (pairSlot i) = 0) : q (oddA i) (oddB i) = 0 := by
  obtain ⟨-, hsym, -, hU, -⟩ := hd
  have hc : compData i q (oddA i) (oddB i) = 0 := by
    rw [compData_of_pair hsym (hsqn_oddA_mem i) (hsqn_oddB_mem i) (hsqn_oddA_ne i)
      (hsqn_sdiff_odd i), he]
  have hA := antiQuadOn_eq_quadPoly_compData hsym hU
  have h2 := hn.2
  rw [hA] at h2
  have hc1 := coeff_quadPoly (compData_symm i q) (hsqn_oddA_ne i)
  have hc2 := coeff_quadPoly hsym (hsqn_oddA_ne i)
  rcases h2 with h | h
  · have : (quadPoly (compData i q)).coeff (Multiaffine.squarefreeExponent {oddA i, oddB i}) =
        (quadPoly q).coeff (Multiaffine.squarefreeExponent {oddA i, oddB i}) := by rw [h]
    rw [hc1, hc2, hc] at this
    exact this.symm
  · have : (quadPoly (compData i q)).coeff (Multiaffine.squarefreeExponent {oddA i, oddB i}) =
        (-quadPoly q).coeff (Multiaffine.squarefreeExponent {oddA i, oddB i}) := by rw [h]
    rw [coeff_neg, hc1, hc2, hc] at this
    exact neg_eq_zero.mp this.symm

/-- The partner datum is supported off the (common) face. -/
private theorem hsqn_swap_supp {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    ∀ s t, swapQ i q s t ≠ 0 → s ∉ sqFace (sqPartner i) ∧ t ∉ sqFace (sqPartner i) :=
  fun s t h ↦ by
    obtain ⟨h1, h2⟩ := hU _ _ h
    rw [hsqn_face_partner]
    exact ⟨fun hs ↦ h1 ((hsqn_swap_face i s).2 hs), fun ht ↦ h2 ((hsqn_swap_face i t).2 ht)⟩

/-- **Mixed pairings with zero even-pair content merge with their partner** (characteristic zero,
`SqQData l i q`, `i ∈ {1, 2, 4, 5, 7, 8}`, `SqNadm l i q`, `q 0 m_i = 0`, explicit pole witnesses
at `(0, 1)` for both data): `sqQuad l i q ~ sqQuad l (sqPartner i) (swapQ i q)` under
`U0DeclEquiv`. A LOWER bound on the stratum only (the matching upper bound is
`sqqOrbitInv_or_partner_of_u0DeclEquiv`). Project-local (Q18);
not a classification of reducible forms, not O2-complete, not BHCC. -/
theorem u0DeclEquiv_sqQuad_partner [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) (hn : SqNadm l i q)
    (he : q 0 (pairSlot i) = 0)
    (hw : ∃ v, MobiusPoleWitness (evalP (sqQuad l i q)) 0 1 v)
    (hw' : ∃ v, MobiusPoleWitness (evalP (sqQuad l (sqPartner i) (swapQ i q))) 0 1 v) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l (sqPartner i) (swapQ i q))) := by
  have : Infinite K := CharZero.infinite K
  have ho := hsqn_odd_zero hd hn he
  obtain ⟨hl, hsym, -, hU, -⟩ := id hd
  have hinv : l⁻¹ = l := by
    rcases hn.1 with rfl | rfl
    · exact inv_one
    · rw [inv_neg, inv_one]
  obtain ⟨v, hv, -⟩ := hw
  obtain ⟨w, hw2, -⟩ := hw'
  obtain ⟨t, ht, hwt, hwt'⟩ := exists_common_witness hv hw2
  have hpull := cubePull_sqQuad_oddInv hl hi hsym hU he ho (t ^ 2)
  rw [hinv] at hpull
  exact u0DeclEquiv_of_oddInv_pull hd hn ht
    (polyMA_sqQuad l (sqPartner i) (hsqn_swap_supp hU))
    (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 ht)) hl) hpull ⟨v, hwt⟩ ⟨w, hwt'⟩

end Chain

/-! ## Project-local Mathlib supplement — the upper bound for mixed pairings with zero
even-pair content -/

section Upper

private theorem hsqn_rho_swap : ∀ i : Fin 9, ∀ s : Fin 8,
    Symmetry.gen 2 (Equiv.swap (oddA (sqPerm i)) (oddB (sqPerm i)) s) =
      Equiv.swap (oddA i) (oddB i) (Symmetry.gen 2 s) := by
  decide

private theorem hsqn_partner_perm : ∀ i : Fin 9, sqPartner (sqPerm i) = sqPerm (sqPartner i) := by
  decide

private theorem hsqn_perm_mem : ∀ i : Fin 9, i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) →
    sqPerm i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) := by
  decide

private theorem hsqn_partner_mem : ∀ i : Fin 9, i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) →
    sqPartner i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) := by
  decide

private theorem hsqn_rho_zero : Symmetry.gen 2 (0 : Fin 8) = 0 := by decide

private theorem hsqn_rho_pair : ∀ i : Fin 9, Symmetry.gen 2 (pairSlot (sqPerm i)) = pairSlot i := by
  decide

private theorem hsqn_chi_ite (s : Fin 8) :
    (checkerboard s : K) = if s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then -1 else 1 := by
  fin_cases s <;> simp [checkerboard]

private theorem hsqn_swap_odd : ∀ i : Fin 9, ∀ s : Fin 8,
    (Equiv.swap (oddA i) (oddB i) s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) ↔
      s ∈ ({1, 2, 3, 7} : Finset (Fin 8))) := by
  decide

private theorem hsqn_chi_swap (i : Fin 9) (s : Fin 8) :
    (checkerboard (Equiv.swap (oddA i) (oddB i) s) : K) = checkerboard s := by
  rw [hsqn_chi_ite, hsqn_chi_ite, if_congr (hsqn_swap_odd i s) rfl rfl]

/-- **The partner pairing is an involution**. Project-local (Q18). -/
theorem sqPartner_sqPartner (i : Fin 9) : sqPartner (sqPartner i) = i := by
  revert i; decide

omit [Field K] in
/-- **The odd swap is an involution across the partner**. Project-local (Q18). -/
theorem swapQ_swapQ (i : Fin 9) (q : Fin 8 → Fin 8 → K) :
    swapQ (sqPartner i) (swapQ i q) = q := by
  funext s t
  simp only [swapQ, hsqn_oddA_partner, hsqn_oddB_partner, Equiv.swap_apply_self]

/-- **The partner datum is a datum of the kind**. Project-local (Q18). -/
theorem sqQData_swapQ {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q) :
    SqQData l (sqPartner i) (swapQ i q) := by
  obtain ⟨hl, hsym, hdiag, hU, s, t, hst⟩ := hd
  refine ⟨hl, fun a b ↦ hsym _ _, fun a ↦ hdiag _, hsqn_swap_supp hU,
    Equiv.swap (oddA i) (oddB i) s, Equiv.swap (oddA i) (oddB i) t, ?_⟩
  simpa only [swapQ, Equiv.swap_apply_self] using hst

/-- **The partner map on orbits**: `SQQOrbit l i q l₂ i₂ b` gives
`SQQOrbit l (sqPartner i) (swapQ i q) l₂ (sqPartner i₂) (swapQ i₂ b)`. Any field. Project-local
(Q18). -/
theorem sqqOrbit_partner {l l₂ : K} {i i₂ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l₂ i₂ b) :
    SQQOrbit l (sqPartner i) (swapQ i q) l₂ (sqPartner i₂) (swapQ i₂ b) := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, r, hr, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨hl, r, hr, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    funext s u
    simp only [swapQ, hsqn_chi_swap]
  · refine ⟨hl, r, hr, Or.inr (Or.inr (Or.inl ⟨hsqn_partner_perm i, ?_⟩))⟩
    funext s u
    simp only [swapQ, hsqn_rho_swap]
  · refine ⟨hl, r, hr, Or.inr (Or.inr (Or.inr ⟨hsqn_partner_perm i, ?_⟩))⟩
    funext s u
    simp only [swapQ, hsqn_rho_swap, hsqn_chi_swap]

/-- **The row is preserved along orbits**: for `i` mixed and zero even-pair content, every
orbit datum `(i₂, b)` is again mixed with zero even-pair content. Project-local (Q18). -/
theorem sqqOrbit_row {l l₂ : K} {i i₂ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l₂ i₂ b) (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)))
    (he : q 0 (pairSlot i) = 0) :
    i₂ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ b 0 (pairSlot i₂) = 0 := by
  obtain ⟨-, r, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hi, by simp only [he, mul_zero]⟩
  · exact ⟨hi, by simp only [he, mul_zero]⟩
  · exact ⟨hsqn_perm_mem i hi, by simp only [hsqn_rho_zero, hsqn_rho_pair, he, mul_zero]⟩
  · exact ⟨hsqn_perm_mem i hi, by simp only [hsqn_rho_zero, hsqn_rho_pair, he, mul_zero]⟩

/-- **The partner family**: members of the orbit family of `(l, i, q)` or of its partner
`(l, sqPartner i, swapQ i q)`. Project-local (Q18). -/
def partnerFamily (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) (R : MvPolynomial (Fin 8) K) :
    Prop :=
  sqqFamily l i q R ∨ sqqFamily l (sqPartner i) (swapQ i q) R

/-! ### Low-degree coefficients of an anti-diagonal common pull -/

private theorem hsqn_u7 (i : Fin 9) : sqU i ≠ 7 := by revert i; decide

private theorem hsqn_vw (i : Fin 9) : sqV i ≠ sqW i := by revert i; decide

private theorem hsqn_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem hsqn_homFace_monomial (l : K) (i : Fin 9) :
    homFace l i = monomial (Multiaffine.squarefreeExponent {sqU i, 7}) 1 +
      monomial (Multiaffine.squarefreeExponent {sqV i, sqW i}) l := by
  rw [hsqn_homFace_uvw, ← Multiaffine.prod_X_eq_monomial, prod_pair (hsqn_u7 i), mul_assoc,
    ← prod_pair (hsqn_vw i), Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hsqn_coeff_homFace (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    (homFace l i).coeff (Multiaffine.squarefreeExponent S) =
      (if ({sqU i, 7} : Finset (Fin 8)) = S then 1 else 0) +
        (if ({sqV i, sqW i} : Finset (Fin 8)) = S then l else 0) := by
  rw [hsqn_homFace_monomial, hsqn_coeff_add, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hsqn_coeff_prod_affine (T W : Finset (Fin 8)) (p r : Fin 8 → K) :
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

private theorem hsqn_prod_split {V S : Finset (Fin 8)} (hS : S ⊆ V)
    (f g : Fin 8 → MvPolynomial (Fin 8) K) :
    (∏ k ∈ S, f k) * ∏ k ∈ V \ S, g k = ∏ k ∈ V, if k ∈ S then f k else g k := by
  rw [← prod_sdiff hS, mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_sdiff.mp hk).2]
  · exact prod_congr rfl fun k hk ↦ by simp [hk]

private theorem hsqn_sub1 (i : Fin 9) : ({sqU i, 7} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide

private theorem hsqn_sub2 (i : Fin 9) : ({sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide

/-- Squarefree coefficients of the face pullback of a face pairing. -/
private theorem hsqn_coeff_facePull_homFace (l : K) (i : Fin 9) (α β γ δ : K)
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
    rw [mul_assoc, coeff_C_mul, hsqn_prod_split (mem_powerset.mp hS)]
    have e : ∀ k, (if k ∈ S then C α * X k + C β else C γ * X k + C δ :
        MvPolynomial (Fin 8) K) =
          C (if k ∈ S then α else γ) * X k + C (if k ∈ S then β else δ) := fun k ↦ by
      split_ifs <;> rfl
    simp only [e]
    rw [hsqn_coeff_prod_affine, ite_eq_left_of_eq_true _ _ (eq_true hW)]
  rw [facePull, coeff_sum, sum_congr rfl key]
  simp only [hsqn_coeff_homFace, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
  rw [sum_ite_eq, sum_ite_eq]
  simp only [mem_powerset, hsqn_sub1 i, hsqn_sub2 i, ↓reduceIte]

private theorem hsqn_distinct (i : Fin 9) :
    sqU i ≠ 7 ∧ sqU i ≠ sqV i ∧ sqU i ≠ sqW i ∧ (7 : Fin 8) ≠ sqV i ∧ (7 : Fin 8) ≠ sqW i ∧
      sqV i ≠ sqW i := by
  revert i; decide

private theorem hsqn_subU (i : Fin 9) : ({sqU i} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide

private theorem hsqn_sdiff0 (i : Fin 9) :
    sqFace i \ ∅ = ({sqU i, 7, sqV i, sqW i} : Finset (Fin 8)) := by
  revert i; decide

private theorem hsqn_sdiffU (i : Fin 9) :
    sqFace i \ {sqU i} = ({7, sqV i, sqW i} : Finset (Fin 8)) := by
  revert i; decide

/-- The two lowest coefficients of the kernel pull. -/
private theorem hsqn_kernel_low (l : K) (i : Fin 9) (α β γ δ : K) :
    (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
        (Multiaffine.squarefreeExponent ∅) = (1 + l) * β ^ 2 * δ ^ 2 ∧
    (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
        (Multiaffine.squarefreeExponent {sqU i}) = β * δ * (α * δ + l * (β * γ)) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hsqn_distinct i
  refine ⟨?_, ?_⟩
  · rw [hsqn_coeff_facePull_homFace l i α β γ δ (empty_subset _), hsqn_sdiff0]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring
  · rw [hsqn_coeff_facePull_homFace l i α β γ δ (hsqn_subU i), hsqn_sdiffU]
    simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]
    ring

private theorem hsqn_pair_ite (G : Fin 8 → Fin 8 → K)
    (hG : ∀ s t, G s t = G t s) {s t : Fin 8} (hst : s ≠ t) :
    (if s < t then G s t else 0) + (if t < s then G t s else 0) = G s t := by
  rcases lt_or_gt_of_ne hst with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le, hG s t]

/-- An ordered pair sum over a four-element support is the sum over its six pairs. -/
private theorem hsqn_six {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (G : Fin 8 → Fin 8 → K)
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
  linear_combination hsqn_pair_ite G hG hab + hsqn_pair_ite G hG hac + hsqn_pair_ite G hG had +
    hsqn_pair_ite G hG hbc + hsqn_pair_ite G hG hbd + hsqn_pair_ite G hG hcd

open IntegrableSystems.CubeType.HomRedQuadPull (quadE quadW coeff_facePull_quadPoly) in
private theorem hsqn_quadE_six {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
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
  hsqn_six hab hac had hbc hbd hcd (fun s t ↦ q s t * quadW α β γ δ W s * quadW α β γ δ W t)
    (fun s t ↦ by simp only [hsym s t]; ring)
    (fun s t h ↦ hU s t fun hq ↦ h (by simp [hq]))

/-- The four slots off a face, explicitly. -/
private theorem hsqn_four (i : Fin 9) : ∃ a b c d : Fin 8, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
    b ≠ d ∧ c ≠ d ∧ (sqFace i)ᶜ = {a, b, c, d} := by
  fin_cases i
  all_goals first
    | exact ⟨0, 2, 3, 6, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩
    | exact ⟨0, 1, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩
    | exact ⟨0, 1, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩

/-- Eight sign patterns of a quadratic form on four slots determine it (characteristic zero). -/
private theorem hsqn_eight [CharZero K] {p1 p2 p3 p4 p5 p6 : K}
    (h0 : p1 + p2 + p3 + p4 + p5 + p6 = 0)
    (ha : -p1 - p2 - p3 + p4 + p5 + p6 = 0)
    (hb : -p1 + p2 + p3 - p4 - p5 + p6 = 0)
    (hc : p1 - p2 + p3 - p4 + p5 - p6 = 0)
    (hd : p1 + p2 - p3 + p4 - p5 - p6 = 0)
    (hab : p1 - p2 - p3 - p4 - p5 + p6 = 0)
    (hac : -p1 + p2 - p3 - p4 + p5 - p6 = 0)
    (had : -p1 - p2 + p3 + p4 - p5 - p6 = 0) :
    p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 := by
  have h8 : (8 : K) ≠ 0 := by norm_num
  have e1 : (8 : K) * p1 = 0 := by
    linear_combination h0 - ha - hb + hc + hd + hab - hac - had
  have e2 : (8 : K) * p2 = 0 := by
    linear_combination h0 - ha + hb - hc + hd - hab + hac - had
  have e3 : (8 : K) * p3 = 0 := by
    linear_combination h0 - ha + hb + hc - hd - hab - hac + had
  have e4 : (8 : K) * p4 = 0 := by
    linear_combination h0 + ha - hb - hc + hd - hab - hac + had
  have e5 : (8 : K) * p5 = 0 := by
    linear_combination h0 + ha - hb + hc - hd - hab + hac - had
  have e6 : (8 : K) * p6 = 0 := by
    linear_combination h0 + ha + hb - hc - hd + hab - hac - had
  exact ⟨(mul_eq_zero.mp e1).resolve_left h8, (mul_eq_zero.mp e2).resolve_left h8,
    (mul_eq_zero.mp e3).resolve_left h8, (mul_eq_zero.mp e4).resolve_left h8,
    (mul_eq_zero.mp e5).resolve_left h8, (mul_eq_zero.mp e6).resolve_left h8⟩

private theorem hsqn_cancel {m F E : K} (hm : m ≠ 0) (hE : E = 0) (h : E = m ^ 2 * F) : F = 0 :=
  (mul_eq_zero.mp (h ▸ hE)).resolve_left (pow_ne_zero 2 hm)

open IntegrableSystems.CubeType.HomRedQuadPull (quadE quadW coeff_facePull_quadPoly)

/-- The content pull has a nonzero coefficient in degree `≤ 2` (anti-diagonal `g`). -/
private theorem hsqn_content_low [CharZero K] {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (hq : ∃ s t, q s t ≠ 0)
    {α β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hm : β * γ ≠ 0) (hxy : α * δ + β * γ = 0) :
    ∃ W ⊆ (sqFace i)ᶜ, W.card ≤ 2 ∧
      (facePull (sqFace i)ᶜ (fun _ ↦ (α, β, γ, δ)) (quadPoly q)).coeff
        (Multiaffine.squarefreeExponent W) ≠ 0 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hUe⟩ := hsqn_four i
  have hU' : ∀ s t, q s t ≠ 0 → s ∈ (sqFace i)ᶜ ∧ t ∈ (sqFace i)ᶜ := fun s t h ↦ by
    simpa only [mem_compl] using hU s t h
  have hU4 : ∀ s t, q s t ≠ 0 → s ∈ ({a, b, c, d} : Finset (Fin 8)) ∧
      t ∈ ({a, b, c, d} : Finset (Fin 8)) := by
    rw [← hUe]; exact hU'
  have hx : α * δ = -(β * γ) := by linear_combination hxy
  by_contra hcon
  push Not at hcon
  have key : ∀ W ⊆ ({a, b, c, d} : Finset (Fin 8)), W.card ≤ 2 → quadE q α β γ δ W = 0 := by
    intro W hW hc
    have hW' : W ⊆ (sqFace i)ᶜ := hUe ▸ hW
    have h1 := coeff_facePull_quadPoly hU' α β γ δ hW'
    rw [hcon W hW' hc, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ hδ))
  have hE := hsqn_quadE_six hab hac had hbc hbd hcd hsym hU4 α β γ δ
  have s1 : ∀ x ∈ ({a, b, c, d} : Finset (Fin 8)), ({x} : Finset (Fin 8)) ⊆ {a, b, c, d} :=
    fun x hx ↦ singleton_subset_iff.mpr hx
  have c1 : ∀ x : Fin 8, ({x} : Finset (Fin 8)).card ≤ 2 := fun x ↦ by simp
  have c2 : ∀ x y : Fin 8, ({x, y} : Finset (Fin 8)).card ≤ 2 := fun x y ↦
    (card_insert_le _ _).trans (by simp)
  have e0 := key ∅ (empty_subset _) (by simp)
  have ea := key {a} (s1 a (by simp)) (c1 a)
  have eb := key {b} (s1 b (by simp)) (c1 b)
  have ec := key {c} (s1 c (by simp)) (c1 c)
  have ed := key {d} (s1 d (by simp)) (c1 d)
  have eab := key {a, b} (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
    (c2 a b)
  have eac := key {a, c} (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
    (c2 a c)
  have ead := key {a, d} (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
    (c2 a d)
  rw [hE] at e0 ea eb ec ed eab eac ead
  simp only [quadW, notMem_empty, mem_insert, mem_singleton, hab, hac, had, hbc, hbd, hcd,
    hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, or_false, or_true,
    ↓reduceIte, hx] at e0 ea eb ec ed eab eac ead
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hsqn_eight (p1 := q a b) (p2 := q a c) (p3 := q a d)
    (p4 := q b c) (p5 := q b d) (p6 := q c d)
    (hsqn_cancel hm e0 (by ring)) (hsqn_cancel hm ea (by ring)) (hsqn_cancel hm eb (by ring))
    (hsqn_cancel hm ec (by ring)) (hsqn_cancel hm ed (by ring)) (hsqn_cancel hm eab (by ring))
    (hsqn_cancel hm eac (by ring)) (hsqn_cancel hm ead (by ring))
  obtain ⟨s, t, hst⟩ := hq
  obtain ⟨hs, ht⟩ := hU4 s t hst
  simp only [mem_insert, mem_singleton] at hs ht
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
  all_goals first
    | exact hst (hdiag _)
    | exact hst ‹_›
    | exact hst ((hsym _ _).trans ‹_›)

private theorem hsqn_degree_sqf (U : Finset (Fin 8)) :
    Finsupp.degree (Multiaffine.squarefreeExponent U) = U.card := by
  rw [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [Multiaffine.squarefreeExponent_apply, hi]

private theorem hsqn_isHomogeneous_sqQuad (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) :
    (sqQuad l i q).IsHomogeneous 4 := by
  have hF : (homFace l i).IsHomogeneous 2 := by
    rw [hsqn_homFace_uvw]
    exact ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
      ((((isHomogeneous_C _ l).mul (isHomogeneous_X K _)).mul (isHomogeneous_X K _)))
  have hQ : (quadPoly q).IsHomogeneous 2 := by
    refine IsHomogeneous.sum _ _ _ fun s _ ↦ IsHomogeneous.sum _ _ _ fun t _ ↦ ?_
    split_ifs
    · exact ((isHomogeneous_X K s).mul (isHomogeneous_X K t)).C_mul _
    · exact isHomogeneous_zero _ _ _
  exact hF.mul hQ

/-- **An anti-diagonal common pull has low-degree terms** (characteristic zero, `SqQData l i q`,
`gdet g ≠ 0`, `αδ + βγ = 0`): some squarefree coefficient of degree `≤ 3` of
`cubePull (sqQuad l i q) g` is nonzero. Project-local (Q18). -/
theorem exists_coeff_cubePull_sqQuad_low [CharZero K] {l : K} {i : Fin 9}
    {q : Fin 8 → Fin 8 → K} {α β γ δ : K} (hd : SqQData l i q) (hg : gdet (α, β, γ, δ) ≠ 0)
    (hxy : α * δ + β * γ = 0) :
    ∃ W : Finset (Fin 8), W.card ≤ 3 ∧
      (cubePull (sqQuad l i q) (fun _ ↦ (α, β, γ, δ))).coeff
        (Multiaffine.squarefreeExponent W) ≠ 0 := by
  obtain ⟨hl, hsym, hdiag, hU, hq⟩ := hd
  simp only [gdet] at hg
  have hy : β * γ ≠ 0 := fun h ↦ hg (by linear_combination hxy - 2 * h)
  have hx : α * δ ≠ 0 := fun h ↦ hg (by linear_combination 2 * h - hxy)
  have hβ : β ≠ 0 := left_ne_zero_of_mul hy
  have hγ : γ ≠ 0 := right_ne_zero_of_mul hy
  have hδ : δ ≠ 0 := right_ne_zero_of_mul hx
  -- the kernel factor
  obtain ⟨W1, hW1, hc1, hA⟩ : ∃ W ⊆ sqFace i, W.card ≤ 1 ∧
      (facePull (sqFace i) (fun _ ↦ (α, β, γ, δ)) (homFace l i)).coeff
        (Multiaffine.squarefreeExponent W) ≠ 0 := by
    obtain ⟨k0, k1⟩ := hsqn_kernel_low l i α β γ δ
    by_cases h1 : 1 + l = 0
    · refine ⟨{sqU i}, hsqn_subU i, by simp, ?_⟩
      rw [k1]
      have hl' : l = -1 := by linear_combination h1
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have e : β * δ * (α * δ + l * (β * γ)) = -(2 * (β * δ * (β * γ))) := by
        rw [hl']; linear_combination β * δ * hxy
      rw [e, neg_ne_zero]
      exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero hβ hδ) hy)
    · refine ⟨∅, empty_subset _, by simp, ?_⟩
      rw [k0]
      exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero 2 hβ)) (pow_ne_zero 2 hδ)
  -- the content factor
  obtain ⟨W2, hW2, hc2, hB⟩ := hsqn_content_low hsym hdiag hU hq hγ hδ hy hxy
  refine ⟨W1 ∪ W2, (card_union_le _ _).trans (by omega), ?_⟩
  have e1 : (W1 ∪ W2) ∩ sqFace i = W1 := by
    ext k
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hk | hk, hf⟩
      · exact hk
      · exact absurd hf (mem_compl.mp (hW2 hk))
    · intro hk; exact ⟨Or.inl hk, hW1 hk⟩
  have e2 : (W1 ∪ W2) ∩ (sqFace i)ᶜ = W2 := by
    ext k
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hk | hk, hf⟩
      · exact absurd (hW1 hk) (mem_compl.mp hf)
      · exact hk
    · intro hk; exact ⟨Or.inr hk, hW2 hk⟩
  rw [cubePull_sqQuad_facePull l i hU, HomRedFactor.coeff_mul_of_disjoint
    (polyMA_facePull _ _ _) (polyMA_facePull _ _ _) (HomRedFactor.vars_facePull_subset _ _ _)
    (HomRedFactor.vars_facePull_subset _ _ _) disjoint_compl_right, union_compl]
  simp only [subset_univ, ↓reduceIte, e1, e2]
  exact mul_ne_zero hA hB

/-- **No anti-diagonal common pull is a member** (characteristic zero): for `SqQData l i q`,
`gdet g ≠ 0`, `αδ + βγ = 0` and `κ ≠ 0`, `κ · cubePull (sqQuad l i q) g` is not of the form
`sqQuad l' i' q'` with `SqQData l' i' q'` (members are homogeneous of degree 4). Project-local
(Q18). -/
theorem C_mul_cubePull_sqQuad_ne [CharZero K] {l l' κ : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} {α β γ δ : K} (hd : SqQData l i q)
    (hg : gdet (α, β, γ, δ) ≠ 0) (hxy : α * δ + β * γ = 0) (hκ : κ ≠ 0)
    (hd' : SqQData l' i' q') :
    C κ * cubePull (sqQuad l i q) (fun _ ↦ (α, β, γ, δ)) ≠ sqQuad l' i' q' := by
  intro h
  obtain ⟨W, hW, hc⟩ := exists_coeff_cubePull_sqQuad_low hd hg hxy
  have e := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent W)) h
  simp only [coeff_C_mul] at e
  rw [(hsqn_isHomogeneous_sqQuad l' i' q').coeff_eq_zero (by rw [hsqn_degree_sqf]; omega)] at e
  exact mul_ne_zero hκ hc e

/-! ### The partner family is twist-closed -/

private theorem hsqn_twist_C {P P' : MvPolynomial (Fin 8) K}
    (h : twist checkerboard (evalP P) = evalP P') (c : K) :
    twist checkerboard (evalP (C c * P)) = evalP (C c * P') := by
  funext f
  have := congrFun h f
  simp only [twist, evalP, eval_mul, eval_C] at this ⊢
  rw [this]

private theorem hsqn_sqSign_ne_zero (i : Fin 9) : (sqSign i : K) ≠ 0 := by
  fin_cases i <;> simp [sqSign]

private theorem hsqn_cond {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hb : SQQOrbit l i q l' i' b) (ε : Bool) :
    ∃ i'' b', SQQOrbit l i q l' i'' b' ∧
      cond ε (rename (Symmetry.gen 2) (sqQuad l' i' b)) (sqQuad l' i' b) = sqQuad l' i'' b' := by
  cases ε
  · exact ⟨i', b, hb, rfl⟩
  · exact ⟨_, _, sqqOrbit_rho hb, rename_sqQuad l' i' (sqQData_of_sqqOrbit hd hb).2.1⟩

private theorem hsqn_inv_of_nadm {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hn : SqNadm l i q) :
    l⁻¹ = l := by
  rcases hn.1 with rfl | rfl
  · exact inv_one
  · rw [inv_neg, inv_one]

/-- One summand of the partner family: a twisted common-orbit element of a member of the orbit
family of `(l, i, q)` lies in the common orbit of a member of that family or of its partner. -/
private theorem hsqn_twist_one [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)))
    (he : q 0 (pairSlot i) = 0) {R P P' : MvPolynomial (Fin 8) K} (hR : sqqFamily l i q R)
    (hRP : ComOrbit R P) (hsign : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) :
    ∃ R', partnerFamily l i q R' ∧ ComOrbit R' P' := by
  obtain ⟨l', i', b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨i'', b', hb', hsrc⟩ := hsqn_cond hd hb ε
  rw [hsrc] at hsign ht
  have hL := sqQData_of_sqqOrbit hd hb'
  have horb : SQQOrbit l i q l' i''
      fun s u ↦ sqSign i'' * (checkerboard s * checkerboard u * b' s u) :=
    sqqOrbit_smul (sqqOrbit_chi hb') (hsqn_sqSign_ne_zero i'')
  have hL'' := sqQData_of_sqqOrbit hd horb
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_sqQuad hL hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ | ⟨hxy, hN⟩
  · refine ⟨_, Or.inl ⟨l', i'', _, horb, rfl⟩, ?_⟩
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 4 * δ ^ 4 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hsqn_twist_C (twist_sqQuad l' i'' b')] at ht
    refine ⟨κ * (α ^ 4 * δ ^ 4), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_sqQuad l' i'' hL''.2.2.2.1)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · refine ⟨_, Or.inl ⟨l', i'', _, horb, rfl⟩, ?_⟩
    subst h1 h2
    simp only [gdet, zero_mul, zero_sub, ne_eq, neg_eq_zero] at hg
    have hc : β ^ 4 * γ ^ 4 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hsqn_twist_C (twist_antiSqQuad l' i'' hL.2.2.2.1)] at ht
    refine ⟨κ * (β ^ 4 * γ ^ 4), mul_ne_zero hκ hc, false, (0, 1, 1, 0), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_sqQuad_anti l' i'' hL''.2.1 hL''.2.2.1 hL''.2.2.2.1 1 1]
    simp only [one_pow, mul_one, map_one, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · -- the anti-diagonal case: the twist is a common pull of the partner datum
    have hg0 := hg
    simp only [gdet] at hg
    have hy : β * γ ≠ 0 := fun h ↦ hg (by linear_combination hxy - 2 * h)
    have hx : α * δ ≠ 0 := fun h ↦ hg (by linear_combination 2 * h - hxy)
    have hα : α ≠ 0 := left_ne_zero_of_mul hx
    have hγ : γ ≠ 0 := right_ne_zero_of_mul hy
    obtain ⟨hi'', he''⟩ := sqqOrbit_row hb' hi he
    have ho := hsqn_odd_zero hL hN he''
    have hS : PolyMA (sqQuad l' i'' b') := polyMA_sqQuad l' i'' hL.2.2.2.1
    have hCP : PolyMA (C κ * cubePull (sqQuad l' i'' b') (fun _ ↦ (α, β, γ, δ))) := by
      rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
    have htw := twist_evalP_eq_evalP_cubePull hCP checkerboard
    change _ = evalP (cubePull _ checkerMu) at htw
    rw [cubePull_C_mul, cubePull_checkerMu_const hS hα hγ hxy,
      cubePull_sqQuad_oddInv hL.1 hi'' hL.2.1 hL.2.2.2.1 he'' ho, hsqn_inv_of_nadm hN,
      cubePull_C_mul, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul] at htw
    rw [htw] at ht
    refine ⟨sqQuad l' (sqPartner i'') (swapQ i'' b'),
      Or.inr ⟨l', sqPartner i'', swapQ i'' b', sqqOrbit_partner hb', rfl⟩,
      κ * (γ / α) ^ 4 * (((α / γ) ^ 2) ^ 2 * l'), ?_, false, (α, β, γ, δ), hg0, ?_⟩
    · exact mul_ne_zero (mul_ne_zero hκ (pow_ne_zero _ (div_ne_zero hγ hα)))
        (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (div_ne_zero hα hγ))) hL.1)
    · rw [Bool.cond_false]
      exact MvPolynomial.funext fun x ↦ congrFun ht x

/-- **The partner family is twist-closed** (characteristic zero, `SqQData l i q`, `i` mixed,
zero even-pair content; no `SqNadm` hypothesis): on the anti-diagonal branch the twist of a
common pull is a common pull of the partner datum. Project-local (Q18); one row of the stratum,
not O2-complete, not BHCC. -/
theorem twistClosed_partnerFamily [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)))
    (he : q 0 (pairSlot i) = 0) : TwistClosed (partnerFamily l i q) := by
  intro R P P' hR hRP _ hsign _ ht
  rcases hR with hR | hR
  · exact hsqn_twist_one hd hi he hR hRP hsign ht
  · have he' : swapQ i q 0 (pairSlot (sqPartner i)) = 0 := by
      rw [hsqn_pair_partner, swapQ, hsqn_swap_zero, hsqn_swap_pair, he]
    obtain ⟨R', hR', hc⟩ := hsqn_twist_one (sqQData_swapQ hd) (hsqn_partner_mem i hi) he' hR hRP
      hsign ht
    refine ⟨R', ?_, hc⟩
    rw [partnerFamily, sqPartner_sqPartner, swapQ_swapQ] at hR'
    exact hR'.symm

/-! ### The upper bound -/

private theorem hsqn_ne_of_smul {c : K} {q' b : Fin 8 → Fin 8 → K} (hq : ∃ s t, q' s t ≠ 0)
    (h : ∀ s t, q' s t = c * b s t) : c ≠ 0 := by
  obtain ⟨s, t, hst⟩ := hq
  intro hc
  exact hst (by rw [h, hc, zero_mul])

/-- A member of the common orbit of an orbit-family member that is itself a datum of the kind lies
in the inverted orbit of the base (anti-diagonal pulls excluded by the low-degree terms). -/
private theorem hsqn_orbitInv_of_comOrbit [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q) (hd' : SqQData l' i' q')
    {R : MvPolynomial (Fin 8) K} (hR : sqqFamily l i q R) (hc : ComOrbit R (sqQuad l' i' q')) :
    SQQOrbitInv l i q l' i' q' := by
  obtain ⟨l2, i2, b2, hb2, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
  obtain ⟨i3, b3, hb3, hsrc⟩ := hsqn_cond hd hb2 ε
  rw [hsrc] at hE
  have hL := sqQData_of_sqqOrbit hd hb3
  have hs := hE ▸ signHom_sqQuad l' i' q'
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_sqQuad hL hg hκ hs with ⟨-, -, heq⟩ | ⟨-, -, heq⟩ | ⟨hxy, -⟩
  · rw [heq, ← mul_assoc, ← C_mul] at hE
    obtain ⟨rfl, rfl, hq⟩ := (sqQuad_eq_C_mul_iff hL hd').mp hE
    have e : q' = fun s t ↦ κ * (α ^ 4 * δ ^ 4) * b3 s t :=
      funext fun s ↦ funext fun t ↦ hq s t
    subst e
    exact Or.inl (sqqOrbit_smul hb3 (hsqn_ne_of_smul hd'.2.2.2.2 hq))
  · rw [heq, antiSqQuad_eq hL.1 hL.2.1 hL.2.2.2.1, ← mul_assoc, ← C_mul, ← mul_assoc,
      ← C_mul] at hE
    obtain ⟨rfl, rfl, hq⟩ := (sqQuad_eq_C_mul_iff (sqQData_compData hL) hd').mp hE
    have e : q' = fun s t ↦ _ := funext fun s ↦ funext fun t ↦ hq s t
    subst e
    exact Or.inr (sqqOrbit_smul (sqqOrbit_compData hd.2.1 hb3)
      (hsqn_ne_of_smul hd'.2.2.2.2 hq))
  · exact absurd hE.symm (C_mul_cubePull_sqQuad_ne hL hg hxy hκ hd')

/-- **The upper bound for mixed pairings with zero even-pair content** (characteristic zero,
`SqQData l i q`, `i ∈ {1, 2, 4, 5, 7, 8}`, `q 0 m_i = 0`, `SqQData l' i' q'`; no witness and no
`SqNadm` hypothesis): a declared equivalence `sqQuad l i q ~ sqQuad l' i' q'` lies in the inverted
orbit of `(l, i, q)` or of its partner `(l, sqPartner i, swapQ i q)`. Project-local (Q18); one row
of the stratum; not a classification of reducible forms, not O2-complete, not BHCC. -/
theorem sqqOrbitInv_or_partner_of_u0DeclEquiv [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) (he : q 0 (pairSlot i) = 0)
    (hd' : SqQData l' i' q')
    (h : U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q'))) :
    SQQOrbitInv l i q l' i' q' ∨ SQQOrbitInv l (sqPartner i) (swapQ i q) l' i' q' := by
  have : Infinite K := CharZero.infinite K
  have hMA : ∀ R, partnerFamily l i q R → PolyMA R := fun R hR ↦
    hR.elim (polyMA_of_sqqFamily hd R) (polyMA_of_sqqFamily (sqQData_swapQ hd) R)
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv hMA (twistClosed_partnerFamily hd hi he)
    (Or.inl ⟨l, i, q, sqqOrbit_refl l i q, rfl⟩) h
  rcases hR with hR | hR
  · exact Or.inl (hsqn_orbitInv_of_comOrbit hd hd' hR hc)
  · exact Or.inr (hsqn_orbitInv_of_comOrbit (sqQData_swapQ hd) hd' hR hc)

/-- **The declared classes of the row** (characteristic zero, `SqQData l i q`, `i` mixed,
`SqNadm l i q`, `q 0 m_i = 0`, `SqQData l' i' q'`, explicit pole witnesses at `(0, 1)` for the
datum and its partner): `sqQuad l i q ~ sqQuad l' i' q'` under `U0DeclEquiv` iff
`SQQOrbitInv l i q l' i' q' ∨ SQQOrbitInv l (sqPartner i) (swapQ i q) l' i' q'`. Project-local
(Q18); one row of the stratum; not a classification of reducible forms, not O2-complete, not
BHCC. -/
theorem u0DeclEquiv_sqQuad_partner_iff [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) (hn : SqNadm l i q)
    (he : q 0 (pairSlot i) = 0) (hd' : SqQData l' i' q')
    (hw : ∃ v, MobiusPoleWitness (evalP (sqQuad l i q)) 0 1 v)
    (hw' : ∃ v, MobiusPoleWitness (evalP (sqQuad l (sqPartner i) (swapQ i q))) 0 1 v) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q')) ↔
      SQQOrbitInv l i q l' i' q' ∨ SQQOrbitInv l (sqPartner i) (swapQ i q) l' i' q' := by
  refine ⟨sqqOrbitInv_or_partner_of_u0DeclEquiv hd hi he hd', ?_⟩
  rintro (h | h)
  · exact u0DeclEquiv_of_sqqOrbitInv hd hw h
  · exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_sqQuad_partner hd hi hn he hw hw')
      (u0DeclEquiv_of_sqqOrbitInv (sqQData_swapQ hd) hw' h)

/-! ### The iff off resonance -/

private theorem hsqn_crit_swap1 : ∀ i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)), ∀ s t : Fin 8,
    ((Equiv.swap (oddA i) (oddB i) s = compTrip i 0 ∧
        Equiv.swap (oddA i) (oddB i) t = pairSlot i) ∨
      (Equiv.swap (oddA i) (oddB i) s = pairSlot i ∧
        Equiv.swap (oddA i) (oddB i) t = compTrip i 0)) ↔
    ((s = compTrip (sqPartner i) 0 ∧ t = pairSlot (sqPartner i)) ∨
      (s = pairSlot (sqPartner i) ∧ t = compTrip (sqPartner i) 0)) := by
  decide

private theorem hsqn_crit_swap2 : ∀ i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)), ∀ s t : Fin 8,
    ((Equiv.swap (oddA i) (oddB i) s = compTrip i 1 ∧
        Equiv.swap (oddA i) (oddB i) t = compTrip i 2) ∨
      (Equiv.swap (oddA i) (oddB i) s = compTrip i 2 ∧
        Equiv.swap (oddA i) (oddB i) t = compTrip i 1)) ↔
    ((s = compTrip (sqPartner i) 1 ∧ t = compTrip (sqPartner i) 2) ∨
      (s = compTrip (sqPartner i) 2 ∧ t = compTrip (sqPartner i) 1)) := by
  decide

/-- **The odd swap of the resonant datum is the partner's resonant datum** (any field, `i`
mixed). Project-local (Q18). -/
theorem swapQ_critQ {l : K} {i : Fin 9} (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)))
    (c : K) :
    swapQ i (fun s t ↦ c * critQ l i s t) = fun s t ↦ c * critQ l (sqPartner i) s t := by
  funext s t
  simp only [swapQ, critQ]
  rw [if_congr (hsqn_crit_swap1 i hi s t) rfl (if_congr (hsqn_crit_swap2 i hi s t) rfl rfl)]

/-- **The declared classes of the row off resonance** (characteristic zero, `SqQData l i q`, `i`
mixed, `SqNadm l i q`, `q 0 m_i = 0`, `SqQData l' i' q'`, `q` not a multiple of `critQ l i`; no
witness hypothesis): `sqQuad l i q ~ sqQuad l' i' q'` under `U0DeclEquiv` iff
`SQQOrbitInv l i q l' i' q' ∨ SQQOrbitInv l (sqPartner i) (swapQ i q) l' i' q'`. Project-local
(Q18); one row of the stratum; not a classification of reducible forms, not O2-complete, not
BHCC. -/
theorem u0DeclEquiv_sqQuad_partner_iff_nonres [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) (hn : SqNadm l i q)
    (he : q 0 (pairSlot i) = 0) (hd' : SqQData l' i' q')
    (hres : ∀ c : K, q ≠ fun s t ↦ c * critQ l i s t) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q')) ↔
      SQQOrbitInv l i q l' i' q' ∨ SQQOrbitInv l (sqPartner i) (swapQ i q) l' i' q' := by
  have : Infinite K := CharZero.infinite K
  have hres' : ∀ c : K, swapQ i q ≠ fun s t ↦ c * critQ l (sqPartner i) s t := by
    intro c hc
    apply hres c
    have e := congrArg (swapQ (sqPartner i)) hc
    rwa [swapQ_swapQ, swapQ_critQ (hsqn_partner_mem i hi), sqPartner_sqPartner] at e
  exact u0DeclEquiv_sqQuad_partner_iff hd hi hn he hd' (exists_mobiusPoleWitness_sqQuad hd hres)
    (exists_mobiusPoleWitness_sqQuad (sqQData_swapQ hd) hres')

end Upper

/-! ## Project-local Mathlib supplement — rows B and aligned C: the ζ-partner -/

section Rows

/-- **Odd scaling of content**: `oddScaleQ d q s t = ε_s ε_t q s t` with `ε_s = d` on the odd
slots `{1, 2, 3, 7}` and `1` otherwise. Project-local (Q18). -/
def oddScaleQ (d : K) (q : Fin 8 → Fin 8 → K) (s t : Fin 8) : K :=
  (if s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then d else 1) *
    (if t ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then d else 1) * q s t

/-- A diagonal cube pull `(s_k, 0, 0, 1)` of a multi-affine polynomial is the substitution
`X_k ↦ s_k X_k`. -/
private theorem hsqn_cubePull_diag_aeval {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (s : Fin 8 → K) :
    cubePull P (fun k ↦ (s k, 0, 0, 1)) = aeval (fun k ↦ C (s k) * X k) P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp only [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_mul, aeval_C,
    map_prod, aeval_X, C_0, add_zero, zero_mul, zero_add, C_1, prod_const_one, mul_one,
    algebraMap_eq]

private theorem hsqn_parMu_diag (d : K) :
    parMu (1, 0, 0, 1) (d, 0, 0, 1) =
      fun k : Fin 8 ↦ ((if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then d else 1), (0 : K), (0 : K),
        (1 : K)) := by
  funext k
  fin_cases k <;> simp [parMu]

private theorem hsqn_aeval_quadPoly (d : K) (q : Fin 8 → Fin 8 → K) :
    aeval (fun k ↦ C (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then d else 1) * X k) (quadPoly q) =
      quadPoly (oddScaleQ d q) := by
  simp only [quadPoly, map_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp only [map_mul, aeval_C, aeval_X, algebraMap_eq, map_zero, oddScaleQ] <;>
    ring

private theorem hsqn_cubePull_diag_eq {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (d : K) :
    cubePull (sqQuad l i q) (parMu (1, 0, 0, 1) (d, 0, 0, 1)) =
      (C (if sqU i ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then d else 1) * C d * X (sqU i) * X 7 +
        C l * C (if sqV i ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then d else 1) *
          C (if sqW i ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then d else 1) * X (sqV i) * X (sqW i)) *
        quadPoly (oddScaleQ d q) := by
  rw [hsqn_parMu_diag, hsqn_cubePull_diag_aeval (polyMA_sqQuad l i hd.2.2.2.1), sqQuad, map_mul,
    hsqn_aeval_quadPoly, hsqn_homFace_uvw]
  simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_eq]
  simp (disch := decide) only [show (7 : Fin 8) ∈ ({1, 2, 3, 7} : Finset (Fin 8)) by decide,
    ↓reduceIte]
  ring

/-- **Diagonal odd pull, mixed pairings** (any field, `SqQData l i q`, `i ∈ {1, 2, 4, 5, 7, 8}`):
`cubePull (sqQuad l i q) (parMu 1 D_d) = d · sqQuad l i (oddScaleQ d q)`. Project-local (Q18). -/
theorem cubePull_sqQuad_diag_mixed {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) (d : K) :
    cubePull (sqQuad l i q) (parMu (1, 0, 0, 1) (d, 0, 0, 1)) =
      C d * sqQuad l i (oddScaleQ d q) := by
  rw [hsqn_cubePull_diag_eq hd, sqQuad, hsqn_homFace_uvw]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [sqU, sqV, sqW, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, mem_insert, mem_singleton, Fin.reduceEq, or_self,
      or_false, false_or, or_true, true_or, ↓reduceIte, map_one] <;>
    ring

/-- **Diagonal odd pull, aligned pairings** (any field, `SqQData l i q`, `i ∈ {0, 3, 6}`,
`d ≠ 0`): `cubePull (sqQuad l i q) (parMu 1 D_d) = d² · sqQuad (l / d²) i (oddScaleQ d q)`.
Project-local (Q18). -/
theorem cubePull_sqQuad_diag_aligned {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hi : i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) {d : K} (hd0 : d ≠ 0) :
    cubePull (sqQuad l i q) (parMu (1, 0, 0, 1) (d, 0, 0, 1)) =
      C (d ^ 2) * sqQuad (l / d ^ 2) i (oddScaleQ d q) := by
  rw [hsqn_cubePull_diag_eq hd, sqQuad, hsqn_homFace_uvw]
  have key : ∀ j : Fin 9, j ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) → j = 0 ∨ j = 3 ∨ j = 6 := by
    decide
  have hc : (C l : MvPolynomial (Fin 8) K) = C d ^ 2 * C (l / d ^ 2) := by
    rw [← map_pow, ← C_mul]; congr 1; field_simp
  rcases key i hi with rfl | rfl | rfl <;>
    simp (disch := decide) only [sqU, sqV, sqW, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, mem_insert, mem_singleton, Fin.reduceEq, or_self,
      or_false, false_or, or_true, true_or, ↓reduceIte, map_one, map_pow] <;>
    rw [hc] <;>
    ring

/-- **Odd scaling keeps the kind** (any field, `d ≠ 0`, `l' ≠ 0`): `SqQData l' i (oddScaleQ d q)`.
Project-local (Q18). -/
theorem sqQData_oddScaleQ {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    {d l' : K} (hd0 : d ≠ 0) (hl' : l' ≠ 0) : SqQData l' i (oddScaleQ d q) := by
  obtain ⟨-, hsym, hdiag, hU, s, t, hst⟩ := hd
  have hε : ∀ k : Fin 8, (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then d else 1) ≠ 0 := fun k ↦ by
    split_ifs
    · exact hd0
    · exact one_ne_zero
  refine ⟨hl', fun a b ↦ ?_, fun a ↦ ?_, fun a b h ↦ hU a b fun h' ↦ h ?_, s, t, ?_⟩
  · simp only [oddScaleQ, hsym a b]; ring
  · simp only [oddScaleQ, hdiag a, mul_zero]
  · simp only [oddScaleQ, h', mul_zero]
  · simp only [oddScaleQ]
    exact mul_ne_zero (mul_ne_zero (hε s) (hε t)) hst

/-- The content of the kind on the four slots off the face, explicitly (six pairs). -/
private theorem hsqn_quadPoly_six {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) :
    quadPoly q = C (q 0 (oddA i)) * (X 0 * X (oddA i)) + C (q 0 (oddB i)) * (X 0 * X (oddB i)) +
      C (q 0 (pairSlot i)) * (X 0 * X (pairSlot i)) +
      C (q (oddA i) (oddB i)) * (X (oddA i) * X (oddB i)) +
      C (q (oddA i) (pairSlot i)) * (X (oddA i) * X (pairSlot i)) +
      C (q (oddB i) (pairSlot i)) * (X (oddB i) * X (pairSlot i)) := by
  have hz : ∀ s t, ¬ (s ∉ sqFace i ∧ t ∉ sqFace i) → q s t = 0 := fun s t h ↦ by
    by_contra h'; exact h (hU s t h')
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pairSlot, oddA, oddB, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hz ⊢ <;>
    simp (disch := decide) only [quadPoly, Fin.sum_univ_eight, Fin.reduceLT, ↓reduceIte, hz,
      map_zero, zero_mul, add_zero, zero_add, Fin.isValue] <;>
    ring

/-- The inversion pair `(inv_e, inv_{-e})` on a datum of the kind, explicitly. -/
private theorem hsqn_pull_inv_expand {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) (e : K) :
    cubePull (sqQuad l i q) (parMu (0, e, 1, 0) (0, -e, 1, 0)) =
      C (e ^ 4 * sqSign i) * ((X (sqV i) * X (sqW i) + C l * X (sqU i) * X 7) *
        (C (-q 0 (oddA i)) * (X (oddB i) * X (pairSlot i)) +
          C (-q 0 (oddB i)) * (X (oddA i) * X (pairSlot i)) +
          C (q 0 (pairSlot i)) * (X (oddA i) * X (oddB i)) +
          C (q (oddA i) (oddB i)) * (X 0 * X (pairSlot i)) +
          C (-q (oddA i) (pairSlot i)) * (X 0 * X (oddB i)) +
          C (-q (oddB i) (pairSlot i)) * (X 0 * X (oddA i)))) := by
  rw [sqQuad, hsqn_quadPoly_six hU, hsqn_homFace_uvw]
  simp only [add_mul, mul_add, hsqn_cubePull_add]
  fin_cases i <;>
    simp only [sqU, sqV, sqW, oddA, oddB, pairSlot, sqSign, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    simp (disch := decide) only [hsqn_term1, hsqn_term2] <;>
    simp only [Fin.prod_univ_eight, parMu, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
      map_zero, map_one, map_neg, map_pow, map_mul, zero_mul, one_mul, zero_add, add_zero] <;>
    ring

private theorem hsqn_zero_mem : ∀ i : Fin 9, (0 : Fin 8) ∈ (sqFace i)ᶜ := by decide

private theorem hsqn_pair_mem : ∀ i : Fin 9, pairSlot i ∈ (sqFace i)ᶜ := by decide

private theorem hsqn_ne_0m : ∀ i : Fin 9, (0 : Fin 8) ≠ pairSlot i := by decide

private theorem hsqn_ne_0a : ∀ i : Fin 9, (0 : Fin 8) ≠ oddA i := by decide

private theorem hsqn_ne_0b : ∀ i : Fin 9, (0 : Fin 8) ≠ oddB i := by decide

private theorem hsqn_sd_0m :
    ∀ i : Fin 9, (sqFace i)ᶜ \ {0, pairSlot i} = {oddA i, oddB i} := by decide

private theorem hsqn_sd_0a :
    ∀ i : Fin 9, (sqFace i)ᶜ \ {0, oddA i} = {oddB i, pairSlot i} := by decide

private theorem hsqn_sd_0b :
    ∀ i : Fin 9, (sqFace i)ᶜ \ {0, oddB i} = {oddA i, pairSlot i} := by decide

/-- On the stratum the content is `σ`-complement-symmetric: three explicit relations. -/
private theorem hsqn_nadm_rel {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hn : SqNadm l i q) :
    ∃ σ : K, (σ = 1 ∨ σ = -1) ∧ q (oddA i) (oddB i) = σ * q 0 (pairSlot i) ∧
      q (oddB i) (pairSlot i) = σ * q 0 (oddA i) ∧
      q (oddA i) (pairSlot i) = σ * q 0 (oddB i) := by
  obtain ⟨-, hsym, -, hU, -⟩ := hd
  have hA := antiQuadOn_eq_quadPoly_compData hsym hU
  have key : ∃ σ : K, (σ = 1 ∨ σ = -1) ∧ ∀ x y, x ≠ y → compData i q x y = σ * q x y := by
    rcases hn.2 with h | h <;> rw [hA] at h
    · refine ⟨1, Or.inl rfl, fun x y hxy ↦ ?_⟩
      have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {x, y})) h
      simpa only [coeff_quadPoly (compData_symm i q) hxy, coeff_quadPoly hsym hxy, one_mul]
        using this
    · refine ⟨-1, Or.inr rfl, fun x y hxy ↦ ?_⟩
      have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {x, y})) h
      simpa only [coeff_neg, coeff_quadPoly (compData_symm i q) hxy, coeff_quadPoly hsym hxy,
        neg_one_mul] using this
  obtain ⟨σ, hσ, hc⟩ := key
  refine ⟨σ, hσ, ?_, ?_, ?_⟩
  · rw [← hc 0 (pairSlot i) (hsqn_ne_0m i),
      compData_of_pair hsym (hsqn_zero_mem i) (hsqn_pair_mem i) (hsqn_ne_0m i) (hsqn_sd_0m i)]
  · rw [← hc 0 (oddA i) (hsqn_ne_0a i),
      compData_of_pair hsym (hsqn_zero_mem i) (hsqn_oddA_mem i) (hsqn_ne_0a i) (hsqn_sd_0a i)]
  · rw [← hc 0 (oddB i) (hsqn_ne_0b i),
      compData_of_pair hsym (hsqn_zero_mem i) (hsqn_oddB_mem i) (hsqn_ne_0b i) (hsqn_sd_0b i)]

/-- **The inversion pair stabilises rows B and C of the stratum** (any field, `SqQData l i q`,
`SqNadm l i q`, and either zero odd–even entries `q 0 a_i = q 0 b_i = 0` (row B) or zero even-pair
entry `q 0 m_i = 0` (row C)): for every `e` the pull by `(inv_e, inv_{-e})` is a scalar multiple
of `sqQuad l i q` (the scalar is `± e⁴`, possibly zero when `e = 0`). Project-local (Q18). -/
theorem cubePull_sqQuad_parMu_inv {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨ q 0 (pairSlot i) = 0) (e : K) :
    ∃ lam : K, cubePull (sqQuad l i q) (parMu (0, e, 1, 0) (0, -e, 1, 0)) =
      C lam * sqQuad l i q := by
  obtain ⟨σ, hσ, h0m, h0a, h0b⟩ := hsqn_nadm_rel hd hn
  rw [hsqn_pull_inv_expand hd.2.2.2.1, sqQuad, hsqn_quadPoly_six hd.2.2.2.1, hsqn_homFace_uvw]
  rcases hBC with ⟨ha, hb⟩ | hm
  · refine ⟨e ^ 4 * sqSign i * l * σ, ?_⟩
    rw [h0m, h0a, h0b, ha, hb]
    rcases hn.1 with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [map_mul, map_neg, map_one, map_pow, neg_zero, map_zero, mul_zero] <;>
      ring
  · refine ⟨-(e ^ 4 * sqSign i * l * σ), ?_⟩
    have hab : q (oddA i) (oddB i) = 0 := by rw [h0m, hm, mul_zero]
    rw [hab, h0a, h0b, hm]
    rcases hn.1 with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [map_mul, map_neg, map_one, map_pow, neg_zero, map_zero, mul_zero] <;>
      ring

/-- **The odd-inversion chain with a sign-homogeneity hypothesis** (characteristic zero; `P`, `R'`
multi-affine, `t ≠ 0`, `κ ≠ 0`, the common pull of `P` by `(t, 1, 1, -1/t)` sign-homogeneous,
`cubePull P (oddInv t²) = κ · R'`, explicit Möbius pole witnesses at `(t, 1)` for `P` and `R'`):
`P ~ R'` under `U0DeclEquiv`. Project-local (Q18); a lower-bound tool; not O2-complete, not BHCC. -/
theorem u0DeclEquiv_of_oddInv_pull_of_signHom [CharZero K] {P R' : MvPolynomial (Fin 8) K}
    {t κ : K} (hP : PolyMA P) (ht : t ≠ 0)
    (hs : SignHom (evalP (cubePull P (fun _ ↦ (t, 1, 1, -1 / t)))))
    (hR' : PolyMA R') (hκ : κ ≠ 0) (hpull : cubePull P (oddInv (t ^ 2)) = C κ * R')
    (hw : ∃ v, MobiusPoleWitness (evalP P) t 1 v)
    (hw' : ∃ v, MobiusPoleWitness (evalP R') t 1 v) :
    U0DeclEquiv (evalP P) (evalP R') := by
  have hg : gdet ((t, 1, 1, -1 / t) : K × K × K × K) ≠ 0 := by
    simp only [gdet]
    field_simp
    norm_num
  have hxy : t * (-1 / t) + 1 * 1 = 0 := by field_simp; ring
  have h1 := u0DeclStep_cubePull_const hP (g := (t, 1, 1, -1 / t)) hg hw
  obtain ⟨ε, hε, hεH⟩ := hsqn_signHom_ne hs
  have hH : PolyMA (cubePull P (fun _ ↦ (t, 1, 1, -1 / t))) := polyMA_cubePull _ _
  have h2 : U0DeclStep (evalP (cubePull P (fun _ ↦ (t, 1, 1, -1 / t))))
      (twist checkerboard (evalP (cubePull P (fun _ ↦ (t, 1, 1, -1 / t))))) := by
    refine ⟨multiAffine_evalP hH, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, ε, hε, hεH⟩))⟩
    rw [twist_evalP_eq_evalP_cubePull hH]
    exact multiAffine_evalP (polyMA_cubePull _ _)
  have htw : twist checkerboard (evalP (cubePull P (fun _ ↦ (t, 1, 1, -1 / t)))) =
      evalP (C ((1 / t) ^ 4 * κ) * cubePull R' (fun _ ↦ (t, 1, 1, -1 / t))) := by
    rw [twist_evalP_eq_evalP_cubePull hH]
    change evalP (cubePull _ checkerMu) = _
    rw [cubePull_checkerMu_const hP ht one_ne_zero hxy, div_one, hpull, cubePull_C_mul,
      ← mul_assoc, ← C_mul]
  rw [htw] at h2
  have h3 := u0DeclStep_cubePull_const hR' (g := (t, 1, 1, -1 / t)) hg hw'
  have h4 := hsqn_step_C (polyMA_cubePull R' (fun _ ↦ (t, 1, 1, -1 / t)))
    (mul_ne_zero (pow_ne_zero 4 (one_div_ne_zero ht)) hκ)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h2)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h3) h4)))

/-- A multi-affine polynomial that is an eigenvector of the pull by `(-1, 0, 0, 1)` is
sign-homogeneous. -/
private theorem hsqn_signHom_of_cubePull_neg {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {ε : K} (h : cubePull P (fun _ ↦ ((-1 : K), 0, 0, 1)) = C ε * P) : SignHom (evalP P) := by
  refine ⟨ε, fun f ↦ ?_⟩
  have h1 := congrFun (twist_evalP_eq_evalP_cubePull hP (fun _ ↦ (-1 : K))) f
  simp only [twist, neg_one_mul] at h1
  rw [h1, h]
  simp only [evalP, eval_mul, eval_C]

/-- The slot identity behind `signHom_pull_oddInv_zeta`. -/
private theorem hsqn_slot_zeta {ζ t : K} (hζ : ζ ^ 4 = -1) (ht : t ≠ 0) (k : Fin 8) :
    gmul (gmul (oddInv (t ^ 2) k) (ζ * t, 1, 1, -1 / (ζ * t))) (-1, 0, 0, 1) =
      gscale (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then t ^ 2 / ((ζ * t) ^ 2 * (ζ * t))
          else -1 / (ζ * t))
        (gmul (parMu (0, (ζ * t) ^ 2, 1, 0) (0, -(ζ * t) ^ 2, 1, 0) k)
          (gmul (oddInv (t ^ 2) k) (ζ * t, 1, 1, -1 / (ζ * t)))) := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  fin_cases k <;>
    simp only [oddInv, parMu, gmul, gscale, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_insert,
      mem_singleton, Fin.reduceEq, or_self, or_false, false_or, or_true, true_or, ↓reduceIte,
      Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    field_simp <;>
    first
      | ring1
      | linear_combination (-t ^ 2) * hζ
      | linear_combination t ^ 2 * hζ

/-- **Sign-homogeneity after one odd inversion** (characteristic zero, `SqQData l i q`,
`SqNadm l i q`, row B or C, `ζ⁴ = -1`, `t ≠ 0`): the common pull by `(ζt, 1, 1, -1/(ζt))` of
`cubePull (sqQuad l i q) (oddInv t²)` is sign-homogeneous. Project-local (Q18). -/
theorem signHom_pull_oddInv_zeta [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨ q 0 (pairSlot i) = 0) {ζ t : K}
    (hζ : ζ ^ 4 = -1) (ht : t ≠ 0) :
    SignHom (evalP (cubePull (cubePull (sqQuad l i q) (oddInv (t ^ 2)))
      (fun _ ↦ (ζ * t, 1, 1, -1 / (ζ * t))))) := by
  have hR : PolyMA (sqQuad l i q) := polyMA_sqQuad l i hd.2.2.2.1
  obtain ⟨lam, hlam⟩ := cubePull_sqQuad_parMu_inv hd hn hBC ((ζ * t) ^ 2)
  rw [cubePull_cubePull hR]
  refine hsqn_signHom_of_cubePull_neg (polyMA_cubePull _ _) (ε := (∏ k : Fin 8,
    (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then t ^ 2 / ((ζ * t) ^ 2 * (ζ * t))
      else -1 / (ζ * t))) * lam) ?_
  rw [cubePull_cubePull hR, funext (hsqn_slot_zeta hζ ht), cubePull_scale_slots,
    ← cubePull_cubePull hR, hlam, cubePull_C_mul, ← mul_assoc, ← C_mul]

/-- Two odd inversions compose to a diagonal odd pull, slot by slot. -/
private theorem hsqn_slot_two_inv {ζ t : K} (hζ : ζ ^ 4 = -1) (k : Fin 8) :
    gmul (oddInv (t ^ 2) k) (oddInv ((ζ * t) ^ 2) k) =
      gscale (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then (ζ * t) ^ 2 else 1)
        (parMu (1, 0, 0, 1) (-ζ ^ 2, 0, 0, 1) k) := by
  fin_cases k <;>
    simp only [oddInv, parMu, gmul, gscale, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_insert,
      mem_singleton, Fin.reduceEq, or_self, or_false, false_or, or_true, true_or, ↓reduceIte,
      Prod.mk.injEq, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, and_true] <;>
    linear_combination t ^ 2 * hζ

/-- **Rows B and aligned C merge with the `ζ`-partner** (characteristic zero, `SqQData l i q`,
`SqNadm l i q`, row B or C, `ζ⁴ = -1`, `t ≠ 0`; explicit Möbius pole witnesses: `sqQuad l i q`
and `R₁ = cubePull (sqQuad l i q) (oddInv t²)` at `(t, 1)`, `R₁` and the `ζ`-partner at
`(ζt, 1)`): `sqQuad l i q ~ sqQuad l_ζ i (oddScaleQ (-ζ²) q)` under `U0DeclEquiv`, with `l_ζ = l`
for `i` mixed and `-l` for `i` aligned. On mixed row C this adds nothing to section `Upper`.
A LOWER bound on rows B and aligned C of the stratum only; not O2-complete, not BHCC.
Project-local (Q18). -/
theorem u0DeclEquiv_sqQuad_zeta [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨ q 0 (pairSlot i) = 0) {ζ t : K}
    (hζ : ζ ^ 4 = -1) (ht : t ≠ 0)
    (hw₀ : ∃ v, MobiusPoleWitness (evalP (sqQuad l i q)) t 1 v)
    (hw₁ : ∃ v, MobiusPoleWitness (evalP (cubePull (sqQuad l i q) (oddInv (t ^ 2)))) t 1 v)
    (hw₁' : ∃ v, MobiusPoleWitness (evalP (cubePull (sqQuad l i q) (oddInv (t ^ 2)))) (ζ * t) 1 v)
    (hw₂ : ∃ v, MobiusPoleWitness (evalP (sqQuad
      (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) i
      (oddScaleQ (-ζ ^ 2) q))) (ζ * t) 1 v) :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad
      (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) i
      (oddScaleQ (-ζ ^ 2) q))) := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have hs0 : ζ * t ≠ 0 := mul_ne_zero hζ0 ht
  have hd0 : -ζ ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ0)
  have hR : PolyMA (sqQuad l i q) := polyMA_sqQuad l i hd.2.2.2.1
  have h1 := u0DeclEquiv_of_oddInv_pull hd hn ht
    (polyMA_cubePull (sqQuad l i q) (oddInv (t ^ 2))) one_ne_zero (by rw [C_1, one_mul]) hw₀ hw₁
  have hpull0 : cubePull (cubePull (sqQuad l i q) (oddInv (t ^ 2))) (oddInv ((ζ * t) ^ 2)) =
      C (∏ k : Fin 8, (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then (ζ * t) ^ 2 else 1)) *
        cubePull (sqQuad l i q) (parMu (1, 0, 0, 1) (-ζ ^ 2, 0, 0, 1)) := by
    rw [cubePull_cubePull hR, funext (hsqn_slot_two_inv hζ), cubePull_scale_slots]
  have hprod : (∏ k : Fin 8, (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then (ζ * t) ^ 2 else 1))
      ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ by
    split_ifs
    · exact pow_ne_zero 2 hs0
    · exact one_ne_zero
  have hsh := signHom_pull_oddInv_zeta hd hn hBC hζ ht
  refine Relation.EqvGen.trans _ _ _ h1 ?_
  by_cases hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at hw₂ ⊢
    rw [cubePull_sqQuad_diag_mixed hd hi, ← mul_assoc, ← C_mul] at hpull0
    exact u0DeclEquiv_of_oddInv_pull_of_signHom (polyMA_cubePull _ _) hs0 hsh
      (polyMA_sqQuad _ _ (sqQData_oddScaleQ (l' := l) hd hd0 hd.1).2.2.2.1)
      (mul_ne_zero hprod hd0) hpull0 hw₁' hw₂
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at hw₂ ⊢
    have hsq : (-ζ ^ 2) ^ 2 = -1 := by linear_combination hζ
    rw [cubePull_sqQuad_diag_aligned hd hi hd0, hsq, div_neg, div_one, ← mul_assoc,
      ← C_mul] at hpull0
    exact u0DeclEquiv_of_oddInv_pull_of_signHom (polyMA_cubePull _ _) hs0 hsh
      (polyMA_sqQuad _ _ (sqQData_oddScaleQ (l' := -l) hd hd0 (neg_ne_zero.mpr hd.1)).2.2.2.1)
      (mul_ne_zero hprod (by norm_num)) hpull0 hw₁' hw₂

end Rows

/-! ## Project-local Mathlib supplement — row A of the stratum: the witness-free iff -/

section RowA

open IntegrableSystems.CubeType.HomRedSqStab

/-- **Composition of parity pulls** (multi-affine `P`): pulling back by `parMu A B` and then by
`parMu A' B'` is pulling back by `parMu (A A') (B B')`. Project-local (Q18). -/
theorem cubePull_parMu_parMu {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (A B A' B' : K × K × K × K) :
    cubePull (cubePull P (parMu A B)) (parMu A' B') =
      cubePull P (parMu (gmul A A') (gmul B B')) := by
  rw [cubePull_cubePull hP]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [Field K] in
private theorem hsqa_parMu_const (A : K × K × K × K) : parMu A A = fun _ ↦ A := by
  funext k; fin_cases k <;> rfl

private theorem hsqa_cancel {a b : K} {P Q : MvPolynomial (Fin 8) K} (ha : a ≠ 0)
    (h : C a * P = C b * Q) : P = C (b / a) * Q := by
  have e : P = C a⁻¹ * (C a * P) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  rw [e, h, ← mul_assoc, ← C_mul, div_eq_inv_mul]

/-- On the stratum the anti-diagonal shape is a nonzero multiple of the datum. -/
private theorem hsqa_anti_nadm {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hn : SqNadm l i q) : ∃ σ : K, σ ≠ 0 ∧ antiSqQuad l i q = C σ * sqQuad l i q := by
  have hl := hd.1
  rcases hn.2 with h | h
  · refine ⟨l, hl, ?_⟩
    rw [antiSqQuad, h, homFaceStar_eq hl, hsqn_inv_of_nadm hn, sqQuad, mul_assoc]
  · refine ⟨-l, neg_ne_zero.mpr hl, ?_⟩
    rw [antiSqQuad, h, homFaceStar_eq hl, hsqn_inv_of_nadm hn, sqQuad, map_neg]
    ring

private theorem hsqa_odd_m : ∀ i : Fin 9, pairSlot i ∉ ({1, 2, 3, 7} : Finset (Fin 8)) := by
  decide

private theorem hsqa_odd_a : ∀ i : Fin 9, oddA i ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := by decide

private theorem hsqa_odd_b : ∀ i : Fin 9, oddB i ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := by decide

private theorem hsqa_odd_0 : (0 : Fin 8) ∉ ({1, 2, 3, 7} : Finset (Fin 8)) := by decide

/-- The core of the anti-diagonal stabiliser computation: the stabiliser condition becomes an odd
scaling of the content by `t = β₂γ₁ / (β₁γ₂)`. -/
private theorem hsqa_core {l lam : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q) {A B : K × K × K × K}
    (hA : A.1 = 0 ∧ A.2.2.2 = 0) (hB : B.1 = 0 ∧ B.2.2.2 = 0) (hdA : gdet A ≠ 0)
    (hdB : gdet B ≠ 0) (h : cubePull (sqQuad l i q) (parMu A B) = C lam * sqQuad l i q) :
    ∃ t ν : K, t ≠ 0 ∧ B.2.1 * A.2.2.1 = t * (A.2.1 * B.2.2.1) ∧
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) → t ^ 2 = 1) ∧
      ∀ s u, oddScaleQ t q s u = ν * q s u := by
  obtain ⟨a1, β1, γ1, d1⟩ := A
  obtain ⟨a2, β2, γ2, d2⟩ := B
  obtain ⟨rfl, rfl⟩ := hA
  obtain ⟨rfl, rfl⟩ := hB
  simp only [gdet, zero_mul, zero_sub, ne_eq, neg_eq_zero] at hdA hdB
  have hβ1 := left_ne_zero_of_mul hdA
  have hγ1 := right_ne_zero_of_mul hdA
  have hβ2 := left_ne_zero_of_mul hdB
  have hγ2 := right_ne_zero_of_mul hdB
  have hR : PolyMA (sqQuad l i q) := polyMA_sqQuad l i hd.2.2.2.1
  set t := β2 * γ1 / (β1 * γ2) with ht
  have ht0 : t ≠ 0 := div_ne_zero (mul_ne_zero hβ2 hγ1) (mul_ne_zero hβ1 hγ2)
  have e := congrArg (fun P ↦ cubePull P (parMu ((0 : K), -β1, -γ1, (0 : K))
    ((0 : K), -β1, -γ1, (0 : K)))) h
  rw [cubePull_parMu_parMu hR, cubePull_C_mul, hsqa_parMu_const] at e
  have hslot : parMu (gmul ((0 : K), β1, γ1, (0 : K)) (0, -β1, -γ1, 0))
      (gmul ((0 : K), β2, γ2, (0 : K)) (0, -β1, -γ1, 0)) =
      fun k ↦ gscale (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then -(β1 * γ2) else -(β1 * γ1))
        (parMu (1, 0, 0, 1) (t, 0, 0, 1) k) := by
    funext k
    fin_cases k <;>
      simp only [parMu, gmul, gscale, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_insert,
        mem_singleton, Fin.reduceEq, or_self, or_false, false_or, or_true, true_or, ↓reduceIte,
        Prod.mk.injEq] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
        | ring1
        | (rw [ht]; field_simp; ring1)
  have hprod : (∏ k : Fin 8, (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then -(β1 * γ2)
      else -(β1 * γ1))) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ by
    split_ifs
    · exact neg_ne_zero.mpr (mul_ne_zero hβ1 hγ2)
    · exact neg_ne_zero.mpr hdA
  obtain ⟨σ, -, hσ⟩ := hsqa_anti_nadm hd hn
  rw [hslot, cubePull_scale_slots, cubePull_sqQuad_anti l i hd.2.1 hd.2.2.1 hd.2.2.2.1, hσ]
    at e
  by_cases hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))
  · rw [cubePull_sqQuad_diag_mixed hd hi] at e
    simp only [← mul_assoc, ← C_mul] at e
    have e' := hsqa_cancel (mul_ne_zero hprod ht0) e
    obtain ⟨-, -, hq⟩ := (sqQuad_eq_C_mul_iff hd (sqQData_oddScaleQ hd ht0 hd.1)).mp e'
    refine ⟨t, _, ht0, ?_, fun h' ↦ absurd hi h', hq⟩
    rw [ht]; field_simp
  · rw [cubePull_sqQuad_diag_aligned hd hi ht0] at e
    simp only [← mul_assoc, ← C_mul] at e
    have e' := hsqa_cancel (mul_ne_zero hprod (pow_ne_zero 2 ht0)) e
    obtain ⟨hl, -, hq⟩ := (sqQuad_eq_C_mul_iff hd
      (sqQData_oddScaleQ hd ht0 (div_ne_zero hd.1 (pow_ne_zero 2 ht0)))).mp e'
    refine ⟨t, _, ht0, ?_, fun _ ↦ ?_, hq⟩
    · rw [ht]; field_simp
    · have h2 : l = l * t ^ 2 := by
        field_simp at hl
        first | exact hl.symm | exact hl
      have : l * (t ^ 2 - 1) = 0 := by linear_combination -h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd.1)

private theorem hsqa_U4 : ∀ (i : Fin 9) (s : Fin 8), s ∉ sqFace i →
    s = 0 ∨ s = pairSlot i ∨ s = oddA i ∨ s = oddB i := by decide

/-- On the stratum, zero odd–even content forces a nonzero even-pair entry. -/
private theorem hsqa_c0_ne {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} (hd : SqQData l i q)
    (hn : SqNadm l i q) (ha : q 0 (oddA i) = 0) (hb : q 0 (oddB i) = 0) :
    q 0 (pairSlot i) ≠ 0 := by
  intro hm
  obtain ⟨σ, -, hab, hbm, ham⟩ := hsqn_nadm_rel hd hn
  obtain ⟨-, hsym, hdiag, hU, s, u, hsu⟩ := hd
  rw [hm, mul_zero] at hab
  rw [ha, mul_zero] at hbm
  rw [hb, mul_zero] at ham
  have g1 : q (pairSlot i) 0 = 0 := by rw [hsym]; exact hm
  have g2 : q (oddA i) 0 = 0 := by rw [hsym]; exact ha
  have g3 : q (oddB i) 0 = 0 := by rw [hsym]; exact hb
  have g4 : q (oddB i) (oddA i) = 0 := by rw [hsym]; exact hab
  have g5 : q (pairSlot i) (oddB i) = 0 := by rw [hsym]; exact hbm
  have g6 : q (pairSlot i) (oddA i) = 0 := by rw [hsym]; exact ham
  obtain ⟨hs, hu⟩ := hU s u hsu
  rcases hsqa_U4 i s hs with rfl | rfl | rfl | rfl <;>
    rcases hsqa_U4 i u hu with rfl | rfl | rfl | rfl <;>
    simp only [hm, ha, hb, hab, hbm, ham, g1, g2, g3, g4, g5, g6, hdiag, ne_eq,
      not_true_eq_false] at hsu

/-- **Anti-diagonal stabilisers of a type-A datum** (any field; `SqQData l i q`, `SqNadm l i q`,
`q 0 m_i ≠ 0`, `q 0 a_i ≠ 0 ∨ q 0 b_i ≠ 0`): if the pull by the anti-diagonal pair
`parMu A B` (`A = (0, β₁, γ₁, 0)`, `B = (0, β₂, γ₂, 0)`, invertible) is a multiple of
`sqQuad l i q`, then `β₁ γ₂ = β₂ γ₁`. Row A of the `SqNadm` stratum; not O2-complete, not BHCC.
Project-local (Q18). -/
theorem eq_of_cubePull_sqQuad_parMu_anti {l lam : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q) (h0 : q 0 (pairSlot i) ≠ 0)
    (h1 : q 0 (oddA i) ≠ 0 ∨ q 0 (oddB i) ≠ 0) {A B : K × K × K × K}
    (hA : A.1 = 0 ∧ A.2.2.2 = 0) (hB : B.1 = 0 ∧ B.2.2.2 = 0) (hdA : gdet A ≠ 0)
    (hdB : gdet B ≠ 0) (h : cubePull (sqQuad l i q) (parMu A B) = C lam * sqQuad l i q) :
    A.2.1 * B.2.2.1 = B.2.1 * A.2.2.1 := by
  obtain ⟨t, ν, -, hrel, -, hq⟩ := hsqa_core hd hn hA hB hdA hdB h
  have hm := hq 0 (pairSlot i)
  simp only [oddScaleQ, hsqa_odd_0, hsqa_odd_m i, ↓reduceIte, one_mul] at hm
  have hν : ν = 1 := by
    have : (1 - ν) * q 0 (pairSlot i) = 0 := by linear_combination hm
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)).symm
  subst hν
  have ht : t = 1 := by
    rcases h1 with h1 | h1
    · have e := hq 0 (oddA i)
      simp only [oddScaleQ, hsqa_odd_0, hsqa_odd_a i, ↓reduceIte, one_mul] at e
      have : (t - 1) * q 0 (oddA i) = 0 := by linear_combination e
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h1)
    · have e := hq 0 (oddB i)
      simp only [oddScaleQ, hsqa_odd_0, hsqa_odd_b i, ↓reduceIte, one_mul] at e
      have : (t - 1) * q 0 (oddB i) = 0 := by linear_combination e
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h1)
  rw [hrel, ht, one_mul]

/-- **Anti-diagonal stabilisers of a row-B or aligned row-C datum** (any field; `SqQData l i q`,
`SqNadm l i q`, and `q 0 a_i = q 0 b_i = 0` or (`i` aligned and `q 0 m_i = 0`)): if the pull by
the anti-diagonal pair `parMu A B` is a multiple of `sqQuad l i q`, then
`(β₁ γ₂)² = (β₂ γ₁)²`. Rows B and aligned C of the `SqNadm` stratum; not O2-complete, not BHCC.
Project-local (Q18). -/
theorem sq_eq_of_cubePull_sqQuad_parMu_anti {l lam : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC' : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ q 0 (pairSlot i) = 0))
    {A B : K × K × K × K}
    (hA : A.1 = 0 ∧ A.2.2.2 = 0) (hB : B.1 = 0 ∧ B.2.2.2 = 0) (hdA : gdet A ≠ 0)
    (hdB : gdet B ≠ 0) (h : cubePull (sqQuad l i q) (parMu A B) = C lam * sqQuad l i q) :
    (A.2.1 * B.2.2.1) ^ 2 = (B.2.1 * A.2.2.1) ^ 2 := by
  obtain ⟨t, ν, -, hrel, hal, hq⟩ := hsqa_core hd hn hA hB hdA hdB h
  have ht : t ^ 2 = 1 := by
    rcases hBC' with ⟨ha, hb⟩ | ⟨hi, -⟩
    · have h0 := hsqa_c0_ne hd hn ha hb
      have hm := hq 0 (pairSlot i)
      simp only [oddScaleQ, hsqa_odd_0, hsqa_odd_m i, ↓reduceIte, one_mul] at hm
      have hν : ν = 1 := by
        have : (1 - ν) * q 0 (pairSlot i) = 0 := by linear_combination hm
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)).symm
      subst hν
      obtain ⟨σ, hσ, hab, -, -⟩ := hsqn_nadm_rel hd hn
      have hab0 : q (oddA i) (oddB i) ≠ 0 := by
        rw [hab]
        refine mul_ne_zero ?_ h0
        rcases hσ with rfl | rfl <;> norm_num
      have e := hq (oddA i) (oddB i)
      simp only [oddScaleQ, hsqa_odd_a i, hsqa_odd_b i, ↓reduceIte, one_mul] at e
      have : (t ^ 2 - 1) * q (oddA i) (oddB i) = 0 := by linear_combination e
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hab0)
    · exact hal hi
  rw [hrel]
  linear_combination (-(A.2.1 * B.2.2.1) ^ 2) * ht

/-! ### Odd-inversion pulls are never data of the kind -/

/-- One summand of a cube pullback by slot data that are anti-diagonal on `T` and diagonal off
`T`: the monomial `X_U` goes to a multiple of `X_{U ∆ T}`. -/
private theorem hsqa_summand (μ : Fin 8 → K × K × K × K) (T U : Finset (Fin 8))
    (hT : ∀ k ∈ T, (μ k).1 = 0 ∧ (μ k).2.2.2 = 0)
    (hD : ∀ k ∉ T, (μ k).2.1 = 0 ∧ (μ k).2.2.1 = 0) :
    (∏ k ∈ U, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ Uᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) =
      monomial (Multiaffine.squarefreeExponent (symmDiff U T))
        (∏ k, if k ∈ U then (if k ∈ T then (μ k).2.1 else (μ k).1)
          else (if k ∈ T then (μ k).2.2.1 else (μ k).2.2.2)) := by
  have e1 : (∏ k ∈ U, (C (μ k).1 * X k + C (μ k).2.1)) *
      ∏ k ∈ Uᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) =
      ∏ k, (if k ∈ U then C (μ k).1 * X k + C (μ k).2.1
        else C (μ k).2.2.1 * X k + C (μ k).2.2.2 : MvPolynomial (Fin 8) K) := by
    rw [← prod_mul_prod_compl U]
    congr 1
    · exact prod_congr rfl fun k hk ↦ by simp [hk]
    · exact prod_congr rfl fun k hk ↦ by simp [(mem_compl.mp hk)]
  have e2 : ∀ k, (if k ∈ U then C (μ k).1 * X k + C (μ k).2.1
      else C (μ k).2.2.1 * X k + C (μ k).2.2.2 : MvPolynomial (Fin 8) K) =
      C (if k ∈ U then (if k ∈ T then (μ k).2.1 else (μ k).1)
          else (if k ∈ T then (μ k).2.2.1 else (μ k).2.2.2)) *
        (if k ∈ symmDiff U T then X k else 1) := fun k ↦ by
    by_cases hU : k ∈ U <;> by_cases hk : k ∈ T
    · simp [hU, hk, mem_symmDiff, (hT k hk).1]
    · simp [hU, hk, mem_symmDiff, (hD k hk).1]
    · simp [hU, hk, mem_symmDiff, (hT k hk).2]
    · simp [hU, hk, mem_symmDiff, (hD k hk).2]
  rw [e1, prod_congr rfl fun k _ ↦ e2 k, prod_mul_distrib, ← map_prod, prod_ite_mem, univ_inter,
    Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

/-- Squarefree coefficients of a pullback by slot data anti-diagonal on `T`, diagonal off `T`,
with all surviving entries nonzero: a vanishing coefficient at `S` forces the coefficient of `P`
at `S ∆ T` to vanish. -/
private theorem hsqa_coeff_pull (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K)
    (T : Finset (Fin 8)) (hT : ∀ k ∈ T, (μ k).1 = 0 ∧ (μ k).2.2.2 = 0)
    (hD : ∀ k ∉ T, (μ k).2.1 = 0 ∧ (μ k).2.2.1 = 0)
    (hT' : ∀ k ∈ T, (μ k).2.1 ≠ 0 ∧ (μ k).2.2.1 ≠ 0)
    (hD' : ∀ k ∉ T, (μ k).1 ≠ 0 ∧ (μ k).2.2.2 ≠ 0) (S : Finset (Fin 8))
    (h : (cubePull P μ).coeff (Multiaffine.squarefreeExponent S) = 0) :
    P.coeff (Multiaffine.squarefreeExponent (symmDiff S T)) = 0 := by
  have hprod : ∀ U : Finset (Fin 8), (∏ k, if k ∈ U then (if k ∈ T then (μ k).2.1 else (μ k).1)
      else (if k ∈ T then (μ k).2.2.1 else (μ k).2.2.2)) ≠ 0 := fun U ↦
    prod_ne_zero_iff.mpr fun k _ ↦ by
      by_cases hU : k ∈ U <;> by_cases hk : k ∈ T <;> simp only [hU, hk, ↓reduceIte]
      · exact (hT' k hk).1
      · exact (hD' k hk).1
      · exact (hT' k hk).2
      · exact (hD' k hk).2
  unfold cubePull at h
  rw [coeff_sum, sum_eq_single (symmDiff S T)] at h
  · rw [mul_assoc, hsqa_summand μ T _ hT hD, C_mul_monomial, coeff_monomial,
      symmDiff_symmDiff_cancel_right, if_pos rfl] at h
    exact (mul_eq_zero.mp h).resolve_right (hprod _)
  · intro U _ hU
    rw [mul_assoc, hsqa_summand μ T _ hT hD, C_mul_monomial, coeff_monomial, if_neg]
    intro he
    apply hU
    rw [← Multiaffine.squarefreeExponent_injective he, symmDiff_symmDiff_cancel_right]
  · intro hn; exact absurd (mem_univ _) hn

private theorem hsqa_polyMA_XX {s t : Fin 8} (hst : s ≠ t) :
    PolyMA (X s * X t : MvPolynomial (Fin 8) K) := by
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {s, t}
  rwa [IntegrableSystems.CubeType.HomRedDecl.mono, prod_pair hst] at this

private theorem hsqa_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  rw [hsqn_homFace_uvw, mul_assoc]
  exact fun v ↦ (degreeOf_add_le v _ _).trans (max_le (hsqa_polyMA_XX (hsqn_u7 i) v)
    ((degreeOf_C_mul_le _ v l).trans (hsqa_polyMA_XX (hsqn_vw i) v)))

private theorem hsqa_polyMA_quadPoly (q : Fin 8 → Fin 8 → K) : PolyMA (quadPoly q) := by
  intro v
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun t _ ↦ ?_)
  split_ifs with h
  · exact (degreeOf_C_mul_le _ v _).trans (hsqa_polyMA_XX h.ne v)
  · simp

private theorem hsqa_F1 : ∀ i : Fin 9,
    ({sqU i, 7, 0, pairSlot i} : Finset (Fin 8)) ∩ sqFace i = {sqU i, 7} := by decide

private theorem hsqa_F2 : ∀ i : Fin 9,
    ({sqU i, 7, 0, pairSlot i} : Finset (Fin 8)) ∩ (sqFace i)ᶜ = {0, pairSlot i} := by decide

private theorem hsqa_G1 : ∀ i : Fin 9,
    ({sqU i, 7, oddA i, oddB i} : Finset (Fin 8)) ∩ sqFace i = {sqU i, 7} := by decide

private theorem hsqa_G2 : ∀ i : Fin 9,
    ({sqU i, 7, oddA i, oddB i} : Finset (Fin 8)) ∩ (sqFace i)ᶜ = {oddA i, oddB i} := by decide

private theorem hsqa_H : ∀ i : Fin 9,
    ({sqV i, sqW i} : Finset (Fin 8)) ≠ {sqU i, 7} := by decide

private theorem hsqa_F3 : ∀ i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)),
    (symmDiff ({sqU i, 7, 0, pairSlot i} : Finset (Fin 8)) {1, 2, 3, 7}).card = 6 := by decide

private theorem hsqa_G3 : ∀ i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)),
    (symmDiff ({sqU i, 7, oddA i, oddB i} : Finset (Fin 8)) {0, 4, 5, 6}).card = 6 := by decide

private theorem hsqa_coeff_sqQuad {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) {W W2 : Finset (Fin 8)} (h1 : W ∩ sqFace i = {sqU i, 7})
    (h2 : W ∩ (sqFace i)ᶜ = W2) :
    (sqQuad l i q).coeff (Multiaffine.squarefreeExponent W) =
      (quadPoly q).coeff (Multiaffine.squarefreeExponent W2) := by
  rw [sqQuad, HomRedFactor.coeff_mul_of_disjoint (hsqa_polyMA_homFace l i)
    (hsqa_polyMA_quadPoly q) (HomRedSqPull.vars_homFace_subset l i) (vars_quadPoly_subset_compl hd.2.2.2.1)
    disjoint_compl_right, if_pos (by rw [union_compl]; exact subset_univ _), h1, h2,
    hsqn_coeff_homFace]
  simp only [↓reduceIte, hsqa_H i, add_zero, one_mul]

omit [Field K] in
private theorem hsqa_parMu_ite (A B : K × K × K × K) (k : Fin 8) :
    parMu A B k = if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then B else A := by
  fin_cases k <;> rfl

private theorem hsqa_EO : ∀ k : Fin 8,
    k ∈ ({0, 4, 5, 6} : Finset (Fin 8)) ↔ k ∉ ({1, 2, 3, 7} : Finset (Fin 8)) := by decide

/-- The diagonal case of `not_sqQuad_of_oddInv_pull`: the even-pair entry vanishes. -/
private theorem hsqa_k2_diag {l₁ c α δ : K} {i₁ : Fin 9} {b : Fin 8 → Fin 8 → K}
    (hd₁ : SqQData l₁ i₁ b) (hc : c ≠ 0) (hα : α ≠ 0) (hδ : δ ≠ 0)
    (hi : i₁ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)))
    (hzero : ∀ S : Finset (Fin 8), S.card ≠ 4 →
      (cubePull (sqQuad l₁ i₁ b) (parMu (α, 0, 0, δ) (c * 0, c * δ, α, 0))).coeff
        (Multiaffine.squarefreeExponent S) = 0) :
    b 0 (pairSlot i₁) = 0 := by
  have e := hsqa_coeff_pull (sqQuad l₁ i₁ b) _ {1, 2, 3, 7}
    (fun k hk ↦ by simp [hsqa_parMu_ite, hk]) (fun k hk ↦ by simp [hsqa_parMu_ite, hk])
    (fun k hk ↦ by simp [hsqa_parMu_ite, hk, hc, hδ, hα])
    (fun k hk ↦ by simp [hsqa_parMu_ite, hk, hδ, hα])
    _ (hzero _ (by rw [hsqa_F3 i₁ hi]; omega))
  rwa [symmDiff_symmDiff_cancel_right, hsqa_coeff_sqQuad hd₁ (hsqa_F1 i₁) (hsqa_F2 i₁),
    coeff_quadPoly hd₁.2.1 (hsqn_ne_0m i₁)] at e

/-- The anti-diagonal case of `not_sqQuad_of_oddInv_pull`: the odd-pair entry vanishes. -/
private theorem hsqa_k2_anti {l₁ c β γ : K} {i₁ : Fin 9} {b : Fin 8 → Fin 8 → K}
    (hd₁ : SqQData l₁ i₁ b) (hc : c ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hi : i₁ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)))
    (hzero : ∀ S : Finset (Fin 8), S.card ≠ 4 →
      (cubePull (sqQuad l₁ i₁ b) (parMu (0, β, γ, 0) (c * γ, c * 0, 0, β))).coeff
        (Multiaffine.squarefreeExponent S) = 0) :
    b (oddA i₁) (oddB i₁) = 0 := by
  have hO : ∀ k : Fin 8, k ∉ ({0, 4, 5, 6} : Finset (Fin 8)) →
      k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := fun k hk ↦ by
    by_contra h'; exact hk ((hsqa_EO k).mpr h')
  have e := hsqa_coeff_pull (sqQuad l₁ i₁ b) _ {0, 4, 5, 6}
    (fun k hk ↦ by simp [hsqa_parMu_ite, (hsqa_EO k).mp hk])
    (fun k hk ↦ by simp [hsqa_parMu_ite, hO k hk])
    (fun k hk ↦ by simp [hsqa_parMu_ite, (hsqa_EO k).mp hk, hβ, hγ])
    (fun k hk ↦ by simp [hsqa_parMu_ite, hO k hk, hc, hβ, hγ])
    _ (hzero _ (by rw [hsqa_G3 i₁ hi]; omega))
  rwa [symmDiff_symmDiff_cancel_right, hsqa_coeff_sqQuad hd₁ (hsqa_G1 i₁) (hsqa_G2 i₁),
    coeff_quadPoly hd₁.2.1 (hsqn_oddA_ne i₁)] at e

/-- **Odd-inversion pulls are never data of the kind** (any field): if
`κ · cubePull (cubePull (sqQuad l₁ i₁ b) (oddInv c)) g = sqQuad l' i' q'` (`SqQData` on both
sides, `c ≠ 0`, `gdet g ≠ 0`, `κ ≠ 0`), then `i₁` is mixed and `b 0 m = 0` or `b a b = 0` (for
`i₁`). Row-A input of the `SqNadm` stratum; not O2-complete, not BHCC. Project-local (Q18). -/
theorem not_sqQuad_of_oddInv_pull {l₁ l' c κ : K} {i₁ i' : Fin 9} {b q' : Fin 8 → Fin 8 → K}
    {g : K × K × K × K} (hd₁ : SqQData l₁ i₁ b) (hc : c ≠ 0) (hg : gdet g ≠ 0) (hκ : κ ≠ 0)
    (hd' : SqQData l' i' q')
    (h : C κ * cubePull (cubePull (sqQuad l₁ i₁ b) (oddInv c)) (fun _ ↦ g) = sqQuad l' i' q') :
    i₁ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧
      (b 0 (pairSlot i₁) = 0 ∨ b (oddA i₁) (oddB i₁) = 0) := by
  have hR : PolyMA (sqQuad l₁ i₁ b) := polyMA_sqQuad l₁ i₁ hd₁.2.2.2.1
  rw [oddInv, ← hsqa_parMu_const g, cubePull_parMu_parMu hR] at h
  obtain ⟨α, β, γ, δ⟩ := g
  have hA1 : gmul ((1 : K), (0 : K), (0 : K), (1 : K)) (α, β, γ, δ) = (α, β, γ, δ) := by
    simp [gmul]
  have hB1 : gmul ((0 : K), c, (1 : K), (0 : K)) (α, β, γ, δ) = (c * γ, c * δ, α, β) := by
    simp [gmul]
  rw [hA1, hB1] at h
  have hB : gdet (c * γ, c * δ, α, β) ≠ 0 := by
    simp only [gdet] at hg ⊢
    intro h0
    apply hg
    have : c * (α * δ - β * γ) = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp this).resolve_left hc
  have hhom : (C κ * cubePull (sqQuad l₁ i₁ b)
      (parMu (α, β, γ, δ) (c * γ, c * δ, α, β))).IsHomogeneous 4 := by
    rw [h]; exact hsqn_isHomogeneous_sqQuad l' i' q'
  have hF := isHomogeneous_facePull_of_cubePull_sqQuad hd₁ hκ hg hB hhom
  obtain ⟨hgN, -, hal⟩ := nT_of_facePull_homFace_parMu hd₁.1 hg hB hF
  have hzero : ∀ S : Finset (Fin 8), S.card ≠ 4 →
      (cubePull (sqQuad l₁ i₁ b) (parMu (α, β, γ, δ) (c * γ, c * δ, α, β))).coeff
        (Multiaffine.squarefreeExponent S) = 0 := fun S hS ↦ by
    have e := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent S)) h
    simp only [coeff_C_mul] at e
    rw [(hsqn_isHomogeneous_sqQuad l' i' q').coeff_eq_zero (by rw [hsqn_degree_sqf]; exact hS)]
      at e
    exact (mul_eq_zero.mp e).resolve_left hκ
  simp only [gdet] at hg
  rcases hgN with ⟨hβ, hγ⟩ | ⟨hα, hδ⟩
  · simp only at hβ hγ
    subst hβ hγ
    have hα : α ≠ 0 := fun h0 ↦ hg (by rw [h0]; ring)
    have hδ : δ ≠ 0 := fun h0 ↦ hg (by rw [h0]; ring)
    have hi : i₁ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) := by
      by_contra hi
      exact hα ((hal hi).mp ⟨rfl, rfl⟩).2
    exact ⟨hi, Or.inl (hsqa_k2_diag hd₁ hc hα hδ hi hzero)⟩
  · simp only at hα hδ
    subst hα hδ
    have hβ : β ≠ 0 := fun h0 ↦ hg (by rw [h0]; ring)
    have hγ : γ ≠ 0 := fun h0 ↦ hg (by rw [h0]; ring)
    have hi : i₁ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) := by
      by_contra hi
      exact hβ ((hal hi).mpr ⟨by simp, rfl⟩).1
    exact ⟨hi, Or.inr (hsqa_k2_anti hd₁ hc hβ hγ hi hzero)⟩

/-! ### The row-A family is twist-closed -/

/-- **The row-A family**: members of the orbit family of `(l, i, q)` and their odd inversions
`cubePull R₁ (oddInv c)`, `c ≠ 0`. Project-local (Q18). -/
def rowAFamily (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  sqqFamily l i q R ∨ ∃ R₁ c, sqqFamily l i q R₁ ∧ c ≠ 0 ∧ R = cubePull R₁ (oddInv c)

/-- **The row-A family with square inversions**: members of the orbit family of `(l, i, q)` and
their odd inversions `cubePull R₁ (oddInv c)` with `c = ± s²`, `s ≠ 0` (the restricted family used
for rows B and aligned C). Project-local (Q18). -/
def rowAFamilySq (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) (R : MvPolynomial (Fin 8) K) :
    Prop :=
  sqqFamily l i q R ∨ ∃ R₁ c s, sqqFamily l i q R₁ ∧ s ≠ 0 ∧ (c = s ^ 2 ∨ c = -s ^ 2) ∧
    R = cubePull R₁ (oddInv c)

private theorem hsqa_rowA_of_sq {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    {R : MvPolynomial (Fin 8) K} (h : rowAFamilySq l i q R) : rowAFamily l i q R := by
  rcases h with h | ⟨R₁, c, s, hR₁, hs, hc, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨R₁, c, hR₁, ?_, rfl⟩
    rcases hc with rfl | rfl
    · exact pow_ne_zero 2 hs
    · exact neg_ne_zero.mpr (pow_ne_zero 2 hs)

private theorem hsqa_sqPerm_sqPerm : ∀ i : Fin 9, sqPerm (sqPerm i) = i := by decide

private theorem hsqa_rho_rho : ∀ s : Fin 8, Symmetry.gen 2 (Symmetry.gen 2 s) = s := by decide

private theorem hsqa_chi_rho (s : Fin 8) :
    (checkerboard (Symmetry.gen 2 s) : K) = checkerboard s := by
  fin_cases s <;> rfl

private theorem hsqa_chi_sq (s : Fin 8) : (checkerboard s : K) * checkerboard s = 1 := by
  fin_cases s <;> simp [checkerboard]

private theorem hsqa_chi_ne (s : Fin 8) : (checkerboard s : K) ≠ 0 := by
  rw [hsqn_chi_ite]; split_ifs <;> norm_num

/-- `SQQOrbit` is symmetric. -/
private theorem hsqa_orbit_symm {l l₂ : K} {i i₂ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l₂ i₂ b) : SQQOrbit l₂ i₂ b l i q := by
  obtain ⟨rfl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · refine ⟨rfl, r⁻¹, inv_ne_zero hr, Or.inl ⟨rfl, ?_⟩⟩
    funext s u; field_simp
  · refine ⟨rfl, r⁻¹, inv_ne_zero hr, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    funext s u
    have e0 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr
    have e1 := hsqa_chi_sq (K := K) s
    have e2 := hsqa_chi_sq (K := K) u
    linear_combination (-(checkerboard s * checkerboard s) * (checkerboard u * checkerboard u) *
      q s u) * e0 + (-(checkerboard u * checkerboard u) * q s u) * e1 + (-q s u) * e2
  · refine ⟨rfl, r⁻¹, inv_ne_zero hr,
      Or.inr (Or.inr (Or.inl ⟨(hsqa_sqPerm_sqPerm i).symm, ?_⟩))⟩
    funext s u; simp only [hsqa_rho_rho]; field_simp
  · refine ⟨rfl, r⁻¹, inv_ne_zero hr,
      Or.inr (Or.inr (Or.inr ⟨(hsqa_sqPerm_sqPerm i).symm, ?_⟩))⟩
    funext s u
    simp only [hsqa_rho_rho, hsqa_chi_rho]
    have e0 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr
    have e1 := hsqa_chi_sq (K := K) s
    have e2 := hsqa_chi_sq (K := K) u
    linear_combination (-(checkerboard s * checkerboard s) * (checkerboard u * checkerboard u) *
      q s u) * e0 + (-(checkerboard u * checkerboard u) * q s u) * e1 + (-q s u) * e2

/-- The stratum is preserved along `SQQOrbit`. -/
private theorem hsqa_nadm_orbit {l l₂ : K} {i i₂ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (h : SQQOrbit l i q l₂ i₂ b) (hn : SqNadm l i q) : SqNadm l₂ i₂ b := by
  by_contra hn'
  exact not_sqNadm_of_sqqOrbit (sqQData_of_sqqOrbit hd h) (hsqa_orbit_symm h) hn' hn

private theorem hsqa_rho_odd : ∀ i : Fin 9,
    (Symmetry.gen 2 (oddA (sqPerm i)) = oddA i ∧ Symmetry.gen 2 (oddB (sqPerm i)) = oddB i) ∨
      (Symmetry.gen 2 (oddA (sqPerm i)) = oddB i ∧ Symmetry.gen 2 (oddB (sqPerm i)) = oddA i) := by
  decide

/-- Type A is preserved along `SQQOrbit`. -/
private theorem hsqa_typeA_orbit {l l₂ : K} {i i₂ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l₂ i₂ b) (h0 : q 0 (pairSlot i) ≠ 0)
    (h1 : q 0 (oddA i) ≠ 0 ∨ q 0 (oddB i) ≠ 0) :
    b 0 (pairSlot i₂) ≠ 0 ∧ (b 0 (oddA i₂) ≠ 0 ∨ b 0 (oddB i₂) ≠ 0) := by
  have hχ : ∀ s u : Fin 8, (checkerboard s : K) * checkerboard u ≠ 0 := fun s u ↦
    mul_ne_zero (hsqa_chi_ne s) (hsqa_chi_ne u)
  obtain ⟨-, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨mul_ne_zero hr h0, h1.imp (mul_ne_zero hr) (mul_ne_zero hr)⟩
  · exact ⟨mul_ne_zero hr (mul_ne_zero (hχ _ _) h0),
      h1.imp (fun h ↦ mul_ne_zero hr (mul_ne_zero (hχ _ _) h))
        (fun h ↦ mul_ne_zero hr (mul_ne_zero (hχ _ _) h))⟩
  · simp only [hsqn_rho_zero, hsqn_rho_pair]
    refine ⟨mul_ne_zero hr h0, ?_⟩
    rcases hsqa_rho_odd i with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb]
    · exact h1.imp (mul_ne_zero hr) (mul_ne_zero hr)
    · exact h1.symm.imp (mul_ne_zero hr) (mul_ne_zero hr)
  · simp only [hsqn_rho_zero, hsqn_rho_pair]
    refine ⟨mul_ne_zero hr (mul_ne_zero (hχ _ _) h0), ?_⟩
    rcases hsqa_rho_odd i with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb]
    · exact h1.imp (fun h ↦ mul_ne_zero hr (mul_ne_zero (hχ _ _) h))
        (fun h ↦ mul_ne_zero hr (mul_ne_zero (hχ _ _) h))
    · exact h1.symm.imp (fun h ↦ mul_ne_zero hr (mul_ne_zero (hχ _ _) h))
        (fun h ↦ mul_ne_zero hr (mul_ne_zero (hχ _ _) h))

/-- Undoing the renaming of an odd inversion of an orbit member. -/
private theorem hsqa_cond_J {l l₁ c : K} {i i₁ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hb : SQQOrbit l i q l₁ i₁ b) (ε : Bool) :
    ∃ i₂ b₂, SQQOrbit l i q l₁ i₂ b₂ ∧
      cond ε (rename (Symmetry.gen 2) (cubePull (sqQuad l₁ i₁ b) (oddInv c)))
        (cubePull (sqQuad l₁ i₁ b) (oddInv c)) = cubePull (sqQuad l₁ i₂ b₂) (oddInv c) := by
  obtain ⟨i₂, b₂, hb₂, hsrc⟩ := hsqn_cond hd hb ε
  refine ⟨i₂, b₂, hb₂, ?_⟩
  cases ε
  · rw [Bool.cond_false] at hsrc ⊢
    rw [hsrc]
  · rw [Bool.cond_true] at hsrc ⊢
    rw [oddInv, ← cubePull_rename_gen_two
      (polyMA_sqQuad l₁ i₁ (sqQData_of_sqqOrbit hd hb).2.2.2.1), hsrc]

/-- The kind members of the row-A family: the twist of a sign-homogeneous common pull is a
common pull of a kind member or of an odd inversion of one. -/
private theorem hsqa_twist_kind [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) {R P P' : MvPolynomial (Fin 8) K} (hR : sqqFamily l i q R)
    (hRP : ComOrbit R P) (hsign : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) :
    ∃ R', rowAFamilySq l i q R' ∧ ComOrbit R' P' := by
  obtain ⟨l', i', b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨i'', b', hb', hsrc⟩ := hsqn_cond hd hb ε
  rw [hsrc] at hsign ht
  have hL := sqQData_of_sqqOrbit hd hb'
  have horb : SQQOrbit l i q l' i''
      fun s u ↦ sqSign i'' * (checkerboard s * checkerboard u * b' s u) :=
    sqqOrbit_smul (sqqOrbit_chi hb') (hsqn_sqSign_ne_zero i'')
  have hL'' := sqQData_of_sqqOrbit hd horb
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_sqQuad hL hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩ | ⟨hxy, -⟩
  · refine ⟨_, Or.inl ⟨l', i'', _, horb, rfl⟩, ?_⟩
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 4 * δ ^ 4 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hsqn_twist_C (twist_sqQuad l' i'' b')] at ht
    refine ⟨κ * (α ^ 4 * δ ^ 4), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_sqQuad l' i'' hL''.2.2.2.1)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · refine ⟨_, Or.inl ⟨l', i'', _, horb, rfl⟩, ?_⟩
    subst h1 h2
    simp only [gdet, zero_mul, zero_sub, ne_eq, neg_eq_zero] at hg
    have hc : β ^ 4 * γ ^ 4 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hsqn_twist_C (twist_antiSqQuad l' i'' hL.2.2.2.1)] at ht
    refine ⟨κ * (β ^ 4 * γ ^ 4), mul_ne_zero hκ hc, false, (0, 1, 1, 0), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_sqQuad_anti l' i'' hL''.2.1 hL''.2.2.1 hL''.2.2.2.1 1 1]
    simp only [one_pow, mul_one, map_one, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · have hg0 := hg
    simp only [gdet] at hg
    have hy : β * γ ≠ 0 := fun h ↦ hg (by linear_combination hxy - 2 * h)
    have hx : α * δ ≠ 0 := fun h ↦ hg (by linear_combination 2 * h - hxy)
    have hα : α ≠ 0 := left_ne_zero_of_mul hx
    have hγ : γ ≠ 0 := right_ne_zero_of_mul hy
    have hS : PolyMA (sqQuad l' i'' b') := polyMA_sqQuad l' i'' hL.2.2.2.1
    have hCP : PolyMA (C κ * cubePull (sqQuad l' i'' b') (fun _ ↦ (α, β, γ, δ))) := by
      rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
    have htw := twist_evalP_eq_evalP_cubePull hCP checkerboard
    change _ = evalP (cubePull _ checkerMu) at htw
    rw [cubePull_C_mul, cubePull_checkerMu_const hS hα hγ hxy, ← mul_assoc, ← C_mul] at htw
    rw [htw] at ht
    refine ⟨cubePull (sqQuad l' i'' b') (oddInv ((α / γ) ^ 2)),
      Or.inr ⟨_, _, α / γ, ⟨l', i'', b', hb', rfl⟩, div_ne_zero hα hγ, Or.inl rfl, rfl⟩,
      κ * (γ / α) ^ 4, mul_ne_zero hκ (pow_ne_zero _ (div_ne_zero hγ hα)), false,
      (α, β, γ, δ), hg0, ?_⟩
    rw [Bool.cond_false]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

/-- Sign-homogeneity as a pullback identity (infinite field; the proof of
`CubeTypeN2SquareTwist.cubePull_neg_of_signHom`, which is not imported here). -/
private theorem hsqa_cubePull_neg [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : SignHom (evalP P)) : ∃ ε : K, cubePull P (fun _ ↦ ((-1 : K), 0, 0, 1)) = C ε * P := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, MvPolynomial.funext fun x ↦ ?_⟩
  have h1 := congrFun (twist_evalP_eq_evalP_cubePull hP (fun _ ↦ (-1 : K))) x
  simp only [twist] at h1
  have h2 := hε x
  simp only [neg_one_mul] at h1
  rw [h2] at h1
  simp only [evalP] at h1
  rw [← h1, eval_mul, eval_C]

private theorem hsqa_checkerMu :
    (checkerMu : Fin 8 → K × K × K × K) = parMu (1, 0, 0, 1) (-1, 0, 0, 1) := by
  funext k; fin_cases k <;> simp [checkerMu, checkerboard, parMu]

private theorem hsqa_odd_scale (R : MvPolynomial (Fin 8) K) (A B : K × K × K × K) (σ : K) :
    cubePull R (parMu A (gscale σ B)) = C (σ ^ 4) * cubePull R (parMu A B) := by
  have e : parMu A (gscale σ B) = fun k ↦
      gscale (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then σ else 1) (parMu A B k) := by
    funext k; fin_cases k <;> simp [parMu, gscale]
  have hp : ∏ k : Fin 8, (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then σ else 1) = σ ^ 4 := by
    simp [Fin.prod_univ_eight]; ring
  rw [e, cubePull_scale_slots, hp]

private theorem hsqa_scalar_pull {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x y : K) :
    cubePull R (parMu (x, 0, 0, x) (y, 0, 0, y)) = C (x ^ 4 * y ^ 4) * R := by
  have e : parMu (x, 0, 0, x) (y, 0, 0, y) = fun k ↦
      ((if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then y else x), (0 : K), (0 : K),
        (if k ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then y else x)) := by
    funext k; fin_cases k <;> simp [parMu]
  rw [e, cubePull_scalar_all hR]
  congr 2
  simp [Fin.prod_univ_eight]; ring

private theorem hsqa_oddScale_neg_one (b : Fin 8 → Fin 8 → K) :
    oddScaleQ (-1) b = fun s t ↦ checkerboard s * checkerboard t * b s t := by
  funext s t
  simp only [oddScaleQ, hsqn_chi_ite]

/-- The odd inversions in the row-A family: the twist of a sign-homogeneous common pull is a
common pull of a family member (type A forces the anti-diagonal stabiliser to be trivial). -/
private theorem hsqa_twist_J [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q) (h0 : q 0 (pairSlot i) ≠ 0)
    (h1 : q 0 (oddA i) ≠ 0 ∨ q 0 (oddB i) ≠ 0) {R₁ P P' : MvPolynomial (Fin 8) K} {c : K}
    (hR₁ : sqqFamily l i q R₁) (hc : c ≠ 0) (hRP : ComOrbit (cubePull R₁ (oddInv c)) P)
    (hPMA : PolyMA P) (hsign : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) :
    ∃ R', rowAFamily l i q R' ∧ ComOrbit R' P' := by
  have : Infinite K := CharZero.infinite K
  obtain ⟨l₁, i₁, b, hb, rfl⟩ := hR₁
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨i₂, b₂, hb₂, hsrc⟩ := hsqa_cond_J (c := c) hd hb ε
  rw [hsrc] at hPMA hsign ht
  have hd₂ := sqQData_of_sqqOrbit hd hb₂
  have hn₂ := hsqa_nadm_orbit hd hb₂ hn
  obtain ⟨h0₂, h1₂⟩ := hsqa_typeA_orbit hb₂ h0 h1
  have hR₂ : PolyMA (sqQuad l₁ i₂ b₂) := polyMA_sqQuad l₁ i₂ hd₂.2.2.2.1
  obtain ⟨α, β, γ, δ⟩ := g
  have hg1 : gmul (α, β, γ, δ) (1, 0, 0, 1) = (α, β, γ, δ) := by simp [gmul]
  have h1g : gmul (1, 0, 0, 1) (α, β, γ, δ) = (α, β, γ, δ) := by simp [gmul]
  have hP : cubePull (cubePull (sqQuad l₁ i₂ b₂) (oddInv c)) (fun _ ↦ (α, β, γ, δ)) =
      cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (c * γ, c * δ, α, β)) := by
    rw [oddInv, ← hsqa_parMu_const (α, β, γ, δ), cubePull_parMu_parMu hR₂, h1g]
    congr 3
    simp [gmul]
  rw [hP] at hPMA hsign ht
  -- the sign-homogeneity identity
  obtain ⟨ε', hε'⟩ := hsqa_cubePull_neg hPMA hsign
  rw [cubePull_C_mul, ← hsqa_parMu_const ((-1 : K), 0, 0, 1), cubePull_parMu_parMu hR₂] at hε'
  have e2 := congrArg (fun P ↦ cubePull P (parMu (gadj (α, β, γ, δ))
    (gadj ((c * γ, c * δ, α, β) : K × K × K × K)))) hε'
  simp only [cubePull_C_mul] at e2
  rw [cubePull_parMu_parMu hR₂, cubePull_parMu_parMu hR₂, gmul_gadj, gmul_gadj,
    hsqa_scalar_pull hR₂] at e2
  have hM1 : gmul (gmul (α, β, γ, δ) (-1, 0, 0, 1)) (gadj (α, β, γ, δ)) =
      (-(α * δ + β * γ), 2 * (α * β), -(2 * (γ * δ)), α * δ + β * γ) := by
    simp only [gmul, gadj, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hM2 : gmul (gmul ((c * γ, c * δ, α, β) : K × K × K × K) (-1, 0, 0, 1))
      (gadj ((c * γ, c * δ, α, β) : K × K × K × K)) =
      (-(c * (α * δ + β * γ)), 2 * (c ^ 2 * (γ * δ)), -(2 * (α * β)), c * (α * δ + β * γ)) := by
    simp only [gmul, gadj, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  simp only [← mul_assoc, ← C_mul] at e2
  rw [hM1, hM2] at e2
  have hstab := hsqa_cancel hκ e2
  have hg' : α * δ - β * γ ≠ 0 := by simpa [gdet] using hg
  have hM1d : gdet ((-(α * δ + β * γ), 2 * (α * β), -(2 * (γ * δ)), α * δ + β * γ) :
      K × K × K × K) ≠ 0 := by
    simp only [gdet]
    intro h
    apply hg'
    have : (α * δ - β * γ) ^ 2 = 0 := by linear_combination -h
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hM2d : gdet ((-(c * (α * δ + β * γ)), 2 * (c ^ 2 * (γ * δ)), -(2 * (α * β)),
      c * (α * δ + β * γ)) : K × K × K × K) ≠ 0 := by
    simp only [gdet]
    intro h
    apply hg'
    have : (c * (α * δ - β * γ)) ^ 2 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left hc
  have hF := isHomogeneous_facePull_of_cubePull_sqQuad hd₂ one_ne_zero hM1d hM2d
    (by rw [C_1, one_mul, hstab]; exact (hsqn_isHomogeneous_sqQuad _ _ _).C_mul _)
  obtain ⟨hM1N, -, -⟩ := nT_of_facePull_homFace_parMu hd₂.1 hM1d hM2d hF
  -- the twist
  have htw := twist_evalP_eq_evalP_cubePull hPMA checkerboard
  change _ = evalP (cubePull _ checkerMu) at htw
  rw [hsqa_checkerMu, cubePull_C_mul, cubePull_parMu_parMu hR₂, hg1] at htw
  have hBD : gmul ((c * γ, c * δ, α, β) : K × K × K × K) (-1, 0, 0, 1) =
      (-(c * γ), c * δ, -α, β) := by simp [gmul]
  rw [hBD] at htw
  rw [htw] at ht
  have hclose : ∀ (σ ν : K) (X : K × K × K × K) (R₃ : MvPolynomial (Fin 8) K), σ ≠ 0 →
      ν ≠ 0 → rowAFamily l i q R₃ → (-(c * γ), c * δ, -α, β) = gscale σ X →
      cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) X) =
        C ν * cubePull R₃ (fun _ ↦ (α, β, γ, δ)) →
      ∃ R', rowAFamily l i q R' ∧ ComOrbit R' P' := by
    intro σ ν X R₃ hσ hν hR₃ hX hpull
    refine ⟨R₃, hR₃, κ * σ ^ 4 * ν, mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 4 hσ)) hν, false,
      (α, β, γ, δ), hg, ?_⟩
    rw [Bool.cond_false]
    rw [hX, hsqa_odd_scale, hpull] at ht
    simp only [← mul_assoc, ← C_mul] at ht
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  simp only at hM1N
  rcases hM1N with ⟨hab, hgd⟩ | ⟨hs', hs⟩
  · -- `M₁` diagonal: `g` is diagonal or anti-diagonal; the twist is the odd inversion by `-c`
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hab' : α * β = 0 := (mul_eq_zero.mp hab).resolve_left h2
    have hgd' : γ * δ = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hgd)).resolve_left h2
    have hpullJ : cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (gmul (0, -c, 1, 0) (α, β, γ, δ)))
        = C 1 * cubePull (cubePull (sqQuad l₁ i₂ b₂) (oddInv (-c))) (fun _ ↦ (α, β, γ, δ)) := by
      rw [C_1, one_mul, oddInv, ← hsqa_parMu_const (α, β, γ, δ), cubePull_parMu_parMu hR₂, h1g]
    have hmem : rowAFamily l i q (cubePull (sqQuad l₁ i₂ b₂) (oddInv (-c))) :=
      Or.inr ⟨_, -c, ⟨l₁, i₂, b₂, hb₂, rfl⟩, neg_ne_zero.mpr hc, rfl⟩
    rcases mul_eq_zero.mp hab' with hα | hβ
    · have hβ : β ≠ 0 := fun h ↦ hg' (by rw [hα, h]; ring)
      have hγ : γ ≠ 0 := fun h ↦ hg' (by rw [hα, h]; ring)
      have hδ : δ = 0 := (mul_eq_zero.mp hgd').resolve_left hγ
      subst hα hδ
      refine hclose 1 1 _ _ one_ne_zero one_ne_zero hmem ?_ hpullJ
      simp only [gscale, gmul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · have hα : α ≠ 0 := fun h ↦ hg' (by rw [hβ, h]; ring)
      have hδ : δ ≠ 0 := fun h ↦ hg' (by rw [hβ, h]; ring)
      have hγ : γ = 0 := (mul_eq_zero.mp hgd').resolve_right hδ
      subst hβ hγ
      refine hclose (-1) 1 _ _ (by norm_num) one_ne_zero hmem ?_ hpullJ
      simp only [gscale, gmul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
  · -- `M₁` anti-diagonal: type A forces `(αβ)² = (cγδ)²`
    have hs0 : α * δ + β * γ = 0 := hs
    have hx : α * δ ≠ 0 := fun h ↦ hg' (by linear_combination 2 * h - hs0)
    have hy : β * γ ≠ 0 := fun h ↦ hg' (by linear_combination hs0 - 2 * h)
    have hα : α ≠ 0 := left_ne_zero_of_mul hx
    have hδ : δ ≠ 0 := right_ne_zero_of_mul hx
    have hβ : β ≠ 0 := left_ne_zero_of_mul hy
    have hγ : γ ≠ 0 := right_ne_zero_of_mul hy
    have key := eq_of_cubePull_sqQuad_parMu_anti hd₂ hn₂ h0₂ h1₂
      (A := (-(α * δ + β * γ), 2 * (α * β), -(2 * (γ * δ)), α * δ + β * γ))
      (B := (-(c * (α * δ + β * γ)), 2 * (c ^ 2 * (γ * δ)), -(2 * (α * β)), c * (α * δ + β * γ)))
      ⟨by simp only [hs0, neg_zero], hs0⟩ ⟨by simp only [hs0, mul_zero, neg_zero],
        by simp only [hs0, mul_zero]⟩ hM1d hM2d hstab
    simp only at key
    have hsq : (α * β - c * γ * δ) * (α * β + c * γ * δ) = 0 := by
      have h4 : (4 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h4
      linear_combination -key
    rcases mul_eq_zero.mp hsq with hm | hp
    · -- `αβ = cγδ`: the twist is a common pull of the checkerboard datum
      have hα2 : α ^ 2 = -(c * γ ^ 2) := by
        apply mul_left_cancel₀ hβ
        linear_combination α * hm + c * γ * hs0
      have hchi : SQQOrbit l i q l₁ i₂ fun s u ↦ checkerboard s * checkerboard u * b₂ s u :=
        sqqOrbit_chi hb₂
      have eD : cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (-α, -β, γ, δ)) =
          cubePull (cubePull (sqQuad l₁ i₂ b₂) (parMu (1, 0, 0, 1) (-1, 0, 0, 1)))
            (fun _ ↦ (α, β, γ, δ)) := by
        rw [← hsqa_parMu_const (α, β, γ, δ), cubePull_parMu_parMu hR₂, h1g,
          show gmul ((-1 : K), 0, 0, 1) (α, β, γ, δ) = (-α, -β, γ, δ) by simp [gmul]]
      have hpullD : ∃ ν : K, ν ≠ 0 ∧
          cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (-α, -β, γ, δ)) =
            C ν * cubePull (sqQuad l₁ i₂ fun s u ↦ checkerboard s * checkerboard u * b₂ s u)
              (fun _ ↦ (α, β, γ, δ)) := by
        rw [eD, ← hsqa_oddScale_neg_one]
        by_cases hi : i₂ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))
        · rw [cubePull_sqQuad_diag_mixed hd₂ hi, cubePull_C_mul]
          exact ⟨-1, by norm_num, rfl⟩
        · rw [cubePull_sqQuad_diag_aligned hd₂ hi (by norm_num : (-1 : K) ≠ 0), cubePull_C_mul]
          refine ⟨(-1) ^ 2, by norm_num, ?_⟩
          congr 3
          norm_num
      obtain ⟨ν, hν, hpull⟩ := hpullD
      refine hclose (-α / γ) ν _ _ (div_ne_zero (neg_ne_zero.mpr hα) hγ) hν
        (Or.inl ⟨l₁, i₂, _, hchi, rfl⟩) ?_ hpull
      simp only [gscale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;>
        first
          | linear_combination hα2 | linear_combination -hα2
          | linear_combination hm | linear_combination -hm
          | linear_combination hs0 | linear_combination -hs0
    · -- `αβ = -cγδ`: the twist is a common pull of the datum itself
      have hα2 : α ^ 2 = c * γ ^ 2 := by
        apply mul_left_cancel₀ hβ
        linear_combination α * hp - c * γ * hs0
      refine hclose (-α / γ) 1 (α, β, γ, δ) _ (div_ne_zero (neg_ne_zero.mpr hα) hγ) one_ne_zero
        (Or.inl ⟨l₁, i₂, b₂, hb₂, rfl⟩) ?_ (by rw [C_1, one_mul, hsqa_parMu_const])
      simp only [gscale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;>
        first
          | linear_combination hα2 | linear_combination -hα2
          | linear_combination hp | linear_combination -hp
          | linear_combination hs0 | linear_combination -hs0

/-- **The row-A family is twist-closed** (characteristic zero; `SqQData l i q`, `SqNadm l i q`,
type A: `q 0 m_i ≠ 0` and `q 0 a_i ≠ 0 ∨ q 0 b_i ≠ 0`). Row A of the `SqNadm` stratum; not
O2-complete, not BHCC. Project-local (Q18). -/
theorem twistClosed_rowAFamily [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q) (h0 : q 0 (pairSlot i) ≠ 0)
    (h1 : q 0 (oddA i) ≠ 0 ∨ q 0 (oddB i) ≠ 0) : TwistClosed (rowAFamily l i q) := by
  intro R P P' hR hRP hPMA hsign _ ht
  rcases hR with hR | ⟨R₁, c, hR₁, hc, rfl⟩
  · obtain ⟨R', hR', hc'⟩ := hsqa_twist_kind hd hR hRP hsign ht
    exact ⟨R', hsqa_rowA_of_sq hR', hc'⟩
  · exact hsqa_twist_J hd hn h0 h1 hR₁ hc hRP hPMA hsign ht

/-! ### Row A: the witness-free iff -/

/-- On the stratum the complementary datum is `σ` times the datum, as functions. -/
private theorem hsqa_compData_nadm {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q) :
    ∃ σ : K, σ ≠ 0 ∧ compData i q = fun s t ↦ σ * q s t := by
  obtain ⟨-, hsym, hdiag, hU, -⟩ := hd
  have hA := antiQuadOn_eq_quadPoly_compData hsym hU
  have key : ∃ σ : K, σ ≠ 0 ∧ ∀ x y, x ≠ y → compData i q x y = σ * q x y := by
    rcases hn.2 with h | h <;> rw [hA] at h
    · refine ⟨1, one_ne_zero, fun x y hxy ↦ ?_⟩
      have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {x, y})) h
      simpa only [coeff_quadPoly (compData_symm i q) hxy, coeff_quadPoly hsym hxy, one_mul]
        using this
    · refine ⟨-1, by norm_num, fun x y hxy ↦ ?_⟩
      have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {x, y})) h
      simpa only [coeff_neg, coeff_quadPoly (compData_symm i q) hxy, coeff_quadPoly hsym hxy,
        neg_one_mul] using this
  obtain ⟨σ, hσ, hc⟩ := key
  refine ⟨σ, hσ, funext fun x ↦ funext fun y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp [compData, hdiag]
  · exact hc x y hxy

/-- An orbit of a nonzero multiple of the datum is an orbit of the datum. -/
private theorem hsqa_orbit_of_smul {l l' σ : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hσ : σ ≠ 0) (h : SQQOrbit l i (fun s t ↦ σ * q s t) l' i' b) : SQQOrbit l i q l' i' b := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, r * σ, mul_ne_zero hr hσ, Or.inl ⟨rfl, by funext s u; ring⟩⟩
  · exact ⟨hl, r * σ, mul_ne_zero hr hσ, Or.inr (Or.inl ⟨rfl, by funext s u; ring⟩)⟩
  · exact ⟨hl, r * σ, mul_ne_zero hr hσ, Or.inr (Or.inr (Or.inl ⟨rfl, by funext s u; ring⟩))⟩
  · exact ⟨hl, r * σ, mul_ne_zero hr hσ, Or.inr (Or.inr (Or.inr ⟨rfl, by funext s u; ring⟩))⟩

/-- **On the stratum the inverted orbit is the orbit** (any field; `SqQData l i q`,
`SqNadm l i q`): `SQQOrbitInv l i q l' i' b` implies `SQQOrbit l i q l' i' b`. Project-local
(Q18); not O2-complete, not BHCC. -/
theorem sqqOrbit_of_sqqOrbitInv_of_nadm {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q) (h : SQQOrbitInv l i q l' i' b) :
    SQQOrbit l i q l' i' b := by
  rcases h with h | h
  · exact h
  · obtain ⟨σ, hσ, hc⟩ := hsqa_compData_nadm hd hn
    rw [hsqn_inv_of_nadm hn, hc] at h
    exact hsqa_orbit_of_smul hσ h

/-- **Row A: a declared equivalence lands in the orbit** (characteristic zero; `SqQData l i q`,
`SqNadm l i q`, type A: `q 0 m_i ≠ 0` and `q 0 a_i ≠ 0 ∨ q 0 b_i ≠ 0`; `SqQData l' i' q'`; no
witness hypothesis). Row A of the `SqNadm` stratum; not O2-complete, not BHCC. Project-local
(Q18). -/
theorem sqqOrbit_of_u0DeclEquiv_rowA [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q) (hn : SqNadm l i q)
    (h0 : q 0 (pairSlot i) ≠ 0) (h1 : q 0 (oddA i) ≠ 0 ∨ q 0 (oddB i) ≠ 0)
    (hd' : SqQData l' i' q')
    (h : U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q'))) :
    SQQOrbit l i q l' i' q' := by
  have : Infinite K := CharZero.infinite K
  have hMA : ∀ R, rowAFamily l i q R → PolyMA R := fun R hR ↦ by
    rcases hR with hR | ⟨R₁, c, -, -, rfl⟩
    · exact polyMA_of_sqqFamily hd R hR
    · exact polyMA_cubePull _ _
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv hMA (twistClosed_rowAFamily hd hn h0 h1)
    (Or.inl ⟨l, i, q, sqqOrbit_refl l i q, rfl⟩) h
  rcases hR with hR | ⟨R₁, c, hR₁, hc0, rfl⟩
  · exact sqqOrbit_of_sqqOrbitInv_of_nadm hd hn (hsqn_orbitInv_of_comOrbit hd hd' hR hc)
  · exfalso
    obtain ⟨l₁, i₁, b, hb, rfl⟩ := hR₁
    obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
    obtain ⟨i₂, b₂, hb₂, hsrc⟩ := hsqa_cond_J (c := c) hd hb ε
    rw [hsrc] at hE
    have hd₂ := sqQData_of_sqqOrbit hd hb₂
    have hn₂ := hsqa_nadm_orbit hd hb₂ hn
    obtain ⟨h0₂, -⟩ := hsqa_typeA_orbit hb₂ h0 h1
    obtain ⟨-, hz⟩ := not_sqQuad_of_oddInv_pull hd₂ hc0 hg hκ hd' hE.symm
    obtain ⟨σ, hσ, hab, -, -⟩ := hsqn_nadm_rel hd₂ hn₂
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    rcases hz with hz | hz
    · exact h0₂ hz
    · rw [hab] at hz
      exact mul_ne_zero hσ0 h0₂ hz

/-- **Row A: the declared class is the orbit, witness-free** (characteristic zero;
`SqQData l i q`, `SqNadm l i q`, type A: `q 0 m_i ≠ 0` and `q 0 a_i ≠ 0 ∨ q 0 b_i ≠ 0`;
`SqQData l' i' q'`; no witness hypothesis): `sqQuad l i q ~ sqQuad l' i' q'` under `U0DeclEquiv`
iff `SQQOrbit l i q l' i' q'`. Row A of the `SqNadm` stratum; one kind of reducible quartic; not
O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_sqQuad_rowA_iff [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q) (hn : SqNadm l i q)
    (h0 : q 0 (pairSlot i) ≠ 0) (h1 : q 0 (oddA i) ≠ 0 ∨ q 0 (oddB i) ≠ 0)
    (hd' : SqQData l' i' q') :
    U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q')) ↔
      SQQOrbit l i q l' i' q' :=
  ⟨sqqOrbit_of_u0DeclEquiv_rowA hd hn h0 h1 hd', u0DeclEquiv_of_sqqOrbit hd⟩

end RowA

/-! ## Project-local Mathlib supplement — rows B and aligned C of the stratum: the upper bound -/

section RowBC

open IntegrableSystems.CubeType.HomRedSqStab

private theorem hsqb_oddScale_mul (d d' : K) (q : Fin 8 → Fin 8 → K) :
    oddScaleQ d (oddScaleQ d' q) = oddScaleQ (d * d') q := by
  funext s t
  simp only [oddScaleQ]
  split_ifs <;> ring

private theorem hsqb_oddScale_one (q : Fin 8 → Fin 8 → K) : oddScaleQ 1 q = q := by
  funext s t
  simp only [oddScaleQ]
  split_ifs <;> ring

private theorem hsqb_rho_O : ∀ s : Fin 8,
    Symmetry.gen 2 s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) ↔ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := by
  decide

private theorem hsqb_perm_M : ∀ i : Fin 9,
    sqPerm i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ↔ i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) := by
  decide

/-- Orbits preserve mixedness. -/
private theorem hsqb_orbit_M {l l₂ : K} {i i₂ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l₂ i₂ b) :
    i₂ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ↔ i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) := by
  obtain ⟨-, r, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · exact Iff.rfl
  · exact Iff.rfl
  · exact hsqb_perm_M i
  · exact hsqb_perm_M i

/-- An orbit of the checkerboard datum is an orbit of the datum. -/
private theorem hsqb_orbit_of_chi {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i (fun s t ↦ checkerboard s * checkerboard t * q s t) l' i' b) :
    SQQOrbit l i q l' i' b := by
  obtain ⟨hl, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨hl, r, hr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · refine ⟨hl, r, hr, Or.inl ⟨rfl, ?_⟩⟩
    funext s u
    have e1 := hsqa_chi_sq (K := K) s
    have e2 := hsqa_chi_sq (K := K) u
    linear_combination (r * q s u * (checkerboard u * checkerboard u)) * e1 + r * q s u * e2
  · refine ⟨hl, r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
    funext s u
    simp only [hsqa_chi_rho]
  · refine ⟨hl, r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
    funext s u
    simp only [hsqa_chi_rho]
    have e1 := hsqa_chi_sq (K := K) s
    have e2 := hsqa_chi_sq (K := K) u
    linear_combination (r * q (Symmetry.gen 2 s) (Symmetry.gen 2 u) *
      (checkerboard u * checkerboard u)) * e1 + r * q (Symmetry.gen 2 s) (Symmetry.gen 2 u) * e2

/-- Odd scaling commutes with the orbit. -/
private theorem hsqb_orbit_oddScale {l l' : K} {i i' : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l' i' b) (l₂ d : K) :
    SQQOrbit l₂ i (oddScaleQ d q) l₂ i' (oddScaleQ d b) := by
  obtain ⟨-, r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨rfl, r, hr, Or.inl ⟨rfl, by funext s u; simp only [oddScaleQ]; ring⟩⟩
  · exact ⟨rfl, r, hr, Or.inr (Or.inl ⟨rfl, by funext s u; simp only [oddScaleQ]; ring⟩)⟩
  · refine ⟨rfl, r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
    funext s u
    simp only [oddScaleQ, if_congr (hsqb_rho_O s) rfl rfl, if_congr (hsqb_rho_O u) rfl rfl]
    ring
  · refine ⟨rfl, r, hr, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
    funext s u
    simp only [oddScaleQ, if_congr (hsqb_rho_O s) rfl rfl, if_congr (hsqb_rho_O u) rfl rfl]
    ring

/-- The row hypothesis is preserved along orbits. -/
private theorem hsqb_BC_orbit {l l₂ : K} {i i₂ : Fin 9} {q b : Fin 8 → Fin 8 → K}
    (h : SQQOrbit l i q l₂ i₂ b)
    (hBC : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ q 0 (pairSlot i) = 0)) :
    (b 0 (oddA i₂) = 0 ∧ b 0 (oddB i₂) = 0) ∨
      (i₂ ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ b 0 (pairSlot i₂) = 0) := by
  have hM := hsqb_orbit_M h
  rcases hBC with ⟨ha, hb⟩ | ⟨hi, hm⟩
  · left
    obtain ⟨-, r, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · simp only [ha, hb, mul_zero, and_self]
    · simp only [ha, hb, mul_zero, and_self]
    · simp only [hsqn_rho_zero]
      rcases hsqa_rho_odd i with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb] <;>
        simp only [ha, hb, mul_zero, and_self]
    · simp only [hsqn_rho_zero]
      rcases hsqa_rho_odd i with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb] <;>
        simp only [ha, hb, mul_zero, and_self]
  · right
    refine ⟨fun h' ↦ hi (hM.mp h'), ?_⟩
    obtain ⟨-, r, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · simp only [hm, mul_zero]
    · simp only [hm, mul_zero]
    · simp only [hsqn_rho_zero, hsqn_rho_pair, hm, mul_zero]
    · simp only [hsqn_rho_zero, hsqn_rho_pair, hm, mul_zero]

private theorem hsqb_ne_am : ∀ i : Fin 9, oddA i ≠ pairSlot i := by decide

private theorem hsqb_ne_bm : ∀ i : Fin 9, oddB i ≠ pairSlot i := by decide

private theorem hsqb_sd_ab : ∀ i : Fin 9, (sqFace i)ᶜ \ {oddA i, oddB i} = {0, pairSlot i} := by
  decide

private theorem hsqb_sd_am : ∀ i : Fin 9, (sqFace i)ᶜ \ {oddA i, pairSlot i} = {0, oddB i} := by
  decide

private theorem hsqb_sd_bm : ∀ i : Fin 9, (sqFace i)ᶜ \ {oddB i, pairSlot i} = {0, oddA i} := by
  decide

/-- The stratum from the three complement relations. -/
private theorem hsqb_nadm_of_rel {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hl : l = 1 ∨ l = -1) (hsym : ∀ s t, q s t = q t s)
    (hU : ∀ s t, q s t ≠ 0 → s ∉ sqFace i ∧ t ∉ sqFace i) {σ : K} (hσ : σ = 1 ∨ σ = -1)
    (r1 : q (oddA i) (oddB i) = σ * q 0 (pairSlot i))
    (r2 : q (oddB i) (pairSlot i) = σ * q 0 (oddA i))
    (r3 : q (oddA i) (pairSlot i) = σ * q 0 (oddB i)) : SqNadm l i q := by
  refine ⟨hl, ?_⟩
  rw [antiQuadOn_eq_quadPoly_compData hsym hU, hsqn_quadPoly_six (compData_supp i q),
    hsqn_quadPoly_six hU,
    compData_of_pair hsym (hsqn_zero_mem i) (hsqn_oddA_mem i) (hsqn_ne_0a i) (hsqn_sd_0a i),
    compData_of_pair hsym (hsqn_zero_mem i) (hsqn_oddB_mem i) (hsqn_ne_0b i) (hsqn_sd_0b i),
    compData_of_pair hsym (hsqn_zero_mem i) (hsqn_pair_mem i) (hsqn_ne_0m i) (hsqn_sd_0m i),
    compData_of_pair hsym (hsqn_oddA_mem i) (hsqn_oddB_mem i) (hsqn_oddA_ne i) (hsqb_sd_ab i),
    compData_of_pair hsym (hsqn_oddA_mem i) (hsqn_pair_mem i) (hsqb_ne_am i) (hsqb_sd_am i),
    compData_of_pair hsym (hsqn_oddB_mem i) (hsqn_pair_mem i) (hsqb_ne_bm i) (hsqb_sd_bm i),
    r1, r2, r3]
  rcases hσ with rfl | rfl
  · left
    simp only [one_mul]
  · right
    simp only [map_mul, map_neg, map_one]
    ring

/-- The `ζ`-partner of a row-B or aligned row-C datum is again a datum of the stratum and of the
same row. -/
private theorem hsqb_zeta_base {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ q 0 (pairSlot i) = 0))
    {ζ : K} (hζ : ζ ^ 4 = -1) :
    SqQData (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) i
        (oddScaleQ (-ζ ^ 2) q) ∧
      SqNadm (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) i
        (oddScaleQ (-ζ ^ 2) q) ∧
      ((oddScaleQ (-ζ ^ 2) q 0 (oddA i) = 0 ∧ oddScaleQ (-ζ ^ 2) q 0 (oddB i) = 0) ∨
        (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧
          oddScaleQ (-ζ ^ 2) q 0 (pairSlot i) = 0)) := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have hd0 : -ζ ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ0)
  have hsq : (-ζ ^ 2) * (-ζ ^ 2) = -1 := by linear_combination hζ
  have hl' : (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) = 1 ∨
      (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) = -1 := by
    split_ifs
    · exact hn.1
    · rcases hn.1 with rfl | rfl
      · right; rfl
      · left; ring
  have hl0 : (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) ≠ 0 := by
    rcases hl' with h | h <;> rw [h] <;> norm_num
  have hd' := sqQData_oddScaleQ hd hd0 hl0
  obtain ⟨σ, hσ, h0m, h0a, h0b⟩ := hsqn_nadm_rel hd hn
  have ev : ∀ s t : Fin 8, oddScaleQ (-ζ ^ 2) q s t =
      (if s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then -ζ ^ 2 else 1) *
        (if t ∈ ({1, 2, 3, 7} : Finset (Fin 8)) then -ζ ^ 2 else 1) * q s t := fun _ _ ↦ rfl
  have eab := ev (oddA i) (oddB i)
  have ebm := ev (oddB i) (pairSlot i)
  have eam := ev (oddA i) (pairSlot i)
  have e0a := ev 0 (oddA i)
  have e0b := ev 0 (oddB i)
  have e0m := ev 0 (pairSlot i)
  simp only [hsqa_odd_a i, hsqa_odd_b i, hsqa_odd_m i, hsqa_odd_0, ↓reduceIte, one_mul,
    mul_one] at eab ebm eam e0a e0b e0m
  refine ⟨hd', ?_, ?_⟩
  · rcases hBC with ⟨ha, hb⟩ | ⟨-, hm⟩
    · refine hsqb_nadm_of_rel hl' hd'.2.1 hd'.2.2.2.1 (σ := -σ) ?_ ?_ ?_ ?_
      · rcases hσ with rfl | rfl
        · right; rfl
        · left; ring
      · rw [eab, e0m, h0m, hsq]; ring
      · rw [ebm, e0a, h0a, ha]; ring
      · rw [eam, e0b, h0b, hb]; ring
    · refine hsqb_nadm_of_rel hl' hd'.2.1 hd'.2.2.2.1 hσ ?_ ?_ ?_
      · rw [eab, e0m, h0m, hm]; ring
      · rw [ebm, e0a, h0a]; ring
      · rw [eam, e0b, h0b]; ring
  · rcases hBC with ⟨ha, hb⟩ | ⟨hi, hm⟩
    · left
      rw [e0a, e0b, ha, hb, mul_zero]
      exact ⟨rfl, rfl⟩
    · right
      exact ⟨hi, by rw [e0m, hm]⟩

/-- **The row-B/C family**: the row-A family with square inversions of `(l, i, q)` or of a
`ζ`-partner `(l_ζ, i, oddScaleQ (-ζ²) q)`, `ζ⁴ = -1`, `l_ζ = l` for `i` mixed and `-l` for `i`
aligned. The odd inversions are restricted to `c = ± s²` (`rowAFamilySq`), which the closure proof
needs. Project-local (Q18). -/
def rowBCFamily (l : K) (i : Fin 9) (q : Fin 8 → Fin 8 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  rowAFamilySq l i q R ∨ ∃ ζ : K, ζ ^ 4 = -1 ∧
    rowAFamilySq (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) i
      (oddScaleQ (-ζ ^ 2) q) R

/-- The odd inversions of a row-B/C family: the twist of a sign-homogeneous common pull is a common
pull of a member of the row-B/C family. -/
private theorem hsqb_twist_J [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ q 0 (pairSlot i) = 0))
    {R₁ P P' : MvPolynomial (Fin 8) K} {c s : K}
    (hR₁ : sqqFamily l i q R₁) (hs : s ≠ 0) (hcs : c = s ^ 2 ∨ c = -s ^ 2)
    (hRP : ComOrbit (cubePull R₁ (oddInv c)) P)
    (hPMA : PolyMA P) (hsign : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) :
    ∃ R', rowBCFamily l i q R' ∧ ComOrbit R' P' := by
  have : Infinite K := CharZero.infinite K
  have hc : c ≠ 0 := by
    rcases hcs with rfl | rfl
    · exact pow_ne_zero 2 hs
    · exact neg_ne_zero.mpr (pow_ne_zero 2 hs)
  obtain ⟨l₁, i₁, b, hb, rfl⟩ := hR₁
  obtain ⟨κ, hκ, ε, g, hg, rfl⟩ := hRP
  obtain ⟨i₂, b₂, hb₂, hsrc⟩ := hsqa_cond_J (c := c) hd hb ε
  rw [hsrc] at hPMA hsign ht
  have hl₁ : l₁ = l := hb₂.1
  have hd₂ := sqQData_of_sqqOrbit hd hb₂
  have hn₂ := hsqa_nadm_orbit hd hb₂ hn
  have hBC₂ := hsqb_BC_orbit hb₂ hBC
  have hM := hsqb_orbit_M hb₂
  have hR₂ : PolyMA (sqQuad l₁ i₂ b₂) := polyMA_sqQuad l₁ i₂ hd₂.2.2.2.1
  obtain ⟨α, β, γ, δ⟩ := g
  have hg1 : gmul (α, β, γ, δ) (1, 0, 0, 1) = (α, β, γ, δ) := by simp [gmul]
  have h1g : gmul (1, 0, 0, 1) (α, β, γ, δ) = (α, β, γ, δ) := by simp [gmul]
  have hP : cubePull (cubePull (sqQuad l₁ i₂ b₂) (oddInv c)) (fun _ ↦ (α, β, γ, δ)) =
      cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (c * γ, c * δ, α, β)) := by
    rw [oddInv, ← hsqa_parMu_const (α, β, γ, δ), cubePull_parMu_parMu hR₂, h1g]
    congr 3
    simp [gmul]
  rw [hP] at hPMA hsign ht
  obtain ⟨ε', hε'⟩ := hsqa_cubePull_neg hPMA hsign
  rw [cubePull_C_mul, ← hsqa_parMu_const ((-1 : K), 0, 0, 1), cubePull_parMu_parMu hR₂] at hε'
  have e2 := congrArg (fun P ↦ cubePull P (parMu (gadj (α, β, γ, δ))
    (gadj ((c * γ, c * δ, α, β) : K × K × K × K)))) hε'
  simp only [cubePull_C_mul] at e2
  rw [cubePull_parMu_parMu hR₂, cubePull_parMu_parMu hR₂, gmul_gadj, gmul_gadj,
    hsqa_scalar_pull hR₂] at e2
  have hM1 : gmul (gmul (α, β, γ, δ) (-1, 0, 0, 1)) (gadj (α, β, γ, δ)) =
      (-(α * δ + β * γ), 2 * (α * β), -(2 * (γ * δ)), α * δ + β * γ) := by
    simp only [gmul, gadj, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hM2 : gmul (gmul ((c * γ, c * δ, α, β) : K × K × K × K) (-1, 0, 0, 1))
      (gadj ((c * γ, c * δ, α, β) : K × K × K × K)) =
      (-(c * (α * δ + β * γ)), 2 * (c ^ 2 * (γ * δ)), -(2 * (α * β)), c * (α * δ + β * γ)) := by
    simp only [gmul, gadj, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  simp only [← mul_assoc, ← C_mul] at e2
  rw [hM1, hM2] at e2
  have hstab := hsqa_cancel hκ e2
  have hg' : α * δ - β * γ ≠ 0 := by simpa [gdet] using hg
  have hM1d : gdet ((-(α * δ + β * γ), 2 * (α * β), -(2 * (γ * δ)), α * δ + β * γ) :
      K × K × K × K) ≠ 0 := by
    simp only [gdet]
    intro h
    apply hg'
    have : (α * δ - β * γ) ^ 2 = 0 := by linear_combination -h
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hM2d : gdet ((-(c * (α * δ + β * γ)), 2 * (c ^ 2 * (γ * δ)), -(2 * (α * β)),
      c * (α * δ + β * γ)) : K × K × K × K) ≠ 0 := by
    simp only [gdet]
    intro h
    apply hg'
    have : (c * (α * δ - β * γ)) ^ 2 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left hc
  have hF := isHomogeneous_facePull_of_cubePull_sqQuad hd₂ one_ne_zero hM1d hM2d
    (by rw [C_1, one_mul, hstab]; exact (hsqn_isHomogeneous_sqQuad _ _ _).C_mul _)
  obtain ⟨hM1N, -, -⟩ := nT_of_facePull_homFace_parMu hd₂.1 hM1d hM2d hF
  have htw := twist_evalP_eq_evalP_cubePull hPMA checkerboard
  change _ = evalP (cubePull _ checkerMu) at htw
  rw [hsqa_checkerMu, cubePull_C_mul, cubePull_parMu_parMu hR₂, hg1] at htw
  have hBD : gmul ((c * γ, c * δ, α, β) : K × K × K × K) (-1, 0, 0, 1) =
      (-(c * γ), c * δ, -α, β) := by simp [gmul]
  rw [hBD] at htw
  rw [htw] at ht
  have hclose : ∀ (σ ν : K) (X : K × K × K × K) (R₃ : MvPolynomial (Fin 8) K), σ ≠ 0 →
      ν ≠ 0 → rowBCFamily l i q R₃ → (-(c * γ), c * δ, -α, β) = gscale σ X →
      cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) X) =
        C ν * cubePull R₃ (fun _ ↦ (α, β, γ, δ)) →
      ∃ R', rowBCFamily l i q R' ∧ ComOrbit R' P' := by
    intro σ ν X R₃ hσ hν hR₃ hX hpull
    refine ⟨R₃, hR₃, κ * σ ^ 4 * ν, mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 4 hσ)) hν, false,
      (α, β, γ, δ), hg, ?_⟩
    rw [Bool.cond_false]
    rw [hX, hsqa_odd_scale, hpull] at ht
    simp only [← mul_assoc, ← C_mul] at ht
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  simp only at hM1N
  rcases hM1N with ⟨hab, hgd⟩ | ⟨hs', hs⟩
  · have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hab' : α * β = 0 := (mul_eq_zero.mp hab).resolve_left h2
    have hgd' : γ * δ = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hgd)).resolve_left h2
    have hpullJ : cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (gmul (0, -c, 1, 0) (α, β, γ, δ)))
        = C 1 * cubePull (cubePull (sqQuad l₁ i₂ b₂) (oddInv (-c))) (fun _ ↦ (α, β, γ, δ)) := by
      rw [C_1, one_mul, oddInv, ← hsqa_parMu_const (α, β, γ, δ), cubePull_parMu_parMu hR₂, h1g]
    have hmem : rowBCFamily l i q (cubePull (sqQuad l₁ i₂ b₂) (oddInv (-c))) := by
      refine Or.inl (Or.inr ⟨_, -c, s, ⟨l₁, i₂, b₂, hb₂, rfl⟩, hs, ?_, rfl⟩)
      rcases hcs with rfl | rfl
      · right; rfl
      · left; ring
    rcases mul_eq_zero.mp hab' with hα | hβ
    · have hβ : β ≠ 0 := fun h ↦ hg' (by rw [hα, h]; ring)
      have hγ : γ ≠ 0 := fun h ↦ hg' (by rw [hα, h]; ring)
      have hδ : δ = 0 := (mul_eq_zero.mp hgd').resolve_left hγ
      subst hα hδ
      refine hclose 1 1 _ _ one_ne_zero one_ne_zero hmem ?_ hpullJ
      simp only [gscale, gmul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · have hα : α ≠ 0 := fun h ↦ hg' (by rw [hβ, h]; ring)
      have hδ : δ ≠ 0 := fun h ↦ hg' (by rw [hβ, h]; ring)
      have hγ : γ = 0 := (mul_eq_zero.mp hgd').resolve_right hδ
      subst hβ hγ
      refine hclose (-1) 1 _ _ (by norm_num) one_ne_zero hmem ?_ hpullJ
      simp only [gscale, gmul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
  · have hs0 : α * δ + β * γ = 0 := hs
    have hx : α * δ ≠ 0 := fun h ↦ hg' (by linear_combination 2 * h - hs0)
    have hy : β * γ ≠ 0 := fun h ↦ hg' (by linear_combination hs0 - 2 * h)
    have hα : α ≠ 0 := left_ne_zero_of_mul hx
    have hδ : δ ≠ 0 := right_ne_zero_of_mul hx
    have hβ : β ≠ 0 := left_ne_zero_of_mul hy
    have hγ : γ ≠ 0 := right_ne_zero_of_mul hy
    have key := sq_eq_of_cubePull_sqQuad_parMu_anti hd₂ hn₂ hBC₂
      (A := (-(α * δ + β * γ), 2 * (α * β), -(2 * (γ * δ)), α * δ + β * γ))
      (B := (-(c * (α * δ + β * γ)), 2 * (c ^ 2 * (γ * δ)), -(2 * (α * β)), c * (α * δ + β * γ)))
      ⟨by simp only [hs0, neg_zero], hs0⟩ ⟨by simp only [hs0, mul_zero, neg_zero],
        by simp only [hs0, mul_zero]⟩ hM1d hM2d hstab
    simp only at key
    have hfac : (α * β - c * γ * δ) * (α * β + c * γ * δ) *
        ((α * β) ^ 2 + (c * γ * δ) ^ 2) = 0 := by
      have h16 : (16 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h16
      linear_combination key
    have hy0 : c * γ * δ ≠ 0 := mul_ne_zero (mul_ne_zero hc hγ) hδ
    rcases mul_eq_zero.mp hfac with hfac | hq
    · rcases mul_eq_zero.mp hfac with hm | hp
      · -- `αβ = cγδ`
        have hα2 : α ^ 2 = -(c * γ ^ 2) := by
          apply mul_left_cancel₀ hβ
          linear_combination α * hm + c * γ * hs0
        have hchi : SQQOrbit l i q l₁ i₂ fun s u ↦ checkerboard s * checkerboard u * b₂ s u :=
          sqqOrbit_chi hb₂
        have eD : cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (-α, -β, γ, δ)) =
            cubePull (cubePull (sqQuad l₁ i₂ b₂) (parMu (1, 0, 0, 1) (-1, 0, 0, 1)))
              (fun _ ↦ (α, β, γ, δ)) := by
          rw [← hsqa_parMu_const (α, β, γ, δ), cubePull_parMu_parMu hR₂, h1g,
            show gmul ((-1 : K), 0, 0, 1) (α, β, γ, δ) = (-α, -β, γ, δ) by simp [gmul]]
        have hpullD : ∃ ν : K, ν ≠ 0 ∧
            cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (-α, -β, γ, δ)) =
              C ν * cubePull (sqQuad l₁ i₂ fun s u ↦ checkerboard s * checkerboard u * b₂ s u)
                (fun _ ↦ (α, β, γ, δ)) := by
          rw [eD, ← hsqa_oddScale_neg_one]
          by_cases hi : i₂ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))
          · rw [cubePull_sqQuad_diag_mixed hd₂ hi, cubePull_C_mul]
            exact ⟨-1, by norm_num, rfl⟩
          · rw [cubePull_sqQuad_diag_aligned hd₂ hi (by norm_num : (-1 : K) ≠ 0), cubePull_C_mul]
            refine ⟨(-1) ^ 2, by norm_num, ?_⟩
            congr 3
            norm_num
        obtain ⟨ν, hν, hpull⟩ := hpullD
        refine hclose (-α / γ) ν _ _ (div_ne_zero (neg_ne_zero.mpr hα) hγ) hν
          (Or.inl (Or.inl ⟨l₁, i₂, _, hchi, rfl⟩)) ?_ hpull
        simp only [gscale, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;>
          first
            | linear_combination hα2 | linear_combination -hα2
            | linear_combination hm | linear_combination -hm
            | linear_combination hs0
      · -- `αβ = -cγδ`
        have hα2 : α ^ 2 = c * γ ^ 2 := by
          apply mul_left_cancel₀ hβ
          linear_combination α * hp - c * γ * hs0
        refine hclose (-α / γ) 1 (α, β, γ, δ) _ (div_ne_zero (neg_ne_zero.mpr hα) hγ)
          one_ne_zero (Or.inl (Or.inl ⟨l₁, i₂, b₂, hb₂, rfl⟩)) ?_
          (by rw [C_1, one_mul, hsqa_parMu_const])
        simp only [gscale, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;>
          first
            | linear_combination hα2 | linear_combination -hα2
            | linear_combination hp | linear_combination -hp
            | linear_combination hs0
    · -- `(αβ)² = -(cγδ)²`: the twist is a common pull of a `ζ`-partner member
      obtain ⟨w, hwdef⟩ : ∃ w : K, w = α * β / (c * γ * δ) := ⟨_, rfl⟩
      have hxw : α * β = w * (c * γ * δ) := by rw [hwdef]; field_simp
      have hw2 : w ^ 2 = -1 := by
        rw [hwdef, div_pow]
        field_simp
        linear_combination hq
      have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw2; norm_num at hw2
      have hα2 : α ^ 2 = -(w * c * γ ^ 2) := by
        apply mul_left_cancel₀ hβ
        linear_combination α * hxw + w * c * γ * hs0
      -- the `ζ` of the partner
      obtain ⟨ζ, hζdef⟩ : ∃ ζ : K, ζ = α / (s * γ) := ⟨_, rfl⟩
      have hζw : -ζ ^ 2 = w ∨ -ζ ^ 2 = -w := by
        rcases hcs with rfl | rfl
        · left
          rw [hζdef, div_pow, mul_pow]
          field_simp
          first | linear_combination -hα2 | linear_combination hα2
        · right
          rw [hζdef, div_pow, mul_pow]
          field_simp
          first | linear_combination hα2 | linear_combination -hα2
      have hζ4 : ζ ^ 4 = -1 := by
        have : (ζ ^ 2) ^ 2 = w ^ 2 := by
          rcases hζw with h | h
          · rw [← h]; ring
          · rw [show ζ ^ 2 = w by linear_combination -h]
        rw [← hw2, ← this]; ring
      have eW : cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (w * α, w * β, γ, δ)) =
          cubePull (cubePull (sqQuad l₁ i₂ b₂) (parMu (1, 0, 0, 1) (w, 0, 0, 1)))
            (fun _ ↦ (α, β, γ, δ)) := by
        rw [← hsqa_parMu_const (α, β, γ, δ), cubePull_parMu_parMu hR₂, h1g,
          show gmul (w, 0, 0, 1) (α, β, γ, δ) = (w * α, w * β, γ, δ) by simp [gmul]]
      have horbζ : SQQOrbit (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) i
          (oddScaleQ (-ζ ^ 2) q) (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l)
          i₂ (oddScaleQ w b₂) := by
        rcases hζw with h | h
        · rw [← h]; exact hsqb_orbit_oddScale hb₂ _ _
        · have e : oddScaleQ w b₂ = fun s u ↦ checkerboard s * checkerboard u *
              oddScaleQ (-ζ ^ 2) b₂ s u := by
            rw [← hsqa_oddScale_neg_one, hsqb_oddScale_mul, h]; ring_nf
          rw [e]
          exact sqqOrbit_chi (hsqb_orbit_oddScale hb₂ _ _)
      have hpullW : ∃ ν : K, ν ≠ 0 ∧
          cubePull (sqQuad l₁ i₂ b₂) (parMu (α, β, γ, δ) (w * α, w * β, γ, δ)) =
            C ν * cubePull (sqQuad (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l)
              i₂ (oddScaleQ w b₂)) (fun _ ↦ (α, β, γ, δ)) := by
        rw [eW]
        by_cases hi : i₂ ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))
        · rw [cubePull_sqQuad_diag_mixed hd₂ hi, cubePull_C_mul, if_pos (hM.mp hi), hl₁]
          exact ⟨w, hw0, rfl⟩
        · rw [cubePull_sqQuad_diag_aligned hd₂ hi hw0, cubePull_C_mul,
            if_neg (fun h ↦ hi (hM.mpr h)), hw2, hl₁, div_neg, div_one]
          exact ⟨-1, by norm_num, rfl⟩
      obtain ⟨ν, hν, hpull⟩ := hpullW
      refine hclose (-α / γ) ν _ _ (div_ne_zero (neg_ne_zero.mpr hα) hγ) hν
        (Or.inr ⟨ζ, hζ4, Or.inl ⟨_, i₂, _, horbζ, rfl⟩⟩) ?_ hpull
      simp only [gscale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hγ]
        linear_combination (-(c * γ ^ 2)) * hw2 + w * hα2
      · rw [div_mul_eq_mul_div, eq_div_iff hγ]
        linear_combination (c * γ * δ) * hw2 + w * hxw
      · field_simp
      · rw [div_mul_eq_mul_div, eq_div_iff hγ]
        linear_combination hs0

/-- One step of the row-B/C closure from a member of a row-A family with square inversions. -/
private theorem hsqb_twist_one [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ q 0 (pairSlot i) = 0))
    {R P P' : MvPolynomial (Fin 8) K} (hR : rowAFamilySq l i q R) (hRP : ComOrbit R P)
    (hPMA : PolyMA P) (hsign : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) :
    ∃ R', rowBCFamily l i q R' ∧ ComOrbit R' P' := by
  rcases hR with hR | ⟨R₁, c, s, hR₁, hs, hcs, rfl⟩
  · obtain ⟨R', hR', hc'⟩ := hsqa_twist_kind hd hR hRP hsign ht
    exact ⟨R', Or.inl hR', hc'⟩
  · exact hsqb_twist_J hd hn hBC hR₁ hs hcs hRP hPMA hsign ht

private theorem hsqb_family_mono {l l₀ : K} {i i₀ : Fin 9} {q q₀ : Fin 8 → Fin 8 → K}
    (hmono : ∀ l' i' b, SQQOrbit l₀ i₀ q₀ l' i' b → SQQOrbit l i q l' i' b)
    {R : MvPolynomial (Fin 8) K} (h : rowAFamilySq l₀ i₀ q₀ R) : rowAFamilySq l i q R := by
  rcases h with ⟨l', i', b, hb, rfl⟩ | ⟨R₁, c, s, ⟨l', i', b, hb, rfl⟩, hs, hcs, rfl⟩
  · exact Or.inl ⟨l', i', b, hmono _ _ _ hb, rfl⟩
  · exact Or.inr ⟨_, c, s, ⟨l', i', b, hmono _ _ _ hb, rfl⟩, hs, hcs, rfl⟩

/-- Two `ζ`-steps return to the base family. -/
private theorem hsqb_back {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K} {ζ ζ' : K}
    (hζ : ζ ^ 4 = -1) (hζ' : ζ' ^ 4 = -1) {R : MvPolynomial (Fin 8) K}
    (h : rowAFamilySq (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then
        (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l)
        else -(if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l)) i
      (oddScaleQ (-ζ' ^ 2) (oddScaleQ (-ζ ^ 2) q)) R) : rowAFamilySq l i q R := by
  have hl : (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then
      (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l)
      else -(if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l)) = l := by
    split_ifs <;> ring
  rw [hl, hsqb_oddScale_mul] at h
  have he : ((-ζ' ^ 2) * (-ζ ^ 2)) ^ 2 = 1 := by
    have : ((-ζ' ^ 2) * (-ζ ^ 2)) ^ 2 = ζ' ^ 4 * ζ ^ 4 := by ring
    rw [this, hζ, hζ']; norm_num
  have he' : ((-ζ' ^ 2) * (-ζ ^ 2) - 1) * ((-ζ' ^ 2) * (-ζ ^ 2) + 1) = 0 := by
    linear_combination he
  rcases mul_eq_zero.mp he' with h1 | h1
  · rw [show (-ζ' ^ 2) * (-ζ ^ 2) = 1 by linear_combination h1, hsqb_oddScale_one] at h
    exact h
  · rw [show (-ζ' ^ 2) * (-ζ ^ 2) = -1 by linear_combination h1, hsqa_oddScale_neg_one] at h
    exact hsqb_family_mono (fun _ _ _ hb ↦ hsqb_orbit_of_chi hb) h

/-- **Rows B and aligned C: the family is twist-closed** (characteristic zero; `SqQData l i q`,
`SqNadm l i q`, and `q 0 a_i = q 0 b_i = 0` or (`i` aligned and `q 0 m_i = 0`)). Rows B and
aligned C of the `SqNadm` stratum; not O2-complete, not BHCC. Project-local (Q18). -/
theorem twistClosed_rowBCFamily [CharZero K] {l : K} {i : Fin 9} {q : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC' : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ q 0 (pairSlot i) = 0)) :
    TwistClosed (rowBCFamily l i q) := by
  intro R P P' hR hRP hPMA hsign _ ht
  rcases hR with hR | ⟨ζ, hζ, hR⟩
  · exact hsqb_twist_one hd hn hBC' hR hRP hPMA hsign ht
  · obtain ⟨hdζ, hnζ, hBCζ⟩ := hsqb_zeta_base hd hn hBC' hζ
    obtain ⟨R', hR', hc⟩ := hsqb_twist_one hdζ hnζ hBCζ hR hRP hPMA hsign ht
    refine ⟨R', ?_, hc⟩
    rcases hR' with h | ⟨ζ', hζ', h⟩
    · exact Or.inr ⟨ζ, hζ, h⟩
    · exact Or.inl (hsqb_back hζ hζ' h)

/-- A common-orbit element of a member of a row-B/C base family that is a datum of the kind lies
in the inverted orbit of the base (odd inversions are excluded by `not_sqQuad_of_oddInv_pull`). -/
private theorem hsqb_member [CharZero K] {l l' : K} {i i' : Fin 9} {q q' : Fin 8 → Fin 8 → K}
    (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ q 0 (pairSlot i) = 0))
    (hd' : SqQData l' i' q') {R : MvPolynomial (Fin 8) K} (hR : rowAFamilySq l i q R)
    (hc : ComOrbit R (sqQuad l' i' q')) : SQQOrbitInv l i q l' i' q' := by
  rcases hR with hR | ⟨R₁, c, s, hR₁, hs, hcs, rfl⟩
  · exact hsqn_orbitInv_of_comOrbit hd hd' hR hc
  · exfalso
    have hc0 : c ≠ 0 := by
      rcases hcs with rfl | rfl
      · exact pow_ne_zero 2 hs
      · exact neg_ne_zero.mpr (pow_ne_zero 2 hs)
    obtain ⟨l₁, i₁, b, hb, rfl⟩ := hR₁
    obtain ⟨κ, hκ, ε, g, hg, hE⟩ := hc
    obtain ⟨i₂, b₂, hb₂, hsrc⟩ := hsqa_cond_J (c := c) hd hb ε
    rw [hsrc] at hE
    have hd₂ := sqQData_of_sqqOrbit hd hb₂
    have hn₂ := hsqa_nadm_orbit hd hb₂ hn
    obtain ⟨hi₂, hz⟩ := not_sqQuad_of_oddInv_pull hd₂ hc0 hg hκ hd' hE.symm
    rcases hsqb_BC_orbit hb₂ hBC with ⟨ha, hb'⟩ | ⟨hni, -⟩
    · have h0₂ := hsqa_c0_ne hd₂ hn₂ ha hb'
      obtain ⟨σ, hσ, hab, -, -⟩ := hsqn_nadm_rel hd₂ hn₂
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      rcases hz with hz | hz
      · exact h0₂ hz
      · rw [hab] at hz
        exact mul_ne_zero hσ0 h0₂ hz
    · exact hni hi₂

/-- **Rows B and aligned C: the upper bound** (characteristic zero; `SqQData l i q`,
`SqNadm l i q`, and `q 0 a_i = q 0 b_i = 0` or (`i` aligned and `q 0 m_i = 0`);
`SqQData l' i' q'`; no witness hypothesis): a declared equivalence
`sqQuad l i q ~ sqQuad l' i' q'` lies in the inverted orbit of `(l, i, q)` or of a `ζ`-partner
`(l_ζ, i, oddScaleQ (-ζ²) q)` with `ζ⁴ = -1`. With `u0DeclEquiv_sqQuad_zeta` this is an iff given
its witnesses. Rows B and aligned C of the `SqNadm` stratum; not O2-complete, not BHCC.
Project-local (Q18). -/
theorem sqqOrbitInv_or_zeta_of_u0DeclEquiv [CharZero K] {l l' : K} {i i' : Fin 9}
    {q q' : Fin 8 → Fin 8 → K} (hd : SqQData l i q) (hn : SqNadm l i q)
    (hBC' : (q 0 (oddA i) = 0 ∧ q 0 (oddB i) = 0) ∨
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∧ q 0 (pairSlot i) = 0))
    (hd' : SqQData l' i' q')
    (h : U0DeclEquiv (evalP (sqQuad l i q)) (evalP (sqQuad l' i' q'))) :
    SQQOrbitInv l i q l' i' q' ∨ ∃ ζ : K, ζ ^ 4 = -1 ∧
      SQQOrbitInv (if i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) then l else -l) i
        (oddScaleQ (-ζ ^ 2) q) l' i' q' := by
  have : Infinite K := CharZero.infinite K
  have hMA0 : ∀ {l₀ : K} {q₀ : Fin 8 → Fin 8 → K}, SqQData l₀ i q₀ →
      ∀ R, rowAFamilySq l₀ i q₀ R → PolyMA R := fun hd₀ R hR ↦ by
    rcases hR with hR | ⟨R₁, c, s, -, -, -, rfl⟩
    · exact polyMA_of_sqqFamily hd₀ R hR
    · exact polyMA_cubePull _ _
  have hMA : ∀ R, rowBCFamily l i q R → PolyMA R := fun R hR ↦ by
    rcases hR with hR | ⟨ζ, hζ, hR⟩
    · exact hMA0 hd R hR
    · exact hMA0 (hsqb_zeta_base hd hn hBC' hζ).1 R hR
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv hMA (twistClosed_rowBCFamily hd hn hBC')
    (Or.inl (Or.inl ⟨l, i, q, sqqOrbit_refl l i q, rfl⟩)) h
  rcases hR with hR | ⟨ζ, hζ, hR⟩
  · exact Or.inl (hsqb_member hd hn hBC' hd' hR hc)
  · obtain ⟨hdζ, hnζ, hBCζ⟩ := hsqb_zeta_base hd hn hBC' hζ
    exact Or.inr ⟨ζ, hζ, hsqb_member hdζ hnζ hBCζ hd' hR hc⟩

end RowBC

end

end IntegrableSystems.CubeType.HomRedSqQuadNadm
