module

public import IntegrableSystems.Classification.CubeTypeHomRedSqQuadInv

/-!
# Face pairings under two-parity pulls: homogeneity and stabilisers

Blueprint chapter `Classification_CubeTypeHomRedSqStab` (queue Q18 k2, O2-E (b2)).

Scope: statements about the face pullback `facePull (sqFace i) (parMu A B) (homFace l i)` of one
face pairing under a two-parity slot datum (`A` on the even slots, `B` on the odd slots), the
stabiliser input for the upper bounds of the Q18 k2 stratum. No classification claim, not
O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedSqStab

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedFactor (facePull)
open IntegrableSystems.CubeType.HomRedSqPull (sqFace sqU sqV sqW)

noncomputable section

variable {K : Type*} [Field K]

private theorem hss_card_of_isHomogeneous {φ : MvPolynomial (Fin 8) K} {k : ℕ}
    (h : φ.IsHomogeneous k) (W : Finset (Fin 8))
    (hne : φ.coeff (Multiaffine.squarefreeExponent W) ≠ 0) : W.card = k := by
  have := h hne
  rw [← this, Finsupp.weight_apply, Finsupp.sum, Multiaffine.squarefreeExponent_support]
  simp [Multiaffine.squarefreeExponent_apply]

private theorem hss_homFace_uvw (l : K) (i : Fin 9) :
    homFace l i = X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i) := by
  fin_cases i <;> rfl

private theorem hss_u7 (i : Fin 9) : sqU i ≠ 7 := by revert i; decide
private theorem hss_vw (i : Fin 9) : sqV i ≠ sqW i := by revert i; decide
private theorem hss_sub1 (i : Fin 9) : ({sqU i, 7} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide
private theorem hss_sub2 (i : Fin 9) : ({sqV i, sqW i} : Finset (Fin 8)) ⊆ sqFace i := by
  revert i; decide
private theorem hss_face (i : Fin 9) :
    sqFace i = ({sqU i, 7, sqV i, sqW i} : Finset (Fin 8)) := by revert i; decide
private theorem hss_ne (i : Fin 9) :
    sqU i ≠ 7 ∧ sqU i ≠ sqV i ∧ sqU i ≠ sqW i ∧ (7 : Fin 8) ≠ sqV i ∧ (7 : Fin 8) ≠ sqW i ∧
      sqV i ≠ sqW i ∧ sqU i ∈ sqFace i ∧ (7 : Fin 8) ∈ sqFace i ∧ sqV i ∈ sqFace i ∧
      sqW i ∈ sqFace i := by
  revert i; decide

private theorem hss_coeff_add (P Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

private theorem hss_homFace_monomial (l : K) (i : Fin 9) :
    homFace l i = monomial (Multiaffine.squarefreeExponent {sqU i, 7}) 1 +
      monomial (Multiaffine.squarefreeExponent {sqV i, sqW i}) l := by
  rw [hss_homFace_uvw, ← Multiaffine.prod_X_eq_monomial, prod_pair (hss_u7 i), mul_assoc,
    ← prod_pair (hss_vw i), Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]

private theorem hss_coeff_homFace (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    (homFace l i).coeff (Multiaffine.squarefreeExponent S) =
      (if ({sqU i, 7} : Finset (Fin 8)) = S then 1 else 0) +
        (if ({sqV i, sqW i} : Finset (Fin 8)) = S then l else 0) := by
  rw [hss_homFace_monomial, hss_coeff_add, coeff_monomial, coeff_monomial]
  simp only [Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hss_coeff_prod_affine (T W : Finset (Fin 8)) (p q : Fin 8 → K) :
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

private theorem hss_prod_split {V S : Finset (Fin 8)} (hS : S ⊆ V)
    (f g : Fin 8 → K) :
    (∏ k ∈ S, f k) * ∏ k ∈ V \ S, g k = ∏ k ∈ V, if k ∈ S then f k else g k := by
  rw [← prod_sdiff hS, mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_sdiff.mp hk).2]
  · exact prod_congr rfl fun k hk ↦ by simp [hk]

/-- Squarefree coefficients of the face pullback of a face pairing, any slot datum. -/
private theorem hss_coeff_facePull (l : K) (i : Fin 9) (μ : Fin 8 → K × K × K × K)
    {W : Finset (Fin 8)} (hW : W ⊆ sqFace i) :
    (facePull (sqFace i) μ (homFace l i)).coeff (Multiaffine.squarefreeExponent W) =
      (∏ k ∈ W, if k ∈ ({sqU i, 7} : Finset (Fin 8)) then (μ k).1 else (μ k).2.2.1) *
          (∏ k ∈ sqFace i \ W,
            if k ∈ ({sqU i, 7} : Finset (Fin 8)) then (μ k).2.1 else (μ k).2.2.2) +
        l * ((∏ k ∈ W, if k ∈ ({sqV i, sqW i} : Finset (Fin 8)) then (μ k).1 else (μ k).2.2.1) *
          (∏ k ∈ sqFace i \ W,
            if k ∈ ({sqV i, sqW i} : Finset (Fin 8)) then (μ k).2.1 else (μ k).2.2.2)) := by
  have key : ∀ S ∈ (sqFace i).powerset,
      (C ((homFace l i).coeff (Multiaffine.squarefreeExponent S)) *
          (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) *
          ∏ k ∈ sqFace i \ S, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) :
            MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent W) =
        (homFace l i).coeff (Multiaffine.squarefreeExponent S) *
          ((∏ k ∈ W, if k ∈ S then (μ k).1 else (μ k).2.2.1) *
            ∏ k ∈ sqFace i \ W, if k ∈ S then (μ k).2.1 else (μ k).2.2.2) := by
    intro S hS
    have hsplit : (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1 : MvPolynomial (Fin 8) K)) *
        ∏ k ∈ sqFace i \ S, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) =
          ∏ k ∈ sqFace i, (C (if k ∈ S then (μ k).1 else (μ k).2.2.1) * X k +
            C (if k ∈ S then (μ k).2.1 else (μ k).2.2.2)) := by
      rw [← prod_sdiff (mem_powerset.mp hS), mul_comm]
      congr 1
      · exact prod_congr rfl fun k hk ↦ by simp [(mem_sdiff.mp hk).2]
      · exact prod_congr rfl fun k hk ↦ by simp [hk]
    rw [mul_assoc, coeff_C_mul, hsplit, hss_coeff_prod_affine,
      ite_eq_left_of_eq_true _ _ (eq_true hW)]
  rw [facePull, coeff_sum, sum_congr rfl key]
  simp only [hss_coeff_homFace, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
  rw [sum_ite_eq, sum_ite_eq]
  simp only [mem_powerset, hss_sub1 i, hss_sub2 i, ↓reduceIte]

/-- The subset of the face of `i` selected by four booleans (slots `u, 7, v, w`). -/
private def hss_set (i : Fin 9) (bu b7 bv bw : Bool) : Finset (Fin 8) :=
  (sqFace i).filter fun k ↦ (k = sqU i ∧ bu = true) ∨ (k = 7 ∧ b7 = true) ∨
    (k = sqV i ∧ bv = true) ∨ (k = sqW i ∧ bw = true)

private theorem hss_card_set (i : Fin 9) (bu b7 bv bw : Bool) :
    (hss_set i bu b7 bv bw).card = bu.toNat + b7.toNat + bv.toNat + bw.toNat := by
  revert i bu b7 bv bw; decide

/-- One affine factor of a pulled face pairing, selected by membership and position. -/
private def hss_cf (b : Bool) (g : K × K × K × K) (top : Bool) : K :=
  if b then (if top then g.1 else g.2.2.1) else (if top then g.2.1 else g.2.2.2)

/-- Coefficients of the face pullback at the boolean subsets. -/
private theorem hss_coeff_set (l : K) (i : Fin 9) (μ : Fin 8 → K × K × K × K)
    (bu b7 bv bw : Bool) :
    (facePull (sqFace i) μ (homFace l i)).coeff
        (Multiaffine.squarefreeExponent (hss_set i bu b7 bv bw)) =
      hss_cf bu (μ (sqU i)) true * hss_cf b7 (μ 7) true * hss_cf bv (μ (sqV i)) false *
          hss_cf bw (μ (sqW i)) false +
        l * (hss_cf bu (μ (sqU i)) false * hss_cf b7 (μ 7) false *
          hss_cf bv (μ (sqV i)) true * hss_cf bw (μ (sqW i)) true) := by
  have hW : hss_set i bu b7 bv bw ⊆ sqFace i := filter_subset _ _
  obtain ⟨h1, h2, h3, h4, h5, h6, m1, m2, m3, m4⟩ := hss_ne i
  rw [hss_coeff_facePull l i μ hW, hss_prod_split hW, hss_prod_split hW, hss_face i,
    prod_insert (by simp [h1, h2, h3]), prod_insert (by simp [h4, h5]),
    prod_pair h6, prod_insert (by simp [h1, h2, h3]), prod_insert (by simp [h4, h5]),
    prod_pair h6]
  cases bu <;> cases b7 <;> cases bv <;> cases bw <;>
    simp [hss_set, hss_cf, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm,
      h5.symm, h6.symm, m1, m2, m3, m4] <;> ring

/-! ### Algebra of the coefficient systems -/

private theorem hss_diag_or_anti {a b c d : K} (hA : a * d - b * c ≠ 0)
    (h1 : a * c = 0) (h2 : b * d = 0) : (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) := by
  rcases mul_eq_zero.mp h1 with ha | hc
  · subst ha
    have hb : b ≠ 0 := fun hb ↦ hA (by rw [hb]; ring)
    exact Or.inr ⟨rfl, (mul_eq_zero.mp h2).resolve_left hb⟩
  · subst hc
    have hd : d ≠ 0 := fun hd ↦ hA (by rw [hd]; ring)
    exact Or.inl ⟨(mul_eq_zero.mp h2).resolve_right hd, rfl⟩

/-- The key exclusion (blueprint `thm:hss_deg`, mixed): `x P + y Q` is never constant or a
multiple of `X_u X_w`. -/
private theorem hss_key {a b c d x y : K} (hA : a * d - b * c ≠ 0) (hxy : ¬ (x = 0 ∧ y = 0))
    (h1 : x * (a * d) + y * (b * c) = 0) (h2 : x * (b * c) + y * (a * d) = 0) :
    a * c * (x + y) ≠ 0 ∧ b * d * (x + y) ≠ 0 := by
  have hxy' : (x - y) * (a * d - b * c) = 0 := by linear_combination h1 - h2
  have hx : x = y := sub_eq_zero.mp ((mul_eq_zero.mp hxy').resolve_right hA)
  subst hx
  have hx0 : x ≠ 0 := fun h ↦ hxy ⟨h, h⟩
  have hs : a * d + b * c = 0 := by
    have : x * (a * d + b * c) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left hx0
  have h2ne : (2 : K) ≠ 0 := fun h ↦ hA (by linear_combination hs - b * c * h)
  have ha : a ≠ 0 := fun h ↦ hA (by rw [h] at hs ⊢; linear_combination -hs)
  have hb : b ≠ 0 := fun h ↦ hA (by rw [h] at hs ⊢; linear_combination hs)
  have hc : c ≠ 0 := fun h ↦ hA (by rw [h] at hs ⊢; linear_combination hs)
  have hd : d ≠ 0 := fun h ↦ hA (by rw [h] at hs ⊢; linear_combination -hs)
  have hxx : x + x ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2ne hx0
  exact ⟨mul_ne_zero (mul_ne_zero ha hc) hxx, mul_ne_zero (mul_ne_zero hb hd) hxx⟩

/-- The span of `N, D` meets the vanishing of three coefficients only at `0`
(blueprint `thm:hss_deg`, aligned). -/
private theorem hss_span {a b c d x y : K} (hA : a * d - b * c ≠ 0)
    (h1 : x * (d * d) + y * (b * b) = 0) (h2 : x * (c * d) + y * (a * b) = 0)
    (h3 : x * (c * c) + y * (a * a) = 0) : x = 0 ∧ y = 0 := by
  have hA2 : (a * d - b * c) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have ex : x * (a * d - b * c) ^ 2 = 0 := by
    linear_combination a ^ 2 * h1 - 2 * a * b * h2 + b ^ 2 * h3
  have ey : y * (a * d - b * c) ^ 2 = 0 := by
    linear_combination d ^ 2 * h3 - 2 * c * d * h2 + c ^ 2 * h1
  exact ⟨(mul_eq_zero.mp ex).resolve_right hA2, (mul_eq_zero.mp ey).resolve_right hA2⟩

/-- Aligned coefficient system of degree two. -/
private theorem hss_alg_aligned {a b c d p q r s l : K} (hl : l ≠ 0) (hA : a * d - b * c ≠ 0)
    (hB : p * s - q * r ≠ 0)
    (E1 : p * p * (c * c) + l * (r * r * (a * a)) = 0)
    (E2 : p * p * (c * d) + l * (r * r * (a * b)) = 0)
    (E3 : p * q * (d * d) + l * (r * s * (b * b)) = 0)
    (E4 : p * q * (c * c) + l * (r * s * (a * a)) = 0)
    (E5 : q * q * (d * d) + l * (s * s * (b * b)) = 0)
    (E6 : q * q * (c * d) + l * (s * s * (a * b)) = 0) :
    ((b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0)) ∧ ((q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)) ∧
      ((b = 0 ∧ c = 0) ↔ (q = 0 ∧ r = 0)) := by
  by_cases hs : a * d + b * c = 0
  · exfalso
    have ha : a ≠ 0 := fun h ↦ hA (by rw [h] at hs ⊢; linear_combination -hs)
    have hc : c ≠ 0 := fun h ↦ hA (by rw [h] at hs ⊢; linear_combination hs)
    have hr : l * a * r ^ 2 * (a * d - b * c) = 0 := by linear_combination d * E1 - c * E2
    have hr0 : r = 0 := by
      simpa [hl, ha, hA] using hr
    subst hr0
    have hp : p = 0 := by
      have : p * p * (c * c) = 0 := by linear_combination E1
      simpa [hc] using this
    subst hp
    exact hB (by ring)
  · have hden : (a * d - b * c) * (a * d + b * c) ≠ 0 := mul_ne_zero hA hs
    have hx : p * q * ((a * d - b * c) * (a * d + b * c)) = 0 := by
      linear_combination a ^ 2 * E3 - b ^ 2 * E4
    have hy : l * (r * s) * ((a * d - b * c) * (a * d + b * c)) = 0 := by
      linear_combination d ^ 2 * E4 - c ^ 2 * E3
    have hpq : p * q = 0 := (mul_eq_zero.mp hx).resolve_right hden
    have hrs : r * s = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hden)).resolve_left hl
    rcases mul_eq_zero.mp hpq with hp | hq
    · subst hp
      have hq : q ≠ 0 := fun h ↦ hB (by rw [h]; ring)
      have hr : r ≠ 0 := fun h ↦ hB (by rw [h]; ring)
      have hs0 : s = 0 := (mul_eq_zero.mp hrs).resolve_left hr
      subst hs0
      have ha : a = 0 := by
        have : l * (r * r * (a * a)) = 0 := by linear_combination E1
        simpa [hl, hr] using this
      have hd : d = 0 := by
        have : q * q * (d * d) = 0 := by linear_combination E5
        simpa [hq] using this
      subst ha hd
      refine ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
      constructor
      · rintro ⟨hb, hc⟩; exact absurd (by rw [hb, hc]; ring) hA
      · rintro ⟨hq', _⟩; exact absurd hq' hq
    · subst hq
      have hp : p ≠ 0 := fun h ↦ hB (by rw [h]; ring)
      have hs0 : s ≠ 0 := fun h ↦ hB (by rw [h]; ring)
      have hr : r = 0 := (mul_eq_zero.mp hrs).resolve_right hs0
      subst hr
      have hc : c = 0 := by
        have : p * p * (c * c) = 0 := by linear_combination E1
        simpa [hp] using this
      have hb : b = 0 := by
        have : l * (s * s * (b * b)) = 0 := by linear_combination E5
        simpa [hl, hs0] using this
      subst hb hc
      exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- Mixed coefficient system of degree two. -/
private theorem hss_alg_mixed {a b c d p q r s l : K} (hA : a * d - b * c ≠ 0)
    (hB : p * s - q * r ≠ 0)
    (F0 : b * q * s * d + l * (d * s * q * b) = 0)
    (Fu : a * q * s * d + l * (c * s * q * b) = 0)
    (Fw : b * q * s * c + l * (d * s * q * a) = 0)
    (F7 : b * p * s * d + l * (d * r * q * b) = 0)
    (Fv : b * q * r * d + l * (d * s * p * b) = 0)
    (Fuw7 : a * p * s * c + l * (c * r * q * a) = 0)
    (Fuwv : a * q * r * c + l * (c * s * p * a) = 0)
    (Fu7v : a * p * r * d + l * (c * r * p * b) = 0)
    (Fw7v : b * p * r * c + l * (d * r * p * a) = 0)
    (F4 : a * p * r * c + l * (c * r * p * a) = 0) :
    ((b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0)) ∧ ((q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)) := by
  have h10 : ¬ ((1 : K) = 0 ∧ l = 0) := fun h ↦ one_ne_zero h.1
  have hpr : p * r = 0 := by
    by_contra h
    have e1 : 1 * (a * d) + l * (b * c) = 0 := by
      have : p * r * (1 * (a * d) + l * (b * c)) = 0 := by linear_combination Fu7v
      exact (mul_eq_zero.mp this).resolve_left h
    have e2 : 1 * (b * c) + l * (a * d) = 0 := by
      have : p * r * (1 * (b * c) + l * (a * d)) = 0 := by linear_combination Fw7v
      exact (mul_eq_zero.mp this).resolve_left h
    exact mul_ne_zero (hss_key hA h10 e1 e2).1 h (by linear_combination F4)
  have hqs : q * s = 0 := by
    by_contra h
    have e1 : 1 * (a * d) + l * (b * c) = 0 := by
      have : q * s * (1 * (a * d) + l * (b * c)) = 0 := by linear_combination Fu
      exact (mul_eq_zero.mp this).resolve_left h
    have e2 : 1 * (b * c) + l * (a * d) = 0 := by
      have : q * s * (1 * (b * c) + l * (a * d)) = 0 := by linear_combination Fw
      exact (mul_eq_zero.mp this).resolve_left h
    exact mul_ne_zero (hss_key hA h10 e1 e2).2 h (by linear_combination F0)
  have hac : a * c = 0 := by
    by_contra h
    have e1 : 1 * (p * s) + l * (q * r) = 0 := by
      have : a * c * (1 * (p * s) + l * (q * r)) = 0 := by linear_combination Fuw7
      exact (mul_eq_zero.mp this).resolve_left h
    have e2 : 1 * (q * r) + l * (p * s) = 0 := by
      have : a * c * (1 * (q * r) + l * (p * s)) = 0 := by linear_combination Fuwv
      exact (mul_eq_zero.mp this).resolve_left h
    exact mul_ne_zero (hss_key hB h10 e1 e2).1 h (by linear_combination F4)
  have hbd : b * d = 0 := by
    by_contra h
    have e1 : 1 * (p * s) + l * (q * r) = 0 := by
      have : b * d * (1 * (p * s) + l * (q * r)) = 0 := by linear_combination F7
      exact (mul_eq_zero.mp this).resolve_left h
    have e2 : 1 * (q * r) + l * (p * s) = 0 := by
      have : b * d * (1 * (q * r) + l * (p * s)) = 0 := by linear_combination Fv
      exact (mul_eq_zero.mp this).resolve_left h
    exact mul_ne_zero (hss_key hB h10 e1 e2).2 h (by linear_combination F0)
  exact ⟨hss_diag_or_anti hA hac hbd, hss_diag_or_anti hB hpr hqs⟩

/-! ### Slots of a two-parity datum -/

omit [Field K] in
private theorem hss_par_aligned (A B : K × K × K × K) {i : Fin 9}
    (hi : i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) :
    parMu A B (sqU i) = B ∧ parMu A B (sqV i) = A ∧ parMu A B (sqW i) = A := by
  fin_cases i <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hi

omit [Field K] in
private theorem hss_par_mixed (A B : K × K × K × K) {i : Fin 9}
    (hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) :
    parMu A B (sqU i) = A ∧ parMu A B (sqV i) = B ∧ parMu A B (sqW i) = A := by
  fin_cases i <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd hi (by decide)

/-- Vanishing coefficients of a homogeneous face pullback. -/
private theorem hss_E {l : K} {i : Fin 9} {μ : Fin 8 → K × K × K × K} {k : ℕ}
    (hh : (facePull (sqFace i) μ (homFace l i)).IsHomogeneous k) (bu b7 bv bw : Bool)
    (hc : bu.toNat + b7.toNat + bv.toNat + bw.toNat ≠ k) :
    hss_cf bu (μ (sqU i)) true * hss_cf b7 (μ 7) true * hss_cf bv (μ (sqV i)) false *
          hss_cf bw (μ (sqW i)) false +
        l * (hss_cf bu (μ (sqU i)) false * hss_cf b7 (μ 7) false *
          hss_cf bv (μ (sqV i)) true * hss_cf bw (μ (sqW i)) true) = 0 := by
  rw [← hss_coeff_set]
  by_contra hne
  exact hc (by rw [← hss_card_set i]; exact hss_card_of_isHomogeneous hh _ hne)

/-! ## Homogeneous face pulls are monomial -/

section Hom

/-- **Homogeneous face pulls are monomial** (blueprint `thm:hss_hom`, any field): if the face
pullback of `homFace l i` under `parMu A B` (`l ≠ 0`, `A`, `B` invertible) is homogeneous of
degree two, then `A` and `B` are each diagonal or anti-diagonal, and for an aligned pairing
(`i ∉ M`) `A` is diagonal iff `B` is. A statement about pulls of one face pairing (Q18 k2
stabiliser input); no classification claim, not O2-complete, not BHCC. -/
theorem nT_of_facePull_homFace_parMu {l : K} {i : Fin 9} {A B : K × K × K × K} (hl : l ≠ 0)
    (hA : gdet A ≠ 0) (hB : gdet B ≠ 0)
    (hh : (facePull (sqFace i) (parMu A B) (homFace l i)).IsHomogeneous 2) :
    ((A.2.1 = 0 ∧ A.2.2.1 = 0) ∨ (A.1 = 0 ∧ A.2.2.2 = 0)) ∧
      ((B.2.1 = 0 ∧ B.2.2.1 = 0) ∨ (B.1 = 0 ∧ B.2.2.2 = 0)) ∧
      (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) →
        ((A.2.1 = 0 ∧ A.2.2.1 = 0) ↔ (B.2.1 = 0 ∧ B.2.2.1 = 0))) := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨p, q, r, s⟩ := B
  simp only [gdet] at hA hB
  have E := hss_E hh
  have h7 : parMu (a, b, c, d) (p, q, r, s) 7 = (p, q, r, s) := rfl
  by_cases hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))
  · obtain ⟨hu, hv, hw⟩ := hss_par_mixed (a, b, c, d) (p, q, r, s) hi
    have F0 := E false false false false (by decide)
    have Fu := E true false false false (by decide)
    have Fw := E false false false true (by decide)
    have F7 := E false true false false (by decide)
    have Fv := E false false true false (by decide)
    have Fuw7 := E true true false true (by decide)
    have Fuwv := E true false true true (by decide)
    have Fu7v := E true true true false (by decide)
    have Fw7v := E false true true true (by decide)
    have F4 := E true true true true (by decide)
    simp only [hu, hv, hw, h7, hss_cf, Bool.false_eq_true, ↓reduceIte] at F0 Fu Fw F7 Fv
    simp only [hu, hv, hw, h7, hss_cf, Bool.false_eq_true, ↓reduceIte] at Fuw7 Fuwv Fu7v Fw7v F4
    obtain ⟨h1, h2⟩ := hss_alg_mixed (l := l) hA hB (by linear_combination F0) (by linear_combination Fu)
      (by linear_combination Fw) (by linear_combination F7) (by linear_combination Fv)
      (by linear_combination Fuw7) (by linear_combination Fuwv) (by linear_combination Fu7v)
      (by linear_combination Fw7v) (by linear_combination F4)
    exact ⟨h1, h2, fun h ↦ absurd hi h⟩
  · obtain ⟨hu, hv, hw⟩ := hss_par_aligned (a, b, c, d) (p, q, r, s) hi
    have E1 := E true true true true (by decide)
    have E2 := E true true true false (by decide)
    have E3 := E true false false false (by decide)
    have E4 := E true false true true (by decide)
    have E5 := E false false false false (by decide)
    have E6 := E false false true false (by decide)
    simp only [hu, hv, hw, h7, hss_cf, Bool.false_eq_true, ↓reduceIte] at E1 E2 E3 E4 E5 E6
    obtain ⟨h1, h2, h3⟩ := hss_alg_aligned hl hA hB (by linear_combination E1)
      (by linear_combination E2) (by linear_combination E3) (by linear_combination E4)
      (by linear_combination E5) (by linear_combination E6)
    exact ⟨h1, h2, fun _ ↦ h3⟩

end Hom

/-! ## The degree is forced -/

section Deg

/-- **The degree is forced** (blueprint `thm:hss_deg`, any field): a homogeneous face pullback of
`homFace l i` under `parMu A B` (`l ≠ 0`, `A`, `B` invertible) has degree two. A statement about
pulls of one face pairing (Q18 k2 stabiliser input); no classification claim, not O2-complete,
not BHCC. -/
theorem isHomogeneous_two_of_facePull_homFace {l : K} {i : Fin 9} {A B : K × K × K × K} {k : ℕ}
    (hl : l ≠ 0) (hA : gdet A ≠ 0) (hB : gdet B ≠ 0)
    (hh : (facePull (sqFace i) (parMu A B) (homFace l i)).IsHomogeneous k) : k = 2 := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨p, q, r, s⟩ := B
  simp only [gdet] at hA hB
  have E := hss_E hh
  have h7 : parMu (a, b, c, d) (p, q, r, s) 7 = (p, q, r, s) := rfl
  by_contra hk
  by_cases hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))
  · obtain ⟨hu, hv, hw⟩ := hss_par_mixed (a, b, c, d) (p, q, r, s) hi
    have G1 := E true true false false (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
    have G2 := E false true false true (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
    simp only [hu, hv, hw, h7, hss_cf, Bool.false_eq_true, ↓reduceIte] at G1 G2
    have hxy : ¬ (p * s = 0 ∧ l * (q * r) = 0) := fun h ↦ by
      have : q * r = 0 := (mul_eq_zero.mp h.2).resolve_left hl
      exact hB (by rw [h.1, this]; ring)
    have key := hss_key hA hxy (by linear_combination G1) (by linear_combination G2)
    by_cases hk1 : k = 1
    · have G3 := E true true false true (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
      simp only [hu, hv, hw, h7, hss_cf, Bool.false_eq_true, ↓reduceIte] at G3
      exact key.1 (by linear_combination G3)
    · have G3 := E false true false false (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
      simp only [hu, hv, hw, h7, hss_cf, Bool.false_eq_true, ↓reduceIte] at G3
      exact key.2 (by linear_combination G3)
  · obtain ⟨hu, hv, hw⟩ := hss_par_aligned (a, b, c, d) (p, q, r, s) hi
    rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
    · have G1 := E true true false false (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
      have G2 := E true true true false (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
      have G3 := E true true true true (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
      simp only [hu, hv, hw, h7, hss_cf, Bool.false_eq_true, ↓reduceIte] at G1 G2 G3
      obtain ⟨hx, hy⟩ := hss_span (x := p * p) (y := l * (r * r)) hA (by linear_combination G1)
        (by linear_combination G2) (by linear_combination G3)
      have hp : p = 0 := by simpa using hx
      have hr : r = 0 := by simpa [hl] using hy
      exact hB (by rw [hp, hr]; ring)
    · have G1 := E false false false false (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
      have G2 := E false false true false (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
      have G3 := E false false true true (by simp only [Bool.toNat_true, Bool.toNat_false]; omega)
      simp only [hu, hv, hw, h7, hss_cf, Bool.false_eq_true, ↓reduceIte] at G1 G2 G3
      obtain ⟨hx, hy⟩ := hss_span (x := q * q) (y := l * (s * s)) hA (by linear_combination G1)
        (by linear_combination G2) (by linear_combination G3)
      have hq : q = 0 := by simpa using hx
      have hs : s = 0 := by simpa [hl] using hy
      exact hB (by rw [hq, hs]; ring)

end Deg

/-! ## Stabilisers of a face pairing -/

section Stab

private theorem hss_isHomogeneous_homFace (lam l : K) (i : Fin 9) :
    (C lam * homFace l i).IsHomogeneous 2 := by
  rw [hss_homFace_uvw]
  have hX : ∀ (m : K) (s t : Fin 8), (C m * (X s * X t) : MvPolynomial (Fin 8) K).IsHomogeneous 2 :=
    fun m s t ↦ by
      have h0 : (C m : MvPolynomial (Fin 8) K).IsHomogeneous 0 := isHomogeneous_C _ _
      have h1 : (X s : MvPolynomial (Fin 8) K).IsHomogeneous 1 := isHomogeneous_X _ _
      have h2 : (X t : MvPolynomial (Fin 8) K).IsHomogeneous 1 := isHomogeneous_X _ _
      have h := h0.mul (h1.mul h2)
      rwa [show 0 + (1 + 1) = 2 from rfl] at h
  have e : C lam * (X (sqU i) * X 7 + C l * X (sqV i) * X (sqW i)) =
      C lam * (X (sqU i) * X 7) + C (lam * l) * (X (sqV i) * X (sqW i) :
        MvPolynomial (Fin 8) K) := by
    rw [map_mul]; ring
  rw [e]
  exact (hX lam _ _).add (hX (lam * l) _ _)

/-- The coefficients of a face pairing at the boolean subsets. -/
private def hss_tgt (l : K) : Bool → Bool → Bool → Bool → K
  | true, true, false, false => 1
  | false, false, true, true => l
  | _, _, _, _ => 0

private theorem hss_set_eq1 (i : Fin 9) (bu b7 bv bw : Bool) :
    (({sqU i, 7} : Finset (Fin 8)) = hss_set i bu b7 bv bw) ↔
      (bu = true ∧ b7 = true ∧ bv = false ∧ bw = false) := by
  revert i bu b7 bv bw; decide

private theorem hss_set_eq2 (i : Fin 9) (bu b7 bv bw : Bool) :
    (({sqV i, sqW i} : Finset (Fin 8)) = hss_set i bu b7 bv bw) ↔
      (bu = false ∧ b7 = false ∧ bv = true ∧ bw = true) := by
  revert i bu b7 bv bw; decide

private theorem hss_coeff_rhs (lam l : K) (i : Fin 9) (bu b7 bv bw : Bool) :
    (C lam * homFace l i).coeff (Multiaffine.squarefreeExponent (hss_set i bu b7 bv bw)) =
      lam * hss_tgt l bu b7 bv bw := by
  rw [coeff_C_mul, hss_coeff_homFace]
  simp only [hss_set_eq1, hss_set_eq2]
  cases bu <;> cases b7 <;> cases bv <;> cases bw <;> simp [hss_tgt]

/-- **Stabilisers of a face pairing** (blueprint `thm:hss_stab`, any field): if the face pullback
of `homFace l i` under `parMu A B` (`l ≠ 0`, `A`, `B` invertible) is `λ · homFace l i` with
`λ ≠ 0`, then either both slot data are diagonal (with `(α δ')² = (δ α')²` on an aligned pairing),
or both are anti-diagonal (with `l² = 1` on a mixed pairing and `(β' γ)² = l² (β γ')²` on an
aligned one). A statement about pulls of one face pairing (Q18 k2 stabiliser input); no
classification claim, not O2-complete, not BHCC. -/
theorem stab_homFace_parMu {l lam : K} {i : Fin 9} {A B : K × K × K × K} (hl : l ≠ 0)
    (hlam : lam ≠ 0) (hA : gdet A ≠ 0) (hB : gdet B ≠ 0)
    (h : facePull (sqFace i) (parMu A B) (homFace l i) = C lam * homFace l i) :
    (A.2.1 = 0 ∧ A.2.2.1 = 0 ∧ B.2.1 = 0 ∧ B.2.2.1 = 0 ∧
        (i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) ∨ (A.1 * B.2.2.2) ^ 2 = (A.2.2.2 * B.1) ^ 2)) ∨
      (A.1 = 0 ∧ A.2.2.2 = 0 ∧ B.1 = 0 ∧ B.2.2.2 = 0 ∧
        (i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) → l ^ 2 = 1) ∧
        (i ∉ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) →
          (B.2.1 * A.2.2.1) ^ 2 = l ^ 2 * (A.2.1 * B.2.2.1) ^ 2)) := by
  have hh : (facePull (sqFace i) (parMu A B) (homFace l i)).IsHomogeneous 2 :=
    h ▸ hss_isHomogeneous_homFace lam l i
  have hT := nT_of_facePull_homFace_parMu hl hA hB hh
  have Q : ∀ bu b7 bv bw : Bool,
      hss_cf bu (parMu A B (sqU i)) true * hss_cf b7 (parMu A B 7) true *
          hss_cf bv (parMu A B (sqV i)) false * hss_cf bw (parMu A B (sqW i)) false +
        l * (hss_cf bu (parMu A B (sqU i)) false * hss_cf b7 (parMu A B 7) false *
          hss_cf bv (parMu A B (sqV i)) true * hss_cf bw (parMu A B (sqW i)) true) =
        lam * hss_tgt l bu b7 bv bw := fun bu b7 bv bw ↦ by
    rw [← hss_coeff_set, h, hss_coeff_rhs]
  have Qu7 := Q true true false false
  have Qvw := Q false false true true
  have Quv := Q true false true false
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨p, q, r, s⟩ := B
  simp only [gdet] at hA hB
  dsimp only at hT ⊢
  obtain ⟨hA', hB', hiff⟩ := hT
  have h7 : parMu (a, b, c, d) (p, q, r, s) 7 = (p, q, r, s) := rfl
  by_cases hi : i ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))
  · obtain ⟨hu, hv, hw⟩ := hss_par_mixed (a, b, c, d) (p, q, r, s) hi
    simp only [hu, hv, hw, h7, hss_cf, hss_tgt, Bool.false_eq_true, ↓reduceIte] at Qu7 Qvw Quv
    rcases hA' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl hi⟩
    · exfalso
      have had : a * d ≠ 0 := fun h0 ↦ hA (by linear_combination h0)
      have hqr : q * r ≠ 0 := fun h0 ↦ hB (by linear_combination -h0)
      exact mul_ne_zero had hqr (by linear_combination Quv)
    · exfalso
      have hbc : b * c ≠ 0 := fun h0 ↦ hA (by linear_combination -h0)
      have hps : p * s ≠ 0 := fun h0 ↦ hB (by linear_combination h0)
      exact mul_ne_zero hl (mul_ne_zero hbc hps) (by linear_combination Quv)
    · refine Or.inr ⟨rfl, rfl, rfl, rfl, fun _ ↦ ?_, fun h' ↦ absurd hi h'⟩
      have e : lam * (l ^ 2 - 1) = 0 := by linear_combination Qu7 - l * Qvw
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hlam)
  · obtain ⟨hu, hv, hw⟩ := hss_par_aligned (a, b, c, d) (p, q, r, s) hi
    simp only [hu, hv, hw, h7, hss_cf, hss_tgt, Bool.false_eq_true, ↓reduceIte] at Qu7 Qvw
    have hiff := hiff hi
    rcases hA' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr ?_⟩
      have e : l * (s * s * a * a - lam) = 0 := by linear_combination Qvw
      have hsa := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hl)
      linear_combination hsa - Qu7
    · exfalso
      obtain ⟨hq, hr⟩ := hiff.mp ⟨rfl, rfl⟩
      exact hB (by rw [hq, hr]; ring)
    · exfalso
      obtain ⟨hb, hc⟩ := hiff.mpr ⟨rfl, rfl⟩
      exact hA (by rw [hb, hc]; ring)
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, fun h' ↦ absurd h' hi, fun _ ↦ by
        linear_combination Qvw - l * Qu7⟩

end Stab

/-! ## Homogeneous pulls of the kind split -/

section Split

open IntegrableSystems.CubeType.HomRedFactor
  (polyMA_facePull vars_facePull_subset coeff_mul_of_disjoint cubePull_mul_of_disjoint)
open IntegrableSystems.CubeType.HomRedQuadPull (quadPoly)
open IntegrableSystems.CubeType.HomRedSqQuad
  (sqQuad SqQData vars_quadPoly_subset_compl sqQuad_ne_zero polyMA_sqQuad)
open IntegrableSystems.CubeType.HomRedSqPull (vars_homFace_subset)

private theorem hss_polyMA_add {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P + Q) := fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP v) (hQ v))

private theorem hss_polyMA_sum {ι : Type*} (I : Finset ι) (F : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, PolyMA (F i)) : PolyMA (∑ i ∈ I, F i) := fun v ↦
  (degreeOf_sum_le v I F).trans (Finset.sup_le fun i hi ↦ h i hi v)

private theorem hss_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

private theorem hss_polyMA_XX {s t : Fin 8} (hst : s ≠ t) :
    PolyMA (X s * X t : MvPolynomial (Fin 8) K) := by
  have := IntegrableSystems.CubeType.HomRedDecl.polyMA_mono (K := K) {s, t}
  rwa [IntegrableSystems.CubeType.HomRedDecl.mono, prod_pair hst] at this

private theorem hss_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  rw [hss_homFace_uvw, mul_assoc]
  exact hss_polyMA_add (hss_polyMA_XX (hss_u7 i))
    (hss_polyMA_C_mul (hss_polyMA_XX (hss_vw i)) l)

private theorem hss_polyMA_quadPoly (q : Fin 8 → Fin 8 → K) : PolyMA (quadPoly q) := by
  refine hss_polyMA_sum _ _ fun s _ ↦ hss_polyMA_sum _ _ fun t _ ↦ ?_
  split_ifs with h
  · exact hss_polyMA_C_mul (hss_polyMA_XX h.ne) _
  · intro v; simp

/-- A support monomial of a multi-affine polynomial is squarefree. -/
private theorem hss_sqExp_support {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {d : Fin 8 →₀ ℕ} (hd : d ∈ P.support) : Multiaffine.squarefreeExponent d.support = d :=
  Multiaffine.squarefreeExponent_support_eq d fun v ↦ (degreeOf_le_iff.mp (hP v)) d hd

omit [Field K] in
private theorem hss_weight_sqExp (W : Finset (Fin 8)) :
    Finsupp.weight 1 (Multiaffine.squarefreeExponent W) = W.card := by
  rw [Finsupp.weight_apply, Finsupp.sum, Multiaffine.squarefreeExponent_support]
  simp [Multiaffine.squarefreeExponent_apply]

/-- Two-parity pulls of nonzero multi-affine polynomials by invertible data are nonzero. -/
private theorem hss_cubePull_parMu_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : P ≠ 0) {A B : K × K × K × K} (hA : gdet A ≠ 0) (hB : gdet B ≠ 0) :
    cubePull P (parMu A B) ≠ 0 := by
  intro h
  have key := cubePull_cubePull hP (parMu A B) (parMu (gadj A) (gadj B))
  have hμ : (fun k ↦ gmul (parMu A B k) (parMu (gadj A) (gadj B) k)) =
      fun k ↦ (gdet (parMu A B k), 0, 0, gdet (parMu A B k)) := by
    funext k; fin_cases k <;> simp [parMu, gmul_gadj]
  rw [hμ, cubePull_scalar_all hP (fun k ↦ gdet (parMu A B k)), h] at key
  have hz : cubePull (0 : MvPolynomial (Fin 8) K) (parMu (gadj A) (gadj B)) = 0 := by
    simp [cubePull]
  rw [hz] at key
  have hd : (∏ k, gdet (parMu A B k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ by fin_cases k <;> simpa [parMu]
  exact mul_ne_zero (by rwa [Ne, C_eq_zero]) h0 key.symm

/-- **Homogeneous pulls of the kind split** (blueprint `thm:hss_split`, any field): if
`κ · cubePull (sqQuad l i q) (parMu A B)` is homogeneous of degree four (`SqQData l i q`,
`κ ≠ 0`, `A`, `B` invertible), the face pullback of `homFace l i` is homogeneous of degree two.
A statement about pulls of one face pairing (Q18 k2 stabiliser input); no classification claim,
not O2-complete, not BHCC. -/
theorem isHomogeneous_facePull_of_cubePull_sqQuad {l κ : K} {i : Fin 9}
    {q : Fin 8 → Fin 8 → K} {A B : K × K × K × K} (hd : SqQData l i q) (hκ : κ ≠ 0)
    (hA : gdet A ≠ 0) (hB : gdet B ≠ 0)
    (hh : (C κ * cubePull (sqQuad l i q) (parMu A B)).IsHomogeneous 4) :
    (facePull (sqFace i) (parMu A B) (homFace l i)).IsHomogeneous 2 := by
  have hU := hd.2.2.2.1
  set F := facePull (sqFace i) (parMu A B) (homFace l i) with hFdef
  set G := facePull (sqFace i)ᶜ (parMu A B) (quadPoly q) with hGdef
  have hFMA : PolyMA F := polyMA_facePull _ _ _
  have hGMA : PolyMA G := polyMA_facePull _ _ _
  have hFV : F.vars ⊆ sqFace i := vars_facePull_subset _ _ _
  have hGU : G.vars ⊆ (sqFace i)ᶜ := vars_facePull_subset _ _ _
  have hcube : cubePull (sqQuad l i q) (parMu A B) = F * G := by
    rw [sqQuad, cubePull_mul_of_disjoint (hss_polyMA_homFace l i) (hss_polyMA_quadPoly q)
      (vars_homFace_subset l i) (vars_quadPoly_subset_compl hU) disjoint_compl_right,
      union_compl, compl_univ, prod_empty, mul_one]
  have hne : F * G ≠ 0 := by
    rw [← hcube]
    exact hss_cubePull_parMu_ne_zero (polyMA_sqQuad l i hU) (sqQuad_ne_zero hd) hA hB
  have hFGMA : PolyMA (F * G) := by
    rw [← hcube]; exact polyMA_cubePull _ _
  have hcm := coeff_mul_of_disjoint hFMA hGMA hFV hGU (disjoint_compl_right (a := sqFace i))
  obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hne)
  have hW0 := hss_sqExp_support hFGMA hd0
  have hc0 : (F * G).coeff (Multiaffine.squarefreeExponent d0.support) ≠ 0 := by
    rw [hW0]; exact mem_support_iff.mp hd0
  rw [hcm, if_pos (by rw [union_compl]; exact subset_univ _)] at hc0
  set W' := d0.support ∩ (sqFace i)ᶜ with hW'
  have hG0 : G.coeff (Multiaffine.squarefreeExponent W') ≠ 0 := right_ne_zero_of_mul hc0
  have hW'U : W' ⊆ (sqFace i)ᶜ := inter_subset_right
  have hdeg : F.IsHomogeneous (4 - W'.card) := by
    intro d hdF
    have hdS : d ∈ F.support := mem_support_iff.mpr hdF
    have hsq := hss_sqExp_support hFMA hdS
    set W := d.support with hWdef
    have hWV : W ⊆ sqFace i := fun v hv ↦ hFV ((mem_vars_iff_mem_support v).mpr ⟨d, hdS, hv⟩)
    have hFW : F.coeff (Multiaffine.squarefreeExponent W) ≠ 0 := by rw [hsq]; exact hdF
    have hdisj : Disjoint W W' :=
      disjoint_of_subset_left hWV (disjoint_of_subset_right hW'U disjoint_compl_right)
    have e1 : (W ∪ W') ∩ sqFace i = W := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hWV,
        disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hW'U disjoint_compl_left),
        union_empty]
    have e2 : (W ∪ W') ∩ (sqFace i)ᶜ = W' := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hW'U,
        disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hWV disjoint_compl_right),
        empty_union]
    have hprod : (C κ * (F * G)).coeff (Multiaffine.squarefreeExponent (W ∪ W')) ≠ 0 := by
      rw [coeff_C_mul, hcm, if_pos (by rw [union_compl]; exact subset_univ _), e1, e2]
      exact mul_ne_zero hκ (mul_ne_zero hFW hG0)
    rw [← hcube] at hprod
    have hc4 := hss_card_of_isHomogeneous hh _ hprod
    rw [card_union_of_disjoint hdisj] at hc4
    rw [← hsq, hss_weight_sqExp]
    omega
  have h2 := isHomogeneous_two_of_facePull_homFace hd.1 hA hB hdeg
  rwa [h2] at hdeg

end Split

end

end IntegrableSystems.CubeType.HomRedSqStab
