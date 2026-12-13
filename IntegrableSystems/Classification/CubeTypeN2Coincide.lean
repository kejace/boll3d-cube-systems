module

public import IntegrableSystems.Classification.CubeTypeN2Flatten

/-!
# N2 support: the coincidence exclusion

Infrastructure toward the exclusion of irreducible multi-affine `R` with `0 ∉ vars R`,
`1 ∈ vars R` (blueprint chapter `Classification_CubeTypeN2Coincide`). The cross polynomial
`C₀₁` is restricted to the coincidence subspace `x₂₃ = x₁₃`, `x₂₄ = x₁₄` of the initial data,
where it factors.

* `homog_update_slot`, `homog_evalP_update_of_not_mem`, `map_homog`: homogenization is affine
  in each pair, ignores an unread slot, and commutes with algebra maps.
* `slotDet`, `cross_update_slot`: the slot determinant and the cross of two vectors differing in
  one slot.
* `coin₁₂`, `coinDet`, `coin_upper_rows`, `coin_lower_rows`, `coin_cross_factor`: the
  coincidence substitution and the factorization `σ(C₀₁) = -(Δ(R) · slotDet₁ · (X₁ - X₂))`
  for `0 ∉ vars R` (a polynomial identity).
* `coin_lower_ne_zero`, `not_genericAgree_of_coinDet`: over an infinite field, irreducible
  multi-affine `R` with `0 ∉ vars R`, `1 ∈ vars R`, `Δ(R) ≠ 0` has no generic agreement.
* `eval_slotDet`, `eval_coinDet`, `diag₅₆`, `coinDet_ne_zero`, `not_genericAgree_of_diag`:
  `Δ(R) ≠ 0` when `6 ∈ vars R` and `diag₅₆ D₃ ≠ 0`.
* `diag₄₅`, `not_genericAgree_of_diag_rev`, `not_genericAgree_vars_full_of_nondeg`: the image
  under `ρ = Symmetry.gen 2`, and the support `{1, …, 7}` outside the doubly degenerate
  residual `(Y₅ - Y₆) ∣ D₃`, `(Y₄ - Y₅) ∣ D₁`.

Scope: exclusion over infinite fields for irreducible multi-affine `R` with the stated
hypotheses only. The support `{1, …, 7}` stays open on the doubly degenerate residual. Not an
N2 classification, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — homogenization in one slot -/

section Slot

variable {K : Type*} [Field K]

private theorem term_update {A : Type*} [CommRing A] (j : Fin 8) (n d : Fin 8 → A) (x y : A)
    (S : Finset (Fin 8)) :
    (∏ i ∈ S, update n j y i) * ∏ i ∈ Sᶜ, (update d j x i - update n j y i) =
      (if j ∈ S then y else x - y) * ((∏ i ∈ S \ {j}, n i) * ∏ i ∈ Sᶜ \ {j}, (d - n) i) := by
  have hsub : (fun i ↦ update d j x i - update n j y i) = update (d - n) j (x - y) := by
    ext i; by_cases hi : i = j
    · subst hi; simp
    · simp [update_of_ne hi]
  rw [show (∏ i ∈ Sᶜ, (update d j x i - update n j y i)) =
      ∏ i ∈ Sᶜ, update (d - n) j (x - y) i from by rw [← hsub]]
  by_cases hj : j ∈ S
  · have hj' : j ∉ Sᶜ := by simpa using hj
    rw [Finset.prod_update_of_mem hj, Finset.prod_update_of_notMem hj',
      Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
      Finset.erase_eq_of_notMem hj']
    simp only [hj, ↓reduceIte]
    ring
  · have hj' : j ∈ Sᶜ := by simpa using hj
    rw [Finset.prod_update_of_notMem hj, Finset.prod_update_of_mem hj',
      Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
      Finset.erase_eq_of_notMem hj]
    simp only [hj, ↓reduceIte]
    ring

/-- **Affine dependence on one pair**: `homog (…, (p, q) at j, …) =
p * homog (…, (1, 1), …) + (q - p) * homog (…, (0, 1), …)`. General-slot version of
`homog_update_seven`. -/
theorem homog_update_slot {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)
    (j : Fin 8) (n d : Fin 8 → A) (a b : A) :
    homog Q (update n j a) (update d j b) =
      a * homog Q (update n j 1) (update d j 1) +
        (b - a) * homog Q (update n j 0) (update d j 1) := by
  simp only [homog, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [term_update, term_update, term_update]
  split_ifs <;> ring

/-- **An unread slot**: if `j ∉ vars R`, the homogenization of `evalP R` depends on the pair
at `j` only through its denominator, `homog (…, (p, q), …) = q * homog (…, (0, 1), …)`. -/
theorem homog_evalP_update_of_not_mem {A : Type*} [CommRing A] [Algebra K A]
    {R : MvPolynomial (Fin 8) K} {j : Fin 8} (hj : j ∉ R.vars) (n d : Fin 8 → A) (p q : A) :
    homog (evalP R) (update n j p) (update d j q) =
      q * homog (evalP R) (update n j 0) (update d j 1) := by
  have h10 : homog (evalP R) (update n j 1) (update d j 1) =
      homog (evalP R) (update n j 0) (update d j 1) := by
    simp only [homog]
    refine Fintype.sum_equiv
      (symmDiff_left_involutive ({j} : Finset (Fin 8))).toPerm _ _ fun S ↦ ?_
    simp only [Involutive.coe_toPerm]
    rw [term_update, term_update]
    have hS1 : (symmDiff S {j}) \ {j} = S \ {j} := by
      ext i; by_cases hi : i = j <;> simp [hi]
    have hS2 : (symmDiff S {j})ᶜ \ {j} = Sᶜ \ {j} := by
      ext i; by_cases hi : i = j <;> simp [hi]
    have hQ : evalP R (boolVec (symmDiff S {j})) = evalP R (boolVec S) := by
      refine evalP_congr_vars fun v hv ↦ ?_
      have hvj : v ≠ j := fun h ↦ hj (h ▸ hv)
      simp [boolVec, Finset.mem_symmDiff, hvj]
    have hmem : j ∈ symmDiff S {j} ↔ j ∉ S := by simp [Finset.mem_symmDiff]
    rw [hS1, hS2, hQ]
    by_cases hjS : j ∈ S
    · simp [hjS, hmem.not.mpr (not_not.mpr hjS)]
    · simp [hjS, hmem.mpr hjS]
  rw [homog_update_slot, h10]
  ring

/-- **Algebra maps commute with homogenization.** Project-local. -/
theorem map_homog {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) :
    φ (homog Q n d) = homog Q (φ ∘ n) (φ ∘ d) := by
  simp only [homog, map_sum, map_mul, map_prod, map_sub, AlgHom.commutes, comp_apply]

/-- A slot not read by `R` whose denominator is `1` may be replaced by the pair `(0, 1)`. -/
theorem homog_evalP_slot_zero {A : Type*} [CommRing A] [Algebra K A]
    {R : MvPolynomial (Fin 8) K} {j : Fin 8} (hj : j ∉ R.vars) (n d : Fin 8 → A)
    (hd : d j = 1) : homog (evalP R) n d = homog (evalP R) (update n j 0) d := by
  have h := homog_evalP_update_of_not_mem (K := K) hj n d (n j) 1
  rw [update_eq_self, ← hd, update_eq_self] at h
  rw [h, hd, one_mul]

variable (Q : (Fin 8 → K) → K)

/-- **Slot determinant**: with `H^{pq}_{rs} = homog (n[j ↦ p][7 ↦ r], d[j ↦ q][7 ↦ s])`,
`slotDet = H^{11}_{01} H^{01}_{10} - H^{01}_{01} H^{11}_{10}`. -/
def slotDet {A : Type*} [CommRing A] [Algebra K A] (j : Fin 8) (n d : Fin 8 → A) : A :=
  homog Q (update (update n j 1) 7 0) (update (update d j 1) 7 1) *
      homog Q (update (update n j 0) 7 1) (update (update d j 1) 7 0) -
    homog Q (update (update n j 0) 7 0) (update (update d j 1) 7 1) *
      homog Q (update (update n j 1) 7 1) (update (update d j 1) 7 0)

/-- **Cross in one slot**: for two vectors differing only in the pair at `j ≠ 7`, the cross of
the constant terms and slopes in the top is `slotDet * (p q' - q p')`. -/
theorem cross_update_slot {A : Type*} [CommRing A] [Algebra K A] {j : Fin 8} (hj : j ≠ 7)
    (n d : Fin 8 → A) (p q p' q' : A) :
    homog Q (update (update n j p) 7 0) (update (update d j q) 7 1) *
        homog Q (update (update n j p') 7 1) (update (update d j q') 7 0) -
      homog Q (update (update n j p') 7 0) (update (update d j q') 7 1) *
        homog Q (update (update n j p) 7 1) (update (update d j q) 7 0) =
      slotDet Q j n d * (p * q' - q * p') := by
  have hs (a b r s : A) := homog_update_slot Q j (update n 7 r) (update d 7 s) a b
  simp only [slotDet, update_comm hj]
  rw [hs p q 0 1, hs p' q' 1 0, hs p' q' 0 1, hs p q 1 0]
  ring

/-- Algebra maps commute with the slot determinant. -/
theorem map_slotDet {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (j : Fin 8) (n d : Fin 8 → A) :
    φ (slotDet Q j n d) = slotDet Q j (φ ∘ n) (φ ∘ d) := by
  simp only [slotDet, map_sub, map_mul, map_homog, comp_update, map_one, map_zero]

variable {Q}

/-- In a slot determinant of `evalP R`, a slot `i ∉ vars R` other than `j, 7` with
denominator `1` may be replaced by the pair `(0, 1)`. -/
theorem slotDet_evalP_slot_zero {A : Type*} [CommRing A] [Algebra K A]
    {R : MvPolynomial (Fin 8) K} {i j : Fin 8} (hi : i ∉ R.vars) (hij : i ≠ j) (hi7 : i ≠ 7)
    (n d : Fin 8 → A) (hd : d i = 1) :
    slotDet (evalP R) j n d = slotDet (evalP R) j (update n i 0) d := by
  have key : ∀ a r s : A, homog (evalP R) (update (update n j a) 7 r) (update (update d j 1) 7 s) =
      homog (evalP R) (update (update (update n i 0) j a) 7 r) (update (update d j 1) 7 s) := by
    intro a r s
    rw [homog_evalP_slot_zero hi _ _ (by simp [update_of_ne hij, update_of_ne hi7, hd])]
    congr 1
    ext k
    simp only [update_apply]
    split_ifs <;> simp_all
  simp only [slotDet, key]

end Slot

/-! ## Project-local Mathlib supplement — the coincidence substitution -/

noncomputable section Coincide

variable {K : Type*} [Field K]

/-- The **coincidence substitution** `X₈ ↦ X₆`, `X₉ ↦ X₇` (initial data `x₂₃ = x₁₃`,
`x₂₄ = x₁₄`), identity on the other coordinates. -/
def coin₁₂ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval fun k ↦ if k = 8 then X 6 else if k = 9 then X 7 else X k

/-- The point substitution of `coin₁₂`: `z[8 ↦ z₆][9 ↦ z₇]`. -/
def coinPt₁₂ (z : Fin 11 → K) : Fin 11 → K :=
  update (update z 8 (z 6)) 9 (z 7)

/-- Evaluation after the coincidence substitution is evaluation at the substituted point. -/
theorem eval_coin₁₂ (z : Fin 11 → K) (P : MvPolynomial (Fin 11) K) :
    eval z (coin₁₂ P) = eval (coinPt₁₂ z) P := by
  rw [coin₁₂, eval_aeval_eq]
  congr 2
  funext k
  fin_cases k <;> simp [coinPt₁₂]

/-- The **coincidence determinant** `Δ(R)`: the slot-`6` determinant of upper face `0`,
restricted to the coincidence subspace. -/
def coinDet (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 11) K :=
  coin₁₂ (slotDet (evalP R) 6 (upperN (evalP R) 0 0) (upperD (evalP R) 1 0))

/-- **The substituted upper rows**: on the coincidence subspace, upper rows `0, 1` differ only
at slot `0` (numerator) and slot `6`. -/
theorem coin_upper_rows (Q : (Fin 8 → K) → K) (c : MvPolynomial (Fin 11) K) :
    coin₁₂ ∘ upperN Q c 1 =
        update (update (coin₁₂ ∘ upperN Q c 0) 0 (X 2)) 6 (coin₁₂ (-lowerB Q 3)) ∧
      coin₁₂ ∘ upperD Q c 1 = update (coin₁₂ ∘ upperD Q c 0) 6 (coin₁₂ (lowerA Q 3)) := by
  constructor <;> funext k <;> fin_cases k <;> simp [upperN, upperD, coin₁₂]

/-- **The substituted lower rows**: on the coincidence subspace, lower faces `134, 234` differ
only at slot `1`. -/
theorem coin_lower_rows (c : MvPolynomial (Fin 11) K) :
    coin₁₂ ∘ lowerVec c 3 = update (coin₁₂ ∘ lowerVec c 2) 1 (X 2) := by
  funext k; fin_cases k <;> simp [lowerVec, coin₁₂]

private theorem coin_lowerB (Q : (Fin 8 → K) → K) (ℓ : Fin 4) :
    coin₁₂ (lowerB Q ℓ) = homog Q (coin₁₂ ∘ lowerVec 0 ℓ) 1 := by
  rw [lowerB, map_homog]
  congr 1
  funext k
  simp

private theorem coin_lowerA (Q : (Fin 8 → K) → K) (ℓ : Fin 4) :
    coin₁₂ (lowerA Q ℓ) = homog Q (update (coin₁₂ ∘ lowerVec 0 ℓ) 7 1) (update 1 7 0) := by
  have h1 : coin₁₂ ∘ lowerVec (1 : MvPolynomial (Fin 11) K) ℓ =
      update (coin₁₂ ∘ lowerVec 0 ℓ) 7 1 := by
    funext k; fin_cases ℓ <;> fin_cases k <;> simp [lowerVec]
  have h0 : update (coin₁₂ ∘ lowerVec (0 : MvPolynomial (Fin 11) K) ℓ) 7 0 =
      coin₁₂ ∘ lowerVec 0 ℓ := by
    funext k; fin_cases ℓ <;> fin_cases k <;> simp [lowerVec]
  have h11 : update (1 : Fin 8 → MvPolynomial (Fin 11) K) 7 1 = 1 := by
    funext k; by_cases hk : k = 7
    · subst hk; simp
    · simp [update_of_ne hk]
  have hc1 : coin₁₂ ∘ (1 : Fin 8 → MvPolynomial (Fin 11) K) = 1 := by funext k; simp
  rw [lowerA, map_sub, map_homog, coin_lowerB, hc1, h1, homog_update_seven, h11, h0]
  ring

private theorem coin_X (k : Fin 11) :
    coin₁₂ (X k : MvPolynomial (Fin 11) K) = if k = 8 then X 6 else if k = 9 then X 7 else X k := by
  simp [coin₁₂]

private theorem lowerVec_two_eq :
    coin₁₂ ∘ lowerVec (0 : MvPolynomial (Fin 11) K) 2 =
      update (coin₁₂ ∘ lowerVec (0 : MvPolynomial (Fin 11) K) 2) 1 (X 1) := by
  funext k; fin_cases k <;> simp [lowerVec, coin_X]

private theorem update_one_one {A : Type*} [CommRing A] (j : Fin 8) :
    update (1 : Fin 8 → A) j 1 = 1 :=
  update_eq_self_iff.mpr rfl

private theorem coin_lower_B (Q : (Fin 8 → K) → K) {ℓ : Fin 4} (p : MvPolynomial (Fin 11) K)
    (h : coin₁₂ ∘ lowerVec (0 : MvPolynomial (Fin 11) K) ℓ =
      update (coin₁₂ ∘ lowerVec (0 : MvPolynomial (Fin 11) K) 2) 1 p) :
    coin₁₂ (lowerB Q ℓ) = homog Q (update (update (coin₁₂ ∘ lowerVec 0 2) 1 p) 7 0)
      (update (update 1 1 1) 7 1) := by
  rw [coin_lowerB, h, update_one_one, update_one_one]
  congr 1
  refine (update_eq_self_iff.mpr ?_).symm
  simp [lowerVec]

private theorem coin_lower_A (Q : (Fin 8 → K) → K) {ℓ : Fin 4} (p : MvPolynomial (Fin 11) K)
    (h : coin₁₂ ∘ lowerVec (0 : MvPolynomial (Fin 11) K) ℓ =
      update (coin₁₂ ∘ lowerVec (0 : MvPolynomial (Fin 11) K) 2) 1 p) :
    coin₁₂ (lowerA Q ℓ) = homog Q (update (update (coin₁₂ ∘ lowerVec 0 2) 1 p) 7 1)
      (update (update 1 1 1) 7 0) := by
  rw [coin_lowerA, h, update_one_one]

private theorem upperN_row0 {Q : (Fin 8 → K) → K} {N₀ : Fin 8 → MvPolynomial (Fin 11) K}
    (hN₀ : N₀ = update (coin₁₂ ∘ upperN Q 0 0) 0 0) (r : MvPolynomial (Fin 11) K) :
    update (coin₁₂ ∘ upperN Q r 0) 0 0 = update (update N₀ 6 (coin₁₂ (-lowerB Q 2))) 7 (coin₁₂ r) := by
  subst hN₀; funext k; fin_cases k <;> simp [upperN]

private theorem upperN_row1 {Q : (Fin 8 → K) → K} {N₀ : Fin 8 → MvPolynomial (Fin 11) K}
    (hN₀ : N₀ = update (coin₁₂ ∘ upperN Q 0 0) 0 0) (r : MvPolynomial (Fin 11) K) :
    update (coin₁₂ ∘ upperN Q r 1) 0 0 = update (update N₀ 6 (coin₁₂ (-lowerB Q 3))) 7 (coin₁₂ r) := by
  subst hN₀; funext k; fin_cases k <;> simp [upperN, coin_X]

private theorem upperD_row0 {Q : (Fin 8 → K) → K} {D : Fin 8 → MvPolynomial (Fin 11) K}
    (hD : D = coin₁₂ ∘ upperD Q 1 0) (s : MvPolynomial (Fin 11) K) :
    coin₁₂ ∘ upperD Q s 0 = update (update D 6 (coin₁₂ (lowerA Q 2))) 7 (coin₁₂ s) := by
  subst hD; funext k; fin_cases k <;> simp [upperD]

private theorem upperD_row1 {Q : (Fin 8 → K) → K} {D : Fin 8 → MvPolynomial (Fin 11) K}
    (hD : D = coin₁₂ ∘ upperD Q 1 0) (s : MvPolynomial (Fin 11) K) :
    coin₁₂ ∘ upperD Q s 1 = update (update D 6 (coin₁₂ (lowerA Q 3))) 7 (coin₁₂ s) := by
  subst hD; funext k; fin_cases k <;> simp [upperD]

/-- **Factorization of the cross on the coincidence subspace**: for `0 ∉ vars R`,
`σ(C₀₁) = -(Δ(R) · slotDet₁(σ ∘ lowerVec 0 2, 1) · (X₁ - X₂))`. A polynomial identity; no
regularity is used. -/
theorem coin_cross_factor {R : MvPolynomial (Fin 8) K} (h0 : (0 : Fin 8) ∉ R.vars) :
    coin₁₂ (crossPoly (evalP R) 0 1) =
      -(coinDet R * slotDet (evalP R) 1 (coin₁₂ ∘ lowerVec 0 2) 1 * (X 1 - X 2)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = evalP R := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N, N = update (coin₁₂ ∘ upperN Q 0 0) 0 0 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = coin₁₂ ∘ upperD Q 1 0 := ⟨_, rfl⟩
  rw [← hQ]
  have hlow : coin₁₂ (lowerB Q 2) * coin₁₂ (lowerA Q 3) -
      coin₁₂ (lowerB Q 3) * coin₁₂ (lowerA Q 2) =
        slotDet Q 1 (coin₁₂ ∘ lowerVec 0 2) 1 * (X 1 - X 2) := by
    rw [coin_lower_B Q (X 1) lowerVec_two_eq, coin_lower_B Q (X 2) (coin_lower_rows 0),
      coin_lower_A Q (X 1) lowerVec_two_eq, coin_lower_A Q (X 2) (coin_lower_rows 0),
      cross_update_slot Q (j := 1) (by decide)]
    ring
  have hU (r s : MvPolynomial (Fin 11) K) (i : Fin 4) :
      coin₁₂ (homog Q (upperN Q r i) (upperD Q s i)) =
        homog Q (update (coin₁₂ ∘ upperN Q r i) 0 0) (coin₁₂ ∘ upperD Q s i) := by
    rw [map_homog, hQ, homog_evalP_slot_zero h0 _ _ (by fin_cases i <;> simp [upperD])]
  have hΔ : coinDet R = slotDet Q 6 N₀ D := by
    subst hQ hN₀ hD
    rw [coinDet, map_slotDet, slotDet_evalP_slot_zero h0 (by decide) (by decide) _ _
      (by simp [upperD])]
  have hup : coin₁₂ (crossPoly Q 0 1) =
      slotDet Q 6 N₀ D * (coin₁₂ (-lowerB Q 2) * coin₁₂ (lowerA Q 3) -
        coin₁₂ (lowerA Q 2) * coin₁₂ (-lowerB Q 3)) := by
    rw [crossPoly, upperB, upperA, upperB, upperA, map_sub, map_mul, map_mul, hU, hU, hU, hU,
      upperN_row0 hN₀, upperN_row1 hN₀, upperN_row0 hN₀, upperN_row1 hN₀, upperD_row0 hD,
      upperD_row1 hD, upperD_row0 hD, upperD_row1 hD]
    simp only [map_zero, map_one]
    rw [cross_update_slot Q (j := 6) (by decide)]
  rw [hup, hΔ, map_neg, map_neg]
  linear_combination (-(slotDet Q 6 N₀ D)) * hlow

private theorem eval_comp_update {τ : Type*} (z : τ → K) (v : Fin 8 → MvPolynomial τ K)
    (i : Fin 8) (a : MvPolynomial τ K) :
    (fun k ↦ eval z (update v i a k)) = update (fun k ↦ eval z (v k)) i (eval z a) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [update_of_ne hk]

/-- **Evaluating a slot determinant with unit denominators**: for multi-affine `R` and `j ≠ 7`,
`eval z (slotDet (evalP R) j n 1) = D_j(n(z))`. -/
theorem eval_slotDet_one {τ : Type*} {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {j : Fin 8}
    (hj : j ≠ 7) (n : Fin 8 → MvPolynomial τ K) (z : τ → K) :
    eval z (slotDet (evalP R) j n 1) =
      eval (fun k ↦ eval z (n k)) (splitA₀ R j * splitB₁ R j - splitA₁ R j * splitB₀ R j) := by
  have hQ := multiAffine_evalP hR
  set f : Fin 8 → K := fun k ↦ eval z (n k) with hf
  have h1 : (fun k ↦ eval z ((1 : Fin 8 → MvPolynomial τ K) k)) = 1 := by funext k; simp
  have hS (e : K) : homog (evalP R) (update (update f j e) 7 1) (update 1 7 0) =
      eval f (splitA₀ R j) + eval f (splitA₁ R j) * e := by
    rw [homog_update_seven, update_one_one, homog_one hQ, homog_one hQ, ← slope_update_split hR hj,
      slope]
    ring
  have hC (e : K) : homog (evalP R) (update (update f j e) 7 0) 1 =
      eval f (splitB₀ R j) + eval f (splitB₁ R j) * e := by
    rw [homog_one hQ, const_update_split hR hj]
  simp only [slotDet, map_sub, map_mul, eval_homog, eval_comp_update, map_one, map_zero]
  rw [h1, update_one_one, update_one_one, hS, hS, hC, hC]
  ring

/-- **The lower factor is nonzero**: for irreducible multi-affine `R` with `deg₇ R = 1` and
`1 ∈ vars R`, `slotDet₁(σ ∘ lowerVec 0 2, 1) ≠ 0` (it is a renaming of `D₁ ≠ 0`). -/
theorem coin_lower_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h7 : R.degreeOf 7 = 1) (h1 : (1 : Fin 8) ∈ R.vars) :
    slotDet (evalP R) 1 (coin₁₂ ∘ lowerVec (0 : MvPolynomial (Fin 11) K) 2) 1 ≠ 0 := by
  have hD := splitDet_ne_zero hirr hR h7 (t := 1) (by decide) h1
  set c : Fin 8 → Fin 11 := ![0, 1, 3, 4, 6, 7, 10, 2] with hc_def
  have hc : Injective c := by decide
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (rename_ne_zero_of_injective hc hD)
  intro h0
  apply hz
  rw [eval_rename_of_eq (L := fun k ↦ eval z ((coin₁₂ ∘ lowerVec 0 2) k)), ←
    eval_slotDet_one hR (by decide), h0, map_zero]
  intro v hv
  obtain ⟨hv1, hv7, -⟩ := mem_vars_splitDet hv
  fin_cases v <;> simp_all [lowerVec, coin_X]

/-- **Coincidence exclusion**: over an infinite field, an irreducible multi-affine `R` with
`0 ∉ vars R`, `1 ∈ vars R` and nonzero coincidence determinant `Δ(R)` has no generic agreement.
Scope: one sufficient condition; not an N2 classification, not O2, not BHCC. -/
theorem not_genericAgree_of_coinDet [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h0 : (0 : Fin 8) ∉ R.vars)
    (h1 : (1 : Fin 8) ∈ R.vars) (hΔ : coinDet R ≠ 0) : ¬ GenericAgree (evalP R) := by
  intro h
  have h7 := degreeOf_seven_of_genericAgree hR h
  have hC := ((genericAgree_iff (multiAffine_evalP hR)).mp h).2.1
  have e := coin_cross_factor h0
  rw [hC, map_zero, eq_comm, neg_eq_zero] at e
  have hX : (X 1 - X 2 : MvPolynomial (Fin 11) K) ≠ 0 :=
    sub_ne_zero.mpr ((X_injective (σ := Fin 11) (R := K)).ne (by decide))
  exact mul_ne_zero (mul_ne_zero hΔ (coin_lower_ne_zero hirr hR h7 h1)) hX e

end Coincide

/-! ## Project-local Mathlib supplement — evaluating slot determinants -/

noncomputable section SlotEval

variable {K : Type*} [Field K]

/-- Evaluation commutes with the slot determinant. -/
theorem eval_slotDet_comm {τ : Type*} (Q : (Fin 8 → K) → K) (j : Fin 8)
    (n d : Fin 8 → MvPolynomial τ K) (z : τ → K) :
    eval z (slotDet Q j n d) = slotDet Q j (fun k ↦ eval z (n k)) (fun k ↦ eval z (d k)) := by
  have h := map_slotDet Q (aeval z : MvPolynomial τ K →ₐ[K] K) j n d
  exact h

/-- The slot determinant of `evalP R` with unit denominators, over the field. -/
theorem slotDet_one {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {j : Fin 8} (hj : j ≠ 7)
    (f : Fin 8 → K) :
    slotDet (evalP R) j f 1 = eval f (splitA₀ R j * splitB₁ R j - splitA₁ R j * splitB₀ R j) := by
  have h := eval_slotDet_one hR hj (X : Fin 8 → MvPolynomial (Fin 8) K) f
  rw [eval_slotDet_comm] at h
  simp only [eval_X, Pi.one_apply, map_one] at h
  exact h

/-- Scaling the pairs off `j, 7` by `w` scales the slot determinant by `(∏ w')²`. -/
theorem slotDet_mul {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K) {j : Fin 8}
    (hj : j ≠ 7) (w n d : Fin 8 → A) :
    slotDet Q j (fun k ↦ w k * n k) (fun k ↦ w k * d k) =
      (∏ k, update (update w j 1) 7 1 k) ^ 2 * slotDet Q j n d := by
  have e (v : Fin 8 → A) (a r : A) :
      update (update (fun k ↦ w k * v k) j a) 7 r =
        fun k ↦ update (update w j 1) 7 1 k * update (update v j a) 7 r k := by
    funext k
    by_cases hk7 : k = 7
    · subst hk7; simp
    · by_cases hkj : k = j
      · subst hkj; simp [update_of_ne hk7]
      · simp [update_of_ne hk7, update_of_ne hkj]
  simp only [slotDet, e, homog_mul]
  ring

/-- **Evaluating a slot determinant** (over the field): with `d_v ≠ 0` for `v ≠ j, 7`,
`slotDet (evalP R) j n d = (∏ d')² D_j(n / d)`, `d' = d[j ↦ 1][7 ↦ 1]`. -/
theorem eval_slotDet {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {j : Fin 8} (hj : j ≠ 7)
    (n d : Fin 8 → K) (hd : ∀ v, v ≠ j → v ≠ 7 → d v ≠ 0) :
    slotDet (evalP R) j n d = (∏ k, update (update d j 1) 7 1 k) ^ 2 *
      eval (fun v ↦ n v / d v) (splitA₀ R j * splitB₁ R j - splitA₁ R j * splitB₀ R j) := by
  have hcongr : ∀ n' d' : Fin 8 → K, (∀ v, v ≠ j → v ≠ 7 → n' v = n v) →
      (∀ v, v ≠ j → v ≠ 7 → d' v = d v) → slotDet (evalP R) j n' d' = slotDet (evalP R) j n d := by
    intro n' d' hn hd'
    have e (v v' : Fin 8 → K) (hv : ∀ k, k ≠ j → k ≠ 7 → v k = v' k) (a r : K) :
        update (update v j a) 7 r = update (update v' j a) 7 r := by
      funext k
      by_cases hk7 : k = 7
      · subst hk7; simp
      · by_cases hkj : k = j
        · subst hkj; simp [update_of_ne hk7]
        · simp [update_of_ne hk7, update_of_ne hkj, hv k hkj hk7]
    simp only [slotDet, e n' n hn, e d' d hd']
  rw [← hcongr (fun k ↦ d k * (n k / d k)) (fun k ↦ d k * 1)
    (fun v hv hv7 ↦ mul_div_cancel₀ _ (hd v hv hv7)) (fun v _ _ ↦ mul_one _),
    slotDet_mul _ hj]
  rw [show (fun _ ↦ (1 : K)) = (1 : Fin 8 → K) from rfl, slotDet_one hR hj]

end SlotEval

/-! ## Project-local Mathlib supplement — nonvanishing of the coincidence determinant -/

noncomputable section CoinNe

variable {K : Type*} [Field K]

/-- The **diagonal restriction** `Y₆ ↦ Y₅`. `diag₅₆ P ≠ 0` iff `(Y₅ - Y₆) ∤ P`. -/
def diag₅₆ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update X 6 (X 5))

/-- Evaluation of the diagonal restriction. -/
theorem eval_diag₅₆ (p : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    eval p (diag₅₆ P) = eval (update p 6 (p 5)) P := by
  rw [diag₅₆, eval_aeval_eq]
  congr 2
  funext k
  by_cases hk : k = 6
  · subst hk; simp
  · simp [update_of_ne hk]

/-- **Evaluation of the coincidence determinant**: with the lower slopes of faces `123, 124`
nonzero at the substituted point `y = σ* z`,
`eval z Δ(R) = (A₀ A₁)² · D₆(x₁, x₁₂, x₁₃, x₁₄, w₁, w₂, 0, 0)`, `w_ℓ` the solved lower values. -/
theorem eval_coinDet {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (z : Fin 11 → K)
    (hA0 : slope (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 0) ≠ 0)
    (hA1 : slope (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 1) ≠ 0) :
    eval z (coinDet R) =
      (slope (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 0) *
          slope (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 1)) ^ 2 *
        eval ![z 1, z 5, z 6, z 7, solve (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 0),
            solve (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 1), 0, 0]
          (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) := by
  have hQ := multiAffine_evalP hR
  rw [coinDet, eval_coin₁₂, eval_slotDet_comm, eval_slotDet hR (by decide)]
  · congr 1
    · simp [Fin.prod_univ_eight, upperD, eval_lowerA hQ]
    · refine evalP_congr_vars (P := splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6)
        fun v hv ↦ ?_
      obtain ⟨hv6, hv7, -⟩ := mem_vars_splitDet hv
      fin_cases v <;> simp_all [upperN, upperD, eval_lowerA hQ, eval_lowerB hQ, solve,
        coinPt₁₂, neg_div]
  · intro v hv6 hv7
    fin_cases v <;> simp_all [upperD, eval_lowerA hQ]

private theorem infinite_affine_ne_zero [Infinite K] {a b : K} (h : a ≠ 0 ∨ b ≠ 0) :
    {s : K | a + b * s ≠ 0}.Infinite := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := h.resolve_right (not_not.mpr hb)
    simpa [hb, ha] using Set.infinite_univ (α := K)
  · refine ((Set.finite_singleton (-a / b)).infinite_compl).mono fun s hs ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    simp only [Set.mem_ofPred_eq]
    intro h0
    apply hs
    field_simp
    linear_combination h0

private theorem lowerFace_coin_zero (z : Fin 11 → K) (s t : K) :
    (initialOfCoords (coinPt₁₂ (update (update z 3 s) 4 t))).lowerFace 0 =
      update ((initialOfCoords (coinPt₁₂ z)).lowerFace 0) 3 s := by
  funext k
  fin_cases k <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords, coinPt₁₂]

private theorem lowerFace_coin_one (z : Fin 11 → K) (s t : K) :
    (initialOfCoords (coinPt₁₂ (update (update z 3 s) 4 t))).lowerFace 1 =
      update ((initialOfCoords (coinPt₁₂ z)).lowerFace 1) 3 t := by
  funext k
  fin_cases k <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords, coinPt₁₂]

private theorem slope_ne_or {R : MvPolynomial (Fin 8) K} {g : Fin 8 → K}
    (h : eval g (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) ≠ 0) :
    eval g (splitA₀ R 3) ≠ 0 ∨ eval g (splitA₁ R 3) ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  apply h
  simp [hc.1, hc.2]

/-- **Nonvanishing of the coincidence determinant**: over an infinite field, for irreducible
multi-affine `R` with `deg₇ R = 1`, `6 ∈ vars R` and `diag₅₆ D₃ ≠ 0`, `Δ(R) ≠ 0`. -/
theorem coinDet_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h7 : R.degreeOf 7 = 1) (h6 : (6 : Fin 8) ∈ R.vars)
    (hdiag : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) ≠ 0) :
    coinDet R ≠ 0 := by
  intro hΔ
  set D₃ := splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3 with hD₃
  set D₆ := splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6 with hD₆
  have hD₆ne : D₆ ≠ 0 := splitDet_ne_zero hirr hR h7 (by decide) h6
  set c₁ : Fin 8 → Fin 11 := ![0, 1, 2, 3, 5, 6, 8, 4] with hc₁_def
  set c₂ : Fin 8 → Fin 11 := ![0, 1, 2, 4, 5, 7, 8, 3] with hc₂_def
  set c₃ : Fin 8 → Fin 11 := ![1, 5, 6, 7, 0, 2, 3, 4] with hc₃_def
  have hc₁ : Injective c₁ := by decide
  have hc₂ : Injective c₂ := by decide
  have hc₃ : Injective c₃ := by decide
  have hH : rename c₁ (diag₅₆ D₃) * rename c₂ (diag₅₆ D₃) ≠ 0 :=
    mul_ne_zero (rename_ne_zero_of_injective hc₁ hdiag) (rename_ne_zero_of_injective hc₂ hdiag)
  apply hD₆ne
  refine eq_zero_of_forall_eval_comp hH {0, 1, 2, 3} hc₃ fun z hz p hp ↦ ?_
  rw [map_mul] at hz
  set g₁ := (initialOfCoords (coinPt₁₂ z)).lowerFace 0 with hg₁_def
  set g₂ := (initialOfCoords (coinPt₁₂ z)).lowerFace 1 with hg₂_def
  have hg₁ : eval g₁ D₃ ≠ 0 := by
    have h := left_ne_zero_of_mul hz
    rw [eval_rename, eval_diag₅₆] at h
    rwa [show eval g₁ D₃ = eval (update (z ∘ c₁) 6 ((z ∘ c₁) 5)) D₃ from
      evalP_congr_vars (P := D₃) fun v hv ↦ by
        obtain ⟨hv3, hv7, -⟩ := mem_vars_splitDet hv
        fin_cases v <;> simp_all [Initial.lowerFace, Initial.faceLower₁₂₃, face,
          initialOfCoords, coinPt₁₂]]
  have hg₂ : eval g₂ D₃ ≠ 0 := by
    have h := right_ne_zero_of_mul hz
    rw [eval_rename, eval_diag₅₆] at h
    rwa [show eval g₂ D₃ = eval (update (z ∘ c₂) 6 ((z ∘ c₂) 5)) D₃ from
      evalP_congr_vars (P := D₃) fun v hv ↦ by
        obtain ⟨hv3, hv7, -⟩ := mem_vars_splitDet hv
        fin_cases v <;> simp_all [Initial.lowerFace, Initial.faceLower₁₂₄, face,
          initialOfCoords, coinPt₁₂]]
  have h37 : (3 : Fin 8) ≠ 7 := by decide
  set S₁ := {s : K | eval g₁ (splitA₀ R 3) + eval g₁ (splitA₁ R 3) * s ≠ 0} with hS₁
  set S₂ := {s : K | eval g₂ (splitA₀ R 3) + eval g₂ (splitA₁ R 3) * s ≠ 0} with hS₂
  have hS₁i : S₁.Infinite := infinite_affine_ne_zero (slope_ne_or hg₁)
  have hS₂i : S₂.Infinite := infinite_affine_ne_zero (slope_ne_or hg₂)
  have hsl₁ : ∀ s ∈ S₁, slope (evalP R) (update g₁ 3 s) ≠ 0 := fun s hs ↦ by
    rw [slope_update_split hR h37]; exact hs
  have hsl₂ : ∀ s ∈ S₂, slope (evalP R) (update g₂ 3 s) ≠ 0 := fun s hs ↦ by
    rw [slope_update_split hR h37]; exact hs
  have hφ₁ : Set.InjOn (fun s ↦ solve (evalP R) (update g₁ 3 s)) S₁ := fun s hs s' hs' he ↦
    solve_update_split_inj hR h37 hg₁ (hsl₁ s hs) (hsl₁ s' hs') he
  have hφ₂ : Set.InjOn (fun s ↦ solve (evalP R) (update g₂ 3 s)) S₂ := fun s hs s' hs' he ↦
    solve_update_split_inj hR h37 hg₂ (hsl₂ s hs) (hsl₂ s' hs') he
  have hp0 := hp 0 (by simp)
  have hp1 := hp 1 (by simp)
  have hp2 := hp 2 (by simp)
  have hp3 := hp 3 (by simp)
  have key : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, eval (update (update p 5
      (solve (evalP R) (update g₂ 3 s₂))) 4 (solve (evalP R) (update g₁ 3 s₁))) D₆ = 0 := by
    intro s₁ hs₁ s₂ hs₂
    have e₁ := lowerFace_coin_zero z s₁ s₂
    have e₂ := lowerFace_coin_one z s₁ s₂
    have h := eval_coinDet hR (update (update z 3 s₁) 4 s₂) (by rw [e₁]; exact hsl₁ s₁ hs₁)
      (by rw [e₂]; exact hsl₂ s₂ hs₂)
    rw [hΔ, map_zero, e₁, e₂] at h
    have h0 := (mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (mul_ne_zero (hsl₁ s₁ hs₁) (hsl₂ s₂ hs₂)))
    rw [← h0]
    refine evalP_congr_vars (P := D₆) fun v hv ↦ ?_
    obtain ⟨hv6, hv7, -⟩ := mem_vars_splitDet hv
    fin_cases v <;> first
      | exact absurd rfl hv6
      | exact absurd rfl hv7
      | simp [hp0, hp1, hp2, hp3, hc₃_def, hg₁_def, hg₂_def]
  have step : ∀ s₂ ∈ S₂, eval (update p 5 (solve (evalP R) (update g₂ 3 s₂))) D₆ = 0 := by
    intro s₂ hs₂
    have h := eval_update_eq_zero_of_injOn hS₁i hφ₁ (fun s₁ hs₁ ↦ key s₁ hs₁ s₂ hs₂) (p 4)
    rwa [update_comm (by decide : (5 : Fin 8) ≠ 4), update_eq_self] at h
  have h := eval_update_eq_zero_of_injOn hS₂i hφ₂ step (p 5)
  rwa [update_eq_self] at h

/-- **Supports through `1, 6` with `0` absent**: over an infinite field, an irreducible
multi-affine `R` with `0 ∉ vars R`, `1, 6 ∈ vars R` and `diag₅₆ D₃ ≠ 0` has no generic
agreement. Scope: one sufficient condition; not an N2 classification, not O2, not BHCC. -/
theorem not_genericAgree_of_diag [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h0 : (0 : Fin 8) ∉ R.vars)
    (h1 : (1 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (hdiag : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) ≠ 0) :
    ¬ GenericAgree (evalP R) := fun h ↦
  not_genericAgree_of_coinDet hirr hR h0 h1
    (coinDet_ne_zero hirr hR (degreeOf_seven_of_genericAgree hR h) h6 hdiag) h

end CoinNe

/-! ## Project-local Mathlib supplement — the reversed condition and the full support -/

noncomputable section Reverse

variable {K : Type*} [Field K]

/-- The **diagonal restriction** `Y₅ ↦ Y₄`. `diag₄₅ P ≠ 0` iff `(Y₄ - Y₅) ∤ P`. -/
def diag₄₅ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update X 5 (X 4))

/-- Evaluation of the diagonal restriction `Y₅ ↦ Y₄`. -/
theorem eval_diag₄₅ (p : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    eval p (diag₄₅ P) = eval (update p 5 (p 4)) P := by
  rw [diag₄₅, eval_aeval_eq]
  congr 2
  funext k
  by_cases hk : k = 5
  · subst hk; simp
  · simp [update_of_ne hk]

/-- The split determinant `D_t` in terms of values of `evalP R`. -/
theorem eval_splitDet_eq {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {t : Fin 8} (ht : t ≠ 7)
    (f : Fin 8 → K) :
    eval f (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t) =
      slope (evalP R) (update f t 0) * evalP R (update (update f t 1) 7 0) -
        slope (evalP R) (update f t 1) * evalP R (update (update f t 0) 7 0) := by
  rw [slope_update_split hR ht, slope_update_split hR ht, const_update_split hR ht,
    const_update_split hR ht, map_sub, map_mul, map_mul]
  ring

private theorem update_comp_rho {A : Type*} (g : Fin 8 → A) (k : Fin 8) (a : A) :
    update g k a ∘ Symmetry.gen 2 = update (g ∘ Symmetry.gen 2) (Symmetry.gen 2 k) a := by
  have hρρ : ∀ j, Symmetry.gen 2 (Symmetry.gen 2 j) = j := Symmetry.genFun_genFun 2
  funext i
  by_cases hi : i = Symmetry.gen 2 k
  · subst hi; simp [hρρ]
  · have : Symmetry.gen 2 i ≠ k := fun h ↦ hi (by rw [← h, hρρ])
    simp [update_of_ne hi, update_of_ne this]

/-- Under the reversal `ρ = Symmetry.gen 2`, the split determinant `D₃` of `rename ρ R` is
`D₁` of `R` read through `ρ`. -/
theorem eval_splitDet_three_rename {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hR' : PolyMA (rename (Symmetry.gen 2) R)) (x : Fin 8 → K) :
    eval x (splitA₀ (rename (Symmetry.gen 2) R) 3 * splitB₁ (rename (Symmetry.gen 2) R) 3 -
        splitA₁ (rename (Symmetry.gen 2) R) 3 * splitB₀ (rename (Symmetry.gen 2) R) 3) =
      eval (x ∘ Symmetry.gen 2) (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) := by
  have hev : evalP (rename (Symmetry.gen 2) R) = fun f ↦ evalP R (f ∘ Symmetry.gen 2) := by
    funext f
    rw [evalP, eval_rename]
    rfl
  have h3 : Symmetry.gen 2 3 = 1 := rfl
  have h7 : Symmetry.gen 2 7 = 7 := rfl
  rw [eval_splitDet_eq hR' (by decide), eval_splitDet_eq hR (by decide), hev]
  simp only [slope, update_comp_rho, h3, h7]

/-- **The reversed diagonal condition**: over an infinite field, an irreducible multi-affine `R`
with `0 ∉ vars R`, `3, 4 ∈ vars R` and `diag₄₅ D₁ ≠ 0` has no generic agreement (image of
`not_genericAgree_of_diag` under `ρ = Symmetry.gen 2`). Not an N2 classification. -/
theorem not_genericAgree_of_diag_rev [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h0 : (0 : Fin 8) ∉ R.vars)
    (h3 : (3 : Fin 8) ∈ R.vars) (h4 : (4 : Fin 8) ∈ R.vars)
    (hdiag : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) ≠ 0) :
    ¬ GenericAgree (evalP R) := by
  intro h
  set ρ : Fin 8 → Fin 8 := ⇑(Symmetry.gen 2) with hρ
  have hρρ : ∀ j, ρ (ρ j) = j := Symmetry.genFun_genFun 2
  have hρi : Injective ρ := (Symmetry.gen 2).injective
  set R' := rename ρ R with hR'_def
  have hdeg : ∀ j, R'.degreeOf (ρ j) = R.degreeOf j := fun j ↦ degreeOf_rename_of_injective hρi j
  have hmem : ∀ j, j ∈ R.vars → ρ j ∈ R'.vars := fun j hj ↦
    mem_vars_iff_degreeOf_ne_zero.mpr (by rw [hdeg]; exact mem_vars_iff_degreeOf_ne_zero.mp hj)
  have hirr' : Irreducible R' :=
    (MulEquiv.irreducible_iff (renameEquiv K (Symmetry.gen 2)).toMulEquiv).mpr hirr
  have hR' : PolyMA R' := fun v ↦ by rw [← hρρ v, hdeg]; exact hR _
  have h0' : (0 : Fin 8) ∉ R'.vars := by
    intro hv
    obtain ⟨i, hi, hi0⟩ := mem_vars_rename ρ R hv
    have : i = 0 := by rw [← hρρ i, hi0]; rfl
    exact h0 (this ▸ hi)
  have hev : evalP R' = fun f ↦ evalP R (f ∘ Symmetry.gen 2) := by
    funext f
    rw [evalP, hR'_def, eval_rename]
    rfl
  have h' : GenericAgree (evalP R') := by
    rw [hev]
    exact (genericAgree_comp_gen_two_iff (evalP R)).mpr h
  have hdiag' : diag₅₆ (splitA₀ R' 3 * splitB₁ R' 3 - splitA₁ R' 3 * splitB₀ R' 3) ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hdiag
    rw [eval_diag₄₅] at hy
    set y' := update y 5 (y 4) with hy'
    refine exists_eval_ne_zero_iff.mp ⟨y' ∘ ρ, ?_⟩
    rw [eval_diag₅₆, eval_splitDet_three_rename hR hR', update_comp_rho]
    have hgg : ∀ j, Symmetry.gen 2 (Symmetry.gen 2 j) = j := Symmetry.genFun_genFun 2
    have e : update ((y' ∘ ρ) ∘ Symmetry.gen 2) (Symmetry.gen 2 6) ((y' ∘ ρ) 5) = y' := by
      have hg6 : Symmetry.gen 2 6 = 4 := rfl
      have hρ5 : ρ 5 = 5 := rfl
      rw [hg6]
      funext j
      by_cases hj : j = 4
      · subst hj; simp [hy', hρ5]
      · simp [update_of_ne hj, hρ, hgg]
    rw [e]
    exact hy
  exact not_genericAgree_of_diag hirr' hR' h0' (hmem 3 h3) (hmem 4 h4) hdiag' h'

/-- **The full support outside the doubly degenerate residual**: over an infinite field, an
irreducible multi-affine `R` with `vars R = {1, …, 7}` and `diag₅₆ D₃ ≠ 0` or `diag₄₅ D₁ ≠ 0`
has no generic agreement. The residual (`(Y₅ - Y₆) ∣ D₃` and `(Y₄ - Y₅) ∣ D₁`) stays open.
Not an N2 classification, not O2, not BHCC. -/
theorem not_genericAgree_vars_full_of_nondeg [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
    (h : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) ≠ 0 ∨
      diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) ≠ 0) :
    ¬ GenericAgree (evalP R) := by
  have h0 : (0 : Fin 8) ∉ R.vars := by rw [hvars]; decide
  rcases h with h | h
  · exact not_genericAgree_of_diag hirr hR h0 (by rw [hvars]; decide) (by rw [hvars]; decide) h
  · exact not_genericAgree_of_diag_rev hirr hR h0 (by rw [hvars]; decide)
      (by rw [hvars]; decide) h

end Reverse

end IntegrableSystems.CubeType
