module

public import IntegrableSystems.Classification.CubeTypeU0BaseSlope
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport

/-!
# Pole evaluation of the cross polynomials

Blueprint chapter `Classification_CubeTypePoleCross`.

Under generic agreement every cross polynomial `C_ij = B'_i A'_j - B'_j A'_i` is the zero
polynomial, so it vanishes at packets where a lower slope `A_ℓ` vanishes. There the pair of the
corresponding upper slot is `(-B_ℓ, 0)` and the homogenisation is affine in each pair, so the
cleared upper polynomials become `-B_ℓ` times differences of the upper-face function in that slot.

* `poleSlot`: the slots `4, 5, 6` holding the solved lower values in an upper face.
* `homog_update`: the homogenisation is affine in every pair.
* `eval_upperB_of_pole`, `eval_upperA_of_pole`: the cleared upper polynomials at one pole.
* `pole_same`, `pole_missed`: the pole identities from generic agreement.
* `pole46`: the specialisation to a slope `s₀X₀ + s₁X₁ + s₂X₂ + s₃X₃ + X₄ + s₆X₆ + s₇`.
* `eval_upperB_of_double_pole`, `eval_upperA_of_double_pole`, `pole_double`: two poles in one
  upper face (four-term mixed second differences).

Scope: identities only. Nothing here classifies `U₀`, N2 or O2, and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-- The slot of upper face `i` holding the solved value of lower face `upperLow i k`. -/
def poleSlot : Fin 3 → Fin 8 := ![4, 5, 6]

/-- **Affine in any pair**: `homog (…, (a, b) in slot t) =
a * homog (…, (1, 1)) + (b - a) * homog (…, (0, 1))`. Project-local: the cleared upper
polynomials at a zero denominator (generalises `homog_update_seven`). -/
theorem homog_update {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)
    (n d : Fin 8 → A) (t : Fin 8) (a b : A) :
    homog Q (update n t a) (update d t b) =
      a * homog Q (update n t 1) (update d t 1) +
        (b - a) * homog Q (update n t 0) (update d t 1) := by
  simp only [homog, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub (x y : A) :
      (fun j ↦ update d t x j - update n t y j) = update (d - n) t (x - y) := by
    ext j; by_cases hj : j = t
    · subst hj; simp
    · simp [update_of_ne hj]
  have key (x y : A) :
      (∏ j ∈ S, update n t y j) * ∏ j ∈ Sᶜ, (update d t x j - update n t y j) =
        (if t ∈ S then y else x - y) *
          ((∏ j ∈ S \ {t}, n j) * ∏ j ∈ Sᶜ \ {t}, (d - n) j) := by
    have := hsub x y
    rw [show (∏ j ∈ Sᶜ, (update d t x j - update n t y j)) =
        ∏ j ∈ Sᶜ, update (d - n) t (x - y) j from by rw [← this]]
    by_cases ht : t ∈ S
    · have ht' : t ∉ Sᶜ := by simpa using ht
      rw [Finset.prod_update_of_mem ht, Finset.prod_update_of_notMem ht',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem ht']
      simp only [ht, ↓reduceIte]
      ring
    · have ht' : t ∈ Sᶜ := by simpa using ht
      rw [Finset.prod_update_of_notMem ht, Finset.prod_update_of_mem ht',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem ht]
      simp only [ht, ↓reduceIte]
      ring
  rw [key, key, key]
  split_ifs <;> ring

/-! ## Upper polynomials at one pole -/

variable {Q : (Fin 8 → K) → K}

private theorem pc_upperN_eval (z : Fin 11 → K) (i : Fin 4) (c : MvPolynomial (Fin 11) K) :
    (fun j ↦ eval z (upperN Q c i j)) =
      update (fun j ↦ eval z (upperN Q 0 i j)) 7 (eval z c) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperN]

private theorem pc_upperD_eval (z : Fin 11 → K) (i : Fin 4) (c : MvPolynomial (Fin 11) K) :
    (fun j ↦ eval z (upperD Q c i j)) =
      update (fun j ↦ eval z (upperD Q 0 i j)) 7 (eval z c) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperD]

private theorem pc_poleSlot_ne_seven (k : Fin 3) : poleSlot k ≠ 7 := by
  fin_cases k <;> decide

private theorem pc_upperN_pole (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4) (k : Fin 3) :
    eval z (upperN Q 0 i (poleSlot k)) =
      -Q (update ((initialOfCoords z).lowerFace (upperLow i k)) 7 0) := by
  fin_cases i <;> fin_cases k <;> simp [upperN, upperLow, poleSlot, eval_lowerB hQ]

private theorem pc_upperD_pole (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4) (k : Fin 3) :
    eval z (upperD Q 0 i (poleSlot k)) =
      slope Q ((initialOfCoords z).lowerFace (upperLow i k)) := by
  fin_cases i <;> fin_cases k <;> simp [upperD, upperLow, poleSlot, eval_lowerA hQ]

private theorem pc_prod_erase (g : Fin 3 → K) (k : Fin 3) :
    ∏ k' ∈ Finset.univ.erase k, g k' = ∏ k', update g k 1 k' := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ k), one_mul,
    Finset.sdiff_singleton_eq_erase]

private theorem pc_upper_scaled (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4) (k : Fin 3)
    (hreg : ∀ k', k' ≠ k → slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0)
    (c c' : K) :
    homog Q (update (update (fun j ↦ eval z (upperN Q 0 i j)) (poleSlot k) c) 7 c')
        (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1) 7 1) =
      (∏ k' ∈ Finset.univ.erase k, slope Q ((initialOfCoords z).lowerFace (upperLow i k'))) *
        Q (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) c) 7 c') := by
  have h0 := hreg 0
  have h1 := hreg 1
  have h2 := hreg 2
  clear hreg
  rw [homog_scaled hQ
    (f := update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) c) 7 c'),
    pc_prod_erase]
  · congr 1
    fin_cases i <;> fin_cases k <;>
      simp [Fin.prod_univ_eight, Fin.prod_univ_three, upperD, upperLow, poleSlot,
        eval_lowerA hQ, update]
  · fin_cases i <;> fin_cases k <;> intro j <;> fin_cases j <;>
      simp_all [upperD, upperLow, poleSlot, eval_lowerA hQ, update]
  · fin_cases i <;> fin_cases k <;> intro j <;> fin_cases j <;>
      simp_all [upperN, upperD, upperLow, poleSlot, eval_lowerA hQ, eval_lowerB hQ,
        Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
        Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
        Initial.lowerFace, face, initialOfCoords, solve, mul_div_cancel₀, update]

/-- The homogenisation at the evaluated upper pairs with last pair `(a, b)`, when the lower slope of
slot `poleSlot k` vanishes: `-B_ℓ` times the difference in that slot. -/
private theorem pc_homog_pole (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4) (k : Fin 3)
    (hA : slope Q ((initialOfCoords z).lowerFace (upperLow i k)) = 0) (a b : K) :
    homog Q (update (fun j ↦ eval z (upperN Q 0 i j)) 7 a)
        (update (fun j ↦ eval z (upperD Q 0 i j)) 7 b) =
      -Q (update ((initialOfCoords z).lowerFace (upperLow i k)) 7 0) *
        (homog Q (update (update (fun j ↦ eval z (upperN Q 0 i j)) (poleSlot k) 1) 7 a)
            (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1) 7 b) -
          homog Q (update (update (fun j ↦ eval z (upperN Q 0 i j)) (poleSlot k) 0) 7 a)
            (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1) 7 b)) := by
  have ht := pc_poleSlot_ne_seven k
  have hn : (fun j ↦ eval z (upperN Q 0 i j)) = update (fun j ↦ eval z (upperN Q 0 i j))
      (poleSlot k) (-Q (update ((initialOfCoords z).lowerFace (upperLow i k)) 7 0)) :=
    (update_eq_self_iff.mpr (pc_upperN_pole hQ z i k).symm).symm
  have hd : (fun j ↦ eval z (upperD Q 0 i j)) = update (fun j ↦ eval z (upperD Q 0 i j))
      (poleSlot k) 0 :=
    (update_eq_self_iff.mpr ((pc_upperD_pole hQ z i k).trans hA).symm).symm
  conv_lhs => rw [hn, hd]
  rw [update_comm ht, update_comm ht, homog_update, update_comm ht.symm, update_comm ht.symm,
    update_comm ht.symm]
  ring

/-- **Upper constant term at one pole**: if the lower slope of `upperLow i k` vanishes and the
other two entering slopes do not, `eval z Bp_i = P_i * (-B_ℓ) * Δ_t Q(U_i)` with `t = poleSlot k`.
Project-local: the pole identities of the cross polynomials. -/
theorem eval_upperB_of_pole (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4) (k : Fin 3)
    (hA : slope Q ((initialOfCoords z).lowerFace (upperLow i k)) = 0)
    (hreg : ∀ k', k' ≠ k → slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0) :
    eval z (upperB Q i) =
      (∏ k' ∈ Finset.univ.erase k, slope Q ((initialOfCoords z).lowerFace (upperLow i k'))) *
        -Q (update ((initialOfCoords z).lowerFace (upperLow i k)) 7 0) *
        (Q (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 1) 7 0) -
          Q (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 0) 7 0)) := by
  rw [upperB, eval_homog, pc_upperN_eval, pc_upperD_eval, map_zero, map_one,
    pc_homog_pole hQ z i k hA, pc_upper_scaled hQ z i k hreg, pc_upper_scaled hQ z i k hreg]
  ring

/-- **Upper slope at one pole**: under the hypotheses of `eval_upperB_of_pole`,
`eval z Ap_i = P_i * (-B_ℓ) * Σ_t Q(U_i)`, `Σ_t` the difference of the slope in slot `t`.
Project-local: the pole identities of the cross polynomials. -/
theorem eval_upperA_of_pole (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4) (k : Fin 3)
    (hA : slope Q ((initialOfCoords z).lowerFace (upperLow i k)) = 0)
    (hreg : ∀ k', k' ≠ k → slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0) :
    eval z (upperA Q i) =
      (∏ k' ∈ Finset.univ.erase k, slope Q ((initialOfCoords z).lowerFace (upperLow i k'))) *
        -Q (update ((initialOfCoords z).lowerFace (upperLow i k)) 7 0) *
        (slope Q (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 1) -
          slope Q (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 0)) := by
  rw [upperA, eval_homog, pc_upperN_eval, pc_upperD_eval, map_zero, map_one,
    pc_homog_pole hQ z i k hA, homog_update_seven Q _ _ (1 : K) 0,
    homog_update_seven Q _ _ (1 : K) 0,
    pc_upper_scaled hQ z i k hreg, pc_upper_scaled hQ z i k hreg,
    pc_upper_scaled hQ z i k hreg, pc_upper_scaled hQ z i k hreg, slope, slope]
  ring

/-! ## The pole identities -/

private theorem pc_upperLow_inj (i : Fin 4) (a b : Fin 3) (h : upperLow i a = upperLow i b) :
    a = b := by
  revert i a b; decide

private theorem pc_prod_ne_zero {z : Fin 11 → K} {i : Fin 4} {k : Fin 3}
    (hreg : ∀ k', k' ≠ k → slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0) :
    ∏ k' ∈ Finset.univ.erase k, slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k' hk ↦ hreg k' (Finset.ne_of_mem_erase hk)

/-- **Same pole in two upper faces**: under generic agreement, if the lower face
`ℓ = upperLow i k = upperLow j k'` has zero slope and nonzero rest and every other lower slope is
nonzero, then `Δ_t Q(U_i) Σ_r Q(U_j) = Δ_r Q(U_j) Σ_t Q(U_i)` (`t = poleSlot k`, `r = poleSlot k'`).
Scope: an identity at one pole packet; not a classification, not BHCC. -/
theorem pole_same [Infinite K] (hQ : MultiAffine Q) (h : GenericAgree Q) (v : Initial K)
    {i j : Fin 4} {k k' : Fin 3} (hij : upperLow i k = upperLow j k')
    (hA : slope Q (v.lowerFace (upperLow i k)) = 0)
    (hB : Q (update (v.lowerFace (upperLow i k)) 7 0) ≠ 0)
    (hl : ∀ ℓ, ℓ ≠ upperLow i k → slope Q (v.lowerFace ℓ) ≠ 0) :
    (Q (update (update (v.upperFace Q i) (poleSlot k) 1) 7 0) -
        Q (update (update (v.upperFace Q i) (poleSlot k) 0) 7 0)) *
      (slope Q (update (v.upperFace Q j) (poleSlot k') 1) -
        slope Q (update (v.upperFace Q j) (poleSlot k') 0)) =
    (Q (update (update (v.upperFace Q j) (poleSlot k') 1) 7 0) -
        Q (update (update (v.upperFace Q j) (poleSlot k') 0) 7 0)) *
      (slope Q (update (v.upperFace Q i) (poleSlot k) 1) -
        slope Q (update (v.upperFace Q i) (poleSlot k) 0)) := by
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  have hc := congrArg (MvPolynomial.eval z) (crossPoly_eq_zero_of_genericAgree hQ h i j)
  have hri : ∀ k'', k'' ≠ k → slope Q ((initialOfCoords z).lowerFace (upperLow i k'')) ≠ 0 :=
    fun k'' hk ↦ hl _ fun e ↦ hk (pc_upperLow_inj i _ _ e)
  have hrj : ∀ k'', k'' ≠ k' → slope Q ((initialOfCoords z).lowerFace (upperLow j k'')) ≠ 0 :=
    fun k'' hk ↦ hl _ fun e ↦ hk (pc_upperLow_inj j _ _ (e.trans hij))
  have hAj : slope Q ((initialOfCoords z).lowerFace (upperLow j k')) = 0 := hij ▸ hA
  rw [crossPoly, map_zero, map_sub, map_mul, map_mul, eval_upperB_of_pole hQ z i k hA hri,
    eval_upperA_of_pole hQ z i k hA hri, eval_upperB_of_pole hQ z j k' hAj hrj,
    eval_upperA_of_pole hQ z j k' hAj hrj, ← hij] at hc
  have hne := mul_ne_zero (mul_ne_zero (pc_prod_ne_zero hri) (pc_prod_ne_zero hrj))
    (pow_ne_zero 2 hB)
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp ?_).resolve_left hne
  linear_combination hc

/-- **Pole against a face that misses it**: under generic agreement, if the lower face
`ℓ = upperLow i k` has zero slope and nonzero rest, every other lower slope is nonzero, and upper
face `m` does not contain `ℓ`, then `Δ_t Q(U_i) slope Q(U_m) = Q(U_m[7 ↦ 0]) Σ_t Q(U_i)`.
Scope: an identity at one pole packet; not a classification, not BHCC. -/
theorem pole_missed [Infinite K] (hQ : MultiAffine Q) (h : GenericAgree Q) (v : Initial K)
    {i m : Fin 4} {k : Fin 3} (hm : ∀ k', upperLow m k' ≠ upperLow i k)
    (hA : slope Q (v.lowerFace (upperLow i k)) = 0)
    (hB : Q (update (v.lowerFace (upperLow i k)) 7 0) ≠ 0)
    (hl : ∀ ℓ, ℓ ≠ upperLow i k → slope Q (v.lowerFace ℓ) ≠ 0) :
    (Q (update (update (v.upperFace Q i) (poleSlot k) 1) 7 0) -
        Q (update (update (v.upperFace Q i) (poleSlot k) 0) 7 0)) * slope Q (v.upperFace Q m) =
    Q (update (v.upperFace Q m) 7 0) *
      (slope Q (update (v.upperFace Q i) (poleSlot k) 1) -
        slope Q (update (v.upperFace Q i) (poleSlot k) 0)) := by
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  have hc := congrArg (MvPolynomial.eval z) (crossPoly_eq_zero_of_genericAgree hQ h i m)
  have hri : ∀ k'', k'' ≠ k → slope Q ((initialOfCoords z).lowerFace (upperLow i k'')) ≠ 0 :=
    fun k'' hk ↦ hl _ fun e ↦ hk (pc_upperLow_inj i _ _ e)
  have hrm : ∀ k'', slope Q ((initialOfCoords z).lowerFace (upperLow m k'')) ≠ 0 :=
    fun k'' ↦ hl _ (hm k'')
  rw [crossPoly, map_zero, map_sub, map_mul, map_mul, eval_upperB_of_pole hQ z i k hA hri,
    eval_upperA_of_pole hQ z i k hA hri, eval_upperB hQ z m hrm, eval_upperA hQ z m hrm] at hc
  have hne := mul_ne_zero (mul_ne_zero (pc_prod_ne_zero hri)
    (Finset.prod_ne_zero_iff (s := Finset.univ).mpr fun k'' _ ↦ hrm k'')) (neg_ne_zero.mpr hB)
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp ?_).resolve_left hne
  linear_combination hc

/-! ## The specialisation used by the slope reduction -/

/-- **Pole identity for a slope with `s₄ = 1`, `s₅ = 0`**: under generic agreement, at every
packet where lower face `124` has zero slope and nonzero rest and the other lower slopes are
nonzero, the `X₅`-difference of `R|_{X₇=0}` vanishes at `U₀[7 ↦ 0]`. This is the hypothesis
`hP` of `CubeTypeU0Slope46`. Scope: a necessary condition; not a classification, not BHCC. -/
theorem pole46 [Infinite K] {R : MvPolynomial (Fin 8) K} {s₀ s₁ s₂ s₃ s₆ s₇ : K} (hR : PolyMA R)
    (hs : slopePoly R = C s₀ * X 0 + C s₁ * X 1 + C s₂ * X 2 + C s₃ * X 3 + X 4 + C s₆ * X 6 +
      C s₇)
    (h : GenericAgree (evalP R)) :
    ∀ v : Initial K, slope (evalP R) (v.lowerFace 1) = 0 →
      evalP R (update (v.lowerFace 1) 7 0) ≠ 0 →
      (∀ ℓ : Fin 4, ℓ ≠ 1 → slope (evalP R) (v.lowerFace ℓ) ≠ 0) →
      eval (update (v.upperFace (evalP R) 0) 7 0) (bsDiff 5 (constPoly R)) = 0 := by
  intro v hA hB hl
  have key := pole_same (multiAffine_evalP hR) h v (i := 0) (j := 3) (k := 1) (k' := 0) rfl
    hA hB hl
  have hS : ∀ x : Fin 8 → K, slope (evalP R) x =
      s₀ * x 0 + s₁ * x 1 + s₂ * x 2 + s₃ * x 3 + x 4 + s₆ * x 6 + s₇ := fun x ↦ by
    rw [← eval_slopePoly, hs]; simp
  have h5 : slope (evalP R) (update (v.upperFace (evalP R) 0) (poleSlot 1) 1) -
      slope (evalP R) (update (v.upperFace (evalP R) 0) (poleSlot 1) 0) = 0 := by
    rw [hS, hS]; simp [poleSlot]
  have h4 : slope (evalP R) (update (v.upperFace (evalP R) 3) (poleSlot 0) 1) -
      slope (evalP R) (update (v.upperFace (evalP R) 3) (poleSlot 0) 0) = 1 := by
    rw [hS, hS]; simp [poleSlot]
  rw [h5, h4, mul_one, mul_zero] at key
  rw [eval_bsDiff, eval_constPoly, eval_constPoly, update_comm (show (7 : Fin 8) ≠ 5 by decide),
    update_idem, update_comm (show (7 : Fin 8) ≠ 5 by decide), update_idem]
  exact key

/-! ## Double poles -/

/-- One zero denominator in slot `t ≠ 7`, for arbitrary pairs. -/
private theorem pc_homog_zero {n d : Fin 8 → K} {t : Fin 8} (ht : t ≠ 7) (hd : d t = 0)
    (a b : K) :
    homog Q (update n 7 a) (update d 7 b) =
      n t * (homog Q (update (update n t 1) 7 a) (update (update d t 1) 7 b) -
        homog Q (update (update n t 0) 7 a) (update (update d t 1) 7 b)) := by
  have hn : n = update n t (n t) := (update_eq_self t n).symm
  have hd' : d = update d t 0 := (update_eq_self_iff.mpr hd.symm).symm
  conv_lhs => rw [hn, hd']
  rw [update_comm ht, update_comm ht, homog_update, update_comm ht.symm, update_comm ht.symm,
    update_comm ht.symm]
  ring

private theorem pc_prod_erase₂ (g : Fin 3 → K) {k k₂ : Fin 3} (hk : k ≠ k₂) :
    ∏ k' ∈ (Finset.univ.erase k).erase k₂, g k' = ∏ k', update (update g k 1) k₂ 1 k' := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ k₂), one_mul, Finset.sdiff_singleton_eq_erase,
    Finset.prod_update_of_mem (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩), one_mul,
    Finset.sdiff_singleton_eq_erase, Finset.erase_right_comm]

private theorem pc_erase_erase {k k₂ k₃ : Fin 3} (hk : k ≠ k₂) (h13 : k₃ ≠ k) (h23 : k₃ ≠ k₂) :
    (Finset.univ.erase k).erase k₂ = {k₃} := by
  revert k k₂ k₃; decide

private theorem pc_poleSlot_inj {k k₂ : Fin 3} (hk : k ≠ k₂) : poleSlot k ≠ poleSlot k₂ := by
  revert k k₂; decide

private theorem pc_third {k k₂ k₃ k' : Fin 3} (hk : k ≠ k₂) (h13 : k₃ ≠ k) (h23 : k₃ ≠ k₂)
    (h1 : k' ≠ k) (h2 : k' ≠ k₂) : k' = k₃ := by
  revert k k₂ k₃ k'; decide

private theorem pc_poleSlot_inj' {k k₂ : Fin 3} (h : poleSlot k = poleSlot k₂) : k = k₂ := by
  by_contra hk; exact pc_poleSlot_inj hk h

private theorem pc_upperD_low (z : Fin 11 → K) (i : Fin 4) (j : Fin 8) (hj : j.val < 4) :
    eval z (upperD Q 0 i j) = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all [upperD]

/-- An upper slot that is not `7` and not a pole: nonzero denominator, numerator equal to
denominator times the upper-face coordinate. -/
private theorem pc_entry (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4) (j : Fin 8)
    (hj7 : j ≠ 7)
    (hj : ∀ k', j = poleSlot k' → slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0) :
    eval z (upperD Q 0 i j) ≠ 0 ∧
      eval z (upperN Q 0 i j) = eval z (upperD Q 0 i j) * (initialOfCoords z).upperFace Q i j := by
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  clear hj
  fin_cases i <;> fin_cases j <;>
    simp_all [upperN, upperD, upperLow, poleSlot, eval_lowerA hQ, eval_lowerB hQ,
      Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
      Initial.lowerFace, face, initialOfCoords, solve, mul_div_cancel₀]

private theorem pc_upper_scaled₂ (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4)
    {k k₂ : Fin 3} (hk : k ≠ k₂)
    (hreg : ∀ k', k' ≠ k → k' ≠ k₂ →
      slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0)
    (c c₂ c' : K) :
    homog Q (update (update (update (fun j ↦ eval z (upperN Q 0 i j)) (poleSlot k) c)
          (poleSlot k₂) c₂) 7 c')
        (update (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1)
          (poleSlot k₂) 1) 7 1) =
      (∏ k' ∈ (Finset.univ.erase k).erase k₂,
          slope Q ((initialOfCoords z).lowerFace (upperLow i k'))) *
        Q (update (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) c)
          (poleSlot k₂) c₂) 7 c') := by
  have h7 : ∀ k', poleSlot k' ≠ 7 := pc_poleSlot_ne_seven
  have h12 : poleSlot k₂ ≠ poleSlot k := pc_poleSlot_inj hk.symm
  -- the slots other than `poleSlot k`, `poleSlot k₂`, `7`
  have hcond : ∀ j : Fin 8, j ≠ poleSlot k → j ≠ poleSlot k₂ → ∀ k', j = poleSlot k' →
      slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0 := by
    rintro j hj hj₂ k' rfl
    exact hreg k' (fun e ↦ hj (e ▸ rfl)) (fun e ↦ hj₂ (e ▸ rfl))
  rw [homog_scaled hQ (f := update (update (update ((initialOfCoords z).upperFace Q i)
    (poleSlot k) c) (poleSlot k₂) c₂) 7 c'), pc_prod_erase₂ _ hk]
  · congr 1
    have hp : ∀ k', update (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1)
        (poleSlot k₂) 1) 7 1 (poleSlot k') =
        update (update (fun k' ↦ slope Q ((initialOfCoords z).lowerFace (upperLow i k'))) k 1)
          k₂ 1 k' := fun k' ↦ by
      rw [update_of_ne (h7 k')]
      by_cases e₂ : k' = k₂
      · subst e₂; simp
      · rw [update_of_ne e₂, update_of_ne (fun e ↦ e₂ (pc_poleSlot_inj' e))]
        by_cases e : k' = k
        · subst e; simp
        · rw [update_of_ne e, update_of_ne (fun e' ↦ e (pc_poleSlot_inj' e')),
            pc_upperD_pole hQ]
    have hlow : ∀ j : Fin 8, j.val < 4 → update (update (update
        (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1) (poleSlot k₂) 1) 7 1 j = 1 := by
      intro j hj
      have hj7 : j ≠ 7 := fun e ↦ by subst e; simp at hj
      have hjk : ∀ k', j ≠ poleSlot k' := fun k' e ↦ by
        subst e; fin_cases k' <;> simp [poleSlot] at hj
      rw [update_of_ne hj7, update_of_ne (hjk k₂), update_of_ne (hjk k), pc_upperD_low z i j hj]
    have p0 := hp 0
    have p1 := hp 1
    have p2 := hp 2
    rw [show poleSlot 0 = 4 from rfl] at p0
    rw [show poleSlot 1 = 5 from rfl] at p1
    rw [show poleSlot 2 = 6 from rfl] at p2
    rw [Fin.prod_univ_eight, Fin.prod_univ_three, hlow 0 (by decide), hlow 1 (by decide),
      hlow 2 (by decide), hlow 3 (by decide), p0, p1, p2, update_self]
    ring
  · intro j
    by_cases j7 : j = 7
    · subst j7; simp
    rw [update_of_ne j7]
    by_cases j₂ : j = poleSlot k₂
    · subst j₂; simp
    rw [update_of_ne j₂]
    by_cases j₁ : j = poleSlot k
    · subst j₁; simp
    rw [update_of_ne j₁]
    exact (pc_entry hQ z i j j7 (hcond j j₁ j₂)).1
  · intro j
    by_cases j7 : j = 7
    · subst j7; simp
    simp only [update_of_ne j7]
    by_cases j₂ : j = poleSlot k₂
    · subst j₂; simp
    simp only [update_of_ne j₂]
    by_cases j₁ : j = poleSlot k
    · subst j₁; simp
    simp only [update_of_ne j₁]
    exact (pc_entry hQ z i j j7 (hcond j j₁ j₂)).2

/-- The homogenisation at the evaluated upper pairs with two zero lower slopes. -/
private theorem pc_homog_double (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4)
    {k k₂ : Fin 3} (hk : k ≠ k₂)
    (hA : slope Q ((initialOfCoords z).lowerFace (upperLow i k)) = 0)
    (hA₂ : slope Q ((initialOfCoords z).lowerFace (upperLow i k₂)) = 0) (a b : K) :
    homog Q (update (fun j ↦ eval z (upperN Q 0 i j)) 7 a)
        (update (fun j ↦ eval z (upperD Q 0 i j)) 7 b) =
      Q (update ((initialOfCoords z).lowerFace (upperLow i k)) 7 0) *
        Q (update ((initialOfCoords z).lowerFace (upperLow i k₂)) 7 0) *
        (homog Q (update (update (update (fun j ↦ eval z (upperN Q 0 i j)) (poleSlot k) 1)
              (poleSlot k₂) 1) 7 a)
            (update (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1)
              (poleSlot k₂) 1) 7 b) -
          homog Q (update (update (update (fun j ↦ eval z (upperN Q 0 i j)) (poleSlot k) 1)
              (poleSlot k₂) 0) 7 a)
            (update (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1)
              (poleSlot k₂) 1) 7 b) -
          homog Q (update (update (update (fun j ↦ eval z (upperN Q 0 i j)) (poleSlot k) 0)
              (poleSlot k₂) 1) 7 a)
            (update (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1)
              (poleSlot k₂) 1) 7 b) +
          homog Q (update (update (update (fun j ↦ eval z (upperN Q 0 i j)) (poleSlot k) 0)
              (poleSlot k₂) 0) 7 a)
            (update (update (update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) 1)
              (poleSlot k₂) 1) 7 b)) := by
  have hts : poleSlot k₂ ≠ poleSlot k := pc_poleSlot_inj hk.symm
  have hd₂ : ∀ c : K, update (fun j ↦ eval z (upperD Q 0 i j)) (poleSlot k) c (poleSlot k₂) = 0 :=
    fun c ↦ by rw [update_of_ne hts, pc_upperD_pole hQ z i k₂, hA₂]
  rw [pc_homog_zero (pc_poleSlot_ne_seven k) ((pc_upperD_pole hQ z i k).trans hA),
    pc_homog_zero (pc_poleSlot_ne_seven k₂) (hd₂ 1), pc_homog_zero (pc_poleSlot_ne_seven k₂) (hd₂ 1),
    update_of_ne hts, update_of_ne hts, pc_upperN_pole hQ z i k, pc_upperN_pole hQ z i k₂]
  ring

/-- **Upper constant term at two poles**: if the lower slopes of `upperLow i k` and
`upperLow i k₂` (`k ≠ k₂`) vanish and that of `upperLow i k₃` (the third index) does not, then
`eval z Bp_i = A_{ℓ₃} B_ℓ B_{ℓ₂} Δ²_{t,t₂} Q(U_i)`, the four-term mixed second difference of
`Q(U_i[⋯][7 ↦ 0])` in slots `t = poleSlot k`, `t₂ = poleSlot k₂`. Project-local: the double
pole identity. -/
theorem eval_upperB_of_double_pole (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4)
    {k k₂ k₃ : Fin 3} (hk : k ≠ k₂) (h13 : k₃ ≠ k) (h23 : k₃ ≠ k₂)
    (hA : slope Q ((initialOfCoords z).lowerFace (upperLow i k)) = 0)
    (hA₂ : slope Q ((initialOfCoords z).lowerFace (upperLow i k₂)) = 0)
    (h₃ : slope Q ((initialOfCoords z).lowerFace (upperLow i k₃)) ≠ 0) :
    eval z (upperB Q i) =
      slope Q ((initialOfCoords z).lowerFace (upperLow i k₃)) *
        Q (update ((initialOfCoords z).lowerFace (upperLow i k)) 7 0) *
        Q (update ((initialOfCoords z).lowerFace (upperLow i k₂)) 7 0) *
        (Q (update (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 1)
            (poleSlot k₂) 1) 7 0) -
          Q (update (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 1)
            (poleSlot k₂) 0) 7 0) -
          Q (update (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 0)
            (poleSlot k₂) 1) 7 0) +
          Q (update (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 0)
            (poleSlot k₂) 0) 7 0)) := by
  have hreg : ∀ k', k' ≠ k → k' ≠ k₂ →
      slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0 := fun k' h1 h2 ↦ by
    rwa [pc_third hk h13 h23 h1 h2]
  rw [upperB, eval_homog, pc_upperN_eval, pc_upperD_eval, map_zero, map_one,
    pc_homog_double hQ z i hk hA hA₂, pc_upper_scaled₂ hQ z i hk hreg,
    pc_upper_scaled₂ hQ z i hk hreg, pc_upper_scaled₂ hQ z i hk hreg,
    pc_upper_scaled₂ hQ z i hk hreg, pc_erase_erase hk h13 h23, Finset.prod_singleton]
  ring

/-- **Upper slope at two poles**: under the hypotheses of `eval_upperB_of_double_pole`,
`eval z Ap_i = A_{ℓ₃} B_ℓ B_{ℓ₂} Σ²_{t,t₂} Q(U_i)`, the four-term mixed second difference of the
slope. Project-local: the double pole identity. -/
theorem eval_upperA_of_double_pole (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4)
    {k k₂ k₃ : Fin 3} (hk : k ≠ k₂) (h13 : k₃ ≠ k) (h23 : k₃ ≠ k₂)
    (hA : slope Q ((initialOfCoords z).lowerFace (upperLow i k)) = 0)
    (hA₂ : slope Q ((initialOfCoords z).lowerFace (upperLow i k₂)) = 0)
    (h₃ : slope Q ((initialOfCoords z).lowerFace (upperLow i k₃)) ≠ 0) :
    eval z (upperA Q i) =
      slope Q ((initialOfCoords z).lowerFace (upperLow i k₃)) *
        Q (update ((initialOfCoords z).lowerFace (upperLow i k)) 7 0) *
        Q (update ((initialOfCoords z).lowerFace (upperLow i k₂)) 7 0) *
        (slope Q (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 1)
            (poleSlot k₂) 1) -
          slope Q (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 1)
            (poleSlot k₂) 0) -
          slope Q (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 0)
            (poleSlot k₂) 1) +
          slope Q (update (update ((initialOfCoords z).upperFace Q i) (poleSlot k) 0)
            (poleSlot k₂) 0)) := by
  have hreg : ∀ k', k' ≠ k → k' ≠ k₂ →
      slope Q ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0 := fun k' h1 h2 ↦ by
    rwa [pc_third hk h13 h23 h1 h2]
  rw [upperA, eval_homog, pc_upperN_eval, pc_upperD_eval, map_zero, map_one,
    pc_homog_double hQ z i hk hA hA₂]
  simp only [homog_update_seven Q _ _ (1 : K) 0, pc_upper_scaled₂ hQ z i hk hreg,
    pc_erase_erase hk h13 h23, Finset.prod_singleton, slope]
  ring

/-- **Double pole identity**: under generic agreement, let the lower faces `upperLow i k` and
`upperLow i k₂` (`k ≠ k₂`, `k₃` the third index) have zero slopes and nonzero rests, all other
lower slopes be nonzero, and let `upperLow j k' = upperLow i k` with `upperLow i k₂` not entering
face `j`. Then `Δ²_{t,t₂} Q(U_i) Σ_r Q(U_j) = Δ_r Q(U_j) Σ²_{t,t₂} Q(U_i)` with
`t = poleSlot k`, `t₂ = poleSlot k₂`, `r = poleSlot k'`, the four-term mixed second differences
written out. Scope: an identity at one double-pole packet; not a classification, not BHCC. -/
theorem pole_double [Infinite K] (hQ : MultiAffine Q) (h : GenericAgree Q) (v : Initial K)
    {i j : Fin 4} {k k₂ k₃ k' : Fin 3} (hk : k ≠ k₂) (h13 : k₃ ≠ k) (h23 : k₃ ≠ k₂)
    (hij : upperLow i k = upperLow j k') (hj₂ : ∀ k'', upperLow j k'' ≠ upperLow i k₂)
    (hA : slope Q (v.lowerFace (upperLow i k)) = 0)
    (hA₂ : slope Q (v.lowerFace (upperLow i k₂)) = 0)
    (hB : Q (update (v.lowerFace (upperLow i k)) 7 0) ≠ 0)
    (hB₂ : Q (update (v.lowerFace (upperLow i k₂)) 7 0) ≠ 0)
    (hl : ∀ ℓ, ℓ ≠ upperLow i k → ℓ ≠ upperLow i k₂ → slope Q (v.lowerFace ℓ) ≠ 0) :
    (Q (update (update (update (v.upperFace Q i) (poleSlot k) 1) (poleSlot k₂) 1) 7 0) -
        Q (update (update (update (v.upperFace Q i) (poleSlot k) 1) (poleSlot k₂) 0) 7 0) -
        Q (update (update (update (v.upperFace Q i) (poleSlot k) 0) (poleSlot k₂) 1) 7 0) +
        Q (update (update (update (v.upperFace Q i) (poleSlot k) 0) (poleSlot k₂) 0) 7 0)) *
      (slope Q (update (v.upperFace Q j) (poleSlot k') 1) -
        slope Q (update (v.upperFace Q j) (poleSlot k') 0)) =
    (Q (update (update (v.upperFace Q j) (poleSlot k') 1) 7 0) -
        Q (update (update (v.upperFace Q j) (poleSlot k') 0) 7 0)) *
      (slope Q (update (update (v.upperFace Q i) (poleSlot k) 1) (poleSlot k₂) 1) -
        slope Q (update (update (v.upperFace Q i) (poleSlot k) 1) (poleSlot k₂) 0) -
        slope Q (update (update (v.upperFace Q i) (poleSlot k) 0) (poleSlot k₂) 1) +
        slope Q (update (update (v.upperFace Q i) (poleSlot k) 0) (poleSlot k₂) 0)) := by
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  have hc := congrArg (MvPolynomial.eval z) (crossPoly_eq_zero_of_genericAgree hQ h i j)
  have h₃ : slope Q ((initialOfCoords z).lowerFace (upperLow i k₃)) ≠ 0 :=
    hl _ (fun e ↦ h13 (pc_upperLow_inj i _ _ e)) (fun e ↦ h23 (pc_upperLow_inj i _ _ e))
  have hrj : ∀ k'', k'' ≠ k' → slope Q ((initialOfCoords z).lowerFace (upperLow j k'')) ≠ 0 :=
    fun k'' hk'' ↦ hl _ (fun e ↦ hk'' (pc_upperLow_inj j _ _ (e.trans hij))) (hj₂ k'')
  have hAj : slope Q ((initialOfCoords z).lowerFace (upperLow j k')) = 0 := hij ▸ hA
  rw [crossPoly, map_zero, map_sub, map_mul, map_mul,
    eval_upperB_of_double_pole hQ z i hk h13 h23 hA hA₂ h₃,
    eval_upperA_of_double_pole hQ z i hk h13 h23 hA hA₂ h₃,
    eval_upperB_of_pole hQ z j k' hAj hrj, eval_upperA_of_pole hQ z j k' hAj hrj, ← hij] at hc
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero h₃ (pc_prod_ne_zero hrj))
    (pow_ne_zero 2 hB)) hB₂
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp ?_).resolve_left hne
  linear_combination -hc

end

end IntegrableSystems.CubeType
