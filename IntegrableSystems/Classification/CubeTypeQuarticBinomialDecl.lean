module

public import IntegrableSystems.Classification.CubeTypeHomQuarticBinomialPoly
public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace

/-!
# Complementary quartic binomials modulo the declared relation

Blueprint chapter `Classification_CubeTypeQuarticBinomialDecl`.

For the complementary quartic binomials `B_{i,κ} = x_{S_i} - κ x_{S_iᶜ}` (`|S_i| = 4`, `7 ∈ S_i`):

* `coeff_cubePull_binomialPoly`, `cubePull_binomialPoly_diag`, `cubePull_binomialPoly_antidiag`,
  `rename_rho_binomialPoly`, `twist_evalP_binomialPoly`: common pullbacks, reversal and
  checkerboard twist of a binomial.
* `diag_or_antidiag_of_coeff`, `eq_of_comOrbit_binomialPoly`, `diag_or_antidiag_of_signHom`:
  rigidity of the common orbit (characteristic zero).
* `BinFamily`, `binFamily_twist_closed`, `u0DeclEquiv_binomialPoly_iff`: for `κ² ≠ 1`
  (characteristic zero), `B_{i,κ} ∼ B_{j,κ'}` iff `S_j ∈ {S_i, ρ(S_i)}` and `κ' ∈ {κ, κ⁻¹}`.
* `u0DeclEquiv_agreeing_iff`: five declared classes among the seven GA binomials (`κ² ≠ 1`).
* `u0DeclEquiv_binomialPoly_merge`: for `κ² = 1`, `B_{i,κ} ∼ B_{j,κ}` when `S_j = S_iᶜ ∆ {1,2,3,7}`
  (a sufficient condition only; the complete classes at `κ = ±1` are not decided here).

Scope: O2-E (b2) for the complementary quartic binomial ansatz only; not the full-support quartic
stratum, not O2, no BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.QuarticBinomials

open Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — quartic binomials modulo the declared relation -/

section Pull

private theorem qbd_compl (i : Fin 35) : complement i = (support i)ᶜ :=
  (support_complement i).2.2

private theorem qbd_coeff_binomial (i : Fin 35) (κ : K) (S : Finset (Fin 8)) :
    (binomialPoly i κ).coeff (Multiaffine.squarefreeExponent S) =
      (if support i = S then 1 else 0) + (if complement i = S then -κ else 0) := by
  simp only [binomialPoly, Multiaffine.prod_X_eq_monomial, C_mul_monomial, coeff_sub,
    coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, mul_one]
  split_ifs <;> ring

private theorem qbd_prod_ite (S T : Finset (Fin 8)) (a b c d : K) :
    ∏ k, (if k ∈ S then (if k ∈ T then a else b) else (if k ∈ T then c else d)) =
      a ^ (S ∩ T).card * b ^ (S \ T).card * c ^ (Sᶜ ∩ T).card * d ^ (Sᶜ \ T).card := by
  rw [← prod_mul_prod_compl S]
  have h1 : ∏ k ∈ S, (if k ∈ S then (if k ∈ T then a else b) else (if k ∈ T then c else d)) =
      ∏ k ∈ S, (if k ∈ T then a else b) := prod_congr rfl fun k hk ↦ by simp [hk]
  have h2 : ∏ k ∈ Sᶜ, (if k ∈ S then (if k ∈ T then a else b) else (if k ∈ T then c else d)) =
      ∏ k ∈ Sᶜ, (if k ∈ T then c else d) :=
    prod_congr rfl fun k hk ↦ by simp [mem_compl.mp hk]
  rw [h1, h2, prod_ite, prod_ite, prod_const, prod_const, prod_const, prod_const,
    filter_mem_eq_inter, filter_mem_eq_inter, filter_notMem_eq_sdiff, filter_notMem_eq_sdiff]
  ring

/-- **Coefficients of a common pullback of a binomial**: the coefficient of `x_T` in the
`(a, b, c, d)`-pullback of `B_{i,κ}`. Project-local (chapter
`Classification_CubeTypeQuarticBinomialDecl`). -/
theorem coeff_cubePull_binomialPoly (i : Fin 35) (κ : K) (g : K × K × K × K)
    (T : Finset (Fin 8)) :
    (cubePull (binomialPoly i κ) (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T) =
      g.1 ^ (support i ∩ T).card * g.2.1 ^ (support i \ T).card *
          g.2.2.1 ^ (complement i ∩ T).card * g.2.2.2 ^ (complement i \ T).card -
        κ * (g.1 ^ (complement i ∩ T).card * g.2.1 ^ (complement i \ T).card *
          g.2.2.1 ^ (support i ∩ T).card * g.2.2.2 ^ (support i \ T).card) := by
  rw [coeff_cubePull]
  simp only [qbd_coeff_binomial, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, qbd_prod_ite]
  rw [qbd_compl, compl_compl]
  ring

private theorem qbd_card_support (i : Fin 35) : (support i).card = 4 :=
  (support_complement i).1

private theorem qbd_card_complement (i : Fin 35) : (complement i).card = 4 := by
  fin_cases i <;> decide

/-- The pullback of a binomial as an explicit difference of two products. -/
private theorem qbd_cubePull_eq (i : Fin 35) (κ : K) (g : K × K × K × K) :
    cubePull (binomialPoly i κ) (fun _ ↦ g) =
      (∏ k ∈ support i, (C g.1 * X k + C g.2.1)) *
          ∏ k ∈ complement i, (C g.2.2.1 * X k + C g.2.2.2) -
        C κ * ((∏ k ∈ complement i, (C g.1 * X k + C g.2.1)) *
          ∏ k ∈ support i, (C g.2.2.1 * X k + C g.2.2.2)) := by
  simp only [cubePull, qbd_coeff_binomial, map_add, add_mul, sum_add_distrib, apply_ite C,
    ite_mul, C_0, zero_mul, sum_ite_eq, mem_univ, ite_true, C_1, one_mul]
  rw [← qbd_compl, qbd_compl i, compl_compl, ← qbd_compl, map_neg]
  ring

private theorem qbd_prod_lin (T : Finset (Fin 8)) (hT : T.card = 4) (a : K) :
    ∏ k ∈ T, (C a * X k + C 0 : MvPolynomial (Fin 8) K) = C (a ^ 4) * ∏ k ∈ T, X k := by
  simp [prod_mul_distrib, prod_const, hT, map_pow]

private theorem qbd_prod_const (T : Finset (Fin 8)) (hT : T.card = 4) (d : K) :
    ∏ k ∈ T, (C 0 * X k + C d : MvPolynomial (Fin 8) K) = C (d ^ 4) := by
  simp [prod_const, hT, map_pow]

/-- **Diagonal pullback of a binomial**: the `(a, 0, 0, d)`-pullback of `B_{i,κ}` is
`a⁴d⁴ · B_{i,κ}`. Project-local. -/
theorem cubePull_binomialPoly_diag (i : Fin 35) (κ a d : K) :
    cubePull (binomialPoly i κ) (fun _ ↦ (a, 0, 0, d)) = C (a ^ 4 * d ^ 4) * binomialPoly i κ := by
  rw [qbd_cubePull_eq]
  simp only
  rw [qbd_prod_lin _ (qbd_card_support i), qbd_prod_lin _ (qbd_card_complement i),
    qbd_prod_const _ (qbd_card_support i), qbd_prod_const _ (qbd_card_complement i),
    binomialPoly, map_mul]
  ring

/-- **Anti-diagonal pullback of a binomial**: for `κ ≠ 0` the `(0, b, c, 0)`-pullback of
`B_{i,κ}` is `-κ b⁴c⁴ · B_{i,κ⁻¹}`. Project-local. -/
theorem cubePull_binomialPoly_antidiag (i : Fin 35) {κ : K} (hκ : κ ≠ 0) (b c : K) :
    cubePull (binomialPoly i κ) (fun _ ↦ (0, b, c, 0)) =
      C (-κ * b ^ 4 * c ^ 4) * binomialPoly i κ⁻¹ := by
  rw [qbd_cubePull_eq]
  simp only
  have e1 : ∀ T : Finset (Fin 8), T.card = 4 →
      ∏ k ∈ T, (C 0 * X k + C b : MvPolynomial (Fin 8) K) = C (b ^ 4) := fun T hT ↦
    qbd_prod_const T hT b
  have e2 : ∀ T : Finset (Fin 8), T.card = 4 →
      ∏ k ∈ T, (C c * X k + C 0 : MvPolynomial (Fin 8) K) = C (c ^ 4) * ∏ k ∈ T, X k :=
    fun T hT ↦ qbd_prod_lin T hT c
  rw [e1 _ (qbd_card_support i), e1 _ (qbd_card_complement i), e2 _ (qbd_card_support i),
    e2 _ (qbd_card_complement i), binomialPoly]
  have hk : (C κ : MvPolynomial (Fin 8) K) * C κ⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hκ, C_1]
  simp only [map_mul, map_neg, map_pow]
  linear_combination (-(C b ^ 4 * C c ^ 4 * ∏ k ∈ complement i, (X k : MvPolynomial (Fin 8) K))) * hk

end Pull

/-! ### The reversal and the checkerboard twist -/

section RhoTwist

/-- The reversal on binomial indices (the support of `rhoIdx i` is `ρ(S_i)`). -/
private def rhoIdx : Fin 35 → Fin 35 :=
  ![5, 1, 11, 10, 9, 0, 8, 7, 6, 4, 3, 2, 14, 13, 12, 15, 27, 26, 25, 21, 20, 19, 33, 32, 31,
    18, 17, 16, 30, 29, 28, 24, 23, 22, 34]

private theorem qbd_support_rhoIdx (i : Fin 35) :
    support (rhoIdx i) = (support i).image (Symmetry.gen 2) := by
  fin_cases i <;> decide

private theorem qbd_complement_rhoIdx (i : Fin 35) :
    complement (rhoIdx i) = (complement i).image (Symmetry.gen 2) := by
  fin_cases i <;> decide

private theorem qbd_rename_prod (T : Finset (Fin 8)) :
    rename (Symmetry.gen 2) (∏ k ∈ T, X k : MvPolynomial (Fin 8) K) =
      ∏ k ∈ T.image (Symmetry.gen 2), X k := by
  rw [map_prod, prod_image fun x _ y _ h ↦ (Symmetry.gen 2).injective h]
  simp [rename_X]

private theorem qbd_rename_rhoIdx (i : Fin 35) (κ : K) :
    rename (Symmetry.gen 2) (binomialPoly i κ) = binomialPoly (rhoIdx i) κ := by
  rw [binomialPoly, binomialPoly, map_sub, map_mul, rename_C, qbd_rename_prod, qbd_rename_prod,
    qbd_support_rhoIdx, qbd_complement_rhoIdx]

/-- **The reversal on binomials**: `rename ρ B_{i,κ} = B_{j,κ}` with `S_j = ρ(S_i)`, for every
`κ`. Project-local. -/
theorem rename_rho_binomialPoly (i : Fin 35) :
    ∃ j : Fin 35, support j = (support i).image (Symmetry.gen 2) ∧
      ∀ κ : K, rename (Symmetry.gen 2) (binomialPoly i κ) = binomialPoly j κ :=
  ⟨rhoIdx i, qbd_support_rhoIdx i, qbd_rename_rhoIdx i⟩

private theorem qbd_checker_sq (v : Fin 8) : (checkerboard v : K) * checkerboard v = 1 := by
  fin_cases v <;> simp [checkerboard]

private theorem qbd_prod_checker_compl (i : Fin 35) :
    ∏ v ∈ complement i, (checkerboard v : K) = ∏ v ∈ support i, checkerboard v := by
  have h1 : (∏ v ∈ support i, (checkerboard v : K)) * ∏ v ∈ complement i, checkerboard v = 1 := by
    rw [qbd_compl, prod_mul_prod_compl]
    simp [Fin.prod_univ_eight, checkerboard]
  have h2 : (∏ v ∈ support i, (checkerboard v : K)) * ∏ v ∈ support i, checkerboard v = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun v _ ↦ qbd_checker_sq v
  linear_combination (∏ v ∈ support i, (checkerboard v : K)) * h1 -
    (∏ v ∈ complement i, (checkerboard v : K)) * h2

private theorem qbd_evalP_binomial (i : Fin 35) (κ : K) (f : Fin 8 → K) :
    evalP (binomialPoly i κ) f = ∏ k ∈ support i, f k - κ * ∏ k ∈ complement i, f k := by
  simp [evalP, binomialPoly]

/-- **The checkerboard twist of a binomial** multiplies it by `σ_i = ∏_{v ∈ S_i} ε_v`.
Project-local. -/
theorem twist_evalP_binomialPoly (i : Fin 35) (κ : K) :
    twist checkerboard (evalP (binomialPoly i κ)) =
      evalP (C (∏ v ∈ support i, (checkerboard v : K)) * binomialPoly i κ) := by
  funext f
  rw [twist, qbd_evalP_binomial, evalP, eval_mul, eval_C, ← evalP, qbd_evalP_binomial,
    prod_mul_distrib, prod_mul_distrib, qbd_prod_checker_compl]
  ring

end RhoTwist

/-! ### Rigidity of the common orbit -/

section Rigid

/-- A second support vertex (`≠ 7`). -/
private def qbdS (i : Fin 35) : Fin 8 :=
  if i.val < 15 then 0 else if i.val < 25 then 1 else if i.val < 31 then 2 else
    if i.val < 34 then 3 else 4

/-- A complement vertex. -/
private def qbdT (i : Fin 35) : Fin 8 :=
  if i.val = 0 then 3 else if i.val < 5 then 2 else if i.val < 15 then 1 else 0

/-- The four cardinalities in the coefficient formula. -/
private def qbdCard (i : Fin 35) (T : Finset (Fin 8)) : ℕ × ℕ × ℕ × ℕ :=
  ((support i ∩ T).card, (support i \ T).card, (complement i ∩ T).card, (complement i \ T).card)

/-- The coefficient formula in terms of the four cardinalities. -/
private def qbdVal (g : K × K × K × K) (κ : K) (n : ℕ × ℕ × ℕ × ℕ) : K :=
  g.1 ^ n.1 * g.2.1 ^ n.2.1 * g.2.2.1 ^ n.2.2.1 * g.2.2.2 ^ n.2.2.2 -
    κ * (g.1 ^ n.2.2.1 * g.2.1 ^ n.2.2.2 * g.2.2.1 ^ n.1 * g.2.2.2 ^ n.2.1)

private theorem qbd_coeff_val (i : Fin 35) (κ : K) (g : K × K × K × K) (T : Finset (Fin 8)) :
    (cubePull (binomialPoly i κ) (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T) =
      qbdVal g κ (qbdCard i T) :=
  coeff_cubePull_binomialPoly i κ g T

private theorem qbd_cards (i : Fin 35) :
    qbdCard i {7} = (1, 3, 0, 4) ∧ qbdCard i {qbdT i} = (0, 4, 1, 3) ∧
      qbdCard i {7, qbdS i} = (2, 2, 0, 4) ∧ qbdCard i {7}ᶜ = (3, 1, 4, 0) ∧
      qbdCard i {qbdT i}ᶜ = (4, 0, 3, 1) ∧ qbdCard i {7, qbdS i}ᶜ = (2, 2, 4, 0) ∧
      qbdCard i ∅ = (0, 4, 0, 4) ∧ qbdCard i univ = (4, 0, 4, 0) ∧
      ({7} : Finset (Fin 8)).card = 1 ∧ ({qbdT i} : Finset (Fin 8)).card = 1 ∧
      ({7, qbdS i} : Finset (Fin 8)).card = 2 ∧ ({7}ᶜ : Finset (Fin 8)).card = 7 ∧
      ({qbdT i}ᶜ : Finset (Fin 8)).card = 7 ∧ ({7, qbdS i}ᶜ : Finset (Fin 8)).card = 6 := by
  fin_cases i <;> decide

/-- The core elimination: the three low coefficients force `p q = 0`. -/
private theorem qbd_pair [CharZero K] {p q u w κ : K} (hΔ : u ≠ w)
    (e1 : p ^ 3 * q ^ 3 * (u - κ * w) = 0) (e2 : p ^ 3 * q ^ 3 * (w - κ * u) = 0)
    (e3 : κ = -1 → p ^ 2 * q ^ 2 * (u ^ 2 + w ^ 2) = 0) : p * q = 0 := by
  by_contra hpq
  have hp3 : p ^ 3 * q ^ 3 ≠ 0 := by rw [← mul_pow]; exact pow_ne_zero 3 hpq
  have hp2 : p ^ 2 * q ^ 2 ≠ 0 := by rw [← mul_pow]; exact pow_ne_zero 2 hpq
  have f1 : u - κ * w = 0 := (mul_eq_zero.mp e1).resolve_left hp3
  have f2 : w - κ * u = 0 := (mul_eq_zero.mp e2).resolve_left hp3
  have h : (1 - κ) * (1 + κ) * u = 0 := by linear_combination f1 + κ * f2
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hΔ (by linear_combination f1 - w * h)
    · have hk : κ = -1 := by linear_combination h
      have g3 := (mul_eq_zero.mp (e3 hk)).resolve_left hp2
      subst hk
      have hu : (2 : K) * u ^ 2 = 0 := by linear_combination g3 + (u - w) * f1
      have hu0 : u = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp hu).resolve_left two_ne_zero)
      exact hΔ (by linear_combination 2 * hu0 - f1)
  · have hw : w = 0 := by linear_combination f2 + κ * h
    exact hΔ (by rw [h, hw])

private theorem qbd_finish {a b c d : K} (hbd : b * d = 0) (hac : a * c = 0)
    (hΔ : a * d - b * c ≠ 0) : (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) := by
  rcases mul_eq_zero.mp hbd with hb | hd
  · subst hb
    have ha : a ≠ 0 := fun h ↦ hΔ (by rw [h]; ring)
    exact Or.inl ⟨rfl, (mul_eq_zero.mp hac).resolve_left ha⟩
  · subst hd
    have hc : c ≠ 0 := fun h ↦ hΔ (by rw [h]; ring)
    exact Or.inr ⟨(mul_eq_zero.mp hac).resolve_right hc, rfl⟩

/-- **A binomial-like pullback is diagonal or anti-diagonal** (characteristic zero): if the
`g`-pullback of `B_{i,κ}` has zero coefficients at every `x_T` with `|T| ∈ {1, 2, 6, 7}` and
`gdet g ≠ 0`, then `g = (a, 0, 0, d)` or `g = (0, b, c, 0)`. The hypothesis `κ ≠ 0` of the
blueprint is not needed. Project-local. -/
theorem diag_or_antidiag_of_coeff [CharZero K] (i : Fin 35) (κ : K) {g : K × K × K × K}
    (hg : gdet g ≠ 0)
    (h : ∀ T : Finset (Fin 8), T.card ∈ ({1, 2, 6, 7} : Finset ℕ) →
      (cubePull (binomialPoly i κ) (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T) = 0) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, -, -, d1, d2, d3, d4, d5, d6⟩ := qbd_cards i
  have v : ∀ T : Finset (Fin 8), T.card ∈ ({1, 2, 6, 7} : Finset ℕ) →
      qbdVal g κ (qbdCard i T) = 0 := fun T hT ↦ (qbd_coeff_val i κ g T).symm.trans (h T hT)
  have h1 := v {7} (by rw [d1]; decide)
  have h2 := v {qbdT i} (by rw [d2]; decide)
  have h3 := v {7, qbdS i} (by rw [d3]; decide)
  have h4 := v {7}ᶜ (by rw [d4]; decide)
  have h5 := v {qbdT i}ᶜ (by rw [d5]; decide)
  have h6 := v {7, qbdS i}ᶜ (by rw [d6]; decide)
  rw [c1] at h1; rw [c2] at h2; rw [c3] at h3; rw [c4] at h4; rw [c5] at h5; rw [c6] at h6
  obtain ⟨a, b, c, d⟩ := g
  simp only [qbdVal, gdet] at h1 h2 h3 h4 h5 h6 hg ⊢
  have hbd : b * d = 0 := qbd_pair (u := a * d) (w := b * c) (κ := κ)
    (fun e ↦ hg (by rw [e]; ring)) (by linear_combination h1) (by linear_combination h2)
    (fun hk ↦ by subst hk; linear_combination h3)
  have hac : a * c = 0 := qbd_pair (u := b * c) (w := a * d) (κ := κ)
    (fun e ↦ hg (by rw [e]; ring)) (by linear_combination h4) (by linear_combination h5)
    (fun hk ↦ by subst hk; linear_combination h6)
  exact qbd_finish hbd hac hg

private theorem qbd_coeff_binomial_of_card (i : Fin 35) (κ : K) {T : Finset (Fin 8)}
    (hT : T.card ≠ 4) : (binomialPoly i κ).coeff (Multiaffine.squarefreeExponent T) = 0 := by
  have n1 : support i ≠ T := fun e ↦ hT (e ▸ qbd_card_support i)
  have n2 : complement i ≠ T := fun e ↦ hT (e ▸ qbd_card_complement i)
  simp [qbd_coeff_binomial, n1, n2]

private theorem qbd_support_inj : ∀ a b : Fin 35, support a = support b → a = b := by
  decide

private theorem qbd_compl_ne_support : ∀ a b : Fin 35, complement a ≠ support b := by
  decide

/-- Two scaled binomials are equal only with equal index and parameter. -/
private theorem qbd_match {j i' : Fin 35} {t m κ' τ : K} (ht : t ≠ 0)
    (h : C t * binomialPoly j κ' = C m * binomialPoly i' τ) : i' = j ∧ κ' = τ := by
  have h1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (support j))) h
  have n1 : complement j ≠ support j := qbd_compl_ne_support j j
  have n2 : complement i' ≠ support j := qbd_compl_ne_support i' j
  simp only [coeff_C_mul, qbd_coeff_binomial, n1, n2, ite_false, ite_true, add_zero, mul_one]
    at h1
  by_cases hs : support i' = support j
  · have e := qbd_support_inj _ _ hs
    subst e
    simp only [ite_true, mul_one] at h1
    have h2 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (complement i'))) h
    have n3 : support i' ≠ complement i' := fun e ↦ qbd_compl_ne_support i' i' e.symm
    simp only [coeff_C_mul, qbd_coeff_binomial, n3, ite_false, ite_true, zero_add] at h2
    refine ⟨rfl, ?_⟩
    rw [← h1] at h2
    have : t * (κ' - τ) = 0 := by linear_combination -h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht)
  · simp only [hs, ite_false, mul_zero] at h1
    exact absurd h1 ht

/-- The source of a common-orbit datum of a binomial. -/
private theorem qbd_cond (i : Fin 35) (κ : K) (e : Bool) :
    ∃ i', (i' = i ∨ i' = rhoIdx i) ∧
      cond e (rename (Symmetry.gen 2) (binomialPoly i κ)) (binomialPoly i κ) =
        binomialPoly i' κ := by
  cases e
  · exact ⟨i, Or.inl rfl, rfl⟩
  · exact ⟨rhoIdx i, Or.inr rfl, qbd_rename_rhoIdx i κ⟩

/-- **The common orbit of a binomial meets the binomials in its reversal-inversion orbit**
(characteristic zero): if `ComOrbit B_{i,κ} (t · B_{j,κ'})` with `κ, t ≠ 0`, then
`S_j ∈ {S_i, ρ(S_i)}` and `κ' ∈ {κ, κ⁻¹}`. The hypothesis `κ' ≠ 0` of the blueprint is not
needed. Project-local. -/
theorem eq_of_comOrbit_binomialPoly [CharZero K] {i j : Fin 35} {κ κ' t : K} (hκ : κ ≠ 0)
    (ht : t ≠ 0) (h : ComOrbit (binomialPoly i κ) (C t * binomialPoly j κ')) :
    (support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) ∧
      (κ' = κ ∨ κ' * κ = 1) := by
  obtain ⟨k, hk, e, g, hg, hE⟩ := h
  obtain ⟨i', hi', hs⟩ := qbd_cond i κ e
  rw [hs] at hE
  have hz : ∀ T : Finset (Fin 8), T.card ∈ ({1, 2, 6, 7} : Finset ℕ) →
      (cubePull (binomialPoly i' κ) (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T) = 0 := by
    intro T hT
    have hT4 : T.card ≠ 4 := by simp at hT; omega
    have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent T)) hE
    simp only [coeff_C_mul, qbd_coeff_binomial_of_card j κ' hT4, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hk
  have horb : support j = support i' →
      (support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) := by
    intro e'
    rcases hi' with rfl | rfl
    · exact Or.inl e'
    · exact Or.inr (e'.trans (qbd_support_rhoIdx i))
  obtain ⟨a, b, c, d⟩ := g
  rcases diag_or_antidiag_of_coeff i' κ hg hz with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · simp only at hb hc
    subst hb hc
    rw [cubePull_binomialPoly_diag, ← mul_assoc, ← C_mul] at hE
    obtain ⟨e1, e2⟩ := qbd_match ht hE
    exact ⟨horb (by rw [e1]), Or.inl e2⟩
  · simp only at ha hd
    subst ha hd
    rw [cubePull_binomialPoly_antidiag i' hκ, ← mul_assoc, ← C_mul] at hE
    obtain ⟨e1, e2⟩ := qbd_match ht hE
    exact ⟨horb (by rw [e1]), Or.inr (by rw [e2, inv_mul_cancel₀ hκ])⟩

/-- **Sign-homogeneous pullbacks of a binomial are diagonal or anti-diagonal** (characteristic
zero, `κ² ≠ 1`, `gdet g ≠ 0`, `k ≠ 0`). The hypothesis `κ ≠ 0` of the blueprint is not
needed. Project-local. -/
theorem diag_or_antidiag_of_signHom [CharZero K] (i : Fin 35) {κ k : K} (hκ2 : κ ^ 2 ≠ 1)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hk : k ≠ 0)
    (hs : SignHom (evalP (C k * cubePull (binomialPoly i κ) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
  have hκ1 : κ ≠ 1 := fun h ↦ hκ2 (by rw [h]; norm_num)
  have hκm : κ ≠ -1 := fun h ↦ hκ2 (by rw [h]; norm_num)
  obtain ⟨ε, hε⟩ := hs
  have hMA : PolyMA (C k * cubePull (binomialPoly i κ) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have key : ∀ T : Finset (Fin 8), ((-1 : K) ^ T.card - ε) * qbdVal g κ (qbdCard i T) = 0 := by
    intro T
    have h0 := coeff_signHom hMA hε T
    rw [coeff_C_mul, qbd_coeff_val] at h0
    have h1 : k * (((-1 : K) ^ T.card - ε) * qbdVal g κ (qbdCard i T)) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp h1).resolve_left hk
  obtain ⟨c1, c2, -, c4, c5, -, c7, c8, d1, d2, -, d4, d5, -⟩ := qbd_cards i
  obtain ⟨a, b, c, d⟩ := g
  simp only [gdet] at hg ⊢
  by_cases hε1 : ε = 1
  · subst hε1
    have odd : ∀ T : Finset (Fin 8), (T.card = 1 ∨ T.card = 7) →
        qbdVal (a, b, c, d) κ (qbdCard i T) = 0 := by
      intro T hT
      have h0 := key T
      have hm : (-1 : K) ^ T.card - 1 = -2 := by
        rcases hT with h | h <;> rw [h] <;> norm_num
      rw [hm] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have h1 := odd {7} (Or.inl d1)
    have h2 := odd {qbdT i} (Or.inl d2)
    have h4 := odd {7}ᶜ (Or.inr d4)
    have h5 := odd {qbdT i}ᶜ (Or.inr d5)
    rw [c1] at h1; rw [c2] at h2; rw [c4] at h4; rw [c5] at h5
    simp only [qbdVal] at h1 h2 h4 h5
    have hbd : b * d = 0 := qbd_pair (u := a * d) (w := b * c) (κ := κ)
      (fun e ↦ hg (by rw [e]; ring)) (by linear_combination h1) (by linear_combination h2)
      (fun hk' ↦ absurd hk' hκm)
    have hac : a * c = 0 := qbd_pair (u := b * c) (w := a * d) (κ := κ)
      (fun e ↦ hg (by rw [e]; ring)) (by linear_combination h4) (by linear_combination h5)
      (fun hk' ↦ absurd hk' hκm)
    exact qbd_finish hbd hac hg
  · have h0 := key ∅
    have h8 := key univ
    rw [c7, card_empty, pow_zero] at h0
    rw [c8, card_univ, Fintype.card_fin] at h8
    have hε' : (1 : K) - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε1)
    have hε8 : (-1 : K) ^ 8 - ε ≠ 0 := by norm_num; exact sub_ne_zero.mpr (Ne.symm hε1)
    have v0 := (mul_eq_zero.mp h0).resolve_left hε'
    have v8 := (mul_eq_zero.mp h8).resolve_left hε8
    simp only [qbdVal] at v0 v8
    have hκ' : (1 : K) - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ1)
    have hbd : b * d = 0 := by
      have : (b * d) ^ 4 * (1 - κ) = 0 := by linear_combination v0
      exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_right hκ')
    have hac : a * c = 0 := by
      have : (a * c) ^ 4 * (1 - κ) = 0 := by linear_combination v8
      exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_right hκ')
    exact qbd_finish hbd hac hg

end Rigid

/-! ### Twist closure and the classification for `κ² ≠ 1` -/

section Classify

/-- **The reversal-inversion family** of `B_{i,κ}`: the binomials `B_{j,t}` with
`S_j ∈ {S_i, ρ(S_i)}` and `t ∈ {κ, κ⁻¹}` (written `t = κ ∨ t κ = 1`). Project-local. -/
def BinFamily (i : Fin 35) (κ : K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ j : Fin 35, ∃ t : K,
    (support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) ∧
      (t = κ ∨ t * κ = 1) ∧ R = binomialPoly j t

private theorem qbd_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  rw [image_image]
  have h : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2)) = id := funext (Symmetry.genFun_genFun 2)
  rw [h, image_id]

private theorem qbd_orb_rho {i j : Fin 35}
    (h : support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) :
    support (rhoIdx j) = support i ∨
      support (rhoIdx j) = (support i).image (Symmetry.gen 2) := by
  rw [qbd_support_rhoIdx]
  rcases h with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, qbd_image_image])

private theorem qbd_sigma_ne (i : Fin 35) : (∏ v ∈ support i, (checkerboard v : K)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun v _ ↦ fun h ↦ by
    have := qbd_checker_sq (K := K) v
    rw [h, zero_mul] at this
    exact zero_ne_one this

private theorem qbd_twist_C_mul (i : Fin 35) (t m : K) :
    twist checkerboard (evalP (C m * binomialPoly i t)) =
      evalP (C (m * ∏ v ∈ support i, (checkerboard v : K)) * binomialPoly i t) := by
  funext f
  have h := congrFun (twist_evalP_binomialPoly i t) f
  simp only [twist, evalP, eval_mul, eval_C] at h ⊢
  rw [h]
  ring

/-- **Twist closure for `κ² ≠ 1`** (characteristic zero, `κ ≠ 0`): `BinFamily i κ` is
twist-closed. Project-local. -/
theorem binFamily_twist_closed [CharZero K] {κ : K} (hκ : κ ≠ 0) (hκ2 : κ ^ 2 ≠ 1)
    (i : Fin 35) : TwistClosed (BinFamily i κ) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨j, t, hj, htk, rfl⟩ := hR
  have ht0 : t ≠ 0 := by
    rcases htk with rfl | h
    · exact hκ
    · exact left_ne_zero_of_mul_eq_one h
  have ht2 : t ^ 2 ≠ 1 := by
    rcases htk with rfl | h
    · exact hκ2
    · intro h2
      apply hκ2
      have h3 : (t * κ) ^ 2 = 1 := by rw [h]; ring
      linear_combination h3 - κ ^ 2 * h2
  obtain ⟨k, hk, e, g, hg, rfl⟩ := hRP
  obtain ⟨j', hj', hs⟩ := qbd_cond j t e
  rw [hs] at hsign ht
  have horb : support j' = support i ∨ support j' = (support i).image (Symmetry.gen 2) := by
    rcases hj' with rfl | rfl
    · exact hj
    · exact qbd_orb_rho hj
  obtain ⟨m, t', hm, ht', hP⟩ : ∃ m t' : K, m ≠ 0 ∧ (t' = κ ∨ t' * κ = 1) ∧
      C k * cubePull (binomialPoly j' t) (fun _ ↦ g) = C m * binomialPoly j' t' := by
    obtain ⟨a, b, c, d⟩ := g
    rcases diag_or_antidiag_of_signHom j' ht2 hg hk hsign with ⟨hb, hc⟩ | ⟨ha, hd⟩
    · simp only at hb hc
      subst hb hc
      simp only [gdet, mul_zero, sub_zero] at hg
      refine ⟨k * (a ^ 4 * d ^ 4), t, ?_, htk, ?_⟩
      · exact mul_ne_zero hk (by rw [← mul_pow]; exact pow_ne_zero 4 hg)
      · rw [cubePull_binomialPoly_diag, ← mul_assoc, ← C_mul]
    · simp only at ha hd
      subst ha hd
      simp only [gdet, zero_mul, zero_sub, neg_ne_zero] at hg
      refine ⟨k * (-t * b ^ 4 * c ^ 4), t⁻¹, ?_, ?_, ?_⟩
      · have hb : b ≠ 0 := left_ne_zero_of_mul hg
        have hc : c ≠ 0 := right_ne_zero_of_mul hg
        exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht0)
          (pow_ne_zero 4 hb)) (pow_ne_zero 4 hc))
      · rcases htk with rfl | h
        · exact Or.inr (inv_mul_cancel₀ ht0)
        · exact Or.inl (inv_eq_of_mul_eq_one_right h)
      · rw [cubePull_binomialPoly_antidiag j' ht0, ← mul_assoc, ← C_mul]
  rw [hP] at ht
  have hP'eq : P' = C (m * ∏ v ∈ support j', (checkerboard v : K)) * binomialPoly j' t' :=
    MvPolynomial.funext fun x ↦ congrFun (ht.trans (qbd_twist_C_mul j' t' m)) x
  refine ⟨binomialPoly j' t', ⟨j', t', horb, ht', rfl⟩,
    m * ∏ v ∈ support j', (checkerboard v : K), mul_ne_zero hm (qbd_sigma_ne j'), false,
    (1, 0, 0, 1), by simp [gdet], ?_⟩
  rw [Bool.cond_false, cubePull_id (polyMA_binomialPoly _ _), hP'eq]

private theorem qbd_seven_notMem (i : Fin 35) : (7 : Fin 8) ∉ complement i := by
  rw [qbd_compl, mem_compl, not_not]; exact (support_complement i).2.1

private theorem qbd_eval_update (i : Fin 35) (κ : K) (F : Fin 8 → K) (y : K) :
    evalP (binomialPoly i κ) (Function.update F 7 y) =
      y * ∏ k ∈ (support i).erase 7, F k - κ * ∏ k ∈ complement i, F k := by
  rw [qbd_evalP_binomial, ← mul_prod_erase (support i) _ (support_complement i).2.1,
    Function.update_self]
  congr 2
  · exact prod_congr rfl fun k hk ↦ Function.update_of_ne (ne_of_mem_erase hk) _ _
  · exact prod_congr rfl fun k hk ↦
      Function.update_of_ne (fun (e : k = 7) ↦ qbd_seven_notMem i (e ▸ hk)) _ _

/-- On a face with nonzero entries, the slope and the solved value of a binomial are nonzero. -/
private theorem qbd_face (i : Fin 35) {κ : K} (hκ : κ ≠ 0) {a b c d e f g : K} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) :
    slope (evalP (binomialPoly i κ)) (face a b c d e f g) ≠ 0 ∧
      solve (evalP (binomialPoly i κ)) (face a b c d e f g) ≠ 0 := by
  have hF : ∀ k : Fin 8, k ≠ 7 → face a b c d e f g k ≠ 0 := by
    intro k hk
    fin_cases k <;> simp_all [face]
  have hA : ∏ k ∈ (support i).erase 7, face a b c d e f g k ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk ↦ hF k (ne_of_mem_erase hk)
  have hC : ∏ k ∈ complement i, face a b c d e f g k ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk ↦ hF k fun e ↦ qbd_seven_notMem i (e ▸ hk)
  have hs : slope (evalP (binomialPoly i κ)) (face a b c d e f g) =
      ∏ k ∈ (support i).erase 7, face a b c d e f g k := by
    rw [slope, qbd_eval_update, qbd_eval_update]; ring
  refine ⟨by rw [hs]; exact hA, ?_⟩
  rw [solve, hs, qbd_eval_update, zero_mul, zero_sub, neg_neg]
  exact div_ne_zero (mul_ne_zero hκ hC) hA

/-- The all-ones datum is a pole-avoiding witness of a binomial for the inversion. -/
private theorem qbd_witness (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (binomialPoly i κ)) 0 1 v := by
  have l := qbd_face i hκ (one_ne_zero (α := K)) one_ne_zero one_ne_zero one_ne_zero
    one_ne_zero one_ne_zero one_ne_zero
  have u := qbd_face i hκ (one_ne_zero (α := K)) one_ne_zero one_ne_zero one_ne_zero l.2 l.2 l.2
  refine ⟨⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩, ⟨l.1, l.1, l.1, l.1, u.1, u.1, u.1, u.1⟩, ?_⟩
  intro x hx
  rw [zero_sub, one_mul, neg_ne_zero]
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl := hx
  all_goals first | exact one_ne_zero | exact l.2 | exact u.2

/-- A nonzero scalar is one declared step. -/
private theorem qbd_u0DeclEquiv_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {κ : K}
    (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  have hP' : PolyMA (C κ * P) := fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP hP',
    Or.inl ⟨κ, hκ, ?_⟩⟩
  funext f
  simp [evalP]

/-- The reversal is one declared step between binomials. -/
private theorem qbd_u0DeclEquiv_rho (i : Fin 35) (κ : K) :
    U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly (rhoIdx i) κ)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_binomialPoly i κ),
    multiAffine_evalP (polyMA_binomialPoly _ κ),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, qbd_rename_rhoIdx])))⟩

/-- The inversion `κ ↦ κ⁻¹` is a declared equivalence (common Möbius map `(0, 1, 1, 0)`). -/
private theorem qbd_u0DeclEquiv_inv (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly i κ⁻¹)) := by
  have hstep := u0DeclStep_cubePull_const (polyMA_binomialPoly i κ)
    (g := ((0 : K), (1 : K), (1 : K), (0 : K))) (by simp [gdet]) (qbd_witness i hκ)
  rw [cubePull_binomialPoly_antidiag i hκ] at hstep
  have hm : -κ * 1 ^ 4 * 1 ^ 4 ≠ 0 := by simp [hκ]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
    (Relation.EqvGen.symm _ _ (qbd_u0DeclEquiv_C_mul (polyMA_binomialPoly i κ⁻¹) hm))

/-- **Quartic binomials modulo the declared relation for `κ² ≠ 1`** (characteristic zero,
`κ ≠ 0`): `B_{i,κ} ∼ B_{j,κ'}` iff `S_j ∈ {S_i, ρ(S_i)}` and `κ' ∈ {κ, κ⁻¹}`. The blueprint's
hypothesis `κ' ≠ 0` is not needed (`κ' = 0` falls on the right side's false branch). Project-local;
O2-E (b2) for the complementary quartic binomial ansatz only, not the full-support quartic
stratum, not O2, no BHCC. -/
theorem u0DeclEquiv_binomialPoly_iff [CharZero K] {i j : Fin 35} {κ κ' : K} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 ≠ 1) :
    U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly j κ')) ↔
      (support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) ∧
        (κ' = κ ∨ κ' * κ = 1) := by
  constructor
  · intro h
    obtain ⟨R, ⟨j'', t, hj'', htk, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv
      (𝓡 := BinFamily i κ)
      (fun R hR ↦ by obtain ⟨_, _, _, _, rfl⟩ := hR; exact polyMA_binomialPoly _ _)
      (binFamily_twist_closed hκ hκ2 i) ⟨i, κ, Or.inl rfl, Or.inl rfl, rfl⟩ h
    have ht0 : t ≠ 0 := by
      rcases htk with rfl | h
      · exact hκ
      · exact left_ne_zero_of_mul_eq_one h
    have hc' : ComOrbit (binomialPoly j'' t) (C 1 * binomialPoly j κ') := by
      rwa [C_1, one_mul]
    obtain ⟨ho, hk⟩ := eq_of_comOrbit_binomialPoly ht0 one_ne_zero hc'
    refine ⟨?_, ?_⟩
    · rcases ho with ho | ho <;> rcases hj'' with h' | h'
      · exact Or.inl (ho.trans h')
      · exact Or.inr (ho.trans h')
      · exact Or.inr (by rw [ho, h'])
      · exact Or.inl (by rw [ho, h', qbd_image_image])
    · rcases hk with rfl | h1 <;> rcases htk with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inl (by linear_combination κ * h1 - κ' * h2)
  · rintro ⟨ho, hk⟩
    have step1 : U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly i κ')) := by
      rcases hk with rfl | h
      · exact Relation.EqvGen.refl _
      · rw [eq_inv_of_mul_eq_one_left h]
        exact qbd_u0DeclEquiv_inv i hκ
    have step2 : U0DeclEquiv (evalP (binomialPoly i κ')) (evalP (binomialPoly j κ')) := by
      rcases ho with h | h
      · rw [qbd_support_inj _ _ h]
        exact Relation.EqvGen.refl _
      · rw [qbd_support_inj j (rhoIdx i) (h.trans (qbd_support_rhoIdx i).symm)]
        exact qbd_u0DeclEquiv_rho i κ'
    exact Relation.EqvGen.trans _ _ _ step1 step2

private theorem qbd_agreeing_orb : ∀ i ∈ agreeingIndices, ∀ j ∈ agreeingIndices,
    ((support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) ↔
      (j = i ∨ ({i, j} : Finset (Fin 35)) = {4, 9} ∨ ({i, j} : Finset (Fin 35)) = {22, 33})) := by
  decide

/-- **Five classes among the GA binomials** (characteristic zero, `κ ≠ 0`, `κ² ≠ 1`): for
`i, j ∈ {4, 7, 9, 15, 22, 29, 33}`, `equation i κ ∼ equation j κ` iff `j = i` or
`{i, j} ∈ {{4, 9}, {22, 33}}`; the classes are `{4,9}, {7}, {15}, {22,33}, {29}`.
Project-local; the complementary quartic binomial ansatz only, not O2, no BHCC. -/
theorem u0DeclEquiv_agreeing_iff [CharZero K] {κ : K} (hκ : κ ≠ 0) (hκ2 : κ ^ 2 ≠ 1)
    {i j : Fin 35} (hi : i ∈ agreeingIndices) (hj : j ∈ agreeingIndices) :
    U0DeclEquiv (equation i κ) (equation j κ) ↔
      j = i ∨ ({i, j} : Finset (Fin 35)) = {4, 9} ∨ ({i, j} : Finset (Fin 35)) = {22, 33} := by
  rw [← evalP_binomialPoly, ← evalP_binomialPoly, u0DeclEquiv_binomialPoly_iff hκ hκ2]
  simp only [true_or, and_true]
  exact qbd_agreeing_orb i hi j hj

end Classify

/-! ### The special parameters `κ = ±1` -/

section Merge

/-- `E_T(x) = ∏_{k ∈ T} (x_k + 1) ∏_{k ∉ T} (1 - x_k)`. -/
private def qbdE (T : Finset (Fin 8)) (x : Fin 8 → K) : K :=
  (∏ k ∈ T, (x k + 1)) * ∏ k ∈ Tᶜ, (1 - x k)

private theorem qbdE_ite (T : Finset (Fin 8)) (x : Fin 8 → K) :
    qbdE T x = ∏ k, (if k ∈ T then x k + 1 else 1 - x k) := by
  rw [qbdE, ← prod_mul_prod_compl T]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [hk]
  · exact prod_congr rfl fun k hk ↦ by simp [mem_compl.mp hk]

private theorem qbdE_neg (T : Finset (Fin 8)) (x : Fin 8 → K) :
    qbdE T (fun k ↦ -x k) = qbdE Tᶜ x := by
  rw [qbdE_ite, qbdE_ite]
  refine prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ T <;> simp [hk] <;> ring

private theorem qbdE_twist (T : Finset (Fin 8)) (x : Fin 8 → K) :
    qbdE T (fun k ↦ checkerboard k * x k) = qbdE (symmDiff T {1, 2, 3, 7}) x := by
  rw [qbdE_ite, qbdE_ite]
  refine prod_congr rfl fun k _ ↦ ?_
  fin_cases k <;> simp [checkerboard, mem_symmDiff] <;> split_ifs <;> ring

/-- The datum `(1, 1, -1, 1)`. -/
private abbrev qbdG : K × K × K × K := (1, 1, -1, 1)

private theorem qbd_evalP_pullG (i : Fin 35) (κ : K) (x : Fin 8 → K) :
    evalP (cubePull (binomialPoly i κ) (fun _ ↦ qbdG)) x =
      qbdE (support i) x - κ * qbdE (support i)ᶜ x := by
  rw [evalP, qbd_cubePull_eq]
  simp only [eval_sub, eval_mul, eval_prod, eval_add, eval_C, eval_X]
  rw [qbdE, qbdE, compl_compl, ← qbd_compl]
  have h1 : ∀ T : Finset (Fin 8), ∏ k ∈ T, (1 * x k + 1) = ∏ k ∈ T, (x k + 1) :=
    fun T ↦ prod_congr rfl fun k _ ↦ by ring
  have h2 : ∀ T : Finset (Fin 8), ∏ k ∈ T, (-1 * x k + 1) = ∏ k ∈ T, (1 - x k) :=
    fun T ↦ prod_congr rfl fun k _ ↦ by ring
  rw [h1, h1, h2, h2, qbd_compl]

private theorem qbd_symmDiff_compl (S O : Finset (Fin 8)) :
    symmDiff S O = (symmDiff Sᶜ O)ᶜ := by
  ext k; simp only [mem_symmDiff, mem_compl]; tauto

/-- On a face with entries of square `4`, the slope is nonzero and the solved value has
square `4` (`κ² = 1`, characteristic zero). -/
private theorem qbd_face2 [CharZero K] (i : Fin 35) {κ : K} (hκ : κ ^ 2 = 1)
    {a b c d e f g : K} (ha : a ^ 2 = 4) (hb : b ^ 2 = 4) (hc : c ^ 2 = 4) (hd : d ^ 2 = 4)
    (he : e ^ 2 = 4) (hf : f ^ 2 = 4) (hg : g ^ 2 = 4) :
    slope (evalP (binomialPoly i κ)) (face a b c d e f g) ≠ 0 ∧
      solve (evalP (binomialPoly i κ)) (face a b c d e f g) ^ 2 = 4 := by
  have hF : ∀ k : Fin 8, k ≠ 7 → face a b c d e f g k ^ 2 = 4 := by
    intro k hk
    fin_cases k <;> simp_all [face]
  have hA2 : (∏ k ∈ (support i).erase 7, face a b c d e f g k) ^ 2 = 4 ^ 3 := by
    rw [← prod_pow, prod_congr rfl fun k hk ↦ hF k (ne_of_mem_erase hk), prod_const,
      card_erase_of_mem (support_complement i).2.1, qbd_card_support]
  have hC2 : (∏ k ∈ complement i, face a b c d e f g k) ^ 2 = 4 ^ 4 := by
    rw [← prod_pow, prod_congr rfl fun k hk ↦
      hF k fun (e : k = 7) ↦ qbd_seven_notMem i (e ▸ hk), prod_const, qbd_card_complement]
  have hA : ∏ k ∈ (support i).erase 7, face a b c d e f g k ≠ 0 := fun h ↦ by
    rw [h] at hA2; norm_num at hA2
  have hs : slope (evalP (binomialPoly i κ)) (face a b c d e f g) =
      ∏ k ∈ (support i).erase 7, face a b c d e f g k := by
    rw [slope, qbd_eval_update, qbd_eval_update]; ring
  refine ⟨by rw [hs]; exact hA, ?_⟩
  rw [solve, hs, qbd_eval_update, zero_mul, zero_sub, neg_neg, div_pow, mul_pow, hκ, hC2, hA2]
  norm_num

private theorem qbd_pole_ne [CharZero K] {x : K} (hx : x ^ 2 = 4) : (1 : K) - -1 * x ≠ 0 := by
  intro h
  have e : x = -1 := by linear_combination h
  rw [e] at hx
  norm_num at hx

/-- The all-twos datum is a pole-avoiding witness of a binomial for `(1, 1, -1, 1)` when
`κ² = 1` (characteristic zero). -/
private theorem qbd_witness2 [CharZero K] (i : Fin 35) {κ : K} (hκ : κ ^ 2 = 1) :
    ∃ v, MobiusPoleWitness (evalP (binomialPoly i κ)) 1 (-1) v := by
  have h2 : (2 : K) ^ 2 = 4 := by norm_num
  have l := qbd_face2 i hκ h2 h2 h2 h2 h2 h2 h2
  have u := qbd_face2 i hκ h2 h2 h2 h2 l.2 l.2 l.2
  refine ⟨⟨2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩, ⟨l.1, l.1, l.1, l.1, u.1, u.1, u.1, u.1⟩, ?_⟩
  intro x hx
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl := hx
  all_goals refine qbd_pole_ne ?_; first | exact h2 | exact l.2 | exact u.2

/-- **The twist glues `S` to `Sᶜ ∆ O` when `κ² = 1`** (characteristic zero, `O = {1, 2, 3, 7}`):
if `S_j = S_iᶜ ∆ O` then `B_{i,κ} ∼ B_{j,κ}`, through the common Möbius datum `(1, 1, -1, 1)`,
the checkerboard twist, a scalar and the inverse Möbius step. Project-local; the complementary
quartic binomial ansatz only, not O2, no BHCC. -/
theorem u0DeclEquiv_binomialPoly_merge [CharZero K] {i j : Fin 35} {κ : K} (hκ : κ ^ 2 = 1)
    (hj : support j = symmDiff (complement i) {1, 2, 3, 7}) :
    U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly j κ)) := by
  have hκ0 : κ ≠ 0 := fun h ↦ by rw [h] at hκ; norm_num at hκ
  have hg : gdet (qbdG : K × K × K × K) ≠ 0 := by norm_num [gdet]
  have stepA : ∀ i' : Fin 35, U0DeclStep (evalP (binomialPoly i' κ))
      (evalP (cubePull (binomialPoly i' κ) (fun _ ↦ qbdG))) := fun i' ↦
    u0DeclStep_cubePull_const (polyMA_binomialPoly i' κ) hg (qbd_witness2 i' hκ)
  have hj' : symmDiff (support i) {1, 2, 3, 7} = (support j)ᶜ := by
    rw [qbd_symmDiff_compl, hj, qbd_compl]
  have hj'' : symmDiff (support i)ᶜ {1, 2, 3, 7} = support j := by rw [hj, qbd_compl]
  have htw : evalP (C (-κ) * cubePull (binomialPoly j κ) (fun _ ↦ qbdG)) =
      twist checkerboard (evalP (cubePull (binomialPoly i κ) (fun _ ↦ qbdG))) := by
    funext x
    have e1 : evalP (C (-κ) * cubePull (binomialPoly j κ) (fun _ ↦ qbdG)) x =
        -κ * evalP (cubePull (binomialPoly j κ) (fun _ ↦ qbdG)) x := by
      simp [evalP]
    rw [e1, twist, qbd_evalP_pullG, qbd_evalP_pullG, qbdE_twist, qbdE_twist, hj', hj'']
    linear_combination (qbdE (support j)ᶜ x) * hκ
  have hsign : ∀ f, evalP (cubePull (binomialPoly i κ) (fun _ ↦ qbdG)) (fun k ↦ -f k) =
      -κ * evalP (cubePull (binomialPoly i κ) (fun _ ↦ qbdG)) f := by
    intro f
    rw [qbd_evalP_pullG, qbd_evalP_pullG, qbdE_neg, qbdE_neg, compl_compl]
    linear_combination (-(qbdE (support i)ᶜ f)) * hκ
  have hMA : PolyMA (C (-κ) * cubePull (binomialPoly j κ) (fun _ ↦ qbdG)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have stepB : U0DeclStep (evalP (cubePull (binomialPoly i κ) (fun _ ↦ qbdG)))
      (evalP (C (-κ) * cubePull (binomialPoly j κ) (fun _ ↦ qbdG))) :=
    ⟨multiAffine_evalP (polyMA_cubePull _ _), multiAffine_evalP hMA,
      Or.inr (Or.inr (Or.inr ⟨htw, -κ, neg_ne_zero.mpr hκ0, hsign⟩))⟩
  have stepC := qbd_u0DeclEquiv_C_mul (polyMA_cubePull (binomialPoly j κ) (fun _ ↦ qbdG))
    (neg_ne_zero.mpr hκ0)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (stepA i))
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ stepB)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ stepC)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (stepA j)))))

end Merge

end

end IntegrableSystems.CubeType.QuarticBinomials
