module

public import IntegrableSystems.Classification.CubeTypeN2Middle
public import IntegrableSystems.Classification.CubeTypeN2SupportRules

/-!
# N2 middle square: the flattening identities (necessity, Steps 1–2)

Blueprint chapter `Classification_CubeTypeN2MiddleNec`.

* `midQ`, `midDetBD`, `midDetCD`: the four-argument middle polynomial `q(a, b, c, d)` (the value
  of `evalP R` at the middle face with last entry `d`) and its `(b, d)`- and `(c, d)`-determinants
  in the evaluation basis `{0, 1}²`.
* `midSlope_eq_midQ`, `midRule_eq_midQ`, `midQ_affine₁`, …, `midQ_affine₄`, `midQ_bilin`: basic
  identities.
* `bilin_proportional_off`, `span_eval_identity`, `eq_zero_of_biaffine_grid`: pure algebra.
* `midFlatN`, `midFlatNe`, `midFlatM`: the flattening identities `(N_O)`, `(N_{O,e})`, `(M_L)`;
  `midFlatN_of_midFlatNe`: `(N_{O,e}) ⇒ (N_O)` for every `R`.
* `midFlatN_midF1`, …, `midFlatM_midF5`: the five seeds satisfy both identities.
* `mid_pencil_line`, `mid_lambda_ne_zero`, `midDetCD_eq_splitDet`, `midDetBD_eq_splitDet`:
  the line relation and the determinant evaluations;
  `midFlatN_of_genericAgree`: GenericAgree forces `(N_O)` (explicit hypothesis
  `upperDetAt R 4 1 ≠ 0`); `midFlatM_iff_midFlatN_rename`, `midFlatM_of_genericAgree`: `(M_L)`
  by the reversal.

Scope: necessary identities only (and their verification on the seeds). Sufficiency of the
identities is not proved, and the middle stratum is not classified; N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the four-argument middle polynomial -/

noncomputable section MidQ

/-- **The four-argument middle polynomial** `q(a, b, c, d)`: the value of `evalP R` at the
middle face with `a, b, c` at positions `2, 4, 6` and last entry `d`. -/
def midQ (R : MvPolynomial (Fin 8) K) (a b c d : K) : K :=
  evalP R (update (face 0 0 a 0 b 0 c) 7 d)

/-- The `(b, d)`-determinant of `q(a, ·, c, ·)` in the evaluation basis `{0, 1}²`. -/
def midDetBD (R : MvPolynomial (Fin 8) K) (a c : K) : K :=
  midQ R a 0 c 0 * midQ R a 1 c 1 - midQ R a 0 c 1 * midQ R a 1 c 0

/-- The `(c, d)`-determinant of `q(a, b, ·, ·)` in the evaluation basis `{0, 1}²`. -/
def midDetCD (R : MvPolynomial (Fin 8) K) (a b : K) : K :=
  midQ R a b 0 0 * midQ R a b 1 1 - midQ R a b 0 1 * midQ R a b 1 0

variable {R : MvPolynomial (Fin 8) K}

private theorem midPt (a b c d : K) :
    update (face 0 0 a 0 b 0 c) 7 d = ![0, 0, a, 0, b, 0, c, d] := by
  funext i
  fin_cases i <;> simp [face, update]

/-- The middle point as an explicit vector. -/
theorem midQ_eq (R : MvPolynomial (Fin 8) K) (a b c d : K) :
    midQ R a b c d = eval ![0, 0, a, 0, b, 0, c, d] R := by
  rw [midQ, evalP, midPt]

/-- The middle slope as a difference of values of `q`. -/
theorem midSlope_eq_midQ (R : MvPolynomial (Fin 8) K) (a b c : K) :
    midSlope R a b c = midQ R a b c 1 - midQ R a b c 0 := rfl

/-- The middle rule as a quotient of values of `q`. -/
theorem midRule_eq_midQ (R : MvPolynomial (Fin 8) K) (a b c : K) :
    midRule R a b c = -midQ R a b c 0 / (midQ R a b c 1 - midQ R a b c 0) := rfl

private theorem midQ_update (R : MvPolynomial (Fin 8) K) (i : Fin 8) (a b c d y : K) :
    evalP R (update (update (face 0 0 a 0 b 0 c) 7 d) i y) =
      eval (update ![0, 0, a, 0, b, 0, c, d] i y) R := by
  rw [evalP, midPt]

/-- `q` is affine in its first argument. -/
theorem midQ_affine₁ (hR : PolyMA R) (a b c d : K) :
    midQ R a b c d = midQ R 0 b c d + a * (midQ R 1 b c d - midQ R 0 b c d) := by
  have h := multiAffine_evalP hR (update (face 0 0 a 0 b 0 c) 7 d) 2
  have e : ∀ y : K, evalP R (update (update (face 0 0 a 0 b 0 c) 7 d) 2 y) = midQ R y b c d :=
    fun y ↦ by
      rw [midQ_update, midQ_eq]
      refine congrArg (fun f ↦ eval f R) ?_
      funext j
      fin_cases j <;> simp [update]
  rw [← e a, ← e 0, ← e 1]
  exact h a

/-- `q` is affine in its second argument. -/
theorem midQ_affine₂ (hR : PolyMA R) (a b c d : K) :
    midQ R a b c d = midQ R a 0 c d + b * (midQ R a 1 c d - midQ R a 0 c d) := by
  have h := multiAffine_evalP hR (update (face 0 0 a 0 b 0 c) 7 d) 4
  have e : ∀ y : K, evalP R (update (update (face 0 0 a 0 b 0 c) 7 d) 4 y) = midQ R a y c d :=
    fun y ↦ by
      rw [midQ_update, midQ_eq]
      refine congrArg (fun f ↦ eval f R) ?_
      funext j
      fin_cases j <;> simp [update]
  rw [← e b, ← e 0, ← e 1]
  exact h b

/-- `q` is affine in its third argument. -/
theorem midQ_affine₃ (hR : PolyMA R) (a b c d : K) :
    midQ R a b c d = midQ R a b 0 d + c * (midQ R a b 1 d - midQ R a b 0 d) := by
  have h := multiAffine_evalP hR (update (face 0 0 a 0 b 0 c) 7 d) 6
  have e : ∀ y : K, evalP R (update (update (face 0 0 a 0 b 0 c) 7 d) 6 y) = midQ R a b y d :=
    fun y ↦ by
      rw [midQ_update, midQ_eq]
      refine congrArg (fun f ↦ eval f R) ?_
      funext j
      fin_cases j <;> simp [update]
  rw [← e c, ← e 0, ← e 1]
  exact h c

/-- `q` is affine in its fourth argument. -/
theorem midQ_affine₄ (hR : PolyMA R) (a b c d : K) :
    midQ R a b c d = midQ R a b c 0 + d * (midQ R a b c 1 - midQ R a b c 0) := by
  have h := multiAffine_evalP hR (update (face 0 0 a 0 b 0 c) 7 d) 7
  simp only [update_idem] at h
  exact h d

/-- **`q` is bilinear in its last two arguments**, with coefficients the second differences of
its values at `{0, 1}²`. -/
theorem midQ_bilin (hR : PolyMA R) (a b x y : K) :
    midQ R a b x y =
      (midQ R a b 1 1 - midQ R a b 1 0 - midQ R a b 0 1 + midQ R a b 0 0) * x * y +
        (midQ R a b 1 0 - midQ R a b 0 0) * x + (midQ R a b 0 1 - midQ R a b 0 0) * y +
          midQ R a b 0 0 := by
  rw [midQ_affine₃ hR a b x y, midQ_affine₄ hR a b 0 y, midQ_affine₄ hR a b 1 y]
  ring

end MidQ

/-! ## Project-local Mathlib supplement — pure algebra -/

section PureAlgebra

/-- **Graph proportionality off a finite set**: as `bilin_proportional`, with the vanishing
hypothesis only off a finite exceptional set `S`. Project-local (middle-square necessity). -/
theorem bilin_proportional_off [Infinite K] (S : Finset K) {A B C D E G H J : K}
    (hdet : E * J - G * H ≠ 0)
    (h : ∀ x : K, x ∉ S → E * x + H ≠ 0 →
      A * x * (-(G * x + J) / (E * x + H)) + B * x + C * (-(G * x + J) / (E * x + H)) + D = 0) :
    ∃ l : K, A = l * E ∧ B = l * G ∧ C = l * H ∧ D = l * J := by
  classical
  set p : Polynomial K := Polynomial.C (B * E - A * G) * Polynomial.X ^ 2 +
    Polynomial.C (B * H - A * J - C * G + D * E) * Polynomial.X +
    Polynomial.C (D * H - C * J) with hp
  have hEH : ∀ x : K, x ≠ -H / E → E * x + H ≠ 0 := by
    intro x hx h0
    by_cases hE : E = 0
    · subst hE
      apply hdet
      have : H = 0 := by simpa using h0
      rw [this]; ring
    · exact hx (by field_simp; linear_combination h0)
  have hroot : ∀ x : K, x ∉ insert (-H / E) S → p.IsRoot x := by
    intro x hx
    rw [Finset.mem_insert, not_or] at hx
    have hne := hEH x hx.1
    have hx0 := h x hx.2 hne
    have hw : -(G * x + J) / (E * x + H) * (E * x + H) = -(G * x + J) :=
      div_mul_cancel₀ _ hne
    simp only [hp, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (E * x + H) * hx0 - (A * x + C) * hw
  have hinf : Set.Infinite {x | p.IsRoot x} :=
    ((insert (-H / E) S).finite_toSet.infinite_compl).mono fun x hx ↦ hroot x hx
  have hp0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have hc : ∀ n, p.coeff n = 0 := fun n ↦ by rw [hp0, Polynomial.coeff_zero]
  have e2 : B * E - A * G = 0 := by
    have := hc 2
    simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at this
    simpa using this
  have e1 : B * H - A * J - C * G + D * E = 0 := by
    have := hc 1
    simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at this
    simpa using this
  have e0 : D * H - C * J = 0 := by
    have := hc 0
    simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at this
    simpa using this
  obtain ⟨l, hA, hB⟩ : ∃ l : K, A = l * E ∧ B = l * G := by
    by_cases hE : E = 0
    · have hG : G ≠ 0 := fun hG ↦ hdet (by rw [hE, hG]; ring)
      refine ⟨B / G, ?_, by field_simp⟩
      rw [hE] at e2
      have : A * G = 0 := by linear_combination -e2
      rw [hE, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hG
    · refine ⟨A / E, by field_simp, ?_⟩
      field_simp
      linear_combination e2
  refine ⟨l, hA, hB, ?_, ?_⟩
  · have : (C - l * H) * (E * J - G * H) = 0 := by
      subst hA hB
      linear_combination (-E) * e0 + H * e1
    have := (mul_eq_zero.mp this).resolve_right hdet
    linear_combination this
  · have : (D - l * J) * (E * J - G * H) = 0 := by
      subst hA hB
      linear_combination (-G) * e0 + J * e1
    have := (mul_eq_zero.mp this).resolve_right hdet
    linear_combination this

/-- **Membership in a pencil gives an evaluation identity**: if `u = α f₀ + β f₁` pointwise,
then `Δ u` is the explicit combination of `f₀, f₁` with coefficients read off `u(e, 0), u(e, 1)`,
where `T_{kj} = f_j(e, k)` and `Δ = det T`. Project-local. -/
theorem span_eval_identity (u f₀ f₁ : K → K → K) (e α β : K)
    (hu : ∀ c d, u c d = α * f₀ c d + β * f₁ c d) (c d : K) :
    (f₀ e 0 * f₁ e 1 - f₁ e 0 * f₀ e 1) * u c d =
      f₀ c d * (f₁ e 1 * u e 0 - f₁ e 0 * u e 1) +
        f₁ c d * (-(f₀ e 1) * u e 0 + f₀ e 0 * u e 1) := by
  rw [hu c d, hu e 0, hu e 1]
  ring

private theorem affine_eq_zero {a b x₁ x₂ : K} (hx : x₁ ≠ x₂) (h₁ : a + x₁ * b = 0)
    (h₂ : a + x₂ * b = 0) (x : K) : a + x * b = 0 := by
  have hb : b = 0 := by
    have : (x₁ - x₂) * b = 0 := by linear_combination h₁ - h₂
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hx)
  have ha : a = 0 := by rw [hb] at h₁; simpa using h₁
  rw [ha, hb]; ring

/-- **A bi-affine function vanishing on a `2 × 2` grid vanishes identically.** Project-local. -/
theorem eq_zero_of_biaffine_grid (D : K → K → K)
    (h₁ : ∀ p w, D p w = D 0 w + p * (D 1 w - D 0 w))
    (h₂ : ∀ p w, D p w = D p 0 + w * (D p 1 - D p 0)) {p₁ p₂ w₁ w₂ : K} (hp : p₁ ≠ p₂)
    (hw : w₁ ≠ w₂) (h₁₁ : D p₁ w₁ = 0) (h₁₂ : D p₁ w₂ = 0) (h₂₁ : D p₂ w₁ = 0)
    (h₂₂ : D p₂ w₂ = 0) (p w : K) : D p w = 0 := by
  have hcol : ∀ w', D p₁ w' = 0 → D p₂ w' = 0 → D p w' = 0 := fun w' ha hb ↦ by
    rw [h₁ p w']
    exact affine_eq_zero hp (by rw [← h₁]; exact ha) (by rw [← h₁]; exact hb) p
  rw [h₂ p w]
  exact affine_eq_zero hw (by rw [← h₂]; exact hcol w₁ h₁₁ h₂₁)
    (by rw [← h₂]; exact hcol w₂ h₁₂ h₂₂) w

end PureAlgebra

/-! ## The flattening identities -/

section Flat

/-- **The identity `(N_O)`**: with `f_j(x, y) = q(x, y, O, j)` and `t_{ij} = q(O, i, O, j)`,
`Δ_{bd}(O, O) ≠ 0` and `Δ_{bd}(O, O) q(a, b, c, d) = t₁₁ f₀ f₀ - t₁₀ f₀ f₁ - t₀₁ f₁ f₀ + t₀₀ f₁ f₁`
(first factor at `(a, b)`, second at `(c, d)`): one pencil on both pairs. -/
def midFlatN (R : MvPolynomial (Fin 8) K) (O : K) : Prop :=
  midDetBD R O O ≠ 0 ∧ ∀ a b c d : K,
    midDetBD R O O * midQ R a b c d =
      midQ R O 1 O 1 * midQ R a b O 0 * midQ R c d O 0 -
        midQ R O 1 O 0 * midQ R a b O 0 * midQ R c d O 1 -
        midQ R O 0 O 1 * midQ R a b O 1 * midQ R c d O 0 +
        midQ R O 0 O 0 * midQ R a b O 1 * midQ R c d O 1

/-- **The identity `(N_{O,e})`**: with `T_{kj} = q(e, k, O, j)`, `Δ_{bd}(e, O) ≠ 0` and
`Δ_{bd}(e, O) q(a, b, c, d) = f₀(c, d)(T₁₁ q(a,b,e,0) - T₀₁ q(a,b,e,1))
  + f₁(c, d)(-T₁₀ q(a,b,e,0) + T₀₀ q(a,b,e,1))`. -/
def midFlatNe (R : MvPolynomial (Fin 8) K) (O e : K) : Prop :=
  midDetBD R e O ≠ 0 ∧ ∀ a b c d : K,
    midDetBD R e O * midQ R a b c d =
      midQ R c d O 0 * (midQ R e 1 O 1 * midQ R a b e 0 - midQ R e 0 O 1 * midQ R a b e 1) +
        midQ R c d O 1 * (-(midQ R e 1 O 0) * midQ R a b e 0 + midQ R e 0 O 0 * midQ R a b e 1)

/-- **The identity `(M_L)`**: with `h_j(x, y) = q(x, L, y, j)` and `t'_{jk} = q(L, L, j, k)`,
`Δ_{cd}(L, L) ≠ 0` and `Δ_{cd}(L, L) q(a, b, c, d) = t'₁₁ h₀ h₀ - t'₁₀ h₀ h₁ - t'₀₁ h₁ h₀ + t'₀₀ h₁ h₁`
(first factor at `(a, c)`, second at `(b, d)`). -/
def midFlatM (R : MvPolynomial (Fin 8) K) (L : K) : Prop :=
  midDetCD R L L ≠ 0 ∧ ∀ a b c d : K,
    midDetCD R L L * midQ R a b c d =
      midQ R L L 1 1 * midQ R a L c 0 * midQ R b L d 0 -
        midQ R L L 1 0 * midQ R a L c 0 * midQ R b L d 1 -
        midQ R L L 0 1 * midQ R a L c 1 * midQ R b L d 0 +
        midQ R L L 0 0 * midQ R a L c 1 * midQ R b L d 1

/-- **`(N_{O,e}) ⇒ (N_O)`**, for every `R` (no irreducibility or genericity). Project-local. -/
theorem midFlatN_of_midFlatNe {R : MvPolynomial (Fin 8) K} {O e : K} (h : midFlatNe R O e) :
    midFlatN R O := by
  obtain ⟨hΔ, hN⟩ := h
  set q := midQ R with hq
  -- `(*)`: `Δ_e f_i(a, b) = t_{i0} G₀(a, b) + t_{i1} G₁(a, b)`
  have hs : ∀ i a b : K, midDetBD R e O * q a b O i =
      q O i O 0 * (q e 1 O 1 * q a b e 0 - q e 0 O 1 * q a b e 1) +
        q O i O 1 * (-(q e 1 O 0) * q a b e 0 + q e 0 O 0 * q a b e 1) :=
    fun i a b ↦ hN a b O i
  have hΔe : midDetBD R e O = q e 0 O 0 * q e 1 O 1 - q e 0 O 1 * q e 1 O 0 := rfl
  have hD : midDetBD R O O = q O 0 O 0 * q O 1 O 1 - q O 0 O 1 * q O 1 O 0 := rfl
  -- a kernel vector `(y₀, y₁)` of `t` gives a kernel vector of `T`, hence zero
  have hker : ∀ y₀ y₁ : K, y₀ * q O 0 O 0 + y₁ * q O 1 O 0 = 0 →
      y₀ * q O 0 O 1 + y₁ * q O 1 O 1 = 0 → y₀ = 0 ∧ y₁ = 0 := by
    intro y₀ y₁ h0 h1
    have hf : ∀ a b, y₀ * q a b O 0 + y₁ * q a b O 1 = 0 := fun a b ↦ by
      have : midDetBD R e O * (y₀ * q a b O 0 + y₁ * q a b O 1) = 0 := by
        linear_combination y₀ * hs 0 a b + y₁ * hs 1 a b +
          (q e 1 O 1 * q a b e 0 - q e 0 O 1 * q a b e 1) * h0 +
          (-(q e 1 O 0) * q a b e 0 + q e 0 O 0 * q a b e 1) * h1
      exact (mul_eq_zero.mp this).resolve_left hΔ
    have k0 := hf e 0
    have k1 := hf e 1
    constructor
    · have : midDetBD R e O * y₀ = 0 := by
        rw [hΔe]; linear_combination q e 1 O 1 * k0 - q e 0 O 1 * k1
      exact (mul_eq_zero.mp this).resolve_left hΔ
    · have : midDetBD R e O * y₁ = 0 := by
        rw [hΔe]; linear_combination -(q e 1 O 0) * k0 + q e 0 O 0 * k1
      exact (mul_eq_zero.mp this).resolve_left hΔ
  have hdet : midDetBD R O O ≠ 0 := by
    intro h0
    rw [hD] at h0
    obtain ⟨a11, a01⟩ := hker (q O 1 O 1) (-q O 0 O 1) (by linear_combination h0) (by ring)
    obtain ⟨a10, a00⟩ := hker (q O 1 O 0) (-q O 0 O 0) (by ring) (by linear_combination -h0)
    have a01' : q O 0 O 1 = 0 := neg_eq_zero.mp a01
    have a00' : q O 0 O 0 = 0 := neg_eq_zero.mp a00
    have hf : ∀ (i : K) a b, (i = 0 ∨ i = 1) → q a b O i = 0 := by
      intro i a b hi
      have : midDetBD R e O * q a b O i = 0 := by
        rcases hi with rfl | rfl
        · rw [hs 0 a b, a00', a01']; ring
        · rw [hs 1 a b, a10, a11]; ring
      exact (mul_eq_zero.mp this).resolve_left hΔ
    apply hΔ
    rw [hΔe, hf 0 e 0 (Or.inl rfl), hf 1 e 1 (Or.inr rfl), hf 1 e 0 (Or.inr rfl),
      hf 0 e 1 (Or.inl rfl)]
    ring
  refine ⟨hdet, fun a b c d ↦ ?_⟩
  apply mul_left_cancel₀ hΔ
  rw [hD]
  linear_combination (q O 0 O 0 * q O 1 O 1 - q O 0 O 1 * q O 1 O 0) * hN a b c d -
    q c d O 0 * q O 1 O 1 * hs 0 a b + q c d O 0 * q O 0 O 1 * hs 1 a b +
    q c d O 1 * q O 1 O 0 * hs 0 a b - q c d O 1 * q O 0 O 0 * hs 1 a b

end Flat

/-! ## The seeds satisfy both identities -/

section SeedsFlat

/-- `q` of the seed `F₁`. -/
theorem midQ_midF1 (κ a b c d : K) : midQ (midF1 κ) a b c d = a * d + κ * b * c := by
  simp [midQ_eq, midF1]

/-- `q` of the seed `F₂`. -/
theorem midQ_midF2 (κ a b c d : K) : midQ (midF2 κ) a b c d = a * b + κ * c * d := by
  simp [midQ_eq, midF2]

/-- `q` of the seed `F₃`. -/
theorem midQ_midF3 (κ a b c d : K) : midQ (midF3 κ) a b c d = a * c + κ * b * d := by
  simp [midQ_eq, midF3]

/-- `q` of the seed `F₄`. -/
theorem midQ_midF4 (κ a b c d : K) : midQ (midF4 κ) a b c d = 1 + κ * a * b * c * d := by
  simp [midQ_eq, midF4]

/-- `q` of the seed `F₅`. -/
theorem midQ_midF5 (α β γ a b c d : K) :
    midQ (midF5 α β γ) a b c d = d - α * b - β * c + α * β * a - γ := by
  simp [midQ_eq, midF5]

/-- `(N_O)` for `F₁` (`κ, O ≠ 0`; `Δ_{bd}(O, O) = -κ O²`). -/
theorem midFlatN_midF1 {κ O : K} (hκ : κ ≠ 0) (hO : O ≠ 0) : midFlatN (midF1 κ) O := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetBD, midQ_midF1]
    intro h
    have h' : -κ * O ^ 2 = 0 := by linear_combination h
    simp_all
  · simp only [midDetBD, midQ_midF1]; ring

/-- `(N_O)` for `F₂` (`κ, O ≠ 0`; `Δ_{bd}(O, O) = -κ O²`). -/
theorem midFlatN_midF2 {κ O : K} (hκ : κ ≠ 0) (hO : O ≠ 0) : midFlatN (midF2 κ) O := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetBD, midQ_midF2]
    intro h
    have h' : -κ * O ^ 2 = 0 := by linear_combination h
    simp_all
  · simp only [midDetBD, midQ_midF2]; ring

/-- `(N_O)` for `F₃` (`κ, O ≠ 0`; `Δ_{bd}(O, O) = κ O²`). -/
theorem midFlatN_midF3 {κ O : K} (hκ : κ ≠ 0) (hO : O ≠ 0) : midFlatN (midF3 κ) O := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetBD, midQ_midF3]
    intro h
    have h' : κ * O ^ 2 = 0 := by linear_combination h
    simp_all
  · simp only [midDetBD, midQ_midF3]; ring

/-- `(N_O)` for `F₄` (`κ, O ≠ 0`; `Δ_{bd}(O, O) = κ O²`). -/
theorem midFlatN_midF4 {κ O : K} (hκ : κ ≠ 0) (hO : O ≠ 0) : midFlatN (midF4 κ) O := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetBD, midQ_midF4]
    intro h
    have h' : κ * O ^ 2 = 0 := by linear_combination h
    simp_all
  · simp only [midDetBD, midQ_midF4]; ring

/-- `(N_O)` for `F₅` (`α ≠ 0`, every `O`; `Δ_{bd}(O, O) = α`). -/
theorem midFlatN_midF5 {α : K} (β γ O : K) (hα : α ≠ 0) : midFlatN (midF5 α β γ) O := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetBD, midQ_midF5]
    intro h
    exact hα (by linear_combination h)
  · simp only [midDetBD, midQ_midF5]; ring

/-- `(M_L)` for `F₁` (`κ, L ≠ 0`; `Δ_{cd}(L, L) = -κ L²`). -/
theorem midFlatM_midF1 {κ L : K} (hκ : κ ≠ 0) (hL : L ≠ 0) : midFlatM (midF1 κ) L := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetCD, midQ_midF1]
    intro h
    have h' : -κ * L ^ 2 = 0 := by linear_combination h
    simp_all
  · simp only [midDetCD, midQ_midF1]; ring

/-- `(M_L)` for `F₂` (`κ, L ≠ 0`; `Δ_{cd}(L, L) = κ L²`). -/
theorem midFlatM_midF2 {κ L : K} (hκ : κ ≠ 0) (hL : L ≠ 0) : midFlatM (midF2 κ) L := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetCD, midQ_midF2]
    intro h
    have h' : κ * L ^ 2 = 0 := by linear_combination h
    simp_all
  · simp only [midDetCD, midQ_midF2]; ring

/-- `(M_L)` for `F₃` (`κ, L ≠ 0`; `Δ_{cd}(L, L) = -κ L²`). -/
theorem midFlatM_midF3 {κ L : K} (hκ : κ ≠ 0) (hL : L ≠ 0) : midFlatM (midF3 κ) L := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetCD, midQ_midF3]
    intro h
    have h' : -κ * L ^ 2 = 0 := by linear_combination h
    simp_all
  · simp only [midDetCD, midQ_midF3]; ring

/-- `(M_L)` for `F₄` (`κ, L ≠ 0`; `Δ_{cd}(L, L) = κ L²`). -/
theorem midFlatM_midF4 {κ L : K} (hκ : κ ≠ 0) (hL : L ≠ 0) : midFlatM (midF4 κ) L := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetCD, midQ_midF4]
    intro h
    have h' : κ * L ^ 2 = 0 := by linear_combination h
    simp_all
  · simp only [midDetCD, midQ_midF4]; ring

/-- `(M_L)` for `F₅` (`β ≠ 0`, every `L`; `Δ_{cd}(L, L) = β`). -/
theorem midFlatM_midF5 {β : K} (α γ L : K) (hβ : β ≠ 0) : midFlatM (midF5 α β γ) L := by
  refine ⟨?_, fun a b c d ↦ ?_⟩
  · simp only [midDetCD, midQ_midF5]
    intro h
    exact hβ (by linear_combination h)
  · simp only [midDetCD, midQ_midF5]; ring

end SeedsFlat

/-! ## From generic agreement to `(N_O)`: the line and the scalar -/

section Necessity

variable {R : MvPolynomial (Fin 8) K}

/-- The solved value is a root of `q` in the last slot (nonzero slope). -/
theorem midQ_midRule (hR : PolyMA R) {a b c : K} (hs : midSlope R a b c ≠ 0) :
    midQ R a b c (midRule R a b c) = 0 := by
  rw [midQ_affine₄ hR, midRule_eq_midQ]
  rw [midSlope_eq_midQ] at hs
  field_simp
  ring

/-- **`q` is bilinear in its first two arguments.** -/
theorem midQ_bilin₁₂ (hR : PolyMA R) (a b c d : K) :
    midQ R a b c d =
      (midQ R 1 1 c d - midQ R 1 0 c d - midQ R 0 1 c d + midQ R 0 0 c d) * a * b +
        (midQ R 1 0 c d - midQ R 0 0 c d) * a + (midQ R 0 1 c d - midQ R 0 0 c d) * b +
          midQ R 0 0 c d := by
  rw [midQ_affine₁ hR a b c d, midQ_affine₂ hR 0 b c d, midQ_affine₂ hR 1 b c d]
  ring

/-- **The scalar is nonzero**: if `q(·, ·, O, Ψ) = λ q(p, w, ·, ·)` and `Δ_{bd}(e, O) ≠ 0` for
some `e`, then `λ ≠ 0`. -/
theorem mid_lambda_ne_zero (hR : PolyMA R) {p w O Ψ e l : K}
    (h : ∀ a b, midQ R a b O Ψ = l * midQ R p w a b) (hΔ : midDetBD R e O ≠ 0) : l ≠ 0 := by
  rintro rfl
  have h0 := h e 0
  have h1 := h e 1
  rw [midQ_affine₄ hR e 0 O Ψ, zero_mul] at h0
  rw [midQ_affine₄ hR e 1 O Ψ, zero_mul] at h1
  apply hΔ
  rw [midDetBD]
  linear_combination (midQ R e 1 O 1 - midQ R e 1 O 0) * h0 - (midQ R e 0 O 1 - midQ R e 0 O 0) * h1

/-- **The reversal swaps the two middle arguments of `q`.** -/
theorem midQ_rename_gen_two (R : MvPolynomial (Fin 8) K) (a b c d : K) :
    midQ (rename (Symmetry.gen 2) R) a b c d = midQ R a c b d := by
  rw [midQ_eq, midQ_eq, eval_rename]
  refine congrArg (fun f ↦ eval f R) ?_
  funext i
  fin_cases i <;> rfl

/-- **`(M_L)` is `(N_L)` of the reversal.** -/
theorem midFlatM_iff_midFlatN_rename (R : MvPolynomial (Fin 8) K) (L : K) :
    midFlatM R L ↔ midFlatN (rename (Symmetry.gen 2) R) L := by
  simp only [midFlatM, midFlatN, midDetBD, midDetCD, midQ_rename_gen_two]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun a b c d ↦ h a c b d⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun a b c d ↦ h a c b d⟩

/-- On the middle stratum, agreement along the `x₂₄`-line through a regular datum makes
`q(y, Φ(p; w, y), O, Ψ)` vanish off finitely many `y`. -/
private theorem mid_line_root [Infinite K] (hR : PolyMA R) (hv : R.vars ⊆ principalSupport 2)
    (hG : GenericAgree (evalP R)) {z : Fin 11 → K} {y : K}
    (hy : eval (update z 9 y) (regPoly (evalP R)) ≠ 0) :
    midQ R y (midRule R (z 2) (z 5) y) (midRule R (z 3) (z 8) (z 10))
      (midRule R (z 8) (midRule R (z 2) (z 5) (z 8)) (midRule R (z 3) (z 8) (z 10))) = 0 := by
  have hQ := multiAffine_evalP hR
  have hr := (eval_regPoly_ne_zero_iff hQ _).mp hy
  have hag := agree_of_genericAgree hQ hG _ hr
  have h24 := ((agree_iff_mid hv _).mp hag).2
  obtain ⟨-, -, -, -, -, -, -, hs4⟩ := hr
  rw [(mid_slopes hv _).2.2.2.2.2.2.2] at hs4
  have hroot := midQ_midRule hR hs4
  rw [← (mid_tops hv _).2.2.2, ← h24, (mid_tops hv _).2.1] at hroot
  simp only [(mid_lower hv _).1, (mid_lower hv _).2.1, (mid_lower hv _).2.2.2] at hroot
  simpa [initialOfCoords, update] using hroot

/-- **The S1 relation on a line**: at a regular datum `z` with `Δ_{cd}(x₂, x₁₂) ≠ 0`,
`q(·, ·, O, Ψ)` is a multiple of `q(x₂, x₁₂, ·, ·)`, where `O = x₂₃₄` and `Ψ = top₂`. -/
theorem mid_pencil_line [Infinite K] (hR : PolyMA R) (hv : R.vars ⊆ principalSupport 2)
    (hG : GenericAgree (evalP R)) {z : Fin 11 → K} (hz : eval z (regPoly (evalP R)) ≠ 0)
    (hdet : midDetCD R (z 2) (z 5) ≠ 0) :
    ∃ l : K, ∀ a b : K,
      midQ R a b (midRule R (z 3) (z 8) (z 10))
          (midRule R (z 8) (midRule R (z 2) (z 5) (z 8)) (midRule R (z 3) (z 8) (z 10))) =
        l * midQ R (z 2) (z 5) a b := by
  classical
  set O := midRule R (z 3) (z 8) (z 10)
  set Ψ := midRule R (z 8) (midRule R (z 2) (z 5) (z 8)) O
  set p := z 2
  set w := z 5
  have hfin := eval_update_zeros_finite_gen hz 9
  set S := hfin.toFinset
  -- coefficients of `q(p, w, ·, ·)` and of `q(·, ·, O, Ψ)`
  set J := midQ R p w 0 0
  set G := midQ R p w 1 0 - J
  set H := midQ R p w 0 1 - J
  set E := midQ R p w 1 1 - midQ R p w 1 0 - midQ R p w 0 1 + J
  set D := midQ R 0 0 O Ψ
  set B := midQ R 1 0 O Ψ - D
  set Cc := midQ R 0 1 O Ψ - D
  set A := midQ R 1 1 O Ψ - midQ R 1 0 O Ψ - midQ R 0 1 O Ψ + D
  have hqp : ∀ x y, midQ R p w x y = E * x * y + G * x + H * y + J := fun x y ↦ by
    rw [midQ_bilin hR p w x y]
  have hqO : ∀ a b, midQ R a b O Ψ = A * a * b + B * a + Cc * b + D := fun a b ↦ by
    rw [midQ_bilin₁₂ hR a b O Ψ]
  have hdet' : E * J - G * H ≠ 0 := by
    rw [midDetCD] at hdet
    intro h0; apply hdet
    linear_combination h0
  obtain ⟨l, hA, hB, hC, hD⟩ := bilin_proportional_off S hdet' fun x hx hne ↦ by
    have hx' : eval (update z 9 x) (regPoly (evalP R)) ≠ 0 := by
      simpa [S] using hx
    have h := mid_line_root hR hv hG hx'
    have hrule : midRule R p w x = -(G * x + J) / (E * x + H) := by
      rw [midRule_eq_midQ, hqp, hqp]
      congr 1
      · ring
      · ring
    rw [hrule, hqO] at h
    exact h
  refine ⟨l, fun a b ↦ ?_⟩
  rw [hqO, hqp, hA, hB, hC, hD]
  ring

/-- Split coefficients only read the variables of `R` other than `t, 7`. -/
private theorem eval_split_congr {t : Fin 8} {P : MvPolynomial (Fin 8) K}
    (hP : P.vars ⊆ (R.vars.erase t).erase 7) {f g : Fin 8 → K}
    (h : ∀ v ∈ R.vars, v ≠ t → v ≠ 7 → f v = g v) : eval f P = eval g P := by
  refine evalP_congr_vars (P := P) fun v hv ↦ ?_
  have := hP hv
  simp only [Finset.mem_erase] at this
  exact h v this.2.2 this.2.1 this.1

/-- **`Δ_{cd}` is minus the split determinant `D₆`** at the middle point. -/
theorem midDetCD_eq_splitDet (hR : PolyMA R) (a b : K) :
    midDetCD R a b = -eval ![0, 0, a, 0, b, 0, 0, 0]
      (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := 6)
  have hc : ∀ c d : K, ∀ v ∈ R.vars, v ≠ 6 → v ≠ 7 →
      (![0, 0, a, 0, b, 0, c, d] : Fin 8 → K) v = ![0, 0, a, 0, b, 0, 0, 0] v := by
    intro c d v _ h6 h7
    fin_cases v <;> simp_all
  have key : ∀ c d : K, midQ R a b c d =
      (eval ![0, 0, a, 0, b, 0, 0, 0] (splitA₀ R 6) +
        eval ![0, 0, a, 0, b, 0, 0, 0] (splitA₁ R 6) * c) * d +
      eval ![0, 0, a, 0, b, 0, 0, 0] (splitB₀ R 6) +
        eval ![0, 0, a, 0, b, 0, 0, 0] (splitB₁ R 6) * c := by
    intro c d
    rw [midQ_eq]
    conv_lhs => rw [eq_split hR (by decide : (6 : Fin 8) ≠ 7)]
    simp only [map_add, map_mul, eval_X]
    rw [eval_split_congr h1 (hc c d), eval_split_congr h2 (hc c d),
      eval_split_congr h3 (hc c d), eval_split_congr h4 (hc c d)]
    simp only [Matrix.cons_val]
    ring
  rw [midDetCD, key, key, key, key, map_sub, map_mul, map_mul]
  ring

/-- **`Δ_{bd}` is minus the split determinant `D₄`** at the middle point. -/
theorem midDetBD_eq_splitDet (hR : PolyMA R) (a c : K) :
    midDetBD R a c = -eval ![0, 0, a, 0, 0, 0, c, 0]
      (splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := 4)
  have hc : ∀ b d : K, ∀ v ∈ R.vars, v ≠ 4 → v ≠ 7 →
      (![0, 0, a, 0, b, 0, c, d] : Fin 8 → K) v = ![0, 0, a, 0, 0, 0, c, 0] v := by
    intro b d v _ h4 h7
    fin_cases v <;> simp_all
  have key : ∀ b d : K, midQ R a b c d =
      (eval ![0, 0, a, 0, 0, 0, c, 0] (splitA₀ R 4) +
        eval ![0, 0, a, 0, 0, 0, c, 0] (splitA₁ R 4) * b) * d +
      eval ![0, 0, a, 0, 0, 0, c, 0] (splitB₀ R 4) +
        eval ![0, 0, a, 0, 0, 0, c, 0] (splitB₁ R 4) * b := by
    intro b d
    rw [midQ_eq]
    conv_lhs => rw [eq_split hR (by decide : (4 : Fin 8) ≠ 7)]
    simp only [map_add, map_mul, eval_X]
    rw [eval_split_congr h1 (hc b d), eval_split_congr h2 (hc b d),
      eval_split_congr h3 (hc b d), eval_split_congr h4 (hc b d)]
    simp only [Matrix.cons_val]
    ring
  rw [midDetBD, key, key, key, key, map_sub, map_mul, map_mul]
  ring

/-- The genericity polynomial `H = G · D₆' · upperDetAt R 4 U₂` gives, at each point where it is
nonzero, regularity and the two needed nonzero determinants. -/
private theorem mid_generic_point (hR : PolyMA R) (hv : R.vars = principalSupport 2)
    {z : Fin 11 → K}
    (hz : eval z (regPoly (evalP R) *
      rename (![0, 1, 2, 3, 5, 4, 6, 7] : Fin 8 → Fin 11)
        (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) * upperDetAt R 4 1) ≠ 0) :
    eval z (regPoly (evalP R)) ≠ 0 ∧ midDetCD R (z 2) (z 5) ≠ 0 ∧
      midDetBD R (z 8) (midRule R (z 3) (z 8) (z 10)) ≠ 0 := by
  have hQ := multiAffine_evalP hR
  have hvars : ∀ v ∈ R.vars, v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 7 := by
    intro v hv'
    rw [hv] at hv'
    simpa [principalSupport] using hv'
  rw [map_mul, map_mul] at hz
  have hr := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hd6 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hu := right_ne_zero_of_mul hz
  refine ⟨hr, ?_, ?_⟩
  · rw [eval_rename_of_eq (L := ![0, 0, z 2, 0, z 5, 0, 0, 0]) fun v hv' ↦ ?_] at hd6
    · rw [midDetCD_eq_splitDet hR]
      exact neg_ne_zero.mpr hd6
    · obtain ⟨h6, h7, hvR⟩ := mem_vars_splitDet hv'
      rcases hvars v hvR with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact absurd rfl h6
      · exact absurd rfl h7
  · have hreg := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z).mp hr)
    rw [eval_upperDetAt hR z 4 1 fun k ↦ hreg.1 _] at hu
    have hu' := right_ne_zero_of_mul hu
    rw [midDetBD_eq_splitDet hR]
    refine neg_ne_zero.mpr ?_
    have hcong : eval ((initialOfCoords z).upperFace (evalP R) 1)
          (splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4) =
        eval ![0, 0, z 8, 0, 0, 0, midRule R (z 3) (z 8) (z 10), 0]
          (splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4) :=
      evalP_congr_vars fun v hv' ↦ ?_
    · rwa [hcong] at hu'
    obtain ⟨h4, h7, hvR⟩ := mem_vars_splitDet hv'
    rcases hvars v hvR with rfl | rfl | rfl | rfl
    · simp [Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords]
    · exact absurd rfl h4
    · simp only [Initial.upperFace, Initial.faceUpper₂, (mid_lower hv.le _).2.2.2]
      simp [face, initialOfCoords]
    · exact absurd rfl h7

/-- **GenericAgree forces `(N_O)`** (middle stratum): over an infinite field, for `R`
irreducible and multi-affine with `R.vars = {2, 4, 6, 7}` and generic agreement, and under the
explicit hypothesis that the cleared upper determinant `upperDetAt R 4 1` (face `U₂`) is nonzero,
`(N_O)` holds for some `O`. Necessity only; the stratum is not classified. -/
theorem midFlatN_of_genericAgree [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = principalSupport 2) (hG : GenericAgree (evalP R))
    (hU : upperDetAt R 4 1 ≠ 0) : ∃ O : K, midFlatN R O := by
  classical
  have hQ := multiAffine_evalP hR
  have h7 := degreeOf_seven_of_genericAgree hR hG
  have h6 : (6 : Fin 8) ∈ R.vars := by rw [hv]; simp [principalSupport]
  have hc : Injective (![0, 1, 2, 3, 5, 4, 6, 7] : Fin 8 → Fin 11) := by decide
  set H := regPoly (evalP R) *
      rename (![0, 1, 2, 3, 5, 4, 6, 7] : Fin 8 → Fin 11)
        (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) * upperDetAt R 4 1 with hH_def
  have hH : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((genericAgree_iff hQ).mp hG).1
      (rename_ne_zero_of_injective hc (splitDet_ne_zero hirr hR h7 (by decide) h6))) hU
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hH
  -- two values of `x₂` off the zeros of `H` on the `x₂`-line
  have hS := eval_update_zeros_finite_gen hz₀ 2
  obtain ⟨p₁, hp₁⟩ := Infinite.exists_notMem_finset hS.toFinset
  obtain ⟨p₂, hp₂⟩ := Infinite.exists_notMem_finset (insert p₁ hS.toFinset)
  rw [Finset.mem_insert, not_or] at hp₂
  have hz₁ : eval (update z₀ 2 p₁) H ≠ 0 := by simpa using hp₁
  have hz₂ : eval (update z₀ 2 p₂) H ≠ 0 := by simpa using hp₂.2
  -- two values of `x₁₂` off the zeros of `H` on both `x₁₂`-lines
  have hT₁ := eval_update_zeros_finite_gen hz₁ 5
  have hT₂ := eval_update_zeros_finite_gen hz₂ 5
  obtain ⟨w₁, hw₁⟩ := Infinite.exists_notMem_finset (hT₁.toFinset ∪ hT₂.toFinset)
  obtain ⟨w₂, hw₂⟩ := Infinite.exists_notMem_finset (insert w₁ (hT₁.toFinset ∪ hT₂.toFinset))
  rw [Finset.mem_union, not_or] at hw₁
  rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at hw₂
  have g11 : eval (update (update z₀ 2 p₁) 5 w₁) H ≠ 0 := by simpa using hw₁.1
  have g12 : eval (update (update z₀ 2 p₁) 5 w₂) H ≠ 0 := by simpa using hw₂.2.1
  have g21 : eval (update (update z₀ 2 p₂) 5 w₁) H ≠ 0 := by simpa using hw₁.2
  have g22 : eval (update (update z₀ 2 p₂) 5 w₂) H ≠ 0 := by simpa using hw₂.2.2
  set e := z₀ 8
  set O := midRule R (z₀ 3) (z₀ 8) (z₀ 10)
  have hco : ∀ p w : K, (update (update z₀ 2 p) 5 w) 2 = p ∧ (update (update z₀ 2 p) 5 w) 5 = w ∧
      (update (update z₀ 2 p) 5 w) 3 = z₀ 3 ∧ (update (update z₀ 2 p) 5 w) 8 = z₀ 8 ∧
      (update (update z₀ 2 p) 5 w) 10 = z₀ 10 := fun p w ↦ by
    simp [update]
  -- membership in the pencil at each grid point, as an evaluation identity
  have hpt : ∀ p w : K, eval (update (update z₀ 2 p) 5 w) H ≠ 0 → ∀ c d : K,
      midDetBD R e O * midQ R p w c d =
        midQ R c d O 0 * (midQ R e 1 O 1 * midQ R p w e 0 - midQ R e 0 O 1 * midQ R p w e 1) +
          midQ R c d O 1 *
            (-(midQ R e 1 O 0) * midQ R p w e 0 + midQ R e 0 O 0 * midQ R p w e 1) := by
    intro p w hpw
    obtain ⟨hr, hcd, hbd⟩ := mid_generic_point hR hv hpw
    obtain ⟨c2, c5, c3, c8, c10⟩ := hco p w
    rw [c2, c5] at hcd
    rw [c3, c8, c10] at hbd
    obtain ⟨l, hl⟩ := mid_pencil_line hR hv.le hG hr hcd
    rw [c2, c5, c3, c8, c10] at hl
    generalize midRule R (z₀ 8) (midRule R p w (z₀ 8)) O = Ψ at hl
    have hl0 := mid_lambda_ne_zero hR hl hbd
    intro c d
    refine span_eval_identity (fun c d ↦ midQ R p w c d) (fun x y ↦ midQ R x y O 0)
      (fun x y ↦ midQ R x y O 1) e (l⁻¹ * (1 - Ψ)) (l⁻¹ * Ψ) (fun c d ↦ ?_) c d
    have h1 := hl c d
    rw [midQ_affine₄ hR c d O Ψ] at h1
    field_simp
    linear_combination -h1
  obtain ⟨hr₀, -, hΔ⟩ := mid_generic_point hR hv g11
  obtain ⟨-, -, c3, c8, c10⟩ := hco p₁ w₁
  rw [c3, c8, c10] at hΔ
  refine ⟨O, midFlatN_of_midFlatNe ⟨hΔ, fun a b c d ↦ ?_⟩⟩
  -- interpolation over the grid
  set Df : K → K → K := fun p w ↦ midDetBD R e O * midQ R p w c d -
    (midQ R c d O 0 * (midQ R e 1 O 1 * midQ R p w e 0 - midQ R e 0 O 1 * midQ R p w e 1) +
      midQ R c d O 1 *
        (-(midQ R e 1 O 0) * midQ R p w e 0 + midQ R e 0 O 0 * midQ R p w e 1)) with hDf
  have hz : ∀ p w, eval (update (update z₀ 2 p) 5 w) H ≠ 0 → Df p w = 0 := fun p w h ↦ by
    rw [hDf]
    exact sub_eq_zero.mpr (hpt p w h c d)
  have hgrid := eq_zero_of_biaffine_grid Df
    (fun p w ↦ by
      simp only [hDf]
      rw [midQ_affine₁ hR p w c d, midQ_affine₁ hR p w e 0, midQ_affine₁ hR p w e 1]
      ring)
    (fun p w ↦ by
      simp only [hDf]
      rw [midQ_affine₂ hR p w c d, midQ_affine₂ hR p w e 0, midQ_affine₂ hR p w e 1]
      ring)
    (Ne.symm hp₂.1) (Ne.symm hw₂.1) (hz _ _ g11) (hz _ _ g12) (hz _ _ g21) (hz _ _ g22) a b
  rw [hDf] at hgrid
  exact sub_eq_zero.mp hgrid

/-- **GenericAgree forces `(M_L)`**, by the reversal: under the hypotheses of
`midFlatN_of_genericAgree` for `R` except the determinant hypothesis, which is required of the
reversal `rename (Symmetry.gen 2) R`, `(M_L)` holds for some `L`. -/
theorem midFlatM_of_genericAgree [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = principalSupport 2) (hG : GenericAgree (evalP R))
    (hU : upperDetAt (rename (Symmetry.gen 2) R) 4 1 ≠ 0) : ∃ L : K, midFlatM R L := by
  have hv' : (rename (Symmetry.gen 2) R).vars = principalSupport 2 := by
    ext j
    rw [mem_vars_rename_gen_two_iff, hv]
    fin_cases j <;> simp [principalSupport, Symmetry.gen, Symmetry.genFun]
  obtain ⟨L, hL⟩ := midFlatN_of_genericAgree (irreducible_rename_gen_two hirr)
    (polyMA_rename_gen_two hR) hv' (genericAgree_rename_gen_two hG) hU
  exact ⟨L, (midFlatM_iff_midFlatN_rename R L).mpr hL⟩

end Necessity

end IntegrableSystems.CubeType
