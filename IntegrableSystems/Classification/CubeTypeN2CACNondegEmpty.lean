module

public import IntegrableSystems.Classification.BollTetraAssembly
public import IntegrableSystems.Classification.BollLemma36
public import IntegrableSystems.Classification.BollCornerDet
public import IntegrableSystems.Classification.BollBiquadratics
public import IntegrableSystems.Classification.CubeTypeCertificates

/-!
# The all-four-NondegIn branch is empty

Blueprint chapter `Classification_CubeTypeN2CACNondegEmpty`.

* `rankOne_pencil_two_three`: a pencil of `2 × 3` matrices of rank at most one has a common
  left or a common right factor.
* `not_nondegIn_swapDet_of_diag_rankOne` (infinite `K`): if `q(a,s,s,0) D(a,t,t) =
  q(a,t,t,0) D(a,s,s)` for a multi-affine `q`, then `swapDetP q = R · V` with `R` free of `X₃`
  and `V` affine in `X₀`, so `¬ NondegIn (swapDetP q) 0 3`.
* `diag_rankOne_of_even_relation` (infinite `K`): an irreducible multi-affine `q` with all four
  variables and a nonzero multi-affine `W` with `clrTetraEven W = 0` has rank one on the
  diagonal.
* `not_single_consistent_of_four_nondegIn` (infinite `K`): no consistent single `q` satisfies
  the four `NondegIn` conditions of Boll's Lemma 3.6.

Scope: representative-level emptiness of the all-four branch for consistent single `q` over an
infinite field (`NondegIn` is not a Möbius invariant); not an N2, O2 or CAC classification and
not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — rank-one pencils -/

private theorem ne_prop_of_minors {ι : Type*} (x y : ι → K)
    (h : ∀ j k, x j * y k = x k * y j) (hx : ∃ j, x j ≠ 0) :
    ∃ μ : K, ∀ k, y k = μ * x k := by
  obtain ⟨j0, hj0⟩ := hx
  refine ⟨y j0 / x j0, fun k => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hj0]
  linear_combination h j0 k

private theorem ne_rankOne_two_three (M : Fin 2 → Fin 3 → K)
    (hM : ∀ j k, M 0 j * M 1 k = M 0 k * M 1 j) :
    ∃ u : Fin 2 → K, ∃ w : Fin 3 → K, ∀ i j, M i j = u i * w j := by
  by_cases h0 : ∀ j, M 0 j = 0
  · refine ⟨![0, 1], M 1, fun i j => ?_⟩
    fin_cases i <;> simp [h0]
  · push Not at h0
    obtain ⟨μ, hμ⟩ := ne_prop_of_minors (M 0) (M 1) hM h0
    refine ⟨![1, μ], M 0, fun i j => ?_⟩
    fin_cases i
    · simp
    · simp [hμ]

/-- A pencil of `2 × 3` matrices whose members all have rank at most one has a common left or
a common right factor (project-local: diagonal rank-one factorisation). -/
theorem rankOne_pencil_two_three (A B : Fin 2 → Fin 3 → K)
    (hA : ∀ j k, A 0 j * A 1 k = A 0 k * A 1 j)
    (hB : ∀ j k, B 0 j * B 1 k = B 0 k * B 1 j)
    (hAB : ∀ j k, A 0 j * B 1 k + B 0 j * A 1 k = A 0 k * B 1 j + B 0 k * A 1 j) :
    (∃ u : Fin 2 → K, ∃ v w : Fin 3 → K, (∀ i j, A i j = u i * v j) ∧ (∀ i j, B i j = u i * w j)) ∨
    (∃ u v : Fin 2 → K, ∃ w : Fin 3 → K, (∀ i j, A i j = u i * w j) ∧ (∀ i j, B i j = v i * w j)) := by
  obtain ⟨u, v, hAuv⟩ := ne_rankOne_two_three A hA
  obtain ⟨u', v', hBuv⟩ := ne_rankOne_two_three B hB
  have hmix : ∀ j k, (u 0 * u' 1 - u 1 * u' 0) * (v j * v' k - v k * v' j) = 0 := by
    intro j k
    have := hAB j k
    simp only [hAuv, hBuv] at this
    linear_combination this
  by_cases hD : u 0 * u' 1 - u 1 * u' 0 = 0
  · by_cases hu : ∀ i, u i = 0
    · exact Or.inl ⟨u', 0, v', fun i j => by simp [hAuv, hu], hBuv⟩
    · push Not at hu
      have huu : ∀ i j, u i * u' j = u j * u' i := by
        intro i j
        fin_cases i <;> fin_cases j
        · rfl
        · simp; linear_combination hD
        · simp; linear_combination -hD
        · rfl
      obtain ⟨μ, hμ⟩ := ne_prop_of_minors u u' huu hu
      exact Or.inl ⟨u, v, fun j => μ * v' j, hAuv, fun i j => by rw [hBuv, hμ]; ring⟩
  · have hv : ∀ j k, v j * v' k = v k * v' j := fun j k => by
      rcases mul_eq_zero.1 (hmix j k) with h | h
      · exact absurd h hD
      · linear_combination h
    by_cases hv0 : ∀ j, v j = 0
    · exact Or.inr ⟨0, u', v', fun i j => by simp [hAuv, hv0], hBuv⟩
    · push Not at hv0
      obtain ⟨μ, hμ⟩ := ne_prop_of_minors v v' hv hv0
      exact Or.inr ⟨u, fun i => μ * u' i, v, hAuv, fun i j => by rw [hBuv, hμ]; ring⟩

/-! ## Project-local Mathlib supplement — coefficients of multi-affine `q` -/

private theorem ne_quad_zero [Infinite K] {p₀ p₁ p₂ : K}
    (h : ∀ x : K, p₀ + p₁ * x + p₂ * x ^ 2 = 0) : p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have hx0 : x ≠ 0 := fun h' => hx (by simp [h'])
  have hx1 : x - 1 ≠ 0 := fun h' => hx (by simp [sub_eq_zero.1 h'])
  have h0 := h 0
  have h1 := h 1
  have h2 := h x
  have e0 : p₀ = 0 := by linear_combination h0
  have e2 : p₂ * (x * (x - 1)) = 0 := by linear_combination h2 - x * h1 + (x - 1) * h0
  have e2' : p₂ = 0 := by
    rcases mul_eq_zero.1 e2 with h' | h'
    · exact h'
    · exact absurd h' (mul_ne_zero hx0 hx1)
  exact ⟨e0, by linear_combination h1 - h0 - e2', e2'⟩

/-- The bilinear-in-`(b, c)`, affine-in-`a` form with coefficient table `r m p`
(`m` = monomial `1, b, c, bc`, `p` = power of `a`). -/
private def neT (r : Fin 4 → Fin 2 → K) (a b c : K) : K :=
  (r 0 0 + a * r 0 1) + (r 1 0 + a * r 1 1) * b + (r 2 0 + a * r 2 1) * c +
    (r 3 0 + a * r 3 1) * b * c

/-- The coefficient table of a tri-affine function. -/
private def neRow (g : K → K → K → K) : Fin 4 → Fin 2 → K :=
  ![![g 0 0 0, g 1 0 0 - g 0 0 0],
    ![g 0 1 0 - g 0 0 0, g 1 1 0 - g 1 0 0 - (g 0 1 0 - g 0 0 0)],
    ![g 0 0 1 - g 0 0 0, g 1 0 1 - g 1 0 0 - (g 0 0 1 - g 0 0 0)],
    ![g 0 1 1 - g 0 1 0 - g 0 0 1 + g 0 0 0,
      g 1 1 1 - g 1 1 0 - g 1 0 1 + g 1 0 0 - (g 0 1 1 - g 0 1 0 - g 0 0 1 + g 0 0 0)]]

private theorem ne_triaffine {g : K → K → K → K}
    (h0 : ∀ a b c, g a b c = g 0 b c + a * (g 1 b c - g 0 b c))
    (h1 : ∀ a b c, g a b c = g a 0 c + b * (g a 1 c - g a 0 c))
    (h2 : ∀ a b c, g a b c = g a b 0 + c * (g a b 1 - g a b 0)) (a b c : K) :
    g a b c = neT (neRow g) a b c := by
  rw [h0 a b c, h1 0 b c, h1 1 b c, h2 0 0 c, h2 0 1 c, h2 1 0 c, h2 1 1 c]
  simp only [neT, neRow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem ne_slot_interp {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (v : K → Fin 4 → K) (hv : ∀ y, v y = Function.update (v 0) i y) (y : K) :
    eval (v y) q = eval (v 0) q + y * (eval (v 1) q - eval (v 0) q) := by
  have h := eval_update_affine hq i (v 0) y
  rw [slotSlope, ← hv y, ← hv 1, ← hv 0] at h
  rw [h]
  ring

/-- A multi-affine `q` is `N(a,b,c) + d D(a,b,c)` with `N, D` given by coefficient tables. -/
private theorem ne_expand {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∃ r : Fin 2 → Fin 4 → Fin 2 → K, ∀ a b c d : K,
      eval ![a, b, c, d] q = neT (r 0) a b c + d * neT (r 1) a b c := by
  have e3 : ∀ a b c d : K, eval ![a, b, c, d] q =
      eval ![a, b, c, 0] q + d * (eval ![a, b, c, 1] q - eval ![a, b, c, 0] q) := fun a b c d ↦
    ne_slot_interp hq 3 (fun y ↦ ![a, b, c, y]) (fun y ↦ by funext j; fin_cases j <;> rfl) d
  have e0 : ∀ a b c d : K, eval ![a, b, c, d] q =
      eval ![0, b, c, d] q + a * (eval ![1, b, c, d] q - eval ![0, b, c, d] q) := fun a b c d ↦
    ne_slot_interp hq 0 (fun y ↦ ![y, b, c, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) a
  have e1 : ∀ a b c d : K, eval ![a, b, c, d] q =
      eval ![a, 0, c, d] q + b * (eval ![a, 1, c, d] q - eval ![a, 0, c, d] q) := fun a b c d ↦
    ne_slot_interp hq 1 (fun y ↦ ![a, y, c, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) b
  have e2 : ∀ a b c d : K, eval ![a, b, c, d] q =
      eval ![a, b, 0, d] q + c * (eval ![a, b, 1, d] q - eval ![a, b, 0, d] q) := fun a b c d ↦
    ne_slot_interp hq 2 (fun y ↦ ![a, b, y, d]) (fun y ↦ by funext j; fin_cases j <;> rfl) c
  refine ⟨![neRow fun a b c ↦ eval ![a, b, c, 0] q,
    neRow fun a b c ↦ eval ![a, b, c, 1] q - eval ![a, b, c, 0] q], fun a b c d ↦ ?_⟩
  have hN := ne_triaffine (g := fun a b c ↦ eval ![a, b, c, 0] q)
    (fun a b c ↦ e0 a b c 0) (fun a b c ↦ e1 a b c 0) (fun a b c ↦ e2 a b c 0) a b c
  have hD := ne_triaffine (g := fun a b c ↦ eval ![a, b, c, 1] q - eval ![a, b, c, 0] q)
    (fun a b c ↦ by rw [e0 a b c 1, e0 a b c 0]; ring)
    (fun a b c ↦ by rw [e1 a b c 1, e1 a b c 0]; ring)
    (fun a b c ↦ by rw [e2 a b c 1, e2 a b c 0]; ring) a b c
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e3 a b c d, ← hN, ← hD]

/-! ## Project-local Mathlib supplement — diagonal rank one -/

private theorem ne_minors_of_diag [Infinite K] (x y : Fin 3 → K)
    (h : ∀ s t : K, (x 0 + x 1 * s + x 2 * s ^ 2) * (y 0 + y 1 * t + y 2 * t ^ 2) =
      (x 0 + x 1 * t + x 2 * t ^ 2) * (y 0 + y 1 * s + y 2 * s ^ 2)) :
    ∀ j k, x j * y k = x k * y j := by
  obtain ⟨-, h01, h02⟩ := ne_quad_zero (p₀ := 0) (p₁ := x 0 * y 1 - x 1 * y 0)
    (p₂ := x 0 * y 2 - x 2 * y 0) (fun t ↦ by linear_combination h 0 t)
  obtain ⟨-, h12, -⟩ := ne_quad_zero (p₀ := 0) (p₁ := -(x 1 * y 2 - x 2 * y 1))
    (p₂ := x 1 * y 2 - x 2 * y 1)
    (fun t ↦ by linear_combination h 1 t - (t - 1) * h01 - (t ^ 2 - 1) * h02)
  intro j k
  fin_cases j <;> fin_cases k <;> simp
  · linear_combination h01
  · linear_combination h02
  · linear_combination -h01
  · linear_combination -h12
  · linear_combination -h02
  · linear_combination h12

private theorem ne_pencil_of_family [Infinite K] (A B : Fin 2 → Fin 3 → K)
    (h : ∀ a : K, ∀ j k, (A 0 j + a * B 0 j) * (A 1 k + a * B 1 k) =
      (A 0 k + a * B 0 k) * (A 1 j + a * B 1 j)) :
    ∃ f f' : Fin 2 → K, ∃ g g' : Fin 3 → K, ∀ a : K, ∀ i j,
      A i j + a * B i j = (f i + a * f' i) * (g j + a * g' j) := by
  have hc : ∀ j k, (A 0 j * A 1 k - A 0 k * A 1 j = 0) ∧
      (A 0 j * B 1 k + B 0 j * A 1 k - (A 0 k * B 1 j + B 0 k * A 1 j) = 0) ∧
      (B 0 j * B 1 k - B 0 k * B 1 j = 0) := fun j k ↦
    ne_quad_zero (fun a ↦ by linear_combination h a j k)
  rcases rankOne_pencil_two_three A B (fun j k ↦ by linear_combination (hc j k).1)
      (fun j k ↦ by linear_combination (hc j k).2.2)
      (fun j k ↦ by linear_combination (hc j k).2.1) with
    ⟨u, v, w, hA, hB⟩ | ⟨u, v, w, hA, hB⟩
  · exact ⟨u, 0, v, w, fun a i j ↦ by rw [hA, hB]; simp; ring⟩
  · exact ⟨u, v, w, 0, fun a i j ↦ by rw [hA, hB]; simp; ring⟩

/-- The swap determinant of `N + d D` when the diagonal rows factor through `F_i`. -/
private theorem ne_swap_identity (E0 E1 B0 B1 C0 C1 A0 A1 F0 F1 ρ σ τ t : K)
    (hE0 : E0 = F0 * τ) (hE1 : E1 = F1 * τ) (hB0 : B0 + C0 = F0 * σ) (hB1 : B1 + C1 = F1 * σ)
    (hA0 : A0 = F0 * ρ) (hA1 : A1 = F1 * ρ) :
    (E0 + B0 + (C0 + A0) * t) * (E0 + C0 * t + (E1 + C1 * t)) -
        (E0 + C0 * t) * (E0 + B0 + (C0 + A0) * t + (E1 + B1 + (C1 + A1) * t)) =
      (F0 * C1 - F1 * C0) * (ρ * t ^ 2 + σ * t + τ) := by
  have hB0' : B0 = F0 * σ - C0 := by linear_combination hB0
  have hB1' : B1 = F1 * σ - C1 := by linear_combination hB1
  subst hE0 hE1 hA0 hA1 hB0' hB1'
  ring

/-- `C x + C y X₀` in five variables. -/
private def neAff (x y : K) : MvPolynomial (Fin 5) K := C x + C y * X 0

private theorem ne_degreeOf_neAff_three (x y : K) : (neAff x y).degreeOf 3 = 0 := by
  have h1 := degreeOf_add_le (3 : Fin 5) (C x) (C y * X 0)
  have h2 := degreeOf_C_mul_le (X 0 : MvPolynomial (Fin 5) K) 3 y
  rw [degreeOf_C, degreeOf_X_of_ne (by decide)] at *
  unfold neAff
  omega

private theorem ne_degreeOf_neAff_zero (x y : K) : (neAff x y).degreeOf 0 ≤ 1 := by
  have h1 := degreeOf_add_le (0 : Fin 5) (C x) (C y * X 0)
  have h2 := degreeOf_C_mul_le (X 0 : MvPolynomial (Fin 5) K) 0 y
  rw [degreeOf_C, degreeOf_X_self] at *
  unfold neAff
  omega

private theorem ne_eval_neAff (x y : K) (z : Fin 5 → K) : eval z (neAff x y) = x + y * z 0 := by
  simp [neAff]

/-- Diagonal rank one factors `swapDetP q` as `R · V` with `R` free of `X₃` and `V` affine in
`X₀`. -/
private theorem ne_swapDetP_factor [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1)
    (hd : ∀ a s t : K, eval ![a, s, s, 0] q * q4Slope q a t t =
      eval ![a, t, t, 0] q * q4Slope q a s s) :
    ∃ R V : MvPolynomial (Fin 5) K, swapDetP q = R * V ∧ R.degreeOf 3 = 0 ∧
      V.degreeOf 0 ≤ 1 := by
  obtain ⟨r, hr⟩ := ne_expand hq
  have hdiag : ∀ a s t : K, neT (r 0) a s s * neT (r 1) a t t =
      neT (r 0) a t t * neT (r 1) a s s := by
    intro a s t
    have h := hd a s t
    simp only [q4Slope, hr] at h
    linear_combination h
  obtain ⟨f, f', g, g', hfg⟩ := ne_pencil_of_family
    (fun i ↦ ![r i 0 0, r i 1 0 + r i 2 0, r i 3 0])
    (fun i ↦ ![r i 0 1, r i 1 1 + r i 2 1, r i 3 1]) (fun a ↦ ne_minors_of_diag _ _
      (fun s t ↦ by
        have := hdiag a s t
        simp only [neT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at this ⊢
        linear_combination this))
  have hf : ∀ a : K, ∀ i : Fin 2,
      r i 0 0 + a * r i 0 1 = (f i + a * f' i) * (g 0 + a * g' 0) ∧
      (r i 1 0 + a * r i 1 1) + (r i 2 0 + a * r i 2 1) = (f i + a * f' i) * (g 1 + a * g' 1) ∧
      r i 3 0 + a * r i 3 1 = (f i + a * f' i) * (g 2 + a * g' 2) := by
    intro a i
    have h0 := hfg a i 0
    have h1 := hfg a i 1
    have h2 := hfg a i 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    exact ⟨h0, by linear_combination h1, h2⟩
  refine ⟨neAff (f 0) (f' 0) * neAff (r 1 2 0) (r 1 2 1) +
      C (-1) * (neAff (f 1) (f' 1) * neAff (r 0 2 0) (r 0 2 1)),
    neAff (g 2) (g' 2) * X 3 ^ 2 + neAff (g 1) (g' 1) * X 3 + neAff (g 0) (g' 0), ?_, ?_, ?_⟩
  · apply MvPolynomial.funext
    intro z
    rw [eval_swapDetP]
    simp only [map_add, map_mul, map_pow, eval_X, eval_C, ne_eval_neAff, q4SwapDet, hr]
    have key := ne_swap_identity (r 0 0 0 + z 0 * r 0 0 1) (r 1 0 0 + z 0 * r 1 0 1)
      (r 0 1 0 + z 0 * r 0 1 1) (r 1 1 0 + z 0 * r 1 1 1) (r 0 2 0 + z 0 * r 0 2 1)
      (r 1 2 0 + z 0 * r 1 2 1) (r 0 3 0 + z 0 * r 0 3 1) (r 1 3 0 + z 0 * r 1 3 1)
      (f 0 + z 0 * f' 0) (f 1 + z 0 * f' 1) (g 2 + z 0 * g' 2) (g 1 + z 0 * g' 1)
      (g 0 + z 0 * g' 0) (z 3) (hf (z 0) 0).1 (hf (z 0) 1).1 (hf (z 0) 0).2.1 (hf (z 0) 1).2.1
      (hf (z 0) 0).2.2 (hf (z 0) 1).2.2
    simp only [neT]
    linear_combination key
  · have h1 := degreeOf_add_le (3 : Fin 5) (neAff (f 0) (f' 0) * neAff (r 1 2 0) (r 1 2 1))
      (C (-1) * (neAff (f 1) (f' 1) * neAff (r 0 2 0) (r 0 2 1)))
    have h2 := degreeOf_mul_le (3 : Fin 5) (neAff (f 0) (f' 0)) (neAff (r 1 2 0) (r 1 2 1))
    have h3 := degreeOf_C_mul_le (neAff (f 1) (f' 1) * neAff (r 0 2 0) (r 0 2 1)) 3 (-1)
    have h4 := degreeOf_mul_le (3 : Fin 5) (neAff (f 1) (f' 1)) (neAff (r 0 2 0) (r 0 2 1))
    simp only [ne_degreeOf_neAff_three] at h2 h4
    omega
  · have h1 := degreeOf_add_le (0 : Fin 5) (neAff (g 2) (g' 2) * X 3 ^ 2 + neAff (g 1) (g' 1) * X 3)
      (neAff (g 0) (g' 0))
    have h2 := degreeOf_add_le (0 : Fin 5) (neAff (g 2) (g' 2) * X 3 ^ 2) (neAff (g 1) (g' 1) * X 3)
    have h3 := degreeOf_mul_le (0 : Fin 5) (neAff (g 2) (g' 2)) (X 3 ^ 2)
    have h4 := degreeOf_mul_le (0 : Fin 5) (neAff (g 1) (g' 1)) (X 3)
    rw [degreeOf_X_pow_of_ne _ (by decide)] at h3
    rw [degreeOf_X_of_ne (by decide)] at h4
    have := ne_degreeOf_neAff_zero (g 0) (g' 0)
    have := ne_degreeOf_neAff_zero (g 1) (g' 1)
    have := ne_degreeOf_neAff_zero (g 2) (g' 2)
    omega

/-- **Theorem (B).** Rank one on the diagonal excludes `NondegIn (swapDetP q) 0 3`
(project-local: emptiness of the all-four-NondegIn branch). -/
theorem not_nondegIn_swapDet_of_diag_rankOne [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1)
    (hd : ∀ a s t : K, eval ![a, s, s, 0] q * q4Slope q a t t =
      eval ![a, t, t, 0] q * q4Slope q a s s) :
    ¬ NondegIn (swapDetP q) 0 3 := by
  rintro ⟨h2, hnf⟩
  obtain ⟨R, V, hRV, hR3, hV0⟩ := ne_swapDetP_factor hq hd
  obtain ⟨c, -, hc⟩ := (isUnit_iff_eq_C_of_isReduced (P := R)).1 (hnf R ⟨V, hRV⟩ hR3)
  have h := degreeOf_mul_le 0 R V
  rw [← hRV, h2, hc, degreeOf_C] at h
  omega

/-! ## Project-local Mathlib supplement — the cleared even relation at every point -/

private theorem ne_eval_aeval (x : Fin 4 → K) (v : Fin 4 → MvPolynomial (Fin 4) K)
    (q : MvPolynomial (Fin 4) K) : eval x (aeval v q) = eval (fun i ↦ eval x (v i)) q := by
  rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact aeval_bind₁ _ _ _

private theorem ne_eval_corner (p : Fin 4 → K) (W : MvPolynomial (Fin 4) K) (a b c : K) :
    eval p (aeval ![X 0, MvPolynomial.C a, MvPolynomial.C b, MvPolynomial.C c] W) =
      eval ![p 0, a, b, c] W := by
  rw [ne_eval_aeval]
  congr 2
  funext j
  fin_cases j <;> simp

/-- The homogenised bilinear form `ρ₀ v₁ v₂ + ρ₁ u₁ v₂ + ρ₂ v₁ u₂ + ρ₃ u₁ u₂`
(coefficients affine in `a`). -/
private def neH (ρ : Fin 4 → Fin 2 → K) (a u₁ v₁ u₂ v₂ : K) : K :=
  (ρ 0 0 + a * ρ 0 1) * v₁ * v₂ + (ρ 1 0 + a * ρ 1 1) * u₁ * v₂ +
    (ρ 2 0 + a * ρ 2 1) * v₁ * u₂ + (ρ 3 0 + a * ρ 3 1) * u₁ * u₂

/-- The even residual of `single q` at any point, in terms of the coefficient table of `W`. -/
private theorem ne_eval_even {q W : MvPolynomial (Fin 4) K} {ρ : Fin 2 → Fin 4 → Fin 2 → K}
    (hρ : ∀ a b c d : K, eval ![a, b, c, d] W = neT (ρ 0) a b c + d * neT (ρ 1) a b c)
    (p : Fin 4 → K) :
    eval p ((BollSystem.single q).clrTetraEven W) =
      q4Slope q (p 0) (p 2) (p 3) *
          neH (ρ 0) (p 0) (-eval ![p 0, p 1, p 2, 0] q) (q4Slope q (p 0) (p 1) (p 2))
            (-eval ![p 0, p 1, p 3, 0] q) (q4Slope q (p 0) (p 1) (p 3)) +
        -eval ![p 0, p 2, p 3, 0] q *
          neH (ρ 1) (p 0) (-eval ![p 0, p 1, p 2, 0] q) (q4Slope q (p 0) (p 1) (p 2))
            (-eval ![p 0, p 1, p 3, 0] q) (q4Slope q (p 0) (p 1) (p 3)) := by
  have c0 : (0 : MvPolynomial (Fin 4) K) = MvPolynomial.C 0 := (map_zero MvPolynomial.C).symm
  have c1 : (1 : MvPolynomial (Fin 4) K) = MvPolynomial.C 1 := (map_one MvPolynomial.C).symm
  simp only [BollSystem.clrTetraEven, map_add, map_mul, map_sub]
  rw [c0, c1, ne_eval_corner, ne_eval_corner, ne_eval_corner, ne_eval_corner, ne_eval_corner,
    ne_eval_corner, ne_eval_corner, ne_eval_corner]
  simp only [eval_cacN, eval_cacD, q4B, hρ, BollSystem.single, neT, neH]
  ring

/-! ## Project-local Mathlib supplement — scalar vanishing lemmas -/

private theorem ne_quad_zero_off [Infinite K] {u v p₀ p₁ p₂ : K} (huv : u ≠ 0 ∨ v ≠ 0)
    (h : ∀ x : K, u + v * x ≠ 0 → p₀ + p₁ * x + p₂ * x ^ 2 = 0) :
    p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 := by
  classical
  have hgood : ∀ w : K, w ∉ ({-u / v} : Finset K) → u + v * w ≠ 0 := by
    intro w hw h0
    by_cases hv : v = 0
    · rw [hv, zero_mul, add_zero] at h0
      exact huv.elim (fun h' ↦ h' h0) (fun h' ↦ h' hv)
    · apply hw
      rw [Finset.mem_singleton, eq_div_iff hv]
      linear_combination h0
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({-u / v} : Finset K)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x ({-u / v} : Finset K))
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert y (insert x ({-u / v} : Finset K)))
  simp only [Finset.mem_insert, not_or] at hy hz
  have ex := h x (hgood x hx)
  have ey := h y (hgood y hy.2)
  have ez := h z (hgood z hz.2.2)
  have e1 : (x - y) * (p₁ + p₂ * (x + y)) = 0 := by linear_combination ex - ey
  have e2 : (x - z) * (p₁ + p₂ * (x + z)) = 0 := by linear_combination ex - ez
  have e1' := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 fun h' ↦ hy.1 h'.symm)
  have e2' := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 fun h' ↦ hz.2.1 h'.symm)
  have e3 : p₂ * (y - z) = 0 := by linear_combination e1' - e2'
  have hp₂ := (mul_eq_zero.1 e3).resolve_right (sub_ne_zero.2 fun h' ↦ hz.1 h'.symm)
  have hp₁ : p₁ = 0 := by linear_combination e1' - (x + y) * hp₂
  exact ⟨by linear_combination ex - x * hp₁ - x ^ 2 * hp₂, hp₁, hp₂⟩

private theorem ne_form_zero [Infinite K] {c₀ c₁ c₂ u₀ u₁ v₀ v₁ : K}
    (hΔ : u₀ * v₁ - u₁ * v₀ ≠ 0)
    (h : ∀ e : K, c₀ * (v₀ + v₁ * e) ^ 2 + c₁ * (u₀ + u₁ * e) * (v₀ + v₁ * e) +
      c₂ * (u₀ + u₁ * e) ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨k₀, k₁, k₂⟩ := ne_quad_zero (p₀ := c₀ * v₀ ^ 2 + c₁ * u₀ * v₀ + c₂ * u₀ ^ 2)
    (p₁ := 2 * c₀ * v₀ * v₁ + c₁ * (u₀ * v₁ + u₁ * v₀) + 2 * c₂ * u₀ * u₁)
    (p₂ := c₀ * v₁ ^ 2 + c₁ * u₁ * v₁ + c₂ * u₁ ^ 2) (fun e ↦ by linear_combination h e)
  have hΔ2 := pow_ne_zero 2 hΔ
  have h0 : c₀ * (u₀ * v₁ - u₁ * v₀) ^ 2 = 0 := by
    linear_combination u₁ ^ 2 * k₀ - u₀ * u₁ * k₁ + u₀ ^ 2 * k₂
  have h2 : c₂ * (u₀ * v₁ - u₁ * v₀) ^ 2 = 0 := by
    linear_combination v₁ ^ 2 * k₀ - v₀ * v₁ * k₁ + v₀ ^ 2 * k₂
  have h012 : (c₀ + c₁ + c₂) * (u₀ * v₁ - u₁ * v₀) ^ 2 = 0 := by
    linear_combination (u₁ - v₁) ^ 2 * k₀ + (u₁ - v₁) * (v₀ - u₀) * k₁ + (v₀ - u₀) ^ 2 * k₂
  have hc₀ := (mul_eq_zero.1 h0).resolve_right hΔ2
  have hc₂ := (mul_eq_zero.1 h2).resolve_right hΔ2
  have hs := (mul_eq_zero.1 h012).resolve_right hΔ2
  exact ⟨hc₀, by linear_combination hs - hc₀ - hc₂, hc₂⟩

/-! ## Project-local Mathlib supplement — the even relation on the diagonal -/

/-- Constant parts of the coefficients `α_i` of `W(a, Y, Z, Z) = Σ_i (α_i + β_i Y) Z^i`. -/
private def neAx (ρ : Fin 2 → Fin 4 → Fin 2 → K) : Fin 3 → K :=
  ![ρ 0 0 0, ρ 0 2 0 + ρ 1 0 0, ρ 1 2 0]

/-- `a`-slopes of the coefficients `α_i`. -/
private def neAy (ρ : Fin 2 → Fin 4 → Fin 2 → K) : Fin 3 → K :=
  ![ρ 0 0 1, ρ 0 2 1 + ρ 1 0 1, ρ 1 2 1]

/-- Constant parts of the coefficients `β_i`. -/
private def neBx (ρ : Fin 2 → Fin 4 → Fin 2 → K) : Fin 3 → K :=
  ![ρ 0 1 0, ρ 0 3 0 + ρ 1 1 0, ρ 1 3 0]

/-- `a`-slopes of the coefficients `β_i`. -/
private def neBy (ρ : Fin 2 → Fin 4 → Fin 2 → K) : Fin 3 → K :=
  ![ρ 0 1 1, ρ 0 3 1 + ρ 1 1 1, ρ 1 3 1]

/-- Step α: where the edge biquadratic is nonzero, `α_i δ = β_i n` on the diagonal. -/
private theorem ne_stepA [Infinite K] {q W : MvPolynomial (Fin 4) K}
    {r ρ : Fin 2 → Fin 4 → Fin 2 → K}
    (hr : ∀ a b c d : K, eval ![a, b, c, d] q = neT (r 0) a b c + d * neT (r 1) a b c)
    (hρ : ∀ a b c d : K, eval ![a, b, c, d] W = neT (ρ 0) a b c + d * neT (ρ 1) a b c)
    (hE : (BollSystem.single q).clrTetraEven W = 0) {a t : K} (hΔ : q4Biquad01 q a t ≠ 0)
    (i : Fin 3) :
    (neAx ρ i + a * neAy ρ i) * neT (r 1) a t t - (neBx ρ i + a * neBy ρ i) * neT (r 0) a t t =
      0 := by
  have hH : ∀ e : K, q4Slope q a t e *
          neH (ρ 0) a (-eval ![a, t, t, 0] q) (q4Slope q a t t) (-eval ![a, t, e, 0] q)
            (q4Slope q a t e) +
        -eval ![a, t, e, 0] q *
          neH (ρ 1) a (-eval ![a, t, t, 0] q) (q4Slope q a t t) (-eval ![a, t, e, 0] q)
            (q4Slope q a t e) = 0 := by
    intro e
    have h := ne_eval_even (q := q) hρ ![a, t, t, e]
    rw [hE, map_zero] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
    exact h.symm
  have hΔ' : -neT (r 0) a t 0 * (neT (r 1) a t 1 - neT (r 1) a t 0) -
      -(neT (r 0) a t 1 - neT (r 0) a t 0) * neT (r 1) a t 0 = q4Biquad01 q a t := by
    simp only [q4Biquad01, hr]
    ring
  obtain ⟨h0, h1, h2⟩ := ne_form_zero (hΔ' ▸ hΔ)
    (c₀ := (neAx ρ 0 + a * neAy ρ 0) * neT (r 1) a t t -
      (neBx ρ 0 + a * neBy ρ 0) * neT (r 0) a t t)
    (c₁ := (neAx ρ 1 + a * neAy ρ 1) * neT (r 1) a t t -
      (neBx ρ 1 + a * neBy ρ 1) * neT (r 0) a t t)
    (c₂ := (neAx ρ 2 + a * neAy ρ 2) * neT (r 1) a t t -
      (neBx ρ 2 + a * neBy ρ 2) * neT (r 0) a t t)
    (fun e ↦ by
      have h := hH e
      simp only [q4Slope, hr] at h
      simp only [neAx, neAy, neBx, neBy, neT, neH, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h ⊢
      linear_combination h)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- `neT` as a polynomial in given polynomial arguments. -/
private def neTP (r : Fin 4 → Fin 2 → K) (A B D : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  (C (r 0 0) + A * C (r 0 1)) + (C (r 1 0) + A * C (r 1 1)) * B +
    (C (r 2 0) + A * C (r 2 1)) * D + (C (r 3 0) + A * C (r 3 1)) * B * D

private theorem ne_eval_neTP (r : Fin 4 → Fin 2 → K) (A B D : MvPolynomial (Fin 4) K)
    (x : Fin 4 → K) : eval x (neTP r A B D) = neT r (eval x A) (eval x B) (eval x D) := by
  simp only [neTP, neT, map_add, map_mul, eval_C]

/-- Step β: the diagonal relation extends from the locus `q4Biquad01 ≠ 0` to all `(a, t)`. -/
private theorem ne_locus [Infinite K] {q : MvPolynomial (Fin 4) K} {r : Fin 2 → Fin 4 → Fin 2 → K}
    (hc : cornerDetPoly q 2 3 ≠ 0) {x y z w : K}
    (h : ∀ a t : K, q4Biquad01 q a t ≠ 0 →
      (x + a * y) * neT (r 1) a t t - (z + a * w) * neT (r 0) a t t = 0) (a t : K) :
    (x + a * y) * neT (r 1) a t t - (z + a * w) * neT (r 0) a t t = 0 := by
  have hP : (C x + X 0 * C y) * neTP (r 1) (X 0) (X 1) (X 1) -
      (C z + X 0 * C w) * neTP (r 0) (X 0) (X 1) (X 1) = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hc fun p hp ↦ ?_
    rw [eval_cornerDetPoly_two_three] at hp
    simp only [map_sub, map_mul, map_add, eval_C, eval_X, ne_eval_neTP]
    linear_combination h (p 0) (p 1) hp
  have h' := congrArg (eval ![a, t, 0, 0]) hP
  simp only [map_sub, map_mul, map_add, eval_C, eval_X, ne_eval_neTP, map_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h'
  linear_combination h'

private theorem ne_G_of_good {α β : K} {n δ : K → K} (h : ∀ t, α * δ t - β * n t = 0)
    (hαβ : α ≠ 0 ∨ β ≠ 0) (s t : K) : n s * δ t = n t * δ s := by
  rcases hαβ with hα | hβ
  · have e : α * (n s * δ t - n t * δ s) = 0 := by linear_combination n s * h t - n t * h s
    linear_combination (mul_eq_zero.1 e).resolve_left hα
  · have e : β * (n s * δ t - n t * δ s) = 0 := by
      linear_combination -(δ t) * h s + δ s * h t
    linear_combination (mul_eq_zero.1 e).resolve_left hβ

/-- Two roots force an affine function to vanish. -/
private theorem ne_affine_zero {x y a₀ a₁ : K} (hne : a₀ ≠ a₁) (h₀ : x + a₀ * y = 0)
    (h₁ : x + a₁ * y = 0) : x = 0 ∧ y = 0 := by
  have e : (a₀ - a₁) * y = 0 := by linear_combination h₀ - h₁
  have hy := (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hne)
  exact ⟨by linear_combination h₀ - a₀ * hy, hy⟩

/-- Case Z: if `W(a, Y, Z, Z) ≡ 0`, the even relation and a nonzero swap determinant force
`W = 0`. -/
private theorem ne_caseZ [Infinite K] {q W : MvPolynomial (Fin 4) K}
    {r ρ : Fin 2 → Fin 4 → Fin 2 → K}
    (hr : ∀ a b c d : K, eval ![a, b, c, d] q = neT (r 0) a b c + d * neT (r 1) a b c)
    (hρ : ∀ a b c d : K, eval ![a, b, c, d] W = neT (ρ 0) a b c + d * neT (ρ 1) a b c)
    (hE : (BollSystem.single q).clrTetraEven W = 0) (h13 : cornerDetPoly q 1 3 ≠ 0)
    (hZ : ∀ i, neAx ρ i = 0 ∧ neAy ρ i = 0 ∧ neBx ρ i = 0 ∧ neBy ρ i = 0) : W = 0 := by
  obtain ⟨z1, z2, z3, z4⟩ := hZ 0
  obtain ⟨z5, z6, z7, z8⟩ := hZ 1
  obtain ⟨z9, z10, z11, z12⟩ := hZ 2
  simp only [neAx, neAy, neBx, neBy, Matrix.cons_val_zero] at z1 z2 z3 z4
  simp only [neAx, neAy, neBx, neBy, Matrix.cons_val_one, Matrix.cons_val_zero] at z5 z6 z7 z8
  simp only [neAx, neAy, neBx, neBy, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at z9 z10 z11 z12
  have r100 : ρ 1 0 0 = -ρ 0 2 0 := by linear_combination z5
  have r101 : ρ 1 0 1 = -ρ 0 2 1 := by linear_combination z6
  have r110 : ρ 1 1 0 = -ρ 0 3 0 := by linear_combination z7
  have r111 : ρ 1 1 1 = -ρ 0 3 1 := by linear_combination z8
  -- the even relation in case Z
  have key : ∀ a b c e : K,
      ((ρ 0 2 0 + a * ρ 0 2 1) * neT (r 1) a b c - (ρ 0 3 0 + a * ρ 0 3 1) * neT (r 0) a b c) *
        (b - c) * (neT (r 0) a 1 e * neT (r 1) a 0 e - neT (r 0) a 0 e * neT (r 1) a 1 e) =
        0 := by
    intro a b c e
    have h := ne_eval_even (q := q) hρ ![a, b, c, e]
    rw [hE, map_zero] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, q4Slope, hr] at h
    simp only [neH, neT, z1, z2, z3, z4, z9, z10, z11, z12, r100, r101, r110, r111] at h ⊢
    linear_combination h
  -- a nonzero swap determinant
  have hS : ∀ a e : K, q4SwapDet q a e =
      neT (r 0) a 1 e * neT (r 1) a 0 e - neT (r 0) a 0 e * neT (r 1) a 1 e := by
    intro a e
    simp only [q4SwapDet, hr]
    ring
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.2 h13
  rw [eval_cornerDetPoly_one_three, hS] at hp
  set a₀ := p 0
  set e₀ := p 2
  -- λ and κ vanish where the swap determinant at `e₀` is nonzero
  have hlk : ∀ a : K,
      neT (r 0) a 1 e₀ * neT (r 1) a 0 e₀ - neT (r 0) a 0 e₀ * neT (r 1) a 1 e₀ ≠ 0 →
      ρ 0 2 0 + a * ρ 0 2 1 = 0 ∧ ρ 0 3 0 + a * ρ 0 3 1 = 0 := by
    intro a ha
    have hH : ∀ b c : K, b ≠ c →
        (ρ 0 2 0 + a * ρ 0 2 1) * neT (r 1) a b c - (ρ 0 3 0 + a * ρ 0 3 1) * neT (r 0) a b c =
          0 := by
      intro b c hbc
      have := key a b c e₀
      rcases mul_eq_zero.1 this with h | h
      · exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hbc)
      · exact absurd h ha
    have hH' : ∀ b : K,
        (ρ 0 2 0 + a * ρ 0 2 1) * neT (r 1) a b e₀ -
          (ρ 0 3 0 + a * ρ 0 3 1) * neT (r 0) a b e₀ = 0 := by
      intro b
      obtain ⟨h0, h1, -⟩ := ne_quad_zero_off (u := -b) (v := 1) (Or.inr one_ne_zero)
        (p₀ := (ρ 0 2 0 + a * ρ 0 2 1) * neT (r 1) a b 0 -
          (ρ 0 3 0 + a * ρ 0 3 1) * neT (r 0) a b 0)
        (p₁ := (ρ 0 2 0 + a * ρ 0 2 1) * (neT (r 1) a b 1 - neT (r 1) a b 0) -
          (ρ 0 3 0 + a * ρ 0 3 1) * (neT (r 0) a b 1 - neT (r 0) a b 0)) (p₂ := 0)
        (fun c hc ↦ by
          have := hH b c (fun h ↦ hc (by rw [h]; ring))
          simp only [neT] at this ⊢
          linear_combination this)
      simp only [neT] at h0 h1 ⊢
      linear_combination h0 + e₀ * h1
    have e1 : (ρ 0 2 0 + a * ρ 0 2 1) *
        (neT (r 0) a 1 e₀ * neT (r 1) a 0 e₀ - neT (r 0) a 0 e₀ * neT (r 1) a 1 e₀) = 0 := by
      linear_combination neT (r 0) a 1 e₀ * hH' 0 - neT (r 0) a 0 e₀ * hH' 1
    have e2 : (ρ 0 3 0 + a * ρ 0 3 1) *
        (neT (r 0) a 1 e₀ * neT (r 1) a 0 e₀ - neT (r 0) a 0 e₀ * neT (r 1) a 1 e₀) = 0 := by
      linear_combination neT (r 1) a 1 e₀ * hH' 0 - neT (r 1) a 0 e₀ * hH' 1
    exact ⟨(mul_eq_zero.1 e1).resolve_right ha, (mul_eq_zero.1 e2).resolve_right ha⟩
  -- a second base value
  have ha₁ : ∃ a₁, a₁ ≠ a₀ ∧
      neT (r 0) a₁ 1 e₀ * neT (r 1) a₁ 0 e₀ - neT (r 0) a₁ 0 e₀ * neT (r 1) a₁ 1 e₀ ≠ 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨h0, h1, h2⟩ := ne_quad_zero_off (u := -a₀) (v := 1) (Or.inr one_ne_zero)
      (p₀ := neT (r 0) 0 1 e₀ * neT (r 1) 0 0 e₀ - neT (r 0) 0 0 e₀ * neT (r 1) 0 1 e₀)
      (p₁ := neT (r 0) 0 1 e₀ * (neT (r 1) 1 0 e₀ - neT (r 1) 0 0 e₀) +
        (neT (r 0) 1 1 e₀ - neT (r 0) 0 1 e₀) * neT (r 1) 0 0 e₀ -
        neT (r 0) 0 0 e₀ * (neT (r 1) 1 1 e₀ - neT (r 1) 0 1 e₀) -
        (neT (r 0) 1 0 e₀ - neT (r 0) 0 0 e₀) * neT (r 1) 0 1 e₀)
      (p₂ := (neT (r 0) 1 1 e₀ - neT (r 0) 0 1 e₀) * (neT (r 1) 1 0 e₀ - neT (r 1) 0 0 e₀) -
        (neT (r 0) 1 0 e₀ - neT (r 0) 0 0 e₀) * (neT (r 1) 1 1 e₀ - neT (r 1) 0 1 e₀))
      (fun x hx ↦ by
        have := hne x (fun h ↦ hx (by rw [h]; ring))
        simp only [neT] at this ⊢
        linear_combination this)
    apply hp
    simp only [neT] at h0 h1 h2 ⊢
    linear_combination h0 + a₀ * h1 + a₀ ^ 2 * h2
  obtain ⟨a₁, hne, ha₁⟩ := ha₁
  obtain ⟨l0, k0⟩ := hlk a₀ hp
  obtain ⟨l1, k1⟩ := hlk a₁ ha₁
  obtain ⟨y1, y2⟩ := ne_affine_zero (Ne.symm hne) l0 l1
  obtain ⟨y3, y4⟩ := ne_affine_zero (Ne.symm hne) k0 k1
  apply MvPolynomial.funext
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext j; fin_cases j <;> rfl
  rw [hx, hρ, map_zero]
  simp only [neT, z1, z2, z3, z4, z9, z10, z11, z12, r100, r101, r110, r111, y1, y2, y3, y4]
  ring

/-- **Theorem (C).** For an irreducible multi-affine `q` with all four variables, a nonzero
multi-affine even witness forces rank one on the diagonal (project-local: emptiness of the
all-four-NondegIn branch). -/
theorem diag_rankOne_of_even_relation [Infinite K] {q W : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) (hW0 : W ≠ 0)
    (hW : ∀ i, W.degreeOf i ≤ 1) (hE : (BollSystem.single q).clrTetraEven W = 0) :
    ∀ a s t : K, eval ![a, s, s, 0] q * q4Slope q a t t =
      eval ![a, t, t, 0] q * q4Slope q a s s := by
  obtain ⟨r, hr⟩ := ne_expand hq
  obtain ⟨ρ, hρ⟩ := ne_expand hW
  have h23 := cornerDetPoly_ne_zero_of_irreducible hq hirr (s := 2) (t := 3) (by decide)
    (hv 2) (hv 3)
  have h13 := cornerDetPoly_ne_zero_of_irreducible hq hirr (s := 1) (t := 3) (by decide)
    (hv 1) (hv 3)
  have hN : ∀ a b c : K, eval ![a, b, c, 0] q = neT (r 0) a b c := fun a b c ↦ by
    rw [hr]; ring
  have hD : ∀ a b c : K, q4Slope q a b c = neT (r 1) a b c := fun a b c ↦ by
    rw [q4Slope, hr, hr]; ring
  have hrel : ∀ i a t, (neAx ρ i + a * neAy ρ i) * neT (r 1) a t t -
      (neBx ρ i + a * neBy ρ i) * neT (r 0) a t t = 0 :=
    fun i ↦ ne_locus h23 (fun _ _ hΔ ↦ ne_stepA hr hρ hE hΔ i)
  have hgood : ∀ a : K, (∃ i, neAx ρ i + a * neAy ρ i ≠ 0 ∨ neBx ρ i + a * neBy ρ i ≠ 0) →
      ∀ s t, neT (r 0) a s s * neT (r 1) a t t = neT (r 0) a t t * neT (r 1) a s s := by
    rintro a ⟨i, hi⟩ s t
    exact ne_G_of_good (n := fun t ↦ neT (r 0) a t t) (δ := fun t ↦ neT (r 1) a t t)
      (fun t ↦ hrel i a t) hi s t
  suffices hall : ∀ a s t : K,
      neT (r 0) a s s * neT (r 1) a t t = neT (r 0) a t t * neT (r 1) a s s by
    intro a s t
    rw [hN, hN, hD, hD]
    exact hall a s t
  by_cases hZ : ∀ i, neAx ρ i = 0 ∧ neAy ρ i = 0 ∧ neBx ρ i = 0 ∧ neBy ρ i = 0
  · exact absurd (ne_caseZ hr hρ hE h13 hZ) hW0
  have huniq : ∀ a₁ a₂ : K,
      (∀ i, neAx ρ i + a₁ * neAy ρ i = 0 ∧ neBx ρ i + a₁ * neBy ρ i = 0) →
      (∀ i, neAx ρ i + a₂ * neAy ρ i = 0 ∧ neBx ρ i + a₂ * neBy ρ i = 0) → a₁ = a₂ := by
    intro a₁ a₂ h1 h2
    by_contra hne
    apply hZ
    intro i
    obtain ⟨hx, hy⟩ := ne_affine_zero hne (h1 i).1 (h2 i).1
    obtain ⟨hx', hy'⟩ := ne_affine_zero hne (h1 i).2 (h2 i).2
    exact ⟨hx, hy, hx', hy'⟩
  by_cases hbad : ∃ a₁ : K, ∀ i, neAx ρ i + a₁ * neAy ρ i = 0 ∧ neBx ρ i + a₁ * neBy ρ i = 0
  · obtain ⟨a₁, ha₁⟩ := hbad
    have hoff : ∀ a : K, a ≠ a₁ →
        ∀ s t, neT (r 0) a s s * neT (r 1) a t t = neT (r 0) a t t * neT (r 1) a s s := by
      intro a ha
      apply hgood
      by_contra hc
      push Not at hc
      exact ha (huniq a a₁ hc ha₁)
    intro a s t
    obtain ⟨h0, h1, h2⟩ := ne_quad_zero_off (u := -a₁) (v := 1) (Or.inr one_ne_zero)
      (p₀ := neT (r 0) 0 s s * neT (r 1) 0 t t - neT (r 0) 0 t t * neT (r 1) 0 s s)
      (p₁ := neT (r 0) 0 s s * (neT (r 1) 1 t t - neT (r 1) 0 t t) +
        (neT (r 0) 1 s s - neT (r 0) 0 s s) * neT (r 1) 0 t t -
        neT (r 0) 0 t t * (neT (r 1) 1 s s - neT (r 1) 0 s s) -
        (neT (r 0) 1 t t - neT (r 0) 0 t t) * neT (r 1) 0 s s)
      (p₂ := (neT (r 0) 1 s s - neT (r 0) 0 s s) * (neT (r 1) 1 t t - neT (r 1) 0 t t) -
        (neT (r 0) 1 t t - neT (r 0) 0 t t) * (neT (r 1) 1 s s - neT (r 1) 0 s s))
      (fun x hx ↦ by
        have := hoff x (fun h ↦ hx (by rw [h]; ring)) s t
        simp only [neT] at this ⊢
        linear_combination this)
    simp only [neT] at h0 h1 h2 ⊢
    linear_combination h0 + a * h1 + a ^ 2 * h2
  · intro a s t
    apply hgood
    by_contra hc
    push Not at hc
    exact hbad ⟨a, hc⟩

/-- **Theorem (D).** No consistent single `q` (multi-affine, infinite `K`) satisfies the four
`NondegIn` conditions of Boll's Lemma 3.6 (project-local: representative-level emptiness of
the all-four branch; not an N2, O2 or CAC classification, not BHCC). -/
theorem not_single_consistent_of_four_nondegIn [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hh : NondegIn (swapDetP q) 0 3)
    (hk : NondegIn (biquad03P q) 3 4) (hh' : NondegIn (swapDetP (quadReverse q)) 0 3)
    (hk' : NondegIn (biquad03P (quadReverse q)) 3 4) :
    ¬ (BollSystem.single q).Consistent := by
  intro hc
  obtain ⟨W, Wb, hW0, -, hW, hWb, hT⟩ := single_tetrahedron_of_nondegIn hq hc hh hk hh' hk'
  have hMA : ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 := fun j i ↦ by
    simp only [BollSystem.face_single]
    exact hq i
  have hE := (BollSystem.clrTetra_eq_zero hMA hW hWb hc.1 hT).1
  have hk0 : biquad03P q ≠ 0 := by
    intro h
    have h2 := hk.1
    rw [h, degreeOf_zero] at h2
    omega
  obtain ⟨hirr, hdeg⟩ := irreducible_of_nondegIn hq hh hk0
  have hv : ∀ i, i ∈ q.vars := fun i ↦ mem_vars_iff_degreeOf_ne_zero.2 (by rw [hdeg i]; omega)
  exact not_nondegIn_swapDet_of_diag_rankOne hq
    (diag_rankOne_of_even_relation hq hirr hv hW0 hW hE) hh

end

end IntegrableSystems.CubeType
