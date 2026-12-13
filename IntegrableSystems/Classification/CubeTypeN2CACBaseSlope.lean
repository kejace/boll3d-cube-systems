module

public import IntegrableSystems.Classification.CubeTypeN2CACFixed
public import IntegrableSystems.Classification.CubeTypeN2CACMonomial

/-!
# S3.N2-CAC necessity, second stratum: last-slot slope equal to the base variable

Blueprint chapter `Classification_CubeTypeN2CACBaseSlope`.

* `q4Slope_of_slotSlopePoly_eq_C_mul_X0`, `single_regular_iff_of_base_slope`: if the last-slot
  slope polynomial of `q` is `κ X₀`, every slope is `κ a`, and (for `κ ≠ 0`) a datum is regular
  iff its four entries are nonzero.
* `base_slope_residue_one`, `base_slope_residue_three`: on this stratum, consistency forces two
  pole-residue identities `q(0, f(x,0,c), f(x,0,d), 0) = 0`, `q(0, f(x,b,0), f(x,c,0), 0) = 0`.
* `single_consistent_monoQuadA_of_base_slope`: over an infinite field (any characteristic), a
  consistent multi-affine `q` on this stratum with `q ≢ 0` on `{X₀ = X₃ = 0}` is
  `κ · monoQuadA λ`, `λ ≠ 0`.
* `single_consistent_iff_monoQuadA_of_base_slope`, `single_not_tetrahedron_of_base_slope`: the
  resulting iff on the stratum, and no tetrahedron property.
* `exists_eval_zero_ne_of_irreducible_base_slope`,
  `single_consistent_monoQuadA_of_base_slope_irreducible`: irreducibility supplies the
  hypothesis on `{X₀ = X₃ = 0}`.

Scope: necessity on the slope-`κX₀` stratum only (translated slopes `κ(X₀ - r)` need the common
Möbius reduction, not proved here); no claim that other consistent `q` reduce to it; not a CAC,
N2 or O2 classification, and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Shape of the stratum -/

omit [Field K] in
private theorem update_three_bs (a b c t y : K) :
    Function.update ![a, b, c, t] 3 y = ![a, b, c, y] := by
  funext j
  fin_cases j <;> rfl

/-- If the last-slot slope polynomial of `q` is `κ X₀`, every last-slot slope of `q` at
`(a, b, c, ·)` is `κ a`. Project-local. -/
theorem q4Slope_of_slotSlopePoly_eq_C_mul_X0 (q : MvPolynomial (Fin 4) K) {κ : K}
    (hP : slotSlopePoly q 3 = C κ * X 0) (a b c : K) : q4Slope q a b c = κ * a := by
  have h := eval_slotSlopePoly q 3 ![a, b, c, 0]
  rw [hP, slotSlope, update_three_bs, update_three_bs] at h
  rw [q4Slope, ← h]
  simp

/-- With last-slot slope `κ X₀`, `κ ≠ 0`, a datum is regular for the single system iff its four
entries are nonzero. Project-local. -/
theorem single_regular_iff_of_base_slope {q : MvPolynomial (Fin 4) K} {κ : K}
    (hP : slotSlopePoly q 3 = C κ * X 0) (hκ : κ ≠ 0) (d : Fin 4 → K) :
    (BollSystem.single q).Regular d ↔ d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0 ∧ d 3 ≠ 0 := by
  simp only [BollSystem.Regular, BollSystem.single, q4Slope_of_slotSlopePoly_eq_C_mul_X0 q hP,
    mul_ne_zero_iff, hκ, ne_eq, not_false_eq_true, true_and]
  tauto

/-! ## One-variable root counts -/

section RootCount

variable [Infinite K]

private theorem poly_eq_zero_of_eval_ne (P : Polynomial K) (r : K)
    (h : ∀ s, s ≠ r → P.eval s = 0) : P = 0 := by
  have hp : (Polynomial.X - Polynomial.C r) * P = 0 := by
    apply Polynomial.funext
    intro s
    by_cases hs : s = r
    · simp [hs]
    · simp [h s hs]
  exact (mul_eq_zero.1 hp).resolve_left (Polynomial.X_sub_C_ne_zero r)

private theorem affine_coeffs_eq_zero' {a b r : K} (h : ∀ s, s ≠ r → a + b * s = 0) :
    a = 0 ∧ b = 0 := by
  have hp := poly_eq_zero_of_eval_ne (Polynomial.C a + Polynomial.C b * Polynomial.X) r
    fun s hs ↦ by simpa using h s hs
  exact ⟨by simpa using congrArg (fun p : Polynomial K ↦ p.coeff 0) hp,
    by simpa using congrArg (fun p : Polynomial K ↦ p.coeff 1) hp⟩

private theorem quad_coeffs_eq_zero' {a0 a1 a2 : K}
    (h : ∀ t, t ≠ 0 → a0 + a1 * t + a2 * t ^ 2 = 0) : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have hp := poly_eq_zero_of_eval_ne (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X +
    Polynomial.C a2 * Polynomial.X ^ 2) 0 fun s hs ↦ by simpa using h s hs
  exact ⟨by simpa using congrArg (fun p : Polynomial K ↦ p.coeff 0) hp,
    by simpa using congrArg (fun p : Polynomial K ↦ p.coeff 1) hp,
    by simpa using congrArg (fun p : Polynomial K ↦ p.coeff 2) hp⟩

private theorem eval_zero_of_ne_zero (P : Polynomial K) (h : ∀ s, s ≠ 0 → P.eval s = 0) :
    P.eval 0 = 0 := by
  rw [poly_eq_zero_of_eval_ne P 0 h, Polynomial.eval_zero]

/-- A biaffine function vanishing off a horizontal and a vertical line vanishes. -/
private theorem biaff_eq_zero_of_ne {B : K → K → K} {β0 βb βc βbc r : K}
    (hB : ∀ u v, B u v = β0 + βb * u + βc * v + βbc * u * v)
    (h : ∀ u v, u ≠ r → v ≠ r → B u v = 0) (u v : K) : B u v = 0 := by
  have h1 : ∀ u, u ≠ r → ∀ v, B u v = 0 := by
    intro u hu
    obtain ⟨e0, e1⟩ := affine_coeffs_eq_zero' (a := β0 + βb * u) (b := βc + βbc * u) (r := r)
      fun v hv ↦ by have := h u v hu hv; rw [hB] at this; linear_combination this
    intro v
    rw [hB]
    linear_combination e0 + v * e1
  obtain ⟨e0, e1⟩ := affine_coeffs_eq_zero' (a := β0 + βc * v) (b := βb + βbc * v) (r := r)
    fun u hu ↦ by have := h1 u hu v; rw [hB] at this; linear_combination this
  rw [hB]
  linear_combination e0 + u * e1

/-- If `B(φ₀ + φ₁c, φ₀ + φ₁d) = 0` for all nonzero `c, d` and `B ≢ 0`, then `φ₁ = 0`. -/
private theorem slope_eq_zero_of_residue {B : K → K → K} {β0 βb βc βbc : K}
    (hB : ∀ u v, B u v = β0 + βb * u + βc * v + βbc * u * v) (h0 : ∃ b c, B b c ≠ 0)
    {φ0 φ1 : K} (h : ∀ c d, c ≠ 0 → d ≠ 0 → B (φ0 + φ1 * c) (φ0 + φ1 * d) = 0) : φ1 = 0 := by
  by_contra hφ
  obtain ⟨b, c, hbc⟩ := h0
  refine hbc (biaff_eq_zero_of_ne hB (r := φ0) (fun u v hu hv ↦ ?_) b c)
  have := h ((u - φ0) / φ1) ((v - φ0) / φ1) (div_ne_zero (sub_ne_zero.2 hu) hφ)
    (div_ne_zero (sub_ne_zero.2 hv) hφ)
  rwa [show φ0 + φ1 * ((u - φ0) / φ1) = u by field_simp; ring,
    show φ0 + φ1 * ((v - φ0) / φ1) = v by field_simp; ring] at this

end RootCount

/-! ## The abstract residue computation -/

/-- The polynomial `k₀ + k₁U + k₂V + k₃UV` in one variable. -/
private def biaffP (k0 k1 k2 k3 : K) (U V : Polynomial K) : Polynomial K :=
  Polynomial.C k0 + Polynomial.C k1 * U + Polynomial.C k2 * V + Polynomial.C k3 * U * V

private theorem eval_biaffP (k0 k1 k2 k3 : K) (U V : Polynomial K) (s : K) :
    (biaffP k0 k1 k2 k3 U V).eval s = k0 + k1 * U.eval s + k2 * V.eval s +
      k3 * U.eval s * V.eval s := by
  simp [biaffP]

section Abstract

variable [Infinite K] {f : K → K → K → K} {A B : K → K → K}
  {α0 αb αc αbc β0 βb βc βbc : K}

omit [Infinite K] in
private theorem f_affine_mid (hA : ∀ u v, A u v = α0 + αb * u + αc * v + αbc * u * v)
    (hB : ∀ u v, B u v = β0 + βb * u + βc * v + βbc * u * v)
    (hf : ∀ a b c, a ≠ 0 → f a b c = A b c + B b c / a) {x : K} (hx : x ≠ 0) (s e : K) :
    f x s e = f x 0 e + (f x 1 e - f x 0 e) * s := by
  rw [hf _ _ _ hx, hf _ _ _ hx, hf _ _ _ hx, hA, hA, hA, hB, hB, hB]
  field_simp
  ring

omit [Infinite K] in
private theorem f_affine_last (hA : ∀ u v, A u v = α0 + αb * u + αc * v + αbc * u * v)
    (hB : ∀ u v, B u v = β0 + βb * u + βc * v + βbc * u * v)
    (hf : ∀ a b c, a ≠ 0 → f a b c = A b c + B b c / a) {x : K} (hx : x ≠ 0) (e s : K) :
    f x e s = f x e 0 + (f x e 1 - f x e 0) * s := by
  rw [hf _ _ _ hx, hf _ _ _ hx, hf _ _ _ hx, hA, hA, hA, hB, hB, hB]
  field_simp
  ring

private theorem residue_one_abs (hA : ∀ u v, A u v = α0 + αb * u + αc * v + αbc * u * v)
    (hB : ∀ u v, B u v = β0 + βb * u + βc * v + βbc * u * v)
    (hf : ∀ a b c, a ≠ 0 → f a b c = A b c + B b c / a)
    (hcons : ∀ x x1 x2 x3 : K, x ≠ 0 → x1 ≠ 0 → x2 ≠ 0 → x3 ≠ 0 →
      f x3 (f x x1 x3) (f x x2 x3) = f x1 (f x x1 x2) (f x x1 x3))
    {x c d : K} (hx : x ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) : B (f x 0 c) (f x 0 d) = 0 := by
  set U : Polynomial K := Polynomial.C (f x 0 c) + Polynomial.C (f x 1 c - f x 0 c) *
    Polynomial.X with hU
  set V : Polynomial K := Polynomial.C (f x 0 d) + Polynomial.C (f x 1 d - f x 0 d) *
    Polynomial.X with hV
  set P : Polynomial K := Polynomial.X * (biaffP α0 αb αc αbc U V -
    biaffP α0 αb αc αbc V (Polynomial.C (f x c d)) -
    Polynomial.C d⁻¹ * biaffP β0 βb βc βbc V (Polynomial.C (f x c d))) +
    biaffP β0 βb βc βbc U V with hPdef
  have hev : ∀ s, P.eval s = s * (A (f x s c) (f x s d) - A (f x s d) (f x c d) -
      d⁻¹ * B (f x s d) (f x c d)) + B (f x s c) (f x s d) := by
    intro s
    rw [f_affine_mid hA hB hf hx s c, f_affine_mid hA hB hf hx s d, hA, hA, hB, hB]
    simp only [hPdef, hU, hV, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, eval_biaffP]
  have key : ∀ s, s ≠ 0 → P.eval s = 0 := by
    intro s hs
    have e := hcons x s c d hx hs hc hd
    rw [hf d _ _ hd, hf s _ _ hs] at e
    have e' : s * (A (f x s d) (f x c d) + B (f x s d) (f x c d) / d) =
        s * A (f x s c) (f x s d) + B (f x s c) (f x s d) := by
      rw [e]
      field_simp
    rw [hev]
    rw [div_eq_mul_inv] at e'
    linear_combination -e'
  have h0 := eval_zero_of_ne_zero P key
  rw [hev] at h0
  simpa using h0

private theorem residue_three_abs (hA : ∀ u v, A u v = α0 + αb * u + αc * v + αbc * u * v)
    (hB : ∀ u v, B u v = β0 + βb * u + βc * v + βbc * u * v)
    (hf : ∀ a b c, a ≠ 0 → f a b c = A b c + B b c / a)
    (hcons : ∀ x x1 x2 x3 : K, x ≠ 0 → x1 ≠ 0 → x2 ≠ 0 → x3 ≠ 0 →
      f x3 (f x x1 x3) (f x x2 x3) = f x1 (f x x1 x2) (f x x1 x3))
    {x b c : K} (hx : x ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : B (f x b 0) (f x c 0) = 0 := by
  set V : Polynomial K := Polynomial.C (f x b 0) + Polynomial.C (f x b 1 - f x b 0) *
    Polynomial.X with hV
  set W : Polynomial K := Polynomial.C (f x c 0) + Polynomial.C (f x c 1 - f x c 0) *
    Polynomial.X with hW
  set P : Polynomial K := Polynomial.X * (biaffP α0 αb αc αbc V W -
    biaffP α0 αb αc αbc (Polynomial.C (f x b c)) V -
    Polynomial.C b⁻¹ * biaffP β0 βb βc βbc (Polynomial.C (f x b c)) V) +
    biaffP β0 βb βc βbc V W with hPdef
  have hev : ∀ s, P.eval s = s * (A (f x b s) (f x c s) - A (f x b c) (f x b s) -
      b⁻¹ * B (f x b c) (f x b s)) + B (f x b s) (f x c s) := by
    intro s
    rw [f_affine_last hA hB hf hx b s, f_affine_last hA hB hf hx c s, hA, hA, hB, hB]
    simp only [hPdef, hV, hW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, eval_biaffP]
  have key : ∀ s, s ≠ 0 → P.eval s = 0 := by
    intro s hs
    have e := hcons x b c s hx hb hc hs
    rw [hf s _ _ hs, hf b _ _ hb] at e
    have e' : s * (A (f x b s) (f x c s)) + B (f x b s) (f x c s) =
        s * (A (f x b c) (f x b s) + B (f x b c) (f x b s) / b) := by
      rw [← e]
      field_simp
    rw [hev]
    rw [div_eq_mul_inv] at e'
    linear_combination e'
  have h0 := eval_zero_of_ne_zero P key
  rw [hev] at h0
  simpa using h0

private theorem coeff_pair_eq_zero {a b : K} (h : ∀ x, x ≠ 0 → a + b / x = 0) :
    a = 0 ∧ b = 0 :=
  affine_coeffs_eq_zero' (r := 0) fun y hy ↦ by
    have := h y⁻¹ (inv_ne_zero hy)
    rwa [div_inv_eq_mul] at this

/-- Steps 1–4 of the hand proof, on the coefficients of `f = A + B/a`. -/
private theorem baseSlope_key (hA : ∀ u v, A u v = α0 + αb * u + αc * v + αbc * u * v)
    (hB : ∀ u v, B u v = β0 + βb * u + βc * v + βbc * u * v)
    (hf : ∀ a b c, a ≠ 0 → f a b c = A b c + B b c / a)
    (hcons : ∀ x x1 x2 x3 : K, x ≠ 0 → x1 ≠ 0 → x2 ≠ 0 → x3 ≠ 0 →
      f x3 (f x x1 x3) (f x x2 x3) = f x1 (f x x1 x2) (f x x1 x3))
    (h0 : ∃ b c, B b c ≠ 0) :
    αb = 0 ∧ αc = 0 ∧ βb = 0 ∧ βc = 0 ∧ α0 = 0 ∧ β0 = 0 ∧ αbc = 0 ∧ βbc ≠ 0 := by
  -- Step 1
  have hc' : ∀ x, x ≠ 0 → αc + βc / x = 0 := by
    intro x hx
    refine slope_eq_zero_of_residue hB h0 (φ0 := α0 + β0 / x) fun c d hc hd ↦ ?_
    have e := residue_one_abs hA hB hf hcons hx hc hd
    have hφ : ∀ z, f x 0 z = α0 + β0 / x + (αc + βc / x) * z := fun z ↦ by
      rw [hf _ _ _ hx, hA, hB]; ring
    rwa [hφ, hφ] at e
  obtain ⟨hαc, hβc⟩ := coeff_pair_eq_zero hc'
  -- Step 2
  have hb' : ∀ x, x ≠ 0 → αb + βb / x = 0 := by
    intro x hx
    refine slope_eq_zero_of_residue hB h0 (φ0 := α0 + β0 / x) fun c d hc hd ↦ ?_
    have e := residue_three_abs hA hB hf hcons hx hc hd
    have hψ : ∀ z, f x z 0 = α0 + β0 / x + (αb + βb / x) * z := fun z ↦ by
      rw [hf _ _ _ hx, hA, hB]; ring
    rwa [hψ, hψ] at e
  obtain ⟨hαb, hβb⟩ := coeff_pair_eq_zero hb'
  subst hαb hαc hβb hβc
  -- Step 3
  have hq3 := quad_coeffs_eq_zero' (a0 := β0 + βbc * α0 ^ 2) (a1 := 2 * βbc * α0 * β0)
    (a2 := βbc * β0 ^ 2) fun y hy ↦ by
      have e := residue_one_abs hA hB hf hcons (inv_ne_zero hy) one_ne_zero one_ne_zero
      have hφ : f y⁻¹ 0 1 = α0 + β0 * y := by
        rw [hf _ _ _ (inv_ne_zero hy), hA, hB, div_inv_eq_mul]; ring
      rw [hφ, hB] at e
      linear_combination e
  obtain ⟨e0, -, e2⟩ := hq3
  have hℓ : βbc ≠ 0 := by
    rintro rfl
    obtain ⟨b, c, hbc⟩ := h0
    exact hbc (by rw [hB]; linear_combination e0)
  have hk : β0 = 0 := by
    have : β0 ^ 2 = 0 := (mul_eq_zero.1 e2).resolve_left hℓ
    exact (pow_eq_zero_iff two_ne_zero).1 this
  subst hk
  have hu : α0 = 0 := by
    have : βbc * α0 ^ 2 = 0 := by linear_combination e0
    exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 this).resolve_left hℓ)
  subst hu
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hℓ⟩
  -- Step 4
  have hf' : ∀ a b c, a ≠ 0 → f a b c = (αbc + βbc / a) * b * c := by
    intro a b c ha
    rw [hf _ _ _ ha, hA, hB]
    ring
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨ht0, ht1⟩ := ht
  have hE : ∀ x, x ≠ 0 → (αbc + βbc / x) ^ 2 * (t * (αbc * (t - 1))) = 0 := by
    intro x hx
    have e := hcons x 1 1 t hx one_ne_zero one_ne_zero ht0
    rw [hf' x 1 t hx, hf' x 1 1 hx, hf' t _ _ ht0, hf' 1 _ _ one_ne_zero] at e
    have ht' : (αbc + βbc / t) * t = αbc * t + βbc := by field_simp
    linear_combination e - (αbc + βbc / x) ^ 2 * t * ht'
  by_contra hp
  have hne : t * (αbc * (t - 1)) ≠ 0 :=
    mul_ne_zero ht0 (mul_ne_zero hp (sub_ne_zero.2 ht1))
  obtain ⟨-, hℓ0⟩ := coeff_pair_eq_zero fun x hx ↦
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 (hE x hx)).resolve_right hne)
  exact hℓ hℓ0

end Abstract

/-! ## The coefficients of `q` on the stratum -/

/-- The value `q(u, v, z, 0)`. -/
private def baseSlopeG (q : MvPolynomial (Fin 4) K) (u v z : K) : K := eval ![u, v, z, 0] q

private theorem baseSlopeG_trilinear {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    ∃ g0 ga gb gc gab gac gbc gabc : K, ∀ u v z, eval ![u, v, z, 0] q =
      g0 + ga * u + gb * v + gc * z + gab * u * v + gac * u * z + gbc * v * z +
        gabc * u * v * z := by
  have h0 : ∀ u v z, baseSlopeG q u v z =
      baseSlopeG q 0 v z + u * (baseSlopeG q 1 v z - baseSlopeG q 0 v z) := by
    intro u v z
    have h := eval_update_affine hq 0 ![0, v, z, 0] u
    have e : ∀ y, Function.update ![(0 : K), v, z, 0] 0 y = ![y, v, z, 0] := fun y ↦ by
      funext j
      fin_cases j <;> rfl
    simp only [slotSlope, e] at h
    simp only [baseSlopeG]
    linear_combination h
  have h1 : ∀ u v z, baseSlopeG q u v z =
      baseSlopeG q u 0 z + v * (baseSlopeG q u 1 z - baseSlopeG q u 0 z) := by
    intro u v z
    have h := eval_update_affine hq 1 ![u, 0, z, 0] v
    have e : ∀ y, Function.update ![u, (0 : K), z, 0] 1 y = ![u, y, z, 0] := fun y ↦ by
      funext j
      fin_cases j <;> rfl
    simp only [slotSlope, e] at h
    simp only [baseSlopeG]
    linear_combination h
  have h2 : ∀ u v z, baseSlopeG q u v z =
      baseSlopeG q u v 0 + z * (baseSlopeG q u v 1 - baseSlopeG q u v 0) := by
    intro u v z
    have h := eval_update_affine hq 2 ![u, v, 0, 0] z
    have e : ∀ y, Function.update ![u, v, (0 : K), 0] 2 y = ![u, v, y, 0] := fun y ↦ by
      funext j
      fin_cases j <;> rfl
    simp only [slotSlope, e] at h
    simp only [baseSlopeG]
    linear_combination h
  set G := baseSlopeG q with hG
  refine ⟨G 0 0 0, G 1 0 0 - G 0 0 0, G 0 1 0 - G 0 0 0, G 0 0 1 - G 0 0 0,
    G 1 1 0 - G 1 0 0 - G 0 1 0 + G 0 0 0, G 1 0 1 - G 1 0 0 - G 0 0 1 + G 0 0 0,
    G 0 1 1 - G 0 1 0 - G 0 0 1 + G 0 0 0,
    G 1 1 1 - G 1 1 0 - G 1 0 1 - G 0 1 1 + G 1 0 0 + G 0 1 0 + G 0 0 1 - G 0 0 0,
    fun u v z ↦ ?_⟩
  change G u v z = _
  rw [h0 u v z, h1 0 v z, h1 1 v z, h2 0 0 z, h2 0 1 z, h2 1 0 z, h2 1 1 z]
  ring

/-- On the stratum, `q4Solve q a b c = A(b,c) + B(b,c)/a` for `a ≠ 0`, with biaffine `A, B`, and
`q(u, v, z, 0) = -κ (B(v,z) + u A(v,z))`. -/
private theorem baseSlope_data {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K}
    (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ * X 0) :
    ∃ α0 αb αc αbc β0 βb βc βbc : K,
      (∀ a b c, a ≠ 0 → q4Solve q a b c = (α0 + αb * b + αc * c + αbc * b * c) +
        (β0 + βb * b + βc * c + βbc * b * c) / a) ∧
      ∀ u v z, eval ![u, v, z, 0] q =
        -κ * ((β0 + βb * v + βc * z + βbc * v * z) + u * (α0 + αb * v + αc * z + αbc * v * z)) := by
  obtain ⟨g0, ga, gb, gc, gab, gac, gbc, gabc, hG⟩ := baseSlopeG_trilinear hq
  refine ⟨-ga / κ, -gab / κ, -gac / κ, -gabc / κ, -g0 / κ, -gb / κ, -gc / κ, -gbc / κ,
    fun a b c ha ↦ ?_, fun u v z ↦ ?_⟩
  · rw [q4Solve, q4Slope_of_slotSlopePoly_eq_C_mul_X0 q hP, hG]
    field_simp
    ring
  · rw [hG]
    field_simp
    ring

private theorem baseSlope_cons {q : MvPolynomial (Fin 4) K} {κ : K}
    (hP : slotSlopePoly q 3 = C κ * X 0) (hκ : κ ≠ 0) (hc : (BollSystem.single q).Consistent) :
    ∀ x x1 x2 x3 : K, x ≠ 0 → x1 ≠ 0 → x2 ≠ 0 → x3 ≠ 0 →
      q4Solve q x3 (q4Solve q x x1 x3) (q4Solve q x x2 x3) =
        q4Solve q x1 (q4Solve q x x1 x2) (q4Solve q x x1 x3) := fun x x1 x2 x3 h0 h1 h2 h3 ↦
  (hc.2 ![x, x1, x2, x3] ((single_regular_iff_of_base_slope hP hκ _).2 ⟨h0, h1, h2, h3⟩)).1

/-! ## The two residues -/

/-- First pole residue on the base-slope stratum: consistency forces
`q(0, f(x,0,c), f(x,0,d), 0) = 0` for nonzero `x, c, d` (`f = q4Solve q`). Project-local. -/
theorem base_slope_residue_one [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ * X 0)
    (hc : (BollSystem.single q).Consistent) {x c d : K} (hx : x ≠ 0) (hc₀ : c ≠ 0)
    (hd : d ≠ 0) : eval ![0, q4Solve q x 0 c, q4Solve q x 0 d, 0] q = 0 := by
  obtain ⟨α0, αb, αc, αbc, β0, βb, βc, βbc, hf, hG⟩ := baseSlope_data hq hκ hP
  have e := residue_one_abs (A := fun u v ↦ α0 + αb * u + αc * v + αbc * u * v)
    (B := fun u v ↦ β0 + βb * u + βc * v + βbc * u * v) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hf
    (baseSlope_cons hP hκ hc) hx hc₀ hd
  rw [hG, e]
  ring

/-- Second pole residue on the base-slope stratum: consistency forces
`q(0, f(x,b,0), f(x,c,0), 0) = 0` for nonzero `x, b, c` (`f = q4Solve q`). Project-local. -/
theorem base_slope_residue_three [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ * X 0)
    (hc : (BollSystem.single q).Consistent) {x b c : K} (hx : x ≠ 0) (hb : b ≠ 0)
    (hc₀ : c ≠ 0) : eval ![0, q4Solve q x b 0, q4Solve q x c 0, 0] q = 0 := by
  obtain ⟨α0, αb, αc, αbc, β0, βb, βc, βbc, hf, hG⟩ := baseSlope_data hq hκ hP
  have e := residue_three_abs (A := fun u v ↦ α0 + αb * u + αc * v + αbc * u * v)
    (B := fun u v ↦ β0 + βb * u + βc * v + βbc * u * v) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hf
    (baseSlope_cons hP hκ hc) hx hb hc₀
  rw [hG, e]
  ring

/-! ## Base slope forces `monoQuadA` -/

/-- Necessity on the base-slope stratum: over an infinite field (any characteristic), a
multi-affine `q` with last-slot slope polynomial `κ X₀`, `κ ≠ 0`, not identically zero on
`{X₀ = X₃ = 0}`, and with consistent single system, is `κ · monoQuadA λ` for some `λ ≠ 0`.
Project-local; translated slopes `κ(X₀ - r)` and the other strata are not covered; not a CAC
classification. -/
theorem single_consistent_monoQuadA_of_base_slope [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ * X 0)
    (h0 : ∃ b c : K, eval ![0, b, c, 0] q ≠ 0) (hc : (BollSystem.single q).Consistent) :
    ∃ c : K, c ≠ 0 ∧ q = C κ * monoQuadA c := by
  obtain ⟨α0, αb, αc, αbc, β0, βb, βc, βbc, hf, hG⟩ := baseSlope_data hq hκ hP
  have hB0 : ∃ b c : K, β0 + βb * b + βc * c + βbc * b * c ≠ 0 := by
    obtain ⟨b, c, hbc⟩ := h0
    refine ⟨b, c, fun h ↦ hbc ?_⟩
    rw [hG, h]
    ring
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hℓ⟩ :=
    baseSlope_key (A := fun u v ↦ α0 + αb * u + αc * v + αbc * u * v)
      (B := fun u v ↦ β0 + βb * u + βc * v + βbc * u * v) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hf
      (baseSlope_cons hP hκ hc) hB0
  refine ⟨βbc, hℓ, ?_⟩
  apply MvPolynomial.funext
  intro x
  have h3 := eval_update_affine hq 3 x (x 3)
  have hx : Function.update x 3 0 = ![x 0, x 1, x 2, 0] := by
    funext j
    fin_cases j <;> rfl
  rw [Function.update_eq_self, ← eval_slotSlopePoly, hP, hx] at h3
  rw [h3, hG]
  simp only [monoQuadA, map_mul, map_sub, eval_C, eval_X]
  ring

/-! ## The stratum is exactly `monoQuadA`; tetrahedron type -/

/-- On the base-slope stratum, (consistent and not identically zero on `{X₀ = X₃ = 0}`) iff
`q = κ · monoQuadA λ`, `λ ≠ 0`. Project-local; this stratum only. -/
theorem single_consistent_iff_monoQuadA_of_base_slope [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ * X 0) :
    ((BollSystem.single q).Consistent ∧ ∃ b c : K, eval ![0, b, c, 0] q ≠ 0) ↔
      ∃ c : K, c ≠ 0 ∧ q = C κ * monoQuadA c := by
  refine ⟨fun ⟨hc, h0⟩ ↦ single_consistent_monoQuadA_of_base_slope hq hκ hP h0 hc, ?_⟩
  rintro ⟨c, hc, rfl⟩
  refine ⟨(single_C_mul_consistent_iff hκ _).2 (monoQuadA_consistent c), 1, 1, ?_⟩
  simp only [monoQuadA, map_mul, map_sub, eval_C, eval_X]
  simpa using mul_ne_zero hκ hc

/-- On the base-slope stratum, a consistent single system that is not identically zero on
`{X₀ = X₃ = 0}` does not have the tetrahedron property. Project-local. -/
theorem single_not_tetrahedron_of_base_slope [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ * X 0)
    (h0 : ∃ b c : K, eval ![0, b, c, 0] q ≠ 0) (hc : (BollSystem.single q).Consistent) :
    ¬(BollSystem.single q).Tetrahedron := by
  obtain ⟨c, hc0, rfl⟩ := single_consistent_monoQuadA_of_base_slope hq hκ hP h0 hc
  exact fun ht ↦ monoQuadA_not_tetrahedron hc0 ((single_C_mul_tetrahedron_iff hκ _).1 ht)

/-! ## Irreducible form -/

private theorem not_isUnit_of_eval_bs {p : MvPolynomial (Fin 4) K} {x y : Fin 4 → K}
    (h : eval x p ≠ eval y p) : ¬IsUnit p := fun hu ↦ by
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  apply h
  rw [hr, eval_C, eval_C]

/-- An irreducible multi-affine `q` on the base-slope stratum is not identically zero on
`{X₀ = X₃ = 0}` (otherwise `X₀ ∣ q`). Project-local. -/
theorem exists_eval_zero_ne_of_irreducible_base_slope [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0) (hP : slotSlopePoly q 3 = C κ * X 0)
    (hirr : Irreducible q) : ∃ b c : K, eval ![0, b, c, 0] q ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨α0, αb, αc, αbc, β0, βb, βc, βbc, -, hG⟩ := baseSlope_data hq hκ hP
  have hB : ∀ b c, β0 + βb * b + βc * c + βbc * b * c = 0 := by
    intro b c
    have h := hne b c
    rw [hG] at h
    have h' : -κ * (β0 + βb * b + βc * c + βbc * b * c) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h').resolve_left (neg_ne_zero.2 hκ)
  set Q : MvPolynomial (Fin 4) K := C κ * X 3 - C κ * (C α0 + C αb * X 1 + C αc * X 2 +
    C αbc * X 1 * X 2) with hQ
  have hfac : q = X 0 * Q := by
    apply MvPolynomial.funext
    intro x
    have h3 := eval_update_affine hq 3 x (x 3)
    have hx : Function.update x 3 0 = ![x 0, x 1, x 2, 0] := by
      funext j
      fin_cases j <;> rfl
    rw [Function.update_eq_self, ← eval_slotSlopePoly, hP, hx] at h3
    rw [h3, hG]
    have hb := hB (x 1) (x 2)
    simp only [hQ, map_mul, map_sub, map_add, eval_C, eval_X]
    linear_combination -κ * hb
  rcases hirr.isUnit_or_isUnit hfac with h | h
  · refine not_isUnit_of_eval_bs (x := fun _ ↦ 0) (y := fun _ ↦ 1) ?_ h
    simp
  · refine not_isUnit_of_eval_bs (x := fun _ ↦ 0) (y := Function.update (fun _ ↦ 0) 3 1) ?_ h
    simp only [hQ, map_mul, map_sub, map_add, eval_C, eval_X]
    simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
      Function.update_of_ne]
    intro h'
    exact hκ (by linear_combination -h')

/-- Irreducible form of the base-slope necessity: an irreducible multi-affine `q` with slope
`κ X₀`, `κ ≠ 0`, and consistent single system is `κ · monoQuadA λ`, `λ ≠ 0`. Project-local;
this stratum only, not a CAC classification. -/
theorem single_consistent_monoQuadA_of_base_slope_irreducible [Infinite K]
    {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) {κ : K} (hκ : κ ≠ 0)
    (hP : slotSlopePoly q 3 = C κ * X 0) (hirr : Irreducible q)
    (hc : (BollSystem.single q).Consistent) : ∃ c : K, c ≠ 0 ∧ q = C κ * monoQuadA c :=
  single_consistent_monoQuadA_of_base_slope hq hκ hP
    (exists_eval_zero_ne_of_irreducible_base_slope hq hκ hP hirr) hc

end

end IntegrableSystems.CubeType
