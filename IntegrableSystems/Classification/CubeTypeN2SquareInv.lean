module

public import IntegrableSystems.Classification.CubeTypeN2SquareDecl
public import IntegrableSystems.Classification.CubeTypeN2CACListMove
public import IntegrableSystems.Classification.CubeTypeN2CACTranslate
public import IntegrableSystems.Classification.CubeTypeN2CACFullSplitII

/-!
# Outer square strata: a forward invariant under the twist-free declared relation

Blueprint chapter `Classification_CubeTypeN2SquareInv`.

* `CACKind`, `CACKind.poly`, `CACKind.Valid`, `CACKind.swap`: the five kinds of CAC normal forms
  `L(α, β, δ)`, `A_t`, `B_t`, `C_t`, `D_t`; `CACKind.eq_of_C_mul_eq` (rigidity) and
  `not_inv_affQuad` (no inversion of an affine form).
* `sqInv`, `swapInv`, `sqInvCube`: the invariant of the leaf data `(k, M)`;
  `sqInv_affine`, `sqInv_swap`, `swapInv_swapInv`.
* `sqInv_eq_of_mobPull4_eq` (any field): `sqInv` is constant along a common Möbius
  identification of two leaves.
* `U0DeclStepNT`, `U0DeclEquivNT`: the declared relation without the checkerboard twist;
  `u0DeclStep_of_NT`, `u0DeclEquiv_of_NT`, `comOrbit_of_u0DeclStepNT`,
  `comOrbit_of_u0DeclEquivNT` (infinite `K`).
* `sqInvCube_eq_of_u0DeclEquivNT` (infinite `K`): forward invariance of `sqInvCube` under the
  twist-free declared relation.

Scope: an invariant of content-free outer square leaves under the twist-free declared relation
only. No classification, not the checkerboard twist (step (2b)), not the middle square `u = 2`, not
the content `A`, not O2, no BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

/-- **Kinds of CAC normal forms**: `L α β δ`, `A t`, `B t`, `Cq t`, `Dq t`. Project-local (leaf
data of the outer square strata). -/
inductive CACKind (K : Type*) where
  | L (α β δ : K)
  | A (t : K)
  | B (t : K)
  | Cq (t : K)
  | Dq (t : K)

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — kinds of normal forms -/

namespace CACKind

/-- **The normal form of a kind**: `L(α, β, δ) = affQuad α β (-αβ) δ`, `A_t`, `B_t`, `C_t`,
`D_t`. Project-local. -/
def poly : CACKind K → MvPolynomial (Fin 4) K
  | L α β δ => affQuad α β (-(α * β)) δ
  | A t => monoQuadA t
  | B t => monoQuadB t
  | Cq t => monoQuadC t
  | Dq t => monoQuadD t

/-- **Valid parameters**: `α, β ≠ 0` for `L`, `t ≠ 0` for the binomials. Project-local. -/
def Valid : CACKind K → Prop
  | L α β _ => α ≠ 0 ∧ β ≠ 0
  | A t => t ≠ 0
  | B t => t ≠ 0
  | Cq t => t ≠ 0
  | Dq t => t ≠ 0

/-- **The slot swap on kinds**: `L α β δ ↦ L β α δ`, `Cq ↔ Dq`, `A` and `B` fixed.
Project-local. -/
def swap : CACKind K → CACKind K
  | L α β δ => L β α δ
  | A t => A t
  | B t => B t
  | Cq t => Dq t
  | Dq t => Cq t

/-- **A valid kind is a CAC normal form** (lem:sqi_kind_basic (a)). Project-local. -/
theorem cacNormalForm_poly {k : CACKind K} (hk : k.Valid) : CACNormalForm k.poly := by
  cases k with
  | L α β δ => exact ⟨1, one_ne_zero, Or.inl ⟨α, β, δ, by rw [C_1, one_mul]; rfl⟩⟩
  | A t => exact ⟨1, one_ne_zero, Or.inr (Or.inl ⟨t, hk, by rw [C_1, one_mul]; rfl⟩)⟩
  | B t => exact ⟨1, one_ne_zero, Or.inr (Or.inr (Or.inl ⟨t, hk, by rw [C_1, one_mul]; rfl⟩))⟩
  | Cq t => exact ⟨1, one_ne_zero,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hk, by rw [C_1, one_mul]; rfl⟩)))⟩
  | Dq t => exact ⟨1, one_ne_zero,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hk, by rw [C_1, one_mul]; rfl⟩)))⟩

/-- **The slot swap on normal forms** (lem:sqi_kind_basic (b)): `quadSwap12 k.poly = k.swap.poly`.
Project-local. -/
theorem quadSwap12_poly (k : CACKind K) : quadSwap12 k.poly = k.swap.poly := by
  cases k <;>
    simp [poly, swap, quadSwap12, affQuad, monoQuadA, monoQuadB, monoQuadC, monoQuadD,
      Equiv.swap_apply_def] <;> ring

omit [Field K] in
/-- **The slot swap on kinds is an involution** (lem:sqi_kind_basic (c)). Project-local. -/
theorem swap_swap (k : CACKind K) : k.swap.swap = k := by
  cases k <;> rfl

/-- The squarefree coefficient pattern of a kind. -/
private def pat : CACKind K → Finset (Fin 4) → K
  | L α β δ, S => (if S = {3} then 1 else 0) + (if S = {0} then α * β else 0) +
      (if S = {1} then -α else 0) + (if S = {2} then -β else 0) + (if S = ∅ then -δ else 0)
  | A t, S => (if S = {0, 3} then 1 else 0) + (if S = {1, 2} then -t else 0)
  | B t, S => (if S = {0, 1, 2, 3} then t else 0) + (if S = ∅ then 1 else 0)
  | Cq t, S => (if S = {2, 3} then 1 else 0) + (if S = {0, 1} then -t else 0)
  | Dq t, S => (if S = {1, 3} then 1 else 0) + (if S = {0, 2} then -t else 0)

private theorem poly_eq_pat (k : CACKind K) : k.poly = Multiaffine.polynomial k.pat := by
  cases k <;>
  · simp only [Multiaffine.polynomial, pat, map_add, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [poly, affQuad, monoQuadA, monoQuadB, monoQuadC, monoQuadD, Finset.prod_insert]
    ring

private theorem coeff_C_mul_poly (κ : K) (k : CACKind K) (T : Finset (Fin 4)) :
    (C κ * k.poly).coeff (Multiaffine.squarefreeExponent T) = κ * k.pat T := by
  rw [coeff_C_mul, poly_eq_pat, Multiaffine.coeff_polynomial_squarefree]

/-- **Rigidity** (lem:sqi_rigid): `κ k.poly = κ' k'.poly` with `κ, κ' ≠ 0` forces `k = k'` and
`κ = κ'`. The validity hypotheses of the blueprint statement are not needed. Project-local. -/
theorem eq_of_C_mul_eq {k k' : CACKind K} {κ κ' : K} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h : C κ * k.poly = C κ' * k'.poly) : k = k' ∧ κ = κ' := by
  have H : ∀ T, κ * k.pat T = κ' * k'.pat T := fun T ↦ by
    rw [← coeff_C_mul_poly, ← coeff_C_mul_poly, h]
  have h0 := H ∅
  have h1 := H {1}
  have h2 := H {2}
  have h3 := H {3}
  have h03 := H {0, 3}
  have h12 := H {1, 2}
  have h23 := H {2, 3}
  have h01 := H {0, 1}
  have h13 := H {1, 3}
  have h02 := H {0, 2}
  have hU := H {0, 1, 2, 3}
  cases k <;> cases k' <;>
    simp (config := {decide := true}) [pat] at h0 h1 h2 h3 h03 h12 h23 h01 h13 h02 hU <;>
    simp_all

/-- **A CAC normal form is a nonzero multiple of the normal form of a kind** (for `L` the
parameters may vanish). Project-local. -/
theorem exists_of_cacNormalForm {N : MvPolynomial (Fin 4) K} (hN : CACNormalForm N) :
    ∃ κ : K, κ ≠ 0 ∧ ∃ k : CACKind K, N = C κ * k.poly := by
  obtain ⟨κ, hκ, hN⟩ := hN
  rcases hN with ⟨α, β, δ, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · exact ⟨κ, hκ, L α β δ, rfl⟩
  · exact ⟨κ, hκ, A t, rfl⟩
  · exact ⟨κ, hκ, B t, rfl⟩
  · exact ⟨κ, hκ, Cq t, rfl⟩
  · exact ⟨κ, hκ, Dq t, rfl⟩

/-- Every normal form has coefficient `0` at `X₀X₁X₂`. -/
private theorem pat_012 (k : CACKind K) : k.pat {0, 1, 2} = 0 := by
  cases k <;> simp (config := {decide := true}) [pat]

end CACKind

open CACKind

/-- **No inversion of an affine form** (lem:sqi_not_inv): for `r s ≠ 0` the inversion
`mobPull4 L(α, β, δ) 0 r s 0` is no multiple of a CAC normal form (its coefficient at `X₀X₁X₂`
is `r s³`). Project-local. -/
theorem not_inv_affQuad (α β δ : K) {r s : K} (hr : r ≠ 0) (hs : s ≠ 0) (κ : K)
    {N' : MvPolynomial (Fin 4) K} (hN' : CACNormalForm N') :
    mobPull4 (affQuad α β (-(α * β)) δ) 0 r s 0 ≠ C κ * N' := by
  intro h
  obtain ⟨κ₁, -, k, rfl⟩ := CACKind.exists_of_cacNormalForm hN'
  have e := congrArg (fun p ↦ p.coeff (Multiaffine.squarefreeExponent {0, 1, 2})) h
  rw [← mul_assoc, ← C_mul, coeff_C_mul_poly, pat_012, mul_zero,
    coeff_mobPull4_squarefree] at e
  have hL : affQuad α β (-(α * β)) δ = (L α β δ : CACKind K).poly := rfl
  simp only [hL, poly_eq_pat, Multiaffine.coeff_polynomial_squarefree] at e
  simp only [pat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp [Finset.card_compl, Finset.card_sdiff] at e
  exact e.elim hr hs

/-! ## Project-local Mathlib supplement — the square invariant -/

section Inv

open Classical in
/-- **Value of a binomial `A`, `Cq`, `Dq` leaf** at `q = u/w`: `t` at `q = ∞` (`w = 0`), `t⁻¹` at
`q = 0`, and the modulus `t + t⁻¹` otherwise. Project-local. -/
def sqBinVal (t u w : K) : K := if w = 0 then t else if u = 0 then t⁻¹ else t + t⁻¹

open Classical in
/-- **Value of a `B` leaf** at `q = u/w`: `0` at a pole `uw = 0`, otherwise `s + s⁻¹` with
`s = t u⁴/w⁴`. Project-local. -/
def sqBVal (t u w : K) : K :=
  if u * w = 0 then 0 else t * u ^ 4 / w ^ 4 + (t * u ^ 4 / w ^ 4)⁻¹

open Classical in
/-- **The square invariant** (def:sqi_inv) of the leaf data `(k, M)`, `M = (u, v, w, z)`: tag,
pole flag, two values and a flag. Invariant under the twist-free declared relation only (not the
twist); no classification. Project-local. -/
def sqInv : CACKind K → K × K × K × K → Fin 5 × Bool × K × K × Bool
  | L α β δ, M => (0, decide (M.2.2.1 = 0), α, β,
      if M.2.2.1 = 0 then decide ((1 - α) * (1 - β) = 0 ∧ δ ≠ 0)
      else decide (δ * M.2.2.1 - M.1 * ((1 - α) * (1 - β)) ≠ 0))
  | A t, M => (1, decide (M.1 * M.2.2.1 = 0), sqBinVal t M.1 M.2.2.1, 0, false)
  | B t, M => (2, decide (M.1 * M.2.2.1 = 0), sqBVal t M.1 M.2.2.1, 0, false)
  | Cq t, M => (3, decide (M.1 * M.2.2.1 = 0), sqBinVal t M.1 M.2.2.1, 0, false)
  | Dq t, M => (4, decide (M.1 * M.2.2.1 = 0), sqBinVal t M.1 M.2.2.1, 0, false)

/-- **The swap on invariant values**: tags `3 ↔ 4`, and the two values exchanged at tag `0`.
Project-local. -/
def swapInv (x : Fin 5 × Bool × K × K × Bool) : Fin 5 × Bool × K × K × Bool :=
  if x.1 = 0 then (0, x.2.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2)
  else if x.1 = 3 then (4, x.2) else if x.1 = 4 then (3, x.2) else x

/-- **The invariant of a cube leaf** `outerSqPoly e (mobPull4 k.poly M)`: `sqInv` of `k` on the
square `e = false` and of `k.swap` on `e = true`. Project-local. -/
def sqInvCube (e : Bool) (k : CACKind K) (M : K × K × K × K) : Fin 5 × Bool × K × K × Bool :=
  sqInv (cond e k.swap k) M

private theorem sqBinVal_smul (t u w : K) {α : K} (hα : α ≠ 0) :
    sqBinVal t (u * α) (w * α) = sqBinVal t u w := by
  have hw : w * α = 0 ↔ w = 0 := by simp [hα]
  have hu : u * α = 0 ↔ u = 0 := by simp [hα]
  unfold sqBinVal
  by_cases h1 : w = 0
  · simp only [h1, zero_mul, ↓reduceIte]
  · simp only [h1, mt hw.1 h1, ↓reduceIte]
    by_cases h2 : u = 0
    · simp only [h2, zero_mul, ↓reduceIte]
    · simp only [h2, mt hu.1 h2, ↓reduceIte]

private theorem sqBVal_smul (t u w : K) {α : K} (hα : α ≠ 0) :
    sqBVal t (u * α) (w * α) = sqBVal t u w := by
  unfold sqBVal
  by_cases h : u * w = 0
  · have h' : u * α * (w * α) = 0 := by rw [show u * α * (w * α) = u * w * α ^ 2 by ring, h,
      zero_mul]
    simp only [h, h', ↓reduceIte]
  · have h' : u * α * (w * α) ≠ 0 := by
      rw [show u * α * (w * α) = u * w * α ^ 2 by ring]; exact mul_ne_zero h (pow_ne_zero 2 hα)
    have hw : w ≠ 0 := right_ne_zero_of_mul h
    have e : t * (u * α) ^ 4 / (w * α) ^ 4 = t * u ^ 4 / w ^ 4 := by
      field_simp
    simp only [h, h', e, ↓reduceIte]

/-- **Affine invariance** (lem:sqi_affine_swap (a)): `sqInv` is unchanged by right
multiplication of `M` with `(α, β, 0, δ)`, `α ≠ 0` (the hypothesis `δ ≠ 0` of the blueprint is not
needed). Project-local. -/
theorem sqInv_affine (k : CACKind K) (u v w z : K) {α : K} (hα : α ≠ 0) (β δ : K) :
    sqInv k (u * α, u * β + v * δ, w * α, w * β + z * δ) = sqInv k (u, v, w, z) := by
  have hp : (u * α * (w * α) = 0) ↔ (u * w = 0) := by
    rw [show u * α * (w * α) = u * w * α ^ 2 by ring, mul_eq_zero, or_iff_left (pow_ne_zero 2 hα)]
  cases k with
  | L a b d =>
    have e : d * (w * α) - u * α * ((1 - a) * (1 - b)) =
        α * (d * w - u * ((1 - a) * (1 - b))) := by ring
    by_cases hw0 : w = 0 <;> simp [sqInv, hw0, hα, e]
  | A t => simp only [sqInv, sqBinVal_smul t u w hα, Prod.mk.injEq, decide_eq_decide, hp, and_self]
  | B t => simp only [sqInv, sqBVal_smul t u w hα, Prod.mk.injEq, decide_eq_decide, hp, and_self]
  | Cq t => simp only [sqInv, sqBinVal_smul t u w hα, Prod.mk.injEq, decide_eq_decide, hp, and_self]
  | Dq t => simp only [sqInv, sqBinVal_smul t u w hα, Prod.mk.injEq, decide_eq_decide, hp, and_self]

/-- **Swap behaviour** (lem:sqi_affine_swap (b)): `sqInv k.swap M = swapInv (sqInv k M)`.
Project-local. -/
theorem sqInv_swap (k : CACKind K) (M : K × K × K × K) :
    sqInv k.swap M = swapInv (sqInv k M) := by
  cases k with
  | L a b d =>
    simp only [sqInv, CACKind.swap, swapInv, ite_true]
    rw [mul_comm (1 - b)]
  | A t => simp [sqInv, CACKind.swap, swapInv]
  | B t => simp [sqInv, CACKind.swap, swapInv]
  | Cq t => simp [sqInv, CACKind.swap, swapInv]
  | Dq t => simp [sqInv, CACKind.swap, swapInv]

omit [Field K] in
/-- **`swapInv` is an involution** (lem:sqi_affine_swap (c)). Project-local. -/
theorem swapInv_swapInv (x : Fin 5 × Bool × K × K × Bool) : swapInv (swapInv x) = x := by
  obtain ⟨i, b, a, c, f⟩ := x
  fin_cases i <;> simp [swapInv]

end Inv

/-! ## Project-local Mathlib supplement — invariance along a Möbius identification -/

section Core

private theorem iff_zero_of_mul {d s a b : K} (hd : d ≠ 0) (hs : s ≠ 0) (h : d * a = s * b) :
    a = 0 ↔ b = 0 := by
  constructor
  · rintro rfl
    rw [mul_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hs
  · rintro rfl
    rw [mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hd

open Classical in
private theorem decide_pole {u w u' w' : K} (hu : u = 0 ↔ u' = 0) (hw : w = 0 ↔ w' = 0) :
    decide (u * w = 0) = decide (u' * w' = 0) := by
  rw [decide_eq_decide, mul_eq_zero, mul_eq_zero, hu, hw]

open Classical in
private theorem decide_pole_inv {u w u' w' : K} (h1 : w = 0 ↔ u' = 0) (h2 : u = 0 ↔ w' = 0) :
    decide (u * w = 0) = decide (u' * w' = 0) := by
  rw [decide_eq_decide, mul_eq_zero, mul_eq_zero, h1, h2, or_comm]

private theorem sqBinVal_congr (t : K) {u w u' w' : K} (hu : u = 0 ↔ u' = 0)
    (hw : w = 0 ↔ w' = 0) : sqBinVal t u w = sqBinVal t u' w' := by
  unfold sqBinVal
  split_ifs <;> simp_all

private theorem sqBinVal_inv {t u w u' w' : K} (h1 : w = 0 ↔ u' = 0) (h2 : u = 0 ↔ w' = 0)
    (hM' : ¬ (u' = 0 ∧ w' = 0)) : sqBinVal t u w = sqBinVal t⁻¹ u' w' := by
  unfold sqBinVal
  split_ifs <;> simp_all [add_comm]

private theorem sqBVal_scale (t : K) {d s s' u w u' w' : K} (hd : d ≠ 0) (hs : s ≠ 0)
    (hs' : s' ≠ 0) (hu : d * u = s * u') (hw : d * w = s' * w') :
    sqBVal t u w = sqBVal (t * s ^ 4 / s' ^ 4) u' w' := by
  have iu := iff_zero_of_mul hd hs hu
  have iw := iff_zero_of_mul hd hs' hw
  have ip : u * w = 0 ↔ u' * w' = 0 := by rw [mul_eq_zero, mul_eq_zero, iu, iw]
  unfold sqBVal
  by_cases h : u * w = 0
  · simp only [h, ip.1 h, ↓reduceIte]
  · have h' : ¬ u' * w' = 0 := fun h' ↦ h (ip.2 h')
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h
    have hw0' : w' ≠ 0 := right_ne_zero_of_mul h'
    have eu : u' = d * u / s := by rw [eq_div_iff hs]; linear_combination -hu
    have ew : w' = d * w / s' := by rw [eq_div_iff hs']; linear_combination -hw
    have e : t * u ^ 4 / w ^ 4 = t * s ^ 4 / s' ^ 4 * u' ^ 4 / w' ^ 4 := by
      rw [eu, ew]
      field_simp
    simp only [h, h', e, ↓reduceIte]

private theorem sqBVal_inv {t d r s'' u w u' w' : K} (ht : t ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0)
    (hs'' : s'' ≠ 0) (hu : d * u = r * w') (hw : d * w = s'' * u') :
    sqBVal t u w = sqBVal (s'' ^ 4 / (t * r ^ 4)) u' w' := by
  have iu := iff_zero_of_mul hd hr hu
  have iw := iff_zero_of_mul hd hs'' hw
  have ip : u * w = 0 ↔ u' * w' = 0 := by rw [mul_eq_zero, mul_eq_zero, iu, iw, or_comm]
  unfold sqBVal
  by_cases h : u * w = 0
  · simp only [h, ip.1 h, ↓reduceIte]
  · have h' : ¬ u' * w' = 0 := fun h' ↦ h (ip.2 h')
    have hu0 : u ≠ 0 := left_ne_zero_of_mul h
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h
    have eu : w' = d * u / r := by rw [eq_div_iff hr]; linear_combination -hu
    have ew : u' = d * w / s'' := by rw [eq_div_iff hs'']; linear_combination -hw
    have e : s'' ^ 4 / (t * r ^ 4) * u' ^ 4 / w' ^ 4 = (t * u ^ 4 / w ^ 4)⁻¹ := by
      rw [eu, ew]
      field_simp
    simp only [h, h', e, inv_inv, ↓reduceIte]
    ring

/-- The affine case: `sqInv` of `L(α, β, δ)` at `M` and of the translated form at `M'`. -/
private theorem sqInv_L_affine {α β δ d s r s' u v w z u' v' w' z' : K} (hd : d ≠ 0)
    (hs : s ≠ 0) (hs' : s' ≠ 0) (hu : d * u = s * u' + r * w') (hw : d * w = s' * w') :
    sqInv (L α β δ) (u, v, w, z) =
      sqInv (L α β ((δ * s' - r * (1 - α) * (1 - β)) / s)) (u', v', w', z') := by
  have iw := iff_zero_of_mul hd hs' hw
  have hδ : s * ((δ * s' - r * (1 - α) * (1 - β)) / s) = δ * s' - r * ((1 - α) * (1 - β)) := by
    field_simp
  simp only [sqInv]
  by_cases hw0 : w = 0
  · have hw0' : w' = 0 := iw.1 hw0
    simp only [hw0, hw0', ↓reduceIte, Prod.mk.injEq, true_and, decide_eq_decide]
    refine and_congr_right fun hS ↦ not_congr ?_
    rw [hS, mul_zero, sub_zero] at hδ
    exact iff_zero_of_mul hs' hs (by rw [hδ, mul_comm])
  · have hw0' : w' ≠ 0 := fun h ↦ hw0 (iw.2 h)
    simp only [hw0, hw0', ↓reduceIte, Prod.mk.injEq, true_and, decide_eq_decide]
    refine not_congr (iff_zero_of_mul hd hs ?_)
    linear_combination δ * hw - (1 - α) * (1 - β) * hu - w' * hδ

private theorem C_mul_affQuad {α β δ κ₁ : K} {k : CACKind K} (hk : k ≠ L α β δ) (hκ₁ : κ₁ ≠ 0)
    (h : k.poly = C κ₁ * affQuad α β (-(α * β)) δ) : False :=
  hk (eq_of_C_mul_eq (k' := L α β δ) one_ne_zero hκ₁ (by rw [C_1, one_mul]; exact h)).1

/-- The core invariance with the relative datum `Σ = (s, r, s'', s')` already formed. -/
private theorem core_aux {k k' : CACKind K} (hk : k.Valid) (hk' : k'.Valid)
    {s r s'' s' d κ₀ u v w z u' v' w' z' : K} (hS0 : s * s' - r * s'' ≠ 0) (hd : d ≠ 0)
    (hκ₀ : κ₀ ≠ 0) (hM' : u' * z' - v' * w' ≠ 0)
    (E : mobPull4 k.poly s r s'' s' = C κ₀ * k'.poly)
    (hu : d * u = s * u' + r * w') (hw : d * w = s'' * u' + s' * w') :
    sqInv k (u, v, w, z) = sqInv k' (u', v', w', z') := by
  have hM'0 : ¬ (u' = 0 ∧ w' = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hM' (by ring)
  have LM := list_move_of_mobPull4 (cacNormalForm_poly hk) (cacNormalForm_poly hk') hS0 hκ₀ E
  cases k with
  | L α β δ =>
    have hs'' : s'' = 0 := by
      rcases LM with ⟨-, h⟩ | ⟨rfl, rfl⟩ | ⟨h, -, -⟩
      · exact h
      · have hr : r ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
        have hs'' : s'' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
        exact absurd E (not_inv_affQuad α β δ hr hs'' κ₀ (cacNormalForm_poly hk'))
      · exact h
    subst hs''
    have hs : s ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
    have hs' : s' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
    have E' : mobPull4 (affQuad α β (-(α * β)) δ) s r 0 s' = C κ₀ * k'.poly := E
    rw [mobPull4_affQuad_affine α β δ hs r s'] at E'
    obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := L α β ((δ * s' - r * (1 - α) * (1 - β)) / s))
      (mul_ne_zero hs (pow_ne_zero 3 hs')) hκ₀ E'
    exact sqInv_L_affine hd hs hs' hu (by linear_combination hw)
  | A t =>
    rcases LM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨κ₁, α, β, δ, hκ₁, hL⟩, -⟩
    · have hs : s ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have hs' : s' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have E' : mobPull4 (monoQuadA t) s 0 0 s' = C κ₀ * k'.poly := E
      rw [mobPull4_monoQuadA_scale] at E'
      obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := A t)
        (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hs')) hκ₀ E'
      have iu := iff_zero_of_mul (a := u) (b := u') hd hs (by linear_combination hu)
      have iw := iff_zero_of_mul (a := w) (b := w') hd hs' (by linear_combination hw)
      simp only [sqInv, decide_pole iu iw, sqBinVal_congr t iu iw]
    · have hr : r ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have hs'' : s'' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have E' : mobPull4 (monoQuadA t) 0 r s'' 0 = C κ₀ * k'.poly := E
      rw [mobPull4_monoQuadA_inv hk] at E'
      obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := A t⁻¹)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hk) (pow_ne_zero 2 hr)) (pow_ne_zero 2 hs''))
        hκ₀ E'
      have iu := iff_zero_of_mul (a := u) (b := w') hd hr (by linear_combination hu)
      have iw := iff_zero_of_mul (a := w) (b := u') hd hs'' (by linear_combination hw)
      simp only [sqInv, decide_pole_inv iw iu, sqBinVal_inv iw iu hM'0]
    · exact (C_mul_affQuad (by simp) hκ₁ hL).elim
  | B t =>
    rcases LM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨κ₁, α, β, δ, hκ₁, hL⟩, -⟩
    · have hs : s ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have hs' : s' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have E' : mobPull4 (monoQuadB t) s 0 0 s' = C κ₀ * k'.poly := E
      rw [mobPull4_monoQuadB_scale t s hs'] at E'
      obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := B (t * s ^ 4 / s' ^ 4)) (pow_ne_zero 4 hs') hκ₀ E'
      have iu := iff_zero_of_mul (a := u) (b := u') hd hs (by linear_combination hu)
      have iw := iff_zero_of_mul (a := w) (b := w') hd hs' (by linear_combination hw)
      simp only [sqInv, decide_pole iu iw,
        sqBVal_scale t (u := u) (w := w) (u' := u') (w' := w') hd hs hs'
          (by linear_combination hu) (by linear_combination hw)]
    · have hr : r ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have hs'' : s'' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have E' : mobPull4 (monoQuadB t) 0 r s'' 0 = C κ₀ * k'.poly := E
      rw [mobPull4_monoQuadB_inv hk hr] at E'
      obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := B (s'' ^ 4 / (t * r ^ 4)))
        (mul_ne_zero hk (pow_ne_zero 4 hr)) hκ₀ E'
      have iu := iff_zero_of_mul (a := u) (b := w') hd hr (by linear_combination hu)
      have iw := iff_zero_of_mul (a := w) (b := u') hd hs'' (by linear_combination hw)
      simp only [sqInv, decide_pole_inv iw iu,
        sqBVal_inv (u := u) (w := w) (u' := u') (w' := w') hk hd hr hs''
          (by linear_combination hu) (by linear_combination hw)]
    · exact (C_mul_affQuad (by simp) hκ₁ hL).elim
  | Cq t =>
    rcases LM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨κ₁, α, β, δ, hκ₁, hL⟩, -⟩
    · have hs : s ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have hs' : s' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have E' : mobPull4 (monoQuadC t) s 0 0 s' = C κ₀ * k'.poly := E
      rw [mobPull4_monoQuadC_scale] at E'
      obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := Cq t)
        (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hs')) hκ₀ E'
      have iu := iff_zero_of_mul (a := u) (b := u') hd hs (by linear_combination hu)
      have iw := iff_zero_of_mul (a := w) (b := w') hd hs' (by linear_combination hw)
      simp only [sqInv, decide_pole iu iw, sqBinVal_congr t iu iw]
    · have hr : r ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have hs'' : s'' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have E' : mobPull4 (monoQuadC t) 0 r s'' 0 = C κ₀ * k'.poly := E
      rw [mobPull4_monoQuadC_inv hk] at E'
      obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := Cq t⁻¹)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hk) (pow_ne_zero 2 hr)) (pow_ne_zero 2 hs''))
        hκ₀ E'
      have iu := iff_zero_of_mul (a := u) (b := w') hd hr (by linear_combination hu)
      have iw := iff_zero_of_mul (a := w) (b := u') hd hs'' (by linear_combination hw)
      simp only [sqInv, decide_pole_inv iw iu, sqBinVal_inv iw iu hM'0]
    · exact (C_mul_affQuad (by simp) hκ₁ hL).elim
  | Dq t =>
    rcases LM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨κ₁, α, β, δ, hκ₁, hL⟩, -⟩
    · have hs : s ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have hs' : s' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have E' : mobPull4 (monoQuadD t) s 0 0 s' = C κ₀ * k'.poly := E
      rw [mobPull4_monoQuadD_scale] at E'
      obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := Dq t)
        (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hs')) hκ₀ E'
      have iu := iff_zero_of_mul (a := u) (b := u') hd hs (by linear_combination hu)
      have iw := iff_zero_of_mul (a := w) (b := w') hd hs' (by linear_combination hw)
      simp only [sqInv, decide_pole iu iw, sqBinVal_congr t iu iw]
    · have hr : r ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have hs'' : s'' ≠ 0 := fun h ↦ hS0 (by rw [h]; ring)
      have E' : mobPull4 (monoQuadD t) 0 r s'' 0 = C κ₀ * k'.poly := E
      rw [mobPull4_monoQuadD_inv hk] at E'
      obtain ⟨rfl, -⟩ := eq_of_C_mul_eq (k := Dq t⁻¹)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hk) (pow_ne_zero 2 hr)) (pow_ne_zero 2 hs''))
        hκ₀ E'
      have iu := iff_zero_of_mul (a := u) (b := w') hd hr (by linear_combination hu)
      have iw := iff_zero_of_mul (a := w) (b := u') hd hs'' (by linear_combination hw)
      simp only [sqInv, decide_pole_inv iw iu, sqBinVal_inv iw iu hM'0]
    · exact (C_mul_affQuad (by simp) hκ₁ hL).elim

/-- **Core invariance** (thm:sqi_core, any field): if `k, k'` are valid, `det M, det M' ≠ 0`,
`κ ≠ 0` and `mobPull4 k.poly M = κ · mobPull4 k'.poly M'`, then `sqInv k M = sqInv k' M'`. A
statement on leaf data only; no classification, not the twist, not O2, no BHCC.
Project-local. -/
theorem sqInv_eq_of_mobPull4_eq {k k' : CACKind K} (hk : k.Valid) (hk' : k'.Valid)
    {u v w z u' v' w' z' κ : K} (hM : u * z - v * w ≠ 0) (hM' : u' * z' - v' * w' ≠ 0)
    (hκ : κ ≠ 0) (h : mobPull4 k.poly u v w z = C κ * mobPull4 k'.poly u' v' w' z') :
    sqInv k (u, v, w, z) = sqInv k' (u', v', w', z') := by
  have hq := cacNormalForm_degreeOf (cacNormalForm_poly hk)
  have hq' := cacNormalForm_degreeOf (cacNormalForm_poly hk')
  have e : mobPull4 (mobPull4 k.poly u v w z) z' (-v') (-w') u' =
      mobPull4 (C κ * mobPull4 k'.poly u' v' w' z') z' (-v') (-w') u' := by rw [h]
  rw [mobPull4_mobPull4 hq, mobPull4_C_mul, mobPull4_mobPull4_inv_any hq', ← mul_assoc,
    ← C_mul] at e
  refine core_aux hk hk' ?_ hM' (mul_ne_zero hκ (pow_ne_zero 4 hM')) hM' e ?_ ?_
  · intro h0
    exact mul_ne_zero hM hM' (by linear_combination h0)
  · ring
  · ring

end Core

/-! ## Project-local Mathlib supplement — the twist-free declared relation -/

section NT

/-- **One twist-free declared step**: `U0DeclStep` without the checkerboard twist (a scalar, a
witnessed common Möbius map, or the reversal `ρ`). Project-local; not the declared relation. -/
def U0DeclStepNT (Q Q' : (Fin 8 → K) → K) : Prop :=
  MultiAffine Q ∧ MultiAffine Q' ∧
    ((∃ κ : K, κ ≠ 0 ∧ Q' = fun f ↦ κ * Q f) ∨
      (∃ a b c d : K, a * d - b * c ≠ 0 ∧ GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q') ∧
        ∃ v, MobiusPoleWitness Q a c v) ∨
      (Q' = fun f ↦ Q (f ∘ Symmetry.gen 2)))

/-- **The twist-free declared relation**: the equivalence relation generated by `U0DeclStepNT`.
Project-local. -/
def U0DeclEquivNT : ((Fin 8 → K) → K) → ((Fin 8 → K) → K) → Prop :=
  Relation.EqvGen U0DeclStepNT

/-- **A twist-free step is a declared step**. Project-local. -/
theorem u0DeclStep_of_NT {Q Q' : (Fin 8 → K) → K} (h : U0DeclStepNT Q Q') : U0DeclStep Q Q' := by
  obtain ⟨h1, h2, h3 | h3 | h3⟩ := h
  · exact ⟨h1, h2, Or.inl h3⟩
  · exact ⟨h1, h2, Or.inr (Or.inl h3)⟩
  · exact ⟨h1, h2, Or.inr (Or.inr (Or.inl h3))⟩

/-- **The twist-free relation is contained in the declared relation**. Project-local. -/
theorem u0DeclEquiv_of_NT {Q Q' : (Fin 8 → K) → K} (h : U0DeclEquivNT Q Q') :
    U0DeclEquiv Q Q' := by
  induction h with
  | rel x y hs => exact Relation.EqvGen.rel _ _ (u0DeclStep_of_NT hs)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Twist-free steps are common orbits** (lem:sqi_nt_orbit, infinite `K`). Project-local. -/
theorem comOrbit_of_u0DeclStepNT [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') (h : U0DeclStepNT (evalP P) (evalP P')) : ComOrbit P P' := by
  have hg1 : gdet ((1, 0, 0, 1) : K × K × K × K) ≠ 0 := by simp [gdet]
  obtain ⟨-, -, hκ | hg | hr⟩ := h
  · obtain ⟨κ, hκ0, hκ⟩ := hκ
    have e : P' = C κ * P := MvPolynomial.funext fun x ↦ by
      have := congrFun hκ x
      simpa [evalP] using this
    refine ⟨κ, hκ0, false, (1, 0, 0, 1), hg1, ?_⟩
    rw [e, Bool.cond_false, cubePull_id hP]
  · obtain ⟨a, b, c, d, hΔ, hg, -⟩ := hg
    refine ⟨1, one_ne_zero, false, (a, b, c, d), hΔ, ?_⟩
    rw [eq_cubePull_of_gaugeRelG hP hP' hg, C_1, one_mul, Bool.cond_false]
  · refine ⟨1, one_ne_zero, true, (1, 0, 0, 1), hg1, ?_⟩
    rw [Bool.cond_true, cubePull_id (polyMA_rename_gen_two hP), C_1, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun (hr.trans (evalP_rename_gen_two P)) x

/-- **Twist-free chains are common orbits** (lem:sqi_nt_orbit, infinite `K`): a multi-affine
`P'` whose evaluation is twist-free equivalent to that of a multi-affine `R₀` lies in the common
orbit of `R₀` (`P'` need not be assumed multi-affine). Project-local. -/
theorem comOrbit_of_u0DeclEquivNT [Infinite K] {R₀ P' : MvPolynomial (Fin 8) K}
    (hR₀ : PolyMA R₀) (h : U0DeclEquivNT (evalP R₀) (evalP P')) : ComOrbit R₀ P' := by
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦ ∃ P, PolyMA P ∧ evalP P = Q ∧ ComOrbit R₀ P
  have key : ∀ Q Q', U0DeclEquivNT Q Q' → (Φ Q ↔ Φ Q') := by
    intro Q Q' hQ
    induction hQ with
    | rel x y hs =>
      obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
      obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
      have hc := comOrbit_of_u0DeclStepNT hP₁ hP₂ hs
      constructor
      · rintro ⟨P, hP, hPx, hRP⟩
        have e : P = P₁ := MvPolynomial.funext fun f ↦ congrFun hPx f
        subst e
        exact ⟨P₂, hP₂, rfl, comOrbit_trans hR₀ hRP hc⟩
      · rintro ⟨P, hP, hPy, hRP⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        exact ⟨P₁, hP₁, rfl, comOrbit_trans hR₀ hRP (comOrbit_symm hP₁ hc)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨P'', -, he, hc⟩ := (key _ _ h).mp ⟨R₀, hR₀, rfl, comOrbit_refl hR₀⟩
  have e : P'' = P' := MvPolynomial.funext fun f ↦ congrFun he f
  exact e ▸ hc

end NT

/-! ## Project-local Mathlib supplement — the forward theorem -/

section Forward

/-- The slot swap of a valid kind is valid. -/
theorem CACKind.valid_swap {k : CACKind K} (hk : k.Valid) : k.swap.Valid := by
  cases k with
  | L α β δ => exact ⟨hk.2, hk.1⟩
  | A t => exact hk
  | B t => exact hk
  | Cq t => exact hk
  | Dq t => exact hk

private theorem polyMA_outerSqPoly (e : Bool) {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) : PolyMA (outerSqPoly e q) := by
  have h := polyMA_cubePull (outerSqPoly e q) (fun _ ↦ ((1 : K), (0 : K), (0 : K), (1 : K)))
  rwa [cubePull_affine_outerSqPoly, mobPull4_one_zero_zero_one hq, one_pow, C_1, one_mul] at h

private theorem C_mul_outerSqPoly (e : Bool) (c : K) (q : MvPolynomial (Fin 4) K) :
    C c * outerSqPoly e q = outerSqPoly e (C c * q) := by
  simp [outerSqPoly]

private theorem quadSwap12_C_mul (c : K) (q : MvPolynomial (Fin 4) K) :
    quadSwap12 (C c * q) = C c * quadSwap12 q := by
  simp [quadSwap12]

/-- **Forward invariance, twist-free** (thm:sqi_forward, infinite `K`; no `CharZero`, no
algebraic closure): if two content-free outer square leaves
`κ · outerSqPoly e (mobPull4 k.poly M)` and `κ' · outerSqPoly e' (mobPull4 k'.poly M')` (valid
kinds, `det M, det M' ≠ 0`, `κ, κ' ≠ 0`, every variable occurring in `mobPull4 k'.poly M'`) are
equivalent under the twist-free declared relation, their invariants agree. Invariance under the
twist-free relation only; not the twist (2b), not `u = 2`, not `A`, no classification, not O2, no
BHCC. Project-local. -/
theorem sqInvCube_eq_of_u0DeclEquivNT [Infinite K] {k k' : CACKind K} (hk : k.Valid)
    (hk' : k'.Valid) {u v w z u' v' w' z' κ κ' : K} (hM : u * z - v * w ≠ 0)
    (hM' : u' * z' - v' * w' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) {e e' : Bool}
    (hvars : ∀ i : Fin 4, i ∈ (mobPull4 k'.poly u' v' w' z').vars)
    (h : U0DeclEquivNT (evalP (C κ * outerSqPoly e (mobPull4 k.poly u v w z)))
      (evalP (C κ' * outerSqPoly e' (mobPull4 k'.poly u' v' w' z')))) :
    sqInvCube e' k' (u', v', w', z') = sqInvCube e k (u, v, w, z) := by
  rw [C_mul_outerSqPoly, C_mul_outerSqPoly] at h
  have hq : ∀ i, (C κ * mobPull4 k.poly u v w z).degreeOf i ≤ 1 := fun i ↦
    (degreeOf_C_mul_le _ _ _).trans (mobPull4_degreeOf_le _ _ _ _ _ i)
  obtain ⟨κ₁, hκ₁, s, g, hg, hE⟩ := comOrbit_of_u0DeclEquivNT (polyMA_outerSqPoly e hq) h
  have hq'v : ∀ i, i ∈ (C κ' * mobPull4 k'.poly u' v' w' z').vars := fun i ↦ by
    rw [vars_C_mul κ' hκ']; exact hvars i
  obtain ⟨hg3, rfl, hE'⟩ := affine_of_comOrbit_outerSqPoly (κ := κ₁) (κ' := 1) hq'v one_ne_zero
    (by rw [C_1, one_mul]; exact hE)
  obtain ⟨g1, g2, g3, g4⟩ := g
  simp only at hg3 hE'
  subst hg3
  have hg' : g1 * g4 ≠ 0 := by simpa [gdet] using hg
  have hg1 : g1 ≠ 0 := left_ne_zero_of_mul hg'
  have hg4 : g4 ≠ 0 := right_ne_zero_of_mul hg'
  set k₁ := cond s k.swap k with hk₁
  have hk₁v : k₁.Valid := by cases s <;> simp [hk₁, hk, CACKind.valid_swap hk]
  have hcond : cond s (quadSwap12 (C κ * mobPull4 k.poly u v w z)) (C κ * mobPull4 k.poly u v w z) =
      C κ * mobPull4 k₁.poly u v w z := by
    cases s
    · rfl
    · simp only [Bool.cond_true, hk₁, quadSwap12_C_mul, quadSwap12_mobPull4, quadSwap12_poly]
  have hq₁ := cacNormalForm_degreeOf (cacNormalForm_poly hk₁v)
  rw [hcond, mobPull4_C_mul, mobPull4_mobPull4 hq₁, C_1, one_mul] at hE'
  have hc : κ₁ * g4 ^ 4 * κ ≠ 0 := mul_ne_zero (mul_ne_zero hκ₁ (pow_ne_zero 4 hg4)) hκ
  have hE2 : mobPull4 k₁.poly (u * g1 + v * 0) (u * g2 + v * g4) (w * g1 + z * 0)
      (w * g2 + z * g4) = C (κ' / (κ₁ * g4 ^ 4 * κ)) * mobPull4 k'.poly u' v' w' z' := by
    rw [div_eq_inv_mul, C_mul, mul_assoc, hE', ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
      show (κ₁ * g4 ^ 4 * κ)⁻¹ * (κ₁ * g4 ^ 4) * κ = 1 by field_simp, C_1, one_mul]
  have key := sqInv_eq_of_mobPull4_eq hk₁v hk'
    (by intro h0; exact mul_ne_zero hM hg' (by linear_combination h0)) hM'
    (div_ne_zero hκ' hc) hE2
  simp only [mul_zero, add_zero] at key
  rw [sqInv_affine k₁ u v w z hg1] at key
  unfold sqInvCube
  rw [hk₁] at key
  cases s <;> cases e <;> simp [sqInv_swap, ← key, swapInv_swapInv]

end Forward

end

end IntegrableSystems.CubeType
