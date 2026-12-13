module

public import IntegrableSystems.Classification.BollReversalOpen
public import IntegrableSystems.Classification.CubeTypeN2CACFixed

/-!
# Common-Möbius transport of single-equation consistency (S3.N2-mob)

Blueprint chapter `Classification_CubeTypeN2CACMobius`.

* `mobMap u v w z y = (u y + v) / (w y + z)`; `mobMap_injOn`, `mobPull4_degreeOf_le`.
* `eval_mobPull4_of_ne`, `eval_mobPull4_slot3`: evaluation of the common pullback
  `q' = mobPull4 q u v w z` of a multi-affine `q`.
* `q4Slope_mobPull4`, `q4Solve_mobPull4`: one face; `single_mobPull4_tops`: the Möbius map
  carries the lower values and the three tops of `single q'` at `y` to those of `single q` at
  `m ∘ y`, at a datum regular for both systems.
* `single_mobPull4_consistent` (`Infinite K`): if `single q` is consistent and `single q'` has a
  regular datum, then `single q'` is consistent.
* `mobPull4_mobPull4_inv` (any field, `Δ = u z - v w ≠ 0`): the inverse pullback by
  `(z, -v, -w, u)` returns `C (Δ⁴) * q`; `single_mobPull4_consistent_iff` (`Infinite K`): with
  regular data for both systems, `single q'` is consistent iff `single q` is.

Scope: transport with an explicit regular-datum hypothesis on the pulled system. Unrestricted
transport is false (`q = X₃`, `m = 1/y` gives `q' = X₀X₁X₂`, which has no regular datum). No
tetrahedron transport; not a classification (no N2, O2 or CAC result); BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — common Möbius pullbacks -/

/-- The Möbius value map `y ↦ (u y + v) / (w y + z)` (Lean division; only used where
`w y + z ≠ 0`). Project-local (common-Möbius transport). -/
def mobMap (u v w z y : K) : K := (u * y + v) / (w * y + z)

/-- A Möbius map with nonzero determinant is injective off its pole. Project-local. -/
theorem mobMap_injOn {u v w z : K} (hdet : u * z - v * w ≠ 0) {s t : K} (hs : w * s + z ≠ 0)
    (ht : w * t + z ≠ 0) (h : mobMap u v w z s = mobMap u v w z t) : s = t := by
  rw [mobMap, mobMap, div_eq_div_iff hs ht] at h
  have e : (u * z - v * w) * (s - t) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hdet)

private theorem degreeOf_lin_le (a b : K) (i j : Fin 4) :
    (C a * X j + C b : MvPolynomial (Fin 4) K).degreeOf i ≤ if j = i then 1 else 0 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans ?_) ?_)
  · rw [degreeOf_X]
    split_ifs <;> simp_all
  · rw [degreeOf_C]
    exact Nat.zero_le _

/-- The common Möbius pullback is multi-affine. Project-local (common-Möbius transport). -/
theorem mobPull4_degreeOf_le (q : MvPolynomial (Fin 4) K) (u v w z : K) (i : Fin 4) :
    (mobPull4 q u v w z).degreeOf i ≤ 1 := by
  unfold mobPull4 quadPull
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [mul_assoc]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le _ _ _).trans ?_)
  refine (add_le_add (degreeOf_prod_le _ _ _) (degreeOf_prod_le _ _ _)).trans ?_
  refine (add_le_add (Finset.sum_le_sum fun j _ ↦ degreeOf_lin_le u v i j)
    (Finset.sum_le_sum fun j _ ↦ degreeOf_lin_le w z i j)).trans ?_
  rw [Finset.sum_add_sum_compl, Finset.sum_ite_eq']
  simp

/-- The homogeneous form `∑_S q_S ∏_{i∈S} aᵢ ∏_{i∉S} bᵢ`. -/
private def homForm (q : MvPolynomial (Fin 4) K) (a b : Fin 4 → K) : K :=
  ∑ S : Finset (Fin 4),
    q.coeff (Multiaffine.squarefreeExponent S) * (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i

private theorem eval_mobPull4_homForm (q : MvPolynomial (Fin 4) K) (u v w z : K)
    (y : Fin 4 → K) :
    eval y (mobPull4 q u v w z) = homForm q (fun i ↦ u * y i + v) (fun i ↦ w * y i + z) := by
  simp [mobPull4, quadPull, homForm, map_sum, map_prod]

private theorem homForm_of_ne {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (a b : Fin 4 → K) (hb : ∀ i, b i ≠ 0) :
    homForm q a b = (∏ i, b i) * eval (fun i ↦ a i / b i) q := by
  conv_rhs => rw [← Multiaffine.polynomial_recover q hq]
  rw [Multiaffine.eval_polynomial, Multiaffine.residual, Finset.mul_sum, homForm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Multiaffine.monomial, Multiaffine.recover]
  have e : ∏ i ∈ S, a i = (∏ i ∈ S, (a i / b i)) * ∏ i ∈ S, b i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (div_mul_cancel₀ _ (hb i)).symm
  rw [e, ← Finset.prod_mul_prod_compl S b]
  ring

private theorem homForm_slot (q : MvPolynomial (Fin 4) K) (a b : Fin 4 → K) (j : Fin 4) :
    homForm q a b = a j * homForm q (Function.update a j 1) (Function.update b j 0) +
      b j * homForm q (Function.update a j 0) (Function.update b j 1) := by
  simp only [homForm, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases h : j ∈ S
  · have h' : j ∉ Sᶜ := by simpa using h
    rw [Finset.prod_update_of_mem h, Finset.prod_update_of_mem h,
      Finset.prod_update_of_notMem h', Finset.prod_update_of_notMem h',
      ← Finset.mul_prod_erase S a h, Finset.sdiff_singleton_eq_erase]
    ring
  · have h' : j ∈ Sᶜ := by simpa using h
    rw [Finset.prod_update_of_notMem h, Finset.prod_update_of_notMem h,
      Finset.prod_update_of_mem h', Finset.prod_update_of_mem h',
      ← Finset.mul_prod_erase Sᶜ b h', Finset.sdiff_singleton_eq_erase]
    ring

/-- Off the pole, the common pullback of a multi-affine `q` evaluates to
`∏ᵢ (w yᵢ + z) · q(m ∘ y)`. Project-local (common-Möbius transport). -/
theorem eval_mobPull4_of_ne {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z : K} {y : Fin 4 → K} (hy : ∀ i, w * y i + z ≠ 0) :
    eval y (mobPull4 q u v w z) =
      (∏ i, (w * y i + z)) * eval (fun i ↦ mobMap u v w z (y i)) q := by
  rw [eval_mobPull4_homForm, homForm_of_ne hq _ _ hy]
  rfl

/-- The last slot of the common pullback, for every value `t` (including the pole):
`q'(y₀,y₁,y₂,t) = P · ((u t + v) A + (w t + z) B)`. Project-local (common-Möbius transport). -/
theorem eval_mobPull4_slot3 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z y₀ y₁ y₂ : K} (h₀ : w * y₀ + z ≠ 0) (h₁ : w * y₁ + z ≠ 0) (h₂ : w * y₂ + z ≠ 0)
    (t : K) :
    eval ![y₀, y₁, y₂, t] (mobPull4 q u v w z) =
      (w * y₀ + z) * (w * y₁ + z) * (w * y₂ + z) *
        ((u * t + v) * q4Slope q (mobMap u v w z y₀) (mobMap u v w z y₁) (mobMap u v w z y₂) +
          (w * t + z) *
            eval ![mobMap u v w z y₀, mobMap u v w z y₁, mobMap u v w z y₂, 0] q) := by
  set a : Fin 4 → K := fun i ↦ u * ![y₀, y₁, y₂, t] i + v with ha
  set b : Fin 4 → K := fun i ↦ w * ![y₀, y₁, y₂, t] i + z with hb
  have key : ∀ s : K, homForm q (Function.update a 3 s) (Function.update b 3 1) =
      (w * y₀ + z) * (w * y₁ + z) * (w * y₂ + z) *
        eval ![mobMap u v w z y₀, mobMap u v w z y₁, mobMap u v w z y₂, s] q := by
    intro s
    rw [homForm_of_ne hq]
    · congr 1
      · simp [Fin.prod_univ_four, b]
      · congr 2
        funext i
        fin_cases i <;> simp [a, b, mobMap]
    · intro i
      fin_cases i <;> simp [b, h₀, h₁, h₂]
  have h11 := homForm_slot q (Function.update a 3 1) (Function.update b 3 1) 3
  simp only [Function.update_idem, Function.update_self, one_mul] at h11
  have h10 : homForm q (Function.update a 3 1) (Function.update b 3 0) =
      (w * y₀ + z) * (w * y₁ + z) * (w * y₂ + z) *
        q4Slope q (mobMap u v w z y₀) (mobMap u v w z y₁) (mobMap u v w z y₂) := by
    rw [q4Slope, mul_sub, ← key, ← key]
    linear_combination -h11
  rw [eval_mobPull4_homForm, homForm_slot q _ _ 3, ← ha, ← hb, h10, key 0]
  have e3 : ![y₀, y₁, y₂, t] 3 = t := rfl
  rw [e3]
  ring

/-! ## One face and the tops -/

/-- The last-slot slope of the common pullback: `P · (u A + w B)`. Project-local. -/
theorem q4Slope_mobPull4 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z y₀ y₁ y₂ : K} (h₀ : w * y₀ + z ≠ 0) (h₁ : w * y₁ + z ≠ 0) (h₂ : w * y₂ + z ≠ 0) :
    q4Slope (mobPull4 q u v w z) y₀ y₁ y₂ =
      (w * y₀ + z) * (w * y₁ + z) * (w * y₂ + z) *
        (u * q4Slope q (mobMap u v w z y₀) (mobMap u v w z y₁) (mobMap u v w z y₂) +
          w * eval ![mobMap u v w z y₀, mobMap u v w z y₁, mobMap u v w z y₂, 0] q) := by
  rw [q4Slope, eval_mobPull4_slot3 hq h₀ h₁ h₂, eval_mobPull4_slot3 hq h₀ h₁ h₂]
  ring

/-- With both slopes nonzero, the solve of the common pullback lies off the pole and is carried
by the Möbius map to the solve of `q`. Project-local (common-Möbius transport). -/
theorem q4Solve_mobPull4 {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z y₀ y₁ y₂ : K} (hdet : u * z - v * w ≠ 0) (h₀ : w * y₀ + z ≠ 0)
    (h₁ : w * y₁ + z ≠ 0) (h₂ : w * y₂ + z ≠ 0)
    (hA : q4Slope q (mobMap u v w z y₀) (mobMap u v w z y₁) (mobMap u v w z y₂) ≠ 0)
    (hA' : q4Slope (mobPull4 q u v w z) y₀ y₁ y₂ ≠ 0) :
    w * q4Solve (mobPull4 q u v w z) y₀ y₁ y₂ + z ≠ 0 ∧
      mobMap u v w z (q4Solve (mobPull4 q u v w z) y₀ y₁ y₂) =
        q4Solve q (mobMap u v w z y₀) (mobMap u v w z y₁) (mobMap u v w z y₂) := by
  set x' := q4Solve (mobPull4 q u v w z) y₀ y₁ y₂
  have h0 : eval ![y₀, y₁, y₂, x'] (mobPull4 q u v w z) = 0 :=
    (eval_q4_eq_zero_iff (mobPull4_degreeOf_le q u v w z) hA' x').2 rfl
  rw [eval_mobPull4_slot3 hq h₀ h₁ h₂] at h0
  have hP : (w * y₀ + z) * (w * y₁ + z) * (w * y₂ + z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h₀ h₁) h₂
  have h0' := (mul_eq_zero.1 h0).resolve_left hP
  have hl : w * x' + z ≠ 0 := by
    intro hl
    rw [hl, zero_mul, add_zero] at h0'
    have hu : u * x' + v ≠ 0 := by
      intro hu
      apply hdet
      linear_combination u * hl - w * hu
    exact (mul_ne_zero hu hA) h0'
  refine ⟨hl, ?_⟩
  rw [mobMap, q4Solve, div_eq_div_iff hl hA]
  linear_combination h0'

private theorem single_mobPull4_lower {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z : K} (hdet : u * z - v * w ≠ 0) {y : Fin 4 → K} (hy : ∀ i, w * y i + z ≠ 0)
    (hx : (BollSystem.single q).Regular (fun i ↦ mobMap u v w z (y i)))
    (hy' : (BollSystem.single (mobPull4 q u v w z)).Regular y) :
    (w * (BollSystem.single (mobPull4 q u v w z)).x₁₂ y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₁₂ y) =
          (BollSystem.single q).x₁₂ (fun i ↦ mobMap u v w z (y i))) ∧
      (w * (BollSystem.single (mobPull4 q u v w z)).x₁₃ y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₁₃ y) =
          (BollSystem.single q).x₁₃ (fun i ↦ mobMap u v w z (y i))) ∧
      (w * (BollSystem.single (mobPull4 q u v w z)).x₂₃ y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₂₃ y) =
          (BollSystem.single q).x₂₃ (fun i ↦ mobMap u v w z (y i))) :=
  ⟨q4Solve_mobPull4 hq hdet (hy 0) (hy 1) (hy 2) hx.1 hy'.1,
    q4Solve_mobPull4 hq hdet (hy 0) (hy 1) (hy 3) hx.2.2.1 hy'.2.2.1,
    q4Solve_mobPull4 hq hdet (hy 0) (hy 2) (hy 3) hx.2.1 hy'.2.1⟩

/-- **Transport at one datum.** At a datum `y` off the pole, regular for `single q'` and with
`m ∘ y` regular for `single q`, the three tops of `single q'` lie off the pole and are carried
by `m` to the tops of `single q` at `m ∘ y`. Project-local (common-Möbius transport). -/
theorem single_mobPull4_tops {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z : K} (hdet : u * z - v * w ≠ 0) {y : Fin 4 → K} (hy : ∀ i, w * y i + z ≠ 0)
    (hx : (BollSystem.single q).Regular (fun i ↦ mobMap u v w z (y i)))
    (hy' : (BollSystem.single (mobPull4 q u v w z)).Regular y) :
    (w * (BollSystem.single (mobPull4 q u v w z)).topA y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).topA y) =
          (BollSystem.single q).topA (fun i ↦ mobMap u v w z (y i))) ∧
      (w * (BollSystem.single (mobPull4 q u v w z)).topB y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).topB y) =
          (BollSystem.single q).topB (fun i ↦ mobMap u v w z (y i))) ∧
      (w * (BollSystem.single (mobPull4 q u v w z)).topC y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).topC y) =
          (BollSystem.single q).topC (fun i ↦ mobMap u v w z (y i))) := by
  obtain ⟨l12, l13, l23⟩ := single_mobPull4_lower hq hdet hy hx hy'
  refine ⟨?_, ?_, ?_⟩
  · have hA : q4Slope q (mobMap u v w z (y 3))
        (mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₁₃ y))
        (mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₂₃ y)) ≠ 0 := by
      rw [l13.2, l23.2]
      exact hx.2.2.2.1
    obtain ⟨h1, h2⟩ := q4Solve_mobPull4 hq hdet (hy 3) l13.1 l23.1 hA hy'.2.2.2.1
    refine ⟨h1, h2.trans ?_⟩
    rw [l13.2, l23.2]
    rfl
  · have hA : q4Slope q (mobMap u v w z (y 1))
        (mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₁₂ y))
        (mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₁₃ y)) ≠ 0 := by
      rw [l12.2, l13.2]
      exact hx.2.2.2.2.1
    obtain ⟨h1, h2⟩ := q4Solve_mobPull4 hq hdet (hy 1) l12.1 l13.1 hA hy'.2.2.2.2.1
    refine ⟨h1, h2.trans ?_⟩
    rw [l12.2, l13.2]
    rfl
  · have hA : q4Slope q (mobMap u v w z (y 2))
        (mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₁₂ y))
        (mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₂₃ y)) ≠ 0 := by
      rw [l12.2, l23.2]
      exact hx.2.2.2.2.2
    obtain ⟨h1, h2⟩ := q4Solve_mobPull4 hq hdet (hy 2) l12.1 l23.1 hA hy'.2.2.2.2.2
    refine ⟨h1, h2.trans ?_⟩
    rw [l12.2, l23.2]
    rfl

/-! ## Transport of consistency -/

private theorem lin_sub_ne_zero {u v w z : K} (hdet : u * z - v * w ≠ 0) (i : Fin 4) :
    (C u - C w * X i : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have e0 := congrArg (eval 0) h
  have e1 := congrArg (eval fun _ ↦ (1 : K)) h
  simp only [map_sub, map_mul, eval_C, eval_X, map_zero, Pi.zero_apply, mul_zero, sub_zero,
    mul_one] at e0 e1
  apply hdet
  rw [e0, zero_sub, neg_eq_zero] at e1
  rw [e0, e1]
  ring

private theorem ratAt_mobMap {u v w z : K} {y₀ : Fin 4 → K} (i : Fin 4)
    (h : w * y₀ i + z ≠ 0) : RatAt y₀ (fun p ↦ mobMap u v w z (p i)) :=
  (((ratAt_const y₀ u).mul (ratAt_coord y₀ i)).add (ratAt_const y₀ v)).div
    (((ratAt_const y₀ w).mul (ratAt_coord y₀ i)).add (ratAt_const y₀ z)) h

/-- **Transport of consistency.** Over an infinite field, if `q` is multi-affine, the Möbius map
has nonzero determinant, `single q` is consistent and `single q'` (`q' = mobPull4 q u v w z`)
has a regular datum, then `single q'` is consistent. The regular-datum hypothesis cannot be
dropped (`q = X₃`, `m = 1/y`). Project-local (common-Möbius transport). -/
theorem single_mobPull4_consistent [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {u v w z : K} (hdet : u * z - v * w ≠ 0)
    (hc : (BollSystem.single q).Consistent)
    (hreg : ∃ d, (BollSystem.single (mobPull4 q u v w z)).Regular d) :
    (BollSystem.single (mobPull4 q u v w z)).Consistent := by
  have hMA' : ∀ j i, ((BollSystem.single (mobPull4 q u v w z)).face j).degreeOf i ≤ 1 :=
    fun j i ↦ by rw [BollSystem.face_single]; exact mobPull4_degreeOf_le q u v w z i
  have hMA : ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 :=
    fun j i ↦ by rw [BollSystem.face_single]; exact hq i
  -- a good point `x` for `single q`, off the image of the pole
  set R := (BollSystem.single q).clrRegPoly with hRdef
  have hR : R ≠ 0 := BollSystem.clrRegPoly_ne_zero hMA hc.1
  have hH : R * ∏ i, (C u - C w * X i : MvPolynomial (Fin 4) K) ≠ 0 :=
    mul_ne_zero hR (Finset.prod_ne_zero_iff.2 fun i _ ↦ lin_sub_ne_zero hdet i)
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.2 hH
  rw [map_mul, map_prod] at hx
  have hxR : eval x R ≠ 0 := left_ne_zero_of_mul hx
  have hxi : ∀ i, u - w * x i ≠ 0 := fun i ↦ by
    have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ i)
    simpa using this
  set y₀ : Fin 4 → K := fun i ↦ (z * x i - v) / (u - w * x i) with hy₀
  have hl₀ : ∀ i, w * y₀ i + z ≠ 0 := fun i ↦ by
    have e : w * y₀ i + z = (u * z - v * w) / (u - w * x i) := by
      have h := hxi i
      simp only [hy₀]
      field_simp
      ring
    rw [e]
    exact div_ne_zero hdet (hxi i)
  have hm₀ : (fun i ↦ mobMap u v w z (y₀ i)) = x := by
    funext i
    rw [mobMap, div_eq_iff (hl₀ i)]
    have h : y₀ i * (u - w * x i) = z * x i - v := div_mul_cancel₀ _ (hxi i)
    linear_combination h
  -- a principal open of good points
  have hG : RatAt y₀ (fun p ↦ eval p (∏ i, (C w * X i + C z : MvPolynomial (Fin 4) K)) *
      eval (fun i ↦ mobMap u v w z (p i)) R) :=
    (ratAt_poly y₀ _).mul (RatAt.eval_comp R fun i ↦ ratAt_mobMap i (hl₀ i))
  have hG₀ : eval y₀ (∏ i, (C w * X i + C z : MvPolynomial (Fin 4) K)) *
      eval (fun i ↦ mobMap u v w z (y₀ i)) R ≠ 0 := by
    rw [hm₀, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_) hxR
    simpa using hl₀ i
  obtain ⟨HG, hHG₀, hHG⟩ := hG.exists_open_ne_zero hG₀
  have hHG0 : HG ≠ 0 := fun e ↦ hHG₀ (by rw [e, map_zero])
  have hF : (BollSystem.single (mobPull4 q u v w z)).clrRegPoly * HG ≠ 0 :=
    mul_ne_zero (BollSystem.clrRegPoly_ne_zero hMA' hreg) hHG0
  -- on the good locus the tops agree
  have key : ∀ p, eval p ((BollSystem.single (mobPull4 q u v w z)).clrRegPoly * HG) ≠ 0 →
      (BollSystem.single (mobPull4 q u v w z)).Regular p ∧
        (BollSystem.single (mobPull4 q u v w z)).topA p =
          (BollSystem.single (mobPull4 q u v w z)).topB p ∧
        (BollSystem.single (mobPull4 q u v w z)).topB p =
          (BollSystem.single (mobPull4 q u v w z)).topC p := by
    intro p hp
    rw [map_mul] at hp
    have hreg' := (BollSystem.regular_iff_eval_clrRegPoly_ne_zero hMA' p).2
      (left_ne_zero_of_mul hp)
    have hGp := hHG p (right_ne_zero_of_mul hp)
    have hlp : ∀ i, w * p i + z ≠ 0 := fun i ↦ by
      have := Finset.prod_ne_zero_iff.1 (by simpa [map_prod] using left_ne_zero_of_mul hGp) i
        (Finset.mem_univ i)
      simpa using this
    have hxp := (BollSystem.regular_iff_eval_clrRegPoly_ne_zero hMA _).2
      (right_ne_zero_of_mul hGp)
    obtain ⟨tA, tB, tC⟩ := single_mobPull4_tops hq hdet hlp hxp hreg'
    obtain ⟨e1, e2⟩ := hc.2 _ hxp
    exact ⟨hreg', mobMap_injOn hdet tA.1 tB.1 (tA.2.trans (e1.trans tB.2.symm)),
      mobMap_injOn hdet tB.1 tC.1 (tB.2.trans (e2.trans tC.2.symm))⟩
  refine (BollSystem.consistent_iff_clrCross hMA').2 ⟨hreg, ?_, ?_⟩
  · refine eq_zero_of_eval_eq_zero_on_nonzero_locus hF fun p hp ↦ ?_
    obtain ⟨hreg', e, -⟩ := key p hp
    obtain ⟨hSA, hSB, -, eA, eB, -⟩ := BollSystem.tops_eq_of_regular hMA' hreg'
    rw [eA, eB, div_eq_div_iff hSA hSB] at e
    rw [BollSystem.clrCrossAB, map_sub, map_mul, map_mul]
    linear_combination -e
  · refine eq_zero_of_eval_eq_zero_on_nonzero_locus hF fun p hp ↦ ?_
    obtain ⟨hreg', -, e⟩ := key p hp
    obtain ⟨-, hSB, hSC, -, eB, eC⟩ := BollSystem.tops_eq_of_regular hMA' hreg'
    rw [eB, eC, div_eq_div_iff hSB hSC] at e
    rw [BollSystem.clrCrossBC, map_sub, map_mul, map_mul]
    linear_combination -e

/-! ## The inverse pullback and the equivalence -/

private theorem degreeOf_map_le_one {L : Type*} [Field L] (φ : K →+* L)
    {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) (i : Fin 4) :
    (map φ q).degreeOf i ≤ 1 :=
  degreeOf_le_iff.2 fun m hm ↦ degreeOf_le_iff.1 (hq i) m (support_map_subset φ q hm)

private theorem mobPull4_map {L : Type*} [Field L] (φ : K →+* L) (q : MvPolynomial (Fin 4) K)
    (u v w z : K) :
    map φ (mobPull4 q u v w z) = mobPull4 (map φ q) (φ u) (φ v) (φ w) (φ z) := by
  simp [mobPull4, quadPull, map_sum, map_prod, coeff_map]

private theorem mobPull4_inv_of_infinite [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {u v w z : K} (hdet : u * z - v * w ≠ 0) :
    mobPull4 (mobPull4 q u v w z) z (-v) (-w) u = C ((u * z - v * w) ^ 4) * q := by
  rw [← sub_eq_zero]
  have hP : ∏ i : Fin 4, (C u - C w * X i : MvPolynomial (Fin 4) K) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ lin_sub_ne_zero hdet i
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hP fun y hy ↦ ?_
  rw [map_prod] at hy
  have hyi : ∀ i, u - w * y i ≠ 0 := fun i ↦ by
    simpa using Finset.prod_ne_zero_iff.1 hy i (Finset.mem_univ i)
  have h1 : ∀ i, -w * y i + u ≠ 0 := fun i ↦ by
    rw [neg_mul, neg_add_eq_sub]
    exact hyi i
  set y' : Fin 4 → K := fun i ↦ mobMap z (-v) (-w) u (y i) with hy'
  have h2 : ∀ i, w * y' i + z = (u * z - v * w) / (u - w * y i) := fun i ↦ by
    have h := hyi i
    rw [eq_div_iff h]
    simp only [hy', mobMap]
    rw [neg_mul, neg_add_eq_sub]
    field_simp
    ring
  have h2' : ∀ i, w * y' i + z ≠ 0 := fun i ↦ by
    rw [h2]
    exact div_ne_zero hdet (hyi i)
  have h3 : (fun i ↦ mobMap u v w z (y' i)) = y := by
    funext i
    have e : y' i * (u - w * y i) = z * y i - v := by
      simp only [hy', mobMap]
      rw [neg_mul, neg_add_eq_sub, ← sub_eq_add_neg]
      exact div_mul_cancel₀ _ (hyi i)
    rw [mobMap, div_eq_iff (h2' i)]
    linear_combination e
  rw [map_sub, eval_mobPull4_of_ne (mobPull4_degreeOf_le q u v w z) h1,
    eval_mobPull4_of_ne hq h2', h3, ← mul_assoc, ← Finset.prod_mul_distrib, map_mul, eval_C]
  have e : ∏ i, ((-w * y i + u) * (w * y' i + z)) = ∏ _i : Fin 4, (u * z - v * w) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [h2, neg_mul, neg_add_eq_sub, mul_div_cancel₀ _ (hyi i)]
  rw [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_self]

/-- **Inverse pullback.** For multi-affine `q` and nonzero determinant, pulling back by the
inverse map `(z, -v, -w, u)` returns `Δ⁴ q`, `Δ = u z - v w`, in every characteristic (proved
over the algebraic closure and pulled back along the injective coefficient map).
Project-local (common-Möbius transport). -/
theorem mobPull4_mobPull4_inv {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z : K} (hdet : u * z - v * w ≠ 0) :
    mobPull4 (mobPull4 q u v w z) z (-v) (-w) u = C ((u * z - v * w) ^ 4) * q := by
  set φ := algebraMap K (AlgebraicClosure K)
  apply map_injective φ φ.injective
  rw [map_mul, map_C, mobPull4_map, mobPull4_map, map_neg, map_neg, map_pow, map_sub, map_mul,
    map_mul]
  refine mobPull4_inv_of_infinite (degreeOf_map_le_one φ hq) ?_
  rw [← map_mul, ← map_mul, ← map_sub]
  exact (map_ne_zero φ).2 hdet

/-- **Transport is an equivalence on regular systems.** Over an infinite field, for multi-affine
`q` and nonzero determinant, if both `single q` and `single q'` have a regular datum, then
`single q'` is consistent iff `single q` is. Project-local (common-Möbius transport). -/
theorem single_mobPull4_consistent_iff [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {u v w z : K} (hdet : u * z - v * w ≠ 0)
    (hreg : ∃ d, (BollSystem.single (mobPull4 q u v w z)).Regular d)
    (hreg₀ : ∃ d, (BollSystem.single q).Regular d) :
    (BollSystem.single (mobPull4 q u v w z)).Consistent ↔ (BollSystem.single q).Consistent := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ single_mobPull4_consistent hq hdet hc hreg⟩
  have hΔ : (u * z - v * w) ^ 4 ≠ 0 := pow_ne_zero 4 hdet
  have hdet' : z * u - -v * -w ≠ 0 := by
    have e : z * u - -v * -w = u * z - v * w := by ring
    rw [e]
    exact hdet
  have hinv := mobPull4_mobPull4_inv hq hdet
  have hreg' : ∃ d, (BollSystem.single
      (mobPull4 (mobPull4 q u v w z) z (-v) (-w) u)).Regular d := by
    obtain ⟨d, hd⟩ := hreg₀
    exact ⟨d, by rw [hinv, single_C_mul_regular_iff hΔ]; exact hd⟩
  have h := single_mobPull4_consistent (mobPull4_degreeOf_le q u v w z) hdet' hc hreg'
  rw [hinv, single_C_mul_consistent_iff hΔ] at h
  exact h

end

end IntegrableSystems.CubeType
