module

public import IntegrableSystems.Classification.O2Face.FaceDefs
public import IntegrableSystems.Classification.O2Param.ParamSBKPRigidity
public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwist

/-!
# O2-F: 8-Face Schwarzian BKP — Complete `sBKP^γ` Rigidity vs `PGL₂³` Two-Twist Family

We resolve the full 8-face non-autonomous 3D cube problem for level-twisted Schwarzian BKP:

## Main unconditional results (ZERO `sorry`, ZERO `native_decide`)

1. **Genuine 3-Parameter `PGL₂³` Non-Autonomous 8-Face Two-Twist Family (`sBKPLR8_wtGauge_genericAgreeS`)**:
   Define the two-twist Schwarzian BKP equation `sBKPLR gL gR` (`cr(X₁, X₃, X₂, gR X₇) = cr(gL X₀, X₅, X₄, X₆)`).
   For **ANY** three invertible matrices `gL, gR, gR' ∈ GL₂(K)` over `[CharZero K]`, placing
   `sBKPLR gL gR` on all 4 lower faces and `sBKPLR (gadj gR) gR'` on all 4 upper faces satisfies
   `GenericAgreeS`! This arises from the 5-weight-level Möbius coordinate gauge `(gL, I, I, gR, gR')`
   on the 4-cube `{0, 1}⁴` and is a genuine 3-`PGL₂`-parameter (9-dimensional) non-autonomous
   8-face 3D integrable system!
2. **Complete 8-Face `sBKP^γ` Rigidity (`sBKPγ8_genericAgreeS_iff`)**:
   Specializing to the single-twist level family `sBKP^γ = sBKPLR (gadj γ) γ`, over any
   `[CharZero K]`, an 8-face system `sBKPγ8System γL γU` with invertible twists `γL ℓ, γU i`
   satisfies `GenericAgreeS` **if and only if** ALL 8 twists are projectively equal:
   `(∀ ℓ, PEq (γL ℓ) (γL 0)) ∧ (∀ i, PEq (γU i) (γL 0))`!
3. **4-Face `sBKP^γ` Rigidity (`sBKPγ4_genericAgreeS_iff`)**:
   Immediate corollary for 4-face opposite-equal `sBKPγ4System γ`:
   `GenericAgreeS (sBKPγ4System γ) ↔ ∀ ℓ, PEq (γ ℓ) (γ 0)`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param
open IntegrableSystems.CubeType.O2ListLevelTwist

section Field

noncomputable section

variable {K : Type*} [Field K]

/-! ## Projective equivalence, Möbius evaluation, and two-twist `sBKPLR` -/

/-- Projective equality of `2 × 2` matrices in `PGL₂(K)`. -/
def PEq (g h : K × K × K × K) : Prop :=
  ∃ l : K, l ≠ 0 ∧ h = (l * g.1, l * g.2.1, l * g.2.2.1, l * g.2.2.2)

theorem peq_refl (g : K × K × K × K) : PEq g g :=
  ⟨1, one_ne_zero, by obtain ⟨a, b, c, d⟩ := g; simp⟩

theorem peq_symm {g h : K × K × K × K} (hgh : PEq g h) : PEq h g := by
  obtain ⟨l, hl, rfl⟩ := hgh
  refine ⟨l⁻¹, inv_ne_zero hl, ?_⟩
  obtain ⟨a, b, c, d⟩ := g
  simp [inv_mul_cancel_left₀ hl]

theorem peq_trans {g h k : K × K × K × K} (h1 : PEq g h) (h2 : PEq h k) : PEq g k := by
  obtain ⟨l1, hl1, rfl⟩ := h1
  obtain ⟨l2, hl2, rfl⟩ := h2
  refine ⟨l2 * l1, mul_ne_zero hl2 hl1, ?_⟩
  obtain ⟨a, b, c, d⟩ := g
  simp [mul_assoc]

/-- Fractional linear (Möbius) evaluation of `(a, b, c, d)` at `x`. -/
def mob (g : K × K × K × K) (x : K) : K :=
  (g.1 * x + g.2.1) / (g.2.2.1 * x + g.2.2.2)

/-- The bilinear form `y * (-c * x + a) - (d * x - b)` of `gadj (a, b, c, d)`. -/
private def bN (g : K × K × K × K) (y x : K) : K :=
  y * (-g.2.2.1 * x + g.1) - (g.2.2.2 * x - g.2.1)

/-- The two-twist Schwarzian BKP equation `cr(X₁, X₃, X₂, gR X₇) = cr(gL X₀, X₅, X₄, X₆)`
with denominators cleared. -/
def sBKPLR (gL gR : K × K × K × K) (f : Fin 8 → K) : K :=
  (f 1 - f 3) * (f 2 * (gR.2.2.1 * f 7 + gR.2.2.2) - (gR.1 * f 7 + gR.2.1)) *
      (f 5 - f 4) * (f 6 * (gL.2.2.1 * f 0 + gL.2.2.2) - (gL.1 * f 0 + gL.2.1)) -
    ((gL.1 * f 0 + gL.2.1) - f 5 * (gL.2.2.1 * f 0 + gL.2.2.2)) *
      (f 4 - f 6) * (f 3 - f 2) * ((gR.1 * f 7 + gR.2.1) - f 1 * (gR.2.2.1 * f 7 + gR.2.2.2))

theorem multiAffine_sBKPLR (gL gR : K × K × K × K) : MultiAffine (sBKPLR gL gR) := by
  intro f i y
  fin_cases i <;> simp [sBKPLR, update] <;> ring

theorem sBKPLR_gadj_eq_evalP_sBKPγ (γ : K × K × K × K) (f : Fin 8 → K) :
    sBKPLR (gadj γ) γ f = evalP (sBKPγ γ) f := by
  obtain ⟨a, b, c, d⟩ := γ
  rw [evalP, eval_sBKPγ]
  simp [sBKPLR, gadj]
  ring

theorem sBKPLR_id_eq_sbkp (f : Fin 8 → K) :
    sBKPLR (1, 0, 0, 1) (1, 0, 0, 1) f = schwarzianBKP f := by
  simp [sBKPLR, schwarzianBKP]

/-- General 8-face two-twist Schwarzian BKP system. -/
def sBKPLR8System (gL_lo gR_lo gL_up gR_up : Fin 4 → K × K × K × K) : Face8System K where
  lower ℓ := sBKPLR (gL_lo ℓ) (gR_lo ℓ)
  upper i := sBKPLR (gL_up i) (gR_up i)

/-- 8-face single-twist `sBKP^γ` system placing `sBKP^{γL ℓ}` on lower face `ℓ` and `sBKP^{γU i}`
on upper face `i`. -/
def sBKPγ8System (γL γU : Fin 4 → K × K × K × K) : Face8System K where
  lower ℓ := evalP (sBKPγ (γL ℓ))
  upper i := evalP (sBKPγ (γU i))

/-- 4-face opposite-equal `sBKP^γ` system. -/
def sBKPγ4System (γ : Fin 4 → K × K × K × K) : Face8System K :=
  face4System (fun ℓ ↦ evalP (sBKPγ (γ ℓ)))

theorem sBKPLR8System_multiAffine (gL_lo gR_lo gL_up gR_up : Fin 4 → K × K × K × K) :
    (sBKPLR8System gL_lo gR_lo gL_up gR_up).MultiAffine :=
  ⟨fun _ ↦ multiAffine_sBKPLR _ _, fun _ ↦ multiAffine_sBKPLR _ _⟩

theorem sBKPγ8System_multiAffine (γL γU : Fin 4 → K × K × K × K) :
    (sBKPγ8System γL γU).MultiAffine := by
  refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
  · change MultiAffine (evalP (sBKPγ (γL ℓ)))
    have h : evalP (sBKPγ (γL ℓ)) = sBKPLR (gadj (γL ℓ)) (γL ℓ) :=
      funext (fun f ↦ (sBKPLR_gadj_eq_evalP_sBKPγ _ f).symm)
    rw [h]; exact multiAffine_sBKPLR _ _
  · change MultiAffine (evalP (sBKPγ (γU i)))
    have h : evalP (sBKPγ (γU i)) = sBKPLR (gadj (γU i)) (γU i) :=
      funext (fun f ↦ (sBKPLR_gadj_eq_evalP_sBKPγ _ f).symm)
    rw [h]; exact multiAffine_sBKPLR _ _

/-! ## Part 1: The Genuine 3-Parameter `PGL₂³` Two-Twist 8-Face Family -/

private theorem sbkp_transl (f : Fin 8 → K) (t : K) :
    schwarzianBKP (fun i ↦ f i + t) = schwarzianBKP f := by
  simp [schwarzianBKP]

private theorem slope_sbkp_transl (f : Fin 8 → K) (t : K) :
    slope schwarzianBKP (fun i ↦ f i + t) = slope schwarzianBKP f := by
  simp [slope, schwarzianBKP, update]; ring

private theorem solve_sbkp_transl (f : Fin 8 → K) (t : K) (hs : slope schwarzianBKP f ≠ 0) :
    solve schwarzianBKP (fun i ↦ f i + t) = solve schwarzianBKP f + t := by
  rw [solve, solve, slope_sbkp_transl]
  field_simp [hs]
  simp [schwarzianBKP, slope, update]
  ring

/-- Fundamental `sBKPLR` factorization: expresses `sBKPLR gL gR f` via `schwarzianBKP` at
`update f 0 (mob gL (f 0))`. -/
private theorem sBKPLR_eq_sbkp_linear (gL gR : K × K × K × K) (f : Fin 8 → K)
    (hd0 : gL.2.2.1 * f 0 + gL.2.2.2 ≠ 0) :
    let f' := update f 0 (mob gL (f 0))
    let A := slope schwarzianBKP f'
    let B := schwarzianBKP (update f' 7 0)
    sBKPLR gL gR f =
      (gL.2.2.1 * f 0 + gL.2.2.2) *
        ((gR.1 * A + gR.2.2.1 * B) * f 7 + (gR.2.1 * A + gR.2.2.2 * B)) := by
  intro f' A B
  obtain ⟨aL, bL, cL, dL⟩ := gL
  obtain ⟨aR, bR, cR, dR⟩ := gR
  simp [A, B, f', sBKPLR, schwarzianBKP, slope, mob, update]
  field_simp [hd0]
  ring

private theorem slope_sBKPLR_eq (gL gR : K × K × K × K) (f : Fin 8 → K)
    (hd0 : gL.2.2.1 * f 0 + gL.2.2.2 ≠ 0) :
    let f' := update f 0 (mob gL (f 0))
    slope (sBKPLR gL gR) f =
      (gL.2.2.1 * f 0 + gL.2.2.2) *
        (gR.1 * slope schwarzianBKP f' + gR.2.2.1 * schwarzianBKP (update f' 7 0)) := by
  intro f'
  rw [slope, sBKPLR_eq_sbkp_linear gL gR (update f 7 1) (by simpa [update] using hd0),
      sBKPLR_eq_sbkp_linear gL gR (update f 7 0) (by simpa [update] using hd0)]
  have h1 : update (update f 7 1) 0 (mob gL (update f 7 1 0)) = update f' 7 1 := by
    funext k; fin_cases k <;> simp [f', update]
  have h0 : update (update f 7 0) 0 (mob gL (update f 7 0 0)) = update f' 7 0 := by
    funext k; fin_cases k <;> simp [f', update]
  have hs1 : slope schwarzianBKP (update f' 7 1) = slope schwarzianBKP f' := by
    simp [slope]
  have hs0 : slope schwarzianBKP (update f' 7 0) = slope schwarzianBKP f' := by
    simp [slope]
  have hu01 : update f 7 1 0 = f 0 := by simp [update]
  have hu00 : update f 7 0 0 = f 0 := by simp [update]
  have hu71 : update f 7 1 7 = 1 := by simp [update]
  have hu70 : update f 7 0 7 = 0 := by simp [update]
  rw [h1, h0, hs1, hs0, hu01, hu00, hu71, hu70]
  simp only [update_idem]
  ring

private theorem solve_sBKPLR_eq_mob_gadj (gL gR : K × K × K × K) (f : Fin 8 → K)
    (hd0 : gL.2.2.1 * f 0 + gL.2.2.2 ≠ 0)
    (hAs : slope schwarzianBKP (update f 0 (mob gL (f 0))) ≠ 0)
    (hden : -gR.2.2.1 * solve schwarzianBKP (update f 0 (mob gL (f 0))) + gR.1 ≠ 0) :
    slope (sBKPLR gL gR) f ≠ 0 ∧
      solve (sBKPLR gL gR) f =
        mob (gadj gR) (solve schwarzianBKP (update f 0 (mob gL (f 0)))) := by
  set f' := update f 0 (mob gL (f 0))
  set A := slope schwarzianBKP f'
  set B := schwarzianBKP (update f' 7 0)
  have hAB : gR.1 * A + gR.2.2.1 * B = A * (-gR.2.2.1 * (-B / A) + gR.1) := by
    field_simp [hAs]; ring
  have hsl : slope (sBKPLR gL gR) f = (gL.2.2.1 * f 0 + gL.2.2.2) * (gR.1 * A + gR.2.2.1 * B) :=
    slope_sBKPLR_eq gL gR f hd0
  have hAB0 : gR.1 * A + gR.2.2.1 * B ≠ 0 := by
    rw [hAB]; exact mul_ne_zero hAs (by simpa [solve, A, B] using hden)
  have hsl0 : slope (sBKPLR gL gR) f ≠ 0 := by
    rw [hsl]; exact mul_ne_zero hd0 hAB0
  refine ⟨hsl0, ?_⟩
  rw [solve, hsl, sBKPLR_eq_sbkp_linear gL gR (update f 7 0) (by simpa [update] using hd0)]
  have h0 : update (update f 7 0) 0 (mob gL (update f 7 0 0)) = update f' 7 0 := by
    funext k; fin_cases k <;> simp [f', update]
  have hs0 : slope schwarzianBKP (update f' 7 0) = A := by simp [A, slope]
  have hu00 : update f 7 0 0 = f 0 := by simp [update]
  have hu70 : update f 7 0 7 = 0 := by simp [update]
  rw [h0, hs0, hu00, hu70, update_idem]
  change -((gL.2.2.1 * f 0 + gL.2.2.2) * ((gR.1 * A + gR.2.2.1 * B) * 0 + (gR.2.1 * A + gR.2.2.2 * B))) /
      ((gL.2.2.1 * f 0 + gL.2.2.2) * (gR.1 * A + gR.2.2.1 * B)) =
    (gR.2.2.2 * (-B / A) + -gR.2.1) / (-gR.2.2.1 * (-B / A) + gR.1)
  have hden' : -gR.2.2.1 * (-B / A) + gR.1 ≠ 0 := by simpa [solve, A, B] using hden
  rw [div_eq_div_iff (mul_ne_zero hd0 hAB0) hden']
  field_simp [hAs]
  ring

/-- 4-slot `{0, 4, 5, 6}` Möbius covariance of `sBKPLR`: replacing slots `4, 5, 6` by `mob h y_k`
with `h` at slot `0` factors out `(det h)² / ((c y₄ + d)(c y₅ + d)(c y₆ + d))`. -/
private theorem sBKPLR_upper_gauge (h gR' : K × K × K × K) (x0 x1 x2 x3 y4 y5 y6 x7 : K)
    (d4 : h.2.2.1 * y4 + h.2.2.2 ≠ 0) (d5 : h.2.2.1 * y5 + h.2.2.2 ≠ 0)
    (d6 : h.2.2.1 * y6 + h.2.2.2 ≠ 0) :
    sBKPLR h gR' (update (face x0 x1 x2 x3 (mob h y4) (mob h y5) (mob h y6)) 7 x7) =
      (gdet h ^ 2 / ((h.2.2.1 * y4 + h.2.2.2) * (h.2.2.1 * y5 + h.2.2.2) *
        (h.2.2.1 * y6 + h.2.2.2))) *
      sBKPLR (1, 0, 0, 1) gR' (update (face x0 x1 x2 x3 y4 y5 y6) 7 x7) := by
  obtain ⟨ah, bh, ch, dh⟩ := h
  obtain ⟨aR, bR, cR, dR⟩ := gR'
  simp only at d4 d5 d6
  set fL := update (face x0 x1 x2 x3 (mob (ah, bh, ch, dh) y4) (mob (ah, bh, ch, dh) y5)
      (mob (ah, bh, ch, dh) y6)) 7 x7
  set fR := update (face x0 x1 x2 x3 y4 y5 y6) 7 x7
  have l0 : fL 0 = x0 := by simp [fL, face]
  have l1 : fL 1 = x1 := by simp [fL, face]
  have l2 : fL 2 = x2 := by simp [fL, face]
  have l3 : fL 3 = x3 := by simp [fL, face]
  have l4 : fL 4 = (ah * y4 + bh) / (ch * y4 + dh) := by simp [fL, face, mob]
  have l5 : fL 5 = (ah * y5 + bh) / (ch * y5 + dh) := by simp [fL, face, mob]
  have l6 : fL 6 = (ah * y6 + bh) / (ch * y6 + dh) := by simp [fL, face, mob]
  have l7 : fL 7 = x7 := by simp [fL]
  have r0 : fR 0 = x0 := by simp [fR, face]
  have r1 : fR 1 = x1 := by simp [fR, face]
  have r2 : fR 2 = x2 := by simp [fR, face]
  have r3 : fR 3 = x3 := by simp [fR, face]
  have r4 : fR 4 = y4 := by simp [fR, face]
  have r5 : fR 5 = y5 := by simp [fR, face]
  have r6 : fR 6 = y6 := by simp [fR, face]
  have r7 : fR 7 = x7 := by simp [fR]
  have h54 : (ah * y5 + bh) / (ch * y5 + dh) - (ah * y4 + bh) / (ch * y4 + dh) =
      (ah * dh - bh * ch) * (y5 - y4) / ((ch * y5 + dh) * (ch * y4 + dh)) := by
    rw [eq_div_iff (mul_ne_zero d5 d4), sub_mul, ← mul_assoc, div_mul_cancel₀ _ d5,
        mul_comm (ch * y5 + dh) (ch * y4 + dh), ← mul_assoc, div_mul_cancel₀ _ d4]; ring
  have h60 : (ah * y6 + bh) / (ch * y6 + dh) * (ch * x0 + dh) - (ah * x0 + bh) =
      (ah * dh - bh * ch) * (y6 - x0) / (ch * y6 + dh) := by
    rw [eq_div_iff d6, sub_mul, mul_right_comm, div_mul_cancel₀ _ d6]; ring
  have h05 : (ah * x0 + bh) - (ah * y5 + bh) / (ch * y5 + dh) * (ch * x0 + dh) =
      (ah * dh - bh * ch) * (x0 - y5) / (ch * y5 + dh) := by
    rw [eq_div_iff d5, sub_mul, mul_right_comm, div_mul_cancel₀ _ d5]; ring
  have h46 : (ah * y4 + bh) / (ch * y4 + dh) - (ah * y6 + bh) / (ch * y6 + dh) =
      (ah * dh - bh * ch) * (y4 - y6) / ((ch * y4 + dh) * (ch * y6 + dh)) := by
    rw [eq_div_iff (mul_ne_zero d4 d6), sub_mul, ← mul_assoc, div_mul_cancel₀ _ d4,
        mul_comm (ch * y4 + dh) (ch * y6 + dh), ← mul_assoc, div_mul_cancel₀ _ d6]; ring
  set Cfac : K := (ah * dh - bh * ch) ^ 2 / ((ch * y4 + dh) * (ch * y5 + dh) * (ch * y6 + dh))
  have hprod1 : ((ah * y5 + bh) / (ch * y5 + dh) - (ah * y4 + bh) / (ch * y4 + dh)) *
      ((ah * y6 + bh) / (ch * y6 + dh) * (ch * x0 + dh) - (ah * x0 + bh)) =
      Cfac * ((y5 - y4) * (y6 - x0)) := by
    rw [h54, h60, div_mul_div_comm, div_mul_eq_mul_div]; congr 1 <;> ring
  have hprod2 : ((ah * x0 + bh) - (ah * y5 + bh) / (ch * y5 + dh) * (ch * x0 + dh)) *
      ((ah * y4 + bh) / (ch * y4 + dh) - (ah * y6 + bh) / (ch * y6 + dh)) =
      Cfac * ((x0 - y5) * (y4 - y6)) := by
    rw [h05, h46, div_mul_div_comm, div_mul_eq_mul_div]; congr 1 <;> ring
  simp only [sBKPLR, gdet, l0, l1, l2, l3, l4, l5, l6, l7, r0, r1, r2, r3, r4, r5, r6, r7]
  change (x1 - x3) * (x2 * (cR * x7 + dR) - (aR * x7 + bR)) *
      ((ah * y5 + bh) / (ch * y5 + dh) - (ah * y4 + bh) / (ch * y4 + dh)) *
      ((ah * y6 + bh) / (ch * y6 + dh) * (ch * x0 + dh) - (ah * x0 + bh)) -
    ((ah * x0 + bh) - (ah * y5 + bh) / (ch * y5 + dh) * (ch * x0 + dh)) *
      ((ah * y4 + bh) / (ch * y4 + dh) - (ah * y6 + bh) / (ch * y6 + dh)) *
      (x3 - x2) * ((aR * x7 + bR) - x1 * (cR * x7 + dR)) =
    Cfac * ((x1 - x3) * (x2 * (cR * x7 + dR) - (aR * x7 + bR)) * (y5 - y4) *
        (y6 * (0 * x0 + 1) - (1 * x0 + 0)) -
      ((1 * x0 + 0) - y5 * (0 * x0 + 1)) * (y4 - y6) * (x3 - x2) *
        ((aR * x7 + bR) - x1 * (cR * x7 + dR)))
  rw [mul_assoc ((x1 - x3) * (x2 * (cR * x7 + dR) - (aR * x7 + bR))), hprod1, hprod2]
  ring

private theorem slope_sBKPLR_upper_gauge (h gR' : K × K × K × K) (x0 x1 x2 x3 y4 y5 y6 : K)
    (d4 : h.2.2.1 * y4 + h.2.2.2 ≠ 0) (d5 : h.2.2.1 * y5 + h.2.2.2 ≠ 0)
    (d6 : h.2.2.1 * y6 + h.2.2.2 ≠ 0) :
    slope (sBKPLR h gR') (face x0 x1 x2 x3 (mob h y4) (mob h y5) (mob h y6)) =
      (gdet h ^ 2 / ((h.2.2.1 * y4 + h.2.2.2) * (h.2.2.1 * y5 + h.2.2.2) *
        (h.2.2.1 * y6 + h.2.2.2))) *
      slope (sBKPLR (1, 0, 0, 1) gR') (face x0 x1 x2 x3 y4 y5 y6) := by
  rw [slope, slope, sBKPLR_upper_gauge h gR' x0 x1 x2 x3 y4 y5 y6 1 d4 d5 d6,
      sBKPLR_upper_gauge h gR' x0 x1 x2 x3 y4 y5 y6 0 d4 d5 d6]
  ring

private theorem solve_sBKPLR_upper_gauge (h gR' : K × K × K × K) (hh : gdet h ≠ 0)
    (x0 x1 x2 x3 y4 y5 y6 : K)
    (d4 : h.2.2.1 * y4 + h.2.2.2 ≠ 0) (d5 : h.2.2.1 * y5 + h.2.2.2 ≠ 0)
    (d6 : h.2.2.1 * y6 + h.2.2.2 ≠ 0) :
    solve (sBKPLR h gR') (face x0 x1 x2 x3 (mob h y4) (mob h y5) (mob h y6)) =
      solve (sBKPLR (1, 0, 0, 1) gR') (face x0 x1 x2 x3 y4 y5 y6) := by
  rw [solve, solve, slope_sBKPLR_upper_gauge h gR' x0 x1 x2 x3 y4 y5 y6 d4 d5 d6,
      sBKPLR_upper_gauge h gR' x0 x1 x2 x3 y4 y5 y6 0 d4 d5 d6]
  have hc : gdet h ^ 2 / ((h.2.2.1 * y4 + h.2.2.2) * (h.2.2.1 * y5 + h.2.2.2) *
      (h.2.2.1 * y6 + h.2.2.2)) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hh) (mul_ne_zero (mul_ne_zero d4 d5) d6)
  rw [← mul_neg, mul_div_mul_left _ _ hc]

private theorem mob_gadj_cancel {g : K × K × K × K} (hg : gdet g ≠ 0) {y : K}
    (hden : -g.2.2.1 * y + g.1 ≠ 0) :
    g.2.2.1 * mob (gadj g) y + g.2.2.2 ≠ 0 ∧ mob g (mob (gadj g) y) = y := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [gdet] at hg
  simp only at hden
  have hd : c * mob (gadj (a, b, c, d)) y + d = (a * d - b * c) / (-c * y + a) := by
    simp only [mob, gadj]
    rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  have hd0 : c * mob (gadj (a, b, c, d)) y + d ≠ 0 := by rw [hd]; exact div_ne_zero hg hden
  refine ⟨hd0, ?_⟩
  simp only [mob, gadj] at hd0 ⊢
  rw [div_eq_iff hd0]
  apply mul_right_cancel₀ hden
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden, mul_assoc, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
  ring

/-- Concrete regular base point `z₁ = ![0, 1, 2, 3, 4, 1, 3, 5, 7, 11, 13]` for `schwarzianBKP`. -/
private def sbkpBaseZ : Fin 11 → K := ![0, 1, 2, 3, 4, 1, 3, 5, 7, 11, 13]

private theorem sbkp_slope_eq (f : Fin 8 → K) :
    slope (schwarzianBKP (K := K)) f =
      f 0 * f 2 * f 4 - f 0 * f 3 * f 5 - f 3 * f 4 * f 6 + f 2 * f 5 * f 6 -
      (f 0 * f 1 * f 4 - f 3 * f 4 * f 5 - f 0 * f 3 * f 6 + f 1 * f 5 * f 6) +
      (f 0 * f 1 * f 5 - f 2 * f 4 * f 5 - f 0 * f 2 * f 6 + f 1 * f 4 * f 6) := by
  simp [slope, schwarzianBKP, update]; ring

private theorem sbkp_solve_eq (f : Fin 8 → K) :
    solve (schwarzianBKP (K := K)) f =
      -(f 0 * f 1 * f 3 * f 4 - f 0 * f 1 * f 2 * f 5 - f 1 * f 2 * f 4 * f 6 + f 1 * f 3 * f 5 * f 6 -
        (f 0 * f 2 * f 3 * f 4 - f 1 * f 2 * f 4 * f 5 - f 0 * f 1 * f 2 * f 6 + f 2 * f 3 * f 5 * f 6) +
        (f 0 * f 2 * f 3 * f 5 - f 1 * f 3 * f 4 * f 5 - f 0 * f 1 * f 3 * f 6 + f 2 * f 3 * f 4 * f 6)) /
      slope (schwarzianBKP (K := K)) f := by
  rw [solve]; congr 1; simp [schwarzianBKP, update]; ring

private theorem sbkpBaseZ_regular [CharZero K] :
    (initialOfCoords (sbkpBaseZ (K := K))).EightSlopeRegularS (FaceSystem.const schwarzianBKP) := by
  refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_⟩
  · fin_cases ℓ <;>
      (simp [FaceSystem.const, initialOfCoords, sbkpBaseZ, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        face, sbkp_slope_eq]; norm_num)
  · fin_cases k <;>
      (simp [FaceSystem.const, initialOfCoords, sbkpBaseZ, Initial.upperFaceS,
        Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, sbkp_slope_eq, sbkp_solve_eq]; norm_num)

/-- Helper: pick `t : K` avoiding finitely many linear forms `-c_k * (y_k + t) + a_k = 0`. -/
private theorem exists_avoid_poles [Infinite K] (L : List (K × K × K))
    (hL : ∀ p ∈ L, p.1 ≠ 0 ∨ p.2.1 ≠ 0) :
    ∃ t : K, ∀ p ∈ L, -p.1 * (p.2.2 + t) + p.2.1 ≠ 0 := by
  classical
  let bad : Finset K := (L.map fun p ↦ p.2.1 / p.1 - p.2.2).toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp heq ↦ ?_⟩
  have hne := hL p hp
  by_cases hc : p.1 = 0
  · rcases hne with h0 | ha
    · exact h0 hc
    · rw [hc, neg_zero, zero_mul, zero_add] at heq; exact ha heq
  · apply ht
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨p, hp, ?_⟩
    have h1 : p.1 * (p.2.2 + t) = p.2.1 := by linear_combination -heq
    have h2 : p.2.2 + t = p.2.1 / p.1 := by rw [eq_div_iff hc, mul_comm]; exact h1
    linear_combination -h2

/-- **Genuine 3-Parameter `PGL₂³` Two-Twist Non-Autonomous 8-Face `sBKP` Theorem**:
For ANY three invertible matrices `gL, gR, gR' ∈ GL₂(K)` over `[CharZero K]`, the 8-face system
placing `sBKPLR gL gR` on all 4 lower faces and `sBKPLR (gadj gR) gR'` on all 4 upper faces
satisfies `GenericAgreeS`! -/
theorem sBKPLR8_wtGauge_genericAgreeS [CharZero K] {gL gR gR' : K × K × K × K}
    (hL : gdet gL ≠ 0) (hR : gdet gR ≠ 0) (hR' : gdet gR' ≠ 0) :
    GenericAgreeS (sBKPLR8System (fun _ ↦ gL) (fun _ ↦ gR) (fun _ ↦ gadj gR) (fun _ ↦ gR')) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set S := sBKPLR8System (fun _ ↦ gL) (fun _ ↦ gR) (fun _ ↦ gadj gR) (fun _ ↦ gR')
  set Smid := sBKPLR8System (fun _ ↦ gL) (fun _ ↦ (1, 0, 0, 1)) (fun _ ↦ (1, 0, 0, 1)) (fun _ ↦ (1, 0, 0, 1))
  have hMA : S.MultiAffine := sBKPLR8System_multiAffine _ _ _ _
  have hMAmid : Smid.MultiAffine := sBKPLR8System_multiAffine _ _ _ _
  have hS0_GA : GenericAgreeS (FaceSystem.const (schwarzianBKP (K := K))) :=
    (genericAgreeS_const_iff _).mpr Symmetry.genericAgree_schwarzianBKP
  have hS0_MA : (FaceSystem.const (schwarzianBKP (K := K))).MultiAffine := by
    have hma : MultiAffine (schwarzianBKP (K := K)) := by
      have heq : (schwarzianBKP (K := K)) = sBKPLR (1, 0, 0, 1) (1, 0, 0, 1) :=
        funext fun f ↦ (sBKPLR_id_eq_sbkp f).symm
      rw [heq]; exact multiAffine_sBKPLR _ _
    exact ⟨fun _ ↦ hma, fun _ ↦ hma⟩
  -- Step 1: Construct a single point `z*` where `gL` denominator ≠ 0 and BOTH `S` and `Smid` are regular!
  have hcaL : gL.2.2.1 ≠ 0 ∨ gL.1 ≠ 0 := by
    by_contra h; push Not at h; exact hL (by simp [gdet, h.1, h.2])
  have hcaR : gR.2.2.1 ≠ 0 ∨ gR.1 ≠ 0 := by
    by_contra h; push Not at h; exact hR (by simp [gdet, h.1, h.2])
  have hcaR' : gR'.2.2.1 ≠ 0 ∨ gR'.1 ≠ 0 := by
    by_contra h; push Not at h; exact hR' (by simp [gdet, h.1, h.2])
  set v₀ := initialOfCoords (sbkpBaseZ (K := K))
  let wBase : Fin 4 → K := fun ℓ ↦ v₀.lowerSolveS (FaceSystem.const schwarzianBKP) ℓ
  let topBase : Fin 4 → K := fun i ↦ v₀.topS (FaceSystem.const schwarzianBKP) i
  let poleList : List (K × K × K) :=
    [(gL.2.2.1, gL.1, sbkpBaseZ 0),
     (gR.2.2.1, gR.1, wBase 0), (gR.2.2.1, gR.1, wBase 1),
     (gR.2.2.1, gR.1, wBase 2), (gR.2.2.1, gR.1, wBase 3),
     (gR'.2.2.1, gR'.1, topBase 0), (gR'.2.2.1, gR'.1, topBase 1),
     (gR'.2.2.1, gR'.1, topBase 2), (gR'.2.2.1, gR'.1, topBase 3)]
  obtain ⟨t, ht⟩ := exists_avoid_poles poleList (by
    intro p hp
    simp only [poleList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcaL
    · exact hcaR
    · exact hcaR
    · exact hcaR
    · exact hcaR
    · exact hcaR'
    · exact hcaR'
    · exact hcaR'
    · exact hcaR')
  have htL : -gL.2.2.1 * (sbkpBaseZ 0 + t) + gL.1 ≠ 0 :=
    ht (gL.2.2.1, gL.1, sbkpBaseZ 0) (by simp [poleList])
  have htR : ∀ ℓ : Fin 4, -gR.2.2.1 * (wBase ℓ + t) + gR.1 ≠ 0 := fun ℓ ↦ by
    fin_cases ℓ
    · exact ht (gR.2.2.1, gR.1, wBase 0) (by simp [poleList])
    · exact ht (gR.2.2.1, gR.1, wBase 1) (by simp [poleList])
    · exact ht (gR.2.2.1, gR.1, wBase 2) (by simp [poleList])
    · exact ht (gR.2.2.1, gR.1, wBase 3) (by simp [poleList])
  have htR' : ∀ i : Fin 4, -gR'.2.2.1 * (topBase i + t) + gR'.1 ≠ 0 := fun i ↦ by
    fin_cases i
    · exact ht (gR'.2.2.1, gR'.1, topBase 0) (by simp [poleList])
    · exact ht (gR'.2.2.1, gR'.1, topBase 1) (by simp [poleList])
    · exact ht (gR'.2.2.1, gR'.1, topBase 2) (by simp [poleList])
    · exact ht (gR'.2.2.1, gR'.1, topBase 3) (by simp [poleList])
  let zSh : Fin 11 → K := fun k ↦ sbkpBaseZ k + t
  let zStar : Fin 11 → K := update zSh 0 (mob (gadj gL) (zSh 0))
  obtain ⟨hd0Star, hmobStar⟩ := mob_gadj_cancel hL htL
  -- Check `zSh` is regular for `schwarzianBKP`, with shifted lower solves and tops:
  have h7_eq : ∀ f g : Fin 8 → K, (∀ k : Fin 8, k ≠ 7 → f k = g k) →
      slope schwarzianBKP f = slope schwarzianBKP g ∧
      solve schwarzianBKP f = solve schwarzianBKP g := fun f g hfg ↦ by
    have h1 : update f 7 1 = update g 7 1 := by
      funext k; by_cases hk : k = 7 <;> simp [update, hk, hfg]
    have h0 : update f 7 0 = update g 7 0 := by
      funext k; by_cases hk : k = 7 <;> simp [update, hk, hfg]
    exact ⟨by simp only [slope, h1, h0], by simp only [solve, slope, h1, h0]⟩
  have hSh_low7 : ∀ (ℓ : Fin 4) (k : Fin 8), k ≠ 7 →
      (initialOfCoords zSh).lowerFace ℓ k = v₀.lowerFace ℓ k + t := fun ℓ k hk ↦ by
    fin_cases ℓ <;> fin_cases k <;>
      first | contradiction | simp [v₀, zSh, initialOfCoords, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
  have hSh_lowSl : ∀ ℓ : Fin 4,
      slope schwarzianBKP ((initialOfCoords zSh).lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [(h7_eq _ _ (hSh_low7 ℓ)).1, slope_sbkp_transl]; exact sbkpBaseZ_regular.1 ℓ
  have hSh_lowVal : ∀ ℓ : Fin 4,
      (initialOfCoords zSh).lowerSolveS (FaceSystem.const schwarzianBKP) ℓ = wBase ℓ + t := fun ℓ ↦ by
    change solve schwarzianBKP ((initialOfCoords zSh).lowerFace ℓ) = solve schwarzianBKP (v₀.lowerFace ℓ) + t
    rw [(h7_eq _ _ (hSh_low7 ℓ)).2]
    exact solve_sbkp_transl _ t (sbkpBaseZ_regular.1 ℓ)
  have hSh_lowVal' : ∀ ℓ : Fin 4,
      solve schwarzianBKP ((initialOfCoords zSh).lowerFace ℓ) = wBase ℓ + t := hSh_lowVal
  have hSh_up7 : ∀ (i : Fin 4) (k : Fin 8), k ≠ 7 →
      (initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i k =
        v₀.upperFaceS (FaceSystem.const schwarzianBKP) i k + t := fun i k hk ↦ by
    fin_cases i <;> (
      simp only [Initial.upperFaceS, hSh_lowVal]
      fin_cases k <;> first | contradiction | simp [v₀, zSh, initialOfCoords, face, wBase])
  have hSh_upSl : ∀ i : Fin 4,
      slope schwarzianBKP ((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) ≠ 0 :=
    fun i ↦ by rw [(h7_eq _ _ (hSh_up7 i)).1, slope_sbkp_transl]; exact sbkpBaseZ_regular.2 i
  have hSh_topVal : ∀ i : Fin 4,
      (initialOfCoords zSh).topS (FaceSystem.const schwarzianBKP) i = topBase i + t := fun i ↦ by
    change solve schwarzianBKP ((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) =
      solve schwarzianBKP (v₀.upperFaceS (FaceSystem.const schwarzianBKP) i) + t
    rw [(h7_eq _ _ (hSh_up7 i)).2]
    exact solve_sbkp_transl _ t (sbkpBaseZ_regular.2 i)
  have hSh_topVal' : ∀ i : Fin 4,
      solve schwarzianBKP ((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) =
        topBase i + t := hSh_topVal
  -- Helper: connect `z` with `d0 ≠ 0` and `z' := update z 0 (mob gL (z 0))` to `S` and `Smid`!
  have hLowLink : ∀ (z : Fin 11 → K) (ℓ : Fin 4),
      update ((initialOfCoords z).lowerFace ℓ) 0 (mob gL (z 0)) =
        (initialOfCoords (update z 0 (mob gL (z 0)))).lowerFace ℓ := fun z ℓ ↦ by
    funext k; fin_cases ℓ <;> fin_cases k <;>
      simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, update]
  have hStarUpd : update zStar 0 (mob gL (zStar 0)) = zSh := by
    funext k; fin_cases k <;> simp [zStar, zSh, update, hmobStar]
  -- Now prove `zStar` makes `d0 ≠ 0`, `S` regular, and `Smid` regular!
  have hStar_d0 : gL.2.2.1 * zStar 0 + gL.2.2.2 ≠ 0 := by simpa [zStar, update] using hd0Star
  have hStar_S_low : ∀ ℓ : Fin 4,
      slope (S.lower ℓ) ((initialOfCoords zStar).lowerFace ℓ) ≠ 0 ∧
      (initialOfCoords zStar).lowerSolveS S ℓ = mob (gadj gR) (wBase ℓ + t) := fun ℓ ↦ by
    have hf0 : (initialOfCoords zStar).lowerFace ℓ 0 = zStar 0 := by
      fin_cases ℓ <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
    have hres := solve_sBKPLR_eq_mob_gadj gL gR ((initialOfCoords zStar).lowerFace ℓ)
      (by rw [hf0]; exact hStar_d0)
      (by rw [hf0, hLowLink, hStarUpd]; exact hSh_lowSl ℓ)
      (by rw [hf0, hLowLink, hStarUpd, hSh_lowVal']; exact htR ℓ)
    rw [hf0, hLowLink, hStarUpd, hSh_lowVal'] at hres
    exact hres
  have hStar_Smid_low : ∀ ℓ : Fin 4,
      slope (Smid.lower ℓ) ((initialOfCoords zStar).lowerFace ℓ) ≠ 0 ∧
      (initialOfCoords zStar).lowerSolveS Smid ℓ = wBase ℓ + t := fun ℓ ↦ by
    have hf0 : (initialOfCoords zStar).lowerFace ℓ 0 = zStar 0 := by
      fin_cases ℓ <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
    have hres := solve_sBKPLR_eq_mob_gadj gL (1, 0, 0, 1) ((initialOfCoords zStar).lowerFace ℓ)
      (by rw [hf0]; exact hStar_d0)
      (by rw [hf0, hLowLink, hStarUpd]; exact hSh_lowSl ℓ)
      (by simp)
    rw [hf0, hLowLink, hStarUpd, hSh_lowVal'] at hres
    have hmob1 : mob (gadj (1, 0, 0, 1)) (wBase ℓ + t) = wBase ℓ + t := by simp [mob, gadj]
    rw [hmob1] at hres
    exact hres
  have hStar_S_reg : (initialOfCoords zStar).EightSlopeRegularS S := by
    refine ⟨fun ℓ ↦ (hStar_S_low ℓ).1, fun i ↦ ?_⟩
    have huf_eq : ∀ a b c d l1 l2 l3,
        slope (sBKPLR (gadj gR) gR')
          (face a b c d (mob (gadj gR) (wBase l1 + t)) (mob (gadj gR) (wBase l2 + t))
            (mob (gadj gR) (wBase l3 + t))) =
        (gdet (gadj gR) ^ 2 / ((-gR.2.2.1 * (wBase l1 + t) + gR.1) *
          (-gR.2.2.1 * (wBase l2 + t) + gR.1) * (-gR.2.2.1 * (wBase l3 + t) + gR.1))) *
        slope (sBKPLR (1, 0, 0, 1) gR')
          (face a b c d (wBase l1 + t) (wBase l2 + t) (wBase l3 + t)) := fun a b c d l1 l2 l3 ↦
      slope_sBKPLR_upper_gauge (gadj gR) gR' a b c d (wBase l1 + t) (wBase l2 + t) (wBase l3 + t)
        (htR l1) (htR l2) (htR l3)
    have hgadjR : gdet (gadj gR) ≠ 0 := by rw [gdet_gadj]; exact hR
    have hup_sbkp : ∀ i : Fin 4,
        slope (sBKPLR (1, 0, 0, 1) gR')
          ((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) ≠ 0 := fun i ↦ by
      have hres := solve_sBKPLR_eq_mob_gadj (1, 0, 0, 1) gR'
        ((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) (by simp)
        (by
          have hu : update ((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) 0
              (mob (1, 0, 0, 1) (((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) 0)) =
              (initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i := by
            funext k; fin_cases k <;> simp [mob, update]
          rw [hu]; exact hSh_upSl i)
        (by
          have hu : update ((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) 0
              (mob (1, 0, 0, 1) (((initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i) 0)) =
              (initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i := by
            funext k; fin_cases k <;> simp [mob, update]
          rw [hu, hSh_topVal']; exact htR' i)
      exact hres.1
    fin_cases i
    · change slope (sBKPLR (gadj gR) gR') (face (zStar 1) (zStar 5) (zStar 6) (zStar 7)
        ((initialOfCoords zStar).lowerSolveS S 0) ((initialOfCoords zStar).lowerSolveS S 1)
        ((initialOfCoords zStar).lowerSolveS S 2)) ≠ 0
      rw [(hStar_S_low 0).2, (hStar_S_low 1).2, (hStar_S_low 2).2, huf_eq]
      refine mul_ne_zero (div_ne_zero (pow_ne_zero 2 hgadjR)
        (mul_ne_zero (mul_ne_zero (htR 0) (htR 1)) (htR 2))) ?_
      have huf : face (zStar 1) (zStar 5) (zStar 6) (zStar 7) (wBase 0 + t) (wBase 1 + t) (wBase 2 + t) =
          (initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) 0 := by
        simp only [Initial.upperFaceS, hSh_lowVal]
        funext k; fin_cases k <;> simp [zStar, initialOfCoords, face]
      rw [huf]; exact hup_sbkp 0
    · change slope (sBKPLR (gadj gR) gR') (face (zStar 2) (zStar 5) (zStar 8) (zStar 9)
        ((initialOfCoords zStar).lowerSolveS S 0) ((initialOfCoords zStar).lowerSolveS S 1)
        ((initialOfCoords zStar).lowerSolveS S 3)) ≠ 0
      rw [(hStar_S_low 0).2, (hStar_S_low 1).2, (hStar_S_low 3).2, huf_eq]
      refine mul_ne_zero (div_ne_zero (pow_ne_zero 2 hgadjR)
        (mul_ne_zero (mul_ne_zero (htR 0) (htR 1)) (htR 3))) ?_
      have huf : face (zStar 2) (zStar 5) (zStar 8) (zStar 9) (wBase 0 + t) (wBase 1 + t) (wBase 3 + t) =
          (initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) 1 := by
        simp only [Initial.upperFaceS, hSh_lowVal]
        funext k; fin_cases k <;> simp [zStar, initialOfCoords, face]
      rw [huf]; exact hup_sbkp 1
    · change slope (sBKPLR (gadj gR) gR') (face (zStar 3) (zStar 6) (zStar 8) (zStar 10)
        ((initialOfCoords zStar).lowerSolveS S 0) ((initialOfCoords zStar).lowerSolveS S 2)
        ((initialOfCoords zStar).lowerSolveS S 3)) ≠ 0
      rw [(hStar_S_low 0).2, (hStar_S_low 2).2, (hStar_S_low 3).2, huf_eq]
      refine mul_ne_zero (div_ne_zero (pow_ne_zero 2 hgadjR)
        (mul_ne_zero (mul_ne_zero (htR 0) (htR 2)) (htR 3))) ?_
      have huf : face (zStar 3) (zStar 6) (zStar 8) (zStar 10) (wBase 0 + t) (wBase 2 + t) (wBase 3 + t) =
          (initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) 2 := by
        simp only [Initial.upperFaceS, hSh_lowVal]
        funext k; fin_cases k <;> simp [zStar, initialOfCoords, face]
      rw [huf]; exact hup_sbkp 2
    · change slope (sBKPLR (gadj gR) gR') (face (zStar 4) (zStar 7) (zStar 9) (zStar 10)
        ((initialOfCoords zStar).lowerSolveS S 1) ((initialOfCoords zStar).lowerSolveS S 2)
        ((initialOfCoords zStar).lowerSolveS S 3)) ≠ 0
      rw [(hStar_S_low 1).2, (hStar_S_low 2).2, (hStar_S_low 3).2, huf_eq]
      refine mul_ne_zero (div_ne_zero (pow_ne_zero 2 hgadjR)
        (mul_ne_zero (mul_ne_zero (htR 1) (htR 2)) (htR 3))) ?_
      have huf : face (zStar 4) (zStar 7) (zStar 9) (zStar 10) (wBase 1 + t) (wBase 2 + t) (wBase 3 + t) =
          (initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) 3 := by
        simp only [Initial.upperFaceS, hSh_lowVal]
        funext k; fin_cases k <;> simp [zStar, initialOfCoords, face]
      rw [huf]; exact hup_sbkp 3
  have hStar_Smid_reg : (initialOfCoords zStar).EightSlopeRegularS Smid := by
    refine ⟨fun ℓ ↦ (hStar_Smid_low ℓ).1, fun i ↦ ?_⟩
    have heq_f : (initialOfCoords zStar).upperFaceS Smid i =
        (initialOfCoords zSh).upperFaceS (FaceSystem.const schwarzianBKP) i := by
      fin_cases i <;> (
        simp only [Initial.upperFaceS, (hStar_Smid_low _).2, hSh_lowVal]
        funext k; fin_cases k <;> simp [initialOfCoords, zStar, face])
    have hrule : Smid.upper i = schwarzianBKP := funext sBKPLR_id_eq_sbkp
    rw [hrule, heq_f]; exact hSh_upSl i
  -- Step 2: Build the nonzero Zariski-open witness `Pgood` and prove `crossPolyS S i j = 0`!
  let gS : MvPolynomial (Fin 11) K := (∏ ℓ : Fin 4, lowerAS S ℓ) * (∏ i : Fin 4, upperAS S i)
  let gMid : MvPolynomial (Fin 11) K := (∏ ℓ : Fin 4, lowerAS Smid ℓ) * (∏ i : Fin 4, upperAS Smid i)
  let d0Poly : MvPolynomial (Fin 11) K := C gL.2.2.1 * X 0 + C gL.2.2.2
  have eval_gS_ne : ∀ z : Fin 11 → K,
      eval z gS ≠ 0 ↔ (initialOfCoords z).EightSlopeRegularS S := by
    intro z
    simp only [gS, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
      true_implies]
    constructor
    · rintro ⟨hl, hu⟩
      have hl' : ∀ ℓ : Fin 4, slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 :=
        fun ℓ ↦ by rw [← eval_lowerAS hMA z ℓ]; exact hl ℓ
      refine ⟨hl', fun i ↦ ?_⟩
      have hui := hu i
      rw [eval_upperAS hMA z i (fun m ↦ hl' _)] at hui
      exact right_ne_zero_of_mul hui
    · rintro ⟨hl, hu⟩
      refine ⟨fun ℓ ↦ by rw [eval_lowerAS hMA z ℓ]; exact hl ℓ, fun i ↦ ?_⟩
      rw [eval_upperAS hMA z i (fun m ↦ hl _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hl _) (hu i)
  have eval_gMid_ne : ∀ z : Fin 11 → K,
      eval z gMid ≠ 0 ↔ (initialOfCoords z).EightSlopeRegularS Smid := by
    intro z
    simp only [gMid, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
      true_implies]
    constructor
    · rintro ⟨hl, hu⟩
      have hl' : ∀ ℓ : Fin 4, slope (Smid.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 :=
        fun ℓ ↦ by rw [← eval_lowerAS hMAmid z ℓ]; exact hl ℓ
      refine ⟨hl', fun i ↦ ?_⟩
      have hui := hu i
      rw [eval_upperAS hMAmid z i (fun m ↦ hl' _)] at hui
      exact right_ne_zero_of_mul hui
    · rintro ⟨hl, hu⟩
      refine ⟨fun ℓ ↦ by rw [eval_lowerAS hMAmid z ℓ]; exact hl ℓ, fun i ↦ ?_⟩
      rw [eval_upperAS hMAmid z i (fun m ↦ hl _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hl _) (hu i)
  have hgS_ne : gS ≠ 0 := fun h ↦
    (eval_gS_ne zStar).mpr hStar_S_reg (by rw [h, map_zero])
  have hPgood_ne : d0Poly * gS * gMid ≠ 0 := fun h ↦ by
    have hv := congrArg (MvPolynomial.eval zStar) h
    rw [map_zero, map_mul, map_mul] at hv
    have hd : eval zStar d0Poly ≠ 0 := by simpa [d0Poly] using hStar_d0
    exact mul_ne_zero (mul_ne_zero hd ((eval_gS_ne zStar).mpr hStar_S_reg))
      ((eval_gMid_ne zStar).mpr hStar_Smid_reg) hv
  have hCross0 : ∀ i j : Fin 4, crossPolyS S i j = 0 := by
    intro i j
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hPgood_ne fun z hz ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hz
    obtain ⟨⟨hd0_ev, hgS_ev⟩, hgMid_ev⟩ := hz
    have hd0 : gL.2.2.1 * z 0 + gL.2.2.2 ≠ 0 := by simpa [d0Poly] using hd0_ev
    have hregS := (eval_gS_ne z).mp hgS_ev
    have hregMid := (eval_gMid_ne z).mp hgMid_ev
    set z' := update z 0 (mob gL (z 0))
    have hlow_sbkp : ∀ ℓ : Fin 4,
        slope schwarzianBKP ((initialOfCoords z').lowerFace ℓ) ≠ 0 ∧
        (initialOfCoords z).lowerSolveS Smid ℓ =
          (initialOfCoords z').lowerSolveS (FaceSystem.const schwarzianBKP) ℓ := fun ℓ ↦ by
      have hf0 : (initialOfCoords z).lowerFace ℓ 0 = z 0 := by
        fin_cases ℓ <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
      have hsl := hregMid.1 ℓ
      change slope (sBKPLR gL (1, 0, 0, 1)) ((initialOfCoords z).lowerFace ℓ) ≠ 0 at hsl
      rw [slope_sBKPLR_eq gL (1, 0, 0, 1) _ (by rw [hf0]; exact hd0), hf0, hLowLink] at hsl
      simp only [one_mul, zero_mul, add_zero] at hsl
      have hAs : slope schwarzianBKP ((initialOfCoords z').lowerFace ℓ) ≠ 0 :=
        right_ne_zero_of_mul hsl
      have hsol := (solve_sBKPLR_eq_mob_gadj gL (1, 0, 0, 1) ((initialOfCoords z).lowerFace ℓ)
        (by rw [hf0]; exact hd0) (by rw [hf0, hLowLink]; exact hAs) (by simp)).2
      rw [hf0, hLowLink] at hsol
      refine ⟨hAs, ?_⟩
      have hmob1 : ∀ x : K, mob (gadj (1, 0, 0, 1)) x = x := fun x ↦ by simp [mob, gadj]
      rw [hmob1] at hsol
      exact hsol
    have hlow_S : ∀ ℓ : Fin 4,
        -gR.2.2.1 * (initialOfCoords z').lowerSolveS (FaceSystem.const schwarzianBKP) ℓ + gR.1 ≠ 0 ∧
        (initialOfCoords z).lowerSolveS S ℓ =
          mob (gadj gR) ((initialOfCoords z').lowerSolveS (FaceSystem.const schwarzianBKP) ℓ) := fun ℓ ↦ by
      have hf0 : (initialOfCoords z).lowerFace ℓ 0 = z 0 := by
        fin_cases ℓ <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
      have hAs := (hlow_sbkp ℓ).1
      have hsl := hregS.1 ℓ
      change slope (sBKPLR gL gR) ((initialOfCoords z).lowerFace ℓ) ≠ 0 at hsl
      rw [slope_sBKPLR_eq gL gR _ (by rw [hf0]; exact hd0), hf0, hLowLink] at hsl
      have hAB0 : gR.1 * slope schwarzianBKP ((initialOfCoords z').lowerFace ℓ) +
          gR.2.2.1 * schwarzianBKP (update ((initialOfCoords z').lowerFace ℓ) 7 0) ≠ 0 :=
        right_ne_zero_of_mul hsl
      have hden : -gR.2.2.1 * (initialOfCoords z').lowerSolveS (FaceSystem.const schwarzianBKP) ℓ +
          gR.1 ≠ 0 := by
        intro h0
        apply hAB0
        simp only [Initial.lowerSolveS, FaceSystem.const, solve] at h0
        have : gR.1 * slope schwarzianBKP ((initialOfCoords z').lowerFace ℓ) +
            gR.2.2.1 * schwarzianBKP (update ((initialOfCoords z').lowerFace ℓ) 7 0) =
            slope schwarzianBKP ((initialOfCoords z').lowerFace ℓ) *
              (-gR.2.2.1 * (-schwarzianBKP (update ((initialOfCoords z').lowerFace ℓ) 7 0) /
                slope schwarzianBKP ((initialOfCoords z').lowerFace ℓ)) + gR.1) := by
          field_simp [hAs]; ring
        rw [this, h0, mul_zero]
      have hsol := (solve_sBKPLR_eq_mob_gadj gL gR ((initialOfCoords z).lowerFace ℓ)
        (by rw [hf0]; exact hd0) (by rw [hf0, hLowLink]; exact hAs)
        (by rw [hf0, hLowLink]; exact hden)).2
      rw [hf0, hLowLink] at hsol
      exact ⟨hden, hsol⟩
    -- `z'` is regular for `schwarzianBKP`, so `topS (const sBKP) i = topS (const sBKP) j`!
    have hregZ' : (initialOfCoords z').EightSlopeRegularS (FaceSystem.const schwarzianBKP) := by
      refine ⟨fun ℓ ↦ (hlow_sbkp ℓ).1, fun k ↦ ?_⟩
      have huf : (initialOfCoords z).upperFaceS Smid k =
          (initialOfCoords z').upperFaceS (FaceSystem.const schwarzianBKP) k := by
        fin_cases k <;> (
          simp only [Initial.upperFaceS, (hlow_sbkp _).2]
          funext j; fin_cases j <;> simp [initialOfCoords, z', face])
      have hru : Smid.upper k = schwarzianBKP := funext sBKPLR_id_eq_sbkp
      have hk := hregMid.2 k
      rwa [hru, huf] at hk
    have htopZ'_eq : ∀ a b : Fin 4,
        (initialOfCoords z').topS (FaceSystem.const schwarzianBKP) a =
          (initialOfCoords z').topS (FaceSystem.const schwarzianBKP) b := by
      intro a b
      have hc := congrArg (MvPolynomial.eval z')
        (crossPolyS_eq_zero_of_genericAgreeS hS0_MA hS0_GA a b)
      rw [crossPolyS, map_zero, map_sub, map_mul, map_mul, sub_eq_zero] at hc
      have hAa : eval z' (upperAS (FaceSystem.const schwarzianBKP) a) ≠ 0 := by
        rw [eval_upperAS hS0_MA z' a (fun m ↦ hregZ'.1 _)]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hregZ'.1 _) (hregZ'.2 a)
      have hAb : eval z' (upperAS (FaceSystem.const schwarzianBKP) b) ≠ 0 := by
        rw [eval_upperAS hS0_MA z' b (fun m ↦ hregZ'.1 _)]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hregZ'.1 _) (hregZ'.2 b)
      rw [Initial.topS, Initial.topS,
          solve_upperFaceS_eq hS0_MA z' a (fun m ↦ hregZ'.1 _),
          solve_upperFaceS_eq hS0_MA z' b (fun m ↦ hregZ'.1 _),
          neg_div, neg_div, neg_inj, div_eq_div_iff hAa hAb]
      exact hc
    -- And `topS S k = mob (gadj gR') (topS (const sBKP) k)` for every `k : Fin 4`!
    have htopS_eq : ∀ k : Fin 4,
        (initialOfCoords z).topS S k =
          mob (gadj gR') ((initialOfCoords z').topS (FaceSystem.const schwarzianBKP) k) := by
      intro k
      have hgadjR : gdet (gadj gR) ≠ 0 := by rw [gdet_gadj]; exact hR
      have h1 : (initialOfCoords z).topS S k =
          solve (sBKPLR (1, 0, 0, 1) gR')
            ((initialOfCoords z').upperFaceS (FaceSystem.const schwarzianBKP) k) := by
        fin_cases k
        · change solve (sBKPLR (gadj gR) gR') (face (z 1) (z 5) (z 6) (z 7)
            ((initialOfCoords z).lowerSolveS S 0) ((initialOfCoords z).lowerSolveS S 1)
            ((initialOfCoords z).lowerSolveS S 2)) = _
          rw [(hlow_S 0).2, (hlow_S 1).2, (hlow_S 2).2,
              solve_sBKPLR_upper_gauge (gadj gR) gR' hgadjR _ _ _ _ _ _ _
                (hlow_S 0).1 (hlow_S 1).1 (hlow_S 2).1]
          rfl
        · change solve (sBKPLR (gadj gR) gR') (face (z 2) (z 5) (z 8) (z 9)
            ((initialOfCoords z).lowerSolveS S 0) ((initialOfCoords z).lowerSolveS S 1)
            ((initialOfCoords z).lowerSolveS S 3)) = _
          rw [(hlow_S 0).2, (hlow_S 1).2, (hlow_S 3).2,
              solve_sBKPLR_upper_gauge (gadj gR) gR' hgadjR _ _ _ _ _ _ _
                (hlow_S 0).1 (hlow_S 1).1 (hlow_S 3).1]
          rfl
        · change solve (sBKPLR (gadj gR) gR') (face (z 3) (z 6) (z 8) (z 10)
            ((initialOfCoords z).lowerSolveS S 0) ((initialOfCoords z).lowerSolveS S 2)
            ((initialOfCoords z).lowerSolveS S 3)) = _
          rw [(hlow_S 0).2, (hlow_S 2).2, (hlow_S 3).2,
              solve_sBKPLR_upper_gauge (gadj gR) gR' hgadjR _ _ _ _ _ _ _
                (hlow_S 0).1 (hlow_S 2).1 (hlow_S 3).1]
          rfl
        · change solve (sBKPLR (gadj gR) gR') (face (z 4) (z 7) (z 9) (z 10)
            ((initialOfCoords z).lowerSolveS S 1) ((initialOfCoords z).lowerSolveS S 2)
            ((initialOfCoords z).lowerSolveS S 3)) = _
          rw [(hlow_S 1).2, (hlow_S 2).2, (hlow_S 3).2,
              solve_sBKPLR_upper_gauge (gadj gR) gR' hgadjR _ _ _ _ _ _ _
                (hlow_S 1).1 (hlow_S 2).1 (hlow_S 3).1]
          rfl
      have h2_sl : slope (sBKPLR (1, 0, 0, 1) gR')
          ((initialOfCoords z').upperFaceS (FaceSystem.const schwarzianBKP) k) ≠ 0 := by
        have hk := hregS.2 k
        fin_cases k
        · change slope (sBKPLR (gadj gR) gR') (face (z 1) (z 5) (z 6) (z 7)
            ((initialOfCoords z).lowerSolveS S 0) ((initialOfCoords z).lowerSolveS S 1)
            ((initialOfCoords z).lowerSolveS S 2)) ≠ 0 at hk
          rw [(hlow_S 0).2, (hlow_S 1).2, (hlow_S 2).2,
              slope_sBKPLR_upper_gauge (gadj gR) gR' _ _ _ _ _ _ _
                (hlow_S 0).1 (hlow_S 1).1 (hlow_S 2).1] at hk
          exact right_ne_zero_of_mul hk
        · change slope (sBKPLR (gadj gR) gR') (face (z 2) (z 5) (z 8) (z 9)
            ((initialOfCoords z).lowerSolveS S 0) ((initialOfCoords z).lowerSolveS S 1)
            ((initialOfCoords z).lowerSolveS S 3)) ≠ 0 at hk
          rw [(hlow_S 0).2, (hlow_S 1).2, (hlow_S 3).2,
              slope_sBKPLR_upper_gauge (gadj gR) gR' _ _ _ _ _ _ _
                (hlow_S 0).1 (hlow_S 1).1 (hlow_S 3).1] at hk
          exact right_ne_zero_of_mul hk
        · change slope (sBKPLR (gadj gR) gR') (face (z 3) (z 6) (z 8) (z 10)
            ((initialOfCoords z).lowerSolveS S 0) ((initialOfCoords z).lowerSolveS S 2)
            ((initialOfCoords z).lowerSolveS S 3)) ≠ 0 at hk
          rw [(hlow_S 0).2, (hlow_S 2).2, (hlow_S 3).2,
              slope_sBKPLR_upper_gauge (gadj gR) gR' _ _ _ _ _ _ _
                (hlow_S 0).1 (hlow_S 2).1 (hlow_S 3).1] at hk
          exact right_ne_zero_of_mul hk
        · change slope (sBKPLR (gadj gR) gR') (face (z 4) (z 7) (z 9) (z 10)
            ((initialOfCoords z).lowerSolveS S 1) ((initialOfCoords z).lowerSolveS S 2)
            ((initialOfCoords z).lowerSolveS S 3)) ≠ 0 at hk
          rw [(hlow_S 1).2, (hlow_S 2).2, (hlow_S 3).2,
              slope_sBKPLR_upper_gauge (gadj gR) gR' _ _ _ _ _ _ _
                (hlow_S 1).1 (hlow_S 2).1 (hlow_S 3).1] at hk
          exact right_ne_zero_of_mul hk
      set uf := (initialOfCoords z').upperFaceS (FaceSystem.const schwarzianBKP) k
      have hu0 : update uf 0 (mob (1, 0, 0, 1) (uf 0)) = uf := by
        funext m; fin_cases m <;> simp [mob, update]
      have hAs : slope schwarzianBKP uf ≠ 0 := hregZ'.2 k
      rw [slope_sBKPLR_eq (1, 0, 0, 1) gR' uf (by simp), hu0] at h2_sl
      simp only [zero_mul, zero_add, one_mul] at h2_sl
      have hden' : -gR'.2.2.1 * solve schwarzianBKP uf + gR'.1 ≠ 0 := by
        intro h0; apply h2_sl
        have : gR'.1 * slope schwarzianBKP uf + gR'.2.2.1 * schwarzianBKP (update uf 7 0) =
            slope schwarzianBKP uf * (-gR'.2.2.1 * (-schwarzianBKP (update uf 7 0) /
              slope schwarzianBKP uf) + gR'.1) := by field_simp [hAs]; ring
        rw [this]; simpa [solve] using mul_eq_zero_of_right (slope schwarzianBKP uf) h0
      rw [h1, (solve_sBKPLR_eq_mob_gadj (1, 0, 0, 1) gR' uf (by simp) (by rw [hu0]; exact hAs)
        (by rw [hu0]; exact hden')).2, hu0]
      rfl
    have htop_ij : (initialOfCoords z).topS S i = (initialOfCoords z).topS S j := by
      rw [htopS_eq i, htopS_eq j, htopZ'_eq i j]
    have hAi : eval z (upperAS S i) ≠ 0 := by
      rw [eval_upperAS hMA z i (fun m ↦ hregS.1 _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hregS.1 _) (hregS.2 i)
    have hAj : eval z (upperAS S j) ≠ 0 := by
      rw [eval_upperAS hMA z j (fun m ↦ hregS.1 _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hregS.1 _) (hregS.2 j)
    rw [Initial.topS, Initial.topS,
        solve_upperFaceS_eq hMA z i (fun m ↦ hregS.1 _),
        solve_upperFaceS_eq hMA z j (fun m ↦ hregS.1 _),
        neg_div, neg_div, neg_inj, div_eq_div_iff hAi hAj] at htop_ij
    rw [crossPolyS, map_sub, map_mul, map_mul, sub_eq_zero]
    exact htop_ij
  -- Step 3: Conclude `GenericAgreeS S` using `gS ≠ 0`!
  refine ⟨gS, hgS_ne, fun z hz ↦ ?_⟩
  have hreg := (eval_gS_ne z).mp hz
  have htop : ∀ i j : Fin 4, (initialOfCoords z).topS S i = (initialOfCoords z).topS S j := by
    intro i j
    have hc := congrArg (MvPolynomial.eval z) (hCross0 i j)
    rw [crossPolyS, map_zero, map_sub, map_mul, map_mul, sub_eq_zero] at hc
    have hAi : eval z (upperAS S i) ≠ 0 := by
      rw [eval_upperAS hMA z i (fun m ↦ hreg.1 _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hreg.1 _) (hreg.2 i)
    have hAj : eval z (upperAS S j) ≠ 0 := by
      rw [eval_upperAS hMA z j (fun m ↦ hreg.1 _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hreg.1 _) (hreg.2 j)
    rw [Initial.topS, Initial.topS,
        solve_upperFaceS_eq hMA z i (fun m ↦ hreg.1 _),
        solve_upperFaceS_eq hMA z j (fun m ↦ hreg.1 _),
        neg_div, neg_div, neg_inj, div_eq_div_iff hAi hAj]
    exact hc
  exact ⟨hreg, htop 0 1, htop 0 2, htop 0 3⟩

/-- Constant 8-face `sBKP^γ` satisfies `GenericAgreeS` (`[CharZero K]`). -/
theorem sBKPγ8_const_genericAgreeS [CharZero K] {γ : K × K × K × K} (hγ : gdet γ ≠ 0) :
    GenericAgreeS (sBKPγ8System (fun _ ↦ γ) (fun _ ↦ γ)) := by
  have heq : sBKPγ8System (fun _ ↦ γ) (fun _ ↦ γ) =
      sBKPLR8System (fun _ ↦ gadj γ) (fun _ ↦ γ) (fun _ ↦ gadj γ) (fun _ ↦ γ) := by
    simp only [sBKPγ8System, sBKPLR8System]
    congr 1 <;> (funext _ f; exact (sBKPLR_gadj_eq_evalP_sBKPγ _ f).symm)
  rw [heq]
  exact sBKPLR8_wtGauge_genericAgreeS (by rw [gdet_gadj]; exact hγ) hγ hγ

/-! ## Part 2: Complete 8-Face & 4-Face `sBKP^γ` Rigidity -/

/-- If `bN g₂ (mob (gadj g₁) x) x = 0` for all `x` outside a finite set, then `PEq g₁ g₂`. -/
private theorem peq_of_bN_mobAdj_zero [Infinite K] {g₁ g₂ : K × K × K × K}
    (h1 : gdet g₁ ≠ 0) (h2 : gdet g₂ ≠ 0) (S : Finset K)
    (hzero : ∀ x : K, x ∉ S → -g₁.2.2.1 * x + g₁.1 ≠ 0 →
      bN g₂ (mob (gadj g₁) x) x = 0) :
    PEq g₁ g₂ := by
  classical
  obtain ⟨a₁, b₁, c₁, d₁⟩ := g₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := g₂
  simp only [gdet] at h1 h2
  -- Quadratic `P(x) = A x² + B x + C` vanishes outside `S ∪ {a₁/c₁}`:
  let A : K := c₁ * d₂ - c₂ * d₁
  let B : K := a₂ * d₁ + b₁ * c₂ - a₁ * d₂ - b₂ * c₁
  let C' : K := a₁ * b₂ - a₂ * b₁
  let S' : Finset K := insert (a₁ / c₁) S
  have hP : ∀ x : K, x ∉ S' → A * x ^ 2 + B * x + C' = 0 := by
    intro x hx
    have hxS : x ∉ S := fun h ↦ hx (Finset.mem_insert_of_mem h)
    have hden : -c₁ * x + a₁ ≠ 0 := by
      intro h0
      by_cases hc₁ : c₁ = 0
      · rw [hc₁, neg_zero, zero_mul, zero_add] at h0
        exact h1 (by rw [hc₁, h0]; ring)
      · apply hx
        have hx_eq : x = a₁ / c₁ := by
          rw [eq_div_iff hc₁, mul_comm]; linear_combination -h0
        rw [hx_eq]; exact Finset.mem_insert_self _ _
    have hz := hzero x hxS hden
    simp only [bN, mob, gadj] at hz
    have hmul := congrArg (· * (-c₁ * x + a₁)) hz
    simp only [zero_mul] at hmul
    have hcalc : ((d₁ * x + -b₁) / (-c₁ * x + a₁) * (-c₂ * x + a₂) - (d₂ * x - b₂)) *
        (-c₁ * x + a₁) = A * x ^ 2 + B * x + C' := by
      rw [sub_mul, mul_right_comm, div_mul_cancel₀ _ hden]
      simp only [A, B, C']; ring
    rwa [hcalc] at hmul
  -- Pick 3 distinct points outside `S'` to force `A = B = C' = 0`!
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset S'
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset (insert t₀ S')
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ (insert t₀ S'))
  have h01 : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ ht₁ (by simp [h]))
  have h02 : t₂ - t₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ ht₂ (by simp [h]))
  have h12 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ ht₂ (by simp [h]))
  have e0 := hP t₀ ht₀
  have e1 := hP t₁ (fun h ↦ ht₁ (Finset.mem_insert_of_mem h))
  have e2 := hP t₂ (fun h ↦ ht₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have q1 : A * (t₁ + t₀) + B = 0 := by
    have : (t₁ - t₀) * (A * (t₁ + t₀) + B) = 0 := by linear_combination e1 - e0
    exact (mul_eq_zero.mp this).resolve_left h01
  have q2 : A * (t₂ + t₀) + B = 0 := by
    have : (t₂ - t₀) * (A * (t₂ + t₀) + B) = 0 := by linear_combination e2 - e0
    exact (mul_eq_zero.mp this).resolve_left h02
  have hA : A = 0 := by
    have : (t₂ - t₁) * A = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.mp this).resolve_left h12
  have hB : B = 0 := by linear_combination q1 - (t₁ + t₀) * hA
  have hC : C' = 0 := by linear_combination e0 - t₀ ^ 2 * hA - t₀ * hB
  -- Deduce `PEq (a₁,b₁,c₁,d₁) (a₂,b₂,c₂,d₂)` from `A = B = C' = 0` and `det ≠ 0`:
  by_cases ha₁ : a₁ = 0
  · subst ha₁
    have hb₁ : b₁ ≠ 0 := fun h ↦ h1 (by rw [h]; ring)
    have hc₁ : c₁ ≠ 0 := fun h ↦ h1 (by rw [h]; ring)
    have ha₂ : a₂ = 0 := by
      have : a₂ * b₁ = 0 := by linear_combination -hC
      exact (mul_eq_zero.mp this).resolve_right hb₁
    subst ha₂
    have hb₂ : b₂ ≠ 0 := fun h ↦ h2 (by rw [h]; ring)
    refine ⟨b₂ / b₁, div_ne_zero hb₂ hb₁, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by field_simp [hb₁], ?_, ?_⟩
    · have : b₁ * c₂ = b₂ * c₁ := by linear_combination hB
      field_simp [hb₁]; linear_combination this
    · have hc2 : c₂ = b₂ / b₁ * c₁ := by
        have : b₁ * c₂ = b₂ * c₁ := by linear_combination hB
        field_simp [hb₁]; linear_combination this
      have : c₁ * (d₂ - b₂ / b₁ * d₁) = 0 := by
        have hA' : c₁ * d₂ - c₂ * d₁ = 0 := hA
        rw [hc2] at hA'; linear_combination hA'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc₁)
  · have ha₂ : a₂ ≠ 0 := fun h ↦ by
      have hb₂ : b₂ = 0 := by
        have : a₁ * b₂ = 0 := by linear_combination hC + b₁ * h
        exact (mul_eq_zero.mp this).resolve_left ha₁
      exact h2 (by rw [h, hb₂]; ring)
    set l := a₂ / a₁
    have hl : l ≠ 0 := div_ne_zero ha₂ ha₁
    have ea : a₂ = l * a₁ := by simp only [l]; field_simp [ha₁]
    have eb : b₂ = l * b₁ := by
      have : a₁ * (b₂ - l * b₁) = 0 := by
        have hC' : a₁ * b₂ - a₂ * b₁ = 0 := hC
        rw [ea] at hC'; linear_combination hC'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha₁)
    have hB' : b₁ * (c₂ - l * c₁) - a₁ * (d₂ - l * d₁) = 0 := by
      have hB0 : a₂ * d₁ + b₁ * c₂ - a₁ * d₂ - b₂ * c₁ = 0 := hB
      rw [ea, eb] at hB0; linear_combination hB0
    have hA' : c₁ * (d₂ - l * d₁) - d₁ * (c₂ - l * c₁) = 0 := by
      have hA0 : c₁ * d₂ - c₂ * d₁ = 0 := hA
      linear_combination hA0
    have ec : c₂ = l * c₁ := by
      have : (a₁ * d₁ - b₁ * c₁) * (c₂ - l * c₁) = 0 := by
        linear_combination -c₁ * hB' - a₁ * hA'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1)
    have ed : d₂ = l * d₁ := by
      have : a₁ * (d₂ - l * d₁) = 0 := by
        rw [ec] at hB'; linear_combination -hB'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha₁)
    exact ⟨l, hl, by simp [ea, eb, ec, ed]⟩

/-- Strict injectivity of `solve (evalP (sBKPγ γ))` in slot 6 (`x6 ↦ solve`). -/
private theorem sBKPγ_solve_inj_slot6 {γ : K × K × K × K} (hγ : gdet γ ≠ 0)
    {x0 x1 x2 x3 x4 x5 y1 y2 : K}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) (h45 : x4 ≠ x5)
    (hb4 : bN γ x4 x0 ≠ 0) (hb5 : bN γ x5 x0 ≠ 0)
    (hs1 : slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 y1) ≠ 0)
    (hs2 : slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 y2) ≠ 0)
    (heq : solve (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 y1) =
           solve (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 y2)) :
    y1 = y2 := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [gdet] at hγ
  simp only [bN] at hb4 hb5
  have hMA : MultiAffine (evalP (sBKPγ (a, b, c, d))) := by
    have h : evalP (sBKPγ (a, b, c, d)) = sBKPLR (gadj (a, b, c, d)) (a, b, c, d) :=
      funext (fun f ↦ (sBKPLR_gadj_eq_evalP_sBKPγ _ f).symm)
    rw [h]; exact multiAffine_sBKPLR _ _
  let P0 : K → K := fun y ↦ evalP (sBKPγ (a, b, c, d)) (update (face x0 x1 x2 x3 x4 x5 y) 7 0)
  let Sl : K → K := fun y ↦ slope (evalP (sBKPγ (a, b, c, d))) (face x0 x1 x2 x3 x4 x5 y)
  have hP0_aff : ∀ y : K, P0 y = (P0 1 - P0 0) * y + P0 0 := fun y ↦ by
    set f0 := update (face x0 x1 x2 x3 x4 x5 0) 7 0
    have huf : ∀ t : K, update (face x0 x1 x2 x3 x4 x5 t) 7 0 = update f0 6 t := fun t ↦ by
      funext k; fin_cases k <;> simp [f0, face, update]
    dsimp only [P0]
    rw [huf y, huf 1, huf 0]
    have h := hMA f0 6 y
    linear_combination h
  have hSl_aff : ∀ y : K, Sl y = (Sl 1 - Sl 0) * y + Sl 0 := fun y ↦ by
    set f1 := update (face x0 x1 x2 x3 x4 x5 0) 7 1
    set f0 := update (face x0 x1 x2 x3 x4 x5 0) 7 0
    have huf1 : ∀ t : K, update (face x0 x1 x2 x3 x4 x5 t) 7 1 = update f1 6 t := fun t ↦ by
      funext k; fin_cases k <;> simp [f1, face, update]
    have huf0 : ∀ t : K, update (face x0 x1 x2 x3 x4 x5 t) 7 0 = update f0 6 t := fun t ↦ by
      funext k; fin_cases k <;> simp [f0, face, update]
    simp only [Sl, slope]
    rw [huf1 y, huf0 y, huf1 1, huf0 1, huf1 0, huf0 0]
    have h1 := hMA f1 6 y
    have h0 := hMA f0 6 y
    linear_combination h1 - h0
  rw [solve, solve, div_eq_div_iff hs1 hs2] at heq
  change -P0 y1 * Sl y2 = -P0 y2 * Sl y1 at heq
  rw [hP0_aff y1, hP0_aff y2, hSl_aff y1, hSl_aff y2] at heq
  have hW_eq : ((Sl 1 - Sl 0) * P0 0 - (P0 1 - P0 0) * Sl 0) * (y1 - y2) = 0 := by
    linear_combination heq
  have hW : (Sl 1 - Sl 0) * P0 0 - (P0 1 - P0 0) * Sl 0 =
      (x1 - x2) * (x1 - x3) * (x2 - x3) * (x4 - x5) * (a * d - b * c) *
      (x4 * (-c * x0 + a) - (d * x0 - b)) * (x5 * (-c * x0 + a) - (d * x0 - b)) := by
    simp [P0, Sl, evalP, eval_sBKPγ, slope, face, update]
    ring
  rw [hW] at hW_eq
  have hpre : (x1 - x2) * (x1 - x3) * (x2 - x3) * (x4 - x5) * (a * d - b * c) *
      (x4 * (-c * x0 + a) - (d * x0 - b)) * (x5 * (-c * x0 + a) - (d * x0 - b)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23))
      (sub_ne_zero.mpr h45)) hγ) hb4) hb5
  exact sub_eq_zero.mp ((mul_eq_zero.mp hW_eq).resolve_left hpre)

/-- Collapse of `sBKPγ γ` when `f 4 = f 5 = t`: slope factors cleanly and `solve = mob (gadj γ) (f 1)`. -/
private theorem sBKPγ_collapse_45 (γ : K × K × K × K) (x0 x1 x2 x3 t x6 : K) :
    slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 t t x6) =
      bN γ t x0 * (t - x6) * (x3 - x2) * (γ.1 - γ.2.2.1 * x1) ∧
    (slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 t t x6) ≠ 0 →
      solve (evalP (sBKPγ γ)) (face x0 x1 x2 x3 t t x6) = mob (gadj γ) x1) := by
  obtain ⟨a, b, c, d⟩ := γ
  have hsl : slope (evalP (sBKPγ (a, b, c, d))) (face x0 x1 x2 x3 t t x6) =
      bN (a, b, c, d) t x0 * (t - x6) * (x3 - x2) * (a - c * x1) := by
    simp [slope, evalP, eval_sBKPγ, bN, face, update]; ring
  refine ⟨hsl, fun hs ↦ ?_⟩
  have hden : -c * x1 + a ≠ 0 := by
    intro h0; apply hs; rw [hsl]; have : a - c * x1 = 0 := by linear_combination h0
    rw [this, mul_zero]
  rw [solve, mob, gadj, div_eq_div_iff hs hden, hsl]
  simp [evalP, eval_sBKPγ, bN, face, update]
  ring

/-- Collapse of `sBKPγ γ` when `f 2 = f 3 = t`: slope factors cleanly and `solve = mob (gadj γ) t`. -/
private theorem sBKPγ_collapse_23 (γ : K × K × K × K) (x0 x1 t x4 x5 x6 : K) :
    slope (evalP (sBKPγ γ)) (face x0 x1 t t x4 x5 x6) =
      (x1 - t) * (γ.2.2.1 * t - γ.1) * (x5 - x4) * bN γ x6 x0 ∧
    (slope (evalP (sBKPγ γ)) (face x0 x1 t t x4 x5 x6) ≠ 0 →
      solve (evalP (sBKPγ γ)) (face x0 x1 t t x4 x5 x6) = mob (gadj γ) t) := by
  obtain ⟨a, b, c, d⟩ := γ
  have hsl : slope (evalP (sBKPγ (a, b, c, d))) (face x0 x1 t t x4 x5 x6) =
      (x1 - t) * (c * t - a) * (x5 - x4) * bN (a, b, c, d) x6 x0 := by
    simp [slope, evalP, eval_sBKPγ, bN, face, update]; ring
  refine ⟨hsl, fun hs ↦ ?_⟩
  have hden : -c * t + a ≠ 0 := by
    intro h0; apply hs; rw [hsl]; have : c * t - a = 0 := by linear_combination -h0
    rw [this, mul_zero, zero_mul, zero_mul]
  rw [solve, mob, gadj, div_eq_div_iff hs hden, hsl]
  simp [evalP, eval_sBKPγ, bN, face, update]
  ring

/-- Helper: `slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 y)` is an affine function of `y`
which is nonzero at `y = x4` whenever `x1 ≠ x3, x5 ≠ x4, γ.2.2.1 * x2 ≠ γ.1, bN γ x4 x0 ≠ 0`. -/
private theorem sBKPγ_slope_slot6_at_x4 (γ : K × K × K × K) (x0 x1 x2 x3 x4 x5 : K) :
    slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 x4) =
      (x1 - x3) * (γ.2.2.1 * x2 - γ.1) * (x5 - x4) * bN γ x4 x0 := by
  obtain ⟨a, b, c, d⟩ := γ
  simp [slope, evalP, eval_sBKPγ, bN, face, update]; ring

/-- Helper: `slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 y)` has at most 1 root `y` whenever
its value at `x4` is nonzero. -/
private theorem sBKPγ_slope_slot6_at_most_one_root (γ : K × K × K × K) (x0 x1 x2 x3 x4 x5 : K)
    (hx4 : slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 x4) ≠ 0) :
    ∃ r : K, ∀ y : K, y ≠ r → slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 y) ≠ 0 := by
  have hMA : MultiAffine (evalP (sBKPγ γ)) := by
    have h : evalP (sBKPγ γ) = sBKPLR (gadj γ) γ :=
      funext (fun f ↦ (sBKPLR_gadj_eq_evalP_sBKPγ _ f).symm)
    rw [h]; exact multiAffine_sBKPLR _ _
  let s0 : K := slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 0)
  let s1 : K := slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 1)
  let α : K := s1 - s0
  let β : K := s0
  have hlin : ∀ y : K, slope (evalP (sBKPγ γ)) (face x0 x1 x2 x3 x4 x5 y) = α * y + β := by
    intro y
    set f1 := update (face x0 x1 x2 x3 x4 x5 0) 7 1
    set f0 := update (face x0 x1 x2 x3 x4 x5 0) 7 0
    have huf1 : ∀ t : K, update (face x0 x1 x2 x3 x4 x5 t) 7 1 = update f1 6 t := fun t ↦ by
      funext k; fin_cases k <;> simp [f1, face, update]
    have huf0 : ∀ t : K, update (face x0 x1 x2 x3 x4 x5 t) 7 0 = update f0 6 t := fun t ↦ by
      funext k; fin_cases k <;> simp [f0, face, update]
    simp only [α, β, s0, s1, slope]
    rw [huf1 y, huf0 y, huf1 1, huf0 1, huf1 0, huf0 0]
    have h1 := hMA f1 6 y
    have h0 := hMA f0 6 y
    linear_combination h1 - h0
  have hne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h; push Not at h
    apply hx4; rw [hlin, h.1, h.2]; ring
  by_cases hα : α = 0
  · refine ⟨0, fun y _ h0 ↦ ?_⟩
    rw [hlin, hα, zero_mul, zero_add] at h0
    exact (hne.resolve_left (not_not.mpr hα)) h0
  · refine ⟨-β / α, fun y hy h0 ↦ hy ?_⟩
    rw [hlin] at h0
    have : α * y = -β := by linear_combination h0
    rw [eq_div_iff hα, mul_comm]; exact this

/-- Helper: `y ↦ bN γ y x0` vanishes on at most 1 value of `y` when `gdet γ ≠ 0`. -/
private theorem bN_at_most_one_root {γ : K × K × K × K} (hγ : gdet γ ≠ 0) (x0 : K) :
    ∃ r : K, ∀ y : K, y ≠ r → bN γ y x0 ≠ 0 := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [gdet] at hγ
  have hne : -c * x0 + a ≠ 0 ∨ -(d * x0 - b) ≠ 0 := by
    by_contra h; push Not at h
    apply hγ
    have h1 : a = c * x0 := by linear_combination h.1
    have h2 : b = d * x0 := by linear_combination h.2
    rw [h1, h2]; ring
  by_cases hα : -c * x0 + a = 0
  · refine ⟨0, fun y _ h0 ↦ ?_⟩
    simp only [bN, hα, mul_zero, zero_sub] at h0
    exact (hne.resolve_left (not_not.mpr hα)) (by linear_combination h0)
  · refine ⟨(d * x0 - b) / (-c * x0 + a), fun y hy h0 ↦ hy ?_⟩
    simp only [bN] at h0
    have : y * (-c * x0 + a) = d * x0 - b := by linear_combination h0
    rw [eq_div_iff hα]; exact this

/-- Helper: `x ↦ γ.2.2.1 * x - γ.1` vanishes on at most 1 value of `x` when `gdet γ ≠ 0`. -/
private theorem cx_sub_a_at_most_one_root {γ : K × K × K × K} (hγ : gdet γ ≠ 0) :
    ∃ r : K, ∀ x : K, x ≠ r → γ.2.2.1 * x - γ.1 ≠ 0 := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [gdet] at hγ
  by_cases hc : c = 0
  · have ha : a ≠ 0 := fun h ↦ hγ (by rw [hc, h]; ring)
    exact ⟨0, fun x _ h0 ↦ ha (by simp only [hc, zero_mul, zero_sub, neg_eq_zero] at h0; exact h0)⟩
  · refine ⟨a / c, fun x hx h0 ↦ hx ?_⟩
    have : c * x = a := by linear_combination h0
    rw [eq_div_iff hc, mul_comm]; exact this

/-- **Single-edge rigidity (`L2 ~ U0`)**: over any infinite field `K`,
`GenericAgreeS (sBKPγ8System γL γU) → PEq (γL 2) (γU 0)`!
Proved on the slice `z 6 = z 7 = t` with free variable `z 10` and companion upper face `U1`. -/
private theorem sBKPγ8_edge_L2_U0 [Infinite K] {γL γU : Fin 4 → K × K × K × K}
    (hL : ∀ ℓ, gdet (γL ℓ) ≠ 0) (hU : ∀ i, gdet (γU i) ≠ 0)
    (hGA : GenericAgreeS (sBKPγ8System γL γU)) :
    PEq (γL 2) (γU 0) := by
  classical
  set S := sBKPγ8System γL γU
  have hMA : S.MultiAffine := sBKPγ8System_multiAffine γL γU
  have hC01 : crossPolyS S 0 1 = 0 := crossPolyS_eq_zero_of_genericAgreeS hMA hGA 0 1
  -- Contrapositive: if `¬ PEq (γL 2) (γU 0)`, pick `z1` with `bN (γU 0) (mob (gadj (γL 2)) z1) z1 ≠ 0`!
  by_contra hneq
  obtain ⟨rL2, hrL2⟩ := cx_sub_a_at_most_one_root (hL 2)
  have hex_z1 : ∃ z1 : K, - (γL 2).2.2.1 * z1 + (γL 2).1 ≠ 0 ∧
      bN (γU 0) (mob (gadj (γL 2)) z1) z1 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hneq (peq_of_bN_mobAdj_zero (hL 2) (hU 0) ∅ fun x _ hden ↦ hall x hden)
  obtain ⟨z1, hz1_den, hz1_bN⟩ := hex_z1
  set w2 : K := mob (gadj (γL 2)) z1
  -- Set `z0 := 0` and pick `z2, z3, z4, t, z5, z8, z9` sequentially avoiding finite bad sets:
  obtain ⟨rL0, hrL0⟩ := cx_sub_a_at_most_one_root (hL 0)
  obtain ⟨rL1, hrL1⟩ := cx_sub_a_at_most_one_root (hL 1)
  obtain ⟨rL3, hrL3⟩ := cx_sub_a_at_most_one_root (hL 3)
  obtain ⟨rU0, hrU0⟩ := cx_sub_a_at_most_one_root (hU 0)
  obtain ⟨rU1, hrU1⟩ := cx_sub_a_at_most_one_root (hU 1)
  obtain ⟨bL0, hbL0⟩ := bN_at_most_one_root (hL 0) 0
  obtain ⟨bL1, hbL1⟩ := bN_at_most_one_root (hL 1) 0
  obtain ⟨bL2, hbL2⟩ := bN_at_most_one_root (hL 2) 0
  obtain ⟨bL3, hbL3⟩ := bN_at_most_one_root (hL 3) 0
  obtain ⟨z2, hz2⟩ := Infinite.exists_notMem_finset ({z1, rL0, rL1, rL3} : Finset K)
  have hz2_1 : z1 ≠ z2 := fun h ↦ hz2 (by simp [h])
  have hz2_L0 : (γL 0).2.2.1 * z2 - (γL 0).1 ≠ 0 := hrL0 z2 (fun h ↦ hz2 (by simp [h]))
  have hz2_L1 : (γL 1).2.2.1 * z2 - (γL 1).1 ≠ 0 := hrL1 z2 (fun h ↦ hz2 (by simp [h]))
  obtain ⟨z3, hz3⟩ := Infinite.exists_notMem_finset ({z1, z2, rL0, rL3} : Finset K)
  have hz3_1 : z1 ≠ z3 := fun h ↦ hz3 (by simp [h])
  have hz3_2 : z2 ≠ z3 := fun h ↦ hz3 (by simp [h])
  have hz3_L3 : (γL 3).2.2.1 * z3 - (γL 3).1 ≠ 0 := hrL3 z3 (fun h ↦ hz3 (by simp [h]))
  obtain ⟨z4, hz4⟩ := Infinite.exists_notMem_finset ({z1, z2, z3, rL1, rL3} : Finset K)
  have hz4_1 : z1 ≠ z4 := fun h ↦ hz4 (by simp [h])
  have hz4_2 : z2 ≠ z4 := fun h ↦ hz4 (by simp [h])
  have hz4_3 : z3 ≠ z4 := fun h ↦ hz4 (by simp [h])
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({z1, z2, z3, z4, rU0, bL0, bL1, bL2} : Finset K)
  have ht_U0 : (γU 0).2.2.1 * t - (γU 0).1 ≠ 0 := hrU0 t (fun h ↦ ht (by simp [h]))
  have ht_bL0 : bN (γL 0) t 0 ≠ 0 := hbL0 t (fun h ↦ ht (by simp [h]))
  have ht_bL1 : bN (γL 1) t 0 ≠ 0 := hbL1 t (fun h ↦ ht (by simp [h]))
  have ht_bL2 : bN (γL 2) t 0 ≠ 0 := hbL2 t (fun h ↦ ht (by simp [h]))
  obtain ⟨z5, hz5⟩ := Infinite.exists_notMem_finset ({t, bL0, bL1} : Finset K)
  have hz5_t : z5 ≠ t := fun h ↦ hz5 (by simp [h])
  have hz5_bL0 : bN (γL 0) z5 0 ≠ 0 := hbL0 z5 (fun h ↦ hz5 (by simp [h]))
  have hz5_bL1 : bN (γL 1) z5 0 ≠ 0 := hbL1 z5 (fun h ↦ hz5 (by simp [h]))
  -- Pick `z8` avoiding `z5, t, bL3, rU1`, the 1 root of `slope (lower 0)`, and the ≤1 value giving `bN (γU 1) w0 z2 = 0`:
  have hL0_x4 : slope (evalP (sBKPγ (γL 0))) (face 0 z1 z2 z3 z5 t z5) ≠ 0 := by
    rw [sBKPγ_slope_slot6_at_x4]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz3_1) hz2_L0)
      (sub_ne_zero.mpr hz5_t.symm)) hz5_bL0
  obtain ⟨rSl0, hrSl0⟩ := sBKPγ_slope_slot6_at_most_one_root (γL 0) 0 z1 z2 z3 z5 t hL0_x4
  obtain ⟨bU1, hbU1⟩ := bN_at_most_one_root (hU 1) z2
  -- At most one `z8` (with `z8 ≠ rSl0`) has `w0(z8) = bU1` by `sBKPγ_solve_inj_slot6`!
  let w0Fn : K → K := fun x ↦ solve (evalP (sBKPγ (γL 0))) (face 0 z1 z2 z3 z5 t x)
  have hex_z8 : ∃ z8 : K, z8 ≠ z5 ∧ z8 ≠ t ∧ z8 ≠ bL3 ∧ z8 ≠ rU1 ∧ z8 ≠ rSl0 ∧
      bN (γU 1) (w0Fn z8) z2 ≠ 0 := by
    let base8 : Finset K := {z5, t, bL3, rU1, rSl0}
    obtain ⟨u1, hu1⟩ := Infinite.exists_notMem_finset base8
    obtain ⟨u2, hu2⟩ := Infinite.exists_notMem_finset (insert u1 base8)
    have hu1_not : u1 ≠ z5 ∧ u1 ≠ t ∧ u1 ≠ bL3 ∧ u1 ≠ rU1 ∧ u1 ≠ rSl0 := by
      simp only [base8, Finset.mem_insert, Finset.mem_singleton, not_or] at hu1
      exact ⟨hu1.1, hu1.2.1, hu1.2.2.1, hu1.2.2.2.1, hu1.2.2.2.2⟩
    have hu2_not : u2 ≠ u1 ∧ u2 ≠ z5 ∧ u2 ≠ t ∧ u2 ≠ bL3 ∧ u2 ≠ rU1 ∧ u2 ≠ rSl0 := by
      simp only [base8, Finset.mem_insert, Finset.mem_singleton, not_or] at hu2
      exact ⟨hu2.1, hu2.2.1, hu2.2.2.1, hu2.2.2.2.1, hu2.2.2.2.2.1, hu2.2.2.2.2.2⟩
    by_cases hb1 : bN (γU 1) (w0Fn u1) z2 ≠ 0
    · exact ⟨u1, hu1_not.1, hu1_not.2.1, hu1_not.2.2.1, hu1_not.2.2.2.1, hu1_not.2.2.2.2, hb1⟩
    · refine ⟨u2, hu2_not.2.1, hu2_not.2.2.1, hu2_not.2.2.2.1, hu2_not.2.2.2.2.1,
        hu2_not.2.2.2.2.2, fun hb2 ↦ hu2_not.1 ?_⟩
      have heq_w : w0Fn u2 = w0Fn u1 := by
        have e1 : w0Fn u1 = bU1 := by by_contra h; exact hb1 (hbU1 _ h)
        have e2 : w0Fn u2 = bU1 := by by_contra h; exact hbU1 _ h hb2
        rw [e1, e2]
      exact sBKPγ_solve_inj_slot6 (hL 0) hz2_1 hz3_1 hz3_2 hz5_t hz5_bL0 ht_bL0
        (hrSl0 u2 hu2_not.2.2.2.2.2) (hrSl0 u1 hu1_not.2.2.2.2) heq_w
  obtain ⟨z8, hz8_5, hz8_t, hz8_bL3, hz8_rU1, hz8_rSl0, hw0_bU1⟩ := hex_z8
  set w0 : K := w0Fn z8
  have hSl0 : slope (evalP (sBKPγ (γL 0))) (face 0 z1 z2 z3 z5 t z8) ≠ 0 := hrSl0 z8 hz8_rSl0
  have hz8_bL3' : bN (γL 3) z8 0 ≠ 0 := hbL3 z8 hz8_bL3
  have hz8_U1 : (γU 1).2.2.1 * z8 - (γU 1).1 ≠ 0 := hrU1 z8 hz8_rU1
  -- Pick `z9` avoiding `z5, z8, t, bL3, rSl1` AND avoiding `w1(z9) = w0` AND `bN (γU 1) w1(z9) z2 = 0`:
  have hL1_x4 : slope (evalP (sBKPγ (γL 1))) (face 0 z1 z2 z4 z5 t z5) ≠ 0 := by
    rw [sBKPγ_slope_slot6_at_x4]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz4_1) hz2_L1)
      (sub_ne_zero.mpr hz5_t.symm)) hz5_bL1
  obtain ⟨rSl1, hrSl1⟩ := sBKPγ_slope_slot6_at_most_one_root (γL 1) 0 z1 z2 z4 z5 t hL1_x4
  let w1Fn : K → K := fun x ↦ solve (evalP (sBKPγ (γL 1))) (face 0 z1 z2 z4 z5 t x)
  have hex_z9 : ∃ z9 : K, z9 ≠ z5 ∧ z9 ≠ z8 ∧ z9 ≠ t ∧ z9 ≠ bL3 ∧ z9 ≠ rSl1 ∧
      w1Fn z9 ≠ w0 ∧ bN (γU 1) (w1Fn z9) z2 ≠ 0 := by
    let base9 : Finset K := {z5, z8, t, bL3, rSl1}
    obtain ⟨u1, hu1⟩ := Infinite.exists_notMem_finset base9
    obtain ⟨u2, hu2⟩ := Infinite.exists_notMem_finset (insert u1 base9)
    obtain ⟨u3, hu3⟩ := Infinite.exists_notMem_finset (insert u2 (insert u1 base9))
    have hinj : ∀ a b : K, a ≠ rSl1 → b ≠ rSl1 → w1Fn a = w1Fn b → a = b :=
      fun a b ha hb ↦ sBKPγ_solve_inj_slot6 (hL 1) hz2_1 hz4_1 hz4_2 hz5_t hz5_bL1 ht_bL1
        (hrSl1 a ha) (hrSl1 b hb)
    have m1 : u1 ∉ base9 := hu1
    have m2 : u2 ≠ u1 ∧ u2 ∉ base9 := ⟨fun h ↦ hu2 (by simp [h]), fun h ↦ hu2 (Finset.mem_insert_of_mem h)⟩
    have m3 : u3 ≠ u2 ∧ u3 ≠ u1 ∧ u3 ∉ base9 :=
      ⟨fun h ↦ hu3 (by simp [h]), fun h ↦ hu3 (by simp [h]),
       fun h ↦ hu3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
    have unpack : ∀ u : K, u ∉ base9 → u ≠ z5 ∧ u ≠ z8 ∧ u ≠ t ∧ u ≠ bL3 ∧ u ≠ rSl1 := by
      intro u hu; simp only [base9, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
    have p1 := unpack u1 m1; have p2 := unpack u2 m2.2; have p3 := unpack u3 m3.2.2
    -- Among 3 distinct injective values `w1Fn u1, w1Fn u2, w1Fn u3`, at least one avoids `{w0, bU1}`!
    by_cases h1 : w1Fn u1 ≠ w0 ∧ bN (γU 1) (w1Fn u1) z2 ≠ 0
    · exact ⟨u1, p1.1, p1.2.1, p1.2.2.1, p1.2.2.2.1, p1.2.2.2.2, h1.1, h1.2⟩
    · by_cases h2 : w1Fn u2 ≠ w0 ∧ bN (γU 1) (w1Fn u2) z2 ≠ 0
      · exact ⟨u2, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2.1, p2.2.2.2.2, h2.1, h2.2⟩
      · refine ⟨u3, p3.1, p3.2.1, p3.2.2.1, p3.2.2.2.1, p3.2.2.2.2, ?_, ?_⟩
        · intro he3
          have h12_w : w1Fn u1 ≠ w0 ∧ w1Fn u2 ≠ w0 :=
            ⟨fun e ↦ m3.2.1 (hinj u3 u1 p3.2.2.2.2 p1.2.2.2.2 (he3.trans e.symm)),
             fun e ↦ m3.1 (hinj u3 u2 p3.2.2.2.2 p2.2.2.2.2 (he3.trans e.symm))⟩
          have hb1 : bN (γU 1) (w1Fn u1) z2 = 0 := by
            by_contra hn; exact h1 ⟨h12_w.1, hn⟩
          have hb2 : bN (γU 1) (w1Fn u2) z2 = 0 := by
            by_contra hn; exact h2 ⟨h12_w.2, hn⟩
          have e1 : w1Fn u1 = bU1 := by by_contra hn; exact hbU1 _ hn hb1
          have e2 : w1Fn u2 = bU1 := by by_contra hn; exact hbU1 _ hn hb2
          exact m2.1 (hinj u2 u1 p2.2.2.2.2 p1.2.2.2.2 (e2.trans e1.symm))
        · intro hb3
          have e3 : w1Fn u3 = bU1 := by by_contra hn; exact hbU1 _ hn hb3
          have hb1 : bN (γU 1) (w1Fn u1) z2 ≠ 0 := fun h ↦ by
            have e1 : w1Fn u1 = bU1 := by by_contra hn; exact hbU1 _ hn h
            exact m3.2.1 (hinj u3 u1 p3.2.2.2.2 p1.2.2.2.2 (e3.trans e1.symm))
          have hb2 : bN (γU 1) (w1Fn u2) z2 ≠ 0 := fun h ↦ by
            have e2 : w1Fn u2 = bU1 := by by_contra hn; exact hbU1 _ hn h
            exact m3.1 (hinj u3 u2 p3.2.2.2.2 p2.2.2.2.2 (e3.trans e2.symm))
          have e1 : w1Fn u1 = w0 := by by_contra hn; exact h1 ⟨hn, hb1⟩
          have e2 : w1Fn u2 = w0 := by by_contra hn; exact h2 ⟨hn, hb2⟩
          exact m2.1 (hinj u2 u1 p2.2.2.2.2 p1.2.2.2.2 (e2.trans e1.symm))
  obtain ⟨z9, hz9_5, hz9_8, hz9_t, hz9_bL3, hz9_rSl1, hw1_w0, hw1_bU1⟩ := hex_z9
  set w1 : K := w1Fn z9
  have hSl1 : slope (evalP (sBKPγ (γL 1))) (face 0 z1 z2 z4 z5 t z9) ≠ 0 := hrSl1 z9 hz9_rSl1
  have hz9_bL3' : bN (γL 3) z9 0 ≠ 0 := hbL3 z9 hz9_bL3
  -- Finally pick TWO distinct `c₁ ≠ c₂` for `z 10` avoiding `t`, `rSl3`, and the ≤1 value giving `slope (upper 1) = 0`:
  have hL3_x4 : slope (evalP (sBKPγ (γL 3))) (face 0 z2 z3 z4 z8 z9 z8) ≠ 0 := by
    rw [sBKPγ_slope_slot6_at_x4]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz4_2) hz3_L3)
      (sub_ne_zero.mpr hz9_8)) hz8_bL3'
  obtain ⟨rSl3, hrSl3⟩ := sBKPγ_slope_slot6_at_most_one_root (γL 3) 0 z2 z3 z4 z8 z9 hL3_x4
  have hU1_x4 : slope (evalP (sBKPγ (γU 1))) (face z2 z5 z8 z9 w0 w1 w0) ≠ 0 := by
    rw [sBKPγ_slope_slot6_at_x4]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz9_5.symm) hz8_U1)
      (sub_ne_zero.mpr hw1_w0)) hw0_bU1
  obtain ⟨rU1w, hrU1w⟩ := sBKPγ_slope_slot6_at_most_one_root (γU 1) z2 z5 z8 z9 w0 w1 hU1_x4
  let w3Fn : K → K := fun c ↦ solve (evalP (sBKPγ (γL 3))) (face 0 z2 z3 z4 z8 z9 c)
  have hinj3 : ∀ a b : K, a ≠ rSl3 → b ≠ rSl3 → w3Fn a = w3Fn b → a = b :=
    fun a b ha hb ↦ sBKPγ_solve_inj_slot6 (hL 3) hz3_2 hz4_2 hz4_3 hz9_8.symm hz8_bL3' hz9_bL3'
      (hrSl3 a ha) (hrSl3 b hb)
  let base10 : Finset K := {t, rSl3}
  obtain ⟨u1, hu1⟩ := Infinite.exists_notMem_finset base10
  obtain ⟨u2, hu2⟩ := Infinite.exists_notMem_finset (insert u1 base10)
  obtain ⟨u3, hu3⟩ := Infinite.exists_notMem_finset (insert u2 (insert u1 base10))
  have p10 : ∀ u : K, u ∉ base10 → u ≠ t ∧ u ≠ rSl3 := by
    intro u hu; simp only [base10, Finset.mem_insert, Finset.mem_singleton, not_or] at hu; exact hu
  have q1 := p10 u1 hu1
  have q2 := p10 u2 (fun h ↦ hu2 (Finset.mem_insert_of_mem h))
  have q3 := p10 u3 (fun h ↦ hu3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have d12 : u2 ≠ u1 := fun h ↦ hu2 (by simp [h])
  have d13 : u3 ≠ u1 := fun h ↦ hu3 (by simp [h])
  have d23 : u3 ≠ u2 := fun h ↦ hu3 (by simp [h])
  -- Among 3 distinct `u1, u2, u3`, at least 2 satisfy `w3Fn u ≠ rU1w`!
  have hex_pair : ∃ c₁ c₂ : K, c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₁ ≠ rSl3 ∧ w3Fn c₁ ≠ rU1w ∧
      c₂ ≠ t ∧ c₂ ≠ rSl3 ∧ w3Fn c₂ ≠ rU1w := by
    by_cases h1 : w3Fn u1 = rU1w
    · refine ⟨u2, u3, d23.symm, q2.1, q2.2, ?_, q3.1, q3.2, ?_⟩
      · intro h; exact d12 (hinj3 u2 u1 q2.2 q1.2 (h.trans h1.symm))
      · intro h; exact d13 (hinj3 u3 u1 q3.2 q1.2 (h.trans h1.symm))
    · by_cases h2 : w3Fn u2 = rU1w
      · refine ⟨u1, u3, d13.symm, q1.1, q1.2, h1, q3.1, q3.2, ?_⟩
        intro h; exact d23 (hinj3 u3 u2 q3.2 q2.2 (h.trans h2.symm))
      · exact ⟨u1, u2, d12.symm, q1.1, q1.2, h1, q2.1, q2.2, h2⟩
  obtain ⟨c₁, c₂, hc12, hc1_t, hc1_r3, hc1_u1, hc2_t, hc2_r3, hc2_u1⟩ := hex_pair
  -- For any good `c`, evaluate `crossPolyS S 0 1 = 0` at `z(c) := ![0, z1, z2, z3, z4, z5, t, t, z8, z9, c]`!
  have htop_eq_mob : ∀ c : K, c ≠ t → c ≠ rSl3 → w3Fn c ≠ rU1w →
      solve (evalP (sBKPγ (γU 1))) (face z2 z5 z8 z9 w0 w1 (w3Fn c)) = mob (gadj (γU 0)) t := by
    intro c hc_t hc_r3 hc_u1
    let zc : Fin 11 → K := ![0, z1, z2, z3, z4, z5, t, t, z8, z9, c]
    have hlow_reg : ∀ ℓ : Fin 4, slope (S.lower ℓ) ((initialOfCoords zc).lowerFace ℓ) ≠ 0 := by
      intro ℓ; fin_cases ℓ
      · simpa [S, sBKPγ8System, zc, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃] using hSl0
      · simpa [S, sBKPγ8System, zc, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄] using hSl1
      · change slope (evalP (sBKPγ (γL 2))) (face 0 z1 z3 z4 t t c) ≠ 0
        rw [(sBKPγ_collapse_45 (γL 2) 0 z1 z3 z4 t c).1]
        have hden1 : (γL 2).1 - (γL 2).2.2.1 * z1 ≠ 0 := by
          intro h; apply hz1_den; linear_combination h
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht_bL2
          (sub_ne_zero.mpr hc_t.symm)) (sub_ne_zero.mpr hz4_3.symm)) hden1
      · simpa [S, sBKPγ8System, zc, initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄] using hrSl3 c hc_r3
    have hw2_eq : (initialOfCoords zc).lowerSolveS S 2 = w2 := by
      change solve (evalP (sBKPγ (γL 2))) (face 0 z1 z3 z4 t t c) = mob (gadj (γL 2)) z1
      exact (sBKPγ_collapse_45 (γL 2) 0 z1 z3 z4 t c).2 (hlow_reg 2)
    have hup0_sl : slope (S.upper 0) ((initialOfCoords zc).upperFaceS S 0) ≠ 0 := by
      change slope (evalP (sBKPγ (γU 0))) (face z1 z5 t t w0 w1 ((initialOfCoords zc).lowerSolveS S 2)) ≠ 0
      rw [hw2_eq, (sBKPγ_collapse_23 (γU 0) z1 z5 t w0 w1 w2).1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz5_t) ht_U0)
        (sub_ne_zero.mpr hw1_w0)) hz1_bN
    have hup0_top : (initialOfCoords zc).topS S 0 = mob (gadj (γU 0)) t := by
      change solve (evalP (sBKPγ (γU 0))) (face z1 z5 t t w0 w1 ((initialOfCoords zc).lowerSolveS S 2)) = _
      rw [hw2_eq]
      exact (sBKPγ_collapse_23 (γU 0) z1 z5 t w0 w1 w2).2 (by rwa [← hw2_eq])
    have hup1_sl : slope (S.upper 1) ((initialOfCoords zc).upperFaceS S 1) ≠ 0 := by
      change slope (evalP (sBKPγ (γU 1))) (face z2 z5 z8 z9 w0 w1 (w3Fn c)) ≠ 0
      exact hrU1w (w3Fn c) hc_u1
    have hA0 : eval zc (upperAS S 0) ≠ 0 := by
      rw [eval_upperAS hMA zc 0 (fun m ↦ hlow_reg _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_reg _) hup0_sl
    have hA1 : eval zc (upperAS S 1) ≠ 0 := by
      rw [eval_upperAS hMA zc 1 (fun m ↦ hlow_reg _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_reg _) hup1_sl
    have hev := congrArg (MvPolynomial.eval zc) hC01
    rw [crossPolyS, map_zero, map_sub, map_mul, map_mul, sub_eq_zero] at hev
    have htop01 : (initialOfCoords zc).topS S 0 = (initialOfCoords zc).topS S 1 := by
      rw [Initial.topS, Initial.topS,
          solve_upperFaceS_eq hMA zc 0 (fun m ↦ hlow_reg _),
          solve_upperFaceS_eq hMA zc 1 (fun m ↦ hlow_reg _),
          neg_div, neg_div, neg_inj, div_eq_div_iff hA0 hA1]
      exact hev
    rw [← hup0_top, htop01]
    rfl
  have e1 := htop_eq_mob c₁ hc1_t hc1_r3 hc1_u1
  have e2 := htop_eq_mob c₂ hc2_t hc2_r3 hc2_u1
  have hw3_eq : w3Fn c₁ = w3Fn c₂ :=
    sBKPγ_solve_inj_slot6 (hU 1) hz8_5.symm hz9_5.symm hz9_8.symm hw1_w0.symm hw0_bU1 hw1_bU1
      (hrU1w _ hc1_u1) (hrU1w _ hc2_u1) (e1.trans e2.symm)
  exact hc12 (hinj3 c₁ c₂ hc1_r3 hc2_r3 hw3_eq)

/-! ### `S₄` Direction-Swap Symmetries of `sBKPγ8System` -/

private theorem sBKPγ_swap12 (γ : K × K × K × K) (f : Fin 8 → K) :
    evalP (sBKPγ γ) (f ∘ swapPerm12) = -evalP (sBKPγ γ) f := by
  obtain ⟨a, b, c, d⟩ := γ
  simp [evalP, eval_sBKPγ, swapPerm12]; ring

private theorem sBKPγ_swap23 (γ : K × K × K × K) (f : Fin 8 → K) :
    evalP (sBKPγ γ) (f ∘ swapPerm23) = -evalP (sBKPγ γ) f := by
  obtain ⟨a, b, c, d⟩ := γ
  simp [evalP, eval_sBKPγ, swapPerm23]; ring

private theorem slope_sBKPγ_swap12 (γ : K × K × K × K) (f : Fin 8 → K) :
    slope (evalP (sBKPγ γ)) (f ∘ swapPerm12) = -slope (evalP (sBKPγ γ)) f := by
  rw [slope, slope]
  have h1 : update (f ∘ swapPerm12) 7 1 = update f 7 1 ∘ swapPerm12 := by
    funext k; fin_cases k <;> simp [swapPerm12, update]
  have h0 : update (f ∘ swapPerm12) 7 0 = update f 7 0 ∘ swapPerm12 := by
    funext k; fin_cases k <;> simp [swapPerm12, update]
  rw [h1, h0, sBKPγ_swap12, sBKPγ_swap12]; ring

private theorem solve_sBKPγ_swap12 (γ : K × K × K × K) (f : Fin 8 → K) :
    solve (evalP (sBKPγ γ)) (f ∘ swapPerm12) = solve (evalP (sBKPγ γ)) f := by
  rw [solve, solve, slope_sBKPγ_swap12]
  have h0 : update (f ∘ swapPerm12) 7 0 = update f 7 0 ∘ swapPerm12 := by
    funext k; fin_cases k <;> simp [swapPerm12, update]
  rw [h0, sBKPγ_swap12, neg_neg, div_neg, neg_div]

private theorem slope_sBKPγ_swap23 (γ : K × K × K × K) (f : Fin 8 → K) :
    slope (evalP (sBKPγ γ)) (f ∘ swapPerm23) = -slope (evalP (sBKPγ γ)) f := by
  rw [slope, slope]
  have h1 : update (f ∘ swapPerm23) 7 1 = update f 7 1 ∘ swapPerm23 := by
    funext k; fin_cases k <;> simp [swapPerm23, update]
  have h0 : update (f ∘ swapPerm23) 7 0 = update f 7 0 ∘ swapPerm23 := by
    funext k; fin_cases k <;> simp [swapPerm23, update]
  rw [h1, h0, sBKPγ_swap23, sBKPγ_swap23]; ring

private theorem solve_sBKPγ_swap23 (γ : K × K × K × K) (f : Fin 8 → K) :
    solve (evalP (sBKPγ γ)) (f ∘ swapPerm23) = solve (evalP (sBKPγ γ)) f := by
  rw [solve, solve, slope_sBKPγ_swap23]
  have h0 : update (f ∘ swapPerm23) 7 0 = update f 7 0 ∘ swapPerm23 := by
    funext k; fin_cases k <;> simp [swapPerm23, update]
  rw [h0, sBKPγ_swap23, neg_neg, div_neg, neg_div]

/-- Coordinate involution on `Fin 11` swapping directions `0 ↔ 1`. -/
private def perm11_01 : Equiv.Perm (Fin 11) where
  toFun := ![0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10]
  invFun := ![0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10]
  left_inv := by decide
  right_inv := by decide

/-- Coordinate involution on `Fin 11` swapping directions `1 ↔ 2`. -/
private def perm11_12 : Equiv.Perm (Fin 11) where
  toFun := ![0, 1, 3, 2, 4, 6, 5, 7, 8, 10, 9]
  invFun := ![0, 1, 3, 2, 4, 6, 5, 7, 8, 10, 9]
  left_inv := by decide
  right_inv := by decide

/-- Coordinate involution on `Fin 11` swapping directions `2 ↔ 3`. -/
private def perm11_23 : Equiv.Perm (Fin 11) where
  toFun := ![0, 1, 2, 4, 3, 5, 7, 6, 9, 8, 10]
  invFun := ![0, 1, 2, 4, 3, 5, 7, 6, 9, 8, 10]
  left_inv := by decide
  right_inv := by decide

private theorem sBKPγ8_swap01 {γL γU : Fin 4 → K × K × K × K}
    (hGA : GenericAgreeS (sBKPγ8System γL γU)) :
    GenericAgreeS (sBKPγ8System ![γL 0, γL 1, γL 3, γL 2] ![γU 1, γU 0, γU 2, γU 3]) := by
  obtain ⟨g, hg, hgz⟩ := hGA
  set S := sBKPγ8System γL γU
  set S' := sBKPγ8System ![γL 0, γL 1, γL 3, γL 2] ![γU 1, γU 0, γU 2, γU 3]
  refine ⟨rename perm11_01 g, fun h0 ↦ hg ((rename_injective perm11_01 perm11_01.injective)
    (by rw [h0, map_zero])), fun z hz ↦ ?_⟩
  rw [eval_rename] at hz
  obtain ⟨⟨hl, hu⟩, h01, h02, h03⟩ := hgz (z ∘ perm11_01) hz
  have hf0 : (initialOfCoords z).lowerFace 0 = (initialOfCoords (z ∘ perm11_01)).lowerFace 0 ∘ swapPerm12 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, perm11_01, swapPerm12]
  have hf1 : (initialOfCoords z).lowerFace 1 = (initialOfCoords (z ∘ perm11_01)).lowerFace 1 ∘ swapPerm12 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, perm11_01, swapPerm12]
  have hf2 : (initialOfCoords z).lowerFace 2 = (initialOfCoords (z ∘ perm11_01)).lowerFace 3 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, perm11_01]
  have hf3 : (initialOfCoords z).lowerFace 3 = (initialOfCoords (z ∘ perm11_01)).lowerFace 2 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, perm11_01]
  have hw0 : (initialOfCoords z).lowerSolveS S' 0 = (initialOfCoords (z ∘ perm11_01)).lowerSolveS S 0 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf0, solve_sBKPγ_swap12]
  have hw1 : (initialOfCoords z).lowerSolveS S' 1 = (initialOfCoords (z ∘ perm11_01)).lowerSolveS S 1 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf1, solve_sBKPγ_swap12]
  have hw2 : (initialOfCoords z).lowerSolveS S' 2 = (initialOfCoords (z ∘ perm11_01)).lowerSolveS S 3 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf2]
  have hw3 : (initialOfCoords z).lowerSolveS S' 3 = (initialOfCoords (z ∘ perm11_01)).lowerSolveS S 2 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf3]
  have hu0 : (initialOfCoords z).upperFaceS S' 0 = (initialOfCoords (z ∘ perm11_01)).upperFaceS S 1 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw1, hw2]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_01]
  have hu1 : (initialOfCoords z).upperFaceS S' 1 = (initialOfCoords (z ∘ perm11_01)).upperFaceS S 0 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw1, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_01]
  have hu2 : (initialOfCoords z).upperFaceS S' 2 = (initialOfCoords (z ∘ perm11_01)).upperFaceS S 2 ∘ swapPerm12 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw2, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_01, swapPerm12]
  have hu3 : (initialOfCoords z).upperFaceS S' 3 = (initialOfCoords (z ∘ perm11_01)).upperFaceS S 3 ∘ swapPerm12 := by
    simp only [Initial.upperFaceS]; rw [hw1, hw2, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_01, swapPerm12]
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases ℓ
    · change slope (evalP (sBKPγ (γL 0))) ((initialOfCoords z).lowerFace 0) ≠ 0; rw [hf0, slope_sBKPγ_swap12, neg_ne_zero]; exact hl 0
    · change slope (evalP (sBKPγ (γL 1))) ((initialOfCoords z).lowerFace 1) ≠ 0; rw [hf1, slope_sBKPγ_swap12, neg_ne_zero]; exact hl 1
    · change slope (evalP (sBKPγ (γL 3))) ((initialOfCoords z).lowerFace 2) ≠ 0; rw [hf2]; exact hl 3
    · change slope (evalP (sBKPγ (γL 2))) ((initialOfCoords z).lowerFace 3) ≠ 0; rw [hf3]; exact hl 2
  · fin_cases i
    · change slope (evalP (sBKPγ (γU 1))) ((initialOfCoords z).upperFaceS S' 0) ≠ 0; rw [hu0]; exact hu 1
    · change slope (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 1) ≠ 0; rw [hu1]; exact hu 0
    · change slope (evalP (sBKPγ (γU 2))) ((initialOfCoords z).upperFaceS S' 2) ≠ 0; rw [hu2, slope_sBKPγ_swap12, neg_ne_zero]; exact hu 2
    · change slope (evalP (sBKPγ (γU 3))) ((initialOfCoords z).upperFaceS S' 3) ≠ 0; rw [hu3, slope_sBKPγ_swap12, neg_ne_zero]; exact hu 3
  · change solve (evalP (sBKPγ (γU 1))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 1)
    rw [hu0, hu1]; exact h01.symm
  · change solve (evalP (sBKPγ (γU 1))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 2))) ((initialOfCoords z).upperFaceS S' 2)
    rw [hu0, hu2, solve_sBKPγ_swap12]; exact h01.symm.trans h02
  · change solve (evalP (sBKPγ (γU 1))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 3))) ((initialOfCoords z).upperFaceS S' 3)
    rw [hu0, hu3, solve_sBKPγ_swap12]; exact h01.symm.trans h03

private theorem sBKPγ8_swap12 {γL γU : Fin 4 → K × K × K × K}
    (hGA : GenericAgreeS (sBKPγ8System γL γU)) :
    GenericAgreeS (sBKPγ8System ![γL 0, γL 2, γL 1, γL 3] ![γU 0, γU 2, γU 1, γU 3]) := by
  obtain ⟨g, hg, hgz⟩ := hGA
  set S := sBKPγ8System γL γU
  set S' := sBKPγ8System ![γL 0, γL 2, γL 1, γL 3] ![γU 0, γU 2, γU 1, γU 3]
  refine ⟨rename perm11_12 g, fun h0 ↦ hg ((rename_injective perm11_12 perm11_12.injective)
    (by rw [h0, map_zero])), fun z hz ↦ ?_⟩
  rw [eval_rename] at hz
  obtain ⟨⟨hl, hu⟩, h01, h02, h03⟩ := hgz (z ∘ perm11_12) hz
  have hf0 : (initialOfCoords z).lowerFace 0 = (initialOfCoords (z ∘ perm11_12)).lowerFace 0 ∘ swapPerm23 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, perm11_12, swapPerm23]
  have hf1 : (initialOfCoords z).lowerFace 1 = (initialOfCoords (z ∘ perm11_12)).lowerFace 2 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, face, perm11_12]
  have hf2 : (initialOfCoords z).lowerFace 2 = (initialOfCoords (z ∘ perm11_12)).lowerFace 1 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, face, perm11_12]
  have hf3 : (initialOfCoords z).lowerFace 3 = (initialOfCoords (z ∘ perm11_12)).lowerFace 3 ∘ swapPerm12 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, perm11_12, swapPerm12]
  have hw0 : (initialOfCoords z).lowerSolveS S' 0 = (initialOfCoords (z ∘ perm11_12)).lowerSolveS S 0 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf0, solve_sBKPγ_swap23]
  have hw1 : (initialOfCoords z).lowerSolveS S' 1 = (initialOfCoords (z ∘ perm11_12)).lowerSolveS S 2 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf1]
  have hw2 : (initialOfCoords z).lowerSolveS S' 2 = (initialOfCoords (z ∘ perm11_12)).lowerSolveS S 1 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf2]
  have hw3 : (initialOfCoords z).lowerSolveS S' 3 = (initialOfCoords (z ∘ perm11_12)).lowerSolveS S 3 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf3, solve_sBKPγ_swap12]
  have hu0 : (initialOfCoords z).upperFaceS S' 0 = (initialOfCoords (z ∘ perm11_12)).upperFaceS S 0 ∘ swapPerm12 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw1, hw2]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_12, swapPerm12]
  have hu1 : (initialOfCoords z).upperFaceS S' 1 = (initialOfCoords (z ∘ perm11_12)).upperFaceS S 2 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw1, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_12]
  have hu2 : (initialOfCoords z).upperFaceS S' 2 = (initialOfCoords (z ∘ perm11_12)).upperFaceS S 1 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw2, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_12]
  have hu3 : (initialOfCoords z).upperFaceS S' 3 = (initialOfCoords (z ∘ perm11_12)).upperFaceS S 3 ∘ swapPerm23 := by
    simp only [Initial.upperFaceS]; rw [hw1, hw2, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_12, swapPerm23]
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases ℓ
    · change slope (evalP (sBKPγ (γL 0))) ((initialOfCoords z).lowerFace 0) ≠ 0; rw [hf0, slope_sBKPγ_swap23, neg_ne_zero]; exact hl 0
    · change slope (evalP (sBKPγ (γL 2))) ((initialOfCoords z).lowerFace 1) ≠ 0; rw [hf1]; exact hl 2
    · change slope (evalP (sBKPγ (γL 1))) ((initialOfCoords z).lowerFace 2) ≠ 0; rw [hf2]; exact hl 1
    · change slope (evalP (sBKPγ (γL 3))) ((initialOfCoords z).lowerFace 3) ≠ 0; rw [hf3, slope_sBKPγ_swap12, neg_ne_zero]; exact hl 3
  · fin_cases i
    · change slope (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 0) ≠ 0; rw [hu0, slope_sBKPγ_swap12, neg_ne_zero]; exact hu 0
    · change slope (evalP (sBKPγ (γU 2))) ((initialOfCoords z).upperFaceS S' 1) ≠ 0; rw [hu1]; exact hu 2
    · change slope (evalP (sBKPγ (γU 1))) ((initialOfCoords z).upperFaceS S' 2) ≠ 0; rw [hu2]; exact hu 1
    · change slope (evalP (sBKPγ (γU 3))) ((initialOfCoords z).upperFaceS S' 3) ≠ 0; rw [hu3, slope_sBKPγ_swap23, neg_ne_zero]; exact hu 3
  · change solve (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 2))) ((initialOfCoords z).upperFaceS S' 1)
    rw [hu0, hu1, solve_sBKPγ_swap12]; exact h02
  · change solve (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 1))) ((initialOfCoords z).upperFaceS S' 2)
    rw [hu0, hu2, solve_sBKPγ_swap12]; exact h01
  · change solve (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 3))) ((initialOfCoords z).upperFaceS S' 3)
    rw [hu0, hu3, solve_sBKPγ_swap12, solve_sBKPγ_swap23]; exact h03

private theorem sBKPγ8_swap23 {γL γU : Fin 4 → K × K × K × K}
    (hGA : GenericAgreeS (sBKPγ8System γL γU)) :
    GenericAgreeS (sBKPγ8System ![γL 1, γL 0, γL 2, γL 3] ![γU 0, γU 1, γU 3, γU 2]) := by
  obtain ⟨g, hg, hgz⟩ := hGA
  set S := sBKPγ8System γL γU
  set S' := sBKPγ8System ![γL 1, γL 0, γL 2, γL 3] ![γU 0, γU 1, γU 3, γU 2]
  refine ⟨rename perm11_23 g, fun h0 ↦ hg ((rename_injective perm11_23 perm11_23.injective)
    (by rw [h0, map_zero])), fun z hz ↦ ?_⟩
  rw [eval_rename] at hz
  obtain ⟨⟨hl, hu⟩, h01, h02, h03⟩ := hgz (z ∘ perm11_23) hz
  have hf0 : (initialOfCoords z).lowerFace 0 = (initialOfCoords (z ∘ perm11_23)).lowerFace 1 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, face, perm11_23]
  have hf1 : (initialOfCoords z).lowerFace 1 = (initialOfCoords (z ∘ perm11_23)).lowerFace 0 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, face, perm11_23]
  have hf2 : (initialOfCoords z).lowerFace 2 = (initialOfCoords (z ∘ perm11_23)).lowerFace 2 ∘ swapPerm23 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, perm11_23, swapPerm23]
  have hf3 : (initialOfCoords z).lowerFace 3 = (initialOfCoords (z ∘ perm11_23)).lowerFace 3 ∘ swapPerm23 := by
    funext k; fin_cases k <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, perm11_23, swapPerm23]
  have hw0 : (initialOfCoords z).lowerSolveS S' 0 = (initialOfCoords (z ∘ perm11_23)).lowerSolveS S 1 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf0]
  have hw1 : (initialOfCoords z).lowerSolveS S' 1 = (initialOfCoords (z ∘ perm11_23)).lowerSolveS S 0 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf1]
  have hw2 : (initialOfCoords z).lowerSolveS S' 2 = (initialOfCoords (z ∘ perm11_23)).lowerSolveS S 2 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf2, solve_sBKPγ_swap23]
  have hw3 : (initialOfCoords z).lowerSolveS S' 3 = (initialOfCoords (z ∘ perm11_23)).lowerSolveS S 3 := by
    simp only [Initial.lowerSolveS, S', S, sBKPγ8System, Matrix.cons_val, hf3, solve_sBKPγ_swap23]
  have hu0 : (initialOfCoords z).upperFaceS S' 0 = (initialOfCoords (z ∘ perm11_23)).upperFaceS S 0 ∘ swapPerm23 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw1, hw2]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_23, swapPerm23]
  have hu1 : (initialOfCoords z).upperFaceS S' 1 = (initialOfCoords (z ∘ perm11_23)).upperFaceS S 1 ∘ swapPerm23 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw1, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_23, swapPerm23]
  have hu2 : (initialOfCoords z).upperFaceS S' 2 = (initialOfCoords (z ∘ perm11_23)).upperFaceS S 3 := by
    simp only [Initial.upperFaceS]; rw [hw0, hw2, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_23]
  have hu3 : (initialOfCoords z).upperFaceS S' 3 = (initialOfCoords (z ∘ perm11_23)).upperFaceS S 2 := by
    simp only [Initial.upperFaceS]; rw [hw1, hw2, hw3]
    funext k; fin_cases k <;> simp [initialOfCoords, face, perm11_23]
  refine ⟨⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases ℓ
    · change slope (evalP (sBKPγ (γL 1))) ((initialOfCoords z).lowerFace 0) ≠ 0; rw [hf0]; exact hl 1
    · change slope (evalP (sBKPγ (γL 0))) ((initialOfCoords z).lowerFace 1) ≠ 0; rw [hf1]; exact hl 0
    · change slope (evalP (sBKPγ (γL 2))) ((initialOfCoords z).lowerFace 2) ≠ 0; rw [hf2, slope_sBKPγ_swap23, neg_ne_zero]; exact hl 2
    · change slope (evalP (sBKPγ (γL 3))) ((initialOfCoords z).lowerFace 3) ≠ 0; rw [hf3, slope_sBKPγ_swap23, neg_ne_zero]; exact hl 3
  · fin_cases i
    · change slope (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 0) ≠ 0; rw [hu0, slope_sBKPγ_swap23, neg_ne_zero]; exact hu 0
    · change slope (evalP (sBKPγ (γU 1))) ((initialOfCoords z).upperFaceS S' 1) ≠ 0; rw [hu1, slope_sBKPγ_swap23, neg_ne_zero]; exact hu 1
    · change slope (evalP (sBKPγ (γU 3))) ((initialOfCoords z).upperFaceS S' 2) ≠ 0; rw [hu2]; exact hu 3
    · change slope (evalP (sBKPγ (γU 2))) ((initialOfCoords z).upperFaceS S' 3) ≠ 0; rw [hu3]; exact hu 2
  · change solve (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 1))) ((initialOfCoords z).upperFaceS S' 1)
    rw [hu0, hu1, solve_sBKPγ_swap23, solve_sBKPγ_swap23]; exact h01
  · change solve (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 3))) ((initialOfCoords z).upperFaceS S' 2)
    rw [hu0, hu2, solve_sBKPγ_swap23]; exact h03
  · change solve (evalP (sBKPγ (γU 0))) ((initialOfCoords z).upperFaceS S' 0) =
      solve (evalP (sBKPγ (γU 2))) ((initialOfCoords z).upperFaceS S' 3)
    rw [hu0, hu3, solve_sBKPγ_swap23]; exact h02

/-- **Complete 8-Face `sBKP^γ` Rigidity Theorem (`[CharZero K]`)**:
An 8-face system placing `sBKP^{γL ℓ}` on lower face `ℓ` and `sBKP^{γU i}` on upper face `i`
(all 8 twists invertible) satisfies `GenericAgreeS` **if and only if** all 8 twists are projectively
equal to `γL 0`! -/
theorem sBKPγ8_genericAgreeS_iff [CharZero K] {γL γU : Fin 4 → K × K × K × K}
    (hL : ∀ ℓ, gdet (γL ℓ) ≠ 0) (hU : ∀ i, gdet (γU i) ≠ 0) :
    GenericAgreeS (sBKPγ8System γL γU) ↔
      (∀ ℓ : Fin 4, PEq (γL ℓ) (γL 0)) ∧ (∀ i : Fin 4, PEq (γU i) (γL 0)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  constructor
  · intro hGA
    -- 7 spanning-tree edges via `sBKPγ8_edge_L2_U0` + `S₄` swaps:
    have eL2U0 : PEq (γL 2) (γU 0) := sBKPγ8_edge_L2_U0 hL hU hGA
    have h12 := sBKPγ8_swap12 hGA
    have eL1U0 : PEq (γL 1) (γU 0) := sBKPγ8_edge_L2_U0
      (fun ℓ ↦ by fin_cases ℓ <;> simp [hL]) (fun i ↦ by fin_cases i <;> simp [hU]) h12
    have h23_12 := sBKPγ8_swap12 (sBKPγ8_swap23 hGA)
    have eL0U0 : PEq (γL 0) (γU 0) := sBKPγ8_edge_L2_U0
      (fun ℓ ↦ by fin_cases ℓ <;> simp [hL]) (fun i ↦ by fin_cases i <;> simp [hU]) h23_12
    have h01 := sBKPγ8_swap01 hGA
    have eL3U1 : PEq (γL 3) (γU 1) := sBKPγ8_edge_L2_U0
      (fun ℓ ↦ by fin_cases ℓ <;> simp [hL]) (fun i ↦ by fin_cases i <;> simp [hU]) h01
    have h12_01 := sBKPγ8_swap12 h01
    have eL1U1 : PEq (γL 1) (γU 1) := sBKPγ8_edge_L2_U0
      (fun ℓ ↦ by fin_cases ℓ <;> simp [hL]) (fun i ↦ by fin_cases i <;> simp [hU]) h12_01
    have h01_12 := sBKPγ8_swap01 h12
    have eL3U2 : PEq (γL 3) (γU 2) := sBKPγ8_edge_L2_U0
      (fun ℓ ↦ by fin_cases ℓ <;> simp [hL]) (fun i ↦ by fin_cases i <;> simp [hU]) h01_12
    have h01_12_23 := sBKPγ8_swap01 (sBKPγ8_swap12 (sBKPγ8_swap23 hGA))
    have eL3U3 : PEq (γL 3) (γU 3) := sBKPγ8_edge_L2_U0
      (fun ℓ ↦ by fin_cases ℓ <;> simp [hL]) (fun i ↦ by fin_cases i <;> simp [hU]) h01_12_23
    have eU0L0 : PEq (γU 0) (γL 0) := peq_symm eL0U0
    have eL1L0 : PEq (γL 1) (γL 0) := peq_trans eL1U0 eU0L0
    have eU1L0 : PEq (γU 1) (γL 0) := peq_trans (peq_symm eL1U1) eL1L0
    have eL3L0 : PEq (γL 3) (γL 0) := peq_trans eL3U1 eU1L0
    refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases ℓ
      · exact peq_refl _
      · exact eL1L0
      · exact peq_trans eL2U0 eU0L0
      · exact eL3L0
    · fin_cases i
      · exact eU0L0
      · exact eU1L0
      · exact peq_trans (peq_symm eL3U2) eL3L0
      · exact peq_trans (peq_symm eL3U3) eL3L0
  · rintro ⟨hpL, hpU⟩
    choose cL hcL hEqL using fun ℓ ↦ peq_symm (hpL ℓ)
    choose cU hcU hEqU using fun i ↦ peq_symm (hpU i)
    have hsys : sBKPγ8System γL γU =
        ⟨fun ℓ f ↦ cL ℓ ^ 2 * (sBKPγ8System (fun _ ↦ γL 0) (fun _ ↦ γL 0)).lower ℓ f,
         fun i f ↦ cU i ^ 2 * (sBKPγ8System (fun _ ↦ γL 0) (fun _ ↦ γL 0)).upper i f⟩ := by
      cases h0 : γL 0 with
      | mk a bcd =>
        rcases bcd with ⟨b, c, d⟩
        simp only [sBKPγ8System]
        congr 1
        · funext ℓ f; simp only [hEqL ℓ, h0, evalP, sBKPγ_smul, map_mul, eval_C]
        · funext i f; simp only [hEqU i, h0, evalP, sBKPγ_smul, map_mul, eval_C]
    rw [hsys]
    exact (face8_scale_genericAgreeS (fun ℓ ↦ pow_ne_zero 2 (hcL ℓ))
      (fun i ↦ pow_ne_zero 2 (hcU i))).mpr (sBKPγ8_const_genericAgreeS (hL 0))

/-- **Complete 4-Face `sBKP^γ` Rigidity Corollary (`[CharZero K]`)**:
A 4-face opposite-equal `sBKP^γ` system satisfies `GenericAgreeS` iff all 4 twists are projectively
equal! -/
theorem sBKPγ4_genericAgreeS_iff [CharZero K] {γ : Fin 4 → K × K × K × K}
    (hγ : ∀ ℓ, gdet (γ ℓ) ≠ 0) :
    GenericAgreeS (sBKPγ4System γ) ↔ ∀ ℓ : Fin 4, PEq (γ ℓ) (γ 0) := by
  have heq : sBKPγ4System γ = sBKPγ8System γ (fun i ↦ γ (oppFace i)) := rfl
  rw [heq, sBKPγ8_genericAgreeS_iff hγ (fun i ↦ hγ (oppFace i))]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ h (oppFace i)⟩⟩

end

end Field

end IntegrableSystems.CubeType.O2Face
