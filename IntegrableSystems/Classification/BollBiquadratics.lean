module

public import IntegrableSystems.Classification.BollFlip

/-!
# S3.N2-CAC (ii): edge biquadratics and Boll's Lemma 3.1 for a single quad

Blueprint chapter `Classification_BollBiquadratics`.

For `q ∈ K[X₀, X₁, X₂, X₃]` and `f : K → K → K` write `cdet2 f = f 1 0 · f 0 1 - f 0 0 · f 1 1`.

* `cdet2`, `q4Biquad01`, `q4Biquad03`: the corner determinant and the edge biquadratics of `q`
  (slots `2,3` resp. `1,2` eliminated); together with `q4SwapDet` (slots `1,3`, `BollFlip`).
* `cacCC`, `cacTopA`, `cacTopB`, `cacTopC`: the cleared top residuals `C + t·S` of the faces
  `Ā`, `B̄`, `C̄` of `BollSystem.single q` at the datum `(a, b, c, e)`.
* `cacTopA_cdet2`, `cacTopB_cdet2`, `cacTopC_cdet2`: for multiaffine `q`, the corner
  determinants of the top residuals in their two eliminated variables factor as
  `q4SwapDet² · q4Biquad03`, `q4Biquad01² · q4Biquad03`, `q4SwapDet · q4Biquad01 · q4Biquad03`.
* `cacTopA_affine_left`, `cacTopA_affine_right`: `cacTopA` is affine in `b` and in `c`.
* `mem_vars_of_q4SwapDet_ne_zero`, `mem_vars_of_q4Biquad01_ne_zero`,
  `mem_vars_of_q4Biquad03_ne_zero`: a nonzero biquadratic value forces its two slots to occur.

Scope: the single-equation form of Boll's thesis Lemma 3.1 (2012), without any consistency
hypothesis. No nondegeneracy notion, no tetrahedron property and no classification claim.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Edge biquadratics -/

/-- The corner determinant `f(1,0) f(0,1) - f(0,0) f(1,1)`; for bilinear `f` it is Boll's
`F_x F_y - F_{xy} F`. Project-local. -/
def cdet2 (f : K → K → K) : K := f 1 0 * f 0 1 - f 0 0 * f 1 1

/-- The edge biquadratic of `q` with slots `2, 3` eliminated. Project-local. -/
def q4Biquad01 (q : MvPolynomial (Fin 4) K) (a b : K) : K :=
  eval ![a, b, 1, 0] q * eval ![a, b, 0, 1] q - eval ![a, b, 0, 0] q * eval ![a, b, 1, 1] q

/-- The diagonal biquadratic of `q` with slots `1, 2` eliminated. Project-local. -/
def q4Biquad03 (q : MvPolynomial (Fin 4) K) (a t : K) : K :=
  eval ![a, 1, 0, t] q * eval ![a, 0, 1, t] q - eval ![a, 0, 0, t] q * eval ![a, 1, 1, t] q

/-! ## Top residuals -/

variable (q : MvPolynomial (Fin 4) K)

/-- Cleared numerator of face `C̄` (companion of `cacSC`). Project-local. -/
def cacCC : MvPolynomial (Fin 4) K :=
  cacClear (cacB q) 2 (cacN q 0 1 2) (cacD q 0 1 2) (cacN q 0 2 3) (cacD q 0 2 3)

/-- The cleared top residual of `Ā` at the datum `(a, b, c, e)` and top value `t`.
Project-local. -/
def cacTopA (a b c e t : K) : K :=
  eval ![a, b, c, e] (cacCA q) + t * eval ![a, b, c, e] (cacSA q)

/-- The cleared top residual of `B̄`. Project-local. -/
def cacTopB (a b c e t : K) : K :=
  eval ![a, b, c, e] (cacCB q) + t * eval ![a, b, c, e] (cacSB q)

/-- The cleared top residual of `C̄`. Project-local. -/
def cacTopC (a b c e t : K) : K :=
  eval ![a, b, c, e] (cacCC q) + t * eval ![a, b, c, e] (cacSC q)

variable {q}

private theorem interp3 (hq : ∀ j, q.degreeOf j ≤ 1) (a b c t : K) :
    eval ![a, b, c, t] q =
      eval ![a, b, c, 0] q + t * (eval ![a, b, c, 1] q - eval ![a, b, c, 0] q) := by
  have h := eval_update_affine hq 3 ![a, b, c, 0] t
  have e : ∀ y : K, Function.update ![a, b, c, 0] 3 y = ![a, b, c, y] := fun y ↦ by
    funext j; fin_cases j <;> rfl
  rw [e, e, slotSlope, e, e] at h
  rw [h]
  ring

private theorem interp1 (hq : ∀ j, q.degreeOf j ≤ 1) (a c e y : K) :
    eval ![a, y, c, e] q =
      eval ![a, 0, c, e] q + y * (eval ![a, 1, c, e] q - eval ![a, 0, c, e] q) := by
  have h := eval_update_affine hq 1 ![a, 0, c, e] y
  have e' : ∀ y : K, Function.update ![a, 0, c, e] 1 y = ![a, y, c, e] := fun y ↦ by
    funext j; fin_cases j <;> rfl
  rw [e', e', slotSlope, e', e'] at h
  rw [h]
  ring

/-! ## Corner formulas -/

/-- The top value `z(i,j) = q(y, i, j, t)` written through `q4B` and `q4Slope`. -/
private def zt (q : MvPolynomial (Fin 4) K) (y i j t : K) : K := q4B q y i j + t * q4Slope q y i j

private theorem zt_eq (hq : ∀ j, q.degreeOf j ≤ 1) (y i j t : K) :
    zt q y i j t = eval ![y, i, j, t] q := by
  rw [zt, q4B, q4Slope, interp3 hq y i j t]

private theorem cacTopA_eq (a b c e t : K) : cacTopA q a b c e t =
    zt q e 0 0 t * eval ![a, b, e, 1] q * eval ![a, c, e, 1] q -
      zt q e 1 0 t * eval ![a, b, e, 0] q * eval ![a, c, e, 1] q -
      zt q e 0 1 t * eval ![a, b, e, 1] q * eval ![a, c, e, 0] q +
      zt q e 1 1 t * eval ![a, b, e, 0] q * eval ![a, c, e, 0] q := by
  simp [cacTopA, cacCA, cacSA, eval_cacClear, zt, q4B, q4Slope]
  ring

private theorem cacTopB_eq (a b c e t : K) : cacTopB q a b c e t =
    zt q b 0 0 t * eval ![a, b, c, 1] q * eval ![a, b, e, 1] q -
      zt q b 1 0 t * eval ![a, b, c, 0] q * eval ![a, b, e, 1] q -
      zt q b 0 1 t * eval ![a, b, c, 1] q * eval ![a, b, e, 0] q +
      zt q b 1 1 t * eval ![a, b, c, 0] q * eval ![a, b, e, 0] q := by
  simp [cacTopB, cacCB, cacSB, eval_cacClear, zt, q4B, q4Slope]
  ring

private theorem cacTopC_eq (a b c e t : K) : cacTopC q a b c e t =
    zt q c 0 0 t * eval ![a, b, c, 1] q * eval ![a, c, e, 1] q -
      zt q c 1 0 t * eval ![a, b, c, 0] q * eval ![a, c, e, 1] q -
      zt q c 0 1 t * eval ![a, b, c, 1] q * eval ![a, c, e, 0] q +
      zt q c 1 1 t * eval ![a, b, c, 0] q * eval ![a, c, e, 0] q := by
  simp [cacTopC, cacCC, cacSC, eval_cacClear, zt, q4B, q4Slope]
  ring

/-! ## Boll's determinant identity -/

/-- **Boll Lemma 3.1, face `Ā`** (single-equation form, no consistency hypothesis). -/
theorem cacTopA_cdet2 (hq : ∀ j, q.degreeOf j ≤ 1) (a e t : K) :
    cdet2 (fun b c ↦ cacTopA q a b c e t) = q4SwapDet q a e ^ 2 * q4Biquad03 q e t := by
  simp only [cdet2, cacTopA_eq, q4SwapDet, q4Biquad03]
  rw [← zt_eq hq e 1 0 t, ← zt_eq hq e 0 1 t, ← zt_eq hq e 0 0 t, ← zt_eq hq e 1 1 t]
  ring

/-- **Boll Lemma 3.1, face `B̄`** (single-equation form). -/
theorem cacTopB_cdet2 (hq : ∀ j, q.degreeOf j ≤ 1) (a b t : K) :
    cdet2 (fun c e ↦ cacTopB q a b c e t) = q4Biquad01 q a b ^ 2 * q4Biquad03 q b t := by
  simp only [cdet2, cacTopB_eq, q4Biquad01, q4Biquad03]
  rw [← zt_eq hq b 1 0 t, ← zt_eq hq b 0 1 t, ← zt_eq hq b 0 0 t, ← zt_eq hq b 1 1 t]
  ring

/-- **Boll Lemma 3.1, face `C̄`** (single-equation form; sign `+`). -/
theorem cacTopC_cdet2 (hq : ∀ j, q.degreeOf j ≤ 1) (a c t : K) :
    cdet2 (fun b e ↦ cacTopC q a b c e t) =
      q4SwapDet q a c * q4Biquad01 q a c * q4Biquad03 q c t := by
  simp only [cdet2, cacTopC_eq, q4SwapDet, q4Biquad01, q4Biquad03]
  rw [← zt_eq hq c 1 0 t, ← zt_eq hq c 0 1 t, ← zt_eq hq c 0 0 t, ← zt_eq hq c 1 1 t]
  ring

/-- `cacTopA` is affine in `b` (so `cdet2` is Boll's `F_{x₁}F_{x₂} - F_{x₁x₂}F`).
Project-local. -/
theorem cacTopA_affine_left (hq : ∀ j, q.degreeOf j ≤ 1) (a b c e t : K) :
    cacTopA q a b c e t = (1 - b) * cacTopA q a 0 c e t + b * cacTopA q a 1 c e t := by
  rw [cacTopA_eq, cacTopA_eq, cacTopA_eq, interp1 hq a e 0 b, interp1 hq a e 1 b]
  ring

/-- `cacTopA` is affine in `c`. Project-local. -/
theorem cacTopA_affine_right (hq : ∀ j, q.degreeOf j ≤ 1) (a b c e t : K) :
    cacTopA q a b c e t = (1 - c) * cacTopA q a b 0 e t + c * cacTopA q a b 1 e t := by
  rw [cacTopA_eq, cacTopA_eq, cacTopA_eq, interp1 hq a e 0 c, interp1 hq a e 1 c]
  ring

/-! ## Active slots -/

private theorem eval_congr_of_notMem {k : Fin 4} (hk : k ∉ q.vars) {p p' : Fin 4 → K}
    (h : ∀ j, j ≠ k → p j = p' j) : eval p q = eval p' q := by
  have e : p' = Function.update p k (p' k) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne hj, h j hj]
  rw [e, eval_update_of_notMem_vars hk]

/-- A nonzero swap determinant forces slots `1` and `3` to occur. Project-local. -/
theorem mem_vars_of_q4SwapDet_ne_zero {a c : K} (h : q4SwapDet q a c ≠ 0) :
    (1 : Fin 4) ∈ q.vars ∧ (3 : Fin 4) ∈ q.vars := by
  constructor <;> by_contra hk <;> apply h <;> unfold q4SwapDet
  · rw [eval_congr_of_notMem hk (p := ![a, 1, c, 0]) (p' := ![a, 0, c, 0])
      (by intro j hj; fin_cases j <;> simp_all),
      eval_congr_of_notMem hk (p := ![a, 0, c, 1]) (p' := ![a, 1, c, 1])
      (by intro j hj; fin_cases j <;> simp_all)]
    ring
  · rw [eval_congr_of_notMem hk (p := ![a, 1, c, 0]) (p' := ![a, 1, c, 1])
      (by intro j hj; fin_cases j <;> simp_all),
      eval_congr_of_notMem hk (p := ![a, 0, c, 1]) (p' := ![a, 0, c, 0])
      (by intro j hj; fin_cases j <;> simp_all)]
    ring

/-- A nonzero `q4Biquad01` value forces slots `2` and `3` to occur. Project-local. -/
theorem mem_vars_of_q4Biquad01_ne_zero {a b : K} (h : q4Biquad01 q a b ≠ 0) :
    (2 : Fin 4) ∈ q.vars ∧ (3 : Fin 4) ∈ q.vars := by
  constructor <;> by_contra hk <;> apply h <;> unfold q4Biquad01
  · rw [eval_congr_of_notMem hk (p := ![a, b, 1, 0]) (p' := ![a, b, 0, 0])
      (by intro j hj; fin_cases j <;> simp_all),
      eval_congr_of_notMem hk (p := ![a, b, 0, 1]) (p' := ![a, b, 1, 1])
      (by intro j hj; fin_cases j <;> simp_all)]
    ring
  · rw [eval_congr_of_notMem hk (p := ![a, b, 1, 0]) (p' := ![a, b, 1, 1])
      (by intro j hj; fin_cases j <;> simp_all),
      eval_congr_of_notMem hk (p := ![a, b, 0, 1]) (p' := ![a, b, 0, 0])
      (by intro j hj; fin_cases j <;> simp_all)]
    ring

/-- A nonzero `q4Biquad03` value forces slots `1` and `2` to occur. Project-local. -/
theorem mem_vars_of_q4Biquad03_ne_zero {a t : K} (h : q4Biquad03 q a t ≠ 0) :
    (1 : Fin 4) ∈ q.vars ∧ (2 : Fin 4) ∈ q.vars := by
  constructor <;> by_contra hk <;> apply h <;> unfold q4Biquad03
  · rw [eval_congr_of_notMem hk (p := ![a, 1, 0, t]) (p' := ![a, 0, 0, t])
      (by intro j hj; fin_cases j <;> simp_all),
      eval_congr_of_notMem hk (p := ![a, 0, 1, t]) (p' := ![a, 1, 1, t])
      (by intro j hj; fin_cases j <;> simp_all)]
    ring
  · rw [eval_congr_of_notMem hk (p := ![a, 1, 0, t]) (p' := ![a, 1, 1, t])
      (by intro j hj; fin_cases j <;> simp_all),
      eval_congr_of_notMem hk (p := ![a, 0, 1, t]) (p' := ![a, 0, 0, t])
      (by intro j hj; fin_cases j <;> simp_all)]
    ring

end

end IntegrableSystems.CubeType
