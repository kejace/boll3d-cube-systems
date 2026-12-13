module

public import IntegrableSystems.Classification.O2Param.ParamDefs
public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwist

/-!
# O2-P Half 2: `SL₂`-Invariant Multiaffine Space & Unconditional Schwarzian BKP Rigidity

On the 256-dimensional space `Finset (Fin 8) → K` of multiaffine 3-cube polynomials, the
diagonal `SL₂(K)` action on the eight vertex values is generated infinitesimally by:
* homogeneity of degree `4` (`IsHomogDeg4 c`),
* common translation `opE c T = ∑ v ∈ Tᶜ, c (insert v T)` (the coefficient of `X_T` in
  `∑_v ∂P/∂X_v`),
* common inversion `opF c T = ∑ v ∈ T, c (T.erase v)` (the coefficient of `X_T` in
  `∑_v X_v · P|_{X_v = 0}`).

Under the cube reflection group `(ℤ/2)³` (`reflPerm 0, 1, 2`), the 14-dimensional (Catalan `C₄`)
`SL₂`-invariant subspace splits into:
* `dim = 1` in the `(-, -, -)` character, spanned by Schwarzian BKP (`sBKPCoeff`, `sBKPc 0`),
* `dim = 1` in each of the six mixed characters `(±, ±, ±) ≠ (+, +, +), (-, -, -)`,
* `dim = 7` in the `(+, +, +)` character.

## Main unconditional results (ZERO `sorry`, ZERO `native_decide`)

* `isSL2Inv_sBKPCoeff`, `reflCoeff_sBKPCoeff`: `sBKPCoeff` is `SL₂`-invariant and
  `(-, -, -)` reflection-antisymmetric, with `maPoly sBKPCoeff = sBKPc 0`.
* `sl2_reflNeg_unique_sBKP`: over ANY field `K` with `(2 : K) ≠ 0`, any `c : Finset (Fin 8) → K`
  satisfying `IsSL2Inv c` and `∀ k : Fin 3, reflCoeff k c = -c` (NO `S₃`-invariance assumed!)
  is a scalar multiple of `sBKPCoeff`: `∃ lam : K, c = lam • sBKPCoeff` (and
  `maPoly c = C lam * sBKPc 0`).
* `param_sl2_reflNeg_rigid` & `param_sl2_reflectionCovariant_rigid`: for ANY parameter space `A`
  (rational, algebraic, elliptic curve, or arbitrary set), every pointwise `SL₂`-invariant
  `(-, -, -)` parametric family `P : A → A → A → (Finset (Fin 8) → K)` is pointwise a scalar
  multiple of constant Schwarzian BKP `sBKPc 0`.
* `sl2_nonPPP_dim_le_one`: every non-`(+, +, +)` reflection character has `SL₂`-invariant
  dimension `≤ 1` (proved for `(+, +, -)` and `(+, -, -)` and transported to all six mixed
  characters via `S₃`-conjugation `permCoeff`, alongside `(-, -, -)`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Param

open Function Finset MvPolynomial Multiaffine
open IntegrableSystems.CubeType IntegrableSystems.CubeType.Symmetry
  IntegrableSystems.CubeType.ConfluentSBKP

section Definitions

variable {K : Type*} [CommRing K]

/-- The multiaffine polynomial `∑ S, C (c S) * ∏ v ∈ S, X v` associated to a coefficient map
`c : Finset (Fin 8) → K`. -/
noncomputable abbrev maPoly (c : Finset (Fin 8) → K) : MvPolynomial (Fin 8) K :=
  Multiaffine.polynomial c

/-- Evaluation of `maPoly c` equals `Multiaffine.residual c`. -/
theorem maPoly_eval (c : Finset (Fin 8) → K) (f : Fin 8 → K) :
    eval f (maPoly c) = Multiaffine.residual c f :=
  Multiaffine.eval_polynomial c f

/-- Every `maPoly c` has degree `≤ 1` in each vertex variable. -/
theorem polyMA_maPoly {K : Type*} [Field K] (c : Finset (Fin 8) → K) : PolyMA (maPoly c) :=
  Multiaffine.degreeOf_polynomial_le_one c

/-- The squarefree coefficient of `maPoly c` at `S` is `c S`. -/
theorem coeff_maPoly (c : Finset (Fin 8) → K) (S : Finset (Fin 8)) :
    (maPoly c).coeff (squarefreeExponent S) = c S :=
  Multiaffine.coeff_polynomial_squarefree c S

/-- Scalar multiplication commutes with `maPoly`. -/
theorem maPoly_smul (a : K) (c : Finset (Fin 8) → K) :
    maPoly (a • c) = C a * maPoly c := by
  simp only [maPoly, Multiaffine.polynomial, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
    mul_assoc]

/-- The Schwarzian BKP coefficient vector `Finset (Fin 8) → K`. -/
abbrev sBKPCoeff : Finset (Fin 8) → K := Symmetry.bkpCoeff

/-- `maPoly sBKPCoeff` equals the library polynomial `sBKPc 0`. -/
theorem maPoly_sBKPCoeff {K : Type*} [Field K] :
    maPoly (sBKPCoeff (K := K)) = sBKPc (0 : K) := by
  unfold maPoly sBKPc
  congr 1
  funext S
  simp [sBKPCoeff, Symmetry.bkpCoeff, coeffC]

/-- Pointwise evaluation of `maPoly sBKPCoeff` is `schwarzianBKP`. -/
theorem evalP_maPoly_sBKPCoeff {K : Type*} [Field K] :
    evalP (maPoly (sBKPCoeff (K := K))) = schwarzianBKP := by
  funext f
  simp only [evalP, maPoly_sBKPCoeff, eval_sBKPc_zero]

/-- Action of any vertex permutation `π : Equiv.Perm (Fin 8)` on multiaffine coefficients:
`(permCoeff π c) S = c (S.map π.toEmbedding)`. -/
def permCoeff (π : Equiv.Perm (Fin 8)) (c : Finset (Fin 8) → K) : Finset (Fin 8) → K :=
  fun S ↦ c (S.map π.toEmbedding)

/-- Action of cube reflection `k : Fin 3` on multiaffine coefficients. -/
def reflCoeff (k : Fin 3) (c : Finset (Fin 8) → K) : Finset (Fin 8) → K :=
  permCoeff (reflPerm k) c

theorem reflPerm_invol (k : Fin 3) (v : Fin 8) : reflPerm k (reflPerm k v) = v := by
  fin_cases k <;> fin_cases v <;> decide

omit [CommRing K] in
theorem permCoeff_mul (π₁ π₂ : Equiv.Perm (Fin 8)) (c : Finset (Fin 8) → K) :
    permCoeff π₁ (permCoeff π₂ c) = permCoeff (π₁.trans π₂) c := by
  funext S
  simp only [permCoeff, Finset.map_map]
  rfl

/-- Bridge: evaluating `maPoly (permCoeff π c)` at `f` equals evaluating `maPoly c` at `f ∘ π⁻¹`. -/
theorem eval_maPoly_permCoeff (π : Equiv.Perm (Fin 8)) (c : Finset (Fin 8) → K) (f : Fin 8 → K) :
    eval f (maPoly (permCoeff π c)) = eval (f ∘ π.symm) (maPoly c) := by
  rw [maPoly_eval, maPoly_eval]
  unfold Multiaffine.residual Multiaffine.monomial permCoeff
  refine Finset.sum_equiv (Equiv.finsetCongr π) (fun _ ↦ by simp) (fun S _ ↦ ?_)
  change c (S.map π.toEmbedding) * ∏ v ∈ S, f v =
    c (S.map π.toEmbedding) * ∏ w ∈ S.map π.toEmbedding, f (π.symm w)
  rw [Finset.prod_map]
  congr 1
  exact Finset.prod_congr rfl fun v _ ↦ by simp

/-- Bridge: evaluating `maPoly (reflCoeff k c)` at `f` equals evaluating `maPoly c` at
`f ∘ reflPerm k` (since `reflPerm k` is an involution). -/
theorem eval_maPoly_reflCoeff (k : Fin 3) (c : Finset (Fin 8) → K) (f : Fin 8 → K) :
    eval f (maPoly (reflCoeff k c)) = eval (f ∘ reflPerm k) (maPoly c) := by
  rw [reflCoeff, eval_maPoly_permCoeff]
  have hfn : f ∘ (reflPerm k).symm = f ∘ reflPerm k := by
    funext v
    simp only [Function.comp_apply]
    have h : (reflPerm k).symm v = reflPerm k v := by
      apply (reflPerm k).injective
      rw [Equiv.apply_symm_apply, reflPerm_invol]
    rw [h]
  rw [hfn]

/-- Homogeneous degree-4 multiaffine predicate: every support of cardinality `≠ 4` has zero
coefficient. -/
def IsHomogDeg4 (c : Finset (Fin 8) → K) : Prop :=
  ∀ S : Finset (Fin 8), S.card ≠ 4 → c S = 0

/-- Infinitesimal translation `E = ∑_v ∂/∂X_v` on multiaffine coefficients:
`(opE c) T = ∑ v ∈ Tᶜ, c (insert v T)`. -/
def opE (c : Finset (Fin 8) → K) : Finset (Fin 8) → K :=
  fun T ↦ ∑ v ∈ Tᶜ, c (insert v T)

/-- Infinitesimal inversion `F = ∑_v X_v · (·)|_{X_v = 0}` on multiaffine coefficients:
`(opF c) T = ∑ v ∈ T, c (T.erase v)`. -/
def opF (c : Finset (Fin 8) → K) : Finset (Fin 8) → K :=
  fun T ↦ ∑ v ∈ T, c (T.erase v)

/-- **Diagonal `SL₂`-invariance** on multiaffine 3-cube polynomials: homogeneous of degree 4 and
annihilated by both infinitesimal translation `opE` and infinitesimal inversion `opF`. -/
def IsSL2Inv (c : Finset (Fin 8) → K) : Prop :=
  IsHomogDeg4 c ∧ opE c = 0 ∧ opF c = 0

theorem isSL2Inv_smul (a : K) {c : Finset (Fin 8) → K} (hc : IsSL2Inv c) :
    IsSL2Inv (a • c) := by
  refine ⟨fun S hS ↦ by simp [hc.1 S hS], ?_, ?_⟩
  · funext T
    simp only [opE, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.zero_apply]
    have hE := congrFun hc.2.1 T
    simp only [opE, Pi.zero_apply] at hE
    rw [hE, mul_zero]
  · funext T
    simp only [opF, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.zero_apply]
    have hF := congrFun hc.2.2 T
    simp only [opF, Pi.zero_apply] at hF
    rw [hF, mul_zero]

/-- Any vertex permutation `π : Equiv.Perm (Fin 8)` preserves `IsSL2Inv`. -/
theorem isSL2Inv_permCoeff (π : Equiv.Perm (Fin 8)) {c : Finset (Fin 8) → K} (hc : IsSL2Inv c) :
    IsSL2Inv (permCoeff π c) := by
  refine ⟨fun S hS ↦ hc.1 (S.map π.toEmbedding) (by simpa using hS), ?_, ?_⟩
  · funext T
    have hE := congrFun hc.2.1 (T.map π.toEmbedding)
    simp only [opE, permCoeff, Pi.zero_apply] at hE ⊢
    rw [← hE]
    refine Finset.sum_equiv π (fun v ↦ by simp [Finset.mem_compl]) (fun v _ ↦ ?_)
    congr 1
    ext w
    simp [Finset.mem_insert]
  · funext T
    have hF := congrFun hc.2.2 (T.map π.toEmbedding)
    simp only [opF, permCoeff, Pi.zero_apply] at hF ⊢
    rw [← hF]
    refine Finset.sum_equiv π (fun v ↦ by simp) (fun v _ ↦ ?_)
    congr 1
    ext w
    simp [Finset.mem_erase]

/-- Over an infinite field, `evalP (maPoly c₁) = evalP (maPoly c₂)` implies `c₁ = c₂`. -/
theorem coeff_eq_of_evalP_maPoly_eq {K : Type*} [Field K] [Infinite K]
    {c₁ c₂ : Finset (Fin 8) → K} (h : evalP (maPoly c₁) = evalP (maPoly c₂)) :
    c₁ = c₂ := by
  have hp : maPoly c₁ = maPoly c₂ := MvPolynomial.funext fun f ↦ congrFun h f
  funext S
  rw [← coeff_maPoly c₁ S, ← coeff_maPoly c₂ S, hp]

/-- Bridge from `evalP` reflection covariance (`eval (f ∘ reflPerm k) = ε * eval f`) to
coefficient reflection covariance (`reflCoeff k c = ε • c`) over an infinite field. -/
theorem reflCoeff_eq_of_evalP {K : Type*} [Field K] [Infinite K] {c : Finset (Fin 8) → K}
    {k : Fin 3} {ε : K}
    (h : ∀ f : Fin 8 → K, evalP (maPoly c) (f ∘ reflPerm k) = ε * evalP (maPoly c) f) :
    reflCoeff k c = ε • c := by
  apply coeff_eq_of_evalP_maPoly_eq
  funext f
  simp only [evalP, eval_maPoly_reflCoeff, maPoly_smul, map_mul, eval_C]
  exact h f

end Definitions

/-! ## Verification that `sBKPCoeff` is `SL₂`-invariant and `(-, -, -)` -/

section SBKPVerify

private theorem ofList_bkpTerms_deg4 :
    ∀ S : Finset (Fin 8), S.card ≠ 4 → ofList bkpTerms S = 0 := by decide +kernel

private theorem ofList_bkpTerms_opE :
    ∀ T : Finset (Fin 8), (∑ v ∈ Tᶜ, ofList bkpTerms (insert v T)) = 0 := by decide +kernel

private theorem ofList_bkpTerms_opF :
    ∀ T : Finset (Fin 8), (∑ v ∈ T, ofList bkpTerms (T.erase v)) = 0 := by decide +kernel

private theorem ofList_bkpTerms_refl :
    ∀ (k : Fin 3) (S : Finset (Fin 8)),
      ofList bkpTerms (S.map (reflPerm k).toEmbedding) = -ofList bkpTerms S := by decide +kernel

/-- `sBKPCoeff` is `SL₂`-invariant over every commutative ring `K`. -/
theorem isSL2Inv_sBKPCoeff {K : Type*} [CommRing K] : IsSL2Inv (sBKPCoeff (K := K)) := by
  refine ⟨fun S hS ↦ ?_, ?_, ?_⟩
  · change ((ofList bkpTerms S : ℤ) : K) = 0
    rw [ofList_bkpTerms_deg4 S hS, Int.cast_zero]
  · funext T
    simp only [opE, Pi.zero_apply]
    change (∑ v ∈ Tᶜ, ((ofList bkpTerms (insert v T) : ℤ) : K)) = 0
    rw [← Int.cast_sum, ofList_bkpTerms_opE T, Int.cast_zero]
  · funext T
    simp only [opF, Pi.zero_apply]
    change (∑ v ∈ T, ((ofList bkpTerms (T.erase v) : ℤ) : K)) = 0
    rw [← Int.cast_sum, ofList_bkpTerms_opF T, Int.cast_zero]

/-- `sBKPCoeff` is `(-, -, -)` antisymmetric under all three cube reflections. -/
theorem reflCoeff_sBKPCoeff {K : Type*} [CommRing K] (k : Fin 3) :
    reflCoeff k (sBKPCoeff (K := K)) = -sBKPCoeff := by
  funext S
  simp only [reflCoeff, permCoeff, Pi.neg_apply]
  change ((ofList bkpTerms (S.map (reflPerm k).toEmbedding) : ℤ) : K) =
    -((ofList bkpTerms S : ℤ) : K)
  rw [ofList_bkpTerms_refl k S, Int.cast_neg]

theorem sBKPCoeff_ne_zero {K : Type*} [Field K] : sBKPCoeff (K := K) ≠ 0 :=
  Symmetry.bkpCoeff_ne_zero

end SBKPVerify

/-! ## General `(ℤ/2)³` reflection-word machinery for degree-4 orbits -/

section ReflectionWords

/-- Apply the `(ℤ/2)³` word `(b₀, b₁, b₂)` (cube reflections in directions `0, 1, 2`) to `S`. -/
def reflWord (b₀ b₁ b₂ : Bool) (S : Finset (Fin 8)) : Finset (Fin 8) :=
  let S₀ := if b₀ then S.map (reflPerm 0).toEmbedding else S
  let S₁ := if b₁ then S₀.map (reflPerm 1).toEmbedding else S₀
  if b₂ then S₁.map (reflPerm 2).toEmbedding else S₁

/-- Sign `±1 ∈ ℤ` of a character `ε : Fin 3 → Bool` (`true = -1`, `false = +1`) on a reflection
word `(b₀, b₁, b₂)`. -/
def charWordSign (ε : Fin 3 → Bool) (b₀ b₁ b₂ : Bool) : ℤ :=
  (if b₀ && ε 0 then -1 else 1) * (if b₁ && ε 1 then -1 else 1) * (if b₂ && ε 2 then -1 else 1)

/-- Coefficient sign `±1 ∈ K` for character `ε : Fin 3 → Bool` (`true = -1`, `false = +1`). -/
def charVal (K : Type*) [Ring K] (ε : Fin 3 → Bool) (k : Fin 3) : K :=
  if ε k then -1 else 1

/-- Reflection covariance of a coefficient vector under character `ε : Fin 3 → Bool`. -/
abbrev HasReflChar {K : Type*} [CommRing K] (ε : Fin 3 → Bool) (c : Finset (Fin 8) → K) : Prop :=
  ∀ k : Fin 3, reflCoeff k c = charVal K ε k • c

private theorem coeff_reflWord {K : Type*} [CommRing K] {ε : Fin 3 → Bool}
    {c : Finset (Fin 8) → K} (hc : HasReflChar ε c) (b₀ b₁ b₂ : Bool) (S : Finset (Fin 8)) :
    c (reflWord b₀ b₁ b₂ S) = (charWordSign ε b₀ b₁ b₂ : K) * c S := by
  have step : ∀ (k : Fin 3) (b : Bool) (A : Finset (Fin 8)),
      c (if b then A.map (reflPerm k).toEmbedding else A) =
        ((if b && ε k then (-1 : ℤ) else 1 : ℤ) : K) * c A := by
    intro k b A
    cases b with
    | false => simp
    | true =>
      have hk := congrFun (hc k) A
      simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul, charVal] at hk
      cases hε : ε k <;> simp [hk, hε]
  simp only [reflWord, charWordSign, Int.cast_mul]
  rw [step 2 b₂, step 1 b₁, step 0 b₀]
  ring

private theorem coeff_eq_zero_of_neg_stab {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ε : Fin 3 → Bool} {c : Finset (Fin 8) → K} (hc : HasReflChar ε c)
    {S : Finset (Fin 8)} {b₀ b₁ b₂ : Bool}
    (hfix : reflWord b₀ b₁ b₂ S = S) (hsgn : charWordSign ε b₀ b₁ b₂ = -1) :
    c S = 0 := by
  have h := coeff_reflWord hc b₀ b₁ b₂ S
  rw [hfix, hsgn] at h
  push_cast at h
  have h2c : (2 : K) * c S = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2c).resolve_left h2

/-- All 8 `(ℤ/2)³` words. -/
private def allWords : List (Bool × Bool × Bool) :=
  [(false, false, false), (true, false, false), (false, true, false), (false, false, true),
   (true, true, false), (true, false, true), (false, true, true), (true, true, true)]

/-- Find a stabilizing negative word for `S` under character `ε`, if one exists. -/
private def findNegStab (ε : Fin 3 → Bool) (S : Finset (Fin 8)) : Option (Bool × Bool × Bool) :=
  allWords.find? fun w ↦ reflWord w.1 w.2.1 w.2.2 S == S && charWordSign ε w.1 w.2.1 w.2.2 == -1

/-- Find a word mapping `rep` to `S`, if one exists. -/
private def findWordTo (rep S : Finset (Fin 8)) : Option (Bool × Bool × Bool) :=
  allWords.find? fun w ↦ reflWord w.1 w.2.1 w.2.2 rep == S

/-- Classify a degree-4 support into one of the 8 orbit representatives `reps`. -/
private def classifyDeg4 (reps : Fin 8 → Finset (Fin 8))
    (S : Finset (Fin 8)) : Option (Fin 8 × Bool × Bool × Bool) :=
  (List.finRange 8).findSome? fun i ↦
    (findWordTo (reps i) S).map fun w ↦ (i, w)

/-- Pointwise orbit-table validity predicate for a single support `S`. -/
private def deg4EntryOK (ε : Fin 3 → Bool) (reps : Fin 8 → Finset (Fin 8))
    (S : Finset (Fin 8)) : Bool :=
  if S.card != 4 then true
  else
    match findNegStab ε S with
    | some w => reflWord w.1 w.2.1 w.2.2 S == S && charWordSign ε w.1 w.2.1 w.2.2 == -1
    | none =>
      match classifyDeg4 reps S with
      | some (i, w) => reflWord w.1 w.2.1 w.2.2 (reps i) == S
      | none => false

/-- If `∀ S, deg4EntryOK ε reps S = true`, then any homogeneous degree-4 vector `c` of reflection
character `ε` (over a field with `2 ≠ 0`) is completely determined by its 8 values `c (reps i)`. -/
private theorem eq_of_reps_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ε : Fin 3 → Bool} {reps : Fin 8 → Finset (Fin 8)}
    (hok : ∀ S : Finset (Fin 8), deg4EntryOK ε reps S = true)
    {c d : Finset (Fin 8) → K}
    (hc4 : IsHomogDeg4 c) (hcε : HasReflChar ε c)
    (hd4 : IsHomogDeg4 d) (hdε : HasReflChar ε d)
    (hrep : ∀ i : Fin 8, c (reps i) = d (reps i)) :
    c = d := by
  funext S
  by_cases h4 : S.card = 4
  · have hS := hok S
    simp only [deg4EntryOK, h4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hS
    cases hst : findNegStab ε S with
    | some w =>
      rw [hst] at hS
      simp only [Bool.and_eq_true, beq_iff_eq] at hS
      rw [coeff_eq_zero_of_neg_stab h2 hcε hS.1 hS.2,
          coeff_eq_zero_of_neg_stab h2 hdε hS.1 hS.2]
    | none =>
      rw [hst] at hS
      cases hcl : classifyDeg4 reps S with
      | none => rw [hcl] at hS; cases hS
      | some iw =>
        rcases iw with ⟨i, b₀, b₁, b₂⟩
        rw [hcl] at hS
        simp only [beq_iff_eq] at hS
        rw [← hS, coeff_reflWord hcε, coeff_reflWord hdε, hrep i]
  · rw [hc4 S h4, hd4 S h4]

end ReflectionWords

/-! ## Headline Theorem 1: Uniqueness of Schwarzian BKP in `SL₂`-invariant `(-, -, -)` -/

section NegNegNeg

/-- The `(-, -, -)` reflection character. -/
def charNeg : Fin 3 → Bool := ![true, true, true]

/-- The 8 degree-4 orbit representatives for `(-, -, -)`. -/
private def negReps : Fin 8 → Finset (Fin 8) :=
  ![{0, 1, 2, 3}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
    {0, 2, 3, 5}, {1, 2, 3, 5}, {1, 2, 3, 6}, {0, 4, 5, 6}]

private theorem negTable_ok : ∀ S : Finset (Fin 8), deg4EntryOK charNeg negReps S = true := by
  decide +kernel

private theorem hasReflChar_charNeg_iff {K : Type*} [CommRing K] (c : Finset (Fin 8) → K) :
    HasReflChar charNeg c ↔ ∀ k : Fin 3, reflCoeff k c = -c := by
  constructor
  · intro h k
    have hk := h k
    have hε : charVal K charNeg k = -1 := by fin_cases k <;> rfl
    rw [hε, neg_one_smul] at hk
    exact hk
  · intro h k
    have hε : charVal K charNeg k = -1 := by fin_cases k <;> rfl
    rw [hε, neg_one_smul]
    exact h k

/-- Explicit evaluation of `opE c` and `opF c` on the 8 key supports in terms of the 8 orbit
representatives `e₀, …, e₇`, for any `(-, -, -)` coefficient vector `c` (`2 ≠ 0`). -/
private theorem neg_opE_opF_eqs {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {c : Finset (Fin 8) → K} (hc : HasReflChar charNeg c)
    (hE : opE c = 0) (hF : opF c = 0) :
    let e0 := c {0, 1, 2, 3}; let e1 := c {0, 1, 3, 4}; let e2 := c {0, 2, 3, 4}
    let e3 := c {1, 2, 3, 4}; let e4 := c {0, 2, 3, 5}; let e5 := c {1, 2, 3, 5}
    let e6 := c {1, 2, 3, 6}; let e7 := c {0, 4, 5, 6}
    (e0 - e1 - e2 + e3 = 0) ∧
    (e0 + e1 + e2 + e3 = 0) ∧
    (e0 + e1 - e4 + e5 = 0) ∧
    (e0 - e1 + e4 + e5 = 0) ∧
    (e0 + e2 + e4 + e6 = 0) ∧
    (e0 - e2 - e4 + e6 = 0) ∧
    (e1 + e2 - e5 - e6 = 0) ∧
    (e0 + e3 + e5 + e6 - e7 = 0) := by
  have rel : ∀ (b₀ b₁ b₂ : Bool) (A B : Finset (Fin 8)) (s : ℤ),
      reflWord b₀ b₁ b₂ A = B → charWordSign charNeg b₀ b₁ b₂ = s → c B = (s : K) * c A := by
    intro b₀ b₁ b₂ A B s h1 h2s
    rw [← h1, coeff_reflWord hc, h2s]
  have z0 : ∀ (b₀ b₁ b₂ : Bool) (S : Finset (Fin 8)),
      reflWord b₀ b₁ b₂ S = S → charWordSign charNeg b₀ b₁ b₂ = -1 → c S = 0 :=
    fun b₀ b₁ b₂ S h1 h2s ↦ coeff_eq_zero_of_neg_stab h2 hc h1 h2s
  have m0124 : c {0, 1, 2, 4} = 0 := z0 false true false _ (by decide) (by decide)
  have m0125 : c {0, 1, 2, 5} = -c {0, 1, 3, 4} := by
    simpa using rel true false false {0, 1, 3, 4} {0, 1, 2, 5} (-1) (by decide) (by decide)
  have m0126 : c {0, 1, 2, 6} = -c {0, 2, 3, 4} := by
    simpa using rel false true false {0, 2, 3, 4} {0, 1, 2, 6} (-1) (by decide) (by decide)
  have m0127 : c {0, 1, 2, 7} = c {1, 2, 3, 4} := by
    simpa using rel true true false {1, 2, 3, 4} {0, 1, 2, 7} 1 (by decide) (by decide)
  have m0135 : c {0, 1, 3, 5} = 0 := z0 false false true _ (by decide) (by decide)
  have m0136 : c {0, 1, 3, 6} = -c {0, 2, 3, 5} := by
    simpa using rel false false true {0, 2, 3, 5} {0, 1, 3, 6} (-1) (by decide) (by decide)
  have m0137 : c {0, 1, 3, 7} = c {1, 2, 3, 5} := by
    simpa using rel true false true {1, 2, 3, 5} {0, 1, 3, 7} 1 (by decide) (by decide)
  have m0236 : c {0, 2, 3, 6} = 0 := z0 false false true _ (by decide) (by decide)
  have m0237 : c {0, 2, 3, 7} = c {1, 2, 3, 6} := by
    simpa using rel false true true {1, 2, 3, 6} {0, 2, 3, 7} 1 (by decide) (by decide)
  have m0345 : c {0, 3, 4, 5} = -c {1, 2, 3, 5} := by
    simpa using rel true false false {1, 2, 3, 5} {0, 3, 4, 5} (-1) (by decide) (by decide)
  have m0346 : c {0, 3, 4, 6} = -c {1, 2, 3, 6} := by
    simpa using rel false true false {1, 2, 3, 6} {0, 3, 4, 6} (-1) (by decide) (by decide)
  have m0347 : c {0, 3, 4, 7} = 0 := z0 false false true _ (by decide) (by decide)
  have m1237 : c {1, 2, 3, 7} = -c {0, 4, 5, 6} := by
    simpa using rel false false true {0, 4, 5, 6} {1, 2, 3, 7} (-1) (by decide) (by decide)
  have eE012 := congrFun hE {0, 1, 2}
  have eF01234 := congrFun hF {0, 1, 2, 3, 4}
  have eE013 := congrFun hE {0, 1, 3}
  have eF01235 := congrFun hF {0, 1, 2, 3, 5}
  have eE023 := congrFun hE {0, 2, 3}
  have eF01236 := congrFun hF {0, 1, 2, 3, 6}
  have eE034 := congrFun hE {0, 3, 4}
  have eE123 := congrFun hE {1, 2, 3}
  have c012 : ({0, 1, 2} : Finset (Fin 8))ᶜ = {3, 4, 5, 6, 7} := by decide
  have c013 : ({0, 1, 3} : Finset (Fin 8))ᶜ = {2, 4, 5, 6, 7} := by decide
  have c023 : ({0, 2, 3} : Finset (Fin 8))ᶜ = {1, 4, 5, 6, 7} := by decide
  have c034 : ({0, 3, 4} : Finset (Fin 8))ᶜ = {1, 2, 5, 6, 7} := by decide
  have c123 : ({1, 2, 3} : Finset (Fin 8))ᶜ = {0, 4, 5, 6, 7} := by decide
  simp only [opE, opF, Pi.zero_apply, c012, c013, c023, c034, c123,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true] at eE012 eF01234 eE013 eF01235 eE023 eF01236 eE034 eE123
  have hsets :
      (insert (3 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 4}) ∧
      (insert (5 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 5}) ∧
      (insert (6 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 6}) ∧
      (insert (7 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 7}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 0 = {1, 2, 3, 4}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 1 = {0, 2, 3, 4}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 2 = {0, 1, 3, 4}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 3 = {0, 1, 2, 4}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 4 = {0, 1, 2, 3}) ∧
      (insert (2 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 5}) ∧
      (insert (6 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 6}) ∧
      (insert (7 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 7}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 0 = {1, 2, 3, 5}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 1 = {0, 2, 3, 5}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 2 = {0, 1, 3, 5}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 3 = {0, 1, 2, 5}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 5 = {0, 1, 2, 3}) ∧
      (insert (1 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 5}) ∧
      (insert (6 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 6}) ∧
      (insert (7 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 7}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 0 = {1, 2, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 1 = {0, 2, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 2 = {0, 1, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 3 = {0, 1, 2, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 6 = {0, 1, 2, 3}) ∧
      (insert (1 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 1, 3, 4}) ∧
      (insert (2 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 5}) ∧
      (insert (6 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 6}) ∧
      (insert (7 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 7}) ∧
      (insert (0 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {1, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {1, 2, 3, 5}) ∧
      (insert (6 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {1, 2, 3, 6}) ∧
      (insert (7 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {1, 2, 3, 7}) := by decide
  simp only [hsets, m0124, m0125, m0126, m0127, m0135, m0136, m0137, m0236, m0237,
    m0345, m0346, m0347, m1237] at eE012 eF01234 eE013 eF01235 eE023 eF01236 eE034 eE123
  refine ⟨by linear_combination eE012, by linear_combination eF01234,
    by linear_combination eE013, by linear_combination eF01235,
    by linear_combination eE023, by linear_combination eF01236,
    by linear_combination eE034, by linear_combination eE123⟩

/-- **HEADLINE THEOREM 1 (`sl2_reflNeg_unique_sBKP`)**:
Over ANY field `K` of characteristic `≠ 2`, any multiaffine coefficient vector
`c : Finset (Fin 8) → K` that is `SL₂`-invariant (`IsSL2Inv c`) and `(-, -, -)`
reflection-antisymmetric (`∀ k : Fin 3, reflCoeff k c = -c`) — with **NO** `S₃`-invariance
assumed — is a scalar multiple of `sBKPCoeff`! -/
theorem sl2_reflNeg_unique_sBKP {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {c : Finset (Fin 8) → K} (hsl : IsSL2Inv c)
    (hrefl : ∀ k : Fin 3, reflCoeff k c = -c) :
    ∃ lam : K, c = lam • sBKPCoeff := by
  have hcε : HasReflChar charNeg c := (hasReflChar_charNeg_iff c).mpr hrefl
  obtain ⟨h1, h2e, h3, h4, h5, h6, h7, h8⟩ := neg_opE_opF_eqs h2 hcε hsl.2.1 hsl.2.2
  set e0 := c {0, 1, 2, 3}
  set e1 := c {0, 1, 3, 4}
  set e2 := c {0, 2, 3, 4}
  set e3 := c {1, 2, 3, 4}
  set e4 := c {0, 2, 3, 5}
  set e5 := c {1, 2, 3, 5}
  set e6 := c {1, 2, 3, 6}
  set e7 := c {0, 4, 5, 6}
  have cancel2 : ∀ x : K, (2 : K) * x = 0 → x = 0 := fun x hx ↦ (mul_eq_zero.mp hx).resolve_left h2
  have he2 : e2 = -e1 := by
    have := cancel2 (e1 + e2) (by linear_combination h2e - h1)
    linear_combination this
  have he3 : e3 = -e0 := by
    have := cancel2 (e0 + e3) (by linear_combination h2e + h1)
    linear_combination this
  have he4 : e4 = e1 := by
    have := cancel2 (e1 - e4) (by linear_combination h3 - h4)
    linear_combination -this
  have he5 : e5 = -e0 := by
    have := cancel2 (e0 + e5) (by linear_combination h3 + h4)
    linear_combination this
  have he6 : e6 = -e0 := by
    have := cancel2 (e0 + e6) (by linear_combination h5 + h6)
    linear_combination this
  have he0 : e0 = 0 := cancel2 e0 (by linear_combination h7 - he2 + he5 + he6)
  have he3' : e3 = 0 := by rw [he3, he0, neg_zero]
  have he5' : e5 = 0 := by rw [he5, he0, neg_zero]
  have he6' : e6 = 0 := by rw [he6, he0, neg_zero]
  have he7 : e7 = 0 := by linear_combination -h8 + he0 + he3' + he5' + he6'
  refine ⟨e1, ?_⟩
  have hd4 : IsHomogDeg4 (e1 • sBKPCoeff (K := K)) := (isSL2Inv_smul e1 isSL2Inv_sBKPCoeff).1
  have hdε : HasReflChar charNeg (e1 • sBKPCoeff (K := K)) := by
    rw [hasReflChar_charNeg_iff]
    intro k
    funext S
    have := congrFun (reflCoeff_sBKPCoeff (K := K) k) S
    simp only [reflCoeff, permCoeff, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this ⊢
    rw [this]; ring
  have hb0 : ofList bkpTerms {0, 1, 2, 3} = 0 := by decide
  have hb1 : ofList bkpTerms {0, 1, 3, 4} = 1 := by decide
  have hb2 : ofList bkpTerms {0, 2, 3, 4} = -1 := by decide
  have hb3 : ofList bkpTerms {1, 2, 3, 4} = 0 := by decide
  have hb4 : ofList bkpTerms {0, 2, 3, 5} = 1 := by decide
  have hb5 : ofList bkpTerms {1, 2, 3, 5} = 0 := by decide
  have hb6 : ofList bkpTerms {1, 2, 3, 6} = 0 := by decide
  have hb7 : ofList bkpTerms {0, 4, 5, 6} = 0 := by decide
  refine eq_of_reps_eq h2 negTable_ok hsl.1 hcε hd4 hdε fun i ↦ ?_
  fin_cases i
  · change e0 = e1 * ((ofList bkpTerms {0, 1, 2, 3} : ℤ) : K); rw [hb0, he0]; simp
  · change e1 = e1 * ((ofList bkpTerms {0, 1, 3, 4} : ℤ) : K); rw [hb1]; simp
  · change e2 = e1 * ((ofList bkpTerms {0, 2, 3, 4} : ℤ) : K); rw [hb2, he2]; simp
  · change e3 = e1 * ((ofList bkpTerms {1, 2, 3, 4} : ℤ) : K); rw [hb3, he3']; simp
  · change e4 = e1 * ((ofList bkpTerms {0, 2, 3, 5} : ℤ) : K); rw [hb4, he4]; simp
  · change e5 = e1 * ((ofList bkpTerms {1, 2, 3, 5} : ℤ) : K); rw [hb5, he5']; simp
  · change e6 = e1 * ((ofList bkpTerms {1, 2, 3, 6} : ℤ) : K); rw [hb6, he6']; simp
  · change e7 = e1 * ((ofList bkpTerms {0, 4, 5, 6} : ℤ) : K); rw [hb7, he7]; simp

/-- Polynomial form of Headline Theorem 1: `maPoly c = C lam * sBKPc 0`. -/
theorem sl2_reflNeg_unique_maPoly {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {c : Finset (Fin 8) → K} (hsl : IsSL2Inv c)
    (hrefl : ∀ k : Fin 3, reflCoeff k c = -c) :
    ∃ lam : K, maPoly c = C lam * sBKPc 0 := by
  obtain ⟨lam, rfl⟩ := sl2_reflNeg_unique_sBKP h2 hsl hrefl
  exact ⟨lam, by rw [maPoly_smul, maPoly_sBKPCoeff]⟩

/-- Characteristic-zero specialization of `sl2_reflNeg_unique_sBKP`. -/
theorem sl2_reflNeg_unique_sBKP_charZero {K : Type*} [Field K] [CharZero K]
    {c : Finset (Fin 8) → K} (hsl : IsSL2Inv c)
    (hrefl : ∀ k : Fin 3, reflCoeff k c = -c) :
    ∃ lam : K, c = lam • sBKPCoeff :=
  sl2_reflNeg_unique_sBKP (by norm_num) hsl hrefl

/-- Exact dimension-one characterization of the `SL₂`-invariant `(-, -, -)` subspace:
a vector `c` is `SL₂`-invariant and `(-, -, -)` iff `c = lam • sBKPCoeff` for some `lam : K`. -/
theorem sl2_reflNeg_iff_smul_sBKP {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (c : Finset (Fin 8) → K) :
    (IsSL2Inv c ∧ ∀ k : Fin 3, reflCoeff k c = -c) ↔ ∃ lam : K, c = lam • sBKPCoeff := by
  constructor
  · rintro ⟨hsl, hrefl⟩
    exact sl2_reflNeg_unique_sBKP h2 hsl hrefl
  · rintro ⟨lam, rfl⟩
    refine ⟨isSL2Inv_smul lam isSL2Inv_sBKPCoeff, fun k ↦ ?_⟩
    funext S
    have := congrFun (reflCoeff_sBKPCoeff (K := K) k) S
    simp only [reflCoeff, permCoeff, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this ⊢
    rw [this]; ring

/-- **HEADLINE COROLLARY (`param_sl2_reflNeg_rigid`)**:
For **ANY** parameter space `A` (rational, algebraic, elliptic curve, or arbitrary type!) and
**ANY** parametric family `P : A → A → A → (Finset (Fin 8) → K)` that is pointwise `SL₂`-invariant
and `(-, -, -)` reflection-covariant, every specialization is a scalar multiple of constant
Schwarzian BKP `sBKPc 0`. In particular, **no nontrivial `SL₂`-invariant `(-, -, -)`
spectral-parameter deformation of Schwarzian BKP exists** (not even an elliptic `Q₄`-like one)! -/
theorem param_sl2_reflNeg_rigid {A K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (P : A → A → A → (Finset (Fin 8) → K))
    (hsl : ∀ a b d : A, IsSL2Inv (P a b d))
    (hrefl : ∀ (k : Fin 3) (a b d : A), reflCoeff k (P a b d) = -P a b d) :
    ∀ a b d : A, ∃ lam : K, maPoly (P a b d) = C lam * sBKPc 0 :=
  fun a b d ↦ sl2_reflNeg_unique_maPoly h2 (hsl a b d) (fun k ↦ hrefl k a b d)

/-- **HEADLINE COROLLARY (functional `ReflectionCovariant` version)**:
Over any infinite field `K` with `(2 : K) ≠ 0`, if `P : A → A → A → (Finset (Fin 8) → K)` is
pointwise `IsSL2Inv` and its evaluation `evalP (maPoly (P a b d))` satisfies
`ReflectionCovariant _ ![-1, -1, -1]`, then every specialization equals `C lam * sBKPc 0`. -/
theorem param_sl2_reflectionCovariant_rigid {A K : Type*} [Field K] [Infinite K] (h2 : (2 : K) ≠ 0)
    (P : A → A → A → (Finset (Fin 8) → K))
    (hsl : ∀ a b d : A, IsSL2Inv (P a b d))
    (hcov : ReflectionCovariant (fun a b d ↦ evalP (maPoly (P a b d))) ![(-1 : K), -1, -1]) :
    ∀ a b d : A, ∃ lam : K, maPoly (P a b d) = C lam * sBKPc 0 := by
  refine param_sl2_reflNeg_rigid h2 P hsl fun k a b d ↦ ?_
  have hk := reflCoeff_eq_of_evalP (k := k) (ε := (-1 : K)) (fun f ↦ by
    have := hcov k a b d f
    fin_cases k <;> simpa using this)
  rwa [neg_one_smul] at hk

end NegNegNeg

/-! ## Bonus: Every non-`(+, +, +)` reflection character has `SL₂`-invariant dimension `≤ 1`

Together with `(-, -, -)` (`dim = 1`, Schwarzian BKP) and `(+, +, +)` (`dim = 7`), this accounts
for all 7 non-trivial reflection eigenspaces inside the Catalan `C₄ = 14`-dimensional
`SL₂`-invariant space of the 3-cube. -/

section MixedCharacters

/-- Character `(+, +, -)`. -/
def charPPM : Fin 3 → Bool := ![false, false, true]

/-- Character `(+, -, -)`. -/
def charPMM : Fin 3 → Bool := ![false, true, true]

private def ppmReps : Fin 8 → Finset (Fin 8) :=
  ![{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4},
    {1, 2, 3, 4}, {0, 2, 3, 5}, {1, 2, 3, 5}, {1, 2, 3, 6}]

private def pmmReps : Fin 8 → Finset (Fin 8) :=
  ![{0, 1, 2, 3}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
    {0, 2, 3, 5}, {1, 2, 3, 5}, {2, 3, 4, 5}, {1, 2, 3, 6}]

private theorem ppmTable_ok : ∀ S : Finset (Fin 8), deg4EntryOK charPPM ppmReps S = true := by
  decide +kernel

private theorem pmmTable_ok : ∀ S : Finset (Fin 8), deg4EntryOK charPMM pmmReps S = true := by
  decide +kernel

/-- Uniqueness up to scalar in `(+, +, -)`: any two `SL₂`-invariant vectors of character
`(+, +, -)` agree once their value at `{0, 2, 3, 5}` agrees (hence `dim ≤ 1`). -/
theorem sl2_charPPM_eq_of_rep_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {c d : Finset (Fin 8) → K}
    (hc : IsSL2Inv c) (hcε : HasReflChar charPPM c)
    (hd : IsSL2Inv d) (hdε : HasReflChar charPPM d)
    (hrep : c {0, 2, 3, 5} = d {0, 2, 3, 5}) :
    c = d := by
  suffices hzero : ∀ x : Finset (Fin 8) → K,
      IsSL2Inv x → HasReflChar charPPM x → x {0, 2, 3, 5} = 0 → x = 0 by
    have hsub : c - d = 0 := by
      apply hzero (c - d)
      · refine ⟨fun S hS ↦ by simp [hc.1 S hS, hd.1 S hS], ?_, ?_⟩
        · funext T
          have h1 := congrFun hc.2.1 T; have h2' := congrFun hd.2.1 T
          simp only [opE, Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib] at h1 h2' ⊢
          rw [h1, h2', sub_self]
        · funext T
          have h1 := congrFun hc.2.2 T; have h2' := congrFun hd.2.2 T
          simp only [opF, Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib] at h1 h2' ⊢
          rw [h1, h2', sub_self]
      · intro k; funext S
        have h1 := congrFun (hcε k) S; have h2' := congrFun (hdε k) S
        simp only [reflCoeff, permCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2' ⊢
        rw [h1, h2']; ring
      · simp [hrep]
    exact sub_eq_zero.mp hsub
  intro x hx hxε hx5
  have rel : ∀ (b₀ b₁ b₂ : Bool) (A B : Finset (Fin 8)) (s : ℤ),
      reflWord b₀ b₁ b₂ A = B → charWordSign charPPM b₀ b₁ b₂ = s → x B = (s : K) * x A := by
    intro b₀ b₁ b₂ A B s h1 h2s; rw [← h1, coeff_reflWord hxε, h2s]
  have z0 : ∀ (b₀ b₁ b₂ : Bool) (S : Finset (Fin 8)),
      reflWord b₀ b₁ b₂ S = S → charWordSign charPPM b₀ b₁ b₂ = -1 → x S = 0 :=
    fun b₀ b₁ b₂ S h1 h2s ↦ coeff_eq_zero_of_neg_stab h2 hxε h1 h2s
  have m0125 : x {0, 1, 2, 5} = x {0, 1, 3, 4} := by
    simpa using rel true false false {0, 1, 3, 4} {0, 1, 2, 5} 1 (by decide) (by decide)
  have m0126 : x {0, 1, 2, 6} = x {0, 2, 3, 4} := by
    simpa using rel false true false {0, 2, 3, 4} {0, 1, 2, 6} 1 (by decide) (by decide)
  have m0127 : x {0, 1, 2, 7} = x {1, 2, 3, 4} := by
    simpa using rel true true false {1, 2, 3, 4} {0, 1, 2, 7} 1 (by decide) (by decide)
  have m0135 : x {0, 1, 3, 5} = 0 := z0 false false true _ (by decide) (by decide)
  have m0136 : x {0, 1, 3, 6} = -x {0, 2, 3, 5} := by
    simpa using rel false false true {0, 2, 3, 5} {0, 1, 3, 6} (-1) (by decide) (by decide)
  have m0137 : x {0, 1, 3, 7} = -x {1, 2, 3, 5} := by
    simpa using rel true false true {1, 2, 3, 5} {0, 1, 3, 7} (-1) (by decide) (by decide)
  have m0236 : x {0, 2, 3, 6} = 0 := z0 false false true _ (by decide) (by decide)
  have m0237 : x {0, 2, 3, 7} = -x {1, 2, 3, 6} := by
    simpa using rel false true true {1, 2, 3, 6} {0, 2, 3, 7} (-1) (by decide) (by decide)
  have m0345 : x {0, 3, 4, 5} = x {1, 2, 3, 5} := by
    simpa using rel true false false {1, 2, 3, 5} {0, 3, 4, 5} 1 (by decide) (by decide)
  have m0346 : x {0, 3, 4, 6} = x {1, 2, 3, 6} := by
    simpa using rel false true false {1, 2, 3, 6} {0, 3, 4, 6} 1 (by decide) (by decide)
  have m0347 : x {0, 3, 4, 7} = 0 := z0 false false true _ (by decide) (by decide)
  have m1237 : x {1, 2, 3, 7} = 0 := z0 false true true _ (by decide) (by decide)
  have eE012 := congrFun hx.2.1 {0, 1, 2}
  have eE013 := congrFun hx.2.1 {0, 1, 3}
  have eF01235 := congrFun hx.2.2 {0, 1, 2, 3, 5}
  have eE023 := congrFun hx.2.1 {0, 2, 3}
  have eF01236 := congrFun hx.2.2 {0, 1, 2, 3, 6}
  have eE123 := congrFun hx.2.1 {1, 2, 3}
  have eE034 := congrFun hx.2.1 {0, 3, 4}
  have c012 : ({0, 1, 2} : Finset (Fin 8))ᶜ = {3, 4, 5, 6, 7} := by decide
  have c013 : ({0, 1, 3} : Finset (Fin 8))ᶜ = {2, 4, 5, 6, 7} := by decide
  have c023 : ({0, 2, 3} : Finset (Fin 8))ᶜ = {1, 4, 5, 6, 7} := by decide
  have c034 : ({0, 3, 4} : Finset (Fin 8))ᶜ = {1, 2, 5, 6, 7} := by decide
  have c123 : ({1, 2, 3} : Finset (Fin 8))ᶜ = {0, 4, 5, 6, 7} := by decide
  simp only [opE, opF, Pi.zero_apply, c012, c013, c023, c034, c123,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true] at eE012 eE013 eF01235 eE023 eF01236 eE123 eE034
  have hsets :
      (insert (3 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 4}) ∧
      (insert (5 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 5}) ∧
      (insert (6 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 6}) ∧
      (insert (7 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 7}) ∧
      (insert (2 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 5}) ∧
      (insert (6 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 6}) ∧
      (insert (7 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 7}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 0 = {1, 2, 3, 5}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 1 = {0, 2, 3, 5}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 2 = {0, 1, 3, 5}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 3 = {0, 1, 2, 5}) ∧
      (({0, 1, 2, 3, 5} : Finset (Fin 8)).erase 5 = {0, 1, 2, 3}) ∧
      (insert (1 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 5}) ∧
      (insert (6 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 6}) ∧
      (insert (7 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 7}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 0 = {1, 2, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 1 = {0, 2, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 2 = {0, 1, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 3 = {0, 1, 2, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 6 = {0, 1, 2, 3}) ∧
      (insert (0 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {1, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {1, 2, 3, 5}) ∧
      (insert (6 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {1, 2, 3, 6}) ∧
      (insert (7 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = {1, 2, 3, 7}) ∧
      (insert (1 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 1, 3, 4}) ∧
      (insert (2 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 5}) ∧
      (insert (6 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 6}) ∧
      (insert (7 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 7}) := by decide
  simp only [hsets, m0125, m0126, m0127, m0135, m0136, m0137, m0236, m0237,
    m0345, m0346, m0347, m1237, hx5] at eE012 eE013 eF01235 eE023 eF01236 eE123 eE034
  have cancel2 : ∀ y : K, (2 : K) * y = 0 → y = 0 := fun y hy ↦ (mul_eq_zero.mp hy).resolve_left h2
  have hx6 : x {1, 2, 3, 5} = 0 := cancel2 _ (by linear_combination eF01235 - eE013)
  have hx7 : x {1, 2, 3, 6} = 0 := cancel2 _ (by linear_combination eF01236 - eE023)
  have hx2 : x {0, 1, 3, 4} = -x {0, 1, 2, 3} := by linear_combination eE013 + hx6
  have hx3 : x {0, 2, 3, 4} = -x {0, 1, 2, 3} := by linear_combination eE023 + hx7
  have hx4 : x {1, 2, 3, 4} = -x {0, 1, 2, 3} := by linear_combination eE123 - hx6 - hx7
  have hx0 : x {0, 1, 2, 3} = 0 := cancel2 _ (by linear_combination -eE034 + hx2 + hx3 + hx6 + hx7)
  have hx2' : x {0, 1, 3, 4} = 0 := by rw [hx2, hx0, neg_zero]
  have hx3' : x {0, 2, 3, 4} = 0 := by rw [hx3, hx0, neg_zero]
  have hx4' : x {1, 2, 3, 4} = 0 := by rw [hx4, hx0, neg_zero]
  have hx1 : x {0, 1, 2, 4} = 0 := by linear_combination eE012 - hx0 - hx2' - hx3' - hx4'
  refine eq_of_reps_eq h2 ppmTable_ok hx.1 hxε (fun _ _ ↦ rfl)
    (fun k ↦ by funext S; simp [reflCoeff, permCoeff]) fun i ↦ ?_
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2'
  · exact hx3'
  · exact hx4'
  · exact hx5
  · exact hx6
  · exact hx7

/-- Uniqueness up to scalar in `(+, -, -)`: any two `SL₂`-invariant vectors of character
`(+, -, -)` agree once their value at `{0, 1, 2, 3}` agrees (hence `dim ≤ 1`). -/
theorem sl2_charPMM_eq_of_rep_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {c d : Finset (Fin 8) → K}
    (hc : IsSL2Inv c) (hcε : HasReflChar charPMM c)
    (hd : IsSL2Inv d) (hdε : HasReflChar charPMM d)
    (hrep : c {0, 1, 2, 3} = d {0, 1, 2, 3}) :
    c = d := by
  suffices hzero : ∀ x : Finset (Fin 8) → K,
      IsSL2Inv x → HasReflChar charPMM x → x {0, 1, 2, 3} = 0 → x = 0 by
    have hsub : c - d = 0 := by
      apply hzero (c - d)
      · refine ⟨fun S hS ↦ by simp [hc.1 S hS, hd.1 S hS], ?_, ?_⟩
        · funext T
          have h1 := congrFun hc.2.1 T; have h2' := congrFun hd.2.1 T
          simp only [opE, Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib] at h1 h2' ⊢
          rw [h1, h2', sub_self]
        · funext T
          have h1 := congrFun hc.2.2 T; have h2' := congrFun hd.2.2 T
          simp only [opF, Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib] at h1 h2' ⊢
          rw [h1, h2', sub_self]
      · intro k; funext S
        have h1 := congrFun (hcε k) S; have h2' := congrFun (hdε k) S
        simp only [reflCoeff, permCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2' ⊢
        rw [h1, h2']; ring
      · simp [hrep]
    exact sub_eq_zero.mp hsub
  intro x hx hxε hx0
  have rel : ∀ (b₀ b₁ b₂ : Bool) (A B : Finset (Fin 8)) (s : ℤ),
      reflWord b₀ b₁ b₂ A = B → charWordSign charPMM b₀ b₁ b₂ = s → x B = (s : K) * x A := by
    intro b₀ b₁ b₂ A B s h1 h2s; rw [← h1, coeff_reflWord hxε, h2s]
  have z0 : ∀ (b₀ b₁ b₂ : Bool) (S : Finset (Fin 8)),
      reflWord b₀ b₁ b₂ S = S → charWordSign charPMM b₀ b₁ b₂ = -1 → x S = 0 :=
    fun b₀ b₁ b₂ S h1 h2s ↦ coeff_eq_zero_of_neg_stab h2 hxε h1 h2s
  have m0124 : x {0, 1, 2, 4} = 0 := z0 false true false _ (by decide) (by decide)
  have m0125 : x {0, 1, 2, 5} = x {0, 1, 3, 4} := by
    simpa using rel true false false {0, 1, 3, 4} {0, 1, 2, 5} 1 (by decide) (by decide)
  have m0126 : x {0, 1, 2, 6} = -x {0, 2, 3, 4} := by
    simpa using rel false true false {0, 2, 3, 4} {0, 1, 2, 6} (-1) (by decide) (by decide)
  have m0127 : x {0, 1, 2, 7} = -x {1, 2, 3, 4} := by
    simpa using rel true true false {1, 2, 3, 4} {0, 1, 2, 7} (-1) (by decide) (by decide)
  have m0135 : x {0, 1, 3, 5} = 0 := z0 false false true _ (by decide) (by decide)
  have m0136 : x {0, 1, 3, 6} = -x {0, 2, 3, 5} := by
    simpa using rel false false true {0, 2, 3, 5} {0, 1, 3, 6} (-1) (by decide) (by decide)
  have m0137 : x {0, 1, 3, 7} = -x {1, 2, 3, 5} := by
    simpa using rel true false true {1, 2, 3, 5} {0, 1, 3, 7} (-1) (by decide) (by decide)
  have m0236 : x {0, 2, 3, 6} = 0 := z0 false false true _ (by decide) (by decide)
  have m0237 : x {0, 2, 3, 7} = x {1, 2, 3, 6} := by
    simpa using rel false true true {1, 2, 3, 6} {0, 2, 3, 7} 1 (by decide) (by decide)
  have m0345 : x {0, 3, 4, 5} = x {1, 2, 3, 5} := by
    simpa using rel true false false {1, 2, 3, 5} {0, 3, 4, 5} 1 (by decide) (by decide)
  have m0346 : x {0, 3, 4, 6} = -x {1, 2, 3, 6} := by
    simpa using rel false true false {1, 2, 3, 6} {0, 3, 4, 6} (-1) (by decide) (by decide)
  have m0347 : x {0, 3, 4, 7} = 0 := z0 false false true _ (by decide) (by decide)
  have m2346 : x {2, 3, 4, 6} = x {0, 2, 3, 5} := by
    simpa using rel false true true {0, 2, 3, 5} {2, 3, 4, 6} 1 (by decide) (by decide)
  have m2347 : x {2, 3, 4, 7} = x {1, 2, 3, 5} := by
    simpa using rel false true true {1, 2, 3, 5} {2, 3, 4, 7} 1 (by decide) (by decide)
  have eE012 := congrFun hx.2.1 {0, 1, 2}
  have eF01234 := congrFun hx.2.2 {0, 1, 2, 3, 4}
  have eE013 := congrFun hx.2.1 {0, 1, 3}
  have eE023 := congrFun hx.2.1 {0, 2, 3}
  have eF01236 := congrFun hx.2.2 {0, 1, 2, 3, 6}
  have eE034 := congrFun hx.2.1 {0, 3, 4}
  have eE234 := congrFun hx.2.1 {2, 3, 4}
  have c012 : ({0, 1, 2} : Finset (Fin 8))ᶜ = {3, 4, 5, 6, 7} := by decide
  have c013 : ({0, 1, 3} : Finset (Fin 8))ᶜ = {2, 4, 5, 6, 7} := by decide
  have c023 : ({0, 2, 3} : Finset (Fin 8))ᶜ = {1, 4, 5, 6, 7} := by decide
  have c034 : ({0, 3, 4} : Finset (Fin 8))ᶜ = {1, 2, 5, 6, 7} := by decide
  have c234 : ({2, 3, 4} : Finset (Fin 8))ᶜ = {0, 1, 5, 6, 7} := by decide
  simp only [opE, opF, Pi.zero_apply, c012, c013, c023, c034, c234,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true] at eE012 eF01234 eE013 eE023 eF01236 eE034 eE234
  have hsets :
      (insert (3 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 4}) ∧
      (insert (5 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 5}) ∧
      (insert (6 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 6}) ∧
      (insert (7 : Fin 8) ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 7}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 0 = {1, 2, 3, 4}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 1 = {0, 2, 3, 4}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 2 = {0, 1, 3, 4}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 3 = {0, 1, 2, 4}) ∧
      (({0, 1, 2, 3, 4} : Finset (Fin 8)).erase 4 = {0, 1, 2, 3}) ∧
      (insert (2 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 5}) ∧
      (insert (6 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 6}) ∧
      (insert (7 : Fin 8) ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 7}) ∧
      (insert (1 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 1, 2, 3}) ∧
      (insert (4 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 5}) ∧
      (insert (6 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 6}) ∧
      (insert (7 : Fin 8) ({0, 2, 3} : Finset (Fin 8)) = {0, 2, 3, 7}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 0 = {1, 2, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 1 = {0, 2, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 2 = {0, 1, 3, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 3 = {0, 1, 2, 6}) ∧
      (({0, 1, 2, 3, 6} : Finset (Fin 8)).erase 6 = {0, 1, 2, 3}) ∧
      (insert (1 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 1, 3, 4}) ∧
      (insert (2 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 5}) ∧
      (insert (6 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 6}) ∧
      (insert (7 : Fin 8) ({0, 3, 4} : Finset (Fin 8)) = {0, 3, 4, 7}) ∧
      (insert (0 : Fin 8) ({2, 3, 4} : Finset (Fin 8)) = {0, 2, 3, 4}) ∧
      (insert (1 : Fin 8) ({2, 3, 4} : Finset (Fin 8)) = {1, 2, 3, 4}) ∧
      (insert (5 : Fin 8) ({2, 3, 4} : Finset (Fin 8)) = {2, 3, 4, 5}) ∧
      (insert (6 : Fin 8) ({2, 3, 4} : Finset (Fin 8)) = {2, 3, 4, 6}) ∧
      (insert (7 : Fin 8) ({2, 3, 4} : Finset (Fin 8)) = {2, 3, 4, 7}) := by decide
  simp only [hsets, m0124, m0125, m0126, m0127, m0135, m0136, m0137, m0236, m0237,
    m0345, m0346, m0347, m2346, m2347, hx0] at eE012 eF01234 eE013 eE023 eF01236 eE034 eE234
  have cancel2 : ∀ y : K, (2 : K) * y = 0 → y = 0 := fun y hy ↦ (mul_eq_zero.mp hy).resolve_left h2
  have hx1 : x {0, 1, 3, 4} = 0 := cancel2 _ (by linear_combination eE012 + eF01234)
  have hx3 : x {1, 2, 3, 4} = -x {0, 2, 3, 4} := by
    have := cancel2 (x {0, 2, 3, 4} + x {1, 2, 3, 4}) (by linear_combination eF01234 - eE012)
    linear_combination this
  have hx7 : x {1, 2, 3, 6} = 0 := cancel2 _ (by linear_combination eE023 + eF01236)
  have hx4 : x {0, 2, 3, 5} = -x {0, 2, 3, 4} := by
    have := cancel2 (x {0, 2, 3, 4} + x {0, 2, 3, 5}) (by linear_combination eE023 - eF01236)
    linear_combination this
  have hx5 : x {1, 2, 3, 5} = x {0, 2, 3, 4} := by linear_combination -eE013 + hx1 - hx4
  have hx2 : x {0, 2, 3, 4} = 0 := cancel2 _ (by linear_combination eE034 - hx1 - hx5 + hx7)
  have hx3' : x {1, 2, 3, 4} = 0 := by rw [hx3, hx2, neg_zero]
  have hx4' : x {0, 2, 3, 5} = 0 := by rw [hx4, hx2, neg_zero]
  have hx5' : x {1, 2, 3, 5} = 0 := by rw [hx5, hx2]
  have hx6 : x {2, 3, 4, 5} = 0 := by linear_combination eE234 - hx2 - hx3' - hx4' - hx5'
  refine eq_of_reps_eq h2 pmmTable_ok hx.1 hxε (fun _ _ ↦ rfl)
    (fun k ↦ by funext S; simp [reflCoeff, permCoeff]) fun i ↦ ?_
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3'
  · exact hx4'
  · exact hx5'
  · exact hx6
  · exact hx7

/-- Conjugating a reflection character by `swapPerm12`, `swapPerm13`, or `swapPerm23` permutes
the character entries accordingly. -/
private theorem hasReflChar_swap13 {K : Type*} [CommRing K] {ε : Fin 3 → Bool}
    {c : Finset (Fin 8) → K} (hc : HasReflChar ε c) :
    HasReflChar ![ε 2, ε 1, ε 0] (permCoeff swapPerm13 c) := by
  intro k; funext S
  have hcomm : ∀ (v : Fin 8),
      swapPerm13 (reflPerm k v) = reflPerm (![2, 1, 0] k) (swapPerm13 v) := by
    intro v; fin_cases k <;> fin_cases v <;> decide
  have hmap : (S.map (reflPerm k).toEmbedding).map swapPerm13.toEmbedding =
      (S.map swapPerm13.toEmbedding).map (reflPerm (![2, 1, 0] k)).toEmbedding := by
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨swapPerm13 v, ⟨v, hv, rfl⟩, (hcomm v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨reflPerm k v, ⟨v, hv, rfl⟩, hcomm v⟩
  simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul]
  rw [hmap]
  have hk := congrFun (hc (![2, 1, 0] k)) (S.map swapPerm13.toEmbedding)
  simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul] at hk
  rw [hk]
  fin_cases k <;> rfl

private theorem hasReflChar_swap23 {K : Type*} [CommRing K] {ε : Fin 3 → Bool}
    {c : Finset (Fin 8) → K} (hc : HasReflChar ε c) :
    HasReflChar ![ε 0, ε 2, ε 1] (permCoeff swapPerm23 c) := by
  intro k; funext S
  have hcomm : ∀ (v : Fin 8),
      swapPerm23 (reflPerm k v) = reflPerm (![0, 2, 1] k) (swapPerm23 v) := by
    intro v; fin_cases k <;> fin_cases v <;> decide
  have hmap : (S.map (reflPerm k).toEmbedding).map swapPerm23.toEmbedding =
      (S.map swapPerm23.toEmbedding).map (reflPerm (![0, 2, 1] k)).toEmbedding := by
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨swapPerm23 v, ⟨v, hv, rfl⟩, (hcomm v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨reflPerm k v, ⟨v, hv, rfl⟩, hcomm v⟩
  simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul]
  rw [hmap]
  have hk := congrFun (hc (![0, 2, 1] k)) (S.map swapPerm23.toEmbedding)
  simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul] at hk
  rw [hk]
  fin_cases k <;> rfl

private theorem hasReflChar_swap12 {K : Type*} [CommRing K] {ε : Fin 3 → Bool}
    {c : Finset (Fin 8) → K} (hc : HasReflChar ε c) :
    HasReflChar ![ε 1, ε 0, ε 2] (permCoeff swapPerm12 c) := by
  intro k; funext S
  have hcomm : ∀ (v : Fin 8),
      swapPerm12 (reflPerm k v) = reflPerm (![1, 0, 2] k) (swapPerm12 v) := by
    intro v; fin_cases k <;> fin_cases v <;> decide
  have hmap : (S.map (reflPerm k).toEmbedding).map swapPerm12.toEmbedding =
      (S.map swapPerm12.toEmbedding).map (reflPerm (![1, 0, 2] k)).toEmbedding := by
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨swapPerm12 v, ⟨v, hv, rfl⟩, (hcomm v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨reflPerm k v, ⟨v, hv, rfl⟩, hcomm v⟩
  simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul]
  rw [hmap]
  have hk := congrFun (hc (![1, 0, 2] k)) (S.map swapPerm12.toEmbedding)
  simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul] at hk
  rw [hk]
  fin_cases k <;> rfl

private theorem permCoeff_injective {K : Type*} [CommRing K] (π : Equiv.Perm (Fin 8)) :
    Function.Injective (permCoeff (K := K) π) := by
  intro c₁ c₂ h
  funext S
  have hS := congrFun h (S.map π.symm.toEmbedding)
  simp only [permCoeff, Finset.map_map] at hS
  have hid : π.symm.toEmbedding.trans π.toEmbedding = Function.Embedding.refl (Fin 8) := by
    ext v; simp
  simpa [hid] using hS

/-- **Every non-`(+, +, +)` reflection character has `SL₂`-invariant dimension `≤ 1`**:
for ANY character `ε : Fin 3 → Bool` with `ε ≠ ![false, false, false]`, any two `SL₂`-invariant
vectors of character `ε` are linearly dependent (over any field with `(2 : K) ≠ 0`). -/
theorem sl2_nonPPP_dim_le_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (ε : Fin 3 → Bool) (hε : ε ≠ ![false, false, false])
    {c d : Finset (Fin 8) → K}
    (hc : IsSL2Inv c) (hcε : HasReflChar ε c)
    (hd : IsSL2Inv d) (hdε : HasReflChar ε d) :
    ∃ (a b : K), (a ≠ 0 ∨ b ≠ 0) ∧ a • c + b • d = 0 := by
  have dep_of_unique : ∀ {η : Fin 3 → Bool} (S₀ : Finset (Fin 8)),
      HasReflChar η c → HasReflChar η d →
      (∀ {x y : Finset (Fin 8) → K}, IsSL2Inv x → HasReflChar η x →
        IsSL2Inv y → HasReflChar η y → x S₀ = y S₀ → x = y) →
      ∃ (a b : K), (a ≠ 0 ∨ b ≠ 0) ∧ a • c + b • d = 0 := by
    intro η S₀ hcη hdη huniq
    by_cases hc0 : c S₀ = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      have : c = 0 := huniq hc hcη ⟨fun _ _ ↦ rfl, by ext; simp [opE], by ext; simp [opF]⟩
        (fun k ↦ by funext S; simp [reflCoeff, permCoeff]) hc0
      simp [this]
    · refine ⟨d S₀, -c S₀, Or.inr (neg_ne_zero.mpr hc0), ?_⟩
      have hsc : d S₀ • c = c S₀ • d :=
        huniq (isSL2Inv_smul _ hc)
          (fun k ↦ by
            funext S
            have := congrFun (hcη k) S
            simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul] at this ⊢
            rw [this]; ring)
          (isSL2Inv_smul _ hd)
          (fun k ↦ by
            funext S
            have := congrFun (hdη k) S
            simp only [reflCoeff, permCoeff, Pi.smul_apply, smul_eq_mul] at this ⊢
            rw [this]; ring)
          (by simp [mul_comm])
      rw [hsc, neg_smul, add_neg_cancel]
  have hε_eq : ε = ![ε 0, ε 1, ε 2] := by funext k; fin_cases k <;> rfl
  rw [hε_eq] at hε hcε hdε
  cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2b : ε 2
  · exact absurd (by simp [h0, h1, h2b]) hε
  · -- (+, +, -)
    rw [h0, h1, h2b] at hcε hdε
    exact dep_of_unique {0, 2, 3, 5} hcε hdε (sl2_charPPM_eq_of_rep_eq h2)
  · -- (+, -, +): conjugate by swap23 to (+, +, -)
    rw [h0, h1, h2b] at hcε hdε
    exact dep_of_unique (({0, 2, 3, 5} : Finset (Fin 8)).map swapPerm23.toEmbedding) hcε hdε
      fun hx hxε hy hyε hxy ↦
        permCoeff_injective swapPerm23 <|
          sl2_charPPM_eq_of_rep_eq h2 (isSL2Inv_permCoeff _ hx) (hasReflChar_swap23 hxε)
            (isSL2Inv_permCoeff _ hy) (hasReflChar_swap23 hyε) hxy
  · -- (+, -, -)
    rw [h0, h1, h2b] at hcε hdε
    exact dep_of_unique {0, 1, 2, 3} hcε hdε (sl2_charPMM_eq_of_rep_eq h2)
  · -- (-, +, +): conjugate by swap13 to (+, +, -)
    rw [h0, h1, h2b] at hcε hdε
    exact dep_of_unique (({0, 2, 3, 5} : Finset (Fin 8)).map swapPerm13.toEmbedding) hcε hdε
      fun hx hxε hy hyε hxy ↦
        permCoeff_injective swapPerm13 <|
          sl2_charPPM_eq_of_rep_eq h2 (isSL2Inv_permCoeff _ hx) (hasReflChar_swap13 hxε)
            (isSL2Inv_permCoeff _ hy) (hasReflChar_swap13 hyε) hxy
  · -- (-, +, -): conjugate by swap12 to (+, -, -)
    rw [h0, h1, h2b] at hcε hdε
    exact dep_of_unique (({0, 1, 2, 3} : Finset (Fin 8)).map swapPerm12.toEmbedding) hcε hdε
      fun hx hxε hy hyε hxy ↦
        permCoeff_injective swapPerm12 <|
          sl2_charPMM_eq_of_rep_eq h2 (isSL2Inv_permCoeff _ hx) (hasReflChar_swap12 hxε)
            (isSL2Inv_permCoeff _ hy) (hasReflChar_swap12 hyε) hxy
  · -- (-, -, +): conjugate by swap13 to (+, -, -)
    rw [h0, h1, h2b] at hcε hdε
    exact dep_of_unique (({0, 1, 2, 3} : Finset (Fin 8)).map swapPerm13.toEmbedding) hcε hdε
      fun hx hxε hy hyε hxy ↦
        permCoeff_injective swapPerm13 <|
          sl2_charPMM_eq_of_rep_eq h2 (isSL2Inv_permCoeff _ hx) (hasReflChar_swap13 hxε)
            (isSL2Inv_permCoeff _ hy) (hasReflChar_swap13 hyε) hxy
  · -- (-, -, -)
    rw [h0, h1, h2b] at hcε hdε
    refine dep_of_unique {0, 1, 3, 4} hcε hdε fun hx hxε hy hyε hxy ↦ ?_
    obtain ⟨a, rfl⟩ := sl2_reflNeg_unique_sBKP h2 hx ((hasReflChar_charNeg_iff _).mp hxε)
    obtain ⟨b, rfl⟩ := sl2_reflNeg_unique_sBKP h2 hy ((hasReflChar_charNeg_iff _).mp hyε)
    have h1' : ofList bkpTerms {0, 1, 3, 4} = 1 := by decide
    have hab : a = b := by
      simpa [sBKPCoeff, Symmetry.bkpCoeff, h1'] using hxy
    rw [hab]

end MixedCharacters

end IntegrableSystems.CubeType.O2Param
