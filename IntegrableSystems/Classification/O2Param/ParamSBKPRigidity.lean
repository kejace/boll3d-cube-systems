module

public import IntegrableSystems.Classification.O2Param.ParamDefs
public import IntegrableSystems.Classification.O2Param.ParamSL2Space

/-!
# O2-P Half 2: Unconditional 4-Face Nonlinear Rigidity of Schwarzian BKP (Without `SL₂`!)

Inside the 8-dimensional degree-4 `(-, -, -)` reflection-antisymmetric space of the 3-cube, the
24 monomials of Schwarzian BKP split into **three** `(ℤ/2)³`-orbits `e₁, e₂, e₄` of 8 terms each:
`schwarzianBKP = e₁ - e₂ + e₄`.

This file proves **unconditional 4-face nonlinear rigidity** on the 3-dimensional `sBKP`-support
space `sbkpSupportRule u v w = u * e₁ + v * e₂ + w * e₄` — with **NO `SL₂`-invariance**, **NO
rationality/continuity**, and **NO `S₃`-covariance** assumed!

## Main unconditional results (ZERO `sorry`, ZERO `native_decide`)

* `e1_sub_e2_add_e4`: `e₁ - e₂ + e₄ = schwarzianBKP = evalP (sBKPc 0)`.
* `sbkpSupport_4face_signGauge`: over ANY infinite field `K` with `(2 : K) ≠ 0`, if
  `u, v, w : Fin 4 → K` have full `sBKP` support (`∀ f, u f ≠ 0 ∧ v f ≠ 0 ∧ w f ≠ 0`) and
  `GenericAgreeS (sbkpSupportSystem u v w)`, then there exist signs `s₁, s₂, s₃ ∈ {±1}` such that
  every face is the directional sign-gauge twist of `sBKP` by `m = ![1, s₁, s₂, s₃]`:
  - face 0: `v 0 = -s₁ * u 0`, `w 0 = s₂ * u 0`,
  - face 1: `v 1 = -s₁ * u 1`, `w 1 = s₃ * u 1`,
  - face 2: `v 2 = -s₂ * u 2`, `w 2 = s₃ * u 2`,
  - face 3: `v 3 = -s₁ * s₂ * u 3`, `w 3 = s₁ * s₃ * u 3`.
* `sbkpSupport_4face_iff`: exact **necessary and sufficient** characterization over `[CharZero K]`
  — `GenericAgreeS (sbkpSupportSystem u v w)` holds **iff** the system is a nonzero face-rescaling
  of a directional sign gauge `FaceSystem.dirGauge schwarzianBKP m` (`m : Fin 4 → {±1}`).
* `sbkpSupport_const_iff`: for a single (constant) rule,
  `GenericAgree (sbkpSupportRule u v w) ↔ v = -u ∧ w = u` (pure `sBKP`!).
* `sbkpSupport_param_iff`: for **ANY** nonempty parameter type `A` (rational, algebraic, elliptic
  curve, or arbitrary set!), `ParamGenericAgree (sbkpSupportParamRule u v w)` holds **iff** there
  exists a sign function `m : A → {±1}` such that
  `v a b c = -(m a * m b) * u a b c ∧ w a b c = (m a * m c) * u a b c` for all `a, b, c : A`
  (and on the diagonal `a = b = c`, it is literally `u a a a * schwarzianBKP`!).
* `sbkpSupport_polyParam_rigid`: for ANY nonzero polynomial coefficients
  `u, v, w : MvPolynomial (Fin 3) K` over `[CharZero K]`, Zariski-generic parametric consistency
  `ParamZariskiGenericAgree` eliminates even the sign gauge and forces **`v = -u ∧ w = u`** as
  polynomials (pure constant `sBKP` up to an overall polynomial scalar `u`)!
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Param

open Function Finset MvPolynomial Multiaffine
open IntegrableSystems.CubeType IntegrableSystems.CubeType.Symmetry
  IntegrableSystems.CubeType.ConfluentSBKP

section Basis

variable {K : Type*} [CommRing K]

/-- First 8-term `(ℤ/2)³`-orbit of Schwarzian BKP (representative `{0, 1, 3, 4}`). -/
def e1 (f : Fin 8 → K) : K :=
  f 0 * f 1 * f 3 * f 4 - f 0 * f 1 * f 2 * f 5 - f 1 * f 2 * f 4 * f 6 + f 1 * f 3 * f 5 * f 6 +
  f 0 * f 2 * f 4 * f 7 - f 0 * f 3 * f 5 * f 7 - f 3 * f 4 * f 6 * f 7 + f 2 * f 5 * f 6 * f 7

/-- Second 8-term `(ℤ/2)³`-orbit of Schwarzian BKP (representative `{0, 2, 3, 4}`). -/
def e2 (f : Fin 8 → K) : K :=
  f 0 * f 2 * f 3 * f 4 - f 1 * f 2 * f 4 * f 5 - f 0 * f 1 * f 2 * f 6 + f 2 * f 3 * f 5 * f 6 +
  f 0 * f 1 * f 4 * f 7 - f 3 * f 4 * f 5 * f 7 - f 0 * f 3 * f 6 * f 7 + f 1 * f 5 * f 6 * f 7

/-- Third 8-term `(ℤ/2)³`-orbit of Schwarzian BKP (representative `{0, 2, 3, 5}`). -/
def e4 (f : Fin 8 → K) : K :=
  f 0 * f 2 * f 3 * f 5 - f 1 * f 3 * f 4 * f 5 - f 0 * f 1 * f 3 * f 6 + f 2 * f 3 * f 4 * f 6 +
  f 0 * f 1 * f 5 * f 7 - f 2 * f 4 * f 5 * f 7 - f 0 * f 2 * f 6 * f 7 + f 1 * f 4 * f 6 * f 7

/-- `e₁ - e₂ + e₄ = schwarzianBKP`. -/
theorem e1_sub_e2_add_e4 {K : Type*} [Field K] (f : Fin 8 → K) :
    e1 f - e2 f + e4 f = schwarzianBKP f := by
  simp only [e1, e2, e4, schwarzianBKP]
  ring

/-- `e₁ - e₂ + e₄ = evalP (sBKPc 0)`. -/
theorem e1_sub_e2_add_e4_eq_evalP {K : Type*} [Field K] (f : Fin 8 → K) :
    e1 f - e2 f + e4 f = evalP (sBKPc 0) f := by
  rw [e1_sub_e2_add_e4, evalP, eval_sBKPc_zero]

/-- General 3-parameter rule on the Schwarzian BKP support: `u * e₁ + v * e₂ + w * e₄`. -/
def sbkpSupportRule (u v w : K) (f : Fin 8 → K) : K :=
  u * e1 f + v * e2 f + w * e4 f

/-- At `(u, -u, u)`, `sbkpSupportRule` is `u * schwarzianBKP`. -/
theorem sbkpSupportRule_sBKP {K : Type*} [Field K] (u : K) (f : Fin 8 → K) :
    sbkpSupportRule u (-u) u f = u * schwarzianBKP f := by
  rw [← e1_sub_e2_add_e4, sbkpSupportRule]
  ring

/-- Every `sbkpSupportRule u v w` is multiaffine. -/
theorem multiAffine_sbkpSupportRule {K : Type*} [Field K] (u v w : K) :
    MultiAffine (sbkpSupportRule u v w) := by
  intro f i y
  fin_cases i <;> simp [sbkpSupportRule, e1, e2, e4, update] <;> ring

/-- The 4-face system placing `sbkpSupportRule (u f) (v f) (w f)` on lower face `f` and its
opposite upper face `oppFace f`. -/
def sbkpSupportSystem (u v w : Fin 4 → K) : FaceSystem K where
  lower ℓ := sbkpSupportRule (u ℓ) (v ℓ) (w ℓ)
  upper i := sbkpSupportRule (u (oppFace i)) (v (oppFace i)) (w (oppFace i))

/-- Every `sbkpSupportSystem u v w` is multiaffine. -/
theorem multiAffine_sbkpSupportSystem {K : Type*} [Field K] (u v w : Fin 4 → K) :
    (sbkpSupportSystem u v w).MultiAffine :=
  ⟨fun _ ↦ multiAffine_sbkpSupportRule _ _ _, fun _ ↦ multiAffine_sbkpSupportRule _ _ _⟩

/-- Parametric rule on the `sBKP`-support space over an arbitrary parameter space `A`. -/
def sbkpSupportParamRule {A : Type*} (u v w : A → A → A → K) : ParamRule A K :=
  fun a b c ↦ sbkpSupportRule (u a b c) (v a b c) (w a b c)

/-- `paramSystem` of `sbkpSupportParamRule` is an `sbkpSupportSystem`. -/
theorem paramSystem_sbkpSupportParamRule {A : Type*} (u v w : A → A → A → K) (α : Fin 4 → A) :
    paramSystem (sbkpSupportParamRule u v w) α =
      sbkpSupportSystem
        (fun ℓ ↦ u (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2)))
        (fun ℓ ↦ v (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2)))
        (fun ℓ ↦ w (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2))) := by
  unfold paramSystem sbkpSupportSystem sbkpSupportParamRule
  congr 1
  funext i
  rw [upperTriple_eq_lowerTriple_opp]

end Basis

/-! ## Explicit homogenization & polynomial cross-certificate evaluation -/

section CertificateEval

variable {K : Type*} [Field K]

/-- Every cross polynomial `crossPolyS S i j` (`i, j : Fin 4`) vanishes under `GenericAgreeS S`
over an infinite field. -/
theorem crossPolyS_eq_zero_of_genericAgreeS [Infinite K] {S : FaceSystem K}
    (hS : S.MultiAffine) (hGA : GenericAgreeS S) (i j : Fin 4) :
    crossPolyS S i j = 0 := by
  obtain ⟨g, hg, hgz⟩ := hGA
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ ?_
  obtain ⟨hreg, hag⟩ := hgz z hz
  have hA : ∀ k : Fin 4, eval z (upperAS S k) ≠ 0 := fun k ↦ by
    rw [eval_upperAS hS z k fun m ↦ hreg.1 _]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hreg.1 _) (hreg.2 k)
  have htop : (initialOfCoords z).topS S i = (initialOfCoords z).topS S j := by
    have h0 : ∀ k : Fin 4, (initialOfCoords z).topS S 0 = (initialOfCoords z).topS S k := by
      intro k
      fin_cases k
      · rfl
      · exact hag.1
      · exact hag.2.1
      · exact hag.2.2
    rw [← h0 i, ← h0 j]
  rw [Initial.topS, Initial.topS,
      solve_upperFaceS_eq hS z i (fun m ↦ hreg.1 _),
      solve_upperFaceS_eq hS z j (fun m ↦ hreg.1 _),
      neg_div, neg_div, neg_inj, div_eq_div_iff (hA i) (hA j)] at htop
  rw [crossPolyS, map_sub, map_mul, map_mul, sub_eq_zero]
  exact htop

/-- Explicit pair-homogenization of `e₁`. -/
private def e1Homog (n d : Fin 8 → K) : K :=
  n 0 * n 1 * n 3 * n 4 * d 2 * d 5 * d 6 * d 7 -
  n 0 * n 1 * n 2 * n 5 * d 3 * d 4 * d 6 * d 7 -
  n 1 * n 2 * n 4 * n 6 * d 0 * d 3 * d 5 * d 7 +
  n 1 * n 3 * n 5 * n 6 * d 0 * d 2 * d 4 * d 7 +
  n 0 * n 2 * n 4 * n 7 * d 1 * d 3 * d 5 * d 6 -
  n 0 * n 3 * n 5 * n 7 * d 1 * d 2 * d 4 * d 6 -
  n 3 * n 4 * n 6 * n 7 * d 0 * d 1 * d 2 * d 5 +
  n 2 * n 5 * n 6 * n 7 * d 0 * d 1 * d 3 * d 4

/-- Explicit pair-homogenization of `e₂`. -/
private def e2Homog (n d : Fin 8 → K) : K :=
  n 0 * n 2 * n 3 * n 4 * d 1 * d 5 * d 6 * d 7 -
  n 1 * n 2 * n 4 * n 5 * d 0 * d 3 * d 6 * d 7 -
  n 0 * n 1 * n 2 * n 6 * d 3 * d 4 * d 5 * d 7 +
  n 2 * n 3 * n 5 * n 6 * d 0 * d 1 * d 4 * d 7 +
  n 0 * n 1 * n 4 * n 7 * d 2 * d 3 * d 5 * d 6 -
  n 3 * n 4 * n 5 * n 7 * d 0 * d 1 * d 2 * d 6 -
  n 0 * n 3 * n 6 * n 7 * d 1 * d 2 * d 4 * d 5 +
  n 1 * n 5 * n 6 * n 7 * d 0 * d 2 * d 3 * d 4

/-- Explicit pair-homogenization of `e₄`. -/
private def e4Homog (n d : Fin 8 → K) : K :=
  n 0 * n 2 * n 3 * n 5 * d 1 * d 4 * d 6 * d 7 -
  n 1 * n 3 * n 4 * n 5 * d 0 * d 2 * d 6 * d 7 -
  n 0 * n 1 * n 3 * n 6 * d 2 * d 4 * d 5 * d 7 +
  n 2 * n 3 * n 4 * n 6 * d 0 * d 1 * d 5 * d 7 +
  n 0 * n 1 * n 5 * n 7 * d 2 * d 3 * d 4 * d 6 -
  n 2 * n 4 * n 5 * n 7 * d 0 * d 1 * d 3 * d 6 -
  n 0 * n 2 * n 6 * n 7 * d 1 * d 3 * d 4 * d 5 +
  n 1 * n 4 * n 6 * n 7 * d 0 * d 2 * d 3 * d 5

private def e1List : List (Finset (Fin 8) × ℤ) :=
  [({0, 1, 3, 4}, 1), ({0, 1, 2, 5}, -1), ({1, 2, 4, 6}, -1), ({1, 3, 5, 6}, 1),
   ({0, 2, 4, 7}, 1), ({0, 3, 5, 7}, -1), ({3, 4, 6, 7}, -1), ({2, 5, 6, 7}, 1)]

private def e2List : List (Finset (Fin 8) × ℤ) :=
  [({0, 2, 3, 4}, 1), ({1, 2, 4, 5}, -1), ({0, 1, 2, 6}, -1), ({2, 3, 5, 6}, 1),
   ({0, 1, 4, 7}, 1), ({3, 4, 5, 7}, -1), ({0, 3, 6, 7}, -1), ({1, 5, 6, 7}, 1)]

private def e4List : List (Finset (Fin 8) × ℤ) :=
  [({0, 2, 3, 5}, 1), ({1, 3, 4, 5}, -1), ({0, 1, 3, 6}, -1), ({2, 3, 4, 6}, 1),
   ({0, 1, 5, 7}, 1), ({2, 4, 5, 7}, -1), ({0, 2, 6, 7}, -1), ({1, 4, 6, 7}, 1)]

private theorem homogC_ofList' (L : List (Finset (Fin 8) × ℤ)) (n d : Fin 8 → K) :
    homogC (fun S ↦ ((ofList L S : ℤ) : K)) n d =
      (L.map fun p ↦ (p.2 : K) * ((∏ i ∈ p.1, n i) * ∏ i ∈ p.1ᶜ, d i)).sum := by
  induction L with
  | nil => simp [homogC, ofList]
  | cons p L ih =>
    simp only [homogC, ofList, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    rw [← ih]
    simp only [add_mul, Finset.sum_add_distrib, apply_ite (Int.cast (R := K)),
      Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem homog_e1 (n d : Fin 8 → K) : homog (e1 (K := K)) n d = e1Homog n d := by
  have hres : e1 (K := K) = residual (fun S ↦ ((ofList e1List S : ℤ) : K)) := by
    funext f; rw [residual_ofList]
    simp [e1, e1List, Finset.prod_insert, Finset.mem_insert]; ring
  rw [hres, homog_residual, show (fun S ↦ algebraMap K K ((ofList e1List S : ℤ) : K)) =
      fun S ↦ ((ofList e1List S : ℤ) : K) from rfl, homogC_ofList']
  have hc :
      (({0, 1, 3, 4} : Finset (Fin 8))ᶜ = {2, 5, 6, 7}) ∧
      (({0, 1, 2, 5} : Finset (Fin 8))ᶜ = {3, 4, 6, 7}) ∧
      (({1, 2, 4, 6} : Finset (Fin 8))ᶜ = {0, 3, 5, 7}) ∧
      (({1, 3, 5, 6} : Finset (Fin 8))ᶜ = {0, 2, 4, 7}) ∧
      (({0, 2, 4, 7} : Finset (Fin 8))ᶜ = {1, 3, 5, 6}) ∧
      (({0, 3, 5, 7} : Finset (Fin 8))ᶜ = {1, 2, 4, 6}) ∧
      (({3, 4, 6, 7} : Finset (Fin 8))ᶜ = {0, 1, 2, 5}) ∧
      (({2, 5, 6, 7} : Finset (Fin 8))ᶜ = {0, 1, 3, 4}) := by decide
  simp [e1List, e1Homog, hc, Finset.prod_insert, Finset.mem_insert]
  ring

private theorem homog_e2 (n d : Fin 8 → K) : homog (e2 (K := K)) n d = e2Homog n d := by
  have hres : e2 (K := K) = residual (fun S ↦ ((ofList e2List S : ℤ) : K)) := by
    funext f; rw [residual_ofList]
    simp [e2, e2List, Finset.prod_insert, Finset.mem_insert]; ring
  rw [hres, homog_residual, show (fun S ↦ algebraMap K K ((ofList e2List S : ℤ) : K)) =
      fun S ↦ ((ofList e2List S : ℤ) : K) from rfl, homogC_ofList']
  have hc :
      (({0, 2, 3, 4} : Finset (Fin 8))ᶜ = {1, 5, 6, 7}) ∧
      (({1, 2, 4, 5} : Finset (Fin 8))ᶜ = {0, 3, 6, 7}) ∧
      (({0, 1, 2, 6} : Finset (Fin 8))ᶜ = {3, 4, 5, 7}) ∧
      (({2, 3, 5, 6} : Finset (Fin 8))ᶜ = {0, 1, 4, 7}) ∧
      (({0, 1, 4, 7} : Finset (Fin 8))ᶜ = {2, 3, 5, 6}) ∧
      (({3, 4, 5, 7} : Finset (Fin 8))ᶜ = {0, 1, 2, 6}) ∧
      (({0, 3, 6, 7} : Finset (Fin 8))ᶜ = {1, 2, 4, 5}) ∧
      (({1, 5, 6, 7} : Finset (Fin 8))ᶜ = {0, 2, 3, 4}) := by decide
  simp [e2List, e2Homog, hc, Finset.prod_insert, Finset.mem_insert]
  ring

private theorem homog_e4 (n d : Fin 8 → K) : homog (e4 (K := K)) n d = e4Homog n d := by
  have hres : e4 (K := K) = residual (fun S ↦ ((ofList e4List S : ℤ) : K)) := by
    funext f; rw [residual_ofList]
    simp [e4, e4List, Finset.prod_insert, Finset.mem_insert]; ring
  rw [hres, homog_residual, show (fun S ↦ algebraMap K K ((ofList e4List S : ℤ) : K)) =
      fun S ↦ ((ofList e4List S : ℤ) : K) from rfl, homogC_ofList']
  have hc :
      (({0, 2, 3, 5} : Finset (Fin 8))ᶜ = {1, 4, 6, 7}) ∧
      (({1, 3, 4, 5} : Finset (Fin 8))ᶜ = {0, 2, 6, 7}) ∧
      (({0, 1, 3, 6} : Finset (Fin 8))ᶜ = {2, 4, 5, 7}) ∧
      (({2, 3, 4, 6} : Finset (Fin 8))ᶜ = {0, 1, 5, 7}) ∧
      (({0, 1, 5, 7} : Finset (Fin 8))ᶜ = {2, 3, 4, 6}) ∧
      (({2, 4, 5, 7} : Finset (Fin 8))ᶜ = {0, 1, 3, 6}) ∧
      (({0, 2, 6, 7} : Finset (Fin 8))ᶜ = {1, 3, 4, 5}) ∧
      (({1, 4, 6, 7} : Finset (Fin 8))ᶜ = {0, 2, 3, 5}) := by decide
  simp [e4List, e4Homog, hc, Finset.prod_insert, Finset.mem_insert]
  ring

private theorem homog_sbkpSupportRule (u v w : K) (n d : Fin 8 → K) :
    homog (sbkpSupportRule u v w) n d =
      u * e1Homog n d + v * e2Homog n d + w * e4Homog n d := by
  rw [← homog_e1, ← homog_e2, ← homog_e4]
  simp only [homog, sbkpSupportRule, Algebra.algebraMap_self, RingHom.id_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- Direct 12-term constant term of `sbkpSupportRule u v w` in slot 7. -/
private def sbkpConst (u v w x0 x1 x2 x3 x4 x5 x6 : K) : K :=
  u * (x0 * x1 * x3 * x4 - x0 * x1 * x2 * x5 - x1 * x2 * x4 * x6 + x1 * x3 * x5 * x6) +
  v * (x0 * x2 * x3 * x4 - x1 * x2 * x4 * x5 - x0 * x1 * x2 * x6 + x2 * x3 * x5 * x6) +
  w * (x0 * x2 * x3 * x5 - x1 * x3 * x4 * x5 - x0 * x1 * x3 * x6 + x2 * x3 * x4 * x6)

/-- Direct 12-term slope of `sbkpSupportRule u v w` in slot 7. -/
private def sbkpSlope (u v w x0 x1 x2 x3 x4 x5 x6 : K) : K :=
  u * (x0 * x2 * x4 - x0 * x3 * x5 - x3 * x4 * x6 + x2 * x5 * x6) +
  v * (x0 * x1 * x4 - x3 * x4 * x5 - x0 * x3 * x6 + x1 * x5 * x6) +
  w * (x0 * x1 * x5 - x2 * x4 * x5 - x0 * x2 * x6 + x1 * x4 * x6)

/-- Direct 12-term cleared upper constant term (`n 7 = 0, d 7 = 1, d 0..3 = 1`). -/
private def sbkpUB (u v w x0 x1 x2 x3 n4 n5 n6 d4 d5 d6 : K) : K :=
  u * (x0 * x1 * x3 * n4 * d5 * d6 - x0 * x1 * x2 * n5 * d4 * d6 -
       x1 * x2 * n4 * n6 * d5 + x1 * x3 * n5 * n6 * d4) +
  v * (x0 * x2 * x3 * n4 * d5 * d6 - x1 * x2 * n4 * n5 * d6 -
       x0 * x1 * x2 * n6 * d4 * d5 + x2 * x3 * n5 * n6 * d4) +
  w * (x0 * x2 * x3 * n5 * d4 * d6 - x1 * x3 * n4 * n5 * d6 -
       x0 * x1 * x3 * n6 * d4 * d5 + x2 * x3 * n4 * n6 * d5)

/-- Direct 12-term cleared upper slope (`n 7 = 1, d 7 = 0, d 0..3 = 1`). -/
private def sbkpUA (u v w x0 x1 x2 x3 n4 n5 n6 d4 d5 d6 : K) : K :=
  u * (x0 * x2 * n4 * d5 * d6 - x0 * x3 * n5 * d4 * d6 -
       x3 * n4 * n6 * d5 + x2 * n5 * n6 * d4) +
  v * (x0 * x1 * n4 * d5 * d6 - x3 * n4 * n5 * d6 -
       x0 * x3 * n6 * d4 * d5 + x1 * n5 * n6 * d4) +
  w * (x0 * x1 * n5 * d4 * d6 - x2 * n4 * n5 * d6 -
       x0 * x2 * n6 * d4 * d5 + x1 * n4 * n6 * d5)

/-- Fast scalar evaluator for `lowerBS` of `sbkpSupportSystem u v w` at `z`. -/
private def sLB (u v w : Fin 4 → K) (z : Fin 11 → K) : Fin 4 → K
  | 0 => sbkpConst (u 0) (v 0) (w 0) (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)
  | 1 => sbkpConst (u 1) (v 1) (w 1) (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)
  | 2 => sbkpConst (u 2) (v 2) (w 2) (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)
  | 3 => sbkpConst (u 3) (v 3) (w 3) (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)

/-- Fast scalar evaluator for `lowerAS` of `sbkpSupportSystem u v w` at `z`. -/
private def sLA (u v w : Fin 4 → K) (z : Fin 11 → K) : Fin 4 → K
  | 0 => sbkpSlope (u 0) (v 0) (w 0) (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)
  | 1 => sbkpSlope (u 1) (v 1) (w 1) (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)
  | 2 => sbkpSlope (u 2) (v 2) (w 2) (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)
  | 3 => sbkpSlope (u 3) (v 3) (w 3) (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)

/-- Fast scalar evaluator for `upperBS` of `sbkpSupportSystem u v w` at `z`. -/
private def sUB (u v w : Fin 4 → K) (z : Fin 11 → K) : Fin 4 → K
  | 0 => sbkpUB (u 3) (v 3) (w 3) (z 1) (z 5) (z 6) (z 7)
      (-sLB u v w z 0) (-sLB u v w z 1) (-sLB u v w z 2)
      (sLA u v w z 0) (sLA u v w z 1) (sLA u v w z 2)
  | 1 => sbkpUB (u 2) (v 2) (w 2) (z 2) (z 5) (z 8) (z 9)
      (-sLB u v w z 0) (-sLB u v w z 1) (-sLB u v w z 3)
      (sLA u v w z 0) (sLA u v w z 1) (sLA u v w z 3)
  | 2 => sbkpUB (u 1) (v 1) (w 1) (z 3) (z 6) (z 8) (z 10)
      (-sLB u v w z 0) (-sLB u v w z 2) (-sLB u v w z 3)
      (sLA u v w z 0) (sLA u v w z 2) (sLA u v w z 3)
  | 3 => sbkpUB (u 0) (v 0) (w 0) (z 4) (z 7) (z 9) (z 10)
      (-sLB u v w z 1) (-sLB u v w z 2) (-sLB u v w z 3)
      (sLA u v w z 1) (sLA u v w z 2) (sLA u v w z 3)

/-- Fast scalar evaluator for `upperAS` of `sbkpSupportSystem u v w` at `z`. -/
private def sUA (u v w : Fin 4 → K) (z : Fin 11 → K) : Fin 4 → K
  | 0 => sbkpUA (u 3) (v 3) (w 3) (z 1) (z 5) (z 6) (z 7)
      (-sLB u v w z 0) (-sLB u v w z 1) (-sLB u v w z 2)
      (sLA u v w z 0) (sLA u v w z 1) (sLA u v w z 2)
  | 1 => sbkpUA (u 2) (v 2) (w 2) (z 2) (z 5) (z 8) (z 9)
      (-sLB u v w z 0) (-sLB u v w z 1) (-sLB u v w z 3)
      (sLA u v w z 0) (sLA u v w z 1) (sLA u v w z 3)
  | 2 => sbkpUA (u 1) (v 1) (w 1) (z 3) (z 6) (z 8) (z 10)
      (-sLB u v w z 0) (-sLB u v w z 2) (-sLB u v w z 3)
      (sLA u v w z 0) (sLA u v w z 2) (sLA u v w z 3)
  | 3 => sbkpUA (u 0) (v 0) (w 0) (z 4) (z 7) (z 9) (z 10)
      (-sLB u v w z 1) (-sLB u v w z 2) (-sLB u v w z 3)
      (sLA u v w z 1) (sLA u v w z 2) (sLA u v w z 3)

/-- Explicit algebraic formula for `eval z (crossPolyS (sbkpSupportSystem u v w) i j)`. -/
private theorem eval_crossPolyS_sbkpSupport (u v w : Fin 4 → K) (z : Fin 11 → K) (i j : Fin 4) :
    eval z (crossPolyS (sbkpSupportSystem u v w) i j) =
      sUB u v w z i * sUA u v w z j - sUB u v w z j * sUA u v w z i := by
  have hS := multiAffine_sbkpSupportSystem u v w
  have hLB : ∀ ℓ : Fin 4, eval z (lowerBS (sbkpSupportSystem u v w) ℓ) = sLB u v w z ℓ := by
    intro ℓ; rw [eval_lowerBS hS]
    match ℓ with
    | 0 => simp [sbkpSupportSystem, sbkpSupportRule, sLB, sbkpConst, e1, e2, e4,
        initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, update]
    | 1 => simp [sbkpSupportSystem, sbkpSupportRule, sLB, sbkpConst, e1, e2, e4,
        initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, update]
    | 2 => simp [sbkpSupportSystem, sbkpSupportRule, sLB, sbkpConst, e1, e2, e4,
        initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, update]
    | 3 => simp [sbkpSupportSystem, sbkpSupportRule, sLB, sbkpConst, e1, e2, e4,
        initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, update]
  have hLA : ∀ ℓ : Fin 4, eval z (lowerAS (sbkpSupportSystem u v w) ℓ) = sLA u v w z ℓ := by
    intro ℓ; rw [eval_lowerAS hS]
    match ℓ with
    | 0 => simp [sbkpSupportSystem, sbkpSupportRule, sLA, sbkpSlope, slope, e1, e2, e4,
        initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, update]; ring
    | 1 => simp [sbkpSupportSystem, sbkpSupportRule, sLA, sbkpSlope, slope, e1, e2, e4,
        initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, update]; ring
    | 2 => simp [sbkpSupportSystem, sbkpSupportRule, sLA, sbkpSlope, slope, e1, e2, e4,
        initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, update]; ring
    | 3 => simp [sbkpSupportSystem, sbkpSupportRule, sLA, sbkpSlope, slope, e1, e2, e4,
        initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, update]; ring
  have hUB : ∀ k : Fin 4, eval z (upperBS (sbkpSupportSystem u v w) k) = sUB u v w z k := by
    intro k
    rw [upperBS, eval_homog,
      show (sbkpSupportSystem u v w).upper k =
        sbkpSupportRule (u (oppFace k)) (v (oppFace k)) (w (oppFace k)) from rfl,
      homog_sbkpSupportRule]
    match k with
    | 0 => simp [sUB, sbkpUB, oppFace, e1Homog, e2Homog, e4Homog, upperNS, upperDS, hLB, hLA]
    | 1 => simp [sUB, sbkpUB, oppFace, e1Homog, e2Homog, e4Homog, upperNS, upperDS, hLB, hLA]
    | 2 => simp [sUB, sbkpUB, oppFace, e1Homog, e2Homog, e4Homog, upperNS, upperDS, hLB, hLA]
    | 3 => simp [sUB, sbkpUB, oppFace, e1Homog, e2Homog, e4Homog, upperNS, upperDS, hLB, hLA]
  have hUA : ∀ k : Fin 4, eval z (upperAS (sbkpSupportSystem u v w) k) = sUA u v w z k := by
    intro k
    rw [upperAS, eval_homog,
      show (sbkpSupportSystem u v w).upper k =
        sbkpSupportRule (u (oppFace k)) (v (oppFace k)) (w (oppFace k)) from rfl,
      homog_sbkpSupportRule]
    match k with
    | 0 => simp [sUA, sbkpUA, oppFace, e1Homog, e2Homog, e4Homog, upperNS, upperDS, hLB, hLA]
    | 1 => simp [sUA, sbkpUA, oppFace, e1Homog, e2Homog, e4Homog, upperNS, upperDS, hLB, hLA]
    | 2 => simp [sUA, sbkpUA, oppFace, e1Homog, e2Homog, e4Homog, upperNS, upperDS, hLB, hLA]
    | 3 => simp [sUA, sbkpUA, oppFace, e1Homog, e2Homog, e4Homog, upperNS, upperDS, hLB, hLA]
  rw [crossPolyS, map_sub, map_mul, map_mul, hUB i, hUA j, hUB j, hUA i]

/-- Infinite-field root-avoidance lemma: if `C * t^k * (a₁ t + b₁) * (a₂ t + b₂) * (a₃ t + b₃)^2 = 0`
for all `t : K` and none of the three linear forms is identically zero, then `C = 0`. -/
private theorem eq_zero_of_forall_t_poly [Infinite K] {C : K} (a₁ b₁ a₂ b₂ a₃ b₃ : K) (k : ℕ)
    (h1 : a₁ ≠ 0 ∨ b₁ ≠ 0) (h2 : a₂ ≠ 0 ∨ b₂ ≠ 0) (h3 : a₃ ≠ 0 ∨ b₃ ≠ 0)
    (ht : ∀ t : K, C * (t ^ k * (a₁ * t + b₁) * (a₂ * t + b₂) * (a₃ * t + b₃) ^ 2) = 0) :
    C = 0 := by
  classical
  let S : Finset K := {0, -b₁ / a₁, -b₂ / a₂, -b₃ / a₃}
  obtain ⟨t, htS⟩ := Infinite.exists_notMem_finset S
  have ht0 : t ≠ 0 := fun h ↦ htS (by simp [S, h])
  have hlin : ∀ {a b : K}, (a ≠ 0 ∨ b ≠ 0) → t ≠ -b / a → a * t + b ≠ 0 := by
    intro a b hab hne heq
    rcases hab with ha | hb
    · apply hne
      have : a * t = -b := by linear_combination heq
      rw [eq_div_iff ha, mul_comm, this]
    · by_cases ha : a = 0
      · rw [ha, zero_mul, zero_add] at heq; exact hb heq
      · apply hne
        have : a * t = -b := by linear_combination heq
        rw [eq_div_iff ha, mul_comm, this]
  have hf1 : a₁ * t + b₁ ≠ 0 := hlin h1 (fun h ↦ htS (by simp [S, h]))
  have hf2 : a₂ * t + b₂ ≠ 0 := hlin h2 (fun h ↦ htS (by simp [S, h]))
  have hf3 : a₃ * t + b₃ ≠ 0 := hlin h3 (fun h ↦ htS (by simp [S, h]))
  have hprod : t ^ k * (a₁ * t + b₁) * (a₂ * t + b₂) * (a₃ * t + b₃) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero k ht0) hf1) hf2) (pow_ne_zero 2 hf3)
  exact (mul_eq_zero.mp (ht t)).resolve_right hprod

end CertificateEval

/-! ## Headline Theorem 2: Unconditional 4-Face Rigidity on the `sBKP`-Support Space -/

section FourFaceRigidity

variable {K : Type*} [Field K]

/-- **Core 6 binomial equations** forced by `GenericAgreeS (sbkpSupportSystem u v w)` over any
infinite field (full `sBKP` support on each face). -/
private theorem sbkpSupport_six_binomials [Infinite K] {u v w : Fin 4 → K}
    (hsupp : ∀ f, u f ≠ 0 ∧ v f ≠ 0 ∧ w f ≠ 0)
    (hGA : GenericAgreeS (sbkpSupportSystem u v w)) :
    u 0 * v 1 - v 0 * u 1 = 0 ∧
    v 2 * w 3 - w 2 * v 3 = 0 ∧
    v 0 * v 3 - w 0 * u 3 = 0 ∧
    u 0 * v 2 + w 0 * u 2 = 0 ∧
    v 1 * w 3 + w 1 * u 3 = 0 ∧
    u 1 * w 2 - w 1 * u 2 = 0 := by
  have hcross : ∀ (i j : Fin 4) (z : Fin 11 → K),
      sUB u v w z i * sUA u v w z j - sUB u v w z j * sUA u v w z i = 0 := by
    intro i j z
    rw [← eval_crossPolyS_sbkpSupport,
        crossPolyS_eq_zero_of_genericAgreeS (multiAffine_sbkpSupportSystem u v w) hGA i j,
        map_zero]
  have hu0 := (hsupp 0).1; have hv0 := (hsupp 0).2.1; have hw0 := (hsupp 0).2.2
  have hu1 := (hsupp 1).1; have hv1 := (hsupp 1).2.1; have hw1 := (hsupp 1).2.2
  have hu2 := (hsupp 2).1; have hv2 := (hsupp 2).2.1; have hw2 := (hsupp 2).2.2
  have hu3 := (hsupp 3).1; have hv3 := (hsupp 3).2.1; have hw3 := (hsupp 3).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Probe z1(t): C_12 -> u0*u1*(u0*v1 - v0*u1) * t^9 * (w2*t + v2) * (v2*t + w2) * (w3*t + v3)^2 = 0
    have h0 : u 0 * u 1 * (u 0 * v 1 - v 0 * u 1) = 0 := by
      refine eq_zero_of_forall_t_poly (w 2) (v 2) (v 2) (w 2) (w 3) (v 3) 9
        (Or.inl hw2) (Or.inl hv2) (Or.inl hw3) fun t ↦ ?_
      have hz := hcross 1 2 ![0, 1, 0, t, 1, 0, 1, t, t, 1, 0]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      linear_combination hz
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hu0 hu1)
  · -- Probe z2(t): C_03 -> -v2*v3*(v2*w3 - w2*v3) * t^7 * (v0*t + u0) * (u0*t + v0) * (v1*t + u1)^2 = 0
    have h0 : v 2 * v 3 * (v 2 * w 3 - w 2 * v 3) = 0 := by
      refine eq_zero_of_forall_t_poly (v 0) (u 0) (u 0) (v 0) (v 1) (u 1) 7
        (Or.inl hv0) (Or.inl hu0) (Or.inl hv1) fun t ↦ ?_
      have hz := hcross 0 3 ![0, t, 1, 1, 0, 0, 1, t, 1, 1, 0]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      linear_combination -hz
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hv2 hv3)
  · -- Probe z3(t): C_01 -> v3*w0*(v0*v3 - w0*u3) * t^8 * (-w2*t + u2) * (u2*t - w2) * (u1*t - w1)^2 = 0
    have h0 : v 3 * w 0 * (v 0 * v 3 - w 0 * u 3) = 0 := by
      refine eq_zero_of_forall_t_poly (-w 2) (u 2) (u 2) (-w 2) (u 1) (-w 1) 8
        (Or.inl (neg_ne_zero.mpr hw2)) (Or.inl hu2) (Or.inl hu1) fun t ↦ ?_
      have hz := hcross 0 1 ![0, 1, 0, 1, t, 1, t, 0, 0, t, 1]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      linear_combination hz
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hv3 hw0)
  · -- Probe z4(t): C_12 -> -u0*u2*(u0*v2 + w0*u2) * t^6 * (w1*t + v1) * (v1*t + w1) * (u3*t - w3)^2 = 0
    have h0 : u 0 * u 2 * (u 0 * v 2 + w 0 * u 2) = 0 := by
      refine eq_zero_of_forall_t_poly (w 1) (v 1) (v 1) (w 1) (u 3) (-w 3) 6
        (Or.inl hw1) (Or.inl hv1) (Or.inl hu3) fun t ↦ ?_
      have hz := hcross 1 2 ![0, 1, 1, 0, t, 1, 0, t, 1, 0, t]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      linear_combination -hz
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hu0 hu2)
  · -- Probe z5(t): C_01 -> w1*w3*(v1*w3 + w1*u3) * t^6 * (v2*t + u2) * (u2*t + v2) * (u0*t - w0)^2 = 0
    have h0 : w 1 * w 3 * (v 1 * w 3 + w 1 * u 3) = 0 := by
      refine eq_zero_of_forall_t_poly (v 2) (u 2) (u 2) (v 2) (u 0) (-w 0) 6
        (Or.inl hv2) (Or.inl hu2) (Or.inl hu0) fun t ↦ ?_
      have hz := hcross 0 1 ![0, 1, 0, t, 1, 1, 0, 1, t, 0, t]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      linear_combination hz
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hw1 hw3)
  · -- Probe z6(t): C_13 -> u1*u2*(u1*w2 - w1*u2) * t^6 * (w0*t + v0) * (v0*t + w0) * (u3*t + v3)^2 = 0
    have h0 : u 1 * u 2 * (u 1 * w 2 - w 1 * u 2) = 0 := by
      refine eq_zero_of_forall_t_poly (w 0) (v 0) (v 0) (w 0) (u 3) (v 3) 6
        (Or.inl hw0) (Or.inl hv0) (Or.inl hu3) fun t ↦ ?_
      have hz := hcross 1 3 ![0, 1, 1, t, 0, 1, t, 0, 0, 1, t]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      linear_combination hz
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hu1 hu2)

/-- On the 3-parameter residual family `(1,a,b), (1,a,c), (1,-b,c), (a,b,-c)` (with `a,b,c ≠ 0`),
`GenericAgreeS` over any infinite field with `2 ≠ 0` forces `a² = 1 ∧ b² = 1 ∧ c² = 1`. -/
private theorem sbkpSupport_residual_sq_eq_one [Infinite K] (h2 : (2 : K) ≠ 0)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hGA : GenericAgreeS (sbkpSupportSystem ![1, 1, 1, a] ![a, a, -b, b] ![b, c, c, -c])) :
    a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ c ^ 2 = 1 := by
  have hcross : ∀ (i j : Fin 4) (z : Fin 11 → K),
      sUB ![1, 1, 1, a] ![a, a, -b, b] ![b, c, c, -c] z i *
        sUA ![1, 1, 1, a] ![a, a, -b, b] ![b, c, c, -c] z j -
      sUB ![1, 1, 1, a] ![a, a, -b, b] ![b, c, c, -c] z j *
        sUA ![1, 1, 1, a] ![a, a, -b, b] ![b, c, c, -c] z i = 0 := by
    intro i j z
    rw [← eval_crossPolyS_sbkpSupport,
        crossPolyS_eq_zero_of_genericAgreeS (multiAffine_sbkpSupportSystem _ _ _) hGA i j,
        map_zero]
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h2 h4
  have sq_of_pm : ∀ x : K, (x - 1 = 0 ∨ x + 1 = 0) → x ^ 2 = 1 := by
    rintro x (hx | hx)
    · linear_combination (x + 1) * hx
    · linear_combination (x - 1) * hx
  -- The 6 `{0, 1}^11` probes P1..P6:
  have hP1 : (b - 1) * (a + b) * (a + b * c) * (a + 1) ^ 4 = 0 := by
    have hz := hcross 0 2 ![1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0]
    simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
    exact (mul_eq_zero.mp (show (4 : K) * ((b - 1) * (a + b) * (a + b * c) * (a + 1) ^ 4) = 0 by
      linear_combination -hz)).resolve_left h4
  have hP2 : (c - 1) * (a + c) * (a + b * c) * (a + 1) ^ 4 = 0 := by
    have hz := hcross 0 3 ![1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0]
    simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
    exact (mul_eq_zero.mp (show (4 : K) * ((c - 1) * (a + c) * (a + b * c) * (a + 1) ^ 4) = 0 by
      linear_combination -hz)).resolve_left h4
  have hP3 : (b - 1) * (b - c) * (a * b + c) * (c - 1) ^ 4 = 0 := by
    have hz := hcross 0 2 ![1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1]
    simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
    exact (mul_eq_zero.mp (show (4 : K) * ((b - 1) * (b - c) * (a * b + c) * (c - 1) ^ 4) = 0 by
      linear_combination hz)).resolve_left h4
  have hP4 : (c - 1) * (b - 1) * (a + b * c) * (b - c) ^ 4 = 0 := by
    have hz := hcross 0 2 ![1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1]
    simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
    exact (mul_eq_zero.mp (show (4 : K) * ((c - 1) * (b - 1) * (a + b * c) * (b - c) ^ 4) = 0 by
      linear_combination -hz)).resolve_left h4
  have hP5 : (a + 1) * (a + b) * (a * c + b) * (b - 1) ^ 4 = 0 := by
    have hz := hcross 0 1 ![1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0]
    simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
    exact (mul_eq_zero.mp (show (4 : K) * ((a + 1) * (a + b) * (a * c + b) * (b - 1) ^ 4) = 0 by
      linear_combination hz)).resolve_left h4
  have hP6 : (b - 1) * (a + 1) * (a * b + c) * (a + b) ^ 4 = 0 := by
    have hz := hcross 0 1 ![1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0]
    simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
    exact (mul_eq_zero.mp (show (4 : K) * ((b - 1) * (a + 1) * (a * b + c) * (a + b) ^ 4) = 0 by
      linear_combination -hz)).resolve_left h4
  -- Case split using the 7 `{0, 1, -1}^11` curve probes c1..c7:
  by_cases ha1 : a + 1 = 0
  · have ha_eq : a = -1 := by linear_combination ha1
    subst ha_eq
    have hsqa : (-1 : K) ^ 2 = 1 := by ring
    simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0)] at hP3
    rcases hP3 with (((hb1 | hbc) | hcb) | hc1)
    · -- Curve c2: a = -1, b = 1
      have hb_eq : b = 1 := by linear_combination hb1
      subst hb_eq
      have hz := hcross 0 1 ![-1, 0, 1, -1, -1, 1, 0, 1, 0, 0, -1]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      have hfac : (2 : K) * ((c - 1) ^ 3 * (c + 1) ^ 3) = 0 := by linear_combination hz
      have hpm := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2)
      refine ⟨hsqa, by ring, sq_of_pm c ?_⟩
      exact hpm.imp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
    · -- Curve c1: a = -1, b = c
      have hbc_eq : b = c := by linear_combination hbc
      subst hbc_eq
      have hz := hcross 1 3 ![1, -1, 0, -1, -1, -1, 0, -1, 1, 0, 0]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      have hfac : (2 : K) * b * ((b - 1) ^ 3 * (b + 1) ^ 3) = 0 := by linear_combination -hz
      have hpm := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 hb))
      have hsqb := sq_of_pm b
        (hpm.imp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp)
      exact ⟨hsqa, hsqb, hsqb⟩
    · -- Curve c1 again: -1 * b + c = 0 => b = c
      have hbc_eq : b = c := by linear_combination -hcb
      subst hbc_eq
      have hz := hcross 1 3 ![1, -1, 0, -1, -1, -1, 0, -1, 1, 0, 0]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      have hfac : (2 : K) * b * ((b - 1) ^ 3 * (b + 1) ^ 3) = 0 := by linear_combination -hz
      have hpm := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 hb))
      have hsqb := sq_of_pm b
        (hpm.imp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp)
      exact ⟨hsqa, hsqb, hsqb⟩
    · -- Curve c3: a = -1, c = 1
      have hc_eq : c = 1 := by linear_combination hc1
      subst hc_eq
      have hz := hcross 1 3 ![-1, -1, 0, -1, 1, 0, 1, 0, 1, 1, 0]
      simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
      have hfac : (2 : K) * ((b - 1) ^ 3 * (b + 1) ^ 3) = 0 := by linear_combination hz
      have hpm := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2)
      refine ⟨hsqa, sq_of_pm b ?_, by ring⟩
      exact hpm.imp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
  · by_cases hb1 : b - 1 = 0
    · -- Case 2: b = 1, a ≠ -1
      have hb_eq : b = 1 := by linear_combination hb1
      subst hb_eq
      simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0), ha1, or_false] at hP2
      rcases hP2 with ((hc1 | hac) | hac')
      · -- Curve c4: b = 1, c = 1
        have hc_eq : c = 1 := by linear_combination hc1
        subst hc_eq
        have hz := hcross 0 2 ![1, 0, 1, -1, 1, -1, -1, 0, 0, -1, 0]
        simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
        have hfac : (2 : K) * ((a - 1) ^ 3 * (a + 1) ^ 3) = 0 := by linear_combination -hz
        have hpm := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2)
        refine ⟨sq_of_pm a ?_, by ring, by ring⟩
        exact hpm.imp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
      · -- Curve c6: b = 1, a = -c
        have ha_eq : a = -c := by linear_combination hac
        subst ha_eq
        have hz := hcross 2 3 ![-1, -1, 1, 0, -1, 1, 1, 0, 0, 0, 1]
        simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
        have hfac : (2 : K) * c * ((c - 1) ^ 3 * (c + 1) ^ 3) = 0 := by linear_combination -hz
        have hpm := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 hc))
        have hsqc := sq_of_pm c
          (hpm.imp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp)
        exact ⟨by linear_combination hsqc, by ring, hsqc⟩
      · -- Curve c6 again: a + 1 * c = 0 => a = -c
        have ha_eq : a = -c := by linear_combination hac'
        subst ha_eq
        have hz := hcross 2 3 ![-1, -1, 1, 0, -1, 1, 1, 0, 0, 0, 1]
        simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
        have hfac : (2 : K) * c * ((c - 1) ^ 3 * (c + 1) ^ 3) = 0 := by linear_combination -hz
        have hpm := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 hc))
        have hsqc := sq_of_pm c
          (hpm.imp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp)
        exact ⟨by linear_combination hsqc, by ring, hsqc⟩
    · by_cases hc1 : c - 1 = 0
      · -- Case 3: c = 1, a ≠ -1, b ≠ 1 -> P1 forces a = -b (Curve c7)
        have hc_eq : c = 1 := by linear_combination hc1
        subst hc_eq
        simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0), ha1, hb1, false_or, or_false] at hP1
        have ha_eq : a = -b := by
          rcases hP1 with h | h <;> linear_combination h
        subst ha_eq
        have hz := hcross 1 3 ![1, 1, -1, 1, 0, 0, 1, -1, 0, -1, 0]
        simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
        have hfac : (2 : K) * b * ((b - 1) ^ 3 * (b + 1) ^ 3) = 0 := by linear_combination -hz
        have hpm := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 hb))
        have hsqb := sq_of_pm b
          (hpm.imp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp)
        exact ⟨by linear_combination hsqb, hsqb, by ring⟩
      · -- Case 4: a ≠ -1, b ≠ 1, c ≠ 1
        by_cases hbc : b - c = 0
        · -- Subcase 4a: b = c -> P6 forces a = -b (Curve c5)
          have hbc_eq : b = c := by linear_combination hbc
          subst hbc_eq
          have hba1 : a * b + b ≠ 0 := by
            intro h
            have : b * (a + 1) = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).elim hb ha1
          simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0), ha1, hb1, hba1,
            false_or, or_false] at hP6
          have ha_eq : a = -b := by linear_combination hP6
          subst ha_eq
          have hz := hcross 0 2 ![-1, -1, -1, 0, -1, 1, -1, 0, 1, 0, 0]
          simp only [sUB, sUA, sLB, sLA, sbkpUB, sbkpUA, sbkpConst, sbkpSlope,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hz
          have hfac : (8 : K) * b ^ 2 * ((b + 1) ^ 2 * (b - 1) ^ 4) = 0 := by linear_combination hz
          have hpm := mul_eq_zero.mp
            ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h8 (pow_ne_zero 2 hb)))
          have hsqb := sq_of_pm b (hpm.symm.imp
            (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp)
          exact ⟨by linear_combination hsqb, hsqb, hsqb⟩
        · -- Subcase 4b: b ≠ c -> P4 gives a = -b*c, P3 gives b = -1, P5 gives c^2 = 1!
          simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0), hc1, hb1, hbc,
            false_or, or_false] at hP4 hP3
          have habc : a = -b * c := by linear_combination hP4
          have hb2 : c * (1 - b ^ 2) = 0 := by linear_combination hP3 - b * hP4
          have hsqb : b ^ 2 = 1 := by
            have := (mul_eq_zero.mp hb2).resolve_left hc
            linear_combination -this
          have hb_neg : b = -1 := by
            have : (b - 1) * (b + 1) = 0 := by linear_combination hsqb
            have := (mul_eq_zero.mp this).resolve_left hb1
            linear_combination this
          have hac_eq : a = c := by rw [habc, hb_neg]; ring
          rw [hac_eq, hb_neg] at hP5
          have hm2 : (-1 - 1 : K) ≠ 0 := by
            have : (-1 - 1 : K) = -2 := by ring
            rw [this]; exact neg_ne_zero.mpr h2
          have hfac : (c + 1) * (c - 1) * (c ^ 2 - 1) = 0 := by
            have h1 := (mul_eq_zero.mp hP5).resolve_right (pow_ne_zero 4 hm2)
            linear_combination h1
          have hsqc : c ^ 2 = 1 := by
            rcases mul_eq_zero.mp hfac with h1 | h2'
            · exact sq_of_pm c (mul_eq_zero.mp h1).symm
            · linear_combination h2'
          exact ⟨by rw [hac_eq]; exact hsqc, hsqb, hsqc⟩

/-- **HEADLINE THEOREM 2 (4-Face Nonlinear Rigidity without `SL₂`!)**:
Over ANY infinite field `K` with `(2 : K) ≠ 0`, if `u, v, w : Fin 4 → K` have full `sBKP` support
on every face (`∀ f, u f ≠ 0 ∧ v f ≠ 0 ∧ w f ≠ 0`) and `GenericAgreeS (sbkpSupportSystem u v w)`,
then there exist three signs `s₁, s₂, s₃ ∈ {±1}` (`s_k ^ 2 = 1`) such that every face is the
directional sign-gauge twist of `sBKP` by `m = ![1, s₁, s₂, s₃]`. -/
theorem sbkpSupport_4face_signGauge [Infinite K] (h2 : (2 : K) ≠ 0) {u v w : Fin 4 → K}
    (hsupp : ∀ f, u f ≠ 0 ∧ v f ≠ 0 ∧ w f ≠ 0)
    (hGA : GenericAgreeS (sbkpSupportSystem u v w)) :
    ∃ s₁ s₂ s₃ : K, s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ s₃ ^ 2 = 1 ∧
      (v 0 = -s₁ * u 0 ∧ w 0 = s₂ * u 0) ∧
      (v 1 = -s₁ * u 1 ∧ w 1 = s₃ * u 1) ∧
      (v 2 = -s₂ * u 2 ∧ w 2 = s₃ * u 2) ∧
      (v 3 = -s₁ * s₂ * u 3 ∧ w 3 = s₁ * s₃ * u 3) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := sbkpSupport_six_binomials hsupp hGA
  have hu0 := (hsupp 0).1; have hv0 := (hsupp 0).2.1; have hw0 := (hsupp 0).2.2
  have hu1 := (hsupp 1).1; have hv1 := (hsupp 1).2.1; have hw1 := (hsupp 1).2.2
  have hu2 := (hsupp 2).1; have hv2 := (hsupp 2).2.1; have hw2 := (hsupp 2).2.2
  have hu3 := (hsupp 3).1; have hv3 := (hsupp 3).2.1; have hw3 := (hsupp 3).2.2
  set a := v 0 / u 0
  set b := w 0 / u 0
  set c := w 1 / u 1
  have ha : a ≠ 0 := div_ne_zero hv0 hu0
  have hb : b ≠ 0 := div_ne_zero hw0 hu0
  have hc : c ≠ 0 := div_ne_zero hw1 hu1
  have hv0_eq : v 0 = a * u 0 := by simp [a, div_mul_cancel₀ _ hu0]
  have hw0_eq : w 0 = b * u 0 := by simp [b, div_mul_cancel₀ _ hu0]
  have hv1_eq : v 1 = a * u 1 := by
    have : u 0 * v 1 = v 0 * u 1 := by linear_combination hb1
    rw [hv0_eq] at this
    exact mul_left_cancel₀ hu0 (by linear_combination this)
  have hw1_eq : w 1 = c * u 1 := by simp [c, div_mul_cancel₀ _ hu1]
  have hv2_eq : v 2 = -b * u 2 := by
    have : u 0 * v 2 = -w 0 * u 2 := by linear_combination hb4
    rw [hw0_eq] at this
    exact mul_left_cancel₀ hu0 (by linear_combination this)
  have hw2_eq : w 2 = c * u 2 := by
    have : u 1 * w 2 = w 1 * u 2 := by linear_combination hb6
    rw [hw1_eq] at this
    exact mul_left_cancel₀ hu1 (by linear_combination this)
  have hv3_eq : a * v 3 = b * u 3 := by
    have : v 0 * v 3 = w 0 * u 3 := by linear_combination hb3
    rw [hv0_eq, hw0_eq] at this
    exact mul_left_cancel₀ hu0 (by linear_combination this)
  have hw3_eq : a * w 3 = -c * u 3 := by
    have : v 1 * w 3 = -w 1 * u 3 := by linear_combination hb5
    rw [hv1_eq, hw1_eq] at this
    exact mul_left_cancel₀ hu1 (by linear_combination this)
  let cL : Fin 4 → K := ![u 0, u 1, u 2, u 3 / a]
  let cU : Fin 4 → K := fun i ↦ cL (oppFace i)
  have hcL : ∀ ℓ : Fin 4, cL ℓ ≠ 0 := by
    intro ℓ; fin_cases ℓ
    · exact hu0
    · exact hu1
    · exact hu2
    · exact div_ne_zero hu3 ha
  have hcU : ∀ i : Fin 4, cU i ≠ 0 := fun i ↦ hcL (oppFace i)
  have hsys : sbkpSupportSystem u v w =
      ⟨fun ℓ f ↦ cL ℓ * (sbkpSupportSystem ![1, 1, 1, a] ![a, a, -b, b] ![b, c, c, -c]).lower ℓ f,
       fun i f ↦ cU i * (sbkpSupportSystem ![1, 1, 1, a] ![a, a, -b, b] ![b, c, c, -c]).upper i f⟩ := by
    have hface : ∀ (ℓ : Fin 4) (f : Fin 8 → K),
        sbkpSupportRule (u ℓ) (v ℓ) (w ℓ) f =
          cL ℓ * sbkpSupportRule ((![1, 1, 1, a] : Fin 4 → K) ℓ)
            ((![a, a, -b, b] : Fin 4 → K) ℓ) ((![b, c, c, -c] : Fin 4 → K) ℓ) f := by
      intro ℓ f
      match ℓ with
      | 0 =>
        simp only [cL, sbkpSupportRule, Matrix.cons_val_zero]
        rw [hv0_eq, hw0_eq]; ring
      | 1 =>
        simp only [cL, sbkpSupportRule, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hv1_eq, hw1_eq]; ring
      | 2 =>
        simp only [cL, sbkpSupportRule, Matrix.cons_val]
        rw [hv2_eq, hw2_eq]; ring
      | 3 =>
        simp only [cL, sbkpSupportRule, Matrix.cons_val]
        have h1 : u 3 / a * a = u 3 := div_mul_cancel₀ _ ha
        have h2' : u 3 / a * b = v 3 := by
          apply mul_left_cancel₀ ha
          calc a * (u 3 / a * b) = b * u 3 := by field_simp
            _ = a * v 3 := hv3_eq.symm
        have h3' : u 3 / a * (-c) = w 3 := by
          apply mul_left_cancel₀ ha
          calc a * (u 3 / a * (-c)) = -c * u 3 := by field_simp
            _ = a * w 3 := hw3_eq.symm
        calc u 3 * e1 f + v 3 * e2 f + w 3 * e4 f
            = (u 3 / a * a) * e1 f + (u 3 / a * b) * e2 f + (u 3 / a * (-c)) * e4 f := by
              rw [h1, h2', h3']
          _ = u 3 / a * (a * e1 f + b * e2 f + -c * e4 f) := by ring
    unfold sbkpSupportSystem
    congr 1
    · funext ℓ f; exact hface ℓ f
    · funext i f; exact hface (oppFace i) f
  rw [hsys, faceSystem_scale_genericAgreeS hcL hcU] at hGA
  obtain ⟨hsqa, hsqb, hsqc⟩ := sbkpSupport_residual_sq_eq_one h2 ha hb hc hGA
  refine ⟨-a, b, c, by linear_combination hsqa, hsqb, hsqc, ?_, ?_, ?_, ?_⟩
  · exact ⟨by linear_combination hv0_eq, hw0_eq⟩
  · exact ⟨by linear_combination hv1_eq, hw1_eq⟩
  · exact ⟨hv2_eq, hw2_eq⟩
  · constructor
    · apply mul_left_cancel₀ ha
      linear_combination hv3_eq - b * u 3 * hsqa
    · apply mul_left_cancel₀ ha
      linear_combination hw3_eq + c * u 3 * hsqa

/-- Directional sign-gauge `FaceSystem.dirGauge schwarzianBKP ![1, s₁, s₂, s₃]` agrees with
`sbkpSupportSystem` up to explicit nonzero face scalars whenever `s₁² = s₂² = s₃² = 1`. -/
private theorem sbkpSupportSystem_eq_scale_dirGauge {u v w : Fin 4 → K}
    {s₁ s₂ s₃ : K} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (h0 : v 0 = -s₁ * u 0 ∧ w 0 = s₂ * u 0)
    (h1 : v 1 = -s₁ * u 1 ∧ w 1 = s₃ * u 1)
    (h2 : v 2 = -s₂ * u 2 ∧ w 2 = s₃ * u 2)
    (h3 : v 3 = -s₁ * s₂ * u 3 ∧ w 3 = s₁ * s₃ * u 3) :
    let m : Fin 4 → K := ![1, s₁, s₂, s₃]
    let cL : Fin 4 → K := ![u 0 * s₁ * s₂, u 1 * s₁ * s₃, u 2 * s₂ * s₃, u 3 * s₂ * s₃]
    let cU : Fin 4 → K := ![u 3 * s₂ * s₃, u 2 * s₂ * s₃, u 1 * s₁ * s₃, u 0 * s₁ * s₂]
    sbkpSupportSystem u v w =
      ⟨fun ℓ f ↦ cL ℓ * (FaceSystem.dirGauge schwarzianBKP m).lower ℓ f,
       fun i f ↦ cU i * (FaceSystem.dirGauge schwarzianBKP m).upper i f⟩ := by
  intro m cL cU
  have htwist : ∀ (p q r : K), p ^ 2 = 1 → q ^ 2 = 1 → r ^ 2 = 1 →
      ∀ (f : Fin 8 → K),
        twist ![1, p, q, r, p * q, p * r, q * r, p * q * r] schwarzianBKP f =
          q * r * e1 f - p * r * e2 f + p * q * e4 f := by
    intro p q r hp hq hr f
    simp only [twist, schwarzianBKP, e1, e2, e4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    calc (p * f 1 - r * f 3) * (q * f 2 - p * q * r * f 7) * (p * r * f 5 - p * q * f 4) *
            (q * r * f 6 - 1 * f 0) -
          (1 * f 0 - p * r * f 5) * (p * q * f 4 - q * r * f 6) * (r * f 3 - q * f 2) *
            (p * q * r * f 7 - p * f 1)
        = (q * r * (p ^ 2 * (f 0 * f 1 * f 3 * f 4 - f 0 * f 1 * f 2 * f 5) +
            p ^ 2 * q ^ 2 * (-f 1 * f 2 * f 4 * f 6) + p ^ 2 * r ^ 2 * (f 1 * f 3 * f 5 * f 6) +
            p ^ 2 * q ^ 2 * (f 0 * f 2 * f 4 * f 7) + p ^ 2 * r ^ 2 * (-f 0 * f 3 * f 5 * f 7) +
            p ^ 2 * q ^ 2 * r ^ 2 * (-f 3 * f 4 * f 6 * f 7 + f 2 * f 5 * f 6 * f 7))) -
          (p * r * (q ^ 2 * (f 0 * f 2 * f 3 * f 4 - f 0 * f 1 * f 2 * f 6) +
            p ^ 2 * q ^ 2 * (-f 1 * f 2 * f 4 * f 5 + f 0 * f 1 * f 4 * f 7) +
            q ^ 2 * r ^ 2 * (f 2 * f 3 * f 5 * f 6 - f 0 * f 3 * f 6 * f 7) +
            p ^ 2 * q ^ 2 * r ^ 2 * (-f 3 * f 4 * f 5 * f 7 + f 1 * f 5 * f 6 * f 7))) +
          (p * q * (r ^ 2 * (f 0 * f 2 * f 3 * f 5 - f 0 * f 1 * f 3 * f 6) +
            p ^ 2 * r ^ 2 * (-f 1 * f 3 * f 4 * f 5 + f 0 * f 1 * f 5 * f 7) +
            q ^ 2 * r ^ 2 * (f 2 * f 3 * f 4 * f 6 - f 0 * f 2 * f 6 * f 7) +
            p ^ 2 * q ^ 2 * r ^ 2 * (-f 2 * f 4 * f 5 * f 7 + f 1 * f 4 * f 6 * f 7))) := by ring
      _ = q * r * e1 f - p * r * e2 f + p * q * e4 f := by
          rw [hp, hq, hr]; simp only [e1, e2, e4]; ring
  have hhom : ∀ (t : K) (g : Fin 8 → K), schwarzianBKP (fun k ↦ t * g k) = t ^ 4 * schwarzianBKP g := by
    intro t g; simp only [schwarzianBKP]; ring
  have hlow : ∀ ℓ f,
      (sbkpSupportSystem u v w).lower ℓ f = cL ℓ * (FaceSystem.dirGauge schwarzianBKP m).lower ℓ f := by
    intro ℓ f
    fin_cases ℓ
    · change sbkpSupportRule (u 0) (v 0) (w 0) f =
        u 0 * s₁ * s₂ * twist (dirPhase m (lowerTriple 0)) schwarzianBKP f
      have hd : dirPhase m (lowerTriple 0) = ![1, 1, s₁, s₂, 1 * s₁, 1 * s₂, s₁ * s₂, 1 * s₁ * s₂] := by
        ext k; fin_cases k <;> simp [dirPhase, lowerTriple, m]
      rw [hd, htwist 1 s₁ s₂ (by ring) hs₁ hs₂, sbkpSupportRule, h0.1, h0.2]
      calc u 0 * e1 f + -s₁ * u 0 * e2 f + s₂ * u 0 * e4 f
          = u 0 * (s₁ ^ 2 * s₂ ^ 2 * e1 f - s₁ * s₂ ^ 2 * e2 f + s₁ ^ 2 * s₂ * e4 f) := by
            rw [hs₁, hs₂]; ring
        _ = u 0 * s₁ * s₂ * (s₁ * s₂ * e1 f - 1 * s₂ * e2 f + 1 * s₁ * e4 f) := by ring
    · change sbkpSupportRule (u 1) (v 1) (w 1) f =
        u 1 * s₁ * s₃ * twist (dirPhase m (lowerTriple 1)) schwarzianBKP f
      have hd : dirPhase m (lowerTriple 1) = ![1, 1, s₁, s₃, 1 * s₁, 1 * s₃, s₁ * s₃, 1 * s₁ * s₃] := by
        ext k; fin_cases k <;> simp [dirPhase, lowerTriple, m]
      rw [hd, htwist 1 s₁ s₃ (by ring) hs₁ hs₃, sbkpSupportRule, h1.1, h1.2]
      calc u 1 * e1 f + -s₁ * u 1 * e2 f + s₃ * u 1 * e4 f
          = u 1 * (s₁ ^ 2 * s₃ ^ 2 * e1 f - s₁ * s₃ ^ 2 * e2 f + s₁ ^ 2 * s₃ * e4 f) := by
            rw [hs₁, hs₃]; ring
        _ = u 1 * s₁ * s₃ * (s₁ * s₃ * e1 f - 1 * s₃ * e2 f + 1 * s₁ * e4 f) := by ring
    · change sbkpSupportRule (u 2) (v 2) (w 2) f =
        u 2 * s₂ * s₃ * twist (dirPhase m (lowerTriple 2)) schwarzianBKP f
      have hd : dirPhase m (lowerTriple 2) = ![1, 1, s₂, s₃, 1 * s₂, 1 * s₃, s₂ * s₃, 1 * s₂ * s₃] := by
        ext k; fin_cases k <;> simp [dirPhase, lowerTriple, m]
      rw [hd, htwist 1 s₂ s₃ (by ring) hs₂ hs₃, sbkpSupportRule, h2.1, h2.2]
      calc u 2 * e1 f + -s₂ * u 2 * e2 f + s₃ * u 2 * e4 f
          = u 2 * (s₂ ^ 2 * s₃ ^ 2 * e1 f - s₂ * s₃ ^ 2 * e2 f + s₂ ^ 2 * s₃ * e4 f) := by
            rw [hs₂, hs₃]; ring
        _ = u 2 * s₂ * s₃ * (s₂ * s₃ * e1 f - 1 * s₃ * e2 f + 1 * s₂ * e4 f) := by ring
    · change sbkpSupportRule (u 3) (v 3) (w 3) f =
        u 3 * s₂ * s₃ * twist (dirPhase m (lowerTriple 3)) schwarzianBKP f
      have hd : dirPhase m (lowerTriple 3) = ![1, s₁, s₂, s₃, s₁ * s₂, s₁ * s₃, s₂ * s₃, s₁ * s₂ * s₃] := by
        ext k; fin_cases k <;> simp [dirPhase, lowerTriple, m]
      rw [hd, htwist s₁ s₂ s₃ hs₁ hs₂ hs₃, sbkpSupportRule, h3.1, h3.2]
      calc u 3 * e1 f + -s₁ * s₂ * u 3 * e2 f + s₁ * s₃ * u 3 * e4 f
          = u 3 * (s₂ ^ 2 * s₃ ^ 2 * e1 f - s₁ * s₂ * s₃ ^ 2 * e2 f + s₁ * s₂ ^ 2 * s₃ * e4 f) := by
            rw [hs₂, hs₃]; ring
        _ = u 3 * s₂ * s₃ * (s₂ * s₃ * e1 f - s₁ * s₃ * e2 f + s₁ * s₂ * e4 f) := by ring
  have hup : ∀ i f,
      (sbkpSupportSystem u v w).upper i f = cU i * (FaceSystem.dirGauge schwarzianBKP m).upper i f := by
    intro i f
    have hmi4 : (m i) ^ 4 = 1 := by
      match i with
      | 0 => simp [m]
      | 1 =>
        change s₁ ^ 4 = 1
        calc s₁ ^ 4 = (s₁ ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hs₁]; ring
      | 2 =>
        change s₂ ^ 4 = 1
        calc s₂ ^ 4 = (s₂ ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hs₂]; ring
      | 3 =>
        change s₃ ^ 4 = 1
        calc s₃ ^ 4 = (s₃ ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hs₃]; ring
    have heq_u : (FaceSystem.dirGauge schwarzianBKP m).upper i f =
        (FaceSystem.dirGauge schwarzianBKP m).lower (oppFace i) f := by
      simp only [FaceSystem.dirGauge, upperTriple_eq_lowerTriple_opp, twist]
      have : (fun j ↦ m i * dirPhase m (lowerTriple (oppFace i)) j * f j) =
          fun j ↦ m i * (dirPhase m (lowerTriple (oppFace i)) j * f j) := by funext j; ring
      rw [this, hhom, hmi4, one_mul]
    have hcU_eq : cU i = cL (oppFace i) := by fin_cases i <;> rfl
    rw [heq_u, hcU_eq]
    exact hlow (oppFace i) f
  cases h : sbkpSupportSystem u v w with
  | mk l u' =>
    congr 1
    · funext ℓ f; simpa [h] using hlow ℓ f
    · funext i f; simpa [h] using hup i f

/-- **HEADLINE THEOREM 2 (EXACT IFF CLASSIFICATION)**:
Over any field `K` of characteristic `0`, a full-support 4-face system `sbkpSupportSystem u v w`
satisfies `GenericAgreeS` **if and only if** there exist signs `s₁, s₂, s₃ ∈ {±1}` making it a
directional sign-gauge twist of `sBKP`! -/
theorem sbkpSupport_4face_iff [CharZero K] {u v w : Fin 4 → K}
    (hsupp : ∀ f, u f ≠ 0 ∧ v f ≠ 0 ∧ w f ≠ 0) :
    GenericAgreeS (sbkpSupportSystem u v w) ↔
      ∃ s₁ s₂ s₃ : K, s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ s₃ ^ 2 = 1 ∧
        (v 0 = -s₁ * u 0 ∧ w 0 = s₂ * u 0) ∧
        (v 1 = -s₁ * u 1 ∧ w 1 = s₃ * u 1) ∧
        (v 2 = -s₂ * u 2 ∧ w 2 = s₃ * u 2) ∧
        (v 3 = -s₁ * s₂ * u 3 ∧ w 3 = s₁ * s₃ * u 3) := by
  constructor
  · exact sbkpSupport_4face_signGauge (by norm_num) hsupp
  · rintro ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, h0, h1, h2, h3⟩
    have hne : ∀ x : K, x ^ 2 = 1 → x ≠ 0 := fun x hx h0x ↦ by
      rw [h0x] at hx; norm_num at hx
    have hs₁0 := hne s₁ hs₁; have hs₂0 := hne s₂ hs₂; have hs₃0 := hne s₃ hs₃
    have hm : ∀ t : Fin 4, (![1, s₁, s₂, s₃] : Fin 4 → K) t ≠ 0 := by
      intro t; fin_cases t <;> simp [hs₁0, hs₂0, hs₃0]
    have hcL : ∀ ℓ : Fin 4,
        (![u 0 * s₁ * s₂, u 1 * s₁ * s₃, u 2 * s₂ * s₃, u 3 * s₂ * s₃] : Fin 4 → K) ℓ ≠ 0 := by
      intro ℓ; fin_cases ℓ <;>
        simp [(hsupp 0).1, (hsupp 1).1, (hsupp 2).1, (hsupp 3).1, hs₁0, hs₂0, hs₃0]
    have hcU : ∀ i : Fin 4,
        (![u 3 * s₂ * s₃, u 2 * s₂ * s₃, u 1 * s₁ * s₃, u 0 * s₁ * s₂] : Fin 4 → K) i ≠ 0 := by
      intro i; fin_cases i <;>
        simp [(hsupp 0).1, (hsupp 1).1, (hsupp 2).1, (hsupp 3).1, hs₁0, hs₂0, hs₃0]
    rw [sbkpSupportSystem_eq_scale_dirGauge hs₁ hs₂ hs₃ h0 h1 h2 h3,
        faceSystem_scale_genericAgreeS hcL hcU,
        genericAgreeS_dirGauge_iff schwarzianBKP_multiAffine hm]
    exact Symmetry.genericAgree_schwarzianBKP

/-- **Constant-rule rigidity**: for a single rule `u * e₁ + v * e₂ + w * e₄` with full support
(`u, v, w ≠ 0`), `GenericAgree` holds **iff** `v = -u ∧ w = u` (pure `sBKP`, no sign gauge!). -/
theorem sbkpSupport_const_iff [CharZero K] {u v w : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    GenericAgree (sbkpSupportRule u v w) ↔ v = -u ∧ w = u := by
  have hconst : FaceSystem.const (sbkpSupportRule u v w) =
      sbkpSupportSystem (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ w) := rfl
  rw [← genericAgreeS_const_iff, hconst, sbkpSupport_4face_iff (fun _ ↦ ⟨hu, hv, hw⟩)]
  constructor
  · rintro ⟨s₁, s₂, s₃, hs₁, _, _, ⟨hv0, hw0⟩, _, ⟨hv2, _⟩, ⟨hv3, _⟩⟩
    have hs12 : s₁ = s₂ := by
      apply mul_right_cancel₀ hu
      linear_combination hv0 - hv2
    have hs1 : s₁ = 1 := by
      have : s₁ * (1 - s₁) = 0 := by
        apply mul_right_cancel₀ hu
        rw [← hs12] at hv3
        linear_combination hv0 - hv3
      rcases mul_eq_zero.mp this with h0 | h1'
      · exfalso; rw [h0] at hs₁; norm_num at hs₁
      · linear_combination -h1'
    have hs2 : s₂ = 1 := by rw [← hs12, hs1]
    exact ⟨by rw [hv0, hs1]; ring, by rw [hw0, hs2]; ring⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, 1, 1, by ring, by ring, by ring,
      ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- **HEADLINE COROLLARY (Arbitrary Parameter Space `A`)**:
For **ANY** nonempty parameter type `A` (rational, algebraic, elliptic curve, or arbitrary set!)
and any full-support `u, v, w : A → A → A → K` over `[CharZero K]`, `ParamGenericAgree` holds
**if and only if** there exists a sign function `m : A → {±1}` (`∀ a, m a ^ 2 = 1`) such that
`v a b c = -(m a * m b) * u a b c ∧ w a b c = (m a * m c) * u a b c` for all `a, b, c : A`!
In particular, on every diagonal `(a, a, a)` it is literally `u a a a * schwarzianBKP`, and off the
diagonal the ONLY possible parameter dependence is a trivial `±1` lattice sign gauge! -/
theorem sbkpSupport_param_iff {A : Type*} [Nonempty A] [CharZero K]
    {u v w : A → A → A → K}
    (hsupp : ∀ a b c : A, u a b c ≠ 0 ∧ v a b c ≠ 0 ∧ w a b c ≠ 0) :
    ParamGenericAgree (sbkpSupportParamRule u v w) ↔
      ∃ m : A → K, (∀ a : A, m a ^ 2 = 1) ∧
        ∀ a b c : A, v a b c = -(m a * m b) * u a b c ∧ w a b c = (m a * m c) * u a b c := by
  constructor
  · intro hP
    obtain ⟨a₀⟩ := ‹Nonempty A›
    let m : A → K := fun x ↦ w a₀ a₀ x / u a₀ a₀ x
    have hm_sq : ∀ x : A, m x ^ 2 = 1 := by
      intro x
      have hα := hP ![a₀, a₀, x, x]
      rw [paramSystem_sbkpSupportParamRule, sbkpSupport_4face_iff (fun _ ↦ hsupp _ _ _)] at hα
      obtain ⟨_, s₂, _, _, hs₂, _, ⟨_, hw0⟩, _, _, _⟩ := hα
      have hmx : m x = s₂ := by
        simp only [m]
        rw [div_eq_iff (hsupp a₀ a₀ x).1]
        simpa [lowerTriple] using hw0
      rw [hmx]; exact hs₂
    have h0xy : ∀ x y : A,
        v a₀ x y = -m x * u a₀ x y ∧ w a₀ x y = m y * u a₀ x y := by
      intro x y
      have hα := hP ![a₀, a₀, x, y]
      rw [paramSystem_sbkpSupportParamRule, sbkpSupport_4face_iff (fun _ ↦ hsupp _ _ _)] at hα
      obtain ⟨_, s₂, s₃, _, _, _, ⟨_, hw0⟩, ⟨_, hw1⟩, ⟨hv2, hw2⟩, _⟩ := hα
      have hms2 : m x = s₂ := by
        simp only [m]; rw [div_eq_iff (hsupp a₀ a₀ x).1]; simpa [lowerTriple] using hw0
      have hms3 : m y = s₃ := by
        simp only [m]; rw [div_eq_iff (hsupp a₀ a₀ y).1]; simpa [lowerTriple] using hw1
      rw [hms2, hms3]
      exact ⟨by simpa [lowerTriple] using hv2, by simpa [lowerTriple] using hw2⟩
    refine ⟨m, hm_sq, fun a b c ↦ ?_⟩
    have hα := hP ![a₀, a, b, c]
    rw [paramSystem_sbkpSupportParamRule, sbkpSupport_4face_iff (fun _ ↦ hsupp _ _ _)] at hα
    obtain ⟨s₁, s₂, s₃, _, _, _, ⟨hv0, hw0⟩, ⟨_, hw1⟩, _, ⟨hv3, hw3⟩⟩ := hα
    have hs1 : s₁ = m a := by
      have h1 := (h0xy a b).1
      have h2 : v a₀ a b = -s₁ * u a₀ a b := by simpa [lowerTriple] using hv0
      apply mul_right_cancel₀ (hsupp a₀ a b).1
      linear_combination h2 - h1
    have hs2 : s₂ = m b := by
      have h1 := (h0xy a b).2
      have h2 : w a₀ a b = s₂ * u a₀ a b := by simpa [lowerTriple] using hw0
      apply mul_right_cancel₀ (hsupp a₀ a b).1
      linear_combination h1 - h2
    have hs3 : s₃ = m c := by
      have h1 := (h0xy a c).2
      have h2 : w a₀ a c = s₃ * u a₀ a c := by simpa [lowerTriple] using hw1
      apply mul_right_cancel₀ (hsupp a₀ a c).1
      linear_combination h1 - h2
    rw [hs1, hs2] at hv3
    rw [hs1, hs3] at hw3
    exact ⟨by simpa [lowerTriple, mul_assoc] using hv3,
           by simpa [lowerTriple, mul_assoc] using hw3⟩
  · rintro ⟨m, hm_sq, hvw⟩ α
    rw [paramSystem_sbkpSupportParamRule, sbkpSupport_4face_iff (fun _ ↦ hsupp _ _ _)]
    refine ⟨m (α 0) * m (α 1), m (α 0) * m (α 2), m (α 0) * m (α 3),
      by calc (m (α 0) * m (α 1)) ^ 2 = m (α 0) ^ 2 * m (α 1) ^ 2 := by ring
        _ = 1 := by rw [hm_sq, hm_sq]; ring,
      by calc (m (α 0) * m (α 2)) ^ 2 = m (α 0) ^ 2 * m (α 2) ^ 2 := by ring
        _ = 1 := by rw [hm_sq, hm_sq]; ring,
      by calc (m (α 0) * m (α 3)) ^ 2 = m (α 0) ^ 2 * m (α 3) ^ 2 := by ring
        _ = 1 := by rw [hm_sq, hm_sq]; ring,
      ?_, ?_, ?_, ?_⟩
    · simpa [lowerTriple] using hvw (α 0) (α 1) (α 2)
    · simpa [lowerTriple] using hvw (α 0) (α 1) (α 3)
    · simpa [lowerTriple] using hvw (α 0) (α 2) (α 3)
    · obtain ⟨hv3, hw3⟩ := hvw (α 1) (α 2) (α 3)
      have hm0 := hm_sq (α 0)
      constructor
      · simp only [lowerTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hv3]
        calc -(m (α 1) * m (α 2)) * u (α 1) (α 2) (α 3)
            = -(m (α 0) ^ 2 * m (α 1) * m (α 2)) * u (α 1) (α 2) (α 3) := by rw [hm0]; ring
          _ = -(m (α 0) * m (α 1)) * (m (α 0) * m (α 2)) * u (α 1) (α 2) (α 3) := by ring
      · simp only [lowerTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hw3]
        calc m (α 1) * m (α 3) * u (α 1) (α 2) (α 3)
            = m (α 0) ^ 2 * m (α 1) * m (α 3) * u (α 1) (α 2) (α 3) := by rw [hm0]; ring
          _ = m (α 0) * m (α 1) * (m (α 0) * m (α 3)) * u (α 1) (α 2) (α 3) := by ring

/-- **HEADLINE COROLLARY (Polynomial Parametric Rigidity — Even the Sign Gauge Vanishes!)**:
Let `u, v, w : MvPolynomial (Fin 3) K` be ANY three nonzero polynomials over `[CharZero K]`.
If `sbkpSupportParamRule (fun a b c ↦ eval ![a, b, c] u) ...` satisfies
`ParamZariskiGenericAgree` (generic agreement on ANY nonempty Zariski-open subset `{h ≠ 0} ⊆ K⁴`),
then **`v = -u ∧ w = u`** as polynomials in `MvPolynomial (Fin 3) K`! -/
theorem sbkpSupport_polyParam_rigid [CharZero K] {u v w : MvPolynomial (Fin 3) K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hZ : ParamZariskiGenericAgree
      (sbkpSupportParamRule (fun a b c ↦ eval ![a, b, c] u)
        (fun a b c ↦ eval ![a, b, c] v) (fun a b c ↦ eval ![a, b, c] w))) :
    v = -u ∧ w = u := by
  obtain ⟨h, hh, hGA⟩ := hZ
  have htr_inj : ∀ ℓ : Fin 4, Function.Injective (lowerTriple ℓ) := by
    intro ℓ i j hij; fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> simp_all [lowerTriple]
  have hren_ne : ∀ (ℓ : Fin 4) {p : MvPolynomial (Fin 3) K}, p ≠ 0 →
      rename (lowerTriple ℓ) p ≠ 0 := by
    intro ℓ p hp h0
    apply hp
    exact rename_injective (lowerTriple ℓ) (htr_inj ℓ) (by rw [h0, map_zero])
  let H : MvPolynomial (Fin 4) K :=
    h * ∏ ℓ : Fin 4, rename (lowerTriple ℓ) (u * v * w)
  have hH : H ≠ 0 :=
    mul_ne_zero hh (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      hren_ne ℓ (mul_ne_zero (mul_ne_zero hu hv) hw))
  have hpoint : ∀ α : Fin 4 → K, eval α H ≠ 0 →
      ∃ s₁ s₂ s₃ : K, s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ s₃ ^ 2 = 1 ∧
        (eval ![α 0, α 1, α 2] v = -s₁ * eval ![α 0, α 1, α 2] u ∧
         eval ![α 0, α 1, α 2] w = s₂ * eval ![α 0, α 1, α 2] u) ∧
        (eval ![α 0, α 1, α 3] v = -s₁ * eval ![α 0, α 1, α 3] u ∧
         eval ![α 0, α 1, α 3] w = s₃ * eval ![α 0, α 1, α 3] u) ∧
        (eval ![α 0, α 2, α 3] v = -s₂ * eval ![α 0, α 2, α 3] u ∧
         eval ![α 0, α 2, α 3] w = s₃ * eval ![α 0, α 2, α 3] u) ∧
        (eval ![α 1, α 2, α 3] v = -s₁ * s₂ * eval ![α 1, α 2, α 3] u ∧
         eval ![α 1, α 2, α 3] w = s₁ * s₃ * eval ![α 1, α 2, α 3] u) := by
    intro α hα
    simp only [H, map_mul, map_prod, eval_rename, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, true_implies] at hα
    have hcomp : ∀ ℓ : Fin 4, α ∘ lowerTriple ℓ =
        ![α (lowerTriple ℓ 0), α (lowerTriple ℓ 1), α (lowerTriple ℓ 2)] := by
      intro ℓ; funext k; fin_cases k <;> rfl
    have hsupp : ∀ ℓ : Fin 4,
        eval ![α (lowerTriple ℓ 0), α (lowerTriple ℓ 1), α (lowerTriple ℓ 2)] u ≠ 0 ∧
        eval ![α (lowerTriple ℓ 0), α (lowerTriple ℓ 1), α (lowerTriple ℓ 2)] v ≠ 0 ∧
        eval ![α (lowerTriple ℓ 0), α (lowerTriple ℓ 1), α (lowerTriple ℓ 2)] w ≠ 0 := by
      intro ℓ
      have hℓ := hα.2 ℓ
      rw [hcomp ℓ] at hℓ
      exact ⟨hℓ.1.1, hℓ.1.2, hℓ.2⟩
    have hsysGA := hGA α hα.1
    rw [paramSystem_sbkpSupportParamRule, sbkpSupport_4face_iff hsupp] at hsysGA
    simpa [lowerTriple] using hsysGA
  have hv_sq : v ^ 2 - u ^ 2 = 0 := by
    have h0 : rename (lowerTriple 0) (v ^ 2 - u ^ 2) = 0 := by
      refine eq_zero_of_eval_eq_zero_on_nonzero_locus hH fun α hα ↦ ?_
      obtain ⟨s₁, _, _, hs₁, _, _, ⟨hv0, _⟩, _, _, _⟩ := hpoint α hα
      have hcomp : α ∘ lowerTriple 0 = ![α 0, α 1, α 2] := by
        funext k; fin_cases k <;> rfl
      rw [eval_rename, hcomp, map_sub, map_pow, map_pow, hv0]
      calc (-s₁ * eval ![α 0, α 1, α 2] u) ^ 2 - eval ![α 0, α 1, α 2] u ^ 2
          = (s₁ ^ 2 - 1) * eval ![α 0, α 1, α 2] u ^ 2 := by ring
        _ = 0 := by rw [hs₁]; ring
    exact rename_injective (lowerTriple 0) (htr_inj 0) (by rw [h0, map_zero])
  have hw_sq : w ^ 2 - u ^ 2 = 0 := by
    have h0 : rename (lowerTriple 0) (w ^ 2 - u ^ 2) = 0 := by
      refine eq_zero_of_eval_eq_zero_on_nonzero_locus hH fun α hα ↦ ?_
      obtain ⟨_, s₂, _, _, hs₂, _, ⟨_, hw0⟩, _, _, _⟩ := hpoint α hα
      have hcomp : α ∘ lowerTriple 0 = ![α 0, α 1, α 2] := by
        funext k; fin_cases k <;> rfl
      rw [eval_rename, hcomp, map_sub, map_pow, map_pow, hw0]
      calc (s₂ * eval ![α 0, α 1, α 2] u) ^ 2 - eval ![α 0, α 1, α 2] u ^ 2
          = (s₂ ^ 2 - 1) * eval ![α 0, α 1, α 2] u ^ 2 := by ring
        _ = 0 := by rw [hs₂]; ring
    exact rename_injective (lowerTriple 0) (htr_inj 0) (by rw [h0, map_zero])
  obtain ⟨α₀, hα₀⟩ := exists_eval_ne_zero_iff.mpr hH
  obtain ⟨s₁, s₂, _, _, _, _, ⟨hv0, hw0⟩, _, ⟨hv2, _⟩, ⟨hv3, _⟩⟩ := hpoint α₀ hα₀
  have hu_ne : ∀ ℓ : Fin 4,
      eval ![α₀ (lowerTriple ℓ 0), α₀ (lowerTriple ℓ 1), α₀ (lowerTriple ℓ 2)] u ≠ 0 := by
    intro ℓ
    simp only [H, map_mul, map_prod, eval_rename, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, true_implies] at hα₀
    have hcomp : α₀ ∘ lowerTriple ℓ =
        ![α₀ (lowerTriple ℓ 0), α₀ (lowerTriple ℓ 1), α₀ (lowerTriple ℓ 2)] := by
      funext k; fin_cases k <;> rfl
    have hℓ := hα₀.2 ℓ
    rw [hcomp] at hℓ
    exact hℓ.1.1
  have hu0' : eval ![α₀ 0, α₀ 1, α₀ 2] u ≠ 0 := by simpa [lowerTriple] using hu_ne 0
  have hu2' : eval ![α₀ 0, α₀ 2, α₀ 3] u ≠ 0 := by simpa [lowerTriple] using hu_ne 2
  have hu3' : eval ![α₀ 1, α₀ 2, α₀ 3] u ≠ 0 := by simpa [lowerTriple] using hu_ne 3
  have hv_eq : v = -u := by
    have hfac : (v + u) * (v - u) = 0 := by linear_combination hv_sq
    rcases mul_eq_zero.mp hfac with hvp | hvm
    · exact eq_neg_of_add_eq_zero_left hvp
    · exfalso
      have hvu : v = u := sub_eq_zero.mp hvm
      rw [hvu] at hv0 hv2 hv3
      have hs1 : s₁ = -1 := by
        apply mul_right_cancel₀ hu0'; linear_combination hv0
      have hs2 : s₂ = -1 := by
        apply mul_right_cancel₀ hu2'; linear_combination hv2
      rw [hs1, hs2] at hv3
      have h20 : (2 : K) * eval ![α₀ 1, α₀ 2, α₀ 3] u = 0 := by linear_combination hv3
      exact (mul_eq_zero.mp h20).elim (by norm_num) hu3'
  have hw_eq : w = u := by
    have hfac : (w - u) * (w + u) = 0 := by linear_combination hw_sq
    rcases mul_eq_zero.mp hfac with hwm | hwp
    · exact sub_eq_zero.mp hwm
    · exfalso
      have hwu : w = -u := eq_neg_of_add_eq_zero_left hwp
      rw [hv_eq] at hv2
      rw [hwu] at hw0
      have hs2_pos : s₂ = 1 := by
        apply mul_right_cancel₀ hu2'
        have : eval ![α₀ 0, α₀ 2, α₀ 3] (-u) = -eval ![α₀ 0, α₀ 2, α₀ 3] u := map_neg _ _
        rw [this] at hv2; linear_combination hv2
      have hs2_neg : s₂ = -1 := by
        apply mul_right_cancel₀ hu0'
        have : eval ![α₀ 0, α₀ 1, α₀ 2] (-u) = -eval ![α₀ 0, α₀ 1, α₀ 2] u := map_neg _ _
        rw [this] at hw0; linear_combination -hw0
      have : (2 : K) = 0 := by linear_combination hs2_neg - hs2_pos
      norm_num at this
  exact ⟨hv_eq, hw_eq⟩

end FourFaceRigidity

end IntegrableSystems.CubeType.O2Param
