module

public import IntegrableSystems.Classification.CubeTypeU0PtEquiv
public import IntegrableSystems.Classification.CubeTypeU0DeclIff
public import IntegrableSystems.Classification.CubeTypeU0DeclAffine

/-!
# O2-pt: first merges

Consequences of the O2-pt relation `U0PtEquiv` (declared steps plus affine lattice steps).

* `u0PtEquiv_scalar`: nonzero scalars (a declared step, restated in O2-pt).
* `u0PtEquiv_torus`: every lattice-torus image of a homogeneous multi-affine rule is
  O2-pt-equivalent to it; `u0PtEquiv_schwarzianBKP_torus` (the orbit `BKP_t` collapses).
* `u0PtEquiv_latShift`: every lattice translation of a translation-invariant rule;
  `u0PtEquiv_sBKPc` (the confluent Schwarzian BKP rule is O2-pt-equivalent to sBKP, `2 ≠ 0`).
* Quartic binomials `binomF A B κ = X_A - κ X_B`: `latticeAct_zero_binomF` (the torus multiplies
  `κ` by `μ^{wt B - wt A}`), `u0PtEquiv_binomF_rigid` (`wt A = wt B + 4`: `B(ν⁴) ∼ B(1)`), with the
  three rigid binomials `1457 | 0236`, `2467 | 0135`, `3567 | 0124`
  (`u0PtEquiv_rigid1457` etc.); `latticeAct_zero_binomF_balanced` (`wt A = wt B`: the torus fixes
  the family, so it gives no merge of the weight-six moduli).
* Edge quadrics: `u0PtEquiv_u0EdgeQuad` — every `u0EdgeQuad a b c` with `a, b ≠ 0` (including
  the exceptional `a + b = 0, c ≠ 0`) is O2-pt-equivalent to `u0EdgeQuad 1 1 0` (any field).
* Affine rules: `u0PtEquiv_u0AffPoly_ess` (essential affine `A s p q r c` with
  `(1+p)(1+q)(1+r) = 0` and `D = p(1+q)(1+r) + q(1+p)(1+r) + r(1+p)(1+q) ≠ 0` is a lattice
  translation of the homogeneous `A s p q r 0`), `u0PtEquiv_u0AffPoly_torus`
  (`A s p q r 0 ∼ A s (μp) (μq) (μr) 0`), and `latShift_u0AffPoly_of_D_eq_zero` (for `D = 0` every
  lattice translation fixes `A s p q r c`).

Scope: explicit merges only. No separation statement for `U0PtEquiv` is proved here; no
classification, no O2 or BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial ConfluentSBKP

variable {K : Type*} [Field K]

/-! ## Generic merges -/

theorem multiAffine_smul {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (κ : K) :
    MultiAffine (fun f ↦ κ * Q f) := by
  intro f i y
  simp only
  rw [hQ f i y]
  ring

/-- Nonzero scalars, as an O2-pt equivalence. -/
theorem u0PtEquiv_scalar {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {κ : K} (hκ : κ ≠ 0) :
    U0PtEquiv Q (fun f ↦ κ * Q f) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨hQ, multiAffine_smul hQ κ, Or.inl ⟨κ, hκ, rfl⟩⟩)

/-- **The lattice torus merges**: a homogeneous rule and its torus images are O2-pt-equivalent. -/
theorem u0PtEquiv_torus {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {d : ℕ}
    (hhom : ∀ (a : K) (f : Fin 8 → K), Q (fun j ↦ a * f j) = a ^ d * Q f) {μ : K} (hμ : μ ≠ 0) :
    U0PtEquiv Q (twist (weightChar μ) Q) :=
  (latticeStep_torus hQ hhom hμ).toPt

/-- **The lattice translation merges**: a translation-invariant rule and its lattice
translations are O2-pt-equivalent. -/
theorem u0PtEquiv_latShift {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hT : TranslInv Q)
    (a : K) : U0PtEquiv Q (latShift a Q) :=
  (latticeStep_latShift hQ hT a).toPt

/-! ## Schwarzian BKP -/

theorem schwarzianBKP_hom (a : K) (f : Fin 8 → K) :
    schwarzianBKP (fun j ↦ a * f j) = a ^ 4 * schwarzianBKP f := by
  simp only [schwarzianBKP]
  ring

/-- **The torus orbit `BKP_t` of Schwarzian BKP is one O2-pt class.** -/
theorem u0PtEquiv_schwarzianBKP_torus {μ : K} (hμ : μ ≠ 0) :
    U0PtEquiv schwarzianBKP (twist (weightChar μ) schwarzianBKP) :=
  u0PtEquiv_torus schwarzianBKP_multiAffine schwarzianBKP_hom hμ

/-- **The confluent Schwarzian BKP rule is O2-pt-equivalent to Schwarzian BKP** (`2 ≠ 0`):
`sBKP_c = sBKP (f_v + (c/2)|v|)` is a lattice translation. -/
theorem u0PtEquiv_sBKPc (h2 : (2 : K) ≠ 0) (c : K) :
    U0PtEquiv schwarzianBKP (evalP (sBKPc c)) := by
  rw [evalP_sBKPc_eq_latShift h2]
  exact u0PtEquiv_latShift schwarzianBKP_multiAffine translInv_schwarzianBKP _

/-! ## Quartic binomials -/

/-- The products `∏_{j ∈ S} f_j` are multi-affine. -/
theorem multiAffine_prod (S : Finset (Fin 8)) :
    MultiAffine (fun f : Fin 8 → K ↦ ∏ j ∈ S, f j) := by
  intro f i y
  by_cases hi : i ∈ S
  · have h : ∀ z, ∏ j ∈ S, update f i z j = z * ∏ j ∈ S.erase i, f j := by
      intro z
      rw [← Finset.mul_prod_erase S _ hi, update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ update_of_ne (Finset.ne_of_mem_erase hj) _ _
    simp only [h]
    ring
  · have h : ∀ z, ∏ j ∈ S, update f i z j = ∏ j ∈ S, f j := fun z ↦
      Finset.prod_congr rfl fun j hj ↦ update_of_ne (fun e ↦ hi (by subst e; exact hj)) _ _
    simp only [h]
    ring

/-- The binomial `X_A - κ X_B`. -/
def binomF (A B : Finset (Fin 8)) (κ : K) (f : Fin 8 → K) : K :=
  ∏ j ∈ A, f j - κ * ∏ j ∈ B, f j

theorem multiAffine_binomF (A B : Finset (Fin 8)) (κ : K) : MultiAffine (binomF A B κ) := by
  intro f i y
  have hA := multiAffine_prod (K := K) A f i y
  have hB := multiAffine_prod (K := K) B f i y
  simp only at hA hB
  simp only [binomF]
  rw [hA, hB]
  ring

/-- The torus weight of a set of vertices. -/
def setWt (S : Finset (Fin 8)) : ℕ := ∑ j ∈ S, vertexWt j

theorem latticeAct_zero_prod (μ : K) (S : Finset (Fin 8)) (f : Fin 8 → K) :
    latticeAct μ 0 (fun f : Fin 8 → K ↦ ∏ j ∈ S, f j) f = μ ^ setWt S * ∏ j ∈ S, f j := by
  simp [latticeAct, affPow, setWt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The torus on a binomial: `X_A - κ X_B ↦ μ^{wt A} X_A - κ μ^{wt B} X_B`. -/
theorem latticeAct_zero_binomF (μ : K) (A B : Finset (Fin 8)) (κ : K) (f : Fin 8 → K) :
    latticeAct μ 0 (binomF A B κ) f =
      μ ^ setWt A * ∏ j ∈ A, f j - κ * (μ ^ setWt B * ∏ j ∈ B, f j) := by
  rw [← latticeAct_zero_prod, ← latticeAct_zero_prod]
  rfl

/-- **Balanced binomials** (`wt A = wt B`): the torus only rescales, so it does not move `κ`. -/
theorem latticeAct_zero_binomF_balanced (μ : K) {A B : Finset (Fin 8)} (h : setWt A = setWt B)
    (κ : K) : latticeAct μ 0 (binomF A B κ) = fun f ↦ μ ^ setWt A * binomF A B κ f := by
  funext f
  rw [latticeAct_zero_binomF, h, binomF]
  ring

theorem binomF_hom {A B : Finset (Fin 8)} (hA : A.card = 4) (hB : B.card = 4) (κ a : K)
    (f : Fin 8 → K) : binomF A B κ (fun j ↦ a * f j) = a ^ 4 * binomF A B κ f := by
  simp only [binomF, Finset.prod_mul_distrib, Finset.prod_const, hA, hB]
  ring

/-- **Rigid binomials merge to `κ = 1`**: if `wt A = wt B + 4`, then `X_A - ν⁴ X_B ∼ X_A - X_B`
for every `ν ≠ 0`. -/
theorem u0PtEquiv_binomF_rigid {A B : Finset (Fin 8)} (hA : A.card = 4) (hB : B.card = 4)
    (hw : setWt A = setWt B + 4) {ν : K} (hν : ν ≠ 0) :
    U0PtEquiv (binomF A B (ν ^ 4)) (binomF A B 1) := by
  have h1 := u0PtEquiv_torus (multiAffine_binomF A B (ν ^ 4)) (binomF_hom hA hB _) hν
  rw [← latticeAct_zero] at h1
  have e : latticeAct ν 0 (binomF A B (ν ^ 4)) = fun f ↦ ν ^ setWt A * binomF A B 1 f := by
    funext f
    rw [latticeAct_zero_binomF, hw, binomF]
    ring
  rw [e] at h1
  have hs := u0PtEquiv_scalar (multiAffine_binomF A B 1) (pow_ne_zero (setWt A) hν)
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hs)

theorem u0PtEquiv_rigid1457 {ν : K} (hν : ν ≠ 0) :
    U0PtEquiv (binomF {1, 4, 5, 7} {0, 2, 3, 6} (ν ^ 4)) (binomF {1, 4, 5, 7} {0, 2, 3, 6} 1) :=
  u0PtEquiv_binomF_rigid (by decide) (by decide) (by decide) hν

theorem u0PtEquiv_rigid2467 {ν : K} (hν : ν ≠ 0) :
    U0PtEquiv (binomF {2, 4, 6, 7} {0, 1, 3, 5} (ν ^ 4)) (binomF {2, 4, 6, 7} {0, 1, 3, 5} 1) :=
  u0PtEquiv_binomF_rigid (by decide) (by decide) (by decide) hν

theorem u0PtEquiv_rigid3567 {ν : K} (hν : ν ≠ 0) :
    U0PtEquiv (binomF {3, 5, 6, 7} {0, 1, 2, 4} (ν ^ 4)) (binomF {3, 5, 6, 7} {0, 1, 2, 4} 1) :=
  u0PtEquiv_binomF_rigid (by decide) (by decide) (by decide) hν

/-- The four weight-six binomial families are balanced: the torus fixes them. -/
theorem setWt_weightSix :
    setWt {0, 1, 6, 7} = setWt {2, 3, 4, 5} ∧ setWt {0, 2, 5, 7} = setWt {1, 3, 4, 6} ∧
      setWt {0, 3, 4, 7} = setWt {1, 2, 5, 6} ∧ setWt {1, 2, 3, 7} = setWt {0, 4, 5, 6} := by
  decide

/-! ## Edge quadrics -/

theorem evalP_u0EdgeQuad (a b c : K) (f : Fin 8 → K) :
    evalP (u0EdgeQuad a b c) f = (a * f 0 + b * f 2 + c) * (b * f 7 + a * f 5 + c) -
      (a * f 1 + b * f 4 + c) * (a * f 3 + b * f 6 + c) := by
  simp [evalP, u0EdgeQuad]

/-- The torus on a homogeneous edge quadric: `E_{a,b,0} ↦ μ² E_{a,bμ,0}`. -/
theorem twist_u0EdgeQuad (μ a b : K) :
    twist (weightChar μ) (evalP (u0EdgeQuad a b 0)) =
      fun f ↦ μ ^ 2 * evalP (u0EdgeQuad a (b * μ) 0) f := by
  funext f
  simp only [twist, evalP_u0EdgeQuad, weightChar]
  simp
  ring

/-- Homogeneous edge quadrics with `a ≠ 0`, `b, b' ≠ 0` are O2-pt-equivalent. -/
theorem u0PtEquiv_u0EdgeQuad_hom (a : K) {b b' : K} (hb : b ≠ 0) (hb' : b' ≠ 0) :
    U0PtEquiv (evalP (u0EdgeQuad a b 0)) (evalP (u0EdgeQuad a b' 0)) := by
  have hμ : b' / b ≠ 0 := div_ne_zero hb' hb
  have hQ := multiAffine_evalP (polyMA_u0EdgeQuad a b (0 : K))
  have h1 := u0PtEquiv_torus hQ (d := 2) (fun s f ↦ by
    simp only [evalP_u0EdgeQuad]; ring) hμ
  rw [twist_u0EdgeQuad, show b * (b' / b) = b' by field_simp] at h1
  have hs := u0PtEquiv_scalar (multiAffine_evalP (polyMA_u0EdgeQuad a b' (0 : K)))
    (pow_ne_zero 2 hμ)
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hs)

/-- The exceptional edge quadric is a lattice translation of the homogeneous edge quadric:
`E_{a,-a,c} = latShift (-c/a) E_{a,-a,0}`. -/
theorem evalP_u0EdgeQuad_exceptional {a : K} (ha : a ≠ 0) (c : K) :
    evalP (u0EdgeQuad a (-a) c) = latShift (-c / a) (evalP (u0EdgeQuad a (-a) 0)) := by
  funext f
  simp only [latShift, evalP_u0EdgeQuad, wtK]
  simp
  field_simp
  ring

theorem translInv_u0EdgeQuad_anti (a : K) : TranslInv (evalP (u0EdgeQuad a (-a) 0)) := by
  intro f t
  simp only [evalP_u0EdgeQuad]
  ring

/-- **All edge quadrics form one O2-pt class** (`a, b ≠ 0`, any `c`, any field). -/
theorem u0PtEquiv_u0EdgeQuad {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) (c : K) : U0PtEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad 1 1 0)) := by
  have hC : ∀ a b c : K, evalP (C 1 * u0EdgeQuad a b c) = evalP (u0EdgeQuad a b c) := by
    intro a b c; rw [map_one, one_mul]
  have hN := u0DeclEquiv_edge_normal (κ := (1 : K)) one_ne_zero ha hb c
  rw [hC] at hN
  by_cases hf : a + b = 0 ∧ c ≠ 0
  · have h1 := (hN.2 hf.1 hf.2).toPt
    have h2' : U0PtEquiv (evalP (u0EdgeQuad (1 : K) (-1) 1))
        (evalP (u0EdgeQuad (1 : K) (-1) 0)) := by
      rw [evalP_u0EdgeQuad_exceptional one_ne_zero]
      exact Relation.EqvGen.symm _ _ (u0PtEquiv_latShift
        (multiAffine_evalP (polyMA_u0EdgeQuad _ _ _)) (translInv_u0EdgeQuad_anti 1) _)
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2'
      (u0PtEquiv_u0EdgeQuad_hom 1 (neg_ne_zero.mpr one_ne_zero) one_ne_zero))
  · exact Relation.EqvGen.trans _ _ _ (hN.1 hf).toPt
      (u0PtEquiv_u0EdgeQuad_hom 1 (div_ne_zero hb ha) one_ne_zero)

/-! ## Affine rules -/

theorem evalP_u0AffPoly (s p q r c : K) (f : Fin 8 → K) :
    evalP (u0AffPoly s p q r c) f = s * (f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 +
      p * r * f 5 + q * r * f 6 + p * q * r * f 7) + c := by
  simp [evalP, u0AffPoly]

/-- The lattice-translation derivative `D = Σ_v p^{v₁} q^{v₂} r^{v₃} |v|`. -/
def affD (p q r : K) : K := p * (1 + q) * (1 + r) + q * (1 + p) * (1 + r) + r * (1 + p) * (1 + q)

theorem latShift_u0AffPoly (τ s p q r c : K) :
    latShift τ (evalP (u0AffPoly s p q r c)) = fun f ↦
      evalP (u0AffPoly s p q r c) f + τ * s * affD p q r := by
  funext f
  simp only [latShift, evalP_u0AffPoly, wtK, affD]
  simp
  ring

theorem translInv_u0AffPoly {s p q r : K} (h : (1 + p) * (1 + q) * (1 + r) = 0) (c : K) :
    TranslInv (evalP (u0AffPoly s p q r c)) := by
  intro f t
  simp only [evalP_u0AffPoly]
  linear_combination (t * s) * h

/-- **Essential affine rules with `D ≠ 0` are lattice translations of homogeneous linear rules.** -/
theorem u0PtEquiv_u0AffPoly_ess {s p q r : K} (hs : s ≠ 0)
    (h : (1 + p) * (1 + q) * (1 + r) = 0) (hD : affD p q r ≠ 0) (c : K) :
    U0PtEquiv (evalP (u0AffPoly s p q r 0)) (evalP (u0AffPoly s p q r c)) := by
  have e : evalP (u0AffPoly s p q r c) = latShift (c / (s * affD p q r))
      (evalP (u0AffPoly s p q r 0)) := by
    rw [latShift_u0AffPoly]
    funext f
    simp only [evalP_u0AffPoly]
    field_simp
    ring
  rw [e]
  exact u0PtEquiv_latShift (multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _))
    (translInv_u0AffPoly h 0) _

/-- The torus on homogeneous linear rank-one rules: `(p, q, r) ↦ (μp, μq, μr)`. -/
theorem u0PtEquiv_u0AffPoly_torus (s p q r : K) {μ : K} (hμ : μ ≠ 0) :
    U0PtEquiv (evalP (u0AffPoly s p q r 0)) (evalP (u0AffPoly s (μ * p) (μ * q) (μ * r) 0)) := by
  have h := u0PtEquiv_torus (multiAffine_evalP (polyMA_u0AffPoly s p q r (0 : K))) (d := 1)
    (fun a f ↦ by simp only [evalP_u0AffPoly]; ring) hμ
  have e : twist (weightChar μ) (evalP (u0AffPoly s p q r 0)) =
      evalP (u0AffPoly s (μ * p) (μ * q) (μ * r) 0) := by
    funext f
    simp only [twist, evalP_u0AffPoly, weightChar, Matrix.cons_val]
    ring
  rwa [e] at h

/-- **For `D = 0` every lattice translation fixes the essential affine rule** (so lattice
translations do not merge it with anything). -/
theorem latShift_u0AffPoly_of_D_eq_zero {p q r : K} (hD : affD p q r = 0) (τ s c : K) :
    latShift τ (evalP (u0AffPoly s p q r c)) = evalP (u0AffPoly s p q r c) := by
  rw [latShift_u0AffPoly, hD]
  simp

end IntegrableSystems.CubeType
