module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Notation
import Boll3DCubeSystems

/-!
# Palomar Solution: Parametric rigidity and non-autonomous eight-face 3D cube systems

Kernel-verified proofs of all twelve flagship theorems in `Challenge.lean`, bridged directly
from the verified library `Boll3DCubeSystems`.
-/

@[expose] public section

namespace Boll3DChallenge

open Finset MvPolynomial
open Function (update)

/-! ## Four-cube eight-face consistency setup (identical to `Challenge.lean`) -/

/-- The eleven prescribed initial values of weight at most two on `{0, 1}⁴`. -/
structure Initial (K : Type*) where
  x : K
  x₁ : K
  x₂ : K
  x₃ : K
  x₄ : K
  x₁₂ : K
  x₁₃ : K
  x₁₄ : K
  x₂₃ : K
  x₂₄ : K
  x₃₄ : K

/-- Initial datum from eleven coordinates `z 0, …, z 10`. -/
def initialOfCoords {L : Type*} (z : Fin 11 → L) : Initial L :=
  ⟨z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7, z 8, z 9, z 10⟩

/-- Seven face values in weight order followed by `0` in slot `7`. -/
def face {K : Type*} [Zero K] (a b c d e f g : K) : Fin 8 → K := ![a, b, c, d, e, f, g, 0]

/-- Top slope (coefficient of `X₇`) of an 8-vertex rule `Q`. -/
def slope {K : Type*} [Field K] (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K :=
  Q (update f 7 1) - Q (update f 7 0)

/-- Unique solved value for `X₇` from `Q = 0` where `slope Q f ≠ 0`. -/
def solve {K : Type*} [Field K] (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K :=
  -Q (update f 7 0) / slope Q f

/-- An eight-face 3D cube system on `{0, 1}⁴`: four lower 3-faces and four upper 3-faces. -/
structure FaceSystem (K : Type*) where
  lower : Fin 4 → (Fin 8 → K) → K
  upper : Fin 4 → (Fin 8 → K) → K

/-- The constant eight-face system placing `Q` on all eight facets. -/
def FaceSystem.const {K : Type*} (Q : (Fin 8 → K) → K) : FaceSystem K :=
  ⟨fun _ ↦ Q, fun _ ↦ Q⟩

/-- The four lower 3-faces `123, 124, 134, 234` of an initial datum. -/
def Initial.lowerFace {K : Type*} [Zero K] (v : Initial K) : Fin 4 → Fin 8 → K :=
  ![face v.x v.x₁ v.x₂ v.x₃ v.x₁₂ v.x₁₃ v.x₂₃,
    face v.x v.x₁ v.x₂ v.x₄ v.x₁₂ v.x₁₄ v.x₂₄,
    face v.x v.x₁ v.x₃ v.x₄ v.x₁₃ v.x₁₄ v.x₃₄,
    face v.x v.x₂ v.x₃ v.x₄ v.x₂₃ v.x₂₄ v.x₃₄]

/-- Solved weight-3 value on lower face `ℓ`. -/
def Initial.lowerSolveS {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) (ℓ : Fin 4) : K :=
  solve (S.lower ℓ) (v.lowerFace ℓ)

/-- The four upper 3-faces of `S` populated with its solved weight-3 values. -/
def Initial.upperFaceS {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) :
    Fin 4 → Fin 8 → K :=
  ![face v.x₁ v.x₁₂ v.x₁₃ v.x₁₄ (v.lowerSolveS S 0) (v.lowerSolveS S 1) (v.lowerSolveS S 2),
    face v.x₂ v.x₁₂ v.x₂₃ v.x₂₄ (v.lowerSolveS S 0) (v.lowerSolveS S 1) (v.lowerSolveS S 3),
    face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (v.lowerSolveS S 0) (v.lowerSolveS S 2) (v.lowerSolveS S 3),
    face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (v.lowerSolveS S 1) (v.lowerSolveS S 2) (v.lowerSolveS S 3)]

/-- Computed top vertex `x₁₂₃₄` from upper face `i`. -/
def Initial.topS {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) (i : Fin 4) : K :=
  solve (S.upper i) (v.upperFaceS S i)

/-- Eight-slope regularity of an initial datum `v` for `S`. -/
def Initial.EightSlopeRegularS {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) : Prop :=
  (∀ ℓ, slope (S.lower ℓ) (v.lowerFace ℓ) ≠ 0) ∧ ∀ i, slope (S.upper i) (v.upperFaceS S i) ≠ 0

/-- Agreement of the four computed top values of `S` at `v`. -/
def Initial.AgreeS {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) : Prop :=
  v.topS S 0 = v.topS S 1 ∧ v.topS S 0 = v.topS S 2 ∧ v.topS S 0 = v.topS S 3

/-- **Eight-face generic agreement** (`GA(S)`): agreement and eight-slope regularity on a
nonempty Zariski-open subset `{g ≠ 0} ⊆ K¹¹`. -/
def GenericAgreeS {K : Type*} [Field K] (S : FaceSystem K) : Prop :=
  ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z : Fin 11 → K, eval z g ≠ 0 →
    (initialOfCoords z).EightSlopeRegularS S ∧ (initialOfCoords z).AgreeS S

/-- Opposite-face involution `0 ↔ 3`, `1 ↔ 2`. -/
def oppFace : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- Direction triples for the four lower 3-faces and four upper 3-faces. -/
def lowerTriple : Fin 4 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]
def upperTriple : Fin 4 → Fin 3 → Fin 4 := ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]

/-- Opposite-equal 4-face system placing `Q ℓ` on lower face `ℓ` and its opposite upper face. -/
def face4System {K : Type*} (Q : Fin 4 → (Fin 8 → K) → K) : FaceSystem K where
  lower ℓ := Q ℓ
  upper i := Q (oppFace i)

/-- Parametric 8-vertex rule over parameter set `A` and field `K`. -/
abbrev ParamRule (A K : Type*) := A → A → A → (Fin 8 → K) → K

/-- Opposite-equal 4-cube system induced by a parametric rule `P` at `α : Fin 4 → A`. -/
def paramSystem {A K : Type*} (P : ParamRule A K) (α : Fin 4 → A) : FaceSystem K where
  lower ℓ := P (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2))
  upper i := P (α (upperTriple i 0)) (α (upperTriple i 1)) (α (upperTriple i 2))

/-- Parametric 4D consistency on a subset `U ⊆ A⁴`. -/
def ParamGenericAgreeOn {A K : Type*} [Field K] (U : (Fin 4 → A) → Prop) (P : ParamRule A K) :
    Prop :=
  ∀ α : Fin 4 → A, U α → GenericAgreeS (paramSystem P α)

/-- Unrestricted parametric 4D consistency on all of `A⁴`. -/
def ParamGenericAgree {A K : Type*} [Field K] (P : ParamRule A K) : Prop :=
  ∀ α : Fin 4 → A, GenericAgreeS (paramSystem P α)

/-- Zariski-generic parametric 4D consistency over `K⁴`. -/
def ParamZariskiGenericAgree {K : Type*} [Field K] (P : ParamRule K K) : Prop :=
  ∃ h : MvPolynomial (Fin 4) K, h ≠ 0 ∧
    ∀ α : Fin 4 → K, eval α h ≠ 0 → GenericAgreeS (paramSystem P α)

/-- Polynomial parametric 8-vertex rule assigning `c_S(α, β, γ) ∈ K[α, β, γ]` to each `S ⊆ Fin 8`. -/
abbrev PolyParamRule (K : Type*) [CommSemiring K] := Finset (Fin 8) → MvPolynomial (Fin 3) K

/-- Pointwise evaluation of a `PolyParamRule` at parameters `(a, b, d)` and vertices `f`. -/
noncomputable def polyParamRuleEval {K : Type*} [Field K] (c : PolyParamRule K) : ParamRule K K :=
  fun a b d f ↦ ∑ S : Finset (Fin 8), eval ![a, b, d] (c S) * ∏ v ∈ S, f v

/-! ## Explicit cube families (identical to `Challenge.lean`) -/

section Families

variable {K : Type*} [Field K]

/-- Bilinear Miwa equation `c₁ X₀ X₇ + c₂ X₁ X₆ + c₃ X₂ X₅ + c₄ X₃ X₄`. -/
def miwa (c₁ c₂ c₃ c₄ : K) (f : Fin 8 → K) : K :=
  c₁ * f 0 * f 7 + c₂ * f 1 * f 6 + c₃ * f 2 * f 5 + c₄ * f 3 * f 4

/-- General eight-face bilinear Miwa system (unit `X₀ X₇` coefficient on each facet). -/
def miwa8FaceSystem (aL bL cL aU bU cU : Fin 4 → K) : FaceSystem K where
  lower ℓ := miwa 1 (aL ℓ) (bL ℓ) (cL ℓ)
  upper i := miwa 1 (aU i) (bU i) (cU i)

/-- Exact 10-dimensional cocycle-gauge factorization of all 24 eight-face Miwa coefficients. -/
def Miwa8Cocycle (aL bL cL aU bU cU : Fin 4 → K) : Prop :=
  ∃ (μL μU u₀ u₁ u₂ u₃ φ₀₁ φ₀₂ φ₀₃ φ₁₂ φ₁₃ φ₂₃ : K),
    μL ≠ 0 ∧ μU ≠ 0 ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₃ ≠ 0 ∧
    φ₀₁ ≠ 0 ∧ φ₀₂ ≠ 0 ∧ φ₀₃ ≠ 0 ∧ φ₁₂ ≠ 0 ∧ φ₁₃ ≠ 0 ∧ φ₂₃ ≠ 0 ∧
    aL 0 = μL * u₀ * φ₀₁ * φ₀₂ ∧ bL 0 = -μL * u₁ * φ₀₁ * φ₁₂ ∧ cL 0 = μL * u₂ * φ₀₂ * φ₁₂ ∧
    aL 1 = μL * u₀ * φ₀₁ * φ₀₃ ∧ bL 1 = -μL * u₁ * φ₀₁ * φ₁₃ ∧ cL 1 = μL * u₃ * φ₀₃ * φ₁₃ ∧
    aL 2 = μL * u₀ * φ₀₂ * φ₀₃ ∧ bL 2 = -μL * u₂ * φ₀₂ * φ₂₃ ∧ cL 2 = μL * u₃ * φ₀₃ * φ₂₃ ∧
    aL 3 = μL * u₁ * φ₁₂ * φ₁₃ ∧ bL 3 = -μL * u₂ * φ₁₂ * φ₂₃ ∧ cL 3 = μL * u₃ * φ₁₃ * φ₂₃ ∧
    aU 0 = μU * u₀⁻¹ * φ₁₂ * φ₁₃ ∧ bU 0 = -μU * u₀⁻¹ * φ₁₂ * φ₂₃ ∧ cU 0 = μU * u₀⁻¹ * φ₁₃ * φ₂₃ ∧
    aU 1 = μU * u₁⁻¹ * φ₀₂ * φ₀₃ ∧ bU 1 = -μU * u₁⁻¹ * φ₀₂ * φ₂₃ ∧ cU 1 = μU * u₁⁻¹ * φ₀₃ * φ₂₃ ∧
    aU 2 = μU * u₂⁻¹ * φ₀₁ * φ₀₃ ∧ bU 2 = -μU * u₂⁻¹ * φ₀₁ * φ₁₃ ∧ cU 2 = μU * u₂⁻¹ * φ₀₃ * φ₁₃ ∧
    aU 3 = μU * u₃⁻¹ * φ₀₁ * φ₀₂ ∧ bU 3 = -μU * u₃⁻¹ * φ₀₁ * φ₁₂ ∧ cU 3 = μU * u₃⁻¹ * φ₀₂ * φ₁₂

/-- Date–Jimbo–Miwa discrete BKP parametric rule. -/
def djmMiwa : ParamRule K K :=
  fun a b c ↦
    miwa ((a + b) * (a + c) * (b + c))
      (-((a - b) * (a - c) * (b + c)))
      ((a - b) * (b - c) * (a + c))
      (-((a - c) * (b - c) * (a + b)))

/-- Smooth-at-diagonal non-gauge parametric Miwa rule (`φ(u, v) = u + v`). -/
def smoothDiagMiwa : ParamRule K K :=
  fun a b c ↦
    miwa 1 ((a + b) * (a + c)) (-((a + b) * (b + c))) ((a + c) * (b + c))

/-- Basis forms of the 4-dimensional degree-≤ 2 `(-1, -1, -1)` reflection-antisymmetric space. -/
def deg2ReflNeg (c0 c1 c2 c3 : K) (f : Fin 8 → K) : K :=
  c0 * (f 0 - f 1 - f 2 - f 3 + f 4 + f 5 + f 6 - f 7) +
  c1 * (f 1 * f 2 - f 0 * f 4 - f 5 * f 6 + f 3 * f 7) +
  c2 * (f 1 * f 3 - f 0 * f 5 - f 4 * f 6 + f 2 * f 7) +
  c3 * (f 2 * f 3 - f 4 * f 5 - f 0 * f 6 + f 1 * f 7)

/-- Parametric rule in the degree-≤ 2 `(-1, -1, -1)` space. -/
def deg2ReflNegRule {A : Type*} (c0 c1 c2 c3 : A → A → A → K) : ParamRule A K :=
  fun a b c ↦ deg2ReflNeg (c0 a b c) (c1 a b c) (c2 a b c) (c3 a b c)

/-- The three 8-term `(ℤ/2)³`-orbits spanning the 3-dimensional `sBKP` support. -/
def sbkpE1 (f : Fin 8 → K) : K :=
  f 0 * f 1 * f 3 * f 4 - f 0 * f 1 * f 2 * f 5 - f 1 * f 2 * f 4 * f 6 + f 1 * f 3 * f 5 * f 6 +
  f 0 * f 2 * f 4 * f 7 - f 0 * f 3 * f 5 * f 7 - f 3 * f 4 * f 6 * f 7 + f 2 * f 5 * f 6 * f 7

def sbkpE2 (f : Fin 8 → K) : K :=
  f 0 * f 2 * f 3 * f 4 - f 1 * f 2 * f 4 * f 5 - f 0 * f 1 * f 2 * f 6 + f 2 * f 3 * f 5 * f 6 +
  f 0 * f 1 * f 4 * f 7 - f 3 * f 4 * f 5 * f 7 - f 0 * f 3 * f 6 * f 7 + f 1 * f 5 * f 6 * f 7

def sbkpE4 (f : Fin 8 → K) : K :=
  f 0 * f 2 * f 3 * f 5 - f 1 * f 3 * f 4 * f 5 - f 0 * f 1 * f 3 * f 6 + f 2 * f 3 * f 4 * f 6 +
  f 0 * f 1 * f 5 * f 7 - f 2 * f 4 * f 5 * f 7 - f 0 * f 2 * f 6 * f 7 + f 1 * f 4 * f 6 * f 7

/-- Parametric rule on the 3-dimensional `sBKP`-support space. -/
def sbkpSupportParamRule {A : Type*} (u v w : A → A → A → K) : ParamRule A K :=
  fun a b c f ↦ u a b c * sbkpE1 f + v a b c * sbkpE2 f + w a b c * sbkpE4 f

/-- Discrete Schwarzian BKP polynomial `sBKP = e₁ - e₂ + e₄`. -/
def schwarzianBKP (f : Fin 8 → K) : K :=
  (f 1 - f 3) * (f 2 - f 7) * (f 5 - f 4) * (f 6 - f 0) -
    (f 0 - f 5) * (f 4 - f 6) * (f 3 - f 2) * (f 7 - f 1)

/-- Homogeneous affine rank-one form `ℓ_{p, q, r}`. -/
def affRankOne (p q r : K) (f : Fin 8 → K) : K :=
  f 0 + p * f 1 + q * f 2 + r * f 3 + (p * q) * f 4 + (p * r) * f 5 + (q * r) * f 6 +
    (p * q * r) * f 7

/-- Homogeneous edge quadric `E(1, b, 0)`. -/
def edgeQuadHom (b : K) (f : Fin 8 → K) : K :=
  (f 0 + b * f 2) * (b * f 7 + f 5) - (f 1 + b * f 4) * (f 3 + b * f 6)

/-- Mixed-family 4-face system combining two affine rank-one faces with two edge-quadric faces. -/
def mixedAffEdgeSystem (p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃ : K) : FaceSystem K :=
  face4System ![affRankOne p₀ q₀ r₀, affRankOne p₁ q₁ r₁, edgeQuadHom b₂, edgeQuadHom b₃]

end Families

/-! ## Private Bridge Lemmas to `IntegrableSystems.CubeType` -/

/-! ## Literal untwisted normal forms and semantic admission -/

/-- The seven literal normal-form labels. -/
inductive FaceLabel where
  | A | T | M | E | X | B | S
  deriving DecidableEq

abbrev EightWord := Fin 4 → FaceLabel × FaceLabel
abbrev OppositeWord := Fin 4 → FaceLabel

def doubleWord (w : OppositeWord) : EightWord := fun i ↦ (w i, w i)

/-- Complementary quartic supports, using the fixed 35-index convention. -/
def support : Fin 35 → Finset (Fin 8) :=
  ![{0, 1, 2, 7},
    {0, 1, 3, 7},
    {0, 1, 4, 7},
    {0, 1, 5, 7},
    {0, 1, 6, 7},
    {0, 2, 3, 7},
    {0, 2, 4, 7},
    {0, 2, 5, 7},
    {0, 2, 6, 7},
    {0, 3, 4, 7},
    {0, 3, 5, 7},
    {0, 3, 6, 7},
    {0, 4, 5, 7},
    {0, 4, 6, 7},
    {0, 5, 6, 7},
    {1, 2, 3, 7},
    {1, 2, 4, 7},
    {1, 2, 5, 7},
    {1, 2, 6, 7},
    {1, 3, 4, 7},
    {1, 3, 5, 7},
    {1, 3, 6, 7},
    {1, 4, 5, 7},
    {1, 4, 6, 7},
    {1, 5, 6, 7},
    {2, 3, 4, 7},
    {2, 3, 5, 7},
    {2, 3, 6, 7},
    {2, 4, 5, 7},
    {2, 4, 6, 7},
    {2, 5, 6, 7},
    {3, 4, 5, 7},
    {3, 4, 6, 7},
    {3, 5, 6, 7},
    {4, 5, 6, 7}]

/-- The four complementary vertices, listed explicitly for computation. -/
def complement : Fin 35 → Finset (Fin 8) :=
  ![{3, 4, 5, 6},
    {2, 4, 5, 6},
    {2, 3, 5, 6},
    {2, 3, 4, 6},
    {2, 3, 4, 5},
    {1, 4, 5, 6},
    {1, 3, 5, 6},
    {1, 3, 4, 6},
    {1, 3, 4, 5},
    {1, 2, 5, 6},
    {1, 2, 4, 6},
    {1, 2, 4, 5},
    {1, 2, 3, 6},
    {1, 2, 3, 5},
    {1, 2, 3, 4},
    {0, 4, 5, 6},
    {0, 3, 5, 6},
    {0, 3, 4, 6},
    {0, 3, 4, 5},
    {0, 2, 5, 6},
    {0, 2, 4, 6},
    {0, 2, 4, 5},
    {0, 2, 3, 6},
    {0, 2, 3, 5},
    {0, 2, 3, 4},
    {0, 1, 5, 6},
    {0, 1, 4, 6},
    {0, 1, 4, 5},
    {0, 1, 3, 6},
    {0, 1, 3, 5},
    {0, 1, 3, 4},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 1, 2, 4},
    {0, 1, 2, 3}]

/-- Exactly the seven agreeing quartic supports. -/
def agreeingIndices : Finset (Fin 35) := {4, 7, 9, 15, 22, 29, 33}

noncomputable section UntwistedForms

variable {K : Type*} [Field K]

def evalP (P : MvPolynomial (Fin 8) K) : (Fin 8 → K) → K := fun f ↦ eval f P

def u0AffPoly (s p q r c : K) : MvPolynomial (Fin 8) K :=
  C s * (X 0 + C p * X 1 + C q * X 2 + C r * X 3 + C (p * q) * X 4 + C (p * r) * X 5 +
    C (q * r) * X 6 + C (p * q * r) * X 7) + C c

def u0EdgeQuad (a b c : K) : MvPolynomial (Fin 8) K :=
  (C a * X 0 + C b * X 2 + C c) * (C b * X 7 + C a * X 5 + C c) -
    (C a * X 1 + C b * X 4 + C c) * (C a * X 3 + C b * X 6 + C c)

def binomialPoly (i : Fin 35) (κ : K) : MvPolynomial (Fin 8) K :=
  (∏ j ∈ support i, X j) - C κ * ∏ j ∈ complement i, X j

/-- Literal forms, with every dependence parameter nonzero. -/
inductive NormalForm : FaceLabel → ((Fin 8 → K) → K) → Prop
  | affine (p q r : K) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
      NormalForm .A (evalP (u0AffPoly 1 p q r 0))
  | essential (p q r : K) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
      (he : (1+p)*(1+q)*(1+r) = 0) : NormalForm .T (evalP (u0AffPoly 1 p q r 1))
  | miwa (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : NormalForm .M (miwa a b (-b) b)
  | edge (b : K) (hb : b ≠ 0) : NormalForm .E (evalP (u0EdgeQuad 1 b 0))
  | exceptional : NormalForm .X (evalP (u0EdgeQuad (1 : K) (-1) 1))
  | binomial (i : Fin 35) (κ : K) (hi : i ∈ agreeingIndices) (hκ : κ ≠ 0) :
      NormalForm .B (evalP (binomialPoly i κ))
  | schwarzian : NormalForm .S (schwarzianBKP (K := K))

/-- Labels on lower and upper facets in increasing normal order. -/
def HasLabels (w : EightWord) (S : FaceSystem K) : Prop :=
  (∀ n, NormalForm (w n).1 (S.lower (oppFace n))) ∧
  ∀ n, NormalForm (w n).2 (S.upper n)

/-- Existence of a correctly labelled generically agreeing eight-face system. -/
def AdmitsEightFace (K : Type*) [Field K] (w : EightWord) : Prop :=
  ∃ S : FaceSystem K, HasLabels w S ∧ GenericAgreeS S

/-- Existence with equal opposite polynomials. -/
def AdmitsOppositeEqual (K : Type*) [Field K] (w : OppositeWord) : Prop :=
  ∃ Q : Fin 4 → (Fin 8 → K) → K,
    (∀ n, NormalForm (w n) (Q (oppFace n))) ∧ GenericAgreeS (face4System Q)

/-- Affinity separately in every vertex coordinate. -/
def MultiAffine (Q : (Fin 8 → K) → K) : Prop :=
  ∀ (f : Fin 8 → K) (i : Fin 8) (y : K),
    Q (update f i y) = Q (update f i 0) + y * (Q (update f i 1) - Q (update f i 0))

def FaceSystem.MultiAffine (S : FaceSystem K) : Prop :=
  (∀ ℓ, Boll3DChallenge.MultiAffine (S.lower ℓ)) ∧
    ∀ i, Boll3DChallenge.MultiAffine (S.upper i)

end UntwistedForms

section Bridge

open IntegrableSystems.CubeType

private def toLibInitial {K : Type*} (v : Initial K) : IntegrableSystems.CubeType.Initial K :=
  ⟨v.x, v.x₁, v.x₂, v.x₃, v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄⟩

private def toLibSystem {K : Type*} (S : FaceSystem K) : IntegrableSystems.CubeType.FaceSystem K :=
  ⟨S.lower, S.upper⟩

private theorem lowerFace_eq {K : Type*} [Field K] (v : Initial K) (ℓ : Fin 4) :
    v.lowerFace ℓ = (toLibInitial v).lowerFace ℓ := by
  fin_cases ℓ <;> rfl

private theorem lowerSolveS_eq {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) (ℓ : Fin 4) :
    v.lowerSolveS S ℓ = (toLibInitial v).lowerSolveS (toLibSystem S) ℓ := by
  simp only [Initial.lowerSolveS, IntegrableSystems.CubeType.Initial.lowerSolveS, lowerFace_eq]
  rfl

private theorem upperFaceS_eq {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) (i : Fin 4) :
    v.upperFaceS S i = (toLibInitial v).upperFaceS (toLibSystem S) i := by
  fin_cases i <;>
    simp only [Initial.upperFaceS, IntegrableSystems.CubeType.Initial.upperFaceS, lowerSolveS_eq] <;>
    rfl

private theorem eightSlopeRegularS_iff {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) :
    v.EightSlopeRegularS S ↔ (toLibInitial v).EightSlopeRegularS (toLibSystem S) := by
  constructor <;> rintro ⟨hL, hU⟩ <;> refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
  · simpa only [lowerFace_eq, slope, IntegrableSystems.CubeType.slope, toLibSystem] using hL ℓ
  · simpa only [upperFaceS_eq, slope, IntegrableSystems.CubeType.slope, toLibSystem] using hU i
  · simpa only [lowerFace_eq, slope, IntegrableSystems.CubeType.slope, toLibSystem] using hL ℓ
  · simpa only [upperFaceS_eq, slope, IntegrableSystems.CubeType.slope, toLibSystem] using hU i

private theorem agreeS_iff {K : Type*} [Field K] (S : FaceSystem K) (v : Initial K) :
    v.AgreeS S ↔ (toLibInitial v).AgreeS (toLibSystem S) := by
  simp only [Initial.AgreeS, IntegrableSystems.CubeType.Initial.AgreeS,
    Initial.topS, IntegrableSystems.CubeType.Initial.topS, upperFaceS_eq]
  rfl

private theorem genericAgreeS_iff {K : Type*} [Field K] (S : FaceSystem K) :
    GenericAgreeS S ↔ IntegrableSystems.CubeType.GenericAgreeS (toLibSystem S) := by
  simp only [GenericAgreeS, IntegrableSystems.CubeType.GenericAgreeS]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ forall_congr' fun z ↦
    imp_congr_right fun _ ↦ ?_
  exact and_congr (eightSlopeRegularS_iff S (initialOfCoords z)) (agreeS_iff S (initialOfCoords z))

private theorem paramSystem_toLib {A K : Type*} (P : ParamRule A K) (α : Fin 4 → A) :
    toLibSystem (paramSystem P α) = IntegrableSystems.CubeType.O2Param.paramSystem P α := rfl

private theorem paramGenericAgreeOn_iff {A K : Type*} [Field K]
    (U : (Fin 4 → A) → Prop) (P : ParamRule A K) :
    ParamGenericAgreeOn U P ↔ IntegrableSystems.CubeType.O2Param.ParamGenericAgreeOn U P := by
  simp only [ParamGenericAgreeOn, IntegrableSystems.CubeType.O2Param.ParamGenericAgreeOn,
    genericAgreeS_iff, paramSystem_toLib]

private theorem paramGenericAgree_iff {A K : Type*} [Field K] (P : ParamRule A K) :
    ParamGenericAgree P ↔ IntegrableSystems.CubeType.O2Param.ParamGenericAgree P := by
  simp only [ParamGenericAgree, IntegrableSystems.CubeType.O2Param.ParamGenericAgree,
    genericAgreeS_iff, paramSystem_toLib]

private theorem paramZariskiGenericAgree_iff {K : Type*} [Field K] (P : ParamRule K K) :
    ParamZariskiGenericAgree P ↔ IntegrableSystems.CubeType.O2Param.ParamZariskiGenericAgree P := by
  simp only [ParamZariskiGenericAgree, IntegrableSystems.CubeType.O2Param.ParamZariskiGenericAgree,
    genericAgreeS_iff, paramSystem_toLib]

private theorem polyParamRuleEval_eq {K : Type*} [Field K] (c : PolyParamRule K) :
    polyParamRuleEval c =
      IntegrableSystems.CubeType.O2Param.evalParamPoly
        (IntegrableSystems.CubeType.O2Param.polyParamEval c) := by
  funext a b d f
  simp only [polyParamRuleEval, IntegrableSystems.CubeType.O2Param.evalParamPoly,
    IntegrableSystems.CubeType.O2Param.polyParamEval, IntegrableSystems.CubeType.evalP,
    map_sum, map_mul, map_prod, eval_C, eval_X]

private theorem smoothDiagMiwa_eq {K : Type*} [Field K] :
    (smoothDiagMiwa (K := K)) = IntegrableSystems.CubeType.O2Param.smoothDiagMiwa := by
  funext a b c f
  simp only [smoothDiagMiwa, IntegrableSystems.CubeType.O2Param.smoothDiagMiwa,
    IntegrableSystems.CubeType.O2Param.cocycleMiwa, miwa, IntegrableSystems.CubeType.miwa]
  ring

private theorem affRankOne_eq {K : Type*} [Field K] (p q r : K) :
    affRankOne p q r = IntegrableSystems.CubeType.evalP
      (IntegrableSystems.CubeType.u0AffPoly 1 p q r 0) := by
  funext f
  simp only [affRankOne, IntegrableSystems.CubeType.evalP, IntegrableSystems.CubeType.u0AffPoly, map_add, map_mul, eval_C, eval_X]
  ring

private theorem edgeQuadHom_eq {K : Type*} [Field K] (b : K) :
    edgeQuadHom b = IntegrableSystems.CubeType.evalP
      (IntegrableSystems.CubeType.u0EdgeQuad 1 b 0) := by
  funext f
  simp only [edgeQuadHom, IntegrableSystems.CubeType.evalP, IntegrableSystems.CubeType.u0EdgeQuad, map_sub, map_add, map_mul, eval_C, eval_X]
  ring

private def labelEquiv : FaceLabel ≃ IntegrableSystems.CubeType.O2Face.FaceLabel where
  toFun
    | .A => .A | .T => .T | .M => .M | .E => .E | .X => .X | .B => .B | .S => .S
  invFun
    | .A => .A | .T => .T | .M => .M | .E => .E | .X => .X | .B => .B | .S => .S
  left_inv l := by cases l <;> rfl
  right_inv l := by cases l <;> rfl

private def eightWordEquiv : EightWord ≃ IntegrableSystems.CubeType.O2Face.Untwisted.EightWord :=
  Equiv.piCongrRight fun _ ↦ Equiv.prodCongr labelEquiv labelEquiv

private def oppositeWordEquiv :
    OppositeWord ≃ IntegrableSystems.CubeType.O2Face.Untwisted.OppositeWord :=
  Equiv.piCongrRight fun _ ↦ labelEquiv

private theorem normalForm_iff {K : Type*} [Field K] (l : FaceLabel) (Q : (Fin 8 → K) → K) :
    NormalForm l Q ↔ IntegrableSystems.CubeType.O2Face.Untwisted.NormalForm (labelEquiv l) Q := by
  cases l <;> constructor <;> intro h <;> cases h <;> constructor <;> assumption

private theorem admitsEightFace_iff {K : Type*} [Field K] (w : EightWord) :
    AdmitsEightFace K w ↔
      IntegrableSystems.CubeType.O2Face.Untwisted.AdmitsEightFace K (eightWordEquiv w) := by
  constructor
  · rintro ⟨S,hw,h⟩
    exact ⟨toLibSystem S,
      ⟨fun n ↦ (normalForm_iff _ _).mp (hw.1 n),
        fun n ↦ (normalForm_iff _ _).mp (hw.2 n)⟩, (genericAgreeS_iff S).mp h⟩
  · rintro ⟨S,hw,h⟩
    let T : FaceSystem K := ⟨S.lower,S.upper⟩
    exact ⟨T, ⟨fun n ↦ (normalForm_iff _ _).mpr (hw.1 n),
      fun n ↦ (normalForm_iff _ _).mpr (hw.2 n)⟩, (genericAgreeS_iff T).mpr h⟩

private theorem admitsOppositeEqual_iff {K : Type*} [Field K] (w : OppositeWord) :
    AdmitsOppositeEqual K w ↔
      IntegrableSystems.CubeType.O2Face.Untwisted.AdmitsOppositeEqual K (oppositeWordEquiv w) := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    exact ⟨Q, fun n ↦ (normalForm_iff _ _).mp (hQ n),
      (genericAgreeS_iff (face4System Q)).mp h⟩
  · rintro ⟨Q,hQ,h⟩
    exact ⟨Q, fun n ↦ (normalForm_iff _ _).mpr (hQ n),
      (genericAgreeS_iff (face4System Q)).mpr h⟩

end Bridge

/-! ## Flagship Theorem Proofs -/

/-- **Theorem 1 (Diagonal Specialization Bridge)**: over any infinite field `K`, if a polynomial
parametric 8-vertex rule is Zariski-generically 4D-consistent, then every diagonal specialization
`a = b = c` possessing an eight-slope regular initial datum is autonomously 4D-consistent. -/
theorem thm_diag_specialization_bridge {K : Type*} [Field K] [Infinite K] (c : PolyParamRule K)
    (hZ : ParamZariskiGenericAgree (polyParamRuleEval c)) (a : K)
    (hreg : ∃ v : Initial K, v.EightSlopeRegularS (FaceSystem.const (polyParamRuleEval c a a a))) :
    GenericAgreeS (FaceSystem.const (polyParamRuleEval c a a a)) := by
  rw [genericAgreeS_iff]
  change IntegrableSystems.CubeType.GenericAgreeS
    (IntegrableSystems.CubeType.FaceSystem.const (polyParamRuleEval c a a a))
  rw [IntegrableSystems.CubeType.genericAgreeS_const_iff, polyParamRuleEval_eq]
  rw [paramZariskiGenericAgree_iff, polyParamRuleEval_eq] at hZ
  obtain ⟨v, hv⟩ := hreg
  rw [eightSlopeRegularS_iff] at hv
  change (toLibInitial v).EightSlopeRegularS
    (IntegrableSystems.CubeType.FaceSystem.const (polyParamRuleEval c a a a)) at hv
  rw [IntegrableSystems.CubeType.eightSlopeRegularS_const_iff, polyParamRuleEval_eq] at hv
  exact IntegrableSystems.CubeType.O2Param.paramPoly_diag_specialization_genericAgree_of_regular
    c hZ a ⟨toLibInitial v, hv⟩

/-- **Theorem 2 (Eight-Face Bilinear Miwa 2-Cocycle Theorem)**: over any infinite field `K`,
an eight-face bilinear Miwa system with all 24 coefficients nonzero is 4D-consistent if and only
if its coefficients admit the 10-dimensional cocycle-gauge factorization `Miwa8Cocycle`. -/
theorem thm_miwa8_cocycle {K : Type*} [Field K] [Infinite K] {aL bL cL aU bU cU : Fin 4 → K}
    (hnzL : ∀ f : Fin 4, aL f ≠ 0 ∧ bL f ≠ 0 ∧ cL f ≠ 0)
    (hnzU : ∀ f : Fin 4, aU f ≠ 0 ∧ bU f ≠ 0 ∧ cU f ≠ 0) :
    GenericAgreeS (miwa8FaceSystem aL bL cL aU bU cU) ↔ Miwa8Cocycle aL bL cL aU bU cU := by
  rw [genericAgreeS_iff]
  exact IntegrableSystems.CubeType.O2Face.miwa8FaceSystem_nonzero_iff_cocycle hnzL hnzU

/-- **Theorem 3 (Date–Jimbo–Miwa Discrete BKP, Theorem 3.1(iii))**: over any infinite field `K`,
`djmMiwa` is 4D-consistent for every parameter 4-tuple satisfying `α_i + α_j ≠ 0` (`i < j`). -/
theorem thm_djm_miwa {K : Type*} [Field K] [Infinite K] :
    ParamGenericAgreeOn (fun α : Fin 4 → K ↦ ∀ i j : Fin 4, i < j → α i + α j ≠ 0)
      (djmMiwa (K := K)) := by
  rw [paramGenericAgreeOn_iff]
  exact IntegrableSystems.CubeType.O2Param.djmMiwa_paramGenericAgreeOn

/-- **Theorem 4 (Smooth-at-Diagonal Non-Gauge Miwa Rule, Theorem 3.1(iii))**: over any infinite
field `K`, `smoothDiagMiwa` is unrestrictedly 4D-consistent on all of `K⁴`. -/
theorem thm_smooth_diag_miwa {K : Type*} [Field K] [Infinite K] :
    ParamGenericAgree (smoothDiagMiwa (K := K)) := by
  rw [paramGenericAgree_iff, smoothDiagMiwa_eq]
  exact IntegrableSystems.CubeType.O2Param.smoothDiagMiwa_paramGenericAgree

/-- **Theorem 5 (Degree-≤ 2 `(-1, -1, -1)` Parametric Rigidity)**: over any infinite field `K`
with `2 ≠ 0`, a parametric rule in the 4-dimensional degree-≤ 2 `(-1, -1, -1)` space with
nowhere-vanishing linear coefficient `c₀` is globally 4D-consistent iff `c₁ = c₂ = c₃ = 0`. -/
theorem thm_deg2_reflNeg_dichotomy {A K : Type*} [Field K] [Infinite K] (h2 : (2 : K) ≠ 0)
    {c0 c1 c2 c3 : A → A → A → K} (hc0 : ∀ a b c : A, c0 a b c ≠ 0) :
    ParamGenericAgree (deg2ReflNegRule c0 c1 c2 c3) ↔
      ∀ a b c : A, c1 a b c = 0 ∧ c2 a b c = 0 ∧ c3 a b c = 0 := by
  rw [paramGenericAgree_iff]
  exact IntegrableSystems.CubeType.O2Param.deg2ReflNegRule_paramGenericAgree_iff h2 hc0

/-- **Theorem 6 (Unconditional `sBKP`-Support Polynomial Parametric Rigidity)**: over any field
of characteristic zero, any Zariski-generically 4D-consistent polynomial parametric rule on the
3-dimensional `sBKP` support (with nonzero polynomial coefficients `u, v, w`) satisfies
`v = -u ∧ w = u`, i.e. is a scalar multiple of pure `sBKP` (without imposing `SL₂`-invariance). -/
theorem thm_sbkp_support_poly_rigid {K : Type*} [Field K] [CharZero K]
    {u v w : MvPolynomial (Fin 3) K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hZ : ParamZariskiGenericAgree
      (sbkpSupportParamRule (fun a b c ↦ eval ![a, b, c] u)
        (fun a b c ↦ eval ![a, b, c] v) (fun a b c ↦ eval ![a, b, c] w))) :
    v = -u ∧ w = u := by
  rw [paramZariskiGenericAgree_iff] at hZ
  exact IntegrableSystems.CubeType.O2Param.sbkpSupport_polyParam_rigid hu hv hw hZ

/-- **Theorem 7 (Signed-Graph Rainbow-Tree Theorem)**: for a nonempty subset `S ⊆ (Fin n → ZMod 2)`
connected by edges in a direction set `D ⊆ Fin n` where every direction in `D` is realized,
`|D| + 1 ≤ |S|`, with equality if and only if `S` is affinely independent over `ZMod 2`. -/
theorem thm_signed_graph_rainbow_tree {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (D : Finset (Fin n)) (hS : S.Nonempty)
    (hconnected : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen
      (fun a b : Fin n → ZMod 2 => ∃ d ∈ D,
        a - b = (Pi.single d (1 : ZMod 2) : Fin n → ZMod 2)) u v)
    (hedge : ∀ d ∈ D, ∃ u ∈ S, ∃ v ∈ S,
      u - v = (Pi.single d (1 : ZMod 2) : Fin n → ZMod 2)) :
    D.card + 1 ≤ S.card ∧
      (S.card = D.card + 1 ↔ AffineIndependent (ZMod 2) (fun s : S => s.val)) :=
  IntegrableSystems.Classification.O2Face.SignedGraphW8.Affine.connected_card_bound_and_eq_iff
    S D hS hconnected hedge

/-- **Theorem 8 (Mixed-Family `(Affine + EdgeQuad)` 3D Boll Law)**: over any infinite field `K`,
the mixed-family 4-face system placing two homogeneous affine rank-one rules and two homogeneous
edge quadrics on the facets of `{0, 1}⁴` is 4D-consistent iff `p₁ = p₀ ∧ q₁ = q₀ ∧ b₂ = r₀ ∧ b₃ = r₀`. -/
theorem thm_mixed_aff_edge {K : Type*} [Field K] [Infinite K] {p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃ : K}
    (hp₀ : p₀ ≠ 0) (hq₀ : q₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) (hr₁ : r₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) :
    GenericAgreeS (mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃) ↔
      p₁ = p₀ ∧ q₁ = q₀ ∧ b₂ = r₀ ∧ b₃ = r₀ := by
  rw [genericAgreeS_iff]
  have hsys : toLibSystem (mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃) =
      IntegrableSystems.CubeType.O2Face.mixedAffEdgeSystem p₀ q₀ r₀ p₁ q₁ r₁ b₂ b₃ := by
    unfold toLibSystem mixedAffEdgeSystem face4System
      IntegrableSystems.CubeType.O2Face.mixedAffEdgeSystem
      IntegrableSystems.CubeType.O2Face.face4System
    congr 1
    · funext ℓ; fin_cases ℓ <;> simp [affRankOne_eq, edgeQuadHom_eq]
    · funext i; fin_cases i <;> simp [oppFace, IntegrableSystems.CubeType.O2Param.oppFace,
        affRankOne_eq, edgeQuadHom_eq]
  rw [hsys]
  exact IntegrableSystems.CubeType.O2Face.mixedAffEdge_genericAgreeS_iff
    hp₀ hq₀ hr₀ hp₁ hq₁ hr₁ hb₂ hb₃

/-- **Theorem 9 (Mixed-Family `(sBKP + Miwa)` `AABB` Obstruction)**: over any field of
characteristic zero, the 4-face system placing `sBKP` on two facets and `miwa 1 1 (-1) 1` on the
other two facets is not 4D-consistent. -/
theorem thm_mixed_sbkp_miwa_obstruction {K : Type*} [Field K] [CharZero K] :
    ¬ GenericAgreeS (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
      miwa 1 1 (-1) 1, miwa 1 1 (-1) 1]) := by
  rw [genericAgreeS_iff]
  have hmiwa : miwa (1 : K) 1 (-1) 1 =
      IntegrableSystems.CubeType.evalP (IntegrableSystems.CubeType.u0MiwaPoly 1 1) := by
    funext f
    simp only [miwa, IntegrableSystems.CubeType.evalP, IntegrableSystems.CubeType.u0MiwaPoly,
      map_add, map_sub, map_mul, eval_C, eval_X]
    ring
  have hsys : toLibSystem (face4System ![schwarzianBKP (K := K), schwarzianBKP (K := K),
        miwa 1 1 (-1) 1, miwa 1 1 (-1) 1]) =
      IntegrableSystems.CubeType.O2Face.face4System
        ![IntegrableSystems.CubeType.schwarzianBKP (K := K),
          IntegrableSystems.CubeType.schwarzianBKP (K := K),
          IntegrableSystems.CubeType.evalP (IntegrableSystems.CubeType.u0MiwaPoly 1 1),
          IntegrableSystems.CubeType.evalP (IntegrableSystems.CubeType.u0MiwaPoly 1 1)] := by
    unfold toLibSystem face4System IntegrableSystems.CubeType.O2Face.face4System
    congr 1
    · funext ℓ; fin_cases ℓ <;> simp [hmiwa] <;> rfl
    · funext i; fin_cases i <;> simp [oppFace, IntegrableSystems.CubeType.O2Param.oppFace, hmiwa] <;> rfl
  rw [hsys]
  exact IntegrableSystems.CubeType.O2Face.not_genericAgreeS_mixed_sbkp_miwa_AABB (K := K)

/-- **Theorem 10 (Exact Untwisted Eight-Face Census)**: exactly 165 literal
normal-form words admit a generically agreeing system over a characteristic-zero field. -/
theorem thm_untwisted_eightFace_exact_census {K : Type*} [Field K] [CharZero K] :
    Nat.card {w : EightWord // AdmitsEightFace K w} = 165 := by
  have e := Equiv.subtypeEquiv eightWordEquiv (admitsEightFace_iff (K := K))
  exact (Nat.card_congr e).trans
    (IntegrableSystems.CubeType.O2Face.admitsEightFace_card (K := K))

/-- **Theorem 11 (Exact Opposite-Equal Census)**: exactly 39 literal words admit
generic agreement with equal opposite polynomials. -/
theorem thm_untwisted_oppositeEqual_exact_census {K : Type*} [Field K] [CharZero K] :
    Nat.card {w : OppositeWord // AdmitsOppositeEqual K w} = 39 := by
  have e := Equiv.subtypeEquiv oppositeWordEquiv (admitsOppositeEqual_iff (K := K))
  exact (Nat.card_congr e).trans
    (IntegrableSystems.CubeType.O2Face.admitsOppositeEqual_card (K := K))

/-- **Theorem 12 (Vertex-Cap Remark)**: multiaffine upper faces capped at a common
vertex value agree generically whenever an eight-slope regular datum exists.
This explains the need for the literal normal-form guard in the census. -/
theorem thm_vertex_caps_genericAgreeS {K : Type*} [Field K] [Infinite K]
    {S : FaceSystem K} (hS : S.MultiAffine) (t : K) (A : Fin 4 → (Fin 8 → K) → K)
    (hU : ∀ i f, S.upper i f = A i (update f 7 0) * (f 7 - t))
    (hreg : ∃ z : Fin 11 → K, (initialOfCoords z).EightSlopeRegularS S) :
    GenericAgreeS S := by
  apply (genericAgreeS_iff S).mpr
  have hs : (toLibSystem S).MultiAffine := hS
  apply IntegrableSystems.CubeType.O2Face.genericAgreeS_of_vertex_caps hs t A hU
  obtain ⟨z,hz⟩ := hreg
  have hr := (eightSlopeRegularS_iff S (initialOfCoords z)).mp hz
  have hn := (IntegrableSystems.CubeType.eval_regPolyS_ne_zero_iff hs z).mpr hr
  intro he
  exact hn (by rw [he, map_zero])

end Boll3DChallenge
