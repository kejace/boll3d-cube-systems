module

public import IntegrableSystems.Examples.MultiplicativeMixedDifference
public import IntegrableSystems.Cube.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Algebra.MvPolynomial.Funext
public import IntegrableSystems.Classification.SchwarzianBKP.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The BHCC specification

This file encodes the owner's specification decisions of 2026-10-19
(`docs/bhcc-specification-decisions.md`) for Bobenko's higher-dimensional cube-consistency
problem: the group `G = GL₂(K) × GL₂(K)` of independent Möbius maps on the even and odd
sublattices acting on lattice systems; admissibility as unique solvability at every vertex on a
nonempty generic domain; consistency on the ten `4`-faces of the `5`-cube through
`Cube.ConsistentOn`; and the essential-dimension clause E1-edge ∧ E3-core, with E3-strict as an
optional flag.

The E1/E3 clauses quantify over each component `b` of the image system separately, which is
stronger than a lattice-level statement (the image of an autonomous system is 2-periodic in
general).

Specification amendment (iter 917, `docs/bhcc-specification-decisions.md` §3a): "on a nonempty
Zariski-open set" means generic in the pole-free transformed solution locus. A lift's clause (L1)
is `GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b)`; E3-strict only quantifies over such `h`;
E3-core tests linearity on the transported domain `TransDomain A γ b`. The iter-916 lift is kept
as `PotentialLiftNaive`, with the regression theorems `potentialLiftNaive_collapse`,
`not_potentialLift_false`, `e1Edge_of_solLocus_empty`, `e1Edge_one`, `not_genericIn_of_disjoint`
and `not_genericIn_mul_X`. The bridge `e3Core_of_e3Strict` takes an explicit hypothesis on `A`.

Acceptance test: both owner controls fail E1-edge with genuine lifts — the linear rank-one family
over every field (`not_e1Edge_linearRankOne`), the multiplicative mixed difference over every
infinite field (`not_e1Edge_mmd`, via `mmd_torus_genericIn`). Over every infinite field the
multiplicative control passes admissibility, consistency (`mmd_admissibleData`,
`mmd_consistent5`) and E3-core (`mmd_e3Core`), so it fails exactly at E1-edge
(`not_isBHCC_mmd`). The finite-field case of the multiplicative control is not decided.

Owner amendment §3b (2026-10-20): `Q` is a polynomial `P` that is absolutely irreducible
(`AbsIrreducible`: irreducible after `MvPolynomial.map` to `AlgebraicClosure K`), and the admissible
domain is generic in the solution locus. The specification is `IsBHCCPoly` / `IsBHCCStrictPoly`
on polynomials. The predicates before §3b are kept as regression objects `IsBHCCUnrepaired` /
`IsBHCCStrictUnrepaired` (deprecated aliases `IsBHCC`, `IsBHCCStrict`). Regression: products of
nonconstant polynomials are not absolutely irreducible (`not_absIrreducible_mul`), so every facet
lift fails the repaired specification (`not_isBHCCPoly_facetLift`), in particular the lifted
Schwarzian BKP equation (`not_isBHCCPoly_sbkpLift`). Both controls still fail
(`not_isBHCCPoly_linearRankOne`, `not_isBHCCPoly_mmd`).

Nothing in this file is a BHCC solution. A positive claim must prove `IsBHCCPoly` (or
`IsBHCCStrictPoly`) and state its flags.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube

/-! ## Möbius maps on values -/

section Mobius

variable {K : Type*} [Field K]

/-- The Möbius map `x ↦ (a x + b) / (c x + d)` of `g = [[a, b], [c, d]] ∈ GL₂(K)` on finite
values (owner specification; uses Mathlib's `GL (Fin 2) K`). -/
def mob (g : GL (Fin 2) K) (x : K) : K := (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)

/-- `x` is a non-pole of `g`: the denominator `c x + d` does not vanish. -/
def NonPole (g : GL (Fin 2) K) (x : K) : Prop := g 1 0 * x + g 1 1 ≠ 0

/-- On non-poles, `mob` agrees with Mathlib's action of `GL₂(K)` on `OnePoint K`. -/
theorem mob_smul [DecidableEq K] {g : GL (Fin 2) K} {x : K} (hx : NonPole g x) :
    g • (x : OnePoint K) = ((mob g x : K) : OnePoint K) := by
  have hx' : g 1 0 * x + g 1 1 ≠ 0 := hx
  simp [OnePoint.smul_some_eq_ite, hx', mob]

/-- The image of a non-pole of `g` is a non-pole of `g⁻¹`. -/
theorem nonPole_inv_mob {g : GL (Fin 2) K} {x : K} (hx : NonPole g x) :
    NonPole g⁻¹ (mob g x) := by
  classical
  intro hp
  have hp' : (g⁻¹ : GL (Fin 2) K) 1 0 * mob g x + (g⁻¹ : GL (Fin 2) K) 1 1 = 0 :=
    hp
  have h := congrArg (g⁻¹ • ·) (mob_smul hx)
  simp only [inv_smul_smul] at h
  rw [OnePoint.smul_some_eq_ite] at h
  simp only [hp', ↓reduceIte] at h
  exact OnePoint.coe_ne_infty x h

/-- `g⁻¹` undoes `g` on non-poles of `g`. -/
theorem mob_inv_mob {g : GL (Fin 2) K} {x : K} (hx : NonPole g x) :
    mob g⁻¹ (mob g x) = x := by
  classical
  have h := congrArg (g⁻¹ • ·) (mob_smul hx)
  simp only [inv_smul_smul] at h
  rw [mob_smul (nonPole_inv_mob hx)] at h
  exact (OnePoint.coe_injective h).symm

/-- The image of a non-pole of `g⁻¹` under `g⁻¹` is a non-pole of `g`. -/
theorem nonPole_mob_inv {g : GL (Fin 2) K} {x : K} (hx : NonPole g⁻¹ x) :
    NonPole g (mob g⁻¹ x) := by
  simpa using nonPole_inv_mob hx

/-- `g` undoes `g⁻¹` on non-poles of `g⁻¹`. -/
theorem mob_mob_inv {g : GL (Fin 2) K} {x : K} (hx : NonPole g⁻¹ x) :
    mob g (mob g⁻¹ x) = x := by
  simpa using mob_inv_mob hx

end Mobius

/-! ## The group on lattice systems -/

section Lattice

variable {K : Type*} [Field K] {N : ℕ}

/-- Lattice parity: `true` iff the coordinate sum of `n ∈ ℤ^N` is odd. -/
def parity (n : Fin N → ℤ) : Bool := decide (Odd (∑ i, n i))

/-- The group `G = GL₂(K) × GL₂(K)`: independent Möbius maps on the even and odd sublattices
(owner specification). -/
abbrev MobPair (K : Type*) [Field K] := GL (Fin 2) K × GL (Fin 2) K

/-- The component of `γ ∈ G` acting on sites of parity `b` (`false` even, `true` odd). -/
def component (γ : MobPair K) (b : Bool) : GL (Fin 2) K := if b then γ.2 else γ.1

/-- A lattice system: one `16`-point relation for `4`-cubes with even base point (`false`) and
one for odd base point (`true`). -/
abbrev LatticeSystem (K : Type*) := Bool → (Vertex 4 → K) → Prop

/-- The autonomous system of a `16`-point equation `Q`: the relation `Q f = 0` on every cube. -/
def autonomous (Q : (Vertex 4 → K) → K) : LatticeSystem K := fun _ f ↦ Q f = 0

/-- The lattice point of vertex `v` of the cube at base `n` spanned by directions `e`. -/
def cellPoint (n : Fin N → ℤ) (e : Fin 4 ↪o Fin N) (v : Vertex 4) : Fin N → ℤ :=
  n + ∑ k, if v k then Pi.single (e k) 1 else 0

/-- The cell field of a lattice field `u` on the `4`-cube at base `n` along directions `e`. -/
def cellField (u : (Fin N → ℤ) → K) (n : Fin N → ℤ) (e : Fin 4 ↪o Fin N) : Vertex 4 → K :=
  fun v ↦ u (cellPoint n e v)

/-- `u` solves the lattice system `S` on every `4`-cube of `ℤ^N`. -/
def Solves (S : LatticeSystem K) (u : (Fin N → ℤ) → K) : Prop :=
  ∀ n e, S (parity n) (cellField u n e)

/-- The action of `γ ∈ G` on lattice fields. -/
def act (γ : MobPair K) (u : (Fin N → ℤ) → K) : (Fin N → ℤ) → K :=
  fun n ↦ mob (component γ (parity n)) (u n)

/-- `u` is pole-free for `γ`: every value is a non-pole of the component at its site. -/
def PoleFree (γ : MobPair K) (u : (Fin N → ℤ) → K) : Prop :=
  ∀ n, NonPole (component γ (parity n)) (u n)

/-- Lattice parity of vertex `v` of a cube whose base point has parity `b`. -/
def vertexParity (b : Bool) (v : Vertex 4) : Bool := xor b (decide (Odd (weight v)))

/-- The image system `γ · S`: `(γ · S)(b, f) ↔ S(b, v ↦ μ_{g_v⁻¹}(f v))` with
`g_v = component γ (vertexParity b v)`. -/
def actSystem (γ : MobPair K) (S : LatticeSystem K) : LatticeSystem K :=
  fun b f ↦ S b fun v ↦ mob (component γ (vertexParity b v))⁻¹ (f v)

/-- `f` is locally pole-free for `(γ, b)`: each `f v` is a non-pole of `g_v⁻¹`. -/
def LocalPoleFree (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) : Prop :=
  ∀ v, NonPole (component γ (vertexParity b v))⁻¹ (f v)

private theorem sum_cellPoint (n : Fin N → ℤ) (e : Fin 4 ↪o Fin N) (v : Vertex 4) :
    ∑ i, cellPoint n e v i = ∑ i, n i + (weight v : ℤ) := by
  classical
  unfold cellPoint weight
  simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  have h1 : ∀ y, ∑ x, (if v y = true then Pi.single (e y) (1 : ℤ) else 0) x =
      if v y = true then 1 else 0 := fun y ↦ by split_ifs <;> simp
  simp [h1, Finset.sum_boole]

/-- The lattice parity of a cube vertex is the base parity corrected by the vertex weight. -/
theorem parity_cell (n : Fin N → ℤ) (e : Fin 4 ↪o Fin N) (v : Vertex 4) :
    parity (cellPoint n e v) = vertexParity (parity n) v := by
  unfold parity vertexParity
  rw [sum_cellPoint]
  by_cases ha : Odd (∑ i, n i) <;> by_cases hw : Odd (weight v) <;>
    simp [ha, hw, Int.odd_add, Int.odd_coe_nat, ← Int.not_odd_iff_even]

/-- The group acts on solutions: for pole-free `u`, `γ · u` solves `γ · S` iff `u` solves `S`. -/
theorem solves_act_iff (γ : MobPair K) (S : LatticeSystem K) (u : (Fin N → ℤ) → K)
    (hu : PoleFree γ u) : Solves (actSystem γ S) (act γ u) ↔ Solves S u := by
  have key : ∀ n e, (fun v ↦ mob (component γ (vertexParity (parity n) v))⁻¹
      (cellField (act γ u) n e v)) = cellField u n e := by
    intro n e
    funext v
    simp only [cellField, act]
    rw [← parity_cell n e v]
    exact mob_inv_mob (hu _)
  simp only [Solves, actSystem, key]

end Lattice

/-! ## Admissibility and consistency -/

section Admissible

variable {K : Type*} [Field K]

open MvPolynomial

/-- Unique solvability of `Q f = 0` at vertex `v` on the generic set of the witness polynomial
`g`: `g` does not involve the value at `v`, it is nonzero somewhere, and wherever it is nonzero
there is exactly one solving value at `v` (owner specification). -/
def UniquelySolvableAt (Q : (Vertex 4 → K) → K) (v : Vertex 4)
    (g : MvPolynomial (Vertex 4) K) : Prop :=
  (∀ f y, eval (Function.update f v y) g = eval f g) ∧ (∃ f, eval f g ≠ 0) ∧
    ∀ f, eval f g ≠ 0 → ∃! y, Q (Function.update f v y) = 0

/-- Admissible data for `Q`: a unique-solvability witness at every vertex. -/
structure AdmissibleData (Q : (Vertex 4 → K) → K) where
  /-- The witness polynomial at each vertex. -/
  witness : Vertex 4 → MvPolynomial (Vertex 4) K
  /-- Each witness certifies unique solvability at its vertex. -/
  solvable : ∀ v, UniquelySolvableAt Q v (witness v)

/-- The domain of admissible data: all witnesses are nonzero. -/
def AdmissibleData.Domain {Q : (Vertex 4 → K) → K} (A : AdmissibleData Q) :
    Set (Vertex 4 → K) :=
  {f | ∀ v, eval f (A.witness v) ≠ 0}

/-- The parameter-free cube equation `Q f = 0`. -/
def equation (Q : (Vertex 4 → K) → K) : Cube.Equation 4 Unit K := fun _ f ↦ Q f = 0

/-- Consistency on the ten `4`-faces of the `5`-cube on a nonempty principal generic set of
initial data (owner specification). -/
def Consistent5 (Q : (Vertex 4 → K) → K) : Prop :=
  ∃ h : MvPolynomial (InitialVertex 4) K, (∃ a, eval a h ≠ 0) ∧
    Cube.ConsistentOn (equation Q) fun _ a ↦ eval a h ≠ 0

end Admissible

/-! ## Essential dimension -/

section Essential

variable {K : Type*} [Field K]

open MvPolynomial

/-- The pull-back `v ↦ μ_{g_v⁻¹}(f_v)` with `g_v = component γ (vertexParity b v)`; the image
relation is `(γ · autonomous Q)(b, f) ↔ Q (pull γ b f) = 0` (definitionally). -/
def pull (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) : Vertex 4 → K :=
  fun v ↦ mob (component γ (vertexParity b v))⁻¹ (f v)

/-- The pole-free transformed solution locus `Z_{γ,b}(Q)`: locally pole-free `f` satisfying the
`b`-component of the image of the autonomous system (amendment of iter 917). -/
def SolLocus (Q : (Vertex 4 → K) → K) (γ : MobPair K) (b : Bool) : Set (Vertex 4 → K) :=
  {f | LocalPoleFree γ b f ∧ actSystem γ (autonomous Q) b f}

/-- The transported admissible domain `D^{γ,b}_A`: locally pole-free `f` whose pull-back lies in
the domain of `A` (the admissible domain of the image equation). -/
def TransDomain {Q : (Vertex 4 → K) → K} (A : AdmissibleData Q) (γ : MobPair K) (b : Bool) :
    Set (Vertex 4 → K) :=
  {f | LocalPoleFree γ b f ∧ pull γ b f ∈ A.Domain}

/-- `D` is generic in `Z`: `Z ∩ D` is nonempty, and every principal open set `{g ≠ 0}` meeting `Z`
meets `Z ∩ D` (density of `Z ∩ D` in `Z`, stated against principal open sets). -/
def GenericIn (D Z : Set (Vertex 4 → K)) : Prop :=
  (Z ∩ D).Nonempty ∧
    ∀ g : MvPolynomial (Vertex 4) K, (∃ f ∈ Z, eval f g ≠ 0) → ∃ f ∈ Z ∩ D, eval f g ≠ 0

/-- A generic subset meets the locus. -/
theorem GenericIn.nonempty {D Z : Set (Vertex 4 → K)} (h : GenericIn D Z) : (Z ∩ D).Nonempty :=
  h.1

/-- Genericity passes to larger sets. -/
theorem GenericIn.mono {D D' Z : Set (Vertex 4 → K)} (h : GenericIn D Z) (hD : D ⊆ D') :
    GenericIn D' Z := by
  refine ⟨h.1.mono (Set.inter_subset_inter_right Z hD), fun g hg ↦ ?_⟩
  obtain ⟨f, hf, hgf⟩ := h.2 g hg
  exact ⟨f, Set.inter_subset_inter_right Z hD hf, hgf⟩

/-- The whole space is generic in every nonempty set. -/
theorem genericIn_univ {Z : Set (Vertex 4 → K)} (hZ : Z.Nonempty) : GenericIn Set.univ Z := by
  refine ⟨by simpa using hZ, fun g ⟨f, hf, hgf⟩ ↦ ⟨f, ⟨hf, Set.mem_univ f⟩, hgf⟩⟩

/-- A set disjoint from the locus is not generic in it (E3-strict regression, iter 917). -/
theorem not_genericIn_of_disjoint {D Z : Set (Vertex 4 → K)} (h : Z ∩ D = ∅) :
    ¬ GenericIn D Z := fun hg ↦ hg.nonempty.ne_empty h

/-- A rational two-point function `p(x, y) / q(x, y)`. Restricting to rational functions is
essential: an arbitrary injective set map `K² → K` would make every `Q` a lift. -/
structure RatFun2 (K : Type*) [Field K] where
  /-- Numerator. -/
  num : MvPolynomial (Fin 2) K
  /-- Denominator. -/
  den : MvPolynomial (Fin 2) K

/-- Evaluation of a rational two-point function. -/
def RatFun2.eval (φ : RatFun2 K) (x y : K) : K :=
  MvPolynomial.eval ![x, y] φ.num / MvPolynomial.eval ![x, y] φ.den

/-- A rational two-point function is defined where its denominator does not vanish. -/
def RatFun2.Defined (φ : RatFun2 K) (x y : K) : Prop := MvPolynomial.eval ![x, y] φ.den ≠ 0

/-- The iter-916 potential lift, kept as a regression record: clause (L1) is only "some `f` has
`h(f) ≠ 0`". It collapses (`potentialLiftNaive_collapse`) and is used by no BHCC predicate. -/
def PotentialLiftNaive (Q : (Vertex 4 → K) → K) (i : Fin 4) (γ : MobPair K) (b : Bool)
    (φ : Vertex 3 → RatFun2 K) (R : (Vertex 3 → K) → Prop) (h : MvPolynomial (Vertex 4) K) :
    Prop :=
  (∃ f, eval f h ≠ 0) ∧ ∀ f, eval f h ≠ 0 →
    LocalPoleFree γ b f ∧
      (∀ w, (φ w).Defined (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w))) ∧
      (actSystem γ (autonomous Q) b f ↔
        R fun w ↦ (φ w).eval (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w)))

/-- A potential-ladder lift of `Q` along direction `i`: on a generic set `h ≠ 0` that is generic
in the solution locus `SolLocus Q γ b` (clause L1, amended iter 917), the `b`-component of the
image of the autonomous system under `γ` is a relation `R` of the eight edge potentials
`φ_w(f(lower end), f(upper end))` (owner specification, per component `b`). -/
def PotentialLift (Q : (Vertex 4 → K) → K) (i : Fin 4) (γ : MobPair K) (b : Bool)
    (φ : Vertex 3 → RatFun2 K) (R : (Vertex 3 → K) → Prop) (h : MvPolynomial (Vertex 4) K) :
    Prop :=
  GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b) ∧ ∀ f, eval f h ≠ 0 →
    LocalPoleFree γ b f ∧
      (∀ w, (φ w).Defined (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w))) ∧
      (actSystem γ (autonomous Q) b f ↔
        R fun w ↦ (φ w).eval (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w)))

/-- E1-edge: `Q` has no potential lift along any direction. -/
def E1Edge (Q : (Vertex 4 → K) → K) : Prop :=
  ∀ i γ b φ R h, ¬ PotentialLift Q i γ b φ R h

/-- `Q` is linear on `D` via `(γ, b, c₀, ℓ)` with `ℓ ≠ 0`: `D` has a locally pole-free point and on
locally pole-free points of `D` the `b`-component of the image system is `c₀ + ∑ ℓ_v f_v = 0`. -/
def LinearOn (Q : (Vertex 4 → K) → K) (γ : MobPair K) (b : Bool) (c₀ : K) (ℓ : Vertex 4 → K)
    (D : Set (Vertex 4 → K)) : Prop :=
  ℓ ≠ 0 ∧ (∃ f ∈ D, LocalPoleFree γ b f) ∧
    ∀ f ∈ D, LocalPoleFree γ b f → (actSystem γ (autonomous Q) b f ↔ c₀ + ∑ v, ℓ v * f v = 0)

/-- E3-core (amended iter 917): `Q` is not linear on the transported domain `TransDomain A γ b`
for any `(γ, b, c₀, ℓ)`. -/
def E3Core (Q : (Vertex 4 → K) → K) (A : AdmissibleData Q) : Prop :=
  ∀ γ b c₀ ℓ, ¬ LinearOn Q γ b c₀ ℓ (TransDomain A γ b)

/-- E3-strict (amended iter 917): `Q` is not linear on any principal open set `h ≠ 0` that is
generic in the solution locus `SolLocus Q γ b`. -/
def E3Strict (Q : (Vertex 4 → K) → K) : Prop :=
  ∀ γ b c₀ ℓ (h : MvPolynomial (Vertex 4) K), GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b) →
    ¬ LinearOn Q γ b c₀ ℓ {f | eval f h ≠ 0}

/-- The unrepaired BHCC predicate (core): admissible data, consistency on the `5`-cube, E1-edge and
E3-core. Since the owner amendment §3b (2026-10-20) this is a regression object: it lacks absolute
irreducibility and genericity of the admissible domain in the solution locus, and no BHCC claim may
be stated with it. The specification is `IsBHCCPoly`. -/
def IsBHCCUnrepaired (Q : (Vertex 4 → K) → K) : Prop :=
  ∃ A : AdmissibleData Q, Consistent5 Q ∧ E1Edge Q ∧ E3Core Q A

/-- The unrepaired strict BHCC predicate: `IsBHCCUnrepaired` together with E3-strict (regression
object since owner §3b; the specification is `IsBHCCStrictPoly`). -/
def IsBHCCStrictUnrepaired (Q : (Vertex 4 → K) → K) : Prop := IsBHCCUnrepaired Q ∧ E3Strict Q

/-- Deprecated name of `IsBHCCUnrepaired` (renamed after owner §3b). -/
@[deprecated IsBHCCUnrepaired (since := "2026-10-20")]
def IsBHCC (Q : (Vertex 4 → K) → K) : Prop := IsBHCCUnrepaired Q

set_option linter.deprecated false in
/-- Deprecated name of `IsBHCCStrictUnrepaired` (renamed after owner §3b); stated through the
deprecated `IsBHCC` so that `IsBHCCStrict Q ↔ IsBHCC Q` arguments keep typechecking. -/
@[deprecated IsBHCCStrictUnrepaired (since := "2026-10-20")]
def IsBHCCStrict (Q : (Vertex 4 → K) → K) : Prop := IsBHCC Q ∧ E3Strict Q

/-- A nonzero polynomial over an infinite field has a point where it does not vanish. -/
private theorem exists_eval_ne_zero [Infinite K] {σ : Type*} {p : MvPolynomial σ K}
    (hp : p ≠ 0) : ∃ x, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

/-- E3-strict implies E3-core for admissible data `A` whose transported domains each contain a
principal open set generic in the solution locus (explicit hypothesis; no field hypothesis). -/
theorem e3Core_of_e3Strict {Q : (Vertex 4 → K) → K} (hs : E3Strict Q) (A : AdmissibleData Q)
    (hA : ∀ γ b, ∃ h : MvPolynomial (Vertex 4) K,
      {f | eval f h ≠ 0} ⊆ TransDomain A γ b ∧ GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b)) :
    E3Core Q A := by
  intro γ b c₀ ℓ ⟨hℓ, _, hlin⟩
  obtain ⟨h, hsub, hgen⟩ := hA γ b
  obtain ⟨f, hfZ, hfU⟩ := hgen.nonempty
  exact hs γ b c₀ ℓ h hgen ⟨hℓ, ⟨f, hfU, hfZ.1⟩, fun f hf hp ↦ hlin f (hsub hf) hp⟩

/-- No potential lift has `R = False`: genericity (L1) supplies a point of the solution locus in
`U_h`, where the left side of (L2) holds (regression, iter 917). -/
theorem not_potentialLift_false (Q : (Vertex 4 → K) → K) (i : Fin 4) (γ : MobPair K) (b : Bool)
    (φ : Vertex 3 → RatFun2 K) (h : MvPolynomial (Vertex 4) K) :
    ¬ PotentialLift Q i γ b φ (fun _ ↦ False) h := by
  rintro ⟨hgen, hL2⟩
  obtain ⟨f, hfZ, hfU⟩ := hgen.nonempty
  exact ((hL2 f hfU).2.2.mp hfZ.2)

/-- If every solution locus is empty, `Q` satisfies E1-edge (regression, iter 917). -/
theorem e1Edge_of_solLocus_empty {Q : (Vertex 4 → K) → K}
    (hQ : ∀ γ b, SolLocus Q γ b = ∅) : E1Edge Q := by
  rintro i γ b φ R h ⟨hgen, -⟩
  obtain ⟨f, hfZ, -⟩ := hgen.nonempty
  rw [hQ γ b] at hfZ
  exact hfZ

/-- The constant equation `Q ≡ 1` satisfies E1-edge, so E1-edge does not reject every `Q` by
definition (regression, iter 917). -/
theorem e1Edge_one : E1Edge (fun _ : Vertex 4 → K ↦ (1 : K)) :=
  e1Edge_of_solLocus_empty fun _ _ ↦ Set.eq_empty_of_forall_notMem fun _ hf ↦
    one_ne_zero (α := K) hf.2

end Essential

/-! ## Acceptance test: the two controls fail E1-edge -/

section Controls

variable {K : Type*} [Field K]

open MvPolynomial

private theorem mob_one (x : K) : mob (1 : GL (Fin 2) K) x = x := by
  simp [mob]

private theorem nonPole_one (x : K) : NonPole (1 : GL (Fin 2) K) x := by
  simp [NonPole]

private theorem localPoleFree_one (b : Bool) (f : Vertex 4 → K) :
    LocalPoleFree (1 : MobPair K) b f := fun v ↦ by
  simpa [component, apply_ite] using nonPole_one (f v)

private theorem actSystem_one (Q : (Vertex 4 → K) → K) (b : Bool) (f : Vertex 4 → K) :
    actSystem (1 : MobPair K) (autonomous Q) b f ↔ Q f = 0 := by
  have : (fun v ↦ mob (component (1 : MobPair K) (vertexParity b v))⁻¹ (f v)) = f := by
    funext v
    have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
      unfold component; split_ifs <;> rfl
    rw [hc, inv_one, mob_one]
  simp only [actSystem, autonomous, this]

/-- With `γ = 1` the solution locus is the zero set of `Q`, for both parities. -/
theorem solLocus_one (Q : (Vertex 4 → K) → K) (b : Bool) :
    SolLocus Q 1 b = {f | Q f = 0} := by
  ext f
  simp only [SolLocus, Set.mem_ofPred_eq, actSystem_one, localPoleFree_one, true_and]

/-- The iter-916 lift collapses: every polynomial residual `eval p` with a nonvanishing point has
the naive lift with `γ = 1`, `φ_w = 0/1`, `R = False`, `h = p` (regression, iter 917). -/
theorem potentialLiftNaive_collapse (p : MvPolynomial (Vertex 4) K) (hp : ∃ f, eval f p ≠ 0) :
    PotentialLiftNaive (fun f ↦ eval f p) 0 1 false (fun _ ↦ ⟨0, 1⟩) (fun _ ↦ False) p :=
  ⟨hp, fun f hf ↦ ⟨localPoleFree_one false f, fun _ ↦ by simp [RatFun2.Defined],
    by rw [actSystem_one]; exact iff_of_false hf id⟩⟩

/-- The iter-916 refutation of E3-strict (`h = p X_v`, `γ = 1`) is no longer admissible: `U_h`
does not meet the solution locus, so it is not generic in it (regression, iter 917). -/
theorem not_genericIn_mul_X (p : MvPolynomial (Vertex 4) K) (v : Vertex 4) (b : Bool) :
    ¬ GenericIn {f | eval f (p * X v) ≠ 0} (SolLocus (fun f ↦ eval f p) 1 b) := by
  refine not_genericIn_of_disjoint (Set.eq_empty_of_forall_notMem fun f ⟨hZ, hU⟩ ↦ ?_)
  rw [solLocus_one] at hZ
  exact hU (by simp [Set.mem_ofPred_eq.mp hZ])

/-- The linear rank-one family `L_w(f) = ∑_v (∏_i w_i(v_i)) f_v` (owner control). -/
def linearRankOne (w : Fin 4 → Bool → K) (f : Vertex 4 → K) : K :=
  ∑ v : Vertex 4, (∏ i, w i (v i)) * f v

/-- The linear rank-one family has a potential lift along direction `0` with `γ = 1`, `b = false`,
`φ_u(x, y) = w₀(false) x + w₀(true) y`, `R` the rank-one relation in dimension three and `h = 1`. -/
theorem linearRankOne_potentialLift (w : Fin 4 → Bool → K) :
    PotentialLift (linearRankOne w) 0 1 false
      (fun _ ↦ ⟨C (w 0 false) * X 0 + C (w 0 true) * X 1, 1⟩)
      (fun y ↦ ∑ u : Vertex 3, (∏ j : Fin 3, w j.succ (u j)) * y u = 0) 1 := by
  have hgen : GenericIn {f : Vertex 4 → K | eval f 1 ≠ 0} (SolLocus (linearRankOne w) 1 false) :=
    (genericIn_univ ⟨0, by simp [solLocus_one, linearRankOne]⟩).mono fun f _ ↦ by simp
  refine ⟨hgen, fun f _ ↦ ⟨localPoleFree_one false f, fun _ ↦ by simp [RatFun2.Defined],
    ?_⟩⟩
  rw [actSystem_one]
  have hsplit : linearRankOne w f = ∑ u : Vertex 3, (∏ j : Fin 3, w j.succ (u j)) *
      (w 0 false * f (Fin.insertNth 0 false u) + w 0 true * f (Fin.insertNth 0 true u)) := by
    unfold linearRankOne
    rw [← (Fin.consEquiv fun _ : Fin 4 ↦ Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hp : ∀ b : Bool, ∏ x, w x ((Fin.cons b u : Vertex 4) x) =
        w 0 b * ∏ j : Fin 3, w j.succ (u j) :=
      fun b ↦ by rw [Fin.prod_univ_succ]; simp
    change (∏ x, w x ((Fin.cons true u : Vertex 4) x)) * f (Fin.cons true u) +
      (∏ x, w x ((Fin.cons false u : Vertex 4) x)) * f (Fin.cons false u) = _
    simp only [hp, Fin.insertNth_zero']
    ring
  simp [RatFun2.eval, hsplit]

/-- The linear rank-one family fails E1-edge. -/
theorem not_e1Edge_linearRankOne (w : Fin 4 → Bool → K) : ¬ E1Edge (linearRankOne w) :=
  fun h ↦ h _ _ _ _ _ _ (linearRankOne_potentialLift w)

/-- Over an infinite field, a polynomial nonzero at `f` is nonzero at some point `f + s • d` with
`s ≠ 0` of the line through `f` in direction `d` (restriction to a one-variable polynomial). -/
theorem exists_line_ne_zero [Infinite K] {σ : Type*} {g : MvPolynomial σ K} {f : σ → K}
    (d : σ → K) (hg : eval f g ≠ 0) : ∃ s : K, s ≠ 0 ∧ eval (f + s • d) g ≠ 0 := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Polynomial K, ∀ s, P.eval s = eval (f + s • d) g := by
    refine ⟨aeval (fun v ↦ Polynomial.C (f v) + Polynomial.C (d v) * Polynomial.X) g, fun s ↦ ?_⟩
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      ← MvPolynomial.coe_aeval_eq_eval]
    have : (fun v ↦ (Polynomial.aeval s) (Polynomial.C (f v) + Polynomial.C (d v) * Polynomial.X))
        = f + s • d := by
      funext v
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [this]
    rfl
  have hP0 : P ≠ 0 := fun h ↦ hg (by simpa [h] using (hP 0).symm)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hP0,
    Polynomial.IsRoot.def] at hs
  exact ⟨s, hs.1, hP s ▸ hs.2⟩

private theorem mem_torus (f : Vertex 4 → K) :
    eval f (∏ v, X v : MvPolynomial (Vertex 4) K) ≠ 0 ↔ ∀ v, f v ≠ 0 := by
  simp [Finset.prod_ne_zero_iff]

/-- Over an infinite field the torus `∏_v X_v ≠ 0` is generic in the zero set of the
multiplicative residual (two-step line argument). -/
theorem mmd_torus_genericIn [Infinite K] :
    GenericIn {f | eval f (∏ v, X v : MvPolynomial (Vertex 4) K) ≠ 0}
      {f : Vertex 4 → K | MultiplicativeMixedDifference.residual f = 0} := by
  classical
  have hZ : ∀ x : Vertex 4 → K, x ∈ {f : Vertex 4 → K | MultiplicativeMixedDifference.residual f = 0}
      ↔ MultiplicativeMixedDifference.evenProd x = MultiplicativeMixedDifference.oddProd x :=
    fun x ↦ sub_eq_zero
  refine ⟨⟨1, (hZ 1).mpr (by simp [MultiplicativeMixedDifference.evenProd,
    MultiplicativeMixedDifference.oddProd]), (mem_torus 1).mpr fun _ ↦ one_ne_zero⟩,
    fun g ⟨f, hfZ, hgf⟩ ↦ ?_⟩
  by_cases hall : ∀ v, f v ≠ 0
  · exact ⟨f, ⟨hfZ, (mem_torus f).mpr hall⟩, hgf⟩
  push Not at hall
  obtain ⟨u, hu⟩ := hall
  have hEO : MultiplicativeMixedDifference.evenProd f = 0 ∧
      MultiplicativeMixedDifference.oddProd f = 0 := by
    have heq := (hZ f).mp hfZ
    by_cases hue : Even (weight u)
    · have : MultiplicativeMixedDifference.evenProd f = 0 :=
        Finset.prod_eq_zero ((MultiplicativeMixedDifference.mem_evens u).mpr hue) hu
      exact ⟨this, heq ▸ this⟩
    · have : MultiplicativeMixedDifference.oddProd f = 0 :=
        Finset.prod_eq_zero ((MultiplicativeMixedDifference.mem_odds u).mpr hue) hu
      exact ⟨heq.symm ▸ this, this⟩
  obtain ⟨e, he, hfe⟩ := Finset.prod_eq_zero_iff.mp hEO.1
  obtain ⟨o, ho, hfo⟩ := Finset.prod_eq_zero_iff.mp hEO.2
  have hevo : ∀ v, v ∈ MultiplicativeMixedDifference.evens 4 → v ≠ o := by
    rintro v hv rfl
    exact (MultiplicativeMixedDifference.mem_odds v).mp ho
      ((MultiplicativeMixedDifference.mem_evens v).mp hv)
  have hove : ∀ v, v ∈ MultiplicativeMixedDifference.odds 4 → v ≠ e := by
    rintro v hv rfl
    exact (MultiplicativeMixedDifference.mem_odds v).mp hv
      ((MultiplicativeMixedDifference.mem_evens v).mp he)
  have heo : e ≠ o := hevo e he
  -- Step 1: keep exactly one zero of each parity.
  set d : Vertex 4 → K := fun v ↦ if v ≠ e ∧ v ≠ o ∧ f v = 0 then 1 else 0 with hd
  obtain ⟨s, hs0, hgs⟩ := exists_line_ne_zero d hgf
  set f1 := f + s • d with hf1
  have hf1e : f1 e = 0 := by simp [hf1, hd, hfe]
  have hf1o : f1 o = 0 := by simp [hf1, hd, hfo]
  have hf1v : ∀ v, v ≠ e → v ≠ o → f1 v ≠ 0 := by
    intro v hve hvo
    by_cases hv : f v = 0
    · simp [hf1, hd, hve, hvo, hv, hs0]
    · simp [hf1, hd, hv]
  have hf1Z : f1 ∈ {f : Vertex 4 → K | MultiplicativeMixedDifference.residual f = 0} := by
    rw [hZ, MultiplicativeMixedDifference.evenProd, MultiplicativeMixedDifference.oddProd,
      Finset.prod_eq_zero he hf1e, Finset.prod_eq_zero ho hf1o]
  -- Step 2: leave the coordinate hyperplanes along a line inside the locus.
  set E' := ∏ v ∈ (MultiplicativeMixedDifference.evens 4).erase e, f1 v with hE'
  set O' := ∏ v ∈ (MultiplicativeMixedDifference.odds 4).erase o, f1 v with hO'
  have hE0 : E' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦
    hf1v v (Finset.ne_of_mem_erase hv) (hevo v (Finset.mem_of_mem_erase hv))
  have hO0 : O' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦
    hf1v v (hove v (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv)
  set c := O' / E' with hc
  have hc0 : c ≠ 0 := div_ne_zero hO0 hE0
  set d' : Vertex 4 → K := Pi.single e c + Pi.single o 1 with hd'
  have hd'e : d' e = c := by simp [hd', heo]
  have hd'o : d' o = 1 := by simp [hd', heo.symm]
  have hd'v : ∀ v, v ≠ e → v ≠ o → d' v = 0 := by
    intro v hve hvo
    simp [hd', hve, hvo]
  obtain ⟨t, ht0, hgt⟩ := exists_line_ne_zero d' hgs
  have hline : f1 + t • d' ∈
      {f : Vertex 4 → K | MultiplicativeMixedDifference.residual f = 0} := by
    rw [hZ, MultiplicativeMixedDifference.evenProd, MultiplicativeMixedDifference.oddProd,
      ← Finset.mul_prod_erase _ _ he, ← Finset.mul_prod_erase _ _ ho,
      Finset.prod_congr rfl fun v hv ↦ show (f1 + t • d') v = f1 v by
        simp [hd'v v (Finset.ne_of_mem_erase hv) (hevo v (Finset.mem_of_mem_erase hv))],
      Finset.prod_congr rfl fun v hv ↦ show (f1 + t • d') v = f1 v by
        simp [hd'v v (hove v (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv)]]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf1e, hf1o, hd'e, hd'o, ← hE', ← hO',
      hc]
    field_simp
    ring
  refine ⟨f1 + t • d', ⟨hline, (mem_torus _).mpr fun v ↦ ?_⟩, hgt⟩
  by_cases hve : v = e
  · subst hve
    simp [hf1e, hd'e, ht0, hc0]
  by_cases hvo : v = o
  · subst hvo
    simp [hf1o, hd'o, ht0]
  simpa [hd'v v hve hvo] using hf1v v hve hvo

/-- The multiplicative control has a potential lift along direction `0` with `γ = 1`, `b = false`,
`φ_u(x, y) = y / x`, `R` the `3`-cube residual relation and `h = ∏_v X_v`, over every infinite
field (L1 by `mmd_torus_genericIn`; L2 from
`MultiplicativeMixedDifference.equation_iff_ratio`). -/
theorem mmd_potentialLift [Infinite K] :
    PotentialLift (MultiplicativeMixedDifference.residual (K := K) (n := 4)) 0 1 false
      (fun _ ↦ ⟨X 1, X 0⟩) (fun y ↦ MultiplicativeMixedDifference.residual y = 0)
      (∏ v, X v) := by
  refine ⟨by rw [solLocus_one]; exact mmd_torus_genericIn, fun f hf ↦ ?_⟩
  have hf' : ∀ v, f v ≠ 0 := by
    simpa [Finset.prod_ne_zero_iff] using hf
  refine ⟨localPoleFree_one false f, fun _ ↦ by simp [RatFun2.Defined, hf'], ?_⟩
  rw [actSystem_one]
  refine (MultiplicativeMixedDifference.equation_iff_ratio f hf' 0 fun _ ↦ ()).trans ?_
  unfold MultiplicativeMixedDifference.ratio
  simp [MultiplicativeMixedDifference.equation, RatFun2.eval]

/-- The multiplicative control fails E1-edge. -/
theorem not_e1Edge_mmd [Infinite K] :
    ¬ E1Edge (MultiplicativeMixedDifference.residual (K := K) (n := 4)) :=
  fun h ↦ h _ _ _ _ _ _ mmd_potentialLift

/-- Admissible data for the multiplicative control: `g_v = ∏_{w ≠ v} X_w`. -/
noncomputable def mmd_admissibleData :
    AdmissibleData (MultiplicativeMixedDifference.residual (K := K) (n := 4)) where
  witness v := ∏ w ∈ Finset.univ.erase v, X w
  solvable v := by
    refine ⟨fun f y ↦ ?_, ⟨1, by simp⟩, fun f hf ↦ ?_⟩
    · simp only [map_prod, eval_X]
      exact Finset.prod_congr rfl fun w hw ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hw) _ _
    · have hne : ∀ w, w ≠ v → f w ≠ 0 := by
        intro w hw
        simp only [map_prod, eval_X, Finset.prod_ne_zero_iff] at hf
        exact hf w (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
      exact ⟨_, (MultiplicativeMixedDifference.residual_update_eq_zero_iff f v hne _).mpr rfl,
        fun y hy ↦ (MultiplicativeMixedDifference.residual_update_eq_zero_iff f v hne y).mp hy⟩

/-- The multiplicative control is consistent on the `5`-cube with `h = ∏_a X_a`
(from `MultiplicativeMixedDifference.consistent 4`). -/
theorem mmd_consistent5 :
    Consistent5 (MultiplicativeMixedDifference.residual (K := K) (n := 4)) := by
  refine ⟨∏ a, X a, ⟨1, by simp⟩, fun p a ha ↦ ?_⟩
  have ha' : ∀ v, a v ≠ 0 := by
    simpa [Finset.prod_ne_zero_iff] using ha
  exact MultiplicativeMixedDifference.consistent 4 p a ha'

/-- Over every infinite field the multiplicative control is not a BHCC solution; it passes
admissibility (`mmd_admissibleData`), consistency (`mmd_consistent5`) and E3-core (`mmd_e3Core`)
and fails exactly at E1-edge. -/
theorem not_isBHCC_mmd [Infinite K] :
    ¬ IsBHCCUnrepaired (MultiplicativeMixedDifference.residual (K := K) (n := 4)) :=
  fun ⟨_, _, he, _⟩ ↦ not_e1Edge_mmd he

/-! ## The multiplicative control satisfies E3-core -/

/-- The domain of `mmd_admissibleData` is the torus: all sixteen values nonzero. -/
theorem mem_mmd_domain_iff (f : Vertex 4 → K) :
    f ∈ (mmd_admissibleData (K := K)).Domain ↔ ∀ v, f v ≠ 0 := by
  simp only [AdmissibleData.Domain, mmd_admissibleData, Set.mem_ofPred_eq, map_prod, eval_X,
    Finset.prod_ne_zero_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h u
    obtain ⟨v, hv⟩ := exists_ne u
    exact h v u hv.symm
  · intro h _ w _
    exact h w

/-- Two value maps `μ₁` (even vertices) and `μ₂` (odd vertices) for which the multiplicative
residual is equivalent to one linear relation off a finite set `F ∋ 0` are affinely related off
`F`, over an infinite field. -/
theorem mmd_two_point [Infinite K] (F : Finset K) (hF : (0 : K) ∈ F) (μ₁ μ₂ : K → K) (c₀ : K)
    (ℓ : Vertex 4 → K)
    (hlin : ∀ x : Vertex 4 → K, (∀ v, x v ∉ F) →
      (MultiplicativeMixedDifference.residual x = 0 ↔
        c₀ + ∑ v, ℓ v * (if Even (weight v) then μ₁ (x v) else μ₂ (x v)) = 0)) :
    ∃ α β : K, ∀ s ∉ F, μ₂ s = α * μ₁ s + β := by
  classical
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset F
  have hr0 : r ≠ 0 := fun h0 ↦ hr (h0 ▸ hF)
  obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset (insert r F)
  rw [Finset.mem_insert, not_or] at hs₀
  set e : Vertex 4 := fun _ ↦ false with he_def
  set o : Vertex 4 := fun i ↦ decide (i = 0) with ho_def
  have he : Even (weight e) := by decide
  have ho : ¬ Even (weight o) := by decide
  have heo : e ≠ o := fun h ↦ ho (h ▸ he)
  set x : K → K → Vertex 4 → K :=
    fun s t ↦ Function.update (Function.update (fun _ ↦ r) e s) o t with hx_def
  have hxe : ∀ s t, x s t e = s := fun s t ↦ by simp [hx_def, heo]
  have hxo : ∀ s t, x s t o = t := fun s t ↦ by simp [hx_def]
  have hxv : ∀ s t v, v ≠ e → v ≠ o → x s t v = r := fun s t v h1 h2 ↦ by
    simp [hx_def, h1, h2]
  have hxF : ∀ s t, s ∉ F → t ∉ F → ∀ v, x s t v ∉ F := by
    intro s t hs ht v
    by_cases h1 : v = e
    · rw [h1, hxe]; exact hs
    by_cases h2 : v = o
    · rw [h2, hxo]; exact ht
    rw [hxv s t v h1 h2]; exact hr
  have hcard_e : (MultiplicativeMixedDifference.evens 4).card = 8 := by decide
  have hcard_o : (MultiplicativeMixedDifference.odds 4).card = 8 := by decide
  have hres : ∀ s t, MultiplicativeMixedDifference.residual (x s t) = (s - t) * r ^ 7 := by
    intro s t
    have hme : e ∈ MultiplicativeMixedDifference.evens 4 :=
      (MultiplicativeMixedDifference.mem_evens e).mpr he
    have hmo : o ∈ MultiplicativeMixedDifference.odds 4 :=
      (MultiplicativeMixedDifference.mem_odds o).mpr ho
    rw [MultiplicativeMixedDifference.residual, MultiplicativeMixedDifference.evenProd,
      MultiplicativeMixedDifference.oddProd, ← Finset.mul_prod_erase _ _ hme,
      ← Finset.mul_prod_erase _ _ hmo,
      Finset.prod_congr rfl fun v hv ↦ hxv s t v (Finset.ne_of_mem_erase hv) fun h ↦ ho
        (h ▸ (MultiplicativeMixedDifference.mem_evens v).mp (Finset.mem_of_mem_erase hv)),
      Finset.prod_congr rfl fun v hv ↦ hxv s t v (fun h ↦
        (MultiplicativeMixedDifference.mem_odds v).mp (Finset.mem_of_mem_erase hv) (h ▸ he))
        (Finset.ne_of_mem_erase hv),
      Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem hme,
      Finset.card_erase_of_mem hmo, hcard_e, hcard_o, hxe, hxo]
    ring
  have hsum : ∀ s t, c₀ + ∑ v, ℓ v * (if Even (weight v) then μ₁ (x s t v) else μ₂ (x s t v)) =
      (c₀ + ∑ v, ℓ v * (if Even (weight v) then μ₁ r else μ₂ r)) +
        (ℓ e * (μ₁ s - μ₁ r) + ℓ o * (μ₂ t - μ₂ r)) := by
    intro s t
    have hpt : ∀ v, ℓ v * (if Even (weight v) then μ₁ (x s t v) else μ₂ (x s t v)) =
        ℓ v * (if Even (weight v) then μ₁ r else μ₂ r) +
          ((if v = e then ℓ e * (μ₁ s - μ₁ r) else 0) +
            (if v = o then ℓ o * (μ₂ t - μ₂ r) else 0)) := by
      intro v
      by_cases h1 : v = e
      · rw [h1, hxe]
        simp only [he, ite_true, heo, ite_false]
        ring
      by_cases h2 : v = o
      · rw [h2, hxo]
        simp only [ho, ite_false, heo.symm, ite_true]
        ring
      simp [hxv s t v h1 h2, h1, h2]
    rw [Finset.sum_congr rfl fun v _ ↦ hpt v, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  have hA0 : c₀ + ∑ v, ℓ v * (if Even (weight v) then μ₁ r else μ₂ r) = 0 := by
    have h := (hlin (x r r) (hxF r r hr hr)).mp (by rw [hres]; ring)
    rw [hsum] at h
    simpa using h
  have hlo : ℓ o ≠ 0 := by
    intro h0
    have hne : MultiplicativeMixedDifference.residual (x r s₀) ≠ 0 := by
      rw [hres]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hs₀.1)) (pow_ne_zero _ hr0)
    apply hne
    rw [hlin (x r s₀) (hxF r s₀ hr hs₀.2), hsum, hA0, h0]
    ring
  refine ⟨-(ℓ e / ℓ o), μ₂ r + ℓ e / ℓ o * μ₁ r, fun s hs ↦ ?_⟩
  have h := (hlin (x s s) (hxF s s hs hs)).mp (by rw [hres]; ring)
  rw [hsum, hA0, zero_add] at h
  field_simp
  linear_combination h

private theorem nonPole_of_ne {g : GL (Fin 2) K} {x : K} (hx : x ≠ -(g 1 1) / g 1 0) :
    NonPole g x := by
  intro h
  by_cases hc : g 1 0 = 0
  · have hdet := g.det_ne_zero
    rw [Matrix.det_fin_two] at hdet
    rw [hc, zero_mul, zero_add] at h
    apply hdet
    rw [hc, h]
    ring
  · apply hx
    field_simp
    linear_combination h

/-- Over every infinite field the multiplicative control satisfies E3-core for
`mmd_admissibleData` (reduction to `MultiplicativeMixedDifference.not_mobiusLinearOn`). -/
theorem mmd_e3Core [Infinite K] :
    E3Core (MultiplicativeMixedDifference.residual (K := K) (n := 4)) mmd_admissibleData := by
  classical
  intro γ b c₀ ℓ ⟨_, _, hlin⟩
  set g₁ := component γ b with hg₁
  set g₂ := component γ (!b) with hg₂
  have hgv : ∀ v, component γ (vertexParity b v) = if Even (weight v) then g₁ else g₂ := by
    intro v
    by_cases hv : Even (weight v)
    · simp [vertexParity, hv, ← Nat.not_even_iff_odd, hg₁]
    · simp [vertexParity, hv, ← Nat.not_even_iff_odd, hg₂]
  set F : Finset K := {0, -(g₁ 1 1) / g₁ 1 0, -(g₂ 1 1) / g₂ 1 0} with hF
  have hF0 : (0 : K) ∈ F := by simp [hF]
  have hnp : ∀ v (y : K), y ∉ F → NonPole (component γ (vertexParity b v)) y := by
    intro v y hy
    simp only [hF, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [hgv]
    split_ifs
    · exact nonPole_of_ne hy.2.1
    · exact nonPole_of_ne hy.2.2
  have key : ∀ x : Vertex 4 → K, (∀ v, x v ∉ F) →
      (MultiplicativeMixedDifference.residual x = 0 ↔
        c₀ + ∑ v, ℓ v * (if Even (weight v) then mob g₁ (x v) else mob g₂ (x v)) = 0) := by
    intro x hx
    set f : Vertex 4 → K := fun v ↦ mob (component γ (vertexParity b v)) (x v) with hf_def
    have hpf : LocalPoleFree γ b f := fun v ↦ nonPole_inv_mob (hnp v _ (hx v))
    have hpull : pull γ b f = x := funext fun v ↦ mob_inv_mob (hnp v _ (hx v))
    have hdom : f ∈ TransDomain mmd_admissibleData γ b :=
      ⟨hpf, by rw [hpull, mem_mmd_domain_iff]; exact fun v h0 ↦ hx v (h0 ▸ hF0)⟩
    have h := hlin f hdom hpf
    have hf : ∀ v, f v = if Even (weight v) then mob g₁ (x v) else mob g₂ (x v) := by
      intro v
      simp only [hf_def, hgv]
      split_ifs <;> rfl
    rw [show actSystem γ (autonomous (MultiplicativeMixedDifference.residual (n := 4))) b f ↔
      MultiplicativeMixedDifference.residual (pull γ b f) = 0 from Iff.rfl, hpull] at h
    simpa only [hf] using h
  obtain ⟨α, β, hαβ⟩ := mmd_two_point F hF0 (mob g₁) (mob g₂) c₀ ℓ key
  apply MultiplicativeMixedDifference.not_mobiusLinearOn F
  refine ⟨g₁ 0 0, g₁ 0 1, g₁ 1 0, g₁ 1 1, ?_, c₀ + ∑ v, (if Even (weight v) then 0 else β * ℓ v),
    fun v ↦ if Even (weight v) then ℓ v else α * ℓ v, fun x hx ↦ ?_⟩
  · have hdet := g₁.det_ne_zero
    rwa [Matrix.det_fin_two] at hdet
  · rw [key x fun v ↦ (hx v).2.1]
    have hsum : c₀ + ∑ v, ℓ v * (if Even (weight v) then mob g₁ (x v) else mob g₂ (x v)) =
        c₀ + ∑ v, (if Even (weight v) then 0 else β * ℓ v) +
          ∑ v, (if Even (weight v) then ℓ v else α * ℓ v) *
            ((g₁ 0 0 * x v + g₁ 0 1) / (g₁ 1 0 * x v + g₁ 1 1)) := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs
      · simp [mob]
      · rw [hαβ _ (hx v).2.1]
        simp only [mob]
        ring
    rw [hsum]

end Controls

/-! ## The repaired specification (owner amendment §3b, 2026-10-20) -/

section Repaired

variable {K : Type*} [Field K]

open MvPolynomial

/-- The `16`-point equation `f ↦ eval f P` of a polynomial `P` (owner §3b: `Q` is a polynomial). -/
def polyFn (P : MvPolynomial (Vertex 4) K) : (Vertex 4 → K) → K := fun f ↦ eval f P

/-- `P` is absolutely irreducible: irreducible after extending the coefficients to
`AlgebraicClosure K` (owner §3b). -/
def AbsIrreducible {σ : Type*} (P : MvPolynomial σ K) : Prop :=
  Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P)

/-- The repaired BHCC predicate (core, owner §3b): `P` is absolutely irreducible and there are
admissible data for `polyFn P` whose domain is generic in the solution locus, with consistency on
the `5`-cube, E1-edge and E3-core. This is the specification; nothing in this file proves it for
any `P`. -/
def IsBHCCPoly (P : MvPolynomial (Vertex 4) K) : Prop :=
  AbsIrreducible P ∧ ∃ A : AdmissibleData (polyFn P),
    GenericIn A.Domain (SolLocus (polyFn P) 1 false) ∧
      Consistent5 (polyFn P) ∧ E1Edge (polyFn P) ∧ E3Core (polyFn P) A

/-- The repaired strict BHCC predicate: `IsBHCCPoly` together with E3-strict (owner §3b). -/
def IsBHCCStrictPoly (P : MvPolynomial (Vertex 4) K) : Prop :=
  IsBHCCPoly P ∧ E3Strict (polyFn P)

/-- The repaired predicate implies the unrepaired one (forget irreducibility and genericity). -/
theorem IsBHCCPoly.isBHCCUnrepaired {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    IsBHCCUnrepaired (polyFn P) :=
  let ⟨_, A, _, hc, he, h3⟩ := h
  ⟨A, hc, he, h3⟩

/-- The repaired strict predicate implies the unrepaired strict one. -/
theorem IsBHCCStrictPoly.isBHCCStrictUnrepaired {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCStrictPoly P) : IsBHCCStrictUnrepaired (polyFn P) :=
  ⟨h.1.isBHCCUnrepaired, h.2⟩

/-- The repaired predicate implies E1-edge. -/
theorem IsBHCCPoly.e1Edge {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    E1Edge (polyFn P) :=
  let ⟨_, _, _, _, he, _⟩ := h
  he

/-- Under the repaired predicate E3-core is tested on a domain containing a solution. -/
theorem IsBHCCPoly.exists_solution_mem_domain {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P) :
    ∃ A : AdmissibleData (polyFn P), Consistent5 (polyFn P) ∧ E1Edge (polyFn P) ∧
      E3Core (polyFn P) A ∧ ∃ f ∈ A.Domain, polyFn P f = 0 := by
  obtain ⟨_, A, hg, hc, he, h3⟩ := h
  obtain ⟨f, hfZ, hfA⟩ := hg.nonempty
  rw [solLocus_one] at hfZ
  exact ⟨A, hc, he, h3, f, hfA, hfZ⟩

/-! ### Products are not absolutely irreducible -/

/-- `P` is nonconstant as a function: it takes two different values (owner §3b regression). -/
def NonConst {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) : Prop :=
  ∃ x y : σ → R, eval x P ≠ eval y P

/-- A nonconstant polynomial over a field is not a unit. -/
theorem NonConst.not_isUnit {σ L : Type*} [Field L] {P : MvPolynomial σ L} (h : NonConst P) :
    ¬ IsUnit P := by
  rw [isUnit_iff_eq_C_of_isReduced]
  rintro ⟨r, -, rfl⟩
  obtain ⟨x, y, hxy⟩ := h
  simp at hxy

/-- Extending the coefficients to the algebraic closure keeps nonconstancy. -/
theorem NonConst.map {σ : Type*} {P : MvPolynomial σ K} (h : NonConst P) :
    NonConst (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P) := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨algebraMap K _ ∘ x, algebraMap K _ ∘ y, ?_⟩
  rw [← MvPolynomial.map_eval, ← MvPolynomial.map_eval]
  exact fun h ↦ hxy ((algebraMap K (AlgebraicClosure K)).injective h)

/-- Renaming the variables along an injection keeps nonconstancy. -/
theorem NonConst.rename {σ τ : Type*} {j : σ → τ} (hj : Function.Injective j)
    {P : MvPolynomial σ K} (h : NonConst P) : NonConst (MvPolynomial.rename j P) := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨Function.extend j x 0, Function.extend j y 0, ?_⟩
  have hx : Function.extend j x 0 ∘ j = x := funext fun a ↦ hj.extend_apply x 0 a
  have hy : Function.extend j y 0 ∘ j = y := funext fun a ↦ hj.extend_apply y 0 a
  rwa [eval_rename, eval_rename, hx, hy]

/-- A product of two nonconstant polynomials is not absolutely irreducible. -/
theorem not_absIrreducible_mul {σ : Type*} {F G : MvPolynomial σ K} (hF : NonConst F)
    (hG : NonConst G) : ¬ AbsIrreducible (F * G) := by
  intro h
  unfold AbsIrreducible at h
  rw [map_mul] at h
  rcases h.isUnit_or_isUnit rfl with h | h
  · exact hF.map.not_isUnit h
  · exact hG.map.not_isUnit h

/-! ### The facet-lift regression -/

/-- The facet lift `F(f|x₄=0) · G(f|x₄=1)` of two `3`-cube polynomials (owner §3b defect). -/
noncomputable def facetLift (F G : MvPolynomial (Vertex 3) K) : MvPolynomial (Vertex 4) K :=
  MvPolynomial.rename (fun w : Vertex 3 ↦ (Fin.insertNth 3 false w : Vertex 4)) F *
    MvPolynomial.rename (fun w : Vertex 3 ↦ (Fin.insertNth 3 true w : Vertex 4)) G

private theorem insertNth_three_injective (b : Bool) :
    Function.Injective fun w : Vertex 3 ↦ (Fin.insertNth 3 b w : Vertex 4) := by
  intro w w' h
  funext j
  simpa using congrFun h ((3 : Fin 4).succAbove j)

/-- A facet lift of two nonconstant polynomials is not absolutely irreducible (any field). -/
theorem not_absIrreducible_facetLift {F G : MvPolynomial (Vertex 3) K} (hF : NonConst F)
    (hG : NonConst G) : ¬ AbsIrreducible (facetLift F G) :=
  not_absIrreducible_mul (hF.rename (insertNth_three_injective false))
    (hG.rename (insertNth_three_injective true))

/-- A facet lift of two nonconstant polynomials fails the repaired specification. -/
theorem not_isBHCCPoly_facetLift {F G : MvPolynomial (Vertex 3) K} (hF : NonConst F)
    (hG : NonConst G) : ¬ IsBHCCPoly (facetLift F G) :=
  fun h ↦ not_absIrreducible_facetLift hF hG h.1

/-- A facet lift of two nonconstant polynomials fails the repaired strict specification. -/
theorem not_isBHCCStrictPoly_facetLift {F G : MvPolynomial (Vertex 3) K} (hF : NonConst F)
    (hG : NonConst G) : ¬ IsBHCCStrictPoly (facetLift F G) :=
  fun h ↦ not_isBHCCPoly_facetLift hF hG h.1

/-- The Schwarzian BKP polynomial on the `3`-cube, in the cube-type vertex order `enc3`. -/
noncomputable def sbkpPoly : MvPolynomial (Vertex 3) K :=
  CubeType.SchwarzianBKP.S8 (X (MultiplicativeMixedDifference.enc3 0))
    (X (MultiplicativeMixedDifference.enc3 1)) (X (MultiplicativeMixedDifference.enc3 2))
    (X (MultiplicativeMixedDifference.enc3 3)) (X (MultiplicativeMixedDifference.enc3 4))
    (X (MultiplicativeMixedDifference.enc3 5)) (X (MultiplicativeMixedDifference.enc3 6))
    (X (MultiplicativeMixedDifference.enc3 7))

/-- The Schwarzian BKP polynomial is nonconstant: `0` at the origin, `-1` at the point with
`f_{e₀} = f_{e₁} = f_{e₂} = f_{e₅} = 1` and the other values `0`. -/
theorem sbkpPoly_nonConst : NonConst (sbkpPoly (K := K)) := by
  classical
  refine ⟨0, fun w ↦ if w = MultiplicativeMixedDifference.enc3 0 ∨
    w = MultiplicativeMixedDifference.enc3 1 ∨ w = MultiplicativeMixedDifference.enc3 2 ∨
    w = MultiplicativeMixedDifference.enc3 5 then 1 else 0, ?_⟩
  simp [sbkpPoly, CubeType.SchwarzianBKP.S8, MultiplicativeMixedDifference.enc3]

/-- The lifted Schwarzian BKP equation `facetLift F sbkpPoly` (`F` nonconstant) is not absolutely
irreducible. -/
theorem not_absIrreducible_sbkpLift {F : MvPolynomial (Vertex 3) K} (hF : NonConst F) :
    ¬ AbsIrreducible (facetLift F sbkpPoly) :=
  not_absIrreducible_facetLift hF sbkpPoly_nonConst

/-- Owner regression (§3b): the lifted Schwarzian BKP equation fails the repaired specification. -/
theorem not_isBHCCPoly_sbkpLift {F : MvPolynomial (Vertex 3) K} (hF : NonConst F) :
    ¬ IsBHCCPoly (facetLift F sbkpPoly) :=
  not_isBHCCPoly_facetLift hF sbkpPoly_nonConst

/-- Owner regression (§3b), strict version. -/
theorem not_isBHCCStrictPoly_sbkpLift {F : MvPolynomial (Vertex 3) K} (hF : NonConst F) :
    ¬ IsBHCCStrictPoly (facetLift F sbkpPoly) :=
  not_isBHCCStrictPoly_facetLift hF sbkpPoly_nonConst

/-- Owner regression (§3b) for the lift of Schwarzian BKP on both facets. -/
theorem not_isBHCCPoly_sbkpLift_sbkp :
    ¬ IsBHCCPoly (facetLift (sbkpPoly (K := K)) sbkpPoly) :=
  not_isBHCCPoly_sbkpLift sbkpPoly_nonConst

/-! ### The owner controls under the repaired specification -/

/-- The linear rank-one control as a polynomial. -/
noncomputable def linearRankOnePoly (w : Fin 4 → Bool → K) : MvPolynomial (Vertex 4) K :=
  ∑ v : Vertex 4, C (∏ i, w i (v i)) * X v

/-- The multiplicative control as a polynomial: even product minus odd product. -/
noncomputable def mmdPoly : MvPolynomial (Vertex 4) K :=
  ∏ v ∈ MultiplicativeMixedDifference.evens 4, X v -
    ∏ v ∈ MultiplicativeMixedDifference.odds 4, X v

/-- The polynomial form evaluates to the linear rank-one control. -/
theorem polyFn_linearRankOnePoly (w : Fin 4 → Bool → K) :
    polyFn (linearRankOnePoly w) = linearRankOne w := by
  funext f
  simp [polyFn, linearRankOnePoly, linearRankOne]

/-- The polynomial form evaluates to the multiplicative control. -/
theorem polyFn_mmdPoly :
    polyFn (mmdPoly (K := K)) = MultiplicativeMixedDifference.residual (n := 4) := by
  funext f
  simp [polyFn, mmdPoly, MultiplicativeMixedDifference.residual,
    MultiplicativeMixedDifference.evenProd, MultiplicativeMixedDifference.oddProd]

/-- The linear rank-one control fails the repaired specification, over every field. -/
theorem not_isBHCCPoly_linearRankOne (w : Fin 4 → Bool → K) :
    ¬ IsBHCCPoly (linearRankOnePoly w) := fun h ↦
  not_e1Edge_linearRankOne w (polyFn_linearRankOnePoly w ▸ h.e1Edge)

/-- The multiplicative control fails the repaired specification, over every infinite field. -/
theorem not_isBHCCPoly_mmd [Infinite K] : ¬ IsBHCCPoly (mmdPoly (K := K)) := fun h ↦
  not_e1Edge_mmd (polyFn_mmdPoly (K := K) ▸ h.e1Edge)

/-! ### Multiaffine factors have disjoint variables -/

/-- The two factors of a multiaffine polynomial over a domain involve disjoint sets of variables
(first step of a finite irreducibility test for multiaffine candidates, owner §3b). -/
theorem disjoint_vars_of_mul_eq {σ R : Type*} [CommRing R] [IsDomain R]
    {f g h : MvPolynomial σ R} (hfgh : f = g * h) (hma : ∀ i, f.degreeOf i ≤ 1) :
    Disjoint (MvPolynomial.vars g) (MvPolynomial.vars h) := by
  classical
  by_cases hg : g = 0
  · simp [hg]
  by_cases hh : h = 0
  · simp [hh]
  rw [Finset.disjoint_left]
  intro i hgi hhi
  rw [mem_vars_iff_degreeOf_ne_zero] at hgi hhi
  have := hma i
  rw [hfgh, degreeOf_mul_eq hg hh] at this
  omega

end Repaired

end IntegrableSystems.BHCC
