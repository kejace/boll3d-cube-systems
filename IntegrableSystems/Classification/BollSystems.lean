module

public import IntegrableSystems.Classification.CubeTypeN2Squares
public import IntegrableSystems.Classification.MultiaffineInterpolation

/-!
# Boll's face systems: setting, the single-equation bridge and a descent counterexample

Blueprint chapter `Classification_BollSystems`.

* `BollQuad`, `BollSystem`, `q4Slope`, `q4Solve`, `BollSystem.Regular`, `BollSystem.Consistent`,
  `BollSystem.Tetrahedron`: Boll's setting (Boll 2010, §§2–3, system (4)), with the explicit
  six-slope regular domain in place of "arbitrary initial data". A datum `d : Fin 4 → K` is
  `(x; x₁, x₂, x₃)`; the cube vertices are `Fin 8` in the order
  `x, x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, x₁₂₃`, and the faces in Boll's argument order (last argument
  solved) are `A = (0,1,2,4)`, `B = (0,2,3,6)`, `C = (0,1,3,5)`, `Ā = (3,5,6,7)`,
  `B̄ = (1,4,5,7)`, `C̄ = (2,4,6,7)` (`bollFace`).
* `quadPull`, `mobPull4`, `BollSystem.pull`, `BollSystem.single`, `BollSystem.FaceEquiv`: the
  slotwise homogenized Möbius pullback, the common pullback, the action of `(Möb)⁸` and
  single-equation systems; `quadPull_scale`, `eval_mobPull4_const`.
* `bollSystem_of_quad`, `bollConsistent_iff_quadConsistentOn`: the single system of a quad
  equation is a Boll system, and its 3D consistency is consistency of the oriented quad rule on
  its nonempty six-slope regular domain.
* `bollDescent_faceEquiv`, `bollDescent_consistent`, `bollDescent_tetrahedron`,
  `bollDescent_not_common`: `p_λ = X₀X₁ - λX₂X₃`; a vertex scaling carries `single p₁` to a
  system face-equivalent to `single p_r`, both are consistent with the tetrahedron property, yet
  `p_r` is no scalar multiple of a slot permutation of a common Möbius pullback of `p₁` (`r ≠ 1`).
  So Boll's `(Möb)⁸` equivalence does not descend to common Möbius maps.
* `slotSlope`, `slotSolve`, `eval_update_affine`, `eval_update_eq_zero_iff`,
  `eval_q4_eq_zero_iff`: slotwise affinity of multi-affine polynomials.
* `BollSystem.flip_consistent`: Boll's flip (Theorem 3.5) for multi-affine systems, with the
  flipped data given as roots, a nonzero second-slot slope of `K`, and regularity of the
  recovered datum `(x; x₁, x₂, x₃)` as explicit hypotheses (irreducibility of `K` not needed).

Scope: setting, bridge and a counterexample to descent. No Boll list is transcribed and no quad
equation is classified; N2-CAC, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-! ## Setting -/

/-- Boll's quad-equation: an irreducible multi-affine polynomial in four variables. -/
def BollQuad (q : MvPolynomial (Fin 4) K) : Prop :=
  Irreducible q ∧ ∀ i, q.degreeOf i ≤ 1

/-- The slope of a four-variable polynomial in its last variable at `(a, b, c, ·)`. -/
def q4Slope (q : MvPolynomial (Fin 4) K) (a b c : K) : K :=
  MvPolynomial.eval ![a, b, c, 1] q - MvPolynomial.eval ![a, b, c, 0] q

/-- The solve of a four-variable polynomial for its last variable at `(a, b, c, ·)`. -/
def q4Solve (q : MvPolynomial (Fin 4) K) (a b c : K) : K :=
  -MvPolynomial.eval ![a, b, c, 0] q / q4Slope q a b c

/-- A Boll system (Boll 2010, system (4)): six four-variable polynomials on the faces of a cube,
read as `A(x,x₁,x₂,x₁₂)`, `B(x,x₂,x₃,x₂₃)`, `C(x,x₁,x₃,x₁₃)`, `Ā(x₃,x₁₃,x₂₃,x₁₂₃)`,
`B̄(x₁,x₁₂,x₁₃,x₁₂₃)`, `C̄(x₂,x₁₂,x₂₃,x₁₂₃)`. -/
structure BollSystem (K : Type*) [Field K] where
  /-- The face `A(x, x₁, x₂, x₁₂)`. -/
  A : MvPolynomial (Fin 4) K
  /-- The face `B(x, x₂, x₃, x₂₃)`. -/
  B : MvPolynomial (Fin 4) K
  /-- The face `C(x, x₁, x₃, x₁₃)`. -/
  C : MvPolynomial (Fin 4) K
  /-- The face `Ā(x₃, x₁₃, x₂₃, x₁₂₃)`. -/
  Ab : MvPolynomial (Fin 4) K
  /-- The face `B̄(x₁, x₁₂, x₁₃, x₁₂₃)`. -/
  Bb : MvPolynomial (Fin 4) K
  /-- The face `C̄(x₂, x₁₂, x₂₃, x₁₂₃)`. -/
  Cb : MvPolynomial (Fin 4) K

/-- The vertices of the six faces `A, B, C, Ā, B̄, C̄` in Boll's argument order, with the cube
vertices numbered `x, x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, x₁₂₃ = 0, …, 7`. -/
def bollFace : Fin 6 → Fin 4 → Fin 8 :=
  ![![0, 1, 2, 4], ![0, 2, 3, 6], ![0, 1, 3, 5], ![3, 5, 6, 7], ![1, 4, 5, 7], ![2, 4, 6, 7]]

namespace BollSystem

variable (S : BollSystem K)

/-- The six faces `A, B, C, Ā, B̄, C̄` as a family. -/
def face : Fin 6 → MvPolynomial (Fin 4) K := ![S.A, S.B, S.C, S.Ab, S.Bb, S.Cb]

/-- The system with the given six faces. -/
def ofFaces (f : Fin 6 → MvPolynomial (Fin 4) K) : BollSystem K :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩

@[simp] theorem face_ofFaces (f : Fin 6 → MvPolynomial (Fin 4) K) : (ofFaces f).face = f := by
  funext j
  fin_cases j <;> rfl

/-- `x₁₂` from `A(x, x₁, x₂, ·)`, for the datum `d = (x; x₁, x₂, x₃)`. -/
def x₁₂ (d : Fin 4 → K) : K := q4Solve S.A (d 0) (d 1) (d 2)
/-- `x₂₃` from `B(x, x₂, x₃, ·)`. -/
def x₂₃ (d : Fin 4 → K) : K := q4Solve S.B (d 0) (d 2) (d 3)
/-- `x₁₃` from `C(x, x₁, x₃, ·)`. -/
def x₁₃ (d : Fin 4 → K) : K := q4Solve S.C (d 0) (d 1) (d 3)
/-- `x₁₂₃` from `Ā(x₃, x₁₃, x₂₃, ·)`. -/
def topA (d : Fin 4 → K) : K := q4Solve S.Ab (d 3) (S.x₁₃ d) (S.x₂₃ d)
/-- `x₁₂₃` from `B̄(x₁, x₁₂, x₁₃, ·)`. -/
def topB (d : Fin 4 → K) : K := q4Solve S.Bb (d 1) (S.x₁₂ d) (S.x₁₃ d)
/-- `x₁₂₃` from `C̄(x₂, x₁₂, x₂₃, ·)`. -/
def topC (d : Fin 4 → K) : K := q4Solve S.Cb (d 2) (S.x₁₂ d) (S.x₂₃ d)

/-- The six slopes used to compute `x₁₂, x₂₃, x₁₃` and the three tops are nonzero. -/
def Regular (d : Fin 4 → K) : Prop :=
  q4Slope S.A (d 0) (d 1) (d 2) ≠ 0 ∧ q4Slope S.B (d 0) (d 2) (d 3) ≠ 0 ∧
    q4Slope S.C (d 0) (d 1) (d 3) ≠ 0 ∧ q4Slope S.Ab (d 3) (S.x₁₃ d) (S.x₂₃ d) ≠ 0 ∧
    q4Slope S.Bb (d 1) (S.x₁₂ d) (S.x₁₃ d) ≠ 0 ∧ q4Slope S.Cb (d 2) (S.x₁₂ d) (S.x₂₃ d) ≠ 0

/-- 3D consistency (project reading of Boll's "arbitrary initial data"): the regular domain is
nonempty and on it the three values of `x₁₂₃` from `Ā, B̄, C̄` coincide. -/
def Consistent : Prop :=
  (∃ d, S.Regular d) ∧ ∀ d, S.Regular d → S.topA d = S.topB d ∧ S.topB d = S.topC d

/-- The tetrahedron property on regular data: nonzero multi-affine `K, K̄` with
`K(x, x₁₂, x₁₃, x₂₃) = 0` and `K̄(x₁, x₂, x₃, x₁₂₃) = 0` (`x₁₂₃` read from `Ā`). -/
def Tetrahedron : Prop :=
  ∃ Kp Kb : MvPolynomial (Fin 4) K, Kp ≠ 0 ∧ Kb ≠ 0 ∧ (∀ i, Kp.degreeOf i ≤ 1) ∧
    (∀ i, Kb.degreeOf i ≤ 1) ∧ ∀ d, S.Regular d →
      MvPolynomial.eval ![d 0, S.x₁₂ d, S.x₁₃ d, S.x₂₃ d] Kp = 0 ∧
        MvPolynomial.eval ![d 1, d 2, d 3, S.topA d] Kb = 0

end BollSystem

/-! ## Möbius pullbacks -/

/-- The homogenized slotwise Möbius pullback `∑_S Q_S ∏_{i∈S}(uᵢXᵢ+vᵢ) ∏_{i∉S}(wᵢXᵢ+zᵢ)`,
with `μ i = (uᵢ, vᵢ, wᵢ, zᵢ)` and `Q_S` the squarefree coefficients of `Q`. -/
def quadPull (q : MvPolynomial (Fin 4) K) (μ : Fin 4 → K × K × K × K) :
    MvPolynomial (Fin 4) K :=
  ∑ S : Finset (Fin 4), MvPolynomial.C (q.coeff (Multiaffine.squarefreeExponent S)) *
    (∏ i ∈ S, (MvPolynomial.C (μ i).1 * MvPolynomial.X i + MvPolynomial.C (μ i).2.1)) *
    ∏ i ∈ Sᶜ, (MvPolynomial.C (μ i).2.2.1 * MvPolynomial.X i + MvPolynomial.C (μ i).2.2.2)

/-- The common Möbius pullback: the same map `(u, v, w, z)` in all four slots. -/
def mobPull4 (q : MvPolynomial (Fin 4) K) (u v w z : K) : MvPolynomial (Fin 4) K :=
  quadPull q fun _ ↦ (u, v, w, z)

namespace BollSystem

/-- The action of `(Möb)⁸`: each face is pulled back by the maps of its four vertices. -/
def pull (S : BollSystem K) (g : Fin 8 → K × K × K × K) : BollSystem K :=
  ofFaces fun j ↦ quadPull (S.face j) fun i ↦ g (bollFace j i)

/-- The single-equation system: all six faces equal to `q`. -/
def single (q : MvPolynomial (Fin 4) K) : BollSystem K := ⟨q, q, q, q, q, q⟩

/-- Face equivalence: each face is a nonzero scalar multiple of the corresponding face. -/
def FaceEquiv (S T : BollSystem K) : Prop :=
  ∀ j, ∃ c : K, c ≠ 0 ∧ S.face j = MvPolynomial.C c * T.face j

@[simp] theorem face_single (q : MvPolynomial (Fin 4) K) (j : Fin 6) :
    (single q).face j = q := by
  fin_cases j <;> rfl

end BollSystem

/-- For multi-affine `Q`, the pullback by the scalings `Xᵢ ↦ θᵢXᵢ` is substitution. -/
theorem quadPull_scale (q : MvPolynomial (Fin 4) K) (hq : ∀ i, q.degreeOf i ≤ 1)
    (θ : Fin 4 → K) :
    quadPull q (fun i ↦ (θ i, 0, 0, 1)) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.C (θ i) * MvPolynomial.X i) q := by
  conv_rhs => rw [← Multiaffine.polynomial_recover q hq]
  simp [quadPull, Multiaffine.polynomial, Multiaffine.recover, map_sum]

/-- The common pullback at a constant vector `(t, t, t, t)`. -/
theorem eval_mobPull4_const (q : MvPolynomial (Fin 4) K) (u v w z t : K) :
    MvPolynomial.eval (fun _ ↦ t) (mobPull4 q u v w z) =
      ∑ S : Finset (Fin 4), q.coeff (Multiaffine.squarefreeExponent S) *
        (u * t + v) ^ S.card * (w * t + z) ^ (4 - S.card) := by
  simp [mobPull4, quadPull, Finset.prod_const, Finset.card_compl]

/-! ## The bridge to the square strata -/

/-- The single system of a quad-equation is a Boll system: each of its faces is a
quad-equation. -/
theorem bollSystem_of_quad {q : MvPolynomial (Fin 4) K} (hq : BollQuad q) (j : Fin 6) :
    BollQuad ((BollSystem.single q).face j) := by
  simpa using hq

section Bridge

variable (q : MvPolynomial (Fin 4) K)

private abbrev qRule : QuadRule Unit K := fun _ _ a b c ↦ q4Solve q a b c

private abbrev qDom : Unit → Unit → K → K → K → Prop := fun _ _ a b c ↦ q4Slope q a b c ≠ 0

private abbrev qDatum (d : Fin 4 → K) : QuadData Unit K :=
  QuadData.ofValues () () () (d 0) (d 1) (d 2) (d 3)

private theorem regular_single_iff (d : Fin 4 → K) :
    (BollSystem.single q).Regular d ↔ Cube.Quad.Regular (qRule q) (qDom q) (qDatum d) := by
  simp only [BollSystem.Regular, Cube.Quad.Regular, BollSystem.single, BollSystem.x₁₂,
    BollSystem.x₁₃, BollSystem.x₂₃, QuadData.x₁₂, QuadData.x₁₃, QuadData.x₂₃, qDatum,
    QuadData.ofValues_x, QuadData.ofValues_x₁, QuadData.ofValues_x₂, QuadData.ofValues_x₃]
  tauto

private theorem topA_single (d : Fin 4 → K) :
    (BollSystem.single q).topA d = (qDatum d).top₃ (qRule q) := rfl

private theorem topB_single (d : Fin 4 → K) :
    (BollSystem.single q).topB d = (qDatum d).top₁ (qRule q) := rfl

private theorem topC_single (d : Fin 4 → K) :
    (BollSystem.single q).topC d = (qDatum d).top₂ (qRule q) := rfl

omit [Field K] in
private theorem qDatum_coords (e : QuadData Unit K) : qDatum ![e.x, e.x₁, e.x₂, e.x₃] = e :=
  QuadData.ofValues_coordinates e

end Bridge

/-- The bridge: the single system of `q` is 3D consistent (Boll's sense, on its nonempty
six-slope regular domain) iff the oriented quad rule of `q` is consistent on its nonempty
six-slope regular domain. Faces: `A, C, B` are the lower faces `x₁₂, x₁₃, x₂₃`, and the solves
of `B̄, C̄, Ā` are the tops `T₁, T₂, T₃`. -/
theorem bollConsistent_iff_quadConsistentOn (q : MvPolynomial (Fin 4) K) :
    (BollSystem.single q).Consistent ↔
      (∃ d, Cube.Quad.Regular (fun (_ _ : Unit) a b c ↦ q4Solve q a b c)
          (fun _ _ a b c ↦ q4Slope q a b c ≠ 0) d) ∧
        QuadRule.ConsistentOn (fun (_ _ : Unit) a b c ↦ q4Solve q a b c)
          (Cube.Quad.Regular (fun (_ _ : Unit) a b c ↦ q4Solve q a b c)
            (fun _ _ a b c ↦ q4Slope q a b c ≠ 0)) := by
  constructor
  · rintro ⟨⟨d, hd⟩, hc⟩
    refine ⟨⟨qDatum d, (regular_single_iff q d).mp hd⟩, fun e he ↦ ?_⟩
    have he' : (BollSystem.single q).Regular ![e.x, e.x₁, e.x₂, e.x₃] := by
      rw [regular_single_iff, qDatum_coords]
      exact he
    obtain ⟨h1, h2⟩ := hc _ he'
    rw [topA_single, topB_single, qDatum_coords] at h1
    rw [topB_single, topC_single, qDatum_coords] at h2
    exact ⟨h2, h1.symm⟩
  · rintro ⟨⟨e, he⟩, hc⟩
    refine ⟨⟨![e.x, e.x₁, e.x₂, e.x₃], ?_⟩, fun d hd ↦ ?_⟩
    · rw [regular_single_iff, qDatum_coords]
      exact he
    · obtain ⟨h1, h2⟩ := hc _ ((regular_single_iff q d).mp hd)
      rw [topA_single, topB_single, topC_single]
      exact ⟨h2.symm, h1⟩

/-! ## Boll's equivalence does not descend to common Möbius maps -/

/-- Two squarefree monomials with coefficients, as a coefficient-family polynomial. -/
private theorem polynomial_pair (A B : Finset (Fin 4)) (α β : K) :
    Multiaffine.polynomial (fun S ↦ (if S = A then α else 0) + (if S = B then β else 0)) =
      MvPolynomial.C α * ∏ i ∈ A, MvPolynomial.X i +
        MvPolynomial.C β * ∏ i ∈ B, MvPolynomial.X i := by
  simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib, apply_ite
    MvPolynomial.C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem pair_degreeOf (A B : Finset (Fin 4)) (α β : K) (i : Fin 4) :
    (MvPolynomial.C α * ∏ i ∈ A, MvPolynomial.X i +
      MvPolynomial.C β * ∏ i ∈ B, MvPolynomial.X i).degreeOf i ≤ 1 := by
  rw [← polynomial_pair]
  exact Multiaffine.degreeOf_polynomial_le_one _ i

/-- `p_λ = X₀X₁ - λX₂X₃`. -/
def pLam (l : K) : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C l * MvPolynomial.X 2 * MvPolynomial.X 3

private theorem pLam_eq_pair (l : K) :
    pLam l = MvPolynomial.C 1 * ∏ i ∈ ({0, 1} : Finset (Fin 4)), MvPolynomial.X i +
      MvPolynomial.C (-l) * ∏ i ∈ ({2, 3} : Finset (Fin 4)), MvPolynomial.X i := by
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), pLam]
  simp only [map_one, map_neg]
  ring

/-- `p_λ` is multi-affine. -/
theorem pLam_degreeOf (l : K) (i : Fin 4) : (pLam l).degreeOf i ≤ 1 := by
  rw [pLam_eq_pair]
  exact pair_degreeOf _ _ _ _ i

private theorem coeff_pLam (l : K) (S : Finset (Fin 4)) :
    (pLam l).coeff (Multiaffine.squarefreeExponent S) =
      (if S = {0, 1} then 1 else 0) + (if S = {2, 3} then -l else 0) := by
  rw [pLam_eq_pair, ← polynomial_pair, Multiaffine.coeff_polynomial_squarefree]

private theorem q4Slope_pLam (l a b c : K) : q4Slope (pLam l) a b c = -(l * c) := by
  simp [q4Slope, pLam]

private theorem q4Solve_pLam (l a b c : K) : q4Solve (pLam l) a b c = a * b / (l * c) := by
  rw [q4Solve, q4Slope_pLam]
  simp [pLam, neg_div_neg_eq]

/-- The vertex scaling multiplying `x₁₂, x₁₃, x₂₃, x₁₂₃` by `r`. -/
def descentTheta (r : K) (v : Fin 8) : K := if v ∈ ({4, 5, 6, 7} : Finset (Fin 8)) then r else 1

/-- The vertex scaling as an element of `(Möb)⁸`: `x_v ↦ θ_v x_v`. -/
def descentScale (r : K) (v : Fin 8) : K × K × K × K := (descentTheta r v, 0, 0, 1)

/-- (a) The vertex scaling carries `single p₁` to a system face-equivalent to `single p_r`
(lower faces equal, upper faces with factor `r`). -/
theorem bollDescent_faceEquiv {r : K} (hr : r ≠ 0) :
    ((BollSystem.single (pLam 1)).pull (descentScale r)).FaceEquiv
      (BollSystem.single (pLam r)) := by
  intro j
  simp only [BollSystem.pull, BollSystem.face_ofFaces, BollSystem.face_single, descentScale]
  rw [quadPull_scale _ (pLam_degreeOf 1)]
  fin_cases j
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [pLam, bollFace, descentTheta]
    ring
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [pLam, bollFace, descentTheta]
    ring
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [pLam, bollFace, descentTheta]
    ring
  · refine ⟨r, hr, ?_⟩
    simp [pLam, bollFace, descentTheta]
    ring
  · refine ⟨r, hr, ?_⟩
    simp [pLam, bollFace, descentTheta]
    ring
  · refine ⟨r, hr, ?_⟩
    simp [pLam, bollFace, descentTheta]
    ring

private theorem regular_pLam {l : K} {d : Fin 4 → K}
    (hd : (BollSystem.single (pLam l)).Regular d) :
    d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0 ∧ d 3 ≠ 0 := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := hd
  refine ⟨fun h ↦ h6 ?_, fun h ↦ h5 ?_, fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩ <;>
    simp [BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃, q4Slope_pLam,
      q4Solve_pLam, h]

/-- (b) For `λ ≠ 0`, `single p_λ` is 3D consistent on a nonempty regular domain; every top is
`x₁x₃/(λx₂)`. -/
theorem bollDescent_consistent {l : K} (hl : l ≠ 0) :
    (BollSystem.single (pLam l)).Consistent := by
  refine ⟨⟨fun _ ↦ 1, ?_⟩, fun d hd ↦ ?_⟩
  · simp [BollSystem.Regular, BollSystem.single, BollSystem.x₁₂, BollSystem.x₁₃,
      BollSystem.x₂₃, q4Slope_pLam, q4Solve_pLam, hl]
  · obtain ⟨h0, h1, h2, h3⟩ := regular_pLam hd
    simp only [BollSystem.topA, BollSystem.topB, BollSystem.topC, BollSystem.single,
      BollSystem.x₁₂, BollSystem.x₁₃, BollSystem.x₂₃, q4Solve_pLam]
    constructor <;> field_simp

/-- The tetrahedron polynomial `K = X₀X₂ - λX₁X₃`. -/
def kLam (l : K) : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.C l * MvPolynomial.X 1 * MvPolynomial.X 3

/-- The tetrahedron polynomial `K̄ = λX₁X₃ - X₀X₂`. -/
def kbLam (l : K) : MvPolynomial (Fin 4) K :=
  MvPolynomial.C l * MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 2

private theorem kLam_degreeOf (l : K) (i : Fin 4) : (kLam l).degreeOf i ≤ 1 := by
  have : kLam l = MvPolynomial.C 1 * ∏ i ∈ ({0, 2} : Finset (Fin 4)), MvPolynomial.X i +
      MvPolynomial.C (-l) * ∏ i ∈ ({1, 3} : Finset (Fin 4)), MvPolynomial.X i := by
    rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), kLam]
    simp only [map_one, map_neg]
    ring
  rw [this]
  exact pair_degreeOf _ _ _ _ i

private theorem kbLam_degreeOf (l : K) (i : Fin 4) : (kbLam l).degreeOf i ≤ 1 := by
  have : kbLam l = MvPolynomial.C l * ∏ i ∈ ({1, 3} : Finset (Fin 4)), MvPolynomial.X i +
      MvPolynomial.C (-1) * ∏ i ∈ ({0, 2} : Finset (Fin 4)), MvPolynomial.X i := by
    rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), kbLam]
    simp only [map_one, map_neg]
    ring
  rw [this]
  exact pair_degreeOf _ _ _ _ i

/-- (c) For `λ ≠ 0`, `single p_λ` has the tetrahedron property with `K = X₀X₂ - λX₁X₃` and
`K̄ = λX₁X₃ - X₀X₂`. -/
theorem bollDescent_tetrahedron {l : K} (hl : l ≠ 0) :
    (BollSystem.single (pLam l)).Tetrahedron := by
  refine ⟨kLam l, kbLam l, ?_, ?_, kLam_degreeOf l, kbLam_degreeOf l, fun d hd ↦ ?_⟩
  · intro h
    have := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) h
    simp [kLam] at this
  · intro h
    have := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) h
    simp [kbLam] at this
  · obtain ⟨h0, h1, h2, h3⟩ := regular_pLam hd
    simp only [kLam, kbLam, BollSystem.topA, BollSystem.single, BollSystem.x₁₂,
      BollSystem.x₁₃, BollSystem.x₂₃, q4Solve_pLam]
    simp
    constructor <;> field_simp <;> ring

/-- (d) For `r ≠ 1`, `p_r` is not a scalar multiple of a slot permutation of any common Möbius
pullback of `p₁` (evaluate at the all-ones point: the pullback vanishes on the diagonal). -/
theorem bollDescent_not_common {r : K} (hr : r ≠ 1) (c u v w z : K) (σ : Equiv.Perm (Fin 4)) :
    pLam r ≠ MvPolynomial.C c * MvPolynomial.rename σ (mobPull4 (pLam 1) u v w z) := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h
  rw [map_mul, MvPolynomial.eval_rename] at h1
  have hc : ((fun _ ↦ (1 : K)) ∘ σ) = fun _ ↦ (1 : K) := rfl
  rw [hc, eval_mobPull4_const] at h1
  simp only [coeff_pLam, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  simp [pLam] at h1
  exact hr (by linear_combination -h1)

/-! ## The flip -/

/-- The slope of a four-variable polynomial in slot `i` at the point `p` (the value `p i` is
ignored). -/
def slotSlope (q : MvPolynomial (Fin 4) K) (i : Fin 4) (p : Fin 4 → K) : K :=
  MvPolynomial.eval (Function.update p i 1) q - MvPolynomial.eval (Function.update p i 0) q

/-- The solve of a four-variable polynomial for slot `i` at the point `p`. -/
def slotSolve (q : MvPolynomial (Fin 4) K) (i : Fin 4) (p : Fin 4 → K) : K :=
  -MvPolynomial.eval (Function.update p i 0) q / slotSlope q i p

private theorem residual_update_affine (c : Multiaffine.Coefficients (Fin 4) K)
    (p : Fin 4 → K) (i : Fin 4) :
    ∃ α β : K, ∀ y, Multiaffine.residual c (Function.update p i y) = α * y + β := by
  refine ⟨∑ S, c S * (if i ∈ S then ∏ v ∈ S.erase i, p v else 0),
    ∑ S, c S * (if i ∈ S then 0 else ∏ v ∈ S, p v), fun y ↦ ?_⟩
  rw [Multiaffine.residual, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Multiaffine.monomial]
  split_ifs with h
  · rw [← Finset.mul_prod_erase S _ h, Function.update_self,
      Finset.prod_congr rfl (fun v hv ↦ Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _)]
    ring
  · rw [Finset.prod_congr rfl (fun v hv ↦ Function.update_of_ne (ne_of_mem_of_not_mem hv h) _ _)]
    ring

/-- A multi-affine polynomial is affine in each slot, with the slot slope as coefficient. -/
theorem eval_update_affine {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (i : Fin 4) (p : Fin 4 → K) (y : K) :
    MvPolynomial.eval (Function.update p i y) q =
      slotSlope q i p * y + MvPolynomial.eval (Function.update p i 0) q := by
  obtain ⟨α, β, h⟩ := residual_update_affine (Multiaffine.recover q) p i
  rw [← Multiaffine.polynomial_recover q hq]
  simp only [slotSlope, Multiaffine.eval_polynomial, h]
  ring

/-- With nonzero slot slope, the slot solve is the unique root in that slot. -/
theorem eval_update_eq_zero_iff {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {i : Fin 4} {p : Fin 4 → K} (hs : slotSlope q i p ≠ 0) (y : K) :
    MvPolynomial.eval (Function.update p i y) q = 0 ↔ y = slotSolve q i p := by
  rw [eval_update_affine hq, slotSolve, eq_div_iff hs]
  constructor <;> intro h <;> linear_combination h

omit [Field K] in
private theorem update_three (a b c t y : K) : Function.update ![a, b, c, t] 3 y = ![a, b, c, y] := by
  funext j
  fin_cases j <;> rfl

omit [Field K] in
private theorem update_one (a b c t y : K) : Function.update ![a, t, b, c] 1 y = ![a, y, b, c] := by
  funext j
  fin_cases j <;> rfl

private theorem q4Slope_eq_slot (q : MvPolynomial (Fin 4) K) (a b c : K) :
    q4Slope q a b c = slotSlope q 3 ![a, b, c, 0] := by
  rw [slotSlope, update_three, update_three, q4Slope]

/-- With nonzero last slope, `q4Solve` is the unique root in the last slot. -/
theorem eval_q4_eq_zero_iff {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b c : K} (hs : q4Slope q a b c ≠ 0) (y : K) :
    MvPolynomial.eval ![a, b, c, y] q = 0 ↔ y = q4Solve q a b c := by
  rw [q4Slope_eq_slot] at hs
  rw [← update_three a b c 0 y, eval_update_eq_zero_iff hq hs]
  simp only [slotSolve, q4Solve, q4Slope_eq_slot, update_three]

/-- Boll's flip (Boll 2010, Theorem 3.5), with explicit regularity. Let `S` be multi-affine, 3D
consistent, with tetrahedron relations `K, K̄` on regular data. Take flipped initial data
`(x, x₃, x₁₃, x₂₃)` and `x₁, x₂, x₁₂` with `C(x,x₁,x₃,x₁₃) = 0`, `B(x,x₂,x₃,x₂₃) = 0`,
`K(x,x₁₂,x₁₃,x₂₃) = 0`, where `K` has nonzero slope in its second slot there, and assume
`(x; x₁, x₂, x₃)` is a regular datum of `S`. Then the values of `x₁₂₃` from `B̄` and `C̄`
agree (both slopes nonzero), the value from `K̄` agrees whenever its slope is nonzero, and the
flipped system has the tetrahedron relations `A(x,x₁,x₂,x₁₂) = 0`, `Ā(x₃,x₁₃,x₂₃,x₁₂₃) = 0`.
Irreducibility of `K` (Boll's Lemma 3.2) is not needed: the nonzero slot slope of `K` gives the
uniqueness it is used for. -/
theorem BollSystem.flip_consistent (S : BollSystem K)
    (hMA : ∀ j i, (S.face j).degreeOf i ≤ 1) {Kp Kb : MvPolynomial (Fin 4) K}
    (hKp : ∀ i, Kp.degreeOf i ≤ 1) (hKb : ∀ i, Kb.degreeOf i ≤ 1) (hc : S.Consistent)
    (hT : ∀ d, S.Regular d → MvPolynomial.eval ![d 0, S.x₁₂ d, S.x₁₃ d, S.x₂₃ d] Kp = 0 ∧
      MvPolynomial.eval ![d 1, d 2, d 3, S.topA d] Kb = 0)
    {x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ : K}
    (hC : MvPolynomial.eval ![x, x₁, x₃, x₁₃] S.C = 0)
    (hB : MvPolynomial.eval ![x, x₂, x₃, x₂₃] S.B = 0)
    (hK : MvPolynomial.eval ![x, x₁₂, x₁₃, x₂₃] Kp = 0)
    (hKs : slotSlope Kp 1 ![x, x₁₂, x₁₃, x₂₃] ≠ 0)
    (hd : S.Regular ![x, x₁, x₂, x₃]) :
    q4Slope S.Bb x₁ x₁₂ x₁₃ ≠ 0 ∧ q4Slope S.Cb x₂ x₁₂ x₂₃ ≠ 0 ∧
      q4Solve S.Bb x₁ x₁₂ x₁₃ = q4Solve S.Cb x₂ x₁₂ x₂₃ ∧
      MvPolynomial.eval ![x₃, x₁₃, x₂₃, q4Solve S.Bb x₁ x₁₂ x₁₃] S.Ab = 0 ∧
      MvPolynomial.eval ![x₁, x₂, x₃, q4Solve S.Bb x₁ x₁₂ x₁₃] Kb = 0 ∧
      (q4Slope Kb x₁ x₂ x₃ ≠ 0 → q4Solve Kb x₁ x₂ x₃ = q4Solve S.Bb x₁ x₁₂ x₁₃) ∧
      MvPolynomial.eval ![x, x₁, x₂, x₁₂] S.A = 0 := by
  set d : Fin 4 → K := ![x, x₁, x₂, x₃] with hdd
  obtain ⟨sA, sB, sC, sAb, sBb, sCb⟩ := hd
  have hA' : ∀ j, S.A.degreeOf j ≤ 1 := hMA 0
  have hB' : ∀ j, S.B.degreeOf j ≤ 1 := hMA 1
  have hC' : ∀ j, S.C.degreeOf j ≤ 1 := hMA 2
  have hAb' : ∀ j, S.Ab.degreeOf j ≤ 1 := hMA 3
  -- the lower values of `d` are the flipped data
  have e13 : S.x₁₃ d = x₁₃ := ((eval_q4_eq_zero_iff hC' sC x₁₃).mp hC).symm
  have e23 : S.x₂₃ d = x₂₃ := ((eval_q4_eq_zero_iff hB' sB x₂₃).mp hB).symm
  have hK' := (hT d ⟨sA, sB, sC, sAb, sBb, sCb⟩).1
  have e12 : S.x₁₂ d = x₁₂ := by
    have h1 : MvPolynomial.eval (Function.update ![x, x₁₂, x₁₃, x₂₃] 1 (S.x₁₂ d)) Kp = 0 := by
      rw [update_one, ← e13, ← e23]
      exact hK'
    have h2 : MvPolynomial.eval (Function.update ![x, x₁₂, x₁₃, x₂₃] 1 x₁₂) Kp = 0 := by
      rw [update_one]
      exact hK
    exact ((eval_update_eq_zero_iff hKp hKs _).mp h1).trans
      ((eval_update_eq_zero_iff hKp hKs _).mp h2).symm
  have hcons := hc.2 d ⟨sA, sB, sC, sAb, sBb, sCb⟩
  have hKb' := (hT d ⟨sA, sB, sC, sAb, sBb, sCb⟩).2
  have tA : S.topA d = q4Solve S.Ab x₃ x₁₃ x₂₃ := by rw [BollSystem.topA, e13, e23]; rfl
  have tB : S.topB d = q4Solve S.Bb x₁ x₁₂ x₁₃ := by rw [BollSystem.topB, e12, e13]; rfl
  have tC : S.topC d = q4Solve S.Cb x₂ x₁₂ x₂₃ := by rw [BollSystem.topC, e12, e23]; rfl
  have sAb'' : q4Slope S.Ab x₃ x₁₃ x₂₃ ≠ 0 := by rw [← e13, ← e23]; exact sAb
  have sBb'' : q4Slope S.Bb x₁ x₁₂ x₁₃ ≠ 0 := by rw [← e12, ← e13]; exact sBb
  have sCb'' : q4Slope S.Cb x₂ x₁₂ x₂₃ ≠ 0 := by rw [← e12, ← e23]; exact sCb
  have hAB : q4Solve S.Ab x₃ x₁₃ x₂₃ = q4Solve S.Bb x₁ x₁₂ x₁₃ := by
    rw [← tA, ← tB]; exact hcons.1
  have hKbv : MvPolynomial.eval ![x₁, x₂, x₃, q4Solve S.Bb x₁ x₁₂ x₁₃] Kb = 0 := by
    rw [← hAB, ← tA]; exact hKb'
  refine ⟨sBb'', sCb'', by rw [← tB, ← tC]; exact hcons.2, ?_, hKbv, fun hs ↦ ?_, ?_⟩
  · rw [← hAB]
    exact (eval_q4_eq_zero_iff hAb' sAb'' _).mpr rfl
  · exact ((eval_q4_eq_zero_iff hKb hs _).mp hKbv).symm
  · rw [← e12]
    exact (eval_q4_eq_zero_iff hA' sA _).mpr rfl

end

end IntegrableSystems.CubeType
