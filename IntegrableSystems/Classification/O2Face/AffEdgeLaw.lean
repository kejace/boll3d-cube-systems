module

public import IntegrableSystems.Classification.O2Face.FaceMixedAffEdge
import Mathlib.Tactic

/-!
# Affine facets coupled to one edge group

The two orientations are indexed by `false` (edge normals 1,2, middle axis 3)
and `true` (edge normals 3,4, middle axis 2). The latter is the reversal
`ρ : 1 ↔ 4, 2 ↔ 3`. Word positions refer to increasing facet normals.

Constants are literal paper constants. In particular an essential affine
facet has constant one and zero sum of its eight vertex weights.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face.AffEdgeLaw

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Param

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

section Field

noncomputable section

variable {K : Type*} [Field K]

/-- The affine normal form, with its coefficient at the origin normalized to one. -/
def aff (p q r c : K) : (Fin 8 → K) → K := evalP (u0AffPoly 1 p q r c)

/-- The consistently oriented edge normal form. -/
def edge (b d : K) : (Fin 8 → K) → K := evalP (u0EdgeQuad 1 b d)

private theorem aff_eval (p q r c : K) (f : Fin 8 → K) :
    aff p q r c f = f 0 + p * f 1 + q * f 2 + r * f 3 +
      p * q * f 4 + p * r * f 5 + q * r * f 6 + p * q * r * f 7 + c := by
  simp [aff, evalP, u0AffPoly]

private theorem edge_eval (b d : K) (f : Fin 8 → K) :
    edge b d f = (f 0 + b * f 2 + d) * (b * f 7 + f 5 + d) -
      (f 1 + b * f 4 + d) * (f 3 + b * f 6 + d) := by
  simp [edge, evalP, u0EdgeQuad]

private theorem aff_ma (p q r c : K) : MultiAffine (aff p q r c) := by
  intro f i y
  fin_cases i <;> simp [aff_eval, update] <;> ring

private theorem edge_ma (b d : K) : MultiAffine (edge b d) := by
  intro f i y
  fin_cases i <;> simp [edge_eval, update] <;> ring

private theorem aff_slope (p q r c : K) (f : Fin 8 → K) :
    slope (aff p q r c) f = p * q * r := by
  simp [slope, aff_eval, update]

private theorem edge_slope (b d : K) (f : Fin 8 → K) :
    slope (edge b d) f = b * (f 0 + b * f 2 + d) := by
  simp [slope, edge_eval, update]
  ring

private theorem aff_solve (p q r c : K) (f : Fin 8 → K) :
    solve (aff p q r c) f =
      -(f 0 + p * f 1 + q * f 2 + r * f 3 +
        p * q * f 4 + p * r * f 5 + q * r * f 6 + c) / (p * q * r) := by
  rw [solve, aff_slope, aff_eval]
  simp [update]

private theorem edge_solve (b d : K) (f : Fin 8 → K) :
    solve (edge b d) f =
      ((f 1 + b * f 4 + d) * (f 3 + b * f 6 + d) -
        (f 0 + b * f 2 + d) * (f 5 + d)) / (b * (f 0 + b * f 2 + d)) := by
  rw [solve, edge_slope, edge_eval]
  simp [update]

/-- Both edge-group orientations, with independent constants on all four
affine facets. Common direction weights are explicit parameters here. -/
def coupled (ρ : Bool) (P Q b d w c₀ c₁ e₀ e₁ : K) : Face8System K :=
  if ρ then
    ⟨![edge b d, edge b d, aff w Q P e₀, aff b Q P c₀],
      ![aff b Q P c₁, aff w Q P e₁, edge b d, edge b d]⟩
  else
    ⟨![aff P Q b c₀, aff P Q w e₀, edge b d, edge b d],
      ![edge b d, edge b d, aff P Q w e₁, aff P Q b c₁]⟩

/-- The two scalar compatibility equations, together with equality of the
two constants on facets normal to `j`. -/
def Coupling (P Q b d w c₀ c₁ e₀ e₁ : K) : Prop :=
  c₀ = d * (1 + P) * (1 + Q) ∧ c₁ = c₀ ∧ e₀ + b * e₁ = (1 + w) * c₀

private theorem coupled_ma (ρ : Bool) (P Q b d w c₀ c₁ e₀ e₁ : K) :
    (coupled ρ P Q b d w c₀ c₁ e₀ e₁).MultiAffine := by
  cases ρ <;> constructor <;> intro i <;> fin_cases i
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact edge_ma _ _
  · exact edge_ma _ _
  · exact edge_ma _ _
  · exact edge_ma _ _
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact edge_ma _ _
  · exact edge_ma _ _
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact edge_ma _ _
  · exact edge_ma _ _

private theorem linear_ne_zero (i j : Fin 11) (hij : i ≠ j) (b d : K) :
    (X i + C b * X j + C d : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h
  have h₀ := congrArg (MvPolynomial.eval (0 : Fin 11 → K)) h
  have h₁ := congrArg (MvPolynomial.eval (Pi.single i 1 : Fin 11 → K)) h
  simp [hij.symm] at h₀ h₁
  exact one_ne_zero (by linear_combination h₁ - h₀)

/-- Sufficiency of the coupling equations, in both orientations and over any field. -/
theorem affEdge_consistent_of_coupling (ρ : Bool) {P Q b d w c₀ c₁ e₀ e₁ : K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0)
    (hc : Coupling P Q b d w c₀ c₁ e₀ e₁) :
    GenericAgreeS (coupled ρ P Q b d w c₀ c₁ e₀ e₁) := by
  obtain ⟨rfl, rfl, he⟩ := hc
  have he₀ : e₀ = (1 + w) * (d * (1 + P) * (1 + Q)) - b * e₁ := by
    linear_combination he
  subst e₀
  cases ρ
  · let g : MvPolynomial (Fin 11) K :=
      (X 0 + C b * X 3 + C d) * (X 1 + C b * X 6 + C d) * (X 2 + C b * X 8 + C d)
    refine ⟨g, mul_ne_zero (mul_ne_zero
      (linear_ne_zero 0 3 (by decide) b d) (linear_ne_zero 1 6 (by decide) b d))
      (linear_ne_zero 2 8 (by decide) b d), fun z hz ↦ ?_⟩
    simp only [g, map_mul, map_add, eval_X, eval_C, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hz
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;>
        simp [coupled, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, aff_slope, edge_slope, hP, hQ, hb, hw, h₀]
    · fin_cases i <;>
        simp [coupled, initialOfCoords, Initial.upperFaceS, Initial.lowerSolveS,
          Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, aff_slope, edge_slope, hP, hQ, hb, hw, h₁, h₂]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, coupled, Bool.false_eq_true, ite_false, initialOfCoords,
        face, Matrix.cons_val, aff_solve, edge_solve]
      refine ⟨by field_simp [hP, hQ, hb, hw, h₀, h₁, h₂]; ring,
        by field_simp [hP, hQ, hb, hw, h₀, h₁, h₂]; ring,
        by field_simp [hP, hQ, hb, hw, h₀, h₁, h₂]; ring⟩
  · let g : MvPolynomial (Fin 11) K :=
      (X 0 + C b * X 2 + C d) * (X 3 + C b * X 8 + C d) * (X 4 + C b * X 9 + C d)
    refine ⟨g, mul_ne_zero (mul_ne_zero
      (linear_ne_zero 0 2 (by decide) b d) (linear_ne_zero 3 8 (by decide) b d))
      (linear_ne_zero 4 9 (by decide) b d), fun z hz ↦ ?_⟩
    simp only [g, map_mul, map_add, eval_X, eval_C, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hz
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;>
        simp [coupled, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃,
          Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, aff_slope, edge_slope, hP, hQ, hb, hw, h₀]
    · fin_cases i <;>
        simp [coupled, initialOfCoords, Initial.upperFaceS, Initial.lowerSolveS,
          Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
          face, aff_slope, edge_slope, hP, hQ, hb, hw, h₁, h₂]
    · simp only [Initial.AgreeS, Initial.topS, Initial.upperFaceS, Initial.lowerSolveS,
        Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, coupled, ite_true, initialOfCoords,
        face, Matrix.cons_val, aff_solve, edge_solve]
      refine ⟨by field_simp [hP, hQ, hb, hw, h₀, h₁, h₂]; ring,
        by field_simp [hP, hQ, hb, hw, h₀, h₁, h₂]; ring,
        by field_simp [hP, hQ, hb, hw, h₀, h₁, h₂]; ring⟩

private def probe (ρ : Bool) (d t : K) : Initial K :=
  initialOfCoords (if ρ then ![1-d, t-d, 0, 1-d, 1-d, 0, 0, 0, 0, 0, 0]
    else ![1-d, 1-d, 1-d, 0, t-d, 0, 0, 0, 0, 0, 0])

private theorem probe_regular (ρ : Bool) {P Q b d w c₀ c₁ e₀ e₁ : K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0) (t : K) :
    (probe ρ d t).EightSlopeRegularS (coupled ρ P Q b d w c₀ c₁ e₀ e₁) := by
  cases ρ <;> constructor <;> intro i <;> fin_cases i <;>
    simp [probe, coupled, initialOfCoords, Initial.upperFaceS, Initial.lowerSolveS,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face, aff_slope, edge_slope, hP, hQ, hb, hw]

private theorem probe_residuals (ρ : Bool) {P Q b d w c₀ c₁ e₀ e₁ : K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0) (t : K) :
    let S := coupled ρ P Q b d w c₀ c₁ e₀ e₁
    let v := probe ρ d t
    (v.topS S (if ρ then 3 else 0) - v.topS S (if ρ then 0 else 3)) * (P*Q*b) =
      t * (d*(1+P)*(1+Q)-c₀) + c₁ - d*(1+P)*(1+Q) ∧
    (v.topS S (if ρ then 3 else 0) - v.topS S (if ρ then 1 else 2)) * (P*Q*w*b) =
      e₀ + b*e₁-c₀-w*d*(1+P)*(1+Q) + w*t*(d*(1+P)*(1+Q)-c₀) := by
  cases ρ <;>
    simp only [probe, coupled, Bool.false_eq_true, ite_false, ite_true,
      Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, initialOfCoords, face, Matrix.cons_val, aff_solve, edge_solve]
  all_goals constructor <;> field_simp [hP, hQ, hb, hw] <;> ring

/-- Exact coupling law on the stratum with common `a = (1,P,Q,PQ)`, common
edge weight `b` along `i`, and common affine weight `w` along `j`.
The statement allows independent constants on all four affine facets. -/
theorem affEdge_shared_consistency_iff [Infinite K] (ρ : Bool) {P Q b d w c₀ c₁ e₀ e₁ : K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0) :
    GenericAgreeS (coupled ρ P Q b d w c₀ c₁ e₀ e₁) ↔
      Coupling P Q b d w c₀ c₁ e₀ e₁ := by
  constructor
  · intro hGA
    have ha (t : K) :
        (probe ρ d t).AgreeS (coupled ρ P Q b d w c₀ c₁ e₀ e₁) := by
      by_contra hn
      exact not_genericAgreeS_of_regular_disagree
        (coupled_ma ρ P Q b d w c₀ c₁ e₀ e₁) _
        (probe_regular ρ hP hQ hb hw t) hn hGA
    have hres (t : K) :
        t*(d*(1+P)*(1+Q)-c₀)+c₁-d*(1+P)*(1+Q) = 0 ∧
        e₀+b*e₁-c₀-w*d*(1+P)*(1+Q)+w*t*(d*(1+P)*(1+Q)-c₀) = 0 := by
      have hr := probe_residuals ρ (d := d) (c₀ := c₀) (c₁ := c₁)
        (e₀ := e₀) (e₁ := e₁) hP hQ hb hw t
      have ht := ha t
      cases ρ
      · simp only [Bool.false_eq_true, ite_false] at hr
        simp only [← ht.2.1, ← ht.2.2, sub_self, zero_mul] at hr
        exact ⟨hr.1.symm, hr.2.symm⟩
      · simp only [ite_true] at hr
        simp only [← ht.1, ← ht.2.2, sub_self, zero_mul] at hr
        exact ⟨hr.1.symm, hr.2.symm⟩
    have h₀ := hres 0
    have h₁ := hres 1
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₀.1 - h₁.1
    · linear_combination h₁.1
    · linear_combination h₀.2 - w * h₀.1 + w * h₁.1
  · exact affEdge_consistent_of_coupling ρ hP hQ hb hw

end

end Field

/-- Literal paper labels. `T` is essential, and `X` has `b = -1, d = 1`. -/
inductive Label where
  | A | T | E | X
  deriving DecidableEq

open Label

abbrev LabelWord := Fin 4 → Label

/-- The six mixed words with edge normals 1,2. -/
def mixedBase : Fin 6 → LabelWord :=
  ![![E,E,A,A], ![E,E,T,A], ![X,X,A,A],
    ![X,X,T,A], ![X,X,A,T], ![X,X,T,T]]

/-- Reversing all four normals gives the other six words. -/
def mixedWord (ρ : Bool) (k : Fin 6) : LabelWord :=
  if ρ then fun i ↦ mixedBase k (oppFace i) else mixedBase k

/-- Exact rational witnesses, including `EEAA`, `XXAA`, and `XXTT`. -/
noncomputable def mixedWitness (ρ : Bool) (k : Fin 6) : Face8System ℚ :=
  let P : ℚ := if k.val < 4 then -1 else -2
  let d : ℚ := if k.val < 2 then 0 else 1
  let c : ℚ := if k.val < 4 then 0 else 1
  let e : ℚ := if k.val % 2 = 0 then 0 else 1
  coupled ρ P P (-1) d (-1) c c e e

/-- Every one of the twelve explicit mixed witnesses generically agrees. -/
theorem mixedWitness_genericAgreeS (ρ : Bool) (k : Fin 6) :
    GenericAgreeS (mixedWitness ρ k) := by
  fin_cases k <;> apply affEdge_consistent_of_coupling ρ <;>
    norm_num [Coupling]

/-- Affine label semantics, with all vertex coefficients nonzero. -/
def AffineLabel (l : Label) (p q r c : ℚ) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
    ((l = A ∧ c = 0) ∨ (l = T ∧ c = 1 ∧ (1+p)*(1+q)*(1+r) = 0))

/-- Edge label semantics. -/
def EdgeLabel (l : Label) (b d : ℚ) : Prop :=
  b ≠ 0 ∧ ((l = E ∧ d = 0) ∨ (l = X ∧ b = -1 ∧ d = 1))

/-- The witnesses obey the literal labels, including essentiality of every `T`.
Both affine constants are repeated on their opposite facets. -/
theorem mixedWitness_labels (k : Fin 6) :
    let P : ℚ := if k.val < 4 then -1 else -2
    let d : ℚ := if k.val < 2 then 0 else 1
    let c : ℚ := if k.val < 4 then 0 else 1
    let e : ℚ := if k.val % 2 = 0 then 0 else 1
    EdgeLabel (mixedBase k 0) (-1) d ∧
    mixedBase k 1 = mixedBase k 0 ∧
    AffineLabel (mixedBase k 2) P P (-1) e ∧
    AffineLabel (mixedBase k 3) P P (-1) c := by
  fin_cases k <;> norm_num [mixedBase, EdgeLabel, AffineLabel]

/-- Literal labels after reversing the axes, including essentiality in the
`AAEE` orientation. The affine coefficient triples are reversed as well. -/
theorem mixedWitness_rho_labels (k : Fin 6) :
    let P : ℚ := if k.val < 4 then -1 else -2
    let d : ℚ := if k.val < 2 then 0 else 1
    let c : ℚ := if k.val < 4 then 0 else 1
    let e : ℚ := if k.val % 2 = 0 then 0 else 1
    EdgeLabel (mixedWord true k 3) (-1) d ∧
    mixedWord true k 2 = mixedWord true k 3 ∧
    AffineLabel (mixedWord true k 1) (-1) P P e ∧
    AffineLabel (mixedWord true k 0) (-1) P P c := by
  fin_cases k <;> norm_num [mixedWord, mixedBase, oppFace, EdgeLabel, AffineLabel]

/-- Essentiality rules out unequal normalized constants on the `i` pair.
This includes the exceptional case with a nonzero `j` constant. -/
theorem affEdge_label_constants {P Q b d w c₀ c₁ e₀ e₁ : ℚ}
    (hc : Coupling P Q b d w c₀ c₁ e₀ e₁)
    (hedge : (d = 0 ∧ b ≠ 0) ∨ (b = -1 ∧ d = 1))
    (he₀ : e₀ = 0 ∨ e₀ = 1) (he₁ : e₁ = 0 ∨ e₁ = 1)
    (hT₀ : e₀ = 1 → (1+P)*(1+Q)*(1+w) = 0)
    (hT₁ : e₁ = 1 → (1+P)*(1+Q)*(1+w) = 0) :
    c₁ = c₀ ∧ e₁ = e₀ := by
  refine ⟨hc.2.1, ?_⟩
  rcases hedge with ⟨hd, hb⟩ | ⟨hb, hd⟩
  · have hz : c₀ = 0 := by rw [hc.1, hd]; ring
    have h := hc.2.2
    rw [hz, mul_zero] at h
    rcases he₀ with rfl | rfl <;> rcases he₁ with rfl | rfl
    · rfl
    · simp at h
      exact (hb h).elim
    · simp at h
    · rfl
  · rcases he₀ with rfl | rfl <;> rcases he₁ with rfl | rfl
    · rfl
    · have hT := hT₁ rfl
      have h := hc.2.2
      rw [hb, hc.1, hd] at h
      nlinarith
    · have hT := hT₀ rfl
      have h := hc.2.2
      rw [hb, hc.1, hd] at h
      nlinarith
    · rfl

/-- Exactly six distinct mixed words per orientation and twelve in total. -/
theorem affEdge_mixed_count :
    ((Finset.univ : Finset (Fin 6)).image (mixedWord false)).card = 6 ∧
    ((Finset.univ : Finset (Fin 6)).image (mixedWord true)).card = 6 ∧
    (((Finset.univ : Finset (Fin 6)).image (mixedWord false)) ∪
      ((Finset.univ : Finset (Fin 6)).image (mixedWord true))).card = 12 := by
  decide +kernel

/-- Both groups of pure-edge normals independently choose `E` or `X`. -/
def pureWord (a b : Bool) : LabelWord :=
  ![if a then X else E, if a then X else E, if b then X else E, if b then X else E]

/-- `EEEE, EEXX, XXEE, XXXX`, with exact edge parameters `b = -1`. -/
noncomputable def pureWitness (a b : Bool) : Face8System ℚ :=
  face4System ![edge (-1) (if b then 1 else 0), edge (-1) (if b then 1 else 0),
    edge (-1) (if a then 1 else 0), edge (-1) (if a then 1 else 0)]

/-- All four pure-edge words have generically agreeing explicit witnesses. -/
theorem pureWitness_genericAgreeS (a b : Bool) : GenericAgreeS (pureWitness a b) :=
  edgeQuad4_exc_genericAgreeS (if b then 1 else 0) (if a then 1 else 0)

/-- Exactly four distinct pure-edge words. -/
theorem pureEdge_count :
    ((Finset.univ : Finset (Bool × Bool)).image fun p ↦ pureWord p.1 p.2).card = 4 := by
  decide +kernel

/-- Independent parameters for one affine facet. -/
structure FaceData (K : Type*) where
  p : K
  q : K
  r : K
  c : K

section Rigidity
variable {K : Type*} [Field K] [Infinite K]

/-- Full support of an affine normal form. -/
def FaceData.Regular (a : FaceData K) : Prop := a.p ≠ 0 ∧ a.q ≠ 0 ∧ a.r ≠ 0

private def dot (p q : K) (x : Fin 4 → K) : K := x 0+p*x 1+q*x 2+p*q*x 3

/-- Four independently parameterized affine facets coupled to a common edge group. -/
noncomputable def generalCoupled (ρ : Bool) (j₀ i₀ i₁ j₁ : FaceData K) (b d : K) :
    Face8System K :=
  if ρ then
    ⟨![edge b d, edge b d, aff i₀.r i₀.q i₀.p i₀.c, aff j₀.r j₀.q j₀.p j₀.c],
      ![aff j₁.r j₁.q j₁.p j₁.c, aff i₁.r i₁.q i₁.p i₁.c, edge b d, edge b d]⟩
  else
    ⟨![aff j₀.p j₀.q j₀.r j₀.c, aff i₀.p i₀.q i₀.r i₀.c, edge b d, edge b d],
      ![edge b d, edge b d, aff i₁.p i₁.q i₁.r i₁.c, aff j₁.p j₁.q j₁.r j₁.c]⟩

private def chartY₀ (j₀ : FaceData K) (b d : K) (x : Fin 4 → K) (U : Fin 3 → K) : Fin 4 → K :=
  let y : Fin 3 → K := ![(U 0-x 0-d)/b, (U 1-x 1-d)/b, (U 2-x 2-d)/b]
  ![y 0,y 1,y 2,-(dot j₀.p j₀.q x + j₀.r*(y 0+j₀.p*y 1+j₀.q*y 2)+j₀.c)/(j₀.r*j₀.p*j₀.q)]
private def chartX₁ (i₀ : FaceData K) (x : Fin 4 → K) (t : Fin 3 → K) : Fin 4 → K :=
  ![t 0,t 1,t 2,-(dot i₀.p i₀.q x+i₀.r*(t 0+i₀.p*t 1+i₀.q*t 2)+i₀.c)/(i₀.r*i₀.p*i₀.q)]
private def chartY₁ (j₀ i₀ : FaceData K) (b d : K) (x : Fin 4 → K)
    (t U : Fin 3 → K) (lam : K) : Fin 4 → K :=
  fun k ↦ (lam*(x k+b*chartY₀ j₀ b d x U k+d)-chartX₁ i₀ x t k-d)/b
private def chartResiduals (j₀ i₀ i₁ j₁ : FaceData K) (b d : K)
    (x : Fin 4 → K) (t U : Fin 3 → K) (lam : K) : K × K :=
  (dot j₁.p j₁.q (chartX₁ i₀ x t)+j₁.r*dot j₁.p j₁.q (chartY₁ j₀ i₀ b d x t U lam)+j₁.c,
   dot i₁.p i₁.q (chartY₀ j₀ b d x U)+i₁.r*dot i₁.p i₁.q (chartY₁ j₀ i₀ b d x t U lam)+i₁.c)
private def chartPoint (ρ : Bool) (b d : K) (x : Fin 4 → K) (t U : Fin 3 → K)
    (lam : K) : Initial K :=
  let z : Fin 11 → K := ![x 0,x 1,x 2,(U 0-x 0-d)/b,t 0,x 3,(U 1-x 1-d)/b,
    t 1,(U 2-x 2-d)/b,t 2,(lam*U 0-t 0-d)/b]
  initialOfCoords (if ρ then fun k ↦ z (![0,4,3,2,1,10,9,7,8,6,5] k) else z)

omit [Infinite K] in
private theorem general_ma (ρ : Bool) (j₀ i₀ i₁ j₁ : FaceData K) (b d : K) :
    (generalCoupled ρ j₀ i₀ i₁ j₁ b d).MultiAffine := by
  cases ρ <;> constructor <;> intro i <;> fin_cases i
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact edge_ma _ _
  · exact edge_ma _ _
  · exact edge_ma _ _
  · exact edge_ma _ _
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact edge_ma _ _
  · exact edge_ma _ _
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact aff_ma _ _ _ _
  · exact edge_ma _ _
  · exact edge_ma _ _

private theorem chart_constraints (ρ : Bool) {j₀ i₀ i₁ j₁ : FaceData K} {b d : K}
    (hj₀ : j₀.Regular) (hi₀ : i₀.Regular) (hi₁ : i₁.Regular) (hj₁ : j₁.Regular) (hb : b ≠ 0)
    (hGA : GenericAgreeS (generalCoupled ρ j₀ i₀ i₁ j₁ b d))
    (x : Fin 4 → K) (t U : Fin 3 → K) (lam : K) (hU : ∀ k, U k ≠ 0) :
    chartResiduals j₀ i₀ i₁ j₁ b d x t U lam = (0,0) := by
  have hz₀ : x 0+b*((U 0-x 0-d)/b)+d = U 0 := by field_simp [hb]; ring
  have hz₁ : x 1+b*((U 1-x 1-d)/b)+d = U 1 := by field_simp [hb]; ring
  have hz₂ : x 2+b*((U 2-x 2-d)/b)+d = U 2 := by field_simp [hb]; ring
  have hr : (chartPoint ρ b d x t U lam).EightSlopeRegularS
      (generalCoupled ρ j₀ i₀ i₁ j₁ b d) := by
    cases ρ <;> constructor <;> intro i <;> fin_cases i <;>
      simp [chartPoint, generalCoupled, initialOfCoords, Initial.upperFaceS,
        Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, aff_slope, edge_slope,
        hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2,
        hi₁.1, hi₁.2.1, hi₁.2.2, hj₁.1, hj₁.2.1, hj₁.2.2, hb]
    all_goals first
      | simpa only [hz₀] using hU 0
      | simpa only [hz₁] using hU 1
      | simpa only [hz₂] using hU 2
  have ha : (chartPoint ρ b d x t U lam).AgreeS (generalCoupled ρ j₀ i₀ i₁ j₁ b d) := by
    by_contra hn
    exact not_genericAgreeS_of_regular_disagree (general_ma ρ j₀ i₀ i₁ j₁ b d) _ hr hn hGA
  have he : let S := generalCoupled ρ j₀ i₀ i₁ j₁ b d
            let v := chartPoint ρ b d x t U lam
            (v.topS S (if ρ then 3 else 0)-v.topS S (if ρ then 0 else 3))*(j₁.p*j₁.q*j₁.r) =
              (chartResiduals j₀ i₀ i₁ j₁ b d x t U lam).1 ∧
            (v.topS S (if ρ then 3 else 0)-v.topS S (if ρ then 1 else 2))*(i₁.p*i₁.q*i₁.r) =
              (chartResiduals j₀ i₀ i₁ j₁ b d x t U lam).2 := by
    cases ρ <;> simp only [chartPoint, generalCoupled, Bool.false_eq_true, ite_false, ite_true,
      Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
      Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      initialOfCoords, face, Matrix.cons_val, aff_solve, edge_solve,
      chartResiduals, chartY₀, chartY₁, chartX₁, dot]
    all_goals constructor <;> simp only [hz₀, hz₁, hz₂] <;>
      field_simp [hb, hU 0, hU 1, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2,
        hi₁.1, hi₁.2.1, hi₁.2.2, hj₁.1, hj₁.2.1, hj₁.2.2] <;> ring
  cases ρ
  · simp only [Bool.false_eq_true, ite_false] at he
    simp only [← ha.2.1, ← ha.2.2, sub_self, zero_mul] at he
    exact Prod.ext he.1.symm he.2.symm
  · simp only [ite_true] at he
    simp only [← ha.1, ← ha.2.2, sub_self, zero_mul] at he
    exact Prod.ext he.1.symm he.2.symm

private def testU (k : Fin 4) : Fin 3 → K :=
  ![if k = 0 then 2 else 1, if k = 1 then 2 else 1, if k = 2 then 2 else 1]

attribute [local simp] chartResiduals chartY₀ chartY₁ chartX₁ dot testU Pi.single_apply
local syntax "chart_ring" Lean.Parser.Tactic.simpArgs Lean.Parser.Tactic.simpArgs : tactic
macro_rules
| `(tactic| chart_ring [$hs,*] [$es,*]) =>
  `(tactic| (simp [$es,*]; field_simp [$hs,*]; ring))

/-- Generic consistency forces all common direction weights in the coupling law.
No equality between the four affine parameter triples is assumed. -/
theorem affEdge_weights_necessary [CharZero K] (ρ : Bool)
    {j₀ i₀ i₁ j₁ : FaceData K} {b d : K}
    (hj₀ : j₀.Regular) (hi₀ : i₀.Regular) (hi₁ : i₁.Regular) (hj₁ : j₁.Regular) (hb : b ≠ 0)
    (hGA : GenericAgreeS (generalCoupled ρ j₀ i₀ i₁ j₁ b d)) :
    j₀.r = b ∧ j₁.r = b ∧ j₁.p = j₀.p ∧ j₁.q = j₀.q ∧
    i₁.r = i₀.r ∧ i₁.p = i₀.p ∧ i₁.q = i₀.q ∧ i₀.p = j₀.p ∧ i₀.q = j₀.q := by
  have hU (k : Fin 4) (i : Fin 3) : (testU k i : K) ≠ 0 := by
    fin_cases k <;> fin_cases i <;> norm_num [testU]
  have H (x : Fin 4 → K) (t : Fin 3 → K) (k : Fin 4) (lam : K) :=
    chart_constraints ρ hj₀ hi₀ hi₁ hj₁ hb hGA x t (testU k) lam (hU k)
  have hJ (x : Fin 4 → K) (t : Fin 3 → K) (k : Fin 4) (lam : K) :
      (chartResiduals j₀ i₀ i₁ j₁ b d x t (testU k) lam).1 = 0 :=
    congrArg Prod.fst (H x t k lam)
  have hI (x : Fin 4 → K) (t : Fin 3 → K) (k : Fin 4) (lam : K) :
      (chartResiduals j₀ i₀ i₁ j₁ b d x t (testU k) lam).2 = 0 :=
    congrArg Prod.snd (H x t k lam)
  have hr₁ : j₁.p*j₁.q*(j₁.r-b) = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (Pi.single 3 1) (0) (testU 3) 0).1 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 0).1) * (b*i₀.r) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] []
      _ = 0 := by rw [hJ, hJ]; ring
  have er₁ : j₁.r = b := sub_eq_zero.mp
    ((mul_eq_zero.mp hr₁).resolve_left (mul_ne_zero hj₁.1 hj₁.2.1))
  have hr₀ : j₁.p*j₁.q*(j₀.r-b) = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (Pi.single 3 1) (0) (testU 3) 1).1 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 1).1) * (j₀.r) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₁]
      _ = 0 := by rw [hJ, hJ]; ring
  have er₀ : j₀.r = b := sub_eq_zero.mp
    ((mul_eq_zero.mp hr₀).resolve_left (mul_ne_zero hj₁.1 hj₁.2.1))
  have hjprod : j₀.p*j₀.q-j₁.p*j₁.q = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 0) 1).1 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 1).1) * (j₀.p*j₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, er₁]
      _ = 0 := by rw [hJ, hJ]; ring
  have ejprod : j₁.p*j₁.q = j₀.p*j₀.q := (sub_eq_zero.mp hjprod).symm
  have hjp : j₁.p*(j₀.p*j₀.q)-j₁.p*j₁.q*j₀.p = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 1) 1).1 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 1).1) * (j₀.p*j₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, er₁]
      _ = 0 := by rw [hJ, hJ]; ring
  have hjq : j₁.q*(j₀.p*j₀.q)-j₁.p*j₁.q*j₀.q = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 2) 1).1 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 1).1) * (j₀.p*j₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, er₁]
      _ = 0 := by rw [hJ, hJ]; ring
  rw [ejprod] at hjp hjq
  have ejp : j₁.p = j₀.p := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (j₀.p*j₀.q)*(j₁.p-j₀.p) = 0 by linear_combination hjp)).resolve_left
    exact mul_ne_zero hj₀.1 hj₀.2.1
  have ejq : j₁.q = j₀.q := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (j₀.p*j₀.q)*(j₁.q-j₀.q) = 0 by linear_combination hjq)).resolve_left
    exact mul_ne_zero hj₀.1 hj₀.2.1
  have hiw : i₁.p*i₁.q*(i₁.r-i₀.r) = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (Pi.single 3 1) (0) (testU 3) 0).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 0).2) * (b*i₀.r) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀]
      _ = 0 := by rw [hI, hI]; ring
  have eiw : i₁.r = i₀.r := sub_eq_zero.mp
    ((mul_eq_zero.mp hiw).resolve_left (mul_ne_zero hi₁.1 hi₁.2.1))
  have hiprod : i₀.r*(i₁.p*i₁.q-i₀.p*i₀.q) = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (Pi.single 0 1) (testU 3) 0).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 0).2) * (b*i₀.p*i₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, eiw]
      _ = 0 := by rw [hI, hI]; ring
  have eiprod : i₁.p*i₁.q = i₀.p*i₀.q := sub_eq_zero.mp ((mul_eq_zero.mp hiprod).resolve_left hi₀.2.2)
  have hip : i₀.r*(i₁.p*i₁.q*i₀.p-i₁.p*(i₀.p*i₀.q)) = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (Pi.single 1 1) (testU 3) 0).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 0).2) * (b*i₀.p*i₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, eiw]
      _ = 0 := by rw [hI, hI]; ring
  have hiq : i₀.r*(i₁.p*i₁.q*i₀.q-i₁.q*(i₀.p*i₀.q)) = 0 := by
    calc
      _ = ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (Pi.single 2 1) (testU 3) 0).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 0).2) * (b*i₀.p*i₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, eiw]
      _ = 0 := by rw [hI, hI]; ring
  rw [eiprod] at hip hiq
  have eip : i₁.p = i₀.p := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (i₀.r*i₀.p*i₀.q)*(i₁.p-i₀.p) = 0 by linear_combination -hip)).resolve_left
    exact mul_ne_zero (mul_ne_zero hi₀.2.2 hi₀.1) hi₀.2.1
  have eiq : i₁.q = i₀.q := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (i₀.r*i₀.p*i₀.q)*(i₁.q-i₀.q) = 0 by linear_combination -hiq)).resolve_left
    exact mul_ne_zero (mul_ne_zero hi₀.2.2 hi₀.1) hi₀.2.1
  have hcprod : i₀.r*(j₀.p*j₀.q-i₀.p*i₀.q) = 0 := by
    calc
      _ = (((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 0) 1).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 0) 0).2) - ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 1).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 0).2)) * (b*j₀.p*j₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, eiw, eip, eiq]
      _ = 0 := by rw [hI, hI, hI, hI]; ring
  have ecprod : i₀.p*i₀.q = j₀.p*j₀.q := (sub_eq_zero.mp ((mul_eq_zero.mp hcprod).resolve_left hi₀.2.2)).symm
  have hcp : i₀.r*(i₀.p*(j₀.p*j₀.q)-i₀.p*i₀.q*j₀.p) = 0 := by
    calc
      _ = (((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 1) 1).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 1) 0).2) - ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 1).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 0).2)) * (b*j₀.p*j₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, eiw, eip, eiq]
      _ = 0 := by rw [hI, hI, hI, hI]; ring
  have hcq : i₀.r*(i₀.q*(j₀.p*j₀.q)-i₀.p*i₀.q*j₀.q) = 0 := by
    calc
      _ = (((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 2) 1).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 2) 0).2) - ((chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 1).2 - (chartResiduals j₀ i₀ i₁ j₁ b d (0) (0) (testU 3) 0).2)) * (b*j₀.p*j₀.q) := by chart_ring [hb, hj₀.1, hj₀.2.1, hj₀.2.2, hi₀.1, hi₀.2.1, hi₀.2.2] [er₀, eiw, eip, eiq]
      _ = 0 := by rw [hI, hI, hI, hI]; ring
  rw [ecprod] at hcp hcq
  have ecp : i₀.p = j₀.p := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (i₀.r*j₀.p*j₀.q)*(i₀.p-j₀.p) = 0 by linear_combination hcp)).resolve_left
    exact mul_ne_zero (mul_ne_zero hi₀.2.2 hj₀.1) hj₀.2.1
  have ecq : i₀.q = j₀.q := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (i₀.r*j₀.p*j₀.q)*(i₀.q-j₀.q) = 0 by linear_combination hcq)).resolve_left
    exact mul_ne_zero (mul_ne_zero hi₀.2.2 hj₀.1) hj₀.2.1
  exact ⟨er₀, er₁, ejp, ejq, eiw, eip, eiq, ecp, ecq⟩

/-- Full coupling law: consistency forces common weights and exactly the two
constant equations, for independently parameterized affine facets. -/
theorem affEdge_consistency_iff [CharZero K] (ρ : Bool)
    {j₀ i₀ i₁ j₁ : FaceData K} {b d : K}
    (hj₀ : j₀.Regular) (hi₀ : i₀.Regular) (hi₁ : i₁.Regular) (hj₁ : j₁.Regular) (hb : b ≠ 0) :
    GenericAgreeS (generalCoupled ρ j₀ i₀ i₁ j₁ b d) ↔
      (j₀.r = b ∧ j₁.r = b ∧ j₁.p = j₀.p ∧ j₁.q = j₀.q ∧
       i₁.r = i₀.r ∧ i₁.p = i₀.p ∧ i₁.q = i₀.q ∧ i₀.p = j₀.p ∧ i₀.q = j₀.q) ∧
      Coupling j₀.p j₀.q b d i₀.r j₀.c j₁.c i₀.c i₁.c := by
  have he (h : j₀.r = b ∧ j₁.r = b ∧ j₁.p = j₀.p ∧ j₁.q = j₀.q ∧
       i₁.r = i₀.r ∧ i₁.p = i₀.p ∧ i₁.q = i₀.q ∧ i₀.p = j₀.p ∧ i₀.q = j₀.q) :
      generalCoupled ρ j₀ i₀ i₁ j₁ b d = coupled ρ j₀.p j₀.q b d i₀.r j₀.c j₁.c i₀.c i₁.c := by
    rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    cases ρ <;> simp [generalCoupled, coupled, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  constructor
  · intro hGA
    have h := affEdge_weights_necessary ρ hj₀ hi₀ hi₁ hj₁ hb hGA
    refine ⟨h, ?_⟩
    rw [he h] at hGA
    exact (affEdge_shared_consistency_iff ρ hj₀.1 hj₀.2.1 hb hi₀.2.2).mp hGA
  · rintro ⟨h, hc⟩
    rw [he h]
    exact affEdge_consistent_of_coupling ρ hj₀.1 hj₀.2.1 hb hi₀.2.2 hc

end Rigidity

private theorem affineLabel_eq_of_constant {L₀ L₁ : Label} {p₀ q₀ r₀ c₀ p₁ q₁ r₁ c₁ : ℚ}
    (h₀ : AffineLabel L₀ p₀ q₀ r₀ c₀) (h₁ : AffineLabel L₁ p₁ q₁ r₁ c₁) (hc : c₁ = c₀) :
    L₁ = L₀ := by
  rcases h₀.2.2.2 with ⟨rfl,h₀⟩ | ⟨rfl,h₀,_⟩ <;>
    rcases h₁.2.2.2 with ⟨rfl,h₁⟩ | ⟨rfl,h₁,_⟩ <;> simp_all

/-- Every literal normalized mixed assignment has equal opposite labels and
one of the six patterns. The other orientation reverses the four normals. -/
theorem mixed_normalized_necessary (ρ : Bool) {j₀ i₀ i₁ j₁ : FaceData ℚ} {b d : ℚ}
    {Lⱼ₀ Lᵢ₀ Lᵢ₁ Lⱼ₁ Lₑ : Label}
    (hj₀ : AffineLabel Lⱼ₀ j₀.p j₀.q j₀.r j₀.c)
    (hi₀ : AffineLabel Lᵢ₀ i₀.p i₀.q i₀.r i₀.c)
    (hi₁ : AffineLabel Lᵢ₁ i₁.p i₁.q i₁.r i₁.c)
    (hj₁ : AffineLabel Lⱼ₁ j₁.p j₁.q j₁.r j₁.c) (hE : EdgeLabel Lₑ b d)
    (hGA : GenericAgreeS (generalCoupled ρ j₀ i₀ i₁ j₁ b d)) :
    Lⱼ₁ = Lⱼ₀ ∧ Lᵢ₁ = Lᵢ₀ ∧ ∃ k, mixedBase k = ![Lₑ,Lₑ,Lᵢ₀,Lⱼ₀] := by
  obtain ⟨⟨_,_,_,_,hw,hp,hq,hp₀,hq₀⟩,hc⟩ :=
    (affEdge_consistency_iff ρ ⟨hj₀.1,hj₀.2.1,hj₀.2.2.1⟩
      ⟨hi₀.1,hi₀.2.1,hi₀.2.2.1⟩ ⟨hi₁.1,hi₁.2.1,hi₁.2.2.1⟩
      ⟨hj₁.1,hj₁.2.1,hj₁.2.2.1⟩ hE.1).mp hGA
  have hT₀ (h : i₀.c = 1) : (1+j₀.p)*(1+j₀.q)*(1+i₀.r) = 0 := by
    rcases hi₀.2.2.2 with hA | hT
    · have := hA.2.symm.trans h
      norm_num at this
    · simpa only [hp₀,hq₀] using hT.2.2
  have hT₁ (h : i₁.c = 1) : (1+j₀.p)*(1+j₀.q)*(1+i₀.r) = 0 := by
    rcases hi₁.2.2.2 with hA | hT
    · have := hA.2.symm.trans h
      norm_num at this
    · simpa only [hp,hq,hp₀,hq₀,hw] using hT.2.2
  have he₀ : i₀.c = 0 ∨ i₀.c = 1 :=
    hi₀.2.2.2.imp (fun h ↦ h.2) (fun h ↦ h.2.1)
  have he₁ : i₁.c = 0 ∨ i₁.c = 1 :=
    hi₁.2.2.2.imp (fun h ↦ h.2) (fun h ↦ h.2.1)
  have hd : (d = 0 ∧ b ≠ 0) ∨ (b = -1 ∧ d = 1) := by
    rcases hE.2 with h | h
    · exact Or.inl ⟨h.2,hE.1⟩
    · exact Or.inr h.2
  have he := affEdge_label_constants hc hd he₀ he₁ hT₀ hT₁
  refine ⟨affineLabel_eq_of_constant hj₀ hj₁ he.1,
    affineLabel_eq_of_constant hi₀ hi₁ he.2, ?_⟩
  rcases hE.2 with ⟨rfl,hd⟩ | ⟨rfl,_,_⟩
  · rcases hj₀.2.2.2 with ⟨rfl,_⟩ | ⟨rfl,hc₁,_⟩
    · rcases hi₀.2.2.2 with ⟨rfl,_⟩ | ⟨rfl,_,_⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · have h := hc.1
      rw [hd,hc₁] at h
      norm_num at h
  · rcases hj₀.2.2.2 with ⟨rfl,_⟩ | ⟨rfl,_,_⟩ <;>
      rcases hi₀.2.2.2 with ⟨rfl,_⟩ | ⟨rfl,_,_⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩

end IntegrableSystems.CubeType.O2Face.AffEdgeLaw
