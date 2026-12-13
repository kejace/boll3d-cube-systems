module

public import IntegrableSystems.Classification.O2Face.AffineEightFace
public import IntegrableSystems.Classification.O2Face.AffEdgeLaw
import Mathlib.Tactic

/-!
# Literal untwisted face labels, finite census, and a Miwa/affine obstruction

The word index is the increasing facet normal, numbered `0,1,2,3`.
Each pair records the lower and upper labels for that normal. Thus the
lower facet with repository index `l` has word index `oppFace l`.

This file distinguishes the combinatorial predicate `AllowedEightFace`
from polynomial realization and generic agreement. The finite census
alone does not establish the cross-family consistency exclusions.
Only the paired-Miwa/six-affine exclusion is proved below; the general
exclusions and the two full classification equivalences remain unproved.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset
open IntegrableSystems.CubeType.O2Param

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Literal normal-form labels: homogeneous affine, essential affine,
Miwa, ordinary edge, exceptional edge, quartic binomial, Schwarzian BKP. -/
inductive FaceLabel where
  | A | T | M | E | X | B | S
  deriving DecidableEq

instance : Fintype FaceLabel where
  elems := {.A, .T, .M, .E, .X, .B, .S}
  complete l := by cases l <;> simp

namespace Untwisted

open FaceLabel

/-- Four pairs, in increasing normal order, lower facet first. -/
abbrev EightWord := Fin 4 → FaceLabel × FaceLabel

/-- A word with equal labels on opposite facets. -/
abbrev OppositeWord := Fin 4 → FaceLabel

/-- Repeat each label on its opposite facet. -/
def doubleWord (w : OppositeWord) : EightWord := fun i ↦ (w i, w i)

/-- The digit convention of `AffineEightFace`: `0,1,2,3 = AA,AT,TA,TT`. -/
def affinePair : Fin 4 → FaceLabel × FaceLabel :=
  ![(A,A), (A,T), (T,A), (T,T)]

/-- Include an eight-face affine digit word in the seven-letter alphabet. -/
def affineWord (w : AffineEightFace.Word) : EightWord := fun i ↦ affinePair (w i)

/-- Include the affine/edge alphabet without changing literal labels. -/
def ofAffEdge : AffEdgeLaw.Label → FaceLabel
  | .A => A
  | .T => T
  | .E => E
  | .X => X

/-- Include an opposite-equal affine/edge word. -/
def affEdgeWord (w : AffEdgeLaw.LabelWord) : OppositeWord := fun i ↦ ofAffEdge (w i)

/-- The four placements with a pair of Miwa facets and six binomial facets. -/
def miwaBinomialWord (j : Fin 4) : OppositeWord := fun i ↦ if i = j then M else B

/-- The 142 permitted pure-affine words. -/
def affineWords : Finset EightWord :=
  (univ.filter AffineEightFace.Permitted).image affineWord

/-- The four pure-edge words, independently choosing the label of each group. -/
def pureEdgeWords : Finset OppositeWord :=
  univ.image fun p : Bool × Bool ↦ affEdgeWord (AffEdgeLaw.pureWord p.1 p.2)

/-- The six mixed words in each of the two increasing-axis orientations. -/
def mixedWords : Finset OppositeWord :=
  univ.image fun p : Bool × Fin 6 ↦ affEdgeWord (AffEdgeLaw.mixedWord p.1 p.2)

/-- Four paired Miwa/binomial placements and the three homogeneous words. -/
def nonlinearWords : Finset OppositeWord :=
  (univ.image miwaBinomialWord) ∪ {fun _ ↦ M, fun _ ↦ B, fun _ ↦ S}

/-- The 23 non-affine words, all opposite-equal. -/
def otherWords : Finset OppositeWord := pureEdgeWords ∪ mixedWords ∪ nonlinearWords

/-- The exact finite union used in the eight-face label census. -/
def eightWords : Finset EightWord := affineWords ∪ otherWords.image doubleWord

/-- The sixteen pure-affine opposite-equal words. -/
def affineOppositeWords : Finset OppositeWord :=
  univ.image fun w : Fin 4 → Bool ↦ fun i ↦ if w i then T else A

/-- The exact finite union used in the opposite-equal label census. -/
def oppositeWords : Finset OppositeWord := affineOppositeWords ∪ otherWords

end Untwisted

/-- The disjoint union of the 142 affine, 4 edge, 12 mixed affine/edge,
4 paired Miwa/binomial, and 3 homogeneous words. -/
def AllowedEightFace (w : Fin 4 → FaceLabel × FaceLabel) : Prop := w ∈ Untwisted.eightWords

/-- The 16 affine and 23 remaining opposite-equal words. -/
def AllowedOppositeEqual (w : Fin 4 → FaceLabel) : Prop := w ∈ Untwisted.oppositeWords

instance (w : Fin 4 → FaceLabel × FaceLabel) : Decidable (AllowedEightFace w) :=
  inferInstanceAs (Decidable (w ∈ Untwisted.eightWords))

instance (w : Fin 4 → FaceLabel) : Decidable (AllowedOppositeEqual w) :=
  inferInstanceAs (Decidable (w ∈ Untwisted.oppositeWords))

namespace Untwisted

open FaceLabel

/-- The inclusion of opposite-equal words is injective. -/
theorem doubleWord_injective : Injective doubleWord := by
  intro w v h
  exact funext fun i ↦ congrArg Prod.fst (congrFun h i)

/-- An explicit union description, independent of the finite-set encoding. -/
theorem allowed_eightFace_iff (w : EightWord) : AllowedEightFace w ↔
    (∃ a : AffineEightFace.Word, AffineEightFace.Permitted a ∧ affineWord a = w) ∨
    (∃ p : Bool × Bool,
      doubleWord (affEdgeWord (AffEdgeLaw.pureWord p.1 p.2)) = w) ∨
    (∃ p : Bool × Fin 6,
      doubleWord (affEdgeWord (AffEdgeLaw.mixedWord p.1 p.2)) = w) ∨
    (∃ j, doubleWord (miwaBinomialWord j) = w) ∨
    w = doubleWord (fun _ ↦ M) ∨ w = doubleWord (fun _ ↦ B) ∨
      w = doubleWord (fun _ ↦ S) := by
  simp only [AllowedEightFace, eightWords, otherWords, affineWords, pureEdgeWords,
    mixedWords, nonlinearWords, Finset.image_union, mem_union, mem_image, mem_filter,
    mem_univ, true_and, Finset.image_image, Function.comp_def, Finset.image_insert, image_singleton,
    mem_insert, mem_singleton, or_assoc]

private theorem affinePair_diagonal (a : Fin 4) (l : FaceLabel) :
    affinePair a = (l,l) ↔ (a = 0 ∧ l = A) ∨ (a = 3 ∧ l = T) := by
  have h : ∀ a : Fin 4, ∀ l : FaceLabel,
      affinePair a = (l,l) ↔ (a = 0 ∧ l = A) ∨ (a = 3 ∧ l = T) := by decide
  exact h a l

private theorem affineOpposite_permitted : ∀ v : Fin 4 → Bool,
    AffineEightFace.Permitted (fun i ↦ if v i then 3 else 0) := by decide

private theorem double_mem_affine (w : OppositeWord) :
    doubleWord w ∈ affineWords ↔ w ∈ affineOppositeWords := by
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := mem_image.mp h
    refine mem_image.mpr ⟨fun i ↦ decide (a i = 3), mem_univ _, ?_⟩
    funext i
    have hi := (affinePair_diagonal (a i) (w i)).mp (congrFun ha i)
    rcases hi with ⟨hi, hl⟩ | ⟨hi, hl⟩ <;> simp [hi, hl]
  · intro h
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨fun i ↦ if v i then 3 else 0,
      mem_filter.mpr ⟨mem_univ _, affineOpposite_permitted v⟩, ?_⟩
    funext i
    cases h : v i <;> simp [affineWord, doubleWord, h, affinePair]

/-- The opposite-equal predicate is exactly the restriction of the eight-face one. -/
theorem allowed_double_iff (w : OppositeWord) :
    AllowedEightFace (doubleWord w) ↔ AllowedOppositeEqual w := by
  simp only [AllowedEightFace, AllowedOppositeEqual, eightWords, oppositeWords, mem_union,
    double_mem_affine, mem_image, doubleWord_injective.eq_iff, exists_eq_right]

/-- The affine and non-affine parts have the indicated sizes, with no overlap. -/
theorem eightWord_census :
    affineWords.card = 142 ∧ pureEdgeWords.card = 4 ∧ mixedWords.card = 12 ∧
    nonlinearWords.card = 7 ∧ otherWords.card = 23 ∧
    Disjoint affineWords (otherWords.image doubleWord) ∧ eightWords.card = 165 := by
  decide +kernel

/-- The opposite-equal census uses sixteen affine words. -/
theorem oppositeWord_census :
    affineOppositeWords.card = 16 ∧ Disjoint affineOppositeWords otherWords ∧
    oppositeWords.card = 39 := by
  decide +kernel

end Untwisted

/-- Exactly 165 literal label words in the specified combinatorial union. -/
theorem allowed_eightFace_card :
    Fintype.card {w : Fin 4 → FaceLabel × FaceLabel // AllowedEightFace w} = 165 := by
  rw [Fintype.card_of_subtype (p := AllowedEightFace) Untwisted.eightWords
    (fun _ ↦ Iff.rfl)]
  exact Untwisted.eightWord_census.2.2.2.2.2.2

/-- Exactly 39 opposite-equal words in the specified combinatorial union. -/
theorem allowed_oppositeEqual_card :
    Fintype.card {w : Fin 4 → FaceLabel // AllowedOppositeEqual w} = 39 := by
  rw [Fintype.card_of_subtype (p := AllowedOppositeEqual) Untwisted.oppositeWords
    (fun _ ↦ Iff.rfl)]
  exact Untwisted.oppositeWord_census.2.2

namespace Untwisted

open FaceLabel IntegrableSystems.CubeType.QuarticBinomials

section NormalForms

variable {K : Type*} [Field K]

/-- A literal paper normal form. All parameters that control dependence on a
vertex are nonzero. `T` has constant one and zero sum of vertex coefficients;
`X` has the fixed parameters `b = -1, d = 1`. No incidence changes are included. -/
inductive NormalForm : FaceLabel → ((Fin 8 → K) → K) → Prop
  | affine (p q r : K) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
      NormalForm A (evalP (u0AffPoly 1 p q r 0))
  | essential (p q r : K) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
      (he : (1+p)*(1+q)*(1+r) = 0) : NormalForm T (evalP (u0AffPoly 1 p q r 1))
  | miwa (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : NormalForm M (miwa a b (-b) b)
  | edge (b : K) (hb : b ≠ 0) : NormalForm E (evalP (u0EdgeQuad 1 b 0))
  | exceptional : NormalForm X (evalP (u0EdgeQuad (1 : K) (-1) 1))
  | binomial (i : Fin 35) (κ : K) (hi : i ∈ agreeingIndices) (hκ : κ ≠ 0) :
      NormalForm B (evalP (binomialPoly i κ))
  | schwarzian : NormalForm S (schwarzianBKP (K := K))

/-- Each admissible rule is affine separately in all eight vertex variables. -/
theorem NormalForm.multiAffine {l : FaceLabel} {Q : (Fin 8 → K) → K}
    (h : NormalForm l Q) : MultiAffine Q := by
  cases h with
  | affine p q r _ _ _ => exact multiAffine_evalP (polyMA_u0AffPoly 1 p q r 0)
  | essential p q r _ _ _ _ => exact multiAffine_evalP (polyMA_u0AffPoly 1 p q r 1)
  | miwa a b _ _ => exact miwa_multiAffine a b (-b) b
  | edge b _ => exact multiAffine_evalP (polyMA_u0EdgeQuad 1 b 0)
  | exceptional => exact multiAffine_evalP (polyMA_u0EdgeQuad 1 (-1) 1)
  | binomial i κ _ _ => exact multiAffine_evalP (polyMA_binomialPoly i κ)
  | schwarzian => exact schwarzianBKP_multiAffine

/-- Every facet of the system carries the assigned literal normal form.
The reversal on lower indices aligns the repository convention with normals. -/
def HasLabels (w : EightWord) (S : Face8System K) : Prop :=
  (∀ n, NormalForm (w n).1 (S.lower (oppFace n))) ∧
  ∀ n, NormalForm (w n).2 (S.upper n)

/-- The semantic existence predicate for eight independent normalized facets. -/
def AdmitsEightFace (K : Type*) [Field K] (w : EightWord) : Prop :=
  ∃ S : Face8System K, HasLabels w S ∧ GenericAgreeS S

/-- The semantic existence predicate for equal opposite polynomials.
Polynomial equality here is stronger than equality of opposite labels. -/
def AdmitsOppositeEqual (K : Type*) [Field K] (w : OppositeWord) : Prop :=
  ∃ Q : Fin 4 → (Fin 8 → K) → K,
    (∀ n, NormalForm (w n) (Q (oppFace n))) ∧ GenericAgreeS (face4System Q)

/-- Correctly labelled systems are multiaffine, including all lower facets. -/
theorem HasLabels.multiAffine {w : EightWord} {S : Face8System K} (h : HasLabels w S) :
    S.MultiAffine := by
  refine ⟨fun l ↦ ?_, fun i ↦ (h.2 i).multiAffine⟩
  have hn : oppFace (oppFace l) = l := by fin_cases l <;> rfl
  simpa only [hn] using (h.1 (oppFace l)).multiAffine

/-- Equal opposite polynomials give an eight-face realization of the doubled word. -/
theorem admitsEightFace_of_oppositeEqual {w : OppositeWord}
    (h : AdmitsOppositeEqual K w) : AdmitsEightFace K (doubleWord w) := by
  obtain ⟨Q, hQ, hGA⟩ := h
  exact ⟨face4System Q, ⟨hQ, hQ⟩, hGA⟩

end NormalForms

section MiwaAffineObstruction

variable {K : Type*} [Field K]

/-- Two opposite Miwa facets, with six completely independent affine facets.
The affine constants are arbitrary, so the obstruction also covers essential
facets and affine equations outside the normalized label alphabet. -/
noncomputable def miwaAffineSystem (L U : Fin 3 → AffEdgeLaw.FaceData K) (aL bL aU bU : K) :
    Face8System K where
  lower := ![miwa aL bL (-bL) bL,
    AffEdgeLaw.aff (L 0).p (L 0).q (L 0).r (L 0).c,
    AffEdgeLaw.aff (L 1).p (L 1).q (L 1).r (L 1).c,
    AffEdgeLaw.aff (L 2).p (L 2).q (L 2).r (L 2).c]
  upper := ![AffEdgeLaw.aff (U 0).p (U 0).q (U 0).r (U 0).c,
    AffEdgeLaw.aff (U 1).p (U 1).q (U 1).r (U 1).c,
    AffEdgeLaw.aff (U 2).p (U 2).q (U 2).r (U 2).c,
    miwa aU bU (-bU) bU]

private theorem affine_eval (p q r c : K) (f : Fin 8 → K) :
    AffEdgeLaw.aff p q r c f = f 0 + p*f 1 + q*f 2 + r*f 3 +
      p*q*f 4 + p*r*f 5 + q*r*f 6 + p*q*r*f 7 + c := by
  simp [AffEdgeLaw.aff, evalP, u0AffPoly]

private theorem affine_slope (p q r c : K) (f : Fin 8 → K) :
    slope (AffEdgeLaw.aff p q r c) f = p*q*r := by
  simp [slope, affine_eval, update]

private theorem affine_solve (p q r c : K) (f : Fin 8 → K) :
    solve (AffEdgeLaw.aff p q r c) f =
      -(f 0 + p*f 1 + q*f 2 + r*f 3 + p*q*f 4 + p*r*f 5 + q*r*f 6 + c) / (p*q*r) := by
  simp [solve, affine_slope, affine_eval, update]

private theorem miwaAffine_multiAffine (L U : Fin 3 → AffEdgeLaw.FaceData K)
    (aL bL aU bU : K) : (miwaAffineSystem L U aL bL aU bU).MultiAffine := by
  constructor
  · intro l
    fin_cases l
    · exact miwa_multiAffine _ _ _ _
    · exact multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _)
    · exact multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _)
    · exact multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _)
  · intro i
    fin_cases i
    · exact multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _)
    · exact multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _)
    · exact multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _)
    · exact miwa_multiAffine _ _ _ _

private def affineMiwaProbe (s t : K) : Initial K := ⟨1,0,0,0,1,0,0,t,s,0,0⟩

private theorem affineMiwaProbe_regular (L U : Fin 3 → AffEdgeLaw.FaceData K)
    (hL : ∀ i, (L i).Regular) (hU : ∀ i, (U i).Regular)
    {aL aU : K} (haL : aL ≠ 0) (haU : aU ≠ 0) (bL bU s t : K) :
    (affineMiwaProbe s t).EightSlopeRegularS (miwaAffineSystem L U aL bL aU bU) := by
  have hLp (i : Fin 3) : (L i).p * (L i).q * (L i).r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hL i).1 (hL i).2.1) (hL i).2.2
  have hUp (i : Fin 3) : (U i).p * (U i).q * (U i).r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hU i).1 (hU i).2.1) (hU i).2.2
  constructor
  · intro l
    fin_cases l <;>
      simp [miwaAffineSystem, affineMiwaProbe, Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        affine_slope, miwa_slope, face, haL, hLp]
  · intro i
    fin_cases i <;>
      simp [miwaAffineSystem, affineMiwaProbe, Initial.upperFaceS,
        affine_slope, miwa_slope, face, haU, hUp]

private noncomputable def affineMiwaResidual (L U : Fin 3 → AffEdgeLaw.FaceData K)
    (aL bL aU bU s t : K) : K :=
  (affineMiwaProbe s t).topS (miwaAffineSystem L U aL bL aU bU) 0 -
    (affineMiwaProbe s t).topS (miwaAffineSystem L U aL bL aU bU) 3

private theorem affineMiwa_mixed_difference (L U : Fin 3 → AffEdgeLaw.FaceData K)
    (aL bL aU bU : K) (hL : (L 2).Regular) (haU : aU ≠ 0) :
    affineMiwaResidual L U aL bL aU bU 1 1 -
      affineMiwaResidual L U aL bL aU bU 1 0 -
      affineMiwaResidual L U aL bL aU bU 0 1 +
      affineMiwaResidual L U aL bL aU bU 0 0 = -(bU / (aU * (L 2).r)) := by
  simp [affineMiwaResidual, affineMiwaProbe, Initial.topS, Initial.upperFaceS,
    Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
    miwaAffineSystem, face, affine_solve, miwa_solve, div_eq_mul_inv]
  ring_nf
  field_simp [hL.1, hL.2.1, hL.2.2, haU]

/-- A pair of Miwa facets cannot coexist with six independent full-support
affine facets. Four specializations isolate the mixed coefficient
`-bU / (aU * (L 2).r)`, which cannot vanish under the admissibility guards.
No equality between opposite affine coefficients or constants is assumed. -/
theorem not_genericAgreeS_miwaAffine [Infinite K]
    (L U : Fin 3 → AffEdgeLaw.FaceData K)
    (hL : ∀ i, (L i).Regular) (hU : ∀ i, (U i).Regular)
    {aL aU bU : K} (haL : aL ≠ 0) (haU : aU ≠ 0) (hbU : bU ≠ 0) (bL : K) :
    ¬ GenericAgreeS (miwaAffineSystem L U aL bL aU bU) := by
  intro hGA
  have hres (s t : K) : affineMiwaResidual L U aL bL aU bU s t = 0 := by
    apply sub_eq_zero.mpr
    have hr := affineMiwaProbe_regular L U hL hU haL haU bL bU s t
    have hagree : (affineMiwaProbe s t).AgreeS (miwaAffineSystem L U aL bL aU bU) := by
      by_contra hn
      exact not_genericAgreeS_of_regular_disagree
        (miwaAffine_multiAffine L U aL bL aU bU) _ hr hn hGA
    exact hagree.2.2
  have hd := affineMiwa_mixed_difference L U aL bL aU bU (hL 2) haU
  rw [hres 1 1, hres 1 0, hres 0 1, hres 0 0] at hd
  have hn : -(bU / (aU * (L 2).r)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hbU (mul_ne_zero haU (hL 2).2.2))
  exact hn (by simpa using hd.symm)

private theorem affine_parameters {l : FaceLabel} {Q : (Fin 8 → K) → K}
    (hl : l = A ∨ l = T) (h : NormalForm l Q) :
    ∃ a : AffEdgeLaw.FaceData K, a.Regular ∧ Q = AffEdgeLaw.aff a.p a.q a.r a.c := by
  rcases hl with rfl | rfl
  · cases h with
    | affine p q r hp hq hr => exact ⟨⟨p,q,r,0⟩, ⟨hp,hq,hr⟩, rfl⟩
  · cases h with
    | essential p q r hp hq hr _ => exact ⟨⟨p,q,r,1⟩, ⟨hp,hq,hr⟩, rfl⟩

private theorem miwa_parameters {Q : (Fin 8 → K) → K} (h : NormalForm M Q) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ Q = miwa a b (-b) b := by
  cases h with
  | miwa a b ha hb => exact ⟨a,b,ha,hb,rfl⟩

/-- Label-level exclusion for two Miwa facets normal to direction four and
six independently labelled affine facets. This excludes all 64 choices of
`A` and `T` on those six facets, with unrestricted admissible parameters. -/
theorem not_admits_miwa_affine_pair [Infinite K] (w : EightWord)
    (hM : w 3 = (M,M))
    (hA : ∀ i, i ≠ 3 → ((w i).1 = A ∨ (w i).1 = T) ∧
      ((w i).2 = A ∨ (w i).2 = T)) : ¬ AdmitsEightFace K w := by
  classical
  rintro ⟨S,hS,hGA⟩
  obtain ⟨aL,bL,haL,_,hML⟩ := miwa_parameters (by simpa [hM, oppFace] using hS.1 3)
  obtain ⟨aU,bU,haU,hbU,hMU⟩ := miwa_parameters (by simpa [hM] using hS.2 3)
  have hl (i : Fin 3) : ∃ a : AffEdgeLaw.FaceData K,
      a.Regular ∧ S.lower i.succ = AffEdgeLaw.aff a.p a.q a.r a.c := by
    have hn : oppFace i.succ ≠ 3 := by fin_cases i <;> decide
    have he : oppFace (oppFace i.succ) = i.succ := by fin_cases i <;> rfl
    apply affine_parameters (hA _ hn).1
    simpa only [he] using hS.1 (oppFace i.succ)
  have hu (i : Fin 3) : ∃ a : AffEdgeLaw.FaceData K,
      a.Regular ∧ S.upper i.castSucc = AffEdgeLaw.aff a.p a.q a.r a.c := by
    have hn : i.castSucc ≠ 3 := by fin_cases i <;> decide
    exact affine_parameters (hA _ hn).2 (hS.2 i.castSucc)
  choose L hL hLeq using hl
  choose U hU hUeq using hu
  have he : S = miwaAffineSystem L U aL bL aU bU := by
    change FaceSystem.mk S.lower S.upper = FaceSystem.mk _ _
    apply congrArg₂ FaceSystem.mk
    · funext l
      fin_cases l
      · exact hML
      · exact hLeq 0
      · exact hLeq 1
      · exact hLeq 2
    · funext i
      fin_cases i
      · exact hUeq 0
      · exact hUeq 1
      · exact hUeq 2
      · exact hMU
  rw [he] at hGA
  exact not_genericAgreeS_miwaAffine L U hL hU haL haU hbU bL hGA

end MiwaAffineObstruction

end Untwisted

end IntegrableSystems.CubeType.O2Face
