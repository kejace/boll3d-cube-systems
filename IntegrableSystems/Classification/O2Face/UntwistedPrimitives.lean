module

public import IntegrableSystems.Classification.O2Face.UntwistedCrossExclusions
import Mathlib.Tactic

/-!
# Shared primitives for arbitrary-parameter untwisted faces

Classes include nonzero scalar multiples and vertex reversal. Slot derivatives
below are finite differences, so their identities hold in every characteristic.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param
open IntegrableSystems.CubeType.QuarticBinomials Untwisted

noncomputable section

variable {K : Type*} [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- The five parameter families of untwisted faces. -/
inductive FaceClass where
  | lin | miwa | edge | binom | sbkp
  deriving DecidableEq, Fintype

/-- Forget the normalization distinguishing labels within one family. -/
def FaceLabel.cls : FaceLabel → FaceClass
  | .A | .T => .lin
  | .M => .miwa
  | .E | .X => .edge
  | .B => .binom
  | .S => .sbkp

/-- Arbitrary nondegenerate parameters, closed under scaling and reversal.
The explicit closures avoid square-root assumptions for scaling edge quadrics. -/
inductive ClassForm : FaceClass → ((Fin 8 → K) → K) → Prop
  | lin (s p q r c : K) (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
      ClassForm .lin (evalP (u0AffPoly s p q r c))
  | miwa (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
      ClassForm .miwa (miwa a b (-b) b)
  | edge (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
      ClassForm .edge (evalP (u0EdgeQuad a b c))
  | binom (i : Fin 35) (κ μ : K) (hi : i ∈ agreeingIndices)
      (hκ : κ ≠ 0) (hμ : μ ≠ 0) :
      ClassForm .binom (fun f ↦ μ * evalP (binomialPoly i κ) f)
  | sbkp (μ : K) (hμ : μ ≠ 0) :
      ClassForm .sbkp (fun f ↦ μ * schwarzianBKP f)
  | scale {c Q} (h : ClassForm c Q) (μ : K) (hμ : μ ≠ 0) :
      ClassForm c (fun f ↦ μ * Q f)

/-- Lower and upper classes, indexed by facet normal. -/
abbrev ClassWord := Fin 4 → FaceClass × FaceClass

/-- Class membership for all eight facets. -/
def HasClasses (c : ClassWord) (S : Face8System K) : Prop :=
  (∀ n, ClassForm (c n).1 (S.lower (oppFace n))) ∧
    ∀ n, ClassForm (c n).2 (S.upper n)

theorem Untwisted.NormalForm.classForm {l : FaceLabel} {Q : (Fin 8 → K) → K}
    (h : NormalForm l Q) : ClassForm l.cls Q := by
  cases h with
  | affine p q r hp hq hr => exact .lin 1 p q r 0 one_ne_zero hp hq hr
  | essential p q r hp hq hr _ => exact .lin 1 p q r 1 one_ne_zero hp hq hr
  | miwa a b ha hb => exact .miwa a b ha hb
  | edge b hb => exact .edge 1 b 0 one_ne_zero hb
  | exceptional => exact .edge 1 (-1) 1 one_ne_zero (neg_ne_zero.mpr one_ne_zero)
  | binomial i κ hi hκ => simpa [FaceLabel.cls] using ClassForm.binom i κ 1 hi hκ one_ne_zero
  | schwarzian => simpa [FaceLabel.cls] using ClassForm.sbkp (1 : K) one_ne_zero

theorem Untwisted.HasLabels.hasClasses {w : EightWord} {S : Face8System K} (h : HasLabels w S) :
    HasClasses (fun n ↦ ((w n).1.cls, (w n).2.cls)) S :=
  ⟨fun n ↦ (h.1 n).classForm, fun n ↦ (h.2 n).classForm⟩

/-- Scalar multiplication preserves separate affinity. -/
theorem multiAffine_mul_const {Q : (Fin 8 → K) → K} (h : MultiAffine Q) (μ : K) :
    MultiAffine (fun f ↦ μ * Q f) := by
  intro f i y
  dsimp only
  rw [h f i y]
  ring

/-- Vertex reversal preserves separate affinity. -/
theorem multiAffine_reverse {Q : (Fin 8 → K) → K} (h : MultiAffine Q) :
    MultiAffine (fun f ↦ Q (fun i ↦ f (Fin.rev i))) := by
  have hu (f : Fin 8 → K) (i : Fin 8) (y : K) :
      (fun j ↦ update f i y (Fin.rev j)) =
        update (fun j ↦ f (Fin.rev j)) (Fin.rev i) y := by
    funext j
    have he : Fin.rev j = i ↔ j = Fin.rev i := by
      constructor <;> intro he <;> simpa using congrArg Fin.rev he
    simp only [update_apply, he]
  intro f i y
  simp only [hu]
  exact h _ _ _

theorem ClassForm.multiAffine {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) : MultiAffine Q := by
  induction h with
  | lin s p q r c _ _ _ _ => exact multiAffine_evalP (polyMA_u0AffPoly s p q r c)
  | miwa a b _ _ => exact miwa_multiAffine a b (-b) b
  | edge a b c _ _ => exact multiAffine_evalP (polyMA_u0EdgeQuad a b c)
  | binom i κ μ _ _ _ =>
      exact multiAffine_mul_const (multiAffine_evalP (polyMA_binomialPoly i κ)) μ
  | sbkp μ _ => exact multiAffine_mul_const schwarzianBKP_multiAffine μ
  | scale _ μ _ ih => exact multiAffine_mul_const ih μ

theorem HasClasses.multiAffine {c : ClassWord} {S : Face8System K} (h : HasClasses c S) :
    S.MultiAffine := by
  refine ⟨fun l ↦ ?_, fun i ↦ (h.2 i).multiAffine⟩
  have he : oppFace (oppFace l) = l := by fin_cases l <;> rfl
  simpa only [he] using (h.1 (oppFace l)).multiAffine

theorem ClassForm.scale_ne_zero {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) {μ : K} (hμ : μ ≠ 0) :
    ClassForm c (fun f ↦ μ * Q f) := .scale h μ hμ

/-- P1: the cross identity holds for every pair of paths. -/
theorem crossPolyS_eq_zero [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (h : GenericAgreeS S) (i j : Fin 4) : crossPolyS S i j = 0 := by
  obtain ⟨hreg, h1, h2, h3⟩ := (genericAgreeS_iff hS).mp h
  have h0 (k : Fin 4) : crossPolyS S 0 k = 0 := by
    fin_cases k
    · simp [crossPolyS]
    · exact h1
    · exact h2
    · exact h3
  have hA : upperAS S 0 ≠ 0 :=
    (prod_ne_zero_iff.mp (right_ne_zero_of_mul hreg)) 0 (mem_univ _)
  apply (mul_eq_zero.mp (show upperAS S 0 * crossPolyS S i j = 0 from ?_)).resolve_left hA
  have hi := h0 i
  have hj := h0 j
  dsimp [crossPolyS] at hi hj ⊢
  linear_combination upperAS S i * hj - upperAS S j * hi

theorem pole_mismatch [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (h : GenericAgreeS S) (z : Fin 11 → K) {i : Fin 4} (j : Fin 4)
    (hA : eval z (upperAS S i) = 0) (hB : eval z (upperBS S i) ≠ 0) :
    eval z (upperAS S j) = 0 := by
  have he := congrArg (MvPolynomial.eval z) (crossPolyS_eq_zero hS h i j)
  simp only [crossPolyS, map_sub, map_mul, map_zero, hA, mul_zero, sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hB

theorem zero_mismatch [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (h : GenericAgreeS S) (z : Fin 11 → K) {i : Fin 4} (j : Fin 4)
    (hB : eval z (upperBS S i) = 0) (hA : eval z (upperAS S i) ≠ 0) :
    eval z (upperBS S j) = 0 := by
  have he := congrArg (MvPolynomial.eval z) (crossPolyS_eq_zero hS h i j)
  simp only [crossPolyS, map_sub, map_mul, map_zero, hB, zero_mul,
    zero_sub, neg_eq_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hA

/-- Boolean homogenization is linear in each homogeneous coordinate pair,
over an arbitrary coefficient algebra. -/
theorem homog_update_pair_algebra {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) (i : Fin 8) (a b : A) :
    homog Q (update n i a) (update d i b) =
      a * homog Q (update n i 1) (update d i 1) +
        (b - a) * homog Q (update n i 0) (update d i 1) := by
  simp only [homog, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub (x y : A) :
      (fun j ↦ update d i x j - update n i y j) = update (d - n) i (x - y) := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    · simp [update_of_ne hj]
  have key (x y : A) :
      (∏ j ∈ S, update n i y j) * ∏ j ∈ Sᶜ, (update d i x j - update n i y j) =
        (if i ∈ S then y else x - y) *
          ((∏ j ∈ S \ {i}, n j) * ∏ j ∈ Sᶜ \ {i}, (d - n) j) := by
    rw [show (∏ j ∈ Sᶜ, (update d i x j - update n i y j)) =
        ∏ j ∈ Sᶜ, update (d - n) i (x - y) j from by rw [← hsub]]
    by_cases hi : i ∈ S
    · have hi' : i ∉ Sᶜ := by simpa using hi
      rw [Finset.prod_update_of_mem hi, Finset.prod_update_of_notMem hi',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem hi']
      simp only [hi, ↓reduceIte]
      ring
    · have hi' : i ∈ Sᶜ := by simpa using hi
      rw [Finset.prod_update_of_notMem hi, Finset.prod_update_of_mem hi',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem hi]
      simp only [hi, ↓reduceIte]
      ring
  rw [key, key, key]
  split_ifs <;> ring

/-- P4: evaluation on a single pole divisor needs no regularity assumptions. -/
theorem homog_pole {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) (k : Fin 8) (hk : d k = 0) :
    homog Q n d = n k * (homog Q (update n k 1) (update d k 1) -
      homog Q (update n k 0) (update d k 1)) := by
  have he := homog_update_pair_algebra Q n d k (n k) (d k)
  rw [update_eq_self, update_eq_self, hk] at he
  rw [he]
  ring

/-- A polynomial involving a missing variable cannot divide a nonzero polynomial. -/
theorem not_dvd_of_degreeOf {σ : Type*} {h P : MvPolynomial σ K} (v : σ)
    (hh : 0 < h.degreeOf v) (hP : P ≠ 0) (hPv : P.degreeOf v = 0) : ¬ h ∣ P := by
  rintro ⟨q, rfl⟩
  have hn := mul_ne_zero_iff.mp hP
  have hd := degreeOf_mul_eq hn.1 hn.2 (n := v)
  omega

/-- Substitution of one variable changes a polynomial by a multiple of its
 graph equation. No independence assumption on the substituted expression is needed. -/
theorem graph_dvd_sub (v : Fin 11) (g P : MvPolynomial (Fin 11) K) :
    (X v - g) ∣ P - eval₂Hom C (update X v g) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simpa only [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p w hp =>
      rw [map_mul, eval₂Hom_X']
      by_cases hw : w = v
      · subst w
        rw [update_self]
        have h₁ := dvd_mul_right (X v - g) p
        have h₂ := dvd_mul_of_dvd_left hp g
        convert dvd_add h₁ h₂ using 1; ring
      · simpa only [update_of_ne hw, ← sub_mul] using dvd_mul_of_dvd_left hp (X w)

/-- A polynomial independent of a slot has unchanged value after updating that slot. -/
theorem eval_update_of_degreeOf_zero (v : Fin 11) (g : MvPolynomial (Fin 11) K)
    (hg : g.degreeOf v = 0) (z : Fin 11 → K) (t : K) :
    eval (update z v t) g = eval z g := by
  apply eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  have hne : i ≠ v := by
    rintro rfl
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hg
  exact update_of_ne hne t z

/-- A rational graph hypersurface has a point avoiding every polynomial which
is not a multiple of its defining equation. -/
theorem exists_on_graph_eval_ne_zero [Infinite K] (v : Fin 11)
    (g P : MvPolynomial (Fin 11) K) (hg : g.degreeOf v = 0)
    (hP : ¬ (X v - g) ∣ P) :
    ∃ z, eval z (X v - g) = 0 ∧ eval z P ≠ 0 := by
  let φ := eval₂Hom C (update X v g)
  have hn : φ P ≠ 0 := by
    intro he
    apply hP
    simpa only [φ, he, sub_zero] using graph_dvd_sub v g P
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hn
  refine ⟨update z v (eval z g), ?_, ?_⟩
  · simp only [map_sub, eval_X, update_self, eval_update_of_degreeOf_zero v g hg, sub_self]
  · have he : eval z (φ P) = eval (update z v (eval z g)) P := by
      have hh : (MvPolynomial.eval z).comp φ = MvPolynomial.eval (update z v (eval z g)) := by
        ext i
        · simp [φ]
        · by_cases hi : i = v <;> simp [φ, hi, update_of_ne]
      exact RingHom.congr_fun hh P
    rwa [← he]

/-- The constant term in the output vertex. -/
def faceConst (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K := Q (update f 7 0)

/-- Slot partial derivative of a separately affine function, as a finite difference. -/
def slotPartial (Q : (Fin 8 → K) → K) (s : Fin 8) (f : Fin 8 → K) : K :=
  Q (update f s 1) - Q (update f s 0)

/-- Numerator of the slot derivative of the solved output, with the blueprint sign. -/
def faceW (Q : (Fin 8 → K) → K) (s : Fin 8) (f : Fin 8 → K) : K :=
  slotPartial (faceConst Q) s f * slope Q f -
    faceConst Q f * slotPartial (slope Q) s f

/-- The opposite-corner Wronskian, independent of the output vertex. -/
def faceW07 (Q : (Fin 8 → K) → K) : (Fin 8 → K) → K := faceW Q 0

@[simp] theorem faceConst_scale (μ : K) (Q : (Fin 8 → K) → K) (f : Fin 8 → K) :
    faceConst (fun f ↦ μ * Q f) f = μ * faceConst Q f := rfl

@[simp] theorem slope_scale (μ : K) (Q : (Fin 8 → K) → K) (f : Fin 8 → K) :
    slope (fun f ↦ μ * Q f) f = μ * slope Q f := by simp [slope, mul_sub]

@[simp] theorem slotPartial_scale (μ : K) (Q : (Fin 8 → K) → K)
    (s : Fin 8) (f : Fin 8 → K) :
    slotPartial (fun f ↦ μ * Q f) s f = μ * slotPartial Q s f := by
  simp [slotPartial, mul_sub]

@[simp] theorem faceW_scale (μ : K) (Q : (Fin 8 → K) → K) (s : Fin 8) (f : Fin 8 → K) :
    faceW (fun f ↦ μ * Q f) s f = μ ^ 2 * faceW Q s f := by
  simp only [faceW, slotPartial, faceConst, slope]
  ring

/-- The finite-difference definition agrees with the opposite-corner determinant. -/
theorem faceW07_eq {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (f : Fin 8 → K) :
    faceW07 Q f = slotPartial Q 0 f * slope Q f - Q f * slotPartial (slope Q) 0 f := by
  have h₀ := hQ f 7 (f 7)
  have h₁ := hQ (update f 0 1) 7 ((update f 0 1) 7)
  have h₂ := hQ (update f 0 0) 7 ((update f 0 0) 7)
  simp only [update_eq_self] at h₀
  rw [update_eq_self] at h₁ h₂
  simp only [update_of_ne (by decide : (7 : Fin 8) ≠ 0)] at h₁ h₂
  dsimp [faceW07, faceW, slotPartial, faceConst, slope] at *
  rw [h₀, h₁, h₂]
  ring

/-- Affine family: evaluation with arbitrary leading scalar. -/
@[simp] theorem class_lin_eval (s p q r c : K) (f : Fin 8 → K) :
    evalP (u0AffPoly s p q r c) f =
      s * (f 0 + p*f 1 + q*f 2 + r*f 3 + p*q*f 4 + p*r*f 5 + q*r*f 6 + p*q*r*f 7) + c := by
  simp [evalP, u0AffPoly, mul_assoc]

@[simp] theorem class_lin_slope (s p q r c : K) (f : Fin 8 → K) :
    slope (evalP (u0AffPoly s p q r c)) f = s*p*q*r := by
  simp [slope, update]
  ring

@[simp] theorem class_lin_const (s p q r c : K) (f : Fin 8 → K) :
    faceConst (evalP (u0AffPoly s p q r c)) f =
      s * (f 0 + p*f 1 + q*f 2 + r*f 3 + p*q*f 4 + p*r*f 5 + q*r*f 6) + c := by
  simp [faceConst, update]

/-- All eight slot partials, in repository order. -/
theorem class_lin_partial (s p q r c : K) (v : Fin 8) (f : Fin 8 → K) :
    slotPartial (evalP (u0AffPoly s p q r c)) v f =
      s * ![1,p,q,r,p*q,p*r,q*r,p*q*r] v := by
  fin_cases v <;> simp [slotPartial, update] <;> ring

theorem class_lin_W (s p q r c : K) (v : Fin 8) (f : Fin 8 → K) :
    faceW (evalP (u0AffPoly s p q r c)) v f =
      s^2*p*q*r * ![1,p,q,r,p*q,p*r,q*r,0] v := by
  fin_cases v <;> simp [faceW, slotPartial, update] <;> ring

/-- Miwa family in the untwisted orientation. -/
@[simp] theorem class_miwa_eval (a b : K) (f : Fin 8 → K) :
    miwa a b (-b) b f = a*f 0*f 7 + b*(f 1*f 6 - f 2*f 5 + f 3*f 4) := by
  simp [miwa]
  ring

@[simp] theorem class_miwa_slope (a b : K) (f : Fin 8 → K) :
    slope (miwa a b (-b) b) f = a*f 0 := by simp [slope, update]

@[simp] theorem class_miwa_const (a b : K) (f : Fin 8 → K) :
    faceConst (miwa a b (-b) b) f = b*(f 1*f 6 - f 2*f 5 + f 3*f 4) := by
  simp [faceConst, update]

theorem class_miwa_partial (a b : K) (v : Fin 8) (f : Fin 8 → K) :
    slotPartial (miwa a b (-b) b) v f =
      ![a*f 7,b*f 6,-b*f 5,b*f 4,b*f 3,-b*f 2,b*f 1,a*f 0] v := by
  fin_cases v <;> simp [slotPartial, update] <;> ring

theorem class_miwa_W (a b : K) (v : Fin 8) (f : Fin 8 → K) :
    faceW (miwa a b (-b) b) v f =
      a*b * ![-(f 1*f 6-f 2*f 5+f 3*f 4),f 0*f 6,-(f 0*f 5),
        f 0*f 4,f 0*f 3,-(f 0*f 2),f 0*f 1,0] v := by
  fin_cases v <;> simp [faceW, slotPartial, update] <;> ring

/-- Edge family with both nonzero homogeneous parameters left arbitrary. -/
@[simp] theorem class_edge_eval (a b c : K) (f : Fin 8 → K) :
    evalP (u0EdgeQuad a b c) f =
      (a*f 0+b*f 2+c)*(b*f 7+a*f 5+c) - (a*f 1+b*f 4+c)*(a*f 3+b*f 6+c) := by
  simp [evalP, u0EdgeQuad]

@[simp] theorem class_edge_slope (a b c : K) (f : Fin 8 → K) :
    slope (evalP (u0EdgeQuad a b c)) f = b*(a*f 0+b*f 2+c) := by
  simp [slope, update]
  ring

@[simp] theorem class_edge_const (a b c : K) (f : Fin 8 → K) :
    faceConst (evalP (u0EdgeQuad a b c)) f =
      (a*f 0+b*f 2+c)*(a*f 5+c) - (a*f 1+b*f 4+c)*(a*f 3+b*f 6+c) := by
  simp [faceConst, update]

theorem class_edge_partial (a b c : K) (v : Fin 8) (f : Fin 8 → K) :
    slotPartial (evalP (u0EdgeQuad a b c)) v f =
      ![a*(b*f 7+a*f 5+c),-a*(a*f 3+b*f 6+c),b*(b*f 7+a*f 5+c),
        -a*(a*f 1+b*f 4+c),-b*(a*f 3+b*f 6+c),a*(a*f 0+b*f 2+c),
        -b*(a*f 1+b*f 4+c),b*(a*f 0+b*f 2+c)] v := by
  fin_cases v <;> simp [slotPartial, update] <;> ring

theorem class_edge_W (a b c : K) (v : Fin 8) (f : Fin 8 → K) :
    faceW (evalP (u0EdgeQuad a b c)) v f =
      let Y₀ := a*f 0+b*f 2+c
      let Y₁ := a*f 1+b*f 4+c
      let Y₃ := a*f 3+b*f 6+c
      ![a*b*Y₁*Y₃,-a*b*Y₀*Y₃,b^2*Y₁*Y₃,-a*b*Y₀*Y₁,
        -b^2*Y₀*Y₃,a*b*Y₀^2,-b^2*Y₀*Y₁,0] v := by
  fin_cases v <;> simp [faceW, slotPartial, update] <;> ring

/-- Binomial evaluation without enumerating the seven agreeing supports. -/
theorem class_binom_eval (i : Fin 35) (κ μ : K) (f : Fin 8 → K) :
    μ * evalP (binomialPoly i κ) f =
      μ * ((∏ j ∈ support i, f j) - κ * ∏ j ∈ (support i)ᶜ, f j) := by
  rw [evalP_binomialPoly, equation_eq_products]

@[simp] theorem class_binom_slope (i : Fin 35) (κ μ : K) (f : Fin 8 → K) :
    slope (fun f ↦ μ * evalP (binomialPoly i κ) f) f =
      μ * ∏ j ∈ (support i).erase 7, f j := by
  have hi := (support_complement i).2.1
  have hc : (7 : Fin 8) ∉ (support i)ᶜ := by simpa using hi
  simp only [slope, class_binom_eval, prod_update_of_mem hi,
    prod_update_of_notMem hc, sdiff_singleton_eq_erase]
  ring

@[simp] theorem class_binom_const (i : Fin 35) (κ μ : K) (f : Fin 8 → K) :
    faceConst (fun f ↦ μ * evalP (binomialPoly i κ) f) f =
      -(μ*κ) * ∏ j ∈ (support i)ᶜ, f j := by
  have hi := (support_complement i).2.1
  have hc : (7 : Fin 8) ∉ (support i)ᶜ := by simpa using hi
  simp only [faceConst, class_binom_eval, prod_update_of_mem hi,
    prod_update_of_notMem hc]
  ring

/-- Schwarzian slope in factored cubic form. -/
@[simp] theorem class_sbkp_slope (μ : K) (f : Fin 8 → K) :
    slope (fun f ↦ μ * schwarzianBKP f) f =
      μ * (-(f 1-f 3)*(f 5-f 4)*(f 6-f 0) - (f 0-f 5)*(f 4-f 6)*(f 3-f 2)) := by
  simp [slope, schwarzianBKP, update]
  ring

@[simp] theorem class_sbkp_const (μ : K) (f : Fin 8 → K) :
    faceConst (fun f ↦ μ * schwarzianBKP f) f =
      μ * ((f 1-f 3)*f 2*(f 5-f 4)*(f 6-f 0) +
        (f 0-f 5)*(f 4-f 6)*(f 3-f 2)*f 1) := by
  simp [faceConst, schwarzianBKP, update]

/-- All Schwarzian slot partials, expressed as cubics. -/
theorem class_sbkp_partial (μ : K) (v : Fin 8) (f : Fin 8 → K) :
    slotPartial (fun f ↦ μ * schwarzianBKP f) v f = μ *
      ![-(f 1-f 3)*(f 2-f 7)*(f 5-f 4) - (f 4-f 6)*(f 3-f 2)*(f 7-f 1),
        (f 2-f 7)*(f 5-f 4)*(f 6-f 0) + (f 0-f 5)*(f 4-f 6)*(f 3-f 2),
        (f 1-f 3)*(f 5-f 4)*(f 6-f 0) + (f 0-f 5)*(f 4-f 6)*(f 7-f 1),
        -(f 2-f 7)*(f 5-f 4)*(f 6-f 0) - (f 0-f 5)*(f 4-f 6)*(f 7-f 1),
        -(f 1-f 3)*(f 2-f 7)*(f 6-f 0) - (f 0-f 5)*(f 3-f 2)*(f 7-f 1),
        (f 1-f 3)*(f 2-f 7)*(f 6-f 0) + (f 4-f 6)*(f 3-f 2)*(f 7-f 1),
        (f 1-f 3)*(f 2-f 7)*(f 5-f 4) + (f 0-f 5)*(f 3-f 2)*(f 7-f 1),
        -(f 1-f 3)*(f 5-f 4)*(f 6-f 0) - (f 0-f 5)*(f 4-f 6)*(f 3-f 2)] v := by
  fin_cases v <;> simp [slotPartial, schwarzianBKP, update] <;> ring

/-- Solving can use the public constant-term and slope tables directly. -/
theorem solve_eq_neg_faceConst_div (Q : (Fin 8 → K) → K) (f : Fin 8 → K) :
    solve Q f = -faceConst Q f / slope Q f := rfl

/-- The seven Schwarzian Wronskians as products of differences. -/
theorem class_sbkp_W (μ : K) (v : Fin 8) (f : Fin 8 → K) :
    faceW (fun f ↦ μ * schwarzianBKP f) v f = μ^2 *
      ![(f 1-f 2)*(f 1-f 3)*(f 2-f 3)*(f 4-f 5)*(f 4-f 6)*(f 5-f 6),
        -(f 0-f 4)*(f 0-f 5)*(f 2-f 3)^2*(f 4-f 6)*(f 5-f 6),
        (f 0-f 4)*(f 0-f 6)*(f 1-f 3)^2*(f 4-f 5)*(f 5-f 6),
        -(f 0-f 5)*(f 0-f 6)*(f 1-f 2)^2*(f 4-f 5)*(f 4-f 6),
        -(f 0-f 5)*(f 0-f 6)*(f 1-f 2)*(f 1-f 3)*(f 2-f 3)*(f 5-f 6),
        (f 0-f 4)*(f 0-f 6)*(f 1-f 2)*(f 1-f 3)*(f 2-f 3)*(f 4-f 6),
        -(f 0-f 4)*(f 0-f 5)*(f 1-f 2)*(f 1-f 3)*(f 2-f 3)*(f 4-f 5),0] v := by
  fin_cases v <;> simp [faceW, slotPartial, slope, faceConst, schwarzianBKP, update] <;> ring

/-- Differentiation of a squarefree monomial, including absent slots. -/
theorem slotPartial_prod (T : Finset (Fin 8)) (v : Fin 8) (f : Fin 8 → K) :
    slotPartial (fun f ↦ ∏ j ∈ T, f j) v f =
      if v ∈ T then ∏ j ∈ T.erase v, f j else 0 := by
  by_cases hv : v ∈ T
  · simp [slotPartial, prod_update_of_mem hv, hv, sdiff_singleton_eq_erase]
  · simp [slotPartial, prod_update_of_notMem hv, hv]

/-- All binomial slot partials, uniformly in the support. -/
theorem class_binom_partial (i : Fin 35) (κ μ : K) (v : Fin 8) (f : Fin 8 → K) :
    slotPartial (fun f ↦ μ * evalP (binomialPoly i κ) f) v f =
      μ * ((if v ∈ support i then ∏ j ∈ (support i).erase v, f j else 0) -
        κ * (if v ∈ (support i)ᶜ then ∏ j ∈ ((support i)ᶜ).erase v, f j else 0)) := by
  have h₁ := slotPartial_prod (support i) v f
  have h₂ := slotPartial_prod (support i)ᶜ v f
  dsimp only [slotPartial] at h₁ h₂ ⊢
  simp only [class_binom_eval]
  rw [← h₁, ← h₂]
  ring

/-- A slot in the top monomial contributes the positive Wronskian monomial. -/
theorem class_binom_W_mem (i : Fin 35) (κ μ : K) (v : Fin 8)
    (hv : v ∈ support i) (hv7 : v ≠ 7) (f : Fin 8 → K) :
    faceW (fun f ↦ μ * evalP (binomialPoly i κ) f) v f =
      μ^2*κ * (∏ j ∈ (support i)ᶜ, f j) *
        ∏ j ∈ ((support i).erase 7).erase v, f j := by
  have hc : v ∉ (support i)ᶜ := by simpa using hv
  have he : v ∈ (support i).erase 7 := mem_erase.mpr ⟨hv7, hv⟩
  simp only [faceW, slotPartial, class_binom_slope, class_binom_const,
    prod_update_of_notMem hc, prod_update_of_mem he, sdiff_singleton_eq_erase]
  ring

/-- A slot in the complementary monomial contributes the negative monomial. -/
theorem class_binom_W_notMem (i : Fin 35) (κ μ : K) (v : Fin 8)
    (hv : v ∉ support i) (f : Fin 8 → K) :
    faceW (fun f ↦ μ * evalP (binomialPoly i κ) f) v f =
      -(μ^2*κ) * (∏ j ∈ ((support i)ᶜ).erase v, f j) *
        ∏ j ∈ (support i).erase 7, f j := by
  have hc : v ∈ (support i)ᶜ := by simpa using hv
  have he : v ∉ (support i).erase 7 := fun h ↦ hv (mem_of_mem_erase h)
  simp only [faceW, slotPartial, class_binom_slope, class_binom_const,
    prod_update_of_mem hc, prod_update_of_notMem he, sdiff_singleton_eq_erase]
  ring

/-- The affine Wronskians are nonzero at every point. -/
theorem class_lin_W_ne_zero {s p q r : K} (c : K)
    (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (v : Fin 7) (f : Fin 8 → K) :
    faceW (evalP (u0AffPoly s p q r c)) v.castSucc f ≠ 0 := by
  fin_cases v <;> simp [class_lin_W, hs, hp, hq, hr]

/-- Miwa Wronskians are nonzero functions, without an infinitude assumption. -/
theorem class_miwa_W_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (v : Fin 7) :
    faceW (miwa a b (-b) b) v.castSucc ≠ 0 := by
  intro he
  have hz := congrFun he (fun _ ↦ 1)
  fin_cases v <;> simp [class_miwa_W, ha, hb] at hz

/-- Edge Wronskians are nonzero functions for every allowed parameter triple. -/
theorem class_edge_W_ne_zero {a b : K} (c : K) (ha : a ≠ 0) (hb : b ≠ 0) (v : Fin 7) :
    faceW (evalP (u0EdgeQuad a b c)) v.castSucc ≠ 0 := by
  let f : Fin 8 → K := ![(1-c)/a,(1-c)/a,0,(1-c)/a,0,0,0,0]
  have hu : a*((1-c)/a)+c = 1 := by field_simp; ring
  intro he
  have hz := congrFun he f
  fin_cases v <;> simp [class_edge_W, f, hu, ha, hb] at hz

/-- Every binomial Wronskian is a nonzero monomial, uniformly in the support. -/
theorem class_binom_W_ne_zero (i : Fin 35) {κ μ : K}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) (v : Fin 7) :
    faceW (fun f ↦ μ * evalP (binomialPoly i κ) f) v.castSucc ≠ 0 := by
  intro he
  have hz := congrFun he (fun _ ↦ 1)
  by_cases hv : v.castSucc ∈ support i
  · have hv7 : v.castSucc ≠ (7 : Fin 8) := Fin.castSucc_ne_last v
    rw [class_binom_W_mem i κ μ _ hv hv7] at hz
    simp [hκ, hμ] at hz
  · rw [class_binom_W_notMem i κ μ _ hv] at hz
    simp [hκ, hμ] at hz

/-- Schwarzian Wronskians are nonzero functions over an infinite field.
The witness uses four distinct field elements, so no characteristic is excluded. -/
theorem class_sbkp_W_ne_zero [Infinite K] {μ : K} (hμ : μ ≠ 0) (v : Fin 7) :
    faceW (fun f ↦ μ * schwarzianBKP f) v.castSucc ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := ({0,1} : Finset K).exists_notMem
  obtain ⟨d, hd⟩ := ({0,1,t} : Finset K).exists_notMem
  simp only [mem_insert, mem_singleton, not_or] at ht hd
  let f : Fin 8 → K := ![d,0,1,t,0,1,t,0]
  intro he
  have hz := congrFun he f
  rw [class_sbkp_W] at hz
  fin_cases v <;> simp_all [f, sub_eq_zero]
  aesop


/-- Convenient opposite-corner instances of the family table. -/
theorem class_lin_W07_ne_zero {s p q r : K} (c : K)
    (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    faceW07 (evalP (u0AffPoly s p q r c)) ≠ 0 := by
  intro he
  exact class_lin_W_ne_zero c hs hp hq hr 0 (0 : Fin 8 → K) (congrFun he _)

theorem class_miwa_W07_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    faceW07 (miwa a b (-b) b) ≠ 0 := class_miwa_W_ne_zero ha hb 0

theorem class_edge_W07_ne_zero {a b : K} (c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    faceW07 (evalP (u0EdgeQuad a b c)) ≠ 0 := class_edge_W_ne_zero c ha hb 0

theorem class_binom_W07_ne_zero (i : Fin 35) {κ μ : K} (hκ : κ ≠ 0) (hμ : μ ≠ 0) :
    faceW07 (fun f ↦ μ * evalP (binomialPoly i κ) f) ≠ 0 :=
  class_binom_W_ne_zero i hκ hμ 0

theorem class_sbkp_W07_ne_zero [Infinite K] {μ : K} (hμ : μ ≠ 0) :
    faceW07 (fun f ↦ μ * schwarzianBKP f) ≠ 0 := class_sbkp_W_ne_zero hμ 0

/-- Reversal preserves or exchanges the two monomial supports of every
agreeing binomial. Only this finite incidence fact uses the seven-support table. -/
theorem agreeing_support_reverse (i : Fin 35) (hi : i ∈ agreeingIndices) :
    (support i).image Fin.rev = (if 0 ∈ support i then support i else (support i)ᶜ) ∧
    ((support i)ᶜ).image Fin.rev = (if 0 ∈ support i then (support i)ᶜ else support i) := by
  have hall : ∀ i ∈ agreeingIndices,
      (support i).image Fin.rev = (if 0 ∈ support i then support i else (support i)ᶜ) ∧
      ((support i)ᶜ).image Fin.rev = (if 0 ∈ support i then (support i)ᶜ else support i) := by
    decide
  exact hall i hi

/-- Binomial reversal, with its scalar and parameter change made explicit. -/
theorem class_binom_reverse (i : Fin 35) (κ μ : K) (hi : i ∈ agreeingIndices)
    (hκ : κ ≠ 0) :
    (fun f ↦ μ * evalP (binomialPoly i κ) (fun j ↦ f (Fin.rev j))) =
      if 0 ∈ support i then (fun f ↦ μ * evalP (binomialPoly i κ) f)
      else (fun f ↦ (-μ*κ) * evalP (binomialPoly i κ⁻¹) f) := by
  have hprod (T : Finset (Fin 8)) (f : Fin 8 → K) :
      (∏ j ∈ T, f (Fin.rev j)) = ∏ j ∈ T.image Fin.rev, f j :=
    (prod_image Fin.rev_injective.injOn).symm
  have ht := agreeing_support_reverse i hi
  split_ifs with h
  · funext f
    simp only [class_binom_eval, hprod, ht.1, ht.2, h, ↓reduceIte]
  · funext f
    simp only [class_binom_eval, hprod, ht.1, ht.2, h, ↓reduceIte]
    field_simp
    ring

/-- Explicit reversal permutation in local slot order. -/
theorem reverse_slots : (Fin.rev : Fin 8 → Fin 8) = ![7,6,5,4,3,2,1,0] := by
  funext i
  fin_cases i <;> rfl

/-- Reversal stays in the same class; the affine parameters invert and the
edge parameters exchange. Scaling remains an explicit closure constructor. -/
theorem ClassForm.reverse {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) : ClassForm c (fun f ↦ Q (fun i ↦ f (Fin.rev i))) := by
  induction h with
  | lin s p q r c hs hp hq hr =>
      have he : (fun f ↦ evalP (u0AffPoly s p q r c) (fun i ↦ f (Fin.rev i))) =
          evalP (u0AffPoly (s*p*q*r) p⁻¹ q⁻¹ r⁻¹ c) := by
        funext f
        simp only [class_lin_eval, reverse_slots, Matrix.cons_val]
        field_simp
        ring
      rw [he]
      exact .lin _ _ _ _ _ (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hp) hq) hr)
        (inv_ne_zero hp) (inv_ne_zero hq) (inv_ne_zero hr)
  | miwa a b ha hb =>
      have he : (fun f ↦ IntegrableSystems.CubeType.miwa a b (-b) b (fun i ↦ f (Fin.rev i))) =
          IntegrableSystems.CubeType.miwa a b (-b) b := by
        funext f
        simp only [class_miwa_eval, reverse_slots, Matrix.cons_val]
        ring
      rw [he]
      exact .miwa a b ha hb
  | edge a b c ha hb =>
      have he : (fun f ↦ evalP (u0EdgeQuad a b c) (fun i ↦ f (Fin.rev i))) =
          evalP (u0EdgeQuad b a c) := by
        funext f
        simp only [class_edge_eval, reverse_slots, Matrix.cons_val]
        ring
      rw [he]
      exact .edge b a c hb ha
  | binom i κ μ hi hκ hμ =>
      rw [class_binom_reverse i κ μ hi hκ]
      split_ifs
      · exact .binom i κ μ hi hκ hμ
      · exact .binom i κ⁻¹ (-μ*κ) hi (inv_ne_zero hκ) (mul_ne_zero (neg_ne_zero.mpr hμ) hκ)
  | sbkp μ hμ =>
      have he : (fun f ↦ μ * schwarzianBKP (fun i ↦ f (Fin.rev i))) =
          (fun f ↦ (-μ) * schwarzianBKP f) := by
        funext f
        simp only [schwarzianBKP, reverse_slots, Matrix.cons_val]
        ring
      rw [he]
      exact .sbkp (-μ) (neg_ne_zero.mpr hμ)
  | scale _ μ hμ ih => exact .scale ih μ hμ

/-- Every class member has all seven nonzero output Wronskians. -/
theorem ClassForm.W_ne_zero [Infinite K] {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) (v : Fin 7) : faceW Q v.castSucc ≠ 0 := by
  induction h with
  | lin s p q r c hs hp hq hr =>
      intro he
      exact class_lin_W_ne_zero c hs hp hq hr v (0 : Fin 8 → K) (congrFun he _)
  | miwa a b ha hb => exact class_miwa_W_ne_zero ha hb v
  | edge a b c ha hb => exact class_edge_W_ne_zero c ha hb v
  | binom i κ μ _ hκ hμ => exact class_binom_W_ne_zero i hκ hμ v
  | sbkp μ hμ => exact class_sbkp_W_ne_zero hμ v
  | scale h μ hμ ih =>
      intro he
      apply ih
      funext f
      have hf := congrFun he f
      simpa only [faceW_scale, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff',
        OfNat.ofNat_ne_zero, false_and, hμ, false_or] using hf

/-- In particular, every class member determines the opposite corner generically. -/
theorem ClassForm.W07_ne_zero [Infinite K] {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) : faceW07 Q ≠ 0 := h.W_ne_zero 0

/-- Nonzero Wronskian forces a nonzero output slope. -/
theorem ClassForm.slope_ne_zero [Infinite K] {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) : slope Q ≠ 0 := by
  intro he
  apply h.W07_ne_zero
  funext f
  simp [faceW07, faceW, slotPartial, he]

/-- The constant term of a class member is also a nonzero function. -/
theorem ClassForm.faceConst_ne_zero [Infinite K] {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) : faceConst Q ≠ 0 := by
  intro he
  apply h.W07_ne_zero
  funext f
  simp [faceW07, faceW, slotPartial, he]

/-- Common vertex caps force a common computed top wherever the system is regular. -/
theorem genericAgreeS_of_vertex_caps [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (t : K) (A : Fin 4 → (Fin 8 → K) → K)
    (hU : ∀ i f, S.upper i f = A i (update f 7 0) * (f 7 - t))
    (hreg : regPolyS S ≠ 0) : GenericAgreeS S := by
  refine ⟨regPolyS S, hreg, fun z hz ↦ ?_⟩
  have hr := (eval_regPolyS_ne_zero_iff hS z).mp hz
  have ht (i : Fin 4) : (initialOfCoords z).topS S i = t := by
    let f := (initialOfCoords z).upperFaceS S i
    have hs : slope (S.upper i) f = A i (update f 7 0) := by
      simp only [slope, hU, update_self, update_idem]
      ring
    have hn : A i (update f 7 0) ≠ 0 := by
      rw [← hs]
      exact hr.2 i
    change solve (S.upper i) f = t
    rw [solve, hs, hU]
    simp only [update_self, update_idem, zero_sub, mul_neg, neg_neg]
    exact mul_div_cancel_left₀ t hn
  exact ⟨hr, by exact ⟨(ht 0).trans (ht 1).symm,
    (ht 0).trans (ht 2).symm, (ht 0).trans (ht 3).symm⟩⟩

end

end IntegrableSystems.CubeType.O2Face
