module

public import IntegrableSystems.Classification.O2Face.UntwistedPrimitives
public import IntegrableSystems.Classification.O2Face.VertexScale16
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Label bridges independent of antipodal duality

Affine forward evolution supplies an eleven-dimensional family of solutions of
all eight facet equations. The second bridge uses equality within the edge
group and the existing affine–edge rigidity theorem.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial Submodule
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param Untwisted
open AffineEightFace (Vertex Facet)

noncomputable section

variable {K : Type*} [Field K]

/-- The partner normal in either edge group. -/
def labelSigma : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- Boolean vertices in the repository's weight order. -/
def labelVertex : Fin 16 → Vertex :=
  ![![false,false,false,false], ![true,false,false,false],
    ![false,true,false,false], ![false,false,true,false], ![false,false,false,true],
    ![true,true,false,false], ![true,false,true,false], ![true,false,false,true],
    ![false,true,true,false], ![false,true,false,true], ![false,false,true,true],
    ![true,true,true,false], ![true,true,false,true], ![true,false,true,true],
    ![false,true,true,true], ![true,true,true,true]]

/-- Identification of weight-ordered and Boolean vertices. -/
def labelVertexEquiv : Fin 16 ≃ Vertex :=
  Equiv.ofBijective labelVertex (by decide +kernel)

/-- Local slots as Boolean vertices on a global facet. -/
def labelFacetVertex (f : Facet) (j : Fin 8) : Vertex :=
  labelVertex (if f.2 then upperVertex f.1 j else lowerVertex (oppFace f.1) j)

/-- Each local slot identifies a different global vertex. -/
theorem labelFacetVertex_injective (f : Facet) : Injective (labelFacetVertex f) := by
  have h : ∀ f : Facet, Injective (labelFacetVertex f) := by decide +kernel
  exact h f

/-- The eight local slots are exactly the vertices incident to the facet. -/
theorem labelFacetVertex_range (f : Facet) (v : Vertex) :
    (∃ j, labelFacetVertex f j = v) ↔ v f.1 = f.2 := by
  have h : ∀ (f : Facet) (v : Vertex),
      (∃ j, labelFacetVertex f j = v) ↔ v f.1 = f.2 := by decide +kernel
  exact h f v

/-- The equation attached to a facet indexed by its normal and side. -/
def facetRule (S : Face8System K) (f : Facet) : (Fin 8 → K) → K :=
  if f.2 then S.upper f.1 else S.lower (oppFace f.1)

/-- The constant column of the eight affine equations. -/
def facetConst (S : Face8System K) (f : Facet) : K := facetRule S f 0

/-- Coefficients embedded in the sixteen global vertex coordinates. -/
def facetMatrix (S : Face8System K) (f : Facet) (v : Vertex) : K :=
  ∑ j : Fin 8, if labelFacetVertex f j = v then slotPartial (facetRule S f) j 0 else 0

/-- Summing a row is the same as summing its eight local coefficients. -/
theorem facetMatrix_mul (S : Face8System K) (f : Facet) (y : Vertex → K) :
    ∑ v, facetMatrix S f v * y v =
      ∑ j, slotPartial (facetRule S f) j 0 * y (labelFacetVertex f j) := by
  classical
  simp only [facetMatrix, sum_mul]
  rw [sum_comm]
  congr 1
  ext j
  simp [ite_mul]

/-- Eight normalized affine faces with nonzero direction weights. -/
def AffineFacets (S : Face8System K) : Prop :=
  ∀ n, (∃ p q r c, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
    S.lower n = evalP (u0AffPoly 1 p q r c)) ∧
    (∃ p q r c, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
    S.upper n = evalP (u0AffPoly 1 p q r c))

/-- Facet-indexed form of the affine hypothesis. -/
theorem AffineFacets.facet {S : Face8System K} (hS : AffineFacets S) (f : Facet) :
    ∃ p q r c, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      facetRule S f = evalP (u0AffPoly 1 p q r c) := by
  rcases f with ⟨n, b⟩
  cases b
  · exact (hS (oppFace n)).1
  · exact (hS n).2

/-- The embedded row evaluates the affine part of its face equation. -/
theorem affine_facet_eval {S : Face8System K} (hS : AffineFacets S)
    (f : Facet) (y : Vertex → K) :
    facetRule S f (fun j ↦ y (labelFacetVertex f j)) =
      (∑ v, facetMatrix S f v * y v) + facetConst S f := by
  obtain ⟨p,q,r,c,_,_,_,hf⟩ := hS.facet f
  rw [facetMatrix_mul]
  simp [facetConst, hf, class_lin_partial, Fin.sum_univ_succ, class_lin_eval]
  ring

/-- Every incident coefficient is nonzero. -/
theorem affine_facet_support {S : Face8System K} (hS : AffineFacets S) :
    AffineEightFace.FullFacetSupport (facetMatrix S) := by
  classical
  intro f v
  obtain ⟨p,q,r,c,hp,hq,hr,hf⟩ := hS.facet f
  rw [← labelFacetVertex_range]
  by_cases hv : ∃ j, labelFacetVertex f j = v
  · obtain ⟨j,rfl⟩ := hv
    have hj (k : Fin 8) : labelFacetVertex f k = labelFacetVertex f j ↔ k = j :=
      (labelFacetVertex_injective f).eq_iff
    simp only [facetMatrix, hj, sum_ite_eq', mem_univ, ite_true, hf,
      class_lin_partial, one_mul]
    fin_cases j <;> simp [hp,hq,hr]
  · simp [facetMatrix, not_exists.mp hv]

/-- Constant slopes make every initial point regular. -/
theorem affine_regular {S : Face8System K} (hS : AffineFacets S) (z : Fin 11 → K) :
    (initialOfCoords z).EightSlopeRegularS S := by
  constructor <;> intro n
  · obtain ⟨p,q,r,c,hp,hq,hr,hn⟩ := (hS n).1
    simp [hn, class_lin_slope, hp,hq,hr]
  · obtain ⟨p,q,r,c,hp,hq,hr,hn⟩ := (hS n).2
    simp [hn, class_lin_slope, hp,hq,hr]

/-- Affine faces are multiaffine in the sense used by generic agreement. -/
theorem AffineFacets.multiAffine {S : Face8System K} (hS : AffineFacets S) :
    S.MultiAffine := by
  constructor <;> intro n
  · obtain ⟨p,q,r,c,_,_,_,hn⟩ := (hS n).1
    rw [hn]
    exact multiAffine_evalP (polyMA_u0AffPoly 1 p q r c)
  · obtain ⟨p,q,r,c,_,_,_,hn⟩ := (hS n).2
    rw [hn]
    exact multiAffine_evalP (polyMA_u0AffPoly 1 p q r c)

/-- Agreement holds at every point when all slopes are constant and nonzero. -/
theorem affine_agree [Infinite K] {S : Face8System K} (hS : AffineFacets S)
    (h : GenericAgreeS S) (z : Fin 11 → K) : (initialOfCoords z).AgreeS S := by
  by_contra hn
  exact not_genericAgreeS_of_regular_disagree hS.multiAffine _ (affine_regular hS z) hn h

/-- The sixteen values obtained by forward evolution, retaining upper top zero. -/
def labelForwardValues (S : Face8System K) (z : Fin 11 → K) : Fin 16 → K :=
  ![z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 9,z 10,
    (initialOfCoords z).lowerSolveS S 0, (initialOfCoords z).lowerSolveS S 1,
    (initialOfCoords z).lowerSolveS S 2, (initialOfCoords z).lowerSolveS S 3,
    (initialOfCoords z).topS S 0]

/-- Forward evolution in Boolean vertex coordinates. -/
def labelForward (S : Face8System K) (z : Fin 11 → K) (v : Vertex) : K :=
  labelForwardValues S z (labelVertexEquiv.symm v)

@[simp] theorem labelForward_vertex (S : Face8System K) (z : Fin 11 → K) (i : Fin 16) :
    labelForward S z (labelVertex i) = labelForwardValues S z i :=
  congrArg (labelForwardValues S z) (labelVertexEquiv.symm_apply_apply i)

/-- Projection to the initial vertices is a left inverse of forward evolution. -/
theorem labelForward_initial (S : Face8System K) (z : Fin 11 → K) (i : Fin 11) :
    labelForward S z (labelVertex ⟨i.val, by omega⟩) = z i := by
  rw [labelForward_vertex]
  fin_cases i <;> rfl

/-- Consequently the forward parametrization is injective. -/
theorem labelForward_injective (S : Face8System K) : Injective (labelForward S) := by
  intro z t h
  funext i
  simpa only [labelForward_initial] using congrFun h (labelVertex ⟨i.val, by omega⟩)

/-- Restriction of the evolved point to a lower face. -/
theorem labelForward_lower (S : Face8System K) (z : Fin 11 → K) (n : Fin 4) :
    (fun j ↦ labelForward S z (labelVertex (lowerVertex n j))) =
      update ((initialOfCoords z).lowerFace n) 7 ((initialOfCoords z).lowerSolveS S n) := by
  ext j
  rw [labelForward_vertex]
  fin_cases n <;> fin_cases j <;> rfl

/-- Restriction to an upper face, using agreement of its solved top. -/
theorem labelForward_upper (S : Face8System K) (z : Fin 11 → K)
    (ha : (initialOfCoords z).AgreeS S) (n : Fin 4) :
    (fun j ↦ labelForward S z (labelVertex (upperVertex n j))) =
      update ((initialOfCoords z).upperFaceS S n) 7 ((initialOfCoords z).topS S n) := by
  have ht : ∀ n, (initialOfCoords z).topS S 0 = (initialOfCoords z).topS S n := by
    intro n
    fin_cases n
    · rfl
    · exact ha.1
    · exact ha.2.1
    · exact ha.2.2
  ext j
  rw [labelForward_vertex]
  fin_cases n <;> fin_cases j <;>
    simp [upperVertex, labelForwardValues, Initial.upperFaceS, initialOfCoords, face, update]
  all_goals first | exact ht 1 | exact ht 2 | exact ht 3

/-- Every evolved point satisfies all eight affine equations. -/
theorem affine_forward_equations [Infinite K] {S : Face8System K}
    (hS : AffineFacets S) (h : GenericAgreeS S) (z : Fin 11 → K) (f : Facet) :
    (∑ v, facetMatrix S f v * labelForward S z v) + facetConst S f = 0 := by
  rw [← affine_facet_eval hS]
  rcases f with ⟨n,b⟩
  cases b
  · change S.lower (oppFace n) (fun j ↦
      labelForward S z (labelVertex (lowerVertex (oppFace n) j))) = 0
    rw [labelForward_lower]
    exact (solve_spec (hS.multiAffine.1 _) _ ((affine_regular hS z).1 _) _).mpr rfl
  · change S.upper n (fun j ↦ labelForward S z (labelVertex (upperVertex n j))) = 0
    rw [labelForward_upper S z (affine_agree hS h z)]
    exact (solve_spec (hS.multiAffine.2 _) _ ((affine_regular hS z).2 _) _).mpr rfl

/-- Five facets detecting five different vertices. -/
def labelStar (v : Vertex) (k : Fin 4) : Option (Fin 4) → Facet
  | none => (k, !(v k))
  | some i => (i, v i)

/-- The support argument for the five-row star, over an arbitrary field. -/
theorem labelStar_independent {A : Facet → Vertex → K}
    (hA : AffineEightFace.FullFacetSupport A) (v : Vertex) (k : Fin 4) :
    LinearIndependent K (fun i ↦ A (labelStar v k i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz (x : Vertex) : ∑ i, c i * A (labelStar v k i) x = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc x
  have hn : c none = 0 := by
    have h := hz (fun i ↦ !(v i))
    have hs (i : Fin 4) : A (labelStar v k (some i)) (fun j ↦ !(v j)) = 0 := by
      apply not_ne_iff.mp
      rw [hA]
      simp [labelStar]
    simp only [Fintype.sum_option, hs, mul_zero, sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right ((hA _ _).mpr (by simp [labelStar]))
  intro i
  cases i with
  | none => exact hn
  | some i =>
    let x : Vertex := update (fun j ↦ !(v j)) i (v i)
    have hs (j : Fin 4) (hji : j ≠ i) : A (labelStar v k (some j)) x = 0 := by
      apply not_ne_iff.mp
      rw [hA]
      simp [labelStar, x, hji]
    have h := hz x
    rw [Fintype.sum_option, hn, zero_mul, zero_add,
      Finset.sum_eq_single i (fun j _ hji ↦ by rw [hs j hji, mul_zero])
        (fun hi ↦ (hi (mem_univ i)).elim)] at h
    exact (mul_eq_zero.mp h).resolve_right ((hA _ _).mpr (by simp [labelStar, x]))

/-- Initial-coordinate restriction on the homogeneous solution space. -/
def labelKernelProjection (S : Face8System K) :
    (Matrix.mulVecLin (facetMatrix S)).ker →ₗ[K] (Fin 11 → K) where
  toFun y i := y.val (labelVertex ⟨i.val, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translates of the forward solutions project onto every initial datum. -/
theorem labelKernelProjection_surjective [Infinite K] {S : Face8System K}
    (hS : AffineFacets S) (h : GenericAgreeS S) : Surjective (labelKernelProjection S) := by
  intro z
  have hz : labelForward S z - labelForward S 0 ∈ (Matrix.mulVecLin (facetMatrix S)).ker := by
    change Matrix.mulVec (facetMatrix S) (labelForward S z - labelForward S 0) = 0
    ext f
    change (∑ v, facetMatrix S f v * (labelForward S z v - labelForward S 0 v)) = 0
    rw [show (∑ v, facetMatrix S f v * (labelForward S z v - labelForward S 0 v)) =
      (∑ v, facetMatrix S f v * labelForward S z v) -
        (∑ v, facetMatrix S f v * labelForward S 0 v) by simp [mul_sub, sum_sub_distrib]]
    linear_combination affine_forward_equations hS h z f - affine_forward_equations hS h 0 f
  refine ⟨⟨_, hz⟩, ?_⟩
  ext i
  change labelForward S z (labelVertex ⟨i.val, by omega⟩) -
    labelForward S 0 (labelVertex ⟨i.val, by omega⟩) = z i
  simp only [labelForward_initial, Pi.zero_apply, sub_zero]

/-- E0: generic affine agreement has rank five and a consistent constant column. -/
theorem affine_rank_five_of_genericAgreeS [Infinite K] {S : Face8System K}
    (hS : ∀ n, (∃ p q r c, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      S.lower n = evalP (u0AffPoly 1 p q r c)) ∧
      (∃ p q r c, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      S.upper n = evalP (u0AffPoly 1 p q r c))) (h : GenericAgreeS S) :
    Module.finrank K (span K (Set.range (facetMatrix S))) = 5 ∧
    ∃ y : Vertex → K, ∀ f, ∑ v, facetMatrix S f v * y v = facetConst S f := by
  classical
  have hlo : 5 ≤ Module.finrank K (span K (Set.range (facetMatrix S))) := by
    have hi := labelStar_independent (affine_facet_support hS) (fun _ ↦ false) 0
    have hm := Submodule.finrank_mono (show
      span K (Set.range (fun i ↦ facetMatrix S (labelStar (fun _ ↦ false) 0 i))) ≤
        span K (Set.range (facetMatrix S)) from
      span_mono (Set.range_comp_subset_range (labelStar (fun _ ↦ false) 0) (facetMatrix S)))
    rw [finrank_span_eq_card hi] at hm
    exact hm
  have hker := LinearMap.finrank_le_finrank_of_surjective (labelKernelProjection_surjective hS h)
  have hr := (Matrix.mulVecLin (facetMatrix S)).finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hker
  rw [Module.finrank_pi] at hr
  have hrow := Matrix.rank_eq_finrank_span_row (facetMatrix S)
  change Module.finrank K (LinearMap.range (Matrix.mulVecLin (facetMatrix S))) = Module.finrank K (span K (Set.range (facetMatrix S))) at hrow
  rw [hrow] at hr
  have hv : Fintype.card Vertex = 16 := by decide
  rw [hv] at hr
  refine ⟨by omega, fun v ↦ -labelForward S 0 v, fun f ↦ ?_⟩
  have he := affine_forward_equations hS h 0 f
  simp only [mul_neg, sum_neg_distrib]
  linear_combination -he

/-- Literal affine-label semantics over the coefficient field. -/
def AffineLabelK (l : FaceLabel) (a : AffEdgeLaw.FaceData K) : Prop :=
  a.Regular ∧ ((l = .A ∧ a.c = 0) ∨
    (l = .T ∧ a.c = 1 ∧ (1+a.p)*(1+a.q)*(1+a.r) = 0))

/-- Extract affine data without specializing any parameter. -/
theorem Untwisted.NormalForm.affineData {l : FaceLabel} {Q : (Fin 8 → K) → K}
    (h : NormalForm l Q) (hc : l.cls = .lin) :
    ∃ a : AffEdgeLaw.FaceData K, AffineLabelK l a ∧
      Q = AffEdgeLaw.aff a.p a.q a.r a.c := by
  cases h <;> simp [FaceLabel.cls] at hc
  · exact ⟨⟨_,_,_,0⟩, ⟨⟨by assumption, by assumption, by assumption⟩, Or.inl ⟨rfl,rfl⟩⟩, rfl⟩
  · exact ⟨⟨_,_,_,1⟩, ⟨⟨by assumption, by assumption, by assumption⟩,
      Or.inr ⟨rfl,rfl,by assumption⟩⟩, rfl⟩

/-- Whether the indicated affine facet has literal constant one. -/
def labelEssential (a : AffineEightFace.Word) (f : Facet) : Bool :=
  decide ((if f.2 then (affinePair (a f.1)).2 else (affinePair (a f.1)).1) = .T)

/-- The support after subtracting the origin column. -/
def labelShiftSupport (a : AffineEightFace.Word) (f : Facet) : Bool :=
  if f.2 then labelEssential a f else !(labelEssential a f)

/-- The two finite support obstructions, stated without a coefficient field. -/
theorem label_exclusion_supports : ∀ a : AffineEightFace.Word,
    (AffineEightFace.ExclusionOne a →
      (∀ i, ¬ (labelEssential a (i,false) = true ∧ labelEssential a (i,true) = true)) ∧
      (∃ i, labelEssential a (i,false) = false ∧ labelEssential a (i,true) = false) ∧
      ∃ f, labelEssential a f = true) ∧
    (AffineEightFace.ExclusionTwo a →
      (∀ i, ¬ (labelShiftSupport a (i,false) = true ∧ labelShiftSupport a (i,true) = true)) ∧
      (∃ i, labelShiftSupport a (i,false) = false ∧ labelShiftSupport a (i,true) = false) ∧
      ∃ f, labelShiftSupport a f = true) := by
  decide +kernel

/-- Facet labels in the affine subalphabet. -/
theorem affineWord_facet_label {a : AffineEightFace.Word} {S : Face8System K}
    (hw : HasLabels (affineWord a) S) (f : Facet) :
    NormalForm (if labelEssential a f then .T else .A) (facetRule S f) := by
  have he (i : Fin 4) (b : Bool) :
      (if labelEssential a (i,b) then FaceLabel.T else FaceLabel.A) =
        if b then (affinePair (a i)).2 else (affinePair (a i)).1 := by
    unfold labelEssential
    generalize a i = k
    fin_cases k <;> cases b <;> rfl
  rw [he]
  rcases f with ⟨i,b⟩
  cases b
  · exact hw.1 i
  · exact hw.2 i

/-- Affine-word realizations have normalized affine facets. -/
theorem affineWord_affineFacets {a : AffineEightFace.Word} {S : Face8System K}
    (hw : HasLabels (affineWord a) S) : AffineFacets S := by
  have hf (f : Facet) : ∃ p q r c, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      facetRule S f = evalP (u0AffPoly 1 p q r c) := by
    have hl := affineWord_facet_label hw f
    cases h : labelEssential a f <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at hl
    all_goals obtain ⟨d,hd,hQ⟩ := hl.affineData rfl
    all_goals exact ⟨d.p,d.q,d.r,d.c,hd.1.1,hd.1.2.1,hd.1.2.2,hQ⟩
  intro n
  have hn : oppFace (oppFace n) = n := by fin_cases n <;> rfl
  exact ⟨by simpa only [facetRule, Bool.false_eq_true, ite_false, hn] using hf (oppFace n,false),
    hf (n,true)⟩

/-- The literal affine constant is zero or one over every field. -/
theorem affineWord_facetConst {a : AffineEightFace.Word} {S : Face8System K}
    (hw : HasLabels (affineWord a) S) (f : Facet) :
    facetConst S f = if labelEssential a f then 1 else 0 := by
  have hl := affineWord_facet_label hw f
  have hlc : (if labelEssential a f then FaceLabel.T else .A).cls = .lin := by
    cases labelEssential a f <;> rfl
  obtain ⟨d,hd,hQ⟩ := hl.affineData hlc
  simp only [facetConst, hQ, AffEdgeLaw.aff, class_lin_eval, Pi.zero_apply,
    mul_zero, zero_add, add_zero]
  rcases hd.2 with ⟨hl,hd⟩ | ⟨hl,hd,_⟩ <;> cases he : labelEssential a f <;> simp_all

/-- Only the origin slot of a lower facet meets the global origin. -/
theorem labelFacetVertex_origin : ∀ (f : Facet) (j : Fin 8),
    labelFacetVertex f j = (fun _ ↦ false) ↔ f.2 = false ∧ j = 0 := by
  decide +kernel

/-- Origin column for every normalized affine system. -/
theorem affine_facet_origin {S : Face8System K} (hS : AffineFacets S) (f : Facet) :
    facetMatrix S f (fun _ ↦ false) = if f.2 then 0 else 1 := by
  obtain ⟨p,q,r,c,_,_,_,hf⟩ := hS.facet f
  simp only [facetMatrix, labelFacetVertex_origin, hf, class_lin_partial, one_mul]
  cases f.2 <;> simp

/-- E0 at label level: semantic affine admission obeys both exclusions over K. -/
theorem affine_admits_permitted [Infinite K] (a : AffineEightFace.Word)
    (h : AdmitsEightFace K (Untwisted.affineWord a)) : AffineEightFace.Permitted a := by
  classical
  obtain ⟨S,hw,h⟩ := h
  have hS := affineWord_affineFacets hw
  obtain ⟨hr,y,hy⟩ := affine_rank_five_of_genericAgreeS hS h
  have hA := affine_facet_support hS
  have hc := affineWord_facetConst hw
  constructor
  · intro he
    obtain ⟨hd,hm,f,hf⟩ := (label_exclusion_supports a).1 he
    have hz := AffineEightFace.affine_colspace_no_small_support hA hr y
      (fun g ↦ labelEssential a g = true) hd
      (by simpa only [Bool.not_eq_true] using hm)
      (fun g hg ↦ by rw [hy, hc]; simp [hg]) f
    rw [hy, hc, hf] at hz
    exact one_ne_zero hz
  · intro he
    obtain ⟨hd,hm,f,hf⟩ := (label_exclusion_supports a).2 he
    let z : Vertex → K := fun v ↦ y v - if v = (fun _ ↦ false) then 1 else 0
    have hz (g : Facet) : ∑ v, facetMatrix S g v * z v =
        facetConst S g - (if g.2 then 0 else 1) := by
      simp [z, mul_sub, sum_sub_distrib, hy, affine_facet_origin hS]
    have hzero := AffineEightFace.affine_colspace_no_small_support hA hr z
      (fun g ↦ labelShiftSupport a g = true) hd
      (by simpa only [Bool.not_eq_true] using hm)
      (fun g hg ↦ by
        rw [hz, hc]
        cases hb : g.2 <;> cases ht : labelEssential a g <;>
          simp_all [labelShiftSupport]) f
    rw [hz, hc] at hzero
    cases hb : f.2 <;> cases ht : labelEssential a f <;>
      simp_all [labelShiftSupport]

/-- Literal edge-label semantics over K. -/
def EdgeLabelK (l : FaceLabel) (b d : K) : Prop :=
  b ≠ 0 ∧ ((l = .E ∧ d = 0) ∨ (l = .X ∧ b = -1 ∧ d = 1))

/-- Extract the common edge parameters from one labelled face. -/
theorem Untwisted.NormalForm.edgeData {l : FaceLabel} {Q : (Fin 8 → K) → K}
    (h : NormalForm l Q) (hc : l.cls = .edge) :
    ∃ b d, EdgeLabelK l b d ∧ Q = AffEdgeLaw.edge b d := by
  cases h <;> simp [FaceLabel.cls] at hc
  · exact ⟨_,0,⟨by assumption, Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
  · exact ⟨-1,1,⟨neg_ne_zero.mpr one_ne_zero, Or.inr ⟨rfl,rfl,rfl⟩⟩,rfl⟩

/-- Equal edge rules have equal literal labels; the slope at zero distinguishes E and X. -/
theorem edge_label_eq {l m : FaceLabel} {Q R : (Fin 8 → K) → K}
    (hl : NormalForm l Q) (hm : NormalForm m R) (hcl : l.cls = .edge)
    (hcm : m.cls = .edge) (hQR : Q = R) : l = m := by
  cases hl <;> simp [FaceLabel.cls] at hcl
  all_goals cases hm <;> simp [FaceLabel.cls] at hcm
  all_goals first | rfl | have hs := congrArg (fun Q ↦ slope Q (0 : Fin 8 → K)) hQR
  all_goals norm_num [class_edge_slope] at hs

/-- Equal normalized constants determine affine labels. -/
theorem affineLabelK_eq_of_constant {l m : FaceLabel} {a b : AffEdgeLaw.FaceData K}
    (ha : AffineLabelK l a) (hb : AffineLabelK m b) (hc : b.c = a.c) : m = l := by
  rcases ha.2 with ⟨rfl,ha⟩ | ⟨rfl,ha,_⟩ <;>
    rcases hb.2 with ⟨rfl,hb⟩ | ⟨rfl,hb,_⟩ <;> simp_all

/-- The scalar constant law uses only field operations and zero different from one. -/
theorem affEdge_label_constants_K {P Q b d w c₀ c₁ e₀ e₁ : K}
    (hc : AffEdgeLaw.Coupling P Q b d w c₀ c₁ e₀ e₁)
    (hedge : (d = 0 ∧ b ≠ 0) ∨ (b = -1 ∧ d = 1))
    (he₀ : e₀ = 0 ∨ e₀ = 1) (he₁ : e₁ = 0 ∨ e₁ = 1)
    (hT₀ : e₀ = 1 → (1+P)*(1+Q)*(1+w) = 0)
    (hT₁ : e₁ = 1 → (1+P)*(1+Q)*(1+w) = 0) :
    c₁ = c₀ ∧ e₁ = e₀ := by
  refine ⟨hc.2.1, ?_⟩
  rcases hedge with ⟨hd,hb⟩ | ⟨hb,hd⟩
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
    · have ht := hT₁ rfl
      have h := hc.2.2
      rw [hb, hc.1, hd] at h
      exact (one_ne_zero (show (1 : K) = 0 by linear_combination -h - ht)).elim
    · have ht := hT₀ rfl
      have h := hc.2.2
      rw [hb, hc.1, hd] at h
      exact (one_ne_zero (show (1 : K) = 0 by linear_combination h + ht)).elim
    · rfl

/-- The normalized mixed-label law lifted from rational coefficients to K. -/
theorem mixed_normalized_necessary_K [CharZero K] (ρ : Bool)
    {j₀ i₀ i₁ j₁ : AffEdgeLaw.FaceData K} {b d : K}
    {Lⱼ₀ Lᵢ₀ Lᵢ₁ Lⱼ₁ Lₑ : FaceLabel}
    (hj₀ : AffineLabelK Lⱼ₀ j₀) (hi₀ : AffineLabelK Lᵢ₀ i₀)
    (hi₁ : AffineLabelK Lᵢ₁ i₁) (hj₁ : AffineLabelK Lⱼ₁ j₁)
    (hE : EdgeLabelK Lₑ b d)
    (hGA : GenericAgreeS (AffEdgeLaw.generalCoupled ρ j₀ i₀ i₁ j₁ b d)) :
    Lⱼ₁ = Lⱼ₀ ∧ Lᵢ₁ = Lᵢ₀ ∧ ∃ k : Fin 6,
      (fun n ↦ ofAffEdge (AffEdgeLaw.mixedBase k n)) = ![Lₑ,Lₑ,Lᵢ₀,Lⱼ₀] := by
  obtain ⟨⟨_,_,_,_,hw,hp,hq,hp₀,hq₀⟩,hc⟩ :=
    (AffEdgeLaw.affEdge_consistency_iff ρ hj₀.1 hi₀.1 hi₁.1 hj₁.1 hE.1).mp hGA
  have hT₀ (h : i₀.c = 1) : (1+j₀.p)*(1+j₀.q)*(1+i₀.r) = 0 := by
    rcases hi₀.2 with hA | hT
    · exact (zero_ne_one (hA.2.symm.trans h)).elim
    · simpa only [hp₀,hq₀] using hT.2.2
  have hT₁ (h : i₁.c = 1) : (1+j₀.p)*(1+j₀.q)*(1+i₀.r) = 0 := by
    rcases hi₁.2 with hA | hT
    · exact (zero_ne_one (hA.2.symm.trans h)).elim
    · simpa only [hp,hq,hp₀,hq₀,hw] using hT.2.2
  have he₀ : i₀.c = 0 ∨ i₀.c = 1 := hi₀.2.imp (fun h ↦ h.2) (fun h ↦ h.2.1)
  have he₁ : i₁.c = 0 ∨ i₁.c = 1 := hi₁.2.imp (fun h ↦ h.2) (fun h ↦ h.2.1)
  have hd : (d = 0 ∧ b ≠ 0) ∨ (b = -1 ∧ d = 1) := by
    rcases hE.2 with h | h
    · exact Or.inl ⟨h.2,hE.1⟩
    · exact Or.inr h.2
  have he := affEdge_label_constants_K hc hd he₀ he₁ hT₀ hT₁
  refine ⟨affineLabelK_eq_of_constant hj₀ hj₁ he.1,
    affineLabelK_eq_of_constant hi₀ hi₁ he.2, ?_⟩
  rcases hE.2 with ⟨rfl,hd⟩ | ⟨rfl,_,_⟩
  · rcases hj₀.2 with ⟨rfl,_⟩ | ⟨rfl,hc₁,_⟩
    · rcases hi₀.2 with ⟨rfl,_⟩ | ⟨rfl,_,_⟩
      · exact ⟨0,by decide⟩
      · exact ⟨1,by decide⟩
    · have h := hc.1
      rw [hd,hc₁] at h
      norm_num at h
  · rcases hj₀.2 with ⟨rfl,_⟩ | ⟨rfl,_,_⟩ <;>
      rcases hi₀.2 with ⟨rfl,_⟩ | ⟨rfl,_,_⟩
    · exact ⟨2,by decide⟩
    · exact ⟨3,by decide⟩
    · exact ⟨4,by decide⟩
    · exact ⟨5,by decide⟩

/-- Reverse the local direction weights in the reversed edge orientation. -/
def labelOrientData (ρ : Bool) (a : AffEdgeLaw.FaceData K) : AffEdgeLaw.FaceData K :=
  if ρ then ⟨a.r,a.q,a.p,a.c⟩ else a

/-- Essentiality and regularity are invariant under reversing the weights. -/
theorem AffineLabelK.orient {l : FaceLabel} {a : AffEdgeLaw.FaceData K}
    (h : AffineLabelK l a) (ρ : Bool) : AffineLabelK l (labelOrientData ρ a) := by
  cases ρ
  · exact h
  · simpa [AffineLabelK, AffEdgeLaw.FaceData.Regular, labelOrientData,
      and_assoc, and_left_comm, and_comm, mul_assoc, mul_left_comm, mul_comm] using h

/-- Normal indices in the orientation used by `AffEdgeLaw.mixedWord`. -/
def labelNormal (ρ : Bool) (n : Fin 4) : Fin 4 := if ρ then oppFace n else n

/-- Recognize `generalCoupled` from its eight facet equations in either orientation. -/
theorem label_system_presentation (ρ : Bool) {S : Face8System K}
    (j₀ i₀ i₁ j₁ : AffEdgeLaw.FaceData K) (b d : K)
    (hj₀ : S.lower (oppFace (labelNormal ρ 3)) = AffEdgeLaw.aff j₀.p j₀.q j₀.r j₀.c)
    (hi₀ : S.lower (oppFace (labelNormal ρ 2)) = AffEdgeLaw.aff i₀.p i₀.q i₀.r i₀.c)
    (hi₁ : S.upper (labelNormal ρ 2) = AffEdgeLaw.aff i₁.p i₁.q i₁.r i₁.c)
    (hj₁ : S.upper (labelNormal ρ 3) = AffEdgeLaw.aff j₁.p j₁.q j₁.r j₁.c)
    (he₀ : S.lower (oppFace (labelNormal ρ 0)) = AffEdgeLaw.edge b d)
    (he₁ : S.lower (oppFace (labelNormal ρ 1)) = AffEdgeLaw.edge b d)
    (he₂ : S.upper (labelNormal ρ 0) = AffEdgeLaw.edge b d)
    (he₃ : S.upper (labelNormal ρ 1) = AffEdgeLaw.edge b d) :
    S = AffEdgeLaw.generalCoupled ρ (labelOrientData ρ j₀) (labelOrientData ρ i₀)
      (labelOrientData ρ i₁) (labelOrientData ρ j₁) b d := by
  cases ρ <;> cases S
  all_goals congr 1 <;> funext n <;> fin_cases n <;>
    simp_all [labelNormal, labelOrientData, oppFace]

/-- Mixed labels with the normals already indexed in the word orientation.
Only equality of the four edge faces is required from the class-level theory. -/
theorem mixed_labels_necessary_of_oriented_group_eq [CharZero K]
    {w : EightWord} {S : Face8System K} (hw : HasLabels w S) (h : GenericAgreeS S) (ρ : Bool)
    (hc : ∀ n, ((w (labelNormal ρ n)).1.cls, (w (labelNormal ρ n)).2.cls) =
      if decide (n.val < 2) then (.edge, .edge) else (.lin, .lin))
    (hedge : S.lower (oppFace (labelNormal ρ 0)) = S.upper (labelNormal ρ 0) ∧
      S.upper (labelNormal ρ 1) = S.upper (labelNormal ρ 0) ∧
      S.lower (oppFace (labelNormal ρ 1)) = S.upper (labelNormal ρ 0)) :
    ∃ k : Fin 6, w = doubleWord (affEdgeWord (AffEdgeLaw.mixedWord ρ k)) := by
  have hc₀ : ((w (labelNormal ρ 0)).1.cls, (w (labelNormal ρ 0)).2.cls) = (.edge,.edge) := hc 0
  have hc₁ : ((w (labelNormal ρ 1)).1.cls, (w (labelNormal ρ 1)).2.cls) = (.edge,.edge) := hc 1
  have hc₂ : ((w (labelNormal ρ 2)).1.cls, (w (labelNormal ρ 2)).2.cls) = (.lin,.lin) := hc 2
  have hc₃ : ((w (labelNormal ρ 3)).1.cls, (w (labelNormal ρ 3)).2.cls) = (.lin,.lin) := hc 3
  obtain ⟨j₀,hj₀,hQj₀⟩ := (hw.1 (labelNormal ρ 3)).affineData (congrArg Prod.fst hc₃)
  obtain ⟨i₀,hi₀,hQi₀⟩ := (hw.1 (labelNormal ρ 2)).affineData (congrArg Prod.fst hc₂)
  obtain ⟨i₁,hi₁,hQi₁⟩ := (hw.2 (labelNormal ρ 2)).affineData (congrArg Prod.snd hc₂)
  obtain ⟨j₁,hj₁,hQj₁⟩ := (hw.2 (labelNormal ρ 3)).affineData (congrArg Prod.snd hc₃)
  obtain ⟨b,d,hE,hQE⟩ := (hw.2 (labelNormal ρ 0)).edgeData (congrArg Prod.snd hc₀)
  have hsys := label_system_presentation ρ j₀ i₀ i₁ j₁ b d hQj₀ hQi₀ hQi₁ hQj₁
    (hedge.1.trans hQE) (hedge.2.2.trans hQE) hQE (hedge.2.1.trans hQE)
  obtain ⟨hj,hi,k,hk⟩ := mixed_normalized_necessary_K ρ
    (hj₀.orient ρ) (hi₀.orient ρ) (hi₁.orient ρ) (hj₁.orient ρ) hE (hsys ▸ h)
  have he₀ := edge_label_eq (hw.1 (labelNormal ρ 0)) (hw.2 (labelNormal ρ 0))
    (congrArg Prod.fst hc₀) (congrArg Prod.snd hc₀) hedge.1
  have he₁ := edge_label_eq (hw.1 (labelNormal ρ 1)) (hw.2 (labelNormal ρ 0))
    (congrArg Prod.fst hc₁) (congrArg Prod.snd hc₀) hedge.2.2
  have he₂ := edge_label_eq (hw.2 (labelNormal ρ 1)) (hw.2 (labelNormal ρ 0))
    (congrArg Prod.snd hc₁) (congrArg Prod.snd hc₀) hedge.2.1
  have hvec : (fun n ↦ w (labelNormal ρ n)) = fun n ↦
      (![ (w (labelNormal ρ 0)).2, (w (labelNormal ρ 0)).2,
          (w (labelNormal ρ 2)).1, (w (labelNormal ρ 3)).1 ] n,
       ![ (w (labelNormal ρ 0)).2, (w (labelNormal ρ 0)).2,
          (w (labelNormal ρ 2)).1, (w (labelNormal ρ 3)).1 ] n) := by
    funext n
    fin_cases n <;> apply Prod.ext
    all_goals first | rfl | exact he₀ | exact he₁ | exact he₂ | exact hi | exact hj
  rw [← hk] at hvec
  refine ⟨k, ?_⟩
  cases ρ
  · exact hvec
  · funext n
    have hn := congrFun hvec (oppFace n)
    have hinv : oppFace (oppFace n) = n := by fin_cases n <;> rfl
    simpa [labelNormal, hinv, doubleWord, affEdgeWord, AffEdgeLaw.mixedWord] using hn

/-- Mixed label necessity in the orientation of `AffEdgeLaw.mixedWord`.
Its `false` orientation has edge normals 0,1, hence the selector is `!ρ`.
The class-level edge equality is the only input needed from Module D. -/
theorem mixed_labels_necessary_of_group_eq [CharZero K]
    {w : EightWord} {S : Face8System K} (hw : HasLabels w S) (h : GenericAgreeS S) (ρ : Bool)
    (hc : ∀ n, ((w n).1.cls, (w n).2.cls) =
      if decide (n.val < 2) = !ρ then (.edge, .edge) else (.lin, .lin))
    (hedge : ∀ n, decide (n.val < 2) = !ρ →
      S.lower (oppFace n) = S.upper n ∧ S.upper (labelSigma n) = S.upper n ∧
        S.lower (oppFace (labelSigma n)) = S.upper n) :
    ∃ k : Fin 6, w = doubleWord (affEdgeWord (AffEdgeLaw.mixedWord ρ k)) := by
  apply mixed_labels_necessary_of_oriented_group_eq hw h ρ
  · intro n
    have hn := hc (labelNormal ρ n)
    cases ρ <;> fin_cases n <;> simpa [labelNormal, oppFace] using hn
  · have hp : decide ((labelNormal ρ 0).val < 2) = !ρ := by cases ρ <;> rfl
    have hs : labelSigma (labelNormal ρ 0) = labelNormal ρ 1 := by cases ρ <;> rfl
    simpa only [hs] using hedge (labelNormal ρ 0) hp

/-- Equivalent class-selector convention: `ρ = true` means edge normals 0,1.
The word orientation is then `!ρ`, as dictated by the existing mixed census. -/
theorem mixed_labels_necessary_of_class_group_eq [CharZero K]
    {w : EightWord} {S : Face8System K} (hw : HasLabels w S) (h : GenericAgreeS S) (ρ : Bool)
    (hc : ∀ n, ((w n).1.cls, (w n).2.cls) =
      if decide (n.val < 2) = ρ then (.edge, .edge) else (.lin, .lin))
    (hedge : ∀ n, decide (n.val < 2) = ρ →
      S.lower (oppFace n) = S.upper n ∧ S.upper (labelSigma n) = S.upper n ∧
        S.lower (oppFace (labelSigma n)) = S.upper n) :
    ∃ k : Fin 6, w = doubleWord (affEdgeWord (AffEdgeLaw.mixedWord (!ρ) k)) := by
  apply mixed_labels_necessary_of_group_eq hw h (!ρ)
  · simpa only [Bool.not_not] using hc
  · simpa only [Bool.not_not] using hedge

end

end IntegrableSystems.CubeType.O2Face
