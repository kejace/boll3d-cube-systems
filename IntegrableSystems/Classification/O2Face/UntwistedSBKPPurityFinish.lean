module

public import IntegrableSystems.Classification.O2Face.UntwistedSBKPPurity
import IntegrableSystems.Classification.O2Face.UntwistedBinomialPurity
import Mathlib.Tactic

/-!
# Completion of arbitrary-parameter Schwarzian BKP purity

Coincidence slices prove that the opposite Schwarzian slope survives either
Schwarzian divisor. Pole and zero transmission then contradict the cross
identity whenever an incident upper face belongs to another class. Antipodal
duality propagates this local rule to all eight facets.
-/

@[expose] public section
namespace IntegrableSystems.CubeType.O2Face
open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param
open IntegrableSystems.CubeType.QuarticBinomials
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {K : Type*} [Field K]

theorem sbkp_lift_of_bool {L : Type*} [Field L] [Algebra K L]
    (Q : (Fin 8 → K) → K) {R : (Fin 8 → L) → L} (hR : MultiAffine R)
    (hb : ∀ T : Finset (Fin 8), algebraMap K L (Q (boolVec T)) = R (boolVec T)) :
    faceLift Q = R := by
  funext f
  rw [faceLift, homog]
  simp only [hb]
  exact homog_one hR f

theorem sbkp_map_bool {L : Type*} [Field L] [Algebra K L]
    (T : Finset (Fin 8)) (j : Fin 8) :
    algebraMap K L (boolVec T j) = boolVec T j := by
  simp [boolVec, apply_ite]

theorem ClassForm.sbkp_lift {L : Type*} [Field L] [Algebra K L]
    {c : FaceClass} {Q : (Fin 8 → K) → K} (h : ClassForm c Q) :
    ClassForm c (faceLift (A := L) Q) := by
  let a := algebraMap K L
  have hn {t : K} (ht : t ≠ 0) : a t ≠ 0 := (map_ne_zero a).mpr ht
  induction h with
  | lin s p q r d hs hp hq hr =>
      have hR := ClassForm.lin (a s) (a p) (a q) (a r) (a d)
        (hn hs) (hn hp) (hn hq) (hn hr)
      rw [sbkp_lift_of_bool _ hR.multiAffine (by
        intro T
        simp only [class_lin_eval, map_add, map_mul, sbkp_map_bool, a])]
      exact hR
  | miwa a' b ha hb =>
      have hR := ClassForm.miwa (a a') (a b) (hn ha) (hn hb)
      rw [sbkp_lift_of_bool _ hR.multiAffine (by
        intro T
        simp only [class_miwa_eval, map_add, map_sub, map_mul, sbkp_map_bool, a])]
      exact hR
  | edge a' b d ha hb =>
      have hR := ClassForm.edge (a a') (a b) (a d) (hn ha) (hn hb)
      rw [sbkp_lift_of_bool _ hR.multiAffine (by
        intro T
        simp only [class_edge_eval, map_add, map_sub, map_mul, sbkp_map_bool, a])]
      exact hR
  | binom i κ μ hi hκ hμ =>
      have hR := ClassForm.binom i (a κ) (a μ) hi (hn hκ) (hn hμ)
      rw [sbkp_lift_of_bool _ hR.multiAffine (by
        intro T
        simp only [class_binom_eval, map_sub, map_mul, map_prod, sbkp_map_bool, a])]
      exact hR
  | sbkp μ hμ =>
      have hR := ClassForm.sbkp (a μ) (hn hμ)
      rw [sbkp_lift_of_bool _ hR.multiAffine (by
        intro T
        simp only [schwarzianBKP, map_sub, map_mul, sbkp_map_bool, a])]
      exact hR
  | @scale c Q h μ hμ ih =>
      have he : faceLift (A := L) (fun f ↦ μ * Q f) =
          fun f ↦ a μ * faceLift Q f := by
        funext f
        exact homog_scale_binom _ μ f 1
      rw [he]
      exact ih.scale_ne_zero (hn hμ)

theorem sbkp_faceLift_scale {L : Type*} [Field L] [Algebra K L]
    (Q : (Fin 8 → K) → K) (μ : K) :
    faceLift (A := L) (fun f ↦ μ * Q f) =
      fun f ↦ algebraMap K L μ * faceLift Q f := by
  funext f
  exact homog_scale_binom Q μ f 1

theorem sbkp_faceLift_lin {L : Type*} [Field L] [Algebra K L] (s p q r d : K) :
    faceLift (A := L) (evalP (u0AffPoly s p q r d)) =
      evalP (u0AffPoly (algebraMap K L s) (algebraMap K L p)
        (algebraMap K L q) (algebraMap K L r) (algebraMap K L d)) := by
  apply sbkp_lift_of_bool _ (multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _))
  intro T
  simp only [class_lin_eval, map_add, map_mul, sbkp_map_bool]

theorem sbkp_faceLift_miwa {L : Type*} [Field L] [Algebra K L] (a b : K) :
    faceLift (A := L) (miwa a b (-b) b) =
      miwa (algebraMap K L a) (algebraMap K L b) (-(algebraMap K L b))
        (algebraMap K L b) := by
  apply sbkp_lift_of_bool _ (miwa_multiAffine _ _ _ _)
  intro T
  simp only [class_miwa_eval, map_add, map_sub, map_mul, sbkp_map_bool]

theorem sbkp_faceLift_edge {L : Type*} [Field L] [Algebra K L] (a b d : K) :
    faceLift (A := L) (evalP (u0EdgeQuad a b d)) =
      evalP (u0EdgeQuad (algebraMap K L a) (algebraMap K L b) (algebraMap K L d)) := by
  apply sbkp_lift_of_bool _ (multiAffine_evalP (polyMA_u0EdgeQuad _ _ _))
  intro T
  simp only [class_edge_eval, map_add, map_sub, map_mul, sbkp_map_bool]

theorem sbkp_faceLift_sbkp {L : Type*} [Field L] [Algebra K L] :
    faceLift (A := L) (schwarzianBKP (K := K)) = schwarzianBKP := by
  apply sbkp_lift_of_bool _ schwarzianBKP_multiAffine
  intro T
  simp only [schwarzianBKP, map_sub, map_mul, sbkp_map_bool]

theorem sbkp_faceLift_binom {L : Type*} [Field L] [Algebra K L]
    (i : Fin 35) (κ μ : K) :
    faceLift (A := L) (fun f ↦ μ * evalP (binomialPoly i κ) f) =
      fun f ↦ algebraMap K L μ * evalP (binomialPoly i (algebraMap K L κ)) f := by
  apply sbkp_lift_of_bool _
    (multiAffine_mul_const (multiAffine_evalP (polyMA_binomialPoly _ _)) _)
  intro T
  simp only [class_binom_eval, map_sub, map_mul, map_prod, sbkp_map_bool]

theorem sbkp_aeval_lowerAS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (q : Fin 11 → L) (m : Fin 4) :
    aeval q (lowerAS S m) =
      slope (faceLift (S.lower m)) (inputFace (q ∘ lowerIndex m)) := by
  change eval₂ (algebraMap K L) q _ = _
  rw [← eval_map, map_lowerAS hS, eval_lowerAS
    (systemLift_multiAffine S), lowerFace_coords]
  rfl

theorem sbkp_aeval_lowerBS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (q : Fin 11 → L) (m : Fin 4) :
    aeval q (lowerBS S m) =
      faceConst (faceLift (S.lower m)) (inputFace (q ∘ lowerIndex m)) := by
  change eval₂ (algebraMap K L) q _ = _
  rw [← eval_map, map_lowerBS hS, eval_lowerBS
    (systemLift_multiAffine S), lowerFace_coords]
  rfl

theorem sbkp_aeval_upperAS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (q : Fin 11 → L) (l : Fin 4)
    (hr : ∀ k, slope (faceLift (S.lower (upperLow l k)))
      (inputFace (q ∘ lowerIndex (upperLow l k))) ≠ 0) :
    aeval q (upperAS S l) =
      (∏ k, slope (faceLift (S.lower (upperLow l k)))
        (inputFace (q ∘ lowerIndex (upperLow l k)))) *
      slope (faceLift (S.upper l)) ((initialOfCoords q).upperFaceS (systemLift S) l) := by
  change eval₂ (algebraMap K L) q _ = _
  rw [← eval_map, map_upperAS hS, eval_upperAS
    (systemLift_multiAffine S)]
  · simp only [systemLift, lowerFace_coords]
  · intro k
    simpa only [systemLift, lowerFace_coords] using hr k

def sbkpSliceMap (l : Fin 4) (k : Fin 3) : Fin 11 → Fin 11 :=
  update id (upperIndex l (![1,1,2] k)) (upperIndex l (![2,3,3] k))

def sbkpSlice (zero : Bool) (l : Fin 4) (k : Fin 3) : Fin 11 → GenericField K :=
  sbkpChart zero l 0 ∘ sbkpSliceMap l k

theorem sbkpSliceMap_lower (l : Fin 4) (k : Fin 3) :
    sbkpSliceMap l k ∘ lowerIndex (oppFace l) = lowerIndex (oppFace l) := by
  fin_cases l <;> fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem sbkpSlice_transfer [CharZero K] (zero : Bool) (l : Fin 4) (k : Fin 3)
    (P : MvPolynomial (Fin 11) K)
    (h : aeval (sbkpChart (K := K) zero l 0) P = 0) :
    aeval (sbkpSlice (K := K) zero l k) P = 0 := by
  apply sbkpChart_transfer zero l 0 P (sbkpSlice zero l k) _ _ h
  · simpa only [sbkpSlice, comp_assoc, sbkpSliceMap_lower] using
      sbkpChart_root (K := K) zero l 0
  · rw [aeval_sbkpChartA]
    change sbkpDivisorCoeff zero 0
      ((sbkpChart zero l 0 ∘ sbkpSliceMap l k) ∘ lowerIndex (oppFace l)) ≠ 0
    rw [comp_assoc, sbkpSliceMap_lower]
    exact (aeval_sbkpChartA (K := K) zero l 0 (sbkpChart (K := K) zero l 0)) ▸
      sbkpChart_overlap (K := K) zero l 0 0

def sbkpSliceLocal : Fin 4 → Fin 3 → Fin 3 :=
  ![![0,0,0],![1,1,0],![2,1,1],![2,2,2]]

def sbkpSliceSix : Fin 4 → Fin 3 → Fin 6 → Fin 11 :=
  ![![![0,1,2,3,6,8],![0,1,2,4,7,9],![0,1,3,4,7,10]],
    ![![0,1,2,3,8,6],![0,1,2,4,9,7],![0,2,3,4,9,10]],
    ![![0,1,2,3,8,5],![0,1,3,4,10,7],![0,2,3,4,10,9]],
    ![![0,1,2,4,9,5],![0,1,3,4,10,6],![0,2,3,4,10,8]]]

theorem sbkpSliceSix_spec (l : Fin 4) (k : Fin 3) :
    Injective (sbkpSliceSix l k) ∧
    (∀ j, sbkpSliceSix l k j ≠ lowerIndex (oppFace l)
      (sbkpMissingSingleton l (oppFace (upperLow l k)))) ∧
    sbkpSliceMap l k ∘ lowerIndex (upperLow l k) =
      sbkpCoincidenceInputs (sbkpSliceLocal l k) (sbkpSliceSix l k) ∧
    sbkpCoincidenceTarget (sbkpSliceLocal l k) (sbkpSliceSix l k) = upperIndex l 0 := by
  fin_cases l <;> fin_cases k <;>
    simp only [sbkpSliceSix, sbkpSliceLocal, sbkpSliceMap, sbkpMissingSingleton,
      upperIndex, lowerIndex, upperLow, oppFace, sbkpCoincidenceTarget] <;> decide

theorem sbkpSlice_six_independent [CharZero K] (zero : Bool) (l : Fin 4) (k : Fin 3) :
    AlgebraicIndependent K (sbkpChart (K := K) zero l 0 ∘ sbkpSliceSix l k) :=
  sbkpChart_independent zero l _ (sbkpSliceSix_spec l k).1 _
    (sbkpSliceSix_spec l k).2.1

theorem sbkpCoincidenceInputs_comp {A : Type*} [One A] (k : Fin 3)
    (f : Fin 6 → Fin 11) (x : Fin 11 → A) :
    x ∘ sbkpCoincidenceInputs k f = sbkpCoincidenceInputs k (x ∘ f) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem sbkpSlice_selected_shape (zero : Bool) (l : Fin 4) (k : Fin 3) :
    sbkpSlice (K := K) zero l k ∘ lowerIndex (upperLow l k) =
      sbkpCoincidenceInputs (sbkpSliceLocal l k)
        (sbkpChart zero l 0 ∘ sbkpSliceSix l k) := by
  rw [sbkpSlice, comp_assoc, (sbkpSliceSix_spec l k).2.2.1,
    sbkpCoincidenceInputs_comp]

theorem sbkpSlice_selected_slope [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l : Fin 4) (k : Fin 3) :
    slope (faceLift (S.lower (upperLow l k)))
      (inputFace (sbkpSlice (K := K) zero l k ∘ lowerIndex (upperLow l k))) ≠ 0 := by
  have hQ := hc.1 (oppFace (upperLow l k))
  rw [oppFace_oppFace] at hQ
  rw [sbkpSlice_selected_shape, ← aeval_inputSlopePoly]
  refine sbkpCoincidence_aeval_ne_zero (K := K) (sbkpSliceLocal l k)
    (inputSlopePoly (S.lower (upperLow l k))) ?_ (sbkpSlice_six_independent zero l k)
  intro he
  apply hQ.sbkpCoincidence_slope_ne_zero
    (sbkpSliceLocal l k)
  funext f
  have hh := congrFun he f
  have hlift : faceLift (A := K) (S.lower (upperLow l k)) = S.lower (upperLow l k) :=
    funext (faceLift_self hQ.multiAffine)
  rw [aeval_inputSlopePoly, sbkpCoincidence_inputFace, hlift, slope_update_last] at hh
  simpa only [Pi.zero_apply, oppFace_oppFace] using hh

theorem sbkpCoincidence_map {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (g : A →ₐ[K] B) (k : Fin 3) (f : Fin 6 → A) :
    (fun j ↦ g (sbkpCoincidence k f j)) = sbkpCoincidence k (g ∘ f) := by
  fin_cases k <;> ext j <;> fin_cases j <;> simp [sbkpCoincidence]

theorem sbkpCoincidenceTarget_map {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (g : A →ₐ[K] B) (k : Fin 3) (f : Fin 6 → A) :
    g (sbkpCoincidenceTarget k f) = sbkpCoincidenceTarget k (g ∘ f) := by
  fin_cases k <;> rfl

theorem sbkpCoincidence_solve_ne {L : Type*} [Field L] [Algebra K L]
    {c : FaceClass} {Q : (Fin 8 → K) → K} (hQ : ClassForm c Q) (hn : c ≠ .sbkp)
    (k : Fin 3) {x : Fin 6 → L} (hx : AlgebraicIndependent K x)
    (hA : slope (faceLift Q) (inputFace (sbkpCoincidenceInputs k x)) ≠ 0) :
    solve (faceLift Q) (inputFace (sbkpCoincidenceInputs k x)) ≠
      sbkpCoincidenceTarget k x := by
  intro he
  have hz := (solve_spec (faceLift_multiAffine Q) _ hA
    (sbkpCoincidenceTarget k x)).mpr he.symm
  rw [sbkpCoincidence_inputFace, update_idem] at hz
  let P : MvPolynomial (Fin 6) K := faceLift Q
    (update (sbkpCoincidence k X) 7 (sbkpCoincidenceTarget k X))
  have hp : aeval x P = 0 := by
    simpa only [P, faceLift_map, map_update_coords, sbkpCoincidence_map,
      sbkpCoincidenceTarget_map, Function.comp_def, aeval_X] using hz
  have hP := hx.eq_zero_of_aeval_eq_zero P hp
  apply hn ((hQ.sbkpCoincidence_fixed_iff k).mp ?_)
  intro f
  have hf := congrArg (aeval f) hP
  simpa only [P, faceLift_map, map_update_coords, sbkpCoincidence_map,
    sbkpCoincidenceTarget_map, Function.comp_def, aeval_X, faceLift_self hQ.multiAffine,
    map_zero] using hf

def sbkpSliceLeft : Fin 3 → Fin 3 := ![1,0,0]
def sbkpSliceRight : Fin 3 → Fin 3 := ![2,2,1]

def sbkpSliceNine : Fin 4 → Fin 3 → Fin 9 → Fin 11 :=
  ![![![0,1,2,3,4,6,7,9,10],![0,1,2,3,4,6,7,8,10],![0,1,2,3,4,5,7,8,9]],![![0,1,2,3,4,7,8,9,10],![0,1,2,3,4,6,8,9,10],![0,1,2,3,4,5,6,7,9]],![![0,1,2,3,4,7,8,9,10],![0,1,2,3,4,5,8,9,10],![0,1,2,3,4,5,6,7,10]],![![0,1,2,3,4,6,8,9,10],![0,1,2,3,4,5,8,9,10],![0,1,2,3,4,5,6,7,10]]]

def sbkpSliceElim : Fin 4 → Fin 3 → Fin 7 :=
  ![![4,5,6],![4,5,6],![4,5,6],![4,5,6]]

def sbkpSliceOther : Fin 4 → Fin 3 → Fin 3 → Fin 7 → Fin 9 :=
  ![![![![0,0,0,0,0,0,0],![0,1,2,4,5,6,7],![0,1,3,4,5,6,8]],![![0,1,2,3,6,5,7],![0,0,0,0,0,0,0],![0,1,3,4,5,6,8]],![![0,1,2,3,5,6,7],![0,1,2,4,5,6,8],![0,0,0,0,0,0,0]]],![![![0,0,0,0,0,0,0],![0,1,2,4,6,5,7],![0,2,3,4,6,7,8]],![![0,1,2,3,7,5,6],![0,0,0,0,0,0,0],![0,2,3,4,6,7,8]],![![0,1,2,3,5,6,8],![0,1,2,4,5,7,8],![0,0,0,0,0,0,0]]],![![![0,0,0,0,0,0,0],![0,1,3,4,6,5,8],![0,2,3,4,6,7,8]],![![0,1,2,3,5,8,6],![0,0,0,0,0,0,0],![0,2,3,4,6,7,8]],![![0,1,2,3,5,6,8],![0,1,3,4,6,7,8],![0,0,0,0,0,0,0]]],![![![0,0,0,0,0,0,0],![0,1,3,4,5,7,8],![0,2,3,4,6,7,8]],![![0,1,2,4,5,8,7],![0,0,0,0,0,0,0],![0,2,3,4,6,7,8]],![![0,1,2,4,5,7,8],![0,1,3,4,6,7,8],![0,0,0,0,0,0,0]]]]

def sbkpSlicePrivate : Fin 4 → Fin 3 → Fin 7 :=
  ![![2,2,3],![1,1,3],![1,1,2],![1,1,2]]

theorem sbkpSliceNine_spec (l : Fin 4) (k : Fin 3) :
    Injective (sbkpSliceNine l k) ∧
    (∀ j, sbkpSliceNine l k j ≠ lowerIndex (oppFace l) (sbkpSliceElim l k)) ∧
    (∀ j, j ≠ k → Injective (sbkpSliceOther l k j) ∧
      sbkpSliceNine l k ∘ sbkpSliceOther l k j =
        sbkpSliceMap l k ∘ lowerIndex (upperLow l j)) ∧
    (∀ j, sbkpSliceOther l k (sbkpSliceRight k) j ≠
      sbkpSliceOther l k (sbkpSliceLeft k) (sbkpSlicePrivate l k)) := by
  fin_cases l <;> fin_cases k <;>
    simp only [sbkpSliceNine, sbkpSliceElim, sbkpSliceOther, sbkpSlicePrivate,
      sbkpSliceLeft, sbkpSliceRight, sbkpSliceMap, upperIndex, lowerIndex,
      upperLow, oppFace] <;> decide

theorem sbkpSlice_nine_independent [CharZero K] (zero : Bool) (l : Fin 4) (k : Fin 3) :
    AlgebraicIndependent K (sbkpChart (K := K) zero l 0 ∘ sbkpSliceNine l k) :=
  sbkpChart_independent zero l _ (sbkpSliceNine_spec l k).1 _
    (sbkpSliceNine_spec l k).2.1

theorem sbkpSlice_other_shape (zero : Bool) (l : Fin 4) (k j : Fin 3) (hj : j ≠ k) :
    sbkpSlice (K := K) zero l k ∘ lowerIndex (upperLow l j) =
      (sbkpChart zero l 0 ∘ sbkpSliceNine l k) ∘ sbkpSliceOther l k j := by
  rw [comp_assoc, (sbkpSliceNine_spec l k).2.2.1 j hj |>.2]
  rfl

theorem sbkpSlice_lower_independent [CharZero K] (zero : Bool) (l : Fin 4)
    (k j : Fin 3) (hj : j ≠ k) :
    AlgebraicIndependent K (sbkpSlice (K := K) zero l k ∘ lowerIndex (upperLow l j)) := by
  rw [sbkpSlice_other_shape zero l k j hj]
  exact (sbkpSlice_nine_independent zero l k).comp _
    ((sbkpSliceNine_spec l k).2.2.1 j hj).1

theorem sbkpSlice_slopes [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l : Fin 4) (k j : Fin 3) :
    slope (faceLift (S.lower (upperLow l j)))
      (inputFace (sbkpSlice (K := K) zero l k ∘ lowerIndex (upperLow l j))) ≠ 0 := by
  by_cases hj : j = k
  · subst j
    exact sbkpSlice_selected_slope hc zero l k
  · have hQ := hc.1 (oppFace (upperLow l j))
    rw [oppFace_oppFace] at hQ
    exact independent_slope_ne_zero hQ.multiAffine hQ.slope_ne_zero
      (sbkpSlice_lower_independent zero l k j hj)

def sbkpSliceY (S : Face8System K) (zero : Bool) (l : Fin 4) (k j : Fin 3) :
    GenericField K :=
  solve (faceLift (S.lower (upperLow l j)))
    (inputFace (sbkpSlice zero l k ∘ lowerIndex (upperLow l j)))

theorem sbkpSliceY_selected_ne [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l : Fin 4) (k : Fin 3)
    (hn : (c (oppFace (upperLow l k))).1 ≠ .sbkp) :
    sbkpSliceY S zero l k k ≠ sbkpSlice zero l k (upperIndex l 0) := by
  have hQ := hc.1 (oppFace (upperLow l k))
  rw [oppFace_oppFace] at hQ
  have ht : sbkpCoincidenceTarget (sbkpSliceLocal l k)
      (sbkpChart (K := K) zero l 0 ∘ sbkpSliceSix l k) =
      sbkpSlice zero l k (upperIndex l 0) := by
    fin_cases l <;> fin_cases k <;> rfl
  dsimp only [sbkpSliceY]
  rw [sbkpSlice_selected_shape]
  exact ht ▸ sbkpCoincidence_solve_ne hQ hn _ (sbkpSlice_six_independent zero l k)
    (by simpa only [← sbkpSlice_selected_shape] using sbkpSlice_selected_slope hc zero l k)

theorem sbkpSliceY_other_ne [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l : Fin 4) (k : Fin 3) :
    sbkpSliceY S zero l k (sbkpSliceLeft k) ≠
      sbkpSliceY S zero l k (sbkpSliceRight k) := by
  have hj : sbkpSliceLeft k ≠ k ∧ sbkpSliceRight k ≠ k := by
    revert k
    decide
  have hQ := hc.1 (oppFace (upperLow l (sbkpSliceLeft k)))
  rw [oppFace_oppFace] at hQ
  have hx := sbkpSlice_nine_independent (K := K) zero l k
  have hf := ((sbkpSliceNine_spec l k).2.2.1 _ hj.1).1
  dsimp only [sbkpSliceY]
  rw [sbkpSlice_other_shape zero l k _ hj.1, sbkpSlice_other_shape zero l k _ hj.2]
  apply sbkpSolve_ne_of_private hx _ _ _ _ (sbkpSlicePrivate l k)
  · intro j hjs
    exact hf.ne hjs
  · exact (sbkpSliceNine_spec l k).2.2.2
  · simpa only [← sbkpSlice_other_shape zero l k _ hj.1] using
      sbkpSlice_slopes hc zero l k (sbkpSliceLeft k)
  · exact independent_W_ne_zero hQ.multiAffine _ (hQ.W_ne_zero _)
      (hx.comp _ hf)

theorem sbkpSlice_raw_separation (zero : Bool) (l : Fin 4) (k : Fin 3) :
    sbkpSlice (K := K) zero l k (upperIndex l 1) ≠
      sbkpSlice zero l k (upperIndex l (![3,2,2] k)) := by
  fin_cases l <;> fin_cases k <;>
    apply (genericCoords_algebraicIndependent (K := K)).injective.ne <;> decide

theorem sbkpPole_slice_ne {A : Type*} [Field A] (k : Fin 3) (f : Fin 7 → A)
    (he : f (![1,1,2] k) = f (![2,3,3] k))
    (h₁ : f 0 ≠ f (![4,5,6] k)) (h₂ : f 1 ≠ f (![3,2,2] k))
    (h₃ : f (![5,4,4] k) ≠ f (![6,6,5] k)) : sbkpPole f ≠ 0 := by
  fin_cases k
  · change f 1 = f 2 at he
    change f 0 ≠ f 4 at h₁
    change f 1 ≠ f 3 at h₂
    change f 5 ≠ f 6 at h₃
    have hf : sbkpPole f = (f 0-f 4)*(f 1-f 3)*(f 5-f 6) := by
      unfold sbkpPole
      rw [← he]
      ring
    rw [hf]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
      (sub_ne_zero.mpr h₃)
  · change f 1 = f 3 at he
    change f 0 ≠ f 5 at h₁
    change f 1 ≠ f 2 at h₂
    change f 4 ≠ f 6 at h₃
    have hf : sbkpPole f = -(f 0-f 5)*(f 1-f 2)*(f 4-f 6) := by
      unfold sbkpPole
      rw [← he]
      ring
    rw [hf]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h₁))
      (sub_ne_zero.mpr h₂)) (sub_ne_zero.mpr h₃)
  · change f 2 = f 3 at he
    change f 0 ≠ f 6 at h₁
    change f 1 ≠ f 2 at h₂
    change f 4 ≠ f 5 at h₃
    have hf : sbkpPole f = -(f 0-f 6)*(f 1-f 2)*(f 4-f 5) := by
      unfold sbkpPole
      rw [← he]
      ring
    rw [hf]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h₁))
      (sub_ne_zero.mpr h₂)) (sub_ne_zero.mpr h₃)

theorem sbkpSlice_upper_pole_ne [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l : Fin 4) (k : Fin 3)
    (hn : (c (oppFace (upperLow l k))).1 ≠ .sbkp) :
    sbkpPole ![sbkpSlice zero l k (upperIndex l 0),
      sbkpSlice zero l k (upperIndex l 1), sbkpSlice zero l k (upperIndex l 2),
      sbkpSlice zero l k (upperIndex l 3), sbkpSliceY S zero l k 0,
      sbkpSliceY S zero l k 1, sbkpSliceY S zero l k 2] ≠ 0 := by
  have h₁ := (sbkpSliceY_selected_ne hc zero l k hn).symm
  have h₂ := sbkpSlice_raw_separation (K := K) zero l k
  have h₃ := sbkpSliceY_other_ne hc zero l k
  have heq : sbkpSlice (K := K) zero l k (upperIndex l (![1,1,2] k)) =
      sbkpSlice zero l k (upperIndex l (![2,3,3] k)) := by
    fin_cases l <;> fin_cases k <;> rfl
  apply sbkpPole_slice_ne k _
  · fin_cases k <;> exact heq
  · fin_cases k <;> exact h₁
  · fin_cases k <;> exact h₂
  · fin_cases k <;> exact h₃

theorem sbkpPole_face (x a b d u v w : K) :
    sbkpPole (fun j : Fin 7 ↦ face x a b d u v w j.castSucc) =
      sbkpPole ![x,a,b,d,u,v,w] := by
  congr 1
  ext j
  fin_cases j <;> rfl

theorem sbkpChart_upperAS_ne_zero_of_mixed [CharZero K]
    {c : ClassWord} {S : Face8System K} (hc : HasClasses c S)
    (zero : Bool) (l : Fin 4) (hu : (c l).2 = .sbkp)
    (k : Fin 3) (hn : (c (oppFace (upperLow l k))).1 ≠ .sbkp) :
    aeval (sbkpChart (K := K) zero l 0) (upperAS S l) ≠ 0 := by
  intro hz
  have he := sbkpSlice_transfer zero l k (upperAS S l) hz
  rw [sbkp_aeval_upperAS hc.multiAffine _ _ (sbkpSlice_slopes hc zero l k)] at he
  have hQ := (hc.2 l).sbkp_lift (L := GenericField K)
  rw [hu] at hQ
  obtain ⟨μ, hμ, hQ⟩ := ClassForm.sbkp_iff.mp hQ
  rw [hQ, slope_scale] at he
  have hs : slope schwarzianBKP
      ((initialOfCoords (sbkpSlice (K := K) zero l k)).upperFaceS (systemLift S) l) ≠ 0 := by
    rw [← sbkpPole_eq_slope, sbkp_upperFaceS_shape, sbkpPole_face]
    simpa only [sbkpSliceY, Initial.lowerSolveS, systemLift, lowerFace_coords] using
      sbkpSlice_upper_pole_ne hc zero l k hn
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ sbkpSlice_slopes hc zero l k j)
    (mul_ne_zero hμ hs) he

/-- The opposite Schwarzian slope survives both distinguished divisors. -/
theorem sbkpChart_upperAS_ne_zero [CharZero K]
    {c : ClassWord} {S : Face8System K} (hc : HasClasses c S)
    (zero : Bool) (l : Fin 4) (hu : (c l).2 = .sbkp) :
    aeval (sbkpChart (K := K) zero l 0) (upperAS S l) ≠ 0 := by
  by_cases hb : ∀ m, m ≠ l → (c m).1 = .sbkp
  · exact sbkpChart_upperAS_ne_zero_of_sbkp_bystanders hc zero l hu hb
  · push Not at hb
    obtain ⟨m, hm, hmc⟩ := hb
    have hinc : ∀ l m : Fin 4, m ≠ l → ∃ k, oppFace (upperLow l k) = m := by decide
    obtain ⟨k, rfl⟩ := hinc l m hm
    exact sbkpChart_upperAS_ne_zero_of_mixed hc zero l hu k hmc

theorem sbkp_independent_const_ne_zero {L : Type*} [Field L] [Algebra K L]
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hn : faceConst Q ≠ 0)
    {x : Fin 7 → L} (hx : AlgebraicIndependent K x) :
    faceConst (faceLift Q) (inputFace x) ≠ 0 := by
  intro hz
  let P : MvPolynomial (Fin 7) K := faceLift Q (inputFace X)
  have hP : aeval x P = 0 := by
    rw [show P = faceLift Q (inputFace X) from rfl, faceLift_map, aeval_inputFace]
    have hi : update (inputFace x) (7 : Fin 8) 0 = inputFace x := by
      ext j
      fin_cases j <;> simp [inputFace, update, Fin.snoc]
    simpa only [aeval_X, faceConst, hi] using hz
  have hp := hx.eq_zero_of_aeval_eq_zero P hP
  apply hn
  funext f
  have he := congrArg (aeval (fun j : Fin 7 ↦ f j.castSucc)) hp
  simpa only [P, faceLift_map, aeval_inputFace, aeval_X, inputFace_restrict,
    faceLift_self hQ, map_zero, faceConst, Pi.zero_apply] using he

theorem sbkpChart_other_coefficients [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l m : Fin 4) (hm : m ≠ l) :
    aeval (sbkpChart (K := K) zero l 0) (lowerAS S (oppFace m)) ≠ 0 ∧
      aeval (sbkpChart (K := K) zero l 0) (lowerBS S (oppFace m)) ≠ 0 := by
  rw [sbkp_aeval_lowerAS hc.multiAffine, sbkp_aeval_lowerBS hc.multiAffine]
  exact ⟨independent_slope_ne_zero (hc.1 m).multiAffine (hc.1 m).slope_ne_zero
    (sbkpChart_other_lower_independent zero l m hm),
    sbkp_independent_const_ne_zero (hc.1 m).multiAffine (hc.1 m).faceConst_ne_zero
      (sbkpChart_other_lower_independent zero l m hm)⟩

def sbkpDivisorPoly (zero : Bool) (l : Fin 4) : MvPolynomial (Fin 11) K :=
  sbkpDivisor zero (X ∘ lowerIndex (oppFace l))

theorem sbkpDivisorPoly_aeval {L : Type*} [Field L] [Algebra K L]
    (zero : Bool) (l : Fin 4) (q : Fin 11 → L) :
    aeval q (sbkpDivisorPoly (K := K) zero l) =
      sbkpDivisor zero (q ∘ lowerIndex (oppFace l)) := by
  exact (map_sbkpDivisor (aeval q).toRingHom zero (X ∘ lowerIndex (oppFace l))).trans
    (congrArg (sbkpDivisor zero) (by ext j; exact aeval_X (R := K) q _))

theorem sbkpChart_opposite_divisor [CharZero K] (zero : Bool) (l : Fin 4) :
    sbkpDivisor (!zero) (sbkpChart (K := K) zero l 0 ∘ lowerIndex (oppFace l)) ≠ 0 := by
  intro hz
  have he := sbkpChart_transfer zero l 0 (sbkpDivisorPoly (K := K) (!zero) l)
    (sbkpEmbed l (sbkpDivisorWitness (K := K) zero) 0)
    (by rw [sbkpEmbed_lower]; exact (sbkpDivisorWitness_spec zero).1)
    (by rw [aeval_sbkpChartA, sbkpEmbed_lower]
        exact (sbkpDivisorWitness_spec (K := K) zero).2.2 0)
    (by rwa [sbkpDivisorPoly_aeval (K := K)])
  rw [sbkpDivisorPoly_aeval (K := K), sbkpEmbed_lower] at he
  exact (sbkpDivisorWitness_spec zero).2.1 he

theorem sbkpChart_own_coefficients [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l : Fin 4) (hl : (c l).1 = .sbkp) :
    (if zero then aeval (sbkpChart (K := K) zero l 0) (lowerBS S (oppFace l))
      else aeval (sbkpChart (K := K) zero l 0) (lowerAS S (oppFace l))) = 0 ∧
    (if zero then aeval (sbkpChart (K := K) zero l 0) (lowerAS S (oppFace l))
      else aeval (sbkpChart (K := K) zero l 0) (lowerBS S (oppFace l))) ≠ 0 := by
  have hQ := hc.1 l
  rw [hl] at hQ
  obtain ⟨μ, hμ, hQ⟩ := ClassForm.sbkp_iff.mp hQ
  have hr := sbkpChart_root (K := K) zero l 0
  have hn := sbkpChart_opposite_divisor (K := K) zero l
  rw [sbkp_aeval_lowerAS hc.multiAffine, sbkp_aeval_lowerBS hc.multiAffine,
    hQ, sbkp_faceLift_scale, sbkp_faceLift_sbkp]
  have ha : algebraMap K (GenericField K) μ ≠ 0 := (map_ne_zero _).mpr hμ
  have hp := sbkpPole_eq_slope (inputFace
    (sbkpChart (K := K) zero l 0 ∘ lowerIndex (oppFace l)))
  have hz := sbkpZero_eq_const (inputFace
    (sbkpChart (K := K) zero l 0 ∘ lowerIndex (oppFace l)))
  have hi : (fun j : Fin 7 ↦ inputFace
      (sbkpChart (K := K) zero l 0 ∘ lowerIndex (oppFace l)) j.castSucc) =
      sbkpChart zero l 0 ∘ lowerIndex (oppFace l) := by
    ext j
    exact inputFace_castSucc _ j
  rw [hi] at hp hz
  cases zero <;>
    simpa only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      slope_scale, faceConst_scale, sbkpDivisor, ← hp, ← hz, mul_eq_zero, ha,
      false_or, ne_eq] using And.intro hr hn

theorem sbkp_independent_ne_zero {ι L : Type*} [Field L] [Algebra K L]
    {x : ι → L} (hx : AlgebraicIndependent K x) (i : ι) : x i ≠ 0 := by
  intro hz
  exact X_ne_zero i (hx.eq_zero_of_aeval_eq_zero (X i) (by simpa using hz))

theorem sbkp_independent_affine_ne_zero {ι L : Type*} [DecidableEq ι]
    [Field L] [Algebra K L] {x : ι → L} (hx : AlgebraicIndependent K x)
    (i j : ι) (hij : i ≠ j) (a b d : K) (ha : a ≠ 0) :
    algebraMap K L a * x i + algebraMap K L b * x j + algebraMap K L d ≠ 0 := by
  intro hz
  let P : MvPolynomial ι K := C a * X i + C b * X j + C d
  have hp := hx.eq_zero_of_aeval_eq_zero P (by simpa only [P, map_add, map_mul,
    aeval_C, aeval_X] using hz)
  have h₀ := congrArg (MvPolynomial.eval (0 : ι → K)) hp
  have h₁ := congrArg (MvPolynomial.eval (update (0 : ι → K) i 1)) hp
  simp only [P, map_add, map_mul, eval_C, eval_X, Pi.zero_apply, update_self,
    update_of_ne hij.symm, mul_zero, mul_one, zero_add, map_zero] at h₀ h₁
  apply ha
  linear_combination h₁ - h₀

theorem sbkp_nonS_slope_ne_zero {L : Type*} [Field L] [Algebra K L]
    {c : FaceClass} {Q : (Fin 8 → K) → K} (hQ : ClassForm c Q)
    (hn : c ≠ .sbkp) (f : Fin 8 → L)
    (hx : AlgebraicIndependent K (fun j : Fin 4 ↦ f (j.castLE (by decide))))
    (hy : ∀ j : Fin 3, f (![4,5,6] j) ≠ 0) : slope (faceLift Q) f ≠ 0 := by
  have hf (j : Fin 7) : f j.castSucc ≠ 0 := by
    fin_cases j
    all_goals first | exact sbkp_independent_ne_zero hx 0
                    | exact sbkp_independent_ne_zero hx 1
                    | exact sbkp_independent_ne_zero hx 2
                    | exact sbkp_independent_ne_zero hx 3
                    | exact hy 0 | exact hy 1 | exact hy 2
  induction hQ with
  | lin s p q r d hs hp hq hr =>
      rw [sbkp_faceLift_lin, class_lin_slope]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hs)
        ((map_ne_zero _).mpr hp)) ((map_ne_zero _).mpr hq)) ((map_ne_zero _).mpr hr)
  | miwa a b ha hb =>
      rw [sbkp_faceLift_miwa, class_miwa_slope]
      exact mul_ne_zero ((map_ne_zero _).mpr ha) (hf 0)
  | edge a b d ha hb =>
      rw [sbkp_faceLift_edge, class_edge_slope]
      exact mul_ne_zero ((map_ne_zero _).mpr hb)
        (sbkp_independent_affine_ne_zero hx 0 2 (by decide) a b d ha)
  | binom i κ μ hi hκ hμ =>
      rw [sbkp_faceLift_binom, class_binom_slope]
      apply mul_ne_zero ((map_ne_zero _).mpr hμ)
      apply prod_ne_zero_iff.mpr
      intro j hj
      exact hf ⟨j, by have := (mem_erase.mp hj).1; omega⟩
  | sbkp μ hμ => exact (hn rfl).elim
  | scale h μ hμ ih =>
      rw [sbkp_faceLift_scale, slope_scale]
      exact mul_ne_zero ((map_ne_zero _).mpr hμ) (ih hn)

def sbkpRawIndex (l : Fin 4) : Fin 4 → Fin 11 :=
  ![upperIndex l 0,upperIndex l 1,upperIndex l 2,upperIndex l 3]

theorem sbkpChart_raw_independent [CharZero K] (zero : Bool) (l : Fin 4) :
    AlgebraicIndependent K (sbkpChart (K := K) zero l 0 ∘ sbkpRawIndex l) := by
  refine sbkpChart_independent zero l (sbkpRawIndex l) ?_ 0 ?_
  · fin_cases l <;> simp only [sbkpRawIndex, upperIndex] <;> decide
  · fin_cases l <;> simp only [sbkpRawIndex, upperIndex] <;> decide

theorem sbkp_lowerSolve_coeff {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (q : Fin 11 → L) (m : Fin 4) :
    (initialOfCoords q).lowerSolveS (systemLift S) m =
      -aeval q (lowerBS S m) / aeval q (lowerAS S m) := by
  rw [sbkp_aeval_lowerAS hS, sbkp_aeval_lowerBS hS]
  change solve (faceLift (S.lower m)) ((initialOfCoords q).lowerFace m) = _
  rw [lowerFace_coords]
  rfl

theorem sbkpChart_opposite_upperAS [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l : Fin 4) :
    aeval (sbkpChart (K := K) zero l 0) (upperAS S l) ≠ 0 := by
  by_cases hu : (c l).2 = .sbkp
  · exact sbkpChart_upperAS_ne_zero hc zero l hu
  have hr (k : Fin 3) :
      aeval (sbkpChart (K := K) zero l 0) (lowerAS S (upperLow l k)) ≠ 0 ∧
      aeval (sbkpChart (K := K) zero l 0) (lowerBS S (upperLow l k)) ≠ 0 := by
    have hne : oppFace (upperLow l k) ≠ l := by fin_cases l <;> fin_cases k <;> decide
    simpa only [oppFace_oppFace] using sbkpChart_other_coefficients hc zero l _ hne
  have hreg (k : Fin 3) := (sbkp_aeval_lowerAS hc.multiAffine
    (sbkpChart (K := K) zero l 0) (upperLow l k)) ▸ (hr k).1
  rw [sbkp_aeval_upperAS hc.multiAffine _ _ hreg]
  apply mul_ne_zero (prod_ne_zero_iff.mpr fun k _ ↦ hreg k)
  apply sbkp_nonS_slope_ne_zero (hc.2 l) hu
  · convert sbkpChart_raw_independent (K := K) zero l using 1
    fin_cases l <;> ext j <;> fin_cases j <;> rfl
  · intro j
    have he : ((initialOfCoords (sbkpChart (K := K) zero l 0)).upperFaceS
        (systemLift S) l) (![4,5,6] j) =
        (initialOfCoords (sbkpChart zero l 0)).lowerSolveS (systemLift S) (upperLow l j) := by
      fin_cases l <;> fin_cases j <;> rfl
    rw [he, sbkp_lowerSolve_coeff hc.multiAffine]
    exact div_ne_zero (neg_ne_zero.mpr (hr j).2) (hr j).1

theorem sbkp_homog_at_pole {L : Type*} [Field L] [Algebra K L]
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (n d : Fin 8 → L)
    (k : Fin 8) (hk : d k = 0) (hd : ∀ j, j ≠ k → d j ≠ 0) :
    homog Q n d = n k * (∏ j, update d k 1 j) *
      slotPartial (faceLift Q) k (fun j ↦ n j / update d k 1 j) := by
  have hD (j : Fin 8) : update d k 1 j ≠ 0 := by
    by_cases hj : j = k
    · subst j; simp
    · simpa only [update_of_ne hj] using hd j hj
  have hs (t : L) : (fun j ↦ update n k t j / update d k 1 j) =
      update (fun j ↦ n j / update d k 1 j) k t := by
    ext j
    by_cases hj : j = k
    · subst j; simp
    · simp [update_of_ne hj]
  rw [← homog_faceLift (L := L) hQ, homog_pole _ _ _ k hk,
    homog_eq_prod_mul (faceLift_multiAffine Q) _ _ hD,
    homog_eq_prod_mul (faceLift_multiAffine Q) _ _ hD, hs, hs]
  dsimp only [slotPartial]
  ring

theorem sbkp_homog_pole_coefficients {L : Type*} [Field L] [Algebra K L]
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (n d : Fin 8 → L)
    (k : Fin 8) (hk7 : k ≠ 7) (hk : d k = 0)
    (hd : ∀ j, j ≠ k → d j ≠ 0) (hn7 : n 7 = 0) (hd7 : d 7 = 1) :
    let f := fun j ↦ n j / update d k 1 j
    let D := n k * ∏ j, update d k 1 j
    homog Q (update n 7 1) (update d 7 0) = D *
      (slotPartial (faceLift Q) k (update f 7 1) - slotPartial (faceLift Q) k f) ∧
    homog Q n d = D * slotPartial (faceLift Q) k f := by
  dsimp only
  refine ⟨?_, sbkp_homog_at_pole hQ n d k hk hd⟩
  have hdu : update d 7 1 = d := update_eq_self_iff.mpr hd7.symm
  have hnu : update n 7 0 = n := update_eq_self_iff.mpr hn7.symm
  have hshape : (fun j ↦ update n 7 1 j / update d k 1 j) =
      update (fun j ↦ n j / update d k 1 j) 7 1 := by
    ext j
    by_cases hj : j = 7
    · subst j; simp [update_of_ne hk7.symm, hd7]
    · simp [update_of_ne hj]
  rw [homog_update_seven, hdu, hnu, sbkp_homog_at_pole hQ _ d k hk hd,
    sbkp_homog_at_pole hQ n d k hk hd, hshape, update_of_ne hk7]
  ring

def sbkpUN {L : Type*} [Field L] [Algebra K L] (S : Face8System K)
    (q : Fin 11 → L) (i : Fin 4) : Fin 8 → L := fun j ↦ aeval q (upperNS S 0 i j)

def sbkpUD {L : Type*} [Field L] [Algebra K L] (S : Face8System K)
    (q : Fin 11 → L) (i : Fin 4) : Fin 8 → L := fun j ↦ aeval q (upperDS S 1 i j)

def sbkpPoleInput {L : Type*} [Field L] [Algebra K L] (S : Face8System K)
    (q : Fin 11 → L) (i : Fin 4) (k : Fin 3) : Fin 8 → L :=
  fun j ↦ sbkpUN S q i j / update (sbkpUD S q i) (![4,5,6] k) 1 j

theorem sbkpUN_shape {L : Type*} [Field L] [Algebra K L] (S : Face8System K)
    (q : Fin 11 → L) (i : Fin 4) : sbkpUN S q i =
    ![q (upperIndex i 0),q (upperIndex i 1),q (upperIndex i 2),q (upperIndex i 3),
      -aeval q (lowerBS S (upperLow i 0)), -aeval q (lowerBS S (upperLow i 1)),
      -aeval q (lowerBS S (upperLow i 2)),0] := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [sbkpUN, upperNS, upperIndex, upperLow]

theorem sbkpUD_shape {L : Type*} [Field L] [Algebra K L] (S : Face8System K)
    (q : Fin 11 → L) (i : Fin 4) : sbkpUD S q i =
    ![1,1,1,1,aeval q (lowerAS S (upperLow i 0)),aeval q (lowerAS S (upperLow i 1)),
      aeval q (lowerAS S (upperLow i 2)),1] := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [sbkpUD, upperDS, upperLow]

theorem sbkp_aeval_upper_pairs {L : Type*} [Field L] [Algebra K L]
    (S : Face8System K) (q : Fin 11 → L) (i : Fin 4) :
    aeval q (upperAS S i) =
      homog (S.upper i) (update (sbkpUN S q i) 7 1) (update (sbkpUD S q i) 7 0) ∧
    aeval q (upperBS S i) = homog (S.upper i) (sbkpUN S q i) (sbkpUD S q i) := by
  constructor
  · rw [upperAS, map_homog]
    congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;> simp [sbkpUN, sbkpUD, upperNS, upperDS]
  · exact map_homog (aeval q) _ _ _

theorem sbkp_upper_pole {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (q : Fin 11 → L) (i : Fin 4) (k : Fin 3)
    (hA : aeval q (lowerAS S (upperLow i k)) = 0)
    (hB : aeval q (lowerBS S (upperLow i k)) ≠ 0)
    (hr : ∀ j, j ≠ k → aeval q (lowerAS S (upperLow i j)) ≠ 0)
    (hp : slotPartial (faceLift (S.upper i)) (![4,5,6] k) (sbkpPoleInput S q i k) ≠ 0)
    (he : slotPartial (faceLift (S.upper i)) (![4,5,6] k)
        (update (sbkpPoleInput S q i k) 7 1) =
      slotPartial (faceLift (S.upper i)) (![4,5,6] k) (sbkpPoleInput S q i k)) :
    aeval q (upperAS S i) = 0 ∧ aeval q (upperBS S i) ≠ 0 := by
  have hk7 : (![4,5,6] k : Fin 8) ≠ 7 := by fin_cases k <;> decide
  have hd : ∀ j, j ≠ (![4,5,6] k : Fin 8) → sbkpUD S q i j ≠ 0 := by
    rw [sbkpUD_shape]
    fin_cases k <;> intro j hj <;> fin_cases j <;> simp_all
  have hk : sbkpUD S q i (![4,5,6] k) = 0 := by
    rw [sbkpUD_shape]
    fin_cases k <;> exact hA
  have hn : sbkpUN S q i (![4,5,6] k) ≠ 0 := by
    rw [sbkpUN_shape]
    fin_cases k <;> exact neg_ne_zero.mpr hB
  have hn7 : sbkpUN S q i 7 = 0 := by rw [sbkpUN_shape]; rfl
  have hd7 : sbkpUD S q i 7 = 1 := by rw [sbkpUD_shape]; rfl
  have ht := sbkp_homog_pole_coefficients (hS.2 i) (sbkpUN S q i)
    (sbkpUD S q i) (![4,5,6] k) hk7 hk hd hn7 hd7
  have hD : sbkpUN S q i (![4,5,6] k) * ∏ j, update (sbkpUD S q i) (![4,5,6] k) 1 j ≠ 0 := by
    apply mul_ne_zero hn
    apply prod_ne_zero_iff.mpr
    intro j _
    by_cases hj : j = (![4,5,6] k : Fin 8)
    · subst j; simp
    · simpa only [update_of_ne hj] using hd j hj
  rw [(sbkp_aeval_upper_pairs S q i).1, (sbkp_aeval_upper_pairs S q i).2, ht.1, ht.2]
  change _ * (slotPartial (faceLift (S.upper i)) (![4,5,6] k)
      (update (sbkpPoleInput S q i k) 7 1) -
      slotPartial (faceLift (S.upper i)) (![4,5,6] k) (sbkpPoleInput S q i k)) = 0 ∧ _
  exact ⟨by rw [he, sub_self, mul_zero], mul_ne_zero hD hp⟩

theorem sbkpChart_raw_ne [CharZero K] (zero : Bool) (l i : Fin 4) (j : Fin 4) :
    sbkpChart (K := K) zero l 0 (sbkpRawIndex i j) ≠ 0 := by
  have hn : sbkpRawIndex i j ≠ lowerIndex (oppFace l) 0 := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp only [sbkpRawIndex, upperIndex, lowerIndex, oppFace] <;> decide
  rw [sbkpChart, update_of_ne hn]
  exact sbkp_independent_ne_zero (genericCoords_algebraicIndependent (K := K)) _

theorem sbkp_pair_vectors {L : Type*} [Field L] (r : Fin 4 → L)
    (A B : Fin 3 → L) (zero : Bool) (k : Fin 3)
    (hr : ∀ j, r j ≠ 0) (hreg : ∀ j, j ≠ k → A j ≠ 0 ∧ B j ≠ 0)
    (ho : if zero then B k = 0 ∧ A k ≠ 0 else A k = 0 ∧ B k ≠ 0) :
    let n := ![r 0,r 1,r 2,r 3,-B 0,-B 1,-B 2,0]
    let d := ![1,1,1,1,A 0,A 1,A 2,1]
    (∀ j : Fin 8, j ≠ 7 → j ≠ (![4,5,6] k : Fin 8) → n j ≠ 0 ∧ d j ≠ 0) ∧
    (if zero then n (![4,5,6] k) = 0 ∧ d (![4,5,6] k) ≠ 0
      else d (![4,5,6] k) = 0 ∧ n (![4,5,6] k) ≠ 0) := by
  dsimp only
  constructor
  · intro j hj7 hjk
    fin_cases j
    · exact ⟨hr 0, one_ne_zero⟩
    · exact ⟨hr 1, one_ne_zero⟩
    · exact ⟨hr 2, one_ne_zero⟩
    · exact ⟨hr 3, one_ne_zero⟩
    · have hk : (0 : Fin 3) ≠ k := by intro he; subst k; exact hjk rfl
      exact ⟨neg_ne_zero.mpr (hreg 0 hk).2, (hreg 0 hk).1⟩
    · have hk : (1 : Fin 3) ≠ k := by intro he; subst k; exact hjk rfl
      exact ⟨neg_ne_zero.mpr (hreg 1 hk).2, (hreg 1 hk).1⟩
    · have hk : (2 : Fin 3) ≠ k := by intro he; subst k; exact hjk rfl
      exact ⟨neg_ne_zero.mpr (hreg 2 hk).2, (hreg 2 hk).1⟩
    · exact (hj7 rfl).elim
  · cases zero
    · fin_cases k <;> exact ⟨ho.1, neg_ne_zero.mpr ho.2⟩
    · fin_cases k <;> exact ⟨neg_eq_zero.mpr ho.1, ho.2⟩

theorem sbkpChart_upper_pairs [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l i : Fin 4) (k : Fin 3)
    (hl : (c l).1 = .sbkp) (hinc : upperLow i k = oppFace l) :
    let q := sbkpChart (K := K) zero l 0
    (∀ j : Fin 8, j ≠ 7 → j ≠ (![4,5,6] k : Fin 8) →
      sbkpUN S q i j ≠ 0 ∧ sbkpUD S q i j ≠ 0) ∧
    (if zero then sbkpUN S q i (![4,5,6] k) = 0 ∧ sbkpUD S q i (![4,5,6] k) ≠ 0
      else sbkpUD S q i (![4,5,6] k) = 0 ∧ sbkpUN S q i (![4,5,6] k) ≠ 0) := by
  dsimp only
  have hi : Injective (upperLow i) := by fin_cases i <;> simp only [upperLow] <;> decide
  have hr (j : Fin 3) (hj : j ≠ k) :
      aeval (sbkpChart (K := K) zero l 0) (lowerAS S (upperLow i j)) ≠ 0 ∧
      aeval (sbkpChart (K := K) zero l 0) (lowerBS S (upperLow i j)) ≠ 0 := by
    have hn : oppFace (upperLow i j) ≠ l := by
      intro he
      apply hj (hi ?_)
      rw [hinc, ← he, oppFace_oppFace]
    simpa only [oppFace_oppFace] using sbkpChart_other_coefficients hc zero l _ hn
  have ho := sbkpChart_own_coefficients hc zero l hl
  rw [← hinc] at ho
  rw [sbkpUN_shape, sbkpUD_shape]
  have hh := sbkp_pair_vectors
    (fun j ↦ sbkpChart (K := K) zero l 0 (sbkpRawIndex i j))
    (fun j ↦ aeval (sbkpChart (K := K) zero l 0) (lowerAS S (upperLow i j)))
    (fun j ↦ aeval (sbkpChart (K := K) zero l 0) (lowerBS S (upperLow i j)))
    zero k (sbkpChart_raw_ne zero l i) hr (by cases zero <;> exact ho)
  simpa only [sbkpRawIndex, Matrix.cons_val] using hh

theorem sbkpPoleInput_raw {L : Type*} [Field L] [Algebra K L]
    (S : Face8System K) (q : Fin 11 → L) (i : Fin 4) (k : Fin 3) (j : Fin 4) :
    sbkpPoleInput S q i k (j.castLE (by decide)) = q (sbkpRawIndex i j) := by
  rw [sbkpPoleInput, sbkpUN_shape, sbkpUD_shape]
  fin_cases k <;> fin_cases j <;> simp [update, sbkpRawIndex]

theorem sbkpPoleInput_other {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (q : Fin 11 → L)
    (i : Fin 4) (k j : Fin 3) (hj : j ≠ k) :
    sbkpPoleInput S q i k (![4,5,6] j) =
      (initialOfCoords q).lowerSolveS (systemLift S) (upperLow i j) := by
  rw [sbkpPoleInput, sbkpUN_shape, sbkpUD_shape, sbkp_lowerSolve_coeff hS]
  fin_cases k <;> fin_cases j <;> simp_all [update]

theorem sbkpChart_any_raw_independent [CharZero K] (zero : Bool) (l i : Fin 4) :
    AlgebraicIndependent K (sbkpChart (K := K) zero l 0 ∘ sbkpRawIndex i) := by
  refine sbkpChart_independent zero l (sbkpRawIndex i) ?_ 0 ?_
  · fin_cases i <;> simp only [sbkpRawIndex, upperIndex] <;> decide
  · fin_cases l <;> fin_cases i <;>
      simp only [sbkpRawIndex, upperIndex, lowerIndex, oppFace] <;> decide

theorem sbkpChart_lower_affine_ne [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (zero : Bool) (l m : Fin 4) (hm : m ≠ l)
    (j : Fin 7) (hj : j ≠ 0) (a b d : K) (hb : b ≠ 0) :
    algebraMap K (GenericField K) a * sbkpChart zero l 0 (lowerIndex (oppFace m) j) +
      algebraMap K (GenericField K) b *
        (initialOfCoords (sbkpChart zero l 0)).lowerSolveS (systemLift S) (oppFace m) +
      algebraMap K (GenericField K) d ≠ 0 := by
  let x := sbkpChart (K := K) zero l 0 ∘ lowerIndex (oppFace m)
  have hx : AlgebraicIndependent K x := sbkpChart_other_lower_independent zero l m hm
  have hA := independent_slope_ne_zero (hc.1 m).multiAffine (hc.1 m).slope_ne_zero hx
  have hW := independent_W_ne_zero (hc.1 m).multiAffine 0 ((hc.1 m).W_ne_zero 0) hx
  have hnot := sbkpSolve_not_mem_of_private hx (S.lower (oppFace m)) id 0
    (fun j hj ↦ hj) hA hW
  let M := IntermediateField.adjoin K (x '' ({0}ᶜ : Set (Fin 7)))
  have hxj : x j ∈ M := IntermediateField.subset_adjoin K _ ⟨j, by simpa, rfl⟩
  have hbm : algebraMap K (GenericField K) b ≠ 0 := (map_ne_zero _).mpr hb
  simp only [Initial.lowerSolveS, systemLift, lowerFace_coords]
  intro he
  have hy : solve (faceLift (S.lower (oppFace m))) (inputFace x) =
      -(algebraMap K (GenericField K) a * x j + algebraMap K (GenericField K) d) /
        algebraMap K (GenericField K) b := by
    apply (eq_div_iff hbm).mpr
    change algebraMap K (GenericField K) a * x j + algebraMap K (GenericField K) b *
      solve (faceLift (S.lower (oppFace m))) (inputFace x) +
      algebraMap K (GenericField K) d = 0 at he
    linear_combination he
  change solve (faceLift (S.lower (oppFace m))) (inputFace x) ∉ M at hnot
  apply hnot
  rw [hy]
  exact M.div_mem (M.neg_mem (M.add_mem (M.mul_mem (M.algebraMap_mem a) hxj)
    (M.algebraMap_mem d))) (M.algebraMap_mem b)

theorem sbkpChart_edge_factor [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (l i : Fin 4) (k t : Fin 3) (ht : t ≠ k)
    (hinc : upperLow i k = oppFace l) (r : Fin 4) (j : Fin 7) (hj : j ≠ 0)
    (hcoord : lowerIndex (upperLow i t) j = sbkpRawIndex i r)
    (a b d : K) (hb : b ≠ 0) :
    algebraMap K (GenericField K) a * sbkpPoleInput S (sbkpChart false l 0) i k
      (r.castLE (by decide)) +
    algebraMap K (GenericField K) b * sbkpPoleInput S (sbkpChart false l 0) i k
      (![4,5,6] t) + algebraMap K (GenericField K) d ≠ 0 := by
  have hi : Injective (upperLow i) := by fin_cases i <;> simp only [upperLow] <;> decide
  have hm : oppFace (upperLow i t) ≠ l := by
    intro he
    apply ht (hi ?_)
    rw [hinc, ← he, oppFace_oppFace]
  rw [sbkpPoleInput_raw, sbkpPoleInput_other hc.multiAffine _ _ _ _ ht]
  have hh := sbkpChart_lower_affine_ne hc false l (oppFace (upperLow i t)) hm
    j hj a b d hb
  simpa only [oppFace_oppFace, hcoord] using hh

theorem sbkpChart_nonbinom_pole [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (l i : Fin 4) (k : Fin 3) (hl : (c l).1 = .sbkp)
    (hinc : upperLow i k = oppFace l) (hnS : (c i).2 ≠ .sbkp)
    (hnB : (c i).2 ≠ .binom) :
    aeval (sbkpChart (K := K) false l 0) (upperAS S i) = 0 ∧
      aeval (sbkpChart (K := K) false l 0) (upperBS S i) ≠ 0 := by
  let q := sbkpChart (K := K) false l 0
  let f := sbkpPoleInput S q i k
  have ho := sbkpChart_own_coefficients hc false l hl
  rw [← hinc] at ho
  have hi : Injective (upperLow i) := by fin_cases i <;> simp only [upperLow] <;> decide
  have hr (j : Fin 3) (hj : j ≠ k) : aeval q (lowerAS S (upperLow i j)) ≠ 0 := by
    have hm : oppFace (upperLow i j) ≠ l := by
      intro he
      apply hj (hi ?_)
      rw [hinc, ← he, oppFace_oppFace]
    simpa only [oppFace_oppFace] using (sbkpChart_other_coefficients hc false l _ hm).1
  have hraw (j : Fin 4) : f (j.castLE (by decide)) ≠ 0 := by
    dsimp only [f]
    rw [sbkpPoleInput_raw]
    exact sbkpChart_raw_ne false l i j
  have hpart : slotPartial (faceLift (S.upper i)) (![4,5,6] k) f ≠ 0 ∧
      slotPartial (faceLift (S.upper i)) (![4,5,6] k) (update f 7 1) =
        slotPartial (faceLift (S.upper i)) (![4,5,6] k) f := by
    have hQ := hc.2 i
    cases hci : (c i).2 with
    | sbkp => exact (hnS hci).elim
    | binom => exact (hnB hci).elim
    | lin =>
        rw [hci] at hQ
        obtain ⟨s,p',q',r,d,hs,hp,hq,hr',hQ⟩ := hQ.binomPurity_lin_parameters
        rw [hQ, sbkp_faceLift_lin]
        constructor
        · fin_cases k <;> simp [class_lin_partial, hs,hp,hq,hr']
        · fin_cases k <;> simp [class_lin_partial]
    | miwa =>
        rw [hci] at hQ
        obtain ⟨a,b,ha,hb,hQ⟩ := hQ.binomPurity_miwa_parameters
        rw [hQ, sbkp_faceLift_miwa]
        constructor
        · rw [class_miwa_partial]
          fin_cases k
          · exact mul_ne_zero ((map_ne_zero _).mpr hb) (hraw 3)
          · exact mul_ne_zero (neg_ne_zero.mpr ((map_ne_zero _).mpr hb)) (hraw 2)
          · exact mul_ne_zero ((map_ne_zero _).mpr hb) (hraw 1)
        · fin_cases k <;> simp [class_miwa_partial, update]
    | edge =>
        rw [hci] at hQ
        obtain ⟨μ,a,b,d,hμ,ha,hb,hQ⟩ := hQ.binomPurity_edge_parameters
        rw [hQ, sbkp_faceLift_scale, sbkp_faceLift_edge]
        simp only [slotPartial_scale]
        constructor
        · apply mul_ne_zero ((map_ne_zero _).mpr hμ)
          rw [class_edge_partial]
          fin_cases k
          · have hcoord : lowerIndex (upperLow i 2) (![5,5,6,6] i) = sbkpRawIndex i 3 := by
              fin_cases i <;> rfl
            exact mul_ne_zero (neg_ne_zero.mpr ((map_ne_zero _).mpr hb))
              (sbkpChart_edge_factor hc l i 0 2 (by decide) hinc 3
                (![5,5,6,6] i) (by fin_cases i <;> decide) hcoord a b d hb)
          · have hx : AlgebraicIndependent K (fun j : Fin 4 ↦ f (j.castLE (by decide))) := by
              convert sbkpChart_any_raw_independent (K := K) false l i using 1
              ext j
              exact sbkpPoleInput_raw S q i 1 j
            exact mul_ne_zero ((map_ne_zero _).mpr ha)
              (sbkp_independent_affine_ne_zero hx 0 2 (by decide) a b d ha)
          · have hcoord : lowerIndex (upperLow i 0) (![4,4,5,5] i) = sbkpRawIndex i 1 := by
              fin_cases i <;> rfl
            exact mul_ne_zero (neg_ne_zero.mpr ((map_ne_zero _).mpr hb))
              (sbkpChart_edge_factor hc l i 2 0 (by decide) hinc 1
                (![4,4,5,5] i) (by fin_cases i <;> decide) hcoord a b d hb)
        · fin_cases k <;> simp [class_edge_partial, update]
  exact sbkp_upper_pole hc.multiAffine q i k ho.1 ho.2 hr hpart.1 hpart.2

theorem sbkp_aeval_upper_binom {L : Type*} [Field L] [Algebra K L]
    (S : Face8System K) (q : Fin 11 → L) (i : Fin 4) (t : Fin 35) (κ μ : K)
    (hQ : S.upper i = fun f ↦ μ * evalP (binomialPoly t κ) f) :
    aeval q (upperAS S i) = algebraMap K L μ *
      ((∏ j ∈ (support t).erase 7, sbkpUN S q i j) * ∏ j ∈ (support t)ᶜ, sbkpUD S q i j) ∧
    aeval q (upperBS S i) = -(algebraMap K L μ * algebraMap K L κ) *
      ((∏ j ∈ (support t)ᶜ, sbkpUN S q i j) * ∏ j ∈ (support t).erase 7, sbkpUD S q i j) := by
  rw [(sbkp_aeval_upper_pairs S q i).1, (sbkp_aeval_upper_pairs S q i).2, hQ]
  constructor
  · exact homog_binom_output_slope t κ μ _ _
  · have hn : update (sbkpUN S q i) 7 0 = sbkpUN S q i := by
      apply update_eq_self_iff.mpr
      rw [sbkpUN_shape]
      rfl
    have hd : update (sbkpUD S q i) 7 1 = sbkpUD S q i := by
      apply update_eq_self_iff.mpr
      rw [sbkpUD_shape]
      rfl
    have hh := homog_binom_output_const t κ μ (sbkpUN S q i) (sbkpUD S q i)
    rw [hn, hd] at hh
    exact hh

theorem sbkpChart_binom_pole [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (l i : Fin 4) (k : Fin 3) (hl : (c l).1 = .sbkp)
    (hinc : upperLow i k = oppFace l) (hbi : (c i).2 = .binom) :
    ∃ zero, aeval (sbkpChart (K := K) zero l 0) (upperAS S i) = 0 ∧
      aeval (sbkpChart (K := K) zero l 0) (upperBS S i) ≠ 0 := by
  have hQ := hc.2 i
  rw [hbi] at hQ
  obtain ⟨t,κ,μ,_,hκ,hμ,hQ⟩ := hQ.binomPurity_parameters
  let s : Fin 8 := ![4,5,6] k
  have hs7 : s ≠ 7 := by fin_cases k <;> decide
  have he7 (j : Fin 8) (hj : j ∈ (support t).erase 7) : j ≠ 7 := (mem_erase.mp hj).1
  have hc7 (j : Fin 8) (hj : j ∈ (support t)ᶜ) : j ≠ 7 := by
    intro he
    subst j
    exact (mem_compl.mp hj) (support_complement t).2.1
  have hm : -(algebraMap K (GenericField K) μ * algebraMap K (GenericField K) κ) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero ((map_ne_zero _).mpr hμ) ((map_ne_zero _).mpr hκ))
  by_cases hmem : s ∈ support t
  · refine ⟨true, ?_⟩
    have hp := sbkpChart_upper_pairs hc true l i k hl hinc
    have hf := sbkp_aeval_upper_binom S (sbkpChart (K := K) true l 0) i t κ μ hQ
    rw [hf.1, hf.2]
    constructor
    · rw [prod_eq_zero (mem_erase.mpr ⟨hs7,hmem⟩) hp.2.1, zero_mul, mul_zero]
    · apply mul_ne_zero hm
      apply mul_ne_zero
      · apply prod_ne_zero_iff.mpr
        intro j hj
        exact (hp.1 j (hc7 j hj) (by intro he; subst j; exact (mem_compl.mp hj) hmem)).1
      · apply prod_ne_zero_iff.mpr
        intro j hj
        by_cases hjs : j = s
        · subst j; exact hp.2.2
        · exact (hp.1 j (he7 j hj) hjs).2
  · refine ⟨false, ?_⟩
    have hp := sbkpChart_upper_pairs hc false l i k hl hinc
    have hf := sbkp_aeval_upper_binom S (sbkpChart (K := K) false l 0) i t κ μ hQ
    rw [hf.1, hf.2]
    constructor
    · rw [prod_eq_zero (mem_compl.mpr hmem) hp.2.1, mul_zero, mul_zero]
    · apply mul_ne_zero hm
      apply mul_ne_zero
      · apply prod_ne_zero_iff.mpr
        intro j hj
        by_cases hjs : j = s
        · subst j; exact hp.2.2
        · exact (hp.1 j (hc7 j hj) hjs).1
      · apply prod_ne_zero_iff.mpr
        intro j hj
        exact (hp.1 j (he7 j hj) (by intro he; subst j; exact hmem (mem_of_mem_erase hj))).2

/-- A Schwarzian lower face forces every incident upper face to be Schwarzian. -/
theorem sbkp_lower_forces_upper [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) {l i : Fin 4} (hil : i ≠ l)
    (hl : (c l).1 = .sbkp) : (c i).2 = .sbkp := by
  by_contra hnS
  have hinc : ∀ i l : Fin 4, i ≠ l → ∃ k, upperLow i k = oppFace l := by decide
  obtain ⟨k,hk⟩ := hinc i l hil
  have ht : ∃ zero, aeval (sbkpChart (K := K) zero l 0) (upperAS S i) = 0 ∧
      aeval (sbkpChart (K := K) zero l 0) (upperBS S i) ≠ 0 := by
    by_cases hnB : (c i).2 = .binom
    · exact sbkpChart_binom_pole hc l i k hl hk hnB
    · exact ⟨false,sbkpChart_nonbinom_pole hc l i k hl hk hnS hnB⟩
  obtain ⟨zero,hA,hB⟩ := ht
  have he := congrArg (aeval (sbkpChart (K := K) zero l 0))
    (crossPolyS_eq_zero hc.multiAffine h i l)
  simp only [crossPolyS, map_sub, map_mul, map_zero, hA, mul_zero, sub_zero] at he
  exact mul_ne_zero hB (sbkpChart_opposite_upperAS hc zero l) he

/-- One Schwarzian facet forces all eight facets into the Schwarzian class. -/
theorem sbkp_pure [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∃ n, (c n).1 = .sbkp ∨ (c n).2 = .sbkp) :
    ∀ n, c n = (.sbkp, .sbkp) := by
  have hu {l i : Fin 4} (hi : i ≠ l) (hl : (c l).1 = .sbkp) :
      (c i).2 = .sbkp := sbkp_lower_forces_upper hc h hi hl
  have hd {l i : Fin 4} (hi : i ≠ l) (hl : (c l).2 = .sbkp) :
      (c i).1 = .sbkp :=
    sbkp_lower_forces_upper (hasClasses_tau hc) (genericAgreeS_tau hc h) hi hl
  have spread (l : Fin 4) (hl : (c l).1 = .sbkp) : ∀ n, c n = (.sbkp,.sbkp) := by
    have hex : ∀ l : Fin 4, ∃ i j : Fin 4, i ≠ l ∧ j ≠ l ∧ j ≠ i := by decide
    obtain ⟨i,j,hi,hj,hji⟩ := hex l
    have hul : (c l).2 = .sbkp := hu hj.symm (hd hji (hu hi hl))
    have hall (n : Fin 4) : (c n).2 = .sbkp := by
      by_cases hn : n = l
      · simpa only [hn] using hul
      · exact hu hn hl
    intro n
    obtain ⟨m,hm⟩ : ∃ m : Fin 4, m ≠ n := exists_ne n
    exact Prod.ext (hd hm.symm (hall m)) (hall n)
  obtain ⟨l,hl|hl⟩ := hS
  · exact spread l hl
  · obtain ⟨i,hi⟩ : ∃ i : Fin 4, i ≠ l := exists_ne l
    exact spread i (hd hi hl)

end
end IntegrableSystems.CubeType.O2Face
