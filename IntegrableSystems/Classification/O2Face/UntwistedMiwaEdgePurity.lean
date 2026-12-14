module

public import IntegrableSystems.Classification.O2Face.AntipodalDuality
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# Miwa and edge purity

The involution `sigma` pairs the two normals with the same middle direction.
Reversal exchanges the two homogeneous edge parameters.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param Untwisted

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K]

/-- Pair normals with the same middle direction. -/
def sigma : Fin 4 → Fin 4 := ![1, 0, 3, 2]

@[simp] theorem sigma_sigma (i : Fin 4) : sigma (sigma i) = i := by
  fin_cases i <;> rfl

/-- Reversal exchanges the two homogeneous edge parameters. -/
theorem edge_reverse (a b d : K) (f : Fin 8 → K) :
    evalP (u0EdgeQuad a b d) (revF f) = evalP (u0EdgeQuad b a d) f := by
  simp only [class_edge_eval, revF, reverse_slots, Matrix.cons_val]
  ring

/-- Extract parameters through the explicit scalar closure. -/
private theorem ClassForm.lin_parameters {Q : (Fin 8 → K) → K} (h : ClassForm .lin Q) :
    ∃ s p q r d, s ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      Q = evalP (u0AffPoly s p q r d) := by
  generalize he : FaceClass.lin = c at h
  induction h with
  | lin s p q r d hs hp hq hr => exact ⟨s,p,q,r,d,hs,hp,hq,hr,rfl⟩
  | scale h μ hμ ih =>
      obtain ⟨s,p,q,r,d,hs,hp,hq,hr,rfl⟩ := ih he
      refine ⟨μ*s,p,q,r,μ*d,mul_ne_zero hμ hs,hp,hq,hr,?_⟩
      funext f
      simp only [class_lin_eval]
      ring
  | _ => cases he

private theorem ClassForm.miwa_parameters {Q : (Fin 8 → K) → K} (h : ClassForm .miwa Q) :
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ Q = IntegrableSystems.CubeType.miwa a b (-b) b := by
  generalize he : FaceClass.miwa = c at h
  induction h with
  | miwa a b ha hb => exact ⟨a,b,ha,hb,rfl⟩
  | scale h μ hμ ih =>
      obtain ⟨a,b,ha,hb,rfl⟩ := ih he
      refine ⟨μ*a,μ*b,mul_ne_zero hμ ha,mul_ne_zero hμ hb,?_⟩
      funext f
      simp only [class_miwa_eval]
      ring
  | _ => cases he

private theorem ClassForm.edge_parameters {Q : (Fin 8 → K) → K} (h : ClassForm .edge Q) :
    ∃ μ a b d, μ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      Q = fun f ↦ μ * evalP (u0EdgeQuad a b d) f := by
  generalize he : FaceClass.edge = c at h
  induction h with
  | edge a b d ha hb => exact ⟨1,a,b,d,one_ne_zero,ha,hb,by funext f; exact (one_mul _).symm⟩
  | scale h μ hμ ih =>
      obtain ⟨ν,a,b,d,hν,ha,hb,rfl⟩ := ih he
      exact ⟨μ*ν,a,b,d,mul_ne_zero hμ hν,ha,hb,by simp [mul_assoc]⟩
  | _ => cases he

/-- Scalar equivalence between normalized edge quadrics determines every parameter. -/
theorem normalized_edge_scalar_unique {μ b d b' d' : K}
    (he : (fun f ↦ μ * evalP (u0EdgeQuad 1 b d) f) =
      evalP (u0EdgeQuad 1 b' d')) : μ = 1 ∧ b = b' ∧ d = d' := by
  have hμ := congrArg (fun Q ↦ slotPartial (slotPartial Q 0) 5 (0 : Fin 8 → K)) he
  have hb := congrArg (fun Q ↦ slotPartial (slotPartial Q 0) 7 (0 : Fin 8 → K)) he
  have hd := congrArg (fun Q ↦ slotPartial Q 0 (0 : Fin 8 → K)) he
  simp [slotPartial, update] at hμ hb hd
  ring_nf at hμ hb hd
  refine ⟨hμ, ?_, ?_⟩
  · simpa [hμ] using hb
  · simpa [hμ] using hd

/-- Normalization removes scalar ambiguity and distinguishes `E` from `X`. -/
theorem Untwisted.NormalForm.edge_scalar_unique
    {l l' : FaceLabel} {Q Q' : (Fin 8 → K) → K}
    (hQ : NormalForm l Q) (hQ' : NormalForm l' Q')
    (hl : l.cls = .edge) (hl' : l'.cls = .edge)
    {μ : K} (he : (fun f ↦ μ * Q f) = Q') : Q = Q' ∧ l = l' := by
  cases hQ <;> simp only [FaceLabel.cls] at hl
  all_goals cases hl
  all_goals cases hQ' <;> simp only [FaceLabel.cls] at hl'
  all_goals cases hl'
  all_goals obtain ⟨hμ, hb, hd⟩ := normalized_edge_scalar_unique he
  all_goals subst μ
  all_goals simp only [one_mul] at he
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨he, rfl⟩ | exact (zero_ne_one hd).elim | exact (one_ne_zero hd).elim

private theorem faceLift_evalP [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (f : Fin 8 → A) :
    faceLift (evalP P) f = aeval f P := by
  have hp : faceLift (evalP P) (X (R := K)) = P := by
    apply MvPolynomial.funext
    intro z
    change aeval z _ = _
    simp only [faceLift_map, aeval_X, faceLift_self (multiAffine_evalP hP), evalP]
  have he := congrArg (aeval f) hp
  simpa only [faceLift_map, aeval_X] using he

private abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 11) K

/-- Coefficient extraction at the origin, valid in every characteristic. -/
private def linearCoeff (v : Fin 11) (P : Poly K) : K := MvPolynomial.eval 0 (pderiv v P)

private def mixedCoeff (v w : Fin 11) (P : Poly K) : K :=
  MvPolynomial.eval 0 (pderiv v (pderiv w P))

/-- Local polynomial coordinates of a lower facet. -/
private def lowerX (ℓ : Fin 4) : Fin 8 → Poly K := inputFace (X ∘ lowerIndex ℓ)

private theorem lowerBS_formula [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) : lowerBS S ℓ = faceLift (S.lower ℓ) (lowerX ℓ) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerBS hS]
  change _ = aeval z (faceLift (S.lower ℓ) (lowerX ℓ))
  simp only [faceLift_map]
  have hx : (fun j ↦ aeval z (lowerX (K := K) ℓ j)) = (initialOfCoords z).lowerFace ℓ := by
    rw [lowerFace_coords]
    simp only [lowerX, aeval_inputFace, Function.comp_def, aeval_X]
  rw [hx, faceLift_self (hS.1 ℓ), lowerFace_coords]
  exact congrArg (S.lower ℓ) (update_eq_self 7 (inputFace (z ∘ lowerIndex ℓ)))


private def rawIndex : Fin 4 → Fin 4 → Fin 11 :=
  ![![1,5,6,7], ![2,5,8,9], ![3,6,8,10], ![4,7,9,10]]

private theorem upperFace_raw (S : Face8System K) (z : Fin 11 → K)
    (i : Fin 4) (j : Fin 4) :
    (initialOfCoords z).upperFaceS S i (j.castLE (by decide : 4 ≤ 8)) = z (rawIndex i j) := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] private theorem inputFace_0 {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f 0 = f 0 := inputFace_castSucc f 0

@[simp] private theorem inputFace_1 {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f 1 = f 1 := inputFace_castSucc f 1

@[simp] private theorem inputFace_2 {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f 2 = f 2 := inputFace_castSucc f 2

@[simp] private theorem inputFace_3 {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f 3 = f 3 := inputFace_castSucc f 3

@[simp] private theorem inputFace_4 {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f 4 = f 4 := inputFace_castSucc f 4

@[simp] private theorem inputFace_5 {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f 5 = f 5 := inputFace_castSucc f 5

@[simp] private theorem inputFace_6 {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f 6 = f 6 := inputFace_castSucc f 6

private theorem lowerIndex_zero (ℓ : Fin 4) : lowerIndex ℓ 0 = 0 := by
  fin_cases ℓ <;> rfl

private theorem lowerAS_lin [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {s p q r d : K}
    (hQ : S.lower ℓ = evalP (u0AffPoly s p q r d)) :
    lowerAS S ℓ = C (s*p*q*r) := by
  apply MvPolynomial.funext
  intro z
  simp only [eval_lowerAS hS, hQ, class_lin_slope, eval_C]

private theorem lowerAS_miwa [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {a b : K} (hQ : S.lower ℓ = miwa a b (-b) b) :
    lowerAS S ℓ = C a * X 0 := by
  apply MvPolynomial.funext
  intro z
  simp only [eval_lowerAS hS, hQ, class_miwa_slope, map_mul, eval_C, eval_X]
  rw [lowerFace_coords]
  simp only [inputFace_0, Function.comp_apply, lowerIndex_zero]

private theorem lowerAS_edge [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {μ a b d : K}
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    lowerAS S ℓ = C (μ*b) * (C a * X 0 + C b * X (lowerIndex ℓ 2) + C d) := by
  apply MvPolynomial.funext
  intro z
  simp only [eval_lowerAS hS, hQ, slope_scale, class_edge_slope, map_mul, map_add, eval_C, eval_X]
  rw [lowerFace_coords]
  simp only [inputFace_0, inputFace_2, Function.comp_apply, lowerIndex_zero]
  ring

private theorem lowerBS_edge [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {μ a b d : K}
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    lowerBS S ℓ = C μ *
      ((C a * lowerX ℓ 0 + C b * lowerX ℓ 2 + C d) * (C a * lowerX ℓ 5 + C d) -
        (C a * lowerX ℓ 1 + C b * lowerX ℓ 4 + C d) *
          (C a * lowerX ℓ 3 + C b * lowerX ℓ 6 + C d)) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerBS hS, hQ]
  simp only [class_edge_eval, update_of_ne (by decide : (0 : Fin 8) ≠ 7),
    update_of_ne (by decide : (1 : Fin 8) ≠ 7), update_of_ne (by decide : (2 : Fin 8) ≠ 7),
    update_of_ne (by decide : (3 : Fin 8) ≠ 7), update_of_ne (by decide : (4 : Fin 8) ≠ 7),
    update_of_ne (by decide : (5 : Fin 8) ≠ 7), update_of_ne (by decide : (6 : Fin 8) ≠ 7),
    update_self, mul_zero, zero_add, map_mul, map_add, map_sub, eval_C]
  rw [lowerFace_coords]
  simp only [lowerX, inputFace_0, inputFace_1, inputFace_2, inputFace_3, inputFace_4, inputFace_5, inputFace_6, Function.comp_apply, eval_X]

private theorem lowerProd_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) : (∏ ℓ, lowerAS S ℓ) ≠ 0 :=
  left_ne_zero_of_mul (regPolyS_ne_zero_of_hasClasses hc)

private theorem upperAS_from_rawSlope [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (P : Poly K)
    (hP : ∀ z, slope (S.upper i) ((initialOfCoords z).upperFaceS S i) = MvPolynomial.eval z P) :
    upperAS S i = (∏ k, lowerAS S (upperLow i k)) * P := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero_on_nonzero_locus (lowerProd_ne_zero hc)
  intro z hz
  have hreg (ℓ : Fin 4) : slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := by
    have hh := (prod_ne_zero_iff.mp (show (∏ ℓ, MvPolynomial.eval z (lowerAS S ℓ)) ≠ 0 from
      by simpa only [map_prod] using hz)) ℓ (mem_univ ℓ)
    rwa [eval_lowerAS hc.multiAffine] at hh
  simp only [map_sub, eval_upperAS hc.multiAffine z i (fun k ↦ hreg _),
    map_mul, map_prod, eval_lowerAS hc.multiAffine, hP, sub_self]

private def rawLin (s p q r : K) : Poly K := C (s*p*q*r)
private def rawMiwa (i : Fin 4) (a : K) : Poly K := C a * X (rawIndex i 0)
private def rawEdge (i : Fin 4) (μ a b d : K) : Poly K :=
  C (μ*b) * (C a * X (rawIndex i 0) + C b * X (rawIndex i 2) + C d)

private theorem upperAS_lin [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) {s p q r d : K}
    (hQ : S.upper i = evalP (u0AffPoly s p q r d)) :
    upperAS S i = (∏ k, lowerAS S (upperLow i k)) * rawLin s p q r := by
  apply upperAS_from_rawSlope hc
  intro z
  simp only [hQ, class_lin_slope, rawLin, eval_C]

private theorem upperAS_miwa [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) {a b : K} (hQ : S.upper i = miwa a b (-b) b) :
    upperAS S i = (∏ k, lowerAS S (upperLow i k)) * rawMiwa i a := by
  apply upperAS_from_rawSlope hc
  intro z
  simp only [hQ, class_miwa_slope, rawMiwa, map_mul, eval_C, eval_X]
  rw [show (0 : Fin 8) = (0 : Fin 4).castLE (by decide) from rfl, upperFace_raw]

private theorem upperAS_edge [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) {μ a b d : K}
    (hQ : S.upper i = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    upperAS S i = (∏ k, lowerAS S (upperLow i k)) * rawEdge i μ a b d := by
  apply upperAS_from_rawSlope hc
  intro z
  simp only [hQ, slope_scale, class_edge_slope, rawEdge, map_mul, map_add, eval_C, eval_X]
  rw [show (0 : Fin 8) = (0 : Fin 4).castLE (by decide) from rfl, upperFace_raw,
    show (2 : Fin 8) = (2 : Fin 4).castLE (by decide) from rfl, upperFace_raw]
  ring

private def substPoly (v : Fin 11) (g : Poly K) : Poly K →+* Poly K :=
  eval₂Hom C (update X v g)

private theorem eval_substPoly (v : Fin 11) (g P : Poly K) (z : Fin 11 → K) :
    MvPolynomial.eval z (substPoly v g P) =
      MvPolynomial.eval (update z v (MvPolynomial.eval z g)) P := by
  have he : (MvPolynomial.eval z).comp (substPoly v g) =
      MvPolynomial.eval (update z v (MvPolynomial.eval z g)) := by
    ext j
    · simp [substPoly]
    · by_cases hj : j = v <;> simp [substPoly, hj, update_of_ne]
  exact RingHom.congr_fun he P

private theorem lowerAS_subst_of_ne [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (v : Fin 11) (g : Poly K) (ℓ : Fin 4)
    (h0 : (0 : Fin 11) ≠ v) (hmid : lowerIndex ℓ 2 ≠ v) :
    substPoly v g (lowerAS S ℓ) = lowerAS S ℓ := by
  have hw := hW (oppFace ℓ)
  simp only [mem_insert, mem_singleton] at hw
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace ℓ)
  rcases hw with hw | hw | hw
  · rw [hw] at hQ
    obtain ⟨s,p,q,r,d,_,_,_,_,he⟩ := hQ.lin_parameters
    rw [lowerAS_lin hc.multiAffine ℓ he]
    simp [substPoly]
  · rw [hw] at hQ
    obtain ⟨a,b,_,_,he⟩ := hQ.miwa_parameters
    rw [lowerAS_miwa hc.multiAffine ℓ he]
    simp [substPoly, update_of_ne h0]
  · rw [hw] at hQ
    obtain ⟨μ,a,b,d,_,_,_,he⟩ := hQ.edge_parameters
    rw [lowerAS_edge hc.multiAffine ℓ he]
    simp [substPoly, update_of_ne h0, update_of_ne hmid]

private theorem lowerAS_subst_pair [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (v : Fin 11) (hv : 5 ≤ v.val) (g : Poly K) (ℓ : Fin 4) :
    substPoly v g (lowerAS S ℓ) = lowerAS S ℓ := by
  apply lowerAS_subst_of_ne hc hW v g ℓ (by intro he; have hh := congrArg Fin.val he; simp at hh; omega)
  fin_cases ℓ <;> simp only [lowerIndex] <;> intro he <;>
    have hh := congrArg Fin.val he <;> simp at hh <;> omega

private theorem upperAS_subst [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4)
    (hW : (c i).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (v : Fin 11) (g : Poly K)
    (hA : ∀ ℓ, substPoly v g (lowerAS S ℓ) = lowerAS S ℓ)
    (h0 : rawIndex i 0 ≠ v) (h2 : rawIndex i 2 ≠ v) :
    substPoly v g (upperAS S i) = upperAS S i := by
  have hQ := hc.2 i
  simp only [mem_insert, mem_singleton] at hW
  rcases hW with hw | hw | hw
  · rw [hw] at hQ
    obtain ⟨s,p,q,r,d,_,_,_,_,he⟩ := hQ.lin_parameters
    rw [upperAS_lin hc i he]
    simp only [map_mul, map_prod, hA]
    simp [substPoly, rawLin]
  · rw [hw] at hQ
    obtain ⟨a,b,_,_,he⟩ := hQ.miwa_parameters
    rw [upperAS_miwa hc i he]
    simp only [map_mul, map_prod, hA]
    simp [substPoly, rawMiwa, update_of_ne h0]
  · rw [hw] at hQ
    obtain ⟨μ,a,b,d,_,_,_,he⟩ := hQ.edge_parameters
    rw [upperAS_edge hc i he]
    simp only [map_mul, map_prod, hA]
    simp [substPoly, rawEdge, update_of_ne h0, update_of_ne h2]

private theorem upperBS_zero_of_raw_pole [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (φ : Poly K →+* Poly K)
    (i j : Fin 4) (hi : φ (upperAS S i) = 0) (hj : φ (upperAS S j) ≠ 0) :
    φ (upperBS S i) = 0 := by
  have he := congrArg φ (crossPolyS_eq_zero hc.multiAffine h i j)
  simp only [crossPolyS, map_sub, map_mul, hi, mul_zero, sub_zero, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hj

private def edgeGraph (l : Fin 4) (a b d : K) : Poly K :=
  -(C b⁻¹ * (C a * X (rawIndex l 0) + C d))

private theorem edgeGraph_mul (l : Fin 4) (a b d : K) (hb : b ≠ 0) :
    C b * edgeGraph l a b d = -(C a * X (rawIndex l 0) + C d) := by
  simp only [edgeGraph, mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb,
    map_one, one_mul]

private theorem edge_raw_pole [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (l : Fin 4) {μ a b d : K}
    (hl : S.upper l = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) (hb : b ≠ 0) :
    substPoly (rawIndex l 2) (edgeGraph l a b d) (upperBS S l) = 0 := by
  let v := rawIndex l 2
  let g := edgeGraph l a b d
  have hv : 5 ≤ v.val := by fin_cases l <;> decide
  have h0 : rawIndex l 0 ≠ v := by fin_cases l <;> decide
  have hA (ℓ : Fin 4) := lowerAS_subst_pair hc (fun n ↦ (hW n).1) v hv g ℓ
  have hj : substPoly v g (upperAS S (sigma l)) = upperAS S (sigma l) := by
    apply upperAS_subst hc (sigma l) (hW _).2 v g hA
    · fin_cases l <;> decide
    · fin_cases l <;> decide
  have hjn : substPoly v g (upperAS S (sigma l)) ≠ 0 := by
    rw [hj]
    exact (prod_ne_zero_iff.mp (right_ne_zero_of_mul (regPolyS_ne_zero_of_hasClasses hc)))
      (sigma l) (mem_univ _)
  apply upperBS_zero_of_raw_pole hc h (substPoly v g) l (sigma l) ?_ hjn
  rw [upperAS_edge hc l hl, map_mul]
  suffices substPoly v g (rawEdge l μ a b d) = 0 by rw [this, mul_zero]
  simp only [rawEdge, substPoly, map_mul, map_add, eval₂Hom_C, eval₂Hom_X',
    update_of_ne h0]
  simp only [v, update_self]
  rw [show C b * g = -(C a * X (rawIndex l 0) + C d) from edgeGraph_mul l a b d hb]
  ring

private def edgeFactor (S : Face8System K) (i : Fin 4) (k : Fin 3) (a b d : K) : Poly K :=
  lowerAS S (upperLow i k) * (C a * X (rawIndex i k.succ) + C d) -
    C b * lowerBS S (upperLow i k)

private theorem upperFace_solved (S : Face8System K) (z : Fin 11 → K)
    (i : Fin 4) (k : Fin 3) :
    (initialOfCoords z).upperFaceS S i (![4,5,6] k) =
      solve (S.lower (upperLow i k)) ((initialOfCoords z).lowerFace (upperLow i k)) := by
  fin_cases i <;> fin_cases k <;> rfl

private theorem eval_edgeFactor {S : Face8System K} (hS : S.MultiAffine)
    (z : Fin 11 → K) (i : Fin 4) (k : Fin 3) (a b d : K)
    (hA : MvPolynomial.eval z (lowerAS S (upperLow i k)) ≠ 0) :
    MvPolynomial.eval z (edgeFactor S i k a b d) =
      MvPolynomial.eval z (lowerAS S (upperLow i k)) *
        (a * z (rawIndex i k.succ) + b *
          (initialOfCoords z).upperFaceS S i (![4,5,6] k) + d) := by
  rw [upperFace_solved]
  simp only [edgeFactor, map_sub, map_mul, map_add, eval_C, eval_X]
  rw [solve_eq_neg_faceConst_div]
  rw [eval_lowerAS hS] at hA ⊢
  rw [eval_lowerBS hS]
  dsimp only [faceConst]
  field_simp
  ring

private theorem edge_raw_factors [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (l : Fin 4) {μ a b d : K}
    (hl : S.upper l = fun f ↦ μ * evalP (u0EdgeQuad a b d) f)
    (hμ : μ ≠ 0) (hb : b ≠ 0) :
    substPoly (rawIndex l 2) (edgeGraph l a b d) (edgeFactor S l 0 a b d) = 0 ∨
    substPoly (rawIndex l 2) (edgeGraph l a b d) (edgeFactor S l 2 a b d) = 0 := by
  let v := rawIndex l 2
  let g := edgeGraph l a b d
  let φ := substPoly v g
  have hv : 5 ≤ v.val := by fin_cases l <;> decide
  have hA (ℓ : Fin 4) := lowerAS_subst_pair hc (fun n ↦ (hW n).1) v hv g ℓ
  have hB : φ (upperBS S l) = 0 := edge_raw_pole hc h hW l hl hb
  apply mul_eq_zero.mp
  apply eq_zero_of_eval_eq_zero_on_nonzero_locus (lowerProd_ne_zero hc)
  intro z hz
  let z' := update z v (MvPolynomial.eval z g)
  have hreg (ℓ : Fin 4) : MvPolynomial.eval z' (lowerAS S ℓ) ≠ 0 := by
    rw [← eval_substPoly v g, hA]
    exact (prod_ne_zero_iff.mp (show (∏ ℓ, MvPolynomial.eval z (lowerAS S ℓ)) ≠ 0 from
      by simpa only [map_prod] using hz)) ℓ (mem_univ _)
  have hreg' (ℓ : Fin 4) : slope (S.lower ℓ) ((initialOfCoords z').lowerFace ℓ) ≠ 0 := by
    simpa only [eval_lowerAS hc.multiAffine] using hreg ℓ
  have hconst : S.upper l (update ((initialOfCoords z').upperFaceS S l) 7 0) = 0 := by
    have hh : MvPolynomial.eval z' (upperBS S l) = 0 := by
      rw [← eval_substPoly v g]
      exact congrArg (MvPolynomial.eval z) hB |>.trans (map_zero _)
    rw [eval_upperBS hc.multiAffine z' l (fun k ↦ hreg' _)] at hh
    exact (mul_eq_zero.mp hh).resolve_left (prod_ne_zero_iff.mpr fun k _ ↦ hreg' _)
  have hraw : a * z' (rawIndex l 0) + b * z' (rawIndex l 2) + d = 0 := by
    have hh := congrArg (MvPolynomial.eval z) (edgeGraph_mul l a b d hb)
    have hn : rawIndex l 0 ≠ v := by fin_cases l <;> decide
    simp only [map_mul, eval_C, map_neg, map_add, eval_X] at hh
    simp only [z', v, update_self, update_of_ne hn]
    linear_combination hh
  have hprod :
      (a * z' (rawIndex l 1) + b * (initialOfCoords z').upperFaceS S l 4 + d) *
        (a * z' (rawIndex l 3) + b * (initialOfCoords z').upperFaceS S l 6 + d) = 0 := by
    rw [hl] at hconst
    simp only [class_edge_eval, update_of_ne (by decide : (0 : Fin 8) ≠ 7),
      update_of_ne (by decide : (1 : Fin 8) ≠ 7), update_of_ne (by decide : (2 : Fin 8) ≠ 7),
      update_of_ne (by decide : (3 : Fin 8) ≠ 7), update_of_ne (by decide : (4 : Fin 8) ≠ 7),
      update_of_ne (by decide : (5 : Fin 8) ≠ 7), update_of_ne (by decide : (6 : Fin 8) ≠ 7),
      update_self, mul_zero, zero_add] at hconst
    have hr0 : (initialOfCoords z').upperFaceS S l 0 = z' (rawIndex l 0) := upperFace_raw S z' l 0
    have hr1 : (initialOfCoords z').upperFaceS S l 1 = z' (rawIndex l 1) := upperFace_raw S z' l 1
    have hr2 : (initialOfCoords z').upperFaceS S l 2 = z' (rawIndex l 2) := upperFace_raw S z' l 2
    have hr3 : (initialOfCoords z').upperFaceS S l 3 = z' (rawIndex l 3) := upperFace_raw S z' l 3
    rw [hr0, hr1, hr2, hr3, hraw, zero_mul, zero_sub, mul_neg, neg_eq_zero] at hconst
    exact (mul_eq_zero.mp hconst).resolve_left hμ
  simp only [map_mul, eval_substPoly]
  rw [eval_edgeFactor hc.multiAffine z' l 0 a b d (hreg _),
    eval_edgeFactor hc.multiAffine z' l 2 a b d (hreg _)]
  change _ * (a * z' (rawIndex l 1) + b * (initialOfCoords z').upperFaceS S l 4 + d) *
    (_ * (a * z' (rawIndex l 3) + b * (initialOfCoords z').upperFaceS S l 6 + d)) = 0
  linear_combination (MvPolynomial.eval z' (lowerAS S (upperLow l 0)) *
    MvPolynomial.eval z' (lowerAS S (upperLow l 2))) * hprod

private theorem lowerBS_lin [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {s p q r d : K}
    (hQ : S.lower ℓ = evalP (u0AffPoly s p q r d)) :
    lowerBS S ℓ = C s * (lowerX ℓ 0 + C p * lowerX ℓ 1 + C q * lowerX ℓ 2 +
      C r * lowerX ℓ 3 + C (p*q) * lowerX ℓ 4 + C (p*r) * lowerX ℓ 5 +
      C (q*r) * lowerX ℓ 6) + C d := by
  rw [lowerBS_formula hS, hQ, faceLift_evalP (polyMA_u0AffPoly s p q r d)]
  simp [u0AffPoly, lowerX]

set_option maxHeartbeats 1000000 in
private theorem edgeFactor_lin_coeff [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (l : Fin 4) (k : Fin 3) (hk : k = 0 ∨ k = 2) (a b d : K)
    {s p q r e : K} (hQ : S.lower (upperLow l k) = evalP (u0AffPoly s p q r e)) :
    linearCoeff 0 (substPoly (rawIndex l 2) (edgeGraph l a b d) (edgeFactor S l k a b d)) =
      -(b*s) := by
  rw [edgeFactor, lowerAS_lin hS _ hQ, lowerBS_lin hS _ hQ]
  rcases hk with rfl | rfl <;> fin_cases l <;>
    simp [linearCoeff, substPoly, edgeGraph, lowerX, lowerIndex, rawIndex, upperLow]

set_option maxHeartbeats 1000000 in
private theorem edgeFactor_edge_mixed [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (l : Fin 4) (k : Fin 3) (hk : k = 0 ∨ k = 2) (a b d : K)
    {ν a' b' d' : K}
    (hQ : S.lower (upperLow l k) = fun f ↦ ν * evalP (u0EdgeQuad a' b' d') f) :
    mixedCoeff 0 (rawIndex l k.succ)
      (substPoly (rawIndex l 2) (edgeGraph l a b d) (edgeFactor S l k a b d)) =
      ν*a' * (b'*a - if lowerIndex (upperLow l k) 5 = rawIndex l k.succ then b*a' else 0) := by
  rw [edgeFactor, lowerAS_edge hS _ hQ, lowerBS_edge hS _ hQ]
  rcases hk with rfl | rfl <;> fin_cases l <;>
    simp [mixedCoeff, substPoly, edgeGraph, lowerX, lowerIndex, rawIndex, upperLow] <;> ring

set_option maxHeartbeats 1000000 in
private theorem edgeFactor_edge_linear [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (l : Fin 4) (k : Fin 3) (hk : k = 0 ∨ k = 2) (a b d : K)
    (hslot : lowerIndex (upperLow l k) 5 = rawIndex l k.succ)
    {ν a' b' d' : K}
    (hQ : S.lower (upperLow l k) = fun f ↦ ν * evalP (u0EdgeQuad a' b' d') f) :
    linearCoeff 0 (substPoly (rawIndex l 2) (edgeGraph l a b d) (edgeFactor S l k a b d)) =
      ν*a'*(b'*d-b*d') := by
  rw [edgeFactor, lowerAS_edge hS _ hQ, lowerBS_edge hS _ hQ]
  rcases hk with rfl | rfl <;> fin_cases l <;>
    simp_all [linearCoeff, substPoly, edgeGraph, lowerX, lowerIndex, rawIndex, upperLow] <;> ring

private theorem edgeFactor_forces_partner [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass))
    (l : Fin 4) (k : Fin 3) (hk : k = 0 ∨ k = 2) {a b d : K}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (he : substPoly (rawIndex l 2) (edgeGraph l a b d) (edgeFactor S l k a b d) = 0) :
    ∃ μ' : K, μ' ≠ 0 ∧ S.lower (oppFace (sigma l)) =
      fun f ↦ μ' * evalP (u0EdgeQuad a b d) f := by
  have hQ : ClassForm (c (oppFace (upperLow l k))).1 (S.lower (upperLow l k)) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace (upperLow l k))
  have hw := hW (oppFace (upperLow l k))
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with hw | hw
  · rw [hw] at hQ
    obtain ⟨s,p,q,r,e,hs,_,_,_,hQ⟩ := hQ.lin_parameters
    have hh := congrArg (linearCoeff 0) he
    rw [edgeFactor_lin_coeff hc.multiAffine l k hk a b d hQ] at hh
    have hn : linearCoeff 0 (0 : Poly K) = 0 := by simp [linearCoeff]
    rw [hn, neg_eq_zero] at hh
    exact (mul_ne_zero hb hs hh).elim
  · rw [hw] at hQ
    obtain ⟨ν,a',b',d',hν,ha',hb',hQ⟩ := hQ.edge_parameters
    have hm := congrArg (mixedCoeff 0 (rawIndex l k.succ)) he
    rw [edgeFactor_edge_mixed hc.multiAffine l k hk a b d hQ] at hm
    have hm0 : mixedCoeff (K := K) 0 (rawIndex l k.succ) 0 = 0 := by simp [mixedCoeff]
    rw [hm0] at hm
    have hslot : lowerIndex (upperLow l k) 5 = rawIndex l k.succ := by
      by_contra hn
      rw [ite_eq_right hn, sub_zero] at hm
      exact mul_ne_zero (mul_ne_zero hν ha') (mul_ne_zero hb' ha) hm
    rw [ite_eq_left hslot] at hm
    have hr := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hν ha')
    have hd := congrArg (linearCoeff 0) he
    rw [edgeFactor_edge_linear hc.multiAffine l k hk a b d hslot hQ] at hd
    have hd0 : linearCoeff (K := K) 0 0 = 0 := by simp [linearCoeff]
    rw [hd0] at hd
    have hs := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero hν ha')
    have hea : a' = (b'/b)*a := by
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hb).mpr
      linear_combination -hr
    have hed : d' = (b'/b)*d := by
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hb).mpr
      linear_combination -hs
    have heb : b' = (b'/b)*b := (div_mul_cancel₀ b' hb).symm
    have hind : upperLow l k = oppFace (sigma l) := by
      have index_fact : ∀ (l : Fin 4) (k : Fin 3), (k = 0 ∨ k = 2) →
          lowerIndex (upperLow l k) 5 = rawIndex l k.succ →
          upperLow l k = oppFace (sigma l) := by decide
      exact index_fact l k hk hslot
    refine ⟨ν*(b'/b)^2, mul_ne_zero hν (pow_ne_zero 2 (div_ne_zero hb' hb)), ?_⟩
    rw [← hind, hQ]
    funext f
    have hpar : u0EdgeQuad a' b' d' = u0EdgeQuad ((b'/b)*a) ((b'/b)*b) ((b'/b)*d) := by
      congr 1
    rw [hpar]
    simp only [class_edge_eval]
    ring

/-- An upper edge quadric forces the lower facet of its partner normal,
with the same homogeneous parameter triple. -/
theorem edge_upper_forces_partner [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass))
    {l : Fin 4} {μ a b d : K}
    (hl : S.upper l = fun f ↦ μ * evalP (u0EdgeQuad a b d) f)
    (hμ : μ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ μ' : K, μ' ≠ 0 ∧ S.lower (oppFace (sigma l)) =
      fun f ↦ μ' * evalP (u0EdgeQuad a b d) f := by
  have hW' : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) := by
    intro n
    have hn := hW n
    simp only [mem_insert, mem_singleton] at hn ⊢
    exact ⟨hn.1.elim Or.inl (fun he ↦ Or.inr (Or.inr he)),
      hn.2.elim Or.inl (fun he ↦ Or.inr (Or.inr he))⟩
  rcases edge_raw_factors hc h hW' l hl hμ hb with he | he
  · exact edgeFactor_forces_partner hc (fun n ↦ (hW n).1) l 0 (Or.inl rfl) ha hb he
  · exact edgeFactor_forces_partner hc (fun n ↦ (hW n).1) l 2 (Or.inr rfl) ha hb he

/-- The mirrored upper-to-lower implication; the two reversals cancel. -/
theorem edge_lower_forces_upper_partner [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass))
    {l : Fin 4} {μ a b d : K}
    (hl : S.lower (oppFace l) = fun f ↦ μ * evalP (u0EdgeQuad a b d) f)
    (hμ : μ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ μ' : K, μ' ≠ 0 ∧ S.upper (sigma l) =
      fun f ↦ μ' * evalP (u0EdgeQuad a b d) f := by
  have ht : (tau S).upper l = fun f ↦ μ * evalP (u0EdgeQuad b a d) f := by
    funext f
    simp only [tau, hl, edge_reverse]
  obtain ⟨ν,hν,hνQ⟩ := edge_upper_forces_partner (hasClasses_tau hc)
    (genericAgreeS_tau hc h) (fun n ↦ ⟨(hW n).2, (hW n).1⟩) ht hμ hb ha
  refine ⟨ν,hν,?_⟩
  funext f
  have he := congrFun hνQ (revF f)
  simpa only [tau, oppFace_oppFace, revF_revF, edge_reverse] using he

private theorem upperBS_edge_formula [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) {μ a b d : K}
    (hQ : S.upper i = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    upperBS S i = C μ *
      ((C a * X (rawIndex i 0) + C b * X (rawIndex i 2) + C d) *
          (-C a * lowerBS S (upperLow i 1) + C d * lowerAS S (upperLow i 1)) *
          lowerAS S (upperLow i 0) * lowerAS S (upperLow i 2) -
        edgeFactor S i 0 a b d * edgeFactor S i 2 a b d * lowerAS S (upperLow i 1)) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero_on_nonzero_locus (lowerProd_ne_zero hc)
  intro z hz
  have hA (ℓ : Fin 4) : MvPolynomial.eval z (lowerAS S ℓ) ≠ 0 :=
    (prod_ne_zero_iff.mp (show (∏ ℓ, MvPolynomial.eval z (lowerAS S ℓ)) ≠ 0 from
      by simpa only [map_prod] using hz)) ℓ (mem_univ _)
  have hs (ℓ : Fin 4) : slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := by
    simpa only [eval_lowerAS hc.multiAffine] using hA ℓ
  simp only [map_sub, map_mul, map_add, map_neg, eval_C, eval_X,
    eval_upperBS hc.multiAffine z i (fun k ↦ hs _),
    eval_edgeFactor hc.multiAffine z i 0 a b d (hA _),
    eval_edgeFactor hc.multiAffine z i 2 a b d (hA _)]
  have hr0 : (initialOfCoords z).upperFaceS S i 0 = z (rawIndex i 0) := upperFace_raw S z i 0
  have hr1 : (initialOfCoords z).upperFaceS S i 1 = z (rawIndex i 1) := upperFace_raw S z i 1
  have hr2 : (initialOfCoords z).upperFaceS S i 2 = z (rawIndex i 2) := upperFace_raw S z i 2
  have hr3 : (initialOfCoords z).upperFaceS S i 3 = z (rawIndex i 3) := upperFace_raw S z i 3
  simp [hQ, class_edge_eval, update]
  simp only [hr0, hr1, hr2, hr3, Fin.prod_univ_three]
  have hmid := upperFace_solved S z i 1
  change (initialOfCoords z).upperFaceS S i 5 = _ at hmid
  rw [hmid, solve_eq_neg_faceConst_div]
  simp only [eval_lowerAS hc.multiAffine, eval_lowerBS hc.multiAffine]
  dsimp only [faceConst]
  field_simp [hs (upperLow i 1)]
  ring

private def poleMiddle (l : Fin 4) : Fin 11 := lowerIndex (oppFace l) 2
private def poleGraph (a b d : K) : Poly K := -(C b⁻¹ * (C a * X 0 + C d))
private def otherK (l : Fin 4) : Fin 3 := ![0,0,2,2] l

private theorem leWorld_lme (c : ClassWord)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass)) :
    ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) := by
  intro n
  have hn := hW n
  simp only [mem_insert, mem_singleton] at hn ⊢
  exact ⟨hn.1.elim Or.inl (fun he ↦ Or.inr (Or.inr he)),
    hn.2.elim Or.inl (fun he ↦ Or.inr (Or.inr he))⟩

set_option maxHeartbeats 1000000 in
private theorem pole_lowerB_coeff [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (l : Fin 4) {μ a b d : K}
    (hQ : S.lower (oppFace l) = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    mixedCoeff (lowerIndex (oppFace l) 4) (lowerIndex (oppFace l) 6)
      (substPoly (poleMiddle l) (poleGraph a b d) (lowerBS S (oppFace l))) = -(μ*b^2) := by
  rw [lowerBS_edge hS _ hQ]
  fin_cases l <;> simp [mixedCoeff, substPoly, poleMiddle, poleGraph, lowerX, lowerIndex, oppFace, pow_two]

set_option maxHeartbeats 1000000 in
private theorem pole_other_lin_coeff [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (l : Fin 4) (a b d : K) {s p q r e : K}
    (hQ : S.lower (upperLow (sigma l) (otherK l)) = evalP (u0AffPoly s p q r e)) :
    linearCoeff (rawIndex l 2) (substPoly (poleMiddle l) (poleGraph a b d)
      (edgeFactor S (sigma l) (otherK l) a b d)) =
      -(b*s*![p*r,q*r,p*q,p*r] l) := by
  rw [edgeFactor, lowerAS_lin hS _ hQ, lowerBS_lin hS _ hQ]
  fin_cases l <;> simp [linearCoeff, substPoly, poleMiddle, poleGraph, lowerX,
    lowerIndex, upperLow, rawIndex, sigma, otherK, oppFace] <;> ring

set_option maxHeartbeats 1000000 in
private theorem pole_other_edge_coeff [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (l : Fin 4) (a b d : K) {ν a' b' d' : K}
    (hQ : S.lower (upperLow (sigma l) (otherK l)) =
      fun f ↦ ν * evalP (u0EdgeQuad a' b' d') f) :
    mixedCoeff (![0,5,10,0] l) (rawIndex l 2)
      (substPoly (poleMiddle l) (poleGraph a b d) (edgeFactor S (sigma l) (otherK l) a b d)) =
      ν*b* ![-a'^2,b'^2,b'^2,-a'^2] l := by
  rw [edgeFactor, lowerAS_edge hS _ hQ, lowerBS_edge hS _ hQ]
  fin_cases l <;> simp [mixedCoeff, substPoly, poleMiddle, poleGraph, lowerX,
    lowerIndex, upperLow, rawIndex, sigma, otherK, oppFace] <;> ring

private theorem pole_other_factor_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass))
    (l : Fin 4) (a b d : K) (hb : b ≠ 0) :
    substPoly (poleMiddle l) (poleGraph a b d) (edgeFactor S (sigma l) (otherK l) a b d) ≠ 0 := by
  intro he
  have hQ : ClassForm (c (oppFace (upperLow (sigma l) (otherK l)))).1
      (S.lower (upperLow (sigma l) (otherK l))) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace (upperLow (sigma l) (otherK l)))
  have hw := hW (oppFace (upperLow (sigma l) (otherK l)))
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with hw | hw
  · rw [hw] at hQ
    obtain ⟨s,p,q,r,e,hs,hp,hq,hr,hQ⟩ := hQ.lin_parameters
    have hh := congrArg (linearCoeff (rawIndex l 2)) he
    rw [pole_other_lin_coeff hc.multiAffine l a b d hQ] at hh
    fin_cases l <;> simp [linearCoeff, hb, hs, hp, hq, hr] at hh
  · rw [hw] at hQ
    obtain ⟨ν,a',b',d',hν,ha',hb',hQ⟩ := hQ.edge_parameters
    have hh := congrArg (mixedCoeff (![0,5,10,0] l) (rawIndex l 2)) he
    rw [pole_other_edge_coeff hc.multiAffine l a b d hQ] at hh
    fin_cases l <;> simp [mixedCoeff, hb, hν, ha', hb'] at hh

private theorem upperAS_subst_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4)
    (hW : (c i).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (v : Fin 11) (g : Poly K)
    (hA : ∀ k, substPoly v g (lowerAS S (upperLow i k)) ≠ 0)
    (h0 : rawIndex i 0 ≠ v) (h2 : rawIndex i 2 ≠ v) :
    substPoly v g (upperAS S i) ≠ 0 := by
  have hn : upperAS S i ≠ 0 :=
    (prod_ne_zero_iff.mp (right_ne_zero_of_mul (regPolyS_ne_zero_of_hasClasses hc))) i (mem_univ _)
  have hQ := hc.2 i
  simp only [mem_insert, mem_singleton] at hW
  rcases hW with hw | hw | hw
  all_goals rw [hw] at hQ
  · obtain ⟨s,p,q,r,d,_,_,_,_,he⟩ := hQ.lin_parameters
    rw [upperAS_lin hc i he] at hn ⊢
    have hraw := right_ne_zero_of_mul hn
    simpa only [map_mul, map_prod, rawLin, substPoly, eval₂Hom_C] using
      mul_ne_zero (prod_ne_zero_iff.mpr fun k _ ↦ hA k) hraw
  · obtain ⟨a,b,_,_,he⟩ := hQ.miwa_parameters
    rw [upperAS_miwa hc i he] at hn ⊢
    have hraw := right_ne_zero_of_mul hn
    have hfix : substPoly v g (rawMiwa i a) = rawMiwa i a := by
      simp [rawMiwa, substPoly, update_of_ne h0]
    rw [map_mul, map_prod, hfix]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun k _ ↦ hA k) hraw
  · obtain ⟨μ,a,b,d,_,_,_,he⟩ := hQ.edge_parameters
    rw [upperAS_edge hc i he] at hn ⊢
    have hraw := right_ne_zero_of_mul hn
    have hfix : substPoly v g (rawEdge i μ a b d) = rawEdge i μ a b d := by
      simp [rawEdge, substPoly, update_of_ne h0, update_of_ne h2]
    rw [map_mul, map_prod, hfix]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun k _ ↦ hA k) hraw

private theorem poleGraph_mul (a b d : K) (hb : b ≠ 0) :
    C b * poleGraph a b d = -(C a * X 0 + C d) := by
  simp only [poleGraph, mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]

private def poleK (l : Fin 4) : Fin 3 := ![2,2,0,0] l

private theorem edge_lower_twin_slope [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass))
    (l : Fin 4) {μ a b d : K}
    (hl : S.lower (oppFace l) = fun f ↦ μ * evalP (u0EdgeQuad a b d) f)
    (hμ : μ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    substPoly (poleMiddle l) (poleGraph a b d) (lowerAS S (oppFace (sigma l))) = 0 := by
  let v := poleMiddle l
  let g := poleGraph a b d
  let φ := substPoly v g
  by_contra hTwin
  have hW' := leWorld_lme c hW
  have hAl : φ (lowerAS S (oppFace l)) = 0 := by
    rw [lowerAS_edge hc.multiAffine _ hl]
    have h0 : (0 : Fin 11) ≠ v := by fin_cases l <;> decide
    simp only [φ, substPoly, map_mul, map_add, eval₂Hom_C, eval₂Hom_X', update_of_ne h0]
    simp only [v, poleMiddle, update_self]
    rw [poleGraph_mul a b d hb]
    ring
  have hOther (ℓ : Fin 4) (hℓ : ℓ ≠ oppFace l) : φ (lowerAS S ℓ) ≠ 0 := by
    by_cases ht : ℓ = oppFace (sigma l)
    · simpa only [ht] using hTwin
    · have hf : φ (lowerAS S ℓ) = lowerAS S ℓ := by
        apply lowerAS_subst_of_ne hc (fun n ↦ (hW' n).1) v g ℓ
        · fin_cases l <;> decide
        · have hindex : ∀ (l ℓ : Fin 4), ℓ ≠ oppFace l → ℓ ≠ oppFace (sigma l) →
              lowerIndex ℓ 2 ≠ poleMiddle l := by decide
          exact hindex l ℓ hℓ ht
      rw [hf]
      exact (prod_ne_zero_iff.mp (lowerProd_ne_zero hc)) ℓ (mem_univ _)
  have hUl : φ (upperAS S l) ≠ 0 := by
    apply upperAS_subst_ne_zero hc l (hW' l).2 v g
    · intro k
      apply hOther
      have hindex : ∀ (l : Fin 4) (k : Fin 3), upperLow l k ≠ oppFace l := by decide
      exact hindex l k
    · fin_cases l <;> decide
    · fin_cases l <;> decide
  obtain ⟨ν,hν,hU⟩ := edge_lower_forces_upper_partner hc h hW hl hμ ha hb
  have hidx : upperLow (sigma l) (poleK l) = oppFace l := by fin_cases l <;> rfl
  have hUσ : φ (upperAS S (sigma l)) = 0 := by
    rw [upperAS_edge hc _ hU, map_mul, map_prod]
    have hp : (∏ k, φ (lowerAS S (upperLow (sigma l) k))) = 0 :=
      prod_eq_zero (mem_univ (poleK l)) (by simpa only [hidx] using hAl)
    rw [hp, zero_mul]
  have hBσ := upperBS_zero_of_raw_pole hc h φ (sigma l) l hUσ hUl
  have hBl : φ (lowerBS S (oppFace l)) ≠ 0 := by
    intro he
    have hh := congrArg (mixedCoeff (lowerIndex (oppFace l) 4) (lowerIndex (oppFace l) 6)) he
    rw [pole_lowerB_coeff hc.multiAffine l hl] at hh
    simp [mixedCoeff, hμ, hb] at hh
  have hF := pole_other_factor_ne_zero hc (fun n ↦ (hW n).1) l a b d hb
  have hAm : φ (lowerAS S (upperLow (sigma l) 1)) ≠ 0 := by
    apply hOther
    fin_cases l <;> decide
  have hFp : φ (edgeFactor S (sigma l) (poleK l) a b d) =
      -(C b * φ (lowerBS S (oppFace l))) := by
    simp only [edgeFactor, hidx, map_sub, map_mul, hAl, zero_mul, zero_sub]
    simp [φ, substPoly]
  have hn : φ (upperBS S (sigma l)) ≠ 0 := by
    rw [upperBS_edge_formula hc _ hU, map_mul, map_sub, map_mul, map_mul, map_mul,
      map_mul, map_mul]
    have hC (t : K) : φ (C t) = C t := by simp [φ, substPoly]
    simp only [hC]
    have hνC : C ν ≠ (0 : Poly K) := C_ne_zero.mpr hν
    have hbC : C b ≠ (0 : Poly K) := C_ne_zero.mpr hb
    fin_cases l <;>
      simp only [sigma, upperLow, poleK, otherK, oppFace, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val] at hAl hFp hBl hF hAm ⊢ <;>
      simp only [hAl, hFp, mul_zero, zero_mul, zero_sub, mul_ne_zero_iff, neg_ne_zero] <;>
      first
      | exact ⟨hνC, ⟨⟨hF, hbC, hBl⟩, hAm⟩⟩
      | exact ⟨hνC, ⟨⟨⟨hbC, hBl⟩, hF⟩, hAm⟩⟩
  exact hn hBσ

private theorem edge_two_values {ν a' b' d' a b d : K} (hν : ν ≠ 0) (hb' : b' ≠ 0)
    (h0 : ν * (b' * (b' * (-(b⁻¹*d)) + d')) = 0)
    (h1 : ν * (b' * (a' + b' * (-(b⁻¹*(a+d))) + d')) = 0) :
    a' = (b'/b)*a ∧ d' = (b'/b)*d := by
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero hν hb')
    linear_combination h1 - h0
  · apply mul_left_cancel₀ (mul_ne_zero hν hb')
    linear_combination h0

private theorem edge_scale_parameters (t a b d : K) (f : Fin 8 → K) :
    evalP (u0EdgeQuad (t*a) (t*b) (t*d)) f = t^2 * evalP (u0EdgeQuad a b d) f := by
  simp only [class_edge_eval]
  ring

private theorem edge_proportional_parameters {a' b' d' t a b d : K}
    (ha : a' = t*a) (hb : b' = t*b) (hd : d' = t*d) :
    evalP (u0EdgeQuad a' b' d') = fun f ↦ t^2 * evalP (u0EdgeQuad a b d) f := by
  have hp : (a',b',d') = (t*a,t*b,t*d) := Prod.ext ha (Prod.ext hb hd)
  funext f
  exact (congrArg (fun p : K × K × K ↦ evalP (u0EdgeQuad p.1 p.2.1 p.2.2) f) hp).trans
    (edge_scale_parameters t a b d f)

/-- An edge lower facet has a lower twin with the same homogeneous parameters. -/
theorem edge_lower_has_twin [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass))
    {l : Fin 4} {μ a b d : K}
    (hl : S.lower (oppFace l) = fun f ↦ μ * evalP (u0EdgeQuad a b d) f)
    (hμ : μ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ μ' : K, μ' ≠ 0 ∧ S.lower (oppFace (sigma l)) =
      fun f ↦ μ' * evalP (u0EdgeQuad a b d) f := by
  have hs := edge_lower_twin_slope hc h hW l hl hμ ha hb
  have hQ := hc.1 (sigma l)
  have hw := (hW (sigma l)).1
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with hw | hw
  · rw [hw] at hQ
    obtain ⟨s,p,q,r,e,hs',hp,hq,hr,hQ⟩ := hQ.lin_parameters
    have he0 := congrArg (MvPolynomial.eval (0 : Fin 11 → K)) hs
    rw [eval_substPoly, eval_lowerAS hc.multiAffine, hQ, class_lin_slope, map_zero] at he0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hs' hp) hq) hr he0).elim
  · rw [hw] at hQ
    obtain ⟨ν,a',b',d',hν,ha',hb',hQ⟩ := hQ.edge_parameters
    have hmid : lowerIndex (oppFace (sigma l)) 2 = poleMiddle l := by fin_cases l <;> rfl
    have h0 : (0 : Fin 11) ≠ poleMiddle l := by fin_cases l <;> decide
    have hval (z : Fin 11 → K) :
        ν * (b' * (a' * z 0 + b' * MvPolynomial.eval z (poleGraph a b d) + d')) = 0 := by
      have he := congrArg (MvPolynomial.eval z) hs
      rw [eval_substPoly, eval_lowerAS hc.multiAffine, hQ, slope_scale, class_edge_slope,
        map_zero, lowerFace_coords] at he
      simpa only [inputFace_0, inputFace_2, Function.comp_apply, lowerIndex_zero,
        hmid, update_self, update_of_ne h0] using he
    have he0 := hval 0
    have he1 := hval (fun _ ↦ 1)
    simp only [poleGraph, map_mul, map_add, map_neg, eval_C, eval_X, Pi.zero_apply,
      mul_zero, mul_one] at he0 he1
    simp only [zero_add] at he0
    obtain ⟨hea,hed⟩ := edge_two_values hν hb' he0 he1
    have heb : b' = (b'/b)*b := (div_mul_cancel₀ b' hb).symm
    refine ⟨ν*(b'/b)^2, mul_ne_zero hν (pow_ne_zero 2 (div_ne_zero hb' hb)), ?_⟩
    rw [hQ, edge_proportional_parameters hea heb hed]
    funext f
    exact (mul_assoc _ _ _).symm

private theorem edge_class_of_rule {c : FaceClass} {Q : (Fin 8 → K) → K}
    (hc : ClassForm c Q) (hW : c ∈ ({.lin, .edge} : Finset FaceClass))
    {μ a b d : K} (he : Q = fun f ↦ μ * evalP (u0EdgeQuad a b d) f)
    (hμ : μ ≠ 0) (ha : a ≠ 0) : c = .edge := by
  simp only [mem_insert, mem_singleton] at hW
  rcases hW with rfl | hW
  · obtain ⟨s,p,q,r,e,_,_,_,_,hQ⟩ := hc.lin_parameters
    have hh := congrArg (fun Q ↦ slotPartial (slotPartial Q 0) 5 (0 : Fin 8 → K)) (hQ.symm.trans he)
    simp [slotPartial, update] at hh
    have hz : μ*a^2 = 0 := by linear_combination -hh
    exact (mul_ne_zero hμ (pow_ne_zero 2 ha) hz).elim
  · exact hW

private theorem edge_upper_parameters_of_occurs [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass))
    (n : Fin 4) (hn : (c n).1 = .edge ∨ (c n).2 = .edge) :
    ∃ μ a b d, μ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      S.upper n = fun f ↦ μ * evalP (u0EdgeQuad a b d) f := by
  rcases hn with hn | hn
  · obtain ⟨μ,a,b,d,hμ,ha,hb,hl⟩ := (hn ▸ hc.1 n).edge_parameters
    obtain ⟨ν,hν,ht⟩ := edge_lower_has_twin hc h hW hl hμ ha hb
    obtain ⟨η,hη,hu⟩ := edge_lower_forces_upper_partner hc h hW ht hν ha hb
    exact ⟨η,a,b,d,hη,ha,hb,by simpa only [sigma_sigma] using hu⟩
  · exact (hn ▸ hc.2 n).edge_parameters


private theorem edge_group_rules [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass))
    (n : Fin 4) {μ a b d : K}
    (hU : S.upper n = fun f ↦ μ * evalP (u0EdgeQuad a b d) f)
    (hμ : μ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ ν₀ ν₁ ν₂, ν₀ ≠ 0 ∧ ν₁ ≠ 0 ∧ ν₂ ≠ 0 ∧
      S.lower (oppFace n) = (fun f ↦ ν₀ * evalP (u0EdgeQuad a b d) f) ∧
      S.upper (sigma n) = (fun f ↦ ν₁ * evalP (u0EdgeQuad a b d) f) ∧
      S.lower (oppFace (sigma n)) = (fun f ↦ ν₂ * evalP (u0EdgeQuad a b d) f) := by
  obtain ⟨ν₂,h₂,hL₂⟩ := edge_upper_forces_partner hc h hW hU hμ ha hb
  obtain ⟨ν₀,h₀,hL₀'⟩ := edge_lower_has_twin hc h hW hL₂ h₂ ha hb
  have hL₀ : S.lower (oppFace n) = fun f ↦ ν₀ * evalP (u0EdgeQuad a b d) f := by
    simpa only [sigma_sigma] using hL₀'
  obtain ⟨ν₁,h₁,hU₁⟩ := edge_lower_forces_upper_partner hc h hW hL₀ h₀ ha hb
  exact ⟨ν₀,ν₁,ν₂,h₀,h₁,h₂,hL₀,hU₁,hL₂⟩

private theorem edge_group_classes [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass))
    (n : Fin 4) (hn : (c n).1 = .edge ∨ (c n).2 = .edge) :
    c n = (.edge, .edge) ∧ c (sigma n) = (.edge, .edge) := by
  obtain ⟨μ,a,b,d,hμ,ha,hb,hU⟩ := edge_upper_parameters_of_occurs hc h hW n hn
  obtain ⟨ν₀,ν₁,ν₂,h₀,h₁,h₂,hL₀,hU₁,hL₂⟩ := edge_group_rules hc h hW n hU hμ ha hb
  exact ⟨Prod.ext (edge_class_of_rule (hc.1 n) (hW n).1 hL₀ h₀ ha)
      (edge_class_of_rule (hc.2 n) (hW n).2 hU hμ ha),
    Prod.ext (edge_class_of_rule (hc.1 (sigma n)) (hW _).1 hL₂ h₂ ha)
      (edge_class_of_rule (hc.2 (sigma n)) (hW _).2 hU₁ h₁ ha)⟩

/-- Edge facets occupy either both groups or exactly one of the two groups. -/
theorem edge_pure [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass))
    (hE : ∃ n, (c n).1 = .edge ∨ (c n).2 = .edge) :
    (∀ n, c n = (.edge, .edge)) ∨
    ∃ ρ : Bool, ∀ n, c n = if decide (n.val < 2) = ρ then (.edge, .edge) else (.lin, .lin) := by
  have hG := edge_group_classes hc h hW
  have hPair (n : Fin 4) : c n = (.edge, .edge) ∨ c n = (.lin, .lin) := by
    by_cases hn : (c n).1 = .edge ∨ (c n).2 = .edge
    · exact Or.inl (hG n hn).1
    · have hw := hW n
      simp only [mem_insert, mem_singleton] at hw
      exact Or.inr (Prod.ext (hw.1.resolve_right (fun he ↦ hn (Or.inl he)))
        (hw.2.resolve_right (fun he ↦ hn (Or.inr he))))
  have hσ (n : Fin 4) : c (sigma n) = c n := by
    rcases hPair n with hn | hn
    · exact (hG n (Or.inl (congrArg Prod.fst hn))).2.trans hn.symm
    · rcases hPair (sigma n) with hs | hs
      · have he := (hG (sigma n) (Or.inl (congrArg Prod.fst hs))).2
        rw [sigma_sigma, hn] at he
        cases congrArg Prod.fst he
      · exact hs.trans hn.symm
  have h10 : c 1 = c 0 := hσ 0
  have h32 : c 3 = c 2 := hσ 2
  have hBlock (n : Fin 4) : c n = if n.val < 2 then c 0 else c 2 := by
    fin_cases n
    · rfl
    · exact h10
    · rfl
    · exact h32
  rcases hPair 0 with h0 | h0 <;> rcases hPair 2 with h2 | h2
  · exact Or.inl fun n ↦ by rw [hBlock n, h0, h2]; split_ifs <;> rfl
  · refine Or.inr ⟨true, fun n ↦ ?_⟩
    rw [hBlock n]
    by_cases hn : n.val < 2 <;> simp [hn, h0, h2]
  · refine Or.inr ⟨false, fun n ↦ ?_⟩
    rw [hBlock n]
    by_cases hn : n.val < 2 <;> simp [hn, h0, h2]
  · obtain ⟨n,hn⟩ := hE
    have hn' := hBlock n
    rw [h0,h2] at hn'
    split_ifs at hn' <;> simp [hn'] at hn

/-- Normalization makes all four members of an edge group literally equal,
including their labels. -/
theorem edge_group_eq [Infinite K] {w : EightWord} {S : Face8System K}
    (hw : HasLabels w S) (h : GenericAgreeS S)
    (hW : ∀ n, (w n).1.cls ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (w n).2.cls ∈ ({.lin, .edge} : Finset FaceClass))
    {n : Fin 4} (hn : (w n).1.cls = .edge ∨ (w n).2.cls = .edge) :
    S.lower (oppFace n) = S.upper n ∧ S.upper (sigma n) = S.upper n ∧
    S.lower (oppFace (sigma n)) = S.upper n ∧
    (w n).1 = (w n).2 ∧ (w (sigma n)).1 = (w n).2 ∧ (w (sigma n)).2 = (w n).2 := by
  have hc := hw.hasClasses
  obtain ⟨μ,a,b,d,hμ,ha,hb,hU⟩ := edge_upper_parameters_of_occurs hc h hW n hn
  obtain ⟨ν₀,ν₁,ν₂,h₀,h₁,h₂,hL₀,hU₁,hL₂⟩ := edge_group_rules hc h hW n hU hμ ha hb
  have hC := edge_group_classes hc h hW n hn
  have hCU : (w n).2.cls = .edge := congrArg Prod.snd hC.1
  have normalize {l : FaceLabel} {Q : (Fin 8 → K) → K}
      (hQ : NormalForm l Q) (hl : l.cls = .edge) {ν : K} (hν : ν ≠ 0)
      (he : Q = fun f ↦ ν * evalP (u0EdgeQuad a b d) f) :
      Q = S.upper n ∧ l = (w n).2 := by
    apply hQ.edge_scalar_unique (hw.2 n) hl hCU (μ := μ/ν)
    funext f
    rw [he, hU]
    field_simp
  obtain ⟨hL,hLL⟩ := normalize (hw.1 n) (congrArg Prod.fst hC.1) h₀ hL₀
  obtain ⟨hU',hUL⟩ := normalize (hw.2 (sigma n)) (congrArg Prod.snd hC.2) h₁ hU₁
  obtain ⟨hL',hLL'⟩ := normalize (hw.1 (sigma n)) (congrArg Prod.fst hC.2) h₂ hL₂
  exact ⟨hL,hU',hL',hLL,hLL',hUL⟩


private theorem pderiv_aeval_zero (v : Fin 11) (f : Fin 8 → Poly K)
    (hf : ∀ j, pderiv v (f j) = 0) (P : MvPolynomial (Fin 8) K) :
    pderiv v (aeval f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p j hp => simp only [map_mul, aeval_X, pderiv_mul, hf, hp, mul_zero, zero_mul, add_zero]

private theorem lowerBS_pderiv_absent [Infinite K] {S : Face8System K}
    (hS : S.MultiAffine) (ℓ : Fin 4) (v : Fin 11)
    (hv : ∀ j, lowerIndex ℓ j ≠ v) : pderiv v (lowerBS S ℓ) = 0 := by
  rw [lowerBS_formula hS]
  have hf : ∀ j, pderiv v (lowerX (K := K) ℓ j) = 0 := by
    intro j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp [lowerX]
    · simpa only [lowerX, inputFace_castSucc, Function.comp_apply] using
        pderiv_X_of_ne (R := K) (hv j)
  have hm := faceLift_map (aeval (lowerX (K := K) ℓ)) (S.lower ℓ) (X (R := K))
  simp only [aeval_X] at hm
  rw [← hm]
  exact pderiv_aeval_zero v _ hf _

private theorem lowerAS_pderiv_pair [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (v : Fin 11) (hv : 5 ≤ v.val) (ℓ : Fin 4) :
    pderiv v (lowerAS S ℓ) = 0 := by
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace ℓ)
  have hw := hW (oppFace ℓ)
  simp only [mem_insert, mem_singleton] at hw
  have h0 : (0 : Fin 11) ≠ v := by intro he; have hh := congrArg Fin.val he; simp at hh; omega
  have hmid : lowerIndex ℓ 2 ≠ v := by
    fin_cases ℓ <;> simp only [lowerIndex] <;> intro he <;>
      have hh := congrArg Fin.val he <;> simp at hh <;> omega
  rcases hw with hw | hw | hw
  all_goals rw [hw] at hQ
  · obtain ⟨s,p,q,r,d,_,_,_,_,he⟩ := hQ.lin_parameters
    rw [lowerAS_lin hc.multiAffine ℓ he]
    simp
  · obtain ⟨a,b,_,_,he⟩ := hQ.miwa_parameters
    rw [lowerAS_miwa hc.multiAffine ℓ he]
    simp [pderiv_X_of_ne h0]
  · obtain ⟨μ,a,b,d,_,_,_,he⟩ := hQ.edge_parameters
    rw [lowerAS_edge hc.multiAffine ℓ he]
    simp [pderiv_X_of_ne h0, pderiv_X_of_ne hmid]

private theorem pderiv_subst_zero (v w : Fin 11) (hvw : w ≠ v) (P : Poly K) :
    pderiv w (substPoly v 0 P) = substPoly v 0 (pderiv w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substPoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
      by_cases hj : j = v
      · subst j
        simp [substPoly, pderiv_X_of_ne (Ne.symm hvw)]
      · by_cases hjw : j = w
        · subst j
          simp [substPoly, update_of_ne hvw] at hp ⊢
          exact hp
        · simp [substPoly, update_of_ne hj, pderiv_X_of_ne hjw] at hp ⊢
          exact hp

private theorem lowerAS_single_zero_ne [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (l : Fin 4) (ℓ : Fin 4) :
    substPoly (rawIndex l 0) 0 (lowerAS S ℓ) ≠ 0 := by
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace ℓ)
  have hw := hW (oppFace ℓ)
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with hw | hw | hw
  all_goals rw [hw] at hQ
  · obtain ⟨s,p,q,r,d,hs,hp,hq,hr,he⟩ := hQ.lin_parameters
    rw [lowerAS_lin hc.multiAffine ℓ he]
    simp [substPoly, hs, hp, hq, hr]
  · obtain ⟨a,b,ha,_,he⟩ := hQ.miwa_parameters
    rw [lowerAS_miwa hc.multiAffine ℓ he]
    fin_cases l <;> simp [substPoly, rawIndex, ha]
  · obtain ⟨μ,a,b,d,hμ,ha,hb,he⟩ := hQ.edge_parameters
    intro hz
    rw [lowerAS_edge hc.multiAffine ℓ he] at hz
    have hh := congrArg (linearCoeff 0) hz
    fin_cases l <;> fin_cases ℓ <;>
      simp [linearCoeff, substPoly, rawIndex, lowerIndex, hμ, ha, hb] at hh

private def miwaNumerator (S : Face8System K) (l : Fin 4) : Poly K :=
  -X (rawIndex l 3) * lowerBS S (upperLow l 0) *
      lowerAS S (upperLow l 1) * lowerAS S (upperLow l 2) +
    X (rawIndex l 2) * lowerBS S (upperLow l 1) *
      lowerAS S (upperLow l 0) * lowerAS S (upperLow l 2) -
    X (rawIndex l 1) * lowerBS S (upperLow l 2) *
      lowerAS S (upperLow l 0) * lowerAS S (upperLow l 1)

private theorem upperBS_miwa_formula [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (l : Fin 4) {a b : K}
    (hQ : S.upper l = miwa a b (-b) b) :
    upperBS S l = C b * miwaNumerator S l := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero_on_nonzero_locus (lowerProd_ne_zero hc)
  intro z hz
  have hA (ℓ : Fin 4) : MvPolynomial.eval z (lowerAS S ℓ) ≠ 0 :=
    (prod_ne_zero_iff.mp (show (∏ ℓ, MvPolynomial.eval z (lowerAS S ℓ)) ≠ 0 from
      by simpa only [map_prod] using hz)) ℓ (mem_univ _)
  have hs (ℓ : Fin 4) : slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := by
    simpa only [eval_lowerAS hc.multiAffine] using hA ℓ
  simp only [miwaNumerator, map_sub, map_add, map_mul, map_neg, eval_C, eval_X,
    eval_upperBS hc.multiAffine z l (fun k ↦ hs _), Fin.prod_univ_three]
  have hr1 : (initialOfCoords z).upperFaceS S l 1 = z (rawIndex l 1) := upperFace_raw S z l 1
  have hr2 : (initialOfCoords z).upperFaceS S l 2 = z (rawIndex l 2) := upperFace_raw S z l 2
  have hr3 : (initialOfCoords z).upperFaceS S l 3 = z (rawIndex l 3) := upperFace_raw S z l 3
  have hy0 := upperFace_solved S z l 0
  have hy1 := upperFace_solved S z l 1
  have hy2 := upperFace_solved S z l 2
  change (initialOfCoords z).upperFaceS S l 4 = _ at hy0
  change (initialOfCoords z).upperFaceS S l 5 = _ at hy1
  change (initialOfCoords z).upperFaceS S l 6 = _ at hy2
  simp [hQ, class_miwa_eval, update]
  rw [hr1,hr2,hr3,hy0,hy1,hy2]
  simp only [solve_eq_neg_faceConst_div, eval_lowerAS hc.multiAffine, eval_lowerBS hc.multiAffine]
  dsimp only [faceConst]
  field_simp [hs (upperLow l 0), hs (upperLow l 1), hs (upperLow l 2)]
  ring

private theorem miwa_raw_numerator_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (l : Fin 4) {a b : K} (hl : S.upper l = miwa a b (-b) b) (hb : b ≠ 0) :
    substPoly (rawIndex l 0) 0 (miwaNumerator S l) = 0 := by
  let φ := substPoly (rawIndex l 0) (0 : Poly K)
  have hAs := lowerAS_single_zero_ne hc (fun n ↦ (hW n).1) l
  have hU : φ (upperAS S (sigma l)) ≠ 0 := by
    apply upperAS_subst_ne_zero hc (sigma l) (hW _).2 _ _ (fun k ↦ hAs _)
    · fin_cases l <;> decide
    · fin_cases l <;> decide
  have hZ : φ (upperAS S l) = 0 := by
    rw [upperAS_miwa hc l hl, map_mul]
    have hr : φ (rawMiwa l a) = 0 := by simp [φ, substPoly, rawMiwa]
    rw [hr, mul_zero]
  have hB := upperBS_zero_of_raw_pole hc h φ l (sigma l) hZ hU
  rw [upperBS_miwa_formula hc l hl, map_mul] at hB
  have hC : φ (C b) ≠ 0 := by simpa [φ, substPoly] using (C_ne_zero.mpr hb : C b ≠ (0 : Poly K))
  exact (mul_eq_zero.mp hB).resolve_left hC

private def miwaWeight (l : Fin 4) : Fin 3 → Poly K :=
  ![-X (rawIndex l 3), X (rawIndex l 2), -X (rawIndex l 1)]
private def miwaOther (S : Face8System K) (l : Fin 4) : Fin 3 → Poly K :=
  ![lowerAS S (upperLow l 1) * lowerAS S (upperLow l 2),
    lowerAS S (upperLow l 0) * lowerAS S (upperLow l 2),
    lowerAS S (upperLow l 0) * lowerAS S (upperLow l 1)]

private theorem miwaNumerator_pderiv [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (l : Fin 4) (k : Fin 3) :
    pderiv (privateCoord l k) (miwaNumerator S l) =
      miwaWeight l k * pderiv (privateCoord l k) (lowerBS S (upperLow l k)) * miwaOther S l k := by
  have hv : 5 ≤ (privateCoord l k).val := by fin_cases l <;> fin_cases k <;> decide
  have hA := lowerAS_pderiv_pair hc hW (privateCoord l k) hv
  have hB (j : Fin 3) (hj : j ≠ k) :
      pderiv (privateCoord l k) (lowerBS S (upperLow l j)) = 0 := by
    apply lowerBS_pderiv_absent hc.multiAffine
    have hidx : ∀ (l : Fin 4) (j k : Fin 3) (v : Fin 7),
        j ≠ k → lowerIndex (upperLow l j) v ≠ privateCoord l k := by decide
    exact fun v ↦ hidx l j k v hj
  have hR (j : Fin 4) : pderiv (privateCoord l k) (X (rawIndex l j) : Poly K) = 0 := by
    apply pderiv_X_of_ne
    have hidx : ∀ (l : Fin 4) (k : Fin 3) (j : Fin 4),
        rawIndex l j ≠ privateCoord l k := by decide
    exact hidx l k j
  fin_cases k
  · change (∀ ℓ, pderiv (privateCoord l 0) (lowerAS S ℓ) = 0) at hA
    change (∀ j, j ≠ (0 : Fin 3) → pderiv (privateCoord l 0) (lowerBS S (upperLow l j)) = 0) at hB
    change (∀ j, pderiv (privateCoord l 0) (X (rawIndex l j) : Poly K) = 0) at hR
    change pderiv (privateCoord l 0) (miwaNumerator S l) =
      miwaWeight l 0 * pderiv (privateCoord l 0) (lowerBS S (upperLow l 0)) * miwaOther S l 0
    have hB1 := hB 1 (by decide)
    have hB2 := hB 2 (by decide)
    simp only [miwaNumerator, miwaWeight, miwaOther, Matrix.cons_val, map_add, map_sub, map_neg,
      pderiv_mul, hA, hB1, hB2, hR, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
    ring
  · change (∀ ℓ, pderiv (privateCoord l 1) (lowerAS S ℓ) = 0) at hA
    change (∀ j, j ≠ (1 : Fin 3) → pderiv (privateCoord l 1) (lowerBS S (upperLow l j)) = 0) at hB
    change (∀ j, pderiv (privateCoord l 1) (X (rawIndex l j) : Poly K) = 0) at hR
    change pderiv (privateCoord l 1) (miwaNumerator S l) =
      miwaWeight l 1 * pderiv (privateCoord l 1) (lowerBS S (upperLow l 1)) * miwaOther S l 1
    have hB0 := hB 0 (by decide)
    have hB2 := hB 2 (by decide)
    simp only [miwaNumerator, miwaWeight, miwaOther, Matrix.cons_val, map_add, map_sub, map_neg,
      pderiv_mul, hA, hB0, hB2, hR, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
    ring
  · change (∀ ℓ, pderiv (privateCoord l 2) (lowerAS S ℓ) = 0) at hA
    change (∀ j, j ≠ (2 : Fin 3) → pderiv (privateCoord l 2) (lowerBS S (upperLow l j)) = 0) at hB
    change (∀ j, pderiv (privateCoord l 2) (X (rawIndex l j) : Poly K) = 0) at hR
    change pderiv (privateCoord l 2) (miwaNumerator S l) =
      miwaWeight l 2 * pderiv (privateCoord l 2) (lowerBS S (upperLow l 2)) * miwaOther S l 2
    have hB0 := hB 0 (by decide)
    have hB1 := hB 1 (by decide)
    simp only [miwaNumerator, miwaWeight, miwaOther, Matrix.cons_val, map_add, map_sub, map_neg,
      pderiv_mul, hA, hB0, hB1, hR, mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_zero]
    ring

private theorem miwa_target_derivative_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (l : Fin 4) (k : Fin 3) {a b : K}
    (hl : S.upper l = miwa a b (-b) b) (hb : b ≠ 0) :
    substPoly (rawIndex l 0) 0 (pderiv (privateCoord l k) (lowerBS S (upperLow l k))) = 0 := by
  let φ := substPoly (rawIndex l 0) (0 : Poly K)
  have he := congrArg (pderiv (privateCoord l k)) (miwa_raw_numerator_zero hc h hW l hl hb)
  have hv : privateCoord l k ≠ rawIndex l 0 := by fin_cases l <;> fin_cases k <;> decide
  rw [pderiv_subst_zero _ _ hv, map_zero,
    miwaNumerator_pderiv hc (fun n ↦ (hW n).1) l k, map_mul, map_mul] at he
  have hWeight : φ (miwaWeight l k) ≠ 0 := by
    fin_cases l <;> fin_cases k <;> simp [φ, miwaWeight, substPoly, rawIndex]
  have hA := lowerAS_single_zero_ne hc (fun n ↦ (hW n).1) l
  have hOther : φ (miwaOther S l k) ≠ 0 := by
    fin_cases k
    · change φ (lowerAS S (upperLow l 1) * lowerAS S (upperLow l 2)) ≠ 0
      rw [map_mul]; exact mul_ne_zero (hA _) (hA _)
    · change φ (lowerAS S (upperLow l 0) * lowerAS S (upperLow l 2)) ≠ 0
      rw [map_mul]; exact mul_ne_zero (hA _) (hA _)
    · change φ (lowerAS S (upperLow l 0) * lowerAS S (upperLow l 1)) ≠ 0
      rw [map_mul]; exact mul_ne_zero (hA _) (hA _)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hOther)).resolve_left hWeight

private def miwaProbe : Fin 4 → Fin 3 → Fin 11 :=
  ![![5,5,6], ![0,0,8], ![8,0,0], ![9,10,10]]
private def miwaLinWeight (p q r : K) : Fin 4 → Fin 3 → K :=
  ![![q*r,q*r,q*r], ![p*r,p*r,q*r], ![p*q,p*r,p*r], ![p*q,p*q,p*q]]

set_option maxHeartbeats 1000000 in
private theorem miwa_lin_derivative_coeff [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (l : Fin 4) (k : Fin 3) {s p q r d : K}
    (hQ : S.lower (upperLow l k) = evalP (u0AffPoly s p q r d)) :
    MvPolynomial.eval 0 (substPoly (rawIndex l 0) 0
      (pderiv (privateCoord l k) (lowerBS S (upperLow l k)))) = s * miwaLinWeight p q r l k := by
  rw [lowerBS_lin hS _ hQ]
  fin_cases l <;> fin_cases k <;>
    simp [substPoly, rawIndex, privateCoord, lowerX, lowerIndex, upperLow, miwaLinWeight]

set_option maxHeartbeats 1000000 in
private theorem miwa_edge_derivative_coeff [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (l : Fin 4) (k : Fin 3) {μ a b d : K}
    (hQ : S.lower (upperLow l k) = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    linearCoeff (miwaProbe l k) (substPoly (rawIndex l 0) 0
      (pderiv (privateCoord l k) (lowerBS S (upperLow l k)))) =
      μ * (if privateSlot l k = 5 then a^2 else -(b^2)) := by
  rw [lowerBS_edge hS _ hQ]
  fin_cases l <;> fin_cases k <;>
    simp [linearCoeff, substPoly, rawIndex, privateCoord, privateSlot, miwaProbe,
      lowerX, lowerIndex, upperLow, pow_two]

/-- A Miwa upper facet forces every entering lower facet to be Miwa. -/
theorem miwa_upper_forces_lowers [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    {l n : Fin 4} (hnl : n ≠ l) (hl : (c l).2 = .miwa) : (c n).1 = .miwa := by
  obtain ⟨a,b,_,hb,hU⟩ := (hl ▸ hc.2 l).miwa_parameters
  have hidx : ∀ (l n : Fin 4), n ≠ l → ∃ k, upperLow l k = oppFace n := by decide
  obtain ⟨k,hk⟩ := hidx l n hnl
  have hz := miwa_target_derivative_zero hc h hW l k hU hb
  have hQ := hc.1 n
  rw [← hk] at hQ
  have hw := (hW n).1
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with hw | hw | hw
  · rw [hw] at hQ
    obtain ⟨s,p,q,r,d,hs,hp,hq,hr,hQ⟩ := hQ.lin_parameters
    have hh := congrArg (MvPolynomial.eval (0 : Fin 11 → K)) hz
    rw [miwa_lin_derivative_coeff hc.multiAffine l k hQ, map_zero] at hh
    fin_cases l <;> fin_cases k <;> simp [miwaLinWeight, hs, hp, hq, hr] at hh
  · exact hw
  · rw [hw] at hQ
    obtain ⟨μ,a',b',d,hμ,ha',hb',hQ⟩ := hQ.edge_parameters
    have hh := congrArg (linearCoeff (miwaProbe l k)) hz
    rw [miwa_edge_derivative_coeff hc.multiAffine l k hQ] at hh
    fin_cases l <;> fin_cases k <;> simp [linearCoeff, privateSlot, hμ, ha', hb'] at hh

/-- One Miwa facet forces all eight facets to be Miwa. -/
theorem miwa_pure [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass))
    (hM : ∃ n, (c n).1 = .miwa ∨ (c n).2 = .miwa) :
    ∀ n, c n = (.miwa, .miwa) := by
  have hU {l n : Fin 4} (hne : n ≠ l) (hl : (c l).2 = .miwa) : (c n).1 = .miwa :=
    miwa_upper_forces_lowers hc h hW hne hl
  have hL {l n : Fin 4} (hne : n ≠ l) (hl : (c l).1 = .miwa) : (c n).2 = .miwa :=
    miwa_upper_forces_lowers (hasClasses_tau hc) (genericAgreeS_tau hc h)
      (fun n ↦ ⟨(hW n).2, (hW n).1⟩) hne hl
  have third : ∀ (l n : Fin 4), ∃ j, j ≠ l ∧ j ≠ n := by decide
  have fromLower {l : Fin 4} (hl : (c l).1 = .miwa) : ∀ n, (c n).1 = .miwa := by
    intro n
    obtain ⟨j,hjl,hjn⟩ := third l n
    exact hU (Ne.symm hjn) (hL hjl hl)
  have hLower : ∀ n, (c n).1 = .miwa := by
    obtain ⟨l,hl | hl⟩ := hM
    · exact fromLower hl
    · obtain ⟨j,hjl,_⟩ := third l l
      exact fromLower (hU hjl hl)
  intro n
  obtain ⟨j,hjn,_⟩ := third n n
  exact Prod.ext (hLower n) (hL (Ne.symm hjn) (hLower j))

end
end IntegrableSystems.CubeType.O2Face
