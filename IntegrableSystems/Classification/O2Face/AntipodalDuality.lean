module

public import IntegrableSystems.Classification.O2Face.UntwistedPrimitives
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic

/-!
# Antipodal duality of untwisted face systems

Vertex complementation exchanges the two facets of each normal. All generic
calculations take place over the original coefficient field.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param

noncomputable section

variable {K : Type*} [Field K]

/-- Reverse the local vertex order. -/
def revF {A : Type*} (f : Fin 8 → A) : Fin 8 → A := fun i ↦ f (Fin.rev i)

@[simp] theorem revF_revF {A : Type*} (f : Fin 8 → A) : revF (revF f) = f := by
  funext i
  simp [revF]

/-- Complement all four global vertex bits. -/
def tau (S : Face8System K) : Face8System K where
  lower ℓ f := S.upper (oppFace ℓ) (revF f)
  upper i f := S.lower (oppFace i) (revF f)

@[simp] theorem oppFace_oppFace (i : Fin 4) : oppFace (oppFace i) = i := by
  fin_cases i <;> rfl

theorem classForm_rev {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) : ClassForm c (fun f ↦ Q (revF f)) := h.reverse

theorem hasClasses_tau {c : ClassWord} {S : Face8System K} (h : HasClasses c S) :
    HasClasses (fun n ↦ ((c n).2, (c n).1)) (tau S) := by
  constructor
  · intro n
    simpa only [tau, oppFace_oppFace] using classForm_rev (h.2 n)
  · intro n
    exact classForm_rev (h.1 n)

omit [Field K] in
@[simp] theorem tau_tau (S : Face8System K) : tau (tau S) = S := by
  cases S
  simp only [tau, oppFace_oppFace, revF_revF]

theorem tau_multiAffine {S : Face8System K} (h : S.MultiAffine) : (tau S).MultiAffine :=
  ⟨fun ℓ ↦ multiAffine_reverse (h.2 (oppFace ℓ)),
    fun i ↦ multiAffine_reverse (h.1 (oppFace i))⟩

/-- Boolean interpolation extends a face to any commutative coefficient algebra. -/
def faceLift {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Fin 8 → K) → K) (f : Fin 8 → A) : A := homog Q f 1

theorem faceLift_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (g : A →ₐ[K] B)
    (Q : (Fin 8 → K) → K) (f : Fin 8 → A) :
    g (faceLift Q f) = faceLift Q (fun i ↦ g (f i)) := by
  simp [faceLift, homog, map_sum, map_prod]

theorem faceLift_self {Q : (Fin 8 → K) → K} (h : MultiAffine Q) (f : Fin 8 → K) :
    faceLift Q f = Q f := homog_one h f

theorem faceLift_multiAffine {A : Type*} [Field A] [Algebra K A]
    (Q : (Fin 8 → K) → K) : MultiAffine (faceLift (A := A) Q) := by
  intro f i y
  have h := homog_update_pair_algebra Q f (1 : Fin 8 → A) i y 1
  have hd : update (1 : Fin 8 → A) i 1 = 1 := by
    funext j
    simp [update_apply]
  simp only [hd] at h
  dsimp only [faceLift]
  linear_combination h

/-- Pad seven entering coordinates by a zero output coordinate. -/
def inputFace {A : Type*} [Zero A] (f : Fin 7 → A) : Fin 8 → A := Fin.snoc f 0

@[simp] theorem inputFace_castSucc {A : Type*} [Zero A] (f : Fin 7 → A) (i : Fin 7) :
    inputFace f i.castSucc = f i := by simp [inputFace]

@[simp] theorem inputFace_last {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f 7 = 0 := rfl

/-- The rational function field of the eleven initial coordinates. -/
abbrev GenericField (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 11) K)

/-- The eleven independent initial coordinates in the rational function field. -/
def genericCoords : Fin 11 → GenericField K :=
  fun i ↦ algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (X i)

theorem genericCoords_algebraicIndependent : AlgebraicIndependent K (genericCoords (K := K)) :=
  (algebraicIndependent_X (Fin 11) K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin 11) K) (GenericField K))
    (IsFractionRing.injective _ _)

/-- The scalar extension of all eight face equations. -/
def systemLift {A : Type*} [Field A] [Algebra K A] (S : Face8System K) : Face8System A where
  lower ℓ := faceLift (S.lower ℓ)
  upper i := faceLift (S.upper i)

theorem systemLift_multiAffine {A : Type*} [Field A] [Algebra K A] (S : Face8System K) :
    (systemLift (A := A) S).MultiAffine :=
  ⟨fun ℓ ↦ faceLift_multiAffine (S.lower ℓ), fun i ↦ faceLift_multiAffine (S.upper i)⟩

/-- The seven entering values of an upper facet at the forward generic datum. -/
def genericUpperInput (S : Face8System K) (i : Fin 4) : Fin 7 → GenericField K :=
  fun j ↦ (initialOfCoords (genericCoords (K := K))).upperFaceS (systemLift S) i j.castSucc

/-- Ring homomorphisms commute with coordinate replacement. -/
theorem map_update_coords {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (g : A →ₐ[K] B) (f : Fin 8 → A) (i : Fin 8) (a : A) :
    (fun j ↦ g (update f i a j)) = update (fun j ↦ g (f j)) i (g a) := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem faceLift_map_slope {A B : Type*} [Field A] [Field B]
    [Algebra K A] [Algebra K B] (g : A →ₐ[K] B)
    (Q : (Fin 8 → K) → K) (f : Fin 8 → A) :
    g (slope (faceLift Q) f) = slope (faceLift Q) (fun i ↦ g (f i)) := by
  simp only [slope, map_sub, faceLift_map, map_update_coords, map_one, map_zero]

theorem faceLift_aeval_slope {n : ℕ} {A : Type*} [Field A] [Algebra K A]
    (Q : (Fin 8 → K) → K) (f : Fin 8 → MvPolynomial (Fin n) K) (t : Fin n → A) :
    aeval t (faceLift Q (update f 7 1) - faceLift Q (update f 7 0)) =
      slope (faceLift Q) (fun i ↦ aeval t (f i)) := by
  simp only [map_sub, faceLift_map, map_update_coords, map_one, map_zero, slope]

/-- The polynomial representing a face's output slope in seven inputs. -/
def inputSlopePoly (Q : (Fin 8 → K) → K) : MvPolynomial (Fin 7) K :=
  faceLift Q (update (inputFace X) 7 1) - faceLift Q (update (inputFace X) 7 0)

/-- The polynomial representing an output Wronskian in seven inputs. -/
def inputWPoly (Q : (Fin 8 → K) → K) (v : Fin 7) : MvPolynomial (Fin 7) K :=
  let f := inputFace (X (R := K))
  let B (f : Fin 8 → MvPolynomial (Fin 7) K) := faceLift Q (update f 7 0)
  let A (f : Fin 8 → MvPolynomial (Fin 7) K) :=
    faceLift Q (update f 7 1) - faceLift Q (update f 7 0)
  (B (update f v.castSucc 1) - B (update f v.castSucc 0)) * A f -
    B f * (A (update f v.castSucc 1) - A (update f v.castSucc 0))

theorem aeval_inputFace {n : ℕ} {A : Type*} [CommRing A] [Algebra K A]
    (f : Fin 7 → MvPolynomial (Fin n) K) (t : Fin n → A) :
    (fun j ↦ aeval t (inputFace f j)) = inputFace (fun j ↦ aeval t (f j)) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · change aeval t 0 = 0
    exact map_zero _
  · simp only [inputFace_castSucc]

theorem aeval_inputSlopePoly {A : Type*} [Field A] [Algebra K A]
    (Q : (Fin 8 → K) → K) (t : Fin 7 → A) :
    aeval t (inputSlopePoly Q) = slope (faceLift Q) (inputFace t) := by
  simp only [inputSlopePoly, faceLift_aeval_slope, aeval_inputFace, aeval_X]

theorem aeval_inputWPoly {A : Type*} [Field A] [Algebra K A]
    (Q : (Fin 8 → K) → K) (v : Fin 7) (t : Fin 7 → A) :
    aeval t (inputWPoly Q v) = faceW (faceLift Q) v.castSucc (inputFace t) := by
  simp only [inputWPoly, map_sub, map_mul, faceLift_map, map_update_coords,
    map_one, map_zero, aeval_inputFace, aeval_X, faceW, faceConst, slotPartial, slope]

@[simp] theorem inputFace_restrict {A : Type*} [Zero A] (f : Fin 8 → A) :
    inputFace (fun j ↦ f j.castSucc) = update f 7 0 := by
  change inputFace (fun j ↦ f j.castSucc) = update f (Fin.last 7) 0
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact Fin.snoc_last _ _
  · simp only [inputFace_castSucc, update_of_ne (Fin.castSucc_ne_last i)]

@[simp] theorem slope_update_last {A : Type*} [Field A]
    (Q : (Fin 8 → A) → A) (f : Fin 8 → A) (a : A) :
    slope Q (update f 7 a) = slope Q f := by simp [slope]

@[simp] theorem faceW_update_last {A : Type*} [Field A]
    (Q : (Fin 8 → A) → A) (v : Fin 7) (f : Fin 8 → A) (a : A) :
    faceW Q v.castSucc (update f 7 a) = faceW Q v.castSucc f := by
  have hv : v.castSucc ≠ (7 : Fin 8) := Fin.castSucc_ne_last v
  simp only [faceW, slotPartial, faceConst, slope, update_comm hv, update_idem]

theorem inputSlopePoly_ne_zero {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (h : slope Q ≠ 0) : inputSlopePoly Q ≠ 0 := by
  intro hz
  apply h
  funext f
  have he := aeval_inputSlopePoly Q (fun j ↦ f j.castSucc)
  have hl : faceLift (A := K) Q = Q := funext (faceLift_self hQ)
  simpa only [hz, map_zero, hl, inputFace_restrict, slope_update_last, Pi.zero_apply]
    using he.symm

theorem inputWPoly_ne_zero {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (v : Fin 7) (h : faceW Q v.castSucc ≠ 0) : inputWPoly Q v ≠ 0 := by
  intro hz
  apply h
  funext f
  have he := aeval_inputWPoly Q v (fun j ↦ f j.castSucc)
  have hl : faceLift (A := K) Q = Q := funext (faceLift_self hQ)
  simpa only [hz, map_zero, hl, inputFace_restrict, faceW_update_last, Pi.zero_apply]
    using he.symm

theorem independent_slope_ne_zero {A : Type*} [Field A] [Algebra K A]
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (h : slope Q ≠ 0)
    {t : Fin 7 → A} (ht : AlgebraicIndependent K t) :
    slope (faceLift Q) (inputFace t) ≠ 0 := by
  rw [← aeval_inputSlopePoly]
  exact fun hz ↦ inputSlopePoly_ne_zero hQ h (ht.eq_zero_of_aeval_eq_zero _ hz)

theorem independent_W_ne_zero {A : Type*} [Field A] [Algebra K A]
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (v : Fin 7)
    (h : faceW Q v.castSucc ≠ 0) {t : Fin 7 → A} (ht : AlgebraicIndependent K t) :
    faceW (faceLift Q) v.castSucc (inputFace t) ≠ 0 := by
  rw [← aeval_inputWPoly]
  exact fun hz ↦ inputWPoly_ne_zero hQ v h (ht.eq_zero_of_aeval_eq_zero _ hz)

@[simp] theorem update_eight_castSucc {A : Type*} (f : Fin 8 → A) (a : A) (j : Fin 7) :
    update f (7 : Fin 8) a j.castSucc = f j.castSucc :=
  update_of_ne (show j.castSucc ≠ (7 : Fin 8) from Fin.castSucc_ne_last j) a f

@[simp] theorem update_eight_last {A : Type*} (f : Fin 8 → A) (a : A) :
    update f (7 : Fin 8) a (Fin.last 7) = a := update_self _ _ _

/-- The Wronskian is the determinant of the two corner derivatives. -/
theorem faceW_eq {A : Type*} [Field A] {Q : (Fin 8 → A) → A}
    (hQ : MultiAffine Q) (v : Fin 7) (f : Fin 8 → A) :
    faceW Q v.castSucc f = slotPartial Q v.castSucc f * slope Q f -
      Q f * slotPartial (slope Q) v.castSucc f := by
  have h₀ := hQ f 7 (f 7)
  have h₁ := hQ (update f v.castSucc 1) 7 ((update f v.castSucc 1) 7)
  have h₂ := hQ (update f v.castSucc 0) 7 ((update f v.castSucc 0) 7)
  simp only [update_eq_self] at h₀
  rw [update_eq_self] at h₁ h₂
  have hv : (7 : Fin 8) ≠ v.castSucc := Ne.symm (Fin.castSucc_ne_last v)
  simp only [update_of_ne hv] at h₁ h₂
  dsimp [faceW, slotPartial, faceConst, slope] at *
  rw [h₀, h₁, h₂]
  ring

/-- At a root, a nonzero Wronskian forces the backward derivative to be nonzero. -/
theorem partial_ne_zero_of_W {A : Type*} [Field A] {Q : (Fin 8 → A) → A}
    (hQ : MultiAffine Q) (v : Fin 7) (f : Fin 8 → A)
    (hW : faceW Q v.castSucc f ≠ 0) (hf : Q f = 0) :
    slotPartial Q v.castSucc f ≠ 0 := by
  rw [faceW_eq hQ v f, hf, zero_mul, sub_zero] at hW
  exact left_ne_zero_of_mul hW

/-- Interpolation takes inputs in an intermediate field to that field. -/
theorem faceLift_mem {A : Type*} [Field A] [Algebra K A]
    (L : IntermediateField K A) (Q : (Fin 8 → K) → K) (f : Fin 8 → A)
    (hf : ∀ i, f i ∈ L) : faceLift Q f ∈ L := by
  unfold faceLift homog
  exact L.sum_mem fun S _ ↦ L.mul_mem (L.algebraMap_mem _) (L.mul_mem
    (L.prod_mem fun j _ ↦ hf j) (L.prod_mem fun j _ ↦ L.sub_mem (L.one_mem) (hf j)))

/-- Recover any corner with a nonzero derivative from the other seven corners. -/
theorem corner_mem_of_root {A : Type*} [Field A] [Algebra K A]
    (L : IntermediateField K A) (Q : (Fin 8 → K) → K) (f : Fin 8 → A) (v : Fin 8)
    (hroot : faceLift Q f = 0) (hder : slotPartial (faceLift Q) v f ≠ 0)
    (hf : ∀ j, j ≠ v → f j ∈ L) : f v ∈ L := by
  have hu (a : K) : faceLift Q (update f v (algebraMap K A a)) ∈ L := by
    apply faceLift_mem
    intro j
    by_cases hj : j = v
    · subst j
      simp [L.algebraMap_mem a]
    · simpa only [update_of_ne hj] using hf j hj
  have he := faceLift_multiAffine (A := A) Q f v (f v)
  rw [update_eq_self, hroot] at he
  have hv : f v = -faceLift Q (update f v 0) / slotPartial (faceLift Q) v f := by
    apply (eq_div_iff hder).mpr
    dsimp only [slotPartial]
    linear_combination -he
  rw [hv]
  exact L.div_mem (L.neg_mem (by simpa using hu 0))
    (L.sub_mem (by simpa using hu 1) (by simpa using hu 0))

/-- The generic initial coordinates generate the entire rational function field. -/
theorem genericCoords_generate (L : IntermediateField K (GenericField K))
    (h : ∀ i, genericCoords (K := K) i ∈ L) : L = ⊤ := by
  have hp (p : MvPolynomial (Fin 11) K) :
      algebraMap (MvPolynomial (Fin 11) K) (GenericField K) p ∈ L := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (algebraMap K _ a) ∈ L
      rw [← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (GenericField K)]
      exact L.algebraMap_mem a
    | add p q hp hq => simpa only [map_add] using L.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact L.mul_mem hp (h i)
  apply top_unique
  intro x _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 11) K) x
  exact L.div_mem (hp p) (hp q)

/-- Eleven field generators are independent, since the generic coordinates are. -/
theorem generators_algebraicIndependent (t : Fin 11 → GenericField K)
    (h : IntermediateField.adjoin K (Set.range t) = ⊤) : AlgebraicIndependent K t := by
  let E := Algebra.adjoin K (Set.range t)
  have halg : ∀ x ∈ IntermediateField.adjoin K (Set.range t), IsAlgebraic E x := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin hx⟩ : E)
    | algebraMap a => exact isAlgebraic_algebraMap (algebraMap K E a)
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact hx.inv
    | mul x y _ _ hx hy => exact hx.mul hy
  let : Algebra.IsAlgebraic E (GenericField K) := ⟨fun x ↦ halg x (by rw [h]; trivial)⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K t
    (genericCoords_algebraicIndependent (K := K)).lift_cardinalMk_le_trdeg).1

/-- Coordinate indices of the seven entering vertices of each lower facet. -/
def lowerIndex : Fin 4 → Fin 7 → Fin 11 :=
  ![![0,1,2,3,5,6,8], ![0,1,2,4,5,7,9],
    ![0,1,3,4,6,7,10], ![0,2,3,4,8,9,10]]

theorem lowerIndex_injective (ℓ : Fin 4) : Injective (lowerIndex ℓ) := by
  fin_cases ℓ <;> decide

theorem lowerFace_coords {A : Type*} [Field A] (z : Fin 11 → A) (ℓ : Fin 4) :
    (initialOfCoords z).lowerFace ℓ = inputFace (z ∘ lowerIndex ℓ) := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> rfl

theorem genericLower_slope_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) :
    slope ((systemLift S).lower ℓ) ((initialOfCoords (genericCoords (K := K))).lowerFace ℓ) ≠ 0 := by
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace ℓ)
  rw [lowerFace_coords]
  exact independent_slope_ne_zero hQ.multiAffine hQ.slope_ne_zero
    (genericCoords_algebraicIndependent.comp _ (lowerIndex_injective ℓ))

theorem genericLower_W_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) (v : Fin 7) :
    faceW ((systemLift S).lower ℓ) v.castSucc
      ((initialOfCoords (genericCoords (K := K))).lowerFace ℓ) ≠ 0 := by
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace ℓ)
  rw [lowerFace_coords]
  exact independent_W_ne_zero hQ.multiAffine v (hQ.W_ne_zero v)
    (genericCoords_algebraicIndependent.comp _ (lowerIndex_injective ℓ))

/-- A lower face completed by its solved output. -/
def genericLowerRoot (S : Face8System K) (ℓ : Fin 4) : Fin 8 → GenericField K :=
  update ((initialOfCoords (genericCoords (K := K))).lowerFace ℓ) 7
    ((initialOfCoords (genericCoords (K := K))).lowerSolveS (systemLift S) ℓ)

theorem genericLowerRoot_spec [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) :
    (systemLift S).lower ℓ (genericLowerRoot S ℓ) = 0 :=
  (solve_spec ((systemLift_multiAffine S).1 ℓ) _ (genericLower_slope_ne_zero hc ℓ) _).mpr rfl

theorem genericLowerRoot_partial_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) (v : Fin 7) :
    slotPartial ((systemLift S).lower ℓ) v.castSucc (genericLowerRoot S ℓ) ≠ 0 := by
  apply partial_ne_zero_of_W ((systemLift_multiAffine S).1 ℓ) v _ _
    (genericLowerRoot_spec hc ℓ)
  simpa only [genericLowerRoot, faceW_update_last] using genericLower_W_ne_zero hc ℓ v

/-- Private pair coordinates, in the order of the three solved upper inputs. -/
def privateCoord : Fin 4 → Fin 3 → Fin 11 :=
  ![![8,9,10], ![6,7,10], ![5,7,9], ![5,6,8]]

/-- Their local slots in the corresponding entering lower faces. -/
def privateSlot : Fin 4 → Fin 3 → Fin 7 :=
  ![![6,6,6], ![5,5,6], ![4,5,5], ![4,4,4]]

/-- Replace the three private pairs by their lower solved values. -/
def upperCompletion (S : Face8System K) (i : Fin 4) : Fin 11 → GenericField K :=
  let y := (initialOfCoords (genericCoords (K := K))).lowerSolveS (systemLift S)
  update (update (update genericCoords (privateCoord i 0) (y (upperLow i 0)))
    (privateCoord i 1) (y (upperLow i 1))) (privateCoord i 2) (y (upperLow i 2))

theorem upperCompletion_private (S : Face8System K) (i : Fin 4) (k : Fin 3) :
    upperCompletion S i (privateCoord i k) =
      (initialOfCoords (genericCoords (K := K))).lowerSolveS (systemLift S) (upperLow i k) := by
  fin_cases i <;> fin_cases k <;> simp [upperCompletion, privateCoord]

theorem upperCompletion_other (S : Face8System K) (i : Fin 4) (j : Fin 11)
    (h : ∀ k, j ≠ privateCoord i k) : upperCompletion S i j = genericCoords j := by
  simp only [upperCompletion, update_of_ne (h 2), update_of_ne (h 1), update_of_ne (h 0)]

theorem lowerIndex_private (i : Fin 4) (k : Fin 3) :
    lowerIndex (upperLow i k) (privateSlot i k) = privateCoord i k := by
  fin_cases i <;> fin_cases k <;> rfl

theorem lowerIndex_other_private (i : Fin 4) (k : Fin 3) (j : Fin 7)
    (hj : j ≠ privateSlot i k) (l : Fin 3) :
    lowerIndex (upperLow i k) j ≠ privateCoord i l := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp_all [privateSlot, lowerIndex, upperLow, privateCoord]

/-- The seven positions selecting upper inputs from the completed eleven-tuple. -/
def upperIndex : Fin 4 → Fin 7 → Fin 11 :=
  ![![1,5,6,7,8,9,10], ![2,5,8,9,6,7,10],
    ![3,6,8,10,5,7,9], ![4,7,9,10,5,6,8]]

theorem upperIndex_injective (i : Fin 4) : Injective (upperIndex i) := by
  fin_cases i <;> decide

theorem upperCompletion_inputs (S : Face8System K) (i : Fin 4) :
    upperCompletion S i ∘ upperIndex i = genericUpperInput S i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperCompletion, upperIndex, privateCoord, genericUpperInput, upperLow,
      Initial.upperFaceS, initialOfCoords, face]

/-- The three Möbius substitutions preserve the generated field. -/
theorem upperCompletion_generate [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) :
    IntermediateField.adjoin K (Set.range (upperCompletion S i)) = ⊤ := by
  let L := IntermediateField.adjoin K (Set.range (upperCompletion S i))
  have hm (j : Fin 11) : upperCompletion S i j ∈ L :=
    IntermediateField.subset_adjoin K _ (Set.mem_range_self j)
  have hprivate (k : Fin 3) : genericCoords (K := K) (privateCoord i k) ∈ L := by
    have he : genericLowerRoot S (upperLow i k) (privateSlot i k).castSucc =
        genericCoords (privateCoord i k) := by
      simp only [genericLowerRoot, lowerFace_coords, inputFace_castSucc,
        update_eight_castSucc, comp_apply, lowerIndex_private]
    rw [← he]
    apply corner_mem_of_root L (S.lower (upperLow i k)) _ _
      (genericLowerRoot_spec hc _) (genericLowerRoot_partial_ne_zero hc _ _)
    intro j
    refine Fin.lastCases ?_ (fun v ↦ ?_) j
    · intro _
      simpa only [genericLowerRoot, update_eight_last, ← upperCompletion_private S i k] using
        hm (privateCoord i k)
    · intro hj
      have hv : v ≠ privateSlot i k := by
        intro hv
        exact hj (congrArg Fin.castSucc hv)
      have hx := hm (lowerIndex (upperLow i k) v)
      rw [upperCompletion_other S i _ (lowerIndex_other_private i k v hv)] at hx
      simpa only [genericLowerRoot, lowerFace_coords, inputFace_castSucc,
        update_eight_castSucc, comp_apply] using hx
  apply genericCoords_generate L
  intro j
  by_cases hj : ∃ k, j = privateCoord i k
  · obtain ⟨k, rfl⟩ := hj
    exact hprivate k
  · have hn : ∀ k, j ≠ privateCoord i k := by simpa only [not_exists] using hj
    simpa only [upperCompletion_other S i j hn] using hm j

/-- P2: every upper face has seven algebraically independent entering values. -/
theorem upperInputs_algebraicIndependent [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) : AlgebraicIndependent K (genericUpperInput S i) := by
  rw [← upperCompletion_inputs]
  exact (generators_algebraicIndependent _ (upperCompletion_generate hc i)).comp _
    (upperIndex_injective i)

theorem faceLift_boolVec {A : Type*} [Field A] [Algebra K A]
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (T : Finset (Fin 8)) :
    faceLift Q (boolVec T : Fin 8 → A) = algebraMap K A (Q (boolVec T)) := by
  have h := faceLift_map (Algebra.ofId K A) Q (boolVec T)
  have hb : (fun i ↦ (Algebra.ofId K A) (boolVec T i)) = (boolVec T : Fin 8 → A) := by
    ext i
    simp [boolVec]
  rw [hb, faceLift_self hQ] at h
  exact h.symm

theorem homog_faceLift {L A : Type*} [Field L] [CommRing A]
    [Algebra K L] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (n d : Fin 8 → A) :
    homog (faceLift (A := L) Q) n d = homog Q n d := by
  simp only [homog, faceLift_boolVec hQ, ← IsScalarTower.algebraMap_apply]

theorem map_homog {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (g : A →ₐ[K] B)
    (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) :
    g (homog Q n d) = homog Q (fun i ↦ g (n i)) (fun i ↦ g (d i)) := by
  simp [homog, map_sum, map_prod]

theorem map_lowerVec {L : Type*} [Field L] [Algebra K L]
    (c : MvPolynomial (Fin 11) K) (ℓ : Fin 4) :
    (fun j ↦ map (algebraMap K L) (lowerVec c ℓ j)) =
      lowerVec (map (algebraMap K L) c) ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec]

set_option maxRecDepth 2048 in
theorem map_lowerBS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (ℓ : Fin 4) :
    map (algebraMap K L) (lowerBS S ℓ) = lowerBS (systemLift S) ℓ := by
  change (mapAlgHom (Algebra.ofId K L)) (homog (S.lower ℓ) (lowerVec 0 ℓ) 1) = _
  rw [map_homog]
  simp only [Pi.one_apply, map_one, mapAlgHom_apply, Algebra.toRingHom_ofId]
  rw [map_lowerVec, map_zero]
  exact (homog_faceLift (L := L) (hS.1 ℓ) _ _).symm

set_option maxRecDepth 2048 in
theorem map_lowerAS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (ℓ : Fin 4) :
    map (algebraMap K L) (lowerAS S ℓ) = lowerAS (systemLift S) ℓ := by
  simp only [lowerAS, map_sub, map_lowerBS hS]
  congr 1
  change (mapAlgHom (Algebra.ofId K L)) (homog (S.lower ℓ) (lowerVec 1 ℓ) 1) = _
  rw [map_homog]
  simp only [Pi.one_apply, map_one, mapAlgHom_apply, Algebra.toRingHom_ofId]
  rw [map_lowerVec, map_one]
  exact (homog_faceLift (L := L) (hS.1 ℓ) _ _).symm

theorem map_upperNS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    (fun j ↦ map (algebraMap K L) (upperNS S c i j)) =
      upperNS (systemLift S) (map (algebraMap K L) c) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNS, map_lowerBS hS]

theorem map_upperDS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    (fun j ↦ map (algebraMap K L) (upperDS S c i j)) =
      upperDS (systemLift S) (map (algebraMap K L) c) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDS, map_lowerAS hS]

theorem map_upperBS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (i : Fin 4) :
    map (algebraMap K L) (upperBS S i) = upperBS (systemLift S) i := by
  change (mapAlgHom (Algebra.ofId K L)) (homog (S.upper i) (upperNS S 0 i) (upperDS S 1 i)) = _
  rw [map_homog]
  change homog (S.upper i) (fun j ↦ map (algebraMap K L) (upperNS S 0 i j))
    (fun j ↦ map (algebraMap K L) (upperDS S 1 i j)) = _
  rw [map_upperNS hS, map_upperDS hS, map_zero, map_one]
  exact (homog_faceLift (L := L) (hS.2 i) _ _).symm

theorem map_upperAS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (i : Fin 4) :
    map (algebraMap K L) (upperAS S i) = upperAS (systemLift S) i := by
  change (mapAlgHom (Algebra.ofId K L)) (homog (S.upper i) (upperNS S 1 i) (upperDS S 0 i)) = _
  rw [map_homog]
  change homog (S.upper i) (fun j ↦ map (algebraMap K L) (upperNS S 1 i j))
    (fun j ↦ map (algebraMap K L) (upperDS S 0 i j)) = _
  rw [map_upperNS hS, map_upperDS hS, map_one, map_zero]
  exact (homog_faceLift (L := L) (hS.2 i) _ _).symm

theorem map_regPolyS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) :
    map (algebraMap K L) (regPolyS S) = regPolyS (systemLift S) := by
  simp only [regPolyS, map_mul, map_prod, map_lowerAS hS, map_upperAS hS]

theorem map_crossPolyS {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (i j : Fin 4) :
    map (algebraMap K L) (crossPolyS S i j) = crossPolyS (systemLift S) i j := by
  simp only [crossPolyS, map_sub, map_mul, map_upperBS hS, map_upperAS hS]

/-- Regularity certificates may be evaluated in any coefficient field extension. -/
theorem aeval_regPolyS_ne_zero_iff {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) (z : Fin 11 → L) :
    aeval z (regPolyS S) ≠ 0 ↔ (initialOfCoords z).EightSlopeRegularS (systemLift S) := by
  rw [← eval_regPolyS_ne_zero_iff (systemLift_multiAffine S) z, ← map_regPolyS hS,
    eval_map, aeval_def]

/-- Cross certificates may be evaluated in any coefficient field extension. -/
theorem agreeS_iff_cross_aeval {L : Type*} [Field L] [Algebra K L]
    {S : Face8System K} (hS : S.MultiAffine) {z : Fin 11 → L}
    (hz : aeval z (regPolyS S) ≠ 0) :
    (initialOfCoords z).AgreeS (systemLift S) ↔
      aeval z (crossPolyS S 0 1) = 0 ∧ aeval z (crossPolyS S 0 2) = 0 ∧
        aeval z (crossPolyS S 0 3) = 0 := by
  have hr : eval z (regPolyS (systemLift S)) ≠ 0 := by
    simpa only [← map_regPolyS hS, eval_map, ← aeval_def] using hz
  rw [agreeS_iff_cross_eval (systemLift_multiAffine S) hr]
  simp only [← map_crossPolyS hS, eval_map, ← aeval_def]

theorem revF_update {A : Type*} (f : Fin 8 → A) (i : Fin 8) (a : A) :
    revF (update f i a) = update (revF f) (Fin.rev i) a := by
  ext j
  have he : Fin.rev j = i ↔ j = Fin.rev i := by
    constructor <;> intro h <;> simpa using congrArg Fin.rev h
  simp only [revF, update_apply, he]

theorem slope_reverse {A : Type*} [Field A] (Q : (Fin 8 → A) → A) (f : Fin 8 → A) :
    slope (fun f ↦ Q (revF f)) f = slotPartial Q 0 (revF f) := by
  simp only [slope, revF_update, slotPartial]
  rfl

@[simp] theorem slotPartial_update_self {A : Type*} [Field A]
    (Q : (Fin 8 → A) → A) (v : Fin 8) (f : Fin 8 → A) (a : A) :
    slotPartial Q v (update f v a) = slotPartial Q v f := by simp [slotPartial]

theorem faceLift_reverse [Infinite K] {A : Type*} [Field A] [Algebra K A]
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (f : Fin 8 → A) :
    faceLift (fun f ↦ Q (revF f)) f = faceLift Q (revF f) := by
  have he : faceLift (fun f ↦ Q (revF f)) (X (R := K)) =
      faceLift Q (revF X) := by
    apply MvPolynomial.funext
    intro t
    change (aeval t) _ = (aeval t) _
    simp only [faceLift_map, revF, aeval_X, faceLift_self hQ]
    exact faceLift_self (multiAffine_reverse hQ) t
  have h := congrArg (aeval f) he
  simp only [faceLift_map, revF, aeval_X] at h
  exact h

theorem systemLift_tau [Infinite K] {A : Type*} [Field A] [Algebra K A]
    {S : Face8System K} (hS : S.MultiAffine) :
    systemLift (A := A) (tau S) = tau (systemLift S) := by
  exact congrArg₂ FaceSystem.mk
    (funext fun ℓ ↦ funext fun f ↦ faceLift_reverse (hS.2 (oppFace ℓ)) f)
    (funext fun i ↦ funext fun f ↦ faceLift_reverse (hS.1 (oppFace i)) f)

theorem upperFaceS_inputFace {A : Type*} [Field A]
    (S : Face8System A) (v : Initial A) (i : Fin 4) :
    v.upperFaceS S i = inputFace (fun j ↦ v.upperFaceS S i j.castSucc) := by
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

theorem genericRegular [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) :
    (initialOfCoords (genericCoords (K := K))).EightSlopeRegularS (systemLift S) := by
  refine ⟨genericLower_slope_ne_zero hc, fun i ↦ ?_⟩
  rw [upperFaceS_inputFace]
  exact independent_slope_ne_zero (hc.2 i).multiAffine (hc.2 i).slope_ne_zero
    (upperInputs_algebraicIndependent hc i)

/-- Regularity of class systems is automatic, independently of agreement. -/
theorem regPolyS_ne_zero_of_hasClasses [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) : regPolyS S ≠ 0 := by
  have h := (aeval_regPolyS_ne_zero_iff hc.multiAffine (genericCoords (K := K))).mpr
    (genericRegular hc)
  intro hz
  exact h (by rw [hz, map_zero])

theorem genericAgree [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) :
    (initialOfCoords (genericCoords (K := K))).AgreeS (systemLift S) := by
  have hr := (aeval_regPolyS_ne_zero_iff hc.multiAffine (genericCoords (K := K))).mpr
    (genericRegular hc)
  rw [agreeS_iff_cross_aeval hc.multiAffine hr]
  simp only [crossPolyS_eq_zero hc.multiAffine h, map_zero, and_self]

/-- Complete every upper facet with the common generic top. -/
def genericUpperRoot (S : Face8System K) (i : Fin 4) : Fin 8 → GenericField K :=
  update ((initialOfCoords (genericCoords (K := K))).upperFaceS (systemLift S) i) 7
    ((initialOfCoords (genericCoords (K := K))).topS (systemLift S) 0)

theorem genericUpperRoot_spec [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (i : Fin 4) :
    (systemLift S).upper i (genericUpperRoot S i) = 0 := by
  apply (solve_spec ((systemLift_multiAffine S).2 i) _ ((genericRegular hc).2 i) _).mpr
  have ha := genericAgree hc h
  fin_cases i
  · rfl
  · exact ha.1
  · exact ha.2.1
  · exact ha.2.2

theorem genericUpperRoot_partial_zero_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (i : Fin 4) :
    slotPartial ((systemLift S).upper i) 0 (genericUpperRoot S i) ≠ 0 := by
  have hW := independent_W_ne_zero (hc.2 i).multiAffine 0 (hc.2 i).W07_ne_zero
    (upperInputs_algebraicIndependent hc i)
  have hf : inputFace (genericUpperInput S i) =
      (initialOfCoords (genericCoords (K := K))).upperFaceS (systemLift S) i :=
    (upperFaceS_inputFace _ _ _).symm
  rw [hf] at hW
  have he : faceW07 ((systemLift S).upper i) (genericUpperRoot S i) ≠ 0 := by
    intro hz
    apply hW
    have heq := faceW_update_last ((systemLift S).upper i) (0 : Fin 7)
      ((initialOfCoords (genericCoords (K := K))).upperFaceS (systemLift S) i)
      ((initialOfCoords (genericCoords (K := K))).topS (systemLift S) 0)
    exact heq.symm.trans hz
  rw [faceW07_eq ((systemLift_multiAffine S).2 i), genericUpperRoot_spec hc h i,
    zero_mul, sub_zero] at he
  exact left_ne_zero_of_mul he

/-- The eleven complemented initial vertices: top, four triples, six pairs. -/
def genericTopData (S : Face8System K) : Fin 11 → GenericField K :=
  let v := initialOfCoords (genericCoords (K := K))
  let y := v.lowerSolveS (systemLift S)
  ![v.topS (systemLift S) 0, y 3, y 2, y 1, y 0,
    genericCoords 10, genericCoords 9, genericCoords 8,
    genericCoords 7, genericCoords 6, genericCoords 5]

/-- Coordinate of the singleton in normal direction `i`. -/
def singleIndex : Fin 4 → Fin 11 := ![1,2,3,4]

theorem antipodal_lower_root_shape (S : Face8System K) (ℓ : Fin 4) :
    revF (update ((initialOfCoords (genericTopData S)).lowerFace ℓ) 7
      (genericCoords (singleIndex (oppFace ℓ)))) = genericUpperRoot S (oppFace ℓ) := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> rfl

theorem antipodal_lower_input_shape (S : Face8System K) (ℓ : Fin 4) :
    revF ((initialOfCoords (genericTopData S)).lowerFace ℓ) =
      update (genericUpperRoot S (oppFace ℓ)) 0 0 := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> rfl

theorem backwardLower_slope_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (ℓ : Fin 4) :
    slope ((tau (systemLift S)).lower ℓ) ((initialOfCoords (genericTopData S)).lowerFace ℓ) ≠ 0 := by
  change slope (fun f ↦ (systemLift S).upper (oppFace ℓ) (revF f)) _ ≠ 0
  rw [slope_reverse, antipodal_lower_input_shape, slotPartial_update_self]
  exact genericUpperRoot_partial_zero_ne_zero hc h _

/-- Backward lower evolution recovers the original singletons. -/
theorem backwardLower_solve [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (ℓ : Fin 4) :
    (initialOfCoords (genericTopData S)).lowerSolveS (tau (systemLift S)) ℓ =
      genericCoords (singleIndex (oppFace ℓ)) := by
  symm
  apply (solve_spec ((tau_multiAffine (systemLift_multiAffine S)).1 ℓ) _
    (backwardLower_slope_ne_zero hc h ℓ) _).mp
  change (systemLift S).upper (oppFace ℓ) (revF _) = 0
  rw [antipodal_lower_root_shape]
  exact genericUpperRoot_spec hc h _

theorem antipodal_upper_root_shape [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (i : Fin 4) :
    revF (update ((initialOfCoords (genericTopData S)).upperFaceS (tau (systemLift S)) i) 7
      (genericCoords 0)) = genericLowerRoot S (oppFace i) := by
  simp only [Initial.upperFaceS, backwardLower_solve hc h]
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

theorem antipodal_upper_input_shape [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (i : Fin 4) :
    revF ((initialOfCoords (genericTopData S)).upperFaceS (tau (systemLift S)) i) =
      update (genericLowerRoot S (oppFace i)) 0 0 := by
  simp only [Initial.upperFaceS, backwardLower_solve hc h]
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

theorem backwardUpper_slope_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (i : Fin 4) :
    slope ((tau (systemLift S)).upper i)
      ((initialOfCoords (genericTopData S)).upperFaceS (tau (systemLift S)) i) ≠ 0 := by
  change slope (fun f ↦ (systemLift S).lower (oppFace i) (revF f)) _ ≠ 0
  rw [slope_reverse, antipodal_upper_input_shape hc h, slotPartial_update_self]
  exact genericLowerRoot_partial_ne_zero hc _ 0

/-- Every backward upper face returns the original base vertex. -/
theorem backwardUpper_solve [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (i : Fin 4) :
    (initialOfCoords (genericTopData S)).topS (tau (systemLift S)) i = genericCoords 0 := by
  symm
  apply (solve_spec ((tau_multiAffine (systemLift_multiAffine S)).2 i) _
    (backwardUpper_slope_ne_zero hc h i) _).mp
  change (systemLift S).lower (oppFace i) (revF _) = 0
  rw [antipodal_upper_root_shape hc h]
  exact genericLowerRoot_spec hc _

theorem backwardRegular [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) :
    (initialOfCoords (genericTopData S)).EightSlopeRegularS (tau (systemLift S)) :=
  ⟨backwardLower_slope_ne_zero hc h, backwardUpper_slope_ne_zero hc h⟩

theorem backwardAgree [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) :
    (initialOfCoords (genericTopData S)).AgreeS (tau (systemLift S)) := by
  simp only [Initial.AgreeS, backwardUpper_solve hc h, and_self]

theorem solve_faceLift_mem {A : Type*} [Field A] [Algebra K A]
    (L : IntermediateField K A) (Q : (Fin 8 → K) → K) (f : Fin 8 → A)
    (hf : ∀ j, f j ∈ L) : solve (faceLift Q) f ∈ L := by
  have hu (a : K) : faceLift Q (update f 7 (algebraMap K A a)) ∈ L := by
    apply faceLift_mem
    intro j
    by_cases hj : j = 7
    · subst j
      simp [L.algebraMap_mem a]
    · simpa only [update_of_ne hj] using hf j
  exact L.div_mem (L.neg_mem (by simpa using hu 0))
    (L.sub_mem (by simpa using hu 1) (by simpa using hu 0))

theorem lowerFace_mem {A : Type*} [Field A] [Algebra K A]
    (L : IntermediateField K A) (t : Fin 11 → A) (ht : ∀ j, t j ∈ L) (ℓ : Fin 4) :
    ∀ j, (initialOfCoords t).lowerFace ℓ j ∈ L := by
  rw [lowerFace_coords]
  intro j
  refine Fin.lastCases ?_ (fun v ↦ ?_) j
  · exact L.zero_mem
  · simpa only [inputFace_castSucc, comp_apply] using ht (lowerIndex ℓ v)

theorem upperFaceS_mem {A : Type*} [Field A] [Algebra K A]
    (L : IntermediateField K A) (S : Face8System A) (t : Fin 11 → A)
    (ht : ∀ j, t j ∈ L) (hy : ∀ ℓ, (initialOfCoords t).lowerSolveS S ℓ ∈ L) (i : Fin 4) :
    ∀ j, (initialOfCoords t).upperFaceS S i j ∈ L := by
  fin_cases i <;> intro j <;> fin_cases j <;>
    first | exact L.zero_mem | exact ht _ | exact hy _

/-- Backward rational evolution shows that the top data generate the original field. -/
theorem genericTopData_generate [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) :
    IntermediateField.adjoin K (Set.range (genericTopData S)) = ⊤ := by
  let L := IntermediateField.adjoin K (Set.range (genericTopData S))
  have ht (j : Fin 11) : genericTopData S j ∈ L :=
    IntermediateField.subset_adjoin K _ (Set.mem_range_self j)
  have hb (ℓ : Fin 4) :
      (initialOfCoords (genericTopData S)).lowerSolveS (tau (systemLift S)) ℓ ∈ L := by
    rw [← systemLift_tau hc.multiAffine]
    exact solve_faceLift_mem L ((tau S).lower ℓ) _ (lowerFace_mem L _ ht ℓ)
  have hs (i : Fin 4) : genericCoords (singleIndex i) ∈ L := by
    simpa only [backwardLower_solve hc h, oppFace_oppFace] using hb (oppFace i)
  have hzero : genericCoords (K := K) 0 ∈ L := by
    rw [← backwardUpper_solve hc h 0]
    have hm := upperFaceS_mem L (tau (systemLift S)) _ ht hb 0
    rw [← systemLift_tau hc.multiAffine] at hm ⊢
    exact solve_faceLift_mem L ((tau S).upper 0) _ hm
  apply genericCoords_generate L
  intro j
  fin_cases j
  · exact hzero
  · exact hs 0
  · exact hs 1
  · exact hs 2
  · exact hs 3
  · exact ht 10
  · exact ht 9
  · exact ht 8
  · exact ht 7
  · exact ht 6
  · exact ht 5

/-- Eleven top generators of a field of transcendence degree eleven are independent. -/
theorem genericTopData_algebraicIndependent [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) :
    AlgebraicIndependent K (genericTopData S) :=
  generators_algebraicIndependent _ (genericTopData_generate hc h)

/-- The antipodal regularity polynomial is nonzero for every class system. -/
theorem tau_regPolyS_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) : regPolyS (tau S) ≠ 0 :=
  regPolyS_ne_zero_of_hasClasses (hasClasses_tau hc)

/-- P3: generic agreement is preserved by vertex complementation. -/
theorem genericAgreeS_tau [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) : GenericAgreeS (tau S) := by
  have hr : aeval (genericTopData S) (regPolyS (tau S)) ≠ 0 := by
    apply (aeval_regPolyS_ne_zero_iff (tau_multiAffine hc.multiAffine) _).mpr
    rw [systemLift_tau hc.multiAffine]
    exact backwardRegular hc h
  have ha : (initialOfCoords (genericTopData S)).AgreeS (systemLift (tau S)) := by
    rw [systemLift_tau hc.multiAffine]
    exact backwardAgree hc h
  have hcross := (agreeS_iff_cross_aeval (tau_multiAffine hc.multiAffine) hr).mp ha
  have ht := genericTopData_algebraicIndependent hc h
  exact (genericAgreeS_iff (tau_multiAffine hc.multiAffine)).mpr
    ⟨tau_regPolyS_ne_zero hc, ht.eq_zero_of_aeval_eq_zero _ hcross.1,
      ht.eq_zero_of_aeval_eq_zero _ hcross.2.1, ht.eq_zero_of_aeval_eq_zero _ hcross.2.2⟩

/-- Antipodal duality is an equivalence on class systems. -/
theorem genericAgreeS_tau_iff [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) : GenericAgreeS (tau S) ↔ GenericAgreeS S := by
  constructor
  · intro h
    simpa only [tau_tau] using genericAgreeS_tau (hasClasses_tau hc) h
  · exact genericAgreeS_tau hc

end

end IntegrableSystems.CubeType.O2Face
