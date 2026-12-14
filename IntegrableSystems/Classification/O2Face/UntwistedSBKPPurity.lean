module

public import IntegrableSystems.Classification.O2Face.AntipodalDuality
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-!
# Schwarzian BKP divisor calculations

The pole and zero divisors have rational charts. Coincidence slices of the
four free coordinates factor the opposite Schwarzian slope into three factors.

The three-Schwarzian-bystander case of (SC-S) is included. The general mixed
case, (S-A), (S-N), and the global purity theorems are not yet proved here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param
open IntegrableSystems.CubeType.QuarticBinomials

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K : Type*} [Field K]

/-- Scalar closures introduce no further Schwarzian equations. -/
theorem ClassForm.sbkp_iff {Q : (Fin 8 → K) → K} :
    ClassForm .sbkp Q ↔ ∃ μ : K, μ ≠ 0 ∧ Q = fun f ↦ μ * schwarzianBKP f := by
  constructor
  · intro h
    generalize hc : FaceClass.sbkp = c at h
    induction h with
    | sbkp μ hμ => exact ⟨μ, hμ, rfl⟩
    | scale h μ hμ ih =>
        obtain ⟨ν, hν, rfl⟩ := ih hc
        exact ⟨μ * ν, mul_ne_zero hμ hν, funext fun _ ↦ (mul_assoc _ _ _).symm⟩
    | _ => cases hc
  · rintro ⟨μ, hμ, rfl⟩
    exact .sbkp μ hμ

/-- Cubic defining the Schwarzian pole divisor, over any coefficient ring. -/
def sbkpPole {A : Type*} [CommRing A] (f : Fin 7 → A) : A :=
  -(f 1 - f 3) * (f 5 - f 4) * (f 6 - f 0) -
    (f 0 - f 5) * (f 4 - f 6) * (f 3 - f 2)

/-- Quartic defining the Schwarzian zero divisor. -/
def sbkpZero {A : Type*} [CommRing A] (f : Fin 7 → A) : A :=
  (f 1 - f 3) * f 2 * (f 5 - f 4) * (f 6 - f 0) +
    (f 0 - f 5) * (f 4 - f 6) * (f 3 - f 2) * f 1

theorem sbkpPole_eq_slope (f : Fin 8 → K) :
    sbkpPole (fun j ↦ f j.castSucc) = slope schwarzianBKP f := by
  simp [sbkpPole, slope, schwarzianBKP, update]
  ring

theorem sbkpZero_eq_const (f : Fin 8 → K) :
    sbkpZero (fun j ↦ f j.castSucc) = faceConst schwarzianBKP f := by
  simp [sbkpZero, faceConst, schwarzianBKP, update]

/-- First coincidence slice, isolating the bystander at slot six. -/
theorem sbkpPole_slice₃ {A : Type*} [CommRing A] (x a t u v w : A) :
    sbkpPole ![x,a,t,t,u,v,w] = -(x-w)*(a-t)*(u-v) := by
  simp only [sbkpPole, Matrix.cons_val]
  ring

/-- Second coincidence slice, isolating the bystander at slot five. -/
theorem sbkpPole_slice₂ {A : Type*} [CommRing A] (x a b u v w : A) :
    sbkpPole ![x,a,b,a,u,v,w] = -(x-v)*(a-b)*(u-w) := by
  simp only [sbkpPole, Matrix.cons_val]
  ring

/-- Third coincidence slice, isolating the bystander at slot four. -/
theorem sbkpPole_slice₁ {A : Type*} [CommRing A] (x a t u v w : A) :
    sbkpPole ![x,a,a,t,u,v,w] = (x-u)*(a-t)*(v-w) := by
  simp only [sbkpPole, Matrix.cons_val]
  ring

/-- A polynomial identity between rational expressions remains an identity at
every specialization where their common denominator is nonzero. -/
theorem rational_specialization {σ ι : Type*} [DecidableEq σ]
    (D : MvPolynomial σ K) (hD : D ≠ 0) (N : ι → MvPolynomial σ K)
    (P : MvPolynomial ι K) {L : Type*} [Field L] [Algebra K L]
    (q : σ → L) (hq : aeval q D ≠ 0)
    (h : aeval (fun i ↦ algebraMap (MvPolynomial σ K)
      (FractionRing (MvPolynomial σ K)) (N i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) D) P = 0) :
    aeval (fun i ↦ aeval q (N i) / aeval q D) P = 0 := by
  let R := MvPolynomial σ K
  let T := Localization.Away D
  let F := FractionRing R
  let m : R →+* F := algebraMap R F
  have hm : Injective m := IsFractionRing.injective R F
  have hmD : m D ≠ 0 := fun hz ↦ hD (hm (hz.trans (map_zero m).symm))
  let g : T →+* F := IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hmD)
  let e : T →+* L := IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hq)
  have hTD : Submonoid.powers D ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hD)
  have hg : Injective g := by
    apply (IsLocalization.lift_injective_iff _).mpr
    intro x y
    exact (IsLocalization.injective T hTD).eq_iff.trans hm.eq_iff.symm
  let n : ι → T := fun i ↦ algebraMap R T (N i) * IsLocalization.Away.invSelf D
  have hi (f : T →+* L) (r : R →+* L)
      (hf : ∀ a, f (algebraMap R T a) = r a) :
      f (IsLocalization.Away.invSelf D) = (r D)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have ht := congrArg f (IsLocalization.Away.mul_invSelf (S := T) D)
    rw [map_mul, map_one, hf D] at ht
    exact ht
  have hgi : g (IsLocalization.Away.invSelf D) = (m D)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [g, m, mul_comm] using congrArg g
      (IsLocalization.Away.mul_invSelf (S := T) D)
  have hz : eval₂Hom (algebraMap K T) n P = 0 := by
    apply hg
    have hh := h
    change eval₂Hom (algebraMap K F) (fun i ↦ m (N i) / m D) P = 0 at hh
    have hgc : g.comp (algebraMap K T) = algebraMap K F := by
      ext a
      change g (algebraMap R T (algebraMap K R a)) = _
      rw [show g (algebraMap R T (algebraMap K R a)) = m (algebraMap K R a) from
        IsLocalization.Away.lift_eq D _ _]
      exact (IsScalarTower.algebraMap_apply K R F a).symm
    simpa only [map_zero, map_eval₂Hom, n, map_mul, hgc, hgi, div_eq_mul_inv,
      show ∀ a, g (algebraMap R T a) = m a from fun a ↦
        IsLocalization.Away.lift_eq D _ a] using hh
  have hh := congrArg e hz
  have hei := hi e (aeval q).toRingHom (fun _ ↦ IsLocalization.Away.lift_eq _ _ _)
  change e (IsLocalization.Away.invSelf D) = (aeval q D)⁻¹ at hei
  have hec : e.comp (algebraMap K T) = algebraMap K L := by
    ext a
    change e (algebraMap R T (algebraMap K R a)) = _
    rw [show e (algebraMap R T (algebraMap K R a)) = aeval q (algebraMap K R a) from
      IsLocalization.Away.lift_eq D _ _]
    exact (aeval q).commutes a
  change eval₂Hom (algebraMap K L) (fun i ↦ aeval q (N i) / aeval q D) P = 0
  simpa only [map_zero, map_eval₂Hom, n, map_mul, hec, hei, div_eq_mul_inv,
    show ∀ a, e (algebraMap R T a) = aeval q a from fun a ↦
      IsLocalization.Away.lift_eq D _ a] using hh

/-- Select the zero divisor or the pole divisor. -/
def sbkpDivisor {A : Type*} [CommRing A] (zero : Bool) (f : Fin 7 → A) : A :=
  if zero then sbkpZero f else sbkpPole f

def sbkpDivisorCoeff {A : Type*} [CommRing A] (zero : Bool) (v : Fin 7)
    (f : Fin 7 → A) : A :=
  sbkpDivisor zero (update f v 1) - sbkpDivisor zero (update f v 0)

def sbkpDivisorBase {A : Type*} [CommRing A] (zero : Bool) (v : Fin 7)
    (f : Fin 7 → A) : A := sbkpDivisor zero (update f v 0)

/-- Both divisors are affine in every one of their seven coordinates. -/
theorem sbkpDivisor_affine {A : Type*} [CommRing A] (zero : Bool) (v : Fin 7)
    (f : Fin 7 → A) (t : A) :
    sbkpDivisor zero (update f v t) =
      sbkpDivisorCoeff zero v f * t + sbkpDivisorBase zero v f := by
  cases zero <;> fin_cases v <;>
    simp [sbkpDivisorCoeff, sbkpDivisorBase, sbkpDivisor, sbkpPole, sbkpZero, update] <;>
    ring

theorem map_sbkpDivisor {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (zero : Bool) (f : Fin 7 → A) :
    g (sbkpDivisor zero f) = sbkpDivisor zero (g ∘ f) := by
  cases zero <;> simp [sbkpDivisor, sbkpPole, sbkpZero]

theorem map_sbkpDivisorCoeff {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (zero : Bool) (v : Fin 7) (f : Fin 7 → A) :
    g (sbkpDivisorCoeff zero v f) = sbkpDivisorCoeff zero v (g ∘ f) := by
  have hu (t : A) : g ∘ update f v t = update (g ∘ f) v (g t) := by
    ext j
    by_cases hj : j = v <;> simp [hj]
  simp only [sbkpDivisorCoeff, map_sub, map_sbkpDivisor, hu, map_one, map_zero]

theorem map_sbkpDivisorBase {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (zero : Bool) (v : Fin 7) (f : Fin 7 → A) :
    g (sbkpDivisorBase zero v f) = sbkpDivisorBase zero v (g ∘ f) := by
  have hu : g ∘ update f v 0 = update (g ∘ f) v 0 := by
    ext j
    by_cases hj : j = v <;> simp [hj]
  simp only [sbkpDivisorBase, map_sbkpDivisor, hu]

/-- Assemble the seven coordinates of a lower facet and the four coordinates
carrying its normal into global coordinate order. -/
def sbkpEmbed {A : Type*} (l : Fin 4) (f : Fin 7 → A) (r : Fin 4 → A) : Fin 11 → A :=
  ![![f 0,r 0,f 1,f 2,f 3,r 1,r 2,r 3,f 4,f 5,f 6],
    ![f 0,f 1,r 0,f 2,f 3,r 1,f 4,f 5,r 2,r 3,f 6],
    ![f 0,f 1,f 2,r 0,f 3,f 4,r 1,f 5,r 2,f 6,r 3],
    ![f 0,f 1,f 2,f 3,r 0,f 4,f 5,r 1,f 6,r 2,r 3]] l

theorem sbkpEmbed_lower {A : Type*} (l : Fin 4) (f : Fin 7 → A) (r : Fin 4 → A) :
    sbkpEmbed l f r ∘ lowerIndex (oppFace l) = f := by
  fin_cases l <;> ext j <;> fin_cases j <;> rfl

/-- One smooth rational point on each divisor, common to all seven charts. -/
def sbkpDivisorWitness (zero : Bool) : Fin 7 → K :=
  if zero then ![-17/4,7,2,4,2,7,1] else ![5/2,6,1,4,1,2,7]

theorem sbkpDivisorWitness_spec [CharZero K] (zero : Bool) :
    sbkpDivisor zero (sbkpDivisorWitness (K := K) zero) = 0 ∧
      sbkpDivisor (!zero) (sbkpDivisorWitness (K := K) zero) ≠ 0 ∧
      ∀ v, sbkpDivisorCoeff zero v (sbkpDivisorWitness (K := K) zero) ≠ 0 := by
  cases zero <;> refine ⟨?_, ?_, ?_⟩
  all_goals try { norm_num [sbkpDivisorWitness, sbkpDivisor, sbkpPole, sbkpZero] }
  all_goals
    intro v
    fin_cases v <;>
      norm_num [sbkpDivisorCoeff, sbkpDivisorWitness, sbkpDivisor,
        sbkpPole, sbkpZero, update]

def sbkpChartA (zero : Bool) (l : Fin 4) (v : Fin 7) : MvPolynomial (Fin 11) K :=
  sbkpDivisorCoeff zero v (X ∘ lowerIndex (oppFace l))

def sbkpChartB (zero : Bool) (l : Fin 4) (v : Fin 7) : MvPolynomial (Fin 11) K :=
  sbkpDivisorBase zero v (X ∘ lowerIndex (oppFace l))

@[simp] theorem aeval_sbkpChartA {L : Type*} [Field L] [Algebra K L]
    (zero : Bool) (l : Fin 4) (v : Fin 7) (q : Fin 11 → L) :
    aeval q (sbkpChartA (K := K) zero l v) =
      sbkpDivisorCoeff zero v (q ∘ lowerIndex (oppFace l)) := by
  exact (map_sbkpDivisorCoeff (aeval q).toRingHom zero v
    (X ∘ lowerIndex (oppFace l))).trans (congrArg (sbkpDivisorCoeff zero v)
      (by ext j; exact aeval_X (R := K) q (lowerIndex (oppFace l) j)))

@[simp] theorem aeval_sbkpChartB {L : Type*} [Field L] [Algebra K L]
    (zero : Bool) (l : Fin 4) (v : Fin 7) (q : Fin 11 → L) :
    aeval q (sbkpChartB (K := K) zero l v) =
      sbkpDivisorBase zero v (q ∘ lowerIndex (oppFace l)) := by
  exact (map_sbkpDivisorBase (aeval q).toRingHom zero v
    (X ∘ lowerIndex (oppFace l))).trans (congrArg (sbkpDivisorBase zero v)
      (by ext j; exact aeval_X (R := K) q (lowerIndex (oppFace l) j)))

theorem sbkpChartA_ne_zero [CharZero K] (zero : Bool) (l : Fin 4) (v : Fin 7) :
    sbkpChartA (K := K) zero l v ≠ 0 := by
  intro h
  have he := congrArg (aeval (sbkpEmbed l (sbkpDivisorWitness (K := K) zero)
    (fun _ ↦ 0))) h
  simp only [aeval_sbkpChartA, sbkpEmbed_lower, map_zero] at he
  exact (sbkpDivisorWitness_spec zero).2.2 v he

/-- The rational chart obtained by eliminating one entering coordinate. -/
def sbkpChart (zero : Bool) (l : Fin 4) (v : Fin 7) : Fin 11 → GenericField K :=
  update genericCoords (lowerIndex (oppFace l) v)
    (-algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (sbkpChartB zero l v) /
      algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (sbkpChartA zero l v))

/-- Every polynomial identity in a divisor chart holds at every point of the
divisor where that chart's coefficient is nonzero. -/
theorem sbkpChart_transfer [CharZero K] (zero : Bool) (l : Fin 4) (v : Fin 7)
    (P : MvPolynomial (Fin 11) K) {L : Type*} [Field L] [Algebra K L]
    (q : Fin 11 → L) (hH : sbkpDivisor zero (q ∘ lowerIndex (oppFace l)) = 0)
    (hA : aeval q (sbkpChartA (K := K) zero l v) ≠ 0)
    (hP : aeval (sbkpChart (K := K) zero l v) P = 0) : aeval q P = 0 := by
  let A := sbkpChartA (K := K) zero l v
  let B := sbkpChartB (K := K) zero l v
  let m := algebraMap (MvPolynomial (Fin 11) K) (GenericField K)
  let w := lowerIndex (oppFace l) v
  let N : Fin 11 → MvPolynomial (Fin 11) K :=
    fun j ↦ if j = w then -B else X j * A
  have hAm : m A ≠ 0 := fun hz ↦ sbkpChartA_ne_zero zero l v
    ((IsFractionRing.injective _ _) (hz.trans (map_zero m).symm))
  have hf := sbkpDivisor_affine zero v (q ∘ lowerIndex (oppFace l))
    ((q ∘ lowerIndex (oppFace l)) v)
  rw [update_eq_self, hH] at hf
  simp only [comp_apply] at hf
  have hqv : -aeval q B / aeval q A = q w := by
    apply (div_eq_iff hA).mpr
    simp only [A, B, aeval_sbkpChartA, aeval_sbkpChartB, w] at *
    linear_combination hf
  have hN : (fun j ↦ m (N j) / m A) = sbkpChart zero l v := by
    ext j
    by_cases hj : j = w
    · simp [N, hj, sbkpChart, w, m, B, A]
    · simp [N, hj, sbkpChart, w, m, A, hAm, div_eq_mul_inv, genericCoords]
  have hNq : (fun j ↦ aeval q (N j) / aeval q A) = q := by
    ext j
    by_cases hj : j = w
    · simpa only [N, hj, ↓reduceIte, map_neg] using hqv
    · simp only [N, hj, ↓reduceIte, map_mul, aeval_X]
      exact mul_div_cancel_right₀ _ hA
  have ht := rational_specialization A (sbkpChartA_ne_zero zero l v) N P q hA
    (by rwa [hN])
  rwa [hNq] at ht

theorem sbkpChartA_map (zero : Bool) (l : Fin 4) (v : Fin 7) :
    algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (sbkpChartA zero l v) =
      sbkpDivisorCoeff zero v (genericCoords ∘ lowerIndex (oppFace l)) :=
  map_sbkpDivisorCoeff (algebraMap _ _) zero v _

theorem sbkpChartB_map (zero : Bool) (l : Fin 4) (v : Fin 7) :
    algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (sbkpChartB zero l v) =
      sbkpDivisorBase zero v (genericCoords ∘ lowerIndex (oppFace l)) :=
  map_sbkpDivisorBase (algebraMap _ _) zero v _

theorem sbkpChartA_map_ne_zero [CharZero K] (zero : Bool) (l : Fin 4) (v : Fin 7) :
    algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (sbkpChartA zero l v) ≠ 0 := by
  intro h
  exact sbkpChartA_ne_zero zero l v
    ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))

theorem sbkpChart_lower_shape (zero : Bool) (l : Fin 4) (v : Fin 7) :
    sbkpChart (K := K) zero l v ∘ lowerIndex (oppFace l) =
      update (genericCoords ∘ lowerIndex (oppFace l)) v
        (-algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (sbkpChartB zero l v) /
          algebraMap (MvPolynomial (Fin 11) K) (GenericField K) (sbkpChartA zero l v)) := by
  ext j
  have hj : lowerIndex (oppFace l) j = lowerIndex (oppFace l) v ↔ j = v :=
    (lowerIndex_injective _).eq_iff
  simp only [sbkpChart, comp_apply, update_apply, hj]

theorem sbkpChart_root [CharZero K] (zero : Bool) (l : Fin 4) (v : Fin 7) :
    sbkpDivisor zero (sbkpChart (K := K) zero l v ∘ lowerIndex (oppFace l)) = 0 := by
  rw [sbkpChart_lower_shape, sbkpDivisor_affine, ← sbkpChartA_map, ← sbkpChartB_map]
  field_simp [sbkpChartA_map_ne_zero zero l v]
  ring

/-- All seven parametrizations meet the same open subset of the divisor. -/
theorem sbkpChart_overlap [CharZero K] (zero : Bool) (l : Fin 4) (v w : Fin 7) :
    aeval (sbkpChart (K := K) zero l v) (sbkpChartA (K := K) zero l w) ≠ 0 := by
  intro h
  have ht := sbkpChart_transfer (K := K) zero l v (sbkpChartA (K := K) zero l w)
    (sbkpEmbed l (sbkpDivisorWitness (K := K) zero) (fun _ ↦ 0))
    (by rw [sbkpEmbed_lower]; exact (sbkpDivisorWitness_spec zero).1)
    (by rw [aeval_sbkpChartA, sbkpEmbed_lower]
        exact (sbkpDivisorWitness_spec zero).2.2 v) h
  rw [aeval_sbkpChartA, sbkpEmbed_lower] at ht
  exact (sbkpDivisorWitness_spec zero).2.2 w ht

/-- A chart retains independence of any coordinates omitting a permissible
elimination variable. This is the chart-switching form of variable support. -/
theorem sbkpChart_independent [CharZero K] {ι : Type*} (zero : Bool) (l : Fin 4)
    (f : ι → Fin 11) (hf : Injective f) (v : Fin 7)
    (hv : ∀ i, f i ≠ lowerIndex (oppFace l) v) :
    AlgebraicIndependent K (sbkpChart (K := K) zero l 0 ∘ f) := by
  rw [algebraicIndependent_iff]
  intro P hP
  have he : aeval (sbkpChart (K := K) zero l 0) (rename f P) = 0 := by
    rwa [aeval_rename]
  have ht := sbkpChart_transfer (K := K) zero l 0 (rename f P)
    (sbkpChart (K := K) zero l v)
    (sbkpChart_root (K := K) zero l v) (sbkpChart_overlap (K := K) zero l v 0) he
  have hh : sbkpChart (K := K) zero l v ∘ f = genericCoords ∘ f := by
    ext j
    exact update_of_ne (hv j) _ _
  rw [aeval_rename, hh] at ht
  exact ((genericCoords_algebraicIndependent (K := K)).comp f hf).eq_zero_of_aeval_eq_zero _ ht

/-- The singleton omitted by another lower facet, in the distinguished facet's
local coordinates. Diagonal entries are unused. -/
def sbkpMissingSingleton : Fin 4 → Fin 4 → Fin 7 :=
  ![![0,1,2,3], ![1,0,2,3], ![1,2,0,3], ![1,2,3,0]]

theorem sbkpMissingSingleton_spec (l m : Fin 4) (hm : m ≠ l) (j : Fin 7) :
    lowerIndex (oppFace m) j ≠ lowerIndex (oppFace l) (sbkpMissingSingleton l m) := by
  fin_cases l <;> fin_cases m <;> fin_cases j <;>
    simp_all [lowerIndex, oppFace, sbkpMissingSingleton]

/-- On either Schwarzian divisor, the inputs of every other lower face remain
algebraically independent, with all its parameters untouched. -/
theorem sbkpChart_other_lower_independent [CharZero K] (zero : Bool)
    (l m : Fin 4) (hm : m ≠ l) :
    AlgebraicIndependent K
      (sbkpChart (K := K) zero l 0 ∘ lowerIndex (oppFace m)) :=
  sbkpChart_independent zero l _ (lowerIndex_injective _) (sbkpMissingSingleton l m)
    (sbkpMissingSingleton_spec l m hm)

/-- Identify the two pair inputs carrying a selected singleton direction.
The six remaining coordinates are independent; the output slot is irrelevant. -/
def sbkpCoincidence {A : Type*} [One A] (k : Fin 3) (f : Fin 6 → A) : Fin 8 → A :=
  ![![f 0,f 1,f 2,f 3,f 4,f 4,f 5,1],
    ![f 0,f 1,f 2,f 3,f 4,f 5,f 4,1],
    ![f 0,f 1,f 2,f 3,f 5,f 4,f 4,1]] k

theorem sbkpCoincidence_one (k : Fin 3) :
    sbkpCoincidence (A := K) k 1 = 1 := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

/-- Only the Schwarzian family loses dependence on the base vertex on its
own coincidence slice. -/
theorem ClassForm.sbkpCoincidence_W_ne_zero {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) (hn : c ≠ .sbkp) (k : Fin 3) :
    (fun f ↦ faceW Q 0 (sbkpCoincidence k f)) ≠ 0 := by
  revert hn
  induction h with
  | lin s p q r d hs hp hq hr =>
      intro _ he
      exact class_lin_W_ne_zero d hs hp hq hr 0 _ (congrFun he 0)
  | miwa a b ha hb =>
      intro _ he
      have ht := congrFun he 1
      simp [sbkpCoincidence_one, class_miwa_W, ha, hb] at ht
  | edge a b d ha hb =>
      intro _ he
      have hu : a * ((1-d)/a) + d = 1 := by field_simp; ring
      have ht := congrFun he ![0,(1-d)/a,0,(1-d)/a,0,0]
      fin_cases k <;> simp [sbkpCoincidence, class_edge_W, hu, ha, hb] at ht
  | binom i κ μ _ hκ hμ =>
      intro _ he
      have ht := congrFun he 1
      rw [sbkpCoincidence_one] at ht
      by_cases hi : (0 : Fin 8) ∈ support i
      · rw [class_binom_W_mem i κ μ 0 hi (by decide)] at ht
        simp [hκ, hμ] at ht
      · rw [class_binom_W_notMem i κ μ 0 hi] at ht
        simp [hκ, hμ] at ht
  | sbkp μ hμ => exact fun hn ↦ (hn rfl).elim
  | scale _ μ hμ ih =>
      intro hn he
      apply ih hn
      funext f
      have ht := congrFun he f
      simpa only [faceW_scale, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff',
        OfNat.ofNat_ne_zero, hμ, false_and, false_or] using ht

def sbkpCoincidenceTarget {A : Type*} (k : Fin 3) (f : Fin 6 → A) : A :=
  ![f 1,f 2,f 3] k

theorem sbkpCoincidence_update_base (k : Fin 3) (f : Fin 6 → K) (t : K) :
    sbkpCoincidence k (update f 0 t) = update (sbkpCoincidence k f) 0 t := by
  fin_cases k <;> ext j <;> fin_cases j <;> simp [sbkpCoincidence, update]

omit [Field K] in
@[simp] theorem sbkpCoincidenceTarget_update_base (k : Fin 3) (f : Fin 6 → K) (t : K) :
    sbkpCoincidenceTarget k (update f 0 t) = sbkpCoincidenceTarget k f := by
  fin_cases k <;> simp [sbkpCoincidenceTarget, update]

/-- A non-Schwarzian bystander cannot return the free singleton identically
on its own coincidence slice. -/
theorem ClassForm.sbkpCoincidence_not_fixed {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) (hn : c ≠ .sbkp) (k : Fin 3) :
    (fun f ↦ Q (update (sbkpCoincidence k f) 7 (sbkpCoincidenceTarget k f))) ≠ 0 := by
  intro he
  apply h.sbkpCoincidence_W_ne_zero hn k
  funext f
  have hz (g : Fin 6 → K) :
      Q (update (sbkpCoincidence k g) 7 (sbkpCoincidenceTarget k g)) = 0 := congrFun he g
  have h₁ := hz (update f 0 1)
  have h₀ := hz (update f 0 0)
  simp only [sbkpCoincidence_update_base, sbkpCoincidenceTarget_update_base] at h₁ h₀
  have hp : slotPartial Q 0
      (update (sbkpCoincidence k f) 7 (sbkpCoincidenceTarget k f)) = 0 := by
    simp only [slotPartial, update_comm (by decide : (7 : Fin 8) ≠ 0), h₁, h₀, sub_self]
  have hw := faceW_eq h.multiAffine (0 : Fin 7)
    (update (sbkpCoincidence k f) 7 (sbkpCoincidenceTarget k f))
  norm_num only [Fin.castSucc_zero] at hw
  rw [hp, hz f, zero_mul, zero_mul, sub_self] at hw
  have hu := faceW_update_last Q (0 : Fin 7) (sbkpCoincidence k f)
    (sbkpCoincidenceTarget k f)
  norm_num only [Fin.castSucc_zero] at hu
  exact hu.symm.trans hw

/-- The converse coincidence identity for Schwarzian faces, including scales. -/
theorem ClassForm.sbkpCoincidence_fixed {Q : (Fin 8 → K) → K}
    (h : ClassForm .sbkp Q) (k : Fin 3) (f : Fin 6 → K) :
    Q (update (sbkpCoincidence k f) 7 (sbkpCoincidenceTarget k f)) = 0 := by
  obtain ⟨μ, hμ, rfl⟩ := ClassForm.sbkp_iff.mp h
  fin_cases k
  · simp [sbkpCoincidence, sbkpCoincidenceTarget, schwarzianBKP, update]
  · simp [sbkpCoincidence, sbkpCoincidenceTarget, schwarzianBKP, update]
  · simp [sbkpCoincidence, sbkpCoincidenceTarget, schwarzianBKP, update, hμ]
    ring

/-- The own-slice fixed-output identity characterizes the Schwarzian class. -/
theorem ClassForm.sbkpCoincidence_fixed_iff {c : FaceClass} {Q : (Fin 8 → K) → K}
    (h : ClassForm c Q) (k : Fin 3) :
    (∀ f, Q (update (sbkpCoincidence k f) 7 (sbkpCoincidenceTarget k f)) = 0) ↔
      c = .sbkp := by
  constructor
  · intro he
    by_contra hn
    exact h.sbkpCoincidence_not_fixed hn k (funext he)
  · rintro rfl
    exact h.sbkpCoincidence_fixed k

/-- Numerical raw coordinates for the three-Schwarzian-bystander case. -/
def sbkpRegularWitness (zero : Bool) (l : Fin 4) : Fin 11 → K :=
  sbkpEmbed l (sbkpDivisorWitness zero)
    (if zero then ![15,10,15,13] else ![9,9,10,3])

theorem sbkpRegularWitness_lower [CharZero K] (zero : Bool) (l : Fin 4) (k : Fin 3) :
    slope schwarzianBKP ((initialOfCoords (sbkpRegularWitness (K := K) zero l)).lowerFace
      (upperLow l k)) ≠ 0 := by
  fin_cases l <;> fin_cases k <;> cases zero <;>
    norm_num [sbkpRegularWitness, sbkpEmbed, sbkpDivisorWitness, initialOfCoords,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, upperLow, face, slope,
      schwarzianBKP, update]

theorem sbkpRegularWitness_upper [CharZero K] (zero : Bool) (l : Fin 4) :
    slope schwarzianBKP ((initialOfCoords (sbkpRegularWitness (K := K) zero l)).upperFaceS
      (FaceSystem.const schwarzianBKP) l) ≠ 0 := by
  fin_cases l <;> cases zero <;>
    norm_num [sbkpRegularWitness, sbkpEmbed, sbkpDivisorWitness, initialOfCoords,
      Initial.upperFaceS, Initial.lowerSolveS, FaceSystem.const,
      Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, slope, solve,
      schwarzianBKP, update]

/-- An independent coordinate is outside the field generated by all the others. -/
theorem sbkpIndependent_not_mem_adjoin {ι L : Type*} [Field L] [Algebra K L]
    {x : ι → L} (hx : AlgebraicIndependent K x) (i : ι) :
    x i ∉ IntermediateField.adjoin K (x '' ({i}ᶜ : Set ι)) := by
  classical
  intro hm
  let E := Algebra.adjoin K (x '' ({i}ᶜ : Set ι))
  have halg : ∀ a ∈ IntermediateField.adjoin K (x '' ({i}ᶜ : Set ι)), IsAlgebraic E a := by
    intro a ha
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha => exact isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin ha⟩ : E)
    | algebraMap a => exact isAlgebraic_algebraMap (algebraMap K E a)
    | add a b _ _ ha hb => exact ha.add hb
    | inv a _ ha => exact ha.inv
    | mul a b _ _ ha hb => exact ha.mul hb
  exact hx.transcendental_adjoin (s := {i}ᶜ) (by simp) (halg _ hm)

/-- A nonconstant solved face cannot belong to the field omitting one of its
private inputs. Pair coincidences among the other inputs are allowed. -/
theorem sbkpSolve_not_mem_of_private {ι L : Type*} [Field L] [Algebra K L]
    {x : ι → L} (hx : AlgebraicIndependent K x) (Q : (Fin 8 → K) → K)
    (f : Fin 7 → ι) (s : Fin 7) (hf : ∀ j, j ≠ s → f j ≠ f s)
    (hA : slope (faceLift Q) (inputFace (x ∘ f)) ≠ 0)
    (hW : faceW (faceLift Q) s.castSucc (inputFace (x ∘ f)) ≠ 0) :
    solve (faceLift Q) (inputFace (x ∘ f)) ∉
      IntermediateField.adjoin K (x '' ({f s}ᶜ : Set ι)) := by
  classical
  intro hy
  let M := IntermediateField.adjoin K (x '' ({f s}ᶜ : Set ι))
  let y := solve (faceLift Q) (inputFace (x ∘ f))
  let g := update (inputFace (x ∘ f)) 7 y
  have hg : faceLift Q g = 0 :=
    (solve_spec (faceLift_multiAffine Q) _ hA y).mpr rfl
  have hw : faceW (faceLift Q) s.castSucc g ≠ 0 := by
    simpa only [g, faceW_update_last] using hW
  have hd := partial_ne_zero_of_W (faceLift_multiAffine Q) s g hw hg
  have hm : x (f s) ∈ M := by
    have hh := corner_mem_of_root M Q g s.castSucc hg hd (fun j ↦ ?_)
    · simpa only [g, update_eight_castSucc, inputFace_castSucc, comp_apply] using hh
    · refine Fin.lastCases ?_ (fun v ↦ ?_) j
      · intro _
        exact hy
      · intro hj
        have hv : v ≠ s := fun he ↦ hj (congrArg Fin.castSucc he)
        have hxv : x (f v) ∈ M := IntermediateField.subset_adjoin K _
          ⟨f v, by simpa using hf v hv, rfl⟩
        simpa only [g, update_eight_castSucc, inputFace_castSucc, comp_apply] using hxv
  exact sbkpIndependent_not_mem_adjoin hx (f s) hm

/-- Two solved outputs differ when one has a private independent coordinate. -/
theorem sbkpSolve_ne_of_private {ι L : Type*} [Field L] [Algebra K L]
    {x : ι → L} (hx : AlgebraicIndependent K x) (Q R : (Fin 8 → K) → K)
    (f g : Fin 7 → ι) (s : Fin 7) (hf : ∀ j, j ≠ s → f j ≠ f s)
    (hg : ∀ j, g j ≠ f s)
    (hA : slope (faceLift Q) (inputFace (x ∘ f)) ≠ 0)
    (hW : faceW (faceLift Q) s.castSucc (inputFace (x ∘ f)) ≠ 0) :
    solve (faceLift Q) (inputFace (x ∘ f)) ≠
      solve (faceLift R) (inputFace (x ∘ g)) := by
  classical
  intro he
  apply sbkpSolve_not_mem_of_private hx Q f s hf hA hW
  rw [he]
  apply solve_faceLift_mem
  intro j
  refine Fin.lastCases ?_ (fun v ↦ ?_) j
  · exact IntermediateField.zero_mem _
  · simpa only [inputFace_castSucc, comp_apply, SetLike.mem_coe] using
      (IntermediateField.subset_adjoin K (x '' ({f s}ᶜ : Set ι))
        ⟨g v, by simpa using hg v, rfl⟩)

theorem ClassForm.sbkpCoincidence_slope_ne_zero [CharZero K]
    {c : FaceClass} {Q : (Fin 8 → K) → K} (h : ClassForm c Q) (k : Fin 3) :
    (fun f ↦ slope Q (sbkpCoincidence k f)) ≠ 0 := by
  by_cases hc : c = .sbkp
  · subst c
    obtain ⟨μ, hμ, rfl⟩ := ClassForm.sbkp_iff.mp h
    intro he
    have ht := congrFun he ![0,1,2,3,4,5]
    simp only [class_sbkp_slope] at ht
    fin_cases k <;> norm_num [sbkpCoincidence, hμ] at ht
  · intro he
    apply h.sbkpCoincidence_W_ne_zero hc k
    funext f
    have h₀ : slope Q (update (sbkpCoincidence k f) 0 0) = 0 := by
      rw [← sbkpCoincidence_update_base]
      exact congrFun he _
    have h₁ : slope Q (update (sbkpCoincidence k f) 0 1) = 0 := by
      rw [← sbkpCoincidence_update_base]
      exact congrFun he _
    have hf : slope Q (sbkpCoincidence k f) = 0 := congrFun he f
    simp only [faceW, slotPartial, hf, h₀, h₁, mul_zero, sub_self, Pi.zero_apply]

def sbkpCoincidenceInputs {A : Type*} [One A] (k : Fin 3) (f : Fin 6 → A) : Fin 7 → A :=
  fun j ↦ sbkpCoincidence k f j.castSucc

theorem sbkpCoincidence_inputFace (k : Fin 3) (f : Fin 6 → K) :
    inputFace (sbkpCoincidenceInputs k f) = update (sbkpCoincidence k f) 7 0 :=
  inputFace_restrict _

def sbkpCoincidencePoly (k : Fin 3) (P : MvPolynomial (Fin 7) K) :
    MvPolynomial (Fin 6) K := aeval (sbkpCoincidenceInputs k X) P

theorem aeval_sbkpCoincidencePoly {L : Type*} [Field L] [Algebra K L]
    (k : Fin 3) (P : MvPolynomial (Fin 7) K) (x : Fin 6 → L) :
    aeval x (sbkpCoincidencePoly k P) = aeval (sbkpCoincidenceInputs k x) P := by
  rw [sbkpCoincidencePoly, comp_aeval_apply]
  congr 1
  ext j
  fin_cases k <;> fin_cases j <;>
    simp [sbkpCoincidenceInputs, sbkpCoincidence]

theorem sbkpCoincidence_aeval_ne_zero {L : Type*} [Field L] [Algebra K L]
    (k : Fin 3) (P : MvPolynomial (Fin 7) K)
    (hP : (fun f : Fin 6 → K ↦ aeval (sbkpCoincidenceInputs k f) P) ≠ 0)
    {x : Fin 6 → L} (hx : AlgebraicIndependent K x) :
    aeval (sbkpCoincidenceInputs k x) P ≠ 0 := by
  intro he
  have hp := hx.eq_zero_of_aeval_eq_zero (sbkpCoincidencePoly k P)
    (by rwa [aeval_sbkpCoincidencePoly])
  apply hP
  funext f
  have ht := congrArg (aeval f) hp
  simpa only [aeval_sbkpCoincidencePoly, map_zero, Pi.zero_apply] using ht

theorem sbkp_upperFaceS_shape (z : Fin 11 → K) (S : Face8System K) (i : Fin 4) :
    (initialOfCoords z).upperFaceS S i =
      face (z (upperIndex i 0)) (z (upperIndex i 1)) (z (upperIndex i 2))
        (z (upperIndex i 3))
        ((initialOfCoords z).lowerSolveS S (upperLow i 0))
        ((initialOfCoords z).lowerSolveS S (upperLow i 1))
        ((initialOfCoords z).lowerSolveS S (upperLow i 2)) := by
  fin_cases i <;> rfl

/-- The parameter-free case of (SC-S), including arbitrary nonzero scales
on the three bystanders and the upper face. -/
theorem sbkpChart_upperAS_ne_zero_of_sbkp_bystanders [CharZero K]
    {c : ClassWord} {S : Face8System K} (hc : HasClasses c S)
    (zero : Bool) (l : Fin 4) (hu : (c l).2 = .sbkp)
    (hb : ∀ m, m ≠ l → (c m).1 = .sbkp) :
    aeval (sbkpChart (K := K) zero l 0) (upperAS S l) ≠ 0 := by
  let q := sbkpRegularWitness (K := K) zero l
  have hclass (k : Fin 3) : ClassForm .sbkp (S.lower (upperLow l k)) := by
    have hne : oppFace (upperLow l k) ≠ l := by
      fin_cases l <;> fin_cases k <;> decide
    have hh := hc.1 (oppFace (upperLow l k))
    rw [hb _ hne, oppFace_oppFace] at hh
    exact hh
  have hA (k : Fin 3) : slope (S.lower (upperLow l k))
      ((initialOfCoords q).lowerFace (upperLow l k)) ≠ 0 := by
    obtain ⟨μ, hμ, hQ⟩ := ClassForm.sbkp_iff.mp (hclass k)
    rw [hQ, slope_scale]
    exact mul_ne_zero hμ (sbkpRegularWitness_lower zero l k)
  have hy (k : Fin 3) :
      (initialOfCoords q).lowerSolveS S (upperLow l k) =
        (initialOfCoords q).lowerSolveS (FaceSystem.const schwarzianBKP) (upperLow l k) := by
    obtain ⟨μ, hμ, hQ⟩ := ClassForm.sbkp_iff.mp (hclass k)
    dsimp only [Initial.lowerSolveS, FaceSystem.const]
    rw [hQ]
    exact solve_const_mul hμ _ _
  have hf : (initialOfCoords q).upperFaceS S l =
      (initialOfCoords q).upperFaceS (FaceSystem.const schwarzianBKP) l := by
    rw [sbkp_upperFaceS_shape, sbkp_upperFaceS_shape, hy 0, hy 1, hy 2]
  have hU : slope (S.upper l) ((initialOfCoords q).upperFaceS S l) ≠ 0 := by
    have hh : ClassForm .sbkp (S.upper l) := by simpa only [hu] using hc.2 l
    obtain ⟨μ, hμ, hQ⟩ := ClassForm.sbkp_iff.mp hh
    rw [hQ, slope_scale, hf]
    exact mul_ne_zero hμ (sbkpRegularWitness_upper zero l)
  intro he
  have ht := sbkpChart_transfer (K := K) zero l 0 (upperAS S l) q
    (by simpa only [q, sbkpRegularWitness, sbkpEmbed_lower] using
      (sbkpDivisorWitness_spec (K := K) zero).1)
    (by simpa only [q, sbkpRegularWitness, aeval_sbkpChartA, sbkpEmbed_lower] using
      (sbkpDivisorWitness_spec (K := K) zero).2.2 0) he
  change eval q (upperAS S l) = 0 at ht
  rw [eval_upperAS hc.multiAffine q l hA] at ht
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun k _ ↦ hA k) hU ht

end

end IntegrableSystems.CubeType.O2Face
