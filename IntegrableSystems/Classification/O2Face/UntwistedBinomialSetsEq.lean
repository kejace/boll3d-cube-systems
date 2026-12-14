module

public import IntegrableSystems.Classification.O2Face.UntwistedBinomialPurityFinish
import Mathlib.Tactic

/-!
# Equality of the binomial sets of normals

The B-γ rules follow by setting a single raw coordinate to zero in the
certificate polynomials. Corner Wronskians keep the lower coefficients and
edge factors nonzero; a private pair Wronskian keeps the bystander upper
constant nonzero. Antipodal duality supplies the mirrored rules.
-/

@[expose] public section
namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param

noncomputable section
variable {K : Type*} [Field K]

namespace BinomialSets

abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 11) K

def replace (v : Fin 11) (t : K) : Poly K →ₐ[K] Poly K :=
  aeval (update X v (C t))

def delta (v : Fin 11) (P : Poly K) : Poly K := replace v 1 P - replace v 0 P

def wr (v : Fin 11) (A B : Poly K) : Poly K := delta v B * A - B * delta v A

@[simp] theorem replace_X (v w : Fin 11) (t : K) :
    replace v t (X w : Poly K) = if w = v then C t else X w := by
  simp [replace, update_apply]

@[simp] theorem replace_C (v : Fin 11) (t a : K) : replace v t (C a) = C a := by
  simp [replace]

theorem replace_comm (v w : Fin 11) (h : v ≠ w) (s t : K) (P : Poly K) :
    replace v s (replace w t P) = replace w t (replace v s P) := by
  have he : (replace v s).comp (replace w t) = (replace w t).comp (replace v s) := by
    ext j
    by_cases hj : j = v <;> by_cases hk : j = w <;> simp_all
  exact DFunLike.congr_fun he P

theorem wr_ne_zero_imp (v : Fin 11) (A B : Poly K) (h : wr v A B ≠ 0) :
    A ≠ 0 ∧ B ≠ 0 := by
  constructor <;> intro hz <;> simp [wr, delta, hz] at h

/-- A nonzero corner determinant excludes any affine raw value of the root. -/
theorem affine_root_ne_zero (A B R : Poly K) (b : K) (hb : b ≠ 0)
    (hR : ∀ t, replace 0 t R = R) (hW : wr 0 A B ≠ 0) :
    R * A - C b * B ≠ 0 := by
  intro he
  have h0 := congrArg (replace 0 0) he
  have h1 := congrArg (replace 0 1) he
  simp only [map_sub, map_mul, replace_C, hR, map_zero] at h0 h1
  apply mul_ne_zero (C_ne_zero.mpr hb) hW
  dsimp only [wr, delta]
  linear_combination (replace 0 1 A - replace 0 0 A) * he -
    A * (h1 - h0)

theorem eval_replace (v : Fin 11) (t : K) (P : Poly K) (z : Fin 11 → K) :
    eval z (replace v t P) = eval (update z v t) P := by
  have he : (aeval z).comp (replace v t) =
      (aeval (update z v t) : Poly K →ₐ[K] K) := by
    ext j
    by_cases hj : j = v <;> simp [replace, hj]
  exact DFunLike.congr_fun he P

theorem lowerFace_update (ℓ : Fin 4) (s : Fin 7) (z : Fin 11 → K) (t : K) :
    (initialOfCoords (update z (lowerIndex ℓ s) t)).lowerFace ℓ =
      update ((initialOfCoords z).lowerFace ℓ) s.castSucc t := by
  rw [lowerFace_coords, lowerFace_coords]
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · rw [update_of_ne (Ne.symm (Fin.castSucc_ne_last s))]; rfl
  · simp [update_apply, (lowerIndex_injective ℓ).eq_iff]

theorem eval_wr_lower (S : Face8System K) (hS : S.MultiAffine)
    (ℓ : Fin 4) (s : Fin 7) (z : Fin 11 → K) :
    eval z (wr (lowerIndex ℓ s) (lowerAS S ℓ) (lowerBS S ℓ)) =
      faceW (S.lower ℓ) s.castSucc ((initialOfCoords z).lowerFace ℓ) := by
  simp only [wr, delta, map_sub, map_mul, eval_replace,
    eval_lowerAS hS, eval_lowerBS hS, lowerFace_update]
  rfl

theorem wr_replace (v w : Fin 11) (h : v ≠ w) (A B : Poly K) :
    wr w (replace v 0 A) (replace v 0 B) = replace v 0 (wr w A B) := by
  simp only [wr, delta, map_sub, map_mul, replace_comm v w h]

theorem lower_invariant [Infinite K] (S : Face8System K) (hS : S.MultiAffine)
    (ℓ : Fin 4) (v : Fin 11) (hv : ∀ j, lowerIndex ℓ j ≠ v) (t : K) :
    replace v t (lowerAS S ℓ) = lowerAS S ℓ ∧
      replace v t (lowerBS S ℓ) = lowerBS S ℓ := by
  have hz (z : Fin 11 → K) :
      (initialOfCoords (update z v t)).lowerFace ℓ = (initialOfCoords z).lowerFace ℓ := by
    rw [lowerFace_coords, lowerFace_coords]
    congr 1
    ext j
    exact update_of_ne (hv j) _ _
  constructor <;> apply MvPolynomial.funext <;> intro z
  · simp only [eval_replace, eval_lowerAS hS, hz]
  · simp only [eval_replace, eval_lowerBS hS, hz]

theorem wr_lower_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) (s : Fin 7) :
    wr (lowerIndex ℓ s) (lowerAS S ℓ) (lowerBS S ℓ) ≠ 0 := by
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa using hc.1 (oppFace ℓ)
  intro he
  apply hQ.W_ne_zero s
  funext f
  let z : Fin 11 → K := extend (lowerIndex ℓ) (fun j ↦ f j.castSucc) 0
  have hz : (initialOfCoords z).lowerFace ℓ = update f 7 0 := by
    rw [lowerFace_coords, ← inputFace_restrict]
    congr 1
    ext j
    exact (lowerIndex_injective ℓ).extend_apply (fun j ↦ f j.castSucc) 0 j
  have hh := eval_wr_lower S hc.multiAffine ℓ s z
  simpa only [he, map_zero, hz, faceW_update_last, Pi.zero_apply] using hh.symm

def miwaZero (ι : Fin 7 → Fin 11) : Poly K :=
  X (ι 1) * X (ι 6) - X (ι 2) * X (ι 5) + X (ι 3) * X (ι 4)

theorem wr_lower_lin [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (s p q r d : K) (hQ : S.lower ℓ = evalP (u0AffPoly s p q r d)) :
    wr 0 (lowerAS S ℓ) (lowerBS S ℓ) = C (s^2*p*q*r) := by
  apply MvPolynomial.funext
  intro z
  have he : lowerIndex ℓ 0 = 0 := by fin_cases ℓ <;> rfl
  rw [← he, eval_wr_lower S hS, hQ, class_lin_W]
  simp

theorem wr_lower_miwa [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (a b : K) (hQ : S.lower ℓ = miwa a b (-b) b) :
    wr 0 (lowerAS S ℓ) (lowerBS S ℓ) = C (-a*b) * miwaZero (lowerIndex ℓ) := by
  apply MvPolynomial.funext
  intro z
  have he : lowerIndex ℓ 0 = 0 := by fin_cases ℓ <;> rfl
  rw [← he, eval_wr_lower S hS, hQ, class_miwa_W, lowerFace_coords]
  change a*b * -(z (lowerIndex ℓ 1)*z (lowerIndex ℓ 6) -
    z (lowerIndex ℓ 2)*z (lowerIndex ℓ 5) + z (lowerIndex ℓ 3)*z (lowerIndex ℓ 4)) = _
  simp only [miwaZero, map_mul, map_add, map_sub, eval_C, eval_X]
  ring

theorem wr_lower_edge [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (μ a b d : K)
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    wr 0 (lowerAS S ℓ) (lowerBS S ℓ) = C (μ^2*a*b) *
      (C a * X (lowerIndex ℓ 1) + C b * X (lowerIndex ℓ 4) + C d) *
      (C a * X (lowerIndex ℓ 3) + C b * X (lowerIndex ℓ 6) + C d) := by
  apply MvPolynomial.funext
  intro z
  have he : lowerIndex ℓ 0 = 0 := by fin_cases ℓ <;> rfl
  rw [← he, eval_wr_lower S hS, hQ, faceW_scale, class_edge_W, lowerFace_coords]
  change μ^2 * (a*b*(a*z (lowerIndex ℓ 1)+b*z (lowerIndex ℓ 4)+d)*
    (a*z (lowerIndex ℓ 3)+b*z (lowerIndex ℓ 6)+d)) = _
  simp only [map_mul, map_add, eval_C, eval_X]
  ring

theorem linear_ne_zero (i j v : Fin 11) (hij : i ≠ j) (a b d : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    replace v 0 (C a * X i + C b * X j + C d) ≠ 0 := by
  intro he
  by_cases hi : i = v
  · have hj : j ≠ v := by aesop
    have hd := congrArg (pderiv j) he
    simp [hi, hj] at hd
    exact hb hd
  · have hd := congrArg (pderiv i) he
    by_cases hj : j = v <;>
      simp [hi, hj, Ne.symm hij] at hd
    all_goals exact ha hd

theorem miwaZero_ne_zero (ι : Fin 7 → Fin 11) (hi : Injective ι) (v : Fin 11) :
    replace v 0 (miwaZero (K := K) ι) ≠ 0 := by
  intro he
  by_cases h1 : ι 1 = v ∨ ι 6 = v
  · have h2 : ι 2 ≠ v := by rcases h1 with h | h <;> rw [← h] <;> simp [hi.eq_iff]
    have h5 : ι 5 ≠ v := by rcases h1 with h | h <;> rw [← h] <;> simp [hi.eq_iff]
    have hd := congrArg (fun P ↦ pderiv (ι 5) (pderiv (ι 2) P)) he
    simp only [miwaZero, map_add, map_sub, map_mul, replace_X] at hd
    split_ifs at hd <;> simp_all [hi.eq_iff]
  · push Not at h1
    have hd := congrArg (fun P ↦ pderiv (ι 6) (pderiv (ι 1) P)) he
    simp only [miwaZero, map_add, map_sub, map_mul, replace_X] at hd
    split_ifs at hd <;> simp_all [hi.eq_iff]

/-- Specializing one noncorner coordinate preserves lower corner regularity. -/
theorem lower_corner_regular [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) (v : Fin 11) (hv : v ≠ 0)
    (hS : (c (oppFace ℓ)).1 ≠ .sbkp)
    (hB : (c (oppFace ℓ)).1 = .binom → ∀ j, lowerIndex ℓ j ≠ v) :
    wr 0 (replace v 0 (lowerAS S ℓ)) (replace v 0 (lowerBS S ℓ)) ≠ 0 := by
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa using hc.1 (oppFace ℓ)
  rw [wr_replace v 0 hv]
  cases he : (c (oppFace ℓ)).1 with
  | lin =>
    rw [he] at hQ
    obtain ⟨s,p,q,r,d,hs,hp,hq,hr,hQ⟩ := hQ.binomPurity_lin_parameters
    rw [wr_lower_lin hc.multiAffine ℓ s p q r d hQ, replace_C]
    exact C_ne_zero.mpr (by positivity)
  | miwa =>
    rw [he] at hQ
    obtain ⟨a,b,ha,hb,hQ⟩ := hQ.binomPurity_miwa_parameters
    rw [wr_lower_miwa hc.multiAffine ℓ a b hQ, map_mul, replace_C]
    exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr ha) hb))
      (miwaZero_ne_zero _ (lowerIndex_injective ℓ) v)
  | edge =>
    rw [he] at hQ
    obtain ⟨μ,a,b,d,hμ,ha,hb,hQ⟩ := hQ.binomPurity_edge_parameters
    rw [wr_lower_edge hc.multiAffine ℓ μ a b d hQ, map_mul, map_mul, replace_C]
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (by positivity))
      (linear_ne_zero _ _ v (by simp [(lowerIndex_injective ℓ).eq_iff]) a b d ha hb))
      (linear_ne_zero _ _ v (by simp [(lowerIndex_injective ℓ).eq_iff]) a b d ha hb)
  | binom =>
    rw [← wr_replace v 0 hv, (lower_invariant S hc.multiAffine ℓ v (hB he) 0).1,
      (lower_invariant S hc.multiAffine ℓ v (hB he) 0).2]
    have h0 : lowerIndex ℓ 0 = 0 := by fin_cases ℓ <;> rfl
    rw [← h0]
    exact wr_lower_ne_zero hc ℓ 0
  | sbkp => exact (hS he).elim

/-- Pair differentiation never changes a nonbinomial lower slope. -/
theorem lower_pair_slope_invariant [Infinite K] {S : Face8System K}
    (hS : S.MultiAffine) {d : FaceClass} (ℓ : Fin 4)
    (hQ : ClassForm d (S.lower ℓ)) (hdB : d ≠ .binom) (hdS : d ≠ .sbkp)
    (s : Fin 7) (hs : s = 4 ∨ s = 5 ∨ s = 6) (t : K) :
    replace (lowerIndex ℓ s) t (lowerAS S ℓ) = lowerAS S ℓ := by
  have h0 : lowerIndex ℓ 0 ≠ lowerIndex ℓ s := by
    apply (lowerIndex_injective ℓ).ne
    rcases hs with rfl | rfl | rfl <;> decide
  have h2 : lowerIndex ℓ 2 ≠ lowerIndex ℓ s := by
    apply (lowerIndex_injective ℓ).ne
    rcases hs with rfl | rfl | rfl <;> decide
  apply MvPolynomial.funext
  intro z
  rw [eval_replace, eval_lowerAS hS, eval_lowerAS hS, lowerFace_coords, lowerFace_coords]
  cases d with
  | lin =>
    obtain ⟨a,p,q,r,d,_,_,_,_,he⟩ := hQ.binomPurity_lin_parameters
    simp [he]
  | miwa =>
    obtain ⟨a,b,_,_,he⟩ := hQ.binomPurity_miwa_parameters
    rw [he, class_miwa_slope, class_miwa_slope]
    change a * update z (lowerIndex ℓ s) t (lowerIndex ℓ 0) = a * z (lowerIndex ℓ 0)
    rw [update_of_ne h0]
  | edge =>
    obtain ⟨μ,a,b,d,_,_,_,he⟩ := hQ.binomPurity_edge_parameters
    rw [he]
    simp only [slope_scale, class_edge_slope]
    change μ*(b*(a*update z (lowerIndex ℓ s) t (lowerIndex ℓ 0) +
      b*update z (lowerIndex ℓ s) t (lowerIndex ℓ 2)+d)) =
      μ*(b*(a*z (lowerIndex ℓ 0)+b*z (lowerIndex ℓ 2)+d))
    rw [update_of_ne h0, update_of_ne h2]
  | binom => exact (hdB rfl).elim
  | sbkp => exact (hdS rfl).elim

/-- Writing the padded input as a vector makes concrete slot computations small. -/
theorem inputFace_vec {A : Type*} [Zero A] (f : Fin 7 → A) :
    inputFace f = ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,0] := by
  ext j
  fin_cases j <;> rfl

theorem wr_lower_edge_pair [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (μ a b d : K)
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) (s : Fin 3) :
    let Y₀ := C a * X (lowerIndex ℓ 0) + C b * X (lowerIndex ℓ 2) + C d
    let Y₁ := C a * X (lowerIndex ℓ 1) + C b * X (lowerIndex ℓ 4) + C d
    let Y₃ := C a * X (lowerIndex ℓ 3) + C b * X (lowerIndex ℓ 6) + C d
    wr (lowerIndex ℓ (![4,5,6] s)) (lowerAS S ℓ) (lowerBS S ℓ) =
      ![-C (μ^2*b^2)*Y₀*Y₃, C (μ^2*a*b)*Y₀^2, -C (μ^2*b^2)*Y₀*Y₁] s := by
  apply MvPolynomial.funext
  intro z
  rw [eval_wr_lower S hS, hQ, faceW_scale, class_edge_W, lowerFace_coords]
  fin_cases s <;> simp [inputFace_vec] <;> ring

theorem wr_lower_miwa_pair [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (a b : K) (hQ : S.lower ℓ = miwa a b (-b) b) (s : Fin 3) :
    wr (lowerIndex ℓ (![4,5,6] s)) (lowerAS S ℓ) (lowerBS S ℓ) =
      C (a*b) * X (lowerIndex ℓ 0) *
        ![X (lowerIndex ℓ 3), -X (lowerIndex ℓ 2), X (lowerIndex ℓ 1)] s := by
  apply MvPolynomial.funext
  intro z
  rw [eval_wr_lower S hS, hQ, class_miwa_W, lowerFace_coords]
  fin_cases s <;> simp [inputFace_vec] <;> ring

/-- The Wronskian in a private pair survives the specialization. -/
theorem lower_private_regular [Infinite K] {S : Face8System K}
    (hS : S.MultiAffine) {d : FaceClass} (i : Fin 4) (k : Fin 3)
    (hQ : ClassForm d (S.lower (upperLow i k))) (hdB : d ≠ .binom) (hdS : d ≠ .sbkp)
    (v : Fin 11) (hv : v ≠ 0) (hvi : v ≠ singleIndex i)
    (hvw : v ≠ privateCoord i k) :
    wr (privateCoord i k) (replace v 0 (lowerAS S (upperLow i k)))
      (replace v 0 (lowerBS S (upperLow i k))) ≠ 0 := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 3, privateSlot i k = ![4,5,6] s := by
    fin_cases i <;> fin_cases k <;> decide
  rw [wr_replace v _ hvw, ← lowerIndex_private i k, hs]
  cases d with
  | lin =>
    obtain ⟨a,p,q,r,d,ha,hp,hq,hr,hQ⟩ := hQ.binomPurity_lin_parameters
    intro he
    have hh := congrArg (MvPolynomial.eval (0 : Fin 11 → K)) he
    rw [eval_replace, eval_wr_lower S hS, hQ, class_lin_W] at hh
    fin_cases s <;> simp_all
  | miwa =>
    obtain ⟨a,b,ha,hb,hQ⟩ := hQ.binomPurity_miwa_parameters
    rw [wr_lower_miwa_pair hS _ a b hQ, map_mul, map_mul, replace_C]
    have h0 : lowerIndex (upperLow i k) 0 = 0 := by fin_cases i <;> fin_cases k <;> rfl
    have hp : lowerIndex (upperLow i k) (![3,2,1] s) = singleIndex i := by
      fin_cases i <;> fin_cases k <;> fin_cases s <;> simp_all [privateSlot, lowerIndex, upperLow, singleIndex]
    have hX : replace v 0 (X (singleIndex i) : Poly K) ≠ 0 := by
      simp [Ne.symm hvi]
    fin_cases s <;> simp_all [replace_X, Ne.symm hv]
  | edge =>
    obtain ⟨μ,a,b,d,hμ,ha,hb,hQ⟩ := hQ.binomPurity_edge_parameters
    rw [wr_lower_edge_pair hS _ μ a b d hQ]
    have hY (j l : Fin 7) (hjl : j ≠ l) :
        replace v 0 (C a * X (lowerIndex (upperLow i k) j) +
          C b * X (lowerIndex (upperLow i k) l) + C d) ≠ 0 :=
      linear_ne_zero _ _ v ((lowerIndex_injective _).ne hjl) a b d ha hb
    have hY0 := hY 0 2 (by decide)
    have hY1 := hY 1 4 (by decide)
    have hY3 := hY 3 6 (by decide)
    fin_cases s <;> dsimp only
    all_goals
      simp only [map_mul, map_pow]
      aesop
  | binom => exact (hdB rfl).elim
  | sbkp => exact (hdS rfl).elim

def rawIndex : Fin 4 → Fin 4 → Fin 11 :=
  ![![1,5,6,7], ![2,5,8,9], ![3,6,8,10], ![4,7,9,10]]
def raw (i : Fin 4) (j : Fin 4) : Poly K := X (rawIndex i j)
def lowerA (S : Face8System K) (i : Fin 4) (k : Fin 3) := lowerAS S (upperLow i k)
def lowerB (S : Face8System K) (i : Fin 4) (k : Fin 3) := lowerBS S (upperLow i k)

theorem upperFace_vec {S : Face8System K} (hS : S.MultiAffine)
    (z : Fin 11 → K) (i : Fin 4) :
    (initialOfCoords z).upperFaceS S i =
      ![eval z (raw i 0),eval z (raw i 1),eval z (raw i 2),eval z (raw i 3),
        -eval z (lowerB S i 0)/eval z (lowerA S i 0),
        -eval z (lowerB S i 1)/eval z (lowerA S i 1),
        -eval z (lowerB S i 2)/eval z (lowerA S i 2),0] := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [raw, rawIndex, lowerA, lowerB, upperLow, eval_lowerAS hS, eval_lowerBS hS,
      Initial.upperFaceS, Initial.lowerSolveS, initialOfCoords, face, solve]

theorem poly_eq_on_lower_open [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (P Q : Poly K)
    (he : ∀ z, (∀ ℓ, eval z (lowerAS S ℓ) ≠ 0) → eval z P = eval z Q) : P = Q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero_on_nonzero_locus
    (left_ne_zero_of_mul (regPolyS_ne_zero_of_hasClasses hc))
  intro z hz
  have hr : ∀ ℓ, eval z (lowerAS S ℓ) ≠ 0 := by
    intro ℓ
    exact prod_ne_zero_iff.mp (show (∏ ℓ, eval z (lowerAS S ℓ)) ≠ 0 from
      by simpa only [map_prod] using hz) ℓ (mem_univ _)
  simp only [map_sub, he z hr, sub_self]

def linB (R : Fin 4 → Poly K) (A B : Fin 3 → Poly K) (s p q r d : K) : Poly K :=
  (C s*(R 0+C p*R 1+C q*R 2+C r*R 3)+C d)*A 0*A 1*A 2 -
    C (s*p*q)*B 0*A 1*A 2 - C (s*p*r)*B 1*A 0*A 2 - C (s*q*r)*B 2*A 0*A 1

def miwaB (R : Fin 4 → Poly K) (A B : Fin 3 → Poly K) (b : K) : Poly K :=
  -C b*(R 1*B 2*A 0*A 1 - R 2*B 1*A 0*A 2 + R 3*B 0*A 1*A 2)

def edgeB (R : Fin 4 → Poly K) (A B : Fin 3 → Poly K) (μ a b d : K) : Poly K :=
  C μ*((C a*R 0+C b*R 2+C d)*(C d*A 1-C a*B 1)*A 0*A 2 -
    ((C a*R 1+C d)*A 0-C b*B 0)*((C a*R 3+C d)*A 2-C b*B 2)*A 1)

theorem vec_five {A : Type*} (a b c d e f g h : A) :
    (![a,b,c,d,e,f,g,h] : Fin 8 → A) 5 = f := rfl
theorem vec_six {A : Type*} (a b c d e f g h : A) :
    (![a,b,c,d,e,f,g,h] : Fin 8 → A) 6 = g := rfl

local macro "upper_formula" hc:ident hQ:ident sys:ident idx:ident : tactic => `(tactic| (
  apply poly_eq_on_lower_open $hc
  intro z hr
  have hs (k : Fin 3) : slope (($sys).lower (upperLow $idx k))
      ((initialOfCoords z).lowerFace (upperLow $idx k)) ≠ 0 := by
    simpa only [eval_lowerAS ($hc).multiAffine] using hr (upperLow $idx k)
  rw [eval_upperBS ($hc).multiAffine z $idx hs]
  change _ * faceConst _ _ = _
  rw [($hQ)]
  simp only [class_lin_const, class_miwa_const, faceConst_scale, class_edge_const,
    upperFace_vec ($hc).multiAffine, map_mul, map_add, map_sub, map_neg, eval_C,
    lowerA, lowerB, eval_lowerAS ($hc).multiAffine, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, vec_five, vec_six]
  field_simp [hs 0, hs 1, hs 2]
  <;> ring))

theorem upperBS_lin [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (s p q r d : K)
    (hQ : S.upper i = evalP (u0AffPoly s p q r d)) :
    upperBS S i = linB (raw i) (lowerA S i) (lowerB S i) s p q r d := by
  unfold linB
  upper_formula hc hQ S i

theorem upperBS_miwa [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (a b : K) (hQ : S.upper i = miwa a b (-b) b) :
    upperBS S i = miwaB (raw i) (lowerA S i) (lowerB S i) b := by
  unfold miwaB
  upper_formula hc hQ S i

theorem upperBS_edge [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (μ a b d : K)
    (hQ : S.upper i = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    upperBS S i = edgeB (raw i) (lowerA S i) (lowerB S i) μ a b d := by
  unfold edgeB
  upper_formula hc hQ S i

/-- Algebraic data needed to test a cleared upper constant in one private pair. -/
structure Frame (R : Fin 4 → Poly K) (A B : Fin 3 → Poly K)
    (w : Fin 11) (k : Fin 3) : Prop where
  a_ne : ∀ j, A j ≠ 0
  r_ne : ∀ j, R j ≠ 0
  r_w : ∀ t j, replace w t (R j) = R j
  a_w : ∀ t j, replace w t (A j) = A j
  b_w : ∀ t j, j ≠ k → replace w t (B j) = B j
  db_ne : delta w (B k) ≠ 0
  r_corner : ∀ t j, replace 0 t (R j) = R j
  corner : ∀ j, wr 0 (A j) (B j) ≠ 0


theorem Frame.linB_ne_zero {R : Fin 4 → Poly K} {A B : Fin 3 → Poly K}
    {w : Fin 11} {k : Fin 3} (h : Frame R A B w k) (s p q r d : K)
    (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    linB R A B s p q r d ≠ 0 := by
  intro he
  have hd := congrArg (delta w) he
  fin_cases k
  all_goals
    simp only [delta, linB, map_sub, map_mul, map_add, replace_C, map_zero,
      h.r_w, h.a_w] at hd
    simp (disch := decide) only [h.b_w] at hd
  · apply mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs hp) hq))
      (show delta w (B 0) ≠ 0 from h.db_ne)) (mul_ne_zero (h.a_ne 1) (h.a_ne 2))
    dsimp only [delta]
    simp only [map_mul]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination -hd
  · apply mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs hp) hr))
      (show delta w (B 1) ≠ 0 from h.db_ne)) (mul_ne_zero (h.a_ne 0) (h.a_ne 2))
    dsimp only [delta]
    simp only [map_mul]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination -hd
  · apply mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs hq) hr))
      (show delta w (B 2) ≠ 0 from h.db_ne)) (mul_ne_zero (h.a_ne 0) (h.a_ne 1))
    dsimp only [delta]
    simp only [map_mul]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination -hd

theorem Frame.miwaB_ne_zero {R : Fin 4 → Poly K} {A B : Fin 3 → Poly K}
    {w : Fin 11} {k : Fin 3} (h : Frame R A B w k) (b : K) (hb : b ≠ 0) :
    miwaB R A B b ≠ 0 := by
  intro he
  have hd := congrArg (delta w) he
  fin_cases k
  all_goals
    simp only [delta, miwaB, map_sub, map_mul, map_add, map_neg, replace_C, map_zero,
      h.r_w, h.a_w] at hd
    simp (disch := decide) only [h.b_w] at hd
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hb) (h.r_ne 3)) (show delta w (B 0) ≠ 0 from h.db_ne))
      (mul_ne_zero (h.a_ne 1) (h.a_ne 2))
    dsimp only [delta]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination -hd
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hb) (h.r_ne 2)) (show delta w (B 1) ≠ 0 from h.db_ne))
      (mul_ne_zero (h.a_ne 0) (h.a_ne 2))
    dsimp only [delta]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination hd
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hb) (h.r_ne 1)) (show delta w (B 2) ≠ 0 from h.db_ne))
      (mul_ne_zero (h.a_ne 0) (h.a_ne 1))
    dsimp only [delta]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination -hd

theorem Frame.edgeB_ne_zero {R : Fin 4 → Poly K} {A B : Fin 3 → Poly K}
    {w : Fin 11} {k : Fin 3} (h : Frame R A B w k) (μ a b d : K)
    (hμ : μ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hY : C a*R 0+C b*R 2+C d ≠ 0) : edgeB R A B μ a b d ≠ 0 := by
  have hF (j : Fin 3) (r : Fin 4) :
      (C a*R r+C d)*A j-C b*B j ≠ 0 :=
    affine_root_ne_zero _ _ _ b hb (by intro t; simp only [map_add, map_mul,
      replace_C, h.r_corner]) (h.corner j)
  intro he
  have hd := congrArg (delta w) he
  fin_cases k
  all_goals
    simp only [delta, edgeB, map_sub, map_mul, map_add, replace_C, map_zero,
      h.r_w, h.a_w] at hd
    simp (disch := decide) only [h.b_w] at hd
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hμ) (C_ne_zero.mpr hb))
      (show delta w (B 0) ≠ 0 from h.db_ne)) (mul_ne_zero (hF 2 3) (h.a_ne 1))
    dsimp only [delta]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination hd
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hμ) (C_ne_zero.mpr ha))
      (show delta w (B 1) ≠ 0 from h.db_ne)) (mul_ne_zero hY (mul_ne_zero (h.a_ne 0) (h.a_ne 2)))
    dsimp only [delta]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination -hd
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hμ) (C_ne_zero.mpr hb))
      (show delta w (B 2) ≠ 0 from h.db_ne)) (mul_ne_zero (hF 0 1) (h.a_ne 1))
    dsimp only [delta]
    norm_num only [Fin.isValue] at hd ⊢
    linear_combination hd

theorem rawIndex_injective (i : Fin 4) : Injective (rawIndex i) := by
  fin_cases i <;> decide

theorem raw_private (i : Fin 4) (j : Fin 4) (k : Fin 3) :
    rawIndex i j ≠ privateCoord i k := by revert i j k; decide

theorem raw_corner (i : Fin 4) (j : Fin 4) : rawIndex i j ≠ 0 := by revert i j; decide

theorem other_private (i : Fin 4) (k j : Fin 3) (hj : j ≠ k) :
    ∀ s, lowerIndex (upperLow i j) s ≠ privateCoord i k := by
  revert i k j; decide

theorem makeFrame [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (v : Fin 11) (hv : v ≠ 0)
    (hr : ∀ j, rawIndex i j ≠ v)
    (hW : ∀ ℓ, wr 0 (replace v 0 (lowerAS S ℓ)) (replace v 0 (lowerBS S ℓ)) ≠ 0)
    (k : Fin 3) (hkB : (c (oppFace (upperLow i k))).1 ≠ .binom)
    (hkS : (c (oppFace (upperLow i k))).1 ≠ .sbkp) (hw : v ≠ privateCoord i k) :
    Frame (fun j ↦ replace v 0 (raw i j)) (fun j ↦ replace v 0 (lowerA S i j))
      (fun j ↦ replace v 0 (lowerB S i j)) (privateCoord i k) k := by
  have hQ : ClassForm (c (oppFace (upperLow i k))).1 (S.lower (upperLow i k)) := by
    simpa using hc.1 (oppFace (upperLow i k))
  have hpair : privateSlot i k = 4 ∨ privateSlot i k = 5 ∨ privateSlot i k = 6 := by
    exact (by decide : ∀ i k, privateSlot i k = 4 ∨ privateSlot i k = 5 ∨ privateSlot i k = 6) i k
  have hAw (t : K) (j : Fin 3) : replace (privateCoord i k) t (lowerAS S (upperLow i j)) = lowerAS S (upperLow i j) := by
    by_cases hj : j = k
    · subst j
      exact lowerIndex_private i k ▸ lower_pair_slope_invariant hc.multiAffine _ hQ
        hkB hkS _ hpair t
    · exact (lower_invariant S hc.multiAffine _ _ (other_private i k j hj) t).1
  refine ⟨(fun j ↦ (wr_ne_zero_imp _ _ _ (hW _)).1), ?_, ?_, ?_, ?_, ?_, ?_,
    fun j ↦ hW _⟩
  · intro j
    simp [raw, hr j]
  · intro t j
    rw [replace_comm _ v hw.symm]
    simp only [raw, replace_X]
    simp [raw_private i j k]
  · intro t j
    change replace _ t (replace v 0 (lowerAS S (upperLow i j))) = _
    rw [replace_comm _ v hw.symm, hAw]
    rfl
  · intro t j hj
    change replace _ t (replace v 0 (lowerBS S (upperLow i j))) = _
    rw [replace_comm _ v hw.symm,
      (lower_invariant S hc.multiAffine _ _ (other_private i k j hj) t).2]
    rfl
  · have hi : v ≠ singleIndex i := by
      have he : rawIndex i 0 = singleIndex i := by fin_cases i <;> rfl
      exact Ne.symm (he ▸ hr 0)
    have hp := lower_private_regular hc.multiAffine i k hQ hkB hkS v hv hi hw
    intro he
    apply hp
    simp only [wr, delta, lowerB] at he ⊢
    rw [he, zero_mul, replace_comm _ v hw.symm, replace_comm _ v hw.symm, hAw, hAw]
    ring
  · intro t j
    rw [replace_comm 0 v hv.symm]
    simp only [raw, replace_X]
    simp [raw_corner i j]

theorem upperBS_specialized_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (v : Fin 11)
    {k : Fin 3} (hF : Frame (fun j ↦ replace v 0 (raw i j))
      (fun j ↦ replace v 0 (lowerA S i j)) (fun j ↦ replace v 0 (lowerB S i j))
      (privateCoord i k) k)
    (hiB : (c i).2 ≠ .binom) (hiS : (c i).2 ≠ .sbkp) :
    replace v 0 (upperBS S i) ≠ 0 := by
  have hQ := hc.2 i
  cases he : (c i).2 with
  | lin =>
    rw [he] at hQ
    obtain ⟨s,p,q,r,d,hs,hp,hq,hr,hQ⟩ := hQ.binomPurity_lin_parameters
    simpa only [upperBS_lin hc i s p q r d hQ, linB, map_sub, map_add, map_mul,
      replace_C] using hF.linB_ne_zero s p q r d hs hp hq hr
  | miwa =>
    rw [he] at hQ
    obtain ⟨a,b,ha,hb,hQ⟩ := hQ.binomPurity_miwa_parameters
    simpa only [upperBS_miwa hc i a b hQ, miwaB, map_sub, map_mul, map_neg,
      map_add, replace_C] using hF.miwaB_ne_zero b hb
  | edge =>
    rw [he] at hQ
    obtain ⟨μ,a,b,d,hμ,ha,hb,hQ⟩ := hQ.binomPurity_edge_parameters
    have hY := linear_ne_zero (rawIndex i 0) (rawIndex i 2) v
      ((rawIndex_injective i).ne (by decide)) a b d ha hb
    simpa only [upperBS_edge hc i μ a b d hQ, edgeB, map_sub, map_mul, map_add,
      replace_C, raw] using hF.edgeB_ne_zero μ a b d hμ ha hb
        (by simpa only [map_add, map_mul, replace_C, raw] using hY)
  | binom => exact (hiB he).elim
  | sbkp => exact (hiS he).elim

theorem upperAS_raw [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (P : Poly K)
    (he : ∀ z, slope (S.upper i) ((initialOfCoords z).upperFaceS S i) = eval z P) :
    upperAS S i = (∏ k, lowerA S i k) * P := by
  apply poly_eq_on_lower_open hc
  intro z hr
  rw [eval_upperAS hc.multiAffine z i (fun k ↦ by
    simpa only [eval_lowerAS hc.multiAffine] using hr (upperLow i k))]
  simp only [map_mul, map_prod, lowerA, eval_lowerAS hc.multiAffine, he]

theorem upperAS_specialized_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (v : Fin 11) (hr : ∀ j, rawIndex i j ≠ v)
    (hA : ∀ ℓ, replace v 0 (lowerAS S ℓ) ≠ 0)
    (hiB : (c i).2 ≠ .binom) (hiS : (c i).2 ≠ .sbkp) :
    replace v 0 (upperAS S i) ≠ 0 := by
  have hQ := hc.2 i
  have hp : replace v 0 (∏ k, lowerA S i k) ≠ 0 := by
    simpa only [map_prod, lowerA] using prod_ne_zero_iff.mpr (fun k _ ↦ hA (upperLow i k))
  cases he : (c i).2 with
  | lin =>
    rw [he] at hQ
    obtain ⟨s,p,q,r,d,hs,hp',hq,hr',hQ⟩ := hQ.binomPurity_lin_parameters
    have hf := upperAS_raw hc i (C (s*p*q*r)) (by intro z; simp [hQ])
    rw [hf, map_mul, replace_C]
    exact mul_ne_zero hp (C_ne_zero.mpr (by positivity))
  | miwa =>
    rw [he] at hQ
    obtain ⟨a,b,ha,_,hQ⟩ := hQ.binomPurity_miwa_parameters
    have hf := upperAS_raw hc i (C a*raw i 0) (by
      intro z; rw [hQ, class_miwa_slope, upperFace_vec hc.multiAffine]; simp)
    rw [hf, map_mul, map_mul, replace_C]
    exact mul_ne_zero hp (mul_ne_zero (C_ne_zero.mpr ha) (by simp [raw, hr 0]))
  | edge =>
    rw [he] at hQ
    obtain ⟨μ,a,b,d,hμ,ha,hb,hQ⟩ := hQ.binomPurity_edge_parameters
    have hf := upperAS_raw hc i (C (μ*b)*(C a*raw i 0+C b*raw i 2+C d)) (by
      intro z; rw [hQ, slope_scale, class_edge_slope, upperFace_vec hc.multiAffine]
      simp only [map_mul, map_add, eval_C, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring)
    rw [hf, map_mul, map_mul, replace_C]
    exact mul_ne_zero hp (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hμ hb))
      (linear_ne_zero _ _ v ((rawIndex_injective i).ne (by decide)) a b d ha hb))
  | binom => exact (hiB he).elim
  | sbkp => exact (hiS he).elim

open IntegrableSystems.CubeType.QuarticBinomials in
/-- A binomial transmits exactly one zero, also over the polynomial domain. -/
theorem homog_single_zero (i : Fin 35) (κ μ : K) (hκ : κ ≠ 0) (hμ : μ ≠ 0)
    (N D : Fin 8 → Poly K) (k : Fin 8) (hk7 : k ≠ 7) (hk : N k = 0)
    (hD : ∀ j, j ≠ 7 → D j ≠ 0) (hN : ∀ j, j ≠ 7 → j ≠ k → N j ≠ 0) :
    let Q := fun f ↦ μ * evalP (binomialPoly i κ) f
    let A := homog Q (update N 7 1) (update D 7 0)
    let B := homog Q (update N 7 0) (update D 7 1)
    (A = 0 ∧ B ≠ 0) ∨ (B = 0 ∧ A ≠ 0) := by
  dsimp only
  have he (j : Fin 8) (hj : j ∈ (support i).erase 7) : j ≠ 7 := (mem_erase.mp hj).1
  have hc (j : Fin 8) (hj : j ∈ (support i)ᶜ) : j ≠ 7 := by
    rintro rfl
    exact (mem_compl.mp hj) (support_complement i).2.1
  by_cases hki : k ∈ support i
  · refine Or.inl ⟨?_, ?_⟩
    · rw [homog_binom_output_slope, prod_eq_zero (mem_erase.mpr ⟨hk7,hki⟩) hk]
      simp
    · rw [homog_binom_output_const]
      apply mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr hμ) (C_ne_zero.mpr hκ)))
      exact mul_ne_zero (prod_ne_zero_iff.mpr fun j hj ↦ hN j (hc j hj)
        (by rintro rfl; exact (mem_compl.mp hj) hki))
        (prod_ne_zero_iff.mpr fun j hj ↦ hD j (he j hj))
  · refine Or.inr ⟨?_, ?_⟩
    · rw [homog_binom_output_const, prod_eq_zero (mem_compl.mpr hki) hk]
      simp
    · rw [homog_binom_output_slope]
      apply mul_ne_zero (C_ne_zero.mpr hμ)
      exact mul_ne_zero (prod_ne_zero_iff.mpr fun j hj ↦ hN j (he j hj)
        (by rintro rfl; exact hki (mem_of_mem_erase hj)))
        (prod_ne_zero_iff.mpr fun j hj ↦ hD j (hc j hj))

theorem upperNS_vec (S : Face8System K) (i : Fin 4) (c : Poly K) :
    upperNS S c i = ![raw i 0,raw i 1,raw i 2,raw i 3,
      -lowerB S i 0,-lowerB S i 1,-lowerB S i 2,c] := by fin_cases i <;> rfl

theorem upperDS_vec (S : Face8System K) (i : Fin 4) (c : Poly K) :
    upperDS S c i = ![1,1,1,1,lowerA S i 0,lowerA S i 1,lowerA S i 2,c] := by
  fin_cases i <;> rfl

theorem binom_specialized_single_zero {S : Face8System K} (i : Fin 4) (t : Fin 4)
    (hQ : ClassForm .binom (S.upper i))
    (hA : ∀ ℓ, replace (rawIndex i t) 0 (lowerAS S ℓ) ≠ 0)
    (hB : ∀ ℓ, replace (rawIndex i t) 0 (lowerBS S ℓ) ≠ 0) :
    (replace (rawIndex i t) 0 (upperAS S i) = 0 ∧
      replace (rawIndex i t) 0 (upperBS S i) ≠ 0) ∨
    (replace (rawIndex i t) 0 (upperBS S i) = 0 ∧
      replace (rawIndex i t) 0 (upperAS S i) ≠ 0) := by
  obtain ⟨b,κ,μ,_,hκ,hμ,hQ⟩ := hQ.binomPurity_parameters
  let φ := replace (rawIndex i t) (0 : K)
  let N := fun j ↦ φ (upperNS S 0 i j)
  let D := fun j ↦ φ (upperDS S 1 i j)
  have hn (c : Poly K) : (fun j ↦ φ (upperNS S c i j)) = update N 7 (φ c) := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [N, upperNS]
  have hd (c : Poly K) : (fun j ↦ φ (upperDS S c i j)) = update D 7 (φ c) := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [D, upperDS]
  have hs := homog_single_zero b κ μ hκ hμ N D (t.castLE (by decide))
    (by have := t.isLt; intro he; have := congrArg Fin.val he; simp at this; omega)
    (by fin_cases t <;> simp [N, φ, upperNS_vec, raw])
    (by intro j hj; fin_cases j <;> simp [D, φ, upperDS_vec, lowerA, hA, vec_five, vec_six])
    (by
      intro j hj jt
      fin_cases t <;> fin_cases j <;>
        simp [N, φ, upperNS_vec, raw, (rawIndex_injective i).eq_iff, lowerB,
          vec_five, vec_six]
      all_goals first | exact (hj rfl).elim | exact (jt rfl).elim | exact hB _)
  have hAA : φ (upperAS S i) = homog (fun f ↦ μ * evalP
      (IntegrableSystems.CubeType.QuarticBinomials.binomialPoly b κ) f)
      (update N 7 1) (update D 7 0) := by
    rw [upperAS, map_homog, hn 1, hd 0, map_one, map_zero, hQ]
  have hBB : φ (upperBS S i) = homog (fun f ↦ μ * evalP
      (IntegrableSystems.CubeType.QuarticBinomials.binomialPoly b κ) f)
      (update N 7 0) (update D 7 1) := by
    rw [upperBS, map_homog, hn 0, hd 1, map_one, map_zero, hQ]
  change (φ (upperAS S i) = 0 ∧ φ (upperBS S i) ≠ 0) ∨
    (φ (upperBS S i) = 0 ∧ φ (upperAS S i) ≠ 0)
  rw [hAA, hBB]
  exact hs

/-- The coordinate divisor distinguishes a binomial upper from an ordinary upper. -/
theorem coordinate_obstruction [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (n m : Fin 4) (t : Fin 4)
    (hn : (c n).2 = .binom) (hmB : (c m).2 ≠ .binom) (hmS : (c m).2 ≠ .sbkp)
    (hr : ∀ j, rawIndex m j ≠ rawIndex n t)
    (hW : ∀ ℓ, wr 0 (replace (rawIndex n t) 0 (lowerAS S ℓ))
      (replace (rawIndex n t) 0 (lowerBS S ℓ)) ≠ 0)
    (k : Fin 3) (hkB : (c (oppFace (upperLow m k))).1 ≠ .binom)
    (hkS : (c (oppFace (upperLow m k))).1 ≠ .sbkp)
    (hw : rawIndex n t ≠ privateCoord m k) : False := by
  have hA : ∀ ℓ, replace (rawIndex n t) 0 (lowerAS S ℓ) ≠ 0 :=
    fun ℓ ↦ (wr_ne_zero_imp _ _ _ (hW ℓ)).1
  have hB : ∀ ℓ, replace (rawIndex n t) 0 (lowerBS S ℓ) ≠ 0 :=
    fun ℓ ↦ (wr_ne_zero_imp _ _ _ (hW ℓ)).2
  have hF := makeFrame hc m _ (raw_corner n t) hr hW k hkB hkS hw
  have hAm := upperAS_specialized_ne_zero hc m _ hr hA hmB hmS
  have hBm := upperBS_specialized_ne_zero hc m _ hF hmB hmS
  have hx := congrArg (replace (rawIndex n t) (0 : K))
    (crossPolyS_eq_zero hc.multiAffine h n m)
  simp only [crossPolyS, map_sub, map_mul, map_zero] at hx
  rcases binom_specialized_single_zero n t (hn ▸ hc.2 n) hA hB with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · apply mul_ne_zero h1 hAm
    rw [h0, mul_zero, sub_zero] at hx
    exact hx
  · apply mul_ne_zero hBm h1
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at hx
    exact hx

def pairIndex : Fin 4 → Fin 4 → Fin 11 :=
  ![![0,5,6,7], ![5,0,8,9], ![6,8,0,10], ![7,9,10,0]]

end BinomialSets

open BinomialSets

/-- B-γ1: a binomial upper cannot be isolated from all neighbouring binomial lowers. -/
theorem binom_gamma_one [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    {n m : Fin 4} (hmn : m ≠ n) (hn : (c n).2 = .binom) (hm : (c m).2 ≠ .binom)
    (hl : ∀ j, j ≠ n → (c j).1 ≠ .binom) : False := by
  have hmiss : ∀ n j, lowerIndex (oppFace n) j ≠ rawIndex n 0 := by decide
  have hW (ℓ : Fin 4) : wr 0 (replace (rawIndex n 0) 0 (lowerAS S ℓ))
      (replace (rawIndex n 0) 0 (lowerBS S ℓ)) ≠ 0 := by
    apply lower_corner_regular hc ℓ _ (raw_corner n 0) (hS _).1
    intro hb j
    have he : oppFace ℓ = n := by
      by_contra he
      exact hl _ he hb
    have heL : ℓ = oppFace n := by
      simpa only [oppFace_oppFace] using congrArg oppFace he
    rw [heL]
    exact hmiss n j
  have hraw : ∀ n m, m ≠ n → ∀ j, rawIndex m j ≠ rawIndex n 0 := by decide
  have hchoice : ∀ n m, ∃ k, oppFace (upperLow m k) ≠ n ∧
      rawIndex n 0 ≠ privateCoord m k := by decide
  obtain ⟨k,hk,hw⟩ := hchoice n m
  exact coordinate_obstruction hc h n m 0 hn hm (hS m).2 (hraw n m hmn) hW k
    (hl _ hk) (hS _).1 hw

/-- The antipodal B-γ1 rule. -/
theorem binom_gamma_one_mirror [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    {n m : Fin 4} (hmn : m ≠ n) (hn : (c n).1 = .binom) (hm : (c m).1 ≠ .binom)
    (hu : ∀ j, j ≠ n → (c j).2 ≠ .binom) : False :=
  binom_gamma_one (hasClasses_tau hc) (genericAgreeS_tau hc h)
    (fun j ↦ ⟨(hS j).2,(hS j).1⟩) hmn hn hm hu

/-- B-γ2: the unique lower and upper binomials cannot have different normals. -/
theorem binom_gamma_two [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (n n' : Fin 4) (hne : n ≠ n')
    (hu : ∀ j, (c j).2 = .binom ↔ j = n)
    (hl : ∀ j, (c j).1 = .binom ↔ j = n') : False := by
  have hmiss : ∀ n n', n ≠ n' → ∀ j,
      lowerIndex (oppFace n') j ≠ pairIndex n n' := by decide
  have hchoice : ∀ n n', n ≠ n' → ∃ m t k,
      m ≠ n ∧ rawIndex n t = pairIndex n n' ∧
      (∀ j, rawIndex m j ≠ pairIndex n n') ∧ pairIndex n n' ≠ privateCoord m k ∧
      oppFace (upperLow m k) = n := by decide
  obtain ⟨m,t,k,hm,ht,hr,hw,hk⟩ := hchoice n n' hne
  have hv : pairIndex n n' ≠ 0 := by
    have he := raw_corner n t
    rwa [ht] at he
  have hW (ℓ : Fin 4) : wr 0 (replace (pairIndex n n') 0 (lowerAS S ℓ))
      (replace (pairIndex n n') 0 (lowerBS S ℓ)) ≠ 0 := by
    apply lower_corner_regular hc ℓ _ hv (hS _).1
    intro hb j
    have he : ℓ = oppFace n' := by
      simpa only [oppFace_oppFace] using congrArg oppFace ((hl _).mp hb)
    rw [he]
    exact hmiss n n' hne j
  have hnb : (c n).1 ≠ .binom := fun hb ↦ hne ((hl n).mp hb)
  exact coordinate_obstruction hc h n m t ((hu n).mpr rfl)
    (fun hb ↦ hm ((hu m).mp hb)) (hS m).2
    (by simpa only [ht] using hr) (by simpa only [ht] using hW) k
    (by simpa only [hk] using hnb) (hS _).1 (by simpa only [ht] using hw)

/-- The antipodal B-γ2 rule. -/
theorem binom_gamma_two_mirror [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (n n' : Fin 4) (hne : n ≠ n')
    (hl : ∀ j, (c j).1 = .binom ↔ j = n)
    (hu : ∀ j, (c j).2 = .binom ↔ j = n') : False :=
  binom_gamma_two (hasClasses_tau hc) (genericAgreeS_tau hc h)
    (fun j ↦ ⟨(hS j).2,(hS j).1⟩) n n' hne hl hu

/-- The geometric transmission and coordinate-divisor rules give all local rules. -/
theorem binom_localRules [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp) :
    BinomialPurity.LocalRules c where
  upper_pair _ _ hne hn hn' := binom_uppers_force_lower hc h hS hne hn hn'
  lower_pair _ _ hne hn hn' := binom_lowers_force_upper hc h hS hne hn hn'
  upper_isolated n hn hm := by
    obtain ⟨m,hmn,hm⟩ := hm
    by_contra he
    push Not at he
    exact binom_gamma_one hc h hS hmn hn hm he
  lower_isolated n hn hm := by
    obtain ⟨m,hmn,hm⟩ := hm
    by_contra he
    push Not at he
    exact binom_gamma_one_mirror hc h hS hmn hn hm he
  singletons := binom_gamma_two hc h hS

/-- The lower and upper binomial faces have exactly the same normals. -/
theorem binom_sets_eq [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp) :
    ∀ n, ((c n).1 = .binom ↔ (c n).2 = .binom) :=
  (binom_localRules hc h hS).sets_eq

end
end IntegrableSystems.CubeType.O2Face
