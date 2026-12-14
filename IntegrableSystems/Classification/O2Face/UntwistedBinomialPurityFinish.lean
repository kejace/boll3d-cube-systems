module

public import IntegrableSystems.Classification.O2Face.UntwistedBinomialPurity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic

/-!
# Lower-zero separation and B-α for binomial purity

Clearing denominators makes specialization to a rational graph possible over
any infinite coefficient field. The affine, Miwa and edge zero numerators give
such charts, yielding isolated lower zeros and both antipodal forms of B-α.

The B-γ rules and the two- and three-normal purity obstructions remain to be
established; this file does not yet prove the full binomial purity theorem.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param

noncomputable section

variable {K : Type*} [Field K]

/-- Pseudo-division by an affine equation, retaining a remainder independent
of its distinguished variable. -/
theorem binom_rational_graph_remainder (v : Fin 11)
    (A B P : MvPolynomial (Fin 11) K)
    (hA : A.degreeOf v = 0) (hB : B.degreeOf v = 0) :
    ∃ d : ℕ, ∃ N : MvPolynomial (Fin 11) K,
      (A * X v + B) ∣ A ^ d * P - N ∧
        ∀ z : Fin 11 → K, ∀ t, eval (update z v t) N = eval z N := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      exact ⟨0, C a, by simp, by intros; simp⟩
  | add p q hp hq =>
      obtain ⟨d, N, hN, hiN⟩ := hp
      obtain ⟨e, M, hM, hiM⟩ := hq
      refine ⟨d + e, N * A ^ e + M * A ^ d, ?_, ?_⟩
      · convert dvd_add (dvd_mul_of_dvd_left hN (A ^ e))
          (dvd_mul_of_dvd_left hM (A ^ d)) using 1; ring
      · intro z t
        simp only [map_add, map_mul, map_pow, hiN, hiM,
          eval_update_of_degreeOf_zero v A hA]
  | mul_X p w hp =>
      obtain ⟨d, N, hN, hiN⟩ := hp
      by_cases hw : w = v
      · subst w
        refine ⟨d + 1, -N * B, ?_, ?_⟩
        · convert dvd_sub (dvd_mul_right (A * X v + B) (A ^ d * p))
            (dvd_mul_of_dvd_left hN B) using 1; ring
        · intro z t
          simp only [map_mul, map_neg, hiN, eval_update_of_degreeOf_zero v B hB]
      · refine ⟨d, N * X w, ?_, ?_⟩
        · simpa only [mul_sub, sub_mul, mul_assoc] using dvd_mul_of_dvd_left hN (X w)
        · intro z t
          simp only [map_mul, eval_X, hiN, update_of_ne hw]

/-- A prime affine hypersurface has a rational point in every principal open
set that meets it. The denominator is also kept nonzero. -/
theorem exists_on_rational_graph_eval_ne_zero [Infinite K] (v : Fin 11)
    (A B P : MvPolynomial (Fin 11) K)
    (hA0 : A.degreeOf v = 0) (hB0 : B.degreeOf v = 0)
    (hh : Prime (A * X v + B)) (hA : ¬ (A * X v + B) ∣ A)
    (hP : ¬ (A * X v + B) ∣ P) :
    ∃ z, eval z A ≠ 0 ∧ eval z (A * X v + B) = 0 ∧ eval z P ≠ 0 := by
  obtain ⟨d, N, hN, hiN⟩ := binom_rational_graph_remainder v A B P hA0 hB0
  have hAN : A * N ≠ 0 := by
    apply mul_ne_zero
    · intro hz
      exact hA (hz ▸ dvd_zero _)
    · intro hz
      rw [hz, sub_zero] at hN
      rcases hh.dvd_or_dvd hN with hd | hp
      · exact hA (hh.dvd_of_dvd_pow hd)
      · exact hP hp
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hAN
  rw [map_mul, mul_ne_zero_iff] at hz
  let z' := update z v (-eval z B / eval z A)
  have heA : eval z' A = eval z A := eval_update_of_degreeOf_zero v A hA0 z _
  have heB : eval z' B = eval z B := eval_update_of_degreeOf_zero v B hB0 z _
  have heq : eval z' (A * X v + B) = 0 := by
    simp only [map_add, map_mul, eval_X, z', update_self, heA, heB]
    field_simp [hz.1]
    ring
  refine ⟨z', heA ▸ hz.1, heq, ?_⟩
  intro hp
  obtain ⟨q, hq⟩ := hN
  have he := congrArg (MvPolynomial.eval z') hq
  simp only [map_sub, map_mul, map_pow, hp, mul_zero, zero_sub, heq, zero_mul] at he
  exact hz.2 ((hiN z _).symm.trans (neg_eq_zero.mp he))

/-- The local constant polynomial before embedding a lower face. -/
private def binomInputConst (Q : (Fin 8 → K) → K) : MvPolynomial (Fin 7) K :=
  faceLift Q (inputFace X)

private theorem binom_rename_inputFace (ι : Fin 7 → Fin 11) :
    (fun j ↦ rename ι (inputFace (X (R := K)) j)) = inputFace (X ∘ ι) := by
  funext j
  fin_cases j <;> first | exact map_zero _ | exact rename_X _ _

private theorem binom_lowerVec_shape (ℓ : Fin 4) (a : MvPolynomial (Fin 11) K) :
    lowerVec a ℓ = update (inputFace (X ∘ lowerIndex ℓ)) 7 a := by
  fin_cases ℓ <;> funext j <;> fin_cases j <;> rfl

private theorem binom_lowerVec_zero (ℓ : Fin 4) :
    lowerVec (0 : MvPolynomial (Fin 11) K) ℓ = inputFace (X ∘ lowerIndex ℓ) := by
  fin_cases ℓ <;> funext j <;> fin_cases j <;> rfl

private theorem binom_lowerBS_rename (S : Face8System K) (ℓ : Fin 4) :
    lowerBS S ℓ = rename (lowerIndex ℓ) (binomInputConst (S.lower ℓ)) := by
  change faceLift _ (lowerVec 0 ℓ) = _
  rw [binomInputConst, faceLift_map, binom_rename_inputFace, binom_lowerVec_zero]

private theorem binom_lowerAS_rename (S : Face8System K) (ℓ : Fin 4) :
    lowerAS S ℓ = rename (lowerIndex ℓ) (inputSlopePoly (S.lower ℓ)) := by
  simp only [inputSlopePoly, map_sub, faceLift_map, map_update_coords,
    map_one, map_zero, binom_rename_inputFace]
  change faceLift _ (lowerVec 1 ℓ) - faceLift _ (lowerVec 0 ℓ) = _
  rw [binom_lowerVec_shape, binom_lowerVec_shape]

/-- A lower coefficient cannot involve coordinates outside its facet. -/
private theorem binom_lower_coeff_degree_zero (S : Face8System K) (ℓ : Fin 4)
    (v : Fin 11) (hv : ∀ j, lowerIndex ℓ j ≠ v) :
    (lowerAS S ℓ).degreeOf v = 0 ∧ (lowerBS S ℓ).degreeOf v = 0 := by
  rw [binom_lowerAS_rename, binom_lowerBS_rename]
  constructor <;> apply not_ne_iff.mp <;> intro hm
  all_goals
    obtain ⟨j, _, hj⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hm)
    exact hv j hj

/-- Arbitrary entering values extend to initial data on a fixed lower face. -/
private theorem binom_extend_lower (ℓ : Fin 4) (f : Fin 8 → K) :
    ∃ z : Fin 11 → K, (initialOfCoords z).lowerFace ℓ = update f 7 0 := by
  refine ⟨extend (lowerIndex ℓ) (fun j ↦ f j.castSucc) 0, ?_⟩
  rw [lowerFace_coords, ← inputFace_restrict]
  congr 1
  funext j
  exact (lowerIndex_injective ℓ).extend_apply _ _ j

private theorem binom_lower_coeff_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) : lowerAS S ℓ ≠ 0 ∧ lowerBS S ℓ ≠ 0 := by
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace ℓ)
  constructor
  · intro hz
    apply hQ.slope_ne_zero
    funext f
    obtain ⟨z, he⟩ := binom_extend_lower ℓ f
    have hh := eval_lowerAS hc.multiAffine z ℓ
    simpa only [hz, map_zero, he, slope_update_last, Pi.zero_apply] using hh.symm
  · intro hz
    apply hQ.faceConst_ne_zero
    funext f
    obtain ⟨z, he⟩ := binom_extend_lower ℓ f
    have hh := eval_lowerBS hc.multiAffine z ℓ
    simpa only [hz, map_zero, he, update_idem, Pi.zero_apply, faceConst] using hh.symm

private theorem binom_degree_add_zero (v : Fin 11) {P Q : MvPolynomial (Fin 11) K}
    (hP : P.degreeOf v = 0) (hQ : Q.degreeOf v = 0) : (P + Q).degreeOf v = 0 := by
  have := degreeOf_add_le v P Q
  omega

private theorem binom_degree_sub_zero (v : Fin 11) {P Q : MvPolynomial (Fin 11) K}
    (hP : P.degreeOf v = 0) (hQ : Q.degreeOf v = 0) : (P - Q).degreeOf v = 0 := by
  have := degreeOf_sub_le v P Q
  omega

private theorem binom_degree_mul_zero (v : Fin 11) {P Q : MvPolynomial (Fin 11) K}
    (hP : P.degreeOf v = 0) (hQ : Q.degreeOf v = 0) : (P * Q).degreeOf v = 0 := by
  have := degreeOf_mul_le v P Q
  omega

local macro "binom_independent" h:term : tactic => `(tactic|
  simp (config := { maxDischargeDepth := 30 }) only
    [binom_degree_add_zero, binom_degree_sub_zero, binom_degree_mul_zero,
    degreeOf_neg, degreeOf_C, degreeOf_X, ($h).eq_iff, Fin.reduceEq, ite_false, ite_true])

private theorem binom_degree_pos_of_change (v : Fin 11) (P : MvPolynomial (Fin 11) K)
    (z : Fin 11 → K)
    (hh : eval (update z v 1) P - eval (update z v 0) P ≠ 0) :
    0 < P.degreeOf v := by
  by_contra hd
  have hz : P.degreeOf v = 0 := by omega
  rw [eval_update_of_degreeOf_zero v P hz, eval_update_of_degreeOf_zero v P hz,
    sub_self] at hh
  exact hh rfl

/-- The Miwa zero quadric, with its inessential scalar removed. -/
private def binomMiwaZero (ι : Fin 7 → Fin 11) : MvPolynomial (Fin 11) K :=
  X (ι 1) * X (ι 6) - X (ι 2) * X (ι 5) + X (ι 3) * X (ι 4)

private theorem binom_miwa_zero_prime (ι : Fin 7 → Fin 11) (hi : Injective ι) :
    Prime (binomMiwaZero (K := K) ι) := by
  let B : MvPolynomial (Fin 11) K := -X (ι 2) * X (ι 5) + X (ι 3) * X (ι 4)
  have hiA : (X (ι 1) : MvPolynomial (Fin 11) K).degreeOf (ι 6) = 0 := by
    simp [degreeOf_X, hi.eq_iff]
  have hiB : B.degreeOf (ι 6) = 0 := by
    dsimp [B]
    binom_independent hi
  have hnot : ¬ (X (ι 1) : MvPolynomial (Fin 11) K) ∣ B := by
    rintro ⟨q, hq⟩
    let z : Fin 11 → K := extend ι ![0,0,0,1,1,0,0] 0
    have hz (j : Fin 7) : z (ι j) = ![0,0,0,1,1,0,0] j := hi.extend_apply _ _ j
    have he := congrArg (MvPolynomial.eval z) hq
    simp [B, hz] at he
  have hh := irreducible_mul_X_add (X (ι 1) : MvPolynomial (Fin 11) K) B (ι 6)
    (X_ne_zero _) (by simpa only [mem_vars_iff_degreeOf_ne_zero, hiA, ne_self_iff_false]
      using not_false)
    (by simpa only [mem_vars_iff_degreeOf_ne_zero, hiB, ne_self_iff_false] using not_false)
    ((prime_X (i := ι 1)).irreducible.isRelPrime_iff_not_dvd.mpr hnot)
  convert hh.prime using 1
  dsimp [B, binomMiwaZero]
  ring

private theorem binom_miwa_zero_pair_degree (ι : Fin 7 → Fin 11) (hi : Injective ι)
    (j : Fin 3) : 0 < (binomMiwaZero (K := K) ι).degreeOf (ι (![4,5,6] j)) := by
  let z : Fin 11 → K := extend ι ![0,1,1,1,0,0,0] 0
  have hz (i : Fin 7) : z (ι i) = ![0,1,1,1,0,0,0] i := hi.extend_apply _ _ i
  apply binom_degree_pos_of_change _ _ z
  fin_cases j <;> simp [binomMiwaZero, hi.eq_iff, hz]

/-- The edge numerator, with its outside scalar removed. -/
private def binomEdgeZero (ι : Fin 7 → Fin 11) (a b c : K) : MvPolynomial (Fin 11) K :=
  (C a * X (ι 0) + C b * X (ι 2) + C c) * (C a * X (ι 5) + C c) -
    (C a * X (ι 1) + C b * X (ι 4) + C c) *
      (C a * X (ι 3) + C b * X (ι 6) + C c)

private theorem binom_edge_zero_prime (ι : Fin 7 → Fin 11) (hi : Injective ι)
    (a b c : K) (ha : a ≠ 0) : Prime (binomEdgeZero ι a b c) := by
  let Y : MvPolynomial (Fin 11) K := C a * X (ι 0) + C b * X (ι 2) + C c
  let A := C a * Y
  let B := C c * Y - (C a * X (ι 1) + C b * X (ι 4) + C c) *
    (C a * X (ι 3) + C b * X (ι 6) + C c)
  have hu : IsUnit (C a : MvPolynomial (Fin 11) K) :=
    (isUnit_iff_ne_zero.mpr ha).map C
  have hiY : Irreducible Y := by
    have hh := irreducible_mul_X_add (C a : MvPolynomial (Fin 11) K)
      (C b * X (ι 2) + C c) (ι 0) (C_ne_zero.mpr ha)
      (by simp) (by
        rw [mem_vars_iff_degreeOf_ne_zero]
        have hh : (C b * X (ι 2) + C c : MvPolynomial (Fin 11) K).degreeOf (ι 0) = 0 := by
          binom_independent hi
        simp [hh]) hu.isRelPrime_left
    convert hh using 1
    dsimp [Y]
    ring
  have hiA : Irreducible A :=
    ((prime_isUnit_mul hu).mpr hiY.prime).irreducible
  have hbase (j : Fin 7) (hj : j ≠ 5) :
      (C a * X (ι j) : MvPolynomial (Fin 11) K).degreeOf (ι 5) = 0 := by
    apply binom_degree_mul_zero
    · exact degreeOf_C _ _
    · simp [degreeOf_X, hi.eq_iff, Ne.symm hj]
  have hbaseb (j : Fin 7) (hj : j ≠ 5) :
      (C b * X (ι j) : MvPolynomial (Fin 11) K).degreeOf (ι 5) = 0 := by
    apply binom_degree_mul_zero
    · exact degreeOf_C _ _
    · simp [degreeOf_X, hi.eq_iff, Ne.symm hj]
  have hsum (j k : Fin 7) (hj : j ≠ 5) (hk : k ≠ 5) :
      (C a * X (ι j) + C b * X (ι k) + C c : MvPolynomial (Fin 11) K).degreeOf (ι 5) = 0 :=
    binom_degree_add_zero _ (binom_degree_add_zero _ (hbase j hj) (hbaseb k hk))
      (degreeOf_C _ _)
  have hY0 : Y.degreeOf (ι 5) = 0 := hsum 0 2 (by decide) (by decide)
  have hA0 : A.degreeOf (ι 5) = 0 :=
    binom_degree_mul_zero _ (degreeOf_C _ _) hY0
  have hB0 : B.degreeOf (ι 5) = 0 :=
    binom_degree_sub_zero _ (binom_degree_mul_zero _ (degreeOf_C _ _) hY0)
      (binom_degree_mul_zero _ (hsum 1 4 (by decide) (by decide))
        (hsum 3 6 (by decide) (by decide)))
  have hnot : ¬ A ∣ B := by
    rintro ⟨q, hq⟩
    let z : Fin 11 → K := extend ι ![-c/a,(1-c)/a,0,(1-c)/a,0,0,0] 0
    have hz (j : Fin 7) : z (ι j) = ![-c/a,(1-c)/a,0,(1-c)/a,0,0,0] j :=
      hi.extend_apply _ _ j
    have hY : eval z Y = 0 := by
      simp [Y, hz]
      field_simp [ha]
      ring
    have hcoord : a * ((1 - c) / a) + c = 1 := by
      field_simp [ha]
      ring
    have hvalB : eval z B = -1 := by
      simp [B, hY, hz, hcoord]
    have he := congrArg (MvPolynomial.eval z) hq
    simp [A, hY, hvalB] at he
  have hh := irreducible_mul_X_add A B (ι 5) hiA.ne_zero
    (by simp [mem_vars_iff_degreeOf_ne_zero, hA0])
    (by simp [mem_vars_iff_degreeOf_ne_zero, hB0])
    (hiA.isRelPrime_iff_not_dvd.mpr hnot)
  convert hh.prime using 1
  dsimp [binomEdgeZero, A, B, Y]
  ring

private theorem binom_edge_zero_pair_degree (ι : Fin 7 → Fin 11) (hi : Injective ι)
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (j : Fin 3) :
    0 < (binomEdgeZero ι a b c).degreeOf (ι (![4,5,6] j)) := by
  let z : Fin 11 → K := extend ι ![(1-c)/a,(1-c)/a,0,(1-c)/a,0,0,0] 0
  have hz (i : Fin 7) : z (ι i) = ![(1-c)/a,(1-c)/a,0,(1-c)/a,0,0,0] i :=
    hi.extend_apply _ _ i
  apply binom_degree_pos_of_change _ _ z
  fin_cases j
  · convert (neg_ne_zero.mpr hb) using 1
    simp [binomEdgeZero, hi.eq_iff, hz]
    field_simp [ha]
    ring
  · convert ha using 1
    simp [binomEdgeZero, hi.eq_iff, hz]
    field_simp [ha]
    ring
  · convert (neg_ne_zero.mpr hb) using 1
    simp [binomEdgeZero, hi.eq_iff, hz]
    field_simp [ha]
    ring

/-- A pair in one lower face is absent from each different lower face. -/
private theorem binom_private_lower_pair (ℓ m : Fin 4) (hm : m ≠ ℓ) :
    ∃ j : Fin 3, ∀ i : Fin 7, lowerIndex m i ≠ lowerIndex ℓ (![4,5,6] j) := by
  revert ℓ m
  decide

/-- Dependence on all three pairs separates a zero prime from every other
lower coefficient and from all raw coordinate factors. -/
private theorem binom_zero_avoidance_not_dvd [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) (H : MvPolynomial (Fin 11) K)
    (hH : Prime H)
    (hpair : ∀ j : Fin 3, 0 < H.degreeOf (lowerIndex ℓ (![4,5,6] j)))
    (hown : (lowerAS S ℓ).degreeOf (lowerIndex ℓ 4) = 0) :
    ¬ H ∣ binomZeroAvoidance S ℓ := by
  have hraw (v : Fin 11) : ¬ H ∣ X v := by
    have hex : ∃ j : Fin 3, lowerIndex ℓ (![4,5,6] j) ≠ v := by
      by_cases h4 : lowerIndex ℓ 4 ≠ v
      · exact ⟨0, h4⟩
      · refine ⟨1, ?_⟩
        intro h5
        have he := (lowerIndex_injective ℓ) (h5.trans (not_ne_iff.mp h4).symm)
        exact (by decide : (5 : Fin 7) ≠ 4) he
    obtain ⟨j, hj⟩ := hex
    apply not_dvd_of_degreeOf _ (hpair j) (X_ne_zero v)
    simp [degreeOf_X, hj]
  have hother (m : Fin 4) (hm : m ≠ ℓ) :
      (¬ H ∣ lowerAS S m) ∧ (¬ H ∣ lowerBS S m) := by
    obtain ⟨j, hj⟩ := binom_private_lower_pair ℓ m hm
    have hd := binom_lower_coeff_degree_zero S m _ hj
    have hn := binom_lower_coeff_ne_zero hc m
    exact ⟨not_dvd_of_degreeOf _ (hpair j) hn.1 hd.1,
      not_dvd_of_degreeOf _ (hpair j) hn.2 hd.2⟩
  have hA (m : Fin 4) : ¬ H ∣ lowerAS S m := by
    by_cases hm : m = ℓ
    · subst m
      exact not_dvd_of_degreeOf _ (hpair 0) (binom_lower_coeff_ne_zero hc ℓ).1 hown
    · exact (hother m hm).1
  intro hd
  rcases hH.dvd_or_dvd hd with hd | hd
  · rcases hH.dvd_or_dvd hd with hd | hd
    · exact hH.not_dvd_finsetProd (fun v _ ↦ hraw v) hd
    · exact hH.not_dvd_finsetProd (fun m _ ↦ hA m) hd
  · exact hH.not_dvd_finsetProd (fun m hm ↦ (hother m (mem_erase.mp hm).1).2) hd

private theorem binom_lowerBS_miwa [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (a b : K) (hQ : S.lower ℓ = miwa a b (-b) b) :
    lowerBS S ℓ = C b * binomMiwaZero (lowerIndex ℓ) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerBS hS, hQ]
  change faceConst (miwa a b (-b) b) _ = _
  rw [class_miwa_const, lowerFace_coords]
  simp only [binomMiwaZero, map_mul, map_add, map_sub, eval_C, eval_X]
  rfl

private theorem binom_lowerAS_miwa [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (a b : K) (hQ : S.lower ℓ = miwa a b (-b) b) :
    lowerAS S ℓ = C a * X (lowerIndex ℓ 0) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerAS hS, hQ, class_miwa_slope, lowerFace_coords]
  simp only [map_mul, eval_C, eval_X]
  rfl

private theorem binom_lowerBS_edge [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (μ a b c : K)
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (u0EdgeQuad a b c) f) :
    lowerBS S ℓ = C μ * binomEdgeZero (lowerIndex ℓ) a b c := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerBS hS, hQ]
  change μ * faceConst (evalP (u0EdgeQuad a b c)) _ = _
  rw [class_edge_const, lowerFace_coords]
  simp only [binomEdgeZero, map_mul, map_add, map_sub, eval_C, eval_X]
  rfl

private theorem binom_lowerAS_edge [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (μ a b c : K)
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (u0EdgeQuad a b c) f) :
    lowerAS S ℓ = C μ * C b *
      (C a * X (lowerIndex ℓ 0) + C b * X (lowerIndex ℓ 2) + C c) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerAS hS, hQ, slope_scale, class_edge_slope, lowerFace_coords]
  simp only [map_mul, map_add, eval_C, eval_X]
  change μ * (b * (a * z (lowerIndex ℓ 0) + b * z (lowerIndex ℓ 2) + c)) =
    μ * b * (a * z (lowerIndex ℓ 0) + b * z (lowerIndex ℓ 2) + c)
  ring

/-- The affine zero hyperplane after dividing by the leading scalar. -/
private def binomLinZero (ι : Fin 7 → Fin 11) (p q r d : K) : MvPolynomial (Fin 11) K :=
  X (ι 0) + C p * X (ι 1) + C q * X (ι 2) + C r * X (ι 3) +
    C (p*q) * X (ι 4) + C (p*r) * X (ι 5) + C (q*r) * X (ι 6) + C d

private theorem binom_lin_zero_prime (ι : Fin 7 → Fin 11) (hi : Injective ι) (p q r d : K) :
    Prime (binomLinZero ι p q r d) := by
  let B : MvPolynomial (Fin 11) K :=
    C p * X (ι 1) + C q * X (ι 2) + C r * X (ι 3) +
      C (p*q) * X (ι 4) + C (p*r) * X (ι 5) + C (q*r) * X (ι 6) + C d
  have hB : B.degreeOf (ι 0) = 0 := by
    dsimp only [B]
    binom_independent hi
  have hh := irreducible_mul_X_add (1 : MvPolynomial (Fin 11) K) B (ι 0)
    one_ne_zero (by simp) (by simp [mem_vars_iff_degreeOf_ne_zero, hB])
    isUnit_one.isRelPrime_left
  convert hh.prime using 1
  dsimp [binomLinZero, B]
  ring

private theorem binom_lin_zero_pair_degree (ι : Fin 7 → Fin 11) (hi : Injective ι)
    (p q r d : K) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (j : Fin 3) :
    0 < (binomLinZero ι p q r d).degreeOf (ι (![4,5,6] j)) := by
  apply binom_degree_pos_of_change _ _ 0
  fin_cases j
  · convert mul_ne_zero hp hq using 1; simp [binomLinZero, hi.eq_iff]
  · convert mul_ne_zero hp hr using 1; simp [binomLinZero, hi.eq_iff]
  · convert mul_ne_zero hq hr using 1; simp [binomLinZero, hi.eq_iff]

private theorem binom_lowerBS_lin [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (s p q r c : K) (hs : s ≠ 0)
    (hQ : S.lower ℓ = evalP (u0AffPoly s p q r c)) :
    lowerBS S ℓ = C s * binomLinZero (lowerIndex ℓ) p q r (c/s) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerBS hS, hQ]
  change faceConst (evalP (u0AffPoly s p q r c)) _ = _
  rw [class_lin_const, lowerFace_coords]
  simp only [binomLinZero, map_mul, map_add, eval_C, eval_X]
  change s * (z (lowerIndex ℓ 0) + p * z (lowerIndex ℓ 1) + q * z (lowerIndex ℓ 2) +
    r * z (lowerIndex ℓ 3) + p*q * z (lowerIndex ℓ 4) + p*r * z (lowerIndex ℓ 5) +
    q*r * z (lowerIndex ℓ 6)) + c = _
  field_simp [hs]

private theorem binom_lowerAS_lin [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (s p q r c : K) (hQ : S.lower ℓ = evalP (u0AffPoly s p q r c)) :
    lowerAS S ℓ = C (s*p*q*r) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerAS hS, hQ, class_lin_slope, eval_C]

/-- Denominator clearing upgrades the polynomial-graph separation lemma to
affine equations with nonconstant leading coefficient. -/
theorem binom_isolated_lower_zero_of_rational_graph [Infinite K] (S : Face8System K)
    (ℓ : Fin 4) (v : Fin 11) (A B : MvPolynomial (Fin 11) K)
    (hA0 : A.degreeOf v = 0) (hB0 : B.degreeOf v = 0)
    (hprime : Prime (A * X v + B)) (hA : ¬ (A * X v + B) ∣ A)
    (hzero : (A * X v + B) ∣ lowerBS S ℓ)
    (havoid : ¬ (A * X v + B) ∣ binomZeroAvoidance S ℓ) :
    ∃ z, BinomIsolatedLowerZero S ℓ z := by
  obtain ⟨z, _, heq, hnonzero⟩ := exists_on_rational_graph_eval_ne_zero v A B
    (binomZeroAvoidance S ℓ) hA0 hB0 hprime hA havoid
  have heval :
      ((∏ v : Fin 11, z v) * ∏ m, eval z (lowerAS S m)) *
        (∏ m ∈ univ.erase ℓ, eval z (lowerBS S m)) ≠ 0 := by
    simpa only [binomZeroAvoidance, map_mul, map_prod, eval_X] using hnonzero
  have hpieces := mul_ne_zero_iff.mp heval
  have hleft := mul_ne_zero_iff.mp hpieces.1
  refine ⟨z, (prod_ne_zero_iff.mp hleft.1 · (mem_univ _)),
    (prod_ne_zero_iff.mp hleft.2 · (mem_univ _)), ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hzero
    rw [hq, map_mul, heq, zero_mul]
  · intro m hm
    exact prod_ne_zero_iff.mp hpieces.2 m (mem_erase.mpr ⟨hm, mem_univ m⟩)

private theorem binom_affine_degree_pos (v : Fin 11) (A B : MvPolynomial (Fin 11) K)
    (hA0 : A.degreeOf v = 0) (hB0 : B.degreeOf v = 0) (hA : A ≠ 0) :
    0 < (A * X v + B).degreeOf v := by
  have hd : (A * X v).degreeOf v = 1 := by
    rw [degreeOf_mul_eq hA (X_ne_zero v), hA0, degreeOf_X_self, zero_add]
  rw [degreeOf_add_eq_of_degreeOf_lt (by omega : B.degreeOf v < (A * X v).degreeOf v), hd]
  decide

/-- The geometric separation criterion, including the avoidance proof. -/
private theorem binom_isolated_lower_zero_of_prime_chart [Infinite K]
    {c : ClassWord} {S : Face8System K} (hc : HasClasses c S) (ℓ : Fin 4)
    (H : MvPolynomial (Fin 11) K) (hH : Prime H)
    (hpair : ∀ j : Fin 3, 0 < H.degreeOf (lowerIndex ℓ (![4,5,6] j)))
    (hown : (lowerAS S ℓ).degreeOf (lowerIndex ℓ 4) = 0)
    (hzero : H ∣ lowerBS S ℓ) (v : Fin 11) (A B : MvPolynomial (Fin 11) K)
    (hchart : H = A * X v + B)
    (hA0 : A.degreeOf v = 0) (hB0 : B.degreeOf v = 0) (hA : A ≠ 0) :
    ∃ z, BinomIsolatedLowerZero S ℓ z := by
  have havoid := binom_zero_avoidance_not_dvd hc ℓ H hH hpair hown
  rw [hchart] at hH hzero havoid
  exact binom_isolated_lower_zero_of_rational_graph S ℓ v A B hA0 hB0 hH
    (not_dvd_of_degreeOf v (binom_affine_degree_pos v A B hA0 hB0 hA) hA hA0)
    hzero havoid

/-- Every non-binomial, non-Schwarzian lower face has an isolated zero on
the raw torus, with all lower slopes and all other lower numerators nonzero. -/
theorem binom_lower_zero_separation [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) : BinomLowerZeroSeparation c S := by
  intro n hnS hnB
  let ℓ := oppFace n
  let ι := lowerIndex ℓ
  have hi : Injective ι := lowerIndex_injective ℓ
  have hQ := hc.1 n
  cases hcn : (c n).1 with
  | lin =>
      rw [hcn] at hQ
      obtain ⟨s, p, q, r, d, hs, hp, hq, hr, hQ⟩ := hQ.binomPurity_lin_parameters
      let H := binomLinZero ι p q r (d/s)
      let B : MvPolynomial (Fin 11) K :=
        C p * X (ι 1) + C q * X (ι 2) + C r * X (ι 3) +
          C (p*q) * X (ι 4) + C (p*r) * X (ι 5) + C (q*r) * X (ι 6) + C (d/s)
      have hown : (lowerAS S ℓ).degreeOf (ι 4) = 0 := by
        rw [binom_lowerAS_lin hc.multiAffine ℓ s p q r d hQ]
        exact degreeOf_C _ _
      have hzero : H ∣ lowerBS S ℓ := by
        rw [binom_lowerBS_lin hc.multiAffine ℓ s p q r d hs hQ]
        exact dvd_mul_left _ _
      apply binom_isolated_lower_zero_of_prime_chart hc ℓ H
        (binom_lin_zero_prime ι hi p q r (d/s))
        (binom_lin_zero_pair_degree ι hi p q r (d/s) hp hq hr) hown hzero
        (ι 0) 1 B
      · dsimp [H, B, binomLinZero]
        ring
      · exact degreeOf_one _
      · dsimp only [B]
        binom_independent hi
      · exact one_ne_zero
  | miwa =>
      rw [hcn] at hQ
      obtain ⟨a, b, _, _, hQ⟩ := hQ.binomPurity_miwa_parameters
      let H := binomMiwaZero (K := K) ι
      let A : MvPolynomial (Fin 11) K := X (ι 1)
      let B : MvPolynomial (Fin 11) K := -X (ι 2) * X (ι 5) + X (ι 3) * X (ι 4)
      have hown : (lowerAS S ℓ).degreeOf (ι 4) = 0 := by
        rw [binom_lowerAS_miwa hc.multiAffine ℓ a b hQ]
        change (C a * X (ι 0) : MvPolynomial (Fin 11) K).degreeOf (ι 4) = 0
        binom_independent hi
      have hzero : H ∣ lowerBS S ℓ := by
        rw [binom_lowerBS_miwa hc.multiAffine ℓ a b hQ]
        exact dvd_mul_left _ _
      apply binom_isolated_lower_zero_of_prime_chart hc ℓ H
        (binom_miwa_zero_prime ι hi) (binom_miwa_zero_pair_degree ι hi) hown hzero
        (ι 6) A B
      · dsimp [H, A, B, binomMiwaZero]
        ring
      · dsimp only [A]
        binom_independent hi
      · dsimp only [B]
        binom_independent hi
      · exact X_ne_zero _
  | edge =>
      rw [hcn] at hQ
      obtain ⟨μ, a, b, d, _, ha, hb, hQ⟩ := hQ.binomPurity_edge_parameters
      let H := binomEdgeZero ι a b d
      let Y : MvPolynomial (Fin 11) K := C a * X (ι 0) + C b * X (ι 2) + C d
      let A := C a * Y
      let B := C d * Y - (C a * X (ι 1) + C b * X (ι 4) + C d) *
        (C a * X (ι 3) + C b * X (ι 6) + C d)
      have hAS : lowerAS S ℓ = C μ * C b * Y :=
        binom_lowerAS_edge hc.multiAffine ℓ μ a b d hQ
      have hown : (lowerAS S ℓ).degreeOf (ι 4) = 0 := by
        rw [hAS]
        dsimp only [Y]
        binom_independent hi
      have hzero : H ∣ lowerBS S ℓ := by
        rw [binom_lowerBS_edge hc.multiAffine ℓ μ a b d hQ]
        exact dvd_mul_left _ _
      have hY : Y ≠ 0 := by
        intro hz
        apply (binom_lower_coeff_ne_zero hc ℓ).1
        rw [hAS, hz, mul_zero]
      apply binom_isolated_lower_zero_of_prime_chart hc ℓ H
        (binom_edge_zero_prime ι hi a b d ha)
        (binom_edge_zero_pair_degree ι hi a b d ha hb) hown hzero (ι 5) A B
      · dsimp [H, A, B, Y, binomEdgeZero]
        ring
      · dsimp only [A, Y]
        binom_independent hi
      · dsimp only [B, Y]
        binom_independent hi
      · exact mul_ne_zero (C_ne_zero.mpr ha) hY
  | binom => exact (hnB hcn).elim
  | sbkp => exact (hnS hcn).elim

/-- B-α: two binomial upper faces force the opposite lower face to be
binomial, without an additional zero-separation hypothesis. -/
theorem binom_uppers_force_lower [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    {n n' : Fin 4} (hne : n ≠ n') (hn : (c n).2 = .binom) (hn' : (c n').2 = .binom) :
    (c n').1 = .binom :=
  binom_uppers_force_lower_of_zero_separation hc h hS
    (binom_lower_zero_separation hc) hne hn hn'

/-- The antipodal mirror of B-α. -/
theorem binom_lowers_force_upper [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    {n n' : Fin 4} (hne : n ≠ n') (hn : (c n).1 = .binom) (hn' : (c n').1 = .binom) :
    (c n').2 = .binom :=
  binom_lowers_force_upper_of_zero_separation hc h hS
    (binom_lower_zero_separation (hasClasses_tau hc)) hne hn hn'

end

end IntegrableSystems.CubeType.O2Face
