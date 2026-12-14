module

public import IntegrableSystems.Classification.O2Face.UntwistedBinomialPurityFinish
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# Cardinality obstructions for the binomial normals
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param
open IntegrableSystems.CubeType.QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

namespace BinomialCard

set_option maxHeartbeats 2000000

abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 11) K

/-- The four initial coordinates incident to an upper normal. -/
def rawIndex : Fin 4 → Fin 4 → Fin 11 :=
  ![![1,5,6,7], ![2,5,8,9], ![3,6,8,10], ![4,7,9,10]]

/-- The three pair coordinates incident to an upper normal. -/
def pairs (i : Fin 4) : Finset (Fin 11) :=
  {rawIndex i 1, rawIndex i 2, rawIndex i 3}

/-- Freeze the complementary coordinates at a given point. -/
def freeze (i : Fin 4) (z : Fin 11 → K) : Poly K →+* Poly K :=
  eval₂Hom C (fun v ↦ if v ∈ pairs i then X v else C (z v))

@[simp] theorem freeze_C (i : Fin 4) (z : Fin 11 → K) (a : K) :
    freeze i z (C a) = C a := eval₂Hom_C _ _ _

@[simp] theorem freeze_X (i : Fin 4) (z : Fin 11 → K) (v : Fin 11) :
    freeze i z (X v) = if v ∈ pairs i then X v else C (z v) := by simp [freeze]

theorem eval_freeze (i : Fin 4) (z : Fin 11 → K) (P : Poly K) :
    eval z (freeze i z P) = eval z P := by
  have he : (MvPolynomial.eval z).comp (freeze i z) = MvPolynomial.eval z := by
    ext v
    · simp
    · simp only [RingHom.comp_apply, freeze_X, apply_ite, eval_X, eval_C, ite_self]
  exact RingHom.congr_fun he P

theorem freeze_ne_zero (i : Fin 4) (z : Fin 11 → K) (P : Poly K)
    (hP : eval z P ≠ 0) : freeze i z P ≠ 0 := by
  intro he
  apply hP
  rw [← eval_freeze i z P, he, map_zero]

theorem raw_upper (S : Face8System K) (z : Fin 11 → K) (i : Fin 4) (v : Fin 4) :
    (initialOfCoords z).upperFaceS S i (v.castLE (by decide : 4 ≤ 8)) =
      z (rawIndex i v) := by
  fin_cases i <;> fin_cases v <;> rfl

theorem lower_frozen (i : Fin 4) (z : Fin 11 → K) (v : Fin 7) :
    freeze i z (X (lowerIndex (oppFace i) v)) = C (z (lowerIndex (oppFace i) v)) := by
  fin_cases i <;> fin_cases v <;> simp [pairs, rawIndex, lowerIndex, oppFace]

theorem lowerBS_frozen [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (z : Fin 11 → K) :
    freeze i z (lowerBS S (oppFace i)) = C (eval z (lowerBS S (oppFace i))) := by
  apply MvPolynomial.funext
  intro w
  have he : (MvPolynomial.eval w).comp (freeze i z) =
      MvPolynomial.eval (fun v ↦ if v ∈ pairs i then w v else z v) := by
    ext v
    · simp
    · by_cases hv : v ∈ pairs i <;> simp [hv]
  rw [← RingHom.comp_apply, he, eval_lowerBS hc.multiAffine, eval_C,
    eval_lowerBS hc.multiAffine]
  congr 1
  rw [lowerFace_coords, lowerFace_coords]
  congr 1
  apply congrArg inputFace
  funext v
  have hv : lowerIndex (oppFace i) v ∉ pairs i := by
    fin_cases i <;> fin_cases v <;> decide
  exact ite_eq_right hv

theorem upperAS_raw [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (P : Poly K)
    (hP : ∀ z, slope (S.upper i) ((initialOfCoords z).upperFaceS S i) = eval z P) :
    upperAS S i = (∏ k, lowerAS S (upperLow i k)) * P := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero_on_nonzero_locus
    (left_ne_zero_of_mul (regPolyS_ne_zero_of_hasClasses hc))
  intro z hz
  have hr (ℓ : Fin 4) : slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := by
    have hh := prod_ne_zero_iff.mp
      (show (∏ ℓ, eval z (lowerAS S ℓ)) ≠ 0 by simpa only [map_prod] using hz)
      ℓ (mem_univ ℓ)
    rwa [eval_lowerAS hc.multiAffine] at hh
  simp only [map_sub, eval_upperAS hc.multiAffine z i (fun k ↦ hr _),
    map_mul, map_prod, eval_lowerAS hc.multiAffine, hP, sub_self]

theorem freeze_upperAS_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (z : Fin 11 → K)
    (hz : ∀ v, z v ≠ 0) (hr : ∀ ℓ, eval z (lowerAS S ℓ) ≠ 0)
    (hiB : (c i).2 ≠ .binom) (hiS : (c i).2 ≠ .sbkp) :
    freeze i z (upperAS S i) ≠ 0 := by
  have hp : freeze i z (∏ k, lowerAS S (upperLow i k)) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun k _ ↦ freeze_ne_zero i z _ (hr _)
  have hQ := hc.2 i
  cases he : (c i).2 with
  | lin =>
    rw [he] at hQ
    obtain ⟨s,p,q,r,d,hs,hp',hq,hr',hQ⟩ := hQ.binomPurity_lin_parameters
    have heq : upperAS S i = (∏ k, lowerAS S (upperLow i k)) * C (s*p*q*r) := by
      apply upperAS_raw hc
      intro w
      simp only [hQ, class_lin_slope, eval_C]
    rw [heq, map_mul, freeze_C]
    exact mul_ne_zero hp (C_ne_zero.mpr (by positivity))
  | miwa =>
    rw [he] at hQ
    obtain ⟨a,b,ha,_,hQ⟩ := hQ.binomPurity_miwa_parameters
    have heq : upperAS S i = (∏ k, lowerAS S (upperLow i k)) *
        (C a * X (rawIndex i 0)) := by
      apply upperAS_raw hc
      intro w
      rw [hQ, class_miwa_slope]
      simp only [map_mul, eval_C, eval_X]
      rw [show (0 : Fin 8) = (0 : Fin 4).castLE (by decide) from rfl, raw_upper]
    rw [heq, map_mul]
    apply mul_ne_zero hp
    apply freeze_ne_zero
    simpa only [map_mul, eval_C, eval_X] using mul_ne_zero ha (hz _)
  | edge =>
    rw [he] at hQ
    obtain ⟨μ,a,b,d,hμ,ha,hb,hQ⟩ := hQ.binomPurity_edge_parameters
    let P : Poly K := C (μ*b) *
      (C a * X (rawIndex i 0) + C b * X (rawIndex i 2) + C d)
    have heq : upperAS S i = (∏ k, lowerAS S (upperLow i k)) * P := by
      apply upperAS_raw hc
      intro w
      simp only [hQ, slope_scale, class_edge_slope, P, map_mul, map_add, eval_C, eval_X]
      rw [show (0 : Fin 8) = (0 : Fin 4).castLE (by decide) from rfl,
        show (2 : Fin 8) = (2 : Fin 4).castLE (by decide) from rfl,
        raw_upper, raw_upper]
      ring
    rw [heq, map_mul]
    apply mul_ne_zero hp
    have h0 : rawIndex i 0 ∉ pairs i := by fin_cases i <;> decide
    have h2 : rawIndex i 2 ∈ pairs i := by fin_cases i <;> decide
    intro hP
    have hh := congrArg (fun Q : Poly K ↦
      eval (update 0 (rawIndex i 2) 1) Q - eval 0 Q) hP
    simp only [P, map_mul, map_add, freeze_C, freeze_X, h0, h2, ↓reduceIte,
      eval_C, eval_X, update_self, Pi.zero_apply, map_zero, sub_self] at hh
    apply mul_ne_zero (mul_ne_zero hμ hb) hb
    linear_combination hh
  | binom => exact (hiB he).elim
  | sbkp => exact (hiS he).elim

theorem upperNS_pair (S : Face8System K) (i : Fin 4) (s : Fin 3) :
    upperNS S 0 i (![4,5,6] s) = -lowerBS S (upperLow i s) := by
  fin_cases i <;> fin_cases s <;> rfl

theorem upperDS_pair (S : Face8System K) (i : Fin 4) (s : Fin 3) :
    upperDS S 1 i (![4,5,6] s) = lowerAS S (upperLow i s) := by
  fin_cases i <;> fin_cases s <;> rfl

theorem upperAS_binom {S : Face8System K} {i : Fin 4} {t : Fin 35} {κ μ : K}
    (hQ : S.upper i = fun f ↦ μ * evalP (binomialPoly t κ) f) :
    upperAS S i = C μ * ((∏ v ∈ (support t).erase 7, upperNS S 0 i v) *
      ∏ v ∈ (support t)ᶜ, upperDS S 1 i v) := by
  have hn : upperNS S 1 i = update (upperNS S 0 i) 7 1 := by
    fin_cases i <;> ext v <;> fin_cases v <;> rfl
  have hd : upperDS S 0 i = update (upperDS S 1 i) 7 0 := by
    fin_cases i <;> ext v <;> fin_cases v <;> rfl
  rw [upperAS, hQ, hn, hd, homog_binom_output_slope]
  rfl

theorem upperBS_binom {S : Face8System K} {i : Fin 4} {t : Fin 35} {κ μ : K}
    (hQ : S.upper i = fun f ↦ μ * evalP (binomialPoly t κ) f) :
    upperBS S i = -(C μ * C κ) * ((∏ v ∈ (support t)ᶜ, upperNS S 0 i v) *
      ∏ v ∈ (support t).erase 7, upperDS S 1 i v) := by
  have hn : upperNS S 0 i = update (upperNS S 0 i) 7 0 := by
    fin_cases i <;> ext v <;> fin_cases v <;> rfl
  have hd : upperDS S 1 i = update (upperDS S 1 i) 7 1 := by
    fin_cases i <;> ext v <;> fin_cases v <;> rfl
  change homog _ _ _ = _
  conv_lhs => rw [hQ, hn, hd, homog_binom_output_const]
  rfl

theorem freeze_upperDS_ne_zero {S : Face8System K} {i : Fin 4} {z : Fin 11 → K}
    (hr : ∀ ℓ, eval z (lowerAS S ℓ) ≠ 0) (j : Fin 4) (v : Fin 8) :
    freeze i z (upperDS S 1 j v) ≠ 0 := by
  fin_cases j <;> fin_cases v
  all_goals dsimp [upperDS]
  all_goals first
    | simpa only [map_one] using (one_ne_zero : (1 : Poly K) ≠ 0)
    | exact freeze_ne_zero i z _ (hr _)

theorem freeze_upperNS_ne_zero {S : Face8System K} {i : Fin 4} {z : Fin 11 → K}
    (hz : ∀ v, z v ≠ 0) (j : Fin 4) (s : Fin 3)
    (hb : ∀ ℓ, ℓ ≠ upperLow j s → eval z (lowerBS S ℓ) ≠ 0)
    {v : Fin 8} (hv : v ≠ 7) (hvs : v ≠ ![4,5,6] s) :
    freeze i z (upperNS S 0 j v) ≠ 0 := by
  fin_cases j <;> fin_cases s <;> fin_cases v
  all_goals dsimp [upperNS, upperLow] at *
  all_goals first
    | exact (hv rfl).elim
    | exact (hvs rfl).elim
    | exact freeze_ne_zero i z _ (by simpa only [eval_X] using hz _)
    | apply freeze_ne_zero i z
      simp only [map_neg, neg_ne_zero]
      exact hb _ (by decide)

/-- At an isolated lower zero, an adjacent binomial cannot put the zero
input in its denominator: the opposite non-binomial upper has nonzero slope. -/
theorem zero_slot_not_mem [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    {i j : Fin 4} (hiS : (c i).2 ≠ .sbkp) (hiB : (c i).2 ≠ .binom)
    {z : Fin 11 → K} (hz : BinomIsolatedLowerZero S (oppFace i) z)
    {t : Fin 35} {κ μ : K} (hκ : κ ≠ 0) (hμ : μ ≠ 0)
    (hQ : S.upper j = fun f ↦ μ * evalP (binomialPoly t κ) f)
    (s : Fin 3) (hs : upperLow j s = oppFace i) :
    ![4,5,6] s ∉ support t := by
  let φ := freeze i z
  let v : Fin 8 := ![4,5,6] s
  have hv7 : v ≠ 7 := by fin_cases s <;> decide
  have hn : φ (upperNS S 0 j v) = 0 := by
    rw [show upperNS S 0 j v = -lowerBS S (upperLow j s) from upperNS_pair S j s,
      hs, map_neg, lowerBS_frozen hc, hz.2.2.1, map_zero, neg_zero]
  have hA : φ (upperAS S i) ≠ 0 :=
    freeze_upperAS_ne_zero hc i z hz.1 hz.2.1 hiB hiS
  intro hv
  have hAj : φ (upperAS S j) = 0 := by
    rw [upperAS_binom hQ, map_mul, map_mul, map_prod,
      prod_eq_zero (mem_erase.mpr ⟨hv7, hv⟩) hn, zero_mul, mul_zero]
  have hBj : φ (upperBS S j) ≠ 0 := by
    rw [upperBS_binom hQ, map_mul, map_neg, map_mul, freeze_C, freeze_C,
      map_mul, map_prod, map_prod]
    apply mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr hμ) (C_ne_zero.mpr hκ)))
    apply mul_ne_zero
    · apply prod_ne_zero_iff.mpr
      intro w hw
      have hw7 : w ≠ 7 := by
        intro he
        exact (mem_compl.mp hw) (he ▸ (support_complement t).2.1)
      apply freeze_upperNS_ne_zero hz.1 j s (fun ℓ hℓ ↦ hz.2.2.2 ℓ (hs ▸ hℓ)) hw7
      intro he
      exact (mem_compl.mp hw) (he ▸ hv)
    · exact prod_ne_zero_iff.mpr fun w hw ↦
        freeze_upperDS_ne_zero hz.2.1 j w
  have he := congrArg φ (crossPolyS_eq_zero hc.multiAffine h j i)
  simp only [crossPolyS, map_sub, map_mul, map_zero, hAj, mul_zero, sub_zero] at he
  exact (mul_ne_zero hBj hA) he

/-- Input slot occupied by the solved lower face opposite a normal. -/
def slot : Fin 4 → Fin 4 → Fin 8 :=
  ![![7,6,5,4], ![6,7,5,4], ![6,5,7,4], ![6,5,4,7]]

theorem slot_injective (i : Fin 4) : Injective (slot i) := by
  fin_cases i <;> decide

theorem slot_pair {i j : Fin 4} (hne : j ≠ i) :
    ∃ s : Fin 3, slot i j = ![4,5,6] s ∧ upperLow i s = oppFace j := by
  fin_cases i <;> fin_cases j
  all_goals first | exact (hne rfl).elim | decide

theorem slot_den (S : Face8System K) {i j : Fin 4} (hne : j ≠ i) :
    upperDS S 1 i (slot i j) = lowerAS S (oppFace j) := by
  obtain ⟨s, hs, he⟩ := slot_pair hne
  rw [hs, upperDS_pair, he]

/-- Every non-binomial lower denominator occurs in the slope of each
binomial upper. Multiplicities are retained in this product statement. -/
theorem nonbinom_denominators_dvd [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (heq : ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom)
    {i : Fin 4} (hi : (c i).2 = .binom) :
    (∏ n ∈ (BinomialPurity.normals c)ᶜ, lowerAS S (oppFace n)) ∣ upperAS S i := by
  obtain ⟨t,κ,μ,_,hκ,hμ,hQ⟩ := (hi ▸ hc.2 i).binomPurity_parameters
  have hni {n : Fin 4} (hn : n ∈ (BinomialPurity.normals c)ᶜ) : n ≠ i := by
    intro he
    exact (mem_compl.mp hn) ((BinomialPurity.mem_normals c n).mpr (he ▸ (heq i).mpr hi))
  have hsub : ((BinomialPurity.normals c)ᶜ.image (slot i)) ⊆ (support t)ᶜ := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    obtain ⟨s, hs, hs'⟩ := slot_pair (hni hn)
    rw [hs, mem_compl]
    obtain ⟨z,hz⟩ := binom_lower_zero_separation hc n (hS n).1
      (fun hb ↦ (mem_compl.mp hn) ((BinomialPurity.mem_normals c n).mpr hb))
    exact zero_slot_not_mem hc h (hS n).2
      (fun hb ↦ (mem_compl.mp hn) ((BinomialPurity.mem_normals c n).mpr ((heq n).mpr hb)))
      hz hκ hμ hQ s hs'
  rw [upperAS_binom hQ]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_right
  have hd := prod_dvd_prod_of_subset _ _ (upperDS S 1 i) hsub
  rw [prod_image (fun n _ m _ hnm ↦ slot_injective i hnm)] at hd
  convert hd using 1
  exact prod_congr rfl fun n hn ↦ (slot_den S (hni hn)).symm

/-- Cancellation retains the extra denominator at the omitted normal,
even when several lower faces have the same pole. -/
theorem cancel_denominator [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) (i j : Fin 4)
    (D A U : Poly K) (hD : D ≠ 0)
    (hi : upperAS S i = D * U) (hj : D * A ∣ upperAS S j)
    {R : Type*} [CommRing R] [IsDomain R] (φ : Poly K →+* R)
    (hA : φ A = 0) (hU : φ U ≠ 0) (hB : φ (upperBS S j) ≠ 0) : False := by
  obtain ⟨V,hV⟩ := hj
  have he := sub_eq_zero.mp (crossPolyS_eq_zero hc.multiAffine h j i)
  rw [hi,hV] at he
  have he' : D * (upperBS S j * U) = D * (upperBS S i * (A * V)) := by
    linear_combination he
  have hh := congrArg φ (mul_left_cancel₀ hD he')
  simp only [map_mul,hA,zero_mul,mul_zero] at hh
  exact mul_ne_zero hB hU hh

/-- Substitute a rational graph for the corner coordinate. -/
def cornerSubst (g : Poly K) : Poly K →+* Poly K := eval₂Hom C (update X 0 g)

@[simp] theorem cornerSubst_C (g : Poly K) (a : K) : cornerSubst g (C a) = C a := by
  simp [cornerSubst]

@[simp] theorem cornerSubst_raw (g : Poly K) (i : Fin 4) (v : Fin 4) :
    cornerSubst g (X (rawIndex i v)) = X (rawIndex i v) := by
  fin_cases i <;> fin_cases v <;> simp [cornerSubst,rawIndex]

theorem upperAS_has_raw_factor [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4)
    (hiB : (c i).2 ≠ .binom) (hiS : (c i).2 ≠ .sbkp) :
    ∃ P : Poly K, P ≠ 0 ∧ (∀ g, cornerSubst g P = P) ∧
      upperAS S i = (∏ k, lowerAS S (upperLow i k)) * P := by
  have hA : upperAS S i ≠ 0 :=
    prod_ne_zero_iff.mp (right_ne_zero_of_mul (regPolyS_ne_zero_of_hasClasses hc)) i (mem_univ i)
  suffices ∃ P : Poly K, (∀ g, cornerSubst g P = P) ∧
      upperAS S i = (∏ k, lowerAS S (upperLow i k)) * P by
    obtain ⟨P,hP,he⟩ := this
    exact ⟨P, right_ne_zero_of_mul (he ▸ hA), hP, he⟩
  have hQ := hc.2 i
  cases he : (c i).2 with
  | lin =>
    rw [he] at hQ
    obtain ⟨s,p,q,r,d,_,_,_,_,hQ⟩ := hQ.binomPurity_lin_parameters
    refine ⟨C (s*p*q*r), fun g ↦ cornerSubst_C g _, upperAS_raw hc i _ ?_⟩
    intro z
    simp only [hQ,class_lin_slope,eval_C]
  | miwa =>
    rw [he] at hQ
    obtain ⟨a,b,_,_,hQ⟩ := hQ.binomPurity_miwa_parameters
    refine ⟨C a * X (rawIndex i 0), by intro g; simp, upperAS_raw hc i _ ?_⟩
    intro z
    simp only [hQ,class_miwa_slope,map_mul,eval_C,eval_X]
    rw [show (0 : Fin 8) = (0 : Fin 4).castLE (by decide) from rfl,raw_upper]
  | edge =>
    rw [he] at hQ
    obtain ⟨μ,a,b,d,_,_,_,hQ⟩ := hQ.binomPurity_edge_parameters
    refine ⟨C (μ*b) * (C a * X (rawIndex i 0) + C b * X (rawIndex i 2) + C d),
      by intro g; simp, upperAS_raw hc i _ ?_⟩
    intro z
    simp only [hQ,slope_scale,class_edge_slope,map_mul,map_add,eval_C,eval_X]
    rw [show (0 : Fin 8) = (0 : Fin 4).castLE (by decide) from rfl,
      show (2 : Fin 8) = (2 : Fin 4).castLE (by decide) from rfl,raw_upper,raw_upper]
    ring
  | binom => exact (hiB he).elim
  | sbkp => exact (hiS he).elim

theorem lowerAS_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (ℓ : Fin 4) : lowerAS S ℓ ≠ 0 :=
  prod_ne_zero_iff.mp (left_ne_zero_of_mul (regPolyS_ne_zero_of_hasClasses hc)) ℓ (mem_univ ℓ)

theorem upper_lower_product (S : Face8System K) (i : Fin 4) :
    lowerAS S (oppFace i) * (∏ k, lowerAS S (upperLow i k)) =
      ∏ n, lowerAS S (oppFace n) := by
  fin_cases i <;> simp [Fin.prod_univ_three,Fin.prod_univ_four,oppFace,upperLow]
  all_goals ring

/-- Split the opposite upper slope into the denominators of the other
non-binomial normals and a factor involving only binomial denominators. -/
theorem upperAS_split [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) {i : Fin 4} (hi : i ∉ BinomialPurity.normals c)
    (P : Poly K) (hP : upperAS S i = (∏ k, lowerAS S (upperLow i k)) * P) :
    upperAS S i =
      (∏ n ∈ ((BinomialPurity.normals c)ᶜ.erase i), lowerAS S (oppFace n)) *
        ((∏ n ∈ BinomialPurity.normals c, lowerAS S (oppFace n)) * P) := by
  let A := fun n ↦ lowerAS S (oppFace n)
  have hp := prod_mul_prod_compl (BinomialPurity.normals c) A
  have he := mul_prod_erase (BinomialPurity.normals c)ᶜ A (mem_compl.mpr hi)
  have ht := upper_lower_product S i
  apply mul_left_cancel₀ (lowerAS_ne_zero hc (oppFace i))
  rw [hP]
  dsimp only [A] at hp he
  linear_combination P * ht - P * hp -
    P * (∏ n ∈ BinomialPurity.normals c, lowerAS S (oppFace n)) * he

theorem lowerBS_lin [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {s p q r d : K} (hQ : S.lower ℓ = evalP (u0AffPoly s p q r d)) :
    lowerBS S ℓ = C s *
      (X (lowerIndex ℓ 0) + C p * X (lowerIndex ℓ 1) + C q * X (lowerIndex ℓ 2) +
        C r * X (lowerIndex ℓ 3) + C (p*q) * X (lowerIndex ℓ 4) +
        C (p*r) * X (lowerIndex ℓ 5) + C (q*r) * X (lowerIndex ℓ 6)) + C d := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerBS hS,hQ]
  change faceConst (evalP (u0AffPoly s p q r d)) ((initialOfCoords z).lowerFace ℓ) = _
  rw [class_lin_const,lowerFace_coords]
  simp only [map_mul,map_add,eval_C,eval_X]
  rfl

theorem lowerBS_miwa [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {a b : K} (hQ : S.lower ℓ = miwa a b (-b) b) :
    lowerBS S ℓ = C b * (X (lowerIndex ℓ 1) * X (lowerIndex ℓ 6) -
      X (lowerIndex ℓ 2) * X (lowerIndex ℓ 5) + X (lowerIndex ℓ 3) * X (lowerIndex ℓ 4)) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerBS hS,hQ]
  change faceConst (miwa a b (-b) b) ((initialOfCoords z).lowerFace ℓ) = _
  rw [class_miwa_const,lowerFace_coords]
  simp only [map_mul,map_add,map_sub,eval_C,eval_X]
  rfl

theorem lowerBS_edge [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {μ a b d : K}
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    lowerBS S ℓ = C μ *
      ((C a * X (lowerIndex ℓ 0) + C b * X (lowerIndex ℓ 2) + C d) *
          (C a * X (lowerIndex ℓ 5) + C d) -
        (C a * X (lowerIndex ℓ 1) + C b * X (lowerIndex ℓ 4) + C d) *
          (C a * X (lowerIndex ℓ 3) + C b * X (lowerIndex ℓ 6) + C d)) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerBS hS,hQ]
  change faceConst (fun f ↦ μ * evalP (u0EdgeQuad a b d) f)
    ((initialOfCoords z).lowerFace ℓ) = _
  rw [faceConst_scale,class_edge_const,lowerFace_coords]
  simp only [map_mul,map_add,map_sub,eval_C,eval_X]
  rfl

theorem lower_binom_coefficients [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {t : Fin 35} {κ μ : K}
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (binomialPoly t κ) f) :
    lowerAS S ℓ = C μ * ∏ v ∈ (support t).erase 7, lowerVec 0 ℓ v ∧
    lowerBS S ℓ = -(C μ * C κ) * ∏ v ∈ (support t)ᶜ, lowerVec 0 ℓ v := by
  have hv (z : Fin 11 → K) (v : Fin 8) :
      eval z (lowerVec 0 ℓ v) = (initialOfCoords z).lowerFace ℓ v := by
    fin_cases ℓ <;> fin_cases v <;> simp [lowerVec,Initial.lowerFace,initialOfCoords] <;> rfl
  constructor
  · apply MvPolynomial.funext
    intro z
    rw [eval_lowerAS hS,hQ,class_binom_slope]
    simp only [map_mul,map_prod,eval_C,hv]
  · apply MvPolynomial.funext
    intro z
    rw [eval_lowerBS hS,hQ]
    change faceConst (fun f ↦ μ * evalP (binomialPoly t κ) f)
      ((initialOfCoords z).lowerFace ℓ) = _
    rw [class_binom_const]
    simp only [map_mul,map_neg,map_prod,eval_C,hv]

theorem affine_two_ne_zero (v w : Fin 11) (hvw : v ≠ w) {a b d : K} (ha : a ≠ 0) :
    (C a * X v + C b * X w + C d : Poly K) ≠ 0 := by
  intro he
  have hh := congrArg (fun P : Poly K ↦ eval (update 0 v 1) P - eval 0 P) he
  simp only [map_add,map_mul,eval_C,eval_X,update_self,update_of_ne hvw.symm,
    Pi.zero_apply,map_zero,sub_self] at hh
  apply ha
  linear_combination hh

theorem cornerSubst_coord_ne_zero {g : Poly K} (hg : g ≠ 0) (v : Fin 11) :
    cornerSubst g (X v) ≠ 0 := by
  by_cases hv : v = 0
  · simpa [cornerSubst,hv] using hg
  · simp [cornerSubst,update_of_ne hv]

theorem cornerSubst_binom_ne_zero [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) (hQ : ClassForm .binom (S.lower ℓ)) {g : Poly K} (hg : g ≠ 0) :
    cornerSubst g (lowerAS S ℓ) ≠ 0 ∧ cornerSubst g (lowerBS S ℓ) ≠ 0 := by
  obtain ⟨t,κ,μ,_,hκ,hμ,hQ⟩ := hQ.binomPurity_parameters
  obtain ⟨hA,hB⟩ := lower_binom_coefficients hS ℓ hQ
  have hv (v : Fin 8) (hv : v ≠ 7) : cornerSubst g (lowerVec 0 ℓ v) ≠ 0 := by
    fin_cases ℓ <;> fin_cases v
    all_goals first | exact (hv rfl).elim | exact cornerSubst_coord_ne_zero hg _
  constructor
  · rw [hA,map_mul,cornerSubst_C,map_prod]
    exact mul_ne_zero (C_ne_zero.mpr hμ)
      (prod_ne_zero_iff.mpr fun v hv' ↦ hv v (mem_erase.mp hv').1)
  · rw [hB,map_mul,map_neg,map_mul,cornerSubst_C,cornerSubst_C,map_prod]
    apply mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr hμ) (C_ne_zero.mpr hκ)))
    apply prod_ne_zero_iff.mpr
    intro v hv'
    apply hv
    intro he
    exact (mem_compl.mp hv') (he ▸ (support_complement t).2.1)

/-- A corner graph involving only a single coordinate cannot annihilate a
non-Schwarzian lower numerator. -/
theorem cornerSubst_lowerBS_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (hS : ∀ n, (c n).1 ≠ .sbkp)
    (m : Fin 4) (u w : K) (hg : (C u * X (singleIndex m) + C w : Poly K) ≠ 0)
    (ℓ : Fin 4) : cornerSubst (C u * X (singleIndex m) + C w) (lowerBS S ℓ) ≠ 0 := by
  let g : Poly K := C u * X (singleIndex m) + C w
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace ℓ)
  cases he : (c (oppFace ℓ)).1 with
  | lin =>
    rw [he] at hQ
    obtain ⟨s,p,q,r,d,hs,hp,hq,_,hQ⟩ := hQ.binomPurity_lin_parameters
    rw [lowerBS_lin hc.multiAffine ℓ hQ]
    intro hz
    have hd := congrArg (pderiv (lowerIndex ℓ 4)) hz
    fin_cases ℓ <;> fin_cases m
    all_goals simp [cornerSubst,singleIndex,lowerIndex,hs,hp,hq] at hd
  | miwa =>
    rw [he] at hQ
    obtain ⟨a,b,_,hb,hQ⟩ := hQ.binomPurity_miwa_parameters
    rw [lowerBS_miwa hc.multiAffine ℓ hQ]
    have hfix : cornerSubst g
        (C b * (X (lowerIndex ℓ 1) * X (lowerIndex ℓ 6) -
          X (lowerIndex ℓ 2) * X (lowerIndex ℓ 5) +
          X (lowerIndex ℓ 3) * X (lowerIndex ℓ 4))) =
        C b * (X (lowerIndex ℓ 1) * X (lowerIndex ℓ 6) -
          X (lowerIndex ℓ 2) * X (lowerIndex ℓ 5) +
          X (lowerIndex ℓ 3) * X (lowerIndex ℓ 4)) := by
      fin_cases ℓ <;> simp [cornerSubst,lowerIndex]
    rw [hfix]
    let z : Fin 11 → K := extend (lowerIndex ℓ) ![0,1,0,0,0,0,1] 0
    have hz (v : Fin 7) : z (lowerIndex ℓ v) = ![0,1,0,0,0,0,1] v :=
      (lowerIndex_injective ℓ).extend_apply _ _ v
    intro hz'
    have hh := congrArg (MvPolynomial.eval z) hz'
    simp [hz] at hh
    exact hb hh
  | edge =>
    rw [he] at hQ
    obtain ⟨μ,a,b,d,hμ,ha,_,hQ⟩ := hQ.binomPurity_edge_parameters
    let E : Poly K := C a * g + C b * X (lowerIndex ℓ 2) + C d
    let Y₁ : Poly K := C a * X (lowerIndex ℓ 1) + C b * X (lowerIndex ℓ 4) + C d
    let Y₃ : Poly K := C a * X (lowerIndex ℓ 3) + C b * X (lowerIndex ℓ 6) + C d
    have hform : cornerSubst g (lowerBS S ℓ) =
        C μ * (E * (C a * X (lowerIndex ℓ 5) + C d) - Y₁ * Y₃) := by
      rw [lowerBS_edge hc.multiAffine ℓ hQ]
      fin_cases ℓ <;> simp [cornerSubst,lowerIndex,E,Y₁,Y₃]
    have hder : pderiv (lowerIndex ℓ 5) (cornerSubst g (lowerBS S ℓ)) = C μ * C a * E := by
      rw [hform]
      fin_cases ℓ <;> fin_cases m
      all_goals simp [E,Y₁,Y₃,g,singleIndex,lowerIndex]
      all_goals ring
    intro hz
    have hE : E = 0 := by
      have hh : C μ * C a * E = 0 := by rw [← hder,hz,map_zero]
      exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (C_ne_zero.mpr hμ) (C_ne_zero.mpr ha))
    have hY₁ : Y₁ ≠ 0 := affine_two_ne_zero _ _
      (fun h ↦ (by decide : (1 : Fin 7) ≠ 4) ((lowerIndex_injective ℓ) h)) ha
    have hY₃ : Y₃ ≠ 0 := affine_two_ne_zero _ _
      (fun h ↦ (by decide : (3 : Fin 7) ≠ 6) ((lowerIndex_injective ℓ) h)) ha
    rw [hform,hE,zero_mul,zero_sub,mul_neg,neg_eq_zero] at hz
    exact mul_ne_zero (C_ne_zero.mpr hμ) (mul_ne_zero hY₁ hY₃) hz
  | binom =>
    rw [he] at hQ
    exact (cornerSubst_binom_ne_zero hc.multiAffine ℓ hQ hg).2
  | sbkp => exact (hS _ he).elim

theorem binom_upperBS_map_ne_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (heq : ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom)
    {R : Type*} [CommRing R] [IsDomain R] (φ : Poly K →+* R)
    (hC : ∀ a : K, a ≠ 0 → φ (C a) ≠ 0)
    (hX : ∀ v, φ (X v) ≠ 0) (hB : ∀ ℓ, φ (lowerBS S ℓ) ≠ 0)
    (hA : ∀ ℓ, ClassForm .binom (S.lower ℓ) → φ (lowerAS S ℓ) ≠ 0)
    {j : Fin 4} (hj : (c j).2 = .binom) : φ (upperBS S j) ≠ 0 := by
  obtain ⟨t,κ,μ,_,hκ,hμ,hQ⟩ := (hj ▸ hc.2 j).binomPurity_parameters
  have hy (s : Fin 3) (hs : ![4,5,6] s ∈ support t) :
      ClassForm .binom (S.lower (upperLow j s)) := by
    let n := oppFace (upperLow j s)
    have hn : (c n).1 = .binom := by
      by_contra hn
      obtain ⟨z,hz⟩ := binom_lower_zero_separation hc n (hS n).1 hn
      exact zero_slot_not_mem hc h (hS n).2 (fun hu ↦ hn ((heq n).mpr hu))
        hz hκ hμ hQ s (oppFace_oppFace _).symm hs
    have hh : ClassForm .binom (S.lower (oppFace n)) := hn ▸ hc.1 n
    simpa only [n,oppFace_oppFace] using hh
  rw [upperBS_binom hQ,map_mul,map_neg,map_mul,map_mul,map_prod,map_prod]
  apply mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hC μ hμ) (hC κ hκ)))
  apply mul_ne_zero
  · apply prod_ne_zero_iff.mpr
    intro v hv
    have hv7 : v ≠ 7 := fun he ↦ (mem_compl.mp hv) (he ▸ (support_complement t).2.1)
    fin_cases j <;> fin_cases v
    all_goals dsimp [upperNS]
    all_goals first
      | exact (hv7 rfl).elim
      | exact hX _
      | simpa only [map_neg,neg_ne_zero] using hB _
  · apply prod_ne_zero_iff.mpr
    intro v hv
    have hv7 := (mem_erase.mp hv).1
    have hvt := (mem_erase.mp hv).2
    fin_cases j <;> fin_cases v
    all_goals dsimp [upperDS,upperLow] at *
    all_goals first
      | exact (hv7 rfl).elim
      | simpa only [map_one] using (one_ne_zero : (1 : R) ≠ 0)
      | exact hA _ (hy 0 hvt)
      | exact hA _ (hy 1 hvt)
      | exact hA _ (hy 2 hvt)

theorem lowerAS_edge [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (ℓ : Fin 4) {μ a b d : K}
    (hQ : S.lower ℓ = fun f ↦ μ * evalP (u0EdgeQuad a b d) f) :
    lowerAS S ℓ = C (μ*b) * (C a * X 0 + C b * X (lowerIndex ℓ 2) + C d) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerAS hS,hQ,slope_scale,class_edge_slope,lowerFace_coords]
  simp only [map_mul,map_add,eval_C,eval_X]
  change μ * (b * (a * z (lowerIndex ℓ 0) + b * z (lowerIndex ℓ 2) + d)) = _
  have h0 : lowerIndex ℓ 0 = 0 := by fin_cases ℓ <;> rfl
  rw [h0]
  ring

/-- A mixed system with the same binomial normals on both sides has no
edge lower face. The common denominator factors cancel before specialization. -/
theorem not_edge_lower [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (heq : ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom)
    {j : Fin 4} (hj : (c j).2 = .binom) (i : Fin 4) : (c i).1 ≠ .edge := by
  intro hi
  have hiB : (c i).1 ≠ .binom := by rw [hi]; decide
  have hiU : (c i).2 ≠ .binom := fun hU ↦ hiB ((heq i).mpr hU)
  obtain ⟨μ,a,b,d,_,ha,hb,hQ⟩ := (hi ▸ hc.1 i).binomPurity_edge_parameters
  let m : Fin 4 := ![2,2,1,1] i
  let g : Poly K := C (-b/a) * X (singleIndex m) + C (-d/a)
  have hmid : lowerIndex (oppFace i) 2 = singleIndex m := by fin_cases i <;> rfl
  have hm0 : ∀ n : Fin 4, singleIndex n ≠ (0 : Fin 11) := by decide
  have hg : g ≠ 0 := by
    simpa only [C_0,zero_mul,add_zero] using
      affine_two_ne_zero (singleIndex m) 0 (hm0 m) (a := -b/a) (b := 0) (d := -d/a)
        (div_ne_zero (neg_ne_zero.mpr hb) ha)
  let φ := cornerSubst g
  have hzero : φ (lowerAS S (oppFace i)) = 0 := by
    rw [lowerAS_edge hc.multiAffine (oppFace i) hQ]
    apply MvPolynomial.funext
    intro z
    simp only [φ,cornerSubst,map_mul,map_add,eval₂Hom_C,eval₂Hom_X',
      update_self,eval_C,map_zero]
    rw [update_of_ne (by rw [hmid]; exact hm0 m),hmid]
    simp only [g,map_add,map_mul,eval_C,eval_X]
    field_simp [ha]
    ring
  obtain ⟨P,hP,hfix,hAP⟩ := upperAS_has_raw_factor hc i hiU (hS i).2
  let D : Poly K := ∏ n ∈ (BinomialPurity.normals c)ᶜ.erase i, lowerAS S (oppFace n)
  let U : Poly K := (∏ n ∈ BinomialPurity.normals c, lowerAS S (oppFace n)) * P
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun n _ ↦ lowerAS_ne_zero hc _
  have hU : φ U ≠ 0 := by
    rw [show φ U = (∏ n ∈ BinomialPurity.normals c, φ (lowerAS S (oppFace n))) * P by
      simp only [U,map_mul,map_prod,φ,hfix]]
    apply mul_ne_zero _ hP
    apply prod_ne_zero_iff.mpr
    intro n hn
    exact (cornerSubst_binom_ne_zero hc.multiAffine _
      (((BinomialPurity.mem_normals c n).mp hn) ▸ hc.1 n) hg).1
  have hdiv : D * lowerAS S (oppFace i) ∣ upperAS S j := by
    have hd := nonbinom_denominators_dvd hc h hS heq hj
    rw [← mul_prod_erase (BinomialPurity.normals c)ᶜ
      (fun n ↦ lowerAS S (oppFace n)) (mem_compl.mpr
        (fun hn ↦ hiB ((BinomialPurity.mem_normals c i).mp hn)))] at hd
    simpa only [D,mul_comm] using hd
  have hBj : φ (upperBS S j) ≠ 0 := binom_upperBS_map_ne_zero hc h hS heq φ
    (fun x hx ↦ by simpa only [φ,cornerSubst_C] using C_ne_zero.mpr hx)
    (cornerSubst_coord_ne_zero hg)
    (cornerSubst_lowerBS_ne_zero hc (fun n ↦ (hS n).1) m (-b/a) (-d/a) hg)
    (fun ℓ hℓ ↦ (cornerSubst_binom_ne_zero hc.multiAffine ℓ hℓ hg).1) hj
  exact cancel_denominator hc h i j D _ U hD
    (upperAS_split hc (fun hn ↦ hiB ((BinomialPurity.mem_normals c i).mp hn)) P hAP)
    hdiv φ hzero hU hBj

def localDegree (i ℓ : Fin 4) : Fin 8 → Fin 11 →₀ ℕ :=
  inputFace (fun v ↦ if lowerIndex ℓ v ∈ pairs i then Finsupp.single (lowerIndex ℓ v) 1 else 0)

def localScalar (i ℓ : Fin 4) (z : Fin 11 → K) : Fin 8 → K :=
  inputFace (fun v ↦ if lowerIndex ℓ v ∈ pairs i then 1 else z (lowerIndex ℓ v))

theorem freeze_lowerVec (i ℓ : Fin 4) (z : Fin 11 → K) (v : Fin 8) :
    freeze i z (lowerVec 0 ℓ v) = monomial (localDegree i ℓ v) (localScalar i ℓ z v) := by
  have hshape : lowerVec (0 : Poly K) ℓ = inputFace (X ∘ lowerIndex ℓ) := by
    fin_cases ℓ <;> ext j <;> fin_cases j <;> rfl
  rw [hshape]
  refine Fin.lastCases ?_ (fun j ↦ ?_) v
  · simp [localDegree,localScalar]
  · simp only [localDegree,localScalar,inputFace_castSucc,Function.comp_apply,freeze_X]
    by_cases hj : lowerIndex ℓ j ∈ pairs i <;> simp only [hj,↓reduceIte] <;> rfl

theorem prod_monomial {α : Type*} (s : Finset α) (d : α → Fin 11 →₀ ℕ) (a : α → K) :
    (∏ v ∈ s, monomial (d v) (a v)) = monomial (∑ v ∈ s, d v) (∏ v ∈ s, a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih => simp [hv,ih,monomial_mul_monomial]

/-- On the frozen chart both binomial coefficients are monomials. Their
exponent vectors add to the indicator of the entering pair coordinates. -/
theorem freeze_binom_monomials [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (i ℓ : Fin 4) (z : Fin 11 → K) (hQ : ClassForm .binom (S.lower ℓ))
    (hA : eval z (lowerAS S ℓ) ≠ 0) (hB : eval z (lowerBS S ℓ) ≠ 0) :
    ∃ d e : Fin 11 →₀ ℕ, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
      freeze i z (lowerAS S ℓ) = monomial d a ∧
      freeze i z (lowerBS S ℓ) = monomial e b ∧
      d + e = ∑ v : Fin 8, localDegree i ℓ v := by
  obtain ⟨t,κ,μ,_,_,_,hQ⟩ := hQ.binomPurity_parameters
  obtain ⟨hAp,hBp⟩ := lower_binom_coefficients hS ℓ hQ
  let d := ∑ v ∈ (support t).erase 7, localDegree i ℓ v
  let e := ∑ v ∈ (support t)ᶜ, localDegree i ℓ v
  let a := μ * ∏ v ∈ (support t).erase 7, localScalar i ℓ z v
  let b := -(μ*κ) * ∏ v ∈ (support t)ᶜ, localScalar i ℓ z v
  have hd : freeze i z (lowerAS S ℓ) = monomial d a := by
    rw [hAp,map_mul,freeze_C,map_prod]
    simp only [freeze_lowerVec,prod_monomial,C_mul_monomial]
    rfl
  have he : freeze i z (lowerBS S ℓ) = monomial e b := by
    rw [hBp,map_mul,map_neg,map_mul,freeze_C,freeze_C,map_prod]
    simp only [freeze_lowerVec,prod_monomial,← map_mul C,← map_neg C,
      C_mul_monomial]
    rfl
  refine ⟨d,e,a,b,?_,?_,hd,he,?_⟩
  · intro ha
    exact freeze_ne_zero i z _ hA (by rw [hd,ha,map_zero])
  · intro hb
    exact freeze_ne_zero i z _ hB (by rw [he,hb,map_zero])
  · have h7 := sum_erase_add (support t) (localDegree i ℓ) (support_complement t).2.1
    have hz : localDegree i ℓ 7 = 0 := rfl
    dsimp only [d,e]
    rw [show (∑ v ∈ (support t).erase 7,localDegree i ℓ v) =
      ∑ v ∈ support t,localDegree i ℓ v by simpa only [hz,add_zero] using h7]
    exact sum_add_sum_compl _ _

theorem local_degree_apply (i ℓ : Fin 4) (v : Fin 11) :
    (∑ r : Fin 8, localDegree i ℓ r) v =
      ∑ r : Fin 7, if lowerIndex ℓ r ∈ pairs i ∧ lowerIndex ℓ r = v then 1 else 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [localDegree,inputFace,Fin.snoc_castSucc,Fin.snoc_last,add_zero]
  rw [Finset.sum_apply']
  apply sum_congr rfl
  intro r _
  by_cases hr : lowerIndex ℓ r ∈ pairs i <;> by_cases hv : lowerIndex ℓ r = v
  all_goals simp_all

/-- Each binomial entering the upper face contains two of its pair
coordinates, leaving one available after any target coordinate is excluded. -/
theorem private_pair_degree : ∀ (i : Fin 4) (k : Fin 3) (w : Fin 11),
    ∃ v : Fin 11, v ≠ w ∧ v ≠ rawIndex i (![3,2,1] k) ∧
      (∑ r : Fin 8, localDegree i (upperLow i k) r) v = 1 := by
  intro i k w
  simp_rw [local_degree_apply]
  revert i k w
  decide

/-- Complementary exponents cannot match a coefficient whose degree is
unchanged in one of their pair coordinates. -/
theorem complementary_coeff_zero (d e f r : Fin 11 →₀ ℕ) (v w : Fin 11)
    (hvw : v ≠ w) (hr : r v = 0) (hde : d v + e v = 1) (b : K) :
    (monomial (e + f + r) b).coeff (d + f + Finsupp.single w 1) = 0 := by
  have hn : e + f + r ≠ d + f + Finsupp.single w 1 := by
    intro he
    have hh := congrArg (fun q : Fin 11 →₀ ℕ ↦ q v) he
    simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne hvw,hr,add_zero] at hh
    omega
  simp [coeff_monomial,hn]

theorem pderiv_prod_zero {α : Type*} (s : Finset α) (v : Fin 11) (f : α → Poly K)
    (hf : ∀ x ∈ s, pderiv v (f x) = 0) : pderiv v (∏ x ∈ s,f x) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pderiv_one
  | @insert x s hx ih =>
    rw [prod_insert hx,pderiv_mul,hf x (mem_insert_self _ _),
      ih (fun y hy ↦ hf y (mem_insert_of_mem hy))]
    simp

theorem lowerBS_missing_pair_coeff (S : Face8System K) (i ℓ : Fin 4)
    (z : Fin 11 → K) (w : Fin 11) (hw : ∀ v, lowerIndex ℓ v ≠ w) :
    (freeze i z (lowerBS S ℓ)).coeff (Finsupp.single w 1) = 0 := by
  have hV (r : Fin 8) : pderiv w (freeze i z (lowerVec 0 ℓ r)) = 0 := by
    have hshape : lowerVec (0 : Poly K) ℓ = inputFace (X ∘ lowerIndex ℓ) := by
      fin_cases ℓ <;> ext j <;> fin_cases j <;> rfl
    rw [hshape]
    refine Fin.lastCases ?_ (fun r ↦ ?_) r
    · rw [show inputFace (X ∘ lowerIndex ℓ) (Fin.last 7) = (0 : Poly K) from
        @Fin.snoc_last 7 (fun _ ↦ Poly K) 0 (X ∘ lowerIndex ℓ)]
      simp
    · rw [inputFace_castSucc,Function.comp_apply,freeze_X]
      split_ifs <;> simp [pderiv_X_of_ne (hw r)]
  have hd : pderiv w (freeze i z (lowerBS S ℓ)) = 0 := by
    simp only [lowerBS,homog,map_sum,map_mul,map_prod,algebraMap_eq,freeze_C,Pi.one_apply]
    apply Finset.sum_eq_zero
    intro T _
    rw [pderiv_C_mul,pderiv_mul,pderiv_prod_zero _ _ _ (fun r _ ↦ hV r)]
    have hh : pderiv w (∏ r ∈ Tᶜ,freeze i z (1 - lowerVec 0 ℓ r)) = 0 := by
      apply pderiv_prod_zero
      intro r _
      simp only [map_sub,map_one,pderiv_one,hV,map_sub,sub_self]
    rw [hh]
    simp
  have hh := congrArg (fun P : Poly K ↦ P.coeff 0) hd
  simpa only [coeff_pderiv,zero_add,Finsupp.zero_apply,Nat.cast_zero,zero_add,mul_one,
    AddMonoidAlgebra.coeff_zero,Pi.zero_apply] using hh

def cofactor (A : Fin 3 → Poly K) (k : Fin 3) : Poly K := ∏ r ∈ univ.erase k,A r

theorem upperBS_sparse [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (i : Fin 4) (R : Poly K) (q : Fin 3 → Poly K)
    (hR : ∀ z, faceConst (S.upper i) ((initialOfCoords z).upperFaceS S i) =
      eval z R + ∑ k, eval z (q k) * (initialOfCoords z).lowerSolveS S (upperLow i k)) :
    upperBS S i = (∏ k,lowerAS S (upperLow i k)) * R -
      ∑ k,q k * lowerBS S (upperLow i k) *
        cofactor (fun r ↦ lowerAS S (upperLow i r)) k := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero_on_nonzero_locus
    (left_ne_zero_of_mul (regPolyS_ne_zero_of_hasClasses hc))
  intro z hz
  have hr (ℓ : Fin 4) : eval z (lowerAS S ℓ) ≠ 0 :=
    prod_ne_zero_iff.mp (show (∏ ℓ,eval z (lowerAS S ℓ)) ≠ 0 by simpa only [map_prod] using hz)
      ℓ (mem_univ ℓ)
  have hr' (ℓ : Fin 4) : slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := by
    simpa only [eval_lowerAS hc.multiAffine] using hr ℓ
  simp only [faceConst] at hR
  simp only [map_sub,eval_upperBS hc.multiAffine z i (fun k ↦ hr' _),hR,map_mul,map_prod,
    map_sum,cofactor,Initial.lowerSolveS,solve_eq_neg_faceConst_div,faceConst,
    ← eval_lowerAS hc.multiAffine,← eval_lowerBS hc.multiAffine]
  have h0 : (univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have h1 : (univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have h2 : (univ : Finset (Fin 3)).erase 2 = {0,1} := by decide
  simp [Fin.sum_univ_three,Fin.prod_univ_three,h0,h1,h2]
  field_simp [hr (upperLow i 0),hr (upperLow i 1),hr (upperLow i 2)]
  ring

def linRaw (i : Fin 4) (s p q r d : K) : Poly K :=
  C s * (X (rawIndex i 0) + C p * X (rawIndex i 1) + C q * X (rawIndex i 2) +
    C r * X (rawIndex i 3)) + C d

theorem upperBS_lin [Infinite K] {c : ClassWord} {S : Face8System K} (hc : HasClasses c S)
    (i : Fin 4) {s p q r d : K} (hQ : S.upper i = evalP (u0AffPoly s p q r d)) :
    upperBS S i = (∏ k,lowerAS S (upperLow i k)) * linRaw i s p q r d -
      ∑ k, (![C (s*p*q),C (s*p*r),C (s*q*r)] k) * lowerBS S (upperLow i k) *
        cofactor (fun t ↦ lowerAS S (upperLow i t)) k := by
  apply upperBS_sparse hc
  intro z
  rw [hQ,class_lin_const]
  fin_cases i
  all_goals simp [linRaw,rawIndex,upperLow,Initial.upperFaceS,initialOfCoords,face,Fin.sum_univ_three]
  all_goals ring

theorem upperBS_miwa [Infinite K] {c : ClassWord} {S : Face8System K} (hc : HasClasses c S)
    (i : Fin 4) {a b : K} (hQ : S.upper i = miwa a b (-b) b) :
    upperBS S i = -∑ k, (![C b * X (rawIndex i 3),-C b * X (rawIndex i 2),
      C b * X (rawIndex i 1)] k) * lowerBS S (upperLow i k) *
        cofactor (fun t ↦ lowerAS S (upperLow i t)) k := by
  have hh := upperBS_sparse hc i 0
    ![C b * X (rawIndex i 3),-C b * X (rawIndex i 2),C b * X (rawIndex i 1)]
  rw [mul_zero,zero_sub] at hh
  apply hh
  intro z
  rw [hQ,class_miwa_const]
  fin_cases i
  all_goals simp [rawIndex,upperLow,Initial.upperFaceS,initialOfCoords,face,Fin.sum_univ_three]
  all_goals ring

theorem lowerAS_lin [Infinite K] {S : Face8System K} (hS : S.MultiAffine) (ℓ : Fin 4)
    {s p q r d : K} (hQ : S.lower ℓ = evalP (u0AffPoly s p q r d)) :
    lowerAS S ℓ = C (s*p*q*r) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerAS hS,hQ,class_lin_slope,eval_C]

theorem lowerAS_miwa [Infinite K] {S : Face8System K} (hS : S.MultiAffine) (ℓ : Fin 4)
    {a b : K} (hQ : S.lower ℓ = miwa a b (-b) b) : lowerAS S ℓ = C a * X 0 := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerAS hS,hQ,class_miwa_slope,lowerFace_coords]
  simp only [map_mul,eval_C,eval_X]
  change a * z (lowerIndex ℓ 0) = a * z 0
  fin_cases ℓ <;> rfl

theorem freeze_nonbinom_lowerAS [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (hS : ∀ n, (c n).1 ≠ .sbkp) (hE : ∀ n, (c n).1 ≠ .edge)
    (i ℓ : Fin 4) (z : Fin 11 → K) (hB : (c (oppFace ℓ)).1 ≠ .binom) :
    freeze i z (lowerAS S ℓ) = C (eval z (lowerAS S ℓ)) := by
  have hQ : ClassForm (c (oppFace ℓ)).1 (S.lower ℓ) := by
    simpa only [oppFace_oppFace] using hc.1 (oppFace ℓ)
  cases he : (c (oppFace ℓ)).1 with
  | lin =>
    rw [he] at hQ
    obtain ⟨s,p,q,r,d,_,_,_,_,hQ⟩ := hQ.binomPurity_lin_parameters
    rw [lowerAS_lin hc.multiAffine ℓ hQ]
    simp
  | miwa =>
    rw [he] at hQ
    obtain ⟨a,b,_,_,hQ⟩ := hQ.binomPurity_miwa_parameters
    rw [lowerAS_miwa hc.multiAffine ℓ hQ]
    have h0 : (0 : Fin 11) ∉ pairs i := by fin_cases i <;> decide
    simp only [map_mul,freeze_C,freeze_X,h0,↓reduceIte,eval_C,eval_X]
  | edge => exact (hE _ he).elim
  | binom => exact (hB he).elim
  | sbkp => exact (hS _ he).elim

theorem lower_chart_data [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (hS : ∀ n, (c n).1 ≠ .sbkp) (hE : ∀ n, (c n).1 ≠ .edge)
    {i : Fin 4} (hi : (c i).1 ≠ .binom) {z : Fin 11 → K}
    (hz : BinomIsolatedLowerZero S (oppFace i) z) (ℓ : Fin 4) :
    ∃ d e : Fin 11 →₀ ℕ, ∃ a b : K, a ≠ 0 ∧ freeze i z (lowerAS S ℓ) = monomial d a ∧
      ((c (oppFace ℓ)).1 = .binom → b ≠ 0 ∧ freeze i z (lowerBS S ℓ) = monomial e b ∧
        d + e = ∑ v : Fin 8,localDegree i ℓ v) ∧
      ((c (oppFace ℓ)).1 ≠ .binom → d = 0) := by
  by_cases hB : (c (oppFace ℓ)).1 = .binom
  · have hℓ : ℓ ≠ oppFace i := by
      intro he
      exact hi (by simpa only [he,oppFace_oppFace] using hB)
    have hQ : ClassForm .binom (S.lower ℓ) := by
      have hh := hB ▸ hc.1 (oppFace ℓ)
      simpa only [oppFace_oppFace] using hh
    obtain ⟨d,e,a,b,ha,hb,hA,hBp,hde⟩ := freeze_binom_monomials hc.multiAffine i ℓ z hQ
      (hz.2.1 ℓ) (hz.2.2.2 ℓ hℓ)
    exact ⟨d,e,a,b,ha,hA,fun _ ↦ ⟨hb,hBp,hde⟩,fun hn ↦ (hn hB).elim⟩
  · refine ⟨0,0,eval z (lowerAS S ℓ),0,hz.2.1 ℓ,?_,fun hb ↦ (hB hb).elim,fun _ ↦ rfl⟩
    simpa only [monomial_zero'] using freeze_nonbinom_lowerAS hc hS hE i ℓ z hB

theorem freeze_upperBS_zero [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) {i j : Fin 4}
    (hiS : (c i).2 ≠ .sbkp) (hiB : (c i).2 ≠ .binom) (hj : (c j).2 = .binom)
    {z : Fin 11 → K} (hz : BinomIsolatedLowerZero S (oppFace i) z) :
    freeze i z (upperBS S i) = 0 := by
  obtain ⟨t,κ,μ,_,hκ,hμ,hQ⟩ := (hj ▸ hc.2 j).binomPurity_parameters
  obtain ⟨s,_,hs⟩ := slot_pair (show i ≠ j from fun he ↦ hiB (he ▸ hj))
  let v : Fin 8 := ![4,5,6] s
  have hv7 : v ≠ 7 := by fin_cases s <;> decide
  have hv : v ∉ support t := zero_slot_not_mem hc h hiS hiB hz hκ hμ hQ s hs
  have hn : freeze i z (upperNS S 0 j v) = 0 := by
    rw [show upperNS S 0 j v = -lowerBS S (upperLow j s) from upperNS_pair S j s,
      hs,map_neg,lowerBS_frozen hc,hz.2.2.1,map_zero,neg_zero]
  have hB : freeze i z (upperBS S j) = 0 := by
    rw [upperBS_binom hQ,map_mul,map_mul,map_prod,
      prod_eq_zero (mem_compl.mpr hv) hn,zero_mul,mul_zero]
  have hA : freeze i z (upperAS S j) ≠ 0 := by
    rw [upperAS_binom hQ,map_mul,freeze_C,map_mul,map_prod,map_prod]
    apply mul_ne_zero (C_ne_zero.mpr hμ)
    apply mul_ne_zero
    · apply prod_ne_zero_iff.mpr
      intro w hw
      apply freeze_upperNS_ne_zero hz.1 j s (fun ℓ hℓ ↦ hz.2.2.2 ℓ (hs ▸ hℓ)) (mem_erase.mp hw).1
      intro he
      apply hv
      change ![4,5,6] s ∈ support t
      rw [← he]
      exact (mem_erase.mp hw).2
    · exact prod_ne_zero_iff.mpr fun w _ ↦ freeze_upperDS_ne_zero hz.2.1 j w
  have he := congrArg (freeze i z) (crossPolyS_eq_zero hc.multiAffine h i j)
  simp only [crossPolyS,map_sub,map_mul,map_zero,hB,zero_mul,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hA

theorem coefficient_pair_exists : ∀ (B : Finset (Fin 4)), 2 ≤ B.card →
    ∀ i : Fin 4, i ∉ B → ∃ p : Fin 3, ∀ k : Fin 3,
      oppFace (upperLow i k) ∉ B →
        ∀ v : Fin 7, lowerIndex (upperLow i k) v ≠ rawIndex i (![1,2,3] p) := by
  decide

theorem linRaw_coeff_ne_zero (i : Fin 4) (z : Fin 11 → K) (s p q r d : K)
    (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (t : Fin 3) :
    (freeze i z (linRaw i s p q r d)).coeff (Finsupp.single (rawIndex i (![1,2,3] t)) 1) ≠ 0 := by
  fin_cases i <;> fin_cases t
  all_goals simp [linRaw,rawIndex,pairs,hs,hp,hq,hr,coeff_C_mul,eq_comm,Finsupp.single_eq_zero]

theorem not_lin_upper [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (heq : ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom)
    (hcard : 2 ≤ (BinomialPurity.normals c).card) {i : Fin 4} (hi : (c i).1 ≠ .binom) :
    (c i).2 ≠ .lin := by
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (BinomialPurity.normals c).card)
  have hjU := (heq j).mp ((BinomialPurity.mem_normals c j).mp hj)
  have hE := not_edge_lower hc h hS heq hjU
  have hiU : (c i).2 ≠ .binom := fun hu ↦ hi ((heq i).mpr hu)
  obtain ⟨z,hz⟩ := binom_lower_zero_separation hc i (hS i).1 hi
  obtain ⟨t,ht⟩ := coefficient_pair_exists (BinomialPurity.normals c) hcard i
    (fun hn ↦ hi ((BinomialPurity.mem_normals c i).mp hn))
  let w := rawIndex i (![1,2,3] t)
  choose d e a b ha hA hB hd using
    (fun k : Fin 3 ↦ lower_chart_data hc (fun n ↦ (hS n).1) hE hi hz (upperLow i k))
  let D := ∑ k,d k
  let E := fun k ↦ ∑ r ∈ (univ : Finset (Fin 3)).erase k,d r
  let ac := fun k ↦ ∏ r ∈ (univ : Finset (Fin 3)).erase k,a r
  have hD (k : Fin 3) : d k + E k = D := by
    simpa only [D,E,add_comm] using sum_erase_add univ d (mem_univ k)
  have hprod : freeze i z (∏ k,lowerAS S (upperLow i k)) = monomial D (∏ k,a k) := by
    simp only [map_prod,hA,prod_monomial,D]
  have hcof (k : Fin 3) : freeze i z (cofactor (fun r ↦ lowerAS S (upperLow i r)) k) =
      monomial (E k) (ac k) := by simp only [cofactor,map_prod,hA,prod_monomial,E,ac]
  intro hiL
  obtain ⟨s,p,q,r,c₀,hs,hp,hq,hr,hQ⟩ := (hiL ▸ hc.2 i).binomPurity_lin_parameters
  have hterm (k : Fin 3) :
      (freeze i z ((![(C (s*p*q)),C (s*p*r),C (s*q*r)] k) * lowerBS S (upperLow i k) *
        cofactor (fun r ↦ lowerAS S (upperLow i r)) k)).coeff (D + Finsupp.single w 1) = 0 := by
    have hqk : ![C (s*p*q),C (s*p*r),C (s*q*r)] k =
        (C (![s*p*q,s*p*r,s*q*r] k) : Poly K) := by
      fin_cases k <;> rfl
    rw [hqk]
    simp only [map_mul,freeze_C,hcof,mul_assoc,coeff_C_mul]
    suffices (freeze i z (lowerBS S (upperLow i k)) * monomial (E k) (ac k)).coeff
        (D + Finsupp.single w 1) = 0 by rw [this,mul_zero]
    by_cases hk : (c (oppFace (upperLow i k))).1 = .binom
    · obtain ⟨_,hBk,hde⟩ := hB k hk
      obtain ⟨v,hvw,_,hv⟩ := private_pair_degree i k w
      have hv' : d k v + e k v = 1 := by
        change (d k + e k) v = 1
        rw [hde]
        exact hv
      rw [hBk,monomial_mul_monomial]
      simpa only [add_zero,hD k] using
        complementary_coeff_zero (d k) (e k) (E k) 0 v w hvw rfl hv' (b k * ac k)
    · have hEk : E k = D := by simpa only [hd k hk,zero_add] using hD k
      rw [hEk,add_comm D,coeff_mul_monomial,
        lowerBS_missing_pair_coeff S i (upperLow i k) z w
          (ht k (fun hn ↦ hk ((BinomialPurity.mem_normals c _).mp hn))),zero_mul]
  have hzU := freeze_upperBS_zero hc h (hS i).2 hiU hjU hz
  rw [upperBS_lin hc i hQ] at hzU
  have hh := congrArg (fun P : Poly K ↦ P.coeff (D + Finsupp.single w 1)) hzU
  simp only [map_sub,map_sum,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_sum,Finset.sum_apply',hterm,
    Finset.sum_const_zero,sub_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hh
  rw [map_mul,hprod,coeff_monomial_mul] at hh
  have hap : (∏ k,a k) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ ha k
  exact mul_ne_zero hap
    (linRaw_coeff_ne_zero i z s p q r c₀ hs hp hq hr t) hh

theorem remaining_miwa [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (heq : ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom)
    (hcard : 2 ≤ (BinomialPurity.normals c).card) {i : Fin 4} (hi : (c i).1 ≠ .binom) :
    c i = (.miwa,.miwa) := by
  have hiU : (c i).2 ≠ .binom := fun hu ↦ hi ((heq i).mpr hu)
  have hswap : BinomialPurity.normals (fun n ↦ ((c n).2,(c n).1)) = BinomialPurity.normals c := by
    ext n
    simp only [BinomialPurity.mem_normals]
    exact (heq n).symm
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (BinomialPurity.normals c).card)
  have hjL := (BinomialPurity.mem_normals c j).mp hj
  have hLU := not_lin_upper hc h hS heq hcard hi
  have hLL := not_lin_upper (hasClasses_tau hc) (genericAgreeS_tau hc h)
    (fun n ↦ ⟨(hS n).2,(hS n).1⟩) (fun n ↦ (heq n).symm) (by simpa only [hswap] using hcard) hiU
  have hEL := not_edge_lower hc h hS heq ((heq j).mp hjL) i
  have hEU := not_edge_lower (hasClasses_tau hc) (genericAgreeS_tau hc h)
    (fun n ↦ ⟨(hS n).2,(hS n).1⟩) (fun n ↦ (heq n).symm) hjL i
  apply Prod.ext
  · cases he : (c i).1
    all_goals first | rfl | exact (hLL he).elim | exact (hEL he).elim |
      exact (hi he).elim | exact ((hS i).1 he).elim
  · cases he : (c i).2
    all_goals first | rfl | exact (hLU he).elim | exact (hEU he).elim |
      exact (hiU he).elim | exact ((hS i).2 he).elim

theorem two_binom_slots : ∀ (B : Finset (Fin 4)), B.card = 2 →
    ∀ i : Fin 4, i ∉ B → ∃ k₀ : Fin 3, ∀ k : Fin 3,
      oppFace (upperLow i k) ∈ B ↔ k ≠ k₀ := by
  decide

theorem frozen_miwa_const_ne_zero [Infinite K] {S : Face8System K} (hS : S.MultiAffine)
    (i : Fin 4) (k : Fin 3) (z : Fin 11 → K) (hz : ∀ v,z v ≠ 0)
    (hQ : ClassForm .miwa (S.lower (upperLow i k))) :
    (freeze i z (lowerBS S (upperLow i k))).coeff 0 ≠ 0 := by
  obtain ⟨a,b,_,hb,hQ⟩ := hQ.binomPurity_miwa_parameters
  change constantCoeff (freeze i z (lowerBS S (upperLow i k))) ≠ 0
  rw [← eval_zero,lowerBS_miwa hS (upperLow i k) hQ]
  fin_cases i <;> fin_cases k
  all_goals simp [freeze,pairs,rawIndex,upperLow,lowerIndex,hb,hz]

end BinomialCard

/-- Three binomial normals leave a Miwa pair at the remaining normal. -/
theorem binom_card_three_forces_miwa [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (heq : ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom)
    (h3 : (BinomialPurity.normals c).card = 3)
    {j : Fin 4} (hj : (c j).1 ≠ .binom) : c j = (.miwa,.miwa) :=
  BinomialCard.remaining_miwa hc h hS heq (by omega) hj

namespace BinomialCard

theorem two_normal_obstruction [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (heq : ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom)
    (h2 : (BinomialPurity.normals c).card = 2) {i : Fin 4} (hi : (c i).1 ≠ .binom) : False := by
  have hcard : 2 ≤ (BinomialPurity.normals c).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (BinomialPurity.normals c).card)
  have hjU := (heq j).mp ((BinomialPurity.mem_normals c j).mp hj)
  have hE := not_edge_lower hc h hS heq hjU
  have hiU : (c i).2 ≠ .binom := fun hu ↦ hi ((heq i).mpr hu)
  have hiM := congrArg Prod.snd (remaining_miwa hc h hS heq hcard hi)
  obtain ⟨a₀,b₀,_,hb₀,hQ⟩ := (hiM ▸ hc.2 i).binomPurity_miwa_parameters
  obtain ⟨z,hz⟩ := binom_lower_zero_separation hc i (hS i).1 hi
  obtain ⟨k₀,hk₀⟩ := two_binom_slots (BinomialPurity.normals c) h2 i
    (fun hn ↦ hi ((BinomialPurity.mem_normals c i).mp hn))
  have hn₀ : (c (oppFace (upperLow i k₀))).1 ≠ .binom := by
    intro hb
    exact ((hk₀ k₀).mp ((BinomialPurity.mem_normals c _).mpr hb)) rfl
  have hM₀ := congrArg Prod.fst (remaining_miwa hc h hS heq hcard hn₀)
  have hQ₀ : ClassForm .miwa (S.lower (upperLow i k₀)) := by
    have hh := hM₀ ▸ hc.1 (oppFace (upperLow i k₀))
    simpa only [oppFace_oppFace] using hh
  choose d e a b ha hA hB hd using
    (fun k : Fin 3 ↦ lower_chart_data hc (fun n ↦ (hS n).1) hE hi hz (upperLow i k))
  let D := ∑ k,d k
  let E := fun k ↦ ∑ r ∈ (univ : Finset (Fin 3)).erase k,d r
  let ac := fun k ↦ ∏ r ∈ (univ : Finset (Fin 3)).erase k,a r
  let p := fun k : Fin 3 ↦ rawIndex i (![3,2,1] k)
  let w := p k₀
  let σ : Fin 3 → K := ![b₀,-b₀,b₀]
  let q : Fin 3 → Poly K := ![C b₀ * X (rawIndex i 3),-C b₀ * X (rawIndex i 2),
    C b₀ * X (rawIndex i 1)]
  let T := fun k ↦ freeze i z (q k * lowerBS S (upperLow i k) *
    cofactor (fun r ↦ lowerAS S (upperLow i r)) k)
  have hD (k : Fin 3) : d k + E k = D := by
    simpa only [D,E,add_comm] using sum_erase_add univ d (mem_univ k)
  have hcof (k : Fin 3) : freeze i z (cofactor (fun r ↦ lowerAS S (upperLow i r)) k) =
      monomial (E k) (ac k) := by simp only [cofactor,map_prod,hA,prod_monomial,E,ac]
  have hq (k : Fin 3) : q k = C (σ k) * X (p k) := by fin_cases k <;> simp [q,σ,p]
  have hσ (k : Fin 3) : σ k ≠ 0 := by fin_cases k <;> simp [σ,hb₀]
  have hX (k : Fin 3) : freeze i z (X (p k)) = X (p k) := by
    rw [freeze_X,ite_eq_left]
    have hh : ∀ i : Fin 4, ∀ k : Fin 3, rawIndex i (![3,2,1] k) ∈ pairs i := by decide
    exact hh i k
  have hT (k : Fin 3) : T k = C (σ k) *
      (monomial (E k) (ac k) * (X (p k) * freeze i z (lowerBS S (upperLow i k)))) := by
    dsimp only [T]
    rw [hq]
    simp only [map_mul,freeze_C,hX,hcof]
    ring
  have hzero (k : Fin 3) (hk : k ≠ k₀) : (T k).coeff (D + Finsupp.single w 1) = 0 := by
    have hkB := (BinomialPurity.mem_normals c _).mp ((hk₀ k).mpr hk)
    obtain ⟨_,hBk,hde⟩ := hB k hkB
    obtain ⟨v,hvw,hvp,hv⟩ := private_pair_degree i k w
    have hv' : d k v + e k v = 1 := by
      change (d k + e k) v = 1
      rw [hde]
      exact hv
    rw [hT,coeff_C_mul]
    suffices (monomial (E k) (ac k) * (X (p k) * monomial (e k) (b k))).coeff
        (D + Finsupp.single w 1) = 0 by rw [hBk,this,mul_zero]
    have hh := complementary_coeff_zero (d k) (e k) (E k) (Finsupp.single (p k) 1)
      v w hvw (Finsupp.single_eq_of_ne hvp) hv' (ac k * b k)
    simp only [hD k] at hh
    simpa only [X,monomial_mul_monomial,one_mul,add_comm,add_left_comm,add_assoc] using hh
  have hnonzero : (T k₀).coeff (D + Finsupp.single w 1) ≠ 0 := by
    have hEk : E k₀ = D := by simpa only [hd k₀ hn₀,zero_add] using hD k₀
    rw [hT,coeff_C_mul,hEk,coeff_monomial_mul]
    have hh := coeff_X_mul (0 : Fin 11 →₀ ℕ) w (freeze i z (lowerBS S (upperLow i k₀)))
    simp only [add_zero] at hh
    rw [hh]
    exact mul_ne_zero (hσ k₀) (mul_ne_zero
      (prod_ne_zero_iff.mpr fun r _ ↦ ha r) (frozen_miwa_const_ne_zero hc.multiAffine i k₀ z hz.1 hQ₀))
  have hzU := freeze_upperBS_zero hc h (hS i).2 hiU hjU hz
  rw [upperBS_miwa hc i hQ] at hzU
  have hh := congrArg (fun P : Poly K ↦ P.coeff (D + Finsupp.single w 1)) hzU
  simp only [map_neg,map_sum,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_sum,Finset.sum_apply',AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply,neg_eq_zero] at hh
  have hs : (∑ k,(T k).coeff (D + Finsupp.single w 1)) = (T k₀).coeff (D + Finsupp.single w 1) :=
    sum_eq_single k₀ (fun k _ hk ↦ hzero k hk) (fun hn ↦ (hn (mem_univ k₀)).elim)
  exact hnonzero (hs.symm.trans hh)

end BinomialCard

/-- Exactly two binomial normals are incompatible with generic agreement. -/
theorem binom_card_two_impossible [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (heq : ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom)
    (h2 : (BinomialPurity.normals c).card = 2) : False := by
  obtain ⟨i,hi⟩ : ∃ i, (c i).1 ≠ .binom := by
    by_contra! hall
    have he : BinomialPurity.normals c = univ := by ext n; simp [hall]
    have hh : (BinomialPurity.normals c).card = 4 := by rw [he]; decide
    omega
  exact BinomialCard.two_normal_obstruction hc h hS heq h2 hi

end

end IntegrableSystems.CubeType.O2Face
