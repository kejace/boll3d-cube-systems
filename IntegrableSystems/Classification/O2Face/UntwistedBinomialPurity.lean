module

public import IntegrableSystems.Classification.O2Face.AntipodalDuality
import Mathlib.Tactic

/-!
# Binomial transmission in untwisted face systems

The product identities below keep the complementary support abstract. In
particular, transmission through a binomial does not require enumerating the
seven agreeing supports.

The class-level deductions at the end retain explicit geometric hypotheses.
Zero separation, B-γ1, B-γ2 and the two- and three-normal obstructions remain
to be derived from class membership and generic agreement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param
open IntegrableSystems.CubeType.QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-- Absorb all scalar closures into the affine leading and constant terms. -/
theorem ClassForm.binomPurity_lin_parameters {Q : (Fin 8 → K) → K} (h : ClassForm .lin Q) :
    ∃ s p q r c, s ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      Q = evalP (u0AffPoly s p q r c) := by
  generalize he : FaceClass.lin = l at h
  induction h with
  | lin s p q r c hs hp hq hr => exact ⟨s, p, q, r, c, hs, hp, hq, hr, rfl⟩
  | miwa => cases he
  | edge => cases he
  | binom => cases he
  | sbkp => cases he
  | scale h μ hμ ih =>
      obtain ⟨s, p, q, r, c, hs, hp, hq, hr, hQ⟩ := ih he
      refine ⟨μ*s, p, q, r, μ*c, mul_ne_zero hμ hs, hp, hq, hr, ?_⟩
      funext f
      rw [hQ]
      simp only [class_lin_eval]
      ring

/-- Miwa scaling can be absorbed into its two nonzero parameters. -/
theorem ClassForm.binomPurity_miwa_parameters {Q : (Fin 8 → K) → K} (h : ClassForm .miwa Q) :
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ Q = CubeType.miwa a b (-b) b := by
  generalize he : FaceClass.miwa = l at h
  induction h with
  | lin => cases he
  | miwa a b ha hb => exact ⟨a, b, ha, hb, rfl⟩
  | edge => cases he
  | binom => cases he
  | sbkp => cases he
  | scale h μ hμ ih =>
      obtain ⟨a, b, ha, hb, hQ⟩ := ih he
      refine ⟨μ*a, μ*b, mul_ne_zero hμ ha, mul_ne_zero hμ hb, ?_⟩
      funext f
      rw [hQ]
      simp only [class_miwa_eval]
      ring

/-- Keep the scalar outside an edge quadric; no square roots are needed. -/
theorem ClassForm.binomPurity_edge_parameters {Q : (Fin 8 → K) → K} (h : ClassForm .edge Q) :
    ∃ μ a b c, μ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      Q = fun f ↦ μ * evalP (u0EdgeQuad a b c) f := by
  generalize he : FaceClass.edge = l at h
  induction h with
  | lin => cases he
  | miwa => cases he
  | edge a b c ha hb =>
      exact ⟨1, a, b, c, one_ne_zero, ha, hb, by funext f; exact (one_mul _).symm⟩
  | binom => cases he
  | sbkp => cases he
  | scale h μ hμ ih =>
      obtain ⟨ν, a, b, c, hν, ha, hb, hQ⟩ := ih he
      exact ⟨μ*ν, a, b, c, mul_ne_zero hμ hν, ha, hb, by simp [hQ, mul_assoc]⟩

/-- A scaled binomial still has a single support and two nonzero parameters. -/
theorem ClassForm.binomPurity_parameters {Q : (Fin 8 → K) → K} (h : ClassForm .binom Q) :
    ∃ i κ μ, i ∈ agreeingIndices ∧ κ ≠ 0 ∧ μ ≠ 0 ∧
      Q = fun f ↦ μ * evalP (binomialPoly i κ) f := by
  generalize he : FaceClass.binom = l at h
  induction h with
  | lin => cases he
  | miwa => cases he
  | edge => cases he
  | binom i κ μ hi hκ hμ => exact ⟨i, κ, μ, hi, hκ, hμ, rfl⟩
  | sbkp => cases he
  | scale h μ hμ ih =>
      obtain ⟨i, κ, ν, hi, hκ, hν, hQ⟩ := ih he
      exact ⟨i, κ, μ*ν, hi, hκ, mul_ne_zero hμ hν, by simp [hQ, mul_assoc]⟩

/-- The scalar closure introduces no additional Schwarzian parameters. -/
theorem ClassForm.binomPurity_sbkp_parameters {Q : (Fin 8 → K) → K} (h : ClassForm .sbkp Q) :
    ∃ μ, μ ≠ 0 ∧ Q = fun f ↦ μ * schwarzianBKP f := by
  generalize he : FaceClass.sbkp = l at h
  induction h with
  | lin => cases he
  | miwa => cases he
  | edge => cases he
  | binom => cases he
  | sbkp μ hμ => exact ⟨μ, hμ, rfl⟩
  | scale h μ hμ ih =>
      obtain ⟨ν, hν, hQ⟩ := ih he
      exact ⟨μ*ν, mul_ne_zero hμ hν, by simp [hQ, mul_assoc]⟩

/-- A scalar multiple cancels from the solved output. -/
theorem solve_scale_ne_zero (Q : (Fin 8 → K) → K) {μ : K} (hμ : μ ≠ 0)
    (f : Fin 8 → K) : solve (fun f ↦ μ * Q f) f = solve Q f := by
  simp only [solve_eq_neg_faceConst_div, faceConst_scale, slope_scale]
  rw [← mul_neg, mul_div_mul_left _ _ hμ]

/-- Solving a complementary binomial is an exact product quotient. -/
theorem solve_binom (i : Fin 35) (κ : K) {μ : K} (hμ : μ ≠ 0)
    (f : Fin 8 → K) :
    solve (fun f ↦ μ * evalP (binomialPoly i κ) f) f =
      κ * (∏ j ∈ (support i)ᶜ, f j) / ∏ j ∈ (support i).erase 7, f j := by
  simp only [solve_eq_neg_faceConst_div, class_binom_const, class_binom_slope, neg_mul,
    neg_neg]
  rw [mul_assoc, mul_div_mul_left _ _ hμ]

/-- Scalar multiplication commutes with Boolean homogenization. -/
theorem homog_scale_binom {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Fin 8 → K) → K) (μ : K) (n d : Fin 8 → A) :
    homog (fun f ↦ μ * Q f) n d = algebraMap K A μ * homog Q n d := by
  simp only [homog, map_mul, mul_assoc, mul_sum]

/-- Exact homogeneous binomial formula, including zero input denominators. -/
theorem homog_binom {A : Type*} [CommRing A] [Algebra K A]
    (i : Fin 35) (κ μ : K) (n d : Fin 8 → A) :
    homog (fun f ↦ μ * evalP (binomialPoly i κ) f) n d =
      algebraMap K A μ *
        ((∏ j ∈ support i, n j) * (∏ j ∈ (support i)ᶜ, d j) -
          algebraMap K A κ * ((∏ j ∈ (support i)ᶜ, n j) * ∏ j ∈ support i, d j)) := by
  rw [homog_scale_binom, evalP_binomialPoly]
  congr 1
  rw [equation, CubicFamilies.sparseEquation_eq_residual, homog_residual]
  simp [terms, CubicFamilies.sparseCoeff, homogC, apply_ite (algebraMap K A),
    (support_complement i).2.2, add_mul, ite_mul, sum_add_distrib, sub_eq_add_neg]

/-- The homogeneous output slope is one product, with no cancellation. -/
theorem homog_binom_output_slope {A : Type*} [CommRing A] [Algebra K A]
    (i : Fin 35) (κ μ : K) (n d : Fin 8 → A) :
    homog (fun f ↦ μ * evalP (binomialPoly i κ) f) (update n 7 1) (update d 7 0) =
      algebraMap K A μ * ((∏ j ∈ (support i).erase 7, n j) *
        ∏ j ∈ (support i)ᶜ, d j) := by
  have h7 := (support_complement i).2.1
  have h7c : (7 : Fin 8) ∉ (support i)ᶜ := by simpa using h7
  simp only [homog_binom, prod_update_of_mem h7, prod_update_of_notMem h7c,
    sdiff_singleton_eq_erase, one_mul, zero_mul, mul_zero, sub_zero]

/-- The homogeneous output constant is the complementary product. -/
theorem homog_binom_output_const {A : Type*} [CommRing A] [Algebra K A]
    (i : Fin 35) (κ μ : K) (n d : Fin 8 → A) :
    homog (fun f ↦ μ * evalP (binomialPoly i κ) f) (update n 7 0) (update d 7 1) =
      -(algebraMap K A μ * algebraMap K A κ) *
        ((∏ j ∈ (support i)ᶜ, n j) * ∏ j ∈ (support i).erase 7, d j) := by
  have h7 := (support_complement i).2.1
  have h7c : (7 : Fin 8) ∉ (support i)ᶜ := by simpa using h7
  simp only [homog_binom, prod_update_of_mem h7, prod_update_of_notMem h7c,
    sdiff_singleton_eq_erase, one_mul, zero_mul, zero_sub]
  ring

/-- A binomial slope vanishes exactly when one of its product factors does. -/
theorem homog_binom_output_slope_ne_zero_iff (i : Fin 35) (κ : K) {μ : K}
    (hμ : μ ≠ 0) (n d : Fin 8 → K) :
    homog (fun f ↦ μ * evalP (binomialPoly i κ) f) (update n 7 1) (update d 7 0) ≠ 0 ↔
      (∀ j ∈ (support i).erase 7, n j ≠ 0) ∧ (∀ j ∈ (support i)ᶜ, d j ≠ 0) := by
  rw [homog_binom_output_slope]
  simp [hμ, prod_ne_zero_iff]

/-- The corresponding exact criterion for the complementary product. -/
theorem homog_binom_output_const_ne_zero_iff (i : Fin 35) {κ μ : K}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) (n d : Fin 8 → K) :
    homog (fun f ↦ μ * evalP (binomialPoly i κ) f) (update n 7 0) (update d 7 1) ≠ 0 ↔
      (∀ j ∈ (support i)ᶜ, n j ≠ 0) ∧ (∀ j ∈ (support i).erase 7, d j ≠ 0) := by
  rw [homog_binom_output_const]
  simp [hμ, hκ, prod_ne_zero_iff]

/-- Exactly one zero input is transmitted, whichever support contains it. -/
theorem binom_transmits_single_zero (i : Fin 35) {κ μ : K}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) (n d : Fin 8 → K) (k : Fin 8)
    (hk7 : k ≠ 7) (hn : n k = 0) (hd : ∀ j, j ≠ 7 → d j ≠ 0)
    (hu : ∀ j, j ≠ 7 → j ≠ k → n j ≠ 0) :
    let A := homog (fun f ↦ μ * evalP (binomialPoly i κ) f) (update n 7 1) (update d 7 0)
    let B := homog (fun f ↦ μ * evalP (binomialPoly i κ) f) (update n 7 0) (update d 7 1)
    (A = 0 ∧ B ≠ 0) ∨ (B = 0 ∧ A ≠ 0) := by
  dsimp only
  have h7 := (support_complement i).2.1
  have he (j : Fin 8) (hj : j ∈ (support i).erase 7) : j ≠ 7 := (mem_erase.mp hj).1
  have hc (j : Fin 8) (hj : j ∈ (support i)ᶜ) : j ≠ 7 := by
    rintro rfl
    exact (mem_compl.mp hj) h7
  by_cases hk : k ∈ support i
  · refine Or.inl ⟨?_, ?_⟩
    · rw [homog_binom_output_slope, prod_eq_zero (mem_erase.mpr ⟨hk7, hk⟩) hn]
      simp
    · apply (homog_binom_output_const_ne_zero_iff i hκ hμ n d).mpr
      exact ⟨fun j hj ↦ hu j (hc j hj) (by rintro rfl; exact (mem_compl.mp hj) hk),
        fun j hj ↦ hd j (he j hj)⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rw [homog_binom_output_const, prod_eq_zero (mem_compl.mpr hk) hn]
      simp
    · apply (homog_binom_output_slope_ne_zero_iff i κ hμ n d).mpr
      exact ⟨fun j hj ↦ hu j (he j hj) (by rintro rfl; exact hk (mem_of_mem_erase hj)),
        fun j hj ↦ hd j (hc j hj)⟩

/-- Both binomial output coefficients are nonzero on the input torus. -/
theorem ClassForm.binom_coefficients_ne_zero {Q : (Fin 8 → K) → K}
    (hQ : ClassForm .binom Q) (f : Fin 8 → K) (hf : ∀ j, j ≠ 7 → f j ≠ 0) :
    slope Q f ≠ 0 ∧ faceConst Q f ≠ 0 := by
  obtain ⟨i, κ, μ, _, hκ, hμ, rfl⟩ := hQ.binomPurity_parameters
  have hc (j : Fin 8) (hj : j ∈ (support i)ᶜ) : j ≠ 7 := by
    rintro rfl
    exact (mem_compl.mp hj) (support_complement i).2.1
  simp only [class_binom_slope, class_binom_const, ne_eq, mul_eq_zero, neg_eq_zero,
    hμ, hκ, false_or]
  exact ⟨prod_ne_zero_iff.mpr fun j hj ↦ hf j (mem_erase.mp hj).1,
    prod_ne_zero_iff.mpr fun j hj ↦ hf j (hc j hj)⟩

/-- A single zero input forces precisely one output coefficient to vanish. -/
theorem ClassForm.binom_single_zero {Q : (Fin 8 → K) → K}
    (hQ : ClassForm .binom Q) (f : Fin 8 → K) (k : Fin 8)
    (hk7 : k ≠ 7) (hk : f k = 0) (hu : ∀ j, j ≠ 7 → j ≠ k → f j ≠ 0) :
    (slope Q f = 0 ∧ faceConst Q f ≠ 0) ∨
      (faceConst Q f = 0 ∧ slope Q f ≠ 0) := by
  obtain ⟨i, κ, μ, hi, hκ, hμ, rfl⟩ := hQ.binomPurity_parameters
  have hQ := (ClassForm.binom i κ μ hi hκ hμ).multiAffine
  have hd : update (1 : Fin 8 → K) 7 1 = 1 := by ext j; simp [update_apply]
  have hA : homog (fun f ↦ μ * evalP (binomialPoly i κ) f)
      (update f 7 1) (update (1 : Fin 8 → K) 7 0) =
      slope (fun f ↦ μ * evalP (binomialPoly i κ) f) f := by
    rw [homog_update_seven, hd, homog_one hQ, homog_one hQ]
    simp [slope, sub_eq_add_neg]
  have hB : homog (fun f ↦ μ * evalP (binomialPoly i κ) f)
      (update f 7 0) (update (1 : Fin 8 → K) 7 1) =
      faceConst (fun f ↦ μ * evalP (binomialPoly i κ) f) f := by
    rw [hd, homog_one hQ]
    rfl
  simpa only [hA, hB] using binom_transmits_single_zero i hκ hμ f 1 k hk7 hk
    (fun _ _ ↦ one_ne_zero) hu

/-- Pointwise obstruction used by B-α: one binomial sees a single zero input,
while another sees only nonzero inputs. -/
theorem binom_single_zero_obstruction [Infinite K] {S : Face8System K}
    (hS : S.MultiAffine) (h : GenericAgreeS S) (z : Fin 11 → K) (i j : Fin 4)
    (hi : ClassForm .binom (S.upper i)) (hj : ClassForm .binom (S.upper j))
    (hr : ∀ ℓ, slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0)
    (hjunit : ∀ v, v ≠ 7 → (initialOfCoords z).upperFaceS S j v ≠ 0)
    (k : Fin 8) (hk7 : k ≠ 7) (hk : (initialOfCoords z).upperFaceS S i k = 0)
    (hiunit : ∀ v, v ≠ 7 → v ≠ k → (initialOfCoords z).upperFaceS S i v ≠ 0) :
    False := by
  have hp (n : Fin 4) :
      (∏ k, slope (S.lower (upperLow n k)) ((initialOfCoords z).lowerFace (upperLow n k))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ hr (upperLow n k)
  have hjc := hj.binom_coefficients_ne_zero _ hjunit
  have hjA : eval z (upperAS S j) ≠ 0 := by
    rw [eval_upperAS hS z j (fun k ↦ hr (upperLow j k))]
    exact mul_ne_zero (hp j) hjc.1
  have hjB : eval z (upperBS S j) ≠ 0 := by
    rw [eval_upperBS hS z j (fun k ↦ hr (upperLow j k))]
    exact mul_ne_zero (hp j) hjc.2
  rcases hi.binom_single_zero _ k hk7 hk hiunit with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · apply hjA
    apply pole_mismatch hS h z j
    · rw [eval_upperAS hS z i (fun k ↦ hr (upperLow i k)), hA, mul_zero]
    · rw [eval_upperBS hS z i (fun k ↦ hr (upperLow i k))]
      exact mul_ne_zero (hp i) hB
  · apply hjB
    apply zero_mismatch hS h z j
    · rw [eval_upperBS hS z i (fun k ↦ hr (upperLow i k))]
      change _ * faceConst (S.upper i) _ = 0
      rw [hB, mul_zero]
    · rw [eval_upperAS hS z i (fun k ↦ hr (upperLow i k))]
      exact mul_ne_zero (hp i) hA

/-- The lower faces entering an upper face are precisely its three neighbours. -/
theorem binom_upperLow_incidence (i ℓ : Fin 4) :
    (∃ k : Fin 3, upperLow i k = ℓ) ↔ ℓ ≠ oppFace i := by
  fin_cases i <;> fin_cases ℓ <;> decide

/-- Nonzero raw data and nonzero entering lower outputs give an input torus. -/
theorem binom_upper_input_torus (S : Face8System K) (z : Fin 11 → K) (i : Fin 4)
    (hz : ∀ v, z v ≠ 0)
    (hy : ∀ ℓ, ℓ ≠ oppFace i → (initialOfCoords z).lowerSolveS S ℓ ≠ 0) :
    ∀ v, v ≠ 7 → (initialOfCoords z).upperFaceS S i v ≠ 0 := by
  fin_cases i <;> intro v hv <;> fin_cases v
  all_goals simp only [Initial.upperFaceS, initialOfCoords, face]
  all_goals first | exact hz _ | exact hy _ (by decide) | exact (hv rfl).elim

/-- One zero lower output becomes one zero input on every adjacent upper face. -/
theorem binom_upper_input_single_zero (S : Face8System K) (z : Fin 11 → K)
    (i : Fin 4) (k : Fin 3) (hz : ∀ v, z v ≠ 0)
    (hy0 : (initialOfCoords z).lowerSolveS S (upperLow i k) = 0)
    (hy : ∀ ℓ, ℓ ≠ upperLow i k → (initialOfCoords z).lowerSolveS S ℓ ≠ 0) :
    ∃ v : Fin 8, v ≠ 7 ∧ (initialOfCoords z).upperFaceS S i v = 0 ∧
      ∀ w, w ≠ 7 → w ≠ v → (initialOfCoords z).upperFaceS S i w ≠ 0 := by
  refine ⟨![4,5,6] k, ?_, ?_, ?_⟩
  · fin_cases k <;> decide
  · fin_cases i <;> fin_cases k <;> exact hy0
  · fin_cases i <;> fin_cases k <;> intro w hw hwv <;> fin_cases w
    all_goals simp only [Initial.upperFaceS, initialOfCoords, face]
    all_goals first | exact hz _ | exact hy _ (by decide) |
      exact (hw rfl).elim | exact (hwv rfl).elim

/-- An isolated lower zero at a point of the raw-coordinate torus. -/
def BinomIsolatedLowerZero (S : Face8System K) (ℓ : Fin 4) (z : Fin 11 → K) : Prop :=
  (∀ v, z v ≠ 0) ∧
    (∀ m, eval z (lowerAS S m) ≠ 0) ∧ eval z (lowerBS S ℓ) = 0 ∧
      ∀ m, m ≠ ℓ → eval z (lowerBS S m) ≠ 0

/-- Factors to keep nonzero while imposing a zero on a specified lower face. -/
def binomZeroAvoidance (S : Face8System K) (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  ((∏ v : Fin 11, X v) * ∏ m, lowerAS S m) *
    ∏ m ∈ univ.erase ℓ, lowerBS S m

/-- A graph divisor supplies an isolated zero if it divides the chosen
numerator and does not divide the avoidance product. -/
theorem binom_isolated_lower_zero_of_graph [Infinite K] (S : Face8System K)
    (ℓ : Fin 4) (v : Fin 11) (g : MvPolynomial (Fin 11) K)
    (hg : g.degreeOf v = 0) (hzero : (X v - g) ∣ lowerBS S ℓ)
    (havoid : ¬ (X v - g) ∣ binomZeroAvoidance S ℓ) :
    ∃ z, BinomIsolatedLowerZero S ℓ z := by
  obtain ⟨z, hgraph, hnonzero⟩ := exists_on_graph_eval_ne_zero v g
    (binomZeroAvoidance S ℓ) hg havoid
  have heval :
      ((∏ v : Fin 11, z v) * ∏ m, eval z (lowerAS S m)) *
        (∏ m ∈ univ.erase ℓ, eval z (lowerBS S m)) ≠ 0 := by
    simpa only [binomZeroAvoidance, map_mul, map_prod, eval_X] using hnonzero
  have hpieces := mul_ne_zero_iff.mp heval
  have hleft := mul_ne_zero_iff.mp hpieces.1
  refine ⟨z, (prod_ne_zero_iff.mp hleft.1 · (mem_univ _)),
    (prod_ne_zero_iff.mp hleft.2 · (mem_univ _)), ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hzero
    rw [hq, map_mul, hgraph, zero_mul]
  · intro m hm
    exact prod_ne_zero_iff.mp hpieces.2 m (mem_erase.mpr ⟨hm, mem_univ m⟩)

/-- No isolated zero may separate two binomial upper faces. This is the
support-independent pointwise step of B-α. -/
theorem binom_no_isolated_lower_zero [Infinite K] {S : Face8System K}
    (hS : S.MultiAffine) (h : GenericAgreeS S) {i j : Fin 4} (hij : i ≠ j)
    (hi : ClassForm .binom (S.upper i)) (hj : ClassForm .binom (S.upper j))
    (z : Fin 11 → K) (hz : BinomIsolatedLowerZero S (oppFace j) z) : False := by
  obtain ⟨hzraw, hA, hB0, hB⟩ := hz
  have hr (ℓ : Fin 4) : slope (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := by
    rw [← eval_lowerAS hS z ℓ]
    exact hA ℓ
  have hy0 : (initialOfCoords z).lowerSolveS S (oppFace j) = 0 := by
    change -faceConst (S.lower _) _ / slope (S.lower _) _ = 0
    rw [show faceConst (S.lower (oppFace j)) ((initialOfCoords z).lowerFace (oppFace j)) =
      eval z (lowerBS S (oppFace j)) from (eval_lowerBS hS z _).symm, hB0]
    simp
  have hy (ℓ : Fin 4) (hℓ : ℓ ≠ oppFace j) : (initialOfCoords z).lowerSolveS S ℓ ≠ 0 := by
    change -faceConst (S.lower ℓ) _ / slope (S.lower ℓ) _ ≠ 0
    rw [show faceConst (S.lower ℓ) ((initialOfCoords z).lowerFace ℓ) =
      eval z (lowerBS S ℓ) from (eval_lowerBS hS z ℓ).symm]
    exact div_ne_zero (neg_ne_zero.mpr (hB ℓ hℓ)) (hr ℓ)
  have hne : oppFace j ≠ oppFace i := by
    intro he
    exact hij (by simpa using (congrArg oppFace he).symm)
  obtain ⟨k, hk⟩ := (binom_upperLow_incidence i (oppFace j)).mpr hne
  obtain ⟨v, hv, hv0, hvunit⟩ := binom_upper_input_single_zero S z i k hzraw
    (by simpa only [hk] using hy0) (by simpa only [hk] using hy)
  exact binom_single_zero_obstruction hS h z i j hi hj hr
    (binom_upper_input_torus S z j hzraw hy) v hv hv0 hvunit

/-- The geometric input still required to turn isolated-zero transmission
into B-α. Both excluded classes are explicit in this statement. -/
def BinomLowerZeroSeparation (c : ClassWord) (S : Face8System K) : Prop :=
  ∀ n, (c n).1 ≠ .sbkp → (c n).1 ≠ .binom →
    ∃ z, BinomIsolatedLowerZero S (oppFace n) z

/-- B-α follows from isolated-zero separation, without any support case split. -/
theorem binom_uppers_force_lower_of_zero_separation [Infinite K]
    {c : ClassWord} {S : Face8System K} (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (hsep : BinomLowerZeroSeparation c S) {n n' : Fin 4} (hne : n ≠ n')
    (hn : (c n).2 = .binom) (hn' : (c n').2 = .binom) : (c n').1 = .binom := by
  by_contra hnlow
  obtain ⟨z, hz⟩ := hsep n' (hS n').1 hnlow
  exact binom_no_isolated_lower_zero hc.multiAffine h hne
    (hn ▸ hc.2 n) (hn' ▸ hc.2 n') z hz

/-- The lower-pair version is obtained from the same geometric input on τ. -/
theorem binom_lowers_force_upper_of_zero_separation [Infinite K]
    {c : ClassWord} {S : Face8System K} (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (hsep : BinomLowerZeroSeparation (fun n ↦ ((c n).2, (c n).1)) (tau S))
    {n n' : Fin 4} (hne : n ≠ n') (hn : (c n).1 = .binom)
    (hn' : (c n').1 = .binom) : (c n').2 = .binom := by
  exact binom_uppers_force_lower_of_zero_separation (hasClasses_tau hc)
    (genericAgreeS_tau hc h) (fun n ↦ ⟨(hS n).2, (hS n).1⟩) hsep hne hn hn'

namespace BinomialPurity

/-- The class-level consequences of B-α, B-γ1, B-γ2 and their mirrors.
This structure records proof obligations; it does not assert them for a system. -/
structure LocalRules (c : ClassWord) : Prop where
  upper_pair : ∀ n n', n ≠ n' → (c n).2 = .binom → (c n').2 = .binom →
    (c n').1 = .binom
  lower_pair : ∀ n n', n ≠ n' → (c n).1 = .binom → (c n').1 = .binom →
    (c n').2 = .binom
  upper_isolated : ∀ n, (c n).2 = .binom →
    (∃ m, m ≠ n ∧ (c m).2 ≠ .binom) → ∃ m, m ≠ n ∧ (c m).1 = .binom
  lower_isolated : ∀ n, (c n).1 = .binom →
    (∃ m, m ≠ n ∧ (c m).1 ≠ .binom) → ∃ m, m ≠ n ∧ (c m).2 = .binom
  singletons : ∀ n n', n ≠ n' →
    (∀ m, (c m).2 = .binom ↔ m = n) →
    (∀ m, (c m).1 = .binom ↔ m = n') → False

/-- A unique binomial upper is incompatible with the three local rules. -/
theorem LocalRules.not_unique_upper {c : ClassWord} (h : LocalRules c)
    (n : Fin 4) : ¬ (∀ m, (c m).2 = .binom ↔ m = n) := by
  intro hu
  obtain ⟨m, hmn⟩ := exists_ne n
  obtain ⟨l, hln, hl⟩ := h.upper_isolated n ((hu n).mpr rfl)
    ⟨m, hmn, fun hm ↦ hmn ((hu m).mp hm)⟩
  have hlunique : ∀ r, (c r).1 = .binom ↔ r = l := by
    intro r
    constructor
    · intro hr
      by_contra hrl
      have hlu := h.lower_pair r l hrl hr hl
      exact hln ((hu l).mp hlu)
    · rintro rfl
      exact hl
  exact h.singletons n l hln.symm hu hlunique

/-- Swapping the two sides preserves precisely the same local rules. -/
theorem LocalRules.swap {c : ClassWord} (h : LocalRules c) :
    LocalRules (fun n ↦ ((c n).2, (c n).1)) where
  upper_pair := h.lower_pair
  lower_pair := h.upper_pair
  upper_isolated := h.lower_isolated
  lower_isolated := h.upper_isolated
  singletons n n' hne hu hl := h.singletons n' n hne.symm hl hu

/-- Every binomial upper has another binomial upper. -/
theorem LocalRules.other_upper {c : ClassWord} (h : LocalRules c)
    {n : Fin 4} (hn : (c n).2 = .binom) : ∃ m, m ≠ n ∧ (c m).2 = .binom := by
  by_contra hm
  apply h.not_unique_upper n
  intro m
  constructor
  · intro hmb
    by_contra hmn
    exact hm ⟨m, hmn, hmb⟩
  · rintro rfl
    exact hn

/-- The finite-set deduction in §3.2 needs no further algebra. -/
theorem LocalRules.sets_eq {c : ClassWord} (h : LocalRules c) :
    ∀ n, (c n).1 = .binom ↔ (c n).2 = .binom := by
  intro n
  constructor
  · intro hn
    obtain ⟨m, hmn, hm⟩ := h.swap.other_upper hn
    exact h.lower_pair m n hmn hm hn
  · intro hn
    obtain ⟨m, hmn, hm⟩ := h.other_upper hn
    exact h.upper_pair m n hmn hm hn

/-- The common binomial set of normals, defined from its lower side. -/
def normals (c : ClassWord) : Finset (Fin 4) := univ.filter (fun n ↦ (c n).1 = .binom)

@[simp] theorem mem_normals (c : ClassWord) (n : Fin 4) :
    n ∈ normals c ↔ (c n).1 = .binom := by simp [normals]

/-- Singleton binomial sets are excluded before the two- and three-normal cases. -/
theorem LocalRules.card_ne_one {c : ClassWord} (h : LocalRules c) :
    (normals c).card ≠ 1 := by
  intro hc
  obtain ⟨n, hn⟩ := card_eq_one.mp hc
  apply h.swap.not_unique_upper n
  intro m
  change (c m).1 = .binom ↔ m = n
  rw [← mem_normals, hn, mem_singleton]

/-- Only cardinalities zero, two, three and four remain after the local rules. -/
theorem LocalRules.card_options {c : ClassWord} (h : LocalRules c) :
    (normals c).card = 0 ∨ (normals c).card = 2 ∨
      (normals c).card = 3 ∨ (normals c).card = 4 := by
  have hle : (normals c).card ≤ 4 := (card_le_univ _).trans_eq (by decide)
  have hne := h.card_ne_one
  omega

/-- Once the two-normal obstruction and the three-normal Miwa conclusion
have been supplied, the desired class pattern is a finite-set deduction. -/
theorem LocalRules.pure {c : ClassWord} (h : LocalRules c)
    (hB : ∃ n, (c n).1 = .binom ∨ (c n).2 = .binom)
    (h2 : (normals c).card ≠ 2)
    (h3 : ∀ j, (normals c).card = 3 → (c j).1 ≠ .binom → c j = (.miwa, .miwa)) :
    (∀ n, c n = (.binom, .binom)) ∨
      ∃ j, ∀ n, c n = if n = j then (.miwa, .miwa) else (.binom, .binom) := by
  have hnonempty : (normals c).Nonempty := by
    obtain ⟨n, hn | hn⟩ := hB
    · exact ⟨n, (mem_normals c n).mpr hn⟩
    · exact ⟨n, (mem_normals c n).mpr ((h.sets_eq n).mpr hn)⟩
  rcases h.card_options with h0 | htwo | hthree | hfour
  · exact (hnonempty.ne_empty (card_eq_zero.mp h0)).elim
  · exact (h2 htwo).elim
  · have hcompl : (normals c)ᶜ.card = 1 := by
      rw [card_compl, hthree]
      decide
    obtain ⟨j, hj⟩ := card_eq_one.mp hcompl
    have hjnot : (c j).1 ≠ .binom := by
      have hjmem : j ∈ (normals c)ᶜ := by rw [hj]; exact mem_singleton_self j
      simpa only [mem_compl, mem_normals] using hjmem
    refine Or.inr ⟨j, fun n ↦ ?_⟩
    by_cases hn : n = j
    · simpa only [hn, ite_true] using h3 j hthree hjnot
    · have hnmem : n ∈ normals c := by
        by_contra hnm
        have hnc : n ∈ (normals c)ᶜ := mem_compl.mpr hnm
        rw [hj, mem_singleton] at hnc
        exact hn hnc
      have hnl := (mem_normals c n).mp hnmem
      simp only [hn, ite_false]
      exact Prod.ext hnl ((h.sets_eq n).mp hnl)
  · refine Or.inl fun n ↦ ?_
    have huniv : normals c = univ := eq_univ_of_card _ hfour
    have hnl : (c n).1 = .binom := (mem_normals c n).mp (by rw [huniv]; exact mem_univ n)
    exact Prod.ext hnl ((h.sets_eq n).mp hnl)

end BinomialPurity

end

end IntegrableSystems.CubeType.O2Face
