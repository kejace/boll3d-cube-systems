module

public import IntegrableSystems.Classification.LinearCube
public import IntegrableSystems.Classification.CubeTypeConsistentOn
public import IntegrableSystems.Classification.CubeTypeMinusPlusPlusNecessity

/-!
# The linear and monomial strata of N2, and a factor lemma

Exact generic-agreement criteria (forward test, vertex `7` solved) for three explicit strata of
autonomous multi-affine cube equations:

* linear `∑ bᵥ fᵥ`: `genericAgree_linear_iff` (`b₇ ≠ 0 ∧ RankOne b`), with the parametrization
  `rankOne_iff_param` of the regular rank-one vectors;
* affine-linear `γ + ∑ bᵥ fᵥ`: `affineLinear_agree_iff`, `genericAgree_affineLinear_iff`;
* monomials `∏_{v ∈ S} fᵥ`: `genericAgree_monomial_iff` (`7 ∈ S` and `S ∩ {4,5,6} = ∅`);
* a factor lemma `genericAgree_mul_iff`: a factor independent of the last vertex can be cancelled,
  provided the product still has an eight-slope regular datum;
* cross vanishing of linear equations over any field: `crossVanish_linear_iff`.

Scope: the forward four-cube test only. These are finite pieces of the N2 ledger; they are not an
N2 cover, not a classification up to the O2 relation, not O2 and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — linear and monomial strata of N2 -/

section Regular

/-- A constant nonzero slope makes every datum eight-slope regular. Project-local helper. -/
theorem eightSlopeRegular_of_slope_eq {Q : (Fin 8 → K) → K} {c : K} (hc : c ≠ 0)
    (h : ∀ F, slope Q F = c) (v : Initial K) : v.EightSlopeRegular Q := by
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, h]
  exact ⟨hc, hc, hc, hc, hc, hc, hc, hc⟩

end Regular

/-! ## Linear and affine-linear equations -/

section Linear

/-- **Slope of a linear equation**: `slope (linear b) F = b₇`. -/
theorem slope_linear (b : Fin 8 → K) (F : Fin 8 → K) : slope (linear b) F = b 7 := by
  simp [slope, linear, update]

/-- **Slope of an affine-linear equation**: `slope (γ + linear b) F = b₇`. -/
theorem slope_affineLinear (γ : K) (b : Fin 8 → K) (F : Fin 8 → K) :
    slope (fun f ↦ γ + linear b f) F = b 7 := by
  have := slope_linear b F
  simp only [slope] at this ⊢
  linear_combination this

/-- An affine-linear equation is multi-affine. -/
theorem affineLinear_multiAffine (γ : K) (b : Fin 8 → K) :
    MultiAffine fun f ↦ γ + linear b f := by
  intro f i y
  have := linear_multiAffine b f i y
  simp only at this ⊢
  linear_combination this

/-- **Regular rank-one vectors**: `b₇ ≠ 0 ∧ RankOne b` iff
`b = κ (t₁t₂t₃, t₂t₃, t₁t₃, t₁t₂, t₃, t₂, t₁, 1)` with `κ ≠ 0`. -/
theorem rankOne_iff_param (b : Fin 8 → K) :
    (b 7 ≠ 0 ∧ RankOne b) ↔ ∃ κ t₁ t₂ t₃ : K, κ ≠ 0 ∧
      b = ![κ*t₁*t₂*t₃, κ*t₂*t₃, κ*t₁*t₃, κ*t₁*t₂, κ*t₃, κ*t₂, κ*t₁, κ] := by
  constructor
  · rintro ⟨h7, h1, h2, h3, h0⟩
    refine ⟨b 7, b 6 / b 7, b 5 / b 7, b 4 / b 7, h7, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp
    · linear_combination b 7 * h0 + b 6 * h1
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
  · rintro ⟨κ, t₁, t₂, t₃, hκ, rfl⟩
    refine ⟨by simpa using hκ, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- Sufficiency over any field: regular rank-one linear equations have generic agreement
(witness `1`). -/
theorem genericAgree_linear_of_rankOne {b : Fin 8 → K} (h7 : b 7 ≠ 0) (hb : RankOne b) :
    GenericAgree (linear b) :=
  ⟨1, one_ne_zero, fun _ _ ↦
    ⟨eightSlopeRegular_of_slope_eq h7 (slope_linear b) _, linear_agree_of_rankOne b h7 hb _⟩⟩

/-- **Generic agreement of linear equations**: over an infinite field,
`GenericAgree (linear b) ↔ b₇ ≠ 0 ∧ RankOne b`. -/
theorem genericAgree_linear_iff [Infinite K] (b : Fin 8 → K) :
    GenericAgree (linear b) ↔ b 7 ≠ 0 ∧ RankOne b := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
    have h7 : b 7 ≠ 0 := by
      have : slope (linear b) _ ≠ 0 := ha.1
      rwa [slope_linear] at this
    refine ⟨h7, (linear_agree_iff b h7).mp fun v ↦ ?_⟩
    exact agree_of_genericAgree (linear_multiAffine b) h v
      (eightSlopeRegular_of_slope_eq h7 (slope_linear b) v)
  · rintro ⟨h7, hb⟩
    exact genericAgree_linear_of_rankOne h7 hb

end Linear

/-! ## A factor lemma -/

section Factor

variable {A R : (Fin 8 → K) → K}

/-- The slope of `A R` with `A` independent of the last vertex is `A F * slope R F`. -/
theorem slope_mul_of_indep (hA : ∀ f y, A (update f 7 y) = A f) (F : Fin 8 → K) :
    slope (fun f ↦ A f * R f) F = A F * slope R F := by
  simp only [slope, hA]
  ring

/-- Where the slope of `A R` is nonzero, `A R` and `R` have the same solved value. -/
theorem solve_mul_of_slope_ne_zero (hA : ∀ f y, A (update f 7 y) = A f) {F : Fin 8 → K}
    (hs : slope (fun f ↦ A f * R f) F ≠ 0) :
    solve (fun f ↦ A f * R f) F = solve R F := by
  rw [slope_mul_of_indep hA] at hs
  have hAF : A F ≠ 0 := left_ne_zero_of_mul hs
  simp only [solve, slope_mul_of_indep hA, hA, neg_div]
  rw [mul_div_mul_left _ _ hAF]

/-- A datum eight-slope regular for `A R` is eight-slope regular for `R`, and agrees for `A R`
iff it agrees for `R`. -/
theorem eightSlopeRegular_mul (hA : ∀ f y, A (update f 7 y) = A f) {v : Initial K}
    (hv : v.EightSlopeRegular fun f ↦ A f * R f) :
    v.EightSlopeRegular R ∧ (v.Agree (fun f ↦ A f * R f) ↔ v.Agree R) := by
  obtain ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩ := hv
  have e1 : v.x₁₂₃ (fun f ↦ A f * R f) = v.x₁₂₃ R := solve_mul_of_slope_ne_zero hA l1
  have e2 : v.x₁₂₄ (fun f ↦ A f * R f) = v.x₁₂₄ R := solve_mul_of_slope_ne_zero hA l2
  have e3 : v.x₁₃₄ (fun f ↦ A f * R f) = v.x₁₃₄ R := solve_mul_of_slope_ne_zero hA l3
  have e4 : v.x₂₃₄ (fun f ↦ A f * R f) = v.x₂₃₄ R := solve_mul_of_slope_ne_zero hA l4
  have f1 : v.faceUpper₁ (fun f ↦ A f * R f) = v.faceUpper₁ R := by
    simp only [Initial.faceUpper₁, e1, e2, e3]
  have f2 : v.faceUpper₂ (fun f ↦ A f * R f) = v.faceUpper₂ R := by
    simp only [Initial.faceUpper₂, e1, e2, e4]
  have f3 : v.faceUpper₃ (fun f ↦ A f * R f) = v.faceUpper₃ R := by
    simp only [Initial.faceUpper₃, e1, e3, e4]
  have f4 : v.faceUpper₄ (fun f ↦ A f * R f) = v.faceUpper₄ R := by
    simp only [Initial.faceUpper₄, e2, e3, e4]
  have t1 : v.top₁ (fun f ↦ A f * R f) = v.top₁ R := by
    rw [Initial.top₁, solve_mul_of_slope_ne_zero hA u1, f1, Initial.top₁]
  have t2 : v.top₂ (fun f ↦ A f * R f) = v.top₂ R := by
    rw [Initial.top₂, solve_mul_of_slope_ne_zero hA u2, f2, Initial.top₂]
  have t3 : v.top₃ (fun f ↦ A f * R f) = v.top₃ R := by
    rw [Initial.top₃, solve_mul_of_slope_ne_zero hA u3, f3, Initial.top₃]
  have t4 : v.top₄ (fun f ↦ A f * R f) = v.top₄ R := by
    rw [Initial.top₄, solve_mul_of_slope_ne_zero hA u4, f4, Initial.top₄]
  have r : ∀ F, slope (fun f ↦ A f * R f) F ≠ 0 → slope R F ≠ 0 := fun F hF ↦ by
    rw [slope_mul_of_indep hA] at hF
    exact right_ne_zero_of_mul hF
  refine ⟨⟨r _ l1, r _ l2, r _ l3, r _ l4, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← f1]; exact r _ u1
  · rw [← f2]; exact r _ u2
  · rw [← f3]; exact r _ u3
  · rw [← f4]; exact r _ u4
  · simp only [Initial.Agree, t1, t2, t3, t4]

/-- **Cancelling a factor independent of the last vertex**: over an infinite field, for `A`
independent of `f₇` and `R`, `A R` multi-affine, `GenericAgree (A R)` iff `GenericAgree R` and
some datum is eight-slope regular for `A R`. Forward test only. -/
theorem genericAgree_mul_iff [Infinite K] (hA : ∀ f y, A (update f 7 y) = A f)
    (hR : MultiAffine R) (hAR : MultiAffine fun f ↦ A f * R f) :
    GenericAgree (fun f ↦ A f * R f) ↔
      GenericAgree R ∧ ∃ v : Initial K, v.EightSlopeRegular (fun f ↦ A f * R f) := by
  constructor
  · intro h
    obtain ⟨g, hg, hgz⟩ := h
    refine ⟨⟨g, hg, fun z hz ↦ ?_⟩, ?_⟩
    · obtain ⟨hr, hag⟩ := hgz z hz
      obtain ⟨hr', hiff⟩ := eightSlopeRegular_mul hA hr
      exact ⟨hr', hiff.mp hag⟩
    · obtain ⟨a, ha⟩ := exists_regular_of_genericAgree ⟨g, hg, hgz⟩
      exact ⟨_, ha⟩
  · rintro ⟨hRg, v, hv⟩
    refine ⟨regPoly fun f ↦ A f * R f, ?_, fun z hz ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
      intro h0
      exact (eval_regPoly_ne_zero_iff hAR z).mpr hv (by rw [h0, map_zero])
    · have hr := (eval_regPoly_ne_zero_iff hAR z).mp hz
      obtain ⟨hr', hiff⟩ := eightSlopeRegular_mul hA hr
      exact ⟨hr, hiff.mpr (agree_of_genericAgree hR hRg _ hr')⟩

end Factor

/-! ## Monomials -/

section Monomial

/-- A monomial containing `7` has one factor of the last value. -/
theorem monomial_update_seven_of_mem {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∈ S)
    (F : Fin 8 → K) (y : K) :
    Multiaffine.monomial S (update F 7 y) = y * ∏ v ∈ S.erase 7, F v := by
  rw [Multiaffine.monomial, ← Finset.mul_prod_erase S _ h7, update_self]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hv)]

/-- A monomial omitting `7` does not depend on the last value. -/
theorem monomial_update_seven_of_notMem {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∉ S)
    (F : Fin 8 → K) (y : K) :
    Multiaffine.monomial S (update F 7 y) = ∏ v ∈ S, F v := by
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  exact update_of_ne (fun h : v = 7 ↦ h7 (h ▸ hv)) _ _

/-- The slope of a monomial containing `7` is the product of the other factors. -/
theorem slope_monomial_of_mem {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∈ S) (F : Fin 8 → K) :
    slope (Multiaffine.monomial S) F = ∏ v ∈ S.erase 7, F v := by
  simp [slope, monomial_update_seven_of_mem h7]

/-- The solved value of a monomial containing `7` is zero. -/
theorem solve_monomial_of_mem {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∈ S) (F : Fin 8 → K) :
    solve (Multiaffine.monomial S) F = 0 := by
  simp [solve, monomial_update_seven_of_mem h7]

/-- A monomial omitting `7` has slope zero. -/
theorem slope_monomial_of_notMem {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∉ S) (F : Fin 8 → K) :
    slope (Multiaffine.monomial S) F = 0 := by
  simp [slope, monomial_update_seven_of_notMem h7]

/-- Sufficiency over any field: a monomial containing `7` and avoiding `4, 5, 6` has generic
agreement (witness `∏ₖ Xₖ`). -/
theorem genericAgree_monomial_of {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∈ S)
    (hS : Disjoint S {4, 5, 6}) : GenericAgree (Multiaffine.monomial (K := K) S) := by
  simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right] at hS
  obtain ⟨h4, h5, h6⟩ := hS
  refine ⟨∏ k, X k, Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k, fun z hz ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  have hz' : ∀ k, z k ≠ 0 := fun k ↦ by simpa using hz k (Finset.mem_univ _)
  have hreg : ∀ F : Fin 8 → K, (∀ k, k ∈ S → k ≠ 7 → F k ≠ 0) →
      slope (Multiaffine.monomial S) F ≠ 0 := fun F hF ↦ by
    rw [slope_monomial_of_mem h7, Finset.prod_ne_zero_iff]
    intro k hk
    obtain ⟨hk7, hk⟩ := Finset.mem_erase.mp hk
    exact hF k hk hk7
  have hsolve := solve_monomial_of_mem (K := K) h7
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | (refine hreg _ fun k hk hk7 ↦ ?_
       fin_cases k <;>
         simp_all [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
           Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
           Initial.faceUpper₄, face, initialOfCoords])
    | simp [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsolve]

/-- **Generic agreement of monomials**: over an infinite field,
`GenericAgree (∏_{v ∈ S} fᵥ) ↔ 7 ∈ S ∧ S ∩ {4, 5, 6} = ∅`. Forward test only. -/
theorem genericAgree_monomial_iff [Infinite K] (S : Finset (Fin 8)) :
    GenericAgree (Multiaffine.monomial (K := K) S) ↔ (7 : Fin 8) ∈ S ∧ Disjoint S {4, 5, 6} := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
    have h7 : (7 : Fin 8) ∈ S := by
      by_contra h7
      exact ha.1 (slope_monomial_of_notMem h7 _)
    refine ⟨h7, ?_⟩
    have hu : slope (Multiaffine.monomial S) ((Initial.ofCube a).faceUpper₁ _) ≠ 0 := ha.2.2.2.2.1
    rw [slope_monomial_of_mem h7] at hu
    have hz : ∀ k : Fin 8, k ∈ S → k ≠ 7 →
        (Initial.ofCube a).faceUpper₁ (Multiaffine.monomial S) k ≠ 0 := fun k hk hk7 ↦
      Finset.prod_ne_zero_iff.mp hu k (Finset.mem_erase.mpr ⟨hk7, hk⟩)
    simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    refine ⟨fun h4 ↦ hz 4 h4 (by decide) ?_, fun h5 ↦ hz 5 h5 (by decide) ?_,
      fun h6 ↦ hz 6 h6 (by decide) ?_⟩ <;>
      simp [Initial.faceUpper₁, face, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
        solve_monomial_of_mem h7]
  · rintro ⟨h7, hS⟩
    exact genericAgree_monomial_of h7 hS

end Monomial

/-! ## Affine-linear equations -/

section AffineLinear

/-- The affine constant shifts every solved value by `-γ / b₇`. -/
theorem solve_affineLinear {b : Fin 8 → K} (hb : b 7 ≠ 0) (γ : K) (F : Fin 8 → K) :
    solve (fun f ↦ γ + linear b f) F = solve (linear b) F - γ / b 7 := by
  simp only [solve, slope_affineLinear, slope_linear]
  field_simp
  ring

/-- Each top of the affine equation is the linear top plus a common shift. -/
private theorem tops_affineLinear {b : Fin 8 → K} (hb : b 7 ≠ 0) (γ : K) (v : Initial K) :
    let δ := γ * (b 4 + b 5 + b 6) / b 7 ^ 2 - γ / b 7
    v.top₁ (fun f ↦ γ + linear b f) = v.top₁ (linear b) + δ ∧
      v.top₂ (fun f ↦ γ + linear b f) = v.top₂ (linear b) + δ ∧
      v.top₃ (fun f ↦ γ + linear b f) = v.top₃ (linear b) + δ ∧
      v.top₄ (fun f ↦ γ + linear b f) = v.top₄ (linear b) + δ := by
  simp only [Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
    Initial.x₁₃₄, Initial.x₂₃₄, solve_affineLinear hb, linear_solve, face, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The constant shifts every top equally**: with `b₇ ≠ 0`, a datum agrees for
`γ + linear b` iff it agrees for `linear b`. -/
theorem affineLinear_agree_iff {γ : K} {b : Fin 8 → K} (hb : b 7 ≠ 0) (v : Initial K) :
    v.Agree (fun f ↦ γ + linear b f) ↔ v.Agree (linear b) := by
  obtain ⟨t1, t2, t3, t4⟩ := tops_affineLinear hb γ v
  simp only [Initial.Agree, t1, t2, t3, t4, add_left_inj]

/-- **Generic agreement of affine-linear equations**: over an infinite field,
`GenericAgree (γ + linear b) ↔ b₇ ≠ 0 ∧ RankOne b`. -/
theorem genericAgree_affineLinear_iff [Infinite K] (γ : K) (b : Fin 8 → K) :
    GenericAgree (fun f ↦ γ + linear b f) ↔ b 7 ≠ 0 ∧ RankOne b := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
    have h7 : b 7 ≠ 0 := by
      have : slope (fun f ↦ γ + linear b f) _ ≠ 0 := ha.1
      rwa [slope_affineLinear] at this
    refine ⟨h7, (linear_agree_iff b h7).mp fun v ↦ ?_⟩
    exact (affineLinear_agree_iff h7 v).mp (agree_of_genericAgree (affineLinear_multiAffine γ b) h
      v (eightSlopeRegular_of_slope_eq h7 (slope_affineLinear γ b) v))
  · rintro ⟨h7, hb⟩
    exact ⟨1, one_ne_zero, fun z _ ↦ ⟨eightSlopeRegular_of_slope_eq h7 (slope_affineLinear γ b) _,
      (affineLinear_agree_iff h7 _).mpr (linear_agree_of_rankOne b h7 hb _)⟩⟩

end AffineLinear

/-! ## Cross vanishing of linear equations -/

section CrossVanish

/-- The Boolean homogenization of one coordinate: `∑_{S ∋ j} ∏_S n ∏_{Sᶜ} (d - n) =
n_j ∏_{k ≠ j} d_k`. -/
private theorem sum_mem_homog {A : Type*} [CommRing A] (n d : Fin 8 → A) (j : Fin 8) :
    ∑ S : Finset (Fin 8), (if j ∈ S then (∏ k ∈ S, n k) * ∏ k ∈ Sᶜ, (d k - n k) else 0) =
      ∏ k, (if k = j then n k else d k) := by
  have h : ∏ k, (if k = j then n k else d k) =
      ∏ k, (n k + if k = j then 0 else d k - n k) :=
    Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [h, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.compl_eq_univ_sdiff]
  split_ifs with hj
  · congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := by rintro rfl; exact Finset.mem_compl.mp hk hj
    simp only [hkj, ↓reduceIte]
  · rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hj) (by simp), mul_zero]

/-- **Homogenization of a linear equation**: `homog (linear b) n d = ∑_j b_j n_j ∏_{k≠j} d_k`.
Project-local: the cleared slopes of linear equations. -/
theorem homog_linear {A : Type*} [CommRing A] [Algebra K A] (b : Fin 8 → K) (n d : Fin 8 → A) :
    homog (linear b) n d = ∑ j, algebraMap K A (b j) * ∏ k, (if k = j then n k else d k) := by
  have hl : ∀ S : Finset (Fin 8), linear b (boolVec S) = ∑ j, b j * boolVec S j := fun S ↦ by
    simp only [linear, Fin.sum_univ_eight]
  simp only [homog, hl, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_mem_homog n d j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [boolVec, map_mul]
  split_ifs <;> simp

/-- With `b₇ = 0` the cleared upper slopes of `linear b` vanish identically. -/
theorem upperA_linear_of_b7 {b : Fin 8 → K} (h7 : b 7 = 0) (i : Fin 4) :
    upperA (linear b) i = 0 := by
  rw [upperA, homog_linear]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = 7
  · subst hj; rw [h7, map_zero, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ 7), mul_zero]
    simp only [Ne.symm hj, ↓reduceIte]
    fin_cases i <;> rfl

/-- **Cross vanishing of linear equations** (any field):
`MppCrossVanish (linear b) ↔ b₇ = 0 ∨ RankOne b`. -/
theorem crossVanish_linear_iff (b : Fin 8 → K) :
    MppCrossVanish (linear b) ↔ b 7 = 0 ∨ RankOne b := by
  have hQ := linear_multiAffine b
  by_cases h7 : b 7 = 0
  · simp only [h7, true_or, iff_true]
    intro z j
    simp [crossPoly, upperA_linear_of_b7 h7]
  · have hreg : ∀ z, eval z (regPoly (linear b)) ≠ 0 := fun z ↦
      (eval_regPoly_ne_zero_iff hQ z).mpr (eightSlopeRegular_of_slope_eq h7 (slope_linear b) _)
    simp only [h7, false_or]
    rw [← linear_agree_iff b h7]
    constructor
    · intro h v
      obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
      exact (agree_iff_cross_eval hQ (hreg z)).mpr ⟨h z 1, h z 2, h z 3⟩
    · intro h z j
      obtain ⟨h1, h2, h3⟩ := (agree_iff_cross_eval hQ (hreg z)).mp (h _)
      fin_cases j
      · simp [crossPoly]
      · exact h1
      · exact h2
      · exact h3

end CrossVanish

end IntegrableSystems.CubeType
