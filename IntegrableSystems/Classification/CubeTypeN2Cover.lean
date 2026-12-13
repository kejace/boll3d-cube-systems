module

public import IntegrableSystems.Classification.CubeTypeN2Products
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# N2 cover: content factorization, support strata and the conditional cover theorem

Forward test only (vertex `7` solved), for polynomial cube equations `P ∈ K[X₀, …, X₇]` of
degree at most one in every variable (`PolyMA`).

* `degreeOf_seven_of_genericAgree`: generic agreement forces `deg₇ P = 1`.
* `exists_content_factor`: `P = A R` with `A` free of `X₇`, `R` irreducible of degree one in
  `X₇`, and disjoint variables.
* `genericAgree_evalP_mul_iff`: the content factor `A` can be cancelled.
* The vertex and edge strata `u ∈ {4, 5, 6, 7}` of the principal supports: syntactic normal
  forms `VertexForm`, `EdgeForm` and their generic agreement.
* `genericAgree_iff_strata`: the conditional cover theorem, assuming the named open obligations
  `N2OpenObligations` (support, and the classification of the strata `u ∈ {0, 1, 2, 3}`).

Scope: a conditional cover; not an N2 classification. The images under `T₁₂` and the flip are
not treated. Not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — N2 cover -/

section PolyMA

/-- Degree at most one in every variable: the polynomial form of multi-affinity. -/
def PolyMA (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ v, P.degreeOf v ≤ 1

/-- Evaluation of a polynomial as an eight-argument cube equation. -/
def evalP (P : MvPolynomial (Fin 8) K) : (Fin 8 → K) → K :=
  fun f ↦ eval f P

/-- Evaluation is multiplicative, pointwise. -/
theorem evalP_mul (A R : MvPolynomial (Fin 8) K) :
    evalP (A * R) = fun f ↦ evalP A f * evalP R f := by
  funext f; simp [evalP]

/-- **Evaluation of a multi-affine polynomial is multi-affine** (via the residual of its
recovered coefficient family). Project-local bridge. -/
theorem multiAffine_evalP {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    MultiAffine (evalP P) := by
  have e : evalP P = Multiaffine.residual (Multiaffine.recover P) := by
    funext f
    rw [evalP, ← Multiaffine.eval_polynomial, Multiaffine.polynomial_recover P hP]
  rw [e]
  exact residual_multiAffine _

/-- **A factor without `X₇` is independent of the last value.** Project-local. -/
theorem evalP_update_seven {A : MvPolynomial (Fin 8) K} (hA : A.degreeOf 7 = 0)
    (f : Fin 8 → K) (y : K) : evalP A (update f 7 y) = evalP A f := by
  have hd : ∀ d ∈ A.support, d 7 = 0 := fun d hd ↦
    Nat.le_zero.mp ((degreeOf_le_iff.mp hA.le) d hd)
  simp only [evalP, eval_eq']
  refine Finset.sum_congr rfl fun d hdA ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 7
  · subst hi; rw [hd d hdA, pow_zero, pow_zero]
  · rw [update_of_ne hi]

/-- An equation with identically vanishing slope has no generic agreement over an infinite
field. Project-local helper. -/
theorem not_genericAgree_of_slope_eq_zero [Infinite K] {Q : (Fin 8 → K) → K}
    (h : ∀ F, slope Q F = 0) : ¬ GenericAgree Q := by
  intro hQ
  obtain ⟨a, ha⟩ := exists_regular_of_genericAgree hQ
  exact ha.1 (h _)

/-- The slope of a polynomial without `X₇` vanishes. -/
theorem slope_evalP_of_degreeOf_eq_zero {A : MvPolynomial (Fin 8) K} (hA : A.degreeOf 7 = 0)
    (F : Fin 8 → K) : slope (evalP A) F = 0 := by
  simp [slope, evalP_update_seven hA]

/-- **Generic agreement forces a nonzero polynomial.** (Named with the `_evalP` suffix: the
coefficient-family `ne_zero_of_genericAgree` already exists.) -/
theorem ne_zero_of_genericAgree_evalP [Infinite K] {P : MvPolynomial (Fin 8) K}
    (h : GenericAgree (evalP P)) : P ≠ 0 := by
  rintro rfl
  exact not_genericAgree_of_slope_eq_zero
    (slope_evalP_of_degreeOf_eq_zero (by simp [degreeOf_zero])) h

/-- **Generic agreement forces degree one in the last value**: over an infinite field, for
multi-affine `P` with generic agreement, `deg₇ P = 1`. -/
theorem degreeOf_seven_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (h : GenericAgree (evalP P)) : P.degreeOf 7 = 1 := by
  have h1 := hP 7
  have h0 : P.degreeOf 7 ≠ 0 := fun h0 ↦
    not_genericAgree_of_slope_eq_zero (slope_evalP_of_degreeOf_eq_zero h0) h
  omega

end PolyMA

/-! ## Content factorization -/

section Factor

/-- A unit of `K[X₀, …, X₇]` has degree zero in every variable. -/
theorem degreeOf_eq_zero_of_isUnit {x : MvPolynomial (Fin 8) K} (hx : IsUnit x) (v : Fin 8) :
    x.degreeOf v = 0 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hx0 : x ≠ 0 := hx.ne_zero
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have := degreeOf_mul_eq (n := v) hx0 hy0
  rw [hy, ← C_1, degreeOf_C] at this
  omega

/-- Every nonzero polynomial of positive degree in `X₇` has an irreducible divisor of positive
degree in `X₇`. -/
theorem exists_irreducible_dvd_degreeOf_seven {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0)
    (h7 : 1 ≤ P.degreeOf 7) : ∃ R, Irreducible R ∧ R ∣ P ∧ 1 ≤ R.degreeOf 7 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hP
  | unit x hx => rw [degreeOf_eq_zero_of_isUnit hx] at h7; omega
  | mul a p ha hp ih =>
    rw [degreeOf_mul_eq hp.ne_zero ha] at h7
    by_cases hp7 : 1 ≤ p.degreeOf 7
    · exact ⟨p, hp, dvd_mul_right p a, hp7⟩
    · obtain ⟨R, hR, hRa, hR7⟩ := ih ha (by omega)
      exact ⟨R, hR, hRa.mul_left p, hR7⟩

/-- **Content factorization**: a nonzero multi-affine polynomial `P` with `deg₇ P = 1` is
`A R` with `A` free of `X₇`, `R` irreducible with `deg₇ R = 1`, both multi-affine, and with
disjoint variables. Project-local (UFD structure of `MvPolynomial` plus degree additivity). -/
theorem exists_content_factor {P : MvPolynomial (Fin 8) K} (hP0 : P ≠ 0) (hP : PolyMA P)
    (h7 : P.degreeOf 7 = 1) :
    ∃ A R : MvPolynomial (Fin 8) K, P = A * R ∧ A.degreeOf 7 = 0 ∧ Irreducible R ∧
      R.degreeOf 7 = 1 ∧ PolyMA A ∧ PolyMA R ∧ ∀ v, A.degreeOf v = 0 ∨ R.degreeOf v = 0 := by
  obtain ⟨R, hR, ⟨A, rfl⟩, hR7⟩ := exists_irreducible_dvd_degreeOf_seven hP0 (by omega)
  have hR0 : R ≠ 0 := hR.ne_zero
  have hA0 : A ≠ 0 := right_ne_zero_of_mul hP0
  have hdeg : ∀ v, (R * A).degreeOf v = A.degreeOf v + R.degreeOf v := fun v ↦ by
    rw [degreeOf_mul_eq hR0 hA0, add_comm]
  have h7' := hdeg 7
  refine ⟨A, R, mul_comm _ _, by omega, hR, by omega, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · have := hP v; have := hdeg v; omega
  · have := hP v; have := hdeg v; omega
  · have := hP v; have := hdeg v; omega

/-- **Polynomial content criterion**: over an infinite field, for `A` free of `X₇` and `R`,
`A R` multi-affine, `GenericAgree (A R)` iff `GenericAgree R` and `A R` has an eight-slope
regular datum. -/
theorem genericAgree_evalP_mul_iff [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA : A.degreeOf 7 = 0) (hR : PolyMA R) (hAR : PolyMA (A * R)) :
    GenericAgree (evalP (A * R)) ↔
      GenericAgree (evalP R) ∧ ∃ v : Initial K, v.EightSlopeRegular (evalP (A * R)) := by
  have hAR' := multiAffine_evalP hAR
  rw [evalP_mul] at hAR' ⊢
  exact genericAgree_mul_iff (evalP_update_seven hA) (multiAffine_evalP hR) hAR'

end Factor

/-! ## Support strata -/

section Strata

/-- **Principal supports**: `U_u` is the up-set of the vertex `u` in the cube order (vertices in
weight order `0 = ∅`, `1, 2, 3` singletons, `4 = {1,2}`, `5 = {1,3}`, `6 = {2,3}`, `7` top). -/
def principalSupport : Fin 8 → Finset (Fin 8) :=
  ![Finset.univ, {1, 4, 5, 7}, {2, 4, 6, 7}, {3, 5, 6, 7}, {4, 7}, {5, 7}, {6, 7}, {7}]

/-- Vertex normal form `λ X₇ + μ` with `λ ≠ 0` (syntactic; no generic agreement). -/
def VertexForm (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ l m : K, l ≠ 0 ∧ R = C l * X 7 + C m

/-- Edge normal form `a X_u X₇ + b X₇ + c X_u + d` with `ad - bc ≠ 0` (syntactic). -/
def EdgeForm (u : Fin 8) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a b c d : K, a * d - b * c ≠ 0 ∧ R = C a * X u * X 7 + C b * X 7 + C c * X u + C d

/-- A multi-affine polynomial with variables in `S` is the sum of its squarefree monomials over
subsets of `S`. -/
theorem eq_sum_powerset_of_vars_subset {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {S : Finset (Fin 8)} (hS : R.vars ⊆ S) :
    R = ∑ s ∈ S.powerset, C (Multiaffine.recover R s) * ∏ v ∈ s, X v := by
  conv_lhs => rw [← Multiaffine.polynomial_recover R hR]
  rw [Multiaffine.polynomial]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
  have : Multiaffine.recover R s = 0 := by
    by_contra h
    apply hs
    rw [Finset.mem_powerset]
    intro i hi
    apply hS
    rw [mem_vars_iff_mem_support]
    exact ⟨_, mem_support_iff.mpr h, by rw [Multiaffine.squarefreeExponent_support]; exact hi⟩
  simp [this]

private theorem powerset_seven : ({7} : Finset (Fin 8)).powerset = {∅, {7}} := by decide

/-- **Vertex stratum, shape**: a multi-affine polynomial with `vars R = {7}` is in vertex
normal form. -/
theorem vertexForm_of_vars {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hv : R.vars = {7}) :
    VertexForm R := by
  have e := eq_sum_powerset_of_vars_subset hR hv.le
  rw [powerset_seven, Finset.sum_pair (by simp)] at e
  simp only [Finset.prod_empty, mul_one, Finset.prod_singleton] at e
  refine ⟨Multiaffine.recover R {7}, Multiaffine.recover R ∅, fun h0 ↦ ?_, e.trans (by ring)⟩
  rw [h0, C_0, zero_mul, add_zero] at e
  rw [e, vars_C] at hv
  exact absurd hv (by simp)

/-- **Vertex stratum, agreement**: over any field, a vertex form has generic agreement
(witness `1`). -/
theorem genericAgree_of_vertexForm {R : MvPolynomial (Fin 8) K} (h : VertexForm R) :
    GenericAgree (evalP R) := by
  obtain ⟨l, m, hl, rfl⟩ := h
  have hs : ∀ F, slope (evalP (C l * X 7 + C m)) F = l := fun F ↦ by
    simp [slope, evalP]
  have hsol : ∀ F, solve (evalP (C l * X 7 + C m)) F = -m / l := fun F ↦ by
    rw [solve, hs]; simp [evalP]
  refine ⟨1, one_ne_zero, fun z _ ↦ ⟨eightSlopeRegular_of_slope_eq hl hs _, ?_⟩⟩
  simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol]
  exact ⟨trivial, trivial, trivial⟩

/-- A unit of `K[X₀, …, X₇]` evaluates to a nonzero value everywhere. -/
theorem eval_ne_zero_of_isUnit {x : MvPolynomial (Fin 8) K} (hx : IsUnit x) (f : Fin 8 → K) :
    eval f x ≠ 0 :=
  (hx.map (eval f)).ne_zero

/-- A multi-affine polynomial with variables in `{u, 7}` is
`a X_u X₇ + b X₇ + c X_u + d` with its recovered coefficients. -/
theorem eq_edge_of_vars_subset {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {u : Fin 8}
    (hu7 : u ≠ 7) (hv : R.vars ⊆ {u, 7}) :
    R = C (Multiaffine.recover R {u, 7}) * X u * X 7 + C (Multiaffine.recover R {7}) * X 7 +
      C (Multiaffine.recover R {u}) * X u + C (Multiaffine.recover R ∅) := by
  have e := eq_sum_powerset_of_vars_subset hR hv
  rw [Finset.sum_powerset_insert (by simpa using hu7), powerset_seven,
    Finset.sum_pair (by simp), Finset.sum_pair (by simp)] at e
  simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, insert_empty_eq] at e
  rw [Finset.prod_insert (by simpa using hu7), Finset.prod_singleton] at e
  exact e.trans (by ring)

/-- `vars (C c * X u + C d) ⊆ {u}`. -/
private theorem vars_affine_subset (c d : K) (u : Fin 8) :
    (C c * X u + C d : MvPolynomial (Fin 8) K).vars ⊆ {u} := by
  classical
  refine (vars_add_subset _ _).trans ?_
  rw [vars_C, Finset.union_empty]
  refine (vars_mul _ _).trans ?_
  rw [vars_C, Finset.empty_union]
  rw [vars_X]

/-- **Edge strata, shape**: for `u ∈ {4, 5, 6}`, an irreducible multi-affine polynomial with
`vars R = {u, 7}` is in edge normal form (`ad - bc ≠ 0`). -/
theorem edgeForm_of_vars {R : MvPolynomial (Fin 8) K} {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    (hirr : Irreducible R) (hR : PolyMA R) (hv : R.vars = {u, 7}) : EdgeForm u R := by
  have hu7 : u ≠ 7 := by rcases hu with rfl | rfl | rfl <;> decide
  have e := eq_edge_of_vars_subset hR hu7 hv.le
  set a := Multiaffine.recover R {u, 7}
  set b := Multiaffine.recover R {7}
  set c := Multiaffine.recover R {u}
  set d := Multiaffine.recover R ∅
  refine ⟨a, b, c, d, fun hdet ↦ ?_, e⟩
  by_cases ha : a = 0
  · have hbc : b * c = 0 := by rw [ha] at hdet; linear_combination -hdet
    rcases mul_eq_zero.mp hbc with hb | hc
    · -- `R = c X_u + d`: `7 ∉ vars R`.
      have h7 : (7 : Fin 8) ∈ R.vars := by rw [hv]; simp
      rw [e, ha, hb, C_0] at h7
      simp only [zero_mul, zero_add] at h7
      have := vars_affine_subset c d u h7
      rw [Finset.mem_singleton] at this
      exact hu7 this.symm
    · -- `R = b X₇ + d`: `u ∉ vars R`.
      have hu' : u ∈ R.vars := by rw [hv]; simp
      rw [e, ha, hc, C_0] at hu'
      simp only [zero_mul, zero_add, add_zero] at hu'
      have := vars_affine_subset b d 7 hu'
      rw [Finset.mem_singleton] at this
      exact hu7 this
  · -- `R = a⁻¹ (a X_u + b)(a X₇ + c)`.
    have hd : d = a⁻¹ * b * c := by
      field_simp
      linear_combination hdet
    have hinv : (C a⁻¹ * C a : MvPolynomial (Fin 8) K) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ ha, C_1]
    have hfac : R = (C a⁻¹ * (C a * X u + C b)) * (C a * X 7 + C c) := by
      rw [e, hd, C_mul, C_mul]
      linear_combination (-(C a * X u * X 7) - C c * X u - C b * X 7) * hinv
    rcases hirr.isUnit_or_isUnit hfac with h1 | h2
    · apply eval_ne_zero_of_isUnit h1 (update 0 u (-b / a))
      simp only [map_mul, map_add, eval_C, eval_X, update_self]
      field_simp
      ring
    · apply eval_ne_zero_of_isUnit h2 (update 0 7 (-c / a))
      simp only [map_add, map_mul, eval_C, eval_X, update_self]
      field_simp
      ring

/-- **Edge strata, agreement**: over any field, for `u ∈ {4, 5, 6}`, an edge form has generic
agreement (`edgeMobius_genericAgree`). -/
theorem genericAgree_of_edgeForm {R : MvPolynomial (Fin 8) K} {u : Fin 8}
    (hu : u = 4 ∨ u = 5 ∨ u = 6) (h : EdgeForm u R) : GenericAgree (evalP R) := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := h
  have e : evalP (C a * X u * X 7 + C b * X 7 + C c * X u + C d) =
      fun f ↦ a * f u * f 7 + b * f 7 + c * f u + d := by
    funext f; simp [evalP]
  rw [e]
  exact edgeMobius_genericAgree u hu hdet

end Strata

/-! ## The conditional cover theorem -/

section Cover

variable (N₀ N₁ N₂ N₃ : MvPolynomial (Fin 8) K → Prop)

/-- The normal form attached to the stratum `u`: the open predicates `N_u` for `u ≤ 3`,
`EdgeForm u` for `u ∈ {4, 5, 6}`, `VertexForm` for `u = 7`. -/
def strataForm : Fin 8 → MvPolynomial (Fin 8) K → Prop :=
  ![N₀, N₁, N₂, N₃, EdgeForm 4, EdgeForm 5, EdgeForm 6, VertexForm]

/-- **Named open obligations of the N2 cover** (hypotheses, not theorems): the support
statement S3.N2a′ and the classification of the strata `u ∈ {0, 1, 2, 3}` by the predicates
`N₀, …, N₃`. Instantiating `N_u` with generic agreement itself makes `classify` trivial and is
not a classification. -/
structure N2OpenObligations : Prop where
  /-- Support: a primitive equation with generic agreement has a principal support. -/
  support : ∀ R : MvPolynomial (Fin 8) K, Irreducible R → PolyMA R → R.degreeOf 7 = 1 →
    GenericAgree (evalP R) → ∃ u, R.vars = principalSupport u
  /-- Classification of the square and full-support strata `u ∈ {0, 1, 2, 3}`. -/
  classify : ∀ u : Fin 8, u.val ≤ 3 → ∀ R : MvPolynomial (Fin 8) K, Irreducible R → PolyMA R →
    R.vars = principalSupport u → (GenericAgree (evalP R) ↔ strataForm N₀ N₁ N₂ N₃ u R)

variable {N₀ N₁ N₂ N₃}

/-- **Conditional N2 cover**: over an infinite field, assuming the open obligations, a
multi-affine `P` has generic agreement iff `P = A R` with `A` free of `X₇`, `R` irreducible with
principal support `U_u` and in the normal form of the stratum `u`, and `P` has an eight-slope
regular datum. Forward test only; conditional, not an N2 classification; the `T₁₂` and flip
images are not treated. -/
theorem genericAgree_iff_strata [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hN : N2OpenObligations N₀ N₁ N₂ N₃) :
    GenericAgree (evalP P) ↔
      ∃ (u : Fin 8) (A R : MvPolynomial (Fin 8) K), P = A * R ∧ A.degreeOf 7 = 0 ∧
        Irreducible R ∧ R.vars = principalSupport u ∧ strataForm N₀ N₁ N₂ N₃ u R ∧
        ∃ v : Initial K, v.EightSlopeRegular (evalP P) := by
  constructor
  · intro h
    obtain ⟨A, R, rfl, hA7, hirr, hR7, -, hRMA, -⟩ := exists_content_factor
      (ne_zero_of_genericAgree_evalP h) hP (degreeOf_seven_of_genericAgree hP h)
    obtain ⟨hRg, v, hv⟩ := (genericAgree_evalP_mul_iff hA7 hRMA hP).mp h
    obtain ⟨u, hu⟩ := hN.support R hirr hRMA hR7 hRg
    refine ⟨u, A, R, rfl, hA7, hirr, hu, ?_, v, hv⟩
    fin_cases u
    · exact (hN.classify 0 (by decide) R hirr hRMA hu).mp hRg
    · exact (hN.classify 1 (by decide) R hirr hRMA hu).mp hRg
    · exact (hN.classify 2 (by decide) R hirr hRMA hu).mp hRg
    · exact (hN.classify 3 (by decide) R hirr hRMA hu).mp hRg
    · exact edgeForm_of_vars (u := 4) (by decide) hirr hRMA hu
    · exact edgeForm_of_vars (u := 5) (by decide) hirr hRMA hu
    · exact edgeForm_of_vars (u := 6) (by decide) hirr hRMA hu
    · exact vertexForm_of_vars hRMA hu
  · rintro ⟨u, A, R, rfl, hA7, hirr, hu, hform, v, hv⟩
    have hR0 : R ≠ 0 := hirr.ne_zero
    have hA0 : A ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hv
      exact hv.1 (slope_evalP_of_degreeOf_eq_zero (by simp [degreeOf_zero]) _)
    have hRMA : PolyMA R := fun w ↦ by
      have := hP w
      rw [degreeOf_mul_eq hA0 hR0] at this
      omega
    have hRg : GenericAgree (evalP R) := by
      fin_cases u
      · exact (hN.classify 0 (by decide) R hirr hRMA hu).mpr hform
      · exact (hN.classify 1 (by decide) R hirr hRMA hu).mpr hform
      · exact (hN.classify 2 (by decide) R hirr hRMA hu).mpr hform
      · exact (hN.classify 3 (by decide) R hirr hRMA hu).mpr hform
      · exact genericAgree_of_edgeForm (u := 4) (by decide) hform
      · exact genericAgree_of_edgeForm (u := 5) (by decide) hform
      · exact genericAgree_of_edgeForm (u := 6) (by decide) hform
      · exact genericAgree_of_vertexForm hform
    exact (genericAgree_evalP_mul_iff hA7 hRMA hP).mpr ⟨hRg, v, hv⟩

end Cover

end IntegrableSystems.CubeType
