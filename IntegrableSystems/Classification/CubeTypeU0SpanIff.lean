module

public import IntegrableSystems.Classification.CubeTypeU0EdgeFace
public import IntegrableSystems.Classification.CubeTypeU0EdgeShape
public import IntegrableSystems.Classification.CubeTypeU0ConstSlope
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport

/-!
# The degree-two `U₀` branches with slope in `span{1, X₀, X₂}`

Blueprint chapter `Classification_CubeTypeU0SpanIff`.

* `genericAgree_iff_edge`, `not_genericAgree_of_middleSlope`: the edge branch
  `slopePoly R = s₀ X₀ + s₂ X₂ + s₇` with `s₂ ≠ 0`.
* `u0Transl t R = R(X + t)`, `u0TranslEquiv`, `u0Transl_props` (and its component lemmas):
  translation preserves `PolyMA`, `vars`, `totalDegree`, irreducibility, generic agreement
  (`[Infinite K]`, multi-affine `R`) and commutes with `slopePoly`.
* `genericAgree_iff_miwa_of_baseSlope_affine`: slope `a X₀ + c`, `a ≠ 0`.
* `genericAgree_iff_of_slope_mem_span`: the three-way iff (constant, base, edge branches).

Scope: assembly of the branch iffs for slopes in `span{1, X₀, X₂}`. It does not prove that the
slope lies in that span (reduction R2). Nothing here classifies `U₀`, N2 or O2, and nothing here
is a solution of BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the U₀ span branches -/

section Edge

/-- **Edge-branch iff.** For irreducible multi-affine `R` of total degree `≤ 2` with full
support and slope `s₀ X₀ + s₂ X₂ + s₇`, `s₂ ≠ 0`: generic agreement iff `s₀ ≠ 0` and
`s₂ R = u0EdgeQuad s₀ s₂ s₇`. Not a classification of `U₀`, N2 or O2; not BHCC. -/
theorem genericAgree_iff_edge [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ) {s₀ s₂ s₇ : K}
    (hs : slopePoly R = C s₀ * X 0 + C s₂ * X 2 + C s₇) (h2 : s₂ ≠ 0) :
    GenericAgree (evalP R) ↔ s₀ ≠ 0 ∧ C s₂ * R = u0EdgeQuad s₀ s₂ s₇ := by
  obtain ⟨hs', hma, hv', hd', hirr', hga, heq⟩ := edgeSlope_normalize h2 hs
  constructor
  · intro h
    have hR' : PolyMA (C s₂⁻¹ * R) := hma.mpr hR
    have hi' : Irreducible (C s₂⁻¹ * R) := hirr'.mpr hirr
    have h' : GenericAgree (evalP (C s₂⁻¹ * R)) := hga.mpr h
    have hvv : (C s₂⁻¹ * R).vars = Finset.univ := hv'.trans hv
    have hdd : (C s₂⁻¹ * R).totalDegree ≤ 2 := hd'.trans_le hd
    have mem : ∀ i : Fin 8, i ∈ (C s₂⁻¹ * R).vars := fun i ↦ by rw [hvv]; exact Finset.mem_univ i
    obtain ⟨ha, hq⟩ := eq_u0EdgeQuad_of_edgeFaces hR' hdd hvv hs' h'
      (edgeFace_one hi' hR' hs' h' (mem 6)) (edgeFace_two hi' hR' hs' h' (mem 5))
      (edgeFace_four hi' hR' hs' h' (mem 4))
    refine ⟨fun h0 ↦ ha (by rw [h0, zero_div]), heq.mp hq⟩
  · rintro ⟨h0, hq⟩
    have e : evalP (C s₂ * R) = fun f ↦ s₂ * evalP R f := by
      funext f
      simp [evalP]
    have := u0EdgeQuad_genericAgree s₀ s₂ s₇ h0 h2
    rw [← hq, e, Symmetry.genericAgree_smul_iff h2] at this
    exact this

/-- **The middle slope is empty.** Slope `s₂ X₂ + s₇` with `s₂ ≠ 0` admits no generically
agreeing irreducible `R` of the stratum. Not a classification of `U₀`; not BHCC. -/
theorem not_genericAgree_of_middleSlope [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    {s₂ s₇ : K} (hs : slopePoly R = C s₂ * X 2 + C s₇) (h2 : s₂ ≠ 0) :
    ¬ GenericAgree (evalP R) := by
  intro h
  have hs' : slopePoly R = C 0 * X 0 + C s₂ * X 2 + C s₇ := by rw [hs]; simp
  exact ((genericAgree_iff_edge hirr hR hd hv hs' h2).mp h).1 rfl

end Edge

section Transl

/-- **Common translation** `u0Transl t R = R(X₀ + t, …, X₇ + t)`. Project-local (the affine
gauge `y ↦ y + t` on polynomials). -/
def u0Transl (t : K) (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (fun i ↦ X i + C t) R

/-- Translations compose additively. Project-local. -/
theorem u0Transl_u0Transl (s t : K) (R : MvPolynomial (Fin 8) K) :
    u0Transl s (u0Transl t R) = u0Transl (s + t) R := by
  simp only [u0Transl]
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  simp only [map_add, aeval_X, aeval_C, algebraMap_eq]
  ring

/-- The zero translation is the identity. Project-local. -/
theorem u0Transl_zero (R : MvPolynomial (Fin 8) K) : u0Transl 0 R = R := by
  simp only [u0Transl, C_0, add_zero]
  exact aeval_X_left_apply R

/-- `u0Transl (-t)` inverts `u0Transl t`. Project-local. -/
theorem u0Transl_neg_u0Transl (t : K) (R : MvPolynomial (Fin 8) K) :
    u0Transl (-t) (u0Transl t R) = R := by
  rw [u0Transl_u0Transl, neg_add_cancel, u0Transl_zero]

/-- The translation as an algebra automorphism. Project-local. -/
def u0TranslEquiv (t : K) : MvPolynomial (Fin 8) K ≃ₐ[K] MvPolynomial (Fin 8) K :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C t) (aeval fun i ↦ X i + C (-t))
    (algHom_ext fun i ↦ by
      have h : u0Transl t (u0Transl (-t) (X i)) = X i := by
        have := u0Transl_neg_u0Transl (-t) (X i)
        rwa [neg_neg] at this
      exact h)
    (algHom_ext fun i ↦ by
      have h : u0Transl (-t) (u0Transl t (X i)) = X i := u0Transl_neg_u0Transl t (X i)
      exact h)

/-- The automorphism applies `u0Transl`. Project-local. -/
theorem u0TranslEquiv_apply (t : K) (R : MvPolynomial (Fin 8) K) :
    u0TranslEquiv t R = u0Transl t R := rfl

/-- Translation preserves and reflects irreducibility. Project-local. -/
theorem irreducible_u0Transl_iff (t : K) (R : MvPolynomial (Fin 8) K) :
    Irreducible (u0Transl t R) ↔ Irreducible R := by
  rw [← u0TranslEquiv_apply]
  exact MulEquiv.irreducible_iff (u0TranslEquiv t)

/-- Evaluation formula: `evalP (u0Transl t R) f = evalP R (f + t)`. Project-local. -/
theorem evalP_u0Transl (t : K) (R : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    evalP (u0Transl t R) f = evalP R (fun i ↦ f i + t) := by
  simp only [evalP, u0Transl, eval_aeval_eq]
  congr 2
  funext i
  simp

private theorem ut_degreeOf_aeval_le {σ τ : Type*} [Fintype σ] (g : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (i : τ) (n : ℕ)
    (h : ∀ m ∈ P.support, ∑ l, m l * (g l).degreeOf i ≤ n) :
    (aeval g P).degreeOf i ≤ n := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_induction (p := fun p : MvPolynomial τ K ↦ p.degreeOf i ≤ n) _
    (fun a b ha hb ↦ (degreeOf_add_le i a b).trans (max_le ha hb))
    (by rw [degreeOf_zero]; exact Nat.zero_le _) ?_
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), algebraMap_eq]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  refine (degreeOf_prod_le _ _ _).trans ?_
  exact (Finset.sum_le_sum fun l _ ↦ degreeOf_pow_le _ _ _).trans (h m hm)

private theorem ut_totalDegree_aeval_le {σ τ : Type*} [Fintype σ] (g : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (n : ℕ)
    (h : ∀ m ∈ P.support, ∑ l, m l * (g l).totalDegree ≤ n) :
    (aeval g P).totalDegree ≤ n := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_induction (p := fun p : MvPolynomial τ K ↦ p.totalDegree ≤ n) _
    (fun a b ha hb ↦ (totalDegree_add a b).trans (max_le ha hb))
    (by rw [totalDegree_zero]; exact Nat.zero_le _) ?_
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum fun l _ ↦ totalDegree_pow _ _).trans (h m hm)

private theorem ut_degreeOf_gen (t : K) (l i : Fin 8) :
    (X l + C t : MvPolynomial (Fin 8) K).degreeOf i ≤ if l = i then 1 else 0 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · rw [degreeOf_X]
    split_ifs with h1 h2 h2 <;> simp_all
  · rw [degreeOf_C]; exact Nat.zero_le _

/-- Translation does not raise `degreeOf`. Project-local. -/
theorem degreeOf_u0Transl_le (t : K) (R : MvPolynomial (Fin 8) K) (i : Fin 8) :
    (u0Transl t R).degreeOf i ≤ R.degreeOf i := by
  refine ut_degreeOf_aeval_le _ R i _ fun m hm ↦ ?_
  calc ∑ l, m l * (X l + C t : MvPolynomial (Fin 8) K).degreeOf i
      ≤ ∑ l, m l * (if l = i then 1 else 0) :=
        Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul_left _ (ut_degreeOf_gen t l i)
    _ = m i := by simp
    _ ≤ R.degreeOf i := monomial_le_degreeOf i hm

/-- Translation preserves `degreeOf`. Project-local. -/
theorem degreeOf_u0Transl (t : K) (R : MvPolynomial (Fin 8) K) (i : Fin 8) :
    (u0Transl t R).degreeOf i = R.degreeOf i := by
  refine (degreeOf_u0Transl_le t R i).antisymm ?_
  conv_lhs => rw [← u0Transl_neg_u0Transl t R]
  exact degreeOf_u0Transl_le _ _ i

/-- Translation preserves multi-affinity. Project-local. -/
theorem polyMA_u0Transl_iff (t : K) (R : MvPolynomial (Fin 8) K) :
    PolyMA (u0Transl t R) ↔ PolyMA R := by
  simp only [PolyMA, degreeOf_u0Transl]

/-- Translation preserves the variables. Project-local. -/
theorem vars_u0Transl (t : K) (R : MvPolynomial (Fin 8) K) :
    (u0Transl t R).vars = R.vars := by
  ext i
  rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero, degreeOf_u0Transl]

/-- Translation does not raise the total degree. Project-local. -/
theorem totalDegree_u0Transl_le (t : K) (R : MvPolynomial (Fin 8) K) :
    (u0Transl t R).totalDegree ≤ R.totalDegree := by
  refine ut_totalDegree_aeval_le _ R _ fun m hm ↦ ?_
  calc ∑ l, m l * (X l + C t : MvPolynomial (Fin 8) K).totalDegree ≤ ∑ l, m l * 1 :=
        Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul_left _ <| (totalDegree_add _ _).trans
          (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; exact Nat.zero_le _))
    _ = m.degree := by simp [Finsupp.degree_eq_sum]
    _ ≤ R.totalDegree := le_totalDegree hm

/-- Translation preserves the total degree. Project-local. -/
theorem totalDegree_u0Transl (t : K) (R : MvPolynomial (Fin 8) K) :
    (u0Transl t R).totalDegree = R.totalDegree := by
  refine (totalDegree_u0Transl_le t R).antisymm ?_
  conv_lhs => rw [← u0Transl_neg_u0Transl t R]
  exact totalDegree_u0Transl_le _ _

/-- For multi-affine `R`, the evaluation of the translate is the residual of the translated
coefficient vector. Project-local bridge to `translC`. -/
theorem evalP_u0Transl_eq_residual {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (t : K) :
    evalP (u0Transl t R) =
      Multiaffine.residual (translC t (Multiaffine.recover R)) := by
  funext f
  rw [residual_translC, evalP_u0Transl, evalP, ← Multiaffine.eval_polynomial,
    Multiaffine.polynomial_recover R hR]

/-- **Translation preserves and reflects generic agreement** (infinite field, multi-affine
`R`): the affine gauge `y ↦ y + t`. Project-local. -/
theorem genericAgree_u0Transl_iff [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (t : K) : GenericAgree (evalP (u0Transl t R)) ↔ GenericAgree (evalP R) := by
  have e : evalP R = Multiaffine.residual (Multiaffine.recover R) := by
    funext f
    rw [evalP, ← Multiaffine.eval_polynomial, Multiaffine.polynomial_recover R hR]
  rw [evalP_u0Transl_eq_residual hR, e]
  exact genericAgree_residual_translC_iff t _

/-- **Slope commutes with translation** (infinite field, multi-affine `R`):
`slopePoly (u0Transl t R) = u0Transl t (slopePoly R)`. Project-local. -/
theorem slopePoly_u0Transl [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (t : K) :
    slopePoly (u0Transl t R) = u0Transl t (slopePoly R) := by
  apply MvPolynomial.funext
  intro x
  have hA := multiAffine_evalP hR
  have e : ∀ c : K, (fun i ↦ update x 7 c i + t) = update (fun i ↦ x i + t) 7 (c + t) := by
    intro c
    funext i
    by_cases hi : i = 7
    · subst hi; simp
    · simp [update_of_ne hi]
  have h1 := hA (fun i ↦ x i + t) 7 (1 + t)
  have h0 := hA (fun i ↦ x i + t) 7 (0 + t)
  have ev := evalP_u0Transl t (slopePoly R) x
  rw [evalP, evalP] at ev
  rw [eval_slopePoly, ev, eval_slopePoly, slope, slope, evalP_u0Transl, evalP_u0Transl, e, e,
    h1, h0]
  ring

/-- **Translation preserves the standing hypotheses** (bundle of the lemmas above; infinite
field, multi-affine `R`): inverse `u0Transl (-t)`, `PolyMA`, `vars`, `totalDegree`,
irreducibility, the evaluation formula, generic agreement and the slope. Project-local. -/
theorem u0Transl_props [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (t : K) :
    u0Transl (-t) (u0Transl t R) = R ∧ PolyMA (u0Transl t R) ∧
      (u0Transl t R).vars = R.vars ∧ (u0Transl t R).totalDegree = R.totalDegree ∧
      (Irreducible (u0Transl t R) ↔ Irreducible R) ∧
      (∀ f, evalP (u0Transl t R) f = evalP R (fun i ↦ f i + t)) ∧
      (GenericAgree (evalP (u0Transl t R)) ↔ GenericAgree (evalP R)) ∧
      slopePoly (u0Transl t R) = u0Transl t (slopePoly R) :=
  ⟨u0Transl_neg_u0Transl t R, (polyMA_u0Transl_iff t R).mpr hR, vars_u0Transl t R,
    totalDegree_u0Transl t R, irreducible_u0Transl_iff t R, evalP_u0Transl t R,
    genericAgree_u0Transl_iff hR t, slopePoly_u0Transl hR t⟩

end Transl

section Base

/-- **Base-branch iff with a constant term.** For irreducible multi-affine `R` of total degree
`≤ 2` with slope `a X₀ + c`, `a ≠ 0`: generic agreement iff `R` is the translate by `c / a` of
a Miwa form `a X₀X₇ + b X₁X₆ - b X₂X₅ + b X₃X₄`, `b ≠ 0`. Not a classification of `U₀`, N2 or
O2; not BHCC. -/
theorem genericAgree_iff_miwa_of_baseSlope_affine [Infinite K] {R : MvPolynomial (Fin 8) K}
    {a c : K} (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (ha : a ≠ 0)
    (hs : slopePoly R = C a * X 0 + C c) :
    GenericAgree (evalP R) ↔ ∃ b : K, b ≠ 0 ∧
      R = u0Transl (c / a) (C a * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 +
        C b * X 3 * X 4) := by
  obtain ⟨hinv, hR', -, hd', hirr', -, hga, hs'⟩ := u0Transl_props hR (-(c / a))
  have hs'' : slopePoly (u0Transl (-(c / a)) R) = C a * X 0 := by
    rw [hs', hs]
    simp only [u0Transl, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq]
    have : C a * C (-(c / a)) + C c = (0 : MvPolynomial (Fin 8) K) := by
      rw [← C_mul, ← C_add, mul_neg, mul_div_cancel₀ c ha, neg_add_cancel, C_0]
    linear_combination this
  rw [← hga, genericAgree_iff_miwa_of_baseSlope_quadratic (hirr'.mpr hirr) hR'
    (hd'.trans_le hd) ha hs'']
  refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    rw [h, neg_neg] at hinv
    exact hinv.symm
  · intro h
    rw [h, u0Transl_u0Transl, neg_add_cancel, u0Transl_zero]

end Base

section Span

/-- **`U₀` in total degree `≤ 2` with slope in `span{1, X₀, X₂}`.** For irreducible
multi-affine `R` of total degree `≤ 2` with full support and slope `s₀ X₀ + s₂ X₂ + s₇`:
generic agreement iff one of the constant, base (translated Miwa) or edge branches holds. It
does not prove that the slope lies in this span (R2). Not a classification of `U₀`, N2 or O2;
not BHCC. -/
theorem genericAgree_iff_of_slope_mem_span [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    {s₀ s₂ s₇ : K} (hs : slopePoly R = C s₀ * X 0 + C s₂ * X 2 + C s₇) :
    GenericAgree (evalP R) ↔
      (s₀ = 0 ∧ s₂ = 0 ∧ s₇ ≠ 0 ∧ R.totalDegree ≤ 1 ∧
          RankOne (fun i ↦ R.coeff (Finsupp.single i 1))) ∨
        (s₂ = 0 ∧ s₀ ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ R = u0Transl (s₇ / s₀)
          (C s₀ * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4)) ∨
        (s₂ ≠ 0 ∧ s₀ ≠ 0 ∧ C s₂ * R = u0EdgeQuad s₀ s₂ s₇) := by
  by_cases h2 : s₂ = 0
  · subst h2
    have hs' : slopePoly R = C s₀ * X 0 + C s₇ := by rw [hs]; simp
    by_cases h0 : s₀ = 0
    · subst h0
      have hs'' : slopePoly R = C s₇ := by rw [hs']; simp
      by_cases h7 : s₇ = 0
      · subst h7
        exfalso
        have e := eq_X_seven_mul_slopePoly_add hR
        rw [hs'', C_0, mul_zero, zero_add] at e
        have h7v : (7 : Fin 8) ∈ R.vars := by rw [hv]; exact Finset.mem_univ _
        rw [e] at h7v
        have := vars_constPoly_subset R h7v
        simp at this
      · rw [genericAgree_iff_rankOne_of_constSlope hR hd hs'' h7]
        simp [h7]
    · rw [genericAgree_iff_miwa_of_baseSlope_affine hirr hR hd h0 hs']
      simp [h0]
  · rw [genericAgree_iff_edge hirr hR hd hv hs h2]
    simp [h2]

end Span

end

end IntegrableSystems.CubeType
