module

public import IntegrableSystems.Classification.CubeTypeMixedVertexQuotient
public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace

/-!
# A strict parity orbit that contains no homogeneous declared representative

The three shifted odd lower slots and the top vertex have a parity-wise projective
normalization to `X 7`. The original declared relation is strictly smaller: a common-orbit
barrier and three distinct roots obstruct every homogeneous declared target.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedOddParityStrict

open Function Finset MvPolynomial HomRedDecl HomRedMonomialClosure

noncomputable section

variable {K : Type*} [Field K]

/-- The full three-odd-slot shifted control. -/
def oddTriple (t : K) : MvPolynomial (Fin 8) K :=
  (X 1 + C t) * (X 2 + C t) * (X 3 + C t) * X 7

private theorem prod_affine (p q : Fin 8 → K) :
    ∏ k, (C (p k) * X k + C (q k) : MvPolynomial (Fin 8) K) =
      ∑ R : Finset (Fin 8), C ((∏ k ∈ R, p k) * ∏ k ∈ Rᶜ, q k) * ∏ k ∈ R, X k := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [← compl_eq_univ_sdiff, prod_mul_distrib, map_mul, map_prod, map_prod]
  ring

private theorem coeff_prod_affine (p q : Fin 8 → K) (R : Finset (Fin 8)) :
    (∏ k, (C (p k) * X k + C (q k) : MvPolynomial (Fin 8) K)).coeff
        (Multiaffine.squarefreeExponent R) = (∏ k ∈ R, p k) * ∏ k ∈ Rᶜ, q k := by
  rw [prod_affine, coeff_sum]
  simp only [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff]
  simp

private theorem cubePull_prod_affine (p q : Fin 8 → K) (ν : Fin 8 → K × K × K × K) :
    cubePull (∏ k, (C (p k) * X k + C (q k))) ν =
      ∏ k, (C (p k * (ν k).1 + q k * (ν k).2.2.1) * X k +
        C (p k * (ν k).2.1 + q k * (ν k).2.2.2)) := by
  have he : (∏ k, (C (p k * (ν k).1 + q k * (ν k).2.2.1) * X k +
        C (p k * (ν k).2.1 + q k * (ν k).2.2.2)) : MvPolynomial (Fin 8) K) =
      ∏ k, (C (p k) * (C (ν k).1 * X k + C (ν k).2.1) +
        C (q k) * (C (ν k).2.2.1 * X k + C (ν k).2.2.2)) := by
    apply prod_congr rfl
    intro k _
    simp only [map_add, map_mul]
    ring
  rw [he, cubePull]
  conv_rhs => rw [prod_add, powerset_univ]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [coeff_prod_affine, ← compl_eq_univ_sdiff, prod_mul_distrib, prod_mul_distrib, map_mul,
    map_prod, map_prod]
  ring

private theorem degreeOf_affine (v k : Fin 8) (a b : K) :
    (C a * X k + C b : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v a).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem polyMA_affine_prod (p q : Fin 8 → K) :
    PolyMA (∏ k, (C (p k) * X k + C (q k))) := by
  intro v
  refine (degreeOf_prod_le v univ _).trans ?_
  exact (sum_le_sum fun k _ ↦ degreeOf_affine v k (p k) (q k)).trans (by simp)

private theorem eval_affine_prod_update (a b z : Fin 8 → K) (s : Fin 8) (x : K) :
    evalP (∏ j, (C (a j) * X j + C (b j))) (update z s x) =
      (∏ j ∈ univ.erase s, (a j * z j + b j)) * (a s * x + b s) := by
  simp only [evalP, map_prod, map_add, map_mul, eval_C, eval_X]
  rw [← mul_prod_erase univ _ (mem_univ s)]
  simp only [update_self]
  rw [prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]]
  ring

/-- Over an infinite field with two nonzero, global sign-homogeneity of a nonzero
product of affine factors in distinct slots forces every factor to be pure. This uses
actual evaluations and does not assume injectivity of a factor parameterization. -/
theorem affine_pure_of_signHom [Infinite K] (h2 : (2 : K) ≠ 0) (a b : Fin 8 → K)
    (h0 : (∏ j, (C (a j) * X j + C (b j)) : MvPolynomial (Fin 8) K) ≠ 0)
    (hs : SignHom (evalP (∏ j, (C (a j) * X j + C (b j))))) :
    ∀ s, a s = 0 ∨ b s = 0 := by
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr h0
  change evalP (∏ j, (C (a j) * X j + C (b j))) z ≠ 0 at hz
  obtain ⟨ε, hε⟩ := hs
  have hε0 : ε ≠ 0 := by
    intro he
    have h := hε (fun j ↦ -z j)
    simp only [neg_neg, he, zero_mul] at h
    exact hz h
  have hn : evalP (∏ j, (C (a j) * X j + C (b j))) (fun j ↦ -z j) ≠ 0 := by
    rw [hε]
    exact mul_ne_zero hε0 hz
  intro s
  by_contra h
  obtain ⟨ha, hb⟩ := not_or.mp h
  let p := ∏ j ∈ univ.erase s, (a j * z j + b j)
  let n := ∏ j ∈ univ.erase s, (a j * (-z j) + b j)
  have hn0 : n ≠ 0 := by
    have he := eval_affine_prod_update a b (fun j ↦ -z j) s (-z s)
    simp only [update_eq_self] at he
    rw [he] at hn
    exact left_ne_zero_of_mul hn
  have he (x : K) : n * (a s * (-x) + b s) = ε * (p * (a s * x + b s)) := by
    have h := hε (update z s x)
    have hu : (fun j ↦ -update z s x j) = update (fun j ↦ -z j) s (-x) := by
      funext j
      by_cases hj : j = s <;> simp [hj]
    rw [hu, eval_affine_prod_update, eval_affine_prod_update] at h
    exact h
  have hzero := he 0
  simp only [neg_zero, mul_zero, zero_add] at hzero
  have hep : ε * p = n := (mul_right_cancel₀ hb (by simpa only [mul_assoc] using hzero)).symm
  have hone := he 1
  simp only [mul_neg_one, mul_one, ← mul_assoc, hep] at hone
  have hlin := mul_left_cancel₀ hn0 hone
  have hz2 : (2 : K) * a s = 0 := by linear_combination -hlin
  exact mul_ne_zero h2 ha hz2

private def tripleP : Fin 8 → K := ![0, 1, 1, 1, 0, 0, 0, 1]
private def tripleQ (t : K) : Fin 8 → K := ![1, t, t, t, 1, 1, 1, 0]

private theorem oddTriple_prod (t : K) :
    oddTriple t = ∏ j, (C (tripleP j) * X j + C (tripleQ t j)) := by
  simp [oddTriple, Fin.prod_univ_eight, tripleP, tripleQ, mul_assoc]

/-- Every parameter gives a multiaffine source. -/
theorem polyMA_oddTriple (t : K) : PolyMA (oddTriple t) := by
  rw [oddTriple_prod]
  exact polyMA_affine_prod _ _

private theorem shift_ne_zero (s : Fin 8) (t : K) :
    (X s + C t : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro hz
  have hn : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single s 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hc := congrArg (fun P : MvPolynomial (Fin 8) K ↦ P.coeff (Finsupp.single s 1)) hz
  simp [MvPolynomial.coeff_C, hn] at hc

private theorem oddTriple_ne_zero (t : K) : oddTriple t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (shift_ne_zero 1 t) (shift_ne_zero 2 t))
    (shift_ne_zero 3 t)) (X_ne_zero 7)

/-- Original generic agreement holds for every parameter over an infinite field. -/
theorem genericAgree_oddTriple [Infinite K] (t : K) : GenericAgree (evalP (oddTriple t)) := by
  let A : MvPolynomial (Fin 8) K := (X 1 + C t) * (X 2 + C t) * (X 3 + C t)
  have hd (v : Fin 8) : A.degreeOf v ≤ (if (1 : Fin 8) = v then 1 else 0) +
      (if (2 : Fin 8) = v then 1 else 0) + (if (3 : Fin 8) = v then 1 else 0) := by
    refine (degreeOf_mul_le v _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (degreeOf_mul_le v _ _).trans (Nat.add_le_add ?_ ?_)
      · simpa using degreeOf_affine v 1 1 t
      · simpa using degreeOf_affine v 2 1 t
    · simpa using degreeOf_affine v 3 1 t
  have hA : PolyMA A := fun v ↦ by
    have h := hd v
    fin_cases v <;> norm_num at h ⊢ <;> omega
  have h7 : (7 : Fin 8) ∉ A.vars := by
    simp only [mem_vars_iff_degreeOf_ne_zero, not_not]
    exact Nat.eq_zero_of_le_zero (by simpa using hd 7)
  apply (genericAgree_mul_X_seven_iff h7 hA).mpr
  simp only [baseFace, A, map_mul, map_add, aeval_X, aeval_C, algebraMap_eq]
  exact mul_ne_zero (mul_ne_zero (shift_ne_zero 1 t) (shift_ne_zero 2 t)) (shift_ne_zero 3 t)

/-- An explicit odd-parity matrix collapses all three shifted factors to constants.
The even matrix is identity, and the resulting pullback is `t^3 * X 7`. -/
theorem cubePull_oddTriple_parity {t : K} (ht : t ≠ 0) :
    cubePull (oddTriple t) (parMu (1, 0, 0, 1) (1, 0, -t⁻¹, 1)) = C (t ^ 3) * X 7 := by
  rw [oddTriple_prod, cubePull_prod_affine]
  let μ : Fin 8 → K × K × K × K := parMu (1, 0, 0, 1) (1, 0, -t⁻¹, 1)
  let a := fun j ↦ tripleP j * (μ j).1 + tripleQ t j * (μ j).2.2.1
  let b := fun j ↦ tripleP j * (μ j).2.1 + tripleQ t j * (μ j).2.2.2
  have ha : a = ![0, 0, 0, 0, 0, 0, 0, 1] := by
    funext j
    fin_cases j <;> simp [a, μ, tripleP, tripleQ, parMu, ht]
  have hb : b = ![1, t, t, t, 1, 1, 1, 0] := by
    funext j
    fin_cases j <;> simp [b, μ, tripleP, tripleQ, parMu]
  change (∏ j, (C (a j) * X j + C (b j))) = _
  rw [ha, hb]
  simp [Fin.prod_univ_eight, map_pow]
  ring

/-- The larger parity orbit contains the bare homogeneous vertex for every nonzero shift. -/
theorem parOrbit_oddTriple_X_seven {t : K} (ht : t ≠ 0) :
    ParOrbit (oddTriple t) (X 7) := by
  refine ⟨(t ^ 3)⁻¹, inv_ne_zero (pow_ne_zero 3 ht), false,
    (1, 0, 0, 1), (1, 0, -t⁻¹, 1), by simp [gdet], by simp [gdet], ?_⟩
  rw [Bool.cond_false, cubePull_oddTriple_parity ht, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (pow_ne_zero 3 ht), C_1, one_mul]

private theorem rename_oddTriple (t : K) :
    rename (Symmetry.gen 2) (oddTriple t) = oddTriple t := by
  simp only [oddTriple, map_mul, map_add, rename_X, rename_C]
  change (X 3 + C t) * (X 2 + C t) * (X 1 + C t) * X 7 = _
  ring

private def commonA (t : K) (g : K × K × K × K) (j : Fin 8) : K :=
  tripleP j * g.1 + tripleQ t j * g.2.2.1

private def commonB (t : K) (g : K × K × K × K) (j : Fin 8) : K :=
  tripleP j * g.2.1 + tripleQ t j * g.2.2.2

private theorem common_prod (t : K) (g : K × K × K × K) :
    cubePull (oddTriple t) (fun _ ↦ g) =
      ∏ j, (C (commonA t g j) * X j + C (commonB t g j)) := by
  rw [oddTriple_prod, cubePull_prod_affine]
  rfl

private theorem common_factors_not_pure {t : K} (ht : t ≠ 0)
    (g : K × K × K × K) (hg : gdet g ≠ 0)
    (hp : ∀ j, commonA t g j = 0 ∨ commonB t g j = 0) : False := by
  have hN := hp 7
  have hD := hp 0
  have hT := hp 1
  simp [commonA, commonB, tripleP, tripleQ] at hN hD hT
  obtain ⟨α, β, γ, δ⟩ := g
  rcases hN with hα | hβ <;> rcases hD with hγ | hδ <;> rcases hT with h1 | h2 <;>
    simp_all [gdet, mul_eq_zero]

private theorem ne_zero_of_comOrbit {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP0 : P ≠ 0) (h : ComOrbit P R) : R ≠ 0 := by
  intro hz
  obtain ⟨κ, _, e, g, _, he⟩ := comOrbit_symm hP h
  exact hP0 (by simpa [hz, cubePull] using he)

private theorem common_representation {t : K} {R : MvPolynomial (Fin 8) K}
    (h : ComOrbit (oddTriple t) R) :
    ∃ κ : K, κ ≠ 0 ∧ ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      R = C κ * ∏ j, (C (commonA t g j) * X j + C (commonB t g j)) := by
  obtain ⟨κ, hκ, e, g, hg, he⟩ := h
  refine ⟨κ, hκ, g, hg, ?_⟩
  cases e <;> simpa only [Bool.cond_false, Bool.cond_true, rename_oddTriple, common_prod] using he

/-- With two nonzero, no member of the common orbit of a nonzero-shift source is
sign-homogeneous. The common matrix sees the three distinct roots zero, minus the shift,
and infinity, so its three relevant affine factors cannot all be pure. -/
theorem not_signHom_of_comOrbit_oddTriple [Infinite K] (h2 : (2 : K) ≠ 0)
    {t : K} (ht : t ≠ 0) {R : MvPolynomial (Fin 8) K} (h : ComOrbit (oddTriple t) R) :
    ¬ SignHom (evalP R) := by
  intro hs
  have hR := ne_zero_of_comOrbit (polyMA_oddTriple t) (oddTriple_ne_zero t) h
  obtain ⟨κ, hκ, g, hg, he⟩ := common_representation h
  have hF : (∏ j, (C (commonA t g j) * X j + C (commonB t g j)) :
      MvPolynomial (Fin 8) K) ≠ 0 := by
    intro hz
    exact hR (by rw [he, hz, mul_zero])
  have hsF : SignHom (evalP (∏ j, (C (commonA t g j) * X j + C (commonB t g j)))) := by
    obtain ⟨ε, hε⟩ := hs
    refine ⟨ε, fun f ↦ ?_⟩
    have hh := hε f
    simp only [he, evalP, map_mul, eval_C] at hh
    apply mul_left_cancel₀ hκ
    simpa only [evalP, mul_left_comm] using hh
  exact common_factors_not_pure ht g hg (affine_pure_of_signHom h2 _ _ hF hsF)

/-- Even over an arbitrary field, the common orbit has no homogeneous target at a
nonzero shift. Target nonvanishing is a consequence of the invertible common orbit. -/
theorem not_comOrbit_oddTriple_homogeneous {t : K} (ht : t ≠ 0)
    {R : MvPolynomial (Fin 8) K} {m : ℕ} (hh : R.IsHomogeneous m) :
    ¬ ComOrbit (oddTriple t) R := by
  intro h
  have hR := ne_zero_of_comOrbit (polyMA_oddTriple t) (oddTriple_ne_zero t) h
  obtain ⟨κ, hκ, g, hg, he⟩ := common_representation h
  have hF : (∏ j, (C (commonA t g j) * X j + C (commonB t g j)) :
      MvPolynomial (Fin 8) K) ≠ 0 := by
    intro hz
    exact hR (by rw [he, hz, mul_zero])
  have hhF : (∏ j, (C (commonA t g j) * X j + C (commonB t g j)) :
      MvPolynomial (Fin 8) K).IsHomogeneous m := by
    intro d hd
    apply hh
    rw [he, coeff_C_mul]
    exact mul_ne_zero hκ hd
  obtain ⟨c, S, hc, hS⟩ := eq_scalar_mono_of_homogeneous_affine_prod _ _ hF hhF
  have hn : C c⁻¹ * ∏ j, (C (commonA t g j) * X j + C (commonB t g j)) = mono S := by
    rw [hS, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  apply common_factors_not_pure ht g hg
  intro j
  have hj := affine_prod_eq_mono hn j
  by_cases hmem : j ∈ S
  · exact Or.inr (hj.1 hmem).1
  · exact Or.inl (hj.2 hmem).1

/-- In characteristic two, the checkerboard generator is the identity. Thus every
original declared equivalence from a multiaffine polynomial lies in its common orbit.
This statement does not use a false no-sign-homogeneity premise in characteristic two. -/
theorem comOrbit_of_u0DeclEquiv_of_two_eq_zero [Infinite K] (h2 : (2 : K) = 0)
    {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : U0DeclEquiv (evalP P) (evalP R)) : ComOrbit P R := by
  have hm : (-1 : K) = 1 := by linear_combination -h2
  have hχ (j : Fin 8) : (checkerboard j : K) = 1 := by
    fin_cases j <;> simp [checkerboard, hm]
  have hcl : TwistClosed (fun S : MvPolynomial (Fin 8) K ↦ S = P) := by
    intro S Q Q' hS hSQ _ _ _ he
    subst S
    have heq : Q' = Q := MvPolynomial.funext fun f ↦ by
      have hf := congrFun he f
      simpa only [twist, hχ, one_mul, evalP] using hf
    exact ⟨P, rfl, heq ▸ hSQ⟩
  obtain ⟨S, rfl, hSR⟩ := comOrbitSet_of_u0DeclEquiv (fun S hS ↦ hS ▸ hP) hcl rfl h
  exact hSR

/-- The original declared class of the full-odd shifted control has no homogeneous
representative at any nonzero shift, over every infinite field, including characteristic two. -/
theorem not_u0DeclEquiv_oddTriple_homogeneous [Infinite K] {t : K} (ht : t ≠ 0)
    {R : MvPolynomial (Fin 8) K} {m : ℕ} (hh : R.IsHomogeneous m) :
    ¬ U0DeclEquiv (evalP (oddTriple t)) (evalP R) := by
  intro h
  apply not_comOrbit_oddTriple_homogeneous ht hh
  by_cases h2 : (2 : K) = 0
  · exact comOrbit_of_u0DeclEquiv_of_two_eq_zero h2 (polyMA_oddTriple t) h
  · exact comOrbit_of_u0DeclEquiv (polyMA_oddTriple t)
      (fun Q hQ ↦ not_signHom_of_comOrbit_oddTriple h2 ht hQ)
      (polyMA_of_u0DeclEquiv (polyMA_oddTriple t) h) h

/-- The zero shift is the precise homogeneous boundary; its source is the homogeneous
degree-four vertex monomial. All nonzero shifts stay outside every homogeneous declared orbit. -/
theorem homogeneous_representative_oddTriple_iff [Infinite K] (t : K) :
    (∃ (R : MvPolynomial (Fin 8) K) (m : ℕ), R.IsHomogeneous m ∧
      U0DeclEquiv (evalP (oddTriple t)) (evalP R)) ↔ t = 0 := by
  constructor
  · rintro ⟨R, m, hh, h⟩
    by_contra ht
    exact not_u0DeclEquiv_oddTriple_homogeneous ht hh h
  · rintro rfl
    refine ⟨oddTriple 0, 4, ?_, Relation.EqvGen.refl _⟩
    simpa only [oddTriple, C_0, add_zero] using
      (((isHomogeneous_X K (1 : Fin 8)).mul (isHomogeneous_X K 2)).mul
        (isHomogeneous_X K 3)).mul (isHomogeneous_X K 7)

/-- Explicit strictness between the larger parity orbit and the original declared relation. -/
theorem parOrbit_not_declared_oddTriple_X_seven [Infinite K] {t : K} (ht : t ≠ 0) :
    ParOrbit (oddTriple t) (X 7) ∧
      ¬ U0DeclEquiv (evalP (oddTriple t)) (evalP (X 7)) :=
  ⟨parOrbit_oddTriple_X_seven ht,
    not_u0DeclEquiv_oddTriple_homogeneous ht (isHomogeneous_X K 7)⟩

/-- Both endpoints can satisfy original multiaffinity and generic agreement while being
parity-equivalent and not declared-equivalent. Thus the orbit discrepancy is not caused by
an invalid endpoint or an empty original regularity domain. -/
theorem exists_valid_parOrbit_not_declared [Infinite K] :
    ∃ P R : MvPolynomial (Fin 8) K,
      PolyMA P ∧ GenericAgree (evalP P) ∧ PolyMA R ∧ GenericAgree (evalP R) ∧
        ParOrbit P R ∧ ¬ U0DeclEquiv (evalP P) (evalP R) := by
  refine ⟨oddTriple 1, X 7, polyMA_oddTriple 1, genericAgree_oddTriple 1,
    (fun v ↦ by simp [degreeOf_X]; split_ifs <;> omega), ?_,
    parOrbit_not_declared_oddTriple_X_seven one_ne_zero⟩
  simpa [mono] using genericAgree_mono (K := K)
    (show VertexSupp {7} from by simp [VertexSupp])

end

end IntegrableSystems.CubeType.MixedOddParityStrict
