module

public import IntegrableSystems.Classification.CubeTypeMixedVertexObstruction

/-!
# A projective parameter modulus in a mixed-degree vertex family

The original declared equivalence on `(X 1 + s) * (X 3 + t) * X 7` is common
nonzero scaling of the two shifts, with their interchange under reflection.
Zero parameters are retained. This is an exact quotient among the displayed
family members, rather than an arbitrary-target orbit closure.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedVertexQuotient

open Function Finset MvPolynomial HomRedDecl MixedVertexObstruction

noncomputable section

variable {K : Type*} [Field K]

/-- Two independent shifts at reflected odd slots, with the vertex kernel. -/
def shiftPair (s t : K) : MvPolynomial (Fin 8) K :=
  (X 1 + C s) * (X 3 + C t) * X 7

/-- Common projective scaling of the two shifts, with their allowed interchange. -/
def ShiftPairRel (s t s' t' : K) : Prop :=
  ∃ r : K, r ≠ 0 ∧ ((s' = r * s ∧ t' = r * t) ∨ (s' = r * t ∧ t' = r * s))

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

private def pairP : Fin 8 → K := ![0, 1, 0, 1, 0, 0, 0, 1]

private def pairQ (s t : K) : Fin 8 → K := ![1, s, 1, t, 1, 1, 1, 0]

private theorem shiftPair_prod (s t : K) :
    shiftPair s t = ∏ k, (C (pairP k) * X k + C (pairQ s t k)) := by
  simp [Fin.prod_univ_eight, pairP, pairQ, shiftPair]

private theorem affine_prod_eq_shiftPair {κ s t : K} {a b : Fin 8 → K}
    (he : C κ * ∏ k, (C (a k) * X k + C (b k)) = shiftPair s t) :
    (a 2 = 0 ∧ b 2 ≠ 0) ∧ (b 7 = 0 ∧ a 7 ≠ 0) ∧
      (b 1 - a 1 * s = 0 ∧ a 1 ≠ 0) ∧ (b 3 - a 3 * t = 0 ∧ a 3 ≠ 0) := by
  let v : Fin 8 → K := ![0, s, 0, t, 0, 0, 0, 0]
  have hx : aeval (fun k ↦ X k - C (v k)) (shiftPair s t) =
      (mono {1, 3, 7} : MvPolynomial (Fin 8) K) := by
    simp [shiftPair, v, mono, mul_assoc]
  have hp := congrArg (aeval (fun k ↦ X k - C (v k))) he
  rw [hx] at hp
  have hf : aeval (fun k ↦ X k - C (v k))
      (C κ * ∏ k, (C (a k) * X k + C (b k))) =
      C κ * ∏ k, (C (a k) * X k + C (b k - a k * v k)) := by
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    apply congrArg (fun P : MvPolynomial (Fin 8) K ↦ C κ * P)
    apply prod_congr rfl
    intro k _
    simp only [map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, map_sub]
    ring
  rw [hf] at hp
  have h2 := (affine_prod_eq_mono hp 2).2 (by decide)
  have h7 := (affine_prod_eq_mono hp 7).1 (by decide)
  have h1 := (affine_prod_eq_mono hp 1).1 (by decide)
  have h3 := (affine_prod_eq_mono hp 3).1 (by decide)
  simp [v] at h2 h7 h1 h3
  exact ⟨h2, h7, h1, h3⟩

private theorem shiftPairRel_of_pull {s t s' t' κ : K}
    (E O : K × K × K × K)
    (he : shiftPair s' t' = C κ * cubePull (shiftPair s t) (parMu E O)) :
    ∃ r : K, r ≠ 0 ∧ s' = r * s ∧ t' = r * t := by
  rw [shiftPair_prod s t, cubePull_prod_affine] at he
  have H := affine_prod_eq_shiftPair he.symm
  simp [pairP, pairQ, parMu] at H
  obtain ⟨⟨hγ, hδ⟩, ⟨hβ, hα⟩, ⟨hs, _⟩, ⟨ht, _⟩⟩ := H
  refine ⟨O.2.2.2 / O.1, div_ne_zero hδ hα, ?_, ?_⟩
  · simp only [hγ, hβ, mul_zero, add_zero, zero_add] at hs
    field_simp
    linear_combination -hs
  · simp only [hγ, hβ, mul_zero, add_zero, zero_add] at ht
    field_simp
    linear_combination -ht

/-- Necessity already holds for the larger parity orbit, over any field. The unused odd
slot forces the denominator coefficient to vanish; the top factor forces the translation
coefficient to vanish. Reflection is exactly the interchange of the two shifts. -/
theorem shiftPairRel_of_parOrbit {s t s' t' : K}
    (h : ParOrbit (shiftPair s t) (shiftPair s' t')) : ShiftPairRel s t s' t' := by
  obtain ⟨κ, _, e, E, O, _, _, he⟩ := h
  cases e
  · simp only [Bool.cond_false] at he
    obtain ⟨r, hr, hs, ht⟩ := shiftPairRel_of_pull E O he
    exact ⟨r, hr, Or.inl ⟨hs, ht⟩⟩
  · have hr : rename (Symmetry.gen 2) (shiftPair s t) = shiftPair t s := by
      simp only [shiftPair, map_mul, map_add, rename_X, rename_C]
      change (X 3 + C s) * (X 1 + C t) * X 7 = (X 1 + C t) * (X 3 + C s) * X 7
      ring
    simp only [Bool.cond_true, hr] at he
    obtain ⟨r, hr, hs, ht⟩ := shiftPairRel_of_pull E O he
    exact ⟨r, hr, Or.inr ⟨hs, ht⟩⟩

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

/-- Every member is multiaffine, including the zero-shift boundaries. -/
theorem polyMA_shiftPair (s t : K) : PolyMA (shiftPair s t) := by
  rw [shiftPair_prod]
  exact polyMA_affine_prod _ _

private theorem shift_ne_zero (k : Fin 8) (s : K) :
    (X k + C s : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro hz
  have hn : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hc := congrArg (fun P : MvPolynomial (Fin 8) K ↦ P.coeff (Finsupp.single k 1)) hz
  simp [MvPolynomial.coeff_C, hn] at hc

/-- Original generic agreement holds for every pair of shifts over an infinite field. -/
theorem genericAgree_shiftPair [Infinite K] (s t : K) : GenericAgree (evalP (shiftPair s t)) := by
  let A : MvPolynomial (Fin 8) K := (X 1 + C s) * (X 3 + C t)
  have hd (v : Fin 8) : A.degreeOf v ≤ (if (1 : Fin 8) = v then 1 else 0) +
      (if (3 : Fin 8) = v then 1 else 0) := by
    refine (degreeOf_mul_le v _ _).trans (Nat.add_le_add ?_ ?_)
    · simpa using degreeOf_affine v 1 1 s
    · simpa using degreeOf_affine v 3 1 t
  have hA : PolyMA A := fun v ↦ by
    have h := hd v
    fin_cases v <;> norm_num at h ⊢ <;> omega
  have h7 : (7 : Fin 8) ∉ A.vars := by
    simp only [mem_vars_iff_degreeOf_ne_zero, not_not]
    exact Nat.eq_zero_of_le_zero (by simpa using hd 7)
  apply (genericAgree_mul_X_seven_iff h7 hA).mpr
  simp only [baseFace, A, map_mul, map_add, aeval_X, aeval_C, algebraMap_eq]
  exact mul_ne_zero (shift_ne_zero 1 s) (shift_ne_zero 3 t)

private theorem cubePull_scale (r s t : K) :
    cubePull (shiftPair (r * s) (r * t)) (fun _ ↦ (r, 0, 0, 1)) =
      C (r ^ 3) * shiftPair s t := by
  rw [shiftPair_prod, cubePull_prod_affine]
  simp [Fin.prod_univ_eight, pairP, pairQ, shiftPair, map_mul, map_pow]
  ring

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {c : K} (hc : c ≠ 0) : U0DeclEquiv (evalP P) (evalP (C c * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)), Or.inl ⟨c, hc, ?_⟩⟩
  funext f
  simp [evalP]

/-- Common nonzero scaling of both shifts is realized by an actual declared scaling
step and scalar normalization. Generic agreement supplies the regular packet; all nineteen
pole factors are the same nonzero constant. -/
theorem u0DeclEquiv_shiftPair_scale [Infinite K] {r : K} (hr : r ≠ 0) (s t : K) :
    U0DeclEquiv (evalP (shiftPair s t)) (evalP (shiftPair (r * s) (r * t))) := by
  obtain ⟨v, hv⟩ := exists_regular_of_genericAgree (genericAgree_shiftPair (r * s) (r * t))
  have hw : ∃ w, MobiusPoleWitness (evalP (shiftPair (r * s) (r * t))) r 0 w :=
    ⟨Initial.ofCube v, hv, fun x _ ↦ by simpa using hr⟩
  have hstep := u0DeclStep_cubePull_const (polyMA_shiftPair (r * s) (r * t))
    (g := (r, 0, 0, 1)) (by simpa [gdet] using hr) hw
  rw [cubePull_scale] at hstep
  exact Relation.EqvGen.trans _ _ _ (declared_scalar (polyMA_shiftPair s t) (pow_ne_zero 3 hr))
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))

/-- The allowed reflection interchanges the two shifts. -/
theorem u0DeclEquiv_shiftPair_swap (s t : K) :
    U0DeclEquiv (evalP (shiftPair s t)) (evalP (shiftPair t s)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_shiftPair s t),
    multiAffine_evalP (polyMA_shiftPair t s), Or.inr (Or.inr (Or.inl ?_))⟩
  rw [evalP_rename_gen_two]
  congr 1
  simp only [shiftPair, map_mul, map_add, rename_X, rename_C]
  change (X 1 + C t) * (X 3 + C s) * X 7 = (X 3 + C s) * (X 1 + C t) * X 7
  ring

/-- Exact original declared equivalence among the two-shift family members. The
projective scaling and reflection relation includes every zero-parameter boundary. -/
theorem u0DeclEquiv_shiftPair_iff [Infinite K] (s t s' t' : K) :
    U0DeclEquiv (evalP (shiftPair s t)) (evalP (shiftPair s' t')) ↔ ShiftPairRel s t s' t' := by
  constructor
  · intro h
    exact shiftPairRel_of_parOrbit
      (parOrbit_of_u0DeclEquiv (polyMA_shiftPair s t) (polyMA_shiftPair s' t') h)
  · rintro ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact u0DeclEquiv_shiftPair_scale hr s t
    · exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_shiftPair_swap s t)
        (u0DeclEquiv_shiftPair_scale hr t s)

/-- On the normalized chart `(1,u)`, the exact parameter relation is equality or
reciprocity. The product formulation retains the zero parameter without division. -/
theorem u0DeclEquiv_normalized_shiftPair_iff [Infinite K] (u v : K) :
    U0DeclEquiv (evalP (shiftPair 1 u)) (evalP (shiftPair 1 v)) ↔ v = u ∨ u * v = 1 := by
  rw [u0DeclEquiv_shiftPair_iff]
  constructor
  · rintro ⟨r, hr, ⟨h1, hv⟩ | ⟨h1, hv⟩⟩
    · simp only [mul_one] at h1
      exact Or.inl (by simpa [← h1] using hv)
    · simp only [mul_one] at hv
      exact Or.inr (by simpa [hv, mul_comm] using h1.symm)
  · rintro (rfl | h)
    · exact ⟨1, one_ne_zero, Or.inl ⟨by simp, by simp⟩⟩
    · have hv : v ≠ 0 := by intro hz; simp [hz] at h
      exact ⟨v, hv, Or.inr ⟨by simpa [mul_comm] using h.symm, by simp⟩⟩

private theorem no_homogeneous_of_first_ne_zero [Infinite K] {s t : K} (hs : s ≠ 0)
    {R : MvPolynomial (Fin 8) K} {m : ℕ} (hh : R.IsHomogeneous m) :
    ¬ U0DeclEquiv (evalP (shiftPair s t)) (evalP R) := by
  have hB : PolyMA (X 3 + C t : MvPolynomial (Fin 8) K) := fun v ↦ by
    simpa using (degreeOf_affine (K := K) v 3 1 t).trans (by split_ifs <;> omega)
  have hU (v : Fin 8) (hv : (3 : Fin 8) ≠ v) : v ∉ (X 3 + C t : MvPolynomial (Fin 8) K).vars := by
    simp only [mem_vars_iff_degreeOf_ne_zero, not_not]
    apply Nat.eq_zero_of_le_zero
    simpa [hv] using degreeOf_affine (K := K) v 3 1 t
  have he : shiftPair s t = mixedVertex (X 3 + C t) s := by
    simp only [shiftPair, mixedVertex]
    ring
  rw [he]
  exact not_u0DeclEquiv_mixedVertex_homogeneous hB (shift_ne_zero 3 t)
    (hU 1 (by decide)) (hU 2 (by decide)) (hU 7 (by decide)) hs hh

/-- The origin is the homogeneous degree-three control, with original generic agreement. -/
theorem zero_shiftPair_control [Infinite K] :
    (shiftPair (0 : K) 0).IsHomogeneous 3 ∧ GenericAgree (evalP (shiftPair (0 : K) 0)) := by
  refine ⟨?_, genericAgree_shiftPair 0 0⟩
  simpa only [shiftPair, C_0, add_zero] using
    ((isHomogeneous_X K (1 : Fin 8)).mul (isHomogeneous_X K 3)).mul (isHomogeneous_X K 7)

/-- In the two-shift family, an arbitrary homogeneous declared representative exists
exactly at the origin. This exclusion is stronger than equivalence only inside the family. -/
theorem homogeneous_representative_shiftPair_iff [Infinite K] (s t : K) :
    (∃ (R : MvPolynomial (Fin 8) K) (m : ℕ), R.IsHomogeneous m ∧
      U0DeclEquiv (evalP (shiftPair s t)) (evalP R)) ↔ s = 0 ∧ t = 0 := by
  constructor
  · rintro ⟨R, m, hh, h⟩
    have hs : s = 0 := by
      by_contra hs
      exact no_homogeneous_of_first_ne_zero hs hh h
    refine ⟨hs, ?_⟩
    by_contra ht
    exact no_homogeneous_of_first_ne_zero ht hh
      (Relation.EqvGen.trans _ _ _ (u0DeclEquiv_shiftPair_swap t s) h)
  · rintro ⟨rfl, rfl⟩
    exact ⟨shiftPair 0 0, 3, zero_shiftPair_control.1, Relation.EqvGen.refl _⟩

private theorem cubePull_base_scale (r t : K) :
    cubePull (mixedVertex 1 (r * t)) (fun _ ↦ (r, 0, 0, 1)) =
      C (r ^ 2) * mixedVertex 1 t := by
  have hp (u : K) : mixedVertex 1 u =
      ∏ k, (C (![0, 1, 0, 0, 0, 0, 0, 1] k) * X k + C (![1, u, 1, 1, 1, 1, 1, 0] k)) := by
    simp [mixedVertex, Fin.prod_univ_eight]
  rw [hp, cubePull_prod_affine]
  simp [Fin.prod_univ_eight, mixedVertex, map_mul, map_pow]
  ring

/-- The one-shift base family has an admissible scaling realizing every nonzero change
of its shift. The proof uses the original pole witness, not a converse for parity orbits. -/
theorem u0DeclEquiv_mixedVertex_one_scale [Infinite K] {r : K} (hr : r ≠ 0) (t : K) :
    U0DeclEquiv (evalP (mixedVertex 1 t : MvPolynomial (Fin 8) K))
      (evalP (mixedVertex 1 (r * t))) := by
  have hP (u : K) : PolyMA (mixedVertex 1 u) :=
    polyMA_mixedVertex (by simp [PolyMA]) (by simp) (by simp) u
  obtain ⟨v, hv⟩ := exists_regular_of_genericAgree (genericAgree_mixedVertex_one (r * t))
  have hw : ∃ w, MobiusPoleWitness (evalP (mixedVertex 1 (r * t))) r 0 w :=
    ⟨Initial.ofCube v, hv, fun x _ ↦ by simpa using hr⟩
  have hstep := u0DeclStep_cubePull_const (hP (r * t))
    (g := (r, 0, 0, 1)) (by simpa [gdet] using hr) hw
  rw [cubePull_base_scale] at hstep
  exact Relation.EqvGen.trans _ _ _ (declared_scalar (hP t) (pow_ne_zero 2 hr))
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))

/-- Exactly two declared classes occur inside the one-shift family: the zero shift and
all nonzero shifts. This statement concerns the displayed family, not arbitrary targets. -/
theorem u0DeclEquiv_mixedVertex_one_iff [Infinite K] (s t : K) :
    U0DeclEquiv (evalP (mixedVertex 1 s : MvPolynomial (Fin 8) K))
      (evalP (mixedVertex 1 t)) ↔ (s = 0 ↔ t = 0) := by
  constructor
  · intro h
    constructor
    · rintro rfl
      by_contra ht
      exact not_u0DeclEquiv_mixedVertex_one_homogeneous ht zero_parameter_control.1
        (Relation.EqvGen.symm _ _ h)
    · rintro rfl
      by_contra hs
      exact not_u0DeclEquiv_mixedVertex_one_homogeneous hs zero_parameter_control.1 h
  · intro h
    by_cases hs : s = 0
    · rw [hs, h.mp hs]
      exact Relation.EqvGen.refl _
    · have ht : t ≠ 0 := fun ht ↦ hs (h.mpr ht)
      have he : t / s * s = t := div_mul_cancel₀ t hs
      simpa only [he] using u0DeclEquiv_mixedVertex_one_scale (div_ne_zero ht hs) s

end

end IntegrableSystems.CubeType.MixedVertexQuotient
