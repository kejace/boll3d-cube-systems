module

public import IntegrableSystems.Classification.CubeTypeHomRedDecl
public import IntegrableSystems.Classification.CubeTypeN2HomRedSplit
public import IntegrableSystems.Classification.CubeTypeDeclSound

/-!
# Homogeneous-target closure of vertex monomials

A declared-equivalent homogeneous target of a generically agreeing squarefree monomial
is a nonzero multiple of the same monomial or its declared reflection. Target multi-affinity
and generic agreement are consequences, rather than additional assumptions. This includes
the bare vertex `X 7` and does not assert the complete homogeneous declared quotient.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedMonomialClosure

open Function Finset MvPolynomial HomRedDecl

noncomputable section

variable {K : Type*} [Field K]

/-- Multi-affinity is invariant under the declared relation, including its reflexive case. -/
theorem multiAffine_iff_of_u0DeclEquiv {Q Q' : (Fin 8 → K) → K}
    (h : U0DeclEquiv Q Q') : MultiAffine Q ↔ MultiAffine Q' := by
  induction h with
  | rel x y hs => exact iff_of_true hs.1 hs.2.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Over an infinite field, declared equivalence transports polynomial multi-affinity. -/
theorem polyMA_of_u0DeclEquiv [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (h : U0DeclEquiv (evalP P) (evalP P')) : PolyMA P' := by
  obtain ⟨R, hR, he⟩ := exists_polyMA_evalP_of_multiAffine
    ((multiAffine_iff_of_u0DeclEquiv h).mp (multiAffine_evalP hP))
  have hEq : R = P' := MvPolynomial.funext fun f ↦ congrFun he f
  exact hEq ▸ hR

private theorem homogeneous_affine {σ : Type*} [DecidableEq σ] (s : σ) {a b : K} {m : ℕ}
    (hh : (C a * X s + C b : MvPolynomial σ K).IsHomogeneous m) : a = 0 ∨ b = 0 := by
  by_contra h
  obtain ⟨ha, hb⟩ := not_or.mp h
  have h0 : (C a * X s + C b : MvPolynomial σ K).coeff 0 ≠ 0 := by simpa using hb
  have hs : (0 : σ →₀ ℕ) ≠ Finsupp.single s 1 := by
    intro he
    exact (zero_ne_one : (0 : ℕ) ≠ 1) (by
      simpa using congrArg (fun f : σ →₀ ℕ ↦ f s) he)
  have h1 : (C a * X s + C b : MvPolynomial σ K).coeff (Finsupp.single s 1) ≠ 0 := by
    simpa [hs] using ha
  have hm0 := hh h0
  have hm1 := hh h1
  simp [Finsupp.weight_apply] at hm0 hm1
  omega

/-- A nonzero homogeneous product of affine factors in distinct variables is a scalar
squarefree monomial. This algebraic statement needs no generic-agreement assumption. -/
theorem eq_scalar_mono_of_homogeneous_affine_prod (a b : Fin 8 → K) {m : ℕ}
    (h0 : (∏ s, (C (a s) * X s + C (b s)) : MvPolynomial (Fin 8) K) ≠ 0)
    (hh : (∏ s, (C (a s) * X s + C (b s)) : MvPolynomial (Fin 8) K).IsHomogeneous m) :
    ∃ c : K, ∃ T : Finset (Fin 8), c ≠ 0 ∧
      (∏ s, (C (a s) * X s + C (b s)) : MvPolynomial (Fin 8) K) = C c * mono T := by
  classical
  have hab : ∀ s, a s = 0 ∨ b s = 0 := by
    intro s
    have hne := h0
    rw [← mul_prod_erase univ _ (mem_univ s)] at hne
    obtain ⟨hF, hG⟩ := mul_ne_zero_iff.mp hne
    have hhom := hh
    rw [← mul_prod_erase univ _ (mem_univ s)] at hhom
    obtain ⟨i, j, _, hi, _⟩ := isHomogeneous_of_mul hF hG hhom
    exact homogeneous_affine s hi
  let c : K := ∏ s, if a s = 0 then b s else a s
  let T : Finset (Fin 8) := univ.filter fun s ↦ a s ≠ 0
  have he : (∏ s, (C (a s) * X s + C (b s)) : MvPolynomial (Fin 8) K) = C c * mono T := by
    calc
      _ = ∏ s, C (if a s = 0 then b s else a s) * (if a s = 0 then 1 else X s) := by
        apply prod_congr rfl
        intro s _
        by_cases ha : a s = 0
        · simp [ha]
        · simp [ha, (hab s).resolve_left ha]
      _ = C c * mono T := by
        rw [prod_mul_distrib, ← map_prod]
        congr 1
        simp [mono, T, prod_filter]
  refine ⟨c, T, ?_, he⟩
  intro hc
  exact h0 (by rw [he, hc, C_0, zero_mul])

/-- A nonzero homogeneous scalar pullback of a squarefree monomial is again a scalar
squarefree monomial, for arbitrary slot matrices. -/
theorem eq_scalar_mono_of_homogeneous_pull {S : Finset (Fin 8)}
    (μ : Fin 8 → K × K × K × K) {κ : K} (hκ : κ ≠ 0) {m : ℕ}
    (h0 : C κ * cubePull (mono S) μ ≠ 0)
    (hh : (C κ * cubePull (mono S) μ).IsHomogeneous m) :
    ∃ c : K, ∃ T : Finset (Fin 8), c ≠ 0 ∧ C κ * cubePull (mono S) μ = C c * mono T := by
  classical
  let a := fun k ↦ if k ∈ S then (μ k).1 else (μ k).2.2.1
  let b := fun k ↦ if k ∈ S then (μ k).2.1 else (μ k).2.2.2
  have hp : cubePull (mono S) μ = ∏ k, (C (a k) * X k + C (b k)) := by
    rw [cubePull_mono, ← prod_mul_prod_compl S]
    congr 1
    · exact prod_congr rfl fun k hk ↦ by simp [a, b, hk]
    · exact prod_congr rfl fun k hk ↦ by simp [a, b, mem_compl.mp hk]
  have hn : (∏ k, (C (a k) * X k + C (b k)) : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro hz
    exact h0 (by rw [hp, hz, mul_zero])
  have hh' : (∏ k, (C (a k) * X k + C (b k)) : MvPolynomial (Fin 8) K).IsHomogeneous m := by
    intro d hd
    apply hh
    rw [hp, coeff_C_mul]
    exact mul_ne_zero hκ hd
  obtain ⟨c, T, hc, he⟩ := eq_scalar_mono_of_homogeneous_affine_prod a b hn hh'
  exact ⟨κ * c, T, mul_ne_zero hκ hc, by rw [hp, he, ← mul_assoc, ← C_mul]⟩

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {c : K} (hc : c ≠ 0) : U0DeclEquiv (evalP P) (evalP (C c * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)), Or.inl ⟨c, hc, ?_⟩⟩
  funext f
  simp [evalP]

private theorem genericAgree_mono_iff [Infinite K] (S : Finset (Fin 8)) :
    GenericAgree (evalP (mono S : MvPolynomial (Fin 8) K)) ↔ VertexSupp S := by
  have he : evalP (mono S : MvPolynomial (Fin 8) K) = Multiaffine.monomial S := by
    funext f
    simp [evalP, mono, Multiaffine.monomial]
  rw [he, genericAgree_monomial_iff]
  simp only [VertexSupp, disjoint_insert_right, disjoint_singleton_right]

/-- Every homogeneous target of a vertex monomial under the declared relation is a nonzero
multiple of the same support or its reflection. Neither target multi-affinity nor target
generic agreement is assumed. The source support contains `7` and avoids `4,5,6`. -/
theorem eq_mono_of_u0DeclEquiv [Infinite K] {S : Finset (Fin 8)} (hS : VertexSupp S)
    {P' : MvPolynomial (Fin 8) K} {m : ℕ} (hh : P'.IsHomogeneous m)
    (h : U0DeclEquiv (evalP (mono S)) (evalP P')) :
    ∃ c : K, ∃ T : Finset (Fin 8), c ≠ 0 ∧
      (T = S ∨ T = S.image (Symmetry.gen 2)) ∧ P' = C c * mono T := by
  have hG := (genericAgree_iff_of_u0DeclEquiv h).mp (genericAgree_mono hS)
  have hP' := polyMA_of_u0DeclEquiv (polyMA_mono S) h
  have hn := ne_zero_of_genericAgree_evalP hG
  obtain ⟨κ, hκ, e, A, B, _, _, he⟩ := parOrbit_of_u0DeclEquiv (polyMA_mono S) hP' h
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin 8),
      cond e (rename (Symmetry.gen 2) (mono S : MvPolynomial (Fin 8) K)) (mono S) = mono U := by
    cases e
    · exact ⟨S, rfl⟩
    · exact ⟨S.image (Symmetry.gen 2), rename_mono S⟩
  rw [hU] at he
  obtain ⟨c, T, hc, hT⟩ := eq_scalar_mono_of_homogeneous_pull (parMu A B) hκ
    (he ▸ hn) (he ▸ hh)
  have hEq : P' = C c * mono T := he.trans hT
  have hs := declared_scalar (polyMA_mono T) hc
  have hTg : GenericAgree (evalP (mono T : MvPolynomial (Fin 8) K)) :=
    (genericAgree_iff_of_u0DeclEquiv hs).mpr (hEq ▸ hG)
  have ht : U0DeclEquiv (evalP (mono S : MvPolynomial (Fin 8) K)) (evalP (mono T)) :=
    Relation.EqvGen.trans _ _ _ (hEq ▸ h) (Relation.EqvGen.symm _ _ hs)
  exact ⟨c, T, hc, (u0DeclEquiv_mono_iff hS ((genericAgree_mono_iff T).mp hTg)).mp ht, hEq⟩

/-- Exact declared classification of arbitrary homogeneous targets of a vertex monomial.
The allowed reflection is precisely `Symmetry.gen 2`; no larger cube-symmetry group is used. -/
theorem u0DeclEquiv_mono_homogeneous_iff [Infinite K] {S : Finset (Fin 8)} (hS : VertexSupp S)
    {P' : MvPolynomial (Fin 8) K} {m : ℕ} (hh : P'.IsHomogeneous m) :
    U0DeclEquiv (evalP (mono S)) (evalP P') ↔
      ∃ c : K, ∃ T : Finset (Fin 8), c ≠ 0 ∧
        (T = S ∨ T = S.image (Symmetry.gen 2)) ∧ P' = C c * mono T := by
  constructor
  · exact eq_mono_of_u0DeclEquiv hS hh
  · rintro ⟨c, T, hc, hT, rfl⟩
    have hs : U0DeclEquiv (evalP (mono S : MvPolynomial (Fin 8) K)) (evalP (mono T)) := by
      rcases hT with rfl | rfl
      · exact Relation.EqvGen.refl _
      · refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_mono S),
          multiAffine_evalP (polyMA_mono _), Or.inr (Or.inr (Or.inl ?_))⟩
        rw [evalP_rename_gen_two, rename_mono]
    exact Relation.EqvGen.trans _ _ _ hs (declared_scalar (polyMA_mono T) hc)

/-- The degree of a homogeneous target in a vertex-monomial declared class is fixed by
the source support. This is a consequence of closure, not a general degree invariant. -/
theorem degree_eq_card_of_u0DeclEquiv [Infinite K] {S : Finset (Fin 8)} (hS : VertexSupp S)
    {P' : MvPolynomial (Fin 8) K} {m : ℕ} (hh : P'.IsHomogeneous m)
    (h : U0DeclEquiv (evalP (mono S)) (evalP P')) : m = S.card := by
  obtain ⟨c, T, hc, hT, he⟩ := eq_mono_of_u0DeclEquiv hS hh h
  have hhom : (mono T : MvPolynomial (Fin 8) K).IsHomogeneous T.card := by
    simpa [mono] using IsHomogeneous.prod T (X : Fin 8 → MvPolynomial (Fin 8) K)
      (fun _ ↦ 1) (fun s _ ↦ isHomogeneous_X K s)
  have hn := ne_zero_of_genericAgree_evalP
    ((genericAgree_iff_of_u0DeclEquiv h).mp (genericAgree_mono hS))
  have hm : m = T.card := hh.inj_right (he ▸ hhom.C_mul c) hn
  rw [hm]
  rcases hT with rfl | rfl
  · rfl
  · exact card_image_of_injective _ (Symmetry.gen 2).injective

/-- The bare vertex has no other homogeneous declared target apart from nonzero scaling. -/
theorem u0DeclEquiv_X_seven_homogeneous_iff [Infinite K]
    {P' : MvPolynomial (Fin 8) K} {m : ℕ} (hh : P'.IsHomogeneous m) :
    U0DeclEquiv (evalP (X 7 : MvPolynomial (Fin 8) K)) (evalP P') ↔
      ∃ c : K, c ≠ 0 ∧ P' = C c * X 7 := by
  have hs : VertexSupp ({7} : Finset (Fin 8)) := by simp [VertexSupp]
  have hrho : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl
  constructor
  · intro h
    obtain ⟨c, T, hc, hT, he⟩ := eq_mono_of_u0DeclEquiv hs hh (by simpa [mono] using h)
    refine ⟨c, hc, ?_⟩
    rcases hT with rfl | rfl <;> simpa [mono, hrho] using he
  · rintro ⟨c, hc, rfl⟩
    exact declared_scalar (fun v ↦ by simp [degreeOf_X]; split_ifs <;> omega) hc

end

end IntegrableSystems.CubeType.HomRedMonomialClosure
