module

public import IntegrableSystems.Classification.CubeTypeMixedOddParityStrict

/-!
# Original declared classes of odd-supported polynomials stay in common orbits

An admitted checkerboard twist of a common pullback is itself another common pullback
when the source uses only odd slots. The four unused even denominators contribute a
cancelling sign. Characteristic two is treated by the literal checkerboard identity.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.OddSupportCommonOrbit

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The odd slots for the declared checkerboard convention. -/
def oddSlots : Finset (Fin 8) := {1, 2, 3, 7}

private theorem osc_cubePull_zero (μ : Fin 8 → K × K × K × K) :
    cubePull (0 : MvPolynomial (Fin 8) K) μ = 0 := by
  simp [cubePull]

/-- A nonzero multi-affine polynomial has a nonzero squarefree coefficient. -/
private theorem osc_exists_coeff_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : P ≠ 0) : ∃ T : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent T) ≠ 0 := by
  by_contra h
  push Not at h
  refine h0 ?_
  rw [← cubePull_id hP]
  simp [cubePull, h]

/-- A pullback by a common invertible datum of a nonzero multi-affine polynomial is nonzero. -/
private theorem osc_cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) : cubePull P (fun _ ↦ g) ≠ 0 := by
  intro h
  have e := cubePull_cubePull hP (fun _ ↦ g) (fun _ ↦ gadj g)
  have hs := cubePull_scalar_all hP (fun _ ↦ gdet g)
  simp only [gmul_gadj] at e
  rw [← e, h, osc_cubePull_zero] at hs
  simp only [prod_const, card_univ, Fintype.card_fin] at hs
  rcases mul_eq_zero.mp hs.symm with h1 | h1
  · exact pow_ne_zero 8 hg (C_eq_zero.mp h1)
  · exact h0 h1

/-- **Sign-homogeneous pullbacks with an absent slot** (infinite field with two nonzero): if
`κ · cubePull P g` is sign-homogeneous, `P ≠ 0` multi-affine with the slot `r` absent,
`gdet g ≠ 0` and `κ ≠ 0`, then `g = (a, b, c, d)` has `c = 0` or `d = 0`. Project-local. -/
theorem denominator_pure_of_signHom [Infinite K] (htwo : (2 : K) ≠ 0) {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP0 : P ≠ 0) {r : Fin 8}
    (hr : ∀ S : Finset (Fin 8), r ∈ S → P.coeff (Multiaffine.squarefreeExponent S) = 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull P (fun _ ↦ g)))) : g.2.2.1 = 0 ∨ g.2.2.2 = 0 := by
  by_contra hcd
  push Not at hcd
  obtain ⟨hc, hd⟩ := hcd
  have habs := fun T (hT : r ∉ T) ↦ coeff_cubePull_insert_of_absent P (fun _ ↦ g) hr hT
  obtain ⟨T, hT⟩ := osc_exists_coeff_ne_zero (polyMA_cubePull P _) (osc_cubePull_ne_zero hP hP0 hg)
  obtain ⟨T', hrT', h1, h2⟩ : ∃ T' : Finset (Fin 8), r ∉ T' ∧
      (cubePull P (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T') ≠ 0 ∧
      (cubePull P (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent (insert r T')) ≠ 0 := by
    by_cases hrT : r ∈ T
    · have hi : insert r (T.erase r) = T := Finset.insert_erase hrT
      have e := habs (T.erase r) (Finset.notMem_erase r T)
      rw [hi] at e
      refine ⟨T.erase r, Finset.notMem_erase r T, fun h0 ↦ ?_, by rwa [hi]⟩
      rw [h0, mul_zero] at e
      exact hT ((mul_eq_zero.mp e).resolve_left hd)
    · have e := habs T hrT
      refine ⟨T, hrT, hT, fun h0 ↦ ?_⟩
      rw [h0, mul_zero] at e
      exact hT ((mul_eq_zero.mp e.symm).resolve_left hc)
  obtain ⟨ε, hε⟩ := hs
  have hMA : PolyMA (C κ * cubePull P (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have t1 := coeff_signHom hMA hε T'
  have t2 := coeff_signHom hMA hε (insert r T')
  rw [coeff_C_mul] at t1 t2
  rw [Finset.card_insert_of_notMem hrT', pow_succ] at t2
  have e1 : (-1 : K) ^ T'.card = ε :=
    mul_right_cancel₀ (mul_ne_zero hκ h1) (by linear_combination t1)
  have e2 : (-1 : K) ^ T'.card * -1 = ε :=
    mul_right_cancel₀ (mul_ne_zero hκ h2) (by linear_combination t2)
  have h3 : (2 : K) * (-1) ^ T'.card = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact htwo h4
  · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h4


private theorem coefficient_eq_zero_of_not_subset {P : MvPolynomial (Fin 8) K}
    (hU : P.vars ⊆ oddSlots) {S : Finset (Fin 8)} (hS : ¬ S ⊆ oddSlots) :
    P.coeff (Multiaffine.squarefreeExponent S) = 0 := by
  by_contra h
  obtain ⟨k, hkS, hkU⟩ := not_subset.mp hS
  apply hkU
  apply hU
  refine (mem_vars_iff_mem_support k).mpr ⟨_, mem_support_iff.mpr h, ?_⟩
  rw [Multiaffine.squarefreeExponent_support]
  exact hkS

private theorem checker_odd {j : Fin 8} (hj : j ∈ oddSlots) : (checkerboard j : K) = -1 := by
  fin_cases j <;> simp_all [oddSlots, checkerboard]

private theorem complement_sign (S : Finset (Fin 8)) (hS : S ⊆ oddSlots) :
    ∏ j ∈ Sᶜ, -(checkerboard j : K) = 1 := by
  have hSprod : ∏ j ∈ S, -(checkerboard j : K) = 1 :=
    prod_eq_one fun j hj ↦ by rw [checker_odd (hS hj), neg_neg]
  have hall : ∏ j : Fin 8, -(checkerboard j : K) = 1 := by
    simp [Fin.prod_univ_eight, checkerboard]
  have h := prod_mul_prod_compl S (fun j ↦ -(checkerboard j : K))
  rwa [hSprod, one_mul, hall] at h

/-- For an odd-supported source and a pure common denominator, checkerboard twisting
is the common pullback obtained by negating the first matrix column. This algebraic
identity requires neither generic agreement nor a determinant hypothesis. -/
theorem twist_common_pull_oddSupport {P : MvPolynomial (Fin 8) K}
    (hU : P.vars ⊆ oddSlots) (a b c d : K) (hcd : c = 0 ∨ d = 0) :
    twist checkerboard (evalP (cubePull P (fun _ ↦ (a, b, c, d)))) =
      evalP (cubePull P (fun _ ↦ (-a, b, -c, d))) := by
  funext f
  simp only [twist, evalP, cubePull, map_sum, map_mul, eval_C, map_prod, map_add, eval_X]
  apply sum_congr rfl
  intro S _
  by_cases hS : S ⊆ oddSlots
  · have hN : (∏ j ∈ S, (a * (checkerboard j * f j) + b)) =
        ∏ j ∈ S, ((-a) * f j + b) := by
      apply prod_congr rfl
      intro j hj
      rw [checker_odd (hS hj)]
      ring
    have hD : (∏ j ∈ Sᶜ, (c * (checkerboard j * f j) + d)) =
        ∏ j ∈ Sᶜ, ((-c) * f j + d) := by
      rcases hcd with hc | hd
      · simp [hc]
      · simp only [hd, add_zero]
        calc
          _ = ∏ j ∈ Sᶜ, (-(checkerboard j) * ((-c) * f j)) := by
            apply prod_congr rfl
            intro j _
            ring
          _ = (∏ j ∈ Sᶜ, -(checkerboard j)) * ∏ j ∈ Sᶜ, ((-c) * f j) := prod_mul_distrib
          _ = _ := by rw [complement_sign S hS, one_mul]
    rw [hN, hD]
  · simp [coefficient_eq_zero_of_not_subset hU hS]

private theorem vars_rename_subset_odd {P : MvPolynomial (Fin 8) K}
    (hU : P.vars ⊆ oddSlots) : (rename (Symmetry.gen 2) P).vars ⊆ oddSlots := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_vars_rename _ _ hj
  have hρ : ∀ i ∈ oddSlots, Symmetry.gen 2 i ∈ oddSlots := by decide
  exact hρ i (hU hi)

private theorem twistClosed_singleton [Infinite K] (htwo : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0) (hU : P.vars ⊆ oddSlots) :
    TwistClosed (fun S : MvPolynomial (Fin 8) K ↦ S = P) := by
  intro S Q Q' hS hSQ _ hs _ htw
  subst S
  obtain ⟨κ, hκ, e, g, hg, he⟩ := hSQ
  let T := cond e (rename (Symmetry.gen 2) P) P
  have hT : PolyMA T := by
    cases e
    · exact hP
    · exact polyMA_rename_gen_two hP
  have hT0 : T ≠ 0 := by
    cases e
    · exact h0
    · intro hz
      apply h0
      apply rename_injective (Symmetry.gen 2) (Symmetry.gen 2).injective
      simpa [T] using hz
  have hTU : T.vars ⊆ oddSlots := by
    cases e
    · exact hU
    · exact vars_rename_subset_odd hU
  have habs (U : Finset (Fin 8)) (h0U : (0 : Fin 8) ∈ U) :
      T.coeff (Multiaffine.squarefreeExponent U) = 0 :=
    coefficient_eq_zero_of_not_subset hTU (fun hsub ↦ by
      have := hsub h0U
      simp [oddSlots] at this)
  have hsT : SignHom (evalP (C κ * cubePull T (fun _ ↦ g))) := he ▸ hs
  have hcd := denominator_pure_of_signHom htwo hT hT0 habs hg hκ hsT
  obtain ⟨a, b, c, d⟩ := g
  refine ⟨P, rfl, κ, hκ, e, (-a, b, -c, d), ?_, ?_⟩
  · have hd : gdet ((-a, b, -c, d) : K × K × K × K) = -gdet (a, b, c, d) := by
      simp [gdet]
      ring
    rw [hd]
    exact neg_ne_zero.mpr hg
  · apply MvPolynomial.funext
    intro f
    have hf := congrFun htw f
    have htwT := congrFun (twist_common_pull_oddSupport hTU a b c d hcd) f
    simp only [twist, he, evalP, map_mul, eval_C] at hf
    simpa only [twist, evalP, map_mul, eval_C] using
      hf.trans (congrArg (fun x : K ↦ κ * x) htwT)

/-- Every declared equivalence from an odd-supported multiaffine source stays in its
common projective orbit, over every infinite field. The zero source and characteristic two
are handled separately; no irreducibility, homogeneity, or generic agreement is assumed. -/
theorem comOrbit_of_u0DeclEquiv_oddSupport [Infinite K] {P R : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hU : P.vars ⊆ oddSlots) (h : U0DeclEquiv (evalP P) (evalP R)) :
    ComOrbit P R := by
  by_cases h0 : P = 0
  · subst P
    have hR := HomRedMonomialClosure.polyMA_of_u0DeclEquiv hP h
    obtain ⟨κ, _, e, E, O, _, _, he⟩ := parOrbit_of_u0DeclEquiv hP hR h
    have hcond : cond e (rename (Symmetry.gen 2) (0 : MvPolynomial (Fin 8) K)) 0 = 0 := by
      cases e <;> simp
    rw [hcond, osc_cubePull_zero, mul_zero] at he
    have hz : R = 0 := he
    subst R
    exact comOrbit_refl (P := (0 : MvPolynomial (Fin 8) K)) hP
  by_cases htwo : (2 : K) = 0
  · exact MixedOddParityStrict.comOrbit_of_u0DeclEquiv_of_two_eq_zero htwo hP h
  · obtain ⟨S, rfl, hSR⟩ := comOrbitSet_of_u0DeclEquiv (fun S hS ↦ hS ▸ hP)
      (twistClosed_singleton htwo hP h0 hU) rfl h
    exact hSR

end

end IntegrableSystems.CubeType.OddSupportCommonOrbit
