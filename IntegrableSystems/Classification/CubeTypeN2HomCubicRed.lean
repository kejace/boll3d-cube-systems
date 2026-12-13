module

public import IntegrableSystems.Classification.CubeTypeN2ProdFaces

/-!
# Reducible homogeneous cubic forms: the two shapes

Blueprint chapter `Classification_CubeTypeN2HomCubicRed`.

* `isHomogeneous_of_mul_one_two`: the factors of degrees one and two of a homogeneous cubic are
  homogeneous (any field).
* `polyMA_left_of_mul`, `polyMA_right_of_mul`, `degreeOf_eq_zero_of_mul`: factors of a
  multi-affine product are multi-affine with disjoint variable sets.
* `exists_factor_of_not_irreducible_cubic` (any field): a reducible multi-affine homogeneous
  cubic with `deg₇ = 1` is `A * linPoly b` (`A` a nonzero quadratic free of `X₇`, `b₇ ≠ 0`) or
  `linPoly a * Q` (`a ≠ 0`, `a₇ = 0`, `Q` an irreducible multi-affine homogeneous quadratic).
* `HomCubRedNF`, `one_le_degreeOf_u0MiwaPoly`, `one_le_degreeOf_u0EdgeQuad`,
  `homCubRedNF_of_genericAgree` (`K` algebraically closed of characteristic `0`): a reducible
  multi-affine homogeneous cubic GA form has one of the two shapes; the Miwa and edge forms are
  excluded since they use every slot.
* `genericAgree_of_homCubRedNF_left` (`K` infinite): the first shape is GA;
  `not_irreducible_of_homCubRedNF` (any field); `not_genericAgree_C_mul_prod_X` (`K` infinite):
  the top rung `c ∏ X_s` is never GA.

Scope: the shape of reducible homogeneous cubic GA forms over `K̄` of characteristic `0`, and
sufficiency of the first shape. Sufficiency of the second shape is `CubeTypeN2ProdPair` (not
imported here); the combined iff is not stated. Not proved here: the irreducible cubics on the
full support (the `U₀` degree-three case), an explicit list of the contents `A` of shape (i),
any statement modulo the declared relation, N2/O2-completeness, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — reducible homogeneous cubics -/

section Factors

private theorem nhcr_hc_of_isHomogeneous {H : MvPolynomial (Fin 8) K} {n : ℕ}
    (hH : H.IsHomogeneous n) (k : ℕ) :
    homogeneousComponent k H = if k = n then H else 0 :=
  homogeneousComponent_of_mem hH

private theorem nhcr_hc_mul (k : ℕ) {F G : MvPolynomial (Fin 8) K} {i j : ℕ}
    (hF : F.IsHomogeneous i) (hG : G.IsHomogeneous j) :
    homogeneousComponent k (F * G) = if k = i + j then F * G else 0 :=
  nhcr_hc_of_isHomogeneous (hF.mul hG) k

/-- **Factors of a homogeneous cubic**: if `F` has total degree one, `G` total degree two and
`F * G` is homogeneous of degree three, then `F` and `G` are homogeneous. Project-local (Mathlib
has no "factors of homogeneous polynomials are homogeneous"). -/
theorem isHomogeneous_of_mul_one_two {F G : MvPolynomial (Fin 8) K} (hF : F.totalDegree = 1)
    (hG : G.totalDegree = 2) (h : (F * G).IsHomogeneous 3) :
    F.IsHomogeneous 1 ∧ G.IsHomogeneous 2 := by
  set F0 := homogeneousComponent 0 F
  set F1 := homogeneousComponent 1 F
  set G0 := homogeneousComponent 0 G
  set G1 := homogeneousComponent 1 G
  set G2 := homogeneousComponent 2 G
  have hF0 : F0.IsHomogeneous 0 := homogeneousComponent_isHomogeneous 0 F
  have hF1 : F1.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 F
  have hG0 : G0.IsHomogeneous 0 := homogeneousComponent_isHomogeneous 0 G
  have hG1 : G1.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 G
  have hG2 : G2.IsHomogeneous 2 := homogeneousComponent_isHomogeneous 2 G
  have eF : F = F0 + F1 := by
    conv_lhs => rw [← sum_homogeneousComponent F, hF]
    simp [Finset.sum_range_succ, F0, F1]
  have eG : G = G0 + G1 + G2 := by
    conv_lhs => rw [← sum_homogeneousComponent G, hG]
    simp [Finset.sum_range_succ, G0, G1, G2]
  have eFG : F * G = F0 * G0 + F0 * G1 + F0 * G2 + F1 * G0 + F1 * G1 + F1 * G2 := by
    rw [eF, eG]; ring
  have hc : ∀ k, k ≠ 3 → homogeneousComponent k (F * G) = 0 := fun k hk ↦ by
    rw [nhcr_hc_of_isHomogeneous h k]; simp [hk]
  have comp : ∀ k, homogeneousComponent k (F * G) =
      (if k = 0 then F0 * G0 else 0) + (if k = 1 then F0 * G1 else 0) +
      (if k = 2 then F0 * G2 else 0) + (if k = 1 then F1 * G0 else 0) +
      (if k = 2 then F1 * G1 else 0) + (if k = 3 then F1 * G2 else 0) := fun k ↦ by
    rw [eFG]
    simp only [map_add, nhcr_hc_mul k hF0 hG0, nhcr_hc_mul k hF0 hG1, nhcr_hc_mul k hF0 hG2,
      nhcr_hc_mul k hF1 hG0, nhcr_hc_mul k hF1 hG1, nhcr_hc_mul k hF1 hG2]
  have c0 : F0 * G0 = 0 := by simpa using (comp 0).symm.trans (hc 0 (by norm_num))
  have c1 : F0 * G1 + F1 * G0 = 0 := by simpa using (comp 1).symm.trans (hc 1 (by norm_num))
  have c2 : F0 * G2 + F1 * G1 = 0 := by simpa using (comp 2).symm.trans (hc 2 (by norm_num))
  have hF1ne : F1 ≠ 0 := by
    intro h1
    have : F.totalDegree ≤ 0 := by rw [eF, h1, add_zero]; exact hF0.totalDegree_le
    omega
  have hG2ne : G2 ≠ 0 := by
    intro h2
    have : G.totalDegree ≤ 1 := by
      rw [eG, h2, add_zero]
      refine (totalDegree_add _ _).trans (max_le ?_ hG1.totalDegree_le)
      exact hG0.totalDegree_le.trans (Nat.zero_le _)
    omega
  have hF0z : F0 = 0 := by
    by_contra hne
    have g0 : G0 = 0 := (mul_eq_zero.mp c0).resolve_left hne
    rw [g0, mul_zero, add_zero] at c1
    have g1 : G1 = 0 := (mul_eq_zero.mp c1).resolve_left hne
    rw [g1, mul_zero, add_zero] at c2
    exact hG2ne ((mul_eq_zero.mp c2).resolve_left hne)
  rw [hF0z, zero_mul, zero_add] at c1 c2
  have g0 : G0 = 0 := (mul_eq_zero.mp c1).resolve_left hF1ne
  have g1 : G1 = 0 := (mul_eq_zero.mp c2).resolve_left hF1ne
  refine ⟨?_, ?_⟩
  · rw [eF, hF0z, zero_add]; exact hF1
  · rw [eG, g0, g1, zero_add, zero_add]; exact hG2

/-- **Left factor of a multi-affine product** is multi-affine. Project-local. -/
theorem polyMA_left_of_mul {F G : MvPolynomial (Fin 8) K} (hF : F ≠ 0) (hG : G ≠ 0)
    (h : PolyMA (F * G)) : PolyMA F := fun v ↦ by
  have := h v
  rw [degreeOf_mul_eq hF hG] at this
  omega

/-- **Right factor of a multi-affine product** is multi-affine. Project-local. -/
theorem polyMA_right_of_mul {F G : MvPolynomial (Fin 8) K} (hF : F ≠ 0) (hG : G ≠ 0)
    (h : PolyMA (F * G)) : PolyMA G := fun v ↦ by
  have := h v
  rw [degreeOf_mul_eq hF hG] at this
  omega

/-- **Disjoint slots in a multi-affine product**: a slot used by `G` is not used by `F`.
Project-local. -/
theorem degreeOf_eq_zero_of_mul {F G : MvPolynomial (Fin 8) K} (hF : F ≠ 0) (hG : G ≠ 0)
    (h : PolyMA (F * G)) {s : Fin 8} (hs : 1 ≤ G.degreeOf s) : F.degreeOf s = 0 := by
  have := h s
  rw [degreeOf_mul_eq hF hG] at this
  omega

end Factors

/-! ## Splitting a reducible cubic -/

section Split

private theorem nhcr_degreeOf_linPoly_pos {a : Fin 8 → K} {s : Fin 8} (hs : a s ≠ 0) :
    1 ≤ (linPoly a).degreeOf s := by
  have hm : Finsupp.single s 1 ∈ (linPoly a).support := by
    rw [mem_support_iff, coeff_linPoly]; exact hs
  simpa using monomial_le_degreeOf s hm

private theorem nhcr_coeff_linPoly_of_ne {a : Fin 8 → K} {m : Fin 8 →₀ ℕ}
    (hm : ∀ s, m ≠ Finsupp.single s 1) : (linPoly a).coeff m = 0 := by
  simp only [linPoly, coeff_sum, coeff_C_mul, coeff_X]
  exact Finset.sum_eq_zero fun s _ ↦ by
    have : ¬ Finsupp.single s 1 = m := fun h ↦ hm s h.symm
    simp [this]

private theorem nhcr_degreeOf_linPoly_eq_zero {a : Fin 8 → K} {s : Fin 8} (hs : a s = 0) :
    (linPoly a).degreeOf s = 0 := by
  refine Nat.le_zero.mp (degreeOf_le_iff.mpr fun m hm ↦ ?_)
  rw [mem_support_iff] at hm
  by_cases h1 : ∃ t, m = Finsupp.single t 1
  · obtain ⟨t, rfl⟩ := h1
    rw [coeff_linPoly] at hm
    by_cases hts : t = s
    · subst hts; exact absurd hs hm
    · rw [Finsupp.single_eq_of_ne (Ne.symm hts)]
  · push Not at h1
    exact absurd (nhcr_coeff_linPoly_of_ne h1) hm

private theorem nhcr_eq_zero_of_degreeOf_linPoly {a : Fin 8 → K} {s : Fin 8}
    (hs : (linPoly a).degreeOf s = 0) : a s = 0 := by
  by_contra h
  have := nhcr_degreeOf_linPoly_pos h
  omega

private theorem nhcr_isHomogeneous_linPoly (a : Fin 8 → K) : (linPoly a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X (a s) s

private theorem nhcr_linPoly_ne_zero {a : Fin 8 → K} (ha : a ≠ 0) : linPoly a ≠ 0 := by
  intro h
  apply ha
  funext s
  rw [← coeff_linPoly a s, h]
  simp

private theorem nhcr_not_isUnit_of_totalDegree_ne_zero {F : MvPolynomial (Fin 8) K}
    (h : F.totalDegree ≠ 0) : ¬ IsUnit F := by
  intro hu
  obtain ⟨r, -, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  exact h (totalDegree_C r)

private theorem nhcr_totalDegree_ne_zero {H : MvPolynomial (Fin 8) K} (hH0 : H ≠ 0)
    (hHu : ¬ IsUnit H) : H.totalDegree ≠ 0 := by
  intro hd
  apply hHu
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  rw [hd]
  refine (Ne.isUnit fun hc ↦ hH0 ?_).map C
  rw [hd, hc, C_0]

private theorem nhcr_notMem_vars {P : MvPolynomial (Fin 8) K} {s : Fin 8}
    (h : P.degreeOf s = 0) : s ∉ P.vars := fun hs ↦
  (mem_vars_iff_degreeOf_ne_zero.mp hs) h

/-- **Splitting a reducible cubic**: a multi-affine, homogeneous cubic, non-irreducible `P` with
`deg₇ P = 1` is either `A * linPoly b` with a nonzero quadratic content `A` free of `X₇` and
`b₇ ≠ 0`, or `linPoly a * Q` with `a ≠ 0`, `a₇ = 0` and `Q` an irreducible multi-affine
homogeneous quadratic with `deg₇ Q = 1` (any field). Project-local. -/
theorem exists_factor_of_not_irreducible_cubic {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hh : P.IsHomogeneous 3) (hP0 : P ≠ 0) (h7 : P.degreeOf 7 = 1) (hred : ¬ Irreducible P) :
    (∃ (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K), b 7 ≠ 0 ∧ A.IsHomogeneous 2 ∧ A ≠ 0 ∧
        (7 : Fin 8) ∉ A.vars ∧ P = A * linPoly b) ∨
      (∃ (a : Fin 8 → K) (Q : MvPolynomial (Fin 8) K), a ≠ 0 ∧ a 7 = 0 ∧ Irreducible Q ∧
        PolyMA Q ∧ Q.IsHomogeneous 2 ∧ Q.degreeOf 7 = 1 ∧ P = linPoly a * Q) := by
  have hdeg : P.totalDegree = 3 := hh.totalDegree hP0
  have hPu : ¬ IsUnit P := nhcr_not_isUnit_of_totalDegree_ne_zero (F := P) (by omega)
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨F₀, G₀, hFG₀, hFu₀, hGu₀⟩ := hred hPu
  have hF₀0 : F₀ ≠ 0 := by rintro rfl; exact hP0 (by rw [hFG₀, zero_mul])
  have hG₀0 : G₀ ≠ 0 := by rintro rfl; exact hP0 (by rw [hFG₀, mul_zero])
  have hsum₀ := totalDegree_mul_of_isDomain hF₀0 hG₀0
  have hF₀' := nhcr_totalDegree_ne_zero hF₀0 hFu₀
  have hG₀' := nhcr_totalDegree_ne_zero hG₀0 hGu₀
  -- normalise to `totalDegree F = 1`, `totalDegree G = 2`
  obtain ⟨F, G, rfl, hF0, hG0, hF1, hG2⟩ : ∃ F G : MvPolynomial (Fin 8) K, P = F * G ∧
      F ≠ 0 ∧ G ≠ 0 ∧ F.totalDegree = 1 ∧ G.totalDegree = 2 := by
    rw [← hFG₀] at hsum₀
    rcases Nat.lt_or_ge F₀.totalDegree 2 with hlt | hge
    · exact ⟨F₀, G₀, hFG₀, hF₀0, hG₀0, by omega, by omega⟩
    · exact ⟨G₀, F₀, by rw [hFG₀, mul_comm], hG₀0, hF₀0, by omega, by omega⟩
  obtain ⟨hFh, hGh⟩ := isHomogeneous_of_mul_one_two hF1 hG2 hh
  set f : Fin 8 → K := fun s ↦ F.coeff (Finsupp.single s 1)
  have eF : F = linPoly f := eq_linPoly_of_isHomogeneous_one hFh
  have hGMA : PolyMA G := polyMA_right_of_mul hF0 hG0 hP
  have h7s : F.degreeOf 7 + G.degreeOf 7 = 1 := by rw [← degreeOf_mul_eq hF0 hG0]; exact h7
  have hf0 : f ≠ 0 := by
    rintro hf
    apply hF0
    rw [eF, hf]
    simp [linPoly]
  rcases Nat.eq_zero_or_pos (F.degreeOf 7) with hF7 | hF7
  · have hf7 : f 7 = 0 := nhcr_eq_zero_of_degreeOf_linPoly (by rw [← eF]; exact hF7)
    have hG7 : G.degreeOf 7 = 1 := by omega
    by_cases hGi : Irreducible G
    · exact Or.inr ⟨f, G, hf0, hf7, hGi, hGMA, hGh, hG7, by rw [← eF]⟩
    · obtain ⟨c, d, hc7, hd7, -, hcd⟩ :=
        exists_linPoly_mul_of_not_irreducible hGMA hGh hG0 hG7 hGi
      have hc0 : linPoly c ≠ 0 := by rintro hc; exact hG0 (by rw [hcd, hc, zero_mul])
      have hd0 : linPoly d ≠ 0 := by rintro hd; exact hG0 (by rw [hcd, hd, mul_zero])
      refine Or.inl ⟨F * linPoly c, d, hd7, hFh.mul (nhcr_isHomogeneous_linPoly c),
        mul_ne_zero hF0 hc0, nhcr_notMem_vars ?_, by rw [hcd, mul_assoc]⟩
      rw [degreeOf_mul_eq hF0 hc0, hF7, zero_add]
      exact nhcr_degreeOf_linPoly_eq_zero hc7
  · have hf7 : f 7 ≠ 0 := by
      intro h0
      have := nhcr_degreeOf_linPoly_eq_zero h0
      rw [← eF] at this
      omega
    have hG7 : G.degreeOf 7 = 0 := by omega
    exact Or.inl ⟨G, f, hf7, hGh, hG0, nhcr_notMem_vars hG7, by rw [mul_comm, ← eF]⟩

end Split

/-! ## The shape theorem -/

section Shape

/-- **The two reducible shapes**: (i) a nonzero quadratic content `A` free of `X₇` times a
rank-one linear factor `linPoly b` with the four upper face polynomials nonzero; or (ii) a
linear factor `linPoly a` vanishing on the support of a nonzero multiple of a face pairing,
times that multiple. Syntactic; project-local. -/
def HomCubRedNF (P : MvPolynomial (Fin 8) K) : Prop :=
  (∃ (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K), A.IsHomogeneous 2 ∧ (7 : Fin 8) ∉ A.vars ∧
      A ≠ 0 ∧ b 7 ≠ 0 ∧ RankOne b ∧ (∀ u, prodUpper A b u ≠ 0) ∧ P = A * linPoly b) ∨
    (∃ (a : Fin 8 → K) (κ l : K) (i : Fin 9), κ ≠ 0 ∧ l ≠ 0 ∧ a ≠ 0 ∧
      (∀ s ∈ (homFace l i).vars, a s = 0) ∧ P = linPoly a * (C κ * homFace l i))

/-- **The homogeneous Miwa form uses every slot** (`a, b ≠ 0`). Project-local. -/
theorem one_le_degreeOf_u0MiwaPoly {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (s : Fin 8) :
    1 ≤ (u0MiwaPoly a b).degreeOf s := by
  classical
  have hs : s ∈ (u0MiwaPoly a b).vars := by
    by_contra h
    have key := fun (y : Fin 8 → K) ↦ eval_update_of_notMem_vars h y 1
    have e0 := key ![0, 0, 0, 0, 0, 0, 0, 1]
    have e1 := key ![0, 0, 0, 0, 0, 0, 1, 0]
    have e2 := key ![0, 0, 0, 0, 0, 1, 0, 0]
    have e3 := key ![0, 0, 0, 0, 1, 0, 0, 0]
    have e4 := key ![0, 0, 0, 1, 0, 0, 0, 0]
    have e5 := key ![0, 0, 1, 0, 0, 0, 0, 0]
    have e6 := key ![0, 1, 0, 0, 0, 0, 0, 0]
    have e7 := key ![1, 0, 0, 0, 0, 0, 0, 0]
    simp only [u0MiwaPoly, map_sub, map_mul, map_add, eval_C, eval_X] at e0 e1 e2 e3 e4 e5 e6 e7
    fin_cases s <;> simp [ha, hb] at e0 e1 e2 e3 e4 e5 e6 e7
  exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hs)

/-- **The homogeneous edge form uses every slot** (`a, b ≠ 0`). Project-local. -/
theorem one_le_degreeOf_u0EdgeQuad {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (s : Fin 8) :
    1 ≤ (u0EdgeQuad a b 0).degreeOf s := by
  have hs : s ∈ (u0EdgeQuad a b 0).vars := by
    rw [vars_u0EdgeQuad 0 ha hb]; exact Finset.mem_univ s
  exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hs)

/-- **Shape of reducible homogeneous cubic GA forms** (`K` algebraically closed of
characteristic `0`; `P` multi-affine, homogeneous of degree `3`, not irreducible): generic
agreement implies `HomCubRedNF P`. Not the full-support irreducible case, not modulo the
declared relation, not N2/O2, not BHCC. -/
theorem homCubRedNF_of_genericAgree [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 3) (hred : ¬ Irreducible P)
    (h : GenericAgree (evalP P)) : HomCubRedNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hP0 := ne_zero_of_genericAgree_evalP h
  have h7 := degreeOf_seven_of_genericAgree hP h
  rcases exists_factor_of_not_irreducible_cubic hP hh hP0 h7 hred with
    ⟨A, b, hb7, hAh, hA0, hA7, rfl⟩ | ⟨a, Q, ha0, ha7, hQi, hQMA, hQh, hQ7, rfl⟩
  · obtain ⟨-, hb, -, hu⟩ := (genericAgree_mul_linPoly_iff hA7 b hP).mp h
    exact Or.inl ⟨A, b, hAh, hA7, hA0, hb7, hb, hu, rfl⟩
  · have hL0 := nhcr_linPoly_ne_zero ha0
    have hQ0 : Q ≠ 0 := hQi.ne_zero
    have key : evalP (linPoly a * Q) = fun f ↦ linear a f * evalP Q f := by
      rw [evalP_mul, evalP_linPoly]
    have hG7 : ∀ f y, linear a (update f 7 y) = linear a f := by
      intro f y
      simp [linear, update, ha7]
    have hAR : MultiAffine fun f ↦ linear a f * evalP Q f := key ▸ multiAffine_evalP hP
    rw [key] at h
    have hQg := ((genericAgree_mul_iff hG7 (multiAffine_evalP hQMA) hAR).mp h).1
    obtain ⟨s, hs⟩ : ∃ s, a s ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ha0 (funext hc)
    have hLs := nhcr_degreeOf_linPoly_pos hs
    obtain ⟨κ, hκ, ⟨c, d, hc, hd, rfl⟩ | ⟨c, d, hc, hd, rfl⟩ | ⟨l, hl, i, rfl⟩⟩ :=
      (irreducible_genericAgree_iff_homQuadNF hQMA hQh).mp ⟨hQi, hQg⟩
    · exfalso
      have := degreeOf_eq_zero_of_mul hL0 hQ0 hP (s := s) (by
        rw [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hκ)]
        exact one_le_degreeOf_u0MiwaPoly hc hd s)
      omega
    · exfalso
      have := degreeOf_eq_zero_of_mul hL0 hQ0 hP (s := s) (by
        rw [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hκ)]
        exact one_le_degreeOf_u0EdgeQuad hc hd s)
      omega
    · refine Or.inr ⟨a, κ, l, i, hκ, hl, ha0, fun t ht ↦ ?_, rfl⟩
      apply nhcr_eq_zero_of_degreeOf_linPoly
      apply degreeOf_eq_zero_of_mul hL0 hQ0 hP
      rw [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hκ)]
      exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp ht)

end Shape

/-! ## Sufficiency of the first shape; the top rung -/

section Suff

/-- **Sufficiency of the first shape** (`K` infinite): a multi-affine product `A * linPoly b` with
the data of shape (i) has generic agreement. Project-local; the second shape is chapter
`Classification_CubeTypeN2ProdPair`. -/
theorem genericAgree_of_homCubRedNF_left [Infinite K] {A : MvPolynomial (Fin 8) K}
    {b : Fin 8 → K} (hA : (7 : Fin 8) ∉ A.vars) (hA0 : A ≠ 0) (hb7 : b 7 ≠ 0) (hb : RankOne b)
    (hu : ∀ u, prodUpper A b u ≠ 0) (hMA : PolyMA (A * linPoly b)) :
    GenericAgree (evalP (A * linPoly b)) :=
  (genericAgree_mul_linPoly_iff hA b hMA).mpr ⟨hb7, hb, hA0, hu⟩

/-- **Both shapes are reducible** (any field). Project-local. -/
theorem not_irreducible_of_homCubRedNF {P : MvPolynomial (Fin 8) K} (h : HomCubRedNF P) :
    ¬ Irreducible P := by
  intro hP
  have hlin : ∀ {a : Fin 8 → K}, a ≠ 0 → ¬ IsUnit (linPoly a) := fun ha ↦
    nhcr_not_isUnit_of_totalDegree_ne_zero (by
      rw [(nhcr_isHomogeneous_linPoly _).totalDegree (nhcr_linPoly_ne_zero ha)]; norm_num)
  rcases h with ⟨A, b, hAh, -, hA0, hb7, -, -, rfl⟩ | ⟨a, κ, l, i, -, hl, ha0, -, rfl⟩
  · have hb0 : b ≠ 0 := fun h ↦ hb7 (by rw [h]; rfl)
    rcases hP.isUnit_or_isUnit rfl with hu | hu
    · exact nhcr_not_isUnit_of_totalDegree_ne_zero (by rw [hAh.totalDegree hA0]; norm_num) hu
    · exact hlin hb0 hu
  · rcases hP.isUnit_or_isUnit rfl with hu | hu
    · exact hlin ha0 hu
    · exact (irreducible_homFace hl i).not_isUnit (isUnit_of_mul_isUnit_right hu)

/-- **The top rung `m = 8` is empty** (`K` infinite): `c ∏ X_s` has no generic agreement.
Project-local. -/
theorem not_genericAgree_C_mul_prod_X [Infinite K] (c : K) :
    ¬ GenericAgree (evalP (C c * ∏ s : Fin 8, X s : MvPolynomial (Fin 8) K)) := by
  intro h
  by_cases hc : c = 0
  · exact ne_zero_of_genericAgree_evalP h (by rw [hc, C_0, zero_mul])
  set A : MvPolynomial (Fin 8) K := C c * X 0 * X 1 * X 2 * X 3 * X 4 * X 5 * X 6 with hAdef
  have e : C c * ∏ s : Fin 8, X s = A * X 7 := by
    rw [hAdef, Fin.prod_univ_eight]; ring
  have hdeg : ∀ v, A.degreeOf v = if v = 7 then 0 else 1 := by
    intro v
    fin_cases v <;> simp [hAdef, degreeOf_mul_eq, X_ne_zero, hc, degreeOf_C, degreeOf_X]
  have hAMA : PolyMA A := fun v ↦ by rw [hdeg v]; split_ifs <;> norm_num
  have hA7 : (7 : Fin 8) ∉ A.vars := nhcr_notMem_vars (by rw [hdeg 7]; rfl)
  rw [e, genericAgree_mul_X_seven_iff hA7 hAMA] at h
  apply h
  simp [hAdef, baseFace]

end Suff

end

end IntegrableSystems.CubeType
