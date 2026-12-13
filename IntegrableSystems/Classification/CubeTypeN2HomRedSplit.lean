module

public import IntegrableSystems.Classification.CubeTypeN2HomQuartRed

/-!
# Homogeneous GA forms of any degree: the `X₇`-factor split

Blueprint chapter `Classification_CubeTypeN2HomRedSplit`.

* `isHomogeneous_of_mul` (any `σ`, any field): the factors of a nonzero homogeneous product are
  homogeneous, of degrees adding up.
* `exists_homogeneous_content_factor` (`K` infinite): a multi-affine homogeneous GA form of
  degree `m` is `A * R`, `A` a nonzero homogeneous content free of `X₇`, `R` an irreducible
  multi-affine homogeneous GA factor on slots disjoint from those of `A`, degrees adding to `m`.
* `HomRedLin`, `HomRedPair`, `HomRedCub`: the linear, pairing and cubic-face shapes in degree
  `m` (the cubic-face shape carries no content condition).
* `homRedShape_of_genericAgree` (`K` algebraically closed of characteristic `0`): such a form is
  irreducible of full support or in one of the three shapes.
* `genericAgree_of_homRedLin`, `genericAgree_of_homRedPair` (`K` infinite, `P` multi-affine):
  the linear and pairing shapes are GA.

Scope: the linear and pairing shapes are characterized exactly (necessity in the shape theorem,
sufficiency here). The cubic-face shape is necessary only: its sufficiency needs the content
condition `A ∉ K · compCub` of `CubeTypeN2ProdCubGen` (not imported here), so the iff for
reducible forms of degree `m ≥ 5` is not stated here. Not proved here: any classification of the
full-support irreducible forms (`U₀`, any degree), any statement modulo the declared relation,
N2/O2-completeness, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — factors of homogeneous polynomials -/

section Factors

variable {σ : Type*}

/-- Product formula for homogeneous components, as a double sum with an `if`. -/
private theorem nhrs_hc_mul (n : ℕ) (F G : MvPolynomial σ K) :
    homogeneousComponent n (F * G) =
      ∑ a ∈ Finset.range (F.totalDegree + 1), ∑ b ∈ Finset.range (G.totalDegree + 1),
        if n = a + b then homogeneousComponent a F * homogeneousComponent b G else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent F, ← sum_homogeneousComponent G, Finset.sum_mul_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous a F).mul
    (homogeneousComponent_isHomogeneous b G))

private theorem nhrs_le_totalDegree {F : MvPolynomial σ K} {a : ℕ}
    (h : homogeneousComponent a F ≠ 0) : a ≤ F.totalDegree := by
  by_contra hlt
  exact h (homogeneousComponent_eq_zero a F (by omega))

/-- A single extreme term of the product formula. -/
private theorem nhrs_hc_mul_single {F G : MvPolynomial σ K} {a₁ b₁ : ℕ}
    (ha : homogeneousComponent a₁ F ≠ 0) (hb : homogeneousComponent b₁ G ≠ 0)
    (h : ∀ a b, a + b = a₁ + b₁ → a ≠ a₁ →
      homogeneousComponent a F * homogeneousComponent b G = 0) :
    homogeneousComponent (a₁ + b₁) (F * G) =
      homogeneousComponent a₁ F * homogeneousComponent b₁ G := by
  rw [nhrs_hc_mul, Finset.sum_eq_single a₁, Finset.sum_eq_single b₁, ite_eq_left rfl]
  · intro b _ hb'
    exact ite_eq_right (by omega)
  · intro hb'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (nhrs_le_totalDegree hb))) hb'
  · intro a _ ha'
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with hab
    · exact h a b hab.symm ha'
    · rfl
  · intro ha'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (nhrs_le_totalDegree ha))) ha'

/-- The lowest and highest nonzero homogeneous components of a nonzero polynomial. -/
private theorem nhrs_extreme {F : MvPolynomial σ K} (hF : F ≠ 0) :
    ∃ a₀ a₁, homogeneousComponent a₀ F ≠ 0 ∧ homogeneousComponent a₁ F ≠ 0 ∧
      ∀ a, homogeneousComponent a F ≠ 0 → a₀ ≤ a ∧ a ≤ a₁ := by
  classical
  set S := (Finset.range (F.totalDegree + 1)).filter fun a ↦ homogeneousComponent a F ≠ 0
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hS
    apply hF
    rw [← sum_homogeneousComponent F]
    exact Finset.sum_eq_zero fun a ha ↦ by simpa using hS ha
  have hmem : ∀ a, homogeneousComponent a F ≠ 0 → a ∈ S := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (nhrs_le_totalDegree ha)), ha⟩
  refine ⟨S.min' hS, S.max' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2,
    (Finset.mem_filter.mp (S.max'_mem hS)).2, fun a ha ↦
    ⟨S.min'_le a (hmem a ha), S.le_max' a (hmem a ha)⟩⟩

private theorem nhrs_eq_hc {F : MvPolynomial σ K} {a₁ : ℕ}
    (h : ∀ a, homogeneousComponent a F ≠ 0 → a = a₁) : F = homogeneousComponent a₁ F := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  by_cases ha : homogeneousComponent a₁ F = 0
  · rw [ha]
    exact Finset.sum_eq_zero fun a _ ↦ by
      by_contra hne
      exact hne (h a hne ▸ ha)
  · rw [Finset.sum_eq_single a₁]
    · exact fun a _ hne ↦ by
        by_contra h0
        exact hne (h a h0)
    · exact fun h' ↦ absurd (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (nhrs_le_totalDegree ha))) h'

/-- **Factors of a homogeneous polynomial are homogeneous** (any `σ`, any field): if `F, G` are
nonzero and `F * G` is homogeneous of degree `m`, then `F` and `G` are homogeneous, of degrees
`i + j = m`. Project-local (Mathlib has no "factors of homogeneous polynomials are homogeneous",
nor a product formula for homogeneous components). -/
theorem isHomogeneous_of_mul {σ : Type*} {F G : MvPolynomial σ K} (hF : F ≠ 0) (hG : G ≠ 0)
    {m : ℕ} (h : (F * G).IsHomogeneous m) :
    ∃ i j : ℕ, i + j = m ∧ F.IsHomogeneous i ∧ G.IsHomogeneous j := by
  obtain ⟨a₀, a₁, ha₀, ha₁, haF⟩ := nhrs_extreme hF
  obtain ⟨b₀, b₁, hb₀, hb₁, hbG⟩ := nhrs_extreme hG
  have hdeg : ∀ k, homogeneousComponent k (F * G) ≠ 0 → k = m := fun k hk ↦ by
    rw [homogeneousComponent_of_mem h] at hk
    by_contra hne
    exact hk (ite_eq_right hne)
  have top : homogeneousComponent (a₁ + b₁) (F * G) ≠ 0 := by
    rw [nhrs_hc_mul_single ha₁ hb₁ fun a b hab hne ↦ ?_]
    · exact mul_ne_zero ha₁ hb₁
    · by_cases hFa : homogeneousComponent a F = 0
      · rw [hFa, zero_mul]
      · have := (haF a hFa).2
        by_cases hGb : homogeneousComponent b G = 0
        · rw [hGb, mul_zero]
        · have := (hbG b hGb).2
          omega
  have bot : homogeneousComponent (a₀ + b₀) (F * G) ≠ 0 := by
    rw [nhrs_hc_mul_single ha₀ hb₀ fun a b hab hne ↦ ?_]
    · exact mul_ne_zero ha₀ hb₀
    · by_cases hFa : homogeneousComponent a F = 0
      · rw [hFa, zero_mul]
      · have := (haF a hFa).1
        by_cases hGb : homogeneousComponent b G = 0
        · rw [hGb, mul_zero]
        · have := (hbG b hGb).1
          omega
  have e1 := hdeg _ top
  have e0 := hdeg _ bot
  have h01 := (haF a₁ ha₁).1
  have h01' := (hbG b₁ hb₁).1
  refine ⟨a₁, b₁, e1, ?_, ?_⟩
  · rw [nhrs_eq_hc (F := F) (a₁ := a₁) fun a ha ↦ by have := haF a ha; omega]
    exact homogeneousComponent_isHomogeneous a₁ F
  · rw [nhrs_eq_hc (F := G) (a₁ := b₁) fun b hb ↦ by have := hbG b hb; omega]
    exact homogeneousComponent_isHomogeneous b₁ G

end Factors

/-! ## The homogeneous content split -/

section Split

private theorem nhrs_notMem_vars {P : MvPolynomial (Fin 8) K} {s : Fin 8}
    (h : P.degreeOf s = 0) : s ∉ P.vars := fun hs ↦
  (mem_vars_iff_degreeOf_ne_zero.mp hs) h

/-- **The homogeneous content split of a GA form** (`K` infinite): a multi-affine homogeneous
`P` of degree `m` with `evalP P` GA is `A * R`, `A` a nonzero homogeneous content free of `X₇`,
`R` an irreducible multi-affine homogeneous GA factor on slots disjoint from those of `A`, the
degrees adding up to `m`. Project-local. -/
theorem exists_homogeneous_content_factor [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {m : ℕ} (hh : P.IsHomogeneous m) (h : GenericAgree (evalP P)) :
    ∃ (A R : MvPolynomial (Fin 8) K) (i j : ℕ), P = A * R ∧ i + j = m ∧ A.IsHomogeneous i ∧
      A ≠ 0 ∧ (7 : Fin 8) ∉ A.vars ∧ Irreducible R ∧ PolyMA R ∧ R.IsHomogeneous j ∧
      (∀ s ∈ R.vars, s ∉ A.vars) ∧ GenericAgree (evalP R) := by
  have hP0 := ne_zero_of_genericAgree_evalP h
  have h7 := degreeOf_seven_of_genericAgree hP h
  obtain ⟨A, R, rfl, hA7, hRi, -, -, hRMA, hdis⟩ := exists_content_factor hP0 hP h7
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hP0
  have hR0 : R ≠ 0 := hRi.ne_zero
  obtain ⟨i, j, hij, hAh, hRh⟩ := isHomogeneous_of_mul hA0 hR0 hh
  have hA7' : (7 : Fin 8) ∉ A.vars := nhrs_notMem_vars hA7
  have key : evalP (A * R) = fun f ↦ evalP A f * evalP R f := evalP_mul A R
  have hG7 : ∀ f y, evalP A (update f 7 y) = evalP A f := fun f y ↦
    eval_update_of_notMem_vars hA7' f y
  have hAR : MultiAffine fun f ↦ evalP A f * evalP R f := key ▸ multiAffine_evalP hP
  rw [key] at h
  have hRg := ((genericAgree_mul_iff hG7 (multiAffine_evalP hRMA) hAR).mp h).1
  refine ⟨A, R, i, j, rfl, hij, hAh, hA0, hA7', hRi, hRMA, hRh, fun s hs ↦ ?_, hRg⟩
  rcases hdis s with h0 | h0
  · exact nhrs_notMem_vars h0
  · exact absurd h0 (mem_vars_iff_degreeOf_ne_zero.mp hs)

end Split

/-! ## The shapes -/

section Shape

/-- **Linear shape in degree `m`**: a nonzero content `A` of degree `m - 1` free of `X₇` times a
rank-one linear factor `linPoly b` with `b₇ ≠ 0` and the four upper face polynomials nonzero.
Syntactic; project-local. -/
def HomRedLin (m : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (A : MvPolynomial (Fin 8) K) (b : Fin 8 → K), A.IsHomogeneous (m - 1) ∧ (7 : Fin 8) ∉ A.vars ∧
    A ≠ 0 ∧ b 7 ≠ 0 ∧ RankOne b ∧ (∀ u, prodUpper A b u ≠ 0) ∧ P = A * linPoly b

/-- **Pairing shape in degree `m`**: a content `A` of degree `m - 2` off the face times a nonzero
multiple of a face pairing, `A` not a multiple of the mirror pairing. Syntactic; project-local. -/
def HomRedPair (m : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (A : MvPolynomial (Fin 8) K) (κ l : K) (i : Fin 9), κ ≠ 0 ∧ l ≠ 0 ∧
    A.IsHomogeneous (m - 2) ∧ (∀ s ∈ (homFace l i).vars, s ∉ A.vars) ∧
    (∀ c : K, A ≠ C c * compPair l i) ∧ P = A * (C κ * homFace l i)

/-- **Cubic-face shape in degree `m`**: a nonzero content `A` of degree `m - 3` off the support
of a cubic face form `faceCub k r` (all `r_i ≠ 0`, `r₀ r₃ = r₁ r₂`) times that form. No content
condition (this shape is necessary only). Syntactic; project-local. -/
def HomRedCub (m : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (A : MvPolynomial (Fin 8) K) (k : Fin 3) (r : Fin 4 → K), (∀ i, r i ≠ 0) ∧
    r 0 * r 3 = r 1 * r 2 ∧ A.IsHomogeneous (m - 3) ∧ A ≠ 0 ∧
    (∀ s ∈ (faceCub k r).vars, s ∉ A.vars) ∧ P = A * faceCub k r

private theorem nhrs_exists_degreeOf_pos {A : MvPolynomial (Fin 8) K} {n : ℕ}
    (hA : A.IsHomogeneous n) (hn : n ≠ 0) (hA0 : A ≠ 0) : ∃ s, 1 ≤ A.degreeOf s := by
  obtain ⟨m, hm⟩ : A.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hA0)
  have hd := hA (mem_support_iff.mp hm)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hd
    exact hn hd.symm
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨s, (Nat.one_le_iff_ne_zero.mpr hs).trans (monomial_le_degreeOf s hm)⟩

/-- The full-support step: a content off a full-support irreducible factor is a nonzero
constant. -/
private theorem nhrs_full {A R : MvPolynomial (Fin 8) K} {i : ℕ} (hA0 : A ≠ 0)
    (hAh : A.IsHomogeneous i) (hRi : Irreducible R) (hu : R.vars = Finset.univ)
    (hdis : ∀ s ∈ R.vars, s ∉ A.vars) : Irreducible (A * R) ∧ (A * R).vars = Finset.univ := by
  have hi : i = 0 := by
    by_contra hi
    obtain ⟨s, hs⟩ := nhrs_exists_degreeOf_pos hAh hi hA0
    exact hdis s (hu ▸ Finset.mem_univ s)
      (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
  subst hi
  have hd : A.totalDegree = 0 := hAh.totalDegree hA0
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  set c := A.coeff 0
  have hc : c ≠ 0 := by
    intro hc
    exact hA0 (by rw [hd, hc, C_0])
  rw [hd]
  exact ⟨(irreducible_isUnit_mul ((Ne.isUnit hc).map C)).mpr hRi, by rw [vars_C_mul c hc, hu]⟩

/-- **Shape theorem in every degree** (`K` algebraically closed of characteristic `0`): a
multi-affine homogeneous `P` of degree `m` with `evalP P` GA is irreducible of full support, or
has the linear, pairing or cubic-face shape. Not the full-support irreducible forms (`U₀`), not
the content condition of the cubic-face shape, not modulo the declared relation, not N2/O2, not
BHCC. -/
theorem homRedShape_of_genericAgree [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {m : ℕ} (hh : P.IsHomogeneous m) (h : GenericAgree (evalP P)) :
    (Irreducible P ∧ P.vars = Finset.univ) ∨ HomRedLin m P ∨ HomRedPair m P ∨
      HomRedCub m P := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨A, R, i, j, rfl, hij, hAh, hA0, hA7, hRi, hRMA, hRh, hdis, hRg⟩ :=
    exists_homogeneous_content_factor hP hh h
  have hR0 : R ≠ 0 := hRi.ne_zero
  have full : R.vars = Finset.univ → Irreducible (A * R) ∧ (A * R).vars = Finset.univ :=
    fun hu ↦ nhrs_full hA0 hAh hRi hu hdis
  have hR7 := degreeOf_seven_of_genericAgree hRMA hRg
  rcases Nat.lt_or_ge j 4 with hj | hj
  · interval_cases j
    · exfalso
      have hd : R.totalDegree = 0 := hRh.totalDegree hR0
      rw [totalDegree_eq_zero_iff_eq_C] at hd
      rw [hd, degreeOf_C] at hR7
      omega
    · have eR := eq_linPoly_of_isHomogeneous_one hRh
      generalize (fun s ↦ R.coeff (Finsupp.single s 1)) = b at eR
      subst eR
      obtain ⟨hb7, hb, -, hu⟩ := (genericAgree_mul_linPoly_iff hA7 b hP).mp h
      exact Or.inr (Or.inl ⟨A, b, by rwa [show m - 1 = i by omega], hA7, hA0, hb7, hb, hu,
        rfl⟩)
    · obtain ⟨κ, hκ, ⟨c, d, hc, hd, rfl⟩ | ⟨c, d, hc, hd, rfl⟩ | ⟨l, hl, t, rfl⟩⟩ :=
        (irreducible_genericAgree_iff_homQuadNF hRMA hRh).mp ⟨hRi, hRg⟩
      · refine Or.inl (full (Finset.eq_univ_iff_forall.mpr fun s ↦
          mem_vars_iff_degreeOf_ne_zero.mpr ?_))
        rw [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hκ)]
        have := one_le_degreeOf_u0MiwaPoly hc hd s
        omega
      · refine Or.inl (full (Finset.eq_univ_iff_forall.mpr fun s ↦
          mem_vars_iff_degreeOf_ne_zero.mpr ?_))
        rw [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hκ)]
        have := one_le_degreeOf_u0EdgeQuad hc hd s
        omega
      · have hAf : ∀ s ∈ (homFace l t).vars, s ∉ A.vars := fun s hs ↦
          hdis s (by rwa [vars_C_mul κ hκ])
        exact Or.inr (Or.inr (Or.inl ⟨A, κ, l, t, hκ, hl,
          by rwa [show m - 2 = i by omega], hAf,
          (genericAgree_mul_C_mul_homFace_iff_compPair hκ hl t hAh hAf hP).mp h, rfl⟩))
    · by_cases hu : R.vars = Finset.univ
      · exact Or.inl (full hu)
      · obtain ⟨k, r, hr, hrel, rfl⟩ := (genericAgree_iff_homCubNF hRi hRMA hRh hu).mp hRg
        exact Or.inr (Or.inr (Or.inr ⟨A, k, r, hr, hrel,
          by rwa [show m - 3 = i by omega], hA0, hdis, rfl⟩))
  · exact Or.inl (full (vars_eq_univ_of_irreducible_genericAgree hRi hRMA hRh hj hRg))

end Shape

/-! ## Sufficiency of the linear and pairing shapes -/

section Suff

/-- **Sufficiency of the linear shape** (`K` infinite, `P` multi-affine): `HomRedLin m P`
implies that `evalP P` is GA. Project-local. -/
theorem genericAgree_of_homRedLin [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {m : ℕ} (h : HomRedLin m P) : GenericAgree (evalP P) := by
  obtain ⟨A, b, -, hA7, hA0, hb7, hb, hu, rfl⟩ := h
  exact (genericAgree_mul_linPoly_iff hA7 b hP).mpr ⟨hb7, hb, hA0, hu⟩

/-- **Sufficiency of the pairing shape** (`K` infinite, `P` multi-affine): `HomRedPair m P`
implies that `evalP P` is GA. Project-local. -/
theorem genericAgree_of_homRedPair [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {m : ℕ} (h : HomRedPair m P) : GenericAgree (evalP P) := by
  obtain ⟨A, κ, l, i, hκ, hl, hAh, hAf, hc, rfl⟩ := h
  exact (genericAgree_mul_C_mul_homFace_iff_compPair hκ hl i hAh hAf hP).mpr hc

end Suff

end

end IntegrableSystems.CubeType
