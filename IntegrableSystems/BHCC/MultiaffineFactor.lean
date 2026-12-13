module

public import IntegrableSystems.BHCC.Spec

/-!
# A finite factor test for multiaffine polynomials

A polynomial `f` over a field factors along a split `A ⊔ Aᶜ` of its variables iff its coefficient
matrix along that split has rank at most one (`SplitRankOne`). For a multiaffine `f` every
factorization splits the variables (`disjoint_vars_of_mul_eq`), so irreducibility is decided by
these finitely many coefficient identities (`irreducible_iff_not_splitRankOne`). The identities are
preserved and reflected by any field homomorphism, so for multiaffine `f` irreducibility over `K`,
over any extension field, and absolute irreducibility coincide
(`irreducible_map_iff_of_multiaffine`, `absIrreducible_iff_irreducible_of_multiaffine`).

Scope: a criterion for multiaffine polynomials only. No BHCC candidate is constructed or excluded
here, and nothing is claimed about the per-vertex condition of ABS 2012 Def. 1.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open MvPolynomial

/-! ## Project-local Mathlib supplement — MultiaffineFactor -/

section SplitRankOne

variable {σ R : Type*} [DecidableEq σ]

/-- `f` has rank one along `A`: every `2 × 2` minor of its coefficient matrix along the split of
the exponents into their `A`-part and their `Aᶜ`-part vanishes (project-local: the finite factor
test for multiaffine polynomials, chapter `BHCC_MultiaffineFactor`). -/
def SplitRankOne [CommSemiring R] (A : Finset σ) (f : MvPolynomial σ R) : Prop :=
  ∀ m m' : σ →₀ ℕ, f.coeff m * f.coeff m' =
    f.coeff (m.filter (· ∈ A) + m'.filter (· ∉ A)) *
      f.coeff (m'.filter (· ∈ A) + m.filter (· ∉ A))

private lemma filter_mem_eq_self {A : Finset σ} {a : σ →₀ ℕ} (ha : a.support ⊆ A) :
    a.filter (· ∈ A) = a :=
  (Finsupp.filter_eq_self_iff _ _).2 fun _ hx ↦ ha (Finsupp.mem_support_iff.2 hx)

private lemma filter_not_mem_eq_zero {A : Finset σ} {a : σ →₀ ℕ} (ha : a.support ⊆ A) :
    a.filter (· ∉ A) = 0 :=
  (Finsupp.filter_eq_zero_iff _ _).2 fun _ hx ↦ by
    by_contra h
    exact hx (ha (Finsupp.mem_support_iff.2 h))

private lemma filter_mem_eq_zero {A : Finset σ} {b : σ →₀ ℕ} (hb : Disjoint b.support A) :
    b.filter (· ∈ A) = 0 :=
  (Finsupp.filter_eq_zero_iff _ _).2 fun _ hx ↦ by
    by_contra h
    exact Finset.disjoint_left.1 hb (Finsupp.mem_support_iff.2 h) hx

private lemma filter_not_mem_eq_self {A : Finset σ} {b : σ →₀ ℕ} (hb : Disjoint b.support A) :
    b.filter (· ∉ A) = b :=
  (Finsupp.filter_eq_self_iff _ _).2 fun _ hx ↦
    Finset.disjoint_left.1 hb (Finsupp.mem_support_iff.2 hx)

@[simp] private lemma filter_mem_filter_mem (A : Finset σ) (m : σ →₀ ℕ) :
    (m.filter (· ∈ A)).filter (· ∈ A) = m.filter (· ∈ A) := by
  ext i
  by_cases hi : i ∈ A <;> simp [hi]

@[simp] private lemma filter_mem_filter_not_mem (A : Finset σ) (m : σ →₀ ℕ) :
    (m.filter (· ∉ A)).filter (· ∈ A) = 0 := by
  ext i
  by_cases hi : i ∈ A <;> simp [hi]

@[simp] private lemma filter_not_mem_filter_mem (A : Finset σ) (m : σ →₀ ℕ) :
    (m.filter (· ∈ A)).filter (· ∉ A) = 0 := by
  ext i
  by_cases hi : i ∈ A <;> simp [hi]

@[simp] private lemma filter_not_mem_filter_not_mem (A : Finset σ) (m : σ →₀ ℕ) :
    (m.filter (· ∉ A)).filter (· ∉ A) = m.filter (· ∉ A) := by
  ext i
  by_cases hi : i ∈ A <;> simp [hi]

omit [DecidableEq σ] in
private lemma support_subset_of_coeff_ne_zero [CommSemiring R] {A : Finset σ}
    {g : MvPolynomial σ R} (hg : g.vars ⊆ A) {a : σ →₀ ℕ} (ha : g.coeff a ≠ 0) :
    a.support ⊆ A := fun i hi ↦
  hg ((mem_vars_iff_mem_support i).2 ⟨a, mem_support_iff.2 ha, hi⟩)

omit [DecidableEq σ] in
private lemma disjoint_support_of_coeff_ne_zero [CommSemiring R] {A : Finset σ}
    {h : MvPolynomial σ R} (hh : Disjoint h.vars A) {b : σ →₀ ℕ} (hb : h.coeff b ≠ 0) :
    Disjoint b.support A :=
  Finset.disjoint_left.2 fun i hi ↦
    Finset.disjoint_left.1 hh ((mem_vars_iff_mem_support i).2 ⟨b, mem_support_iff.2 hb, hi⟩)

/-- Coefficients of a product whose factors live on complementary sets of variables: the
coefficient at `m` is the product of the coefficients at the two restrictions of `m`
(project-local: Lemma `lem:mf_split`(a) of chapter `BHCC_MultiaffineFactor`). -/
theorem coeff_mul_of_vars_split [CommSemiring R] {A : Finset σ} {g h : MvPolynomial σ R}
    (hg : g.vars ⊆ A) (hh : Disjoint h.vars A) (m : σ →₀ ℕ) :
    (g * h).coeff m = g.coeff (m.filter (· ∈ A)) * h.coeff (m.filter (· ∉ A)) := by
  rw [coeff_mul, Finset.sum_eq_single (m.filter (· ∈ A), m.filter (· ∉ A))]
  · rintro ⟨a, b⟩ hab hne
    by_contra hprod
    have ha := support_subset_of_coeff_ne_zero hg (left_ne_zero_of_mul hprod)
    have hb := disjoint_support_of_coeff_ne_zero hh (right_ne_zero_of_mul hprod)
    rw [Finset.mem_antidiagonal] at hab
    dsimp only at ha hb hab hne
    apply hne
    subst hab
    simp [Finsupp.filter_add, filter_mem_eq_self ha, filter_not_mem_eq_zero ha,
      filter_mem_eq_zero hb, filter_not_mem_eq_self hb]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.2 (Finsupp.filter_add_filter_not m (· ∈ A))) hmem

/-- A product of a factor in the variables `A` and a factor off `A` has rank one along `A`
(project-local: Lemma `lem:mf_split`(a) of chapter `BHCC_MultiaffineFactor`). -/
theorem splitRankOne_of_mul [CommSemiring R] {A : Finset σ} {g h : MvPolynomial σ R}
    (hg : g.vars ⊆ A) (hh : Disjoint h.vars A) : SplitRankOne A (g * h) := by
  intro m m'
  simp only [coeff_mul_of_vars_split hg hh, Finsupp.filter_add, filter_mem_filter_mem,
    filter_mem_filter_not_mem, filter_not_mem_filter_mem, filter_not_mem_filter_not_mem,
    add_zero, zero_add]
  ring

end SplitRankOne

section Field

variable {σ K : Type*} [DecidableEq σ] [Field K]

/-- A nonzero polynomial of rank one along `A` factors as a polynomial in the variables `A` times
a polynomial off `A` (project-local: Lemma `lem:mf_split`(b) of chapter `BHCC_MultiaffineFactor`;
the factors are built from one row and one column of the coefficient matrix). -/
theorem exists_mul_of_splitRankOne {A : Finset σ} {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hA : SplitRankOne A f) :
    ∃ g h : MvPolynomial σ K, g.vars ⊆ A ∧ Disjoint h.vars A ∧ f = g * h := by
  obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 hf
  set S := f.support.image (·.filter (· ∈ A)) with hS
  set T := f.support.image (·.filter (· ∉ A)) with hT
  set F : (σ →₀ ℕ) → K := fun a ↦ f.coeff (a + m₀.filter (· ∉ A)) with hF
  set G : (σ →₀ ℕ) → K := fun b ↦ (f.coeff m₀)⁻¹ * f.coeff (m₀.filter (· ∈ A) + b) with hG
  set g : MvPolynomial σ K := ∑ a ∈ S, monomial a (F a) with hg
  set h : MvPolynomial σ K := ∑ b ∈ T, monomial b (G b) with hh
  have hgc : ∀ a, g.coeff a = if a ∈ S then F a else 0 := fun a ↦ by
    simp [hg, coeff_monomial]
  have hhc : ∀ b, h.coeff b = if b ∈ T then G b else 0 := fun b ↦ by
    simp [hh, coeff_monomial]
  have hgA : ∀ m : σ →₀ ℕ, g.coeff (m.filter (· ∈ A)) = F (m.filter (· ∈ A)) := fun m ↦ by
    rw [hgc]
    split_ifs with hm
    · rfl
    · by_contra hne
      apply hm
      refine Finset.mem_image.2 ⟨m.filter (· ∈ A) + m₀.filter (· ∉ A), ?_, ?_⟩
      · exact mem_support_iff.2 (Ne.symm hne)
      · simp [Finsupp.filter_add]
  have hhA : ∀ m : σ →₀ ℕ, h.coeff (m.filter (· ∉ A)) = G (m.filter (· ∉ A)) := fun m ↦ by
    rw [hhc]
    split_ifs with hm
    · rfl
    · by_contra hne
      apply hm
      have hne' : f.coeff (m₀.filter (· ∈ A) + m.filter (· ∉ A)) ≠ 0 := fun h0 ↦
        hne (by simp [hG, h0])
      refine Finset.mem_image.2 ⟨m₀.filter (· ∈ A) + m.filter (· ∉ A), ?_, ?_⟩
      · exact mem_support_iff.2 hne'
      · simp [Finsupp.filter_add]
  have hgv : g.vars ⊆ A := fun i hi ↦ by
    obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).1 hi
    rw [mem_support_iff, hgc] at hd
    split_ifs at hd with hdS
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hdS
      rw [Finsupp.support_filter, Finset.mem_filter] at hid
      exact hid.2
    · exact absurd rfl hd
  have hhv : Disjoint h.vars A := Finset.disjoint_left.2 fun i hi hiA ↦ by
    obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).1 hi
    rw [mem_support_iff, hhc] at hd
    split_ifs at hd with hdT
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hdT
      rw [Finsupp.support_filter, Finset.mem_filter] at hid
      exact hid.2 hiA
    · exact absurd rfl hd
  refine ⟨g, h, hgv, hhv, ?_⟩
  ext m
  rw [coeff_mul_of_vars_split hgv hhv, hgA, hhA]
  have hmin := hA m m₀
  simp only [hF, hG] at hmin ⊢
  rw [mul_left_comm, ← hmin, mul_comm (f.coeff m), ← mul_assoc, inv_mul_cancel₀ hm₀, one_mul]

omit [DecidableEq σ] in
private lemma isUnit_iff_vars_eq_empty {g : MvPolynomial σ K} (hg : g ≠ 0) :
    IsUnit g ↔ g.vars = ∅ := by
  constructor
  · intro hu
    obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    exact vars_C
  · intro hv
    rw [vars_eq_empty_iff_eq_C] at hv
    refine isUnit_iff_eq_C_of_isReduced.2 ⟨g.coeff 0, ?_, hv⟩
    refine Ne.isUnit fun h0 ↦ hg ?_
    rw [hv, h0, C_0]

private lemma vars_mul_eq_union {g h : MvPolynomial σ K} (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).vars = g.vars ∪ h.vars := by
  ext i
  simp only [Finset.mem_union, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq hg hh]
  omega

/-- Finite irreducibility test: a nonzero nonunit multiaffine polynomial is irreducible iff it has
rank one along no proper nonempty subset of its variables (project-local: Theorem `thm:mf_test` of
chapter `BHCC_MultiaffineFactor`). -/
theorem irreducible_iff_not_splitRankOne {f : MvPolynomial σ K} (hf : f ≠ 0) (hfu : ¬IsUnit f)
    (hma : ∀ i, f.degreeOf i ≤ 1) :
    Irreducible f ↔ ∀ A ⊆ f.vars, A.Nonempty → A ≠ f.vars → ¬SplitRankOne A f := by
  constructor
  · intro hirr A hAf hAne hAneq hA
    obtain ⟨g, h, hgv, hhv, rfl⟩ := exists_mul_of_splitRankOne hf hA
    have hg0 : g ≠ 0 := left_ne_zero_of_mul hf
    have hh0 : h ≠ 0 := right_ne_zero_of_mul hf
    rw [vars_mul_eq_union hg0 hh0] at hAf hAneq
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · rw [(isUnit_iff_vars_eq_empty hg0).1 hu, Finset.empty_union] at hAf
      obtain ⟨i, hi⟩ := hAne
      exact Finset.disjoint_left.1 hhv (hAf hi) hi
    · rw [(isUnit_iff_vars_eq_empty hh0).1 hu, Finset.union_empty] at hAf hAneq
      exact hAneq (Finset.Subset.antisymm hAf hgv)
  · intro htest
    refine ⟨hfu, fun g h hgh ↦ ?_⟩
    by_contra hnot
    obtain ⟨hgu, hhu⟩ := not_or.1 hnot
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hf)
    have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hf)
    have hdisj := disjoint_vars_of_mul_eq hgh hma
    have hunion : f.vars = g.vars ∪ h.vars := hgh ▸ vars_mul_eq_union hg0 hh0
    have hgne : g.vars.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun he ↦ hgu ((isUnit_iff_vars_eq_empty hg0).2 he)
    have hhne : h.vars.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun he ↦ hhu ((isUnit_iff_vars_eq_empty hh0).2 he)
    refine htest g.vars (hunion ▸ Finset.subset_union_left) hgne ?_ ?_
    · intro heq
      obtain ⟨i, hi⟩ := hhne
      have hif : i ∈ f.vars := hunion ▸ Finset.mem_union_right _ hi
      rw [← heq] at hif
      exact Finset.disjoint_left.1 hdisj hif hi
    · rw [hgh]
      exact splitRankOne_of_mul subset_rfl hdisj.symm

/-- For a multiaffine polynomial, irreducibility is unchanged by any field homomorphism of the
coefficients (project-local: Theorem `thm:mf_map` of chapter `BHCC_MultiaffineFactor`). -/
theorem irreducible_map_iff_of_multiaffine {L : Type*} [Field L] (φ : K →+* L)
    {f : MvPolynomial σ K} (hma : ∀ i, f.degreeOf i ≤ 1) :
    Irreducible (map φ f) ↔ Irreducible f := by
  have hinj : Function.Injective φ := φ.injective
  by_cases hf : f = 0
  · simp [hf]
  have hmf : map φ f ≠ 0 := fun h0 ↦ hf (map_injective φ hinj (by rw [h0, map_zero]))
  have hvars : (map φ f).vars = f.vars := vars_map_of_injective f hinj
  by_cases hfu : IsUnit f
  · exact ⟨fun h ↦ absurd (hfu.map (map φ)) h.not_isUnit, fun h ↦ absurd hfu h.not_isUnit⟩
  have hmfu : ¬IsUnit (map φ f) := by
    rw [isUnit_iff_vars_eq_empty hmf, hvars]
    rwa [isUnit_iff_vars_eq_empty hf] at hfu
  have hdeg : ∀ i, (map φ f).degreeOf i = f.degreeOf i := fun i ↦ by
    rw [degreeOf_eq_sup, degreeOf_eq_sup, support_map_of_injective f hinj]
  have hsplit : ∀ A : Finset σ, SplitRankOne A (map φ f) ↔ SplitRankOne A f := fun A ↦ by
    simp only [SplitRankOne, coeff_map, ← map_mul, hinj.eq_iff]
  rw [irreducible_iff_not_splitRankOne hmf hmfu (fun i ↦ (hdeg i).trans_le (hma i)),
    irreducible_iff_not_splitRankOne hf hfu hma, hvars]
  simp only [hsplit]

/-- For a multiaffine polynomial, absolute irreducibility (`AbsIrreducible`) is the same as
irreducibility over `K` (project-local: Corollary `cor:mf_abs` of chapter `BHCC_MultiaffineFactor`;
the absolute-irreducibility clause of `IsBHCCPoly` can be checked over `K`). -/
theorem absIrreducible_iff_irreducible_of_multiaffine {P : MvPolynomial σ K}
    (hma : ∀ i, P.degreeOf i ≤ 1) : AbsIrreducible P ↔ Irreducible P :=
  irreducible_map_iff_of_multiaffine _ hma

end Field

end IntegrableSystems.BHCC
