module

public import IntegrableSystems.Classification.CubeTypeN2HomRedSplit
public import IntegrableSystems.Classification.CubeTypeHomRedEdgeBare

/-!
# Uniqueness and separation of the factor involving the top variable

In a nonzero product whose content omits a chosen variable, its irreducible factor involving
that variable is unique up to a nonzero scalar. This controls equality between representatives
with arbitrary reducible content. It does not assert that kernel degree or support is preserved
by a declared transformation: those conclusions require the separate homogeneous-target closures.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedKernelSeparation

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- A polynomial involving a variable cannot divide a nonzero polynomial omitting it. -/
theorem not_dvd_of_mem_vars {σ : Type*} [DecidableEq σ] {R B : MvPolynomial σ K}
    {s : σ} (hR : s ∈ R.vars) (hB : s ∉ B.vars) (hB0 : B ≠ 0) : ¬ R ∣ B := by
  rintro ⟨F, rfl⟩
  obtain ⟨hR0, hF0⟩ := mul_ne_zero_iff.mp hB0
  have hRdeg := mem_vars_iff_degreeOf_ne_zero.mp hR
  have hBdeg : (R * F).degreeOf s = 0 := by
    simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hB
  rw [degreeOf_mul_eq hR0 hF0] at hBdeg
  omega

/-- The irreducible factor involving a chosen variable is unique up to association.
Only the opposite content needs an independence and nonzero premise; the other content
may factor arbitrarily. Zero opposite content is explicitly excluded. -/
theorem associated_kernels_of_mul_eq {σ : Type*} [DecidableEq σ]
    {A B R S : MvPolynomial σ K} {s : σ} (hR : Irreducible R) (hS : Irreducible S)
    (hRs : s ∈ R.vars) (hBs : s ∉ B.vars) (hB0 : B ≠ 0) (he : A * R = B * S) :
    Associated R S := by
  have hd : R ∣ B * S := he ▸ dvd_mul_left R A
  have hp : Prime R := irreducible_iff_prime.mp hR
  exact hR.associated_of_dvd hS ((hp.dvd_mul.mp hd).resolve_left
    (not_dvd_of_mem_vars hRs hBs hB0))

/-- Association of multivariate polynomials over a field is nonzero scalar multiplication. -/
theorem exists_scalar_of_associated {σ : Type*} {R S : MvPolynomial σ K}
    (h : Associated R S) : ∃ c : K, c ≠ 0 ∧ S = C c * R := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, he⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c, isUnit_iff_ne_zero.mp hc, by rw [← hu, he, mul_comm]⟩

/-- Equality of two content-kernel products identifies their irreducible kernels by a
nonzero scalar, without irreducibility or homogeneity of either content. -/
theorem scalar_kernels_of_mul_eq {σ : Type*} [DecidableEq σ]
    {A B R S : MvPolynomial σ K} {s : σ} (hR : Irreducible R) (hS : Irreducible S)
    (hRs : s ∈ R.vars) (hBs : s ∉ B.vars) (hB0 : B ≠ 0) (he : A * R = B * S) :
    ∃ c : K, c ≠ 0 ∧ S = C c * R :=
  exists_scalar_of_associated (associated_kernels_of_mul_eq hR hS hRs hBs hB0 he)

/-- The same nonzero scalar identifies both factors, with the reciprocal allocation between
kernel and content. No irreducibility assumption is made on either content. -/
theorem scalar_factors_of_mul_eq {σ : Type*} [DecidableEq σ]
    {A B R S : MvPolynomial σ K} {s : σ} (hR : Irreducible R) (hS : Irreducible S)
    (hRs : s ∈ R.vars) (hBs : s ∉ B.vars) (hB0 : B ≠ 0) (he : A * R = B * S) :
    ∃ c : K, c ≠ 0 ∧ S = C c * R ∧ A = C c * B := by
  obtain ⟨c, hc, hS⟩ := scalar_kernels_of_mul_eq hR hS hRs hBs hB0 he
  refine ⟨c, hc, hS, mul_right_cancel₀ hR.ne_zero ?_⟩
  rw [he, hS]
  ring

/-- Different kernel variable supports separate content-kernel products, even when their
total degrees coincide. This is an equality obstruction, not a declared-equivalence invariant. -/
theorem ne_mul_of_kernel_vars_ne {σ : Type*} [DecidableEq σ]
    {A B R S : MvPolynomial σ K} {s : σ} (hR : Irreducible R) (hS : Irreducible S)
    (hRs : s ∈ R.vars) (hBs : s ∉ B.vars) (hB0 : B ≠ 0) (hvars : R.vars ≠ S.vars) :
    A * R ≠ B * S := by
  intro he
  obtain ⟨c, hc, h⟩ := scalar_kernels_of_mul_eq hR hS hRs hBs hB0 he
  exact hvars (by rw [h, vars_C_mul c hc])

/-- Different homogeneous kernel degrees separate products regardless of the degrees or
factorizations of their contents. The nonzero-content premise cannot be omitted. -/
theorem ne_mul_of_kernel_degree_ne {σ : Type*} [DecidableEq σ]
    {A B R S : MvPolynomial σ K} {s : σ} (hR : Irreducible R) (hS : Irreducible S)
    (hRs : s ∈ R.vars) (hBs : s ∉ B.vars) (hB0 : B ≠ 0)
    {i j : ℕ} (hRi : R.IsHomogeneous i) (hSj : S.IsHomogeneous j) (hij : i ≠ j) :
    A * R ≠ B * S := by
  intro he
  obtain ⟨c, _, h⟩ := scalar_kernels_of_mul_eq hR hS hRs hBs hB0 he
  exact hij ((h ▸ hRi.C_mul c).inj_right hSj hS.ne_zero)

private theorem isHomogeneous_linPoly (b : Fin 8 → K) : (linPoly b).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X (b s) s

private theorem mem_vars_linPoly {b : Fin 8 → K} {s : Fin 8} (hs : b s ≠ 0) :
    s ∈ (linPoly b).vars := by
  apply (mem_vars_iff_mem_support _).mpr
  exact ⟨Finsupp.single s 1, by rwa [mem_support_iff, coeff_linPoly], by simp⟩

/-- Every nonzero linear coefficient vector defines an irreducible kernel. -/
theorem irreducible_linPoly {b : Fin 8 → K} (hb : b ≠ 0) : Irreducible (linPoly b) := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hb
  have hn : linPoly b ≠ 0 := by
    intro hz
    exact hs (by simpa [hz] using (coeff_linPoly b s).symm)
  refine irreducible_of_totalDegree_eq_one ((isHomogeneous_linPoly b).totalDegree hn) ?_
  intro c hdiv
  have hcs := hdiv (Finsupp.single s 1)
  rw [coeff_linPoly] at hcs
  refine isUnit_iff_ne_zero.mpr fun hc ↦ ?_
  rw [hc, zero_dvd_iff] at hcs
  exact hs hcs

/-- Equal content-linear products force proportional coefficient vectors, even for
reducible contents of unrelated degree. Both kernels have a nonzero top coefficient. -/
theorem proportional_linear_kernels_of_mul_eq {A B : MvPolynomial (Fin 8) K}
    {b b' : Fin 8 → K} (hb : b 7 ≠ 0) (hb' : b' 7 ≠ 0)
    (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0) (he : A * linPoly b = B * linPoly b') :
    ∃ c : K, c ≠ 0 ∧ ∀ s, b' s = c * b s := by
  obtain ⟨c, hc, h⟩ := scalar_kernels_of_mul_eq
    (irreducible_linPoly (fun hz ↦ hb (congrFun hz 7)))
    (irreducible_linPoly (fun hz ↦ hb' (congrFun hz 7))) (mem_vars_linPoly hb) hB hB0 he
  refine ⟨c, hc, fun s ↦ ?_⟩
  have hec := congrArg (fun P : MvPolynomial (Fin 8) K ↦ P.coeff (Finsupp.single s 1)) h
  simpa only [coeff_C_mul, coeff_linPoly] using hec

/-- A differing zero pattern in the linear coefficient vectors separates their content
products. This handles the vertex, edge and square support boundaries uniformly. -/
theorem linear_products_ne_of_coefficient_support {A B : MvPolynomial (Fin 8) K}
    {b b' : Fin 8 → K} (hb : b 7 ≠ 0) (hb' : b' 7 ≠ 0) {s : Fin 8}
    (hs : b s = 0) (hs' : b' s ≠ 0) (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0) :
    A * linPoly b ≠ B * linPoly b' := by
  intro he
  obtain ⟨c, _, hc⟩ := proportional_linear_kernels_of_mul_eq hb hb' hB hB0 he
  exact hs' (by rw [hc s, hs, mul_zero])

/-- The bare vertex kernel cannot be replaced by a linear kernel with another nonzero
coefficient, regardless of the reducibility or degree of the contents. -/
theorem vertex_product_ne_nonvertex_linear_product {A B : MvPolynomial (Fin 8) K}
    {b : Fin 8 → K} (hb : b 7 ≠ 0) (hbe : ∃ s, s ≠ 7 ∧ b s ≠ 0)
    (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0) :
    A * X 7 ≠ B * linPoly b := by
  intro he
  have hX : Irreducible (X 7 : MvPolynomial (Fin 8) K) := by
    refine irreducible_of_totalDegree_eq_one (totalDegree_X _) ?_
    intro c hdiv
    have hc := hdiv (Finsupp.single 7 1)
    exact isUnit_of_dvd_one (by simpa using hc)
  obtain ⟨c, _, hc⟩ := scalar_kernels_of_mul_eq hX
    (irreducible_linPoly (fun hz ↦ hb (congrFun hz 7))) (by simp) hB hB0 he
  obtain ⟨s, hs, hbs⟩ := hbe
  have hsingle : Finsupp.single (7 : Fin 8) 1 ≠ Finsupp.single s (1 : ℕ) :=
    fun h ↦ hs ((Finsupp.single_left_injective one_ne_zero) h).symm
  have hec := congrArg (fun P : MvPolynomial (Fin 8) K ↦ P.coeff (Finsupp.single s 1)) hc
  exact hbs (by simpa [coeff_C_mul, coeff_linPoly, coeff_X, hsingle] using hec)

private theorem isHomogeneous_homFace (l : K) (i : Fin 9) : (homFace l i).IsHomogeneous 2 := by
  rw [homFace_eq_pair]
  exact ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_C_mul_X l _).mul (isHomogeneous_X K _))

/-- No content times a linear kernel can equal content times a valid quadratic pairing
when the latter content is nonzero and independent of the top variable. -/
theorem linear_product_ne_pairing_product {A B : MvPolynomial (Fin 8) K}
    {b : Fin 8 → K} (hb : b 7 ≠ 0) {l : K} (hl : l ≠ 0) (i : Fin 9)
    (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0) :
    A * linPoly b ≠ B * homFace l i :=
  ne_mul_of_kernel_degree_ne (irreducible_linPoly (fun hz ↦ hb (congrFun hz 7)))
    (irreducible_homFace hl i) (mem_vars_linPoly hb) hB hB0
    (isHomogeneous_linPoly b) (isHomogeneous_homFace l i) (by decide)

/-- Linear and cubic-face kernels remain distinct after multiplication by arbitrary content
that is nonzero and top-independent on the cubic side. -/
theorem linear_product_ne_cubic_face_product {A B : MvPolynomial (Fin 8) K}
    {b : Fin 8 → K} (hb : b 7 ≠ 0) {k : Fin 3} {r : Fin 4 → K} (hr : ∀ j, r j ≠ 0)
    (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0) :
    A * linPoly b ≠ B * faceCub k r :=
  ne_mul_of_kernel_degree_ne (irreducible_linPoly (fun hz ↦ hb (congrFun hz 7)))
    (irreducible_faceCub hr) (mem_vars_linPoly hb) hB hB0
    (isHomogeneous_linPoly b) (isHomogeneous_faceCub k r) (by decide)

/-- Quadratic-pairing and cubic-face products cannot coincide when the latter content is
nonzero and top-independent; no total-degree separation is assumed. -/
theorem pairing_product_ne_cubic_face_product {A B : MvPolynomial (Fin 8) K}
    {l : K} (hl : l ≠ 0) (i : Fin 9) {k : Fin 3} {r : Fin 4 → K} (hr : ∀ j, r j ≠ 0)
    (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0) :
    A * homFace l i ≠ B * faceCub k r := by
  apply ne_mul_of_kernel_degree_ne (irreducible_homFace hl i) (irreducible_faceCub hr)
    (s := 7) ?_ hB hB0 (isHomogeneous_homFace l i) (isHomogeneous_faceCub k r) (by decide)
  rw [vars_homFace hl i]
  simp

/-- Distinct principal-square supports give distinct linear-kernel products even at
equal total degree and with arbitrary reducible content. -/
theorem face_linear_products_ne_of_index_ne {A B : MvPolynomial (Fin 8) K}
    {k k' : Fin 3} {r r' : Fin 4 → K} (hr : ∀ j, r j ≠ 0) (hr' : ∀ j, r' j ≠ 0)
    (hk : k ≠ k') (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0) :
    A * faceLin k r ≠ B * faceLin k' r' := by
  apply ne_mul_of_kernel_vars_ne (irreducible_faceLin hr) (irreducible_faceLin hr')
    (s := 7) ?_ hB hB0 ?_
  · rw [vars_faceLin hr]
    fin_cases k <;> decide
  · rw [vars_faceLin hr, vars_faceLin hr']
    fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hk | decide

/-- The cubic-face products on distinct principal squares cannot coincide, with nonzero
top-independent content on the second side. -/
theorem cubic_face_products_ne_of_index_ne {A B : MvPolynomial (Fin 8) K}
    {k k' : Fin 3} {r r' : Fin 4 → K} (hr : ∀ j, r j ≠ 0) (hr' : ∀ j, r' j ≠ 0)
    (hk : k ≠ k') (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0) :
    A * faceCub k r ≠ B * faceCub k' r' := by
  apply ne_mul_of_kernel_vars_ne (irreducible_faceCub hr) (irreducible_faceCub hr')
    (s := 7) ?_ hB hB0 ?_
  · rw [vars_faceCub hr]
    fin_cases k <;> decide
  · rw [vars_faceCub hr, vars_faceCub hr']
    fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hk | decide

end

end IntegrableSystems.CubeType.HomRedKernelSeparation
