module

public import IntegrableSystems.Classification.CubeTypeHomRedMirrorContent
public import IntegrableSystems.Classification.CubeTypeHomRedEdgeCover
public import IntegrableSystems.Classification.CubeTypeHomRedFaceLin
public import IntegrableSystems.Classification.CubeTypeN2HomRedIff

/-!
# Exhaustive homogeneous content cover for a cubic-face kernel

Arbitrary homogeneous multiaffine content disjoint from the cubic face kernel has degrees
zero through four. The five existing families retain the exact mirror-cubic exclusion, which
can be nontrivial only in content degree three. No irreducibility of the content is assumed.

This covers the cubic-face content branch of Q18, not its full declared quotient or O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedCubCover

open Function Finset MvPolynomial
open Multiaffine (squarefreeExponent)
open HomRedVertexCover HomRedMirrorContent HomRedSqLinCub HomRedSqLinLow
open HomRedQuadPull HomRedEdgeQuad HomRedFaceLin

noncomputable section

variable {K : Type*} [Field K]

/-- Disjointness from the full cubic-face support places the content on the mirror square. -/
theorem vars_subset_mirSet {A : MvPolynomial (Fin 8) K} {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hdis : ∀ s ∈ (faceCub k r).vars, s ∉ A.vars) :
    A.vars ⊆ mirSet k := by
  rw [mirSet_eq_compl_principalSupport]
  intro s hs
  exact mem_compl.mpr fun h ↦ hdis s (by rwa [vars_faceCub hr]) hs

private theorem disjoint_of_vars_subset_mirSet {A : MvPolynomial (Fin 8) K}
    {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hU : A.vars ⊆ mirSet k) :
    ∀ s ∈ (faceCub k r).vars, s ∉ A.vars := by
  intro s hs hm
  have hu := hU hm
  rw [mirSet_eq_compl_principalSupport] at hu
  exact mem_compl.mp hu (by rwa [vars_faceCub hr] at hs)

private theorem coeff_zero_of_mem {A : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hs : s ∉ A.vars) {S : Finset (Fin 8)} (hS : s ∈ S) : A.coeff (squarefreeExponent S) = 0 := by
  exact Classical.byContradiction fun h ↦ hs ((mem_vars_iff_mem_support s).mpr
    ⟨_, mem_support_iff.mpr h, by rw [Multiaffine.squarefreeExponent_support]; exact hS⟩)

/-- Quadratic content on a mirror square gives the existing square-quadratic data. -/
theorem quadraticCoefficients_mirror_data {A : MvPolynomial (Fin 8) K} {k : Fin 3}
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2)
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) (h0 : A ≠ 0) (hh : A.IsHomogeneous 2) :
    SQMData k r (quadraticCoefficients A) := by
  have h7 : (7 : Fin 8) ∉ A.vars := fun hs ↦
    (show (7 : Fin 8) ∉ mirSet k by fin_cases k <;> decide) (hU hs)
  obtain ⟨hsym, hdiag, _, hn⟩ := quadraticCoefficients_data hA h7 hh h0
  refine ⟨hr, hrel, hsym, hdiag, ?_, hn⟩
  intro s t hst
  constructor
  · by_contra hs
    exact hst (by simp [quadraticCoefficients,
      coeff_zero_of_mem (fun hv ↦ hs (hU hv)) (show s ∈ {s, t} by simp)])
  · by_contra ht
    exact hst (by simp [quadraticCoefficients,
      coeff_zero_of_mem (fun hv ↦ ht (hU hv)) (show t ∈ {s, t} by simp)])

/-- Reciprocating supported quadratic content gives its existing anti-quadratic form. -/
theorem faceRecip_quadPoly {U : Finset (Fin 8)} {q : Fin 8 → Fin 8 → K}
    (hsym : ∀ s t, q s t = q t s) (hdiag : ∀ s, q s s = 0)
    (hU : ∀ s t, q s t ≠ 0 → s ∈ U ∧ t ∈ U) :
    faceRecip U (quadPoly q) = antiQuadOn U q := by
  have he : faceRecip U (quadPoly q) =
      HomRedFactor.facePull U (fun _ ↦ (0, 1, 1, 0)) (quadPoly q) := by
    simp [faceRecip, HomRedFactor.facePull, Multiaffine.recover]
  rw [he, facePull_quadPoly_d0 hsym hdiag hU]
  simp

/-- The five existing cubic-face families, indexed by the degree of the content. -/
def CubContentShape (k : Fin 3) (r : Fin 4 → K) (d : ℕ)
    (P : MvPolynomial (Fin 8) K) : Prop :=
  (d = 0 ∧ ∃ c : K, c ≠ 0 ∧ P = C c * faceCub k r) ∨
  (d = 1 ∧ ∃ a : Fin 4 → K, SLCData r a ∧ P = cubFaceLin k r a) ∨
  (d = 2 ∧ ∃ q : Fin 8 → Fin 8 → K, SQMData k r q ∧ P = antiSqQuadM k r q) ∨
  (d = 3 ∧ ∃ a : Fin 4 → K, SLCData r a ∧ P = cubCub k r a) ∨
  (d = 4 ∧ ∃ c : K, c ≠ 0 ∧ P = C c * cubMir k r)

/-- Every nonzero homogeneous multiaffine mirror content enters the five existing families. -/
theorem cub_content_shape {A : MvPolynomial (Fin 8) K} {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2)
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) (h0 : A ≠ 0) {d : ℕ}
    (hh : A.IsHomogeneous d) : CubContentShape k r d (A * faceCub k r) := by
  have hd := HomRedMirrorContent.content_degree_le_four hA hU h0 hh
  interval_cases d
  case «0» =>
    have hC : A = C (A.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr hh)
    exact Or.inl ⟨rfl, A.coeff 0, fun hz ↦ h0 (by rw [hC, hz, C_0]),
      by conv_lhs => rw [hC]⟩
  case «1» =>
    have ha := eq_mirLin_of_isHomogeneous hA hU hh
    refine Or.inr (Or.inl ⟨rfl, (fun j ↦ A.coeff (Finsupp.single (mirEmb k j) 1)),
      ⟨hr, hrel, ?_⟩, ?_⟩)
    · intro hz
      exact h0 (by rw [ha, hz]; simp [mirLin])
    · conv_lhs => rw [ha]
      rw [cubFaceLin, mul_comm]
  case «2» =>
    let B := faceRecip (mirSet k) A
    have hBMA : PolyMA B := polyMA_faceRecip _ A
    have hBU : B.vars ⊆ mirSet k := vars_faceRecip_subset _ A
    have hi : faceRecip (mirSet k) B = A := faceRecip_faceRecip hA hU
    have hB0 : B ≠ 0 := by
      intro hz
      exact h0 (by simpa [hz, faceRecip, Multiaffine.recover] using hi.symm)
    have hBh : B.IsHomogeneous 2 := by
      simpa only [card_mirSet] using HomRedEdgeCover.isHomogeneous_faceRecip hh (mirSet k)
    have hq := quadraticCoefficients_mirror_data hr hrel hBMA hBU hB0 hBh
    have he : faceRecip (mirSet k) B = antiQuadOn (mirSet k) (quadraticCoefficients B) := by
      conv_lhs => rw [eq_quadPoly_of_isHomogeneous hBMA hBh]
      exact faceRecip_quadPoly hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1
    refine Or.inr (Or.inr (Or.inl ⟨rfl, _, hq, ?_⟩))
    rw [antiSqQuadM, ← he, hi, mul_comm]
  case «3» =>
    have ha := eq_compCub_of_isHomogeneous hA hU hh
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      (fun j ↦ A.coeff (squarefreeExponent ((univ.erase j).image (mirEmb k)))),
      ⟨hr, hrel, ?_⟩, ?_⟩)))
    · intro hz
      exact h0 (by rw [ha, hz]; simp [compCub])
    · conv_lhs => rw [ha]
      rw [cubCub, mul_comm]
  case «4» =>
    have hC := eq_C_mul_prod_of_isHomogeneous_four hA hU hh
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
      A.coeff (squarefreeExponent (mirSet k)), ?_, ?_⟩)))
    · intro hz
      exact h0 (by rw [hC, hz, C_0, zero_mul])
    · conv_lhs => rw [hC]
      rw [cubMir, HomRedDecl.mono]
      ring

/-- The rank-one coefficient relation suffices for generic agreement of the cubic kernel
over every infinite field. -/
theorem genericAgree_faceCub_of_rel [Infinite K] {k : Fin 3} {r : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2) :
    GenericAgree (evalP (faceCub k r)) := by
  fin_cases k
  · exact (genericAgree_faceCub_outer_iff (Or.inl rfl) hr).mpr hrel
  · exact genericAgree_faceCub_mid hr hrel
  · exact (genericAgree_faceCub_outer_iff (Or.inr rfl) hr).mpr hrel

/-- Exact generic agreement retains precisely the mirror-cubic exclusion. -/
theorem genericAgree_cub_product_iff [Infinite K] {A : MvPolynomial (Fin 8) K}
    {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2)
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) {d : ℕ} (hh : A.IsHomogeneous d) :
    GenericAgree (evalP (A * faceCub k r)) ↔ ∀ c : K, A ≠ C c * compCub k r := by
  have hdis := disjoint_of_vars_subset_mirSet hr hU
  have hP : PolyMA (A * faceCub k r) := by
    by_cases hz : A = 0
    · simp [hz, PolyMA]
    · exact (polyMA_mul_faceCub_iff hr hz).mpr ⟨hA, hdis⟩
  exact genericAgree_mul_faceCub_iff_compCub hr (genericAgree_faceCub_of_rel hr hrel) hh hdis hP

/-- Nonzero homogeneous content of degree other than three cannot be a mirror cubic. -/
theorem mirror_exclusion_of_degree_ne_three {A : MvPolynomial (Fin 8) K} {k : Fin 3}
    {r : Fin 4 → K} (h0 : A ≠ 0) {d : ℕ} (hh : A.IsHomogeneous d) (hd : d ≠ 3) :
    ∀ c : K, A ≠ C c * compCub k r := by
  intro c hc
  have h3 : A.IsHomogeneous 3 := by
    rw [hc]
    exact (isHomogeneous_compCub k r).C_mul c
  exact hd (hh.inj_right h3 h0)

/-- The five cubic-face shapes with the exact mirror-cubic exclusion. -/
def CubContentNF (k : Fin 3) (r : Fin 4 → K) (d : ℕ)
    (A : MvPolynomial (Fin 8) K) : Prop :=
  CubContentShape k r d (A * faceCub k r) ∧ ∀ c : K, A ≠ C c * compCub k r

/-- Exhaustive cubic-face cover with the degree bound and exact regularity condition. -/
theorem cub_content_cover [Infinite K] {A : MvPolynomial (Fin 8) K} {k : Fin 3}
    {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2)
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) {d : ℕ} (hh : A.IsHomogeneous d)
    (hG : GenericAgree (evalP (A * faceCub k r))) : d ≤ 4 ∧ CubContentNF k r d A := by
  have he := (genericAgree_cub_product_iff hr hrel hA hU hh).mp hG
  have h0 : A ≠ 0 := by simpa using he 0
  exact ⟨HomRedMirrorContent.content_degree_le_four hA hU h0 hh,
    cub_content_shape hr hrel hA hU h0 hh, he⟩

/-- Generic agreement is exactly the five-family cubic cover with mirror cubic excluded. -/
theorem genericAgree_iff_cubContentNF [Infinite K] {A : MvPolynomial (Fin 8) K}
    {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2)
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) {d : ℕ} (hh : A.IsHomogeneous d) :
    GenericAgree (evalP (A * faceCub k r)) ↔ CubContentNF k r d A :=
  ⟨fun hG ↦ (cub_content_cover hr hrel hA hU hh hG).2,
    fun h ↦ (genericAgree_cub_product_iff hr hrel hA hU hh).mpr h.2⟩

/-- Outside content degree three, every nonzero homogeneous mirror content is regular. -/
theorem genericAgree_cub_product_iff_ne_zero [Infinite K] {A : MvPolynomial (Fin 8) K}
    {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) (hrel : r 0 * r 3 = r 1 * r 2)
    (hA : PolyMA A) (hU : A.vars ⊆ mirSet k) {d : ℕ} (hh : A.IsHomogeneous d) (hd : d ≠ 3) :
    GenericAgree (evalP (A * faceCub k r)) ↔ A ≠ 0 := by
  rw [genericAgree_cub_product_iff hr hrel hA hU hh]
  exact ⟨fun h ↦ by simpa using h 0, fun h0 ↦ mirror_exclusion_of_degree_ne_three h0 hh hd⟩

/-- The original `HomRedCub` branch enters the five-family cover without any assumption on
factorization of its content. Generic agreement is not implied by this necessary shape alone. -/
theorem cover_of_homRedCub {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {m : ℕ} (h : HomRedCub m P) :
    ∃ (A : MvPolynomial (Fin 8) K) (k : Fin 3) (r : Fin 4 → K),
      (∀ i, r i ≠ 0) ∧ r 0 * r 3 = r 1 * r 2 ∧ m - 3 ≤ 4 ∧
      CubContentShape k r (m - 3) P ∧ P = A * faceCub k r := by
  obtain ⟨A, k, r, hr, hrel, hh, h0, hdis, rfl⟩ := h
  have hA := ((polyMA_mul_faceCub_iff hr h0).mp hP).1
  have hU := vars_subset_mirSet hr hdis
  exact ⟨A, k, r, hr, hrel, HomRedMirrorContent.content_degree_le_four hA hU h0 hh,
    cub_content_shape hr hrel hA hU h0 hh, rfl⟩

/-- With generic agreement, the original cubic-face branch has exactly the regular cover. -/
theorem regular_cover_of_homRedCub [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {m : ℕ} (h : HomRedCub m P) (hG : GenericAgree (evalP P)) :
    ∃ (A : MvPolynomial (Fin 8) K) (k : Fin 3) (r : Fin 4 → K),
      (∀ i, r i ≠ 0) ∧ r 0 * r 3 = r 1 * r 2 ∧ m - 3 ≤ 4 ∧
      CubContentNF k r (m - 3) A ∧ P = A * faceCub k r := by
  obtain ⟨A, k, r, hr, hrel, hh, h0, hdis, rfl⟩ := h
  have hA := ((polyMA_mul_faceCub_iff hr h0).mp hP).1
  obtain ⟨hd, hn⟩ := cub_content_cover hr hrel hA (vars_subset_mirSet hr hdis) hh hG
  exact ⟨A, k, r, hr, hrel, hd, hn, rfl⟩

end

end IntegrableSystems.CubeType.HomRedCubCover
