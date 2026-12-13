module

public import IntegrableSystems.Classification.CubeTypeHomRedVertexQuart
public import IntegrableSystems.Classification.CubeTypeN2Cover

/-!
# Exhaustive homogeneous content cover for the vertex kernel

For a multiaffine homogeneous content independent of vertex `7`, generic agreement of
`A * X 7` bounds the content degree by four. The finite cover retains arbitrary content,
including reducible content, and the exact base-face regularity condition.

This is the vertex branch of Q18. It does not assert the full homogeneous quotient or O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedVertexCover

open Function Finset MvPolynomial
open Multiaffine (squarefreeExponent)

noncomputable section

variable {K : Type*} [Field K]

/-- The degree of a squarefree monomial is the cardinality of its support. -/
private theorem squarefree_degree (S : Finset (Fin 8)) :
    (squarefreeExponent S).degree = S.card := by
  simp [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support,
    Multiaffine.squarefreeExponent_apply]

/-- A homogeneous multiaffine polynomial is recovered by the fixed-cardinality supports
inside any set containing its variables. No irreducibility is assumed. -/
theorem eq_sum_powersetCard {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    {U : Finset (Fin 8)} (hU : A.vars ⊆ U) {d : ℕ} (hh : A.IsHomogeneous d) :
    A = ∑ S ∈ U.powersetCard d, C (A.coeff (squarefreeExponent S)) * ∏ s ∈ S, X s := by
  conv_lhs => rw [eq_sum_powerset_of_vars_subset hA hU]
  symm
  refine Finset.sum_subset (fun S hS ↦ mem_powerset.mpr (mem_powersetCard.mp hS).1) ?_
  exact fun S hS hnot ↦ by
    rw [hh.coeff_eq_zero (by
      rw [squarefree_degree]
      exact fun hcard ↦ hnot (mem_powersetCard.mpr ⟨mem_powerset.mp hS, hcard⟩)), C_0, zero_mul]

/-- Base-face restriction kills homogeneous multiaffine content of degree above four. -/
theorem baseFace_eq_zero_of_four_lt_degree {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    {d : ℕ} (hh : A.IsHomogeneous d) (hd : 4 < d) : baseFace A = 0 := by
  rw [eq_sum_powersetCard hA (subset_univ _) hh, baseFace, map_sum]
  refine sum_eq_zero fun S hS ↦ ?_
  have hn : ¬ S ⊆ ({0, 1, 2, 3} : Finset (Fin 8)) := fun hs ↦
    (not_le_of_gt hd) (by
      have h := card_le_card hs
      rw [(mem_powersetCard.mp hS).2] at h
      exact h)
  obtain ⟨s, hs, hsnot⟩ := not_subset.mp hn
  simp only [map_mul, map_prod, aeval_X, aeval_C]
  rw [prod_eq_zero hs (by fin_cases s <;> simp_all), mul_zero]

/-- Generic agreement of the vertex product forces the homogeneous content degree at most four.
The content may have any number of irreducible factors. -/
theorem content_degree_le_four [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) {d : ℕ} (hh : A.IsHomogeneous d)
    (hG : GenericAgree (evalP (A * X 7))) : d ≤ 4 := by
  exact le_of_not_gt fun hd ↦ (genericAgree_mul_X_seven_iff h7 hA).mp hG
    (baseFace_eq_zero_of_four_lt_degree hA hh hd)

private theorem vars_subset_seven_compl {A : MvPolynomial (Fin 8) K}
    (h7 : (7 : Fin 8) ∉ A.vars) : A.vars ⊆ ({7}ᶜ : Finset (Fin 8)) := by
  exact fun s hs ↦ mem_compl.mpr (by simpa using (ne_of_mem_of_not_mem hs h7))

/-- Homogeneous quartic content independent of vertex `7` has the existing quartic encoding. -/
theorem eq_quartPoly_of_isHomogeneous {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) (hh : A.IsHomogeneous 4) :
    A = HomRedVertexQuart.quartPoly (fun S ↦ A.coeff (squarefreeExponent S)) := by
  exact eq_sum_powersetCard hA (vars_subset_seven_compl h7) hh

/-- Homogeneous cubic content independent of vertex `7` has the existing cubic encoding. -/
theorem eq_cubPoly_of_isHomogeneous {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) (hh : A.IsHomogeneous 3) :
    A = HomRedVertexCub.cubPoly (fun S ↦ A.coeff (squarefreeExponent S)) := by
  exact eq_sum_powersetCard hA (vars_subset_seven_compl h7) hh

private theorem coeff_zero_of_seven_mem {A : MvPolynomial (Fin 8) K}
    (h7 : (7 : Fin 8) ∉ A.vars) {S : Finset (Fin 8)} (hS : (7 : Fin 8) ∈ S) :
    A.coeff (squarefreeExponent S) = 0 := by
  exact Classical.byContradiction fun h ↦ h7 ((mem_vars_iff_mem_support 7).mpr
    ⟨_, mem_support_iff.mpr h, by
      rw [Multiaffine.squarefreeExponent_support]
      exact hS⟩)

/-- Symmetric quadratic coefficient array, with the diagonal explicitly zero. -/
def quadraticCoefficients (A : MvPolynomial (Fin 8) K) (s t : Fin 8) : K :=
  if s = t then 0 else A.coeff (squarefreeExponent {s, t})

private theorem quadraticCoefficients_symm (A : MvPolynomial (Fin 8) K) (s t : Fin 8) :
    quadraticCoefficients A s t = quadraticCoefficients A t s := by
  simp [quadraticCoefficients, eq_comm, pair_comm]

private theorem quadraticCoefficients_seven {A : MvPolynomial (Fin 8) K}
    (h7 : (7 : Fin 8) ∉ A.vars) (s : Fin 8) : quadraticCoefficients A s 7 = 0 := by
  simp [quadraticCoefficients, coeff_zero_of_seven_mem h7 (show (7 : Fin 8) ∈ {s, 7} by simp)]

private theorem polyMA_quadPoly (q : Fin 8 → Fin 8 → K) : PolyMA (HomRedQuadPull.quadPoly q) := by
  intro v
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s _ ↦
    (degreeOf_sum_le v _ _).trans (Finset.sup_le fun t _ ↦ ?_))
  split_ifs with h
  · exact (degreeOf_C_mul_le _ v _).trans (by
      have hx := HomRedDecl.polyMA_mono (K := K) {s, t} v
      simpa [HomRedDecl.mono, prod_pair h.ne] using hx)
  · simp

/-- Every homogeneous quadratic multiaffine polynomial has a symmetric zero-diagonal encoding. -/
theorem eq_quadPoly_of_isHomogeneous {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hh : A.IsHomogeneous 2) :
    A = HomRedQuadPull.quadPoly (quadraticCoefficients A) := by
  suffices ∀ S, A.coeff (squarefreeExponent S) =
      (HomRedQuadPull.quadPoly (quadraticCoefficients A)).coeff (squarefreeExponent S) by
    have hr : Multiaffine.recover A =
        Multiaffine.recover (HomRedQuadPull.quadPoly (quadraticCoefficients A)) := funext this
    simpa only [Multiaffine.polynomial_recover A hA,
      Multiaffine.polynomial_recover _ (polyMA_quadPoly _)] using
      congrArg Multiaffine.polynomial hr
  intro S
  by_cases hS : S.card = 2
  · obtain ⟨s, t, hst, rfl⟩ := card_eq_two.mp hS
    rw [HomRedQuadPull.coeff_quadPoly (quadraticCoefficients_symm A) hst,
      quadraticCoefficients, ite_eq_right hst]
  · rw [HomRedQuadPull.coeff_quadPoly_of_card_ne _ hS,
      hh.coeff_eq_zero (by simpa only [squarefree_degree] using hS)]

private theorem linearCoefficients_seven {A : MvPolynomial (Fin 8) K}
    (h7 : (7 : Fin 8) ∉ A.vars) : A.coeff (Finsupp.single 7 1) = 0 := by
  exact Classical.byContradiction fun h ↦ h7 ((mem_vars_iff_mem_support 7).mpr
    ⟨_, mem_support_iff.mpr h, by simp⟩)

/-- Nonzero homogeneous quadratic content independent of vertex `7` gives valid quadratic data. -/
theorem quadraticCoefficients_data {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) (hh : A.IsHomogeneous 2) (h0 : A ≠ 0) :
    HomRedQuadPull.QuadData (quadraticCoefficients A) := by
  refine ⟨quadraticCoefficients_symm A, fun s ↦ by simp [quadraticCoefficients],
    quadraticCoefficients_seven h7, ?_⟩
  exact Classical.byContradiction fun hn ↦ h0 (by
    have hz : ∀ s t, quadraticCoefficients A s t = 0 := by simpa using hn
    rw [eq_quadPoly_of_isHomogeneous hA hh]
    simp [HomRedQuadPull.quadPoly, hz])

/-- Nonzero homogeneous cubic content gives valid cubic data. -/
theorem cubicCoefficients_data {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) (hh : A.IsHomogeneous 3) (h0 : A ≠ 0) :
    HomRedVertexCub.CubData (fun S ↦ A.coeff (squarefreeExponent S)) := by
  exact Classical.byContradiction fun hn ↦ h0 (by
    have hz : ∀ S ∈ HomRedVertexCub.cubSets, A.coeff (squarefreeExponent S) = 0 := by
      simpa [HomRedVertexCub.CubData] using hn
    rw [eq_cubPoly_of_isHomogeneous hA h7 hh, HomRedVertexCub.cubPoly]
    exact sum_eq_zero fun S hS ↦ by rw [hz S hS, C_0, zero_mul])

/-- Nonzero homogeneous quartic content gives valid quartic data. -/
theorem quarticCoefficients_data {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) (hh : A.IsHomogeneous 4) (h0 : A ≠ 0) :
    HomRedVertexQuart.QuartData (fun S ↦ A.coeff (squarefreeExponent S)) := by
  exact Classical.byContradiction fun hn ↦ h0 (by
    have hz : ∀ S ∈ HomRedVertexQuart.quartSets, A.coeff (squarefreeExponent S) = 0 := by
      simpa [HomRedVertexQuart.QuartData] using hn
    rw [eq_quartPoly_of_isHomogeneous hA h7 hh, HomRedVertexQuart.quartPoly]
    exact sum_eq_zero fun S hS ↦ by rw [hz S hS, C_0, zero_mul])

/-- The five homogeneous vertex-content families, with their literal data and exact regularity.
The index is the content degree, so the equation degree is one larger. -/
def VertexContentNF (d : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  (d = 0 ∧ ∃ c : K, c ≠ 0 ∧ P = C c * X 7) ∨
  (d = 1 ∧ ∃ a : Fin 8 → K, a 7 = 0 ∧ a ≠ 0 ∧ baseFace (linPoly a) ≠ 0 ∧
    P = HomRedVertex.vertexLin a) ∨
  (d = 2 ∧ ∃ q : Fin 8 → Fin 8 → K, HomRedQuadPull.QuadData q ∧
    baseFace (HomRedQuadPull.quadPoly q) ≠ 0 ∧ P = HomRedQuadPull.vertexQuad q) ∨
  (d = 3 ∧ ∃ f : Finset (Fin 8) → K, HomRedVertexCub.CubData f ∧
    baseFace (HomRedVertexCub.cubPoly f) ≠ 0 ∧ P = HomRedVertexCub.vertexCub f) ∨
  (d = 4 ∧ ∃ f : Finset (Fin 8) → K, HomRedVertexQuart.QuartData f ∧
    f {0, 1, 2, 3} ≠ 0 ∧ P = HomRedVertexQuart.vertexQuart f)

/-- Exhaustive vertex-content cover: every homogeneous multiaffine generically agreeing
vertex product belongs to one of the five existing families. No factorization assumption on
the content, algebraic closure, or characteristic-zero hypothesis is needed. -/
theorem vertex_content_cover [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) {d : ℕ} (hh : A.IsHomogeneous d)
    (hG : GenericAgree (evalP (A * X 7))) : VertexContentNF d (A * X 7) := by
  have hB := (genericAgree_mul_X_seven_iff h7 hA).mp hG
  have h0 : A ≠ 0 := fun hz ↦ hB (by simp [baseFace, hz])
  have hd := content_degree_le_four hA h7 hh hG
  interval_cases d
  case «4» =>
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, _, quarticCoefficients_data hA h7 hh h0,
      (HomRedVertexQuart.genericAgree_vertexQuart_iff
        (fun S ↦ A.coeff (squarefreeExponent S))).mp ?_, ?_⟩)))
    · simpa only [HomRedVertexQuart.vertexQuart,
        ← eq_quartPoly_of_isHomogeneous hA h7 hh, mul_comm] using hG
    · rw [HomRedVertexQuart.vertexQuart, ← eq_quartPoly_of_isHomogeneous hA h7 hh, mul_comm]
  case «3» =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, cubicCoefficients_data hA h7 hh h0,
      by rwa [← eq_cubPoly_of_isHomogeneous hA h7 hh],
      by rw [HomRedVertexCub.vertexCub, ← eq_cubPoly_of_isHomogeneous hA h7 hh, mul_comm]⟩)))
  case «2» =>
    exact Or.inr (Or.inr (Or.inl ⟨rfl, _, quadraticCoefficients_data hA h7 hh h0,
      by rwa [← eq_quadPoly_of_isHomogeneous hA hh],
      by rw [HomRedQuadPull.vertexQuad, ← eq_quadPoly_of_isHomogeneous hA hh, mul_comm]⟩))
  case «1» =>
    refine Or.inr (Or.inl ⟨rfl, (fun s ↦ A.coeff (Finsupp.single s 1)),
      linearCoefficients_seven h7, ?_, ?_, ?_⟩)
    · exact fun hz ↦ h0 (by rw [eq_linPoly_of_isHomogeneous_one hh, hz]; simp [linPoly])
    · rwa [← eq_linPoly_of_isHomogeneous_one hh]
    · rw [HomRedVertex.vertexLin, ← eq_linPoly_of_isHomogeneous_one hh, mul_comm]
  case «0» =>
    have hC : A = C (A.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr hh)
    exact Or.inl ⟨rfl, A.coeff 0,
      fun hz ↦ h0 (by rw [hC, hz, C_0]), by conv_lhs => rw [hC]⟩

private theorem polyMA_linPoly (a : Fin 8 → K) : PolyMA (linPoly a) := fun v ↦
  (degreeOf_le_totalDegree _ v).trans
    (IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X (a s) s).totalDegree_le

private theorem seven_not_mem_vars_linPoly {a : Fin 8 → K} (h7 : a 7 = 0) :
    (7 : Fin 8) ∉ (linPoly a).vars := by
  intro h
  obtain ⟨s, _, hs⟩ := mem_biUnion.mp ((vars_sum_subset _ _) h)
  by_cases hs7 : s = 7
  · subst s
    simp [h7] at hs
  · have hs' := (vars_mul (C (a s)) (X s)) hs
    exact hs7 (by simpa [vars_C, vars_X, eq_comm] using hs')

private theorem polyMA_cubPoly (f : Finset (Fin 8) → K) :
    PolyMA (HomRedVertexCub.cubPoly f) := by
  intro v
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ v _).trans (HomRedDecl.polyMA_mono (K := K) S v)

/-- Exact generic agreement for unrestricted linear vertex content. -/
theorem genericAgree_vertexLin_iff [Infinite K] {a : Fin 8 → K} (h7 : a 7 = 0) :
    GenericAgree (evalP (HomRedVertex.vertexLin a)) ↔ baseFace (linPoly a) ≠ 0 := by
  rw [HomRedVertex.vertexLin, mul_comm]
  exact genericAgree_mul_X_seven_iff (seven_not_mem_vars_linPoly h7) (polyMA_linPoly a)

/-- Exact generic agreement for quadratic vertex content. -/
theorem genericAgree_vertexQuad_iff [Infinite K] {q : Fin 8 → Fin 8 → K}
    (h7 : ∀ s, q s 7 = 0) :
    GenericAgree (evalP (HomRedQuadPull.vertexQuad q)) ↔
      baseFace (HomRedQuadPull.quadPoly q) ≠ 0 := by
  rw [HomRedQuadPull.vertexQuad, mul_comm]
  exact genericAgree_mul_X_seven_iff
    (fun h ↦ (show (7 : Fin 8) ∉ ({7}ᶜ : Finset (Fin 8)) by simp)
      (HomRedQuadPull.vars_quadPoly_subset h7 h)) (polyMA_quadPoly q)

/-- Exact generic agreement for cubic vertex content. -/
theorem genericAgree_vertexCub_iff [Infinite K] (f : Finset (Fin 8) → K) :
    GenericAgree (evalP (HomRedVertexCub.vertexCub f)) ↔
      baseFace (HomRedVertexCub.cubPoly f) ≠ 0 := by
  rw [HomRedVertexCub.vertexCub, mul_comm]
  exact genericAgree_mul_X_seven_iff
    (fun h ↦ (show (7 : Fin 8) ∉ ({7}ᶜ : Finset (Fin 8)) by simp)
      (HomRedVertexCub.vars_cubPoly_subset f h)) (polyMA_cubPoly f)

/-- Every member of the finite vertex-content cover satisfies generic agreement. -/
theorem genericAgree_of_vertexContentNF [Infinite K] {d : ℕ}
    {P : MvPolynomial (Fin 8) K} (h : VertexContentNF d P) : GenericAgree (evalP P) := by
  rcases h with ⟨_, c, hc, rfl⟩ | ⟨_, a, h7, _, hB, rfl⟩ |
    ⟨_, q, hq, hB, rfl⟩ | ⟨_, f, _, hB, rfl⟩ | ⟨_, f, _, hf, rfl⟩
  · apply (genericAgree_mul_X_seven_iff (by simp) (fun v ↦ by simp)).mpr
    simpa [baseFace] using hc
  · exact (genericAgree_vertexLin_iff h7).mpr hB
  · exact (genericAgree_vertexQuad_iff hq.2.2.1).mpr hB
  · exact (genericAgree_vertexCub_iff f).mpr hB
  · exact (HomRedVertexQuart.genericAgree_vertexQuart_iff f).mpr hf

/-- Generic agreement is exactly membership in the finite cover, for arbitrary homogeneous
multiaffine content independent of the vertex. -/
theorem genericAgree_iff_vertexContentNF [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {d : ℕ} (hh : A.IsHomogeneous d) :
    GenericAgree (evalP (A * X 7)) ↔ VertexContentNF d (A * X 7) :=
  ⟨vertex_content_cover hA h7 hh, genericAgree_of_vertexContentNF⟩

end

end IntegrableSystems.CubeType.HomRedVertexCover
