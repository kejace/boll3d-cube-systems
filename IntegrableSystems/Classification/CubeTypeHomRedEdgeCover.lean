module

public import IntegrableSystems.Classification.CubeTypeHomRedVertexCover
public import IntegrableSystems.Classification.CubeTypeHomRedEdgeCubClosure
public import IntegrableSystems.Classification.CubeTypeHomRedEdgeRecip
public import IntegrableSystems.Classification.CubeTypeHomRedEdgeBare
public import IntegrableSystems.Classification.CubeTypeHomogeneousReciprocalEquiv

/-!
# Homogeneous content cover for a nonzero top-edge kernel

The content is arbitrary and may be reducible. Its six available variables give degrees zero
through six, with degrees four through six represented by the existing reciprocal edge families.
This is one content branch of Q18; it does not assert the full declared quotient or O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedEdgeCover

open Function Finset MvPolynomial
open Multiaffine (squarefreeExponent)
open HomRedVertexCover HomRedEdgeBare HomRedLinPull HomRedEdgeQuad HomRedEdgeCub
open HomRedVertexCub (cubSets cubPoly CubData)
open HomRedEdgeCubStrat (ECStrat)
open HomRedEdgeCubExc (ECExc ecData_or_ecStrat_or_ecExc)

noncomputable section

variable {K : Type*} [Field K]

private theorem ne_seven {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem vars_subset_edge_compl {A : MvPolynomial (Fin 8) K} {e : Fin 8}
    (he : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars) : A.vars ⊆ ({e, 7}ᶜ : Finset (Fin 8)) := by
  intro s hs
  simp only [mem_compl, mem_insert, mem_singleton, not_or]
  exact ⟨ne_of_mem_of_not_mem hs he, ne_of_mem_of_not_mem hs h7⟩

/-- Nonzero homogeneous multiaffine content off an edge has degree at most six. -/
theorem content_degree_le_six {A : MvPolynomial (Fin 8) K} {e : Fin 8}
    (he7 : e ≠ 7) (hA : PolyMA A) (he : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars)
    (h0 : A ≠ 0) {d : ℕ} (hh : A.IsHomogeneous d) : d ≤ 6 := by
  by_contra hd
  have hc : ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by rw [card_compl, card_pair he7]; rfl
  apply h0
  rw [eq_sum_powersetCard hA (vars_subset_edge_compl he h7) hh,
    powersetCard_eq_empty.mpr (by omega), sum_empty]

private theorem squarefree_degree (S : Finset (Fin 8)) : (squarefreeExponent S).degree = S.card := by
  simp [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support,
    Multiaffine.squarefreeExponent_apply]

/-- Reciprocating inside a finite variable set complements the homogeneous degree. -/
theorem isHomogeneous_faceRecip {A : MvPolynomial (Fin 8) K} {d : ℕ}
    (hh : A.IsHomogeneous d) (U : Finset (Fin 8)) :
    (faceRecip U A).IsHomogeneous (U.card - d) := by
  unfold faceRecip
  refine IsHomogeneous.sum _ _ _ fun S hS ↦ ?_
  by_cases hc : Multiaffine.recover A S = 0
  · rw [hc, C_0, zero_mul]
    exact isHomogeneous_zero _ _ _
  · have hd : S.card = d := by
      by_contra hne
      exact hc (hh.coeff_eq_zero (by simpa only [squarefree_degree] using hne))
    rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]
    apply isHomogeneous_monomial
    rw [squarefree_degree, card_sdiff_of_subset (mem_powerset.mp hS), hd]

private theorem coeff_zero_of_mem {A : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hs : s ∉ A.vars) {S : Finset (Fin 8)} (hS : s ∈ S) : A.coeff (squarefreeExponent S) = 0 := by
  exact Classical.byContradiction fun h ↦ hs ((mem_vars_iff_mem_support s).mpr
    ⟨_, mem_support_iff.mpr h, by rw [Multiaffine.squarefreeExponent_support]; exact hS⟩)

private theorem coeff_single_zero {A : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hs : s ∉ A.vars) : A.coeff (Finsupp.single s 1) = 0 := by
  exact Classical.byContradiction fun h ↦ hs ((mem_vars_iff_mem_support s).mpr
    ⟨_, mem_support_iff.mpr h, by simp⟩)

private theorem linear_data {A : MvPolynomial (Fin 8) K} {e : Fin 8} {p : K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0) (heA : e ∉ A.vars)
    (h7 : (7 : Fin 8) ∉ A.vars) (h0 : A ≠ 0) (hh : A.IsHomogeneous 1) :
    LinEData e p (fun s ↦ A.coeff (Finsupp.single s 1)) := by
  refine ⟨he, hp, coeff_single_zero heA, coeff_single_zero h7, ?_⟩
  exact fun hz ↦ h0 (by rw [eq_linPoly_of_isHomogeneous_one hh, hz]; simp [linPoly])

private theorem quadratic_data {A : MvPolynomial (Fin 8) K} {e : Fin 8} {p : K}
    (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0) (hA : PolyMA A) (heA : e ∉ A.vars)
    (h7 : (7 : Fin 8) ∉ A.vars) (h0 : A ≠ 0) (hh : A.IsHomogeneous 2) :
    QuadEData e p (quadraticCoefficients A) := by
  obtain ⟨hsym, hdiag, hseven, hn⟩ := quadraticCoefficients_data hA h7 hh h0
  refine ⟨he, hp, hsym, hdiag, ?_, hseven, hn⟩
  intro s
  simp [quadraticCoefficients, coeff_zero_of_mem heA (show e ∈ {s, e} by simp)]

private theorem faceRecip_add (U : Finset (Fin 8)) (A B : MvPolynomial (Fin 8) K) :
    faceRecip U (A + B) = faceRecip U A + faceRecip U B := by
  simp [faceRecip, Multiaffine.recover, add_mul, sum_add_distrib]

private theorem faceRecip_C_mul_mono {U S : Finset (Fin 8)} (hS : S ⊆ U) (c : K) :
    faceRecip U (C c * ∏ s ∈ S, X s) = C c * ∏ s ∈ U \ S, X s := by
  simp only [faceRecip, Multiaffine.recover, Multiaffine.prod_X_eq_monomial,
    C_mul_monomial, mul_one, coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  simp [apply_ite, mem_powerset.mpr hS]

private theorem faceRecip_bareEdge {e : Fin 8} (he : e ≠ 7) (p : K) :
    faceRecip {e, 7} (bareEdge e p) = X e + C p * X 7 := by
  have hX : (X 7 : MvPolynomial (Fin 8) K) = C 1 * ∏ s ∈ ({7} : Finset (Fin 8)), X s := by simp
  rw [bareEdge, faceRecip_add, hX, faceRecip_C_mul_mono (by simp)]
  have hXp : C p * (X e : MvPolynomial (Fin 8) K) = C p * ∏ s ∈ ({e} : Finset (Fin 8)), X s := by simp
  rw [hXp, faceRecip_C_mul_mono (by simp)]
  have he' : ({e, 7} : Finset (Fin 8)) \ {e} = {7} := by
    ext s
    by_cases hs : s = e <;> simp_all
  have h7' : ({e, 7} : Finset (Fin 8)) \ {7} = {e} := by ext s; simp [he]
  simp [he', h7', add_comm]

private theorem vars_bareEdge_subset (e : Fin 8) (p : K) :
    (bareEdge e p).vars ⊆ ({e, 7} : Finset (Fin 8)) := by
  refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
  · refine (vars_mul _ _).trans (union_subset ?_ ?_) <;> simp
  · simp

/-- A high-degree edge content is recovered by inverting its reciprocal low-degree content. -/
theorem edge_product_eq_reciprocal {A : MvPolynomial (Fin 8) K} {e : Fin 8} {p : K}
    (he : e ≠ 7) (hp : p ≠ 0) (hA : PolyMA A) (heA : e ∉ A.vars)
    (h7 : (7 : Fin 8) ∉ A.vars) :
    A * bareEdge e p = C p * cubePull
      (faceRecip {e, 7}ᶜ A * bareEdge e p⁻¹) (fun _ ↦ (0, 1, 1, 0)) := by
  have hu : ({e, 7}ᶜ ∪ {e, 7} : Finset (Fin 8)) = univ := by rw [union_comm, union_compl]
  rw [cubePull_inversion_eq_faceRecip, ← hu,
    faceRecip_mul_of_disjoint disjoint_compl_left (vars_faceRecip_subset _ A)
      (vars_bareEdge_subset e p⁻¹),
    faceRecip_faceRecip hA (vars_subset_edge_compl heA h7), faceRecip_bareEdge he]
  have hk : C p * (X e + C p⁻¹ * X 7) = (bareEdge e p : MvPolynomial (Fin 8) K) := by
    rw [mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hp, C_1, one_mul]
    rfl
  rw [← hk]
  ring

/-- The seven homogeneous content shapes for a fixed top edge, retaining the existing
data predicates. Cubic content includes all three strata. -/
def EdgeContentShape (e : Fin 8) (p : K) (d : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  (d = 0 ∧ ∃ c : K, c ≠ 0 ∧ P = C c * bareEdge e p) ∨
  (d = 1 ∧ ∃ a : Fin 8 → K, LinEData e p a ∧ P = edgeLin e p a) ∨
  (d = 2 ∧ ∃ q : Fin 8 → Fin 8 → K, QuadEData e p q ∧ P = edgeQuad e p q) ∨
  (d = 3 ∧ ∃ f : Finset (Fin 8) → K, (ECData e p f ∨ ECStrat e p f ∨ ECExc e p f) ∧
    P = edgeCub e p f) ∨
  (d = 4 ∧ ∃ q : Fin 8 → Fin 8 → K, QuadEData e p⁻¹ q ∧ P = C p * antiEdgeQuad e p⁻¹ q) ∨
  (d = 5 ∧ ∃ a : Fin 8 → K, LinEData e p⁻¹ a ∧ P = C p * antiEdge e p⁻¹ a) ∨
  (d = 6 ∧ ∃ c : K, c ≠ 0 ∧ P = C c * antiBare e p⁻¹)

/-- Content degrees zero through three reconstruct the existing low edge families. -/
theorem edge_content_shape_of_le_three [CharZero K] {A : MvPolynomial (Fin 8) K}
    {e : Fin 8} {p : K} (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0)
    (hA : PolyMA A) (heA : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars) (h0 : A ≠ 0)
    {d : ℕ} (hh : A.IsHomogeneous d) (hd : d ≤ 3) : EdgeContentShape e p d (A * bareEdge e p) := by
  interval_cases d
  case «0» =>
    have hC : A = C (A.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr hh)
    exact Or.inl ⟨rfl, A.coeff 0, fun hz ↦ h0 (by rw [hC, hz, C_0]),
      by conv_lhs => rw [hC]⟩
  case «1» =>
    refine Or.inr (Or.inl ⟨rfl, _, linear_data he hp heA h7 h0 hh, ?_⟩)
    rw [edgeLin, ← eq_linPoly_of_isHomogeneous_one hh, mul_comm]
    rfl
  case «2» =>
    refine Or.inr (Or.inr (Or.inl ⟨rfl, _, quadratic_data he hp hA heA h7 h0 hh, ?_⟩))
    rw [edgeQuad, ← eq_quadPoly_of_isHomogeneous hA hh, mul_comm]
    rfl
  case «3» =>
    have hsupp : ∀ S ∈ cubSets, e ∈ S → A.coeff (squarefreeExponent S) = 0 :=
      fun S _ hS ↦ coeff_zero_of_mem heA hS
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _,
      ecData_or_ecStrat_or_ecExc he hp hsupp (cubicCoefficients_data hA h7 hh h0), ?_⟩)))
    rw [edgeCub, ← eq_cubPoly_of_isHomogeneous hA h7 hh, mul_comm]
    rfl

/-- Content degrees four through six reconstruct the existing inverse edge families. -/
theorem edge_content_shape_of_three_lt {A : MvPolynomial (Fin 8) K}
    {e : Fin 8} {p : K} (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0)
    (hA : PolyMA A) (heA : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars) (h0 : A ≠ 0)
    {d : ℕ} (hh : A.IsHomogeneous d) (hd : 3 < d) : EdgeContentShape e p d (A * bareEdge e p) := by
  have hd6 := content_degree_le_six (ne_seven he) hA heA h7 h0 hh
  let B := faceRecip ({e, 7}ᶜ : Finset (Fin 8)) A
  have hBMA : PolyMA B := polyMA_faceRecip _ A
  have hBe : e ∉ B.vars := fun hs ↦ (show e ∉ ({e, 7}ᶜ : Finset (Fin 8)) by simp)
    (vars_faceRecip_subset _ A hs)
  have hB7 : (7 : Fin 8) ∉ B.vars := fun hs ↦
    (show (7 : Fin 8) ∉ ({e, 7}ᶜ : Finset (Fin 8)) by simp) (vars_faceRecip_subset _ A hs)
  have hB0 : B ≠ 0 := by
    intro hz
    have hi := faceRecip_faceRecip hA (vars_subset_edge_compl heA h7)
    change faceRecip {e, 7}ᶜ B = A at hi
    exact h0 (by simpa [hz, faceRecip, Multiaffine.recover] using hi.symm)
  have hcard : ({e, 7}ᶜ : Finset (Fin 8)).card = 6 := by
    rw [card_compl, card_pair (ne_seven he)]; rfl
  have hBh : B.IsHomogeneous (6 - d) := by simpa only [hcard] using isHomogeneous_faceRecip hh {e, 7}ᶜ
  have hInv : A * bareEdge e p = C p * cubePull (B * bareEdge e p⁻¹) (fun _ ↦ (0, 1, 1, 0)) :=
    edge_product_eq_reciprocal (ne_seven he) hp hA heA h7
  interval_cases d
  case «4» =>
    have hq := quadratic_data he (inv_ne_zero hp) hBMA hBe hB7 hB0 hBh
    have hLow : B * bareEdge e p⁻¹ = edgeQuad e p⁻¹ (quadraticCoefficients B) := by
      rw [edgeQuad, ← eq_quadPoly_of_isHomogeneous hBMA hBh, mul_comm]
      rfl
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, hq, ?_⟩))))
    rw [hInv, hLow, ← HomRedEdgeRecip.antiEdgeQuad_eq_cubePull hq]
  case «5» =>
    have ha := linear_data he (inv_ne_zero hp) hBe hB7 hB0 hBh
    have hLow : B * bareEdge e p⁻¹ = edgeLin e p⁻¹ (fun s ↦ B.coeff (Finsupp.single s 1)) := by
      rw [edgeLin, ← eq_linPoly_of_isHomogeneous_one hBh, mul_comm]
      rfl
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, ha, ?_⟩)))))
    rw [hInv, hLow, ← HomRedEdgeRecip.antiEdge_eq_cubePull ha]
  case «6» =>
    obtain ⟨c, hc, hC⟩ : ∃ c : K, c ≠ 0 ∧ B = C c := by
      have hC : B = C (B.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
        ((totalDegree_zero_iff_isHomogeneous _).mpr hBh)
      exact ⟨B.coeff 0, fun hz ↦ hB0 (by rw [hC, hz, C_0]), hC⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, p * c, mul_ne_zero hp hc, ?_⟩)))))
    rw [hInv, hC, cubePull_C_mul, cubePull_bareEdge_anti (ne_seven he)]
    simp [mul_assoc]

/-- Every nonzero homogeneous multiaffine content off an edge lies in one of seven existing
families, with valid data and with all cubic strata retained. -/
theorem edge_content_shape [CharZero K] {A : MvPolynomial (Fin 8) K}
    {e : Fin 8} {p : K} (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0)
    (hA : PolyMA A) (heA : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars) (h0 : A ≠ 0)
    {d : ℕ} (hh : A.IsHomogeneous d) : EdgeContentShape e p d (A * bareEdge e p) := by
  by_cases hd : d ≤ 3
  · exact edge_content_shape_of_le_three he hp hA heA h7 h0 hh hd
  · exact edge_content_shape_of_three_lt he hp hA heA h7 h0 hh (by omega)

/-- Coefficient vector of the normalized edge kernel. -/
def edgeVector (e : Fin 8) (p : K) : Fin 8 → K :=
  fun s ↦ if s = e then p else if s = 7 then 1 else 0

private theorem bareEdge_eq_linPoly {e : Fin 8} (he : e ≠ 7) (p : K) :
    bareEdge e p = linPoly (edgeVector e p) := by
  fin_cases e <;> first | exact absurd rfl he | simp [bareEdge, edgeVector, linPoly, Fin.sum_univ_eight]

/-- Exact generic agreement for arbitrary multiaffine edge content: the content and all four
upper-face substitutions must be nonzero. -/
theorem genericAgree_edge_product_iff [Infinite K] {A : MvPolynomial (Fin 8) K}
    {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (p : K) (hA : PolyMA A)
    (heA : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars) :
    GenericAgree (evalP (A * bareEdge e p)) ↔
      A ≠ 0 ∧ ∀ i, prodUpper A (edgeVector e p) i ≠ 0 := by
  have hMA : PolyMA (A * linPoly (edgeVector e p)) := by
    rw [← bareEdge_eq_linPoly (ne_seven he)]
    exact HomRedFactor.polyMA_mul_of_disjoint hA (polyMA_bareEdge (ne_seven he) p)
      (vars_subset_edge_compl heA h7) (vars_bareEdge_subset e p) disjoint_compl_left
  rw [bareEdge_eq_linPoly (ne_seven he), genericAgree_mul_linPoly_iff h7 _ hMA]
  have htop : edgeVector e p 7 ≠ 0 := by simp [edgeVector, (ne_seven he).symm]
  have hrank : RankOne (edgeVector e p) := by
    rcases he with rfl | rfl | rfl <;> simp [RankOne, edgeVector]
  simp [htop, hrank]

/-- The seven valid edge-content families together with their exact nonvanishing conditions. -/
def EdgeContentNF (e : Fin 8) (p : K) (d : ℕ) (A : MvPolynomial (Fin 8) K) : Prop :=
  EdgeContentShape e p d (A * bareEdge e p) ∧ A ≠ 0 ∧ ∀ i, prodUpper A (edgeVector e p) i ≠ 0

/-- Exhaustive edge-content cover, with the bound and exact regularity conditions. There is no
irreducibility hypothesis on content; characteristic zero is used only to split the cubic strata. -/
theorem edge_content_cover [CharZero K] {A : MvPolynomial (Fin 8) K}
    {e : Fin 8} {p : K} (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0)
    (hA : PolyMA A) (heA : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars)
    {d : ℕ} (hh : A.IsHomogeneous d) (hG : GenericAgree (evalP (A * bareEdge e p))) :
    d ≤ 6 ∧ EdgeContentNF e p d A := by
  obtain ⟨h0, hu⟩ := (genericAgree_edge_product_iff he p hA heA h7).mp hG
  exact ⟨content_degree_le_six (ne_seven he) hA heA h7 h0 hh,
    edge_content_shape he hp hA heA h7 h0 hh, h0, hu⟩

/-- Generic agreement is equivalent to the seven-family edge cover with exact regularity. -/
theorem genericAgree_iff_edgeContentNF [CharZero K] {A : MvPolynomial (Fin 8) K}
    {e : Fin 8} {p : K} (he : e = 4 ∨ e = 5 ∨ e = 6) (hp : p ≠ 0)
    (hA : PolyMA A) (heA : e ∉ A.vars) (h7 : (7 : Fin 8) ∉ A.vars)
    {d : ℕ} (hh : A.IsHomogeneous d) :
    GenericAgree (evalP (A * bareEdge e p)) ↔ EdgeContentNF e p d A :=
  ⟨fun hG ↦ (edge_content_cover he hp hA heA h7 hh hG).2,
    fun h ↦ (genericAgree_edge_product_iff he p hA heA h7).mpr h.2⟩

end

end IntegrableSystems.CubeType.HomRedEdgeCover
