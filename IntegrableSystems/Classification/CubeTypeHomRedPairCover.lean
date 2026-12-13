module

public import IntegrableSystems.Classification.CubeTypeHomRedEdgeCover
public import IntegrableSystems.Classification.CubeTypeHomRedSqPullInv
public import IntegrableSystems.Classification.CubeTypeHomRedSqMonoTop

/-!
# Exhaustive homogeneous content cover for a face pairing

Arbitrary homogeneous multiaffine content off a face pairing has degrees zero through four.
The five existing shapes retain the exact exclusion of scalar multiples of the mirror pairing.
This covers the content of the pairing branch of Q18, not its full declared quotient or O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedPairCover

open Function Finset MvPolynomial
open Multiaffine (squarefreeExponent)
open HomRedVertexCover HomRedSqPull HomRedSqQuad HomRedSqMono

noncomputable section

variable {K : Type*} [Field K]

private theorem card_compl_sqFace (i : Fin 9) : (sqFace i)ᶜ.card = 4 := by
  fin_cases i <;> decide

private theorem seven_mem_sqFace (i : Fin 9) : (7 : Fin 8) ∈ sqFace i := by
  fin_cases i <;> decide

/-- The support of a nonzero face pairing is precisely its named square. -/
theorem vars_homFace_eq_sqFace {l : K} (hl : l ≠ 0) (i : Fin 9) :
    (homFace l i).vars = sqFace i := by
  rw [vars_homFace hl]
  fin_cases i <;> decide

/-- A content disjoint from the face pairing is supported on the complementary square. -/
theorem vars_subset_compl_sqFace {A : MvPolynomial (Fin 8) K} {l : K} (hl : l ≠ 0)
    {i : Fin 9} (hdis : ∀ s ∈ (homFace l i).vars, s ∉ A.vars) : A.vars ⊆ (sqFace i)ᶜ := by
  intro s hs
  exact mem_compl.mpr fun h ↦ hdis s (by rwa [vars_homFace_eq_sqFace hl]) hs

/-- Nonzero homogeneous multiaffine content off a square has degree at most four. -/
theorem content_degree_le_four {A : MvPolynomial (Fin 8) K} {i : Fin 9}
    (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) (h0 : A ≠ 0) {d : ℕ}
    (hh : A.IsHomogeneous d) : d ≤ 4 := by
  by_contra hd
  apply h0
  rw [eq_sum_powersetCard hA hU hh, powersetCard_eq_empty.mpr
    (by rw [card_compl_sqFace]; omega), sum_empty]

private theorem coeff_zero_of_mem {A : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hs : s ∉ A.vars) {S : Finset (Fin 8)} (hS : s ∈ S) : A.coeff (squarefreeExponent S) = 0 := by
  exact Classical.byContradiction fun h ↦ hs ((mem_vars_iff_mem_support s).mpr
    ⟨_, mem_support_iff.mpr h, by rw [Multiaffine.squarefreeExponent_support]; exact hS⟩)

private theorem coeff_single_zero {A : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hs : s ∉ A.vars) : A.coeff (Finsupp.single s 1) = 0 := by
  exact Classical.byContradiction fun h ↦ hs ((mem_vars_iff_mem_support s).mpr
    ⟨_, mem_support_iff.mpr h, by simp⟩)

private theorem linear_data {A : MvPolynomial (Fin 8) K} {l : K} (hl : l ≠ 0) {i : Fin 9}
    (hU : A.vars ⊆ (sqFace i)ᶜ) (h0 : A ≠ 0) (hh : A.IsHomogeneous 1) :
    SqLData l i (fun s ↦ A.coeff (Finsupp.single s 1)) := by
  refine ⟨hl, fun s hs ↦ coeff_single_zero (fun hm ↦ mem_compl.mp (hU hm) hs), ?_⟩
  exact fun hz ↦ h0 (by rw [eq_linPoly_of_isHomogeneous_one hh, hz]; simp [linPoly])

private theorem quadratic_data {A : MvPolynomial (Fin 8) K} {l : K} (hl : l ≠ 0) {i : Fin 9}
    (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) (h0 : A ≠ 0) (hh : A.IsHomogeneous 2) :
    SqQData l i (quadraticCoefficients A) := by
  have h7 : (7 : Fin 8) ∉ A.vars := fun hs ↦ mem_compl.mp (hU hs) (seven_mem_sqFace i)
  obtain ⟨hsym, hdiag, _, hn⟩ := quadraticCoefficients_data hA h7 hh h0
  refine ⟨hl, hsym, hdiag, ?_, hn⟩
  intro s t hst
  have hs : s ∉ A.vars → quadraticCoefficients A s t = 0 := fun hs ↦ by
    simp [quadraticCoefficients, coeff_zero_of_mem hs (show s ∈ {s, t} by simp)]
  have ht : t ∉ A.vars → quadraticCoefficients A s t = 0 := fun ht ↦ by
    simp [quadraticCoefficients, coeff_zero_of_mem ht (show t ∈ {s, t} by simp)]
  exact ⟨fun hm ↦ hst (hs (fun hv ↦ mem_compl.mp (hU hv) hm)),
    fun hm ↦ hst (ht (fun hv ↦ mem_compl.mp (hU hv) hm))⟩

private theorem faceRecip_homFace (l : K) (i : Fin 9) :
    faceRecip (sqFace i) (homFace l i) = homFaceStar l i := by
  have hf : faceRecip (sqFace i) (homFace l i) =
      HomRedFactor.facePull (sqFace i) (fun _ ↦ (0, 1, 1, 0)) (homFace l i) := by
    simp [faceRecip, HomRedFactor.facePull, Multiaffine.recover]
  rw [hf, facePull_homFace_d0]
  simp

private theorem homFaceStar_eq {l : K} (hl : l ≠ 0) (i : Fin 9) :
    homFaceStar l i = C l * homFace l⁻¹ i := by
  have h1 : homFaceStar l i = X (sqV i) * X (sqW i) + C l * X (sqU i) * X 7 := by
    fin_cases i <;> rfl
  have h2 : homFace l⁻¹ i = X (sqU i) * X 7 + C l⁻¹ * X (sqV i) * X (sqW i) := by
    fin_cases i <;> rfl
  rw [h1, h2, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hl, C_1]
  ring

/-- The reciprocal low-degree content reconstructs the high-degree pairing product. -/
theorem pair_product_eq_reciprocal {A : MvPolynomial (Fin 8) K} {l : K} (hl : l ≠ 0)
    {i : Fin 9} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) :
    A * homFace l i = C l * cubePull
      (faceRecip (sqFace i)ᶜ A * homFace l⁻¹ i) (fun _ ↦ (0, 1, 1, 0)) := by
  have hu : (sqFace i)ᶜ ∪ sqFace i = univ := by rw [union_comm, union_compl]
  rw [cubePull_inversion_eq_faceRecip, ← hu,
    faceRecip_mul_of_disjoint disjoint_compl_left (vars_faceRecip_subset _ A)
      (vars_homFace_subset l⁻¹ i), faceRecip_faceRecip hA hU,
    faceRecip_homFace, homFaceStar_eq (inv_ne_zero hl), inv_inv]
  have hc : (C l : MvPolynomial (Fin 8) K) * C l⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hl, C_1]
  calc
    A * homFace l i = A * ((C l * C l⁻¹) * homFace l i) := by rw [hc, one_mul]
    _ = _ := by ring

/-- Five literal pairing-content families, indexed by content degree. -/
def PairContentShape (l : K) (i : Fin 9) (d : ℕ) (P : MvPolynomial (Fin 8) K) : Prop :=
  (d = 0 ∧ ∃ c : K, c ≠ 0 ∧ P = C c * homFace l i) ∨
  (d = 1 ∧ ∃ a : Fin 8 → K, SqLData l i a ∧ P = sqLin l i a) ∨
  (d = 2 ∧ ∃ q : Fin 8 → Fin 8 → K, SqQData l i q ∧ P = sqQuad l i q) ∨
  (d = 3 ∧ ∃ a : Fin 8 → K, SqLData l⁻¹ i a ∧ P = C l * antiSq l⁻¹ i a) ∨
  (d = 4 ∧ ∃ c : K, c ≠ 0 ∧ P = C c * sqMono l i (sqFace i)ᶜ)

/-- Every nonzero homogeneous multiaffine content off a face pairing belongs to one of the
five existing families, without restrictions on its factorization. -/
theorem pair_content_shape {A : MvPolynomial (Fin 8) K} {l : K} (hl : l ≠ 0)
    {i : Fin 9} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) (h0 : A ≠ 0) {d : ℕ}
    (hh : A.IsHomogeneous d) : PairContentShape l i d (A * homFace l i) := by
  have hd := content_degree_le_four hA hU h0 hh
  interval_cases d
  case «0» =>
    have hC : A = C (A.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr hh)
    exact Or.inl ⟨rfl, A.coeff 0, fun hz ↦ h0 (by rw [hC, hz, C_0]),
      by conv_lhs => rw [hC]⟩
  case «1» =>
    refine Or.inr (Or.inl ⟨rfl, _, linear_data hl hU h0 hh, ?_⟩)
    rw [sqLin, ← eq_linPoly_of_isHomogeneous_one hh, mul_comm]
  case «2» =>
    refine Or.inr (Or.inr (Or.inl ⟨rfl, _, quadratic_data hl hA hU h0 hh, ?_⟩))
    rw [sqQuad, ← eq_quadPoly_of_isHomogeneous hA hh, mul_comm]
  case «3» =>
    let B := faceRecip (sqFace i)ᶜ A
    have hBMA : PolyMA B := polyMA_faceRecip _ A
    have hBU : B.vars ⊆ (sqFace i)ᶜ := vars_faceRecip_subset _ A
    have hB0 : B ≠ 0 := by
      intro hz
      have hi := faceRecip_faceRecip hA hU
      change faceRecip (sqFace i)ᶜ B = A at hi
      exact h0 (by simpa [hz, faceRecip, Multiaffine.recover] using hi.symm)
    have hBh : B.IsHomogeneous 1 := by
      simpa only [card_compl_sqFace] using HomRedEdgeCover.isHomogeneous_faceRecip hh (sqFace i)ᶜ
    have ha := linear_data (inv_ne_zero hl) hBU hB0 hBh
    have hLow : B * homFace l⁻¹ i = sqLin l⁻¹ i (fun s ↦ B.coeff (Finsupp.single s 1)) := by
      rw [sqLin, ← eq_linPoly_of_isHomogeneous_one hBh, mul_comm]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, ha, ?_⟩)))
    rw [pair_product_eq_reciprocal hl hA hU, hLow, cubePull_sqLin_anti l⁻¹ i ha.2.1]
    simp
  case «4» =>
    obtain ⟨c, hc, hC⟩ : ∃ c : K, c ≠ 0 ∧ A = C c * ∏ s ∈ (sqFace i)ᶜ, X s := by
      have hC : A = C (A.coeff (squarefreeExponent (sqFace i)ᶜ)) * ∏ s ∈ (sqFace i)ᶜ, X s := by
        conv_lhs => rw [eq_sum_powersetCard hA hU hh]
        rw [← card_compl_sqFace i, powersetCard_self, sum_singleton]
      exact ⟨_, fun hz ↦ h0 (by rw [hC, hz, C_0, zero_mul]), hC⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, c, hc, ?_⟩)))
    rw [hC, sqMono]
    ring

/-- Exact regularity of pairing content, with multi-affinity derived from disjoint support. -/
theorem genericAgree_pair_product_iff [Infinite K] {A : MvPolynomial (Fin 8) K}
    {l : K} (hl : l ≠ 0) {i : Fin 9} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ)
    {d : ℕ} (hh : A.IsHomogeneous d) :
    GenericAgree (evalP (A * homFace l i)) ↔ ∀ c : K, A ≠ C c * compPair l i := by
  have hdis : ∀ s ∈ (homFace l i).vars, s ∉ A.vars :=
    fun s hs hm ↦ mem_compl.mp (hU hm) (vars_homFace_subset l i hs)
  have hP : PolyMA (A * homFace l i) := by
    by_cases hz : A = 0
    · simp [hz, PolyMA]
    · exact (polyMA_mul_homFace_iff hl i hz).mpr ⟨hA, hdis⟩
  exact genericAgree_mul_homFace_iff_compPair hl i hh hdis hP

/-- Five pairing-content shapes with the exact mirror-pairing exclusion. -/
def PairContentNF (l : K) (i : Fin 9) (d : ℕ) (A : MvPolynomial (Fin 8) K) : Prop :=
  PairContentShape l i d (A * homFace l i) ∧ ∀ c : K, A ≠ C c * compPair l i

/-- Exhaustive pairing-content cover with the degree bound and exact regularity. -/
theorem pair_content_cover [Infinite K] {A : MvPolynomial (Fin 8) K} {l : K} (hl : l ≠ 0)
    {i : Fin 9} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ) {d : ℕ}
    (hh : A.IsHomogeneous d) (hG : GenericAgree (evalP (A * homFace l i))) :
    d ≤ 4 ∧ PairContentNF l i d A := by
  have hr := (genericAgree_pair_product_iff hl hA hU hh).mp hG
  have h0 : A ≠ 0 := by simpa using hr 0
  exact ⟨content_degree_le_four hA hU h0 hh, pair_content_shape hl hA hU h0 hh, hr⟩

/-- Generic agreement is exactly the five-family pairing cover with mirror content excluded. -/
theorem genericAgree_iff_pairContentNF [Infinite K] {A : MvPolynomial (Fin 8) K}
    {l : K} (hl : l ≠ 0) {i : Fin 9} (hA : PolyMA A) (hU : A.vars ⊆ (sqFace i)ᶜ)
    {d : ℕ} (hh : A.IsHomogeneous d) :
    GenericAgree (evalP (A * homFace l i)) ↔ PairContentNF l i d A :=
  ⟨fun hG ↦ (pair_content_cover hl hA hU hh hG).2,
    fun h ↦ (genericAgree_pair_product_iff hl hA hU hh).mpr h.2⟩

/-- The complete `HomRedPair` branch enters the finite cover after absorbing its nonzero
kernel scalar into the content. No additional support or factorization assumption is needed. -/
theorem cover_of_homRedPair [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {m : ℕ} (h : HomRedPair m P) :
    ∃ (A : MvPolynomial (Fin 8) K) (l : K) (i : Fin 9), l ≠ 0 ∧ m - 2 ≤ 4 ∧
      PairContentNF l i (m - 2) A ∧ P = A * homFace l i := by
  have hG := genericAgree_of_homRedPair hP h
  obtain ⟨A, κ, l, i, hκ, hl, hh, hdis, hreg, rfl⟩ := h
  have hA0 : A ≠ 0 := by simpa using hreg 0
  have hB0 : C κ * A ≠ 0 := mul_ne_zero (by simpa using hκ) hA0
  have hE : A * (C κ * homFace l i) = (C κ * A) * homFace l i := by ring
  have hBMA : PolyMA (C κ * A) :=
    ((polyMA_mul_homFace_iff hl i hB0).mp (by rw [← hE]; exact hP)).1
  have hBU : (C κ * A).vars ⊆ (sqFace i)ᶜ := by
    rw [vars_C_mul κ hκ]
    exact vars_subset_compl_sqFace hl hdis
  obtain ⟨hd, hNF⟩ := pair_content_cover hl hBMA hBU (hh.C_mul κ) (by rw [← hE]; exact hG)
  exact ⟨C κ * A, l, i, hl, hd, hNF, hE⟩

end

end IntegrableSystems.CubeType.HomRedPairCover
