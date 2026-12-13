module

public import IntegrableSystems.Classification.CubeTypeO2ListGA
public import IntegrableSystems.Classification.CubeTypeMixedDilationPole

/-!
# Pole-richness of the binomial and product members of the expected O2 list

Notes `docs/conjectures/o2-mixed-content-cover.md` §11.

* `poleRich_binomialPoly`: the seven GA quartic binomials `X_A − κ X_B` (`κ ≠ 0`) are pole-rich
  for every `κ` (dilation; on data with nonzero entries the solved values are nonzero monomial
  ratios).
* `poleRich_prodModel`: `∏_v X_v − κ` (`κ ≠ 0`) is pole-rich for every `κ` (constant data
  `x_I = t`, values `t`, `κ/t⁷`, `t¹⁷/κ²`; avoid finitely many roots).
* `genericAgree_cubePull_binomialPoly`, `genericAgree_cubePull_prodPoly`: every common Möbius
  image (and nonzero multiple) of these rules is in `ExpectedList`, hence GA.

Not claimed: the other families, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListPoleRich

open Function Finset MvPolynomial
open O2MainConditional O2ListGA MixedTwistedOrbit MixedTwistedPole MixedDilationPole
open QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-! ## Binomials -/

private theorem eval_binomial_scale (i : Fin 35) (κ t : K) (f : Fin 8 → K) :
    evalP (binomialPoly i κ) (fun s ↦ t * f s) = t ^ (3 + 1) * evalP (binomialPoly i κ) f := by
  have h1 := (support_complement i).1
  have h2 : (complement i).card = 4 := by
    rw [(support_complement i).2.2, card_compl, h1]; rfl
  simp only [evalP, binomialPoly, map_sub, map_prod, map_mul, eval_X, eval_C, prod_mul_distrib,
    prod_const, h1, h2]
  ring

/-- **The seven GA binomials are pole-rich** (characteristic `0`, `κ ≠ 0`). -/
theorem poleRich_binomialPoly [CharZero K] {i : Fin 35} (hi : i ∈ agreeingIndices) {κ : K}
    (hκ : κ ≠ 0) : PoleRich (evalP (binomialPoly i κ)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set H := evalP (binomialPoly i κ) with hHdef
  have hMA : MultiAffine H := multiAffine_evalP (polyMA_binomialPoly i κ)
  have hhom : ∀ (t : K) (f : Fin 8 → K), H (fun s ↦ t * f s) = t ^ (3 + 1) * H f :=
    fun t f ↦ eval_binomial_scale i κ t f
  have hsne : ∀ F : Fin 8 → K, (∀ s, s ≠ 7 → F s ≠ 0) → slope H F ≠ 0 → solve H F ≠ 0 := by
    intro F hF hs
    have h7 : (7 : Fin 8) ∈ support i := (support_complement i).2.1
    have hc : (complement i) = (support i)ᶜ := (support_complement i).2.2
    have hq : H (update F 7 0) = -(κ * ∏ j ∈ complement i, F j) := by
      simp only [hHdef, evalP, binomialPoly, map_sub, map_prod, map_mul, eval_X, eval_C]
      rw [prod_eq_zero h7 (by simp), zero_sub]
      congr 2
      refine prod_congr rfl fun j hj ↦ ?_
      have : j ≠ 7 := fun h ↦ by rw [hc] at hj; exact (mem_compl.mp hj) (h ▸ h7)
      simp [update_of_ne this]
    have hp : (∏ j ∈ complement i, F j) ≠ 0 := prod_ne_zero_iff.mpr fun j hj ↦ hF j (fun h ↦ by
      rw [hc] at hj; exact (mem_compl.mp hj) (h ▸ h7))
    rw [solve, hq, neg_neg]
    exact div_ne_zero (mul_ne_zero hκ hp) hs
  have hG : GenericAgree (fun f ↦ evalP (1 : MvPolynomial (Fin 8) K) f * H f) := by
    have e : (fun f ↦ evalP (1 : MvPolynomial (Fin 8) K) f * H f) = H := by
      funext f; simp [evalP]
    rw [e]; exact (genericAgree_binomialPoly_iff i hκ).mpr hi
  have h := poleRich_mul_of_dilation (B := 1) (fun f y ↦ by simp [evalP])
    (fun F t ht ↦ solve_scale_of_hom hMA hhom F ht)
    (fun F t ht hs ↦ by rw [slope_scale_of_hom hMA hhom F ht]; exact mul_ne_zero (pow_ne_zero _ ht) hs)
    hsne hG
  have e : (fun f ↦ evalP (1 : MvPolynomial (Fin 8) K) f * H f) = H := by
    funext f; simp [evalP]
  rwa [e] at h

/-- **Every common Möbius image of a GA binomial is GA.** -/
theorem genericAgree_cubePull_binomialPoly [CharZero K] {i : Fin 35} (hi : i ∈ agreeingIndices)
    {κ : K} (hκ : κ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    GenericAgree (evalP (C c * cubePull (binomialPoly i κ) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inr (Or.inl ⟨i, hi, κ, hκ, rfl⟩))) (polyMA_binomialPoly i κ)
    (poleRich_binomialPoly hi hκ) hg hc)

/-! ## The product rule -/

/-- Constant data. -/
def constData (t : K) : Initial K := ⟨t, t, t, t, t, t, t, t, t, t, t⟩

private theorem constData_allNonzero {t : K} (ht : t ≠ 0) : (constData t).AllNonzero := by
  simp [constData, Initial.AllNonzero, ht]

private theorem prod_poleValues {κ : K} (hκ : κ ≠ 0) {t : K} (ht : t ≠ 0) :
    ∀ x ∈ (constData t).poleValues (prodModel κ), x = t ∨ x = κ / t ^ 7 ∨ x = t ^ 17 / κ ^ 2 := by
  have hv := constData_allNonzero ht
  have hag := prodModel_agree hκ hv
  have htop : (constData t).top₁ (prodModel κ) = t ^ 17 / κ ^ 2 := by
    rw [prodModel_top₁ hκ hv]; simp [constData]; ring
  have hlow : ∀ x ∈ [(constData t).x₁₂₃ (prodModel κ), (constData t).x₁₂₄ (prodModel κ),
      (constData t).x₁₃₄ (prodModel κ), (constData t).x₂₃₄ (prodModel κ)], x = κ / t ^ 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) <;>
      simp only [Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, prodModel_solve,
        constData] <;> ring
  intro x hx
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  have hl : ∀ y, y = (constData t).x₁₂₃ (prodModel κ) ∨ y = (constData t).x₁₂₄ (prodModel κ) ∨
      y = (constData t).x₁₃₄ (prodModel κ) ∨ y = (constData t).x₂₃₄ (prodModel κ) →
      y = κ / t ^ 7 := fun y hy ↦ hlow y (by
    rcases hy with rfl | rfl | rfl | rfl <;> simp)
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inl (by simpa [constData] using h)
  · exact Or.inr (Or.inl (hl x (Or.inl h)))
  · exact Or.inr (Or.inl (hl x (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inl (hl x (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inl (hl x (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inr (h.trans htop))
  · exact Or.inr (Or.inr (h.trans (hag.1.symm.trans htop)))
  · exact Or.inr (Or.inr (h.trans (hag.2.1.symm.trans htop)))
  · exact Or.inr (Or.inr (h.trans (hag.2.2.symm.trans htop)))

/-- **`∏_v X_v − κ` is pole-rich** (any infinite field, `κ ≠ 0`). -/
theorem poleRich_prodModel [Infinite K] {κ : K} (hκ : κ ≠ 0) : PoleRich (prodModel κ) := by
  classical
  intro S
  -- bad values of `t`: `0`, `S`, roots of `s t⁷ = κ` and of `t¹⁷ = s κ²`
  let p₁ : K → Polynomial K := fun s ↦ Polynomial.C s * Polynomial.X ^ 7 - Polynomial.C κ
  let p₂ : K → Polynomial K := fun s ↦ Polynomial.X ^ 17 - Polynomial.C (s * κ ^ 2)
  have hp₁ : ∀ s, p₁ s ≠ 0 := fun s h ↦ by
    have := congrArg (Polynomial.eval 0) h
    simp [p₁, hκ] at this
  have hp₂ : ∀ s, p₂ s ≠ 0 := fun s h ↦ by
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow_sub_C] at this
    simp at this
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (insert (0 : K) (S ∪ S.biUnion (fun s ↦ (p₁ s).roots.toFinset) ∪
      S.biUnion (fun s ↦ (p₂ s).roots.toFinset)))
  have ht0 : t ≠ 0 := fun h ↦ ht (mem_insert.mpr (Or.inl h))
  have hS : t ∉ S := fun h ↦ ht (mem_insert.mpr (Or.inr (mem_union_left _ (mem_union_left _ h))))
  have h1 : ∀ s ∈ S, κ / t ^ 7 ≠ s := fun s hs he ↦ by
    apply ht
    refine mem_insert.mpr (Or.inr (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨s, hs, ?_⟩))))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hp₁ s)]
    simp only [p₁, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← he]; field_simp; ring
  have h2 : ∀ s ∈ S, t ^ 17 / κ ^ 2 ≠ s := fun s hs he ↦ by
    apply ht
    refine mem_insert.mpr (Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨s, hs, ?_⟩)))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hp₂ s)]
    simp only [p₂, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← he]; field_simp; ring
  refine ⟨constData t, (prodModel_regular_iff κ _).2 ⟨hκ, constData_allNonzero ht0⟩,
    fun x hx hxS ↦ ?_⟩
  rcases prod_poleValues hκ ht0 x hx with rfl | rfl | rfl
  · exact hS hxS
  · exact h1 _ hxS rfl
  · exact h2 _ hxS rfl

/-- **Every common Möbius image of `∏_v X_v − κ` is GA.** -/
theorem genericAgree_cubePull_prodPoly [CharZero K] {κ : K} (hκ : κ ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    GenericAgree (evalP (C c * cubePull (prodPoly κ) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hMA : PolyMA (prodPoly κ) := by
    intro v
    unfold prodPoly
    refine (degreeOf_sub_le v _ _).trans (max_le ?_ (by simp [degreeOf_C]))
    refine (degreeOf_prod_le v univ (fun j ↦ (X j : MvPolynomial (Fin 8) K))).trans ?_
    simp [degreeOf_X]
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, rfl⟩))))) hMA
    (by rw [evalP_prodPoly]; exact poleRich_prodModel hκ) hg hc)

end

end IntegrableSystems.CubeType.O2ListPoleRich
