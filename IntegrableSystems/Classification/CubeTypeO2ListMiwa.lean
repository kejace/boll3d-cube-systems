module

public import IntegrableSystems.Classification.CubeTypeO2ListLattice

/-!
# The Miwa members of the expected O2 list are pole-rich

Notes `docs/conjectures/o2-mixed-content-cover.md` §12.

* `poleRich_miwaPoly`: `s₀ X₀X₇ + b (X₁X₆ − X₂X₅ + X₃X₄)` (`s₀, b ≠ 0`, the Miwa form with any
  ratio) is pole-rich: the all-ones datum is regular with values `1`, `−b/s₀`, `b²/s₀²`.
* `poleRich_u0Transl_miwa`: so are all its common translates (the Miwa branch of `U0QuadNF`).
* `genericAgree_cubePull_miwa`: every common Möbius image of a translated Miwa form is GA.

Not claimed: linear rank-one, edge quadrics, affine rules, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListMiwa

open Function Finset MvPolynomial
open O2MainConditional O2ListGA MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- The Miwa form with ratio `s₀ : b`. -/
def miwaPoly (s₀ b : K) : MvPolynomial (Fin 8) K :=
  C s₀ * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4

theorem evalP_miwaPoly (s₀ b : K) (f : Fin 8 → K) :
    evalP (miwaPoly s₀ b) f = s₀ * f 0 * f 7 + b * f 1 * f 6 - b * f 2 * f 5 + b * f 3 * f 4 := by
  simp [evalP, miwaPoly]

theorem multiAffine_miwaPoly (s₀ b : K) : MultiAffine (evalP (miwaPoly s₀ b)) := by
  intro f i y
  simp only [evalP_miwaPoly]
  fin_cases i <;> simp [update] <;> ring

/-- The all-ones datum. -/
def onesData : Initial K := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

private theorem miwa_good {s₀ b : K} (hs : s₀ ≠ 0) (hb : b ≠ 0) :
    (onesData (K := K)).EightSlopeRegular (evalP (miwaPoly s₀ b)) ∧
      ∀ x ∈ (onesData (K := K)).poleValues (evalP (miwaPoly s₀ b)), x ≠ 0 := by
  have e := evalP_miwaPoly (K := K) s₀ b
  constructor
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, onesData, slope, solve, e, face,
      Function.update, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄]
    norm_num [hs]
  · intro x hx
    simp only [Initial.poleValues, onesData, Initial.top₁, Initial.top₂, Initial.top₃,
      Initial.top₄, slope, solve, e, face, Function.update, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.x₂₃₄, List.mem_cons, List.not_mem_nil, or_false] at hx
    norm_num at hx
    rcases hx with rfl | rfl | rfl
    · exact one_ne_zero
    · exact div_ne_zero (neg_ne_zero.mpr hb) hs
    · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hb (div_ne_zero (neg_ne_zero.mpr hb) hs))) hs

theorem poleRich_miwaPoly [CharZero K] {s₀ b : K} (hs : s₀ ≠ 0) (hb : b ≠ 0) :
    PoleRich (evalP (miwaPoly s₀ b)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hhom : ∀ (t : K) (f : Fin 8 → K),
      evalP (miwaPoly s₀ b) (fun s ↦ t * f s) = t ^ (1 + 1) * evalP (miwaPoly s₀ b) f :=
    fun t f ↦ by rw [evalP_miwaPoly, evalP_miwaPoly]; ring
  have hg := miwa_good (K := K) hs hb
  exact poleRich_of_hom (z := fun _ ↦ 1) (multiAffine_miwaPoly s₀ b) hhom
    hg.1 hg.2

theorem polyMA_miwaPoly [Infinite K] (s₀ b : K) : PolyMA (miwaPoly s₀ b) := by
  obtain ⟨P, hP, he⟩ := exists_polyMA_evalP_of_multiAffine (multiAffine_miwaPoly (K := K) s₀ b)
  have : P = miwaPoly s₀ b := MvPolynomial.funext fun x ↦ congrFun he x
  exact this ▸ hP

/-- **Translated Miwa forms are pole-rich.** -/
theorem poleRich_u0Transl_miwa [CharZero K] {s₀ b : K} (hs : s₀ ≠ 0) (hb : b ≠ 0) (t : K) :
    PoleRich (evalP (u0Transl t (miwaPoly s₀ b))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hMA := polyMA_miwaPoly (K := K) s₀ b
  rw [u0Transl_eq_cubePull hMA]
  exact (declared_cubePull_of_poleRich hMA (poleRich_miwaPoly hs hb)
    (g := (1, t, 0, 1)) (by simp [gdet])).2

/-- **Every common Möbius image of a translated Miwa member of the expected list is GA.** -/
theorem genericAgree_cubePull_miwa [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hMA : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hnf : U0QuadNF R) {s₀ b t : K} (hs : s₀ ≠ 0) (hb : b ≠ 0)
    (hR : R = u0Transl t (miwaPoly s₀ b)) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (ha : a ≠ 0) : GenericAgree (evalP (C a * cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inl ⟨hirr, hMA, hd, hv, hnf⟩) hMA (hR ▸ poleRich_u0Transl_miwa hs hb t) hg ha)

end

end IntegrableSystems.CubeType.O2ListMiwa
