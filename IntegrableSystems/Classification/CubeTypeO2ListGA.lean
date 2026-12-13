module

public import IntegrableSystems.Classification.CubeTypeO2MainConditional
public import IntegrableSystems.Classification.CubeTypeMixedTwistedPole
public import IntegrableSystems.Classification.PlusClass

/-!
# Sufficiency for the expected O2 list: products, pole-rich closure, and a limit

Notes `docs/conjectures/o2-mixed-content-cover.md` §10.

* (`O2MainConditional.genericAgree_prodPoly`: `∏_v X_v − κ` is GA, now in `ExpectedBase`.)
* `not_genericAgree_cubePull_X_seven`: **GA is not invariant under arbitrary common Möbius
  maps**: `X₇` is GA, its common inversion pullback `∏_{v ≠ 7} X_v` is not. So the closure of the
  list under common Möbius images needs pole witnesses (`PoleRich`), not GA alone.
* `poleRich_of_scaling`: a function whose solves are homogeneous of degree one under dilation and
  which has one regular datum with all nineteen values nonzero is pole-rich.
* `poleRich_schwarzianBKP`: Schwarzian BKP is pole-rich (explicit datum).
* `expectedList_cubePull_of_poleRich`: every common Möbius image (and nonzero multiple) of a
  pole-rich base member lies in `ExpectedList`, hence is GA; instance
  `genericAgree_cubePull_sBKP`: every common Möbius image of Schwarzian BKP is GA.

Not claimed: pole-richness of the other base families, the level twists `sBKP^γ` as polynomials
(Lemma 11 of the jet tower), O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListGA

open Function Finset MvPolynomial
open O2MainConditional MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-! ## GA is not invariant under arbitrary common Möbius maps -/

/-- **A limit**: `X₇` is GA (vertex kernel), but its pullback by the common inversion
`x ↦ 1/x` is not: the pulled-back rule does not depend on `X₇`. -/
theorem not_genericAgree_cubePull_X_seven [Infinite K] :
    GenericAgree (evalP (X 7 : MvPolynomial (Fin 8) K)) ∧
      ¬ GenericAgree (evalP (cubePull (X 7 : MvPolynomial (Fin 8) K) (fun _ ↦ (0, 1, 1, 0)))) := by
  refine ⟨genericAgree_of_vertexForm ⟨1, 0, one_ne_zero, by simp⟩, ?_⟩
  refine not_genericAgree_of_slope_eq_zero fun F ↦ ?_
  have hc : ∀ S : Finset (Fin 8), (X 7 : MvPolynomial (Fin 8) K).coeff
      (Multiaffine.squarefreeExponent S) ≠ 0 → (7 : Fin 8) ∈ S := fun S hS ↦ by
    by_contra h7
    apply hS
    rw [coeff_X', if_neg]
    intro he
    have := congrArg (fun e ↦ e 7) he
    simp [Multiaffine.squarefreeExponent, h7] at this
  have key : ∀ y : K, evalP (cubePull (X 7 : MvPolynomial (Fin 8) K) (fun _ ↦ (0, 1, 1, 0)))
      (update F 7 y) = evalP (cubePull (X 7 : MvPolynomial (Fin 8) K) (fun _ ↦ (0, 1, 1, 0)))
      (update F 7 0) := fun y ↦ by
    simp only [evalP, eval_cubePull, homogC]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hS : (X 7 : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) = 0
    · rw [hS, zero_mul, zero_mul]
    · have h7 := hc S hS
      congr 1
      congr 1
      · refine prod_congr rfl fun k _ ↦ ?_
        simp
      · refine prod_congr rfl fun k hk ↦ ?_
        have hk7 : k ≠ 7 := fun h ↦ (mem_compl.mp hk) (h ▸ h7)
        simp [update_of_ne hk7]
  rw [slope, key 1]
  ring

/-! ## Pole-richness by dilation -/

private theorem lowerFace_scale (z : Fin 11 → K) (t : K) (j : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).lowerFace j =
      fun s ↦ t * (initialOfCoords z).lowerFace j s := by
  funext s
  fin_cases j <;> fin_cases s <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords]

private theorem upperFace_scale {Q : (Fin 8 → K) → K}
    (hQ : ∀ (F : Fin 8 → K) (t : K), t ≠ 0 → solve Q (fun s ↦ t * F s) = t * solve Q F)
    (z : Fin 11 → K) {t : K} (ht : t ≠ 0) (u : Fin 4) :
    (initialOfCoords (fun k ↦ t * z k)).upperFace Q u =
      fun s ↦ t * (initialOfCoords z).upperFace Q u s := by
  have hx : ∀ j, solve Q ((initialOfCoords (fun k ↦ t * z k)).lowerFace j) =
      t * solve Q ((initialOfCoords z).lowerFace j) := fun j ↦ by
    rw [lowerFace_scale]; exact hQ _ t ht
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  change (initialOfCoords (fun k ↦ t * z k)).x₁₂₃ Q = t * (initialOfCoords z).x₁₂₃ Q at h0
  change (initialOfCoords (fun k ↦ t * z k)).x₁₂₄ Q = t * (initialOfCoords z).x₁₂₄ Q at h1
  change (initialOfCoords (fun k ↦ t * z k)).x₁₃₄ Q = t * (initialOfCoords z).x₁₃₄ Q at h2
  change (initialOfCoords (fun k ↦ t * z k)).x₂₃₄ Q = t * (initialOfCoords z).x₂₃₄ Q at h3
  funext s
  fin_cases u <;> fin_cases s <;>
    simp [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, face, h0, h1, h2, h3] <;> simp [initialOfCoords]

theorem slope_upperFace_ne_zero {Q : (Fin 8 → K) → K} {v : Initial K}
    (hv : v.EightSlopeRegular Q) (u : Fin 4) : slope Q (v.upperFace Q u) ≠ 0 := by
  fin_cases u
  exacts [hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]

/-- The nineteen values of a dilated datum are the dilated values. -/
theorem poleValues_scale {Q : (Fin 8 → K) → K}
    (hsm : ∀ (F : Fin 8 → K) (t : K), t ≠ 0 → solve Q (fun s ↦ t * F s) = t * solve Q F)
    (z : Fin 11 → K) {t : K} (ht0 : t ≠ 0) :
    (initialOfCoords (fun k ↦ t * z k)).poleValues Q =
      ((initialOfCoords z).poleValues Q).map (fun x ↦ t * x) := by
  set w := initialOfCoords z
  set v := initialOfCoords (fun k ↦ t * z k)
  have e0 : ∀ j, solve Q (v.lowerFace j) = t * solve Q (w.lowerFace j) := fun j ↦ by
    rw [lowerFace_scale]; exact hsm _ t ht0
  have e' : ∀ u, solve Q (v.upperFace Q u) = t * solve Q (w.upperFace Q u) := fun u ↦ by
    rw [upperFace_scale hsm z ht0]; exact hsm _ t ht0
  have a0 : v.x₁₂₃ Q = t * w.x₁₂₃ Q := e0 0
  have a1 : v.x₁₂₄ Q = t * w.x₁₂₄ Q := e0 1
  have a2 : v.x₁₃₄ Q = t * w.x₁₃₄ Q := e0 2
  have a3 : v.x₂₃₄ Q = t * w.x₂₃₄ Q := e0 3
  have b0 : v.top₁ Q = t * w.top₁ Q := e' 0
  have b1 : v.top₂ Q = t * w.top₂ Q := e' 1
  have b2 : v.top₃ Q = t * w.top₃ Q := e' 2
  have b3 : v.top₄ Q = t * w.top₄ Q := e' 3
  simp only [Initial.poleValues, List.map_cons, List.map_nil, a0, a1, a2, a3, b0, b1, b2, b3]
  rfl

/-- **Pole-richness by dilation**: if solves scale linearly under dilation, regularity is kept by
dilation, and some regular datum has all nineteen values nonzero, then `Q` is pole-rich. -/
theorem poleRich_of_scaling [Infinite K] {Q : (Fin 8 → K) → K}
    (hsm : ∀ (F : Fin 8 → K) (t : K), t ≠ 0 → solve Q (fun s ↦ t * F s) = t * solve Q F)
    (hslt : ∀ (F : Fin 8 → K) (t : K), t ≠ 0 → slope Q F ≠ 0 → slope Q (fun s ↦ t * F s) ≠ 0)
    {z : Fin 11 → K} (hw : (initialOfCoords z).EightSlopeRegular Q)
    (hvals : ∀ x ∈ (initialOfCoords z).poleValues Q, x ≠ 0) : PoleRich Q := by
  classical
  intro S
  generalize hL : (initialOfCoords z).poleValues Q = L at hvals
  obtain ⟨B, hB⟩ : ∃ B : Finset K, ∀ y ∈ L, ∀ s ∈ S, s / y ∈ B :=
    ⟨(L.toFinset).biUnion fun x ↦ S.image (· / x),
      fun y hy s hs ↦ mem_biUnion.mpr ⟨y, List.mem_toFinset.mpr hy, mem_image.mpr ⟨s, hs, rfl⟩⟩⟩
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : K) B)
  have ht0 : t ≠ 0 := fun h ↦ ht (mem_insert.mpr (Or.inl h))
  have hl : ∀ j, slope Q ((initialOfCoords (fun k ↦ t * z k)).lowerFace j) ≠ 0 := fun j ↦ by
    rw [lowerFace_scale]
    exact hslt _ t ht0 (MixedSquareGuard.slope_lowerFace_ne_zero hw j)
  have hu : ∀ u, slope Q ((initialOfCoords (fun k ↦ t * z k)).upperFace Q u) ≠ 0 := fun u ↦ by
    rw [upperFace_scale hsm z ht0]
    exact hslt _ t ht0 (slope_upperFace_ne_zero hw u)
  set v := initialOfCoords (fun k ↦ t * z k) with hv
  have s1 : slope Q v.faceLower₁₂₃ ≠ 0 := hl 0
  have s2 : slope Q v.faceLower₁₂₄ ≠ 0 := hl 1
  have s3 : slope Q v.faceLower₁₃₄ ≠ 0 := hl 2
  have s4 : slope Q v.faceLower₂₃₄ ≠ 0 := hl 3
  have r1 : slope Q (v.faceUpper₁ Q) ≠ 0 := hu 0
  have r2 : slope Q (v.faceUpper₂ Q) ≠ 0 := hu 1
  have r3 : slope Q (v.faceUpper₃ Q) ≠ 0 := hu 2
  have r4 : slope Q (v.faceUpper₄ Q) ≠ 0 := hu 3
  have hreg : v.EightSlopeRegular Q := ⟨s1, s2, s3, s4, r1, r2, r3, r4⟩
  refine ⟨v, hreg, fun x hx hxS ↦ ?_⟩
  rw [hv, poleValues_scale hsm z ht0, hL] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hy0 := hvals y hy
  apply ht
  refine mem_insert.mpr (Or.inr ?_)
  have := hB y hy _ hxS
  rwa [mul_div_cancel_right₀ t hy0] at this

/-! ## Schwarzian BKP is pole-rich -/

/-- A datum where Schwarzian BKP is regular with all nineteen values nonzero. -/
def bkpCoords : Fin 11 → K := ![-5, -4, 4, -6, -2, -6, -2, 2, 4, 6, 1]

private theorem bkp_good [CharZero K] :
    (initialOfCoords (bkpCoords (K := K))).EightSlopeRegular schwarzianBKP ∧
      ∀ x ∈ (initialOfCoords (bkpCoords (K := K))).poleValues schwarzianBKP, x ≠ 0 := by
  constructor
  · norm_num [Initial.EightSlopeRegular, Initial.FacesSat, initialOfCoords, bkpCoords, slope,
      solve, schwarzianBKP, face, Function.update, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄]
  · norm_num [Initial.poleValues, initialOfCoords, bkpCoords, slope,
      solve, schwarzianBKP, face, Function.update, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄]

/-- Slopes of a homogeneous multi-affine function under dilation. -/
theorem slope_scale_of_hom {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {e : ℕ}
    (hhom : ∀ (t : K) (f : Fin 8 → K), Q (fun s ↦ t * f s) = t ^ (e + 1) * Q f)
    (F : Fin 8 → K) {t : K} (ht : t ≠ 0) :
    slope Q (fun s ↦ t * F s) = t ^ e * slope Q F := by
  have h1 : update (fun s ↦ t * F s) 7 1 = fun s ↦ t * update F 7 t⁻¹ s := by
    funext s; by_cases hs : s = 7
    · subst hs; simp [ht]
    · simp [update_of_ne hs]
  have h0 : update (fun s ↦ t * F s) 7 0 = fun s ↦ t * update F 7 0 s := by
    funext s; by_cases hs : s = 7
    · subst hs; simp
    · simp [update_of_ne hs]
  rw [slope, h1, h0, hhom, hhom, hQ F 7 t⁻¹, slope]
  field_simp
  ring

/-- Solves of a homogeneous multi-affine function are homogeneous of degree one. -/
theorem solve_scale_of_hom {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {e : ℕ}
    (hhom : ∀ (t : K) (f : Fin 8 → K), Q (fun s ↦ t * f s) = t ^ (e + 1) * Q f)
    (F : Fin 8 → K) {t : K} (ht : t ≠ 0) :
    solve Q (fun s ↦ t * F s) = t * solve Q F := by
  have h0 : update (fun s ↦ t * F s) 7 0 = fun s ↦ t * update F 7 0 s := by
    funext s; by_cases hs : s = 7
    · subst hs; simp
    · simp [update_of_ne hs]
  rw [solve, solve, slope_scale_of_hom hQ hhom F ht, h0, hhom]
  by_cases hs : slope Q F = 0
  · simp [hs]
  · field_simp
    ring

/-- **Pole-richness of homogeneous rules** from one good datum. -/
theorem poleRich_of_hom [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {e : ℕ}
    (hhom : ∀ (t : K) (f : Fin 8 → K), Q (fun s ↦ t * f s) = t ^ (e + 1) * Q f)
    {z : Fin 11 → K} (hw : (initialOfCoords z).EightSlopeRegular Q)
    (hvals : ∀ x ∈ (initialOfCoords z).poleValues Q, x ≠ 0) : PoleRich Q :=
  poleRich_of_scaling (fun F _ ht ↦ solve_scale_of_hom hQ hhom F ht)
    (fun F t ht hs ↦ by rw [slope_scale_of_hom hQ hhom F ht]; exact mul_ne_zero (pow_ne_zero _ ht) hs)
    hw hvals

/-- **Schwarzian BKP is pole-rich** (characteristic `0`). -/
theorem poleRich_schwarzianBKP [CharZero K] : PoleRich (schwarzianBKP (K := K)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact poleRich_of_hom (e := 3) schwarzianBKP_multiAffine schwarzianBKP_hom bkp_good.1 bkp_good.2

/-! ## Closure of the expected list under common Möbius images of pole-rich members -/

/-- **Common Möbius images of pole-rich base members are in the expected list.** -/
theorem expectedList_cubePull_of_poleRich [Infinite K] {R₀ : MvPolynomial (Fin 8) K}
    (hR₀ : ExpectedBase R₀) (hMA : PolyMA R₀) (hpr : PoleRich (evalP R₀))
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0) :
    ExpectedList (C κ * cubePull R₀ (fun _ ↦ g)) := by
  refine ⟨R₀, hR₀, Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
    (declared_cubePull_of_poleRich hMA hpr hg).1 (Relation.EqvGen.rel _ _ ?_))⟩
  refine ⟨multiAffine_evalP (polyMA_cubePull _ _),
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le _ v κ).trans (polyMA_cubePull _ _ v)),
    Or.inl ⟨κ, hκ, ?_⟩⟩
  funext f; simp [evalP]

/-- `evalP (sBKP_0) = schwarzianBKP`. -/
theorem evalP_sBKPc_zero : evalP (ConfluentSBKP.sBKPc (0 : K)) = schwarzianBKP := by
  funext f
  have := ConfluentSBKP.eval_sBKPc_two_mul (K := K) 0 f
  simpa [evalP] using this

/-- **Every common Möbius image of Schwarzian BKP is GA** (characteristic `0`, any invertible
common datum, any nonzero scalar). -/
theorem genericAgree_cubePull_sBKP [CharZero K] {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K}
    (hκ : κ ≠ 0) :
    GenericAgree (evalP (C κ * cubePull (ConfluentSBKP.sBKPc (0 : K)) (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine genericAgree_of_expectedList (expectedList_cubePull_of_poleRich ?_
    (ConfluentSBKP.polyMA_sBKPc 0) (by rw [evalP_sBKPc_zero]; exact poleRich_schwarzianBKP) hg hκ)
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))))

end

end IntegrableSystems.CubeType.O2ListGA
