module

public import IntegrableSystems.Classification.CubeTypeN2Linear
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport

/-!
# N2: content factors, the tangent rung, degree-two families and product criteria

Forward test only (vertex `7` solved).

* Content factors: `genericAgree_mul_last`, `genericAgree_one_add_mul_last`. A factor
  independent of `f₇` keeps generic agreement, so the top slices of equations with generic
  agreement are not confined to a finite list: the naive N2a rigidity statement is false.
* The first tangent rung: `tangent_rankOne_of_genericAgree` (gradient at a diagonal root).
* Degree-two families that are not products: `squareMult₁_genericAgree`, `₂`, `₃`,
  `edgeMobius_genericAgree`.
* The product criterion `genericAgree_mul_affine_iff` for `G · (γ + linear b)`, and
  `not_genericAgree_edge_pullback` (a passive factor emptying the regular domain).

Scope: explicit N2 strata only; not an N2 cover or classification, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — N2 products -/

section Content

variable {A : (Fin 8 → K) → K}

/-- A multi-affine factor independent of `f₇` times `f₇` is multi-affine. -/
theorem multiAffine_mul_last (hA7 : ∀ f y, A (update f 7 y) = A f) (hA : MultiAffine A) :
    MultiAffine fun f ↦ A f * f 7 := by
  intro f i y
  by_cases hi : i = 7
  · subst hi
    simp only [hA7, update_self]
    ring
  · simp only [update_of_ne (Ne.symm hi)]
    rw [hA f i y]
    ring

/-- The all-zero datum is eight-slope regular for `A f * f₇` when `A 0 ≠ 0`. -/
theorem eightSlopeRegular_mul_last_zero (hA7 : ∀ f y, A (update f 7 y) = A f)
    (h0 : A (fun _ ↦ 0) ≠ 0) :
    (initialOfCoords (fun _ ↦ (0 : K))).EightSlopeRegular fun f ↦ A f * f 7 := by
  have hface : face (0 : K) 0 0 0 0 0 0 = fun _ ↦ 0 := by
    ext i; fin_cases i <;> rfl
  have hs : slope (fun f ↦ A f * f 7) (fun _ ↦ 0) ≠ 0 := by
    simpa [slope, hA7] using h0
  have hsol : solve (fun f ↦ A f * f 7) (fun _ ↦ 0) = 0 := by
    simp [solve]
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
    Initial.x₁₃₄, Initial.x₂₃₄, initialOfCoords, hface, hsol]
  exact ⟨hs, hs, hs, hs, hs, hs, hs, hs⟩

/-- The last value is the regular rank-one linear form `e₇`. -/
private theorem linear_e7 : linear (K := K) ![0, 0, 0, 0, 0, 0, 0, 1] = fun f ↦ f 7 := by
  funext f; simp [linear]

/-- `f ↦ f₇` has generic agreement over any field. -/
private theorem genericAgree_last : GenericAgree fun f : Fin 8 → K ↦ f 7 := by
  rw [← linear_e7]
  exact genericAgree_linear_of_rankOne (by simp) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)

/-- **Content factors keep generic agreement**: over an infinite field, if `A` is multi-affine,
independent of `f₇` and `A 0 ≠ 0`, then `A f * f₇` has generic agreement. Project-local. -/
theorem genericAgree_mul_last [Infinite K] (hA7 : ∀ f y, A (update f 7 y) = A f)
    (hA : MultiAffine A) (h0 : A (fun _ ↦ 0) ≠ 0) : GenericAgree fun f ↦ A f * f 7 := by
  have hR : MultiAffine fun f : Fin 8 → K ↦ f 7 := by
    rw [← linear_e7]; exact linear_multiAffine _
  exact (genericAgree_mul_iff (R := fun f ↦ f 7) hA7 hR (multiAffine_mul_last hA7 hA)).mpr
    ⟨genericAgree_last, _, eightSlopeRegular_mul_last_zero hA7 h0⟩

/-- **Arbitrary passive polynomials**: over an infinite field, if `H` is multi-affine,
independent of `f₇` and `H 0 = 0`, then `(1 + H f) f₇` has generic agreement. Project-local. -/
theorem genericAgree_one_add_mul_last [Infinite K] {H : (Fin 8 → K) → K} (hH : MultiAffine H)
    (h7 : ∀ f y, H (update f 7 y) = H f) (h0 : H (fun _ ↦ 0) = 0) :
    GenericAgree fun f ↦ (1 + H f) * f 7 := by
  refine genericAgree_mul_last (A := fun f ↦ 1 + H f) (fun f y ↦ by simp only [h7]) ?_
    (by simp [h0])
  intro f i y
  have := hH f i y
  simp only at this ⊢
  linear_combination this

end Content

/-! ## The tangent hyperplane at a simple diagonal root -/

section Tangent

/-- **The degree-one part is linear**: `residual (lowPart c 1) = linear (v ↦ c {v})`. -/
theorem residual_lowPart_one (c : Multiaffine.Coefficients (Fin 8) K) :
    Multiaffine.residual (lowPart c 1) = linear fun v ↦ c {v} := by
  funext f
  have h : Multiaffine.residual (lowPart c 1) f =
      ∑ S ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 8)),
        c S * Multiaffine.monomial S f := by
    rw [Multiaffine.residual, Finset.powersetCard_eq_filter, Finset.powerset_univ,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [lowPart]
    split_ifs <;> simp
  rw [h, Finset.powersetCard_one, Finset.sum_map, linear, Fin.sum_univ_eight]
  simp [Multiaffine.monomial]

/-- **Tangent hyperplanes at diagonal roots are rank one**: over an infinite field, if
`residual c` has generic agreement and vanishes at `(r, …, r)`, the gradient
`bᵥ = translC r c {v}` there has `b₇ = 0` or `RankOne b`. Forward test only. -/
theorem tangent_rankOne_of_genericAgree [Infinite K] {c : Multiaffine.Coefficients (Fin 8) K}
    (h : GenericAgree (Multiaffine.residual c)) {r : K}
    (h0 : Multiaffine.residual c (fun _ ↦ r) = 0) :
    translC r c {7} = 0 ∨ RankOne fun v ↦ translC r c {v} := by
  have hT := (genericAgree_residual_translC_iff r c).mpr h
  have hCV := mppCrossVanish_of_genericAgree (residual_multiAffine _) hT
  have hc : ∀ S : Finset (Fin 8), S.card < 1 → translC r c S = 0 := fun S hS ↦ by
    rw [Nat.lt_one_iff, Finset.card_eq_zero] at hS
    subst hS
    rw [translC_empty, pppDiag_eval, h0]
  have hL : MppCrossVanish (linear fun v ↦ translC r c {v}) := by
    rw [← residual_lowPart_one]
    exact fun z j ↦ crossPoly_lowPart_vanish hc 0 j (fun z ↦ hCV z j) z
  exact (crossVanish_linear_iff _).mp hL

end Tangent

/-! ## A product of a passive factor and an affine-linear factor -/

section AffineMul

variable {G : (Fin 8 → K) → K} {γ : K} {b : Fin 8 → K}

/-- The slope of `G · (γ + linear b)` with `G` independent of `f₇` is `G F * b₇`. -/
private theorem slope_mul_affine (hG7 : ∀ f y, G (update f 7 y) = G f) (F : Fin 8 → K) :
    slope (fun f ↦ G f * (γ + linear b f)) F = G F * b 7 := by
  rw [slope_mul_of_indep (R := fun f ↦ γ + linear b f) hG7, slope_affineLinear]

/-- If the four lower slopes of `A R` are nonzero, its upper faces are those of `R`. -/
private theorem faceUpper_mul_eq {A R : (Fin 8 → K) → K} (hA : ∀ f y, A (update f 7 y) = A f)
    {v : Initial K} (l1 : slope (fun f ↦ A f * R f) v.faceLower₁₂₃ ≠ 0)
    (l2 : slope (fun f ↦ A f * R f) v.faceLower₁₂₄ ≠ 0)
    (l3 : slope (fun f ↦ A f * R f) v.faceLower₁₃₄ ≠ 0)
    (l4 : slope (fun f ↦ A f * R f) v.faceLower₂₃₄ ≠ 0) :
    v.faceUpper₁ (fun f ↦ A f * R f) = v.faceUpper₁ R ∧
      v.faceUpper₂ (fun f ↦ A f * R f) = v.faceUpper₂ R ∧
      v.faceUpper₃ (fun f ↦ A f * R f) = v.faceUpper₃ R ∧
      v.faceUpper₄ (fun f ↦ A f * R f) = v.faceUpper₄ R := by
  have e1 : v.x₁₂₃ (fun f ↦ A f * R f) = v.x₁₂₃ R := solve_mul_of_slope_ne_zero hA l1
  have e2 : v.x₁₂₄ (fun f ↦ A f * R f) = v.x₁₂₄ R := solve_mul_of_slope_ne_zero hA l2
  have e3 : v.x₁₃₄ (fun f ↦ A f * R f) = v.x₁₃₄ R := solve_mul_of_slope_ne_zero hA l3
  have e4 : v.x₂₃₄ (fun f ↦ A f * R f) = v.x₂₃₄ R := solve_mul_of_slope_ne_zero hA l4
  simp only [Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    e1, e2, e3, e4, and_self]

/-- **Regular data of `G · (γ + linear b)`**: with `b₇ ≠ 0` and `G` independent of `f₇`, a datum
is eight-slope regular iff `G` is nonzero on its eight faces computed with `γ + linear b`. -/
theorem eightSlopeRegular_mul_affine_iff (hb : b 7 ≠ 0) (hG7 : ∀ f y, G (update f 7 y) = G f)
    (v : Initial K) :
    v.EightSlopeRegular (fun f ↦ G f * (γ + linear b f)) ↔
      v.FacesSat (fun f ↦ γ + linear b f) (fun F ↦ G F ≠ 0) := by
  have hs : ∀ F, slope (fun f ↦ G f * (γ + linear b f)) F ≠ 0 ↔ G F ≠ 0 := fun F ↦ by
    rw [slope_mul_affine hG7, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hb⟩⟩
  constructor
  · rintro ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩
    obtain ⟨f1, f2, f3, f4⟩ := faceUpper_mul_eq (R := fun f ↦ γ + linear b f) hG7 l1 l2 l3 l4
    rw [f1] at u1; rw [f2] at u2; rw [f3] at u3; rw [f4] at u4
    exact ⟨(hs _).mp l1, (hs _).mp l2, (hs _).mp l3, (hs _).mp l4, (hs _).mp u1, (hs _).mp u2,
      (hs _).mp u3, (hs _).mp u4⟩
  · rintro ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩
    have l1' := (hs _).mpr l1
    have l2' := (hs _).mpr l2
    have l3' := (hs _).mpr l3
    have l4' := (hs _).mpr l4
    obtain ⟨f1, f2, f3, f4⟩ :=
      faceUpper_mul_eq (R := fun f ↦ γ + linear b f) hG7 l1' l2' l3' l4'
    refine ⟨l1', l2', l3', l4', ?_, ?_, ?_, ?_⟩
    · rw [f1]; exact (hs _).mpr u1
    · rw [f2]; exact (hs _).mpr u2
    · rw [f3]; exact (hs _).mpr u3
    · rw [f4]; exact (hs _).mpr u4

/-- **Generic agreement of `G · (γ + linear b)`**: over an infinite field, with `G` independent
of `f₇` and the product multi-affine, generic agreement holds iff `b₇ ≠ 0`, `RankOne b`, and some
datum has `G ≠ 0` on all eight faces computed with `γ + linear b`. Forward test only. -/
theorem genericAgree_mul_affine_iff [Infinite K] (γ : K) (b : Fin 8 → K)
    (hG7 : ∀ f y, G (update f 7 y) = G f)
    (hGF : MultiAffine fun f ↦ G f * (γ + linear b f)) :
    GenericAgree (fun f ↦ G f * (γ + linear b f)) ↔
      b 7 ≠ 0 ∧ RankOne b ∧
        ∃ v : Initial K, v.FacesSat (fun f ↦ γ + linear b f) (fun F ↦ G F ≠ 0) := by
  rw [genericAgree_mul_iff (R := fun f ↦ γ + linear b f) hG7 (affineLinear_multiAffine γ b) hGF,
    genericAgree_affineLinear_iff]
  constructor
  · rintro ⟨⟨hb, hr⟩, v, hv⟩
    exact ⟨hb, hr, v, (eightSlopeRegular_mul_affine_iff hb hG7 v).mp hv⟩
  · rintro ⟨hb, hr, v, hv⟩
    exact ⟨⟨hb, hr⟩, v, (eightSlopeRegular_mul_affine_iff hb hG7 v).mpr hv⟩

/-- **A passive factor can empty the regular domain**: over an infinite field,
`(f₅ - f₁)(f₇ - f₄)` has no generic agreement, although `f₇ - f₄` has. -/
theorem not_genericAgree_edge_pullback [Infinite K] :
    ¬ GenericAgree fun f : Fin 8 → K ↦ (f 5 - f 1) * (f 7 - f 4) := by
  intro h
  obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
  set v := Initial.ofCube a
  have hs : ∀ F : Fin 8 → K, slope (fun f : Fin 8 → K ↦ (f 5 - f 1) * (f 7 - f 4)) F =
      F 5 - F 1 := fun F ↦ by
    simp [slope, update]; ring
  have l2 : slope (fun f : Fin 8 → K ↦ (f 5 - f 1) * (f 7 - f 4)) v.faceLower₁₂₄ ≠ 0 := ha.2.1
  have u1 : slope (fun f : Fin 8 → K ↦ (f 5 - f 1) * (f 7 - f 4))
      (v.faceUpper₁ fun f : Fin 8 → K ↦ (f 5 - f 1) * (f 7 - f 4)) ≠ 0 := ha.2.2.2.2.1
  rw [hs] at l2 u1
  have hx : v.x₁₂₄ (fun f : Fin 8 → K ↦ (f 5 - f 1) * (f 7 - f 4)) = v.x₁₂ := by
    simp only [Initial.x₁₂₄, solve, hs]
    simp only [Initial.faceLower₁₂₄, face] at l2 ⊢
    simp [update] at l2 ⊢
    field_simp
  apply u1
  simp only [Initial.faceUpper₁, face, hx]
  simp

end AffineMul

/-! ## Degree-two families that are not products -/

section Square

/-- Nonvanishing of every coordinate where `∏ₖ Xₖ` does not vanish. -/
private theorem coord_ne_zero_of_prod {z : Fin 11 → K} (hz : eval z (∏ k, X k) ≠ 0) (k : Fin 11) :
    z k ≠ 0 := by
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  simpa using hz k (Finset.mem_univ _)

private theorem prod_X_ne_zero : (∏ k, X k : MvPolynomial (Fin 11) K) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k

/-- **First square-multiplicative form**: `f₁ f₇ - μ f₄ f₅` has generic agreement over any
field (witness `∏ₖ Xₖ`). -/
theorem squareMult₁_genericAgree (μ : K) :
    GenericAgree fun f : Fin 8 → K ↦ f 1 * f 7 - μ * (f 4 * f 5) := by
  refine ⟨∏ k, X k, prod_X_ne_zero, fun z hz ↦ ?_⟩
  have h := coord_ne_zero_of_prod hz
  have hs : ∀ F : Fin 8 → K, slope (fun f : Fin 8 → K ↦ f 1 * f 7 - μ * (f 4 * f 5)) F = F 1 :=
    fun F ↦ by simp [slope, update]
  have hsol : ∀ F : Fin 8 → K,
      solve (fun f : Fin 8 → K ↦ f 1 * f 7 - μ * (f 4 * f 5)) F = μ * (F 4 * F 5) / F 1 :=
    fun F ↦ by rw [solve, hs]; simp [update]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, initialOfCoords]
    simp [*]
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
    simp only [Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | field_simp

/-- **Second square-multiplicative form**: `f₂ f₇ - μ f₄ f₆` has generic agreement over any
field (witness `∏ₖ Xₖ`). -/
theorem squareMult₂_genericAgree (μ : K) :
    GenericAgree fun f : Fin 8 → K ↦ f 2 * f 7 - μ * (f 4 * f 6) := by
  refine ⟨∏ k, X k, prod_X_ne_zero, fun z hz ↦ ?_⟩
  have h := coord_ne_zero_of_prod hz
  have hs : ∀ F : Fin 8 → K, slope (fun f : Fin 8 → K ↦ f 2 * f 7 - μ * (f 4 * f 6)) F = F 2 :=
    fun F ↦ by simp [slope, update]
  have hsol : ∀ F : Fin 8 → K,
      solve (fun f : Fin 8 → K ↦ f 2 * f 7 - μ * (f 4 * f 6)) F = μ * (F 4 * F 6) / F 2 :=
    fun F ↦ by rw [solve, hs]; simp [update]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, initialOfCoords]
    simp [*]
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
    simp only [Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | field_simp

/-- **Third square-multiplicative form**: `f₃ f₇ - μ f₅ f₆` has generic agreement over any
field (witness `∏ₖ Xₖ`). -/
theorem squareMult₃_genericAgree (μ : K) :
    GenericAgree fun f : Fin 8 → K ↦ f 3 * f 7 - μ * (f 5 * f 6) := by
  refine ⟨∏ k, X k, prod_X_ne_zero, fun z hz ↦ ?_⟩
  have h := coord_ne_zero_of_prod hz
  have hs : ∀ F : Fin 8 → K, slope (fun f : Fin 8 → K ↦ f 3 * f 7 - μ * (f 5 * f 6)) F = F 3 :=
    fun F ↦ by simp [slope, update]
  have hsol : ∀ F : Fin 8 → K,
      solve (fun f : Fin 8 → K ↦ f 3 * f 7 - μ * (f 5 * f 6)) F = μ * (F 5 * F 6) / F 3 :=
    fun F ↦ by rw [solve, hs]; simp [update]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, initialOfCoords]
    simp [*]
  · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
      Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
    simp only [Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | field_simp

end Square

section Edge

/-- An affine polynomial `α X_k + β` with `(α, β) ≠ 0` is nonzero, over any field. -/
private theorem affineX_ne_zero {α β : K} (h : α ≠ 0 ∨ β ≠ 0) (k : Fin 11) :
    (C α * X k + C β : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h0
  have e0 := congrArg (MvPolynomial.eval fun _ ↦ (0 : K)) h0
  have e1 := congrArg (MvPolynomial.eval fun _ ↦ (1 : K)) h0
  simp only [map_add, map_mul, eval_C, eval_X, map_zero, mul_zero, zero_add, mul_one] at e0 e1
  rw [e0, add_zero] at e1
  exact h.elim (· e1) (· e0)

/-- **Edge Möbius forms**: for `u ∈ {4, 5, 6}` and `ad - bc ≠ 0`, the equation
`a f_u f₇ + b f₇ + c f_u + d` has generic agreement over any field, with witness
`∏ₖ (a Xₖ + b)(a(b - c) Xₖ + b² - ad)`. -/
theorem edgeMobius_genericAgree {a b c d : K} (u : Fin 8) (hu : u = 4 ∨ u = 5 ∨ u = 6)
    (hdet : a * d - b * c ≠ 0) :
    GenericAgree fun f ↦ a * f u * f 7 + b * f 7 + c * f u + d := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    apply hdet
    rw [h.1, h.2]; ring
  have hab' : a * (b - c) ≠ 0 ∨ b ^ 2 - a * d ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h1, h2⟩ := h
    apply hdet
    rcases mul_eq_zero.mp h1 with ha | hbc
    · have hb : b = 0 := by rw [ha] at h2; simpa using h2
      rw [ha, hb]; ring
    · have : c = b := by linear_combination -hbc
      rw [this]; linear_combination -h2
  refine ⟨∏ k, (C a * X k + C b) * (C (a * (b - c)) * X k + C (b ^ 2 - a * d)),
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero (affineX_ne_zero hab k)
      (affineX_ne_zero hab' k), fun z hz ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  have hk : ∀ k, a * z k + b ≠ 0 ∧ a * (b - c) * z k + (b ^ 2 - a * d) ≠ 0 := fun k ↦ by
    have := hz k (Finset.mem_univ _)
    simp only [map_mul, map_add, eval_C, eval_X] at this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  have hup : ∀ s : K, a * s + b ≠ 0 → a * (b - c) * s + (b ^ 2 - a * d) ≠ 0 →
      a * (-(c * s + d) / (a * s + b)) + b ≠ 0 := fun s h1 h2 ↦ by
    have : a * (-(c * s + d) / (a * s + b)) + b =
        (a * (b - c) * s + (b ^ 2 - a * d)) / (a * s + b) := by
      field_simp; ring
    rw [this]
    exact div_ne_zero h2 h1
  have hu7 : u ≠ 7 := by rcases hu with rfl | rfl | rfl <;> decide
  have hs : ∀ F : Fin 8 → K,
      slope (fun f ↦ a * f u * f 7 + b * f 7 + c * f u + d) F = a * F u + b := fun F ↦ by
    simp only [slope, update_self, update_of_ne hu7]; ring
  have hsol : ∀ F : Fin 8 → K, solve (fun f ↦ a * f u * f 7 + b * f 7 + c * f u + d) F =
      -(c * F u + d) / (a * F u + b) := fun F ↦ by
    rw [solve, hs]
    simp only [update_self, update_of_ne hu7]
    ring_nf
  rcases hu with rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_⟩
    · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
        Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
        Initial.x₁₃₄, Initial.x₂₃₄, hsol, face, initialOfCoords, Matrix.cons_val]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact (hk _).1 | exact hup _ (hk _).1 (hk _).2
    · simp only [Initial.Agree, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, hsol,
        Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
        Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords,
        Matrix.cons_val]
      exact ⟨trivial, trivial, trivial⟩

end Edge

end IntegrableSystems.CubeType
