module

public import IntegrableSystems.Classification.CubeTypeN2Products
public import IntegrableSystems.Classification.CubeTypeTauBKP
public import IntegrableSystems.Classification.CubeTypeSymmetry

/-!
# N2: generic agreement under cube symmetries

Forward test only (vertex `7` solved). For a cube symmetry `σ` (a permutation of the eight local
vertices) write `Q^σ (f) = Q (f ∘ σ)`. The library generators are `Symmetry.gen 0 = F` (the flip,
moving `7`), `Symmetry.gen 1 = T₁₂` and `Symmetry.gen 2 = T₁₃`, which is the reversal `ρ` of the
order of the three local directions.

* (A) The edge-content product `edgeContent f = (f₄ - f₁)(f₇ - f₆)`: `genericAgree_edgeContent`
  (any field), `not_eightSlopeRegular_edgeContent_swap` (its `T₁₂`-image has no eight-slope
  regular datum, any field), `not_genericAgree_edgeContent_swap` (infinite field) and
  `genericAgree_not_invariant_gen_one`.
* (B) `miwa_gen_one_counterexample` (infinite field, `2 ≠ 0`; uses `miwa_comp_gen_one` from
  `CubeTypePlusPlusPlusSlices`) and `flip_counterexample` (infinite field).
* (C) The order reversal: `Initial.reverse`, `reverseCoords`, `reverse_faces`,
  `eightSlopeRegular_reverse_iff`, `agree_reverse_iff` and `genericAgree_comp_gen_two_iff`
  (every `Q`, every field).

Consequently a symmetry reduction in the N2 strata may use the order reversal `ρ` only; `F` and
`T₁₂` do not preserve generic agreement. Scope: the forward test; not an N2 cover, not O2, not
BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — N2 cube symmetries -/

section EdgeContent

/-- The edge-content product `(f₄ - f₁)(f₇ - f₆)`: generic agreement holds, but not for its
`T₁₂`-image. Project-local counterexample. -/
def edgeContent (f : Fin 8 → K) : K := (f 4 - f 1) * (f 7 - f 6)

/-- The edge-content product is multi-affine. -/
theorem edgeContent_multiAffine : MultiAffine (edgeContent (K := K)) := by
  intro f i y
  fin_cases i <;> simp [edgeContent, update] <;> ring

theorem edgeContent_slope (a b c d e f g : K) :
    slope edgeContent (face a b c d e f g) = e - b := by
  simp [slope, edgeContent, face, update]
  ring

theorem edgeContent_solve {a b c d e f g : K} (h : e - b ≠ 0) :
    solve edgeContent (face a b c d e f g) = g := by
  rw [solve, edgeContent_slope]
  simp only [edgeContent, face, update]
  simp
  field_simp

/-- **Regularity and agreement of the edge-content product** off the six edge differences. -/
theorem edgeContent_regular_agree (v : Initial K) (h1 : v.x₁₂ - v.x₁ ≠ 0)
    (h2 : v.x₁₃ - v.x₁ ≠ 0) (h3 : v.x₂₃ - v.x₂ ≠ 0) (h4 : v.x₂₃ - v.x₁₂ ≠ 0)
    (h5 : v.x₂₃ - v.x₁₃ ≠ 0) (h6 : v.x₂₄ - v.x₁₄ ≠ 0) :
    v.EightSlopeRegular edgeContent ∧ v.Agree edgeContent := by
  have e123 : v.x₁₂₃ edgeContent = v.x₂₃ := edgeContent_solve h1
  have e124 : v.x₁₂₄ edgeContent = v.x₂₄ := edgeContent_solve h1
  have e134 : v.x₁₃₄ edgeContent = v.x₃₄ := edgeContent_solve h2
  have e234 : v.x₂₃₄ edgeContent = v.x₃₄ := edgeContent_solve h3
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, edgeContent_slope, e123, e124,
      e134, e234]
    exact ⟨h1, h1, h2, h3, h4, h4, h5, h6⟩
  · have t1 : v.top₁ edgeContent = v.x₃₄ := by
      rw [Initial.top₁, Initial.faceUpper₁, e123, e124, e134, edgeContent_solve h4]
    have t2 : v.top₂ edgeContent = v.x₃₄ := by
      rw [Initial.top₂, Initial.faceUpper₂, e123, e124, e234, edgeContent_solve h4]
    have t3 : v.top₃ edgeContent = v.x₃₄ := by
      rw [Initial.top₃, Initial.faceUpper₃, e123, e134, e234, edgeContent_solve h5]
    have t4 : v.top₄ edgeContent = v.x₃₄ := by
      rw [Initial.top₄, Initial.faceUpper₄, e124, e134, e234, edgeContent_solve h6]
    exact ⟨t1.trans t2.symm, t1.trans t3.symm, t1.trans t4.symm⟩

/-- **The edge-content product has generic agreement** over every field, with witness
`(X₅ - X₁)(X₆ - X₁)(X₈ - X₂)(X₈ - X₅)(X₈ - X₆)(X₉ - X₇)`. -/
theorem genericAgree_edgeContent : GenericAgree (edgeContent (K := K)) := by
  refine ⟨(X 5 - X 1) * (X 6 - X 1) * (X 8 - X 2) * (X 8 - X 5) * (X 8 - X 6) * (X 9 - X 7),
    fun h0 ↦ ?_, fun z hz ↦ ?_⟩
  · have := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0] : Fin 11 → K)) h0
    simp at this
  · simp only [map_mul, map_sub, eval_X, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hz
    exact edgeContent_regular_agree _ h1 h2 h3 h4 h5 h6

/-- The `T₁₂`-image of the edge-content product is `(f₄ - f₂)(f₇ - f₅)`. -/
theorem edgeContent_comp_gen_one (f : Fin 8 → K) :
    edgeContent (f ∘ Symmetry.gen 1) = (f 4 - f 2) * (f 7 - f 5) := rfl

theorem edgeContentSwap_slope (a b c d e f g : K) :
    slope (fun f ↦ edgeContent (f ∘ Symmetry.gen 1)) (face a b c d e f g) = e - c := by
  simp [slope, edgeContent_comp_gen_one, face, update]
  ring

theorem edgeContentSwap_solve {a b c d e f g : K} (h : e - c ≠ 0) :
    solve (fun f ↦ edgeContent (f ∘ Symmetry.gen 1)) (face a b c d e f g) = f := by
  rw [solve, edgeContentSwap_slope]
  simp only [edgeContent_comp_gen_one, face, update]
  simp
  field_simp

/-- **The `T₁₂`-image of the edge-content product has no eight-slope regular datum**, over
every field: if the slope `x₁₂ - x₂` of the lower face `123` is nonzero, the solved value is
`x₁₂₃ = x₁₃`, and the slope `x₁₂₃ - x₁₃` of the upper face `1` vanishes. -/
theorem not_eightSlopeRegular_edgeContent_swap (v : Initial K) :
    ¬ v.EightSlopeRegular fun f ↦ edgeContent (f ∘ Symmetry.gen 1) := by
  rintro ⟨h1, -, -, -, hU, -⟩
  simp only [Initial.faceLower₁₂₃, edgeContentSwap_slope] at h1
  have e123 : v.x₁₂₃ (fun f ↦ edgeContent (f ∘ Symmetry.gen 1)) = v.x₁₃ :=
    edgeContentSwap_solve h1
  simp only [Initial.faceUpper₁, edgeContentSwap_slope, e123, sub_self] at hU
  exact hU rfl

/-- **The `T₁₂`-image of the edge-content product has no generic agreement** over an infinite
field. -/
theorem not_genericAgree_edgeContent_swap [Infinite K] :
    ¬ GenericAgree fun f : Fin 8 → K ↦ edgeContent (f ∘ Symmetry.gen 1) := by
  intro h
  obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
  exact not_eightSlopeRegular_edgeContent_swap _ ha

/-- **Generic agreement is not invariant under `T₁₂`**: over an infinite field there is a
multi-affine `Q` with generic agreement whose `T₁₂`-image has no generic agreement. -/
theorem genericAgree_not_invariant_gen_one [Infinite K] :
    ∃ Q : (Fin 8 → K) → K, MultiAffine Q ∧ GenericAgree Q ∧
      ¬ GenericAgree fun f ↦ Q (f ∘ Symmetry.gen 1) :=
  ⟨edgeContent, edgeContent_multiAffine, genericAgree_edgeContent,
    not_genericAgree_edgeContent_swap⟩

end EdgeContent

section MiwaFlip

/-! `miwa_comp_gen_one` (`T₁₂` swaps the two middle Miwa coefficients) is already in
`CubeTypePlusPlusPlusSlices`. -/

/-- **A Miwa counterexample to `T₁₂`-invariance**: over an infinite field with `2 ≠ 0`,
`miwa 1 1 (-1) 1` has generic agreement and its `T₁₂`-image `miwa 1 (-1) 1 1` does not. -/
theorem miwa_gen_one_counterexample [Infinite K] (h2 : (2 : K) ≠ 0) :
    GenericAgree (miwa (1 : K) 1 (-1) 1) ∧
      ¬ GenericAgree fun f ↦ miwa (1 : K) 1 (-1) 1 (f ∘ Symmetry.gen 1) := by
  refine ⟨miwa_genericAgree_of_bkp 1 1 one_ne_zero, ?_⟩
  rw [miwa_comp_gen_one]
  intro h
  have := ((miwa_genericAgree_iff (1 : K) one_ne_zero (neg_ne_zero.mpr one_ne_zero)
    one_ne_zero).mp h).1
  apply h2
  linear_combination -this

omit [Field K] in
/-- The flip `F = gen 0` sends the last value to position `6`. -/
theorem last_comp_gen_zero (f : Fin 8 → K) : (f ∘ Symmetry.gen 0) 7 = f 6 := rfl

/-- **The flip does not preserve generic agreement**: over an infinite field, `f₇` has generic
agreement and its flip image `f₆` does not (its slope vanishes everywhere). -/
theorem flip_counterexample [Infinite K] :
    GenericAgree (fun f : Fin 8 → K ↦ f 7) ∧
      ¬ GenericAgree fun f : Fin 8 → K ↦ (f ∘ Symmetry.gen 0) 7 := by
  refine ⟨?_, ?_⟩
  · have hl : linear (K := K) ![0, 0, 0, 0, 0, 0, 0, 1] = fun f ↦ f 7 := by
      funext f; simp [linear]
    rw [← hl]
    exact genericAgree_linear_of_rankOne (by simp) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)
  · intro h
    obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
    apply ha.1
    change update (Initial.ofCube a).faceLower₁₂₃ 7 (1 : K) 6 -
      update (Initial.ofCube a).faceLower₁₂₃ 7 (0 : K) 6 = 0
    simp

end MiwaFlip

/-! ## The order reversal `ρ = T₁₃` -/

namespace Initial

/-- **Reversed datum**: reversing the four global directions (`i ↦ 5 - i`), so `xᵢ ↦ x₅₋ᵢ` and
`xᵢⱼ ↦ x₍₅₋ⱼ₎₍₅₋ᵢ₎`. -/
def reverse {L : Type*} (v : Initial L) : Initial L :=
  ⟨v.x, v.x₄, v.x₃, v.x₂, v.x₁, v.x₃₄, v.x₂₄, v.x₁₄, v.x₂₃, v.x₁₃, v.x₁₂⟩

theorem reverse_reverse {L : Type*} (v : Initial L) : v.reverse.reverse = v := rfl

end Initial

/-- The reversal on the eleven coordinates of `initialOfCoords`: `κ = (0,4,3,2,1,10,9,7,8,6,5)`. -/
def reverseCoords : Fin 11 → Fin 11 := ![0, 4, 3, 2, 1, 10, 9, 7, 8, 6, 5]

theorem reverseCoords_involutive : Involutive reverseCoords := by
  intro i; fin_cases i <;> rfl

theorem initialOfCoords_comp_reverseCoords {L : Type*} (z : Fin 11 → L) :
    initialOfCoords (z ∘ reverseCoords) = (initialOfCoords z).reverse := rfl

section Reverse

variable (Q : (Fin 8 → K) → K)

omit [Field K] in
/-- `ρ` fixes the last position, so it commutes with updating it. -/
theorem update_comp_gen_two (F : Fin 8 → K) (y : K) :
    update (F ∘ Symmetry.gen 2) 7 y = update F 7 y ∘ Symmetry.gen 2 := by
  ext j; fin_cases j <;> rfl

theorem slope_comp_gen_two (F : Fin 8 → K) :
    slope (fun f ↦ Q (f ∘ Symmetry.gen 2)) F = slope Q (F ∘ Symmetry.gen 2) := by
  simp only [slope, update_comp_gen_two]

theorem solve_comp_gen_two (F : Fin 8 → K) :
    solve (fun f ↦ Q (f ∘ Symmetry.gen 2)) F = solve Q (F ∘ Symmetry.gen 2) := by
  simp only [solve, slope_comp_gen_two, update_comp_gen_two]

theorem comp_gen_two_gen_two {α : Type*} (F : Fin 8 → α) :
    (F ∘ Symmetry.gen 2) ∘ Symmetry.gen 2 = F := by
  funext j; exact congrArg F (Symmetry.genFun_genFun 2 j)

theorem face_comp_gen_two (a b c d e f g : K) :
    face a b c d e f g ∘ Symmetry.gen 2 = face a d c b g f e := by
  ext j; fin_cases j <;> rfl

/-- **Faces of the reversed datum**: for `Q^ρ`, the lower faces of `v.reverse` are the lower faces
of `v` (index map `123 ↔ 234`, `124 ↔ 134`) composed with `ρ`, with the same solved values; the
upper face `i` is the upper face `5 - i` of `v` composed with `ρ`, and `topᵢ = top₅₋ᵢ`. -/
theorem reverse_faces (v : Initial K) :
    v.reverse.faceLower₁₂₃ = v.faceLower₂₃₄ ∘ Symmetry.gen 2 ∧
    v.reverse.faceLower₁₂₄ = v.faceLower₁₃₄ ∘ Symmetry.gen 2 ∧
    v.reverse.faceLower₁₃₄ = v.faceLower₁₂₄ ∘ Symmetry.gen 2 ∧
    v.reverse.faceLower₂₃₄ = v.faceLower₁₂₃ ∘ Symmetry.gen 2 ∧
    v.reverse.x₁₂₃ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.x₂₃₄ Q ∧
    v.reverse.x₁₂₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.x₁₃₄ Q ∧
    v.reverse.x₁₃₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.x₁₂₄ Q ∧
    v.reverse.x₂₃₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.x₁₂₃ Q ∧
    v.reverse.faceUpper₁ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.faceUpper₄ Q ∘ Symmetry.gen 2 ∧
    v.reverse.faceUpper₂ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.faceUpper₃ Q ∘ Symmetry.gen 2 ∧
    v.reverse.faceUpper₃ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.faceUpper₂ Q ∘ Symmetry.gen 2 ∧
    v.reverse.faceUpper₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.faceUpper₁ Q ∘ Symmetry.gen 2 ∧
    v.reverse.top₁ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.top₄ Q ∧
    v.reverse.top₂ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.top₃ Q ∧
    v.reverse.top₃ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.top₂ Q ∧
    v.reverse.top₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.top₁ Q := by
  have l1 : v.reverse.faceLower₁₂₃ = v.faceLower₂₃₄ ∘ Symmetry.gen 2 := by
    rw [Initial.faceLower₂₃₄, face_comp_gen_two]; rfl
  have l2 : v.reverse.faceLower₁₂₄ = v.faceLower₁₃₄ ∘ Symmetry.gen 2 := by
    rw [Initial.faceLower₁₃₄, face_comp_gen_two]; rfl
  have l3 : v.reverse.faceLower₁₃₄ = v.faceLower₁₂₄ ∘ Symmetry.gen 2 := by
    rw [Initial.faceLower₁₂₄, face_comp_gen_two]; rfl
  have l4 : v.reverse.faceLower₂₃₄ = v.faceLower₁₂₃ ∘ Symmetry.gen 2 := by
    rw [Initial.faceLower₁₂₃, face_comp_gen_two]; rfl
  have s1 : v.reverse.x₁₂₃ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.x₂₃₄ Q := by
    rw [Initial.x₁₂₃, solve_comp_gen_two, l1, comp_gen_two_gen_two]; rfl
  have s2 : v.reverse.x₁₂₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.x₁₃₄ Q := by
    rw [Initial.x₁₂₄, solve_comp_gen_two, l2, comp_gen_two_gen_two]; rfl
  have s3 : v.reverse.x₁₃₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.x₁₂₄ Q := by
    rw [Initial.x₁₃₄, solve_comp_gen_two, l3, comp_gen_two_gen_two]; rfl
  have s4 : v.reverse.x₂₃₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) = v.x₁₂₃ Q := by
    rw [Initial.x₂₃₄, solve_comp_gen_two, l4, comp_gen_two_gen_two]; rfl
  have u1 : v.reverse.faceUpper₁ (fun f ↦ Q (f ∘ Symmetry.gen 2)) =
      v.faceUpper₄ Q ∘ Symmetry.gen 2 := by
    rw [Initial.faceUpper₁, Initial.faceUpper₄, face_comp_gen_two, s1, s2, s3]; rfl
  have u2 : v.reverse.faceUpper₂ (fun f ↦ Q (f ∘ Symmetry.gen 2)) =
      v.faceUpper₃ Q ∘ Symmetry.gen 2 := by
    rw [Initial.faceUpper₂, Initial.faceUpper₃, face_comp_gen_two, s1, s2, s4]; rfl
  have u3 : v.reverse.faceUpper₃ (fun f ↦ Q (f ∘ Symmetry.gen 2)) =
      v.faceUpper₂ Q ∘ Symmetry.gen 2 := by
    rw [Initial.faceUpper₃, Initial.faceUpper₂, face_comp_gen_two, s1, s3, s4]; rfl
  have u4 : v.reverse.faceUpper₄ (fun f ↦ Q (f ∘ Symmetry.gen 2)) =
      v.faceUpper₁ Q ∘ Symmetry.gen 2 := by
    rw [Initial.faceUpper₄, Initial.faceUpper₁, face_comp_gen_two, s2, s3, s4]; rfl
  refine ⟨l1, l2, l3, l4, s1, s2, s3, s4, u1, u2, u3, u4, ?_, ?_, ?_, ?_⟩
  · rw [Initial.top₁, solve_comp_gen_two, u1, comp_gen_two_gen_two]; rfl
  · rw [Initial.top₂, solve_comp_gen_two, u2, comp_gen_two_gen_two]; rfl
  · rw [Initial.top₃, solve_comp_gen_two, u3, comp_gen_two_gen_two]; rfl
  · rw [Initial.top₄, solve_comp_gen_two, u4, comp_gen_two_gen_two]; rfl

/-- **Reversal preserves eight-slope regularity**: `v.reverse` is regular for `Q^ρ` iff `v` is
regular for `Q`. -/
theorem eightSlopeRegular_reverse_iff (v : Initial K) :
    v.reverse.EightSlopeRegular (fun f ↦ Q (f ∘ Symmetry.gen 2)) ↔ v.EightSlopeRegular Q := by
  obtain ⟨l1, l2, l3, l4, -, -, -, -, u1, u2, u3, u4, -⟩ := reverse_faces Q v
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_comp_gen_two, l1, l2, l3, l4,
    u1, u2, u3, u4, comp_assoc]
  have hid : Symmetry.gen 2 ∘ Symmetry.gen 2 = id := by
    funext j; exact Symmetry.genFun_genFun 2 j
  simp only [hid, comp_id]
  tauto

/-- **Reversal preserves agreement**: `v.reverse` agrees for `Q^ρ` iff `v` agrees for `Q` (no
regularity needed; the four tops are permuted). -/
theorem agree_reverse_iff (v : Initial K) :
    v.reverse.Agree (fun f ↦ Q (f ∘ Symmetry.gen 2)) ↔ v.Agree Q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, t1, t2, t3, t4⟩ := reverse_faces Q v
  simp only [Initial.Agree, t1, t2, t3, t4]
  constructor
  · rintro ⟨h3, h2, h1⟩
    exact ⟨h1.symm.trans h2, h1.symm.trans h3, h1.symm⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨h4.symm.trans h3, h4.symm.trans h2, h4.symm⟩

/-- One direction of `genericAgree_comp_gen_two_iff`, with the witness renamed by `κ`. -/
theorem genericAgree_comp_gen_two (h : GenericAgree Q) :
    GenericAgree fun f ↦ Q (f ∘ Symmetry.gen 2) := by
  obtain ⟨g, hg, hgz⟩ := h
  refine ⟨rename reverseCoords g, fun h0 ↦ hg ?_, fun z hz ↦ ?_⟩
  · exact rename_injective _ reverseCoords_involutive.injective (h0.trans (map_zero _).symm)
  · rw [eval_rename] at hz
    obtain ⟨hr, ha⟩ := hgz _ hz
    rw [initialOfCoords_comp_reverseCoords] at hr ha
    rw [← (initialOfCoords z).reverse_reverse]
    exact ⟨(eightSlopeRegular_reverse_iff Q _).mpr hr, (agree_reverse_iff Q _).mpr ha⟩

/-- **The order reversal preserves generic agreement**: for every field and every `Q`,
`Q^ρ` has generic agreement iff `Q` does. -/
theorem genericAgree_comp_gen_two_iff :
    GenericAgree (fun f ↦ Q (f ∘ Symmetry.gen 2)) ↔ GenericAgree Q := by
  refine ⟨fun h ↦ ?_, genericAgree_comp_gen_two Q⟩
  have hQ : (fun f ↦ (fun f ↦ Q (f ∘ Symmetry.gen 2)) (f ∘ Symmetry.gen 2)) = Q := by
    funext f
    have hid : (f ∘ Symmetry.gen 2) ∘ Symmetry.gen 2 = f := by
      funext j; exact congrArg f (Symmetry.genFun_genFun 2 j)
    simp only [hid]
  rw [← hQ]
  exact genericAgree_comp_gen_two _ h

end Reverse

end IntegrableSystems.CubeType
