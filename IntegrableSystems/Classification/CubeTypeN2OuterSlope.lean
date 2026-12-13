module

public import IntegrableSystems.Classification.CubeTypeN2Bilinear
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport

/-!
# N2 support `{1, …, 7}`: outer top slopes, a second residual family, gauge orbits

Blueprint chapter `Classification_CubeTypeN2OuterSlope`.

* `n2Difference`, `multiAffine_n2Difference`, `n2DifferencePacket`, `n2Difference_packet`,
  `not_genericAgree_n2Difference`: the difference family
  `(X₄ - X₆)(X₇ - β X₂ - γ) - α (X₁(X₄ - X₅) + X₃(X₅ - X₆))` (top slope `X₄ - X₆`) and an
  explicit regular packet on which it disagrees.
* `not_genericAgree_of_gauge_of_regular`, `not_genericAgree_of_gauge_n2Bilinear`,
  `not_genericAgree_of_gauge_n2Difference`: a regular obstruction transports along
  `GaugeRelG`, excluding the common-Möbius orbits of both explicit families.
* `polyMA_n2Difference`, `n2Difference_eq_ddForm`, `slopePoly_n2Difference`,
  `vars_n2Difference`, `rename_rho_n2Difference`, `splitDet_one/three/six_n2Difference`,
  `diag_n2Difference`, `coinDet_n2Difference`, `coinDet_rho_n2Difference`,
  `irreducible_n2Difference`: the difference family lies in the exact residual.
* `eq_ddForm_of_diag_outer_free`: the normal form `ddForm A H U V` for a top slope free of
  `X₁, X₃` with `diag₄₅ A ≠ 0`, `diag₅₆ A ≠ 0`.

Scope: exclusions of the two named families and their common-Möbius orbits over infinite
fields; residual facts for the difference family; a normal form. General top slopes, the
single-vanishing-diagonal charts and the residual orbit cover stay open. Not an N2
classification, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — the difference family -/

noncomputable section Difference

variable {K : Type*} [Field K]

/-- The **difference family**
`(X₄ - X₆)(X₇ - β X₂ - γ) - α (X₁ (X₄ - X₅) + X₃ (X₅ - X₆))`: a member of the exact N2
residual whose top slope `X₄ - X₆` is outside the `{X₂, X₅}` chart. -/
def n2Difference (α β γ : K) : MvPolynomial (Fin 8) K :=
  (X 4 - X 6) * (X 7 - C β * X 2 - C γ) -
    C α * (X 1 * (X 4 - X 5) + X 3 * (X 5 - X 6))

/-- The **packet** `(0, 0, 1, 0, 0, 0, 0, g, 1, 1, s)` for the difference family. -/
def n2DifferencePacket (g s : K) : Initial K :=
  ⟨0, 0, 1, 0, 0, 0, 0, g, 1, 1, s⟩

private theorem n2D_eval (α β γ a b c d e f g y : K) :
    evalP (n2Difference α β γ) (update (face a b c d e f g) 7 y) =
      (e - g) * (y - β * c - γ) - α * (b * (e - f) + d * (f - g)) := by
  simp [evalP, n2Difference, face]

private theorem n2D_slope (α β γ a b c d e f g : K) :
    slope (evalP (n2Difference α β γ)) (face a b c d e f g) = e - g := by
  rw [slope, n2D_eval, n2D_eval]
  ring

private theorem n2D_solve (α β γ a b c d e f g : K) :
    solve (evalP (n2Difference α β γ)) (face a b c d e f g) =
      ((e - g) * (β * c + γ) + α * (b * (e - f) + d * (f - g))) / (e - g) := by
  rw [solve, n2D_slope, n2D_eval]
  congr 1
  ring

/-- The difference family is multi-affine. -/
theorem multiAffine_n2Difference (α β γ : K) : MultiAffine (evalP (n2Difference α β γ)) := by
  intro f i y
  fin_cases i <;> simp [evalP, n2Difference] <;> ring

/-- **The packet is regular and disagrees**: if `β ≠ 0`, `s ≠ 0`, `s ≠ 1`, then
`n2DifferencePacket g s` is eight-slope regular for `n2Difference α β γ`,
`top₂ = α + β + γ`, `top₃ = β + γ`, and for `α ≠ 0` the packet does not agree. -/
theorem n2Difference_packet {α β γ g s : K} (hβ : β ≠ 0) (hs : s ≠ 0) (hs1 : s ≠ 1) :
    (n2DifferencePacket g s).EightSlopeRegular (evalP (n2Difference α β γ)) ∧
      (n2DifferencePacket g s).top₂ (evalP (n2Difference α β γ)) = α + β + γ ∧
      (n2DifferencePacket g s).top₃ (evalP (n2Difference α β γ)) = β + γ ∧
      (α ≠ 0 → ¬ (n2DifferencePacket g s).Agree (evalP (n2Difference α β γ))) := by
  set Q := evalP (n2Difference α β γ) with hQ
  set v := n2DifferencePacket g s with hv
  have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have x123 : v.x₁₂₃ Q = β + γ := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hv, n2DifferencePacket, hQ, n2D_solve]
    field_simp
    ring
  have x124 : v.x₁₂₄ Q = β + γ := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hv, n2DifferencePacket, hQ, n2D_solve]
    field_simp
    ring
  have x134 : v.x₁₃₄ Q = γ := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hv, n2DifferencePacket, hQ, n2D_solve]
    field_simp
    ring
  have x234 : v.x₂₃₄ Q = γ := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hv, n2DifferencePacket, hQ, n2D_solve]
    have : (1 : K) - s ≠ 0 := hs'
    field_simp
    ring
  have t2 : v.top₂ Q = α + β + γ := by
    simp only [Initial.top₂, Initial.faceUpper₂, x123, x124, x234]
    simp only [hv, n2DifferencePacket, hQ, n2D_solve]
    have : β + γ - γ = β := by ring
    rw [this]
    field_simp
    ring
  have t3 : v.top₃ Q = β + γ := by
    simp only [Initial.top₃, Initial.faceUpper₃, x123, x134, x234]
    simp only [hv, n2DifferencePacket, hQ, n2D_solve]
    have : β + γ - γ = β := by ring
    rw [this]
    field_simp
    ring
  refine ⟨?_, t2, t3, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, x123, x124, x134, x234]
    simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, hv, n2DifferencePacket, hQ, n2D_slope]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hβ, hs, hs']
  · rintro hα ⟨e1, e2, -⟩
    have e : v.top₂ Q = v.top₃ Q := e1.symm.trans e2
    rw [t2, t3] at e
    exact hα (by linear_combination e)

/-- **The difference family fails generic agreement**: over an infinite field, for `α ≠ 0`
and `β ≠ 0`, `¬ GenericAgree (evalP (n2Difference α β γ))` for every `γ`. -/
theorem not_genericAgree_n2Difference [Infinite K] {α β : K} (γ : K) (hα : α ≠ 0)
    (hβ : β ≠ 0) : ¬ GenericAgree (evalP (n2Difference α β γ)) := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  obtain ⟨hreg, -, -, hne⟩ := n2Difference_packet (α := α) (γ := γ) (g := 0) hβ hs.1 hs.2
  exact not_genericAgree_of_regular_disagree (multiAffine_n2Difference α β γ) _ hreg (hne hα)

end Difference

/-! ## Project-local Mathlib supplement — gauge orbits of the two families -/

section GaugeOrbits

variable {K : Type*} [Field K]

/-- **Transport of a regular obstruction**: over an infinite field, for multi-affine `Q, Q'`
with `c ≠ 0 ∨ d ≠ 0` and `GaugeRelG a b c d (homog Q) (homog Q')`, if `Q'` has an eight-slope
regular datum and fails generic agreement, so does `Q`. -/
theorem not_genericAgree_of_gauge_of_regular [Infinite K] {a b c d : K}
    {Q Q' : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hcd : c ≠ 0 ∨ d ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q'))
    (hreg : ∃ v : Initial K, v.EightSlopeRegular Q') (hn : ¬ GenericAgree Q') :
    ¬ GenericAgree Q := fun h ↦
  hn ((genericAgree_gauge_iff_regular hQ hQ' hcd hg h).mpr hreg)

/-- **The common-Möbius orbit of the bilinear family**: over an infinite field, for `ℓ ≠ 0`,
`(κ₁, κ₂) ≠ (0, 0)` and a multi-affine `Q` gauge-related to `n2Bilinear κ₁ κ₂ ℓ p`,
`¬ GenericAgree Q`. -/
theorem not_genericAgree_of_gauge_n2Bilinear [Infinite K] {a b c d κ₁ κ₂ ℓ : K} (p : K)
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hcd : c ≠ 0 ∨ d ≠ 0) (hℓ : ℓ ≠ 0)
    (hκ : κ₁ ≠ 0 ∨ κ₂ ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q)
      (homog (A := K) (evalP (n2Bilinear κ₁ κ₂ ℓ p)))) :
    ¬ GenericAgree Q := by
  classical
  obtain ⟨h, hh⟩ := Infinite.exists_notMem_finset ({0, -κ₁ / κ₂} : Finset K)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh hs
  have hqh : κ₁ + κ₂ * h ≠ 0 := by
    intro e
    by_cases h2 : κ₂ = 0
    · rw [h2, zero_mul, add_zero] at e
      exact hκ.elim (· e) (· h2)
    · exact hh.2 (by field_simp; linear_combination e)
  obtain ⟨hreg, -, -, -⟩ := n2Bilinear_packet p hℓ hqh hh.1 hqh hs.1 hs.2
  exact not_genericAgree_of_gauge_of_regular hQ (multiAffine_n2Bilinear κ₁ κ₂ ℓ p) hcd hg
    ⟨_, hreg⟩ (not_genericAgree_n2Bilinear p hℓ hκ)

/-- **The common-Möbius orbit of the difference family**: over an infinite field, for
`α ≠ 0`, `β ≠ 0` and a multi-affine `Q` gauge-related to `n2Difference α β γ`,
`¬ GenericAgree Q`. -/
theorem not_genericAgree_of_gauge_n2Difference [Infinite K] {a b c d α β : K} (γ : K)
    {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (hcd : c ≠ 0 ∨ d ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q)
      (homog (A := K) (evalP (n2Difference α β γ)))) :
    ¬ GenericAgree Q := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  obtain ⟨hreg, -, -, -⟩ := n2Difference_packet (α := α) (γ := γ) (g := 0) hβ hs.1 hs.2
  exact not_genericAgree_of_gauge_of_regular hQ (multiAffine_n2Difference α β γ) hcd hg
    ⟨_, hreg⟩ (not_genericAgree_n2Difference γ hα hβ)

end GaugeOrbits

/-! ## Project-local Mathlib supplement — the difference family lies in the residual -/

noncomputable section Residual

variable {K : Type*} [Field K]

private theorem maX (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem maC (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem maMul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  have z : ∀ {W : MvPolynomial (Fin 8) K}, v ∉ W.vars → W.degreeOf v = 0 := fun h ↦ by
    by_contra h0
    exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  by_cases hv : v ∈ S
  · rw [z fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [z fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem maAdd {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

private theorem maSub {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P - Q) ∧ (P - Q).vars ⊆ S ∪ T := by
  rw [sub_eq_add_neg]
  exact maAdd hP ⟨fun v ↦ by rw [degreeOf_neg]; exact hQ.1 v, by rw [vars_neg]; exact hQ.2⟩

private theorem ma_n2Difference (α β γ : K) :
    PolyMA (n2Difference α β γ) ∧
      (n2Difference α β γ).vars ⊆ {1, 2, 3, 4, 5, 6, 7} := by
  have h1 := maMul (maSub (maX 4) (maX 6)) (maSub (maSub (maX 7) (maMul (maC β) (maX 2)
    (by decide))) (maC γ)) (by decide)
  have h2 := maMul (maC α) (maAdd (maMul (maX 1) (maSub (maX 4) (maX 5)) (by decide))
    (maMul (maX 3) (maSub (maX 5) (maX 6)) (by decide))) (by decide)
  obtain ⟨m, hv⟩ := maSub h1 h2
  exact ⟨m, hv.trans (by decide)⟩

/-- The difference family is multi-affine as a polynomial. -/
theorem polyMA_n2Difference (α β γ : K) : PolyMA (n2Difference α β γ) :=
  (ma_n2Difference α β γ).1

/-- **Normal-form shape**: `n2Difference α β γ = ddForm (X₄ - X₆) ((X₄ - X₆)(β X₂ + γ)) α α`. -/
theorem n2Difference_eq_ddForm (α β γ : K) :
    n2Difference α β γ =
      ddForm (X 4 - X 6) ((X 4 - X 6) * (C β * X 2 + C γ)) (C α) (C α) := by
  rw [n2Difference, ddForm]
  ring

/-- **Top slope**: `slopePoly (n2Difference α β γ) = X₄ - X₆`. -/
theorem slopePoly_n2Difference (α β γ : K) :
    slopePoly (n2Difference α β γ) = X 4 - X 6 := by
  simp [slopePoly, n2Difference, update_of_ne]
  ring

/-- **Full support**: for `α ≠ 0`, `β ≠ 0`, `vars (n2Difference α β γ) = {1, …, 7}`. -/
theorem vars_n2Difference {α β : K} (γ : K) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (n2Difference α β γ).vars = {1, 2, 3, 4, 5, 6, 7} := by
  classical
  refine Finset.Subset.antisymm (ma_n2Difference α β γ).2 fun i hi ↦ ?_
  by_contra h
  have key := fun (y : Fin 8 → K) (t : K) ↦ eval_update_of_notMem_vars h y t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2Difference, update] at this
    exact hα this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2Difference, update] at this
    exact hβ this
  · have := key ![0, 0, 0, 0, 0, 1, 0, 0] 1
    simp [n2Difference, update] at this
    exact hα this
  · have := key ![0, 0, 0, 0, 0, 0, 0, γ + 1] 1
    simp [n2Difference, update] at this
  · have := key ![0, 1, 0, 0, 0, 0, 0, 0] 1
    simp [n2Difference, update] at this
    exact hα (by linear_combination this)
  · have := key ![0, 0, 0, 0, 0, 0, 0, γ + 1] 1
    simp [n2Difference, update] at this
  · have := key ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2Difference, update] at this

/-- **`ρ` negates the family**: `rename (Symmetry.gen 2) (n2Difference α β γ) =
-n2Difference α β γ`. -/
theorem rename_rho_n2Difference (α β γ : K) :
    rename (Symmetry.gen 2) (n2Difference α β γ) = -n2Difference α β γ := by
  have g1 : (Symmetry.gen 2) 1 = 3 := rfl
  have g2 : (Symmetry.gen 2) 2 = 2 := rfl
  have g3 : (Symmetry.gen 2) 3 = 1 := rfl
  have g4 : (Symmetry.gen 2) 4 = 6 := rfl
  have g5 : (Symmetry.gen 2) 5 = 5 := rfl
  have g6 : (Symmetry.gen 2) 6 = 4 := rfl
  have g7 : (Symmetry.gen 2) 7 = 7 := rfl
  simp only [n2Difference, map_sub, map_add, map_mul, rename_X, rename_C, g1, g2, g3, g4, g5,
    g6, g7]
  ring

/-- **Split determinant `D₁`**: `D₁ (n2Difference α β γ) = -α (X₄ - X₆)(X₄ - X₅)`. -/
theorem splitDet_one_n2Difference [Infinite K] (α β γ : K) :
    splitA₀ (n2Difference α β γ) 1 * splitB₁ (n2Difference α β γ) 1 -
        splitA₁ (n2Difference α β γ) 1 * splitB₀ (n2Difference α β γ) 1 =
      -(C α * (X 4 - X 6) * (X 4 - X 5)) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_splitDet_eq (polyMA_n2Difference α β γ) (by decide)]
  simp [slope, evalP, n2Difference, update]
  ring

/-- **Split determinant `D₃`**: `D₃ (n2Difference α β γ) = -α (X₄ - X₆)(X₅ - X₆)`. -/
theorem splitDet_three_n2Difference [Infinite K] (α β γ : K) :
    splitA₀ (n2Difference α β γ) 3 * splitB₁ (n2Difference α β γ) 3 -
        splitA₁ (n2Difference α β γ) 3 * splitB₀ (n2Difference α β γ) 3 =
      -(C α * (X 4 - X 6) * (X 5 - X 6)) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_splitDet_eq (polyMA_n2Difference α β γ) (by decide)]
  simp [slope, evalP, n2Difference, update]
  ring

/-- **Split determinant `D₆`**: `D₆ (n2Difference α β γ) = α (X₃ - X₁)(X₄ - X₅)`. -/
theorem splitDet_six_n2Difference [Infinite K] (α β γ : K) :
    splitA₀ (n2Difference α β γ) 6 * splitB₁ (n2Difference α β γ) 6 -
        splitA₁ (n2Difference α β γ) 6 * splitB₀ (n2Difference α β γ) 6 =
      C α * (X 3 - X 1) * (X 4 - X 5) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_splitDet_eq (polyMA_n2Difference α β γ) (by decide)]
  simp [slope, evalP, n2Difference, update]
  ring

/-- **Both diagonal conditions**: `diag₄₅ D₁ = 0` and `diag₅₆ D₃ = 0` for the difference
family. -/
theorem diag_n2Difference [Infinite K] (α β γ : K) :
    diag₄₅ (splitA₀ (n2Difference α β γ) 1 * splitB₁ (n2Difference α β γ) 1 -
        splitA₁ (n2Difference α β γ) 1 * splitB₀ (n2Difference α β γ) 1) = 0 ∧
      diag₅₆ (splitA₀ (n2Difference α β γ) 3 * splitB₁ (n2Difference α β γ) 3 -
        splitA₁ (n2Difference α β γ) 3 * splitB₀ (n2Difference α β γ) 3) = 0 := by
  rw [splitDet_one_n2Difference, splitDet_three_n2Difference]
  constructor
  · simp [diag₄₅, update_of_ne]
  · simp [diag₅₆, update_of_ne]

private theorem coinDet_aux [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {ε α β γ : K} (hε : ε ≠ 0)
    (hsl : ∀ a b c d e f g : K, slope (evalP R) (face a b c d e f g) = ε * (e - g))
    (hso : ∀ a b c d e f g : K, e - g ≠ 0 → solve (evalP R) (face a b c d e f g) =
      ((e - g) * (β * c + γ) + α * (b * (e - f) + d * (f - g))) / (e - g))
    (hD : splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6 =
      C α * (X 3 - X 1) * (X 4 - X 5)) :
    coinDet R = 0 := by
  have hX : ∀ i j : Fin 11, i ≠ j → (X i - X j : MvPolynomial (Fin 11) K) ≠ 0 := fun i j h ↦
    sub_ne_zero.mpr ((X_injective (σ := Fin 11) (R := K)).ne h)
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ((X 5 - X 6) * (X 5 - X 7) : MvPolynomial (Fin 11) K))
    (mul_ne_zero (hX 5 6 (by decide)) (hX 5 7 (by decide))) fun z hz ↦ ?_
  simp only [map_mul, map_sub, eval_X] at hz
  have h56 : z 5 - z 6 ≠ 0 := left_ne_zero_of_mul hz
  have h57 : z 5 - z 7 ≠ 0 := right_ne_zero_of_mul hz
  have l0 : (initialOfCoords (coinPt₁₂ z)).lowerFace 0 =
      face (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 6) := by
    funext k
    fin_cases k <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords,
      coinPt₁₂]
  have l1 : (initialOfCoords (coinPt₁₂ z)).lowerFace 1 =
      face (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 7) := by
    funext k
    fin_cases k <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords,
      coinPt₁₂]
  have hw : solve (evalP R) (face (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 6)) =
      solve (evalP R) (face (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 7)) := by
    rw [hso _ _ _ _ _ _ _ h56, hso _ _ _ _ _ _ _ h57]
    field_simp
    ring
  rw [eval_coinDet hR z (by rw [l0, hsl]; exact mul_ne_zero hε h56)
    (by rw [l1, hsl]; exact mul_ne_zero hε h57), l0, l1, hD, hw]
  simp

/-- **`Δ(R) = 0`** for the difference family (over an infinite field). -/
theorem coinDet_n2Difference [Infinite K] (α β γ : K) : coinDet (n2Difference α β γ) = 0 :=
  coinDet_aux (polyMA_n2Difference α β γ) (ε := 1) (α := α) (β := β) (γ := γ) one_ne_zero
    (fun a b c d e f g ↦ by rw [n2D_slope, one_mul])
    (fun a b c d e f g _ ↦ n2D_solve α β γ a b c d e f g) (splitDet_six_n2Difference α β γ)

/-- **`Δ(ρ R) = 0`** for the difference family, `ρ = Symmetry.gen 2` (over an infinite
field). -/
theorem coinDet_rho_n2Difference [Infinite K] (α β γ : K) :
    coinDet (rename (Symmetry.gen 2) (n2Difference α β γ)) = 0 := by
  rw [rename_rho_n2Difference]
  have hm : PolyMA (-n2Difference α β γ) := fun v ↦ by
    rw [degreeOf_neg]; exact polyMA_n2Difference α β γ v
  have hev : evalP (-n2Difference α β γ) = fun f ↦ -evalP (n2Difference α β γ) f := by
    funext f; simp [evalP]
  refine coinDet_aux hm (ε := -1) (α := α) (β := β) (γ := γ) (by norm_num)
    (fun a b c d e f g ↦ ?_) (fun a b c d e f g h ↦ ?_) ?_
  · rw [hev, slope]
    have := n2D_slope α β γ a b c d e f g
    rw [slope] at this
    linear_combination -this
  · rw [hev, solve, slope, ← n2D_solve, solve, slope]
    rw [neg_neg, neg_sub_neg, ← neg_sub, div_neg, neg_div]
  · apply MvPolynomial.funext
    intro f
    rw [eval_splitDet_eq hm (by decide)]
    simp [slope, evalP, n2Difference, update]
    ring

private theorem aeval_update_seven_eq {P : MvPolynomial (Fin 8) K}
    (hP : (7 : Fin 8) ∉ P.vars) (c : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c) P = P := by
  conv_rhs => rw [← aeval_X_left_apply P]
  rw [aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ 7 := by
    rintro rfl
    exact hP ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

/-- A factor of the difference family free of `X₇` is a unit (for `α ≠ 0`). -/
private theorem isUnit_of_n2Difference_eq_mul {α : K} (β γ : K) (hα : α ≠ 0)
    {P Q : MvPolynomial (Fin 8) K} (hPQ : n2Difference α β γ = P * Q) (hP7 : P.degreeOf 7 = 0) :
    IsUnit P := by
  have hP7' : (7 : Fin 8) ∉ P.vars := fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) hP7
  set S := aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) Q -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q with hS
  have hA : (X 4 - X 6 : MvPolynomial (Fin 8) K) = P * S := by
    rw [← slopePoly_n2Difference α β γ, slopePoly, hPQ, map_mul, map_mul,
      aeval_update_seven_eq hP7', aeval_update_seven_eq hP7', hS]
    ring
  have hB : constPoly (n2Difference α β γ) =
      P * aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) Q := by
    rw [constPoly, hPQ, map_mul, aeval_update_seven_eq hP7']
  have hBf : constPoly (n2Difference α β γ) =
      -((X 4 - X 6) * (C β * X 2 + C γ)) - C α * (X 1 * (X 4 - X 5) + X 3 * (X 5 - X 6)) := by
    simp [constPoly, n2Difference, update_of_ne]
    ring
  have h46 : (X 4 - X 6 : MvPolynomial (Fin 8) K) ≠ 0 :=
    sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne (by decide))
  have hP0 : P ≠ 0 := left_ne_zero_of_mul (hA ▸ h46)
  have hS0 : S ≠ 0 := right_ne_zero_of_mul (hA ▸ h46)
  have htd := totalDegree_mul_of_isDomain hP0 hS0
  rw [← hA] at htd
  have hle : (X 4 - X 6 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_neg, totalDegree_X]
  rcases (by omega : P.totalDegree = 0 ∨ S.totalDegree = 0) with h | h
  · rw [totalDegree_eq_zero_iff_eq_C] at h
    have hc : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [h, hc, C_0])
    rw [h]
    exact (Ne.isUnit hc).map C
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have hs : S.coeff 0 ≠ 0 := fun hc ↦ hS0 (by rw [h, hc, C_0])
    set x : Fin 8 → K := ![0, 1, 0, 0, 0, 1, 0, 0] with hx
    have e1 := congrArg (MvPolynomial.eval x) hA
    rw [h] at e1
    simp only [map_sub, map_mul, eval_X, eval_C, hx] at e1
    have hPx : eval x P = 0 := by
      have : eval x P * S.coeff 0 = 0 := by
        rw [← e1]; simp
      exact (mul_eq_zero.mp this).resolve_right hs
    have e2 := congrArg (MvPolynomial.eval x) (hB.symm.trans hBf)
    rw [map_mul, hPx, zero_mul] at e2
    simp [hx] at e2
    exact hα (by linear_combination -e2)

/-- **Irreducibility**: for `α ≠ 0`, `n2Difference α β γ` is irreducible. -/
theorem irreducible_n2Difference {α : K} (β γ : K) (hα : α ≠ 0) :
    Irreducible (n2Difference α β γ) := by
  classical
  have h7 : (7 : Fin 8) ∈ (n2Difference α β γ).vars := by
    by_contra h
    have := eval_update_of_notMem_vars h ![0, 0, 0, 0, 1, 0, 0, 0] 1
    simp [n2Difference, update] at this
  have hR0 : n2Difference α β γ ≠ 0 := fun h ↦ by simp [h] at h7
  have hdeg : (n2Difference α β γ).degreeOf 7 ≤ 1 := polyMA_n2Difference α β γ 7
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · exact (mem_vars_iff_degreeOf_ne_zero.mp h7) (degreeOf_eq_zero_of_isUnit hu 7)
  · have ha : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hR0)
    have hb : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hR0)
    have hd := degreeOf_mul_eq (n := 7) ha hb
    rw [← hab] at hd
    rcases (by omega : a.degreeOf 7 = 0 ∨ b.degreeOf 7 = 0) with h | h
    · exact Or.inl (isUnit_of_n2Difference_eq_mul β γ hα hab h)
    · exact Or.inr (isUnit_of_n2Difference_eq_mul β γ hα (hab.trans (mul_comm a b)) h)

end Residual

/-! ## Project-local Mathlib supplement — the normal form for a top slope free of `X₁, X₃` -/

noncomputable section NormalFormOuter

variable {K : Type*} [Field K]

private theorem notMemAdd {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p + q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMemSub {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p - q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMemMul {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMemX {σ : Type*} {k j : σ} (h : k ≠ j) :
    k ∉ (X j : MvPolynomial σ K).vars := by
  classical
  rw [vars_X]
  simpa using h

private theorem notMemSplitB₀ {Q : MvPolynomial (Fin 8) K} {t w : Fin 8}
    (hw : w = t ∨ w = 7 ∨ w ∉ Q.vars) : w ∉ (splitB₀ Q t).vars := fun h ↦ by
  have := (vars_split_subset (R := Q) (t := t)).2.2.1 h
  simp only [Finset.mem_erase] at this
  rcases hw with rfl | rfl | hw
  · exact this.2.1 rfl
  · exact this.1 rfl
  · exact hw this.2.2

private theorem notMemSplitB₁ {Q : MvPolynomial (Fin 8) K} {t w : Fin 8}
    (hw : w = t ∨ w = 7 ∨ w ∉ Q.vars) : w ∉ (splitB₁ Q t).vars := fun h ↦ by
  have := (vars_split_subset (R := Q) (t := t)).2.2.2 h
  simp only [Finset.mem_erase] at this
  rcases hw with rfl | rfl | hw
  · exact this.2.1 rfl
  · exact this.1 rfl
  · exact hw this.2.2

private theorem memSplitB₀ {Q : MvPolynomial (Fin 8) K} {t v : Fin 8}
    (h : v ∈ (splitB₀ Q t).vars) : v ≠ t ∧ v ≠ 7 ∧ v ∈ Q.vars := by
  have := (vars_split_subset (R := Q) (t := t)).2.2.1 h
  simp only [Finset.mem_erase] at this
  exact ⟨this.2.1, this.1, this.2.2⟩

private theorem memSplitB₁ {Q : MvPolynomial (Fin 8) K} {t v : Fin 8}
    (h : v ∈ (splitB₁ Q t).vars) : v ≠ t ∧ v ≠ 7 ∧ v ∈ Q.vars := by
  have := (vars_split_subset (R := Q) (t := t)).2.2.2 h
  simp only [Finset.mem_erase] at this
  exact ⟨this.2.1, this.1, this.2.2⟩

/-- **Normal form for a top slope free of `X₁, X₃` with good diagonals**: over an infinite
field, a multi-affine `R` with `0 ∉ vars R`, top slope `A = slopePoly R` in `X₂, X₄, X₅, X₆`
with `diag₄₅ A ≠ 0`, `diag₅₆ A ≠ 0`, `diag₄₅ D₁ = 0` and `diag₅₆ D₃ = 0` is `ddForm A H U V`
with multi-affine `H, U, V`, `vars H ⊆ {2,4,5,6}`, `vars U ⊆ {2,6}`, `vars V ⊆ {2,4}`. -/
theorem eq_ddForm_of_diag_outer_free [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h0 : (0 : Fin 8) ∉ R.vars) (hA : (slopePoly R).vars ⊆ {2, 4, 5, 6})
    (hA45 : diag₄₅ (slopePoly R) ≠ 0) (hA56 : diag₅₆ (slopePoly R) ≠ 0)
    (h1 : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0)
    (h3 : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0) :
    ∃ H U V : MvPolynomial (Fin 8) K, PolyMA H ∧ PolyMA U ∧ PolyMA V ∧
      H.vars ⊆ {2, 4, 5, 6} ∧ U.vars ⊆ {2, 6} ∧ V.vars ⊆ {2, 4} ∧
      R = ddForm (slopePoly R) H U V := by
  have nA1 : (1 : Fin 8) ∉ (slopePoly R).vars := fun h ↦ by simpa using hA h
  have nA3 : (3 : Fin 8) ∉ (slopePoly R).vars := fun h ↦ by simpa using hA h
  obtain ⟨a01, a11⟩ := splitA_eq_of_slope hR (t := 1) (by decide) nA1
  obtain ⟨a03, a13⟩ := splitA_eq_of_slope hR (t := 3) (by decide) nA3
  set P1 := splitB₁ R 1 with hP1
  set P3 := splitB₁ R 3 with hP3
  set P0 := splitB₀ R 1 with hP0
  have hd1 : diag₄₅ P1 = 0 := by
    rw [a01, a11, zero_mul, sub_zero, map_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hA45
  have hd3 : diag₅₆ P3 = 0 := by
    rw [a03, a13, zero_mul, sub_zero, map_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left hA56
  have m1 : PolyMA P1 := polyMA_splitB₁ R 1
  have m3 : PolyMA P3 := polyMA_splitB₁ R 3
  have n71 : (7 : Fin 8) ∉ P1.vars := notMemSplitB₁ (Or.inr (Or.inl rfl))
  have n73 : (7 : Fin 8) ∉ P3.vars := notMemSplitB₁ (Or.inr (Or.inl rfl))
  obtain ⟨k1, k1'⟩ := eq_mul_of_diag₄₅_eq_zero m1 n71 hd1
  obtain ⟨k3, k3'⟩ := eq_mul_of_diag₅₆_eq_zero m3 n73 hd3
  set e1 := splitB₁ P1 5 with he1
  set g := splitB₁ P3 6 with hg
  set a := splitB₀ P0 3 with ha
  set b := splitB₁ P0 3 with hb
  set c := splitB₀ P1 3 with hc
  set d := splitB₁ P1 3 with hd
  set f0 := splitB₀ e1 3 with hf0
  set f1 := splitB₁ e1 3 with hf1
  set g0 := splitB₀ g 1 with hg0
  set g1 := splitB₁ g 1 with hg1
  have eP0 : P0 = a + b * X 3 :=
    eq_splitB (polyMA_splitB₀ R 1) (notMemSplitB₀ (Or.inr (Or.inl rfl))) (by decide)
  have eP1 : P1 = c + d * X 3 := eq_splitB m1 n71 (by decide)
  have ee1 : e1 = f0 + f1 * X 3 :=
    eq_splitB (polyMA_splitB₁ P1 5) (notMemSplitB₁ (Or.inr (Or.inl rfl))) (by decide)
  have eg : g = g0 + g1 * X 1 :=
    eq_splitB (polyMA_splitB₁ P3 6) (notMemSplitB₁ (Or.inr (Or.inl rfl))) (by decide)
  have c1 : constPoly R = P0 + P1 * X 1 := constPoly_eq_split hR (by decide)
  have c3 : constPoly R = splitB₀ R 3 + P3 * X 3 := constPoly_eq_split hR (by decide)
  have x3 : ∀ j : Fin 8, j ≠ 3 → (3 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMemX (Ne.symm hj)
  have na : (3 : Fin 8) ∉ a.vars := notMemSplitB₀ (Or.inl rfl)
  have nb : (3 : Fin 8) ∉ b.vars := notMemSplitB₁ (Or.inl rfl)
  have nc : (3 : Fin 8) ∉ c.vars := notMemSplitB₀ (Or.inl rfl)
  have nd : (3 : Fin 8) ∉ d.vars := notMemSplitB₁ (Or.inl rfl)
  have u3 := eq_of_add_mul_X_eq (k := (3 : Fin 8)) (p₀ := a + c * X 1) (p₁ := b + d * X 1)
    (q₀ := splitB₀ R 3) (q₁ := P3) (notMemAdd na (notMemMul nc (x3 1 (by decide))))
    (notMemAdd nb (notMemMul nd (x3 1 (by decide)))) (notMemSplitB₀ (Or.inl rfl))
    (notMemSplitB₁ (Or.inl rfl)) (by rw [← c3, c1, eP0, eP1]; ring)
  have nX54 : (3 : Fin 8) ∉ (X 5 - X 4 : MvPolynomial (Fin 8) K).vars :=
    notMemSub (x3 5 (by decide)) (x3 4 (by decide))
  have u1 := eq_of_add_mul_X_eq (k := (3 : Fin 8)) (p₀ := (X 5 - X 4) * f0)
    (p₁ := (X 5 - X 4) * f1) (q₀ := c) (q₁ := d)
    (notMemMul nX54 (notMemSplitB₀ (Or.inl rfl)))
    (notMemMul nX54 (notMemSplitB₁ (Or.inl rfl))) nc nd (by rw [← eP1, k1, ee1]; ring)
  have x1 : ∀ j : Fin 8, j ≠ 1 → (1 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMemX (Ne.symm hj)
  have nX65 : (1 : Fin 8) ∉ (X 6 - X 5 : MvPolynomial (Fin 8) K).vars :=
    notMemSub (x1 6 (by decide)) (x1 5 (by decide))
  have nb1 : (1 : Fin 8) ∉ b.vars := notMemSplitB₁ (Or.inr (Or.inr fun h ↦
    (memSplitB₀ h).1 rfl))
  have nd1 : (1 : Fin 8) ∉ d.vars := notMemSplitB₁ (Or.inr (Or.inr fun h ↦
    (memSplitB₁ h).1 rfl))
  have u3' := eq_of_add_mul_X_eq (k := (1 : Fin 8)) (p₀ := (X 6 - X 5) * g0)
    (p₁ := (X 6 - X 5) * g1) (q₀ := b) (q₁ := d)
    (notMemMul nX65 (notMemSplitB₀ (Or.inl rfl)))
    (notMemMul nX65 (notMemSplitB₁ (Or.inl rfl))) nb1 nd1 (by rw [u3.2, k3, eg]; ring)
  have x5 : ∀ j : Fin 8, j ≠ 5 → (5 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMemX (Ne.symm hj)
  have nf1 : (5 : Fin 8) ∉ f1.vars := notMemSplitB₁ (Or.inr (Or.inr fun h ↦
    (memSplitB₁ h).1 rfl))
  have ng1 : (5 : Fin 8) ∉ g1.vars := notMemSplitB₁ (Or.inr (Or.inr k3'))
  have u5 := eq_of_add_mul_X_eq (k := (5 : Fin 8)) (p₀ := -(X 4 * f1)) (p₁ := f1)
    (q₀ := X 6 * g1) (q₁ := -g1) (fun h ↦ by
      rw [vars_neg] at h; exact notMemMul (x5 4 (by decide)) nf1 h) nf1
    (notMemMul (x5 6 (by decide)) ng1) (fun h ↦ by rw [vars_neg] at h; exact ng1 h)
    (by linear_combination u1.2 - u3'.2)
  have hg10 : g1 = 0 := by
    have e : (X 4 - X 6 : MvPolynomial (Fin 8) K) * g1 = 0 := by
      linear_combination u5.1 + X 4 * u5.2
    refine (mul_eq_zero.mp e).resolve_left ?_
    exact sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne (by decide))
  have hd0 : d = 0 := by rw [← u3'.2, hg10, mul_zero]
  refine ⟨-a, f0, g0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [degreeOf_neg]; exact polyMA_splitB₀ P0 3 v
  · exact polyMA_splitB₀ e1 3
  · exact polyMA_splitB₀ g 1
  · intro v hv
    rw [vars_neg] at hv
    obtain ⟨v3, v7, hv⟩ := memSplitB₀ hv
    obtain ⟨v1, -, hv⟩ := memSplitB₀ hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 7 →
      w ∈ ({2, 4, 5, 6} : Finset (Fin 8))) v v0 v1 v3 v7
  · intro v hv
    obtain ⟨v3, v7, hv⟩ := memSplitB₀ hv
    have v4 : v ≠ 4 := fun h ↦ k1' (h ▸ hv)
    obtain ⟨v5, -, hv⟩ := memSplitB₁ hv
    obtain ⟨v1, -, hv⟩ := memSplitB₁ hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 4 → w ≠ 5 → w ≠ 7 →
      w ∈ ({2, 6} : Finset (Fin 8))) v v0 v1 v3 v4 v5 v7
  · intro v hv
    obtain ⟨v1, v7, hv⟩ := memSplitB₀ hv
    have v5 : v ≠ 5 := fun h ↦ k3' (h ▸ hv)
    obtain ⟨v6, -, hv⟩ := memSplitB₁ hv
    obtain ⟨v3, -, hv⟩ := memSplitB₁ hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 5 → w ≠ 6 → w ≠ 7 →
      w ∈ ({2, 4} : Finset (Fin 8))) v v0 v1 v3 v5 v6 v7
  · conv_lhs => rw [eq_slopePoly_constPoly hR, c1, eP0, eP1, hd0, ← u1.1, ← u3'.1]
    rw [ddForm]
    ring

end NormalFormOuter

end IntegrableSystems.CubeType
