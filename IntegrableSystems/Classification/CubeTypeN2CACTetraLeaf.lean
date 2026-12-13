module

public import IntegrableSystems.Classification.CubeTypeN2CACCover
public import IntegrableSystems.Classification.CubeTypeN2CACMobius
public import IntegrableSystems.Classification.CubeTypeN2CACRecip
public import IntegrableSystems.Classification.CubeTypeN2CACRegular
public import IntegrableSystems.Classification.CubeTypeN2CACTetra
public import IntegrableSystems.Classification.CubeTypeN2CACMonomial
public import IntegrableSystems.Classification.BollSystemClear

/-!
# The tetrahedron property of CAC leaves (S3.TD, single equation)

Blueprint chapter `Classification_CubeTypeN2CACTetraLeaf`.

* `mobPull4_ne_zero`: the common Möbius pullback of a nonzero multi-affine polynomial is nonzero.
* `single_mobPull4_tetrahedron` (`Infinite K`): with regular data for `single q` and for
  `single q'`, `q' = mobPull4 q u v w z`, Boll's tetrahedron property passes from `single q` to
  `single q'`.
* `single_mobPull4_tetrahedron_iff_of_det` (`Infinite K`, `q` irreducible with all four
  variables): the property of `single q'` is that of `single q`.
* `CACTetraForm`: the tetrahedron-type CAC normal forms (affine with `αβ(α + β) = 0`,
  `monoQuadC`, `monoQuadD`); `tetrahedron_iff_of_cacLeaf`: a CAC leaf `q` has the property iff
  some common Möbius pullback is a `CACTetraForm`; `not_tetrahedron_of_mobPull4_eq`: leaves
  pulled back to `monoQuadA/B` or to the affine rule with `αβ(α + β) ≠ 0` lack it.

Scope: transport of Boll's tetrahedron property under common Möbius maps and the tetrahedron
dichotomy of the CAC leaves; no classification; not N2, O2 or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — tetrahedron transport -/

private theorem tl_mobPull4_zero (u v w z : K) :
    mobPull4 (0 : MvPolynomial (Fin 4) K) u v w z = 0 := by
  simp [mobPull4, quadPull]

/-- The common Möbius pullback (nonzero determinant) of a nonzero multi-affine polynomial is
nonzero. Project-local (tetrahedron transport). -/
theorem mobPull4_ne_zero {W : MvPolynomial (Fin 4) K} (hW : ∀ i, W.degreeOf i ≤ 1)
    {u v w z : K} (hdet : u * z - v * w ≠ 0) (h : W ≠ 0) : mobPull4 W u v w z ≠ 0 := by
  intro h0
  have e := mobPull4_mobPull4_inv hW hdet
  rw [h0, tl_mobPull4_zero] at e
  exact h ((mul_eq_zero.1 e.symm).resolve_left (C_ne_zero.2 (pow_ne_zero 4 hdet)))

private theorem tl_lin_sub_ne_zero {u v w z : K} (hdet : u * z - v * w ≠ 0) (i : Fin 4) :
    (C u - C w * X i : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have e0 := congrArg (eval 0) h
  have e1 := congrArg (eval fun _ ↦ (1 : K)) h
  simp only [map_sub, map_mul, eval_C, eval_X, map_zero, Pi.zero_apply, mul_zero, sub_zero,
    mul_one] at e0 e1
  apply hdet
  rw [e0, zero_sub, neg_eq_zero] at e1
  rw [e0, e1]
  ring

private theorem tl_ratAt_mobMap {u v w z : K} {y₀ : Fin 4 → K} (i : Fin 4)
    (h : w * y₀ i + z ≠ 0) : RatAt y₀ (fun p ↦ mobMap u v w z (p i)) :=
  (((ratAt_const y₀ u).mul (ratAt_coord y₀ i)).add (ratAt_const y₀ v)).div
    (((ratAt_const y₀ w).mul (ratAt_coord y₀ i)).add (ratAt_const y₀ z)) h

private theorem tl_mobPull4_lower {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {u v w z : K} (hdet : u * z - v * w ≠ 0) {y : Fin 4 → K} (hy : ∀ i, w * y i + z ≠ 0)
    (hx : (BollSystem.single q).Regular (fun i ↦ mobMap u v w z (y i)))
    (hy' : (BollSystem.single (mobPull4 q u v w z)).Regular y) :
    (w * (BollSystem.single (mobPull4 q u v w z)).x₁₂ y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₁₂ y) =
          (BollSystem.single q).x₁₂ (fun i ↦ mobMap u v w z (y i))) ∧
      (w * (BollSystem.single (mobPull4 q u v w z)).x₁₃ y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₁₃ y) =
          (BollSystem.single q).x₁₃ (fun i ↦ mobMap u v w z (y i))) ∧
      (w * (BollSystem.single (mobPull4 q u v w z)).x₂₃ y + z ≠ 0 ∧
        mobMap u v w z ((BollSystem.single (mobPull4 q u v w z)).x₂₃ y) =
          (BollSystem.single q).x₂₃ (fun i ↦ mobMap u v w z (y i))) :=
  ⟨q4Solve_mobPull4 hq hdet (hy 0) (hy 1) (hy 2) hx.1 hy'.1,
    q4Solve_mobPull4 hq hdet (hy 0) (hy 1) (hy 3) hx.2.2.1 hy'.2.2.1,
    q4Solve_mobPull4 hq hdet (hy 0) (hy 2) (hy 3) hx.2.1 hy'.2.1⟩

/-- **Transport of the tetrahedron property.** Over an infinite field, for multi-affine `q` and
a common Möbius map with nonzero determinant, if `single q` and `single q'`
(`q' = mobPull4 q u v w z`) both have a regular datum and `single q` has Boll's tetrahedron
property, so does `single q'` (witnesses: the pullbacks of the witnesses of `q`).
Project-local (tetrahedron transport). -/
theorem single_mobPull4_tetrahedron [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) {u v w z : K} (hdet : u * z - v * w ≠ 0)
    (hreg₀ : ∃ d, (BollSystem.single q).Regular d)
    (hreg : ∃ d, (BollSystem.single (mobPull4 q u v w z)).Regular d)
    (hT : (BollSystem.single q).Tetrahedron) :
    (BollSystem.single (mobPull4 q u v w z)).Tetrahedron := by
  obtain ⟨W, Wb, hW0, hWb0, hW, hWb, hrel⟩ := hT
  have hMA' : ∀ j i, ((BollSystem.single (mobPull4 q u v w z)).face j).degreeOf i ≤ 1 :=
    fun j i ↦ by rw [BollSystem.face_single]; exact mobPull4_degreeOf_le q u v w z i
  have hMA : ∀ j i, ((BollSystem.single q).face j).degreeOf i ≤ 1 :=
    fun j i ↦ by rw [BollSystem.face_single]; exact hq i
  -- a good point `x` for `single q`, off the image of the pole
  set R := (BollSystem.single q).clrRegPoly with hRdef
  have hR : R ≠ 0 := BollSystem.clrRegPoly_ne_zero hMA hreg₀
  have hH : R * ∏ i, (C u - C w * X i : MvPolynomial (Fin 4) K) ≠ 0 :=
    mul_ne_zero hR (Finset.prod_ne_zero_iff.2 fun i _ ↦ tl_lin_sub_ne_zero hdet i)
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.2 hH
  rw [map_mul, map_prod] at hx
  have hxR : eval x R ≠ 0 := left_ne_zero_of_mul hx
  have hxi : ∀ i, u - w * x i ≠ 0 := fun i ↦ by
    have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ i)
    simpa using this
  set y₀ : Fin 4 → K := fun i ↦ (z * x i - v) / (u - w * x i) with hy₀
  have hl₀ : ∀ i, w * y₀ i + z ≠ 0 := fun i ↦ by
    have e : w * y₀ i + z = (u * z - v * w) / (u - w * x i) := by
      have h := hxi i
      simp only [hy₀]
      field_simp
      ring
    rw [e]
    exact div_ne_zero hdet (hxi i)
  have hm₀ : (fun i ↦ mobMap u v w z (y₀ i)) = x := by
    funext i
    rw [mobMap, div_eq_iff (hl₀ i)]
    have h : y₀ i * (u - w * x i) = z * x i - v := div_mul_cancel₀ _ (hxi i)
    linear_combination h
  -- a principal open of good points
  have hG : RatAt y₀ (fun p ↦ eval p (∏ i, (C w * X i + C z : MvPolynomial (Fin 4) K)) *
      eval (fun i ↦ mobMap u v w z (p i)) R) :=
    (ratAt_poly y₀ _).mul (RatAt.eval_comp R fun i ↦ tl_ratAt_mobMap i (hl₀ i))
  have hG₀ : eval y₀ (∏ i, (C w * X i + C z : MvPolynomial (Fin 4) K)) *
      eval (fun i ↦ mobMap u v w z (y₀ i)) R ≠ 0 := by
    rw [hm₀, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_) hxR
    simpa using hl₀ i
  obtain ⟨HG, hHG₀, hHG⟩ := hG.exists_open_ne_zero hG₀
  have hHG0 : HG ≠ 0 := fun e ↦ hHG₀ (by rw [e, map_zero])
  have hF : (BollSystem.single (mobPull4 q u v w z)).clrRegPoly * HG ≠ 0 :=
    mul_ne_zero (BollSystem.clrRegPoly_ne_zero hMA' hreg) hHG0
  -- on the good locus both pulled-back relations hold
  have key : ∀ p, eval p ((BollSystem.single (mobPull4 q u v w z)).clrRegPoly * HG) ≠ 0 →
      (BollSystem.single (mobPull4 q u v w z)).Regular p ∧
        eval ![p 0, (BollSystem.single (mobPull4 q u v w z)).x₁₂ p,
          (BollSystem.single (mobPull4 q u v w z)).x₁₃ p,
          (BollSystem.single (mobPull4 q u v w z)).x₂₃ p] (mobPull4 W u v w z) = 0 ∧
        eval ![p 1, p 2, p 3, (BollSystem.single (mobPull4 q u v w z)).topA p]
          (mobPull4 Wb u v w z) = 0 := by
    intro p hp
    rw [map_mul] at hp
    have hreg' := (BollSystem.regular_iff_eval_clrRegPoly_ne_zero hMA' p).2
      (left_ne_zero_of_mul hp)
    have hGp := hHG p (right_ne_zero_of_mul hp)
    have hlp : ∀ i, w * p i + z ≠ 0 := fun i ↦ by
      have := Finset.prod_ne_zero_iff.1 (by simpa [map_prod] using left_ne_zero_of_mul hGp) i
        (Finset.mem_univ i)
      simpa using this
    have hxp := (BollSystem.regular_iff_eval_clrRegPoly_ne_zero hMA _).2
      (right_ne_zero_of_mul hGp)
    obtain ⟨l12, l13, l23⟩ := tl_mobPull4_lower hq hdet hlp hxp hreg'
    obtain ⟨tA, -, -⟩ := single_mobPull4_tops hq hdet hlp hxp hreg'
    obtain ⟨r1, r2⟩ := hrel _ hxp
    refine ⟨hreg', ?_, ?_⟩
    · have hv : ∀ i, w * ![p 0, (BollSystem.single (mobPull4 q u v w z)).x₁₂ p,
          (BollSystem.single (mobPull4 q u v w z)).x₁₃ p,
          (BollSystem.single (mobPull4 q u v w z)).x₂₃ p] i + z ≠ 0 := by
        intro i
        fin_cases i
        exacts [hlp 0, l12.1, l13.1, l23.1]
      rw [eval_mobPull4_of_ne hW hv]
      refine mul_eq_zero_of_right _ (Eq.trans (congrArg (fun f ↦ eval f W) ?_) r1)
      funext i
      fin_cases i
      exacts [rfl, l12.2, l13.2, l23.2]
    · have hv : ∀ i, w * ![p 1, p 2, p 3,
          (BollSystem.single (mobPull4 q u v w z)).topA p] i + z ≠ 0 := by
        intro i
        fin_cases i
        exacts [hlp 1, hlp 2, hlp 3, tA.1]
      rw [eval_mobPull4_of_ne hWb hv]
      refine mul_eq_zero_of_right _ (Eq.trans (congrArg (fun f ↦ eval f Wb) ?_) r2)
      funext i
      fin_cases i
      exacts [rfl, rfl, rfl, tA.2]
  have hW' := mobPull4_degreeOf_le W u v w z
  have hWb' := mobPull4_degreeOf_le Wb u v w z
  refine ⟨mobPull4 W u v w z, mobPull4 Wb u v w z, mobPull4_ne_zero hW hdet hW0,
    mobPull4_ne_zero hWb hdet hWb0, hW', hWb', ?_⟩
  refine BollSystem.tetra_of_clrTetra_eq_zero hMA' hW' hWb' ?_ ?_
  · refine eq_zero_of_eval_eq_zero_on_nonzero_locus hF fun p hp ↦ ?_
    obtain ⟨hr, e1, -⟩ := key p hp
    rw [BollSystem.eval_clrTetraEven hW' p hr.1 hr.2.1 hr.2.2.1, e1, mul_zero]
  · refine eq_zero_of_eval_eq_zero_on_nonzero_locus hF fun p hp ↦ ?_
    obtain ⟨hr, -, e2⟩ := key p hp
    rw [BollSystem.eval_clrTetraOdd hMA' hWb' hr, e2, mul_zero]

/-- **Tetrahedron property under common Möbius maps.** Over an infinite field, for multi-affine
irreducible `q` with all four variables and `u z - v w ≠ 0`, `single (mobPull4 q u v w z)` has
the tetrahedron property iff `single q` has it. Project-local (tetrahedron transport). -/
theorem single_mobPull4_tetrahedron_iff_of_det [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) {u v w z : K}
    (hdet : u * z - v * w ≠ 0) :
    (BollSystem.single (mobPull4 q u v w z)).Tetrahedron ↔
      (BollSystem.single q).Tetrahedron := by
  obtain ⟨hirr', hv'⟩ := irreducible_mobPull4_of_det hq hirr hv hdet
  have hreg₀ := single_exists_regular_of_irreducible hq hirr hv
  have hreg := single_exists_regular_of_irreducible (mobPull4_degreeOf_le q u v w z) hirr' hv'
  refine ⟨fun hT ↦ ?_, single_mobPull4_tetrahedron hq hdet hreg₀ hreg⟩
  have hΔ : (u * z - v * w) ^ 4 ≠ 0 := pow_ne_zero 4 hdet
  have hdet' : z * u - -v * -w ≠ 0 := by
    have e : z * u - -v * -w = u * z - v * w := by ring
    rw [e]
    exact hdet
  have hinv := mobPull4_mobPull4_inv hq hdet
  have hreg' : ∃ d, (BollSystem.single
      (mobPull4 (mobPull4 q u v w z) z (-v) (-w) u)).Regular d := by
    obtain ⟨d, hd⟩ := hreg₀
    exact ⟨d, by rw [hinv, single_C_mul_regular_iff hΔ]; exact hd⟩
  have h := single_mobPull4_tetrahedron (mobPull4_degreeOf_le q u v w z) hdet' hreg hreg' hT
  rwa [hinv, single_C_mul_tetrahedron_iff hΔ] at h

/-! ## The tetrahedron dichotomy of the CAC leaves -/

/-- **Tetrahedron-type CAC normal forms**: a nonzero multiple of the affine rule
`d = -αβ a + α b + β c + δ` with `αβ(α + β) = 0`, or of `monoQuadC t` or `monoQuadD t`, `t ≠ 0`.
Project-local (chapter `Classification_CubeTypeN2CACTetraLeaf`). -/
def CACTetraForm (p : MvPolynomial (Fin 4) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ((∃ α β δ : K, α * β * (α + β) = 0 ∧ p = C κ * affQuad α β (-(α * β)) δ) ∨
    (∃ t : K, t ≠ 0 ∧ p = C κ * monoQuadC t) ∨ (∃ t : K, t ≠ 0 ∧ p = C κ * monoQuadD t))

private theorem tl_tetrahedron_of_form [Infinite K] {p : MvPolynomial (Fin 4) K}
    (h : CACTetraForm p) : (BollSystem.single p).Tetrahedron := by
  obtain ⟨κ, hκ, h⟩ := h
  rcases h with ⟨α, β, δ, hab, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · rw [single_C_mul_tetrahedron_iff hκ]
    exact (affQuad_tetrahedron_iff α β δ).2 hab
  · rw [single_C_mul_tetrahedron_iff hκ]
    exact monoQuadC_tetrahedron ht
  · rw [single_C_mul_tetrahedron_iff hκ]
    exact monoQuadD_tetrahedron ht

/-- **Tetrahedron dichotomy for CAC leaves.** Over an infinite field, for a multi-affine
irreducible CAC leaf `q` with all four variables, `single q` has Boll's tetrahedron property iff
some common Möbius pullback of `q` is a tetrahedron-type normal form. Project-local; no
classification (CAC necessity is not used). -/
theorem tetrahedron_iff_of_cacLeaf [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    (h : CACLeaf q) :
    (BollSystem.single q).Tetrahedron ↔
      ∃ u v w z : K, u * z - v * w ≠ 0 ∧ CACTetraForm (mobPull4 q u v w z) := by
  constructor
  · intro hT
    obtain ⟨u, v, w, z, hdet, κ, hκ, hN⟩ := h
    have hT' := (single_mobPull4_tetrahedron_iff_of_det hq hirr hv hdet).2 hT
    refine ⟨u, v, w, z, hdet, κ, hκ, ?_⟩
    rcases hN with ⟨α, β, δ, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · rw [e, single_C_mul_tetrahedron_iff hκ, affQuad_tetrahedron_iff] at hT'
      exact Or.inl ⟨α, β, δ, hT', e⟩
    · rw [e, single_C_mul_tetrahedron_iff hκ] at hT'
      exact absurd hT' (monoQuadA_not_tetrahedron ht)
    · rw [e, single_C_mul_tetrahedron_iff hκ] at hT'
      exact absurd hT' (monoQuadB_not_tetrahedron ht)
    · exact Or.inr (Or.inl ⟨t, ht, e⟩)
    · exact Or.inr (Or.inr ⟨t, ht, e⟩)
  · rintro ⟨u, v, w, z, hdet, hF⟩
    exact (single_mobPull4_tetrahedron_iff_of_det hq hirr hv hdet).1 (tl_tetrahedron_of_form hF)

/-- **Non-tetrahedron leaves.** Over an infinite field, if a common Möbius pullback of a
multi-affine irreducible `q` with all four variables is a nonzero multiple of `monoQuadA t`,
`monoQuadB t` (`t ≠ 0`) or of the affine rule with `αβ(α + β) ≠ 0`, then `single q` does not
have the tetrahedron property. Project-local. -/
theorem not_tetrahedron_of_mobPull4_eq [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars)
    {u v w z κ : K} (hdet : u * z - v * w ≠ 0) (hκ : κ ≠ 0)
    (hN : (∃ t : K, t ≠ 0 ∧ mobPull4 q u v w z = C κ * monoQuadA t) ∨
      (∃ t : K, t ≠ 0 ∧ mobPull4 q u v w z = C κ * monoQuadB t) ∨
      (∃ α β δ : K, α * β * (α + β) ≠ 0 ∧
        mobPull4 q u v w z = C κ * affQuad α β (-(α * β)) δ)) :
    ¬(BollSystem.single q).Tetrahedron := by
  intro hT
  have hT' := (single_mobPull4_tetrahedron_iff_of_det hq hirr hv hdet).2 hT
  rcases hN with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨α, β, δ, hab, e⟩
  · rw [e, single_C_mul_tetrahedron_iff hκ] at hT'
    exact monoQuadA_not_tetrahedron ht hT'
  · rw [e, single_C_mul_tetrahedron_iff hκ] at hT'
    exact monoQuadB_not_tetrahedron ht hT'
  · rw [e, single_C_mul_tetrahedron_iff hκ, affQuad_tetrahedron_iff] at hT'
    exact hab hT'

end

end IntegrableSystems.CubeType
