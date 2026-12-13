module

public import IntegrableSystems.Classification.CubeTypeO2ListEdgeQuad
public import IntegrableSystems.Classification.CubeTypeConfluentSBKPClass

/-!
# The level twists `sBKP^γ` of Schwarzian BKP are in the Möbius-closed expected list

Notes `docs/conjectures/o2-mixed-content-cover.md` §13; jet tower `o2-jet-tower.md` §14.2.

For `γ = (a, b, c, d)` (the Möbius map `x ↦ (a x + b)/(c x + d)`, `ad − bc ≠ 0`) the level twist

  `sBKP^γ :  cr(X₁, X₃, X₂, γ X₇) = cr(γ⁻¹ X₀, X₅, X₄, X₆)`

is the cube pullback of Schwarzian BKP by `γ⁻¹` (the adjugate) at slot `0`, `γ` at slot `7` and
the identity elsewhere (`sBKPγ`, `ltMu`, explicit evaluation `eval_sBKPγ`).

* `cubePull_sBKPγ`: **the conjugation identity** `g · sBKP^γ = (det g)² sBKP^{g⁻¹γg}` for a
  common Möbius map `g` (here `g⁻¹γg` is `gconj g γ = adj(g)·γ·g`);
* `sBKPγ_smul`: projective invariance (`sBKP^{kγ} = k² sBKP^γ`);
* `exists_gconj_normal`: over an algebraically closed field every invertible `γ` is conjugate to a
  multiple of a scaling `x ↦ μ² x` or of a translation `x ↦ x + τ`;
* `evalP_sBKPγ_scaling`: `μ⁴ sBKP^{μ²x} = BKP_μ` (the lattice-torus image), and
  `sBKPγ_transl`: `sBKP^{x+τ} = sBKP_τ` (the confluent rule);
* `sBKPγ_eq_base`, `poleRich_sBKPγ`: every `sBKP^γ` is a nonzero multiple of an invertible common Möbius image of a
  base member (`BKP_μ` or `sBKP_c`) of the expected list;
* `expectedListMob_cubePull_sBKPγ`, `expectedListMob_rho_sBKPγ`: every nonzero multiple of every
  invertible common Möbius image of `sBKP^γ`, and `ρ(sBKP^γ)`, is in `ExpectedListMob`;
  `genericAgree_cubePull_sBKPγ`, `genericAgree_sBKPγ`: **all of them are GA** (Lemma 11 of the jet
  tower for Schwarzian BKP, proved through the three conjugacy representatives).

Not claimed: Conjecture S, Lemma 11 for other rules, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListLevelTwist

open Function Finset MvPolynomial
open O2MainConditional O2ListGA O2ListEdgeQuad ConfluentSBKP MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- Level-twist slot datum: the adjugate `γ⁻¹` at slot `0`, `γ` at slot `7`, the identity
elsewhere. -/
def ltMu (γ : K × K × K × K) : Fin 8 → K × K × K × K :=
  ![gadj γ, (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), γ]

/-- **The level twist `sBKP^γ`** of Schwarzian BKP, `cr(X₁,X₃,X₂,γX₇) = cr(γ⁻¹X₀,X₅,X₄,X₆)`,
denominators cleared. -/
def sBKPγ (γ : K × K × K × K) : MvPolynomial (Fin 8) K := cubePull (sBKPc 0) (ltMu γ)

theorem polyMA_sBKPγ (γ : K × K × K × K) : PolyMA (sBKPγ γ) := polyMA_cubePull _ _

/-- Conjugation `g⁻¹ γ g`, written `adj(g)·γ·g`. -/
def gconj (g γ : K × K × K × K) : K × K × K × K := gmul (gadj g) (gmul γ g)

/-- Evaluation of any cube pullback of Schwarzian BKP. -/
theorem eval_cubePull_sBKP0 (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) :
    eval x (cubePull (sBKPc (0 : K)) μ) =
      hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 1 3 *
          hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 2 7 *
          hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 5 4 *
          hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 6 0 -
        hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 0 5 *
          hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 4 6 *
          hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 3 2 *
          hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 7 1 := by
  have h := homogC_sBKPc (K := K) 0 (fun k ↦ (μ k).1 * x k + (μ k).2.1)
    (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2)
  simp only [mul_zero] at h
  rw [eval_cubePull, h]

/-- **Explicit evaluation** of `sBKP^γ`, `γ = (a, b, c, d)`. -/
theorem eval_sBKPγ (a b c d : K) (x : Fin 8 → K) :
    eval x (sBKPγ (a, b, c, d)) =
      (x 1 - x 3) * (x 2 * (c * x 7 + d) - (a * x 7 + b)) * (x 5 - x 4) *
          (x 6 * (-c * x 0 + a) - (d * x 0 - b)) -
        ((d * x 0 - b) - x 5 * (-c * x 0 + a)) * (x 4 - x 6) * (x 3 - x 2) *
          ((a * x 7 + b) - x 1 * (c * x 7 + d)) := by
  rw [sBKPγ, eval_cubePull_sBKP0]
  simp [ltMu, hD, gadj]
  ring

/-- `sBKP^1 = sBKP`. -/
theorem sBKPγ_one [Infinite K] : sBKPγ ((1, 0, 0, 1) : K × K × K × K) = sBKPc 0 := by
  rw [sBKPγ]
  conv_rhs => rw [← cubePull_id (polyMA_sBKPc (0 : K))]
  congr 1
  funext k
  fin_cases k <;> simp [ltMu, gadj]

/-- **Projective invariance**: `sBKP^{kγ} = k² sBKP^γ`. -/
theorem sBKPγ_smul [Infinite K] (k a b c d : K) :
    sBKPγ (k * a, k * b, k * c, k * d) = C (k ^ 2) * sBKPγ (a, b, c, d) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_mul, eval_C, eval_sBKPγ, eval_sBKPγ]
  ring

/-- **The conjugation identity**: a common Möbius image of `sBKP^γ` is `(det g)² sBKP^{g⁻¹γg}`. -/
theorem cubePull_sBKPγ [Infinite K] (γ g : K × K × K × K) :
    cubePull (sBKPγ γ) (fun _ ↦ g) = C (gdet g ^ 2) * sBKPγ (gconj g γ) := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨u, v, w, z⟩ := g
  refine MvPolynomial.funext fun x ↦ ?_
  rw [sBKPγ, cubePull_cubePull (polyMA_sBKPc 0), eval_cubePull_sBKP0, map_mul, eval_C]
  have e : gconj (u, v, w, z) (a, b, c, d) =
      ((z * (a * u + b * w) - v * (c * u + d * w)),
        (z * (a * v + b * z) - v * (c * v + d * z)),
        (-w * (a * u + b * w) + u * (c * u + d * w)),
        (-w * (a * v + b * z) + u * (c * v + d * z))) := by
    simp only [gconj, gmul, gadj]; ext <;> simp <;> ring
  rw [e, eval_sBKPγ]
  simp [ltMu, hD, gadj, gmul, gdet]
  ring

/-- Conjugation composes. -/
theorem gconj_gmul (g h γ : K × K × K × K) : gconj (gmul g h) γ = gconj h (gconj g γ) := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨u, v, w, z⟩ := g
  obtain ⟨u', v', w', z'⟩ := h
  simp only [gconj, gmul, gadj, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Conjugating back by the adjugate gives `(det g)² γ`. -/
theorem gconj_gadj_gconj (g γ : K × K × K × K) :
    gconj (gadj g) (gconj g γ) =
      (gdet g ^ 2 * γ.1, gdet g ^ 2 * γ.2.1, gdet g ^ 2 * γ.2.2.1, gdet g ^ 2 * γ.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨u, v, w, z⟩ := g
  simp only [gconj, gmul, gadj, gdet, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem gdet_gconj (g γ : K × K × K × K) : gdet (gconj g γ) = gdet g ^ 2 * gdet γ := by
  rw [gconj, gdet_gmul, gdet_gmul, gdet_gadj]; ring

/-- **Normal forms of `PGL₂` up to conjugation** (algebraically closed field of characteristic
`0`): every invertible `γ` is conjugate to a nonzero multiple of a scaling `x ↦ μ² x` (`μ ≠ 0`)
or of a translation `x ↦ x + τ`. -/
theorem exists_gconj_normal [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) :
    ∃ h : K × K × K × K, gdet h ≠ 0 ∧ ∃ s : K, s ≠ 0 ∧
      ((∃ μ : K, μ ≠ 0 ∧ gconj h γ = (s * μ ^ 2, s * 0, s * 0, s * 1)) ∨
        (∃ τ : K, gconj h γ = (s * 1, s * τ, s * 0, s * 1))) := by
  -- step 1: a conjugate with lower-left entry `0`
  obtain ⟨g₁, hg₁, hlow⟩ : ∃ g₁ : K × K × K × K, gdet g₁ ≠ 0 ∧ (gconj g₁ γ).2.2.1 = 0 := by
    obtain ⟨a, b, c, d⟩ := γ
    by_cases hc : c = 0
    · refine ⟨(1, 0, 0, 1), by simp [gdet], ?_⟩
      simp [gconj, gmul, gadj, hc]
    · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self ((a + d) ^ 2 - 4 * (a * d - b * c))
      set l := (a + d + δ) / 2
      have hl : l ^ 2 - (a + d) * l + (a * d - b * c) = 0 := by
        simp only [l]
        field_simp
        linear_combination -hδ
      refine ⟨(l - d, 1, c, 0), by simp [gdet, hc], ?_⟩
      simp only [gconj, gmul, gadj]
      linear_combination c * hl
  -- step 2: diagonalise or reach a translation
  set T := gconj g₁ γ with hT
  have hTdet : gdet T ≠ 0 := by
    rw [hT, gdet_gconj]; exact mul_ne_zero (pow_ne_zero 2 hg₁) hγ
  obtain ⟨p, q, w, r⟩ := T
  simp only at hlow
  subst hlow
  have hpr : p * r ≠ 0 := by simpa [gdet] using hTdet
  have hp : p ≠ 0 := left_ne_zero_of_mul hpr
  have hr : r ≠ 0 := right_ne_zero_of_mul hpr
  by_cases hpr' : p = r
  · subst hpr'
    refine ⟨g₁, hg₁, p, hp, Or.inr ⟨q / p, ?_⟩⟩
    rw [← hT]
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by field_simp, by ring, by ring⟩
  · have hrp : r - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpr')
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self (p / r)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact div_ne_zero hp hr (by rw [hμ]; ring)
    refine ⟨gmul g₁ (1, q / (r - p), 0, 1), by rw [gdet_gmul]; simpa [gdet] using hg₁, r, hr,
      Or.inl ⟨μ, hμ0, ?_⟩⟩
    rw [gconj_gmul, ← hT]
    simp only [gconj, gmul, gadj, Prod.mk.injEq]
    refine ⟨?_, ?_, by ring, by ring⟩
    · rw [pow_two, ← hμ]; field_simp; ring
    · field_simp; ring

/-- **`μ⁴ sBKP^{μ²x}` is the lattice-torus image `BKP_μ`.** -/
theorem evalP_sBKPγ_scaling (μ : K) :
    evalP (C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1)) = twist (weightChar μ) (schwarzianBKP (K := K)) := by
  funext f
  simp only [evalP, map_mul, eval_C, eval_sBKPγ, twist, weightChar, schwarzianBKP]
  simp
  ring

/-- **`sBKP^{x+τ}` is the confluent rule `sBKP_τ`.** -/
theorem sBKPγ_transl [CharZero K] (τ : K) : sBKPγ ((1, τ, 0, 1) : K × K × K × K) = sBKPc τ := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine MvPolynomial.funext fun x ↦ ?_
  have hτ : τ = 2 * (τ / 2) := by field_simp
  rw [eval_sBKPγ]
  conv_rhs => rw [hτ]
  have h := eval_cubePull_sBKPc (τ / 2) 1 0 0 1 x
  rw [cubePull_id (polyMA_sBKPc _)] at h
  rw [h]
  simp only
  ring

/-- **Every `sBKP^γ` is a multiple of a common Möbius image of `BKP_μ` or `sBKP_c`**
(algebraically closed, characteristic `0`). -/
theorem sBKPγ_eq_base [IsAlgClosed K] [CharZero K] {γ : K × K × K × K} (hγ : gdet γ ≠ 0) :
    ∃ (R₀ : MvPolynomial (Fin 8) K) (h : K × K × K × K) (c : K), ExpectedBase R₀ ∧ PolyMA R₀ ∧
      PoleRich (evalP R₀) ∧
      gdet h ≠ 0 ∧ c ≠ 0 ∧ sBKPγ γ = C c * cubePull R₀ (fun _ ↦ h) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨h, hh, s, hs, hN⟩ := exists_gconj_normal hγ
  have hd : gdet h ≠ 0 := hh
  -- `cubePull (sBKP^{conj}) (adj h) = det² · det⁴ · sBKP^γ`
  have key : cubePull (sBKPγ (gconj h γ)) (fun _ ↦ gadj h) =
      C (gdet h ^ 2 * (gdet h ^ 2) ^ 2) * sBKPγ γ := by
    obtain ⟨a, b, c, d⟩ := γ
    rw [cubePull_sBKPγ, gdet_gadj, gconj_gadj_gconj, sBKPγ_smul, ← mul_assoc, ← C_mul]
  have hD6 : gdet h ^ 2 * (gdet h ^ 2) ^ 2 ≠ 0 := by
    have := pow_ne_zero 2 hd; exact mul_ne_zero this (pow_ne_zero 2 this)
  rcases hN with ⟨μ, hμ, e⟩ | ⟨τ, e⟩
  · rw [e, sBKPγ_smul, cubePull_C_mul] at key
    refine ⟨C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1), gadj h,
      (gdet h ^ 2 * (gdet h ^ 2) ^ 2)⁻¹ * s ^ 2 * (μ ^ 4)⁻¹, ?_, ?_,
      by rw [evalP_sBKPγ_scaling]; exact O2ListLattice.poleRich_BKPmu hμ,
      by rw [gdet_gadj]; exact hd,
      mul_ne_zero (mul_ne_zero (inv_ne_zero hD6) (pow_ne_zero 2 hs))
        (inv_ne_zero (pow_ne_zero 4 hμ)), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨μ, hμ, evalP_sBKPγ_scaling μ⟩)))
    · exact fun v ↦ (degreeOf_C_mul_le _ v _).trans (polyMA_sBKPγ _ v)
    · rw [cubePull_C_mul, ← mul_assoc, ← C_mul]
      have hμ4 : μ ^ 4 ≠ 0 := pow_ne_zero 4 hμ
      have : (gdet h ^ 2 * (gdet h ^ 2) ^ 2)⁻¹ * s ^ 2 * (μ ^ 4)⁻¹ * μ ^ 4 =
          (gdet h ^ 2 * (gdet h ^ 2) ^ 2)⁻¹ * s ^ 2 := by field_simp
      rw [this, C_mul, mul_assoc, key, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hD6, C_1,
        one_mul]
  · rw [e, sBKPγ_smul, cubePull_C_mul, sBKPγ_transl] at key
    refine ⟨sBKPc τ, gadj h, (gdet h ^ 2 * (gdet h ^ 2) ^ 2)⁻¹ * s ^ 2,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ, rfl⟩)))), polyMA_sBKPc τ,
      O2ListLattice.poleRich_sBKPc τ,
      by rw [gdet_gadj]; exact hd,
      mul_ne_zero (inv_ne_zero hD6) (pow_ne_zero 2 hs), ?_⟩
    rw [C_mul, mul_assoc, key, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hD6, C_1, one_mul]

/-- **Every nonzero multiple of every invertible common Möbius image of `sBKP^γ` is in the
Möbius-closed expected list.** -/
theorem expectedListMob_cubePull_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K} (ha : a ≠ 0) :
    ExpectedListMob (C a * cubePull (sBKPγ γ) (fun _ ↦ g)) := by
  obtain ⟨R₀, h, c, hb, hMA, -, hh, hc, e⟩ := sBKPγ_eq_base hγ
  refine ⟨R₀, gmul h g, a * c, hb, hMA, by rw [gdet_gmul]; exact mul_ne_zero hh hg,
    mul_ne_zero ha hc, ?_⟩
  rw [e, cubePull_C_mul, cubePull_cubePull hMA, ← mul_assoc, ← C_mul]
  exact Relation.EqvGen.refl _

theorem expectedListMob_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) : ExpectedListMob (sBKPγ γ) := by
  have h := expectedListMob_cubePull_sBKPγ hγ (g := (1, 0, 0, 1)) (by simp [gdet])
    (one_ne_zero (α := K))
  rwa [cubePull_id (polyMA_sBKPγ γ), C_1, one_mul] at h

/-- **Every `sBKP^γ` is pole-rich** (algebraically closed, characteristic `0`). -/
theorem poleRich_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K} (hγ : gdet γ ≠ 0) :
    PoleRich (evalP (sBKPγ γ)) := by
  obtain ⟨R₀, h, c, -, hMA, hpr, hh, hc, e⟩ := sBKPγ_eq_base hγ
  have h1 := (declared_cubePull_of_poleRich hMA hpr hh).2
  have h2 := poleRich_const_mul hc h1
  rw [e]
  convert h2 using 1
  funext f
  simp [evalP]

/-- **`ρ(sBKP^γ)` is in the Möbius-closed expected list** (the reversal is a declared step). -/
theorem expectedListMob_rho_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) : ExpectedListMob (rename (Symmetry.gen 2) (sBKPγ γ)) := by
  obtain ⟨R₀, g, a, hb, hMA, hg, ha, he⟩ := expectedListMob_sBKPγ hγ
  have hMAρ : PolyMA (rename (Symmetry.gen 2) (sBKPγ γ)) := fun v ↦ by
    rw [show v = Symmetry.gen 2 ((Symmetry.gen 2).symm v) by simp,
      degreeOf_rename_of_injective (Symmetry.gen 2).injective]
    exact polyMA_sBKPγ γ _
  have hstep : U0DeclStep (evalP (sBKPγ γ)) (evalP (rename (Symmetry.gen 2) (sBKPγ γ))) :=
    ⟨multiAffine_evalP (polyMA_sBKPγ γ), multiAffine_evalP hMAρ,
      Or.inr (Or.inr (Or.inl (evalP_rename_gen_two _).symm))⟩
  exact ⟨R₀, g, a, hb, hMA, hg, ha,
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep)) he⟩

/-- **Lemma 11 for Schwarzian BKP**: every nonzero multiple of every invertible common Möbius image
of every level twist `sBKP^γ` is GA. -/
theorem genericAgree_cubePull_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K} (ha : a ≠ 0) :
    GenericAgree (evalP (C a * cubePull (sBKPγ γ) (fun _ ↦ g))) :=
  genericAgree_of_expectedListMob (expectedListMob_cubePull_sBKPγ hγ hg ha)

/-- **The level twists `sBKP^γ` are GA.** -/
theorem genericAgree_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) : GenericAgree (evalP (sBKPγ γ)) :=
  genericAgree_of_expectedListMob (expectedListMob_sBKPγ hγ)

end

end IntegrableSystems.CubeType.O2ListLevelTwist
