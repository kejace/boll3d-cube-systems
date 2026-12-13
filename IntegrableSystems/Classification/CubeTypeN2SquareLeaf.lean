module

public import IntegrableSystems.Classification.CubeTypeN2SquareBoll
public import IntegrableSystems.Classification.CubeTypeN2CACCover
public import IntegrableSystems.Classification.CubeTypeN2CACMobius

/-!
# The outer squares: CAC leaves of the face polynomial

Blueprint chapter `Classification_CubeTypeN2SquareLeaf`.

* `mobPull4_C_mul`: the common Möbius pullback commutes with scalar multiples.
* `cacNormalForm_degreeOf`: every CAC normal form is multi-affine.
* `genericAgree_of_cacLeaf_sqQuadOne`, `genericAgree_of_cacLeaf_sqQuadThree`: sufficiency on the
  outer squares `{1, 4, 5, 7}` and `{3, 5, 6, 7}` — a CAC leaf face polynomial gives generic
  agreement of the cube equation `R`.
* `cacLeaf_sqQuadOne_iff`, `cacLeaf_sqQuadThree_iff`: the cube-level normal form — the face
  polynomial is a CAC leaf iff `R` is the rename of a common Möbius pullback of a normal form.

Scope: square sufficiency and cube-level normal forms only. No square stratum is classified
(CAC necessity is not composed here); N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — scalar multiples and degrees of normal forms -/

/-- **Pullback of a scalar multiple**: `mobPull4 (C κ * q) = C κ * mobPull4 q` (any field, any
`q`). Project-local (chapter `Classification_CubeTypeN2SquareLeaf`). -/
theorem mobPull4_C_mul (κ : K) (q : MvPolynomial (Fin 4) K) (u v w z : K) :
    mobPull4 (C κ * q) u v w z = C κ * mobPull4 q u v w z := by
  simp only [mobPull4, quadPull, coeff_C_mul, C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

private theorem sl_degreeOf_XX (i a b : Fin 4) (h : a ≠ b) :
    (X a * X b : MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := by
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_X, degreeOf_X]
  split_ifs with h1 h2 <;> simp_all

private theorem sl_degreeOf_binom (i a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) (t : K) :
    (X a * X b - C t * X c * X d : MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := by
  refine (degreeOf_sub_le _ _ _).trans (max_le (sl_degreeOf_XX i a b hab) ?_)
  rw [mul_assoc]
  exact (degreeOf_C_mul_le _ _ _).trans (sl_degreeOf_XX i c d hcd)

private theorem sl_degreeOf_monoQuadB (t : K) (i : Fin 4) : (monoQuadB t).degreeOf i ≤ 1 := by
  rw [monoQuadB]
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [degreeOf_one]; exact Nat.zero_le _))
  rw [show (C t * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) =
      C t * (X 0 * X 1 * (X 2 * X 3)) by ring]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le _ _ _).trans ?_)
  refine (add_le_add (degreeOf_mul_le _ _ _) (degreeOf_mul_le _ _ _)).trans ?_
  simp only [degreeOf_X]
  fin_cases i <;> simp

private theorem sl_degreeOf_affQuad (α β γ δ : K) (i : Fin 4) :
    (affQuad α β γ δ).degreeOf i ≤ 1 := by
  have hX : ∀ j : Fin 4, (X j : MvPolynomial (Fin 4) K).degreeOf i ≤ 1 := fun j ↦ by
    rw [degreeOf_X]; split_ifs <;> simp
  have hCX : ∀ (c : K) (j : Fin 4), (C c * X j : MvPolynomial (Fin 4) K).degreeOf i ≤ 1 :=
    fun c j ↦ (degreeOf_C_mul_le _ _ _).trans (hX j)
  rw [affQuad]
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (hCX _ _))
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (hCX _ _))
  exact (degreeOf_sub_le _ _ _).trans (max_le (hX _) (hCX _ _))

/-- **Normal forms are multi-affine**. Project-local (chapter
`Classification_CubeTypeN2SquareLeaf`). -/
theorem cacNormalForm_degreeOf {p : MvPolynomial (Fin 4) K} (h : CACNormalForm p) (i : Fin 4) :
    p.degreeOf i ≤ 1 := by
  obtain ⟨κ, -, hn⟩ := h
  rcases hn with ⟨α, β, δ, e⟩ | ⟨t, -, e⟩ | ⟨t, -, e⟩ | ⟨t, -, e⟩ | ⟨t, -, e⟩ <;> rw [e] <;>
    refine (degreeOf_C_mul_le _ _ _).trans ?_
  · exact sl_degreeOf_affQuad _ _ _ _ i
  · exact sl_degreeOf_binom i 0 3 1 2 (by decide) (by decide) t
  · exact sl_degreeOf_monoQuadB t i
  · exact sl_degreeOf_binom i 2 3 0 1 (by decide) (by decide) t
  · exact sl_degreeOf_binom i 1 3 0 2 (by decide) (by decide) t

/-- Normal forms are closed under nonzero scalar multiples. -/
private theorem sl_cacNormalForm_C_mul {p : MvPolynomial (Fin 4) K} (h : CACNormalForm p)
    {c : K} (hc : c ≠ 0) : CACNormalForm (C c * p) := by
  obtain ⟨κ, hκ, hn⟩ := h
  refine ⟨c * κ, mul_ne_zero hc hκ, ?_⟩
  rcases hn with ⟨α, β, δ, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩ <;>
    rw [e, ← mul_assoc, ← C_mul]
  · exact Or.inl ⟨α, β, δ, rfl⟩
  · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))

/-- The leaf condition for an explicit Möbius image of a normal form: if `q` is the pullback of
a normal form `N` by a map of nonzero determinant, `q` is a CAC leaf (witness: the inverse). -/
private theorem sl_cacLeaf_of_eq {q N : MvPolynomial (Fin 4) K} (hN : CACNormalForm N)
    {u v w z : K} (hdet : u * z - v * w ≠ 0) (e : q = mobPull4 N u v w z) : CACLeaf q := by
  refine ⟨z, -v, -w, u, by rw [neg_mul_neg, mul_comm z u]; exact hdet, ?_⟩
  rw [e, mobPull4_mobPull4_inv (cacNormalForm_degreeOf hN) hdet]
  exact sl_cacNormalForm_C_mul hN (pow_ne_zero _ hdet)

/-- A CAC leaf of a multi-affine `q` is the pullback of a normal form by a map of nonzero
determinant. -/
private theorem sl_exists_eq_of_cacLeaf {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h : CACLeaf q) : ∃ u v w z : K, u * z - v * w ≠ 0 ∧ ∃ N : MvPolynomial (Fin 4) K,
      CACNormalForm N ∧ q = mobPull4 N u v w z := by
  obtain ⟨u, v, w, z, hdet, hN⟩ := h
  have hΔ : (u * z - v * w) ^ 4 ≠ 0 := pow_ne_zero _ hdet
  refine ⟨z, -v, -w, u, by rw [neg_mul_neg, mul_comm z u]; exact hdet,
    C ((u * z - v * w) ^ 4)⁻¹ * mobPull4 q u v w z, sl_cacNormalForm_C_mul hN (inv_ne_zero hΔ), ?_⟩
  rw [mobPull4_C_mul, mobPull4_mobPull4_inv hq hdet, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hΔ,
    C_1, one_mul]

/-! ## Sufficiency on the outer squares -/

/-- **Sufficiency on the square `{1, 4, 5, 7}`**: over an infinite field, for irreducible
multi-affine `R` with `R.vars = {1, 4, 5, 7}`, if the face polynomial `sqQuadOne R` is a CAC leaf
then `R` has generic agreement. Scope: sufficiency only; no square stratum is classified. -/
theorem genericAgree_of_cacLeaf_sqQuadOne [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hMA : PolyMA R) (hv : R.vars = principalSupport 1)
    (h : CACLeaf (sqQuadOne R)) : GenericAgree (evalP R) := by
  obtain ⟨hq, hirr', hv'⟩ := cacInput_sqQuadOne hirr hMA hv
  exact (genericAgree_iff_single_sqQuadOne hMA hv.le).2
    (single_consistent_of_cacLeaf hq hirr' hv' h)

/-- **Sufficiency on the square `{3, 5, 6, 7}`**: the same with `sqQuadThree`. Scope:
sufficiency only; no square stratum is classified. -/
theorem genericAgree_of_cacLeaf_sqQuadThree [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hMA : PolyMA R) (hv : R.vars = principalSupport 3)
    (h : CACLeaf (sqQuadThree R)) : GenericAgree (evalP R) := by
  obtain ⟨hq, hirr', hv'⟩ := cacInput_sqQuadThree hirr hMA hv
  exact (genericAgree_iff_single_sqQuadThree hMA hv.le).2
    (single_consistent_of_cacLeaf hq hirr' hv' h)

/-! ## Cube-level normal forms of a square leaf -/

/-- `sqQuadOne` is a left inverse of `rename sqOneEmb` (copy of the SquareBoll helper). -/
private theorem sl_sqQuadOne_rename (p : MvPolynomial (Fin 4) K) :
    sqQuadOne (rename sqOneEmb p) = p := by
  have h : ((![0, X 0, 0, 0, X 1, X 2, 0, X 3] : Fin 8 → MvPolynomial (Fin 4) K) ∘ sqOneEmb) =
      X := by
    funext i
    fin_cases i <;> rfl
  rw [sqQuadOne, aeval_rename, h, aeval_X_left_apply]

/-- `sqQuadThree` is a left inverse of `rename sqThreeEmb` (copy of the SquareBoll helper). -/
private theorem sl_sqQuadThree_rename (p : MvPolynomial (Fin 4) K) :
    sqQuadThree (rename sqThreeEmb p) = p := by
  have h : ((![0, 0, 0, X 0, 0, X 1, X 2, X 3] : Fin 8 → MvPolynomial (Fin 4) K) ∘
      sqThreeEmb) = X := by
    funext i
    fin_cases i <;> rfl
  rw [sqQuadThree, aeval_rename, h, aeval_X_left_apply]

/-- **Cube-level normal form on `{1, 4, 5, 7}`**: for multi-affine `R` with
`R.vars ⊆ {1, 4, 5, 7}` (any field), the face polynomial is a CAC leaf iff `R` is the rename
of a common Möbius pullback (nonzero determinant) of a CAC normal form. Scope: a restatement of
the leaf; no square stratum is classified. -/
theorem cacLeaf_sqQuadOne_iff {R : MvPolynomial (Fin 8) K} (hR : R.vars ⊆ principalSupport 1)
    (hMA : PolyMA R) : CACLeaf (sqQuadOne R) ↔
      ∃ u v w z : K, u * z - v * w ≠ 0 ∧ ∃ N : MvPolynomial (Fin 4) K,
        CACNormalForm N ∧ R = rename sqOneEmb (mobPull4 N u v w z) := by
  constructor
  · intro h
    have hq : ∀ i, (sqQuadOne R).degreeOf i ≤ 1 := fun i ↦ by
      rw [degreeOf_sqQuadOne hR]; exact hMA _
    obtain ⟨u, v, w, z, hdet, N, hN, e⟩ := sl_exists_eq_of_cacLeaf hq h
    exact ⟨u, v, w, z, hdet, N, hN, by rw [← e, rename_sqQuadOne hR]⟩
  · rintro ⟨u, v, w, z, hdet, N, hN, e⟩
    rw [e, sl_sqQuadOne_rename]
    exact sl_cacLeaf_of_eq hN hdet rfl

/-- **Cube-level normal form on `{3, 5, 6, 7}`**: the same with `sqQuadThree` and
`sqThreeEmb`. Scope: a restatement of the leaf; no square stratum is classified. -/
theorem cacLeaf_sqQuadThree_iff {R : MvPolynomial (Fin 8) K}
    (hR : R.vars ⊆ principalSupport 3) (hMA : PolyMA R) : CACLeaf (sqQuadThree R) ↔
      ∃ u v w z : K, u * z - v * w ≠ 0 ∧ ∃ N : MvPolynomial (Fin 4) K,
        CACNormalForm N ∧ R = rename sqThreeEmb (mobPull4 N u v w z) := by
  constructor
  · intro h
    have hq : ∀ i, (sqQuadThree R).degreeOf i ≤ 1 := fun i ↦ by
      rw [degreeOf_sqQuadThree hR]; exact hMA _
    obtain ⟨u, v, w, z, hdet, N, hN, e⟩ := sl_exists_eq_of_cacLeaf hq h
    exact ⟨u, v, w, z, hdet, N, hN, by rw [← e, rename_sqQuadThree hR]⟩
  · rintro ⟨u, v, w, z, hdet, N, hN, e⟩
    rw [e, sl_sqQuadThree_rename]
    exact sl_cacLeaf_of_eq hN hdet rfl

end

end IntegrableSystems.CubeType
