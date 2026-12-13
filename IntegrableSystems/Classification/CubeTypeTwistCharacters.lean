module

public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport
public import IntegrableSystems.Classification.CubeTypeSymmetry

/-!
# Value twists by local sign characters

A local sign character is `χ_m(v) = (-1)^(m · v)` for `m ∈ {0,1}³` and `v` a vertex of the
three-cube, in the weight order `000, 100, 010, 001, 110, 101, 011, 111`:
`charVec m₁ m₂ m₃ = (1, a, b, c, ab, ac, bc, abc)` with `a = (-1)^m₁` etc.

* `charVec_fff`, `charVec_ttt`, `twist_one`; the obstruction
  `not_genericAgree_of_regular_disagree` (one eight-slope regular disagreeing datum excludes
  generic agreement).
* Over `ℚ`, for `Q₀ = twoPower 1 (-1) 1 1 0 1 = ∏ (1 + f_j) - 1`:
  `twoPower_twist_not_genericAgree` (every character other than `χ₀₀₀` destroys generic
  agreement) and `twoPower_twist_genericAgree_iff`.
* `genericAgree_twist_mul_checkerboard_iff`: for `Q` of one parity, the twists by `χ` and by
  `χ · checkerboard` have generic agreement together (any infinite field).
* Over `ℚ`, for the Schwarzian BKP polynomial: `schwarzianBKP_twist_not_genericAgree`
  (every character other than `χ₀₀₀`, `χ₁₁₁`) and `schwarzianBKP_twist_genericAgree_iff`.
* `twist_preserves_genericAgree_iff` (over `ℚ`, the characters preserving generic agreement of
  every multi-affine `Q` are exactly `χ₀₀₀`) and `twist_preserves_genericAgree_parity_iff`
  (for every multi-affine `Q` of one parity: exactly `χ₀₀₀` and `χ₁₁₁`).

Scope: the exclusions are over `ℚ`, witnessed by the two named equations. Nothing is claimed
about twists of a `(+++)` equation of one parity, about non-character sign vectors, or about
characteristic `2`. This is not an O2 classification and not a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function

/-- Unfold the eight slopes and the four tops of a datum down to face evaluations. -/
local macro "eval_faces" : tactic => `(tactic|
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.Agree, Initial.top₁,
    Initial.top₂, Initial.top₃, Initial.top₄, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, solve, slope])

/-! ## Project-local Mathlib supplement — local sign characters -/

section Characters

variable {K : Type*} [Field K]

/-- The local sign character `χ_m = (1, a, b, c, ab, ac, bc, abc)` with `a = (-1)^m₁`,
`b = (-1)^m₂`, `c = (-1)^m₃`, in the weight order of the three-cube. Project-local. -/
def charVec (m₁ m₂ m₃ : Bool) : Fin 8 → K :=
  let a : K := if m₁ then -1 else 1
  let b : K := if m₂ then -1 else 1
  let c : K := if m₃ then -1 else 1
  ![1, a, b, c, a * b, a * c, b * c, a * b * c]

/-- The trivial character is the constant `1`. Project-local. -/
theorem charVec_fff : charVec (K := K) false false false = 1 := by
  ext j; fin_cases j <;> simp [charVec]

/-- The character of the mask `111` is the checkerboard character. Project-local. -/
theorem charVec_ttt : charVec (K := K) true true true = checkerboard := by
  ext j; fin_cases j <;> simp [charVec, checkerboard]

/-- Multiplying a character by the checkerboard complements its mask. Project-local. -/
theorem charVec_not (m₁ m₂ m₃ : Bool) :
    charVec (K := K) (!m₁) (!m₂) (!m₃) = fun j ↦ charVec m₁ m₂ m₃ j * checkerboard j := by
  ext j; cases m₁ <;> cases m₂ <;> cases m₃ <;> fin_cases j <;> simp [charVec, checkerboard]

/-- The trivial twist is the identity. Project-local. -/
theorem twist_one (Q : (Fin 8 → K) → K) : twist 1 Q = Q := by
  funext f; simp [twist]

/-- **A regular disagreeing datum excludes generic agreement**: over an infinite field, if
`Q` is multi-affine and some datum is eight-slope regular for `Q` but does not agree, then
`¬ GenericAgree Q`. Project-local. -/
theorem not_genericAgree_of_regular_disagree [Infinite K] {Q : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (v : Initial K) (hr : v.EightSlopeRegular Q) (hne : ¬ v.Agree Q) :
    ¬ GenericAgree Q := by
  intro h
  obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
  have hG : MvPolynomial.eval z (regPoly Q) ≠ 0 := (eval_regPoly_ne_zero_iff hQ z).mpr hr
  exact hne ((agree_iff_cross_eval hQ hG).mpr (cross_eval_eq_zero_of_genericAgree hQ h z))

/-- **Parity pairing of twists**: over an infinite field, for multi-affine `Q` with
`Q (-f) = ε Q f`, `ε ≠ 0`, and any `χ`, the twists by `χ · checkerboard` and by `χ` have
generic agreement together. Project-local. -/
theorem genericAgree_twist_mul_checkerboard_iff [Infinite K] {Q : (Fin 8 → K) → K} {ε : K}
    (hQ : MultiAffine Q) (hε : ε ≠ 0) (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f)
    (χ : Fin 8 → K) :
    GenericAgree (twist (fun j ↦ χ j * checkerboard j) Q) ↔ GenericAgree (twist χ Q) := by
  have hR : ∀ f, twist χ Q (fun j ↦ -f j) = ε * twist χ Q f := fun f ↦ by
    simp only [twist, mul_neg]; exact hodd _
  have he : twist (fun j ↦ χ j * checkerboard j) Q = twist checkerboard (twist χ Q) := by
    funext f; simp only [twist]; congr 1; ext j; ring
  rw [he]
  exact genericAgree_parityTwist_iff (multiAffine_twist χ hQ) hε hR

end Characters

/-! ## The product equation `Q₀ = ∏ (1 + f_j) - 1` -/

section ProductEquation

/-- **Twisted faces of `Q₀`**:
`(Q₀ ∘ χ)(face p … n [7 ↦ y]) = ∏_{j<7} (1 + χ_j F_j) · (1 + χ₇ y) - 1`. Project-local. -/
theorem twist_twoPower_face {K : Type*} [Field K] (χ : Fin 8 → K) (p q r s t m n y : K) :
    twist χ (twoPower 1 (-1) 1 1 0 1) (update (face p q r s t m n) 7 y) =
      (1 + χ 0 * p) * (1 + χ 1 * q) * (1 + χ 2 * r) * (1 + χ 3 * s) * (1 + χ 4 * t) *
        (1 + χ 5 * m) * (1 + χ 6 * n) * (1 + χ 7 * y) - 1 := by
  simp [twist, twoPower, Fin.prod_univ_eight, face, update]
  ring

/-- **Every nontrivial character destroys generic agreement of `Q₀`**: over `ℚ`, for a mask
`m ≠ 000`, `¬ GenericAgree (twist (charVec m₁ m₂ m₃) Q₀)` with `Q₀ = ∏ (1 + f_j) - 1` (a datum
with one nonzero value `1/3` is eight-slope regular with two distinct tops). Project-local. -/
theorem twoPower_twist_not_genericAgree (m₁ m₂ m₃ : Bool)
    (hm : m₁ = true ∨ m₂ = true ∨ m₃ = true) :
    ¬ GenericAgree (twist (charVec m₁ m₂ m₃) (twoPower (1 : ℚ) (-1) 1 1 0 1)) := by
  have key : ∀ v : Initial ℚ,
      v.EightSlopeRegular (twist (charVec m₁ m₂ m₃) (twoPower (1 : ℚ) (-1) 1 1 0 1)) ∧
        ¬ v.Agree (twist (charVec m₁ m₂ m₃) (twoPower (1 : ℚ) (-1) 1 1 0 1)) →
      ¬ GenericAgree (twist (charVec m₁ m₂ m₃) (twoPower (1 : ℚ) (-1) 1 1 0 1)) :=
    fun v h ↦ not_genericAgree_of_regular_disagree
      (multiAffine_twist _ (twoPower_multiAffine _ _ _ _ _ _)) v h.1 h.2
  cases m₁ <;> cases m₂ <;> cases m₃
  · simp at hm
  · exact key ⟨0, 0, 0, 0, 1 / 3, 0, 0, 0, 0, 0, 0⟩
      (by eval_faces; norm_num [twist_twoPower_face, charVec])
  · exact key ⟨0, 0, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0⟩
      (by eval_faces; norm_num [twist_twoPower_face, charVec])
  · exact key ⟨0, 0, 0, 0, 1 / 3, 0, 0, 0, 0, 0, 0⟩
      (by eval_faces; norm_num [twist_twoPower_face, charVec])
  all_goals
    exact key ⟨0, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      (by eval_faces; norm_num [twist_twoPower_face, charVec])

/-- **Generic agreement of the character twists of `Q₀`**: over `ℚ`,
`GenericAgree (twist (charVec m₁ m₂ m₃) Q₀)` iff the mask is `000`. Project-local. -/
theorem twoPower_twist_genericAgree_iff (m₁ m₂ m₃ : Bool) :
    GenericAgree (twist (charVec m₁ m₂ m₃) (twoPower (1 : ℚ) (-1) 1 1 0 1)) ↔
      m₁ = false ∧ m₂ = false ∧ m₃ = false := by
  constructor
  · intro h
    by_contra hm
    refine twoPower_twist_not_genericAgree m₁ m₂ m₃ ?_ h
    cases m₁ <;> cases m₂ <;> cases m₃ <;> simp_all
  · rintro ⟨rfl, rfl, rfl⟩
    rw [charVec_fff, twist_one]
    exact checkerboard_twist_counterexample.1

end ProductEquation

/-! ## Schwarzian BKP: only `χ₀₀₀` and `χ₁₁₁` survive -/

section SchwarzianBKP

/-- Twisted faces of the Schwarzian BKP polynomial. -/
private theorem twist_schwarzianBKP_face {K : Type*} [Field K] (χ : Fin 8 → K)
    (p q r s t m n y : K) :
    twist χ schwarzianBKP (update (face p q r s t m n) 7 y) =
      (χ 1 * q - χ 3 * s) * (χ 2 * r - χ 7 * y) * (χ 5 * m - χ 4 * t) * (χ 6 * n - χ 0 * p) -
        (χ 0 * p - χ 5 * m) * (χ 4 * t - χ 6 * n) * (χ 3 * s - χ 2 * r) *
          (χ 7 * y - χ 1 * q) := by
  simp [twist, schwarzianBKP, face, update]

/-- The Schwarzian BKP polynomial is even. -/
private theorem schwarzianBKP_neg {K : Type*} [Field K] (f : Fin 8 → K) :
    schwarzianBKP (fun j ↦ -f j) = 1 * schwarzianBKP f := by
  simp only [schwarzianBKP]; ring

/-- The reversed sample datum: `sampleA` with the four directions reversed
(`1 ↔ 4`, `2 ↔ 3`). Project-local: the regular witness for the masks `001` and `110`. -/
def sampleArev : Initial ℚ := ⟨-2, -1, 6, 1, -3, -4, -3, 0, -1, 3, 5⟩

private theorem bkp_key (m₁ m₂ m₃ : Bool) (v : Initial ℚ)
    (h : v.EightSlopeRegular (twist (charVec m₁ m₂ m₃) schwarzianBKP) ∧
      ¬ v.Agree (twist (charVec m₁ m₂ m₃) schwarzianBKP)) :
    ¬ GenericAgree (twist (charVec m₁ m₂ m₃) (schwarzianBKP (K := ℚ))) :=
  not_genericAgree_of_regular_disagree (multiAffine_twist _ schwarzianBKP_multiAffine) v h.1 h.2

private theorem bkp_100 :
    ¬ GenericAgree (twist (charVec true false false) (schwarzianBKP (K := ℚ))) :=
  bkp_key _ _ _ sampleA (by eval_faces; norm_num [twist_schwarzianBKP_face, charVec, sampleA])

private theorem bkp_010 :
    ¬ GenericAgree (twist (charVec false true false) (schwarzianBKP (K := ℚ))) :=
  bkp_key _ _ _ sampleA (by eval_faces; norm_num [twist_schwarzianBKP_face, charVec, sampleA])

private theorem bkp_001 :
    ¬ GenericAgree (twist (charVec false false true) (schwarzianBKP (K := ℚ))) :=
  bkp_key _ _ _ sampleArev (by eval_faces; norm_num [twist_schwarzianBKP_face, charVec, sampleArev])

/-- Complementary masks have generic agreement together for Schwarzian BKP. -/
private theorem bkp_not (m₁ m₂ m₃ : Bool) :
    GenericAgree (twist (charVec (!m₁) (!m₂) (!m₃)) (schwarzianBKP (K := ℚ))) ↔
      GenericAgree (twist (charVec m₁ m₂ m₃) (schwarzianBKP (K := ℚ))) := by
  rw [charVec_not]
  exact genericAgree_twist_mul_checkerboard_iff schwarzianBKP_multiAffine one_ne_zero
    schwarzianBKP_neg _

/-- **Schwarzian BKP: every character other than `χ₀₀₀`, `χ₁₁₁` destroys generic
agreement** over `ℚ` (witnesses `sampleA` for the masks `100, 011, 010, 101` and `sampleArev`
for `001, 110`). Project-local. -/
theorem schwarzianBKP_twist_not_genericAgree (m₁ m₂ m₃ : Bool)
    (h0 : ¬ (m₁ = false ∧ m₂ = false ∧ m₃ = false))
    (h1 : ¬ (m₁ = true ∧ m₂ = true ∧ m₃ = true)) :
    ¬ GenericAgree (twist (charVec m₁ m₂ m₃) (schwarzianBKP (K := ℚ))) := by
  cases m₁ <;> cases m₂ <;> cases m₃
  · simp at h0
  · exact bkp_001
  · exact bkp_010
  · exact fun h ↦ bkp_100 ((bkp_not true false false).mp h)
  · exact bkp_100
  · exact fun h ↦ bkp_010 ((bkp_not false true false).mp h)
  · exact fun h ↦ bkp_001 ((bkp_not false false true).mp h)
  · simp at h1

/-- **Generic agreement of the character twists of Schwarzian BKP**: over `ℚ`,
`GenericAgree (twist (charVec m₁ m₂ m₃) schwarzianBKP)` iff the mask is `000` or `111`.
Project-local. -/
theorem schwarzianBKP_twist_genericAgree_iff (m₁ m₂ m₃ : Bool) :
    GenericAgree (twist (charVec m₁ m₂ m₃) (schwarzianBKP (K := ℚ))) ↔
      (m₁ = false ∧ m₂ = false ∧ m₃ = false) ∨ (m₁ = true ∧ m₂ = true ∧ m₃ = true) := by
  constructor
  · intro h
    by_contra hm
    exact schwarzianBKP_twist_not_genericAgree m₁ m₂ m₃ (fun h' ↦ hm (Or.inl h'))
      (fun h' ↦ hm (Or.inr h')) h
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [charVec_fff, twist_one]
      exact Symmetry.genericAgree_schwarzianBKP
    · rw [charVec_ttt, genericAgree_parityTwist_iff schwarzianBKP_multiAffine one_ne_zero
        schwarzianBKP_neg]
      exact Symmetry.genericAgree_schwarzianBKP

end SchwarzianBKP

/-! ## Universal preservers -/

section Universal

/-- **Characters preserving generic agreement of every equation**: over `ℚ`, the character
twist by `charVec m₁ m₂ m₃` sends every multi-affine `Q` with generic agreement to one with
generic agreement iff the mask is `000` (witness `Q₀ = ∏ (1 + f_j) - 1`). Project-local. -/
theorem twist_preserves_genericAgree_iff (m₁ m₂ m₃ : Bool) :
    (∀ Q : (Fin 8 → ℚ) → ℚ, MultiAffine Q → GenericAgree Q →
        GenericAgree (twist (charVec m₁ m₂ m₃) Q)) ↔
      m₁ = false ∧ m₂ = false ∧ m₃ = false := by
  constructor
  · intro h
    exact (twoPower_twist_genericAgree_iff m₁ m₂ m₃).mp
      (h _ (twoPower_multiAffine _ _ _ _ _ _) checkerboard_twist_counterexample.1)
  · rintro ⟨rfl, rfl, rfl⟩ Q _ hQ
    rwa [charVec_fff, twist_one]

/-- **Characters preserving generic agreement of every equation of one parity**: over `ℚ`,
the twist by `charVec m₁ m₂ m₃` sends every multi-affine `Q` with `Q (-f) = ε Q f`
(`ε ≠ 0`) and generic agreement to one with generic agreement iff the mask is `000` or `111`
(witness: Schwarzian BKP, `ε = 1`). Project-local. -/
theorem twist_preserves_genericAgree_parity_iff (m₁ m₂ m₃ : Bool) :
    (∀ Q : (Fin 8 → ℚ) → ℚ, MultiAffine Q → ∀ ε : ℚ, ε ≠ 0 →
        (∀ f, Q (fun j ↦ -f j) = ε * Q f) → GenericAgree Q →
          GenericAgree (twist (charVec m₁ m₂ m₃) Q)) ↔
      (m₁ = false ∧ m₂ = false ∧ m₃ = false) ∨ (m₁ = true ∧ m₂ = true ∧ m₃ = true) := by
  constructor
  · intro h
    exact (schwarzianBKP_twist_genericAgree_iff m₁ m₂ m₃).mp
      (h _ schwarzianBKP_multiAffine 1 one_ne_zero schwarzianBKP_neg
        Symmetry.genericAgree_schwarzianBKP)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) Q hQ ε hε hodd hG
    · rwa [charVec_fff, twist_one]
    · rwa [charVec_ttt, genericAgree_parityTwist_iff hQ hε hodd]

end Universal

end IntegrableSystems.CubeType
