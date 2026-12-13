module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The top vertex of a cube-type equation is Möbius in each weight-two value

A cube-type (eight-point) equation `Q = 0` relates the eight vertex values of an
elementary three-cube. Its four-dimensional consistency test prescribes the eleven
values of weight at most two on a four-cube, computes the four weight-three values
from the four lower three-faces, and computes the top value from each of the four
upper three-faces.

This file assumes only that `Q` is affine in each of its eight arguments. It proves
that each upper-face path is a Möbius function of every weight-two value that the
path meets through exactly one intermediate value. For every weight-two value
there are two such paths, and both are proved for all six values: the first paths
`top₃_mobius_x₁₂`, `top₂_mobius_x₁₃`, `top₂_mobius_x₁₄`, `top₁_mobius_x₂₃`,
`top₁_mobius_x₂₄`, `top₁_mobius_x₃₄` and the second paths `top₄_mobius_x₁₂`,
`top₄_mobius_x₁₃`, `top₃_mobius_x₁₄`, `top₄_mobius_x₂₃`, `top₃_mobius_x₂₄`,
`top₂_mobius_x₃₄`. Hence if the four tops agree for every value in a set `D`, the
common top `top₁` is a Möbius function of each of the six weight-two values on `D`
intersected with either path's regular domain (`commonTop_mobius_x₁₂` …
`commonTop_mobius_x₃₄`, and `commonTop_mobius_x₁₂_via₄` …
`commonTop_mobius_x₃₄_via₂`). Nothing is claimed about weight-one values.

This is the cube-type analogue of the first step of the Adler–Bobenko–Suris
tetrahedron argument. It does not give a tetrahedron-type independence property.
The companion file `CubeTypeCounterexample` shows that no such independence holds
for the Schwarzian BKP equation.

Local vertex order on every face is the weight order of `Cube.Triple.Relation`:
`(x, x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, x₁₂₃)`, with local directions in increasing global
order (the `Fin.insertNth` convention of `Cube.SatisfiesFaces`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function

variable {K : Type*} [Field K]

/-- A function of one value is Möbius on `D` if it is `(a s + b)/(c s + d)` there,
with nonzero denominator. Constant functions and affine functions are included. -/
def IsMobiusOn (F : K → K) (D : Set K) : Prop :=
  ∃ a b c d : K, ∀ s ∈ D, c * s + d ≠ 0 ∧ F s = (a * s + b) / (c * s + d)

/-- Restricting the domain preserves the Möbius property. -/
theorem IsMobiusOn.mono {F : K → K} {D E : Set K} (h : IsMobiusOn F D) (hED : E ⊆ D) :
    IsMobiusOn F E := by
  obtain ⟨a, b, c, d, hF⟩ := h
  exact ⟨a, b, c, d, fun s hs ↦ hF s (hED hs)⟩

/-- Functions that agree on the domain are Möbius together. -/
theorem IsMobiusOn.congr {F G : K → K} {D : Set K} (h : IsMobiusOn F D)
    (hFG : ∀ s ∈ D, G s = F s) : IsMobiusOn G D := by
  obtain ⟨a, b, c, d, hF⟩ := h
  exact ⟨a, b, c, d, fun s hs ↦ ⟨(hF s hs).1, (hFG s hs).trans (hF s hs).2⟩⟩

/-- The composite of Möbius functions is Möbius where both are regular. -/
theorem IsMobiusOn.comp {F g : K → K} {D E : Set K} (hF : IsMobiusOn F E)
    (hg : IsMobiusOn g D) : IsMobiusOn (F ∘ g) {s | s ∈ D ∧ g s ∈ E} := by
  obtain ⟨a, b, c, d, hF⟩ := hF
  obtain ⟨α, β, γ, δ, hg⟩ := hg
  refine ⟨a * α + b * γ, a * β + b * δ, c * α + d * γ, c * β + d * δ, ?_⟩
  rintro s ⟨hsD, hsE⟩
  obtain ⟨hden, hgs⟩ := hg s hsD
  obtain ⟨hden', hFs⟩ := hF (g s) hsE
  have hg' : g s * (γ * s + δ) = α * s + β := by rw [hgs, div_mul_cancel₀ _ hden]
  have hkey : (c * α + d * γ) * s + (c * β + d * δ) = (c * g s + d) * (γ * s + δ) := by
    linear_combination (-c) * hg'
  have hnew : (c * α + d * γ) * s + (c * β + d * δ) ≠ 0 := by
    rw [hkey]; exact mul_ne_zero hden' hden
  refine ⟨hnew, ?_⟩
  simp only [Function.comp_apply]
  rw [hFs, div_eq_div_iff hden' hnew]
  linear_combination (a * d - b * c) * hg'

/-- Affine dependence of an eight-argument function on each argument separately. -/
def MultiAffine (Q : (Fin 8 → K) → K) : Prop :=
  ∀ (f : Fin 8 → K) (i : Fin 8) (y : K),
    Q (update f i y) = Q (update f i 0) + y * (Q (update f i 1) - Q (update f i 0))

/-- The affine coefficient of the last vertex value. -/
def slope (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K :=
  Q (update f 7 1) - Q (update f 7 0)

/-- The last vertex value solving `Q = 0`; meaningful where the slope is nonzero. -/
def solve (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K :=
  -Q (update f 7 0) / slope Q f

/-- On the regular domain, `solve` gives the unique root in the last argument. -/
theorem solve_spec {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (f : Fin 8 → K)
    (hs : slope Q f ≠ 0) (y : K) : Q (update f 7 y) = 0 ↔ y = solve Q f := by
  rw [hQ f 7 y, solve, eq_div_iff hs]
  unfold slope
  constructor <;> intro h <;> linear_combination h

/-- The solved last value is a Möbius function of any other single argument. -/
theorem solve_mobius {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (f : Fin 8 → K)
    {i : Fin 8} (hi : i ≠ 7) :
    IsMobiusOn (fun s ↦ solve Q (update f i s)) {s | slope Q (update f i s) ≠ 0} := by
  -- both the constant term and the slope are affine in the `i`-th value
  have hcomm (s y : K) : update (update f i s) 7 y = update (update f 7 y) i s :=
    update_comm hi s y f
  set B0 := Q (update (update f 7 0) i 0)
  set B1 := Q (update (update f 7 0) i 1) - B0
  set A0 := Q (update (update f 7 1) i 0) - B0
  set A1 := Q (update (update f 7 1) i 1) - Q (update (update f 7 1) i 0) - B1
  have hB (s : K) : Q (update (update f i s) 7 0) = B0 + s * B1 := by
    rw [hcomm, hQ (update f 7 0) i s]
  have hA (s : K) : slope Q (update f i s) = A0 + s * A1 := by
    unfold slope
    rw [hcomm, hcomm, hQ (update f 7 1) i s, hQ (update f 7 0) i s]
    ring
  refine ⟨-B1, -B0, A1, A0, fun s hs ↦ ?_⟩
  have hs' : A0 + s * A1 ≠ 0 := by rw [← hA]; exact hs
  have hden : A1 * s + A0 = A0 + s * A1 := by ring
  refine ⟨by rw [hden]; exact hs', ?_⟩
  simp only [solve]
  rw [hB, hA, hden]
  field_simp
  ring

/-- The eleven prescribed values of weight at most two on the four-cube. -/
structure Initial (K : Type*) where
  x : K
  x₁ : K
  x₂ : K
  x₃ : K
  x₄ : K
  x₁₂ : K
  x₁₃ : K
  x₁₄ : K
  x₂₃ : K
  x₂₄ : K
  x₃₄ : K

/-- Seven face values in weight order; the last entry is the unknown. -/
def face (a b c d e f g : K) : Fin 8 → K := ![a, b, c, d, e, f, g, 0]

namespace Initial

variable (Q : (Fin 8 → K) → K) (v : Initial K)

/-- Lower face spanned by directions 1, 2, 3. -/
def faceLower₁₂₃ : Fin 8 → K := face v.x v.x₁ v.x₂ v.x₃ v.x₁₂ v.x₁₃ v.x₂₃
/-- Lower face spanned by directions 1, 2, 4. -/
def faceLower₁₂₄ : Fin 8 → K := face v.x v.x₁ v.x₂ v.x₄ v.x₁₂ v.x₁₄ v.x₂₄
/-- Lower face spanned by directions 1, 3, 4. -/
def faceLower₁₃₄ : Fin 8 → K := face v.x v.x₁ v.x₃ v.x₄ v.x₁₃ v.x₁₄ v.x₃₄
/-- Lower face spanned by directions 2, 3, 4. -/
def faceLower₂₃₄ : Fin 8 → K := face v.x v.x₂ v.x₃ v.x₄ v.x₂₃ v.x₂₄ v.x₃₄

/-- The four computed weight-three values. -/
def x₁₂₃ : K := solve Q v.faceLower₁₂₃
def x₁₂₄ : K := solve Q v.faceLower₁₂₄
def x₁₃₄ : K := solve Q v.faceLower₁₃₄
def x₂₃₄ : K := solve Q v.faceLower₂₃₄

/-- Upper face shifted in direction 1 (spanned by 2, 3, 4). -/
def faceUpper₁ : Fin 8 → K :=
  face v.x₁ v.x₁₂ v.x₁₃ v.x₁₄ (v.x₁₂₃ Q) (v.x₁₂₄ Q) (v.x₁₃₄ Q)
/-- Upper face shifted in direction 2 (spanned by 1, 3, 4). -/
def faceUpper₂ : Fin 8 → K :=
  face v.x₂ v.x₁₂ v.x₂₃ v.x₂₄ (v.x₁₂₃ Q) (v.x₁₂₄ Q) (v.x₂₃₄ Q)
/-- Upper face shifted in direction 3 (spanned by 1, 2, 4). -/
def faceUpper₃ : Fin 8 → K :=
  face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (v.x₁₂₃ Q) (v.x₁₃₄ Q) (v.x₂₃₄ Q)
/-- Upper face shifted in direction 4 (spanned by 1, 2, 3). -/
def faceUpper₄ : Fin 8 → K :=
  face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (v.x₁₂₄ Q) (v.x₁₃₄ Q) (v.x₂₃₄ Q)

/-- The four computed top values. -/
def top₁ : K := solve Q (v.faceUpper₁ Q)
def top₂ : K := solve Q (v.faceUpper₂ Q)
def top₃ : K := solve Q (v.faceUpper₃ Q)
def top₄ : K := solve Q (v.faceUpper₄ Q)

/-- Agreement of the four computed top values. -/
def Agree : Prop :=
  v.top₁ Q = v.top₂ Q ∧ v.top₁ Q = v.top₃ Q ∧ v.top₁ Q = v.top₄ Q

end Initial

theorem face_update_four (a b c d e f g s : K) :
    update (face a b c d e f g) 4 s = face a b c d s f g := by
  ext i; fin_cases i <;> simp [face, update]

theorem face_update_five (a b c d e f g s : K) :
    update (face a b c d e f g) 5 s = face a b c d e s g := by
  ext i; fin_cases i <;> simp [face, update]

theorem face_update_six (a b c d e f g s : K) :
    update (face a b c d e f g) 6 s = face a b c d e f s := by
  ext i; fin_cases i <;> simp [face, update]

/-- One step of a path: a face whose only varying entry is a Möbius intermediate
value at local position `j` gives a Möbius solved value. -/
theorem path_mobius {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (F : Fin 8 → K)
    {j : Fin 8} (hj : j ≠ 7) {y : K → K} {D : Set K} (hy : IsMobiusOn y D) :
    IsMobiusOn (fun s ↦ solve Q (update F j (y s)))
      {s | s ∈ D ∧ slope Q (update F j (y s)) ≠ 0} :=
  (solve_mobius hQ F hj).comp hy

/-- The identity is Möbius on every domain. -/
theorem isMobiusOn_id (D : Set K) : IsMobiusOn (fun s : K ↦ s) D :=
  ⟨1, 0, 0, 1, fun s _ ↦ ⟨by simp, by simp⟩⟩

/-- Two solving steps: a Möbius intermediate fed into a second face. -/
theorem two_step_mobius {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (L U : Fin 8 → K)
    {j k : Fin 8} (hj : j ≠ 7) (hk : k ≠ 7) :
    IsMobiusOn (fun s ↦ solve Q (update U k (solve Q (update L j s))))
      {s | slope Q (update L j s) ≠ 0 ∧
        slope Q (update U k (solve Q (update L j s))) ≠ 0} :=
  path_mobius hQ U hk (solve_mobius hQ L hj)

section WeightTwo

variable {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (v : Initial K)
include hQ

/-- The regular domain of a two-step path, as a set of values of the varied entry. -/
def PathRegular (Q : (Fin 8 → K) → K) (L U : Fin 8 → K) (j k : Fin 8) : Set K :=
  {s | slope Q (update L j s) ≠ 0 ∧ slope Q (update U k (solve Q (update L j s))) ≠ 0}

omit hQ in
theorem pathRegular_eq (Q : (Fin 8 → K) → K) (L U : Fin 8 → K) (j k : Fin 8) :
    PathRegular Q L U j k = {s | slope Q (update L j s) ≠ 0 ∧
      slope Q (update U k (solve Q (update L j s))) ≠ 0} := rfl

/-- Through the face shifted in direction 3, the top is Möbius in `x₁₂`. -/
theorem top₃_mobius_x₁₂ :
    IsMobiusOn (fun s ↦ ({ v with x₁₂ := s } : Initial K).top₃ Q)
      (PathRegular Q v.faceLower₁₂₃ (v.faceUpper₃ Q) 4 4) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₃, Initial.faceUpper₃, Initial.x₁₂₃, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face_update_four]

/-- Through the face shifted in direction 2, the top is Möbius in `x₁₃`. -/
theorem top₂_mobius_x₁₃ :
    IsMobiusOn (fun s ↦ ({ v with x₁₃ := s } : Initial K).top₂ Q)
      (PathRegular Q v.faceLower₁₂₃ (v.faceUpper₂ Q) 5 4) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₂, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄,
      face_update_four, face_update_five]

/-- Through the face shifted in direction 2, the top is Möbius in `x₁₄`. -/
theorem top₂_mobius_x₁₄ :
    IsMobiusOn (fun s ↦ ({ v with x₁₄ := s } : Initial K).top₂ Q)
      (PathRegular Q v.faceLower₁₂₄ (v.faceUpper₂ Q) 5 5) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₂, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄,
      face_update_five]

/-- Through the face shifted in direction 1, the top is Möbius in `x₂₃`. -/
theorem top₁_mobius_x₂₃ :
    IsMobiusOn (fun s ↦ ({ v with x₂₃ := s } : Initial K).top₁ Q)
      (PathRegular Q v.faceLower₁₂₃ (v.faceUpper₁ Q) 6 4) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      face_update_four, face_update_six]

/-- Through the face shifted in direction 1, the top is Möbius in `x₂₄`. -/
theorem top₁_mobius_x₂₄ :
    IsMobiusOn (fun s ↦ ({ v with x₂₄ := s } : Initial K).top₁ Q)
      (PathRegular Q v.faceLower₁₂₄ (v.faceUpper₁ Q) 6 5) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      face_update_five, face_update_six]

/-- Through the face shifted in direction 1, the top is Möbius in `x₃₄`. -/
theorem top₁_mobius_x₃₄ :
    IsMobiusOn (fun s ↦ ({ v with x₃₄ := s } : Initial K).top₁ Q)
      (PathRegular Q v.faceLower₁₃₄ (v.faceUpper₁ Q) 6 6) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      face_update_six]

/-- **Möbius property of the common top.** If the four paths agree for every value
of `x₁₂` in a set `D`, the common top value is a Möbius function of `x₁₂` on the
regular part of `D`. The other five weight-two values are analogous, using the
paths `top₂_mobius_x₁₃`, …, `top₁_mobius_x₃₄`. -/
theorem commonTop_mobius_x₁₂ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₁₂ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₁₂ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₂₃ (v.faceUpper₃ Q) 4 4) :=
  ((top₃_mobius_x₁₂ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).2.1

theorem commonTop_mobius_x₂₃ {D : Set K}
    (_hagree : ∀ s ∈ D, ({ v with x₂₃ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₂₃ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₂₃ (v.faceUpper₁ Q) 6 4) :=
  (top₁_mobius_x₂₃ hQ v).mono Set.inter_subset_right

/-! ### The second path of each weight-two value -/

/-- Through the face shifted in direction 4, the top is Möbius in `x₁₂`. -/
theorem top₄_mobius_x₁₂ :
    IsMobiusOn (fun s ↦ ({ v with x₁₂ := s } : Initial K).top₄ Q)
      (PathRegular Q v.faceLower₁₂₄ (v.faceUpper₄ Q) 4 4) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₄, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face_update_four]

/-- Through the face shifted in direction 4, the top is Möbius in `x₁₃`. -/
theorem top₄_mobius_x₁₃ :
    IsMobiusOn (fun s ↦ ({ v with x₁₃ := s } : Initial K).top₄ Q)
      (PathRegular Q v.faceLower₁₃₄ (v.faceUpper₄ Q) 4 5) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₄, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face_update_four, face_update_five]

/-- Through the face shifted in direction 3, the top is Möbius in `x₁₄`. -/
theorem top₃_mobius_x₁₄ :
    IsMobiusOn (fun s ↦ ({ v with x₁₄ := s } : Initial K).top₃ Q)
      (PathRegular Q v.faceLower₁₃₄ (v.faceUpper₃ Q) 5 5) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₃, Initial.faceUpper₃, Initial.x₁₂₃, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face_update_five]

/-- Through the face shifted in direction 4, the top is Möbius in `x₂₃`. -/
theorem top₄_mobius_x₂₃ :
    IsMobiusOn (fun s ↦ ({ v with x₂₃ := s } : Initial K).top₄ Q)
      (PathRegular Q v.faceLower₂₃₄ (v.faceUpper₄ Q) 4 6) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₄, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face_update_four, face_update_six]

/-- Through the face shifted in direction 3, the top is Möbius in `x₂₄`. -/
theorem top₃_mobius_x₂₄ :
    IsMobiusOn (fun s ↦ ({ v with x₂₄ := s } : Initial K).top₃ Q)
      (PathRegular Q v.faceLower₂₃₄ (v.faceUpper₃ Q) 5 6) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₃, Initial.faceUpper₃, Initial.x₁₂₃, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      face_update_five, face_update_six]

/-- Through the face shifted in direction 2, the top is Möbius in `x₃₄`. -/
theorem top₂_mobius_x₃₄ :
    IsMobiusOn (fun s ↦ ({ v with x₃₄ := s } : Initial K).top₂ Q)
      (PathRegular Q v.faceLower₂₃₄ (v.faceUpper₂ Q) 6 6) :=
  (two_step_mobius hQ _ _ (by decide) (by decide)).congr fun s _ ↦ by
    simp only [Initial.top₂, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₂₃₄,
      face_update_six]

/-! ### The common top along the first path, remaining values -/

/-- Common top in `x₁₃` along the first path (through `top₂`, using `top₁ = top₂`). -/
theorem commonTop_mobius_x₁₃ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₁₃ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₁₃ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₂₃ (v.faceUpper₂ Q) 5 4) :=
  ((top₂_mobius_x₁₃ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).1

/-- Common top in `x₁₄` along the first path (through `top₂`, using `top₁ = top₂`). -/
theorem commonTop_mobius_x₁₄ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₁₄ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₁₄ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₂₄ (v.faceUpper₂ Q) 5 5) :=
  ((top₂_mobius_x₁₄ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).1

/-- Common top in `x₂₄` along the first path; that path ends at `top₁`, so the
agreement hypothesis is carried but unused. -/
theorem commonTop_mobius_x₂₄ {D : Set K}
    (_hagree : ∀ s ∈ D, ({ v with x₂₄ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₂₄ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₂₄ (v.faceUpper₁ Q) 6 5) :=
  (top₁_mobius_x₂₄ hQ v).mono Set.inter_subset_right

/-- Common top in `x₃₄` along the first path; that path ends at `top₁`, so the
agreement hypothesis is carried but unused. -/
theorem commonTop_mobius_x₃₄ {D : Set K}
    (_hagree : ∀ s ∈ D, ({ v with x₃₄ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₃₄ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₃₄ (v.faceUpper₁ Q) 6 6) :=
  (top₁_mobius_x₃₄ hQ v).mono Set.inter_subset_right

/-! ### The common top along the second path -/

/-- Common top in `x₁₂` along the second path (through `top₄`, using `top₁ = top₄`). -/
theorem commonTop_mobius_x₁₂_via₄ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₁₂ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₁₂ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₂₄ (v.faceUpper₄ Q) 4 4) :=
  ((top₄_mobius_x₁₂ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).2.2

/-- Common top in `x₁₃` along the second path (through `top₄`, using `top₁ = top₄`). -/
theorem commonTop_mobius_x₁₃_via₄ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₁₃ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₁₃ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₃₄ (v.faceUpper₄ Q) 4 5) :=
  ((top₄_mobius_x₁₃ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).2.2

/-- Common top in `x₁₄` along the second path (through `top₃`, using `top₁ = top₃`). -/
theorem commonTop_mobius_x₁₄_via₃ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₁₄ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₁₄ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₁₃₄ (v.faceUpper₃ Q) 5 5) :=
  ((top₃_mobius_x₁₄ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).2.1

/-- Common top in `x₂₃` along the second path (through `top₄`, using `top₁ = top₄`). -/
theorem commonTop_mobius_x₂₃_via₄ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₂₃ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₂₃ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₂₃₄ (v.faceUpper₄ Q) 4 6) :=
  ((top₄_mobius_x₂₃ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).2.2

/-- Common top in `x₂₄` along the second path (through `top₃`, using `top₁ = top₃`). -/
theorem commonTop_mobius_x₂₄_via₃ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₂₄ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₂₄ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₂₃₄ (v.faceUpper₃ Q) 5 6) :=
  ((top₃_mobius_x₂₄ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).2.1

/-- Common top in `x₃₄` along the second path (through `top₂`, using `top₁ = top₂`). -/
theorem commonTop_mobius_x₃₄_via₂ {D : Set K}
    (hagree : ∀ s ∈ D, ({ v with x₃₄ := s } : Initial K).Agree Q) :
    IsMobiusOn (fun s ↦ ({ v with x₃₄ := s } : Initial K).top₁ Q)
      (D ∩ PathRegular Q v.faceLower₂₃₄ (v.faceUpper₂ Q) 6 6) :=
  ((top₂_mobius_x₃₄ hQ v).mono Set.inter_subset_right).congr fun s hs ↦
    (hagree s hs.1).1

end WeightTwo

end IntegrableSystems.CubeType
