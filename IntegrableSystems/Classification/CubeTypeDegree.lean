module

public import IntegrableSystems.Classification.CubeTypeTop

/-!
# The top vertex of a cube-type equation has degree at most two in a weight-one value

This continues `CubeTypeTop`. A weight-one initial value `xᵢ` enters the path through
the upper face shifted in a direction `l ≠ i` through exactly two of the three
intermediate values, each a Möbius function of `xᵢ`. Since the face equation is affine
in each of these two intermediates, the solved top is a ratio of two polynomials of
degree at most two in `xᵢ`. This is proved here for `top₄` and `x₁`; the other
choices are symmetric.

The bound is sharp: for `∏ odd - ∏ even` the common top has denominator of exact
degree two in each `xᵢ` (computer-algebra evidence in `scripts/cas/cube3/degrees.py`).
So no tetrahedron-type independence follows from the degree count alone.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function

variable {K : Type*} [Field K]

/-- A ratio of polynomials of degree at most two on `D`, with nonzero denominator. -/
def IsQuadRatOn (F : K → K) (D : Set K) : Prop :=
  ∃ p₀ p₁ p₂ q₀ q₁ q₂ : K, ∀ s ∈ D,
    q₀ + q₁ * s + q₂ * s ^ 2 ≠ 0 ∧ F s = (p₀ + p₁ * s + p₂ * s ^ 2) / (q₀ + q₁ * s + q₂ * s ^ 2)

theorem IsQuadRatOn.congr {F G : K → K} {D : Set K} (h : IsQuadRatOn F D)
    (hFG : ∀ s ∈ D, G s = F s) : IsQuadRatOn G D := by
  obtain ⟨p₀, p₁, p₂, q₀, q₁, q₂, hF⟩ := h
  exact ⟨p₀, p₁, p₂, q₀, q₁, q₂, fun s hs ↦ ⟨(hF s hs).1, (hFG s hs).trans (hF s hs).2⟩⟩

/-- Bi-affine expansion in two distinct arguments. -/
theorem multiAffine_two {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (f : Fin 8 → K)
    {j k : Fin 8} (hjk : j ≠ k) (a b : K) :
    Q (update (update f j a) k b) =
      Q (update (update f j 0) k 0) +
        a * (Q (update (update f j 1) k 0) - Q (update (update f j 0) k 0)) +
        b * (Q (update (update f j 0) k 1) - Q (update (update f j 0) k 0)) +
        a * b * (Q (update (update f j 1) k 1) - Q (update (update f j 1) k 0) -
          Q (update (update f j 0) k 1) + Q (update (update f j 0) k 0)) := by
  have hc (u w : K) : update (update f j u) k w = update (update f k w) j u :=
    update_comm hjk u w f
  have e (w : K) : Q (update (update f j a) k w) =
      Q (update (update f j 0) k w) +
        a * (Q (update (update f j 1) k w) - Q (update (update f j 0) k w)) := by
    rw [hc, hc, hc, hQ (update f k w) j a]
  rw [hQ (update f j a) k b, e 0, e 1]
  ring

/-- The quadratic obtained by clearing two Möbius denominators from a bi-affine
expression `A + B y₁ + C y₂ + D y₁ y₂`, with `yᵢ = (aᵢ s + bᵢ)/(cᵢ s + dᵢ)`. -/
theorem biaffine_clear (A B C D a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s : K) (h₁ : c₁ * s + d₁ ≠ 0)
    (h₂ : c₂ * s + d₂ ≠ 0) :
    (A + (a₁ * s + b₁) / (c₁ * s + d₁) * B + (a₂ * s + b₂) / (c₂ * s + d₂) * C +
        (a₁ * s + b₁) / (c₁ * s + d₁) * ((a₂ * s + b₂) / (c₂ * s + d₂)) * D) *
        ((c₁ * s + d₁) * (c₂ * s + d₂)) =
      (A * d₁ * d₂ + B * b₁ * d₂ + C * d₁ * b₂ + D * b₁ * b₂) +
        (A * (c₁ * d₂ + d₁ * c₂) + B * (a₁ * d₂ + b₁ * c₂) + C * (c₁ * b₂ + d₁ * a₂) +
          D * (a₁ * b₂ + b₁ * a₂)) * s +
        (A * c₁ * c₂ + B * a₁ * c₂ + C * c₁ * a₂ + D * a₁ * a₂) * s ^ 2 := by
  set y₁ := (a₁ * s + b₁) / (c₁ * s + d₁)
  set y₂ := (a₂ * s + b₂) / (c₂ * s + d₂)
  have e₁ : y₁ * (c₁ * s + d₁) = a₁ * s + b₁ := div_mul_cancel₀ _ h₁
  have e₂ : y₂ * (c₂ * s + d₂) = a₂ * s + b₂ := div_mul_cancel₀ _ h₂
  linear_combination (B * (c₂ * s + d₂) + D * y₂ * (c₂ * s + d₂)) * e₁ +
    (C * (c₁ * s + d₁) + D * (a₁ * s + b₁)) * e₂

/-- Solving a face whose two entries `j, k` are Möbius functions of `s` gives a ratio of
quadratics in `s`. -/
theorem solve_two_mobius {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (U : Fin 8 → K)
    {j k : Fin 8} (hjk : j ≠ k) (hj : j ≠ 7) (hk : k ≠ 7) {y₁ y₂ : K → K} {D : Set K}
    (h₁ : IsMobiusOn y₁ D) (h₂ : IsMobiusOn y₂ D) :
    IsQuadRatOn (fun s ↦ solve Q (update (update U j (y₁ s)) k (y₂ s)))
      {s | s ∈ D ∧ slope Q (update (update U j (y₁ s)) k (y₂ s)) ≠ 0} := by
  obtain ⟨a₁, b₁, c₁, d₁, hy₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂, hy₂⟩ := h₂
  -- move the last-vertex update inside
  have hc (t u w : K) : update (update (update U j u) k w) 7 t =
      update (update (update U 7 t) j u) k w := by
    rw [update_comm hk, update_comm hj]
  set f₀ := update U 7 (0 : K)
  set f₁ := update U 7 (1 : K)
  let A (f : Fin 8 → K) := Q (update (update f j 0) k 0)
  let B (f : Fin 8 → K) := Q (update (update f j 1) k 0) - Q (update (update f j 0) k 0)
  let C (f : Fin 8 → K) := Q (update (update f j 0) k 1) - Q (update (update f j 0) k 0)
  let E (f : Fin 8 → K) := Q (update (update f j 1) k 1) - Q (update (update f j 1) k 0) -
    Q (update (update f j 0) k 1) + Q (update (update f j 0) k 0)
  have expand (f : Fin 8 → K) (u w : K) :
      Q (update (update f j u) k w) = A f + u * B f + w * C f + u * w * E f :=
    multiAffine_two hQ f hjk u w
  -- numerator: -(constant term); denominator: slope
  refine ⟨-(A f₀ * d₁ * d₂ + B f₀ * b₁ * d₂ + C f₀ * d₁ * b₂ + E f₀ * b₁ * b₂),
    -(A f₀ * (c₁ * d₂ + d₁ * c₂) + B f₀ * (a₁ * d₂ + b₁ * c₂) + C f₀ * (c₁ * b₂ + d₁ * a₂) +
      E f₀ * (a₁ * b₂ + b₁ * a₂)),
    -(A f₀ * c₁ * c₂ + B f₀ * a₁ * c₂ + C f₀ * c₁ * a₂ + E f₀ * a₁ * a₂),
    (A f₁ - A f₀) * d₁ * d₂ + (B f₁ - B f₀) * b₁ * d₂ + (C f₁ - C f₀) * d₁ * b₂ +
      (E f₁ - E f₀) * b₁ * b₂,
    (A f₁ - A f₀) * (c₁ * d₂ + d₁ * c₂) + (B f₁ - B f₀) * (a₁ * d₂ + b₁ * c₂) +
      (C f₁ - C f₀) * (c₁ * b₂ + d₁ * a₂) + (E f₁ - E f₀) * (a₁ * b₂ + b₁ * a₂),
    (A f₁ - A f₀) * c₁ * c₂ + (B f₁ - B f₀) * a₁ * c₂ + (C f₁ - C f₀) * c₁ * a₂ +
      (E f₁ - E f₀) * a₁ * a₂, ?_⟩
  rintro s ⟨hsD, hs⟩
  obtain ⟨e₁, hy₁s⟩ := hy₁ s hsD
  obtain ⟨e₂, hy₂s⟩ := hy₂ s hsD
  have hslope : slope Q (update (update U j (y₁ s)) k (y₂ s)) =
      (A f₁ - A f₀) + y₁ s * (B f₁ - B f₀) + y₂ s * (C f₁ - C f₀) +
        y₁ s * y₂ s * (E f₁ - E f₀) := by
    simp only [slope, hc, expand]
    ring
  have hconst : Q (update (update (update U j (y₁ s)) k (y₂ s)) 7 0) =
      A f₀ + y₁ s * B f₀ + y₂ s * C f₀ + y₁ s * y₂ s * E f₀ := by
    rw [hc, expand]
  have he : (c₁ * s + d₁) * (c₂ * s + d₂) ≠ 0 := mul_ne_zero e₁ e₂
  have hden := biaffine_clear (A f₁ - A f₀) (B f₁ - B f₀) (C f₁ - C f₀) (E f₁ - E f₀)
    a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s e₁ e₂
  have hnum := biaffine_clear (A f₀) (B f₀) (C f₀) (E f₀) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s e₁ e₂
  have hden' : slope Q (update (update U j (y₁ s)) k (y₂ s)) *
      ((c₁ * s + d₁) * (c₂ * s + d₂)) =
      (A f₁ - A f₀) * d₁ * d₂ + (B f₁ - B f₀) * b₁ * d₂ + (C f₁ - C f₀) * d₁ * b₂ +
        (E f₁ - E f₀) * b₁ * b₂ +
      ((A f₁ - A f₀) * (c₁ * d₂ + d₁ * c₂) + (B f₁ - B f₀) * (a₁ * d₂ + b₁ * c₂) +
        (C f₁ - C f₀) * (c₁ * b₂ + d₁ * a₂) + (E f₁ - E f₀) * (a₁ * b₂ + b₁ * a₂)) * s +
      ((A f₁ - A f₀) * c₁ * c₂ + (B f₁ - B f₀) * a₁ * c₂ + (C f₁ - C f₀) * c₁ * a₂ +
        (E f₁ - E f₀) * a₁ * a₂) * s ^ 2 := by
    rw [hslope, hy₁s, hy₂s]
    convert hden using 2
  have hnum' : -Q (update (update (update U j (y₁ s)) k (y₂ s)) 7 0) *
      ((c₁ * s + d₁) * (c₂ * s + d₂)) =
      -(A f₀ * d₁ * d₂ + B f₀ * b₁ * d₂ + C f₀ * d₁ * b₂ + E f₀ * b₁ * b₂) +
      -(A f₀ * (c₁ * d₂ + d₁ * c₂) + B f₀ * (a₁ * d₂ + b₁ * c₂) + C f₀ * (c₁ * b₂ + d₁ * a₂) +
        E f₀ * (a₁ * b₂ + b₁ * a₂)) * s +
      -(A f₀ * c₁ * c₂ + B f₀ * a₁ * c₂ + C f₀ * c₁ * a₂ + E f₀ * a₁ * a₂) * s ^ 2 := by
    rw [hconst, hy₁s, hy₂s, neg_mul]
    linear_combination (-1 : K) * hnum
  refine ⟨by rw [← hden']; exact mul_ne_zero hs he, ?_⟩
  simp only [solve]
  rw [← hden', ← hnum', mul_div_mul_right _ _ he]

/-- **Degree bound in a weight-one value.** Through the face shifted in direction 4,
the top is a ratio of quadratics in `x₁` on the regular domain. -/
theorem top₄_quad_x₁ {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (v : Initial K) :
    IsQuadRatOn (fun s ↦ ({ v with x₁ := s } : Initial K).top₄ Q)
      {s | (slope Q (update v.faceLower₁₂₄ 1 s) ≠ 0 ∧
          slope Q (update v.faceLower₁₃₄ 1 s) ≠ 0) ∧
        slope Q (update (update (v.faceUpper₄ Q) 4 (solve Q (update v.faceLower₁₂₄ 1 s))) 5
          (solve Q (update v.faceLower₁₃₄ 1 s))) ≠ 0} := by
  have h₁ := (solve_mobius hQ v.faceLower₁₂₄ (i := 1) (by decide)).mono
    (E := {s | slope Q (update v.faceLower₁₂₄ 1 s) ≠ 0 ∧
      slope Q (update v.faceLower₁₃₄ 1 s) ≠ 0}) (fun s hs ↦ hs.1)
  have h₂ := (solve_mobius hQ v.faceLower₁₃₄ (i := 1) (by decide)).mono
    (E := {s | slope Q (update v.faceLower₁₂₄ 1 s) ≠ 0 ∧
      slope Q (update v.faceLower₁₃₄ 1 s) ≠ 0}) (fun s hs ↦ hs.2)
  refine (solve_two_mobius hQ (v.faceUpper₄ Q) (j := 4) (k := 5) (by decide) (by decide)
    (by decide) h₁ h₂).congr ?_
  intro s _
  have e124 : update v.faceLower₁₂₄ 1 s = ({ v with x₁ := s } : Initial K).faceLower₁₂₄ := by
    ext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, update]
  have e134 : update v.faceLower₁₃₄ 1 s = ({ v with x₁ := s } : Initial K).faceLower₁₃₄ := by
    ext i; fin_cases i <;> simp [Initial.faceLower₁₃₄, face, update]
  simp only [e124, e134]
  simp only [Initial.top₄, Initial.faceUpper₄, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄,
    Initial.faceLower₂₃₄, face_update_four, face_update_five]

end IntegrableSystems.CubeType
