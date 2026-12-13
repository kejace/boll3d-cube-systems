module

public import IntegrableSystems.Classification.CubeTypeU0R2
public import IntegrableSystems.Classification.PlusClass
public import IntegrableSystems.Classification.MiwaCube
public import IntegrableSystems.Classification.LinearCube
public import IntegrableSystems.Classification.CubeTypeN2Linear
public import IntegrableSystems.Classification.CubeTypeU0ConstSlope
public import IntegrableSystems.Classification.CubeTypeU0EdgeQuad
public import IntegrableSystems.Classification.CubeTypeU0SpanIff
public import IntegrableSystems.Classification.CubeTypeU0TopAffine

/-!
# Top dependence of the degree-two `U₀` branches

Blueprint chapter `Classification_CubeTypeU0Top`. For the branch forms of the degree-`≤ 2` `U₀`
normal form (`U0QuadNF`, chapter `Classification_CubeTypeU0R2`) we decide whether the first
computed top `top₁` is independent of the base `x` and of the four singletons `x₁, …, x₄`.

* `SameBasePairs`, `TopBaseIndependent`, `TopSingletonIndependent`: the predicates.
* `solve_const_mul`, `Initial.top₁_const_mul`, `Initial.eightSlopeRegular_const_mul_iff`,
  `topBaseIndependent_const_mul_iff`, `topSingletonIndependent_const_mul_iff`: invariance under a
  nonzero scalar.
* Edge family: `evalP_u0EdgeQuad_one_eq`, `slope_u0EdgeQuad_one`, `solve_u0EdgeQuad_one`, the packet
  `u0EdgeTopPacket` with `u0EdgeTopPacket_spec`, `u0EdgeTopPacket_agree`, and
  `u0EdgeQuad_not_topIndependent` (neither independence).
* Translated Miwa: `u0MiwaPoly`, `evalP_u0Transl_u0MiwaPoly`, `slope_miwaTransl`,
  `miwaTransl_top₁`, `miwaTransl_topSingletonIndependent`, the packet `miwaTopPacket` with
  `miwaTopPacket_spec`, and `miwaTransl_not_topBaseIndependent`.
* Affine rank one: `affine_rankOne_topBaseIndependent_iff`,
  `affine_rankOne_topSingletonIndependent_iff`.
* The degree-`≤ 2` dichotomy (char `0`): `u0Quad_topBaseIndependent_iff`,
  `u0Quad_topSingletonIndependent_iff`.

Scope: statements about normal-form representatives, the fixed face order and `top₁` only. Nothing
here is an O2-E separation, a classification of `U₀` in higher degree, an N2/O2 result, or a BHCC
result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial Function

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — independence predicates and scaling -/

section Indep

/-- Two data with the same base and the same six pair values (singletons may differ).
Project-local (chapter `Classification_CubeTypeU0Top`). -/
def SameBasePairs (v w : Initial K) : Prop :=
  v.x = w.x ∧ v.x₁₂ = w.x₁₂ ∧ v.x₁₃ = w.x₁₃ ∧ v.x₁₄ = w.x₁₄ ∧ v.x₂₃ = w.x₂₃ ∧ v.x₂₄ = w.x₂₄ ∧
    v.x₃₄ = w.x₃₄

/-- The first top does not depend on the base `x` (between regular data). Project-local. -/
def TopBaseIndependent (Q : (Fin 8 → K) → K) : Prop :=
  ∀ (v : Initial K) (z : K), v.EightSlopeRegular Q →
    ({ v with x := z } : Initial K).EightSlopeRegular Q →
      v.top₁ Q = ({ v with x := z } : Initial K).top₁ Q

/-- The first top does not depend on the four singletons (between regular data). Project-local. -/
def TopSingletonIndependent (Q : (Fin 8 → K) → K) : Prop :=
  ∀ v w : Initial K, v.EightSlopeRegular Q → w.EightSlopeRegular Q → SameBasePairs v w →
    v.top₁ Q = w.top₁ Q

/-- The solved value is unchanged by a nonzero scalar (also at slope `0`). Project-local. -/
theorem solve_const_mul {k : K} (hk : k ≠ 0) (Q : (Fin 8 → K) → K) (F : Fin 8 → K) :
    solve (fun f ↦ k * Q f) F = solve Q F := by
  simp only [solve, slope]
  rw [← mul_sub, ← mul_neg, mul_div_mul_left _ _ hk]

private theorem ut_solve_const_mul_fun {k : K} (hk : k ≠ 0) (Q : (Fin 8 → K) → K) :
    solve (fun f ↦ k * Q f) = solve Q :=
  funext (solve_const_mul hk Q)

/-- The first top is unchanged by a nonzero scalar. Project-local. -/
theorem Initial.top₁_const_mul {k : K} (hk : k ≠ 0) (Q : (Fin 8 → K) → K) (v : Initial K) :
    v.top₁ (fun f ↦ k * Q f) = v.top₁ Q := by
  simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    ut_solve_const_mul_fun hk]

/-- Eight-slope regularity is unchanged by a nonzero scalar. Project-local. -/
theorem Initial.eightSlopeRegular_const_mul_iff {k : K} (hk : k ≠ 0) (Q : (Fin 8 → K) → K)
    (v : Initial K) : v.EightSlopeRegular (fun f ↦ k * Q f) ↔ v.EightSlopeRegular Q := by
  have hs (f : Fin 8 → K) : slope (fun f ↦ k * Q f) f = k * slope Q f := by
    simp only [slope]; ring
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
    Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
    Initial.x₁₃₄, Initial.x₂₃₄, ut_solve_const_mul_fun hk, hs, ne_eq, mul_eq_zero, hk, false_or]

/-- Base independence is unchanged by a nonzero scalar. Project-local. -/
theorem topBaseIndependent_const_mul_iff {k : K} (hk : k ≠ 0) (Q : (Fin 8 → K) → K) :
    TopBaseIndependent (fun f ↦ k * Q f) ↔ TopBaseIndependent Q := by
  simp only [TopBaseIndependent, Initial.top₁_const_mul hk,
    Initial.eightSlopeRegular_const_mul_iff hk]

/-- Singleton independence is unchanged by a nonzero scalar. Project-local. -/
theorem topSingletonIndependent_const_mul_iff {k : K} (hk : k ≠ 0) (Q : (Fin 8 → K) → K) :
    TopSingletonIndependent (fun f ↦ k * Q f) ↔ TopSingletonIndependent Q := by
  simp only [TopSingletonIndependent, Initial.top₁_const_mul hk,
    Initial.eightSlopeRegular_const_mul_iff hk]

end Indep

/-! ## Project-local Mathlib supplement — the normalised edge family -/

section Edge

/-- Evaluation of the normalised edge family `u0EdgeQuad 1 r t`. Project-local (public restatement
of a private computation of `CubeTypeU0EdgeQuad`). -/
theorem evalP_u0EdgeQuad_one_eq (r t : K) : evalP (u0EdgeQuad 1 r t) =
    fun f ↦ (f 0 + r * f 2 + t) * (r * f 7 + f 5 + t) - (f 1 + r * f 4 + t) * (f 3 + r * f 6 + t) := by
  funext f
  simp only [evalP, u0EdgeQuad, map_mul, map_add, map_sub, eval_C, eval_X]
  ring

/-- Slope of the normalised edge family. Project-local. -/
theorem slope_u0EdgeQuad_one (r t : K) (f : Fin 8 → K) :
    slope (evalP (u0EdgeQuad 1 r t)) f = r * (f 0 + r * f 2 + t) := by
  rw [evalP_u0EdgeQuad_one_eq]
  simp only [slope, update, Fin.isValue]
  simp
  ring

/-- Solved value of the normalised edge family. Project-local. -/
theorem solve_u0EdgeQuad_one (r t : K) (f : Fin 8 → K) :
    solve (evalP (u0EdgeQuad 1 r t)) f = ((f 1 + r * f 4 + t) * (f 3 + r * f 6 + t) -
      (f 0 + r * f 2 + t) * (f 5 + t)) / (r * (f 0 + r * f 2 + t)) := by
  rw [solve, slope_u0EdgeQuad_one]
  congr 1
  rw [evalP_u0EdgeQuad_one_eq]
  simp [update]

/-- **Edge packet**: base `(r - 1) t + (z - 1) r`, singletons `s - t, 1 - t, 1 - t, 1 - t`, all
pair values `0`. Project-local (an explicit witness datum). -/
def u0EdgeTopPacket (r t z s : K) : Initial K :=
  ⟨(r - 1) * t + (z - 1) * r, s - t, 1 - t, 1 - t, 1 - t, 0, 0, 0, 0, 0, 0⟩

private theorem ut_edge_solve_face (r t a b c d e f g : K) :
    solve (evalP (u0EdgeQuad 1 r t)) (face a b c d e f g) =
      ((b + r * e + t) * (d + r * g + t) - (a + r * c + t) * (f + t)) / (r * (a + r * c + t)) := by
  rw [solve_u0EdgeQuad_one]
  simp only [face, Matrix.cons_val]

private theorem ut_edge_slope_face (r t a b c d e f g : K) :
    slope (evalP (u0EdgeQuad 1 r t)) (face a b c d e f g) = r * (a + r * c + t) := by
  rw [slope_u0EdgeQuad_one]
  simp only [face, Matrix.cons_val]

private theorem ut_edge_lower {r z : K} (s t : K) (hr : r ≠ 0) (hz : z ≠ 0) :
    (u0EdgeTopPacket r t z s).x₁₂₃ (evalP (u0EdgeQuad 1 r t)) = s / (z * r ^ 2) - t / r ∧
    (u0EdgeTopPacket r t z s).x₁₂₄ (evalP (u0EdgeQuad 1 r t)) = s / (z * r ^ 2) - t / r ∧
    (u0EdgeTopPacket r t z s).x₁₃₄ (evalP (u0EdgeQuad 1 r t)) = s / (z * r ^ 2) - t / r ∧
    (u0EdgeTopPacket r t z s).x₂₃₄ (evalP (u0EdgeQuad 1 r t)) = 1 / (z * r ^ 2) - t / r := by
  have hb : (r - 1) * t + (z - 1) * r + r * (1 - t) + t = z * r := by ring
  have e123 : (u0EdgeTopPacket r t z s).x₁₂₃ (evalP (u0EdgeQuad 1 r t)) =
      s / (z * r ^ 2) - t / r := by
    rw [Initial.x₁₂₃, Initial.faceLower₁₂₃, ut_edge_solve_face]
    simp only [u0EdgeTopPacket, hb]
    field_simp
    ring
  have e124 : (u0EdgeTopPacket r t z s).x₁₂₄ (evalP (u0EdgeQuad 1 r t)) =
      s / (z * r ^ 2) - t / r := by
    rw [Initial.x₁₂₄, Initial.faceLower₁₂₄, ut_edge_solve_face]
    simp only [u0EdgeTopPacket, hb]
    field_simp
    ring
  have e134 : (u0EdgeTopPacket r t z s).x₁₃₄ (evalP (u0EdgeQuad 1 r t)) =
      s / (z * r ^ 2) - t / r := by
    rw [Initial.x₁₃₄, Initial.faceLower₁₃₄, ut_edge_solve_face]
    simp only [u0EdgeTopPacket, hb]
    field_simp
    ring
  have e234 : (u0EdgeTopPacket r t z s).x₂₃₄ (evalP (u0EdgeQuad 1 r t)) =
      1 / (z * r ^ 2) - t / r := by
    rw [Initial.x₂₃₄, Initial.faceLower₂₃₄, ut_edge_solve_face]
    simp only [u0EdgeTopPacket, hb]
    field_simp
    ring
  exact ⟨e123, e124, e134, e234⟩

/-- **The edge packet is regular, with an explicit top** (`r, z, s ≠ 0`). Project-local. -/
theorem u0EdgeTopPacket_spec {r z s : K} (t : K) (hr : r ≠ 0) (hz : z ≠ 0) (hs : s ≠ 0) :
    (u0EdgeTopPacket r t z s).EightSlopeRegular (evalP (u0EdgeQuad 1 r t)) ∧
      (u0EdgeTopPacket r t z s).top₁ (evalP (u0EdgeQuad 1 r t)) =
        s * (1 - z) / (z ^ 2 * r ^ 3) + (1 - r) * t / r ^ 2 := by
  have hb : (r - 1) * t + (z - 1) * r + r * (1 - t) + t = z * r := by ring
  obtain ⟨e123, e124, e134, -⟩ := ut_edge_lower s t hr hz
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, ut_edge_slope_face]
    simp only [u0EdgeTopPacket, hb, mul_zero, add_zero, sub_add_cancel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hr, hz, hs]
  · rw [Initial.top₁, Initial.faceUpper₁, ut_edge_solve_face, e123, e124, e134]
    simp only [u0EdgeTopPacket, mul_zero, add_zero, sub_add_cancel]
    field_simp
    ring

/-- **The edge family has neither independence** (`a, b ≠ 0`, `2 ≠ 0`): the first top depends on
the base and on the singleton `x₁`. Statement about `top₁` and the fixed face order only; not an
O2-E separation, not N2/O2, not BHCC. -/
theorem u0EdgeQuad_not_topIndependent {a b : K} (c : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    ¬ TopBaseIndependent (evalP (u0EdgeQuad a b c)) ∧
      ¬ TopSingletonIndependent (evalP (u0EdgeQuad a b c)) := by
  have e : evalP (u0EdgeQuad a b c) = fun f ↦ a ^ 2 * evalP (u0EdgeQuad 1 (b / a) (c / a)) f := by
    funext f
    rw [u0EdgeQuad_scale b c ha]
    simp [evalP]
  have hk : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [e, topBaseIndependent_const_mul_iff hk, topSingletonIndependent_const_mul_iff hk]
  have hr : b / a ≠ 0 := div_ne_zero hb ha
  set r := b / a
  set t := c / a
  obtain ⟨g11, t11⟩ := u0EdgeTopPacket_spec t hr one_ne_zero one_ne_zero
  obtain ⟨g21, t21⟩ := u0EdgeTopPacket_spec t hr h2 one_ne_zero
  obtain ⟨g22, t22⟩ := u0EdgeTopPacket_spec t hr h2 h2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : ({ u0EdgeTopPacket r t 1 1 with x := (r - 1) * t + (2 - 1) * r } : Initial K) =
        u0EdgeTopPacket r t 2 1 := rfl
    have := h (u0EdgeTopPacket r t 1 1) ((r - 1) * t + (2 - 1) * r) g11 (hx ▸ g21)
    rw [hx, t11, t21] at this
    field_simp at this
    exact h2 (by linear_combination 2 * this)
  · have := h _ _ g21 g22 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [t21, t22] at this
    field_simp at this
    exact h2 (by linear_combination 2 * this)

/-- **The edge packet agrees** (`r, z, s ≠ 0`): all four tops coincide. Project-local; one explicit
datum, not a classification. -/
theorem u0EdgeTopPacket_agree {r z s : K} (t : K) (hr : r ≠ 0) (hz : z ≠ 0) (hs : s ≠ 0) :
    (u0EdgeTopPacket r t z s).Agree (evalP (u0EdgeQuad 1 r t)) := by
  obtain ⟨e123, e124, e134, e234⟩ := ut_edge_lower s t hr hz
  refine ⟨?_, ?_, ?_⟩
  · rw [Initial.top₁, Initial.faceUpper₁, ut_edge_solve_face, e123, e124, e134,
      Initial.top₂, Initial.faceUpper₂, ut_edge_solve_face, e123, e124, e234]
    simp only [u0EdgeTopPacket, mul_zero, add_zero, sub_add_cancel]
    field_simp
    ring
  · rw [Initial.top₁, Initial.faceUpper₁, ut_edge_solve_face, e123, e124, e134,
      Initial.top₃, Initial.faceUpper₃, ut_edge_solve_face, e123, e134, e234]
    simp only [u0EdgeTopPacket, mul_zero, add_zero, sub_add_cancel]
    field_simp
    ring
  · rw [Initial.top₁, Initial.faceUpper₁, ut_edge_solve_face, e123, e124, e134,
      Initial.top₄, Initial.faceUpper₄, ut_edge_solve_face, e124, e134, e234]
    simp only [u0EdgeTopPacket, mul_zero, add_zero, sub_add_cancel]
    field_simp
    ring

end Edge

/-! ## Project-local Mathlib supplement — translated Miwa -/

section Miwa

/-- The polynomial of the base branch of `U0QuadNF` (verbatim): `a X₀ X₇ + b X₁ X₆ - b X₂ X₅ +
b X₃ X₄`. Project-local (chapter `Classification_CubeTypeU0Top`). -/
def u0MiwaPoly (a b : K) : MvPolynomial (Fin 8) K :=
  C a * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4

/-- The translated base-branch polynomial evaluates to translated Miwa with the BKP sign pattern.
Project-local. -/
theorem evalP_u0Transl_u0MiwaPoly (a b t : K) :
    evalP (u0Transl t (u0MiwaPoly a b)) = fun f ↦ miwa a b (-b) b (fun i ↦ f i + t) := by
  funext f
  rw [evalP_u0Transl]
  simp only [evalP, u0MiwaPoly, miwa, map_add, map_sub, map_mul, eval_C, eval_X]
  ring

/-- Slope of translated Miwa. Project-local. -/
theorem slope_miwaTransl (A B t : K) (F : Fin 8 → K) :
    slope (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t)) F = A * (F 0 + t) := by
  simp only [slope, miwa, update, Fin.isValue]
  simp
  ring

private theorem ut_miwa_solve_face (A B t a b c d e f g : K) :
    solve (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t)) (face a b c d e f g) =
      -(A * (a + t) * t + (B * (b + t) * (g + t) - B * (c + t) * (f + t) +
        B * (d + t) * (e + t))) / (A * (a + t)) := by
  rw [solve, slope_miwaTransl]
  simp only [face, miwa, update, Fin.isValue]
  simp
  ring

private theorem ut_miwa_slope_face (A B t a b c d e f g : K) :
    slope (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t)) (face a b c d e f g) = A * (a + t) := by
  rw [slope_miwaTransl]
  simp [face]

/-- **Top of translated Miwa** (`A ≠ 0`, `x + t ≠ 0`, `x₁ + t ≠ 0`): `top₁` is
`(B/A)² Pf(v + t)/(x + t) - t`, a function of the base and the pairs only. Fixed face order,
`top₁` only. Project-local. -/
theorem miwaTransl_top₁ {A : K} (B t : K) (hA : A ≠ 0) (v : Initial K) (h0 : v.x + t ≠ 0)
    (h1 : v.x₁ + t ≠ 0) :
    v.top₁ (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t)) = (B / A) ^ 2 *
      ((v.x₁₂ + t) * (v.x₃₄ + t) - (v.x₁₃ + t) * (v.x₂₄ + t) + (v.x₁₄ + t) * (v.x₂₃ + t)) /
        (v.x + t) - t := by
  simp only [Initial.top₁, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, ut_miwa_solve_face]
  field_simp
  ring

private theorem ut_miwa_regular {A B t : K} {v : Initial K}
    (hv : v.EightSlopeRegular (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t))) :
    A ≠ 0 ∧ v.x + t ≠ 0 ∧ v.x₁ + t ≠ 0 := by
  obtain ⟨l1, -, -, -, u1, -⟩ := hv
  rw [Initial.faceLower₁₂₃, ut_miwa_slope_face] at l1
  rw [Initial.faceUpper₁, ut_miwa_slope_face] at u1
  exact ⟨left_ne_zero_of_mul l1, right_ne_zero_of_mul l1, right_ne_zero_of_mul u1⟩

/-- **Singleton independence of translated Miwa**, for every `A, B, t`. Statement about `top₁` and
the fixed face order; not an O2-E separation, not N2/O2, not BHCC. -/
theorem miwaTransl_topSingletonIndependent (A B t : K) :
    TopSingletonIndependent (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t)) := by
  intro v w hv hw hs
  obtain ⟨hA, hv0, hv1⟩ := ut_miwa_regular hv
  obtain ⟨-, hw0, hw1⟩ := ut_miwa_regular hw
  obtain ⟨e0, e12, e13, e14, e23, e24, e34⟩ := hs
  rw [miwaTransl_top₁ B t hA v hv0 hv1, miwaTransl_top₁ B t hA w hw0 hw1, e0, e12, e13, e14,
    e23, e24, e34]

/-- **Miwa packet**: base `z - t`, singletons `1 - t`, `x₁₂ = x₃₄ = 1 - t`, the other pairs `-t`.
Project-local (an explicit witness datum). -/
def miwaTopPacket (t z : K) : Initial K :=
  ⟨z - t, 1 - t, 1 - t, 1 - t, 1 - t, 1 - t, -t, -t, -t, -t, 1 - t⟩

/-- **The Miwa packet is regular, with top `(B/A)²/z - t`** (`A, z ≠ 0`). Project-local. -/
theorem miwaTopPacket_spec {A z : K} (B t : K) (hA : A ≠ 0) (hz : z ≠ 0) :
    (miwaTopPacket t z).EightSlopeRegular (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t)) ∧
      (miwaTopPacket t z).top₁ (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t)) =
        (B / A) ^ 2 / z - t := by
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, ut_miwa_slope_face]
    simp [miwaTopPacket, hA, hz]
  · rw [miwaTransl_top₁ B t hA _ (by simp [miwaTopPacket, hz]) (by simp [miwaTopPacket])]
    simp only [miwaTopPacket, sub_add_cancel, neg_add_cancel]
    ring

/-- **Translated Miwa depends on the base** (`A, B ≠ 0`, `2 ≠ 0`). Statement about `top₁` and the
fixed face order; not an O2-E separation, not N2/O2, not BHCC. -/
theorem miwaTransl_not_topBaseIndependent {A B : K} (t : K) (hA : A ≠ 0) (hB : B ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    ¬ TopBaseIndependent (fun f ↦ miwa A B (-B) B (fun i ↦ f i + t)) := by
  intro h
  obtain ⟨g1, t1⟩ := miwaTopPacket_spec B t hA (one_ne_zero (α := K))
  obtain ⟨g2, t2⟩ := miwaTopPacket_spec B t hA h2
  have hx : ({ miwaTopPacket t 1 with x := 2 - t } : Initial K) = miwaTopPacket t 2 := rfl
  have := h (miwaTopPacket t 1) (2 - t) g1 (hx ▸ g2)
  rw [hx, t1, t2] at this
  field_simp at this
  exact hB (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination this))

end Miwa

/-! ## Project-local Mathlib supplement — affine rank-one independence -/

section AffineIndep

/-- **Base independence of an affine rank-one equation** (all `bᵢ ≠ 0`): iff `b₄ + b₅ + b₆ = 0`.
Statement about `top₁` and the fixed face order (every datum is regular); not an O2-E
separation, not N2/O2, not BHCC. Project-local (chapter `Classification_CubeTypeU0Top`). -/
theorem affine_rankOne_topBaseIndependent_iff (γ : K) {b : Fin 8 → K} (hb : RankOne b)
    (hne : ∀ i, b i ≠ 0) :
    TopBaseIndependent (fun f ↦ γ + linear b f) ↔ b 4 + b 5 + b 6 = 0 := by
  have h7 := hne 7
  constructor
  · intro h
    let v₀ : Initial K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    have e := h v₀ 1 (affine_eightSlopeRegular γ h7 _) (affine_eightSlopeRegular γ h7 _)
    have d := affineRankOne_top₁_update_x γ h7 hb v₀ 1
    rw [← e, sub_self] at d
    have hb7 : b 7 ^ 2 ≠ 0 := pow_ne_zero 2 h7
    have : b 0 * (b 4 + b 5 + b 6) = 0 := by
      have := d.symm
      rw [div_eq_zero_iff] at this
      simpa [v₀, hb7] using this
    exact (mul_eq_zero.mp this).resolve_left (hne 0)
  · intro hs v z _ _
    have d := affineRankOne_top₁_update_x γ h7 hb v z
    rw [hs, mul_zero, zero_mul, zero_div, sub_eq_zero] at d
    exact d.symm

/-- **Singleton independence of an affine rank-one equation** (all `bᵢ ≠ 0`): iff
`b₄ + b₅ = 0 ∧ b₅ + b₆ = 0`. Statement about `top₁` and the fixed face order; not an O2-E
separation, not N2/O2, not BHCC. Project-local (chapter `Classification_CubeTypeU0Top`). -/
theorem affine_rankOne_topSingletonIndependent_iff (γ : K) {b : Fin 8 → K} (hb : RankOne b)
    (hne : ∀ i, b i ≠ 0) :
    TopSingletonIndependent (fun f ↦ γ + linear b f) ↔ b 4 + b 5 = 0 ∧ b 5 + b 6 = 0 := by
  have h7 := hne 7
  have hb7 : b 7 ^ 2 ≠ 0 := pow_ne_zero 2 h7
  constructor
  · intro h
    let v₀ : Initial K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    have e1 := h { v₀ with x₁ := 1 } v₀ (affine_eightSlopeRegular γ h7 _)
      (affine_eightSlopeRegular γ h7 _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have e4 := h { v₀ with x₄ := 1 } v₀ (affine_eightSlopeRegular γ h7 _)
      (affine_eightSlopeRegular γ h7 _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have d1 := affineRankOne_top₁_sub_of_sameBasePairs γ h7 hb (v := { v₀ with x₁ := 1 })
      (w := v₀) rfl rfl rfl rfl rfl rfl rfl
    have d4 := affineRankOne_top₁_sub_of_sameBasePairs γ h7 hb (v := { v₀ with x₄ := 1 })
      (w := v₀) rfl rfl rfl rfl rfl rfl rfl
    rw [e1, sub_self, mul_zero] at d1
    rw [e4, sub_self, mul_zero] at d4
    simp only [v₀, sub_self, sub_zero, mul_zero, add_zero, zero_add, mul_one] at d1 d4
    exact ⟨(mul_eq_zero.mp d1.symm).resolve_left (hne 1),
      (mul_eq_zero.mp d4.symm).resolve_left (hne 3)⟩
  · rintro ⟨h45, h56⟩ v w _ _ ⟨h0, h12, h13, h14, h23, h24, h34⟩
    have d := affineRankOne_top₁_sub_of_sameBasePairs γ h7 hb h0 h12 h13 h14 h23 h24 h34
    rw [h45, h56] at d
    simp only [mul_zero, zero_mul, add_zero] at d
    exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left hb7)

end AffineIndep

/-! ## Project-local Mathlib supplement — the degree-two dichotomy -/

section Dichotomy

private theorem ut_affine_reduction [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hd1 : R.totalDegree ≤ 1) (hv : R.vars = Finset.univ) (hga : GenericAgree (evalP R)) :
    evalP R = (fun f ↦ R.coeff 0 + linear (fun i ↦ R.coeff (Finsupp.single i 1)) f) ∧
      RankOne (fun i ↦ R.coeff (Finsupp.single i 1)) ∧
      ∀ i, R.coeff (Finsupp.single i 1) ≠ 0 := by
  have e := evalP_eq_affineLinear hd1
  rw [e] at hga
  refine ⟨e, ((genericAgree_affineLinear_iff _ _).mp hga).2, fun i ↦ ?_⟩
  exact coeff_single_ne_zero_of_mem_vars hd1 (hv ▸ Finset.mem_univ i)

private theorem ut_edge_transfer {R : MvPolynomial (Fin 8) K} {s₀ s₂ s₇ : K} (hs₀ : s₀ ≠ 0)
    (hs₂ : s₂ ≠ 0) (h2 : (2 : K) ≠ 0) (h : C s₂ * R = u0EdgeQuad s₀ s₂ s₇) :
    ¬ TopBaseIndependent (evalP R) ∧ ¬ TopSingletonIndependent (evalP R) := by
  have e : evalP (u0EdgeQuad s₀ s₂ s₇) = fun f ↦ s₂ * evalP R f := by
    rw [← h]
    funext f
    simp [evalP]
  obtain ⟨n1, n2⟩ := u0EdgeQuad_not_topIndependent s₇ hs₀ hs₂ h2
  rw [e, topBaseIndependent_const_mul_iff hs₂] at n1
  rw [e, topSingletonIndependent_const_mul_iff hs₂] at n2
  exact ⟨n1, n2⟩

/-- **Base independence on the degree-two `U₀` stratum** (char `0`, `R` irreducible, multi-affine,
total degree `≤ 2`, full support, generic agreement): iff `R` has total degree `≤ 1` and
`b₄ + b₅ + b₆ = 0` for the linear coefficients. Statement about `top₁` and the fixed face order;
not an O2-E separation, not an even/odd Möbius invariance statement, not a classification of `U₀`
in higher degree, not N2/O2, not BHCC. Project-local (chapter `Classification_CubeTypeU0Top`). -/
theorem u0Quad_topBaseIndependent_iff [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hga : GenericAgree (evalP R)) :
    TopBaseIndependent (evalP R) ↔ R.totalDegree ≤ 1 ∧
      R.coeff (Finsupp.single 4 1) + R.coeff (Finsupp.single 5 1) +
        R.coeff (Finsupp.single 6 1) = 0 := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  constructor
  · intro h
    obtain ⟨s₀, s₂, s₇, -, hb⟩ := (genericAgree_iff_u0QuadNF hirr hR hd hv).mp hga
    rcases hb with ⟨-, -, -, hd1, -⟩ | ⟨-, hs₀, B, hB, hRe⟩ | ⟨hs₂, hs₀, hRe⟩
    · obtain ⟨e, hb1, hne⟩ := ut_affine_reduction hd1 hv hga
      rw [e] at h
      exact ⟨hd1, (affine_rankOne_topBaseIndependent_iff _ hb1 hne).mp h⟩
    · exfalso
      have e : evalP R = fun f ↦ miwa s₀ B (-B) B (fun i ↦ f i + s₇ / s₀) := by
        rw [hRe]
        exact evalP_u0Transl_u0MiwaPoly s₀ B (s₇ / s₀)
      rw [e] at h
      exact miwaTransl_not_topBaseIndependent (s₇ / s₀) hs₀ hB two_ne_zero h
    · exact absurd h (ut_edge_transfer hs₀ hs₂ two_ne_zero hRe).1
  · rintro ⟨hd1, hs⟩
    obtain ⟨e, hb1, hne⟩ := ut_affine_reduction hd1 hv hga
    rw [e]
    exact (affine_rankOne_topBaseIndependent_iff _ hb1 hne).mpr hs

/-- **Singleton independence on the degree-two `U₀` stratum** (char `0`, `R` irreducible,
multi-affine, total degree `≤ 2`, full support, generic agreement): iff the slope is `a X₀ + c`
with `a ≠ 0` (translated Miwa), or `R` has total degree `≤ 1` with `b₄ + b₅ = 0` and
`b₅ + b₆ = 0`. Statement about `top₁` and the fixed face order; not an O2-E separation, not an
even/odd Möbius invariance statement, not a classification of `U₀` in higher degree, not N2/O2,
not BHCC. Project-local (chapter `Classification_CubeTypeU0Top`). -/
theorem u0Quad_topSingletonIndependent_iff [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hga : GenericAgree (evalP R)) :
    TopSingletonIndependent (evalP R) ↔
      (∃ a : K, a ≠ 0 ∧ ∃ c : K, slopePoly R = C a * X 0 + C c) ∨
        (R.totalDegree ≤ 1 ∧ R.coeff (Finsupp.single 4 1) + R.coeff (Finsupp.single 5 1) = 0 ∧
          R.coeff (Finsupp.single 5 1) + R.coeff (Finsupp.single 6 1) = 0) := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  constructor
  · intro h
    obtain ⟨s₀, s₂, s₇, hsl, hb⟩ := (genericAgree_iff_u0QuadNF hirr hR hd hv).mp hga
    rcases hb with ⟨-, -, -, hd1, -⟩ | ⟨hs₂, hs₀, -⟩ | ⟨hs₂, hs₀, hRe⟩
    · obtain ⟨e, hb1, hne⟩ := ut_affine_reduction hd1 hv hga
      rw [e] at h
      exact Or.inr ⟨hd1, (affine_rankOne_topSingletonIndependent_iff _ hb1 hne).mp h⟩
    · refine Or.inl ⟨s₀, hs₀, s₇, ?_⟩
      rw [hsl, hs₂, C_0, zero_mul, add_zero]
    · exact absurd h (ut_edge_transfer hs₀ hs₂ two_ne_zero hRe).2
  · rintro (⟨a, ha, c, hs⟩ | ⟨hd1, h45, h56⟩)
    · obtain ⟨B, -, hRe⟩ := (genericAgree_iff_miwa_of_baseSlope_affine hirr hR hd ha hs).mp hga
      have e : evalP R = fun f ↦ miwa a B (-B) B (fun i ↦ f i + c / a) := by
        rw [hRe]
        exact evalP_u0Transl_u0MiwaPoly a B (c / a)
      rw [e]
      exact miwaTransl_topSingletonIndependent a B (c / a)
    · obtain ⟨e, hb1, hne⟩ := ut_affine_reduction hd1 hv hga
      rw [e]
      exact (affine_rankOne_topSingletonIndependent_iff _ hb1 hne).mpr ⟨h45, h56⟩

end Dichotomy

end

end IntegrableSystems.CubeType
