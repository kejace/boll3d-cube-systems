module

public import IntegrableSystems.Classification.O2Face.FaceMiwa8

/-!
# Independent scaling at all sixteen vertices

Vertices use weight order: the eleven initial coordinates, then `123,124,134,234`,
then `1234`. A face rule is pulled back by multiplying each local input by the
scale of its global vertex. No roots or algebraic closure are needed.

The generic-agreement theorem assumes multiaffine faces, as the forward solver
uses the affine coefficient in the last slot. It holds over finite fields too,
using polynomial substitution rather than an appeal to density.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial IntegrableSystems.CubeType

/-- Global vertices of the four lower faces, in local weight order. -/
def lowerVertex : Fin 4 → Fin 8 → Fin 16 :=
  ![![0, 1, 2, 3, 5, 6, 8, 11], ![0, 1, 2, 4, 5, 7, 9, 12],
    ![0, 1, 3, 4, 6, 7, 10, 13], ![0, 2, 3, 4, 8, 9, 10, 14]]

/-- Global vertices of the four upper faces, in local weight order. -/
def upperVertex : Fin 4 → Fin 8 → Fin 16 :=
  ![![1, 5, 6, 7, 11, 12, 13, 15], ![2, 5, 8, 9, 11, 12, 14, 15],
    ![3, 6, 8, 10, 11, 13, 14, 15], ![4, 7, 9, 10, 12, 13, 14, 15]]

/-- Pull back all eight face equations by sixteen independent vertex scales. -/
def vertexScale16 {K : Type*} [Mul K] (s : Fin 16 → K) (S : Face8System K) :
    Face8System K where
  lower ℓ f := S.lower ℓ (fun j ↦ s (lowerVertex ℓ j) * f j)
  upper i f := S.upper i (fun j ↦ s (upperVertex i j) * f j)

section Field

variable {K : Type*} [Field K]

/-- Scaling commutes with updating one local coordinate. -/
theorem scale_update (s f : Fin 8 → K) (i : Fin 8) (y : K) :
    (fun j ↦ s j * update f i y j) = update (fun j ↦ s j * f j) i (s i * y) := by
  ext j
  by_cases hj : j = i
  · subst j; simp
  · simp [update_of_ne hj]

/-- Input scaling preserves functional multiaffinity, even at zero scales. -/
theorem multiAffine_inputScale {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (s : Fin 8 → K) : MultiAffine (fun f ↦ Q (fun j ↦ s j * f j)) := by
  intro f i y
  simp only [scale_update, mul_zero, mul_one]
  rw [hQ _ i (s i * y), hQ _ i (s i)]
  ring

/-- All sixteen input scales preserve multiaffinity. -/
theorem vertexScale16_multiAffine {S : Face8System K} (hS : S.MultiAffine)
    (s : Fin 16 → K) : (vertexScale16 s S).MultiAffine :=
  ⟨fun ℓ ↦ multiAffine_inputScale (hS.1 ℓ) _,
    fun i ↦ multiAffine_inputScale (hS.2 i) _⟩

/-- Identity law for the vertex action. -/
@[simp] theorem vertexScale16_one (S : Face8System K) :
    vertexScale16 (fun _ ↦ 1) S = S := by
  cases S
  simp [vertexScale16]

/-- Composition law for the vertex action (pointwise multiplication). -/
theorem vertexScale16_mul (s t : Fin 16 → K) (S : Face8System K) :
    vertexScale16 s (vertexScale16 t S) = vertexScale16 (fun v ↦ s v * t v) S := by
  simp only [vertexScale16, mul_left_comm (t _) (s _), ← mul_assoc]

/-- The last-slot coefficient is multiplied by the last-slot scale. -/
theorem slope_inputScale {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (s f : Fin 8 → K) :
    slope (fun g ↦ Q (fun j ↦ s j * g j)) f =
      s 7 * slope Q (fun j ↦ s j * f j) := by
  simp only [slope, scale_update, mul_one, mul_zero]
  rw [hQ _ 7 (s 7)]
  ring

/-- The solved value transforms contravariantly, including at zero slopes. -/
theorem solve_inputScale {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (s f : Fin 8 → K) :
    solve (fun g ↦ Q (fun j ↦ s j * g j)) f =
      solve Q (fun j ↦ s j * f j) / s 7 := by
  rw [solve, solve, slope_inputScale hQ, div_div, mul_comm (s 7)]
  simp only [scale_update, mul_zero]

/-- Scale the eleven freely prescribed coordinates. -/
def scaleInitial (s : Fin 16 → K) (v : Initial K) : Initial K :=
  ⟨s 0 * v.x, s 1 * v.x₁, s 2 * v.x₂, s 3 * v.x₃, s 4 * v.x₄,
    s 5 * v.x₁₂, s 6 * v.x₁₃, s 7 * v.x₁₄, s 8 * v.x₂₃,
    s 9 * v.x₂₄, s 10 * v.x₃₄⟩

private theorem scale_lowerFace (s : Fin 16 → K) (v : Initial K) (ℓ : Fin 4) :
    (fun j ↦ s (lowerVertex ℓ j) * v.lowerFace ℓ j) =
      (scaleInitial s v).lowerFace ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [lowerVertex, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, scaleInitial]

private theorem scale_lowerSolve {S : Face8System K} (hS : S.MultiAffine)
    (s : Fin 16 → K) (v : Initial K) (ℓ : Fin 4) :
    v.lowerSolveS (vertexScale16 s S) ℓ =
      (scaleInitial s v).lowerSolveS S ℓ / s (lowerVertex ℓ 7) := by
  unfold Initial.lowerSolveS
  rw [← scale_lowerFace]
  exact solve_inputScale (hS.1 ℓ) _ _

private theorem scale_upperFace {S : Face8System K} (hS : S.MultiAffine)
    {s : Fin 16 → K} (hs : ∀ v, s v ≠ 0) (v : Initial K) (i : Fin 4) :
    (fun j ↦ s (upperVertex i j) * v.upperFaceS (vertexScale16 s S) i j) =
      (scaleInitial s v).upperFaceS S i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperVertex, lowerVertex, Initial.upperFaceS, scale_lowerSolve hS,
      face, scaleInitial, mul_div_cancel₀ _ (hs _)]

/-- Pointwise covariance of eight-slope regularity. -/
theorem eightSlopeRegularS_vertexScale16_iff {S : Face8System K} (hS : S.MultiAffine)
    {s : Fin 16 → K} (hs : ∀ v, s v ≠ 0) (v : Initial K) :
    v.EightSlopeRegularS (vertexScale16 s S) ↔
      (scaleInitial s v).EightSlopeRegularS S := by
  have hl (ℓ : Fin 4) : slope ((vertexScale16 s S).lower ℓ) (v.lowerFace ℓ) =
      s (lowerVertex ℓ 7) * slope (S.lower ℓ) ((scaleInitial s v).lowerFace ℓ) := by
    change slope (fun f ↦ S.lower ℓ (fun j ↦ s (lowerVertex ℓ j) * f j)) _ = _
    rw [slope_inputScale (hS.1 ℓ), scale_lowerFace]
  have hu (i : Fin 4) : slope ((vertexScale16 s S).upper i)
      (v.upperFaceS (vertexScale16 s S) i) =
      s (upperVertex i 7) * slope (S.upper i) ((scaleInitial s v).upperFaceS S i) := by
    change slope (fun f ↦ S.upper i (fun j ↦ s (upperVertex i j) * f j)) _ = _
    rw [slope_inputScale (hS.2 i), scale_upperFace hS hs]
  simp only [Initial.EightSlopeRegularS, hl, hu, mul_ne_zero_iff]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨fun ℓ ↦ (hl ℓ).2, fun i ↦ (hu i).2⟩
  · rintro ⟨hl, hu⟩
    exact ⟨fun ℓ ↦ ⟨hs _, hl ℓ⟩, fun i ↦ ⟨hs _, hu i⟩⟩

/-- All four top values acquire the same inverse scale. -/
theorem topS_vertexScale16 {S : Face8System K} (hS : S.MultiAffine)
    {s : Fin 16 → K} (hs : ∀ v, s v ≠ 0) (v : Initial K) (i : Fin 4) :
    v.topS (vertexScale16 s S) i = (scaleInitial s v).topS S i / s 15 := by
  have hi : upperVertex i 7 = 15 := by fin_cases i <;> rfl
  unfold Initial.topS
  change solve (fun f ↦ S.upper i (fun j ↦ s (upperVertex i j) * f j)) _ = _
  rw [solve_inputScale (hS.2 i), scale_upperFace hS hs, hi]

/-- Pointwise covariance of agreement. -/
theorem agreeS_vertexScale16_iff {S : Face8System K} (hS : S.MultiAffine)
    {s : Fin 16 → K} (hs : ∀ v, s v ≠ 0) (v : Initial K) :
    v.AgreeS (vertexScale16 s S) ↔ (scaleInitial s v).AgreeS S := by
  simp only [Initial.AgreeS, topS_vertexScale16 hS hs, div_left_inj₀ (hs 15)]

/-- Inverse scales undo the action. -/
@[simp] theorem vertexScale16_inv {s : Fin 16 → K} (hs : ∀ v, s v ≠ 0)
    (S : Face8System K) :
    vertexScale16 (fun v ↦ (s v)⁻¹) (vertexScale16 s S) = S := by
  rw [vertexScale16_mul]
  simpa only [inv_mul_cancel₀ (hs _)] using vertexScale16_one S

private theorem eval_bind_scale (s z : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    eval z (bind₁ (fun k ↦ C (s k) * X k) p) = eval (fun k ↦ s k * z k) p := by
  rw [show MvPolynomial.eval z = eval₂Hom (RingHom.id K) z from rfl, eval₂Hom_bind₁]
  simp

private theorem bind_scale_inverse {s t : Fin 11 → K} (hst : ∀ k, t k * s k = 1)
    (p : MvPolynomial (Fin 11) K) :
    bind₁ (fun k ↦ C (t k) * X k) (bind₁ (fun k ↦ C (s k) * X k) p) = p := by
  rw [bind₁_bind₁]
  have he : (fun k ↦ bind₁ (fun k ↦ C (t k) * X k) (C (s k) * X k)) = X := by
    funext k
    simp only [map_mul, bind₁_C_right, bind₁_X_right]
    rw [← mul_assoc, ← C_mul, mul_comm (s k), hst, C_1, one_mul]
  rw [he, bind₁_X_left, AlgHom.id_apply]

private theorem initialOfCoords_scale (s : Fin 16 → K) (z : Fin 11 → K) :
    initialOfCoords (fun k ↦ s ⟨k, by omega⟩ * z k) =
      scaleInitial s (initialOfCoords z) := rfl

/-- Pull back the polynomial witnessing generic agreement. No infinite-field
hypothesis is used, so finite-field principal-open semantics are preserved. -/
theorem genericAgreeS_vertexScale16 {S : Face8System K} (hS : S.MultiAffine)
    {s : Fin 16 → K} (hs : ∀ v, s v ≠ 0) (h : GenericAgreeS S) :
    GenericAgreeS (vertexScale16 s S) := by
  obtain ⟨g, hg, hgz⟩ := h
  let u : Fin 11 → K := fun k ↦ s ⟨k, by omega⟩
  refine ⟨bind₁ (fun k ↦ C (u k) * X k) g, ?_, ?_⟩
  · intro hz
    apply hg
    have hi := bind_scale_inverse (s := u) (t := fun k ↦ (u k)⁻¹)
      (fun k ↦ inv_mul_cancel₀ (hs _)) g
    rw [hz, map_zero] at hi
    exact hi.symm
  · intro z hz
    rw [eval_bind_scale] at hz
    obtain ⟨hr, ha⟩ := hgz _ hz
    rw [initialOfCoords_scale] at hr ha
    exact ⟨(eightSlopeRegularS_vertexScale16_iff hS hs _).mpr hr,
      (agreeS_vertexScale16_iff hS hs _).mpr ha⟩

/-- Sixteen independent nonzero vertex scales preserve and reflect generic
agreement over every field, for multiaffine face systems. -/
theorem genericAgreeS_vertexScale16_iff {S : Face8System K} (hS : S.MultiAffine)
    {s : Fin 16 → K} (hs : ∀ v, s v ≠ 0) :
    GenericAgreeS (vertexScale16 s S) ↔ GenericAgreeS S := by
  constructor
  · intro h
    have hi := genericAgreeS_vertexScale16 (vertexScale16_multiAffine hS s)
      (fun v ↦ inv_ne_zero (hs v)) h
    rwa [vertexScale16_inv hs] at hi
  · exact genericAgreeS_vertexScale16 hS hs

/-- Independent vertex scaling leaves the exact nonzero-torus Miwa cocycle
criterion unchanged. No algebraic closure is required. -/
theorem vertexScale16_miwa8_iff_cocycle [Infinite K]
    {aL bL cL aU bU cU : Fin 4 → K} {s : Fin 16 → K}
    (hs : ∀ v, s v ≠ 0)
    (hnzL : ∀ f, aL f ≠ 0 ∧ bL f ≠ 0 ∧ cL f ≠ 0)
    (hnzU : ∀ f, aU f ≠ 0 ∧ bU f ≠ 0 ∧ cU f ≠ 0) :
    GenericAgreeS (vertexScale16 s (miwa8FaceSystem aL bL cL aU bU cU)) ↔
      Miwa8Cocycle aL bL cL aU bU cU :=
  (genericAgreeS_vertexScale16_iff (miwa8FaceSystem_multiAffine _ _ _ _ _ _) hs).trans
    (miwa8FaceSystem_nonzero_iff_cocycle hnzL hnzU)

/-! ## Coordinate-chart foundation for general vertex gauges

The following data and principal-open transport lemma support the full Möbius
criterion in `SlopeIdentity`. They are independent of any particular face rule.
-/

/-- Four entries of a vertex Möbius transformation. Invertibility is an explicit
hypothesis on the determinant, rather than part of the data. -/
structure VertexMobius (K : Type*) where
  a : K
  b : K
  c : K
  d : K

namespace VertexMobius

/-- Determinant of the representing matrix. -/
def det (g : VertexMobius K) : K := g.a * g.d - g.b * g.c

/-- The affine chart of the Möbius map. -/
def apply (g : VertexMobius K) (y : K) : K := (g.a * y + g.b) / (g.c * y + g.d)

/-- The affine chart of its inverse, using the adjugate matrix. -/
def unapply (g : VertexMobius K) (x : K) : K := (g.d * x - g.b) / (g.a - g.c * x)

end VertexMobius

namespace VertexMobius

/-- Adjugate matrix, representing the inverse projectivity. -/
def adj (g : VertexMobius K) : VertexMobius K := ⟨g.d, -g.b, -g.c, g.a⟩

@[simp] theorem det_adj (g : VertexMobius K) : g.adj.det = g.det := by
  simp only [adj, det]
  ring

/-- Inverse-chart denominator at a finite forward image. -/
theorem pole_apply (g : VertexMobius K) (y : K) (hy : g.c * y + g.d ≠ 0) :
    g.a - g.c * g.apply y = g.det / (g.c * y + g.d) := by
  simp only [apply, det]
  field_simp
  ring

/-- Forward-chart denominator at a finite inverse image. -/
theorem denom_unapply (g : VertexMobius K) (x : K) (hx : g.a - g.c * x ≠ 0) :
    g.c * g.unapply x + g.d = g.det / (g.a - g.c * x) := by
  simp only [unapply, det]
  field_simp
  ring

/-- Inverse followed by forward on their common affine chart. -/
theorem apply_unapply (g : VertexMobius K) (hg : g.det ≠ 0) (x : K)
    (hx : g.a - g.c * x ≠ 0) : g.apply (g.unapply x) = x := by
  have hd := denom_unapply g x hx
  have hn : g.c * g.unapply x + g.d ≠ 0 := by rw [hd]; exact div_ne_zero hg hx
  rw [apply, div_eq_iff hn]
  have hlin : (g.a - g.c * x) * g.unapply x = g.d * x - g.b := by
    rw [unapply, mul_div_cancel₀ _ hx]
  linear_combination hlin

/-- Adjugate evaluation is the inverse affine chart. -/
@[simp] theorem apply_adj (g : VertexMobius K) (x : K) : g.adj.apply x = g.unapply x := by
  simp only [adj, apply, unapply]
  congr 1 <;> ring

/-- Forward followed by inverse on the finite chart. -/
theorem unapply_apply (g : VertexMobius K) (hg : g.det ≠ 0) (y : K)
    (hy : g.c * y + g.d ≠ 0) : g.unapply (g.apply y) = y := by
  have hx : g.a - g.c * g.apply y ≠ 0 := by
    rw [pole_apply g y hy]
    exact div_ne_zero hg hy
  rw [unapply, div_eq_iff hx]
  have hlin : g.apply y * (g.c * y + g.d) = g.a * y + g.b := by
    rw [apply, div_mul_cancel₀ _ hy]
  linear_combination hlin

end VertexMobius

noncomputable section PrincipalOpen

variable {ι : Type*} [Fintype ι]

/-- Polynomial cutting out the finite chart of a product of Möbius maps. -/
def mobiusChartPoly (g : ι → VertexMobius K) : MvPolynomial ι K :=
  ∏ k, (C (g k).c * X k + C (g k).d)

private theorem eval_chart (g : ι → VertexMobius K) (z : ι → K) :
    eval z (mobiusChartPoly g) ≠ 0 ↔ ∀ k, (g k).c * z k + (g k).d ≠ 0 := by
  simp only [mobiusChartPoly, map_prod, map_add, map_mul, eval_C, eval_X]
  exact Finset.prod_ne_zero_iff.trans (by simp only [Finset.mem_univ, true_implies])

private theorem chart_ne_zero (g : ι → VertexMobius K) (hg : ∀ k, (g k).det ≠ 0) :
    mobiusChartPoly g ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _ he
  have h0 := congrArg (MvPolynomial.eval (fun _ : ι ↦ (0 : K))) he
  have h1 := congrArg (MvPolynomial.eval (fun _ : ι ↦ (1 : K))) he
  simp only [map_add, map_mul, eval_C, eval_X, mul_zero, zero_add, map_zero] at h0
  simp only [map_mul, eval_C, eval_X, mul_one, map_zero, h0, add_zero] at h1
  exact hg k (by simp [VertexMobius.det, h0, h1])

omit [Fintype ι] in
/-- Polynomial evaluation under rational coordinate substitution has a cleared
numerator and a denominator nonzero throughout the coordinate chart. -/
private theorem clear_mobius (g : ι → VertexMobius K) (p : MvPolynomial ι K) :
    ∃ N D : MvPolynomial ι K, ∀ z : ι → K,
      (∀ k, (g k).c * z k + (g k).d ≠ 0) →
      eval z D ≠ 0 ∧ eval z N / eval z D = eval (fun k ↦ (g k).apply (z k)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 1, fun z _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨Np, Dp, hp⟩ := hp
    obtain ⟨Nq, Dq, hq⟩ := hq
    refine ⟨Np * Dq + Nq * Dp, Dp * Dq, fun z hz ↦ ?_⟩
    obtain ⟨hdp, hep⟩ := hp z hz
    obtain ⟨hdq, heq⟩ := hq z hz
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero hdp hdq, by rw [← hep, ← heq]; field_simp⟩
  | mul_X p k hp =>
    obtain ⟨N, D, hp⟩ := hp
    refine ⟨N * (C (g k).a * X k + C (g k).b),
      D * (C (g k).c * X k + C (g k).d), fun z hz ↦ ?_⟩
    obtain ⟨hd, he⟩ := hp z hz
    simp only [map_mul, map_add, eval_C, eval_X]
    exact ⟨mul_ne_zero hd (hz k), by rw [← he, VertexMobius.apply]; field_simp⟩

/-- Products of invertible Möbius maps pull back nonempty principal opens to
nonempty principal opens within their affine chart. -/
theorem exists_mobius_pullback [Infinite K] (g : ι → VertexMobius K)
    (hg : ∀ k, (g k).det ≠ 0) {p : MvPolynomial ι K} (hp : p ≠ 0) :
    ∃ q : MvPolynomial ι K, q ≠ 0 ∧ ∀ z, eval z q ≠ 0 →
      (∀ k, (g k).c * z k + (g k).d ≠ 0) ∧
      eval (fun k ↦ (g k).apply (z k)) p ≠ 0 := by
  obtain ⟨N, D, he⟩ := clear_mobius g p
  have hN : N ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr
      (mul_ne_zero hp (chart_ne_zero (fun k ↦ (g k).adj) (fun k ↦ by simpa using hg k)))
    rw [map_mul, mul_ne_zero_iff] at hx
    have hpx : ∀ k, (g k).a - (g k).c * x k ≠ 0 := by
      have hc := (eval_chart _ _).mp hx.2
      intro k
      simpa [VertexMobius.adj, sub_eq_add_neg, add_comm] using hc k
    let y : ι → K := fun k ↦ (g k).unapply (x k)
    have hy : ∀ k, (g k).c * y k + (g k).d ≠ 0 := by
      intro k
      rw [VertexMobius.denom_unapply _ _ (hpx k)]
      exact div_ne_zero (hg k) (hpx k)
    have hi : (fun k ↦ (g k).apply (y k)) = x :=
      funext fun k ↦ VertexMobius.apply_unapply _ (hg k) _ (hpx k)
    intro hzero
    have hc := (he y hy).2
    rw [hzero, map_zero, zero_div, hi] at hc
    exact hx.1 hc.symm
  have hD : D ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr (chart_ne_zero g hg)
    have hd := (he y ((eval_chart g y).mp hy)).1
    intro hz
    exact hd (by rw [hz, map_zero])
  refine ⟨N * D * mobiusChartPoly g, mul_ne_zero (mul_ne_zero hN hD) (chart_ne_zero g hg), ?_⟩
  intro z hz
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hz
  have hc := (eval_chart g z).mp hz.2
  refine ⟨hc, ?_⟩
  rw [← (he z hc).2]
  exact div_ne_zero hz.1.1 hz.1.2

end PrincipalOpen

end Field
end IntegrableSystems.CubeType.O2Face
