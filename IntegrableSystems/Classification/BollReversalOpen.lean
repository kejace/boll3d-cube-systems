module

public import IntegrableSystems.Classification.BollReversal

/-!
# S3.N2-CAC (ii), even half: the reversal-good set is open

Blueprint chapter `Classification_BollReversalOpen`.

* `RatAt y f`: `f : K⁴ → K` agrees with a quotient `N / D` of polynomials wherever `D ≠ 0`, with
  `D(y) ≠ 0`. Closure: `ratAt_poly`, `RatAt.add/neg/sub/mul/inv/div`, `RatAt.eval_comp`;
  openness of nonvanishing: `RatAt.exists_open_ne_zero`.
* `exists_common_ne_zero` (`Infinite K`): finitely many locally rational functions, each nonzero
  at some point where it is locally rational, are simultaneously nonzero at a point off any
  given hypersurface `F = 0`.
* `ratAt_slotSlope`, `ratAt_slotSolve`, `ratAt_q4Slope`, `ratAt_q4Solve`.
* `exists_principalOpen_revGood`: `RevGood q` is open (any field, any `q`).
* `revGood_dense_of_exists`, `single_quadReverse_consistent_of_exists_revGood` (`Infinite K`):
  one reversal-good point gives the density hypothesis of
  `single_quadReverse_consistent_of_dense`, hence the reversed system is consistent.

Scope: openness and density from one point. Which `q` have a reversal-good point is the subject
of `BollCornerDet`; nothing here classifies a quad. Not an N2, O2 or CAC result; BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — locally rational functions -/

/-- `f` is locally rational at `y`: some quotient `N / D` with `D(y) ≠ 0` equals `f` wherever
`D ≠ 0`. Project-local (openness of the reversal-good set). -/
def RatAt (y : Fin 4 → K) (f : (Fin 4 → K) → K) : Prop :=
  ∃ N D : MvPolynomial (Fin 4) K, eval y D ≠ 0 ∧ ∀ z, eval z D ≠ 0 → f z = eval z N / eval z D

/-- Polynomial functions are locally rational everywhere. Project-local. -/
theorem ratAt_poly (y : Fin 4 → K) (P : MvPolynomial (Fin 4) K) :
    RatAt y (fun z ↦ eval z P) :=
  ⟨P, 1, by simp, fun z _ ↦ by simp⟩

/-- Constants are locally rational. Project-local. -/
theorem ratAt_const (y : Fin 4 → K) (a : K) : RatAt y (fun _ ↦ a) := by
  simpa using ratAt_poly y (C a)

/-- Coordinates are locally rational. Project-local. -/
theorem ratAt_coord (y : Fin 4 → K) (i : Fin 4) : RatAt y (fun z ↦ z i) := by
  simpa using ratAt_poly y (X i)

namespace RatAt

variable {y : Fin 4 → K} {f g : (Fin 4 → K) → K}

/-- Transport along pointwise equality. Project-local. -/
theorem congr (hf : RatAt y f) (h : ∀ z, f z = g z) : RatAt y g := by
  obtain ⟨N, D, hD, e⟩ := hf
  exact ⟨N, D, hD, fun z hz ↦ (h z).symm.trans (e z hz)⟩

/-- Sums of locally rational functions. Project-local. -/
theorem add (hf : RatAt y f) (hg : RatAt y g) : RatAt y (fun z ↦ f z + g z) := by
  obtain ⟨N₁, D₁, h₁, e₁⟩ := hf
  obtain ⟨N₂, D₂, h₂, e₂⟩ := hg
  refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, by simp [h₁, h₂], fun z hz ↦ ?_⟩
  simp only [map_mul, map_add] at hz ⊢
  have hz₁ : eval z D₁ ≠ 0 := left_ne_zero_of_mul hz
  have hz₂ : eval z D₂ ≠ 0 := right_ne_zero_of_mul hz
  rw [e₁ z hz₁, e₂ z hz₂, div_add_div _ _ hz₁ hz₂]
  ring

/-- Negation of a locally rational function. Project-local. -/
theorem neg (hf : RatAt y f) : RatAt y (fun z ↦ -f z) := by
  obtain ⟨N, D, hD, e⟩ := hf
  refine ⟨-N, D, hD, fun z hz ↦ ?_⟩
  show -f z = _
  rw [e z hz, map_neg, neg_div]

/-- Differences of locally rational functions. Project-local. -/
theorem sub (hf : RatAt y f) (hg : RatAt y g) : RatAt y (fun z ↦ f z - g z) :=
  (hf.add hg.neg).congr fun _ ↦ (sub_eq_add_neg _ _).symm

/-- Products of locally rational functions. Project-local. -/
theorem mul (hf : RatAt y f) (hg : RatAt y g) : RatAt y (fun z ↦ f z * g z) := by
  obtain ⟨N₁, D₁, h₁, e₁⟩ := hf
  obtain ⟨N₂, D₂, h₂, e₂⟩ := hg
  refine ⟨N₁ * N₂, D₁ * D₂, by simp [h₁, h₂], fun z hz ↦ ?_⟩
  simp only [map_mul] at hz ⊢
  rw [e₁ z (left_ne_zero_of_mul hz), e₂ z (right_ne_zero_of_mul hz), div_mul_div_comm]

private theorem num_ne_zero {N D : MvPolynomial (Fin 4) K} (hD : eval y D ≠ 0)
    (e : ∀ z, eval z D ≠ 0 → f z = eval z N / eval z D) (h : f y ≠ 0) : eval y N ≠ 0 := by
  intro hN
  apply h
  rw [e y hD, hN, zero_div]

/-- The inverse of a locally rational function that is nonzero at `y`, via the pair
`(D², N·D)`. Project-local. -/
theorem inv (hf : RatAt y f) (h : f y ≠ 0) : RatAt y (fun z ↦ (f z)⁻¹) := by
  obtain ⟨N, D, hD, e⟩ := hf
  have hN := num_ne_zero hD e h
  refine ⟨D ^ 2, N * D, by simp [hN, hD], fun z hz ↦ ?_⟩
  simp only [map_mul, map_pow] at hz ⊢
  have hzN : eval z N ≠ 0 := left_ne_zero_of_mul hz
  have hzD : eval z D ≠ 0 := right_ne_zero_of_mul hz
  rw [e z hzD]
  field_simp

/-- Quotients of locally rational functions with denominator nonzero at `y`. Project-local. -/
theorem div (hf : RatAt y f) (hg : RatAt y g) (h : g y ≠ 0) : RatAt y (fun z ↦ f z / g z) :=
  (hf.mul (hg.inv h)).congr fun _ ↦ (div_eq_mul_inv _ _).symm

/-- A polynomial in locally rational functions is locally rational. Project-local. -/
theorem eval_comp (P : MvPolynomial (Fin 4) K) {g : Fin 4 → (Fin 4 → K) → K}
    (hg : ∀ i, RatAt y (g i)) : RatAt y (fun z ↦ eval (fun i ↦ g i z) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using ratAt_const y a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (hg i)

/-- A locally rational function nonzero at `y` is nonzero on a principal open neighbourhood
of `y`. Project-local. -/
theorem exists_open_ne_zero (hf : RatAt y f) (h : f y ≠ 0) :
    ∃ H : MvPolynomial (Fin 4) K, eval y H ≠ 0 ∧ ∀ z, eval z H ≠ 0 → f z ≠ 0 := by
  obtain ⟨N, D, hD, e⟩ := hf
  have hN := num_ne_zero hD e h
  refine ⟨N * D, by simp [hN, hD], fun z hz ↦ ?_⟩
  rw [map_mul] at hz
  rw [e z (right_ne_zero_of_mul hz)]
  exact div_ne_zero (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)

end RatAt

/-- Over an infinite field, finitely many locally rational functions, each nonzero at some point
where it is locally rational, are simultaneously nonzero at a point where a given nonzero
polynomial `F` is nonzero. Project-local. -/
theorem exists_common_ne_zero [Infinite K] {ι : Type*} [Fintype ι]
    (f : ι → (Fin 4 → K) → K) (h : ∀ k, ∃ y, RatAt y (f k) ∧ f k y ≠ 0)
    {F : MvPolynomial (Fin 4) K} (hF : F ≠ 0) :
    ∃ z, eval z F ≠ 0 ∧ ∀ k, f k z ≠ 0 := by
  choose y hy using h
  choose H hHy hH using fun k ↦ (hy k).1.exists_open_ne_zero (hy k).2
  have hH0 : ∀ k, H k ≠ 0 := fun k e ↦ hHy k (by rw [e, map_zero])
  have hG : F * ∏ k, H k ≠ 0 :=
    mul_ne_zero hF (Finset.prod_ne_zero_iff.2 fun k _ ↦ hH0 k)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.2 hG
  rw [map_mul, map_prod] at hz
  have hprod := right_ne_zero_of_mul hz
  refine ⟨z, left_ne_zero_of_mul hz, fun k ↦ hH k z ?_⟩
  exact Finset.prod_ne_zero_iff.1 hprod k (Finset.mem_univ k)

/-! ## Slopes and solves -/

section Slots

variable {y : Fin 4 → K}

omit [Field K] in
private theorem update_comp (g : Fin 4 → (Fin 4 → K) → K) (i : Fin 4) (c : K)
    (z : Fin 4 → K) :
    Function.update (fun j ↦ g j z) i c = fun j ↦ Function.update g i (fun _ ↦ c) j z := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private theorem ratAt_update {g : Fin 4 → (Fin 4 → K) → K} (hg : ∀ j, RatAt y (g j))
    (i : Fin 4) (c : K) : ∀ j, RatAt y (Function.update g i (fun _ ↦ c) j) := fun j ↦ by
  by_cases hj : j = i
  · subst hj; simpa using ratAt_const y c
  · simpa [Function.update_of_ne hj] using hg j

/-- Slot slopes at locally rational arguments are locally rational. Project-local. -/
theorem ratAt_slotSlope (q : MvPolynomial (Fin 4) K) (i : Fin 4) {g : Fin 4 → (Fin 4 → K) → K}
    (hg : ∀ j, RatAt y (g j)) : RatAt y (fun z ↦ slotSlope q i (fun j ↦ g j z)) := by
  refine ((RatAt.eval_comp q (ratAt_update hg i 1)).sub
    (RatAt.eval_comp q (ratAt_update hg i 0))).congr fun z ↦ ?_
  rw [slotSlope, update_comp, update_comp]

/-- Slot solves at locally rational arguments with slope nonzero at `y` are locally rational.
Project-local. -/
theorem ratAt_slotSolve (q : MvPolynomial (Fin 4) K) (i : Fin 4) {g : Fin 4 → (Fin 4 → K) → K}
    (hg : ∀ j, RatAt y (g j)) (h : slotSlope q i (fun j ↦ g j y) ≠ 0) :
    RatAt y (fun z ↦ slotSolve q i (fun j ↦ g j z)) := by
  refine ((RatAt.eval_comp q (ratAt_update hg i 0)).neg.div (ratAt_slotSlope q i hg) h).congr
    fun z ↦ ?_
  rw [slotSolve, update_comp]

omit [Field K] in
private theorem vec_comp (a b c d : (Fin 4 → K) → K) (z : Fin 4 → K) :
    (fun j ↦ (![a, b, c, d] : Fin 4 → (Fin 4 → K) → K) j z) = ![a z, b z, c z, d z] := by
  funext j
  fin_cases j <;> rfl

/-- Locally rational components give locally rational vector entries. Project-local. -/
theorem ratAt_vec {a b c d : (Fin 4 → K) → K} (ha : RatAt y a) (hb : RatAt y b)
    (hc : RatAt y c) (hd : RatAt y d) :
    ∀ j, RatAt y ((![a, b, c, d] : Fin 4 → (Fin 4 → K) → K) j) := by
  intro j
  fin_cases j
  exacts [ha, hb, hc, hd]

/-- Slot slopes at a vector of locally rational entries. Project-local. -/
theorem ratAt_slotSlope_vec (q : MvPolynomial (Fin 4) K) (i : Fin 4)
    {a b c d : (Fin 4 → K) → K} (ha : RatAt y a) (hb : RatAt y b) (hc : RatAt y c)
    (hd : RatAt y d) : RatAt y (fun z ↦ slotSlope q i ![a z, b z, c z, d z]) :=
  (ratAt_slotSlope q i (ratAt_vec ha hb hc hd)).congr fun z ↦ by rw [vec_comp]

/-- Slot solves at a vector of locally rational entries. Project-local. -/
theorem ratAt_slotSolve_vec (q : MvPolynomial (Fin 4) K) (i : Fin 4)
    {a b c d : (Fin 4 → K) → K} (ha : RatAt y a) (hb : RatAt y b) (hc : RatAt y c)
    (hd : RatAt y d) (h : slotSlope q i ![a y, b y, c y, d y] ≠ 0) :
    RatAt y (fun z ↦ slotSolve q i ![a z, b z, c z, d z]) :=
  (ratAt_slotSolve q i (ratAt_vec ha hb hc hd) (by rwa [vec_comp])).congr fun z ↦ by
    rw [vec_comp]

/-- Last-slot slopes at locally rational arguments are locally rational. Project-local. -/
theorem ratAt_q4Slope (q : MvPolynomial (Fin 4) K) {a b c : (Fin 4 → K) → K}
    (ha : RatAt y a) (hb : RatAt y b) (hc : RatAt y c) :
    RatAt y (fun z ↦ q4Slope q (a z) (b z) (c z)) := by
  refine ((RatAt.eval_comp q (ratAt_vec ha hb hc (ratAt_const y 1))).sub
    (RatAt.eval_comp q (ratAt_vec ha hb hc (ratAt_const y 0)))).congr fun z ↦ ?_
  rw [q4Slope, vec_comp, vec_comp]

/-- Last-slot solves at locally rational arguments with slope nonzero at `y` are locally
rational. Project-local. -/
theorem ratAt_q4Solve (q : MvPolynomial (Fin 4) K) {a b c : (Fin 4 → K) → K}
    (ha : RatAt y a) (hb : RatAt y b) (hc : RatAt y c) (h : q4Slope q (a y) (b y) (c y) ≠ 0) :
    RatAt y (fun z ↦ q4Solve q (a z) (b z) (c z)) := by
  refine ((RatAt.eval_comp q (ratAt_vec ha hb hc (ratAt_const y 0))).neg.div
    (ratAt_q4Slope q ha hb hc) h).congr fun z ↦ ?_
  rw [q4Solve, vec_comp]

end Slots

/-! ## The reversal-good set -/

private theorem open_and {y : Fin 4 → K} {P Q : (Fin 4 → K) → Prop}
    (hP : ∃ H : MvPolynomial (Fin 4) K, eval y H ≠ 0 ∧ ∀ z, eval z H ≠ 0 → P z)
    (hQ : ∃ H : MvPolynomial (Fin 4) K, eval y H ≠ 0 ∧ ∀ z, eval z H ≠ 0 → Q z) :
    ∃ H : MvPolynomial (Fin 4) K, eval y H ≠ 0 ∧ ∀ z, eval z H ≠ 0 → P z ∧ Q z := by
  obtain ⟨H₁, h₁, e₁⟩ := hP
  obtain ⟨H₂, h₂, e₂⟩ := hQ
  refine ⟨H₁ * H₂, by simp [h₁, h₂], fun z hz ↦ ?_⟩
  rw [map_mul] at hz
  exact ⟨e₁ z (left_ne_zero_of_mul hz), e₂ z (right_ne_zero_of_mul hz)⟩

/-- **The reversal-good set is open.** Around every reversal-good point there is a principal
open set `{H ≠ 0}` of reversal-good points. Any field, any `q`. Project-local (Boll Lemma 3.6,
even half). -/
theorem exists_principalOpen_revGood {q : MvPolynomial (Fin 4) K} {y : Fin 4 → K}
    (hy : RevGood q y) :
    ∃ H : MvPolynomial (Fin 4) K, eval y H ≠ 0 ∧ ∀ z, eval z H ≠ 0 → RevGood q z := by
  obtain ⟨⟨r1, r2, r3, r4, r5, r6⟩, g1, g2, g3, g4, g5, g6⟩ := hy
  set qR := quadReverse q
  set S := BollSystem.single qR
  have c0 := ratAt_coord y 0
  have c1 := ratAt_coord y 1
  have c2 := ratAt_coord y 2
  have c3 := ratAt_coord y 3
  have k0 := ratAt_const y (0 : K)
  have x12 : RatAt y S.x₁₂ := ratAt_q4Solve qR c0 c1 c2 r1
  have x23 : RatAt y S.x₂₃ := ratAt_q4Solve qR c0 c2 c3 r2
  have x13 : RatAt y S.x₁₃ := ratAt_q4Solve qR c0 c1 c3 r3
  have tA : RatAt y S.topA := ratAt_q4Solve qR c3 x13 x23 r4
  have hX₁ : RatAt y (revX₁ q) := x23.congr (single_quadReverse_x₂₃ q)
  have hX₂ : RatAt y (revX₂ q) := x13.congr (single_quadReverse_x₁₃ q)
  have hX : RatAt y (revX q) := tA.congr (single_quadReverse_topA q)
  have hX₃ : RatAt y (revX₃ q) := ratAt_slotSolve_vec q 2 hX hX₁ k0 c2 g1
  refine open_and ?_ (open_and ?_ (open_and ?_ (open_and ?_ (open_and ?_ (open_and ?_ ?_)))))
  · refine open_and ((ratAt_q4Slope qR c0 c1 c2).exists_open_ne_zero r1)
      (open_and ((ratAt_q4Slope qR c0 c2 c3).exists_open_ne_zero r2)
      (open_and ((ratAt_q4Slope qR c0 c1 c3).exists_open_ne_zero r3)
      (open_and ((ratAt_q4Slope qR c3 x13 x23).exists_open_ne_zero r4)
      (open_and ((ratAt_q4Slope qR c1 x12 x13).exists_open_ne_zero r5)
        ((ratAt_q4Slope qR c2 x12 x23).exists_open_ne_zero r6)))))
  · exact (ratAt_slotSlope_vec q 2 hX hX₁ k0 c2).exists_open_ne_zero g1
  · exact (ratAt_q4Slope q hX hX₁ hX₂).exists_open_ne_zero g2
  · exact (ratAt_q4Slope q hX hX₁ hX₃).exists_open_ne_zero g3
  · exact (ratAt_q4Slope q hX hX₂ hX₃).exists_open_ne_zero g4
  · exact (ratAt_q4Slope q hX₁ c3 c2).exists_open_ne_zero g5
  · exact (ratAt_slotSlope_vec q 2 hX₂ c3 k0 c0).exists_open_ne_zero g6

/-- **One good point gives density.** Over an infinite field, if `RevGood q y₀` for some `y₀`,
then every nonempty principal open set `{F ≠ 0}` contains a reversal-good point. Project-local. -/
theorem revGood_dense_of_exists [Infinite K] {q : MvPolynomial (Fin 4) K}
    (h : ∃ y, RevGood q y) :
    ∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ y, eval y F ≠ 0 ∧ RevGood q y := by
  intro F hF
  obtain ⟨y₀, hy₀⟩ := h
  obtain ⟨H, hH, hgood⟩ := exists_principalOpen_revGood hy₀
  have hH0 : H ≠ 0 := fun e ↦ hH (by rw [e, map_zero])
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.2 (mul_ne_zero hF hH0)
  rw [map_mul] at hy
  exact ⟨y, left_ne_zero_of_mul hy, hgood y (right_ne_zero_of_mul hy)⟩

/-- **Reversal from one good point.** Over an infinite field, if `q` is multi-affine, `single q`
is consistent and some point is reversal-good, then `single (quadReverse q)` is consistent.
Which `q` admit a good point is not decided here. Project-local (Boll Lemma 3.6, even half). -/
theorem single_quadReverse_consistent_of_exists_revGood [Infinite K]
    {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hc : (BollSystem.single q).Consistent) (h : ∃ y, RevGood q y) :
    (BollSystem.single (quadReverse q)).Consistent :=
  single_quadReverse_consistent_of_dense hq hc (revGood_dense_of_exists h)

end

end IntegrableSystems.CubeType
