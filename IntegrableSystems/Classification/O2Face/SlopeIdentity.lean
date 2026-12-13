module

public import IntegrableSystems.Classification.O2Face.VertexScale16

/-!
# Exact vertex-wise Möbius slope identities

The action is defined by Boolean homogenization, so it is defined at poles as a
polynomial, rather than by division followed by multiplication by zero.
On a finite input chart its last coefficient is exactly
`(∏ k < 7, (c k * y k + d k)) * A(x) * (a 7 - c 7 * out(x))`.
The nonzero-slope assumption on the original rule is explicit. The final theorem
is the sharp G10/F1 criterion for eight-face generic agreement over infinite
fields, expressed by the nonvanishing of the cleared target-pole polynomial.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial IntegrableSystems.CubeType

variable {K : Type*} [Field K]

/-- Polynomial pullback by eight independent Möbius transformations. -/
def vertexGauge (g : Fin 8 → VertexMobius K) (Q : (Fin 8 → K) → K)
    (y : Fin 8 → K) : K :=
  homog Q (fun j ↦ (g j).a * y j + (g j).b)
    (fun j ↦ (g j).c * y j + (g j).d)

private theorem affine_update (a b f : Fin 8 → K) (i : Fin 8) (y : K) :
    (fun j ↦ a j * update f i y j + b j) =
      update (fun j ↦ a j * f j + b j) i (a i * y + b i) := by
  ext j
  by_cases hj : j = i
  · subst j; simp
  · simp [update_of_ne hj]

/-- Boolean homogenization is linear in every homogeneous vertex pair. -/
theorem homog_update_pair (Q : (Fin 8 → K) → K) (n d : Fin 8 → K)
    (i : Fin 8) (a b : K) :
    homog Q (update n i a) (update d i b) =
      a * homog Q (update n i 1) (update d i 1) +
        (b - a) * homog Q (update n i 0) (update d i 1) := by
  simp only [homog, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub (x y : K) :
      (fun j ↦ update d i x j - update n i y j) = update (d - n) i (x - y) := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    · simp [update_of_ne hj]
  have key (x y : K) :
      (∏ j ∈ S, update n i y j) * ∏ j ∈ Sᶜ, (update d i x j - update n i y j) =
        (if i ∈ S then y else x - y) *
          ((∏ j ∈ S \ {i}, n j) * ∏ j ∈ Sᶜ \ {i}, (d - n) j) := by
    rw [show (∏ j ∈ Sᶜ, (update d i x j - update n i y j)) =
        ∏ j ∈ Sᶜ, update (d - n) i (x - y) j from by rw [← hsub]]
    by_cases hi : i ∈ S
    · have hi' : i ∉ Sᶜ := by simpa using hi
      rw [Finset.prod_update_of_mem hi, Finset.prod_update_of_notMem hi',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem hi']
      simp only [hi, ↓reduceIte]
      ring
    · have hi' : i ∈ Sᶜ := by simpa using hi
      rw [Finset.prod_update_of_notMem hi, Finset.prod_update_of_mem hi',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem hi]
      simp only [hi, ↓reduceIte]
      ring
  rw [key, key, key]
  split_ifs <;> ring

/-- Möbius pullback is multiaffine, including on the pole divisors. -/
theorem vertexGauge_multiAffine (g : Fin 8 → VertexMobius K) (Q : (Fin 8 → K) → K) :
    MultiAffine (vertexGauge g Q) := by
  intro f i y
  simp only [vertexGauge, affine_update]
  rw [homog_update_pair Q _ _ i ((g i).a * y + (g i).b),
    homog_update_pair Q _ _ i ((g i).a * 0 + (g i).b),
    homog_update_pair Q _ _ i ((g i).a * 1 + (g i).b)]
  ring

/-- Evaluation at a finite chart, leaving the output coordinate homogeneous. -/
theorem vertexGauge_eval_last {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (g : Fin 8 → VertexMobius K) (x y : Fin 8 → K)
    (hden : ∀ k : Fin 7, (g k.castSucc).c * y k.castSucc + (g k.castSucc).d ≠ 0)
    (hxy : ∀ k : Fin 7, x k.castSucc = (g k.castSucc).apply (y k.castSucc))
    (t : K) :
    vertexGauge g Q (update y 7 t) =
      (∏ k : Fin 7, ((g k.castSucc).c * y k.castSucc + (g k.castSucc).d)) *
        (((g 7).a * t + (g 7).b) * slope Q x +
          ((g 7).c * t + (g 7).d) * Q (update x 7 0)) := by
  let w : Fin 8 → K := update (fun j ↦ (g j).c * y j + (g j).d) 7 1
  have hn : (fun j ↦ (g j).a * update y 7 t j + (g j).b) =
      fun j ↦ w j * update x 7 ((g 7).a * t + (g 7).b) j := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [w, Fin.last]
    · have hk : k.castSucc ≠ (7 : Fin 8) := (Fin.castSucc_lt_last k).ne
      simp only [w, update_of_ne hk, hxy, VertexMobius.apply]
      rw [mul_div_cancel₀ _ (hden k)]
  have hd : (fun j ↦ (g j).c * update y 7 t j + (g j).d) =
      fun j ↦ w j * update (1 : Fin 8 → K) 7 ((g 7).c * t + (g 7).d) j := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [w, Fin.last]
    · have hk : k.castSucc ≠ (7 : Fin 8) := (Fin.castSucc_lt_last k).ne
      simp [w, update_of_ne hk]
  have hw : ∏ j, w j = ∏ k : Fin 7,
      ((g k.castSucc).c * y k.castSucc + (g k.castSucc).d) := by
    rw [Fin.prod_univ_castSucc]
    simp only [w, show (Fin.last 7 : Fin 8) = 7 from rfl, update_self, mul_one]
    exact Finset.prod_congr rfl fun k _ ↦
      update_of_ne (Fin.castSucc_lt_last k).ne _ _
  rw [vertexGauge, hn, hd, homog_mul, hw, homog_update_seven,
    show update (1 : Fin 8 → K) 7 1 = 1 by ext j; simp]
  rw [homog_one hQ, homog_one hQ, slope]
  ring

/-- Exact coefficient identity `slope(g·Q) = P * (a₇ A + c₇ B)`. -/
theorem slope_vertexGauge {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (g : Fin 8 → VertexMobius K) (x y : Fin 8 → K)
    (hden : ∀ k : Fin 7, (g k.castSucc).c * y k.castSucc + (g k.castSucc).d ≠ 0)
    (hxy : ∀ k : Fin 7, x k.castSucc = (g k.castSucc).apply (y k.castSucc)) :
    slope (vertexGauge g Q) y =
      (∏ k : Fin 7, ((g k.castSucc).c * y k.castSucc + (g k.castSucc).d)) *
        ((g 7).a * slope Q x + (g 7).c * Q (update x 7 0)) := by
  rw [slope, vertexGauge_eval_last hQ g x y hden hxy,
    vertexGauge_eval_last hQ g x y hden hxy]
  ring

/-- Lemma S(4): the exact solved-output form of the vertex-gauge slope. -/
theorem slope_vertexGauge_solve {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (g : Fin 8 → VertexMobius K) (x y : Fin 8 → K)
    (hden : ∀ k : Fin 7, (g k.castSucc).c * y k.castSucc + (g k.castSucc).d ≠ 0)
    (hxy : ∀ k : Fin 7, x k.castSucc = (g k.castSucc).apply (y k.castSucc))
    (hA : slope Q x ≠ 0) :
    slope (vertexGauge g Q) y =
      (∏ k : Fin 7, ((g k.castSucc).c * y k.castSucc + (g k.castSucc).d)) *
        slope Q x * ((g 7).a - (g 7).c * solve Q x) := by
  rw [slope_vertexGauge hQ g x y hden hxy, solve]
  field_simp
  ring

/-- The sharp local obstruction: a transformed slope vanishes precisely when
its old solved output hits the inverse-chart pole. -/
theorem slope_vertexGauge_ne_zero_iff {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (g : Fin 8 → VertexMobius K) (x y : Fin 8 → K)
    (hden : ∀ k : Fin 7, (g k.castSucc).c * y k.castSucc + (g k.castSucc).d ≠ 0)
    (hxy : ∀ k : Fin 7, x k.castSucc = (g k.castSucc).apply (y k.castSucc))
    (hA : slope Q x ≠ 0) :
    slope (vertexGauge g Q) y ≠ 0 ↔ (g 7).a - (g 7).c * solve Q x ≠ 0 := by
  rw [slope_vertexGauge_solve hQ g x y hden hxy hA]
  have hp : (∏ k : Fin 7, ((g k.castSucc).c * y k.castSucc + (g k.castSucc).d)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ ↦ hden k)
  exact mul_ne_zero_iff_left (mul_ne_zero hp hA)

/-- Exact solver conjugacy on a finite face chart. -/
theorem solve_vertexGauge {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (g : Fin 8 → VertexMobius K) (x y : Fin 8 → K)
    (hden : ∀ k : Fin 7, (g k.castSucc).c * y k.castSucc + (g k.castSucc).d ≠ 0)
    (hxy : ∀ k : Fin 7, x k.castSucc = (g k.castSucc).apply (y k.castSucc))
    (hA : slope Q x ≠ 0) (_hp : (g 7).a - (g 7).c * solve Q x ≠ 0) :
    solve (vertexGauge g Q) y = (g 7).unapply (solve Q x) := by
  have hP : (∏ k : Fin 7, ((g k.castSucc).c * y k.castSucc + (g k.castSucc).d)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ ↦ hden k)
  have hB : Q (update x 7 0) = -solve Q x * slope Q x := by
    simp [solve, hA]
  change -vertexGauge g Q (update y 7 0) / slope (vertexGauge g Q) y = _
  rw [vertexGauge_eval_last hQ g x y hden hxy,
    slope_vertexGauge_solve hQ g x y hden hxy hA]
  rw [hB]
  simp only [VertexMobius.unapply, mul_zero, zero_add]
  field_simp
  ring

/-! The sixteen-vertex action and its forward-evolution chart. -/

/-- Apply the same global vertex transformation in both incident face rules. -/
def vertexGauge16 (g : Fin 16 → VertexMobius K) (S : Face8System K) : Face8System K where
  lower ℓ := vertexGauge (fun j ↦ g (lowerVertex ℓ j)) (S.lower ℓ)
  upper i := vertexGauge (fun j ↦ g (upperVertex i j)) (S.upper i)

theorem vertexGauge16_multiAffine (g : Fin 16 → VertexMobius K) (S : Face8System K) :
    (vertexGauge16 g S).MultiAffine :=
  ⟨fun _ ↦ vertexGauge_multiAffine _ _, fun _ ↦ vertexGauge_multiAffine _ _⟩

private def initialVertex (k : Fin 11) : Fin 16 := ⟨k, by omega⟩

private def lowerInput (ℓ : Fin 4) (k : Fin 7) : Fin 11 :=
  ⟨lowerVertex ℓ k.castSucc, by
    have : ∀ (ℓ : Fin 4) (k : Fin 7), (lowerVertex ℓ k.castSucc).val < 11 := by decide
    exact this ℓ k⟩

private theorem lower_coord (z : Fin 11 → K) (ℓ : Fin 4) (k : Fin 7) :
    (initialOfCoords z).lowerFace ℓ k.castSucc = z (lowerInput ℓ k) := by
  fin_cases ℓ <;> fin_cases k <;>
    rfl

private def inverseCoords (g : Fin 16 → VertexMobius K) (z : Fin 11 → K) : Fin 11 → K :=
  fun k ↦ (g (initialVertex k)).unapply (z k)

/-- No target value of the regular forward evolution is sent to infinity. The
four upper targets are retained separately, so this predicate also makes sense
before agreement has been proved. -/
def FacePoleAvoid (g : Fin 16 → VertexMobius K) (S : Face8System K) (v : Initial K) : Prop :=
  (∀ ℓ, (g (lowerVertex ℓ 7)).a -
    (g (lowerVertex ℓ 7)).c * v.lowerSolveS S ℓ ≠ 0) ∧
  ∀ i, (g 15).a - (g 15).c * v.topS S i ≠ 0

private theorem lower_chart (g : Fin 16 → VertexMobius K)
    (hg : ∀ j, (g j).det ≠ 0) (z : Fin 11 → K)
    (hp : ∀ k, (g (initialVertex k)).a - (g (initialVertex k)).c * z k ≠ 0)
    (ℓ : Fin 4) :
    (∀ k : Fin 7, (g (lowerVertex ℓ k.castSucc)).c *
      (initialOfCoords (inverseCoords g z)).lowerFace ℓ k.castSucc +
        (g (lowerVertex ℓ k.castSucc)).d ≠ 0) ∧
    (∀ k : Fin 7, (initialOfCoords z).lowerFace ℓ k.castSucc =
      (g (lowerVertex ℓ k.castSucc)).apply
        ((initialOfCoords (inverseCoords g z)).lowerFace ℓ k.castSucc)) := by
  have hid (k : Fin 7) : initialVertex (lowerInput ℓ k) = lowerVertex ℓ k.castSucc := rfl
  constructor
  · intro k
    rw [lower_coord]
    change (g (lowerVertex ℓ k.castSucc)).c *
      (g (initialVertex (lowerInput ℓ k))).unapply (z (lowerInput ℓ k)) + _ ≠ 0
    rw [hid]
    have hp' : (g (lowerVertex ℓ k.castSucc)).a -
        (g (lowerVertex ℓ k.castSucc)).c * z (lowerInput ℓ k) ≠ 0 := by
      simpa only [hid] using hp (lowerInput ℓ k)
    rw [VertexMobius.denom_unapply _ _ hp']
    exact div_ne_zero (hg _) hp'
  · intro k
    rw [lower_coord, lower_coord]
    change z (lowerInput ℓ k) = (g (lowerVertex ℓ k.castSucc)).apply
      ((g (initialVertex (lowerInput ℓ k))).unapply (z (lowerInput ℓ k)))
    rw [hid]
    exact (VertexMobius.apply_unapply _ (hg _) _ (hp _)).symm

private theorem lower_gauge_regular {S : Face8System K} (hS : S.MultiAffine)
    (g : Fin 16 → VertexMobius K) (hg : ∀ j, (g j).det ≠ 0) (z : Fin 11 → K)
    (hp : ∀ k, (g (initialVertex k)).a - (g (initialVertex k)).c * z k ≠ 0)
    (hr : (initialOfCoords z).EightSlopeRegularS S) (ℓ : Fin 4) :
    slope ((vertexGauge16 g S).lower ℓ)
        ((initialOfCoords (inverseCoords g z)).lowerFace ℓ) ≠ 0 ↔
      (g (lowerVertex ℓ 7)).a -
        (g (lowerVertex ℓ 7)).c * (initialOfCoords z).lowerSolveS S ℓ ≠ 0 :=
  slope_vertexGauge_ne_zero_iff (hS.1 ℓ) _ _ _
    (lower_chart g hg z hp ℓ).1 (lower_chart g hg z hp ℓ).2 (hr.1 ℓ)

private theorem lower_gauge_solve {S : Face8System K} (hS : S.MultiAffine)
    (g : Fin 16 → VertexMobius K) (hg : ∀ j, (g j).det ≠ 0) (z : Fin 11 → K)
    (hp : ∀ k, (g (initialVertex k)).a - (g (initialVertex k)).c * z k ≠ 0)
    (hr : (initialOfCoords z).EightSlopeRegularS S)
    (hL : ∀ ℓ, (g (lowerVertex ℓ 7)).a -
      (g (lowerVertex ℓ 7)).c * (initialOfCoords z).lowerSolveS S ℓ ≠ 0) (ℓ : Fin 4) :
    (initialOfCoords (inverseCoords g z)).lowerSolveS (vertexGauge16 g S) ℓ =
      (g (lowerVertex ℓ 7)).unapply ((initialOfCoords z).lowerSolveS S ℓ) :=
  solve_vertexGauge (hS.1 ℓ) _ _ _ (lower_chart g hg z hp ℓ).1
    (lower_chart g hg z hp ℓ).2 (hr.1 ℓ) (hL ℓ)

private theorem upper_chart {S : Face8System K} (hS : S.MultiAffine)
    (g : Fin 16 → VertexMobius K) (hg : ∀ j, (g j).det ≠ 0) (z : Fin 11 → K)
    (hp : ∀ k, (g (initialVertex k)).a - (g (initialVertex k)).c * z k ≠ 0)
    (hr : (initialOfCoords z).EightSlopeRegularS S)
    (hL : ∀ ℓ, (g (lowerVertex ℓ 7)).a -
      (g (lowerVertex ℓ 7)).c * (initialOfCoords z).lowerSolveS S ℓ ≠ 0) (i : Fin 4) :
    (∀ k : Fin 7, (g (upperVertex i k.castSucc)).c *
      (initialOfCoords (inverseCoords g z)).upperFaceS (vertexGauge16 g S) i k.castSucc +
        (g (upperVertex i k.castSucc)).d ≠ 0) ∧
    (∀ k : Fin 7, (initialOfCoords z).upperFaceS S i k.castSucc =
      (g (upperVertex i k.castSucc)).apply
        ((initialOfCoords (inverseCoords g z)).upperFaceS (vertexGauge16 g S) i k.castSucc)) := by
  have hval (k : Fin 7) :
      (initialOfCoords (inverseCoords g z)).upperFaceS (vertexGauge16 g S) i k.castSucc =
        (g (upperVertex i k.castSucc)).unapply ((initialOfCoords z).upperFaceS S i k.castSucc) := by
    fin_cases i <;> fin_cases k <;>
      first
      | rfl
      | exact lower_gauge_solve hS g hg z hp hr hL 0
      | exact lower_gauge_solve hS g hg z hp hr hL 1
      | exact lower_gauge_solve hS g hg z hp hr hL 2
      | exact lower_gauge_solve hS g hg z hp hr hL 3
  have hpol (k : Fin 7) : (g (upperVertex i k.castSucc)).a -
      (g (upperVertex i k.castSucc)).c * (initialOfCoords z).upperFaceS S i k.castSucc ≠ 0 := by
    fin_cases i <;> fin_cases k <;>
      first
      | exact hp 1
      | exact hp 2
      | exact hp 3
      | exact hp 4
      | exact hp 5
      | exact hp 6
      | exact hp 7
      | exact hp 8
      | exact hp 9
      | exact hp 10
      | exact hL 0
      | exact hL 1
      | exact hL 2
      | exact hL 3
  constructor
  · intro k
    rw [hval, VertexMobius.denom_unapply _ _ (hpol k)]
    exact div_ne_zero (hg _) (hpol k)
  · intro k
    rw [hval, VertexMobius.apply_unapply _ (hg _) _ (hpol k)]

/-- Sharp pointwise eight-face criterion on the inverse chart. -/
theorem eightSlopeRegularS_vertexGauge16_iff {S : Face8System K} (hS : S.MultiAffine)
    (g : Fin 16 → VertexMobius K) (hg : ∀ j, (g j).det ≠ 0) (z : Fin 11 → K)
    (hp : ∀ k : Fin 11, (g ⟨k, by omega⟩).a - (g ⟨k, by omega⟩).c * z k ≠ 0)
    (hr : (initialOfCoords z).EightSlopeRegularS S) :
    (initialOfCoords (fun k : Fin 11 ↦ (g ⟨k, by omega⟩).unapply (z k))).EightSlopeRegularS
      (vertexGauge16 g S) ↔ FacePoleAvoid g S (initialOfCoords z) := by
  change (initialOfCoords (inverseCoords g z)).EightSlopeRegularS _ ↔ _
  constructor
  · intro hreg
    have hL := fun ℓ ↦ (lower_gauge_regular hS g hg z hp hr ℓ).mp (hreg.1 ℓ)
    refine ⟨hL, fun i ↦ ?_⟩
    have hc := upper_chart hS g hg z hp hr hL i
    have ht : upperVertex i 7 = 15 := by fin_cases i <;> rfl
    have hi := (slope_vertexGauge_ne_zero_iff (hS.2 i) _ _ _ hc.1 hc.2 (hr.2 i)).mp (hreg.2 i)
    simpa only [ht, Initial.topS] using hi
  · rintro ⟨hL, hU⟩
    refine ⟨fun ℓ ↦ (lower_gauge_regular hS g hg z hp hr ℓ).mpr (hL ℓ), fun i ↦ ?_⟩
    have hc := upper_chart hS g hg z hp hr hL i
    have ht : upperVertex i 7 = 15 := by fin_cases i <;> rfl
    apply (slope_vertexGauge_ne_zero_iff (hS.2 i) _ _ _ hc.1 hc.2 (hr.2 i)).mpr
    simpa only [ht, Initial.topS] using hU i

/-- Agreement transports by the inverse map at the common top vertex. -/
theorem agreeS_vertexGauge16 {S : Face8System K} (hS : S.MultiAffine)
    (g : Fin 16 → VertexMobius K) (hg : ∀ j, (g j).det ≠ 0) (z : Fin 11 → K)
    (hp : ∀ k : Fin 11, (g ⟨k, by omega⟩).a - (g ⟨k, by omega⟩).c * z k ≠ 0)
    (hr : (initialOfCoords z).EightSlopeRegularS S)
    (hF : FacePoleAvoid g S (initialOfCoords z)) (ha : (initialOfCoords z).AgreeS S) :
    (initialOfCoords (fun k : Fin 11 ↦ (g ⟨k, by omega⟩).unapply (z k))).AgreeS
      (vertexGauge16 g S) := by
  have ht (i : Fin 4) : (initialOfCoords (inverseCoords g z)).topS (vertexGauge16 g S) i =
      (g 15).unapply ((initialOfCoords z).topS S i) := by
    have hc := upper_chart hS g hg z hp hr hF.1 i
    have hi := solve_vertexGauge (hS.2 i) (fun j ↦ g (upperVertex i j))
      ((initialOfCoords z).upperFaceS S i)
      ((initialOfCoords (inverseCoords g z)).upperFaceS (vertexGauge16 g S) i)
      hc.1 hc.2 (hr.2 i)
    have htop : upperVertex i 7 = 15 := by fin_cases i <;> rfl
    simpa only [htop, Initial.topS, vertexGauge16] using hi (by simpa only [htop, Initial.topS] using hF.2 i)
  change (initialOfCoords (inverseCoords g z)).AgreeS _
  simp only [Initial.AgreeS, ht]
  exact ⟨congrArg _ ha.1, congrArg _ ha.2.1, congrArg _ ha.2.2⟩

noncomputable section GenericCriterion

/-- The cleared eight target-pole factors. Its nonvanishing means that none of
the eight generic solved outputs is identically the corresponding image of
infinity. Upper coefficients already include the lower-slope denominators. -/
def facePolePoly (g : Fin 16 → VertexMobius K) (S : Face8System K) : MvPolynomial (Fin 11) K :=
  (∏ ℓ, (C (g (lowerVertex ℓ 7)).a * lowerAS S ℓ +
    C (g (lowerVertex ℓ 7)).c * lowerBS S ℓ)) *
  ∏ i, (C (g 15).a * upperAS S i + C (g 15).c * upperBS S i)

private theorem pole_coeff_iff (a c B A : K) (hA : A ≠ 0) :
    a * A + c * B ≠ 0 ↔ a - c * (-B / A) ≠ 0 := by
  have he : a * A + c * B = A * (a - c * (-B / A)) := by
    field_simp
    ring
  rw [he]
  exact mul_ne_zero_iff_left hA

/-- At a regular datum, the cleared target-pole polynomial detects precisely
the eight forbidden output values. -/
theorem eval_facePolePoly_ne_zero_iff {S : Face8System K} (hS : S.MultiAffine)
    (g : Fin 16 → VertexMobius K) (z : Fin 11 → K)
    (hr : (initialOfCoords z).EightSlopeRegularS S) :
    eval z (facePolePoly g S) ≠ 0 ↔ FacePoleAvoid g S (initialOfCoords z) := by
  have hl (ℓ : Fin 4) :
      eval z (C (g (lowerVertex ℓ 7)).a * lowerAS S ℓ +
        C (g (lowerVertex ℓ 7)).c * lowerBS S ℓ) ≠ 0 ↔
      (g (lowerVertex ℓ 7)).a -
        (g (lowerVertex ℓ 7)).c * (initialOfCoords z).lowerSolveS S ℓ ≠ 0 := by
    rw [map_add, map_mul, map_mul, eval_C, eval_C, eval_lowerAS hS, eval_lowerBS hS]
    exact pole_coeff_iff _ _ _ _ (hr.1 ℓ)
  have hu (i : Fin 4) :
      eval z (C (g 15).a * upperAS S i + C (g 15).c * upperBS S i) ≠ 0 ↔
      (g 15).a - (g 15).c * (initialOfCoords z).topS S i ≠ 0 := by
    have hA : eval z (upperAS S i) ≠ 0 := by
      rw [eval_upperAS hS z i (fun k ↦ hr.1 _)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun k _ ↦ hr.1 _)) (hr.2 i)
    rw [Initial.topS, solve_upperFaceS_eq hS z i (fun k ↦ hr.1 _)]
    simp only [map_add, map_mul, eval_C]
    exact pole_coeff_iff _ _ _ _ hA
  simp only [facePolePoly, map_mul, map_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, FacePoleAvoid]
  exact Iff.and (forall_congr' hl) (forall_congr' hu)

/-- **Sharp vertex-gauge invariance criterion (G10/F1).** For a generically
agreeing multiaffine system over an infinite field, an arbitrary invertible
sixteen-vertex Möbius gauge preserves generic agreement exactly when none of
the face-target outputs is identically a forbidden pole. `facePolePoly ≠ 0`
is the denominator-cleared formulation of that condition. -/
theorem genericAgreeS_vertexGauge_iff [Infinite K] {S : Face8System K}
    (hS : S.MultiAffine) (g : Fin 16 → VertexMobius K)
    (hg : ∀ j, (g j).det ≠ 0) (hGA : GenericAgreeS S) :
    GenericAgreeS (vertexGauge16 g S) ↔ facePolePoly g S ≠ 0 := by
  obtain ⟨p, hp, hgood⟩ := hGA
  let gi : Fin 11 → VertexMobius K := fun k ↦ g (initialVertex k)
  constructor
  · rintro ⟨p', hp', hgood'⟩
    obtain ⟨q, hq, hpull⟩ := exists_mobius_pullback (fun k ↦ (gi k).adj)
      (fun k ↦ by simpa using hg (initialVertex k)) hp'
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hp hq)
    rw [map_mul, mul_ne_zero_iff] at hz
    have hr := (hgood z hz.1).1
    obtain ⟨hc, hy⟩ := hpull z hz.2
    have hpol : ∀ k : Fin 11, (g (initialVertex k)).a -
        (g (initialVertex k)).c * z k ≠ 0 := by
      intro k
      simpa [gi, VertexMobius.adj, sub_eq_add_neg, add_comm] using hc k
    have hreg := (hgood' _ hy).1
    simp only [VertexMobius.apply_adj] at hreg
    have hF := (eightSlopeRegularS_vertexGauge16_iff hS g hg z hpol hr).mp hreg
    have hne := (eval_facePolePoly_ne_zero_iff hS g z hr).mpr hF
    intro he
    exact hne (by rw [he, map_zero])
  · intro hP
    obtain ⟨q, hq, hpull⟩ := exists_mobius_pullback gi (fun k ↦ hg _)
      (mul_ne_zero hp hP)
    refine ⟨q, hq, fun y hy ↦ ?_⟩
    obtain ⟨hc, hx⟩ := hpull y hy
    rw [map_mul, mul_ne_zero_iff] at hx
    let z : Fin 11 → K := fun k ↦ (gi k).apply (y k)
    obtain ⟨hr, ha⟩ := hgood z hx.1
    have hF := (eval_facePolePoly_ne_zero_iff hS g z hr).mp hx.2
    have hpol : ∀ k : Fin 11, (g (initialVertex k)).a -
        (g (initialVertex k)).c * z k ≠ 0 := by
      intro k
      rw [VertexMobius.pole_apply _ _ (hc k)]
      exact div_ne_zero (hg _) (hc k)
    have hi : (fun k : Fin 11 ↦ (g ⟨k, by omega⟩).unapply (z k)) = y :=
      funext fun k ↦ VertexMobius.unapply_apply _ (hg _) _ (hc k)
    have hreg := (eightSlopeRegularS_vertexGauge16_iff hS g hg z hpol hr).mpr hF
    have hagree := agreeS_vertexGauge16 hS g hg z hpol hr hF ha
    rw [hi] at hreg hagree
    exact ⟨hreg, hagree⟩

end GenericCriterion

end IntegrableSystems.CubeType.O2Face
