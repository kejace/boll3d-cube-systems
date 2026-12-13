module

public import IntegrableSystems.Classification.CubeTypePlusPlusPlusPatterns
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Transport of generic agreement along Möbius maps and value twists

Throughout `K` is a field and `GaugeRelG a b c d (homog Q) (homog Q')` relates two
eight-argument functions by the Möbius map `M y = (a y + b) / (c y + d)`, whose inverse is
`ρ = mobRatio d (-b) (-c) a`, `ρ x = (d x - b) / (a - c x)`.

* `initialOfCoords_surjective`; `genericAgree_gauge_iff_regular`: given `GenericAgree Q`,
  generic agreement of `Q'` is equivalent to the existence of one eight-slope regular datum
  of `Q'` (cross vanishing transports by `crossPoly_gauge_vanish`).
* One face under a Möbius map: `gauge_face_slope`, `gauge_face_const`, `gauge_face_solve`.
* `Initial.poleValues` (the nineteen values: eleven initial, four lower solves, four tops),
  `MobiusPoleWitness`, `eightSlopeRegular_map_gauge` and the **conditional transport**
  `genericAgree_gauge` (needs a regular datum of `Q` avoiding the pole `a - c x = 0`).
* Corollaries: `genericAgree_gauge_affine` (`c = 0`, unconditional),
  `genericAgree_residual_translC_iff`, `genericAgree_residual_invC` (nonzero witness).
* Value twists `twist χ Q = Q (χ · f)`, `checkerboard = (1,-1,-1,-1,1,1,1,-1)`:
  `checkerboard_twist_counterexample` (over `ℚ`, `Q = twoPower 1 (-1) 1 1 0 1` has generic
  agreement while its checkerboard twist does not) and `genericAgree_parityTwist_iff`
  (for `Q (-f) = ε Q f`, `ε ≠ 0`, the twist preserves and reflects generic agreement).

Scope: Möbius transport always carries its pole-avoiding witness hypothesis; unrestricted
Möbius transport is false (`Q f = f₇` under inversion has no regular datum). The twist
exclusion concerns the checkerboard character on an unrestricted multi-affine `Q`; other
characters are not treated. This is not an O2 classification and not a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

/-! ## Project-local Mathlib supplement — Möbius transport of generic agreement -/

section Transport

variable {K : Type*} [Field K]

/-- **Every initial datum has coordinates**: `initialOfCoords` is surjective. Project-local:
moves regular data to points of `K¹¹`. -/
theorem initialOfCoords_surjective {L : Type*} :
    Surjective (initialOfCoords : (Fin 11 → L) → Initial L) := fun v ↦
  ⟨![v.x, v.x₁, v.x₂, v.x₃, v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄], rfl⟩

/-- **Transport reduces to one regular datum**: over an infinite field, for multi-affine
`Q, Q'` with `c ≠ 0 ∨ d ≠ 0` and `GaugeRelG a b c d (homog Q) (homog Q')`, if `Q` has generic
agreement then `Q'` has generic agreement iff some datum is eight-slope regular for `Q'`. -/
theorem genericAgree_gauge_iff_regular [Infinite K] {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hcd : c ≠ 0 ∨ d ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) (h : GenericAgree Q) :
    GenericAgree Q' ↔ ∃ v : Initial K, v.EightSlopeRegular Q' := by
  constructor
  · rintro ⟨g, hg0, hgz⟩
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg0
    exact ⟨_, (hgz z hz).1⟩
  · rintro ⟨v, hv⟩
    obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
    have hC : ∀ j : Fin 4, (∀ z, eval z (crossPoly Q 0 j) = 0) → crossPoly Q' 0 j = 0 :=
      fun j hj ↦ MvPolynomial.funext fun y ↦ by
        rw [crossPoly_gauge_vanish hcd hg 0 j hj y, map_zero]
    refine (genericAgree_iff hQ').mpr ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      exact (eval_regPoly_ne_zero_iff hQ' z).mpr hv (by rw [h0, map_zero])
    · exact hC 1 fun y ↦ (cross_eval_eq_zero_of_genericAgree hQ h y).1
    · exact hC 2 fun y ↦ (cross_eval_eq_zero_of_genericAgree hQ h y).2.1
    · exact hC 3 fun y ↦ (cross_eval_eq_zero_of_genericAgree hQ h y).2.2

/-- One face under the gauge, for an arbitrary last value `t`. -/
private theorem gauge_face_eval {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q')
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {f f' : Fin 8 → K}
    (hw : ∀ k : Fin 7, c * f' k.castSucc + d ≠ 0)
    (hf : ∀ k : Fin 7, f k.castSucc = (a * f' k.castSucc + b) / (c * f' k.castSucc + d))
    (t : K) :
    Q' (update f' 7 t) = (∏ k : Fin 7, (c * f' k.castSucc + d)) *
      ((a * t + b) * Q (update f 7 1) + (c * t + d - (a * t + b)) * Q (update f 7 0)) := by
  set w : Fin 8 → K := update (fun k ↦ c * f' k + d) 7 1 with hwdef
  have hn : (fun i ↦ a * update f' 7 t i + b * (1 : Fin 8 → K) i) =
      fun i ↦ w i * update f 7 (a * t + b) i := by
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [hwdef, Fin.last]
    · have hk : k.castSucc ≠ (7 : Fin 8) := (Fin.castSucc_lt_last k).ne
      simp only [hwdef, update_of_ne hk, Pi.one_apply, mul_one, hf k]
      rw [mul_div_cancel₀ _ (hw k)]
  have hd : (fun i ↦ c * update f' 7 t i + d * (1 : Fin 8 → K) i) =
      fun i ↦ w i * update (1 : Fin 8 → K) 7 (c * t + d) i := by
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [hwdef, Fin.last]
    · have hk : k.castSucc ≠ (7 : Fin 8) := (Fin.castSucc_lt_last k).ne
      simp [hwdef, update_of_ne hk]
  have hW : ∏ i, w i = ∏ k : Fin 7, (c * f' k.castSucc + d) := by
    rw [Fin.prod_univ_castSucc]
    simp only [hwdef]
    rw [show (Fin.last 7 : Fin 8) = 7 from rfl, update_self, mul_one]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [update_of_ne (show k.castSucc ≠ (7 : Fin 8) from (Fin.castSucc_lt_last k).ne)]
  rw [← homog_one hQ', hg, hn, hd, homog_mul, hW, homog_update_seven,
    show update (1 : Fin 8 → K) 7 1 = 1 by ext i; by_cases hi : i = 7 <;> simp [hi],
    homog_one hQ, homog_one hQ]

/-- **Slope of one face under a Möbius map**: with `c f'_k + d ≠ 0` and
`f_k = (a f'_k + b) / (c f'_k + d)` for `k < 7`, `slope Q' f' = P (a A + c B)`, where
`P = ∏_{k<7} (c f'_k + d)`, `A = slope Q f`, `B = Q (f[7 ↦ 0])`. Project-local. -/
theorem gauge_face_slope {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q')
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {f f' : Fin 8 → K}
    (hw : ∀ k : Fin 7, c * f' k.castSucc + d ≠ 0)
    (hf : ∀ k : Fin 7, f k.castSucc = (a * f' k.castSucc + b) / (c * f' k.castSucc + d)) :
    slope Q' f' = (∏ k : Fin 7, (c * f' k.castSucc + d)) *
      (a * slope Q f + c * Q (update f 7 0)) := by
  rw [slope, gauge_face_eval hQ hQ' hg hw hf, gauge_face_eval hQ hQ' hg hw hf, slope]
  ring

/-- **Constant term of one face under a Möbius map**: in the setting of
`gauge_face_slope`, `Q' (f'[7 ↦ 0]) = P (b A + d B)`. Project-local. -/
theorem gauge_face_const {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q')
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {f f' : Fin 8 → K}
    (hw : ∀ k : Fin 7, c * f' k.castSucc + d ≠ 0)
    (hf : ∀ k : Fin 7, f k.castSucc = (a * f' k.castSucc + b) / (c * f' k.castSucc + d)) :
    Q' (update f' 7 0) = (∏ k : Fin 7, (c * f' k.castSucc + d)) *
      (b * slope Q f + d * Q (update f 7 0)) := by
  rw [gauge_face_eval hQ hQ' hg hw hf, slope]
  ring

/-- **Solve conjugacy on one face**: with `Δ = a d - b c ≠ 0`, `f'_k = ρ f_k` for `k < 7`,
`ρ = mobRatio d (-b) (-c) a`, poles avoided (`a - c f_k ≠ 0`, `a - c s ≠ 0` for
`s = solve Q f`) and `slope Q f ≠ 0`: `slope Q' f' ≠ 0` and `solve Q' f' = ρ s`.
Project-local. -/
theorem gauge_face_solve {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hΔ : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {f f' : Fin 8 → K}
    (hp : ∀ k : Fin 7, a - c * f k.castSucc ≠ 0)
    (hf' : ∀ k : Fin 7, f' k.castSucc = mobRatio d (-b) (-c) a (f k.castSucc))
    (hA : slope Q f ≠ 0) (hs : a - c * solve Q f ≠ 0) :
    slope Q' f' ≠ 0 ∧ solve Q' f' = mobRatio d (-b) (-c) a (solve Q f) := by
  have hden : ∀ k : Fin 7, c * f' k.castSucc + d = (a * d - b * c) / (a - c * f k.castSucc) :=
    fun k ↦ by
      have := hp k
      rw [hf' k, mobRatio, eq_div_iff this,
        show -c * f k.castSucc + a = a - c * f k.castSucc by ring]
      field_simp
      ring
  have hw : ∀ k : Fin 7, c * f' k.castSucc + d ≠ 0 := fun k ↦ by
    rw [hden k]; exact div_ne_zero hΔ (hp k)
  have hf : ∀ k : Fin 7, f k.castSucc = (a * f' k.castSucc + b) / (c * f' k.castSucc + d) :=
    fun k ↦ by
      have := hp k
      rw [eq_div_iff (hw k), hden k, hf' k, mobRatio,
        show -c * f k.castSucc + a = a - c * f k.castSucc by ring, mul_div_assoc',
        mul_div_assoc', div_add' _ _ _ this, div_left_inj' this]
      ring
  have hP : (∏ k : Fin 7, (c * f' k.castSucc + d)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hw k
  have hB : Q (update f 7 0) = -(slope Q f * solve Q f) := by
    rw [solve, mul_div_cancel₀ _ hA, neg_neg]
  have hsl := gauge_face_slope hQ hQ' hg hw hf
  have hco := gauge_face_const hQ hQ' hg hw hf
  rw [hB] at hsl hco
  have hsl' : slope Q' f' = (∏ k : Fin 7, (c * f' k.castSucc + d)) *
      (slope Q f * (a - c * solve Q f)) := by rw [hsl]; ring
  refine ⟨by rw [hsl']; exact mul_ne_zero hP (mul_ne_zero hA hs), ?_⟩
  rw [solve, hco, hsl', mobRatio, show -c * solve Q f + a = a - c * solve Q f by ring]
  field_simp
  ring

/-- The nineteen values of the consistency test: the eleven initial values, the four lower
solved values and the four tops. -/
def Initial.poleValues (Q : (Fin 8 → K) → K) (v : Initial K) : List K :=
  [v.x, v.x₁, v.x₂, v.x₃, v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄,
    v.x₁₂₃ Q, v.x₁₂₄ Q, v.x₁₃₄ Q, v.x₂₃₄ Q, v.top₁ Q, v.top₂ Q, v.top₃ Q, v.top₄ Q]

/-- **Pole-avoiding witness** for the Möbius map with inverse `(d x - b) / (a - c x)`: `v` is
eight-slope regular for `Q` and `a - c x ≠ 0` at each of its nineteen values. Project-local:
the nonemptiness hypothesis of conditional Möbius transport. -/
def MobiusPoleWitness (Q : (Fin 8 → K) → K) (a c : K) (v : Initial K) : Prop :=
  v.EightSlopeRegular Q ∧ ∀ x ∈ v.poleValues Q, a - c * x ≠ 0

/-- `gauge_face_solve` on a face `face p q r s t m n`. -/
private theorem gauge_solve_face {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hΔ : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {p q r s t m n : K}
    (hp : a - c * p ≠ 0) (hq : a - c * q ≠ 0) (hr : a - c * r ≠ 0) (hs : a - c * s ≠ 0)
    (ht : a - c * t ≠ 0) (hm : a - c * m ≠ 0) (hn : a - c * n ≠ 0)
    (hA : slope Q (face p q r s t m n) ≠ 0) (hS : a - c * solve Q (face p q r s t m n) ≠ 0) :
    slope Q' (face (mobRatio d (-b) (-c) a p) (mobRatio d (-b) (-c) a q)
        (mobRatio d (-b) (-c) a r) (mobRatio d (-b) (-c) a s) (mobRatio d (-b) (-c) a t)
        (mobRatio d (-b) (-c) a m) (mobRatio d (-b) (-c) a n)) ≠ 0 ∧
      solve Q' (face (mobRatio d (-b) (-c) a p) (mobRatio d (-b) (-c) a q)
        (mobRatio d (-b) (-c) a r) (mobRatio d (-b) (-c) a s) (mobRatio d (-b) (-c) a t)
        (mobRatio d (-b) (-c) a m) (mobRatio d (-b) (-c) a n)) =
        mobRatio d (-b) (-c) a (solve Q (face p q r s t m n)) :=
  gauge_face_solve hQ hQ' hΔ hg (fun k ↦ by fin_cases k <;> simpa [face])
    (fun k ↦ by fin_cases k <;> rfl) hA hS

/-- **Regularity transported along the inverse map**: with `Δ ≠ 0`, the gauge relation and a
pole-avoiding witness `v` of `Q`, the datum `v.map ρ`, `ρ = mobRatio d (-b) (-c) a`, is
eight-slope regular for `Q'`. Project-local. -/
theorem eightSlopeRegular_map_gauge {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hΔ : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {v : Initial K}
    (hv : MobiusPoleWitness Q a c v) :
    (v.map (mobRatio d (-b) (-c) a)).EightSlopeRegular Q' := by
  obtain ⟨⟨l1, l2, l3, l4, u1, u2, u3, u4⟩, hpole⟩ := hv
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hpole
  obtain ⟨p0, p1, p2, p3, p4, p12, p13, p14, p23, p24, p34, p123, p124, p134, p234,
    t1, t2, t3, t4⟩ := hpole
  obtain ⟨s123, e123⟩ := gauge_solve_face hQ hQ' hΔ hg p0 p1 p2 p3 p12 p13 p23 l1 p123
  obtain ⟨s124, e124⟩ := gauge_solve_face hQ hQ' hΔ hg p0 p1 p2 p4 p12 p14 p24 l2 p124
  obtain ⟨s134, e134⟩ := gauge_solve_face hQ hQ' hΔ hg p0 p1 p3 p4 p13 p14 p34 l3 p134
  obtain ⟨s234, e234⟩ := gauge_solve_face hQ hQ' hΔ hg p0 p2 p3 p4 p23 p24 p34 l4 p234
  have f123 : (v.map (mobRatio d (-b) (-c) a)).x₁₂₃ Q' =
      mobRatio d (-b) (-c) a (v.x₁₂₃ Q) := e123
  have f124 : (v.map (mobRatio d (-b) (-c) a)).x₁₂₄ Q' =
      mobRatio d (-b) (-c) a (v.x₁₂₄ Q) := e124
  have f134 : (v.map (mobRatio d (-b) (-c) a)).x₁₃₄ Q' =
      mobRatio d (-b) (-c) a (v.x₁₃₄ Q) := e134
  have f234 : (v.map (mobRatio d (-b) (-c) a)).x₂₃₄ Q' =
      mobRatio d (-b) (-c) a (v.x₂₃₄ Q) := e234
  refine ⟨s123, s124, s134, s234, ?_, ?_, ?_, ?_⟩
  · rw [Initial.faceUpper₁, f123, f124, f134]
    exact (gauge_solve_face hQ hQ' hΔ hg p1 p12 p13 p14 p123 p124 p134 u1 t1).1
  · rw [Initial.faceUpper₂, f123, f124, f234]
    exact (gauge_solve_face hQ hQ' hΔ hg p2 p12 p23 p24 p123 p124 p234 u2 t2).1
  · rw [Initial.faceUpper₃, f123, f134, f234]
    exact (gauge_solve_face hQ hQ' hΔ hg p3 p13 p23 p34 p123 p134 p234 u3 t3).1
  · rw [Initial.faceUpper₄, f124, f134, f234]
    exact (gauge_solve_face hQ hQ' hΔ hg p4 p14 p24 p34 p124 p134 p234 u4 t4).1

/-- **Conditional Möbius transport of generic agreement**: over an infinite field, for
multi-affine `Q, Q'` with `Δ = a d - b c ≠ 0` and `GaugeRelG a b c d (homog Q) (homog Q')`,
`GenericAgree Q` and one pole-avoiding witness give `GenericAgree Q'`. The witness cannot be
dropped (unrestricted Möbius transport is false). Project-local. -/
theorem genericAgree_gauge [Infinite K] {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hΔ : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) (h : GenericAgree Q)
    (hv : ∃ v, MobiusPoleWitness Q a c v) : GenericAgree Q' := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    exact hΔ (by rw [hc.1, hc.2]; ring)
  obtain ⟨v, hv⟩ := hv
  exact (genericAgree_gauge_iff_regular hQ hQ' hcd hg h).mpr
    ⟨_, eightSlopeRegular_map_gauge hQ hQ' hΔ hg hv⟩

/-- **Affine maps transport generic agreement**: over an infinite field, with `a ≠ 0`,
`d ≠ 0` and `GaugeRelG a b 0 d (homog Q) (homog Q')`, `GenericAgree Q → GenericAgree Q'`
(every pole condition reads `a ≠ 0`). Project-local. -/
theorem genericAgree_gauge_affine [Infinite K] {a b d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (ha : a ≠ 0) (hd : d ≠ 0)
    (hg : GaugeRelG a b 0 d (homog (A := K) Q) (homog (A := K) Q')) (h : GenericAgree Q) :
    GenericAgree Q' := by
  refine genericAgree_gauge hQ hQ' (by rw [mul_zero, sub_zero]; exact mul_ne_zero ha hd) hg h ?_
  obtain ⟨g, hg0, hgz⟩ := h
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg0
  exact ⟨_, (hgz z hz).1, fun x _ ↦ by rw [zero_mul, sub_zero]; exact ha⟩

/-- The homogenization of a residual is its coefficient form (values in `K`). -/
private theorem homog_residual_eq (c : Multiaffine.Coefficients (Fin 8) K) :
    homog (A := K) (Multiaffine.residual c) = homogC c := by
  funext n e
  rw [homog_residual]
  rfl

/-- **Coefficient translation preserves and reflects generic agreement** (infinite field):
`GenericAgree (residual (translC r c)) ↔ GenericAgree (residual c)`. Project-local. -/
theorem genericAgree_residual_translC_iff [Infinite K] (r : K)
    (c : Multiaffine.Coefficients (Fin 8) K) :
    GenericAgree (Multiaffine.residual (translC r c)) ↔ GenericAgree (Multiaffine.residual c) := by
  have key : ∀ (s : K) (c : Multiaffine.Coefficients (Fin 8) K), GenericAgree (Multiaffine.residual c) →
      GenericAgree (Multiaffine.residual (translC s c)) := fun s c h ↦ by
    refine genericAgree_gauge_affine (b := s) (residual_multiAffine c) (residual_multiAffine _)
      one_ne_zero one_ne_zero ?_ h
    rw [homog_residual_eq, homog_residual_eq]
    exact gaugeRelG_translC s c
  refine ⟨fun h ↦ ?_, key r c⟩
  have := key (-r) _ h
  rwa [translC_translC, neg_add_cancel, translC_zero] at this

/-- **Coefficient inversion with a nonzero witness** (infinite field): if
`GenericAgree (residual c)` and some datum, eight-slope regular for `residual c`, has all
nineteen values nonzero, then `GenericAgree (residual (invC c))`. Project-local. -/
theorem genericAgree_residual_invC [Infinite K] {c : Multiaffine.Coefficients (Fin 8) K}
    (h : GenericAgree (Multiaffine.residual c))
    (hv : ∃ v : Initial K, v.EightSlopeRegular (Multiaffine.residual c) ∧
      ∀ x ∈ v.poleValues (Multiaffine.residual c), x ≠ 0) :
    GenericAgree (Multiaffine.residual (invC c)) := by
  refine genericAgree_gauge (a := 0) (b := 1) (c := 1) (d := 0) (residual_multiAffine c)
    (residual_multiAffine _) (by norm_num) ?_ h ?_
  · rw [homog_residual_eq, homog_residual_eq]
    exact gaugeRelG_invC c
  · obtain ⟨v, hr, hx⟩ := hv
    exact ⟨v, hr, fun x hm ↦ by rw [zero_sub, one_mul, neg_ne_zero]; exact hx x hm⟩

end Transport

/-! ## Project-local Mathlib supplement — value twists -/

section Twist

variable {K : Type*} [Field K]

/-- The value twist `(twist χ Q) f = Q (χ₀ f₀, …, χ₇ f₇)`. Project-local. -/
def twist (χ : Fin 8 → K) (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K := Q fun j ↦ χ j * f j

/-- The checkerboard (parity) character of the local vertex weights:
`-1` at the odd-weight positions `1, 2, 3, 7`. Project-local. -/
def checkerboard : Fin 8 → K := ![1, -1, -1, -1, 1, 1, 1, -1]

/-- **Twists preserve multi-affinity**. Project-local. -/
theorem multiAffine_twist (χ : Fin 8 → K) {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) :
    MultiAffine (twist χ Q) := by
  intro f i y
  have hu : ∀ y, (fun j ↦ χ j * update f i y j) = update (fun j ↦ χ j * f j) i (χ i * y) := by
    intro y
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [update_of_ne hj]
  simp only [twist, hu, mul_zero, mul_one]
  rw [hQ _ i (χ i * y), hQ _ i (χ i)]
  ring

/-- The datum of the checkerboard counterexample: all values `0` except `x₁ = 1/3`. -/
private def cbDatum : Initial ℚ := ⟨0, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private abbrev cbQ : (Fin 8 → ℚ) → ℚ := twist checkerboard (twoPower 1 (-1) 1 1 0 1)

private theorem cbQ_face (p q r s t m n y : ℚ) :
    cbQ (update (face p q r s t m n) 7 y) =
      (1 + p) * (1 - q) * (1 - r) * (1 - s) * (1 + t) * (1 + m) * (1 + n) * (1 - y) - 1 := by
  simp [twist, twoPower, checkerboard, Fin.prod_univ_eight, face, update]
  ring

private theorem cb_lower :
    cbDatum.x₁₂₃ cbQ = -1 / 2 ∧ cbDatum.x₁₂₄ cbQ = -1 / 2 ∧ cbDatum.x₁₃₄ cbQ = -1 / 2 ∧
      cbDatum.x₂₃₄ cbQ = 0 := by
  simp only [Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve, slope, cbQ_face,
    cbDatum]
  norm_num

private theorem cb_regular_tops :
    cbDatum.EightSlopeRegular cbQ ∧ cbDatum.top₁ cbQ = -5 ∧ cbDatum.top₂ cbQ = -3 := by
  obtain ⟨h1, h2, h3, h4⟩ := cb_lower
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.top₁, Initial.top₂,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, h1, h2, h3,
    h4]
  simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    Initial.faceLower₂₃₄, solve, slope, cbQ_face, cbDatum]
  norm_num

/-- **A checkerboard twist destroys generic agreement**: over `ℚ`,
`Q = twoPower 1 (-1) 1 1 0 1` (i.e. `∏ (1 + f_j) - 1`) has generic agreement, while its
checkerboard twist does not (the datum with `x₁ = 1/3`, all other values `0`, is eight-slope
regular with tops `-5 ≠ -3`). Scope: excludes the unrestricted checkerboard twist only.
Project-local. -/
theorem checkerboard_twist_counterexample :
    GenericAgree (twoPower (1 : ℚ) (-1) 1 1 0 1) ∧
      ¬ GenericAgree (twist checkerboard (twoPower (1 : ℚ) (-1) 1 1 0 1)) := by
  refine ⟨SymmetricOctic.twoPower_genericAgree (x := 0) one_ne_zero (by norm_num) (by norm_num) (by norm_num),
    fun h ↦ ?_⟩
  have hma : MultiAffine cbQ := multiAffine_twist _ (twoPower_multiAffine _ _ _ _ _ _)
  obtain ⟨hreg, ht1, ht2⟩ := cb_regular_tops
  obtain ⟨z, hz⟩ := initialOfCoords_surjective cbDatum
  have hG : eval z (regPoly cbQ) ≠ 0 := (eval_regPoly_ne_zero_iff hma z).mpr (hz ▸ hreg)
  have hA := (agree_iff_cross_eval hma hG).mpr (cross_eval_eq_zero_of_genericAgree hma h z)
  rw [hz] at hA
  have := hA.1
  rw [ht1, ht2] at this
  norm_num at this

/-- The involution of initial data negating the four weight-one values. -/
private def parityFlip (v : Initial K) : Initial K :=
  ⟨v.x, -v.x₁, -v.x₂, -v.x₃, -v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄⟩

private theorem parityFlip_parityFlip (v : Initial K) : parityFlip (parityFlip v) = v := by
  cases v; simp [parityFlip]

/-- The coordinate signs of `parityFlip`. -/
private def flipSign : Fin 11 → K := ![1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1]

private theorem initialOfCoords_flip (z : Fin 11 → K) :
    initialOfCoords (fun k ↦ flipSign k * z k) = parityFlip (initialOfCoords z) := by
  simp [initialOfCoords, parityFlip, flipSign]

private theorem flipSign_mul_self (k : Fin 11) : flipSign (K := K) k * flipSign k = 1 := by
  fin_cases k <;> simp [flipSign]

/-- Generic agreement is carried across a relation of good data along `parityFlip`. -/
private theorem genericAgree_of_flip [Infinite K] {Q R : (Fin 8 → K) → K}
    (hkey : ∀ v : Initial K, (v.EightSlopeRegular R ∧ v.Agree R) ↔
      ((parityFlip v).EightSlopeRegular Q ∧ (parityFlip v).Agree Q))
    (h : GenericAgree Q) : GenericAgree R := by
  obtain ⟨g, hg0, hgz⟩ := h
  have hev : ∀ (z : Fin 11 → K) (p : MvPolynomial (Fin 11) K),
      eval z (bind₁ (fun k ↦ C (flipSign k) * X k) p) = eval (fun k ↦ flipSign k * z k) p := by
    intro z p
    rw [show MvPolynomial.eval z = eval₂Hom (RingHom.id K) z from rfl, eval₂Hom_bind₁]
    simp
  refine ⟨bind₁ (fun k ↦ C (flipSign k) * X k) g, fun h0 ↦ hg0 ?_, fun z hz ↦ ?_⟩
  · refine MvPolynomial.funext fun y ↦ ?_
    have := hev (fun k ↦ flipSign k * y k) g
    rw [h0, map_zero, show (fun k ↦ flipSign k * (flipSign k * y k)) = y from
      funext fun k ↦ by rw [← mul_assoc, flipSign_mul_self, one_mul]] at this
    rw [map_zero, this]
  · rw [hev] at hz
    rw [hkey, ← initialOfCoords_flip]
    exact hgz _ hz

private theorem twist_lower (Q : (Fin 8 → K) → K) (p q r s t m n y : K) :
    twist checkerboard Q (update (face p (-q) (-r) (-s) t m n) 7 y) =
      Q (update (face p q r s t m n) 7 (-y)) := by
  simp only [twist]
  congr 1
  ext j
  fin_cases j <;> simp [checkerboard, face, update]

private theorem twist_upper {Q : (Fin 8 → K) → K} {ε : K}
    (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) (p q r s t m n y : K) :
    twist checkerboard Q (update (face (-p) q r s (-t) (-m) (-n)) 7 y) =
      ε * Q (update (face p q r s t m n) 7 y) := by
  rw [← hodd]
  simp only [twist]
  congr 1
  ext j
  fin_cases j <;> simp [checkerboard, face, update]

private theorem twist_lower_slope {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (p q r s t m n : K) :
    slope (twist checkerboard Q) (face p (-q) (-r) (-s) t m n) =
      -slope Q (face p q r s t m n) := by
  rw [slope, slope, twist_lower, twist_lower, neg_zero, hQ _ 7 (-1)]
  ring

private theorem twist_lower_solve {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (p q r s t m n : K) :
    solve (twist checkerboard Q) (face p (-q) (-r) (-s) t m n) =
      -solve Q (face p q r s t m n) := by
  rw [solve, solve, twist_lower_slope hQ, twist_lower, neg_zero, div_neg]

private theorem twist_upper_slope {Q : (Fin 8 → K) → K} {ε : K}
    (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) (p q r s t m n : K) :
    slope (twist checkerboard Q) (face (-p) q r s (-t) (-m) (-n)) =
      ε * slope Q (face p q r s t m n) := by
  rw [slope, slope, twist_upper hodd, twist_upper hodd]
  ring

private theorem twist_upper_solve {Q : (Fin 8 → K) → K} {ε : K} (hε : ε ≠ 0)
    (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) (p q r s t m n : K) :
    solve (twist checkerboard Q) (face (-p) q r s (-t) (-m) (-n)) =
      solve Q (face p q r s t m n) := by
  rw [solve, solve, twist_upper_slope hodd, twist_upper hodd, ← mul_neg,
    mul_div_mul_left _ _ hε]

/-- The flipped datum is good for the twist iff the datum is good for `Q`. -/
private theorem parityFlip_good {Q : (Fin 8 → K) → K} {ε : K} (hQ : MultiAffine Q)
    (hε : ε ≠ 0) (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) (v : Initial K) :
    ((parityFlip v).EightSlopeRegular (twist checkerboard Q) ∧
        (parityFlip v).Agree (twist checkerboard Q)) ↔
      (v.EightSlopeRegular Q ∧ v.Agree Q) := by
  set R := twist checkerboard Q
  have e123 : (parityFlip v).x₁₂₃ R = -v.x₁₂₃ Q := twist_lower_solve hQ _ _ _ _ _ _ _
  have e124 : (parityFlip v).x₁₂₄ R = -v.x₁₂₄ Q := twist_lower_solve hQ _ _ _ _ _ _ _
  have e134 : (parityFlip v).x₁₃₄ R = -v.x₁₃₄ Q := twist_lower_solve hQ _ _ _ _ _ _ _
  have e234 : (parityFlip v).x₂₃₄ R = -v.x₂₃₄ Q := twist_lower_solve hQ _ _ _ _ _ _ _
  have hl1 : slope R (parityFlip v).faceLower₁₂₃ = -slope Q v.faceLower₁₂₃ :=
    twist_lower_slope hQ _ _ _ _ _ _ _
  have hl2 : slope R (parityFlip v).faceLower₁₂₄ = -slope Q v.faceLower₁₂₄ :=
    twist_lower_slope hQ _ _ _ _ _ _ _
  have hl3 : slope R (parityFlip v).faceLower₁₃₄ = -slope Q v.faceLower₁₃₄ :=
    twist_lower_slope hQ _ _ _ _ _ _ _
  have hl4 : slope R (parityFlip v).faceLower₂₃₄ = -slope Q v.faceLower₂₃₄ :=
    twist_lower_slope hQ _ _ _ _ _ _ _
  have u1 : (parityFlip v).faceUpper₁ R =
      face (-v.x₁) v.x₁₂ v.x₁₃ v.x₁₄ (-v.x₁₂₃ Q) (-v.x₁₂₄ Q) (-v.x₁₃₄ Q) := by
    rw [Initial.faceUpper₁, e123, e124, e134]; rfl
  have u2 : (parityFlip v).faceUpper₂ R =
      face (-v.x₂) v.x₁₂ v.x₂₃ v.x₂₄ (-v.x₁₂₃ Q) (-v.x₁₂₄ Q) (-v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₂, e123, e124, e234]; rfl
  have u3 : (parityFlip v).faceUpper₃ R =
      face (-v.x₃) v.x₁₃ v.x₂₃ v.x₃₄ (-v.x₁₂₃ Q) (-v.x₁₃₄ Q) (-v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₃, e123, e134, e234]; rfl
  have u4 : (parityFlip v).faceUpper₄ R =
      face (-v.x₄) v.x₁₄ v.x₂₄ v.x₃₄ (-v.x₁₂₄ Q) (-v.x₁₃₄ Q) (-v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₄, e124, e134, e234]; rfl
  have hu1 : slope R ((parityFlip v).faceUpper₁ R) = ε * slope Q (v.faceUpper₁ Q) := by
    rw [u1]; exact twist_upper_slope hodd _ _ _ _ _ _ _
  have hu2 : slope R ((parityFlip v).faceUpper₂ R) = ε * slope Q (v.faceUpper₂ Q) := by
    rw [u2]; exact twist_upper_slope hodd _ _ _ _ _ _ _
  have hu3 : slope R ((parityFlip v).faceUpper₃ R) = ε * slope Q (v.faceUpper₃ Q) := by
    rw [u3]; exact twist_upper_slope hodd _ _ _ _ _ _ _
  have hu4 : slope R ((parityFlip v).faceUpper₄ R) = ε * slope Q (v.faceUpper₄ Q) := by
    rw [u4]; exact twist_upper_slope hodd _ _ _ _ _ _ _
  have ht1 : (parityFlip v).top₁ R = v.top₁ Q := by
    rw [Initial.top₁, u1]; exact twist_upper_solve hε hodd _ _ _ _ _ _ _
  have ht2 : (parityFlip v).top₂ R = v.top₂ Q := by
    rw [Initial.top₂, u2]; exact twist_upper_solve hε hodd _ _ _ _ _ _ _
  have ht3 : (parityFlip v).top₃ R = v.top₃ Q := by
    rw [Initial.top₃, u3]; exact twist_upper_solve hε hodd _ _ _ _ _ _ _
  have ht4 : (parityFlip v).top₄ R = v.top₄ Q := by
    rw [Initial.top₄, u4]; exact twist_upper_solve hε hodd _ _ _ _ _ _ _
  simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.Agree, hl1, hl2, hl3, hl4,
    hu1, hu2, hu3, hu4, ht1, ht2, ht3, ht4, ne_eq, neg_eq_zero, mul_eq_zero, hε, false_or]

/-- **Parity twist for equations of one parity**: over an infinite field, if `Q` is
multi-affine and `Q (-f) = ε Q f` with `ε ≠ 0`, then the checkerboard twist preserves and
reflects generic agreement. Scope: the checkerboard character only. Project-local. -/
theorem genericAgree_parityTwist_iff [Infinite K] {Q : (Fin 8 → K) → K} {ε : K}
    (hQ : MultiAffine Q) (hε : ε ≠ 0) (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) :
    GenericAgree (twist checkerboard Q) ↔ GenericAgree Q :=
  ⟨genericAgree_of_flip fun v ↦ (parityFlip_good hQ hε hodd v).symm,
    genericAgree_of_flip fun v ↦ by
      simpa only [parityFlip_parityFlip] using parityFlip_good hQ hε hodd (parityFlip v)⟩

end Twist

end IntegrableSystems.CubeType
