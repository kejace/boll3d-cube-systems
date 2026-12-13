module

public import IntegrableSystems.Classification.BollReversal
public import IntegrableSystems.Classification.BollBiquadratics
public import IntegrableSystems.Classification.BollFlip

/-!
# S3.N2-CAC (ii), even half: corner determinants and a reversal-good point

Blueprint chapter `Classification_BollCornerDet`.

* `cornerDetPoly q s t`, `slotSlopePoly q s`, `q4OppDet q b c`: the corner determinant of `q` in
  two slots `s, t` (the other two slots kept as variables), the slot-`s` slope polynomial, and
  the value-level corner determinant with slots `0, 3` eliminated.
* `eval_cornerDetPoly`, `eval_slotSlopePoly`, `cornerDetPoly_comm`,
  `eval_cornerDetPoly_zero_three`, `eval_cornerDetPoly_one_three`,
  `eval_cornerDetPoly_two_three`: evaluation, symmetry, and the named instances `q4OppDet`,
  `q4SwapDet`, `q4Biquad01`.
* `slotSlope_ne_zero_of_cornerDet`, `slotSlopePoly_ne_zero_of_cornerDet`: a nonzero corner
  determinant forces nonzero slot slopes (at a zero of `q`) and a nonzero slope polynomial.
* `cornerDetPoly_ne_zero_of_irreducible`: irreducible multi-affine `q` with `s, t ∈ vars q`
  has `Δ_{st} ≠ 0`.
* `revImage`, `revGood_revImage`: for `single q` consistent and `d` regular, eight nonzero
  corner-determinant values give `RevGood q (revImage q d)`.
* `exists_chart_point`, `exists_oppDet_x₁₃_x₂₃`, `exists_oppDet_x₁₂_x₁₃`,
  `exists_oppDet_x₁₂_x₂₃`, `exists_biquad01_x₂_x₁₂` (infinite `K`): one witness datum for each
  of the four upper guards (single points, not genericity).

Scope: this file gives a good point from corner determinants, given the eight guards at one
regular datum. The existence of a common such datum and the assembly with `BollReversalOpen`
are in module `IntegrableSystems.Classification.BollReversalAssembly`:
`exists_regular_revGood_revImage_ne_zero` (infinite `K`, multi-affine `q`, `single q`
consistent, `Δ₀₃, Δ₁₃, Δ₂₃ ≠ 0`: every nonempty principal open set contains a regular datum `d`
with `RevGood q (revImage q d)`) and `single_quadReverse_consistent_of_cornerDet` (same
hypotheses: the reversed single system is consistent), with the variants
`single_quadReverse_consistent_of_irreducible` (irreducible, every variable occurs) and
`single_quadReverse_consistent_of_nondegIn`. Not an N2, O2 or CAC classification result; BHCC
stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial Function

noncomputable section

variable {K : Type*} [Field K]

/-! ## Corner determinants -/

/-- The corner determinant of `q` in the slots `s, t`: with `q^{ij}` the substitution
`X_s ↦ i`, `X_t ↦ j`, it is `q^{10} q^{01} - q^{00} q^{11}`. Project-local. -/
def cornerDetPoly (q : MvPolynomial (Fin 4) K) (s t : Fin 4) : MvPolynomial (Fin 4) K :=
  aeval (update (update X s (C 1)) t (C 0)) q * aeval (update (update X s (C 0)) t (C 1)) q -
    aeval (update (update X s (C 0)) t (C 0)) q * aeval (update (update X s (C 1)) t (C 1)) q

/-- The slot-`s` slope polynomial `q|_{X_s = 1} - q|_{X_s = 0}`. Project-local. -/
def slotSlopePoly (q : MvPolynomial (Fin 4) K) (s : Fin 4) : MvPolynomial (Fin 4) K :=
  aeval (update X s (C 1)) q - aeval (update X s (C 0)) q

/-- The corner determinant with slots `0, 3` eliminated at `(·, b, c, ·)`. Project-local. -/
def q4OppDet (q : MvPolynomial (Fin 4) K) (b c : K) : K :=
  eval ![1, b, c, 0] q * eval ![0, b, c, 1] q - eval ![0, b, c, 0] q * eval ![1, b, c, 1] q

private theorem eval_corner (q : MvPolynomial (Fin 4) K) (s t : Fin 4) (i j : K)
    (p : Fin 4 → K) :
    eval p (aeval (update (update X s (C i)) t (C j)) q) = eval (update (update p s i) t j) q := by
  have e : (fun k ↦ eval p (update (update X s (C i)) t (C j) k)) =
      update (update p s i) t j := by
    funext k
    by_cases hkt : k = t
    · subst hkt; simp
    · by_cases hks : k = s
      · subst hks; simp [update_of_ne hkt]
      · simp [update_of_ne hkt, update_of_ne hks]
  rw [eval_aeval_eq, e]

/-- Evaluation of the corner determinant. Project-local. -/
theorem eval_cornerDetPoly (q : MvPolynomial (Fin 4) K) (s t : Fin 4) (p : Fin 4 → K) :
    eval p (cornerDetPoly q s t) = cdet2 (fun i j ↦ eval (update (update p s i) t j) q) := by
  simp only [cornerDetPoly, map_sub, map_mul, eval_corner, cdet2]

/-- Evaluation of the slope polynomial. Project-local. -/
theorem eval_slotSlopePoly (q : MvPolynomial (Fin 4) K) (s : Fin 4) (p : Fin 4 → K) :
    eval p (slotSlopePoly q s) = slotSlope q s p := by
  rw [slotSlopePoly, map_sub, eval_aeval_update, eval_aeval_update, eval_C, eval_C, slotSlope]

/-- The corner determinant is symmetric in its two slots. Project-local. -/
theorem cornerDetPoly_comm (q : MvPolynomial (Fin 4) K) (s t : Fin 4) :
    cornerDetPoly q t s = cornerDetPoly q s t := by
  by_cases hst : s = t
  · subst hst; rfl
  · simp only [cornerDetPoly, update_comm hst]
    ring

/-- `Δ₀₃(p) = q4OppDet q p₁ p₂`. Project-local. -/
theorem eval_cornerDetPoly_zero_three (q : MvPolynomial (Fin 4) K) (p : Fin 4 → K) :
    eval p (cornerDetPoly q 0 3) = q4OppDet q (p 1) (p 2) := by
  have hv : ∀ i j : K, update (update p 0 i) 3 j = ![i, p 1, p 2, j] := fun i j ↦ by
    funext k; fin_cases k <;> rfl
  simp only [eval_cornerDetPoly, hv, cdet2, q4OppDet]

/-- `Δ₁₃(p) = q4SwapDet q p₀ p₂`. Project-local. -/
theorem eval_cornerDetPoly_one_three (q : MvPolynomial (Fin 4) K) (p : Fin 4 → K) :
    eval p (cornerDetPoly q 1 3) = q4SwapDet q (p 0) (p 2) := by
  have hv : ∀ i j : K, update (update p 1 i) 3 j = ![p 0, i, p 2, j] := fun i j ↦ by
    funext k; fin_cases k <;> rfl
  simp only [eval_cornerDetPoly, hv, cdet2, q4SwapDet]

/-- `Δ₂₃(p) = q4Biquad01 q p₀ p₁`. Project-local. -/
theorem eval_cornerDetPoly_two_three (q : MvPolynomial (Fin 4) K) (p : Fin 4 → K) :
    eval p (cornerDetPoly q 2 3) = q4Biquad01 q (p 0) (p 1) := by
  have hv : ∀ i j : K, update (update p 2 i) 3 j = ![p 0, p 1, i, j] := fun i j ↦ by
    funext k; fin_cases k <;> rfl
  simp only [eval_cornerDetPoly, hv, cdet2, q4Biquad01]

/-- A multi-affine `q` is bilinear in two distinct slots. -/
private theorem eval_upd2 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {s t : Fin 4} (hst : s ≠ t) (p : Fin 4 → K) (u w : K) :
    eval (update (update p s u) t w) q =
      eval (update (update p s 0) t 0) q +
        (eval (update (update p s 1) t 0) q - eval (update (update p s 0) t 0) q) * u +
        (eval (update (update p s 0) t 1) q - eval (update (update p s 0) t 0) q) * w +
        (eval (update (update p s 1) t 1) q - eval (update (update p s 1) t 0) q -
          eval (update (update p s 0) t 1) q + eval (update (update p s 0) t 0) q) * u * w := by
  have ht : ∀ u w, eval (update (update p s u) t w) q =
      (eval (update (update p s u) t 1) q - eval (update (update p s u) t 0) q) * w +
        eval (update (update p s u) t 0) q := by
    intro u w
    have := eval_update_affine hq t (update p s u) w
    rwa [slotSlope] at this
  have hs : ∀ u w, eval (update (update p s u) t w) q =
      (eval (update (update p s 1) t w) q - eval (update (update p s 0) t w) q) * u +
        eval (update (update p s 0) t w) q := by
    intro u w
    have := eval_update_affine hq s (update p t w) u
    rwa [slotSlope, update_comm hst.symm w u p, update_comm hst.symm w 1 p,
      update_comm hst.symm w 0 p] at this
  rw [ht u w, hs u 1, hs u 0]
  ring

/-- **A nonzero corner determinant forces a nonzero slot slope at a zero.** Project-local. -/
theorem slotSlope_ne_zero_of_cornerDet {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) {s t : Fin 4} (hst : s ≠ t) {p : Fin 4 → K}
    (hp : eval p q = 0) (hD : eval p (cornerDetPoly q s t) ≠ 0) : slotSlope q s p ≠ 0 := by
  intro h0
  apply hD
  have e1 : update (update p s (p s)) t (p t) = p := by rw [update_eq_self, update_eq_self]
  have e2 : ∀ i, update (update p s i) t (p t) = update p s i := fun i ↦ by
    have := update_eq_self t (update p s i)
    rwa [update_of_ne (Ne.symm hst)] at this
  rw [slotSlope, ← e2 1, ← e2 0, eval_upd2 hq hst p 1 (p t), eval_upd2 hq hst p 0 (p t)] at h0
  rw [← e1, eval_upd2 hq hst p (p s) (p t)] at hp
  rw [eval_cornerDetPoly, cdet2]
  linear_combination
    ((eval (update (update p s 0) t 1) q - eval (update (update p s 0) t 0) q) +
      (eval (update (update p s 1) t 1) q - eval (update (update p s 1) t 0) q -
        eval (update (update p s 0) t 1) q + eval (update (update p s 0) t 0) q) * p s) * h0 -
    (eval (update (update p s 1) t 1) q - eval (update (update p s 1) t 0) q -
        eval (update (update p s 0) t 1) q + eval (update (update p s 0) t 0) q) * hp

private theorem aeval_update_comp (q : MvPolynomial (Fin 4) K) {s t : Fin 4} (hst : s ≠ t)
    (i j : K) :
    aeval (update X t (C j)) (aeval (update X s (C i)) q) =
      aeval (update (update X s (C i)) t (C j)) q := by
  have e : (fun k ↦ aeval (update X t (C j)) (update (X : Fin 4 → MvPolynomial (Fin 4) K) s
      (C i) k)) = update (update X s (C i)) t (C j) := by
    funext k
    by_cases hkt : k = t
    · subst hkt; simp [update_of_ne (Ne.symm hst)]
    · by_cases hks : k = s
      · subst hks; simp [update_of_ne hkt]
      · simp [update_of_ne hkt, update_of_ne hks]
  rw [aeval_eq_bind₁ (update X s (C i)), aeval_bind₁, e]

/-- **A nonzero corner determinant forces a nonzero slope polynomial.** Project-local. -/
theorem slotSlopePoly_ne_zero_of_cornerDet {q : MvPolynomial (Fin 4) K} {s t : Fin 4}
    (hst : s ≠ t) (h : cornerDetPoly q s t ≠ 0) : slotSlopePoly q s ≠ 0 := by
  intro h0
  apply h
  have key : ∀ j : K, aeval (update (update X s (C 1)) t (C j)) q =
      aeval (update (update X s (C 0)) t (C j)) q := by
    intro j
    rw [slotSlopePoly, sub_eq_zero] at h0
    have := congrArg (aeval (update X t (C j))) h0
    rwa [aeval_update_comp q hst, aeval_update_comp q hst] at this
  rw [cornerDetPoly, key 0, key 1]
  ring

/-! ## Irreducibility forces nonzero corner determinants -/

private theorem cd_notMem_vars_aeval {k u : Fin 4} {c G : MvPolynomial (Fin 4) K}
    (hG : k ∉ G.vars ∨ k = u) (hc : k ∉ c.vars) :
    k ∉ (aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · rcases hG with hG | rfl
    · exact hG (Finset.mem_of_mem_erase h')
    · exact Finset.notMem_erase _ _ h'
  · exact hc h'

private theorem cd_degreeOf_eq_zero {k : Fin 4} {G : MvPolynomial (Fin 4) K}
    (h : k ∉ G.vars) : G.degreeOf k = 0 := by
  by_contra h'; exact h (mem_vars_iff_degreeOf_ne_zero.mpr h')

/-- **Irreducibility forces a nonzero corner determinant**: a multi-affine irreducible `q` with
two distinct slots `s, t` among its variables has `Δ_{st} ≠ 0` (any field). Project-local
(split determinant `BHCC.splitDet_ne_zero_of_irreducible`, `u = s`). -/
theorem cornerDetPoly_ne_zero_of_irreducible {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hirr : Irreducible q) {s t : Fin 4} (hst : s ≠ t)
    (hs : s ∈ q.vars) (ht : t ∈ q.vars) : cornerDetPoly q s t ≠ 0 := by
  classical
  set sub : Fin 4 → MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K →
      MvPolynomial (Fin 4) K := fun w c G ↦ aeval (update X w c) G with hsub
  set H₀ := sub t 0 q
  set H₁ := sub t 1 q - H₀
  set B₀ := sub s 0 H₀
  set B₁ := sub s 1 H₀ - B₀
  set A₀ := sub s 0 H₁
  set A₁ := sub s 1 H₁ - A₀
  have hAt := affIn_of_degreeOf_le_one (hq t)
  have hAs := affIn_of_degreeOf_le_one (hq s)
  have hPsplit : q = H₀ + X t * H₁ := hAt.eq_coef
  have hH₀s : AffIn s H₀ := hAs.aeval_update hst (by simp)
  have hH₁s : AffIn s H₁ :=
    (hAs.aeval_update hst (by simp)).sub (hAs.aeval_update hst (by simp))
  have hH₀ : H₀ = B₀ + X s * B₁ := hH₀s.eq_coef
  have hH₁ : H₁ = A₀ + X s * A₁ := hH₁s.eq_coef
  have hR : q = (A₀ + A₁ * X s) * X t + (B₀ + B₁ * X s) := by
    rw [hPsplit, hH₀, hH₁]; ring
  have ntH₀ : t ∉ H₀.vars := cd_notMem_vars_aeval (Or.inr rfl) (by simp)
  have nsub {k : Fin 4} {p q : MvPolynomial (Fin 4) K} (hp : k ∉ p.vars)
      (hq : k ∉ q.vars) : k ∉ (p - q).vars := fun h ↦
    (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq
  have ntH₁ : t ∉ H₁.vars := nsub (cd_notMem_vars_aeval (Or.inr rfl) (by simp)) ntH₀
  have nt (G : MvPolynomial (Fin 4) K) (hG : t ∉ G.vars) (c : K) :
      t ∉ (sub s (C c) G).vars := cd_notMem_vars_aeval (Or.inl hG) (by simp)
  have ns (G : MvPolynomial (Fin 4) K) (c : K) : s ∉ (sub s (C c) G).vars :=
    cd_notMem_vars_aeval (Or.inr rfl) (by simp)
  have hC0 : (0 : MvPolynomial (Fin 4) K) = C 0 := by simp
  have hC1 : (1 : MvPolynomial (Fin 4) K) = C 1 := by simp
  have tB₀ : t ∉ B₀.vars := by simp only [B₀]; rw [hC0]; exact nt _ ntH₀ 0
  have tA₀ : t ∉ A₀.vars := by simp only [A₀]; rw [hC0]; exact nt _ ntH₁ 0
  have tB₁ : t ∉ B₁.vars := nsub (by rw [hC1]; exact nt _ ntH₀ 1) tB₀
  have tA₁ : t ∉ A₁.vars := nsub (by rw [hC1]; exact nt _ ntH₁ 1) tA₀
  have sB₀ : s ∉ B₀.vars := by simp only [B₀]; rw [hC0]; exact ns _ 0
  have sA₀ : s ∉ A₀.vars := by simp only [A₀]; rw [hC0]; exact ns _ 0
  have sB₁ : s ∉ B₁.vars := nsub (by rw [hC1]; exact ns _ 1) sB₀
  have sA₁ : s ∉ A₁.vars := nsub (by rw [hC1]; exact ns _ 1) sA₀
  have hdegt : q.degreeOf t = 1 :=
    le_antisymm (hq t) (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp ht))
  have hdet := BHCC.splitDet_ne_zero_of_irreducible hst (cd_degreeOf_eq_zero sA₀)
    (cd_degreeOf_eq_zero sA₁) (cd_degreeOf_eq_zero sB₀)
    (cd_degreeOf_eq_zero tA₀) (cd_degreeOf_eq_zero tA₁)
    (cd_degreeOf_eq_zero tB₀) (cd_degreeOf_eq_zero tB₁) hR hirr hdegt hs
  have hfix (G : MvPolynomial (Fin 4) K) (hsG : s ∉ G.vars) (htG : t ∉ G.vars) (i j : K) :
      aeval (update (update X s (C i)) t (C j)) G = G := by
    rw [← aeval_update_comp G hst, aeval_update_eq_self hsG, aeval_update_eq_self htG]
  have hval (i j : K) : aeval (update (update X s (C i)) t (C j)) q =
      (A₀ + A₁ * C i) * C j + (B₀ + B₁ * C i) := by
    conv_lhs => rw [hR]
    simp only [map_add, map_mul, aeval_X, update_self, update_of_ne hst, hfix _ sA₀ tA₀,
      hfix _ sA₁ tA₁, hfix _ sB₀ tB₀, hfix _ sB₁ tB₁]
  rw [cornerDetPoly, hval, hval, hval, hval, C_0, C_1]
  intro h0
  apply hdet
  linear_combination h0

/-! ## The reversed image of a forward cube -/

omit [Field K] in
private theorem upd0_vec (a b c e y : K) : update ![a, b, c, e] 0 y = ![y, b, c, e] := by
  funext k; fin_cases k <;> rfl

omit [Field K] in
private theorem upd2_vec (a b c e y : K) : update ![a, b, c, e] 2 y = ![a, b, y, e] := by
  funext k; fin_cases k <;> rfl

private theorem slope0_of_opp {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b c e : K} (hz : eval ![a, b, c, e] q = 0) (hD : q4OppDet q b c ≠ 0) :
    slotSlope q 0 ![0, b, c, e] ≠ 0 := by
  have := slotSlope_ne_zero_of_cornerDet hq (s := 0) (t := 3) (by decide) hz
    (by rw [eval_cornerDetPoly_zero_three]; exact hD)
  simpa only [slotSlope, upd0_vec] using this

private theorem slope2_of_biquad {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b c e : K} (hz : eval ![a, b, c, e] q = 0) (hD : q4Biquad01 q a b ≠ 0) :
    slotSlope q 2 ![a, b, 0, e] ≠ 0 := by
  have := slotSlope_ne_zero_of_cornerDet hq (s := 2) (t := 3) (by decide) hz
    (by rw [eval_cornerDetPoly_two_three]; exact hD)
  simpa only [slotSlope, upd2_vec] using this

private theorem root0 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b c e : K} (hs : slotSlope q 0 ![0, b, c, e] ≠ 0) (hz : eval ![a, b, c, e] q = 0) :
    slotSolve q 0 ![0, b, c, e] = a :=
  ((eval_update_eq_zero_iff hq hs a).1 (by rwa [upd0_vec])).symm

private theorem root2 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b c e : K} (hs : slotSlope q 2 ![a, b, 0, e] ≠ 0) (hz : eval ![a, b, c, e] q = 0) :
    slotSolve q 2 ![a, b, 0, e] = c :=
  ((eval_update_eq_zero_iff hq hs c).1 (by rwa [upd2_vec])).symm

/-- The reversed image `(T; x₂₃, x₁₃, x₁₂)` of a forward datum, `T` the `B̄`-top of
`single q`. Project-local. -/
def revImage (q : MvPolynomial (Fin 4) K) (d : Fin 4 → K) : Fin 4 → K :=
  ![(BollSystem.single q).topB d, (BollSystem.single q).x₂₃ d, (BollSystem.single q).x₁₃ d,
    (BollSystem.single q).x₁₂ d]

/-- **Eight determinants give a reversal-good point.** For multi-affine `q` with `single q`
consistent, a regular datum `d` of `single q` at which the eight corner-determinant values
below are nonzero has `RevGood q (revImage q d)`. Project-local (Boll Lemma 3.6, even half);
the existence of such `d` and the assembly are not proved here. -/
theorem revGood_revImage {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    (hc : (BollSystem.single q).Consistent) {d : Fin 4 → K}
    (hd : (BollSystem.single q).Regular d)
    (h₁ : q4OppDet q (d 1) (d 2) ≠ 0) (h₂ : q4OppDet q (d 2) (d 3) ≠ 0)
    (h₃ : q4OppDet q (d 1) (d 3) ≠ 0) (h₄ : q4Biquad01 q (d 0) (d 1) ≠ 0)
    (h₅ : q4OppDet q ((BollSystem.single q).x₁₃ d) ((BollSystem.single q).x₂₃ d) ≠ 0)
    (h₆ : q4OppDet q ((BollSystem.single q).x₁₂ d) ((BollSystem.single q).x₁₃ d) ≠ 0)
    (h₇ : q4OppDet q ((BollSystem.single q).x₁₂ d) ((BollSystem.single q).x₂₃ d) ≠ 0)
    (h₈ : q4Biquad01 q (d 2) ((BollSystem.single q).x₁₂ d) ≠ 0) :
    RevGood q (revImage q d) := by
  have hAB := hc.2 d hd
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hd
  set S := BollSystem.single q with hS
  set y := revImage q d with hy
  have zA : eval ![d 0, d 1, d 2, S.x₁₂ d] q = 0 := (eval_q4_eq_zero_iff hq r1 _).2 rfl
  have zB : eval ![d 0, d 2, d 3, S.x₂₃ d] q = 0 := (eval_q4_eq_zero_iff hq r2 _).2 rfl
  have zC : eval ![d 0, d 1, d 3, S.x₁₃ d] q = 0 := (eval_q4_eq_zero_iff hq r3 _).2 rfl
  have zBb : eval ![d 1, S.x₁₂ d, S.x₁₃ d, S.topB d] q = 0 :=
    (eval_q4_eq_zero_iff hq r5 _).2 rfl
  have zAb : eval ![d 3, S.x₁₃ d, S.x₂₃ d, S.topB d] q = 0 := by
    rw [← hAB.1]; exact (eval_q4_eq_zero_iff hq r4 _).2 rfl
  have zCb : eval ![d 2, S.x₁₂ d, S.x₂₃ d, S.topB d] q = 0 := by
    rw [hAB.2]; exact (eval_q4_eq_zero_iff hq r6 _).2 rfl
  have sA := slope0_of_opp hq zA h₁
  have sB := slope0_of_opp hq zB h₂
  have sC := slope0_of_opp hq zC h₃
  have sAb := slope0_of_opp hq zAb h₅
  have sBb := slope0_of_opp hq zBb h₆
  have sCb := slope0_of_opp hq zCb h₇
  have tC := slope2_of_biquad hq zC h₄
  have tCb := slope2_of_biquad hq zCb h₈
  have e1 : revX₁ q y = d 1 := root0 hq sBb zBb
  have e2 : revX₂ q y = d 2 := root0 hq sCb zCb
  have e0 : revX q y = d 0 := by
    rw [revX, e1, e2]; exact root0 hq sA zA
  have e3 : revX₃ q y = d 3 := by
    rw [revX₃, e0, e1]; exact root2 hq tC zC
  have e12 : (BollSystem.single (quadReverse q)).x₁₂ y = d 3 := by
    show q4Solve (quadReverse q) (y 0) (y 1) (y 2) = d 3
    rw [q4Solve_quadReverse]; exact root0 hq sAb zAb
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show q4Slope (quadReverse q) (y 0) (y 1) (y 2) ≠ 0
    rw [q4Slope_quadReverse]; exact sAb
  · show q4Slope (quadReverse q) (y 0) (y 2) (y 3) ≠ 0
    rw [q4Slope_quadReverse]; exact sBb
  · show q4Slope (quadReverse q) (y 0) (y 1) (y 3) ≠ 0
    rw [q4Slope_quadReverse]; exact sCb
  · show q4Slope (quadReverse q) (y 3) ((BollSystem.single (quadReverse q)).x₁₃ y)
      ((BollSystem.single (quadReverse q)).x₂₃ y) ≠ 0
    rw [single_quadReverse_x₁₃, single_quadReverse_x₂₃, e1, e2, q4Slope_quadReverse]
    exact sA
  · show q4Slope (quadReverse q) (y 1) ((BollSystem.single (quadReverse q)).x₁₂ y)
      ((BollSystem.single (quadReverse q)).x₁₃ y) ≠ 0
    rw [e12, single_quadReverse_x₁₃, e2, q4Slope_quadReverse]
    exact sB
  · show q4Slope (quadReverse q) (y 2) ((BollSystem.single (quadReverse q)).x₁₂ y)
      ((BollSystem.single (quadReverse q)).x₂₃ y) ≠ 0
    rw [e12, single_quadReverse_x₂₃, e1, q4Slope_quadReverse]
    exact sC
  · rw [e0, e1]; exact tC
  · rw [e0, e1, e2]; exact r1
  · rw [e0, e1, e3]; exact r3
  · rw [e0, e2, e3]; exact r2
  · rw [e1]; exact r5
  · rw [e2]; exact tCb

/-! ## Chart witnesses for the four upper guards -/

/-- **A common nonvanishing point of renamed nonzero polynomials** (infinite `K`): for nonzero
`P i` and injective variable maps `σ i`, some `f` has `eval (f ∘ σ i) (P i) ≠ 0` for all `i`.
Project-local. -/
theorem exists_chart_point [Infinite K] {m : ℕ} (P : Fin m → MvPolynomial (Fin 4) K)
    (σ : Fin m → Fin 4 → Fin 4) (hσ : ∀ i, Injective (σ i)) (hP : ∀ i, P i ≠ 0) :
    ∃ f : Fin 4 → K, ∀ i, eval (f ∘ σ i) (P i) ≠ 0 := by
  have h : ∏ i, rename (σ i) (P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦
    hP i (rename_injective _ (hσ i) (by rw [h0, map_zero]))
  obtain ⟨f, hf⟩ := exists_eval_ne_zero_iff.mpr h
  refine ⟨f, fun i ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hf
  have := hf i (Finset.mem_univ _)
  rwa [eval_rename] at this

omit [Field K] in
private theorem upd1_vec (a b c e y : K) : update ![a, b, c, e] 1 y = ![a, y, c, e] := by
  funext k; fin_cases k <;> rfl

omit [Field K] in
private theorem upd3_vec (a b c e y : K) : update ![a, b, c, e] 3 y = ![a, b, c, y] := by
  funext k; fin_cases k <;> rfl

private theorem q4Slope_eq_slot3 (q : MvPolynomial (Fin 4) K) (a b c e : K) :
    q4Slope q a b c = slotSlope q 3 ![a, b, c, e] := by
  simp only [q4Slope, slotSlope, upd3_vec]

private theorem slotSlope1_eq (q : MvPolynomial (Fin 4) K) (a b c e : K) :
    slotSlope q 1 ![a, b, c, e] = slotSlope q 1 ![a, 0, c, e] := by
  simp only [slotSlope, upd1_vec]

private theorem slotSlope2_eq (q : MvPolynomial (Fin 4) K) (a b c e : K) :
    slotSlope q 2 ![a, b, c, e] = slotSlope q 2 ![a, b, 0, e] := by
  simp only [slotSlope, upd2_vec]

/-- Chart in slot `1`: solving `(a, ·, c, e)` gives `b` with nonzero last slope and
`q4Solve q a b c = e`. -/
private theorem chart_slot1 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a c e : K} (hs : slotSlope q 1 ![a, 0, c, e] ≠ 0) (hΔ : q4SwapDet q a c ≠ 0) :
    q4Slope q a (slotSolve q 1 ![a, 0, c, e]) c ≠ 0 ∧
      q4Solve q a (slotSolve q 1 ![a, 0, c, e]) c = e := by
  have hz : eval ![a, slotSolve q 1 ![a, 0, c, e], c, e] q = 0 := by
    rw [← upd1_vec a 0 c e]; exact (eval_update_eq_zero_iff hq hs _).2 rfl
  have hsl : q4Slope q a (slotSolve q 1 ![a, 0, c, e]) c ≠ 0 := by
    rw [q4Slope_eq_slot3 q _ _ _ e]
    exact slotSlope_ne_zero_of_cornerDet hq (s := 3) (t := 1) (by decide) hz
      (by rw [cornerDetPoly_comm, eval_cornerDetPoly_one_three]; exact hΔ)
  exact ⟨hsl, ((eval_q4_eq_zero_iff hq hsl e).1 hz).symm⟩

/-- Chart in slot `2`: solving `(a, b, ·, e)` gives `c` with nonzero last slope and
`q4Solve q a b c = e`. -/
private theorem chart_slot2 {q : MvPolynomial (Fin 4) K} (hq : ∀ j, q.degreeOf j ≤ 1)
    {a b e : K} (hs : slotSlope q 2 ![a, b, 0, e] ≠ 0) (hΔ : q4Biquad01 q a b ≠ 0) :
    q4Slope q a b (slotSolve q 2 ![a, b, 0, e]) ≠ 0 ∧
      q4Solve q a b (slotSolve q 2 ![a, b, 0, e]) = e := by
  have hz : eval ![a, b, slotSolve q 2 ![a, b, 0, e], e] q = 0 := by
    rw [← upd2_vec a b 0 e]; exact (eval_update_eq_zero_iff hq hs _).2 rfl
  have hsl : q4Slope q a b (slotSolve q 2 ![a, b, 0, e]) ≠ 0 := by
    rw [q4Slope_eq_slot3 q _ _ _ e]
    exact slotSlope_ne_zero_of_cornerDet hq (s := 3) (t := 2) (by decide) hz
      (by rw [cornerDetPoly_comm, eval_cornerDetPoly_two_three]; exact hΔ)
  exact ⟨hsl, ((eval_q4_eq_zero_iff hq hsl e).1 hz).symm⟩

/-- **Witness for `Δ₀₃(x₁₃, x₂₃)`** (infinite `K`): with `Δ₀₃, Δ₁₃ ≠ 0` some datum has the
`C` and `B` slopes nonzero and `q4OppDet q x₁₃ x₂₃ ≠ 0`. Project-local. -/
theorem exists_oppDet_x₁₃_x₂₃ [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) (h03 : cornerDetPoly q 0 3 ≠ 0)
    (h13 : cornerDetPoly q 1 3 ≠ 0) :
    ∃ d : Fin 4 → K, q4Slope q (d 0) (d 1) (d 3) ≠ 0 ∧ q4Slope q (d 0) (d 2) (d 3) ≠ 0 ∧
      q4OppDet q ((BollSystem.single q).x₁₃ d) ((BollSystem.single q).x₂₃ d) ≠ 0 := by
  have hs1 := slotSlopePoly_ne_zero_of_cornerDet (s := 1) (t := 3) (by decide) h13
  obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 0 3, cornerDetPoly q 1 3,
      slotSlopePoly q 1, slotSlopePoly q 1] ![![0, 2, 3, 1], ![0, 2, 1, 3], ![0, 3, 1, 2],
      ![0, 2, 1, 3]] (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> assumption)
  have k0 : q4OppDet q (f 2) (f 3) ≠ 0 := by
    have := hf 0
    change eval (f ∘ ![0, 2, 3, 1]) (cornerDetPoly q 0 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_zero_three] at this
  have k1 : q4SwapDet q (f 0) (f 1) ≠ 0 := by
    have := hf 1
    change eval (f ∘ ![0, 2, 1, 3]) (cornerDetPoly q 1 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_one_three] at this
  have k2 : slotSlope q 1 ![f 0, 0, f 1, f 2] ≠ 0 := by
    have := hf 2
    change eval (f ∘ ![0, 3, 1, 2]) (slotSlopePoly q 1) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 3, 1, 2] : Fin 4 → K) = ![f 0, f 3, f 1, f 2] by
      funext k; fin_cases k <;> rfl, slotSlope1_eq] at this
    exact this
  have k3 : slotSlope q 1 ![f 0, 0, f 1, f 3] ≠ 0 := by
    have := hf 3
    change eval (f ∘ ![0, 2, 1, 3]) (slotSlopePoly q 1) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 2, 1, 3] : Fin 4 → K) = ![f 0, f 2, f 1, f 3] by
      funext k; fin_cases k <;> rfl, slotSlope1_eq] at this
    exact this
  obtain ⟨c1, c2⟩ := chart_slot1 hq k2 k1
  obtain ⟨c3, c4⟩ := chart_slot1 hq k3 k1
  refine ⟨![f 0, slotSolve q 1 ![f 0, 0, f 1, f 2], slotSolve q 1 ![f 0, 0, f 1, f 3], f 1],
    c1, c3, ?_⟩
  show q4OppDet q (q4Solve q (f 0) (slotSolve q 1 ![f 0, 0, f 1, f 2]) (f 1))
    (q4Solve q (f 0) (slotSolve q 1 ![f 0, 0, f 1, f 3]) (f 1)) ≠ 0
  rw [c2, c4]
  exact k0

/-- **Witness for `Δ₀₃(x₁₂, x₁₃)`** (infinite `K`): with `Δ₀₃, Δ₂₃ ≠ 0` some datum has the
`A` and `C` slopes nonzero and `q4OppDet q x₁₂ x₁₃ ≠ 0`. Project-local. -/
theorem exists_oppDet_x₁₂_x₁₃ [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) (h03 : cornerDetPoly q 0 3 ≠ 0)
    (h23 : cornerDetPoly q 2 3 ≠ 0) :
    ∃ d : Fin 4 → K, q4Slope q (d 0) (d 1) (d 2) ≠ 0 ∧ q4Slope q (d 0) (d 1) (d 3) ≠ 0 ∧
      q4OppDet q ((BollSystem.single q).x₁₂ d) ((BollSystem.single q).x₁₃ d) ≠ 0 := by
  have hs2 := slotSlopePoly_ne_zero_of_cornerDet (s := 2) (t := 3) (by decide) h23
  obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 0 3, cornerDetPoly q 2 3,
      slotSlopePoly q 2, slotSlopePoly q 2] ![![0, 2, 3, 1], ![0, 1, 2, 3], ![0, 1, 3, 2],
      ![0, 1, 2, 3]] (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> assumption)
  have k0 : q4OppDet q (f 2) (f 3) ≠ 0 := by
    have := hf 0
    change eval (f ∘ ![0, 2, 3, 1]) (cornerDetPoly q 0 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_zero_three] at this
  have k1 : q4Biquad01 q (f 0) (f 1) ≠ 0 := by
    have := hf 1
    change eval (f ∘ ![0, 1, 2, 3]) (cornerDetPoly q 2 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_two_three] at this
  have k2 : slotSlope q 2 ![f 0, f 1, 0, f 2] ≠ 0 := by
    have := hf 2
    change eval (f ∘ ![0, 1, 3, 2]) (slotSlopePoly q 2) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 1, 3, 2] : Fin 4 → K) = ![f 0, f 1, f 3, f 2] by
      funext k; fin_cases k <;> rfl, slotSlope2_eq] at this
    exact this
  have k3 : slotSlope q 2 ![f 0, f 1, 0, f 3] ≠ 0 := by
    have := hf 3
    change eval (f ∘ ![0, 1, 2, 3]) (slotSlopePoly q 2) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 1, 2, 3] : Fin 4 → K) = ![f 0, f 1, f 2, f 3] by
      funext k; fin_cases k <;> rfl, slotSlope2_eq] at this
    exact this
  obtain ⟨c1, c2⟩ := chart_slot2 hq k2 k1
  obtain ⟨c3, c4⟩ := chart_slot2 hq k3 k1
  refine ⟨![f 0, f 1, slotSolve q 2 ![f 0, f 1, 0, f 2], slotSolve q 2 ![f 0, f 1, 0, f 3]],
    c1, c3, ?_⟩
  show q4OppDet q (q4Solve q (f 0) (f 1) (slotSolve q 2 ![f 0, f 1, 0, f 2]))
    (q4Solve q (f 0) (f 1) (slotSolve q 2 ![f 0, f 1, 0, f 3])) ≠ 0
  rw [c2, c4]
  exact k0

/-- **Witness for `Δ₀₃(x₁₂, x₂₃)`** (infinite `K`): with `Δ₀₃, Δ₁₃, Δ₂₃ ≠ 0` some datum has
the `A` and `B` slopes nonzero and `q4OppDet q x₁₂ x₂₃ ≠ 0`. Project-local. -/
theorem exists_oppDet_x₁₂_x₂₃ [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) (h03 : cornerDetPoly q 0 3 ≠ 0)
    (h13 : cornerDetPoly q 1 3 ≠ 0) (h23 : cornerDetPoly q 2 3 ≠ 0) :
    ∃ d : Fin 4 → K, q4Slope q (d 0) (d 1) (d 2) ≠ 0 ∧ q4Slope q (d 0) (d 2) (d 3) ≠ 0 ∧
      q4OppDet q ((BollSystem.single q).x₁₂ d) ((BollSystem.single q).x₂₃ d) ≠ 0 := by
  have hs1 := slotSlopePoly_ne_zero_of_cornerDet (s := 1) (t := 3) (by decide) h13
  have hs2 := slotSlopePoly_ne_zero_of_cornerDet (s := 2) (t := 3) (by decide) h23
  obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 0 3, cornerDetPoly q 1 3,
      cornerDetPoly q 2 3, slotSlopePoly q 1, slotSlopePoly q 2] ![![0, 2, 3, 1], ![0, 2, 1, 3],
      ![0, 1, 2, 3], ![0, 3, 1, 2], ![0, 1, 2, 3]] (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> assumption)
  have k0 : q4OppDet q (f 2) (f 3) ≠ 0 := by
    have := hf 0
    change eval (f ∘ ![0, 2, 3, 1]) (cornerDetPoly q 0 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_zero_three] at this
  have k1 : q4SwapDet q (f 0) (f 1) ≠ 0 := by
    have := hf 1
    change eval (f ∘ ![0, 2, 1, 3]) (cornerDetPoly q 1 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_one_three] at this
  have k2 : q4Biquad01 q (f 0) (f 1) ≠ 0 := by
    have := hf 2
    change eval (f ∘ ![0, 1, 2, 3]) (cornerDetPoly q 2 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_two_three] at this
  have k3 : slotSlope q 1 ![f 0, 0, f 1, f 2] ≠ 0 := by
    have := hf 3
    change eval (f ∘ ![0, 3, 1, 2]) (slotSlopePoly q 1) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 3, 1, 2] : Fin 4 → K) = ![f 0, f 3, f 1, f 2] by
      funext k; fin_cases k <;> rfl, slotSlope1_eq] at this
    exact this
  have k4 : slotSlope q 2 ![f 0, f 1, 0, f 3] ≠ 0 := by
    have := hf 4
    change eval (f ∘ ![0, 1, 2, 3]) (slotSlopePoly q 2) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 1, 2, 3] : Fin 4 → K) = ![f 0, f 1, f 2, f 3] by
      funext k; fin_cases k <;> rfl, slotSlope2_eq] at this
    exact this
  obtain ⟨c1, c2⟩ := chart_slot1 hq k3 k1
  obtain ⟨c3, c4⟩ := chart_slot2 hq k4 k2
  refine ⟨![f 0, slotSolve q 1 ![f 0, 0, f 1, f 2], f 1, slotSolve q 2 ![f 0, f 1, 0, f 3]],
    c1, c3, ?_⟩
  show q4OppDet q (q4Solve q (f 0) (slotSolve q 1 ![f 0, 0, f 1, f 2]) (f 1))
    (q4Solve q (f 0) (f 1) (slotSolve q 2 ![f 0, f 1, 0, f 3])) ≠ 0
  rw [c2, c4]
  exact k0

/-- **Witness for `Δ₂₃(x₂, x₁₂)`** (infinite `K`): with `Δ₁₃, Δ₂₃ ≠ 0` some datum has the `A`
slope nonzero and `q4Biquad01 q x₂ x₁₂ ≠ 0`. Project-local. -/
theorem exists_biquad01_x₂_x₁₂ [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) (h13 : cornerDetPoly q 1 3 ≠ 0)
    (h23 : cornerDetPoly q 2 3 ≠ 0) :
    ∃ d : Fin 4 → K, q4Slope q (d 0) (d 1) (d 2) ≠ 0 ∧
      q4Biquad01 q (d 2) ((BollSystem.single q).x₁₂ d) ≠ 0 := by
  have hs1 := slotSlopePoly_ne_zero_of_cornerDet (s := 1) (t := 3) (by decide) h13
  obtain ⟨f, hf⟩ := exists_chart_point ![cornerDetPoly q 2 3, cornerDetPoly q 1 3,
      slotSlopePoly q 1] ![![1, 2, 0, 3], ![0, 2, 1, 3], ![0, 3, 1, 2]]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> assumption)
  have k0 : q4Biquad01 q (f 1) (f 2) ≠ 0 := by
    have := hf 0
    change eval (f ∘ ![1, 2, 0, 3]) (cornerDetPoly q 2 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_two_three] at this
  have k1 : q4SwapDet q (f 0) (f 1) ≠ 0 := by
    have := hf 1
    change eval (f ∘ ![0, 2, 1, 3]) (cornerDetPoly q 1 3) ≠ 0 at this
    rwa [eval_cornerDetPoly_one_three] at this
  have k2 : slotSlope q 1 ![f 0, 0, f 1, f 2] ≠ 0 := by
    have := hf 2
    change eval (f ∘ ![0, 3, 1, 2]) (slotSlopePoly q 1) ≠ 0 at this
    rw [eval_slotSlopePoly, show (f ∘ ![0, 3, 1, 2] : Fin 4 → K) = ![f 0, f 3, f 1, f 2] by
      funext k; fin_cases k <;> rfl, slotSlope1_eq] at this
    exact this
  obtain ⟨c1, c2⟩ := chart_slot1 hq k2 k1
  refine ⟨![f 0, slotSolve q 1 ![f 0, 0, f 1, f 2], f 1, 0], c1, ?_⟩
  show q4Biquad01 q (f 1) (q4Solve q (f 0) (slotSolve q 1 ![f 0, 0, f 1, f 2]) (f 1)) ≠ 0
  rw [c2]
  exact k0

end

end IntegrableSystems.CubeType
