module

public import IntegrableSystems.Classification.CubeTypeN2Cover
public import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# N2 support: the determinant lemma and the first excluded supports

Forward test only (vertex `7` solved), for polynomial cube equations `R ∈ K[X₀, …, X₇]` of
degree at most one in every variable (`PolyMA`).

* `det_ne_zero_of_irreducible`: for irreducible `R = (A₀ + A₁ X_u) X₇ + (B₀ + B₁ X_u)` with
  `A_i, B_i` free of `X_u, X₇`, `deg₇ R = 1` and `u ∈ vars R`, the determinant
  `A₀ B₁ - A₁ B₀` is nonzero.
* `det_roots_finite`: for a two-variable support `vars R ⊆ {u, v, 7}`, the `u`-determinant
  `detU R u v` has finitely many roots.
* `solve_sub_solve`: the Möbius difference identity for the solved value.
* `regular_update_cofinite`: along a coordinate line through an eight-slope regular datum,
  only finitely many values are not regular.
* `not_genericAgree_vars_147`, `not_genericAgree_vars_457`, `not_genericAgree_vars_467`: over an
  infinite field, no irreducible multi-affine `R` with `vars R = {1, 4, 7}`, `{4, 5, 7}` or
  `{4, 6, 7}` has generic agreement.
* `eq_split`, `solve_sub_solve_split`: splitting off one variable `t ≠ 7`,
  `R = (A₀ + A₁ X_t) X₇ + (B₀ + B₁ X_t)`, and the Möbius difference along the `t`-line.
* `four_mem_vars_of_one_mem_vars`: cover rule (b), over an infinite field an irreducible
  multi-affine `R` with generic agreement and `1 ∈ vars R` has `4 ∈ vars R`.

Scope: three non-principal supports and one cover rule excluded. The support statement
`N2OpenObligations.support` stays open (and is false over finite fields); this is not an N2
classification, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — N2 support -/

section Determinant

/-- A nonzero multiple of `R` has at least the degree of `R` in every variable. -/
private theorem degreeOf_le_of_dvd {R G : MvPolynomial (Fin 8) K} (h : R ∣ G) (hG : G ≠ 0)
    (w : Fin 8) : R.degreeOf w ≤ G.degreeOf w := by
  obtain ⟨H, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
  omega

/-- `deg_w (P * X v) ≤ deg_w P` for `w ≠ v`. -/
private theorem degreeOf_mul_X_le {P : MvPolynomial (Fin 8) K} {w v : Fin 8} (hwv : w ≠ v) :
    (P * X v).degreeOf w ≤ P.degreeOf w :=
  (MvPolynomial.degreeOf_mul_X_of_ne P hwv).le

/-- **Determinant lemma.** For `u ≠ 7`, `A₀, A₁, B₀` free of `X_u` and `A₀, A₁, B₀, B₁` free of
`X₇` (no condition on `deg_u B₁` is needed), if
`R = (A₀ + A₁ X_u) X₇ + (B₀ + B₁ X_u)` is irreducible with `deg₇ R = 1` and `u ∈ vars R`, then
`A₀ B₁ - A₁ B₀ ≠ 0`. Project-local (primality in the UFD `K[X₀, …, X₇]` plus degree
additivity). -/
theorem det_ne_zero_of_irreducible {u : Fin 8} (hu : u ≠ 7)
    {A₀ A₁ B₀ B₁ R : MvPolynomial (Fin 8) K}
    (hA₀u : A₀.degreeOf u = 0) (hA₁u : A₁.degreeOf u = 0) (hB₀u : B₀.degreeOf u = 0)
    (hA₀7 : A₀.degreeOf 7 = 0) (hA₁7 : A₁.degreeOf 7 = 0)
    (hB₀7 : B₀.degreeOf 7 = 0) (hB₁7 : B₁.degreeOf 7 = 0)
    (hR : R = (A₀ + A₁ * X u) * X 7 + (B₀ + B₁ * X u)) (hirr : Irreducible R)
    (h7 : R.degreeOf 7 = 1) (huR : u ∈ R.vars) : A₀ * B₁ - A₁ * B₀ ≠ 0 := by
  intro hdet
  have hdet' : A₁ * B₀ = A₀ * B₁ := by linear_combination -hdet
  have huR' : R.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp huR
  have h7u : (7 : Fin 8) ≠ u := fun h ↦ hu h.symm
  by_cases hA₀ : A₀ = 0
  · subst hA₀
    have h0 : A₁ * B₀ = 0 := by simpa using hdet'
    rcases mul_eq_zero.mp h0 with hA₁ | hB₀
    · subst hA₁
      have hR7 : R.degreeOf 7 ≤ 0 := by
        rw [hR, zero_mul, zero_add, zero_mul, zero_add]
        refine (degreeOf_add_le _ _ _).trans (max_le (by omega) ?_)
        exact (degreeOf_mul_X_le h7u).trans (by omega)
      omega
    · subst hB₀
      have hfac : R = X u * (A₁ * X 7 + B₁) := by rw [hR]; ring
      rcases hirr.isUnit_or_isUnit hfac with h1 | h2
      · have := degreeOf_eq_zero_of_isUnit h1 u
        rw [degreeOf_X, ite_eq_left rfl] at this
        omega
      · have h0 := degreeOf_eq_zero_of_isUnit h2 7
        rw [hfac, degreeOf_mul_eq (X_ne_zero _) h2.ne_zero, degreeOf_X, ite_eq_right h7u, h0] at h7
        omega
  · have hfac : (A₀ * X 7 + B₀) * (A₀ + A₁ * X u) = R * A₀ := by
      rw [hR]; linear_combination X u * hdet'
    rcases hirr.prime.dvd_or_dvd ⟨A₀, hfac⟩ with hG | hH
    · have hG0 : A₀ * X 7 + B₀ ≠ 0 := by
        intro h0
        have e : A₀ * X 7 = -B₀ := eq_neg_of_add_eq_zero_left h0
        have := congrArg (degreeOf 7) e
        rw [degreeOf_mul_eq hA₀ (X_ne_zero _), degreeOf_X, ite_eq_left rfl, degreeOf_neg, hB₀7]
          at this
        omega
      have hle := degreeOf_le_of_dvd hG hG0 u
      have : (A₀ * X 7 + B₀).degreeOf u ≤ 0 :=
        (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_X_le hu).trans (by omega))
          (by omega))
      omega
    · have hH0 : A₀ + A₁ * X u ≠ 0 := by
        intro h0
        have e : A₁ * X u = -A₀ := eq_neg_of_add_eq_zero_right h0
        by_cases hA₁ : A₁ = 0
        · rw [hA₁, zero_mul, zero_eq_neg] at e
          exact hA₀ e
        · have := congrArg (degreeOf u) e
          rw [degreeOf_mul_eq hA₁ (X_ne_zero _), degreeOf_X, ite_eq_left rfl, degreeOf_neg, hA₀u]
            at this
          omega
      have hle := degreeOf_le_of_dvd hH hH0 7
      have : (A₀ + A₁ * X u).degreeOf 7 ≤ 0 :=
        (degreeOf_add_le _ _ _).trans (max_le (by omega)
          ((degreeOf_mul_X_le h7u).trans (by omega)))
      omega

end Determinant

/-! ## Two-variable supports -/

noncomputable section TwoVar

open Multiaffine (recover)

variable (R : MvPolynomial (Fin 8) K) (u v : Fin 8)

/-- Slope coefficient `α(a, b)` of a polynomial with variables in `{u, v, 7}`. -/
def suppAlpha (a b : K) : K :=
  recover R {7} + recover R {u, 7} * a + recover R {v, 7} * b + recover R {u, v, 7} * a * b

/-- Constant coefficient `β(a, b)` of a polynomial with variables in `{u, v, 7}`. -/
def suppBeta (a b : K) : K :=
  recover R ∅ + recover R {u} * a + recover R {v} * b + recover R {u, v} * a * b

/-- The solved last value `F(a, b) = -β(a, b) / α(a, b)`. -/
def suppSolve (a b : K) : K := -suppBeta R u v a b / suppAlpha R u v a b

/-- The `u`-determinant `D_u(b) = α₀(b) β₁(b) - α₁(b) β₀(b)`, a quadratic in `b`. -/
def detU (b : K) : K :=
  (recover R {7} + recover R {v, 7} * b) * (recover R {u} + recover R {u, v} * b) -
    (recover R {u, 7} + recover R {u, v, 7} * b) * (recover R ∅ + recover R {v} * b)

/-- The polynomial `A₀ = r₇ + r_{v7} X_v`. -/
noncomputable def suppA₀ : MvPolynomial (Fin 8) K := C (recover R {7}) + C (recover R {v, 7}) * X v
/-- The polynomial `A₁ = r_{u7} + r_{uv7} X_v`. -/
noncomputable def suppA₁ : MvPolynomial (Fin 8) K :=
  C (recover R {u, 7}) + C (recover R {u, v, 7}) * X v
/-- The polynomial `B₀ = r_∅ + r_v X_v`. -/
noncomputable def suppB₀ : MvPolynomial (Fin 8) K := C (recover R ∅) + C (recover R {v}) * X v
/-- The polynomial `B₁ = r_u + r_{uv} X_v`. -/
noncomputable def suppB₁ : MvPolynomial (Fin 8) K := C (recover R {u}) + C (recover R {u, v}) * X v

variable {R u v}

private theorem powerset_seven' : ({7} : Finset (Fin 8)).powerset = {∅, {7}} := by decide

/-- **Two-variable normal form**: a multi-affine polynomial with variables in `{u, v, 7}` is
`(A₀ + A₁ X_u) X₇ + (B₀ + B₁ X_u)` with the recovered coefficients. -/
theorem eq_supp_of_vars_subset (hR : PolyMA R) (huv : u ≠ v) (hu7 : u ≠ 7) (hv7 : v ≠ 7)
    (hS : R.vars ⊆ {u, v, 7}) :
    R = (suppA₀ R v + suppA₁ R u v * X u) * X 7 + (suppB₀ R v + suppB₁ R u v * X u) := by
  have e := eq_sum_powerset_of_vars_subset hR hS
  rw [Finset.sum_powerset_insert (by simp [huv, hu7]),
    Finset.sum_powerset_insert (by simp [hv7]),
    Finset.sum_powerset_insert (by simp [hv7]), powerset_seven',
    Finset.sum_pair (by simp), Finset.sum_pair (by simp), Finset.sum_pair (by simp),
    Finset.sum_pair (by simp)] at e
  simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, insert_empty_eq] at e
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, huv, hu7, hv7,
    not_false_eq_true, or_self, Finset.prod_singleton] at e
  rw [suppA₀, suppA₁, suppB₀, suppB₁]
  exact e.trans (by ring)

/-- Evaluation in the two-variable normal form. -/
theorem evalP_eq_supp (hR : PolyMA R) (huv : u ≠ v) (hu7 : u ≠ 7) (hv7 : v ≠ 7)
    (hS : R.vars ⊆ {u, v, 7}) (f : Fin 8 → K) :
    evalP R f = suppAlpha R u v (f u) (f v) * f 7 + suppBeta R u v (f u) (f v) := by
  have e := congrArg (MvPolynomial.eval f) (eq_supp_of_vars_subset hR huv hu7 hv7 hS)
  rw [evalP, e]
  simp only [suppA₀, suppA₁, suppB₀, suppB₁, suppAlpha, suppBeta, map_add, map_mul, eval_C,
    eval_X]
  ring

/-- The slope in the two-variable normal form is `α(f_u, f_v)`. -/
theorem slope_evalP_supp (hR : PolyMA R) (huv : u ≠ v) (hu7 : u ≠ 7) (hv7 : v ≠ 7)
    (hS : R.vars ⊆ {u, v, 7}) (f : Fin 8 → K) :
    slope (evalP R) f = suppAlpha R u v (f u) (f v) := by
  simp only [slope, evalP_eq_supp hR huv hu7 hv7 hS, update_self, update_of_ne hu7,
    update_of_ne hv7]
  ring

/-- The solved value in the two-variable normal form is `F(f_u, f_v)`. -/
theorem solve_evalP_supp (hR : PolyMA R) (huv : u ≠ v) (hu7 : u ≠ 7) (hv7 : v ≠ 7)
    (hS : R.vars ⊆ {u, v, 7}) (f : Fin 8 → K) :
    solve (evalP R) f = suppSolve R u v (f u) (f v) := by
  rw [solve, slope_evalP_supp hR huv hu7 hv7 hS, evalP_eq_supp hR huv hu7 hv7 hS, suppSolve]
  simp only [update_self, update_of_ne hu7, update_of_ne hv7, mul_zero, zero_add]

private theorem degreeOf_affine_eq_zero (a b : K) {w v : Fin 8} (hwv : w ≠ v) :
    (C a + C b * X v : MvPolynomial (Fin 8) K).degreeOf w = 0 :=
  Nat.le_zero.mp ((degreeOf_add_le _ _ _).trans (max_le (by rw [degreeOf_C])
    ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X, ite_eq_right hwv]))))

/-- **Determinants of a two-variable support**: for irreducible multi-affine `R` with
`vars R ⊆ {u, v, 7}`, `deg₇ R = 1` and `u ∈ vars R`, the `u`-determinant has finitely many
roots. -/
theorem det_roots_finite (hR : PolyMA R) (hirr : Irreducible R) (huv : u ≠ v) (hu7 : u ≠ 7)
    (hv7 : v ≠ 7) (hS : R.vars ⊆ {u, v, 7}) (h7 : R.degreeOf 7 = 1) (hu : u ∈ R.vars) :
    {b : K | detU R u v b = 0}.Finite := by
  have hvu : v ≠ u := fun h ↦ huv h.symm
  have h7v : (7 : Fin 8) ≠ v := fun h ↦ hv7 h.symm
  have hdet := det_ne_zero_of_irreducible hu7 (degreeOf_affine_eq_zero _ _ huv)
    (degreeOf_affine_eq_zero _ _ huv) (degreeOf_affine_eq_zero _ _ huv)
    (degreeOf_affine_eq_zero _ _ h7v) (degreeOf_affine_eq_zero _ _ h7v)
    (degreeOf_affine_eq_zero _ _ h7v) (degreeOf_affine_eq_zero _ _ h7v)
    (eq_supp_of_vars_subset hR huv hu7 hv7 hS) hirr h7 hu
  obtain ⟨p, hp_def⟩ : ∃ p : Polynomial K, p =
      (Polynomial.C (recover R {7}) + Polynomial.C (recover R {v, 7}) * Polynomial.X) *
          (Polynomial.C (recover R {u}) + Polynomial.C (recover R {u, v}) * Polynomial.X) -
        (Polynomial.C (recover R {u, 7}) + Polynomial.C (recover R {u, v, 7}) * Polynomial.X) *
          (Polynomial.C (recover R ∅) + Polynomial.C (recover R {v}) * Polynomial.X) :=
    ⟨_, rfl⟩
  have hp : p ≠ 0 := by
    intro hp0
    apply hdet
    have : suppA₀ R v * suppB₁ R u v - suppA₁ R u v * suppB₀ R v =
        Polynomial.aeval (X v : MvPolynomial (Fin 8) K) p := by
      rw [hp_def]
      simp only [suppA₀, suppA₁, suppB₀, suppB₁, map_sub, map_mul, map_add, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    exact this.trans (by rw [hp0, map_zero])
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun b hb ↦ ?_
  simp only [Set.mem_ofPred_eq, detU] at hb
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp_def, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  exact hb

/-- **Möbius difference identity**: where both slopes are nonzero,
`F(a, b) - F(a', b) = (a' - a) D_u(b) / (α(a, b) α(a', b))`. -/
theorem solve_sub_solve {a a' b : K} (h : suppAlpha R u v a b ≠ 0)
    (h' : suppAlpha R u v a' b ≠ 0) :
    suppSolve R u v a b - suppSolve R u v a' b =
      (a' - a) * detU R u v b / (suppAlpha R u v a b * suppAlpha R u v a' b) := by
  rw [eq_div_iff (mul_ne_zero h h'), suppSolve, suppSolve, div_sub_div _ _ h h',
    div_mul_cancel₀ _ (mul_ne_zero h h')]
  simp only [suppAlpha, suppBeta, detU]
  ring

/-- **Injectivity in the first argument** at a non-root of `D_u`. -/
theorem suppSolve_inj_left {a a' b : K} (hD : detU R u v b ≠ 0) (h : suppAlpha R u v a b ≠ 0)
    (h' : suppAlpha R u v a' b ≠ 0) (he : suppSolve R u v a b = suppSolve R u v a' b) :
    a = a' := by
  have := solve_sub_solve h h'
  rw [he, sub_self, eq_comm, div_eq_zero_iff] at this
  rcases this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact (sub_eq_zero.mp h2).symm
    · exact absurd h2 hD
  · exact absurd h1 (mul_ne_zero h h')

omit [Field K] in
private theorem pair_comm' {a b : Fin 8} : ({a, b, 7} : Finset (Fin 8)) = {b, a, 7} :=
  Finset.insert_comm _ _ _

/-- Swapping the two variables swaps the arguments of `α`. -/
theorem suppAlpha_swap (a b : K) : suppAlpha R v u b a = suppAlpha R u v a b := by
  simp only [suppAlpha, pair_comm' (a := v)]
  ring

/-- Swapping the two variables swaps the arguments of `F`. -/
theorem suppSolve_swap (a b : K) : suppSolve R v u b a = suppSolve R u v a b := by
  simp only [suppSolve, suppAlpha_swap, suppBeta, Finset.pair_comm v u]
  congr 2
  ring

/-- **Injectivity in the second argument** at a non-root of `D_v` (the determinant of the
swapped pair). -/
theorem suppSolve_inj_right {a b b' : K} (hD : detU R v u a ≠ 0) (h : suppAlpha R u v a b ≠ 0)
    (h' : suppAlpha R u v a b' ≠ 0) (he : suppSolve R u v a b = suppSolve R u v a b') :
    b = b' := by
  rw [← suppAlpha_swap] at h h'
  rw [← suppSolve_swap, ← suppSolve_swap (u := u)] at he
  exact suppSolve_inj_left hD h h' he

end TwoVar

/-! ## Regularity along a coordinate line -/

section Line

/-- A polynomial nonzero at `z` vanishes at only finitely many points of a coordinate line
through `z`. Project-local (restriction to a univariate polynomial). -/
theorem eval_update_zeros_finite {g : MvPolynomial (Fin 11) K} {z : Fin 11 → K}
    (hz : MvPolynomial.eval z g ≠ 0) (k : Fin 11) :
    {s : K | MvPolynomial.eval (update z k s) g = 0}.Finite := by
  set p : Polynomial K := MvPolynomial.eval₂ Polynomial.C
    (fun j ↦ if j = k then Polynomial.X else Polynomial.C (z j)) g with hp
  have hev : ∀ s, p.eval s = MvPolynomial.eval (update z k s) g := by
    intro s
    rw [hp, MvPolynomial.polynomial_eval_eval₂]
    have h1 : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id K := by
      ext; simp
    have h2 : (fun j ↦ Polynomial.eval s (if j = k then Polynomial.X else Polynomial.C (z j))) =
        update z k s := by
      funext j; by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    rw [h1, h2]
    rfl
  have hp0 : p ≠ 0 := by
    intro h0
    apply hz
    have := hev (z k)
    rw [h0, update_eq_self, Polynomial.eval_zero] at this
    exact this.symm
  refine (Polynomial.finite_setOfPred_isRoot hp0).subset fun s hs ↦ ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hev] at hs ⊢
  exact hs

/-- **Regularity along a coordinate line**: for multi-affine `Q` and an eight-slope regular
datum `initialOfCoords z`, changing one coordinate leaves the datum regular except for
finitely many values. -/
theorem regular_update_cofinite {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {z : Fin 11 → K}
    (hz : (initialOfCoords z).EightSlopeRegular Q) (k : Fin 11) :
    {s : K | ¬ (initialOfCoords (update z k s)).EightSlopeRegular Q}.Finite := by
  refine (eval_update_zeros_finite ((eval_regPoly_ne_zero_iff hQ z).mpr hz) k).subset
    fun s hs ↦ ?_
  simp only [Set.mem_ofPred_eq] at hs ⊢
  by_contra h
  exact hs ((eval_regPoly_ne_zero_iff hQ _).mp h)

/-- Over an infinite field, a regular datum can be moved along a coordinate line to a regular
datum avoiding any finite set of values. -/
theorem exists_update_regular [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    {z : Fin 11 → K} (hz : (initialOfCoords z).EightSlopeRegular Q) (k : Fin 11) {S : Set K}
    (hS : S.Finite) : ∃ s ∉ S, (initialOfCoords (update z k s)).EightSlopeRegular Q := by
  obtain ⟨s, hs⟩ := ((regular_update_cofinite hQ hz k).union hS).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hs
  exact ⟨s, hs.2, hs.1⟩

/-- Over an infinite field, the regular values along a coordinate line through a regular datum
form an infinite set. -/
theorem infinite_update_regular [Infinite K] {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    {z : Fin 11 → K} (hz : (initialOfCoords z).EightSlopeRegular Q) (k : Fin 11) :
    {s : K | (initialOfCoords (update z k s)).EightSlopeRegular Q}.Infinite := by
  have := (regular_update_cofinite hQ hz k).infinite_compl
  simpa [Set.compl_def] using this

end Line

/-! ## Splitting off one variable -/

noncomputable section Split

open Multiaffine (recover)

variable (R : MvPolynomial (Fin 8) K) (t : Fin 8)

/-- `A₀ = ∑_{s ⊆ rest} r_{s ∪ {7}} X^s`, the `X₇`-coefficient free of `X_t` (`rest` = all
vertices except `t, 7`). -/
def splitA₀ : MvPolynomial (Fin 8) K :=
  ∑ s ∈ ((Finset.univ.erase t).erase 7).powerset, C (recover R (insert 7 s)) * ∏ v ∈ s, X v

/-- `A₁ = ∑_{s ⊆ rest} r_{s ∪ {t, 7}} X^s`, the `X_t X₇`-coefficient. -/
def splitA₁ : MvPolynomial (Fin 8) K :=
  ∑ s ∈ ((Finset.univ.erase t).erase 7).powerset,
    C (recover R (insert t (insert 7 s))) * ∏ v ∈ s, X v

/-- `B₀ = ∑_{s ⊆ rest} r_s X^s`, the part free of `X_t` and `X₇`. -/
def splitB₀ : MvPolynomial (Fin 8) K :=
  ∑ s ∈ ((Finset.univ.erase t).erase 7).powerset, C (recover R s) * ∏ v ∈ s, X v

/-- `B₁ = ∑_{s ⊆ rest} r_{s ∪ {t}} X^s`, the `X_t`-coefficient free of `X₇`. -/
def splitB₁ : MvPolynomial (Fin 8) K :=
  ∑ s ∈ ((Finset.univ.erase t).erase 7).powerset, C (recover R (insert t s)) * ∏ v ∈ s, X v

variable {R t}

private theorem sum_mul_prod_insert {U : Finset (Fin 8)} {a : Fin 8} (ha : a ∉ U)
    (c : Finset (Fin 8) → K) :
    ∑ s ∈ U.powerset, C (c s) * ∏ v ∈ insert a s, (X v : MvPolynomial (Fin 8) K) =
      (∑ s ∈ U.powerset, C (c s) * ∏ v ∈ s, X v) * X a := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_insert fun h ↦ ha (Finset.mem_powerset.mp hs h)]
  ring

/-- **One-variable split**: a multi-affine `R` is `(A₀ + A₁ X_t) X₇ + (B₀ + B₁ X_t)`. -/
theorem eq_split (hR : PolyMA R) (ht : t ≠ 7) :
    R = (splitA₀ R t + splitA₁ R t * X t) * X 7 + (splitB₀ R t + splitB₁ R t * X t) := by
  set U := (Finset.univ.erase t).erase 7 with hU_def
  have hU : (Finset.univ : Finset (Fin 8)) = insert t (insert 7 U) := by
    ext v
    by_cases hv : v = t <;> by_cases hv7 : v = 7 <;> simp [hU_def, hv, hv7]
  have h7 : (7 : Fin 8) ∉ U := by simp [hU_def]
  have htU : t ∉ U := by simp [hU_def]
  have ht' : t ∉ insert 7 U := by simp [hU_def, ht]
  have e := eq_sum_powerset_of_vars_subset hR (Finset.subset_univ R.vars)
  rw [hU, Finset.sum_powerset_insert ht', Finset.sum_powerset_insert h7,
    Finset.sum_powerset_insert h7] at e
  rw [sum_mul_prod_insert h7, sum_mul_prod_insert htU] at e
  have s3 : ∑ s ∈ U.powerset, C (recover R (insert t (insert 7 s))) *
      ∏ v ∈ insert t (insert 7 s), (X v : MvPolynomial (Fin 8) K) = splitA₁ R t * X t * X 7 := by
    rw [splitA₁, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs7 : (7 : Fin 8) ∉ s := fun h ↦ h7 (Finset.mem_powerset.mp hs h)
    have hst : t ∉ insert 7 s := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨ht, fun h ↦ htU (Finset.mem_powerset.mp hs h)⟩
    rw [Finset.prod_insert hst, Finset.prod_insert hs7]
    ring
  rw [s3] at e
  rw [splitA₀, splitB₀, splitB₁]
  exact e.trans (by ring)

private theorem subset_vars_of_recover_ne_zero {s : Finset (Fin 8)} (h : recover R s ≠ 0) :
    s ⊆ R.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support]
  exact ⟨_, mem_support_iff.mpr h, by rw [Multiaffine.squarefreeExponent_support]; exact hi⟩

private theorem vars_sum_prod_subset {U V : Finset (Fin 8)} (c : Finset (Fin 8) → K)
    (h : ∀ s ∈ U.powerset, c s ≠ 0 → s ⊆ V) :
    (∑ s ∈ U.powerset, C (c s) * ∏ v ∈ s, (X v : MvPolynomial (Fin 8) K)).vars ⊆ V := by
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun s hs ↦ ?_)
  by_cases hc : c s = 0
  · simp [hc]
  · refine (vars_mul _ _).trans (Finset.union_subset (by simp) ((vars_prod _).trans ?_))
    refine Finset.biUnion_subset.mpr fun v hv ↦ ?_
    rw [vars_X]
    exact Finset.singleton_subset_iff.mpr (h s hs hc hv)

/-- **Variables of the split coefficients**: each of `A₀, A₁, B₀, B₁` only uses variables of
`R` other than `t` and `7`. -/
theorem vars_split_subset :
    (splitA₀ R t).vars ⊆ (R.vars.erase t).erase 7 ∧ (splitA₁ R t).vars ⊆ (R.vars.erase t).erase 7 ∧
      (splitB₀ R t).vars ⊆ (R.vars.erase t).erase 7 ∧
      (splitB₁ R t).vars ⊆ (R.vars.erase t).erase 7 := by
  have key : ∀ s' : Finset (Fin 8) → Finset (Fin 8), (∀ s, s ⊆ s' s) →
      (∑ s ∈ ((Finset.univ.erase t).erase 7).powerset, C (recover R (s' s)) *
        ∏ v ∈ s, (X v : MvPolynomial (Fin 8) K)).vars ⊆ (R.vars.erase t).erase 7 := by
    intro s' hs'
    refine vars_sum_prod_subset _ fun s hs hc v hv ↦ ?_
    have hU := Finset.mem_powerset.mp hs hv
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hU
    simp only [Finset.mem_erase]
    exact ⟨hU.1, hU.2, subset_vars_of_recover_ne_zero hc (hs' s hv)⟩
  exact ⟨key _ fun s ↦ Finset.subset_insert _ _,
    key _ fun s ↦ (Finset.subset_insert _ _).trans (Finset.subset_insert _ _),
    key _ fun s ↦ subset_rfl, key _ fun s ↦ Finset.subset_insert _ _⟩

private theorem degreeOf_eq_zero_of_not_mem_vars {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

/-- **Degrees of the split coefficients**: `A₀, A₁, B₀, B₁` have degree `0` in `X_t` and in
`X₇`. -/
theorem degreeOf_split {w : Fin 8} (hw : w = t ∨ w = 7) :
    (splitA₀ R t).degreeOf w = 0 ∧ (splitA₁ R t).degreeOf w = 0 ∧
      (splitB₀ R t).degreeOf w = 0 ∧ (splitB₁ R t).degreeOf w = 0 := by
  have hw' : w ∉ (R.vars.erase t).erase 7 := by
    rcases hw with rfl | rfl <;> simp
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := t)
  exact ⟨degreeOf_eq_zero_of_not_mem_vars fun h ↦ hw' (h1 h),
    degreeOf_eq_zero_of_not_mem_vars fun h ↦ hw' (h2 h),
    degreeOf_eq_zero_of_not_mem_vars fun h ↦ hw' (h3 h),
    degreeOf_eq_zero_of_not_mem_vars fun h ↦ hw' (h4 h)⟩

/-- **Face values read only the support**: `evalP P f` depends only on `f` at the variables
of `P`. Project-local (from `MvPolynomial.eval₂_congr`). -/
theorem evalP_congr_vars {P : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ v ∈ P.vars, f v = g v) : evalP P f = evalP P g := by
  have key : ∀ {i : Fin 8} {c : Fin 8 →₀ ℕ}, i ∈ c.support → P.coeff c ≠ 0 → f i = g i :=
    fun {i} {c} hi hc ↦ h i (by
      rw [mem_vars_iff_mem_support]
      exact ⟨c, mem_support_iff.mpr hc, hi⟩)
  exact MvPolynomial.eval₂_congr (p := P) (f := RingHom.id K) f g key

private theorem update_seven_congr {P : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ v ∈ P.vars, v ≠ 7 → f v = g v) (y : K) : evalP P (update f 7 y) = evalP P (update g 7 y) := by
  refine evalP_congr_vars fun v hv ↦ ?_
  by_cases hv7 : v = 7
  · subst hv7; simp
  · rw [update_of_ne hv7, update_of_ne hv7]
    exact h v hv hv7

/-- The slope of `evalP P` at a face depends only on its entries at variables of `P` other
than `7`. -/
theorem slope_congr_vars {P : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ v ∈ P.vars, v ≠ 7 → f v = g v) : slope (evalP P) f = slope (evalP P) g := by
  rw [slope, slope, update_seven_congr h, update_seven_congr h]

/-- The solved value of `evalP P` at a face depends only on its entries at variables of `P`
other than `7`. -/
theorem solve_congr_vars {P : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ v ∈ P.vars, v ≠ 7 → f v = g v) : solve (evalP P) f = solve (evalP P) g := by
  rw [solve, solve, slope_congr_vars h, update_seven_congr h]

private theorem eval_update_update_of_split {P : MvPolynomial (Fin 8) K}
    (hP : P.vars ⊆ (R.vars.erase t).erase 7) (f : Fin 8 → K) (s y : K) :
    eval (update (update f t s) 7 y) P = eval f P := by
  refine evalP_congr_vars (P := P) fun v hv ↦ ?_
  have hv' := hP hv
  simp only [Finset.mem_erase] at hv'
  rw [update_of_ne hv'.1, update_of_ne hv'.2.1]

private theorem evalP_update_split (hR : PolyMA R) (ht : t ≠ 7) (f : Fin 8 → K) (s y : K) :
    evalP R (update (update f t s) 7 y) =
      (eval f (splitA₀ R t) + eval f (splitA₁ R t) * s) * y +
        (eval f (splitB₀ R t) + eval f (splitB₁ R t) * s) := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := t)
  conv_lhs => rw [evalP, eq_split hR ht]
  simp only [map_add, map_mul, eval_X, eval_update_update_of_split h1,
    eval_update_update_of_split h2, eval_update_update_of_split h3,
    eval_update_update_of_split h4, update_self, update_of_ne ht]

/-- The slope along the `t`-line in split form: `α = A₀(f) + A₁(f) s`. -/
theorem slope_update_split (hR : PolyMA R) (ht : t ≠ 7) (f : Fin 8 → K) (s : K) :
    slope (evalP R) (update f t s) = eval f (splitA₀ R t) + eval f (splitA₁ R t) * s := by
  rw [slope, evalP_update_split hR ht, evalP_update_split hR ht]
  ring

/-- The solved value along the `t`-line in split form: `F = -(B₀ + B₁ s) / (A₀ + A₁ s)`. -/
theorem solve_update_split (hR : PolyMA R) (ht : t ≠ 7) (f : Fin 8 → K) (s : K) :
    solve (evalP R) (update f t s) =
      -(eval f (splitB₀ R t) + eval f (splitB₁ R t) * s) /
        (eval f (splitA₀ R t) + eval f (splitA₁ R t) * s) := by
  rw [solve, slope_update_split hR ht, evalP_update_split hR ht]
  ring

/-- **General Möbius difference**: along the `t`-line, where both slopes are nonzero,
`F(s) - F(s') = (s' - s) D(f) / (α(s) α(s'))` with `D = A₀ B₁ - A₁ B₀`. -/
theorem solve_sub_solve_split (hR : PolyMA R) (ht : t ≠ 7) (f : Fin 8 → K) {s s' : K}
    (h : slope (evalP R) (update f t s) ≠ 0) (h' : slope (evalP R) (update f t s') ≠ 0) :
    solve (evalP R) (update f t s) - solve (evalP R) (update f t s') =
      (s' - s) * eval f (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t) /
        (slope (evalP R) (update f t s) * slope (evalP R) (update f t s')) := by
  simp only [slope_update_split hR ht] at h h' ⊢
  rw [solve_update_split hR ht, solve_update_split hR ht, eq_div_iff (mul_ne_zero h h'),
    div_sub_div _ _ h h', div_mul_cancel₀ _ (mul_ne_zero h h')]
  simp only [map_sub, map_mul]
  ring

/-- **Injectivity along the `t`-line** at a face where `D = A₀ B₁ - A₁ B₀` does not vanish. -/
theorem solve_update_split_inj (hR : PolyMA R) (ht : t ≠ 7) {f : Fin 8 → K} {s s' : K}
    (hD : eval f (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t) ≠ 0)
    (h : slope (evalP R) (update f t s) ≠ 0) (h' : slope (evalP R) (update f t s') ≠ 0)
    (he : solve (evalP R) (update f t s) = solve (evalP R) (update f t s')) : s = s' := by
  have := solve_sub_solve_split hR ht f h h'
  rw [he, sub_self, eq_comm, div_eq_zero_iff] at this
  rcases this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact (sub_eq_zero.mp h2).symm
    · exact absurd h2 hD
  · exact absurd h1 (mul_ne_zero h h')

end Split

/-! ## The excluded supports -/

section Excluded

variable {R : MvPolynomial (Fin 8) K}

private theorem degreeOf_seven_of_mem (hR : PolyMA R) (h : (7 : Fin 8) ∈ R.vars) :
    R.degreeOf 7 = 1 := by
  have := hR 7
  have := mem_vars_iff_degreeOf_ne_zero.mp h
  omega

/-- **Support `{1, 4, 7}` is excluded**: over an infinite field, no irreducible multi-affine
`R` with `vars R = {1, 4, 7}` has generic agreement. One excluded support; not the support
statement, not an N2 classification. -/
theorem not_genericAgree_vars_147 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = {1, 4, 7}) : ¬ GenericAgree (evalP R) := by
  intro h
  have hQ := multiAffine_evalP hR
  have h7 : R.degreeOf 7 = 1 := degreeOf_seven_of_mem hR (by rw [hv]; simp)
  have hS : R.vars ⊆ {1, 4, 7} := hv.le
  have hS' : R.vars ⊆ {4, 1, 7} := by rw [hv]; decide
  have hD1 := det_roots_finite (u := 1) (v := 4) hR hirr (by decide) (by decide) (by decide) hS h7
    (by rw [hv]; simp)
  have hD4 := det_roots_finite (u := 4) (v := 1) hR hirr (by decide) (by decide) (by decide) hS'
    h7 (by rw [hv]; simp)
  have hsl := slope_evalP_supp (u := 1) (v := 4) hR (by decide) (by decide) (by decide) hS
  have hso := solve_evalP_supp (u := 1) (v := 4) hR (by decide) (by decide) (by decide) hS
  -- Step 1: at every regular datum, `D₁(A) = 0`, `A = F(x₁, x₁₂)`.
  have step1 : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      detU R 1 4 (suppSolve R 1 4 (z 1) (z 5)) = 0 := by
    intro z hz
    by_contra hD
    obtain ⟨s, hs, hzs⟩ := exists_update_regular hQ hz 6 (Set.finite_singleton (z 6))
    have ha := (agree_of_genericAgree hQ h _ hz).2.1
    have ha' := (agree_of_genericAgree hQ h _ hzs).2.1
    have hr := hz.2.2.2.2.2.2.1
    have hr' := hzs.2.2.2.2.2.2.1
    simp only [Initial.top₁, Initial.top₃, Initial.faceUpper₁, Initial.faceUpper₃,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, hso, hsl, face,
      initialOfCoords] at ha ha' hr hr'
    simp at ha ha' hr hr' hs
    exact hs (suppSolve_inj_left hD hr hr' (ha.symm.trans ha')).symm
  -- Step 2: a regular datum with `D₄(x₁) ≠ 0`.
  obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
  obtain ⟨z₀, hz₀⟩ := initialOfCoords_surjective (Initial.ofCube a)
  rw [← hz₀] at ha
  obtain ⟨t, ht, hzt⟩ := exists_update_regular hQ ha 1 hD4
  -- Step 3: varying `x₁₂` gives infinitely many roots of `D₁`.
  apply infinite_update_regular hQ hzt 5
  refine Set.Finite.of_finite_image (f := fun s ↦ suppSolve R 1 4 t s) (hD1.subset ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩
    have := step1 _ hs
    simpa using this
  · intro s hs s' hs' he
    have hr := hs.1
    have hr' := hs'.1
    simp only [Initial.faceLower₁₂₃, hsl, face, initialOfCoords] at hr hr'
    simp at hr hr' ht
    exact suppSolve_inj_right ht hr hr' he

/-- **Support `{4, 5, 7}` is excluded**: over an infinite field, no irreducible multi-affine
`R` with `vars R = {4, 5, 7}` has generic agreement. One excluded support; not the support
statement, not an N2 classification. -/
theorem not_genericAgree_vars_457 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = {4, 5, 7}) : ¬ GenericAgree (evalP R) := by
  intro h
  have hQ := multiAffine_evalP hR
  have h7 : R.degreeOf 7 = 1 := degreeOf_seven_of_mem hR (by rw [hv]; simp)
  have hS : R.vars ⊆ {4, 5, 7} := hv.le
  have hS' : R.vars ⊆ {5, 4, 7} := by rw [hv]; decide
  have hD4 := det_roots_finite (u := 4) (v := 5) hR hirr (by decide) (by decide) (by decide) hS h7
    (by rw [hv]; simp)
  have hD5 := det_roots_finite (u := 5) (v := 4) hR hirr (by decide) (by decide) (by decide) hS'
    h7 (by rw [hv]; simp)
  have hsl := slope_evalP_supp (u := 4) (v := 5) hR (by decide) (by decide) (by decide) hS
  have hso := solve_evalP_supp (u := 4) (v := 5) hR (by decide) (by decide) (by decide) hS
  -- At a regular datum with `D₅(x₁₂₃) ≠ 0` and `D₄(x₁₄) ≠ 0`, agreement forces `x₁₂ = x₁₃`.
  have key : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      detU R 5 4 (suppSolve R 4 5 (z 5) (z 6)) ≠ 0 → detU R 4 5 (z 7) ≠ 0 → z 5 = z 6 := by
    intro z hz hD5z hD4z
    have ha := (agree_of_genericAgree hQ h _ hz).2.1
    have hl2 := hz.2.1
    have hl3 := hz.2.2.1
    have hu1 := hz.2.2.2.2.1
    have hu3 := hz.2.2.2.2.2.2.1
    simp only [Initial.top₁, Initial.top₃, Initial.faceUpper₁, Initial.faceUpper₃,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, hso, hsl, face,
      initialOfCoords] at ha hl2 hl3 hu1 hu3
    simp at ha hl2 hl3 hu1 hu3
    exact suppSolve_inj_left hD4z hl2 hl3 (suppSolve_inj_right hD5z hu1 hu3 ha)
  -- A regular datum with `x₁₂ ≠ x₁₃`, `D₅(x₁₂) ≠ 0`, `D₄(x₁₄) ≠ 0`, `D₅(F(x₁₂, x₁₃)) ≠ 0`.
  obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
  obtain ⟨z₀, hz₀⟩ := initialOfCoords_surjective (Initial.ofCube a)
  rw [← hz₀] at ha
  obtain ⟨t₁, ht₁, hz₁⟩ := exists_update_regular hQ ha 5 hD5
  obtain ⟨t₂, ht₂, hz₂⟩ := exists_update_regular hQ hz₁ 7 hD4
  set z₂ := update (update z₀ 5 t₁) 7 t₂ with hz₂_def
  have hB : {s | suppAlpha R 4 5 t₁ s ≠ 0 ∧ detU R 5 4 (suppSolve R 4 5 t₁ s) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun s ↦ suppSolve R 4 5 t₁ s) (hD5.subset ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact hs.2
    · intro s hs s' hs' he
      exact suppSolve_inj_right ht₁ hs.1 hs'.1 he
  obtain ⟨t₃, ht₃, hz₃⟩ := exists_update_regular hQ hz₂ 6 ((Set.finite_singleton t₁).union hB)
  have h56 := key _ hz₃
  have hl1 := hz₃.1
  simp only [Initial.faceLower₁₂₃, hsl, face, initialOfCoords] at hl1
  simp [hz₂_def] at hl1 h56 ht₃ ht₂
  exact ht₃.1 (h56 (fun h0 ↦ ht₃.2 hl1 h0) ht₂).symm

/-- **Support `{4, 6, 7}` is excluded**: over an infinite field, no irreducible multi-affine
`R` with `vars R = {4, 6, 7}` has generic agreement. One excluded support; not the support
statement, not an N2 classification. -/
theorem not_genericAgree_vars_467 [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = {4, 6, 7}) : ¬ GenericAgree (evalP R) := by
  intro h
  have hQ := multiAffine_evalP hR
  have h7 : R.degreeOf 7 = 1 := degreeOf_seven_of_mem hR (by rw [hv]; simp)
  have hS : R.vars ⊆ {4, 6, 7} := hv.le
  have hS' : R.vars ⊆ {6, 4, 7} := by rw [hv]; decide
  have hD4 := det_roots_finite (u := 4) (v := 6) hR hirr (by decide) (by decide) (by decide) hS h7
    (by rw [hv]; simp)
  have hD6 := det_roots_finite (u := 6) (v := 4) hR hirr (by decide) (by decide) (by decide) hS'
    h7 (by rw [hv]; simp)
  have hsl := slope_evalP_supp (u := 4) (v := 6) hR (by decide) (by decide) (by decide) hS
  have hso := solve_evalP_supp (u := 4) (v := 6) hR (by decide) (by decide) (by decide) hS
  -- Step 1: at every regular datum with `D₄(x₃₄) ≠ 0`, `D₆(w₁) = 0`, `w₁ = F(x₁₂, x₂₃)`.
  have step1 : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) → detU R 4 6 (z 10) ≠ 0 →
      detU R 6 4 (suppSolve R 4 6 (z 5) (z 8)) = 0 := by
    intro z hz hD4z
    by_contra hD
    obtain ⟨s, hs, hzs⟩ := exists_update_regular hQ hz 6 (Set.finite_singleton (z 6))
    have ha := (agree_of_genericAgree hQ h _ hz).1
    have ha' := (agree_of_genericAgree hQ h _ hzs).1
    have hl := hz.2.2.1
    have hl' := hzs.2.2.1
    have hr := hz.2.2.2.2.1
    have hr' := hzs.2.2.2.2.1
    simp only [Initial.top₁, Initial.top₂, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, hso, hsl, face,
      initialOfCoords] at ha ha' hl hl' hr hr'
    simp at ha ha' hl hl' hr hr' hs
    exact hs (suppSolve_inj_left hD4z hl hl'
      (suppSolve_inj_right hD hr hr' (ha.trans ha'.symm))).symm
  -- Step 2: a regular datum with `D₄(x₂₃) ≠ 0` and `D₄(x₃₄) ≠ 0`.
  obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
  obtain ⟨z₀, hz₀⟩ := initialOfCoords_surjective (Initial.ofCube a)
  rw [← hz₀] at ha
  obtain ⟨t₁, ht₁, hz₁⟩ := exists_update_regular hQ ha 8 hD4
  obtain ⟨t₂, ht₂, hz₂⟩ := exists_update_regular hQ hz₁ 10 hD4
  -- Step 3: varying `x₁₂` gives infinitely many roots of `D₆`.
  apply infinite_update_regular hQ hz₂ 5
  refine Set.Finite.of_finite_image (f := fun s ↦ suppSolve R 4 6 s t₁) (hD6.subset ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩
    have := step1 _ hs (by simpa using ht₂)
    simpa using this
  · intro s hs s' hs' he
    have hr := hs.1
    have hr' := hs'.1
    simp only [Initial.faceLower₁₂₃, hsl, face, initialOfCoords] at hr hr'
    simp at hr hr' ht₁
    exact suppSolve_inj_left ht₁ hr hr' he

end Excluded

/-! ## Cover rule (b): `1 ∈ vars R → 4 ∈ vars R` -/

section CoverRule

private theorem eval_update_zeros_finite' {σ : Type*} [DecidableEq σ] {g : MvPolynomial σ K}
    {z : σ → K} (hz : MvPolynomial.eval z g ≠ 0) (k : σ) :
    {s : K | MvPolynomial.eval (update z k s) g = 0}.Finite := by
  set p : Polynomial K := MvPolynomial.eval₂ Polynomial.C
    (fun j ↦ if j = k then Polynomial.X else Polynomial.C (z j)) g with hp
  have hev : ∀ s, p.eval s = MvPolynomial.eval (update z k s) g := by
    intro s
    rw [hp, MvPolynomial.polynomial_eval_eval₂]
    have h1 : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id K := by
      ext; simp
    have h2 : (fun j ↦ Polynomial.eval s (if j = k then Polynomial.X else Polynomial.C (z j))) =
        update z k s := by
      funext j; by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    rw [h1, h2]
    rfl
  have hp0 : p ≠ 0 := by
    intro h0
    apply hz
    have := hev (z k)
    rw [h0, update_eq_self, Polynomial.eval_zero] at this
    exact this.symm
  refine (Polynomial.finite_setOfPred_isRoot hp0).subset fun s hs ↦ ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hev] at hs ⊢
  exact hs

/-- A polynomial vanishing at infinitely many points of a coordinate line vanishes on it. -/
private theorem forall_eval_update_of_infinite {σ : Type*} [DecidableEq σ]
    {g : MvPolynomial σ K} {f : σ → K} {k : σ}
    (h : {s : K | MvPolynomial.eval (update f k s) g = 0}.Infinite) (a : K) :
    MvPolynomial.eval (update f k a) g = 0 := by
  by_contra ha
  apply h
  refine (eval_update_zeros_finite' ha k).subset fun s hs ↦ ?_
  simpa [update_idem] using hs

private theorem forall_eval_update_of_injOn {g : MvPolynomial (Fin 8) K} {f : Fin 8 → K}
    {k : Fin 8} {S : Set K} (hS : S.Infinite) {φ : K → K} (hφ : Set.InjOn φ S)
    (h : ∀ s ∈ S, MvPolynomial.eval (update f k (φ s)) g = 0) (a : K) :
    MvPolynomial.eval (update f k a) g = 0 :=
  forall_eval_update_of_infinite ((hS.image hφ).mono (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)) a

/-- If `D` vanishes at every point whose positions `0, 2, 3` are the coordinates `1, 6, 7` of a
non-root of a nonzero `H`, then `D = 0` (infinite field). -/
private theorem eq_zero_of_forall_good [Infinite K] {D : MvPolynomial (Fin 8) K}
    {H : MvPolynomial (Fin 11) K} (hH : H ≠ 0)
    (h : ∀ z, MvPolynomial.eval z H ≠ 0 → ∀ p : Fin 8 → K, p 0 = z 1 → p 2 = z 6 → p 3 = z 7 →
      MvPolynomial.eval p D = 0) : D = 0 := by
  by_contra hD
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_iff.mpr hD
  set σ : Fin 8 → MvPolynomial (Fin 11) K := fun i ↦
    if i = 0 then X 1 else if i = 2 then X 6 else if i = 3 then X 7 else C (p i) with hσ
  have hev : ∀ z : Fin 11 → K, MvPolynomial.eval z (eval₂ C σ D) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval z (σ i)) D := by
    intro z
    rw [eval_eval₂]
    have h1 : (MvPolynomial.eval z).comp (C : K →+* MvPolynomial (Fin 11) K) = RingHom.id K := by
      ext; simp
    rw [h1]
    rfl
  have hg : eval₂ C σ D ≠ 0 := by
    intro h0
    apply hp
    have := hev (fun j ↦ if j = 1 then p 0 else if j = 6 then p 2 else if j = 7 then p 3 else 0)
    rw [h0, map_zero] at this
    have hpe : (fun i ↦ MvPolynomial.eval (fun j ↦ if j = 1 then p 0 else if j = 6 then p 2 else
        if j = 7 then p 3 else 0) (σ i)) = p := by
      funext i
      fin_cases i <;> simp [hσ]
    rw [hpe] at this
    exact this.symm
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero hH hg)
  rw [map_mul] at hz
  apply right_ne_zero_of_mul hz
  rw [hev]
  exact h z (left_ne_zero_of_mul hz) _ (by simp [hσ]) (by simp [hσ]) (by simp [hσ])

/-- Coordinates of the lower face `124` (position `7` sent to an unused coordinate). -/
private def c₁₂₄ : Fin 8 → Fin 11 := ![0, 1, 2, 4, 5, 7, 9, 3]

/-- Coordinates of the lower face `134` (position `7` sent to an unused coordinate). -/
private def c₁₃₄ : Fin 8 → Fin 11 := ![0, 1, 3, 4, 6, 7, 10, 2]

private theorem c₁₂₄_injective : Injective c₁₂₄ := by decide

private theorem c₁₃₄_injective : Injective c₁₃₄ := by decide

private theorem eval_rename_c₁₂₄ {P : MvPolynomial (Fin 8) K} (hP : (7 : Fin 8) ∉ P.vars)
    (z : Fin 11 → K) :
    MvPolynomial.eval z (rename c₁₂₄ P) = MvPolynomial.eval (initialOfCoords z).faceLower₁₂₄ P := by
  rw [eval_rename]
  refine evalP_congr_vars (P := P) fun v hv ↦ ?_
  fin_cases v
  all_goals first
    | (simp [c₁₂₄, Initial.faceLower₁₂₄, face, initialOfCoords]; done)
    | exact absurd hv hP

private theorem eval_rename_c₁₃₄ {P : MvPolynomial (Fin 8) K} (hP : (7 : Fin 8) ∉ P.vars)
    (z : Fin 11 → K) :
    MvPolynomial.eval z (rename c₁₃₄ P) = MvPolynomial.eval (initialOfCoords z).faceLower₁₃₄ P := by
  rw [eval_rename]
  refine evalP_congr_vars (P := P) fun v hv ↦ ?_
  fin_cases v
  all_goals first
    | (simp [c₁₃₄, Initial.faceLower₁₃₄, face, initialOfCoords]; done)
    | exact absurd hv hP

private theorem rename_ne_zero {f : Fin 8 → Fin 11} (hf : Injective f)
    {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0) : rename f P ≠ 0 := by
  intro h0
  apply hP
  apply rename_injective f hf
  rw [h0, map_zero]

set_option maxHeartbeats 800000 in
/-- **Cover rule (b)**: over an infinite field, if an irreducible multi-affine `R` with generic
agreement has `X₁` among its variables, then it also has `X₄`. One cover rule of the support
ledger; the support statement stays open; not an N2 classification. -/
theorem four_mem_vars_of_one_mem_vars [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h : GenericAgree (evalP R))
    (h1 : (1 : Fin 8) ∈ R.vars) : (4 : Fin 8) ∈ R.vars := by
  by_contra h4
  have hQ := multiAffine_evalP hR
  have h7 := degreeOf_seven_of_genericAgree hR h
  have hdet : ∀ t : Fin 8, t ≠ 7 → t ∈ R.vars →
      splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t ≠ 0 := by
    intro t ht htR
    obtain ⟨a1, a2, a3, -⟩ := degreeOf_split (R := R) (t := t) (w := t) (Or.inl rfl)
    obtain ⟨b1, b2, b3, b4⟩ := degreeOf_split (R := R) (t := t) (w := 7) (Or.inr rfl)
    exact det_ne_zero_of_irreducible ht a1 a2 a3 b1 b2 b3 b4 (eq_split hR ht) hirr h7 htR
  have hvars : ∀ t : Fin 8, ∀ v ∈ (splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t).vars,
      v ≠ t ∧ v ≠ 7 ∧ v ∈ R.vars := by
    intro t v hv
    obtain ⟨a, b, c, d⟩ := vars_split_subset (R := R) (t := t)
    have hsub := (vars_sub_subset (p := splitA₀ R t * splitB₁ R t)
      (q := splitA₁ R t * splitB₀ R t)).trans (Finset.union_subset
        ((vars_mul _ _).trans (Finset.union_subset a d))
        ((vars_mul _ _).trans (Finset.union_subset b c))) hv
    simp only [Finset.mem_erase] at hsub
    exact ⟨hsub.2.1, hsub.1, hsub.2.2⟩
  obtain ⟨D, hD_def⟩ : ∃ D, D = splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1 :=
    ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD_def]; exact hdet 1 (by decide) h1
  have hvarsD : ∀ v ∈ D.vars, v ≠ 1 ∧ v ≠ 7 ∧ v ∈ R.vars := by rw [hD_def]; exact hvars 1
  -- Step 1: at every regular datum, `D` vanishes at the face of `top₁`.
  have step1 : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
      MvPolynomial.eval ((initialOfCoords z).faceUpper₁ (evalP R)) D = 0 := by
    intro z hz
    by_contra hDz
    obtain ⟨s, hs, hzs⟩ := exists_update_regular hQ hz 5 (Set.finite_singleton (z 5))
    set f := (initialOfCoords z).faceUpper₁ (evalP R) with hf
    have hw1 : (initialOfCoords (update z 5 s)).x₁₂₃ (evalP R) =
        (initialOfCoords z).x₁₂₃ (evalP R) := by
      rw [Initial.x₁₂₃, Initial.x₁₂₃]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | (simp [Initial.faceLower₁₂₃, face, initialOfCoords]; done)
        | exact absurd hv h4
    have hw2 : (initialOfCoords (update z 5 s)).x₁₂₄ (evalP R) =
        (initialOfCoords z).x₁₂₄ (evalP R) := by
      rw [Initial.x₁₂₄, Initial.x₁₂₄]
      refine solve_congr_vars fun v hv _ ↦ ?_
      fin_cases v
      all_goals first
        | (simp [Initial.faceLower₁₂₄, face, initialOfCoords]; done)
        | exact absurd hv h4
    have hF1 : (initialOfCoords (update z 5 s)).faceUpper₁ (evalP R) = update f 1 s := by
      simp only [Initial.faceUpper₁, hw1, hw2, hf]
      funext i
      fin_cases i <;> simp [Initial.x₁₃₄, Initial.faceLower₁₃₄, face, initialOfCoords]
    have hT3 : (initialOfCoords (update z 5 s)).top₃ (evalP R) =
        (initialOfCoords z).top₃ (evalP R) := by
      simp only [Initial.top₃, Initial.faceUpper₃, hw1]
      simp [Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        initialOfCoords]
    have hf5 : update f 1 (z 5) = f := by
      rw [update_eq_self_iff]
      simp [hf, Initial.faceUpper₁, face, initialOfCoords]
    have ha := (agree_of_genericAgree hQ h _ hz).2.1
    have ha' := (agree_of_genericAgree hQ h _ hzs).2.1
    have hu : slope (evalP R) (update f 1 (z 5)) ≠ 0 := by rw [hf5]; exact hz.2.2.2.2.1
    have hu' := hzs.2.2.2.2.1
    rw [hF1] at hu'
    have e1 : solve (evalP R) (update f 1 (z 5)) = solve (evalP R) (update f 1 s) := by
      rw [hf5]
      calc solve (evalP R) f = (initialOfCoords z).top₁ (evalP R) := rfl
        _ = (initialOfCoords (update z 5 s)).top₃ (evalP R) := ha.trans hT3.symm
        _ = (initialOfCoords (update z 5 s)).top₁ (evalP R) := ha'.symm
        _ = solve (evalP R) (update f 1 s) := by rw [Initial.top₁, hF1]
    have hDz' : MvPolynomial.eval f
        (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) ≠ 0 := by
      rw [← hD_def]; exact hDz
    exact hs (solve_update_split_inj hR (by decide) hDz' hu hu' e1).symm
  -- Reduction: `D` reads only positions `0, 2, 3, 5, 6` of the `top₁` face.
  have hred : ∀ z (p : Fin 8 → K), p 0 = z 1 → p 2 = z 6 → p 3 = z 7 →
      MvPolynomial.eval p D = MvPolynomial.eval
        (update (update ((initialOfCoords z).faceUpper₁ (evalP R)) 5 (p 5)) 6 (p 6)) D := by
    intro z p hp0 hp2 hp3
    refine evalP_congr_vars (P := D) fun v hv ↦ ?_
    obtain ⟨hv1, hv7, hvR⟩ := hvarsD v hv
    fin_cases v
    all_goals first
      | (simp [Initial.faceUpper₁, face, initialOfCoords, hp0, hp2, hp3]; done)
      | exact absurd rfl hv1
      | exact absurd rfl hv7
      | exact absurd hvR h4
  -- A regular datum exists.
  have hreg0 : regPoly (evalP R) ≠ 0 := by
    obtain ⟨a, ha⟩ := exists_regular_of_genericAgree h
    obtain ⟨z₀, hz₀⟩ := initialOfCoords_surjective (Initial.ofCube a)
    rw [← hz₀, ← eval_regPoly_ne_zero_iff hQ] at ha
    intro h0
    rw [h0, map_zero] at ha
    exact ha rfl
  apply hD0
  by_cases h6 : (6 : Fin 8) ∈ R.vars
  · -- Case `6 ∈ vars R`: move `w₂` by `x₂₄` and `w₃` by `x₃₄`.
    obtain ⟨D₆, hD₆_def⟩ : ∃ D₆, D₆ = splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6 :=
      ⟨_, rfl⟩
    have hD₆ : D₆ ≠ 0 := by rw [hD₆_def]; exact hdet 6 (by decide) h6
    have hD₆7 : (7 : Fin 8) ∉ D₆.vars := by
      rw [hD₆_def]; exact fun h ↦ (hvars 6 7 h).2.1 rfl
    have stepI : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
        MvPolynomial.eval (initialOfCoords z).faceLower₁₂₄ D₆ ≠ 0 → ∀ a,
          MvPolynomial.eval (update ((initialOfCoords z).faceUpper₁ (evalP R)) 5 a) D = 0 := by
      intro z hz hDz
      have hL : ∀ s, (initialOfCoords (update z 9 s)).faceLower₁₂₄ =
          update (initialOfCoords z).faceLower₁₂₄ 6 s := by
        intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
      have hF : ∀ s, (initialOfCoords (update z 9 s)).faceUpper₁ (evalP R) =
          update ((initialOfCoords z).faceUpper₁ (evalP R)) 5
            (solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 6 s)) := by
        intro s
        have hx : (initialOfCoords (update z 9 s)).x₁₂₄ (evalP R) =
            solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 6 s) := by
          rw [Initial.x₁₂₄, hL]
        simp only [Initial.faceUpper₁, hx]
        funext i
        fin_cases i <;> simp [Initial.x₁₂₃, Initial.x₁₃₄, Initial.faceLower₁₂₃,
          Initial.faceLower₁₃₄, face, initialOfCoords]
      refine forall_eval_update_of_injOn (infinite_update_regular hQ hz 9)
        (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ 6 s)) ?_
        fun s hs ↦ ?_
      · intro s hs s' hs' he
        have hr := hs.2.1
        have hr' := hs'.2.1
        rw [hL] at hr hr'
        exact solve_update_split_inj hR (by decide) (by rw [← hD₆_def]; exact hDz) hr hr' he
      · rw [← hF]
        exact step1 _ hs
    have stepII : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
        MvPolynomial.eval (initialOfCoords z).faceLower₁₂₄ D₆ ≠ 0 →
        MvPolynomial.eval (initialOfCoords z).faceLower₁₃₄ D₆ ≠ 0 → ∀ a b,
          MvPolynomial.eval
            (update (update ((initialOfCoords z).faceUpper₁ (evalP R)) 5 a) 6 b) D = 0 := by
      intro z hz hDz hDz' a
      have hL4 : ∀ s, (initialOfCoords (update z 10 s)).faceLower₁₂₄ =
          (initialOfCoords z).faceLower₁₂₄ := by
        intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
      have hL : ∀ s, (initialOfCoords (update z 10 s)).faceLower₁₃₄ =
          update (initialOfCoords z).faceLower₁₃₄ 6 s := by
        intro s; funext i; fin_cases i <;> simp [Initial.faceLower₁₃₄, face, initialOfCoords]
      have hF : ∀ s, (initialOfCoords (update z 10 s)).faceUpper₁ (evalP R) =
          update ((initialOfCoords z).faceUpper₁ (evalP R)) 6
            (solve (evalP R) (update (initialOfCoords z).faceLower₁₃₄ 6 s)) := by
        intro s
        have hx : (initialOfCoords (update z 10 s)).x₁₃₄ (evalP R) =
            solve (evalP R) (update (initialOfCoords z).faceLower₁₃₄ 6 s) := by
          rw [Initial.x₁₃₄, hL]
        have hx' : (initialOfCoords (update z 10 s)).x₁₂₄ (evalP R) =
            (initialOfCoords z).x₁₂₄ (evalP R) := by
          rw [Initial.x₁₂₄, Initial.x₁₂₄, hL4]
        simp only [Initial.faceUpper₁, hx, hx']
        funext i
        fin_cases i <;> simp [Initial.x₁₂₃, Initial.faceLower₁₂₃, face, initialOfCoords]
      refine forall_eval_update_of_injOn (infinite_update_regular hQ hz 10)
        (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₃₄ 6 s)) ?_
        fun s hs ↦ ?_
      · intro s hs s' hs' he
        have hr := hs.2.2.1
        have hr' := hs'.2.2.1
        rw [hL] at hr hr'
        exact solve_update_split_inj hR (by decide) (by rw [← hD₆_def]; exact hDz') hr hr' he
      · have := stepI _ hs (by rw [hL4]; exact hDz) a
        rw [hF, update_comm (by decide : (6 : Fin 8) ≠ 5)] at this
        exact this
    refine eq_zero_of_forall_good (H := regPoly (evalP R) * rename c₁₂₄ D₆ * rename c₁₃₄ D₆)
      (mul_ne_zero (mul_ne_zero hreg0 (rename_ne_zero c₁₂₄_injective hD₆))
        (rename_ne_zero c₁₃₄_injective hD₆)) fun z hz p hp0 hp2 hp3 ↦ ?_
    rw [map_mul, map_mul] at hz
    have hzr := (eval_regPoly_ne_zero_iff hQ z).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
    have hz4 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have hz3 := right_ne_zero_of_mul hz
    rw [eval_rename_c₁₂₄ hD₆7] at hz4
    rw [eval_rename_c₁₃₄ hD₆7] at hz3
    rw [hred z p hp0 hp2 hp3]
    exact stepII z hzr hz4 hz3 _ _
  have h6D : ∀ v ∈ D.vars, v ≠ 6 := fun v hv h ↦ h6 (h ▸ (hvarsD v hv).2.2)
  -- Drop the position-6 update (`6 ∉ vars D`).
  have hdrop6 : ∀ (g : Fin 8 → K) (a b : K),
      MvPolynomial.eval (update (update g 5 a) 6 b) D = MvPolynomial.eval (update g 5 a) D := by
    intro g a b
    refine evalP_congr_vars (P := D) fun v hv ↦ ?_
    rw [update_of_ne (h6D v hv)]
  by_cases h5 : (5 : Fin 8) ∈ R.vars
  · -- Case `6 ∉ vars R`, `5 ∈ vars R`: move `w₂` by an entry `t` of the face `124`.
    have caseB : ∀ (t : Fin 8) (k : Fin 11), t ≠ 7 → t ∈ R.vars →
        (∀ (z : Fin 11 → K) (s : K), (initialOfCoords (update z k s)).faceLower₁₂₄ =
          update (initialOfCoords z).faceLower₁₂₄ t s) →
        (∀ (z : Fin 11 → K) (s : K), ∀ v ∈ D.vars, v ≠ 5 →
          (initialOfCoords (update z k s)).faceUpper₁ (evalP R) v =
            (initialOfCoords z).faceUpper₁ (evalP R) v) → D = 0 := by
      intro t k ht htR hL hface
      obtain ⟨Dt, hDt_def⟩ : ∃ Dt, Dt = splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t :=
        ⟨_, rfl⟩
      have hDt : Dt ≠ 0 := by rw [hDt_def]; exact hdet t ht htR
      have hDt7 : (7 : Fin 8) ∉ Dt.vars := by
        rw [hDt_def]; exact fun h ↦ (hvars t 7 h).2.1 rfl
      have stepI : ∀ z, (initialOfCoords z).EightSlopeRegular (evalP R) →
          MvPolynomial.eval (initialOfCoords z).faceLower₁₂₄ Dt ≠ 0 → ∀ a,
            MvPolynomial.eval (update ((initialOfCoords z).faceUpper₁ (evalP R)) 5 a) D = 0 := by
        intro z hz hDz
        refine forall_eval_update_of_injOn (infinite_update_regular hQ hz k)
          (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₁₂₄ t s)) ?_
          fun s hs ↦ ?_
        · intro s hs s' hs' he
          have hr := hs.2.1
          have hr' := hs'.2.1
          rw [hL] at hr hr'
          exact solve_update_split_inj hR ht (by rw [← hDt_def]; exact hDz) hr hr' he
        · rw [← step1 _ hs]
          refine evalP_congr_vars (P := D) fun v hv ↦ ?_
          by_cases hv5 : v = 5
          · subst hv5
            rw [update_self]
            show _ = (initialOfCoords (update z k s)).x₁₂₄ (evalP R)
            rw [Initial.x₁₂₄, hL]
          · rw [update_of_ne hv5, hface z s v hv hv5]
      refine eq_zero_of_forall_good (H := regPoly (evalP R) * rename c₁₂₄ Dt)
        (mul_ne_zero hreg0 (rename_ne_zero c₁₂₄_injective hDt)) fun z hz p hp0 hp2 hp3 ↦ ?_
      rw [map_mul] at hz
      have hzr := (eval_regPoly_ne_zero_iff hQ z).mp (left_ne_zero_of_mul hz)
      have hz4 := right_ne_zero_of_mul hz
      rw [eval_rename_c₁₂₄ hDt7] at hz4
      rw [hred z p hp0 hp2 hp3, hdrop6]
      exact stepI z hzr hz4 _
    by_cases h0 : (0 : Fin 8) ∈ R.vars
    · refine caseB 0 0 (by decide) h0 ?_ ?_
      · intro z s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
      · intro z s v hv hv5
        obtain ⟨hv1, hv7, hvR⟩ := hvarsD v hv
        have hv6 := h6D v hv
        fin_cases v
        all_goals first
          | (simp [Initial.faceUpper₁, face, initialOfCoords]; done)
          | exact absurd rfl hv1
          | exact absurd rfl hv7
          | exact absurd rfl hv6
          | exact absurd rfl hv5
          | exact absurd hvR h4
    · refine caseB 1 1 (by decide) h1 ?_ ?_
      · intro z s; funext i; fin_cases i <;> simp [Initial.faceLower₁₂₄, face, initialOfCoords]
      · intro z s v hv hv5
        obtain ⟨hv1, hv7, hvR⟩ := hvarsD v hv
        have hv6 := h6D v hv
        fin_cases v
        all_goals first
          | (simp [Initial.faceUpper₁, face, initialOfCoords]; done)
          | exact absurd rfl hv1
          | exact absurd rfl hv7
          | exact absurd rfl hv6
          | exact absurd rfl hv5
          | exact absurd hvR h4
          | exact absurd hvR h0
  · -- Case `5, 6 ∉ vars R`: `D` reads only `x₁, x₁₃, x₁₄`.
    refine eq_zero_of_forall_good hreg0 fun z hz p hp0 hp2 hp3 ↦ ?_
    rw [hred z p hp0 hp2 hp3, hdrop6, ← step1 z ((eval_regPoly_ne_zero_iff hQ z).mp hz)]
    refine evalP_congr_vars (P := D) fun v hv ↦ ?_
    have hv5 : v ≠ 5 := fun h ↦ h5 (h ▸ (hvarsD v hv).2.2)
    rw [update_of_ne hv5]

end CoverRule

end IntegrableSystems.CubeType
