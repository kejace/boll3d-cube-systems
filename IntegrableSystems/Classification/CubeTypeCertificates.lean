module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.MvPolynomial.Funext
public import IntegrableSystems.Classification.CubeTypeTop
public import IntegrableSystems.Classification.PlusClass

/-!
# From polynomial identities to agreement on a nonempty open set

The Singular pipeline for the cube-type classification (`scripts/cas/cube3/`) works with
polynomial consequences of path agreement: after clearing the denominators of the lower
and upper solves, agreement of two paths becomes the vanishing of a cross polynomial
`p * s - r * q` in the initial values. This file supplies the generic algebra that makes
that translation exact, with the regularity condition kept as an explicit nonzero
polynomial `g`:

* `eq_zero_of_eval_eq_zero_on_nonzero_locus`: over an infinite integral domain, a
  polynomial vanishing wherever `g ≠ 0` (with `g ≠ 0`) is zero;
* `exists_eval_ne_zero_iff`: the locus `{g ≠ 0}` is nonempty iff `g ≠ 0`;
* `cross_eq_zero_of_agree_on_nonzero_locus` and `div_eq_div_of_cross_eq_zero`: the two
  directions of the fraction / cross-polynomial correspondence;
* `agree_on_locus_iff_cross_eq_zero`: the resulting equivalence.

The second half makes the bridge concrete for an arbitrary `MultiAffine` cube equation `Q`
over a field `K`, in the eleven variables `MvPolynomial (Fin 11) K` (field order of
`Initial`, via `initialOfCoords`):

* `homog`: Boolean homogenization `∑_S Q(1_S) ∏_{j∈S} n_j ∏_{j∉S} (d_j - n_j)`;
  `homog_one` (Boolean interpolation, `homog Q f 1 = Q f`), `homog_eq_prod_mul`
  (homogeneity in each pair), `eval_homog`;
* `lowerB`, `lowerA`, `upperB`, `upperA`, `regPoly`, `crossPoly` with evaluation identities
  `eval_lowerB`, `eval_lowerA`, `eval_upperB`, `eval_upperA` (upper ones under nonzero lower
  slopes);
* `eval_regPoly_ne_zero_iff`: `eval z regPoly ≠ 0` iff the datum is eight-slope regular;
* `agree_iff_cross_eval`: at such a point, agreement iff `C₁₂ = C₁₃ = C₁₄ = 0` there;
* `genericAgree_iff`: over an infinite field, agreement on a nonempty principal open subset
  of the regular domain (`GenericAgree`) iff `regPoly ≠ 0` and the three cross polynomials
  `crossPoly Q 0 j` (`j = 1, 2, 3`) are zero; `cross_eval_eq_zero_of_genericAgree`
  specializes the identities to every point.

Upper faces are indexed `0 … 3` for directions `1 … 4`, lower faces `0 … 3` for
`123, 124, 134, 234`.

Scope: an exact polynomial criterion for generic agreement only. No statement about which
`Q` satisfy it, nothing in this file certifies any CAS output, and nothing here is a
statement about BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

section Locus

variable {R : Type*} [CommRing R] [IsDomain R] [Infinite R] {σ : Type*}

/-- A polynomial over an infinite domain that vanishes on the principal open set
`{g ≠ 0}` of a nonzero `g` is zero. Project-local: the certificate step for the
cube-type CAS translation. -/
theorem eq_zero_of_eval_eq_zero_on_nonzero_locus {p g : MvPolynomial σ R} (hg : g ≠ 0)
    (h : ∀ x : σ → R, eval x g ≠ 0 → eval x p = 0) : p = 0 := by
  have hpg : p * g = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : eval x g = 0
    · rw [hx, mul_zero]
    · rw [h x hx, zero_mul]
  rcases mul_eq_zero.mp hpg with hp | hg'
  · exact hp
  · exact absurd hg' hg

/-- Over an infinite domain, a polynomial has a non-root iff it is nonzero.
Project-local: nonemptiness of the regular locus in the cube-type certificates. -/
theorem exists_eval_ne_zero_iff {g : MvPolynomial σ R} :
    (∃ x : σ → R, eval x g ≠ 0) ↔ g ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    exact hx (map_zero _)
  · intro hg
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hg
    apply MvPolynomial.funext
    intro x
    rw [hne x, map_zero]

end Locus

section Cross

variable {K : Type*} [Field K] {σ : Type*}

/-- If `p/q = r/s` (with nonzero denominators) on the locus `{g ≠ 0}` of a nonzero `g`
over an infinite field, then the cross polynomial `p * s - r * q` vanishes. Project-local:
the "agreement ⇒ CAS ideal" direction of the cube-type certificate bridge. -/
theorem cross_eq_zero_of_agree_on_nonzero_locus [Infinite K]
    {p q r s g : MvPolynomial σ K} (hg : g ≠ 0)
    (h : ∀ x : σ → K, eval x g ≠ 0 →
      eval x q ≠ 0 ∧ eval x s ≠ 0 ∧ eval x p / eval x q = eval x r / eval x s) :
    p * s - r * q = 0 := by
  apply eq_zero_of_eval_eq_zero_on_nonzero_locus hg
  intro x hx
  obtain ⟨hq, hs, hpr⟩ := h x hx
  rw [div_eq_div_iff hq hs] at hpr
  simp only [map_sub, map_mul]
  rw [hpr, sub_self]

/-- A vanishing cross polynomial `p * s - r * q` gives `p/q = r/s` at every point with
nonzero denominators. Project-local: the "CAS identity ⇒ agreement" direction of the
cube-type certificate bridge. -/
theorem div_eq_div_of_cross_eq_zero {p q r s : MvPolynomial σ K}
    (h : p * s - r * q = 0) {x : σ → K} (hq : eval x q ≠ 0) (hs : eval x s ≠ 0) :
    eval x p / eval x q = eval x r / eval x s := by
  rw [div_eq_div_iff hq hs]
  have := congrArg (eval x) h
  simp only [map_sub, map_mul, map_zero] at this
  exact sub_eq_zero.mp this

/-- Over an infinite field, with `g ≠ 0` and nonzero denominators on `{g ≠ 0}`, agreement
`p/q = r/s` on `{g ≠ 0}` is equivalent to the polynomial identity `p * s - r * q = 0`.
The left side is not vacuous by `exists_eval_ne_zero_iff`. Project-local: the cube-type
certificate bridge. -/
theorem agree_on_locus_iff_cross_eq_zero [Infinite K]
    {p q r s g : MvPolynomial σ K} (hg : g ≠ 0)
    (hden : ∀ x : σ → K, eval x g ≠ 0 → eval x q * eval x s ≠ 0) :
    (∀ x : σ → K, eval x g ≠ 0 → eval x p / eval x q = eval x r / eval x s) ↔
      p * s - r * q = 0 := by
  constructor
  · intro h
    refine cross_eq_zero_of_agree_on_nonzero_locus hg fun x hx => ?_
    obtain ⟨hq, hs⟩ := mul_ne_zero_iff.mp (hden x hx)
    exact ⟨hq, hs, h x hx⟩
  · intro h x hx
    obtain ⟨hq, hs⟩ := mul_ne_zero_iff.mp (hden x hx)
    exact div_eq_div_of_cross_eq_zero h hq hs

end Cross

/-! ## Project-local Mathlib supplement — Boolean homogenization of a cube equation -/

section Homog

open Function

variable {K : Type*} [Field K]

/-- The `0/1` indicator vector of a set of local positions. -/
def boolVec (S : Finset (Fin 8)) : Fin 8 → K := fun j ↦ if j ∈ S then 1 else 0

/-- Boolean homogenization `∑_S Q(1_S) ∏_{j∈S} n_j ∏_{j∉S} (d_j - n_j)` of an eight-argument
function, with values in any commutative `K`-algebra. Project-local: the coefficient
polynomials of the cube-type certificates. -/
def homog {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) : A :=
  ∑ S : Finset (Fin 8), algebraMap K A (Q (boolVec S)) * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))

/-- Replace the coordinates in `T` by the indicator values of `S`. -/
private def rep (T S : Finset (Fin 8)) (f : Fin 8 → K) : Fin 8 → K :=
  fun j ↦ if j ∈ T then (if j ∈ S then 1 else 0) else f j

/-- Interpolation over the coordinates of `T`, by induction on `T`. -/
private theorem interp_aux {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (T : Finset (Fin 8))
    (f : Fin 8 → K) :
    Q f = ∑ S ∈ T.powerset, Q (rep T S f) * ((∏ j ∈ S, f j) * ∏ j ∈ T \ S, (1 - f j)) := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    have : rep ∅ ∅ f = f := by ext j; simp [rep]
    simp [this]
  | @insert a T ha ih =>
    rw [ih f, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
    have hrep : rep T S f = update (rep T S f) a (f a) := by
      rw [eq_comm, update_eq_self_iff]; simp [rep, ha]
    have h0 : update (rep T S f) a 0 = rep (insert a T) S f := by
      ext j; by_cases hj : j = a
      · subst hj; simp [rep, haS]
      · simp [rep, hj]
    have h1 : update (rep T S f) a 1 = rep (insert a T) (insert a S) f := by
      ext j; by_cases hj : j = a
      · subst hj; simp [rep]
      · simp [rep, hj]
    have hd1 : insert a T \ S = insert a (T \ S) := by
      rw [Finset.insert_sdiff_of_notMem _ haS]
    have hd2 : insert a T \ insert a S = T \ S := by
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
    rw [hrep, hQ, h0, h1, hd1, hd2, Finset.prod_insert haS,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_sdiff.mp h).1)]
    ring

/-- **Boolean interpolation**: a multi-affine `Q` equals its homogenization at `d = 1`.
Project-local: the load-bearing step of the certificate evaluation identities. -/
theorem homog_one {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (f : Fin 8 → K) :
    homog Q f 1 = Q f := by
  rw [interp_aux hQ Finset.univ f, homog, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have : rep Finset.univ S f = boolVec S := by ext j; simp [rep, boolVec]
  simp [this, Finset.compl_eq_univ_sdiff]

/-- Scaling every pair `(n_j, d_j)` by `c_j` scales the homogenization by `∏ c_j`.
Project-local: homogeneity of the certificate polynomials. -/
theorem homog_mul {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)
    (c n d : Fin 8 → A) :
    homog Q (fun j ↦ c j * n j) (fun j ↦ c j * d j) = (∏ j, c j) * homog Q n d := by
  rw [homog, homog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∏ j ∈ Sᶜ, (c j * d j - c j * n j) = (∏ j ∈ Sᶜ, c j) * ∏ j ∈ Sᶜ, (d j - n j) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [Finset.prod_mul_distrib, h1, ← Finset.prod_mul_prod_compl S c]
  ring

/-- **Homogeneity in each pair**: with all `d_j ≠ 0`,
`homog Q n d = (∏ d_j) * Q (n / d)`. Project-local: the certificate evaluation step. -/
theorem homog_eq_prod_mul {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (n d : Fin 8 → K)
    (hd : ∀ j, d j ≠ 0) : homog Q n d = (∏ j, d j) * Q (fun j ↦ n j / d j) := by
  have := homog_mul Q d (fun j ↦ n j / d j) 1
  simp only [Pi.one_apply, mul_one, mul_div_cancel₀ _ (hd _)] at this
  rw [this, homog_one hQ]

/-- Homogeneity with the quotient given explicitly: if `n_j = d_j * f_j` and all `d_j ≠ 0`,
then `homog Q n d = (∏ d_j) * Q f`. Project-local: the certificate evaluation step. -/
theorem homog_scaled {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {n d f : Fin 8 → K}
    (hd : ∀ j, d j ≠ 0) (hn : ∀ j, n j = d j * f j) : homog Q n d = (∏ j, d j) * Q f := by
  rw [homog_eq_prod_mul hQ n d hd]
  congr 2
  ext j
  rw [hn, mul_div_cancel_left₀ _ (hd j)]

/-- Evaluation commutes with homogenization. Project-local: the certificate evaluation
identities. -/
theorem eval_homog {σ : Type*} (Q : (Fin 8 → K) → K) (n d : Fin 8 → MvPolynomial σ K)
    (z : σ → K) :
    eval z (homog Q n d) = homog Q (fun j ↦ eval z (n j)) (fun j ↦ eval z (d j)) := by
  simp only [homog, map_sum, map_mul, map_prod, map_sub, MvPolynomial.algebraMap_eq, eval_C,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- The homogenization is affine in the last pair: `homog (…, (a, b)) =
a * homog (…, (1, 1)) + (b - a) * homog (…, (0, 1))`. Project-local: the upper slope
polynomial, whose last pair is `(1, 0)`. -/
theorem homog_update_seven {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)
    (n d : Fin 8 → A) (a b : A) :
    homog Q (update n 7 a) (update d 7 b) =
      a * homog Q (update n 7 1) (update d 7 1) +
        (b - a) * homog Q (update n 7 0) (update d 7 1) := by
  simp only [homog, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub (x y : A) :
      (fun j ↦ update d 7 x j - update n 7 y j) = update (d - n) 7 (x - y) := by
    ext j; by_cases hj : j = 7
    · subst hj; simp
    · simp [update_of_ne hj]
  have key (x y : A) :
      (∏ j ∈ S, update n 7 y j) * ∏ j ∈ Sᶜ, (update d 7 x j - update n 7 y j) =
        (if (7 : Fin 8) ∈ S then y else x - y) *
          ((∏ j ∈ S \ {7}, n j) * ∏ j ∈ Sᶜ \ {7}, (d - n) j) := by
    have := hsub x y
    rw [show (∏ j ∈ Sᶜ, (update d 7 x j - update n 7 y j)) =
        ∏ j ∈ Sᶜ, update (d - n) 7 (x - y) j from by rw [← this]]
    by_cases h7 : (7 : Fin 8) ∈ S
    · have h7' : (7 : Fin 8) ∉ Sᶜ := by simpa using h7
      rw [Finset.prod_update_of_mem h7, Finset.prod_update_of_notMem h7',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem h7']
      simp only [h7, ↓reduceIte]
      ring
    · have h7' : (7 : Fin 8) ∈ Sᶜ := by simpa using h7
      rw [Finset.prod_update_of_notMem h7, Finset.prod_update_of_mem h7',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem h7]
      simp only [h7, ↓reduceIte]
      ring
  rw [key, key, key]
  split_ifs <;> ring

end Homog

/-! ## Concrete certificate polynomials for a multi-affine cube equation -/

noncomputable section Concrete

open Function

variable {K : Type*} [Field K]

/-- The `Initial` datum with the eleven coordinates `z 0, …, z 10` in field order
`x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄`. -/
def initialOfCoords {L : Type*} (z : Fin 11 → L) : Initial L :=
  ⟨z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7, z 8, z 9, z 10⟩

namespace Initial

/-- The four lower faces, indexed `0 … 3` for `123, 124, 134, 234`. -/
def lowerFace (v : Initial K) : Fin 4 → Fin 8 → K :=
  ![v.faceLower₁₂₃, v.faceLower₁₂₄, v.faceLower₁₃₄, v.faceLower₂₃₄]

/-- The four upper faces, indexed `0 … 3` for the shift directions `1 … 4`. -/
def upperFace (Q : (Fin 8 → K) → K) (v : Initial K) : Fin 4 → Fin 8 → K :=
  ![v.faceUpper₁ Q, v.faceUpper₂ Q, v.faceUpper₃ Q, v.faceUpper₄ Q]

end Initial

/-- The three lower faces whose solved values enter upper face `i`, in entry order. -/
def upperLow : Fin 4 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]

variable (Q : (Fin 8 → K) → K)

/-- The seven variables of lower face `ℓ` followed by a last entry `c`. -/
def lowerVec (c : MvPolynomial (Fin 11) K) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 0, X 1, X 2, X 3, X 5, X 6, X 8, c],
    ![X 0, X 1, X 2, X 4, X 5, X 7, X 9, c],
    ![X 0, X 1, X 3, X 4, X 6, X 7, X 10, c],
    ![X 0, X 2, X 3, X 4, X 8, X 9, X 10, c]]

/-- Constant term `B_ℓ` of lower face `ℓ` in its last value. -/
def lowerB (ℓ : Fin 4) : MvPolynomial (Fin 11) K := homog Q (lowerVec 0 ℓ) 1

/-- Slope `A_ℓ` of lower face `ℓ` in its last value. -/
def lowerA (ℓ : Fin 4) : MvPolynomial (Fin 11) K := homog Q (lowerVec 1 ℓ) 1 - lowerB Q ℓ

/-- Numerators of the seven upper-face pairs (raw value `X`, or `-B_ℓ`), last entry `c`. -/
def upperN (c : MvPolynomial (Fin 11) K) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 1, X 5, X 6, X 7, -lowerB Q 0, -lowerB Q 1, -lowerB Q 2, c],
    ![X 2, X 5, X 8, X 9, -lowerB Q 0, -lowerB Q 1, -lowerB Q 3, c],
    ![X 3, X 6, X 8, X 10, -lowerB Q 0, -lowerB Q 2, -lowerB Q 3, c],
    ![X 4, X 7, X 9, X 10, -lowerB Q 1, -lowerB Q 2, -lowerB Q 3, c]]

/-- Denominators of the seven upper-face pairs (`1`, or `A_ℓ`), last entry `c`. -/
def upperD (c : MvPolynomial (Fin 11) K) : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![1, 1, 1, 1, lowerA Q 0, lowerA Q 1, lowerA Q 2, c],
    ![1, 1, 1, 1, lowerA Q 0, lowerA Q 1, lowerA Q 3, c],
    ![1, 1, 1, 1, lowerA Q 0, lowerA Q 2, lowerA Q 3, c],
    ![1, 1, 1, 1, lowerA Q 1, lowerA Q 2, lowerA Q 3, c]]

/-- Cleared constant term `Bp_i` of upper face `i` (last pair `(0, 1)`). -/
def upperB (i : Fin 4) : MvPolynomial (Fin 11) K := homog Q (upperN Q 0 i) (upperD Q 1 i)

/-- Cleared slope `Ap_i` of upper face `i` (last pair `(1, 0)`). -/
def upperA (i : Fin 4) : MvPolynomial (Fin 11) K := homog Q (upperN Q 1 i) (upperD Q 0 i)

/-- The regularity polynomial `G = (∏_ℓ A_ℓ) (∏_i Ap_i)`. -/
def regPoly : MvPolynomial (Fin 11) K := (∏ ℓ, lowerA Q ℓ) * ∏ i, upperA Q i

/-- The cross polynomial `C_ij = Bp_i Ap_j - Bp_j Ap_i`. -/
def crossPoly (i j : Fin 4) : MvPolynomial (Fin 11) K :=
  upperB Q i * upperA Q j - upperB Q j * upperA Q i

variable {Q}

private theorem lowerFace_update (z : Fin 11 → K) (ℓ : Fin 4) (c : MvPolynomial (Fin 11) K) :
    update ((initialOfCoords z).lowerFace ℓ) 7 (eval z c) =
      fun j ↦ eval z (lowerVec c ℓ j) := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, lowerVec, initialOfCoords]

/-- Evaluation of the lower constant term: `eval z B_ℓ = Q(F_ℓ[7 ↦ 0])`. -/
theorem eval_lowerB (hQ : MultiAffine Q) (z : Fin 11 → K) (ℓ : Fin 4) :
    eval z (lowerB Q ℓ) = Q (update ((initialOfCoords z).lowerFace ℓ) 7 0) := by
  have h := lowerFace_update z ℓ 0
  rw [map_zero] at h
  rw [lowerB, eval_homog, h]
  simp only [Pi.one_apply, map_one]
  exact homog_one hQ _

/-- Evaluation of the lower slope: `eval z A_ℓ = slope Q F_ℓ`. -/
theorem eval_lowerA (hQ : MultiAffine Q) (z : Fin 11 → K) (ℓ : Fin 4) :
    eval z (lowerA Q ℓ) = slope Q ((initialOfCoords z).lowerFace ℓ) := by
  have h := lowerFace_update z ℓ 1
  rw [map_one] at h
  rw [lowerA, map_sub, eval_lowerB hQ, slope, eval_homog, h]
  simp only [Pi.one_apply, map_one]
  congr 1
  exact homog_one hQ _

private theorem upperN_eval (z : Fin 11 → K) (i : Fin 4) (c : MvPolynomial (Fin 11) K) :
    (fun j ↦ eval z (upperN Q c i j)) =
      update (fun j ↦ eval z (upperN Q 0 i j)) 7 (eval z c) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperN]

private theorem upperD_eval (z : Fin 11 → K) (i : Fin 4) (c : MvPolynomial (Fin 11) K) :
    (fun j ↦ eval z (upperD Q c i j)) =
      update (fun j ↦ eval z (upperD Q 0 i j)) 7 (eval z c) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperD]

private theorem upper_scaled (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k, slope Q ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) (c : K) :
    homog Q (update (fun j ↦ eval z (upperN Q 0 i j)) 7 c)
        (update (fun j ↦ eval z (upperD Q 0 i j)) 7 1) =
      (∏ k, slope Q ((initialOfCoords z).lowerFace (upperLow i k))) *
        Q (update ((initialOfCoords z).upperFace Q i) 7 c) := by
  have h0 := hreg 0
  have h1 := hreg 1
  have h2 := hreg 2
  rw [homog_scaled hQ (f := update ((initialOfCoords z).upperFace Q i) 7 c)]
  · congr 1
    fin_cases i <;> simp [Fin.prod_univ_eight, Fin.prod_univ_three, upperD, upperLow,
      eval_lowerA hQ]
  · fin_cases i <;> intro j <;> fin_cases j <;> simp_all [upperD, upperLow, eval_lowerA hQ]
  · fin_cases i <;> intro j <;> fin_cases j <;>
      simp_all [upperN, upperD, upperLow, eval_lowerA hQ, eval_lowerB hQ, Initial.upperFace,
        Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
        Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.lowerFace, face,
        initialOfCoords, solve, mul_div_cancel₀]

/-- Evaluation of the upper constant term: with the three entering lower slopes nonzero,
`eval z Bp_i = D_i * Q(U_i[7 ↦ 0])`, `D_i` the product of those slopes. -/
theorem eval_upperB (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k, slope Q ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    eval z (upperB Q i) = (∏ k, slope Q ((initialOfCoords z).lowerFace (upperLow i k))) *
      Q (update ((initialOfCoords z).upperFace Q i) 7 0) := by
  rw [upperB, eval_homog, upperN_eval, upperD_eval, map_zero, map_one,
    upper_scaled hQ z i hreg]

/-- Evaluation of the upper slope: with the three entering lower slopes nonzero,
`eval z Ap_i = D_i * slope Q U_i`. -/
theorem eval_upperA (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k, slope Q ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    eval z (upperA Q i) = (∏ k, slope Q ((initialOfCoords z).lowerFace (upperLow i k))) *
      slope Q ((initialOfCoords z).upperFace Q i) := by
  rw [upperA, eval_homog, upperN_eval, upperD_eval, map_zero, map_one, homog_update_seven,
    upper_scaled hQ z i hreg, upper_scaled hQ z i hreg, slope]
  ring

/-- Eight-slope regularity in terms of the indexed lower and upper faces. -/
theorem eightSlopeRegular_iff (v : Initial K) :
    v.EightSlopeRegular Q ↔
      (∀ ℓ, slope Q (v.lowerFace ℓ) ≠ 0) ∧ ∀ i, slope Q (v.upperFace Q i) ≠ 0 := by
  constructor
  · rintro ⟨l1, l2, l3, l4, u1, u2, u3, u4⟩
    exact ⟨fun ℓ ↦ by fin_cases ℓ <;> assumption, fun i ↦ by fin_cases i <;> assumption⟩
  · rintro ⟨hl, hu⟩
    exact ⟨hl 0, hl 1, hl 2, hl 3, hu 0, hu 1, hu 2, hu 3⟩

/-- **The regularity polynomial**: `eval z G ≠ 0` iff the datum is eight-slope regular. -/
theorem eval_regPoly_ne_zero_iff (hQ : MultiAffine Q) (z : Fin 11 → K) :
    eval z (regPoly Q) ≠ 0 ↔ (initialOfCoords z).EightSlopeRegular Q := by
  rw [eightSlopeRegular_iff, regPoly, map_mul, map_prod, map_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, eval_lowerA hQ]
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨hl, fun i ↦ ?_⟩
    have := hu i
    rw [eval_upperA hQ z i fun k ↦ hl _] at this
    exact right_ne_zero_of_mul this
  · rintro ⟨hl, hu⟩
    refine ⟨hl, fun i ↦ ?_⟩
    rw [eval_upperA hQ z i fun k ↦ hl _]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl _) (hu i)

/-- The computed top of upper face `i` is `-eval Bp_i / eval Ap_i` (the factor `D_i`
cancels). -/
theorem solve_upperFace_eq (hQ : MultiAffine Q) (z : Fin 11 → K) (i : Fin 4)
    (hreg : ∀ k, slope Q ((initialOfCoords z).lowerFace (upperLow i k)) ≠ 0) :
    solve Q ((initialOfCoords z).upperFace Q i) =
      -eval z (upperB Q i) / eval z (upperA Q i) := by
  rw [eval_upperB hQ z i hreg, eval_upperA hQ z i hreg, solve, neg_div, neg_div,
    mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hreg k)]

/-- **Agreement at a regular point**: where `G` does not vanish, the four tops agree iff
`C₁₂`, `C₁₃`, `C₁₄` vanish there. -/
theorem agree_iff_cross_eval (hQ : MultiAffine Q) {z : Fin 11 → K}
    (hz : eval z (regPoly Q) ≠ 0) :
    (initialOfCoords z).Agree Q ↔
      eval z (crossPoly Q 0 1) = 0 ∧ eval z (crossPoly Q 0 2) = 0 ∧
        eval z (crossPoly Q 0 3) = 0 := by
  have hr := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z).mp hz)
  have hA : ∀ i, eval z (upperA Q i) ≠ 0 := fun i ↦ by
    rw [eval_upperA hQ z i fun k ↦ hr.1 _]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr.1 _) (hr.2 i)
  have key : ∀ j, solve Q ((initialOfCoords z).upperFace Q 0) =
      solve Q ((initialOfCoords z).upperFace Q j) ↔ eval z (crossPoly Q 0 j) = 0 := fun j ↦ by
    rw [solve_upperFace_eq hQ z 0 fun k ↦ hr.1 _, solve_upperFace_eq hQ z j fun k ↦ hr.1 _,
      crossPoly, map_sub, map_mul, map_mul, neg_div, neg_div, neg_inj,
      div_eq_div_iff (hA 0) (hA j), sub_eq_zero]
  exact Iff.and (key 1) (Iff.and (key 2) (key 3))

variable (Q) in
/-- **Generic agreement**: some nonzero polynomial `g` such that every point with
`g(z) ≠ 0` gives eight-slope regular, agreeing data (agreement on a nonempty principal
open subset of the regular domain, over an infinite field). -/
def GenericAgree : Prop :=
  ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z : Fin 11 → K, eval z g ≠ 0 →
    (initialOfCoords z).EightSlopeRegular Q ∧ (initialOfCoords z).Agree Q

/-- **Exact polynomial criterion for generic agreement**: over an infinite field, for
multi-affine `Q`, generic agreement holds iff `G ≠ 0` and `C₁₂ = C₁₃ = C₁₄ = 0`.
Scope: a criterion only; no classification of the `Q` satisfying it. -/
theorem genericAgree_iff [Infinite K] (hQ : MultiAffine Q) :
    GenericAgree Q ↔ regPoly Q ≠ 0 ∧ crossPoly Q 0 1 = 0 ∧ crossPoly Q 0 2 = 0 ∧
      crossPoly Q 0 3 = 0 := by
  constructor
  · rintro ⟨g, hg, hgz⟩
    have hG : ∀ z, eval z g ≠ 0 → eval z (regPoly Q) ≠ 0 := fun z hz ↦
      (eval_regPoly_ne_zero_iff hQ z).mpr (hgz z hz).1
    have hC : ∀ z, eval z g ≠ 0 → eval z (crossPoly Q 0 1) = 0 ∧
        eval z (crossPoly Q 0 2) = 0 ∧ eval z (crossPoly Q 0 3) = 0 := fun z hz ↦
      (agree_iff_cross_eval hQ (hG z hz)).mp (hgz z hz).2
    obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hg
    refine ⟨fun h ↦ hG z₀ hz₀ (by rw [h, map_zero]), ?_, ?_, ?_⟩
    · exact eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ (hC z hz).1
    · exact eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ (hC z hz).2.1
    · exact eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun z hz ↦ (hC z hz).2.2
  · rintro ⟨hG, h1, h2, h3⟩
    refine ⟨regPoly Q, hG, fun z hz ↦ ⟨(eval_regPoly_ne_zero_iff hQ z).mp hz, ?_⟩⟩
    rw [agree_iff_cross_eval hQ hz, h1, h2, h3, map_zero]
    exact ⟨rfl, rfl, rfl⟩

/-- **Specialization**: under generic agreement the three cross polynomials vanish at
every point, including points outside the regular domain. -/
theorem cross_eval_eq_zero_of_genericAgree [Infinite K] (hQ : MultiAffine Q)
    (h : GenericAgree Q) (z : Fin 11 → K) :
    eval z (crossPoly Q 0 1) = 0 ∧ eval z (crossPoly Q 0 2) = 0 ∧
      eval z (crossPoly Q 0 3) = 0 := by
  obtain ⟨-, h1, h2, h3⟩ := (genericAgree_iff hQ).mp h
  rw [h1, h2, h3, map_zero]
  exact ⟨rfl, rfl, rfl⟩

end Concrete

end IntegrableSystems.CubeType
