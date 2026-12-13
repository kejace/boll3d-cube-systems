module

public import IntegrableSystems.Classification.SymmetricOcticOpposite
public import IntegrableSystems.Classification.SymmetricOcticClassification
public import IntegrableSystems.Classification.CubeTypeMinusPlusPlus

/-!
# Cross-vanishing gauge transport for arbitrary cube equations; the opposite slice

The symmetric-octic gauge machinery of `SymmetricOcticBridges` (`crossValH_gauge`,
`crossValH_pair_mul`, `crossVanish_gauge`) is ported from `homogVal α` to an arbitrary form
`H : (Fin 8 → A) → (Fin 8 → A) → A` that is affine in the last pair (`PairAffine`) and
homogeneous in each pair (`PairHomog`).

* Generic values `lowerBG … crossG`, `GaugeRelG`, `crossG_gauge` (factor `Δ⁷`),
  `crossG_pair_mul`, `crossG_coeff_smul` (`u⁸`), `crossG_map`, `crossG_dilate`.
* The bridge to the certificate polynomials: `eval_crossPoly_eq_crossG`, `pairAffine_homog`,
  `pairHomog_homog`, and `crossPoly_gauge_vanish` (over an infinite field, cross vanishing of
  `C_ij` transports along any gauge with `c ≠ 0 ∨ d ≠ 0`, for every cube equation `Q` and every
  index pair; no multi-affinity, regularity or `Δ` hypothesis).
* The opposite slice `Q_{α,β} = Q_α + β O` (namespace `SymmetricOctic`): `oppH`, `oppHomogVal`,
  `homog_oppEquation` (infinite field), `OppCrossVanish` with its transport
  (`oppCrossVanish_gauge` with `β ↦ Δ⁴ β`, `_transl`, `_shear`, `_rev`, `_smul`), the probes
  `crossPoly_oppZero_probe`, `crossPoly_e4_punctured`, `crossPoly_e4_two`, the exclusions
  `not_oppCrossVanish_e4`, `oppCrossVanish_zero_iff`, the leading form
  `oppCrossVanish_leading`, `beta_eq_zero_of_oppCrossVanish`, and the **S3.S iff**
  `oppGenericAgree_iff`: over an algebraically closed field of characteristic `0`,
  `GenericAgree (Q_α + β O) ↔ β = 0 ∧ (TwoPowerForm α ∨ TangentForm α)`.
* First `(−++)` milestone: `homogC`, `homog_residual`, `pairAffine_homogC`, `pairHomog_homogC`,
  `lowPart`, `crossPoly_lowPart_vanish` (lowest-degree transport of cross vanishing for an
  arbitrary coefficient vector), `invC`, `gaugeRelG_invC`.

Scope: only *cross vanishing* is transported; `GenericAgree` is never transported along a
gauge (it enters only through `cross_eval_eq_zero_of_genericAgree` and
`genericAgree_iff_twoPowerForm_or_tangentForm`, whose reverse direction keeps the nonempty
regular domain). The S3.S iff concerns the two-parameter-family slice `Q_α + β O` of the
`(+++)` class, not a cover component, and is not a classification up to a transformation
group. Nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial
open SymmetricOctic (lowerVecVal lowerWeight upperWeightVec upperWeight)

/-! ## Project-local Mathlib supplement — generic homogeneous certificate values -/

section Generic

variable {A : Type*} [CommRing A] (H : (Fin 8 → A) → (Fin 8 → A) → A) (n e : Fin 11 → A)

/-- Generic homogeneous lower constant term: pairs `(n_k, e_k)`, last pair `(0, 1)`. -/
def lowerBG (ℓ : Fin 4) : A := H (lowerVecVal n 0 ℓ) (lowerVecVal e 1 ℓ)

/-- Generic homogeneous lower slope: pairs `(n_k, e_k)`, last pair `(1, 0)`. -/
def lowerAG (ℓ : Fin 4) : A := H (lowerVecVal n 1 ℓ) (lowerVecVal e 0 ℓ)

/-- Numerators of the generic upper-face pairs. -/
def upperNG (c : A) : Fin 4 → Fin 8 → A :=
  ![![n 1, n 5, n 6, n 7, -lowerBG H n e 0, -lowerBG H n e 1, -lowerBG H n e 2, c],
    ![n 2, n 5, n 8, n 9, -lowerBG H n e 0, -lowerBG H n e 1, -lowerBG H n e 3, c],
    ![n 3, n 6, n 8, n 10, -lowerBG H n e 0, -lowerBG H n e 2, -lowerBG H n e 3, c],
    ![n 4, n 7, n 9, n 10, -lowerBG H n e 1, -lowerBG H n e 2, -lowerBG H n e 3, c]]

/-- Denominators of the generic upper-face pairs. -/
def upperDG (c : A) : Fin 4 → Fin 8 → A :=
  ![![e 1, e 5, e 6, e 7, lowerAG H n e 0, lowerAG H n e 1, lowerAG H n e 2, c],
    ![e 2, e 5, e 8, e 9, lowerAG H n e 0, lowerAG H n e 1, lowerAG H n e 3, c],
    ![e 3, e 6, e 8, e 10, lowerAG H n e 0, lowerAG H n e 2, lowerAG H n e 3, c],
    ![e 4, e 7, e 9, e 10, lowerAG H n e 1, lowerAG H n e 2, lowerAG H n e 3, c]]

/-- Generic upper constant term (last pair `(0, 1)`). -/
def upperBG (i : Fin 4) : A := H (upperNG H n e 0 i) (upperDG H n e 1 i)

/-- Generic upper slope (last pair `(1, 0)`). -/
def upperAG (i : Fin 4) : A := H (upperNG H n e 1 i) (upperDG H n e 0 i)

/-- **Generic cross value** `b'_i a'_j - b'_j a'_i` of a form `H`. Project-local: the
gauge-equivariant cross value of an arbitrary cube equation. -/
def crossG (i j : Fin 4) : A :=
  upperBG H n e i * upperAG H n e j - upperBG H n e j * upperAG H n e i

/-- **Last-pair affinity** of a form: `H` is linear in `(n₇, d₇)`. Project-local. -/
def PairAffine : Prop :=
  ∀ (n d : Fin 8 → A) (x y : A), H (update n 7 x) (update d 7 y) =
    x * H (update n 7 1) (update d 7 0) + y * H (update n 7 0) (update d 7 1)

/-- **Pairwise homogeneity** of a form: scaling each pair `(n_k, d_k)` by `w_k` scales `H` by
`∏ w_k`. Project-local. -/
def PairHomog : Prop :=
  ∀ w n d : Fin 8 → A, H (fun i ↦ w i * n i) (fun i ↦ w i * d i) = (∏ i, w i) * H n d

/-- **Gauge relation of forms** for `g = (a b; c d)`: `H' (n, e) = H (a n + b e, c n + d e)`.
Project-local: the Möbius action on an arbitrary cube equation. -/
def GaugeRelG (a b c d : A) (H H' : (Fin 8 → A) → (Fin 8 → A) → A) : Prop :=
  ∀ n e : Fin 8 → A, H' n e = H (fun i ↦ a * n i + b * e i) (fun i ↦ c * n i + d * e i)

omit [CommRing A] in
private theorem lowerVecVal_updateG [CommRing A] (z : Fin 11 → A) (c c' : A) (ℓ : Fin 4) :
    update (lowerVecVal z c ℓ) 7 c' = lowerVecVal z c' ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]

omit [CommRing A] in
private theorem upperNG_update [CommRing A] (c c' : A) (i : Fin 4) :
    update (upperNG H n e c i) 7 c' = upperNG H n e c' i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNG]

omit [CommRing A] in
private theorem upperDG_update [CommRing A] (c c' : A) (i : Fin 4) :
    update (upperDG H n e c i) 7 c' = upperDG H n e c' i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDG]

/-- The pair weights `(1, 1, 1, 1, s, s, s, 1)` of an upper face. -/
private def upperWG (s : A) : Fin 8 → A := ![1, 1, 1, 1, s, s, s, 1]

private theorem prod_upperWG (s : A) : ∏ j, upperWG s j = s ^ 3 := by
  simp [upperWG, Fin.prod_univ_eight]; ring

section GaugeG

variable {H} {a b c d : A} {H' : (Fin 8 → A) → (Fin 8 → A) → A}
  (hA : PairAffine H) (hH : PairHomog H) (hg : GaugeRelG a b c d H H')

include hA hg in
private theorem lowerBG_gauge (ℓ : Fin 4) :
    lowerBG H' n e ℓ = d * lowerBG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) ℓ +
      b * lowerAG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) ℓ := by
  rw [lowerBG, hg, lowerBG, lowerAG]
  have h := hA (lowerVecVal (fun k ↦ a * n k + b * e k) 0 ℓ)
    (lowerVecVal (fun k ↦ c * n k + d * e k) 0 ℓ) b d
  rw [lowerVecVal_updateG, lowerVecVal_updateG, lowerVecVal_updateG, lowerVecVal_updateG,
    lowerVecVal_updateG, lowerVecVal_updateG] at h
  rw [show (fun i ↦ a * lowerVecVal n 0 ℓ i + b * lowerVecVal e 1 ℓ i) =
      lowerVecVal (fun k ↦ a * n k + b * e k) b ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal],
    show (fun i ↦ c * lowerVecVal n 0 ℓ i + d * lowerVecVal e 1 ℓ i) =
      lowerVecVal (fun k ↦ c * n k + d * e k) d ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal], h]
  ring

include hA hg in
private theorem lowerAG_gauge (ℓ : Fin 4) :
    lowerAG H' n e ℓ = c * lowerBG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) ℓ +
      a * lowerAG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) ℓ := by
  rw [lowerAG, hg, lowerBG, lowerAG]
  have h := hA (lowerVecVal (fun k ↦ a * n k + b * e k) 0 ℓ)
    (lowerVecVal (fun k ↦ c * n k + d * e k) 0 ℓ) a c
  rw [lowerVecVal_updateG, lowerVecVal_updateG, lowerVecVal_updateG, lowerVecVal_updateG,
    lowerVecVal_updateG, lowerVecVal_updateG] at h
  rw [show (fun i ↦ a * lowerVecVal n 1 ℓ i + b * lowerVecVal e 0 ℓ i) =
      lowerVecVal (fun k ↦ a * n k + b * e k) a ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal],
    show (fun i ↦ c * lowerVecVal n 1 ℓ i + d * lowerVecVal e 0 ℓ i) =
      lowerVecVal (fun k ↦ c * n k + d * e k) c ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal], h]
  ring

include hA hH hg in
private theorem upperG_gauge (x y : A) (i : Fin 4) :
    H' (upperNG H' n e x i) (upperDG H' n e y i) =
      (a * d - b * c) ^ 3 *
        H (upperNG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) (a * x + b * y) i)
          (upperDG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) (c * x + d * y) i) := by
  rw [hg, ← prod_upperWG, ← hH]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperNG, upperDG, upperWG, lowerBG_gauge n e hA hg, lowerAG_gauge n e hA hg] <;> ring

include hA hH hg in
/-- **Gauge covariance of the generic cross value**: if `H` is pair-affine and pairwise
homogeneous and `GaugeRelG a b c d H H'`, then
`crossG H' n e i j = Δ⁷ crossG H (a n + b e) (c n + d e) i j` with `Δ = a d - b c`. -/
theorem crossG_gauge (i j : Fin 4) :
    crossG H' n e i j = (a * d - b * c) ^ 7 *
      crossG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) i j := by
  have key : ∀ (x y : A) (i : Fin 4),
      H' (upperNG H' n e x i) (upperDG H' n e y i) =
        (a * d - b * c) ^ 3 * ((a * x + b * y) *
          upperAG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) i +
          (c * x + d * y) *
          upperBG H (fun k ↦ a * n k + b * e k) (fun k ↦ c * n k + d * e k) i) := by
    intro x y i
    rw [upperG_gauge n e hA hH hg, upperAG, upperBG, ← upperNG_update _ _ _ 0 (a * x + b * y),
      ← upperDG_update _ _ _ 0 (c * x + d * y), hA, upperNG_update,
      upperNG_update, upperDG_update, upperDG_update]
  simp only [crossG, upperBG, upperAG, key]
  ring

end GaugeG

variable {H}

private theorem upperG_pair (hH : PairHomog H) (w : Fin 11 → A) (x y : A) (i : Fin 4) :
    H (upperNG H (fun k ↦ w k * n k) (fun k ↦ w k * e k) x i)
        (upperDG H (fun k ↦ w k * n k) (fun k ↦ w k * e k) y i) =
      upperWeight w i * H (upperNG H n e x i) (upperDG H n e y i) := by
  have hB : ∀ ℓ, lowerBG H (fun k ↦ w k * n k) (fun k ↦ w k * e k) ℓ =
      lowerWeight w ℓ * lowerBG H n e ℓ := fun ℓ ↦ by
    rw [lowerBG, lowerBG, lowerWeight, ← hH]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have hA : ∀ ℓ, lowerAG H (fun k ↦ w k * n k) (fun k ↦ w k * e k) ℓ =
      lowerWeight w ℓ * lowerAG H n e ℓ := fun ℓ ↦ by
    rw [lowerAG, lowerAG, lowerWeight, ← hH]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  rw [upperWeight, ← hH]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperNG, upperDG, upperWeightVec, hB, hA]

/-- **Pair scaling of the generic cross value**: for pairwise homogeneous `H`,
`crossG H (w n) (w e) i j = Π_i(w) Π_j(w) crossG H n e i j`. -/
theorem crossG_pair_mul (hH : PairHomog H) (w : Fin 11 → A) (i j : Fin 4) :
    crossG H (fun k ↦ w k * n k) (fun k ↦ w k * e k) i j =
      upperWeight w i * upperWeight w j * crossG H n e i j := by
  simp only [crossG, upperBG, upperAG, upperG_pair n e hH]
  ring

/-- **Coefficient scaling**: for pairwise homogeneous `H`,
`crossG (u · H) n e i j = u⁸ crossG H n e i j`. -/
theorem crossG_coeff_smul (hH : PairHomog H) (u : A) (i j : Fin 4) :
    crossG (fun n d ↦ u * H n d) n e i j = u ^ 8 * crossG H n e i j := by
  have hB : ∀ ℓ, lowerBG (fun n d ↦ u * H n d) n e ℓ = u * lowerBG H n e ℓ := fun _ ↦ rfl
  have hA : ∀ ℓ, lowerAG (fun n d ↦ u * H n d) n e ℓ = u * lowerAG H n e ℓ := fun _ ↦ rfl
  have key : ∀ (x y : A) (i : Fin 4),
      H (upperNG (fun n d ↦ u * H n d) n e x i) (upperDG (fun n d ↦ u * H n d) n e y i) =
        u ^ 3 * H (upperNG H n e x i) (upperDG H n e y i) := by
    intro x y i
    rw [← prod_upperWG, ← hH]
    congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
      simp [upperNG, upperDG, upperWG, hB, hA]
  simp only [crossG, upperBG, upperAG, key]
  ring

/-- **Naturality** of the generic cross value under ring homomorphisms. -/
theorem crossG_map {B : Type*} [CommRing B] (f : A →+* B)
    {HB : (Fin 8 → B) → (Fin 8 → B) → B}
    (hf : ∀ n d : Fin 8 → A, f (H n d) = HB (fun k ↦ f (n k)) (fun k ↦ f (d k))) (i j : Fin 4) :
    f (crossG H n e i j) = crossG HB (fun k ↦ f (n k)) (fun k ↦ f (e k)) i j := by
  have hB : ∀ ℓ, f (lowerBG H n e ℓ) = lowerBG HB (fun k ↦ f (n k)) (fun k ↦ f (e k)) ℓ :=
    fun ℓ ↦ by
      rw [lowerBG, lowerBG, hf]
      congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have hA : ∀ ℓ, f (lowerAG H n e ℓ) = lowerAG HB (fun k ↦ f (n k)) (fun k ↦ f (e k)) ℓ :=
    fun ℓ ↦ by
      rw [lowerAG, lowerAG, hf]
      congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have key : ∀ (x y : A) (i : Fin 4),
      f (H (upperNG H n e x i) (upperDG H n e y i)) =
        HB (upperNG HB (fun k ↦ f (n k)) (fun k ↦ f (e k)) (f x) i)
          (upperDG HB (fun k ↦ f (n k)) (fun k ↦ f (e k)) (f y) i) := by
    intro x y i
    rw [hf]
    congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNG, upperDG, hB, hA]
  simp only [crossG, upperBG, upperAG, map_sub, map_mul, key, map_zero, map_one]

/-- **Dilation identity**: if `H` is pair-affine and pairwise homogeneous, `H'` is pairwise
homogeneous and `H (t n, e) = t^p H' (n, e)`, then
`t⁷ crossG H (t z) e i j = t^(8p) crossG H' z e i j`. A ring identity. -/
theorem crossG_dilate (hA : PairAffine H) (hH : PairHomog H)
    {H' : (Fin 8 → A) → (Fin 8 → A) → A} (hH' : PairHomog H') {t : A} {p : ℕ}
    (ht : ∀ n e : Fin 8 → A, H (fun i ↦ t * n i) e = t ^ p * H' n e) (z : Fin 11 → A)
    (i j : Fin 4) :
    t ^ 7 * crossG H (fun k ↦ t * z k) e i j = t ^ (8 * p) * crossG H' z e i j := by
  have hg : GaugeRelG t 0 0 1 H (fun n e ↦ t ^ p * H' n e) := by
    intro n e
    show t ^ p * H' n e = _
    rw [← ht]
    congr 1 <;> ext i <;> ring
  have h1 := crossG_gauge z e hA hH hg i j
  rw [crossG_coeff_smul z e hH'] at h1
  have e1 : (fun k ↦ t * z k + 0 * e k) = fun k ↦ t * z k := by ext k; ring
  have e2 : (fun k ↦ 0 * z k + 1 * e k) = e := by ext k; ring
  rw [e1, e2] at h1
  rw [mul_comm 8 p, pow_mul, h1]
  ring

end Generic

/-! ## Project-local Mathlib supplement — the bridge to the certificate polynomials -/

section Bridge

variable {K : Type*} [Field K]

/-- **`homog Q` is pair-affine** (values in `K`). -/
theorem pairAffine_homog (Q : (Fin 8 → K) → K) : PairAffine (homog (A := K) Q) := by
  intro n d x y
  rw [homog_update_seven Q n d x y, homog_update_seven Q n d 1 0]
  ring

/-- **`homog Q` is pairwise homogeneous** (values in `K`). -/
theorem pairHomog_homog (Q : (Fin 8 → K) → K) : PairHomog (homog (A := K) Q) :=
  fun w n d ↦ homog_mul Q w n d

/-- **Evaluation bridge**: `eval_z C_ij(Q) = crossG (homog Q) z 1 i j` for every `Q` (no
multi-affinity or regularity hypothesis). -/
theorem eval_crossPoly_eq_crossG (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (i j : Fin 4) :
    eval z (crossPoly Q i j) = crossG (homog (A := K) Q) z 1 i j := by
  have hB : ∀ ℓ, eval z (lowerB Q ℓ) = lowerBG (homog (A := K) Q) z 1 ℓ := fun ℓ ↦ by
    rw [lowerB, eval_homog, lowerBG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal]
  have hA : ∀ ℓ, eval z (lowerA Q ℓ) = lowerAG (homog (A := K) Q) z 1 ℓ := fun ℓ ↦ by
    rw [lowerA, map_sub, eval_homog, hB, lowerBG, lowerAG]
    have h := homog_update_seven Q (lowerVecVal z 1 ℓ) (lowerVecVal (1 : Fin 11 → K) 1 ℓ) 1 0
    simp only [lowerVecVal_updateG] at h
    rw [h, show (fun j ↦ eval z (lowerVec (1 : MvPolynomial (Fin 11) K) ℓ j)) =
        lowerVecVal z 1 ℓ by fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal],
      show (fun j ↦ eval z ((1 : Fin 8 → MvPolynomial (Fin 11) K) j)) =
        lowerVecVal (1 : Fin 11 → K) 1 ℓ by
          fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]]
    ring
  have hU : ∀ (x y : MvPolynomial (Fin 11) K) (i : Fin 4),
      eval z (homog Q (upperN Q x i) (upperD Q y i)) =
        homog (A := K) Q (upperNG (homog (A := K) Q) z 1 (eval z x) i)
          (upperDG (homog (A := K) Q) z 1 (eval z y) i) := by
    intro x y i
    rw [eval_homog]
    congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
      simp [upperN, upperD, upperNG, upperDG, hB, hA]
  simp only [crossPoly, crossG, upperB, upperA, upperBG, upperAG, map_sub, map_mul, hU, map_zero,
    map_one]

/-- **Cross-vanishing transport for every cube equation**: over an infinite field, if
`c ≠ 0 ∨ d ≠ 0`, `GaugeRelG a b c d (homog Q) (homog Q')` and `C_ij(Q)` vanishes at every
point, then so does `C_ij(Q')`. No hypothesis on `Δ`, multi-affinity, regularity or poles. -/
theorem crossPoly_gauge_vanish [Infinite K] {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hcd : c ≠ 0 ∨ d ≠ 0) (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q'))
    (i j : Fin 4) (h : ∀ z : Fin 11 → K, eval z (crossPoly Q i j) = 0) :
    ∀ z : Fin 11 → K, eval z (crossPoly Q' i j) = 0 := by
  have hP : (∏ k : Fin 11, (MvPolynomial.C c * X k + MvPolynomial.C d) :
      MvPolynomial (Fin 11) K) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _ hk
    have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hk
    have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) hk
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero, mul_zero,
      zero_add, mul_one] at h0 h1
    rcases hcd with hc | hd
    · exact hc (by rw [h0, add_zero] at h1; exact h1)
    · exact hd h0
  have hC : crossPoly Q' i j = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hP fun z hz ↦ ?_
    rw [map_prod] at hz
    have hl : ∀ k, c * z k + d ≠ 0 := fun k ↦ by
      have := Finset.prod_ne_zero_iff.mp hz k (mem_univ _)
      simpa using this
    rw [eval_crossPoly_eq_crossG,
      crossG_gauge _ _ (pairAffine_homog Q) (pairHomog_homog Q) hg]
    have e1 : (fun k ↦ a * z k + b * (1 : Fin 11 → K) k) =
        fun k ↦ (c * z k + d) * ((a * z k + b) / (c * z k + d)) := by
      ext k
      rw [Pi.one_apply, mul_one, mul_div_cancel₀ _ (hl k)]
    have e2 : (fun k ↦ c * z k + d * (1 : Fin 11 → K) k) =
        fun k ↦ (c * z k + d) * (1 : Fin 11 → K) k := by
      ext k; simp
    rw [e1, e2, crossG_pair_mul _ _ (pairHomog_homog Q), ← eval_crossPoly_eq_crossG, h,
      mul_zero, mul_zero]
  intro z
  rw [hC, map_zero]

end Bridge

end IntegrableSystems.CubeType

namespace IntegrableSystems.CubeType.SymmetricOctic

open Function Finset MvPolynomial

/-! ## Project-local Mathlib supplement — the opposite instance -/

section OppForm

variable {A : Type*} [CommRing A]

/-- The homogenized opposite product
`(n₀e₇ - n₇e₀)(n₁e₆ - n₆e₁)(n₂e₅ - n₅e₂)(n₃e₄ - n₄e₃)`. -/
def oppH (n e : Fin 8 → A) : A :=
  (n 0 * e 7 - n 7 * e 0) * (n 1 * e 6 - n 6 * e 1) * (n 2 * e 5 - n 5 * e 2) *
    (n 3 * e 4 - n 4 * e 3)

/-- The homogenized opposite slice `homogVal α + β · oppH`. -/
def oppHomogVal (α : Fin 9 → A) (β : A) (n e : Fin 8 → A) : A :=
  homogVal α n e + β * oppH n e

/-- **Pair-affinity** of the homogenized opposite slice. -/
theorem pairAffine_oppHomogVal (α : Fin 9 → A) (β : A) : PairAffine (oppHomogVal α β) := by
  intro n d x y
  simp only [oppHomogVal]
  rw [homogVal_update_seven]
  simp only [oppH, update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
  ring

/-- **Pairwise homogeneity** of the homogenized opposite slice. -/
theorem pairHomog_oppHomogVal (α : Fin 9 → A) (β : A) : PairHomog (oppHomogVal α β) := by
  intro w n d
  simp only [oppHomogVal, homogVal_pair_mul, oppH, Fin.prod_univ_eight]
  ring

/-- **`oppH` is a `Δ⁴` covariant**: `oppH (a n + b e, c n + d e) = (a d - b c)⁴ oppH (n, e)`. -/
theorem oppH_gauge (a b c d : A) (n e : Fin 8 → A) :
    oppH (fun i ↦ a * n i + b * e i) (fun i ↦ c * n i + d * e i) = (a * d - b * c) ^ 4 * oppH n e := by
  simp only [oppH]
  ring

/-- **Gauge relation for the opposite slice**: `GaugeRel a b c d α α'` gives
`GaugeRelG a b c d (oppHomogVal α β) (oppHomogVal α' (Δ⁴ β))`. -/
theorem gaugeRelG_opp {a b c d : A} {α α' : Fin 9 → A} (hg : GaugeRel a b c d α α') (β : A) :
    GaugeRelG a b c d (oppHomogVal α β) (oppHomogVal α' ((a * d - b * c) ^ 4 * β)) := by
  intro n e
  simp only [oppHomogVal]
  rw [hg, oppH_gauge]
  ring

/-- **The reversal gauge**: `GaugeRel 0 1 1 0 α (k ↦ α (8 - k))`. -/
theorem gaugeRel_rev (α : Fin 9 → A) : GaugeRel 0 1 1 0 α (fun k ↦ α k.rev) := by
  intro n e
  rw [homogVal_rev α]
  congr 1 <;> ext i <;> ring

end OppForm

section OppHomog

variable {K : Type*} [Field K]

private theorem oppositeProduct_multiAffine :
    MultiAffine (fun f : Fin 8 → K ↦ oppositeProduct f) := by
  intro f i y
  fin_cases i <;> simp [oppositeProduct, update] <;> ring

/-- **Homogenization of `O`**: `homog O (n, d) = oppH (n, d)` (infinite field). -/
theorem homog_oppositeProduct [Infinite K] (n d : Fin 8 → K) :
    homog (K := K) oppositeProduct n d = oppH n d := by
  set P : MvPolynomial (Fin 8 ⊕ Fin 8) K :=
    homog (K := K) oppositeProduct (fun j ↦ X (Sum.inl j)) (fun j ↦ X (Sum.inr j)) -
      oppH (fun j ↦ X (Sum.inl j)) (fun j ↦ X (Sum.inr j)) with hP
  have hev : ∀ x : Fin 8 ⊕ Fin 8 → K, eval x P =
      homog (K := K) oppositeProduct (fun j ↦ x (Sum.inl j)) (fun j ↦ x (Sum.inr j)) -
        oppH (fun j ↦ x (Sum.inl j)) (fun j ↦ x (Sum.inr j)) := by
    intro x
    rw [hP, map_sub, eval_homog]
    simp [oppH]
  have hg : (∏ j : Fin 8, X (Sum.inr j) : MvPolynomial (Fin 8 ⊕ Fin 8) K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero _
  have hP0 : P = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun x hx ↦ ?_
    rw [map_prod] at hx
    have hd : ∀ j, x (Sum.inr j) ≠ 0 := fun j ↦ by
      have := Finset.prod_ne_zero_iff.mp hx j (mem_univ _)
      simpa using this
    rw [hev, homog_eq_prod_mul oppositeProduct_multiAffine _ _ hd, sub_eq_zero]
    simp only [Fin.prod_univ_eight, oppositeProduct, oppH]
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    have h4 := hd 4; have h5 := hd 5; have h6 := hd 6; have h7 := hd 7
    field_simp
  have := congrArg (MvPolynomial.eval (Sum.elim n d)) hP0
  rw [hev, map_zero, sub_eq_zero] at this
  simpa using this

/-- `homog` is linear in the equation. -/
private theorem homog_add_smul (Q R : (Fin 8 → K) → K) (β : K) (n d : Fin 8 → K) :
    homog (fun f ↦ Q f + β * R f) n d = homog Q n d + β * homog R n d := by
  simp only [homog, Algebra.algebraMap_self, RingHom.id_apply, add_mul, sum_add_distrib, mul_sum,
    mul_assoc]

/-- `homog` commutes with scalar multiples of the equation. -/
private theorem homog_smul (Q : (Fin 8 → K) → K) (u : K) (n d : Fin 8 → K) :
    homog (fun f ↦ u * Q f) n d = u * homog Q n d := by
  simp only [homog, Algebra.algebraMap_self, RingHom.id_apply, mul_sum, mul_assoc]

/-- **Homogenization of the opposite slice**: `homog Q_{α,β} = oppHomogVal α β` (infinite
field). -/
theorem homog_oppEquation [Infinite K] (α : Fin 9 → K) (β : K) (n d : Fin 8 → K) :
    homog (oppEquation α β) n d = oppHomogVal α β n d := by
  rw [show oppEquation α β = fun f ↦ equation α f + β * oppositeProduct f from rfl,
    homog_add_smul, homog_equation, homog_oppositeProduct, oppHomogVal]
  rfl

/-- **Opposite cross vanishing**: `C₀₁(Q_{α,β})` vanishes at every point. Project-local: the
gauge-invariant consequence of generic agreement on the opposite slice. -/
def OppCrossVanish (α : Fin 9 → K) (β : K) : Prop :=
  ∀ z : Fin 11 → K, eval z (crossPoly (oppEquation α β) 0 1) = 0

/-- **Generic agreement gives opposite cross vanishing** (infinite field). -/
theorem oppCrossVanish_of_genericAgree [Infinite K] {α : Fin 9 → K} {β : K}
    (h : GenericAgree (oppEquation α β)) : OppCrossVanish α β := fun z ↦
  (cross_eval_eq_zero_of_genericAgree (oppEquation_multiAffine α β) h z).1

/-- **Gauge transport of opposite cross vanishing**: over an infinite field, if `c ≠ 0 ∨ d ≠ 0`
and `GaugeRel a b c d α α'`, then `OppCrossVanish α β → OppCrossVanish α' (Δ⁴ β)`. -/
theorem oppCrossVanish_gauge [Infinite K] {a b c d : K} {α α' : Fin 9 → K} {β : K}
    (hcd : c ≠ 0 ∨ d ≠ 0) (hg : GaugeRel a b c d α α') (h : OppCrossVanish α β) :
    OppCrossVanish α' ((a * d - b * c) ^ 4 * β) := by
  refine crossPoly_gauge_vanish (a := a) (b := b) hcd (fun n e ↦ ?_) 0 1 h
  rw [homog_oppEquation, homog_oppEquation]
  exact gaugeRelG_opp hg β n e

/-- **Translation** preserves opposite cross vanishing (infinite field). -/
theorem oppCrossVanish_transl [Infinite K] {α : Fin 9 → K} {β : K} (r : K)
    (h : OppCrossVanish α β) : OppCrossVanish (transl r α) β := by
  have := oppCrossVanish_gauge (Or.inr one_ne_zero) (gaugeRel_transl r α) h
  rwa [show ((1 : K) * 1 - r * 0) ^ 4 * β = β by ring] at this

/-- **Shear** preserves opposite cross vanishing (infinite field). -/
theorem oppCrossVanish_shear [Infinite K] {α : Fin 9 → K} {β : K} (c : K)
    (h : OppCrossVanish α β) : OppCrossVanish (shear c α) β := by
  have := oppCrossVanish_gauge (Or.inr one_ne_zero) (gaugeRel_shear c α) h
  rwa [show ((1 : K) * 1 - 0 * c) ^ 4 * β = β by ring] at this

/-- **Reversal** preserves opposite cross vanishing (infinite field). -/
theorem oppCrossVanish_rev [Infinite K] {α : Fin 9 → K} {β : K}
    (h : OppCrossVanish α β) : OppCrossVanish (fun k ↦ α k.rev) β := by
  have := oppCrossVanish_gauge (Or.inl one_ne_zero) (gaugeRel_rev α) h
  rwa [show ((0 : K) * 0 - 1 * 1) ^ 4 * β = β by ring] at this

/-- **Scalar multiples** preserve opposite cross vanishing (any field). -/
theorem oppCrossVanish_smul {α : Fin 9 → K} {β : K} (u : K) (h : OppCrossVanish α β) :
    OppCrossVanish (fun k ↦ u * α k) (u * β) := by
  intro z
  have hQ : oppEquation (fun k ↦ u * α k) (u * β) = fun f ↦ u * oppEquation α β f := by
    funext f
    simp only [oppEquation, equation, mul_add, mul_sum, mul_assoc]
  have hH : homog (A := K) (oppEquation (fun k ↦ u * α k) (u * β)) =
      fun n d ↦ u * homog (oppEquation α β) n d := by
    funext n d
    rw [hQ, homog_smul]
  rw [eval_crossPoly_eq_crossG, hH, crossG_coeff_smul _ _ (pairHomog_homog _),
    ← eval_crossPoly_eq_crossG, h z, mul_zero]

end OppHomog

/-! ## Probe values -/

section RecEval

variable {A : Type*} [CommRing A]

/-- `∑_S β_{|S|} ∏_{i∈S} n_i ∏_{i∉S} d_i`, computed by splitting off the first pair
(private copy of the `Bridges` evaluator). -/
private def hvG : (k : ℕ) → (ℕ → A) → (Fin k → A) → (Fin k → A) → A
  | 0, β, _, _ => β 0
  | k + 1, β, n, d => d 0 * hvG k β (fun i ↦ n i.succ) (fun i ↦ d i.succ) +
      n 0 * hvG k (fun j ↦ β (j + 1)) (fun i ↦ n i.succ) (fun i ↦ d i.succ)

private theorem powerset_map_embG {α β : Type*} [DecidableEq β] (s : Finset α) (f : α ↪ β) :
    (s.map f).powerset = s.powerset.map (mapEmbedding f).toEmbedding := by
  ext t
  simp only [mem_powerset, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    subset_map_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

private theorem sum_eq_hvG : ∀ (k : ℕ) (β : ℕ → A) (n d : Fin k → A),
    ∑ S : Finset (Fin k), β S.card * ∏ i, (if i ∈ S then n i else d i) = hvG k β n d
  | 0, β, n, d => by
    rw [← powerset_univ, univ_eq_empty, powerset_empty, sum_singleton]; simp [hvG]
  | k + 1, β, n, d => by
    rw [← powerset_univ, Fin.univ_succ, cons_eq_insert, sum_powerset_insert (by simp),
      powerset_map_embG, sum_map, sum_map, hvG, ← sum_eq_hvG k, ← sum_eq_hvG k, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun T _ ↦ ?_
      simp [card_map]; ring
    · refine sum_congr rfl fun T _ ↦ ?_
      rw [card_insert_of_notMem (by simp)]
      simp [card_map]; ring

/-- The coefficient vector extended by zero to `ℕ`. -/
private def extendG (a : Fin 9 → A) (k : ℕ) : A := if h : k < 9 then a ⟨k, h⟩ else 0

private theorem homogVal_eq_hvG (a : Fin 9 → A) (n d : Fin 8 → A) :
    homogVal a n d = hvG 8 (extendG a) n d := by
  rw [← sum_eq_hvG, homogVal]
  refine sum_congr rfl fun S _ ↦ ?_
  have hS : S.card < 9 := Nat.lt_succ_of_le (by simpa using S.card_le_univ)
  congr 1
  · simp only [extendG, hS, ↓reduceDIte]; rfl
  · rw [prod_ite, filter_mem_eq_inter, univ_inter]
    congr 1
    rw [compl_eq_univ_sdiff]
    congr 1
    ext i; simp

private theorem crossG_oppZero_probe (β : A) :
    crossG (oppHomogVal 0 β) ![0, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1] 1 0 1 = -2 * β ^ 8 := by
  have h0 : ∀ n e : Fin 8 → A, homogVal (0 : Fin 9 → A) n e = 0 := fun n e ↦ by
    simp [homogVal]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, oppHomogVal, h0,
    oppH, lowerVecVal]
  simp
  ring

end RecEval

section ProbesK

variable {K : Type*} [Field K]

private theorem homog_oppEquation_fun [Infinite K] (α : Fin 9 → K) (β : K) :
    homog (A := K) (oppEquation α β) = oppHomogVal α β := by
  funext n d
  exact homog_oppEquation α β n d

/-- **Pure opposite probe**: at `R = (0; 0, 2, 2, 2; 1, …, 1)`,
`C₀₁(Q_{0,β})(R) = -2β⁸` (infinite field; a ring identity at the level of `crossG`). -/
theorem crossPoly_oppZero_probe [Infinite K] (β : K) :
    eval ![0, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1] (crossPoly (oppEquation 0 β) 0 1) = -2 * β ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_oppEquation_fun, crossG_oppZero_probe]

private theorem crossG_e4_punctured (a b : K) :
    crossG (oppHomogVal (fun k ↦ a * elem 4 k) b) puncturedCoords 1 0 1 =
      5359375 * a ^ 6 * (686 * b ^ 2 + 70 * a * b - 81 * a ^ 2) := by
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, oppHomogVal,
    homogVal_eq_hvG, hvG, extendG, oppH, lowerVecVal, puncturedCoords, elem]
  simp
  ring

/-- **Quartic probe at the punctured point**: `C₀₁(Q_{a e₄, b})` at `puncturedCoords` is
`5359375 a⁶ (686 b² + 70 a b - 81 a²)` (infinite field; a ring identity at the level of
`crossG`). -/
theorem crossPoly_e4_punctured [Infinite K] (a b : K) :
    eval puncturedCoords (crossPoly (oppEquation (fun k ↦ a * elem 4 k) b) 0 1) =
      5359375 * a ^ 6 * (686 * b ^ 2 + 70 * a * b - 81 * a ^ 2) := by
  rw [eval_crossPoly_eq_crossG, homog_oppEquation_fun, crossG_e4_punctured]

private theorem crossG_e4_two (γ : K) :
    crossG (oppHomogVal (elem 4) γ) ![1, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0 1 =
      -16078125 * (686 * γ ^ 2 + 140 * γ - 141) := by
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, oppHomogVal,
    homogVal_eq_hvG, hvG, extendG, oppH, lowerVecVal, elem]
  simp
  ring

/-- **Second quartic probe**: at `z₋₂ = (1; -2, 1, 1, 1; 1, …, 1)`,
`C₀₁(Q_{e₄, γ})(z₋₂) = -16078125 (686 γ² + 140 γ - 141)` (infinite field). -/
theorem crossPoly_e4_two [Infinite K] (γ : K) :
    eval ![1, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (crossPoly (oppEquation (elem 4) γ) 0 1) =
      -16078125 * (686 * γ ^ 2 + 140 * γ - 141) := by
  rw [eval_crossPoly_eq_crossG, homog_oppEquation_fun, crossG_e4_two]

/-- **No quartic leading form** (characteristic `0`): `¬ OppCrossVanish (elem 4) γ` for every
`γ`. The two probe quadratics have the Bezout combination
`(98γ + 104) q₁ - (98γ + 94) q₂ = 4830`. -/
theorem not_oppCrossVanish_e4 [CharZero K] (γ : K) : ¬ OppCrossVanish (elem 4) γ := by
  intro h
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have h1 := crossPoly_e4_punctured (1 : K) γ
  rw [show (fun k ↦ (1 : K) * elem 4 k) = elem 4 from funext fun k ↦ one_mul _,
    h puncturedCoords] at h1
  have h2 := crossPoly_e4_two γ
  rw [h] at h2
  have q1 : 686 * γ ^ 2 + 70 * γ - 81 = 0 := by
    have : (5359375 : K) * (686 * γ ^ 2 + 70 * 1 * γ - 81 * 1 ^ 2) = 0 := by
      linear_combination -h1
    have h0 : (5359375 : K) ≠ 0 := by norm_num
    linear_combination (mul_eq_zero.mp this).resolve_left h0
  have q2 : 686 * γ ^ 2 + 140 * γ - 141 = 0 := by
    have h0 : (-16078125 : K) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h2.symm).resolve_left h0
  have : (4830 : K) = 0 := by
    linear_combination (98 * γ + 104) * q1 - (98 * γ + 94) * q2
  norm_num at this

/-- **No pure opposite** (characteristic `0`): `OppCrossVanish 0 β ↔ β = 0`. -/
theorem oppCrossVanish_zero_iff [CharZero K] (β : K) : OppCrossVanish 0 β ↔ β = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  constructor
  · intro h
    have h1 := crossPoly_oppZero_probe β
    rw [h] at h1
    have : β ^ 8 = 0 := by
      have h2 : (-2 : K) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h1.symm).resolve_left h2
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  · rintro rfl z
    rw [eval_crossPoly_eq_crossG, show homog (A := K) (oppEquation (0 : Fin 9 → K) 0) =
        fun n d ↦ 0 * homog (A := K) (oppEquation (0 : Fin 9 → K) 0) n d by
      funext n d; simp [homog, oppEquation, equation],
      crossG_coeff_smul _ _ (pairHomog_homog _)]
    ring

end ProbesK

/-! ## The leading form -/

section Leading

private theorem oppHomogVal_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a : Fin 9 → A) (β : A) (n d : Fin 8 → A) :
    f (oppHomogVal a β n d) =
      oppHomogVal (fun k ↦ f (a k)) (f β) (fun i ↦ f (n i)) (fun i ↦ f (d i)) := by
  simp only [oppHomogVal, oppH, map_add, map_mul, map_sub, homogVal_map]

variable {K : Type*} [Field K]

open Polynomial in
/-- **Leading form of opposite cross vanishing**: over an infinite field, if `1 ≤ m ≤ 4`,
`α_k = 0` for `k < m` and `OppCrossVanish α β`, then
`OppCrossVanish (α_m e_m) ([m = 4] β)`. Proof over `K[X]`: the dilation identity gives
`X⁷ S = X^(8m) R`, `S = 0` by infinitude, so `R = 0` (cancel `X^(8m)` before specializing),
and `R(0)` is the cross value of the leading form. -/
theorem oppCrossVanish_leading [Infinite K] {α : Fin 9 → K} {β : K} (m : Fin 9)
    (hm1 : 1 ≤ (m : ℕ)) (hm4 : (m : ℕ) ≤ 4) (ha : ∀ k : Fin 9, (k : ℕ) < m → α k = 0)
    (h : OppCrossVanish α β) :
    OppCrossVanish (fun k ↦ α m * elem m k) (if (m : ℕ) = 4 then β else 0) := by
  intro z
  set αX : Fin 9 → K[X] := fun k ↦ Polynomial.C (α k) with hαX
  have haX : ∀ k : Fin 9, (k : ℕ) < m → αX k = 0 := fun k hk ↦ by
    simp [hαX, ha k hk]
  have ht : ∀ n e : Fin 8 → K[X],
      oppHomogVal αX (Polynomial.C β) (fun i ↦ Polynomial.X * n i) e =
        Polynomial.X ^ (m : ℕ) * oppHomogVal (weightShift αX m Polynomial.X)
          (Polynomial.X ^ (4 - (m : ℕ)) * Polynomial.C β) n e := by
    intro n e
    rw [oppHomogVal, oppHomogVal, homogVal_weight haX]
    have hO : oppH (fun i ↦ Polynomial.X * n i) e = Polynomial.X ^ 4 * oppH n e := by
      simp only [oppH]; ring
    rw [hO, show (Polynomial.X : K[X]) ^ 4 =
        Polynomial.X ^ (m : ℕ) * Polynomial.X ^ (4 - (m : ℕ)) by
      rw [← pow_add, Nat.add_sub_cancel' hm4]]
    ring
  have hdil := crossG_dilate 1 (pairAffine_oppHomogVal αX (Polynomial.C β))
    (pairHomog_oppHomogVal αX (Polynomial.C β)) (pairHomog_oppHomogVal _ _) ht
    (fun k ↦ Polynomial.C (z k)) 0 1
  have hS0 : crossG (oppHomogVal αX (Polynomial.C β))
      (fun k ↦ Polynomial.X * Polynomial.C (z k)) 1 0 1 = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom,
      crossG_map _ _ _ (fun n d ↦ oppHomogVal_map _ _ _ n d)]
    have e1 : (fun k ↦ evalRingHom t (Polynomial.X * Polynomial.C (z k))) = fun k ↦ t * z k := by
      ext k
      simp only [coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have e2 : (fun k ↦ evalRingHom t ((1 : Fin 11 → K[X]) k)) = (1 : Fin 11 → K) := by
      ext k; simp
    have e3 : (fun k ↦ evalRingHom t (αX k)) = α := by ext k; simp [hαX]
    rw [e1, e2, e3, show evalRingHom t (Polynomial.C β) = β by simp, ← homog_oppEquation_fun,
      ← eval_crossPoly_eq_crossG]
    exact h _
  have hR0 : crossG (oppHomogVal (weightShift αX m Polynomial.X)
      (Polynomial.X ^ (4 - (m : ℕ)) * Polynomial.C β)) (fun k ↦ Polynomial.C (z k)) 1 0 1 = 0 := by
    have h2 : Polynomial.X ^ (8 * (m : ℕ)) * crossG (oppHomogVal (weightShift αX m Polynomial.X)
        (Polynomial.X ^ (4 - (m : ℕ)) * Polynomial.C β)) (fun k ↦ Polynomial.C (z k)) 1 0 1 =
        0 := by
      rw [← hdil, hS0, mul_zero]
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  have hev := congrArg (Polynomial.eval 0) hR0
  rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom,
    crossG_map _ _ _ (fun n d ↦ oppHomogVal_map _ _ _ n d)] at hev
  have e1 : (fun k ↦ evalRingHom 0 (Polynomial.C (z k))) = z := by ext k; simp
  have e2 : (fun k ↦ evalRingHom (0 : K) ((1 : Fin 11 → K[X]) k)) = (1 : Fin 11 → K) := by
    ext k; simp
  have e3 : (fun k ↦ evalRingHom (0 : K) (weightShift αX m Polynomial.X k)) =
      fun k ↦ α m * elem m k := by
    ext k
    rw [weightShift_map, ← congrFun (weightShift_zero α m) k,
      show (fun j ↦ evalRingHom (0 : K) (αX j)) = α by ext j; simp [hαX],
      show evalRingHom (0 : K) Polynomial.X = 0 by simp]
  have e4 : evalRingHom (0 : K) (Polynomial.X ^ (4 - (m : ℕ)) * Polynomial.C β) =
      if (m : ℕ) = 4 then β else 0 := by
    simp only [coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    split_ifs with h4
    · rw [h4]; simp
    · rw [zero_pow (by omega), zero_mul]
  rw [e1, e2, e3, e4] at hev
  rw [eval_crossPoly_eq_crossG, homog_oppEquation_fun]
  exact hev

end Leading

/-! ## Strata and the S3.S iff -/

section Strata

variable {K : Type*} [Field K]

private theorem diagPoly_coeffG (α : Fin 9 → K) (k : Fin 9) :
    (diagPoly α).coeff k = (Nat.choose 8 k : K) * α k := by
  rw [diagPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    have : (k : ℕ) ≠ j := fun h ↦ hj (Fin.ext h).symm
    simp [this]
  · simp

/-- If `α` vanishes at the indices `0, …, 4`, opposite cross vanishing forces `β = 0`
(characteristic `0`). -/
private theorem beta_eq_zero_of_low [CharZero K] {α : Fin 9 → K} {β : K}
    (hlow : ∀ k : Fin 9, (k : ℕ) ≤ 4 → α k = 0) (h : OppCrossVanish α β) : β = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hl := oppCrossVanish_leading (4 : Fin 9) (by simp) (by simp)
    (fun k hk ↦ hlow k (by simp at hk; omega)) h
  rw [show (fun k ↦ α 4 * elem 4 k) = (0 : Fin 9 → K) by
      ext k; simp [hlow 4 (by simp)],
    show (if ((4 : Fin 9) : ℕ) = 4 then β else 0) = β by simp] at hl
  exact (oppCrossVanish_zero_iff β).mp hl

/-- **Opposite cross vanishing forces `β = 0`** (algebraically closed, characteristic `0`):
`OppCrossVanish α β → β = 0` for every `α`. Proof by translation to a root of the diagonal
polynomial, reversal, shear, scaling and the leading forms of orders `1, …, 4`. -/
theorem beta_eq_zero_of_oppCrossVanish [IsAlgClosed K] [CharZero K] {α : Fin 9 → K} {β : K}
    (h : OppCrossVanish α β) : β = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_cases hA : ∀ k : Fin 9, 1 ≤ (k : ℕ) → α k = 0
  · -- reversal moves the only possible nonzero entry to index `8`
    refine beta_eq_zero_of_low (fun k hk ↦ hA _ ?_) (oppCrossVanish_rev h)
    simp only [Fin.val_rev]
    omega
  push Not at hA
  obtain ⟨k, hk1, hαk⟩ := hA
  have hdeg : (diagPoly α).degree ≠ 0 := by
    intro hd
    have hnd : (diagPoly α).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (p := diagPoly α) (n := k) (by omega)
    rw [diagPoly_coeffG] at hc
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') hαk hc
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  set α' := transl r α with hα'
  have h0' : α' 0 = 0 := by rw [hα', transl_zero]; exact hr
  have h' : OppCrossVanish α' β := oppCrossVanish_transl r h
  by_cases hlow : ∀ k : Fin 9, (k : ℕ) ≤ 4 → α' k = 0
  · exact beta_eq_zero_of_low hlow h'
  push Not at hlow
  classical
  have hex : ∃ m : ℕ, ∃ hm : m ≤ 4, α' ⟨m, by omega⟩ ≠ 0 := by
    obtain ⟨k, hk, hne⟩ := hlow
    exact ⟨k, hk, hne⟩
  obtain ⟨hm4, hmne⟩ := Nat.find_spec hex
  have hbelow : ∀ k : Fin 9, (k : ℕ) < Nat.find hex → α' k = 0 := by
    intro k hk
    by_contra hne
    exact Nat.find_min hex hk ⟨by omega, hne⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have e : (⟨Nat.find hex, by omega⟩ : Fin 9) = 0 := Fin.ext h0
    rw [e] at hmne
    exact hmne h0'
  set M : Fin 9 := ⟨Nat.find hex, by omega⟩ with hM
  by_cases hm1 : Nat.find hex = 1
  · -- order one: shear and scale into the normalized gauge
    have hu : α' 1 ≠ 0 := by
      have := hmne
      rwa [show M = 1 from Fin.ext hm1] at this
    set u := α' 1 with hu_def
    set cc := -α' 2 / (2 * u) with hcc
    set α'' := shear cc α' with hα''
    obtain ⟨s0, s1, s2⟩ := shear_low cc α'
    rw [← hα''] at s0 s1 s2
    have e0 : α'' 0 = 0 := by rw [s0, h0']
    have e1 : α'' 1 = u := by rw [s1, h0', mul_zero, add_zero]
    have e2 : α'' 2 = 0 := by
      rw [s2, h0', mul_zero, add_zero, hcc]
      field_simp
      ring
    set γ : Fin 9 → K := fun k ↦ u⁻¹ * α'' k with hγ
    have b0 : γ 0 = 0 := by simp [hγ, e0]
    have b1 : γ 1 = 1 := by simp [hγ, e1, hu]
    have b2 : γ 2 = 0 := by simp [hγ, e2]
    have hc : OppCrossVanish γ (u⁻¹ * β) :=
      oppCrossVanish_smul u⁻¹ (oppCrossVanish_shear cc h')
    have hb := (beta_eq_zero_of_cross γ (u⁻¹ * β) b0 b1 b2 two_ne_zero (by norm_num)
      (hc _) (hc _) (hc _) (hc _)).1
    exact (mul_eq_zero.mp hb).resolve_left (inv_ne_zero hu)
  · exfalso
    have hl := oppCrossVanish_leading M (by rw [hM]; simp only; omega) (by rw [hM]; exact hm4)
      hbelow h'
    by_cases hm4' : Nat.find hex = 4
    · -- order four: scale to `e₄`
      have hM4 : M = 4 := Fin.ext hm4'
      rw [show (if (M : ℕ) = 4 then β else 0) = β by simp [hM4]] at hl
      have hs := oppCrossVanish_smul (α' M)⁻¹ hl
      rw [show (fun k ↦ (α' M)⁻¹ * (α' M * elem M k)) = elem 4 by
        ext k; rw [← mul_assoc, inv_mul_cancel₀ hmne, one_mul, hM4]] at hs
      exact not_oppCrossVanish_e4 _ hs
    · -- orders two and three: a leading symmetric octic with a root of order `2`–`3`
      rw [show (if (M : ℕ) = 4 then β else 0) = 0 by simp [hM, hm4']] at hl
      have hcv : CrossVanish (fun k ↦ α' M * elem M k) := fun z ↦ by
        rw [← eval_crossPoly_equation, ← oppEquation_zero]
        exact hl z
      refine not_crossVanish_of_order _ M ⟨by rw [hM]; simp only; omega,
        by rw [hM]; simp only; omega⟩ (fun k hk ↦ ?_) ?_ hcv
      · have : k ≠ M := fun e ↦ by rw [e] at hk; exact lt_irrefl _ hk
        simp [elem, this]
      · simpa [elem] using hmne

/-- **S3.S: the opposite-slice iff** (algebraically closed, characteristic `0`):
`GenericAgree (Q_α + β O) ↔ β = 0 ∧ (TwoPowerForm α ∨ TangentForm α)`. The reverse direction
keeps the nonempty regular domain of `GenericAgree`. Scope: the slice `Q_α + β O` of the `(+++)`
class only (not a cover component); not BHCC. -/
theorem oppGenericAgree_iff [IsAlgClosed K] [CharZero K] {α : Fin 9 → K} {β : K} :
    GenericAgree (oppEquation α β) ↔ β = 0 ∧ (TwoPowerForm α ∨ TangentForm α) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  constructor
  · intro h
    have hβ := beta_eq_zero_of_oppCrossVanish (oppCrossVanish_of_genericAgree h)
    subst hβ
    rw [oppEquation_zero] at h
    exact ⟨rfl, genericAgree_iff_twoPowerForm_or_tangentForm.mp h⟩
  · rintro ⟨rfl, h⟩
    rw [oppEquation_zero]
    exact genericAgree_iff_twoPowerForm_or_tangentForm.mpr h

end Strata

end IntegrableSystems.CubeType.SymmetricOctic

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine

/-! ## Project-local Mathlib supplement — lowest-degree transport for coefficient vectors -/

section CoeffForm

variable {A : Type*} [CommRing A]

/-- The homogenized coefficient form `∑_S c_S ∏_{i∈S} n_i ∏_{i∉S} e_i`. Project-local: the
homogenization of `Multiaffine.residual c` with coefficients in any ring. -/
def homogC (c : Finset (Fin 8) → A) (n e : Fin 8 → A) : A :=
  ∑ S : Finset (Fin 8), c S * ((∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, e i)

/-- **Pair-affinity** of `homogC`. -/
theorem pairAffine_homogC (c : Finset (Fin 8) → A) : PairAffine (homogC c) := by
  intro n d x y
  simp only [homogC, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h7 : (7 : Fin 8) ∈ S
  · have h7' : (7 : Fin 8) ∉ Sᶜ := by simpa using h7
    simp only [prod_update_of_mem h7, prod_update_of_notMem h7']
    ring
  · have h7' : (7 : Fin 8) ∈ Sᶜ := by simpa using h7
    simp only [prod_update_of_mem h7', prod_update_of_notMem h7]
    ring

/-- **Pairwise homogeneity** of `homogC`. -/
theorem pairHomog_homogC (c : Finset (Fin 8) → A) : PairHomog (homogC c) := by
  intro w n d
  rw [homogC, homogC, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prod_mul_distrib, prod_mul_distrib, ← prod_mul_prod_compl S w]
  ring

/-- Naturality of `homogC` under ring homomorphisms. -/
theorem homogC_map {B : Type*} [CommRing B] (f : A →+* B) (c : Finset (Fin 8) → A)
    (n e : Fin 8 → A) :
    f (homogC c n e) = homogC (fun S ↦ f (c S)) (fun i ↦ f (n i)) (fun i ↦ f (e i)) := by
  simp only [homogC, map_sum, map_mul, map_prod]

/-- Complementary coefficients `invC c S = c Sᶜ`. -/
def invC (c : Finset (Fin 8) → A) : Finset (Fin 8) → A := fun S ↦ c Sᶜ

/-- **Inversion gauge for coefficient forms**:
`GaugeRelG 0 1 1 0 (homogC c) (homogC (invC c))`. -/
theorem gaugeRelG_invC (c : Finset (Fin 8) → A) :
    GaugeRelG 0 1 1 0 (homogC c) (homogC (invC c)) := by
  intro n e
  rw [show (fun i ↦ (0 : A) * n i + 1 * e i) = e by ext i; ring,
    show (fun i ↦ (1 : A) * n i + 0 * e i) = n by ext i; ring, homogC, homogC]
  refine Fintype.sum_bijective compl compl_involutive.bijective _ _ fun S ↦ ?_
  simp only [invC, compl_compl]
  ring

/-- The homogeneous part of degree `d`: `lowPart c d S = c_S` if `|S| = d`, else `0`. -/
def lowPart (c : Finset (Fin 8) → A) (d : ℕ) : Finset (Fin 8) → A :=
  fun S ↦ if S.card = d then c S else 0

end CoeffForm

section Residual

variable {K : Type*} [Field K]

/-- **Homogenization of a residual**: `homog (residual c) n d = homogC (ι ∘ c) n d` for every
`K`-algebra `A`, `ι = algebraMap K A`. -/
theorem homog_residual {A : Type*} [CommRing A] [Algebra K A] (c : Coefficients (Fin 8) K)
    (n d : Fin 8 → A) :
    homog (residual c) n d = homogC (fun S ↦ algebraMap K A (c S)) n d := by
  simp only [homog, homogC, residual, Multiaffine.monomial, map_sum, map_mul, map_prod, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  set g : Fin 8 → A := fun i ↦ if i ∈ S then 0 else d i - n i with hg
  have key : ∀ T : Finset (Fin 8),
      (∏ i ∈ S, algebraMap K A (boolVec T i)) * ((∏ i ∈ T, n i) * ∏ i ∈ Tᶜ, (d i - n i)) =
        (∏ i ∈ T, n i) * ∏ i ∈ univ \ T, g i := by
    intro T
    rw [← compl_eq_univ_sdiff]
    by_cases hST : S ⊆ T
    · rw [prod_eq_one fun i hi ↦ by simp [boolVec, hST hi], one_mul]
      congr 1
      refine prod_congr rfl fun i hi ↦ ?_
      have : i ∉ S := fun h ↦ (mem_compl.mp hi) (hST h)
      simp [hg, this]
    · obtain ⟨i, hiS, hiT⟩ := not_subset.mp hST
      rw [prod_eq_zero hiS (by simp [boolVec, hiT]), zero_mul,
        prod_eq_zero (mem_compl.mpr hiT) (by simp [hg, hiS]), mul_zero]
  rw [sum_congr rfl fun T _ ↦ key T, ← powerset_univ, ← prod_add, ← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun i hi ↦ by simp [hg, hi]
  · exact prod_congr rfl fun i hi ↦ by simp [hg, mem_compl.mp hi]

private theorem homog_residual_fun (c : Coefficients (Fin 8) K) :
    homog (A := K) (residual c) = homogC c := by
  funext n d
  rw [homog_residual]
  rfl

open Polynomial in
/-- **Lowest-degree transport**: over an infinite field, if `c_S = 0` whenever `|S| < d` and
`C_ij(residual c)` vanishes at every point, then so does `C_ij(residual (lowPart c d))`.
Valid for every `d`. Proof over `K[X]` with the dilation identity, cancelling `X^(8d)` before
specializing at `X = 0`. -/
theorem crossPoly_lowPart_vanish [Infinite K] {c : Coefficients (Fin 8) K} {d : ℕ}
    (hc : ∀ S : Finset (Fin 8), S.card < d → c S = 0) (i j : Fin 4)
    (h : ∀ z : Fin 11 → K, eval z (crossPoly (residual c) i j) = 0) :
    ∀ z : Fin 11 → K, eval z (crossPoly (residual (lowPart c d)) i j) = 0 := by
  intro z
  have ht : ∀ n e : Fin 8 → K[X],
      homogC (fun S ↦ Polynomial.C (c S)) (fun k ↦ Polynomial.X * n k) e =
        Polynomial.X ^ d *
          homogC (fun S ↦ Polynomial.C (c S) * Polynomial.X ^ (S.card - d)) n e := by
    intro n e
    rw [homogC, homogC, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [prod_mul_distrib, prod_const]
    by_cases hS : S.card < d
    · rw [hc S hS]; simp
    · rw [show (Polynomial.X : K[X]) ^ S.card = Polynomial.X ^ d * Polynomial.X ^ (S.card - d) by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
  have hdil := crossG_dilate 1 (pairAffine_homogC _) (pairHomog_homogC _) (pairHomog_homogC _) ht
    (fun k ↦ Polynomial.C (z k)) i j
  have hS0 : crossG (homogC fun S ↦ Polynomial.C (c S))
      (fun k ↦ Polynomial.X * Polynomial.C (z k)) 1 i j = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom,
      crossG_map _ _ _ (fun n e ↦ homogC_map _ _ n e)]
    have e1 : (fun k ↦ evalRingHom t (Polynomial.X * Polynomial.C (z k))) = fun k ↦ t * z k := by
      ext k
      simp only [coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have e2 : (fun k ↦ evalRingHom t ((1 : Fin 11 → K[X]) k)) = (1 : Fin 11 → K) := by
      ext k; simp
    have e3 : (fun S ↦ evalRingHom t (Polynomial.C (c S))) = c := by ext S; simp
    rw [e1, e2, e3, ← homog_residual_fun, ← eval_crossPoly_eq_crossG]
    exact h _
  have hR0 : crossG (homogC fun S ↦ Polynomial.C (c S) * Polynomial.X ^ (S.card - d))
      (fun k ↦ Polynomial.C (z k)) 1 i j = 0 := by
    have h2 : Polynomial.X ^ (8 * d) * crossG (homogC fun S ↦
        Polynomial.C (c S) * Polynomial.X ^ (S.card - d)) (fun k ↦ Polynomial.C (z k)) 1 i j =
        0 := by
      rw [← hdil, hS0, mul_zero]
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  have hev := congrArg (Polynomial.eval 0) hR0
  rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom,
    crossG_map _ _ _ (fun n e ↦ homogC_map _ _ n e)] at hev
  have e1 : (fun k ↦ evalRingHom 0 (Polynomial.C (z k))) = z := by ext k; simp
  have e2 : (fun k ↦ evalRingHom (0 : K) ((1 : Fin 11 → K[X]) k)) = (1 : Fin 11 → K) := by
    ext k; simp
  have e3 : (fun S ↦ evalRingHom (0 : K) (Polynomial.C (c S) * Polynomial.X ^ (S.card - d))) =
      lowPart c d := by
    ext S
    simp only [coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, lowPart]
    split_ifs with hS
    · rw [hS, Nat.sub_self, pow_zero, mul_one]
    · by_cases hlt : S.card < d
      · rw [hc S hlt, zero_mul]
      · rw [zero_pow (by omega), mul_zero]
  rw [e1, e2, e3] at hev
  rw [eval_crossPoly_eq_crossG, homog_residual_fun]
  exact hev

end Residual

end IntegrableSystems.CubeType
