module

public import IntegrableSystems.BHCC.Top4
public import IntegrableSystems.BHCC.Spec
public import IntegrableSystems.Classification.CubeTypeCertificates

/-!
# The 4D cross-polynomial criterion on the 5-cube

This is the four-dimensional analogue of the concrete half of
`Classification/CubeTypeCertificates`. For a multiaffine 16-vertex function `Q`, the forward
test of `BHCC/Top4` is written in the polynomial ring `MvPolynomial (Cube.InitialVertex 4) K`
of the 26 initial values (the ring of `BHCC.Consistent5`):

* `homog4`: Boolean homogenization over the sixteen vertices of the 4-cube, with
  `homog4_one` (interpolation), `homog4_mul`, `homog4_scaled`, `eval_homog4`,
  `homog4_update_top`;
* the certificate polynomials `lowerB4`, `lowerA4`, `upperB4`, `upperA4`, `regPoly4`,
  `crossPoly4` and their evaluation identities `eval_lowerB4`, `eval_lowerA4`,
  `eval_upperB4`, `eval_upperA4`;
* `eval_regPoly4_ne_zero_iff`: `eval a G₄ ≠ 0` iff `ForwardRegular4 Q a`;
* `agree4_iff_cross_eval`: at such a point, `Agree4 Q a` iff every `C₄(i, 0)` vanishes there;
* `genericAgree4_iff`: over an infinite field, `GenericAgree4 Q` iff `G₄ ≠ 0` and all five
  `C₄(i, 0)` are zero;
* `consistent5_of_genericAgree4`: `GenericAgree4 Q` implies `BHCC.Consistent5 Q`.

Scope: a sufficient polynomial criterion for consistency on the 5-cube. The converse
`Consistent5 Q → GenericAgree4 Q` is not claimed (`Consistent5` does not force the ten
forward slopes to be nonzero). No equation is shown consistent or inconsistent here, and
nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — Boolean homogenization on sixteen vertices -/

section Homog4

variable {K : Type*} [Field K]

/-- The `0/1` indicator vector of a set of vertices of the 4-cube. -/
def boolVec4 (S : Finset (Cube.Vertex 4)) : Cube.Vertex 4 → K := fun v ↦ if v ∈ S then 1 else 0

/-- Boolean homogenization `∑_S Q(1_S) ∏_{v∈S} n_v ∏_{v∉S} (d_v - n_v)` of a 16-vertex
function, with values in any commutative `K`-algebra. Project-local: the coefficient
polynomials of the 4D certificates. -/
def homog4 {A : Type*} [CommRing A] [Algebra K A] (Q : (Cube.Vertex 4 → K) → K)
    (n d : Cube.Vertex 4 → A) : A :=
  ∑ S : Finset (Cube.Vertex 4),
    algebraMap K A (Q (boolVec4 S)) * ((∏ v ∈ S, n v) * ∏ v ∈ Sᶜ, (d v - n v))

/-- Replace the coordinates in `T` by the indicator values of `S`. -/
private def rep4 (T S : Finset (Cube.Vertex 4)) (f : Cube.Vertex 4 → K) : Cube.Vertex 4 → K :=
  fun v ↦ if v ∈ T then (if v ∈ S then 1 else 0) else f v

/-- Interpolation over the coordinates of `T`, by induction on `T`. -/
private theorem interp4_aux {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (T : Finset (Cube.Vertex 4)) (f : Cube.Vertex 4 → K) :
    Q f = ∑ S ∈ T.powerset, Q (rep4 T S f) * ((∏ v ∈ S, f v) * ∏ v ∈ T \ S, (1 - f v)) := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    have : rep4 ∅ ∅ f = f := by ext v; simp [rep4]
    simp [this]
  | @insert a T ha ih =>
    rw [ih f, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
    have hrep : rep4 T S f = update (rep4 T S f) a (f a) := by
      rw [eq_comm, update_eq_self_iff]; simp [rep4, ha]
    have h0 : update (rep4 T S f) a 0 = rep4 (insert a T) S f := by
      ext v; by_cases hv : v = a
      · subst hv; simp [rep4, haS]
      · simp [rep4, hv]
    have h1 : update (rep4 T S f) a 1 = rep4 (insert a T) (insert a S) f := by
      ext v; by_cases hv : v = a
      · subst hv; simp [rep4]
      · simp [rep4, hv]
    have hd1 : insert a T \ S = insert a (T \ S) := by
      rw [Finset.insert_sdiff_of_notMem _ haS]
    have hd2 : insert a T \ insert a S = T \ S := by
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
    rw [hrep, hQ, h0, h1, hd1, hd2, Finset.prod_insert haS,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_sdiff.mp h).1)]
    ring

/-- **Boolean interpolation**: a multiaffine `Q` equals its homogenization at `d = 1`.
Project-local: the load-bearing step of the 4D certificate evaluation identities. -/
theorem homog4_one {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q) (f : Cube.Vertex 4 → K) :
    homog4 Q f 1 = Q f := by
  rw [interp4_aux hQ Finset.univ f, homog4, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have : rep4 Finset.univ S f = boolVec4 S := by ext v; simp [rep4, boolVec4]
  simp [this, Finset.compl_eq_univ_sdiff]

/-- Scaling every pair `(n_v, d_v)` by `c_v` scales the homogenization by `∏ c_v`.
Project-local: homogeneity of the 4D certificate polynomials. -/
theorem homog4_mul {A : Type*} [CommRing A] [Algebra K A] (Q : (Cube.Vertex 4 → K) → K)
    (c n d : Cube.Vertex 4 → A) :
    homog4 Q (fun v ↦ c v * n v) (fun v ↦ c v * d v) = (∏ v, c v) * homog4 Q n d := by
  rw [homog4, homog4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∏ v ∈ Sᶜ, (c v * d v - c v * n v) = (∏ v ∈ Sᶜ, c v) * ∏ v ∈ Sᶜ, (d v - n v) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun v _ ↦ by ring
  rw [Finset.prod_mul_distrib, h1, ← Finset.prod_mul_prod_compl S c]
  ring

/-- Homogeneity with the quotient given explicitly: if `n_v = d_v * f_v`, then
`homog4 Q n d = (∏ d_v) * Q f` (no nonvanishing of `d` is needed). Project-local: the 4D
certificate evaluation step. -/
theorem homog4_scaled {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {n d f : Cube.Vertex 4 → K} (hn : ∀ v, n v = d v * f v) :
    homog4 Q n d = (∏ v, d v) * Q f := by
  have h := homog4_mul Q d f 1
  simp only [Pi.one_apply, mul_one] at h
  have hn' : n = fun v ↦ d v * f v := funext hn
  rw [hn', h, homog4_one hQ]

/-- Evaluation commutes with homogenization. Project-local: the 4D certificate evaluation
identities. -/
theorem eval_homog4 {σ : Type*} (Q : (Cube.Vertex 4 → K) → K)
    (n d : Cube.Vertex 4 → MvPolynomial σ K) (z : σ → K) :
    eval z (homog4 Q n d) = homog4 Q (fun v ↦ eval z (n v)) (fun v ↦ eval z (d v)) := by
  simp only [homog4, map_sum, map_mul, map_prod, map_sub, MvPolynomial.algebraMap_eq, eval_C,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- The homogenization is affine in the top pair: `homog4 (…, (x, y)) =
x * homog4 (…, (1, 1)) + (y - x) * homog4 (…, (0, 1))`. Project-local: the upper slope
polynomial, whose top pair is `(1, 0)`. -/
theorem homog4_update_top {A : Type*} [CommRing A] [Algebra K A] (Q : (Cube.Vertex 4 → K) → K)
    (n d : Cube.Vertex 4 → A) (x y : A) :
    homog4 Q (update n top4V x) (update d top4V y) =
      x * homog4 Q (update n top4V 1) (update d top4V 1) +
        (y - x) * homog4 Q (update n top4V 0) (update d top4V 1) := by
  simp only [homog4, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub (p q : A) :
      (fun v ↦ update d top4V p v - update n top4V q v) = update (d - n) top4V (p - q) := by
    ext v; by_cases hv : v = top4V
    · subst hv; simp
    · simp [update_of_ne hv]
  have key (p q : A) :
      (∏ v ∈ S, update n top4V q v) * ∏ v ∈ Sᶜ, (update d top4V p v - update n top4V q v) =
        (if top4V ∈ S then q else p - q) *
          ((∏ v ∈ S \ {top4V}, n v) * ∏ v ∈ Sᶜ \ {top4V}, (d - n) v) := by
    have := hsub p q
    rw [show (∏ v ∈ Sᶜ, (update d top4V p v - update n top4V q v)) =
        ∏ v ∈ Sᶜ, update (d - n) top4V (p - q) v from by rw [← this]]
    by_cases h7 : top4V ∈ S
    · have h7' : top4V ∉ Sᶜ := by simpa using h7
      rw [Finset.prod_update_of_mem h7, Finset.prod_update_of_notMem h7',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem h7']
      simp only [h7, ↓reduceIte]
      ring
    · have h7' : top4V ∈ Sᶜ := by simpa using h7
      rw [Finset.prod_update_of_notMem h7, Finset.prod_update_of_mem h7',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem h7]
      simp only [h7, ↓reduceIte]
      ring
  rw [key, key, key]
  split_ifs <;> ring

end Homog4

/-! ## The certificate polynomials in the 26 initial values -/

noncomputable section Concrete

variable {K : Type*} [Field K]

/-- The polynomial ring of the 26 initial values of the 5-cube. -/
local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-- Inserting a true coordinate into the all-true vertex gives the all-true vertex. -/
theorem insertNth_true_top4 (i : Fin 5) : (Fin.insertNth i true top4V : Cube.Vertex 5) = top5V :=
  (insertNth_eq_top5_iff i true top4V).2 ⟨rfl, rfl⟩

/-- The entries of lower face `j`: the variable of each initial vertex, and `c` at the top. -/
def lowerVec4 (c : 𝓡) (j : Fin 5) (v : Cube.Vertex 4) : 𝓡 :=
  if h : Cube.weight (Fin.insertNth j false v) < 4 then X ⟨_, h⟩ else c

variable (Q : (Cube.Vertex 4 → K) → K)

/-- Constant term `B_j` of lower face `j` in its top value. -/
def lowerB4 (j : Fin 5) : 𝓡 := homog4 Q (lowerVec4 0 j) 1

/-- Slope `A_j` of lower face `j` in its top value. -/
def lowerA4 (j : Fin 5) : 𝓡 := homog4 Q (lowerVec4 1 j) 1 - lowerB4 Q j

/-- Numerators of the upper-face pairs of face `i`: the variable of an initial vertex,
`-B_m` at the weight-four vertex missing coordinate `m`, and `c` at the top. -/
def upperN4 (c : 𝓡) (i : Fin 5) (v : Cube.Vertex 4) : 𝓡 :=
  if h : Cube.weight (Fin.insertNth i true v) < 4 then X ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    -lowerB4 Q (missCoord (Fin.insertNth i true v))
  else c

/-- Denominators of the upper-face pairs of face `i`: `1` at an initial vertex, `A_m` at the
weight-four vertex missing coordinate `m`, and `c` at the top. -/
def upperD4 (c : 𝓡) (i : Fin 5) (v : Cube.Vertex 4) : 𝓡 :=
  if Cube.weight (Fin.insertNth i true v) < 4 then 1
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    lowerA4 Q (missCoord (Fin.insertNth i true v))
  else c

/-- Cleared constant term `B'_i` of upper face `i` (top pair `(0, 1)`). -/
def upperB4 (i : Fin 5) : 𝓡 := homog4 Q (upperN4 Q 0 i) (upperD4 Q 1 i)

/-- Cleared slope `A'_i` of upper face `i` (top pair `(1, 0)`). -/
def upperA4 (i : Fin 5) : 𝓡 := homog4 Q (upperN4 Q 1 i) (upperD4 Q 0 i)

/-- The regularity polynomial `G₄ = (∏_j A_j) (∏_i A'_i)`. -/
def regPoly4 : 𝓡 := (∏ j, lowerA4 Q j) * ∏ i, upperA4 Q i

/-- The cross polynomial `C₄(i, j) = B'_i A'_j - B'_j A'_i`. -/
def crossPoly4 (i j : Fin 5) : 𝓡 := upperB4 Q i * upperA4 Q j - upperB4 Q j * upperA4 Q i

/-- The scale `λ_i(a) = ∏_v eval_a (upperD4 1 i v)` relating the cleared upper polynomials to
the upper face. -/
def upperScale4 (a : Cube.InitialData 4 K) (i : Fin 5) : K :=
  ∏ v, eval a (upperD4 Q 1 i v)

variable {Q}

/-- The placeholder top entry of a lower face is `0`. -/
theorem lower4_update_top (a : Cube.InitialData 4 K) (j : Fin 5) :
    update (lower4 a j) top4V 0 = lower4 a j := by
  rw [update_eq_self_iff]
  simp [lower4, ext0, weight_insertNth_false_top]

/-- The placeholder top entry of an upper face is `0`. -/
theorem upper4_update_top (a : Cube.InitialData 4 K) (i : Fin 5) :
    update (upper4 Q a i) top4V 0 = upper4 Q a i := by
  rw [update_eq_self_iff]
  simp only [upper4, insertNth_true_top4, ext1_top5]

/-- Evaluating the lower entry vector gives the lower face with top entry `eval_a c`. -/
theorem eval_lowerVec4 (a : Cube.InitialData 4 K) (c : 𝓡) (j : Fin 5) :
    (fun v ↦ eval a (lowerVec4 c j v)) = update (lower4 a j) top4V (eval a c) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [lowerVec4, weight_insertNth_false_top]
  · rw [update_of_ne hv]
    have h := lower4_of_ne_top j hv
    simp only [lowerVec4, lower4, ext0, h, dite_true, eval_X]

/-- Evaluation of the lower constant term: `eval_a B_j = Q (lower4 a j)`. -/
theorem eval_lowerB4 (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) (j : Fin 5) :
    eval a (lowerB4 Q j) = Q (lower4 a j) := by
  rw [lowerB4, eval_homog4, eval_lowerVec4, map_zero, lower4_update_top]
  simp only [Pi.one_apply, map_one]
  exact homog4_one hQ _

/-- Evaluation of the lower slope: `eval_a A_j = slope4 Q (lower4 a j)`. -/
theorem eval_lowerA4 (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) (j : Fin 5) :
    eval a (lowerA4 Q j) = slope4 Q (lower4 a j) := by
  rw [lowerA4, map_sub, eval_lowerB4 hQ, slope4, eval_homog4, eval_lowerVec4, map_one,
    lower4_update_top]
  simp only [Pi.one_apply, map_one]
  congr 1
  exact homog4_one hQ _

/-- Off the top, the evaluated upper numerators do not depend on the top entry `c`. -/
private theorem eval_upperN4 (a : Cube.InitialData 4 K) (i : Fin 5) (c : 𝓡) :
    (fun v ↦ eval a (upperN4 Q c i v)) =
      update (fun v ↦ eval a (upperN4 Q 0 i v)) top4V (eval a c) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [upperN4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperN4, h3]
    · simp [upperN4, h4]
    · exact absurd h5 hx

/-- Off the top, the evaluated upper denominators do not depend on the top entry `c`. -/
private theorem eval_upperD4 (a : Cube.InitialData 4 K) (i : Fin 5) (c : 𝓡) :
    (fun v ↦ eval a (upperD4 Q c i v)) =
      update (fun v ↦ eval a (upperD4 Q 0 i v)) top4V (eval a c) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [upperD4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperD4, h3]
    · simp [upperD4, h4]
    · exact absurd h5 hx

/-- Each evaluated upper denominator is `1` or a lower slope, hence nonzero when the lower
slopes are. -/
private theorem eval_upperD4_one_ne_zero (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K)
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) (i : Fin 5) (v : Cube.Vertex 4) :
    eval a (upperD4 Q 1 i v) ≠ 0 := by
  rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
  · simp [upperD4, h3]
  · simp only [upperD4, h4, lt_irrefl, ite_false, ite_true, eval_lowerA4 hQ]
    exact hlow _
  · simp [upperD4, h5, weight_top5]

/-- The evaluated upper pairs are the upper face scaled by the denominators. -/
private theorem upper_scaled4 (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) (i : Fin 5)
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) (c : K) :
    homog4 Q (update (fun v ↦ eval a (upperN4 Q 0 i v)) top4V c)
        (fun v ↦ eval a (upperD4 Q 1 i v)) =
      upperScale4 Q a i * Q (update (upper4 Q a i) top4V c) := by
  rw [homog4_scaled hQ (f := update (upper4 Q a i) top4V c), upperScale4]
  intro v
  by_cases hv : v = top4V
  · subst hv
    simp [upperD4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv, update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperN4, upperD4, upper4, ext1, h3]
    · have hs := hlow (missCoord (Fin.insertNth i true v))
      simp only [upperN4, upperD4, upper4, ext1, h4, lt_irrefl, dite_false,
        ↓reduceIte, map_neg, eval_lowerB4 hQ, eval_lowerA4 hQ, lowerVal4, solve4, lower4_update_top]
      field_simp
    · exact absurd h5 hx

/-- The scale `λ_i(a)` is nonzero when the five lower slopes are. -/
theorem upperScale4_ne_zero (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K)
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) (i : Fin 5) : upperScale4 Q a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ ↦ eval_upperD4_one_ne_zero hQ a hlow i v

/-- Evaluation of the upper constant term: with the lower slopes nonzero,
`eval_a B'_i = λ_i(a) * Q (upper4 Q a i)`. -/
theorem eval_upperB4 (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K)
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) (i : Fin 5) :
    eval a (upperB4 Q i) = upperScale4 Q a i * Q (upper4 Q a i) := by
  have hN := eval_upperN4 (Q := Q) a i 0
  rw [map_zero] at hN
  rw [upperB4, eval_homog4, hN, upper_scaled4 hQ a i hlow, upper4_update_top]

/-- Evaluation of the upper slope: with the lower slopes nonzero,
`eval_a A'_i = λ_i(a) * slope4 Q (upper4 Q a i)`. -/
theorem eval_upperA4 (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K)
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) (i : Fin 5) :
    eval a (upperA4 Q i) = upperScale4 Q a i * slope4 Q (upper4 Q a i) := by
  have hD := eval_upperD4 (Q := Q) a i 1
  rw [map_one] at hD
  rw [upperA4, eval_homog4, eval_upperN4, eval_upperD4, map_one, map_zero, homog4_update_top,
    ← hD, upper_scaled4 hQ a i hlow, upper_scaled4 hQ a i hlow, slope4]
  ring

/-- **The regularity polynomial**: `eval_a G₄ ≠ 0` iff the ten forward solves are regular. -/
theorem eval_regPoly4_ne_zero_iff (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) :
    eval a (regPoly4 Q) ≠ 0 ↔ ForwardRegular4 Q a := by
  rw [ForwardRegular4, regPoly4, map_mul, map_prod, map_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, eval_lowerA4 hQ]
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨hl, fun i ↦ ?_⟩
    have := hu i
    rw [eval_upperA4 hQ a hl i] at this
    exact right_ne_zero_of_mul this
  · rintro ⟨hl, hu⟩
    refine ⟨hl, fun i ↦ ?_⟩
    rw [eval_upperA4 hQ a hl i]
    exact mul_ne_zero (upperScale4_ne_zero hQ a hl i) (hu i)

/-- The computed top of upper face `i` is `-eval_a B'_i / eval_a A'_i` (the scale `λ_i`
cancels). -/
theorem top4_eq_cert (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K)
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) (i : Fin 5) :
    top4 Q a i = -eval a (upperB4 Q i) / eval a (upperA4 Q i) := by
  rw [eval_upperB4 hQ a hlow, eval_upperA4 hQ a hlow, top4, solve4, upper4_update_top, neg_div,
    neg_div, mul_div_mul_left _ _ (upperScale4_ne_zero hQ a hlow i)]

/-- **Agreement at a regular point**: where `G₄` does not vanish, the five tops agree iff every
`C₄(i, 0)` vanishes there. -/
theorem agree4_iff_cross_eval (hQ : MultiAffine4 Q) {a : Cube.InitialData 4 K}
    (ha : eval a (regPoly4 Q) ≠ 0) :
    Agree4 Q a ↔ ∀ i, eval a (crossPoly4 Q i 0) = 0 := by
  obtain ⟨hl, hu⟩ := (eval_regPoly4_ne_zero_iff hQ a).mp ha
  have hA : ∀ i, eval a (upperA4 Q i) ≠ 0 := fun i ↦ by
    rw [eval_upperA4 hQ a hl i]
    exact mul_ne_zero (upperScale4_ne_zero hQ a hl i) (hu i)
  refine forall_congr' fun i ↦ ?_
  rw [top4_eq_cert hQ a hl, top4_eq_cert hQ a hl, crossPoly4, map_sub, map_mul, map_mul,
    neg_div, neg_div, neg_inj, div_eq_div_iff (hA i) (hA 0), sub_eq_zero]

variable (Q) in
/-- **Generic agreement on the 5-cube**: some nonzero polynomial `g` in the 26 initial values
such that every point with `g(a) ≠ 0` is forward-regular and agreeing. -/
def GenericAgree4 : Prop :=
  ∃ g : 𝓡, g ≠ 0 ∧ ∀ a : Cube.InitialData 4 K, eval a g ≠ 0 → ForwardRegular4 Q a ∧ Agree4 Q a

/-- **Exact polynomial criterion for generic agreement on the 5-cube**: over an infinite field,
for multiaffine `Q`, `GenericAgree4 Q` iff `G₄ ≠ 0` and every `C₄(i, 0)` is zero.
Scope: a criterion only; no classification of the `Q` satisfying it. -/
theorem genericAgree4_iff [Infinite K] (hQ : MultiAffine4 Q) :
    GenericAgree4 Q ↔ regPoly4 Q ≠ 0 ∧ ∀ i, crossPoly4 Q i 0 = 0 := by
  constructor
  · rintro ⟨g, hg, hga⟩
    have hG : ∀ a, eval a g ≠ 0 → eval a (regPoly4 Q) ≠ 0 := fun a ha ↦
      (eval_regPoly4_ne_zero_iff hQ a).mpr (hga a ha).1
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hg
    refine ⟨fun h ↦ hG a₀ ha₀ (by rw [h, map_zero]), fun i ↦ ?_⟩
    exact CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun a ha ↦
      (agree4_iff_cross_eval hQ (hG a ha)).mp (hga a ha).2 i
  · rintro ⟨hG, hC⟩
    refine ⟨regPoly4 Q, hG, fun a ha ↦ ⟨(eval_regPoly4_ne_zero_iff hQ a).mp ha, ?_⟩⟩
    rw [agree4_iff_cross_eval hQ ha]
    intro i
    rw [hC i, map_zero]

/-- **Specialization**: under generic agreement every `C₄(i, 0)` vanishes at every point,
including points outside the regular domain. -/
theorem cross4_eval_eq_zero_of_genericAgree4 [Infinite K] (hQ : MultiAffine4 Q)
    (h : GenericAgree4 Q) (a : Cube.InitialData 4 K) (i : Fin 5) :
    eval a (crossPoly4 Q i 0) = 0 := by
  rw [((genericAgree4_iff hQ).mp h).2 i, map_zero]

/-- **Bridge to the BHCC consistency clause**: over an infinite field, generic agreement of a
multiaffine `Q` gives `BHCC.Consistent5 Q`. Scope: a sufficient condition only; the converse
is not claimed, and this is not a BHCC result. -/
theorem consistent5_of_genericAgree4 [Infinite K] (hQ : MultiAffine4 Q)
    (h : GenericAgree4 Q) : Consistent5 Q := by
  obtain ⟨g, hg, hga⟩ := h
  refine ⟨g, CubeType.exists_eval_ne_zero_iff.mpr hg, ?_⟩
  intro p a ha
  exact consistentOn_forwardRegular4 hQ p a (hga a ha)

end Concrete

end IntegrableSystems.BHCC
