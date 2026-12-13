module

public import IntegrableSystems.Examples.MixedDifference
public import IntegrableSystems.Classification.Multiaffine
public import IntegrableSystems.Classification.PlusClass

/-!
# The all-dimensional multiplicative mixed-difference control

The equation `∏_{|v| even} f_v = ∏_{|v| odd} f_v` on the `2^n` vertices of the `n`-cube.

Scope (owner-requested specification control, 2026-10-18). The equation is multi-affine
(`residual_eq_multiaffine`), nonlinear for `n ≥ 2` (`not_affine`), uniquely solvable at every
vertex with a nonzero solution on nonzero data (`fill_residual_zero_iff`, `missingValue_ne_zero`,
`singleSite_consistent`), fully consistent on the `(n+1)`-cube in every dimension on nonzero
initial data (`consistent`, `completion_ne_zero`), and reduces to the same equation in dimension
`n − 1` for the ratios along any direction (`equation_iff_ratio`). For `n = 3` it is
Tsarev–Wolf (11)₊ up to sign (`residual_three`). For `n = 4`, over an infinite field, it is not
a Möbius image of a linear 16-point equation on any cofinite-valued, pole-free, nonzero domain
(`not_mobiusLinearOn`; equivalence only on a smaller Zariski-open set is not excluded).

Hence it is a consistent, uniquely solvable, nonlinear multi-affine equation in every dimension
that reduces to dimension `n − 1`; any essential-dimension clause must reject it explicitly.
This is a specification control: it is not a BHCC result and not an essential-dimension decision.
-/

@[expose] public section

namespace IntegrableSystems.MultiplicativeMixedDifference

open scoped BigOperators
open Cube

section Ring

variable {K : Type*} [CommRing K]

/-- The even vertices of the `n`-cube. -/
def evens (n : ℕ) : Finset (Vertex n) := Finset.univ.filter fun v ↦ Even (Cube.weight v)

/-- The odd vertices of the `n`-cube. -/
def odds (n : ℕ) : Finset (Vertex n) := Finset.univ.filter fun v ↦ ¬ Even (Cube.weight v)

/-- The product over the even vertices. -/
def evenProd {n : ℕ} (f : Vertex n → K) : K := ∏ v ∈ evens n, f v

/-- The product over the odd vertices. -/
def oddProd {n : ℕ} (f : Vertex n → K) : K := ∏ v ∈ odds n, f v

/-- The multiplicative mixed-difference residual: even product minus odd product. -/
def residual {n : ℕ} (f : Vertex n → K) : K := evenProd f - oddProd f

/-- The same scalar relation in the common oriented cube interface. -/
def equation (n : ℕ) : Cube.Equation n Unit K := fun _ f ↦ residual f = 0

/-- Membership in the even vertices. -/
@[simp] theorem mem_evens {n : ℕ} (v : Vertex n) : v ∈ evens n ↔ Even (Cube.weight v) := by
  simp [evens]

/-- Membership in the odd vertices. -/
@[simp] theorem mem_odds {n : ℕ} (v : Vertex n) : v ∈ odds n ↔ ¬ Even (Cube.weight v) := by
  simp [odds]

/-- The residual is affine in each vertex value, with the explicit coefficient. -/
theorem residual_update {n : ℕ} (f : Vertex n → K) (v : Vertex n) (y : K) :
    residual (Function.update f v y) =
      if Even (Cube.weight v) then y * ∏ w ∈ (evens n).erase v, f w - oddProd f
      else evenProd f - y * ∏ w ∈ (odds n).erase v, f w := by
  split_ifs with hv
  · have hm : v ∈ evens n := (mem_evens v).mpr hv
    have hn : v ∉ odds n := by simp [hv]
    rw [residual, evenProd, oddProd, oddProd, Finset.prod_update_of_mem hm,
      Finset.prod_update_of_notMem hn, Finset.sdiff_singleton_eq_erase]
  · have hm : v ∈ odds n := (mem_odds v).mpr hv
    have hn : v ∉ evens n := by simp [hv]
    rw [residual, evenProd, oddProd, evenProd, Finset.prod_update_of_mem hm,
      Finset.prod_update_of_notMem hn, Finset.sdiff_singleton_eq_erase]

/-- The multi-affine coefficients: `+1` on the even support, `−1` on the odd support. -/
def coefficients (n : ℕ) : Multiaffine.Coefficients (Vertex n) K := fun S ↦
  (if S = evens n then 1 else 0) - (if S = odds n then 1 else 0)

/-- The residual is the multi-affine ansatz with the two parity supports. -/
theorem residual_eq_multiaffine {n : ℕ} (f : Vertex n → K) :
    residual f = Multiaffine.residual (coefficients n) f := by
  simp [Multiaffine.residual, coefficients, sub_mul, ite_mul, Finset.sum_sub_distrib,
    Multiaffine.monomial, residual, evenProd, oddProd]

/-- The zero vertex. -/
def bot (n : ℕ) : Vertex n := fun _ ↦ false

/-- The equation is not affine once `n ≥ 2`, over every nontrivial commutative ring. -/
theorem not_affine [Nontrivial K] {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (c₀ : K) (ℓ : Vertex n → K), ∀ f : Vertex n → K,
      residual f = c₀ + ∑ v, ℓ v * f v := by
  rintro ⟨c₀, ℓ, h⟩
  let v₀ : Vertex n := bot n
  let w₀ : Vertex n := fun j ↦ decide (j.val < 2)
  have hw₀ : Cube.weight w₀ = 2 := by
    simp only [Cube.weight, w₀, decide_eq_true_eq]
    rw [Fin.card_filter_val_lt]
    omega
  have hv₀ : Cube.weight v₀ = 0 := by simp [v₀, bot, Cube.weight]
  have hne : v₀ ≠ w₀ := by
    intro he
    have := congrArg Cube.weight he
    omega
  let F : K → K → Vertex n → K := fun s t ↦ Function.update (Function.update 1 v₀ s) w₀ t
  have hR (s t : K) : residual (F s t) = t * s - 1 := by
    have hwe : Even (Cube.weight w₀) := by rw [hw₀]; decide
    have hve : Even (Cube.weight v₀) := by rw [hv₀]; decide
    rw [residual_update, ite_eq_left hwe]
    have hm : v₀ ∈ (evens n).erase w₀ := Finset.mem_erase.mpr ⟨hne, (mem_evens _).mpr hve⟩
    have hn' : v₀ ∉ odds n := by simp [hve]
    rw [Finset.prod_update_of_mem hm, oddProd, Finset.prod_update_of_notMem hn']
    simp
  have hA (s t : K) : c₀ + ∑ v, ℓ v * F s t v =
      (c₀ + ∑ v, ℓ v) + (s - 1) * ℓ v₀ + (t - 1) * ℓ w₀ := by
    have hF : ∀ v, F s t v = 1 + (if v = v₀ then s - 1 else 0) + (if v = w₀ then t - 1 else 0) := by
      intro v
      by_cases h1 : v = w₀
      · subst h1; simp [F, hne.symm]
      · by_cases h2 : v = v₀
        · subst h2; simp [F, h1]
        · simp [F, h1, h2]
    simp only [hF, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_one]
    ring
  have h11 := h (F 1 1)
  have h10 := h (F 1 0)
  have h01 := h (F 0 1)
  have h00 := h (F 0 0)
  rw [hR, hA] at h11 h10 h01 h00
  have : (1 : K) = 0 := by linear_combination h11 - h10 - h01 + h00
  exact one_ne_zero this

end Ring

section Field

variable {K : Type*} [Field K]

/-! ## (B) Every-site unique solvability -/

/-- The coefficient of the value at `v`: the product over the other vertices of its parity. -/
def sameProd {n : ℕ} (f : Vertex n → K) (v : Vertex n) : K :=
  if Even (Cube.weight v) then ∏ w ∈ (evens n).erase v, f w else ∏ w ∈ (odds n).erase v, f w

/-- The product over the vertices of the parity opposite to `v`. -/
def oppProd {n : ℕ} (f : Vertex n → K) (v : Vertex n) : K :=
  if Even (Cube.weight v) then oddProd f else evenProd f

/-- The value at `v` solving the equation, computed from the values at the other vertices. -/
def solveAt {n : ℕ} (f : Vertex n → K) (v : Vertex n) : K := oppProd f v / sameProd f v

/-- The coefficient is nonzero when the other values are nonzero. -/
theorem sameProd_ne_zero {n : ℕ} (f : Vertex n → K) (v : Vertex n)
    (hf : ∀ w, w ≠ v → f w ≠ 0) : sameProd f v ≠ 0 := by
  unfold sameProd
  split_ifs <;>
  · exact Finset.prod_ne_zero_iff.mpr fun w hw ↦ hf w (Finset.ne_of_mem_erase hw)

/-- The opposite-parity product is nonzero when the other values are nonzero. -/
theorem oppProd_ne_zero {n : ℕ} (f : Vertex n → K) (v : Vertex n)
    (hf : ∀ w, w ≠ v → f w ≠ 0) : oppProd f v ≠ 0 := by
  unfold oppProd oddProd evenProd
  split_ifs with hv
  · refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ hf w ?_
    rintro rfl
    exact (mem_odds w).mp hw hv
  · refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ hf w ?_
    rintro rfl
    exact hv ((mem_evens w).mp hw)

/-- The value at one vertex is uniquely determined when the other values are nonzero. -/
theorem residual_update_eq_zero_iff {n : ℕ} (f : Vertex n → K) (v : Vertex n)
    (hf : ∀ w, w ≠ v → f w ≠ 0) (y : K) :
    residual (Function.update f v y) = 0 ↔ y = solveAt f v := by
  have hs := sameProd_ne_zero f v hf
  rw [residual_update, solveAt, eq_div_iff hs]
  unfold sameProd oppProd at *
  split_ifs at * with hv
  · constructor <;> intro h <;> linear_combination h
  · constructor <;> intro h <;> linear_combination -h

/-- The solved value is nonzero when all other values are nonzero. -/
theorem solveAt_ne_zero {n : ℕ} (f : Vertex n → K) (v : Vertex n)
    (hf : ∀ w, w ≠ v → f w ≠ 0) : solveAt f v ≠ 0 :=
  div_ne_zero (oppProd_ne_zero f v hf) (sameProd_ne_zero f v hf)

/-- Two solutions agreeing off one vertex, with nonzero values there, agree everywhere. -/
theorem eq_of_residual_eq_zero {n : ℕ} (f g : Vertex n → K) (v : Vertex n)
    (hf : residual f = 0) (hg : residual g = 0) (ho : ∀ w, w ≠ v → f w = g w)
    (hn : ∀ w, w ≠ v → f w ≠ 0) : f = g := by
  have hf' : f = Function.update f v (f v) := (Function.update_eq_self v f).symm
  have hg' : g = Function.update f v (g v) := by
    funext w
    by_cases hw : w = v
    · subst w; simp
    · simp [Function.update_of_ne hw, ho w hw]
  have h1 := (residual_update_eq_zero_iff f v hn (f v)).mp (hf' ▸ hf)
  have h2 := (residual_update_eq_zero_iff f v hn (g v)).mp (hg' ▸ hg)
  calc f = Function.update f v (f v) := hf'
    _ = Function.update f v (g v) := by rw [h1, h2]
    _ = g := hg'.symm

/-- Explicit missing-vertex value: the product of the opposite parity divided by the product
of the other vertices of the same parity. -/
def missingValue {n : ℕ} (v : Vertex n) (a : Configuration (SingleSite.InputSite v) K) : K :=
  solveAt (SingleSite.fill a 1) v

/-- Inserting a missing value is updating the field filled with `1`. -/
theorem fill_eq_update {n : ℕ} (v : Vertex n) (a : Configuration (SingleSite.InputSite v) K)
    (y : K) : SingleSite.fill a y = Function.update (SingleSite.fill a 1) v y := by
  funext w
  by_cases hw : w = v
  · subst w; simp
  · simp [SingleSite.fill, hw]

/-- Filling nonzero data with `1` gives a nowhere-zero field. -/
theorem fill_one_ne_zero {n : ℕ} (v : Vertex n) (a : Configuration (SingleSite.InputSite v) K)
    (ha : ∀ w, a w ≠ 0) (w : Vertex n) : SingleSite.fill a 1 w ≠ 0 := by
  by_cases hw : w = v
  · subst w; simp
  · simpa [SingleSite.fill, hw] using ha ⟨w, hw⟩

/-- The missing-vertex equation on nonzero data is equivalent to its explicit unique solution. -/
theorem fill_residual_zero_iff {n : ℕ} (v : Vertex n)
    (a : Configuration (SingleSite.InputSite v) K) (ha : ∀ w, a w ≠ 0) (y : K) :
    residual (SingleSite.fill a y) = 0 ↔ y = missingValue v a := by
  rw [fill_eq_update, missingValue]
  exact residual_update_eq_zero_iff _ v (fun w _ ↦ fill_one_ne_zero v a ha w) y

/-- The missing value on nonzero data is nonzero. -/
theorem missingValue_ne_zero {n : ℕ} (v : Vertex n)
    (a : Configuration (SingleSite.InputSite v) K) (ha : ∀ w, a w ≠ 0) :
    missingValue v a ≠ 0 :=
  solveAt_ne_zero _ v (fun w _ ↦ fill_one_ne_zero v a ha w)

/-- Every-site unique completion on nonzero data, in the shared completion-problem interface. -/
theorem singleSite_consistent (n : ℕ) (v : Vertex n) :
    (SingleSite.problem (equation n (K := K)) v (fun _ a ↦ ∀ w, a w ≠ 0)).Consistent := by
  intro p a ha
  apply (SingleSite.unique_completion_iff _ v _ p a).mpr
  refine ⟨missingValue v a, (fill_residual_zero_iff v a ha _).mpr rfl, ?_⟩
  intro y hy
  exact (fill_residual_zero_iff v a ha y).mp hy

/-! ## (C) Multiplicative form and splitting along a direction -/

/-- The integer sign `(-1)^|v|` of a vertex. -/
def sign {n : ℕ} (v : Vertex n) : ℤ := (-1) ^ Cube.weight v

/-- The signed power is the value at even vertices and its inverse at odd ones. -/
theorem zpow_sign {n : ℕ} (x : K) (v : Vertex n) :
    x ^ sign v = if Even (Cube.weight v) then x else x⁻¹ := by
  split_ifs with h
  · simp [sign, h.neg_one_pow]
  · simp [sign, (Nat.not_even_iff_odd.mp h).neg_one_pow]

/-- The signed product is the even product over the odd product. -/
theorem prod_zpow_eq {n : ℕ} (f : Vertex n → K) :
    ∏ v, f v ^ sign v = evenProd f * (oddProd f)⁻¹ := by
  simp only [zpow_sign]
  rw [Finset.prod_ite, Finset.prod_inv_distrib]
  rfl

/-- On nonzero fields the equation is `∏ f_v ^ (-1)^|v| = 1`. -/
theorem residual_eq_zero_iff_prod_zpow {n : ℕ} (f : Vertex n → K) (hf : ∀ v, f v ≠ 0) :
    residual f = 0 ↔ ∏ v, f v ^ sign v = 1 := by
  have ho : oddProd f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf v
  rw [prod_zpow_eq, mul_inv_eq_one₀ ho, residual, sub_eq_zero]

/-- Inserting a true bit negates the sign. -/
theorem sign_insertNth {n : ℕ} (i : Fin (n + 1)) (b : Bool) (u : Vertex n) :
    sign (Fin.insertNth i b u) = if b then -sign u else sign u := by
  cases b <;> simp [sign, MixedDifference.weight_insertNth, pow_add]

/-- Splitting the signed product along a direction into its two opposite faces. -/
theorem prod_zpow_split {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    ∏ v, f v ^ sign v = ∏ u : Vertex n,
      f (Fin.insertNth i false u) ^ sign u * f (Fin.insertNth i true u) ^ (-sign u) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Bool) i).prod_comp, Fintype.prod_prod_type,
    Fintype.prod_bool, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  simp [Fin.insertNthEquiv, sign_insertNth, mul_comm]

/-- The signed product is the lower-face product over the upper-face product. -/
theorem prod_zpow_face {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    ∏ v, f v ^ sign v = (∏ u, MixedDifference.face f i false u ^ sign u) *
      (∏ u, MixedDifference.face f i true u ^ sign u)⁻¹ := by
  rw [prod_zpow_split f i, Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  simp [MixedDifference.face, zpow_neg]

/-! ## (D) One-direction reduction to the ratios -/

/-- The ratio field along direction `i`: upper face value over lower face value. -/
def ratio {n : ℕ} (f : Vertex (n + 1) → K) (i : Fin (n + 1)) : Vertex n → K :=
  fun u ↦ f (Fin.insertNth i true u) / f (Fin.insertNth i false u)

/-- On nonzero fields, the `(n+1)`-dimensional equation is the `n`-dimensional equation for the
ratios along any direction. -/
theorem equation_iff_ratio {n : ℕ} (f : Vertex (n + 1) → K) (hf : ∀ v, f v ≠ 0)
    (i : Fin (n + 1)) (p : Fin (n + 1) → Unit) :
    equation (n + 1) p f ↔ equation n (fun j ↦ p (i.succAbove j)) (ratio f i) := by
  change residual f = 0 ↔ residual (ratio f i) = 0
  have hr : ∀ u, ratio f i u ≠ 0 := fun u ↦ div_ne_zero (hf _) (hf _)
  rw [residual_eq_zero_iff_prod_zpow f hf, residual_eq_zero_iff_prod_zpow _ hr]
  have he : ∏ u, ratio f i u ^ sign u = (∏ v, f v ^ sign v)⁻¹ := by
    rw [prod_zpow_split f i, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [ratio, zpow_neg, div_eq_mul_inv, mul_zpow]
  rw [he, inv_eq_one]

/-! ## (C) Full consistency in every dimension -/

/-- Extend nonzero lower-layer data by `1` at the remaining vertices. -/
def initialExtension {n : ℕ} (a : Cube.InitialData n K) : Vertex (n + 1) → K :=
  fun v ↦ if h : Cube.weight v < n then a ⟨v, h⟩ else 1

/-- The extension of nonzero data is nowhere zero. -/
theorem initialExtension_ne_zero {n : ℕ} (a : Cube.InitialData n K) (ha : ∀ v, a v ≠ 0)
    (v : Vertex (n + 1)) : initialExtension a v ≠ 0 := by
  unfold initialExtension
  split_ifs
  · exact ha _
  · exact one_ne_zero

/-- Distinct directions have distinct lower-face maxima. -/
theorem lowerTop_injective {n : ℕ} {i j : Fin (n + 1)}
    (h : MixedDifference.lowerTop i = MixedDifference.lowerTop j) : i = j := by
  by_contra hij
  have hi := congrFun h i
  rw [MixedDifference.lowerTop_apply_ne j i hij] at hi
  simp [MixedDifference.lowerTop] at hi

/-- A lower-face vertex other than the face top is no lower-face maximum. -/
theorem insertNth_false_ne_lowerTop {n : ℕ} (i j : Fin (n + 1)) (u : Vertex n)
    (hu : u ≠ MixedDifference.top n) : Fin.insertNth i false u ≠ MixedDifference.lowerTop j := by
  intro he
  by_cases hij : i = j
  · subst j
    exact hu (Fin.insertNth_injective2 he).2
  · have ha := congrFun he i
    simp [MixedDifference.lowerTop_apply_ne j i hij] at ha

/-- The top vertex lies on no lower face. -/
theorem insertNth_false_ne_top {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) :
    Fin.insertNth i false u ≠ MixedDifference.top (n + 1) := by
  intro he
  have ha := congrFun he i
  simp [MixedDifference.top] at ha

/-- Solve every lower face at its top vertex `lowerTop i`, independently. -/
noncomputable def lowerFill {n : ℕ} (g : Vertex (n + 1) → K) : Vertex (n + 1) → K :=
  fun v ↦ if h : ∃ i, v = MixedDifference.lowerTop i then
    solveAt (MixedDifference.face g h.choose false) (MixedDifference.top n) else g v

/-- The lower fill at `lowerTop i` solves the face `(i, false)`. -/
theorem lowerFill_lowerTop {n : ℕ} (g : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    lowerFill g (MixedDifference.lowerTop i) =
      solveAt (MixedDifference.face g i false) (MixedDifference.top n) := by
  have h : ∃ j, MixedDifference.lowerTop i = MixedDifference.lowerTop j := ⟨i, rfl⟩
  rw [lowerFill, dite_eq_left h, ← lowerTop_injective h.choose_spec]

/-- The lower fill leaves every other vertex unchanged. -/
theorem lowerFill_of_ne {n : ℕ} (g : Vertex (n + 1) → K) (v : Vertex (n + 1))
    (hv : ∀ i, v ≠ MixedDifference.lowerTop i) : lowerFill g v = g v := by
  rw [lowerFill, dite_eq_right (by simpa using hv)]

/-- Each lower face of the lower fill is its one-vertex solution at the face top. -/
theorem face_lowerFill {n : ℕ} (g : Vertex (n + 1) → K) (i : Fin (n + 1)) :
    MixedDifference.face (lowerFill g) i false =
      Function.update (MixedDifference.face g i false) (MixedDifference.top n)
        (solveAt (MixedDifference.face g i false) (MixedDifference.top n)) := by
  funext u
  by_cases hu : u = MixedDifference.top n
  · subst u
    simp only [Function.update_self]
    exact lowerFill_lowerTop g i
  · rw [Function.update_of_ne hu]
    exact lowerFill_of_ne g _ fun j ↦ insertNth_false_ne_lowerTop i j u hu

/-- The lower fill of a nowhere-zero field is nowhere zero. -/
theorem lowerFill_ne_zero {n : ℕ} (g : Vertex (n + 1) → K) (hg : ∀ v, g v ≠ 0)
    (v : Vertex (n + 1)) : lowerFill g v ≠ 0 := by
  unfold lowerFill
  split_ifs
  · exact solveAt_ne_zero _ _ fun w _ ↦ hg _
  · exact hg v

/-- The explicit full-cube completion: independent lower-face solutions, then the top vertex. -/
noncomputable def completion {n : ℕ} (a : Cube.InitialData n K) : Vertex (n + 1) → K :=
  Function.update (lowerFill (initialExtension a)) (MixedDifference.top (n + 1))
    (solveAt (lowerFill (initialExtension a)) (MixedDifference.top (n + 1)))

/-- The completion is nonzero at every vertex on nonzero initial data. -/
theorem completion_ne_zero {n : ℕ} (a : Cube.InitialData n K) (ha : ∀ v, a v ≠ 0)
    (v : Vertex (n + 1)) : completion a v ≠ 0 := by
  have hl := lowerFill_ne_zero _ (initialExtension_ne_zero a ha)
  by_cases hv : v = MixedDifference.top (n + 1)
  · subst v
    simp only [completion, Function.update_self]
    exact solveAt_ne_zero _ _ fun w _ ↦ hl w
  · rw [completion, Function.update_of_ne hv]
    exact hl v

/-- An initial vertex is not the top. -/
theorem ne_top_of_initial {n : ℕ} (v : Vertex (n + 1)) (hv : Cube.weight v < n) :
    v ≠ MixedDifference.top (n + 1) := by
  rintro rfl
  rw [MixedDifference.weight_top] at hv
  omega

/-- An initial vertex is no lower-face maximum. -/
theorem ne_lowerTop_of_initial {n : ℕ} (v : Vertex (n + 1)) (hv : Cube.weight v < n)
    (i : Fin (n + 1)) : v ≠ MixedDifference.lowerTop i := by
  rintro rfl
  rw [MixedDifference.weight_lowerTop] at hv
  omega

/-- The completion preserves every prescribed datum. -/
theorem completion_initial {n : ℕ} (a : Cube.InitialData n K) (v : Cube.InitialVertex n) :
    completion a v.val = a v := by
  rw [completion, Function.update_of_ne (ne_top_of_initial _ v.property),
    lowerFill_of_ne _ _ (ne_lowerTop_of_initial _ v.property)]
  simp [initialExtension, v.property]

/-- The top correction does not affect the lower faces. -/
theorem face_completion_false {n : ℕ} (a : Cube.InitialData n K) (i : Fin (n + 1)) :
    MixedDifference.face (completion a) i false =
      MixedDifference.face (lowerFill (initialExtension a)) i false := by
  funext u
  exact Function.update_of_ne (insertNth_false_ne_top i u) _ _

/-- Faces of a nowhere-zero field are nowhere zero. -/
theorem face_ne_zero {n : ℕ} (f : Vertex (n + 1) → K) (hf : ∀ v, f v ≠ 0) (i : Fin (n + 1))
    (b : Bool) (u : Vertex n) : MixedDifference.face f i b u ≠ 0 := hf _

/-- The explicit completion satisfies all `2(n+1)` face equations on nonzero data. -/
theorem completion_faces {n : ℕ} (p : Fin (n + 1) → Unit) (a : Cube.InitialData n K)
    (ha : ∀ v, a v ≠ 0) : Cube.SatisfiesFaces (equation n) p (completion a) := by
  have h0 := initialExtension_ne_zero a ha
  have hl := lowerFill_ne_zero _ h0
  have hc := completion_ne_zero a ha
  have hlow : ∀ i, residual (MixedDifference.face (completion a) i false) = 0 := by
    intro i
    rw [face_completion_false, face_lowerFill]
    exact (residual_update_eq_zero_iff _ _ (fun w _ ↦ face_ne_zero _ h0 i false w) _).mpr rfl
  have hfull : residual (completion a) = 0 :=
    (residual_update_eq_zero_iff _ _ (fun w _ ↦ hl w) _).mpr rfl
  intro i b
  change residual (MixedDifference.face (completion a) i b) = 0
  cases b
  · exact hlow i
  · have hz := (residual_eq_zero_iff_prod_zpow _ hc).mp hfull
    have hz0 := (residual_eq_zero_iff_prod_zpow _ (face_ne_zero _ hc i false)).mp (hlow i)
    rw [prod_zpow_face _ i, hz0, one_mul, inv_eq_one] at hz
    exact (residual_eq_zero_iff_prod_zpow _ (face_ne_zero _ hc i true)).mpr hz

/-- Full cube consistency in every dimension, over every field, on nonzero initial data. -/
theorem consistent (n : ℕ) :
    Cube.ConsistentOn (equation n (K := K)) (fun _ a ↦ ∀ v, a v ≠ 0) := by
  intro p a ha
  refine ⟨completion a, ⟨completion_initial a, completion_faces p a ha⟩, ?_⟩
  intro g ⟨hgi, hgf⟩
  change ∀ i b, residual (MixedDifference.face g i b) = 0 at hgf
  have hcf : ∀ i b, residual (MixedDifference.face (completion a) i b) = 0 :=
    completion_faces p a ha
  have hc := completion_ne_zero a ha
  have hinit : ∀ v, Cube.weight v < n → g v = completion a v := fun v hv ↦
    (hgi ⟨v, hv⟩).trans (completion_initial a ⟨v, hv⟩).symm
  have hlow : ∀ i, MixedDifference.face (completion a) i false =
      MixedDifference.face g i false := by
    intro i
    apply eq_of_residual_eq_zero _ _ (MixedDifference.top n) (hcf i false) (hgf i false)
    · intro u hu
      have hw : Cube.weight u < n := by
        have hle := MixedDifference.weight_le u
        have hne : Cube.weight u ≠ n := fun h ↦ hu ((MixedDifference.weight_eq_dimension u).mp h)
        omega
      exact (hinit _ (by simpa [MixedDifference.weight_insertNth] using hw)).symm
    · exact fun u _ ↦ face_ne_zero _ hc i false u
  have ho : ∀ v, v ≠ MixedDifference.top (n + 1) → completion a v = g v := by
    intro v hv
    obtain ⟨i, hi⟩ := MixedDifference.exists_false_of_ne_top v hv
    have he : v = Fin.insertNth i false (Fin.removeNth i v) :=
      Fin.eq_insertNth_iff.mpr ⟨hi, rfl⟩
    rw [he]
    exact congrFun (hlow i) (Fin.removeNth i v)
  have hup : MixedDifference.face (completion a) 0 true = MixedDifference.face g 0 true := by
    apply eq_of_residual_eq_zero _ _ (MixedDifference.top n) (hcf 0 true) (hgf 0 true)
    · intro u hu
      apply ho
      intro he
      apply hu
      funext j
      have := congrFun he ((0 : Fin (n + 1)).succAbove j)
      simpa [MixedDifference.top] using this
    · exact fun u _ ↦ face_ne_zero _ hc 0 true u
  funext v
  by_cases hv : v = MixedDifference.top (n + 1)
  · have := congrFun hup (MixedDifference.top n)
    have ht : Fin.insertNth 0 true (MixedDifference.top n) = MixedDifference.top (n + 1) := by
      funext j
      refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [MixedDifference.top]
    simp only [MixedDifference.face, ht] at this
    rw [hv]
    exact this.symm
  · exact (ho v hv).symm

/-! ## (E) Dimension three: Tsarev–Wolf (11)₊ -/

/-- The cube-type vertex order `(x, x_a, x_b, x_c, x_ab, x_ac, x_bc, x_abc)`. -/
def enc3 : Fin 8 → Vertex 3 :=
  ![![false, false, false], ![true, false, false], ![false, true, false], ![false, false, true],
    ![true, true, false], ![true, false, true], ![false, true, true], ![true, true, true]]

/-- The even vertices of the 3-cube in the cube-type order. -/
theorem evens_three : evens 3 = {enc3 0, enc3 4, enc3 5, enc3 6} := by decide

/-- The odd vertices of the 3-cube in the cube-type order. -/
theorem odds_three : odds 3 = {enc3 1, enc3 2, enc3 3, enc3 7} := by decide

/-- In dimension three the equation is Tsarev–Wolf (11)₊ up to sign. -/
theorem residual_three (f : Vertex 3 → K) :
    residual f = -CubeType.tetraModel 1 (f ∘ enc3) := by
  rw [residual, evenProd, oddProd, evens_three, odds_three]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide)]
  simp only [CubeType.tetraModel, Function.comp]
  ring

/-! ## (F) Not a Möbius image of a linear equation in dimension four -/

/-- The four-dimensional equation has the same zero set as a linear 16-point equation in the
Möbius coordinate `μ(x) = (ax+b)/(cx+d)`, on every nonzero, pole-free field avoiding `S`. -/
def MobiusLinearOn (S : Finset K) : Prop :=
  ∃ a b c d : K, a * d - b * c ≠ 0 ∧ ∃ (c₀ : K) (ℓ : Vertex 4 → K), ∀ f : Vertex 4 → K,
    (∀ v, f v ≠ 0 ∧ f v ∉ S ∧ c * f v + d ≠ 0) →
      (residual f = 0 ↔ c₀ + ∑ v, ℓ v * ((a * f v + b) / (c * f v + d)) = 0)

/-- Over an infinite field, the four-dimensional equation is not a Möbius image of a linear
equation on any cofinite-valued, pole-free, nonzero domain. (Equivalence of zero sets only on
a smaller Zariski-open set is not excluded.) -/
theorem not_mobiusLinearOn [Infinite K] (S : Finset K) : ¬ MobiusLinearOn S := by
  classical
  rintro ⟨a, b, c, d, hdet, c₀, ℓ, hmob⟩
  set μ : K → K := fun x ↦ (a * x + b) / (c * x + d) with hμ
  set T : Finset K := insert 0 (insert (-d / c) S) with hT
  have hd : c = 0 → d ≠ 0 := by
    rintro rfl rfl
    simp at hdet
  have hgood : ∀ x, x ∉ T → x ≠ 0 ∧ x ∉ S ∧ c * x + d ≠ 0 := by
    intro x hx
    simp only [hT, Finset.mem_insert, not_or] at hx
    refine ⟨hx.1, hx.2.2, ?_⟩
    by_cases hc : c = 0
    · simpa [hc] using hd hc
    · intro h
      apply hx.2.1
      field_simp
      linear_combination h
  have hinj : ∀ x y, x ∉ T → y ∉ T → μ x = μ y → x = y := by
    intro x y hx hy h
    have hx' := (hgood x hx).2.2
    have hy' := (hgood y hy).2.2
    simp only [hμ] at h
    rw [div_eq_div_iff hx' hy'] at h
    have : (a * d - b * c) * (x - y) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdet)
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset T
  have hr0 : r ≠ 0 := (hgood r hr).1
  have hcard_e : (evens 4).card = 8 := by decide
  have hcard_o : (odds 4).card = 8 := by decide
  have hprod1 : ∏ v : Vertex 4, r ^ sign v = 1 := by
    rw [prod_zpow_eq, evenProd, oddProd, Finset.prod_const, Finset.prod_const, hcard_e, hcard_o]
    exact mul_inv_cancel₀ (pow_ne_zero _ hr0)
  set C : K := c₀ + μ r * ∑ v, ℓ v with hC
  -- the equivalence for fields equal to `r` off a finite set of vertices
  have hres : ∀ f : Vertex 4 → K, (∀ v, f v ∉ T) → ∀ A : Finset (Vertex 4),
      (∀ v, v ∉ A → f v = r) →
      ((∏ v ∈ A, (f v / r) ^ sign v = 1) ↔ C + ∑ v ∈ A, ℓ v * (μ (f v) - μ r) = 0) := by
    intro f hf A hA
    have h := hmob f fun v ↦ hgood _ (hf v)
    rw [residual_eq_zero_iff_prod_zpow f fun v ↦ (hgood _ (hf v)).1] at h
    have hp : ∏ v, f v ^ sign v = ∏ v ∈ A, (f v / r) ^ sign v := by
      have he : ∀ v, f v ^ sign v = r ^ sign v * (f v / r) ^ sign v := by
        intro v
        rw [← mul_zpow, mul_div_cancel₀ _ hr0]
      rw [Finset.prod_congr rfl fun v _ ↦ he v, Finset.prod_mul_distrib, hprod1, one_mul]
      symm
      apply Finset.prod_subset (Finset.subset_univ A)
      intro v _ hv
      rw [hA v hv, div_self hr0, one_zpow]
    have hs : c₀ + ∑ v, ℓ v * ((a * f v + b) / (c * f v + d)) =
        C + ∑ v ∈ A, ℓ v * (μ (f v) - μ r) := by
      have hsub : ∑ v ∈ A, ℓ v * (μ (f v) - μ r) = ∑ v, ℓ v * (μ (f v) - μ r) := by
        apply Finset.sum_subset (Finset.subset_univ A)
        intro v _ hv
        rw [hA v hv, sub_self, mul_zero]
      rw [hsub, hC, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [hμ]
      ring
    rw [← hp, h, hs]
  -- two-vertex probes
  have h2pt : ∀ e o : Vertex 4, Even (Cube.weight e) → ¬ Even (Cube.weight o) → e ≠ o →
      ∀ s t, s ∉ T → t ∉ T →
        (s = t ↔ C + (ℓ e * (μ s - μ r) + ℓ o * (μ t - μ r)) = 0) := by
    intro e o he ho heo s t hs ht
    set f : Vertex 4 → K := Function.update (Function.update (fun _ ↦ r) e s) o t with hf
    have hfe : f e = s := by simp [hf, heo]
    have hfo : f o = t := by simp [hf]
    have hfv : ∀ v, v ∉ ({e, o} : Finset (Vertex 4)) → f v = r := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hf, hv.1, hv.2]
    have hfT : ∀ v, f v ∉ T := by
      intro v
      by_cases h1 : v = o
      · rw [h1, hfo]; exact ht
      · by_cases h2 : v = e
        · rw [h2, hfe]; exact hs
        · rw [hfv v (by simp [h1, h2])]; exact hr
    have h := hres f hfT {e, o} hfv
    rw [Finset.prod_pair heo, Finset.sum_pair heo, hfe, hfo, zpow_sign, zpow_sign,
      ite_eq_left he, ite_eq_right ho] at h
    rw [← h]
    have ht0 : t / r ≠ 0 := div_ne_zero (hgood t ht).1 hr0
    rw [mul_inv_eq_one₀ ht0, div_left_inj' hr0]
  -- three-vertex probes
  have h3pt : ∀ e₁ e₂ o : Vertex 4, Even (Cube.weight e₁) → Even (Cube.weight e₂) →
      ¬ Even (Cube.weight o) → e₁ ≠ e₂ → e₁ ≠ o → e₂ ≠ o →
      ∀ s t u, s ∉ T → t ∉ T → u ∉ T →
        ((s / r) * ((t / r) * (u / r)⁻¹) = 1 ↔
          C + (ℓ e₁ * (μ s - μ r) + (ℓ e₂ * (μ t - μ r) + ℓ o * (μ u - μ r))) = 0) := by
    intro e₁ e₂ o he₁ he₂ ho h12 h1o h2o s t u hs ht hu
    set f : Vertex 4 → K := Function.update (Function.update
      (Function.update (fun _ ↦ r) e₁ s) e₂ t) o u with hf
    have hf1 : f e₁ = s := by simp [hf, h1o, h12]
    have hf2 : f e₂ = t := by simp [hf, h2o]
    have hfo : f o = u := by simp [hf]
    have hfv : ∀ v, v ∉ ({e₁, e₂, o} : Finset (Vertex 4)) → f v = r := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hf, hv.1, hv.2.1, hv.2.2]
    have hfT : ∀ v, f v ∉ T := by
      intro v
      by_cases h1 : v = o
      · rw [h1, hfo]; exact hu
      · by_cases h2 : v = e₂
        · rw [h2, hf2]; exact ht
        · by_cases h3 : v = e₁
          · rw [h3, hf1]; exact hs
          · rw [hfv v (by simp [h1, h2, h3])]; exact hr
    have h := hres f hfT {e₁, e₂, o} hfv
    have hn1 : e₁ ∉ ({e₂, o} : Finset (Vertex 4)) := by simp [h12, h1o]
    rw [Finset.prod_insert hn1, Finset.prod_pair h2o, Finset.sum_insert hn1,
      Finset.sum_pair h2o, hf1, hf2, hfo, zpow_sign, zpow_sign, zpow_sign,
      ite_eq_left he₁, ite_eq_left he₂, ite_eq_right ho] at h
    exact h
  -- the chosen vertices
  let e₁ : Vertex 4 := ![false, false, false, false]
  let e₂ : Vertex 4 := ![true, true, false, false]
  let o : Vertex 4 := ![true, false, false, false]
  have he₁ : Even (Cube.weight e₁) := by decide
  have he₂ : Even (Cube.weight e₂) := by decide
  have ho : ¬ Even (Cube.weight o) := by decide
  have h12 : e₁ ≠ e₂ := by decide
  have h1o : e₁ ≠ o := by decide
  have h2o : e₂ ≠ o := by decide
  -- a good value different from `r`
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert r T)
  have hsr : s ≠ r := fun h ↦ hs (by simp [h])
  have hsT : s ∉ T := fun h ↦ hs (Finset.mem_insert_of_mem h)
  have hs0 : s ≠ 0 := (hgood s hsT).1
  have hμsr : μ s - μ r ≠ 0 := fun h ↦ hsr (hinj s r hsT hr (sub_eq_zero.mp h))
  -- Step 1: the coefficients
  have hC0 : C = 0 := by
    have h := (h2pt e₁ o he₁ ho h1o r r hr hr).mp rfl
    simpa using h
  have hsum : ∀ e, Even (Cube.weight e) → e ≠ o → ℓ e + ℓ o = 0 := by
    intro e he heo
    have h := (h2pt e o he ho heo s s hsT hsT).mp rfl
    rw [hC0, zero_add, ← add_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hμsr
  have hne : ℓ e₁ ≠ 0 := by
    intro h0
    apply hsr
    apply (h2pt e₁ o he₁ ho h1o s r hsT hr).mpr
    rw [hC0, h0]
    ring
  have hl1 := hsum e₁ he₁ h1o
  have hl2 := hsum e₂ he₂ h2o
  -- Step 2: the functional equation, at a second good value
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (insert r (insert (d ^ 2 / (c ^ 2 * s)) (T ∪ T.image fun z ↦ z * r / s)))
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or] at ht
  obtain ⟨htr, htd, htT, htI⟩ := ht
  have ht0 : t ≠ 0 := (hgood t htT).1
  set u : K := s * t / r with hu
  have huT : u ∉ T := by
    intro h
    apply htI
    refine ⟨u, h, ?_⟩
    rw [hu]
    field_simp
  have hfun : μ s - μ r + (μ t - μ r) - (μ u - μ r) = 0 := by
    have h := (h3pt e₁ e₂ o he₁ he₂ ho h12 h1o h2o s t u hsT htT huT).mp (by
      rw [hu]; field_simp)
    have hl2' : ℓ e₂ = ℓ e₁ := by linear_combination hl2 - hl1
    have hlo : ℓ o = -ℓ e₁ := by linear_combination hl1
    rw [hC0, hl2', hlo] at h
    have h' : ℓ e₁ * (μ s - μ r + (μ t - μ r) - (μ u - μ r)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hne
  -- Step 3: clearing denominators
  have hDr := (hgood r hr).2.2
  have hDs := (hgood s hsT).2.2
  have hDt := (hgood t htT).2.2
  have hDu := (hgood u huT).2.2
  have hkey : (a * d - b * c) * (s - r) * (t - r) * (c ^ 2 * s * t - d ^ 2) = 0 := by
    have hDu' : c * s * t + d * r ≠ 0 := by
      intro h
      apply hDu
      rw [hu]
      field_simp
      linear_combination h
    have hE : (μ s - μ r + (μ t - μ r) - (μ u - μ r)) *
        ((c * r + d) * (c * s + d) * (c * t + d) * (c * s * t + d * r)) =
        (a * d - b * c) * (s - r) * (t - r) * (c ^ 2 * s * t - d ^ 2) := by
      have h1 : r * c + d ≠ 0 := by rwa [mul_comm]
      have h2 : s * c + d ≠ 0 := by rwa [mul_comm]
      have h3 : t * c + d ≠ 0 := by rwa [mul_comm]
      have h4 : s * c * t + d * r ≠ 0 := by rwa [mul_comm c s] at hDu'
      simp only [hμ]
      rw [hu]
      field_simp
      ring
    rw [← hE, hfun, zero_mul]
  have hlast : c ^ 2 * s * t - d ^ 2 ≠ 0 := by
    by_cases hc : c = 0
    · simp [hc, hd hc]
    · intro h
      apply htd
      field_simp
      linear_combination h
  simp only [mul_eq_zero, sub_eq_zero] at hkey
  rcases hkey with ((h | h) | h) | h
  · exact hdet (sub_eq_zero.mpr h)
  · exact hsr h
  · exact htr h
  · exact hlast (sub_eq_zero.mpr h)

end Field

end IntegrableSystems.MultiplicativeMixedDifference
