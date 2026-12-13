module

public import IntegrableSystems.Classification.CubeTypeMixedContentCover
public import IntegrableSystems.Classification.BollPrimitive
public import IntegrableSystems.Classification.CubeTypeN2ProdFaces

/-!
# The explicit content guard of square and vertex kernels, any degree

Notes `docs/conjectures/o2-mixed-content-cover.md` §3.

* `dvd_of_graph_vanish`: a multi-affine polynomial vanishing on the regular part of the graph
  `X₇ = solve R` of an irreducible multi-affine `R` is divisible by `R`.
* `genericAgree_mul_of_upper`: a product `A * R` is GA as soon as `R` is GA and, on each upper
  face, a nonzero polynomial certifies that the content does not vanish.
* `genericAgree_mul_sqOne_iff` (`Two`, `Three`): for an irreducible GA kernel `R` with
  `vars R` a principal square and arbitrary multi-affine content `A` on the complementary slots,
  `A * R` is GA iff `A` is not a scalar multiple of the mirror `rename mir_u R`.
* `genericAgree_mul_vertex_iff`: for `R = l X₇ + m` (`l ≠ 0`) and content `A` free of `X₇`,
  `A * R` is GA iff `A(X₀, …, X₃, t, t, t) ≠ 0`, `t = -m/l`.

Not claimed: the Möbius-edge guard, anything modulo the declared relation, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedSquareGuard

open Function Finset MvPolynomial
open MixedContentCover

noncomputable section

variable {K : Type*} [Field K]

private theorem eval_aeval' {σ τ : Type*} (z : τ → K) (φ : σ → MvPolynomial τ K)
    (Q : MvPolynomial σ K) : eval z (aeval φ Q) = eval (fun s ↦ eval z (φ s)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, aeval_X, eval_X]

private theorem eval_congr_vars {σ : Type*} {A : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun s hs _ ↦ by simpa using h s hs) rfl

/-! ## The graph lemma -/

/-- The substitution `X₇ ↦ c`. -/
def sub7 (c : K) : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ if s = 7 then C c else X s

theorem eval_sub7 (x : Fin 8 → K) (c : K) (P : MvPolynomial (Fin 8) K) :
    eval x (aeval (sub7 c) P) = eval (update x 7 c) P := by
  rw [eval_aeval']
  refine congrArg (fun f ↦ eval f P) (funext fun s ↦ ?_)
  by_cases h : s = 7
  · subst h; simp [sub7]
  · simp [sub7, h]

/-- The slope in `X₇` as a polynomial. -/
def slope7P (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (sub7 1) P - aeval (sub7 0) P

theorem eval_slope7P (x : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    eval x (slope7P P) = slope (evalP P) x := by
  rw [slope7P, map_sub, eval_sub7, eval_sub7]; rfl

theorem slope_update (Q : (Fin 8 → K) → K) (x : Fin 8 → K) (y : K) :
    slope Q (update x 7 y) = slope Q x := by
  simp [slope, update_idem]

private theorem affine_seven {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (f : Fin 8 → K) :
    Q f = Q (update f 7 0) + f 7 * slope Q f := by
  have h := hQ f 7 (f 7)
  rw [update_eq_self] at h
  rw [h, slope]

/-- **The graph lemma.** If the multi-affine `A` vanishes at every regular point of the graph
`X₇ = solve R` of the irreducible multi-affine `R`, then `R ∣ A`. -/
theorem dvd_of_graph_vanish [Infinite K] {R A : MvPolynomial (Fin 8) K} (hR : Irreducible R)
    (hRMA : PolyMA R) (hAMA : PolyMA A) (hex : ∃ x, slope (evalP R) x ≠ 0)
    (hvan : ∀ x, slope (evalP R) x ≠ 0 →
      evalP A (update x 7 (solve (evalP R) x)) = 0) : R ∣ A := by
  have hMR := multiAffine_evalP hRMA
  have hMA := multiAffine_evalP hAMA
  set r := A * slope7P R - slope7P A * R with hrdef
  have hr : ∀ x, eval x r = evalP A (update x 7 0) * slope (evalP R) x -
      slope (evalP A) x * evalP R (update x 7 0) := fun x ↦ by
    simp only [hrdef, map_sub, map_mul, eval_slope7P]
    rw [show eval x A = evalP A x from rfl, show eval x R = evalP R x from rfl,
      affine_seven hMA x, affine_seven hMR x]
    ring
  have hzero : ∀ x, eval x (r * slope7P R) = eval x 0 := fun x ↦ by
    rw [map_mul, eval_slope7P, map_zero]
    by_cases hs : slope (evalP R) x = 0
    · rw [hs, mul_zero]
    set y := solve (evalP R) x
    have h1 : evalP R (update x 7 y) = 0 := (solve_spec hMR x hs y).mpr rfl
    have h2 := hvan x hs
    have e : eval x r = eval (update x 7 y) r := by
      rw [hr, hr, slope_update, slope_update, update_idem]
    have h3 : eval (update x 7 y) r = evalP A (update x 7 y) * slope (evalP R) (update x 7 y) -
        slope (evalP A) (update x 7 y) * evalP R (update x 7 y) := by
      simp only [hrdef, map_sub, map_mul, eval_slope7P]; rfl
    rw [e, h3, h1, h2]; ring
  have hr0 : r * slope7P R = 0 := MvPolynomial.funext hzero
  have hS0 : slope7P R ≠ 0 := by
    obtain ⟨x, hx⟩ := hex
    intro h
    apply hx
    rw [← eval_slope7P, h, map_zero]
  have hr' : r = 0 := (mul_eq_zero.mp hr0).resolve_right hS0
  have hdiv : R ∣ A * slope7P R := ⟨slope7P A, by
    rw [hrdef, sub_eq_zero] at hr'; rw [hr']; ring⟩
  rcases hR.prime.dvd_or_dvd hdiv with h | h
  · exact h
  exfalso
  obtain ⟨s, hs⟩ := h
  obtain ⟨x, hx⟩ := hex
  set y := solve (evalP R) x
  have h1 : evalP R (update x 7 y) = 0 := (solve_spec hMR x hx y).mpr rfl
  have := congrArg (MvPolynomial.eval (update x 7 y)) hs
  rw [eval_slope7P, slope_update, map_mul] at this
  apply hx
  rw [this, show eval (update x 7 y) R = evalP R (update x 7 y) from rfl, h1, zero_mul]

/-! ## Faces as coordinates -/

/-- Coordinate of slot `k` of lower face `j` (slot `7` sent to `0`). -/
def lowF : Fin 4 → Fin 8 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8, 0], ![0, 1, 2, 4, 5, 7, 9, 0], ![0, 1, 3, 4, 6, 7, 10, 0],
    ![0, 2, 3, 4, 8, 9, 10, 0]]

/-- Coordinate of slot `s` of upper face `i` (slots `≥ 4` sent to `0`). -/
def upF : Fin 4 → Fin 8 → Fin 11 :=
  ![![1, 5, 6, 7, 0, 0, 0, 0], ![2, 5, 8, 9, 0, 0, 0, 0], ![3, 6, 8, 10, 0, 0, 0, 0],
    ![4, 7, 9, 10, 0, 0, 0, 0]]

theorem lowerFace_apply (z : Fin 11 → K) (j : Fin 4) (k : Fin 8) (hk : k ≠ 7) :
    (initialOfCoords z).lowerFace j k = z (lowF j k) := by
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hk | rfl

theorem upperFace_apply (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (i : Fin 4) (s : Fin 8)
    (hs : (s : ℕ) < 4) : (initialOfCoords z).upperFace Q i s = z (upF i s) := by
  fin_cases i <;> fin_cases s <;> first | rfl | (simp at hs)

/-- Lower face `j` with `X₇ ↦ c`, as a substitution into the eleven coordinates. -/
def lowSub (j : Fin 4) (c : K) : Fin 8 → MvPolynomial (Fin 11) K :=
  fun k ↦ if k = 7 then C c else X (lowF j k)

theorem eval_lowSub (z : Fin 11 → K) (j : Fin 4) (c : K) (R : MvPolynomial (Fin 8) K) :
    eval z (aeval (lowSub j c) R) = evalP R (update ((initialOfCoords z).lowerFace j) 7 c) := by
  rw [eval_aeval', evalP]
  refine congrArg (fun f ↦ eval f R) (funext fun k ↦ ?_)
  by_cases h : k = 7
  · subst h; simp [lowSub]
  · simp [lowSub, h, lowerFace_apply z j k h]

/-- Upper face `i` with slot `t ↦ c`, as a substitution into the eleven coordinates. -/
def upSub (i : Fin 4) (t : Fin 8) (c : K) : Fin 8 → MvPolynomial (Fin 11) K :=
  fun s ↦ if s = t then C c else X (upF i s)

/-- The cleared content of upper face `i`, whose slot `t` is solved from lower face `j`. -/
def hPoly (R A : MvPolynomial (Fin 8) K) (i j : Fin 4) (t : Fin 8) : MvPolynomial (Fin 11) K :=
  (aeval (lowSub j 1) R - aeval (lowSub j 0) R) * aeval (upSub i t 0) A -
    aeval (lowSub j 0) R * (aeval (upSub i t 1) A - aeval (upSub i t 0) A)

/-- The cleared content is the lower slope times the content of the upper face. -/
theorem eval_hPoly {R A : MvPolynomial (Fin 8) K} (hAMA : PolyMA A) {i j : Fin 4} {t : Fin 8}
    (hC : ∀ s ∈ A.vars, s ≠ t → (s : ℕ) < 4)
    (hsol : ∀ (z : Fin 11 → K) (Q : (Fin 8 → K) → K),
      (initialOfCoords z).upperFace Q i t = solve Q ((initialOfCoords z).lowerFace j))
    (z : Fin 11 → K) (hs : slope (evalP R) ((initialOfCoords z).lowerFace j) ≠ 0) :
    eval z (hPoly R A i j t) = slope (evalP R) ((initialOfCoords z).lowerFace j) *
      evalP A ((initialOfCoords z).upperFace (evalP R) i) := by
  set L := (initialOfCoords z).lowerFace j
  set U := (initialOfCoords z).upperFace (evalP R) i
  have hU : ∀ c, eval z (aeval (upSub i t c) A) = evalP A (update U t c) := fun c ↦ by
    rw [eval_aeval', evalP]
    refine eval_congr_vars fun s hsA ↦ ?_
    by_cases h : s = t
    · subst h; simp [upSub]
    · simp only [upSub, h, ite_false, eval_X, update_of_ne h]
      exact (upperFace_apply _ z i s (hC s hsA h)).symm
  have hA := multiAffine_evalP hAMA U t (U t)
  rw [update_eq_self] at hA
  have hUt : U t = solve (evalP R) L := hsol z _
  simp only [hPoly, map_sub, map_mul, eval_lowSub, hU]
  rw [hA, hUt, solve]
  change _ = slope (evalP R) L * _
  rw [slope] at hs ⊢
  field_simp
  ring

/-! ## Nonvanishing of the cleared content -/

private theorem polyMA_rename_invol {π : Fin 8 → Fin 8} (hπ : Involutive π)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) : PolyMA (rename π A) := fun v ↦ by
  rw [← hπ v, degreeOf_rename_of_injective hπ.injective]
  exact hA _

/-- **The cleared content is nonzero** unless `R` divides the content transported by `π`. The
table `κ` realises any point of the slots of `R` and of the transported content as eleven
coordinates. -/
theorem hPoly_ne_zero [Infinite K] {R A : MvPolynomial (Fin 8) K} (hR : Irreducible R)
    (hRMA : PolyMA R) (hAMA : PolyMA A) (hex : ∃ x, slope (evalP R) x ≠ 0)
    {i j : Fin 4} {t : Fin 8} {π : Fin 8 → Fin 8} {κ : Fin 11 → Fin 8}
    (hπ : Involutive π) (hπ7 : π 7 = t)
    (hκL : ∀ k ∈ R.vars, k ≠ 7 → κ (lowF j k) = k)
    (hκU : ∀ s ∈ A.vars, s ≠ t → κ (upF i s) = π s)
    (hC : ∀ s ∈ A.vars, s ≠ t → (s : ℕ) < 4)
    (hsol : ∀ (z : Fin 11 → K) (Q : (Fin 8 → K) → K),
      (initialOfCoords z).upperFace Q i t = solve Q ((initialOfCoords z).lowerFace j))
    (hndvd : ¬ R ∣ rename π A) : hPoly R A i j t ≠ 0 := by
  intro h0
  apply hndvd
  refine dvd_of_graph_vanish hR hRMA (polyMA_rename_invol hπ hAMA) hex fun x hx ↦ ?_
  set z : Fin 11 → K := fun c ↦ x (κ c)
  set L := (initialOfCoords z).lowerFace j
  have hLR : ∀ c, evalP R (update L 7 c) = evalP R (update x 7 c) := fun c ↦
    eval_congr_vars fun k hk ↦ by
      by_cases h7 : k = 7
      · subst h7; simp
      · rw [update_of_ne h7, update_of_ne h7]
        change (initialOfCoords z).lowerFace j k = x k
        rw [lowerFace_apply z j k h7]
        exact congrArg x (hκL k hk h7)
  have hsl : slope (evalP R) L = slope (evalP R) x := by rw [slope, slope, hLR, hLR]
  have hso : solve (evalP R) L = solve (evalP R) x := by rw [solve, solve, hsl, hLR]
  have hsL : slope (evalP R) L ≠ 0 := hsl ▸ hx
  have he := eval_hPoly hAMA hC hsol z hsL
  rw [h0, map_zero] at he
  have hAU : evalP A ((initialOfCoords z).upperFace (evalP R) i) = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left hsL
  have ht7 : π t = 7 := by rw [← hπ7, hπ 7]
  rw [evalP, eval_rename, ← hAU]
  refine eval_congr_vars fun s hs ↦ ?_
  by_cases hst : s = t
  · subst hst
    rw [comp_apply, ht7, update_self, hsol z, hso]
  · have hπs : π s ≠ 7 := fun h ↦ hst (by rw [← hπ s, h, hπ7])
    rw [comp_apply, update_of_ne hπs, upperFace_apply _ z i s (hC s hs hst)]
    exact (congrArg x (hκU s hs hst)).symm

/-- `R` does not divide a nonzero content missing one of its variables. -/
theorem not_dvd_of_unshared {R A : MvPolynomial (Fin 8) K} {π : Fin 8 → Fin 8}
    (hπ : Involutive π) (hA0 : A ≠ 0) {k : Fin 8} (hk : k ∈ R.vars)
    (hkA : ∀ s ∈ A.vars, π s ≠ k) : ¬ R ∣ rename π A := by
  intro hd
  have hB : rename π A ≠ 0 := fun h ↦ hA0 (rename_injective _ hπ.injective (by rw [h, map_zero]))
  have h1 := IntegrableSystems.CubeType.degreeOf_le_of_dvd hd hB k
  rw [← hπ k, degreeOf_rename_of_injective hπ.injective] at h1
  have h0 : A.degreeOf (π k) = 0 := by
    by_contra h
    exact hkA _ (mem_vars_iff_degreeOf_ne_zero.mpr h) (hπ k)
  rw [h0, hπ k] at h1
  exact (mem_vars_iff_degreeOf_ne_zero.mp hk) (by omega)

/-- On a coincident face, `R ∣ rename π A` forces `A` to be a scalar multiple of the mirror. -/
theorem eq_C_mul_of_dvd {R A : MvPolynomial (Fin 8) K} {π : Fin 8 → Fin 8}
    (hπ : Involutive π) (hAMA : PolyMA A) (hA0 : A ≠ 0)
    (hAR : ∀ s ∈ A.vars, π s ∈ R.vars) (hd : R ∣ rename π A) :
    ∃ c : K, A = C c * rename π R := by
  obtain ⟨q, hq⟩ := hd
  have hB : rename π A ≠ 0 := fun h ↦ hA0 (rename_injective _ hπ.injective (by rw [h, map_zero]))
  have hR0 : R ≠ 0 := left_ne_zero_of_mul (hq ▸ hB)
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hB)
  have hdeg : ∀ v, q.degreeOf v = 0 := fun v ↦ by
    have e := congrArg (degreeOf v) hq
    rw [degreeOf_mul_eq hR0 hq0, ← hπ v, degreeOf_rename_of_injective hπ.injective, hπ v] at e
    by_cases hv : (π v) ∈ A.vars
    · have h1 := hAMA (π v)
      have h2 := mem_vars_iff_degreeOf_ne_zero.mp (hπ v ▸ hAR _ hv)
      omega
    · rw [show A.degreeOf (π v) = 0 by
        by_contra h; exact hv (mem_vars_iff_degreeOf_ne_zero.mpr h)] at e
      omega
  have eq : q = C (q.coeff 0) := by
    rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_eq_zero_iff]
    intro m hm x
    have := monomial_le_degreeOf x hm
    rw [hdeg x] at this
    omega
  refine ⟨q.coeff 0, ?_⟩
  have := congrArg (rename π) hq
  rw [rename_rename, show π ∘ π = id from funext hπ, rename_id, eq, map_mul, rename_C] at this
  rw [AlgHom.id_apply] at this
  rw [this, mul_comm]

/-! ## Generic agreement from certified upper faces -/

private theorem upperFace_mul' {A R : (Fin 8 → K) → K} (hA : ∀ f y, A (update f 7 y) = A f)
    {v : Initial K} (l1 : slope (fun f ↦ A f * R f) v.faceLower₁₂₃ ≠ 0)
    (l2 : slope (fun f ↦ A f * R f) v.faceLower₁₂₄ ≠ 0)
    (l3 : slope (fun f ↦ A f * R f) v.faceLower₁₃₄ ≠ 0)
    (l4 : slope (fun f ↦ A f * R f) v.faceLower₂₃₄ ≠ 0) (u : Fin 4) :
    v.upperFace (fun f ↦ A f * R f) u = v.upperFace R u := by
  have e1 : v.x₁₂₃ (fun f ↦ A f * R f) = v.x₁₂₃ R := solve_mul_of_slope_ne_zero hA l1
  have e2 : v.x₁₂₄ (fun f ↦ A f * R f) = v.x₁₂₄ R := solve_mul_of_slope_ne_zero hA l2
  have e3 : v.x₁₃₄ (fun f ↦ A f * R f) = v.x₁₃₄ R := solve_mul_of_slope_ne_zero hA l3
  have e4 : v.x₂₃₄ (fun f ↦ A f * R f) = v.x₂₃₄ R := solve_mul_of_slope_ne_zero hA l4
  fin_cases u <;>
    simp only [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, e1, e2, e3, e4]

/-- Regular data have nonzero slope on every lower face. -/
theorem slope_lowerFace_ne_zero {Q : (Fin 8 → K) → K} {v : Initial K}
    (hv : v.EightSlopeRegular Q) (j : Fin 4) : slope Q (v.lowerFace j) ≠ 0 := by
  fin_cases j
  exacts [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1]

/-- **Generic agreement from certified upper faces.** If `R` is GA and, on each upper face, a
nonzero polynomial certifies (at regular data of `R`) that the content does not vanish, then
`A * R` is GA. -/
theorem genericAgree_mul_of_upper [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA7 : (7 : Fin 8) ∉ A.vars) (hRMA : PolyMA R) (hARMA : PolyMA (A * R)) (hA0 : A ≠ 0)
    (hRga : GenericAgree (evalP R)) (h : Fin 4 → MvPolynomial (Fin 11) K) (hh : ∀ i, h i ≠ 0)
    (hspec : ∀ z : Fin 11 → K, (initialOfCoords z).EightSlopeRegular (evalP R) → ∀ i,
      eval z (h i) ≠ 0 → evalP A ((initialOfCoords z).upperFace (evalP R) i) ≠ 0) :
    GenericAgree (evalP (A * R)) := by
  have hA7' : A.degreeOf 7 = 0 := by
    by_contra h0; exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  rw [genericAgree_evalP_mul_iff hA7' hRMA hARMA]
  refine ⟨hRga, ?_⟩
  obtain ⟨g, hg, hreg⟩ := hRga
  have hlow : ∀ j, prodLower A j ≠ 0 := fun j ↦ (prodLower_ne_zero_iff hA7 j).mpr hA0
  have hG : g * (∏ j, prodLower A j) * ∏ i, h i ≠ 0 :=
    mul_ne_zero (mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow j))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hh i)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hG
  rw [map_mul, map_mul, map_prod, map_prod] at hz
  have hgz : eval z g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  obtain ⟨hv, -⟩ := hreg z hgz
  set v := initialOfCoords z
  have hzl : ∀ j, evalP A (v.lowerFace j) ≠ 0 := fun j ↦ by
    rw [← eval_prodLower]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz)) j
      (mem_univ j)
  have hzu : ∀ i, evalP A (v.upperFace (evalP R) i) ≠ 0 := fun i ↦
    hspec z hv i (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) i (mem_univ i))
  have hA7f : ∀ f y, evalP A (update f 7 y) = evalP A f := evalP_update_seven hA7'
  rw [evalP_mul]
  have s1 : slope (fun f ↦ evalP A f * evalP R f) v.faceLower₁₂₃ ≠ 0 := by
    rw [slope_mul_of_indep hA7f]; exact mul_ne_zero (hzl 0) hv.1
  have s2 : slope (fun f ↦ evalP A f * evalP R f) v.faceLower₁₂₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7f]; exact mul_ne_zero (hzl 1) hv.2.1
  have s3 : slope (fun f ↦ evalP A f * evalP R f) v.faceLower₁₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7f]; exact mul_ne_zero (hzl 2) hv.2.2.1
  have s4 : slope (fun f ↦ evalP A f * evalP R f) v.faceLower₂₃₄ ≠ 0 := by
    rw [slope_mul_of_indep hA7f]; exact mul_ne_zero (hzl 3) hv.2.2.2.1
  have rr : ∀ u, slope (evalP R) (v.upperFace (evalP R) u) ≠ 0 := by
    intro u; fin_cases u
    exacts [hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]
  have hup : ∀ u, slope (fun f ↦ evalP A f * evalP R f)
      (v.upperFace (fun f ↦ evalP A f * evalP R f) u) ≠ 0 := fun u ↦ by
    rw [upperFace_mul' hA7f s1 s2 s3 s4, slope_mul_of_indep hA7f]
    exact mul_ne_zero (hzu u) (rr u)
  exact ⟨v, s1, s2, s3, s4, hup 0, hup 1, hup 2, hup 3⟩

/-- A product of multi-affine factors with disjoint variables is multi-affine. -/
theorem polyMA_mul_of_disjoint {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hR : PolyMA R)
    (hdis : ∀ s ∈ A.vars, s ∉ R.vars) : PolyMA (A * R) := fun v ↦ by
  refine (degreeOf_mul_le v A R).trans ?_
  by_cases hv : v ∈ A.vars
  · have : R.degreeOf v = 0 := by
      by_contra h; exact hdis v hv (mem_vars_iff_degreeOf_ne_zero.mpr h)
    have := hA v; omega
  · have : A.degreeOf v = 0 := by
      by_contra h; exact hv (mem_vars_iff_degreeOf_ne_zero.mpr h)
    have := hR v; omega

theorem exists_slope_ne_zero_of_genericAgree [Infinite K] {Q : (Fin 8 → K) → K}
    (h : GenericAgree Q) : ∃ x, slope Q x ≠ 0 := by
  obtain ⟨g, hg, hreg⟩ := h
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
  exact ⟨_, (hreg z hz).1.1⟩

/-! ## The square guard, from tables -/

/-- **Square guard from tables.** `S` is the square, `C` the complementary content slots, `t`
the solved content slot, `jT i` the lower face solving it on upper face `i`, `piT i` the
transport and `kapT i` the coordinate table of upper face `i`; `mir` is the mirror. -/
theorem genericAgree_mul_sq_iff_of_tables [Infinite K] {S Cs : Finset (Fin 8)} {t : Fin 8}
    {mir : Fin 8 → Fin 8} {jT : Fin 4 → Fin 4} {piT : Fin 4 → Fin 8 → Fin 8}
    {kapT : Fin 4 → Fin 11 → Fin 8}
    (F1 : ∀ i x, piT i (piT i x) = x) (F2 : ∀ i, piT i 7 = t)
    (F3 : ∀ i, ∀ k ∈ S, k ≠ 7 → kapT i (lowF (jT i) k) = k)
    (F4 : ∀ i, ∀ s ∈ Cs, s ≠ t → kapT i (upF i s) = piT i s)
    (F5 : ∀ s ∈ Cs, s ≠ t → (s : ℕ) < 4)
    (F6 : ∀ i (z : Fin 11 → K) (Q : (Fin 8 → K) → K),
      (initialOfCoords z).upperFace Q i t = solve Q ((initialOfCoords z).lowerFace (jT i)))
    (F7 : ∀ i, piT i = mir ∨ ∃ k ∈ S, ∀ s ∈ Cs, piT i s ≠ k)
    (F8 : ∀ s ∈ Cs, mir s ∈ S) (F9 : (7 : Fin 8) ∉ Cs) (F10 : ∀ s ∈ Cs, s ∉ S)
    {R A : MvPolynomial (Fin 8) K} (hR : Irreducible R) (hRMA : PolyMA R) (hRv : R.vars = S)
    (hRga : GenericAgree (evalP R)) (hAMA : PolyMA A) (hAv : A.vars ⊆ Cs)
    (hobs : ∀ c : K, PolyMA (C c * rename mir R * R) →
      ¬ GenericAgree (evalP (C c * rename mir R * R))) :
    GenericAgree (evalP (A * R)) ↔ ∀ c : K, A ≠ C c * rename mir R := by
  have hdis : ∀ s ∈ A.vars, s ∉ R.vars := fun s hs ↦ hRv ▸ F10 s (hAv hs)
  have hARMA := polyMA_mul_of_disjoint hAMA hRMA hdis
  constructor
  · intro hG c hc
    rw [hc] at hG hARMA
    exact hobs c hARMA hG
  · intro hc
    have hA0 : A ≠ 0 := by simpa using hc 0
    have hex := exists_slope_ne_zero_of_genericAgree hRga
    have hC : ∀ s ∈ A.vars, s ≠ t → (s : ℕ) < 4 := fun s hs ↦ F5 s (hAv hs)
    refine genericAgree_mul_of_upper (fun h7 ↦ F9 (hAv h7)) hRMA hARMA hA0 hRga
      (fun i ↦ hPoly R A i (jT i) t) (fun i ↦ ?_) (fun z hv i hz ↦ ?_)
    · have hπ : Involutive (piT i) := F1 i
      refine hPoly_ne_zero hR hRMA hAMA hex hπ (F2 i) (fun k hk h7 ↦ F3 i k (hRv ▸ hk) h7)
        (fun s hs hst ↦ F4 i s (hAv hs) hst) hC (F6 i) ?_
      rcases F7 i with he | ⟨k, hk, hkC⟩
      · intro hd
        have hAR : ∀ s ∈ A.vars, piT i s ∈ R.vars := fun s hs ↦ by
          rw [he, hRv]; exact F8 s (hAv hs)
        obtain ⟨c, hc'⟩ := eq_C_mul_of_dvd hπ hAMA hA0 hAR hd
        rw [he] at hc'
        exact hc c hc'
      · exact not_dvd_of_unshared hπ hA0 (hRv ▸ hk) fun s hs ↦ hkC s (hAv hs)
    · have hs := slope_lowerFace_ne_zero hv (jT i)
      intro hU
      apply hz
      rw [eval_hPoly hAMA hC (F6 i) z hs, hU, mul_zero]

/-! ## The three squares -/

/-- Lower faces solving the content slot `6` of the square `{1, 4, 5, 7}`. -/
def jTOne : Fin 4 → Fin 4 := ![2, 3, 3, 3]

/-- Transports of the square `{1, 4, 5, 7}`, by upper face. -/
def piTOne : Fin 4 → Fin 8 → Fin 8 := ![![1, 0, 4, 5, 2, 3, 7, 6], ![1, 0, 4, 5, 2, 3, 7, 6], ![0, 1, 4, 3, 2, 5, 7, 6], ![0, 1, 5, 3, 4, 2, 7, 6]]

/-- Coordinate tables of the square `{1, 4, 5, 7}`, by upper face. -/
def kapTOne : Fin 4 → Fin 11 → Fin 8 := ![![0, 1, 0, 0, 0, 0, 4, 5, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 4, 5, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 4, 5, 3], ![0, 0, 1, 0, 0, 0, 0, 0, 4, 5, 3]]

/-- **The square guard on `{1, 4, 5, 7}`, any degree** (infinite field): for an irreducible
multi-affine GA kernel `R` with `vars R = {1, 4, 5, 7}` and multi-affine content `A` on `{0, 2, 3, 6}`,
`A * R` is GA iff `A` is not a scalar multiple of the mirror `rename mirOneMap R`. -/
theorem genericAgree_mul_sqOne_iff [Infinite K] {R A : MvPolynomial (Fin 8) K}
    (hR : Irreducible R) (hRMA : PolyMA R) (hRv : R.vars = {1, 4, 5, 7})
    (hRga : GenericAgree (evalP R)) (hAMA : PolyMA A) (hAv : A.vars ⊆ {0, 2, 3, 6}) :
    GenericAgree (evalP (A * R)) ↔ ∀ c : K, A ≠ C c * rename mirOneMap R :=
  genericAgree_mul_sq_iff_of_tables (S := {1, 4, 5, 7}) (Cs := {0, 2, 3, 6}) (t := 6)
    (jT := jTOne) (piT := piTOne) (kapT := kapTOne) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun i z Q ↦ by fin_cases i <;> rfl) (by decide) (by decide)
    (by decide) (by decide) hR hRMA hRv hRga hAMA hAv
    fun c hP ↦ not_genericAgree_mirOne (hRv ▸ subset_refl _) c hP

/-- Lower faces solving the content slot `5` of the square `{2, 4, 6, 7}`. -/
def jTTwo : Fin 4 → Fin 4 := ![1, 1, 2, 2]

/-- Transports of the square `{2, 4, 6, 7}`, by upper face. -/
def piTTwo : Fin 4 → Fin 8 → Fin 8 := ![![0, 4, 2, 3, 1, 7, 6, 5], ![2, 4, 0, 6, 1, 7, 3, 5], ![2, 4, 0, 6, 1, 7, 3, 5], ![0, 1, 2, 6, 4, 7, 3, 5]]

/-- Coordinate tables of the square `{2, 4, 6, 7}`, by upper face. -/
def kapTTwo : Fin 4 → Fin 11 → Fin 8 := ![![0, 0, 2, 0, 0, 4, 0, 3, 0, 6, 0], ![0, 0, 2, 0, 0, 4, 0, 0, 0, 6, 0], ![0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 6], ![0, 0, 0, 2, 0, 0, 4, 1, 0, 0, 6]]

/-- **The square guard on `{2, 4, 6, 7}`, any degree** (infinite field): for an irreducible
multi-affine GA kernel `R` with `vars R = {2, 4, 6, 7}` and multi-affine content `A` on `{0, 1, 3, 5}`,
`A * R` is GA iff `A` is not a scalar multiple of the mirror `rename mirTwoMap R`. -/
theorem genericAgree_mul_sqTwo_iff [Infinite K] {R A : MvPolynomial (Fin 8) K}
    (hR : Irreducible R) (hRMA : PolyMA R) (hRv : R.vars = {2, 4, 6, 7})
    (hRga : GenericAgree (evalP R)) (hAMA : PolyMA A) (hAv : A.vars ⊆ {0, 1, 3, 5}) :
    GenericAgree (evalP (A * R)) ↔ ∀ c : K, A ≠ C c * rename mirTwoMap R :=
  genericAgree_mul_sq_iff_of_tables (S := {2, 4, 6, 7}) (Cs := {0, 1, 3, 5}) (t := 5)
    (jT := jTTwo) (piT := piTTwo) (kapT := kapTTwo) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun i z Q ↦ by fin_cases i <;> rfl) (by decide) (by decide)
    (by decide) (by decide) hR hRMA hRv hRga hAMA hAv
    fun c hP ↦ not_genericAgree_mirTwo (hRv ▸ subset_refl _) c hP

/-- Lower faces solving the content slot `4` of the square `{3, 5, 6, 7}`. -/
def jTThree : Fin 4 → Fin 4 := ![0, 0, 0, 1]

/-- Transports of the square `{3, 5, 6, 7}`, by upper face. -/
def piTThree : Fin 4 → Fin 8 → Fin 8 := ![![0, 1, 5, 3, 7, 2, 6, 4], ![0, 1, 6, 3, 7, 5, 2, 4], ![3, 5, 6, 0, 7, 1, 2, 4], ![3, 5, 6, 0, 7, 1, 2, 4]]

/-- Coordinate tables of the square `{3, 5, 6, 7}`, by upper face. -/
def kapTThree : Fin 4 → Fin 11 → Fin 8 := ![![0, 0, 0, 3, 0, 1, 5, 0, 6, 0, 0], ![0, 0, 0, 3, 0, 1, 5, 0, 6, 0, 0], ![0, 0, 0, 3, 0, 0, 5, 0, 6, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 5, 0, 6, 0]]

/-- **The square guard on `{3, 5, 6, 7}`, any degree** (infinite field): for an irreducible
multi-affine GA kernel `R` with `vars R = {3, 5, 6, 7}` and multi-affine content `A` on `{0, 1, 2, 4}`,
`A * R` is GA iff `A` is not a scalar multiple of the mirror `rename mirThreeMap R`. -/
theorem genericAgree_mul_sqThree_iff [Infinite K] {R A : MvPolynomial (Fin 8) K}
    (hR : Irreducible R) (hRMA : PolyMA R) (hRv : R.vars = {3, 5, 6, 7})
    (hRga : GenericAgree (evalP R)) (hAMA : PolyMA A) (hAv : A.vars ⊆ {0, 1, 2, 4}) :
    GenericAgree (evalP (A * R)) ↔ ∀ c : K, A ≠ C c * rename mirThreeMap R :=
  genericAgree_mul_sq_iff_of_tables (S := {3, 5, 6, 7}) (Cs := {0, 1, 2, 4}) (t := 4)
    (jT := jTThree) (piT := piTThree) (kapT := kapTThree) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun i z Q ↦ by fin_cases i <;> rfl) (by decide) (by decide)
    (by decide) (by decide) hR hRMA hRv hRga hAMA hAv
    fun c hP ↦ not_genericAgree_mirThree (hRv ▸ subset_refl _) c hP

/-! ## The vertex guard -/

/-- `A(X₀, X₁, X₂, X₃, t, t, t, t)`: the content with the solved slots set to the vertex value. -/
def vtxRes (t : K) (A : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (fun s : Fin 8 ↦ if (s : ℕ) < 4 then X s else C t) A

/-- Upper face `i` with the solved slots set to `t`. -/
def vtxSub (i : Fin 4) (t : K) : Fin 8 → MvPolynomial (Fin 11) K :=
  fun s ↦ if (s : ℕ) < 4 then X (upF i s) else C t

/-- Inverse coordinate tables of the four upper faces. -/
def kapV : Fin 4 → Fin 11 → Fin 8 :=
  ![![0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3]]

/-- The lower face solving slot `s ∈ {4, 5, 6}` of upper face `i`. -/
def upLowF : Fin 4 → Fin 8 → Fin 4 :=
  ![![0, 0, 0, 0, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 1, 3, 0], ![0, 0, 0, 0, 0, 2, 3, 0],
    ![0, 0, 0, 0, 1, 2, 3, 0]]

private theorem upper_solved' (Q : (Fin 8 → K) → K) (z : Fin 11 → K) (i : Fin 4) (s : Fin 8)
    (h4 : 4 ≤ (s : ℕ)) (h7 : s ≠ 7) :
    (initialOfCoords z).upperFace Q i s = solve Q ((initialOfCoords z).lowerFace (upLowF i s)) := by
  fin_cases i <;> fin_cases s <;> first | exact absurd rfl h7 | rfl | (simp at h4)

private theorem solve_vertex {l m : K} (_hl : l ≠ 0) (F : Fin 8 → K) :
    solve (evalP (C l * X 7 + C m)) F = -m / l := by
  simp [solve, slope, evalP]

private theorem upperFace_vertex {l m : K} (hl : l ≠ 0) {A : MvPolynomial (Fin 8) K}
    (hA7 : (7 : Fin 8) ∉ A.vars) (z : Fin 11 → K) (i : Fin 4) (x : Fin 8 → K)
    (hx : ∀ s : Fin 8, (s : ℕ) < 4 → x s = (initialOfCoords z).upperFace
      (evalP (C l * X 7 + C m)) i s) :
    eval x (vtxRes (-m / l) A) =
      evalP A ((initialOfCoords z).upperFace (evalP (C l * X 7 + C m)) i) := by
  rw [vtxRes, eval_aeval', evalP]
  refine eval_congr_vars fun s hs ↦ ?_
  by_cases h4 : (s : ℕ) < 4
  · simp [h4, hx s h4]
  · have h7 : s ≠ 7 := fun h ↦ hA7 (h ▸ hs)
    have hj := upper_solved' (evalP (C l * X 7 + C m)) z i s (by omega) h7
    simp [h4, hj, solve_vertex hl]

/-- **The vertex guard, any value** (infinite field): for `R = l X₇ + m`, `l ≠ 0`, and
multi-affine content `A` free of `X₇`, `A * R` is GA iff `A(X₀, …, X₃, t, t, t) ≠ 0` with
`t = -m/l`. For `m = 0` this is `genericAgree_mul_X_seven_iff`. -/
theorem genericAgree_mul_vertex_iff [Infinite K] {l m : K} (hl : l ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hAMA : PolyMA A) (hA7 : (7 : Fin 8) ∉ A.vars) :
    GenericAgree (evalP (A * (C l * X 7 + C m))) ↔ vtxRes (-m / l) A ≠ 0 := by
  set R : MvPolynomial (Fin 8) K := C l * X 7 + C m
  have hRMA : PolyMA R := fun v ↦ by
    refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp [degreeOf_C]))
    refine (degreeOf_C_mul_le _ v l).trans ?_
    rw [degreeOf_X]; split_ifs <;> omega
  have hRv : ∀ s ∈ R.vars, s = 7 := fun s hs ↦ by
    by_contra h
    have : R.degreeOf s = 0 := by
      refine le_antisymm ((degreeOf_add_le s _ _).trans (max_le ?_ (by simp [degreeOf_C])))
        (Nat.zero_le _)
      refine (degreeOf_C_mul_le _ s l).trans ?_
      rw [degreeOf_X]; simp [h]
    exact (mem_vars_iff_degreeOf_ne_zero.mp hs) this
  have hdis : ∀ s ∈ A.vars, s ∉ R.vars := fun s hs hsR ↦ hA7 (hRv s hsR ▸ hs)
  have hARMA := polyMA_mul_of_disjoint hAMA hRMA hdis
  have hRga : GenericAgree (evalP R) := genericAgree_of_vertexForm ⟨l, m, hl, rfl⟩
  constructor
  · intro hG h0
    have hA7' : A.degreeOf 7 = 0 := by
      by_contra h; exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h)
    have hA7f : ∀ f y, evalP A (update f 7 y) = evalP A f := evalP_update_seven hA7'
    obtain ⟨g, hg, hreg⟩ := hG
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
    have hv := (hreg z hz).1
    rw [evalP_mul] at hv
    set v := initialOfCoords z
    have hU := upperFace_mul' hA7f hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 0
    have h5 := hv.2.2.2.2.1
    change slope _ (v.upperFace (fun f ↦ evalP A f * evalP R f) 0) ≠ 0 at h5
    rw [hU, slope_mul_of_indep hA7f] at h5
    apply left_ne_zero_of_mul h5
    rw [← upperFace_vertex hl hA7 z 0 (v.upperFace (evalP R) 0) fun _ _ ↦ rfl, h0, map_zero]
  · intro h0
    have hA0 : A ≠ 0 := fun h ↦ h0 (by rw [h, vtxRes, map_zero])
    refine genericAgree_mul_of_upper hA7 hRMA hARMA hA0 hRga
      (fun i ↦ aeval (vtxSub i (-m / l)) A) (fun i hi ↦ h0 ?_) (fun z _ i hz ↦ ?_)
    · refine MvPolynomial.funext fun w ↦ ?_
      have e := congrArg (MvPolynomial.eval (fun c ↦ w (kapV i c))) hi
      rw [map_zero, eval_aeval'] at e
      rw [map_zero, vtxRes, eval_aeval', ← e]
      refine eval_congr_vars fun s _ ↦ ?_
      by_cases h4 : (s : ℕ) < 4
      · simp only [h4, ite_true, eval_X, vtxSub]
        have key : ∀ (i : Fin 4) (s : Fin 8), (s : ℕ) < 4 → kapV i (upF i s) = s := by decide
        rw [key i s h4]
      · simp [h4, vtxSub]
    · rw [← upperFace_vertex hl hA7 z i (fun s ↦ z (upF i s))
        fun s hs ↦ (upperFace_apply _ z i s hs).symm]
      convert hz using 1
      rw [vtxRes, eval_aeval', eval_aeval']
      refine eval_congr_vars fun s _ ↦ ?_
      by_cases h4 : (s : ℕ) < 4 <;> simp [h4, vtxSub]

end

end IntegrableSystems.CubeType.MixedSquareGuard
