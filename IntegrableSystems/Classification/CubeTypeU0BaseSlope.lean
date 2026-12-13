module

public import IntegrableSystems.Classification.CubeTypeN2SupportRules
public import IntegrableSystems.Classification.MiwaCube

/-!
# The base-slope branch of the full-support stratum `U₀`

Blueprint chapter `Classification_CubeTypeU0BaseSlope`.

The *base-slope branch* is `slopePoly R = C a * X₀` with `a ≠ 0`: the coefficient of `X₇` involves
only the base vertex.

* `bsZ`, `bsDiff`: the zero substitution `X_i ↦ 0` and the unit difference in `X_i`.
* `slope_evalP_of_baseSlope`: the slope function is `a f₀`.
* `baseSlope_boundary₁`, `baseSlope_boundary₂`: the boundary identities from weak pair agreement.
* `baseSlope_rest_ne_zero`: the `X₀`-free part of `R|_{X₇=0}` is nonzero for irreducible `R`.
* `bsH`, `bsE`, `bsUpperMap`, `bsG`, `bsD`, `bsN`, `bsClear`, `eval_bsClear`, `bsClear_eq_zero`:
  the cleared triple substitution of the boundary identity (1) and its vanishing.
* `bsH_eq_zero_of_bsClear_eq_zero`, `baseSlope_outerSlice₁`, `baseSlope_outerSlices`: the
  degree-free necessary condition `bsZ 1 (bsDiff 6 R) = bsZ 3 (bsDiff 4 R) = 0`.
* `baseSlope_quadratic_shape`, `baseSlope_pairForm_rigid`,
  `genericAgree_iff_miwa_of_baseSlope_quadratic`: in total degree `≤ 2` the branch is exactly the
  Miwa family `miwa a b (-b) b`, `b ≠ 0`.
* Supplements: `totalDegree_le_totalDegree_add_X_mul`, `totalDegree_add_one_le_of_X_mul`,
  `exists_multilinear_expansion`.

Scope: one slope-support branch of `U₀`. Nothing here classifies `U₀`, N2 or O2, and nothing here
is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

noncomputable section

/-! ## Operators -/

/-- The zero substitution `X_i ↦ 0`. -/
def bsZ (i : Fin 8) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i 0) P

/-- The unit difference in `X_i`: `P|_{X_i=1} - P|_{X_i=0}` (the `X_i`-coefficient of an affine
`P`). -/
def bsDiff (i : Fin 8) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i 1) P -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i 0) P

section Vars

variable {σ : Type*} [DecidableEq σ]

private theorem bs_nm_sub {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p - q).vars := fun h ↦
  (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq

private theorem bs_nm_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem bs_nm_mul {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

private theorem bs_nm_aeval {k u : σ} {c G : MvPolynomial σ K} (hG : k ∉ G.vars)
    (hc : k ∉ c.vars) : k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · exact hG (Finset.mem_of_mem_erase h')
  · exact hc h'

private theorem bs_nm_aeval_self (u : σ) (c G : MvPolynomial σ K) (hc : u ∉ c.vars) :
    u ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · simp at h'
  · exact hc h'

end Vars

theorem notMem_vars_bsZ {k : Fin 8} {P : MvPolynomial (Fin 8) K} (i : Fin 8) (h : k ∉ P.vars) :
    k ∉ (bsZ i P).vars :=
  bs_nm_aeval h (by simp)

theorem notMem_vars_bsDiff {k : Fin 8} {P : MvPolynomial (Fin 8) K} (i : Fin 8)
    (h : k ∉ P.vars) : k ∉ (bsDiff i P).vars :=
  bs_nm_sub (bs_nm_aeval h (by simp)) (bs_nm_aeval h (by simp))

theorem self_notMem_vars_bsZ (i : Fin 8) (P : MvPolynomial (Fin 8) K) : i ∉ (bsZ i P).vars :=
  bs_nm_aeval_self i _ _ (by simp)

theorem self_notMem_vars_bsDiff (i : Fin 8) (P : MvPolynomial (Fin 8) K) :
    i ∉ (bsDiff i P).vars :=
  bs_nm_sub (bs_nm_aeval_self i _ _ (by simp)) (bs_nm_aeval_self i _ _ (by simp))

/-- An affine `P` is `bsZ i P + X_i bsDiff i P`. -/
theorem AffIn.eq_bsZ_add {i : Fin 8} {P : MvPolynomial (Fin 8) K} (h : AffIn i P) :
    P = bsZ i P + X i * bsDiff i P :=
  h.eq_coef

/-! ## The slope function and the boundary identities -/

/-- **The slope function** of the base-slope branch: `slope (evalP R) f = a f₀`. -/
theorem slope_evalP_of_baseSlope {R : MvPolynomial (Fin 8) K} {a : K}
    (hs : slopePoly R = C a * X 0) (f : Fin 8 → K) : slope (evalP R) f = a * f 0 := by
  rw [← eval_slopePoly, hs]
  simp

private theorem lowerFace_zero (v : Initial K) (ℓ : Fin 4) : v.lowerFace ℓ 0 = v.x := by
  fin_cases ℓ <;> rfl

/-- The boundary identities for any multi-affine `Q` with slope `a f₀`. -/
private theorem boundary_gen [Infinite K] {Q : (Fin 8 → K) → K} {a : K} (hQ : MultiAffine Q)
    (hsl : ∀ f, slope Q f = a * f 0) (h : GenericAgree Q) (v : Initial K) (hax : a * v.x ≠ 0)
    (i j : Fin 4) (hi : v.upperFace Q j 0 = 0) (hj : v.upperFace Q i 0 ≠ 0) :
    Q (update (v.upperFace Q j) 7 0) = 0 := by
  have hl : ∀ ℓ, slope Q (v.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [hsl, lowerFace_zero]; exact hax
  have key := const_mul_slope_eq_of_genericAgree hQ h v hl j i
  rw [hsl, hsl, hi, mul_zero, mul_zero] at key
  have ha : a ≠ 0 := left_ne_zero_of_mul hax
  exact (mul_eq_zero.mp key).resolve_right (mul_ne_zero ha hj)

/-- **Boundary identity (1)**: at a packet with `a x ≠ 0`, `x₁ = 0`, `x₂ ≠ 0`, the upper face `0`
equation vanishes at slot `7 = 0`. -/
theorem baseSlope_boundary₁ [Infinite K] {R : MvPolynomial (Fin 8) K} {a : K} (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0) (h : GenericAgree (evalP R)) (v : Initial K)
    (hax : a * v.x ≠ 0) (h1 : v.x₁ = 0) (h2 : v.x₂ ≠ 0) :
    evalP R (update (v.upperFace (evalP R) 0) 7 0) = 0 :=
  boundary_gen (multiAffine_evalP hR) (slope_evalP_of_baseSlope hs) h v hax 1 0 h1 h2

/-- **Boundary identity (2)**: at a packet with `a x ≠ 0`, `x₂ = 0`, `x₁ ≠ 0`, the upper face `1`
equation vanishes at slot `7 = 0`. -/
theorem baseSlope_boundary₂ [Infinite K] {R : MvPolynomial (Fin 8) K} {a : K} (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0) (h : GenericAgree (evalP R)) (v : Initial K)
    (hax : a * v.x ≠ 0) (h2 : v.x₂ = 0) (h1 : v.x₁ ≠ 0) :
    evalP R (update (v.upperFace (evalP R) 1) 7 0) = 0 :=
  boundary_gen (multiAffine_evalP hR) (slope_evalP_of_baseSlope hs) h v hax 0 1 h2 h1

/-- `R = X₇ (C a X₀) + constPoly R` in the base-slope branch. -/
theorem eq_baseSlope_add {R : MvPolynomial (Fin 8) K} {a : K} (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0) : R = X 7 * (C a * X 0) + constPoly R := by
  conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR, hs]

private theorem not_isUnit_of_mem_vars {p : MvPolynomial (Fin 8) K} {k : Fin 8}
    (hk : k ∈ p.vars) : ¬ IsUnit p := by
  intro hu
  have h0 := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have h1 := mem_vars_iff_degreeOf_ne_zero.mp hk
  have h2 := degreeOf_le_totalDegree p k
  omega

/-- **The rest polynomial is nonzero**: for irreducible `R` in the base-slope branch,
`bsZ 0 (constPoly R) ≠ 0`. -/
theorem baseSlope_rest_ne_zero {R : MvPolynomial (Fin 8) K} {a : K} (hirr : Irreducible R)
    (hR : PolyMA R) (ha : a ≠ 0) (hs : slopePoly R = C a * X 0) :
    bsZ 0 (constPoly R) ≠ 0 := by
  intro h0
  have hB := (affIn_of_polyMA (polyMA_constPoly hR) 0).eq_bsZ_add
  rw [h0, zero_add] at hB
  set B₁ := bsDiff 0 (constPoly R) with hB₁
  have h7 : (7 : Fin 8) ∉ B₁.vars := notMem_vars_bsDiff 0 fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this
  have hRe : R = X 0 * (C a * X 7 + B₁) := by
    conv_lhs => rw [eq_baseSlope_add hR hs, hB]
    ring
  rcases hirr.isUnit_or_isUnit hRe with hu | hu
  · exact not_isUnit_of_mem_vars (k := 0) (by rw [vars_X]; simp) hu
  · refine not_isUnit_of_mem_vars (k := 7) ?_ hu
    by_contra hm
    have e1 := aeval_update_eq_self hm (1 : MvPolynomial (Fin 8) K)
    have e0 := aeval_update_eq_self hm (0 : MvPolynomial (Fin 8) K)
    have := e1.trans e0.symm
    simp only [map_add, map_mul, aeval_C, aeval_X, update_self, aeval_update_eq_self h7,
      mul_one, mul_zero] at this
    have : C a = (0 : MvPolynomial (Fin 8) K) := by
      simpa using this
    exact ha (C_eq_zero.mp this)

/-! ## The cleared triple substitution

Parameter ring `K[X₀, …, X₁₅]`: `0 … 10` the packet coordinates, `11` the unused top slot of the
lower face maps `t0c₁₂₃`, `t0c₁₂₄`, `t0c₁₃₄`, `12, 13, 14` the solved values `x₁₂₃, x₁₂₄, x₁₃₄`,
`15` spare. -/

/-- `H = (constPoly R)|_{X₀=0}`, the rest polynomial. -/
def bsH (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K := bsZ 0 (constPoly R)

/-- `E = (∂₆ constPoly R)|_{X₁=0}`, the outer-slice coefficient. -/
def bsE (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K := bsZ 1 (bsDiff 6 (constPoly R))

/-- Slots of the upper face `0` in the parameter ring: `1, 5, 6, 7` and the solved values
`12, 13, 14` (slot `7 ↦ 15`). -/
def bsUpperMap : Fin 8 → Fin 16 := ![1, 5, 6, 7, 12, 13, 14, 15]

theorem bsUpperMap_injective : Injective bsUpperMap := by decide

/-- The upper-face rest polynomial `rename bsUpperMap (bsH R)`. -/
def bsG (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 16) K := rename bsUpperMap (bsH R)

/-- The common lower slope `C a X₀`. -/
def bsD (a : K) : MvPolynomial (Fin 16) K := C a * X 0

/-- The three lower face maps `t0c₁₂₃, t0c₁₂₄, t0c₁₃₄`. -/
def bsLow : Fin 3 → Fin 8 → Fin 16 := ![t0c₁₂₃, t0c₁₂₄, t0c₁₃₄]

/-- The lower numerators `rename c_j ((constPoly R)|_{X₁=0})`. -/
def bsN (R : MvPolynomial (Fin 8) K) (j : Fin 3) : MvPolynomial (Fin 16) K :=
  rename (bsLow j) (bsZ 1 (constPoly R))

/-- **The cleared boundary polynomial**: the three solved values substituted into `bsG R`. -/
def bsClear (R : MvPolynomial (Fin 8) K) (a : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (hsub (bsG R) 12 (bsN R 0) (bsD a)) 13 (bsN R 1) (bsD a)) 14 (bsN R 2) (bsD a)

/-- The packet `(w₀, 0, w₂, …, w₁₀)` of a parameter point. -/
def bsPacket (w : Fin 16 → K) : Initial K :=
  ⟨w 0, 0, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩

theorem eval_bsZ (x : Fin 8 → K) (i : Fin 8) (P : MvPolynomial (Fin 8) K) :
    eval x (bsZ i P) = eval (update x i 0) P := by
  rw [bsZ, eval_aeval_update, map_zero]

theorem eval_bsDiff (x : Fin 8 → K) (i : Fin 8) (P : MvPolynomial (Fin 8) K) :
    eval x (bsDiff i P) = eval (update x i 1) P - eval (update x i 0) P := by
  rw [bsDiff, map_sub, eval_aeval_update, eval_aeval_update, map_zero, map_one]

/-- Evaluation of three cleared substitutions with a common denominator. -/
private theorem eval_hsub_three {G N₀ N₁ N₂ h : MvPolynomial (Fin 16) K} {u₀ u₁ u₂ : Fin 16}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (a₀ : AffIn u₀ G) (a₁ : AffIn u₁ G) (a₂ : AffIn u₂ G)
    (n₀₁ : u₁ ∉ N₀.vars) (n₀₂ : u₂ ∉ N₀.vars) (n₁₂ : u₂ ∉ N₁.vars)
    (k₁ : u₁ ∉ h.vars) (k₂ : u₂ ∉ h.vars)
    {w : Fin 16 → K} (hh : eval w h ≠ 0) :
    eval w (hsub (hsub (hsub G u₀ N₀ h) u₁ N₁ h) u₂ N₂ h) = eval w h ^ 3 *
      eval (update (update (update w u₂ (-eval w N₂ / eval w h)) u₁ (-eval w N₁ / eval w h)) u₀
        (-eval w N₀ / eval w h)) G := by
  have A1 : AffIn u₁ (hsub G u₀ N₀ h) := affIn_hsub h01.symm a₁ n₀₁ k₁
  have A2 : AffIn u₂ (hsub (hsub G u₀ N₀ h) u₁ N₁ h) :=
    affIn_hsub h12.symm (affIn_hsub h02.symm a₂ n₀₂ k₂) n₁₂ k₂
  rw [eval_hsub A2 hh]
  set w₂ := update w u₂ (-eval w N₂ / eval w h)
  have e2h : eval w₂ h = eval w h := eval_update_of_notMem_vars k₂ _ _
  rw [eval_hsub A1 (by rwa [e2h]), e2h, eval_update_of_notMem_vars n₁₂]
  set w₁ := update w₂ u₁ (-eval w N₁ / eval w h)
  have e1h : eval w₁ h = eval w h := by rw [eval_update_of_notMem_vars k₁, e2h]
  rw [eval_hsub a₀ (by rwa [e1h]), e1h, eval_update_of_notMem_vars n₀₁,
    eval_update_of_notMem_vars n₀₂]
  ring

variable {R : MvPolynomial (Fin 8) K} {a : K}

private theorem nm_bsN (R : MvPolynomial (Fin 8) K) (j : Fin 3) {k : Fin 16} (hk : 11 < k) :
    k ∉ (bsN R j).vars :=
  notMem_vars_rename_of_forall_ne (fun i ↦ by
    intro h; fin_cases j <;> fin_cases i <;> simp [bsLow, t0c₁₂₃, t0c₁₂₄, t0c₁₃₄] at h <;>
      subst h <;> simp at hk) _

private theorem nm_bsD (a : K) {k : Fin 16} (hk : k ≠ 0) : k ∉ (bsD a).vars := by
  intro h
  have := vars_mul (C a) (X 0 : MvPolynomial (Fin 16) K) h
  simp [vars_C, vars_X] at this
  exact hk this

private theorem eval_bsD (a : K) (w : Fin 16 → K) : eval w (bsD a) = a * w 0 := by
  simp [bsD]

private theorem affIn_bsG (hR : PolyMA R) {s : Fin 8} (hs0 : s ≠ 0) {k : Fin 16}
    (hk : bsUpperMap s = k) : AffIn k (bsG R) :=
  hk ▸ affIn_rename bsUpperMap_injective
    ((affIn_of_polyMA (polyMA_constPoly hR) s).aeval_update hs0 (by simp))

private theorem face_update_seven (a b c d e f g : K) :
    update (face a b c d e f g) 7 0 = face a b c d e f g := by
  ext i; fin_cases i <;> simp [face, update]

private theorem eval_bsN_eq (w : Fin 16 → K) (j : Fin 3) :
    eval w (bsN R j) = evalP R (update (update (w ∘ bsLow j) 1 0) 7 0) := by
  rw [bsN, eval_rename, eval_bsZ, eval_constPoly]

/-- **Evaluation of the cleared polynomial**: where `a w₀ ≠ 0`, `bsClear R a` evaluates to
`(a w₀)³` times the upper face `0` equation (slot `7 = 0`) at the packet `bsPacket w`. -/
theorem eval_bsClear (hR : PolyMA R) (hs : slopePoly R = C a * X 0) (w : Fin 16 → K)
    (haw : a * w 0 ≠ 0) :
    eval w (bsClear R a) =
      (a * w 0) ^ 3 * evalP R (update ((bsPacket w).upperFace (evalP R) 0) 7 0) := by
  have hD : eval w (bsD a) ≠ 0 := by rwa [eval_bsD]
  rw [bsClear, eval_hsub_three (by decide) (by decide) (by decide)
    (affIn_bsG hR (s := 4) (k := 12) (by decide) rfl)
    (affIn_bsG hR (s := 5) (k := 13) (by decide) rfl)
    (affIn_bsG hR (s := 6) (k := 14) (by decide) rfl) (nm_bsN R 0 (by decide))
    (nm_bsN R 0 (by decide)) (nm_bsN R 1 (by decide)) (nm_bsD a (by decide))
    (nm_bsD a (by decide)) hD, eval_bsD]
  congr 1
  rw [bsG, eval_rename, bsH, eval_bsZ, eval_constPoly, eval_bsN_eq, eval_bsN_eq, eval_bsN_eq]
  have f0 : update (update (w ∘ bsLow 0) 1 0) 7 0 = ![w 0, 0, w 2, w 3, w 5, w 6, w 8, 0] := by
    funext i; fin_cases i <;> simp [update, bsLow, t0c₁₂₃]
  have f1 : update (update (w ∘ bsLow 1) 1 0) 7 0 = ![w 0, 0, w 2, w 4, w 5, w 7, w 9, 0] := by
    funext i; fin_cases i <;> simp [update, bsLow, t0c₁₂₄]
  have f2 : update (update (w ∘ bsLow 2) 1 0) 7 0 = ![w 0, 0, w 3, w 4, w 6, w 7, w 10, 0] := by
    funext i; fin_cases i <;> simp [update, bsLow, t0c₁₃₄]
  rw [f0, f1, f2]
  have hsl : ∀ F : Fin 8 → K, slope (evalP R) F = a * F 0 := slope_evalP_of_baseSlope hs
  simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
    solve, hsl, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
    face_update_seven]
  congr 1
  funext j
  fin_cases j <;>
    simp [bsPacket, face, bsUpperMap, update]

/-- **The cleared polynomial vanishes** under generic agreement (infinite field). -/
theorem bsClear_eq_zero [Infinite K] (hR : PolyMA R) (ha : a ≠ 0) (hs : slopePoly R = C a * X 0)
    (h : GenericAgree (evalP R)) : bsClear R a = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X 0 * X 2)
    (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) fun w hw ↦ ?_
  simp only [map_mul, eval_X] at hw
  rw [eval_bsClear hR hs w (mul_ne_zero ha (left_ne_zero_of_mul hw)),
    baseSlope_boundary₁ hR hs h (bsPacket w) (mul_ne_zero ha (left_ne_zero_of_mul hw)) rfl
      (right_ne_zero_of_mul hw), mul_zero]

/-! ## Cancelling the three substitutions -/

/-- Substitutions in two different variables commute when neither value involves the other
variable. -/
private theorem aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
    (hc : j ∉ c.vars) (hd : i ∉ d.vars) (P : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) j d) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) j d)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c) P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X]
  by_cases hki : k = i
  · subst hki
    rw [update_of_ne hij, aeval_X, update_self, aeval_update_eq_self hc]
  · by_cases hkj : k = j
    · subst hkj
      rw [update_self, aeval_update_eq_self hd, update_of_ne hki, aeval_X, update_self]
    · rw [update_of_ne hkj, update_of_ne hki, aeval_X, aeval_X, update_of_ne hki,
        update_of_ne hkj]

theorem bsDiff_bsZ_comm {i j : Fin 8} (hij : i ≠ j) (P : MvPolynomial (Fin 8) K) :
    bsDiff i (bsZ j P) = bsZ j (bsDiff i P) := by
  rw [bsDiff, bsZ, bsZ, bsDiff, map_sub, aeval_update_comm hij (by simp) (by simp),
    aeval_update_comm hij (by simp) (by simp)]

private theorem splitPair_bsZ_one (hR : PolyMA R) (ha : a ≠ 0) (hE : bsE R ≠ 0) :
    SplitPair 6 (bsZ 1 (constPoly R)) (C a * X 0) := by
  have hA : AffIn 6 (bsZ 1 (constPoly R)) :=
    (affIn_of_polyMA (polyMA_constPoly hR) 6).aeval_update (by decide) (by simp)
  refine ⟨bsZ 6 (bsZ 1 (constPoly R)), bsDiff 6 (bsZ 1 (constPoly R)), C a * X 0, 0,
    self_notMem_vars_bsZ _ _, self_notMem_vars_bsDiff _ _, ?_, by simp, hA.eq_bsZ_add,
    by ring, ?_⟩
  · intro h
    have := vars_mul (C a) (X 0 : MvPolynomial (Fin 8) K) h
    simp [vars_C, vars_X] at this
  · rw [bsDiff_bsZ_comm (by decide), zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) (X_ne_zero _)) hE

private theorem splitPair_bsN (hR : PolyMA R) (ha : a ≠ 0) (hE : bsE R ≠ 0) (j : Fin 3)
    {k : Fin 16} (hk : bsLow j 6 = k) : SplitPair k (bsN R j) (bsD a) := by
  have hinj : Injective (bsLow j) := by
    fin_cases j
    exacts [t0c₁₂₃_injective, t0c₁₂₄_injective, t0c₁₃₄_injective]
  have h0 : bsLow j 0 = 0 := by fin_cases j <;> rfl
  have := splitPair_rename hinj (splitPair_bsZ_one hR ha hE)
  rwa [hk, map_mul, rename_C, rename_X, h0] at this

/-- **Cancelling the three substitutions**: `bsClear R a = 0` with `bsE R ≠ 0` forces
`bsH R = 0`. No generic agreement, slope hypothesis or infinite field is used. -/
theorem bsH_eq_zero_of_bsClear_eq_zero (hR : PolyMA R) (ha : a ≠ 0) (hE : bsE R ≠ 0)
    (h0 : bsClear R a = 0) : bsH R = 0 := by
  have nG : ∀ k : Fin 16, (∀ i, bsUpperMap i ≠ k) → k ∉ (bsG R).vars :=
    fun k hk ↦ notMem_vars_rename_of_forall_ne hk _
  have nN : ∀ (j : Fin 3) (k : Fin 16), (∀ i, bsLow j i ≠ k) → k ∉ (bsN R j).vars :=
    fun j k hk ↦ notMem_vars_rename_of_forall_ne hk _
  have a12 := affIn_bsG hR (s := 4) (k := 12) (by decide) rfl
  have a13 := affIn_bsG hR (s := 5) (k := 13) (by decide) rfl
  have a14 := affIn_bsG hR (s := 6) (k := 14) (by decide) rfl
  have g2 := eq_zero_of_hsub_eq_zero (k := 10)
    (affIn_hsub (by decide) (affIn_hsub (by decide) a14 (nm_bsN R 0 (by decide))
      (nm_bsD a (by decide))) (nm_bsN R 1 (by decide)) (nm_bsD a (by decide)))
    (notMem_vars_hsub (notMem_vars_hsub (nG 10 (by decide)) (nN 0 10 (by decide))
      (nm_bsD a (by decide))) (nN 1 10 (by decide)) (nm_bsD a (by decide)))
    (splitPair_bsN hR ha hE 2 rfl) h0
  have g1 := eq_zero_of_hsub_eq_zero (k := 9)
    (affIn_hsub (by decide) a13 (nm_bsN R 0 (by decide)) (nm_bsD a (by decide)))
    (notMem_vars_hsub (nG 9 (by decide)) (nN 0 9 (by decide)) (nm_bsD a (by decide)))
    (splitPair_bsN hR ha hE 1 rfl) g2
  have g0 := eq_zero_of_hsub_eq_zero (k := 8) a12 (nG 8 (by decide))
    (splitPair_bsN hR ha hE 0 rfl) g1
  exact rename_injective _ bsUpperMap_injective (by rw [← bsG, g0, map_zero])

/-- `bsDiff i R = bsDiff i (constPoly R)` (`i ≠ 0, 7`) in the base-slope branch. -/
private theorem bsDiff_eq_const (hR : PolyMA R) (hs : slopePoly R = C a * X 0) {i : Fin 8}
    (h0 : i ≠ 0) (h7 : i ≠ 7) : bsDiff i R = bsDiff i (constPoly R) := by
  conv_lhs => rw [eq_baseSlope_add hR hs]
  simp only [bsDiff, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq,
    update_of_ne (Ne.symm h7), update_of_ne (Ne.symm h0)]
  ring

/-- **Outer-slice vanishing, first conjunct**: with `bsH R ≠ 0` and generic agreement (infinite
field), every monomial of `R` containing `X₆` contains `X₁`: `bsZ 1 (bsDiff 6 R) = 0`. -/
theorem baseSlope_outerSlice₁ [Infinite K] (hR : PolyMA R) (ha : a ≠ 0)
    (hs : slopePoly R = C a * X 0) (hH : bsH R ≠ 0) (h : GenericAgree (evalP R)) :
    bsZ 1 (bsDiff 6 R) = 0 := by
  have hE : bsE R = 0 := by
    by_contra hE
    exact hH (bsH_eq_zero_of_bsClear_eq_zero hR ha hE (bsClear_eq_zero hR ha hs h))
  rw [bsDiff_eq_const hR hs (by decide) (by decide)]
  exact hE

/-- Renaming along an injective map commutes with a substitution by a rename-fixed value. -/
private theorem rename_aeval_update {ρ : Fin 8 → Fin 8} (hρ : Injective ρ) (i : Fin 8)
    {c : MvPolynomial (Fin 8) K} (hc : rename ρ c = c) (P : MvPolynomial (Fin 8) K) :
    rename ρ (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) (ρ i) c) (rename ρ P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X, rename_X]
  by_cases hki : k = i
  · subst hki; rw [update_self, update_self, hc]
  · rw [update_of_ne hki, update_of_ne (hρ.ne hki), rename_X]

theorem rename_bsZ {ρ : Fin 8 → Fin 8} (hρ : Injective ρ) (i : Fin 8) (P : MvPolynomial (Fin 8) K) :
    rename ρ (bsZ i P) = bsZ (ρ i) (rename ρ P) :=
  rename_aeval_update hρ i (map_zero _) P

theorem rename_bsDiff {ρ : Fin 8 → Fin 8} (hρ : Injective ρ) (i : Fin 8)
    (P : MvPolynomial (Fin 8) K) : rename ρ (bsDiff i P) = bsDiff (ρ i) (rename ρ P) := by
  rw [bsDiff, bsDiff, map_sub, rename_aeval_update hρ i (map_one _),
    rename_aeval_update hρ i (map_zero _)]

/-- **Outer-slice vanishing**: for irreducible multi-affine `R` in the base-slope branch with
generic agreement (infinite field), `bsZ 1 (bsDiff 6 R) = 0` and `bsZ 3 (bsDiff 4 R) = 0`. Not a
classification of `U₀`. -/
theorem baseSlope_outerSlices [Infinite K] (hirr : Irreducible R) (hR : PolyMA R) (ha : a ≠ 0)
    (hs : slopePoly R = C a * X 0) (h : GenericAgree (evalP R)) :
    bsZ 1 (bsDiff 6 R) = 0 ∧ bsZ 3 (bsDiff 4 R) = 0 := by
  refine ⟨baseSlope_outerSlice₁ hR ha hs (baseSlope_rest_ne_zero hirr hR ha hs) h, ?_⟩
  set ρ := Symmetry.gen 2
  have hρ : Injective ρ := ρ.injective
  have hirr' := irreducible_rename_gen_two hirr
  have hR' := polyMA_rename_gen_two hR
  have hs' : slopePoly (rename ρ R) = C a * X 0 := by
    have e := congrArg (rename ρ) hs
    rw [slopePoly, map_sub, rename_aeval_update hρ 7 (map_one _),
      rename_aeval_update hρ 7 (map_zero _), map_mul, rename_C, rename_X] at e
    exact e
  have key := baseSlope_outerSlice₁ hR' ha hs' (baseSlope_rest_ne_zero hirr' hR' ha hs')
    (genericAgree_rename_gen_two h)
  have e : bsZ 1 (bsDiff 6 (rename ρ R)) = rename ρ (bsZ 3 (bsDiff 4 R)) := by
    rw [rename_bsZ hρ, rename_bsDiff hρ]
    rfl
  rw [e] at key
  exact rename_injective _ hρ (by rw [key, map_zero])

/-! ## Project-local Mathlib supplement — total degree of a splitting `A + X_i B` -/

section Degree

variable {σ : Type*} [DecidableEq σ]

omit [DecidableEq σ] in
private theorem eq_zero_of_mem_support_of_notMem_vars {i : σ} {A : MvPolynomial σ K}
    (hA : i ∉ A.vars) {m : σ →₀ ℕ} (hm : m ∈ A.support) : m i = 0 := by
  by_contra h
  exact hA ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩)

/-- The `X_i`-free part does not raise the total degree. Project-local. -/
theorem totalDegree_le_totalDegree_add_X_mul {i : σ} {A : MvPolynomial σ K} (hA : i ∉ A.vars)
    (B : MvPolynomial σ K) : A.totalDegree ≤ (A + X i * B).totalDegree := by
  refine totalDegree_le_of_support_subset fun m hm ↦ ?_
  have hmi := eq_zero_of_mem_support_of_notMem_vars hA hm
  have hc := mem_support_iff.mp hm
  rw [mem_support_iff]
  simpa [coeff_X_mul', Finsupp.mem_support_iff, hmi] using hc

/-- The `X_i`-coefficient has total degree at least one less. Project-local. -/
theorem totalDegree_add_one_le_of_X_mul {i : σ} {A B : MvPolynomial σ K} (hA : i ∉ A.vars)
    (hB : B ≠ 0) : B.totalDegree + 1 ≤ (A + X i * B).totalDegree := by
  have h1 : (X i * B).totalDegree = B.totalDegree + 1 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero i) hB, totalDegree_X, add_comm]
  rw [← h1]
  refine totalDegree_le_of_support_subset fun m hm ↦ ?_
  have hc := mem_support_iff.mp hm
  rw [coeff_X_mul'] at hc
  split_ifs at hc with hmi
  · have : A.coeff m = 0 := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hmi
        (eq_zero_of_mem_support_of_notMem_vars hA (mem_support_iff.mpr h))
    rw [mem_support_iff]
    simpa [coeff_X_mul', hmi, this] using hc
  · exact absurd rfl hc

end Degree

theorem totalDegree_bsZ_le {i : Fin 8} {P : MvPolynomial (Fin 8) K} (h : AffIn i P) :
    (bsZ i P).totalDegree ≤ P.totalDegree := by
  conv_rhs => rw [h.eq_bsZ_add]
  exact totalDegree_le_totalDegree_add_X_mul (self_notMem_vars_bsZ i P) _

theorem totalDegree_bsDiff_add_one_le {i : Fin 8} {P : MvPolynomial (Fin 8) K} (h : AffIn i P)
    (h0 : bsDiff i P ≠ 0) : (bsDiff i P).totalDegree + 1 ≤ P.totalDegree := by
  conv_rhs => rw [h.eq_bsZ_add]
  exact totalDegree_add_one_le_of_X_mul (self_notMem_vars_bsZ i P) h0

theorem AffIn.bsZ {i j : Fin 8} {P : MvPolynomial (Fin 8) K} (h : AffIn j P) (hij : j ≠ i) :
    AffIn j (bsZ i P) :=
  h.aeval_update hij (by simp)

theorem AffIn.bsDiff {i j : Fin 8} {P : MvPolynomial (Fin 8) K} (h : AffIn j P) (hij : j ≠ i) :
    AffIn j (bsDiff i P) :=
  (h.aeval_update hij (by simp)).sub (h.aeval_update hij (by simp))

/-- A coefficient `S` with `X_i X_j S` inside a polynomial of total degree `≤ 2` is a constant. -/
private theorem eq_C_of_X_mul_le_two {i : Fin 8} {P S : MvPolynomial (Fin 8) K} (h : AffIn i P)
    (hdeg : P.totalDegree ≤ 2) {j : Fin 8} (hS : bsDiff i P = X j * S) : S = C (S.coeff 0) := by
  refine totalDegree_eq_zero_iff_eq_C.mp ?_
  by_cases hS0 : S = 0
  · rw [hS0, totalDegree_zero]
  have h1 := totalDegree_bsDiff_add_one_le h (by rw [hS]; exact mul_ne_zero (X_ne_zero j) hS0)
  rw [hS, totalDegree_mul_of_isDomain (X_ne_zero j) hS0, totalDegree_X] at h1
  omega

theorem bsZ_X_mul {i j : Fin 8} (hji : j ≠ i) (P : MvPolynomial (Fin 8) K) :
    bsZ i (X j * P) = X j * bsZ i P := by
  rw [bsZ, bsZ, map_mul, aeval_X, update_of_ne hji]

private theorem eq_X_mul_of_bsZ_eq_zero {i : Fin 8} {P : MvPolynomial (Fin 8) K} (h : AffIn i P)
    (h0 : bsZ i P = 0) : P = X i * bsDiff i P := by
  conv_lhs => rw [h.eq_bsZ_add, h0, zero_add]

private theorem polyMA_of_affIn {P : MvPolynomial (Fin 8) K} (h : ∀ j, AffIn j P) : PolyMA P :=
  fun j ↦ (h j).degreeOf_le_one

/-- **Quadratic shape** of the base-slope branch: under the hypotheses of
`baseSlope_outerSlices` and `totalDegree R ≤ 2`,
`R = C a X₀ X₇ + C b₆ X₁ X₆ + C b₄ X₃ X₄ + R'` with `R'` multi-affine of total degree `≤ 2` in
the variables `{0, 1, 2, 3, 5}`, and `b₆, b₄ ≠ 0`. Not a classification of `U₀`. -/
theorem baseSlope_quadratic_shape [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (ha : a ≠ 0) (hs : slopePoly R = C a * X 0) (h : GenericAgree (evalP R))
    (hdeg : R.totalDegree ≤ 2) :
    ∃ b₆ b₄ : K, ∃ R' : MvPolynomial (Fin 8) K, PolyMA R' ∧ R'.totalDegree ≤ 2 ∧
      R'.vars ⊆ {0, 1, 2, 3, 5} ∧
      R = C a * X 0 * X 7 + C b₆ * X 1 * X 6 + C b₄ * X 3 * X 4 + R' ∧ b₆ ≠ 0 ∧ b₄ ≠ 0 := by
  obtain ⟨o1, o3⟩ := baseSlope_outerSlices hirr hR ha hs h
  set B := constPoly R with hB
  have hB7 : (7 : Fin 8) ∉ B.vars := fun hm ↦ by
    have := vars_constPoly_subset R hm
    simp at this
  have hRB := eq_baseSlope_add hR hs
  rw [← hB] at hRB
  have aB : ∀ j, AffIn j B := affIn_of_polyMA (polyMA_constPoly hR)
  have degB : B.totalDegree ≤ 2 := by
    refine le_trans ?_ hdeg
    rw [hRB, add_comm]
    exact totalDegree_le_totalDegree_add_X_mul hB7 _
  -- the `X₆` part
  have e6 : bsDiff 6 B = X 1 * bsDiff 1 (bsDiff 6 B) := by
    refine eq_X_mul_of_bsZ_eq_zero ((aB 1).bsDiff (by decide)) ?_
    rw [← bsDiff_eq_const hR hs (by decide) (by decide)]; exact o1
  have hS6 := eq_C_of_X_mul_le_two (aB 6) degB e6
  set b₆ := (bsDiff 1 (bsDiff 6 B)).coeff 0
  -- the `X₄` part
  set B' := bsZ 6 B with hB'
  have aB' : ∀ j, j ≠ 6 → AffIn j B' := fun j hj ↦ (aB j).bsZ hj
  have degB' : B'.totalDegree ≤ 2 := (totalDegree_bsZ_le (aB 6)).trans degB
  have e4R : bsDiff 4 R = X 3 * bsDiff 3 (bsDiff 4 R) :=
    eq_X_mul_of_bsZ_eq_zero ((affIn_of_polyMA hR 3).bsDiff (by decide)) o3
  have e4 : bsDiff 4 B' = X 3 * bsZ 6 (bsDiff 3 (bsDiff 4 R)) := by
    rw [hB', bsDiff_bsZ_comm (by decide), hB, ← bsDiff_eq_const hR hs (by decide) (by decide)]
    conv_lhs => rw [e4R]
    rw [bsZ_X_mul (by decide)]
  have hS4 := eq_C_of_X_mul_le_two (aB' 4 (by decide)) degB' e4
  set b₄ := (bsZ 6 (bsDiff 3 (bsDiff 4 R))).coeff 0
  set R' := bsZ 4 B' with hR'
  have hB'eq : B' = R' + X 4 * (X 3 * C b₄) := by
    conv_lhs => rw [(aB' 4 (by decide)).eq_bsZ_add, e4]
    rw [← hS4]
  have hBeq : B = B' + X 6 * (X 1 * C b₆) := by
    conv_lhs => rw [(aB 6).eq_bsZ_add, e6]
    rw [← hS6]
  have hReq : R = C a * X 0 * X 7 + C b₆ * X 1 * X 6 + C b₄ * X 3 * X 4 + R' := by
    rw [hRB, hBeq, hB'eq]; ring
  -- variables of `R'`
  have n4 : (4 : Fin 8) ∉ R'.vars := self_notMem_vars_bsZ _ _
  have n6 : (6 : Fin 8) ∉ R'.vars := notMem_vars_bsZ _ (self_notMem_vars_bsZ _ _)
  have n7 : (7 : Fin 8) ∉ R'.vars := notMem_vars_bsZ _ (notMem_vars_bsZ _ hB7)
  have hvars : R'.vars ⊆ {0, 1, 2, 3, 5} := fun j hj ↦ by
    have j4 : j ≠ 4 := fun e ↦ n4 (e ▸ hj)
    have j6 : j ≠ 6 := fun e ↦ n6 (e ▸ hj)
    have j7 : j ≠ 7 := fun e ↦ n7 (e ▸ hj)
    revert j4 j6 j7
    fin_cases j <;> decide
  have aR' : ∀ j, AffIn j R' := fun j ↦ by
    by_cases j4 : j = 4
    · subst j4; exact affIn_of_notMem n4
    by_cases j6 : j = 6
    · subst j6; exact affIn_of_notMem n6
    exact (aB' j j6).bsZ j4
  have degR' : R'.totalDegree ≤ 2 := (totalDegree_bsZ_le (aB' 4 (by decide))).trans degB'
  -- nonvanishing of `b₆`, `b₄`
  have h0 : (0 : Fin 8) ∈ R.vars := by
    have : (0 : Fin 8) ∈ (slopePoly R).vars := by
      rw [hs, vars_C_mul _ ha, vars_X]; simp
    exact Finset.mem_of_mem_erase (vars_slopePoly_subset R this)
  have h6 := six_mem_vars_of_three_mem_vars hirr hR h (three_mem_vars_of_zero_mem_vars hirr hR h h0)
  have h4 := four_mem_vars_of_one_mem_vars hirr hR h (one_mem_vars_of_zero_mem_vars hirr hR h h0)
  have nX : ∀ {k j : Fin 8}, k ≠ j → k ∉ (X j : MvPolynomial (Fin 8) K).vars := fun hkj ↦ by
    rw [vars_X]; simpa using hkj
  have nC : ∀ {k : Fin 8} (c : K), k ∉ (C c : MvPolynomial (Fin 8) K).vars := fun c ↦ by
    rw [vars_C]; simp
  refine ⟨b₆, b₄, R', polyMA_of_affIn aR', degR', hvars, hReq, ?_, ?_⟩
  · rintro hb
    refine absurd h6 ?_
    rw [hReq, hb, C_0, zero_mul, zero_mul, add_zero]
    refine bs_nm_add (bs_nm_add ?_ ?_) n6
    · exact bs_nm_mul (bs_nm_mul (nC _) (nX (by decide))) (nX (by decide))
    · exact bs_nm_mul (bs_nm_mul (nC _) (nX (by decide))) (nX (by decide))
  · rintro hb
    refine absurd h4 ?_
    rw [hReq, hb, C_0, zero_mul, zero_mul, add_zero]
    refine bs_nm_add (bs_nm_add ?_ ?_) n4
    · exact bs_nm_mul (bs_nm_mul (nC _) (nX (by decide))) (nX (by decide))
    · exact bs_nm_mul (bs_nm_mul (nC _) (nX (by decide))) (nX (by decide))

/-! ## Project-local Mathlib supplement — multilinear expansion -/

private theorem eq_C_of_vars_eq_empty {P : MvPolynomial (Fin 8) K} (h : P.vars ⊆ ∅) :
    P = C (P.coeff 0) := by
  refine totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_eq_zero_iff _ _).mpr fun m hm j ↦ ?_)
  by_contra hj
  have := h ((mem_vars_iff_mem_support j).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hj⟩)
  simp at this

private theorem vars_bsZ_subset {i : Fin 8} {P : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)}
    (h : P.vars ⊆ insert i S) : (bsZ i P).vars ⊆ S := fun j hj ↦ by
  by_contra hjS
  by_cases hji : j = i
  · subst hji; exact self_notMem_vars_bsZ j P hj
  · exact notMem_vars_bsZ i (fun hm ↦ hjS ((Finset.mem_insert.mp (h hm)).resolve_left hji)) hj

private theorem vars_bsDiff_subset {i : Fin 8} {P : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)}
    (h : P.vars ⊆ insert i S) : (bsDiff i P).vars ⊆ S := fun j hj ↦ by
  by_contra hjS
  by_cases hji : j = i
  · subst hji; exact self_notMem_vars_bsDiff j P hj
  · exact notMem_vars_bsDiff i (fun hm ↦ hjS ((Finset.mem_insert.mp (h hm)).resolve_left hji)) hj

/-- **Multilinear expansion**: a polynomial affine in each variable of `S` and involving only
variables of `S` is `∑_{T ⊆ S} c_T ∏_{i ∈ T} X_i`, with `c_T = 0` once `|T|` exceeds the total
degree. Project-local. -/
theorem exists_multilinear_expansion (S : Finset (Fin 8)) :
    ∀ P : MvPolynomial (Fin 8) K, (∀ j ∈ S, AffIn j P) → P.vars ⊆ S →
      ∃ c : Finset (Fin 8) → K, (∀ T, P.totalDegree < T.card → c T = 0) ∧
        P = ∑ T ∈ S.powerset, C (c T) * ∏ i ∈ T, X i := by
  induction S using Finset.induction_on with
  | empty =>
    intro P _ hv
    refine ⟨fun T ↦ if T = ∅ then P.coeff 0 else 0, fun T hT ↦ ?_, ?_⟩
    · have : T ≠ ∅ := by rintro rfl; simp at hT
      simp [this]
    · simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty,
        mul_one]
      exact eq_C_of_vars_eq_empty hv
  | insert i S hi ih =>
    intro P ha hv
    have hP := (ha i (Finset.mem_insert_self i S)).eq_bsZ_add
    obtain ⟨cA, hcA, hA⟩ := ih (bsZ i P)
      (fun j hj ↦ (ha j (Finset.mem_insert_of_mem hj)).bsZ (fun e ↦ hi (e ▸ hj)))
      (vars_bsZ_subset hv)
    have hB : ∃ cB : Finset (Fin 8) → K,
        (∀ T, (P.totalDegree < T.card + 1) → cB T = 0) ∧
          bsDiff i P = ∑ T ∈ S.powerset, C (cB T) * ∏ i ∈ T, X i := by
      by_cases hB0 : bsDiff i P = 0
      · exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, by simp [hB0]⟩
      obtain ⟨cB, hcB, hB⟩ := ih (bsDiff i P)
        (fun j hj ↦ (ha j (Finset.mem_insert_of_mem hj)).bsDiff (fun e ↦ hi (e ▸ hj)))
        (vars_bsDiff_subset hv)
      have hd := totalDegree_bsDiff_add_one_le (ha i (Finset.mem_insert_self i S)) hB0
      exact ⟨cB, fun T hT ↦ hcB T (by omega), hB⟩
    obtain ⟨cB, hcB, hB⟩ := hB
    refine ⟨fun T ↦ if i ∈ T then cB (T.erase i) else cA T, fun T hT ↦ ?_, ?_⟩
    · by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte]
        refine hcB _ ?_
        rw [Finset.card_erase_of_mem hiT]
        have := Finset.card_pos.mpr ⟨i, hiT⟩
        omega
      · simp only [hiT, ↓reduceIte]
        exact hcA T (lt_of_le_of_lt (totalDegree_bsZ_le (ha i (Finset.mem_insert_self i S))) hT)
    · rw [Finset.sum_powerset_insert hi]
      conv_lhs => rw [hP, hA, hB]
      rw [Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have : i ∉ T := fun h ↦ hi (Finset.mem_powerset.mp hT h)
        simp [this]
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have : i ∉ T := fun h ↦ hi (Finset.mem_powerset.mp hT h)
        simp only [Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert this,
          Finset.prod_insert this]
        ring

/-- The sixteen-coefficient form of a multi-affine quadratic in `X₀, X₁, X₂, X₃, X₅`. -/
private theorem quad_expand {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hd : P.totalDegree ≤ 2)
    (hv : P.vars ⊆ {0, 1, 2, 3, 5}) :
    ∃ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀ g₁₁ g₁₂ g₁₃ g₁₄ g₁₅ g₁₆ : K,
      P = C g₁ + C g₂ * X 0 + C g₃ * X 1 + C g₄ * X 2 + C g₅ * X 3 + C g₆ * X 5 +
        C g₇ * X 0 * X 1 + C g₈ * X 0 * X 2 + C g₉ * X 0 * X 3 + C g₁₀ * X 0 * X 5 +
        C g₁₁ * X 1 * X 2 + C g₁₂ * X 1 * X 3 + C g₁₃ * X 1 * X 5 + C g₁₄ * X 2 * X 3 +
        C g₁₅ * X 2 * X 5 + C g₁₆ * X 3 * X 5 := by
  obtain ⟨c, hc, hP'⟩ := exists_multilinear_expansion {0, 1, 2, 3, 5} P
    (fun j _ ↦ affIn_of_polyMA hP j) hv
  have hc' : c = fun T ↦ if T.card ≤ 2 then c T else 0 := by
    funext T
    split_ifs with hT
    · rfl
    · exact hc T (by omega)
  rw [hc'] at hP'
  simp only [Finset.sum_powerset_insert (show (0 : Fin 8) ∉ ({1, 2, 3, 5} : Finset (Fin 8)) by
      decide),
    Finset.sum_powerset_insert (show (1 : Fin 8) ∉ ({2, 3, 5} : Finset (Fin 8)) by decide),
    Finset.sum_powerset_insert (show (2 : Fin 8) ∉ ({3, 5} : Finset (Fin 8)) by decide),
    Finset.sum_powerset_insert (show (3 : Fin 8) ∉ ({5} : Finset (Fin 8)) by decide),
    show ({5} : Finset (Fin 8)).powerset = {∅, {5}} by decide,
    Finset.sum_pair (show (∅ : Finset (Fin 8)) ≠ {5} by decide)] at hP'
  simp (config := { decide := true }) only [Finset.prod_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.prod_singleton, Finset.prod_empty, Finset.insert_empty] at hP'
  refine ⟨c ∅, c {0}, c {1}, c {2}, c {3}, c {5}, c {0, 1}, c {0, 2}, c {0, 3}, c {0, 5},
    c {1, 2}, c {1, 3}, c {1, 5}, c {2, 3}, c {2, 5}, c {3, 5}, ?_⟩
  rw [hP']
  simp
  ring

/-! ## The quadratic case: the two cleared pair forms -/

/-- The sixteen-term quadratic `∑ g_k m_k` in `f₀, f₁, f₂, f₃, f₅` (the blueprint's `g₁ … g₁₆`
are `g 0 … g 15`). -/
def bsQuad {A : Type*} [CommRing A] (g : Fin 16 → A) (f₀ f₁ f₂ f₃ f₅ : A) : A :=
  g 0 + g 1 * f₀ + g 2 * f₁ + g 3 * f₂ + g 4 * f₃ + g 5 * f₅ + g 6 * f₀ * f₁ + g 7 * f₀ * f₂ +
    g 8 * f₀ * f₃ + g 9 * f₀ * f₅ + g 10 * f₁ * f₂ + g 11 * f₁ * f₃ + g 12 * f₁ * f₅ +
    g 13 * f₂ * f₃ + g 14 * f₂ * f₅ + g 15 * f₃ * f₅

/-- The quadratic base-slope shape `C a X₀ X₇ + C b₆ X₁ X₆ + C b₄ X₃ X₄ + ∑ g_k m_k`. -/
def bsShape (a b₆ b₄ : K) (g : Fin 16 → K) : MvPolynomial (Fin 8) K :=
  C a * X 0 * X 7 + C b₆ * X 1 * X 6 + C b₄ * X 3 * X 4 +
    bsQuad (fun i ↦ C (g i)) (X 0) (X 1) (X 2) (X 3) (X 5)

/-- The cleared pair form `F₁` (upper face `0`, `x₁ = 0`). -/
private def bsF₁ {A : Type*} [CommRing A] (a b₆ b₄ : A) (g : Fin 16 → A)
    (x x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ : A) : A :=
  a * x * bsQuad g 0 x₁₂ x₁₃ x₁₄ 0 - b₆ * x₁₂ * (b₄ * x₄ * x₁₃ + bsQuad g x 0 x₃ x₄ x₁₄) -
    b₄ * x₁₄ * (b₄ * x₃ * x₁₂ + bsQuad g x 0 x₂ x₃ x₁₃) -
    (b₄ * x₄ * x₁₂ + bsQuad g x 0 x₂ x₄ x₁₄) * (g 5 + g 12 * x₁₂ + g 14 * x₁₃ + g 15 * x₁₄)

/-- The cleared pair form `F₂` (upper face `1`, `x₂ = 0`). -/
private def bsF₂ {A : Type*} [CommRing A] (a b₆ b₄ : A) (g : Fin 16 → A)
    (x x₁ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ _x₃₄ : A) : A :=
  a * x * bsQuad g 0 x₁₂ x₂₃ x₂₄ 0 - b₆ * x₁₂ * (b₄ * x₄ * x₂₃ + bsQuad g x 0 x₃ x₄ x₂₄) -
    b₄ * x₂₄ * (b₆ * x₁ * x₂₃ + b₄ * x₃ * x₁₂ + bsQuad g x x₁ 0 x₃ x₁₃) -
    (b₆ * x₁ * x₂₄ + b₄ * x₄ * x₁₂ + bsQuad g x x₁ 0 x₄ x₁₄) *
      (g 5 + g 12 * x₁₂ + g 14 * x₂₃ + g 15 * x₂₄)

variable {b₆ b₄ : K} {g : Fin 16 → K}

private theorem evalP_bsShape (f : Fin 8 → K) :
    evalP (bsShape a b₆ b₄ g) f =
      a * f 0 * f 7 + b₆ * f 1 * f 6 + b₄ * f 3 * f 4 + bsQuad g (f 0) (f 1) (f 2) (f 3) (f 5) := by
  simp [evalP, bsShape, bsQuad]

private theorem multiAffine_bsShape : MultiAffine (evalP (bsShape a b₆ b₄ g)) := by
  intro f i y
  simp only [evalP_bsShape]
  fin_cases i <;> simp [update, bsQuad] <;> ring

private theorem slope_bsShape (f : Fin 8 → K) : slope (evalP (bsShape a b₆ b₄ g)) f = a * f 0 := by
  simp only [slope, evalP_bsShape]
  simp [update]

private theorem bsF₁_eq_zero [Infinite K] (ha : a ≠ 0) (h : GenericAgree (evalP (bsShape a b₆ b₄ g)))
    (x x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ : K) : bsF₁ a b₆ b₄ g x x₂ x₃ x₄ x₁₂ x₁₃ x₁₄ = 0 := by
  set p : MvPolynomial (Fin 7) K := bsF₁ (C a) (C b₆) (C b₄) (fun i ↦ C (g i)) (X 0) (X 1) (X 2)
    (X 3) (X 4) (X 5) (X 6) with hp_def
  have hev : ∀ z : Fin 7 → K, eval z p = bsF₁ a b₆ b₄ g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) :=
    fun z ↦ by simp [p, bsF₁, bsQuad]
  have hp : p = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X 0 * X 1)
      (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) fun z hz ↦ ?_
    simp only [map_mul, eval_X] at hz
    have hz0 : z 0 ≠ 0 := left_ne_zero_of_mul hz
    have hb := boundary_gen multiAffine_bsShape slope_bsShape h
      ⟨z 0, 0, z 1, z 2, z 3, z 4, z 5, z 6, 0, 0, 0⟩ (mul_ne_zero ha hz0) 1 0 rfl
      (right_ne_zero_of_mul hz)
    have key : bsF₁ a b₆ b₄ g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) =
        a * z 0 * evalP (bsShape a b₆ b₄ g) (update ((⟨z 0, 0, z 1, z 2, z 3, z 4, z 5, z 6, 0, 0,
          0⟩ : Initial K).upperFace (evalP (bsShape a b₆ b₄ g)) 0) 7 0) := by
      simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃, Initial.x₁₂₄,
        Initial.x₁₃₄, solve, slope_bsShape, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, face_update_seven, evalP_bsShape]
      simp [face, bsF₁, bsQuad]
      field_simp
      ring
    rw [hev, key, hb, mul_zero]
  have := congrArg (MvPolynomial.eval ![x, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄]) hp
  rw [hev, map_zero] at this
  simpa using this

private theorem bsF₂_eq_zero [Infinite K] (ha : a ≠ 0) (h : GenericAgree (evalP (bsShape a b₆ b₄ g)))
    (x x₁ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ : K) :
    bsF₂ a b₆ b₄ g x x₁ x₃ x₄ x₁₂ x₁₃ x₁₄ x₂₃ x₂₄ x₃₄ = 0 := by
  set p : MvPolynomial (Fin 10) K := bsF₂ (C a) (C b₆) (C b₄) (fun i ↦ C (g i)) (X 0) (X 1) (X 2)
    (X 3) (X 4) (X 5) (X 6) (X 7) (X 8) (X 9) with hp_def
  have hev : ∀ z : Fin 10 → K, eval z p =
      bsF₂ a b₆ b₄ g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) :=
    fun z ↦ by simp [p, bsF₂, bsQuad]
  have hp : p = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X 0 * X 1)
      (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) fun z hz ↦ ?_
    simp only [map_mul, eval_X] at hz
    have hz0 : z 0 ≠ 0 := left_ne_zero_of_mul hz
    have hb := boundary_gen multiAffine_bsShape slope_bsShape h
      ⟨z 0, z 1, 0, z 2, z 3, z 4, z 5, z 6, z 7, z 8, z 9⟩ (mul_ne_zero ha hz0) 0 1 rfl
      (right_ne_zero_of_mul hz)
    have key : bsF₂ a b₆ b₄ g (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) =
        a * z 0 * evalP (bsShape a b₆ b₄ g) (update ((⟨z 0, z 1, 0, z 2, z 3, z 4, z 5, z 6, z 7,
          z 8, z 9⟩ : Initial K).upperFace (evalP (bsShape a b₆ b₄ g)) 1) 7 0) := by
      simp only [Initial.upperFace, Initial.faceUpper₂, Initial.x₁₂₃, Initial.x₁₂₄,
        Initial.x₂₃₄, solve, slope_bsShape, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₂₃₄, face_update_seven, evalP_bsShape]
      simp [face, bsF₂, bsQuad]
      field_simp
      ring
    rw [hev, key, hb, mul_zero]
  have := congrArg (MvPolynomial.eval ![x, x₁, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄]) hp
  rw [hev, map_zero] at this
  simpa using this

/-! ## The quadratic case: coefficient extraction by mixed differences -/

private theorem mixed₃ {φ : K → K → K → K} (h : ∀ u v w, φ u v w = 0) :
    φ 1 1 1 - φ 1 1 0 - φ 1 0 1 - φ 0 1 1 + φ 1 0 0 + φ 0 1 0 + φ 0 0 1 - φ 0 0 0 = 0 := by
  simp [h]

private theorem mixed₂ {φ : K → K → K} (h : ∀ u v, φ u v = 0) :
    φ 1 1 - φ 1 0 - φ 0 1 + φ 0 0 = 0 := by
  simp [h]

private theorem mixed₁ {φ : K → K} (h : ∀ u, φ u = 0) : φ 1 - φ 0 = 0 := by
  simp [h]

/-- **Rigidity of the quadratic shape**, stage 1 (squarefree cubic coefficients). -/
private theorem bsShape_rigid₁ [Infinite K] (ha : a ≠ 0) (hb₆ : b₆ ≠ 0) (hb₄ : b₄ ≠ 0)
    (h : GenericAgree (evalP (bsShape a b₆ b₄ g))) :
    b₆ = b₄ ∧ g 14 = -b₄ ∧ g 13 = 0 := by
  have F₁ := bsF₁_eq_zero ha h
  have F₂ := bsF₂_eq_zero ha h
  simp only [bsF₁, bsF₂, bsQuad] at F₁ F₂
  have s14 : b₆ * g 13 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₁ 0 0 u v w 0 0
    beta_reduce at this
    linear_combination (-1 : K) * this
  have s15a : b₄ * (b₆ + g 14) = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₁ 0 0 0 u v w 0
    beta_reduce at this
    linear_combination (-1 : K) * this
  have s15b : g 14 * (b₄ + g 14) = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₁ 0 u 0 0 0 v w
    beta_reduce at this
    linear_combination (-1 : K) * this
  have g14 : g 14 = -b₆ := by
    have := (mul_eq_zero.mp s15a).resolve_left hb₄
    linear_combination this
  have hb : b₆ = b₄ := by
    have := (mul_eq_zero.mp s15b).resolve_left (by rw [g14]; exact neg_ne_zero.mpr hb₆)
    linear_combination -this + g14
  exact ⟨hb, by rw [g14, hb], (mul_eq_zero.mp s14).resolve_left hb₆⟩

/-- **Rigidity of the quadratic shape**, stage 1 continued. -/
private theorem bsShape_rigid₂ [Infinite K] (ha : a ≠ 0) (hb₆ : b₆ ≠ 0)
    (h : GenericAgree (evalP (bsShape a b₆ b₆ g))) (g13 : g 13 = 0) (g14 : g 14 = -b₆) :
    g 12 = 0 ∧ g 15 = 0 ∧ g 7 = 0 ∧ g 8 = 0 ∧ g 10 = 0 ∧ g 11 = 0 ∧ g 9 = 0 ∧ g 6 = 0 := by
  have F₁ := bsF₁_eq_zero ha h
  have F₂ := bsF₂_eq_zero ha h
  simp only [bsF₁, bsF₂, bsQuad, g13, g14, mul_zero, zero_mul, add_zero] at F₁ F₂
  have g12 : g 12 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₂ 0 u 0 0 v 0 0 0 w 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 12 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g15 : g 15 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₁ 0 0 u 0 0 v w
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 15 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g7 : g 7 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₁ u 0 v 0 w 0 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 7 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g8 : g 8 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₁ u 0 v 0 0 0 w
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 8 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g10 : g 10 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₁ u 0 0 0 v w 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show a * g 10 = 0 by linear_combination this)).resolve_left ha
  have g11 : g 11 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₂ 0 u v 0 0 0 0 0 w 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 11 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g9 : g 9 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₂ u 0 0 0 0 v 0 0 w 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 9 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g6 : g 6 = 0 := by
    have := mixed₃ (φ := fun u v w ↦ _) fun u v w ↦ F₂ u v 0 0 0 0 0 0 w 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 6 = 0 by
      linear_combination (-1 : K) * this - g 6 * g15)).resolve_left hb₆
  exact ⟨g12, g15, g7, g8, g10, g11, g9, g6⟩

/-- **Rigidity of the quadratic shape**, stage 2 (the remaining multi-affine quadratic). -/
private theorem bsShape_rigid₃ [Infinite K] (ha : a ≠ 0) (hb₆ : b₆ ≠ 0)
    (h : GenericAgree (evalP (bsShape a b₆ b₆ g))) (g13 : g 13 = 0) (g14 : g 14 = -b₆)
    (g12 : g 12 = 0) (g15 : g 15 = 0) (g7 : g 7 = 0) (g8 : g 8 = 0) (g10 : g 10 = 0)
    (g11 : g 11 = 0) (g9 : g 9 = 0) (g6 : g 6 = 0) :
    g 3 = 0 ∧ g 4 = 0 ∧ g 5 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 0 = 0 := by
  have F₁ := bsF₁_eq_zero ha h
  simp only [bsF₁, bsQuad, g13, g14, g12, g15, g7, g8, g10, g11, g9, g6, mul_zero, zero_mul,
    add_zero] at F₁
  have g3 : g 3 = 0 := by
    have := mixed₂ (φ := fun u v ↦ _) fun u v ↦ F₁ 0 0 u 0 v 0 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 3 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g4 : g 4 = 0 := by
    have := mixed₂ (φ := fun u v ↦ _) fun u v ↦ F₁ 0 0 u 0 0 0 v
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 4 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g5 : g 5 = 0 := by
    have := mixed₂ (φ := fun u v ↦ _) fun u v ↦ F₁ 0 0 0 0 u 0 v
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 5 = 0 by linear_combination (-1 : K) * this)).resolve_left
      hb₆
  have g1 : g 1 = 0 := by
    have := mixed₂ (φ := fun u v ↦ _) fun u v ↦ F₁ u 0 0 0 0 v 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 1 = 0 by
      linear_combination this - a * g3)).resolve_left hb₆
  have g2 : g 2 = 0 := by
    have := mixed₂ (φ := fun u v ↦ _) fun u v ↦ F₁ u 0 0 0 v 0 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show a * g 2 = 0 by
      linear_combination this + b₆ * g1)).resolve_left ha
  have g0 : g 0 = 0 := by
    have := mixed₁ (φ := fun u ↦ _) fun u ↦ F₁ 0 0 0 0 0 u 0
    beta_reduce at this
    exact (mul_eq_zero.mp (show b₆ * g 0 = 0 by linear_combination this)).resolve_left hb₆
  exact ⟨g3, g4, g5, g1, g2, g0⟩

/-- **Rigidity of the quadratic shape** (coefficient form): `b₆ = b₄`, `g₁₅ = -b₄` (Lean index
`14`) and every other coefficient vanishes. -/
private theorem bsShape_rigid [Infinite K] (ha : a ≠ 0) (hb₆ : b₆ ≠ 0) (hb₄ : b₄ ≠ 0)
    (h : GenericAgree (evalP (bsShape a b₆ b₄ g))) :
    b₆ = b₄ ∧ g 14 = -b₄ ∧ ∀ k, k ≠ 14 → g k = 0 := by
  obtain ⟨hb, g14, g13⟩ := bsShape_rigid₁ ha hb₆ hb₄ h
  subst hb
  obtain ⟨g12, g15, g7, g8, g10, g11, g9, g6⟩ := bsShape_rigid₂ ha hb₆ h g13 g14
  obtain ⟨g3, g4, g5, g1, g2, g0⟩ :=
    bsShape_rigid₃ ha hb₆ h g13 g14 g12 g15 g7 g8 g10 g11 g9 g6
  refine ⟨rfl, g14, fun k hk ↦ ?_⟩
  fin_cases k <;> first | assumption | exact absurd rfl hk

/-- **Rigidity of the quadratic pair form**: in the quadratic base-slope shape
`R = C a X₀ X₇ + C b₆ X₁ X₆ + C b₄ X₃ X₄ + R'` (`R'` multi-affine of total degree `≤ 2` in
`X₀, X₁, X₂, X₃, X₅`, `a, b₆, b₄ ≠ 0`, infinite field), generic agreement forces `b₆ = b₄` and
`R' = -C b₄ X₂ X₅`. Not a classification of `U₀`. -/
theorem baseSlope_pairForm_rigid [Infinite K] {R R' : MvPolynomial (Fin 8) K} (ha : a ≠ 0)
    (hb₆ : b₆ ≠ 0) (hb₄ : b₄ ≠ 0) (hR' : PolyMA R') (hd : R'.totalDegree ≤ 2)
    (hv : R'.vars ⊆ {0, 1, 2, 3, 5})
    (hR : R = C a * X 0 * X 7 + C b₆ * X 1 * X 6 + C b₄ * X 3 * X 4 + R')
    (h : GenericAgree (evalP R)) : b₆ = b₄ ∧ R' = -C b₄ * X 2 * X 5 := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀, g₁₁, g₁₂, g₁₃, g₁₄, g₁₅, g₁₆, hE⟩ :=
    quad_expand hR' hd hv
  set G : Fin 16 → K := ![g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀, g₁₁, g₁₂, g₁₃, g₁₄, g₁₅, g₁₆]
    with hG
  have hR'G : R' = bsQuad (fun i ↦ C (G i)) (X 0) (X 1) (X 2) (X 3) (X 5) := by
    rw [hE]; simp [bsQuad, G]
  have hRs : R = bsShape a b₆ b₄ G := by rw [hR, hR'G]; rfl
  rw [hRs] at h
  obtain ⟨hb, h14, h0⟩ := bsShape_rigid ha hb₆ hb₄ h
  refine ⟨hb, ?_⟩
  rw [hR'G]
  simp only [bsQuad, h14, h0 0 (by decide), h0 1 (by decide), h0 2 (by decide),
    h0 3 (by decide), h0 4 (by decide), h0 5 (by decide), h0 6 (by decide), h0 7 (by decide),
    h0 8 (by decide), h0 9 (by decide), h0 10 (by decide), h0 11 (by decide),
    h0 12 (by decide), h0 13 (by decide), h0 15 (by decide), C_0, map_neg]
  ring

/-- **Quadratic base-slope iff**: over an infinite field, an irreducible multi-affine `R` of total
degree `≤ 2` with `slopePoly R = C a X₀` (`a ≠ 0`) generically agrees iff
`R = C a X₀ X₇ + C b X₁ X₆ - C b X₂ X₅ + C b X₃ X₄` for some `b ≠ 0`, i.e.
`evalP R = miwa a b (-b) b` (`evalP_eq_miwa_of_baseSlope`). This is the slope-support branch `{0}`
of `U₀` in degree `≤ 2` only; it does not classify `U₀`, N2 or O2 and is not a BHCC result. -/
theorem genericAgree_iff_miwa_of_baseSlope_quadratic [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hdeg : R.totalDegree ≤ 2) (ha : a ≠ 0)
    (hs : slopePoly R = C a * X 0) :
    GenericAgree (evalP R) ↔ ∃ b : K, b ≠ 0 ∧
      R = C a * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4 := by
  constructor
  · intro h
    obtain ⟨b₆, b₄, R', hR', hd, hv, hReq, hb₆, hb₄⟩ :=
      baseSlope_quadratic_shape hirr hR ha hs h hdeg
    obtain ⟨hb, hR'eq⟩ := baseSlope_pairForm_rigid ha hb₆ hb₄ hR' hd hv hReq h
    refine ⟨b₄, hb₄, ?_⟩
    rw [hReq, hR'eq, hb]
    ring
  · rintro ⟨b, -, hRe⟩
    have : evalP R = miwa a b (-b) b := by
      funext f
      rw [hRe]
      simp [evalP, miwa]
      ring
    rw [this, miwa_genericAgree_iff_full]
    exact ⟨ha, rfl, rfl⟩

/-- The Miwa form of the quadratic base-slope family. -/
theorem evalP_eq_miwa_of_baseSlope {R : MvPolynomial (Fin 8) K} {b : K}
    (hRe : R = C a * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4) :
    evalP R = miwa a b (-b) b := by
  funext f
  rw [hRe]
  simp [evalP, miwa]
  ring

end

end IntegrableSystems.CubeType
