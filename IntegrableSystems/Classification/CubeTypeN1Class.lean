module

public import IntegrableSystems.Classification.CubeTypeTauBKP
public import IntegrableSystems.Classification.CubeTypeN2Linear
public import IntegrableSystems.Classification.CubeTypeN2Cover
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport

/-!
# The reflection-character class N1 and its quadratic members

Vertices of the 3-cube in weight order `0 = ∅, 1, 2, 3, 12, 13, 23, 123`. The three coordinate
reflections `v ↦ v ⊕ eᵢ` are `n1Reflect i`; the class `N1Class` consists of the polynomials
`P ∈ K[X₀, …, X₇]` with `rename (n1Reflect i) P = n1Char i • P`, `n1Char = (-1, 1, -1)`.

* `n1Class_n1Lin`, `n1Class_n1Tau`, `n1Class_n1E2`, `n1Class_n1D13`: four quadratic members
  (linear member, `τ`-dBKP, direction-2 edges, `{1,3}`-face diagonals), any field.
* `mem_vars_of_n1Class`: a class member involving one variable involves all eight.
* `n1Lin_genericAgree`, `n1Tau_genericAgree`: generic agreement over any field.
* `n1E2_not_genericAgree`, `n1D13_not_genericAgree`: no generic agreement (`CharZero K`), by one
  explicit eight-slope regular packet with two different tops.
* `n1Tau_translate`, `n1TauLin_genericAgree`: `a τ + e · n1Lin` (`a ≠ 0`) is an affine gauge of
  `τ`-dBKP and has generic agreement over an infinite field.

Scope: members and exclusions only. Nothing here classifies the class N1, the stratum `U₀`,
N2 or O2, and nothing here is a solution of BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the class N1 -/

section N1Class

/-- The three coordinate reflection tables of the 3-cube in weight order. Project-local. -/
def n1Table : Fin 3 → Fin 8 → Fin 8 :=
  ![![1, 0, 4, 5, 2, 3, 7, 6], ![2, 4, 0, 6, 1, 7, 3, 5], ![3, 5, 6, 0, 7, 1, 2, 4]]

/-- Each reflection table is an involution. Project-local. -/
theorem n1Table_involutive (i : Fin 3) (v : Fin 8) : n1Table i (n1Table i v) = v := by
  fin_cases i <;> fin_cases v <;> rfl

/-- **The coordinate reflections** `v ↦ v ⊕ e_{i+1}` of the 3-cube, as permutations of the
eight vertices (each its own inverse). Project-local. -/
def n1Reflect (i : Fin 3) : Equiv.Perm (Fin 8) where
  toFun := n1Table i
  invFun := n1Table i
  left_inv := n1Table_involutive i
  right_inv := n1Table_involutive i

/-- The character `(-1, 1, -1)` of the reflection group defining N1. Project-local. -/
def n1Char : Fin 3 → K := ![-1, 1, -1]

/-- **The class N1**: `rename (n1Reflect i) P = n1Char i * P` for the three reflections.
Project-local (the owner's `flip_ansatz` slice of the full-support stratum). -/
def N1Class (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ i, rename (n1Reflect i) P = C (n1Char i) * P

/-- The linear member `X₀ - X₁ + X₂ - X₃ - X₄ + X₅ - X₆ + X₇`. Project-local. -/
def n1Lin : MvPolynomial (Fin 8) K := X 0 - X 1 + X 2 - X 3 - X 4 + X 5 - X 6 + X 7

/-- The antipodal member (`τ`-dBKP) `X₀X₇ - X₁X₆ + X₂X₅ - X₃X₄`. Project-local. -/
def n1Tau : MvPolynomial (Fin 8) K := X 0 * X 7 - X 1 * X 6 + X 2 * X 5 - X 3 * X 4

/-- The direction-2 edge member `X₀X₂ - X₁X₄ - X₃X₆ + X₅X₇`. Project-local. -/
def n1E2 : MvPolynomial (Fin 8) K := X 0 * X 2 - X 1 * X 4 - X 3 * X 6 + X 5 * X 7

/-- The `{1,3}`-face diagonal member `X₀X₅ - X₁X₃ + X₂X₇ - X₄X₆`. Project-local. -/
def n1D13 : MvPolynomial (Fin 8) K := X 0 * X 5 - X 1 * X 3 + X 2 * X 7 - X 4 * X 6

private theorem rename_n1Reflect_X (i : Fin 3) (v : Fin 8) :
    rename (n1Reflect i) (X v : MvPolynomial (Fin 8) K) = X (n1Table i v) :=
  rename_X _ _

/-- The linear member lies in N1. -/
theorem n1Class_n1Lin : N1Class (n1Lin : MvPolynomial (Fin 8) K) := by
  intro i
  simp only [n1Lin, map_sub, map_add, rename_n1Reflect_X]
  fin_cases i <;> simp [n1Table, n1Char] <;> ring

/-- `τ`-dBKP lies in N1. -/
theorem n1Class_n1Tau : N1Class (n1Tau : MvPolynomial (Fin 8) K) := by
  intro i
  simp only [n1Tau, map_sub, map_add, map_mul, rename_n1Reflect_X]
  fin_cases i <;> simp [n1Table, n1Char] <;> ring

/-- The direction-2 edge member lies in N1. -/
theorem n1Class_n1E2 : N1Class (n1E2 : MvPolynomial (Fin 8) K) := by
  intro i
  simp only [n1E2, map_sub, map_add, map_mul, rename_n1Reflect_X]
  fin_cases i <;> simp [n1Table, n1Char] <;> ring

/-- The `{1,3}`-face diagonal member lies in N1. -/
theorem n1Class_n1D13 : N1Class (n1D13 : MvPolynomial (Fin 8) K) := by
  intro i
  simp only [n1D13, map_sub, map_add, map_mul, rename_n1Reflect_X]
  fin_cases i <;> simp [n1Table, n1Char] <;> ring

/-- The variables of a class member are stable under each reflection. Project-local. -/
theorem n1Table_mem_vars {P : MvPolynomial (Fin 8) K} (h : N1Class P) (i : Fin 3) {v : Fin 8}
    (hv : v ∈ P.vars) : n1Table i v ∈ P.vars := by
  have hc : n1Char i ≠ (0 : K) := by fin_cases i <;> simp [n1Char]
  have hid : (⇑(n1Reflect i) ∘ ⇑(n1Reflect i)) = id :=
    funext fun w ↦ n1Table_involutive i w
  have hP : rename (n1Reflect i) (C (n1Char i) * P) = P := by
    rw [← h i, rename_rename, hid, rename_id_apply]
  have hsub := vars_rename (n1Reflect i) (C (n1Char i) * P)
  rw [hP, vars_C_mul _ hc] at hsub
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp (hsub hv)
  have hw' : n1Table i v = w := by
    rw [← hwv]
    exact n1Table_involutive i w
  rw [hw']
  exact hw

/-- **A class member involving one variable involves every variable**: `v ∈ vars P` gives
`w ∈ vars P` for every vertex `w` (the reflections act transitively). Project-local. -/
theorem mem_vars_of_n1Class {P : MvPolynomial (Fin 8) K} (h : N1Class P) {v w : Fin 8}
    (hv : v ∈ P.vars) : w ∈ P.vars := by
  have st : ∀ (i : Fin 3) {u : Fin 8}, u ∈ P.vars → n1Table i u ∈ P.vars :=
    fun i _ hu ↦ n1Table_mem_vars h i hu
  have h0 : (0 : Fin 8) ∈ P.vars := by
    fin_cases v
    · exact hv
    · exact st 0 hv
    · exact st 1 hv
    · exact st 2 hv
    · exact st 1 (st 0 hv)
    · exact st 2 (st 0 hv)
    · exact st 2 (st 1 hv)
    · exact st 2 (st 1 (st 0 hv))
  fin_cases w
  · exact h0
  · exact st 0 h0
  · exact st 1 h0
  · exact st 2 h0
  · exact st 1 (st 0 h0)
  · exact st 2 (st 0 h0)
  · exact st 2 (st 1 h0)
  · exact st 2 (st 1 (st 0 h0))

end N1Class

/-! ## Sufficiency: the linear member and `τ`-dBKP -/

section Sufficiency

/-- The linear member evaluates to `linear (1, -1, 1, -1, -1, 1, -1, 1)`. -/
theorem evalP_n1Lin :
    evalP (n1Lin : MvPolynomial (Fin 8) K) = linear ![1, -1, 1, -1, -1, 1, -1, 1] := by
  funext f
  simp [evalP, n1Lin, linear]
  ring

/-- `τ`-dBKP evaluates to the BKP Miwa form `miwa 1 (-1) 1 (-1)`. -/
theorem evalP_n1Tau : evalP (n1Tau : MvPolynomial (Fin 8) K) = miwa 1 (-1) 1 (-1) := by
  funext f
  simp [evalP, n1Tau, miwa]
  ring

/-- **Generic agreement of the linear member** (rank-one coefficients), any field. -/
theorem n1Lin_genericAgree : GenericAgree (evalP (n1Lin : MvPolynomial (Fin 8) K)) := by
  rw [evalP_n1Lin]
  exact genericAgree_linear_of_rankOne (by simp) (by simp [RankOne])

/-- **Generic agreement of `τ`-dBKP** as a class member, any field. -/
theorem n1Tau_genericAgree : GenericAgree (evalP (n1Tau : MvPolynomial (Fin 8) K)) := by
  rw [evalP_n1Tau]
  exact tauBKP_genericAgree

end Sufficiency

/-! ## Exclusion of the edge and diagonal members -/

section Exclusion

/-- The direction-2 edge member as a function. -/
theorem evalP_n1E2 : evalP (n1E2 : MvPolynomial (Fin 8) K) =
    fun f ↦ f 0 * f 2 - f 1 * f 4 - f 3 * f 6 + f 5 * f 7 := by
  funext f
  simp [evalP, n1E2]

/-- The `{1,3}`-face diagonal member as a function. -/
theorem evalP_n1D13 : evalP (n1D13 : MvPolynomial (Fin 8) K) =
    fun f ↦ f 0 * f 5 - f 1 * f 3 + f 2 * f 7 - f 4 * f 6 := by
  funext f
  simp [evalP, n1D13]

theorem multiAffine_evalP_n1E2 : MultiAffine (evalP (n1E2 : MvPolynomial (Fin 8) K)) := by
  rw [evalP_n1E2]
  intro f i y
  fin_cases i <;> simp [update] <;> ring

theorem multiAffine_evalP_n1D13 : MultiAffine (evalP (n1D13 : MvPolynomial (Fin 8) K)) := by
  rw [evalP_n1D13]
  intro f i y
  fin_cases i <;> simp [update] <;> ring

private theorem slope_n1E2 (f : Fin 8 → K) :
    slope (evalP (n1E2 : MvPolynomial (Fin 8) K)) f = f 5 := by
  simp [slope, evalP_n1E2, update]

private theorem solve_n1E2 (f : Fin 8 → K) :
    solve (evalP (n1E2 : MvPolynomial (Fin 8) K)) f =
      -(f 0 * f 2 - f 1 * f 4 - f 3 * f 6) / f 5 := by
  rw [solve, slope_n1E2]
  simp [evalP_n1E2, update]

private theorem slope_n1D13 (f : Fin 8 → K) :
    slope (evalP (n1D13 : MvPolynomial (Fin 8) K)) f = f 2 := by
  simp [slope, evalP_n1D13, update]

private theorem solve_n1D13 (f : Fin 8 → K) :
    solve (evalP (n1D13 : MvPolynomial (Fin 8) K)) f =
      -(f 0 * f 5 - f 1 * f 3 - f 4 * f 6) / f 2 := by
  rw [solve, slope_n1D13]
  simp [evalP_n1D13, update]

/-- The probe packet `⟨1,2,5,1,1,1,1,1,1,1,2⟩` for the edge member. -/
def n1E2Packet : Initial K := ⟨1, 2, 5, 1, 1, 1, 1, 1, 1, 1, 2⟩

/-- The probe packet `⟨1,1,1,1,1,1,1,2,2,1,1⟩` for the diagonal member. -/
def n1D13Packet : Initial K := ⟨1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1⟩

/-- **No generic agreement for the direction-2 edge member** in characteristic zero. -/
theorem n1E2_not_genericAgree [CharZero K] :
    ¬ GenericAgree (evalP (n1E2 : MvPolynomial (Fin 8) K)) := by
  intro h
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hr : (n1E2Packet : Initial K).EightSlopeRegular (evalP n1E2) := by
    simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_n1E2, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_n1E2, face, n1E2Packet]
    norm_num
  have hA := (agree_of_genericAgree multiAffine_evalP_n1E2 h _ hr).2.1
  simp only [Initial.top₁, Initial.top₃, Initial.faceUpper₁, Initial.faceUpper₃,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_n1E2, face,
    n1E2Packet] at hA
  norm_num at hA

/-- **No generic agreement for the `{1,3}`-face diagonal member** in characteristic zero. -/
theorem n1D13_not_genericAgree [CharZero K] :
    ¬ GenericAgree (evalP (n1D13 : MvPolynomial (Fin 8) K)) := by
  intro h
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hr : (n1D13Packet : Initial K).EightSlopeRegular (evalP n1D13) := by
    simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_n1D13, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_n1D13, face, n1D13Packet]
    norm_num
  have hA := (agree_of_genericAgree multiAffine_evalP_n1D13 h _ hr).1
  simp only [Initial.top₁, Initial.top₂, Initial.faceUpper₁, Initial.faceUpper₂,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_n1D13, face,
    n1D13Packet] at hA
  norm_num at hA

end Exclusion

/-! ## Translates of `τ`-dBKP -/

section Translate

/-- **Translation of `τ`-dBKP**: `τ(X + t) = τ + t · n1Lin`. -/
theorem n1Tau_translate (t : K) :
    aeval (fun v ↦ X v + C t) (n1Tau : MvPolynomial (Fin 8) K) = n1Tau + C t * n1Lin := by
  simp only [n1Tau, n1Lin, map_sub, map_add, map_mul, aeval_X]
  ring

/-- Homogenization of a product of one-slot affine factors (local copy of the
`CubeTypeN2MiddleConverse` identity). -/
private theorem n1_homog_prod_affine (u v n e : Fin 8 → K) :
    homog (A := K) (fun f ↦ ∏ i, (u i * f i + v i)) n e = ∏ i, (u i * n i + v i * e i) := by
  have hb : ∀ S : Finset (Fin 8), (∏ i, (u i * boolVec S i + v i)) =
      (∏ i ∈ S, (u i + v i)) * ∏ i ∈ Sᶜ, v i := by
    intro S
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [boolVec, hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [boolVec, Finset.mem_compl.mp hi]
  have hr : ∏ i, (u i * n i + v i * e i) = ∏ i, ((u i + v i) * n i + v i * (e i - n i)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hr, Finset.prod_add, Finset.powerset_univ, homog]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hb, Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← Finset.compl_eq_univ_sdiff]
  ring

/-- The translated product `∏ (u_i f_i + t u_i + 1 - u_i)`. -/
private def pairFn (u : Fin 8 → K) (t : K) (f : Fin 8 → K) : K :=
  ∏ i, (u i * f i + (t * u i + (1 - u i)))

private theorem homog_pairFn (u : Fin 8 → K) (t : K) (n E : Fin 8 → K) :
    homog (A := K) (pairFn u t) n E =
      homog (A := K) (pairFn u 0) (fun i ↦ 1 * n i + t * E i) (fun i ↦ 0 * n i + 1 * E i) := by
  unfold pairFn
  rw [n1_homog_prod_affine, n1_homog_prod_affine]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- `a · τ(f + t)` as a combination of four translated pair products. -/
private def tauFn (a t : K) (f : Fin 8 → K) : K :=
  a * pairFn ![1, 0, 0, 0, 0, 0, 0, 1] t f + ((-a) * pairFn ![0, 1, 0, 0, 0, 0, 1, 0] t f +
    (a * pairFn ![0, 0, 1, 0, 0, 1, 0, 0] t f + (-a) * pairFn ![0, 0, 0, 1, 1, 0, 0, 0] t f))

private theorem tauFn_eq (a t : K) : tauFn a t = fun f ↦ a * ((f 0 + t) * (f 7 + t) -
    (f 1 + t) * (f 6 + t) + (f 2 + t) * (f 5 + t) - (f 3 + t) * (f 4 + t)) := by
  funext f
  simp [tauFn, pairFn, Fin.prod_univ_eight]
  ring

private theorem multiAffine_tauFn (a t : K) : MultiAffine (tauFn a t) := by
  rw [tauFn_eq]
  intro f i y
  fin_cases i <;> simp [update] <;> ring

private theorem homog_tauFn (a t : K) (n E : Fin 8 → K) :
    homog (A := K) (tauFn a t) n E =
      homog (A := K) (tauFn a 0) (fun i ↦ 1 * n i + t * E i) (fun i ↦ 0 * n i + 1 * E i) := by
  have key : ∀ (s : K) (n E : Fin 8 → K), homog (A := K) (tauFn a s) n E =
      a * homog (A := K) (pairFn ![1, 0, 0, 0, 0, 0, 0, 1] s) n E +
        ((-a) * homog (A := K) (pairFn ![0, 1, 0, 0, 0, 0, 1, 0] s) n E +
          (a * homog (A := K) (pairFn ![0, 0, 1, 0, 0, 1, 0, 0] s) n E +
            (-a) * homog (A := K) (pairFn ![0, 0, 0, 1, 1, 0, 0, 0] s) n E)) := by
    intro s n E
    simp only [tauFn, homog, Algebra.algebraMap_self, RingHom.id_apply, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [key, key, homog_pairFn _ t, homog_pairFn _ t, homog_pairFn _ t, homog_pairFn _ t]

/-- **Generic agreement of the translated `τ`-dBKP members**: over an infinite field, for
`a ≠ 0` and any `e`, `a τ + e · n1Lin` has generic agreement (affine gauge `y ↦ y + e / a` of
`a τ`). Not a classification of the quadratic slice of N1. -/
theorem n1TauLin_genericAgree [Infinite K] {a : K} (ha : a ≠ 0) (e : K) :
    GenericAgree (evalP (C a * n1Tau + C e * n1Lin : MvPolynomial (Fin 8) K)) := by
  have hQ : tauFn a 0 = miwa a (-a) a (-a) := by
    rw [tauFn_eq]
    funext f
    simp only [miwa, add_zero]
    ring
  have hQ' : evalP (C a * n1Tau + C e * n1Lin : MvPolynomial (Fin 8) K) = tauFn a (e / a) := by
    rw [tauFn_eq]
    funext f
    simp [evalP, n1Tau, n1Lin]
    field_simp
    ring
  rw [hQ']
  refine genericAgree_gauge_affine (a := 1) (b := e / a) (d := 1) (multiAffine_tauFn a 0)
    (multiAffine_tauFn a (e / a)) one_ne_zero one_ne_zero (fun n E ↦ homog_tauFn a _ n E) ?_
  rw [hQ]
  simpa using miwa_genericAgree_of_bkp a (-a) ha

end Translate

end

end IntegrableSystems.CubeType
