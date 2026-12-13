module

public import IntegrableSystems.Classification.CubeTypeU0R2
public import IntegrableSystems.Classification.CubeTypeN2SquareCover
public import IntegrableSystems.Classification.CubeTypeN2MiddleConverse
public import IntegrableSystems.Classification.CubeTypeN2CACMonomial
public import IntegrableSystems.Classification.CubeTypeU0EdgeQuad
public import IntegrableSystems.Classification.CubeTypeU0Top
public import IntegrableSystems.Classification.CubeTypeTauBKP
public import IntegrableSystems.Classification.CubeTypeSymmetry
public import IntegrableSystems.BHCC.MultiaffineFactor

/-!
# The homogeneous quadratic rung: irreducible GA forms of degree two

Blueprint chapter `Classification_CubeTypeN2HomQuad`.

* `homFace`, `HomQuadNF`: the nine face pairings `X_u X₇ + λ X_v X_w` and the normal form
  (a nonzero multiple of a homogeneous Miwa form, a homogeneous edge form or a face pairing).
* `genericAgree_homFace_sq`, `genericAgree_homFace_mid`, `genericAgree_of_homQuadNF`:
  sufficiency (infinite `K`; the middle pairings over any field).
* `homPair_split`, `homPow_false`, `homPencil_false`: field algebra for sums of products of two
  independent affine forms; `eq_six_of_isHomogeneous`: homogeneous quadratic multi-affine
  polynomials are sums of squarefree quadratic monomials.
* `homFace_of_sqOneNF`, `homFace_of_sqThreeNF`, `homFace_of_midNF`: on the three squares a
  homogeneous quadratic normal form is a nonzero multiple of a face pairing (any field).
* `homQuad_of_u0QuadNF`, `not_edgeForm_of_isHomogeneous`, `not_vertexForm_of_isHomogeneous`: the
  full-support stratum gives the homogeneous Miwa and edge forms; the edge and vertex strata are
  empty (any field).
* `genericAgree_iff_homQuadNF`: for `P` irreducible, multi-affine, homogeneous of degree `2`, over
  `K` algebraically closed of characteristic `0`, generic agreement iff `HomQuadNF P`.
* `irreducible_homFace`, `irreducible_u0MiwaPoly` (any field), and
  `irreducible_genericAgree_iff_homQuadNF`: the exact list of irreducible GA forms.

Scope: irreducible multi-affine forms, homogeneous of degree `2`; `K` algebraically closed of
characteristic `0` for necessity (inherited from `genericAgree_iff_strata_quadratic`), `K`
infinite for sufficiency. Nothing here is a statement about reducible homogeneous quadratic forms,
a classification modulo the declared relation (O2-E), a higher rung of the N2 product programme,
N2/O2-complete, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — homogeneous quadratic rung -/

section List

/-- **The nine face pairings** `X_u X₇ + λ X_v X_w`, three on each face through `x₁₂₃`
(supports `{1,4,5,7}`, `{2,4,6,7}`, `{3,5,6,7}`). Project-local (chapter
`Classification_CubeTypeN2HomQuad`). -/
def homFace (l : K) : Fin 9 → MvPolynomial (Fin 8) K :=
  ![X 1 * X 7 + C l * X 4 * X 5, X 4 * X 7 + C l * X 1 * X 5, X 5 * X 7 + C l * X 1 * X 4,
    X 2 * X 7 + C l * X 4 * X 6, X 4 * X 7 + C l * X 2 * X 6, X 6 * X 7 + C l * X 2 * X 4,
    X 3 * X 7 + C l * X 5 * X 6, X 5 * X 7 + C l * X 3 * X 6, X 6 * X 7 + C l * X 3 * X 5]

/-- **Homogeneous quadratic normal form**: a nonzero multiple of a homogeneous Miwa form
`u0MiwaPoly a b`, of a homogeneous edge form `u0EdgeQuad a b 0` (`a, b ≠ 0`), or of a face
pairing `homFace l i` (`l ≠ 0`). Syntactic; project-local. -/
def HomQuadNF (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ((∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ P = C κ * u0MiwaPoly a b) ∨
    (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ P = C κ * u0EdgeQuad a b 0) ∨
    ∃ l : K, l ≠ 0 ∧ ∃ i : Fin 9, P = C κ * homFace l i)

private theorem nhq_degreeOf_zero {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

private theorem nhq_X (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem nhq_C (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem nhq_mul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  by_cases hv : v ∈ S
  · rw [nhq_degreeOf_zero fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [nhq_degreeOf_zero fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem nhq_add {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

/-- A pairing `X a X b + λ X c X d` is multi-affine with variables in `{a, b, c, d}`. -/
private theorem nhq_pair (l : K) {a b c d : Fin 8} (hab : a ≠ b) (hcd : c ≠ d) :
    PolyMA (X a * X b + C l * X c * X d : MvPolynomial (Fin 8) K) ∧
      (X a * X b + C l * X c * X d : MvPolynomial (Fin 8) K).vars ⊆ {a, b, c, d} := by
  classical
  have h1 := nhq_mul (nhq_X (K := K) a) (nhq_X b) (Finset.disjoint_singleton.mpr hab)
  have h2 := nhq_mul (nhq_mul (nhq_C l) (nhq_X c) (Finset.disjoint_empty_left _)) (nhq_X d)
    (by simpa using hcd)
  have h := nhq_add h1 h2
  refine ⟨h.1, h.2.trans ?_⟩
  intro v hv
  simp only [Finset.empty_union, Finset.mem_union, Finset.mem_singleton] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- `evalP` of a constant multiple. -/
private theorem nhq_evalP_C_mul (κ : K) (P : MvPolynomial (Fin 8) K) :
    evalP (C κ * P) = fun f ↦ κ * evalP P f := by
  funext f
  simp [evalP]

/-- Generic agreement of a nonzero constant multiple. -/
private theorem nhq_genericAgree_C_mul {κ : K} (hκ : κ ≠ 0) (P : MvPolynomial (Fin 8) K) :
    GenericAgree (evalP (C κ * P)) ↔ GenericAgree (evalP P) := by
  rw [nhq_evalP_C_mul, Symmetry.genericAgree_smul_iff hκ]

end List

/-! ## Sufficiency -/

section Suff

/-- **The face pairings on the outer squares** (`K` infinite, `l ≠ 0`): each of
`homFace l i`, `i ∈ {0, 1, 2, 6, 7, 8}`, has generic agreement. Project-local. -/
theorem genericAgree_homFace_sq [Infinite K] {l : K} (hl : l ≠ 0) {i : Fin 9}
    (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 7 ∨ i = 8) :
    GenericAgree (evalP (homFace l i)) := by
  have hl' : -l ≠ 0 := neg_ne_zero.mpr hl
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hM, hV⟩ := nhq_pair l (a := 1) (b := 7) (c := 4) (d := 5) (by decide) (by decide)
    rw [show homFace l 0 = X 1 * X 7 + C l * X 4 * X 5 from rfl,
      genericAgree_iff_single_sqQuadOne hM (hV.trans (by decide))]
    have e : sqQuadOne (X 1 * X 7 + C l * X 4 * X 5 : MvPolynomial (Fin 8) K) =
        monoQuadA (-l) := by
      simp [sqQuadOne, monoQuadA]
    rw [e]
    exact monoQuadA_consistent _
  · obtain ⟨hM, hV⟩ := nhq_pair l (a := 4) (b := 7) (c := 1) (d := 5) (by decide) (by decide)
    rw [show homFace l 1 = X 4 * X 7 + C l * X 1 * X 5 from rfl,
      genericAgree_iff_single_sqQuadOne hM (hV.trans (by decide))]
    have e : sqQuadOne (X 4 * X 7 + C l * X 1 * X 5 : MvPolynomial (Fin 8) K) =
        monoQuadD (-l) := by
      simp [sqQuadOne, monoQuadD]
    rw [e]
    exact monoQuadD_consistent hl'
  · obtain ⟨hM, hV⟩ := nhq_pair l (a := 5) (b := 7) (c := 1) (d := 4) (by decide) (by decide)
    rw [show homFace l 2 = X 5 * X 7 + C l * X 1 * X 4 from rfl,
      genericAgree_iff_single_sqQuadOne hM (hV.trans (by decide))]
    have e : sqQuadOne (X 5 * X 7 + C l * X 1 * X 4 : MvPolynomial (Fin 8) K) =
        monoQuadC (-l) := by
      simp [sqQuadOne, monoQuadC]
    rw [e]
    exact monoQuadC_consistent hl'
  · obtain ⟨hM, hV⟩ := nhq_pair l (a := 3) (b := 7) (c := 5) (d := 6) (by decide) (by decide)
    rw [show homFace l 6 = X 3 * X 7 + C l * X 5 * X 6 from rfl,
      genericAgree_iff_single_sqQuadThree hM (hV.trans (by decide))]
    have e : sqQuadThree (X 3 * X 7 + C l * X 5 * X 6 : MvPolynomial (Fin 8) K) =
        monoQuadA (-l) := by
      simp [sqQuadThree, monoQuadA]
    rw [e]
    exact monoQuadA_consistent _
  · obtain ⟨hM, hV⟩ := nhq_pair l (a := 5) (b := 7) (c := 3) (d := 6) (by decide) (by decide)
    rw [show homFace l 7 = X 5 * X 7 + C l * X 3 * X 6 from rfl,
      genericAgree_iff_single_sqQuadThree hM (hV.trans (by decide))]
    have e : sqQuadThree (X 5 * X 7 + C l * X 3 * X 6 : MvPolynomial (Fin 8) K) =
        monoQuadD (-l) := by
      simp [sqQuadThree, monoQuadD]
    rw [e]
    exact monoQuadD_consistent hl'
  · obtain ⟨hM, hV⟩ := nhq_pair l (a := 6) (b := 7) (c := 3) (d := 5) (by decide) (by decide)
    rw [show homFace l 8 = X 6 * X 7 + C l * X 3 * X 5 from rfl,
      genericAgree_iff_single_sqQuadThree hM (hV.trans (by decide))]
    have e : sqQuadThree (X 6 * X 7 + C l * X 3 * X 5 : MvPolynomial (Fin 8) K) =
        monoQuadC (-l) := by
      simp [sqQuadThree, monoQuadC]
    rw [e]
    exact monoQuadC_consistent hl'

/-- **The face pairings on the middle square** (`l ≠ 0`, any field): each of `homFace l i`,
`i ∈ {3, 4, 5}`, has generic agreement. Project-local. -/
theorem genericAgree_homFace_mid {l : K} (hl : l ≠ 0) {i : Fin 9} (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    GenericAgree (evalP (homFace l i)) := by
  have h1 : C l * C l⁻¹ = (1 : MvPolynomial (Fin 8) K) := by
    rw [← C_mul, mul_inv_cancel₀ hl, C_1]
  rcases hi with rfl | rfl | rfl
  · exact genericAgree_midF1 hl
  · have e : homFace l 4 = C l * midF3 l⁻¹ := by
      rw [show homFace l 4 = X 4 * X 7 + C l * X 2 * X 6 from rfl, midF3]
      linear_combination (-(X 4 * X 7 : MvPolynomial (Fin 8) K)) * h1
    rw [e, nhq_genericAgree_C_mul hl]
    exact genericAgree_midF3 (inv_ne_zero hl)
  · have e : homFace l 5 = C l * midF2 l⁻¹ := by
      rw [show homFace l 5 = X 6 * X 7 + C l * X 2 * X 4 from rfl, midF2]
      linear_combination (-(X 6 * X 7 : MvPolynomial (Fin 8) K)) * h1
    rw [e, nhq_genericAgree_C_mul hl]
    exact genericAgree_midF2 (inv_ne_zero hl)

/-- `evalP` of the homogeneous Miwa form is Miwa with the BKP sign pattern. -/
private theorem nhq_evalP_u0MiwaPoly (a b : K) : evalP (u0MiwaPoly a b) = miwa a b (-b) b := by
  funext f
  simp only [evalP, u0MiwaPoly, miwa, map_add, map_sub, map_mul, eval_C, eval_X]
  ring

/-- **Sufficiency** (`K` infinite): `HomQuadNF P` implies generic agreement of `evalP P`.
Project-local; not a classification. -/
theorem genericAgree_of_homQuadNF [Infinite K] {P : MvPolynomial (Fin 8) K} (h : HomQuadNF P) :
    GenericAgree (evalP P) := by
  obtain ⟨κ, hκ, ⟨a, b, ha, -, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ | ⟨l, hl, i, rfl⟩⟩ := h
  · rw [nhq_genericAgree_C_mul hκ, nhq_evalP_u0MiwaPoly]
    exact miwa_genericAgree_of_bkp a b ha
  · rw [nhq_genericAgree_C_mul hκ]
    exact u0EdgeQuad_genericAgree a b 0 ha hb
  · rw [nhq_genericAgree_C_mul hκ]
    fin_cases i
    · exact genericAgree_homFace_sq hl (by simp)
    · exact genericAgree_homFace_sq hl (by simp)
    · exact genericAgree_homFace_sq hl (by simp)
    · exact genericAgree_homFace_mid hl (by simp)
    · exact genericAgree_homFace_mid hl (by simp)
    · exact genericAgree_homFace_mid hl (by simp)
    · exact genericAgree_homFace_sq hl (by simp)
    · exact genericAgree_homFace_sq hl (by simp)
    · exact genericAgree_homFace_sq hl (by simp)

end Suff

/-! ## Two affine forms and homogeneity -/

section Torus

/-- **Two pairs**: if the constant, one linear, one cubic and the quartic coefficient of
`A ℓ̂ ℓ̂ n̂ n̂ + B n̂ n̂ ℓ̂ ℓ̂` vanish (`pu - rs ≠ 0`, `A, B ≠ 0`), then `p = u = 0` or `s = r = 0`.
Pure field algebra; project-local. -/
theorem homPair_split {p r s u A B : K} (hdet : p * u - r * s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h0 : (A + B) * p ^ 2 * s ^ 2 = 0) (h1 : p * s * (A * r * s + B * u * p) = 0)
    (h3 : r * u * (A * r * s + B * u * p) = 0) (h4 : (A + B) * r ^ 2 * u ^ 2 = 0) :
    (p = 0 ∧ u = 0) ∨ (s = 0 ∧ r = 0) := by
  have key : p * s = 0 ∧ r * u = 0 := by
    by_cases hAB : A + B = 0
    · have hE : A * r * s + B * u * p ≠ 0 := by
        intro h
        have h' : A * (p * u - r * s) = 0 := by linear_combination (-1 : K) * h + u * p * hAB
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact hA h''
        · exact hdet h''
      exact ⟨(mul_eq_zero.mp h1).resolve_right hE, (mul_eq_zero.mp h3).resolve_right hE⟩
    · have e0 : (A + B) * (p * s) ^ 2 = 0 := by linear_combination h0
      have e4 : (A + B) * (r * u) ^ 2 = 0 := by linear_combination h4
      exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp e0).resolve_left hAB),
        pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp e4).resolve_left hAB)⟩
  obtain ⟨hps, hru⟩ := key
  by_cases hp : p = 0
  · subst hp
    have hrs : r * s ≠ 0 := by intro h; apply hdet; rw [h]; ring
    have hr : r ≠ 0 := left_ne_zero_of_mul hrs
    exact Or.inl ⟨rfl, (mul_eq_zero.mp hru).resolve_left hr⟩
  · have hs : s = 0 := (mul_eq_zero.mp hps).resolve_left hp
    subst hs
    have hpu : p * u ≠ 0 := by intro h; apply hdet; rw [h]; ring
    have hu : u ≠ 0 := right_ne_zero_of_mul hpu
    exact Or.inr ⟨rfl, (mul_eq_zero.mp hru).resolve_right hu⟩

/-- **Two fourth powers**: `A n̂⁴ + B ℓ̂⁴` (`pu - rs ≠ 0`, `A, B ≠ 0`) never has vanishing constant
term and vanishing coefficient of `y₁`. Pure field algebra; project-local. -/
theorem homPow_false {p r s u A B : K} (hdet : p * u - r * s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h0 : A * s ^ 4 + B * p ^ 4 = 0) (h1 : A * s ^ 3 * u + B * p ^ 3 * r = 0) : False := by
  by_cases hs : s = 0
  · subst hs
    have : B * p ^ 4 = 0 := by linear_combination h0
    have hp : p = 0 := pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hB)
    apply hdet
    rw [hp]
    ring
  · have : A * s ^ 3 * (s * r - u * p) = 0 := by linear_combination r * h0 - p * h1
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact hA h'
      · exact hs (pow_eq_zero_iff (by norm_num) |>.mp h')
    · apply hdet
      linear_combination (-1 : K) * h

/-- **One-slot pencil**: `g n̂⁴ + ∑ l_j ℓ̂(y_j) ∏_{k ≠ j} n̂(y_k)` with `l = l_i ≠ 0`,
`S = ∑ l_j` (`pu - rs ≠ 0`) never has vanishing constant term, quartic coefficient, coefficient
of `y_i` and coefficient of the cubic monomial without `y_i`. Pure field algebra; project-local. -/
theorem homPencil_false {p r s u g l S : K} (hdet : p * u - r * s ≠ 0) (hl : l ≠ 0)
    (h0 : s ^ 3 * (g * s + p * S) = 0) (h4 : u ^ 3 * (g * u + r * S) = 0)
    (h1 : g * u * s ^ 3 + l * r * s ^ 3 + (S - l) * u * p * s ^ 2 = 0)
    (h3 : g * s * u ^ 3 + l * p * u ^ 3 + (S - l) * r * s * u ^ 2 = 0) : False := by
  by_cases hs : s = 0
  · subst hs
    have hpu : p * u ≠ 0 := by intro h; apply hdet; rw [h]; ring
    have : l * (p * u) * u ^ 2 = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact hl h'
      · exact hpu h'
    · exact hpu (by rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero])
  by_cases hu : u = 0
  · subst hu
    have hrs : r * s ≠ 0 := by intro h; apply hdet; rw [h]; ring
    have : l * (r * s) * s ^ 2 = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact hl h'
      · exact hrs h'
    · exact hs (pow_eq_zero_iff (by norm_num) |>.mp h)
  have e0 : g * s + p * S = 0 :=
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 hs)
  have e4 : g * u + r * S = 0 :=
    (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 3 hu)
  have hS : S * (p * u - r * s) = 0 := by linear_combination u * e0 - s * e4
  have hS0 : S = 0 := (mul_eq_zero.mp hS).resolve_right hdet
  subst hS0
  have hg : g * s = 0 := by linear_combination e0
  have hg0 : g = 0 := (mul_eq_zero.mp hg).resolve_right hs
  subst hg0
  have : l * u ^ 2 * (p * u - r * s) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp this with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact hl h'
    · exact hu (pow_eq_zero_iff (by norm_num) |>.mp h')
  · exact hdet h

end Torus

/-! ## Homogeneous quadratic face polynomials -/

section Six

private theorem nhq_degree_squarefreeExponent {σ : Type*} [DecidableEq σ] (U : Finset σ) :
    Finsupp.degree (Multiaffine.squarefreeExponent U) = U.card := by
  rw [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [Multiaffine.squarefreeExponent_apply, hi]

/-- **Homogeneous quadratic multi-affine polynomials** with variables in `T` are sums of the
squarefree quadratic monomials over `T`. Project-local. -/
theorem eq_six_of_isHomogeneous {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hh : R.IsHomogeneous 2) {T : Finset (Fin 8)} (hT : R.vars ⊆ T) :
    R = ∑ U ∈ T.powersetCard 2,
      C (R.coeff (Multiaffine.squarefreeExponent U)) * ∏ i ∈ U, X i := by
  conv_lhs => rw [eq_sum_powerset_of_vars_subset hR hT]
  symm
  refine Finset.sum_subset (fun U hU ↦ ?_) fun U _ hU ↦ ?_
  · rw [Finset.mem_powersetCard] at hU
    exact Finset.mem_powerset.mpr hU.1
  · have hc : U.card ≠ 2 := by
      intro hc
      apply hU
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.mem_powerset.mp ‹U ∈ T.powerset›, hc⟩
    have : R.coeff (Multiaffine.squarefreeExponent U) = 0 :=
      hh.coeff_eq_zero (by rw [nhq_degree_squarefreeExponent]; exact hc)
    rw [this, C_0, zero_mul]

/-- Four-variable homogeneous quadratic multi-affine polynomials have six coefficients. -/
private theorem nhq_six4 {M : MvPolynomial (Fin 4) K} (hM : ∀ i, M.degreeOf i ≤ 1)
    (hh : M.IsHomogeneous 2) :
    ∃ c01 c02 c03 c12 c13 c23 : K, M = C c01 * X 0 * X 1 + C c02 * X 0 * X 2 +
      C c03 * X 0 * X 3 + C c12 * X 1 * X 2 + C c13 * X 1 * X 3 + C c23 * X 2 * X 3 := by
  classical
  have e : M = ∑ U ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      C (M.coeff (Multiaffine.squarefreeExponent U)) * ∏ i ∈ U, X i := by
    conv_lhs => rw [← Multiaffine.polynomial_recover M hM]
    rw [Multiaffine.polynomial]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun U _ hU ↦ ?_
    have hc : U.card ≠ 2 := fun hc ↦
      hU (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)
    have : M.coeff (Multiaffine.squarefreeExponent U) = 0 :=
      hh.coeff_eq_zero (by rw [nhq_degree_squarefreeExponent]; exact hc)
    rw [this, C_0, zero_mul]
  rw [show (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} from by decide] at e
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1), Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3), Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)] at e
  exact ⟨M.coeff (Multiaffine.squarefreeExponent {0, 1}),
    M.coeff (Multiaffine.squarefreeExponent {0, 2}), M.coeff (Multiaffine.squarefreeExponent {0, 3}),
    M.coeff (Multiaffine.squarefreeExponent {1, 2}), M.coeff (Multiaffine.squarefreeExponent {1, 3}),
    M.coeff (Multiaffine.squarefreeExponent {2, 3}), e.trans (by ring)⟩

end Six

/-! ## Necessity on the squares -/

section Cores

/-- Pairing core: a six-coefficient quadratic equal to `A ℓ̂ n̂ n̂ ℓ̂ + B n̂ ℓ̂ ℓ̂ n̂` is a nonzero
multiple of `a d + λ b c`. -/
private theorem nhq_pair_core {p r s u A B c01 c02 c03 c12 c13 c23 : K}
    (hdet : p * u - r * s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ a b c d : K, c01 * a * b + c02 * a * c + c03 * a * d + c12 * b * c + c13 * b * d +
      c23 * c * d = A * ((p + r * a) * (s + u * b) * (s + u * c) * (p + r * d)) +
        B * ((s + u * a) * (p + r * b) * (p + r * c) * (s + u * d))) :
    c01 = 0 ∧ c02 = 0 ∧ c13 = 0 ∧ c23 = 0 ∧ c03 ≠ 0 ∧ c12 ≠ 0 := by
  have hs := homPair_split hdet hA hB (by linear_combination (-1 : K) * h 0 0 0 0)
    (by linear_combination h 0 0 0 0 - h 1 0 0 0)
    (by linear_combination -(h 1 1 0 1) + h 1 1 0 0 + h 1 0 0 1 + h 0 1 0 1 - h 1 0 0 0 -
          h 0 1 0 0 - h 0 0 0 1 + h 0 0 0 0)
    (by linear_combination -(h 1 1 1 1) + h 0 1 1 1 + h 1 0 1 1 + h 1 1 0 1 + h 1 1 1 0 -
          h 1 1 0 0 - h 1 0 1 0 - h 1 0 0 1 - h 0 1 1 0 - h 0 1 0 1 - h 0 0 1 1 +
          h 1 0 0 0 + h 0 1 0 0 + h 0 0 1 0 + h 0 0 0 1 - h 0 0 0 0)
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hrs : r * s ≠ 0 := by intro h'; apply hdet; linear_combination -h'
    have hr : r ≠ 0 := left_ne_zero_of_mul hrs
    have hs : s ≠ 0 := right_ne_zero_of_mul hrs
    refine ⟨by linear_combination h 1 1 0 0, by linear_combination h 1 0 1 0,
      by linear_combination h 0 1 0 1, by linear_combination h 0 0 1 1, fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have : A * r ^ 2 * s ^ 2 = 0 := by linear_combination hc - h 1 0 0 1
      simp [hA, hr, hs] at this
    · have : B * r ^ 2 * s ^ 2 = 0 := by linear_combination hc - h 0 1 1 0
      simp [hB, hr, hs] at this
  · have hpu : p * u ≠ 0 := by intro h'; apply hdet; linear_combination h'
    have hp : p ≠ 0 := left_ne_zero_of_mul hpu
    have hu : u ≠ 0 := right_ne_zero_of_mul hpu
    refine ⟨by linear_combination h 1 1 0 0, by linear_combination h 1 0 1 0,
      by linear_combination h 0 1 0 1, by linear_combination h 0 0 1 1, fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have : B * p ^ 2 * u ^ 2 = 0 := by linear_combination hc - h 1 0 0 1
      simp [hB, hp, hu] at this
    · have : A * p ^ 2 * u ^ 2 = 0 := by linear_combination hc - h 0 1 1 0
      simp [hA, hp, hu] at this

/-- Fourth-power core: no six-coefficient quadratic equals `A n̂⁴ + B ℓ̂⁴`. -/
private theorem nhq_pow_core {p r s u A B c01 c02 c03 c12 c13 c23 : K}
    (hdet : p * u - r * s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ a b c d : K, c01 * a * b + c02 * a * c + c03 * a * d + c12 * b * c + c13 * b * d +
      c23 * c * d = A * ((s + u * a) * (s + u * b) * (s + u * c) * (s + u * d)) +
        B * ((p + r * a) * (p + r * b) * (p + r * c) * (p + r * d))) : False :=
  homPow_false hdet hA hB (by linear_combination (-1 : K) * h 0 0 0 0)
    (by linear_combination h 0 0 0 0 - h 1 0 0 0)

/-- Pencil core (the last slot has nonzero weight): no six-coefficient quadratic equals
`g n̂⁴ + ∑ l_j ℓ̂(y_j) ∏_{k ≠ j} n̂(y_k)`. -/
private theorem nhq_pencil_core {p r s u g l0 l1 l2 l3 c01 c02 c03 c12 c13 c23 : K}
    (hdet : p * u - r * s ≠ 0) (hl : l3 ≠ 0)
    (h : ∀ a b c d : K, c01 * a * b + c02 * a * c + c03 * a * d + c12 * b * c + c13 * b * d +
      c23 * c * d = g * ((s + u * a) * (s + u * b) * (s + u * c) * (s + u * d)) +
        l0 * ((p + r * a) * (s + u * b) * (s + u * c) * (s + u * d)) +
        l1 * ((s + u * a) * (p + r * b) * (s + u * c) * (s + u * d)) +
        l2 * ((s + u * a) * (s + u * b) * (p + r * c) * (s + u * d)) +
        l3 * ((s + u * a) * (s + u * b) * (s + u * c) * (p + r * d))) : False :=
  homPencil_false (g := g) (S := l0 + l1 + l2 + l3) hdet hl
    (by linear_combination (-1 : K) * h 0 0 0 0)
    (by linear_combination -(h 1 1 1 1) + h 0 1 1 1 + h 1 0 1 1 + h 1 1 0 1 + h 1 1 1 0 -
          h 1 1 0 0 - h 1 0 1 0 - h 1 0 0 1 - h 0 1 1 0 - h 0 1 0 1 - h 0 0 1 1 +
          h 1 0 0 0 + h 0 1 0 0 + h 0 0 1 0 + h 0 0 0 1 - h 0 0 0 0)
    (by linear_combination h 0 0 0 0 - h 0 0 0 1)
    (by linear_combination -(h 1 1 1 0) + h 1 1 0 0 + h 1 0 1 0 + h 0 1 1 0 - h 1 0 0 0 -
          h 0 1 0 0 - h 0 0 1 0 + h 0 0 0 0)

/-- The homogenized form `∑_S q_S ∏_{i∈S} aᵢ ∏_{i∉S} bᵢ` (copy of a private helper). -/
private def nhq_hf (q : MvPolynomial (Fin 4) K) (a b : Fin 4 → K) : K :=
  ∑ S : Finset (Fin 4),
    q.coeff (Multiaffine.squarefreeExponent S) * (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i

private theorem nhq_eval_mobPull4 (q : MvPolynomial (Fin 4) K) (u v w z : K) (y : Fin 4 → K) :
    eval y (mobPull4 q u v w z) = nhq_hf q (fun i ↦ u * y i + v) (fun i ↦ w * y i + z) := by
  simp [mobPull4, quadPull, nhq_hf, map_sum, map_prod]

private theorem nhq_hf_add (p q : MvPolynomial (Fin 4) K) (a b : Fin 4 → K) :
    nhq_hf (p + q) a b = nhq_hf p a b + nhq_hf q a b := by
  simp only [nhq_hf, MvPolynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private theorem nhq_hf_sub (p q : MvPolynomial (Fin 4) K) (a b : Fin 4 → K) :
    nhq_hf (p - q) a b = nhq_hf p a b - nhq_hf q a b := by
  simp only [nhq_hf, coeff_sub, sub_mul, Finset.sum_sub_distrib]

private theorem nhq_hf_C_mul (k : K) (q : MvPolynomial (Fin 4) K) (a b : Fin 4 → K) :
    nhq_hf (C k * q) a b = k * nhq_hf q a b := by
  simp only [nhq_hf, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

private theorem nhq_hf_prod (U : Finset (Fin 4)) (a b : Fin 4 → K) :
    nhq_hf (∏ i ∈ U, X i) a b = ∏ i, if i ∈ U then a i else b i := by
  classical
  rw [nhq_hf, Multiaffine.prod_X_eq_monomial]
  simp only [coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff]
  rw [Finset.sum_eq_single U (fun S _ hS ↦ by rw [if_neg (Ne.symm hS)]; ring)
    (fun h ↦ absurd (Finset.mem_univ U) h), if_pos rfl, one_mul, Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

/-- **Outer squares, four-variable form**: a homogeneous quadratic common Möbius pullback of a
CAC normal form is a nonzero multiple of one of the three pairings. -/
private theorem nhq_sq4 {u v w z : K} (hdet : u * z - v * w ≠ 0) {N : MvPolynomial (Fin 4) K}
    (hN : CACNormalForm N) (hh : (mobPull4 N u v w z).IsHomogeneous 2) :
    ∃ κ l : K, κ ≠ 0 ∧ l ≠ 0 ∧ (mobPull4 N u v w z = C κ * (X 0 * X 3 + C l * X 1 * X 2) ∨
      mobPull4 N u v w z = C κ * (X 1 * X 3 + C l * X 0 * X 2) ∨
      mobPull4 N u v w z = C κ * (X 2 * X 3 + C l * X 0 * X 1)) := by
  obtain ⟨c01, c02, c03, c12, c13, c23, hsix⟩ := nhq_six4 (mobPull4_degreeOf_le N u v w z) hh
  have hdet' : v * w - u * z ≠ 0 := fun h ↦ hdet (by linear_combination -h)
  have hE : ∀ a b c d : K, c01 * a * b + c02 * a * c + c03 * a * d + c12 * b * c +
      c13 * b * d + c23 * c * d = nhq_hf N (fun i ↦ u * (![a, b, c, d] : Fin 4 → K) i + v)
        (fun i ↦ w * (![a, b, c, d] : Fin 4 → K) i + z) := by
    intro a b c d
    rw [← nhq_eval_mobPull4, hsix]
    simp
  rw [hsix]
  obtain ⟨κ, hκ, ⟨α, β, δ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩ := hN
  · exfalso
    have e : affQuad α β (-(α * β)) δ = ∏ i ∈ ({3} : Finset (Fin 4)), X i -
        C (-(α * β)) * ∏ i ∈ ({0} : Finset (Fin 4)), X i -
        C α * ∏ i ∈ ({1} : Finset (Fin 4)), X i - C β * ∏ i ∈ ({2} : Finset (Fin 4)), X i -
        C δ * ∏ i ∈ (∅ : Finset (Fin 4)), X i := by
      simp [affQuad]
    refine nhq_pencil_core (p := v) (r := u) (s := z) (u := w) (g := -(κ * δ))
      (l0 := κ * (α * β)) (l1 := -(κ * α)) (l2 := -(κ * β)) (l3 := κ) (c01 := c01) (c02 := c02)
      (c03 := c03) (c12 := c12) (c13 := c13) (c23 := c23) hdet' hκ fun a b c d ↦ ?_
    have h := hE a b c d
    simp only [e, nhq_hf_C_mul, nhq_hf_sub, nhq_hf_prod] at h
    simp [Fin.prod_univ_four] at h
    linear_combination h
  · have e : monoQuadA t = ∏ i ∈ ({0, 3} : Finset (Fin 4)), X i -
        C t * ∏ i ∈ ({1, 2} : Finset (Fin 4)), X i := by
      rw [monoQuadA, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
      ring
    obtain ⟨h01, h02, h13, h23, h03, h12⟩ := nhq_pair_core (p := v) (r := u) (s := z) (u := w)
      (A := κ) (B := -(κ * t)) (c01 := c01) (c02 := c02) (c03 := c03) (c12 := c12) (c13 := c13)
      (c23 := c23) hdet' hκ (neg_ne_zero.mpr (mul_ne_zero hκ ht)) fun a b c d ↦ by
        have h := hE a b c d
        simp only [e, nhq_hf_C_mul, nhq_hf_sub, nhq_hf_prod] at h
        simp [Fin.prod_univ_four] at h
        linear_combination h
    refine ⟨c03, c12 / c03, h03, div_ne_zero h12 h03, Or.inl ?_⟩
    have hc : (C c12 : MvPolynomial (Fin 4) K) = C c03 * C (c12 / c03) := by rw [← C_mul, mul_div_cancel₀ _ h03]
    rw [h01, h02, h13, h23, hc, C_0]
    ring
  · exfalso
    have e : monoQuadB t = C t * ∏ i ∈ (Finset.univ : Finset (Fin 4)), X i +
        ∏ i ∈ (∅ : Finset (Fin 4)), X i := by
      rw [monoQuadB, Fin.prod_univ_four, Finset.prod_empty]
      ring
    refine nhq_pow_core (p := v) (r := u) (s := z) (u := w) (A := κ) (B := κ * t) (c01 := c01)
      (c02 := c02) (c03 := c03) (c12 := c12) (c13 := c13) (c23 := c23) hdet' hκ
      (mul_ne_zero hκ ht) fun a b c d ↦ ?_
    have h := hE a b c d
    simp only [e, nhq_hf_C_mul, nhq_hf_add, nhq_hf_prod] at h
    simp [Fin.prod_univ_four] at h
    linear_combination h
  · have e : monoQuadC t = ∏ i ∈ ({2, 3} : Finset (Fin 4)), X i -
        C t * ∏ i ∈ ({0, 1} : Finset (Fin 4)), X i := by
      rw [monoQuadC, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
      ring
    obtain ⟨h02, h12, h03, h13, h23, h01⟩ := nhq_pair_core (p := v) (r := u) (s := z) (u := w)
      (A := κ) (B := -(κ * t)) (c01 := c02) (c02 := c12) (c03 := c23) (c12 := c01) (c13 := c03)
      (c23 := c13) hdet' hκ (neg_ne_zero.mpr (mul_ne_zero hκ ht)) fun x0 x1 x2 x3 ↦ by
        have h := hE x1 x2 x0 x3
        simp only [e, nhq_hf_C_mul, nhq_hf_sub, nhq_hf_prod] at h
        simp [Fin.prod_univ_four] at h
        linear_combination h
    refine ⟨c23, c01 / c23, h23, div_ne_zero h01 h23, Or.inr (Or.inr ?_)⟩
    have hc : (C c01 : MvPolynomial (Fin 4) K) = C c23 * C (c01 / c23) := by rw [← C_mul, mul_div_cancel₀ _ h23]
    rw [h02, h12, h03, h13, hc, C_0]
    ring
  · have e : monoQuadD t = ∏ i ∈ ({1, 3} : Finset (Fin 4)), X i -
        C t * ∏ i ∈ ({0, 2} : Finset (Fin 4)), X i := by
      rw [monoQuadD, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
      ring
    obtain ⟨h01, h12, h03, h23, h13, h02⟩ := nhq_pair_core (p := v) (r := u) (s := z) (u := w)
      (A := κ) (B := -(κ * t)) (c01 := c01) (c02 := c12) (c03 := c13) (c12 := c02) (c13 := c03)
      (c23 := c23) hdet' hκ (neg_ne_zero.mpr (mul_ne_zero hκ ht)) fun x0 x1 x2 x3 ↦ by
        have h := hE x1 x0 x2 x3
        simp only [e, nhq_hf_C_mul, nhq_hf_sub, nhq_hf_prod] at h
        simp [Fin.prod_univ_four] at h
        linear_combination h
    refine ⟨c13, c02 / c13, h13, div_ne_zero h02 h13, Or.inr (Or.inl ?_)⟩
    have hc : (C c02 : MvPolynomial (Fin 4) K) = C c13 * C (c02 / c13) := by rw [← C_mul, mul_div_cancel₀ _ h13]
    rw [h01, h12, h03, h23, hc, C_0]
    ring

end Cores

/-! ## The outer and middle squares -/

section Squares

/-- **Outer square `{1, 4, 5, 7}`**: a multi-affine homogeneous quadratic `R` with `SqOneNF R` is a
nonzero multiple of `homFace l i`, `l ≠ 0`, `i ∈ {0, 1, 2}` (any field). Project-local. -/
theorem homFace_of_sqOneNF {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hh : R.IsHomogeneous 2)
    (h : SqOneNF R) : ∃ κ l : K, κ ≠ 0 ∧ l ≠ 0 ∧
      (R = C κ * homFace l 0 ∨ R = C κ * homFace l 1 ∨ R = C κ * homFace l 2) := by
  obtain ⟨u, v, w, z, hdet, N, hN, rfl⟩ := h
  have hinj : Injective sqOneEmb := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [sqOneEmb]
  obtain ⟨κ, l, hκ, hl, e | e | e⟩ :=
    nhq_sq4 hdet hN ((IsHomogeneous.rename_isHomogeneous_iff hinj).mp hh)
  · exact ⟨κ, l, hκ, hl, Or.inl (by rw [e]; simp [sqOneEmb, homFace])⟩
  · exact ⟨κ, l, hκ, hl, Or.inr (Or.inl (by rw [e]; simp [sqOneEmb, homFace]))⟩
  · exact ⟨κ, l, hκ, hl, Or.inr (Or.inr (by rw [e]; simp [sqOneEmb, homFace]))⟩

/-- **Outer square `{3, 5, 6, 7}`**: a multi-affine homogeneous quadratic `R` with
`SqThreeNF R` is a nonzero multiple of `homFace l i`, `l ≠ 0`, `i ∈ {6, 7, 8}` (any field).
Project-local. -/
theorem homFace_of_sqThreeNF {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hh : R.IsHomogeneous 2) (h : SqThreeNF R) : ∃ κ l : K, κ ≠ 0 ∧ l ≠ 0 ∧
      (R = C κ * homFace l 6 ∨ R = C κ * homFace l 7 ∨ R = C κ * homFace l 8) := by
  obtain ⟨u, v, w, z, hdet, N, hN, rfl⟩ := h
  have hinj : Injective sqThreeEmb := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [sqThreeEmb]
  obtain ⟨κ, l, hκ, hl, e | e | e⟩ :=
    nhq_sq4 hdet hN ((IsHomogeneous.rename_isHomogeneous_iff hinj).mp hh)
  · exact ⟨κ, l, hκ, hl, Or.inl (by rw [e]; simp [sqThreeEmb, homFace])⟩
  · exact ⟨κ, l, hκ, hl, Or.inr (Or.inl (by rw [e]; simp [sqThreeEmb, homFace]))⟩
  · exact ⟨κ, l, hκ, hl, Or.inr (Or.inr (by rw [e]; simp [sqThreeEmb, homFace]))⟩

/-- **Middle square**: a multi-affine homogeneous quadratic `R` with variables in
`{2, 4, 6, 7}` and `MidNF R` is a nonzero multiple of `homFace l i`, `l ≠ 0`, `i ∈ {3, 4, 5}`
(any field). Project-local. -/
theorem homFace_of_midNF {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hh : R.IsHomogeneous 2)
    (hv : R.vars ⊆ principalSupport 2) (h : MidNF R) : ∃ κ l : K, κ ≠ 0 ∧ l ≠ 0 ∧
      (R = C κ * homFace l 3 ∨ R = C κ * homFace l 4 ∨ R = C κ * homFace l 5) := by
  have hinj : Injective (![2, 4, 6, 7] : Fin 4 → Fin 8) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hrange : (R.vars : Set (Fin 8)) ⊆ Set.range (![2, 4, 6, 7] : Fin 4 → Fin 8) := by
    intro x hx
    have hx' := hv hx
    fin_cases x <;> simp [principalSupport] at hx' <;>
      first
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
  obtain ⟨M, rfl⟩ := exists_rename_eq_of_vars_subset_range R _ hinj hrange
  have hM : ∀ i, M.degreeOf i ≤ 1 := fun i ↦ by
    rw [← degreeOf_rename_of_injective hinj i]
    exact hR _
  obtain ⟨c01, c02, c03, c12, c13, c23, hsix⟩ :=
    nhq_six4 hM ((IsHomogeneous.rename_isHomogeneous_iff hinj).mp hh)
  have hQ : ∀ a b c d : K, midQ (rename ![2, 4, 6, 7] M) a b c d = c01 * a * b + c02 * a * c +
      c03 * a * d + c12 * b * c + c13 * b * d + c23 * c * d := by
    intro a b c d
    rw [midQ_eq, eval_rename, hsix]
    simp
  obtain ⟨ℓ, n, hbr, hcases⟩ := h
  have hdet : ℓ 0 * (n 1 - n 0) - (ℓ 1 - ℓ 0) * n 0 ≠ 0 := fun h' ↦
    hbr (by rw [vBr]; linear_combination h')
  rw [hsix]
  rcases hcases with ⟨A, B, hA, hB, hF⟩ | ⟨A, B, hA, hB, hF⟩ | ⟨A, B, hA, hB, hF⟩ |
    ⟨A, B, hA, hB, hF⟩ | ⟨γ, la, lb, lc, ld, -, -, -, hld, -, hF⟩
  · obtain ⟨h01, h02, h13, h23, h03, h12⟩ := nhq_pair_core (p := ℓ 0) (r := ℓ 1 - ℓ 0)
      (s := n 0) (u := n 1 - n 0) (A := A) (B := B) (c01 := c01) (c02 := c02) (c03 := c03)
      (c12 := c12) (c13 := c13) (c23 := c23) hdet hA hB fun a b c d ↦ by
        have h := hF a b c d
        rw [hQ] at h
        simp only [vEv] at h
        linear_combination h
    refine ⟨c03, c12 / c03, h03, div_ne_zero h12 h03, Or.inl ?_⟩
    have hc : (C c12 : MvPolynomial (Fin 4) K) = C c03 * C (c12 / c03) := by rw [← C_mul, mul_div_cancel₀ _ h03]
    rw [h01, h02, h13, h23, hc]
    simp [homFace]
    ring
  · obtain ⟨h02, h03, h12, h13, h01, h23⟩ := nhq_pair_core (p := ℓ 0) (r := ℓ 1 - ℓ 0)
      (s := n 0) (u := n 1 - n 0) (A := A) (B := B) (c01 := c02) (c02 := c03) (c03 := c01)
      (c12 := c23) (c13 := c12) (c23 := c13) hdet hA hB fun x0 x1 x2 x3 ↦ by
        have h := hF x0 x3 x1 x2
        rw [hQ] at h
        simp only [vEv] at h
        linear_combination h
    refine ⟨c23, c01 / c23, h23, div_ne_zero h01 h23, Or.inr (Or.inr ?_)⟩
    have hc : (C c01 : MvPolynomial (Fin 4) K) = C c23 * C (c01 / c23) := by rw [← C_mul, mul_div_cancel₀ _ h23]
    rw [h02, h03, h12, h13, hc]
    simp [homFace]
    ring
  · obtain ⟨h01, h03, h12, h23, h02, h13⟩ := nhq_pair_core (p := ℓ 0) (r := ℓ 1 - ℓ 0)
      (s := n 0) (u := n 1 - n 0) (A := A) (B := B) (c01 := c01) (c02 := c03) (c03 := c02)
      (c12 := c13) (c13 := c12) (c23 := c23) hdet hA hB fun x0 x1 x2 x3 ↦ by
        have h := hF x0 x1 x3 x2
        rw [hQ] at h
        simp only [vEv] at h
        linear_combination h
    refine ⟨c13, c02 / c13, h13, div_ne_zero h02 h13, Or.inr (Or.inl ?_)⟩
    have hc : (C c02 : MvPolynomial (Fin 4) K) = C c13 * C (c02 / c13) := by rw [← C_mul, mul_div_cancel₀ _ h13]
    rw [h01, h03, h12, h23, hc]
    simp [homFace]
    ring
  · exfalso
    refine nhq_pow_core (p := ℓ 0) (r := ℓ 1 - ℓ 0) (s := n 0) (u := n 1 - n 0) (A := A) (B := B)
      (c01 := c01) (c02 := c02) (c03 := c03) (c12 := c12) (c13 := c13) (c23 := c23) hdet hA hB
      fun a b c d ↦ ?_
    have h := hF a b c d
    rw [hQ] at h
    simp only [vEv] at h
    linear_combination h
  · exfalso
    refine nhq_pencil_core (p := ℓ 0) (r := ℓ 1 - ℓ 0) (s := n 0) (u := n 1 - n 0) (g := γ)
      (l0 := la) (l1 := lb) (l2 := lc) (l3 := ld) (c01 := c01) (c02 := c02) (c03 := c03)
      (c12 := c12) (c13 := c13) (c23 := c23) hdet hld fun a b c d ↦ ?_
    have h := hF a b c d
    rw [hQ] at h
    simp only [vEv] at h
    linear_combination h

end Squares

/-! ## The full-support, edge and vertex strata -/

section Strata

/-- Restricting a homogeneous quadratic to the single variable `X k` (all others `0`): if the
restriction is `α X_k + β`, then `α = β = 0`. -/
private theorem nhq_restrict {R : MvPolynomial (Fin 8) K} (hh : R.IsHomogeneous 2) (k : Fin 8)
    {α β : K}
    (h : aeval (fun i ↦ if i = k then (X k : MvPolynomial (Fin 8) K) else 0) R =
      C α * X k + C β) : α = 0 ∧ β = 0 := by
  have hh' := hh.aeval (fun i ↦ if i = k then (X k : MvPolynomial (Fin 8) K) else 0) (n := 1)
    (fun i ↦ by
      split_ifs
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _)
  rw [h] at hh'
  have h1 := hh'.coeff_eq_zero (d := Finsupp.single k 1) (by simp)
  have h0 := hh'.coeff_eq_zero (d := 0) (by simp)
  have hne : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [coeff_X, coeff_C, hne] at h1 h0
  exact ⟨h1, h0⟩

/-- **The full-support stratum**: a nonzero homogeneous quadratic `R` with `U0QuadNF R` is a
homogeneous Miwa form `u0MiwaPoly a b` or a nonzero multiple of a homogeneous edge form
`u0EdgeQuad a b 0` (`a, b ≠ 0`; any field). Project-local. -/
theorem homQuad_of_u0QuadNF {R : MvPolynomial (Fin 8) K} (hh : R.IsHomogeneous 2) (hR0 : R ≠ 0)
    (h : U0QuadNF R) : (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ R = u0MiwaPoly a b) ∨
      ∃ a b κ : K, a ≠ 0 ∧ b ≠ 0 ∧ κ ≠ 0 ∧ R = C κ * u0EdgeQuad a b 0 := by
  obtain ⟨s₀, s₂, s₇, -, hb⟩ := h
  rcases hb with ⟨-, -, -, hd, -⟩ | ⟨-, hs₀, b, hb, hR⟩ | ⟨hs₂, hs₀, hR⟩
  · rw [hh.totalDegree hR0] at hd
    norm_num at hd
  · left
    have hr : aeval (fun i ↦ if i = 7 then (X 7 : MvPolynomial (Fin 8) K) else 0) R =
        C (s₀ * (s₇ / s₀)) * X 7 + C ((s₀ + b) * (s₇ / s₀) ^ 2) := by
      rw [hR]
      simp [u0Transl]
      ring
    have ht : s₇ / s₀ = 0 := (mul_eq_zero.mp (nhq_restrict hh 7 hr).1).resolve_left hs₀
    refine ⟨s₀, b, hs₀, hb, ?_⟩
    rw [hR, ht, u0Transl_zero]
    rfl
  · right
    have hh2 : (u0EdgeQuad s₀ s₂ s₇).IsHomogeneous 2 := by
      rw [← hR]
      exact hh.C_mul s₂
    have hr : aeval (fun i ↦ if i = 0 then (X 0 : MvPolynomial (Fin 8) K) else 0)
        (u0EdgeQuad s₀ s₂ s₇) = C (s₀ * s₇) * X 0 + C 0 := by
      simp [u0EdgeQuad]
      ring
    have h7 : s₇ = 0 := (mul_eq_zero.mp (nhq_restrict hh2 0 hr).1).resolve_left hs₀
    refine ⟨s₀, s₂, s₂⁻¹, hs₀, hs₂, inv_ne_zero hs₂, ?_⟩
    rw [← h7, ← hR, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs₂, C_1, one_mul]

/-- **Edge strata**: a homogeneous quadratic is not an edge normal form `EdgeForm u`, `u ≠ 7`
(any field). Project-local. -/
theorem not_edgeForm_of_isHomogeneous {R : MvPolynomial (Fin 8) K} {u : Fin 8} (hu : u ≠ 7)
    (hh : R.IsHomogeneous 2) : ¬ EdgeForm u R := by
  rintro ⟨a, b, c, d, hdet, rfl⟩
  have h7 : aeval (fun i ↦ if i = 7 then (X 7 : MvPolynomial (Fin 8) K) else 0)
      (C a * X u * X 7 + C b * X 7 + C c * X u + C d) = C b * X 7 + C d := by
    simp [hu]
  have hu' : aeval (fun i ↦ if i = u then (X u : MvPolynomial (Fin 8) K) else 0)
      (C a * X u * X 7 + C b * X 7 + C c * X u + C d) = C c * X u + C d := by
    simp [Ne.symm hu]
  obtain ⟨hb, hd⟩ := nhq_restrict hh 7 h7
  obtain ⟨hc, -⟩ := nhq_restrict hh u hu'
  apply hdet
  rw [hb, hc, hd]
  ring

/-- **Vertex stratum**: a homogeneous quadratic is not a vertex normal form (any field).
Project-local. -/
theorem not_vertexForm_of_isHomogeneous {R : MvPolynomial (Fin 8) K} (hh : R.IsHomogeneous 2) :
    ¬ VertexForm R := by
  rintro ⟨l, m, hl, rfl⟩
  exact hl (nhq_restrict hh 7 (α := l) (β := m) (by simp)).1

end Strata

/-! ## The theorem -/

section Main

/-- A nonzero multiple of a `HomQuadNF` polynomial is `HomQuadNF`. -/
private theorem nhq_homQuadNF_C_mul {a : K} (ha : a ≠ 0) {R : MvPolynomial (Fin 8) K}
    (hR : HomQuadNF R) : HomQuadNF (C a * R) := by
  obtain ⟨κ, hκ, ⟨a', b', ha', hb', rfl⟩ | ⟨a', b', ha', hb', rfl⟩ | ⟨l, hl, i, rfl⟩⟩ := hR
  · exact ⟨a * κ, mul_ne_zero ha hκ, Or.inl ⟨a', b', ha', hb', by rw [C_mul, mul_assoc]⟩⟩
  · exact ⟨a * κ, mul_ne_zero ha hκ, Or.inr (Or.inl ⟨a', b', ha', hb', by rw [C_mul, mul_assoc]⟩)⟩
  · exact ⟨a * κ, mul_ne_zero ha hκ, Or.inr (Or.inr ⟨l, hl, i, by rw [C_mul, mul_assoc]⟩)⟩

/-- A face-pairing conclusion gives `HomQuadNF`. -/
private theorem nhq_homQuadNF_of_face {R : MvPolynomial (Fin 8) K} {κ l : K} (hκ : κ ≠ 0)
    (hl : l ≠ 0) {i : Fin 9} (h : R = C κ * homFace l i) : HomQuadNF R :=
  ⟨κ, hκ, Or.inr (Or.inr ⟨l, hl, i, h⟩)⟩

/-- **Irreducible homogeneous quadratic GA forms** (`K` algebraically closed of characteristic
`0`; `P` irreducible, multi-affine, homogeneous of degree `2`): `evalP P` has generic agreement
iff `HomQuadNF P`. Not a statement about reducible forms, not modulo the declared relation, not a
higher rung, not N2/O2-complete, not BHCC. -/
theorem genericAgree_iff_homQuadNF [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hP : PolyMA P) (hh : P.IsHomogeneous 2) :
    GenericAgree (evalP P) ↔ HomQuadNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine ⟨fun hg ↦ ?_, genericAgree_of_homQuadNF⟩
  obtain ⟨u, A, R, hPAR, -, hRirr, hRv, hs, -⟩ := (genericAgree_iff_strata_quadratic hP).mp hg
  have hAu : IsUnit A := (hirr.isUnit_or_isUnit hPAR).resolve_right hRirr.not_isUnit
  obtain ⟨a, ha, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hAu
  have ha0 : a ≠ 0 := ha.ne_zero
  have hReq : R = C a⁻¹ * P := by
    rw [hPAR, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha0, C_1, one_mul]
  have hRMA : PolyMA R := fun v ↦ by
    rw [hReq]
    exact (degreeOf_C_mul_le _ _ _).trans (hP v)
  have hRh : R.IsHomogeneous 2 := by
    rw [hReq]
    exact hh.C_mul _
  have hR0 : R ≠ 0 := hRirr.ne_zero
  rw [hPAR]
  refine nhq_homQuadNF_C_mul ha0 ?_
  fin_cases u
  · change u0Full R at hs
    rcases hs with ⟨-, hn⟩ | ⟨hd, -⟩
    · rcases homQuad_of_u0QuadNF hRh hR0 hn with ⟨a', b', ha', hb', e⟩ | ⟨a', b', κ, ha', hb', hκ, e⟩
      · exact ⟨1, one_ne_zero, Or.inl ⟨a', b', ha', hb', by rw [e, C_1, one_mul]⟩⟩
      · exact ⟨κ, hκ, Or.inr (Or.inl ⟨a', b', ha', hb', e⟩)⟩
    · rw [hRh.totalDegree hR0] at hd
      norm_num at hd
  · change SqOneNF R at hs
    obtain ⟨κ, l, hκ, hl, e | e | e⟩ := homFace_of_sqOneNF hRMA hRh hs <;>
      exact nhq_homQuadNF_of_face hκ hl e
  · change MidNF R at hs
    obtain ⟨κ, l, hκ, hl, e | e | e⟩ := homFace_of_midNF hRMA hRh hRv.le hs <;>
      exact nhq_homQuadNF_of_face hκ hl e
  · change SqThreeNF R at hs
    obtain ⟨κ, l, hκ, hl, e | e | e⟩ := homFace_of_sqThreeNF hRMA hRh hs <;>
      exact nhq_homQuadNF_of_face hκ hl e
  · exact absurd hs (not_edgeForm_of_isHomogeneous (by decide) hRh)
  · exact absurd hs (not_edgeForm_of_isHomogeneous (by decide) hRh)
  · exact absurd hs (not_edgeForm_of_isHomogeneous (by decide) hRh)
  · exact absurd hs (not_vertexForm_of_isHomogeneous hRh)

end Main

/-! ## Irreducibility of the list and the exact statement -/

section Irred

private theorem nhq_aeval_update_free {P : MvPolynomial (Fin 8) K}
    (hP : (7 : Fin 8) ∉ P.vars) (c : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c) P = P := by
  conv_rhs => rw [← aeval_X_left_apply P]
  rw [aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ 7 := by
    rintro rfl
    exact hP ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

/-- `P = a X_u X₇ + B` with `B` free of `X₇` and `B` not vanishing at a point with `x_u = 0`
is irreducible (any field). -/
private theorem nhq_irred_lin7 {P B : MvPolynomial (Fin 8) K} {u : Fin 8} {a : K} (ha : a ≠ 0)
    (hu : u ≠ 7) (hB7 : (7 : Fin 8) ∉ B.vars) (hP : P = C a * X u * X 7 + B) {x : Fin 8 → K}
    (hxu : x u = 0) (hBx : eval x B ≠ 0) : Irreducible P := by
  classical
  have h1 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) P = C a * X u + B := by
    rw [hP, map_add, nhq_aeval_update_free hB7]
    simp [update_of_ne hu]
  have h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) P = B := by
    rw [hP, map_add, nhq_aeval_update_free hB7]
    simp [update_of_ne hu]
  have hL0 : (C a * X u : MvPolynomial (Fin 8) K) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr ha) (X_ne_zero u)
  have hP7 : (7 : Fin 8) ∈ P.vars := by
    by_contra h
    apply hL0
    calc (C a * X u : MvPolynomial (Fin 8) K) =
        aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) P -
          aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) P := by rw [h1, h0]; ring
      _ = 0 := by rw [nhq_aeval_update_free h, nhq_aeval_update_free h, sub_self]
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP7
  have hPdeg : P.degreeOf 7 ≤ 1 := by
    have hm := nhq_mul (nhq_mul (nhq_C a) (nhq_X u) (Finset.disjoint_empty_left _)) (nhq_X 7)
      (by simpa using hu)
    rw [hP]
    refine (degreeOf_add_le _ _ _).trans (max_le (hm.1 7) ?_)
    rw [nhq_degreeOf_zero hB7]
    exact zero_le_one
  have main : ∀ p q : MvPolynomial (Fin 8) K, P = p * q → q.degreeOf 7 = 0 → IsUnit q := by
    intro p q hpq hq7
    have hq7' : (7 : Fin 8) ∉ q.vars := fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) hq7
    have hA : (C a * X u : MvPolynomial (Fin 8) K) =
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) p -
          aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) p) * q := by
      calc (C a * X u : MvPolynomial (Fin 8) K) =
          aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) P -
            aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) P := by rw [h1, h0]; ring
        _ = _ := by
          rw [hpq, map_mul, map_mul, nhq_aeval_update_free hq7', nhq_aeval_update_free hq7']
          ring
    have hB : B = aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) p * q := by
      rw [← h0, hpq, map_mul, nhq_aeval_update_free hq7']
    have hS0 := left_ne_zero_of_mul (hA ▸ hL0)
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hA ▸ hL0)
    have htd := totalDegree_mul_of_isDomain hS0 hq0
    rw [← hA] at htd
    have hle : (C a * X u : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
    rcases (by omega : (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) p -
        aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) p).totalDegree = 0 ∨
          q.totalDegree = 0) with h | h
    · exfalso
      rw [totalDegree_eq_zero_iff_eq_C] at h
      have hs : (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 1) p -
          aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) p).coeff 0 ≠ 0 := fun hc ↦
        hS0 (by rw [h, hc, C_0])
      have hqx : eval x q = 0 := by
        have e := congrArg (MvPolynomial.eval x) hA
        rw [h, map_mul, map_mul, eval_C, eval_C, eval_X, hxu, mul_zero] at e
        exact (mul_eq_zero.mp e.symm).resolve_left hs
      apply hBx
      rw [hB, map_mul, hqx, mul_zero]
    · rw [totalDegree_eq_zero_iff_eq_C] at h
      have hc : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [h, hc, C_0])
      rw [h]
      exact (Ne.isUnit hc).map C
  refine irreducible_iff.mpr ⟨fun hU ↦ (mem_vars_iff_degreeOf_ne_zero.mp hP7)
    (degreeOf_eq_zero_of_isUnit hU 7), fun p q hpq ↦ ?_⟩
  have hp : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hP0)
  have hq : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hP0)
  have hd := degreeOf_mul_eq (n := 7) hp hq
  rw [← hpq] at hd
  rcases (by omega : p.degreeOf 7 = 0 ∨ q.degreeOf 7 = 0) with h | h
  · exact Or.inl (main q p (hpq.trans (mul_comm p q)) h)
  · exact Or.inr (main p q hpq h)

/-- A face pairing `X_u X₇ + λ X_v X_w` (distinct slots, `λ ≠ 0`) is irreducible. -/
private theorem nhq_irred_face {P : MvPolynomial (Fin 8) K} {u v w : Fin 8} {l : K} (hl : l ≠ 0)
    (hu : u ≠ 7) (hv : v ≠ 7) (hw : w ≠ 7) (hvw : v ≠ w) (huv : u ≠ v) (huw : u ≠ w)
    (hP : P = X u * X 7 + C l * X v * X w) : Irreducible P := by
  classical
  have hB := (nhq_mul (nhq_mul (nhq_C l) (nhq_X v) (Finset.disjoint_empty_left _)) (nhq_X w)
    (by simpa using hvw)).2
  refine nhq_irred_lin7 (B := C l * X v * X w) (u := u) (a := 1) one_ne_zero hu ?_
    (by rw [hP, C_1, one_mul]) (x := fun j ↦ if j = v ∨ j = w then 1 else 0)
    (by simp [huv, huw]) (by simp [hl])
  intro h
  have h' := hB h
  simp only [Finset.empty_union, Finset.mem_union, Finset.mem_singleton] at h'
  rcases h' with h' | h'
  · exact hv h'.symm
  · exact hw h'.symm

/-- **The face pairings are irreducible** (`l ≠ 0`, any field). Project-local. -/
theorem irreducible_homFace {l : K} (hl : l ≠ 0) (i : Fin 9) : Irreducible (homFace l i) := by
  fin_cases i
  · exact nhq_irred_face (u := 1) (v := 4) (w := 5) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  · exact nhq_irred_face (u := 4) (v := 1) (w := 5) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  · exact nhq_irred_face (u := 5) (v := 1) (w := 4) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  · exact nhq_irred_face (u := 2) (v := 4) (w := 6) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  · exact nhq_irred_face (u := 4) (v := 2) (w := 6) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  · exact nhq_irred_face (u := 6) (v := 2) (w := 4) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  · exact nhq_irred_face (u := 3) (v := 5) (w := 6) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  · exact nhq_irred_face (u := 5) (v := 3) (w := 6) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  · exact nhq_irred_face (u := 6) (v := 3) (w := 5) hl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl

/-- **The homogeneous Miwa forms are irreducible** (`a, b ≠ 0`, any field). Project-local. -/
theorem irreducible_u0MiwaPoly {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Irreducible (u0MiwaPoly a b) := by
  classical
  have hB7 : (7 : Fin 8) ∉
      (C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4 : MvPolynomial (Fin 8) K).vars := by
    intro h
    have h1 := (vars_add_subset _ _) h
    rw [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · have h2 := vars_sub_subset _ h1
      rw [Finset.mem_union] at h2
      rcases h2 with h2 | h2
      · have h3 := (nhq_mul (nhq_mul (nhq_C b) (nhq_X 1) (Finset.disjoint_empty_left _))
          (nhq_X 6) (by decide)).2 h2
        simp at h3
      · have h3 := (nhq_mul (nhq_mul (nhq_C b) (nhq_X 2) (Finset.disjoint_empty_left _))
          (nhq_X 5) (by decide)).2 h2
        simp at h3
    · have h3 := (nhq_mul (nhq_mul (nhq_C b) (nhq_X 3) (Finset.disjoint_empty_left _))
        (nhq_X 4) (by decide)).2 h1
      simp at h3
  refine nhq_irred_lin7 (u := 0) ha (by decide) hB7
    (by rw [u0MiwaPoly]; ring) (x := fun j ↦ if j = 1 ∨ j = 6 then 1 else 0) (by simp)
    (by simp [hb])

/-- **Exact list** (`K` algebraically closed of characteristic `0`; `P` multi-affine and
homogeneous of degree `2`): `P` is irreducible with generic agreement iff `HomQuadNF P`. Not a
statement about reducible forms, not modulo the declared relation, not N2/O2, not BHCC. -/
theorem irreducible_genericAgree_iff_homQuadNF [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hh : P.IsHomogeneous 2) :
    (Irreducible P ∧ GenericAgree (evalP P)) ↔ HomQuadNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine ⟨fun h ↦ (genericAgree_iff_homQuadNF h.1 hP hh).mp h.2, fun h ↦
    ⟨?_, genericAgree_of_homQuadNF h⟩⟩
  obtain ⟨κ, hκ, ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ | ⟨l, hl, i, rfl⟩⟩ := h
  · exact (irreducible_isUnit_mul ((Ne.isUnit hκ).map C)).mpr (irreducible_u0MiwaPoly ha hb)
  · exact (irreducible_isUnit_mul ((Ne.isUnit hκ).map C)).mpr (irreducible_u0EdgeQuad 0 ha hb)
  · exact (irreducible_isUnit_mul ((Ne.isUnit hκ).map C)).mpr (irreducible_homFace hl i)

end Irred

end

end IntegrableSystems.CubeType
