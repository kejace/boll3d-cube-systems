module

public import IntegrableSystems.Classification.CubeTypeN2SquareInv
public import IntegrableSystems.Classification.CubeTypeN2EdgeDecl
public import IntegrableSystems.Classification.CubeTypeU0DeclParams

/-!
# Outer square strata: the admitted checkerboard twist

Blueprint chapter `Classification_CubeTypeN2SquareTwist`.

* `twistJ`: the involution on invariant values; `twistJ_twistJ`, `twistJ_swapInv`.
* `checkerQuad_C_mul`, `checkerQuad_mobPull4_diag`, `checkerQuad_mobPull4_antidiag`,
  `checkerQuad_mobPull4_monoQuad{A,B,C,D}_inv`, `checkerQuad_mobPull4_affQuad_{w0,z0}`: the
  checkerboard twist of a square leaf (any field).
* `cubePull_neg_of_signHom`, `mobPull4_neg_of_signHom`, `signHom_of_cubePull_inv` (infinite `K`):
  sign-homogeneity as pullback identities; `LeafSignHom`, `leafSignHom_of_neg` (`2 ≠ 0`): the
  forward half of the sign criterion.
* `sqInv_twist` (any field): the twist of a sign-homogeneous leaf is a leaf with value `twistJ`.
* `SqRep`, `polyMA_of_sqRep`, `sqRep_twistClosed` (characteristic zero).
* `sqInvCube_eq_or_twistJ_of_u0DeclEquiv`, `sqInvOrb`, `sqInvOrb_eq_of_u0DeclEquiv`
  (characteristic zero): forward invariance of `sqInvCube` under `U0DeclEquiv` up to `twistJ`.

Scope: forward invariance of `sqInvCube` up to the involution `twistJ` only, on content-free outer
square leaves. No completeness, no classification, not the middle square `u = 2`, not the content
`A`, not O2, no BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial CACKind

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the involution on invariant values -/

section J

open Classical in
/-- **The twist involution on invariant values** (def:sqt_j): negates both values on tag `0`
(last flag false), exchanges tags `1 ↔ 2` negating the value and `3 ↔ 4` at values `±2` with pole
flag false, and fixes everything else. Project-local. -/
def twistJ (x : Fin 5 × Bool × K × K × Bool) : Fin 5 × Bool × K × K × Bool :=
  if x.1 = 0 ∧ x.2.2.2.2 = false then (0, x.2.1, -x.2.2.1, -x.2.2.2.1, false)
  else if x.2.1 = false ∧ (x.2.2.1 = 2 ∨ x.2.2.1 = -2) then
    if x.1 = 1 then (2, false, -x.2.2.1, x.2.2.2)
    else if x.1 = 2 then (1, false, -x.2.2.1, x.2.2.2)
    else if x.1 = 3 then (4, x.2) else if x.1 = 4 then (3, x.2) else x
  else x

/-- **`twistJ` is an involution** (lem:sqt_j_basic (a)). Project-local. -/
theorem twistJ_twistJ (x : Fin 5 × Bool × K × K × Bool) : twistJ (twistJ x) = x := by
  obtain ⟨i, p, a, c, f⟩ := x
  by_cases ha : a = 2 ∨ a = -2
  · rcases ha with rfl | rfl <;>
      fin_cases i <;> cases p <;> cases f <;> simp [twistJ]
  · fin_cases i <;> cases p <;> cases f <;> simp [twistJ, ha]

/-- **`twistJ` commutes with the swap** (lem:sqt_j_basic (b)). Project-local. -/
theorem twistJ_swapInv (x : Fin 5 × Bool × K × K × Bool) :
    twistJ (swapInv x) = swapInv (twistJ x) := by
  obtain ⟨i, p, a, c, f⟩ := x
  fin_cases i <;> cases p <;> cases f <;> simp only [twistJ, swapInv] <;>
    by_cases ha : a = 2 ∨ a = -2 <;> by_cases hc' : c = 2 ∨ c = -2 <;> simp [ha, hc']

end J

/-! ## Project-local Mathlib supplement — coefficients of twisted leaves -/

section Coeff

/-- The checkerboard signs `(-1, 1, 1, -1)` of the four slots. -/
private def sqtSg : Fin 4 → K := ![-1, 1, 1, -1]

private theorem sqt_ext {P Q : MvPolynomial (Fin 4) K} (hP : ∀ i, P.degreeOf i ≤ 1)
    (hQ : ∀ i, Q.degreeOf i ≤ 1)
    (h : ∀ T, P.coeff (Multiaffine.squarefreeExponent T) =
      Q.coeff (Multiaffine.squarefreeExponent T)) : P = Q := by
  ext d
  by_cases hd : ∀ v, d v ≤ 1
  · rw [← Multiaffine.squarefreeExponent_support_eq d hd]
    exact h _
  · simp only [not_forall, not_le] at hd
    obtain ⟨v, hv⟩ := hd
    have z : ∀ R : MvPolynomial (Fin 4) K, (∀ i, R.degreeOf i ≤ 1) → R.coeff d = 0 := by
      intro R hR
      by_contra hne
      have := (MvPolynomial.degreeOf_le_iff.mp (hR v)) d (mem_support_iff.mpr hne)
      omega
    rw [z P hP, z Q hQ]

private theorem sqt_checker_eq (P : MvPolynomial (Fin 4) K) :
    checkerQuad P = Multiaffine.polynomial fun S ↦
      P.coeff (Multiaffine.squarefreeExponent S) * ∏ i ∈ S, sqtSg i := by
  rw [checkerQuad, quadPull, Multiaffine.polynomial]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∏ k ∈ Sᶜ, (C ((![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] :
      Fin 4 → K × K × K × K) k).2.2.1 * X k +
        C ((![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] :
          Fin 4 → K × K × K × K) k).2.2.2) = 1 :=
    Finset.prod_eq_one fun k _ ↦ by fin_cases k <;> simp
  have h2 : ∀ k : Fin 4, C ((![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] :
      Fin 4 → K × K × K × K) k).1 * X k +
        C ((![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] :
          Fin 4 → K × K × K × K) k).2.1 = C (sqtSg k) * X k := by
    intro k; fin_cases k <;> simp [sqtSg]
  simp only [h1, mul_one, h2, Finset.prod_mul_distrib, ← map_prod, map_mul, mul_assoc]

private theorem sqt_coeff_checker (P : MvPolynomial (Fin 4) K) (T : Finset (Fin 4)) :
    (checkerQuad P).coeff (Multiaffine.squarefreeExponent T) =
      P.coeff (Multiaffine.squarefreeExponent T) * ∏ i ∈ T, sqtSg i := by
  rw [sqt_checker_eq, Multiaffine.coeff_polynomial_squarefree]

private theorem sqt_checker_degreeOf (P : MvPolynomial (Fin 4) K) (i : Fin 4) :
    (checkerQuad P).degreeOf i ≤ 1 := by
  rw [sqt_checker_eq]
  exact Multiaffine.degreeOf_polynomial_le_one _ i

private theorem sqt_mob_degreeOf (q : MvPolynomial (Fin 4) K) (u v w z : K) (c : K) (i : Fin 4) :
    (C c * mobPull4 q u v w z).degreeOf i ≤ 1 :=
  (degreeOf_C_mul_le _ _ _).trans (mobPull4_degreeOf_le _ _ _ _ _ i)

private theorem sqt_sg_sq (T : Finset (Fin 4)) : (∏ i ∈ T, (sqtSg i : K)) ^ 2 = 1 := by
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ ↦ by fin_cases i <;> simp [sqtSg]

private theorem sqt_sg_compl (T : Finset (Fin 4)) :
    ∏ i ∈ Tᶜ, (sqtSg i : K) = ∏ i ∈ T, sqtSg i := by
  have hu : (∏ i ∈ T, (sqtSg i : K)) * ∏ i ∈ Tᶜ, sqtSg i = 1 := by
    rw [Finset.prod_mul_prod_compl]
    simp [Fin.prod_univ_four, sqtSg]
  calc ∏ i ∈ Tᶜ, (sqtSg i : K)
      = (∏ i ∈ T, (sqtSg i : K)) ^ 2 * ∏ i ∈ Tᶜ, sqtSg i := by rw [sqt_sg_sq, one_mul]
    _ = ∏ i ∈ T, sqtSg i := by rw [pow_two, mul_assoc, hu, mul_one]

private theorem sqt_card4 (S : Finset (Fin 4)) :
    S.card = (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0) + (if 2 ∈ S then 1 else 0) +
      (if 3 ∈ S then 1 else 0) := by
  rw [← Fin.sum_univ_four (f := fun i ↦ if i ∈ S then 1 else 0), Finset.sum_boole]
  simp

private theorem sqt_sg4 (T : Finset (Fin 4)) :
    ∏ i ∈ T, (sqtSg i : K) = (if 0 ∈ T then -1 else 1) * (if 3 ∈ T then -1 else 1) := by
  rw [← Finset.univ_inter T, ← Finset.prod_ite_mem, Fin.prod_univ_four]
  simp [sqtSg]

end Coeff

/-! ## Project-local Mathlib supplement — the twisted leaf -/

section Leaf

/-- **The checkerboard twist is `C`-linear** (lem:sqt_leaf_twist; any `q`). Project-local. -/
theorem checkerQuad_C_mul (c : K) (q : MvPolynomial (Fin 4) K) :
    checkerQuad (C c * q) = C c * checkerQuad q := by
  rw [sqt_checker_eq, sqt_checker_eq, Multiaffine.polynomial, Multiaffine.polynomial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [coeff_C_mul, mul_assoc, C_mul, mul_assoc]

/-- **The twist commutes with diagonal pullbacks** (lem:sqt_leaf_twist; any `q`).
Project-local. -/
theorem checkerQuad_mobPull4_diag (q : MvPolynomial (Fin 4) K) (u z : K) :
    checkerQuad (mobPull4 q u 0 0 z) = mobPull4 (checkerQuad q) u 0 0 z := by
  refine sqt_ext (sqt_checker_degreeOf _) (mobPull4_degreeOf_le _ _ _ _ _) fun T ↦ ?_
  rw [sqt_coeff_checker, coeff_mobPull4_squarefree, coeff_mobPull4_squarefree, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [sqt_coeff_checker]
  by_cases hST : S = T
  · subst hST; ring
  · have h : (S \ T).card ≠ 0 ∨ (T \ S).card ≠ 0 := by
      by_contra h
      simp only [not_or, not_not, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h
      exact hST (Finset.Subset.antisymm h.1 h.2)
    rcases h with h | h <;> simp [zero_pow h]

/-- **The twist commutes with anti-diagonal pullbacks** (lem:sqt_leaf_twist; any `q`).
Project-local. -/
theorem checkerQuad_mobPull4_antidiag (q : MvPolynomial (Fin 4) K) (v w : K) :
    checkerQuad (mobPull4 q 0 v w 0) = mobPull4 (checkerQuad q) 0 v w 0 := by
  refine sqt_ext (sqt_checker_degreeOf _) (mobPull4_degreeOf_le _ _ _ _ _) fun T ↦ ?_
  rw [sqt_coeff_checker, coeff_mobPull4_squarefree, coeff_mobPull4_squarefree, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [sqt_coeff_checker]
  by_cases hST : S = Tᶜ
  · subst hST; rw [sqt_sg_compl]; ring
  · have h : (S ∩ T).card ≠ 0 ∨ (S ∪ T)ᶜ.card ≠ 0 := by
      by_contra h
      simp only [not_or, not_not, Finset.card_eq_zero] at h
      apply hST
      ext i
      have h1 := Finset.ext_iff.1 h.1 i
      have h2 := Finset.ext_iff.1 h.2 i
      simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_union, Finset.notMem_empty,
        iff_false] at h1 h2 ⊢
      tauto
    rcases h with h | h <;> simp only [zero_pow h, mul_zero, zero_mul]

private theorem sqt_coeff_A (t : K) (S : Finset (Fin 4)) :
    (monoQuadA t).coeff (Multiaffine.squarefreeExponent S) =
      (if S = {0, 3} then 1 else 0) + (if S = {1, 2} then -t else 0) := by
  have e : monoQuadA t = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
      (if S = {0, 3} then (1 : K) else 0) + (if S = {1, 2} then -t else 0) := by
    simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [monoQuadA, Finset.prod_insert]
    ring
  rw [e, Multiaffine.coeff_polynomial_squarefree]

private theorem sqt_coeff_B (t : K) (S : Finset (Fin 4)) :
    (monoQuadB t).coeff (Multiaffine.squarefreeExponent S) =
      (if S = {0, 1, 2, 3} then t else 0) + (if S = ∅ then 1 else 0) := by
  have e : monoQuadB t = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
      (if S = {0, 1, 2, 3} then t else 0) + (if S = ∅ then (1 : K) else 0) := by
    simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [monoQuadB, Finset.prod_insert]
    ring
  rw [e, Multiaffine.coeff_polynomial_squarefree]

private theorem sqt_coeff_C (t : K) (S : Finset (Fin 4)) :
    (monoQuadC t).coeff (Multiaffine.squarefreeExponent S) =
      (if S = {2, 3} then 1 else 0) + (if S = {0, 1} then -t else 0) := by
  have e : monoQuadC t = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
      (if S = {2, 3} then (1 : K) else 0) + (if S = {0, 1} then -t else 0) := by
    simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [monoQuadC, Finset.prod_insert]
    ring
  rw [e, Multiaffine.coeff_polynomial_squarefree]

private theorem sqt_coeff_D (t : K) (S : Finset (Fin 4)) :
    (monoQuadD t).coeff (Multiaffine.squarefreeExponent S) =
      (if S = {1, 3} then 1 else 0) + (if S = {0, 2} then -t else 0) := by
  have e : monoQuadD t = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
      (if S = {1, 3} then (1 : K) else 0) + (if S = {0, 2} then -t else 0) := by
    simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [monoQuadD, Finset.prod_insert]
    ring
  rw [e, Multiaffine.coeff_polynomial_squarefree]

private theorem sqt_coeff_L (α β δ : K) (S : Finset (Fin 4)) :
    (affQuad α β (-(α * β)) δ).coeff (Multiaffine.squarefreeExponent S) =
      (if S = {3} then 1 else 0) + (if S = {0} then α * β else 0) + (if S = {1} then -α else 0) +
        (if S = {2} then -β else 0) + (if S = ∅ then -δ else 0) := by
  have e : affQuad α β (-(α * β)) δ = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
      (if S = {3} then (1 : K) else 0) + (if S = {0} then α * β else 0) +
        (if S = {1} then -α else 0) + (if S = {2} then -β else 0) +
        (if S = ∅ then -δ else 0) := by
    simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [affQuad]
    ring
  rw [e, Multiaffine.coeff_polynomial_squarefree]

/-- **Twist of an `A` leaf at an inversion-type `M`** (lem:sqt_leaf_twist): for `u, w ≠ 0` and
`uz + vw = 0`, `checkerQuad (mobPull4 A_t M) = (u²/w²) mobPull4 B_{-tw⁴/u⁴} M`. Project-local. -/
theorem checkerQuad_mobPull4_monoQuadA_inv (t : K) {u v w z : K} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : u * z + v * w = 0) :
    checkerQuad (mobPull4 (monoQuadA t) u v w z) =
      C (u ^ 2 / w ^ 2) * mobPull4 (monoQuadB (-t * w ^ 4 / u ^ 4)) u v w z := by
  refine sqt_ext (sqt_checker_degreeOf _) (sqt_mob_degreeOf _ _ _ _ _ _) fun T ↦ ?_
  rw [sqt_coeff_checker, coeff_C_mul, coeff_mobPull4_squarefree, coeff_mobPull4_squarefree]
  simp only [sqt_coeff_A, sqt_coeff_B, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hz : z = -(v * w) / u := by field_simp; linear_combination h
  subst hz
  simp only [sqt_card4 (_ ∩ _), sqt_card4 (_ \ _), sqt_card4 (_ᶜ), sqt_sg4, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp [h0, h1, h2, h3] <;> field_simp <;> ring

/-- **Twist of a `B` leaf at an inversion-type `M`** (lem:sqt_leaf_twist): for `u, w ≠ 0` and
`uz + vw = 0`, `checkerQuad (mobPull4 B_t M) = (w²/u²) mobPull4 A_{-tu⁴/w⁴} M`. Project-local. -/
theorem checkerQuad_mobPull4_monoQuadB_inv (t : K) {u v w z : K} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : u * z + v * w = 0) :
    checkerQuad (mobPull4 (monoQuadB t) u v w z) =
      C (w ^ 2 / u ^ 2) * mobPull4 (monoQuadA (-t * u ^ 4 / w ^ 4)) u v w z := by
  refine sqt_ext (sqt_checker_degreeOf _) (sqt_mob_degreeOf _ _ _ _ _ _) fun T ↦ ?_
  rw [sqt_coeff_checker, coeff_C_mul, coeff_mobPull4_squarefree, coeff_mobPull4_squarefree]
  simp only [sqt_coeff_A, sqt_coeff_B, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hz : z = -(v * w) / u := by field_simp; linear_combination h
  subst hz
  simp only [sqt_card4 (_ ∩ _), sqt_card4 (_ \ _), sqt_card4 (_ᶜ), sqt_sg4, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp [h0, h1, h2, h3] <;> field_simp <;> ring

/-- **Twist of a `C` leaf at an inversion-type `M`** (lem:sqt_leaf_twist): for `u, w, t ≠ 0` and
`uz + vw = 0`, `checkerQuad (mobPull4 C_t M) = -t mobPull4 D_{1/t} M`. Project-local. -/
theorem checkerQuad_mobPull4_monoQuadC_inv {t : K} (ht : t ≠ 0) {u v w z : K} (hu : u ≠ 0)
    (hw : w ≠ 0) (h : u * z + v * w = 0) :
    checkerQuad (mobPull4 (monoQuadC t) u v w z) =
      C (-t) * mobPull4 (monoQuadD t⁻¹) u v w z := by
  refine sqt_ext (sqt_checker_degreeOf _) (sqt_mob_degreeOf _ _ _ _ _ _) fun T ↦ ?_
  rw [sqt_coeff_checker, coeff_C_mul, coeff_mobPull4_squarefree, coeff_mobPull4_squarefree]
  simp only [sqt_coeff_C, sqt_coeff_D, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hz : z = -(v * w) / u := by field_simp; linear_combination h
  subst hz
  simp only [sqt_card4 (_ ∩ _), sqt_card4 (_ \ _), sqt_card4 (_ᶜ), sqt_sg4, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp [h0, h1, h2, h3] <;> field_simp <;> ring

/-- **Twist of a `D` leaf at an inversion-type `M`** (lem:sqt_leaf_twist): for `u, w, t ≠ 0` and
`uz + vw = 0`, `checkerQuad (mobPull4 D_t M) = -t mobPull4 C_{1/t} M`. Project-local. -/
theorem checkerQuad_mobPull4_monoQuadD_inv {t : K} (ht : t ≠ 0) {u v w z : K} (hu : u ≠ 0)
    (hw : w ≠ 0) (h : u * z + v * w = 0) :
    checkerQuad (mobPull4 (monoQuadD t) u v w z) =
      C (-t) * mobPull4 (monoQuadC t⁻¹) u v w z := by
  refine sqt_ext (sqt_checker_degreeOf _) (sqt_mob_degreeOf _ _ _ _ _ _) fun T ↦ ?_
  rw [sqt_coeff_checker, coeff_C_mul, coeff_mobPull4_squarefree, coeff_mobPull4_squarefree]
  simp only [sqt_coeff_C, sqt_coeff_D, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hz : z = -(v * w) / u := by field_simp; linear_combination h
  subst hz
  simp only [sqt_card4 (_ ∩ _), sqt_card4 (_ \ _), sqt_card4 (_ᶜ), sqt_sg4, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp [h0, h1, h2, h3] <;> field_simp <;> ring

private theorem sqt_neg_eq (p : MvPolynomial (Fin 4) K) : -p = C (-1) * p := by
  simp

/-- **Twist of an affine leaf with `w = 0`** (lem:sqt_leaf_twist): for `z ≠ 0`,
`checkerQuad (mobPull4 L(α,β,δ) u v 0 z) = -mobPull4 L(-α,-β,2v(1+αβ)/z - δ) u v 0 z`.
Project-local. -/
theorem checkerQuad_mobPull4_affQuad_w0 (α β δ : K) {u v z : K} (hz : z ≠ 0) :
    checkerQuad (mobPull4 (affQuad α β (-(α * β)) δ) u v 0 z) =
      -mobPull4 (affQuad (-α) (-β) (-(-α * -β)) (2 * v * (1 + α * β) / z - δ)) u v 0 z := by
  rw [sqt_neg_eq]
  refine sqt_ext (sqt_checker_degreeOf _) (sqt_mob_degreeOf _ _ _ _ _ _) fun T ↦ ?_
  rw [sqt_coeff_checker, coeff_C_mul, coeff_mobPull4_squarefree, coeff_mobPull4_squarefree]
  simp only [sqt_coeff_L, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [sqt_card4 (_ ∩ _), sqt_card4 (_ \ _), sqt_card4 (_ᶜ), sqt_sg4, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp [h0, h1, h2, h3] <;> field_simp <;> ring

/-- **Twist of an affine leaf with `z = 0`** (lem:sqt_leaf_twist): for `w ≠ 0`,
`checkerQuad (mobPull4 L(α,β,δ) u v w 0) = -mobPull4 L(-α,-β,2u(1+αβ)/w - δ) u v w 0`.
Project-local. -/
theorem checkerQuad_mobPull4_affQuad_z0 (α β δ : K) {u v w : K} (hw : w ≠ 0) :
    checkerQuad (mobPull4 (affQuad α β (-(α * β)) δ) u v w 0) =
      -mobPull4 (affQuad (-α) (-β) (-(-α * -β)) (2 * u * (1 + α * β) / w - δ)) u v w 0 := by
  rw [sqt_neg_eq]
  refine sqt_ext (sqt_checker_degreeOf _) (sqt_mob_degreeOf _ _ _ _ _ _) fun T ↦ ?_
  rw [sqt_coeff_checker, coeff_C_mul, coeff_mobPull4_squarefree, coeff_mobPull4_squarefree]
  simp only [sqt_coeff_L, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [sqt_card4 (_ ∩ _), sqt_card4 (_ \ _), sqt_card4 (_ᶜ), sqt_sg4, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp [h0, h1, h2, h3] <;> field_simp <;> ring

end Leaf

/-! ## Project-local Mathlib supplement — sign-homogeneity of a square leaf -/

section Sign

private theorem sqt_signHom_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (ε : K)
    (h : cubePull P (fun _ ↦ ((-1 : K), 0, 0, 1)) = C ε * P) : SignHom (evalP P) := by
  refine ⟨ε, fun f ↦ ?_⟩
  have h1 := congrFun (twist_evalP_eq_evalP_cubePull hP (fun _ ↦ (-1 : K))) f
  simp only [twist, neg_one_mul] at h1
  rw [h1, h]
  simp [evalP]

/-- **Sign-homogeneity as a pullback identity** (lem:sqt_sign_poly (a), infinite `K`): a
multi-affine sign-homogeneous `P` satisfies `cubePull P (_ ↦ (-1, 0, 0, 1)) = ε P`.
Project-local. -/
theorem cubePull_neg_of_signHom [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : SignHom (evalP P)) : ∃ ε : K, cubePull P (fun _ ↦ ((-1 : K), 0, 0, 1)) = C ε * P := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, MvPolynomial.funext fun x ↦ ?_⟩
  have h1 := congrFun (twist_evalP_eq_evalP_cubePull hP (fun _ ↦ (-1 : K))) x
  simp only [twist] at h1
  have h2 := hε x
  simp only [neg_one_mul] at h1
  rw [h2] at h1
  simp only [evalP] at h1
  rw [← h1, eval_mul, eval_C]

private theorem sqt_emb_injective (e : Bool) : Function.Injective (outerSqEmb e) := by
  cases e <;> decide

private theorem sqt_C_mul_outerSqPoly (e : Bool) (c : K) (q : MvPolynomial (Fin 4) K) :
    C c * outerSqPoly e q = outerSqPoly e (C c * q) := by
  simp [outerSqPoly]

private theorem sqt_polyMA_outerSqPoly (e : Bool) {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) : PolyMA (outerSqPoly e q) := by
  have h := polyMA_cubePull (outerSqPoly e q) (fun _ ↦ ((1 : K), (0 : K), (0 : K), (1 : K)))
  rwa [cubePull_affine_outerSqPoly, mobPull4_one_zero_zero_one hq, one_pow, C_1, one_mul] at h

/-- **Sign-homogeneity of a square leaf** (lem:sqt_sign_poly (b), infinite `K`): if
`κ · outerSqPoly e q` (`κ ≠ 0`, `q` of degree `≤ 1` in each variable) is sign-homogeneous, then
`mobPull4 q (-1) 0 0 1 = ε q`. Project-local. -/
theorem mobPull4_neg_of_signHom [Infinite K] {κ : K} (hκ : κ ≠ 0) {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (e : Bool) (h : SignHom (evalP (C κ * outerSqPoly e q))) :
    ∃ ε : K, mobPull4 q (-1) 0 0 1 = C ε * q := by
  rw [sqt_C_mul_outerSqPoly] at h
  have hq' : ∀ i, (C κ * q).degreeOf i ≤ 1 := fun i ↦
    (degreeOf_C_mul_le _ _ _).trans (hq i)
  obtain ⟨ε, hε⟩ := cubePull_neg_of_signHom (sqt_polyMA_outerSqPoly e hq') h
  rw [cubePull_affine_outerSqPoly, one_pow, C_1, one_mul, sqt_C_mul_outerSqPoly] at hε
  have h2 : mobPull4 (C κ * q) (-1) 0 0 1 = C ε * (C κ * q) :=
    rename_injective _ (sqt_emb_injective e) hε
  refine ⟨ε, ?_⟩
  rw [mobPull4_C_mul, mul_left_comm] at h2
  have h3 := congrArg (C κ⁻¹ * ·) h2
  simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul] at h3
  exact h3

/-- **Sign-homogeneity survives the inversion** (lem:sqt_sign_poly (c), infinite `K`): if
`c · cubePull Q (_ ↦ (0, 1, 1, 0))` is sign-homogeneous (`Q` multi-affine), so is `c Q`.
Project-local. -/
theorem signHom_of_cubePull_inv [Infinite K] {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (c : K) (h : SignHom (evalP (C c * cubePull Q (fun _ ↦ ((0 : K), 1, 1, 0))))) :
    SignHom (evalP (C c * Q)) := by
  have hR : PolyMA (C c * cubePull Q (fun _ ↦ ((0 : K), 1, 1, 0))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hcQ : PolyMA (C c * Q) := by
    rw [← cubePull_id hQ, ← cubePull_C_mul]; exact polyMA_cubePull _ _
  obtain ⟨ε, hε⟩ := cubePull_neg_of_signHom hR h
  refine sqt_signHom_iff hcQ ε ?_
  have hinv : C c * Q = cubePull (C c * cubePull Q (fun _ ↦ ((0 : K), 1, 1, 0)))
      (fun _ ↦ ((0 : K), 1, 1, 0)) := by
    rw [cubePull_C_mul, cubePull_cubePull hQ]
    have : (fun _ : Fin 8 ↦ gmul ((0 : K), (1 : K), (1 : K), (0 : K)) (0, 1, 1, 0)) =
        fun _ ↦ (1, 0, 0, 1) := by
      funext k; simp [gmul]
    rw [this, cubePull_id hQ]
  rw [hinv, cubePull_cubePull hR]
  have e1 : (fun _ : Fin 8 ↦ gmul ((0 : K), (1 : K), (1 : K), (0 : K)) ((-1 : K), 0, 0, 1)) =
      fun k ↦ gmul ((fun _ : Fin 8 ↦ gmul ((-1 : K), (0 : K), (0 : K), (1 : K)) (0, 1, 1, 0)) k)
        ((fun _ : Fin 8 ↦ ((-1 : K), (0 : K), (0 : K), (-1 : K))) k) := by
    funext k; simp [gmul]
  rw [e1, ← cubePull_cubePull hR, ← cubePull_cubePull hR, hε, cubePull_C_mul, cubePull_C_mul,
    cubePull_scalar_all (polyMA_cubePull _ _)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ((-1 : K)) ^ 8 = 1 by norm_num, C_1, one_mul]

/-- **Sign-homogeneous leaf data** (def:sqt_leaf_sign), `M = (u, v, w, z)`: for `L(α, β, δ)`,
`(w = 0 ∧ δz = v S₁) ∨ (z = 0 ∧ δw = u S₁)` with `S₁ = (1-α)(1-β)`; for `A, Cq, Dq`, diagonal,
anti-diagonal, or `uz + vw = 0 ∧ t² = 1`; for `B`, diagonal, anti-diagonal, or
`uz + vw = 0 ∧ t²u⁸ = w⁸`. Project-local. -/
def LeafSignHom : CACKind K → K × K × K × K → Prop
  | L α β δ, M => (M.2.2.1 = 0 ∧ δ * M.2.2.2 = M.2.1 * ((1 - α) * (1 - β))) ∨
      (M.2.2.2 = 0 ∧ δ * M.2.2.1 = M.1 * ((1 - α) * (1 - β)))
  | A t, M => (M.2.1 = 0 ∧ M.2.2.1 = 0) ∨ (M.1 = 0 ∧ M.2.2.2 = 0) ∨
      (M.1 * M.2.2.2 + M.2.1 * M.2.2.1 = 0 ∧ t ^ 2 = 1)
  | B t, M => (M.2.1 = 0 ∧ M.2.2.1 = 0) ∨ (M.1 = 0 ∧ M.2.2.2 = 0) ∨
      (M.1 * M.2.2.2 + M.2.1 * M.2.2.1 = 0 ∧ t ^ 2 * M.1 ^ 8 = M.2.2.1 ^ 8)
  | Cq t, M => (M.2.1 = 0 ∧ M.2.2.1 = 0) ∨ (M.1 = 0 ∧ M.2.2.2 = 0) ∨
      (M.1 * M.2.2.2 + M.2.1 * M.2.2.1 = 0 ∧ t ^ 2 = 1)
  | Dq t, M => (M.2.1 = 0 ∧ M.2.2.1 = 0) ∨ (M.1 = 0 ∧ M.2.2.2 = 0) ∨
      (M.1 * M.2.2.2 + M.2.1 * M.2.2.1 = 0 ∧ t ^ 2 = 1)

private theorem sqt_poly_ne_zero (h2 : (2 : K) ≠ 0) (k : CACKind K) : k.poly ≠ 0 := by
  intro h
  have e := (eq_of_C_mul_eq (k := k) (k' := k) one_ne_zero h2 (by rw [h, mul_zero, mul_zero])).2
  have : (1 : K) = 0 := by linear_combination -e
  exact one_ne_zero this

/-- The self-map equation of a sign-homogeneous leaf. -/
private theorem sqt_selfmap {N : MvPolynomial (Fin 4) K} (hq : ∀ i, N.degreeOf i ≤ 1)
    {u v w z ε : K}
    (h : mobPull4 (mobPull4 N u v w z) (-1) 0 0 1 = C ε * mobPull4 N u v w z) :
    mobPull4 N (-(u * z + v * w)) (2 * u * v) (-(2 * w * z)) (u * z + v * w) =
      C (ε * (u * z - v * w) ^ 4) * N := by
  have e1 := congrArg (fun p ↦ mobPull4 p z (-v) (-w) u) h
  rw [mobPull4_mobPull4 (mobPull4_degreeOf_le _ _ _ _ _), mobPull4_mobPull4 hq, mobPull4_C_mul,
    mobPull4_mobPull4_inv_any hq, ← mul_assoc, ← C_mul] at e1
  convert e1 using 2 <;> ring

private theorem sqt_diag (h2 : (2 : K) ≠ 0) {u v w z : K} (hM : u * z - v * w ≠ 0)
    (hr : 2 * u * v = 0) (hs : -(2 * w * z) = 0) : (v = 0 ∧ w = 0) ∨ (u = 0 ∧ z = 0) := by
  have huv : u * v = 0 := by
    have : 2 * (u * v) = 0 := by linear_combination hr
    exact (mul_eq_zero.1 this).resolve_left h2
  have hwz : w * z = 0 := by
    have : 2 * (w * z) = 0 := by linear_combination -hs
    exact (mul_eq_zero.1 this).resolve_left h2
  rcases mul_eq_zero.1 huv with hu | hv
  · right
    refine ⟨hu, ?_⟩
    have hw : w ≠ 0 := fun hw ↦ hM (by rw [hu, hw]; ring)
    exact (mul_eq_zero.1 hwz).resolve_left hw
  · left
    refine ⟨hv, ?_⟩
    have hz : z ≠ 0 := fun hz ↦ hM (by rw [hv, hz]; ring)
    exact (mul_eq_zero.1 hwz).resolve_right hz

private theorem sqt_not_L {k : CACKind K} (hk : ∀ α β δ, k ≠ L α β δ) {κ₁ α β δ : K}
    (hκ₁ : κ₁ ≠ 0) (h : k.poly = C κ₁ * affQuad α β (-(α * β)) δ) : False :=
  hk α β δ (eq_of_C_mul_eq (k' := L α β δ) one_ne_zero hκ₁ (by rw [C_1, one_mul]; exact h)).1

/-- **Criterion for sign-homogeneous leaves, forward half** (lem:sqt_crit; `2 ≠ 0`): if the leaf
`q = mobPull4 k.poly M` of valid leaf data with `det M ≠ 0` satisfies
`mobPull4 q (-1) 0 0 1 = ε q`, then `LeafSignHom k M`. Project-local. -/
theorem leafSignHom_of_neg (h2 : (2 : K) ≠ 0) {k : CACKind K} (hk : k.Valid) {u v w z ε : K}
    (hM : u * z - v * w ≠ 0)
    (h : mobPull4 (mobPull4 k.poly u v w z) (-1) 0 0 1 = C ε * mobPull4 k.poly u v w z) :
    LeafSignHom k (u, v, w, z) := by
  have hq := cacNormalForm_degreeOf (cacNormalForm_poly hk)
  have E := sqt_selfmap hq h
  have hdet : -(u * z + v * w) * (u * z + v * w) - 2 * u * v * -(2 * w * z) ≠ 0 := by
    intro h0
    apply hM
    have : (u * z - v * w) ^ 2 = 0 := by linear_combination -h0
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hε : ε ≠ 0 := by
    rintro rfl
    rw [zero_mul, C_0, zero_mul] at E
    have e2 := congrArg (fun p ↦ mobPull4 p (u * z + v * w) (-(2 * u * v)) (-(-(2 * w * z)))
      (-(u * z + v * w))) E
    simp only [mobPull4_mobPull4_inv_any hq] at e2
    have h0 : mobPull4 (0 : MvPolynomial (Fin 4) K) (u * z + v * w) (-(2 * u * v))
        (-(-(2 * w * z))) (-(u * z + v * w)) = 0 := by
      simp [mobPull4, quadPull]
    rw [h0] at e2
    rcases mul_eq_zero.1 e2 with h3 | h3
    · exact hdet (pow_eq_zero_iff (by norm_num) |>.1 (C_eq_zero.1 h3))
    · exact sqt_poly_ne_zero h2 k h3
  have hκ₀ : ε * (u * z - v * w) ^ 4 ≠ 0 := mul_ne_zero hε (pow_ne_zero 4 hM)
  generalize hs : -(u * z + v * w) = s at E hdet
  generalize hr : 2 * u * v = r at E hdet
  generalize hs'' : -(2 * w * z) = s'' at E hdet
  generalize hs' : u * z + v * w = s' at E hdet
  have LM := list_move_of_mobPull4 (cacNormalForm_poly hk) (cacNormalForm_poly hk) hdet hκ₀ E
  cases k with
  | L α β δ =>
    simp only [LeafSignHom]
    have hs''0 : s'' = 0 := by
      rcases LM with ⟨-, h⟩ | ⟨rfl, rfl⟩ | ⟨h, -, -⟩
      · exact h
      · have hr0 : r ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
        have hs0 : s'' ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
        exact absurd E (not_inv_affQuad α β δ hr0 hs0 _ (cacNormalForm_poly hk))
      · exact h
    subst hs''0
    have hsne : s ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
    have hs'ne : s' ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
    have E' : mobPull4 (affQuad α β (-(α * β)) δ) s r 0 s' =
        C (ε * (u * z - v * w) ^ 4) * (L α β δ : CACKind K).poly := E
    rw [mobPull4_affQuad_affine α β δ hsne r s'] at E'
    obtain ⟨he, -⟩ := eq_of_C_mul_eq (k := L α β ((δ * s' - r * (1 - α) * (1 - β)) / s))
      (mul_ne_zero hsne (pow_ne_zero 3 hs'ne)) hκ₀ E'
    have he' := (CACKind.L.inj he).2.2
    rw [div_eq_iff hsne] at he'
    rw [← hs, ← hs', ← hr] at he'
    have key : δ * (u * z + v * w) = u * v * ((1 - α) * (1 - β)) := by
      have : 2 * (δ * (u * z + v * w) - u * v * ((1 - α) * (1 - β))) = 0 := by
        linear_combination he'
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
    have hwz : w * z = 0 := by
      have : 2 * (w * z) = 0 := by linear_combination -hs''
      exact (mul_eq_zero.1 this).resolve_left h2
    rcases mul_eq_zero.1 hwz with hw | hz
    · left
      refine ⟨hw, ?_⟩
      subst hw
      have hu : u ≠ 0 := fun hu ↦ hM (by rw [hu]; ring)
      exact mul_left_cancel₀ hu (by linear_combination key)
    · right
      refine ⟨hz, ?_⟩
      subst hz
      have hv : v ≠ 0 := fun hv ↦ hM (by rw [hv]; ring)
      exact mul_left_cancel₀ hv (by linear_combination key)
  | A t =>
    simp only [LeafSignHom]
    rcases LM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨κ₁, α, β, δ, hκ₁, hL⟩, -⟩
    · rcases sqt_diag h2 hM hr hs'' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hr0 : r ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have hs0 : s'' ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have E' : mobPull4 (monoQuadA t) 0 r s'' 0 = C (ε * (u * z - v * w) ^ 4) * monoQuadA t := E
      rw [mobPull4_monoQuadA_inv hk] at E'
      obtain ⟨he, -⟩ := eq_of_C_mul_eq (k := A t⁻¹) (k' := A t)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hk) (pow_ne_zero 2 hr0)) (pow_ne_zero 2 hs0))
        hκ₀ E'
      have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ hk
      rw [CACKind.A.inj he] at h1
      exact Or.inr (Or.inr ⟨hs', by linear_combination h1⟩)
    · exact (sqt_not_L (by simp) hκ₁ hL).elim
  | B t =>
    simp only [LeafSignHom]
    rcases LM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨κ₁, α, β, δ, hκ₁, hL⟩, -⟩
    · rcases sqt_diag h2 hM hr hs'' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hr0 : r ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have hs0 : s'' ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have E' : mobPull4 (monoQuadB t) 0 r s'' 0 = C (ε * (u * z - v * w) ^ 4) * monoQuadB t := E
      rw [mobPull4_monoQuadB_inv hk hr0] at E'
      obtain ⟨he, -⟩ := eq_of_C_mul_eq (k := B (s'' ^ 4 / (t * r ^ 4))) (k' := B t)
        (mul_ne_zero hk (pow_ne_zero 4 hr0)) hκ₀ E'
      have he' := CACKind.B.inj he
      rw [div_eq_iff (mul_ne_zero hk (pow_ne_zero 4 hr0))] at he'
      rw [← hr] at he' hr0
      rw [← hs''] at he'
      have hv : v ≠ 0 := fun hv ↦ hr0 (by rw [hv]; ring)
      have h16 : (16 : K) ≠ 0 := by
        have := pow_ne_zero 4 h2
        norm_num at this
        exact this
      have key : v ^ 4 * 16 * (t ^ 2 * u ^ 8 - w ^ 8) = 0 := by
        linear_combination (-u ^ 4) * he' +
          16 * w ^ 4 * (u * z - v * w) * ((u * z) ^ 2 + (v * w) ^ 2) * hs'
      have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero (pow_ne_zero 4 hv) h16)
      exact Or.inr (Or.inr ⟨hs', sub_eq_zero.1 this⟩)
    · exact (sqt_not_L (by simp) hκ₁ hL).elim
  | Cq t =>
    simp only [LeafSignHom]
    rcases LM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨κ₁, α, β, δ, hκ₁, hL⟩, -⟩
    · rcases sqt_diag h2 hM hr hs'' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hr0 : r ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have hs0 : s'' ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have E' : mobPull4 (monoQuadC t) 0 r s'' 0 = C (ε * (u * z - v * w) ^ 4) * monoQuadC t := E
      rw [mobPull4_monoQuadC_inv hk] at E'
      obtain ⟨he, -⟩ := eq_of_C_mul_eq (k := Cq t⁻¹) (k' := Cq t)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hk) (pow_ne_zero 2 hr0)) (pow_ne_zero 2 hs0))
        hκ₀ E'
      have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ hk
      rw [CACKind.Cq.inj he] at h1
      exact Or.inr (Or.inr ⟨hs', by linear_combination h1⟩)
    · exact (sqt_not_L (by simp) hκ₁ hL).elim
  | Dq t =>
    simp only [LeafSignHom]
    rcases LM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨κ₁, α, β, δ, hκ₁, hL⟩, -⟩
    · rcases sqt_diag h2 hM hr hs'' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hr0 : r ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have hs0 : s'' ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have E' : mobPull4 (monoQuadD t) 0 r s'' 0 = C (ε * (u * z - v * w) ^ 4) * monoQuadD t := E
      rw [mobPull4_monoQuadD_inv hk] at E'
      obtain ⟨he, -⟩ := eq_of_C_mul_eq (k := Dq t⁻¹) (k' := Dq t)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hk) (pow_ne_zero 2 hr0)) (pow_ne_zero 2 hs0))
        hκ₀ E'
      have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ hk
      rw [CACKind.Dq.inj he] at h1
      exact Or.inr (Or.inr ⟨hs', by linear_combination h1⟩)
    · exact (sqt_not_L (by simp) hκ₁ hL).elim

end Sign

/-! ## Project-local Mathlib supplement — the twist of a sign-homogeneous leaf -/

section Twist

private theorem sqt_pm_one {t : K} (ht : t ^ 2 = 1) : t = 1 ∨ t = -1 := by
  have : (t - 1) * (t + 1) = 0 := by linear_combination ht
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

private theorem sqt_inv_nonzero {u v w z : K} (hM : u * z - v * w ≠ 0) (hi : u * z + v * w = 0) :
    u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ z ≠ 0 := by
  refine ⟨fun h ↦ hM ?_, fun h ↦ hM ?_, fun h ↦ hM ?_, fun h ↦ hM ?_⟩ <;>
    subst h <;> first | linear_combination hi | linear_combination -hi

private theorem sqt_J0 (p : Bool) (a b : K) :
    twistJ ((0 : Fin 5), p, a, b, false) = (0, p, -a, -b, false) := by
  simp [twistJ]

private theorem sqt_J12 {x : K} (c : K) (f : Bool) (hx : x = 2 ∨ x = -2) :
    twistJ ((1 : Fin 5), false, x, c, f) = (2, false, -x, c, f) := by
  rcases hx with rfl | rfl <;> simp [twistJ]

private theorem sqt_J21 {x : K} (c : K) (f : Bool) (hx : x = 2 ∨ x = -2) :
    twistJ ((2 : Fin 5), false, x, c, f) = (1, false, -x, c, f) := by
  rcases hx with rfl | rfl <;> simp [twistJ]

private theorem sqt_J34 {x : K} (c : K) (f : Bool) (hx : x = 2 ∨ x = -2) :
    twistJ ((3 : Fin 5), false, x, c, f) = (4, false, x, c, f) := by
  rcases hx with rfl | rfl <;> simp [twistJ]

private theorem sqt_J43 {x : K} (c : K) (f : Bool) (hx : x = 2 ∨ x = -2) :
    twistJ ((4 : Fin 5), false, x, c, f) = (3, false, x, c, f) := by
  rcases hx with rfl | rfl <;> simp [twistJ]

private theorem sqt_two_mul {t : K} (ht : t ^ 2 = 1) : 2 * t = 2 ∨ 2 * t = -2 := by
  rcases sqt_pm_one ht with rfl | rfl
  · left; ring
  · right; ring

private theorem sqt_inv_self {t : K} (ht : t ^ 2 = 1) : t⁻¹ = t :=
  inv_eq_of_mul_eq_one_right (by linear_combination ht)

private theorem sqt_binVal {t u w : K} (hu : u ≠ 0) (hw : w ≠ 0) (ht : t ^ 2 = 1) :
    sqBinVal t u w = 2 * t := by
  rw [sqBinVal, if_neg hw, if_neg hu, sqt_inv_self ht]
  ring

open Classical in
private theorem sqt_pole {u w : K} (hu : u ≠ 0) (hw : w ≠ 0) :
    decide (u * w = 0) = false := by
  simp [hu, hw]

/-- **The twist of a sign-homogeneous leaf** (thm:sqt_twist; any field): for valid `k`,
`det M ≠ 0` and `LeafSignHom k M` there are a valid `k'` and `κ ≠ 0` with
`checkerQuad (mobPull4 k.poly M) = κ · mobPull4 k'.poly M` and
`sqInv k' M = twistJ (sqInv k M)`. The blueprint's `CharZero` is not needed. Project-local. -/
theorem sqInv_twist {k : CACKind K} (hk : k.Valid) {u v w z : K} (hM : u * z - v * w ≠ 0)
    (hS : LeafSignHom k (u, v, w, z)) :
    ∃ k' : CACKind K, k'.Valid ∧ ∃ κ : K, κ ≠ 0 ∧
      checkerQuad (mobPull4 k.poly u v w z) = C κ * mobPull4 k'.poly u v w z ∧
      sqInv k' (u, v, w, z) = twistJ (sqInv k (u, v, w, z)) := by
  cases k with
  | L α β δ =>
    simp only [LeafSignHom] at hS
    rcases hS with ⟨hw, hδ⟩ | ⟨hz, hδ⟩
    · subst hw
      have hz : z ≠ 0 := fun h ↦ hM (by rw [h]; ring)
      refine ⟨L (-α) (-β) (2 * v * (1 + α * β) / z - δ),
        ⟨neg_ne_zero.2 hk.1, neg_ne_zero.2 hk.2⟩, -1, by norm_num, ?_, ?_⟩
      · show checkerQuad (mobPull4 (affQuad α β (-(α * β)) δ) u v 0 z) = _
        rw [checkerQuad_mobPull4_affQuad_w0 α β δ hz, sqt_neg_eq]
        rfl
      · have hf : ¬((1 - α) * (1 - β) = 0 ∧ δ ≠ 0) := by
          rintro ⟨h0, hδ0⟩
          rw [h0, mul_zero] at hδ
          exact hδ0 ((mul_eq_zero.1 hδ).resolve_right hz)
        have hf' : ¬((1 - -α) * (1 - -β) = 0 ∧ 2 * v * (1 + α * β) / z - δ ≠ 0) := by
          rintro ⟨h0, hδ0⟩
          apply hδ0
          have e : (2 * v * (1 + α * β) / z - δ) * z = v * ((1 - -α) * (1 - -β)) := by
            field_simp
            linear_combination -hδ
          rw [h0, mul_zero] at e
          exact (mul_eq_zero.1 e).resolve_right hz
        classical
        simp only [sqInv]
        rw [if_pos trivial, if_pos trivial, decide_eq_false hf, decide_eq_false hf', sqt_J0]
    · subst hz
      have hw : w ≠ 0 := fun h ↦ hM (by rw [h]; ring)
      refine ⟨L (-α) (-β) (2 * u * (1 + α * β) / w - δ),
        ⟨neg_ne_zero.2 hk.1, neg_ne_zero.2 hk.2⟩, -1, by norm_num, ?_, ?_⟩
      · show checkerQuad (mobPull4 (affQuad α β (-(α * β)) δ) u v w 0) = _
        rw [checkerQuad_mobPull4_affQuad_z0 α β δ hw, sqt_neg_eq]
        rfl
      · have hf : ¬(δ * w - u * ((1 - α) * (1 - β)) ≠ 0) := by
          rw [not_not]; linear_combination hδ
        have hf' : ¬((2 * u * (1 + α * β) / w - δ) * w - u * ((1 - -α) * (1 - -β)) ≠ 0) := by
          rw [not_not]
          field_simp
          linear_combination -hδ
        classical
        simp only [sqInv]
        rw [if_neg hw, if_neg hw, decide_eq_false hf, decide_eq_false hf', sqt_J0]
  | A t =>
    simp only [LeafSignHom] at hS
    rcases hS with ⟨hv, hw⟩ | ⟨hu, hz⟩ | ⟨hi, ht⟩
    · subst hv hw
      refine ⟨A t, hk, 1, one_ne_zero, ?_, by simp [sqInv, twistJ]⟩
      rw [checkerQuad_mobPull4_diag, C_1, one_mul]
      exact congrArg (mobPull4 · u 0 0 z) (checkerQuad_monoQuadA t)
    · subst hu hz
      refine ⟨A t, hk, 1, one_ne_zero, ?_, by simp [sqInv, twistJ]⟩
      rw [checkerQuad_mobPull4_antidiag, C_1, one_mul]
      exact congrArg (mobPull4 · 0 v w 0) (checkerQuad_monoQuadA t)
    · obtain ⟨hu, -, hw, -⟩ := sqt_inv_nonzero hM hi
      refine ⟨B (-t * w ^ 4 / u ^ 4), ?_, u ^ 2 / w ^ 2, by positivity,
        checkerQuad_mobPull4_monoQuadA_inv t hu hw hi, ?_⟩
      · show -t * w ^ 4 / u ^ 4 ≠ 0
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hk) (pow_ne_zero 4 hw)) (pow_ne_zero 4 hu)
      · have hB : sqBVal (-t * w ^ 4 / u ^ 4) u w = -(2 * t) := by
          have e : -t * w ^ 4 / u ^ 4 * u ^ 4 / w ^ 4 = -t := by field_simp
          rw [sqBVal, if_neg (mul_ne_zero hu hw), e, inv_neg, sqt_inv_self ht]
          ring
        simp only [sqInv]
        rw [sqt_pole hu hw, sqt_binVal hu hw ht, hB, sqt_J12 _ _ (sqt_two_mul ht)]
  | B t =>
    simp only [LeafSignHom] at hS
    rcases hS with ⟨hv, hw⟩ | ⟨hu, hz⟩ | ⟨hi, ht⟩
    · subst hv hw
      refine ⟨B t, hk, 1, one_ne_zero, ?_, by simp [sqInv, twistJ]⟩
      rw [checkerQuad_mobPull4_diag, C_1, one_mul]
      exact congrArg (mobPull4 · u 0 0 z) (checkerQuad_monoQuadB t)
    · subst hu hz
      refine ⟨B t, hk, 1, one_ne_zero, ?_, by simp [sqInv, twistJ]⟩
      rw [checkerQuad_mobPull4_antidiag, C_1, one_mul]
      exact congrArg (mobPull4 · 0 v w 0) (checkerQuad_monoQuadB t)
    · obtain ⟨hu, -, hw, -⟩ := sqt_inv_nonzero hM hi
      refine ⟨A (-t * u ^ 4 / w ^ 4), ?_, w ^ 2 / u ^ 2, by positivity,
        checkerQuad_mobPull4_monoQuadB_inv t hu hw hi, ?_⟩
      · show -t * u ^ 4 / w ^ 4 ≠ 0
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hk) (pow_ne_zero 4 hu)) (pow_ne_zero 4 hw)
      · have hs : (t * u ^ 4 / w ^ 4) ^ 2 = 1 := by
          field_simp
          linear_combination ht
        have e : -t * u ^ 4 / w ^ 4 = -(t * u ^ 4 / w ^ 4) := by ring
        have hB : sqBVal t u w = 2 * (t * u ^ 4 / w ^ 4) := by
          rw [sqBVal, if_neg (mul_ne_zero hu hw), sqt_inv_self hs]
          ring
        have hs' : (-(t * u ^ 4 / w ^ 4)) ^ 2 = 1 := by rw [neg_sq]; exact hs
        simp only [sqInv]
        rw [e, sqt_pole hu hw, sqt_binVal hu hw hs', hB, sqt_J21 _ _ (sqt_two_mul hs)]
        congr 3
        ring
  | Cq t =>
    simp only [LeafSignHom] at hS
    rcases hS with ⟨hv, hw⟩ | ⟨hu, hz⟩ | ⟨hi, ht⟩
    · subst hv hw
      refine ⟨Cq t, hk, -1, by norm_num, ?_, by simp [sqInv, twistJ]⟩
      rw [checkerQuad_mobPull4_diag]
      show mobPull4 (checkerQuad (monoQuadC t)) u 0 0 z = _
      rw [checkerQuad_monoQuadC, sqt_neg_eq, mobPull4_C_mul]
      rfl
    · subst hu hz
      refine ⟨Cq t, hk, -1, by norm_num, ?_, by simp [sqInv, twistJ]⟩
      rw [checkerQuad_mobPull4_antidiag]
      show mobPull4 (checkerQuad (monoQuadC t)) 0 v w 0 = _
      rw [checkerQuad_monoQuadC, sqt_neg_eq, mobPull4_C_mul]
      rfl
    · obtain ⟨hu, -, hw, -⟩ := sqt_inv_nonzero hM hi
      refine ⟨Dq t⁻¹, inv_ne_zero hk, -t, neg_ne_zero.2 hk,
        checkerQuad_mobPull4_monoQuadC_inv hk hu hw hi, ?_⟩
      have ht' : t⁻¹ ^ 2 = 1 := by rw [sqt_inv_self ht, ht]
      simp only [sqInv]
      rw [sqt_pole hu hw, sqt_binVal hu hw ht, sqt_binVal hu hw ht', sqt_inv_self ht,
        sqt_J34 _ _ (sqt_two_mul ht)]
  | Dq t =>
    simp only [LeafSignHom] at hS
    rcases hS with ⟨hv, hw⟩ | ⟨hu, hz⟩ | ⟨hi, ht⟩
    · subst hv hw
      refine ⟨Dq t, hk, -1, by norm_num, ?_, by simp [sqInv, twistJ]⟩
      rw [checkerQuad_mobPull4_diag]
      show mobPull4 (checkerQuad (monoQuadD t)) u 0 0 z = _
      rw [checkerQuad_monoQuadD, sqt_neg_eq, mobPull4_C_mul]
      rfl
    · subst hu hz
      refine ⟨Dq t, hk, -1, by norm_num, ?_, by simp [sqInv, twistJ]⟩
      rw [checkerQuad_mobPull4_antidiag]
      show mobPull4 (checkerQuad (monoQuadD t)) 0 v w 0 = _
      rw [checkerQuad_monoQuadD, sqt_neg_eq, mobPull4_C_mul]
      rfl
    · obtain ⟨hu, -, hw, -⟩ := sqt_inv_nonzero hM hi
      refine ⟨Cq t⁻¹, inv_ne_zero hk, -t, neg_ne_zero.2 hk,
        checkerQuad_mobPull4_monoQuadD_inv hk hu hw hi, ?_⟩
      have ht' : t⁻¹ ^ 2 = 1 := by rw [sqt_inv_self ht, ht]
      simp only [sqInv]
      rw [sqt_pole hu hw, sqt_binVal hu hw ht, sqt_binVal hu hw ht', sqt_inv_self ht,
        sqt_J43 _ _ (sqt_two_mul ht)]

end Twist

/-! ## Project-local Mathlib supplement — a twist-closed representative set -/

section Rep

/-- **Square representatives** (def:sqt_rep): `R = κ · outerSqPoly e (mobPull4 k.poly M)` with
`k` valid, `det M ≠ 0`, `κ ≠ 0` and `sqInvCube e k M ∈ {J, twistJ J}`. Project-local. -/
def SqRep (J : Fin 5 × Bool × K × K × Bool) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (e : Bool) (k : CACKind K) (u v w z κ : K), k.Valid ∧ u * z - v * w ≠ 0 ∧ κ ≠ 0 ∧
    R = C κ * outerSqPoly e (mobPull4 k.poly u v w z) ∧
    (sqInvCube e k (u, v, w, z) = J ∨ sqInvCube e k (u, v, w, z) = twistJ J)

/-- **Square representatives are multi-affine** (lem:sqt_rep_ma). Project-local. -/
theorem polyMA_of_sqRep {J : Fin 5 × Bool × K × K × Bool} {R : MvPolynomial (Fin 8) K}
    (hR : SqRep J R) : PolyMA R := by
  obtain ⟨e, k, u, v, w, z, κ, -, -, -, rfl, -⟩ := hR
  rw [sqt_C_mul_outerSqPoly]
  exact sqt_polyMA_outerSqPoly e (sqt_mob_degreeOf _ _ _ _ _ _)

private theorem sqt_absent (e : Bool) (q : MvPolynomial (Fin 4) K) (S : Finset (Fin 8))
    (hS : (0 : Fin 8) ∈ S) : (outerSqPoly e q).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  by_contra h
  have h0 : (0 : Fin 8) ∈ (outerSqPoly e q).vars := by
    rw [mem_vars_iff_mem_support]
    exact ⟨_, mem_support_iff.mpr h, by rwa [Multiaffine.squarefreeExponent_support]⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename (outerSqEmb e) q h0)
  revert hi
  cases e <;> fin_cases i <;> decide

private theorem sqt_leaf_ne_zero {k : CACKind K} (hk : k.Valid) {u v w z : K}
    (hM : u * z - v * w ≠ 0) (h2 : (2 : K) ≠ 0) : mobPull4 k.poly u v w z ≠ 0 := by
  intro h
  have e := mobPull4_mobPull4_inv_any (cacNormalForm_degreeOf (cacNormalForm_poly hk)) u v w z
  have h0 : mobPull4 (0 : MvPolynomial (Fin 4) K) z (-v) (-w) u = 0 := by
    simp [mobPull4, quadPull]
  rw [h, h0] at e
  rcases mul_eq_zero.1 e.symm with h3 | h3
  · exact hM (pow_eq_zero_iff (by norm_num) |>.1 (C_eq_zero.1 h3))
  · exact sqt_poly_ne_zero h2 k h3

private theorem sqt_outer_ne_zero (e : Bool) {q : MvPolynomial (Fin 4) K} (hq : q ≠ 0) :
    outerSqPoly e q ≠ 0 := by
  intro h
  apply hq
  apply rename_injective _ (sqt_emb_injective e)
  rw [map_zero]
  exact h

private theorem sqt_cond_rename (s e : Bool) (k : CACKind K) (κ u v w z : K) :
    cond s (rename (Symmetry.gen 2) (C κ * outerSqPoly e (mobPull4 k.poly u v w z)))
        (C κ * outerSqPoly e (mobPull4 k.poly u v w z)) =
      C κ * outerSqPoly (xor s e) (mobPull4 (cond s k.swap k).poly u v w z) := by
  cases s
  · simp
  · simp [rename_rho_outerSqPoly, quadSwap12_mobPull4, quadSwap12_poly]

private theorem sqt_kind_cond (s e : Bool) (k : CACKind K) :
    cond (xor s e) (cond s k.swap k).swap (cond s k.swap k) = cond e k.swap k := by
  cases s <;> cases e <;> simp [swap_swap]

private theorem sqt_twistJ_mem {x J : Fin 5 × Bool × K × K × Bool} (h : x = J ∨ x = twistJ J) :
    twistJ x = J ∨ twistJ x = twistJ J := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (twistJ_twistJ _)

private theorem sqt_cube_affine (e : Bool) (k : CACKind K) (u v w z : K) {α : K} (hα : α ≠ 0)
    (β δ : K) :
    sqInvCube e k (u * α, u * β + v * δ, w * α, w * β + z * δ) = sqInvCube e k (u, v, w, z) := by
  unfold sqInvCube
  exact sqInv_affine _ u v w z hα β δ

/-- The leaf part of twist closure: sign → criterion → twisted leaf. -/
private theorem sqt_core [CharZero K] {k : CACKind K} (hk : k.Valid) (e : Bool) {u v w z c : K}
    (hM : u * z - v * w ≠ 0) (hc : c ≠ 0)
    (hs : SignHom (evalP (C c * outerSqPoly e (mobPull4 k.poly u v w z)))) :
    ∃ k₂ : CACKind K, k₂.Valid ∧ ∃ κ₃ : K, κ₃ ≠ 0 ∧
      outerSqPoly e (checkerQuad (mobPull4 k.poly u v w z)) =
        C κ₃ * outerSqPoly e (mobPull4 k₂.poly u v w z) ∧
      sqInvCube e k₂ (u, v, w, z) = twistJ (sqInvCube e k (u, v, w, z)) := by
  obtain ⟨ε, hε⟩ := mobPull4_neg_of_signHom hc (mobPull4_degreeOf_le _ _ _ _ _) e hs
  have hS := leafSignHom_of_neg two_ne_zero hk hM hε
  obtain ⟨k₂, hk₂, κ₃, hκ₃, he, hJ⟩ := sqInv_twist hk hM hS
  refine ⟨k₂, hk₂, κ₃, hκ₃, by rw [he, sqt_C_mul_outerSqPoly], ?_⟩
  unfold sqInvCube
  cases e
  · exact hJ
  · simp only [Bool.cond_true]
    rw [sqInv_swap, sqInv_swap, hJ, twistJ_swapInv]

/-- **Twist closure of the square representatives** (thm:sqt_closed, characteristic zero).
Project-local; forward direction only, not a classification. -/
theorem sqRep_twistClosed [CharZero K] (J : Fin 5 × Bool × K × K × Bool) :
    TwistClosed (SqRep (K := K) J) := by
  intro R P P' hR hRP hPMA hsign hP' ht
  obtain ⟨e, k, u, v, w, z, κ, hk, hM, hκ, rfl, hJ⟩ := hR
  obtain ⟨κ₁, hκ₁, s, g, hg, rfl⟩ := hRP
  rw [sqt_cond_rename] at hPMA hsign ht
  have hkey : sqInvCube (xor s e) (cond s k.swap k) (u, v, w, z) = sqInvCube e k (u, v, w, z) := by
    unfold sqInvCube
    rw [sqt_kind_cond]
  have hk₁ : (cond s k.swap k).Valid := by
    cases s
    · exact hk
    · exact CACKind.valid_swap hk
  generalize xor s e = e₁ at hPMA hsign ht hkey
  generalize cond s k.swap k = k₁ at hPMA hsign ht hkey hk₁
  have hP'eq : P' = cubePull (C κ₁ * cubePull (C κ * outerSqPoly e₁ (mobPull4 k₁.poly u v w z))
      (fun _ ↦ g)) checkerMu := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrFun (ht.trans (twist_evalP_eq_evalP_cubePull hPMA checkerboard)) x
    rw [show (checkerMu : Fin 8 → K × K × K × K) = fun k ↦ (checkerboard k, 0, 0, 1) from rfl]
    simpa only [evalP] using h1
  have hPin : C κ₁ * cubePull (C κ * outerSqPoly e₁ (mobPull4 k₁.poly u v w z)) (fun _ ↦ g) =
      C (κ₁ * κ) * cubePull (outerSqPoly e₁ (mobPull4 k₁.poly u v w z)) (fun _ ↦ g) := by
    rw [cubePull_C_mul, ← mul_assoc, ← C_mul]
  rw [hPin] at hsign hP'eq
  have hq₁ := cacNormalForm_degreeOf (cacNormalForm_poly hk₁)
  have hYMA : PolyMA (outerSqPoly e₁ (mobPull4 k₁.poly u v w z)) :=
    sqt_polyMA_outerSqPoly e₁ (mobPull4_degreeOf_le _ _ _ _ _)
  have hY0 := sqt_outer_ne_zero e₁ (sqt_leaf_ne_zero hk₁ hM two_ne_zero)
  have hcd := c_eq_zero_or_d_eq_zero_of_signHom hYMA hY0 (sqt_absent e₁ _) hg
    (mul_ne_zero hκ₁ hκ) hsign
  obtain ⟨α, β, γ, δ⟩ := g
  simp only at hcd
  rcases hcd with hγ | hδ
  · subst hγ
    have hα : α ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hδ : δ ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hP : C (κ₁ * κ) * cubePull (outerSqPoly e₁ (mobPull4 k₁.poly u v w z))
        (fun _ ↦ (α, β, 0, δ)) = C (κ₁ * κ * δ ^ 4) *
          outerSqPoly e₁ (mobPull4 k₁.poly (u * α) (u * β + v * δ) (w * α) (w * β + z * δ)) := by
      rw [cubePull_affine_outerSqPoly, mobPull4_mobPull4 hq₁, ← mul_assoc, ← C_mul]
      simp only [mul_zero, add_zero]
    rw [hP] at hsign hP'eq
    have hM₁ : u * α * (w * β + z * δ) - (u * β + v * δ) * (w * α) ≠ 0 := by
      have e1 : u * α * (w * β + z * δ) - (u * β + v * δ) * (w * α) = (u * z - v * w) * (α * δ) := by
        ring
      rw [e1]
      exact mul_ne_zero hM (mul_ne_zero hα hδ)
    have hc₂ : κ₁ * κ * δ ^ 4 ≠ 0 := mul_ne_zero (mul_ne_zero hκ₁ hκ) (pow_ne_zero 4 hδ)
    obtain ⟨k₂, hk₂, κ₃, hκ₃, hE, hJ₂⟩ := sqt_core hk₁ e₁ hM₁ hc₂ hsign
    refine ⟨C (κ₁ * κ * δ ^ 4 * κ₃) *
        outerSqPoly e₁ (mobPull4 k₂.poly (u * α) (u * β + v * δ) (w * α) (w * β + z * δ)),
      ⟨e₁, k₂, _, _, _, _, _, hk₂, hM₁, mul_ne_zero hc₂ hκ₃, rfl, ?_⟩, ?_⟩
    · rw [hJ₂, sqt_cube_affine e₁ k₁ u v w z hα β δ, hkey]
      exact sqt_twistJ_mem hJ
    · rw [hP'eq, cubePull_C_mul, cubePull_checker_outerSqPoly, hE, ← mul_assoc, ← C_mul]
      exact comOrbit_refl (by
        rw [sqt_C_mul_outerSqPoly]
        exact sqt_polyMA_outerSqPoly e₁ (sqt_mob_degreeOf _ _ _ _ _ _))
  · subst hδ
    have hβ : β ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hγ : γ ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hgm : (fun _ : Fin 8 ↦ (α, β, γ, (0 : K))) = fun k ↦
        gmul ((fun _ : Fin 8 ↦ (β, α, (0 : K), γ)) k)
          ((fun _ : Fin 8 ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) k) := by
      funext k; simp [gmul]
    have hP2 : C (κ₁ * κ) * cubePull (outerSqPoly e₁ (mobPull4 k₁.poly u v w z))
        (fun _ ↦ (α, β, γ, 0)) = C (κ₁ * κ * γ ^ 4) *
          cubePull (outerSqPoly e₁
            (mobPull4 k₁.poly (u * β) (u * α + v * γ) (w * β) (w * α + z * γ)))
            (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) := by
      rw [hgm, ← cubePull_cubePull hYMA, cubePull_affine_outerSqPoly, mobPull4_mobPull4 hq₁,
        cubePull_C_mul, ← mul_assoc, ← C_mul]
      simp only [mul_zero, add_zero]
    rw [hP2] at hsign hP'eq
    have hY2MA : PolyMA (outerSqPoly e₁
        (mobPull4 k₁.poly (u * β) (u * α + v * γ) (w * β) (w * α + z * γ))) :=
      sqt_polyMA_outerSqPoly e₁ (mobPull4_degreeOf_le _ _ _ _ _)
    have hsign' := signHom_of_cubePull_inv hY2MA _ hsign
    have hM₂ : u * β * (w * α + z * γ) - (u * α + v * γ) * (w * β) ≠ 0 := by
      have e1 : u * β * (w * α + z * γ) - (u * α + v * γ) * (w * β) = (u * z - v * w) * (β * γ) := by
        ring
      rw [e1]
      exact mul_ne_zero hM (mul_ne_zero hβ hγ)
    have hc₂ : κ₁ * κ * γ ^ 4 ≠ 0 := mul_ne_zero (mul_ne_zero hκ₁ hκ) (pow_ne_zero 4 hγ)
    obtain ⟨k₂, hk₂, κ₃, hκ₃, hE, hJ₂⟩ := sqt_core hk₁ e₁ hM₂ hc₂ hsign'
    refine ⟨C 1 *
        outerSqPoly e₁ (mobPull4 k₂.poly (u * β) (u * α + v * γ) (w * β) (w * α + z * γ)),
      ⟨e₁, k₂, _, _, _, _, _, hk₂, hM₂, one_ne_zero, rfl, ?_⟩,
      κ₁ * κ * γ ^ 4 * κ₃, mul_ne_zero hc₂ hκ₃, false, ((0 : K), (1 : K), (1 : K), (0 : K)),
      by simp [gdet], ?_⟩
    · rw [hJ₂, sqt_cube_affine e₁ k₁ u v w z hβ α γ, hkey]
      exact sqt_twistJ_mem hJ
    · rw [hP'eq, Bool.cond_false, C_1, one_mul, cubePull_C_mul,
        cubePull_checker_comm hY2MA (Or.inr ⟨rfl, rfl⟩), cubePull_checker_outerSqPoly, hE,
        cubePull_C_mul, ← mul_assoc, ← C_mul]

end Rep

/-! ## Project-local Mathlib supplement — forward invariance modulo the twist -/

section Forward

private theorem sqt_quadSwap12_C_mul (c : K) (q : MvPolynomial (Fin 4) K) :
    quadSwap12 (C c * q) = C c * quadSwap12 q := by
  simp [quadSwap12]

/-- A common orbit between two content-free square leaves (every variable occurring in the
target leaf) preserves `sqInvCube`. -/
private theorem sqt_eq_of_comOrbit {k k' : CACKind K} (hk : k.Valid) (hk' : k'.Valid)
    {u v w z u' v' w' z' κ κ' : K} (hM : u * z - v * w ≠ 0) (hM' : u' * z' - v' * w' ≠ 0)
    (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) {e e' : Bool}
    (hvars : ∀ i : Fin 4, i ∈ (mobPull4 k'.poly u' v' w' z').vars)
    (h : ComOrbit (C κ * outerSqPoly e (mobPull4 k.poly u v w z))
      (C κ' * outerSqPoly e' (mobPull4 k'.poly u' v' w' z'))) :
    sqInvCube e' k' (u', v', w', z') = sqInvCube e k (u, v, w, z) := by
  rw [sqt_C_mul_outerSqPoly, sqt_C_mul_outerSqPoly] at h
  obtain ⟨κ₁, hκ₁, s, g, hg, hE⟩ := h
  have hq'v : ∀ i, i ∈ (C κ' * mobPull4 k'.poly u' v' w' z').vars := fun i ↦ by
    rw [vars_C_mul κ' hκ']; exact hvars i
  obtain ⟨hg3, rfl, hE'⟩ := affine_of_comOrbit_outerSqPoly (κ := κ₁) (κ' := 1) hq'v one_ne_zero
    (by rw [C_1, one_mul]; exact hE)
  obtain ⟨g1, g2, g3, g4⟩ := g
  simp only at hg3 hE'
  subst hg3
  have hg' : g1 * g4 ≠ 0 := by simpa [gdet] using hg
  have hg1 : g1 ≠ 0 := left_ne_zero_of_mul hg'
  have hg4 : g4 ≠ 0 := right_ne_zero_of_mul hg'
  set k₁ := cond s k.swap k with hk₁
  have hk₁v : k₁.Valid := by
    cases s
    · exact hk
    · exact CACKind.valid_swap hk
  have hcond : cond s (quadSwap12 (C κ * mobPull4 k.poly u v w z)) (C κ * mobPull4 k.poly u v w z) =
      C κ * mobPull4 k₁.poly u v w z := by
    cases s
    · rfl
    · simp only [Bool.cond_true, hk₁, sqt_quadSwap12_C_mul, quadSwap12_mobPull4, quadSwap12_poly]
  have hq₁ := cacNormalForm_degreeOf (cacNormalForm_poly hk₁v)
  rw [hcond, mobPull4_C_mul, mobPull4_mobPull4 hq₁, C_1, one_mul] at hE'
  have hc : κ₁ * g4 ^ 4 * κ ≠ 0 := mul_ne_zero (mul_ne_zero hκ₁ (pow_ne_zero 4 hg4)) hκ
  have hE2 : mobPull4 k₁.poly (u * g1 + v * 0) (u * g2 + v * g4) (w * g1 + z * 0)
      (w * g2 + z * g4) = C (κ' / (κ₁ * g4 ^ 4 * κ)) * mobPull4 k'.poly u' v' w' z' := by
    rw [div_eq_inv_mul, C_mul, mul_assoc, hE', ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
      show (κ₁ * g4 ^ 4 * κ)⁻¹ * (κ₁ * g4 ^ 4) * κ = 1 by field_simp, C_1, one_mul]
  have key := sqInv_eq_of_mobPull4_eq hk₁v hk'
    (by intro h0; exact mul_ne_zero hM hg' (by linear_combination h0)) hM'
    (div_ne_zero hκ' hc) hE2
  simp only [mul_zero, add_zero] at key
  rw [sqInv_affine k₁ u v w z hg1] at key
  unfold sqInvCube
  rw [hk₁] at key
  cases s <;> cases e <;> simp [sqInv_swap, ← key, swapInv_swapInv]

/-- **Forward invariance under the declared relation, modulo the twist** (thm:sqt_forward,
characteristic zero): if two content-free outer square leaves
`κ · outerSqPoly e (mobPull4 k.poly M)` and `κ' · outerSqPoly e' (mobPull4 k'.poly M')` (valid
kinds, `det M, det M' ≠ 0`, `κ, κ' ≠ 0`, every variable occurring in `mobPull4 k'.poly M'`) are
`U0DeclEquiv`-equivalent, then `sqInvCube e' k' M'` is `sqInvCube e k M` or its image under
`twistJ`. Forward invariance up to the involution `twistJ` only; no completeness, no
classification, not `u = 2`, not `A`, not O2, no BHCC. Project-local. -/
theorem sqInvCube_eq_or_twistJ_of_u0DeclEquiv [CharZero K] {k k' : CACKind K} (hk : k.Valid)
    (hk' : k'.Valid) {u v w z u' v' w' z' κ κ' : K} (hM : u * z - v * w ≠ 0)
    (hM' : u' * z' - v' * w' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) {e e' : Bool}
    (hvars : ∀ i : Fin 4, i ∈ (mobPull4 k'.poly u' v' w' z').vars)
    (h : U0DeclEquiv (evalP (C κ * outerSqPoly e (mobPull4 k.poly u v w z)))
      (evalP (C κ' * outerSqPoly e' (mobPull4 k'.poly u' v' w' z')))) :
    sqInvCube e' k' (u', v', w', z') = sqInvCube e k (u, v, w, z) ∨
      sqInvCube e' k' (u', v', w', z') = twistJ (sqInvCube e k (u, v, w, z)) := by
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv (fun R hR ↦ polyMA_of_sqRep hR)
    (sqRep_twistClosed (sqInvCube e k (u, v, w, z)))
    ⟨e, k, u, v, w, z, κ, hk, hM, hκ, rfl, Or.inl rfl⟩ h
  obtain ⟨e₀, k₀, u₀, v₀, w₀, z₀, κ₀, hk₀, hM₀, hκ₀, rfl, hJ⟩ := hR
  rw [sqt_eq_of_comOrbit hk₀ hk' hM₀ hM' hκ₀ hκ' hvars hc]
  exact hJ

/-- **The orbit value** (def:sqt_orb): the pair set `{J, twistJ J}`, `J = sqInvCube e k M`, as a
`Set` (no order or decidability on `K`, no choice of a representative). Project-local. -/
def sqInvOrb (e : Bool) (k : CACKind K) (M : K × K × K × K) : Set (Fin 5 × Bool × K × K × Bool) :=
  {sqInvCube e k M, twistJ (sqInvCube e k M)}

/-- **The orbit value is a declared invariant** (cor:sqt_orb, characteristic zero), under the
hypotheses of `sqInvCube_eq_or_twistJ_of_u0DeclEquiv`. Forward invariance only; no completeness,
no classification, not O2, no BHCC. Project-local. -/
theorem sqInvOrb_eq_of_u0DeclEquiv [CharZero K] {k k' : CACKind K} (hk : k.Valid)
    (hk' : k'.Valid) {u v w z u' v' w' z' κ κ' : K} (hM : u * z - v * w ≠ 0)
    (hM' : u' * z' - v' * w' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) {e e' : Bool}
    (hvars : ∀ i : Fin 4, i ∈ (mobPull4 k'.poly u' v' w' z').vars)
    (h : U0DeclEquiv (evalP (C κ * outerSqPoly e (mobPull4 k.poly u v w z)))
      (evalP (C κ' * outerSqPoly e' (mobPull4 k'.poly u' v' w' z')))) :
    sqInvOrb e' k' (u', v', w', z') = sqInvOrb e k (u, v, w, z) := by
  unfold sqInvOrb
  rcases sqInvCube_eq_or_twistJ_of_u0DeclEquiv hk hk' hM hM' hκ hκ' hvars h with h1 | h1 <;>
    rw [h1]
  rw [twistJ_twistJ, Set.pair_comm]

end Forward

end

end IntegrableSystems.CubeType
