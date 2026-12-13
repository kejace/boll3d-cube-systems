module

public import IntegrableSystems.Classification.CubeTypeU0DeclParams
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# Parameters of the affine `U₀` family modulo the declared relation

Blueprint chapter `Classification_CubeTypeU0DeclAffine`.

* `u0AffPoly`: the affine rank-one polynomial
  `A s p q r c = s (X₀ + p X₁ + q X₂ + r X₃ + pq X₄ + pr X₅ + qr X₆ + pqr X₇) + c`;
  `polyMA_u0AffPoly`, `u0Transl_u0AffPoly`, `u0AffPoly_smul`, `cubePull_scale_u0AffPoly`,
  `rename_gen_two_u0AffPoly`, `twist_u0AffPoly`; `u0Family_affine_iff`: the affine branch of
  `U0Family` is exactly this parametrized family.
* `lowerLeft_eq_zero_of_affine`: total degree `≤ 1` at both ends forces parity-triangular slot
  data; `coeff_cubePull_u0AffPoly_tri`: five linear coefficients of such a pullback.
* `AffOrbit`, `affOrbit_of_parOrbit`, `affOrbit_of_u0DeclEquiv`: the direction triple `(p, q, r)`
  up to a global sign and the swap `p ↔ r` is a `ParOrbit` invariant, hence (infinite `K`) an
  invariant of the declared relation (necessity).
* `u0DeclEquiv_u0AffPoly_smul`, `_scale`, `_transl`, `_rho`, `_twist`: declared steps inside the
  family; `u0DeclEquiv_u0AffPoly_of_params`, `u0DeclEquiv_u0AffPoly_of_rho`: sufficiency (any
  field); `u0DeclEquiv_u0AffPoly_iff`: the iff (infinite `K`).

The iff is CONDITIONAL: it assumes each constant is removable by a common translation
(`c = 0` or coefficient sum `s (1 + p)(1 + q)(1 + r) ≠ 0`). The members with coefficient sum `0`
and `c ≠ 0` are NOT classified here (chapter remark `rem:u0da_gap`): for them only the necessity
and `u0DeclEquiv_u0AffPoly_of_rho` are proved.

Scope: the affine family only. Nothing here is a classification of the (1a) strata modulo `G`, a
statement in total degree `≥ 3`, N2/O2-complete, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the affine family -/

section AffPoly

/-- **The affine rank-one polynomial** `A s p q r c`: the coefficient of the vertex `x_J`
(`J ⊆ {1, 2, 3}`) is `s ∏_{j ∈ J} p_j` with `(p₁, p₂, p₃) = (p, q, r)`, plus the constant `c`.
Project-local (chapter `Classification_CubeTypeU0DeclAffine`). -/
def u0AffPoly (s p q r c : K) : MvPolynomial (Fin 8) K :=
  C s * (X 0 + C p * X 1 + C q * X 2 + C r * X 3 + C (p * q) * X 4 + C (p * r) * X 5 +
    C (q * r) * X 6 + C (p * q * r) * X 7) + C c

/-- The linear coefficient vector of `A s p q r c`. -/
private def uda_vec (s p q r : K) : Fin 8 → K :=
  ![s, s * p, s * q, s * r, s * (p * q), s * (p * r), s * (q * r), s * (p * q * r)]

/-- `A s p q r c` as a constant plus a linear form. -/
private theorem uda_expand (s p q r c : K) :
    u0AffPoly s p q r c = C c + ∑ i, C (uda_vec s p q r i) * X i := by
  simp only [u0AffPoly, uda_vec, Fin.sum_univ_eight, map_mul]
  simp
  ring

/-- A constant plus a linear form has total degree at most one. -/
private theorem uda_totalDegree_lin (c : K) (b : Fin 8 → K) :
    (C c + ∑ i, C (b i) * X i : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, totalDegree_X]

/-- The linear coefficients of a constant plus a linear form. -/
private theorem uda_coeff_lin (c : K) (b : Fin 8 → K) (i : Fin 8) :
    (C c + ∑ j, C (b j) * X j : MvPolynomial (Fin 8) K).coeff (Finsupp.single i 1) = b i := by
  simp [coeff_C, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
  intro h
  exact absurd h.symm (Finsupp.single_ne_zero.mpr one_ne_zero)

/-- `A s p q r c` has total degree at most one. -/
private theorem uda_totalDegree (s p q r c : K) : (u0AffPoly s p q r c).totalDegree ≤ 1 := by
  rw [uda_expand]
  exact uda_totalDegree_lin _ _

/-- The linear coefficients of `A s p q r c`. -/
private theorem uda_coeff (s p q r c : K) (i : Fin 8) :
    (u0AffPoly s p q r c).coeff (Finsupp.single i 1) = uda_vec s p q r i := by
  rw [uda_expand, uda_coeff_lin]

/-- **`A s p q r c` is multi-affine** (total degree `≤ 1`). Project-local. -/
theorem polyMA_u0AffPoly (s p q r c : K) : PolyMA (u0AffPoly s p q r c) := fun v ↦
  (degreeOf_le_totalDegree _ v).trans (uda_totalDegree s p q r c)

/-- **Common translation of the affine family** adds `t` times the coefficient sum
`s (1 + p)(1 + q)(1 + r)` to the constant. Project-local. -/
theorem u0Transl_u0AffPoly (t s p q r c : K) :
    u0Transl t (u0AffPoly s p q r c) =
      u0AffPoly s p q r (c + t * s * (1 + p) * (1 + q) * (1 + r)) := by
  simp only [u0Transl, u0AffPoly, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, map_one]
  ring

/-- **Homogeneity of the affine family**: `A (λs) p q r (λc) = λ · A s p q r c`. Project-local. -/
theorem u0AffPoly_smul (l s p q r c : K) :
    u0AffPoly (l * s) p q r (l * c) = C l * u0AffPoly s p q r c := by
  simp only [u0AffPoly, map_mul]
  ring

/-- A constant diagonal pullback `(μ, 0, 0, 1)` of a multi-affine polynomial is the substitution
`X_k ↦ μ X_k` (reproved from the private `udc_cubePull_scale`). -/
private theorem uda_cubePull_scale {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (μ : K) :
    cubePull P (fun _ ↦ (μ, 0, 0, 1)) = aeval (fun i ↦ C μ * X i) P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

/-- **Scaling pullback of the affine family**: `(μ, 0, 0, 1)` in every slot gives
`A (μ s) p q r c`. Project-local. -/
theorem cubePull_scale_u0AffPoly (μ s p q r c : K) :
    cubePull (u0AffPoly s p q r c) (fun _ ↦ (μ, 0, 0, 1)) = u0AffPoly (μ * s) p q r c := by
  rw [uda_cubePull_scale (polyMA_u0AffPoly s p q r c)]
  simp only [u0AffPoly, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq]
  ring

/-- **The reversal `ρ = Symmetry.gen 2` swaps `p` and `r`** in the affine family. Project-local. -/
theorem rename_gen_two_u0AffPoly (s p q r c : K) :
    rename (Symmetry.gen 2) (u0AffPoly s p q r c) = u0AffPoly s r q p c := by
  simp only [u0AffPoly, map_add, map_mul, rename_C, rename_X,
    show (Symmetry.gen 2 : Fin 8 → Fin 8) 0 = 0 from rfl,
    show (Symmetry.gen 2 : Fin 8 → Fin 8) 1 = 3 from rfl,
    show (Symmetry.gen 2 : Fin 8 → Fin 8) 2 = 2 from rfl,
    show (Symmetry.gen 2 : Fin 8 → Fin 8) 3 = 1 from rfl,
    show (Symmetry.gen 2 : Fin 8 → Fin 8) 4 = 6 from rfl,
    show (Symmetry.gen 2 : Fin 8 → Fin 8) 5 = 5 from rfl,
    show (Symmetry.gen 2 : Fin 8 → Fin 8) 6 = 4 from rfl,
    show (Symmetry.gen 2 : Fin 8 → Fin 8) 7 = 7 from rfl]
  ring

/-- **The checkerboard twist flips the direction triple** at `c = 0`, and the `c = 0` member is
odd. Project-local. -/
theorem twist_u0AffPoly (s p q r : K) :
    twist checkerboard (evalP (u0AffPoly s p q r 0)) = evalP (u0AffPoly s (-p) (-q) (-r) 0) ∧
      ∀ f, evalP (u0AffPoly s p q r 0) (fun j ↦ -f j) = -evalP (u0AffPoly s p q r 0) f := by
  refine ⟨?_, fun f ↦ ?_⟩
  · funext f
    simp [twist, checkerboard, evalP, u0AffPoly]
  · simp [evalP, u0AffPoly]
    ring

/-- **The affine branch of `U0Family` is the parametrized family**: `U0Family .affine R` iff
`R = A s p q r c` with `s, p, q, r ≠ 0`. Project-local; a parametrization, not a classification
modulo the declared relation. -/
theorem u0Family_affine_iff {R : MvPolynomial (Fin 8) K} :
    U0Family .affine R ↔
      ∃ s p q r c : K, s ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ R = u0AffPoly s p q r c := by
  constructor
  · rintro ⟨hd, ⟨h1, h2, h3, h0⟩, hb⟩
    set b : Fin 8 → K := fun i ↦ R.coeff (Finsupp.single i 1) with hbdef
    have hR : R = C (R.coeff 0) + ∑ i, C (b i) * X i := eq_C_add_sum_of_totalDegree_le_one hd
    have b0 := hb 0
    have b1 := hb 1
    have b2 := hb 2
    have b3 := hb 3
    have b6 := hb 6
    change b 1 * b 7 = b 4 * b 5 at h1
    change b 2 * b 7 = b 4 * b 6 at h2
    change b 3 * b 7 = b 5 * b 6 at h3
    change b 0 * b 7 = b 1 * b 6 at h0
    change b 0 ≠ 0 at b0
    change b 1 ≠ 0 at b1
    change b 2 ≠ 0 at b2
    change b 3 ≠ 0 at b3
    change b 6 ≠ 0 at b6
    have e4 : b 0 * b 4 = b 1 * b 2 :=
      mul_right_cancel₀ b6 (by linear_combination b 2 * h0 - b 0 * h2)
    have e5 : b 0 * b 5 = b 1 * b 3 :=
      mul_right_cancel₀ b6 (by linear_combination b 3 * h0 - b 0 * h3)
    have e6 : b 0 * b 6 = b 2 * b 3 := by
      have h : (b 0 * b 6 - b 2 * b 3) * b 1 ^ 2 = 0 := by
        linear_combination -(b 0 * b 1 * h0) + b 0 ^ 2 * h1 + b 0 * b 5 * e4 + b 1 * b 2 * e5
      have h' := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 b1)
      linear_combination h'
    have e7 : b 0 ^ 2 * b 7 = b 1 * b 2 * b 3 := by
      linear_combination b 0 * h0 + b 1 * e6
    refine ⟨b 0, b 1 / b 0, b 2 / b 0, b 3 / b 0, R.coeff 0, b0, div_ne_zero b1 b0,
      div_ne_zero b2 b0, div_ne_zero b3 b0, ?_⟩
    conv_lhs => rw [hR]
    rw [uda_expand]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    fin_cases i <;> simp [uda_vec] <;> field_simp
    · linear_combination e4
    · linear_combination e5
    · linear_combination e6
    · linear_combination e7
  · rintro ⟨s, p, q, r, c, hs, hp, hq, hr, rfl⟩
    refine ⟨uda_totalDegree s p q r c, ?_, fun i ↦ ?_⟩
    · simp only [RankOne, uda_coeff, uda_vec]
      simp
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · rw [uda_coeff]
      fin_cases i <;> simp [uda_vec, hs, hp, hq, hr]

end AffPoly

/-! ## Project-local Mathlib supplement — affine pullbacks are parity-triangular -/

section Tri

/-- A coefficient at a squarefree exponent of size `≥ 2` vanishes in total degree `≤ 1`. -/
private theorem uda_coeff_eq_zero_of_card {R : MvPolynomial (Fin 8) K} (hR : R.totalDegree ≤ 1)
    {T : Finset (Fin 8)} (hT : 2 ≤ T.card) : R.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  by_contra hc
  have h := le_totalDegree (mem_support_iff.mpr hc)
  have hs : (Multiaffine.squarefreeExponent T).sum (fun _ e ↦ e) = T.card := by
    rw [Finsupp.sum, Multiaffine.squarefreeExponent_support]
    simp [Multiaffine.squarefreeExponent_apply]
  omega

/-- The empty squarefree exponent is `0`. -/
private theorem uda_sqf_empty : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v
  simp [Multiaffine.squarefreeExponent_apply]

/-- The singleton exponent as a squarefree exponent. -/
private theorem uda_sqf_single (i : Fin 8) :
    Multiaffine.squarefreeExponent {i} = Finsupp.single i 1 := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases hi : i = v
  · subst hi; simp
  · simp [hi, Ne.symm hi]

/-- In total degree `≤ 1`, a sum over squarefree supports reduces to `∅` and the singletons. -/
private theorem uda_sum_sqf {P : MvPolynomial (Fin 8) K} (hP : P.totalDegree ≤ 1)
    (F : Finset (Fin 8) → K) :
    ∑ S : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S) * F S =
      P.coeff 0 * F ∅ + ∑ i, P.coeff (Finsupp.single i 1) * F {i} := by
  have hsub : insert ∅ (univ.image fun i : Fin 8 ↦ ({i} : Finset (Fin 8))) ⊆ univ :=
    subset_univ _
  rw [← sum_subset hsub, sum_insert, sum_image, uda_sqf_empty]
  · simp only [uda_sqf_single]
  · intro i _ j _ h
    exact singleton_injective h
  · simp
  · intro S _ hS
    have h2 : 2 ≤ S.card := by
      by_contra h
      have h1 : S.card ≤ 1 := by omega
      rcases Finset.card_le_one_iff_subset_singleton.mp h1 with ⟨i, hi⟩
      rcases Finset.subset_singleton_iff.mp hi with rfl | rfl
      · exact hS (mem_insert_self _ _)
      · exact hS (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
    rw [uda_coeff_eq_zero_of_card hP h2, zero_mul]

/-- **Slot elimination in total degree `≤ 1`**: for `k ∉ T` with `|T| ≥ 2`, the product of
`gdet (μ k)`, the coefficient of `X_k` and the off-slot factors vanishes. -/
private theorem uda_slot {P : MvPolynomial (Fin 8) K} (hP : P.totalDegree ≤ 1)
    {μ : Fin 8 → K × K × K × K} (hd : (cubePull P μ).totalDegree ≤ 1) {T : Finset (Fin 8)}
    {k : Fin 8} (hk : k ∉ T) (hT : 2 ≤ T.card) :
    gdet (μ k) * (P.coeff (Finsupp.single k 1) *
      ∏ j ∈ univ.erase k, (if j ∈ T then (μ j).2.2.1 else (μ j).2.2.2)) = 0 := by
  have h := coeff_cubePull_slot P μ hk
  rw [uda_coeff_eq_zero_of_card hd hT,
    uda_coeff_eq_zero_of_card hd (by rw [card_insert_of_notMem hk]; omega), mul_zero, mul_zero,
    sub_zero, sum_filter] at h
  set G : Finset (Fin 8) → K := fun S ↦ ∏ j ∈ univ.erase k, (if j ∈ S then
    (if j ∈ T then (μ j).1 else (μ j).2.1) else (if j ∈ T then (μ j).2.2.1 else (μ j).2.2.2))
    with hG
  have hs : (∑ S : Finset (Fin 8), if k ∈ S then P.coeff (Multiaffine.squarefreeExponent S) * G S
      else 0) = P.coeff (Finsupp.single k 1) * G {k} := by
    rw [sum_congr rfl fun S _ ↦ (show (if k ∈ S then P.coeff (Multiaffine.squarefreeExponent S) *
      G S else 0) = P.coeff (Multiaffine.squarefreeExponent S) * (if k ∈ S then G S else 0) by
        split_ifs <;> simp), uda_sum_sqf hP]
    simp only [notMem_empty, ↓reduceIte, mul_zero, zero_add, mem_singleton, mul_ite]
    rw [sum_ite_eq]
    simp
  have hG1 : G {k} = ∏ j ∈ univ.erase k, (if j ∈ T then (μ j).2.2.1 else (μ j).2.2.2) :=
    prod_congr rfl fun j hj ↦ by simp [mem_singleton, ne_of_mem_erase hj]
  rw [hs, hG1] at h
  exact h.symm

/-- **Affine endpoints force parity-triangular slot data**: if `P` has total degree `≤ 1` with all
linear coefficients nonzero, `A`, `B` are invertible and `cubePull P (parMu A B)` has total degree
`≤ 1`, then the lower-left entries of `A` and `B` vanish. Project-local. -/
theorem lowerLeft_eq_zero_of_affine {P : MvPolynomial (Fin 8) K} (hP : P.totalDegree ≤ 1)
    (hb : ∀ i, P.coeff (Finsupp.single i 1) ≠ 0) {A B : K × K × K × K} (hA : gdet A ≠ 0)
    (hB : gdet B ≠ 0) (hd : (cubePull P (parMu A B)).totalDegree ≤ 1) :
    A.2.2.1 = 0 ∧ B.2.2.1 = 0 := by
  have ea := uda_slot hP hd (T := {0, 4, 5, 6}) (k := 1) (by decide) (by decide)
  have eb := uda_slot hP hd (T := {1, 2, 3, 7}) (k := 0) (by decide) (by decide)
  have ec := uda_slot hP hd (T := univ.erase 1) (k := 1) (by simp) (by decide)
  rw [show univ.erase (1 : Fin 8) = {0, 2, 3, 4, 5, 6, 7} from by decide] at ea ec
  rw [show univ.erase (0 : Fin 8) = {1, 2, 3, 4, 5, 6, 7} from by decide] at eb
  obtain ⟨α, β, γ, δ⟩ := A
  obtain ⟨α', β', γ', δ'⟩ := B
  simp [parMu, hA, hB, hb] at ea eb ec
  simp only [gdet] at hA hB ⊢
  have hδ : γ = 0 → δ ≠ 0 := fun h hδ ↦ hA (by rw [h, hδ]; ring)
  have hδ' : γ' = 0 → δ' ≠ 0 := fun h hδ ↦ hB (by rw [h, hδ]; ring)
  rcases ec with h | h | h | h
  · exact ⟨h, by rcases eb with h' | h' | h' <;> [exact h'; exact absurd h' (hδ h); exact h']⟩
  · exact ⟨by rcases ea with h' | h' | h' | h' <;> first | exact h' | exact absurd h' (hδ' h), h⟩
  · exact ⟨h, by rcases eb with h' | h' | h' <;> [exact h'; exact absurd h' (hδ h); exact h']⟩
  · exact ⟨by rcases ea with h' | h' | h' | h' <;> first | exact h' | exact absurd h' (hδ' h), h⟩

/-- A linear coefficient of a cube pullback of `A s p q r c`. -/
private theorem uda_coeff_pull (s p q r c : K) (μ : Fin 8 → K × K × K × K) (i : Fin 8) :
    (cubePull (u0AffPoly s p q r c) μ).coeff (Finsupp.single i 1) =
      c * ∏ k, (if k ∈ ({i} : Finset (Fin 8)) then (μ k).2.2.1 else (μ k).2.2.2) +
      ∑ j, uda_vec s p q r j * ∏ k, (if k ∈ ({j} : Finset (Fin 8)) then
        (if k ∈ ({i} : Finset (Fin 8)) then (μ k).1 else (μ k).2.1)
        else (if k ∈ ({i} : Finset (Fin 8)) then (μ k).2.2.1 else (μ k).2.2.2)) := by
  rw [← uda_sqf_single, coeff_cubePull, uda_sum_sqf (uda_totalDegree s p q r c)]
  simp only [uda_coeff, notMem_empty, ↓reduceIte]
  congr 2
  rw [uda_expand]
  simp [coeff_C, coeff_C_mul, coeff_zero_X]

/-- **Five linear coefficients of a parity-triangular affine pullback**: with `γ = γ' = 0` and
`D = δ³δ'³`, the coefficients of `cubePull (A s p q r c) (parMu (α, β, 0, δ) (α', β', 0, δ'))`
at `X₀, …, X₄` are `sαδ'D`, `spα'δD`, `sqα'δD`, `srα'δD`, `spqαδ'D`. Project-local. -/
theorem coeff_cubePull_u0AffPoly_tri (s p q r c α β δ α' β' δ' : K) :
    (cubePull (u0AffPoly s p q r c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 0 1) = s * α * δ' * (δ ^ 3 * δ' ^ 3) ∧
      (cubePull (u0AffPoly s p q r c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 1 1) = s * p * α' * δ * (δ ^ 3 * δ' ^ 3) ∧
      (cubePull (u0AffPoly s p q r c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 2 1) = s * q * α' * δ * (δ ^ 3 * δ' ^ 3) ∧
      (cubePull (u0AffPoly s p q r c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 3 1) = s * r * α' * δ * (δ ^ 3 * δ' ^ 3) ∧
      (cubePull (u0AffPoly s p q r c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 4 1) = s * (p * q) * α * δ' * (δ ^ 3 * δ' ^ 3) := by
  simp only [uda_coeff_pull, Fin.sum_univ_eight, Fin.prod_univ_eight, uda_vec, parMu]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

end Tri

/-! ## Project-local Mathlib supplement — the direction orbit is an invariant -/

section Orbit

/-- **The direction orbit**: `(p', q', r')` is one of `(p, q, r)`, `(-p, -q, -r)`, `(r, q, p)`,
`(-r, -q, -p)`. Project-local (chapter `Classification_CubeTypeU0DeclAffine`). -/
def AffOrbit (p q r p' q' r' : K) : Prop :=
  (p' = p ∧ q' = q ∧ r' = r) ∨ (p' = -p ∧ q' = -q ∧ r' = -r) ∨ (p' = r ∧ q' = q ∧ r' = p) ∨
    (p' = -r ∧ q' = -q ∧ r' = -p)

/-- All linear coefficients of `A s p q r c` are nonzero when `s, p, q, r ≠ 0`. -/
private theorem uda_coeff_ne_zero {s p q r : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (c : K) (i : Fin 8) : (u0AffPoly s p q r c).coeff (Finsupp.single i 1) ≠ 0 := by
  rw [uda_coeff]
  fin_cases i <;> simp [uda_vec, hs, hp, hq, hr]

/-- The core of the `ParOrbit` invariant, for a fixed source `A s p q r c`. -/
private theorem uda_par_core {s p q r c s' p' q' r' c' κ : K} {A B : K × K × K × K}
    (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs' : s' ≠ 0) (hκ : κ ≠ 0)
    (hA : gdet A ≠ 0) (hB : gdet B ≠ 0)
    (h : u0AffPoly s' p' q' r' c' = C κ * cubePull (u0AffPoly s p q r c) (parMu A B)) :
    (p' = p ∧ q' = q ∧ r' = r) ∨ (p' = -p ∧ q' = -q ∧ r' = -r) := by
  have hR : cubePull (u0AffPoly s p q r c) (parMu A B) = C κ⁻¹ * u0AffPoly s' p' q' r' c' := by
    rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  have hd : (cubePull (u0AffPoly s p q r c) (parMu A B)).totalDegree ≤ 1 := by
    rw [hR]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact uda_totalDegree _ _ _ _ _
  obtain ⟨hγ, hγ'⟩ := lowerLeft_eq_zero_of_affine (uda_totalDegree s p q r c)
    (uda_coeff_ne_zero hs hp hq hr c) hA hB hd
  obtain ⟨α, β, γ, δ⟩ := A
  obtain ⟨α', β', γ', δ'⟩ := B
  simp only at hγ hγ'
  subst hγ hγ'
  simp only [gdet, mul_zero, sub_zero] at hA hB
  have hα := left_ne_zero_of_mul hA
  have hδ := right_ne_zero_of_mul hA
  have hα' := left_ne_zero_of_mul hB
  have hδ' := right_ne_zero_of_mul hB
  obtain ⟨g0, g1, g2, g3, g4⟩ := coeff_cubePull_u0AffPoly_tri s p q r c α β δ α' β' δ'
  have t : ∀ i : Fin 8, uda_vec s' p' q' r' i = κ *
      (cubePull (u0AffPoly s p q r c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single i 1) := fun i ↦ by
    rw [← uda_coeff s' p' q' r' c', h, coeff_C_mul]
  have t0 := t 0
  have t1 := t 1
  have t2 := t 2
  have t3 := t 3
  have t4 := t 4
  rw [g0] at t0; rw [g1] at t1; rw [g2] at t2; rw [g3] at t3; rw [g4] at t4
  simp only [uda_vec, Matrix.cons_val] at t0 t1 t2 t3 t4
  have k1 : s' * (p' * (α * δ') - p * (α' * δ)) = 0 := by
    linear_combination (α * δ') * t1 - p * α' * δ * t0
  have k2 : s' * (q' * (α * δ') - q * (α' * δ)) = 0 := by
    linear_combination (α * δ') * t2 - q * α' * δ * t0
  have k3 : s' * (r' * (α * δ') - r * (α' * δ)) = 0 := by
    linear_combination (α * δ') * t3 - r * α' * δ * t0
  have k4 : s' * (p' * q' - p * q) = 0 := by
    linear_combination t4 - p * q * t0
  have m1 := (mul_eq_zero.mp k1).resolve_left hs'
  have m2 := (mul_eq_zero.mp k2).resolve_left hs'
  have m3 := (mul_eq_zero.mp k3).resolve_left hs'
  have m4 := (mul_eq_zero.mp k4).resolve_left hs'
  set u := α * δ' with hu
  set v := α' * δ with hv
  have hu0 : u ≠ 0 := mul_ne_zero hα hδ'
  have hsq : p * q * (u ^ 2 - v ^ 2) = 0 := by
    linear_combination (-u ^ 2) * m4 + q' * u * m1 + p * v * m2
  have hsq' : (u - v) * (u + v) = 0 := by
    have := (mul_eq_zero.mp hsq).resolve_left (mul_ne_zero hp hq)
    linear_combination this
  rcases mul_eq_zero.mp hsq' with e | e
  · have e' : v = u := by linear_combination -e
    rw [e'] at m1 m2 m3
    left
    refine ⟨mul_right_cancel₀ hu0 ?_, mul_right_cancel₀ hu0 ?_, mul_right_cancel₀ hu0 ?_⟩
    · linear_combination m1
    · linear_combination m2
    · linear_combination m3
  · have e' : v = -u := by linear_combination e
    rw [e'] at m1 m2 m3
    right
    refine ⟨mul_right_cancel₀ hu0 ?_, mul_right_cancel₀ hu0 ?_, mul_right_cancel₀ hu0 ?_⟩
    · linear_combination m1
    · linear_combination m2
    · linear_combination m3

/-- **The direction orbit is a `ParOrbit` invariant** of the affine family: if
`ParOrbit (A s p q r c) (A s' p' q' r' c')` with `s, p, q, r, s' ≠ 0`, then
`AffOrbit p q r p' q' r'`. Project-local; `ParOrbit` contains the declared relation. -/
theorem affOrbit_of_parOrbit {s p q r c s' p' q' r' c' : K} (hs : s ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (hs' : s' ≠ 0)
    (h : ParOrbit (u0AffPoly s p q r c) (u0AffPoly s' p' q' r' c')) : AffOrbit p q r p' q' r' := by
  obtain ⟨κ, hκ, e, A, B, hA, hB, hP'⟩ := h
  cases e
  · rcases uda_par_core hs hp hq hr hs' hκ hA hB hP' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [Bool.cond_true, rename_gen_two_u0AffPoly] at hP'
    rcases uda_par_core hs hr hq hp hs' hκ hA hB hP' with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- **The direction orbit is an invariant of the declared relation** on the affine family
(infinite `K`). Project-local; necessity only, not a classification. -/
theorem affOrbit_of_u0DeclEquiv [Infinite K] {s p q r c s' p' q' r' c' : K} (hs : s ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs' : s' ≠ 0)
    (h : U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s' p' q' r' c'))) :
    AffOrbit p q r p' q' r' :=
  affOrbit_of_parOrbit hs hp hq hr hs'
    (parOrbit_of_u0DeclEquiv (polyMA_u0AffPoly _ _ _ _ _) (polyMA_u0AffPoly _ _ _ _ _) h)

end Orbit

/-! ## Project-local Mathlib supplement — sufficiency inside the affine family -/

section Suff

/-- The slope of the affine evaluation is the constant `s p q r`. -/
private theorem uda_slope (s p q r c : K) (f : Fin 8 → K) :
    slope (evalP (u0AffPoly s p q r c)) f = s * (p * q * r) := by
  simp [slope, evalP, u0AffPoly]
  ring

/-- Every initial datum is a pole-avoiding witness for the affine family and an affine Möbius
map (`c = 0`, `a ≠ 0`): the slope is the nonzero constant `s p q r`. -/
private theorem uda_witness {s p q r : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (c : K) {a : K} (ha : a ≠ 0) : ∃ v, MobiusPoleWitness (evalP (u0AffPoly s p q r c)) a 0 v := by
  have h : ∀ f, slope (evalP (u0AffPoly s p q r c)) f ≠ 0 := fun f ↦ by
    rw [uda_slope]
    exact mul_ne_zero hs (mul_ne_zero (mul_ne_zero hp hq) hr)
  exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩,
    fun x _ ↦ by simpa using ha⟩

/-- **Affine (i)**: a common nonzero rescaling of `s` and `c` is a declared (scalar) step.
Project-local. -/
theorem u0DeclEquiv_u0AffPoly_smul {l : K} (hl : l ≠ 0) (s p q r c : K) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly (l * s) p q r (l * c))) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_u0AffPoly s p q r c),
    multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _), Or.inl ⟨l, hl, ?_⟩⟩
  funext f
  rw [u0AffPoly_smul]
  simp [evalP]

/-- **Affine (ii)**: for `s, p, q, r ≠ 0`, `s` can be rescaled alone (the constant pullback
`(μ, 0, 0, 1)`). Project-local; no `[Infinite K]` needed. -/
theorem u0DeclEquiv_u0AffPoly_scale {μ s p q r : K} (hμ : μ ≠ 0) (hs : s ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (c : K) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly (μ * s) p q r c)) := by
  have := u0DeclStep_cubePull_const (polyMA_u0AffPoly s p q r c) (g := (μ, 0, 0, 1))
    (by simpa [gdet] using hμ) (uda_witness hs hp hq hr c hμ)
  rw [cubePull_scale_u0AffPoly] at this
  exact Relation.EqvGen.rel _ _ this

/-- **Affine (iii)**: for `s, p, q, r ≠ 0`, the constant can be shifted by any multiple of the
coefficient sum `s (1 + p)(1 + q)(1 + r)` (a common translation). Project-local; no
`[Infinite K]` needed. -/
theorem u0DeclEquiv_u0AffPoly_transl {s p q r : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (c t : K) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c))
      (evalP (u0AffPoly s p q r (c + t * s * (1 + p) * (1 + q) * (1 + r)))) := by
  rw [← u0Transl_u0AffPoly, u0Transl_eq_cubePull (polyMA_u0AffPoly s p q r c)]
  exact Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const (polyMA_u0AffPoly s p q r c)
    (by simp [gdet]) (uda_witness hs hp hq hr c one_ne_zero))

/-- **Affine (iv)**: the reversal `ρ = Symmetry.gen 2` swaps `p` and `r`. Project-local. -/
theorem u0DeclEquiv_u0AffPoly_rho (s p q r c : K) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s r q p c)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_u0AffPoly s p q r c),
    multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _), Or.inr (Or.inr (Or.inl ?_))⟩
  rw [evalP_rename_gen_two, rename_gen_two_u0AffPoly]

/-- **Affine (v)**: at `c = 0` the checkerboard twist flips the direction triple. Project-local. -/
theorem u0DeclEquiv_u0AffPoly_twist (s p q r : K) :
    U0DeclEquiv (evalP (u0AffPoly s p q r 0)) (evalP (u0AffPoly s (-p) (-q) (-r) 0)) := by
  obtain ⟨h1, h2⟩ := twist_u0AffPoly s p q r
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_u0AffPoly s p q r 0),
    multiAffine_evalP (polyMA_u0AffPoly _ _ _ _ _),
    Or.inr (Or.inr (Or.inr ⟨h1.symm, -1, by norm_num, fun f ↦ by rw [h2]; ring⟩))⟩

/-- A translatable member is declared-equivalent to its `c = 0` member. -/
private theorem uda_to_zero {s p q r c : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hc : c = 0 ∨ (1 + p) * (1 + q) * (1 + r) ≠ 0) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s p q r 0)) := by
  rcases hc with rfl | h
  · exact Relation.EqvGen.refl _
  · have h' : s * ((1 + p) * (1 + q) * (1 + r)) ≠ 0 := mul_ne_zero hs h
    have := u0DeclEquiv_u0AffPoly_transl hs hp hq hr c (-c / (s * ((1 + p) * (1 + q) * (1 + r))))
    have e : c + -c / (s * ((1 + p) * (1 + q) * (1 + r))) * s * (1 + p) * (1 + q) * (1 + r) =
        0 := by
      rw [show c + -c / (s * ((1 + p) * (1 + q) * (1 + r))) * s * (1 + p) * (1 + q) * (1 + r) =
        c + -c / (s * ((1 + p) * (1 + q) * (1 + r))) * (s * ((1 + p) * (1 + q) * (1 + r))) by
          ring, div_mul_cancel₀ _ h', add_neg_cancel]
    rwa [e] at this

/-- At `c = 0`, the direction orbit relates declared-equivalent members. -/
private theorem uda_orbit_zero {s p q r p' q' r' : K} (ho : AffOrbit p q r p' q' r') :
    U0DeclEquiv (evalP (u0AffPoly s p q r 0)) (evalP (u0AffPoly s p' q' r' 0)) := by
  rcases ho with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3]
  · exact Relation.EqvGen.refl _
  · exact u0DeclEquiv_u0AffPoly_twist s p q r
  · exact u0DeclEquiv_u0AffPoly_rho s p q r 0
  · exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_u0AffPoly_rho s p q r 0)
      (u0DeclEquiv_u0AffPoly_twist s r q p)

/-- **Sufficiency of the direction orbit on the translatable part**: for `s, p, q, r, s', p', q',
r' ≠ 0`, `AffOrbit p q r p' q' r'`, and constants removable by a common translation
(`c = 0` or coefficient sum `≠ 0`, likewise for `c'`), the two members are declared-equivalent.
Project-local; any field. -/
theorem u0DeclEquiv_u0AffPoly_of_params {s p q r c s' p' q' r' c' : K} (hs : s ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (hs' : s' ≠ 0) (hp' : p' ≠ 0) (hq' : q' ≠ 0) (hr' : r' ≠ 0)
    (ho : AffOrbit p q r p' q' r') (hc : c = 0 ∨ (1 + p) * (1 + q) * (1 + r) ≠ 0)
    (hc' : c' = 0 ∨ (1 + p') * (1 + q') * (1 + r') ≠ 0) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s' p' q' r' c')) := by
  have h2 : U0DeclEquiv (evalP (u0AffPoly s p q r 0)) (evalP (u0AffPoly s' p q r 0)) := by
    have := u0DeclEquiv_u0AffPoly_scale (div_ne_zero hs' hs) hs hp hq hr 0
    rwa [div_mul_cancel₀ _ hs] at this
  exact Relation.EqvGen.trans _ _ _ (uda_to_zero hs hp hq hr hc)
    (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ (uda_orbit_zero ho)
      (Relation.EqvGen.symm _ _ (uda_to_zero hs' hp' hq' hr' hc'))))

/-- **Untranslatable members with nonzero constants**: for `s, p, q, r, s' ≠ 0` and `c, c' ≠ 0`,
`A s p q r c` is declared-equivalent to `A s' p q r c'` and to `A s' r q p c'` (no condition on
the coefficient sum). Project-local; any field. -/
theorem u0DeclEquiv_u0AffPoly_of_rho {s p q r c s' c' : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (hs' : s' ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s' p q r c')) ∧
      U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s' r q p c')) := by
  set l := c' / c with hl
  have hl0 : l ≠ 0 := div_ne_zero hc' hc
  have h1 : U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly (l * s) p q r c')) := by
    have := u0DeclEquiv_u0AffPoly_smul hl0 s p q r c
    rwa [hl, div_mul_cancel₀ _ hc] at this
  have hls : l * s ≠ 0 := mul_ne_zero hl0 hs
  have h2 : U0DeclEquiv (evalP (u0AffPoly (l * s) p q r c')) (evalP (u0AffPoly s' p q r c')) := by
    have := u0DeclEquiv_u0AffPoly_scale (div_ne_zero hs' hls) hls hp hq hr c'
    rwa [div_mul_cancel₀ _ hls] at this
  have h12 := Relation.EqvGen.trans _ _ _ h1 h2
  exact ⟨h12, Relation.EqvGen.trans _ _ _ h12 (u0DeclEquiv_u0AffPoly_rho s' p q r c')⟩

/-- **The affine iff on the translatable part** (infinite `K`): for nonzero `s, p, q, r, s', p',
q', r'` and constants removable by a common translation, `A s p q r c` and `A s' p' q' r' c'` are
declared-equivalent iff `AffOrbit p q r p' q' r'`. CONDITIONAL: the members with coefficient sum
`(1 + p)(1 + q)(1 + r) = 0` and `c ≠ 0` are not classified here (chapter remark
`rem:u0da_gap`). Project-local; not a classification of the (1a) strata. -/
theorem u0DeclEquiv_u0AffPoly_iff [Infinite K] {s p q r c s' p' q' r' c' : K} (hs : s ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs' : s' ≠ 0) (hp' : p' ≠ 0) (hq' : q' ≠ 0)
    (hr' : r' ≠ 0) (hc : c = 0 ∨ (1 + p) * (1 + q) * (1 + r) ≠ 0)
    (hc' : c' = 0 ∨ (1 + p') * (1 + q') * (1 + r') ≠ 0) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s' p' q' r' c')) ↔
      AffOrbit p q r p' q' r' :=
  ⟨affOrbit_of_u0DeclEquiv hs hp hq hr hs',
    fun ho ↦ u0DeclEquiv_u0AffPoly_of_params hs hp hq hr hs' hp' hq' hr' ho hc hc'⟩

end Suff

end

end IntegrableSystems.CubeType
