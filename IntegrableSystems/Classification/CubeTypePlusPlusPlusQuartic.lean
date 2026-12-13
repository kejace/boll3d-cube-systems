module

public import IntegrableSystems.Classification.CubeTypePlusPlusPlusEnds

/-!
# The class `(+++)`: quartic slice with nonzero diagonal, reduction to `A = D = 0`

For `Q = pppQuartic A B C D E F` with cross vanishing (`MppCrossVanish`, only `C₀ⱼ`), in
characteristic `0`:

* `crossG_homogC_vanish`: cross vanishing of `residual c` gives the vanishing of every
  *projective* cross value `crossG (homogC c) n e 0 j` over every commutative `K`-algebra (the
  base vertex may be at infinity); `homogC_pppQ4Coeff`, `pppQuartic_crossG_vanish` specialize it
  to the quartic form `pppQ4HR` over `K[X]`, and `pppQ4HR_crossG_smul` scales the coefficients;
* the probe values (ring identities over any commutative ring, the value at the lowest power of
  `X` displayed): `pppQuartic_F0_probe_one` … `_four`, `pppQuartic_J_probes_neg`, `_pos`,
  `pppQuartic_line_cert_pos`, `_neg`, `pppQuartic_D_probe_t`, `_B0`, `_BC0`, `_R`, `_F`,
  `pppQuartic_D_cert_pos`, `_neg`, `pppQuartic_ADF_probe_first`, `_line`, `_p0`, `_q0`, `_E`, `_B`;
* `pppQuartic_A_eq_zero_of_F_eq_zero`, `pppQuartic_A_eq_zero_of_cross` (`A = 0`),
  `pppQuartic_D_eq_zero_of_A_eq_zero` (`D = 0`), `pppQuartic_BCE_eq_zero_of_ADF` (the branch
  `F = 0`), and the summary `pppQuartic_cross_reduce`.

Scope: `A = 0`, `D = 0` and the branch `F = 0` only. The branch `A = D = 0`, `F ≠ 0`, the
ends, the root patterns, the `(+++)` cover, O2 and BHCC are open. Nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine IntegrableSystems.CubeType.Symmetry
open SymmetricOctic (lowerVecVal upperWeight)

/-! ## Project-local Mathlib supplement — projective cross values -/

section Projective

variable {K : Type*} [Field K]

private theorem homog_residual_eq' (c : Coefficients (Fin 8) K) :
    homog (A := K) (residual c) = homogC c := by
  funext n d
  rw [homog_residual]
  rfl

/-- **Cross vanishing gives every projective cross value** (lemma `lem:pppq_proj_probe`): over
an infinite field, if `residual c` has cross vanishing, then for every commutative `K`-algebra
`R` and all `n e : Fin 11 → R`, `crossG (homogC (algebraMap ∘ c)) n e 0 j = 0`. Project-local:
the base vertex may lie at infinity (`e k = 0`). -/
theorem crossG_homogC_vanish [Infinite K] {c : Coefficients (Fin 8) K}
    (h : MppCrossVanish (residual c)) {R : Type*} [CommRing R] [Algebra K R]
    (n e : Fin 11 → R) (j : Fin 4) :
    crossG (homogC fun S ↦ algebraMap K R (c S)) n e 0 j = 0 := by
  set N : Fin 11 → MvPolynomial (Fin 11 ⊕ Fin 11) K := fun k ↦ X (Sum.inl k)
  set Ev : Fin 11 → MvPolynomial (Fin 11 ⊕ Fin 11) K := fun k ↦ X (Sum.inr k)
  set Γ := crossG (homogC fun S ↦ MvPolynomial.C (c S)) N Ev 0 j with hΓ
  have hg : (∏ k : Fin 11, Ev k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ MvPolynomial.X_ne_zero _
  have hΓ0 : Γ = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun x hx ↦ ?_
    rw [map_prod] at hx
    have hx' : ∀ k, x (Sum.inr k) ≠ 0 := fun k ↦ by
      have := Finset.prod_ne_zero_iff.mp hx k (mem_univ _)
      simpa [Ev] using this
    rw [hΓ, crossG_map _ _ _ (fun n e ↦ homogC_map _ _ n e)]
    have e3 : (fun S ↦ (MvPolynomial.eval x) (MvPolynomial.C (c S))) = c := by
      funext S; simp
    have e1 : (fun k ↦ (MvPolynomial.eval x) (N k)) =
        fun k ↦ x (Sum.inr k) * (x (Sum.inl k) / x (Sum.inr k)) := by
      funext k
      simp [N, mul_div_cancel₀ _ (hx' k)]
    have e2 : (fun k ↦ (MvPolynomial.eval x) (Ev k)) =
        fun k ↦ x (Sum.inr k) * (1 : Fin 11 → K) k := by
      funext k
      simp [Ev]
    rw [e3, e1, e2, crossG_pair_mul _ _ (pairHomog_homogC _), ← homog_residual_eq',
      ← eval_crossPoly_eq_crossG, h, mul_zero]
  have hmap := congrArg (MvPolynomial.aeval (R := K) (S₁ := R) (Sum.elim n e)) hΓ0
  rw [map_zero, hΓ, ← AlgHom.coe_toRingHom,
    crossG_map _ _ _ (fun n e ↦ homogC_map _ _ n e)] at hmap
  simpa [N, Ev] using hmap

end Projective

/-! ## Project-local Mathlib supplement — the quartic form over a `K`-algebra -/

section Bridge

variable {K : Type*} [Field K]

private theorem q4SumOfListMul {A : Type*} [CommRing A] (L : List (Finset (Fin 8) × ℤ))
    (g : Finset (Fin 8) → A) :
    ∑ S : Finset (Fin 8), ((ofList L S : ℤ) : A) * g S = (L.map fun p ↦ (p.2 : A) * g p.1).sum := by
  induction L with
  | nil => simp [ofList]
  | cons p L ih =>
    simp only [ofList, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    rw [← ih]
    simp only [add_mul, Finset.sum_add_distrib, apply_ite (Int.cast (R := A)), Int.cast_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem q4ProdMemCompl {A : Type*} [CommRing A] (S : Finset (Fin 8)) (n e : Fin 8 → A) :
    (∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, e i = ∏ i, if i ∈ S then n i else e i := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

private theorem q4HomogC_ofList {A : Type*} [CommRing A] (L : List (Finset (Fin 8) × ℤ))
    (n e : Fin 8 → A) :
    homogC (fun S ↦ ((ofList L S : ℤ) : A)) n e =
      (L.map fun p ↦ (p.2 : A) * ∏ i, if i ∈ p.1 then n i else e i).sum := by
  simp only [homogC, q4ProdMemCompl]
  exact q4SumOfListMul L _

private theorem q4HomogC_add {A : Type*} [CommRing A] (x y : Finset (Fin 8) → A)
    (n e : Fin 8 → A) :
    homogC (fun S ↦ x S + y S) n e = homogC x n e + homogC y n e := by
  simp only [homogC, add_mul, Finset.sum_add_distrib]

private theorem q4HomogC_mul_left {A : Type*} [CommRing A] (u : A) (x : Finset (Fin 8) → A)
    (n e : Fin 8 → A) :
    homogC (fun S ↦ u * x S) n e = u * homogC x n e := by
  simp only [homogC, Finset.mul_sum, mul_assoc]

/-- **The homogenized quartic over a `K`-algebra**: `homogC (ι ∘ pppQ4Coeff A … F) = pppQ4HR (ι A)
… (ι F)` for `ι = algebraMap K R`. Project-local: the ring form of `homog_pppQuartic`. -/
theorem homogC_pppQ4Coeff {R : Type*} [CommRing R] [Algebra K R] (A B C D E F : K)
    (n e : Fin 8 → R) :
    homogC (fun S ↦ algebraMap K R (pppQ4Coeff A B C D E F S)) n e =
      pppQ4HR (algebraMap K R A) (algebraMap K R B) (algebraMap K R C) (algebraMap K R D)
        (algebraMap K R E) (algebraMap K R F) n e := by
  have h1 : ∀ S, algebraMap K R (pppQ4Coeff A B C D E F S) =
      algebraMap K R A * ((ofList (pppQ4Terms 0) S : ℤ) : R) +
        algebraMap K R B * ((ofList (pppQ4Terms 1) S : ℤ) : R) +
        algebraMap K R C * ((ofList (pppQ4Terms 2) S : ℤ) : R) +
        algebraMap K R D * ((ofList (pppQ4Terms 3) S : ℤ) : R) +
        algebraMap K R E * ((ofList (pppQ4Terms 4) S : ℤ) : R) +
        algebraMap K R F * ((ofList (pppQ4Terms 5) S : ℤ) : R) := by
    intro S
    simp [pppQ4Coeff]
  rw [funext h1, q4HomogC_add, q4HomogC_add, q4HomogC_add, q4HomogC_add, q4HomogC_add,
    q4HomogC_mul_left, q4HomogC_mul_left, q4HomogC_mul_left, q4HomogC_mul_left,
    q4HomogC_mul_left, q4HomogC_mul_left, q4HomogC_ofList, q4HomogC_ofList, q4HomogC_ofList,
    q4HomogC_ofList, q4HomogC_ofList, q4HomogC_ofList]
  simp [pppQ4Terms, Fin.prod_univ_eight, pppQ4HR]
  ring

/-- **Projective probes of a quartic with cross vanishing**: over an infinite field, cross
vanishing of `pppQuartic A … F` gives `crossG (pppQ4HR (C A) … (C F)) n e 0 j = 0` in `K[X]`. -/
theorem pppQuartic_crossG_vanish [Infinite K] {A B C D E F : K}
    (h : MppCrossVanish (pppQuartic A B C D E F)) (n e : Fin 11 → Polynomial K) (j : Fin 4) :
    crossG (pppQ4HR (Polynomial.C A) (Polynomial.C B) (Polynomial.C C) (Polynomial.C D)
      (Polynomial.C E) (Polynomial.C F)) n e 0 j = 0 := by
  have hc : MppCrossVanish (residual (pppQ4Coeff A B C D E F)) := by
    rwa [show residual (pppQ4Coeff A B C D E F) = pppQuartic A B C D E F from
      funext (residual_pppQ4Coeff A B C D E F)]
  have h0 := crossG_homogC_vanish hc n e j
  rwa [show (homogC fun S ↦ algebraMap K (Polynomial K) (pppQ4Coeff A B C D E F S)) =
      pppQ4HR (Polynomial.C A) (Polynomial.C B) (Polynomial.C C) (Polynomial.C D)
        (Polynomial.C E) (Polynomial.C F) from
      funext₂ fun n e ↦ by rw [homogC_pppQ4Coeff, Polynomial.algebraMap_eq]] at h0

/-- **Pairwise homogeneity** of `pppQ4HR` (ring version). -/
theorem pairHomog_pppQ4HR {R : Type*} [CommRing R] (A B C D E F : R) :
    PairHomog (pppQ4HR A B C D E F) := by
  intro w n d
  simp only [pppQ4HR, Fin.prod_univ_eight]
  ring

/-- **Coefficient scaling of quartic probes**: if every projective cross of `(A, …, F)` vanishes
in `K[X]`, so does every projective cross of `(u A, …, u F)`. -/
theorem pppQ4HR_crossG_smul {A B C D E F : K} (u : K)
    (h : ∀ (n e : Fin 11 → Polynomial K) (j : Fin 4),
      crossG (pppQ4HR (Polynomial.C A) (Polynomial.C B) (Polynomial.C C) (Polynomial.C D)
        (Polynomial.C E) (Polynomial.C F)) n e 0 j = 0)
    (n e : Fin 11 → Polynomial K) (j : Fin 4) :
    crossG (pppQ4HR (Polynomial.C (u * A)) (Polynomial.C (u * B)) (Polynomial.C (u * C))
      (Polynomial.C (u * D)) (Polynomial.C (u * E)) (Polynomial.C (u * F))) n e 0 j = 0 := by
  rw [show pppQ4HR (Polynomial.C (u * A)) (Polynomial.C (u * B)) (Polynomial.C (u * C))
      (Polynomial.C (u * D)) (Polynomial.C (u * E)) (Polynomial.C (u * F)) =
      fun n d ↦ Polynomial.C u * pppQ4HR (Polynomial.C A) (Polynomial.C B) (Polynomial.C C)
        (Polynomial.C D) (Polynomial.C E) (Polynomial.C F) n d from
    funext₂ fun n d ↦ by simp only [pppQ4HR, map_mul]; ring,
    crossG_coeff_smul _ _ (pairHomog_pppQ4HR _ _ _ _ _ _), h, mul_zero]

/-- Reading off a coefficient: `0 = X^m (p + X T)` in `K[X]` gives `p(0) = 0`. -/
theorem probe_eval_zero {L p T : Polynomial K} {m : ℕ} (hL : L = 0)
    (hP : L = Polynomial.X ^ m * (p + Polynomial.X * T)) : p.eval 0 = 0 := by
  rw [hL, eq_comm, mul_eq_zero] at hP
  rcases hP with hP | hP
  · exact absurd hP (pow_ne_zero _ Polynomial.X_ne_zero)
  · have := congrArg (Polynomial.eval 0) hP
    simpa using this

/-- Reading off a coefficient: `0 = X^m p` in `K[X]` gives `p(0) = 0`. -/
theorem probe_eval_mono {L p : Polynomial K} {m : ℕ} (hL : L = 0)
    (hP : L = Polynomial.X ^ m * p) : p.eval 0 = 0 := by
  rw [hL, eq_comm, mul_eq_zero] at hP
  rcases hP with hP | hP
  · exact absurd hP (pow_ne_zero _ Polynomial.X_ne_zero)
  · rw [hP, Polynomial.eval_zero]

/-- Reading off a constant: `L = 0` and `L = p` give `p(0) = 0`. -/
theorem probe_eval_const {L p : Polynomial K} (hL : L = 0) (hP : L = p) : p.eval 0 = 0 := by
  rw [← hP, hL, Polynomial.eval_zero]

end Bridge

/-! ## Project-local Mathlib supplement — probe values -/

section Probes

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **F = 0 probe 1** at `n = (1;1,1,1,1;X,0,…)`, `e = (0;1,0,0,0;1,…)`: `C₀₂ = X (4 A⁴ D⁴ + X (…))`, i.e. `[X⁰] = 0`, `[X¹] = 4 A⁴ D⁴`. -/
theorem pppQuartic_F0_probe_one {R : Type*} [CommRing R] (A B C D E x : R) :
    crossG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (4 * A ^ 4 * D ^ 4 + x * (2 * x * A ^ 2 * C ^ 2 * D ^ 4 + 6 * A ^ 3 * C * D ^ 4)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * C + A, x * C + A, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![D, D, D, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A B C D E 0) (upperNG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 0) = 2 * x ^ 2 * A * C * D ^ 2 + 2 * x * A ^ 2 * D ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A B C D E 0) (upperNG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 0) = x ^ 3 * B * C ^ 2 * D - x ^ 2 * A ^ 2 * C ^ 2 + 2 * x ^ 2 * A * B * C * D + 2 * x ^ 2 * A * C ^ 2 * D - x ^ 2 * C ^ 2 * D ^ 2 - 2 * x * A ^ 3 * C + x * A ^ 2 * B * D + 2 * x * A ^ 2 * C * D + 2 * x * A * C * D ^ 2 - x * A * D ^ 2 * E - A ^ 4 + 3 * A ^ 2 * D ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A B C D E 0) (upperNG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 2) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A B C D E 0) (upperNG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) A B C D E 0) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 2) = x * A * C * D ^ 2 + 2 * A ^ 2 * D ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **F = 0 probe 2** (`D = 0`) at `P((0,1,0,1); X, X)`: `C₀₁ = X² (-A⁷ C + X (…))`. -/
theorem pppQuartic_F0_probe_two {R : Type*} [CommRing R] (A B C E x : R) :
    crossG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 0 1 =
      x ^ 2 * (-A ^ 7 * C + x * (x ^ 4 * A ^ 2 * B ^ 3 * C ^ 3 + 2 * x ^ 4 * A ^ 2 * B ^ 2 * C ^ 4 + x ^ 4 * A ^ 2 * B * C ^ 5 - x ^ 3 * A ^ 3 * B ^ 4 * C - 3 * x ^ 3 * A ^ 3 * B ^ 3 * C ^ 2 + 3 * x ^ 3 * A ^ 3 * B * C ^ 4 + x ^ 3 * A ^ 3 * C ^ 5 - 4 * x ^ 2 * A ^ 4 * B ^ 3 * C - 9 * x ^ 2 * A ^ 4 * B ^ 2 * C ^ 2 - 3 * x ^ 2 * A ^ 4 * B * C ^ 3 + x ^ 2 * A ^ 4 * C ^ 4 - 6 * x * A ^ 5 * B ^ 2 * C - 9 * x * A ^ 5 * B * C ^ 2 - 2 * x * A ^ 5 * C ^ 3 - 4 * A ^ 6 * B * C - 3 * A ^ 6 * C ^ 2)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * B + x * C + A, x * B + x * C + A, x * B + A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![0, x * C, 0, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A B C 0 E 0) (upperNG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 1 0) = x ^ 4 * A * B ^ 2 * C + x ^ 4 * A * B * C ^ 2 + 2 * x ^ 3 * A ^ 2 * B * C + x ^ 3 * A ^ 2 * C ^ 2 + x ^ 2 * A ^ 3 * C := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A B C 0 E 0) (upperNG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 0 0) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A B C 0 E 0) (upperNG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 1 1) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A B C 0 E 0) (upperNG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] 0 1) = x ^ 3 * A * B * C ^ 2 + x ^ 3 * A * C ^ 3 - x ^ 2 * A ^ 2 * B ^ 2 - 2 * x ^ 2 * A ^ 2 * B * C - 2 * x * A ^ 3 * B - 2 * x * A ^ 3 * C - A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **F = 0 probe 3** (`D = 0`) at `P((1,1,0,0); X, X)`: `C₀₁ = X² (-A⁷ E + X (…))`. -/
theorem pppQuartic_F0_probe_three {R : Type*} [CommRing R] (A B C E x : R) :
    crossG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 0 1 =
      x ^ 2 * (-A ^ 7 * E + x * (2 * x ^ 5 * A * B * C ^ 5 * E + 8 * x ^ 5 * A * C ^ 6 * E + x ^ 5 * A * B ^ 2 * C ^ 3 * E ^ 2 + 9 * x ^ 5 * A * B * C ^ 4 * E ^ 2 + 22 * x ^ 5 * A * C ^ 5 * E ^ 2 + x ^ 5 * A * C ^ 4 * E ^ 3 - x ^ 5 * A * B * C ^ 2 * E ^ 4 - 5 * x ^ 5 * A * C ^ 3 * E ^ 4 - x ^ 5 * A * C ^ 2 * E ^ 5 - 2 * x ^ 4 * A ^ 2 * B ^ 2 * C ^ 3 * E - 9 * x ^ 4 * A ^ 2 * B * C ^ 4 * E - 2 * x ^ 4 * A ^ 2 * C ^ 5 * E + 2 * x ^ 4 * A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2 + 19 * x ^ 4 * A ^ 2 * B * C ^ 3 * E ^ 2 + 52 * x ^ 4 * A ^ 2 * C ^ 4 * E ^ 2 + 3 * x ^ 4 * A ^ 2 * C ^ 3 * E ^ 3 - 2 * x ^ 4 * A ^ 2 * B * C * E ^ 4 - 11 * x ^ 4 * A ^ 2 * C ^ 2 * E ^ 4 - 2 * x ^ 4 * A ^ 2 * C * E ^ 5 - 5 * x ^ 3 * A ^ 3 * B ^ 2 * C ^ 2 * E - 35 * x ^ 3 * A ^ 3 * B * C ^ 3 * E - 53 * x ^ 3 * A ^ 3 * C ^ 4 * E + x ^ 3 * A ^ 3 * B ^ 2 * C * E ^ 2 + 10 * x ^ 3 * A ^ 3 * B * C ^ 2 * E ^ 2 + 35 * x ^ 3 * A ^ 3 * C ^ 3 * E ^ 2 + 3 * x ^ 3 * A ^ 3 * C ^ 2 * E ^ 3 - x ^ 3 * A ^ 3 * B * E ^ 4 - 7 * x ^ 3 * A ^ 3 * C * E ^ 4 - x ^ 3 * A ^ 3 * E ^ 5 - 4 * x ^ 2 * A ^ 4 * B ^ 2 * C * E - 37 * x ^ 2 * A ^ 4 * B * C ^ 2 * E - 77 * x ^ 2 * A ^ 4 * C ^ 3 * E - x ^ 2 * A ^ 4 * B * C * E ^ 2 + x ^ 2 * A ^ 4 * C ^ 2 * E ^ 2 + x ^ 2 * A ^ 4 * C * E ^ 3 - x ^ 2 * A ^ 4 * E ^ 4 - x * A ^ 5 * B ^ 2 * E - 15 * x * A ^ 5 * B * C * E - 44 * x * A ^ 5 * C ^ 2 * E - x * A ^ 5 * B * E ^ 2 - 5 * x * A ^ 5 * C * E ^ 2 - 2 * A ^ 6 * B * E - 11 * A ^ 6 * C * E - A ^ 6 * E ^ 2)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * B + 3 * x * C + A, 2 * x * C + A, x * C + A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * C + x * E, x * E, 0, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A B C 0 E 0) (upperNG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 1 0) = x ^ 5 * B * C ^ 2 * E + 4 * x ^ 5 * C ^ 3 * E + x ^ 5 * C ^ 2 * E ^ 2 + 2 * x ^ 4 * A * B * C * E + 9 * x ^ 4 * A * C ^ 2 * E + 2 * x ^ 4 * A * C * E ^ 2 + x ^ 3 * A ^ 2 * B * E + 6 * x ^ 3 * A ^ 2 * C * E + x ^ 3 * A ^ 2 * E ^ 2 + x ^ 2 * A ^ 3 * E := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A B C 0 E 0) (upperNG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 0 0) = 4 * x ^ 4 * C ^ 4 + x ^ 4 * B ^ 2 * C * E + 4 * x ^ 4 * B * C ^ 2 * E + 6 * x ^ 4 * C ^ 3 * E - 2 * x ^ 4 * C ^ 2 * E ^ 2 - x ^ 4 * C * E ^ 3 - 2 * x ^ 3 * A * B * C ^ 2 + x ^ 3 * A * B ^ 2 * E + 5 * x ^ 3 * A * B * C * E + 9 * x ^ 3 * A * C ^ 2 * E - 2 * x ^ 3 * A * C * E ^ 2 - x ^ 3 * A * E ^ 3 - 3 * x ^ 2 * A ^ 2 * B * C - 9 * x ^ 2 * A ^ 2 * C ^ 2 + x ^ 2 * A ^ 2 * B * E + 3 * x ^ 2 * A ^ 2 * C * E - x * A ^ 3 * B - 6 * x * A ^ 3 * C - A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A B C 0 E 0) (upperNG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 1 1) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A B C 0 E 0) (upperNG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) A B C 0 E 0) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1] 0 1) = 2 * x ^ 3 * A * C ^ 3 + x ^ 3 * A * B * C * E + 5 * x ^ 3 * A * C ^ 2 * E - x ^ 3 * A * C * E ^ 2 - x ^ 3 * A * E ^ 3 - 2 * x ^ 2 * A ^ 2 * B * C - 5 * x ^ 2 * A ^ 2 * C ^ 2 + 2 * x ^ 2 * A ^ 2 * C * E - x * A ^ 3 * B - 5 * x * A ^ 3 * C - A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **F = 0 probe 4** (`C = D = E = 0`) at the affine point `(1;1,1,1,1;X,X,X,0,0,0)`: `C₀₁ = X² (-6 A⁸ + X (…))`. -/
theorem pppQuartic_F0_probe_four {R : Type*} [CommRing R] (A B x : R) :
    crossG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1 =
      x ^ 2 * (-6 * A ^ 8 + x * (-x ^ 10 * A ^ 5 * B ^ 3 - 6 * x ^ 9 * A ^ 6 * B ^ 2 + 3 * x ^ 9 * A ^ 5 * B ^ 3 - 4 * x ^ 9 * A ^ 4 * B ^ 4 - 15 * x ^ 8 * A ^ 7 * B + 12 * x ^ 8 * A ^ 6 * B ^ 2 - 26 * x ^ 8 * A ^ 5 * B ^ 3 + 18 * x ^ 8 * A ^ 4 * B ^ 4 - 4 * x ^ 8 * A ^ 3 * B ^ 5 - 14 * x ^ 7 * A ^ 8 + 12 * x ^ 7 * A ^ 7 * B - 84 * x ^ 7 * A ^ 6 * B ^ 2 + 81 * x ^ 7 * A ^ 5 * B ^ 3 - 28 * x ^ 7 * A ^ 4 * B ^ 4 + 36 * x ^ 7 * A ^ 3 * B ^ 5 - 116 * x ^ 6 * A ^ 7 * B + 108 * x ^ 6 * A ^ 6 * B ^ 2 - 145 * x ^ 6 * A ^ 5 * B ^ 3 + 180 * x ^ 6 * A ^ 4 * B ^ 4 + 24 * x ^ 6 * A ^ 2 * B ^ 6 - 40 * x ^ 5 * A ^ 8 + 36 * x ^ 5 * A ^ 7 * B - 302 * x ^ 5 * A ^ 6 * B ^ 2 + 297 * x ^ 5 * A ^ 5 * B ^ 3 - 96 * x ^ 5 * A ^ 4 * B ^ 4 + 132 * x ^ 5 * A ^ 3 * B ^ 5 - 206 * x ^ 4 * A ^ 7 * B + 180 * x ^ 4 * A ^ 6 * B ^ 2 - 336 * x ^ 4 * A ^ 5 * B ^ 3 + 258 * x ^ 4 * A ^ 4 * B ^ 4 - 48 * x ^ 4 * A ^ 3 * B ^ 5 - 44 * x ^ 3 * A ^ 8 + 36 * x ^ 3 * A ^ 7 * B - 360 * x ^ 3 * A ^ 6 * B ^ 2 + 219 * x ^ 3 * A ^ 5 * B ^ 3 - 192 * x ^ 3 * A ^ 4 * B ^ 4 - 156 * x ^ 2 * A ^ 7 * B + 84 * x ^ 2 * A ^ 6 * B ^ 2 - 264 * x ^ 2 * A ^ 5 * B ^ 3 - 24 * x * A ^ 8 + 12 * x * A ^ 7 * B - 168 * x * A ^ 6 * B ^ 2 - 51 * A ^ 7 * B)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x ^ 2 * A + 2 * x * B + A, x ^ 2 * A + 2 * x * B + A, x ^ 2 * A + 2 * x * B + A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x ^ 2 * B + 2 * x * A, x ^ 2 * B + 2 * x * A, x ^ 2 * B + 2 * x * A, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A B 0 0 0 0) (upperNG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = x ^ 9 * A * B ^ 3 + 6 * x ^ 8 * A ^ 2 * B ^ 2 - 3 * x ^ 8 * A * B ^ 3 + 15 * x ^ 7 * A ^ 3 * B - 12 * x ^ 7 * A ^ 2 * B ^ 2 - 6 * x ^ 7 * B ^ 4 + 14 * x ^ 6 * A ^ 4 - 12 * x ^ 6 * A ^ 3 * B + 12 * x ^ 6 * A ^ 2 * B ^ 2 - 27 * x ^ 6 * A * B ^ 3 + 30 * x ^ 5 * A ^ 3 * B - 36 * x ^ 5 * A ^ 2 * B ^ 2 + 12 * x ^ 5 * A * B ^ 3 + 12 * x ^ 4 * A ^ 4 - 12 * x ^ 4 * A ^ 3 * B + 36 * x ^ 4 * A ^ 2 * B ^ 2 + 27 * x ^ 3 * A ^ 3 * B + 6 * x ^ 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A B 0 0 0 0) (upperNG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = -3 * x ^ 8 * A ^ 2 * B ^ 2 - 12 * x ^ 7 * A ^ 3 * B + 3 * x ^ 7 * A ^ 2 * B ^ 2 - 6 * x ^ 7 * A * B ^ 3 - 13 * x ^ 6 * A ^ 4 + 6 * x ^ 6 * A ^ 3 * B - 27 * x ^ 6 * A ^ 2 * B ^ 2 + 12 * x ^ 6 * A * B ^ 3 - 42 * x ^ 5 * A ^ 3 * B + 30 * x ^ 5 * A ^ 2 * B ^ 2 + 12 * x ^ 5 * B ^ 4 - 15 * x ^ 4 * A ^ 4 + 12 * x ^ 4 * A ^ 3 * B - 12 * x ^ 4 * A ^ 2 * B ^ 2 + 36 * x ^ 4 * A * B ^ 3 - 12 * x ^ 3 * A ^ 3 * B + 27 * x ^ 3 * A ^ 2 * B ^ 2 - 8 * x ^ 3 * A * B ^ 3 - 3 * x ^ 2 * A ^ 4 + 6 * x ^ 2 * A ^ 3 * B - 12 * x ^ 2 * A ^ 2 * B ^ 2 - 6 * x * A ^ 3 * B - A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A B 0 0 0 0) (upperNG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A B 0 0 0 0) (upperNG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) A B 0 0 0 0) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1) = -x ^ 4 * A ^ 4 - 4 * x ^ 3 * A ^ 3 * B - 2 * x ^ 2 * A ^ 4 - 4 * x ^ 2 * A ^ 2 * B ^ 2 - 4 * x * A ^ 3 * B - A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- J-probe, `D = -A`, `r = (0,0,1,0)`, `C₀₂`. -/
private theorem pppQuartic_Jneg_a {R : Type*} [CommRing R] (A B C E F x : R) :
    crossG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (-A ^ 6 * C * F + x * (-x * A ^ 6 * B ^ 2 - 2 * A ^ 7 * B - A ^ 5 * B * C * F)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * B + A, A, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![-A, 0, -A, -A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A B C (-A) E F) (upperNG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0) = -x ^ 2 * A ^ 3 * B - x * A ^ 2 * B * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A B C (-A) E F) (upperNG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0) = x * A ^ 3 * B - x * A ^ 3 * C + 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A B C (-A) E F) (upperNG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 2) = -x * A ^ 2 * B * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A B C (-A) E F) (upperNG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 2) = x * A ^ 3 * B + 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- J-probe, `D = -A`, `r = (0,0,1,0)`, `C₀₃`. -/
private theorem pppQuartic_Jneg_b {R : Type*} [CommRing R] (A B C E F x : R) :
    crossG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3 =
      x ^ 1 * (-A ^ 6 * B * F - A ^ 6 * C * F + x * (-2 * A ^ 7 * B)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * B + A, A, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![-A, 0, -A, -A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A B C (-A) E F) (upperNG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0) = -x ^ 2 * A ^ 3 * B - x * A ^ 2 * B * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A B C (-A) E F) (upperNG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0) = x * A ^ 3 * B - x * A ^ 3 * C + 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A B C (-A) E F) (upperNG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3)
      (upperDG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 3) = -A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A B C (-A) E F) (upperNG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 3)
      (upperDG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3) = 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- J-probe, `D = -A`, `B = 0`, `r = (0,0,1,1)`, `C₀₂`. -/
private theorem pppQuartic_Jneg_c {R : Type*} [CommRing R] (A C E F x : R) :
    crossG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (-4 * A ^ 6 * C * F - A ^ 6 * E * F) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![A, A, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![-A, -A, -2 * A, -2 * A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A 0 C (-A) E F) (upperNG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A 0 C (-A) E F) (upperNG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = -4 * x * A ^ 3 * C - x * A ^ 3 * E + 4 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A 0 C (-A) E F) (upperNG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = -A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A 0 C (-A) E F) (upperNG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = 4 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- J-probe, `D = -A`, `B = 0`, `r = (1,0,0,0)`, `C₀₂`. -/
private theorem pppQuartic_Jneg_d {R : Type*} [CommRing R] (A C E F x : R) :
    crossG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (4 * A ^ 8 - 5 * A ^ 6 * C * F - A ^ 6 * E * F + x * (2 * x * A ^ 6 * C ^ 2 - 5 * x * A ^ 4 * C ^ 3 * F + 6 * A ^ 7 * C - 10 * A ^ 5 * C ^ 2 * F - A ^ 5 * C * E * F)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * C + A, x * C + A, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![-A, -A, -A, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A 0 C (-A) E F) (upperNG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 0) = 2 * x ^ 2 * A ^ 3 * C - x ^ 2 * A * C ^ 2 * F + 2 * x * A ^ 4 - 2 * x * A ^ 2 * C * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A 0 C (-A) E F) (upperNG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 0) = -4 * x ^ 2 * A ^ 2 * C ^ 2 - 2 * x * A ^ 3 * C - x * A ^ 3 * E + 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A 0 C (-A) E F) (upperNG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 2) = -x * A ^ 2 * C * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A 0 C (-A) E F) (upperNG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 2) = x * A ^ 3 * C + 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- J-probe, `D = A`, `r = (0,0,1,0)`, `C₀₂`. -/
private theorem pppQuartic_Jpos_a {R : Type*} [CommRing R] (A B C E F x : R) :
    crossG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (4 * A ^ 8 - A ^ 6 * C * F + x * (x * A ^ 6 * B ^ 2 + 4 * A ^ 7 * B - A ^ 5 * B * C * F)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * B + A, A, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![A, 0, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A B C A E F) (upperNG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0) = x ^ 2 * A ^ 3 * B + 2 * x * A ^ 4 - x * A ^ 2 * B * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A B C A E F) (upperNG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0) = x * A ^ 3 * B - x * A ^ 3 * C + 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A B C A E F) (upperNG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 2) = -x * A ^ 2 * B * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A B C A E F) (upperNG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 2) = x * A ^ 3 * B + 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- J-probe, `D = A`, `r = (0,0,1,0)`, `C₀₃`. -/
private theorem pppQuartic_Jpos_b {R : Type*} [CommRing R] (A B C E F x : R) :
    crossG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3 =
      x ^ 1 * (4 * A ^ 8 - A ^ 6 * B * F - A ^ 6 * C * F + x * (2 * A ^ 7 * B)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * B + A, A, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![A, 0, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A B C A E F) (upperNG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0) = x ^ 2 * A ^ 3 * B + 2 * x * A ^ 4 - x * A ^ 2 * B * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A B C A E F) (upperNG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0) = x * A ^ 3 * B - x * A ^ 3 * C + 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A B C A E F) (upperNG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3)
      (upperDG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 3) = -A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A B C A E F) (upperNG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 3)
      (upperDG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3) = 2 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- J-probe, `D = A`, `B = 0`, `r = (1,0,1,0)`, `C₀₃`. -/
private theorem pppQuartic_Jpos_c {R : Type*} [CommRing R] (A C E F x : R) :
    crossG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3 =
      x ^ 1 * (16 * A ^ 8 - 4 * A ^ 6 * C * F - 2 * A ^ 6 * E * F + x * (6 * x ^ 2 * A ^ 5 * C ^ 3 - x ^ 2 * A ^ 3 * C ^ 4 * F + 26 * x * A ^ 6 * C ^ 2 - 6 * x * A ^ 4 * C ^ 3 * F - x * A ^ 4 * C ^ 2 * E * F + 36 * A ^ 7 * C - 9 * A ^ 5 * C ^ 2 * F - 3 * A ^ 5 * C * E * F)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * C + A, x * C + A, A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * C + 2 * A, A, 2 * A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A 0 C A E F) (upperNG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0) = 2 * x ^ 3 * A ^ 2 * C ^ 2 + 6 * x ^ 2 * A ^ 3 * C - x ^ 2 * A * C ^ 2 * F + 4 * x * A ^ 4 - 2 * x * A ^ 2 * C * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A 0 C A E F) (upperNG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 0) = -x ^ 3 * A * C ^ 3 - 2 * x ^ 2 * A ^ 2 * C ^ 2 - x ^ 2 * A ^ 2 * C * E + 3 * x * A ^ 3 * C - 2 * x * A ^ 3 * E + 4 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A 0 C A E F) (upperNG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3)
      (upperDG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 3) = -x * A ^ 2 * C * F - A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A 0 C A E F) (upperNG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 1 3)
      (upperDG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3) = 3 * x * A ^ 3 * C + 4 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Affine probe, `D = A`, `B = E = 0`, at `(0;X,0,0,0;1,…,1)`, `C₀₂`. -/
private theorem pppQuartic_Jpos_d {R : Type*} [CommRing R] (A C F x : R) :
    crossG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 3 * (8 * A ^ 7 * C + 6 * A ^ 7 * F - 8 * A ^ 5 * C ^ 2 * F + x * (-168 * x ^ 2 * A ^ 6 * C ^ 2 + 160 * x ^ 2 * A ^ 4 * C ^ 4 + 10 * x ^ 2 * A ^ 6 * C * F + 72 * x ^ 2 * A ^ 4 * C ^ 3 * F - 64 * x ^ 2 * A ^ 2 * C ^ 5 * F - 4 * x ^ 2 * A ^ 4 * C ^ 2 * F ^ 2 - 152 * x * A ^ 7 * C + 192 * x * A ^ 5 * C ^ 3 + 6 * x * A ^ 7 * F + 96 * x * A ^ 5 * C ^ 2 * F - 96 * x * A ^ 3 * C ^ 4 * F - 4 * x * A ^ 5 * C * F ^ 2 - 32 * A ^ 8 + 72 * A ^ 6 * C ^ 2 + 42 * A ^ 6 * C * F - 48 * A ^ 4 * C ^ 3 * F - A ^ 6 * F ^ 2)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * A, x * A, x * A, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![2 * x * C + A, 2 * x * C + A, 2 * x * C + A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A 0 C A 0 F) (upperNG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = 18 * x ^ 4 * A ^ 3 * C - 16 * x ^ 4 * A * C ^ 3 - x ^ 4 * A ^ 3 * F + 6 * x ^ 3 * A ^ 4 - 12 * x ^ 3 * A ^ 2 * C ^ 2 - 6 * x ^ 2 * A ^ 3 * C - 2 * x * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A 0 C A 0 F) (upperNG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = 6 * x ^ 4 * A ^ 3 * C + 2 * x ^ 3 * A ^ 4 - 12 * x ^ 3 * A ^ 2 * C ^ 2 + 8 * x ^ 3 * C ^ 3 * F - 18 * x ^ 2 * A ^ 3 * C + 12 * x ^ 2 * A * C ^ 2 * F - 6 * x * A ^ 4 + 6 * x * A ^ 2 * C * F + A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A 0 C A 0 F) (upperNG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = -2 * x ^ 2 * A ^ 3 * C - 2 * x * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A 0 C A 0 F) (upperNG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = -10 * x ^ 2 * A ^ 3 * C + 4 * x ^ 2 * A * C ^ 2 * F - 6 * x * A ^ 4 + 4 * x * A ^ 2 * C * F + A ^ 3 * F := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **Line certificate** `C₀₂(pppQuartic(A,0,A,A,0,4A))(0;1,0,0,0;2,1,1,1,1,1) = 48 A⁸` (projective form with `e = 1`). -/
theorem pppQuartic_line_cert_pos {R : Type*} [CommRing R] (A : R) :
    crossG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      48 * A ^ 8 := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![2 * A, 2 * A, A, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![5 * A, 5 * A, 3 * A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A 0 A A 0 (4*A)) (upperNG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -96 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A 0 A A 0 (4*A)) (upperNG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = 432 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A 0 A A 0 (4*A)) (upperNG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = -7 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A 0 A A 0 (4*A)) (upperNG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) A 0 A A 0 (4*A)) ![0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = 31 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **Line certificate** `C₀₂(pppQuartic(A,0,-A,A,0,-4A))(0;-1,0,0,0;2,1,1,1,1,1) = 48 A⁸`. -/
theorem pppQuartic_line_cert_neg {R : Type*} [CommRing R] (A : R) :
    crossG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      48 * A ^ 8 := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![-2 * A, -2 * A, -A, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![5 * A, 5 * A, 3 * A, A] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) (upperNG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = 96 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) (upperNG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = -432 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) (upperNG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = 7 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) (upperNG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) A 0 (-A) A 0 (-4*A)) ![0, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = -31 * A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **t-probe** on `A = 0`, `D = 1` at `n = (1;1,1,1,1;X,X,0,…)`, `e = (0;0,1,1,t;1,…)`: `C₀₃ = X⁵ (-2 (t+2) (t B + C)² Φ(t) + X (…))`. -/
theorem pppQuartic_D_probe_t {R : Type*} [CommRing R] (B C E F t x : R) :
    crossG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 0 3 =
      x ^ 5 * (-2 * B ^ 5 * F * t ^ 5 - 2 * B ^ 4 * C * F * t ^ 5 - 4 * B ^ 5 * F * t ^ 4 - 12 * B ^ 4 * C * F * t ^ 4 - 8 * B ^ 3 * C ^ 2 * F * t ^ 4 - 16 * B ^ 4 * C * F * t ^ 3 - 28 * B ^ 3 * C ^ 2 * F * t ^ 3 - 12 * B ^ 2 * C ^ 3 * F * t ^ 3 + 6 * B ^ 4 * t ^ 5 - 2 * B ^ 3 * C * t ^ 5 - 24 * B ^ 3 * C ^ 2 * F * t ^ 2 - 32 * B ^ 2 * C ^ 3 * F * t ^ 2 - 8 * B * C ^ 4 * F * t ^ 2 + 12 * B ^ 4 * t ^ 4 + 16 * B ^ 3 * C * t ^ 4 - 4 * B ^ 2 * C ^ 2 * t ^ 4 - 16 * B ^ 2 * C ^ 3 * F * t - 18 * B * C ^ 4 * F * t - 2 * C ^ 5 * F * t - 2 * B ^ 4 * t ^ 3 + 42 * B ^ 3 * C * t ^ 3 + 18 * B ^ 2 * C ^ 2 * t ^ 3 - 2 * B * C ^ 3 * t ^ 3 - 4 * B * C ^ 4 * F - 4 * C ^ 5 * F - 4 * B ^ 4 * t ^ 2 + 56 * B ^ 2 * C ^ 2 * t ^ 2 + 12 * B * C ^ 3 * t ^ 2 - 8 * B ^ 3 * C * t + 6 * B ^ 2 * C ^ 2 * t + 34 * B * C ^ 3 * t + 4 * C ^ 4 * t - 4 * B ^ 2 * C ^ 2 + 4 * B * C ^ 3 + 8 * C ^ 4 + x * (-2 * x * B ^ 4 * C ^ 2 * t ^ 5 - 6 * x * B ^ 3 * C ^ 3 * t ^ 5 - 4 * x * B ^ 4 * C ^ 2 * t ^ 4 - 16 * x * B ^ 3 * C ^ 3 * t ^ 4 - 16 * x * B ^ 2 * C ^ 4 * t ^ 4 - 8 * x * B ^ 3 * C ^ 3 * t ^ 3 - 34 * x * B ^ 2 * C ^ 4 * t ^ 3 - 14 * x * B * C ^ 5 * t ^ 3 + 4 * B ^ 4 * C * t ^ 5 - 8 * B ^ 3 * C ^ 2 * t ^ 5 - 4 * x * B ^ 2 * C ^ 4 * t ^ 2 - 28 * x * B * C ^ 5 * t ^ 2 - 4 * x * C ^ 6 * t ^ 2 + 4 * B ^ 4 * C * t ^ 4 - 4 * B ^ 3 * C ^ 2 * t ^ 4 - 20 * B ^ 2 * C ^ 3 * t ^ 4 - 8 * x * C ^ 6 * t - 8 * B ^ 4 * C * t ^ 3 + 16 * B ^ 3 * C ^ 2 * t ^ 3 - 28 * B ^ 2 * C ^ 3 * t ^ 3 - 16 * B * C ^ 4 * t ^ 3 - 16 * B ^ 3 * C ^ 2 * t ^ 2 + 20 * B ^ 2 * C ^ 3 * t ^ 2 - 28 * B * C ^ 4 * t ^ 2 - 4 * C ^ 5 * t ^ 2 - 8 * B ^ 2 * C ^ 3 * t + 8 * B * C ^ 4 * t - 8 * C ^ 5 * t)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] ℓ =
      ![2 * x * B + 2 * x * C, x * B * t + x * C, x * B * t + x * C, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] ℓ =
      ![2 * x * C + 2, x * C * t + t + 1, x * C * t + t + 1, t + 2] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 B C 1 E F) (upperNG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 1 0) = -2 * x ^ 5 * B ^ 2 * C ^ 2 * t ^ 2 - 6 * x ^ 5 * B * C ^ 3 * t ^ 2 - 4 * x ^ 5 * C ^ 4 * t + 4 * x ^ 4 * B ^ 2 * C * t ^ 2 - 8 * x ^ 4 * B * C ^ 2 * t ^ 2 - 2 * x ^ 3 * B ^ 3 * F * t ^ 2 - 2 * x ^ 3 * B ^ 2 * C * F * t ^ 2 - 4 * x ^ 4 * B ^ 2 * C * t + 4 * x ^ 4 * B * C ^ 2 * t - 4 * x ^ 4 * C ^ 3 * t - 4 * x ^ 3 * B ^ 2 * C * F * t - 4 * x ^ 3 * B * C ^ 2 * F * t - 2 * x ^ 3 * B * C ^ 2 * F - 2 * x ^ 3 * C ^ 3 * F + 6 * x ^ 3 * B ^ 2 * t ^ 2 - 2 * x ^ 3 * B * C * t ^ 2 + 8 * x ^ 3 * B * C * t - 2 * x ^ 3 * B ^ 2 + 2 * x ^ 3 * B * C + 4 * x ^ 3 * C ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 B C 1 E F) (upperNG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 0 0) = 2 * x ^ 5 * C ^ 3 * t ^ 2 - 8 * x ^ 4 * B * C ^ 3 * t ^ 2 - 4 * x ^ 4 * C ^ 4 * t ^ 2 - 4 * x ^ 4 * B * C ^ 2 * E * t ^ 2 - 4 * x ^ 4 * C ^ 4 * t - 4 * x ^ 4 * C ^ 3 * E * t + 6 * x ^ 3 * B ^ 2 * C * t ^ 2 + 6 * x ^ 4 * C ^ 2 * t ^ 2 - 12 * x ^ 3 * B * C ^ 2 * t ^ 2 - 8 * x ^ 3 * C ^ 3 * t ^ 2 - 8 * x ^ 3 * B * C * E * t ^ 2 + 4 * x ^ 4 * C ^ 2 * t - 4 * x ^ 3 * B * C ^ 2 * t - 12 * x ^ 3 * C ^ 3 * t - 4 * x ^ 3 * B * C * E * t - 8 * x ^ 3 * C ^ 2 * E * t - 2 * x ^ 3 * C ^ 3 - 4 * x ^ 3 * C ^ 2 * E + 6 * x ^ 2 * B ^ 2 * t ^ 2 + 6 * x ^ 3 * C * t ^ 2 - 4 * x ^ 2 * B * C * t ^ 2 - 4 * x ^ 2 * C ^ 2 * t ^ 2 - 4 * x ^ 2 * B * E * t ^ 2 + 4 * x ^ 2 * B ^ 2 * t + 8 * x ^ 3 * C * t - 8 * x ^ 2 * C ^ 2 * t - 4 * x ^ 2 * B * E * t - 4 * x ^ 2 * C * E * t + 2 * x ^ 3 * C - 2 * x ^ 2 * C ^ 2 - 4 * x ^ 2 * C * E + 2 * x ^ 2 * t ^ 2 + 4 * x ^ 2 * t + 2 * x ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 B C 1 E F) (upperNG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 0 3)
      (upperDG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 1 3) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 B C 1 E F) (upperNG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 1 3)
      (upperDG (pppQ4HR (R := R) 0 B C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 0, 1, 1, t, 1, 1, 1, 1, 1, 1] 0 3) = x ^ 2 * B ^ 2 * t ^ 3 + 2 * x ^ 2 * B ^ 2 * t ^ 2 + 2 * x ^ 2 * B * C * t ^ 2 + 4 * x ^ 2 * B * C * t + x ^ 2 * C ^ 2 * t + 2 * x ^ 2 * C ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Probe on `A = B = 0`, `D = 1` at `P((1,1,1,1); X, X)`: `C₀₃ = X⁵ (-48 C⁴ (4 C F - 9) + X (…))`. -/
theorem pppQuartic_D_probe_B0 {R : Type*} [CommRing R] (C E F x : R) :
    crossG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 3 =
      x ^ 5 * (-192 * C ^ 5 * F + 432 * C ^ 4 + x * (96 * x ^ 2 * C ^ 5 + 96 * x ^ 2 * C ^ 4 * E + 240 * x * C ^ 4 + 96 * C ^ 5 + 96 * x * C ^ 3 * E + 96 * C ^ 4 * E - 96 * C ^ 4 * F + 288 * C ^ 3)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![2 * x ^ 2 + 4 * x * C, 2 * x * C, 2 * x * C, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x ^ 2 + 4 * x * C + 2 * x * E + 3, 2 * x * C + x * E + 3, 2 * x * C + x * E + 3, 3] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 0 C 1 E F) (upperNG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = 8 * x ^ 6 * C ^ 3 + 8 * x ^ 6 * C ^ 2 * E + 20 * x ^ 5 * C ^ 2 + 8 * x ^ 4 * C ^ 3 + 8 * x ^ 5 * C * E + 8 * x ^ 4 * C ^ 2 * E - 8 * x ^ 4 * C ^ 2 * F - 16 * x ^ 3 * C ^ 3 * F + 24 * x ^ 4 * C + 36 * x ^ 3 * C ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 0 C 1 E F) (upperNG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = -4 * x ^ 6 * C ^ 2 - 16 * x ^ 5 * C ^ 3 - 28 * x ^ 5 * C ^ 2 * E - 64 * x ^ 4 * C ^ 3 * E + x ^ 6 * E ^ 2 - 4 * x ^ 5 * C * E ^ 2 - 48 * x ^ 4 * C ^ 2 * E ^ 2 + 2 * x ^ 5 * E ^ 3 - 8 * x ^ 4 * C * E ^ 3 - 28 * x ^ 4 * C ^ 2 - 48 * x ^ 3 * C ^ 3 + 6 * x ^ 5 * E - 4 * x ^ 4 * C * E - 132 * x ^ 3 * C ^ 2 * E + 15 * x ^ 4 * E ^ 2 - 36 * x ^ 3 * C * E ^ 2 + 9 * x ^ 4 + 24 * x ^ 3 * C - 48 * x ^ 2 * C ^ 2 + 36 * x ^ 3 * E - 36 * x ^ 2 * C * E + 27 * x ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 0 C 1 E F) (upperNG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 3)
      (upperDG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 3) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 0 C 1 E F) (upperNG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 3)
      (upperDG (pppQ4HR (R := R) 0 0 C 1 E F) ![1, 1, 1, 1, 1, x, x, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 3) = 12 * x ^ 2 * C ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Probe on `A = B = C = 0`, `D = 1` at `n = (1;1,1,1,1;X,X,X,0,0,0)`, `e = (0;1,1,1,1;1,…)`: `C₀₁ = 216 X⁹ + …`. -/
theorem pppQuartic_D_probe_BC0 {R : Type*} [CommRing R] (E F x : R) :
    crossG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1 =
      x ^ 9 * (216 + x * (-72 * x ^ 3 - 144 * x ^ 2 * E - 432 * x + 144 * E - 96 * F)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![2 * x ^ 2, 2 * x ^ 2, 2 * x ^ 2, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x ^ 2 + 2 * x * E + 3, x ^ 2 + 2 * x * E + 3, x ^ 2 + 2 * x * E + 3, 3] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 0 0 1 E F) (upperNG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -6 * x ^ 9 - 12 * x ^ 8 * E - 36 * x ^ 7 + 12 * x ^ 6 * E - 8 * x ^ 6 * F + 18 * x ^ 5 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 0 0 1 E F) (upperNG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = x ^ 9 * F + 6 * x ^ 8 * E * F + 12 * x ^ 7 * E ^ 2 * F + 8 * x ^ 6 * E ^ 3 * F - 9 * x ^ 8 - 36 * x ^ 7 * E - 36 * x ^ 6 * E ^ 2 + 9 * x ^ 7 * F + 36 * x ^ 6 * E * F + 36 * x ^ 5 * E ^ 2 * F - 33 * x ^ 6 - 48 * x ^ 5 * E + 36 * x ^ 4 * E ^ 2 + 27 * x ^ 5 * F + 54 * x ^ 4 * E * F + 9 * x ^ 4 + 108 * x ^ 3 * E + 27 * x ^ 3 * F + 81 * x ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 0 0 1 E F) (upperNG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 0 0 1 E F) (upperNG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) 0 0 0 1 E F) ![1, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1) = 12 * x ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Probe on `pppQuartic(0,1,1,F,E,F²)` (the scaled form `F · Q(0,F⁻¹,F⁻¹,1,E/F,F)`) at the affine point `(1;X,0,0,0;1,…,1)`: `C₀₁ = X (27 F⁹ (F² - 3E + 3)² + X (…))`. -/
theorem pppQuartic_D_probe_R {R : Type*} [CommRing R] (E F x : R) :
    crossG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1 =
      x ^ 1 * (27 * F ^ 13 - 162 * E * F ^ 11 + 243 * E ^ 2 * F ^ 9 + 162 * F ^ 11 - 486 * E * F ^ 9 + 243 * F ^ 9 + x * (-27 * x ^ 4 * E ^ 2 * F ^ 8 - 27 * x ^ 3 * E ^ 2 * F ^ 9 - 9 * x ^ 2 * E ^ 2 * F ^ 10 - x * E ^ 2 * F ^ 11 + 30 * x ^ 4 * E ^ 5 * F ^ 4 + 22 * x ^ 3 * E ^ 5 * F ^ 5 - 243 * x ^ 4 * E ^ 3 * F ^ 6 + 4 * x ^ 2 * E ^ 5 * F ^ 6 - 270 * x ^ 3 * E ^ 3 * F ^ 7 + 945 * x ^ 4 * E * F ^ 8 - 99 * x ^ 2 * E ^ 3 * F ^ 8 + 1188 * x ^ 3 * E * F ^ 9 - 12 * x * E ^ 3 * F ^ 9 + 558 * x ^ 2 * E * F ^ 10 + 116 * x * E * F ^ 11 + 9 * E * F ^ 12 + 534 * x ^ 4 * E ^ 4 * F ^ 4 + 775 * x ^ 3 * E ^ 4 * F ^ 5 - 3645 * x ^ 4 * E ^ 2 * F ^ 6 + 352 * x ^ 2 * E ^ 4 * F ^ 6 - 5832 * x ^ 3 * E ^ 2 * F ^ 7 + 51 * x * E ^ 4 * F ^ 7 + 3213 * x ^ 4 * F ^ 8 - 3510 * x ^ 2 * E ^ 2 * F ^ 8 + 6615 * x ^ 3 * F ^ 9 - 936 * x * E ^ 2 * F ^ 9 + 5202 * x ^ 2 * F ^ 10 - 93 * E ^ 2 * F ^ 10 + 1982 * x * F ^ 11 + 369 * F ^ 12 + 3423 * x ^ 4 * E ^ 3 * F ^ 4 + 6436 * x ^ 3 * E ^ 3 * F ^ 5 - 11664 * x ^ 4 * E * F ^ 6 + 4825 * x ^ 2 * E ^ 3 * F ^ 6 - 23490 * x ^ 3 * E * F ^ 7 + 1614 * x * E ^ 3 * F ^ 7 - 19656 * x ^ 2 * E * F ^ 8 + 198 * E ^ 3 * F ^ 8 - 8460 * x * E * F ^ 9 - 1848 * E * F ^ 10 + 8745 * x ^ 4 * E ^ 2 * F ^ 4 + 16538 * x ^ 3 * E ^ 2 * F ^ 5 + 2430 * x ^ 4 * F ^ 6 + 14369 * x ^ 2 * E ^ 2 * F ^ 6 + 7722 * x ^ 3 * F ^ 7 + 7407 * x * E ^ 2 * F ^ 7 + 9900 * x ^ 2 * F ^ 8 + 2106 * E ^ 2 * F ^ 8 + 5844 * x * F ^ 9 + 1590 * F ^ 10 + 3975 * x ^ 4 * E * F ^ 4 + 1430 * x ^ 3 * E * F ^ 5 - 8758 * x ^ 2 * E * F ^ 6 - 9816 * x * E * F ^ 7 - 3753 * E * F ^ 8 - 10875 * x ^ 4 * F ^ 4 - 17425 * x ^ 3 * F ^ 5 - 7390 * x ^ 2 * F ^ 6 + 1230 * x * F ^ 7 + 1449 * F ^ 8)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![3 * x * F + F ^ 2, 3 * x * F + F ^ 2, 3 * x * F + F ^ 2, F ^ 2] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * E + 5 * x + 3 * F, x * E + 5 * x + 3 * F, x * E + 5 * x + 3 * F, 3 * F] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 1 1 F E (F^2)) (upperNG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -27 * x ^ 4 * F ^ 5 - 27 * x ^ 3 * F ^ 6 - 9 * x ^ 2 * F ^ 7 - x * F ^ 8 + 54 * x ^ 4 * E * F ^ 3 + 36 * x ^ 3 * E * F ^ 4 + 6 * x ^ 2 * E * F ^ 5 - 27 * x ^ 4 * E ^ 2 * F + 9 * x ^ 3 * E ^ 2 * F ^ 2 + 270 * x ^ 4 * F ^ 3 + 15 * x ^ 2 * E ^ 2 * F ^ 3 + 261 * x ^ 3 * F ^ 4 + 3 * x * E ^ 2 * F ^ 4 + 57 * x ^ 2 * F ^ 5 - 9 * x * F ^ 6 - 3 * F ^ 7 - 270 * x ^ 4 * E * F - 153 * x ^ 3 * E * F ^ 2 + 69 * x ^ 2 * E * F ^ 3 + 57 * x * E * F ^ 4 + 9 * E * F ^ 5 - 675 * x ^ 4 * F - 990 * x ^ 3 * F ^ 2 - 516 * x ^ 2 * F ^ 3 - 114 * x * F ^ 4 - 9 * F ^ 5 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 1 1 F E (F^2)) (upperNG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = -6 * x ^ 4 * E ^ 3 * F - 2 * x ^ 3 * E ^ 3 * F ^ 2 + 27 * x ^ 4 * E * F ^ 3 + 18 * x ^ 3 * E * F ^ 4 + 3 * x ^ 2 * E * F ^ 5 - 63 * x ^ 4 * E ^ 2 * F - 66 * x ^ 3 * E ^ 2 * F ^ 2 + 135 * x ^ 4 * F ^ 3 - 15 * x ^ 2 * E ^ 2 * F ^ 3 + 171 * x ^ 3 * F ^ 4 + 69 * x ^ 2 * F ^ 5 + 9 * x * F ^ 6 - 180 * x ^ 4 * E * F - 267 * x ^ 3 * E * F ^ 2 - 150 * x ^ 2 * E * F ^ 3 - 27 * x * E * F ^ 4 - 75 * x ^ 4 * F + 65 * x ^ 3 * F ^ 2 + 111 * x ^ 2 * F ^ 3 + 27 * x * F ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 1 1 F E (F^2)) (upperNG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1) = 5 * x ^ 2 * E ^ 2 * F ^ 3 + 2 * x * E ^ 2 * F ^ 4 - 27 * x ^ 2 * F ^ 5 - 18 * x * F ^ 6 - 3 * F ^ 7 + 41 * x ^ 2 * E * F ^ 3 + 38 * x * E * F ^ 4 + 9 * E * F ^ 5 - x ^ 2 * F ^ 3 - 22 * x * F ^ 4 - 9 * F ^ 5 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 1 1 F E (F^2)) (upperNG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) 0 1 1 F E (F^2)) ![1, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1) = x ^ 2 * E ^ 2 * F ^ 3 - 8 * x ^ 2 * E * F ^ 3 + 16 * x ^ 2 * F ^ 3 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Probe on `pppQuartic(0,3,3,3F,F²+3,3F²)` (`3F` times the chapter's `E = (F²+3)/(3F)` form) at `(0;1,1,1,1;X,X,X,0,0,0)`: `C₀₁ = X⁶ (-8748 F⁹ (F-3)(F+3) + X (…))`. -/
theorem pppQuartic_D_probe_F {R : Type*} [CommRing R] (F x : R) :
    crossG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1 =
      x ^ 6 * (-8748 * F ^ 11 + 78732 * F ^ 9 + x * (243 * x ^ 6 * F ^ 12 + 486 * x ^ 5 * F ^ 13 + 297 * x ^ 4 * F ^ 14 + 54 * x ^ 3 * F ^ 15 - 6561 * x ^ 7 * F ^ 9 - 17496 * x ^ 6 * F ^ 10 - 14580 * x ^ 5 * F ^ 11 - 2187 * x ^ 4 * F ^ 12 + 2025 * x ^ 3 * F ^ 13 + 567 * x ^ 2 * F ^ 14 - 59049 * x ^ 7 * F ^ 7 - 275562 * x ^ 6 * F ^ 8 - 478953 * x ^ 5 * F ^ 9 - 389286 * x ^ 4 * F ^ 10 - 145071 * x ^ 3 * F ^ 11 - 17496 * x ^ 2 * F ^ 12 + 729 * x * F ^ 13 + 531441 * x ^ 7 * F ^ 5 + 1417176 * x ^ 6 * F ^ 6 + 885735 * x ^ 5 * F ^ 7 - 826686 * x ^ 4 * F ^ 8 - 1397493 * x ^ 3 * F ^ 9 - 695466 * x ^ 2 * F ^ 10 - 130491 * x * F ^ 11 - 5832 * F ^ 12 + 4782969 * x ^ 7 * F ^ 3 + 20726199 * x ^ 6 * F ^ 4 + 37732311 * x ^ 5 * F ^ 5 + 36669429 * x ^ 4 * F ^ 6 + 19663317 * x ^ 3 * F ^ 7 + 5196312 * x ^ 2 * F ^ 8 + 334611 * x * F ^ 9 - 87480 * F ^ 10 + 4782969 * x ^ 5 * F ^ 3 + 17537553 * x ^ 4 * F ^ 4 + 25509168 * x ^ 3 * F ^ 5 + 18600435 * x ^ 2 * F ^ 6 + 7026831 * x * F ^ 7 + 1259712 * F ^ 8)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x ^ 2 * F ^ 2 + 9 * x ^ 2 + 6 * x * F, x ^ 2 * F ^ 2 + 9 * x ^ 2 + 6 * x * F, x ^ 2 * F ^ 2 + 9 * x ^ 2 + 6 * x * F, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![9 * x ^ 2 + 12 * x * F + 3 * F ^ 2, 9 * x ^ 2 + 12 * x * F + 3 * F ^ 2, 9 * x ^ 2 + 12 * x * F + 3 * F ^ 2, 3 * F ^ 2] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) (upperNG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = 27 * x ^ 8 * F ^ 6 + 27 * x ^ 7 * F ^ 7 + 6 * x ^ 6 * F ^ 8 - 729 * x ^ 9 * F ^ 3 - 1215 * x ^ 8 * F ^ 4 - 567 * x ^ 7 * F ^ 5 + 27 * x ^ 5 * F ^ 7 - 6561 * x ^ 9 * F - 17496 * x ^ 8 * F ^ 2 - 18225 * x ^ 7 * F ^ 3 - 8748 * x ^ 6 * F ^ 4 - 1701 * x ^ 5 * F ^ 5 - 81 * x ^ 4 * F ^ 6 - 6561 * x ^ 7 * F - 13122 * x ^ 6 * F ^ 2 - 8748 * x ^ 5 * F ^ 3 - 2187 * x ^ 4 * F ^ 4 - 162 * x ^ 3 * F ^ 5 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) (upperNG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = 2187 * x ^ 9 * F ^ 2 + 7290 * x ^ 8 * F ^ 3 + 9963 * x ^ 7 * F ^ 4 + 7209 * x ^ 6 * F ^ 5 + 2916 * x ^ 5 * F ^ 6 + 621 * x ^ 4 * F ^ 7 + 54 * x ^ 3 * F ^ 8 - 6561 * x ^ 8 * F - 17496 * x ^ 7 * F ^ 2 - 16767 * x ^ 6 * F ^ 3 - 6318 * x ^ 5 * F ^ 4 - 81 * x ^ 4 * F ^ 5 + 486 * x ^ 3 * F ^ 6 + 81 * x ^ 2 * F ^ 7 - 6561 * x ^ 6 * F - 15309 * x ^ 5 * F ^ 2 - 12393 * x ^ 4 * F ^ 3 - 4131 * x ^ 3 * F ^ 4 - 486 * x ^ 2 * F ^ 5 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) (upperNG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) (upperNG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) 0 3 3 (3*F) (F^2+3) (3*F^2)) ![0, 1, 1, 1, 1, x, x, x, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1) = 9 * x ^ 5 * F ^ 6 + 9 * x ^ 4 * F ^ 7 + 54 * x ^ 4 * F ^ 5 + 54 * x ^ 3 * F ^ 6 - 729 * x ^ 5 * F ^ 2 - 1215 * x ^ 4 * F ^ 3 - 486 * x ^ 3 * F ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **Certificate** `C₀₂(pppQuartic(0,1,1,3,4,9))(0;1,2,1,1;1,1,1,0,0,0) = -61585920`. -/
theorem pppQuartic_D_cert_pos {R : Type*} [CommRing R] :
    crossG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      -61585920 := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![23, 23, 12, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![43, 43, 24, 18] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 1 1 3 4 9) (upperNG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -95040 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 1 1 3 4 9) (upperNG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = 181440 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 1 1 3 4 9) (upperNG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 1 1 3 4 9) (upperNG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) 0 1 1 3 4 9) ![0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = 648 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **Certificate** `C₀₂(pppQuartic(0,-1,-1,3,-4,-9))(0;-1,-2,-1,-1;1,1,1,0,0,0) = -61585920`. -/
theorem pppQuartic_D_cert_neg {R : Type*} [CommRing R] :
    crossG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      -61585920 := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![-23, -23, -12, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![43, 43, 24, 18] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) (upperNG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = 95040 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) (upperNG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = -181440 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) (upperNG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) (upperNG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) 0 (-1) (-1) 3 (-4) (-9)) ![0, -1, -2, -1, -1, 1, 1, 1, 0, 0, 0] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = -648 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Probe on `A = D = F = 0` at `(0;1+X,1,1,1;1,…,1)`: `C₀₁ = X (5832 p³ q³ (q² - p²) + X (…))` with `p = B + 2C`, `q = E + 2C` (displayed expanded). -/
theorem pppQuartic_ADF_probe_first {R : Type*} [CommRing R] (B C E x : R) :
    crossG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1 =
      x ^ 1 * (-46656 * B ^ 5 * C ^ 3 - 466560 * B ^ 4 * C ^ 4 - 1679616 * B ^ 3 * C ^ 5 - 2612736 * B ^ 2 * C ^ 6 - 1492992 * B * C ^ 7 - 69984 * B ^ 5 * C ^ 2 * E - 699840 * B ^ 4 * C ^ 3 * E - 2332800 * B ^ 3 * C ^ 4 * E - 2799360 * B ^ 2 * C ^ 5 * E + 1492992 * C ^ 7 * E - 34992 * B ^ 5 * C * E ^ 2 - 349920 * B ^ 4 * C ^ 2 * E ^ 2 - 933120 * B ^ 3 * C ^ 3 * E ^ 2 + 2799360 * B * C ^ 5 * E ^ 2 + 2612736 * C ^ 6 * E ^ 2 - 5832 * B ^ 5 * E ^ 3 - 58320 * B ^ 4 * C * E ^ 3 + 933120 * B ^ 2 * C ^ 3 * E ^ 3 + 2332800 * B * C ^ 4 * E ^ 3 + 1679616 * C ^ 5 * E ^ 3 + 58320 * B ^ 3 * C * E ^ 4 + 349920 * B ^ 2 * C ^ 2 * E ^ 4 + 699840 * B * C ^ 3 * E ^ 4 + 466560 * C ^ 4 * E ^ 4 + 5832 * B ^ 3 * E ^ 5 + 34992 * B ^ 2 * C * E ^ 5 + 69984 * B * C ^ 2 * E ^ 5 + 46656 * C ^ 3 * E ^ 5 + x * (-1152 * x ^ 4 * B ^ 5 * C ^ 3 - 11520 * x ^ 4 * B ^ 4 * C ^ 4 - 41472 * x ^ 4 * B ^ 3 * C ^ 5 - 64512 * x ^ 4 * B ^ 2 * C ^ 6 - 36864 * x ^ 4 * B * C ^ 7 - 1728 * x ^ 4 * B ^ 5 * C ^ 2 * E - 17280 * x ^ 4 * B ^ 4 * C ^ 3 * E - 57600 * x ^ 4 * B ^ 3 * C ^ 4 * E - 69120 * x ^ 4 * B ^ 2 * C ^ 5 * E + 36864 * x ^ 4 * C ^ 7 * E - 864 * x ^ 4 * B ^ 5 * C * E ^ 2 - 8640 * x ^ 4 * B ^ 4 * C ^ 2 * E ^ 2 - 23040 * x ^ 4 * B ^ 3 * C ^ 3 * E ^ 2 + 69120 * x ^ 4 * B * C ^ 5 * E ^ 2 + 64512 * x ^ 4 * C ^ 6 * E ^ 2 - 144 * x ^ 4 * B ^ 5 * E ^ 3 - 1440 * x ^ 4 * B ^ 4 * C * E ^ 3 + 23040 * x ^ 4 * B ^ 2 * C ^ 3 * E ^ 3 + 57600 * x ^ 4 * B * C ^ 4 * E ^ 3 + 41472 * x ^ 4 * C ^ 5 * E ^ 3 + 1440 * x ^ 4 * B ^ 3 * C * E ^ 4 + 8640 * x ^ 4 * B ^ 2 * C ^ 2 * E ^ 4 + 17280 * x ^ 4 * B * C ^ 3 * E ^ 4 + 11520 * x ^ 4 * C ^ 4 * E ^ 4 + 144 * x ^ 4 * B ^ 3 * E ^ 5 + 864 * x ^ 4 * B ^ 2 * C * E ^ 5 + 1728 * x ^ 4 * B * C ^ 2 * E ^ 5 + 1152 * x ^ 4 * C ^ 3 * E ^ 5 - 12672 * x ^ 3 * B ^ 5 * C ^ 3 - 126720 * x ^ 3 * B ^ 4 * C ^ 4 - 456192 * x ^ 3 * B ^ 3 * C ^ 5 - 709632 * x ^ 3 * B ^ 2 * C ^ 6 - 405504 * x ^ 3 * B * C ^ 7 - 19008 * x ^ 3 * B ^ 5 * C ^ 2 * E - 190080 * x ^ 3 * B ^ 4 * C ^ 3 * E - 633600 * x ^ 3 * B ^ 3 * C ^ 4 * E - 760320 * x ^ 3 * B ^ 2 * C ^ 5 * E + 405504 * x ^ 3 * C ^ 7 * E - 9504 * x ^ 3 * B ^ 5 * C * E ^ 2 - 95040 * x ^ 3 * B ^ 4 * C ^ 2 * E ^ 2 - 253440 * x ^ 3 * B ^ 3 * C ^ 3 * E ^ 2 + 760320 * x ^ 3 * B * C ^ 5 * E ^ 2 + 709632 * x ^ 3 * C ^ 6 * E ^ 2 - 1584 * x ^ 3 * B ^ 5 * E ^ 3 - 15840 * x ^ 3 * B ^ 4 * C * E ^ 3 + 253440 * x ^ 3 * B ^ 2 * C ^ 3 * E ^ 3 + 633600 * x ^ 3 * B * C ^ 4 * E ^ 3 + 456192 * x ^ 3 * C ^ 5 * E ^ 3 + 15840 * x ^ 3 * B ^ 3 * C * E ^ 4 + 95040 * x ^ 3 * B ^ 2 * C ^ 2 * E ^ 4 + 190080 * x ^ 3 * B * C ^ 3 * E ^ 4 + 126720 * x ^ 3 * C ^ 4 * E ^ 4 + 1584 * x ^ 3 * B ^ 3 * E ^ 5 + 9504 * x ^ 3 * B ^ 2 * C * E ^ 5 + 19008 * x ^ 3 * B * C ^ 2 * E ^ 5 + 12672 * x ^ 3 * C ^ 3 * E ^ 5 - 54432 * x ^ 2 * B ^ 5 * C ^ 3 - 544320 * x ^ 2 * B ^ 4 * C ^ 4 - 1959552 * x ^ 2 * B ^ 3 * C ^ 5 - 3048192 * x ^ 2 * B ^ 2 * C ^ 6 - 1741824 * x ^ 2 * B * C ^ 7 - 81648 * x ^ 2 * B ^ 5 * C ^ 2 * E - 816480 * x ^ 2 * B ^ 4 * C ^ 3 * E - 2721600 * x ^ 2 * B ^ 3 * C ^ 4 * E - 3265920 * x ^ 2 * B ^ 2 * C ^ 5 * E + 1741824 * x ^ 2 * C ^ 7 * E - 40824 * x ^ 2 * B ^ 5 * C * E ^ 2 - 408240 * x ^ 2 * B ^ 4 * C ^ 2 * E ^ 2 - 1088640 * x ^ 2 * B ^ 3 * C ^ 3 * E ^ 2 + 3265920 * x ^ 2 * B * C ^ 5 * E ^ 2 + 3048192 * x ^ 2 * C ^ 6 * E ^ 2 - 6804 * x ^ 2 * B ^ 5 * E ^ 3 - 68040 * x ^ 2 * B ^ 4 * C * E ^ 3 + 1088640 * x ^ 2 * B ^ 2 * C ^ 3 * E ^ 3 + 2721600 * x ^ 2 * B * C ^ 4 * E ^ 3 + 1959552 * x ^ 2 * C ^ 5 * E ^ 3 + 68040 * x ^ 2 * B ^ 3 * C * E ^ 4 + 408240 * x ^ 2 * B ^ 2 * C ^ 2 * E ^ 4 + 816480 * x ^ 2 * B * C ^ 3 * E ^ 4 + 544320 * x ^ 2 * C ^ 4 * E ^ 4 + 6804 * x ^ 2 * B ^ 3 * E ^ 5 + 40824 * x ^ 2 * B ^ 2 * C * E ^ 5 + 81648 * x ^ 2 * B * C ^ 2 * E ^ 5 + 54432 * x ^ 2 * C ^ 3 * E ^ 5 - 114048 * x * B ^ 5 * C ^ 3 - 1140480 * x * B ^ 4 * C ^ 4 - 4105728 * x * B ^ 3 * C ^ 5 - 6386688 * x * B ^ 2 * C ^ 6 - 3649536 * x * B * C ^ 7 - 171072 * x * B ^ 5 * C ^ 2 * E - 1710720 * x * B ^ 4 * C ^ 3 * E - 5702400 * x * B ^ 3 * C ^ 4 * E - 6842880 * x * B ^ 2 * C ^ 5 * E + 3649536 * x * C ^ 7 * E - 85536 * x * B ^ 5 * C * E ^ 2 - 855360 * x * B ^ 4 * C ^ 2 * E ^ 2 - 2280960 * x * B ^ 3 * C ^ 3 * E ^ 2 + 6842880 * x * B * C ^ 5 * E ^ 2 + 6386688 * x * C ^ 6 * E ^ 2 - 14256 * x * B ^ 5 * E ^ 3 - 142560 * x * B ^ 4 * C * E ^ 3 + 2280960 * x * B ^ 2 * C ^ 3 * E ^ 3 + 5702400 * x * B * C ^ 4 * E ^ 3 + 4105728 * x * C ^ 5 * E ^ 3 + 142560 * x * B ^ 3 * C * E ^ 4 + 855360 * x * B ^ 2 * C ^ 2 * E ^ 4 + 1710720 * x * B * C ^ 3 * E ^ 4 + 1140480 * x * C ^ 4 * E ^ 4 + 14256 * x * B ^ 3 * E ^ 5 + 85536 * x * B ^ 2 * C * E ^ 5 + 171072 * x * B * C ^ 2 * E ^ 5 + 114048 * x * C ^ 3 * E ^ 5 - 116640 * B ^ 5 * C ^ 3 - 1166400 * B ^ 4 * C ^ 4 - 4199040 * B ^ 3 * C ^ 5 - 6531840 * B ^ 2 * C ^ 6 - 3732480 * B * C ^ 7 - 174960 * B ^ 5 * C ^ 2 * E - 1749600 * B ^ 4 * C ^ 3 * E - 5832000 * B ^ 3 * C ^ 4 * E - 6998400 * B ^ 2 * C ^ 5 * E + 3732480 * C ^ 7 * E - 87480 * B ^ 5 * C * E ^ 2 - 874800 * B ^ 4 * C ^ 2 * E ^ 2 - 2332800 * B ^ 3 * C ^ 3 * E ^ 2 + 6998400 * B * C ^ 5 * E ^ 2 + 6531840 * C ^ 6 * E ^ 2 - 14580 * B ^ 5 * E ^ 3 - 145800 * B ^ 4 * C * E ^ 3 + 2332800 * B ^ 2 * C ^ 3 * E ^ 3 + 5832000 * B * C ^ 4 * E ^ 3 + 4199040 * C ^ 5 * E ^ 3 + 145800 * B ^ 3 * C * E ^ 4 + 874800 * B ^ 2 * C ^ 2 * E ^ 4 + 1749600 * B * C ^ 3 * E ^ 4 + 1166400 * C ^ 4 * E ^ 4 + 14580 * B ^ 3 * E ^ 5 + 87480 * B ^ 2 * C * E ^ 5 + 174960 * B * C ^ 2 * E ^ 5 + 116640 * C ^ 3 * E ^ 5)) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![4 * x * C + 2 * x * E + 6 * C + 3 * E, 4 * x * C + 2 * x * E + 6 * C + 3 * E, 4 * x * C + 2 * x * E + 6 * C + 3 * E, 6 * C + 3 * E] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * B + 2 * x * C + 3 * B + 6 * C, x * B + 2 * x * C + 3 * B + 6 * C, x * B + 2 * x * C + 3 * B + 6 * C, 3 * B + 6 * C] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 B C 0 E 0) (upperNG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -12 * x ^ 4 * B ^ 3 * C - 72 * x ^ 4 * B ^ 2 * C ^ 2 - 144 * x ^ 4 * B * C ^ 3 - 96 * x ^ 4 * C ^ 4 - 6 * x ^ 4 * B ^ 3 * E - 36 * x ^ 4 * B ^ 2 * C * E - 72 * x ^ 4 * B * C ^ 2 * E - 48 * x ^ 4 * C ^ 3 * E - 102 * x ^ 3 * B ^ 3 * C - 612 * x ^ 3 * B ^ 2 * C ^ 2 - 1128 * x ^ 3 * B * C ^ 3 - 624 * x ^ 3 * C ^ 4 - 51 * x ^ 3 * B ^ 3 * E - 306 * x ^ 3 * B ^ 2 * C * E - 468 * x ^ 3 * B * C ^ 2 * E - 120 * x ^ 3 * C ^ 3 * E + 72 * x ^ 3 * B * C * E ^ 2 + 144 * x ^ 3 * C ^ 2 * E ^ 2 + 12 * x ^ 3 * B * E ^ 3 + 24 * x ^ 3 * C * E ^ 3 - 306 * x ^ 2 * B ^ 3 * C - 1836 * x ^ 2 * B ^ 2 * C ^ 2 - 3096 * x ^ 2 * B * C ^ 3 - 1296 * x ^ 2 * C ^ 4 - 153 * x ^ 2 * B ^ 3 * E - 918 * x ^ 2 * B ^ 2 * C * E - 972 * x ^ 2 * B * C ^ 2 * E + 504 * x ^ 2 * C ^ 3 * E + 432 * x ^ 2 * B * C * E ^ 2 + 864 * x ^ 2 * C ^ 2 * E ^ 2 + 72 * x ^ 2 * B * E ^ 3 + 144 * x ^ 2 * C * E ^ 3 - 378 * x * B ^ 3 * C - 2268 * x * B ^ 2 * C ^ 2 - 3456 * x * B * C ^ 3 - 864 * x * C ^ 4 - 189 * x * B ^ 3 * E - 1134 * x * B ^ 2 * C * E - 648 * x * B * C ^ 2 * E + 1728 * x * C ^ 3 * E + 810 * x * B * C * E ^ 2 + 1620 * x * C ^ 2 * E ^ 2 + 135 * x * B * E ^ 3 + 270 * x * C * E ^ 3 - 162 * B ^ 3 * C - 972 * B ^ 2 * C ^ 2 - 1296 * B * C ^ 3 - 81 * B ^ 3 * E - 486 * B ^ 2 * C * E + 1296 * C ^ 3 * E + 486 * B * C * E ^ 2 + 972 * C ^ 2 * E ^ 2 + 81 * B * E ^ 3 + 162 * C * E ^ 3 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 B C 0 E 0) (upperNG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = -24 * x ^ 4 * B ^ 2 * C ^ 2 - 96 * x ^ 4 * B * C ^ 3 - 96 * x ^ 4 * C ^ 4 - 24 * x ^ 4 * B ^ 2 * C * E - 96 * x ^ 4 * B * C ^ 2 * E - 96 * x ^ 4 * C ^ 3 * E - 6 * x ^ 4 * B ^ 2 * E ^ 2 - 24 * x ^ 4 * B * C * E ^ 2 - 24 * x ^ 4 * C ^ 2 * E ^ 2 - 156 * x ^ 3 * B ^ 2 * C ^ 2 - 624 * x ^ 3 * B * C ^ 3 - 624 * x ^ 3 * C ^ 4 - 156 * x ^ 3 * B ^ 2 * C * E - 624 * x ^ 3 * B * C ^ 2 * E - 624 * x ^ 3 * C ^ 3 * E - 39 * x ^ 3 * B ^ 2 * E ^ 2 - 156 * x ^ 3 * B * C * E ^ 2 - 156 * x ^ 3 * C ^ 2 * E ^ 2 - 324 * x ^ 2 * B ^ 2 * C ^ 2 - 1296 * x ^ 2 * B * C ^ 3 - 1296 * x ^ 2 * C ^ 4 - 324 * x ^ 2 * B ^ 2 * C * E - 1296 * x ^ 2 * B * C ^ 2 * E - 1296 * x ^ 2 * C ^ 3 * E - 81 * x ^ 2 * B ^ 2 * E ^ 2 - 324 * x ^ 2 * B * C * E ^ 2 - 324 * x ^ 2 * C ^ 2 * E ^ 2 - 216 * x * B ^ 2 * C ^ 2 - 864 * x * B * C ^ 3 - 864 * x * C ^ 4 - 216 * x * B ^ 2 * C * E - 864 * x * B * C ^ 2 * E - 864 * x * C ^ 3 * E - 54 * x * B ^ 2 * E ^ 2 - 216 * x * B * C * E ^ 2 - 216 * x * C ^ 2 * E ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 B C 0 E 0) (upperNG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1) = -30 * x ^ 2 * B ^ 3 * C - 180 * x ^ 2 * B ^ 2 * C ^ 2 - 168 * x ^ 2 * B * C ^ 3 + 144 * x ^ 2 * C ^ 4 - 15 * x ^ 2 * B ^ 3 * E - 90 * x ^ 2 * B ^ 2 * C * E + 108 * x ^ 2 * B * C ^ 2 * E + 456 * x ^ 2 * C ^ 3 * E + 144 * x ^ 2 * B * C * E ^ 2 + 288 * x ^ 2 * C ^ 2 * E ^ 2 + 24 * x ^ 2 * B * E ^ 3 + 48 * x ^ 2 * C * E ^ 3 - 144 * x * B ^ 3 * C - 864 * x * B ^ 2 * C ^ 2 - 1008 * x * B * C ^ 3 + 288 * x * C ^ 4 - 72 * x * B ^ 3 * E - 432 * x * B ^ 2 * C * E + 216 * x * B * C ^ 2 * E + 1584 * x * C ^ 3 * E + 540 * x * B * C * E ^ 2 + 1080 * x * C ^ 2 * E ^ 2 + 90 * x * B * E ^ 3 + 180 * x * C * E ^ 3 - 162 * B ^ 3 * C - 972 * B ^ 2 * C ^ 2 - 1296 * B * C ^ 3 - 81 * B ^ 3 * E - 486 * B ^ 2 * C * E + 1296 * C ^ 3 * E + 486 * B * C * E ^ 2 + 972 * C ^ 2 * E ^ 2 + 81 * B * E ^ 3 + 162 * C * E ^ 3 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 B C 0 E 0) (upperNG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) 0 B C 0 E 0) ![0, 1 + x, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1) = 36 * x ^ 2 * B ^ 2 * C ^ 2 + 144 * x ^ 2 * B * C ^ 3 + 144 * x ^ 2 * C ^ 4 + 36 * x ^ 2 * B ^ 2 * C * E + 144 * x ^ 2 * B * C ^ 2 * E + 144 * x ^ 2 * C ^ 3 * E + 9 * x ^ 2 * B ^ 2 * E ^ 2 + 36 * x ^ 2 * B * C * E ^ 2 + 36 * x ^ 2 * C ^ 2 * E ^ 2 + 72 * x * B ^ 2 * C ^ 2 + 288 * x * B * C ^ 3 + 288 * x * C ^ 4 + 72 * x * B ^ 2 * C * E + 288 * x * B * C ^ 2 * E + 288 * x * C ^ 3 * E + 18 * x * B ^ 2 * E ^ 2 + 72 * x * B * C * E ^ 2 + 72 * x * C ^ 2 * E ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Probe on `pppQuartic(0,b,C,0,b,0)` at `(0;0,1,1,1;X,1,1,1,1,1)`: the full factored value of `C₀₂`. -/
theorem pppQuartic_ADF_probe_line {R : Type*} [CommRing R] (C b x : R) :
    crossG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      -6 * (b + 2 * C) ^ 4 * (x - 1) * ((b + C) * x + C) * ((b + 5 * C) * x + 2 * b + C) * (2 * C * (2 * b + C) * x + b ^ 2 + 2 * C ^ 2) := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * b + x * C + C, x * b + x * C + C, b + 2 * C, 3 * b + 6 * C] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![x * b + 3 * x * C + b + C, x * b + 3 * x * C + b + C, 2 * b + 4 * C, 3 * b + 6 * C] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 b C 0 b 0) (upperNG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = 2 * x ^ 3 * b ^ 4 + 18 * x ^ 3 * b ^ 3 * C + 50 * x ^ 3 * b ^ 2 * C ^ 2 + 54 * x ^ 3 * b * C ^ 3 + 20 * x ^ 3 * C ^ 4 + 4 * x ^ 2 * b ^ 4 + 22 * x ^ 2 * b ^ 3 * C + 60 * x ^ 2 * b ^ 2 * C ^ 2 + 86 * x ^ 2 * b * C ^ 3 + 44 * x ^ 2 * C ^ 4 + 8 * x * b ^ 3 * C + 30 * x * b ^ 2 * C ^ 2 + 42 * x * b * C ^ 3 + 28 * x * C ^ 4 + 4 * b ^ 2 * C ^ 2 + 10 * b * C ^ 3 + 4 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 b C 0 b 0) (upperNG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = 2 * x ^ 3 * b ^ 4 + 10 * x ^ 3 * b ^ 3 * C + 22 * x ^ 3 * b ^ 2 * C ^ 2 + 26 * x ^ 3 * b * C ^ 3 + 12 * x ^ 3 * C ^ 4 + 2 * x ^ 2 * b ^ 4 + 24 * x ^ 2 * b ^ 3 * C + 72 * x ^ 2 * b ^ 2 * C ^ 2 + 82 * x ^ 2 * b * C ^ 3 + 36 * x ^ 2 * C ^ 4 + 2 * x * b ^ 4 + 12 * x * b ^ 3 * C + 42 * x * b ^ 2 * C ^ 2 + 70 * x * b * C ^ 3 + 36 * x * C ^ 4 + 2 * b ^ 3 * C + 8 * b ^ 2 * C ^ 2 + 14 * b * C ^ 3 + 12 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 b C 0 b 0) (upperNG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = -3 * x * b ^ 4 - 33 * x * b ^ 3 * C - 126 * x * b ^ 2 * C ^ 2 - 204 * x * b * C ^ 3 - 120 * x * C ^ 4 - 6 * b ^ 4 - 39 * b ^ 3 * C - 90 * b ^ 2 * C ^ 2 - 84 * b * C ^ 3 - 24 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 b C 0 b 0) (upperNG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) 0 b C 0 b 0) ![0, 0, 1, 1, 1, x, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = -3 * x * b ^ 4 - 33 * x * b ^ 3 * C - 126 * x * b ^ 2 * C ^ 2 - 204 * x * b * C ^ 3 - 120 * x * C ^ 4 - 6 * b ^ 4 - 39 * b ^ 3 * C - 90 * b ^ 2 * C ^ 2 - 84 * b * C ^ 3 - 24 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Probe on `pppQuartic(0,-2C,C,0,E,0)` at `z₀ = (0;0,1,1,1;0,1,1,1,1,1)`: `C₀₂ = 6 C⁴ (E + 2C)⁴` (expanded). -/
theorem pppQuartic_ADF_probe_p0 {R : Type*} [CommRing R] (C E : R) :
    crossG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      96 * C ^ 8 + 192 * C ^ 7 * E + 144 * C ^ 6 * E ^ 2 + 48 * C ^ 5 * E ^ 3 + 6 * C ^ 4 * E ^ 4 := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![C, C, 2 * C + E, 6 * C + 3 * E] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![-C, -C, 0, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) (upperNG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -4 * C ^ 4 - 2 * C ^ 3 * E := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) (upperNG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = 4 * C ^ 4 + 2 * C ^ 3 * E := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) (upperNG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = -24 * C ^ 4 - 36 * C ^ 3 * E - 18 * C ^ 2 * E ^ 2 - 3 * C * E ^ 3 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) (upperNG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) 0 (-2*C) C 0 E 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Probe on `pppQuartic(0,B,C,0,-2C,0)` at `z₀`: `C₀₂ = 24 C⁴ (B + 2C)⁴` (expanded). -/
theorem pppQuartic_ADF_probe_q0 {R : Type*} [CommRing R] (B C : R) :
    crossG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      24 * B ^ 4 * C ^ 4 + 192 * B ^ 3 * C ^ 5 + 576 * B ^ 2 * C ^ 6 + 768 * B * C ^ 7 + 384 * C ^ 8 := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![C, C, 0, 0] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![B + C, B + C, 2 * B + 4 * C, 3 * B + 6 * C] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) (upperNG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -4 * B * C ^ 3 - 8 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) (upperNG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = 4 * B * C ^ 3 + 8 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) (upperNG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2)
      (upperDG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2) = -6 * B ^ 3 * C - 36 * B ^ 2 * C ^ 2 - 72 * B * C ^ 3 - 48 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) (upperNG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 2)
      (upperDG (pppQ4HR (R := R) 0 B C 0 (-2*C) 0) ![0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `C₀₁(pppQuartic(0,0,0,0,E,0))(1;2,1,1,1;1,…,1) = 43200 E⁸`. -/
theorem pppQuartic_ADF_probe_E {R : Type*} [CommRing R] (E : R) :
    crossG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1 =
      43200 * E ^ 8 := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![5 * E, 5 * E, 5 * E, 3 * E] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![4 * E, 4 * E, 4 * E, 3 * E] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 0 0 0 E 0) (upperNG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = 300 * E ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 0 0 0 E 0) (upperNG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = -480 * E ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 0 0 0 E 0) (upperNG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1) = 195 * E ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 0 0 0 E 0) (upperNG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) 0 0 0 0 E 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1) = -168 * E ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `C₀₁(pppQuartic(0,B,0,0,0,0))(1;2,1,1,1;1,…,1) = -43200 B⁸`. -/
theorem pppQuartic_ADF_probe_B {R : Type*} [CommRing R] (B : R) :
    crossG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1 =
      -43200 * B ^ 8 := by
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![5 * B, 5 * B, 5 * B, 3 * B] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4HR] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ℓ =
      ![4 * B, 4 * B, 4 * B, 3 * B] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4HR] <;> ring
  have hB0 : (pppQ4HR (R := R) 0 B 0 0 0 0) (upperNG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0)
      (upperDG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0) = -480 * B ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA1 : (pppQ4HR (R := R) 0 B 0 0 0 0) (upperNG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 0)
      (upperDG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 0) = 300 * B ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hB2 : (pppQ4HR (R := R) 0 B 0 0 0 0) (upperNG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1)
      (upperDG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1) = -168 * B ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  have hA3 : (pppQ4HR (R := R) 0 B 0 0 0 0) (upperNG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1)
      (upperDG (pppQ4HR (R := R) 0 B 0 0 0 0) ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 1) = 195 * B ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    simp [pppQ4HR] <;> ring
  rw [hB0, hA1, hB2, hA3]
  ring


set_option maxRecDepth 20000 in
/-- **J-probes on the line `D = -A`** (`lem:pppq_j_probes`): the four values `C₀ⱼ` at
`P(r; X, 0)` (`r = (0,0,1,0)` for `C₀₂`, `C₀₃`; with `B = 0`, `r = (0,0,1,1)`, `(1,0,0,0)` for `C₀₂`). -/
theorem pppQuartic_J_probes_neg {R : Type*} [CommRing R] (A B C E F x : R) :
    (crossG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (-A ^ 6 * C * F + x * (-x * A ^ 6 * B ^ 2 - 2 * A ^ 7 * B - A ^ 5 * B * C * F))) ∧
    (crossG (pppQ4HR (R := R) A B C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3 =
      x ^ 1 * (-A ^ 6 * B * F - A ^ 6 * C * F + x * (-2 * A ^ 7 * B))) ∧
    (crossG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (-4 * A ^ 6 * C * F - A ^ 6 * E * F)) ∧
    (crossG (pppQ4HR (R := R) A 0 C (-A) E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (4 * A ^ 8 - 5 * A ^ 6 * C * F - A ^ 6 * E * F + x * (2 * x * A ^ 6 * C ^ 2 - 5 * x * A ^ 4 * C ^ 3 * F + 6 * A ^ 7 * C - 10 * A ^ 5 * C ^ 2 * F - A ^ 5 * C * E * F))) :=
  ⟨pppQuartic_Jneg_a A B C E F x, pppQuartic_Jneg_b A B C E F x, pppQuartic_Jneg_c A C E F x, pppQuartic_Jneg_d A C E F x⟩

set_option maxRecDepth 20000 in
/-- **J-probes on the line `D = A`** (`lem:pppq_j_probes`): `r = (0,0,1,0)` for `C₀₂`, `C₀₃`;
with `B = 0`, `r = (1,0,1,0)` for `C₀₃`; with `B = E = 0`, the affine point `(0;X,0,0,0;1,…,1)`. -/
theorem pppQuartic_J_probes_pos {R : Type*} [CommRing R] (A B C E F x : R) :
    (crossG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 1 * (4 * A ^ 8 - A ^ 6 * C * F + x * (x * A ^ 6 * B ^ 2 + 4 * A ^ 7 * B - A ^ 5 * B * C * F))) ∧
    (crossG (pppQ4HR (R := R) A B C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3 =
      x ^ 1 * (4 * A ^ 8 - A ^ 6 * B * F - A ^ 6 * C * F + x * (2 * A ^ 7 * B))) ∧
    (crossG (pppQ4HR (R := R) A 0 C A E F) ![1, 1, 1, 1, 1, x, 0, 0, 0, 0, 0] ![0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] 0 3 =
      x ^ 1 * (16 * A ^ 8 - 4 * A ^ 6 * C * F - 2 * A ^ 6 * E * F + x * (6 * x ^ 2 * A ^ 5 * C ^ 3 - x ^ 2 * A ^ 3 * C ^ 4 * F + 26 * x * A ^ 6 * C ^ 2 - 6 * x * A ^ 4 * C ^ 3 * F - x * A ^ 4 * C ^ 2 * E * F + 36 * A ^ 7 * C - 9 * A ^ 5 * C ^ 2 * F - 3 * A ^ 5 * C * E * F))) ∧
    (crossG (pppQ4HR (R := R) A 0 C A 0 F) ![0, x, 0, 0, 0, 1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 0 2 =
      x ^ 3 * (8 * A ^ 7 * C + 6 * A ^ 7 * F - 8 * A ^ 5 * C ^ 2 * F + x * (-168 * x ^ 2 * A ^ 6 * C ^ 2 + 160 * x ^ 2 * A ^ 4 * C ^ 4 + 10 * x ^ 2 * A ^ 6 * C * F + 72 * x ^ 2 * A ^ 4 * C ^ 3 * F - 64 * x ^ 2 * A ^ 2 * C ^ 5 * F - 4 * x ^ 2 * A ^ 4 * C ^ 2 * F ^ 2 - 152 * x * A ^ 7 * C + 192 * x * A ^ 5 * C ^ 3 + 6 * x * A ^ 7 * F + 96 * x * A ^ 5 * C ^ 2 * F - 96 * x * A ^ 3 * C ^ 4 * F - 4 * x * A ^ 5 * C * F ^ 2 - 32 * A ^ 8 + 72 * A ^ 6 * C ^ 2 + 42 * A ^ 6 * C * F - 48 * A ^ 4 * C ^ 3 * F - A ^ 6 * F ^ 2))) :=
  ⟨pppQuartic_Jpos_a A B C E F x, pppQuartic_Jpos_b A B C E F x, pppQuartic_Jpos_c A C E F x, pppQuartic_Jpos_d A C F x⟩

end Probes

/-! ## The reduction of the quartic slice -/

section Main

variable {K : Type*} [Field K]

local notation "ι" => Polynomial.C

/-- Evaluate a probe coefficient at `Polynomial.X = 0`. -/
local macro "peval" " at " h:ident : tactic =>
  `(tactic| simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_zero] at $h:ident)

private theorem cancel_pow {A x y : K} {k : ℕ} (hA : A ≠ 0) (h : A ^ k * x = A ^ k * y) : x = y :=
  mul_left_cancel₀ (pow_ne_zero k hA) h

/-- **`F = 0` forces `A = 0`** (`thm:pppq_a0_of_f0`, characteristic `0`): if
`pppQuartic A B C D E 0` has cross vanishing then `A = 0`. -/
theorem pppQuartic_A_eq_zero_of_F_eq_zero [CharZero K] {A B C D E : K}
    (h : MppCrossVanish (pppQuartic A B C D E 0)) : A = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_contra hA
  have hv := pppQuartic_crossG_vanish h
  simp only [map_zero] at hv
  have e1 := probe_eval_zero (hv _ _ _) (pppQuartic_F0_probe_one (ι A) (ι B) (ι C) (ι D) (ι E) Polynomial.X)
  simp at e1
  obtain rfl : D = 0 := e1.resolve_left hA
  simp only [map_zero] at hv
  have e2 := probe_eval_zero (hv _ _ _) (pppQuartic_F0_probe_two (ι A) (ι B) (ι C) (ι E) Polynomial.X)
  have e3 := probe_eval_zero (hv _ _ _) (pppQuartic_F0_probe_three (ι A) (ι B) (ι C) (ι E) Polynomial.X)
  simp [hA] at e2 e3
  subst e2 e3
  simp only [map_zero] at hv
  have e4 := probe_eval_zero (hv _ _ _) (pppQuartic_F0_probe_four (ι A) (ι B) Polynomial.X)
  simp [hA] at e4

/-- **Cross vanishing forces `A = 0`** (`thm:pppq_a0`, characteristic `0`). Probe `N` gives
`D = ± A`; the J-probes and the line certificates exclude both lines. -/
theorem pppQuartic_A_eq_zero_of_cross [CharZero K] {A B C D E F : K}
    (h : MppCrossVanish (pppQuartic A B C D E F)) : A = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_contra hA
  by_cases hF : F = 0
  · subst hF; exact hA (pppQuartic_A_eq_zero_of_F_eq_zero h)
  have hN := pppQuartic_N_cross A B C D E F
  rw [h] at hN
  have hAD : (D - A) * (D + A) = 0 := by
    have h2 : (2 * A ^ 5 * F) * ((A - D) * (A + D)) = 0 := by linear_combination -hN
    have := (mul_eq_zero.mp h2).resolve_left (by simp [hA, hF])
    linear_combination -this
  rcases mul_eq_zero.mp hAD with hD | hD
  · -- D = A
    have hD' : A = D := by linear_combination -hD
    subst hD'
    have hv := pppQuartic_crossG_vanish h
    have e1 := probe_eval_zero (hv _ _ _) (pppQuartic_Jpos_a (ι A) (ι B) (ι C) (ι E) (ι F) Polynomial.X)
    have e2 := probe_eval_zero (hv _ _ _) (pppQuartic_Jpos_b (ι A) (ι B) (ι C) (ι E) (ι F) Polynomial.X)
    peval at e1
    peval at e2
    have k1 : C * F = 4 * A ^ 2 := cancel_pow (k := 6) hA (by linear_combination -e1)
    have k2 : B * F = 0 := cancel_pow (k := 6) hA (by linear_combination -e2 + e1)
    obtain rfl : B = 0 := (mul_eq_zero.mp k2).resolve_right hF
    simp only [map_zero] at hv
    have e3 := probe_eval_zero (hv _ _ _) (pppQuartic_Jpos_c (ι A) (ι C) (ι E) (ι F) Polynomial.X)
    peval at e3
    have k3 : E * F = 0 := cancel_pow (k := 6) hA (by linear_combination -e3 / 2 + 2 * e1)
    obtain rfl : E = 0 := (mul_eq_zero.mp k3).resolve_right hF
    simp only [map_zero] at hv
    have e4 := probe_eval_zero (hv _ _ _) (pppQuartic_Jpos_d (ι A) (ι C) (ι F) Polynomial.X)
    peval at e4
    have k4 : F = 4 * C :=
      cancel_pow (k := 7) hA (by linear_combination e4 / 6 + 8 * A ^ 5 * C * k1 / 6)
    subst k4
    have k5 : (C - A) * (C + A) = 0 := by linear_combination k1 / 4
    rcases mul_eq_zero.mp k5 with hC | hC
    · have hC' : A = C := by linear_combination -hC
      subst hC'
      simp only [map_mul, map_ofNat] at hv
      have e5 := probe_eval_const (hv _ _ _) (pppQuartic_line_cert_pos (ι A))
      peval at e5
      exact hA (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp
        ((mul_eq_zero.mp e5).resolve_left (by norm_num)))
    · obtain rfl : C = -A := by linear_combination hC
      have k6 : 4 * -A = -4 * A := by ring
      rw [k6] at hv
      simp only [map_mul, map_neg, map_ofNat] at hv
      have e5 := probe_eval_const (hv _ _ _) (pppQuartic_line_cert_neg (ι A))
      peval at e5
      exact hA (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp
        ((mul_eq_zero.mp e5).resolve_left (by norm_num)))
  · -- D = -A
    obtain rfl : D = -A := by linear_combination hD
    have hv := pppQuartic_crossG_vanish h
    simp only [map_neg] at hv
    have e1 := probe_eval_zero (hv _ _ _) (pppQuartic_Jneg_a (ι A) (ι B) (ι C) (ι E) (ι F) Polynomial.X)
    have e2 := probe_eval_zero (hv _ _ _) (pppQuartic_Jneg_b (ι A) (ι B) (ι C) (ι E) (ι F) Polynomial.X)
    peval at e1
    peval at e2
    have k1 : C * F = 0 := cancel_pow (k := 6) hA (by linear_combination -e1)
    obtain rfl : C = 0 := (mul_eq_zero.mp k1).resolve_right hF
    have k2 : B * F = 0 := cancel_pow (k := 6) hA (by linear_combination -e2)
    obtain rfl : B = 0 := (mul_eq_zero.mp k2).resolve_right hF
    simp only [map_zero] at hv
    have e3 := probe_eval_mono (hv _ _ _) (pppQuartic_Jneg_c (ι A) 0 (ι E) (ι F) Polynomial.X)
    peval at e3
    have k3 : E * F = 0 := cancel_pow (k := 6) hA (by linear_combination -e3)
    obtain rfl : E = 0 := (mul_eq_zero.mp k3).resolve_right hF
    simp only [map_zero] at hv
    have e4 := probe_eval_zero (hv _ _ _) (pppQuartic_Jneg_d (ι A) 0 0 (ι F) Polynomial.X)
    peval at e4
    have k4 : A ^ 8 = 0 := by linear_combination e4 / 4
    exact hA (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp k4)

set_option maxRecDepth 20000 in
/-- **`A = D = F = 0` forces `B = C = E = 0`** (`thm:pppq_adf`, characteristic `0`). -/
theorem pppQuartic_BCE_eq_zero_of_ADF [CharZero K] {B C E : K}
    (h : MppCrossVanish (pppQuartic 0 B C 0 E 0)) : B = 0 ∧ C = 0 ∧ E = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_cases hpq : B + 4 * C + E = 0
  · obtain ⟨-, h1, h2, -, h3, -⟩ := pppQuartic_eq_zero_of_cross_of_diag
      (by linear_combination 6 * hpq) h
    exact ⟨h1, h2, h3⟩
  have hv := pppQuartic_crossG_vanish h
  simp only [map_zero] at hv
  have e1 := probe_eval_zero (hv _ _ _) (pppQuartic_ADF_probe_first (ι B) (ι C) (ι E) Polynomial.X)
  peval at e1
  have k1 : (E - B) * (B + 2 * C) ^ 3 * (2 * C + E) ^ 3 = 0 := by
    have : (5832 * (B + 4 * C + E)) * ((E - B) * (B + 2 * C) ^ 3 * (2 * C + E) ^ 3) = 0 := by
      linear_combination e1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hpq)
  rcases mul_eq_zero.mp k1 with k1 | hq
  · rcases mul_eq_zero.mp k1 with hEB | hp
    · -- `E = B`
      have hEB' : B = E := by linear_combination -hEB
      subst hEB'
      have hp : B + 2 * C ≠ 0 := fun hp ↦ hpq (by linear_combination 2 * hp)
      have e2 := (pppQuartic_ADF_probe_line (ι C) (ι B) Polynomial.X).symm.trans (hv _ _ _)
      have hX : (Polynomial.X - 1 : Polynomial K) ≠ 0 := fun h0 ↦ by
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      have e3 : (Polynomial.X - 1) * (-6 * (ι B + 2 * ι C) ^ 4 * ((ι B + ι C) * Polynomial.X + ι C) *
          ((ι B + 5 * ι C) * Polynomial.X + 2 * ι B + ι C) *
          (2 * ι C * (2 * ι B + ι C) * Polynomial.X + ι B ^ 2 + 2 * ι C ^ 2)) = 0 := by
        linear_combination e2
      have e4 := congrArg (Polynomial.eval 1) ((mul_eq_zero.mp e3).resolve_left hX)
      peval at e4
      have k2 : (B + 2 * C) ^ 8 = 0 := by linear_combination e4 / (-18)
      exact absurd (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp k2) hp
    · -- `B + 2C = 0`
      have hp' : B = -2 * C := by linear_combination (pow_eq_zero_iff (n := 3) (by norm_num)).mp hp
      subst hp'
      simp only [map_mul, map_neg, map_ofNat] at hv
      have e2 := probe_eval_const (hv _ _ _) (pppQuartic_ADF_probe_p0 (ι C) (ι E))
      peval at e2
      have hq : E + 2 * C ≠ 0 := fun hq ↦ hpq (by linear_combination hq)
      have k2 : (6 * (E + 2 * C) ^ 4) * C ^ 4 = 0 := by linear_combination e2
      obtain rfl : C = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
        ((mul_eq_zero.mp k2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hq)))
      simp only [mul_zero, map_zero] at hv
      have e3 := probe_eval_const (hv _ _ _) (pppQuartic_ADF_probe_E (ι E))
      peval at e3
      refine ⟨by ring, rfl, pow_eq_zero_iff (n := 8) (by norm_num) |>.mp ?_⟩
      linear_combination e3 / 43200
  · -- `2C + E = 0`
    have hq' : E = -2 * C := by linear_combination (pow_eq_zero_iff (n := 3) (by norm_num)).mp hq
    subst hq'
    simp only [map_mul, map_neg, map_ofNat] at hv
    have e2 := probe_eval_const (hv _ _ _) (pppQuartic_ADF_probe_q0 (ι B) (ι C))
    peval at e2
    have hp : B + 2 * C ≠ 0 := fun hp ↦ hpq (by linear_combination hp)
    have k2 : (24 * (B + 2 * C) ^ 4) * C ^ 4 = 0 := by linear_combination e2
    obtain rfl : C = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
      ((mul_eq_zero.mp k2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hp)))
    simp only [mul_zero, map_zero] at hv
    have e3 := probe_eval_const (hv _ _ _) (pppQuartic_ADF_probe_B (ι B))
    peval at e3
    refine ⟨pow_eq_zero_iff (n := 8) (by norm_num) |>.mp ?_, rfl, by ring⟩
    linear_combination e3 / (-43200)

/-- The `D = 1` core of `pppQuartic_D_eq_zero_of_A_eq_zero`. -/
private theorem pppQuartic_D_core [CharZero K] {B C E F : K}
    (hv : ∀ (n e : Fin 11 → Polynomial K) (j : Fin 4),
      crossG (pppQ4HR (ι 0) (ι B) (ι C) (ι 1) (ι E) (ι F)) n e 0 j = 0) : False := by
  have hv1 := hv
  simp only [map_zero, map_one] at hv1
  by_cases hBC : B = 0 ∧ C = 0
  · obtain ⟨rfl, rfl⟩ := hBC
    simp only [map_zero] at hv1
    have e := probe_eval_zero (hv1 _ _ _) (pppQuartic_D_probe_BC0 (ι E) (ι F) Polynomial.X)
    peval at e
    norm_num at e
  have key : ∀ t : K, t + 2 ≠ 0 → t * B + C ≠ 0 →
      B * (B ^ 2 * F + B * C * F - 3 * B + C) * t ^ 2 +
        2 * (B * C * ((B + C) * F - 2)) * t + (B + C) * (C ^ 2 * F + B - 2 * C) = 0 := by
    intro t ht2 htB
    have e := probe_eval_zero (hv1 _ _ _) (pppQuartic_D_probe_t (ι B) (ι C) (ι E) (ι F) (ι t) Polynomial.X)
    peval at e
    have : (-2 * (t + 2) * (t * B + C) ^ 2) * (B * (B ^ 2 * F + B * C * F - 3 * B + C) * t ^ 2 +
        2 * (B * C * ((B + C) * F - 2)) * t + (B + C) * (C ^ 2 * F + B - 2 * C)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp this).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) ht2) (pow_ne_zero 2 htB))
  have habc : B * (B ^ 2 * F + B * C * F - 3 * B + C) = 0 ∧ B * C * ((B + C) * F - 2) = 0 ∧
      (B + C) * (C ^ 2 * F + B - 2 * C) = 0 := by
    by_cases hC : C = 0
    · have hB : B ≠ 0 := fun hB ↦ hBC ⟨hB, hC⟩
      have k1 := key 1 (by norm_num) (by rw [hC]; simpa using hB)
      have k2 := key 2 (by norm_num) (by rw [hC]; simpa using hB)
      have k3 := key 3 (by norm_num) (by rw [hC]; simpa using hB)
      refine ⟨?_, ?_, ?_⟩
      · linear_combination k1 / 2 - k2 + k3 / 2
      · linear_combination (-5 / 4 : K) * k1 + 2 * k2 - 3 / 4 * k3
      · linear_combination 3 * k1 - 3 * k2 + k3
    have k0 := key 0 (by norm_num) (by simpa using hC)
    by_cases h1 : B + C = 0
    · have k2 := key 2 (by norm_num) (fun h ↦ hC (by linear_combination 2 * h1 - h))
      have k3 := key 3 (by norm_num) (fun h ↦ hC (by linear_combination 3 * h1 / 2 - h / 2))
      refine ⟨?_, ?_, ?_⟩
      · linear_combination k0 / 6 - k2 / 2 + k3 / 3
      · linear_combination (-5 / 12 : K) * k0 + 3 / 4 * k2 - 1 / 3 * k3
      · linear_combination k0
    have k1 := key 1 (by norm_num) (by simpa using h1)
    by_cases h2 : 2 * B + C = 0
    · have k3 := key 3 (by norm_num) (fun h ↦ hC (by linear_combination 3 * h2 - 2 * h))
      refine ⟨?_, ?_, ?_⟩
      · linear_combination k0 / 3 - k1 / 2 + k3 / 6
      · linear_combination (-2 / 3 : K) * k0 + 3 / 4 * k1 - 1 / 12 * k3
      · linear_combination k0
    have k2 := key 2 (by norm_num) h2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination k0 / 2 - k1 + k2 / 2
    · linear_combination (-3 / 4 : K) * k0 + k1 - k2 / 4
    · linear_combination k0
  obtain ⟨ha, hb, hc⟩ := habc
  by_cases hB : B = 0
  · subst hB
    have hC : C ≠ 0 := fun hC ↦ hBC ⟨rfl, hC⟩
    have kc : C * F = 2 := by
      have : C ^ 2 * (C * F - 2) = 0 := by linear_combination hc
      linear_combination ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hC))
    simp only [map_zero] at hv1
    have e := probe_eval_zero (hv1 _ _ _) (pppQuartic_D_probe_B0 (ι C) (ι E) (ι F) Polynomial.X)
    peval at e
    have : C ^ 4 = 0 := by linear_combination e / 48 + 4 * C ^ 4 * kc
    exact hC (pow_eq_zero_iff (n := 4) (by norm_num) |>.mp this)
  by_cases hC : C = 0
  · subst hC
    have kB : B * F = 3 := by
      have : B ^ 2 * (B * F - 3) = 0 := by linear_combination ha
      linear_combination ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hB))
    have : B ^ 2 = 0 := by linear_combination hc
    exact hB (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have kb : (B + C) * F = 2 := by
    have : (B * C) * ((B + C) * F - 2) = 0 := by linear_combination hb
    linear_combination ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hB hC))
  have kBC : B = C := by
    have : B * (C - B) = 0 := by linear_combination ha - B ^ 2 * kb
    linear_combination -((mul_eq_zero.mp this).resolve_left hB)
  subst kBC
  have kBF : B * F = 1 := by linear_combination kb / 2
  have hF : F ≠ 0 := fun hF ↦ by rw [hF, mul_zero] at kBF; exact zero_ne_one kBF
  -- the probe `R` on `F · Q`
  have hR := pppQ4HR_crossG_smul F hv
  rw [show F * B = 1 by linear_combination kBF, mul_zero, mul_one, ← pow_two] at hR
  simp only [map_zero, map_one, map_pow] at hR
  have eR := probe_eval_zero (hR _ _ _) (pppQuartic_D_probe_R (ι (F * E)) (ι F) Polynomial.X)
  peval at eR
  have kR : F ^ 2 - 3 * (F * E) + 3 = 0 := by
    have : (27 * F ^ 9) * (F ^ 2 - 3 * (F * E) + 3) ^ 2 = 0 := by linear_combination eR
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 9 hF)))
  -- the probe `F` on `3F · Q`
  have hF' := pppQ4HR_crossG_smul (3 * F) hv
  rw [show 3 * F * B = 3 by linear_combination 3 * kBF, show 3 * F * E = F ^ 2 + 3 by
    linear_combination -kR, show 3 * F * F = 3 * F ^ 2 by ring, mul_zero, mul_one] at hF'
  simp only [map_zero, map_ofNat, map_mul, map_add, map_pow] at hF'
  have eF := probe_eval_zero (hF' _ _ _) (pppQuartic_D_probe_F (ι F) Polynomial.X)
  peval at eF
  have kF : (F - 3) * (F + 3) = 0 := by
    have : (-8748 * F ^ 9) * ((F - 3) * (F + 3)) = 0 := by linear_combination eF
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 9 hF))
  have h3 := pppQ4HR_crossG_smul 3 hv
  rcases mul_eq_zero.mp kF with k | k
  · obtain rfl : F = 3 := by linear_combination k
    rw [show 3 * B = 1 by linear_combination kBF, show 3 * E = 4 by linear_combination -kR / 3,
      show (3 : K) * 3 = 9 by norm_num, mul_zero, mul_one] at h3
    simp only [map_zero, map_one, map_ofNat] at h3
    have e := probe_eval_const (h3 _ _ _) (pppQuartic_D_cert_pos (R := Polynomial K))
    peval at e
    norm_num at e
  · obtain rfl : F = -3 := by linear_combination k
    rw [show 3 * B = -1 by linear_combination -kBF, show 3 * E = -4 by linear_combination kR / 3,
      show (3 : K) * -3 = -9 by norm_num, mul_zero, mul_one] at h3
    simp only [map_zero, map_one, map_neg, map_ofNat] at h3
    have e := probe_eval_const (h3 _ _ _) (pppQuartic_D_cert_neg (R := Polynomial K))
    peval at e
    norm_num at e

/-- **`A = 0` forces `D = 0`** (`thm:pppq_d0`, characteristic `0`): normalize `D = 1`, then the
`t`-probes, the `B = 0` and `B = C = 0` probes, and on `B = C = F⁻¹` the probes `R`, `F` and the
two certificates. -/
theorem pppQuartic_D_eq_zero_of_A_eq_zero [CharZero K] {B C D E F : K}
    (h : MppCrossVanish (pppQuartic 0 B C D E F)) : D = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_contra hD
  have hv := pppQ4HR_crossG_smul D⁻¹ (pppQuartic_crossG_vanish h)
  rw [mul_zero, inv_mul_cancel₀ hD] at hv
  exact pppQuartic_D_core hv

/-- **Reduction of the nonzero-diagonal quartic slice** (`thm:pppq_reduce`, characteristic `0`):
cross vanishing of `pppQuartic A B C D E F` gives `A = 0`, `D = 0`, and `F = 0 → B = C = E = 0`.
The branch `A = D = 0`, `F ≠ 0` is open. -/
theorem pppQuartic_cross_reduce [CharZero K] {A B C D E F : K}
    (h : MppCrossVanish (pppQuartic A B C D E F)) :
    A = 0 ∧ D = 0 ∧ (F = 0 → B = 0 ∧ C = 0 ∧ E = 0) := by
  obtain rfl := pppQuartic_A_eq_zero_of_cross h
  obtain rfl := pppQuartic_D_eq_zero_of_A_eq_zero h
  refine ⟨rfl, rfl, fun hF ↦ ?_⟩
  subst hF
  exact pppQuartic_BCE_eq_zero_of_ADF h

end Main

end IntegrableSystems.CubeType
