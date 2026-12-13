module

public import IntegrableSystems.Classification.CubeTypeU0Separate
public import IntegrableSystems.Classification.CubeTypeU0DeclBridge

/-!
# Parameters of the `U₀` families modulo the declared relation: the Miwa ratio

Blueprint chapter `Classification_CubeTypeU0DeclParams`.

* `gmul`, `parMu`, `ParOrbit`: matrix product, parity-constant slot data, and the auxiliary
  relation `ParOrbit` (a nonzero scalar times a pullback by one invertible matrix on the even
  slots `0, 4, 5, 6` and one on the odd slots `1, 2, 3, 7`, after an optional renaming by
  `ρ = Symmetry.gen 2`). `ParOrbit` contains the declared relation (containment is proved;
  strictness is not); it is not the declared group.
* `gmat`, `gadj`, `gmat_injective`, `det_gmat`, `gmat_gmul`, `gmat_gadj`, `gdet_gadj`,
  `gmul_gadj`: the matrix bridge (the tuple operations are Mathlib's `2 × 2` matrix operations).
* `gdet_gmul`, `cubePull_C_mul`, `cubePull_cubePull`, `cubePull_scalar_all`,
  `cubePull_rename_gen_two`: pullback algebra.
* `parOrbit_refl`, `parOrbit_symm`, `parOrbit_trans`, `parOrbit_of_u0DeclStep`,
  `parOrbit_of_u0DeclEquiv`: `ParOrbit` is an equivalence on multi-affine polynomials containing
  the declared relation.
* `rename_gen_two_u0MiwaPoly`, `rename_gen_two_u0Transl`, `coeff_pair_u0Transl_u0MiwaPoly`,
  `coeff_pair_cubePull_u0MiwaPoly`: the Miwa polynomial under renaming, translation and
  parity-constant pullbacks.
* `miwa_ratio_of_parOrbit`, `u0DeclEquiv_miwa_ratio`: the ratio `a : b` of the translated Miwa
  polynomial is a `ParOrbit` invariant and hence a declared-relation invariant (`2 ≠ 0`).
* `u0DeclEquiv_miwa_of_ratio`, `u0DeclEquiv_miwa_iff`: at EQUAL translation the ratio is a complete
  invariant of the declared relation.

* `coeff_cubePull`, `coeff_cubePull_slot`: squarefree coefficients of a cube pullback and the
  slot-elimination identity.
* `rename_gen_two_u0EdgeQuad`, `lowerLeft_eq_zero_of_u0EdgeQuad`, `coeff_cubePull_u0EdgeQuad_tri`,
  `edge_ratio_sq_of_parOrbit`, `edge_c_iff_of_parOrbit`, `u0DeclEquiv_edge_ratio_sq`,
  `u0DeclEquiv_edge_c_iff`: the edge family. Degree `≤ 2` forces parity-triangular matrices; then
  `(b/a)²` and, on the line `b = -a`, the alternative `c = 0` / `c ≠ 0` are invariants (necessity
  only).

Scope: the Miwa family and necessity for the edge family (no edge sufficiency, no affine
parameters, no Miwa iff across different translations, nothing about `MobEquiv`). Nothing here is a classification of the (1a) strata modulo `G`, a statement in total
degree `≥ 3`, N2/O2-complete, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — matrices and parity-constant pullbacks -/

section PullAlg

/-- **Matrix product** of `g = (u, v, w, z)` and `h`, read as `2 × 2` matrices `[[u, v], [w, z]]`.
Project-local. -/
def gmul (g h : K × K × K × K) : K × K × K × K :=
  (g.1 * h.1 + g.2.1 * h.2.2.1, g.1 * h.2.1 + g.2.1 * h.2.2.2,
    g.2.2.1 * h.1 + g.2.2.2 * h.2.2.1, g.2.2.1 * h.2.1 + g.2.2.2 * h.2.2.2)

/-- **Parity-constant slot datum**: `A` at the even slots `0, 4, 5, 6`, `B` at the odd slots
`1, 2, 3, 7`. Project-local. -/
def parMu (A B : K × K × K × K) : Fin 8 → K × K × K × K := ![A, B, B, B, A, A, A, B]

/-- **The auxiliary relation `ParOrbit`**: `P' = κ · cubePull P_e (parMu A B)` with `κ ≠ 0`,
`gdet A ≠ 0`, `gdet B ≠ 0`, and `P_e` either `P` or its renaming by `ρ = Symmetry.gen 2`.
Project-local. It contains the declared relation `U0DeclEquiv` on multi-affine polynomials over an
infinite field (`parOrbit_of_u0DeclEquiv`; containment is proved, strictness is not); it is NOT the
declared group. -/
def ParOrbit (P P' : MvPolynomial (Fin 8) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool, ∃ A B : K × K × K × K, gdet A ≠ 0 ∧ gdet B ≠ 0 ∧
    P' = C κ * cubePull (cond e (rename (Symmetry.gen 2) P) P) (parMu A B)

/-! ### Matrix bridge -/

/-- **The matrix of a slot datum** `(u, v, w, z)`: rows `(u, v)` and `(w, z)`. Project-local: the
tuple stays the carrier of slot data and the `2 × 2` algebra is transported from Mathlib. -/
def gmat (g : K × K × K × K) : Matrix (Fin 2) (Fin 2) K := !![g.1, g.2.1; g.2.2.1, g.2.2.2]

/-- **The adjugate tuple** `(z, -v, -w, u)` of `(u, v, w, z)`. Project-local. -/
def gadj (g : K × K × K × K) : K × K × K × K := (g.2.2.2, -g.2.1, -g.2.2.1, g.1)

omit [Field K] in
/-- **`gmat` is injective**. Project-local. -/
theorem gmat_injective : Function.Injective (gmat (K := K)) := by
  rintro ⟨u, v, w, z⟩ ⟨u', v', w', z'⟩ h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [gmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01 h10 h11
  simp [h00, h01, h10, h11]

/-- **`gdet` is the determinant of `gmat`**. Project-local. -/
theorem det_gmat (g : K × K × K × K) : (gmat g).det = gdet g := by
  rw [gmat, Matrix.det_fin_two_of, gdet]

/-- **`gmul` is the matrix product**. Project-local. -/
theorem gmat_gmul (g h : K × K × K × K) : gmat (gmul g h) = gmat g * gmat h := by
  rw [gmat, gmat, gmat, Matrix.mul_fin_two]
  rfl

/-- **`gadj` is the adjugate**. Project-local. -/
theorem gmat_gadj (g : K × K × K × K) : gmat (gadj g) = (gmat g).adjugate := by
  rw [gmat, gmat, Matrix.adjugate_fin_two_of]
  rfl

/-- **The adjugate tuple has the same determinant**. Project-local. -/
theorem gdet_gadj (g : K × K × K × K) : gdet (gadj g) = gdet g := by
  rw [← det_gmat, ← det_gmat, gmat_gadj, Matrix.det_adjugate]
  simp

/-- **A tuple times its adjugate is the scalar tuple of its determinant**. Project-local. -/
theorem gmul_gadj (g : K × K × K × K) : gmul g (gadj g) = (gdet g, 0, 0, gdet g) := by
  apply gmat_injective
  rw [gmat_gmul, gmat_gadj, Matrix.mul_adjugate, det_gmat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gmat]

/-- **Determinant is multiplicative** for `gmul`. Project-local. -/
theorem gdet_gmul (g h : K × K × K × K) : gdet (gmul g h) = gdet g * gdet h := by
  rw [← det_gmat, gmat_gmul, Matrix.det_mul, det_gmat, det_gmat]

/-- **Scalars pass through cube pullbacks** (any polynomial). Project-local. -/
theorem cubePull_C_mul (κ : K) (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (C κ * P) μ = C κ * cubePull P μ := by
  simp only [cubePull, coeff_C_mul, C_mul, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  ring

/-- Cube pullbacks are additive over finite sums. -/
private theorem udp_cubePull_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 8) K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (∑ i ∈ s, f i) μ = ∑ i ∈ s, cubePull (f i) μ := by
  simp only [cubePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

private theorem udp_cubePull_add (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp [cubePull, add_mul, sum_add_distrib]

private theorem udp_cubePull_sub (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P - Q) μ = cubePull P μ - cubePull Q μ := by
  simp only [cubePull, coeff_sub, map_sub, sub_mul, sum_sub_distrib]

/-- Expansion of a product of affine one-variable factors into squarefree monomials. -/
private theorem udp_prod_affine (p q : Fin 8 → K) :
    ∏ k, (C (p k) * X k + C (q k) : MvPolynomial (Fin 8) K) =
      ∑ R : Finset (Fin 8), C ((∏ k ∈ R, p k) * ∏ k ∈ Rᶜ, q k) * ∏ k ∈ R, X k := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [← compl_eq_univ_sdiff, prod_mul_distrib, map_mul, map_prod, map_prod]
  ring

/-- Squarefree coefficients of a product of affine one-variable factors. -/
private theorem udp_coeff_prod_affine (p q : Fin 8 → K) (R : Finset (Fin 8)) :
    (∏ k, (C (p k) * X k + C (q k) : MvPolynomial (Fin 8) K)).coeff
        (Multiaffine.squarefreeExponent R) = (∏ k ∈ R, p k) * ∏ k ∈ Rᶜ, q k := by
  rw [udp_prod_affine, coeff_sum]
  simp only [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff]
  simp

/-- The cube pullback of a product of affine one-variable factors is the slotwise substitution. -/
private theorem udp_cubePull_prod_affine (p q : Fin 8 → K) (ν : Fin 8 → K × K × K × K) :
    cubePull (∏ k, (C (p k) * X k + C (q k))) ν =
      ∏ k, (C (p k) * (C (ν k).1 * X k + C (ν k).2.1) +
        C (q k) * (C (ν k).2.2.1 * X k + C (ν k).2.2.2)) := by
  rw [cubePull]
  conv_rhs => rw [prod_add, powerset_univ]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [udp_coeff_prod_affine, ← compl_eq_univ_sdiff, prod_mul_distrib, prod_mul_distrib, map_mul,
    map_prod, map_prod]
  ring

/-- One summand of a cube pullback as a product over all slots. -/
private theorem udp_T (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) * ∏ k ∈ Sᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) =
      ∏ k, (C (if k ∈ S then (μ k).1 else (μ k).2.2.1) * X k +
        C (if k ∈ S then (μ k).2.1 else (μ k).2.2.2) : MvPolynomial (Fin 8) K) := by
  rw [← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [hk]
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_compl.mp hk)]

/-- A cube pullback as a sum of products over all slots. -/
private theorem udp_cubePull_eq_sum (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull P μ = ∑ S : Finset (Fin 8), C (P.coeff (Multiaffine.squarefreeExponent S)) *
      ∏ k, (C (if k ∈ S then (μ k).1 else (μ k).2.2.1) * X k +
        C (if k ∈ S then (μ k).2.1 else (μ k).2.2.2)) := by
  unfold cubePull
  exact sum_congr rfl fun S _ ↦ by rw [mul_assoc, udp_T]

/-- Composition of cube pullbacks, with no hypothesis on `P`. -/
private theorem udp_cubePull_cubePull (P : MvPolynomial (Fin 8) K)
    (μ ν : Fin 8 → K × K × K × K) :
    cubePull (cubePull P μ) ν = cubePull P (fun k ↦ gmul (μ k) (ν k)) := by
  rw [udp_cubePull_eq_sum P μ, udp_cubePull_sum, udp_cubePull_eq_sum P]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [cubePull_C_mul, udp_cubePull_prod_affine]
  refine congrArg (C _ * ·) (prod_congr rfl fun k _ ↦ ?_)
  by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte, gmul, map_add, map_mul] <;> ring

/-- **Composition of cube pullbacks**: pulling back by `μ` and then by `ν` is pulling back by the
slotwise matrix product. Project-local. -/
theorem cubePull_cubePull {P : MvPolynomial (Fin 8) K} (_hP : PolyMA P)
    (μ ν : Fin 8 → K × K × K × K) :
    cubePull (cubePull P μ) ν = cubePull P (fun k ↦ gmul (μ k) (ν k)) :=
  udp_cubePull_cubePull P μ ν

/-- **Diagonal pullbacks are scalars**: `(d_k, 0, 0, d_k)` multiplies a multi-affine polynomial by
`∏ d_k`. Project-local. -/
theorem cubePull_scalar_all {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (d : Fin 8 → K) :
    cubePull P (fun k ↦ (d k, 0, 0, d k)) = C (∏ k, d k) * P := by
  conv_rhs => rw [← cubePull_id hP]
  simp only [cubePull, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [C_0, zero_mul, zero_add, add_zero, C_1, one_mul, prod_mul_distrib, prod_const_one,
    mul_one]
  rw [← prod_mul_prod_compl S d, map_mul, map_prod, map_prod]
  ring

/-- The cube pullback of a squarefree monomial. -/
private theorem udp_cubePull_monomial (S : Finset (Fin 8)) (ν : Fin 8 → K × K × K × K) :
    cubePull (∏ k ∈ S, X k) ν =
      (∏ k ∈ S, (C (ν k).1 * X k + C (ν k).2.1)) * ∏ k ∈ Sᶜ, (C (ν k).2.2.1 * X k + C (ν k).2.2.2) := by
  rw [cubePull, Multiaffine.prod_X_eq_monomial, sum_eq_single S]
  · simp [coeff_monomial]
  · intro R _ hR
    have h : Multiaffine.squarefreeExponent S ≠ Multiaffine.squarefreeExponent R :=
      fun h ↦ hR (Multiaffine.squarefreeExponent_injective h).symm
    simp [coeff_monomial, h]
  · intro h; exact absurd (mem_univ S) h

omit [Field K] in
/-- `ρ = Symmetry.gen 2` preserves parity. -/
private theorem udp_parMu_gen_two (A B : K × K × K × K) (k : Fin 8) :
    parMu A B (Symmetry.gen 2 k) = parMu A B k := by
  fin_cases k <;> rfl

/-- **Renaming by `ρ = Symmetry.gen 2` commutes with parity-constant pullbacks** (multi-affine
`P`). Project-local. -/
theorem cubePull_rename_gen_two {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (A B : K × K × K × K) :
    cubePull (rename (Symmetry.gen 2) P) (parMu A B) =
      rename (Symmetry.gen 2) (cubePull P (parMu A B)) := by
  set ρ := Symmetry.gen 2
  conv_lhs => rw [← Multiaffine.polynomial_recover P hP]
  rw [Multiaffine.polynomial, map_sum, udp_cubePull_sum, cubePull, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have hc : (S.map ρ.toEmbedding)ᶜ = Sᶜ.map ρ.toEmbedding := by
    ext j
    simp only [mem_compl, mem_map, Equiv.coe_toEmbedding, ← Equiv.eq_symm_apply,
      exists_eq_right]
  have hm : rename ρ (∏ k ∈ S, X k : MvPolynomial (Fin 8) K) = ∏ k ∈ S.map ρ.toEmbedding, X k := by
    rw [map_prod, prod_map]; simp
  rw [map_mul, rename_C, cubePull_C_mul, hm, udp_cubePull_monomial, hc, prod_map, prod_map,
    mul_assoc]
  simp only [map_mul, map_prod, map_add, rename_C, rename_X, Equiv.coe_toEmbedding]
  simp only [ρ, udp_parMu_gen_two]
  rfl

end PullAlg

/-! ## Project-local Mathlib supplement — `ParOrbit` and the declared relation -/

section ParOrbit

/-- The adjugate `(z, -v, -w, u)` of `(u, v, w, z)`. -/
private abbrev udp_adj (g : K × K × K × K) : K × K × K × K := gadj g

private theorem udp_gdet_adj (g : K × K × K × K) : gdet (udp_adj g) = gdet g := gdet_gadj g

private theorem udp_gmul_adj (g : K × K × K × K) : gmul g (udp_adj g) = (gdet g, 0, 0, gdet g) :=
  gmul_gadj g

private theorem udp_parMu_one : parMu (1, 0, 0, 1) (1, 0, 0, 1) = fun _ ↦ ((1 : K), 0, 0, 1) := by
  funext k; fin_cases k <;> rfl

private theorem udp_parMu_gmul (A B A' B' : K × K × K × K) :
    (fun k ↦ gmul (parMu A B k) (parMu A' B' k)) = parMu (gmul A A') (gmul B B') := by
  funext k; fin_cases k <;> rfl

private theorem udp_gdet_one : gdet ((1, 0, 0, 1) : K × K × K × K) ≠ 0 := by simp [gdet]

private theorem udp_rename_rename (P : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (rename (Symmetry.gen 2) P) = P := by
  rw [rename_rename]
  have h : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2)) = id := (Symmetry.gen 2).self_comp_symm
  rw [h, rename_id_apply]

private theorem udp_polyMA_rename {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  exact (affIn_rename (Symmetry.gen 2).injective (affIn_of_polyMA hP w)).degreeOf_le_one

/-- Renaming the source of a `ParOrbit` pullback. -/
private theorem udp_cond_rename {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (κ : K) (e e' : Bool)
    (A B : K × K × K × K) :
    cond e' (rename (Symmetry.gen 2) (C κ * cubePull (cond e (rename (Symmetry.gen 2) P) P)
        (parMu A B))) (C κ * cubePull (cond e (rename (Symmetry.gen 2) P) P) (parMu A B)) =
      C κ * cubePull (cond (xor e e') (rename (Symmetry.gen 2) P) P) (parMu A B) := by
  cases e <;> cases e'
  · rfl
  · simp only [Bool.cond_true, Bool.cond_false, Bool.false_xor, map_mul, rename_C]
    rw [cubePull_rename_gen_two hP]
  · rfl
  · simp only [Bool.cond_true, Bool.true_xor, Bool.not_true, Bool.cond_false, map_mul, rename_C]
    rw [← cubePull_rename_gen_two (udp_polyMA_rename hP), udp_rename_rename]

/-- The composition rule for `ParOrbit` data. -/
private theorem udp_parOrbit_comp {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (κ κ' : K)
    (e e' : Bool) (A B A' B' : K × K × K × K) :
    C κ' * cubePull (cond e' (rename (Symmetry.gen 2) (C κ * cubePull (cond e
        (rename (Symmetry.gen 2) P) P) (parMu A B))) (C κ * cubePull (cond e
        (rename (Symmetry.gen 2) P) P) (parMu A B))) (parMu A' B') =
      C (κ' * κ) * cubePull (cond (xor e e') (rename (Symmetry.gen 2) P) P)
        (parMu (gmul A A') (gmul B B')) := by
  rw [udp_cond_rename hP, cubePull_C_mul, udp_cubePull_cubePull, udp_parMu_gmul, ← mul_assoc,
    ← C_mul]

/-- **`ParOrbit` is reflexive** on multi-affine polynomials. Project-local; `ParOrbit` is larger
than the declared relation. -/
theorem parOrbit_refl {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) : ParOrbit P P := by
  refine ⟨1, one_ne_zero, false, (1, 0, 0, 1), (1, 0, 0, 1), udp_gdet_one, udp_gdet_one, ?_⟩
  rw [Bool.cond_false, udp_parMu_one, cubePull_id hP, C_1, one_mul]

/-- **`ParOrbit` is symmetric** (multi-affine source). Project-local; `ParOrbit` is larger than
the declared relation. -/
theorem parOrbit_symm {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h : ParOrbit P P') :
    ParOrbit P' P := by
  obtain ⟨κ, hκ, e, A, B, hA, hB, rfl⟩ := h
  have hd : (∏ k, gdet (parMu A B k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ by fin_cases k <;> simpa [parMu]
  refine ⟨(κ * ∏ k, gdet (parMu A B k))⁻¹, inv_ne_zero (mul_ne_zero hκ hd), e, udp_adj A,
    udp_adj B, by rwa [udp_gdet_adj], by rwa [udp_gdet_adj], ?_⟩
  have hμ : parMu (gmul A (udp_adj A)) (gmul B (udp_adj B)) =
      fun k ↦ (gdet (parMu A B k), 0, 0, gdet (parMu A B k)) := by
    funext k; fin_cases k <;> simp [parMu, udp_gmul_adj]
  rw [udp_parOrbit_comp hP, Bool.xor_self, Bool.cond_false, hμ, cubePull_scalar_all hP, ← mul_assoc,
    ← C_mul]
  have h1 : (κ * ∏ k, gdet (parMu A B k))⁻¹ * κ * ∏ k, gdet (parMu A B k) = 1 := by
    field_simp
  rw [h1, C_1, one_mul]

/-- **`ParOrbit` is transitive** (multi-affine source). Project-local; `ParOrbit` is larger than
the declared relation. -/
theorem parOrbit_trans {P P' P'' : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h₁ : ParOrbit P P')
    (h₂ : ParOrbit P' P'') : ParOrbit P P'' := by
  obtain ⟨κ, hκ, e, A, B, hA, hB, rfl⟩ := h₁
  obtain ⟨κ', hκ', e', A', B', hA', hB', rfl⟩ := h₂
  refine ⟨κ' * κ, mul_ne_zero hκ' hκ, xor e e', gmul A A', gmul B B',
    by rw [gdet_gmul]; exact mul_ne_zero hA hA', by rw [gdet_gmul]; exact mul_ne_zero hB hB', ?_⟩
  exact udp_parOrbit_comp hP κ κ' e e' A B A' B'

/-- **Each declared step between polynomial cube equations is a `ParOrbit` step**, over an
infinite field. Project-local; `ParOrbit` contains the declared relation (containment is proved;
strictness is not). -/
theorem parOrbit_of_u0DeclStep [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') (h : U0DeclStep (evalP P) (evalP P')) : ParOrbit P P' := by
  obtain ⟨-, -, hκ | hg | hr | ht⟩ := h
  · obtain ⟨κ, hκ0, hκ⟩ := hκ
    have e : P' = C κ * P := MvPolynomial.funext fun x ↦ by
      have := congrFun hκ x
      simpa [evalP] using this
    refine ⟨κ, hκ0, false, (1, 0, 0, 1), (1, 0, 0, 1), udp_gdet_one, udp_gdet_one, ?_⟩
    rw [e, Bool.cond_false, udp_parMu_one, cubePull_id hP]
  · obtain ⟨a, b, c, d, hΔ, hg, -⟩ := hg
    refine ⟨1, one_ne_zero, false, (a, b, c, d), (a, b, c, d), hΔ, hΔ, ?_⟩
    rw [eq_cubePull_of_gaugeRelG hP hP' hg, C_1, one_mul, Bool.cond_false]
    exact congrArg (cubePull P) (funext fun k ↦ by fin_cases k <;> rfl)
  · refine ⟨1, one_ne_zero, true, (1, 0, 0, 1), (1, 0, 0, 1), udp_gdet_one, udp_gdet_one, ?_⟩
    rw [Bool.cond_true, udp_parMu_one, cubePull_id (udp_polyMA_rename hP), C_1, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun (hr.trans (evalP_rename_gen_two P)) x
  · obtain ⟨ht, -⟩ := ht
    refine ⟨1, one_ne_zero, false, (1, 0, 0, 1), (-1, 0, 0, 1), udp_gdet_one, by simp [gdet], ?_⟩
    have e : P' = cubePull P (fun k ↦ (checkerboard k, 0, 0, 1)) := MvPolynomial.funext fun x ↦
      congrFun (ht.trans (twist_evalP_eq_evalP_cubePull hP _)) x
    rw [e, C_1, one_mul, Bool.cond_false]
    exact congrArg (cubePull P) (funext fun k ↦ by fin_cases k <;> simp [checkerboard, parMu])

/-- Multi-affinity is invariant along the declared relation. -/
private theorem udp_declEquiv_multiAffine_iff {Q Q' : (Fin 8 → K) → K} (h : U0DeclEquiv Q Q') :
    MultiAffine Q ↔ MultiAffine Q' := by
  induction h with
  | rel x y hs => exact iff_of_true hs.1 hs.2.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The generalized induction behind `parOrbit_of_u0DeclEquiv`. -/
private theorem udp_parOrbit_of_declEquiv [Infinite K] {Q Q' : (Fin 8 → K) → K}
    (h : U0DeclEquiv Q Q') : ∀ P P' : MvPolynomial (Fin 8) K, PolyMA P → PolyMA P' →
      evalP P = Q → evalP P' = Q' → ParOrbit P P' := by
  induction h with
  | rel x y hs =>
    intro P P' hP hP' hx hy
    subst hx hy
    exact parOrbit_of_u0DeclStep hP hP' hs
  | refl x =>
    intro P P' hP _ hx hy
    have e : P = P' := MvPolynomial.funext fun f ↦ congrFun (hx.trans hy.symm) f
    subst e
    exact parOrbit_refl hP
  | symm x y _ ih =>
    intro P P' hP hP' hx hy
    exact parOrbit_symm hP' (ih P' P hP' hP hy hx)
  | trans x y z hxy _ ih₁ ih₂ =>
    intro P P' hP hP' hx hz
    have hy : MultiAffine y :=
      (udp_declEquiv_multiAffine_iff hxy).mp (hx ▸ multiAffine_evalP hP)
    obtain ⟨P₂, hP₂, hy'⟩ := exists_polyMA_evalP_of_multiAffine hy
    exact parOrbit_trans hP (ih₁ P P₂ hP hP₂ hx hy') (ih₂ P₂ P' hP₂ hP' hy' hz)

/-- **The declared relation is contained in `ParOrbit`** between multi-affine polynomials, over an
infinite field. Project-local; `ParOrbit` contains the declared relation (containment is proved;
strictness is not), so its invariants are invariants of the declared relation. Not a classification. -/
theorem parOrbit_of_u0DeclEquiv [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') (h : U0DeclEquiv (evalP P) (evalP P')) : ParOrbit P P' :=
  udp_parOrbit_of_declEquiv h P P' hP hP' rfl rfl

end ParOrbit

/-! ## Project-local Mathlib supplement — the Miwa ratio -/

section Miwa

private theorem udp_nm_mul {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦
  (mem_union.mp (vars_mul p q h)).elim hp hq

private theorem udp_nm_C {k : Fin 8} (c : K) : k ∉ (C c : MvPolynomial (Fin 8) K).vars := by
  simp [vars_C]

private theorem udp_nm_X {k w : Fin 8} (h : k ≠ w) : k ∉ (X w : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

private theorem udp_affIn_mono2 {m n : Fin 8} (hmn : m ≠ n) (a : K) (j : Fin 8) :
    AffIn j (C a * X m * X n : MvPolynomial (Fin 8) K) := by
  by_cases hm : j = m
  · subst hm
    exact ⟨0, C a * X n, by simp, udp_nm_mul (udp_nm_C a) (udp_nm_X hmn), by ring⟩
  by_cases hn : j = n
  · subst hn
    exact ⟨0, C a * X m, by simp, udp_nm_mul (udp_nm_C a) (udp_nm_X hmn.symm), by ring⟩
  exact affIn_of_notMem (udp_nm_mul (udp_nm_mul (udp_nm_C a) (udp_nm_X hm)) (udp_nm_X hn))

/-- The Miwa representative is multi-affine. -/
private theorem udp_polyMA_u0MiwaPoly (a b : K) : PolyMA (u0MiwaPoly a b) := fun j ↦
  ((((udp_affIn_mono2 (by decide) a j).add (udp_affIn_mono2 (by decide) b j)).sub
    (udp_affIn_mono2 (by decide) b j)).add (udp_affIn_mono2 (by decide) b j)).degreeOf_le_one

private theorem udp_polyMA_u0Transl_u0MiwaPoly (t a b : K) :
    PolyMA (u0Transl t (u0MiwaPoly a b)) := by
  rw [u0Transl_eq_cubePull (udp_polyMA_u0MiwaPoly a b)]
  exact polyMA_cubePull _ _

/-- **The Miwa polynomial is fixed by `ρ = Symmetry.gen 2`**. Project-local. -/
theorem rename_gen_two_u0MiwaPoly (a b : K) :
    rename (Symmetry.gen 2) (u0MiwaPoly a b) = u0MiwaPoly a b := by
  simp only [u0MiwaPoly, map_add, map_sub, map_mul, rename_C, rename_X]
  show C a * X 0 * X 7 + C b * X 3 * X 4 - C b * X 2 * X 5 + C b * X 1 * X 6 = _
  ring

/-- **Renaming by `ρ = Symmetry.gen 2` commutes with the common translation**. Project-local. -/
theorem rename_gen_two_u0Transl (t : K) (P : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (u0Transl t P) = u0Transl t (rename (Symmetry.gen 2) P) := by
  simp only [u0Transl]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  exact algHom_ext fun i ↦ by simp

/-- Two ways of writing a product split along `R`. -/
private theorem udp_prod_ite (R : Finset (Fin 8)) (f g : Fin 8 → K) :
    (∏ k ∈ R, f k) * ∏ k ∈ Rᶜ, g k = ∏ k, if k ∈ R then f k else g k := by
  rw [← prod_mul_prod_compl R (fun k ↦ if k ∈ R then f k else g k)]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [hk]
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_compl.mp hk)]

/-- The pair monomial as a squarefree exponent. -/
private theorem udp_sqf_pair {i j : Fin 8} (hij : i ≠ j) :
    Finsupp.single i 1 + Finsupp.single j 1 = Multiaffine.squarefreeExponent {i, j} := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hi : i = v
  · subst hi; simp [hij, Ne.symm hij]
  · by_cases hj : j = v
    · subst hj; simp [hi]
    · simp [hi, hj, Ne.symm hi, Ne.symm hj]

/-- Squarefree coefficients of the pullback of a pair monomial. -/
private theorem udp_coeff_cubePull_pair {i j : Fin 8} (hij : i ≠ j) (μ : Fin 8 → K × K × K × K)
    (R : Finset (Fin 8)) :
    (cubePull (X i * X j) μ).coeff (Multiaffine.squarefreeExponent R) =
      ∏ k, if k ∈ R then (if k ∈ ({i, j} : Finset (Fin 8)) then (μ k).1 else (μ k).2.2.1)
        else (if k ∈ ({i, j} : Finset (Fin 8)) then (μ k).2.1 else (μ k).2.2.2) := by
  rw [← prod_pair hij, udp_cubePull_monomial, udp_T, udp_coeff_prod_affine, udp_prod_ite]

private theorem udp_coeff_add (p q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

/-- The pullback of the Miwa polynomial, term by term. -/
private theorem udp_cubePull_u0MiwaPoly (a b : K) (μ : Fin 8 → K × K × K × K) :
    cubePull (u0MiwaPoly a b) μ = C a * cubePull (X 0 * X 7) μ + C b * cubePull (X 1 * X 6) μ -
      C b * cubePull (X 2 * X 5) μ + C b * cubePull (X 3 * X 4) μ := by
  simp only [u0MiwaPoly, mul_assoc]
  rw [udp_cubePull_add, udp_cubePull_sub, udp_cubePull_add, cubePull_C_mul, cubePull_C_mul,
    cubePull_C_mul, cubePull_C_mul]

/-- **Three pair coefficients of a parity-constant pullback of the Miwa polynomial**: with
`Λ = α α' δ³ δ'³` and `N = β β' γ γ' δ² δ'²` for `A = (α, β, γ, δ)`, `B = (α', β', γ', δ')`, the
coefficients at `X₀X₇`, `X₁X₆`, `X₂X₅` are `aΛ + bN`, `bΛ + aN`, `-bΛ + (a + 2b)N`. Project-local. -/
theorem coeff_pair_cubePull_u0MiwaPoly (a b : K) (A B : K × K × K × K) :
    (cubePull (u0MiwaPoly a b) (parMu A B)).coeff (Finsupp.single 0 1 + Finsupp.single 7 1) =
        a * (A.1 * B.1 * A.2.2.2 ^ 3 * B.2.2.2 ^ 3) +
          b * (A.2.1 * B.2.1 * A.2.2.1 * B.2.2.1 * A.2.2.2 ^ 2 * B.2.2.2 ^ 2) ∧
      (cubePull (u0MiwaPoly a b) (parMu A B)).coeff (Finsupp.single 1 1 + Finsupp.single 6 1) =
        b * (A.1 * B.1 * A.2.2.2 ^ 3 * B.2.2.2 ^ 3) +
          a * (A.2.1 * B.2.1 * A.2.2.1 * B.2.2.1 * A.2.2.2 ^ 2 * B.2.2.2 ^ 2) ∧
      (cubePull (u0MiwaPoly a b) (parMu A B)).coeff (Finsupp.single 2 1 + Finsupp.single 5 1) =
        -b * (A.1 * B.1 * A.2.2.2 ^ 3 * B.2.2.2 ^ 3) +
          (a + 2 * b) * (A.2.1 * B.2.1 * A.2.2.1 * B.2.2.1 * A.2.2.2 ^ 2 * B.2.2.2 ^ 2) := by
  simp only [udp_cubePull_u0MiwaPoly, udp_coeff_add, coeff_sub, coeff_C_mul]
  rw [udp_sqf_pair (by decide), udp_sqf_pair (by decide), udp_sqf_pair (by decide)]
  simp only [udp_coeff_cubePull_pair (by decide : (0 : Fin 8) ≠ 7),
    udp_coeff_cubePull_pair (by decide : (1 : Fin 8) ≠ 6),
    udp_coeff_cubePull_pair (by decide : (2 : Fin 8) ≠ 5),
    udp_coeff_cubePull_pair (by decide : (3 : Fin 8) ≠ 4), Fin.prod_univ_eight]
  refine ⟨?_, ?_, ?_⟩ <;> simp [parMu] <;> ring

/-- **Three pair coefficients of a translated Miwa polynomial**: `a`, `b`, `-b` at `X₀X₇`, `X₁X₆`,
`X₂X₅`, for every translation `t`. Project-local. -/
theorem coeff_pair_u0Transl_u0MiwaPoly (t a b : K) :
    (u0Transl t (u0MiwaPoly a b)).coeff (Finsupp.single 0 1 + Finsupp.single 7 1) = a ∧
      (u0Transl t (u0MiwaPoly a b)).coeff (Finsupp.single 1 1 + Finsupp.single 6 1) = b ∧
      (u0Transl t (u0MiwaPoly a b)).coeff (Finsupp.single 2 1 + Finsupp.single 5 1) = -b := by
  have e : u0Transl t (u0MiwaPoly a b) = cubePull (u0MiwaPoly a b) (parMu (1, t, 0, 1) (1, t, 0, 1)) := by
    rw [u0Transl_eq_cubePull (udp_polyMA_u0MiwaPoly a b)]
    exact congrArg (cubePull _) (funext fun k ↦ by fin_cases k <;> rfl)
  obtain ⟨h1, h2, h3⟩ := coeff_pair_cubePull_u0MiwaPoly a b (1, t, 0, 1) (1, t, 0, 1)
  rw [e, h1, h2, h3]
  simp

/-- The final algebra of the Miwa ratio. -/
private theorem udp_ratio_alg {κ a b a' b' L N : K} (h2 : (2 : K) ≠ 0)
    (c1 : a' = κ * (a * L + b * N)) (c2 : b' = κ * (b * L + a * N))
    (c3 : -b' = κ * (-b * L + (a + 2 * b) * N)) : a' * b = a * b' := by
  have h : (2 : K) * (κ * (a + b) * N) = 0 := by linear_combination -c2 - c3
  have hz : κ * (a + b) * N = 0 := (mul_eq_zero.mp h).resolve_left h2
  linear_combination b * c1 - a * c2 + (b - a) * hz

/-- **The Miwa ratio is a `ParOrbit` invariant** (`2 ≠ 0`): related translated Miwa polynomials
have proportional parameters. Project-local; `ParOrbit` is larger than the declared relation. -/
theorem miwa_ratio_of_parOrbit (h2 : (2 : K) ≠ 0) {t a b t' a' b' : K}
    (h : ParOrbit (u0Transl t (u0MiwaPoly a b)) (u0Transl t' (u0MiwaPoly a' b'))) :
    a' * b = a * b' := by
  obtain ⟨κ, -, e, A, B, -, -, hP'⟩ := h
  have hsrc : cond e (rename (Symmetry.gen 2) (u0Transl t (u0MiwaPoly a b)))
      (u0Transl t (u0MiwaPoly a b)) = u0Transl t (u0MiwaPoly a b) := by
    cases e
    · rfl
    · rw [Bool.cond_true, rename_gen_two_u0Transl, rename_gen_two_u0MiwaPoly]
  have hμ : (fun k ↦ gmul ((fun _ ↦ ((1 : K), t, 0, 1)) k) (parMu A B k)) =
      parMu (gmul (1, t, 0, 1) A) (gmul (1, t, 0, 1) B) := by
    funext k; fin_cases k <;> rfl
  rw [hsrc, u0Transl_eq_cubePull (udp_polyMA_u0MiwaPoly a b), udp_cubePull_cubePull, hμ] at hP'
  obtain ⟨g1, g2, g3⟩ := coeff_pair_u0Transl_u0MiwaPoly t' a' b'
  obtain ⟨h1, h2', h3⟩ := coeff_pair_cubePull_u0MiwaPoly a b (gmul (1, t, 0, 1) A)
    (gmul (1, t, 0, 1) B)
  rw [hP', coeff_C_mul, h1] at g1
  rw [hP', coeff_C_mul, h2'] at g2
  rw [hP', coeff_C_mul, h3] at g3
  exact udp_ratio_alg h2 g1.symm g2.symm g3.symm

/-- **The Miwa ratio is an invariant of the declared relation** (infinite `K`, `2 ≠ 0`).
Project-local; not a classification of the (1a) strata. -/
theorem u0DeclEquiv_miwa_ratio [Infinite K] (h2 : (2 : K) ≠ 0) {t a b t' a' b' : K}
    (h : U0DeclEquiv (evalP (u0Transl t (u0MiwaPoly a b)))
      (evalP (u0Transl t' (u0MiwaPoly a' b')))) : a' * b = a * b' :=
  miwa_ratio_of_parOrbit h2 (parOrbit_of_u0DeclEquiv (udp_polyMA_u0Transl_u0MiwaPoly t a b)
    (udp_polyMA_u0Transl_u0MiwaPoly t' a' b') h)

/-- **Proportional Miwa parameters at equal translation are declared-equivalent** (one scalar
step). Project-local. -/
theorem u0DeclEquiv_miwa_of_ratio {t a b a' b' : K} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : a' * b = a * b') :
    U0DeclEquiv (evalP (u0Transl t (u0MiwaPoly a b))) (evalP (u0Transl t (u0MiwaPoly a' b'))) := by
  obtain ⟨l, hl, rfl, rfl⟩ : ∃ l : K, l ≠ 0 ∧ a' = l * a ∧ b' = l * b := by
    refine ⟨a' / a, div_ne_zero ha' ha, by field_simp, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    linear_combination -h
  have hM : u0MiwaPoly (l * a) (l * b) = C l * u0MiwaPoly a b := by
    simp only [u0MiwaPoly, C_mul]; ring
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (udp_polyMA_u0Transl_u0MiwaPoly t a b),
    multiAffine_evalP (udp_polyMA_u0Transl_u0MiwaPoly t _ _), Or.inl ⟨l, hl, ?_⟩⟩
  funext f
  simp [evalP, hM, u0Transl, map_mul]

/-- **At equal translation the Miwa ratio is a complete invariant of the declared relation**
(infinite `K`, `2 ≠ 0`, `a, a' ≠ 0`). Project-local; different translations are not covered. -/
theorem u0DeclEquiv_miwa_iff [Infinite K] (h2 : (2 : K) ≠ 0) {t a b a' b' : K} (ha : a ≠ 0)
    (ha' : a' ≠ 0) :
    U0DeclEquiv (evalP (u0Transl t (u0MiwaPoly a b))) (evalP (u0Transl t (u0MiwaPoly a' b'))) ↔
      a' * b = a * b' :=
  ⟨u0DeclEquiv_miwa_ratio h2, u0DeclEquiv_miwa_of_ratio ha ha'⟩

end Miwa

/-! ## Project-local Mathlib supplement — coefficients of a cube pullback -/

section Coeff

/-- **Squarefree coefficients of a cube pullback**: with `μ k = (u_k, v_k, w_k, z_k)`, the
coefficient at `T` is `∑_S P_S ∏_k π_k(S, T)`, where `π_k` is `u_k, v_k, w_k, z_k` according to
`k ∈ S`, `k ∈ T`. Project-local. -/
theorem coeff_cubePull (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K)
    (T : Finset (Fin 8)) :
    (cubePull P μ).coeff (Multiaffine.squarefreeExponent T) =
      ∑ S : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S) *
        ∏ k, (if k ∈ S then (if k ∈ T then (μ k).1 else (μ k).2.1)
          else (if k ∈ T then (μ k).2.2.1 else (μ k).2.2.2)) := by
  rw [udp_cubePull_eq_sum, coeff_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [coeff_C_mul, udp_coeff_prod_affine, udp_prod_ite]
  congr 1
  refine prod_congr rfl fun k _ ↦ ?_
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp [hS, hT]

/-- **Slot elimination**: for `k ∉ T`, `z_k c_{T ∪ {k}} - w_k c_T` is `gdet (μ k)` times the part
of the coefficient formula from the supports containing `k`, with the slot-`k` factor removed.
Project-local. -/
theorem coeff_cubePull_slot (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K)
    {T : Finset (Fin 8)} {k : Fin 8} (hk : k ∉ T) :
    (μ k).2.2.2 * (cubePull P μ).coeff (Multiaffine.squarefreeExponent (insert k T)) -
        (μ k).2.2.1 * (cubePull P μ).coeff (Multiaffine.squarefreeExponent T) =
      gdet (μ k) * ∑ S ∈ Finset.univ.filter (k ∈ ·), P.coeff (Multiaffine.squarefreeExponent S) *
        ∏ j ∈ Finset.univ.erase k, (if j ∈ S then (if j ∈ T then (μ j).1 else (μ j).2.1)
          else (if j ∈ T then (μ j).2.2.1 else (μ j).2.2.2)) := by
  rw [coeff_cubePull, coeff_cubePull, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k)]
  have he : ∏ j ∈ univ.erase k, (if j ∈ S then (if j ∈ insert k T then (μ j).1 else (μ j).2.1)
      else (if j ∈ insert k T then (μ j).2.2.1 else (μ j).2.2.2)) =
      ∏ j ∈ univ.erase k, (if j ∈ S then (if j ∈ T then (μ j).1 else (μ j).2.1)
        else (if j ∈ T then (μ j).2.2.1 else (μ j).2.2.2)) :=
    prod_congr rfl fun j hj ↦ by simp [mem_insert, ne_of_mem_erase hj]
  rw [he]
  by_cases hS : k ∈ S
  · simp only [hS, hk, mem_insert_self, ↓reduceIte, gdet]; ring
  · simp only [hS, hk, mem_insert_self, ↓reduceIte]; ring

end Coeff

/-! ## Project-local Mathlib supplement — the edge family -/

section Edge

/-- **The edge polynomial is fixed by `ρ = Symmetry.gen 2`**. Project-local. -/
theorem rename_gen_two_u0EdgeQuad (a b c : K) :
    rename (Symmetry.gen 2) (u0EdgeQuad a b c) = u0EdgeQuad a b c := by
  simp only [u0EdgeQuad, map_add, map_sub, map_mul, rename_C, rename_X]
  show (C a * X 0 + C b * X 2 + C c) * (C b * X 7 + C a * X 5 + C c) -
    (C a * X 3 + C b * X 6 + C c) * (C a * X 1 + C b * X 4 + C c) = _
  ring

/-- The product `∏_k π_k(S, T)` of the coefficient formula. -/
private def udp_pi (μ : Fin 8 → K × K × K × K) (S T : Finset (Fin 8)) : K :=
  ∏ k, if k ∈ T then (if k ∈ S then (μ k).1 else (μ k).2.2.1)
    else (if k ∈ S then (μ k).2.1 else (μ k).2.2.2)

private theorem udp_coeff_pull_pair {i j : Fin 8} (hij : i ≠ j) (μ : Fin 8 → K × K × K × K)
    (R : Finset (Fin 8)) :
    (cubePull (X i * X j) μ).coeff (Multiaffine.squarefreeExponent R) = udp_pi μ {i, j} R :=
  udp_coeff_cubePull_pair hij μ R

private theorem udp_coeff_pull_X (i : Fin 8) (μ : Fin 8 → K × K × K × K) (R : Finset (Fin 8)) :
    (cubePull (X i) μ).coeff (Multiaffine.squarefreeExponent R) = udp_pi μ {i} R := by
  rw [← prod_singleton X i, udp_cubePull_monomial, udp_T, udp_coeff_prod_affine, udp_prod_ite]
  rfl

/-- The edge polynomial as a combination of squarefree monomials (the constants cancel). -/
private theorem udp_edge_expand (a b c : K) :
    u0EdgeQuad a b c =
      C (a * b) * (X 0 * X 7) + C (a ^ 2) * (X 0 * X 5) + C (a * c) * X 0 +
        C (b ^ 2) * (X 2 * X 7) + C (a * b) * (X 2 * X 5) + C (b * c) * X 2 + C (b * c) * X 7 +
        C (a * c) * X 5 -
      (C (a ^ 2) * (X 1 * X 3) + C (a * b) * (X 1 * X 6) + C (a * c) * X 1 +
        C (a * b) * (X 3 * X 4) + C (b ^ 2) * (X 4 * X 6) + C (b * c) * X 4 + C (a * c) * X 3 +
        C (b * c) * X 6) := by
  simp only [u0EdgeQuad, C_mul, C_pow]
  ring

/-- Squarefree coefficients of an edge pullback, monomial by monomial. -/
private theorem udp_coeff_edge (a b c : K) (μ : Fin 8 → K × K × K × K) (T : Finset (Fin 8)) :
    (cubePull (u0EdgeQuad a b c) μ).coeff (Multiaffine.squarefreeExponent T) =
      a * b * udp_pi μ {0, 7} T + a ^ 2 * udp_pi μ {0, 5} T + a * c * udp_pi μ {0} T +
        b ^ 2 * udp_pi μ {2, 7} T + a * b * udp_pi μ {2, 5} T + b * c * udp_pi μ {2} T +
        b * c * udp_pi μ {7} T + a * c * udp_pi μ {5} T -
      (a ^ 2 * udp_pi μ {1, 3} T + a * b * udp_pi μ {1, 6} T + a * c * udp_pi μ {1} T +
        a * b * udp_pi μ {3, 4} T + b ^ 2 * udp_pi μ {4, 6} T + b * c * udp_pi μ {4} T +
        a * c * udp_pi μ {3} T + b * c * udp_pi μ {6} T) := by
  rw [udp_edge_expand]
  simp only [udp_cubePull_add, udp_cubePull_sub, cubePull_C_mul, udp_coeff_add, coeff_sub,
    coeff_C_mul, udp_coeff_pull_X,
    udp_coeff_pull_pair (show (0 : Fin 8) ≠ 7 by decide) μ,
    udp_coeff_pull_pair (show (0 : Fin 8) ≠ 5 by decide) μ,
    udp_coeff_pull_pair (show (2 : Fin 8) ≠ 7 by decide) μ,
    udp_coeff_pull_pair (show (2 : Fin 8) ≠ 5 by decide) μ,
    udp_coeff_pull_pair (show (1 : Fin 8) ≠ 3 by decide) μ,
    udp_coeff_pull_pair (show (1 : Fin 8) ≠ 6 by decide) μ,
    udp_coeff_pull_pair (show (3 : Fin 8) ≠ 4 by decide) μ,
    udp_coeff_pull_pair (show (4 : Fin 8) ≠ 6 by decide) μ]

/-- A coefficient at a squarefree exponent of size `≥ 3` vanishes in total degree `≤ 2`. -/
private theorem udp_coeff_eq_zero_of_card {R : MvPolynomial (Fin 8) K} (hR : R.totalDegree ≤ 2)
    {T : Finset (Fin 8)} (hT : 3 ≤ T.card) : R.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  by_contra hc
  have h := le_totalDegree (mem_support_iff.mpr hc)
  have hs : (Multiaffine.squarefreeExponent T).sum (fun _ e ↦ e) = T.card := by
    rw [Finsupp.sum, Multiaffine.squarefreeExponent_support]
    simp [Multiaffine.squarefreeExponent_apply]
  omega

/-- The four slot-`0` identities of the edge certificate. -/
private theorem udp_edge_slot0 (a b c α β γ δ α' β' γ' δ' : K) :
    let c' := fun T ↦ (cubePull (u0EdgeQuad a b c) (parMu (α, β, γ, δ) (α', β', γ', δ'))).coeff
      (Multiaffine.squarefreeExponent T)
    (δ * c' {0, 4, 5, 6} - γ * c' {4, 5, 6} =
        (α * δ - β * γ) * a * γ ^ 2 * δ' ^ 3 * (b * γ * β' + (a * α + c * γ) * δ')) ∧
      (δ * c' {0, 4, 5, 6, 7} - γ * c' {4, 5, 6, 7} =
        (α * δ - β * γ) * a * γ ^ 2 * δ' ^ 3 * (b * γ * α' + (a * α + c * γ) * γ')) ∧
      (δ * c' {0, 1, 2, 3, 4, 5, 6} - γ * c' {1, 2, 3, 4, 5, 6} =
        (α * δ - β * γ) * a * γ ^ 2 * γ' ^ 3 * (b * γ * β' + (a * α + c * γ) * δ')) ∧
      (δ * c' {0, 1, 2, 3, 4, 5, 6, 7} - γ * c' {1, 2, 3, 4, 5, 6, 7} =
        (α * δ - β * γ) * a * γ ^ 2 * γ' ^ 3 * (b * γ * α' + (a * α + c * γ) * γ')) := by
  intro c'
  simp only [c', udp_coeff_edge, udp_pi, Fin.prod_univ_eight, parMu]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- The four slot-`2` identities of the edge certificate. -/
private theorem udp_edge_slot2 (a b c α β γ δ α' β' γ' δ' : K) :
    let c' := fun T ↦ (cubePull (u0EdgeQuad a b c) (parMu (α, β, γ, δ) (α', β', γ', δ'))).coeff
      (Multiaffine.squarefreeExponent T)
    (δ' * c' {1, 2, 3, 7} - γ' * c' {1, 3, 7} =
        (α' * δ' - β' * γ') * b * γ' ^ 2 * δ ^ 3 * (a * γ' * β + (b * α' + c * γ') * δ)) ∧
      (δ' * c' {1, 2, 3, 5, 7} - γ' * c' {1, 3, 5, 7} =
        (α' * δ' - β' * γ') * b * γ' ^ 2 * δ ^ 3 * (a * γ' * α + (b * α' + c * γ') * γ)) ∧
      (δ' * c' {0, 1, 2, 3, 4, 6, 7} - γ' * c' {0, 1, 3, 4, 6, 7} =
        (α' * δ' - β' * γ') * b * γ' ^ 2 * γ ^ 3 * (a * γ' * β + (b * α' + c * γ') * δ)) ∧
      (δ' * c' {0, 1, 2, 3, 4, 5, 6, 7} - γ' * c' {0, 1, 3, 4, 5, 6, 7} =
        (α' * δ' - β' * γ') * b * γ' ^ 2 * γ ^ 3 * (a * γ' * α + (b * α' + c * γ') * γ)) := by
  intro c'
  simp only [c', udp_coeff_edge, udp_pi, Fin.prod_univ_eight, parMu]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- The determinant step of the edge certificate: from the four vanishing slot identities,
`γ = 0`. -/
private theorem udp_edge_det_step {a b γ α' β' γ' δ' ℓ D : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hD : D ≠ 0) (hB : α' * δ' - β' * γ' ≠ 0)
    (h1 : D * a * γ ^ 2 * δ' ^ 3 * (b * γ * β' + ℓ * δ') = 0)
    (h2 : D * a * γ ^ 2 * δ' ^ 3 * (b * γ * α' + ℓ * γ') = 0)
    (h3 : D * a * γ ^ 2 * γ' ^ 3 * (b * γ * β' + ℓ * δ') = 0)
    (h4 : D * a * γ ^ 2 * γ' ^ 3 * (b * γ * α' + ℓ * γ') = 0) : γ = 0 := by
  by_contra hγ
  have hk : D * a * γ ^ 2 ≠ 0 := by positivity
  have hF : b * γ * β' + ℓ * δ' = 0 ∧ b * γ * α' + ℓ * γ' = 0 := by
    by_cases hd : δ' = 0
    · have hg : γ' ≠ 0 := fun hg ↦ hB (by rw [hd, hg]; ring)
      have hg3 : D * a * γ ^ 2 * γ' ^ 3 ≠ 0 := by positivity
      exact ⟨(mul_eq_zero.mp h3).resolve_left hg3, (mul_eq_zero.mp h4).resolve_left hg3⟩
    · have hd3 : D * a * γ ^ 2 * δ' ^ 3 ≠ 0 := by positivity
      exact ⟨(mul_eq_zero.mp h1).resolve_left hd3, (mul_eq_zero.mp h2).resolve_left hd3⟩
  have h : b * γ * (α' * δ' - β' * γ') = 0 := by linear_combination δ' * hF.2 - γ' * hF.1
  exact hB ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hb hγ))

/-- **Degree `≤ 2` forces parity-triangular matrices** for the edge family: if
`cubePull (u0EdgeQuad a b c) (parMu A B)` has total degree at most two, with `a, b ≠ 0` and
invertible `A`, `B`, then the lower-left entries of `A` and `B` vanish. Project-local. -/
theorem lowerLeft_eq_zero_of_u0EdgeQuad {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {A B : K × K × K × K} (hA : gdet A ≠ 0) (hB : gdet B ≠ 0)
    (hd : (cubePull (u0EdgeQuad a b c) (parMu A B)).totalDegree ≤ 2) :
    A.2.2.1 = 0 ∧ B.2.2.1 = 0 := by
  obtain ⟨α, β, γ, δ⟩ := A
  obtain ⟨α', β', γ', δ'⟩ := B
  simp only [gdet] at hA hB
  have z := fun (T : Finset (Fin 8)) (hT : 3 ≤ T.card) ↦ udp_coeff_eq_zero_of_card hd hT
  obtain ⟨e1, e2, e3, e4⟩ := udp_edge_slot0 a b c α β γ δ α' β' γ' δ'
  obtain ⟨f1, f2, f3, f4⟩ := udp_edge_slot2 a b c α β γ δ α' β' γ' δ'
  simp (disch := decide) only [z, mul_zero, sub_zero] at e1 e2 e3 e4 f1 f2 f3 f4
  refine ⟨udp_edge_det_step ha hb hA hB (ℓ := a * α + c * γ) e1.symm e2.symm e3.symm e4.symm, ?_⟩
  exact udp_edge_det_step (γ := γ') (α' := α) (β' := β) (γ' := γ) (δ' := δ)
    (ℓ := b * α' + c * γ') hb ha hB hA f1.symm f2.symm f3.symm f4.symm

/-- The singleton exponent as a squarefree exponent. -/
private theorem udp_sqf_single (i : Fin 8) :
    Finsupp.single i 1 = Multiaffine.squarefreeExponent {i} := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases hi : i = v
  · subst hi; simp
  · simp [hi, Ne.symm hi]

/-- **Five coefficients of a parity-triangular edge pullback**: with `γ = γ' = 0`, the
coefficients of `cubePull (u0EdgeQuad a b c) (parMu (α, β, 0, δ) (α', β', 0, δ'))` at `X₀X₅`,
`X₄X₆`, `X₀X₇`, `X₀`, `X₁`. Project-local. -/
theorem coeff_cubePull_u0EdgeQuad_tri (a b c α β δ α' β' δ' : K) :
    (cubePull (u0EdgeQuad a b c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 0 1 + Finsupp.single 5 1) = a ^ 2 * α ^ 2 * δ ^ 2 * δ' ^ 4 ∧
      (cubePull (u0EdgeQuad a b c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 4 1 + Finsupp.single 6 1) = -(b ^ 2 * α ^ 2 * δ ^ 2 * δ' ^ 4) ∧
      (cubePull (u0EdgeQuad a b c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 0 1 + Finsupp.single 7 1) = a * b * α * α' * δ ^ 3 * δ' ^ 3 ∧
      (cubePull (u0EdgeQuad a b c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 0 1) =
          a * α * δ ^ 2 * δ' ^ 3 * (b * δ * β' + a * β * δ' + c * δ * δ') ∧
      (cubePull (u0EdgeQuad a b c) (parMu (α, β, 0, δ) (α', β', 0, δ'))).coeff
        (Finsupp.single 1 1) =
          -(a * α' * δ ^ 3 * δ' ^ 2 * (a * δ * β' + b * β * δ' + c * δ * δ')) := by
  rw [udp_sqf_pair (by decide), udp_sqf_pair (by decide), udp_sqf_pair (by decide),
    udp_sqf_single, udp_sqf_single]
  simp only [udp_coeff_edge, udp_pi, Fin.prod_univ_eight, parMu]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- The edge polynomial is its own identity pullback, in parity-constant form. -/
private theorem udp_u0EdgeQuad_eq_pull (a b c : K) :
    u0EdgeQuad a b c = cubePull (u0EdgeQuad a b c) (parMu (1, 0, 0, 1) (1, 0, 0, 1)) := by
  rw [udp_parMu_one, cubePull_id (polyMA_u0EdgeQuad a b c)]

/-- The coefficients of a `ParOrbit` partner of an edge polynomial: triangular data and the five
coefficient equations. -/
private theorem udp_edge_parOrbit_data {a b c a' b' c' : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ParOrbit (u0EdgeQuad a b c) (u0EdgeQuad a' b' c')) :
    ∃ κ α β δ α' β' δ' : K, κ ≠ 0 ∧ α ≠ 0 ∧ δ ≠ 0 ∧ α' ≠ 0 ∧ δ' ≠ 0 ∧
      a' ^ 2 = κ * (a ^ 2 * α ^ 2 * δ ^ 2 * δ' ^ 4) ∧
      -b' ^ 2 = κ * -(b ^ 2 * α ^ 2 * δ ^ 2 * δ' ^ 4) ∧
      a' * b' = κ * (a * b * α * α' * δ ^ 3 * δ' ^ 3) ∧
      a' * c' = κ * (a * α * δ ^ 2 * δ' ^ 3 * (b * δ * β' + a * β * δ' + c * δ * δ')) ∧
      -(a' * c') = κ * -(a * α' * δ ^ 3 * δ' ^ 2 * (a * δ * β' + b * β * δ' + c * δ * δ')) := by
  obtain ⟨κ, hκ, e, A, B, hA, hB, hP'⟩ := h
  have hsrc : cond e (rename (Symmetry.gen 2) (u0EdgeQuad a b c)) (u0EdgeQuad a b c) =
      u0EdgeQuad a b c := by
    cases e
    · rfl
    · exact rename_gen_two_u0EdgeQuad a b c
  rw [hsrc] at hP'
  have hR : cubePull (u0EdgeQuad a b c) (parMu A B) = C κ⁻¹ * u0EdgeQuad a' b' c' := by
    rw [hP', ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  have hd : (cubePull (u0EdgeQuad a b c) (parMu A B)).totalDegree ≤ 2 := by
    rw [hR]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_u0EdgeQuad_le a' b' c'
  obtain ⟨hγ, hγ'⟩ := lowerLeft_eq_zero_of_u0EdgeQuad ha hb hA hB hd
  obtain ⟨α, β, γ, δ⟩ := A
  obtain ⟨α', β', γ', δ'⟩ := B
  simp only at hγ hγ'
  subst hγ hγ'
  simp only [gdet, mul_zero, sub_zero] at hA hB
  obtain ⟨g1, g2, g3, g4, g5⟩ := coeff_cubePull_u0EdgeQuad_tri a b c α β δ α' β' δ'
  obtain ⟨t1, t2, t3, t4, t5⟩ := coeff_cubePull_u0EdgeQuad_tri a' b' c' 1 0 1 1 0 1
  rw [← udp_u0EdgeQuad_eq_pull, hP', coeff_C_mul] at t1 t2 t3 t4 t5
  rw [g1] at t1; rw [g2] at t2; rw [g3] at t3; rw [g4] at t4; rw [g5] at t5
  refine ⟨κ, α, β, δ, α', β', δ', hκ, left_ne_zero_of_mul hA, right_ne_zero_of_mul hA,
    left_ne_zero_of_mul hB, right_ne_zero_of_mul hB, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -t1
  · linear_combination -t2
  · linear_combination -t3
  · linear_combination -t4
  · linear_combination -t5

/-- **The squared edge ratio is a `ParOrbit` invariant**: `a'² b² = a² b'²`. Project-local;
`ParOrbit` contains the declared relation. -/
theorem edge_ratio_sq_of_parOrbit {a b c a' b' c' : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (_ha' : a' ≠ 0) (_hb' : b' ≠ 0) (h : ParOrbit (u0EdgeQuad a b c) (u0EdgeQuad a' b' c')) :
    a' ^ 2 * b ^ 2 = a ^ 2 * b' ^ 2 := by
  obtain ⟨κ, α, β, δ, α', β', δ', -, -, -, -, -, h1, h2, -, -, -⟩ := udp_edge_parOrbit_data ha hb h
  linear_combination b ^ 2 * h1 + a ^ 2 * h2

/-- **On the line `b = -a`, the alternative `c = 0` / `c ≠ 0` is a `ParOrbit` invariant**
(`2 ≠ 0`). Project-local; `ParOrbit` contains the declared relation. -/
theorem edge_c_iff_of_parOrbit (h2 : (2 : K) ≠ 0) {a c a' c' : K} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ParOrbit (u0EdgeQuad a (-a) c) (u0EdgeQuad a' (-a') c')) : c = 0 ↔ c' = 0 := by
  obtain ⟨κ, α, β, δ, α', β', δ', hκ, hα, hδ, hα', hδ', h1, -, h3, h4, h5⟩ :=
    udp_edge_parOrbit_data ha (neg_ne_zero.mpr ha) h
  have hr0 : κ * a ^ 2 * α * δ ^ 2 * δ' ^ 3 * (α' * δ - α * δ') = 0 := by
    linear_combination h3 + h1
  have hP0 : κ * a ^ 2 * α * δ ^ 2 * δ' ^ 3 ≠ 0 := by positivity
  have hr : α' * δ = α * δ' := sub_eq_zero.mp ((mul_eq_zero.mp hr0).resolve_left hP0)
  have hw0 : 2 * (κ * a ^ 2 * α * δ ^ 2 * δ' ^ 3) * (β * δ' - δ * β') = 0 := by
    linear_combination -h4 - h5 + κ * a * δ ^ 2 * δ' ^ 2 * (a * δ * β' + -a * β * δ' + c * δ * δ') * hr
  have hw : β * δ' - δ * β' = 0 :=
    (mul_eq_zero.mp hw0).resolve_left (mul_ne_zero h2 hP0)
  have hc : a' * c' = κ * a * α * δ ^ 3 * δ' ^ 4 * c := by
    linear_combination h4 + κ * a ^ 2 * α * δ ^ 2 * δ' ^ 3 * hw
  have hk : κ * a * α * δ ^ 3 * δ' ^ 4 ≠ 0 := by positivity
  constructor
  · intro h0
    rw [h0, mul_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left ha'
  · intro h0
    rw [h0, mul_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hk

/-- **The squared edge ratio is an invariant of the declared relation** (infinite `K`).
Project-local; necessity only, not a classification. -/
theorem u0DeclEquiv_edge_ratio_sq [Infinite K] {a b c a' b' c' : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (h : U0DeclEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad a' b' c'))) :
    a' ^ 2 * b ^ 2 = a ^ 2 * b' ^ 2 :=
  edge_ratio_sq_of_parOrbit ha hb ha' hb'
    (parOrbit_of_u0DeclEquiv (polyMA_u0EdgeQuad a b c) (polyMA_u0EdgeQuad a' b' c') h)

/-- **On the line `b = -a`, the alternative `c = 0` / `c ≠ 0` is an invariant of the declared
relation** (infinite `K`, `2 ≠ 0`). Project-local; necessity only, not a classification. -/
theorem u0DeclEquiv_edge_c_iff [Infinite K] (h2 : (2 : K) ≠ 0) {a c a' c' : K} (ha : a ≠ 0)
    (ha' : a' ≠ 0)
    (h : U0DeclEquiv (evalP (u0EdgeQuad a (-a) c)) (evalP (u0EdgeQuad a' (-a') c'))) :
    c = 0 ↔ c' = 0 :=
  edge_c_iff_of_parOrbit h2 ha ha'
    (parOrbit_of_u0DeclEquiv (polyMA_u0EdgeQuad _ _ _) (polyMA_u0EdgeQuad _ _ _) h)

end Edge

end

end IntegrableSystems.CubeType
