module

public import IntegrableSystems.Classification.CubeTypeU0SeparateMain

/-!
# Exactly three `MobEquiv` classes in the `U₀` degree-`≤ 2` families

Blueprint chapter `Classification_CubeTypeU0SeparateClasses`.

* `mobEquiv_u0EdgeQuad_zero`, `mobEquiv_u0EdgeQuad_unit`: the edge parameter `c` is a per-slot
  translation, so the edge family is a single `MobEquiv` class.
* `u0Rep`, `u0Family_u0Rep`, `mobEquiv_u0Rep_of_u0Family`, `mobEquiv_iff_u0Kind_eq`,
  `mobEquiv_u0Rep_iff`, `mobEquiv_u0EdgeQuad_one_zero`: exactly three `MobEquiv` classes.
* `u0Quad_classification_mobEquiv`: each generically agreeing member of the irreducible,
  full-support, degree-`≤ 2` stratum is `MobEquiv` to exactly one representative.

Scope: every statement concerns `MobEquiv` (an independent Möbius map per slot and all renamings
of the eight slots), which is LARGER than the declared relation. Nothing here identifies parameters
for the declared relation, classifies the (1a) strata modulo `G`, says anything in total degree
`≥ 3`, is N2/O2-complete, or is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the edge parameter is a slot translation -/

section EdgeZero

/-- An affine-slot cube pullback `(u_k, v_k, 0, 1)` of a multi-affine polynomial is the
substitution `X_k ↦ u_k X_k + v_k`. -/
private theorem usc_cubePull_affine {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (u v : Fin 8 → K) :
    cubePull P (fun k ↦ (u k, v k, 0, 1)) = aeval (fun k ↦ C (u k) * X k + C (v k)) P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

/-- `P ~ aeval (X_k ↦ u_k X_k + v_k) P` for multi-affine `P` and all `u_k ≠ 0`. -/
private theorem usc_mobEquiv_aeval {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {u : Fin 8 → K}
    (hu : ∀ k, u k ≠ 0) (v : Fin 8 → K) :
    MobEquiv P (aeval (fun k ↦ C (u k) * X k + C (v k)) P) := by
  rw [← usc_cubePull_affine hP]
  exact mobEquiv_cubePull hP fun k ↦ by simp [gdet, hu k]

/-- **The edge parameter is a per-slot translation**: `u0EdgeQuad a b 0 ~ u0EdgeQuad a b c`.
Project-local; about `MobEquiv`, NOT the declared relation. -/
theorem mobEquiv_u0EdgeQuad_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    MobEquiv (u0EdgeQuad a b 0) (u0EdgeQuad a b c) := by
  have h := usc_mobEquiv_aeval (polyMA_u0EdgeQuad a b 0) (u := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    ![c / a, c / a, 0, c / a, 0, 0, 0, c / b]
  have hA : C a * C (c / a) = (C c : MvPolynomial (Fin 8) K) := by
    rw [← C_mul, mul_div_cancel₀ c ha]
  have hB : C b * C (c / b) = (C c : MvPolynomial (Fin 8) K) := by
    rw [← C_mul, mul_div_cancel₀ c hb]
  have e : aeval (fun k ↦ C ((fun _ ↦ (1 : K)) k) * X k +
      C (![c / a, c / a, 0, c / a, 0, 0, 0, c / b] k)) (u0EdgeQuad a b 0) = u0EdgeQuad a b c := by
    simp [u0EdgeQuad]
    linear_combination (C b * X 7 + C a * X 5 + C b * C (c / b) -
        (C a * X 1 + C b * X 4 + C a * X 3 + C b * X 6 + C c + C a * C (c / a))) * hA +
      (C a * X 0 + C b * X 2 + C c) * hB
  rw [e] at h
  exact h

/-- **Every edge quadric is equivalent to the unit one**: `u0EdgeQuad a b c ~ u0EdgeQuad 1 1 0`.
Project-local; about `MobEquiv`, NOT the declared relation. -/
theorem mobEquiv_u0EdgeQuad_unit {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    MobEquiv (u0EdgeQuad a b c) (u0EdgeQuad 1 1 0) :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (mobEquiv_u0EdgeQuad_zero ha hb c))
    (mobEquiv_u0EdgeQuad_norm ha hb 0)

end EdgeZero

/-! ## Representatives and the three classes -/

section Classes

/-- **Family representatives**: `∑ᵢ Xᵢ`, the unit Miwa polynomial and the unit edge quadric.
Project-local (chapter `Classification_CubeTypeU0SeparateClasses`). -/
def u0Rep : U0Kind → MvPolynomial (Fin 8) K
  | .affine => ∑ i : Fin 8, X i
  | .miwa => u0MiwaPoly 1 1
  | .edge => u0EdgeQuad 1 1 0

private theorem usc_totalDegree_sum_X :
    (∑ i : Fin 8, (X i : MvPolynomial (Fin 8) K)).totalDegree ≤ 1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ (totalDegree_X (R := K) i).le)

private theorem usc_coeff_sum_X (i : Fin 8) :
    (∑ j : Fin 8, (X j : MvPolynomial (Fin 8) K)).coeff (Finsupp.single i 1) = 1 := by
  simp [coeff_X, Finsupp.single_eq_single_iff]

/-- **Representatives lie in their families.** Project-local. -/
theorem u0Family_u0Rep (k : U0Kind) : U0Family k (u0Rep (K := K) k) := by
  cases k with
  | affine =>
    refine ⟨usc_totalDegree_sum_X, ?_, fun i ↦ ?_⟩
    · simp only [RankOne, u0Rep, usc_coeff_sum_X]; simp
    · simp [u0Rep]
  | miwa => exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, (u0Transl_zero _).symm⟩
  | edge => exact ⟨1, 1, 1, 0, one_ne_zero, one_ne_zero, one_ne_zero, by simp [u0Rep]⟩

/-- **Every family member is `MobEquiv` to its representative.** Project-local; about `MobEquiv`,
NOT the declared relation. -/
theorem mobEquiv_u0Rep_of_u0Family {k : U0Kind} {R : MvPolynomial (Fin 8) K} (h : U0Family k R) :
    MobEquiv R (u0Rep k) := by
  cases k with
  | affine => exact mobEquiv_affine_sum h.1 h.2.2
  | miwa =>
    obtain ⟨t, a, b, ha, hb, rfl⟩ := h
    exact mobEquiv_miwaTransl_norm ha hb t
  | edge =>
    obtain ⟨κ, a, b, c, hκ, ha, hb, rfl⟩ := h
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (mobEquiv_C_mul (polyMA_u0EdgeQuad a b c) hκ))
      (mobEquiv_u0EdgeQuad_unit ha hb c)

/-- **Two family members are `MobEquiv` iff they have the same kind.** Project-local; about
`MobEquiv` (larger than the declared relation). -/
theorem mobEquiv_iff_u0Kind_eq {k l : U0Kind} {R R' : MvPolynomial (Fin 8) K}
    (hR : U0Family k R) (hR' : U0Family l R') : MobEquiv R R' ↔ k = l := by
  refine ⟨u0Kind_eq_of_mobEquiv hR hR', ?_⟩
  rintro rfl
  exact Relation.EqvGen.trans _ _ _ (mobEquiv_u0Rep_of_u0Family hR)
    (Relation.EqvGen.symm _ _ (mobEquiv_u0Rep_of_u0Family hR'))

/-- **Exactly three `MobEquiv` classes**: the representatives are pairwise inequivalent.
Project-local; about `MobEquiv` (larger than the declared relation). -/
theorem mobEquiv_u0Rep_iff (k l : U0Kind) : MobEquiv (u0Rep (K := K) k) (u0Rep l) ↔ k = l :=
  mobEquiv_iff_u0Kind_eq (u0Family_u0Rep k) (u0Family_u0Rep l)

/-- **`c = 1` and `c = 0` edge quadrics are `MobEquiv`** (over any field). Project-local; about
`MobEquiv`, NOT the declared relation. -/
theorem mobEquiv_u0EdgeQuad_one_zero : MobEquiv (u0EdgeQuad (1 : K) 1 1) (u0EdgeQuad 1 1 0) :=
  mobEquiv_u0EdgeQuad_unit one_ne_zero one_ne_zero 1

end Classes

/-! ## The `U₀` degree-`≤ 2` stratum modulo `MobEquiv` -/

section Classification

/-- **Classification modulo `MobEquiv`**: over an infinite field, an irreducible, multi-affine,
full-support `R` of total degree `≤ 2` whose evaluation generically agrees is `MobEquiv` to exactly
one of the three representatives. Project-local. `MobEquiv` is LARGER than the declared relation
and does not preserve the degree bound or generic agreement; not a classification of the (1a)
strata modulo `G`, nothing in total degree `≥ 3`, not N2/O2-complete, not BHCC. -/
theorem u0Quad_classification_mobEquiv [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hga : GenericAgree (evalP R)) : ∃! k : U0Kind, MobEquiv R (u0Rep k) := by
  obtain ⟨k, ⟨R', hk, hdecl⟩, -⟩ := u0Quad_classification_mod_decl hirr hR hd hv hga
  have hRk : MobEquiv R (u0Rep k) := Relation.EqvGen.trans _ _ _
    (mobEquiv_of_u0DeclEquiv hR hk.polyMA hdecl) (mobEquiv_u0Rep_of_u0Family hk)
  refine ⟨k, hRk, fun l hl ↦ ?_⟩
  exact ((mobEquiv_u0Rep_iff l k).mp
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hRk))

end Classification

end

end IntegrableSystems.CubeType
