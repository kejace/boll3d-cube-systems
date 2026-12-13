module

public import IntegrableSystems.Classification.CubeTypeU0DeclIff
public import IntegrableSystems.Classification.CubeTypeU0DeclAffine

/-!
# The degree-two `U₀` moduli modulo the declared relation

Blueprint chapter `Classification_CubeTypeU0DeclModuli`.

* `ComOrbit`, `comOrbit_refl`, `comOrbit_symm`, `comOrbit_trans`: the common orbit (a nonzero
  scalar times a pullback by ONE invertible matrix at all eight slots, after an optional renaming
  by `ρ = Symmetry.gen 2`); an equivalence on multi-affine polynomials.
* `SignHom`, `signHom_twist`, `comOrbit_or_signHom_of_u0DeclStep`, `comOrbit_of_u0DeclEquiv`: a
  declared step leaves the common orbit only through the checkerboard twist, which needs both ends
  sign-homogeneous; so a declared class without sign-homogeneous members of the common orbit lies
  in the common orbit (infinite `K`).
* `coeff_signHom`, `coeff_cubePull_const_u0AffPoly`, `AffEss`, `not_signHom_of_comOrbit_affEss`,
  `affEss_data_of_comOrbit`: no member of the common orbit of an essential affine member
  (`(1 + p)(1 + q)(1 + r) = 0`, `c ≠ 0`) is sign-homogeneous; along that orbit `c = 0` and `q` are
  invariant.
* `u0DeclEquiv_affEss_iff`, `u0DeclEquiv_u0AffPoly_iff_full`, `u0DeclEquiv_affine_normal`: the
  unconditional affine iff (closing the gap left by `u0DeclEquiv_u0AffPoly_iff`) and the affine
  normal forms `A_{1,p,q,r,0}`, `A_{1,p,q,r,1}`.
* `u0DeclAlt`, `u0DeclAlt_of_u0Family`, `u0DeclAlt_unique`, `u0DeclAlt_params`, `u0Quad_declAlt`:
  every irreducible full-support multi-affine `GenericAgree` form of total degree `≤ 2` satisfies
  exactly one of five normal-form alternatives, with parameters unique up to equality (Miwa), sign
  (generic edge), `AffOrbit` (translatable affine), `p ↔ r` (essential affine).

Scope: `Infinite K` and `2 ≠ 0` for `not_signHom_of_comOrbit_affEss`, `u0DeclEquiv_affEss_iff`,
`u0DeclEquiv_u0AffPoly_iff_full`, `u0DeclAlt_unique`, `u0DeclAlt_params`, `u0Quad_declAlt`;
`Infinite K` alone for `comOrbit_or_signHom_of_u0DeclStep`, `comOrbit_of_u0DeclEquiv`,
`coeff_signHom`; any field for the `ComOrbit` laws, `signHom_twist`,
`coeff_cubePull_const_u0AffPoly`, `affEss_data_of_comOrbit` and the normal-form sufficiency
(`u0DeclEquiv_affine_normal`, `u0DeclAlt_of_u0Family`). Degree
`≤ 2` `U₀` only. Nothing here is a classification of the (1a) strata modulo `G`, a statement in
total degree `≥ 3`, N2/O2-complete, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the common orbit -/

section ComOrbit

/-- **The common orbit**: `P' = κ · cubePull P_e (fun _ ↦ g)` with `κ ≠ 0`, `gdet g ≠ 0`, and
`P_e` either `P` or its renaming by `ρ = Symmetry.gen 2`. Project-local: `ParOrbit` with equal even
and odd data; it is NOT the declared group. -/
def ComOrbit (P P' : MvPolynomial (Fin 8) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool, ∃ g : K × K × K × K, gdet g ≠ 0 ∧
    P' = C κ * cubePull (cond e (rename (Symmetry.gen 2) P) P) (fun _ ↦ g)

omit [Field K] in
private theorem udm_parMu_same (g : K × K × K × K) : parMu g g = fun _ ↦ g := by
  funext k; fin_cases k <;> rfl

private theorem udm_gdet_one : gdet ((1, 0, 0, 1) : K × K × K × K) ≠ 0 := by simp [gdet]

private theorem udm_rename_rename (P : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (rename (Symmetry.gen 2) P) = P := by
  rw [rename_rename]
  have h : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2)) = id := (Symmetry.gen 2).self_comp_symm
  rw [h, rename_id_apply]

private theorem udm_polyMA_rename {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  exact (affIn_rename (Symmetry.gen 2).injective (affIn_of_polyMA hP w)).degreeOf_le_one

private theorem udm_polyMA_cond {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (e : Bool) :
    PolyMA (cond e (rename (Symmetry.gen 2) P) P) := by
  cases e
  · exact hP
  · exact udm_polyMA_rename hP

/-- Renaming commutes with a common pullback (multi-affine `P`). -/
private theorem udm_cubePull_rename {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (g : K × K × K × K) :
    cubePull (rename (Symmetry.gen 2) P) (fun _ ↦ g) =
      rename (Symmetry.gen 2) (cubePull P (fun _ ↦ g)) := by
  rw [← udm_parMu_same]
  exact cubePull_rename_gen_two hP g g

/-- Renaming the source of a common-orbit pullback. -/
private theorem udm_cond_rename {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (κ : K) (e e' : Bool)
    (g : K × K × K × K) :
    cond e' (rename (Symmetry.gen 2) (C κ * cubePull (cond e (rename (Symmetry.gen 2) P) P)
        (fun _ ↦ g))) (C κ * cubePull (cond e (rename (Symmetry.gen 2) P) P) (fun _ ↦ g)) =
      C κ * cubePull (cond (xor e e') (rename (Symmetry.gen 2) P) P) (fun _ ↦ g) := by
  cases e <;> cases e'
  · rfl
  · simp only [Bool.cond_true, Bool.cond_false, Bool.false_xor, map_mul, rename_C]
    rw [udm_cubePull_rename hP]
  · rfl
  · simp only [Bool.cond_true, Bool.true_xor, Bool.not_true, Bool.cond_false, map_mul, rename_C]
    rw [← udm_cubePull_rename (udm_polyMA_rename hP), udm_rename_rename]

/-- The composition rule for common-orbit data. -/
private theorem udm_comp {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (κ κ' : K)
    (e e' : Bool) (g g' : K × K × K × K) :
    C κ' * cubePull (cond e' (rename (Symmetry.gen 2) (C κ * cubePull (cond e
        (rename (Symmetry.gen 2) P) P) (fun _ ↦ g))) (C κ * cubePull (cond e
        (rename (Symmetry.gen 2) P) P) (fun _ ↦ g))) (fun _ ↦ g') =
      C (κ' * κ) * cubePull (cond (xor e e') (rename (Symmetry.gen 2) P) P)
        (fun _ ↦ gmul g g') := by
  rw [udm_cond_rename hP, cubePull_C_mul, cubePull_cubePull (udm_polyMA_cond hP _), ← mul_assoc,
    ← C_mul]

/-- **The common orbit is reflexive** on multi-affine polynomials. Project-local. -/
theorem comOrbit_refl {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) : ComOrbit P P := by
  refine ⟨1, one_ne_zero, false, (1, 0, 0, 1), udm_gdet_one, ?_⟩
  rw [Bool.cond_false, cubePull_id hP, C_1, one_mul]

/-- **The common orbit is symmetric** (multi-affine source). Project-local. -/
theorem comOrbit_symm {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h : ComOrbit P P') :
    ComOrbit P' P := by
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := h
  have hd : gdet g ^ 8 ≠ 0 := pow_ne_zero 8 hg
  refine ⟨(κ * gdet g ^ 8)⁻¹, inv_ne_zero (mul_ne_zero hκ hd), e, gadj g,
    by rwa [gdet_gadj], ?_⟩
  have hs := cubePull_scalar_all hP (fun _ ↦ gdet g)
  simp only [prod_const, card_univ, Fintype.card_fin] at hs
  rw [udm_comp hP, Bool.xor_self, Bool.cond_false, gmul_gadj, hs, ← mul_assoc, ← C_mul]
  have h1 : (κ * gdet g ^ 8)⁻¹ * κ * gdet g ^ 8 = 1 := by
    field_simp
  rw [h1, C_1, one_mul]

/-- **The common orbit is transitive** (multi-affine source). Project-local. -/
theorem comOrbit_trans {P P' P'' : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h₁ : ComOrbit P P')
    (h₂ : ComOrbit P' P'') : ComOrbit P P'' := by
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := h₁
  obtain ⟨κ', hκ', e', g', hg', rfl⟩ := h₂
  refine ⟨κ' * κ, mul_ne_zero hκ' hκ, xor e e', gmul g g',
    by rw [gdet_gmul]; exact mul_ne_zero hg hg', ?_⟩
  exact udm_comp hP κ κ' e e' g g'

/-- **Sign-homogeneity**: `Q (-f) = ε · Q f` for all `f`, for some `ε` (possibly `0`).
Project-local. -/
def SignHom (Q : (Fin 8 → K) → K) : Prop :=
  ∃ ε : K, ∀ f, Q (fun j ↦ -f j) = ε * Q f

/-- **Twists preserve sign-homogeneity**, with the same `ε`. Project-local. -/
theorem signHom_twist {Q : (Fin 8 → K) → K} (χ : Fin 8 → K) (h : SignHom Q) :
    SignHom (twist χ Q) := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, fun f ↦ ?_⟩
  have := hε (fun j ↦ χ j * f j)
  simp only [twist]
  rw [← this]
  congr 1
  funext j
  ring

/-- **A declared step stays in the common orbit or joins two sign-homogeneous functions**
(infinite `K`). Project-local. -/
theorem comOrbit_or_signHom_of_u0DeclStep [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0DeclStep (evalP P) (evalP P')) :
    ComOrbit P P' ∨ (SignHom (evalP P) ∧ SignHom (evalP P')) := by
  obtain ⟨-, -, hκ | hg | hr | ht⟩ := h
  · obtain ⟨κ, hκ0, hκ⟩ := hκ
    have e : P' = C κ * P := MvPolynomial.funext fun x ↦ by
      have := congrFun hκ x
      simpa [evalP] using this
    refine Or.inl ⟨κ, hκ0, false, (1, 0, 0, 1), udm_gdet_one, ?_⟩
    rw [e, Bool.cond_false, cubePull_id hP]
  · obtain ⟨a, b, c, d, hΔ, hg, -⟩ := hg
    refine Or.inl ⟨1, one_ne_zero, false, (a, b, c, d), hΔ, ?_⟩
    rw [eq_cubePull_of_gaugeRelG hP hP' hg, C_1, one_mul, Bool.cond_false]
  · refine Or.inl ⟨1, one_ne_zero, true, (1, 0, 0, 1), udm_gdet_one, ?_⟩
    rw [Bool.cond_true, cubePull_id (udm_polyMA_rename hP), C_1, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun (hr.trans (evalP_rename_gen_two P)) x
  · obtain ⟨ht, ε, -, hε⟩ := ht
    have hs : SignHom (evalP P) := ⟨ε, hε⟩
    exact Or.inr ⟨hs, ht ▸ signHom_twist checkerboard hs⟩

/-- **Declared classes without sign-homogeneous members of the common orbit lie in the common
orbit** (infinite `K`). Project-local; not a classification. -/
theorem comOrbit_of_u0DeclEquiv [Infinite K] {R P' : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hn : ∀ P, ComOrbit R P → ¬ SignHom (evalP P)) (hP' : PolyMA P')
    (h : U0DeclEquiv (evalP R) (evalP P')) : ComOrbit R P' := by
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦ ∃ P, PolyMA P ∧ evalP P = Q ∧ ComOrbit R P
  have key : ∀ Q Q', U0DeclEquiv Q Q' → (Φ Q ↔ Φ Q') := by
    intro Q Q' hQ
    induction hQ with
    | rel x y hs =>
      obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
      obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
      have hc := comOrbit_or_signHom_of_u0DeclStep hP₁ hP₂ hs
      constructor
      · rintro ⟨P, hP, hPx, hRP⟩
        have e : P = P₁ := MvPolynomial.funext fun f ↦ congrFun hPx f
        subst e
        rcases hc with hc | ⟨hs₁, -⟩
        · exact ⟨P₂, hP₂, rfl, comOrbit_trans hR hRP hc⟩
        · exact absurd hs₁ (hn P hRP)
      · rintro ⟨P, hP, hPy, hRP⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        rcases hc with hc | ⟨-, hs₂⟩
        · exact ⟨P₁, hP₁, rfl, comOrbit_trans hR hRP (comOrbit_symm hP₁ hc)⟩
        · exact absurd hs₂ (hn P hRP)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨P'', hP'', he, hc⟩ := (key _ _ h).mp ⟨R, hR, rfl, comOrbit_refl hR⟩
  have e : P'' = P' := MvPolynomial.funext fun f ↦ congrFun he f
  exact e ▸ hc

end ComOrbit

/-! ## Project-local Mathlib supplement — essential affine members -/

section Ess

/-- **Sign-homogeneity on squarefree coefficients** (infinite `K`): `(-1)^|T| P_T = ε P_T`.
Project-local. -/
theorem coeff_signHom [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {ε : K}
    (h : ∀ f, evalP P (fun j ↦ -f j) = ε * evalP P f) (T : Finset (Fin 8)) :
    (-1 : K) ^ T.card * P.coeff (Multiaffine.squarefreeExponent T) =
      ε * P.coeff (Multiaffine.squarefreeExponent T) := by
  have hpull : cubePull P (fun _ ↦ ((-1 : K), 0, 0, 1)) = C ε * P := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrFun (twist_evalP_eq_evalP_cubePull hP (fun _ ↦ (-1 : K))) x
    simp only [twist] at h1
    have h2 := h x
    simp only [neg_one_mul] at h1
    rw [h2] at h1
    simp only [evalP] at h1
    rw [← h1, eval_mul, eval_C]
  have hc := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent T)) hpull
  simp only [coeff_C_mul] at hc
  rw [← hc, coeff_cubePull, sum_eq_single T]
  · rw [mul_comm]
    congr 1
    rw [← prod_const, ← Fintype.prod_ite_mem]
    refine prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ T <;> simp [hk]
  · intro S _ hST
    have : ∃ k, ¬ (k ∈ S ↔ k ∈ T) := by
      by_contra hne
      exact hST (Finset.ext fun k ↦ not_not.mp fun hk ↦ hne ⟨k, hk⟩)
    obtain ⟨k, hk⟩ := this
    rw [prod_eq_zero (mem_univ k), mul_zero]
    by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp_all
  · intro h; exact absurd (mem_univ T) h

/-- The linear coefficient vector of `A s p q r c` (copy of the private `uda_vec`). -/
private def udm_vec (s p q r : K) : Fin 8 → K :=
  ![s, s * p, s * q, s * r, s * (p * q), s * (p * r), s * (q * r), s * (p * q * r)]

private theorem udm_expand (s p q r c : K) :
    u0AffPoly s p q r c = C c + ∑ i, C (udm_vec s p q r i) * X i := by
  simp only [u0AffPoly, udm_vec, Fin.sum_univ_eight, map_mul]
  simp
  ring

private theorem udm_totalDegree (s p q r c : K) : (u0AffPoly s p q r c).totalDegree ≤ 1 := by
  rw [udm_expand]
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, totalDegree_X]

private theorem udm_coeff (s p q r c : K) (i : Fin 8) :
    (u0AffPoly s p q r c).coeff (Finsupp.single i 1) = udm_vec s p q r i := by
  rw [udm_expand]
  simp [coeff_C, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
  intro h
  exact absurd h.symm (Finsupp.single_ne_zero.mpr one_ne_zero)

private theorem udm_coeff_zero (s p q r c : K) : (u0AffPoly s p q r c).coeff 0 = c := by
  rw [udm_expand]
  simp [coeff_C, coeff_C_mul, coeff_zero_X]

private theorem udm_coeff_eq_zero_of_card {R : MvPolynomial (Fin 8) K} (hR : R.totalDegree ≤ 1)
    {T : Finset (Fin 8)} (hT : 2 ≤ T.card) : R.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  by_contra hc
  have h := le_totalDegree (mem_support_iff.mpr hc)
  have hs : (Multiaffine.squarefreeExponent T).sum (fun _ e ↦ e) = T.card := by
    rw [Finsupp.sum, Multiaffine.squarefreeExponent_support]
    simp [Multiaffine.squarefreeExponent_apply]
  omega

private theorem udm_sqf_empty : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
  ext v
  simp [Multiaffine.squarefreeExponent_apply]

private theorem udm_sqf_single (i : Fin 8) :
    Multiaffine.squarefreeExponent {i} = Finsupp.single i 1 := by
  ext v
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases hi : i = v
  · subst hi; simp
  · simp [hi, Ne.symm hi]

private theorem udm_sum_sqf {P : MvPolynomial (Fin 8) K} (hP : P.totalDegree ≤ 1)
    (F : Finset (Fin 8) → K) :
    ∑ S : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S) * F S =
      P.coeff 0 * F ∅ + ∑ i, P.coeff (Finsupp.single i 1) * F {i} := by
  have hsub : insert ∅ (univ.image fun i : Fin 8 ↦ ({i} : Finset (Fin 8))) ⊆ univ :=
    subset_univ _
  rw [← sum_subset hsub, sum_insert, sum_image, udm_sqf_empty]
  · simp only [udm_sqf_single]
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
    rw [udm_coeff_eq_zero_of_card hP h2, zero_mul]

/-- A squarefree coefficient of a cube pullback of `A s p q r c`. -/
private theorem udm_coeff_pull (s p q r c : K) (μ : Fin 8 → K × K × K × K) (T : Finset (Fin 8)) :
    (cubePull (u0AffPoly s p q r c) μ).coeff (Multiaffine.squarefreeExponent T) =
      c * ∏ k, (if k ∈ T then (μ k).2.2.1 else (μ k).2.2.2) +
      ∑ j, udm_vec s p q r j * ∏ k, (if k ∈ ({j} : Finset (Fin 8)) then
        (if k ∈ T then (μ k).1 else (μ k).2.1)
        else (if k ∈ T then (μ k).2.2.1 else (μ k).2.2.2)) := by
  rw [coeff_cubePull, udm_sum_sqf (udm_totalDegree s p q r c)]
  simp only [udm_coeff, udm_coeff_zero, notMem_empty, ↓reduceIte]

/-- **Seven squarefree coefficients of a common pullback of `A s p q r c`** by `(u, v, w, z)`,
with `σ = s (1 + p)(1 + q)(1 + r)` the coefficient sum: at `∅`, at `{0}, {1}, {2}, {3}`, at
`univ` and at `univ \ {0}`. Project-local. -/
theorem coeff_cubePull_const_u0AffPoly (s p q r c u v w z : K) :
    (cubePull (u0AffPoly s p q r c) (fun _ ↦ (u, v, w, z))).coeff
        (Multiaffine.squarefreeExponent ∅) =
      c * z ^ 8 + s * (1 + p) * (1 + q) * (1 + r) * v * z ^ 7 ∧
    (cubePull (u0AffPoly s p q r c) (fun _ ↦ (u, v, w, z))).coeff
        (Multiaffine.squarefreeExponent {0}) =
      z ^ 6 * (c * w * z + s * u * z + (s * (1 + p) * (1 + q) * (1 + r) - s) * v * w) ∧
    (cubePull (u0AffPoly s p q r c) (fun _ ↦ (u, v, w, z))).coeff
        (Multiaffine.squarefreeExponent {1}) =
      z ^ 6 * (c * w * z + s * p * u * z + (s * (1 + p) * (1 + q) * (1 + r) - s * p) * v * w) ∧
    (cubePull (u0AffPoly s p q r c) (fun _ ↦ (u, v, w, z))).coeff
        (Multiaffine.squarefreeExponent {2}) =
      z ^ 6 * (c * w * z + s * q * u * z + (s * (1 + p) * (1 + q) * (1 + r) - s * q) * v * w) ∧
    (cubePull (u0AffPoly s p q r c) (fun _ ↦ (u, v, w, z))).coeff
        (Multiaffine.squarefreeExponent {3}) =
      z ^ 6 * (c * w * z + s * r * u * z + (s * (1 + p) * (1 + q) * (1 + r) - s * r) * v * w) ∧
    (cubePull (u0AffPoly s p q r c) (fun _ ↦ (u, v, w, z))).coeff
        (Multiaffine.squarefreeExponent univ) =
      c * w ^ 8 + s * (1 + p) * (1 + q) * (1 + r) * u * w ^ 7 ∧
    (cubePull (u0AffPoly s p q r c) (fun _ ↦ (u, v, w, z))).coeff
        (Multiaffine.squarefreeExponent (univ.erase 0)) =
      w ^ 6 * (c * w * z + s * v * w + (s * (1 + p) * (1 + q) * (1 + r) - s) * u * z) := by
  simp only [udm_coeff_pull, Fin.sum_univ_eight, Fin.prod_univ_eight, udm_vec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- **Essential constant**: the coefficient sum `(1 + p)(1 + q)(1 + r)` vanishes and `c ≠ 0`
(no common translation removes `c`). Project-local. -/
def AffEss (p q r c : K) : Prop := (1 + p) * (1 + q) * (1 + r) = 0 ∧ c ≠ 0

/-- The core of `not_signHom_of_comOrbit_affEss`, without renaming. -/
private theorem udm_nosign_core [Infinite K] (h2 : (2 : K) ≠ 0) {s p q r c κ : K} (hs : s ≠ 0)
    (hσ : (1 + p) * (1 + q) * (1 + r) = 0) (hc : c ≠ 0) (hκ : κ ≠ 0) {g : K × K × K × K}
    (hg : gdet g ≠ 0) :
    ¬ SignHom (evalP (C κ * cubePull (u0AffPoly s p q r c) (fun _ ↦ g))) := by
  rintro ⟨ε, hε⟩
  have hMA : PolyMA (C κ * cubePull (u0AffPoly s p q r c) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hT := coeff_signHom hMA hε
  obtain ⟨u, v, w, z⟩ := g
  obtain ⟨c0, c1, c2, c3, c4, cU, cE⟩ := coeff_cubePull_const_u0AffPoly s p q r c u v w z
  have hσ' : s * (1 + p) * (1 + q) * (1 + r) = 0 := by linear_combination s * hσ
  rw [hσ'] at c0 c1 c2 c3 c4 cU cE
  simp only [gdet] at hg
  by_cases hz : z = 0
  · subst hz
    have hv : v ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hw : w ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have tU := hT univ
    rw [coeff_C_mul, cU, card_univ, Fintype.card_fin] at tU
    have h1 : (ε - 1) * (κ * c * w ^ 8) = 0 := by linear_combination -tU
    have hε1 : ε = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (by simp [hκ, hc, hw]))
    have tE := hT (univ.erase 0)
    have hcard : (univ.erase (0 : Fin 8)).card = 7 := by simp
    rw [coeff_C_mul, cE, hcard, hε1] at tE
    have h3 : 2 * (κ * s * v * w ^ 7) = 0 := by linear_combination -tE
    simp [h2, hκ, hs, hv, hw] at h3
  · have t0 := hT ∅
    rw [coeff_C_mul, c0, card_empty] at t0
    have h1 : (ε - 1) * (κ * c * z ^ 8) = 0 := by linear_combination -t0
    have hε1 : ε = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (by simp [hκ, hc, hz]))
    have hne : κ * z ^ 6 * 2 ≠ 0 := by simp [hκ, hz, h2]
    have t1 := hT {0}
    have t2 := hT {1}
    have t3 := hT {2}
    have t4 := hT {3}
    rw [coeff_C_mul, card_singleton, hε1] at t1 t2 t3 t4
    rw [c1] at t1
    rw [c2] at t2
    rw [c3] at t3
    rw [c4] at t4
    have f1 := (mul_eq_zero.mp (show κ * z ^ 6 * 2 * (c * w * z + s * (u * z - v * w)) = 0 by
      linear_combination -t1)).resolve_left hne
    have f2 := (mul_eq_zero.mp (show κ * z ^ 6 * 2 * (c * w * z + s * p * (u * z - v * w)) = 0 by
      linear_combination -t2)).resolve_left hne
    have f3 := (mul_eq_zero.mp (show κ * z ^ 6 * 2 * (c * w * z + s * q * (u * z - v * w)) = 0 by
      linear_combination -t3)).resolve_left hne
    have f4 := (mul_eq_zero.mp (show κ * z ^ 6 * 2 * (c * w * z + s * r * (u * z - v * w)) = 0 by
      linear_combination -t4)).resolve_left hne
    have hp : p = 1 := by
      have h : s * (u * z - v * w) * (1 - p) = 0 := by linear_combination f1 - f2
      have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hs hg)
      linear_combination -this
    have hq : q = 1 := by
      have h : s * (u * z - v * w) * (1 - q) = 0 := by linear_combination f1 - f3
      have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hs hg)
      linear_combination -this
    have hr : r = 1 := by
      have h : s * (u * z - v * w) * (1 - r) = 0 := by linear_combination f1 - f4
      have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hs hg)
      linear_combination -this
    subst hp hq hr
    have h8 : (2 : K) * 2 * 2 = 0 := by linear_combination hσ
    simp [h2] at h8

/-- **No sign-homogeneous member in the common orbit of an essential affine member** (infinite
`K`, `2 ≠ 0`, `s ≠ 0`). Project-local. -/
theorem not_signHom_of_comOrbit_affEss [Infinite K] (h2 : (2 : K) ≠ 0) {s p q r c : K}
    (hs : s ≠ 0) (he : AffEss p q r c) {P : MvPolynomial (Fin 8) K}
    (h : ComOrbit (u0AffPoly s p q r c) P) : ¬ SignHom (evalP P) := by
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := h
  cases e
  · exact udm_nosign_core h2 hs he.1 he.2 hκ hg
  · rw [Bool.cond_true, rename_gen_two_u0AffPoly]
    exact udm_nosign_core h2 hs (by linear_combination he.1) he.2 hκ hg

private theorem udm_coeff_ne_zero {s p q r : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (c : K) (i : Fin 8) : (u0AffPoly s p q r c).coeff (Finsupp.single i 1) ≠ 0 := by
  rw [udm_coeff]
  fin_cases i <;> simp [udm_vec, hs, hp, hq, hr]

/-- The core of `affEss_data_of_comOrbit`, without renaming. -/
private theorem udm_data_core {s p q r c s' p' q' r' c' κ : K} {g : K × K × K × K} (hs : s ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs' : s' ≠ 0) (hσ : (1 + p) * (1 + q) * (1 + r) = 0)
    (hκ : κ ≠ 0) (hg : gdet g ≠ 0)
    (h : u0AffPoly s' p' q' r' c' = C κ * cubePull (u0AffPoly s p q r c) (fun _ ↦ g)) :
    (c' = 0 ↔ c = 0) ∧ q' = q := by
  have hR : cubePull (u0AffPoly s p q r c) (fun _ ↦ g) = C κ⁻¹ * u0AffPoly s' p' q' r' c' := by
    rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  have hd : (cubePull (u0AffPoly s p q r c) (parMu g g)).totalDegree ≤ 1 := by
    rw [udm_parMu_same, hR]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact udm_totalDegree _ _ _ _ _
  obtain ⟨hγ, -⟩ := lowerLeft_eq_zero_of_affine (udm_totalDegree s p q r c)
    (udm_coeff_ne_zero hs hp hq hr c) hg hg hd
  obtain ⟨α, β, γ, δ⟩ := g
  simp only at hγ
  subst hγ
  simp only [gdet, mul_zero, sub_zero] at hg
  have hδ := right_ne_zero_of_mul hg
  have hσ' : s * (1 + p) * (1 + q) * (1 + r) = 0 := by linear_combination s * hσ
  have k0 := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent ∅)) h
  rw [coeff_C_mul, (coeff_cubePull_const_u0AffPoly s p q r c α β 0 δ).1, udm_sqf_empty,
    udm_coeff_zero, hσ'] at k0
  obtain ⟨t0, -, t2, -, -⟩ := coeff_cubePull_u0AffPoly_tri s p q r c α β δ α β δ
  rw [udm_parMu_same] at t0 t2
  have m0 := congrArg (fun Q ↦ Q.coeff (Finsupp.single 0 1)) h
  have m2 := congrArg (fun Q ↦ Q.coeff (Finsupp.single 2 1)) h
  simp only [coeff_C_mul, udm_coeff] at m0 m2
  rw [t0] at m0
  rw [t2] at m2
  simp only [udm_vec, Matrix.cons_val] at m0 m2
  refine ⟨?_, ?_⟩
  · have e : c' = κ * δ ^ 8 * c := by rw [k0]; ring
    rw [e]
    simp [hκ, hδ]
  · have e : s' * (q' - q) = 0 := by linear_combination m2 - q * m0
    have := (mul_eq_zero.mp e).resolve_left hs'
    linear_combination this

/-- **Data along the common orbit of an essential-sum affine member**: `c' = 0 ↔ c = 0` and the
middle parameter is fixed. Project-local. -/
theorem affEss_data_of_comOrbit {s p q r c s' p' q' r' c' : K} (hs : s ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (hs' : s' ≠ 0) (hσ : (1 + p) * (1 + q) * (1 + r) = 0)
    (h : ComOrbit (u0AffPoly s p q r c) (u0AffPoly s' p' q' r' c')) :
    (c' = 0 ↔ c = 0) ∧ q' = q := by
  obtain ⟨κ, hκ, e, g, hg, hP'⟩ := h
  cases e
  · exact udm_data_core hs hp hq hr hs' hσ hκ hg hP'
  · rw [Bool.cond_true, rename_gen_two_u0AffPoly] at hP'
    exact udm_data_core hs hr hq hp hs' (by linear_combination hσ) hκ hg hP'

end Ess

/-! ## Project-local Mathlib supplement — the affine family modulo the declared relation -/

section AffFull

/-- **Essential affine members** (infinite `K`, `2 ≠ 0`): `A s p q r c ∼ A s' p' q' r' c'` iff
`c' ≠ 0` and `(p', q', r')` is `(p, q, r)` or `(r, q, p)`. Project-local; not a classification of
the (1a) strata. -/
theorem u0DeclEquiv_affEss_iff [Infinite K] (h2 : (2 : K) ≠ 0) {s p q r c s' p' q' r' c' : K}
    (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs' : s' ≠ 0) (hp' : p' ≠ 0)
    (hq' : q' ≠ 0) (hr' : r' ≠ 0) (he : AffEss p q r c) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s' p' q' r' c')) ↔
      c' ≠ 0 ∧ ((p' = p ∧ q' = q ∧ r' = r) ∨ (p' = r ∧ q' = q ∧ r' = p)) := by
  constructor
  · intro h
    have hc := comOrbit_of_u0DeclEquiv (polyMA_u0AffPoly s p q r c)
      (fun P hP ↦ not_signHom_of_comOrbit_affEss h2 hs he hP) (polyMA_u0AffPoly _ _ _ _ _) h
    obtain ⟨hcc, hqq⟩ := affEss_data_of_comOrbit hs hp hq hr hs' he.1 hc
    refine ⟨fun h0 ↦ he.2 (hcc.mp h0), ?_⟩
    have hneg : q' = -q → False := fun e ↦ hq (by
      have : (2 : K) * q = 0 := by linear_combination e - hqq
      exact (mul_eq_zero.mp this).resolve_left h2)
    rcases affOrbit_of_u0DeclEquiv hs hp hq hr hs' h with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd h1.2.1 hneg
    · exact Or.inr h1
    · exact absurd h1.2.1 hneg
  · rintro ⟨hc', ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact (u0DeclEquiv_u0AffPoly_of_rho hs hp hq hr hs' he.2 hc').1
    · exact (u0DeclEquiv_u0AffPoly_of_rho hs hp hq hr hs' he.2 hc').2

/-- `¬ AffEss` is the translatable hypothesis of `u0DeclEquiv_u0AffPoly_iff`. -/
private theorem udm_not_affEss {p q r c : K} (h : ¬ AffEss p q r c) :
    c = 0 ∨ (1 + p) * (1 + q) * (1 + r) ≠ 0 := by
  by_cases hc : c = 0
  · exact Or.inl hc
  · exact Or.inr fun hσ ↦ h ⟨hσ, hc⟩

/-- **The affine family modulo the declared relation, unconditional** (infinite `K`, `2 ≠ 0`,
nonzero `s, p, q, r, s', p', q', r'`): either both members are essential and the triples agree up
to `p ↔ r`, or neither is essential and `AffOrbit` holds. Project-local; not a classification of
the (1a) strata, nothing in total degree `≥ 3`. -/
theorem u0DeclEquiv_u0AffPoly_iff_full [Infinite K] (h2 : (2 : K) ≠ 0)
    {s p q r c s' p' q' r' c' : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hs' : s' ≠ 0) (hp' : p' ≠ 0) (hq' : q' ≠ 0) (hr' : r' ≠ 0) :
    U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly s' p' q' r' c')) ↔
      (AffEss p q r c ∧ AffEss p' q' r' c' ∧
          ((p' = p ∧ q' = q ∧ r' = r) ∨ (p' = r ∧ q' = q ∧ r' = p))) ∨
        (¬ AffEss p q r c ∧ ¬ AffEss p' q' r' c' ∧ AffOrbit p q r p' q' r') := by
  by_cases he : AffEss p q r c
  · rw [u0DeclEquiv_affEss_iff h2 hs hp hq hr hs' hp' hq' hr' he]
    constructor
    · rintro ⟨hc', ht⟩
      refine Or.inl ⟨he, ⟨?_, hc'⟩, ht⟩
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact he.1
      · linear_combination he.1
    · rintro (⟨-, he', ht⟩ | ⟨hne, -⟩)
      · exact ⟨he'.2, ht⟩
      · exact absurd he hne
  · by_cases he' : AffEss p' q' r' c'
    · have hfalse : ¬ U0DeclEquiv (evalP (u0AffPoly s p q r c))
          (evalP (u0AffPoly s' p' q' r' c')) := fun h ↦ by
        obtain ⟨hc, ht⟩ := (u0DeclEquiv_affEss_iff h2 hs' hp' hq' hr' hs hp hq hr he').mp
          (Relation.EqvGen.symm _ _ h)
        refine he ⟨?_, hc⟩
        rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact he'.1
        · linear_combination he'.1
      refine iff_of_false hfalse ?_
      rintro (⟨h1, -⟩ | ⟨-, h1, -⟩)
      · exact he h1
      · exact h1 he'
    · rw [u0DeclEquiv_u0AffPoly_iff hs hp hq hr hs' hp' hq' hr' (udm_not_affEss he)
        (udm_not_affEss he')]
      constructor
      · exact fun h ↦ Or.inr ⟨he, he', h⟩
      · rintro (⟨h1, -⟩ | ⟨-, -, h⟩)
        · exact absurd h1 he
        · exact h

/-- **Affine normal forms** (any field): a non-essential member is declared-equivalent to
`A 1 p q r 0`, an essential one to `A 1 p q r 1`. Project-local; sufficiency only. -/
theorem u0DeclEquiv_affine_normal {s p q r : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (c : K) :
    (¬ AffEss p q r c → U0DeclEquiv (evalP (u0AffPoly s p q r c)) (evalP (u0AffPoly 1 p q r 0))) ∧
      (AffEss p q r c → U0DeclEquiv (evalP (u0AffPoly s p q r c))
        (evalP (u0AffPoly 1 p q r 1))) :=
  ⟨fun he ↦ u0DeclEquiv_u0AffPoly_of_params hs hp hq hr one_ne_zero hp hq hr
      (Or.inl ⟨rfl, rfl, rfl⟩) (udm_not_affEss he) (Or.inl rfl),
    fun he ↦ (u0DeclEquiv_u0AffPoly_of_rho hs hp hq hr one_ne_zero he.2 one_ne_zero).1⟩

end AffFull

/-! ## Project-local Mathlib supplement — the five alternatives -/

section Alt

/-- **The five normal-form alternatives** of a degree-two `U₀` form modulo the declared relation:
`0` Miwa `M_{1,r}`, `1` exceptional edge `E_{1,-1,1}`, `2` generic edge `E_{1,r,0}`, `3`
translatable affine `A_{1,p,q,r,0}`, `4` essential affine `A_{1,p,q,r,1}` with
`(1 + p)(1 + q)(1 + r) = 0`. Project-local. -/
def u0DeclAlt (Q : (Fin 8 → K) → K) (i : Fin 5) : Prop :=
  ![∃ r : K, r ≠ 0 ∧ U0DeclEquiv Q (evalP (u0MiwaPoly 1 r)),
    U0DeclEquiv Q (evalP (u0EdgeQuad 1 (-1) 1)),
    ∃ r : K, r ≠ 0 ∧ U0DeclEquiv Q (evalP (u0EdgeQuad 1 r 0)),
    ∃ p q r : K, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ U0DeclEquiv Q (evalP (u0AffPoly 1 p q r 0)),
    ∃ p q r : K, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ (1 + p) * (1 + q) * (1 + r) = 0 ∧
      U0DeclEquiv Q (evalP (u0AffPoly 1 p q r 1))] i

/-- The family kind of each alternative. -/
private def udm_kind : Fin 5 → U0Kind := ![.miwa, .edge, .edge, .affine, .affine]

/-- Each alternative is declared-equivalent to a family member of its kind. -/
private theorem udm_alt_family {Q : (Fin 8 → K) → K} {i : Fin 5} (hi : u0DeclAlt Q i) :
    ∃ R, U0Family (udm_kind i) R ∧ U0DeclEquiv Q (evalP R) := by
  fin_cases i
  · obtain ⟨r, hr, h⟩ := hi
    exact ⟨_, ⟨0, 1, r, one_ne_zero, hr, (u0Transl_zero _).symm⟩, h⟩
  · exact ⟨_, ⟨1, 1, -1, 1, one_ne_zero, one_ne_zero, neg_ne_zero.mpr one_ne_zero,
      by rw [C_1, one_mul]⟩, hi⟩
  · obtain ⟨r, hr, h⟩ := hi
    exact ⟨_, ⟨1, 1, r, 0, one_ne_zero, one_ne_zero, hr, by rw [C_1, one_mul]⟩, h⟩
  · obtain ⟨p, q, r, hp, hq, hr, h⟩ := hi
    exact ⟨_, u0Family_affine_iff.mpr ⟨1, p, q, r, 0, one_ne_zero, hp, hq, hr, rfl⟩, h⟩
  · obtain ⟨p, q, r, hp, hq, hr, -, h⟩ := hi
    exact ⟨_, u0Family_affine_iff.mpr ⟨1, p, q, r, 1, one_ne_zero, hp, hq, hr, rfl⟩, h⟩

/-- Alternatives transport along the declared relation. -/
private theorem udm_alt_trans {Q Q' : (Fin 8 → K) → K} {i : Fin 5} (h : U0DeclEquiv Q Q')
    (hi : u0DeclAlt Q' i) : u0DeclAlt Q i := by
  fin_cases i
  · obtain ⟨r, hr, h'⟩ := hi
    exact ⟨r, hr, Relation.EqvGen.trans _ _ _ h h'⟩
  · exact Relation.EqvGen.trans _ _ _ h hi
  · obtain ⟨r, hr, h'⟩ := hi
    exact ⟨r, hr, Relation.EqvGen.trans _ _ _ h h'⟩
  · obtain ⟨p, q, r, hp, hq, hr, h'⟩ := hi
    exact ⟨p, q, r, hp, hq, hr, Relation.EqvGen.trans _ _ _ h h'⟩
  · obtain ⟨p, q, r, hp, hq, hr, hσ, h'⟩ := hi
    exact ⟨p, q, r, hp, hq, hr, hσ, Relation.EqvGen.trans _ _ _ h h'⟩

/-- **Family members reach an alternative** (any field). Project-local; sufficiency only. -/
theorem u0DeclAlt_of_u0Family {k : U0Kind} {R : MvPolynomial (Fin 8) K} (hR : U0Family k R) :
    ∃ i, u0DeclAlt (evalP R) i := by
  cases k with
  | affine =>
    obtain ⟨s, p, q, r, c, hs, hp, hq, hr, rfl⟩ := u0Family_affine_iff.mp hR
    by_cases he : AffEss p q r c
    · exact ⟨4, p, q, r, hp, hq, hr, he.1, (u0DeclEquiv_affine_normal hs hp hq hr c).2 he⟩
    · exact ⟨3, p, q, r, hp, hq, hr, (u0DeclEquiv_affine_normal hs hp hq hr c).1 he⟩
  | miwa =>
    obtain ⟨t, a, b, ha, hb, rfl⟩ := hR
    exact ⟨0, b / a, div_ne_zero hb ha, u0DeclEquiv_miwa_normal ha b t⟩
  | edge =>
    obtain ⟨κ, a, b, c, hκ, ha, hb, rfl⟩ := hR
    by_cases hf : a + b = 0 ∧ c ≠ 0
    · exact ⟨1, (u0DeclEquiv_edge_normal hκ ha hb c).2 hf.1 hf.2⟩
    · exact ⟨2, b / a, div_ne_zero hb ha, (u0DeclEquiv_edge_normal hκ ha hb c).1 hf⟩

/-- Alternatives `1` and `2` exclude each other. -/
private theorem udm_not_12 [Infinite K] (h2 : (2 : K) ≠ 0) {Q : (Fin 8 → K) → K}
    (h1 : u0DeclAlt Q 1) (h2' : u0DeclAlt Q 2) : False := by
  obtain ⟨r, hr, h⟩ := h2'
  exact not_u0DeclEquiv_edge_exc h2 hr
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h)

/-- Alternatives `3` and `4` exclude each other. -/
private theorem udm_not_34 [Infinite K] (h2 : (2 : K) ≠ 0) {Q : (Fin 8 → K) → K}
    (h3 : u0DeclAlt Q 3) (h4 : u0DeclAlt Q 4) : False := by
  obtain ⟨p, q, r, hp, hq, hr, h⟩ := h3
  obtain ⟨p', q', r', hp', hq', hr', hσ, h'⟩ := h4
  have hh := (u0DeclEquiv_u0AffPoly_iff_full h2 one_ne_zero hp hq hr one_ne_zero hp' hq' hr').mp
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h')
  rcases hh with ⟨he, -⟩ | ⟨-, he', -⟩
  · exact he.2 rfl
  · exact he' ⟨hσ, one_ne_zero⟩

/-- **The alternatives are exclusive** (infinite `K`, `2 ≠ 0`). Project-local. -/
theorem u0DeclAlt_unique [Infinite K] (h2 : (2 : K) ≠ 0) {Q : (Fin 8 → K) → K} {i j : Fin 5}
    (hi : u0DeclAlt Q i) (hj : u0DeclAlt Q j) : i = j := by
  obtain ⟨R, hR, hQR⟩ := udm_alt_family hi
  obtain ⟨R', hR', hQR'⟩ := udm_alt_family hj
  have hk := u0Kind_eq_of_u0DeclEquiv hR hR'
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hQR) hQR')
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hk (by decide)
    | exact (udm_not_12 h2 hi hj).elim
    | exact (udm_not_12 h2 hj hi).elim
    | exact (udm_not_34 h2 hi hj).elim
    | exact (udm_not_34 h2 hj hi).elim

/-- **Parameters within an alternative** (infinite `K`, `2 ≠ 0`): equality (Miwa), sign (generic
edge), `AffOrbit` (translatable affine), `p ↔ r` (essential affine). Project-local. -/
theorem u0DeclAlt_params [Infinite K] (h2 : (2 : K) ≠ 0) (Q : (Fin 8 → K) → K) :
    (∀ r r' : K, U0DeclEquiv Q (evalP (u0MiwaPoly 1 r)) →
        U0DeclEquiv Q (evalP (u0MiwaPoly 1 r')) → r' = r) ∧
      (∀ r r' : K, r ≠ 0 → r' ≠ 0 → U0DeclEquiv Q (evalP (u0EdgeQuad 1 r 0)) →
        U0DeclEquiv Q (evalP (u0EdgeQuad 1 r' 0)) → r' = r ∨ r' = -r) ∧
      (∀ p q r p' q' r' : K, p ≠ 0 → q ≠ 0 → r ≠ 0 → p' ≠ 0 → q' ≠ 0 → r' ≠ 0 →
        U0DeclEquiv Q (evalP (u0AffPoly 1 p q r 0)) →
        U0DeclEquiv Q (evalP (u0AffPoly 1 p' q' r' 0)) → AffOrbit p q r p' q' r') ∧
      (∀ p q r p' q' r' : K, p ≠ 0 → q ≠ 0 → r ≠ 0 → p' ≠ 0 → q' ≠ 0 → r' ≠ 0 →
        (1 + p) * (1 + q) * (1 + r) = 0 →
        U0DeclEquiv Q (evalP (u0AffPoly 1 p q r 1)) →
        U0DeclEquiv Q (evalP (u0AffPoly 1 p' q' r' 1)) →
        (p' = p ∧ q' = q ∧ r' = r) ∨ (p' = r ∧ q' = q ∧ r' = p)) := by
  refine ⟨fun r r' h h' ↦ ?_, fun r r' hr hr' h h' ↦ ?_,
    fun p q r p' q' r' hp hq hr _ _ _ h h' ↦ ?_,
    fun p q r p' q' r' hp hq hr hp' hq' hr' hσ h h' ↦ ?_⟩
  · exact ((u0DeclEquiv_miwa_normal_iff h2 r r').mp
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h')).symm
  · have e := (u0DeclEquiv_edge_normal_iff h2 hr hr').mp
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h')
    have e' : (r' - r) * (r' + r) = 0 := by linear_combination e
    rcases mul_eq_zero.mp e' with e'' | e''
    · exact Or.inl (by linear_combination e'')
    · exact Or.inr (by linear_combination e'')
  · exact affOrbit_of_u0DeclEquiv one_ne_zero hp hq hr one_ne_zero
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h')
  · exact ((u0DeclEquiv_affEss_iff h2 one_ne_zero hp hq hr one_ne_zero hp' hq' hr'
      ⟨hσ, one_ne_zero⟩).mp (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h')).2

/-- **Degree-two `U₀` moduli modulo the declared relation** (infinite `K`, `2 ≠ 0`): an
irreducible full-support multi-affine `GenericAgree` form of total degree `≤ 2` satisfies exactly
one of the five alternatives `u0DeclAlt`. Project-local; not a classification of the (1a) strata
modulo `G`, nothing in total degree `≥ 3`, not N2/O2-complete, not a BHCC result. -/
theorem u0Quad_declAlt [Infinite K] (h2 : (2 : K) ≠ 0) {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hga : GenericAgree (evalP R)) : ∃! i : Fin 5, u0DeclAlt (evalP R) i := by
  obtain ⟨k, ⟨R', hR', hRR'⟩, -⟩ := u0Quad_classification_mod_decl hirr hR hd hv hga
  obtain ⟨i, hi⟩ := u0DeclAlt_of_u0Family hR'
  exact ⟨i, udm_alt_trans hRR' hi, fun j hj ↦ u0DeclAlt_unique h2 hj (udm_alt_trans hRR' hi)⟩

end Alt

end

end IntegrableSystems.CubeType
