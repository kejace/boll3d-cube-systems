module

public import IntegrableSystems.Classification.CubeTypeU0Separate
public import IntegrableSystems.Classification.CubeTypeU0DeclBridge

/-!
# The `U₀` part of tier (1b) modulo the declared group

Blueprint chapter `Classification_CubeTypeU0SeparateMain`.

* `cubePull_update_slot`, `mobEquiv_cubePull`, `mobEquiv_u0Transl`: cube pullbacks with nonzero
  slot determinants factor into slot steps.
* `mobEquiv_of_u0DeclEquiv`: over an infinite field the declared relation between multi-affine
  polynomial cube equations implies `MobEquiv`.
* `not_mobEquiv_affine_miwaTransl`, `not_mobEquiv_miwaTransl_edge`: separation with translation.
* `U0Kind`, `U0Family`, `U0Family.polyMA`, `u0Kind_eq_of_mobEquiv`, `u0Kind_eq_of_u0DeclEquiv`,
  `u0Family_of_u0QuadNF`, `u0Quad_classification_mod_decl`: every generically agreeing member of the
  irreducible, full-support, degree-`≤ 2` stratum is declared-equivalent to a member of exactly one
  branch family.
* `mobEquiv_affine_sum`, `mobEquiv_miwaTransl_norm`, `mobEquiv_u0EdgeQuad_norm`,
  `mobEquiv_u0EdgeQuad_one`: normal forms inside the families for `MobEquiv` (NOT for the declared
  relation).

Scope: the three degree-`≤ 2` `U₀` branch families only. Nothing here is a classification of the
(1a) strata modulo `G`, an identification of parameters inside a family for the declared relation,
a statement in total degree `≥ 3`, N2/O2-complete, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — cube pullbacks as slot steps -/

section SlotFactor

/-- Splitting a product at one index where two factor families may differ. -/
private theorem usm_prod_split {M : Type*} [CommMonoid M] (S : Finset (Fin 8)) (k : Fin 8)
    (f g : Fin 8 → M) (h : ∀ j, j ≠ k → f j = g j) :
    ∏ j ∈ S, f j = if k ∈ S then f k * ∏ j ∈ S.erase k, g j else ∏ j ∈ S, g j := by
  split_ifs with hk
  · rw [← Finset.mul_prod_erase S f hk]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ h j (Finset.ne_of_mem_erase hj)
  · exact Finset.prod_congr rfl fun j hj ↦ h j fun e ↦ hk (e ▸ hj)

/-- **Slot factorization of a cube pullback**: resetting slot `k` to the identity and applying the
slot action of `μ k` recovers the pullback. Project-local. -/
theorem cubePull_update_slot (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) (k : Fin 8) :
    cubePull P μ = slotPull k (μ k) (cubePull P (Function.update μ k (1, 0, 0, 1))) := by
  simp only [slotPull, bsZ, bsDiff, cubePull, map_sum, map_mul, map_prod, map_add, aeval_C,
    aeval_X, algebraMap_eq]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have key : ∀ (c : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)),
      (∏ j ∈ T, (C (update μ k (1, 0, 0, 1) j).1 * update (X : Fin 8 → MvPolynomial (Fin 8) K) k c j
        + C (update μ k (1, 0, 0, 1) j).2.1)) =
        if k ∈ T then c * ∏ j ∈ T.erase k, (C (μ j).1 * X j + C (μ j).2.1)
        else ∏ j ∈ T, (C (μ j).1 * X j + C (μ j).2.1) := by
    intro c T
    rw [usm_prod_split T k _ (fun j ↦ C (μ j).1 * X j + C (μ j).2.1) fun j hj ↦ by
      simp [update_of_ne hj]]
    simp
  have key' : ∀ (c : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)),
      (∏ j ∈ T, (C (update μ k (1, 0, 0, 1) j).2.2.1 *
          update (X : Fin 8 → MvPolynomial (Fin 8) K) k c j + C (update μ k (1, 0, 0, 1) j).2.2.2)) =
        if k ∈ T then ∏ j ∈ T.erase k, (C (μ j).2.2.1 * X j + C (μ j).2.2.2)
        else ∏ j ∈ T, (C (μ j).2.2.1 * X j + C (μ j).2.2.2) := by
    intro c T
    rw [usm_prod_split T k _ (fun j ↦ C (μ j).2.2.1 * X j + C (μ j).2.2.2) fun j hj ↦ by
      simp [update_of_ne hj]]
    simp
  rw [key, key, key', key']
  by_cases hk : k ∈ S
  · have hk' : k ∉ Sᶜ := by simpa using hk
    simp only [hk, hk', ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hk]
    ring
  · have hk' : k ∈ Sᶜ := by simpa using hk
    simp only [hk, hk', ↓reduceIte]
    rw [← Finset.mul_prod_erase Sᶜ _ hk']
    ring

/-- **A cube pullback with nonzero slot determinants is a chain of slot steps**: `P ~ cubePull P μ`.
Project-local (chapter `Classification_CubeTypeU0SeparateMain`). -/
theorem mobEquiv_cubePull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {μ : Fin 8 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) : MobEquiv P (cubePull P μ) := by
  classical
  have h : ∀ T : Finset (Fin 8),
      MobEquiv P (cubePull P (fun j ↦ if j ∈ T then μ j else (1, 0, 0, 1))) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : (fun j : Fin 8 ↦ if j ∈ (∅ : Finset (Fin 8)) then μ j else (1, 0, 0, 1)) =
          fun _ ↦ (1, 0, 0, 1) := by
        funext j; simp
      rw [e, cubePull_id hP]
      exact Relation.EqvGen.refl P
    | insert k T hk ih =>
      rw [cubePull_update_slot _ _ k]
      have e : update (fun j ↦ if j ∈ insert k T then μ j else (1, 0, 0, 1)) k (1, 0, 0, 1) =
          fun j ↦ if j ∈ T then μ j else (1, 0, 0, 1) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp [hk]
        · simp [hj]
      rw [e]
      simp only [Finset.mem_insert, true_or, ↓reduceIte]
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.rel _ _ (MobStep.slot k (μ k) (hμ k) (polyMA_cubePull P _)))
  simpa using h Finset.univ

/-- **The common translation is in the slot-and-permutation relation**: `P ~ u0Transl t P`.
Project-local. -/
theorem mobEquiv_u0Transl {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (t : K) :
    MobEquiv P (u0Transl t P) := by
  rw [u0Transl_eq_cubePull hP]
  exact mobEquiv_cubePull hP fun _ ↦ by simp [gdet]

end SlotFactor

/-! ## Project-local Mathlib supplement — transport from the declared relation -/

section Transport

/-- Multi-affinity is invariant along the declared relation. -/
private theorem usm_declEquiv_multiAffine_iff {Q Q' : (Fin 8 → K) → K} (h : U0DeclEquiv Q Q') :
    MultiAffine Q ↔ MultiAffine Q' := by
  induction h with
  | rel x y hs => exact iff_of_true hs.1 hs.2.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The generalized induction behind `mobEquiv_of_u0DeclEquiv`. -/
private theorem usm_mobEquiv_of_declEquiv [Infinite K] {Q Q' : (Fin 8 → K) → K}
    (h : U0DeclEquiv Q Q') : ∀ P P' : MvPolynomial (Fin 8) K, PolyMA P → PolyMA P' →
      evalP P = Q → evalP P' = Q' → MobEquiv P P' := by
  induction h with
  | rel x y hs =>
    intro P P' hP hP' hx hy
    subst hx hy
    rcases u0DeclStep_polynomial hP hP' hs with ⟨μ, hμ, rfl⟩ | rfl
    · exact mobEquiv_cubePull hP hμ
    · exact Relation.EqvGen.rel _ _ (MobStep.perm (Symmetry.gen 2).injective hP)
  | refl x =>
    intro P P' _ _ hx hy
    have e : P = P' := MvPolynomial.funext fun f ↦ congrFun (hx.trans hy.symm) f
    subst e
    exact Relation.EqvGen.refl P
  | symm x y _ ih =>
    intro P P' hP hP' hx hy
    exact Relation.EqvGen.symm _ _ (ih P' P hP' hP hy hx)
  | trans x y z hxy _ ih₁ ih₂ =>
    intro P P' hP hP' hx hz
    have hy : MultiAffine y :=
      (usm_declEquiv_multiAffine_iff hxy).mp (hx ▸ multiAffine_evalP hP)
    obtain ⟨P₂, hP₂, hy'⟩ := exists_polyMA_evalP_of_multiAffine hy
    exact Relation.EqvGen.trans _ _ _ (ih₁ P P₂ hP hP₂ hx hy') (ih₂ P₂ P' hP₂ hP' hy' hz)

/-- **Declared equivalence implies the slot-and-permutation relation** between multi-affine
polynomials, over an infinite field. Project-local; not a classification. -/
theorem mobEquiv_of_u0DeclEquiv [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') (h : U0DeclEquiv (evalP P) (evalP P')) : MobEquiv P P' :=
  usm_mobEquiv_of_declEquiv h P P' hP hP' rfl rfl

end Transport

/-! ## Project-local Mathlib supplement — separation with translation -/

section SeparateTransl

private theorem usm_nm_mul {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦
  (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

private theorem usm_nm_C {k : Fin 8} (c : K) : k ∉ (C c : MvPolynomial (Fin 8) K).vars := by
  simp [vars_C]

private theorem usm_nm_X {k w : Fin 8} (h : k ≠ w) : k ∉ (X w : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

private theorem usm_affIn_mono2 {m n : Fin 8} (hmn : m ≠ n) (a : K) (j : Fin 8) :
    AffIn j (C a * X m * X n : MvPolynomial (Fin 8) K) := by
  by_cases hm : j = m
  · subst hm
    exact ⟨0, C a * X n, by simp, usm_nm_mul (usm_nm_C a) (usm_nm_X hmn), by ring⟩
  by_cases hn : j = n
  · subst hn
    exact ⟨0, C a * X m, by simp, usm_nm_mul (usm_nm_C a) (usm_nm_X hmn.symm), by ring⟩
  exact affIn_of_notMem (usm_nm_mul (usm_nm_mul (usm_nm_C a) (usm_nm_X hm)) (usm_nm_X hn))

/-- The Miwa representative is multi-affine. -/
private theorem usm_polyMA_u0MiwaPoly (a b : K) : PolyMA (u0MiwaPoly a b) := fun j ↦
  ((((usm_affIn_mono2 (by decide) a j).add (usm_affIn_mono2 (by decide) b j)).sub
    (usm_affIn_mono2 (by decide) b j)).add (usm_affIn_mono2 (by decide) b j)).degreeOf_le_one

/-- **Separation (i) with translation**: no affine polynomial is related to a translated Miwa
representative. Project-local; about `MobEquiv`, not a classification. -/
theorem not_mobEquiv_affine_miwaTransl {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (t : K) : ¬ MobEquiv R (u0Transl t (u0MiwaPoly a b)) :=
  fun h ↦ not_mobEquiv_affine_miwa hd ha hb (Relation.EqvGen.trans _ _ _ h
    (Relation.EqvGen.symm _ _ (mobEquiv_u0Transl (usm_polyMA_u0MiwaPoly a b) t)))

/-- **Separation (iii) with translation**: no translated Miwa representative is related to a
scaled edge representative. Project-local; about `MobEquiv`, not a classification. -/
theorem not_mobEquiv_miwaTransl_edge {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (t : K) {κ a' b' : K}
    (c : K) (hκ : κ ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    ¬ MobEquiv (u0Transl t (u0MiwaPoly a b)) (C κ * u0EdgeQuad a' b' c) :=
  fun h ↦ not_mobEquiv_miwa_edge ha hb c hκ ha' hb' (Relation.EqvGen.trans _ _ _
    (mobEquiv_u0Transl (usm_polyMA_u0MiwaPoly a b) t) h)

end SeparateTransl

/-! ## The three branch families and their classification modulo the declared relation -/

section Family

/-- **The three branch kinds** of the degree-`≤ 2` `U₀` normal form. Project-local. -/
inductive U0Kind
  | affine
  | miwa
  | edge
  deriving DecidableEq

/-- **The branch families**: affine rank-one with all linear coefficients nonzero, translated
Miwa, and scaled edge quadrics. Project-local (chapter `Classification_CubeTypeU0SeparateMain`);
no parameter identification inside a family. -/
def U0Family : U0Kind → MvPolynomial (Fin 8) K → Prop
  | .affine, R => R.totalDegree ≤ 1 ∧ RankOne (fun i ↦ R.coeff (Finsupp.single i 1)) ∧
      ∀ i, R.coeff (Finsupp.single i 1) ≠ 0
  | .miwa, R => ∃ t a b : K, a ≠ 0 ∧ b ≠ 0 ∧ R = u0Transl t (u0MiwaPoly a b)
  | .edge, R => ∃ κ a b c : K, κ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ R = C κ * u0EdgeQuad a b c

/-- **Family members are multi-affine.** Project-local. -/
theorem U0Family.polyMA {k : U0Kind} {R : MvPolynomial (Fin 8) K} (h : U0Family k R) :
    PolyMA R := by
  cases k with
  | affine => exact fun v ↦ (degreeOf_le_totalDegree R v).trans h.1
  | miwa =>
    obtain ⟨t, a, b, -, -, rfl⟩ := h
    rw [u0Transl_eq_cubePull (usm_polyMA_u0MiwaPoly a b)]
    exact polyMA_cubePull _ _
  | edge =>
    obtain ⟨κ, a, b, c, -, -, -, rfl⟩ := h
    exact fun v ↦ (degreeOf_C_mul_le _ v κ).trans (polyMA_u0EdgeQuad a b c v)

/-- **The branch kind is a `MobEquiv` invariant** on the families (any field). Project-local;
not a classification of the (1a) strata. -/
theorem u0Kind_eq_of_mobEquiv {k l : U0Kind} {R R' : MvPolynomial (Fin 8) K}
    (hR : U0Family k R) (hR' : U0Family l R') (h : MobEquiv R R') : k = l := by
  cases k <;> cases l
  · rfl
  · obtain ⟨t, a, b, ha, hb, rfl⟩ := hR'
    exact absurd h (not_mobEquiv_affine_miwaTransl hR.1 ha hb t)
  · obtain ⟨κ, a, b, c, hκ, ha, hb, rfl⟩ := hR'
    exact absurd h (not_mobEquiv_affine_edge hR.1 c hκ ha hb)
  · obtain ⟨t, a, b, ha, hb, rfl⟩ := hR
    exact absurd (Relation.EqvGen.symm _ _ h) (not_mobEquiv_affine_miwaTransl hR'.1 ha hb t)
  · rfl
  · obtain ⟨t, a, b, ha, hb, rfl⟩ := hR
    obtain ⟨κ, a', b', c, hκ, ha', hb', rfl⟩ := hR'
    exact absurd h (not_mobEquiv_miwaTransl_edge ha hb t c hκ ha' hb')
  · obtain ⟨κ, a, b, c, hκ, ha, hb, rfl⟩ := hR
    exact absurd (Relation.EqvGen.symm _ _ h) (not_mobEquiv_affine_edge hR'.1 c hκ ha hb)
  · obtain ⟨κ, a', b', c, hκ, ha', hb', rfl⟩ := hR
    obtain ⟨t, a, b, ha, hb, rfl⟩ := hR'
    exact absurd (Relation.EqvGen.symm _ _ h) (not_mobEquiv_miwaTransl_edge ha hb t c hκ ha' hb')
  · rfl

/-- **The branch kind is an invariant of the declared relation** on the families, over an
infinite field. Project-local; not a classification of the (1a) strata modulo `G`. -/
theorem u0Kind_eq_of_u0DeclEquiv [Infinite K] {k l : U0Kind} {R R' : MvPolynomial (Fin 8) K}
    (hR : U0Family k R) (hR' : U0Family l R') (h : U0DeclEquiv (evalP R) (evalP R')) : k = l :=
  u0Kind_eq_of_mobEquiv hR hR' (mobEquiv_of_u0DeclEquiv hR.polyMA hR'.polyMA h)

/-- **The normal form lands in a family** (given full support). Project-local. -/
theorem u0Family_of_u0QuadNF {R : MvPolynomial (Fin 8) K} (hv : R.vars = Finset.univ)
    (h : U0QuadNF R) : ∃ k, U0Family k R := by
  obtain ⟨s₀, s₂, s₇, -, ⟨-, -, -, hd, hr⟩ | ⟨-, hs₀, b, hb, hR⟩ | ⟨hs₂, hs₀, hE⟩⟩ := h
  · refine ⟨.affine, hd, hr, fun i ↦ coeff_single_ne_zero_of_mem_vars hd ?_⟩
    rw [hv]; exact Finset.mem_univ i
  · exact ⟨.miwa, s₇ / s₀, s₀, b, hs₀, hb, hR⟩
  · refine ⟨.edge, s₂⁻¹, s₀, s₂, s₇, inv_ne_zero hs₂, hs₀, hs₂, ?_⟩
    rw [← hE, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs₂, C_1, one_mul]

/-- **The `U₀` part of tier (1b) modulo the declared relation**: over an infinite field, an
irreducible, multi-affine, full-support `R` of total degree `≤ 2` whose evaluation generically
agrees is declared-equivalent to a member of exactly one branch family. Project-local. Not a
classification of the (1a) strata `A · R`, no parameter identification inside a family, nothing in
total degree `≥ 3`, not N2/O2-complete, not BHCC. -/
theorem u0Quad_classification_mod_decl [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hga : GenericAgree (evalP R)) :
    ∃! k : U0Kind, ∃ R', U0Family k R' ∧ U0DeclEquiv (evalP R) (evalP R') := by
  obtain ⟨k, hk⟩ := u0Family_of_u0QuadNF hv ((genericAgree_iff_u0QuadNF hirr hR hd hv).mp hga)
  refine ⟨k, ⟨R, hk, Relation.EqvGen.refl _⟩, fun l ⟨R₂, hl, h₂⟩ ↦ ?_⟩
  exact u0Kind_eq_of_u0DeclEquiv hl hk (Relation.EqvGen.symm _ _ h₂)

end Family

/-! ## Normal forms inside the families for `MobEquiv` (not the declared relation) -/

section Norm

/-- An affine-slot cube pullback `(u_k, v_k, 0, 1)` of a multi-affine polynomial is the
substitution `X_k ↦ u_k X_k + v_k`. -/
private theorem usm_cubePull_affine {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (u v : Fin 8 → K) :
    cubePull P (fun k ↦ (u k, v k, 0, 1)) = aeval (fun k ↦ C (u k) * X k + C (v k)) P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

/-- `P ~ aeval (X_k ↦ u_k X_k + v_k) P` for multi-affine `P` and all `u_k ≠ 0`. -/
private theorem usm_mobEquiv_aeval {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {u : Fin 8 → K}
    (hu : ∀ k, u k ≠ 0) (v : Fin 8 → K) :
    MobEquiv P (aeval (fun k ↦ C (u k) * X k + C (v k)) P) := by
  rw [← usm_cubePull_affine hP]
  exact mobEquiv_cubePull hP fun k ↦ by simp [gdet, hu k]

private theorem usm_polyMA_sum_X : PolyMA (∑ i : Fin 8, (X i : MvPolynomial (Fin 8) K)) :=
  fun v ↦ (degreeOf_le_totalDegree _ v).trans ((totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ ↦ (totalDegree_X (R := K) i).le))

/-- **The affine family is one `MobEquiv` class**: `R ~ ∑ᵢ Xᵢ` when `deg R ≤ 1` and every linear
coefficient is nonzero. Project-local; about `MobEquiv`, NOT the declared relation. -/
theorem mobEquiv_affine_sum {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1)
    (hb : ∀ i, R.coeff (Finsupp.single i 1) ≠ 0) : MobEquiv R (∑ i : Fin 8, X i) := by
  have h := usm_mobEquiv_aeval usm_polyMA_sum_X hb ![R.coeff 0, 0, 0, 0, 0, 0, 0, 0]
  have e : aeval (fun k ↦ C (R.coeff (Finsupp.single k 1)) * X k +
      C (![R.coeff 0, 0, 0, 0, 0, 0, 0, 0] k)) (∑ i : Fin 8, (X i : MvPolynomial (Fin 8) K)) = R := by
    conv_rhs => rw [eq_C_add_sum_of_totalDegree_le_one hd]
    simp only [Fin.sum_univ_eight]
    simp
    ring
  rw [e] at h
  exact Relation.EqvGen.symm _ _ h

/-- **The translated Miwa family is one `MobEquiv` class**. Project-local; about `MobEquiv`, NOT
the declared relation. -/
theorem mobEquiv_miwaTransl_norm {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (t : K) :
    MobEquiv (u0Transl t (u0MiwaPoly a b)) (u0MiwaPoly 1 1) := by
  have h := usm_mobEquiv_aeval (usm_polyMA_u0MiwaPoly 1 1) (u := ![a, b, b, b, 1, 1, 1, 1])
    (fun k ↦ by fin_cases k <;> simp [ha, hb]) 0
  have e : aeval (fun k ↦ C (![a, b, b, b, 1, 1, 1, 1] k) * X k + C ((0 : Fin 8 → K) k))
      (u0MiwaPoly (1 : K) 1) = u0MiwaPoly a b := by
    simp [u0MiwaPoly]
  rw [e] at h
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (mobEquiv_u0Transl (usm_polyMA_u0MiwaPoly a b) t))
    (Relation.EqvGen.symm _ _ h)

/-- **Edge quadrics up to slot scalings**: `u0EdgeQuad a b c ~ u0EdgeQuad 1 1 c`. Project-local;
about `MobEquiv`, NOT the declared relation. -/
theorem mobEquiv_u0EdgeQuad_norm {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    MobEquiv (u0EdgeQuad a b c) (u0EdgeQuad 1 1 c) := by
  have h := usm_mobEquiv_aeval (polyMA_u0EdgeQuad 1 1 c) (u := ![a, a, b, a, b, a, b, b])
    (fun k ↦ by fin_cases k <;> simp [ha, hb]) 0
  have e : aeval (fun k ↦ C (![a, a, b, a, b, a, b, b] k) * X k + C ((0 : Fin 8 → K) k))
      (u0EdgeQuad (1 : K) 1 c) = u0EdgeQuad a b c := by
    simp [u0EdgeQuad]
  rw [e] at h
  exact Relation.EqvGen.symm _ _ h

/-- **Edge quadrics with nonzero constant**: `u0EdgeQuad 1 1 c ~ u0EdgeQuad 1 1 1` for `c ≠ 0`.
Project-local; about `MobEquiv`, NOT the declared relation (whether `c = 0` and `c = 1` are
related is not decided). -/
theorem mobEquiv_u0EdgeQuad_one {c : K} (hc : c ≠ 0) :
    MobEquiv (u0EdgeQuad 1 1 c) (u0EdgeQuad (1 : K) 1 1) := by
  have h := usm_mobEquiv_aeval (polyMA_u0EdgeQuad 1 1 c) (u := fun _ ↦ c) (fun _ ↦ hc) 0
  have e : aeval (fun k ↦ C ((fun _ ↦ c) k) * X k + C ((0 : Fin 8 → K) k))
      (u0EdgeQuad (1 : K) 1 c) = C (c ^ 2) * u0EdgeQuad 1 1 1 := by
    simp [u0EdgeQuad]
    ring
  rw [e] at h
  exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _
    (mobEquiv_C_mul (polyMA_u0EdgeQuad 1 1 1) (pow_ne_zero 2 hc)))

end Norm

end

end IntegrableSystems.CubeType
