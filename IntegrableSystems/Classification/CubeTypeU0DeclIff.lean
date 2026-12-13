module

public import IntegrableSystems.Classification.CubeTypeU0DeclParams
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# Parameters of the Miwa and edge families modulo the declared relation: the iffs

Blueprint chapter `Classification_CubeTypeU0DeclIff`.

* `u0DeclEquiv_miwa_iff_transl`: translated Miwa members are declared-equivalent iff their
  ratios agree (`a' * b = a * b'`), at any translations; `u0DeclEquiv_miwa_normal`,
  `u0DeclEquiv_miwa_normal_iff`: the normal form `M 1 r` and its uniqueness.
* `u0DeclEquiv_edge_flag`: the exceptional flag `a + b = 0 ∧ c ≠ 0` is an invariant;
  `u0DeclEquiv_u0EdgeQuad_iff`: complete parameter iff of the edge quadrics.
* `u0DeclEquiv_edge_normal`, `u0DeclEquiv_edge_normal_iff`, `not_u0DeclEquiv_edge_exc`: the edge
  normal forms `E 1 r 0` (unique up to `r ↦ -r`) and `E 1 (-1) 1`.
* `u0Family_miwa_declClass`, `u0Family_edge_declClass`: family-level classification of the
  Miwa and edge families modulo the declared relation.

Hypotheses: the necessity directions need `K` infinite and `2 ≠ 0`.

Scope: the Miwa and edge families only. Nothing here concerns the affine family, is a
classification of the (1a) strata modulo `G`, a statement in total degree `≥ 3`, N2/O2-complete,
or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — translated Miwa modulo the declared relation -/

section Miwa

/-- **Miwa iff at any translations**: `T_t M_{a,b} ∼ T_{t'} M_{a',b'}` iff `a' b = a b'`
(infinite `K`, `2 ≠ 0`). Project-local. -/
theorem u0DeclEquiv_miwa_iff_transl [Infinite K] (h2 : (2 : K) ≠ 0) {t t' a b a' b' : K}
    (ha : a ≠ 0) (ha' : a' ≠ 0) :
    U0DeclEquiv (evalP (u0Transl t (u0MiwaPoly a b)))
      (evalP (u0Transl t' (u0MiwaPoly a' b'))) ↔ a' * b = a * b' :=
  ⟨u0DeclEquiv_miwa_ratio h2, u0DeclEquiv_miwa_of_ratio_transl ha ha'⟩

/-- **Miwa normal form**: `T_t M_{a,b} ∼ M_{1,b/a}` over any field. Project-local. -/
theorem u0DeclEquiv_miwa_normal {a : K} (ha : a ≠ 0) (b t : K) :
    U0DeclEquiv (evalP (u0Transl t (u0MiwaPoly a b))) (evalP (u0MiwaPoly 1 (b / a))) := by
  have h := u0DeclEquiv_miwa_of_ratio_transl (t := t) (t' := 0) (b := b) (b' := b / a) ha
    one_ne_zero (by field_simp)
  rwa [u0Transl_zero] at h

/-- **Uniqueness of the Miwa normal form** (infinite `K`, `2 ≠ 0`). Project-local. -/
theorem u0DeclEquiv_miwa_normal_iff [Infinite K] (h2 : (2 : K) ≠ 0) (r r' : K) :
    U0DeclEquiv (evalP (u0MiwaPoly 1 r)) (evalP (u0MiwaPoly 1 r')) ↔ r = r' := by
  have h := u0DeclEquiv_miwa_iff_transl (t := 0) (t' := 0) (b := r) (b' := r') h2
    (one_ne_zero (α := K)) one_ne_zero
  rw [u0Transl_zero, u0Transl_zero] at h
  rw [h, one_mul, one_mul]

end Miwa

/-! ## Project-local Mathlib supplement — the edge family modulo the declared relation -/

section Edge

/-- One direction of the flag invariance. -/
private theorem udi_edge_flag_mp [Infinite K] (h2 : (2 : K) ≠ 0) {a b c a' b' c' : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (h : U0DeclEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad a' b' c')))
    (hab : a + b = 0) (hc : c ≠ 0) : a' + b' = 0 ∧ c' ≠ 0 := by
  have hr := u0DeclEquiv_edge_ratio_sq ha hb ha' hb' h
  obtain rfl : b = -a := by linear_combination hab
  have hsq : (b' - a') * (b' + a') = 0 := by
    have : a ^ 2 * ((b' - a') * (b' + a')) = 0 := by linear_combination -hr
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 ha)
  rcases mul_eq_zero.1 hsq with h1 | h1
  · exfalso
    obtain rfl : a' = b' := by linear_combination -h1
    have h2a : (2 : K) * a' ≠ 0 := mul_ne_zero h2 ha'
    have e1 := u0DeclEquiv_u0EdgeQuad_transl ha' ha' c' (-c' / (2 * a'))
    have e0 : c' + -c' / (2 * a') * (a' + a') = 0 := by field_simp; ring
    rw [e0] at e1
    have e2 := u0DeclEquiv_u0EdgeQuad_twist a' a'
    have e := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h e1) e2
    exact hc ((u0DeclEquiv_edge_c_iff h2 ha ha' e).2 rfl)
  · obtain rfl : b' = -a' := by linear_combination h1
    refine ⟨by ring, fun hc' ↦ hc ?_⟩
    exact (u0DeclEquiv_edge_c_iff h2 ha ha' h).2 hc'

/-- **Global necessity of the exceptional flag**: under `E_{a,b,c} ∼ E_{a',b',c'}` the flag
`a + b = 0 ∧ c ≠ 0` is preserved (infinite `K`, `2 ≠ 0`). Project-local. -/
theorem u0DeclEquiv_edge_flag [Infinite K] (h2 : (2 : K) ≠ 0) {a b c a' b' c' : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (h : U0DeclEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad a' b' c'))) :
    (a + b = 0 ∧ c ≠ 0) ↔ (a' + b' = 0 ∧ c' ≠ 0) :=
  ⟨fun hL ↦ udi_edge_flag_mp h2 ha hb ha' hb' h hL.1 hL.2,
    fun hR ↦ udi_edge_flag_mp h2 ha' hb' ha hb (Relation.EqvGen.symm _ _ h) hR.1 hR.2⟩

/-- **Edge iff**: the complete parameter classification of the edge quadrics modulo the declared
relation (infinite `K`, `2 ≠ 0`). Project-local. -/
theorem u0DeclEquiv_u0EdgeQuad_iff [Infinite K] (h2 : (2 : K) ≠ 0) {a b c a' b' c' : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    U0DeclEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad a' b' c')) ↔
      a' ^ 2 * b ^ 2 = a ^ 2 * b' ^ 2 ∧ ((a + b = 0 ∧ c ≠ 0) ↔ (a' + b' = 0 ∧ c' ≠ 0)) :=
  ⟨fun h ↦ ⟨u0DeclEquiv_edge_ratio_sq ha hb ha' hb' h, u0DeclEquiv_edge_flag h2 ha hb ha' hb' h⟩,
    fun h ↦ u0DeclEquiv_u0EdgeQuad_of_params ha hb ha' hb' h.1 h.2⟩

/-- A nonzero scalar multiple of an edge quadric is declared-equivalent to it. -/
private theorem udi_scalar {κ : K} (hκ : κ ≠ 0) (a b c : K) :
    U0DeclEquiv (evalP (C κ * u0EdgeQuad a b c)) (evalP (u0EdgeQuad a b c)) := by
  refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨multiAffine_evalP
    (polyMA_u0EdgeQuad a b c), ?_, Or.inl ⟨κ, hκ, ?_⟩⟩)
  · have hP : PolyMA (C κ * u0EdgeQuad a b c) := fun v ↦
      (degreeOf_C_mul_le _ _ _).trans (polyMA_u0EdgeQuad a b c v)
    exact multiAffine_evalP hP
  · funext f
    simp [evalP]

/-- **Edge normal forms** (any field): off the flag `C κ * E_{a,b,c} ∼ E_{1,b/a,0}`; on the flag
`C κ * E_{a,b,c} ∼ E_{1,-1,1}`. Project-local. -/
theorem u0DeclEquiv_edge_normal {κ a b : K} (hκ : κ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    (¬(a + b = 0 ∧ c ≠ 0) →
        U0DeclEquiv (evalP (C κ * u0EdgeQuad a b c)) (evalP (u0EdgeQuad 1 (b / a) 0))) ∧
      (a + b = 0 → c ≠ 0 →
        U0DeclEquiv (evalP (C κ * u0EdgeQuad a b c)) (evalP (u0EdgeQuad 1 (-1) 1))) := by
  refine ⟨fun hn ↦ ?_, fun hab hc ↦ ?_⟩
  · refine Relation.EqvGen.trans _ _ _ (udi_scalar hκ a b c)
      (u0DeclEquiv_u0EdgeQuad_of_params ha hb one_ne_zero (div_ne_zero hb ha) ?_ ?_)
    · field_simp
    · exact ⟨fun h ↦ (hn h).elim, fun h ↦ (h.2 rfl).elim⟩
  · refine Relation.EqvGen.trans _ _ _ (udi_scalar hκ a b c)
      (u0DeclEquiv_u0EdgeQuad_of_params ha hb one_ne_zero (by norm_num) ?_ ?_)
    · obtain rfl : b = -a := by linear_combination hab
      ring
    · exact ⟨fun _ ↦ ⟨by ring, one_ne_zero⟩, fun _ ↦ ⟨hab, hc⟩⟩

/-- **Uniqueness of the edge normal form up to sign** (infinite `K`, `2 ≠ 0`). Project-local. -/
theorem u0DeclEquiv_edge_normal_iff [Infinite K] (h2 : (2 : K) ≠ 0) {r r' : K} (hr : r ≠ 0)
    (hr' : r' ≠ 0) :
    U0DeclEquiv (evalP (u0EdgeQuad 1 r 0)) (evalP (u0EdgeQuad 1 r' 0)) ↔ r' ^ 2 = r ^ 2 := by
  rw [u0DeclEquiv_u0EdgeQuad_iff h2 one_ne_zero hr one_ne_zero hr']
  simp only [one_pow, one_mul, ne_eq, not_true_eq_false, and_false, and_true]
  exact eq_comm

/-- **The exceptional edge class is separate** (infinite `K`, `2 ≠ 0`). Project-local. -/
theorem not_u0DeclEquiv_edge_exc [Infinite K] (h2 : (2 : K) ≠ 0) {r : K} (hr : r ≠ 0) :
    ¬ U0DeclEquiv (evalP (u0EdgeQuad 1 (-1) 1)) (evalP (u0EdgeQuad 1 r 0)) := by
  intro h
  have := (u0DeclEquiv_edge_flag h2 one_ne_zero (neg_ne_zero.2 one_ne_zero) one_ne_zero hr h).1
    ⟨by ring, one_ne_zero⟩
  exact this.2 rfl

end Edge

/-! ## Project-local Mathlib supplement — family-level classes -/

section Family

/-- **Miwa family modulo the declared relation**: every member is declared-equivalent to exactly
one normal form `M_{1,r}`, `r ≠ 0` (infinite `K`, `2 ≠ 0`). Project-local. -/
theorem u0Family_miwa_declClass [Infinite K] (h2 : (2 : K) ≠ 0) {R : MvPolynomial (Fin 8) K}
    (hR : U0Family .miwa R) : ∃! r : K, r ≠ 0 ∧ U0DeclEquiv (evalP R) (evalP (u0MiwaPoly 1 r)) := by
  obtain ⟨t, a, b, ha, hb, rfl⟩ := hR
  refine ⟨b / a, ⟨div_ne_zero hb ha, u0DeclEquiv_miwa_normal ha b t⟩, fun r' ⟨_, hr'⟩ ↦ ?_⟩
  exact ((u0DeclEquiv_miwa_normal_iff h2 _ _).1 (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ hr') (u0DeclEquiv_miwa_normal ha b t)))

/-- **Edge family modulo the declared relation**: a member is declared-equivalent to `E_{1,-1,1}`
iff it is equivalent to no `E_{1,r,0}` with `r ≠ 0` (so exactly one alternative holds, the second
being nonempty by `u0DeclEquiv_edge_normal`), and the second normal form is unique up to
`r ↦ -r` (infinite `K`, `2 ≠ 0`). Project-local. -/
theorem u0Family_edge_declClass [Infinite K] (h2 : (2 : K) ≠ 0) {R : MvPolynomial (Fin 8) K}
    (hR : U0Family .edge R) :
    (U0DeclEquiv (evalP R) (evalP (u0EdgeQuad 1 (-1) 1)) ↔
        ¬ ∃ r : K, r ≠ 0 ∧ U0DeclEquiv (evalP R) (evalP (u0EdgeQuad 1 r 0))) ∧
      ∀ r r' : K, r ≠ 0 → r' ≠ 0 → U0DeclEquiv (evalP R) (evalP (u0EdgeQuad 1 r 0)) →
        U0DeclEquiv (evalP R) (evalP (u0EdgeQuad 1 r' 0)) → r' = r ∨ r' = -r := by
  obtain ⟨κ, a, b, c, hκ, ha, hb, rfl⟩ := hR
  refine ⟨⟨fun hE ⟨r, hr, hrE⟩ ↦ not_u0DeclEquiv_edge_exc h2 hr
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hE) hrE), fun hn ↦ ?_⟩, ?_⟩
  · by_cases hL : a + b = 0 ∧ c ≠ 0
    · exact (u0DeclEquiv_edge_normal hκ ha hb c).2 hL.1 hL.2
    · exact (hn ⟨b / a, div_ne_zero hb ha, (u0DeclEquiv_edge_normal hκ ha hb c).1 hL⟩).elim
  · intro r r' hr hr' h1 h2'
    have h := (u0DeclEquiv_edge_normal_iff h2 hr hr').1
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2')
    have : (r' - r) * (r' + r) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h3 | h3
    · exact Or.inl (by linear_combination h3)
    · exact Or.inr (by linear_combination h3)

end Family

end

end IntegrableSystems.CubeType
