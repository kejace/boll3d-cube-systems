module

public import IntegrableSystems.Classification.CubeTypeN2CACTranslate

/-!
# Irreducibility and full support under the reciprocal and common Möbius pullbacks

Blueprint chapter `Classification_CubeTypeN2CACRecip`.

* `coeff_mobPull4_recip`, `mobPull4_recip_recip` (any field): the reciprocal pullback
  `q* = mobPull4 q 0 1 1 0` has `q*_S = q_{Sᶜ}`, and `q** = q` for multi-affine `q`.
* `splitRankOne_mobPull4_recip_iff`, `mem_vars_mobPull4_recip`, `irreducible_mobPull4_recip`:
  for multi-affine `q`, `q*` has rank one along `A` iff `q` does; if `q` is irreducible with all
  four variables, so is `q*` (finite factor test `BHCC.irreducible_iff_not_splitRankOne`).
* `irreducible_mobPull4_dilate`, `mem_vars_mobPull4_dilate`, `mem_vars_mobPull4_translate`, and
  `irreducible_mobPull4_of_det`: every common pullback with `u z - v w ≠ 0` preserves
  "irreducible with all four variables" for multi-affine `q`.

Scope: irreducibility/support transport only; no consistency statement, not a CAC, N2 or O2
classification, and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the reciprocal pullback -/

/-- The reciprocal pullback as a multi-affine polynomial with complemented coefficients. -/
private theorem mobPull4_recip_eq (q : MvPolynomial (Fin 4) K) :
    mobPull4 q 0 1 1 0 =
      Multiaffine.polynomial fun S ↦ q.coeff (Multiaffine.squarefreeExponent Sᶜ) := by
  simp only [mobPull4, quadPull, Multiaffine.polynomial, map_zero, map_one, zero_mul, zero_add,
    one_mul, add_zero, Finset.prod_const_one, mul_one]
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ compl_involutive) _ _ fun T ↦ by simp

/-- **Reciprocal coefficients.** `(mobPull4 q 0 1 1 0)_S = q_{Sᶜ}`, any `q`. Project-local
(reciprocal transport, chapter `Classification_CubeTypeN2CACRecip`). -/
theorem coeff_mobPull4_recip (q : MvPolynomial (Fin 4) K) (S : Finset (Fin 4)) :
    (mobPull4 q 0 1 1 0).coeff (Multiaffine.squarefreeExponent S) =
      q.coeff (Multiaffine.squarefreeExponent Sᶜ) := by
  rw [mobPull4_recip_eq, Multiaffine.coeff_polynomial_squarefree]

/-- **Reciprocal involution.** For multi-affine `q`, `q** = q`. Project-local. -/
theorem mobPull4_recip_recip {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    mobPull4 (mobPull4 q 0 1 1 0) 0 1 1 0 = q := by
  rw [mobPull4_mobPull4 hq]
  have h := mobPull4_scalar hq 1
  simp only [one_pow, map_one, one_mul] at h
  rw [← h]
  congr 1 <;> ring

/-! ## Rank one and support under the reciprocal -/

/-- The complementary exponent `i ↦ 1 - mᵢ`. -/
private def flipExp (m : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ 1 - m i

private theorem flipExp_apply (m : Fin 4 →₀ ℕ) (i : Fin 4) : flipExp m i = 1 - m i := by
  simp [flipExp]

private theorem mix_apply (A : Finset (Fin 4)) (a b : Fin 4 →₀ ℕ) (i : Fin 4) :
    (a.filter (· ∈ A) + b.filter (· ∉ A)) i = if i ∈ A then a i else b i := by
  simp only [Finsupp.add_apply, Finsupp.filter_apply]
  split_ifs <;> simp

private theorem coeff_eq_zero_of_not_sf {p : MvPolynomial (Fin 4) K}
    (hp : ∀ i, p.degreeOf i ≤ 1) {m : Fin 4 →₀ ℕ} {i : Fin 4} (hm : 1 < m i) : p.coeff m = 0 := by
  by_contra h
  have := degreeOf_le_iff.mp (hp i) m (mem_support_iff.mpr h)
  omega

private theorem coeff_flip {p p' : MvPolynomial (Fin 4) K}
    (hrel : ∀ S, p'.coeff (Multiaffine.squarefreeExponent S) =
      p.coeff (Multiaffine.squarefreeExponent Sᶜ)) {m : Fin 4 →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    p'.coeff m = p.coeff (flipExp m) := by
  conv_lhs => rw [← Multiaffine.squarefreeExponent_support_eq m hm]
  rw [hrel]
  congr 1
  ext i
  rw [Multiaffine.squarefreeExponent_apply, flipExp_apply]
  have := hm i
  split_ifs with h
  · simp only [Finset.mem_compl, Finsupp.mem_support_iff, not_not] at h
    omega
  · simp only [Finset.mem_compl, Finsupp.mem_support_iff, not_not] at h
    omega

/-- Rank one transfers to a multi-affine `p'` whose coefficients are those of `p` at the
complements. -/
private theorem splitRankOne_of_compl {p p' : MvPolynomial (Fin 4) K}
    (hp' : ∀ i, p'.degreeOf i ≤ 1)
    (hrel : ∀ S, p'.coeff (Multiaffine.squarefreeExponent S) =
      p.coeff (Multiaffine.squarefreeExponent Sᶜ)) {A : Finset (Fin 4)}
    (h : BHCC.SplitRankOne A p) : BHCC.SplitRankOne A p' := by
  intro m m'
  by_cases hm : ∀ i, m i ≤ 1
  · by_cases hm' : ∀ i, m' i ≤ 1
    · have h1 : ∀ i, (m.filter (· ∈ A) + m'.filter (· ∉ A)) i ≤ 1 := fun i ↦ by
        rw [mix_apply]; split_ifs; exacts [hm i, hm' i]
      have h2 : ∀ i, (m'.filter (· ∈ A) + m.filter (· ∉ A)) i ≤ 1 := fun i ↦ by
        rw [mix_apply]; split_ifs; exacts [hm' i, hm i]
      rw [coeff_flip hrel hm, coeff_flip hrel hm', coeff_flip hrel h1, coeff_flip hrel h2,
        h (flipExp m) (flipExp m')]
      congr 2 <;> ext i <;> simp only [mix_apply, flipExp_apply] <;> split_ifs <;> rfl
    · push Not at hm'
      obtain ⟨i, hi⟩ := hm'
      rw [coeff_eq_zero_of_not_sf hp' hi, mul_zero]
      by_cases hiA : i ∈ A
      · rw [coeff_eq_zero_of_not_sf hp' (m := m'.filter (· ∈ A) + m.filter (· ∉ A)) (i := i)
          (by rw [mix_apply, if_pos hiA]; exact hi), mul_zero]
      · rw [coeff_eq_zero_of_not_sf hp' (m := m.filter (· ∈ A) + m'.filter (· ∉ A)) (i := i)
          (by rw [mix_apply, if_neg hiA]; exact hi), zero_mul]
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    rw [coeff_eq_zero_of_not_sf hp' hi, zero_mul]
    by_cases hiA : i ∈ A
    · rw [coeff_eq_zero_of_not_sf hp' (m := m.filter (· ∈ A) + m'.filter (· ∉ A)) (i := i)
        (by rw [mix_apply, if_pos hiA]; exact hi), zero_mul]
    · rw [coeff_eq_zero_of_not_sf hp' (m := m'.filter (· ∈ A) + m.filter (· ∉ A)) (i := i)
        (by rw [mix_apply, if_neg hiA]; exact hi), mul_zero]

/-- **Rank one along complements.** For multi-affine `q` and every split `A`, the reciprocal
`q*` has rank one along `A` iff `q` does. Project-local (finite factor test transport). -/
theorem splitRankOne_mobPull4_recip_iff {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (A : Finset (Fin 4)) :
    BHCC.SplitRankOne A (mobPull4 q 0 1 1 0) ↔ BHCC.SplitRankOne A q := by
  constructor
  · exact splitRankOne_of_compl hq fun S ↦ by rw [coeff_mobPull4_recip, compl_compl]
  · exact splitRankOne_of_compl (mobPull4_degreeOf_le q 0 1 1 0) (coeff_mobPull4_recip q)

/-- **Full support of the reciprocal.** A multi-affine irreducible `q` with all four variables
has a reciprocal `q*` with all four variables. Project-local. -/
theorem mem_vars_mobPull4_recip {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) (i : Fin 4) :
    i ∈ (mobPull4 q 0 1 1 0).vars := by
  by_contra hi
  have key : ∀ m, q.coeff m ≠ 0 → m i = 1 := by
    intro m hm
    have hsf : ∀ j, m j ≤ 1 := fun j ↦ degreeOf_le_iff.mp (hq j) m (mem_support_iff.mpr hm)
    rw [← Multiaffine.squarefreeExponent_support_eq m hsf, Multiaffine.squarefreeExponent_apply]
    split_ifs with h
    · rfl
    · exfalso
      apply hi
      rw [mem_vars_iff_mem_support]
      refine ⟨Multiaffine.squarefreeExponent m.supportᶜ, ?_, ?_⟩
      · rw [mem_support_iff, coeff_mobPull4_recip, compl_compl,
          Multiaffine.squarefreeExponent_support_eq m hsf]
        exact hm
      · rw [Multiaffine.squarefreeExponent_support]
        exact Finset.mem_compl.2 h
  have hvars : q.vars = Finset.univ := Finset.eq_univ_of_forall hv
  refine (BHCC.irreducible_iff_not_splitRankOne hirr.ne_zero hirr.not_isUnit hq).1 hirr {i}
    (by simp [hvars]) (Finset.singleton_nonempty i) (by
      rw [hvars]
      intro h
      have := congrArg Finset.card h
      simp at this) ?_
  intro m m'
  have hii : i ∈ ({i} : Finset (Fin 4)) := Finset.mem_singleton_self i
  by_cases h1 : m i = 1
  · by_cases h2 : m' i = 1
    · have e1 : m.filter (· ∈ ({i} : Finset (Fin 4))) + m'.filter (· ∉ ({i} : Finset (Fin 4))) =
          m' := by
        ext j
        rw [mix_apply]
        split_ifs with hj
        · rw [Finset.mem_singleton] at hj
          subst hj
          rw [h1, h2]
        · rfl
      have e2 : m'.filter (· ∈ ({i} : Finset (Fin 4))) + m.filter (· ∉ ({i} : Finset (Fin 4))) =
          m := by
        ext j
        rw [mix_apply]
        split_ifs with hj
        · rw [Finset.mem_singleton] at hj
          subst hj
          rw [h1, h2]
        · rfl
      rw [e1, e2, mul_comm]
    · have z1 : q.coeff m' = 0 := by
        by_contra h
        exact h2 (key _ h)
      have z2 : q.coeff (m'.filter (· ∈ ({i} : Finset (Fin 4))) +
          m.filter (· ∉ ({i} : Finset (Fin 4)))) = 0 := by
        by_contra h
        apply h2
        have := key _ h
        rwa [mix_apply, if_pos hii] at this
      rw [z1, z2, mul_zero, mul_zero]
  · have z1 : q.coeff m = 0 := by
      by_contra h
      exact h1 (key _ h)
    have z2 : q.coeff (m.filter (· ∈ ({i} : Finset (Fin 4))) +
        m'.filter (· ∉ ({i} : Finset (Fin 4)))) = 0 := by
      by_contra h
      apply h1
      have := key _ h
      rwa [mix_apply, if_pos hii] at this
    rw [z1, z2, zero_mul, zero_mul]

/-- **Irreducibility of the reciprocal.** A multi-affine irreducible `q` with all four variables
has an irreducible reciprocal `q* = mobPull4 q 0 1 1 0`. Project-local. -/
theorem irreducible_mobPull4_recip {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) : Irreducible (mobPull4 q 0 1 1 0) := by
  have hpv : (mobPull4 q 0 1 1 0).vars = Finset.univ :=
    Finset.eq_univ_of_forall (mem_vars_mobPull4_recip hq hirr hv)
  have hqv : q.vars = Finset.univ := Finset.eq_univ_of_forall hv
  have hp0 : mobPull4 q 0 1 1 0 ≠ 0 := by
    intro h
    rw [h, vars_0] at hpv
    exact Finset.univ_nonempty.ne_empty hpv.symm
  have hpu : ¬ IsUnit (mobPull4 q 0 1 1 0) := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    rw [hr, vars_C] at hpv
    exact Finset.univ_nonempty.ne_empty hpv.symm
  rw [BHCC.irreducible_iff_not_splitRankOne hp0 hpu (mobPull4_degreeOf_le q 0 1 1 0)]
  intro A hA hne hneq hsplit
  rw [hpv] at hA hneq
  exact (BHCC.irreducible_iff_not_splitRankOne hirr.ne_zero hirr.not_isUnit hq).1 hirr A
    (hqv ▸ hA) hne (hqv ▸ hneq) ((splitRankOne_mobPull4_recip_iff hq A).1 hsplit)

/-! ## Elementary pullbacks -/

private theorem mobPull4_dilate_eq_aeval {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (t : K) : mobPull4 q t 0 0 1 = aeval (fun i ↦ C t * X i) q := by
  conv_rhs => rw [← Multiaffine.polynomial_recover q hq]
  simp only [Multiaffine.polynomial, Multiaffine.recover, map_sum, map_mul, aeval_C,
    algebraMap_eq, map_prod, aeval_X, mobPull4, quadPull, map_one, map_zero, zero_mul,
    zero_add, add_zero, Finset.prod_const_one, mul_one]

private theorem aeval_aeval_of_inv {f g : Fin 4 → MvPolynomial (Fin 4) K}
    (h : ∀ i, aeval g (f i) = X i) (p : MvPolynomial (Fin 4) K) : aeval g (aeval f p) = p := by
  have e : (aeval g).comp (aeval f) = AlgHom.id K (MvPolynomial (Fin 4) K) :=
    algHom_ext fun i ↦ by rw [AlgHom.comp_apply, aeval_X, h, AlgHom.id_apply]
  exact congrArg (fun φ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K ↦ φ p) e

private theorem aeval_dilate_inv {a b : K} (h : a * b = 1) (i : Fin 4) :
    aeval (fun j ↦ C b * X j) (C a * X i : MvPolynomial (Fin 4) K) = X i := by
  rw [map_mul, aeval_X, aeval_C, algebraMap_eq, ← mul_assoc, ← map_mul, h, map_one, one_mul]

private theorem vars_aeval_subset {g : Fin 4 → MvPolynomial (Fin 4) K}
    (hg : ∀ j, (g j).vars ⊆ {j}) (p : MvPolynomial (Fin 4) K) : (aeval g p).vars ⊆ p.vars := by
  intro x hx
  rw [aeval_eq_bind₁] at hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 (vars_bind₁ g p hx)
  rw [Finset.mem_singleton.1 (hg j hxj)]
  exact hj

private theorem vars_C_mul_X_subset (a : K) (j : Fin 4) :
    (C a * X j : MvPolynomial (Fin 4) K).vars ⊆ {j} := by
  intro x hx
  have := vars_mul (C a) (X j) hx
  simpa [vars_C, vars_X] using this

private theorem vars_X_add_C_subset (a : K) (j : Fin 4) :
    (X j + C a : MvPolynomial (Fin 4) K).vars ⊆ {j} := by
  intro x hx
  have := vars_add_subset (X j) (C a) hx
  simpa [vars_C, vars_X] using this

/-- The dilation `(t, 0, 0, 1)`, `t ≠ 0`, preserves irreducibility of multi-affine `q`.
Project-local (it is the substitution `Xᵢ ↦ t Xᵢ`). -/
theorem irreducible_mobPull4_dilate {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hirr : Irreducible q) {t : K} (ht : t ≠ 0) : Irreducible (mobPull4 q t 0 0 1) := by
  rw [mobPull4_dilate_eq_aeval hq]
  let e : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
    AlgEquiv.ofAlgHom (aeval fun i ↦ C t * X i) (aeval fun i ↦ C t⁻¹ * X i)
      (algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, aeval_X, aeval_dilate_inv (inv_mul_cancel₀ ht), AlgHom.id_apply])
      (algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, aeval_X, aeval_dilate_inv (mul_inv_cancel₀ ht), AlgHom.id_apply])
  exact hirr.map e

/-- The dilation `(t, 0, 0, 1)`, `t ≠ 0`, keeps every variable of a multi-affine `q`.
Project-local. -/
theorem mem_vars_mobPull4_dilate {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    {t : K} (ht : t ≠ 0) {i : Fin 4} (hi : i ∈ q.vars) : i ∈ (mobPull4 q t 0 0 1).vars := by
  rw [mobPull4_dilate_eq_aeval hq]
  have hinv := aeval_aeval_of_inv (f := fun i ↦ C t * X i) (g := fun i ↦ C t⁻¹ * X i)
    (fun i ↦ aeval_dilate_inv (mul_inv_cancel₀ ht) i) q
  rw [← hinv] at hi
  exact vars_aeval_subset (fun j ↦ vars_C_mul_X_subset t⁻¹ j) _ hi

/-- The translation `(1, r, 0, 1)` keeps every variable of a multi-affine `q`. Project-local. -/
theorem mem_vars_mobPull4_translate {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (r : K) {i : Fin 4} (hi : i ∈ q.vars) : i ∈ (mobPull4 q 1 r 0 1).vars := by
  rw [mobPull4_translate_eq_aeval hq]
  have hinv := aeval_aeval_of_inv (f := fun i ↦ X i + C r) (g := fun i ↦ X i + C (-r))
    (fun i ↦ by simp) q
  rw [← hinv] at hi
  exact vars_aeval_subset (fun j ↦ vars_X_add_C_subset (-r) j) _ hi

/-! ## General common Möbius pullbacks -/

/-- Multi-affine, irreducible, with all four variables. -/
private def Good (p : MvPolynomial (Fin 4) K) : Prop :=
  (∀ i, p.degreeOf i ≤ 1) ∧ Irreducible p ∧ ∀ i, i ∈ p.vars

private theorem good_translate {p : MvPolynomial (Fin 4) K} (hp : Good p) (r : K) :
    Good (mobPull4 p 1 r 0 1) :=
  ⟨mobPull4_degreeOf_le p 1 r 0 1, irreducible_mobPull4_translate hp.1 hp.2.1 r,
    fun i ↦ mem_vars_mobPull4_translate hp.1 r (hp.2.2 i)⟩

private theorem good_dilate {p : MvPolynomial (Fin 4) K} (hp : Good p) {t : K} (ht : t ≠ 0) :
    Good (mobPull4 p t 0 0 1) :=
  ⟨mobPull4_degreeOf_le p t 0 0 1, irreducible_mobPull4_dilate hp.1 hp.2.1 ht,
    fun i ↦ mem_vars_mobPull4_dilate hp.1 ht (hp.2.2 i)⟩

private theorem good_recip {p : MvPolynomial (Fin 4) K} (hp : Good p) :
    Good (mobPull4 p 0 1 1 0) :=
  ⟨mobPull4_degreeOf_le p 0 1 1 0, irreducible_mobPull4_recip hp.1 hp.2.1 hp.2.2,
    mem_vars_mobPull4_recip hp.1 hp.2.1 hp.2.2⟩

private theorem good_scalar {p : MvPolynomial (Fin 4) K} (hp : Good p) {c : K} (hc : c ≠ 0) :
    Good (mobPull4 p c 0 0 c) := by
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  refine ⟨mobPull4_degreeOf_le p c 0 0 c, ?_, ?_⟩ <;> rw [mobPull4_scalar hp.1]
  · exact (irreducible_isUnit_mul ((Ne.isUnit hc4).map C)).2 hp.2.1
  · rw [vars_C_mul _ hc4]
    exact hp.2.2

private theorem good_upper {p : MvPolynomial (Fin 4) K} (hp : Good p) {a b c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : Good (mobPull4 p a b 0 c) := by
  have e : mobPull4 p a b 0 c =
      mobPull4 (mobPull4 (mobPull4 p c 0 0 c) (a / c) 0 0 1) 1 (b / a) 0 1 := by
    rw [mobPull4_mobPull4 (mobPull4_degreeOf_le p c 0 0 c), mobPull4_mobPull4 hp.1]
    congr 1 <;> field_simp <;> ring
  rw [e]
  exact good_translate (good_dilate (good_scalar hp hc) (div_ne_zero ha hc)) _

/-- **Irreducibility and full support under common Möbius maps.** For multi-affine irreducible
`q` with all four variables and `u z - v w ≠ 0`, `mobPull4 q u v w z` is irreducible with all
four variables. Project-local (factorization into translations, dilations, scalars and the
reciprocal). -/
theorem irreducible_mobPull4_of_det {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hirr : Irreducible q) (hv : ∀ i, i ∈ q.vars) {u v w z : K} (hdet : u * z - v * w ≠ 0) :
    Irreducible (mobPull4 q u v w z) ∧ ∀ i, i ∈ (mobPull4 q u v w z).vars := by
  have hg : Good q := ⟨hq, hirr, hv⟩
  suffices h : Good (mobPull4 q u v w z) from ⟨h.2.1, h.2.2⟩
  by_cases hw : w = 0
  · subst hw
    rw [mul_zero, sub_zero] at hdet
    exact good_upper hg (left_ne_zero_of_mul hdet) (right_ne_zero_of_mul hdet)
  · have hc : v - u * z / w ≠ 0 := by
      have e : v - u * z / w = -(u * z - v * w) / w := by
        field_simp
        ring
      rw [e]
      exact div_ne_zero (neg_ne_zero.2 hdet) hw
    have e : mobPull4 q u v w z =
        mobPull4 (mobPull4 (mobPull4 q 1 (u / w) 0 1) 0 1 1 0) w z 0 (v - u * z / w) := by
      rw [mobPull4_mobPull4 (mobPull4_degreeOf_le q 1 (u / w) 0 1), mobPull4_mobPull4 hq]
      congr 1 <;> field_simp <;> ring
    rw [e]
    exact good_upper (good_recip (good_translate hg _)) hw hc

end

end IntegrableSystems.CubeType
