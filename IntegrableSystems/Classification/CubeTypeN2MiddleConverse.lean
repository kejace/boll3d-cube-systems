module

public import IntegrableSystems.Classification.CubeTypeN2MiddlePencil
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport
public import IntegrableSystems.Classification.CubeTypeN2Linear

/-!
# N2 middle square: the converse (normal forms have generic agreement)

Blueprint chapter `Classification_CubeTypeN2MiddleConverse`.

* `homog_prod_affine`, `homog_add_fn`, `homog_smul_fn`: the homogenization of products of
  one-slot affine factors, and its linearity.
* `evalP_eq_midQ`: on the middle stratum `evalP R` is `midQ R` of the slots `2, 4, 6, 7`.
* `midConvFactor`, `midConv`, `midConvFactor_update_seven`, `multiAffine_midConv`: the comparison
  function `Q'_R = s⁻¹ (∏_{i ∈ {0,1,3,5}} n̂(f_i)) evalP R`.
* `gaugeRelG_midNF1`, …, `gaugeRelG_midNF5`: the gauge identities between the seeds `midF1`–`midF5`
  and `Q'_R` for the five normal forms.
* `exists_midF1_poleWitness`, …, `exists_midF5_poleWitness`: pole-avoiding witnesses.
* `genericAgree_of_midNF`: `MidNF R ⇒ GenericAgree (evalP R)` over any infinite field;
  `genericAgree_iff_midNF`: the middle-stratum iff (algebraically closed, irreducible,
  `vars R = {2, 4, 6, 7}`).

Scope: the middle square stratum (`u = 2`) only. No separation of the normal forms; the middle
stratum is not classified up to moduli, and N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — homogenization of affine products -/

section Homog

/-- **Homogenization of a product of one-slot affine factors**:
`homog (f ↦ ∏ (u_i f_i + v_i)) n e = ∏ (u_i n_i + v_i e_i)`. Project-local: the gauge
identities of the middle normal forms. -/
theorem homog_prod_affine (u v n e : Fin 8 → K) :
    homog (A := K) (fun f ↦ ∏ i, (u i * f i + v i)) n e = ∏ i, (u i * n i + v i * e i) := by
  have hb : ∀ S : Finset (Fin 8), (∏ i, (u i * boolVec S i + v i)) =
      (∏ i ∈ S, (u i + v i)) * ∏ i ∈ Sᶜ, v i := by
    intro S
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [boolVec, hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [boolVec, Finset.mem_compl.mp hi]
  have hr : ∏ i, (u i * n i + v i * e i) = ∏ i, ((u i + v i) * n i + v i * (e i - n i)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hr, Finset.prod_add, Finset.powerset_univ, homog]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hb, Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← Finset.compl_eq_univ_sdiff]
  ring

/-- **Additivity of the homogenization** in the equation. Project-local (public version of a
private `CubeTypeGauge` lemma). -/
theorem homog_add_fn (Q R : (Fin 8 → K) → K) (n e : Fin 8 → K) :
    homog (A := K) (fun f ↦ Q f + R f) n e = homog (A := K) Q n e + homog (A := K) R n e := by
  simp only [homog, Algebra.algebraMap_self, RingHom.id_apply, add_mul, Finset.sum_add_distrib]

/-- **Homogeneity of the homogenization** in the equation. Project-local (public version of a
private `CubeTypeGauge` lemma). -/
theorem homog_smul_fn (u : K) (Q : (Fin 8 → K) → K) (n e : Fin 8 → K) :
    homog (A := K) (fun f ↦ u * Q f) n e = u * homog (A := K) Q n e := by
  simp only [homog, Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The homogenization of a finite weighted sum. -/
private theorem homog_sum_fn {m : ℕ} (w : Fin m → K) (Q : Fin m → (Fin 8 → K) → K)
    (n e : Fin 8 → K) :
    homog (A := K) (fun f ↦ ∑ j, w j * Q j f) n e = ∑ j, w j * homog (A := K) (Q j) n e := by
  simp only [homog, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring

/-- The seed monomial with the slots of `S` and `1` elsewhere. -/
private def selT (S : Finset (Fin 8)) (f : Fin 8 → K) : K :=
  ∏ i, if i ∈ S then f i else 1

/-- The gauged monomial: `a f_i + b` at the slots of `S` and `c f_i + d` elsewhere. -/
private def selL (a b c d : K) (S : Finset (Fin 8)) (f : Fin 8 → K) : K :=
  ∏ i, if i ∈ S then a * f i + b else c * f i + d

private theorem homog_selT (S : Finset (Fin 8)) (n e : Fin 8 → K) :
    homog (A := K) (selT (K := K) S) n e = ∏ i, if i ∈ S then n i else e i := by
  have : selT (K := K) S = fun f ↦ ∏ i, ((if i ∈ S then (1 : K) else 0) * f i +
      (if i ∈ S then 0 else 1)) :=
    funext fun f ↦ Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [this, homog_prod_affine]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> ring

private theorem homog_selL (a b c d : K) (S : Finset (Fin 8)) (n e : Fin 8 → K) :
    homog (A := K) (selL a b c d S) n e =
      ∏ i, if i ∈ S then a * n i + b * e i else c * n i + d * e i := by
  have : selL a b c d S = fun f ↦ ∏ i, ((if i ∈ S then a else c) * f i +
      (if i ∈ S then b else d)) :=
    funext fun f ↦ Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [this, homog_prod_affine]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- The gauge relation between a weighted sum of seed monomials and the same sum of gauged
monomials. -/
private theorem gaugeRelG_selSum {m : ℕ} (w : Fin m → K) (S : Fin m → Finset (Fin 8))
    (a b c d : K) :
    GaugeRelG a b c d (homog (A := K) fun f ↦ ∑ j, w j * selT (S j) f)
      (homog (A := K) fun f ↦ ∑ j, w j * selL a b c d (S j) f) := by
  intro n e
  rw [homog_sum_fn w (fun j ↦ selT (S j)), homog_sum_fn w (fun j ↦ selL a b c d (S j))]
  simp only [homog_selT, homog_selL]

end Homog

/-! ## Project-local Mathlib supplement — the comparison function -/

section Conv

variable {R : MvPolynomial (Fin 8) K}

/-- **A middle polynomial is a function of its four slots**: if `vars R ⊆ {2, 4, 6, 7}`, then
`evalP R f = midQ R f₂ f₄ f₆ f₇`. Project-local. -/
theorem evalP_eq_midQ (hv : R.vars ⊆ principalSupport 2) (f : Fin 8 → K) :
    evalP R f = midQ R (f 2) (f 4) (f 6) (f 7) := by
  rw [midQ_eq]
  refine evalP_congr_vars fun v hv' ↦ ?_
  have h := hv hv'
  simp only [principalSupport, Matrix.cons_val, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- The factor `s⁻¹ ∏_{i ∈ {0,1,3,5}} n̂(f_i)` over the inactive slots. Project-local. -/
def midConvFactor (n : Fin 2 → K) (s : K) (f : Fin 8 → K) : K :=
  s⁻¹ * ∏ i ∈ ({0, 1, 3, 5} : Finset (Fin 8)), vEv n (f i)

/-- **The comparison function** `Q'_R f = s⁻¹ (∏_{i ∈ {0,1,3,5}} n̂(f_i)) evalP R f`.
Project-local: the gauge partner of a seed. -/
def midConv (R : MvPolynomial (Fin 8) K) (n : Fin 2 → K) (s : K) (f : Fin 8 → K) : K :=
  midConvFactor n s f * evalP R f

/-- **The factor does not read the last value.** Project-local. -/
theorem midConvFactor_update_seven (n : Fin 2 → K) (s : K) (f : Fin 8 → K) (y : K) :
    midConvFactor n s (update f 7 y) = midConvFactor n s f := by
  unfold midConvFactor
  refine congrArg _ (Finset.prod_congr rfl fun i hi ↦ ?_)
  have : i ≠ 7 := by rintro rfl; simp at hi
  rw [update_of_ne this]

private theorem multiAffine_midConvFactor (n : Fin 2 → K) (s : K) :
    MultiAffine (midConvFactor n s) := by
  intro f i y
  fin_cases i <;> simp [midConvFactor, Finset.prod_insert, update, vEv] <;> try ring

/-- **The comparison function is multi-affine**. Project-local. -/
theorem multiAffine_midConv (hR : PolyMA R) (hv : R.vars ⊆ principalSupport 2)
    (n : Fin 2 → K) (s : K) : MultiAffine (midConv R n s) := by
  intro f i y
  by_cases hi : i ∈ ({0, 1, 3, 5} : Finset (Fin 8))
  · have hind : ∀ z, evalP R (update f i z) = evalP R f := fun z ↦
      evalP_congr_vars fun v hv' ↦ by
        have hne : v ≠ i := by
          rintro rfl
          have h := hv hv'
          simp only [principalSupport, Matrix.cons_val, Finset.mem_insert,
            Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl <;> simp at hi
        rw [update_of_ne hne]
    simp only [midConv, hind, multiAffine_midConvFactor n s f i y]
    ring
  · have hind : ∀ z, midConvFactor n s (update f i z) = midConvFactor n s f := fun z ↦ by
      unfold midConvFactor
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have : j ≠ i := by rintro rfl; exact hi hj
      rw [update_of_ne this]
    simp only [midConv, hind, multiAffine_evalP hR f i y]
    ring

end Conv

/-! ## Project-local Mathlib supplement — the gauge identities -/

section Gauge

variable {R : MvPolynomial (Fin 8) K}

/-- **Gauge identity, NF1**: if `midQ R = A ℓ̂n̂n̂ℓ̂ + B n̂ℓ̂ℓ̂n̂` (`A ≠ 0`) and
`vars R ⊆ {2, 4, 6, 7}`, then the seed `midF1 (B / A)` and `midConv R n A` are related by the
gauge `(ℓ₁ - ℓ₀, ℓ₀; n₁ - n₀, n₀)`. Project-local. -/
theorem gaugeRelG_midNF1 (hv : R.vars ⊆ principalSupport 2) {ℓ n : Fin 2 → K} {A B : K}
    (hA : A ≠ 0) (h : ∀ a b c d, midQ R a b c d =
      A * (vEv ℓ a * vEv n b * vEv n c * vEv ℓ d) + B * (vEv n a * vEv ℓ b * vEv ℓ c * vEv n d)) :
    GaugeRelG (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (homog (A := K) (evalP (midF1 (B / A))))
      (homog (A := K) (midConv R n A)) := by
  have hF : evalP (midF1 (B / A)) =
      fun f ↦ ∑ j, ![1, B / A] j * selT (![{2, 7}, {4, 6}] j) f := by
    funext f
    simp [evalP, midF1, selT, Fin.sum_univ_two]
    ring
  have hQ : midConv R n A = fun f ↦ ∑ j, ![1, B / A] j *
      selL (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (![{2, 7}, {4, 6}] j) f := by
    funext f
    simp [midConv, midConvFactor, evalP_eq_midQ hv, h, selL, Fin.prod_univ_eight,
      Fin.sum_univ_two, Finset.prod_insert, vEv]
    field_simp
    ring
  rw [hF, hQ]
  exact gaugeRelG_selSum _ _ _ _ _ _

/-- **Gauge identity, NF2**: `midQ R = A ℓ̂ℓ̂n̂n̂ + B n̂n̂ℓ̂ℓ̂` and the seed `midF2 (B / A)`.
Project-local. -/
theorem gaugeRelG_midNF2 (hv : R.vars ⊆ principalSupport 2) {ℓ n : Fin 2 → K} {A B : K}
    (hA : A ≠ 0) (h : ∀ a b c d, midQ R a b c d =
      A * (vEv ℓ a * vEv ℓ b * vEv n c * vEv n d) + B * (vEv n a * vEv n b * vEv ℓ c * vEv ℓ d)) :
    GaugeRelG (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (homog (A := K) (evalP (midF2 (B / A))))
      (homog (A := K) (midConv R n A)) := by
  have hF : evalP (midF2 (B / A)) =
      fun f ↦ ∑ j, ![1, B / A] j * selT (![{2, 4}, {6, 7}] j) f := by
    funext f
    simp [evalP, midF2, selT, Fin.sum_univ_two]
    ring
  have hQ : midConv R n A = fun f ↦ ∑ j, ![1, B / A] j *
      selL (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (![{2, 4}, {6, 7}] j) f := by
    funext f
    simp [midConv, midConvFactor, evalP_eq_midQ hv, h, selL, Fin.prod_univ_eight,
      Fin.sum_univ_two, Finset.prod_insert, vEv]
    field_simp
    ring
  rw [hF, hQ]
  exact gaugeRelG_selSum _ _ _ _ _ _

/-- **Gauge identity, NF3**: `midQ R = A ℓ̂n̂ℓ̂n̂ + B n̂ℓ̂n̂ℓ̂` and the seed `midF3 (B / A)`.
Project-local. -/
theorem gaugeRelG_midNF3 (hv : R.vars ⊆ principalSupport 2) {ℓ n : Fin 2 → K} {A B : K}
    (hA : A ≠ 0) (h : ∀ a b c d, midQ R a b c d =
      A * (vEv ℓ a * vEv n b * vEv ℓ c * vEv n d) + B * (vEv n a * vEv ℓ b * vEv n c * vEv ℓ d)) :
    GaugeRelG (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (homog (A := K) (evalP (midF3 (B / A))))
      (homog (A := K) (midConv R n A)) := by
  have hF : evalP (midF3 (B / A)) =
      fun f ↦ ∑ j, ![1, B / A] j * selT (![{2, 6}, {4, 7}] j) f := by
    funext f
    simp [evalP, midF3, selT, Fin.sum_univ_two]
    ring
  have hQ : midConv R n A = fun f ↦ ∑ j, ![1, B / A] j *
      selL (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (![{2, 6}, {4, 7}] j) f := by
    funext f
    simp [midConv, midConvFactor, evalP_eq_midQ hv, h, selL, Fin.prod_univ_eight,
      Fin.sum_univ_two, Finset.prod_insert, vEv]
    field_simp
    ring
  rw [hF, hQ]
  exact gaugeRelG_selSum _ _ _ _ _ _

/-- **Gauge identity, NF4**: `midQ R = A n̂n̂n̂n̂ + B ℓ̂ℓ̂ℓ̂ℓ̂` and the seed `midF4 (B / A)`.
Project-local. -/
theorem gaugeRelG_midNF4 (hv : R.vars ⊆ principalSupport 2) {ℓ n : Fin 2 → K} {A B : K}
    (hA : A ≠ 0) (h : ∀ a b c d, midQ R a b c d =
      A * (vEv n a * vEv n b * vEv n c * vEv n d) + B * (vEv ℓ a * vEv ℓ b * vEv ℓ c * vEv ℓ d)) :
    GaugeRelG (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (homog (A := K) (evalP (midF4 (B / A))))
      (homog (A := K) (midConv R n A)) := by
  have hF : evalP (midF4 (B / A)) =
      fun f ↦ ∑ j, ![1, B / A] j * selT (![∅, {2, 4, 6, 7}] j) f := by
    funext f
    simp [evalP, midF4, selT, Fin.sum_univ_two]
    ring
  have hQ : midConv R n A = fun f ↦ ∑ j, ![1, B / A] j *
      selL (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (![∅, {2, 4, 6, 7}] j) f := by
    funext f
    simp [midConv, midConvFactor, evalP_eq_midQ hv, h, selL, Fin.prod_univ_eight,
      Fin.sum_univ_two, Finset.prod_insert, vEv]
    field_simp
    ring
  rw [hF, hQ]
  exact gaugeRelG_selSum _ _ _ _ _ _

private theorem selL_vEv (ℓ n : Fin 2 → K) (S : Finset (Fin 8)) (f : Fin 8 → K) :
    selL (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) S f =
      ∏ i, if i ∈ S then vEv ℓ (f i) else vEv n (f i) :=
  Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp only [vEv] <;> ring

private theorem midF5_eq_selSum {γ lb lc ld : K} (hd : ld ≠ 0) :
    evalP (midF5 (-lb / ld) (-lc / ld) (-γ / ld)) =
      fun f ↦ ∑ j, ![1, lb / ld, lc / ld, lb * lc / (ld * ld), γ / ld] j *
        selT (![{7}, {4}, {6}, {2}, ∅] j) f := by
  funext f
  simp [evalP, midF5, selT, Fin.sum_univ_five]
  field_simp
  ring

private theorem midConv_nf5_eq_selSum (hv : R.vars ⊆ principalSupport 2) {ℓ n : Fin 2 → K}
    {γ la lb lc ld : K} (hd : ld ≠ 0) (hla : la = lb * lc / ld) (h : ∀ a b c d, midQ R a b c d =
      γ * (vEv n a * vEv n b * vEv n c * vEv n d) +
        la * (vEv ℓ a * vEv n b * vEv n c * vEv n d) +
        lb * (vEv n a * vEv ℓ b * vEv n c * vEv n d) +
        lc * (vEv n a * vEv n b * vEv ℓ c * vEv n d) +
        ld * (vEv n a * vEv n b * vEv n c * vEv ℓ d)) :
    midConv R n ld = fun f ↦ ∑ j, ![1, lb / ld, lc / ld, lb * lc / (ld * ld), γ / ld] j *
      selL (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (![{7}, {4}, {6}, {2}, ∅] j) f := by
  funext f
  simp only [selL_vEv]
  simp [midConv, midConvFactor, evalP_eq_midQ hv, h, hla, Fin.prod_univ_eight,
    Fin.sum_univ_five, Finset.prod_insert]
  field_simp
  ring

/-- **Gauge identity, NF5**:`midQ R = γ n̂n̂n̂n̂ + l_a ℓ̂n̂n̂n̂ + l_b n̂ℓ̂n̂n̂ + l_c n̂n̂ℓ̂n̂ + l_d n̂n̂n̂ℓ̂`
with `l_d ≠ 0` and `l_a l_d = l_b l_c`, and the seed `midF5 (-l_b/l_d) (-l_c/l_d) (-γ/l_d)`.
Project-local. -/
theorem gaugeRelG_midNF5 (hv : R.vars ⊆ principalSupport 2) {ℓ n : Fin 2 → K}
    {γ la lb lc ld : K} (hd : ld ≠ 0) (hl : la * ld = lb * lc) (h : ∀ a b c d, midQ R a b c d =
      γ * (vEv n a * vEv n b * vEv n c * vEv n d) +
        la * (vEv ℓ a * vEv n b * vEv n c * vEv n d) +
        lb * (vEv n a * vEv ℓ b * vEv n c * vEv n d) +
        lc * (vEv n a * vEv n b * vEv ℓ c * vEv n d) +
        ld * (vEv n a * vEv n b * vEv n c * vEv ℓ d)) :
    GaugeRelG (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0)
      (homog (A := K) (evalP (midF5 (-lb / ld) (-lc / ld) (-γ / ld))))
      (homog (A := K) (midConv R n ld)) := by
  have hla : la = lb * lc / ld := by rw [eq_div_iff hd, hl]
  rw [midF5_eq_selSum hd, midConv_nf5_eq_selSum hv hd hla h]
  exact gaugeRelG_selSum _ _ _ _ _ _

end Gauge

/-! ## Project-local Mathlib supplement — pole-avoiding witnesses for the seeds -/

section Witness

/-- Over an infinite field, finitely many nonzero polynomials have a common non-root. -/
private theorem exists_forall_eval_ne_zero [Infinite K] (L : List (Polynomial K))
    (hL : ∀ p ∈ L, p ≠ 0) : ∃ t, ∀ p ∈ L, p.eval t ≠ 0 := by
  have hW : L.prod ≠ 0 := List.prod_ne_zero fun h ↦ hL 0 h rfl
  by_contra hne
  push Not at hne
  refine hW (Polynomial.funext fun t ↦ ?_)
  obtain ⟨p, hp, hpt⟩ := hne t
  rw [Polynomial.eval_zero, Polynomial.eval_list_prod]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, hpt⟩)

private theorem lin_ne_zero (a : K) {k : K} (hk : k ≠ 0) :
    Polynomial.C a - Polynomial.C k * Polynomial.X ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial K ↦ p.coeff 1) h
  simp at this
  exact hk this

/-- **Pole-avoiding witness for `midF1`**: over an infinite field, for `κ ≠ 0` and `c ≠ 0`,
some datum (all eleven values equal to one `t`) is a `MobiusPoleWitness` of `midF1 κ`.
Project-local. -/
theorem exists_midF1_poleWitness [Infinite K] {κ a c : K} (hκ : κ ≠ 0) (hc : c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (midF1 κ)) a c v := by
  have hμ : -κ ≠ 0 := neg_ne_zero.mpr hκ
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero [Polynomial.X,
      Polynomial.C a - Polynomial.C c * Polynomial.X,
      Polynomial.C a - Polynomial.C (c * -κ) * Polynomial.X,
      Polynomial.C a - Polynomial.C (c * (-κ) ^ 3) * Polynomial.X] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl)
    · exact Polynomial.X_ne_zero
    · exact lin_ne_zero a hc
    · exact lin_ne_zero a (mul_ne_zero hc hμ)
    · exact lin_ne_zero a (mul_ne_zero hc (pow_ne_zero _ hμ)))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at ht
  obtain ⟨h0, h1, h2, h3⟩ := ht
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF1 κ)) F = F 2 := fun F ↦ by
    simp [slope, evalP, midF1, update]
  have hsol : ∀ F : Fin 8 → K, solve (evalP (midF1 κ)) F = -(κ * F 4 * F 6) / F 2 :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF1, update]
  set Q := evalP (midF1 κ)
  let v : Initial K := ⟨t, t, t, t, t, t, t, t, t, t, t⟩
  have e1 : v.x₁₂₃ Q = -κ * t := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hsol, face, v, Matrix.cons_val]
    field_simp
  have e2 : v.x₁₂₄ Q = -κ * t := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have e3 : v.x₁₃₄ Q = -κ * t := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have e4 : v.x₂₃₄ Q = -κ * t := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have t1 : v.top₁ Q = (-κ) ^ 3 * t := by
    simp only [Initial.top₁, Initial.faceUpper₁, e1, e2, e3, hsol, face, v, Matrix.cons_val]
    field_simp
  have t2 : v.top₂ Q = (-κ) ^ 3 * t := by
    simp only [Initial.top₂, Initial.faceUpper₂, e1, e2, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have t3 : v.top₃ Q = (-κ) ^ 3 * t := by
    simp only [Initial.top₃, Initial.faceUpper₃, e1, e3, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have t4 : v.top₄ Q = (-κ) ^ 3 * t := by
    simp only [Initial.top₄, Initial.faceUpper₄, e2, e3, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have h2' : a - c * (-κ * t) ≠ 0 := by rwa [← mul_assoc]
  have h3' : a - c * ((-κ) ^ 3 * t) ≠ 0 := by rwa [← mul_assoc]
  refine ⟨v, ?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, v, Matrix.cons_val]
    exact ⟨h0, h0, h0, h0, h0, h0, h0, h0⟩
  · simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, e1, e2, e3, e4, t1, t2, t3, t4, v]
    exact ⟨h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h2', h2', h2', h2', h3', h3', h3', h3'⟩

/-- **Pole-avoiding witness for `midF2`** (`κ ≠ 0`, `c ≠ 0`, infinite field; constant datum).
Project-local. -/
theorem exists_midF2_poleWitness [Infinite K] {κ a c : K} (hκ : κ ≠ 0) (hc : c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (midF2 κ)) a c v := by
  have hμ : -κ⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hκ)
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero [Polynomial.X,
      Polynomial.C a - Polynomial.C c * Polynomial.X,
      Polynomial.C a - Polynomial.C (c * -κ⁻¹) * Polynomial.X] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact Polynomial.X_ne_zero
    · exact lin_ne_zero a hc
    · exact lin_ne_zero a (mul_ne_zero hc hμ))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at ht
  obtain ⟨h0, h1, h2⟩ := ht
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF2 κ)) F = κ * F 6 := fun F ↦ by
    simp [slope, evalP, midF2, update]
  have hsol : ∀ F : Fin 8 → K, solve (evalP (midF2 κ)) F = -(F 2 * F 4) / (κ * F 6) :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF2, update]
  set Q := evalP (midF2 κ)
  let v : Initial K := ⟨t, t, t, t, t, t, t, t, t, t, t⟩
  have e1 : v.x₁₂₃ Q = -κ⁻¹ * t := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hsol, face, v, Matrix.cons_val]
    field_simp
  have e2 : v.x₁₂₄ Q = -κ⁻¹ * t := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have e3 : v.x₁₃₄ Q = -κ⁻¹ * t := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have e4 : v.x₂₃₄ Q = -κ⁻¹ * t := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have t1 : v.top₁ Q = -κ⁻¹ * t := by
    simp only [Initial.top₁, Initial.faceUpper₁, e1, e2, e3, hsol, face, v, Matrix.cons_val]
    field_simp
  have t2 : v.top₂ Q = -κ⁻¹ * t := by
    simp only [Initial.top₂, Initial.faceUpper₂, e1, e2, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have t3 : v.top₃ Q = -κ⁻¹ * t := by
    simp only [Initial.top₃, Initial.faceUpper₃, e1, e3, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have t4 : v.top₄ Q = -κ⁻¹ * t := by
    simp only [Initial.top₄, Initial.faceUpper₄, e2, e3, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have h2' : a - c * (-κ⁻¹ * t) ≠ 0 := by rwa [← mul_assoc]
  have hl : κ * t ≠ 0 := mul_ne_zero hκ h0
  have hu : κ * (-κ⁻¹ * t) ≠ 0 := mul_ne_zero hκ (mul_ne_zero hμ h0)
  refine ⟨v, ?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, v, Matrix.cons_val,
      e1, e2, e3, e4]
    exact ⟨hl, hl, hl, hl, hu, hu, hu, hu⟩
  · simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, e1, e2, e3, e4, t1, t2, t3, t4, v]
    exact ⟨h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h2', h2', h2', h2', h2', h2', h2', h2'⟩

/-- **Pole-avoiding witness for `midF3`** (`κ ≠ 0`, `c ≠ 0`, infinite field; constant datum).
Project-local. -/
theorem exists_midF3_poleWitness [Infinite K] {κ a c : K} (hκ : κ ≠ 0) (hc : c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (midF3 κ)) a c v := by
  have hμ : -κ⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hκ)
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero [Polynomial.X,
      Polynomial.C a - Polynomial.C c * Polynomial.X,
      Polynomial.C a - Polynomial.C (c * -κ⁻¹) * Polynomial.X] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact Polynomial.X_ne_zero
    · exact lin_ne_zero a hc
    · exact lin_ne_zero a (mul_ne_zero hc hμ))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at ht
  obtain ⟨h0, h1, h2⟩ := ht
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF3 κ)) F = κ * F 4 := fun F ↦ by
    simp [slope, evalP, midF3, update]
  have hsol : ∀ F : Fin 8 → K, solve (evalP (midF3 κ)) F = -(F 2 * F 6) / (κ * F 4) :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF3, update]
  set Q := evalP (midF3 κ)
  let v : Initial K := ⟨t, t, t, t, t, t, t, t, t, t, t⟩
  have e1 : v.x₁₂₃ Q = -κ⁻¹ * t := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hsol, face, v, Matrix.cons_val]
    field_simp
  have e2 : v.x₁₂₄ Q = -κ⁻¹ * t := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have e3 : v.x₁₃₄ Q = -κ⁻¹ * t := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have e4 : v.x₂₃₄ Q = -κ⁻¹ * t := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hsol, face, v, Matrix.cons_val]
    field_simp
  have t1 : v.top₁ Q = -κ⁻¹ * t := by
    simp only [Initial.top₁, Initial.faceUpper₁, e1, e2, e3, hsol, face, v, Matrix.cons_val]
    field_simp
  have t2 : v.top₂ Q = -κ⁻¹ * t := by
    simp only [Initial.top₂, Initial.faceUpper₂, e1, e2, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have t3 : v.top₃ Q = -κ⁻¹ * t := by
    simp only [Initial.top₃, Initial.faceUpper₃, e1, e3, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have t4 : v.top₄ Q = -κ⁻¹ * t := by
    simp only [Initial.top₄, Initial.faceUpper₄, e2, e3, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have h2' : a - c * (-κ⁻¹ * t) ≠ 0 := by rwa [← mul_assoc]
  have hl : κ * t ≠ 0 := mul_ne_zero hκ h0
  have hu : κ * (-κ⁻¹ * t) ≠ 0 := mul_ne_zero hκ (mul_ne_zero hμ h0)
  refine ⟨v, ?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, v, Matrix.cons_val,
      e1, e2, e3, e4]
    exact ⟨hl, hl, hl, hl, hu, hu, hu, hu⟩
  · simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, e1, e2, e3, e4, t1, t2, t3, t4, v]
    exact ⟨h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h2', h2', h2', h2', h2', h2', h2', h2'⟩

/-- **Pole-avoiding witness for `midF4`** (`κ ≠ 0`, `c ≠ 0`, infinite field; constant datum:
lower solves `-1/(κ t³)`, tops `-κ t⁵`). Project-local. -/
theorem exists_midF4_poleWitness [Infinite K] {κ a c : K} (hκ : κ ≠ 0) (hc : c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (midF4 κ)) a c v := by
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero [Polynomial.X,
      Polynomial.C a - Polynomial.C c * Polynomial.X,
      Polynomial.C (a * κ) * Polynomial.X ^ 3 + Polynomial.C c,
      Polynomial.C a + Polynomial.C (c * κ) * Polynomial.X ^ 5] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl)
    · exact Polynomial.X_ne_zero
    · exact lin_ne_zero a hc
    · intro h
      have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h
      simp at this
      exact hc this
    · intro h
      have := congrArg (fun p : Polynomial K ↦ p.coeff 5) h
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
        Polynomial.coeff_zero] at this
      simp at this
      exact this.elim hc hκ)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow] at ht
  obtain ⟨h0, h1, h2, h3⟩ := ht
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF4 κ)) F = κ * F 2 * F 4 * F 6 := fun F ↦ by
    simp [slope, evalP, midF4, update]
  have hsol : ∀ F : Fin 8 → K, solve (evalP (midF4 κ)) F = -1 / (κ * F 2 * F 4 * F 6) :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF4, update]
  set Q := evalP (midF4 κ)
  let v : Initial K := ⟨t, t, t, t, t, t, t, t, t, t, t⟩
  have e1 : v.x₁₂₃ Q = -1 / (κ * t ^ 3) := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hsol, face, v, Matrix.cons_val]
    ring
  have e2 : v.x₁₂₄ Q = -1 / (κ * t ^ 3) := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hsol, face, v, Matrix.cons_val]
    ring
  have e3 : v.x₁₃₄ Q = -1 / (κ * t ^ 3) := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hsol, face, v, Matrix.cons_val]
    ring
  have e4 : v.x₂₃₄ Q = -1 / (κ * t ^ 3) := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hsol, face, v, Matrix.cons_val]
    ring
  have t1 : v.top₁ Q = -κ * t ^ 5 := by
    simp only [Initial.top₁, Initial.faceUpper₁, e1, e2, e3, hsol, face, v, Matrix.cons_val]
    field_simp
  have t2 : v.top₂ Q = -κ * t ^ 5 := by
    simp only [Initial.top₂, Initial.faceUpper₂, e1, e2, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have t3 : v.top₃ Q = -κ * t ^ 5 := by
    simp only [Initial.top₃, Initial.faceUpper₃, e1, e3, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have t4 : v.top₄ Q = -κ * t ^ 5 := by
    simp only [Initial.top₄, Initial.faceUpper₄, e2, e3, e4, hsol, face, v, Matrix.cons_val]
    field_simp
  have hl : κ * t * t * t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hκ h0) h0) h0
  have hm : -1 / (κ * t ^ 3) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hκ (pow_ne_zero _ h0))
  have hu : κ * t * (-1 / (κ * t ^ 3)) * (-1 / (κ * t ^ 3)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hκ h0) hm) hm
  have h2' : a - c * (-1 / (κ * t ^ 3)) ≠ 0 := by
    rw [show a - c * (-1 / (κ * t ^ 3)) = (a * κ * t ^ 3 + c) / (κ * t ^ 3) by
      field_simp; ring]
    exact div_ne_zero h2 (mul_ne_zero hκ (pow_ne_zero _ h0))
  have h3' : a - c * (-κ * t ^ 5) ≠ 0 := by
    intro h; apply h3; linear_combination h
  refine ⟨v, ?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, v, Matrix.cons_val,
      e1, e2, e3, e4]
    exact ⟨hl, hl, hl, hl, hu, hu, hu, hu⟩
  · simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, e1, e2, e3, e4, t1, t2, t3, t4, v]
    exact ⟨h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h1, h2', h2', h2', h2', h3', h3', h3', h3'⟩

private theorem quad_ne_zero (a b : K) {k : K} (hk : k ≠ 0) :
    Polynomial.C a - Polynomial.C b * Polynomial.X - Polynomial.C k * Polynomial.X ^ 2 ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial K ↦ p.coeff 2) h
  simp at this
  exact hk this

/-- **Pole-avoiding witness for `midF5`** (`β ≠ 0`, `c ≠ 0`, infinite field): the datum with
`x₂₃ = x₂₄ = t`, `x₃₄ = t²` and the other eight values `a / c + 1`. Project-local. -/
theorem exists_midF5_poleWitness [Infinite K] {α β γ a c : K} (hβ : β ≠ 0) (hc : c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (midF5 α β γ)) a c v := by
  set q := a / c + 1 with hqdef
  set k := α * q - α * β * q + γ with hk
  set k' := γ - α * β * q with hk'
  set T := α * k + β * k' + γ with hT
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero [
      Polynomial.C a - Polynomial.C c * Polynomial.X,
      Polynomial.C a - Polynomial.C 0 * Polynomial.X - Polynomial.C c * Polynomial.X ^ 2,
      Polynomial.C (a - c * k) - Polynomial.C (c * β) * Polynomial.X,
      Polynomial.C (a - c * k) - Polynomial.C 0 * Polynomial.X -
        Polynomial.C (c * β) * Polynomial.X ^ 2,
      Polynomial.C (a - c * k') - Polynomial.C (c * α) * Polynomial.X -
        Polynomial.C (c * β) * Polynomial.X ^ 2,
      Polynomial.C (a - c * T) - Polynomial.C (c * (α * β)) * Polynomial.X -
        Polynomial.C (c * β ^ 2) * Polynomial.X ^ 2] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact lin_ne_zero a hc
    · exact quad_ne_zero a 0 hc
    · exact lin_ne_zero _ (mul_ne_zero hc hβ)
    · exact quad_ne_zero _ 0 (mul_ne_zero hc hβ)
    · exact quad_ne_zero _ _ (mul_ne_zero hc hβ)
    · exact quad_ne_zero _ _ (mul_ne_zero hc (pow_ne_zero _ hβ)))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow] at ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
  have hs : ∀ F : Fin 8 → K, slope (evalP (midF5 α β γ)) F = 1 := fun F ↦ by
    simp [slope, evalP, midF5, update]
  have hsol : ∀ F : Fin 8 → K,
      solve (evalP (midF5 α β γ)) F = α * F 4 + β * F 6 - α * β * F 2 + γ :=
    fun F ↦ by rw [solve, hs]; simp [evalP, midF5, update]; ring
  set Q := evalP (midF5 α β γ)
  let v : Initial K := ⟨q, q, q, q, q, q, q, q, t, t, t ^ 2⟩
  have e1 : v.x₁₂₃ Q = β * t + k := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hsol, face, v, Matrix.cons_val]
    ring
  have e2 : v.x₁₂₄ Q = β * t + k := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hsol, face, v, Matrix.cons_val]
    ring
  have e3 : v.x₁₃₄ Q = β * t ^ 2 + k := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hsol, face, v, Matrix.cons_val]
    ring
  have e4 : v.x₂₃₄ Q = β * t ^ 2 + α * t + k' := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hsol, face, v, Matrix.cons_val]
    ring
  have t1 : v.top₁ Q = β ^ 2 * t ^ 2 + α * β * t + T := by
    simp only [Initial.top₁, Initial.faceUpper₁, e1, e2, e3, hsol, face, v, Matrix.cons_val]
    ring
  have t2 : v.top₂ Q = β ^ 2 * t ^ 2 + α * β * t + T := by
    simp only [Initial.top₂, Initial.faceUpper₂, e1, e2, e4, hsol, face, v, Matrix.cons_val]
    ring
  have t3 : v.top₃ Q = β ^ 2 * t ^ 2 + α * β * t + T := by
    simp only [Initial.top₃, Initial.faceUpper₃, e1, e3, e4, hsol, face, v, Matrix.cons_val]
    ring
  have t4 : v.top₄ Q = β ^ 2 * t ^ 2 + α * β * t + T := by
    simp only [Initial.top₄, Initial.faceUpper₄, e2, e3, e4, hsol, face, v, Matrix.cons_val]
    ring
  have hq : a - c * q ≠ 0 := by
    rw [show a - c * q = -c by rw [hqdef]; field_simp; ring]
    exact neg_ne_zero.mpr hc
  have p2 : a - c * t ^ 2 ≠ 0 := by intro h; apply h2; linear_combination h
  have p3 : a - c * (β * t + k) ≠ 0 := by intro h; apply h3; linear_combination h
  have p4 : a - c * (β * t ^ 2 + k) ≠ 0 := by intro h; apply h4; linear_combination h
  have p5 : a - c * (β * t ^ 2 + α * t + k') ≠ 0 := by intro h; apply h5; linear_combination h
  have p6 : a - c * (β ^ 2 * t ^ 2 + α * β * t + T) ≠ 0 := by
    intro h; apply h6; linear_combination h
  refine ⟨v, ?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hs]
    exact ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero,
      one_ne_zero, one_ne_zero⟩
  · simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, e1, e2, e3, e4, t1, t2, t3, t4, v]
    exact ⟨hq, hq, hq, hq, hq, hq, hq, hq, h1, h1, p2, p3, p3, p4, p5, p6, p6, p6, p6⟩

end Witness

/-! ## The converse and the middle iff -/

section Converse

variable {R : MvPolynomial (Fin 8) K}

private theorem multiAffine_midF1 (κ : K) : MultiAffine (evalP (midF1 κ)) := by
  intro f i y
  fin_cases i <;> simp [evalP, midF1, update] <;> ring

private theorem multiAffine_midF2 (κ : K) : MultiAffine (evalP (midF2 κ)) := by
  intro f i y
  fin_cases i <;> simp [evalP, midF2, update] <;> ring

private theorem multiAffine_midF3 (κ : K) : MultiAffine (evalP (midF3 κ)) := by
  intro f i y
  fin_cases i <;> simp [evalP, midF3, update] <;> ring

private theorem multiAffine_midF4 (κ : K) : MultiAffine (evalP (midF4 κ)) := by
  intro f i y
  fin_cases i <;> simp [evalP, midF4, update] <;> ring

private theorem multiAffine_midF5 (α β γ : K) : MultiAffine (evalP (midF5 α β γ)) := by
  intro f i y
  fin_cases i <;> simp [evalP, midF5, update] <;> ring

/-- From a seed with generic agreement, its gauge relation to `midConv R n s` and a witness
(when `n₁ - n₀ ≠ 0`), generic agreement of `evalP R`. -/
private theorem genericAgree_of_seed [Infinite K] (hR : PolyMA R)
    (hv : R.vars ⊆ principalSupport 2) {ℓ n : Fin 2 → K} (hbr : vBr ℓ n ≠ 0)
    {F : MvPolynomial (Fin 8) K} {s : K} (hFma : MultiAffine (evalP F))
    (hF : GenericAgree (evalP F))
    (hg : GaugeRelG (ℓ 1 - ℓ 0) (ℓ 0) (n 1 - n 0) (n 0) (homog (A := K) (evalP F))
      (homog (A := K) (midConv R n s)))
    (hw : n 1 - n 0 ≠ 0 → ∃ v, MobiusPoleWitness (evalP F) (ℓ 1 - ℓ 0) (n 1 - n 0) v) :
    GenericAgree (evalP R) := by
  have hΔ : (ℓ 1 - ℓ 0) * n 0 - ℓ 0 * (n 1 - n 0) ≠ 0 := by
    rw [show (ℓ 1 - ℓ 0) * n 0 - ℓ 0 * (n 1 - n 0) = -vBr ℓ n by simp only [vBr]; ring]
    exact neg_ne_zero.mpr hbr
  have hQ' := multiAffine_midConv hR hv n s
  have hGA : GenericAgree (midConv R n s) := by
    by_cases hc : n 1 - n 0 = 0
    · rw [hc] at hg hΔ
      rw [mul_zero, sub_zero] at hΔ
      exact genericAgree_gauge_affine hFma hQ' (left_ne_zero_of_mul hΔ)
        (right_ne_zero_of_mul hΔ) hg hF
    · exact genericAgree_gauge hFma hQ' hΔ hg hF (hw hc)
  exact ((genericAgree_mul_iff (A := midConvFactor n s) (R := evalP R)
    (midConvFactor_update_seven n s) (multiAffine_evalP hR) hQ').mp hGA).1

/-- **MidNF ⇒ generic agreement**: over an infinite field, a multi-affine `R` with
`vars R ⊆ {2, 4, 6, 7}` and one of the five middle normal forms has generic agreement. No
irreducibility, characteristic or algebraic-closure hypothesis. Scope: the middle stratum
only; no separation of the normal forms; N2, O2 and BHCC stay open. -/
theorem genericAgree_of_midNF [Infinite K] (hR : PolyMA R) (hv : R.vars ⊆ principalSupport 2)
    (hnf : MidNF R) : GenericAgree (evalP R) := by
  obtain ⟨ℓ, n, hbr, h1 | h2 | h3 | h4 | h5⟩ := hnf
  · obtain ⟨A, B, hA, hB, h⟩ := h1
    have hκ := div_ne_zero hB hA
    exact genericAgree_of_seed hR hv hbr (multiAffine_midF1 _) (genericAgree_midF1 hκ)
      (gaugeRelG_midNF1 hv hA h) fun hc ↦ exists_midF1_poleWitness hκ hc
  · obtain ⟨A, B, hA, hB, h⟩ := h2
    have hκ := div_ne_zero hB hA
    exact genericAgree_of_seed hR hv hbr (multiAffine_midF2 _) (genericAgree_midF2 hκ)
      (gaugeRelG_midNF2 hv hA h) fun hc ↦ exists_midF2_poleWitness hκ hc
  · obtain ⟨A, B, hA, hB, h⟩ := h3
    have hκ := div_ne_zero hB hA
    exact genericAgree_of_seed hR hv hbr (multiAffine_midF3 _) (genericAgree_midF3 hκ)
      (gaugeRelG_midNF3 hv hA h) fun hc ↦ exists_midF3_poleWitness hκ hc
  · obtain ⟨A, B, hA, hB, h⟩ := h4
    have hκ := div_ne_zero hB hA
    exact genericAgree_of_seed hR hv hbr (multiAffine_midF4 _) (genericAgree_midF4 hκ)
      (gaugeRelG_midNF4 hv hA h) fun hc ↦ exists_midF4_poleWitness hκ hc
  · obtain ⟨γ, la, lb, lc, ld, -, -, hc, hd, hl, h⟩ := h5
    have hβ : -lc / ld ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hd
    exact genericAgree_of_seed hR hv hbr (multiAffine_midF5 _ _ _) (genericAgree_midF5 _ _ _)
      (gaugeRelG_midNF5 hv hd hl h) fun hc' ↦ exists_midF5_poleWitness hβ hc'

/-- **The middle-stratum iff**: over an algebraically closed field, an irreducible multi-affine
`R` with `vars R = {2, 4, 6, 7}` has generic agreement iff it has one of the five middle normal
forms. Scope: the middle stratum only; no separation of the five families (moduli); N2, O2 and
BHCC stay open. -/
theorem genericAgree_iff_midNF [IsAlgClosed K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = principalSupport 2) : GenericAgree (evalP R) ↔ MidNF R := by
  have : Infinite K := IsAlgClosed.instInfinite
  exact ⟨midNF_of_genericAgree hirr hR hv, genericAgree_of_midNF hR hv.subset⟩

end Converse

end IntegrableSystems.CubeType
