module

public import IntegrableSystems.Classification.CubeTypeU0SeparateMain
public import IntegrableSystems.Classification.CubeTypeU0Top

/-!
# Parameters of the `U₀` families modulo the declared relation: the converse steps

Blueprint chapter `Classification_CubeTypeU0DeclConverse`.

* `gaugeRelG_cubePull_const`, `u0DeclStep_cubePull_const`: a constant cube pullback is a gauge
  relation, and a declared step when a pole-avoiding witness exists.
* `exists_poleWitness_u0EdgeQuad`, `exists_poleWitness_u0Transl_u0MiwaPoly`: witnesses for affine
  Möbius maps; `u0DeclEquiv_miwa_of_ratio_transl`: equal Miwa ratios are declared-equivalent at
  any translations.
* `u0Transl_u0EdgeQuad`, `cubePull_scale_u0EdgeQuad`, `u0EdgeQuad_smul`; the edge steps
  `u0DeclEquiv_u0EdgeQuad_smul`, `_transl`, `_twist`, `_unit`; and
  `u0DeclEquiv_u0EdgeQuad_of_params`: sufficiency of the expected edge invariants.

No statement here needs `[Infinite K]`.

Scope: sufficiency steps inside the Miwa and edge families only. Nothing here is an invariant, a
statement about the affine family, a classification of the (1a) strata modulo `G`, a statement
in total degree `≥ 3`, N2/O2-complete, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — constant pullbacks are declared steps -/

section ConstPull

/-- Expansion of a coefficient form at gauge-transformed pairs. -/
private theorem udc_homogC_gauge (c : Finset (Fin 8) → K) (a b γ d : K) (n e : Fin 8 → K) :
    homogC c (fun i ↦ a * n i + b * e i) (fun i ↦ γ * n i + d * e i) =
      homogC (fun T ↦ ∑ S : Finset (Fin 8), c S *
        ((∏ k ∈ T, if k ∈ S then a else γ) * ∏ k ∈ Tᶜ, if k ∈ S then b else d)) n e := by
  simp only [homogC, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  have h1 : (∏ i ∈ S, (a * n i + b * e i)) * ∏ i ∈ Sᶜ, (γ * n i + d * e i) =
      ∏ i, (n i * (if i ∈ S then a else γ) + e i * (if i ∈ S then b else d)) := by
    rw [← prod_mul_prod_compl S]
    congr 1
    · exact prod_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]; ring
    · exact prod_congr rfl fun i hi ↦ by simp only [mem_compl.mp hi, ↓reduceIte]; ring
  rw [h1, prod_add, mul_sum, powerset_univ]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← compl_eq_univ_sdiff, prod_mul_distrib, prod_mul_distrib]
  ring

/-- The evaluation of a multi-affine polynomial is the residual of its recovered coefficients. -/
private theorem udc_evalP_eq_residual {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    evalP P = Multiaffine.residual (Multiaffine.recover P) := by
  funext f
  rw [evalP, ← Multiaffine.eval_polynomial, Multiaffine.polynomial_recover P hP]

/-- A coefficient form at `e = 1` is the residual. -/
private theorem udc_homogC_one (c : Finset (Fin 8) → K) (f : Fin 8 → K) :
    homogC c f 1 = Multiaffine.residual c f := by
  simp [homogC, Multiaffine.residual, Multiaffine.monomial]

/-- **A constant cube pullback is a gauge relation** of the homogenizations, over any field.
Project-local (the converse of `eq_cubePull_of_gaugeRelG`). -/
theorem gaugeRelG_cubePull_const {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (g : K × K × K × K) :
    GaugeRelG g.1 g.2.1 g.2.2.1 g.2.2.2 (homog (A := K) (evalP P))
      (homog (A := K) (evalP (cubePull P (fun _ ↦ g)))) := by
  obtain ⟨a, b, γ, d⟩ := g
  set c : Finset (Fin 8) → K := fun S ↦ P.coeff (Multiaffine.squarefreeExponent S) with hc
  set c' : Finset (Fin 8) → K := fun T ↦ ∑ S : Finset (Fin 8), c S *
    ((∏ k ∈ T, if k ∈ S then a else γ) * ∏ k ∈ Tᶜ, if k ∈ S then b else d) with hc'
  have hQ : evalP P = Multiaffine.residual c := udc_evalP_eq_residual hP
  have hQ' : evalP (cubePull P (fun _ ↦ (a, b, γ, d))) = Multiaffine.residual c' := by
    funext f
    rw [evalP, eval_cubePull, ← udc_homogC_one, hc', ← udc_homogC_gauge]
    simp [hc]
  intro n e
  rw [hQ, hQ', homog_residual, homog_residual]
  exact (udc_homogC_gauge c a b γ d n e).symm

/-- **A constant cube pullback with nonzero determinant and a pole-avoiding witness is a declared
step**. Project-local. -/
theorem u0DeclStep_cubePull_const {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hv : ∃ v, MobiusPoleWitness (evalP P) g.1 g.2.2.1 v) :
    U0DeclStep (evalP P) (evalP (cubePull P (fun _ ↦ g))) :=
  ⟨multiAffine_evalP hP, multiAffine_evalP (polyMA_cubePull P _),
    Or.inr (Or.inl ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, hg, gaugeRelG_cubePull_const hP g, hv⟩)⟩

end ConstPull

/-! ## Project-local Mathlib supplement — witnesses and Miwa across translations -/

section Witness

/-- **Pole-avoiding witness for the edge family** and an affine Möbius map (`c = 0`, `p ≠ 0`).
Project-local (from the explicit packet `u0EdgeTopPacket`). -/
theorem exists_poleWitness_u0EdgeQuad {a b p : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K)
    (hp : p ≠ 0) : ∃ v, MobiusPoleWitness (evalP (u0EdgeQuad a b c)) p 0 v := by
  refine ⟨u0EdgeTopPacket (b / a) (c / a) 1 1, ?_, fun x _ ↦ by simpa using hp⟩
  have e : evalP (u0EdgeQuad a b c) =
      fun f ↦ a ^ 2 * evalP (u0EdgeQuad 1 (b / a) (c / a)) f := by
    funext f
    rw [u0EdgeQuad_scale b c ha]
    simp [evalP]
  rw [e, Initial.eightSlopeRegular_const_mul_iff (pow_ne_zero 2 ha)]
  exact (u0EdgeTopPacket_spec (c / a) (div_ne_zero hb ha) one_ne_zero one_ne_zero).1

/-- **Pole-avoiding witness for translated Miwa** and an affine Möbius map (`c = 0`, `p ≠ 0`).
Project-local (from the explicit packet `miwaTopPacket`). -/
theorem exists_poleWitness_u0Transl_u0MiwaPoly {a p : K} (ha : a ≠ 0) (b t : K) (hp : p ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (u0Transl t (u0MiwaPoly a b))) p 0 v := by
  refine ⟨miwaTopPacket t 1, ?_, fun x _ ↦ by simpa using hp⟩
  rw [evalP_u0Transl_u0MiwaPoly]
  exact (miwaTopPacket_spec b t ha one_ne_zero).1

/-- Degree bound for a two-variable monomial. -/
private theorem udc_degreeOf_mono2 {i j : Fin 8} (hij : i ≠ j) (a : K) (v : Fin 8) :
    (C a * X i * X j : MvPolynomial (Fin 8) K).degreeOf v ≤ 1 := by
  have h1 := degreeOf_mul_le v (C a * X i : MvPolynomial (Fin 8) K) (X j)
  have h2 := degreeOf_mul_le v (C a : MvPolynomial (Fin 8) K) (X i)
  rw [degreeOf_C] at h2
  rw [degreeOf_X] at h1 h2
  split_ifs at h1 h2 with h h'
  · exact absurd (h'.symm.trans h) hij
  all_goals omega

/-- The Miwa representative is multi-affine. -/
private theorem udc_polyMA_u0MiwaPoly (a b : K) : PolyMA (u0MiwaPoly a b) := fun v ↦ by
  unfold u0MiwaPoly
  refine (degreeOf_add_le v _ _).trans (max_le ?_ (udc_degreeOf_mono2 (by decide) b v))
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ (udc_degreeOf_mono2 (by decide) b v))
  exact (degreeOf_add_le v _ _).trans
    (max_le (udc_degreeOf_mono2 (by decide) a v) (udc_degreeOf_mono2 (by decide) b v))

/-- **Equal Miwa ratios are declared-equivalent at any translations**: one constant
translation pullback and one scalar step. Project-local; sufficiency only (no `[Infinite K]`
needed). -/
theorem u0DeclEquiv_miwa_of_ratio_transl {t t' a b a' b' : K} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : a' * b = a * b') :
    U0DeclEquiv (evalP (u0Transl t (u0MiwaPoly a b)))
      (evalP (u0Transl t' (u0MiwaPoly a' b'))) := by
  have hP := (polyMA_u0Transl_iff t _).2 (udc_polyMA_u0MiwaPoly a b)
  have h1 : U0DeclStep (evalP (u0Transl t (u0MiwaPoly a b)))
      (evalP (u0Transl t' (u0MiwaPoly a b))) := by
    have e : u0Transl t' (u0MiwaPoly a b) =
        cubePull (u0Transl t (u0MiwaPoly a b)) (fun _ ↦ ((1 : K), t' - t, (0 : K), (1 : K))) := by
      rw [← u0Transl_eq_cubePull hP, u0Transl_u0Transl, sub_add_cancel]
    rw [e]
    exact u0DeclStep_cubePull_const hP (by simp [gdet])
      (exists_poleWitness_u0Transl_u0MiwaPoly ha b t one_ne_zero)
  have h2 : U0DeclStep (evalP (u0Transl t' (u0MiwaPoly a b)))
      (evalP (u0Transl t' (u0MiwaPoly a' b'))) := by
    refine ⟨multiAffine_evalP ((polyMA_u0Transl_iff t' _).2 (udc_polyMA_u0MiwaPoly a b)),
      multiAffine_evalP ((polyMA_u0Transl_iff t' _).2 (udc_polyMA_u0MiwaPoly a' b')),
      Or.inl ⟨a' / a, div_ne_zero ha' ha, ?_⟩⟩
    have hb' : b' = a' / a * b := by
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      linear_combination -h
    funext f
    rw [evalP_u0Transl_u0MiwaPoly, evalP_u0Transl_u0MiwaPoly]
    simp only [miwa, hb']
    field_simp
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)

end Witness

/-! ## Project-local Mathlib supplement — edge normalisations -/

section Edge

/-- **Translation of the edge family** shifts the constant by `s (a + b)`. Project-local. -/
theorem u0Transl_u0EdgeQuad (s a b c : K) :
    u0Transl s (u0EdgeQuad a b c) = u0EdgeQuad a b (c + s * (a + b)) := by
  simp only [u0Transl, u0EdgeQuad, map_add, map_sub, map_mul, aeval_X, aeval_C, algebraMap_eq]
  ring

/-- A constant diagonal pullback `(μ, 0, 0, 1)` of a multi-affine polynomial is the substitution
`X_k ↦ μ X_k`. -/
private theorem udc_cubePull_scale {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (μ : K) :
    cubePull P (fun _ ↦ (μ, 0, 0, 1)) = aeval (fun i ↦ C μ * X i) P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

/-- **Scaling pullback of the edge family**: `(μ, 0, 0, 1)` in every slot gives
`u0EdgeQuad (μ a) (μ b) c`. Project-local. -/
theorem cubePull_scale_u0EdgeQuad (μ a b c : K) :
    cubePull (u0EdgeQuad a b c) (fun _ ↦ (μ, 0, 0, 1)) = u0EdgeQuad (μ * a) (μ * b) c := by
  rw [udc_cubePull_scale (polyMA_u0EdgeQuad a b c)]
  simp only [u0EdgeQuad, map_add, map_sub, map_mul, aeval_X, aeval_C, algebraMap_eq]
  ring

/-- **Homogeneity of the edge family** in its parameters: `E(λa, λb, λc) = λ² E(a, b, c)`.
Project-local. -/
theorem u0EdgeQuad_smul (l a b c : K) :
    u0EdgeQuad (l * a) (l * b) (l * c) = C (l ^ 2) * u0EdgeQuad a b c := by
  simp only [u0EdgeQuad, map_mul, map_pow]
  ring

/-- **Edge (i)**: a common nonzero rescaling of the parameters is a declared (scalar) step.
Project-local. -/
theorem u0DeclEquiv_u0EdgeQuad_smul {l : K} (hl : l ≠ 0) (a b c : K) :
    U0DeclEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad (l * a) (l * b) (l * c))) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_u0EdgeQuad a b c),
    multiAffine_evalP (polyMA_u0EdgeQuad _ _ _), Or.inl ⟨l ^ 2, pow_ne_zero 2 hl, ?_⟩⟩
  funext f
  rw [u0EdgeQuad_smul]
  simp [evalP]

/-- **Edge (ii)**: for `a, b ≠ 0` the constant can be shifted by any multiple of `a + b`
(a common translation, i.e. a constant cube pullback of determinant `1`). Project-local; no
`[Infinite K]` needed. -/
theorem u0DeclEquiv_u0EdgeQuad_transl {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c s : K) :
    U0DeclEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad a b (c + s * (a + b)))) := by
  rw [← u0Transl_u0EdgeQuad, u0Transl_eq_cubePull (polyMA_u0EdgeQuad a b c)]
  exact Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const (polyMA_u0EdgeQuad a b c)
    (by simp [gdet]) (exists_poleWitness_u0EdgeQuad ha hb c one_ne_zero))

/-- **Edge (iii)**: at `c = 0` the checkerboard twist flips the sign of `b`. Project-local. -/
theorem u0DeclEquiv_u0EdgeQuad_twist (a b : K) :
    U0DeclEquiv (evalP (u0EdgeQuad a b 0)) (evalP (u0EdgeQuad a (-b) 0)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_u0EdgeQuad a b 0),
    multiAffine_evalP (polyMA_u0EdgeQuad _ _ _), Or.inr (Or.inr (Or.inr ⟨?_, 1, one_ne_zero, ?_⟩))⟩
  · funext f
    simp [twist, checkerboard, evalP, u0EdgeQuad]
    ring
  · intro f
    simp [evalP, u0EdgeQuad]
    ring

/-- **Edge (iv)**: on the line `a + b = 0` with `a, c ≠ 0` every member is declared-equivalent to
`u0EdgeQuad 1 (-1) 1`. Project-local; no `[Infinite K]` needed. -/
theorem u0DeclEquiv_u0EdgeQuad_unit {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) :
    U0DeclEquiv (evalP (u0EdgeQuad a (-a) c)) (evalP (u0EdgeQuad 1 (-1) 1)) := by
  set r := c / a with hr
  have hr0 : r ≠ 0 := div_ne_zero hc ha
  have h1 : U0DeclEquiv (evalP (u0EdgeQuad a (-a) c)) (evalP (u0EdgeQuad 1 (-1) r)) := by
    have := u0DeclEquiv_u0EdgeQuad_smul (inv_ne_zero ha) a (-a) c
    rwa [inv_mul_cancel₀ ha, mul_neg, inv_mul_cancel₀ ha, inv_mul_eq_div] at this
  have h2 : U0DeclEquiv (evalP (u0EdgeQuad 1 (-1) r)) (evalP (u0EdgeQuad r (-r) r)) := by
    have := u0DeclStep_cubePull_const (polyMA_u0EdgeQuad 1 (-1) r) (g := (r, 0, 0, 1))
      (by simpa [gdet] using hr0) (exists_poleWitness_u0EdgeQuad one_ne_zero
        (neg_ne_zero.2 one_ne_zero) r hr0)
    rw [cubePull_scale_u0EdgeQuad, mul_one, mul_neg_one] at this
    exact Relation.EqvGen.rel _ _ this
  have h3 : U0DeclEquiv (evalP (u0EdgeQuad 1 (-1) 1)) (evalP (u0EdgeQuad r (-r) r)) := by
    have := u0DeclEquiv_u0EdgeQuad_smul hr0 1 (-1) 1
    rwa [mul_one, mul_neg_one] at this
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ h3))

/-- Off the case `a + b = 0, c ≠ 0`, an edge member is declared-equivalent to its `c = 0`
member. -/
private theorem udc_edge_to_zero {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ¬(a + b = 0 ∧ c ≠ 0)) :
    U0DeclEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad a b 0)) := by
  by_cases hab : a + b = 0
  · obtain rfl : c = 0 := by
      by_contra hc
      exact h ⟨hab, hc⟩
    exact Relation.EqvGen.refl _
  · have := u0DeclEquiv_u0EdgeQuad_transl ha hb c (-c / (a + b))
    rwa [div_mul_cancel₀ _ hab, add_neg_cancel] at this

/-- **Sufficiency of the expected edge invariants**: for `a, b, a', b' ≠ 0`, if
`a'² b² = a² b'²` and `(a + b = 0 ∧ c ≠ 0) ↔ (a' + b' = 0 ∧ c' ≠ 0)`, the two edge members are
declared-equivalent. Project-local; sufficiency only (the invariants are not proved here), no
`[Infinite K]` needed. -/
theorem u0DeclEquiv_u0EdgeQuad_of_params {a b c a' b' c' : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hr : a' ^ 2 * b ^ 2 = a ^ 2 * b' ^ 2)
    (hc : (a + b = 0 ∧ c ≠ 0) ↔ (a' + b' = 0 ∧ c' ≠ 0)) :
    U0DeclEquiv (evalP (u0EdgeQuad a b c)) (evalP (u0EdgeQuad a' b' c')) := by
  by_cases hL : a + b = 0 ∧ c ≠ 0
  · obtain ⟨hab', hc'⟩ := hc.1 hL
    obtain ⟨hab, hc0⟩ := hL
    obtain rfl : b = -a := by linear_combination hab
    obtain rfl : b' = -a' := by linear_combination hab'
    exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_u0EdgeQuad_unit ha hc0)
      (Relation.EqvGen.symm _ _ (u0DeclEquiv_u0EdgeQuad_unit ha' hc'))
  · have hR : ¬(a' + b' = 0 ∧ c' ≠ 0) := fun h ↦ hL (hc.2 h)
    refine Relation.EqvGen.trans _ _ _ (udc_edge_to_zero ha hb hL)
      (Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ (udc_edge_to_zero ha' hb' hR)))
    have hs := u0DeclEquiv_u0EdgeQuad_smul (div_ne_zero ha' ha) a b 0
    rw [div_mul_cancel₀ _ ha, mul_zero] at hs
    have hsq : (a' / a * b) ^ 2 = b' ^ 2 := by
      rw [mul_pow, div_pow, div_mul_eq_mul_div, hr]
      field_simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · rwa [h] at hs
    · rw [h] at hs
      have ht := u0DeclEquiv_u0EdgeQuad_twist a' (-b')
      rw [neg_neg] at ht
      exact Relation.EqvGen.trans _ _ _ hs ht

end Edge

end

end IntegrableSystems.CubeType
