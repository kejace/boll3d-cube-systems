module

public import IntegrableSystems.Classification.BollCornerDet
public import IntegrableSystems.Classification.BollLemma36

/-!
# S3.N2-CAC (ii), Boll Lemma 3.6 even half: transport of the reversed odd witness

Blueprint chapter `Classification_BollEvenWitness`.

* `single_quadReverse_x₂₃_revImage`, `single_quadReverse_x₁₃_revImage`,
  `single_quadReverse_x₁₂_revImage`, `single_quadReverse_topA_revImage`: for `single q`
  consistent, the reversed cube of `revImage q d` recovers the forward datum `d` (any field).
* `single_even_relation_of_reversed_odd`: under the density hypothesis, an odd relation `W` of
  `single (quadReverse q)` gives the even relation `quadReverse W` of `single q` (any field).
* `single_even_witness_of_dense`, `single_tetrahedron_of_dense` (`Infinite K`): the even witness
  and the tetrahedron property, with density, reversed consistency and the reversed
  nondegeneracy hypotheses explicit.

Scope: density-conditional. No existence of a nondegenerate consistent `q` is claimed; this is not
an N2, O2 or CAC classification result, and BHCC stays open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## The reversed cube recovers the forward datum -/

omit [Field K] in
private theorem rev_vec4 (a b c e : K) : (![e, c, b, a] : Fin 4 → K) ∘ Fin.rev = ![a, b, c, e] := by
  funext j
  fin_cases j <;> rfl

private theorem degreeOf_quadReverse_le {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (i : Fin 4) : (quadReverse q).degreeOf i ≤ 1 := by
  rw [degreeOf_quadReverse]; exact hq _

/-- A root of `q` at `(a, b, c, e)` is the last-slot solve of `quadReverse q` at `(e, c, b)`. -/
private theorem rev_root {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) {a b c e : K}
    (h : eval ![a, b, c, e] q = 0) (hs : q4Slope (quadReverse q) e c b ≠ 0) :
    q4Solve (quadReverse q) e c b = a :=
  ((eval_q4_eq_zero_iff (degreeOf_quadReverse_le hq) hs a).1
    (by rw [eval_quadReverse, rev_vec4]; exact h)).symm

/-- **Recovery of `x₁`.** The reversed system at `revImage q d` reads `x₂₃ = d 1`.
Project-local (Boll Lemma 3.6, even half). -/
theorem single_quadReverse_x₂₃_revImage {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {d : Fin 4 → K}
    (hd : (BollSystem.single q).Regular d)
    (hr : (BollSystem.single (quadReverse q)).Regular (revImage q d)) :
    (BollSystem.single (quadReverse q)).x₂₃ (revImage q d) = d 1 := by
  have _ := hc
  obtain ⟨-, -, -, -, r5, -⟩ := hd
  have zBb : eval ![d 1, (BollSystem.single q).x₁₂ d, (BollSystem.single q).x₁₃ d,
      (BollSystem.single q).topB d] q = 0 := (eval_q4_eq_zero_iff hq r5 _).2 rfl
  exact rev_root hq zBb hr.2.1

/-- **Recovery of `x₂`.** The reversed system at `revImage q d` reads `x₁₃ = d 2`.
Project-local (Boll Lemma 3.6, even half). -/
theorem single_quadReverse_x₁₃_revImage {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {d : Fin 4 → K}
    (hd : (BollSystem.single q).Regular d)
    (hr : (BollSystem.single (quadReverse q)).Regular (revImage q d)) :
    (BollSystem.single (quadReverse q)).x₁₃ (revImage q d) = d 2 := by
  have hAB := hc.2 d hd
  obtain ⟨-, -, -, -, -, r6⟩ := hd
  have zCb : eval ![d 2, (BollSystem.single q).x₁₂ d, (BollSystem.single q).x₂₃ d,
      (BollSystem.single q).topB d] q = 0 := by
    rw [hAB.2]; exact (eval_q4_eq_zero_iff hq r6 _).2 rfl
  exact rev_root hq zCb hr.2.2.1

/-- **Recovery of `x₃`.** The reversed system at `revImage q d` reads `x₁₂ = d 3`.
Project-local (Boll Lemma 3.6, even half). -/
theorem single_quadReverse_x₁₂_revImage {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {d : Fin 4 → K}
    (hd : (BollSystem.single q).Regular d)
    (hr : (BollSystem.single (quadReverse q)).Regular (revImage q d)) :
    (BollSystem.single (quadReverse q)).x₁₂ (revImage q d) = d 3 := by
  have hAB := hc.2 d hd
  obtain ⟨-, -, -, r4, -, -⟩ := hd
  have zAb : eval ![d 3, (BollSystem.single q).x₁₃ d, (BollSystem.single q).x₂₃ d,
      (BollSystem.single q).topB d] q = 0 := by
    rw [← hAB.1]; exact (eval_q4_eq_zero_iff hq r4 _).2 rfl
  exact rev_root hq zAb hr.1

/-- **Recovery of `x`.** The reversed system at `revImage q d` reads `topA = d 0`.
Project-local (Boll Lemma 3.6, even half). -/
theorem single_quadReverse_topA_revImage {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent) {d : Fin 4 → K}
    (hd : (BollSystem.single q).Regular d)
    (hr : (BollSystem.single (quadReverse q)).Regular (revImage q d)) :
    (BollSystem.single (quadReverse q)).topA (revImage q d) = d 0 := by
  have e1 := single_quadReverse_x₂₃_revImage hq hc hd hr
  have e2 := single_quadReverse_x₁₃_revImage hq hc hd hr
  have r4 := hr.2.2.2.1
  obtain ⟨r1, -, -, -, -, -⟩ := hd
  have zA : eval ![d 0, d 1, d 2, (BollSystem.single q).x₁₂ d] q = 0 :=
    (eval_q4_eq_zero_iff hq r1 _).2 rfl
  change q4Slope (quadReverse q) ((BollSystem.single q).x₁₂ d)
    ((BollSystem.single (quadReverse q)).x₁₃ (revImage q d))
    ((BollSystem.single (quadReverse q)).x₂₃ (revImage q d)) ≠ 0 at r4
  rw [e1, e2] at r4
  change q4Solve (quadReverse q) ((BollSystem.single q).x₁₂ d)
    ((BollSystem.single (quadReverse q)).x₁₃ (revImage q d))
    ((BollSystem.single (quadReverse q)).x₂₃ (revImage q d)) = d 0
  rw [e1, e2]
  exact rev_root hq zA r4

/-! ## The even relation from the reversed odd relation -/

/-- **Even relation from the reversed odd relation** (any field). Under the density hypothesis
`hD` (every nonzero polynomial is nonzero at some datum where `single q` is regular and the
reversed system is regular at `revImage q d`), an odd relation `W` of `single (quadReverse q)`
transports to the even relation `quadReverse W` of `single q` at every regular datum.
Project-local (Boll Lemma 3.6, even half); density is an explicit hypothesis. -/
theorem single_even_relation_of_reversed_odd {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hD : ∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ d, eval d F ≠ 0 ∧
      (BollSystem.single q).Regular d ∧ (BollSystem.single (quadReverse q)).Regular (revImage q d))
    {W : MvPolynomial (Fin 4) K} (hW : ∀ i, W.degreeOf i ≤ 1)
    (hrel : ∀ y, (BollSystem.single (quadReverse q)).Regular y →
      eval ![y 1, y 2, y 3, (BollSystem.single (quadReverse q)).topA y] W = 0) :
    ∀ d, (BollSystem.single q).Regular d →
      eval ![d 0, (BollSystem.single q).x₁₂ d, (BollSystem.single q).x₁₃ d,
        (BollSystem.single q).x₂₃ d] (quadReverse W) = 0 := by
  have hW' := degreeOf_quadReverse_le hW
  have hE : (BollSystem.single q).clrTetraEven (quadReverse W) = 0 := by
    by_contra hE
    obtain ⟨d, hEd, hd, hr⟩ := hD _ hE
    have h := hrel _ hr
    rw [single_quadReverse_topA_revImage hq hc hd hr] at h
    apply hEd
    rw [BollSystem.eval_clrTetraEven (S := BollSystem.single q) hW' d hd.1 hd.2.1 hd.2.2.1,
      eval_quadReverse, rev_vec4]
    exact mul_eq_zero_of_right _ h
  intro d hd
  have h := BollSystem.eval_clrTetraEven (S := BollSystem.single q) hW' d hd.1 hd.2.1 hd.2.2.1
  rw [hE, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    (mul_ne_zero (mul_ne_zero hd.1 hd.2.2.1) hd.2.1)

/-! ## The even witness and the tetrahedron property (density-conditional) -/

/-- **Even witness, density-conditional** (Boll Lemma 3.6, even half). For multi-affine `q`
over an infinite field with `single q` and `single (quadReverse q)` consistent, the density
hypothesis `hD`, and the two reversed nondegeneracy hypotheses, there is a nonzero multi-affine
`Kp` with `Kp(x, x₁₂, x₁₃, x₂₃) = 0` on regular data. Project-local; density, reversed
consistency and reversed nondegeneracy are explicit hypotheses. -/
theorem single_even_witness_of_dense [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hcr : (BollSystem.single (quadReverse q)).Consistent)
    (hD : ∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ d, eval d F ≠ 0 ∧
      (BollSystem.single q).Regular d ∧ (BollSystem.single (quadReverse q)).Regular (revImage q d))
    (hh' : NondegIn (swapDetP (quadReverse q)) 0 3)
    (hk' : NondegIn (biquad03P (quadReverse q)) 3 4) :
    ∃ Kp : MvPolynomial (Fin 4) K, Kp ≠ 0 ∧ (∀ i, Kp.degreeOf i ≤ 1) ∧
      ∀ d, (BollSystem.single q).Regular d →
        eval ![d 0, (BollSystem.single q).x₁₂ d, (BollSystem.single q).x₁₃ d,
          (BollSystem.single q).x₂₃ d] Kp = 0 := by
  obtain ⟨W, hW0, hW, hrel⟩ := single_odd_witness (degreeOf_quadReverse_le hq) hcr hh' hk'
  refine ⟨quadReverse W, fun h ↦ hW0 ?_, degreeOf_quadReverse_le hW,
    single_even_relation_of_reversed_odd hq hc hD hW hrel⟩
  rw [← quadReverse_quadReverse W, h]
  simp [quadReverse]

/-- **Tetrahedron property, density-conditional.** Under the hypotheses of
`single_even_witness_of_dense` and the two forward nondegeneracy hypotheses, `single q` has the
tetrahedron property. Project-local; not an N2, O2 or CAC classification, and no consistent `q`
satisfying these hypotheses is claimed to exist. -/
theorem single_tetrahedron_of_dense [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ i, q.degreeOf i ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hcr : (BollSystem.single (quadReverse q)).Consistent)
    (hD : ∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ d, eval d F ≠ 0 ∧
      (BollSystem.single q).Regular d ∧ (BollSystem.single (quadReverse q)).Regular (revImage q d))
    (hh : NondegIn (swapDetP q) 0 3) (hk : NondegIn (biquad03P q) 3 4)
    (hh' : NondegIn (swapDetP (quadReverse q)) 0 3)
    (hk' : NondegIn (biquad03P (quadReverse q)) 3 4) :
    (BollSystem.single q).Tetrahedron := by
  obtain ⟨Kb, hKb0, hKb, hodd⟩ := single_odd_witness hq hc hh hk
  obtain ⟨Kp, hKp0, hKp, heven⟩ := single_even_witness_of_dense hq hc hcr hD hh' hk'
  exact ⟨Kp, Kb, hKp0, hKb0, hKp, hKb, fun d hd ↦ ⟨heven d hd, hodd d hd⟩⟩

end

end IntegrableSystems.CubeType
