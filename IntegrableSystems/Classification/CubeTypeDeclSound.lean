module

public import IntegrableSystems.Classification.CubeTypeN2MiddleDecl

/-!
# Soundness of the declared relation for generic agreement

Over an infinite field, generic agreement is invariant under the declared relation
`U0DeclEquiv`, in both directions. The only non-formal point is the Möbius step taken
backwards: the step carries a pole witness `v` for `Q`, and the witness for the inverse map on
`Q'` is the transported datum `v.map ρ`, `ρ = mobRatio d (-b) (-c) a`.

* `gaugeRelG_inv`: the gauge relation inverts with the inverse matrix.
* `poleValues_map_gauge`: the nineteen values of `v.map ρ` for `Q'` are `ρ` of those of `v`.
* `mobiusPoleWitness_map_gauge`: `v.map ρ` witnesses the inverse map.
* `genericAgree_iff_of_u0DeclStep`, `genericAgree_iff_of_u0DeclEquiv` (`[Infinite K]`).
* `midOrbSet_eq_of_genericAgree_left`: the middle-square stratum invariance with one GA
  hypothesis.
* `u0DeclStep_symm` (any field): every declared step is reversed by a declared step.

Scope: soundness of GA along the declared relation only. No classification, no completeness
of an invariant, not O2, no BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the Möbius step reversed -/

section Mob

/-- **The gauge relation inverts** (lem:dsd_gauge_inv): with `Δ = a d - b c ≠ 0`,
`GaugeRelG a b c d H H'` gives `GaugeRelG (d/Δ) (-b/Δ) (-c/Δ) (a/Δ) H' H`. Project-local. -/
theorem gaugeRelG_inv {a b c d : K} {H H' : (Fin 8 → K) → (Fin 8 → K) → K}
    (hΔ : a * d - b * c ≠ 0) (hg : GaugeRelG a b c d H H') :
    GaugeRelG (d / (a * d - b * c)) (-b / (a * d - b * c)) (-c / (a * d - b * c))
      (a / (a * d - b * c)) H' H := by
  have hΔ' : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hΔ
  intro n e
  rw [hg]
  congr 1 <;> funext i
  · linear_combination (-n i) * hΔ'
  · linear_combination (-e i) * hΔ'

/-- The inverse matrix has nonzero determinant. -/
private theorem dsd_inv_det {a b c d : K} (hΔ : a * d - b * c ≠ 0) :
    d / (a * d - b * c) * (a / (a * d - b * c)) -
      -b / (a * d - b * c) * (-c / (a * d - b * c)) ≠ 0 := by
  have hΔ' : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hΔ
  rw [show d / (a * d - b * c) * (a / (a * d - b * c)) -
      -b / (a * d - b * c) * (-c / (a * d - b * c)) = (a * d - b * c)⁻¹ by
    linear_combination (a * d - b * c)⁻¹ * hΔ']
  exact inv_ne_zero hΔ

/-- `gauge_face_solve` on a face `face p q r s t m n` (copy of the private wrapper of
`CubeTypeGenericAgreeTransport`). -/
private theorem dsd_gauge_solve_face {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hΔ : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {p q r s t m n : K}
    (hp : a - c * p ≠ 0) (hq : a - c * q ≠ 0) (hr : a - c * r ≠ 0) (hs : a - c * s ≠ 0)
    (ht : a - c * t ≠ 0) (hm : a - c * m ≠ 0) (hn : a - c * n ≠ 0)
    (hA : slope Q (face p q r s t m n) ≠ 0) (hS : a - c * solve Q (face p q r s t m n) ≠ 0) :
    slope Q' (face (mobRatio d (-b) (-c) a p) (mobRatio d (-b) (-c) a q)
        (mobRatio d (-b) (-c) a r) (mobRatio d (-b) (-c) a s) (mobRatio d (-b) (-c) a t)
        (mobRatio d (-b) (-c) a m) (mobRatio d (-b) (-c) a n)) ≠ 0 ∧
      solve Q' (face (mobRatio d (-b) (-c) a p) (mobRatio d (-b) (-c) a q)
        (mobRatio d (-b) (-c) a r) (mobRatio d (-b) (-c) a s) (mobRatio d (-b) (-c) a t)
        (mobRatio d (-b) (-c) a m) (mobRatio d (-b) (-c) a n)) =
        mobRatio d (-b) (-c) a (solve Q (face p q r s t m n)) :=
  gauge_face_solve hQ hQ' hΔ hg (fun k ↦ by fin_cases k <;> simpa [face])
    (fun k ↦ by fin_cases k <;> rfl) hA hS

/-- **Transported pole values** (lem:dsd_pole_values): under the gauge relation with a
pole-avoiding witness `v` of `Q`, the nineteen values of `v.map ρ` for `Q'` are `ρ` applied to
the nineteen values of `v` for `Q`, `ρ = mobRatio d (-b) (-c) a`. Project-local. -/
theorem poleValues_map_gauge {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hΔ : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {v : Initial K}
    (hv : MobiusPoleWitness Q a c v) :
    (v.map (mobRatio d (-b) (-c) a)).poleValues Q' =
      (v.poleValues Q).map (mobRatio d (-b) (-c) a) := by
  obtain ⟨⟨l1, l2, l3, l4, u1, u2, u3, u4⟩, hpole⟩ := hv
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hpole
  obtain ⟨p0, p1, p2, p3, p4, p12, p13, p14, p23, p24, p34, p123, p124, p134, p234,
    t1, t2, t3, t4⟩ := hpole
  have f123 : (v.map (mobRatio d (-b) (-c) a)).x₁₂₃ Q' =
      mobRatio d (-b) (-c) a (v.x₁₂₃ Q) :=
    (dsd_gauge_solve_face hQ hQ' hΔ hg p0 p1 p2 p3 p12 p13 p23 l1 p123).2
  have f124 : (v.map (mobRatio d (-b) (-c) a)).x₁₂₄ Q' =
      mobRatio d (-b) (-c) a (v.x₁₂₄ Q) :=
    (dsd_gauge_solve_face hQ hQ' hΔ hg p0 p1 p2 p4 p12 p14 p24 l2 p124).2
  have f134 : (v.map (mobRatio d (-b) (-c) a)).x₁₃₄ Q' =
      mobRatio d (-b) (-c) a (v.x₁₃₄ Q) :=
    (dsd_gauge_solve_face hQ hQ' hΔ hg p0 p1 p3 p4 p13 p14 p34 l3 p134).2
  have f234 : (v.map (mobRatio d (-b) (-c) a)).x₂₃₄ Q' =
      mobRatio d (-b) (-c) a (v.x₂₃₄ Q) :=
    (dsd_gauge_solve_face hQ hQ' hΔ hg p0 p2 p3 p4 p23 p24 p34 l4 p234).2
  have g1 : (v.map (mobRatio d (-b) (-c) a)).top₁ Q' = mobRatio d (-b) (-c) a (v.top₁ Q) := by
    rw [Initial.top₁, Initial.faceUpper₁, f123, f124, f134]
    exact (dsd_gauge_solve_face hQ hQ' hΔ hg p1 p12 p13 p14 p123 p124 p134 u1 t1).2
  have g2 : (v.map (mobRatio d (-b) (-c) a)).top₂ Q' = mobRatio d (-b) (-c) a (v.top₂ Q) := by
    rw [Initial.top₂, Initial.faceUpper₂, f123, f124, f234]
    exact (dsd_gauge_solve_face hQ hQ' hΔ hg p2 p12 p23 p24 p123 p124 p234 u2 t2).2
  have g3 : (v.map (mobRatio d (-b) (-c) a)).top₃ Q' = mobRatio d (-b) (-c) a (v.top₃ Q) := by
    rw [Initial.top₃, Initial.faceUpper₃, f123, f134, f234]
    exact (dsd_gauge_solve_face hQ hQ' hΔ hg p3 p13 p23 p34 p123 p134 p234 u3 t3).2
  have g4 : (v.map (mobRatio d (-b) (-c) a)).top₄ Q' = mobRatio d (-b) (-c) a (v.top₄ Q) := by
    rw [Initial.top₄, Initial.faceUpper₄, f124, f134, f234]
    exact (dsd_gauge_solve_face hQ hQ' hΔ hg p4 p14 p24 p34 p124 p134 p234 u4 t4).2
  simp only [Initial.poleValues, List.map_cons, List.map_nil, f123, f124, f134, f234, g1, g2,
    g3, g4]
  rfl

/-- **The transported datum witnesses the inverse map** (lem:dsd_witness_inv): under the
hypotheses of `poleValues_map_gauge`, `MobiusPoleWitness Q' (d/Δ) (-c/Δ) (v.map ρ)`.
Project-local. -/
theorem mobiusPoleWitness_map_gauge {a b c d : K} {Q Q' : (Fin 8 → K) → K}
    (hQ : MultiAffine Q) (hQ' : MultiAffine Q') (hΔ : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) {v : Initial K}
    (hv : MobiusPoleWitness Q a c v) :
    MobiusPoleWitness Q' (d / (a * d - b * c)) (-c / (a * d - b * c))
      (v.map (mobRatio d (-b) (-c) a)) := by
  refine ⟨eightSlopeRegular_map_gauge hQ hQ' hΔ hg hv, fun y hy ↦ ?_⟩
  rw [poleValues_map_gauge hQ hQ' hΔ hg hv] at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hx' : a - c * x ≠ 0 := hv.2 x hx
  have hx'' : -c * x + a ≠ 0 := by rwa [neg_mul, neg_add_eq_sub]
  have hΔ' : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hΔ
  have hu : (-c * x + a)⁻¹ * (-c * x + a) = 1 := inv_mul_cancel₀ hx''
  rw [mobRatio, show d / (a * d - b * c) - -c / (a * d - b * c) * ((d * x + -b) / (-c * x + a)) =
      (-c * x + a)⁻¹ by
    linear_combination (-(d * (a * d - b * c)⁻¹)) * hu + (-c * x + a)⁻¹ * hΔ']
  exact inv_ne_zero hx''

end Mob

/-! ## Project-local Mathlib supplement — generic agreement along the declared relation -/

section GA

/-- **One declared step preserves and reflects generic agreement** (thm:dsd_step), over an
infinite field. Soundness only; no classification, not O2, no BHCC. Project-local. -/
theorem genericAgree_iff_of_u0DeclStep [Infinite K] {Q Q' : (Fin 8 → K) → K}
    (h : U0DeclStep Q Q') : GenericAgree Q ↔ GenericAgree Q' := by
  obtain ⟨hQ, hQ', ⟨κ, hκ, rfl⟩ | ⟨a, b, c, d, hΔ, hg, v, hv⟩ | rfl | ⟨rfl, ε, hε, hodd⟩⟩ := h
  · exact (Symmetry.genericAgree_smul_iff hκ Q).symm
  · exact ⟨fun h ↦ genericAgree_gauge hQ hQ' hΔ hg h ⟨v, hv⟩, fun h ↦
      genericAgree_gauge hQ' hQ (dsd_inv_det hΔ) (gaugeRelG_inv hΔ hg) h
        ⟨_, mobiusPoleWitness_map_gauge hQ hQ' hΔ hg hv⟩⟩
  · exact (genericAgree_comp_gen_two_iff Q).symm
  · exact (genericAgree_parityTwist_iff hQ hε hodd).symm

/-- **Soundness of the declared relation** (thm:dsd_equiv): over an infinite field,
`U0DeclEquiv Q Q'` gives `GenericAgree Q ↔ GenericAgree Q'`. Soundness only; no
classification, not O2, no BHCC. Project-local. -/
theorem genericAgree_iff_of_u0DeclEquiv [Infinite K] {Q Q' : (Fin 8 → K) → K}
    (h : U0DeclEquiv Q Q') : GenericAgree Q ↔ GenericAgree Q' := by
  induction h with
  | rel x y hs => exact genericAgree_iff_of_u0DeclStep hs
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Middle-square stratum invariance from one GA hypothesis** (cor:dsd_mid):
`midOrbSet_eq_of_genericAgree` without `GenericAgree (evalP R')`, which follows from
`genericAgree_iff_of_u0DeclEquiv`. Forward invariance only; no completeness, no class table,
not O2, no BHCC. Project-local. -/
theorem midOrbSet_eq_of_genericAgree_left [IsAlgClosed K] [CharZero K]
    {R R' : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = principalSupport 2) (hga : GenericAgree (evalP R))
    (hirr' : Irreducible R') (hR' : PolyMA R') (hv' : R'.vars = principalSupport 2)
    (h : U0DeclEquiv (evalP R) (evalP R')) :
    MidLeaf R ∧ MidLeaf R' ∧
      ∀ (k k' : CACKind K) (u v w z u' v' w' z' κ κ' : K), k.Valid → k'.Valid →
        u * z - v * w ≠ 0 → u' * z' - v' * w' ≠ 0 → κ ≠ 0 → κ' ≠ 0 →
        R = C κ * midSqPoly (mobPull4 k.poly u v w z) →
        R' = C κ' * midSqPoly (mobPull4 k'.poly u' v' w' z') →
        midOrbSet (sqInv k' (u', v', w', z')) = midOrbSet (sqInv k (u, v, w, z)) :=
  midOrbSet_eq_of_genericAgree hirr hR hv hga hirr' hR' hv'
    ((genericAgree_iff_of_u0DeclEquiv h).1 hga) h

end GA

/-! ## Project-local Mathlib supplement — symmetry of a single step -/

section Symm

/-- The checkerboard character squares to one. -/
private theorem dsd_checkerboard_sq (j : Fin 8) :
    (checkerboard : Fin 8 → K) j * checkerboard j = 1 := by
  fin_cases j <;> simp [checkerboard]

/-- **Every declared step is reversible by a declared step** (thm:dsd_symm), over any field.
So `U0DeclEquiv` is the reflexive-transitive closure of `U0DeclStep`. Not a classification,
not O2, no BHCC. Project-local. -/
theorem u0DeclStep_symm {Q Q' : (Fin 8 → K) → K} (h : U0DeclStep Q Q') : U0DeclStep Q' Q := by
  obtain ⟨hQ, hQ', ⟨κ, hκ, rfl⟩ | ⟨a, b, c, d, hΔ, hg, v, hv⟩ | rfl | ⟨rfl, ε, hε, hodd⟩⟩ := h
  · refine ⟨hQ', hQ, Or.inl ⟨κ⁻¹, inv_ne_zero hκ, funext fun f ↦ ?_⟩⟩
    exact (inv_mul_cancel_left₀ hκ (Q f)).symm
  · exact ⟨hQ', hQ, Or.inr (Or.inl ⟨_, _, _, _, dsd_inv_det hΔ, gaugeRelG_inv hΔ hg, _,
      mobiusPoleWitness_map_gauge hQ hQ' hΔ hg hv⟩)⟩
  · refine ⟨hQ', hQ, Or.inr (Or.inr (Or.inl (funext fun f ↦ ?_)))⟩
    have hid : (f ∘ Symmetry.gen 2) ∘ Symmetry.gen 2 = f := by
      funext j; exact congrArg f (Symmetry.genFun_genFun 2 j)
    simp only [hid]
  · refine ⟨hQ', hQ, Or.inr (Or.inr (Or.inr ⟨?_, ε, hε, fun f ↦ ?_⟩))⟩
    · funext f
      simp only [twist, ← mul_assoc, dsd_checkerboard_sq, one_mul]
    · simp only [twist]
      rw [← hodd]
      congr 1
      funext j
      ring

end Symm

end

end IntegrableSystems.CubeType
