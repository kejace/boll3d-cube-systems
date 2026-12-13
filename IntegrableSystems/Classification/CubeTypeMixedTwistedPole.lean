module

public import IntegrableSystems.Classification.CubeTypeMixedTwistedOrbit

/-!
# Pole-rich sources: the twisted class is the declared class

`PoleRich Q`: every finite set of values is avoided by the nineteen values of some eight-slope
regular datum of `Q`. It gives a pole witness for every common Möbius datum, and it is carried
along nonzero scalars, witnessed common Möbius maps and the admitted checkerboard twist. So it
holds at every twisted source `tsrc P m` with reached `m`, and every member of the twisted class
is reached by original declared steps.

* `PoleRich.witness`, `poleRich_const_mul`, `poleRich_gauge`, `poleRich_twist`.
* `u0DeclEquiv_tsrc_of_twReach`: a reached twisted source is declared equivalent to `P` and is
  pole-rich.
* `u0DeclEquiv_iff_twClass`: for multiaffine `P ≠ 0` with `PoleRich (evalP P)`, over an infinite
  field, `U0DeclEquiv (evalP P) (evalP R) ↔ TwClass P R`.

The pole hypothesis is on the source only. It cannot be dropped: a vertex kernel with a constant
solved value has common Möbius data without witness.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedTwistedPole

open Function Finset MvPolynomial
open HomRedVertexQuotient MixedVertexTargets MixedVertexComplete MixedPairQuotient
open MixedTwistedOrbit

noncomputable section

variable {K : Type*} [Field K]

/-! ### Pole-rich functions -/

/-- Every finite set of values is avoided by the nineteen values of a regular datum. -/
def PoleRich (Q : (Fin 8 → K) → K) : Prop :=
  ∀ S : Finset K, ∃ v : Initial K, v.EightSlopeRegular Q ∧ ∀ x ∈ v.poleValues Q, x ∉ S

/-- A pole-rich function has a pole witness for every common Möbius datum. -/
theorem PoleRich.witness {Q : (Fin 8 → K) → K} (h : PoleRich Q) {a c : K}
    (hac : a ≠ 0 ∨ c ≠ 0) : ∃ v, MobiusPoleWitness Q a c v := by
  obtain ⟨v, hv, hx⟩ := h {a / c}
  refine ⟨v, hv, fun x hxm h0 ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc
    rw [zero_mul, sub_zero] at h0
    exact (hac.resolve_right (by simp)) h0
  · refine hx x hxm (Finset.mem_singleton.mpr ?_)
    field_simp
    linear_combination -h0

private theorem poleValues_const_mul {k : K} (hk : k ≠ 0) (Q : (Fin 8 → K) → K)
    (v : Initial K) : v.poleValues (fun f ↦ k * Q f) = v.poleValues Q := by
  have h : solve (fun f ↦ k * Q f) = solve Q := funext (solve_const_mul hk Q)
  simp only [Initial.poleValues, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄,
    Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, h]

/-- Nonzero scalars preserve pole-richness. -/
theorem poleRich_const_mul {k : K} (hk : k ≠ 0) {Q : (Fin 8 → K) → K} (h : PoleRich Q) :
    PoleRich (fun f ↦ k * Q f) := by
  intro S
  obtain ⟨v, hv, hx⟩ := h S
  exact ⟨v, (Initial.eightSlopeRegular_const_mul_iff hk Q v).mpr hv,
    by rwa [poleValues_const_mul hk]⟩

/-- Common Möbius maps preserve pole-richness. -/
theorem poleRich_gauge {a b c d : K} {Q Q' : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (hQ' : MultiAffine Q') (hΔ : a * d - b * c ≠ 0)
    (hg : GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q')) (h : PoleRich Q) :
    PoleRich Q' := by
  classical
  intro S
  obtain ⟨v, hv, hx⟩ := h (S.image (fun y ↦ (a * y + b) / (c * y + d)) ∪ {a / c})
  have hw : MobiusPoleWitness Q a c v := by
    refine ⟨hv, fun x hxm h0 ↦ ?_⟩
    by_cases hc : c = 0
    · subst hc
      rw [zero_mul, sub_zero] at h0
      exact hΔ (by rw [h0]; ring)
    · refine hx x hxm (mem_union_right _ (Finset.mem_singleton.mpr ?_))
      field_simp
      linear_combination -h0
  refine ⟨v.map (mobRatio d (-b) (-c) a), eightSlopeRegular_map_gauge hQ hQ' hΔ hg hw,
    fun y hy hyS ↦ ?_⟩
  rw [poleValues_map_gauge hQ hQ' hΔ hg hw] at hy
  obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hy
  have hx0 : a - c * x ≠ 0 := hw.2 x hxm
  have hx1 : -c * x + a ≠ 0 := by
    intro h0; exact hx0 (by linear_combination h0)
  refine hx x hxm (mem_union_left _ (mem_image.mpr ⟨_, hyS, ?_⟩))
  have hu : (-c * x + a)⁻¹ * (-c * x + a) = 1 := inv_mul_cancel₀ hx1
  have e1 : a * mobRatio d (-b) (-c) a x + b = (a * d - b * c) * x / (-c * x + a) := by
    rw [mobRatio, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-b) * hu
  have e2 : c * mobRatio d (-b) (-c) a x + d = (a * d - b * c) / (-c * x + a) := by
    rw [mobRatio, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-d) * hu
  rw [e1, e2, div_div_div_cancel_right₀ hx1, mul_div_cancel_left₀ _ hΔ]

/-! ### The checkerboard twist -/

/-- The involution of initial data negating the four weight-one values (copy of the private
`parityFlip` of `CubeTypeGenericAgreeTransport`). -/
private def pflip (v : Initial K) : Initial K :=
  ⟨v.x, -v.x₁, -v.x₂, -v.x₃, -v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄⟩

private theorem tp_twist_lower (Q : (Fin 8 → K) → K) (p q r s t m n y : K) :
    twist checkerboard Q (update (face p (-q) (-r) (-s) t m n) 7 y) =
      Q (update (face p q r s t m n) 7 (-y)) := by
  simp only [twist]
  congr 1
  ext j
  fin_cases j <;> simp [checkerboard, face, update]

private theorem tp_twist_upper {Q : (Fin 8 → K) → K} {ε : K}
    (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) (p q r s t m n y : K) :
    twist checkerboard Q (update (face (-p) q r s (-t) (-m) (-n)) 7 y) =
      ε * Q (update (face p q r s t m n) 7 y) := by
  rw [← hodd]
  simp only [twist]
  congr 1
  ext j
  fin_cases j <;> simp [checkerboard, face, update]

private theorem tp_twist_lower_slope {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (p q r s t m n : K) :
    slope (twist checkerboard Q) (face p (-q) (-r) (-s) t m n) =
      -slope Q (face p q r s t m n) := by
  rw [slope, slope, tp_twist_lower, tp_twist_lower, neg_zero, hQ _ 7 (-1)]
  ring

private theorem tp_twist_lower_solve {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (p q r s t m n : K) :
    solve (twist checkerboard Q) (face p (-q) (-r) (-s) t m n) =
      -solve Q (face p q r s t m n) := by
  rw [solve, solve, tp_twist_lower_slope hQ, tp_twist_lower, neg_zero, div_neg]

private theorem tp_twist_upper_slope {Q : (Fin 8 → K) → K} {ε : K}
    (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) (p q r s t m n : K) :
    slope (twist checkerboard Q) (face (-p) q r s (-t) (-m) (-n)) =
      ε * slope Q (face p q r s t m n) := by
  rw [slope, slope, tp_twist_upper hodd, tp_twist_upper hodd]
  ring

private theorem tp_twist_upper_solve {Q : (Fin 8 → K) → K} {ε : K} (hε : ε ≠ 0)
    (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) (p q r s t m n : K) :
    solve (twist checkerboard Q) (face (-p) q r s (-t) (-m) (-n)) =
      solve Q (face p q r s t m n) := by
  rw [solve, solve, tp_twist_upper_slope hodd, tp_twist_upper hodd, ← mul_neg,
    mul_div_mul_left _ _ hε]

/-- The flipped datum is regular for the twist, and its values are the values of the datum up
to sign. -/
private theorem tp_flip {Q : (Fin 8 → K) → K} {ε : K} (hQ : MultiAffine Q) (hε : ε ≠ 0)
    (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) {v : Initial K} (hv : v.EightSlopeRegular Q) :
    (pflip v).EightSlopeRegular (twist checkerboard Q) ∧
      ∀ y ∈ (pflip v).poleValues (twist checkerboard Q),
        y ∈ v.poleValues Q ∨ -y ∈ v.poleValues Q := by
  set R := twist checkerboard Q
  have e123 : (pflip v).x₁₂₃ R = -v.x₁₂₃ Q := tp_twist_lower_solve hQ _ _ _ _ _ _ _
  have e124 : (pflip v).x₁₂₄ R = -v.x₁₂₄ Q := tp_twist_lower_solve hQ _ _ _ _ _ _ _
  have e134 : (pflip v).x₁₃₄ R = -v.x₁₃₄ Q := tp_twist_lower_solve hQ _ _ _ _ _ _ _
  have e234 : (pflip v).x₂₃₄ R = -v.x₂₃₄ Q := tp_twist_lower_solve hQ _ _ _ _ _ _ _
  have hl1 : slope R (pflip v).faceLower₁₂₃ = -slope Q v.faceLower₁₂₃ :=
    tp_twist_lower_slope hQ _ _ _ _ _ _ _
  have hl2 : slope R (pflip v).faceLower₁₂₄ = -slope Q v.faceLower₁₂₄ :=
    tp_twist_lower_slope hQ _ _ _ _ _ _ _
  have hl3 : slope R (pflip v).faceLower₁₃₄ = -slope Q v.faceLower₁₃₄ :=
    tp_twist_lower_slope hQ _ _ _ _ _ _ _
  have hl4 : slope R (pflip v).faceLower₂₃₄ = -slope Q v.faceLower₂₃₄ :=
    tp_twist_lower_slope hQ _ _ _ _ _ _ _
  have u1 : (pflip v).faceUpper₁ R =
      face (-v.x₁) v.x₁₂ v.x₁₃ v.x₁₄ (-v.x₁₂₃ Q) (-v.x₁₂₄ Q) (-v.x₁₃₄ Q) := by
    rw [Initial.faceUpper₁, e123, e124, e134]; rfl
  have u2 : (pflip v).faceUpper₂ R =
      face (-v.x₂) v.x₁₂ v.x₂₃ v.x₂₄ (-v.x₁₂₃ Q) (-v.x₁₂₄ Q) (-v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₂, e123, e124, e234]; rfl
  have u3 : (pflip v).faceUpper₃ R =
      face (-v.x₃) v.x₁₃ v.x₂₃ v.x₃₄ (-v.x₁₂₃ Q) (-v.x₁₃₄ Q) (-v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₃, e123, e134, e234]; rfl
  have u4 : (pflip v).faceUpper₄ R =
      face (-v.x₄) v.x₁₄ v.x₂₄ v.x₃₄ (-v.x₁₂₄ Q) (-v.x₁₃₄ Q) (-v.x₂₃₄ Q) := by
    rw [Initial.faceUpper₄, e124, e134, e234]; rfl
  have hu1 : slope R ((pflip v).faceUpper₁ R) = ε * slope Q (v.faceUpper₁ Q) := by
    rw [u1]; exact tp_twist_upper_slope hodd _ _ _ _ _ _ _
  have hu2 : slope R ((pflip v).faceUpper₂ R) = ε * slope Q (v.faceUpper₂ Q) := by
    rw [u2]; exact tp_twist_upper_slope hodd _ _ _ _ _ _ _
  have hu3 : slope R ((pflip v).faceUpper₃ R) = ε * slope Q (v.faceUpper₃ Q) := by
    rw [u3]; exact tp_twist_upper_slope hodd _ _ _ _ _ _ _
  have hu4 : slope R ((pflip v).faceUpper₄ R) = ε * slope Q (v.faceUpper₄ Q) := by
    rw [u4]; exact tp_twist_upper_slope hodd _ _ _ _ _ _ _
  have ht1 : (pflip v).top₁ R = v.top₁ Q := by
    rw [Initial.top₁, u1]; exact tp_twist_upper_solve hε hodd _ _ _ _ _ _ _
  have ht2 : (pflip v).top₂ R = v.top₂ Q := by
    rw [Initial.top₂, u2]; exact tp_twist_upper_solve hε hodd _ _ _ _ _ _ _
  have ht3 : (pflip v).top₃ R = v.top₃ Q := by
    rw [Initial.top₃, u3]; exact tp_twist_upper_solve hε hodd _ _ _ _ _ _ _
  have ht4 : (pflip v).top₄ R = v.top₄ Q := by
    rw [Initial.top₄, u4]; exact tp_twist_upper_solve hε hodd _ _ _ _ _ _ _
  refine ⟨?_, fun y hy ↦ ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, hl1, hl2, hl3, hl4, hu1, hu2, hu3,
      hu4, ne_eq, neg_eq_zero, mul_eq_zero, hε, false_or] at hv ⊢
    exact hv
  · simp only [Initial.poleValues, e123, e124, e134, e234, ht1, ht2, ht3, ht4] at hy ⊢
    simp only [pflip, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The admitted checkerboard twist preserves pole-richness. -/
theorem poleRich_twist {Q : (Fin 8 → K) → K} {ε : K} (hQ : MultiAffine Q) (hε : ε ≠ 0)
    (hodd : ∀ f, Q (fun j ↦ -f j) = ε * Q f) (h : PoleRich Q) :
    PoleRich (twist checkerboard Q) := by
  classical
  intro S
  obtain ⟨v, hv, hx⟩ := h (S ∪ S.image (fun y ↦ -y))
  obtain ⟨hr, hp⟩ := tp_flip hQ hε hodd hv
  refine ⟨pflip v, hr, fun y hy hyS ↦ ?_⟩
  rcases hp y hy with h1 | h1
  · exact hx y h1 (mem_union_left _ hyS)
  · exact hx (-y) h1 (mem_union_right _ (mem_image.mpr ⟨y, hyS, rfl⟩))

/-! ### Reached twisted sources -/

private theorem evalP_C_mul (k : K) (P : MvPolynomial (Fin 8) K) :
    evalP (C k * P) = fun f ↦ k * evalP P f := by
  funext f
  simp only [evalP, eval_mul, eval_C]

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {κ : K} (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)),
    Or.inl ⟨κ, hκ, ?_⟩⟩
  ext f
  simp [evalP]

private theorem declared_rho {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    U0DeclEquiv (evalP P) (evalP (rename (Symmetry.gen 2) P)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP (polyMA_rename_gen_two hP),
    Or.inr (Or.inr (Or.inl (by rw [← evalP_rename_gen_two])))⟩

/-- A common Möbius step from a pole-rich polynomial: declared, and pole-rich again. -/
theorem declared_cubePull_of_poleRich {S : MvPolynomial (Fin 8) K} (hS : PolyMA S)
    (hR : PoleRich (evalP S)) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    U0DeclEquiv (evalP S) (evalP (cubePull S (fun _ ↦ g))) ∧
      PoleRich (evalP (cubePull S (fun _ ↦ g))) := by
  have hac : g.1 ≠ 0 ∨ g.2.2.1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (by simp [gdet, hcon.1, hcon.2])
  exact ⟨Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hS hg (hR.witness hac)),
    poleRich_gauge (multiAffine_evalP hS) (multiAffine_evalP (polyMA_cubePull _ _)) hg
      (gaugeRelG_cubePull_const hS g) hR⟩

/-- **Reached twisted sources are declared and pole-rich.** -/
theorem u0DeclEquiv_tsrc_of_twReach [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP0 : P ≠ 0) (hR : PoleRich (evalP P)) {m : K × K × K × K} (hm : TwReach P m) :
    U0DeclEquiv (evalP P) (evalP (tsrc P m)) ∧ PoleRich (evalP (tsrc P m)) := by
  induction hm with
  | one =>
    rw [tsrc_one hP]
    exact ⟨Relation.EqvGen.refl _, hR⟩
  | @step m g hm hg hs ih =>
    obtain ⟨hE, hRm⟩ := ih
    set S := tsrc P m with hSdef
    have hS : PolyMA S := polyMA_tsrc P m
    have hS0 : S ≠ 0 := tsrc_ne_zero hP hP0 hm.gdet_ne_zero
    set X := cubePull S (fun _ ↦ g) with hXdef
    have hX : PolyMA X := polyMA_cubePull _ _
    have hX0 : X ≠ 0 := cubePull_ne_zero hS hS0 fun _ ↦ hg
    obtain ⟨hE1, hR1⟩ := declared_cubePull_of_poleRich hS hRm hg
    -- the twist
    obtain ⟨ε, hε⟩ := hs
    have hε0 : ε ≠ 0 := by
      obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr hX0
      intro h0
      have h := hε (fun j ↦ -x j)
      simp only [neg_neg, h0, zero_mul] at h
      exact hx h
    have hT : PolyMA (checkerPoly X) := polyMA_checkerPoly hX
    have hE2 : U0DeclEquiv (evalP X) (evalP (checkerPoly X)) := by
      rw [evalP_checkerPoly]
      exact Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hX,
        multiAffine_twist _ (multiAffine_evalP hX), Or.inr (Or.inr (Or.inr ⟨rfl, ε, hε0, hε⟩))⟩
    have hR2 : PoleRich (evalP (checkerPoly X)) := by
      rw [evalP_checkerPoly]
      exact poleRich_twist (multiAffine_evalP hX) hε0 hε hR1
    -- back along the adjugate
    have hga : gdet (gadj g) ≠ 0 := by rwa [gdet_gadj]
    obtain ⟨hE3, hR3⟩ := declared_cubePull_of_poleRich hT hR2 hga
    have hd4 : gdet g ^ 4 ≠ 0 := pow_ne_zero 4 hg
    have hkey : cubePull (checkerPoly X) (fun _ ↦ gadj g) =
        C (gdet g ^ 4) * tsrc P (gmul m (tw g)) := by
      have h1 : cubePull (cubePull (tsrc S (tw g)) (fun _ ↦ g)) (fun _ ↦ gadj g) =
          C (gdet g ^ 8) * tsrc S (tw g) := by
        rw [cubePull_cubePull (polyMA_tsrc S _)]
        simp only [gmul_gadj]
        rw [cubePull_scalar_all (polyMA_tsrc S _) (fun _ ↦ gdet g)]
        simp
      rw [cubePull_tsrc_tw hS, cubePull_C_mul, tsrc_tsrc hP] at h1
      have h8 : (C (gdet g ^ 8) : MvPolynomial (Fin 8) K) = C (gdet g ^ 4) * C (gdet g ^ 4) := by
        rw [← C_mul]; congr 1; ring
      rw [h8, mul_assoc] at h1
      exact mul_left_cancel₀ (by rw [Ne, C_eq_zero]; exact hd4) h1
    have hfin : tsrc P (gmul m (tw g)) =
        C (gdet g ^ 4)⁻¹ * cubePull (checkerPoly X) (fun _ ↦ gadj g) := by
      rw [hkey, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd4, C_1, one_mul]
    have hY : PolyMA (cubePull (checkerPoly X) (fun _ ↦ gadj g)) := polyMA_cubePull _ _
    rw [hfin]
    refine ⟨Relation.EqvGen.trans _ _ _ hE (Relation.EqvGen.trans _ _ _ hE1
      (Relation.EqvGen.trans _ _ _ hE2 (Relation.EqvGen.trans _ _ _ hE3
        (declared_scalar hY (inv_ne_zero hd4))))), ?_⟩
    rw [evalP_C_mul]
    exact poleRich_const_mul (inv_ne_zero hd4) hR3

/-- **Sufficiency.** Every member of the twisted class of a pole-rich multiaffine `P ≠ 0` is
reached by original declared steps. -/
theorem u0DeclEquiv_of_twClass [Infinite K] {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP0 : P ≠ 0) (hR : PoleRich (evalP P)) (h : TwClass P R) :
    U0DeclEquiv (evalP P) (evalP R) := by
  obtain ⟨m, hm, κ, hκ, o, g, hg, rfl⟩ := h
  obtain ⟨hE, hRm⟩ := u0DeclEquiv_tsrc_of_twReach hP hP0 hR hm
  have hS : PolyMA (tsrc P m) := polyMA_tsrc P m
  have h1 : U0DeclEquiv (evalP P)
      (evalP (cond o (rename (Symmetry.gen 2) (tsrc P m)) (tsrc P m))) := by
    cases o
    · exact hE
    · exact Relation.EqvGen.trans _ _ _ hE (declared_rho hS)
  have hSo : PolyMA (cond o (rename (Symmetry.gen 2) (tsrc P m)) (tsrc P m)) := by
    cases o
    · exact hS
    · exact polyMA_rename_gen_two hS
  have hRo : PoleRich (evalP (cond o (rename (Symmetry.gen 2) (tsrc P m)) (tsrc P m))) →
      U0DeclEquiv (evalP P) (evalP (C κ * cubePull
        (cond o (rename (Symmetry.gen 2) (tsrc P m)) (tsrc P m)) (fun _ ↦ g))) := fun hRo ↦
    Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _
      (declared_cubePull_of_poleRich hSo hRo hg).1
      (declared_scalar (polyMA_cubePull _ _) hκ))
  cases o
  · exact hRo hRm
  · -- move the reversal after the common pullback
    have hcomm : cubePull (rename (Symmetry.gen 2) (tsrc P m)) (fun _ ↦ g) =
        rename (Symmetry.gen 2) (cubePull (tsrc P m) (fun _ ↦ g)) := by
      have hpm : parMu g g = fun _ ↦ g := funext fun k ↦ by fin_cases k <;> rfl
      rw [← hpm]
      exact cubePull_rename_gen_two hS g g
    simp only [Bool.cond_true]
    rw [hcomm]
    exact Relation.EqvGen.trans _ _ _ hE (Relation.EqvGen.trans _ _ _
      (declared_cubePull_of_poleRich hS hRm hg).1 (Relation.EqvGen.trans _ _ _
        (declared_rho (polyMA_cubePull _ _))
        (declared_scalar (polyMA_rename_gen_two (polyMA_cubePull _ _)) hκ)))

/-- **The declared class of a pole-rich source is its twisted class.** For multiaffine `P ≠ 0`
with `PoleRich (evalP P)`, over an infinite field: `R` is declared equivalent to `P` iff `R` is in
the common orbit of a twisted source `tsrc P m` with reached odd datum `m`. -/
theorem u0DeclEquiv_iff_twClass [Infinite K] {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP0 : P ≠ 0) (hR : PoleRich (evalP P)) :
    U0DeclEquiv (evalP P) (evalP R) ↔ TwClass P R :=
  ⟨twClass_of_u0DeclEquiv hP, u0DeclEquiv_of_twClass hP hP0 hR⟩

end

end IntegrableSystems.CubeType.MixedTwistedPole
