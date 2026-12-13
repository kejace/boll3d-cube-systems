module

public import IntegrableSystems.Classification.CubeTypeHomRedVertexSeparation

/-!
# The complete homogeneous vertex-content quotient

For every homogeneous multiaffine content independent of vertex `7` whose product
with `X 7` generically agrees, the homogeneous declared class is precisely its
four polynomial transforms under checkerboard and the declared reflection,
up to nonzero scalar. The source content may be reducible. Target multi-affinity,
generic agreement, content form and degree are consequences, not premises.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedVertexQuotient

open Function Finset MvPolynomial
open HomRedVertexCover HomRedKindVertex HomRedMonomialClosure

noncomputable section

variable {K : Type*} [Field K]

/-- The polynomial checkerboard substitution, with no projective denominator factors. -/
def checkerPoly (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (fun s ↦ C (checkerboard s) * X s) P

/-- The four literal polynomial transforms, each up to a nonzero scalar. The only
reflection used is the declared `Symmetry.gen 2`. -/
def VertexOrbit (P R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ (R = C c * P ∨ R = C c * checkerPoly P ∨
    R = C c * rename (Symmetry.gen 2) P ∨
    R = C c * checkerPoly (rename (Symmetry.gen 2) P))

/-- Polynomial substitution realizes the literal checkerboard twist on evaluations. -/
theorem evalP_checkerPoly (P : MvPolynomial (Fin 8) K) :
    evalP (checkerPoly P) = twist checkerboard (evalP P) := by
  funext f
  change aeval f (aeval (fun s ↦ C (checkerboard s) * X s) P) =
    aeval (fun s ↦ checkerboard s * f s) P
  rw [comp_aeval_apply]
  simp

private theorem polyMA_rho {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  exact (affIn_rename (Symmetry.gen 2).injective (affIn_of_polyMA hP w)).degreeOf_le_one

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {c : K} (hc : c ≠ 0) : U0DeclEquiv (evalP P) (evalP (C c * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)), Or.inl ⟨c, hc, ?_⟩⟩
  funext f
  simp [evalP]

private theorem declared_rho {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    U0DeclEquiv (evalP P) (evalP (rename (Symmetry.gen 2) P)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP (polyMA_rho hP),
    Or.inr (Or.inr (Or.inl (by rw [← evalP_rename_gen_two])))⟩

/-- Homogeneity discharges the exact nonzero parity premise of the admitted checkerboard
step. No other sign transformation is admitted or used. -/
theorem u0DeclEquiv_checkerPoly {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {m : ℕ} (hh : P.IsHomogeneous m) : U0DeclEquiv (evalP P) (evalP (checkerPoly P)) := by
  rw [evalP_checkerPoly]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_twist _ (multiAffine_evalP hP), Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
  refine ⟨(-1) ^ m, pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), ?_⟩
  intro f
  simp only [evalP, eval_eq', mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i, d i = m := by
    have := hh (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hprod : ∏ i, (-f i) ^ d i = (-1) ^ m * ∏ i, f i ^ d i := by
    rw [show ∏ i, (-f i) ^ d i = ∏ i, ((-1) ^ d i * f i ^ d i) from
      prod_congr rfl fun i _ ↦ neg_pow _ _, prod_mul_distrib, prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

/-- All four transforms are genuinely declared equivalent to a homogeneous multiaffine
source, using its admitted parity and reflection generators and a nonzero scalar. -/
theorem u0DeclEquiv_of_vertexOrbit [Infinite K] {P R : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {m : ℕ} (hh : P.IsHomogeneous m) (h : VertexOrbit P R) :
    U0DeclEquiv (evalP P) (evalP R) := by
  obtain ⟨c, hc, rfl | rfl | rfl | rfl⟩ := h
  · exact declared_scalar hP hc
  · have hs := u0DeclEquiv_checkerPoly hP hh
    exact Relation.EqvGen.trans _ _ _ hs
      (declared_scalar (polyMA_of_u0DeclEquiv hP hs) hc)
  · exact Relation.EqvGen.trans _ _ _ (declared_rho hP) (declared_scalar (polyMA_rho hP) hc)
  · have hs := u0DeclEquiv_checkerPoly (polyMA_rho hP) hh.rename_isHomogeneous
    exact Relation.EqvGen.trans _ _ _ (declared_rho hP)
      (Relation.EqvGen.trans _ _ _ hs
        (declared_scalar (polyMA_of_u0DeclEquiv (polyMA_rho hP) hs) hc))

/-- The checkerboard substitution preserves homogeneous degree. -/
theorem isHomogeneous_checkerPoly {P : MvPolynomial (Fin 8) K} {m : ℕ}
    (hh : P.IsHomogeneous m) : (checkerPoly P).IsHomogeneous m := by
  simpa only [checkerPoly, one_mul] using
    hh.aeval (fun s ↦ C (checkerboard s) * X s) (fun s ↦ isHomogeneous_C_mul_X _ s)

private theorem vertexOrbit_C_mul {P R : MvPolynomial (Fin 8) K}
    (h : VertexOrbit P R) {c : K} (hc : c ≠ 0) : VertexOrbit P (C c * R) := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  all_goals refine ⟨c * t, mul_ne_zero hc ht, ?_⟩
  · exact Or.inl (by rw [h1, C_mul, mul_assoc])
  · exact Or.inr (Or.inl (by rw [h1, C_mul, mul_assoc]))
  · exact Or.inr (Or.inr (Or.inl (by rw [h1, C_mul, mul_assoc])))
  · exact Or.inr (Or.inr (Or.inr (by rw [h1, C_mul, mul_assoc])))

private theorem checkerPoly_vertexLin [Infinite K] (a : Fin 8 → K) :
    checkerPoly (HomRedVertex.vertexLin a) =
      HomRedVertex.vertexLin (fun s ↦ -(checkerboard s * a s)) := by
  apply MvPolynomial.funext
  intro x
  exact congrFun ((evalP_checkerPoly _).trans (HomRedVertex.twist_vertexLin a)) x

private theorem vertexLin_smul (t : K) (a : Fin 8 → K) :
    HomRedVertex.vertexLin (fun s ↦ t * a s) = C t * HomRedVertex.vertexLin a := by
  simp only [HomRedVertex.vertexLin, linPoly, C_mul, mul_sum]
  exact sum_congr rfl fun s _ ↦ by ring

private theorem vertexOrbit_of_vlOrbit [Infinite K] {a b : Fin 8 → K} (h : HomRedVertex.VLOrbit a b) :
    VertexOrbit (HomRedVertex.vertexLin a) (HomRedVertex.vertexLin b) := by
  obtain ⟨t, ht, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨t, ht, Or.inl (vertexLin_smul t a)⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ?_)⟩
    rw [checkerPoly_vertexLin, ← vertexLin_smul]
    congr 1
    funext s
    ring
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl (by
      rw [HomRedVertex.rename_vertexLin, vertexLin_smul])))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [HomRedVertex.rename_vertexLin, checkerPoly_vertexLin, ← vertexLin_smul]
    congr 1
    funext s
    ring

private theorem checkerPoly_vertexQuad [Infinite K] (q : Fin 8 → Fin 8 → K) :
    checkerPoly (HomRedQuadPull.vertexQuad q) = HomRedQuadPull.vertexQuad
      (fun s t ↦ -(checkerboard s * checkerboard t * q s t)) := by
  apply MvPolynomial.funext
  intro x
  exact congrFun ((evalP_checkerPoly _).trans (HomRedQuadPull.twist_vertexQuad q)) x

private theorem vertexQuad_smul (t : K) (q : Fin 8 → Fin 8 → K) :
    HomRedQuadPull.vertexQuad (fun s u ↦ t * q s u) =
      C t * HomRedQuadPull.vertexQuad q := by
  simp only [HomRedQuadPull.vertexQuad, HomRedQuadPull.quadPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · rw [C_mul]; ring
  · simp

private theorem vertexOrbit_of_vqOrbit [Infinite K] {q b : Fin 8 → Fin 8 → K}
    (hq : ∀ s t, q s t = q t s) (h : HomRedQuadPull.VQOrbit q b) :
    VertexOrbit (HomRedQuadPull.vertexQuad q) (HomRedQuadPull.vertexQuad b) := by
  obtain ⟨t, ht, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨t, ht, Or.inl (vertexQuad_smul t q)⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ?_)⟩
    rw [checkerPoly_vertexQuad, ← vertexQuad_smul]
    congr 1
    funext s u
    ring
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl (by
      rw [HomRedQuadPull.rename_vertexQuad hq, vertexQuad_smul])))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [HomRedQuadPull.rename_vertexQuad hq, checkerPoly_vertexQuad, ← vertexQuad_smul]
    congr 1
    funext s u
    ring

private theorem checkerPoly_vertexCub [Infinite K] (f : Finset (Fin 8) → K) :
    checkerPoly (HomRedVertexCub.vertexCub f) = HomRedVertexCub.vertexCub
      (fun S ↦ -(HomRedVertexCub.chiS S * f S)) := by
  apply MvPolynomial.funext
  intro x
  exact congrFun ((evalP_checkerPoly _).trans (HomRedVertexCub.twist_vertexCub f)) x

private theorem vertexCub_smul (t : K) (f : Finset (Fin 8) → K) :
    HomRedVertexCub.vertexCub (fun S ↦ t * f S) = C t * HomRedVertexCub.vertexCub f := by
  simp only [HomRedVertexCub.vertexCub, HomRedVertexCub.cubPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]
  ring

private theorem vertexCub_congr {f g : Finset (Fin 8) → K}
    (h : ∀ S ∈ HomRedVertexCub.cubSets, f S = g S) :
    HomRedVertexCub.vertexCub f = HomRedVertexCub.vertexCub g := by
  unfold HomRedVertexCub.vertexCub HomRedVertexCub.cubPoly
  apply congrArg (fun Q : MvPolynomial (Fin 8) K ↦ X 7 * Q)
  exact sum_congr rfl fun S hS ↦ by rw [h S hS]

private theorem vertexOrbit_of_vcOrbit [Infinite K] {f g : Finset (Fin 8) → K}
    (h : HomRedVertexCub.VCOrbit f g) :
    VertexOrbit (HomRedVertexCub.vertexCub f) (HomRedVertexCub.vertexCub g) := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨t, ht, Or.inl ((vertexCub_congr h1).trans (vertexCub_smul t f))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ?_)⟩
    rw [vertexCub_congr h1, checkerPoly_vertexCub, ← vertexCub_smul]
    congr 1
    funext S
    ring
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl (by
      rw [vertexCub_congr h1, HomRedVertexCub.rename_vertexCub, vertexCub_smul])))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [vertexCub_congr h1, HomRedVertexCub.rename_vertexCub, checkerPoly_vertexCub,
      ← vertexCub_smul]
    congr 1
    funext S
    ring

private theorem checkerPoly_vertexQuart [Infinite K] (f : Finset (Fin 8) → K) :
    checkerPoly (HomRedVertexQuart.vertexQuart f) = HomRedVertexQuart.vertexQuart
      (fun S ↦ -(HomRedVertexCub.chiS S * f S)) := by
  apply MvPolynomial.funext
  intro x
  exact congrFun ((evalP_checkerPoly _).trans (HomRedVertexQuart.twist_vertexQuart f)) x

private theorem vertexQuart_smul (t : K) (f : Finset (Fin 8) → K) :
    HomRedVertexQuart.vertexQuart (fun S ↦ t * f S) = C t * HomRedVertexQuart.vertexQuart f := by
  simp only [HomRedVertexQuart.vertexQuart, HomRedVertexQuart.quartPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]
  ring

private theorem vertexQuart_congr {f g : Finset (Fin 8) → K}
    (h : ∀ S ∈ HomRedVertexQuart.quartSets, f S = g S) :
    HomRedVertexQuart.vertexQuart f = HomRedVertexQuart.vertexQuart g := by
  unfold HomRedVertexQuart.vertexQuart HomRedVertexQuart.quartPoly
  apply congrArg (fun Q : MvPolynomial (Fin 8) K ↦ X 7 * Q)
  exact sum_congr rfl fun S hS ↦ by rw [h S hS]

private theorem vertexOrbit_of_vquartOrbit [Infinite K] {f g : Finset (Fin 8) → K}
    (h : HomRedVertexQuart.VQOrbit f g) :
    VertexOrbit (HomRedVertexQuart.vertexQuart f) (HomRedVertexQuart.vertexQuart g) := by
  obtain ⟨t, ht, h1 | h1 | h1 | h1⟩ := h
  · exact ⟨t, ht, Or.inl ((vertexQuart_congr h1).trans (vertexQuart_smul t f))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inl ?_)⟩
    rw [vertexQuart_congr h1, checkerPoly_vertexQuart, ← vertexQuart_smul]
    congr 1
    funext S
    ring
  · exact ⟨t, ht, Or.inr (Or.inr (Or.inl (by
      rw [vertexQuart_congr h1, HomRedVertexQuart.rename_vertexQuart, vertexQuart_smul])))⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [vertexQuart_congr h1, HomRedVertexQuart.rename_vertexQuart, checkerPoly_vertexQuart,
      ← vertexQuart_smul]
    congr 1
    funext S
    ring

private theorem polyMA_of_vertexContentNF {d : ℕ} {P : MvPolynomial (Fin 8) K}
    (h : VertexContentNF d P) : PolyMA P := by
  rcases h with ⟨_, c, _, rfl⟩ | ⟨_, a, h7, _, _, rfl⟩ | ⟨_, q, hq, _, rfl⟩ |
    ⟨_, f, _, _, rfl⟩ | ⟨_, f, _, _, rfl⟩
  · intro v
    exact (degreeOf_C_mul_le _ _ _).trans (by simp [degreeOf_X]; split_ifs <;> omega)
  · exact HomRedVertex.polyMA_vertexLin h7
  · exact HomRedQuadPull.polyMA_vertexQuad hq.2.2.1
  · exact HomRedVertexCub.polyMA_vertexCub f
  · exact HomRedVertexQuart.polyMA_vertexQuart f

private theorem isHomogeneous_of_vertexContentNF {d : ℕ} {P : MvPolynomial (Fin 8) K}
    (h : VertexContentNF d P) : P.IsHomogeneous (d + 1) := by
  rcases h with ⟨rfl, c, _, rfl⟩ | ⟨rfl, a, _, _, _, rfl⟩ | ⟨rfl, q, _, _, rfl⟩ |
    ⟨rfl, f, _, _, rfl⟩ | ⟨rfl, f, _, _, rfl⟩
  · exact (isHomogeneous_X K 7).C_mul c
  · exact isHomogeneous_vertexLin a
  · exact isHomogeneous_vertexQuad q
  · exact isHomogeneous_vertexCub f
  · exact isHomogeneous_vertexQuart f

/-- Every homogeneous declared target of the complete five-row vertex content list lies
in its literal four-transform polynomial orbit. Soundness supplies target multi-affinity
and generic agreement, including the exclusion of the inverse shapes without vertex `7`. -/
theorem vertexOrbit_of_u0DeclEquiv [CharZero K] {d : ℕ}
    {P R : MvPolynomial (Fin 8) K} (hV : VertexContentNF d P) {m : ℕ}
    (hh : R.IsHomogeneous m) (h : U0DeclEquiv (evalP P) (evalP R)) : VertexOrbit P R := by
  have hR := polyMA_of_u0DeclEquiv (polyMA_of_vertexContentNF hV) h
  have hG := (genericAgree_iff_of_u0DeclEquiv h).mp (genericAgree_of_vertexContentNF hV)
  rcases hV with ⟨_, c, hc, rfl⟩ | ⟨_, a, h7, ha, _, rfl⟩ | ⟨_, q, hq, _, rfl⟩ |
    ⟨_, f, hf, _, rfl⟩ | ⟨_, f, hf, _, rfl⟩
  · have hs := declared_scalar (P := X 7) (fun v ↦ by simp [degreeOf_X]; split_ifs <;> omega) hc
    obtain ⟨t, ht, he⟩ := (u0DeclEquiv_X_seven_homogeneous_iff hh).mp
      (Relation.EqvGen.trans _ _ _ hs h)
    refine ⟨t / c, div_ne_zero ht hc, Or.inl ?_⟩
    rw [he, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hc]
  · obtain ⟨c, a', hc, horb, he⟩ := eq_vertexLin_of_u0DeclEquiv h7 ha hR hh hG h
    rw [he]
    exact vertexOrbit_C_mul (vertexOrbit_of_vlOrbit horb) hc
  · obtain ⟨c, q', hc, horb, he⟩ := eq_vertexQuad_of_u0DeclEquiv hq hR hh hG h
    rw [he]
    exact vertexOrbit_C_mul (vertexOrbit_of_vqOrbit hq.1 horb) hc
  · obtain ⟨c, f', hc, horb, he⟩ := eq_vertexCub_of_u0DeclEquiv hf hR hh hG h
    rw [he]
    exact vertexOrbit_C_mul (vertexOrbit_of_vcOrbit horb) hc
  · obtain ⟨c, f', hc, horb, he⟩ := eq_vertexQuart_of_u0DeclEquiv hf hR hh hG h
    rw [he]
    exact vertexOrbit_C_mul (vertexOrbit_of_vquartOrbit horb) hc

/-- The complete intrinsic homogeneous quotient of all five vertex-content rows. The target
is an arbitrary homogeneous polynomial; its family, degree, multi-affinity and agreement
are not assumptions. -/
theorem u0DeclEquiv_vertexContentNF_homogeneous_iff [CharZero K] {d : ℕ}
    {P R : MvPolynomial (Fin 8) K} (hV : VertexContentNF d P) {m : ℕ}
    (hh : R.IsHomogeneous m) :
    U0DeclEquiv (evalP P) (evalP R) ↔ VertexOrbit P R :=
  ⟨vertexOrbit_of_u0DeclEquiv hV hh,
    u0DeclEquiv_of_vertexOrbit (polyMA_of_vertexContentNF hV) (isHomogeneous_of_vertexContentNF hV)⟩

/-- Exact declared classification for arbitrary homogeneous multiaffine vertex content,
including arbitrarily reducible content, with precisely its original generic agreement.
Every homogeneous target is one of the four intrinsic transforms up to nonzero scalar. -/
theorem u0DeclEquiv_vertex_product_homogeneous_iff [CharZero K]
    {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars)
    {d : ℕ} (hAh : A.IsHomogeneous d) (hG : GenericAgree (evalP (A * X 7)))
    {m : ℕ} (hh : R.IsHomogeneous m) :
    U0DeclEquiv (evalP (A * X 7)) (evalP R) ↔ VertexOrbit (A * X 7) R :=
  u0DeclEquiv_vertexContentNF_homogeneous_iff (vertex_content_cover hA h7 hAh hG) hh

/-- All four polynomial transforms preserve homogeneous degree. -/
theorem isHomogeneous_of_vertexOrbit {P R : MvPolynomial (Fin 8) K} {m : ℕ}
    (hh : P.IsHomogeneous m) (h : VertexOrbit P R) : R.IsHomogeneous m := by
  obtain ⟨c, _, rfl | rfl | rfl | rfl⟩ := h
  · exact hh.C_mul c
  · exact (isHomogeneous_checkerPoly hh).C_mul c
  · exact hh.rename_isHomogeneous.C_mul c
  · exact (isHomogeneous_checkerPoly hh.rename_isHomogeneous).C_mul c

/-- Homogeneous declared targets preserve degree throughout the entire vertex block. This
follows from its proved finite quotient and is not a general Möbius degree invariant. -/
theorem degree_eq_of_u0DeclEquiv [CharZero K] {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {d : ℕ} (hAh : A.IsHomogeneous d)
    (hG : GenericAgree (evalP (A * X 7))) {m : ℕ} (hh : R.IsHomogeneous m)
    (h : U0DeclEquiv (evalP (A * X 7)) (evalP R)) : m = d + 1 := by
  have horb := (u0DeclEquiv_vertex_product_homogeneous_iff hA h7 hAh hG hh).mp h
  exact hh.inj_right (isHomogeneous_of_vertexOrbit (hAh.mul (isHomogeneous_X K 7)) horb)
    (ne_zero_of_genericAgree_evalP ((genericAgree_iff_of_u0DeclEquiv h).mp hG))

end

end IntegrableSystems.CubeType.HomRedVertexQuotient
