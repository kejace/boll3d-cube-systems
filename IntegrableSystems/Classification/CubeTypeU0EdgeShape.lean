module

public import IntegrableSystems.Classification.CubeTypeU0EdgeQuad
public import IntegrableSystems.Classification.CubeTypeU0ConstSlope

/-!
# Edge-branch necessity, part I: the shape of `R` from the face alternatives

Blueprint chapter `Classification_CubeTypeU0EdgeShape`. Vertices of the 3-cube in weight order
`0 = ∅, 1, 2, 3, 4 = 12, 5 = 13, 6 = 23, 7 = 123`. Slope `S = a X₀ + X₂ + c`.

* `edgeMu a c μ = S (X₇ + a X₅ + c) + μ (a X₁ + X₄ + c)(a X₃ + X₆ + c)`, with `edgeMu_neg_one`,
  `polyMA_edgeMu`, `slopePoly_edgeMu`, and `edgeMu_param`: generic agreement forces
  `μ (1 + μ) = 0` (one packet).
* `eq_C_mul_of_aeval_update_eq_zero`, `bsDiff_comm`, `edgeShape_coeffs`: the face alternatives
  (F1), (F2), (F4) give `D₆ = μ P₁`, `D₄ = μ P₃` with `μ ≠ 0`.
* `edgeSlope_boundary`, `edgeShape_rest`: that coefficient shape forces `R = edgeMu a c μ`;
  `five_notMem_vars_edgeMu_zero`: full support forces `a ≠ 0`.
* `u0EdgeQuad_normalize`, `edgeSlope_normalize`: reduction of a slope `s₀ X₀ + s₂ X₂ + s₇`,
  `s₂ ≠ 0`, to the normalised one.
* `eq_u0EdgeQuad_of_edgeFaces`: with (F1), (F2), (F4) as hypotheses, `a ≠ 0` and
  `R = u0EdgeQuad a 1 c`.

Scope: the face alternatives are hypotheses here. Nothing here classifies `U₀`, N2 or O2, and
nothing here is a solution of BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the U₀ edge shape -/

section Family

/-- **The one-parameter family** `S (X₇ + a X₅ + c) + μ P₁ P₃` with `S = a X₀ + X₂ + c`,
`P₁ = a X₁ + X₄ + c`, `P₃ = a X₃ + X₆ + c`. Project-local (not a classification). -/
def edgeMu (a c μ : K) : MvPolynomial (Fin 8) K :=
  (C a * X 0 + X 2 + C c) * (X 7 + C a * X 5 + C c) +
    C μ * ((C a * X 1 + X 4 + C c) * (C a * X 3 + X 6 + C c))

/-- **`μ = -1` is the edge family** `u0EdgeQuad a 1 c`. Project-local. -/
theorem edgeMu_neg_one (a c : K) : edgeMu a c (-1) = u0EdgeQuad a 1 c := by
  simp only [edgeMu, u0EdgeQuad, map_neg, map_one]
  ring

private theorem esDeg0 {P : MvPolynomial (Fin 8) K} {w : Fin 8}
    (h : w ∉ P.vars) : P.degreeOf w = 0 := by
  by_contra h0
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)

private theorem esX (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem esC (a : K) :
    PolyMA (C a : MvPolynomial (Fin 8) K) ∧ (C a : MvPolynomial (Fin 8) K).vars ⊆ ∅ :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by rw [vars_C]⟩

private theorem esMul {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  by_cases hv : v ∈ S
  · rw [esDeg0 fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [esDeg0 fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem esAdd {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

/-- The form `C a * X i + X j + C c`. -/
private theorem esAff (a c : K) (i j : Fin 8) :
    PolyMA (C a * X i + X j + C c : MvPolynomial (Fin 8) K) ∧
      (C a * X i + X j + C c : MvPolynomial (Fin 8) K).vars ⊆ {i, j} := by
  have h := esAdd (esAdd (esMul (esC a) (esX i) (Finset.disjoint_empty_left _)) (esX j)) (esC c)
  refine ⟨h.1, h.2.trans ?_⟩
  intro v hv
  simp only [Finset.empty_union, Finset.union_empty, Finset.mem_union,
    Finset.mem_singleton] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hv

/-- **The family is multi-affine.** Project-local. -/
theorem polyMA_edgeMu (a c μ : K) : PolyMA (edgeMu a c μ) := by
  have h7 : PolyMA (X 7 + C a * X 5 + C c : MvPolynomial (Fin 8) K) ∧
      (X 7 + C a * X 5 + C c : MvPolynomial (Fin 8) K).vars ⊆ {5, 7} := by
    have e : (X 7 + C a * X 5 + C c : MvPolynomial (Fin 8) K) = C a * X 5 + X 7 + C c := by ring
    rw [e]; exact esAff a c 5 7
  have h1 := esMul (esAff a c 0 2) h7 (by decide)
  have h2 := esMul (esC μ) (esMul (esAff a c 1 4) (esAff a c 3 6) (by decide))
    (Finset.disjoint_empty_left _)
  exact (esAdd h1 h2).1

/-- **The slope polynomial** of the family is `a X₀ + X₂ + c`. Project-local. -/
theorem slopePoly_edgeMu (a c μ : K) : slopePoly (edgeMu a c μ) = C a * X 0 + X 2 + C c := by
  simp [slopePoly, edgeMu, update_of_ne]
  ring

end Family

section Param

/-- The family as a function. -/
private def eMu (a c μ : K) (f : Fin 8 → K) : K :=
  (a * f 0 + f 2 + c) * (f 7 + a * f 5 + c) + μ * ((a * f 1 + f 4 + c) * (a * f 3 + f 6 + c))

private theorem evalP_edgeMu (a c μ : K) : evalP (edgeMu a c μ) = eMu a c μ := by
  funext f
  simp only [evalP, eMu, edgeMu, map_mul, map_add, eval_C, eval_X]

private theorem slope_eMu (a c μ : K) (f : Fin 8 → K) :
    slope (eMu a c μ) f = a * f 0 + f 2 + c := by
  simp only [slope, eMu, update, Fin.isValue]
  simp
  ring

private theorem solve_eMu (a c μ : K) (f : Fin 8 → K) :
    solve (eMu a c μ) f = -((a * f 0 + f 2 + c) * (a * f 5 + c) +
      μ * ((a * f 1 + f 4 + c) * (a * f 3 + f 6 + c))) / (a * f 0 + f 2 + c) := by
  rw [solve, slope_eMu]
  congr 1
  simp [eMu, update]

/-- The packet of the parameter step (all eight slopes equal `1`). -/
private def muPacket (a c : K) : Initial K :=
  ⟨0, 0, 1 - c, 1 - c, 0, -1 - c, 1 - c, 0, (1 - c) * (1 - a), 1 - c, -c⟩

/-- **The parameter is `0` or `-1`**: generic agreement of `edgeMu a c μ` with `a ≠ 0` forces
`μ (1 + μ) = 0`. Not a classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem edgeMu_param [Infinite K] {a c μ : K} (ha : a ≠ 0)
    (h : GenericAgree (evalP (edgeMu a c μ))) : μ * (1 + μ) = 0 := by
  rw [evalP_edgeMu] at h
  have hMA : MultiAffine (eMu a c μ) := by
    rw [← evalP_edgeMu]; exact multiAffine_evalP (polyMA_edgeMu a c μ)
  have hr : (muPacket a c).EightSlopeRegular (eMu a c μ) := by
    simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_eMu, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, face, muPacket,
      Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> exact one_ne_zero
  have key := (agree_of_genericAgree hMA h _ hr).2.1
  simp only [Initial.top₁, Initial.top₃, Initial.faceUpper₁, Initial.faceUpper₃,
    Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃,
    Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, solve_eMu, face,
    muPacket, Matrix.cons_val] at key
  ring_nf at key
  have : a * (μ * (1 + μ)) = 0 := by linear_combination -key
  exact (mul_eq_zero.mp this).resolve_left ha

end Param

section Shape

/-- **An affine polynomial vanishing on a hyperplane** `X_s = -(a X_r + c)` is a constant
multiple of `a X_r + X_s + c`. Project-local. -/
theorem eq_C_mul_of_aeval_update_eq_zero {P : MvPolynomial (Fin 8) K} {r s : Fin 8} (hrs : r ≠ s)
    (a c : K) (hP : P.totalDegree ≤ 1)
    (h0 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c))) P = 0) :
    ∃ μ : K, P = C μ * (C a * X r + X s + C c) := by
  clear hrs
  have hA : AffIn s P := affIn_of_degreeOf_le_one ((degreeOf_le_totalDegree P s).trans hP)
  have hD : bsDiff s P = C ((bsDiff s P).coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.mp ?_
    by_cases hz : bsDiff s P = 0
    · rw [hz, totalDegree_zero]
    · have := totalDegree_bsDiff_add_one_le hA hz
      omega
  set μ := (bsDiff s P).coeff 0
  have hsplit := hA.eq_bsZ_add
  rw [hD] at hsplit
  refine ⟨μ, ?_⟩
  rw [hsplit] at h0
  simp only [map_add, map_mul, aeval_X, update_self, aeval_C, algebraMap_eq,
    aeval_update_eq_self (self_notMem_vars_bsZ s P)] at h0
  rw [hsplit]
  linear_combination h0

/-- Substitutions in two different variables commute when neither value involves the other
variable. -/
private theorem es_aeval_update_comm {i j : Fin 8} (hij : i ≠ j) {c d : MvPolynomial (Fin 8) K}
    (hc : j ∉ c.vars) (hd : i ∉ d.vars) (P : MvPolynomial (Fin 8) K) :
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) j d) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) j d)
        (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c) P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X]
  by_cases hki : k = i
  · subst hki
    rw [update_of_ne hij, aeval_X, update_self, aeval_update_eq_self hc]
  · by_cases hkj : k = j
    · subst hkj
      rw [update_self, aeval_update_eq_self hd, update_of_ne hki, aeval_X, update_self]
    · rw [update_of_ne hkj, update_of_ne hki, aeval_X, aeval_X, update_of_ne hki,
        update_of_ne hkj]

/-- **Mixed unit differences commute.** Project-local. -/
theorem bsDiff_comm {i j : Fin 8} (hij : i ≠ j) (P : MvPolynomial (Fin 8) K) :
    bsDiff i (bsDiff j P) = bsDiff j (bsDiff i P) := by
  simp only [bsDiff, map_sub]
  rw [es_aeval_update_comm hij (c := 1) (d := 1) (by simp) (by simp),
    es_aeval_update_comm hij (c := 1) (d := 0) (by simp) (by simp),
    es_aeval_update_comm hij (c := 0) (d := 1) (by simp) (by simp),
    es_aeval_update_comm hij (c := 0) (d := 0) (by simp) (by simp)]
  abel

/-- The `X_t`-coefficient of `μ (a X_r + X_s + c)`. -/
private theorem bsDiff_line (t r s : Fin 8) (μ a c : K) :
    bsDiff t (C μ * (C a * X r + X s + C c)) =
      C μ * (C a * (if r = t then 1 else 0) + (if s = t then 1 else 0)) := by
  simp only [bsDiff, map_mul, map_add, aeval_C, algebraMap_eq, aeval_X, update_apply]
  split_ifs <;> ring

/-- **The coefficient shape** from the three face alternatives: `D₆ = μ P₁`, `D₄ = μ P₃` with
`μ ≠ 0`. Not a classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem edgeShape_coeffs {R : MvPolynomial (Fin 8) K} {a c : K} (hR : PolyMA R)
    (hd : R.totalDegree ≤ 2) (h4 : bsDiff 4 (constPoly R) ≠ 0)
    (h5 : bsDiff 5 (constPoly R) ≠ 0) (h6 : bsDiff 6 (constPoly R) ≠ 0)
    (F1 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0)
    (F2 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-(C a * X 2 + C c)))
        (bsDiff 5 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0)
    (F4 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-(C a * X 3 + C c)))
        (bsDiff 4 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C a * X 3 + C c)))
        (bsDiff 4 (constPoly R)) = 0) :
    ∃ μ : K, μ ≠ 0 ∧ bsDiff 6 (constPoly R) = C μ * (C a * X 1 + X 4 + C c) ∧
      bsDiff 4 (constPoly R) = C μ * (C a * X 3 + X 6 + C c) := by
  have hB : (constPoly R).totalDegree ≤ 2 :=
    (totalDegree_bsZ_le (P := R) (i := 7) (affIn_of_polyMA hR 7)).trans hd
  have hdeg : ∀ t, bsDiff t (constPoly R) ≠ 0 → (bsDiff t (constPoly R)).totalDegree ≤ 1 :=
    fun t ht ↦ by
      have := totalDegree_bsDiff_add_one_le (affIn_of_polyMA (polyMA_constPoly hR) t) ht
      omega
  have h46 := bsDiff_comm (P := constPoly R) (by decide : (4 : Fin 8) ≠ 6)
  have h45 := bsDiff_comm (P := constPoly R) (by decide : (4 : Fin 8) ≠ 5)
  have nz : ∀ {t : Fin 8} {r s : Fin 8} {μ : K}, bsDiff t (constPoly R) ≠ 0 →
      bsDiff t (constPoly R) = C μ * (C a * X r + X s + C c) → μ ≠ 0 := by
    intro t r s μ ht he hμ
    rw [hμ, C_0, zero_mul] at he
    exact ht he
  -- the four possible shapes, read through their coefficients
  have shape := fun {t r s : Fin 8} (hrs : r ≠ s) (ht : bsDiff t (constPoly R) ≠ 0)
      (hz : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) s (-(C a * X r + C c)))
        (bsDiff t (constPoly R)) = 0) ↦
    eq_C_mul_of_aeval_update_eq_zero hrs a c (hdeg t ht) hz
  rcases F1 with F1 | F1
  · exfalso
    obtain ⟨α, hα⟩ := shape (by decide) h6 F1
    have hα0 := nz h6 hα
    have q46 : bsDiff 4 (bsDiff 6 (constPoly R)) = 0 := by
      rw [hα, bsDiff_line]; simp
    rcases F4 with F4 | F4
    · obtain ⟨l, hl⟩ := shape (by decide) h4 F4
      have hl0 := nz h4 hl
      rw [h46, hl, bsDiff_line] at q46
      simp at q46
      exact hl0 q46
    · obtain ⟨l, hl⟩ := shape (by decide) h4 F4
      have hl0 := nz h4 hl
      rcases F2 with F2 | F2
      · obtain ⟨k, hk⟩ := shape (by decide) h5 F2
        have e := h45
        rw [hl, hk, bsDiff_line, bsDiff_line] at e
        simp at e
        exact hl0 (C_eq_zero.mp e.symm)
      · obtain ⟨g, hg⟩ := shape (by decide) h6 F2
        have hg0 := nz h6 hg
        rw [hg, bsDiff_line] at q46
        simp at q46
        exact hg0 q46
  · obtain ⟨g, hg⟩ := shape (by decide) h6 F1
    have hg0 := nz h6 hg
    rcases F4 with F4 | F4
    · obtain ⟨l, hl⟩ := shape (by decide) h4 F4
      have e := h46
      rw [hl, hg, bsDiff_line, bsDiff_line] at e
      simp at e
      refine ⟨g, hg0, hg, ?_⟩
      rw [hl, e]
    · exfalso
      obtain ⟨l, hl⟩ := shape (by decide) h4 F4
      have e := h46
      rw [hl, hg, bsDiff_line, bsDiff_line] at e
      simp at e
      exact hg0 e

end Shape

section Rest

private theorem es_slope {R : MvPolynomial (Fin 8) K} {a c : K}
    (hs : slopePoly R = C a * X 0 + X 2 + C c) (f : Fin 8 → K) :
    slope (evalP R) f = a * f 0 + f 2 + c := by
  rw [← eval_slopePoly, hs]
  simp

/-- **Boundary identity** of the edge branch: where upper face `i` has slope `0` and upper face
`j` does not, the `i` face equation vanishes at slot `7 = 0`. Project-local. -/
theorem edgeSlope_boundary [Infinite K] {R : MvPolynomial (Fin 8) K} {a c : K} (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0 + X 2 + C c) (h : GenericAgree (evalP R)) (v : Initial K)
    (hB : a * v.x + v.x₂ + c ≠ 0) (hC : a * v.x + v.x₃ + c ≠ 0) (i j : Fin 4)
    (hi : slope (evalP R) (v.upperFace (evalP R) i) = 0)
    (hj : slope (evalP R) (v.upperFace (evalP R) j) ≠ 0) :
    evalP R (update (v.upperFace (evalP R) i) 7 0) = 0 := by
  have hl : ∀ ℓ, slope (evalP R) (v.lowerFace ℓ) ≠ 0 := by
    intro ℓ
    rw [es_slope hs]
    fin_cases ℓ <;> simpa [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
  have key := const_mul_slope_eq_of_genericAgree (multiAffine_evalP hR) h v hl i j
  rw [hi, mul_zero] at key
  exact (mul_eq_zero.mp key).resolve_right hj

private theorem face_0 (p q r s t u w : K) : face p q r s t u w 0 = p := rfl
private theorem face_1 (p q r s t u w : K) : face p q r s t u w 1 = q := rfl
private theorem face_2 (p q r s t u w : K) : face p q r s t u w 2 = r := rfl
private theorem face_3 (p q r s t u w : K) : face p q r s t u w 3 = s := rfl
private theorem face_4 (p q r s t u w : K) : face p q r s t u w 4 = t := rfl
private theorem face_5 (p q r s t u w : K) : face p q r s t u w 5 = u := rfl
private theorem face_6 (p q r s t u w : K) : face p q r s t u w 6 = w := rfl

private theorem es_face_upd7 (p q r s t u w : K) :
    update (face p q r s t u w) 7 0 = face p q r s t u w :=
  update_eq_self_iff.mpr rfl

/-- Step 2 of the chapter: on the boundary of upper face `1`, the solved value of the lower
face `134` is `-(a x₁₄ + c)`. -/
private theorem rest_step2 [Infinite K] {R Bpp : MvPolynomial (Fin 8) K} {a c μ : K}
    (hR : PolyMA R) (hs : slopePoly R = C a * X 0 + X 2 + C c) (h : GenericAgree (evalP R))
    (hμ : μ ≠ 0)
    (hQ : ∀ f : Fin 8 → K, f 7 = 0 →
      evalP R f = eval f Bpp + μ * ((a * f 1 + f 4 + c) * (a * f 3 + f 6 + c)))
    (hB4 : ∀ f y, eval (update f 4 y) Bpp = eval f Bpp)
    (hB6 : ∀ f y, eval (update f 6 y) Bpp = eval f Bpp)
    (x x₁ x₃ x₄ x₁₄ : K) (hC : a * x + x₃ + c ≠ 0) :
    solve (evalP R) (face x x₁ x₃ x₄ (-(a * x₁ + c)) x₁₄ 0) = -(a * x₁₄ + c) := by
  classical
  obtain ⟨s, hs'⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
  obtain ⟨hs0, hs1⟩ := hs'
  have hs1' : s + 1 ≠ 0 := fun e ↦ hs1 (by linear_combination e)
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, a * x + x₂ + c = 1 := ⟨1 - a * x - c, by ring⟩
  obtain ⟨x₁₂, hx₁₂⟩ : ∃ x₁₂, a * x₁ + x₁₂ + c = 1 := ⟨1 - a * x₁ - c, by ring⟩
  obtain ⟨t, ht⟩ : ∃ t, a * x₂ + t + c = s := ⟨s - a * x₂ - c, by ring⟩
  obtain ⟨t', ht'⟩ : ∃ t', a * x₂ + t' + c = s + 1 := ⟨s + 1 - a * x₂ - c, by ring⟩
  have hsolve : ∀ f, solve (evalP R) f = -(evalP R (update f 7 0)) / (a * f 0 + f 2 + c) :=
    fun f ↦ by rw [solve, es_slope hs]
  -- the solved value of the lower face `123` at `x₂₃ = τ`
  have hY : ∀ τ, solve (evalP R) (face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) τ) =
      -(eval (face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) 0) Bpp + μ * (a * x₃ + τ + c)) := fun τ ↦ by
    rw [hsolve, es_face_upd7, hQ _ rfl]
    simp only [face_0, face_1, face_2, face_3, face_4, face_6]
    rw [show face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) τ =
        update (face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) 0) 6 τ from (face_update_six ..).symm, hB6,
      hx₂, hx₁₂, div_one]
    ring
  -- the boundary identity at `x₂₃ = τ`
  have hE : ∀ τ, a * x₂ + τ + c ≠ 0 →
      evalP R (update (face x₁ x₁₂ (-(a * x₁ + c)) x₁₄
        (solve (evalP R) (face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) τ))
        (solve (evalP R) (face x x₁ x₂ x₄ x₁₂ x₁₄ 0))
        (solve (evalP R) (face x x₁ x₃ x₄ (-(a * x₁ + c)) x₁₄ 0))) 7 0) = 0 := by
    intro τ hτ
    refine edgeSlope_boundary hR hs h ⟨x, x₁, x₂, x₃, x₄, x₁₂, -(a * x₁ + c), x₁₄, τ, 0, 0⟩
      (by change a * x + x₂ + c ≠ 0; rw [hx₂]; exact one_ne_zero) hC 0 1 ?_ ?_
    · rw [es_slope hs]
      change a * x₁ + -(a * x₁ + c) + c = 0
      ring
    · rw [es_slope hs]
      exact hτ
  have e1 := hE t (by rw [ht]; exact hs0)
  have e2 := hE t' (by rw [ht']; exact hs1')
  rw [es_face_upd7, hQ _ rfl] at e1 e2
  simp only [face_1, face_3, face_4, face_6] at e1 e2
  rw [show face x₁ x₁₂ (-(a * x₁ + c)) x₁₄
      (solve (evalP R) (face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) t))
      (solve (evalP R) (face x x₁ x₂ x₄ x₁₂ x₁₄ 0))
      (solve (evalP R) (face x x₁ x₃ x₄ (-(a * x₁ + c)) x₁₄ 0)) =
    update (face x₁ x₁₂ (-(a * x₁ + c)) x₁₄ 0
      (solve (evalP R) (face x x₁ x₂ x₄ x₁₂ x₁₄ 0))
      (solve (evalP R) (face x x₁ x₃ x₄ (-(a * x₁ + c)) x₁₄ 0))) 4
      (solve (evalP R) (face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) t)) from
    (face_update_four ..).symm, hB4] at e1
  rw [show face x₁ x₁₂ (-(a * x₁ + c)) x₁₄
      (solve (evalP R) (face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) t'))
      (solve (evalP R) (face x x₁ x₂ x₄ x₁₂ x₁₄ 0))
      (solve (evalP R) (face x x₁ x₃ x₄ (-(a * x₁ + c)) x₁₄ 0)) =
    update (face x₁ x₁₂ (-(a * x₁ + c)) x₁₄ 0
      (solve (evalP R) (face x x₁ x₂ x₄ x₁₂ x₁₄ 0))
      (solve (evalP R) (face x x₁ x₃ x₄ (-(a * x₁ + c)) x₁₄ 0))) 4
      (solve (evalP R) (face x x₁ x₂ x₃ x₁₂ (-(a * x₁ + c)) t')) from
    (face_update_four ..).symm, hB4] at e2
  rw [hY t] at e1
  rw [hY t'] at e2
  have htt : t' = t + 1 := by linear_combination ht' - ht
  rw [htt] at e2
  have hW : μ * μ * (a * x₁₄ + solve (evalP R) (face x x₁ x₃ x₄ (-(a * x₁ + c)) x₁₄ 0) + c) =
      0 := by linear_combination e1 - e2
  have hW' := (mul_eq_zero.mp hW).resolve_left (mul_ne_zero hμ hμ)
  linear_combination hW'

/-- **The normal form** `R = edgeMu a c μ` from the coefficient shape `D₆ = μ P₁`, `D₄ = μ P₃`
(no degree bound). Not a classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem edgeShape_rest [Infinite K] {R : MvPolynomial (Fin 8) K} {a c μ : K} (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0 + X 2 + C c) (h : GenericAgree (evalP R)) (hμ : μ ≠ 0)
    (h6 : bsDiff 6 (constPoly R) = C μ * (C a * X 1 + X 4 + C c))
    (h4 : bsDiff 4 (constPoly R) = C μ * (C a * X 3 + X 6 + C c)) :
    R = edgeMu a c μ := by
  set P₁₃ : MvPolynomial (Fin 8) K :=
    C μ * ((C a * X 1 + X 4 + C c) * (C a * X 3 + X 6 + C c)) with hP₁₃
  set Bpp := constPoly R - P₁₃ with hBpp
  have hMA13 : PolyMA P₁₃ := (esMul (esC μ) (esMul (esAff a c 1 4) (esAff a c 3 6) (by decide))
    (Finset.disjoint_empty_left _)).1
  have hA : ∀ t, AffIn t Bpp := fun t ↦
    (affIn_of_polyMA (polyMA_constPoly hR) t).sub (affIn_of_polyMA hMA13 t)
  have hsub : ∀ (t : Fin 8) (P P' : MvPolynomial (Fin 8) K),
      bsDiff t (P - P') = bsDiff t P - bsDiff t P' := by
    intros
    simp only [bsDiff, map_sub]
    abel
  have hD6 : bsDiff 6 Bpp = 0 := by
    rw [hBpp, hsub, h6, hP₁₃]
    simp [bsDiff]
    ring
  have hD4 : bsDiff 4 Bpp = 0 := by
    rw [hBpp, hsub, h4, hP₁₃]
    simp [bsDiff]
    ring
  have hD7 : bsDiff 7 Bpp = 0 := by
    have h7 : (7 : Fin 8) ∉ (constPoly R).vars := self_notMem_vars_bsZ 7 R
    rw [hBpp, hsub, hP₁₃]
    simp only [bsDiff, aeval_update_eq_self h7, sub_self]
    simp
  have free : ∀ t, bsDiff t Bpp = 0 → ∀ f y, eval (update f t y) Bpp = eval f Bpp := by
    intro t ht f y
    have e := (hA t).eq_bsZ_add
    rw [ht, mul_zero, add_zero] at e
    rw [e, eval_bsZ, eval_bsZ, update_idem]
  have hQ : ∀ f : Fin 8 → K, f 7 = 0 →
      evalP R f = eval f Bpp + μ * ((a * f 1 + f 4 + c) * (a * f 3 + f 6 + c)) := by
    intro f hf
    have e : evalP R f = eval f (constPoly R) := by
      rw [eval_constPoly, update_eq_self_iff.mpr hf.symm]
    rw [e, hBpp, map_sub, hP₁₃]
    simp
  have hS : ∀ f : Fin 8 → K, a * f 0 + f 2 + c ≠ 0 →
      eval f Bpp = (a * f 0 + f 2 + c) * (a * f 5 + c) := by
    intro f hf
    have hL := rest_step2 hR hs h hμ hQ (free 4 hD4) (free 6 hD6) (f 0) (f 1) (f 2) (f 3) (f 5) hf
    rw [solve, es_slope hs, es_face_upd7, hQ _ rfl] at hL
    simp only [face_0, face_1, face_2, face_3, face_4, face_6] at hL
    have eL : eval (face (f 0) (f 1) (f 2) (f 3) (-(a * f 1 + c)) (f 5) 0) Bpp = eval f Bpp := by
      rw [show face (f 0) (f 1) (f 2) (f 3) (-(a * f 1 + c)) (f 5) 0 =
          update (update (update f 4 (-(a * f 1 + c))) 6 0) 7 0 from ?_,
        free 7 hD7, free 6 hD6, free 4 hD4]
      ext k
      fin_cases k <;> simp [face, update]
    rw [eL, div_eq_iff hf] at hL
    linear_combination -hL
  have hS0 : (C a * X 0 + X 2 + C c : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (Pi.single 2 (1 - c) : Fin 8 → K)) h0
    simp at this
  have hBpp_eq : Bpp = (C a * X 0 + X 2 + C c) * (C a * X 5 + C c) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hS0 fun f hf ↦ ?_
    simp only [map_add, map_mul, eval_C, eval_X] at hf
    rw [map_sub, hS f hf]
    simp
  have hB : constPoly R = Bpp + P₁₃ := by rw [hBpp]; ring
  rw [eq_X_seven_mul_slopePoly_add hR, hs, hB, hBpp_eq, hP₁₃, edgeMu]
  ring

/-- **Full support forces `a ≠ 0`**: `X₅` does not occur in `edgeMu 0 c μ`. Project-local. -/
theorem five_notMem_vars_edgeMu_zero (c μ : K) : (5 : Fin 8) ∉ (edgeMu 0 c μ).vars := by
  have h7 : PolyMA (X 7 + C 0 * X 5 + C c : MvPolynomial (Fin 8) K) ∧
      (X 7 + C 0 * X 5 + C c : MvPolynomial (Fin 8) K).vars ⊆ {7} := by
    have e : (X 7 + C 0 * X 5 + C c : MvPolynomial (Fin 8) K) = X 7 + C c := by simp
    rw [e]
    have := esAdd (esX (K := K) 7) (esC c)
    simpa using this
  have h1 := esMul (esAff 0 c 0 2) h7 (by decide)
  have h2 := esMul (esC μ) (esMul (esAff 0 c 1 4) (esAff 0 c 3 6) (by decide))
    (Finset.disjoint_empty_left _)
  have := (esAdd h1 h2).2
  intro h5
  have := this h5
  simp at this

end Rest

section Assembly

/-- **Normalisation `b = 1`** of the edge family: `u0EdgeQuad s₀ s₂ s₇ =
s₂² · u0EdgeQuad (s₀/s₂) 1 (s₇/s₂)` for `s₂ ≠ 0`. Project-local. -/
theorem u0EdgeQuad_normalize (s₀ s₇ : K) {s₂ : K} (h2 : s₂ ≠ 0) :
    u0EdgeQuad s₀ s₂ s₇ = C (s₂ ^ 2) * u0EdgeQuad (s₀ / s₂) 1 (s₇ / s₂) := by
  obtain ⟨r, rfl⟩ : ∃ r, s₀ = s₂ * r := ⟨s₀ / s₂, by field_simp⟩
  obtain ⟨t, rfl⟩ : ∃ t, s₇ = s₂ * t := ⟨s₇ / s₂, by field_simp⟩
  rw [mul_div_cancel_left₀ _ h2, mul_div_cancel_left₀ _ h2]
  simp only [u0EdgeQuad, map_mul, map_pow, C_1]
  ring

/-- **Normalising an edge slope** `s₀ X₀ + s₂ X₂ + s₇` with `s₂ ≠ 0`: the multiple
`R' = C s₂⁻¹ * R` has slope `C (s₀/s₂) X₀ + X₂ + C (s₇/s₂)`; multi-affinity, support, total degree,
irreducibility and generic agreement are unchanged; and `R' = u0EdgeQuad (s₀/s₂) 1 (s₇/s₂)` iff
`C s₂ * R = u0EdgeQuad s₀ s₂ s₇`. Project-local (bookkeeping for the branch iff). -/
theorem edgeSlope_normalize {R : MvPolynomial (Fin 8) K} {s₀ s₂ s₇ : K} (h2 : s₂ ≠ 0)
    (hs : slopePoly R = C s₀ * X 0 + C s₂ * X 2 + C s₇) :
    slopePoly (C s₂⁻¹ * R) = C (s₀ / s₂) * X 0 + X 2 + C (s₇ / s₂) ∧
      (PolyMA (C s₂⁻¹ * R) ↔ PolyMA R) ∧ (C s₂⁻¹ * R).vars = R.vars ∧
      (C s₂⁻¹ * R).totalDegree = R.totalDegree ∧
      (Irreducible (C s₂⁻¹ * R) ↔ Irreducible R) ∧
      (GenericAgree (evalP (C s₂⁻¹ * R)) ↔ GenericAgree (evalP R)) ∧
      (C s₂⁻¹ * R = u0EdgeQuad (s₀ / s₂) 1 (s₇ / s₂) ↔ C s₂ * R = u0EdgeQuad s₀ s₂ s₇) := by
  have hi : s₂⁻¹ ≠ 0 := inv_ne_zero h2
  have hq := u0EdgeQuad_normalize s₀ s₇ h2
  refine ⟨?_, ?_, vars_C_mul _ hi R, ?_, ?_, ?_, ?_⟩
  · rw [slopePoly_C_mul, hs]
    simp only [div_eq_mul_inv, map_mul]
    have hc : C s₂⁻¹ * (C s₂ : MvPolynomial (Fin 8) K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h2, C_1]
    linear_combination (X 2 : MvPolynomial (Fin 8) K) * hc
  · have e : ∀ v, (C s₂⁻¹ * R).degreeOf v = R.degreeOf v := fun v ↦
      degreeOf_C_mul v _ (mem_nonZeroDivisors_of_ne_zero hi)
    exact ⟨fun h v ↦ e v ▸ h v, fun h v ↦ (e v).symm ▸ h v⟩
  · by_cases hR : R = 0
    · rw [hR, mul_zero]
    · rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hi) hR, totalDegree_C, zero_add]
  · exact irreducible_isUnit_mul ((Ne.isUnit hi).map C)
  · have e : evalP (C s₂⁻¹ * R) = fun f ↦ s₂⁻¹ * evalP R f := by
      funext f
      simp [evalP]
    rw [e, Symmetry.genericAgree_smul_iff hi]
  · rw [hq]
    constructor
    · intro h
      rw [← h, ← mul_assoc, ← map_mul]
      congr 2
      field_simp
    · intro h
      have hc : C s₂⁻¹ * (C s₂ : MvPolynomial (Fin 8) K) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ h2, C_1]
      calc C s₂⁻¹ * R = C s₂⁻¹ * C s₂⁻¹ * (C s₂ * R) := by
            linear_combination (-(C s₂⁻¹ * R)) * hc
        _ = u0EdgeQuad (s₀ / s₂) 1 (s₇ / s₂) := by
            rw [h, map_pow]
            linear_combination (u0EdgeQuad (s₀ / s₂) 1 (s₇ / s₂) * (C s₂⁻¹ * C s₂ + 1)) * hc

/-- `bsDiff t R = bsDiff t (constPoly R)` for `t ∉ {0, 2, 7}` in the edge branch. -/
private theorem bsDiff_eq_of_edge {R : MvPolynomial (Fin 8) K} {a c : K} (hR : PolyMA R)
    (hs : slopePoly R = C a * X 0 + X 2 + C c) {t : Fin 8} (h0 : t ≠ 0) (h2 : t ≠ 2)
    (h7 : t ≠ 7) : bsDiff t R = bsDiff t (constPoly R) := by
  conv_lhs => rw [eq_X_seven_mul_slopePoly_add hR, hs]
  simp only [bsDiff, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq, update_apply,
    h0.symm, h2.symm, h7.symm, ↓reduceIte]
  ring

/-- **Edge necessity from the face alternatives**: for `PolyMA R` of total degree `≤ 2` with full
support, slope `a X₀ + X₂ + c` and generic agreement, the three face alternatives force `a ≠ 0` and
`R = u0EdgeQuad a 1 c`. The face alternatives are hypotheses (proved separately for irreducible
`R`). Not a classification of `U₀`, N2 or O2, and not a BHCC result. -/
theorem eq_u0EdgeQuad_of_edgeFaces [Infinite K] {R : MvPolynomial (Fin 8) K} {a c : K}
    (hR : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hs : slopePoly R = C a * X 0 + X 2 + C c) (h : GenericAgree (evalP R))
    (F1 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0)
    (F2 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-(C a * X 2 + C c)))
        (bsDiff 5 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (-(C a * X 1 + C c)))
        (bsDiff 6 (constPoly R)) = 0)
    (F4 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 6 (-(C a * X 3 + C c)))
        (bsDiff 4 (constPoly R)) = 0 ∨
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (-(C a * X 3 + C c)))
        (bsDiff 4 (constPoly R)) = 0) :
    a ≠ 0 ∧ R = u0EdgeQuad a 1 c := by
  have hD : ∀ t : Fin 8, t ≠ 0 → t ≠ 2 → t ≠ 7 → bsDiff t (constPoly R) ≠ 0 := by
    intro t h0 h2 h7 hz
    rw [← bsDiff_eq_of_edge hR hs h0 h2 h7] at hz
    have e := (affIn_of_polyMA hR t).eq_bsZ_add
    rw [hz, mul_zero, add_zero] at e
    have ht : t ∈ R.vars := by rw [hv]; exact Finset.mem_univ t
    rw [e] at ht
    exact self_notMem_vars_bsZ t R ht
  obtain ⟨μ, hμ, h6, h4⟩ := edgeShape_coeffs hR hd (hD 4 (by decide) (by decide) (by decide))
    (hD 5 (by decide) (by decide) (by decide)) (hD 6 (by decide) (by decide) (by decide)) F1 F2 F4
  have hRe := edgeShape_rest hR hs h hμ h6 h4
  have ha : a ≠ 0 := by
    rintro rfl
    have h5 : (5 : Fin 8) ∈ R.vars := by rw [hv]; exact Finset.mem_univ _
    rw [hRe] at h5
    exact five_notMem_vars_edgeMu_zero c μ h5
  rw [hRe] at h
  have hm := edgeMu_param ha h
  have hμ1 : μ = -1 := by
    have := (mul_eq_zero.mp hm).resolve_left hμ
    linear_combination this
  exact ⟨ha, by rw [hRe, hμ1, edgeMu_neg_one]⟩

end Assembly

end

end IntegrableSystems.CubeType
