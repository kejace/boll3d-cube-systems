module

public import IntegrableSystems.Classification.CubeTypeO2ListAffine

/-!
# Edge quadrics of the expected O2 list are pole-rich

Notes `docs/conjectures/o2-mixed-content-cover.md` §12.

* `poleRich_u0EdgeQuad_one`: `E_{1,1,0}` is pole-rich (explicit datum, `norm_num`).
* `poleRich_u0EdgeQuad`: every edge quadric `E_{a,b,c}` (`a, b ≠ 0`) is pole-rich (characteristic
  `0`): scalar to `E_{a,a,0}`, the lattice torus to `E_{a,b,0}`, then a common translation
  (`a + b ≠ 0`) or a lattice translation (`a + b = 0`).
* `genericAgree_cubePull_u0EdgeQuad`: all common Möbius images of `E_{a,b,c}` are GA.

Not claimed: O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListEdgeQuad

open Function Finset MvPolynomial
open O2MainConditional O2ListGA O2ListLattice MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- A datum where `E_{1,1,0}` is regular with all nineteen values nonzero. -/
def eqCoords : Fin 11 → K := ![5, -1, 1, 4, -5, 3, -2, -5, -3, -4, 1]

private theorem eq_good [CharZero K] :
    (initialOfCoords (eqCoords (K := K))).EightSlopeRegular (evalP (u0EdgeQuad (1 : K) 1 0)) ∧
      ∀ x ∈ (initialOfCoords (eqCoords (K := K))).poleValues (evalP (u0EdgeQuad (1 : K) 1 0)),
        x ≠ 0 := by
  have e : ∀ f : Fin 8 → K, evalP (u0EdgeQuad (1 : K) 1 0) f =
      (f 0 + f 2) * (f 7 + f 5) - (f 1 + f 4) * (f 3 + f 6) := fun f ↦ by
    rw [evalP_u0EdgeQuad]; ring
  constructor
  · norm_num [Initial.EightSlopeRegular, Initial.FacesSat, initialOfCoords, eqCoords, slope,
      solve, e, face, Function.update, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄]
  · norm_num [Initial.poleValues, initialOfCoords, eqCoords, slope,
      solve, e, face, Function.update, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄]

theorem poleRich_u0EdgeQuad_one [CharZero K] : PoleRich (evalP (u0EdgeQuad (1 : K) 1 0)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact poleRich_of_hom (e := 1) (multiAffine_evalP (polyMA_u0EdgeQuad 1 1 0))
    (fun t f ↦ by rw [evalP_u0EdgeQuad, evalP_u0EdgeQuad]; ring) eq_good.1 eq_good.2

private theorem poleRich_congr {Q Q' : (Fin 8 → K) → K} (h : Q = Q') (hQ : PoleRich Q) :
    PoleRich Q' := h ▸ hQ

/-- **Homogeneous edge quadrics are pole-rich.** -/
theorem poleRich_u0EdgeQuad_hom [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    PoleRich (evalP (u0EdgeQuad a b 0)) := by
  -- `E_{a,a,0} = a² E_{1,1,0}`
  have h1 : PoleRich (evalP (u0EdgeQuad a a 0)) := poleRich_congr (by
      funext f; rw [evalP_u0EdgeQuad, evalP_u0EdgeQuad]; ring)
    (poleRich_const_mul (pow_ne_zero 2 ha) poleRich_u0EdgeQuad_one)
  -- the torus `μ = b / a`
  have hμ : b / a ≠ 0 := div_ne_zero hb ha
  have h2 := poleRich_latticeAct (t := 0) hμ (pow_ne_zero 2 hμ)
    (multiAffine_evalP (polyMA_u0EdgeQuad a a 0))
    (fun f ↦ by simp only [add_zero, evalP_u0EdgeQuad]; ring) h1
  rw [latticeAct_zero, twist_u0EdgeQuad, show a * (b / a) = b by field_simp] at h2
  exact poleRich_congr (by funext f; field_simp)
    (poleRich_const_mul (inv_ne_zero (pow_ne_zero 2 hμ)) h2)

/-- **Every edge quadric is pole-rich** (characteristic `0`, `a, b ≠ 0`, any `c`). -/
theorem poleRich_u0EdgeQuad [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    PoleRich (evalP (u0EdgeQuad a b c)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have h0 := poleRich_u0EdgeQuad_hom ha hb
  by_cases hab : a + b = 0
  · have hb' : b = -a := by linear_combination hab
    subst hb'
    rw [evalP_u0EdgeQuad_exceptional ha, ← latticeAct_one_eq_latShift]
    exact poleRich_latticeAct one_ne_zero one_ne_zero
      (multiAffine_evalP (polyMA_u0EdgeQuad _ _ _))
      (fun f ↦ by simpa using translInv_u0EdgeQuad_anti a f (-c / a)) h0
  · -- a common translation by `c / (a + b)`
    have hMA := polyMA_u0EdgeQuad a b (0 : K)
    have h := (declared_cubePull_of_poleRich hMA h0 (g := (1, c / (a + b), 0, 1))
      (by simp [gdet])).2
    refine poleRich_congr ?_ h
    funext f
    rw [← u0Transl_eq_cubePull hMA]
    have e1 := evalP_u0Transl (c / (a + b)) (u0EdgeQuad a b 0) f
    rw [e1, evalP_u0EdgeQuad, evalP_u0EdgeQuad]
    field_simp
    ring

/-- **Every common Möbius image of an edge-quadric member of the expected list is GA.** -/
theorem genericAgree_cubePull_u0EdgeQuad [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hMA : PolyMA R) (hd : R.totalDegree ≤ 2) (hv : R.vars = Finset.univ)
    (hnf : U0QuadNF R) {s₀ s₂ s₇ : K} (h0 : s₀ ≠ 0) (h2 : s₂ ≠ 0)
    (hR : C s₂ * R = u0EdgeQuad s₀ s₂ s₇) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (ha : a ≠ 0) : GenericAgree (evalP (C a * cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hpr : PoleRich (evalP R) := by
    have h := poleRich_const_mul (inv_ne_zero h2) (poleRich_u0EdgeQuad h0 h2 s₇)
    refine poleRich_congr ?_ h
    funext f
    rw [← hR]
    simp [evalP, h2]
  exact genericAgree_of_expectedList (expectedList_cubePull_of_poleRich
    (Or.inl ⟨hirr, hMA, hd, hv, hnf⟩) hMA hpr hg ha)

open O2ListPoleRich O2ListMiwa O2ListAffine in
/-- **Sufficiency for the expected list closed under common Möbius images** (characteristic `0`):
every nonzero multiple of every invertible common Möbius image of every multi-affine base member
of the expected list is GA. -/
theorem genericAgree_cubePull_of_expectedBase [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : ExpectedBase R) (hMA : PolyMA R) {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (ha : a ≠ 0) : GenericAgree (evalP (C a * cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rcases h with ⟨hirr, hMA', hd, hv, hnf⟩ | ⟨γ, b, rfl, hb7, hb, hv⟩ | ⟨i, hi, κ, hκ, rfl⟩ |
    ⟨μ, hμ, he⟩ | ⟨c, rfl⟩ | ⟨κ, hκ, rfl⟩
  · obtain ⟨s₀, s₂, s₇, -, ⟨-, -, -, hd1, hrank⟩ | ⟨-, hs0, b, hb, hR⟩ | ⟨hs2, hs0, hR⟩⟩ := id hnf
    · -- the rank-one linear disjunct: an affine rule of full support
      set β : Fin 8 → K := fun i ↦ R.coeff (Finsupp.single i 1)
      have eR : R = C (R.coeff 0) + linPoly β := eq_C_add_sum_of_totalDegree_le_one hd1
      have hβ7 : β 7 ≠ 0 := by
        intro h0
        have h7 : (7 : Fin 8) ∈ R.vars := by rw [hv]; exact mem_univ _
        rw [eR] at h7
        obtain ⟨u, -, hu⟩ := mem_biUnion.mp (vars_sum_subset _ _
          ((mem_union.mp (vars_add_subset _ _ h7)).resolve_left (by simp)))
        by_cases hbu : β u = 0
        · simp [hbu] at hu
        · rw [vars_C_mul _ hbu, vars_X] at hu
          exact hbu (mem_singleton.mp hu ▸ h0)
      rw [eR] at hMA hv ⊢
      exact genericAgree_cubePull_affine hβ7 hrank hv hMA hg ha
    · exact genericAgree_cubePull_miwa hirr hMA hd hv hnf hs0 hb hR hg ha
    · exact genericAgree_cubePull_u0EdgeQuad hirr hMA hd hv hnf hs0 hs2 hR hg ha
  · exact genericAgree_cubePull_affine hb7 hb hv hMA hg ha
  · exact genericAgree_cubePull_binomialPoly hi hκ hg ha
  · exact genericAgree_cubePull_BKPmu hμ hMA he hg ha
  · exact genericAgree_cubePull_sBKPc c hg ha
  · exact genericAgree_cubePull_prodPoly hκ hg ha

/-- The expected list closed under all common Möbius images (no witness needed): everything
declared equivalent to a nonzero multiple of an invertible common Möbius image of a multi-affine
base member. -/
def ExpectedListMob (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (R₀ : MvPolynomial (Fin 8) K) (g : K × K × K × K) (a : K), ExpectedBase R₀ ∧ PolyMA R₀ ∧
    gdet g ≠ 0 ∧ a ≠ 0 ∧ U0DeclEquiv (evalP R) (evalP (C a * cubePull R₀ (fun _ ↦ g)))

/-- **`list_ga` for the Möbius-closed expected list** (characteristic `0`). -/
theorem genericAgree_of_expectedListMob [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : ExpectedListMob R) : GenericAgree (evalP R) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨R₀, g, a, hb, hMA, hg, ha, he⟩ := h
  exact (genericAgree_iff_of_u0DeclEquiv he).mpr (genericAgree_cubePull_of_expectedBase hb hMA hg ha)

/-- The conditional O2 inputs for the Möbius-closed expected list, with `list_ga` discharged. -/
theorem irrFullInputs_expectedMob [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → ExpectedListMob R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → ExpectedListMob R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → ExpectedListMob R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → ExpectedListMob R) :
    IrrFullInputs (ExpectedListMob (K := K)) :=
  ⟨fun _ h ↦ genericAgree_of_expectedListMob h, thm5, thm12, conjS, residual⟩

end

end IntegrableSystems.CubeType.O2ListEdgeQuad
