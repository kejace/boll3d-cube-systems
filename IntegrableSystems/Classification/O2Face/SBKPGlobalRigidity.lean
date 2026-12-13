module

public import IntegrableSystems.Classification.O2Face.VertexScale16

/-!
# The support torus of Schwarzian BKP

The coefficient coordinates are the 24 squarefree quartics on each of the eight
facets. Vertex numbering and facet numbering agree with `VertexScale16`.
The multiplicative action has 24 parameters (16 vertex scales and eight equation
scalars); two parity scalings act trivially. The additive exponent action is also
defined over the integers, so torsion in a relation lattice is not discarded.

Scope: gauge covariance, the rank-22 exponent action, an exact rational
non-agreement certificate, and the degeneration/lattice setup. The rank-170
Smith certificate and its two-orbit classification consequence remain separate
obligations. The source is §4.3 of
`docs/literature-search/fable-sprint/gp-b2-boll3d-deep-opus-20261210.md`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face.SBKPGlobalRigidity

open Function Finset MvPolynomial IntegrableSystems.CubeType

/-- The eight facets: lower facets first, then upper facets. -/
abbrev Facet := Fin 2 × Fin 4

/-- The 192 independent coefficient coordinates. -/
abbrev Coordinate := Facet × Fin 24

theorem coordinate_card : Fintype.card Coordinate = 192 := by
  simp [Coordinate, Facet]

/-- The support, ordered by the binary masks of its squarefree monomials. -/
def slots : Fin 24 → Fin 4 → Fin 8 :=
  ![![0, 1, 3, 4], ![0, 2, 3, 4], ![0, 1, 2, 5], ![0, 2, 3, 5],
    ![1, 2, 4, 5], ![1, 3, 4, 5], ![0, 1, 2, 6], ![0, 1, 3, 6],
    ![1, 2, 4, 6], ![2, 3, 4, 6], ![1, 3, 5, 6], ![2, 3, 5, 6],
    ![0, 1, 4, 7], ![0, 2, 4, 7], ![0, 1, 5, 7], ![0, 3, 5, 7],
    ![2, 4, 5, 7], ![3, 4, 5, 7], ![0, 2, 6, 7], ![0, 3, 6, 7],
    ![1, 4, 6, 7], ![3, 4, 6, 7], ![1, 5, 6, 7], ![2, 5, 6, 7]]

/-- Exponent vector of a support monomial. -/
noncomputable def exponent (m : Fin 24) : Fin 8 →₀ ℕ :=
  ∑ k : Fin 4, Finsupp.single (slots m k) 1

theorem slots_injective : ∀ m, Injective (slots m) := by decide

theorem exponent_injective : Injective exponent := by
  have h : Injective (fun m : Fin 24 ↦ fun j : Fin 8 ↦
      ∑ k : Fin 4, if slots m k = j then (1 : ℕ) else 0) := by decide
  intro a b hab
  apply h
  funext j
  simpa [exponent, Finsupp.sum_apply, Finsupp.single_apply] using
    congrArg (fun d : Fin 8 →₀ ℕ ↦ d j) hab

/-- The actual set of 24 exponent vectors, rather than just 24 labels. -/
noncomputable def support : Finset (Fin 8 →₀ ℕ) := univ.image exponent

theorem support_card : support.card = 24 := by
  rw [support, card_image_of_injective _ exponent_injective]
  decide

/-- Signed coefficients of the usual difference-of-four-products formula. -/
def referenceSign : Fin 24 → ℤ :=
  ![1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1,
    -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1]

/-- Local-to-global vertex map on a facet. -/
def vertex (F : Facet) : Fin 8 → Fin 16 :=
  if F.1 = 0 then lowerVertex F.2 else upperVertex F.2

section Field

variable {K : Type*} [Field K]

/-- Evaluation in the fixed support coordinates. -/
def evaluate (c : Fin 24 → K) (x : Fin 8 → K) : K :=
  ∑ m, c m * ∏ k, x (slots m k)

/-- Polynomial realization of the same coefficient coordinates. -/
noncomputable def polynomial (c : Fin 24 → K) : MvPolynomial (Fin 8) K :=
  ∑ m, monomial (exponent m) (c m)

theorem eval_polynomial (c : Fin 24 → K) (x : Fin 8 → K) :
    eval x (polynomial c) = evaluate c x := by
  simp [polynomial, exponent, monomial_sum_index, evaluate,
    ← X_pow_eq_monomial, map_prod]

theorem coeff_polynomial (c : Fin 24 → K) (m : Fin 24) :
    (polynomial c).coeff (exponent m) = c m := by
  classical
  simp [polynomial, coeff_monomial, exponent_injective.eq_iff]

theorem polynomial_support (c : Fin 24 → K) (hc : ∀ m, c m ≠ 0) :
    (polynomial c).support = support := by
  classical
  apply subset_antisymm
  · intro d hd
    obtain ⟨m, _, hm⟩ := mem_biUnion.mp (support_sum hd)
    have he := support_monomial_subset hm
    exact mem_image.mpr ⟨m, mem_univ _, (mem_singleton.mp he).symm⟩
  · intro d hd
    obtain ⟨m, _, rfl⟩ := mem_image.mp hd
    exact mem_support_iff.mpr (by rw [coeff_polynomial]; exact hc m)

/-- Eight independently specified supported equations. -/
def system (c : Coordinate → K) : Face8System K where
  lower ℓ := evaluate (fun m ↦ c (⟨0, ℓ⟩, m))
  upper i := evaluate (fun m ↦ c (⟨1, i⟩, m))

/-- Nonvanishing of every support coefficient. -/
def FullSupport (c : Coordinate → K) : Prop := ∀ p, c p ≠ 0

/-- The constant eight-face Schwarzian BKP coefficient vector. -/
def reference (p : Coordinate) : K := referenceSign p.2

theorem evaluate_reference (x : Fin 8 → K) :
    evaluate (fun m ↦ (referenceSign m : K)) x = schwarzianBKP x := by
  simp [evaluate, slots, referenceSign, Fin.sum_univ_succ, Fin.prod_univ_succ,
    schwarzianBKP]
  ring

theorem system_reference : system (reference (K := K)) =
    FaceSystem.const schwarzianBKP := by
  have hl : (system (reference (K := K))).lower =
      (FaceSystem.const schwarzianBKP).lower := by
    funext i x
    exact evaluate_reference x
  have hu : (system (reference (K := K))).upper =
      (FaceSystem.const schwarzianBKP).upper := by
    funext i x
    exact evaluate_reference x
  exact congrArg₂ FaceSystem.mk hl hu

theorem reference_fullSupport : FullSupport (reference (K := K)) := by
  intro p
  rcases p with ⟨F, m⟩
  fin_cases m <;> simp [reference, referenceSign]

theorem evaluate_multiAffine (c : Fin 24 → K) : MultiAffine (evaluate c) := by
  have ht (m : Fin 24) : MultiAffine (fun x : Fin 8 → K ↦
      c m * ∏ k, x (slots m k)) := by
    intro x j y
    have hn (a b : Fin 4) (hab : a ≠ b) : slots m a ≠ slots m b :=
      (slots_injective m).ne hab
    simp only [Fin.prod_univ_four]
    by_cases h0 : slots m 0 = j
    · subst j
      simp [update, hn 1 0 (by decide), hn 2 0 (by decide), hn 3 0 (by decide)]
      ring
    by_cases h1 : slots m 1 = j
    · subst j
      simp [update, h0, hn 2 1 (by decide), hn 3 1 (by decide)]
      ring
    by_cases h2 : slots m 2 = j
    · subst j
      simp [update, h0, h1, hn 3 2 (by decide)]
      ring
    by_cases h3 : slots m 3 = j
    · subst j
      simp [update, h0, h1, h2]
      ring
    simp [update, h0, h1, h2, h3]
  intro x j y
  simp only [evaluate, mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun m _ ↦ by simpa only [mul_sub] using ht m x j y

theorem system_multiAffine (c : Coordinate → K) : (system c).MultiAffine :=
  ⟨fun ℓ ↦ evaluate_multiAffine (fun m ↦ c ((0, ℓ), m)),
    fun i ↦ evaluate_multiAffine (fun m ↦ c ((1, i), m))⟩

/-- Coefficient action of vertex scales and independent equation scalars. -/
def gauge (s : Fin 16 → K) (μ : Facet → K) (c : Coordinate → K)
    (p : Coordinate) : K := μ p.1 * c p * ∏ k, s (vertex p.1 (slots p.2 k))

theorem evaluate_gauge (s : Fin 16 → K) (μ : Facet → K) (c : Coordinate → K)
    (F : Facet) (x : Fin 8 → K) :
    evaluate (fun m ↦ gauge s μ c (F, m)) x =
      μ F * evaluate (fun m ↦ c (F, m)) (fun j ↦ s (vertex F j) * x j) := by
  simp only [evaluate, gauge, Finset.mul_sum, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem gauge_preserves_support (s : Fin 16 → K) (μ : Facet → K)
    (hs : ∀ v, s v ≠ 0) (hμ : ∀ F, μ F ≠ 0) (c : Coordinate → K) :
    FullSupport (gauge s μ c) ↔ FullSupport c := by
  constructor
  · intro h p
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (h p)).1).2
  · intro h p
    exact mul_ne_zero (mul_ne_zero (hμ p.1) (h p))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hs _)

theorem system_gauge (s : Fin 16 → K) (μ : Facet → K) (c : Coordinate → K) :
    system (gauge s μ c) =
      ⟨fun ℓ x ↦ μ (0, ℓ) * (vertexScale16 s (system c)).lower ℓ x,
       fun i x ↦ μ (1, i) * (vertexScale16 s (system c)).upper i x⟩ := by
  apply congrArg₂ FaceSystem.mk
  · funext i x
    simpa [system, vertex, vertexScale16] using evaluate_gauge s μ c (0, i) x
  · funext i x
    simpa [system, vertex, vertexScale16] using evaluate_gauge s μ c (1, i) x

/-- The gauge action preserves and reflects generic agreement over any field. -/
theorem gauge_genericAgreeS_iff (s : Fin 16 → K) (μ : Facet → K)
    (hs : ∀ v, s v ≠ 0) (hμ : ∀ F, μ F ≠ 0) (c : Coordinate → K) :
    GenericAgreeS (system (gauge s μ c)) ↔ GenericAgreeS (system c) := by
  rw [system_gauge]
  exact (face8_scale_genericAgreeS (fun ℓ ↦ hμ (0, ℓ)) (fun i ↦ hμ (1, i))).trans
    (genericAgreeS_vertexScale16_iff (system_multiAffine c) hs)

theorem gauge_reference_genericAgreeS [CharZero K] (s : Fin 16 → K) (μ : Facet → K)
    (hs : ∀ v, s v ≠ 0) (hμ : ∀ F, μ F ≠ 0) :
    GenericAgreeS (system (gauge s μ (reference (K := K)))) := by
  apply (gauge_genericAgreeS_iff s μ hs hμ _).mpr
  rw [system_reference, genericAgreeS_const_iff]
  exact Symmetry.genericAgree_schwarzianBKP

/-- A representative extracted from the corner-zero mod-two kernel. The bits
are coefficient indices, with lower facets followed by upper facets. -/
def twistMask : Fin 8 → ℕ :=
  ![4200450, 8397825, 327840, 655440, 5039922, 1883448, 2915892, 458592]

/-- Signs of the representative; the datum uses no approximate arithmetic. -/
def twistSign (p : Coordinate) : ℤ :=
  (![![1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1],
     ![-1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1],
     ![1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1],
     ![1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1],
     ![1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1],
     ![1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1],
     ![1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1],
     ![1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1]] : Fin 8 → Fin 24 → ℤ)
    ⟨4 * p.1.1.val + p.1.2.val, by omega⟩ p.2

theorem twistSign_eq_mask : ∀ p : Coordinate,
    twistSign p = if (twistMask ⟨4 * p.1.1.val + p.1.2.val, by omega⟩).testBit p.2.val
      then -1 else 1 := by
  intro p
  rcases p with ⟨⟨a, b⟩, m⟩
  fin_cases a <;> fin_cases b <;> fin_cases m <;> decide

/-- Coefficients of the sign-twisted system. -/
def twisted (p : Coordinate) : K := (twistSign p : K) * reference p

theorem twisted_fullSupport : FullSupport (twisted (K := K)) := by
  intro p
  apply mul_ne_zero _ (reference_fullSupport p)
  rcases p with ⟨⟨a, b⟩, m⟩
  fin_cases a <;> fin_cases b <;> fin_cases m <;> norm_num [twistSign]

/-- The sign operation has order two on every coefficient vector. -/
theorem twistSign_sq (p : Coordinate) : twistSign p * twistSign p = 1 := by
  rcases p with ⟨⟨a, b⟩, m⟩
  fin_cases a <;> fin_cases b <;> fin_cases m <;> norm_num [twistSign]

/-- Exact initial values separating the twisted top outputs. -/
def probe : Initial K := ⟨-2, -3, 1, 6, -1, 5, 3, 0, -1, -3, -4⟩

set_option maxHeartbeats 800000 in
private theorem probe_lowerSolve [CharZero K] (ℓ : Fin 4) :
    (probe (K := K)).lowerSolveS (system twisted) ℓ =
      ![-52 / 35, -23, 159 / 5, 3] ℓ := by
  fin_cases ℓ <;>
    norm_num [Initial.lowerSolveS, Initial.lowerFace, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
      probe, system, evaluate, twisted, reference, twistSign, twistMask,
      referenceSign, slots, solve, slope, face, update,
      Fin.sum_univ_succ, Fin.prod_univ_succ]

set_option maxHeartbeats 800000 in
theorem probe_regular [CharZero K] :
    (probe (K := K)).EightSlopeRegularS (system twisted) := by
  constructor
  · intro ℓ
    fin_cases ℓ <;>
      norm_num [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, probe, system,
        evaluate, twisted, reference, twistSign, twistMask, referenceSign,
        slots, slope, face, update, Fin.sum_univ_succ, Fin.prod_univ_succ]
  · intro i
    fin_cases i <;> simp only [Initial.upperFaceS, probe_lowerSolve] <;>
      norm_num [probe, system,
        evaluate, twisted, reference, twistSign, twistMask, referenceSign,
        slots, slope, face, update, Fin.sum_univ_succ, Fin.prod_univ_succ]

set_option maxHeartbeats 800000 in
theorem probe_top_zero [CharZero K] :
    (probe (K := K)).topS (system twisted) 0 = -21509 / 39998 := by
  simp only [Initial.topS, Initial.upperFaceS, probe_lowerSolve]
  norm_num [probe,
    system, evaluate, twisted, reference, twistSign, twistMask, referenceSign,
    slots, solve, slope, face, update, Fin.sum_univ_succ, Fin.prod_univ_succ]

set_option maxHeartbeats 800000 in
theorem probe_top_one [CharZero K] :
    (probe (K := K)).topS (system twisted) 1 = 27371 / 5349 := by
  simp only [Initial.topS, Initial.upperFaceS, probe_lowerSolve]
  norm_num [probe,
    system, evaluate, twisted, reference, twistSign, twistMask, referenceSign,
    slots, solve, slope, face, update, Fin.sum_univ_succ, Fin.prod_univ_succ]

theorem twisted_not_genericAgreeS [CharZero K] :
    ¬ GenericAgreeS (system (twisted (K := K))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply not_genericAgreeS_of_regular_disagree (system_multiAffine _) probe probe_regular
  intro h
  have h01 := h.1
  rw [probe_top_zero, probe_top_one] at h01
  norm_num at h01

/-- Exclusion of the entire multiplicative gauge orbit of the representative. -/
theorem twisted_gauge_not_genericAgreeS [CharZero K]
    (s : Fin 16 → K) (μ : Facet → K)
    (hs : ∀ v, s v ≠ 0) (hμ : ∀ F, μ F ≠ 0) :
    ¬ GenericAgreeS (system (gauge s μ (twisted (K := K)))) :=
  fun h ↦ twisted_not_genericAgreeS ((gauge_genericAgreeS_iff s μ hs hμ _).mp h)

/-- The representative is outside the full gauge orbit, including gauges with
arbitrary nonzero field entries, not merely sign gauges. -/
theorem twisted_not_gauge_reference [CharZero K]
    (s : Fin 16 → K) (μ : Facet → K)
    (hs : ∀ v, s v ≠ 0) (hμ : ∀ F, μ F ≠ 0) :
    twisted (K := K) ≠ gauge s μ reference := by
  intro h
  apply twisted_not_genericAgreeS (K := K)
  rw [h]
  exact gauge_reference_genericAgreeS s μ hs hμ

/-- Closure of the cross identities under a polynomial degeneration. Regularity
at zero is essential. Polynomiality of each evaluated cross identity is supplied
explicitly, so this lemma does not assume that generic agreement is closed. -/
theorem genericAgreeS_degeneration [Infinite K] (c : K → Coordinate → K)
    (hpoly : ∀ i j z, ∃ p : Polynomial K,
      ∀ t, p.eval t = eval z (crossPolyS (system (c t)) i j))
    (hGA : ∀ t, t ≠ 0 → GenericAgreeS (system (c t)))
    (hreg : regPolyS (system (c 0)) ≠ 0) :
    GenericAgreeS (system (c 0)) := by
  have hcross (t : K) (ht : t ≠ 0) (j : Fin 4) :
      crossPolyS (system (c t)) 0 j = 0 := by
    obtain ⟨_, h1, h2, h3⟩ :=
      (genericAgreeS_iff (system_multiAffine _)).mp (hGA t ht)
    fin_cases j
    · simp [crossPolyS]
    · exact h1
    · exact h2
    · exact h3
  have hc (j : Fin 4) : crossPolyS (system (c 0)) 0 j = 0 := by
    apply MvPolynomial.funext
    intro z
    obtain ⟨p, hp⟩ := hpoly 0 j z
    have hp0 : p = 0 := by
      have hmul : Polynomial.X * p = 0 := by
        apply Polynomial.funext
        intro t
        by_cases ht : t = 0
        · simp [ht]
        · simp [hp t, hcross t ht j]
      exact (mul_eq_zero.mp hmul).resolve_left Polynomial.X_ne_zero
    simpa [hp0] using (hp 0).symm
  exact (genericAgreeS_iff (system_multiAffine _)).mpr ⟨hreg, hc 1, hc 2, hc 3⟩

end Field

/-- The integral exponent action of the 16 vertex and eight face parameters. -/
def logScaling (s : Fin 16 → ℤ) (μ : Facet → ℤ) (p : Coordinate) : ℤ :=
  μ p.1 + ∑ k, s (vertex p.1 (slots p.2 k))

/-- Rational extension of the same exponent matrix. -/
def logAction (s : Fin 16 → ℚ) (μ : Facet → ℚ) (p : Coordinate) : ℚ :=
  μ p.1 + ∑ k, s (vertex p.1 (slots p.2 k))

/-- Gauge fixing removes the scales at vertices zero and one. -/
def normalizedVertex (u : Fin 22 → ℚ) (v : Fin 16) : ℚ :=
  if h : v.val < 2 then 0 else u ⟨v.val - 2, by omega⟩

/-- The normalized 22-parameter exponent action. -/
def logGauge22 : (Fin 22 → ℚ) →ₗ[ℚ] (Coordinate → ℚ) where
  toFun u := logAction (normalizedVertex u)
    (fun F ↦ u ⟨14 + 4 * F.1.val + F.2.val, by omega⟩)
  map_add' u v := by
    have hn (j) : normalizedVertex (u + v) j =
        normalizedVertex u j + normalizedVertex v j := by
      simp only [normalizedVertex]
      split <;> simp
    funext p
    simp only [logAction, hn, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' a u := by
    have hn (j) : normalizedVertex (a • u) j = a * normalizedVertex u j := by
      simp only [normalizedVertex]
      split <;> simp
    funext p
    simp only [logAction, hn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    ring

/-- Integer left inverse, expressed as linear combinations of 22 coefficient
coordinates. In particular the normalization does not introduce square roots. -/
def decodeLogs (c : Coordinate → ℚ) (j : Fin 22) : ℚ :=
  match j.val with
  | 0 => -c ((0, 0), 0) + c ((0, 0), 1)
  | 1 => -c ((0, 0), 2) + c ((0, 0), 3)
  | 2 => -c ((0, 1), 2) + c ((0, 1), 3)
  | 3 => -c ((0, 0), 2) + c ((0, 0), 4)
  | 4 => -c ((0, 0), 1) - c ((0, 0), 2) + c ((0, 0), 3) + c ((0, 0), 4)
  | 5 => c ((0, 0), 0) - c ((0, 0), 1) - c ((0, 0), 2) + c ((0, 0), 4) - c ((0, 1), 0) + c ((0, 1), 3)
  | 6 => -c ((0, 0), 1) - 2 * c ((0, 0), 2) + c ((0, 0), 3) + c ((0, 0), 4) + c ((0, 0), 6)
  | 7 => c ((0, 0), 0) - c ((0, 0), 1) - c ((0, 0), 2) + c ((0, 0), 4) - c ((0, 1), 0) - c ((0, 1), 2) + c ((0, 1), 3) + c ((0, 1), 6)
  | 8 => -c ((0, 0), 1) + c ((0, 0), 4) - c ((0, 1), 2) + c ((0, 1), 3) - c ((0, 2), 0) + c ((0, 2), 6)
  | 9 => -c ((0, 0), 0) - c ((0, 0), 2) + c ((0, 0), 3) + c ((0, 0), 12)
  | 10 => -c ((0, 1), 0) - c ((0, 1), 2) + c ((0, 1), 3) + c ((0, 1), 12)
  | 11 => -c ((0, 1), 2) + c ((0, 1), 3) - c ((0, 2), 0) + c ((0, 2), 12)
  | 12 => -c ((0, 1), 2) + c ((0, 1), 3) - c ((0, 3), 0) + c ((0, 3), 12)
  | 13 => c ((0, 0), 0) - c ((0, 0), 1) - c ((0, 0), 2) + c ((0, 0), 4) - c ((0, 1), 0) + c ((0, 1), 3) - c ((1, 0), 0) + c ((1, 0), 12)
  | 14 => c ((0, 0), 0) + 2 * c ((0, 0), 2) - c ((0, 0), 3) - c ((0, 0), 4)
  | 15 => c ((0, 0), 2) - c ((0, 0), 4) + c ((0, 1), 0) + c ((0, 1), 2) - c ((0, 1), 3)
  | 16 => c ((0, 0), 1) + c ((0, 0), 2) - c ((0, 0), 3) - c ((0, 0), 4) + c ((0, 1), 2) - c ((0, 1), 3) + c ((0, 2), 0)
  | 17 => c ((0, 0), 0) + 2 * c ((0, 0), 2) - c ((0, 0), 3) - c ((0, 0), 4) - c ((0, 0), 6) + c ((0, 1), 2) - c ((0, 1), 3) + c ((0, 3), 0)
  | 18 => c ((0, 0), 1) + 3 * c ((0, 0), 2) - c ((0, 0), 3) - 2 * c ((0, 0), 4) - c ((0, 0), 12) + c ((0, 1), 0) - c ((0, 1), 3) + c ((1, 0), 0)
  | 19 => c ((0, 0), 0) + 3 * c ((0, 0), 2) - c ((0, 0), 3) - 2 * c ((0, 0), 4) - c ((0, 0), 12) + c ((0, 1), 0) + c ((0, 1), 2) - c ((0, 1), 3) - c ((0, 1), 6) + c ((1, 1), 0)
  | 20 => c ((0, 0), 0) + 2 * c ((0, 0), 1) + 3 * c ((0, 0), 2) - 3 * c ((0, 0), 3) - 2 * c ((0, 0), 4) - c ((0, 0), 12) + c ((0, 1), 2) - c ((0, 1), 3) + c ((0, 2), 0) - c ((0, 2), 6) + c ((1, 2), 0)
  | _ => -c ((0, 0), 0) + 2 * c ((0, 0), 1) + c ((0, 0), 2) - 2 * c ((0, 0), 4) + 2 * c ((0, 1), 0) + 3 * c ((0, 1), 2) - 4 * c ((0, 1), 3) - c ((0, 1), 12) + c ((0, 2), 0) - c ((0, 2), 6) + c ((1, 3), 0)

private theorem logGauge22_samples (u : Fin 22 → ℚ) :
    logGauge22 u ((0, 0), 0) = u 14 + u 1 + u 3 ∧
    logGauge22 u ((0, 0), 1) = u 14 + u 0 + u 1 + u 3 ∧
    logGauge22 u ((0, 0), 2) = u 14 + u 0 + u 4 ∧
    logGauge22 u ((0, 0), 3) = u 14 + u 0 + u 1 + u 4 ∧
    logGauge22 u ((0, 0), 4) = u 14 + u 0 + u 3 + u 4 ∧
    logGauge22 u ((0, 0), 6) = u 14 + u 0 + u 6 ∧
    logGauge22 u ((0, 0), 12) = u 14 + u 3 + u 9 ∧
    logGauge22 u ((0, 1), 0) = u 15 + u 2 + u 3 ∧
    logGauge22 u ((0, 1), 2) = u 15 + u 0 + u 5 ∧
    logGauge22 u ((0, 1), 3) = u 15 + u 0 + u 2 + u 5 ∧
    logGauge22 u ((0, 1), 6) = u 15 + u 0 + u 7 ∧
    logGauge22 u ((0, 1), 12) = u 15 + u 3 + u 10 ∧
    logGauge22 u ((0, 2), 0) = u 16 + u 2 + u 4 ∧
    logGauge22 u ((0, 2), 6) = u 16 + u 1 + u 8 ∧
    logGauge22 u ((0, 2), 12) = u 16 + u 4 + u 11 ∧
    logGauge22 u ((0, 3), 0) = u 17 + u 0 + u 2 + u 6 ∧
    logGauge22 u ((0, 3), 12) = u 17 + u 0 + u 6 + u 12 ∧
    logGauge22 u ((1, 0), 0) = u 18 + u 3 + u 5 + u 9 ∧
    logGauge22 u ((1, 0), 12) = u 18 + u 3 + u 9 + u 13 ∧
    logGauge22 u ((1, 1), 0) = u 19 + u 0 + u 3 + u 7 + u 9 ∧
    logGauge22 u ((1, 2), 0) = u 20 + u 1 + u 4 + u 8 + u 9 ∧
    logGauge22 u ((1, 3), 0) = u 21 + u 2 + u 5 + u 8 + u 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [logGauge22, logAction, normalizedVertex, vertex,
      lowerVertex, upperVertex, slots, Fin.sum_univ_succ]
    ring

theorem decode_logGauge22 (u : Fin 22 → ℚ) : decodeLogs (logGauge22 u) = u := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := logGauge22_samples u
  funext j
  fin_cases j <;> simp only [decodeLogs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21] <;> (ring_nf; rfl)

theorem logGauge22_injective : Injective logGauge22 := by
  intro u v h
  simpa only [decode_logGauge22] using congrArg decodeLogs h

/-- The normalized gauge image has exactly 22 rational dimensions. -/
theorem logGauge22_finrank : Module.finrank ℚ (LinearMap.range logGauge22) = 22 := by
  rw [LinearMap.finrank_range_of_inj logGauge22_injective]
  simp


/-- Normalize arbitrary logarithmic scales by their even and odd vertex scales. -/
def normalizeLogs (s : Fin 16 → ℚ) (μ : Facet → ℚ) : Fin 22 → ℚ :=
  ![s 2 - s 1,
    s 3 - s 1,
    s 4 - s 1,
    s 5 - s 0,
    s 6 - s 0,
    s 7 - s 0,
    s 8 - s 0,
    s 9 - s 0,
    s 10 - s 0,
    s 11 - s 1,
    s 12 - s 1,
    s 13 - s 1,
    s 14 - s 1,
    s 15 - s 0,
    μ (0, 0) + 2 * s 0 + 2 * s 1,
    μ (0, 1) + 2 * s 0 + 2 * s 1,
    μ (0, 2) + 2 * s 0 + 2 * s 1,
    μ (0, 3) + 2 * s 0 + 2 * s 1,
    μ (1, 0) + 2 * s 0 + 2 * s 1,
    μ (1, 1) + 2 * s 0 + 2 * s 1,
    μ (1, 2) + 2 * s 0 + 2 * s 1,
    μ (1, 3) + 2 * s 0 + 2 * s 1]

set_option maxHeartbeats 800000 in
theorem normalize_logAction (s : Fin 16 → ℚ) (μ : Facet → ℚ) :
    logGauge22 (normalizeLogs s μ) = logAction s μ := by
  funext p
  rcases p with ⟨⟨a, b⟩, m⟩
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    simp [logGauge22, logAction, normalizedVertex, normalizeLogs, vertex,
      lowerVertex, upperVertex, slots, Fin.sum_univ_succ] <;> ring

/-- The normalized image is the entire 24-parameter logarithmic gauge image. -/
theorem mem_logGauge22_range (c : Coordinate → ℚ) :
    c ∈ LinearMap.range logGauge22 ↔ ∃ s μ, logAction s μ = c := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨normalizedVertex u,
      (fun F ↦ u ⟨14 + 4 * F.1.val + F.2.val, by omega⟩), rfl⟩
  · rintro ⟨s, μ, rfl⟩
    exact ⟨normalizeLogs s μ, normalize_logAction s μ⟩

/-- A candidate two-term initial form on each facet. `a` is the term containing
the target vertex and `b` the term without it. -/
structure BinomialChoice where
  a : Facet → Fin 24
  b : Facet → Fin 24

/-- Difference of the two selected vertex-exponent vectors. -/
def rho (B : BinomialChoice) (F : Facet) (v : Fin 16) : ℤ :=
  (∑ k : Fin 4, if vertex F (slots (B.a F) k) = v then 1 else 0) -
    ∑ k : Fin 4, if vertex F (slots (B.b F) k) = v then 1 else 0

/-- Exponent of each facet coupling in the top computed through upper face `i`. -/
def couplingExponent (B : BinomialChoice) (i : Fin 4) (F : Facet) : ℤ :=
  if F.1 = 0 then -rho B (1, i) ⟨11 + F.2.val, by omega⟩
  else if F.2 = i then 1 else 0

/-- Initial-data exponent of the corresponding Laurent-monomial top. -/
def initialExponent (B : BinomialChoice) (i : Fin 4) (j : Fin 11) : ℤ :=
  -rho B (1, i) ⟨j.val, by omega⟩ +
    ∑ ℓ : Fin 4, rho B (1, i) ⟨11 + ℓ.val, by omega⟩ *
      rho B (0, ℓ) ⟨j.val, by omega⟩

/-- Corner-zero coefficient relation comparing two upper-face paths. -/
def cornerRelation (B : BinomialChoice) (i : Fin 4) (p : Coordinate) : ℤ :=
  (couplingExponent B 0 p.1 - couplingExponent B i p.1) *
    ((if p.2 = B.b p.1 then 1 else 0) - if p.2 = B.a p.1 then 1 else 0)

/-- Regular tropical choices with a common top weight and matching initial-data
exponents. Strict inequalities exclude initial forms with three or more terms. -/
def Admissible (B : BinomialChoice) : Prop :=
  (∀ F, (∃ k, slots (B.a F) k = 7) ∧ ¬ ∃ k, slots (B.b F) k = 7) ∧
  (∀ i, initialExponent B i = initialExponent B 0) ∧
  ∃ w : Fin 16 → ℤ, ∀ F,
    (∑ k, w (vertex F (slots (B.a F) k))) =
      (∑ k, w (vertex F (slots (B.b F) k))) ∧
    ∀ m, m ≠ B.a F → m ≠ B.b F →
      (∑ k, w (vertex F (slots (B.a F) k))) < ∑ k, w (vertex F (slots m k))

/-- The integral corner-zero relation lattice. It is deliberately an integer
span: replacing it by its rational span would lose the possible order-two coset.
No Smith-form computation is asserted by this definition. -/
def corner0Lattice : Submodule ℤ (Coordinate → ℤ) :=
  Submodule.span ℤ {r | ∃ B i, Admissible B ∧ r = cornerRelation B i}

end IntegrableSystems.CubeType.O2Face.SBKPGlobalRigidity
