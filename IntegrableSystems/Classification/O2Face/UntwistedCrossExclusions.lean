module

public import IntegrableSystems.Classification.O2Face.UntwistedExclusions
import IntegrableSystems.Classification.O2Face.MiwaBinomialMix
import Mathlib.Tactic

/-!
# Realization of literal untwisted label words

The label predicates and semantic existence predicates are those of
`UntwistedExclusions`. Rational certificates are transported by their Boolean
values, so that their identities remain valid over every characteristic-zero field.

The two realization theorems prove sufficiency, including equal opposite
polynomials for the 39 opposite-equal words. The cardinality corollaries are
therefore lower bounds for the semantic existence predicates.

This module does not establish the Schwarzian, binomial, Miwa, or edge-group
cross-family exclusions. In particular, neither necessity implication of the
proposed unconditional classification is asserted here.

For the affine witnesses, transporting the Boolean values transports all lower
and upper certificate polynomials. Injectivity of the rational coefficient map
preserves the nonzero regularity certificate, while the three cross-polynomial
identities remain zero. The nonlinear mixed witnesses are verified directly on
the principal open set where all eleven initial coordinates are nonzero.
-/

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param
open IntegrableSystems.CubeType.QuarticBinomials
open Untwisted FaceLabel

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem map_homog_aux (Q : (Fin 8 → ℚ) → ℚ) (R : (Fin 8 → K) → K)
    (h : ∀ s, R (boolVec s) = (Q (boolVec s) : K))
    (n d : Fin 8 → MvPolynomial (Fin 11) ℚ) :
    MvPolynomial.map (Rat.castHom K) (homog Q n d) =
      homog R (fun j ↦ MvPolynomial.map (Rat.castHom K) (n j))
        (fun j ↦ MvPolynomial.map (Rat.castHom K) (d j)) := by
  simp [homog, h]

private theorem transfer_genericAgreeS_aux (S : Face8System ℚ) (T : Face8System K)
    (hS : S.MultiAffine) (hT : T.MultiAffine)
    (hL : ∀ l s, T.lower l (boolVec s) = (S.lower l (boolVec s) : K))
    (hU : ∀ i s, T.upper i (boolVec s) = (S.upper i (boolVec s) : K))
    (h : GenericAgreeS S) : GenericAgreeS T := by
  let φ := MvPolynomial.map (Rat.castHom K) (σ := Fin 11)
  have hvec (c : MvPolynomial (Fin 11) ℚ) (l : Fin 4) :
      (fun j ↦ MvPolynomial.map (Rat.castHom K) (lowerVec c l j)) = lowerVec (φ c) l := by
    ext j
    fin_cases l <;> fin_cases j <;> simp [φ, lowerVec]
  have hB (l : Fin 4) : φ (lowerBS S l) = lowerBS T l := by
    change φ (homog (S.lower l) (lowerVec 0 l) 1) = homog (T.lower l) (lowerVec 0 l) 1
    simpa only [hvec, map_zero, map_one, Pi.one_apply, Pi.one_def, φ] using
      map_homog_aux (S.lower l) (T.lower l) (hL l) (lowerVec 0 l) 1
  have hA (l : Fin 4) : φ (lowerAS S l) = lowerAS T l := by
    simp [lowerAS, map_homog_aux _ _ (hL l), hvec, hB, Pi.one_def, φ]
  have hN (c : MvPolynomial (Fin 11) ℚ) (i : Fin 4) :
      (fun j ↦ MvPolynomial.map (Rat.castHom K) (upperNS S c i j)) =
        upperNS T (φ c) i := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [upperNS, ← hB, φ]
  have hD (c : MvPolynomial (Fin 11) ℚ) (i : Fin 4) :
      (fun j ↦ MvPolynomial.map (Rat.castHom K) (upperDS S c i j)) =
        upperDS T (φ c) i := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [upperDS, ← hA, φ]
  have huB (i : Fin 4) : φ (upperBS S i) = upperBS T i := by
    simpa only [upperBS, hN, hD, map_zero, map_one, φ] using
      map_homog_aux (S.upper i) (T.upper i) (hU i) (upperNS S 0 i) (upperDS S 1 i)
  have huA (i : Fin 4) : φ (upperAS S i) = upperAS T i := by
    simpa only [upperAS, hN, hD, map_zero, map_one, φ] using
      map_homog_aux (S.upper i) (T.upper i) (hU i) (upperNS S 1 i) (upperDS S 0 i)
  have hG : φ (regPolyS S) = regPolyS T := by
    simp only [regPolyS, map_mul, map_prod, hA, huA]
  have hC (i j : Fin 4) : φ (crossPolyS S i j) = crossPolyS T i j := by
    simp only [crossPolyS, map_sub, map_mul, huA, huB]
  obtain ⟨hg, h1, h2, h3⟩ := (genericAgreeS_iff hS).mp h
  apply (genericAgreeS_iff hT).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hG]
    exact (MvPolynomial.map_injective (Rat.castHom K) (Rat.castHom K).injective).ne
      hg |>.trans_eq (map_zero φ)
  · rw [← hC, h1, map_zero]
  · rw [← hC, h2, map_zero]
  · rw [← hC, h3, map_zero]

private def affineValid (l : FaceLabel) (p q r c : ℚ) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
    ((l = A ∧ c = 0) ∨ (l = T ∧ c = 1 ∧ (1 + p) * (1 + q) * (1 + r) = 0))

private instance (l : FaceLabel) (p q r c : ℚ) : Decidable (affineValid l p q r c) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem affine_normalForm_aux {l : FaceLabel} {p q r c : ℚ}
    (h : affineValid l p q r c) :
    NormalForm l (AffEdgeLaw.aff (p : K) (q : K) (r : K) (c : K)) := by
  obtain ⟨hp, hq, hr, h | h⟩ := h
  · obtain ⟨rfl, rfl⟩ := h
    simpa only [AffEdgeLaw.aff, Rat.cast_zero] using
      (NormalForm.affine (p : K) (q : K) (r : K) (by exact_mod_cast hp)
        (by exact_mod_cast hq) (by exact_mod_cast hr))
  · obtain ⟨rfl, rfl, he⟩ := h
    simpa only [AffEdgeLaw.aff, Rat.cast_one] using
      (NormalForm.essential (p : K) (q : K) (r : K) (by exact_mod_cast hp)
        (by exact_mod_cast hq) (by exact_mod_cast hr) (by exact_mod_cast he))

private def affineFaceK (w : AffineEightFace.Word) (f : AffineEightFace.Facet)
    (t : Fin 3 → Fin 4) : (Fin 8 → K) → K :=
  let m := AffineEightFace.witnessWeights w f
  AffEdgeLaw.aff (m (t 0) : K) (m (t 1) : K) (m (t 2) : K)
    (AffineEightFace.constant w f : K)

private def affineSystemK (w : AffineEightFace.Word) : Face8System K where
  lower l := affineFaceK w (oppFace l, false) (lowerTriple l)
  upper i := affineFaceK w (i, true) (upperTriple i)

private theorem affine_rule_eq_aux (w : AffineEightFace.Word)
    (f : AffineEightFace.Facet) (t : Fin 3 → Fin 4) :
    AffineEightFace.affineRule (AffineEightFace.localWeights w f t)
      (AffineEightFace.constant w f) = affineFaceK (K := ℚ) w f t := by
  ext z
  simp [AffineEightFace.affineRule, AffineEightFace.localWeights, affineFaceK,
    AffEdgeLaw.aff, evalP, u0AffPoly, Fin.sum_univ_eight]

private theorem affine_cast_bool_aux (p q r c : ℚ) (s : Finset (Fin 8)) :
    AffEdgeLaw.aff (p : K) (q : K) (r : K) (c : K) (boolVec s) =
      (AffEdgeLaw.aff (K := ℚ) p q r c (boolVec s) : K) := by
  have hv (j : Fin 8) : ((boolVec s j : ℚ) : K) = boolVec s j := by
    by_cases h : j ∈ s <;> simp [boolVec, h]
  simp only [AffEdgeLaw.aff, evalP, u0AffPoly, map_add, map_mul, eval_C, eval_X,
    Rat.cast_add, Rat.cast_mul, Rat.cast_one, hv]

private def affineFaceValid (w : AffineEightFace.Word) (n : Fin 4) (b : Bool) : Prop :=
  let f : AffineEightFace.Facet := (n, b)
  let t := if b then upperTriple n else lowerTriple (oppFace n)
  let m := AffineEightFace.witnessWeights w f
  affineValid (if b then (affinePair (w n)).2 else (affinePair (w n)).1)
    (m (t 0)) (m (t 1)) (m (t 2)) (AffineEightFace.constant w f)

private instance (w : AffineEightFace.Word) (n : Fin 4) (b : Bool) :
    Decidable (affineFaceValid w n b) := inferInstanceAs (Decidable (affineValid _ _ _ _ _))

private theorem affine_valid_aux : ∀ w : AffineEightFace.Word,
    AffineEightFace.Permitted w → ∀ n b, affineFaceValid w n b := by
  decide +kernel

private theorem opp_opp_aux (n : Fin 4) : oppFace (oppFace n) = n := by
  fin_cases n <;> rfl

private theorem affine_labels_aux {w : AffineEightFace.Word}
    (hw : AffineEightFace.Permitted w) : HasLabels (affineWord w) (affineSystemK (K := K) w) := by
  constructor
  · intro n
    simpa [affineWord, affineSystemK, opp_opp_aux, affineFaceK] using
      (affine_normalForm_aux (K := K) (affine_valid_aux w hw n false))
  · intro n
    simpa [affineWord, affineSystemK, affineFaceK] using
      (affine_normalForm_aux (K := K) (affine_valid_aux w hw n true))

private theorem affine_generic_aux {w : AffineEightFace.Word}
    (hw : AffineEightFace.Permitted w) : GenericAgreeS (affineSystemK (K := K) w) := by
  have hl := affine_labels_aux (K := K) hw
  have he : AffineEightFace.affineSystem w = affineSystemK (K := ℚ) w := by
    apply congrArg₂ FaceSystem.mk <;> funext i <;> apply affine_rule_eq_aux
  apply transfer_genericAgreeS_aux _ _ ?_ hl.multiAffine ?_ ?_
    (AffineEightFace.affine_pattern_genericAgreeS hw)
  · rw [he]
    exact (affine_labels_aux (K := ℚ) hw).multiAffine
  · intro l s
    rw [he]
    simpa only [affineSystemK, affineFaceK, Rat.cast_id] using
      (affine_cast_bool_aux (K := K)
        (AffineEightFace.witnessWeights w (oppFace l, false) (lowerTriple l 0))
        (AffineEightFace.witnessWeights w (oppFace l, false) (lowerTriple l 1))
        (AffineEightFace.witnessWeights w (oppFace l, false) (lowerTriple l 2))
        (AffineEightFace.constant w (oppFace l, false)) s)
  · intro i s
    rw [he]
    simpa only [affineSystemK, affineFaceK, Rat.cast_id] using
      (affine_cast_bool_aux (K := K)
        (AffineEightFace.witnessWeights w (i, true) (upperTriple i 0))
        (AffineEightFace.witnessWeights w (i, true) (upperTriple i 1))
        (AffineEightFace.witnessWeights w (i, true) (upperTriple i 2))
        (AffineEightFace.constant w (i, true)) s)

private theorem affine_realization_aux {w : AffineEightFace.Word}
    (hw : AffineEightFace.Permitted w) : AdmitsEightFace K (affineWord w) :=
  ⟨affineSystemK w, affine_labels_aux hw, affine_generic_aux hw⟩

private def mixedSystemK (ρ : Bool) (k : Fin 6) : Face8System K :=
  let P : K := if k.val < 4 then -1 else -2
  let d : K := if k.val < 2 then 0 else 1
  let c : K := if k.val < 4 then 0 else 1
  let e : K := if k.val % 2 = 0 then 0 else 1
  AffEdgeLaw.coupled ρ P P (-1) d (-1) c c e e

private theorem mixed_generic_aux (ρ : Bool) (k : Fin 6) :
    GenericAgreeS (mixedSystemK (K := K) ρ k) := by
  dsimp only [mixedSystemK]
  fin_cases k <;> apply AffEdgeLaw.affEdge_consistent_of_coupling ρ <;>
    norm_num [AffEdgeLaw.Coupling]

private theorem mixed_opposite_aux (ρ : Bool) (k : Fin 6) :
    AdmitsOppositeEqual K (affEdgeWord (AffEdgeLaw.mixedWord ρ k)) := by
  have he : face4System (mixedSystemK (K := K) ρ k).lower = mixedSystemK ρ k := by
    apply congrArg₂ FaceSystem.mk rfl
    funext n
    cases ρ <;> fin_cases n <;> rfl
  refine ⟨(mixedSystemK ρ k).lower, ?_, he ▸ mixed_generic_aux ρ k⟩
  cases ρ <;> fin_cases k <;> intro n <;> fin_cases n <;>
    dsimp [mixedSystemK, affEdgeWord, ofAffEdge, AffEdgeLaw.mixedWord,
      AffEdgeLaw.mixedBase, AffEdgeLaw.coupled, oppFace, AffEdgeLaw.aff, AffEdgeLaw.edge] <;>
    first | apply NormalForm.affine | apply NormalForm.essential |
      apply NormalForm.edge | exact NormalForm.exceptional
  all_goals norm_num

omit [CharZero K] in
private theorem pure_edge_opposite_aux (a b : Bool) :
    AdmitsOppositeEqual K (affEdgeWord (AffEdgeLaw.pureWord a b)) := by
  refine ⟨![AffEdgeLaw.edge (-1) (if b then 1 else 0),
    AffEdgeLaw.edge (-1) (if b then 1 else 0),
    AffEdgeLaw.edge (-1) (if a then 1 else 0),
    AffEdgeLaw.edge (-1) (if a then 1 else 0)], ?_,
    edgeQuad4_exc_genericAgreeS (if b then 1 else 0) (if a then 1 else 0)⟩
  cases a <;> cases b <;> intro n <;> fin_cases n <;>
    dsimp [affEdgeWord, ofAffEdge, AffEdgeLaw.pureWord, oppFace, AffEdgeLaw.edge] <;>
    first | exact NormalForm.exceptional | exact NormalForm.edge (-1) (neg_ne_zero.mpr one_ne_zero)

omit [CharZero K] in
private theorem miwa_opposite_aux : AdmitsOppositeEqual K (fun _ ↦ M) := by
  refine ⟨fun _ ↦ miwa 1 1 (-1) 1,
    fun _ ↦ NormalForm.miwa 1 1 one_ne_zero one_ne_zero, ?_⟩
  simpa only [face4System, miwa8FaceSystem] using
    (miwa8FaceSystem_genericAgreeS_of_eqs (K := K)
      (aL := fun _ ↦ 1) (bL := fun _ ↦ -1) (cL := fun _ ↦ 1)
      (aU := fun _ ↦ 1) (bU := fun _ ↦ -1) (cU := fun _ ↦ 1)
      (by norm_num [Miwa21Eqs]))

private theorem binomial_opposite_aux : AdmitsOppositeEqual K (fun _ ↦ B) := by
  refine ⟨fun _ ↦ evalP (binomialPoly 15 1),
    fun _ ↦ NormalForm.binomial 15 1 (by decide) one_ne_zero, ?_⟩
  simpa only [face4System, binom8SameSystem] using
    ((binom8Same_genericAgreeS_iff (K := K) (i := 15) (by decide)
      (κL := fun _ ↦ 1) (κU := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      (fun _ ↦ one_ne_zero)).mpr (by norm_num [Binom8Cocycle]))

private theorem schwarzian_opposite_aux : AdmitsOppositeEqual K (fun _ ↦ S) := by
  refine ⟨fun _ ↦ schwarzianBKP, fun _ ↦ NormalForm.schwarzian, ?_⟩
  rw [face4System_const]
  exact (genericAgreeS_const_iff _).mpr Symmetry.genericAgree_schwarzianBKP

private def binomialRule : (Fin 8 → K) → K := evalP (binomialPoly 15 1)

omit [CharZero K] in
private theorem binomial_eval_aux (f : Fin 8 → K) :
    binomialRule f = f 1 * f 2 * f 3 * f 7 - f 0 * f 4 * f 5 * f 6 := by
  simp [binomialRule, evalP, binomialPoly, QuarticBinomials.support,
    QuarticBinomials.complement]
  ring

omit [CharZero K] in
private theorem binomial_slope_aux (f : Fin 8 → K) :
    slope binomialRule f = f 1 * f 2 * f 3 := by
  simp [slope, binomial_eval_aux, update]

omit [CharZero K] in
private theorem binomial_solve_aux (f : Fin 8 → K) :
    solve binomialRule f = f 0 * f 4 * f 5 * f 6 / (f 1 * f 2 * f 3) := by
  simp [solve, binomial_slope_aux, binomial_eval_aux, update]

private def miwaBinomialRules (j : Fin 4) (l : Fin 4) : (Fin 8 → K) → K :=
  if oppFace l = j then miwa 1 1 (-1) 1 else binomialRule

omit [CharZero K] in
private theorem miwa_binomial_generic_aux (j : Fin 4) :
    GenericAgreeS (face4System (miwaBinomialRules (K := K) j)) := by
  refine ⟨∏ k : Fin 11, MvPolynomial.X k,
    Finset.prod_ne_zero_iff.mpr (fun k _ ↦ X_ne_zero k), ?_⟩
  intro z hz
  have hv : ∀ k, z k ≠ 0 := by
    rw [map_prod] at hz
    intro k
    simpa only [eval_X] using Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ k)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro l
    fin_cases j <;> fin_cases l <;>
      simp [face4System, miwaBinomialRules, Initial.lowerFace, Initial.faceLower₁₂₃,
        Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄,
        miwa_slope, binomial_slope_aux, initialOfCoords, face, oppFace, hv]
  · intro i
    fin_cases j <;> fin_cases i <;>
      simp [face4System, miwaBinomialRules, Initial.upperFaceS,
        miwa_slope, binomial_slope_aux, initialOfCoords, face, oppFace, hv]
  · refine ⟨?_, ?_, ?_⟩ <;> fin_cases j <;>
      simp [Initial.topS, Initial.upperFaceS, Initial.lowerSolveS, Initial.lowerFace,
        Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face4System, miwaBinomialRules, miwa_solve,
        binomial_solve_aux, initialOfCoords, face, oppFace] <;> field_simp [hv]

omit [CharZero K] in
private theorem miwa_binomial_opposite_aux (j : Fin 4) :
    AdmitsOppositeEqual K (miwaBinomialWord j) := by
  refine ⟨miwaBinomialRules j, ?_, miwa_binomial_generic_aux j⟩
  intro n
  simp only [miwaBinomialRules, opp_opp_aux, miwaBinomialWord]
  split_ifs
  · exact NormalForm.miwa 1 1 one_ne_zero one_ne_zero
  · exact NormalForm.binomial 15 1 (by decide) one_ne_zero

private theorem lower_upper_triple_aux (n : Fin 4) :
    lowerTriple (oppFace n) = upperTriple n := by
  fin_cases n <;> rfl

private theorem affine_opposite_aux (v : Fin 4 → Bool) :
    AdmitsOppositeEqual K (fun i ↦ if v i then T else A) := by
  let w : AffineEightFace.Word := fun i ↦ if v i then 3 else 0
  have hw : AffineEightFace.Permitted w := by
    have h : ∀ v : Fin 4 → Bool,
        AffineEightFace.Permitted (fun i ↦ if v i then 3 else 0) := by decide
    exact h v
  have hc (n : Fin 4) :
      AffineEightFace.constant w (n, false) = AffineEightFace.constant w (n, true) := by
    cases h : v n <;> simp [AffineEightFace.constant, w, h]
  have he : face4System (affineSystemK (K := K) w).lower = affineSystemK w := by
    apply congrArg₂ FaceSystem.mk rfl
    funext n
    simp only [affineSystemK, affineFaceK, opp_opp_aux, lower_upper_triple_aux,
      AffineEightFace.witnessWeights, hc]
  refine ⟨(affineSystemK w).lower, ?_, he ▸ affine_generic_aux hw⟩
  intro n
  have hn := (affine_labels_aux (K := K) hw).1 n
  cases h : v n <;> simpa [affineWord, affinePair, w, h] using hn

/-- Every word in the 165-word census has a correctly labelled generically agreeing system. -/
public theorem allowedEightFace_admits {w : Fin 4 → FaceLabel × FaceLabel}
    (hw : AllowedEightFace w) : AdmitsEightFace K w := by
  rcases (allowed_eightFace_iff w).mp hw with
    ⟨a, ha, rfl⟩ | ⟨⟨a, b⟩, rfl⟩ | ⟨⟨ρ, k⟩, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl | rfl
  · exact affine_realization_aux ha
  · exact admitsEightFace_of_oppositeEqual (pure_edge_opposite_aux a b)
  · exact admitsEightFace_of_oppositeEqual (mixed_opposite_aux ρ k)
  · exact admitsEightFace_of_oppositeEqual (miwa_binomial_opposite_aux j)
  · exact admitsEightFace_of_oppositeEqual miwa_opposite_aux
  · exact admitsEightFace_of_oppositeEqual binomial_opposite_aux
  · exact admitsEightFace_of_oppositeEqual schwarzian_opposite_aux

/-- Every word in the 39-word census admits equal opposite polynomials. -/
public theorem allowedOppositeEqual_admits {w : Fin 4 → FaceLabel}
    (hw : AllowedOppositeEqual w) : AdmitsOppositeEqual K w := by
  simp only [AllowedOppositeEqual, oppositeWords, affineOppositeWords, otherWords,
    pureEdgeWords, mixedWords, nonlinearWords, mem_union, mem_image, mem_univ,
    true_and, mem_insert, mem_singleton, or_assoc] at hw
  rcases hw with ⟨v, rfl⟩ | ⟨⟨a, b⟩, rfl⟩ | ⟨⟨ρ, k⟩, rfl⟩ |
    ⟨j, rfl⟩ | rfl | rfl | rfl
  · exact affine_opposite_aux v
  · exact pure_edge_opposite_aux a b
  · exact mixed_opposite_aux ρ k
  · exact miwa_binomial_opposite_aux j
  · exact miwa_opposite_aux
  · exact binomial_opposite_aux
  · exact schwarzian_opposite_aux

/-- The semantic eight-face existence predicate contains at least the 165 census words. -/
public theorem admitsEightFace_card_lower_bound :
    165 ≤ Nat.card {w : Fin 4 → FaceLabel × FaceLabel // AdmitsEightFace K w} := by
  have hc : Nat.card {w : Fin 4 → FaceLabel × FaceLabel // AllowedEightFace w} = 165 := by
    rw [Nat.card_eq_fintype_card, allowed_eightFace_card]
  rw [← hc]
  exact Nat.card_le_card_of_injective
    (fun w : {w : Fin 4 → FaceLabel × FaceLabel // AllowedEightFace w} ↦
      (⟨w.val, allowedEightFace_admits w.property⟩ :
        {w : Fin 4 → FaceLabel × FaceLabel // AdmitsEightFace K w}))
    (fun _ _ h ↦ Subtype.ext (congrArg
      (fun w : {w : Fin 4 → FaceLabel × FaceLabel // AdmitsEightFace K w} ↦ w.val) h))

/-- The semantic opposite-equal existence predicate contains at least the 39 census words. -/
public theorem admitsOppositeEqual_card_lower_bound :
    39 ≤ Nat.card {w : Fin 4 → FaceLabel // AdmitsOppositeEqual K w} := by
  have hc : Nat.card {w : Fin 4 → FaceLabel // AllowedOppositeEqual w} = 39 := by
    rw [Nat.card_eq_fintype_card, allowed_oppositeEqual_card]
  rw [← hc]
  exact Nat.card_le_card_of_injective
    (fun w : {w : Fin 4 → FaceLabel // AllowedOppositeEqual w} ↦
      (⟨w.val, allowedOppositeEqual_admits w.property⟩ :
        {w : Fin 4 → FaceLabel // AdmitsOppositeEqual K w}))
    (fun _ _ h ↦ Subtype.ext (congrArg
      (fun w : {w : Fin 4 → FaceLabel // AdmitsOppositeEqual K w} ↦ w.val) h))

end

end IntegrableSystems.CubeType.O2Face
