module

public import IntegrableSystems.Classification.CubeTypeHomRedMonomialClosure
public import IntegrableSystems.Classification.CubeTypeHomRedFactor

/-!
# A mixed-degree content sector with no homogeneous representative

The shifted factor at slot `1`, the vertex factor at `7`, and the unused odd slot `2`
give three distinct projective roots for the same parity matrix. They cannot all become
homogeneous affine factors. This obstructs even the larger `ParOrbit`, and hence the
original declared relation, without a proposed classification of mixed-degree rules.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedVertexObstruction

open Function Finset MvPolynomial
open HomRedFactor HomRedMonomialClosure

noncomputable section

variable {K : Type*} [Field K]

/-- Shifted lower-vertex content with an arbitrary additional content polynomial. -/
def mixedVertex (B : MvPolynomial (Fin 8) K) (t : K) : MvPolynomial (Fin 8) K :=
  B * (X 1 + C t) * X 7

private theorem degreeOf_affine (v s : Fin 8) (a b : K) :
    (C a * X s + C b : MvPolynomial (Fin 8) K).degreeOf v ≤ if s = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v a).trans ?_
  rw [degreeOf_X]
  by_cases h : v = s
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem vars_affine_subset (s : Fin 8) (a b : K) :
    (C a * X s + C b : MvPolynomial (Fin 8) K).vars ⊆ {s} := by
  intro v hv
  by_contra hvs
  have hne : s ≠ v := fun h ↦ hvs (by simp [h])
  have hd := degreeOf_affine (K := K) v s a b
  simp only [hne, ↓reduceIte] at hd
  exact (mem_vars_iff_degreeOf_ne_zero.mp hv) (Nat.eq_zero_of_le_zero hd)

private theorem not_mem_vars_mul {A B : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hA : s ∉ A.vars) (hB : s ∉ B.vars) : s ∉ (A * B).vars := by
  intro hs
  have hA0 : A.degreeOf s = 0 := by simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hA
  have hB0 : B.degreeOf s = 0 := by simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hB
  have hd := degreeOf_mul_le s A B
  rw [hA0, hB0, zero_add] at hd
  exact (mem_vars_iff_degreeOf_ne_zero.mp hs) (Nat.eq_zero_of_le_zero hd)

private theorem not_mem_vars_shift {s u : Fin 8} (hs : u ≠ s) (t : K) :
    u ∉ (X s + C t : MvPolynomial (Fin 8) K).vars := by
  have hvars : (X s + C t : MvPolynomial (Fin 8) K).vars ⊆ {s} := by
    simpa using vars_affine_subset (K := K) s 1 t
  exact fun h ↦ hs (mem_singleton.mp (hvars h))

private theorem polyMA_shift (s : Fin 8) (t : K) : PolyMA (X s + C t : MvPolynomial (Fin 8) K) := by
  intro v
  simpa using (degreeOf_affine (K := K) v s 1 t).trans (by split_ifs <;> omega)

private theorem polyMA_product {B : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hB : PolyMA B) (hs : s ∉ B.vars) (h7 : (7 : Fin 8) ∉ B.vars) (hs7 : s ≠ 7) (t : K) :
    PolyMA (B * (X s + C t) * X 7) := by
  have hA := polyMA_mul_of_disjoint hB (polyMA_shift s t) (Subset.refl _)
    (show (X s + C t : MvPolynomial (Fin 8) K).vars ⊆ {s} by
      simpa using vars_affine_subset (K := K) s 1 t)
    (by simpa only [disjoint_singleton_right] using hs)
  have hA7 := not_mem_vars_mul h7 (not_mem_vars_shift hs7.symm t)
  exact polyMA_mul_of_disjoint (V := {7}) hA (fun v ↦ by simp [degreeOf_X]; split_ifs <;> omega)
    (Subset.refl _) (by simp) (by simpa only [disjoint_singleton_right] using hA7)

private theorem facePull_affine (s : Fin 8) (a b : K) (μ : Fin 8 → K × K × K × K) :
    facePull {s} μ (C a * X s + C b) =
      C (a * (μ s).1 + b * (μ s).2.2.1) * X s + C (a * (μ s).2.1 + b * (μ s).2.2.2) := by
  have hpow : ({s} : Finset (Fin 8)).powerset = {∅, {s}} := Finset.val_inj.mp rfl
  have he : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
    ext v; simp [Multiaffine.squarefreeExponent_apply]
  have hs : Multiaffine.squarefreeExponent ({s} : Finset (Fin 8)) = Finsupp.single s 1 := by
    ext v
    simp [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply, eq_comm]
  have hn : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single s 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have h1 : (C a * X s + C b : MvPolynomial (Fin 8) K).coeff (Finsupp.single s 1) = a := by
    simp [MvPolynomial.coeff_C, hn]
  have h0 : (C a * X s + C b : MvPolynomial (Fin 8) K).coeff 0 = b := by simp
  rw [facePull, hpow, sum_insert (by simp), sum_singleton, he, hs, h1, h0,
    sdiff_empty, sdiff_self]
  simp only [bot_eq_empty, prod_empty, prod_singleton, mul_one, map_add, map_mul]
  ring

private theorem affine_dvd_cubePull {P A : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP0 : P ≠ 0) {s : Fin 8} {a b : K} (hA : s ∉ A.vars)
    (he : P = (C a * X s + C b) * A) (μ : Fin 8 → K × K × K × K) :
    (C (a * (μ s).1 + b * (μ s).2.2.1) * X s + C (a * (μ s).2.1 + b * (μ s).2.2.2)) ∣
      cubePull P μ := by
  subst P
  obtain ⟨hL0, hA0⟩ := mul_ne_zero_iff.mp hP0
  have hAMA : PolyMA A := fun v ↦ by
    have hd := hP v
    rw [degreeOf_mul_eq hL0 hA0] at hd
    omega
  have hLMA : PolyMA (C a * X s + C b : MvPolynomial (Fin 8) K) := fun v ↦
    (degreeOf_affine v s a b).trans (by split_ifs <;> omega)
  have hAU : A.vars ⊆ {s}ᶜ := fun v hv ↦ mem_compl.mpr fun hs ↦
    hA (mem_singleton.mp hs ▸ hv)
  rw [cubePull_mul_of_disjoint hLMA hAMA (vars_affine_subset s a b) hAU
    disjoint_compl_right, union_compl, compl_univ, prod_empty, mul_one, facePull_affine]
  exact dvd_mul_right _ _

private theorem homogeneous_affine {s : Fin 8} {a b : K} {m : ℕ}
    (hh : (C a * X s + C b : MvPolynomial (Fin 8) K).IsHomogeneous m) : a = 0 ∨ b = 0 := by
  by_contra h
  obtain ⟨ha, hb⟩ := not_or.mp h
  have h0 : (C a * X s + C b : MvPolynomial (Fin 8) K).coeff 0 ≠ 0 := by simpa using hb
  have hs : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single s 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have h1 : (C a * X s + C b : MvPolynomial (Fin 8) K).coeff (Finsupp.single s 1) ≠ 0 := by
    simpa [hs] using ha
  have hm0 := hh h0
  have hm1 := hh h1
  simp [Finsupp.weight_apply] at hm0 hm1
  omega

private theorem affine_pure_of_dvd {P : MvPolynomial (Fin 8) K} (h0 : P ≠ 0)
    {m : ℕ} (hh : P.IsHomogeneous m) {s : Fin 8} {a b : K}
    (hd : (C a * X s + C b) ∣ P) : a = 0 ∨ b = 0 := by
  obtain ⟨G, rfl⟩ := hd
  obtain ⟨hF, hG⟩ := mul_ne_zero_iff.mp h0
  obtain ⟨i, _, _, hi, _⟩ := isHomogeneous_of_mul hF hG hh
  exact homogeneous_affine hi

private theorem shift_ne_zero (s : Fin 8) (t : K) :
    (X s + C t : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro hz
  have hn : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single s 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hc := congrArg (fun P : MvPolynomial (Fin 8) K ↦ P.coeff (Finsupp.single s 1)) hz
  simp [MvPolynomial.coeff_C, hn] at hc

private theorem not_homogeneous_pull {B : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hs : s = 1 ∨ s = 3) (hB : PolyMA B) (hB0 : B ≠ 0)
    (hBs : s ∉ B.vars) (hB2 : (2 : Fin 8) ∉ B.vars) (hB7 : (7 : Fin 8) ∉ B.vars)
    {t : K} (ht : t ≠ 0) (E O : K × K × K × K) (hO : gdet O ≠ 0) (κ : K)
    (h0 : C κ * cubePull (B * (X s + C t) * X 7) (parMu E O) ≠ 0) {m : ℕ} :
    ¬ (C κ * cubePull (B * (X s + C t) * X 7) (parMu E O)).IsHomogeneous m := by
  intro hh
  have hs7 : s ≠ 7 := by rcases hs with rfl | rfl <;> decide
  have h2s : (2 : Fin 8) ≠ s := by rcases hs with rfl | rfl <;> decide
  have hμs : parMu E O s = O := by rcases hs with rfl | rfl <;> rfl
  have hμ7 : parMu E O 7 = O := rfl
  have hμ2 : parMu E O 2 = O := rfl
  have hP := polyMA_product hB hBs hB7 hs7 t
  have hP0 : B * (X s + C t) * X 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB0 (shift_ne_zero s t)) (X_ne_zero 7)
  have hA7 := not_mem_vars_mul hB7 (not_mem_vars_shift hs7.symm t)
  have hAs := not_mem_vars_mul hBs (show s ∉ (X 7 : MvPolynomial (Fin 8) K).vars by simp [hs7])
  have hA2 : (2 : Fin 8) ∉ (B * (X s + C t) * X 7).vars :=
    not_mem_vars_mul (not_mem_vars_mul hB2 (not_mem_vars_shift h2s t)) (by simp)
  have d7 := affine_dvd_cubePull hP hP0 (a := 1) (b := 0) hA7
    (show B * (X s + C t) * X 7 = (C 1 * X 7 + C 0) * (B * (X s + C t)) by simp; ring)
    (parMu E O)
  have ds := affine_dvd_cubePull hP hP0 (a := 1) (b := t) hAs
    (show B * (X s + C t) * X 7 = (C 1 * X s + C t) * (B * X 7) by simp; ring)
    (parMu E O)
  have d2 := affine_dvd_cubePull hP hP0 (a := 0) (b := 1) hA2
    (show B * (X s + C t) * X 7 =
      (C 0 * X 2 + C 1) * (B * (X s + C t) * X 7) by simp) (parMu E O)
  have hN : O.1 = 0 ∨ O.2.1 = 0 := by
    simpa only [hμ7, one_mul, zero_mul, add_zero] using
      affine_pure_of_dvd h0 hh (dvd_mul_of_dvd_right d7 (C κ))
  have hD : O.2.2.1 = 0 ∨ O.2.2.2 = 0 := by
    simpa only [hμ2, one_mul, zero_mul, zero_add] using
      affine_pure_of_dvd h0 hh (dvd_mul_of_dvd_right d2 (C κ))
  have hT : O.1 + t * O.2.2.1 = 0 ∨ O.2.1 + t * O.2.2.2 = 0 := by
    simpa only [hμs, one_mul] using
      affine_pure_of_dvd h0 hh (dvd_mul_of_dvd_right ds (C κ))
  obtain ⟨α, β, γ, δ⟩ := O
  rcases hN with hα | hβ <;> rcases hD with hγ | hδ <;> rcases hT with h1 | h2 <;>
    simp_all [gdet, mul_eq_zero]

private theorem not_mem_vars_rho {B : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hB : s ∉ B.vars) : Symmetry.gen 2 s ∉ (rename (Symmetry.gen 2) B).vars := by
  intro hv
  obtain ⟨u, hu, he⟩ := mem_vars_rename _ _ hv
  exact hB ((Symmetry.gen 2).injective he ▸ hu)

/-- The arbitrary content extension is multiaffine when its content omits the two active
factor slots. The unused-slot premise belongs only to the obstruction theorem below. -/
theorem polyMA_mixedVertex {B : MvPolynomial (Fin 8) K} (hB : PolyMA B)
    (hB1 : (1 : Fin 8) ∉ B.vars) (hB7 : (7 : Fin 8) ∉ B.vars) (t : K) :
    PolyMA (mixedVertex B t) := polyMA_product hB hB1 hB7 (by decide) t

/-- Three distinct roots in the same parity obstruct every nonzero homogeneous target even
under the larger parity-wise projective orbit. The arbitrary content is nonzero and omits
the shifted slot `1`, the unused odd slot `2`, and the vertex `7`. No GA or field closure is
assumed; the reflection alternative is retained explicitly in the proof. -/
theorem not_parOrbit_mixedVertex_homogeneous {B R : MvPolynomial (Fin 8) K}
    (hB : PolyMA B) (hB0 : B ≠ 0) (hB1 : (1 : Fin 8) ∉ B.vars)
    (hB2 : (2 : Fin 8) ∉ B.vars) (hB7 : (7 : Fin 8) ∉ B.vars) {t : K} (ht : t ≠ 0)
    (hR0 : R ≠ 0) {m : ℕ} (hh : R.IsHomogeneous m) : ¬ ParOrbit (mixedVertex B t) R := by
  rintro ⟨κ, _, e, E, O, _, hO, he⟩
  cases e
  · simp only [Bool.cond_false, mixedVertex] at he
    exact not_homogeneous_pull (Or.inl rfl) hB hB0 hB1 hB2 hB7 ht E O hO κ
      (he ▸ hR0) (he ▸ hh)
  · have hrename : rename (Symmetry.gen 2) (mixedVertex B t) =
        rename (Symmetry.gen 2) B * (X 3 + C t) * X 7 := by
      simp [mixedVertex, map_mul, map_add]
      rfl
    simp only [Bool.cond_true, hrename] at he
    have hB' : PolyMA (rename (Symmetry.gen 2) B) := polyMA_rename_gen_two hB
    have hB0' : rename (Symmetry.gen 2) B ≠ 0 := by
      intro hz
      apply hB0
      apply rename_injective (Symmetry.gen 2) (Symmetry.gen 2).injective
      simpa using hz
    have hB3' : (3 : Fin 8) ∉ (rename (Symmetry.gen 2) B).vars := not_mem_vars_rho hB1
    have hB2' : (2 : Fin 8) ∉ (rename (Symmetry.gen 2) B).vars := not_mem_vars_rho hB2
    have hB7' : (7 : Fin 8) ∉ (rename (Symmetry.gen 2) B).vars := not_mem_vars_rho hB7
    exact not_homogeneous_pull (Or.inr rfl) hB' hB0' hB3' hB2' hB7' ht E O hO κ
      (he ▸ hR0) (he ▸ hh)

/-- Original generic agreement for the base rule `(X 1 + t) * X 7`, for every parameter
over an infinite field. Its base-face content is the nonzero polynomial `X 1 + t`. -/
theorem genericAgree_mixedVertex_one [Infinite K] (t : K) :
    GenericAgree (evalP (mixedVertex 1 t : MvPolynomial (Fin 8) K)) := by
  have h7 := not_mem_vars_shift (s := 1) (u := 7) (by decide) t
  simp only [mixedVertex, one_mul]
  rw [genericAgree_mul_X_seven_iff h7 (polyMA_shift 1 t)]
  simp only [baseFace, map_add, aeval_X, aeval_C, algebraMap_eq]
  exact shift_ne_zero 1 t

private theorem ne_zero_of_parOrbit {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP0 : P ≠ 0) (h : ParOrbit P R) : R ≠ 0 := by
  intro hz
  obtain ⟨κ, _, e, E, O, _, _, he⟩ := parOrbit_symm hP h
  exact hP0 (by simpa [hz, cubePull] using he)

/-- Arbitrary nonzero content in this mixed sector cannot reach any homogeneous polynomial
under the original declared relation. Target multiaffinity and nonzero status are derived
from the relation itself; neither source nor target generic agreement is assumed. -/
theorem not_u0DeclEquiv_mixedVertex_homogeneous [Infinite K]
    {B R : MvPolynomial (Fin 8) K} (hB : PolyMA B) (hB0 : B ≠ 0) (hB1 : (1 : Fin 8) ∉ B.vars)
    (hB2 : (2 : Fin 8) ∉ B.vars) (hB7 : (7 : Fin 8) ∉ B.vars) {t : K} (ht : t ≠ 0)
    {m : ℕ} (hh : R.IsHomogeneous m) :
    ¬ U0DeclEquiv (evalP (mixedVertex B t)) (evalP R) := by
  intro h
  have hP := polyMA_mixedVertex hB hB1 hB7 t
  have hR := polyMA_of_u0DeclEquiv hP h
  have hp := parOrbit_of_u0DeclEquiv hP hR h
  have hP0 : mixedVertex B t ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB0 (shift_ne_zero 1 t)) (X_ne_zero 7)
  exact not_parOrbit_mixedVertex_homogeneous hB hB0 hB1 hB2 hB7 ht
    (ne_zero_of_parOrbit hP hP0 hp) hh hp

/-- A concrete multiaffine generically agreeing mixed-degree family has no homogeneous
declared representative, in any degree. Thus a universal homogeneous-representative
reduction for the arbitrary-input O2 problem is false, even in this small vertex sector. -/
theorem not_u0DeclEquiv_mixedVertex_one_homogeneous [Infinite K] {t : K} (ht : t ≠ 0)
    {R : MvPolynomial (Fin 8) K} {m : ℕ} (hh : R.IsHomogeneous m) :
    ¬ U0DeclEquiv (evalP (mixedVertex 1 t : MvPolynomial (Fin 8) K)) (evalP R) :=
  not_u0DeclEquiv_mixedVertex_homogeneous (by simp [PolyMA]) one_ne_zero
    (by simp) (by simp) (by simp) ht hh

/-- At the excluded parameter `t = 0`, the base rule is the homogeneous generically agreeing
vertex monomial `X 1 * X 7`. This positive control shows why the nonzero-shift guard matters. -/
theorem zero_parameter_control [Infinite K] :
    (mixedVertex 1 (0 : K)).IsHomogeneous 2 ∧
      GenericAgree (evalP (mixedVertex 1 (0 : K))) := by
  constructor
  · simpa only [mixedVertex, C_0, add_zero, one_mul] using
      (isHomogeneous_X K (1 : Fin 8)).mul (isHomogeneous_X K 7)
  · exact genericAgree_mixedVertex_one 0

/-- The base family has a homogeneous declared representative exactly at the zero shift.
This is a sharp obstruction to homogeneous reduction, not a classification of its entire
mixed-degree declared orbit. -/
theorem homogeneous_representative_iff [Infinite K] (t : K) :
    (∃ (R : MvPolynomial (Fin 8) K) (m : ℕ), R.IsHomogeneous m ∧
      U0DeclEquiv (evalP (mixedVertex 1 t)) (evalP R)) ↔ t = 0 := by
  constructor
  · rintro ⟨R, m, hh, h⟩
    by_contra ht
    exact not_u0DeclEquiv_mixedVertex_one_homogeneous ht hh h
  · rintro rfl
    exact ⟨mixedVertex 1 0, 2, zero_parameter_control.1, Relation.EqvGen.refl _⟩

end

end IntegrableSystems.CubeType.MixedVertexObstruction
