module

public import IntegrableSystems.Classification.CubeTypeHomRedVertexQuart
public import IntegrableSystems.Classification.CubeTypeN2Cover

/-!
# Assembly of the reducible kinds, step 1: homogeneous targets of the vertex kinds

Blueprint chapter `Classification_CubeTypeHomRedKindVertex` (queue Q18 assembly A, step 1).

Scope: closure of each vertex kind on homogeneous targets. If a member of a vertex kind is
declared-equivalent to a homogeneous, multi-affine, generically agreeing `P'`, then `P'` is a
nonzero multiple of a member of the same kind (the anti-diagonal partner has no `X₇` and is
excluded by generic agreement). Characteristic zero. Not a classification of reducible forms,
not O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedKindVertex

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — homogeneous forms are sign-homogeneous -/

section SignHom

/-- **Homogeneous forms are sign-homogeneous**: a homogeneous polynomial of degree `m` satisfies
`P(-f) = (-1)^m P(f)`. Project-local (the `SignHom` predicate is project-specific). -/
theorem signHom_of_isHomogeneous {P : MvPolynomial (Fin 8) K} {m : ℕ} (hh : P.IsHomogeneous m) :
    SignHom (evalP P) := by
  refine ⟨(-1) ^ m, fun f ↦ ?_⟩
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

end SignHom

/-! ## Project-local Mathlib supplement — degree in `X₇` -/

section Deg7

private theorem hkv_degreeOf_seven {A : MvPolynomial (Fin 8) K} (hA : A.vars ⊆ {7}ᶜ) (c : K) :
    (C c * A).degreeOf 7 = 0 := by
  by_contra h0
  have h1 := (vars_mul _ _) (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  rw [vars_C, empty_union] at h1
  simpa using hA h1

end Deg7

/-! ## The vertex kind with quartic content on homogeneous targets -/

section Quart

open HomRedVertexQuart

private theorem hkv_vars_antiQuart (b : Finset (Fin 8) → K) : (antiQuart b).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S _ ↦ ?_)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (mem_sdiff.mp hs).1

private theorem hkv_vertexQuart_smul (c : K) (b : Finset (Fin 8) → K) :
    vertexQuart (fun S ↦ c * b S) = C c * vertexQuart b := by
  simp only [vertexQuart, quartPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]; ring

private theorem hkv_quartData_of_ne {b : Finset (Fin 8) → K}
    (h : vertexQuart b ≠ 0) : QuartData b := by
  by_contra hb
  apply h
  have : ∀ S ∈ quartSets, b S = 0 := fun S hS ↦ by
    by_contra h'; exact hb ⟨S, hS, h'⟩
  simp only [vertexQuart, quartPoly]
  rw [sum_eq_zero fun S hS ↦ by rw [this S hS, C_0, zero_mul], mul_zero]

/-- **Closure of the quartic vertex kind on homogeneous targets** (characteristic zero): if
`X₇ · Q_f` (`QuartData f`) is declared-equivalent to a multi-affine, homogeneous, generically
agreeing `P'`, then `P'` is a nonzero multiple of `X₇ · Q_{f'}` with `VQOrbit f f'`. The
anti-diagonal branch has no `X₇`, excluded by generic agreement. Project-local; not a
classification of reducible forms, not O2-complete, not a BHCC statement. -/
theorem eq_vertexQuart_of_u0DeclEquiv [CharZero K] {f : Finset (Fin 8) → K} (hf : QuartData f)
    {P' : MvPolynomial (Fin 8) K} (hP' : PolyMA P') {m : ℕ} (hh : P'.IsHomogeneous m)
    (hG : GenericAgree (evalP P')) (h : U0DeclEquiv (evalP (vertexQuart f)) (evalP P')) :
    ∃ c f', c ≠ 0 ∧ VQOrbit f f' ∧ P' = C c * vertexQuart f' := by
  have hne : P' ≠ 0 := ne_zero_of_genericAgree_evalP hG
  obtain ⟨R, ⟨b, -, rfl⟩, κ, hκ, e, g, hg, hE⟩ := comOrbitSet_of_u0DeclEquiv
    (polyMA_of_vqFamily f) (twistClosed_vqFamily hf)
    ⟨f, ⟨1, one_ne_zero, Or.inl fun S _ ↦ by ring⟩, rfl⟩ h
  obtain ⟨b', hsrc⟩ : ∃ b', cond e (rename (Symmetry.gen 2) (vertexQuart b)) (vertexQuart b) =
      vertexQuart b' := by
    cases e
    · exact ⟨b, rfl⟩
    · exact ⟨_, rename_vertexQuart b⟩
  rw [hsrc] at hE
  have hdb : QuartData b' := hkv_quartData_of_ne fun h0 ↦ hne (by
    rw [hE, h0]; simp [cubePull])
  have hsign : SignHom (evalP (C κ * cubePull (vertexQuart b') (fun _ ↦ g))) :=
    hE ▸ signHom_of_isHomogeneous hh
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexQuart hdb hg hκ hsign with ⟨h1, heq⟩ | ⟨h1, heq⟩
  · simp only at h1 heq
    subst h1
    simp only [gdet, zero_mul, sub_zero] at hg
    have hc : κ * (α ^ 5 * δ ^ 3) ≠ 0 := by
      simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, ← hkv_vertexQuart_smul] at hE
    have hdb' : QuartData fun S ↦ κ * (α ^ 5 * δ ^ 3) * b' S := by
      obtain ⟨S, hS, h0⟩ := hdb
      exact ⟨S, hS, mul_ne_zero hc h0⟩
    refine ⟨1, _, one_ne_zero, (u0DeclEquiv_vertexQuart_iff hf hdb').mp (by rw [← hE]; exact h), ?_⟩
    rw [C_1, one_mul, hE]
  · simp only at h1 heq
    exfalso
    rw [heq, ← mul_assoc, ← C_mul] at hE
    have h7 := degreeOf_seven_of_genericAgree hP' hG
    rw [hE, hkv_degreeOf_seven (hkv_vars_antiQuart b')] at h7
    exact zero_ne_one h7

end Quart

/-! ## The vertex kind with cubic content on homogeneous targets -/

section Cub

open HomRedVertexCub

private theorem hkv_vars_antiCub (b : Finset (Fin 8) → K) : (antiCub b).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun S _ ↦ ?_)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun s hs ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (mem_sdiff.mp hs).1

private theorem hkv_vertexCub_smul (c : K) (b : Finset (Fin 8) → K) :
    vertexCub (fun S ↦ c * b S) = C c * vertexCub b := by
  simp only [vertexCub, cubPoly, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]; ring

private theorem hkv_cubData_of_ne {b : Finset (Fin 8) → K}
    (h : vertexCub b ≠ 0) : CubData b := by
  by_contra hb
  apply h
  have : ∀ S ∈ cubSets, b S = 0 := fun S hS ↦ by
    by_contra h'; exact hb ⟨S, hS, h'⟩
  simp only [vertexCub, cubPoly]
  rw [sum_eq_zero fun S hS ↦ by rw [this S hS, C_0, zero_mul], mul_zero]

/-- **Closure of the cubic vertex kind on homogeneous targets** (characteristic zero): if
`X₇ · C_f` (`CubData f`) is declared-equivalent to a multi-affine, homogeneous, generically
agreeing `P'`, then `P'` is a nonzero multiple of `X₇ · C_{f'}` with `VCOrbit f f'`. The
anti-diagonal branch has no `X₇`, excluded by generic agreement. Project-local; not a
classification of reducible forms, not O2-complete, not a BHCC statement. -/
theorem eq_vertexCub_of_u0DeclEquiv [CharZero K] {f : Finset (Fin 8) → K} (hf : CubData f)
    {P' : MvPolynomial (Fin 8) K} (hP' : PolyMA P') {m : ℕ} (hh : P'.IsHomogeneous m)
    (hG : GenericAgree (evalP P')) (h : U0DeclEquiv (evalP (vertexCub f)) (evalP P')) :
    ∃ c f', c ≠ 0 ∧ VCOrbit f f' ∧ P' = C c * vertexCub f' := by
  have hne : P' ≠ 0 := ne_zero_of_genericAgree_evalP hG
  obtain ⟨R, ⟨b, -, rfl⟩, κ, hκ, e, g, hg, hE⟩ := comOrbitSet_of_u0DeclEquiv
    (polyMA_of_vcFamily f) (twistClosed_vcFamily hf)
    ⟨f, ⟨1, one_ne_zero, Or.inl fun S _ ↦ by ring⟩, rfl⟩ h
  obtain ⟨b', hsrc⟩ : ∃ b', cond e (rename (Symmetry.gen 2) (vertexCub b)) (vertexCub b) =
      vertexCub b' := by
    cases e
    · exact ⟨b, rfl⟩
    · exact ⟨_, rename_vertexCub b⟩
  rw [hsrc] at hE
  have hdb : CubData b' := hkv_cubData_of_ne fun h0 ↦ hne (by
    rw [hE, h0]; simp [cubePull])
  have hsign : SignHom (evalP (C κ * cubePull (vertexCub b') (fun _ ↦ g))) :=
    hE ▸ signHom_of_isHomogeneous hh
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexCub hdb hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : κ * (α ^ 4 * δ ^ 4) ≠ 0 := by
      simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, ← hkv_vertexCub_smul] at hE
    have hdb' : CubData fun S ↦ κ * (α ^ 4 * δ ^ 4) * b' S := by
      obtain ⟨S, hS, h0⟩ := hdb
      exact ⟨S, hS, mul_ne_zero hc h0⟩
    refine ⟨1, _, one_ne_zero, (u0DeclEquiv_vertexCub_iff hf hdb').mp (by rw [← hE]; exact h), ?_⟩
    rw [C_1, one_mul, hE]
  · simp only at h1 h2 heq
    exfalso
    rw [heq, ← mul_assoc, ← C_mul] at hE
    have h7 := degreeOf_seven_of_genericAgree hP' hG
    rw [hE, hkv_degreeOf_seven (hkv_vars_antiCub b')] at h7
    exact zero_ne_one h7

end Cub

/-! ## The vertex kind with quadratic content on homogeneous targets -/

section Quad

open HomRedQuadPull

private theorem hkv_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hkv_rho_seven : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl

private theorem hkv_quadData_rho {b : Fin 8 → Fin 8 → K} (hb : HomRedQuadPull.QuadData b) :
    HomRedQuadPull.QuadData fun s t ↦ b (Symmetry.gen 2 s) (Symmetry.gen 2 t) := by
  obtain ⟨hsym, hdiag, h7, s, t, hst⟩ := hb
  refine ⟨fun a c ↦ hsym _ _, fun a ↦ hdiag _, fun a ↦ by simp only [hkv_rho_seven, h7],
    Symmetry.gen 2 s, Symmetry.gen 2 t, ?_⟩
  simpa only [hkv_rho_rho] using hst

private theorem hkv_quadData_smul {b : Fin 8 → Fin 8 → K} (hb : HomRedQuadPull.QuadData b)
    {c : K} (hc : c ≠ 0) : HomRedQuadPull.QuadData fun s t ↦ c * b s t := by
  obtain ⟨hsym, hdiag, h7, s, t, hst⟩ := hb
  exact ⟨fun a d ↦ by simp only [hsym a d], fun a ↦ by simp only [hdiag, mul_zero],
    fun a ↦ by simp only [h7, mul_zero], s, t, mul_ne_zero hc hst⟩

private theorem hkv_vertexQuad_smul (c : K) (b : Fin 8 → Fin 8 → K) :
    vertexQuad (fun s t ↦ c * b s t) = C c * vertexQuad b := by
  simp only [vertexQuad, quadPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · rw [C_mul]; ring
  · simp

private theorem hkv_vars_antiQuad (b : Fin 8 → Fin 8 → K) : (antiQuad b).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun s _ ↦ ?_)
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun t _ ↦ ?_)
  split_ifs
  · refine (vars_mul _ _).trans (union_subset ?_ ?_)
    · rw [vars_C]; exact empty_subset _
    · refine (vars_prod _).trans (biUnion_subset.mpr fun u hu ↦ ?_)
      rw [vars_X]; exact singleton_subset_iff.mpr (mem_sdiff.mp hu).1
  · rw [vars_0]; exact empty_subset _

/-- **Closure of the quadratic vertex kind on homogeneous targets** (characteristic zero): if
`X₇ · B_q` (`QuadData q`) is declared-equivalent to a multi-affine, homogeneous, generically
agreeing `P'`, then `P'` is a nonzero multiple of `X₇ · B_{q'}` with `VQOrbit q q'`
(HomRedQuadPull). The anti-diagonal branch has no `X₇`, excluded by generic agreement.
Project-local; not a classification of reducible forms, not O2-complete, not a BHCC
statement. -/
theorem eq_vertexQuad_of_u0DeclEquiv [CharZero K] {q : Fin 8 → Fin 8 → K}
    (hq : HomRedQuadPull.QuadData q)
    {P' : MvPolynomial (Fin 8) K} (hP' : PolyMA P') {m : ℕ} (hh : P'.IsHomogeneous m)
    (hG : GenericAgree (evalP P')) (h : U0DeclEquiv (evalP (vertexQuad q)) (evalP P')) :
    ∃ c q', c ≠ 0 ∧ HomRedQuadPull.VQOrbit q q' ∧ P' = C c * vertexQuad q' := by
  obtain ⟨R, ⟨b, hb, rfl⟩, κ, hκ, e, g, hg, hE⟩ := comOrbitSet_of_u0DeclEquiv
    (polyMA_of_vqFamily hq) (twistClosed_vqFamily hq)
    ⟨q, ⟨1, one_ne_zero, Or.inl (by funext s t; ring)⟩, rfl⟩ h
  have hdb0 := quadData_of_vqOrbit hq hb
  obtain ⟨b', hdb, hsrc⟩ : ∃ b', HomRedQuadPull.QuadData b' ∧
      cond e (rename (Symmetry.gen 2) (vertexQuad b)) (vertexQuad b) = vertexQuad b' := by
    cases e
    · exact ⟨b, hdb0, rfl⟩
    · exact ⟨_, hkv_quadData_rho hdb0, rename_vertexQuad hdb0.1⟩
  rw [hsrc] at hE
  have hsign : SignHom (evalP (C κ * cubePull (vertexQuad b') (fun _ ↦ g))) :=
    hE ▸ signHom_of_isHomogeneous hh
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexQuad hdb hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : κ * (α ^ 3 * δ ^ 5) ≠ 0 := by
      simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, ← hkv_vertexQuad_smul] at hE
    refine ⟨1, _, one_ne_zero, (u0DeclEquiv_vertexQuad_iff hq (hkv_quadData_smul hdb hc)).mp
      (by rw [← hE]; exact h), ?_⟩
    rw [C_1, one_mul, hE]
  · simp only at h1 h2 heq
    exfalso
    rw [heq, ← mul_assoc, ← C_mul] at hE
    have h7 := degreeOf_seven_of_genericAgree hP' hG
    rw [hE, hkv_degreeOf_seven (hkv_vars_antiQuad b')] at h7
    exact zero_ne_one h7

end Quad

/-! ## The vertex kind with linear content on homogeneous targets -/

section Lin

open HomRedVertex (vertexLin VLOrbit vlFamily rename_vertexLin)
open HomRedLinPull (antiLinAll signHom_pull_vertexLin_all polyMA_of_vlFamily_all
  twistClosed_vlFamily_all u0DeclEquiv_vertexLin_iff_all)

private theorem hkv_vars_antiLinAll (b : Fin 8 → K) : (antiLinAll b).vars ⊆ {7}ᶜ := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun s _ ↦ ?_)
  refine (vars_mul _ _).trans (union_subset ?_ ?_)
  · rw [vars_C]; exact empty_subset _
  · refine (vars_prod _).trans (biUnion_subset.mpr fun t ht ↦ ?_)
    rw [vars_X]; exact singleton_subset_iff.mpr (mem_of_mem_erase ht)

private theorem hkv_vertexLin_smul (c : K) (b : Fin 8 → K) :
    vertexLin (fun s ↦ c * b s) = C c * vertexLin b := by
  simp only [vertexLin, linPoly, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [C_mul]; ring

private theorem hkv_vl_seven {a b : Fin 8 → K} (h7 : a 7 = 0) (h : VLOrbit a b) : b 7 = 0 := by
  obtain ⟨r, -, rfl | rfl | rfl | rfl⟩ := h <;>
    simp only [show Symmetry.gen 2 (7 : Fin 8) = 7 from rfl, h7, mul_zero]

/-- **Closure of the linear vertex kind on homogeneous targets** (characteristic zero): if
`X₇ · L_a` (`a₇ = 0`, `a ≠ 0`) is declared-equivalent to a multi-affine, homogeneous, generically
agreeing `P'`, then `P'` is a nonzero multiple of `X₇ · L_{a'}` with `VLOrbit a a'`. The
anti-diagonal branch has no `X₇`, excluded by generic agreement. Project-local; not a
classification of reducible forms, not O2-complete, not a BHCC statement. -/
theorem eq_vertexLin_of_u0DeclEquiv [CharZero K] {a : Fin 8 → K} (h7 : a 7 = 0) (ha : a ≠ 0)
    {P' : MvPolynomial (Fin 8) K} (hP' : PolyMA P') {m : ℕ} (hh : P'.IsHomogeneous m)
    (hG : GenericAgree (evalP P')) (h : U0DeclEquiv (evalP (vertexLin a)) (evalP P')) :
    ∃ c a', c ≠ 0 ∧ VLOrbit a a' ∧ P' = C c * vertexLin a' := by
  have hne : P' ≠ 0 := ne_zero_of_genericAgree_evalP hG
  obtain ⟨R, ⟨b, hb, rfl⟩, κ, hκ, e, g, hg, hE⟩ := comOrbitSet_of_u0DeclEquiv
    (polyMA_of_vlFamily_all h7) (twistClosed_vlFamily_all h7 ha)
    ⟨a, ⟨1, one_ne_zero, Or.inl (by funext s; ring)⟩, rfl⟩ h
  have hb7 := hkv_vl_seven h7 hb
  obtain ⟨b', b7, hsrc⟩ : ∃ b', b' 7 = 0 ∧
      cond e (rename (Symmetry.gen 2) (vertexLin b)) (vertexLin b) = vertexLin b' := by
    cases e
    · exact ⟨b, hb7, rfl⟩
    · exact ⟨fun s ↦ b (Symmetry.gen 2 s), hb7, rename_vertexLin b⟩
  rw [hsrc] at hE
  have hb0 : b' ≠ 0 := fun h0 ↦ hne (by
    rw [hE, h0]; simp [cubePull, vertexLin, linPoly])
  have hsign : SignHom (evalP (C κ * cubePull (vertexLin b') (fun _ ↦ g))) :=
    hE ▸ signHom_of_isHomogeneous hh
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexLin_all b7 hb0 hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : κ * (α ^ 2 * δ ^ 6) ≠ 0 := by
      simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, ← hkv_vertexLin_smul] at hE
    have hc7 : (fun s ↦ κ * (α ^ 2 * δ ^ 6) * b' s) 7 = 0 := by simp [b7]
    have hc0 : (fun s ↦ κ * (α ^ 2 * δ ^ 6) * b' s) ≠ 0 := by
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hb0
      exact Function.ne_iff.mpr ⟨u, mul_ne_zero hc hu⟩
    refine ⟨1, _, one_ne_zero, (u0DeclEquiv_vertexLin_iff_all h7 hc7 ha hc0).mp
      (by rw [← hE]; exact h), ?_⟩
    rw [C_1, one_mul, hE]
  · simp only at h1 h2 heq
    exfalso
    rw [heq, ← mul_assoc, ← C_mul] at hE
    have h7' := degreeOf_seven_of_genericAgree hP' hG
    rw [hE, hkv_degreeOf_seven (hkv_vars_antiLinAll b')] at h7'
    exact zero_ne_one h7'

end Lin

/-! ## Project-local Mathlib supplement — homogeneity of the vertex kinds -/

section Homog

private theorem hkv_prod_X_homog {S : Finset (Fin 8)} {k : ℕ} (hS : S.card = k) :
    (∏ s ∈ S, (X s : MvPolynomial (Fin 8) K)).IsHomogeneous k := by
  have h := IsHomogeneous.prod S (fun s ↦ (X s : MvPolynomial (Fin 8) K)) (fun _ ↦ 1)
    fun s _ ↦ isHomogeneous_X K s
  simpa only [sum_const, smul_eq_mul, mul_one, hS] using h

/-- **The quartic vertex kind is homogeneous of degree five**. Project-local (Q18 assembly). -/
theorem isHomogeneous_vertexQuart (f : Finset (Fin 8) → K) :
    (HomRedVertexQuart.vertexQuart f).IsHomogeneous 5 :=
  (isHomogeneous_X K 7).mul (IsHomogeneous.sum _ _ 4 fun _ hS ↦
    (hkv_prod_X_homog (mem_powersetCard.mp hS).2).C_mul _)

/-- **The cubic vertex kind is homogeneous of degree four**. Project-local (Q18 assembly). -/
theorem isHomogeneous_vertexCub (f : Finset (Fin 8) → K) :
    (HomRedVertexCub.vertexCub f).IsHomogeneous 4 :=
  (isHomogeneous_X K 7).mul (IsHomogeneous.sum _ _ 3 fun _ hS ↦
    (hkv_prod_X_homog (mem_powersetCard.mp hS).2).C_mul _)

/-- **The quadratic vertex kind is homogeneous of degree three**. Project-local (Q18
assembly). -/
theorem isHomogeneous_vertexQuad (q : Fin 8 → Fin 8 → K) :
    (HomRedQuadPull.vertexQuad q).IsHomogeneous 3 := by
  refine (isHomogeneous_X K 7).mul (IsHomogeneous.sum _ _ 2 fun s _ ↦
    IsHomogeneous.sum _ _ 2 fun t _ ↦ ?_)
  split_ifs
  · exact ((isHomogeneous_X K s).mul (isHomogeneous_X K t)).C_mul _
  · exact isHomogeneous_zero _ _ _

/-- **The linear vertex kind is homogeneous of degree two**. Project-local (Q18 assembly). -/
theorem isHomogeneous_vertexLin (a : Fin 8 → K) :
    (HomRedVertex.vertexLin a).IsHomogeneous 2 :=
  (isHomogeneous_X K 7).mul (IsHomogeneous.sum _ _ 1 fun s _ ↦ isHomogeneous_C_mul_X _ s)

end Homog

/-! ## The vertex kinds are pairwise separated -/

section Sep

/-- **The quartic and cubic vertex kinds are not declared-equivalent** (characteristic zero):
for `QuartData f` and `X₇ · C_{f'}` generically agreeing. Degrees five versus four. Project-local;
not a classification of reducible forms, not O2-complete, not a BHCC statement. -/
theorem not_u0DeclEquiv_vertexQuart_vertexCub [CharZero K] {f f' : Finset (Fin 8) → K}
    (hf : HomRedVertexQuart.QuartData f)
    (hG : GenericAgree (evalP (HomRedVertexCub.vertexCub f'))) :
    ¬ U0DeclEquiv (evalP (HomRedVertexQuart.vertexQuart f))
      (evalP (HomRedVertexCub.vertexCub f')) := by
  intro h
  obtain ⟨c, f'', -, -, he⟩ := eq_vertexQuart_of_u0DeclEquiv hf
    (HomRedVertexCub.polyMA_vertexCub f') (isHomogeneous_vertexCub f') hG h
  have h5 : (HomRedVertexCub.vertexCub f').IsHomogeneous 5 :=
    he ▸ (isHomogeneous_vertexQuart f'').C_mul c
  exact absurd ((isHomogeneous_vertexCub f').inj_right h5 (ne_zero_of_genericAgree_evalP hG))
    (by norm_num)

/-- **The cubic and quadratic vertex kinds are not declared-equivalent** (characteristic zero):
for `CubData f`, `QuadData q` and `X₇ · B_q` generically agreeing. Degrees four versus three.
Project-local; not a classification of reducible forms, not O2-complete, not a BHCC statement. -/
theorem not_u0DeclEquiv_vertexCub_vertexQuad [CharZero K] {f : Finset (Fin 8) → K}
    {q : Fin 8 → Fin 8 → K} (hf : HomRedVertexCub.CubData f) (hq : HomRedQuadPull.QuadData q)
    (hG : GenericAgree (evalP (HomRedQuadPull.vertexQuad q))) :
    ¬ U0DeclEquiv (evalP (HomRedVertexCub.vertexCub f))
      (evalP (HomRedQuadPull.vertexQuad q)) := by
  intro h
  obtain ⟨c, f'', -, -, he⟩ := eq_vertexCub_of_u0DeclEquiv hf
    (HomRedQuadPull.polyMA_vertexQuad hq.2.2.1) (isHomogeneous_vertexQuad q) hG h
  have h4 : (HomRedQuadPull.vertexQuad q).IsHomogeneous 4 :=
    he ▸ (isHomogeneous_vertexCub f'').C_mul c
  exact absurd ((isHomogeneous_vertexQuad q).inj_right h4 (ne_zero_of_genericAgree_evalP hG))
    (by norm_num)

/-- **The quadratic and linear vertex kinds are not declared-equivalent** (characteristic zero):
for `QuadData q`, `a₇ = 0` and `X₇ · L_a` generically agreeing. Degrees three versus two.
Project-local; not a classification of reducible forms, not O2-complete, not a BHCC statement. -/
theorem not_u0DeclEquiv_vertexQuad_vertexLin [CharZero K] {q : Fin 8 → Fin 8 → K}
    {a : Fin 8 → K} (hq : HomRedQuadPull.QuadData q) (h7 : a 7 = 0)
    (hG : GenericAgree (evalP (HomRedVertex.vertexLin a))) :
    ¬ U0DeclEquiv (evalP (HomRedQuadPull.vertexQuad q)) (evalP (HomRedVertex.vertexLin a)) := by
  intro h
  obtain ⟨c, q', -, -, he⟩ := eq_vertexQuad_of_u0DeclEquiv hq
    (HomRedVertex.polyMA_vertexLin h7) (isHomogeneous_vertexLin a) hG h
  have h3 : (HomRedVertex.vertexLin a).IsHomogeneous 3 :=
    he ▸ (isHomogeneous_vertexQuad q').C_mul c
  exact absurd ((isHomogeneous_vertexLin a).inj_right h3 (ne_zero_of_genericAgree_evalP hG))
    (by norm_num)

end Sep

end

end IntegrableSystems.CubeType.HomRedKindVertex
