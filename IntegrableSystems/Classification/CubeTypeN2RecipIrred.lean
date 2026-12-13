module

public import IntegrableSystems.Classification.CubeTypeN2HomCubic
public import IntegrableSystems.BHCC.Spec

/-!
# The full reciprocal: support, degree and irreducibility

For `P : MvPolynomial (Fin 8) K` let `P* = faceRecip univ P = ∑_S P_S X^{univ \ S}`.

* `isHomogeneous_faceRecip_univ`: for multi-affine `P` homogeneous of degree `m`, `P*` is
  homogeneous of degree `8 - m`.
* `vars_faceRecip_univ`: for multi-affine irreducible `P` of full support, `P*` has full support.
* `faceRecip_mul_of_disjoint`: `faceRecip (A ∪ B) (g * h) = faceRecip A g * faceRecip B h` for
  disjoint `A`, `B` with `vars g ⊆ A`, `vars h ⊆ B` (no multi-affinity hypothesis).
* `irreducible_faceRecip_univ`: for multi-affine irreducible `P` of full support, `P*` is
  irreducible.

Scope (rem:n2rir_scope): statements about the polynomial operation `faceRecip univ` only. Full
support is necessary for irreducibility: `X₀ + X₁` is irreducible but its full reciprocal is
`(X₀ + X₁) X₂ ⋯ X₇`. Nothing here concerns GA; this is not a classification modulo the declared
relation, not N2/O2, and not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the full reciprocal -/

section RecipIrred

/-- The degree of a squarefree exponent is the size of its support. -/
private theorem nrir_degree_sfE (S : Finset (Fin 8)) :
    (Multiaffine.squarefreeExponent S).degree = S.card := by
  rw [Finsupp.degree_apply, Multiaffine.squarefreeExponent_support, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Multiaffine.squarefreeExponent_apply, if_pos hv]

/-- A nonzero squarefree coefficient lies on variables of the polynomial. -/
private theorem nrir_subset_vars {p : MvPolynomial (Fin 8) K} {T : Finset (Fin 8)}
    (h : Multiaffine.recover p T ≠ 0) : T ⊆ p.vars := by
  intro v hv
  rw [mem_vars_iff_mem_support]
  exact ⟨_, mem_support_iff.mpr h, by rw [Multiaffine.squarefreeExponent_support]; exact hv⟩

/-- Units have no variables. -/
private theorem nrir_vars_of_isUnit {p : MvPolynomial (Fin 8) K} (h : IsUnit p) : p.vars = ∅ := by
  obtain ⟨r, _, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp h
  exact vars_C

/-- A nonzero polynomial without variables is a unit. -/
private theorem nrir_isUnit_of_vars {p : MvPolynomial (Fin 8) K} (hp : p ≠ 0) (h : p.vars = ∅) :
    IsUnit p := by
  rw [vars_eq_empty_iff_eq_C] at h
  have hc : p.coeff 0 ≠ 0 := by
    intro hc
    rw [hc, C_0] at h
    exact hp h
  rw [h]
  exact (Ne.isUnit hc).map C

/-- **Degree of the full reciprocal** (lem:n2rir_hom): a multi-affine `P` homogeneous of degree
`m` has `faceRecip univ P` homogeneous of degree `8 - m`. Project-local; not a GA statement. -/
theorem isHomogeneous_faceRecip_univ {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {m : ℕ}
    (hh : P.IsHomogeneous m) : (faceRecip Finset.univ P).IsHomogeneous (8 - m) := by
  have _hP := hP
  unfold faceRecip
  refine IsHomogeneous.sum _ _ _ fun S _ ↦ ?_
  by_cases hS : Multiaffine.recover P S = 0
  · rw [hS, C_0, zero_mul]
    exact isHomogeneous_zero _ _ _
  · have hc : S.card = m := by
      by_contra hne
      apply hS
      apply hh.coeff_eq_zero
      rw [nrir_degree_sfE]
      exact hne
    rw [Multiaffine.prod_X_eq_monomial, C_mul_monomial, mul_one]
    apply isHomogeneous_monomial
    rw [nrir_degree_sfE, Finset.card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, hc]

/-- **Full support of the reciprocal** (lem:n2rir_vars): a multi-affine irreducible `P` with
`vars P = univ` has `vars (faceRecip univ P) = univ`. Project-local; not a GA statement. -/
theorem vars_faceRecip_univ {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hirr : Irreducible P)
    (hv : P.vars = Finset.univ) : (faceRecip Finset.univ P).vars = Finset.univ := by
  refine eq_univ_of_forall fun a ↦ ?_
  by_contra ha
  have hzero : ∀ S : Finset (Fin 8), a ∉ S → Multiaffine.recover P S = 0 := by
    intro S haS
    by_contra hS
    apply ha
    have h1 : Multiaffine.recover (faceRecip univ P) (univ \ S) ≠ 0 := by
      rw [recover_faceRecip, if_pos (subset_univ _), Finset.sdiff_sdiff_eq_self (subset_univ _)]
      exact hS
    exact nrir_subset_vars h1 (by simpa using haS)
  have hdvd : X a ∣ P := by
    rw [X_dvd_iff_modMonomial_eq_zero]
    ext d
    change _ = (0 : K)
    by_cases hd : Finsupp.single a 1 ≤ d
    · exact coeff_modMonomial_of_le _ hd
    · rw [coeff_modMonomial_of_not_le _ hd]
      by_contra hcd
      have hsf : ∀ v, d v ≤ 1 := fun v ↦
        (degreeOf_le_iff.mp (hP v)) d (mem_support_iff.mpr hcd)
      have hda : a ∉ d.support := by
        rw [Finsupp.single_le_iff] at hd
        rw [Finsupp.mem_support_iff]
        omega
      apply hcd
      have := hzero _ hda
      unfold Multiaffine.recover at this
      rwa [Multiaffine.squarefreeExponent_support_eq d hsf] at this
  obtain ⟨Q, hQ⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hQ with hu | hu
  · have := nrir_vars_of_isUnit hu
    rw [vars_X] at this
    simp at this
  · obtain ⟨r, hr, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
    rw [hQ, mul_comm, vars_C_mul _ hr.ne_zero, vars_X] at hv
    have := congrArg Finset.card hv
    simp at this

/-- Squarefree coefficients of a product in disjoint variables. -/
private theorem nrir_recover_mul {A B : Finset (Fin 8)} (hAB : Disjoint A B)
    {g h : MvPolynomial (Fin 8) K} (hg : g.vars ⊆ A) (hh : h.vars ⊆ B) {S : Finset (Fin 8)}
    (hS : S ⊆ A ∪ B) :
    Multiaffine.recover (g * h) S =
      Multiaffine.recover g (S ∩ A) * Multiaffine.recover h (S ∩ B) := by
  have hdis := disjoint_left.mp hAB
  have hsum : Multiaffine.squarefreeExponent (S ∩ A) + Multiaffine.squarefreeExponent (S ∩ B) =
      Multiaffine.squarefreeExponent S := by
    ext v
    simp only [Finsupp.add_apply, Multiaffine.squarefreeExponent_apply, mem_inter]
    have h1 := @hS v
    have h2 := @hdis v
    simp only [mem_union] at h1
    by_cases hvS : v ∈ S <;> by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> simp_all
  unfold Multiaffine.recover
  rw [coeff_mul, Finset.sum_eq_single
    (Multiaffine.squarefreeExponent (S ∩ A), Multiaffine.squarefreeExponent (S ∩ B))]
  · rintro ⟨x, y⟩ hxy hne
    rw [mem_antidiagonal] at hxy
    by_contra hprod
    have hx : x ∈ g.support := mem_support_iff.mpr (left_ne_zero_of_mul hprod)
    have hy : y ∈ h.support := mem_support_iff.mpr (right_ne_zero_of_mul hprod)
    have hxA : ∀ v, v ∉ A → x v = 0 := fun v hv ↦ by
      by_contra hxv
      exact hv (hg ((mem_vars_iff_mem_support v).mpr ⟨x, hx, Finsupp.mem_support_iff.mpr hxv⟩))
    have hyB : ∀ v, v ∉ B → y v = 0 := fun v hv ↦ by
      by_contra hyv
      exact hv (hh ((mem_vars_iff_mem_support v).mpr ⟨y, hy, Finsupp.mem_support_iff.mpr hyv⟩))
    apply hne
    have hpt : ∀ v, x v + y v = if v ∈ S then 1 else 0 := fun v ↦ by
      rw [← Multiaffine.squarefreeExponent_apply, ← hxy, Finsupp.add_apply]
    refine Prod.ext ?_ ?_
    · ext v
      simp only [Multiaffine.squarefreeExponent_apply, mem_inter]
      have := hpt v
      by_cases hvA : v ∈ A
      · have := hyB v (hdis hvA)
        by_cases hvS : v ∈ S <;> simp_all
      · have := hxA v hvA
        simp_all
    · ext v
      simp only [Multiaffine.squarefreeExponent_apply, mem_inter]
      have := hpt v
      by_cases hvB : v ∈ B
      · have := hxA v (fun hvA ↦ hdis hvA hvB)
        by_cases hvS : v ∈ S <;> simp_all
      · have := hyB v hvB
        simp_all
  · intro hmem
    exact absurd (mem_antidiagonal.mpr hsum) hmem

/-- **Reciprocal of a product in disjoint variables** (lem:n2rir_mul):
`faceRecip (A ∪ B) (g * h) = faceRecip A g * faceRecip B h` when `A`, `B` are disjoint and
`vars g ⊆ A`, `vars h ⊆ B`. No multi-affinity hypothesis. Project-local; not a GA statement. -/
theorem faceRecip_mul_of_disjoint {A B : Finset (Fin 8)} (hAB : Disjoint A B)
    {g h : MvPolynomial (Fin 8) K} (hg : g.vars ⊆ A) (hh : h.vars ⊆ B) :
    faceRecip (A ∪ B) (g * h) = faceRecip A g * faceRecip B h := by
  have hfg := vars_faceRecip_subset A g
  have hfh := vars_faceRecip_subset B h
  have hMA : PolyMA (faceRecip A g * faceRecip B h) := by
    intro v
    have h1 := degreeOf_mul_le v (faceRecip A g) (faceRecip B h)
    have hA1 := polyMA_faceRecip A g v
    have hB1 := polyMA_faceRecip B h v
    by_cases hvA : v ∈ A
    · have : degreeOf v (faceRecip B h) = 0 := by
        by_contra hne
        exact disjoint_left.mp hAB hvA (hfh (mem_vars_iff_degreeOf_ne_zero.mpr hne))
      omega
    · have : degreeOf v (faceRecip A g) = 0 := by
        by_contra hne
        exact hvA (hfg (mem_vars_iff_degreeOf_ne_zero.mpr hne))
      omega
  rw [← Multiaffine.polynomial_recover _ (polyMA_faceRecip (A ∪ B) (g * h)),
    ← Multiaffine.polynomial_recover _ hMA]
  congr 1
  funext T
  rw [recover_faceRecip]
  split_ifs with hT
  · rw [nrir_recover_mul hAB hg hh sdiff_subset, nrir_recover_mul hAB hfg hfh hT,
      recover_faceRecip, recover_faceRecip, if_pos inter_subset_right,
      if_pos inter_subset_right]
    have eA : (A ∪ B) \ T ∩ A = A \ (T ∩ A) := by
      ext v
      simp only [mem_inter, mem_sdiff, mem_union]
      tauto
    have eB : (A ∪ B) \ T ∩ B = B \ (T ∩ B) := by
      ext v
      simp only [mem_inter, mem_sdiff, mem_union]
      tauto
    rw [eA, eB]
  · symm
    by_contra hne
    exact hT ((nrir_subset_vars hne).trans ((vars_mul _ _).trans (union_subset_union hfg hfh)))

/-- **Irreducibility of the reciprocal** (thm:n2rir_irred): a multi-affine irreducible `P` with
`vars P = univ` has `faceRecip univ P` irreducible. Full support is necessary (`X₀ + X₁`).
Project-local; not a GA statement, not N2/O2, not BHCC. -/
theorem irreducible_faceRecip_univ {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hirr : Irreducible P) (hv : P.vars = Finset.univ) :
    Irreducible (faceRecip Finset.univ P) := by
  have hRv : (faceRecip Finset.univ P).vars = univ := vars_faceRecip_univ hP hirr hv
  have hRP : faceRecip univ (faceRecip univ P) = P := faceRecip_faceRecip hP (subset_univ _)
  have hR0 : faceRecip Finset.univ P ≠ 0 := by
    intro h
    rw [h, vars_0] at hRv
    exact univ_nonempty.ne_empty hRv.symm
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · rw [nrir_vars_of_isUnit hu] at hRv
    exact univ_nonempty.ne_empty hRv.symm
  · by_contra hne
    rw [not_or] at hne
    obtain ⟨hgu, hhu⟩ := hne
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hgh
      exact hR0 hgh
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hgh
      exact hR0 hgh
    have hA : g.vars.Nonempty :=
      nonempty_iff_ne_empty.mpr fun he ↦ hgu (nrir_isUnit_of_vars hg0 he)
    have hB : h.vars.Nonempty :=
      nonempty_iff_ne_empty.mpr fun he ↦ hhu (nrir_isUnit_of_vars hh0 he)
    have hdisj : Disjoint g.vars h.vars :=
      IntegrableSystems.BHCC.disjoint_vars_of_mul_eq hgh (polyMA_faceRecip _ _)
    have hun : g.vars ∪ h.vars = univ := by
      refine eq_univ_of_forall fun v ↦ vars_mul g h ?_
      rw [← hgh, hRv]
      exact mem_univ v
    have hfac : P = faceRecip g.vars g * faceRecip h.vars h := by
      rw [← faceRecip_mul_of_disjoint hdisj subset_rfl subset_rfl, hun, ← hgh, hRP]
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have hsub : P.vars ⊆ h.vars := by
        rw [hfac]
        refine (vars_mul _ _).trans ?_
        rw [nrir_vars_of_isUnit hu, empty_union]
        exact vars_faceRecip_subset _ _
      obtain ⟨a, ha⟩ := hA
      exact disjoint_left.mp hdisj ha (hsub (hv ▸ mem_univ a))
    · have hsub : P.vars ⊆ g.vars := by
        rw [hfac]
        refine (vars_mul _ _).trans ?_
        rw [nrir_vars_of_isUnit hu, union_empty]
        exact vars_faceRecip_subset _ _
      obtain ⟨a, ha⟩ := hB
      exact disjoint_left.mp hdisj (hsub (hv ▸ mem_univ a)) ha

end RecipIrred

end IntegrableSystems.CubeType
