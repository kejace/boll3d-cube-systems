module

public import IntegrableSystems.Classification.CubeTypeN2HomQuad
public import IntegrableSystems.Classification.CubeTypeN2Products

/-!
# The homogeneous quadratic rung: reducible GA forms of degree two

Blueprint chapter `Classification_CubeTypeN2HomQuadRed`.

* `linPoly`, `evalP_linPoly`, `coeff_linPoly`: linear polynomials `∑ a_s X_s` in the eight cube
  variables; `eq_linPoly_add_C_of_totalDegree_le_one`, `eq_linPoly_of_isHomogeneous_one`.
* `isHomogeneous_one_of_mul`: the degree-one factors of a homogeneous quadratic are homogeneous
  (by coefficients at `0` and at `Finsupp.single s 1`; no Mathlib analogue).
* `exists_linPoly_mul_of_not_irreducible`: a reducible multi-affine homogeneous quadratic with
  `deg₇ = 1` is `linPoly a * linPoly b` with `a₇ = 0`, `b₇ ≠ 0`, disjoint supports.
* `HomQuadRedNF`, `genericAgree_iff_homQuadRedNF`, `not_irreducible_of_homQuadRedNF`,
  `reducible_genericAgree_iff_homQuadRedNF`: the exact reducible list (`K` infinite), via the
  product theorem `genericAgree_mul_affine_iff` with `γ = 0`.
* `genericAgree_iff_homQuad`: with the irreducible list of `CubeTypeN2HomQuad`, every
  multi-affine homogeneous quadratic GA form (`K` algebraically closed of characteristic `0`).
* `lowerIdx`, `upperIdx`, `redLower`, `redSolved`, `redUpper`, `eval_redLower`, `eval_redUpper`,
  `exists_facesSat_iff`, `redLower_ne_zero_iff`, `homQuadRedNF_iff`: the face datum as eight
  explicit linear polynomials in the eleven initial values (`K` infinite for the iff).
* `redUpper_vertex_ne_zero_iff`, `genericAgree_X_mul_X_seven` (`u ≤ 3`),
  `not_genericAgree_X_four_mul_X_seven`: the vertex factor `b = l e₇` and two examples.

Scope: the reducible part holds over any infinite field; the all-degree-two theorem
`genericAgree_iff_homQuad` needs `K` algebraically closed of characteristic `0` (inherited from
the irreducible list). Nothing here is a classification modulo the declared relation (O2-E), a
statement in degree `≥ 3`, N2/O2-complete, or a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — reducible homogeneous quadratic rung -/

section Linear

/-- **Linear polynomials** `∑ a_s X_s` in the eight cube variables. Project-local. -/
def linPoly (a : Fin 8 → K) : MvPolynomial (Fin 8) K := ∑ s, C (a s) * X s

/-- Evaluation of `linPoly a` is the linear cube function `linear a`. Project-local. -/
theorem evalP_linPoly (a : Fin 8 → K) : evalP (linPoly a) = linear a := by
  funext f
  simp [evalP, linPoly, linear, Fin.sum_univ_eight]

private theorem nhr_coeff_add (m : Fin 8 →₀ ℕ) (p q : MvPolynomial (Fin 8) K) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

private theorem nhr_coeff_linPoly (a : Fin 8 → K) (m : Fin 8 →₀ ℕ) :
    (linPoly a).coeff m = ∑ s, if Finsupp.single s 1 = m then a s else 0 := by
  simp [linPoly, coeff_C_mul, coeff_X]

/-- The coefficient of `X_s` in `linPoly a` is `a_s`. Project-local. -/
theorem coeff_linPoly (a : Fin 8 → K) (s : Fin 8) :
    (linPoly a).coeff (Finsupp.single s 1) = a s := by
  rw [nhr_coeff_linPoly]
  simp [Finsupp.single_left_inj one_ne_zero]

private theorem nhr_coeff_linPoly_zero (a : Fin 8 → K) : (linPoly a).coeff 0 = 0 := by
  rw [nhr_coeff_linPoly]
  simp

private theorem nhr_coeff_linPoly_of_ne {a : Fin 8 → K} {m : Fin 8 →₀ ℕ}
    (hm : ∀ s, m ≠ Finsupp.single s 1) : (linPoly a).coeff m = 0 := by
  rw [nhr_coeff_linPoly]
  exact Finset.sum_eq_zero fun s _ ↦ by rw [ite_eq_right (fun h ↦ hm s h.symm)]

private theorem nhr_isHomogeneous_linPoly (a : Fin 8 → K) : (linPoly a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_C_mul_X (a s) s

/-- A monomial of degree at most one is `0` or a single variable. -/
private theorem nhr_monomial_cases {m : Fin 8 →₀ ℕ} (h : m.degree ≤ 1) :
    m = 0 ∨ ∃ s, m = Finsupp.single s 1 := by
  by_cases h0 : m = 0
  · exact Or.inl h0
  right
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (Finsupp.ext hc)
  have hle : ∀ t, m t ≤ m.degree := fun t ↦ by
    rw [Finsupp.degree]
    by_cases ht : t ∈ m.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht
    · rw [Finsupp.notMem_support_iff.mp ht]; exact Nat.zero_le _
  have hms : m s = 1 := by have := hle s; omega
  refine ⟨s, Finsupp.ext fun t ↦ ?_⟩
  by_cases hts : t = s
  · subst hts; simp [hms]
  · rw [Finsupp.single_eq_of_ne hts]
    by_contra hmt
    have hsum : m s + m t ≤ m.degree := by
      rw [Finsupp.degree]
      have hsub : ({s, t} : Finset (Fin 8)) ⊆ m.support := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> simpa
      calc m s + m t = ∑ u ∈ ({s, t} : Finset (Fin 8)), m u := by
            rw [Finset.sum_pair (Ne.symm hts)]
        _ ≤ ∑ u ∈ m.support, m u := Finset.sum_le_sum_of_subset hsub
    omega

/-- **Polynomials of total degree at most one** are `linPoly` plus a constant. Project-local. -/
theorem eq_linPoly_add_C_of_totalDegree_le_one {F : MvPolynomial (Fin 8) K}
    (h : F.totalDegree ≤ 1) :
    F = linPoly (fun s ↦ F.coeff (Finsupp.single s 1)) + C (F.coeff 0) := by
  ext m
  rw [nhr_coeff_add, coeff_C]
  by_cases h0 : m = 0
  · subst h0; simp [nhr_coeff_linPoly_zero]
  by_cases h1 : ∃ s, m = Finsupp.single s 1
  · obtain ⟨s, rfl⟩ := h1
    rw [coeff_linPoly, ite_eq_right (Ne.symm h0), add_zero]
  · push Not at h1
    rw [nhr_coeff_linPoly_of_ne h1, ite_eq_right (Ne.symm h0), add_zero]
    by_contra hm
    have hd : m.degree ≤ 1 := by
      have := le_totalDegree (mem_support_iff.mpr hm)
      rw [Finsupp.degree]
      exact this.trans h
    rcases nhr_monomial_cases hd with h' | ⟨s, hs⟩
    · exact h0 h'
    · exact h1 s hs

/-- **Homogeneous polynomials of degree one** are `linPoly`. Project-local. -/
theorem eq_linPoly_of_isHomogeneous_one {F : MvPolynomial (Fin 8) K} (h : F.IsHomogeneous 1) :
    F = linPoly (fun s ↦ F.coeff (Finsupp.single s 1)) := by
  have h0 : F.coeff 0 = 0 := h.coeff_eq_zero (by simp)
  conv_lhs => rw [eq_linPoly_add_C_of_totalDegree_le_one h.totalDegree_le]
  rw [h0, C_0, add_zero]

/-- **Factors of a homogeneous quadratic**: if `F, G` have total degree one and `F * G` is
homogeneous of degree two, both are homogeneous of degree one. Project-local (Mathlib has no
"factors of homogeneous polynomials are homogeneous"). -/
theorem isHomogeneous_one_of_mul {F G : MvPolynomial (Fin 8) K} (hF : F.totalDegree = 1)
    (hG : G.totalDegree = 1) (h : (F * G).IsHomogeneous 2) :
    F.IsHomogeneous 1 ∧ G.IsHomogeneous 1 := by
  set f : Fin 8 → K := fun s ↦ F.coeff (Finsupp.single s 1)
  set g : Fin 8 → K := fun s ↦ G.coeff (Finsupp.single s 1)
  set f0 := F.coeff 0
  set g0 := G.coeff 0
  have eF : F = linPoly f + C f0 := eq_linPoly_add_C_of_totalDegree_le_one hF.le
  have eG : G = linPoly g + C g0 := eq_linPoly_add_C_of_totalDegree_le_one hG.le
  have hLL := (nhr_isHomogeneous_linPoly f).mul (nhr_isHomogeneous_linPoly g)
  have eFG : F * G = linPoly f * linPoly g + (C g0 * linPoly f + C f0 * linPoly g) +
      C (f0 * g0) := by
    rw [eF, eG, C_mul]; ring
  have c0 : f0 * g0 = 0 := by
    have := h.coeff_eq_zero (d := 0) (by simp)
    rw [eFG, nhr_coeff_add, nhr_coeff_add, hLL.coeff_eq_zero (by simp), nhr_coeff_add, coeff_C_mul,
      coeff_C_mul, nhr_coeff_linPoly_zero, nhr_coeff_linPoly_zero, coeff_C, ite_eq_left rfl] at this
    simpa using this
  have c1 : ∀ s, g0 * f s + f0 * g s = 0 := fun s ↦ by
    have := h.coeff_eq_zero (d := Finsupp.single s 1) (by simp)
    rw [eFG, nhr_coeff_add, nhr_coeff_add, hLL.coeff_eq_zero (by simp), nhr_coeff_add, coeff_C_mul,
      coeff_C_mul, coeff_linPoly, coeff_linPoly, coeff_C,
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
    simpa using this
  have hne : ∀ {u : Fin 8 → K} {u0 : K} {H : MvPolynomial (Fin 8) K},
      H.totalDegree = 1 → H = linPoly u + C u0 → ∃ s, u s ≠ 0 := by
    intro u u0 H hH eH
    by_contra hc
    push Not at hc
    have : linPoly u = 0 := by simp [linPoly, hc]
    rw [eH, this, zero_add, totalDegree_C] at hH
    exact zero_ne_one hH
  have hf0 : f0 = 0 := by
    by_contra hf0
    have hg0 : g0 = 0 := (mul_eq_zero.mp c0).resolve_left hf0
    obtain ⟨s, hs⟩ := hne hG eG
    have := c1 s
    rw [hg0, zero_mul, zero_add] at this
    exact hs ((mul_eq_zero.mp this).resolve_left hf0)
  have hg0 : g0 = 0 := by
    obtain ⟨s, hs⟩ := hne hF eF
    have := c1 s
    rw [hf0, zero_mul, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hs
  refine ⟨?_, ?_⟩
  · rw [eF, hf0, C_0, add_zero]; exact nhr_isHomogeneous_linPoly f
  · rw [eG, hg0, C_0, add_zero]; exact nhr_isHomogeneous_linPoly g

private theorem nhr_degreeOf_linPoly_pos {a : Fin 8 → K} {s : Fin 8} (hs : a s ≠ 0) :
    1 ≤ (linPoly a).degreeOf s := by
  have hm : Finsupp.single s 1 ∈ (linPoly a).support := by
    rw [mem_support_iff, coeff_linPoly]; exact hs
  simpa using monomial_le_degreeOf s hm

private theorem nhr_degreeOf_linPoly_eq_zero {a : Fin 8 → K} {s : Fin 8} (hs : a s = 0) :
    (linPoly a).degreeOf s = 0 := by
  refine Nat.le_zero.mp (degreeOf_le_iff.mpr fun m hm ↦ ?_)
  rw [mem_support_iff] at hm
  by_cases h1 : ∃ t, m = Finsupp.single t 1
  · obtain ⟨t, rfl⟩ := h1
    rw [coeff_linPoly] at hm
    by_cases hts : t = s
    · subst hts; exact absurd hs hm
    · rw [Finsupp.single_eq_of_ne (Ne.symm hts)]
  · push Not at h1
    exact absurd (nhr_coeff_linPoly_of_ne h1) hm

private theorem nhr_not_isUnit_of_totalDegree_ne_zero {F : MvPolynomial (Fin 8) K}
    (h : F.totalDegree ≠ 0) : ¬ IsUnit F := by
  intro hu
  obtain ⟨r, -, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  exact h (totalDegree_C r)

/-- **Splitting a reducible form**: a multi-affine, homogeneous quadratic, non-irreducible `P`
with `deg₇ P = 1` is `linPoly a * linPoly b` with `a₇ = 0`, `b₇ ≠ 0` and disjoint supports.
Project-local. -/
theorem exists_linPoly_mul_of_not_irreducible {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hh : P.IsHomogeneous 2) (hP0 : P ≠ 0) (h7 : P.degreeOf 7 = 1) (hred : ¬ Irreducible P) :
    ∃ a b : Fin 8 → K, a 7 = 0 ∧ b 7 ≠ 0 ∧ (∀ s, a s = 0 ∨ b s = 0) ∧
      P = linPoly a * linPoly b := by
  have hdeg : P.totalDegree = 2 := hh.totalDegree hP0
  have hPu : ¬ IsUnit P := nhr_not_isUnit_of_totalDegree_ne_zero (F := P) (by omega)
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨F, G, rfl, hFu, hGu⟩ := hred hPu
  have hF0 : F ≠ 0 := by rintro rfl; exact hP0 (zero_mul G)
  have hG0 : G ≠ 0 := by rintro rfl; exact hP0 (mul_zero F)
  have hsum := totalDegree_mul_of_isDomain hF0 hG0
  have hpos : ∀ {H : MvPolynomial (Fin 8) K}, H ≠ 0 → ¬ IsUnit H → H.totalDegree ≠ 0 := by
    intro H hH0 hHu hd
    apply hHu
    rw [totalDegree_eq_zero_iff_eq_C] at hd
    rw [hd]
    refine (Ne.isUnit fun hc ↦ hH0 ?_).map C
    rw [hd, hc, C_0]
  have hF' := hpos hF0 hFu
  have hG' := hpos hG0 hGu
  have hF1 : F.totalDegree = 1 := by omega
  have hG1 : G.totalDegree = 1 := by omega
  obtain ⟨hFh, hGh⟩ := isHomogeneous_one_of_mul hF1 hG1 hh
  set f : Fin 8 → K := fun s ↦ F.coeff (Finsupp.single s 1)
  set g : Fin 8 → K := fun s ↦ G.coeff (Finsupp.single s 1)
  have eF : F = linPoly f := eq_linPoly_of_isHomogeneous_one hFh
  have eG : G = linPoly g := eq_linPoly_of_isHomogeneous_one hGh
  have hds : ∀ s, F.degreeOf s + G.degreeOf s ≤ 1 := fun s ↦ by
    rw [← degreeOf_mul_eq hF0 hG0]; exact hP s
  have hdisj : ∀ s, f s = 0 ∨ g s = 0 := fun s ↦ by
    by_contra hc
    push Not at hc
    have h1 := nhr_degreeOf_linPoly_pos hc.1
    have h2 := nhr_degreeOf_linPoly_pos hc.2
    rw [← eF] at h1; rw [← eG] at h2
    have := hds s
    omega
  have h7s : F.degreeOf 7 + G.degreeOf 7 = 1 := by rw [← degreeOf_mul_eq hF0 hG0]; exact h7
  rcases Nat.eq_zero_or_pos (F.degreeOf 7) with hF7 | hF7
  · refine ⟨f, g, ?_, ?_, hdisj, by rw [← eF, ← eG]⟩
    · by_contra hc
      have := nhr_degreeOf_linPoly_pos hc
      rw [← eF] at this; omega
    · intro hc
      have := nhr_degreeOf_linPoly_eq_zero hc
      rw [← eG] at this; omega
  · refine ⟨g, f, ?_, ?_, fun s ↦ (hdisj s).symm, by rw [← eF, ← eG, mul_comm]⟩
    · by_contra hc
      have := nhr_degreeOf_linPoly_pos hc
      rw [← eG] at this; omega
    · intro hc
      have := nhr_degreeOf_linPoly_eq_zero hc
      rw [← eF] at this; omega

end Linear

/-! ## The reducible list -/

section RedList

/-- **Reducible homogeneous quadratic normal form**: `P = linPoly a * linPoly b` with `a₇ = 0`,
`b₇ ≠ 0`, `RankOne b`, disjoint supports, and a datum at which `linear a` is nonzero on the
eight faces computed with `linear b`. Project-local. -/
def HomQuadRedNF (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a b : Fin 8 → K, a 7 = 0 ∧ b 7 ≠ 0 ∧ RankOne b ∧ (∀ s, a s = 0 ∨ b s = 0) ∧
    P = linPoly a * linPoly b ∧
      ∃ z : Fin 11 → K, (initialOfCoords z).FacesSat (linear b) (fun F ↦ linear a F ≠ 0)

/-- The product theorem with `γ = 0`, `G = linear a`, in coordinates. -/
private theorem nhr_genericAgree_iff [Infinite K] {a b : Fin 8 → K} (ha7 : a 7 = 0)
    (hMA : PolyMA (linPoly a * linPoly b)) :
    GenericAgree (evalP (linPoly a * linPoly b)) ↔ b 7 ≠ 0 ∧ RankOne b ∧
      ∃ z : Fin 11 → K, (initialOfCoords z).FacesSat (linear b) (fun F ↦ linear a F ≠ 0) := by
  have key : evalP (linPoly a * linPoly b) = fun f ↦ linear a f * (0 + linear b f) := by
    rw [evalP_mul, evalP_linPoly, evalP_linPoly]
    simp only [zero_add]
  have hG7 : ∀ f y, linear a (update f 7 y) = linear a f := by
    intro f y
    simp [linear, update, ha7]
  have hGF : MultiAffine fun f ↦ linear a f * (0 + linear b f) := key ▸ multiAffine_evalP hMA
  rw [key, genericAgree_mul_affine_iff 0 b hG7 hGF]
  simp only [zero_add]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    obtain ⟨z, rfl⟩ := initialOfCoords_surjective v
    exact ⟨z, hv⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, hz⟩

/-- **Reducible forms: the iff** (`K` infinite; `P` multi-affine, homogeneous of degree two and
not irreducible): generic agreement iff `HomQuadRedNF P`. Not modulo the declared relation, not
N2/O2, not BHCC. -/
theorem genericAgree_iff_homQuadRedNF [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hh : P.IsHomogeneous 2) (hred : ¬ Irreducible P) :
    GenericAgree (evalP P) ↔ HomQuadRedNF P := by
  constructor
  · intro h
    obtain ⟨a, b, ha7, hb7, hdisj, rfl⟩ := exists_linPoly_mul_of_not_irreducible hP hh
      (ne_zero_of_genericAgree_evalP h) (degreeOf_seven_of_genericAgree hP h) hred
    obtain ⟨-, hr, z, hz⟩ := (nhr_genericAgree_iff ha7 hP).mp h
    exact ⟨a, b, ha7, hb7, hr, hdisj, rfl, z, hz⟩
  · rintro ⟨a, b, ha7, hb7, hr, -, rfl, z, hz⟩
    exact (nhr_genericAgree_iff ha7 hP).mpr ⟨hb7, hr, z, hz⟩

private theorem nhr_coeff_C_single (r : K) (s : Fin 8) :
    (C r : MvPolynomial (Fin 8) K).coeff (Finsupp.single s 1) = 0 := by
  rw [coeff_C, ite_eq_right]
  exact fun h ↦ (Finsupp.single_ne_zero.mpr one_ne_zero) h.symm

/-- **The listed forms are reducible** (any field). Project-local. -/
theorem not_irreducible_of_homQuadRedNF {P : MvPolynomial (Fin 8) K} (h : HomQuadRedNF P) :
    ¬ Irreducible P := by
  obtain ⟨a, b, -, hb7, -, -, rfl, z, hz⟩ := h
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
    have ha : a = 0 := funext fun s ↦ by
      rw [← coeff_linPoly a s, hr, nhr_coeff_C_single, Pi.zero_apply]
    apply hz.1
    simp [ha, linear]
  · obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
    apply hb7
    rw [← coeff_linPoly b 7, hr, nhr_coeff_C_single]

/-- **Exact reducible list** (`K` infinite; `P` multi-affine and homogeneous of degree two):
`P` is not irreducible with generic agreement iff `HomQuadRedNF P`. Not modulo the declared
relation, not N2/O2, not BHCC. -/
theorem reducible_genericAgree_iff_homQuadRedNF [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 2) :
    (¬ Irreducible P ∧ GenericAgree (evalP P)) ↔ HomQuadRedNF P :=
  ⟨fun h ↦ (genericAgree_iff_homQuadRedNF hP hh h.1).mp h.2, fun h ↦
    ⟨not_irreducible_of_homQuadRedNF h,
      (genericAgree_iff_homQuadRedNF hP hh (not_irreducible_of_homQuadRedNF h)).mpr h⟩⟩

/-- **Every homogeneous quadratic GA form** (`K` algebraically closed of characteristic `0`;
`P` multi-affine and homogeneous of degree two): generic agreement iff `HomQuadNF P` (the
irreducible list) or `HomQuadRedNF P` (the reducible list). Not modulo the declared relation,
not degree `≥ 3`, not N2/O2, not BHCC. -/
theorem genericAgree_iff_homQuad [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 2) :
    GenericAgree (evalP P) ↔ HomQuadNF P ∨ HomQuadRedNF P := by
  have : Infinite K := IsAlgClosed.instInfinite
  by_cases hi : Irreducible P
  · rw [← irreducible_genericAgree_iff_homQuadNF hP hh]
    constructor
    · exact fun h ↦ Or.inl ⟨hi, h⟩
    · rintro (h | h)
      · exact h.2
      · exact absurd hi (not_irreducible_of_homQuadRedNF h)
  · rw [genericAgree_iff_homQuadRedNF hP hh hi]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact absurd ((irreducible_genericAgree_iff_homQuadNF hP hh).mpr h).1 hi
      · exact h

end RedList

/-! ## The face condition made explicit -/

section Faces

/-- Coordinate indices of the seven known slots of the lower faces `123, 124, 134, 234`.
Project-local. -/
def lowerIdx : Fin 4 → Fin 7 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8], ![0, 1, 2, 4, 5, 7, 9], ![0, 1, 3, 4, 6, 7, 10],
    ![0, 2, 3, 4, 8, 9, 10]]

/-- Coordinate indices of the four initial slots of the upper faces shifted in directions
`1, 2, 3, 4`. Project-local. -/
def upperIdx : Fin 4 → Fin 4 → Fin 11 :=
  ![![1, 5, 6, 7], ![2, 5, 8, 9], ![3, 6, 8, 10], ![4, 7, 9, 10]]

/-- `linear a` on lower face `j`, as a linear polynomial in the eleven initial values.
Project-local. -/
def redLower (a : Fin 8 → K) (j : Fin 4) : MvPolynomial (Fin 11) K :=
  C (a 0) * X (lowerIdx j 0) + C (a 1) * X (lowerIdx j 1) + C (a 2) * X (lowerIdx j 2) +
    C (a 3) * X (lowerIdx j 3) + C (a 4) * X (lowerIdx j 4) + C (a 5) * X (lowerIdx j 5) +
      C (a 6) * X (lowerIdx j 6)

/-- The value solved from `linear b` on lower face `j`, as a polynomial. Project-local. -/
def redSolved (b : Fin 8 → K) (j : Fin 4) : MvPolynomial (Fin 11) K :=
  -(C (b 7)⁻¹ * redLower b j)

/-- `linear a` on upper face `i` computed with `linear b`, as a polynomial. Project-local. -/
def redUpper (a b : Fin 8 → K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  C (a 0) * X (upperIdx i 0) + C (a 1) * X (upperIdx i 1) + C (a 2) * X (upperIdx i 2) +
    C (a 3) * X (upperIdx i 3) + C (a 4) * redSolved b (upperLow i 0) +
      C (a 5) * redSolved b (upperLow i 1) + C (a 6) * redSolved b (upperLow i 2)

/-- Evaluation of `redLower a j` is `linear a` on lower face `j`. Project-local. -/
theorem eval_redLower (a : Fin 8 → K) (z : Fin 11 → K) (j : Fin 4) :
    eval z (redLower a j) = linear a ((initialOfCoords z).lowerFace j) := by
  fin_cases j <;>
    simp [redLower, lowerIdx, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, linear, initialOfCoords]

private theorem nhr_eval_redSolved (b : Fin 8 → K) (z : Fin 11 → K) (j : Fin 4) :
    eval z (redSolved b j) = solve (linear b) ((initialOfCoords z).lowerFace j) := by
  rw [linear_solve, redSolved, map_neg, map_mul, eval_C, eval_redLower]
  have h7 : (initialOfCoords z).lowerFace j 7 = 0 := by
    fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face]
  rw [linear, h7, div_eq_inv_mul]
  ring

/-- Evaluation of `redUpper a b i` is `linear a` on upper face `i` computed with `linear b`.
Project-local. -/
theorem eval_redUpper (a b : Fin 8 → K) (z : Fin 11 → K) (i : Fin 4) :
    eval z (redUpper a b i) = linear a ((initialOfCoords z).upperFace (linear b) i) := by
  simp only [redUpper, map_add, map_mul, eval_C, eval_X, nhr_eval_redSolved]
  fin_cases i <;>
    simp [upperIdx, upperLow, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.lowerFace, face, linear, initialOfCoords]

private theorem nhr_facesSat_iff (a b : Fin 8 → K) (z : Fin 11 → K) :
    (initialOfCoords z).FacesSat (linear b) (fun F ↦ linear a F ≠ 0) ↔
      (∀ j, eval z (redLower a j) ≠ 0) ∧ ∀ i, eval z (redUpper a b i) ≠ 0 := by
  simp only [eval_redLower, eval_redUpper, Fin.forall_fin_succ, Initial.FacesSat]
  simp [Initial.lowerFace, Initial.upperFace, and_assoc]

/-- **The face condition as eight nonzero polynomials** (`K` infinite). Project-local. -/
theorem exists_facesSat_iff [Infinite K] (a b : Fin 8 → K) :
    (∃ z : Fin 11 → K, (initialOfCoords z).FacesSat (linear b) (fun F ↦ linear a F ≠ 0)) ↔
      (∀ j, redLower a j ≠ 0) ∧ ∀ i, redUpper a b i ≠ 0 := by
  simp only [nhr_facesSat_iff]
  constructor
  · rintro ⟨z, hl, hu⟩
    exact ⟨fun j h ↦ hl j (by rw [h, map_zero]), fun i h ↦ hu i (by rw [h, map_zero])⟩
  · rintro ⟨hl, hu⟩
    have hp : (∏ j, redLower a j) * ∏ i, redUpper a b i ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hl j)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i)
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hp
    rw [map_mul, map_prod, map_prod] at hz
    exact ⟨z, fun j ↦ Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz) j (mem_univ j),
      fun i ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) i (mem_univ i)⟩

/-- **Lower faces**: `redLower a j ≠ 0` iff `a_s ≠ 0` for some `s ≠ 7`. Project-local. -/
theorem redLower_ne_zero_iff (a : Fin 8 → K) (j : Fin 4) :
    redLower a j ≠ 0 ↔ ∃ s : Fin 8, s ≠ 7 ∧ a s ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h
    simp [redLower, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
      hc 4 (by decide), hc 5 (by decide), hc 6 (by decide)]
  · rintro ⟨s, hs7, hs⟩ h0
    have key : ∀ (j : Fin 4) (t : Fin 7),
        eval (Pi.single (lowerIdx j t) 1) (redLower a j) = a t.castSucc := by
      intro j t
      fin_cases j <;> fin_cases t <;> simp [redLower, lowerIdx]
    have hz := key j (s.castPred hs7)
    rw [Fin.castSucc_castPred, h0, map_zero] at hz
    exact hs hz.symm

/-- **Explicit reducible list** (`K` infinite): `HomQuadRedNF P` iff the factor data hold with
`a ≠ 0` and the four upper-face polynomials nonzero. Project-local. -/
theorem homQuadRedNF_iff [Infinite K] {P : MvPolynomial (Fin 8) K} :
    HomQuadRedNF P ↔ ∃ a b : Fin 8 → K, a 7 = 0 ∧ b 7 ≠ 0 ∧ RankOne b ∧
      (∀ s, a s = 0 ∨ b s = 0) ∧ P = linPoly a * linPoly b ∧ (∃ s, a s ≠ 0) ∧
        ∀ i, redUpper a b i ≠ 0 := by
  have hlow : ∀ a : Fin 8 → K, a 7 = 0 → ((∀ j, redLower a j ≠ 0) ↔ ∃ s, a s ≠ 0) := by
    intro a ha7
    simp only [redLower_ne_zero_iff]
    constructor
    · intro h
      obtain ⟨s, -, hs⟩ := h 0
      exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩ _
      exact ⟨s, fun h ↦ hs (h ▸ ha7), hs⟩
  constructor
  · rintro ⟨a, b, ha7, hb7, hr, hd, hP, hz⟩
    obtain ⟨hl, hu⟩ := (exists_facesSat_iff a b).mp hz
    exact ⟨a, b, ha7, hb7, hr, hd, hP, (hlow a ha7).mp hl, hu⟩
  · rintro ⟨a, b, ha7, hb7, hr, hd, hP, hs, hu⟩
    exact ⟨a, b, ha7, hb7, hr, hd, hP, (exists_facesSat_iff a b).mpr ⟨(hlow a ha7).mpr hs, hu⟩⟩

end Faces

/-! ## The vertex factor -/

section Vertex

/-- **Upper faces for the vertex factor** `b = l e₇` (`l ≠ 0`): `redUpper a b i ≠ 0` iff one of
`a₀, a₁, a₂, a₃` is nonzero. Project-local. -/
theorem redUpper_vertex_ne_zero_iff (a : Fin 8 → K) {l : K} (_hl : l ≠ 0) (i : Fin 4) :
    redUpper a (Pi.single 7 l) i ≠ 0 ↔ (a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 ∨ a 3 ≠ 0) := by
  -- `l ≠ 0` keeps `b` a regular vertex factor; the solved values vanish for every `l`.
  have hsol : ∀ j, redSolved (Pi.single 7 l : Fin 8 → K) j = 0 := fun j ↦ by
    simp [redSolved, redLower]
  have heq : redUpper a (Pi.single 7 l) i = C (a 0) * X (upperIdx i 0) +
      C (a 1) * X (upperIdx i 1) + C (a 2) * X (upperIdx i 2) + C (a 3) * X (upperIdx i 3) := by
    simp [redUpper, hsol]
  rw [heq]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h0, h1, h2, h3⟩ := hc
    apply h
    simp [h0, h1, h2, h3]
  · intro h h0
    have key : ∀ k : Fin 4, eval (Pi.single (upperIdx i k) 1) (C (a 0) * X (upperIdx i 0) +
        C (a 1) * X (upperIdx i 1) + C (a 2) * X (upperIdx i 2) +
          C (a 3) * X (upperIdx i 3)) = a (Fin.castLE (by decide : 4 ≤ 8) k) := by
      intro k
      fin_cases i <;> fin_cases k <;> simp [upperIdx]
    rw [h0] at key
    rcases h with h | h | h | h
    · exact h (by simpa using (key 0).symm)
    · exact h (by simpa using (key 1).symm)
    · exact h (by simpa using (key 2).symm)
    · exact h (by simpa using (key 3).symm)

private theorem nhr_linPoly_single (u : Fin 8) (c : K) : linPoly (Pi.single u c) = C c * X u := by
  rw [linPoly, Finset.sum_eq_single u]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

private theorem nhr_polyMA_X_mul_X_seven {u : Fin 8} (hu : u ≠ 7) :
    PolyMA (X u * X 7 : MvPolynomial (Fin 8) K) := fun v ↦ by
  rw [degreeOf_mul_eq (X_ne_zero _) (X_ne_zero _), degreeOf_X, degreeOf_X]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hu
  all_goals omega

private theorem nhr_genericAgree_vertex_iff [Infinite K] {u : Fin 8} (hu : u ≠ 7) :
    GenericAgree (evalP (X u * X 7 : MvPolynomial (Fin 8) K)) ↔
      ∃ z : Fin 11 → K, (initialOfCoords z).FacesSat (linear (Pi.single 7 1))
        (fun F ↦ linear (Pi.single u 1) F ≠ 0) := by
  have e : (X u * X 7 : MvPolynomial (Fin 8) K) =
      linPoly (Pi.single u 1) * linPoly (Pi.single 7 1) := by
    simp [nhr_linPoly_single]
  have hMA := nhr_polyMA_X_mul_X_seven (K := K) hu
  rw [e] at hMA ⊢
  rw [nhr_genericAgree_iff (by simp [Ne.symm hu]) hMA]
  have hr : RankOne (Pi.single 7 1 : Fin 8 → K) := by simp [RankOne]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨by simp, hr, h⟩⟩

/-- **Example**: over an infinite field `X_u X₇` has generic agreement for `u ∈ {0,1,2,3}`.
Project-local. -/
theorem genericAgree_X_mul_X_seven [Infinite K] {u : Fin 8}
    (hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) :
    GenericAgree (evalP (X u * X 7 : MvPolynomial (Fin 8) K)) := by
  have hu7 : u ≠ 7 := by rcases hu with rfl | rfl | rfl | rfl <;> decide
  rw [nhr_genericAgree_vertex_iff hu7, exists_facesSat_iff]
  refine ⟨fun j ↦ (redLower_ne_zero_iff _ j).mpr ⟨u, hu7, by simp⟩,
    fun i ↦ (redUpper_vertex_ne_zero_iff _ one_ne_zero i).mpr ?_⟩
  rcases hu with rfl | rfl | rfl | rfl <;> simp

/-- **Example**: over an infinite field `X₄ X₇` has no generic agreement (the slot-4 value of
every upper face is a solved value of `X₇ = 0`). Project-local. -/
theorem not_genericAgree_X_four_mul_X_seven [Infinite K] :
    ¬ GenericAgree (evalP (X 4 * X 7 : MvPolynomial (Fin 8) K)) := by
  rw [nhr_genericAgree_vertex_iff (by decide), exists_facesSat_iff]
  intro h
  have h0 := (redUpper_vertex_ne_zero_iff (Pi.single 4 (1 : K)) one_ne_zero 0).mp (h.2 0)
  simp at h0

end Vertex

end

end IntegrableSystems.CubeType
