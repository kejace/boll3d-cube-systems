module

public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclSlot
public import IntegrableSystems.Classification.CubeTypeU0DeclModuli

/-!
# Face pairings and face cubics modulo the declared relation

Blueprint chapter `Classification_CubeTypeHomogeneousDeclFace`.

The common-orbit barrier `comOrbit_of_u0DeclEquiv` assumes that no member of the common orbit is
sign-homogeneous, and every face pairing is. Here that hypothesis is replaced by *twist closure* of
a set of representatives (`TwistClosed`, `comOrbitSet_of_u0DeclEquiv`).

* `comOrbit_or_twist_of_u0DeclStep`, `TwistClosed`, `comOrbitSet_of_u0DeclEquiv`: a declared step
  stays in the common orbit or is the checkerboard twist of a sign-homogeneous function; a
  twist-closed representative set bounds declared classes (infinite `K`).
* `coeff_cubePull_insert_of_absent`, `c_eq_zero_or_d_eq_zero_of_signHom`, `cubePull_checker_comm`:
  slot data forced by an absent slot (characteristic zero for the second), and diagonal and
  anti-diagonal data commute with the checkerboard datum `checkerMu`.
* `rhoFace`, `faceSign`, `rename_rho_homFace`, `cubePull_checker_homFace`, `homFace_twist_closed`,
  `eq_of_comOrbit_homFace`, `u0DeclEquiv_homFace_iff`, `u0DeclEquiv_homFace_same_iff`: for
  `κ, κ', l' ≠ 0` (characteristic zero), `κ · homFace l i ∼ κ' · homFace l' j` iff `l' = l` and
  `j ∈ {i, rhoFace i}`; for each `l ≠ 0` exactly the five classes
  `{0,6}, {1,8}, {2,7}, {3}, {4,5}`.
* `rhoSq`, `cubSgn`, `rename_rho_faceCub`, `cubePull_checker_faceCub`, `CubAlt`,
  `faceCub_twist_closed`, `eq_of_comOrbit_faceCub`, `u0DeclEquiv_faceCub_iff`: with all
  coefficients nonzero (characteristic zero), `faceCub k r ∼ faceCub k' r'` iff `(k', r') = (k'', t s)`
  with `t ≠ 0` and `(k'', s)` one of `(k, r)`, `(k, σ r)`, `(2 - k, r ∘ τ)`, `(2 - k, σ (r ∘ τ))`.
  The normal-form constraint `r₀ r₃ = r₁ r₂` of `HomCubNF` is not assumed.

Scope: face pairings and face cubics only; characteristic zero where stated. Not claimed: the
declared classes of the Miwa, edge and affine kinds beyond `CubeTypeU0DeclModuli`; the full-support
cubic; degrees four and five; other kinds; O2; BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — twist-closed representative sets -/

section TwistClosed

private theorem hdf_gdet_one : gdet ((1, 0, 0, 1) : K × K × K × K) ≠ 0 := by simp [gdet]

private theorem hdf_polyMA_rename {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  exact (affIn_rename (Symmetry.gen 2).injective (affIn_of_polyMA hP w)).degreeOf_le_one

/-- **A declared step stays in the common orbit or is the checkerboard twist of a
sign-homogeneous function** (infinite `K`). Project-local (chapter
`Classification_CubeTypeHomogeneousDeclFace`). -/
theorem comOrbit_or_twist_of_u0DeclStep [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0DeclStep (evalP P) (evalP P')) :
    ComOrbit P P' ∨ (SignHom (evalP P) ∧ evalP P' = twist checkerboard (evalP P)) := by
  obtain ⟨-, -, hκ | hg | hr | ht⟩ := h
  · obtain ⟨κ, hκ0, hκ⟩ := hκ
    have e : P' = C κ * P := MvPolynomial.funext fun x ↦ by
      have := congrFun hκ x
      simpa [evalP] using this
    refine Or.inl ⟨κ, hκ0, false, (1, 0, 0, 1), hdf_gdet_one, ?_⟩
    rw [e, Bool.cond_false, cubePull_id hP]
  · obtain ⟨a, b, c, d, hΔ, hg, -⟩ := hg
    refine Or.inl ⟨1, one_ne_zero, false, (a, b, c, d), hΔ, ?_⟩
    rw [eq_cubePull_of_gaugeRelG hP hP' hg, C_1, one_mul, Bool.cond_false]
  · refine Or.inl ⟨1, one_ne_zero, true, (1, 0, 0, 1), hdf_gdet_one, ?_⟩
    rw [Bool.cond_true, cubePull_id (hdf_polyMA_rename hP), C_1, one_mul]
    exact MvPolynomial.funext fun x ↦ congrFun (hr.trans (evalP_rename_gen_two P)) x
  · obtain ⟨ht, ε, -, hε⟩ := ht
    exact Or.inr ⟨⟨ε, hε⟩, ht⟩

/-- **Twist closure** of a predicate `𝓡` on polynomials: whenever `P` lies in the common orbit of
a member and is sign-homogeneous, every multi-affine `P'` evaluating to the checkerboard twist of
`P` lies in the common orbit of a member. Project-local. -/
def TwistClosed (𝓡 : MvPolynomial (Fin 8) K → Prop) : Prop :=
  ∀ R P P' : MvPolynomial (Fin 8) K, 𝓡 R → ComOrbit R P → PolyMA P → SignHom (evalP P) →
    PolyMA P' → evalP P' = twist checkerboard (evalP P) → ∃ R', 𝓡 R' ∧ ComOrbit R' P'

private theorem hdf_twist_twist (Q : (Fin 8 → K) → K) :
    twist checkerboard (twist checkerboard Q) = Q := by
  funext f
  simp only [twist]
  congr 1
  funext j
  rw [← mul_assoc]
  fin_cases j <;> simp [checkerboard]

/-- **Twist-closed representative sets bound declared classes** (infinite `K`): if every member
of `𝓡` is multi-affine and `𝓡` is twist-closed, every polynomial whose evaluation is declared-equivalent
to a member lies in the common orbit of a member. Project-local; not a classification. -/
theorem comOrbitSet_of_u0DeclEquiv [Infinite K] {𝓡 : MvPolynomial (Fin 8) K → Prop}
    (hMA : ∀ R, 𝓡 R → PolyMA R) (hcl : TwistClosed 𝓡) {R₀ P' : MvPolynomial (Fin 8) K}
    (hR₀ : 𝓡 R₀) (h : U0DeclEquiv (evalP R₀) (evalP P')) :
    ∃ R, 𝓡 R ∧ ComOrbit R P' := by
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦
    ∃ P, PolyMA P ∧ evalP P = Q ∧ ∃ R, 𝓡 R ∧ ComOrbit R P
  have key : ∀ Q Q', U0DeclEquiv Q Q' → (Φ Q ↔ Φ Q') := by
    intro Q Q' hQ
    induction hQ with
    | rel x y hs =>
      obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
      obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
      have hc := comOrbit_or_twist_of_u0DeclStep hP₁ hP₂ hs
      constructor
      · rintro ⟨P, hP, hPx, R, hR, hRP⟩
        have e : P = P₁ := MvPolynomial.funext fun f ↦ congrFun hPx f
        subst e
        rcases hc with hc | ⟨hs₁, ht⟩
        · exact ⟨P₂, hP₂, rfl, R, hR, comOrbit_trans (hMA R hR) hRP hc⟩
        · exact ⟨P₂, hP₂, rfl, hcl R P P₂ hR hRP hP hs₁ hP₂ ht⟩
      · rintro ⟨P, hP, hPy, R, hR, hRP⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        rcases hc with hc | ⟨hs₁, ht⟩
        · exact ⟨P₁, hP₁, rfl, R, hR, comOrbit_trans (hMA R hR) hRP (comOrbit_symm hP₁ hc)⟩
        · have hs₂ : SignHom (evalP P) := by
            rw [ht]; exact signHom_twist checkerboard hs₁
          exact ⟨P₁, hP₁, rfl, hcl R P P₁ hR hRP hP hs₂ hP₁ (by rw [ht, hdf_twist_twist])⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨P'', hP'', he, hc⟩ := (key _ _ h).mp ⟨R₀, hMA R₀ hR₀, rfl, R₀, hR₀,
    comOrbit_refl (hMA R₀ hR₀)⟩
  have e : P'' = P' := MvPolynomial.funext fun f ↦ congrFun he f
  exact e ▸ hc

end TwistClosed

/-! ## Project-local Mathlib supplement — slot data forced by an absent slot -/

section Absent

/-- **An absent slot forces a triangular relation**: if every squarefree coefficient of `P`
containing the slot `r` vanishes, then `d · c_{T ∪ {r}} = c · c_T` for the pullback by `μ` with
`μ r = (a, b, c, d)` and `r ∉ T`. Project-local. -/
theorem coeff_cubePull_insert_of_absent (P : MvPolynomial (Fin 8) K)
    (μ : Fin 8 → K × K × K × K) {r : Fin 8}
    (hr : ∀ S : Finset (Fin 8), r ∈ S → P.coeff (Multiaffine.squarefreeExponent S) = 0)
    {T : Finset (Fin 8)} (hT : r ∉ T) :
    (μ r).2.2.2 * (cubePull P μ).coeff (Multiaffine.squarefreeExponent (insert r T)) =
      (μ r).2.2.1 * (cubePull P μ).coeff (Multiaffine.squarefreeExponent T) := by
  have h := coeff_cubePull_slot P μ hT
  rw [Finset.sum_eq_zero fun S hS ↦ by rw [hr S (Finset.mem_filter.mp hS).2, zero_mul],
    mul_zero] at h
  exact sub_eq_zero.mp h

private theorem hdf_cubePull_zero (μ : Fin 8 → K × K × K × K) :
    cubePull (0 : MvPolynomial (Fin 8) K) μ = 0 := by
  simp [cubePull]

/-- A nonzero multi-affine polynomial has a nonzero squarefree coefficient. -/
private theorem hdf_exists_coeff_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : P ≠ 0) : ∃ T : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent T) ≠ 0 := by
  by_contra h
  push Not at h
  refine h0 ?_
  rw [← cubePull_id hP]
  simp [cubePull, h]

/-- A pullback by a common invertible datum of a nonzero multi-affine polynomial is nonzero. -/
private theorem hdf_cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (h0 : P ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) : cubePull P (fun _ ↦ g) ≠ 0 := by
  intro h
  have e := cubePull_cubePull hP (fun _ ↦ g) (fun _ ↦ gadj g)
  have hs := cubePull_scalar_all hP (fun _ ↦ gdet g)
  simp only [gmul_gadj] at e
  rw [← e, h, hdf_cubePull_zero] at hs
  simp only [prod_const, card_univ, Fintype.card_fin] at hs
  rcases mul_eq_zero.mp hs.symm with h1 | h1
  · exact pow_ne_zero 8 hg (C_eq_zero.mp h1)
  · exact h0 h1

/-- **Sign-homogeneous pullbacks of a polynomial with an absent slot** (characteristic zero): if
`κ · cubePull P g` is sign-homogeneous, `P ≠ 0` multi-affine with the slot `r` absent,
`gdet g ≠ 0` and `κ ≠ 0`, then `g = (a, b, c, d)` has `c = 0` or `d = 0`. Project-local. -/
theorem c_eq_zero_or_d_eq_zero_of_signHom [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP0 : P ≠ 0) {r : Fin 8}
    (hr : ∀ S : Finset (Fin 8), r ∈ S → P.coeff (Multiaffine.squarefreeExponent S) = 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull P (fun _ ↦ g)))) : g.2.2.1 = 0 ∨ g.2.2.2 = 0 := by
  by_contra hcd
  push Not at hcd
  obtain ⟨hc, hd⟩ := hcd
  have habs := fun T (hT : r ∉ T) ↦ coeff_cubePull_insert_of_absent P (fun _ ↦ g) hr hT
  obtain ⟨T, hT⟩ := hdf_exists_coeff_ne_zero (polyMA_cubePull P _) (hdf_cubePull_ne_zero hP hP0 hg)
  obtain ⟨T', hrT', h1, h2⟩ : ∃ T' : Finset (Fin 8), r ∉ T' ∧
      (cubePull P (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T') ≠ 0 ∧
      (cubePull P (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent (insert r T')) ≠ 0 := by
    by_cases hrT : r ∈ T
    · have hi : insert r (T.erase r) = T := Finset.insert_erase hrT
      have e := habs (T.erase r) (Finset.notMem_erase r T)
      rw [hi] at e
      refine ⟨T.erase r, Finset.notMem_erase r T, fun h0 ↦ ?_, by rwa [hi]⟩
      rw [h0, mul_zero] at e
      exact hT ((mul_eq_zero.mp e).resolve_left hd)
    · have e := habs T hrT
      refine ⟨T, hrT, hT, fun h0 ↦ ?_⟩
      rw [h0, mul_zero] at e
      exact hT ((mul_eq_zero.mp e.symm).resolve_left hc)
  obtain ⟨ε, hε⟩ := hs
  have hMA : PolyMA (C κ * cubePull P (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have t1 := coeff_signHom hMA hε T'
  have t2 := coeff_signHom hMA hε (insert r T')
  rw [coeff_C_mul] at t1 t2
  rw [Finset.card_insert_of_notMem hrT', pow_succ] at t2
  have e1 : (-1 : K) ^ T'.card = ε :=
    mul_right_cancel₀ (mul_ne_zero hκ h1) (by linear_combination t1)
  have e2 : (-1 : K) ^ T'.card * -1 = ε :=
    mul_right_cancel₀ (mul_ne_zero hκ h2) (by linear_combination t2)
  have h3 : (2 : K) * (-1) ^ T'.card = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact two_ne_zero h4
  · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h4

/-- **The checkerboard datum** `(χ_k, 0, 0, 1)`, with `χ = checkerboard`: its cube pullback is the
checkerboard twist (`twist_evalP_eq_evalP_cubePull`). Project-local. -/
def checkerMu : Fin 8 → K × K × K × K := fun k ↦ (checkerboard k, 0, 0, 1)

private theorem hdf_prod_checkerboard : ∏ k : Fin 8, (checkerboard k : K) = 1 := by
  simp [Fin.prod_univ_eight, checkerboard]

/-- **Diagonal and anti-diagonal data commute with the checkerboard datum**: for multi-affine `P`
and `g = (a, 0, 0, d)` or `g = (0, b, c, 0)`, pulling back by `g` then by `checkerMu` equals
pulling back by `checkerMu` then by `g`. Project-local. -/
theorem cubePull_checker_comm {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g : K × K × K × K} (hg : (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0)) :
    cubePull (cubePull P (fun _ ↦ g)) checkerMu =
      cubePull (cubePull P checkerMu) (fun _ ↦ g) := by
  rw [cubePull_cubePull hP, cubePull_cubePull hP]
  obtain ⟨a, b, c, d⟩ := g
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1 h2
    congr 1
    funext k
    simp only [gmul, checkerMu]
    ext <;> simp; ring
  · simp only at h1 h2
    subst h1 h2
    have e : (fun k ↦ gmul (checkerMu k) ((0 : K), b, c, (0 : K))) = fun k ↦
        gmul ((fun k ↦ gmul ((0 : K), b, c, (0 : K)) (checkerMu k)) k)
          ((fun k : Fin 8 ↦ ((checkerboard k : K), (0 : K), (0 : K), (checkerboard k : K))) k) := by
      funext k
      fin_cases k <;> simp [gmul, checkerMu, checkerboard]
    rw [e, ← cubePull_cubePull hP (fun k ↦ gmul ((0 : K), b, c, (0 : K)) (checkerMu k))
      (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (checkerboard k : K))),
      cubePull_scalar_all (polyMA_cubePull _ _), hdf_prod_checkerboard, C_1, one_mul]

end Absent

/-! ## Project-local Mathlib supplement — face pairings modulo the declared relation -/

section FacePair

/-- **The reversal on face-pairing indices**: `ρ = Symmetry.gen 2` sends `homFace l i` to
`homFace l (rhoFace i)` (orbits `{0,6}, {1,8}, {2,7}, {3}, {4,5}`). Project-local. -/
def rhoFace : Fin 9 → Fin 9 := ![6, 8, 7, 3, 5, 4, 0, 2, 1]

/-- `rhoFace` is an involution. Project-local. -/
theorem rhoFace_rhoFace (i : Fin 9) : rhoFace (rhoFace i) = i := by
  fin_cases i <;> rfl

/-- **The checkerboard sign of a face pairing**: `+1` on the diagonal pairings `0, 3, 6`, `-1` on
the others. Project-local. -/
def faceSign : Fin 9 → K := ![1, -1, -1, 1, -1, -1, 1, -1, -1]

private theorem hdf_faceSign_ne_zero (i : Fin 9) : (faceSign i : K) ≠ 0 := by
  fin_cases i <;> simp [faceSign]

/-- The partner of `7` in the face pairing `i`. -/
private def hdfU : Fin 9 → Fin 8 := ![1, 4, 5, 2, 4, 6, 3, 5, 6]

/-- The support `{u, 7}` of the first monomial of `homFace l i`. -/
private def hdfP1 (i : Fin 9) : Finset (Fin 8) := {hdfU i, 7}

/-- The support `{v, w}` of the second monomial of `homFace l i`. -/
private def hdfP2 : Fin 9 → Finset (Fin 8) :=
  ![{4, 5}, {1, 5}, {1, 4}, {4, 6}, {2, 6}, {2, 4}, {5, 6}, {3, 6}, {3, 5}]

private theorem hdf_homFace_eq (l : K) (i : Fin 9) :
    homFace l i = (∏ k ∈ hdfP1 i, X k) + C l * ∏ k ∈ hdfP2 i, X k := by
  fin_cases i <;> simp [homFace, hdfP1, hdfP2, hdfU] <;> ring

private theorem hdf_coeff_homFace (l : K) (i : Fin 9) (S : Finset (Fin 8)) :
    (homFace l i).coeff (Multiaffine.squarefreeExponent S) =
      (if hdfP1 i = S then 1 else 0) + (if hdfP2 i = S then l else 0) := by
  rw [hdf_homFace_eq]
  simp [Multiaffine.prod_X_eq_monomial, C_mul_monomial, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hdf_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  intro v
  fin_cases i <;>
  · refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le v _ _).trans (by fin_cases v <;> simp [degreeOf_X])
    · exact (degreeOf_mul_le v _ _).trans
        ((Nat.add_le_add_right (degreeOf_C_mul_le _ v l) _).trans
          (by fin_cases v <;> simp [degreeOf_X]))

private theorem hdf_P1_ne_P2 (i j : Fin 9) : hdfP1 i ≠ hdfP2 j := by
  revert i j; decide

private theorem hdf_homFace_ne_zero (l : K) (i : Fin 9) : homFace l i ≠ 0 := by
  intro h
  have e := hdf_coeff_homFace l i (hdfP1 i)
  rw [ite_eq_left rfl, ite_eq_right (hdf_P1_ne_P2 i i).symm, h] at e
  simp at e

/-- Slot `0` is absent from every face pairing. -/
private theorem hdf_absent_homFace (l : K) (i : Fin 9) (S : Finset (Fin 8)) (hS : (0 : Fin 8) ∈ S) :
    (homFace l i).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  have h1 : (0 : Fin 8) ∉ hdfP1 i := by fin_cases i <;> decide
  have h2 : (0 : Fin 8) ∉ hdfP2 i := by fin_cases i <;> decide
  rw [hdf_coeff_homFace, ite_eq_right fun e ↦ h1 (by rw [e]; exact hS),
    ite_eq_right fun e ↦ h2 (by rw [e]; exact hS), add_zero]

/-- The slot product of the coefficient formula of `coeff_cubePull`. -/
private def hdfPi (μ : Fin 8 → K × K × K × K) (S T : Finset (Fin 8)) : K :=
  ∏ k, (if k ∈ S then (if k ∈ T then (μ k).1 else (μ k).2.1)
    else (if k ∈ T then (μ k).2.2.1 else (μ k).2.2.2))

private theorem hdf_coeff_pull_homFace (l : K) (i : Fin 9) (μ : Fin 8 → K × K × K × K)
    (T : Finset (Fin 8)) :
    (cubePull (homFace l i) μ).coeff (Multiaffine.squarefreeExponent T) =
      hdfPi μ (hdfP1 i) T + l * hdfPi μ (hdfP2 i) T := by
  rw [coeff_cubePull]
  simp only [hdf_coeff_homFace, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, hdfPi]

/-- A diagonal datum `(a, 0, 0, d)` only keeps the diagonal of the coefficient formula. -/
private theorem hdf_pi_diag (a d : K) (S T : Finset (Fin 8)) :
    hdfPi (fun _ ↦ (a, 0, 0, d)) S T = if S = T then a ^ S.card * d ^ Sᶜ.card else 0 := by
  split_ifs with h
  · subst h
    rw [hdfPi, ← prod_mul_prod_compl S]
    congr 1
    · rw [← prod_const]; exact prod_congr rfl fun k hk ↦ by simp [hk]
    · rw [← prod_const]; exact prod_congr rfl fun k hk ↦ by simp [mem_compl.mp hk]
  · have : ∃ k, ¬ (k ∈ S ↔ k ∈ T) := by
      by_contra hne
      push Not at hne
      exact h (Finset.ext hne)
    obtain ⟨k, hk⟩ := this
    rw [hdfPi, prod_eq_zero (mem_univ k)]
    by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp_all

private theorem hdf_coeff_c0 (l a b d : K) (i : Fin 9) :
    (cubePull (homFace l i) (fun _ ↦ (a, b, 0, d))).coeff
        (Multiaffine.squarefreeExponent {hdfU i}) = a * b * d ^ 6 ∧
      (cubePull (homFace l i) (fun _ ↦ (a, b, 0, d))).coeff
        (Multiaffine.squarefreeExponent (hdfP1 i)) = a ^ 2 * d ^ 6 := by
  rw [hdf_coeff_pull_homFace, hdf_coeff_pull_homFace]
  constructor <;> fin_cases i <;> simp [hdfPi, Fin.prod_univ_eight, hdfP1, hdfP2, hdfU] <;> ring

private theorem hdf_coeff_d0 (l a b c : K) (i : Fin 9) :
    (cubePull (homFace l i) (fun _ ↦ (a, b, c, 0))).coeff
        (Multiaffine.squarefreeExponent (hdfP1 i)ᶜ) = b ^ 2 * c ^ 6 ∧
      (cubePull (homFace l i) (fun _ ↦ (a, b, c, 0))).coeff
        (Multiaffine.squarefreeExponent (univ.erase 7)) = a * b * c ^ 6 := by
  rw [hdf_coeff_pull_homFace, hdf_coeff_pull_homFace]
  constructor <;> fin_cases i <;> simp [hdfPi, Fin.prod_univ_eight, hdfP1, hdfP2, hdfU] <;> ring

/-- Sign-homogeneity: a nonzero even coefficient kills every odd coefficient (char 0). -/
private theorem hdf_odd_zero [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {ε : K}
    (hε : ∀ f, evalP P (fun j ↦ -f j) = ε * evalP P f) {T₁ T₂ : Finset (Fin 8)}
    (h1 : Even T₁.card) (h2 : Odd T₂.card)
    (hc : P.coeff (Multiaffine.squarefreeExponent T₁) ≠ 0) :
    P.coeff (Multiaffine.squarefreeExponent T₂) = 0 := by
  have t1 := coeff_signHom hP hε T₁
  have t2 := coeff_signHom hP hε T₂
  rw [h1.neg_one_pow, one_mul] at t1
  rw [h2.neg_one_pow] at t2
  have e : ε = 1 := (mul_right_cancel₀ hc (by linear_combination t1)).symm
  rw [e] at t2
  have : (2 : K) * P.coeff (Multiaffine.squarefreeExponent T₂) = 0 := by linear_combination -t2
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- The sign-homogeneous members of the common orbit of a face pairing have diagonal or
anti-diagonal data. -/
private theorem hdf_homFace_diag [CharZero K] {l κ : K} (hκ : κ ≠ 0) {g : K × K × K × K}
    (hg : gdet g ≠ 0) (i : Fin 9)
    (hs : SignHom (evalP (C κ * cubePull (homFace l i) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
  have hcd := c_eq_zero_or_d_eq_zero_of_signHom (hdf_polyMA_homFace l i)
    (hdf_homFace_ne_zero l i) (hdf_absent_homFace l i) hg hκ hs
  obtain ⟨ε, hε⟩ := hs
  have hMA : PolyMA (C κ * cubePull (homFace l i) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  obtain ⟨a, b, c, d⟩ := g
  simp only [gdet] at hg hcd
  rcases hcd with hc | hd
  · subst hc
    have hd : d ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have ha : a ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    obtain ⟨c1, c2⟩ := hdf_coeff_c0 l a b d i
    have h1 : Even (hdfP1 i).card := by fin_cases i <;> decide
    have h0 := hdf_odd_zero hMA hε h1 (T₂ := {hdfU i}) (by simp)
      (by rw [coeff_C_mul, c2]; simp [hκ, ha, hd])
    rw [coeff_C_mul, c1] at h0
    left
    refine ⟨?_, rfl⟩
    simpa [hκ, ha, hd] using h0
  · subst hd
    have hb : b ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hc : c ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    obtain ⟨c1, c2⟩ := hdf_coeff_d0 l a b c i
    have h1 : Even (hdfP1 i)ᶜ.card := by fin_cases i <;> decide
    have h0 := hdf_odd_zero hMA hε h1 (T₂ := univ.erase 7) (by decide)
      (by rw [coeff_C_mul, c1]; simp [hκ, hb, hc])
    rw [coeff_C_mul, c2] at h0
    right
    refine ⟨?_, rfl⟩
    simpa [hκ, hb, hc] using h0

/-- **The reversal on face pairings**: `rename ρ (homFace l i) = homFace l (rhoFace i)`, over
every field. Project-local. -/
theorem rename_rho_homFace (l : K) (i : Fin 9) :
    rename (Symmetry.gen 2) (homFace l i) = homFace l (rhoFace i) := by
  fin_cases i <;> (simp [homFace, rhoFace, Symmetry.gen, Symmetry.genFun]; try ring)

/-- A pullback by `(s_k, 0, 0, 1)` of a multi-affine polynomial is the substitution
`X_k ↦ s_k X_k`. -/
private theorem hdf_cubePull_scale {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (s : Fin 8 → K) : cubePull P (fun k ↦ (s k, 0, 0, 1)) = aeval (fun k ↦ C (s k) * X k) P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

/-- **The checkerboard twist on face pairings**: `cubePull (homFace l i) checkerMu` is
`faceSign i · homFace l i`, over every field. Project-local. -/
theorem cubePull_checker_homFace (l : K) (i : Fin 9) :
    cubePull (homFace l i) checkerMu = C (faceSign i) * homFace l i := by
  rw [show (checkerMu : Fin 8 → K × K × K × K) = fun k ↦ (checkerboard k, 0, 0, 1) from rfl,
    hdf_cubePull_scale (hdf_polyMA_homFace l i)]
  fin_cases i <;> simp [homFace, checkerboard, faceSign] <;> ring

/-- The source of a common-orbit datum of a member of `{homFace l i, homFace l (rhoFace i)}`. -/
private theorem hdf_cond_homFace (l : K) {i : Fin 9} {R : MvPolynomial (Fin 8) K}
    (hR : R = homFace l i ∨ R = homFace l (rhoFace i)) (e : Bool) :
    ∃ i', (i' = i ∨ i' = rhoFace i) ∧ cond e (rename (Symmetry.gen 2) R) R = homFace l i' := by
  rcases hR with rfl | rfl <;> cases e
  · exact ⟨i, Or.inl rfl, rfl⟩
  · exact ⟨rhoFace i, Or.inr rfl, rename_rho_homFace l i⟩
  · exact ⟨rhoFace i, Or.inr rfl, rfl⟩
  · exact ⟨i, Or.inl rfl, by rw [Bool.cond_true, rename_rho_homFace, rhoFace_rhoFace]⟩

/-- **Twist closure for face pairings** (characteristic zero): the predicate
`R = homFace l i ∨ R = homFace l (rhoFace i)` is twist-closed. Project-local. -/
theorem homFace_twist_closed [CharZero K] (l : K) (i : Fin 9) :
    TwistClosed (fun R ↦ R = homFace l i ∨ R = homFace l (rhoFace i)) := by
  intro R P P' hR hRP hPMA hsign hP' ht
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hRP
  obtain ⟨i', hi', hsrc⟩ := hdf_cond_homFace l hR e
  rw [hsrc] at hsign hPMA ht
  have hdiag := hdf_homFace_diag hκ hg i' hsign
  have hP'eq : P' = C (κ * faceSign i') * cubePull (homFace l i') (fun _ ↦ g) := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrFun (ht.trans (twist_evalP_eq_evalP_cubePull hPMA checkerboard)) x
    simp only [evalP] at h1
    rw [h1, show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
      cubePull_C_mul, cubePull_checker_comm (hdf_polyMA_homFace l i') hdiag,
      cubePull_checker_homFace, cubePull_C_mul, ← mul_assoc, ← C_mul]
  refine ⟨homFace l i', ?_, κ * faceSign i', mul_ne_zero hκ (hdf_faceSign_ne_zero i'), false, g,
    hg, by rw [hP'eq, Bool.cond_false]⟩
  rcases hi' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem hdf_P1_eq_P2_eq (i j : Fin 9) (h1 : hdfP1 i = hdfP1 j) (h2 : hdfP2 i = hdfP2 j) :
    j = i := by
  revert i j; decide

private theorem hdf_ins_ne (i j : Fin 9) :
    insert (0 : Fin 8) (hdfP1 j) ≠ hdfP1 i ∧ insert (0 : Fin 8) (hdfP1 j) ≠ hdfP2 i ∧
      ({hdfU i} : Finset (Fin 8)) ≠ hdfP1 j ∧ ({hdfU i} : Finset (Fin 8)) ≠ hdfP2 j ∧
      (0 : Fin 8) ∉ hdfP1 j := by
  revert i j; decide

/-- **The common orbit of a face pairing meets the face pairings in its reversal orbit**: if
`ComOrbit (homFace l i) (κ' · homFace l' j)` with `κ', l' ≠ 0`, then `l' = l` and
`j ∈ {i, rhoFace i}`. Any field. Project-local. -/
theorem eq_of_comOrbit_homFace {l l' κ' : K} (hl' : l' ≠ 0) (hκ' : κ' ≠ 0) {i j : Fin 9}
    (h : ComOrbit (homFace l i) (C κ' * homFace l' j)) : l' = l ∧ (j = i ∨ j = rhoFace i) := by
  obtain ⟨κ, hκ, e, g, hg, hE⟩ := h
  obtain ⟨i', hi', hsrc⟩ := hdf_cond_homFace l (Or.inl rfl : homFace l i = homFace l i ∨ _) e
  rw [hsrc] at hE
  have hco : ∀ T : Finset (Fin 8), κ' * (homFace l' j).coeff (Multiaffine.squarefreeExponent T) =
      κ * (cubePull (homFace l i') (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T) := by
    intro T
    have := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent T)) hE
    simpa only [coeff_C_mul] using this
  obtain ⟨n1, n2, n3, n4, n5⟩ := hdf_ins_ne i' j
  obtain ⟨a, b, c, d⟩ := g
  -- `c = 0`
  have habs := coeff_cubePull_insert_of_absent (homFace l i') (fun _ ↦ (a, b, c, d))
    (hdf_absent_homFace l i') n5
  have k1 := hco (insert 0 (hdfP1 j))
  have k2 := hco (hdfP1 j)
  rw [hdf_coeff_homFace, ite_eq_right (hdf_ins_ne j j).1.symm, ite_eq_right (hdf_ins_ne j j).2.1.symm] at k1
  rw [hdf_coeff_homFace, ite_eq_left rfl, ite_eq_right (hdf_P1_ne_P2 j j).symm] at k2
  simp only at habs
  have hins : (cubePull (homFace l i') (fun _ ↦ (a, b, c, d))).coeff
      (Multiaffine.squarefreeExponent (insert 0 (hdfP1 j))) = 0 := by
    have := k1.symm
    simp only [add_zero, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hκ
  rw [hins, mul_zero] at habs
  have hc : c = 0 := by
    have hne : (cubePull (homFace l i') (fun _ ↦ (a, b, c, d))).coeff
        (Multiaffine.squarefreeExponent (hdfP1 j)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at k2; exact hκ' (by simpa using k2)
    exact (mul_eq_zero.mp habs.symm).resolve_right hne
  subst hc
  simp only [gdet, mul_zero, sub_zero] at hg
  have ha : a ≠ 0 := left_ne_zero_of_mul hg
  have hd : d ≠ 0 := right_ne_zero_of_mul hg
  -- `b = 0`
  have k3 := hco {hdfU i'}
  rw [hdf_coeff_homFace, ite_eq_right n3.symm, ite_eq_right n4.symm, (hdf_coeff_c0 l a b d i').1] at k3
  have hb : b = 0 := by
    have : κ * a * d ^ 6 * b = 0 := by linear_combination -k3
    exact (mul_eq_zero.mp this).resolve_left (by simp [hκ, ha, hd])
  subst hb
  -- compare the two monomials of the target
  have k4 := hco (hdfP1 j)
  have k5 := hco (hdfP2 j)
  rw [hdf_coeff_pull_homFace, hdf_pi_diag, hdf_pi_diag, hdf_coeff_homFace, ite_eq_left rfl,
    ite_eq_right (hdf_P1_ne_P2 j j).symm, ite_eq_right (hdf_P1_ne_P2 j i').symm] at k4
  rw [hdf_coeff_pull_homFace, hdf_pi_diag, hdf_pi_diag, hdf_coeff_homFace, ite_eq_left rfl,
    ite_eq_right (hdf_P1_ne_P2 j j), ite_eq_right (hdf_P1_ne_P2 i' j)] at k5
  by_cases e1 : hdfP1 i' = hdfP1 j
  · by_cases e2 : hdfP2 i' = hdfP2 j
    · have hj := hdf_P1_eq_P2_eq i' j e1 e2
      subst hj
      rw [ite_eq_left rfl] at k4 k5
      simp only [mul_zero, add_zero, zero_add] at k4 k5
      refine ⟨?_, hi'⟩
      have hm : κ * (a ^ (hdfP1 j).card * d ^ (hdfP1 j)ᶜ.card) ≠ 0 := by simp [hκ, ha, hd]
      have hk : κ' = κ * (a ^ (hdfP1 j).card * d ^ (hdfP1 j)ᶜ.card) := by linear_combination k4
      have hp : (hdfP2 j).card = (hdfP1 j).card := by fin_cases j <;> decide
      rw [hp] at k5
      have hp' : (hdfP2 j)ᶜ.card = (hdfP1 j)ᶜ.card := by fin_cases j <;> decide
      rw [hp'] at k5
      rw [hk] at k5
      have : κ * (a ^ (hdfP1 j).card * d ^ (hdfP1 j)ᶜ.card) * (l' - l) = 0 := by
        linear_combination k5
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hm)
    · rw [ite_eq_right e2] at k5
      simp only [mul_zero, add_zero, zero_add] at k5
      exact absurd k5 (mul_ne_zero hκ' hl')
  · rw [ite_eq_right e1] at k4
    simp only [mul_zero, add_zero, mul_one] at k4
    exact absurd k4 hκ'

/-- A nonzero scalar is one declared step. -/
private theorem hdf_u0DeclEquiv_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {κ : K}
    (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  have hP' : PolyMA (C κ * P) := fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP hP',
    Or.inl ⟨κ, hκ, ?_⟩⟩
  funext f
  simp [evalP]

/-- One reversal step is a declared equivalence of the evaluations. -/
private theorem hdf_u0DeclEquiv_rename_rho {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    U0DeclEquiv (evalP P) (evalP (rename (Symmetry.gen 2) P)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP (hdf_polyMA_rename hP),
    Or.inr (Or.inr (Or.inl (by rw [← evalP_rename_gen_two])))⟩

/-- **Face pairings modulo the declared relation** (characteristic zero): for `κ, κ', l' ≠ 0`,
`κ · homFace l i` and `κ' · homFace l' j` are declared-equivalent iff `l' = l` and
`j ∈ {i, rhoFace i}`. Project-local; the face-pairing kind only, not O2 or BHCC. -/
theorem u0DeclEquiv_homFace_iff [CharZero K] {κ κ' l l' : K} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (hl' : l' ≠ 0) (i j : Fin 9) :
    U0DeclEquiv (evalP (C κ * homFace l i)) (evalP (C κ' * homFace l' j)) ↔
      l' = l ∧ (j = i ∨ j = rhoFace i) := by
  constructor
  · intro h
    have h' : U0DeclEquiv (evalP (homFace l i)) (evalP (C κ' * homFace l' j)) :=
      Relation.EqvGen.trans _ _ _ (hdf_u0DeclEquiv_C_mul (hdf_polyMA_homFace l i) hκ) h
    obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv
      (𝓡 := fun R ↦ R = homFace l i ∨ R = homFace l (rhoFace i))
      (fun R hR ↦ by rcases hR with rfl | rfl <;> exact hdf_polyMA_homFace _ _)
      (homFace_twist_closed l i) (Or.inl rfl) h'
    rcases hR with rfl | rfl
    · exact eq_of_comOrbit_homFace hl' hκ' hc
    · obtain ⟨hl, hj⟩ := eq_of_comOrbit_homFace hl' hκ' hc
      refine ⟨hl, ?_⟩
      rw [rhoFace_rhoFace] at hj
      exact hj.symm
  · rintro ⟨rfl, hj⟩
    have hmid : U0DeclEquiv (evalP (homFace l' i)) (evalP (homFace l' j)) := by
      rcases hj with rfl | rfl
      · exact Relation.EqvGen.refl _
      · rw [← rename_rho_homFace]
        exact hdf_u0DeclEquiv_rename_rho (hdf_polyMA_homFace l' i)
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hdf_u0DeclEquiv_C_mul (hdf_polyMA_homFace l' i) hκ))
      (Relation.EqvGen.trans _ _ _ hmid (hdf_u0DeclEquiv_C_mul (hdf_polyMA_homFace l' j) hκ'))

/-- **Five classes for each parameter** (characteristic zero, `l ≠ 0`): `homFace l i` and
`homFace l j` are declared-equivalent iff `j ∈ {i, rhoFace i}`; the classes are
`{0,6}, {1,8}, {2,7}, {3}, {4,5}`. Project-local; the face-pairing kind only. -/
theorem u0DeclEquiv_homFace_same_iff [CharZero K] {l : K} (hl : l ≠ 0) (i j : Fin 9) :
    U0DeclEquiv (evalP (homFace l i)) (evalP (homFace l j)) ↔ (j = i ∨ j = rhoFace i) := by
  have h := u0DeclEquiv_homFace_iff (κ := 1) (κ' := 1) (l := l) one_ne_zero one_ne_zero hl i j
  simp only [C_1, one_mul, true_and] at h
  exact h

end FacePair

/-! ## Project-local Mathlib supplement — face cubics modulo the declared relation -/

section FaceCub

/-- **The reversal on squares**: `ρ` sends the square `U_{k+1}` to `U_{3-k}` (`k ↦ 2 - k`).
Project-local. -/
def rhoSq : Fin 3 → Fin 3 := ![2, 1, 0]

/-- `rhoSq` is an involution. Project-local. -/
theorem rhoSq_rhoSq (k : Fin 3) : rhoSq (rhoSq k) = k := by
  fin_cases k <;> rfl

/-- **The checkerboard sign on face-cubic coefficients**: `σ r = (-r₀, r₁, r₂, -r₃)`.
Project-local. -/
def cubSgn (r : Fin 4 → K) : Fin 4 → K := ![-r 0, r 1, r 2, -r 3]

private theorem hdf_cubSgn_cubSgn (r : Fin 4 → K) : cubSgn (cubSgn r) = r := by
  funext i; fin_cases i <;> simp [cubSgn]

private theorem hdf_cubSgn_comm (r : Fin 4 → K) :
    cubSgn r ∘ Equiv.swap 1 2 = cubSgn (r ∘ Equiv.swap 1 2) := by
  funext i; fin_cases i <;> simp [cubSgn, Equiv.swap_apply_of_ne_of_ne]

private theorem hdf_cubSgn_swap (r : Fin 4 → K) :
    cubSgn (r ∘ Equiv.swap 1 2) ∘ Equiv.swap 1 2 = cubSgn r := by
  rw [← hdf_cubSgn_comm]
  funext i; simp [Equiv.swap_apply_self]

omit [Field K] in
private theorem hdf_swap_swap (r : Fin 4 → K) : (r ∘ Equiv.swap 1 2) ∘ Equiv.swap 1 2 = r := by
  funext i; simp [Equiv.swap_apply_self]

/-- The four terms of the cubic face form. -/
private theorem hdf_faceCub_expand (k : Fin 3) (r : Fin 4 → K) :
    faceCub k r =
      C (r 0) * (X (sqEmb k 1) * X (sqEmb k 2) * X (sqEmb k 3)) +
      C (r 1) * (X (sqEmb k 0) * X (sqEmb k 2) * X (sqEmb k 3)) +
      C (r 2) * (X (sqEmb k 0) * X (sqEmb k 1) * X (sqEmb k 3)) +
      C (r 3) * (X (sqEmb k 0) * X (sqEmb k 1) * X (sqEmb k 2)) := by
  rw [faceCub, Fin.sum_univ_four,
    show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
    show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
    show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
  simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    Finset.prod_singleton]
  ring

/-- The support of the `i`-th monomial of `faceCub k r` (the square minus its `i`-th slot). -/
private def hdfM : Fin 3 → Fin 4 → Finset (Fin 8) :=
  ![![{4, 5, 7}, {1, 5, 7}, {1, 4, 7}, {1, 4, 5}], ![{4, 6, 7}, {2, 6, 7}, {2, 4, 7}, {2, 4, 6}],
    ![{5, 6, 7}, {3, 6, 7}, {3, 5, 7}, {3, 5, 6}]]

private theorem hdf_faceCub_eq (k : Fin 3) (r : Fin 4 → K) :
    faceCub k r = ∑ i, C (r i) * ∏ x ∈ hdfM k i, X x := by
  rw [hdf_faceCub_expand, Fin.sum_univ_four]
  fin_cases k <;> simp [hdfM, sqEmb] <;> ring

private theorem hdf_coeff_faceCub (k : Fin 3) (r : Fin 4 → K) (S : Finset (Fin 8)) :
    (faceCub k r).coeff (Multiaffine.squarefreeExponent S) =
      ∑ i, if hdfM k i = S then r i else 0 := by
  rw [hdf_faceCub_eq]
  simp [Multiaffine.prod_X_eq_monomial, C_mul_monomial, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem hdf_M_inj (k k' : Fin 3) (i i' : Fin 4) (h : hdfM k i = hdfM k' i') :
    k = k' ∧ i = i' := by
  revert k k' i i'; decide

private theorem hdf_card_M (k : Fin 3) (i : Fin 4) :
    (hdfM k i).card = 3 ∧ (hdfM k i)ᶜ.card = 5 := by
  revert k i; decide

private theorem hdf_coeff_faceCub_M (k : Fin 3) (r : Fin 4 → K) (i : Fin 4) :
    (faceCub k r).coeff (Multiaffine.squarefreeExponent (hdfM k i)) = r i := by
  rw [hdf_coeff_faceCub, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    exact ite_eq_right fun h ↦ hj (hdf_M_inj k k j i h).2

private theorem hdf_coeff_faceCub_card (k : Fin 3) (r : Fin 4 → K) (S : Finset (Fin 8))
    (hS : S.card ≠ 3) : (faceCub k r).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  rw [hdf_coeff_faceCub]
  exact sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hS (by rw [← h]; exact (hdf_card_M k j).1)

private theorem hdf_zero_notMem_M (k : Fin 3) (i : Fin 4) : (0 : Fin 8) ∉ hdfM k i := by
  revert k i; decide

private theorem hdf_card_insert_M (k : Fin 3) : (insert (0 : Fin 8) (hdfM k 0)).card ≠ 3 := by
  revert k; decide

/-- Slot `0` is absent from every face cubic. -/
private theorem hdf_absent_faceCub (k : Fin 3) (r : Fin 4 → K) (S : Finset (Fin 8))
    (hS : (0 : Fin 8) ∈ S) : (faceCub k r).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  rw [hdf_coeff_faceCub]
  exact sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hdf_zero_notMem_M k j (by rw [h]; exact hS)

private theorem hdf_faceCub_ne_zero (k : Fin 3) {r : Fin 4 → K} (hr : r 0 ≠ 0) :
    faceCub k r ≠ 0 := by
  intro h
  have e := hdf_coeff_faceCub_M k r 0
  rw [h] at e
  exact hr (by simpa using e.symm)

private theorem hdf_coeff_pull_faceCub (k : Fin 3) (r : Fin 4 → K) (μ : Fin 8 → K × K × K × K)
    (T : Finset (Fin 8)) :
    (cubePull (faceCub k r) μ).coeff (Multiaffine.squarefreeExponent T) =
      ∑ i, r i * hdfPi μ (hdfM k i) T := by
  rw [coeff_cubePull]
  simp only [hdf_coeff_faceCub, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp [hdfPi]

private theorem hdf_cub_c0 (k : Fin 3) (s : Fin 4 → K) (a b d : K) :
    (cubePull (faceCub k s) (fun _ ↦ (a, b, 0, d))).coeff
        (Multiaffine.squarefreeExponent (hdfM k 0)) = a ^ 3 * d ^ 5 * s 0 ∧
      (cubePull (faceCub k s) (fun _ ↦ (a, b, 0, d))).coeff
        (Multiaffine.squarefreeExponent {sqEmb k 0, sqEmb k 1}) = a ^ 2 * b * d ^ 5 * (s 2 + s 3) ∧
      (cubePull (faceCub k s) (fun _ ↦ (a, b, 0, d))).coeff
        (Multiaffine.squarefreeExponent {sqEmb k 0, sqEmb k 2}) = a ^ 2 * b * d ^ 5 * (s 1 + s 3) ∧
      (cubePull (faceCub k s) (fun _ ↦ (a, b, 0, d))).coeff
        (Multiaffine.squarefreeExponent {sqEmb k 0, sqEmb k 3}) = a ^ 2 * b * d ^ 5 * (s 1 + s 2) := by
  simp only [hdf_coeff_pull_faceCub]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases k <;>
    simp [hdfPi, Fin.prod_univ_eight, Fin.sum_univ_four, hdfM, sqEmb] <;> ring

private theorem hdf_cub_d0 (k : Fin 3) (s : Fin 4 → K) (a b c : K) :
    (cubePull (faceCub k s) (fun _ ↦ (a, b, c, 0))).coeff
        (Multiaffine.squarefreeExponent (hdfM k 0)ᶜ) = b ^ 3 * c ^ 5 * s 0 ∧
      (cubePull (faceCub k s) (fun _ ↦ (a, b, c, 0))).coeff
        (Multiaffine.squarefreeExponent {sqEmb k 0, sqEmb k 1}ᶜ) = a * b ^ 2 * c ^ 5 * (s 2 + s 3) ∧
      (cubePull (faceCub k s) (fun _ ↦ (a, b, c, 0))).coeff
        (Multiaffine.squarefreeExponent {sqEmb k 0, sqEmb k 2}ᶜ) = a * b ^ 2 * c ^ 5 * (s 1 + s 3) ∧
      (cubePull (faceCub k s) (fun _ ↦ (a, b, c, 0))).coeff
        (Multiaffine.squarefreeExponent {sqEmb k 0, sqEmb k 3}ᶜ) = a * b ^ 2 * c ^ 5 * (s 1 + s 2) := by
  simp only [hdf_coeff_pull_faceCub]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases k <;>
    simp [hdfPi, Fin.prod_univ_eight, Fin.sum_univ_four, hdfM, sqEmb] <;> ring

/-- Sign-homogeneity: a nonzero coefficient kills every coefficient of the other parity
(char 0). -/
private theorem hdf_parity_zero [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {ε : K}
    (hε : ∀ f, evalP P (fun j ↦ -f j) = ε * evalP P f) {T₁ T₂ : Finset (Fin 8)}
    (hpar : (-1 : K) ^ T₂.card = -(-1) ^ T₁.card)
    (hc : P.coeff (Multiaffine.squarefreeExponent T₁) ≠ 0) :
    P.coeff (Multiaffine.squarefreeExponent T₂) = 0 := by
  have t1 := coeff_signHom hP hε T₁
  have t2 := coeff_signHom hP hε T₂
  have e : ε = (-1) ^ T₁.card := (mul_right_cancel₀ hc (by linear_combination t1)).symm
  rw [e, hpar] at t2
  have h : (2 * (-1 : K) ^ T₁.card) * P.coeff (Multiaffine.squarefreeExponent T₂) = 0 := by
    linear_combination -t2
  refine (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero ?_)
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-- Three pair sums of a vector with nonzero last entry cannot all vanish (char 0). -/
private theorem hdf_three_pairs [CharZero K] {s : Fin 4 → K} (hs : s 3 ≠ 0) {m : K}
    (h2 : m * (s 2 + s 3) = 0) (h3 : m * (s 1 + s 3) = 0) (h4 : m * (s 1 + s 2) = 0) :
    m = 0 := by
  by_contra hm
  have e2 := (mul_eq_zero.mp h2).resolve_left hm
  have e3 := (mul_eq_zero.mp h3).resolve_left hm
  have e4 := (mul_eq_zero.mp h4).resolve_left hm
  have : (2 : K) * s 3 = 0 := by linear_combination e2 + e3 - e4
  exact hs ((mul_eq_zero.mp this).resolve_left two_ne_zero)

private theorem hdf_card_pairs (k : Fin 3) :
    ({sqEmb k 0, sqEmb k 1} : Finset (Fin 8)).card = 2 ∧
      ({sqEmb k 0, sqEmb k 2} : Finset (Fin 8)).card = 2 ∧
      ({sqEmb k 0, sqEmb k 3} : Finset (Fin 8)).card = 2 ∧
      ({sqEmb k 0, sqEmb k 1} : Finset (Fin 8))ᶜ.card = 6 ∧
      ({sqEmb k 0, sqEmb k 2} : Finset (Fin 8))ᶜ.card = 6 ∧
      ({sqEmb k 0, sqEmb k 3} : Finset (Fin 8))ᶜ.card = 6 := by
  revert k; decide

/-- The sign-homogeneous members of the common orbit of a face cubic (nonzero coefficients) have
diagonal or anti-diagonal data. -/
private theorem hdf_faceCub_diag [CharZero K] {s : Fin 4 → K} (hs : ∀ i, s i ≠ 0) {κ : K}
    (hκ : κ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) (k : Fin 3)
    (hsg : SignHom (evalP (C κ * cubePull (faceCub k s) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
  have hcd := c_eq_zero_or_d_eq_zero_of_signHom (polyMA_faceCub k s)
    (hdf_faceCub_ne_zero k (hs 0)) (hdf_absent_faceCub k s) hg hκ hsg
  obtain ⟨ε, hε⟩ := hsg
  have hMA : PolyMA (C κ * cubePull (faceCub k s) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  obtain ⟨p2, p3, p4, q2, q3, q4⟩ := hdf_card_pairs k
  obtain ⟨m3, m5⟩ := hdf_card_M k 0
  obtain ⟨a, b, c, d⟩ := g
  simp only [gdet] at hg hcd
  rcases hcd with hc | hd
  · subst hc
    have hd : d ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have ha : a ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    obtain ⟨c1, c2, c3, c4⟩ := hdf_cub_c0 k s a b d
    have hodd : (C κ * cubePull (faceCub k s) (fun _ ↦ (a, b, 0, d))).coeff
        (Multiaffine.squarefreeExponent (hdfM k 0)) ≠ 0 := by
      rw [coeff_C_mul, c1]; simp [hκ, ha, hd, hs 0]
    have z2 := hdf_parity_zero hMA hε (by rw [p2, m3]; norm_num) hodd
    have z3 := hdf_parity_zero hMA hε (by rw [p3, m3]; norm_num) hodd
    have z4 := hdf_parity_zero hMA hε (by rw [p4, m3]; norm_num) hodd
    rw [coeff_C_mul, c2] at z2
    rw [coeff_C_mul, c3] at z3
    rw [coeff_C_mul, c4] at z4
    have hm := hdf_three_pairs (hs 3) (m := κ * a ^ 2 * d ^ 5 * b) (by linear_combination z2)
      (by linear_combination z3) (by linear_combination z4)
    left
    refine ⟨?_, rfl⟩
    simpa [hκ, ha, hd] using hm
  · subst hd
    have hb : b ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hc : c ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    obtain ⟨c1, c2, c3, c4⟩ := hdf_cub_d0 k s a b c
    have hodd : (C κ * cubePull (faceCub k s) (fun _ ↦ (a, b, c, 0))).coeff
        (Multiaffine.squarefreeExponent (hdfM k 0)ᶜ) ≠ 0 := by
      rw [coeff_C_mul, c1]; simp [hκ, hb, hc, hs 0]
    have z2 := hdf_parity_zero hMA hε (by rw [q2, m5]; norm_num) hodd
    have z3 := hdf_parity_zero hMA hε (by rw [q3, m5]; norm_num) hodd
    have z4 := hdf_parity_zero hMA hε (by rw [q4, m5]; norm_num) hodd
    rw [coeff_C_mul, c2] at z2
    rw [coeff_C_mul, c3] at z3
    rw [coeff_C_mul, c4] at z4
    have hm := hdf_three_pairs (hs 3) (m := κ * b ^ 2 * c ^ 5 * a) (by linear_combination z2)
      (by linear_combination z3) (by linear_combination z4)
    right
    refine ⟨?_, rfl⟩
    simpa [hκ, hb, hc] using hm

/-- **The reversal on face cubics**: `rename ρ (faceCub k r) = faceCub (rhoSq k) (r ∘ τ)` with
`τ = swap 1 2`, over every field. Project-local. -/
theorem rename_rho_faceCub (k : Fin 3) (r : Fin 4 → K) :
    rename (Symmetry.gen 2) (faceCub k r) = faceCub (rhoSq k) (r ∘ Equiv.swap 1 2) := by
  rw [hdf_faceCub_expand, hdf_faceCub_expand]
  fin_cases k <;>
    simp [sqEmb, rhoSq, Symmetry.gen, Symmetry.genFun, Equiv.swap_apply_of_ne_of_ne] <;> ring

/-- **The checkerboard twist on face cubics**: `cubePull (faceCub k r) checkerMu =
faceCub k (cubSgn r)`, over every field. Project-local. -/
theorem cubePull_checker_faceCub (k : Fin 3) (r : Fin 4 → K) :
    cubePull (faceCub k r) checkerMu = faceCub k (cubSgn r) := by
  rw [show (checkerMu : Fin 8 → K × K × K × K) = fun k ↦ (checkerboard k, 0, 0, 1) from rfl,
    hdf_cubePull_scale (polyMA_faceCub k r), hdf_faceCub_expand, hdf_faceCub_expand]
  fin_cases k <;> simp [sqEmb, checkerboard, cubSgn]

/-- **The four face-cubic representatives** of `faceCub k r`: `(k, r)`, `(k, σ r)`,
`(rhoSq k, r ∘ τ)`, `(rhoSq k, σ (r ∘ τ))`. Project-local. -/
def CubAlt (k : Fin 3) (r : Fin 4 → K) (k' : Fin 3) (s : Fin 4 → K) : Prop :=
  (k' = k ∧ (s = r ∨ s = cubSgn r)) ∨
    (k' = rhoSq k ∧ (s = r ∘ Equiv.swap 1 2 ∨ s = cubSgn (r ∘ Equiv.swap 1 2)))

private theorem hdf_cubAlt_ne_zero {k : Fin 3} {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) {k' : Fin 3}
    {s : Fin 4 → K} (hA : CubAlt k r k' s) (i : Fin 4) : s i ≠ 0 := by
  rcases hA with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> fin_cases i <;> simp [cubSgn, hr]

private theorem hdf_cubAlt_sgn {k : Fin 3} {r : Fin 4 → K} {k' : Fin 3} {s : Fin 4 → K}
    (hA : CubAlt k r k' s) : CubAlt k r k' (cubSgn s) := by
  rcases hA with ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩
  · exact Or.inl ⟨h, Or.inr rfl⟩
  · exact Or.inl ⟨h, Or.inl (hdf_cubSgn_cubSgn r)⟩
  · exact Or.inr ⟨h, Or.inr rfl⟩
  · exact Or.inr ⟨h, Or.inl (hdf_cubSgn_cubSgn _)⟩

private theorem hdf_cubAlt_rho {k : Fin 3} {r : Fin 4 → K} {k' : Fin 3} {s : Fin 4 → K}
    (hA : CubAlt k r k' s) : CubAlt k r (rhoSq k') (s ∘ Equiv.swap 1 2) := by
  rcases hA with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inr ⟨rfl, Or.inr (hdf_cubSgn_comm r)⟩
  · exact Or.inl ⟨rhoSq_rhoSq k, Or.inl (hdf_swap_swap r)⟩
  · exact Or.inl ⟨rhoSq_rhoSq k, Or.inr (hdf_cubSgn_swap r)⟩

private theorem hdf_cond_faceCub {k : Fin 3} {r : Fin 4 → K} {R : MvPolynomial (Fin 8) K}
    (hR : ∃ k' s, CubAlt k r k' s ∧ R = faceCub k' s) (e : Bool) :
    ∃ k₁ s₁, CubAlt k r k₁ s₁ ∧ cond e (rename (Symmetry.gen 2) R) R = faceCub k₁ s₁ := by
  obtain ⟨k', s, hA, rfl⟩ := hR
  cases e
  · exact ⟨k', s, hA, rfl⟩
  · exact ⟨rhoSq k', s ∘ Equiv.swap 1 2, hdf_cubAlt_rho hA, rename_rho_faceCub k' s⟩

/-- **Twist closure for face cubics** (characteristic zero, all `r i ≠ 0`): the four
representatives `CubAlt k r` form a twist-closed set. Project-local. -/
theorem faceCub_twist_closed [CharZero K] (k : Fin 3) {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0) :
    TwistClosed (fun R ↦ ∃ k' s, CubAlt k r k' s ∧ R = faceCub k' s) := by
  intro R P P' hR hRP hPMA hsign hP' ht
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hRP
  obtain ⟨k₁, s₁, hA, hsrc⟩ := hdf_cond_faceCub hR e
  rw [hsrc] at hsign hPMA ht
  have hdiag := hdf_faceCub_diag (hdf_cubAlt_ne_zero hr hA) hκ hg k₁ hsign
  have hP'eq : P' = C κ * cubePull (faceCub k₁ (cubSgn s₁)) (fun _ ↦ g) := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrFun (ht.trans (twist_evalP_eq_evalP_cubePull hPMA checkerboard)) x
    simp only [evalP] at h1
    rw [h1, show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
      cubePull_C_mul, cubePull_checker_comm (polyMA_faceCub k₁ s₁) hdiag,
      cubePull_checker_faceCub]
  exact ⟨faceCub k₁ (cubSgn s₁), ⟨k₁, cubSgn s₁, hdf_cubAlt_sgn hA, rfl⟩, κ, hκ, false, g, hg,
    by rw [hP'eq, Bool.cond_false]⟩

/-- **A common pullback of a face cubic that is a face cubic is a scalar multiple**
(characteristic zero, nonzero coefficients): if `κ' · faceCub k' r' = κ · cubePull (faceCub k'' s) g`
with `gdet g ≠ 0`, then `k' = k''` and `r' = t · s` with `t ≠ 0`. Project-local. -/
theorem eq_of_comOrbit_faceCub [CharZero K] {k' k'' : Fin 3} {r' s : Fin 4 → K}
    (hr' : ∀ i, r' i ≠ 0) (hs : ∀ i, s i ≠ 0) {κ κ' : K} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (h : C κ' * faceCub k' r' = C κ * cubePull (faceCub k'' s) (fun _ ↦ g)) :
    k' = k'' ∧ ∃ t : K, t ≠ 0 ∧ r' = fun i ↦ t * s i := by
  have hco : ∀ T : Finset (Fin 8), κ' * (faceCub k' r').coeff (Multiaffine.squarefreeExponent T) =
      κ * (cubePull (faceCub k'' s) (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T) := by
    intro T
    have := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent T)) h
    simpa only [coeff_C_mul] using this
  obtain ⟨a, b, c, d⟩ := g
  -- `c = 0`
  have habs := coeff_cubePull_insert_of_absent (faceCub k'' s) (fun _ ↦ (a, b, c, d))
    (hdf_absent_faceCub k'' s) (hdf_zero_notMem_M k' 0)
  have k1 := hco (insert 0 (hdfM k' 0))
  rw [hdf_coeff_faceCub_card k' r' _ (hdf_card_insert_M k')] at k1
  have k2 := hco (hdfM k' 0)
  rw [hdf_coeff_faceCub_M] at k2
  simp only at habs
  have hins : (cubePull (faceCub k'' s) (fun _ ↦ (a, b, c, d))).coeff
      (Multiaffine.squarefreeExponent (insert 0 (hdfM k' 0))) = 0 := by
    have := k1.symm
    rw [mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hκ
  rw [hins, mul_zero] at habs
  have hc : c = 0 := by
    have hne : (cubePull (faceCub k'' s) (fun _ ↦ (a, b, c, d))).coeff
        (Multiaffine.squarefreeExponent (hdfM k' 0)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at k2; exact mul_ne_zero hκ' (hr' 0) k2
    exact (mul_eq_zero.mp habs.symm).resolve_right hne
  subst hc
  simp only [gdet, mul_zero, sub_zero] at hg
  have ha : a ≠ 0 := left_ne_zero_of_mul hg
  have hd : d ≠ 0 := right_ne_zero_of_mul hg
  -- `b = 0`
  obtain ⟨p2, p3, p4, -, -, -⟩ := hdf_card_pairs k''
  obtain ⟨-, c2, c3, c4⟩ := hdf_cub_c0 k'' s a b d
  have z2 := hco {sqEmb k'' 0, sqEmb k'' 1}
  have z3 := hco {sqEmb k'' 0, sqEmb k'' 2}
  have z4 := hco {sqEmb k'' 0, sqEmb k'' 3}
  rw [hdf_coeff_faceCub_card k' r' _ (by rw [p2]; norm_num), c2] at z2
  rw [hdf_coeff_faceCub_card k' r' _ (by rw [p3]; norm_num), c3] at z3
  rw [hdf_coeff_faceCub_card k' r' _ (by rw [p4]; norm_num), c4] at z4
  have hm := hdf_three_pairs (hs 3) (m := κ * a ^ 2 * d ^ 5 * b) (by linear_combination -z2)
    (by linear_combination -z3) (by linear_combination -z4)
  have hb : b = 0 := by simpa [hκ, ha, hd] using hm
  subst hb
  -- the squares agree
  have hkk : k' = k'' := by
    by_contra hne
    have k3 := hco (hdfM k' 0)
    rw [hdf_coeff_faceCub_M, hdf_coeff_pull_faceCub] at k3
    simp only [hdf_pi_diag] at k3
    rw [sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right (fun h ↦ hne (hdf_M_inj _ _ _ _ h).1.symm), mul_zero]] at k3
    exact mul_ne_zero hκ' (hr' 0) (by rw [k3, mul_zero])
  subst hkk
  refine ⟨rfl, κ * (a ^ 3 * d ^ 5) / κ', div_ne_zero (by simp [hκ, ha, hd]) hκ', ?_⟩
  funext i
  have k3 := hco (hdfM k' i)
  rw [hdf_coeff_faceCub_M, hdf_coeff_pull_faceCub, Fintype.sum_eq_single i] at k3
  · rw [hdf_pi_diag, ite_eq_left rfl, (hdf_card_M k' i).1, (hdf_card_M k' i).2] at k3
    field_simp
    linear_combination k3
  · intro j hj
    rw [hdf_pi_diag, ite_eq_right (fun h ↦ hj (hdf_M_inj _ _ _ _ h).2), mul_zero]

private theorem hdf_faceCub_smul (k : Fin 3) (t : K) (s : Fin 4 → K) :
    faceCub k (fun i ↦ t * s i) = C t * faceCub k s := by
  simp only [faceCub, mul_sum, C_mul, mul_assoc]

/-- The checkerboard twist step from `faceCub k r` to `faceCub k (cubSgn r)`. -/
private theorem hdf_twist_step_faceCub (k : Fin 3) (r : Fin 4 → K) :
    U0DeclEquiv (evalP (faceCub k r)) (evalP (faceCub k (cubSgn r))) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_faceCub k r),
    multiAffine_evalP (polyMA_faceCub k _), Or.inr (Or.inr (Or.inr ⟨?_, -1, by norm_num, ?_⟩))⟩
  · rw [twist_evalP_eq_evalP_cubePull (polyMA_faceCub k r), ← cubePull_checker_faceCub]
    rfl
  · intro f
    simp only [evalP, hdf_faceCub_expand]
    simp
    ring

/-- **Face cubics modulo the declared relation** (characteristic zero, all `r i, r' i ≠ 0`):
`faceCub k r` and `faceCub k' r'` are declared-equivalent iff `(k', r') = (k'', t · s)` for some
`t ≠ 0` and one of the four representatives `CubAlt k r k'' s`. Project-local; the face-cubic kind
only, not the full-support cubic, O2 or BHCC. -/
theorem u0DeclEquiv_faceCub_iff [CharZero K] {k k' : Fin 3} {r r' : Fin 4 → K}
    (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, r' i ≠ 0) :
    U0DeclEquiv (evalP (faceCub k r)) (evalP (faceCub k' r')) ↔
      ∃ t : K, t ≠ 0 ∧ ∃ k'' s, CubAlt k r k'' s ∧ k' = k'' ∧ r' = fun i ↦ t * s i := by
  constructor
  · intro h
    obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv
      (𝓡 := fun R ↦ ∃ k' s, CubAlt k r k' s ∧ R = faceCub k' s)
      (fun R hR ↦ by obtain ⟨_, _, _, rfl⟩ := hR; exact polyMA_faceCub _ _)
      (faceCub_twist_closed k hr) ⟨k, r, Or.inl ⟨rfl, Or.inl rfl⟩, rfl⟩ h
    obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
    obtain ⟨k₁, s₁, hA₁, hsrc⟩ := hdf_cond_faceCub hR e
    rw [hsrc] at hE
    obtain ⟨hk, t, ht, hrt⟩ := eq_of_comOrbit_faceCub hr' (hdf_cubAlt_ne_zero hr hA₁) hκ one_ne_zero
      hg (by rw [C_1, one_mul]; exact hE)
    exact ⟨t, ht, k₁, s₁, hA₁, hk, hrt⟩
  · rintro ⟨t, ht, k'', s, hA, hk, hrs⟩
    rw [hk, hrs]
    have h1 : U0DeclEquiv (evalP (faceCub k r)) (evalP (faceCub k'' s)) := by
      rcases hA with ⟨hk', hs | hs⟩ | ⟨hk', hs | hs⟩ <;> rw [hk', hs]
      · exact Relation.EqvGen.refl _
      · exact hdf_twist_step_faceCub k r
      · rw [← rename_rho_faceCub]
        exact hdf_u0DeclEquiv_rename_rho (polyMA_faceCub k r)
      · refine Relation.EqvGen.trans _ _ _ ?_ (hdf_twist_step_faceCub _ _)
        rw [← rename_rho_faceCub]
        exact hdf_u0DeclEquiv_rename_rho (polyMA_faceCub k r)
    rw [hdf_faceCub_smul]
    exact Relation.EqvGen.trans _ _ _ h1 (hdf_u0DeclEquiv_C_mul (polyMA_faceCub _ _) ht)

end FaceCub

end

end IntegrableSystems.CubeType
