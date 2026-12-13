module

public import IntegrableSystems.Classification.CubeTypeMixedVertexTargets

/-!
# The complete vertex kernel: arbitrary content, arbitrary declared targets

Let `A` be any multiaffine content independent of vertex `7` with `A * X 7` generically agreeing.
There is no absent-slot, homogeneity, degree or factorization hypothesis. The declared class of
`A * X 7` is the common orbit, with nonzero top numerator coefficient, of `A * X 7` and, when some
projective point `X ↦ X / (τ X + 1)` of the content is sign-homogeneous, of the checkerboard
substitution of that point. That point is unique: two sign-homogeneous points of one unipotent
orbit coincide (`upull_eq_self_of_signHom`), so the class is a union of at most two common orbits.

The key fact is a unipotent-orbit rigidity: if `P` and `upull δ P` are both sign-homogeneous then
`upull δ P = P` (outside characteristic two). It gives the closure of the twisted branch.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedVertexComplete

open Function Finset MvPolynomial
open HomRedVertexQuotient OddSupportMixedTargets HomRedFactor MixedVertexTargets

noncomputable section

variable {K : Type*} [Field K]

/-! ### Unipotent pullbacks and sign-homogeneity -/

/-- The common pullback along `X ↦ X / (s X + 1)`. -/
def upull (s : K) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  cubePull P (fun _ ↦ (1, 0, s, 1))

/-- The common sign change `X ↦ -X`. -/
def npull (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  cubePull P (fun _ ↦ (-1, 0, 0, 1))

theorem upull_upull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (a b : K) :
    upull a (upull b P) = upull (b + a) P := by
  rw [upull, upull, upull, cubePull_cubePull hP]
  congr 1
  funext k
  simp [gmul]

theorem upull_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) : upull 0 P = P :=
  cubePull_id hP

theorem npull_npull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) : npull (npull P) = P := by
  rw [npull, npull, cubePull_cubePull hP]
  convert cubePull_id hP using 2
  funext k
  simp [gmul]

theorem npull_upull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (δ : K) :
    npull (upull δ P) = upull (-δ) (npull P) := by
  rw [npull, upull, upull, npull, cubePull_cubePull hP, cubePull_cubePull hP]
  congr 1
  funext k
  simp [gmul]

theorem upull_C_mul (s c : K) (P : MvPolynomial (Fin 8) K) :
    upull s (C c * P) = C c * upull s P :=
  cubePull_C_mul c P _

theorem cubePull_sub (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P - Q) μ = cubePull P μ - cubePull Q μ := by
  simp only [cubePull, coeff_sub, map_sub, sub_mul, sum_sub_distrib]

theorem npull_eq_of_signHom [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : SignHom (evalP P)) : ∃ ε : K, npull P = C ε * P := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, MvPolynomial.funext fun f ↦ ?_⟩
  rw [npull, eval_cubePull_diag hP (-1) one_ne_zero, map_mul, eval_C]
  have := hε f
  simp only [evalP] at this
  simpa using this

private theorem exists_coeff_ne_zero {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (h0 : Q ≠ 0) :
    ∃ T : Finset (Fin 8), Q.coeff (Multiaffine.squarefreeExponent T) ≠ 0 := by
  by_contra h
  push Not at h
  refine h0 ?_
  rw [← cubePull_id hQ]
  simp [cubePull, h]

/-- A nonzero multiaffine polynomial has a squarefree coefficient fixed by every unipotent
pullback: take a support set of minimal cardinality. -/
theorem exists_minimal_coeff {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (h0 : Q ≠ 0) :
    ∃ T : Finset (Fin 8), Q.coeff (Multiaffine.squarefreeExponent T) ≠ 0 ∧
      ∀ s : K, (upull s Q).coeff (Multiaffine.squarefreeExponent T) =
        Q.coeff (Multiaffine.squarefreeExponent T) := by
  classical
  obtain ⟨T0, hT0⟩ := exists_coeff_ne_zero hQ h0
  obtain ⟨T, hT, hmin⟩ := (univ.filter fun T : Finset (Fin 8) ↦
    Q.coeff (Multiaffine.squarefreeExponent T) ≠ 0).exists_min_image card
      ⟨T0, mem_filter.mpr ⟨mem_univ _, hT0⟩⟩
  refine ⟨T, (mem_filter.mp hT).2, fun s ↦ ?_⟩
  rw [upull, coeff_cubePull, sum_eq_single T]
  · rw [prod_eq_one fun k _ ↦ by by_cases hk : k ∈ T <;> simp [hk], mul_one]
  · intro S _ hST
    by_cases hsub : S ⊆ T
    · have hlt : S.card < T.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hST⟩)
      have hz : Q.coeff (Multiaffine.squarefreeExponent S) = 0 := by
        by_contra hc
        have := hmin S (mem_filter.mpr ⟨mem_univ _, hc⟩)
        omega
      rw [hz, zero_mul]
    · obtain ⟨k, hkS, hkT⟩ := not_subset.mp hsub
      rw [prod_eq_zero (mem_univ k) (by simp [hkS, hkT]), mul_zero]
  · exact fun h ↦ absurd (mem_univ T) h

/-- **Unipotent rigidity of sign-homogeneity.** If a nonzero multiaffine `P` and its pullback
`upull δ P` are both sign-homogeneous, then `upull δ P = P` (outside characteristic two). -/
theorem upull_eq_self_of_signHom [Infinite K] (htwo : (2 : K) ≠ 0) {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP0 : P ≠ 0) (δ : K) (h1 : SignHom (evalP P))
    (h2 : SignHom (evalP (upull δ P))) : upull δ P = P := by
  have hU : PolyMA (upull δ P) := polyMA_cubePull _ _
  obtain ⟨ε, hε⟩ := npull_eq_of_signHom hP h1
  obtain ⟨ε', hε'⟩ := npull_eq_of_signHom hU h2
  have hε0 : ε ≠ 0 := by
    intro h
    apply hP0
    rw [← npull_npull hP, hε, h, C_0, zero_mul]
    simp [npull, cubePull]
  have hE : C ε * upull (-δ) P = C ε' * upull δ P := by
    rw [← upull_C_mul, ← hε, ← npull_upull hP, hε']
  have hE2 : C ε * P = C ε' * upull (δ + δ) P := by
    have := congrArg (upull δ) hE
    rw [upull_C_mul, upull_C_mul, upull_upull hP, upull_upull hP, neg_add_cancel,
      upull_zero hP] at this
    exact this
  obtain ⟨T, hT, hTinv⟩ := exists_minimal_coeff hP hP0
  have hεε : ε = ε' := by
    have := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent T)) hE2
    simp only [coeff_C_mul, hTinv] at this
    exact mul_right_cancel₀ hT this
  subst hεε
  have hC : (C ε : MvPolynomial (Fin 8) K) ≠ 0 := fun h ↦ hε0 (C_eq_zero.mp h)
  have h2δ : upull (δ + δ) P = P := (mul_left_cancel₀ hC hE2).symm
  by_contra hne
  have hDMA : PolyMA (upull δ P - P) := fun v ↦ (degreeOf_sub_le v _ _).trans (max_le (hU v) (hP v))
  have hD0 : upull δ P - P ≠ 0 := sub_ne_zero.mpr hne
  have hD : upull δ (upull δ P - P) = -(upull δ P - P) := by
    rw [upull, cubePull_sub]
    change upull δ (upull δ P) - upull δ P = _
    rw [upull_upull hP, h2δ]
    ring
  obtain ⟨T', hT', hinv'⟩ := exists_minimal_coeff hDMA hD0
  have h := hinv' δ
  rw [hD, coeff_neg] at h
  apply hT'
  have h2 : (2 : K) * (upull δ P - P).coeff (Multiaffine.squarefreeExponent T') = 0 := by
    linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left htwo

/-! ### Small facts reused from the vertex-target module -/

private theorem gen_two_gen_two (j : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 j) = j :=
  Symmetry.genFun_genFun 2 j

private theorem polyMA_orient' {B : MvPolynomial (Fin 8) K} (hB : PolyMA B) (e : Bool) :
    PolyMA (orient B e) := by
  cases e
  · exact hB
  · exact polyMA_rename_gen_two hB

private theorem seven_not_mem_orient' {B : MvPolynomial (Fin 8) K}
    (h7 : (7 : Fin 8) ∉ B.vars) (e : Bool) : (7 : Fin 8) ∉ (orient B e).vars := by
  cases e
  · exact h7
  · intro h
    obtain ⟨i, hi, he⟩ := mem_vars_rename _ _ h
    have : i = 7 := by rw [← gen_two_gen_two i, he]; rfl
    exact h7 (this ▸ hi)

private theorem cubePull_cond {Z : MvPolynomial (Fin 8) K} (hZ : PolyMA Z) (e : Bool)
    (g : K × K × K × K) :
    cubePull (cond e (rename (Symmetry.gen 2) Z) Z) (fun _ ↦ g) =
      cond e (rename (Symmetry.gen 2) (cubePull Z (fun _ ↦ g))) (cubePull Z (fun _ ↦ g)) := by
  cases e
  · rfl
  · have hp : (parMu g g : Fin 8 → K × K × K × K) = fun _ ↦ g := by
      funext k; fin_cases k <;> rfl
    simpa [hp] using cubePull_rename_gen_two hZ g g

private theorem signHom_of_cond {Q : MvPolynomial (Fin 8) K} (e : Bool)
    (hs : SignHom (evalP (cond e (rename (Symmetry.gen 2) Q) Q))) : SignHom (evalP Q) := by
  cases e
  · exact hs
  · obtain ⟨ε, hε⟩ := hs
    refine ⟨ε, fun f ↦ ?_⟩
    have h := hε (f ∘ Symmetry.gen 2)
    simp only [Bool.cond_true, ← evalP_rename_gen_two] at h
    have e1 : ((fun j ↦ -(f ∘ Symmetry.gen 2) j) ∘ Symmetry.gen 2) = fun j ↦ -f j := by
      funext j; simp [gen_two_gen_two]
    have e2 : ((f ∘ Symmetry.gen 2) ∘ Symmetry.gen 2) = f := by
      funext j; simp [gen_two_gen_two]
    rw [e1, e2] at h
    exact h

private theorem signHom_of_diag [Infinite K] {T : MvPolynomial (Fin 8) K}
    (hT : PolyMA T) {κ a d : K} (hκ : κ ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull T (fun _ ↦ (a, 0, 0, d))))) : SignHom (evalP T) := by
  obtain ⟨ε, hε⟩ := hs
  refine ⟨ε, fun y ↦ ?_⟩
  have h := hε (fun k ↦ d / a * y k)
  simp only [evalP, map_mul, eval_C, eval_cubePull_diag hT a hd] at h
  have e1 : (fun k ↦ a / d * -(d / a * y k)) = fun k ↦ -y k := by
    funext k; field_simp
  have e2 : (fun k ↦ a / d * (d / a * y k)) = y := by
    funext k; field_simp
  rw [e1, e2] at h
  apply mul_left_cancel₀ (mul_ne_zero hκ (pow_ne_zero 8 hd))
  simp only [evalP]
  linear_combination h

private theorem signHom_C_mul {Q : MvPolynomial (Fin 8) K} (c : K) (h : SignHom (evalP Q)) :
    SignHom (evalP (C c * Q)) := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, fun f ↦ ?_⟩
  have := hε f
  simp only [evalP, map_mul, eval_C] at this ⊢
  rw [this]
  ring

private theorem signHom_checkerPoly {Q : MvPolynomial (Fin 8) K} (h : SignHom (evalP Q)) :
    SignHom (evalP (checkerPoly Q)) := by
  rw [evalP_checkerPoly]
  exact signHom_twist checkerboard h

private theorem twist_twist (Q : (Fin 8 → K) → K) :
    twist checkerboard (twist checkerboard Q) = Q := by
  funext f
  simp only [twist]
  congr 1
  funext j
  rw [← mul_assoc]
  fin_cases j <;> simp [checkerboard]

/-- The checkerboard twist of a diagonal pullback is the diagonal pullback of the checkerboard
substitution. -/
theorem twist_cubePull_diag [Infinite K] {T : MvPolynomial (Fin 8) K} (hT : PolyMA T) (a : K)
    {d : K} (hd : d ≠ 0) :
    evalP (cubePull (checkerPoly T) (fun _ ↦ (a, 0, 0, d))) =
      twist checkerboard (evalP (cubePull T (fun _ ↦ (a, 0, 0, d)))) := by
  funext f
  simp only [evalP, twist]
  rw [eval_cubePull_diag (polyMA_checkerPoly hT) a hd, eval_cubePull_diag hT a hd,
    eval_checkerPoly]
  refine congrArg (fun y ↦ d ^ 8 * eval y T) (funext fun k ↦ ?_)
  ring

/-! ### The vertex class -/

/-- The content pulled back along `X ↦ X / (τ X + 1)` on the seven lower slots. -/
def pcontent (A : MvPolynomial (Fin 8) K) (τ : K) : MvPolynomial (Fin 8) K :=
  facePull ({7}ᶜ : Finset (Fin 8)) (fun _ ↦ (1, 0, τ, 1)) A

theorem upull_vertex {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars)
    (τ : K) : upull τ (A * X 7) = pcontent A τ * X 7 := by
  rw [upull, cubePull_vertex_product hA h7]
  simp [pcontent]

theorem polyMA_pcontent (A : MvPolynomial (Fin 8) K) (τ : K) : PolyMA (pcontent A τ) :=
  polyMA_facePull _ _ _

theorem seven_not_mem_pcontent (A : MvPolynomial (Fin 8) K) (τ : K) :
    (7 : Fin 8) ∉ (pcontent A τ).vars := fun h ↦
  mem_compl.mp (vars_facePull_subset _ _ _ h) (mem_singleton_self 7)

/-- A sign-homogeneous projective point of the vertex source. -/
def SignHomPoint (A : MvPolynomial (Fin 8) K) (τ : K) : Prop :=
  SignHom (evalP (pcontent A τ * X 7))

/-- Admissible contents: `A` itself, or the checkerboard substitution of a sign-homogeneous
projective point. -/
def Adm (A B : MvPolynomial (Fin 8) K) : Prop :=
  B = A ∨ ∃ τ : K, SignHomPoint A τ ∧ B = checkerPoly (pcontent A τ)

/-- The exact declared class of the vertex product `A * X 7`. -/
def VertexClassRel (A R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ B, Adm A B ∧ ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool, ∃ g : K × K × K × K, gdet g ≠ 0 ∧ g.1 ≠ 0 ∧
    R = C κ * cubePull (orient B e * X 7) (fun _ ↦ g)

private theorem adm_data [Infinite K] {A B : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) (hB : Adm A B) : PolyMA B ∧ (7 : Fin 8) ∉ B.vars := by
  rcases hB with rfl | ⟨τ, -, rfl⟩
  · exact ⟨hA, h7⟩
  · exact ⟨polyMA_checkerPoly (polyMA_pcontent A τ),
      fun h ↦ seven_not_mem_pcontent A τ (vars_checkerPoly_subset _ h)⟩

/-- Two sign-homogeneous projective points of the same content coincide. -/
theorem pcontent_eq_of_signHomPoint [Infinite K] (htwo : (2 : K) ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars)
    (hG : GenericAgree (evalP (A * X 7))) {τ τ' : K} (h : SignHomPoint A τ)
    (h' : SignHomPoint A τ') : pcontent A τ' = pcontent A τ := by
  have hAX := polyMA_mul_X_seven hA h7
  have hF : PolyMA (pcontent A τ * X 7) :=
    polyMA_mul_X_seven (polyMA_pcontent A τ) (seven_not_mem_pcontent A τ)
  have hF0 : pcontent A τ * X 7 ≠ 0 := by
    rw [← upull_vertex hA h7]
    intro hz
    apply ne_zero_of_genericAgree_evalP hG
    have := congrArg (upull (-τ)) hz
    rw [upull_upull hAX, add_neg_cancel, upull_zero hAX] at this
    rw [this]
    simp [upull, cubePull]
  have hcomp : upull (τ' - τ) (pcontent A τ * X 7) = pcontent A τ' * X 7 := by
    rw [← upull_vertex hA h7, upull_upull hAX, add_sub_cancel, upull_vertex hA h7]
  have := upull_eq_self_of_signHom htwo hF hF0 (τ' - τ) h (by rw [hcomp]; exact h')
  rw [hcomp] at this
  exact mul_right_cancel₀ (X_ne_zero 7) this

/-- One admitted twist at a generically agreeing sign-homogeneous point of an admissible orbit
lands in an admissible orbit. -/
theorem class_twist [Infinite K] (htwo : (2 : K) ≠ 0) {A B : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) (hB : Adm A B) {P P' : MvPolynomial (Fin 8) K}
    (hO : ComOrbit (B * X 7) P) (hGP : GenericAgree (evalP P)) (hsP : SignHom (evalP P))
    (ht : evalP P' = twist checkerboard (evalP P)) :
    ∃ B', Adm A B' ∧ ComOrbit (B' * X 7) P' := by
  obtain ⟨hBMA, hB7⟩ := adm_data hA h7 hB
  obtain ⟨κ, hκ, e, ⟨a, b, c, d⟩, hg, rfl⟩ := hO
  have hZMA := polyMA_mul_X_seven hBMA hB7
  have hOMA := polyMA_orient' hBMA e
  have hO7 := seven_not_mem_orient' hB7 e
  rw [orient_mul_X_seven] at hGP hsP ht
  have ha : a ≠ 0 := topCoefficient_ne_zero_of_genericAgree hOMA hO7 κ (a, b, c, d) hGP
  have hP0 := ne_zero_of_genericAgree_evalP hGP
  have hb : b = 0 := by
    rw [cubePull_vertex_product hOMA hO7] at hsP hP0
    refine translation_eq_zero_of_signHom htwo (F := facePull ({7}ᶜ : Finset (Fin 8))
      (fun _ ↦ (a, b, c, d)) (orient B e)) (fun h ↦ ?_) (fun h ↦ hP0 (by simp [h])) hκ ha hsP
    exact mem_compl.mp (vars_facePull_subset _ _ _ h) (mem_singleton_self 7)
  subst hb
  have hd : d ≠ 0 := fun h ↦ hg (by simp [gdet, h])
  set V := upull (c / a) (B * X 7) with hVdef
  have hVMA : PolyMA V := polyMA_cubePull _ _
  have hcondMA : PolyMA (cond e (rename (Symmetry.gen 2) V) V) := by
    cases e
    · exact hVMA
    · exact polyMA_rename_gen_two hVMA
  have hpull : cubePull (orient B e * X 7) (fun _ ↦ (a, 0, c, d)) =
      cubePull (cond e (rename (Symmetry.gen 2) V) V) (fun _ ↦ (a, 0, 0, d)) := by
    rw [hVdef, upull, ← cubePull_cond hZMA, cubePull_cubePull, orient_mul_X_seven]
    · congr 1
      funext k
      simp [gmul, div_mul_cancel₀ _ ha]
    · cases e
      · exact hZMA
      · exact polyMA_rename_gen_two hZMA
  rw [hpull] at hsP hP0
  have hsV : SignHom (evalP V) := signHom_of_cond e (signHom_of_diag hcondMA hκ ha hd hsP)
  have hP' : ComOrbit (checkerPoly V) P' := by
    refine ⟨κ, hκ, e, (a, 0, 0, d), by simpa [gdet] using hg, MvPolynomial.funext fun f ↦ ?_⟩
    have hc : cond e (rename (Symmetry.gen 2) (checkerPoly V)) (checkerPoly V) =
        checkerPoly (cond e (rename (Symmetry.gen 2) V) V) := by
      cases e
      · rfl
      · exact (checkerPoly_rename_gen_two V).symm
    rw [hc]
    have hf := congrFun ht f
    rw [hpull] at hf
    have htd := congrFun (twist_cubePull_diag hcondMA a hd) f
    simp only [evalP, twist, map_mul, eval_C] at hf htd ⊢
    rw [hf, htd]
  rcases hB with rfl | ⟨τ, hτ, rfl⟩
  · -- the source branch: the twist creates the checkerboard branch at `τ' = c / a`
    have hV : V = pcontent B (c / a) * X 7 := upull_vertex hA h7 _
    have hshp : SignHomPoint B (c / a) := by
      show SignHom (evalP (pcontent B (c / a) * X 7))
      rw [← hV]; exact hsV
    refine ⟨checkerPoly (pcontent B (c / a)), Or.inr ⟨c / a, hshp, rfl⟩, ?_⟩
    have hB'MA := polyMA_mul_X_seven (polyMA_checkerPoly (polyMA_pcontent B (c / a)))
      (fun h ↦ seven_not_mem_pcontent B (c / a) (vars_checkerPoly_subset _ h))
    refine comOrbit_trans hB'MA ⟨-1, neg_ne_zero.mpr one_ne_zero, false, (1, 0, 0, 1),
      by simp [gdet], ?_⟩ hP'
    rw [Bool.cond_false, cubePull_id hB'MA, hV, checkerPoly_mul_X_seven]
  · -- the checkerboard branch: rigidity forces `V = B * X 7`, and the twist returns
    have hF := polyMA_mul_X_seven (polyMA_pcontent A τ) (seven_not_mem_pcontent A τ)
    have hZeq : checkerPoly (pcontent A τ) * X 7 = C (-1) * checkerPoly (pcontent A τ * X 7) := by
      rw [checkerPoly_mul_X_seven, ← mul_assoc, ← C_mul]
      simp
    have hsZ : SignHom (evalP (checkerPoly (pcontent A τ) * X 7)) := by
      rw [hZeq]
      exact signHom_C_mul _ (signHom_checkerPoly hτ)
    have hZ0 : checkerPoly (pcontent A τ) * X 7 ≠ 0 := by
      intro hz
      apply hP0
      have hV0 : V = 0 := by rw [hVdef, hz]; simp [upull, cubePull]
      rw [hV0]
      cases e <;> simp [cubePull]
    have hVZ : V = checkerPoly (pcontent A τ) * X 7 :=
      upull_eq_self_of_signHom htwo hZMA hZ0 _ hsZ hsV
    refine ⟨A, Or.inl rfl, comOrbit_trans (polyMA_mul_X_seven hA h7)
      ⟨-1, neg_ne_zero.mpr one_ne_zero, false, (1, 0, τ, 1), by simp [gdet], ?_⟩ hP'⟩
    rw [hVZ, checkerPoly_mul_X_seven, checkerPoly_checkerPoly, Bool.cond_false]
    change _ = C (-1) * upull τ (A * X 7)
    rw [upull_vertex hA h7]

private def Link (P₁ P₂ : MvPolynomial (Fin 8) K) : Prop :=
  ComOrbit P₁ P₂ ∨ (SignHom (evalP P₁) ∧ evalP P₂ = twist checkerboard (evalP P₁))

private theorem link_symm {P₁ P₂ : MvPolynomial (Fin 8) K} (hP₁ : PolyMA P₁)
    (h : Link P₁ P₂) : Link P₂ P₁ := by
  rcases h with h | ⟨hs, ht⟩
  · exact Or.inl (comOrbit_symm hP₁ h)
  · refine Or.inr ⟨ht ▸ signHom_twist checkerboard hs, ?_⟩
    rw [ht, twist_twist]

private def Mem (A P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ B, Adm A B ∧ ComOrbit (B * X 7) P

private theorem mem_link [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) {P₁ P₂ : MvPolynomial (Fin 8) K} (hL : Link P₁ P₂)
    (hG : GenericAgree (evalP P₁)) (hM : Mem A P₁) : Mem A P₂ := by
  obtain ⟨B, hB, hO⟩ := hM
  rcases hL with hc | ⟨hs, ht⟩
  · obtain ⟨hBMA, hB7⟩ := adm_data hA h7 hB
    exact ⟨B, hB, comOrbit_trans (polyMA_mul_X_seven hBMA hB7) hO hc⟩
  · by_cases htwo : (2 : K) = 0
    · have hχ : (checkerboard : Fin 8 → K) = fun _ ↦ 1 := by
        funext j
        have hm : (-1 : K) = 1 := by linear_combination -htwo
        fin_cases j <;> simp [checkerboard, hm]
      have hPP : P₂ = P₁ := MvPolynomial.funext fun f ↦ by
        have := congrFun ht f
        simpa [evalP, twist, hχ] using this
      exact hPP ▸ ⟨B, hB, hO⟩
    · exact class_twist htwo hA h7 hB hO hG hs ht

/-- Necessity: every declared target lies in an admissible common orbit. -/
theorem mem_of_u0DeclEquiv [Infinite K] {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (h7 : (7 : Fin 8) ∉ A.vars) (hG : GenericAgree (evalP (A * X 7)))
    (h : U0DeclEquiv (evalP (A * X 7)) (evalP R)) :
    ∃ B, Adm A B ∧ ComOrbit (B * X 7) R := by
  have hAX := polyMA_mul_X_seven hA h7
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦
    GenericAgree Q ∧ ∃ P, PolyMA P ∧ evalP P = Q ∧ Mem A P
  have key : ∀ Q Q', U0DeclEquiv Q Q' → (Φ Q ↔ Φ Q') := by
    intro Q Q' hQ
    induction hQ with
    | rel x y hs =>
      obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
      obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
      have hL : Link P₁ P₂ := comOrbit_or_twist_of_u0DeclStep hP₁ hP₂ hs
      have hGi := genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.rel _ _ hs)
      constructor
      · rintro ⟨hG₁, P, hP, hPx, hM⟩
        have e : P = P₁ := MvPolynomial.funext fun f ↦ congrFun hPx f
        subst e
        exact ⟨hGi.mp hG₁, P₂, hP₂, rfl, mem_link hA h7 hL hG₁ hM⟩
      · rintro ⟨hG₂, P, hP, hPy, hM⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        exact ⟨hGi.mpr hG₂, P₁, hP₁, rfl, mem_link hA h7 (link_symm hP₁ hL) hG₂ hM⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨-, P, -, he, hM⟩ := (key _ _ h).mp
    ⟨hG, A * X 7, hAX, rfl, A, Or.inl rfl, comOrbit_refl hAX⟩
  have e : P = R := MvPolynomial.funext fun f ↦ congrFun he f
  exact e ▸ hM

/-- Sufficiency: every member of `VertexClassRel` is reached by original declared steps. -/
theorem u0DeclEquiv_of_vertexClassRel [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) (hG : GenericAgree (evalP (A * X 7)))
    (h : VertexClassRel A R) : U0DeclEquiv (evalP (A * X 7)) (evalP R) := by
  obtain ⟨B, hB, κ, hκ, e, g, hg, ha, rfl⟩ := h
  rcases hB with rfl | ⟨τ, hτ, rfl⟩
  · exact u0DeclEquiv_of_vertexTargetRel hA h7 hG ⟨false, by simp, κ, hκ, e, g, hg, ha, rfl⟩
  · have hAX := polyMA_mul_X_seven hA h7
    have h1 : U0DeclEquiv (evalP (A * X 7)) (evalP (pcontent A τ * X 7)) := by
      rw [← upull_vertex hA h7]
      exact u0DeclEquiv_vertex_product_pull hAX hG (by simp [gdet]) one_ne_zero
    have hGτ := (genericAgree_iff_of_u0DeclEquiv h1).mp hG
    exact Relation.EqvGen.trans _ _ _ h1
      (u0DeclEquiv_of_vertexTargetRel (polyMA_pcontent A τ) (seven_not_mem_pcontent A τ) hGτ
        ⟨true, fun _ ↦ hτ, κ, hκ, e, g, hg, ha, rfl⟩)

/-- **The complete vertex kernel.** For every multiaffine content `A` independent of vertex `7`
with `A * X 7` generically agreeing (equivalently `baseFace A ≠ 0`), over any infinite field,
a polynomial `R` is declared equivalent to `A * X 7` iff `VertexClassRel A R`. There is no
absent-slot, homogeneity, degree or factorization hypothesis and no target premise. -/
theorem u0DeclEquiv_vertex_class_iff [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) (hG : GenericAgree (evalP (A * X 7))) :
    U0DeclEquiv (evalP (A * X 7)) (evalP R) ↔ VertexClassRel A R := by
  refine ⟨fun h ↦ ?_, u0DeclEquiv_of_vertexClassRel hA h7 hG⟩
  have hGR := (genericAgree_iff_of_u0DeclEquiv h).mp hG
  obtain ⟨B, hB, κ, hκ, e, g, hg, hR⟩ := mem_of_u0DeclEquiv hA h7 hG h
  obtain ⟨hBMA, hB7⟩ := adm_data hA h7 hB
  rw [orient_mul_X_seven] at hR
  refine ⟨B, hB, κ, hκ, e, g, hg, ?_, hR⟩
  rw [hR] at hGR
  exact topCoefficient_ne_zero_of_genericAgree (polyMA_orient' hBMA e)
    (seven_not_mem_orient' hB7 e) κ g hGR

end

end IntegrableSystems.CubeType.MixedVertexComplete
