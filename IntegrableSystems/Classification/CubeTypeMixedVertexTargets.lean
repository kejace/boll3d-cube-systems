module

public import IntegrableSystems.Classification.CubeTypeOddSupportMixedTargets
public import IntegrableSystems.Classification.CubeTypeHomRedVertexQuotient

/-!
# Arbitrary declared targets of vertex content with an absent lower slot

Let `A` be multiaffine, independent of vertex `7`, and independent of at least one further
slot `r ≠ 7`. There is no homogeneity, support-size or factorization hypothesis on `A`; in
particular `A` may have mixed degree and use up to six of the seven lower slots. If `A * X 7`
generically agrees, its entire original `U0DeclEquiv` class consists of the common projective
pullbacks, with nonzero top numerator coefficient, of the (possibly reflected) products
`A * X 7` and, exactly when `A * X 7` is sign-homogeneous, `checkerPoly A * X 7`.

The absent slot forces every sign-homogeneous point of a common orbit to be a pure dilation,
so the admitted checkerboard twist only exchanges the two content branches. This generalizes
`OddSupportMixedTargets.u0DeclEquiv_trivar_target_iff` (content on slots `1, 2, 3`, where the
twist is absorbed) to all vertex content missing a lower slot.

A second theorem needs no absent slot: if no point `X ↦ X / (τ X + 1)` of the oriented source
is sign-homogeneous (`NoSignHomPoint`), the class is exactly the common orbit with nonzero top
numerator coefficient. Vertex content using all seven lower slots and having a sign-homogeneous
projective point is not covered. This is one mixed-content sector, not an exhaustion of O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedVertexTargets

open Function Finset MvPolynomial
open HomRedVertexQuotient OddSupportMixedTargets HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ### The checkerboard substitution -/

theorem eval_checkerPoly (Q : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    eval f (checkerPoly Q) = eval (fun j ↦ checkerboard j * f j) Q := by
  simpa [evalP, twist] using congrFun (evalP_checkerPoly Q) f

private theorem checkerboard_mul_self (j : Fin 8) : (checkerboard j : K) * checkerboard j = 1 := by
  fin_cases j <;> simp [checkerboard]

private theorem checkerboard_gen_two (j : Fin 8) :
    (checkerboard (Symmetry.gen 2 j) : K) = checkerboard j := by
  fin_cases j <;> rfl

theorem checkerPoly_checkerPoly [Infinite K] (Q : MvPolynomial (Fin 8) K) :
    checkerPoly (checkerPoly Q) = Q := by
  apply MvPolynomial.funext
  intro f
  rw [eval_checkerPoly, eval_checkerPoly]
  refine congrArg (fun y ↦ eval y Q) (funext fun j ↦ ?_)
  rw [← mul_assoc, checkerboard_mul_self, one_mul]

theorem checkerPoly_rename_gen_two [Infinite K] (Q : MvPolynomial (Fin 8) K) :
    checkerPoly (rename (Symmetry.gen 2) Q) = rename (Symmetry.gen 2) (checkerPoly Q) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_checkerPoly, eval_rename, eval_rename, eval_checkerPoly]
  refine congrArg (fun y ↦ eval y Q) (funext fun j ↦ ?_)
  simp [checkerboard_gen_two]

theorem checkerPoly_mul_X_seven (B : MvPolynomial (Fin 8) K) :
    checkerPoly (B * X 7) = C (-1) * (checkerPoly B * X 7) := by
  simp only [checkerPoly, map_mul, aeval_X]
  simp [checkerboard]

/-- The checkerboard substitution is the diagonal pullback `(χ_k, 0, 0, 1)`. -/
theorem checkerPoly_eq_cubePull [Infinite K] {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) :
    checkerPoly Q = cubePull Q (fun k ↦ (checkerboard k, 0, 0, 1)) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_checkerPoly]
  conv_lhs => rw [← cubePull_id hQ]
  simp [eval_cubePull]

theorem polyMA_checkerPoly [Infinite K] {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) :
    PolyMA (checkerPoly Q) := by
  rw [checkerPoly_eq_cubePull hQ]
  exact polyMA_cubePull _ _

theorem vars_checkerPoly_subset (Q : MvPolynomial (Fin 8) K) :
    (checkerPoly Q).vars ⊆ Q.vars := by
  intro v hv
  rw [checkerPoly, aeval_eq_bind₁] at hv
  obtain ⟨i, hi, hv⟩ := mem_biUnion.mp (vars_bind₁ _ _ hv)
  have h := vars_mul (C (checkerboard i)) (X i) hv
  simp only [vars_C, vars_X, empty_union, mem_singleton] at h
  exact h ▸ hi

/-! ### Content branches and orientation -/

/-- The content `A` or its checkerboard substitution. -/
def content (A : MvPolynomial (Fin 8) K) (s : Bool) : MvPolynomial (Fin 8) K :=
  cond s (checkerPoly A) A

/-- The content after the optional declared reflection. -/
def orient (B : MvPolynomial (Fin 8) K) (e : Bool) : MvPolynomial (Fin 8) K :=
  cond e (rename (Symmetry.gen 2) B) B

private theorem gen_two_seven : Symmetry.gen 2 (7 : Fin 8) = 7 := rfl

private theorem gen_two_gen_two (j : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 j) = j :=
  Symmetry.genFun_genFun 2 j

theorem orient_mul_X_seven (B : MvPolynomial (Fin 8) K) (e : Bool) :
    cond e (rename (Symmetry.gen 2) (B * X 7)) (B * X 7) = orient B e * X 7 := by
  cases e <;> simp [orient, gen_two_seven]

private theorem polyMA_content [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (s : Bool) : PolyMA (content A s) := by
  cases s
  · exact hA
  · exact polyMA_checkerPoly hA

private theorem polyMA_orient [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (s e : Bool) : PolyMA (orient (content A s) e) := by
  cases e
  · exact polyMA_content hA s
  · exact polyMA_rename_gen_two (polyMA_content hA s)

private theorem vars_orient {A : MvPolynomial (Fin 8) K} (s e : Bool) {j : Fin 8}
    (hj : j ∈ (orient (content A s) e).vars) : cond e (Symmetry.gen 2 j) j ∈ A.vars := by
  have hc : ∀ i, i ∈ (content A s).vars → i ∈ A.vars := fun i hi ↦ by
    cases s
    · exact hi
    · exact vars_checkerPoly_subset A hi
  cases e
  · exact hc j hj
  · obtain ⟨i, hi, rfl⟩ := mem_vars_rename _ _ hj
    simpa [gen_two_gen_two] using hc i hi

private theorem seven_not_mem_orient {A : MvPolynomial (Fin 8) K}
    (h7 : (7 : Fin 8) ∉ A.vars) (s e : Bool) : (7 : Fin 8) ∉ (orient (content A s) e).vars :=
  fun h ↦ h7 (by simpa [gen_two_seven] using vars_orient s e h)

private theorem absent_orient {A : MvPolynomial (Fin 8) K} {r : Fin 8} (hr7 : r ≠ 7)
    (hr : r ∉ A.vars) (s e : Bool) :
    cond e (Symmetry.gen 2 r) r ≠ 7 ∧
      cond e (Symmetry.gen 2 r) r ∉ (orient (content A s) e).vars := by
  refine ⟨?_, fun h ↦ hr ?_⟩
  · cases e
    · exact hr7
    · intro h
      apply hr7
      have h' := congrArg (Symmetry.gen 2) h
      simpa [gen_two_gen_two, gen_two_seven] using h'
  · have := vars_orient s e h
    cases e <;> simpa [gen_two_gen_two] using this

private theorem vars_subset_compl {B : MvPolynomial (Fin 8) K}
    (h7 : (7 : Fin 8) ∉ B.vars) : B.vars ⊆ ({7}ᶜ : Finset (Fin 8)) :=
  fun _ hv ↦ mem_compl.mpr fun he ↦ h7 (mem_singleton.mp he ▸ hv)

private theorem polyMA_X_seven : PolyMA (X 7 : MvPolynomial (Fin 8) K) :=
  fun _ ↦ by simp [degreeOf_X]; split_ifs <;> omega

theorem polyMA_mul_X_seven {B : MvPolynomial (Fin 8) K} (hB : PolyMA B)
    (h7 : (7 : Fin 8) ∉ B.vars) : PolyMA (B * X 7) :=
  polyMA_mul_of_disjoint hB polyMA_X_seven (vars_subset_compl h7)
    (show (X 7 : MvPolynomial (Fin 8) K).vars ⊆ {7} by simp) disjoint_compl_left

private theorem coeff_eq_zero_of_not_mem_vars {P : MvPolynomial (Fin 8) K} {r : Fin 8}
    (hr : r ∉ P.vars) (S : Finset (Fin 8)) (hS : r ∈ S) :
    P.coeff (Multiaffine.squarefreeExponent S) = 0 := by
  by_contra h
  apply hr
  refine (mem_vars_iff_mem_support r).mpr ⟨_, mem_support_iff.mpr h, ?_⟩
  rw [Multiaffine.squarefreeExponent_support]
  exact hS

theorem checkerPoly_orient [Infinite K] (A : MvPolynomial (Fin 8) K) (s e : Bool) :
    checkerPoly (orient (content A s) e * X 7) =
      C (-1) * (orient (content A (!s)) e * X 7) := by
  rw [checkerPoly_mul_X_seven]
  congr 2
  have hc : checkerPoly (content A s) = content A (!s) := by
    cases s
    · rfl
    · exact checkerPoly_checkerPoly A
  cases e
  · exact hc
  · simp only [orient, Bool.cond_true, checkerPoly_rename_gen_two, hc]

/-! ### Sign-homogeneous points of a vertex common orbit -/

private theorem eval_update_seven {F : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ F.vars)
    (x : Fin 8 → K) (t : K) : eval (update x 7 t) F = eval x F :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun i hi _ ↦ by
    have hi7 : i ≠ 7 := fun h ↦ h7 (h ▸ hi)
    simp [update_of_ne hi7]) rfl

/-- A sign-homogeneous product of a nonzero content with an affine top factor whose
top coefficient is nonzero has no constant term in that factor. -/
theorem translation_eq_zero_of_signHom [Infinite K] (htwo : (2 : K) ≠ 0)
    {F : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ F.vars) (hF : F ≠ 0) {κ a b : K}
    (hκ : κ ≠ 0) (ha : a ≠ 0) (hs : SignHom (evalP (C κ * (F * (C a * X 7 + C b))))) :
    b = 0 := by
  obtain ⟨ε, hε⟩ := hs
  have key : ∀ (x : Fin 8 → K) (t : K),
      κ * (eval (fun j ↦ -x j) F * (a * -t + b)) = ε * (κ * (eval x F * (a * t + b))) := by
    intro x t
    have h := hε (update x 7 t)
    have e1 : (fun j ↦ -update x 7 t j) = update (fun j ↦ -x j) 7 (-t) := by
      funext j
      by_cases hj : j = 7
      · subst hj; simp
      · simp [update_of_ne hj]
    simp only [evalP, map_mul, map_add, eval_C, eval_X] at h
    rw [e1, eval_update_seven h7, eval_update_seven h7] at h
    simpa using h
  have hneg : ∀ y : Fin 8 → K, eval (fun j ↦ -y j) F = -ε * eval y F := by
    intro y
    have h0 := key y 0
    have h1 := key y 1
    have hm : (κ * a) * (eval (fun j ↦ -y j) F + ε * eval y F) = 0 := by
      linear_combination h0 - h1
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd h (mul_ne_zero hκ ha)
    · linear_combination h
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr hF
  have hε0 : ε ≠ 0 := by
    intro hε0
    have h := hneg (fun j ↦ -x j)
    simp only [neg_neg, hε0, neg_zero, zero_mul] at h
    exact hx h
  have h0 := key x 0
  rw [hneg x] at h0
  have hm : ((2 : K) * ε * κ * eval x F) * b = 0 := by linear_combination -h0
  rcases mul_eq_zero.mp hm with h | h
  · exfalso
    simp only [mul_eq_zero, htwo, hε0, hκ, hx, or_self] at h
  · exact h

/-- A diagonal pullback is a dilation, up to the eighth power of the denominator. -/
theorem eval_cubePull_diag {T : MvPolynomial (Fin 8) K} (hT : PolyMA T) (a : K) {d : K}
    (hd : d ≠ 0) (f : Fin 8 → K) :
    eval f (cubePull T (fun _ ↦ (a, 0, 0, d))) = d ^ 8 * eval (fun k ↦ a / d * f k) T := by
  conv_rhs => rw [← cubePull_id hT]
  simp only [eval_cubePull, homogC, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have hS : ∏ k ∈ S, (a * f k + 0) = (∏ k ∈ S, d) * ∏ k ∈ S, (1 * (a / d * f k) + 0) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun k _ ↦ by simp only [one_mul, add_zero]; field_simp
  have hall : (∏ k ∈ S, d) * ∏ k ∈ Sᶜ, d = d ^ 8 := by
    rw [prod_mul_prod_compl]
    simp
  have h1 : ∏ k ∈ Sᶜ, (0 * f k + d) = ∏ k ∈ Sᶜ, d := prod_congr rfl fun k _ ↦ by ring
  have h2 : ∏ k ∈ Sᶜ, (0 * (a / d * f k) + 1) = 1 := prod_eq_one fun k _ ↦ by ring
  rw [hS, h1, h2, ← hall]
  ring

private theorem signHom_of_signHom_diag [Infinite K] {T : MvPolynomial (Fin 8) K}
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
  have hk : κ * d ^ 8 ≠ 0 := mul_ne_zero hκ (pow_ne_zero 8 hd)
  apply mul_left_cancel₀ hk
  simp only [evalP]
  linear_combination h

private theorem signHom_of_orient {Q : MvPolynomial (Fin 8) K} (e : Bool)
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

private theorem twist_twist (Q : (Fin 8 → K) → K) :
    twist checkerboard (twist checkerboard Q) = Q := by
  funext f
  simp only [twist]
  congr 1
  funext j
  rw [← mul_assoc, checkerboard_mul_self, one_mul]

/-- Membership in one of the two content branches. The checkerboard branch requires
sign-homogeneity of the original source. -/
def Branch (A P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s : Bool, (s = true → SignHom (evalP (A * X 7))) ∧ ComOrbit (content A s * X 7) P

/-- An admitted twist at a generically agreeing sign-homogeneous point of a branch lands in
the other branch. The absent slot forces the common datum to be a dilation. -/
theorem branch_twist [Infinite K] (htwo : (2 : K) ≠ 0) {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {r : Fin 8} (hr7 : r ≠ 7) (hr : r ∉ A.vars)
    {P P' : MvPolynomial (Fin 8) K} (hB : Branch A P) (hGP : GenericAgree (evalP P))
    (hsP : SignHom (evalP P)) (ht : evalP P' = twist checkerboard (evalP P)) :
    Branch A P' := by
  obtain ⟨s, hs, κ, hκ, e, ⟨a, b, c, d⟩, hg, rfl⟩ := hB
  rw [orient_mul_X_seven] at hGP hsP ht
  set B := orient (content A s) e with hBdef
  have hBMA : PolyMA B := polyMA_orient hA s e
  have hB7 : (7 : Fin 8) ∉ B.vars := seven_not_mem_orient h7 s e
  obtain ⟨hr'7, hr'⟩ := absent_orient hr7 hr s e
  have ha : a ≠ 0 := topCoefficient_ne_zero_of_genericAgree hBMA hB7 κ (a, b, c, d) hGP
  have hP0 := ne_zero_of_genericAgree_evalP hGP
  have hT0 : B * X 7 ≠ 0 := fun h ↦ hP0 (by simp [h, cubePull])
  have hr'T : cond e (Symmetry.gen 2 r) r ∉ (B * X 7).vars := fun h ↦ by
    rcases mem_union.mp (vars_mul B (X 7) h) with h | h
    · exact hr' h
    · exact hr'7 (by simpa using h)
  have hcd := OddSupportCommonOrbit.denominator_pure_of_signHom htwo
    (polyMA_mul_X_seven hBMA hB7) hT0 (coeff_eq_zero_of_not_mem_vars hr'T) hg hκ hsP
  have hb : b = 0 := by
    rw [cubePull_vertex_product hBMA hB7] at hsP hP0
    refine translation_eq_zero_of_signHom htwo (F := facePull ({7}ᶜ : Finset (Fin 8))
      (fun _ ↦ (a, b, c, d)) B) (fun h ↦ ?_) (fun h ↦ hP0 (by simp [h])) hκ ha hsP
    exact mem_compl.mp (vars_facePull_subset _ _ _ h) (mem_singleton_self 7)
  subst hb
  have hd : d ≠ 0 := fun h ↦ hg (by simp [gdet, h])
  have hc : c = 0 := hcd.resolve_right hd
  subst hc
  have hTMA := polyMA_mul_X_seven hBMA hB7
  refine ⟨!s, fun hs' ↦ ?_, -κ, neg_ne_zero.mpr hκ, e, (a, 0, 0, d), hg, ?_⟩
  · have hs0 : s = false := by simpa using hs'
    subst hs0
    have h1 := signHom_of_signHom_diag hTMA hκ ha hd hsP
    rw [hBdef, ← orient_mul_X_seven] at h1
    exact signHom_of_orient e h1
  · rw [orient_mul_X_seven]
    apply MvPolynomial.funext
    intro f
    have hf := congrFun ht f
    simp only [evalP, twist, map_mul, eval_C] at hf
    rw [hf, map_mul, eval_C, eval_cubePull_diag hTMA a hd,
      eval_cubePull_diag (polyMA_mul_X_seven (polyMA_orient hA (!s) e)
        (seven_not_mem_orient h7 (!s) e)) a hd]
    have hc : MvPolynomial.eval (fun k ↦ a / d * (checkerboard k * f k)) (B * X 7) =
        -MvPolynomial.eval (fun k ↦ a / d * f k) (orient (content A (!s)) e * X 7) := by
      have e1 : (fun k ↦ a / d * (checkerboard k * f k)) =
          fun j ↦ checkerboard j * (a / d * f j) := by
        funext j; ring
      rw [e1, ← eval_checkerPoly, hBdef, checkerPoly_orient, map_mul, eval_C]
      ring
    rw [hc]
    ring

/-- The link given by one declared step, symmetric for multiaffine polynomials. -/
private def Link (P₁ P₂ : MvPolynomial (Fin 8) K) : Prop :=
  ComOrbit P₁ P₂ ∨ (SignHom (evalP P₁) ∧ evalP P₂ = twist checkerboard (evalP P₁))

private theorem link_symm {P₁ P₂ : MvPolynomial (Fin 8) K} (hP₁ : PolyMA P₁)
    (h : Link P₁ P₂) : Link P₂ P₁ := by
  rcases h with h | ⟨hs, ht⟩
  · exact Or.inl (comOrbit_symm hP₁ h)
  · refine Or.inr ⟨ht ▸ signHom_twist checkerboard hs, ?_⟩
    rw [ht, twist_twist]

private theorem branch_link [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {r : Fin 8} (hr7 : r ≠ 7) (hr : r ∉ A.vars)
    {P₁ P₂ : MvPolynomial (Fin 8) K} (hL : Link P₁ P₂)
    (hG : GenericAgree (evalP P₁)) (hB : Branch A P₁) : Branch A P₂ := by
  rcases hL with hc | ⟨hs, ht⟩
  · obtain ⟨s, hs, hO⟩ := hB
    exact ⟨s, hs, comOrbit_trans
      (polyMA_mul_X_seven (polyMA_content hA s) (fun h ↦ h7 (by
        cases s
        · exact h
        · exact vars_checkerPoly_subset A h))) hO hc⟩
  · by_cases htwo : (2 : K) = 0
    · have hχ : (checkerboard : Fin 8 → K) = fun _ ↦ 1 := by
        funext j
        have hm : (-1 : K) = 1 := by linear_combination -htwo
        fin_cases j <;> simp [checkerboard, hm]
      have hPP : P₂ = P₁ := MvPolynomial.funext fun f ↦ by
        have := congrFun ht f
        simpa [evalP, twist, hχ] using this
      exact hPP ▸ hB
    · exact branch_twist htwo hA h7 hr7 hr hB hG hs ht

/-- Necessity: every declared target of the vertex product lies in one of the two
branches. No target premise is used. -/
theorem branch_of_u0DeclEquiv [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {r : Fin 8} (hr7 : r ≠ 7) (hr : r ∉ A.vars)
    (hG : GenericAgree (evalP (A * X 7))) (h : U0DeclEquiv (evalP (A * X 7)) (evalP R)) :
    Branch A R := by
  have hAX := polyMA_mul_X_seven hA h7
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦
    GenericAgree Q ∧ ∃ P, PolyMA P ∧ evalP P = Q ∧ Branch A P
  have key : ∀ Q Q', U0DeclEquiv Q Q' → (Φ Q ↔ Φ Q') := by
    intro Q Q' hQ
    induction hQ with
    | rel x y hs =>
      obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
      obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
      have hL : Link P₁ P₂ := comOrbit_or_twist_of_u0DeclStep hP₁ hP₂ hs
      have hGi := genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.rel _ _ hs)
      constructor
      · rintro ⟨hG₁, P, hP, hPx, hB⟩
        have e : P = P₁ := MvPolynomial.funext fun f ↦ congrFun hPx f
        subst e
        exact ⟨hGi.mp hG₁, P₂, hP₂, rfl, branch_link hA h7 hr7 hr hL hG₁ hB⟩
      · rintro ⟨hG₂, P, hP, hPy, hB⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        exact ⟨hGi.mpr hG₂, P₁, hP₁, rfl,
          branch_link hA h7 hr7 hr (link_symm hP₁ hL) hG₂ hB⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨-, P, hP, he, hB⟩ := (key _ _ h).mp
    ⟨hG, A * X 7, hAX, rfl, false, by simp, comOrbit_refl hAX⟩
  have e : P = R := MvPolynomial.funext fun f ↦ congrFun he f
  exact e ▸ hB

/-! ### The exact target relation -/

/-- The exact declared class: a nonzero scalar times a common pullback, with nonzero top
numerator coefficient, of an oriented content branch times `X 7`. The checkerboard branch
is present exactly when the source is sign-homogeneous. There is no target premise. -/
def VertexTargetRel (A R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ s : Bool, (s = true → SignHom (evalP (A * X 7))) ∧ ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool,
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ g.1 ≠ 0 ∧
      R = C κ * cubePull (orient (content A s) e * X 7) (fun _ ↦ g)

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {κ : K} (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)),
    Or.inl ⟨κ, hκ, ?_⟩⟩
  ext f
  simp [evalP]

private theorem declared_rho {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    U0DeclEquiv (evalP P) (evalP (rename (Symmetry.gen 2) P)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP (polyMA_rename_gen_two hP),
    Or.inr (Or.inr (Or.inl (by rw [← evalP_rename_gen_two])))⟩

/-- A sign-homogeneous nonzero source admits the checkerboard twist; the result is the
checkerboard content branch up to the scalar `-1`. -/
theorem u0DeclEquiv_checker_branch [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) (hA0 : A * X 7 ≠ 0)
    (hs : SignHom (evalP (A * X 7))) :
    U0DeclEquiv (evalP (A * X 7)) (evalP (checkerPoly A * X 7)) := by
  have hAX := polyMA_mul_X_seven hA h7
  obtain ⟨ε, hε⟩ := hs
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr hA0
  have hε0 : ε ≠ 0 := by
    intro h0
    have h := hε (fun j ↦ -x j)
    simp only [neg_neg, h0, zero_mul] at h
    exact hx h
  have hstep : U0DeclEquiv (evalP (A * X 7)) (evalP (checkerPoly (A * X 7))) := by
    rw [evalP_checkerPoly]
    exact Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hAX,
      multiAffine_twist _ (multiAffine_evalP hAX), Or.inr (Or.inr (Or.inr ⟨rfl, ε, hε0, hε⟩))⟩
  have hsc := declared_scalar (polyMA_checkerPoly hAX) (neg_ne_zero.mpr (one_ne_zero (α := K)))
  have hcc : C (-1) * checkerPoly (A * X 7) = checkerPoly A * X 7 := by
    rw [checkerPoly_mul_X_seven, ← mul_assoc, ← C_mul]
    simp
  rw [hcc] at hsc
  exact Relation.EqvGen.trans _ _ _ hstep hsc

/-- Sufficiency: every member of `VertexTargetRel` is reached by original declared steps,
with the original nineteen-pole witness for the common pullback. -/
theorem u0DeclEquiv_of_vertexTargetRel [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) (hG : GenericAgree (evalP (A * X 7)))
    (h : VertexTargetRel A R) : U0DeclEquiv (evalP (A * X 7)) (evalP R) := by
  obtain ⟨s, hs, κ, hκ, e, g, hg, ha, rfl⟩ := h
  have hA0 := ne_zero_of_genericAgree_evalP hG
  have h1 : U0DeclEquiv (evalP (A * X 7)) (evalP (content A s * X 7)) := by
    cases s
    · exact Relation.EqvGen.refl _
    · exact u0DeclEquiv_checker_branch hA h7 hA0 (hs rfl)
  have hCMA := polyMA_mul_X_seven (polyMA_content hA s) (seven_not_mem_orient h7 s false)
  have h2 : U0DeclEquiv (evalP (A * X 7)) (evalP (orient (content A s) e * X 7)) := by
    cases e
    · exact h1
    · have := declared_rho hCMA
      have ho := orient_mul_X_seven (content A s) true
      simp only [Bool.cond_true] at ho
      rw [ho] at this
      exact Relation.EqvGen.trans _ _ _ h1 this
  have hOMA := polyMA_mul_X_seven (polyMA_orient hA s e) (seven_not_mem_orient h7 s e)
  have hG2 := (genericAgree_iff_of_u0DeclEquiv h2).mp hG
  exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _
    (u0DeclEquiv_vertex_product_pull hOMA hG2 hg ha)
    (declared_scalar (polyMA_cubePull _ _) hκ))

/-- **Exact arbitrary-target classification of vertex content with an absent lower slot.**
For multiaffine `A` independent of slot `7` and of some slot `r ≠ 7`, with `A * X 7`
generically agreeing (equivalently `baseFace A ≠ 0`), a polynomial `R` is declared
equivalent to `A * X 7` iff `VertexTargetRel A R`. The content may have mixed degree; there is
no target multiaffinity, support, homogeneity or agreement premise, and the field is any
infinite field (characteristic two included). -/
theorem u0DeclEquiv_vertex_target_iff [Infinite K] {A R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {r : Fin 8} (hr7 : r ≠ 7) (hr : r ∉ A.vars)
    (hG : GenericAgree (evalP (A * X 7))) :
    U0DeclEquiv (evalP (A * X 7)) (evalP R) ↔ VertexTargetRel A R := by
  refine ⟨fun h ↦ ?_, u0DeclEquiv_of_vertexTargetRel hA h7 hG⟩
  have hGR := (genericAgree_iff_of_u0DeclEquiv h).mp hG
  obtain ⟨s, hs, κ, hκ, e, g, hg, hR⟩ := branch_of_u0DeclEquiv hA h7 hr7 hr hG h
  rw [orient_mul_X_seven] at hR
  refine ⟨s, hs, κ, hκ, e, g, hg, ?_, hR⟩
  rw [hR] at hGR
  exact topCoefficient_ne_zero_of_genericAgree (polyMA_orient hA s e)
    (seven_not_mem_orient h7 s e) κ g hGR

/-- Source-side closure: every member `S` of the class (for example a shifted kernel
`cubePull (A * X 7) (fun _ ↦ (1, t, 0, 1))`, by `cubePull_vertex_product` the product of a
translated content with `X 7 + t`) has exactly the same arbitrary declared targets. -/
theorem u0DeclEquiv_source_iff [Infinite K] {A S R : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {r : Fin 8} (hr7 : r ≠ 7) (hr : r ∉ A.vars)
    (hG : GenericAgree (evalP (A * X 7))) (hS : VertexTargetRel A S) :
    U0DeclEquiv (evalP S) (evalP R) ↔ VertexTargetRel A R := by
  have h0 := u0DeclEquiv_of_vertexTargetRel hA h7 hG hS
  rw [← u0DeclEquiv_vertex_target_iff hA h7 hr7 hr hG]
  exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h0 h,
    fun h ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h0) h⟩

/-- Without sign-homogeneity of the source, the declared class is exactly the common orbit
with nonzero top numerator coefficient: no checkerboard twist is ever admitted. -/
theorem u0DeclEquiv_vertex_target_iff_of_not_signHom [Infinite K]
    {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {r : Fin 8}
    (hr7 : r ≠ 7) (hr : r ∉ A.vars) (hG : GenericAgree (evalP (A * X 7)))
    (hns : ¬ SignHom (evalP (A * X 7))) :
    U0DeclEquiv (evalP (A * X 7)) (evalP R) ↔
      ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool, ∃ g : K × K × K × K, gdet g ≠ 0 ∧ g.1 ≠ 0 ∧
        R = C κ * cubePull (orient A e * X 7) (fun _ ↦ g) := by
  rw [u0DeclEquiv_vertex_target_iff hA h7 hr7 hr hG]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s
    · exact h
    · exact absurd (hs rfl) hns
  · exact fun h ↦ ⟨false, fun h' ↦ absurd h' (by simp), h⟩

/-! ### Vertex content with no sign-homogeneous projective point

This part needs no absent slot: it reaches vertex content using all seven lower slots. -/

/-- No point `X ↦ X / (τ X + 1)` of either oriented source is sign-homogeneous. With a
dilation, these are all common projective points with zero numerator translation. -/
def NoSignHomPoint (A : MvPolynomial (Fin 8) K) : Prop :=
  ∀ (e : Bool) (τ : K), ¬ SignHom (evalP (cubePull (orient A e * X 7) (fun _ ↦ (1, 0, τ, 1))))

/-- Under `NoSignHomPoint`, no generically agreeing point of the common orbit is
sign-homogeneous outside characteristic two. -/
theorem not_signHom_of_noSignHomPoint [Infinite K] (htwo : (2 : K) ≠ 0)
    {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars)
    (hN : NoSignHomPoint A) {P : MvPolynomial (Fin 8) K} (hO : ComOrbit (A * X 7) P)
    (hGP : GenericAgree (evalP P)) : ¬ SignHom (evalP P) := by
  intro hsP
  obtain ⟨κ, hκ, e, ⟨a, b, c, d⟩, hg, rfl⟩ := hO
  rw [orient_mul_X_seven] at hGP hsP
  have hBMA : PolyMA (orient A e) := polyMA_orient hA false e
  have hB7 : (7 : Fin 8) ∉ (orient A e).vars := seven_not_mem_orient h7 false e
  have ha : a ≠ 0 := topCoefficient_ne_zero_of_genericAgree hBMA hB7 κ (a, b, c, d) hGP
  have hP0 := ne_zero_of_genericAgree_evalP hGP
  have hb : b = 0 := by
    rw [cubePull_vertex_product hBMA hB7] at hsP hP0
    refine translation_eq_zero_of_signHom htwo (F := facePull ({7}ᶜ : Finset (Fin 8))
      (fun _ ↦ (a, b, c, d)) (orient A e)) (fun h ↦ ?_) (fun h ↦ hP0 (by simp [h])) hκ ha hsP
    exact mem_compl.mp (vars_facePull_subset _ _ _ h) (mem_singleton_self 7)
  subst hb
  have hd : d ≠ 0 := fun h ↦ hg (by simp [gdet, h])
  have hTMA := polyMA_mul_X_seven hBMA hB7
  have hpull : cubePull (orient A e * X 7) (fun _ ↦ (a, 0, c, d)) =
      cubePull (cubePull (orient A e * X 7) (fun _ ↦ (1, 0, c / a, 1)))
        (fun _ ↦ (a, 0, 0, d)) := by
    rw [cubePull_cubePull hTMA]
    congr 1
    funext k
    simp [gmul, div_mul_cancel₀ _ ha]
  rw [hpull] at hsP
  exact hN e (c / a) (signHom_of_signHom_diag (polyMA_cubePull _ _) hκ ha hd hsP)

/-- **Exact arbitrary-target classification without a sign-homogeneous projective point.**
For multiaffine `A` independent of slot `7` (no absent lower slot required), with `A * X 7`
generically agreeing and `NoSignHomPoint A`, the declared class is exactly the common orbit with
nonzero top numerator coefficient. Any infinite field; there is no target premise. In
characteristic two `NoSignHomPoint` never holds, so the statement is vacuous there. -/
theorem u0DeclEquiv_vertex_target_iff_of_noSignHomPoint [Infinite K]
    {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars)
    (hG : GenericAgree (evalP (A * X 7))) (hN : NoSignHomPoint A) :
    U0DeclEquiv (evalP (A * X 7)) (evalP R) ↔
      ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool, ∃ g : K × K × K × K, gdet g ≠ 0 ∧ g.1 ≠ 0 ∧
        R = C κ * cubePull (orient A e * X 7) (fun _ ↦ g) := by
  have hAX := polyMA_mul_X_seven hA h7
  constructor
  · intro h
    let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦
      GenericAgree Q ∧ ∃ P, PolyMA P ∧ evalP P = Q ∧ ComOrbit (A * X 7) P
    have step : ∀ P₁ P₂ : MvPolynomial (Fin 8) K, Link P₁ P₂ → GenericAgree (evalP P₁) →
        ComOrbit (A * X 7) P₁ → ComOrbit (A * X 7) P₂ := by
      intro P₁ P₂ hL hG₁ hO
      rcases hL with hc | ⟨hs, ht⟩
      · exact comOrbit_trans hAX hO hc
      · by_cases htwo : (2 : K) = 0
        · have hχ : (checkerboard : Fin 8 → K) = fun _ ↦ 1 := by
            funext j
            have hm : (-1 : K) = 1 := by linear_combination -htwo
            fin_cases j <;> simp [checkerboard, hm]
          have hPP : P₂ = P₁ := MvPolynomial.funext fun f ↦ by
            have := congrFun ht f
            simpa [evalP, twist, hχ] using this
          exact hPP ▸ hO
        · exact absurd hs (not_signHom_of_noSignHomPoint htwo hA h7 hN hO hG₁)
    have key : ∀ Q Q', U0DeclEquiv Q Q' → (Φ Q ↔ Φ Q') := by
      intro Q Q' hQ
      induction hQ with
      | rel x y hs =>
        obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
        obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
        have hL : Link P₁ P₂ := comOrbit_or_twist_of_u0DeclStep hP₁ hP₂ hs
        have hGi := genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.rel _ _ hs)
        constructor
        · rintro ⟨hG₁, P, hP, hPx, hO⟩
          have e : P = P₁ := MvPolynomial.funext fun f ↦ congrFun hPx f
          subst e
          exact ⟨hGi.mp hG₁, P₂, hP₂, rfl, step _ _ hL hG₁ hO⟩
        · rintro ⟨hG₂, P, hP, hPy, hO⟩
          have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
          subst e
          exact ⟨hGi.mpr hG₂, P₁, hP₁, rfl, step _ _ (link_symm hP₁ hL) hG₂ hO⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    obtain ⟨hGR, P, hP, he, κ, hκ, e, g, hg, hPe⟩ :=
      (key _ _ h).mp ⟨hG, A * X 7, hAX, rfl, comOrbit_refl hAX⟩
    have hPR : P = R := MvPolynomial.funext fun f ↦ congrFun he f
    subst hPR
    rw [orient_mul_X_seven] at hPe
    refine ⟨κ, hκ, e, g, hg, ?_, hPe⟩
    rw [← he, hPe] at hGR
    exact topCoefficient_ne_zero_of_genericAgree (polyMA_orient hA false e)
      (seven_not_mem_orient h7 false e) κ g hGR
  · rintro ⟨κ, hκ, e, g, hg, ha, rfl⟩
    exact u0DeclEquiv_of_vertexTargetRel hA h7 hG
      ⟨false, fun h ↦ absurd h (by simp), κ, hκ, e, g, hg, ha, rfl⟩

/-- Homogeneous polynomials are sign-homogeneous. -/
theorem signHom_of_isHomogeneous {P : MvPolynomial (Fin 8) K} {m : ℕ}
    (hh : P.IsHomogeneous m) : SignHom (evalP P) := by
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

/-- Homogeneous vertex content missing a lower slot: the complete declared class against
arbitrary targets (not only homogeneous ones), with both content branches present. -/
theorem u0DeclEquiv_vertex_target_iff_of_isHomogeneous [Infinite K]
    {A R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (h7 : (7 : Fin 8) ∉ A.vars) {r : Fin 8}
    (hr7 : r ≠ 7) (hr : r ∉ A.vars) {d : ℕ} (hh : A.IsHomogeneous d)
    (hG : GenericAgree (evalP (A * X 7))) :
    U0DeclEquiv (evalP (A * X 7)) (evalP R) ↔
      ∃ s : Bool, ∃ κ : K, κ ≠ 0 ∧ ∃ e : Bool, ∃ g : K × K × K × K, gdet g ≠ 0 ∧ g.1 ≠ 0 ∧
        R = C κ * cubePull (orient (content A s) e * X 7) (fun _ ↦ g) := by
  rw [u0DeclEquiv_vertex_target_iff hA h7 hr7 hr hG]
  have hs : SignHom (evalP (A * X 7)) := signHom_of_isHomogeneous (hh.mul (isHomogeneous_X K 7))
  exact ⟨fun ⟨s, _, h⟩ ↦ ⟨s, h⟩, fun ⟨s, h⟩ ↦ ⟨s, fun _ ↦ hs, h⟩⟩

end

end IntegrableSystems.CubeType.MixedVertexTargets
