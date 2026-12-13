module

public import IntegrableSystems.Classification.CubeTypeMixedEdgeQuotient

/-!
# Declared classes as common orbits of parity-twisted sources

For every multiaffine `P`, a declared class is a union of common orbits of the *twisted sources*
`tsrc P m = cubePull P (parMu 1 m)`: the identity on the even slots `0, 4, 5, 6` and one Möbius
datum `m` on the odd slots `1, 2, 3, 7`.

The reason is one identity. For a common datum `g` with `gdet g ≠ 0`,
`checkerPoly (cubePull Q g) = (gdet g)⁻⁴ · cubePull (tsrc Q (tw g)) g`, where
`tw g = g · diag(-1, 1) · adj g` is the involution conjugate to the sign change. So the twist at a
sign-homogeneous point `cubePull (tsrc P m) g` of the orbit of a twisted source is a point of the
orbit of the twisted source with odd datum `m · tw g`.

* `TwReach P m`: the odd data reached from `1` by these steps.
* `TwClass P R`: `R` is in the common orbit of `tsrc P m` for a reached `m`.
* `twClass_of_u0DeclEquiv`: every declared target is in `TwClass` (infinite field; no agreement,
  characteristic or pole hypothesis).
* `signHom_cubePull_iff`: `cubePull Q g` is sign-homogeneous iff the common pullback by `tw g`
  fixes `Q` up to a scalar. The step condition is a stabiliser condition.

When the sign-homogeneous points have diagonal or antidiagonal data, `tw g` is the sign change
itself and `TwReach` is `{1, diag(-1, 1)}`: the two-branch quotients of the pairing, cubic-face
and edge modules. On the exceptional strata `tw g` varies with `g`.

The converse (sufficiency) needs pole witnesses at the twisted sources; see
`CubeTypeMixedTwistedPole`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.MixedTwistedOrbit

open Function Finset MvPolynomial
open HomRedVertexQuotient MixedVertexTargets MixedVertexComplete MixedPairQuotient

noncomputable section

variable {K : Type*} [Field K]

/-! ### The twist datum -/

/-- The odd-slot datum of the twist at the common datum `g`: `g · diag(-1, 1) · adj g`. -/
def tw (g : K × K × K × K) : K × K × K × K := gmul (gmul g (-1, 0, 0, 1)) (gadj g)

theorem tw_eq (a b c d : K) :
    tw (a, b, c, d) = (-(a * d + b * c), 2 * (a * b), -(2 * (c * d)), a * d + b * c) := by
  simp only [tw, gmul, gadj, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem gdet_tw (g : K × K × K × K) : gdet (tw g) = -(gdet g ^ 2) := by
  rw [tw, gdet_gmul, gdet_gmul, gdet_gadj]
  simp only [gdet]
  ring

theorem gdet_tw_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0) : gdet (tw g) ≠ 0 := by
  rw [gdet_tw]
  exact neg_ne_zero.mpr (pow_ne_zero 2 hg)

/-- The twist datum times the common datum is the sign-changed common datum, up to the
determinant. -/
theorem gmul_tw (g : K × K × K × K) :
    gmul (tw g) g = gmul (gmul g (-1, 0, 0, 1)) (gdet g, 0, 0, gdet g) := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [tw, gmul, gadj, gdet, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Twisted sources -/

/-- The twisted source: identity on the even slots, `m` on the odd slots. -/
def tsrc (P : MvPolynomial (Fin 8) K) (m : K × K × K × K) : MvPolynomial (Fin 8) K :=
  cubePull P (parMu (1, 0, 0, 1) m)

theorem polyMA_tsrc (P : MvPolynomial (Fin 8) K) (m : K × K × K × K) : PolyMA (tsrc P m) :=
  polyMA_cubePull _ _

theorem tsrc_one {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) : tsrc P (1, 0, 0, 1) = P := by
  rw [tsrc, show parMu ((1 : K), (0 : K), (0 : K), (1 : K)) (1, 0, 0, 1) = fun _ ↦ (1, 0, 0, 1)
    from funext fun k ↦ by fin_cases k <;> rfl, cubePull_id hP]

theorem tsrc_tsrc {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (m h : K × K × K × K) :
    tsrc (tsrc P m) h = tsrc P (gmul m h) := by
  rw [tsrc, tsrc, tsrc, cubePull_cubePull hP]
  congr 1
  funext k
  fin_cases k <;> simp [parMu, gmul]

theorem tsrc_C_mul (c : K) (P : MvPolynomial (Fin 8) K) (m : K × K × K × K) :
    tsrc (C c * P) m = C c * tsrc P m :=
  cubePull_C_mul c P _

private theorem cubePull_zero (μ : Fin 8 → K × K × K × K) :
    cubePull (0 : MvPolynomial (Fin 8) K) μ = 0 := by
  simp [cubePull]

/-- Slotwise invertible pullbacks are injective at zero. -/
theorem cubePull_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hP0 : P ≠ 0)
    {μ : Fin 8 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) : cubePull P μ ≠ 0 := by
  intro h
  have e : cubePull (cubePull P μ) (fun k ↦ gadj (μ k)) = C (∏ k, gdet (μ k)) * P := by
    rw [cubePull_cubePull hP]
    simp only [gmul_gadj]
    exact cubePull_scalar_all hP _
  rw [h, cubePull_zero] at e
  have hC : (C (∏ k, gdet (μ k)) : MvPolynomial (Fin 8) K) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact prod_ne_zero_iff.mpr fun k _ ↦ hμ k
  exact mul_ne_zero hC hP0 e.symm

theorem tsrc_ne_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hP0 : P ≠ 0)
    {m : K × K × K × K} (hm : gdet m ≠ 0) : tsrc P m ≠ 0 :=
  cubePull_ne_zero hP hP0 fun k ↦ by fin_cases k <;> simp [parMu, gdet] <;> exact hm

/-- **The twist identity.** The common pullback by `g` of the source twisted by `tw g` is the
checkerboard substitution of the common pullback by `g`, up to `(gdet g)⁴`. -/
theorem cubePull_tsrc_tw [Infinite K] {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (g : K × K × K × K) :
    cubePull (tsrc Q (tw g)) (fun _ ↦ g) =
      C (gdet g ^ 4) * checkerPoly (cubePull Q (fun _ ↦ g)) := by
  set dd : Fin 8 → K := ![1, gdet g, gdet g, gdet g, 1, 1, 1, gdet g] with hdd
  have hs : (fun k ↦ gmul (parMu (1, 0, 0, 1) (tw g) k) g) =
      fun k ↦ gmul (gmul g (checkerboard k, 0, 0, 1)) (dd k, 0, 0, dd k) := by
    funext k
    have h1 : gmul ((1 : K), (0 : K), (0 : K), (1 : K)) g =
        gmul (gmul g (1, 0, 0, 1)) (1, 0, 0, 1) := by
      obtain ⟨a, b, c, d⟩ := g
      simp [gmul]
    fin_cases k <;> simp only [parMu, checkerboard, hdd] <;>
      first
        | exact h1
        | exact gmul_tw g
  have hprod : ∏ k, dd k = gdet g ^ 4 := by
    simp only [hdd, Fin.prod_univ_eight]
    simp
    ring
  rw [checkerPoly_eq_cubePull (polyMA_cubePull _ _), tsrc, cubePull_cubePull hQ,
    cubePull_cubePull hQ, hs,
    ← cubePull_cubePull hQ (fun k ↦ gmul g (checkerboard k, 0, 0, 1)) (fun k ↦ (dd k, 0, 0, dd k)),
    cubePull_scalar_all (polyMA_cubePull _ _), hprod]

/-- **Sign-homogeneous points are stabiliser points.** For `gdet g ≠ 0`, the common pullback of
`Q` by `g` is sign-homogeneous iff the common pullback by `tw g` fixes `Q` up to a scalar. -/
theorem signHom_cubePull_iff [Infinite K] {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    SignHom (evalP (cubePull Q (fun _ ↦ g))) ↔
      ∃ c : K, cubePull Q (fun _ ↦ tw g) = C c * Q := by
  have hd8 : gdet g ^ 8 ≠ 0 := pow_ne_zero 8 hg
  have hback : ∀ Z : MvPolynomial (Fin 8) K, PolyMA Z →
      cubePull (cubePull Z (fun _ ↦ g)) (fun _ ↦ gadj g) = C (gdet g ^ 8) * Z := by
    intro Z hZ
    rw [cubePull_cubePull hZ]
    simp only [gmul_gadj]
    rw [cubePull_scalar_all hZ (fun _ ↦ gdet g)]
    simp
  have hfwd : cubePull (cubePull Q (fun _ ↦ tw g)) (fun _ ↦ g) =
      C (gdet g ^ 8) * npull (cubePull Q (fun _ ↦ g)) := by
    rw [npull, cubePull_cubePull hQ, cubePull_cubePull hQ]
    simp only [gmul_tw]
    rw [← cubePull_cubePull hQ (fun _ ↦ gmul g (-1, 0, 0, 1)) (fun _ ↦ (gdet g, 0, 0, gdet g)),
      cubePull_scalar_all (polyMA_cubePull _ _) (fun _ ↦ gdet g)]
    simp
  constructor
  · intro hs
    obtain ⟨ε, hε⟩ := npull_eq_of_signHom (polyMA_cubePull Q (fun _ ↦ g)) hs
    refine ⟨ε * gdet g ^ 8, ?_⟩
    have h1 : cubePull (npull (cubePull Q (fun _ ↦ g))) (fun _ ↦ gadj g) =
        cubePull Q (fun _ ↦ tw g) := by
      rw [npull, cubePull_cubePull hQ, cubePull_cubePull hQ]
      rfl
    rw [← h1, hε, cubePull_C_mul, hback Q hQ, ← mul_assoc, ← C_mul]
  · rintro ⟨c, hc⟩
    have h1 : C (gdet g ^ 8) * npull (cubePull Q (fun _ ↦ g)) =
        C c * cubePull Q (fun _ ↦ g) := by
      rw [← hfwd, hc, cubePull_C_mul]
    refine ⟨c / gdet g ^ 8, fun f ↦ ?_⟩
    have h2 := congrArg (MvPolynomial.eval f) h1
    rw [npull, map_mul, map_mul, eval_C, eval_C,
      eval_cubePull_diag (polyMA_cubePull Q (fun _ ↦ g)) (-1) one_ne_zero] at h2
    simp only [evalP]
    have h3 : (fun k ↦ (-1 : K) / 1 * f k) = fun j ↦ -f j := by
      funext k; ring
    rw [h3] at h2
    field_simp
    linear_combination h2

/-! ### Reached data and the class -/

/-- The odd data reached from the identity: at a sign-homogeneous point `g` of the orbit of the
source twisted by `m`, the twist leads to the source twisted by `m · tw g`. -/
inductive TwReach (P : MvPolynomial (Fin 8) K) : K × K × K × K → Prop
  | one : TwReach P (1, 0, 0, 1)
  | step {m g : K × K × K × K} : TwReach P m → gdet g ≠ 0 →
      SignHom (evalP (cubePull (tsrc P m) (fun _ ↦ g))) → TwReach P (gmul m (tw g))

theorem TwReach.gdet_ne_zero {P : MvPolynomial (Fin 8) K} {m : K × K × K × K}
    (h : TwReach P m) : gdet m ≠ 0 := by
  induction h with
  | one => simp [gdet]
  | step _ hg _ ih =>
    rw [gdet_gmul]
    exact mul_ne_zero ih (gdet_tw_ne_zero hg)

/-- The twisted class: the common orbits of the sources twisted by reached data. -/
def TwClass (P R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ m : K × K × K × K, TwReach P m ∧ ComOrbit (tsrc P m) R

theorem twClass_refl {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) : TwClass P P :=
  ⟨(1, 0, 0, 1), TwReach.one, by rw [tsrc_one hP]; exact comOrbit_refl hP⟩

/-! ### Necessity -/

omit [Field K] in
private theorem parMu_same (g : K × K × K × K) : parMu g g = fun _ ↦ g := by
  funext k; fin_cases k <;> rfl

private theorem cubePull_rename_const {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (g : K × K × K × K) :
    cubePull (rename (Symmetry.gen 2) P) (fun _ ↦ g) =
      rename (Symmetry.gen 2) (cubePull P (fun _ ↦ g)) := by
  rw [← parMu_same]
  exact cubePull_rename_gen_two hP g g

private theorem cubePull_cond_const {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (o : Bool)
    (g : K × K × K × K) :
    cubePull (cond o (rename (Symmetry.gen 2) P) P) (fun _ ↦ g) =
      cond o (rename (Symmetry.gen 2) (cubePull P (fun _ ↦ g))) (cubePull P (fun _ ↦ g)) := by
  cases o
  · rfl
  · exact cubePull_rename_const hP g

private theorem signHom_of_C_mul' {Q : MvPolynomial (Fin 8) K} {κ : K} (hκ : κ ≠ 0)
    (h : SignHom (evalP (C κ * Q))) : SignHom (evalP Q) := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, fun f ↦ ?_⟩
  have := hε f
  simp only [evalP, map_mul, eval_C] at this ⊢
  apply mul_left_cancel₀ hκ
  linear_combination this

private theorem signHom_of_cond' {Q : MvPolynomial (Fin 8) K} (o : Bool)
    (hs : SignHom (evalP (cond o (rename (Symmetry.gen 2) Q) Q))) : SignHom (evalP Q) := by
  cases o
  · exact hs
  · obtain ⟨ε, hε⟩ := hs
    refine ⟨ε, fun f ↦ ?_⟩
    have h := hε (f ∘ Symmetry.gen 2)
    simp only [Bool.cond_true, ← evalP_rename_gen_two] at h
    have hρ : ∀ j : Fin 8, Symmetry.gen 2 (Symmetry.gen 2 j) = j :=
      fun j ↦ Symmetry.genFun_genFun 2 j
    have e1 : ((fun j ↦ -(f ∘ Symmetry.gen 2) j) ∘ Symmetry.gen 2) = fun j ↦ -f j := by
      funext j; simp [hρ]
    have e2 : ((f ∘ Symmetry.gen 2) ∘ Symmetry.gen 2) = f := by
      funext j; simp [hρ]
    rw [e1, e2] at h
    exact h

private theorem checkerPoly_C_mul (κ : K) (Q : MvPolynomial (Fin 8) K) :
    checkerPoly (C κ * Q) = C κ * checkerPoly Q := by
  simp [checkerPoly]

private theorem checkerPoly_cond [Infinite K] (o : Bool) (Q : MvPolynomial (Fin 8) K) :
    checkerPoly (cond o (rename (Symmetry.gen 2) Q) Q) =
      cond o (rename (Symmetry.gen 2) (checkerPoly Q)) (checkerPoly Q) := by
  cases o
  · rfl
  · exact checkerPoly_rename_gen_two Q

/-- **The twist step.** The checkerboard twist of a sign-homogeneous member of the twisted class
is a member of the twisted class. -/
theorem twClass_twist [Infinite K] {P X Y : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hX : TwClass P X) (hs : SignHom (evalP X))
    (ht : evalP Y = twist checkerboard (evalP X)) : TwClass P Y := by
  obtain ⟨m, hm, κ, hκ, o, g, hg, rfl⟩ := hX
  have hS : PolyMA (tsrc P m) := polyMA_tsrc P m
  rw [cubePull_cond_const hS] at hs ht
  have hsg : SignHom (evalP (cubePull (tsrc P m) (fun _ ↦ g))) :=
    signHom_of_cond' o (signHom_of_C_mul' hκ hs)
  have hd4 : gdet g ^ 4 ≠ 0 := pow_ne_zero 4 hg
  have hY : Y = checkerPoly (C κ * cond o (rename (Symmetry.gen 2)
      (cubePull (tsrc P m) (fun _ ↦ g))) (cubePull (tsrc P m) (fun _ ↦ g))) :=
    MvPolynomial.funext fun f ↦ by
      have := congrFun ht f
      rw [← evalP_checkerPoly] at this
      exact this
  have hck : checkerPoly (cubePull (tsrc P m) (fun _ ↦ g)) =
      C (gdet g ^ 4)⁻¹ * cubePull (tsrc P (gmul m (tw g))) (fun _ ↦ g) := by
    rw [← tsrc_tsrc hP, cubePull_tsrc_tw hS, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd4, C_1,
      one_mul]
  refine ⟨gmul m (tw g), TwReach.step hm hg hsg, κ * (gdet g ^ 4)⁻¹,
    mul_ne_zero hκ (inv_ne_zero hd4), o, g, hg, ?_⟩
  rw [hY, checkerPoly_C_mul, checkerPoly_cond, hck, cubePull_cond_const (polyMA_tsrc P _)]
  cases o
  · simp only [Bool.cond_false]
    rw [C_mul, mul_assoc]
  · simp only [Bool.cond_true, map_mul, rename_C]
    rw [mul_assoc]

private def Link (P₁ P₂ : MvPolynomial (Fin 8) K) : Prop :=
  ComOrbit P₁ P₂ ∨ (SignHom (evalP P₁) ∧ evalP P₂ = twist checkerboard (evalP P₁))

private theorem twist_twist (Q : (Fin 8 → K) → K) :
    twist checkerboard (twist checkerboard Q) = Q := by
  funext f
  simp only [twist]
  congr 1
  funext j
  rw [← mul_assoc]
  fin_cases j <;> simp [checkerboard]

private theorem link_symm {P₁ P₂ : MvPolynomial (Fin 8) K} (hP₁ : PolyMA P₁)
    (h : Link P₁ P₂) : Link P₂ P₁ := by
  rcases h with h | ⟨hs, ht⟩
  · exact Or.inl (comOrbit_symm hP₁ h)
  · refine Or.inr ⟨ht ▸ signHom_twist checkerboard hs, ?_⟩
    rw [ht, twist_twist]

private theorem twClass_link [Infinite K] {P P₁ P₂ : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hL : Link P₁ P₂) (hB : TwClass P P₁) : TwClass P P₂ := by
  rcases hL with hc | ⟨hs, ht⟩
  · obtain ⟨m, hm, hO⟩ := hB
    exact ⟨m, hm, comOrbit_trans (polyMA_tsrc P m) hO hc⟩
  · exact twClass_twist hP hB hs ht

/-- **Necessity.** Over an infinite field, every declared target of a multiaffine `P` lies in the
common orbit of a twisted source with reached odd datum. No agreement, characteristic or pole
hypothesis. -/
theorem twClass_of_u0DeclEquiv [Infinite K] {P R : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : U0DeclEquiv (evalP P) (evalP R)) : TwClass P R := by
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦ ∃ X, PolyMA X ∧ evalP X = Q ∧ TwClass P X
  have key : ∀ Q Q', U0DeclEquiv Q Q' → (Φ Q ↔ Φ Q') := by
    intro Q Q' hQ
    induction hQ with
    | rel x y hs =>
      obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
      obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
      have hL : Link P₁ P₂ := comOrbit_or_twist_of_u0DeclStep hP₁ hP₂ hs
      constructor
      · rintro ⟨X, -, hXx, hB⟩
        have e : X = P₁ := MvPolynomial.funext fun f ↦ congrFun hXx f
        subst e
        exact ⟨P₂, hP₂, rfl, twClass_link hP hL hB⟩
      · rintro ⟨X, -, hXy, hB⟩
        have e : X = P₂ := MvPolynomial.funext fun f ↦ congrFun hXy f
        subst e
        exact ⟨P₁, hP₁, rfl, twClass_link hP (link_symm hP₁ hL) hB⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨X, -, hXe, hB⟩ := (key _ _ h).mp ⟨P, hP, rfl, twClass_refl hP⟩
  have hXR : X = R := MvPolynomial.funext fun f ↦ congrFun hXe f
  exact hXR ▸ hB

end

end IntegrableSystems.CubeType.MixedTwistedOrbit
