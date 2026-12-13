module

public import IntegrableSystems.Classification.CubeTypeN3Systems
public import IntegrableSystems.Classification.CubeTypeN2Cover

/-!
# O2-P: Per-Direction Spectral Parameters on the 4-Cube — Core Definitions

On the 4-cube `{0, 1}⁴` with four direction parameters `α = (α₀, α₁, α₂, α₃) : Fin 4 → A`,
each opposite pair of 3-faces `{x_l = 0}` and `{x_l = 1}` carries the **same** multiaffine
8-vertex rule `P (α_i) (α_j) (α_k)` where `{i < j < k} = {0, 1, 2, 3} \ {l}`:

* Lower face `ℓ` carries triple `lowerTriple ℓ`:
  `0 ↦ (0,1,2)`, `1 ↦ (0,1,3)`, `2 ↦ (0,2,3)`, `3 ↦ (1,2,3)`.
* Upper face `i` carries triple `upperTriple i`:
  `0 ↦ (1,2,3)`, `1 ↦ (0,2,3)`, `2 ↦ (0,1,3)`, `3 ↦ (0,1,2)` — the **exact opposite** of
  lower face `3 - i`.

## Main definitions and criteria

* `ParamRule A K`: parametric 8-vertex rule `A → A → A → (Fin 8 → K) → K`.
* `ParamPolyRule A K`: polynomial parametric rule `A → A → A → MvPolynomial (Fin 8) K`.
* `paramSystem P α`: the `FaceSystem K` placing `P` on the four opposite pairs of 3-faces.
* `paramRegPoly`, `paramCrossPoly`: the regularity polynomial `G` and cleared cross
  polynomials `C_{ij}` of `paramSystem P α`.
* `ParamGenericAgreeOn U P`: `GenericAgreeS (paramSystem P α)` for all `α` with `U α`.
* `ParamGenericAgree P`: `GenericAgreeS (paramSystem P α)` for all `α : Fin 4 → A`.
* `ParamPolyGenericAgree P`: for `P : K → K → K → MvPolynomial (Fin 8) K`, generic agreement
  on a nonempty principal Zariski-open subset `{h(α) ≠ 0} ⊆ K⁴`.
* `paramGenericAgreeS_iff`: exact polynomial criterion (`G ≠ 0 ∧ C₀₁ = C₀₂ = C₀₃ = 0`) over
  any infinite field.
* Cube symmetry & covariance predicates: `reflPerm`, `swapPerm12`, `swapPerm13`, `swapPerm23`,
  `ReflectionCovariant`, `S3Covariant`, `SignedReflCovariant`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Param

open Function MvPolynomial IntegrableSystems.CubeType

/-! ## Parametric rules and 4-cube face systems -/

/-- A parametric 8-vertex rule with parameter space `A` and field `K`. -/
abbrev ParamRule (A K : Type*) := A → A → A → (Fin 8 → K) → K

/-- A polynomial parametric 8-vertex rule `A → A → A → K[X₀,…,X₇]`. -/
abbrev ParamPolyRule (A K : Type*) [CommSemiring K] := A → A → A → MvPolynomial (Fin 8) K

/-- Evaluate a polynomial parametric rule pointwise to a `ParamRule`. -/
noncomputable def evalParamPoly {A K : Type*} [Field K] (P : ParamPolyRule A K) :
    ParamRule A K :=
  fun a b c ↦ evalP (P a b c)

/-- The opposite lower-face index of upper face `i`: `0 ↔ 3`, `1 ↔ 2`. -/
def oppFace : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- Upper triple `i` coincides with lower triple `oppFace i`. -/
theorem upperTriple_eq_lowerTriple_opp (i : Fin 4) :
    upperTriple i = lowerTriple (oppFace i) := by
  fin_cases i <;> rfl

/-- The 4-cube `FaceSystem` induced by a parametric rule `P` at direction parameters
`α : Fin 4 → A`: each opposite pair of 3-faces carries `P (α_i) (α_j) (α_k)`. -/
def paramSystem {A K : Type*} (P : ParamRule A K) (α : Fin 4 → A) : FaceSystem K where
  lower ℓ := P (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2))
  upper i := P (α (upperTriple i 0)) (α (upperTriple i 1)) (α (upperTriple i 2))

/-- Opposite faces of `paramSystem P α` carry the exact same rule. -/
theorem paramSystem_upper_eq_lower_opp {A K : Type*} (P : ParamRule A K) (α : Fin 4 → A)
    (i : Fin 4) :
    (paramSystem P α).upper i = (paramSystem P α).lower (oppFace i) := by
  simp only [paramSystem, upperTriple_eq_lowerTriple_opp]

/-- On the parameter diagonal `α = (a, a, a, a)`, `paramSystem` collapses to `FaceSystem.const`. -/
theorem paramSystem_const {A K : Type*} (P : ParamRule A K) (a : A) :
    paramSystem P (fun _ ↦ a) = FaceSystem.const (P a a a) := by
  rfl

section Field

variable {A K : Type*} [Field K]

/-- Every specialization `P a b c` is multiaffine. -/
def ParamMultiAffine (P : ParamRule A K) : Prop :=
  ∀ a b c : A, MultiAffine (P a b c)

/-- Every polynomial specialization `P a b c` has degree `≤ 1` in each vertex variable. -/
def ParamPolyMA (P : ParamPolyRule A K) : Prop :=
  ∀ a b c : A, PolyMA (P a b c)

/-- Polynomial multiaffinity implies functional multiaffinity. -/
theorem paramMultiAffine_of_polyMA {P : ParamPolyRule A K} (hP : ParamPolyMA P) :
    ParamMultiAffine (evalParamPoly P) :=
  fun a b c ↦ multiAffine_evalP (hP a b c)

/-- A multiaffine parametric rule yields a multiaffine `FaceSystem` for every `α`. -/
theorem paramSystem_multiAffine {P : ParamRule A K} (hP : ParamMultiAffine P) (α : Fin 4 → A) :
    (paramSystem P α).MultiAffine :=
  ⟨fun _ ↦ hP _ _ _, fun _ ↦ hP _ _ _⟩

noncomputable section Certificates

/-- The regularity polynomial `G(α; z)` of `paramSystem P α`. -/
def paramRegPoly (P : ParamRule A K) (α : Fin 4 → A) : MvPolynomial (Fin 11) K :=
  regPolyS (paramSystem P α)

/-- The cleared cross polynomial `C_{ij}(α; z)` of `paramSystem P α`. -/
def paramCrossPoly (P : ParamRule A K) (α : Fin 4 → A) (i j : Fin 4) : MvPolynomial (Fin 11) K :=
  crossPolyS (paramSystem P α) i j

/-- **Parametric generic agreement on a domain `U ⊆ A⁴`**: for every parameter 4-tuple `α` in `U`,
the 4-cube system `paramSystem P α` satisfies `GenericAgreeS`. -/
def ParamGenericAgreeOn (U : (Fin 4 → A) → Prop) (P : ParamRule A K) : Prop :=
  ∀ α : Fin 4 → A, U α → GenericAgreeS (paramSystem P α)

/-- **Unrestricted parametric generic agreement**: `GenericAgreeS (paramSystem P α)` for every
`α : Fin 4 → A`. -/
def ParamGenericAgree (P : ParamRule A K) : Prop :=
  ∀ α : Fin 4 → A, GenericAgreeS (paramSystem P α)

/-- **Zariski-generic parametric agreement** over `K⁴`: there exists a nonzero polynomial
`h ∈ K[α₀, α₁, α₂, α₃]` such that every `α` with `h(α) ≠ 0` satisfies
`GenericAgreeS (paramSystem P α)`. -/
def ParamZariskiGenericAgree (P : ParamRule K K) : Prop :=
  ∃ h : MvPolynomial (Fin 4) K, h ≠ 0 ∧
    ∀ α : Fin 4 → K, eval α h ≠ 0 → GenericAgreeS (paramSystem P α)

/-- **Exact polynomial criterion for pointwise parametric generic agreement** (infinite field):
`GenericAgreeS (paramSystem P α)` iff `paramRegPoly P α ≠ 0` and
`paramCrossPoly P α 0 1 = paramCrossPoly P α 0 2 = paramCrossPoly P α 0 3 = 0`. -/
theorem paramGenericAgreeS_iff [Infinite K] {P : ParamRule A K} (hP : ParamMultiAffine P)
    (α : Fin 4 → A) :
    GenericAgreeS (paramSystem P α) ↔
      paramRegPoly P α ≠ 0 ∧
        paramCrossPoly P α 0 1 = 0 ∧
        paramCrossPoly P α 0 2 = 0 ∧
        paramCrossPoly P α 0 3 = 0 :=
  genericAgreeS_iff (paramSystem_multiAffine hP α)

/-- **Exact polynomial criterion for `ParamGenericAgreeOn`** (infinite field). -/
theorem paramGenericAgreeOn_iff [Infinite K] {U : (Fin 4 → A) → Prop} {P : ParamRule A K}
    (hP : ParamMultiAffine P) :
    ParamGenericAgreeOn U P ↔
      ∀ α, U α →
        paramRegPoly P α ≠ 0 ∧
          paramCrossPoly P α 0 1 = 0 ∧
          paramCrossPoly P α 0 2 = 0 ∧
          paramCrossPoly P α 0 3 = 0 := by
  simp only [ParamGenericAgreeOn, paramGenericAgreeS_iff hP]

/-- **Exact polynomial criterion for `ParamGenericAgree`** (infinite field). -/
theorem paramGenericAgree_iff [Infinite K] {P : ParamRule A K} (hP : ParamMultiAffine P) :
    ParamGenericAgree P ↔
      ∀ α,
        paramRegPoly P α ≠ 0 ∧
          paramCrossPoly P α 0 1 = 0 ∧
          paramCrossPoly P α 0 2 = 0 ∧
          paramCrossPoly P α 0 3 = 0 := by
  simp only [ParamGenericAgree, paramGenericAgreeS_iff hP]

/-- **Pointwise diagonal specialization**: if `ParamGenericAgreeOn U P` holds and the diagonal
tuple `(a, a, a, a)` lies in `U`, then `P a a a` satisfies `GenericAgree`. -/
theorem genericAgree_diag_of_mem {U : (Fin 4 → A) → Prop} {P : ParamRule A K}
    (h : ParamGenericAgreeOn U P) {a : A} (ha : U (fun _ ↦ a)) :
    GenericAgree (P a a a) := by
  have hS := h (fun _ ↦ a) ha
  rw [paramSystem_const, genericAgreeS_const_iff] at hS
  exact hS

/-- If `ParamGenericAgree P` holds everywhere, every diagonal specialization satisfies
`GenericAgree`. -/
theorem genericAgree_diag {P : ParamRule A K} (h : ParamGenericAgree P) (a : A) :
    GenericAgree (P a a a) :=
  genericAgree_diag_of_mem (U := fun _ ↦ True) (fun α _ ↦ h α) trivial

/-- A constant rule lifted to a parametric rule satisfies `ParamGenericAgree` iff it satisfies
`GenericAgree` (assuming `Nonempty A`). -/
theorem paramGenericAgree_const_iff [Nonempty A] (Q : (Fin 8 → K) → K) :
    ParamGenericAgree (fun (_ _ _ : A) ↦ Q) ↔ GenericAgree Q := by
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    exact genericAgree_diag h a
  · intro h α
    exact (genericAgreeS_const_iff Q).mpr h

/-- Scaling every face rule by a nonzero scalar `c(a, b, c) ≠ 0` preserves `GenericAgreeS`. -/
theorem faceSystem_scale_genericAgreeS {S : FaceSystem K} {cL cU : Fin 4 → K}
    (hL : ∀ ℓ, cL ℓ ≠ 0) (hU : ∀ i, cU i ≠ 0) :
    GenericAgreeS ⟨fun ℓ f ↦ cL ℓ * S.lower ℓ f, fun i f ↦ cU i * S.upper i f⟩ ↔
      GenericAgreeS S := by
  have hslope : ∀ (c : K) (Q : (Fin 8 → K) → K) (f : Fin 8 → K),
      slope (fun g ↦ c * Q g) f = c * slope Q f := fun c Q f ↦ by
    simp only [slope]; ring
  have hsolve : ∀ (c : K) (hc : c ≠ 0) (Q : (Fin 8 → K) → K) (f : Fin 8 → K),
      solve (fun g ↦ c * Q g) f = solve Q f := fun c hc Q f ↦ by
    rw [solve, solve, hslope, neg_mul_eq_mul_neg, mul_div_mul_left _ _ hc]
  have hlow : ∀ (v : Initial K) (ℓ : Fin 4),
      v.lowerSolveS ⟨fun ℓ f ↦ cL ℓ * S.lower ℓ f, fun i f ↦ cU i * S.upper i f⟩ ℓ =
        v.lowerSolveS S ℓ := fun v ℓ ↦ hsolve (cL ℓ) (hL ℓ) (S.lower ℓ) (v.lowerFace ℓ)
  have huf : ∀ (v : Initial K) (i : Fin 4),
      v.upperFaceS ⟨fun ℓ f ↦ cL ℓ * S.lower ℓ f, fun i f ↦ cU i * S.upper i f⟩ i =
        v.upperFaceS S i := fun v i ↦ by
    fin_cases i <;> simp [Initial.upperFaceS, hlow]
  have htop : ∀ (v : Initial K) (i : Fin 4),
      v.topS ⟨fun ℓ f ↦ cL ℓ * S.lower ℓ f, fun i f ↦ cU i * S.upper i f⟩ i =
        v.topS S i := fun v i ↦ by
    simp only [Initial.topS, huf, hsolve (cU i) (hU i)]
  have hreg : ∀ (v : Initial K),
      v.EightSlopeRegularS ⟨fun ℓ f ↦ cL ℓ * S.lower ℓ f, fun i f ↦ cU i * S.upper i f⟩ ↔
        v.EightSlopeRegularS S := fun v ↦ by
    simp only [Initial.EightSlopeRegularS, huf, hslope]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨fun ℓ ↦ right_ne_zero_of_mul (hl ℓ), fun i ↦ right_ne_zero_of_mul (hu i)⟩
    · rintro ⟨hl, hu⟩
      exact ⟨fun ℓ ↦ mul_ne_zero (hL ℓ) (hl ℓ), fun i ↦ mul_ne_zero (hU i) (hu i)⟩
  have hagree : ∀ (v : Initial K),
      v.AgreeS ⟨fun ℓ f ↦ cL ℓ * S.lower ℓ f, fun i f ↦ cU i * S.upper i f⟩ ↔
        v.AgreeS S := fun v ↦ by
    simp only [Initial.AgreeS, htop]
  simp only [GenericAgreeS, hreg, hagree]

/-- Multiplying a parametric rule by a nonzero scalar function `c a b c` preserves
`GenericAgreeS (paramSystem _ α)`. -/
theorem paramSystem_scale_genericAgreeS {P : ParamRule A K} {c : A → A → A → K} {α : Fin 4 → A}
    (hc : ∀ ℓ : Fin 4, c (α (lowerTriple ℓ 0)) (α (lowerTriple ℓ 1)) (α (lowerTriple ℓ 2)) ≠ 0) :
    GenericAgreeS (paramSystem (fun a b d f ↦ c a b d * P a b d f) α) ↔
      GenericAgreeS (paramSystem P α) := by
  have hcU : ∀ i : Fin 4,
      c (α (upperTriple i 0)) (α (upperTriple i 1)) (α (upperTriple i 2)) ≠ 0 := by
    intro i
    rw [upperTriple_eq_lowerTriple_opp]
    exact hc (oppFace i)
  exact faceSystem_scale_genericAgreeS (S := paramSystem P α) hc hcU

end Certificates

end Field

/-! ## Cube symmetries and parametric covariance predicates

Vertex numbering (weight order):
`0 = 000`, `1 = 100`, `2 = 010`, `3 = 001`, `4 = 110`, `5 = 101`, `6 = 011`, `7 = 111`.
-/

/-- Reflection `x₁ ↦ 1 - x₁`: `(0↔1)(2↔4)(3↔5)(6↔7)`. -/
def reflPerm1 : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 4, 5, 2, 3, 7, 6]
  invFun := ![1, 0, 4, 5, 2, 3, 7, 6]
  left_inv := by decide
  right_inv := by decide

/-- Reflection `x₂ ↦ 1 - x₂`: `(0↔2)(1↔4)(3↔6)(5↔7)`. -/
def reflPerm2 : Equiv.Perm (Fin 8) where
  toFun := ![2, 4, 0, 6, 1, 7, 3, 5]
  invFun := ![2, 4, 0, 6, 1, 7, 3, 5]
  left_inv := by decide
  right_inv := by decide

/-- Reflection `x₃ ↦ 1 - x₃`: `(0↔3)(1↔5)(2↔6)(4↔7)`. -/
def reflPerm3 : Equiv.Perm (Fin 8) where
  toFun := ![3, 5, 6, 0, 7, 1, 2, 4]
  invFun := ![3, 5, 6, 0, 7, 1, 2, 4]
  left_inv := by decide
  right_inv := by decide

/-- The three coordinate reflections indexed by `Fin 3`. -/
def reflPerm : Fin 3 → Equiv.Perm (Fin 8) := ![reflPerm1, reflPerm2, reflPerm3]

/-- Swap of directions `1 ↔ 2`: `(1↔2)(5↔6)`. -/
def swapPerm12 : Equiv.Perm (Fin 8) where
  toFun := ![0, 2, 1, 3, 4, 6, 5, 7]
  invFun := ![0, 2, 1, 3, 4, 6, 5, 7]
  left_inv := by decide
  right_inv := by decide

/-- Swap of directions `1 ↔ 3`: `(1↔3)(4↔6)`. -/
def swapPerm13 : Equiv.Perm (Fin 8) where
  toFun := ![0, 3, 2, 1, 6, 5, 4, 7]
  invFun := ![0, 3, 2, 1, 6, 5, 4, 7]
  left_inv := by decide
  right_inv := by decide

/-- Swap of directions `2 ↔ 3`: `(2↔3)(4↔5)`. -/
def swapPerm23 : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 3, 2, 5, 4, 6, 7]
  invFun := ![0, 1, 3, 2, 5, 4, 6, 7]
  left_inv := by decide
  right_inv := by decide

section Covariance

variable {A K : Type*} [Ring K]

/-- **ABS-style reflection covariance**: cube reflections act on vertices with signs `ε k ∈ {±1}`
while fixing the spectral parameters `(a, b, c)`. -/
def ReflectionCovariant (P : ParamRule A K) (ε : Fin 3 → K) : Prop :=
  ∀ (k : Fin 3) (a b c : A) (f : Fin 8 → K),
    P a b c (f ∘ reflPerm k) = ε k * P a b c f

/-- **`S₃`-covariance**: swapping two cube directions simultaneously swaps the corresponding
spectral parameters, up to a character sign `σ ∈ {±1}`. -/
def S3Covariant (P : ParamRule A K) (σ : K) : Prop :=
  (∀ a b c f, P b a c (f ∘ swapPerm12) = σ * P a b c f) ∧
  (∀ a b c f, P c b a (f ∘ swapPerm13) = σ * P a b c f) ∧
  (∀ a b c f, P a c b (f ∘ swapPerm23) = σ * P a b c f)

/-- **Signed-parameter reflection covariance** (DJM Miwa style): reflecting direction `k` flips
the sign of parameter `α_k` simultaneously, up to sign `ε k`. -/
def SignedReflCovariant (P : ParamRule K K) (ε : Fin 3 → K) : Prop :=
  (∀ a b c f, P (-a) b c (f ∘ reflPerm1) = ε 0 * P a b c f) ∧
  (∀ a b c f, P a (-b) c (f ∘ reflPerm2) = ε 1 * P a b c f) ∧
  (∀ a b c f, P a b (-c) (f ∘ reflPerm3) = ε 2 * P a b c f)

end Covariance

end IntegrableSystems.CubeType.O2Param
