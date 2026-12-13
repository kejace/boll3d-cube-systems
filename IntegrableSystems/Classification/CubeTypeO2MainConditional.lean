module

public import IntegrableSystems.Classification.CubeTypeMixedContentGuard
public import IntegrableSystems.Classification.CubeTypeU0PtEquiv
public import IntegrableSystems.Classification.CubeTypeDeclSound
public import IntegrableSystems.Classification.CubeTypeU0PtMerge
public import IntegrableSystems.Classification.CubeTypeU0R2
public import IntegrableSystems.Classification.CubeTypeHomQuarticBinomialPoly
public import IntegrableSystems.Classification.CubeTypeConfluentSBKPAgree
public import IntegrableSystems.Classification.PlusClass

/-!
# The O2 main assembly, conditional on named inputs

Blueprint nodes `thm:o2_main_decl`, `thm:o2_main_pt` (chapter `Classification_O2Assembly.tex`);
notes `docs/conjectures/o2-mixed-content-cover.md` §7.

Everything outside the irreducible full-support sector is proved (`genericAgree_iff_guardedNF`).
The irreducible full-support sector enters through `IrrFullInputs`, whose fields are the named
open inputs of the jet-tower route (`docs/conjectures/o2-jet-tower.md`):

* `list_ga`: every member of the list `L` is GA (sufficiency; Lemma 11 of the jet tower and the
  known GA rules);
* `thm5`: Theorem 5 [paper]: a regular diagonal root with a full-support first jet (`RegJet`,
  defined here) forces membership in `L`;
* `thm12`: Theorem 12 [paper]: a regular level datum with non-vanishing gradients (`LevelReg`,
  defined here);
* `conjS`: Conjecture S [open]: the level-singular type (α) (`TypeAlpha`, defined here);
* `residual`: the remaining gap [open]: degenerate first jets (Conjecture E_reg) and degenerate
  level data.

The case split is by excluded middle, so the fields are jointly equivalent to the full-support
obligation; their point is to name each gap. Separation (O2-E) is a hypothesis
(`SeparationInputs`) and is passed through unchanged.

Proved here: `n2FullObligation_of_inputs`, `genericAgree_iff_sectors`, `o2_main_decl_of_inputs`,
`o2_main_pt_of_inputs`. Not claimed: any of the inputs, the reducible declared quotient (O2M-Q),
O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2MainConditional

open Function Finset MvPolynomial
open MixedContentCover MixedContentGuard

noncomputable section

variable {K : Type*} [Field K]

/-- **Regular diagonal root with a full-support first jet**: some `t` with `R(t, …, t) = 0` and
all eight partial derivatives nonzero there (the hypothesis of Theorem 5 of the jet tower; the
slot-`7` derivative is the regularity of the root). -/
def RegJet (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ t : K, eval (fun _ ↦ t) R = 0 ∧ ∀ v, eval (fun _ ↦ t) (pderiv v R) ≠ 0

/-- The level map `X₁ = X₂ = X₃`, `X₄ = X₅ = X₆`. -/
def levelMap : Fin 8 → Fin 4 := ![0, 1, 1, 1, 2, 2, 2, 3]

/-- **Type (α)**: the rule vanishes identically on the level subspace `Λ̃` (the Schwarzian BKP
type of §14 of the jet tower; there it is taken after a common Möbius map). -/
def TypeAlpha (R : MvPolynomial (Fin 8) K) : Prop :=
  rename levelMap R = 0

/-- The level point `(a₀, a₁, a₁, a₁, a₂, a₂, a₂, y)`. -/
def loPt (a₀ a₁ a₂ y : K) : Fin 8 → K := ![a₀, a₁, a₁, a₁, a₂, a₂, a₂, y]

/-- **Regular level datum with non-vanishing gradients** (the hypothesis of Theorem 12 of the
jet tower): level values `a₀, a₁, a₂` with nonzero lower slope, `a₃` the solved value, nonzero
upper slope at `(a₁, a₂, a₃)`, `a₄` the solved value, and all eight partial derivatives nonzero
at the lower cube `(a₀, a₁, a₂, a₃)` and at the upper cube `(a₁, a₂, a₃, a₄)`. -/
def LevelReg (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a₀ a₁ a₂ : K,
    slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 ∧
    slope (evalP R) (loPt a₁ a₂ (solve (evalP R) (loPt a₀ a₁ a₂ 0)) 0) ≠ 0 ∧
    (∀ v, eval (loPt a₀ a₁ a₂ (solve (evalP R) (loPt a₀ a₁ a₂ 0))) (pderiv v R) ≠ 0) ∧
    (∀ v, eval (loPt a₁ a₂ (solve (evalP R) (loPt a₀ a₁ a₂ 0))
      (solve (evalP R) (loPt a₁ a₂ (solve (evalP R) (loPt a₀ a₁ a₂ 0)) 0))) (pderiv v R) ≠ 0)

/-- **Named inputs for the irreducible full-support sector** (hypotheses, not theorems). -/
structure IrrFullInputs (L : MvPolynomial (Fin 8) K → Prop) : Prop where
  /-- Sufficiency of the list. -/
  list_ga : ∀ R, L R → GenericAgree (evalP R)
  /-- Theorem 5 of the jet tower (paper; two `C-mod p` steps). -/
  thm5 : ∀ R, PolyMA R → Irreducible R → R.vars = Finset.univ → GenericAgree (evalP R) →
    RegJet R → L R
  /-- Theorem 12 of the jet tower (paper; on Theorem 10). -/
  thm12 : ∀ R, PolyMA R → Irreducible R → R.vars = Finset.univ → GenericAgree (evalP R) →
    LevelReg R → L R
  /-- Conjecture S (open). -/
  conjS : ∀ R, PolyMA R → Irreducible R → R.vars = Finset.univ → GenericAgree (evalP R) →
    TypeAlpha R → L R
  /-- The residual gap (open): degenerate first jets and degenerate level data. -/
  residual : ∀ R, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → L R

/-- The named inputs give the full-support obligation. -/
theorem n2FullObligation_of_inputs {L : MvPolynomial (Fin 8) K → Prop}
    (h : IrrFullInputs L) : N2FullObligation L := by
  intro R hirr hMA hv
  refine ⟨fun hG ↦ ?_, h.list_ga R⟩
  have hv' : R.vars = Finset.univ := hv
  by_cases h1 : RegJet R
  · exact h.thm5 R hMA hirr hv' hG h1
  by_cases h2 : LevelReg R
  · exact h.thm12 R hMA hirr hv' hG h2
  by_cases h3 : TypeAlpha R
  · exact h.conjS R hMA hirr hv' hG h3
  exact h.residual R hMA hirr hv' hG h1 h2 h3

/-- **The sector split** (`K` algebraically closed of characteristic `0`, `P` multi-affine):
generic agreement iff the guarded mixed content normal form (proved) or irreducible full
support in the list `L` (conditional on the full-support obligation). -/
theorem genericAgree_iff_sectors [IsAlgClosed K] [CharZero K] {L : MvPolynomial (Fin 8) K → Prop}
    (hL : N2FullObligation L) {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    GenericAgree (evalP P) ↔ GuardedNF P ∨ (Irreducible P ∧ P.vars = Finset.univ ∧ L P) := by
  by_cases hred : Irreducible P ∧ P.vars = Finset.univ
  · have h := hL P hred.1 hP hred.2
    refine ⟨fun hG ↦ Or.inr ⟨hred.1, hred.2, h.mp hG⟩, ?_⟩
    rintro (hN | ⟨-, -, hLP⟩)
    · exfalso
      obtain ⟨u, A, R, hu, rfl, hA7, hdis, hR, -, hRv, -, -⟩ := hN
      -- `A * R` irreducible with full support forces `A` to be a unit, so `vars R = univ`
      have hunit : IsUnit A := by
        rcases hred.1.isUnit_or_isUnit rfl with h' | h'
        · exact h'
        · exact absurd h' hR.not_isUnit
      obtain ⟨c, hc, rfl⟩ : ∃ c : K, c ≠ 0 ∧ A = C c := by
        have hd := degreeOf_eq_zero_of_isUnit hunit
        have eA : A = C (A.coeff 0) := by
          rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_eq_zero_iff]
          intro m hm x
          have := monomial_le_degreeOf x hm
          rw [hd x] at this
          omega
        refine ⟨A.coeff 0, fun h0 ↦ hunit.ne_zero (by rw [eA, h0, C_0]), eA⟩
      have : R.vars = Finset.univ := by rw [← vars_C_mul c hc, hred.2]
      exact hu (by
        rw [hRv] at this
        fin_cases u <;> first | rfl | (exfalso; revert this; decide))
    · exact h.mpr hLP
  · rw [genericAgree_iff_guardedNF hP hred]
    exact ⟨Or.inl, fun h ↦ h.resolve_right fun h' ↦ hred ⟨h'.1, h'.2.1⟩⟩

/-- The candidate list: multi-affine, and guarded mixed content or irreducible full support in
`L`. -/
def O2List (L : MvPolynomial (Fin 8) K → Prop) (R : MvPolynomial (Fin 8) K) : Prop :=
  PolyMA R ∧ (GuardedNF R ∨ (Irreducible R ∧ R.vars = Finset.univ ∧ L R))

/-- **Separation inputs** (a hypothesis): the equivalence `E` on the list is the explicit
parameter relation `Rel` (O2-E2 for `U0DeclEquiv`, O2-E3 for `U0PtEquiv`). -/
def SeparationInputs (Lst : MvPolynomial (Fin 8) K → Prop)
    (E : ((Fin 8 → K) → K) → ((Fin 8 → K) → K) → Prop)
    (Rel : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K → Prop) : Prop :=
  ∀ R R', Lst R → Lst R' → (E (evalP R) (evalP R') ↔ Rel R R')

/-- **Coverage and sufficiency, conditional** (`K` algebraically closed of characteristic `0`):
under the named irreducible full-support inputs, a multi-affine `P` is GA iff it is declared
equivalent to a list member, and every list member is GA. -/
theorem o2_cover_decl_of_inputs [IsAlgClosed K] [CharZero K]
    {L : MvPolynomial (Fin 8) K → Prop} (hin : IrrFullInputs L) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔ ∃ R, O2List L R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List L R → GenericAgree (evalP R)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hL := n2FullObligation_of_inputs hin
  have hga : ∀ R, O2List L R → GenericAgree (evalP R) := fun R ⟨hR, h⟩ ↦
    (genericAgree_iff_sectors hL hR).mpr h
  refine ⟨fun P hP ↦ ⟨fun hG ↦ ⟨P, ⟨hP, (genericAgree_iff_sectors hL hP).mp hG⟩,
    Relation.EqvGen.refl _⟩, ?_⟩, hga⟩
  rintro ⟨R, hR, he⟩
  exact (genericAgree_iff_of_u0DeclEquiv he).mpr (hga R hR)

/-- **O2-decl, conditional**: coverage and sufficiency from the named inputs, and separation
from the separation hypothesis (O2-E2). -/
theorem o2_main_decl_of_inputs [IsAlgClosed K] [CharZero K]
    {L : MvPolynomial (Fin 8) K → Prop} (hin : IrrFullInputs L)
    {Rel : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K → Prop}
    (hsep : SeparationInputs (O2List L) U0DeclEquiv Rel) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔ ∃ R, O2List L R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List L R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List L) U0DeclEquiv Rel :=
  ⟨(o2_cover_decl_of_inputs hin).1, (o2_cover_decl_of_inputs hin).2, hsep⟩

/-- **O2-pt, conditional**: the same with `U0PtEquiv` (lattice steps added); separation is
O2-E3. -/
theorem o2_main_pt_of_inputs [IsAlgClosed K] [CharZero K]
    {L : MvPolynomial (Fin 8) K → Prop} (hin : IrrFullInputs L)
    {Rel : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K → Prop}
    (hsep : SeparationInputs (O2List L) U0PtEquiv Rel) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔ ∃ R, O2List L R ∧ U0PtEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List L R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List L) U0PtEquiv Rel := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hcov, hga⟩ := o2_cover_decl_of_inputs hin
  refine ⟨fun P hP ↦ ⟨fun hG ↦ ?_, ?_⟩, hga, hsep⟩
  · obtain ⟨R, hR, he⟩ := (hcov P hP).mp hG
    exact ⟨R, hR, he.toPt⟩
  · rintro ⟨R, hR, he⟩
    exact (genericAgree_iff_of_u0PtEquiv he).mpr (hga R hR)

/-! ## The expected list: sufficiency discharged -/

/-- `∏_v X_v − κ` (Tsarev–Wolf `Q⁽¹⁾`). -/
def prodPoly (κ : K) : MvPolynomial (Fin 8) K := (∏ v, X v) - C κ

theorem evalP_prodPoly (κ : K) : evalP (prodPoly κ) = prodModel κ := by
  funext f; simp [evalP, prodPoly, prodModel]

/-- **`∏_v X_v − κ` is GA** for `κ ≠ 0` (any infinite field; witness: the product of the eleven
coordinates). -/
theorem genericAgree_prodPoly [Infinite K] {κ : K} (hκ : κ ≠ 0) :
    GenericAgree (evalP (prodPoly κ)) := by
  rw [evalP_prodPoly]
  refine ⟨∏ k : Fin 11, X k, prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k, fun z hz ↦ ?_⟩
  rw [map_prod] at hz
  have hzk : ∀ k, z k ≠ 0 := fun k ↦ by
    simpa using prod_ne_zero_iff.mp hz k (mem_univ k)
  have hv : (initialOfCoords z).AllNonzero :=
    ⟨hzk 0, hzk 1, hzk 2, hzk 3, hzk 4, hzk 5, hzk 6, hzk 7, hzk 8, hzk 9, hzk 10⟩
  exact ⟨(prodModel_regular_iff κ _).2 ⟨hκ, hv⟩, prodModel_agree hκ hv⟩

open QuarticBinomials ConfluentSBKP in
/-- The base members of the expected irreducible full-support list with a Lean GA proof: the
degree-`≤ 2` normal forms (rank-one linear, translated Miwa forms with any ratio, edge quadrics),
affine rank-one rules of full support (including the essential affine ones; the
non-full ones, e.g. the vertex `X₇ + γ`, belong to the guarded sector), the seven quartic binomials
`X_A − κ X_B`, the lattice-torus images `BKP_μ` of Schwarzian BKP, the confluent `sBKP_c`, and
`∏ X_v − κ`. -/
def ExpectedBase (R : MvPolynomial (Fin 8) K) : Prop :=
  (Irreducible R ∧ PolyMA R ∧ R.totalDegree ≤ 2 ∧ R.vars = Finset.univ ∧ U0QuadNF R) ∨
  (∃ (γ : K) (b : Fin 8 → K), R = C γ + linPoly b ∧ b 7 ≠ 0 ∧ RankOne b ∧ R.vars = Finset.univ) ∨
  (∃ i ∈ agreeingIndices, ∃ κ : K, κ ≠ 0 ∧ R = binomialPoly i κ) ∨
  (∃ μ : K, μ ≠ 0 ∧ evalP R = twist (weightChar μ) schwarzianBKP) ∨
  (∃ c : K, R = sBKPc c) ∨
  (∃ κ : K, κ ≠ 0 ∧ R = prodPoly κ)

/-- The expected list: everything declared equivalent to a base member (common Möbius images with
witnesses, `ρ`-images, admitted checkerboard twists, scalars). -/
def ExpectedList (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ R₀, ExpectedBase R₀ ∧ U0DeclEquiv (evalP R) (evalP R₀)

open QuarticBinomials ConfluentSBKP in
/-- **Sufficiency of the expected list** (characteristic `0`). -/
theorem genericAgree_of_expectedBase [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : ExpectedBase R) : GenericAgree (evalP R) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rcases h with ⟨hirr, hMA, hd, hv, hnf⟩ | ⟨γ, b, rfl, hb7, hb, -⟩ | ⟨i, hi, κ, hκ, rfl⟩ |
    ⟨μ, hμ, he⟩ | ⟨c, rfl⟩ | ⟨κ, hκ, rfl⟩
  · exact (genericAgree_iff_u0QuadNF hirr hMA hd hv).mpr hnf
  · have e : evalP (C γ + linPoly b) = fun f ↦ γ + linear b f := by
      funext f; rw [← evalP_linPoly]; simp [evalP]
    rw [e]; exact (genericAgree_affineLinear_iff γ b).mpr ⟨hb7, hb⟩
  · exact (genericAgree_binomialPoly_iff i hκ).mpr hi
  · rw [he]
    exact (genericAgree_iff_of_u0PtEquiv (u0PtEquiv_schwarzianBKP_torus hμ)).mp
      Symmetry.genericAgree_schwarzianBKP
  · exact genericAgree_sBKPc c
  · exact genericAgree_prodPoly hκ

theorem genericAgree_of_expectedList [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : ExpectedList R) : GenericAgree (evalP R) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨R₀, h₀, he⟩ := h
  exact (genericAgree_iff_of_u0DeclEquiv he).mpr (genericAgree_of_expectedBase h₀)

/-- **Inputs for the expected list**: `list_ga` is discharged; the four completeness fields stay
named hypotheses. -/
theorem irrFullInputs_expected [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → ExpectedList R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → ExpectedList R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → ExpectedList R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → ExpectedList R) :
    IrrFullInputs (ExpectedList (K := K)) :=
  ⟨fun _ h ↦ genericAgree_of_expectedList h, thm5, thm12, conjS, residual⟩

end

end IntegrableSystems.CubeType.O2MainConditional
