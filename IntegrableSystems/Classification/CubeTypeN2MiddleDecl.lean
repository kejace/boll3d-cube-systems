module

public import IntegrableSystems.Classification.CubeTypeN2SquareTwist
public import IntegrableSystems.Classification.CubeTypeN2MiddleConverse

/-!
# The middle square stratum modulo the declared relation

Blueprint chapter `Classification_CubeTypeN2MiddleDecl`.

* `midSqEmb`, `midSqPoly`: the middle square `{2, 4, 6, 7}` and its square polynomials.
* `cubePull_affine_midSqPoly`, `rename_rho_midSqPoly`, `cubePull_checker_midSqPoly`: affine
  common pullbacks, the reversal `ρ` (acting inside the square as the slot swap `1 ↔ 2`) and the
  checkerboard twist of a middle polynomial.
* `affine_of_comOrbit_midSqPoly`: a common orbit between middle polynomials is affine (any field).
* `MidLeaf`, `midQ_C_mul_midSqPoly`, `mobPull4_monoQuad{A,B,C,D}_eq`, `mobPull4_affQuad_eq`,
  `midNF_of_midLeaf`, `midLeaf_of_midNF`, `midNF_iff_midLeaf`, `genericAgree_iff_midLeaf`: the five
  middle normal forms are exactly the common Möbius pullbacks of the CAC kinds on the middle square.
* `sqInv_eq_or_swap_of_u0DeclEquivNT` (infinite `K`): twist-free invariance of `sqInv` up to
  `swapInv`.
* `midOrbSet`, `MidRep`, `swapInv_mem_midOrbSet`, `twistJ_mem_midOrbSet`, `midOrbSet_eq_of_mem`,
  `polyMA_of_midRep`, `midRep_twistClosed` (characteristic zero): the Klein orbit set and a
  twist-closed representative set.
* `sqInv_mem_midOrbSet_of_u0DeclEquiv`, `midOrbSet_eq_of_u0DeclEquiv` (characteristic zero),
  `midOrbSet_eq_of_genericAgree` (algebraically closed, characteristic zero): forward invariance
  of `midOrbSet (sqInv k M)` under `U0DeclEquiv`.

Scope: the middle square `u = 2` only; forward invariance up to `swapInv`/`twistJ` only; no
completeness, no class table, not the content `A`, not `u = 0`, not O2, no BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial CACKind

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — middle square polynomials -/

section MidPoly

/-- **The middle square embedding** `(2, 4, 6, 7) : Fin 4 → Fin 8` (`principalSupport 2`).
Project-local. -/
def midSqEmb : Fin 4 → Fin 8 := ![2, 4, 6, 7]

/-- **Middle square polynomial** `rename midSqEmb q`. Project-local. -/
def midSqPoly (q : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 8) K :=
  rename midSqEmb q

private theorem mdd_emb_injective : Injective midSqEmb := by
  decide

private theorem mdd_card_compl :
    ((univ : Finset (Fin 4)).image midSqEmb)ᶜ.card = 4 := by
  decide

private theorem mdd_zero_notMem : (0 : Fin 8) ∉ (univ : Finset (Fin 4)).image midSqEmb := by
  decide

private theorem mdd_mapDomain_sfE {ι : Fin 4 → Fin 8} (hι : Injective ι) (S : Finset (Fin 4)) :
    Finsupp.mapDomain ι (Multiaffine.squarefreeExponent S) =
      Multiaffine.squarefreeExponent (S.image ι) := by
  ext v
  by_cases hv : v ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hv
    rw [Finsupp.mapDomain_apply_of_injective hι, Multiaffine.squarefreeExponent_apply,
      Multiaffine.squarefreeExponent_apply]
    simp [hι.mem_finset_image]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hv, Multiaffine.squarefreeExponent_apply]
    simp only [mem_image]
    rw [ite_eq_right]
    rintro ⟨x, -, rfl⟩
    exact hv ⟨x, rfl⟩

private theorem mdd_coeff_rename_image {ι : Fin 4 → Fin 8} (hι : Injective ι)
    (q : MvPolynomial (Fin 4) K) (S : Finset (Fin 4)) :
    (rename ι q).coeff (Multiaffine.squarefreeExponent (S.image ι)) =
      q.coeff (Multiaffine.squarefreeExponent S) := by
  rw [← mdd_mapDomain_sfE hι, coeff_rename_mapDomain ι hι]

private theorem mdd_coeff_rename_of_not_subset (ι : Fin 4 → Fin 8) (q : MvPolynomial (Fin 4) K)
    {S : Finset (Fin 8)} (hS : ¬ S ⊆ (univ : Finset (Fin 4)).image ι) :
    (rename ι q).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  apply coeff_rename_eq_zero
  intro u hu
  exfalso
  apply hS
  intro k hk
  by_contra hk'
  have h1 : (Finsupp.mapDomain ι u) k = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ hk' (hi ▸ mem_image_of_mem ι (mem_univ i))
  rw [hu, Multiaffine.squarefreeExponent_apply] at h1
  simp [hk] at h1

/-- Cube pullback of a renamed square polynomial along an injective `ι : Fin 4 → Fin 8`. -/
private theorem mdd_cubePull_rename {ι : Fin 4 → Fin 8} (hι : Injective ι)
    (q : MvPolynomial (Fin 4) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (rename ι q) μ = rename ι (quadPull q (μ ∘ ι)) *
      ∏ k ∈ ((univ : Finset (Fin 4)).image ι)ᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [cubePull, quadPull, map_sum, sum_mul]
  rw [← sum_subset (subset_univ ((univ : Finset (Finset (Fin 4))).image fun S ↦ S.image ι))]
  · rw [sum_image fun S _ T _ h ↦ image_injective hι h]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [mdd_coeff_rename_image hι]
    have hc : (S.image ι)ᶜ = Sᶜ.image ι ∪ ((univ : Finset (Fin 4)).image ι)ᶜ := by
      ext k
      by_cases hk : ∃ i, ι i = k
      · obtain ⟨i, rfl⟩ := hk
        simp [hι.eq_iff]
      · push Not at hk
        simp [hk]
    have hd : Disjoint (Sᶜ.image ι) ((univ : Finset (Fin 4)).image ι)ᶜ := by
      refine disjoint_left.mpr fun k h1 h2 ↦ ?_
      obtain ⟨i, -, rfl⟩ := mem_image.mp h1
      exact (mem_compl.mp h2) (mem_image_of_mem ι (mem_univ i))
    rw [hc, prod_union hd, prod_image fun i _ j _ h ↦ hι h, prod_image fun i _ j _ h ↦ hι h]
    simp only [map_mul, map_prod, map_add, rename_C, rename_X, comp_apply]
    ring
  · intro S _ hS
    have hS' : ¬ S ⊆ (univ : Finset (Fin 4)).image ι := by
      intro hsub
      apply hS
      refine mem_image.mpr ⟨univ.filter fun i ↦ ι i ∈ S, mem_univ _, ?_⟩
      ext k
      constructor
      · intro hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact (mem_filter.mp hi).2
      · intro hk
        obtain ⟨i, -, rfl⟩ := mem_image.mp (hsub hk)
        exact mem_image_of_mem ι (mem_filter.mpr ⟨mem_univ i, hk⟩)
    rw [mdd_coeff_rename_of_not_subset ι q hS', C_0, zero_mul, zero_mul]

/-- **Affine common pullback of a middle polynomial** (lem:mdd_shape (a), any field): pulling
back by `(α, β, 0, δ)` in every slot gives `δ⁴` times the middle polynomial of
`mobPull4 q α β 0 δ`. Project-local. -/
theorem cubePull_affine_midSqPoly (q : MvPolynomial (Fin 4) K) (α β δ : K) :
    cubePull (midSqPoly q) (fun _ ↦ (α, β, 0, δ)) =
      C (δ ^ 4) * midSqPoly (mobPull4 q α β 0 δ) := by
  rw [midSqPoly, mdd_cubePull_rename mdd_emb_injective]
  simp only [C_0, zero_mul, zero_add, prod_const, mdd_card_compl]
  rw [midSqPoly, mobPull4, ← map_pow, mul_comm]
  rfl

/-- **The reversal acts inside the middle square** (lem:mdd_shape (b)): `ρ = Symmetry.gen 2`
maps `midSqPoly q` to `midSqPoly (quadSwap12 q)`. Project-local. -/
theorem rename_rho_midSqPoly (q : MvPolynomial (Fin 4) K) :
    rename (Symmetry.gen 2) (midSqPoly q) = midSqPoly (quadSwap12 q) := by
  have h : ⇑(Symmetry.gen 2) ∘ midSqEmb = midSqEmb ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := by
    funext i
    revert i
    decide
  rw [midSqPoly, midSqPoly, quadSwap12, rename_rename, rename_rename, h]

/-- **The checkerboard twist of a middle polynomial** (lem:mdd_shape (c)): the checkerboard signs
on `(2, 4, 6, 7)` are `(-1, 1, 1, -1)`, so `cubePull (midSqPoly q) checkerMu =
midSqPoly (checkerQuad q)`. Project-local. -/
theorem cubePull_checker_midSqPoly (q : MvPolynomial (Fin 4) K) :
    cubePull (midSqPoly q) checkerMu = midSqPoly (checkerQuad q) := by
  rw [midSqPoly, mdd_cubePull_rename mdd_emb_injective]
  have h1 : ∏ k ∈ ((univ : Finset (Fin 4)).image midSqEmb)ᶜ,
      (C ((checkerMu : Fin 8 → K × K × K × K) k).2.2.1 * X k +
        C ((checkerMu : Fin 8 → K × K × K × K) k).2.2.2) = 1 := by
    simp [checkerMu]
  have h2 : (checkerMu : Fin 8 → K × K × K × K) ∘ midSqEmb =
      ![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] := by
    funext i
    fin_cases i <;> simp [checkerMu, checkerboard, midSqEmb]
  rw [h1, mul_one, h2, midSqPoly, checkerQuad]

end MidPoly

/-! ## Project-local Mathlib supplement — common orbits of middle polynomials -/

section MidOrbit

/-- Slot `0` is absent from the middle square. -/
private theorem mdd_absent (q : MvPolynomial (Fin 4) K) (S : Finset (Fin 8))
    (hS : (0 : Fin 8) ∈ S) : (midSqPoly q).coeff (Multiaffine.squarefreeExponent S) = 0 :=
  mdd_coeff_rename_of_not_subset _ q fun h ↦ mdd_zero_notMem (h hS)

private theorem mdd_cond_midSqPoly (s : Bool) (q : MvPolynomial (Fin 4) K) :
    cond s (rename (Symmetry.gen 2) (midSqPoly q)) (midSqPoly q) =
      midSqPoly (cond s (quadSwap12 q) q) := by
  cases s
  · simp
  · simp [rename_rho_midSqPoly]

private theorem mdd_midSqPoly_ne_zero {q : MvPolynomial (Fin 4) K} (hq : q ≠ 0) :
    midSqPoly q ≠ 0 := by
  intro h
  apply hq
  apply rename_injective _ mdd_emb_injective
  rw [map_zero]
  exact h

/-- **A common orbit between middle polynomials is affine** (thm:mdd_orbit, any field): if
`κ' · midSqPoly q' = κ · cubePull P_s (fun _ ↦ g)` with `P_s` the source `midSqPoly q`
(`s = false`) or its reversal (`s = true`), `q' ≠ 0` and `κ' ≠ 0`, then `g = (α, β, 0, δ)` and
`κ' q' = κ δ⁴ · mobPull4 q₁ α β 0 δ` with `q₁ = q` or `quadSwap12 q`. Project-local. -/
theorem affine_of_comOrbit_midSqPoly {q q' : MvPolynomial (Fin 4) K} (hq' : q' ≠ 0)
    {κ κ' : K} (hκ' : κ' ≠ 0) {s : Bool} {g : K × K × K × K}
    (hE : C κ' * midSqPoly q' = C κ * cubePull
      (cond s (rename (Symmetry.gen 2) (midSqPoly q)) (midSqPoly q)) (fun _ ↦ g)) :
    g.2.2.1 = 0 ∧
      C κ' * q' = C (κ * g.2.2.2 ^ 4) * mobPull4 (cond s (quadSwap12 q) q) g.1 g.2.1 0 g.2.2.2 := by
  obtain ⟨α, β, γ, δ⟩ := g
  simp only
  rw [mdd_cond_midSqPoly] at hE
  have hco : ∀ T : Finset (Fin 8), κ' * (midSqPoly q').coeff
      (Multiaffine.squarefreeExponent T) = κ * (cubePull (midSqPoly
        (cond s (quadSwap12 q) q)) (fun _ ↦ (α, β, γ, δ))).coeff
          (Multiaffine.squarefreeExponent T) := fun T ↦ by
    have := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent T)) hE
    simpa only [coeff_C_mul] using this
  have hL : C κ' * midSqPoly q' ≠ 0 :=
    mul_ne_zero (by rwa [Ne, C_eq_zero]) (mdd_midSqPoly_ne_zero hq')
  have hκ : κ ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hE
    exact hL hE
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin 8), (cubePull (midSqPoly
      (cond s (quadSwap12 q) q)) (fun _ ↦ (α, β, γ, δ))).coeff
        (Multiaffine.squarefreeExponent T) ≠ 0 := by
    by_contra h
    push Not at h
    apply hL
    rw [hE, ← cubePull_id (polyMA_cubePull _ _), cubePull]
    simp only [h, C_0, zero_mul, sum_const_zero, mul_zero]
  have hT' : (midSqPoly q').coeff (Multiaffine.squarefreeExponent T) ≠ 0 := by
    intro h0
    have := hco T
    rw [h0, mul_zero] at this
    exact mul_ne_zero hκ hT this.symm
  have h0T : (0 : Fin 8) ∉ T := fun h ↦ hT' (mdd_absent q' T h)
  have habs := coeff_cubePull_insert_of_absent _ (fun _ ↦ (α, β, γ, δ))
    (mdd_absent (cond s (quadSwap12 q) q)) h0T
  have k1 := hco (insert 0 T)
  rw [mdd_absent q' _ (mem_insert_self 0 T), mul_zero] at k1
  have hins := (mul_eq_zero.mp k1.symm).resolve_left hκ
  simp only at habs
  rw [hins, mul_zero] at habs
  have hγ : γ = 0 := (mul_eq_zero.mp habs.symm).resolve_right hT
  subst hγ
  rw [cubePull_affine_midSqPoly, ← mul_assoc, ← C_mul] at hE
  refine ⟨rfl, ?_⟩
  apply rename_injective _ mdd_emb_injective
  simpa only [midSqPoly, map_mul, rename_C] using hE

end MidOrbit

/-! ## Project-local Mathlib supplement — the middle normal forms are CAC leaves -/

section Bridge

/-- **Middle leaf** (def:mdd_leaf): `R = κ · midSqPoly (mobPull4 k.poly u v w z)` with `k` valid,
`uz - vw ≠ 0` and `κ ≠ 0`. Project-local. -/
def MidLeaf (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (k : CACKind K) (u v w z κ : K), k.Valid ∧ u * z - v * w ≠ 0 ∧ κ ≠ 0 ∧
    R = C κ * midSqPoly (mobPull4 k.poly u v w z)

/-- **Evaluating a middle leaf** (lem:mdd_midq, any field):
`midQ (κ · midSqPoly q) a b c d = κ · q(a, b, c, d)`. Project-local. -/
theorem midQ_C_mul_midSqPoly (κ : K) (q : MvPolynomial (Fin 4) K) (a b c d : K) :
    midQ (C κ * midSqPoly q) a b c d = κ * eval ![a, b, c, d] q := by
  have h : (![0, 0, a, 0, b, 0, c, d] : Fin 8 → K) ∘ midSqEmb = ![a, b, c, d] := by
    funext i
    fin_cases i <;> rfl
  rw [midQ_eq, eval_mul, eval_C, midSqPoly, eval_rename, h]

private theorem mdd_mob_poly (f : Finset (Fin 4) → K) (u v w z : K) :
    mobPull4 (Multiaffine.polynomial f) u v w z = ∑ S : Finset (Fin 4), C (f S) *
      (∏ i ∈ S, (C u * X i + C v)) * ∏ i ∈ Sᶜ, (C w * X i + C z) := by
  simp only [mobPull4, quadPull, Multiaffine.coeff_polynomial_squarefree]

private theorem mdd_A_eq (t : K) : monoQuadA t = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
    (if S = {0, 3} then (1 : K) else 0) + (if S = {1, 2} then -t else 0) := by
  simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadA, Finset.prod_insert]
  ring

private theorem mdd_B_eq (t : K) : monoQuadB t = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
    (if S = {0, 1, 2, 3} then t else 0) + (if S = ∅ then (1 : K) else 0) := by
  simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadB, Finset.prod_insert]
  ring

private theorem mdd_C_eq (t : K) : monoQuadC t = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
    (if S = {2, 3} then (1 : K) else 0) + (if S = {0, 1} then -t else 0) := by
  simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadC, Finset.prod_insert]
  ring

private theorem mdd_D_eq (t : K) : monoQuadD t = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
    (if S = {1, 3} then (1 : K) else 0) + (if S = {0, 2} then -t else 0) := by
  simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [monoQuadD, Finset.prod_insert]
  ring

private theorem mdd_L_eq (α β γ δ : K) :
    affQuad α β γ δ = Multiaffine.polynomial fun S : Finset (Fin 4) ↦
      (if S = {3} then (1 : K) else 0) + (if S = {0} then -γ else 0) +
        (if S = {1} then -α else 0) + (if S = {2} then -β else 0) +
        (if S = ∅ then -δ else 0) := by
  simp only [Multiaffine.polynomial, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [affQuad]
  ring

/-- **Pullback expansion of `A_t`** (lem:mdd_expand, any field):
`mobPull4 A_t = ℓ̂₀n̂₁n̂₂ℓ̂₃ - t n̂₀ℓ̂₁ℓ̂₂n̂₃` with `ℓ̂ᵢ = uXᵢ + v`, `n̂ᵢ = wXᵢ + z`. Project-local. -/
theorem mobPull4_monoQuadA_eq (t u v w z : K) :
    mobPull4 (monoQuadA t) u v w z =
      (C u * X 0 + C v) * (C w * X 1 + C z) * (C w * X 2 + C z) * (C u * X 3 + C v) -
        C t * ((C w * X 0 + C z) * (C u * X 1 + C v) * (C u * X 2 + C v) * (C w * X 3 + C z)) := by
  have c1 : ({0, 3}ᶜ : Finset (Fin 4)) = {1, 2} := by decide
  have c2 : ({1, 2}ᶜ : Finset (Fin 4)) = {0, 3} := by decide
  rw [mdd_A_eq, mdd_mob_poly]
  simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [Finset.prod_insert]
  ring

/-- **Pullback expansion of `B_t`** (lem:mdd_expand, any field):
`mobPull4 B_t = t ℓ̂₀ℓ̂₁ℓ̂₂ℓ̂₃ + n̂₀n̂₁n̂₂n̂₃`. Project-local. -/
theorem mobPull4_monoQuadB_eq (t u v w z : K) :
    mobPull4 (monoQuadB t) u v w z =
      C t * ((C u * X 0 + C v) * (C u * X 1 + C v) * (C u * X 2 + C v) * (C u * X 3 + C v)) +
        (C w * X 0 + C z) * (C w * X 1 + C z) * (C w * X 2 + C z) * (C w * X 3 + C z) := by
  have c1 : ({0, 1, 2, 3}ᶜ : Finset (Fin 4)) = ∅ := by decide
  have c2 : ((∅ : Finset (Fin 4))ᶜ) = {0, 1, 2, 3} := by decide
  rw [mdd_B_eq, mdd_mob_poly]
  simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [Finset.prod_insert]
  ring

/-- **Pullback expansion of `C_t`** (lem:mdd_expand, any field):
`mobPull4 C_t = n̂₀n̂₁ℓ̂₂ℓ̂₃ - t ℓ̂₀ℓ̂₁n̂₂n̂₃`. Project-local. -/
theorem mobPull4_monoQuadC_eq (t u v w z : K) :
    mobPull4 (monoQuadC t) u v w z =
      (C w * X 0 + C z) * (C w * X 1 + C z) * (C u * X 2 + C v) * (C u * X 3 + C v) -
        C t * ((C u * X 0 + C v) * (C u * X 1 + C v) * (C w * X 2 + C z) * (C w * X 3 + C z)) := by
  have c1 : ({2, 3}ᶜ : Finset (Fin 4)) = {0, 1} := by decide
  have c2 : ({0, 1}ᶜ : Finset (Fin 4)) = {2, 3} := by decide
  rw [mdd_C_eq, mdd_mob_poly]
  simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [Finset.prod_insert]
  ring

/-- **Pullback expansion of `D_t`** (lem:mdd_expand, any field):
`mobPull4 D_t = n̂₀ℓ̂₁n̂₂ℓ̂₃ - t ℓ̂₀n̂₁ℓ̂₂n̂₃`. Project-local. -/
theorem mobPull4_monoQuadD_eq (t u v w z : K) :
    mobPull4 (monoQuadD t) u v w z =
      (C w * X 0 + C z) * (C u * X 1 + C v) * (C w * X 2 + C z) * (C u * X 3 + C v) -
        C t * ((C u * X 0 + C v) * (C w * X 1 + C z) * (C u * X 2 + C v) * (C w * X 3 + C z)) := by
  have c1 : ({1, 3}ᶜ : Finset (Fin 4)) = {0, 2} := by decide
  have c2 : ({0, 2}ᶜ : Finset (Fin 4)) = {1, 3} := by decide
  rw [mdd_D_eq, mdd_mob_poly]
  simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c1, c2]
  simp [Finset.prod_insert]
  ring

/-- **Pullback expansion of the affine normal form** (lem:mdd_expand, any field, any `γ`):
`mobPull4 (affQuad α β γ δ) = n̂₀n̂₁n̂₂ℓ̂₃ - γ ℓ̂₀n̂₁n̂₂n̂₃ - α n̂₀ℓ̂₁n̂₂n̂₃ - β n̂₀n̂₁ℓ̂₂n̂₃ -
δ n̂₀n̂₁n̂₂n̂₃`. Project-local. -/
theorem mobPull4_affQuad_eq (α β γ δ u v w z : K) :
    mobPull4 (affQuad α β γ δ) u v w z =
      (C w * X 0 + C z) * (C w * X 1 + C z) * (C w * X 2 + C z) * (C u * X 3 + C v) -
        C γ * ((C u * X 0 + C v) * (C w * X 1 + C z) * (C w * X 2 + C z) * (C w * X 3 + C z)) -
        C α * ((C w * X 0 + C z) * (C u * X 1 + C v) * (C w * X 2 + C z) * (C w * X 3 + C z)) -
        C β * ((C w * X 0 + C z) * (C w * X 1 + C z) * (C u * X 2 + C v) * (C w * X 3 + C z)) -
        C δ * ((C w * X 0 + C z) * (C w * X 1 + C z) * (C w * X 2 + C z) *
          (C w * X 3 + C z)) := by
  have c0 : ({0}ᶜ : Finset (Fin 4)) = {1, 2, 3} := by decide
  have c1 : ({1}ᶜ : Finset (Fin 4)) = {0, 2, 3} := by decide
  have c2 : ({2}ᶜ : Finset (Fin 4)) = {0, 1, 3} := by decide
  have c3 : ({3}ᶜ : Finset (Fin 4)) = {0, 1, 2} := by decide
  have c4 : ((∅ : Finset (Fin 4))ᶜ) = {0, 1, 2, 3} := by decide
  rw [mdd_L_eq, mdd_mob_poly]
  simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite C, map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [c0, c1, c2, c3, c4]
  simp [Finset.prod_insert]
  ring

private theorem mdd_midQ (q : MvPolynomial (Fin 4) K) (a b c d : K) :
    midQ (rename midSqEmb q) a b c d = eval ![a, b, c, d] q := by
  have h := midQ_C_mul_midSqPoly (1 : K) q a b c d
  rwa [C_1, one_mul, one_mul] at h

private theorem mdd_vEv (ℓ : Fin 2 → K) (x : K) : vEv ℓ x = (ℓ 1 - ℓ 0) * x + ℓ 0 := by
  simp only [vEv]
  ring

private theorem mdd_vEv' (u v x : K) : vEv ![v, u + v] x = u * x + v := by
  simp only [vEv, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Middle leaves have a middle normal form** (thm:mdd_nf_iff (a), any field). Project-local. -/
theorem midNF_of_midLeaf {R : MvPolynomial (Fin 8) K} (h : MidLeaf R) : MidNF R := by
  obtain ⟨k, u, v, w, z, κ, hk, hM, hκ, rfl⟩ := h
  refine ⟨![v, u + v], ![z, w + z], ?_, ?_⟩
  · simp only [vBr, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h0
    exact hM (by linear_combination -h0)
  cases k with
  | A t =>
    refine Or.inl ⟨κ, -(κ * t), hκ, neg_ne_zero.2 (mul_ne_zero hκ hk), fun a b c d ↦ ?_⟩
    rw [midQ_C_mul_midSqPoly]
    show κ * eval _ (mobPull4 (monoQuadA t) u v w z) = _
    rw [mobPull4_monoQuadA_eq]
    simp only [mdd_vEv', eval_sub, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  | Cq t =>
    refine Or.inr (Or.inl ⟨-(κ * t), κ, neg_ne_zero.2 (mul_ne_zero hκ hk), hκ, fun a b c d ↦ ?_⟩)
    rw [midQ_C_mul_midSqPoly]
    show κ * eval _ (mobPull4 (monoQuadC t) u v w z) = _
    rw [mobPull4_monoQuadC_eq]
    simp only [mdd_vEv', eval_sub, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  | Dq t =>
    refine Or.inr (Or.inr (Or.inl ⟨-(κ * t), κ, neg_ne_zero.2 (mul_ne_zero hκ hk), hκ,
      fun a b c d ↦ ?_⟩))
    rw [midQ_C_mul_midSqPoly]
    show κ * eval _ (mobPull4 (monoQuadD t) u v w z) = _
    rw [mobPull4_monoQuadD_eq]
    simp only [mdd_vEv', eval_sub, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  | B t =>
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨κ, κ * t, hκ, mul_ne_zero hκ hk, fun a b c d ↦ ?_⟩)))
    rw [midQ_C_mul_midSqPoly]
    show κ * eval _ (mobPull4 (monoQuadB t) u v w z) = _
    rw [mobPull4_monoQuadB_eq]
    simp only [mdd_vEv', eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  | L α β δ =>
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨-(κ * δ), κ * (α * β), -(κ * α), -(κ * β), κ,
      mul_ne_zero hκ (mul_ne_zero hk.1 hk.2), neg_ne_zero.2 (mul_ne_zero hκ hk.1),
      neg_ne_zero.2 (mul_ne_zero hκ hk.2), hκ, by ring, fun a b c d ↦ ?_⟩)))
    rw [midQ_C_mul_midSqPoly]
    show κ * eval _ (mobPull4 (affQuad α β (-(α * β)) δ) u v w z) = _
    rw [mobPull4_affQuad_eq]
    simp only [mdd_vEv', eval_sub, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring

private theorem mdd_leaf_of_eval [Infinite K] {q : MvPolynomial (Fin 4) K} {k : CACKind K}
    (hk : k.Valid) {u v w z κ : K} (hM : u * z - v * w ≠ 0) (hκ : κ ≠ 0)
    (h : ∀ a b c d : K, eval ![a, b, c, d] q =
      κ * eval ![a, b, c, d] (mobPull4 k.poly u v w z)) :
    MidLeaf (rename midSqEmb q) := by
  refine ⟨k, u, v, w, z, κ, hk, hM, hκ, ?_⟩
  have e : q = C κ * mobPull4 k.poly u v w z := by
    refine MvPolynomial.funext fun x ↦ ?_
    have hx : x = ![x 0, x 1, x 2, x 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hx, h, eval_mul, eval_C]
  rw [e, midSqPoly, map_mul, rename_C]

private theorem mdd_nf1 [Infinite K] {q : MvPolynomial (Fin 4) K} {ℓ n : Fin 2 → K}
    (hM : (ℓ 1 - ℓ 0) * n 0 - ℓ 0 * (n 1 - n 0) ≠ 0) {A B t : K} (hA : A ≠ 0) (ht : t ≠ 0)
    (hB : B = -(A * t))
    (hq : ∀ a b c d, eval ![a, b, c, d] q = A * (vEv ℓ a * vEv n b * vEv n c * vEv ℓ d) +
      B * (vEv n a * vEv ℓ b * vEv ℓ c * vEv n d)) : MidLeaf (rename midSqEmb q) := by
  subst hB
  refine mdd_leaf_of_eval (k := CACKind.A t) ht hM hA fun a b c d ↦ ?_
  rw [hq]
  show _ = A * eval _ (mobPull4 (monoQuadA t) _ _ _ _)
  rw [mobPull4_monoQuadA_eq]
  simp only [mdd_vEv, eval_sub, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  ring

private theorem mdd_nf2 [Infinite K] {q : MvPolynomial (Fin 4) K} {ℓ n : Fin 2 → K}
    (hM : (ℓ 1 - ℓ 0) * n 0 - ℓ 0 * (n 1 - n 0) ≠ 0) {A B t : K} (hB : B ≠ 0) (ht : t ≠ 0)
    (hA : A = -(B * t))
    (hq : ∀ a b c d, eval ![a, b, c, d] q = A * (vEv ℓ a * vEv ℓ b * vEv n c * vEv n d) +
      B * (vEv n a * vEv n b * vEv ℓ c * vEv ℓ d)) : MidLeaf (rename midSqEmb q) := by
  subst hA
  refine mdd_leaf_of_eval (k := CACKind.Cq t) ht hM hB fun a b c d ↦ ?_
  rw [hq]
  show _ = B * eval _ (mobPull4 (monoQuadC t) _ _ _ _)
  rw [mobPull4_monoQuadC_eq]
  simp only [mdd_vEv, eval_sub, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  ring

private theorem mdd_nf3 [Infinite K] {q : MvPolynomial (Fin 4) K} {ℓ n : Fin 2 → K}
    (hM : (ℓ 1 - ℓ 0) * n 0 - ℓ 0 * (n 1 - n 0) ≠ 0) {A B t : K} (hB : B ≠ 0) (ht : t ≠ 0)
    (hA : A = -(B * t))
    (hq : ∀ a b c d, eval ![a, b, c, d] q = A * (vEv ℓ a * vEv n b * vEv ℓ c * vEv n d) +
      B * (vEv n a * vEv ℓ b * vEv n c * vEv ℓ d)) : MidLeaf (rename midSqEmb q) := by
  subst hA
  refine mdd_leaf_of_eval (k := CACKind.Dq t) ht hM hB fun a b c d ↦ ?_
  rw [hq]
  show _ = B * eval _ (mobPull4 (monoQuadD t) _ _ _ _)
  rw [mobPull4_monoQuadD_eq]
  simp only [mdd_vEv, eval_sub, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  ring

private theorem mdd_nf4 [Infinite K] {q : MvPolynomial (Fin 4) K} {ℓ n : Fin 2 → K}
    (hM : (ℓ 1 - ℓ 0) * n 0 - ℓ 0 * (n 1 - n 0) ≠ 0) {A B t : K} (hA : A ≠ 0) (ht : t ≠ 0)
    (hB : B = A * t)
    (hq : ∀ a b c d, eval ![a, b, c, d] q = A * (vEv n a * vEv n b * vEv n c * vEv n d) +
      B * (vEv ℓ a * vEv ℓ b * vEv ℓ c * vEv ℓ d)) : MidLeaf (rename midSqEmb q) := by
  subst hB
  refine mdd_leaf_of_eval (k := CACKind.B t) ht hM hA fun a b c d ↦ ?_
  rw [hq]
  show _ = A * eval _ (mobPull4 (monoQuadB t) _ _ _ _)
  rw [mobPull4_monoQuadB_eq]
  simp only [mdd_vEv, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  ring

private theorem mdd_nf5 [Infinite K] {q : MvPolynomial (Fin 4) K} {ℓ n : Fin 2 → K}
    (hM : (ℓ 1 - ℓ 0) * n 0 - ℓ 0 * (n 1 - n 0) ≠ 0) {γ la lb lc ld α β δ : K} (hd : ld ≠ 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ = -(ld * δ)) (hla : la = ld * (α * β))
    (hlb : lb = -(ld * α)) (hlc : lc = -(ld * β))
    (hq : ∀ a b c d, eval ![a, b, c, d] q =
      γ * (vEv n a * vEv n b * vEv n c * vEv n d) +
        la * (vEv ℓ a * vEv n b * vEv n c * vEv n d) +
        lb * (vEv n a * vEv ℓ b * vEv n c * vEv n d) +
        lc * (vEv n a * vEv n b * vEv ℓ c * vEv n d) +
        ld * (vEv n a * vEv n b * vEv n c * vEv ℓ d)) : MidLeaf (rename midSqEmb q) := by
  subst hγ hla hlb hlc
  refine mdd_leaf_of_eval (k := CACKind.L α β δ) ⟨hα, hβ⟩ hM hd fun a b c d ↦ ?_
  rw [hq]
  show _ = ld * eval _ (mobPull4 (affQuad α β (-(α * β)) δ) _ _ _ _)
  rw [mobPull4_affQuad_eq]
  simp only [mdd_vEv, eval_sub, eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  ring

/-- **Middle normal forms are middle leaves** (thm:mdd_nf_iff (b), infinite `K`, variables in
`principalSupport 2`; multi-affinity is not needed). Project-local. -/
theorem midLeaf_of_midNF [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hv : R.vars ⊆ principalSupport 2) (h : MidNF R) : MidLeaf R := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range R midSqEmb mdd_emb_injective (by
    intro x hx
    have hx' := hv hx
    simp only [principalSupport, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩)
  obtain ⟨ℓ, n, hbr, h1 | h2 | h3 | h4 | h5⟩ := h
  all_goals
    have hM : (ℓ 1 - ℓ 0) * n 0 - ℓ 0 * (n 1 - n 0) ≠ 0 := by
      intro h0
      apply hbr
      simp only [vBr]
      linear_combination -h0
  · obtain ⟨A, B, hA, hB, hq⟩ := h1
    have e : B = -(A * (-B / A)) := by field_simp
    exact mdd_nf1 (A := A) (B := B) hM hA (div_ne_zero (neg_ne_zero.2 hB) hA) e
      fun a b c d ↦ by rw [← mdd_midQ, hq]
  · obtain ⟨A, B, hA, hB, hq⟩ := h2
    have e : A = -(B * (-A / B)) := by field_simp
    exact mdd_nf2 (A := A) (B := B) hM hB (div_ne_zero (neg_ne_zero.2 hA) hB) e
      fun a b c d ↦ by rw [← mdd_midQ, hq]
  · obtain ⟨A, B, hA, hB, hq⟩ := h3
    have e : A = -(B * (-A / B)) := by field_simp
    exact mdd_nf3 (A := A) (B := B) hM hB (div_ne_zero (neg_ne_zero.2 hA) hB) e
      fun a b c d ↦ by rw [← mdd_midQ, hq]
  · obtain ⟨A, B, hA, hB, hq⟩ := h4
    have e : B = A * (B / A) := by field_simp
    exact mdd_nf4 (A := A) (B := B) hM hA (div_ne_zero hB hA) e
      fun a b c d ↦ by rw [← mdd_midQ, hq]
  · obtain ⟨γ, la, lb, lc, ld, -, hb, hc, hd, hl, hq⟩ := h5
    have e1 : γ = -(ld * (-γ / ld)) := by field_simp
    have e2 : la = ld * (-lb / ld * (-lc / ld)) := by field_simp; linear_combination hl
    have e3 : lb = -(ld * (-lb / ld)) := by field_simp
    have e4 : lc = -(ld * (-lc / ld)) := by field_simp
    exact mdd_nf5 (γ := γ) (la := la) (lb := lb) (lc := lc) hM hd
      (div_ne_zero (neg_ne_zero.2 hb) hd) (div_ne_zero (neg_ne_zero.2 hc) hd) e1 e2 e3 e4
      fun a b c d ↦ by rw [← mdd_midQ, hq]

/-- **Middle normal forms = middle leaves** (thm:mdd_nf_iff (c), infinite `K`, variables in
`principalSupport 2`). Project-local. -/
theorem midNF_iff_midLeaf [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hv : R.vars ⊆ principalSupport 2) : MidNF R ↔ MidLeaf R :=
  ⟨midLeaf_of_midNF hv, midNF_of_midLeaf⟩

/-- **The `u = 2` stratum is the set of middle CAC leaves** (cor:mdd_ga): over an algebraically
closed field, an irreducible multi-affine `R` with `vars R = {2, 4, 6, 7}` has generic agreement
iff it is a middle leaf. The middle stratum only; no class table, not O2, no BHCC.
Project-local. -/
theorem genericAgree_iff_midLeaf [IsAlgClosed K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (hv : R.vars = principalSupport 2) :
    GenericAgree (evalP R) ↔ MidLeaf R := by
  have : Infinite K := IsAlgClosed.instInfinite
  rw [genericAgree_iff_midNF hirr hR hv, midNF_iff_midLeaf hv.subset]

end Bridge

/-! ## Project-local Mathlib supplement — forward invariance without the twist -/

section NT

private theorem mdd_poly_ne_zero (k : CACKind K) : k.poly ≠ 0 := by
  intro h
  cases k with
  | A t =>
    have := congrArg (MvPolynomial.eval (![1, 0, 0, 1] : Fin 4 → K)) h
    simp [CACKind.poly, monoQuadA] at this
  | B t =>
    have := congrArg (MvPolynomial.eval (![0, 0, 0, 0] : Fin 4 → K)) h
    simp [CACKind.poly, monoQuadB] at this
  | Cq t =>
    have := congrArg (MvPolynomial.eval (![0, 0, 1, 1] : Fin 4 → K)) h
    simp [CACKind.poly, monoQuadC] at this
  | Dq t =>
    have := congrArg (MvPolynomial.eval (![0, 1, 0, 1] : Fin 4 → K)) h
    simp [CACKind.poly, monoQuadD] at this
  | L α β δ =>
    have := congrArg (MvPolynomial.eval (![0, 0, 0, δ + 1] : Fin 4 → K)) h
    simp [CACKind.poly, affQuad] at this

private theorem mdd_leaf_ne_zero {k : CACKind K} (hk : k.Valid) {u v w z : K}
    (hM : u * z - v * w ≠ 0) : mobPull4 k.poly u v w z ≠ 0 := by
  intro h
  have e := mobPull4_mobPull4_inv_any (cacNormalForm_degreeOf (cacNormalForm_poly hk)) u v w z
  have h0 : mobPull4 (0 : MvPolynomial (Fin 4) K) z (-v) (-w) u = 0 := by
    simp [mobPull4, quadPull]
  rw [h, h0] at e
  rcases mul_eq_zero.1 e.symm with h3 | h3
  · exact hM (pow_eq_zero_iff (by norm_num) |>.1 (C_eq_zero.1 h3))
  · exact mdd_poly_ne_zero k h3

private theorem mdd_C_mul_midSqPoly (c : K) (q : MvPolynomial (Fin 4) K) :
    C c * midSqPoly q = midSqPoly (C c * q) := by
  simp [midSqPoly]

private theorem mdd_polyMA {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1) :
    PolyMA (midSqPoly q) := by
  have h := polyMA_cubePull (midSqPoly q) (fun _ ↦ ((1 : K), (0 : K), (0 : K), (1 : K)))
  rwa [cubePull_affine_midSqPoly, mobPull4_one_zero_zero_one hq, one_pow, C_1, one_mul] at h

private theorem mdd_quadSwap12_C_mul (c : K) (q : MvPolynomial (Fin 4) K) :
    quadSwap12 (C c * q) = C c * quadSwap12 q := by
  simp [quadSwap12]

/-- A common orbit between two middle leaves preserves `sqInv` up to `swapInv`. -/
private theorem mdd_or_of_comOrbit {k k' : CACKind K} (hk : k.Valid) (hk' : k'.Valid)
    {u v w z u' v' w' z' κ κ' : K} (hM : u * z - v * w ≠ 0) (hM' : u' * z' - v' * w' ≠ 0)
    (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h : ComOrbit (C κ * midSqPoly (mobPull4 k.poly u v w z))
      (C κ' * midSqPoly (mobPull4 k'.poly u' v' w' z'))) :
    sqInv k' (u', v', w', z') = sqInv k (u, v, w, z) ∨
      sqInv k' (u', v', w', z') = swapInv (sqInv k (u, v, w, z)) := by
  rw [mdd_C_mul_midSqPoly, mdd_C_mul_midSqPoly] at h
  obtain ⟨κ₁, hκ₁, s, g, hg, hE⟩ := h
  have hq'0 : C κ' * mobPull4 k'.poly u' v' w' z' ≠ 0 :=
    mul_ne_zero (by rwa [Ne, C_eq_zero]) (mdd_leaf_ne_zero hk' hM')
  obtain ⟨hg3, hE'⟩ := affine_of_comOrbit_midSqPoly (κ := κ₁) (κ' := 1) hq'0 one_ne_zero
    (by rw [C_1, one_mul]; exact hE)
  obtain ⟨g1, g2, g3, g4⟩ := g
  simp only at hg3 hE'
  subst hg3
  have hg' : g1 * g4 ≠ 0 := by simpa [gdet] using hg
  have hg1 : g1 ≠ 0 := left_ne_zero_of_mul hg'
  have hg4 : g4 ≠ 0 := right_ne_zero_of_mul hg'
  set k₁ := cond s k.swap k with hk₁
  have hk₁v : k₁.Valid := by
    cases s
    · exact hk
    · exact CACKind.valid_swap hk
  have hcond : cond s (quadSwap12 (C κ * mobPull4 k.poly u v w z)) (C κ * mobPull4 k.poly u v w z) =
      C κ * mobPull4 k₁.poly u v w z := by
    cases s
    · rfl
    · simp only [Bool.cond_true, hk₁, mdd_quadSwap12_C_mul, quadSwap12_mobPull4, quadSwap12_poly]
  have hq₁ := cacNormalForm_degreeOf (cacNormalForm_poly hk₁v)
  rw [hcond, mobPull4_C_mul, mobPull4_mobPull4 hq₁, C_1, one_mul] at hE'
  have hc : κ₁ * g4 ^ 4 * κ ≠ 0 := mul_ne_zero (mul_ne_zero hκ₁ (pow_ne_zero 4 hg4)) hκ
  have hE2 : mobPull4 k₁.poly (u * g1 + v * 0) (u * g2 + v * g4) (w * g1 + z * 0)
      (w * g2 + z * g4) = C (κ' / (κ₁ * g4 ^ 4 * κ)) * mobPull4 k'.poly u' v' w' z' := by
    rw [div_eq_inv_mul, C_mul, mul_assoc, hE', ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
      show (κ₁ * g4 ^ 4 * κ)⁻¹ * (κ₁ * g4 ^ 4) * κ = 1 by field_simp, C_1, one_mul]
  have key := sqInv_eq_of_mobPull4_eq hk₁v hk'
    (by intro h0; exact mul_ne_zero hM hg' (by linear_combination h0)) hM'
    (div_ne_zero hκ' hc) hE2
  simp only [mul_zero, add_zero] at key
  rw [sqInv_affine k₁ u v w z hg1, hk₁] at key
  cases s
  · exact Or.inl key.symm
  · exact Or.inr (by rw [← key, Bool.cond_true, sqInv_swap])

/-- **Twist-free forward invariance up to the swap** (thm:mdd_nt, infinite `K`): if two middle
leaves `κ · midSqPoly (mobPull4 k.poly M)` and `κ' · midSqPoly (mobPull4 k'.poly M')` (valid kinds,
`det M, det M' ≠ 0`, `κ, κ' ≠ 0`) are `U0DeclEquivNT`-equivalent, then `sqInv k' M'` is
`sqInv k M` or `swapInv (sqInv k M)`. The `u = 2` stratum only; twist-free relation only; no
completeness, no classification, not O2, no BHCC. Project-local. -/
theorem sqInv_eq_or_swap_of_u0DeclEquivNT [Infinite K] {k k' : CACKind K} (hk : k.Valid)
    (hk' : k'.Valid) {u v w z u' v' w' z' κ κ' : K} (hM : u * z - v * w ≠ 0)
    (hM' : u' * z' - v' * w' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h : U0DeclEquivNT (evalP (C κ * midSqPoly (mobPull4 k.poly u v w z)))
      (evalP (C κ' * midSqPoly (mobPull4 k'.poly u' v' w' z')))) :
    sqInv k' (u', v', w', z') = sqInv k (u, v, w, z) ∨
      sqInv k' (u', v', w', z') = swapInv (sqInv k (u, v, w, z)) := by
  have hMA : PolyMA (C κ * midSqPoly (mobPull4 k.poly u v w z)) := by
    rw [mdd_C_mul_midSqPoly]
    exact mdd_polyMA fun i ↦ (degreeOf_C_mul_le _ _ _).trans (mobPull4_degreeOf_le _ _ _ _ _ i)
  exact mdd_or_of_comOrbit hk hk' hM hM' hκ hκ' (comOrbit_of_u0DeclEquivNT hMA h)

end NT

/-! ## Project-local Mathlib supplement — middle representatives and twist closure -/

section Rep

/-- **The Klein orbit of an invariant value** (def:mdd_rep):
`{J, swapInv J, twistJ J, twistJ (swapInv J)}`, as a `Set` (no order or decidability on `K`).
Project-local. -/
def midOrbSet (J : Fin 5 × Bool × K × K × Bool) : Set (Fin 5 × Bool × K × K × Bool) :=
  {J, swapInv J, twistJ J, twistJ (swapInv J)}

/-- **Middle representatives** (def:mdd_rep): `R = κ · midSqPoly (mobPull4 k.poly M)` with `k`
valid, `det M ≠ 0`, `κ ≠ 0` and `sqInv k M ∈ midOrbSet J`. Project-local. -/
def MidRep (J : Fin 5 × Bool × K × K × Bool) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (k : CACKind K) (u v w z κ : K), k.Valid ∧ u * z - v * w ≠ 0 ∧ κ ≠ 0 ∧
    R = C κ * midSqPoly (mobPull4 k.poly u v w z) ∧ sqInv k (u, v, w, z) ∈ midOrbSet J

private theorem mdd_self_mem (J : Fin 5 × Bool × K × K × Bool) : J ∈ midOrbSet J :=
  Set.mem_insert _ _

private theorem mdd_swap_mem {x J : Fin 5 × Bool × K × K × Bool} (h : x ∈ midOrbSet J) :
    swapInv x ∈ midOrbSet J := by
  simp only [midOrbSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (swapInv_swapInv _)
  · exact Or.inr (Or.inr (Or.inr (twistJ_swapInv _).symm))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [← twistJ_swapInv, swapInv_swapInv]

private theorem mdd_twist_mem {x J : Fin 5 × Bool × K × K × Bool} (h : x ∈ midOrbSet J) :
    twistJ x ∈ midOrbSet J := by
  simp only [midOrbSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl (twistJ_twistJ _)
  · exact Or.inr (Or.inl (twistJ_twistJ _))

/-- **The orbit set is closed under the swap** (lem:mdd_orb_basic (a)). Project-local. -/
theorem swapInv_mem_midOrbSet {x J : Fin 5 × Bool × K × K × Bool} :
    swapInv x ∈ midOrbSet J ↔ x ∈ midOrbSet J := by
  refine ⟨fun h ↦ ?_, mdd_swap_mem⟩
  have := mdd_swap_mem h
  rwa [swapInv_swapInv] at this

/-- **The orbit set is closed under the twist** (lem:mdd_orb_basic (b)). Project-local. -/
theorem twistJ_mem_midOrbSet {x J : Fin 5 × Bool × K × K × Bool} :
    twistJ x ∈ midOrbSet J ↔ x ∈ midOrbSet J := by
  refine ⟨fun h ↦ ?_, mdd_twist_mem⟩
  have := mdd_twist_mem h
  rwa [twistJ_twistJ] at this

private theorem mdd_subset {x J : Fin 5 × Bool × K × K × Bool} (h : x ∈ midOrbSet J) :
    midOrbSet x ⊆ midOrbSet J := by
  intro y hy
  simp only [midOrbSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact h
  · exact mdd_swap_mem h
  · exact mdd_twist_mem h
  · exact mdd_twist_mem (mdd_swap_mem h)

/-- **Members have the same orbit set** (lem:mdd_orb_basic (c)). Project-local. -/
theorem midOrbSet_eq_of_mem {x J : Fin 5 × Bool × K × K × Bool} (h : x ∈ midOrbSet J) :
    midOrbSet x = midOrbSet J := by
  refine Set.Subset.antisymm (mdd_subset h) (mdd_subset ?_)
  have h' := h
  simp only [midOrbSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h'
  rcases h' with rfl | rfl | rfl | rfl
  · exact mdd_self_mem _
  · have := mdd_swap_mem (mdd_self_mem (swapInv J))
    rwa [swapInv_swapInv] at this
  · have := mdd_twist_mem (mdd_self_mem (twistJ J))
    rwa [twistJ_twistJ] at this
  · have := mdd_swap_mem (mdd_twist_mem (mdd_self_mem (twistJ (swapInv J))))
    rwa [twistJ_twistJ, swapInv_swapInv] at this

/-- **Middle representatives are multi-affine** (lem:mdd_orb_basic (d)). Project-local. -/
theorem polyMA_of_midRep {J : Fin 5 × Bool × K × K × Bool} {R : MvPolynomial (Fin 8) K}
    (hR : MidRep J R) : PolyMA R := by
  obtain ⟨k, u, v, w, z, κ, -, -, -, rfl, -⟩ := hR
  rw [mdd_C_mul_midSqPoly]
  exact mdd_polyMA fun i ↦ (degreeOf_C_mul_le _ _ _).trans (mobPull4_degreeOf_le _ _ _ _ _ i)

/-- Sign-homogeneity of a middle leaf as a pullback identity on the square polynomial. -/
private theorem mdd_neg_of_signHom [Infinite K] {κ : K} (hκ : κ ≠ 0)
    {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (h : SignHom (evalP (C κ * midSqPoly q))) :
    ∃ ε : K, mobPull4 q (-1) 0 0 1 = C ε * q := by
  rw [mdd_C_mul_midSqPoly] at h
  have hq' : ∀ i, (C κ * q).degreeOf i ≤ 1 := fun i ↦
    (degreeOf_C_mul_le _ _ _).trans (hq i)
  obtain ⟨ε, hε⟩ := cubePull_neg_of_signHom (mdd_polyMA hq') h
  rw [cubePull_affine_midSqPoly, one_pow, C_1, one_mul, mdd_C_mul_midSqPoly] at hε
  have h2 : mobPull4 (C κ * q) (-1) 0 0 1 = C ε * (C κ * q) :=
    rename_injective _ mdd_emb_injective hε
  refine ⟨ε, ?_⟩
  rw [mobPull4_C_mul, mul_left_comm] at h2
  have h3 := congrArg (C κ⁻¹ * ·) h2
  simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul] at h3
  exact h3

/-- The leaf part of twist closure on the middle square: sign → criterion → twisted leaf. -/
private theorem mdd_core [CharZero K] {k : CACKind K} (hk : k.Valid) {u v w z c : K}
    (hM : u * z - v * w ≠ 0) (hc : c ≠ 0)
    (hs : SignHom (evalP (C c * midSqPoly (mobPull4 k.poly u v w z)))) :
    ∃ k₂ : CACKind K, k₂.Valid ∧ ∃ κ₃ : K, κ₃ ≠ 0 ∧
      midSqPoly (checkerQuad (mobPull4 k.poly u v w z)) =
        C κ₃ * midSqPoly (mobPull4 k₂.poly u v w z) ∧
      sqInv k₂ (u, v, w, z) = twistJ (sqInv k (u, v, w, z)) := by
  obtain ⟨ε, hε⟩ := mdd_neg_of_signHom hc (mobPull4_degreeOf_le _ _ _ _ _) hs
  have hS := leafSignHom_of_neg two_ne_zero hk hM hε
  obtain ⟨k₂, hk₂, κ₃, hκ₃, he, hJ⟩ := sqInv_twist hk hM hS
  exact ⟨k₂, hk₂, κ₃, hκ₃, by rw [he, mdd_C_mul_midSqPoly], hJ⟩

private theorem mdd_cond_rename (s : Bool) (k : CACKind K) (κ u v w z : K) :
    cond s (rename (Symmetry.gen 2) (C κ * midSqPoly (mobPull4 k.poly u v w z)))
        (C κ * midSqPoly (mobPull4 k.poly u v w z)) =
      C κ * midSqPoly (mobPull4 (cond s k.swap k).poly u v w z) := by
  cases s
  · simp
  · simp [rename_rho_midSqPoly, quadSwap12_mobPull4, quadSwap12_poly]

/-- **Twist closure of the middle representatives** (thm:mdd_closed, characteristic zero).
Project-local; forward direction only, not a classification. -/
theorem midRep_twistClosed [CharZero K] (J : Fin 5 × Bool × K × K × Bool) :
    TwistClosed (MidRep (K := K) J) := by
  intro R P P' hR hRP hPMA hsign hP' ht
  obtain ⟨k, u, v, w, z, κ, hk, hM, hκ, rfl, hJ⟩ := hR
  obtain ⟨κ₁, hκ₁, s, g, hg, rfl⟩ := hRP
  rw [mdd_cond_rename] at hPMA hsign ht
  have hkey : sqInv (cond s k.swap k) (u, v, w, z) ∈ midOrbSet J := by
    cases s
    · exact hJ
    · rw [Bool.cond_true, sqInv_swap]
      exact mdd_swap_mem hJ
  have hk₁ : (cond s k.swap k).Valid := by
    cases s
    · exact hk
    · exact CACKind.valid_swap hk
  generalize cond s k.swap k = k₁ at hPMA hsign ht hkey hk₁
  have hP'eq : P' = cubePull (C κ₁ * cubePull (C κ * midSqPoly (mobPull4 k₁.poly u v w z))
      (fun _ ↦ g)) checkerMu := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrFun (ht.trans (twist_evalP_eq_evalP_cubePull hPMA checkerboard)) x
    rw [show (checkerMu : Fin 8 → K × K × K × K) = fun k ↦ (checkerboard k, 0, 0, 1) from rfl]
    simpa only [evalP] using h1
  have hPin : C κ₁ * cubePull (C κ * midSqPoly (mobPull4 k₁.poly u v w z)) (fun _ ↦ g) =
      C (κ₁ * κ) * cubePull (midSqPoly (mobPull4 k₁.poly u v w z)) (fun _ ↦ g) := by
    rw [cubePull_C_mul, ← mul_assoc, ← C_mul]
  rw [hPin] at hsign hP'eq
  have hq₁ := cacNormalForm_degreeOf (cacNormalForm_poly hk₁)
  have hYMA : PolyMA (midSqPoly (mobPull4 k₁.poly u v w z)) :=
    mdd_polyMA (mobPull4_degreeOf_le _ _ _ _ _)
  have hY0 := mdd_midSqPoly_ne_zero (mdd_leaf_ne_zero hk₁ hM)
  have hcd := c_eq_zero_or_d_eq_zero_of_signHom hYMA hY0 (mdd_absent _) hg
    (mul_ne_zero hκ₁ hκ) hsign
  obtain ⟨α, β, γ, δ⟩ := g
  simp only at hcd
  rcases hcd with hγ | hδ
  · subst hγ
    have hα : α ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hδ : δ ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hP : C (κ₁ * κ) * cubePull (midSqPoly (mobPull4 k₁.poly u v w z))
        (fun _ ↦ (α, β, 0, δ)) = C (κ₁ * κ * δ ^ 4) *
          midSqPoly (mobPull4 k₁.poly (u * α) (u * β + v * δ) (w * α) (w * β + z * δ)) := by
      rw [cubePull_affine_midSqPoly, mobPull4_mobPull4 hq₁, ← mul_assoc, ← C_mul]
      simp only [mul_zero, add_zero]
    rw [hP] at hsign hP'eq
    have hM₁ : u * α * (w * β + z * δ) - (u * β + v * δ) * (w * α) ≠ 0 := by
      have e1 : u * α * (w * β + z * δ) - (u * β + v * δ) * (w * α) =
          (u * z - v * w) * (α * δ) := by
        ring
      rw [e1]
      exact mul_ne_zero hM (mul_ne_zero hα hδ)
    have hc₂ : κ₁ * κ * δ ^ 4 ≠ 0 := mul_ne_zero (mul_ne_zero hκ₁ hκ) (pow_ne_zero 4 hδ)
    obtain ⟨k₂, hk₂, κ₃, hκ₃, hE, hJ₂⟩ := mdd_core hk₁ hM₁ hc₂ hsign
    refine ⟨C (κ₁ * κ * δ ^ 4 * κ₃) *
        midSqPoly (mobPull4 k₂.poly (u * α) (u * β + v * δ) (w * α) (w * β + z * δ)),
      ⟨k₂, _, _, _, _, _, hk₂, hM₁, mul_ne_zero hc₂ hκ₃, rfl, ?_⟩, ?_⟩
    · rw [hJ₂, sqInv_affine k₁ u v w z hα β δ]
      exact mdd_twist_mem hkey
    · rw [hP'eq, cubePull_C_mul, cubePull_checker_midSqPoly, hE, ← mul_assoc, ← C_mul]
      exact comOrbit_refl (by
        rw [mdd_C_mul_midSqPoly]
        exact mdd_polyMA fun i ↦ (degreeOf_C_mul_le _ _ _).trans
          (mobPull4_degreeOf_le _ _ _ _ _ i))
  · subst hδ
    have hβ : β ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hγ : γ ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hgm : (fun _ : Fin 8 ↦ (α, β, γ, (0 : K))) = fun k ↦
        gmul ((fun _ : Fin 8 ↦ (β, α, (0 : K), γ)) k)
          ((fun _ : Fin 8 ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) k) := by
      funext k; simp [gmul]
    have hP2 : C (κ₁ * κ) * cubePull (midSqPoly (mobPull4 k₁.poly u v w z))
        (fun _ ↦ (α, β, γ, 0)) = C (κ₁ * κ * γ ^ 4) *
          cubePull (midSqPoly
            (mobPull4 k₁.poly (u * β) (u * α + v * γ) (w * β) (w * α + z * γ)))
            (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) := by
      rw [hgm, ← cubePull_cubePull hYMA, cubePull_affine_midSqPoly, mobPull4_mobPull4 hq₁,
        cubePull_C_mul, ← mul_assoc, ← C_mul]
      simp only [mul_zero, add_zero]
    rw [hP2] at hsign hP'eq
    have hY2MA : PolyMA (midSqPoly
        (mobPull4 k₁.poly (u * β) (u * α + v * γ) (w * β) (w * α + z * γ))) :=
      mdd_polyMA (mobPull4_degreeOf_le _ _ _ _ _)
    have hsign' := signHom_of_cubePull_inv hY2MA _ hsign
    have hM₂ : u * β * (w * α + z * γ) - (u * α + v * γ) * (w * β) ≠ 0 := by
      have e1 : u * β * (w * α + z * γ) - (u * α + v * γ) * (w * β) =
          (u * z - v * w) * (β * γ) := by
        ring
      rw [e1]
      exact mul_ne_zero hM (mul_ne_zero hβ hγ)
    have hc₂ : κ₁ * κ * γ ^ 4 ≠ 0 := mul_ne_zero (mul_ne_zero hκ₁ hκ) (pow_ne_zero 4 hγ)
    obtain ⟨k₂, hk₂, κ₃, hκ₃, hE, hJ₂⟩ := mdd_core hk₁ hM₂ hc₂ hsign'
    refine ⟨C 1 *
        midSqPoly (mobPull4 k₂.poly (u * β) (u * α + v * γ) (w * β) (w * α + z * γ)),
      ⟨k₂, _, _, _, _, _, hk₂, hM₂, one_ne_zero, rfl, ?_⟩,
      κ₁ * κ * γ ^ 4 * κ₃, mul_ne_zero hc₂ hκ₃, false, ((0 : K), (1 : K), (1 : K), (0 : K)),
      by simp [gdet], ?_⟩
    · rw [hJ₂, sqInv_affine k₁ u v w z hβ α γ]
      exact mdd_twist_mem hkey
    · rw [hP'eq, Bool.cond_false, C_1, one_mul, cubePull_C_mul,
        cubePull_checker_comm hY2MA (Or.inr ⟨rfl, rfl⟩), cubePull_checker_midSqPoly, hE,
        cubePull_C_mul, ← mul_assoc, ← C_mul]

end Rep

/-! ## Project-local Mathlib supplement — forward invariance modulo the Klein group -/

section Forward

/-- **Forward invariance under the declared relation** (thm:mdd_forward, characteristic zero): if
two middle leaves `κ · midSqPoly (mobPull4 k.poly M)` and `κ' · midSqPoly (mobPull4 k'.poly M')`
(valid kinds, `det M, det M' ≠ 0`, `κ, κ' ≠ 0`) are `U0DeclEquiv`-equivalent, then
`sqInv k' M' ∈ midOrbSet (sqInv k M)`. The `u = 2` stratum only; forward invariance up to
`swapInv`/`twistJ` only; no completeness, no class table, not `A`, not O2, no BHCC.
Project-local. -/
theorem sqInv_mem_midOrbSet_of_u0DeclEquiv [CharZero K] {k k' : CACKind K} (hk : k.Valid)
    (hk' : k'.Valid) {u v w z u' v' w' z' κ κ' : K} (hM : u * z - v * w ≠ 0)
    (hM' : u' * z' - v' * w' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h : U0DeclEquiv (evalP (C κ * midSqPoly (mobPull4 k.poly u v w z)))
      (evalP (C κ' * midSqPoly (mobPull4 k'.poly u' v' w' z')))) :
    sqInv k' (u', v', w', z') ∈ midOrbSet (sqInv k (u, v, w, z)) := by
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv (fun R hR ↦ polyMA_of_midRep hR)
    (midRep_twistClosed (sqInv k (u, v, w, z)))
    ⟨k, u, v, w, z, κ, hk, hM, hκ, rfl, mdd_self_mem _⟩ h
  obtain ⟨k₀, u₀, v₀, w₀, z₀, κ₀, hk₀, hM₀, hκ₀, rfl, hJ⟩ := hR
  rcases mdd_or_of_comOrbit hk₀ hk' hM₀ hM' hκ₀ hκ' hc with e | e
  · rw [e]
    exact hJ
  · rw [e]
    exact mdd_swap_mem hJ

/-- **The Klein orbit set is a declared invariant** (thm:mdd_forward, characteristic zero),
under the hypotheses of `sqInv_mem_midOrbSet_of_u0DeclEquiv`. Forward invariance only; no
completeness, no classification, not O2, no BHCC. Project-local. -/
theorem midOrbSet_eq_of_u0DeclEquiv [CharZero K] {k k' : CACKind K} (hk : k.Valid)
    (hk' : k'.Valid) {u v w z u' v' w' z' κ κ' : K} (hM : u * z - v * w ≠ 0)
    (hM' : u' * z' - v' * w' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h : U0DeclEquiv (evalP (C κ * midSqPoly (mobPull4 k.poly u v w z)))
      (evalP (C κ' * midSqPoly (mobPull4 k'.poly u' v' w' z')))) :
    midOrbSet (sqInv k' (u', v', w', z')) = midOrbSet (sqInv k (u, v, w, z)) :=
  midOrbSet_eq_of_mem (sqInv_mem_midOrbSet_of_u0DeclEquiv hk hk' hM hM' hκ hκ' h)

/-- **Stratum-level invariance** (cor:mdd_stratum; algebraically closed, characteristic zero):
for irreducible multi-affine `R, R'` with variables `{2, 4, 6, 7}`, generic agreement and
`U0DeclEquiv (evalP R) (evalP R')`, both are middle leaves, and for all leaf presentations
`R = κ · midSqPoly (mobPull4 k.poly M)`, `R' = κ' · midSqPoly (mobPull4 k'.poly M')` the Klein
orbit sets of `sqInv k M` and `sqInv k' M'` agree. Forward invariance only; no completeness, no
class table, not O2, no BHCC. Project-local. -/
theorem midOrbSet_eq_of_genericAgree [IsAlgClosed K] [CharZero K]
    {R R' : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = principalSupport 2) (hga : GenericAgree (evalP R))
    (hirr' : Irreducible R') (hR' : PolyMA R') (hv' : R'.vars = principalSupport 2)
    (hga' : GenericAgree (evalP R')) (h : U0DeclEquiv (evalP R) (evalP R')) :
    MidLeaf R ∧ MidLeaf R' ∧
      ∀ (k k' : CACKind K) (u v w z u' v' w' z' κ κ' : K), k.Valid → k'.Valid →
        u * z - v * w ≠ 0 → u' * z' - v' * w' ≠ 0 → κ ≠ 0 → κ' ≠ 0 →
        R = C κ * midSqPoly (mobPull4 k.poly u v w z) →
        R' = C κ' * midSqPoly (mobPull4 k'.poly u' v' w' z') →
        midOrbSet (sqInv k' (u', v', w', z')) = midOrbSet (sqInv k (u, v, w, z)) := by
  refine ⟨(genericAgree_iff_midLeaf hirr hR hv).1 hga,
    (genericAgree_iff_midLeaf hirr' hR' hv').1 hga', ?_⟩
  intro k k' u v w z u' v' w' z' κ κ' hk hk' hM hM' hκ hκ' e e'
  subst e e'
  exact midOrbSet_eq_of_u0DeclEquiv hk hk' hM hM' hκ hκ' h

end Forward

end

end IntegrableSystems.CubeType
