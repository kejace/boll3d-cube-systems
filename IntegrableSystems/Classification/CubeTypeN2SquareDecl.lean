module

public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace
public import IntegrableSystems.Classification.CubeTypeN2SquareCover
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# Outer square strata modulo the declared relation: shape

Blueprint chapter `Classification_CubeTypeN2SquareDecl`.

* `outerSqEmb`, `outerSqPoly`, `checkerQuad`: the outer squares `{1, 4, 5, 7}` (`e = false`) and
  `{3, 5, 6, 7}` (`e = true`), square polynomials `rename (outerSqEmb e) q`, and the checkerboard
  datum on a square.
* `cubePull_affine_outerSqPoly`, `rename_rho_outerSqPoly`, `cubePull_checker_outerSqPoly`: affine
  common pullbacks, the reversal `ρ` (exchanging the two squares) and the checkerboard twist of a
  square polynomial.
* `affine_of_comOrbit_outerSqPoly`: a common orbit between square polynomials has an affine datum,
  lands on the square `xor s e`, and is the common affine Möbius pullback of the face polynomial
  (any field).
* `checkerQuad_monoQuadA`, …, `checkerQuad_affQuad`: the twist of the CAC normal forms.

Scope: content-free outer square strata only; shape lemmas toward the classification modulo
`U0DeclEquiv`. No class table, no content `A`, no middle square, not O2, no BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — square polynomials -/

section SquarePoly

/-- **The outer square embeddings**: `sqThreeEmb = (3, 5, 6, 7)` for `e = true`,
`sqOneEmb = (1, 4, 5, 7)` for `e = false`. Project-local. -/
def outerSqEmb (e : Bool) : Fin 4 → Fin 8 := cond e sqThreeEmb sqOneEmb

/-- **Outer square polynomial** `rename (outerSqEmb e) q`. Project-local. -/
def outerSqPoly (e : Bool) (q : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 8) K :=
  rename (outerSqEmb e) q

/-- **The checkerboard datum on a square** `(-1,0,0,1; 1,0,0,1; 1,0,0,1; -1,0,0,1)`: for
multi-affine `q`, `q(-X₀, X₁, X₂, -X₃)`. Project-local. -/
def checkerQuad (q : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  quadPull q ![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)]

private theorem sqd_emb_injective (e : Bool) : Injective (outerSqEmb e) := by
  cases e <;> decide

private theorem sqd_card_compl (e : Bool) :
    ((univ : Finset (Fin 4)).image (outerSqEmb e))ᶜ.card = 4 := by
  cases e <;> decide

private theorem sqd_zero_notMem (e : Bool) :
    (0 : Fin 8) ∉ (univ : Finset (Fin 4)).image (outerSqEmb e) := by
  cases e <;> decide

private theorem sqd_mapDomain_sfE {ι : Fin 4 → Fin 8} (hι : Injective ι) (S : Finset (Fin 4)) :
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

private theorem sqd_coeff_rename_image {ι : Fin 4 → Fin 8} (hι : Injective ι)
    (q : MvPolynomial (Fin 4) K) (S : Finset (Fin 4)) :
    (rename ι q).coeff (Multiaffine.squarefreeExponent (S.image ι)) =
      q.coeff (Multiaffine.squarefreeExponent S) := by
  rw [← sqd_mapDomain_sfE hι, coeff_rename_mapDomain ι hι]

private theorem sqd_coeff_rename_of_not_subset (ι : Fin 4 → Fin 8) (q : MvPolynomial (Fin 4) K)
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

/-- **Cube pullback of a renamed square polynomial** along an injective `ι : Fin 4 → Fin 8`: the
renamed square pullback times the factors of the four absent slots. -/
private theorem sqd_cubePull_rename {ι : Fin 4 → Fin 8} (hι : Injective ι)
    (q : MvPolynomial (Fin 4) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (rename ι q) μ = rename ι (quadPull q (μ ∘ ι)) *
      ∏ k ∈ ((univ : Finset (Fin 4)).image ι)ᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [cubePull, quadPull, map_sum, sum_mul]
  rw [← sum_subset (subset_univ ((univ : Finset (Finset (Fin 4))).image fun S ↦ S.image ι))]
  · rw [sum_image fun S _ T _ h ↦ image_injective hι h]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [sqd_coeff_rename_image hι]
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
    rw [sqd_coeff_rename_of_not_subset ι q hS', C_0, zero_mul, zero_mul]

/-- **Affine common pullback of a square polynomial** (any field): pulling back by
`(α, β, 0, δ)` in every slot gives `δ⁴` (the four absent slots) times the square polynomial of the
common Möbius pullback `mobPull4 q α β 0 δ`. Project-local. -/
theorem cubePull_affine_outerSqPoly (e : Bool) (q : MvPolynomial (Fin 4) K) (α β δ : K) :
    cubePull (outerSqPoly e q) (fun _ ↦ (α, β, 0, δ)) =
      C (δ ^ 4) * outerSqPoly e (mobPull4 q α β 0 δ) := by
  rw [outerSqPoly, sqd_cubePull_rename (sqd_emb_injective e)]
  simp only [C_0, zero_mul, zero_add, prod_const, sqd_card_compl]
  rw [outerSqPoly, mobPull4, ← map_pow, mul_comm]
  rfl

/-- **The reversal exchanges the two outer squares**: `ρ = Symmetry.gen 2` maps
`outerSqPoly e q` to `outerSqPoly (!e) (quadSwap12 q)`. Project-local. -/
theorem rename_rho_outerSqPoly (e : Bool) (q : MvPolynomial (Fin 4) K) :
    rename (Symmetry.gen 2) (outerSqPoly e q) = outerSqPoly (!e) (quadSwap12 q) := by
  have h : ⇑(Symmetry.gen 2) ∘ outerSqEmb e = outerSqEmb (!e) ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := by
    funext i
    revert i
    cases e <;> decide
  rw [outerSqPoly, outerSqPoly, quadSwap12, rename_rename, rename_rename, h]

/-- **The checkerboard twist of a square polynomial**: the checkerboard signs on both outer
squares are `(-1, 1, 1, -1)`, so `cubePull (outerSqPoly e q) checkerMu =
outerSqPoly e (checkerQuad q)`. Project-local. -/
theorem cubePull_checker_outerSqPoly (e : Bool) (q : MvPolynomial (Fin 4) K) :
    cubePull (outerSqPoly e q) checkerMu = outerSqPoly e (checkerQuad q) := by
  rw [outerSqPoly, sqd_cubePull_rename (sqd_emb_injective e)]
  have h1 : ∏ k ∈ ((univ : Finset (Fin 4)).image (outerSqEmb e))ᶜ,
      (C ((checkerMu : Fin 8 → K × K × K × K) k).2.2.1 * X k +
        C ((checkerMu : Fin 8 → K × K × K × K) k).2.2.2) = 1 := by
    simp [checkerMu]
  have h2 : (checkerMu : Fin 8 → K × K × K × K) ∘ outerSqEmb e =
      ![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] := by
    funext i
    cases e <;> fin_cases i <;> simp [checkerMu, checkerboard, outerSqEmb, sqOneEmb, sqThreeEmb]
  rw [h1, mul_one, h2, outerSqPoly, checkerQuad]

end SquarePoly

/-! ## Project-local Mathlib supplement — common orbits of square polynomials -/

section SquareOrbit

/-- Slot `0` is absent from both outer squares. -/
private theorem sqd_absent (e : Bool) (q : MvPolynomial (Fin 4) K) (S : Finset (Fin 8))
    (hS : (0 : Fin 8) ∈ S) : (outerSqPoly e q).coeff (Multiaffine.squarefreeExponent S) = 0 :=
  sqd_coeff_rename_of_not_subset _ q fun h ↦ sqd_zero_notMem e (h hS)

private theorem sqd_cond_outerSqPoly (s e : Bool) (q : MvPolynomial (Fin 4) K) :
    cond s (rename (Symmetry.gen 2) (outerSqPoly e q)) (outerSqPoly e q) =
      outerSqPoly (xor s e) (cond s (quadSwap12 q) q) := by
  cases s
  · simp
  · simp [rename_rho_outerSqPoly]

private theorem sqd_mem_vars {e : Bool} {q : MvPolynomial (Fin 4) K} (hq : ∀ i, i ∈ q.vars)
    (i : Fin 4) : outerSqEmb e i ∈ (outerSqPoly e q).vars := by
  rw [outerSqPoly, vars_def, degrees_rename_of_injective (sqd_emb_injective e),
    Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨i, by rw [← Multiset.mem_toFinset, ← vars_def]; exact hq i, rfl⟩

private theorem sqd_vars_subset (e : Bool) (c : K) (q : MvPolynomial (Fin 4) K) :
    (C c * outerSqPoly e q).vars ⊆ (univ : Finset (Fin 4)).image (outerSqEmb e) := by
  refine (vars_mul _ _).trans ?_
  rw [vars_C, empty_union]
  exact (vars_rename _ q).trans (image_subset_image (subset_univ _))

private theorem sqd_emb_eq {e e' : Bool}
    (h : ∀ i, outerSqEmb e' i ∈ (univ : Finset (Fin 4)).image (outerSqEmb e)) : e' = e := by
  revert h
  cases e <;> cases e' <;> decide

/-- **A common orbit between square polynomials is affine** (any field): if
`κ' · outerSqPoly e' q' = κ · cubePull P_s (fun _ ↦ g)` with `P_s` the source `outerSqPoly e q`
(`s = false`) or its reversal (`s = true`), every variable of `Fin 4` occurring in `q'` and
`κ' ≠ 0`, then `g = (α, β, 0, δ)`, `e' = xor s e`, and
`κ' q' = κ δ⁴ · mobPull4 q₁ α β 0 δ` with `q₁ = q` or `quadSwap12 q`. The hypotheses `κ ≠ 0` and
`gdet g ≠ 0` of the blueprint statement are not needed. Project-local. -/
theorem affine_of_comOrbit_outerSqPoly {q q' : MvPolynomial (Fin 4) K}
    (hq' : ∀ i : Fin 4, i ∈ q'.vars) {κ κ' : K} (hκ' : κ' ≠ 0) {e e' s : Bool}
    {g : K × K × K × K}
    (hE : C κ' * outerSqPoly e' q' = C κ * cubePull
      (cond s (rename (Symmetry.gen 2) (outerSqPoly e q)) (outerSqPoly e q)) (fun _ ↦ g)) :
    g.2.2.1 = 0 ∧ e' = xor s e ∧
      C κ' * q' = C (κ * g.2.2.2 ^ 4) *
        mobPull4 (cond s (quadSwap12 q) q) g.1 g.2.1 0 g.2.2.2 := by
  obtain ⟨α, β, γ, δ⟩ := g
  simp only
  rw [sqd_cond_outerSqPoly] at hE
  have hco : ∀ T : Finset (Fin 8), κ' * (outerSqPoly e' q').coeff
      (Multiaffine.squarefreeExponent T) = κ * (cubePull (outerSqPoly (xor s e)
        (cond s (quadSwap12 q) q)) (fun _ ↦ (α, β, γ, δ))).coeff
          (Multiaffine.squarefreeExponent T) := fun T ↦ by
    have := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent T)) hE
    simpa only [coeff_C_mul] using this
  have hL : C κ' * outerSqPoly e' q' ≠ 0 := by
    intro h0
    have hv := sqd_mem_vars (e := e') hq' 0
    rw [← vars_C_mul κ' hκ', h0, vars_0] at hv
    exact (notMem_empty _) hv
  have hκ : κ ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hE
    exact hL hE
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin 8), (cubePull (outerSqPoly (xor s e)
      (cond s (quadSwap12 q) q)) (fun _ ↦ (α, β, γ, δ))).coeff
        (Multiaffine.squarefreeExponent T) ≠ 0 := by
    by_contra h
    push Not at h
    apply hL
    rw [hE, ← cubePull_id (polyMA_cubePull _ _), cubePull]
    simp only [h, C_0, zero_mul, sum_const_zero, mul_zero]
  have hT' : (outerSqPoly e' q').coeff (Multiaffine.squarefreeExponent T) ≠ 0 := by
    intro h0
    have := hco T
    rw [h0, mul_zero] at this
    exact mul_ne_zero hκ hT this.symm
  have h0T : (0 : Fin 8) ∉ T := fun h ↦ hT' (sqd_absent e' q' T h)
  have habs := coeff_cubePull_insert_of_absent _ (fun _ ↦ (α, β, γ, δ))
    (sqd_absent (xor s e) (cond s (quadSwap12 q) q)) h0T
  have k1 := hco (insert 0 T)
  rw [sqd_absent e' q' _ (mem_insert_self 0 T), mul_zero] at k1
  have hins := (mul_eq_zero.mp k1.symm).resolve_left hκ
  simp only at habs
  rw [hins, mul_zero] at habs
  have hγ : γ = 0 := (mul_eq_zero.mp habs.symm).resolve_right hT
  subst hγ
  rw [cubePull_affine_outerSqPoly, ← mul_assoc, ← C_mul] at hE
  have he' : e' = xor s e := by
    refine sqd_emb_eq fun i ↦ ?_
    have hv := sqd_mem_vars (e := e') hq' i
    rw [← vars_C_mul κ' hκ', hE] at hv
    exact sqd_vars_subset _ _ _ hv
  subst he'
  refine ⟨rfl, rfl, ?_⟩
  apply rename_injective _ (sqd_emb_injective (xor s e))
  simpa only [outerSqPoly, map_mul, rename_C] using hE

end SquareOrbit

/-! ## Project-local Mathlib supplement — twists of the CAC normal forms -/

section TwistNF

private theorem sqd_coeff_mono (c : K) (S T : Finset (Fin 4)) :
    (C c * ∏ k ∈ S, X k : MvPolynomial (Fin 4) K).coeff (Multiaffine.squarefreeExponent T) =
      if S = T then c else 0 := by
  simp [Multiaffine.prod_X_eq_monomial, C_mul_monomial, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem sqd_quadPull_add (P Q : MvPolynomial (Fin 4) K) (μ : Fin 4 → K × K × K × K) :
    quadPull (P + Q) μ = quadPull P μ + quadPull Q μ := by
  simp [quadPull, add_mul, sum_add_distrib]

/-- The checkerboard datum on a monomial `c X_S`. -/
private theorem sqd_checker_mono (c : K) (S : Finset (Fin 4)) :
    checkerQuad (C c * ∏ k ∈ S, X k) =
      C c * ∏ k ∈ S, (C ((![-1, 1, 1, -1] : Fin 4 → K) k) * X k) := by
  rw [checkerQuad, quadPull]
  simp only [sqd_coeff_mono]
  simp only [apply_ite C, C_0, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  have h1 : ∀ T : Finset (Fin 4), ∏ k ∈ T, (C ((![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1),
      (-1, 0, 0, 1)] : Fin 4 → K × K × K × K) k).2.2.1 * X k +
        C ((![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] :
          Fin 4 → K × K × K × K) k).2.2.2) = 1 := fun T ↦
    prod_eq_one fun k _ ↦ by fin_cases k <;> simp
  have h2 : ∀ k : Fin 4, C ((![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] :
      Fin 4 → K × K × K × K) k).1 * X k +
        C ((![(-1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (-1, 0, 0, 1)] :
          Fin 4 → K × K × K × K) k).2.1 = C ((![-1, 1, 1, -1] : Fin 4 → K) k) * X k := by
    intro k; fin_cases k <;> simp
  simp only [mem_univ, ite_true, h1, mul_one, h2]

private theorem sqd_checkerQuad_add (P Q : MvPolynomial (Fin 4) K) :
    checkerQuad (P + Q) = checkerQuad P + checkerQuad Q :=
  sqd_quadPull_add P Q _

/-- **Twist of `A_t = X₀X₃ - tX₁X₂`**: `checkerQuad A_t = A_t`. Project-local. -/
theorem checkerQuad_monoQuadA (t : K) : checkerQuad (monoQuadA t) = monoQuadA t := by
  have h : monoQuadA t = C 1 * ∏ k ∈ ({0, 3} : Finset (Fin 4)), X k +
      C (-t) * ∏ k ∈ ({1, 2} : Finset (Fin 4)), X k := by
    simp [monoQuadA]; ring
  rw [h, sqd_checkerQuad_add, sqd_checker_mono, sqd_checker_mono]
  simp

/-- **Twist of `B_t = tX₀X₁X₂X₃ + 1`**: `checkerQuad B_t = B_t`. Project-local. -/
theorem checkerQuad_monoQuadB (t : K) : checkerQuad (monoQuadB t) = monoQuadB t := by
  have h : monoQuadB t = C t * ∏ k ∈ (univ : Finset (Fin 4)), X k +
      C 1 * ∏ k ∈ (∅ : Finset (Fin 4)), X k := by
    simp [monoQuadB, Fin.prod_univ_four]; ring
  rw [h, sqd_checkerQuad_add, sqd_checker_mono, sqd_checker_mono]
  simp [Fin.prod_univ_four]

/-- **Twist of `C_t = X₂X₃ - tX₀X₁`**: `checkerQuad C_t = -C_t`. Project-local. -/
theorem checkerQuad_monoQuadC (t : K) : checkerQuad (monoQuadC t) = -monoQuadC t := by
  have h : monoQuadC t = C 1 * ∏ k ∈ ({2, 3} : Finset (Fin 4)), X k +
      C (-t) * ∏ k ∈ ({0, 1} : Finset (Fin 4)), X k := by
    simp [monoQuadC]; ring
  rw [h, sqd_checkerQuad_add, sqd_checker_mono, sqd_checker_mono]
  simp
  ring

/-- **Twist of `D_t = X₁X₃ - tX₀X₂`**: `checkerQuad D_t = -D_t`. Project-local. -/
theorem checkerQuad_monoQuadD (t : K) : checkerQuad (monoQuadD t) = -monoQuadD t := by
  have h : monoQuadD t = C 1 * ∏ k ∈ ({1, 3} : Finset (Fin 4)), X k +
      C (-t) * ∏ k ∈ ({0, 2} : Finset (Fin 4)), X k := by
    simp [monoQuadD]; ring
  rw [h, sqd_checkerQuad_add, sqd_checker_mono, sqd_checker_mono]
  simp
  ring

/-- **Twist of the affine normal form** `L(α, β, δ) = affQuad α β (-αβ) δ`:
`checkerQuad L(α, β, δ) = -L(-α, -β, -δ)`. Project-local. -/
theorem checkerQuad_affQuad (α β δ : K) :
    checkerQuad (affQuad α β (-(α * β)) δ) = -affQuad (-α) (-β) (-(-α * -β)) (-δ) := by
  have h : affQuad α β (-(α * β)) δ = C 1 * ∏ k ∈ ({3} : Finset (Fin 4)), X k +
      C (α * β) * ∏ k ∈ ({0} : Finset (Fin 4)), X k +
      C (-α) * ∏ k ∈ ({1} : Finset (Fin 4)), X k +
      C (-β) * ∏ k ∈ ({2} : Finset (Fin 4)), X k +
      C (-δ) * ∏ k ∈ (∅ : Finset (Fin 4)), X k := by
    simp [affQuad]; ring
  rw [h, sqd_checkerQuad_add, sqd_checkerQuad_add, sqd_checkerQuad_add, sqd_checkerQuad_add]
  simp only [sqd_checker_mono]
  simp [affQuad]
  ring

end TwistNF

end

end IntegrableSystems.CubeType
