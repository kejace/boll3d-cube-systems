module

public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace
public import IntegrableSystems.Classification.CubeTypeN2Cover
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# Edge and vertex strata modulo the declared relation

Blueprint chapter `Classification_CubeTypeN2EdgeDecl`.

* `edgePoly`, `edgeDet`, `affNF`, `transNF`, `nonAffNF`, `parNF`: the edge polynomials
  `a X_u X₇ + b X₇ + c X_u + d` of `EdgeForm u` and their normal forms.
* `edgeInv`: the declared edge invariant in `K × K × Bool`.
* `cubePull_affine_edgePoly`, `rename_rho_edgePoly`, `cubePull_checker_edgePoly`: affine common
  pullbacks, the reversal and the checkerboard twist of an edge polynomial.
* `edgeDet_affine`, `edgeInv_affine`, `edgeInv_smul`, `edgeInv_twist`: invariance of `edgeInv`.
* `affine_of_comOrbit_edgePoly`, `edgeInv_eq_of_comOrbit_edgePoly`: a common orbit between edge
  forms has an affine datum and preserves `{u, ρ u}` and `edgeInv` (any field).
* `EdgeRep`, `edgeRep_twistClosed` (characteristic zero), `edgeInv_eq_of_u0DeclEquiv`: declared
  equivalence preserves `{u, ρ u}` and `edgeInv` (characteristic zero).
* `u0DeclEquiv_edgePoly_affine` (infinite `K`), `_rho`, `_twist`: the declared moves; the normal
  forms `u0DeclEquiv_edgePoly_affNF`, `_transNF` (infinite `K`), `_nonAffNF`, `_parNF`,
  `u0DeclEquiv_edgePoly_normal` (algebraically closed).
* `u0DeclEquiv_edgePoly_iff`, `u0DeclEquiv_affNF_iff`, `u0DeclEquiv_nonAffNF_iff`
  (algebraically closed, characteristic zero), `not_u0DeclEquiv_edge_kinds` (characteristic zero):
  the declared classes of the edge strata: `{m, -m}`, one translation class, `{λ, λ⁻¹}`, one
  parabolic class, on each slot pair `{4, 6}`, `{5}`.
* `u0DeclEquiv_vertexForm` (infinite `K`): every vertex form is declared-equivalent to `X₇`.

Scope: content-free edge and vertex strata of the N2 cover modulo the declared relation
`U0DeclEquiv`; no statement for `P = A·R` with nonconstant content, no square or full-support
stratum, not O2, no BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — edge polynomials -/

section EdgePoly

/-- **Edge polynomial** `a X_u X₇ + b X₇ + c X_u + d` (the shape of `EdgeForm u`). Project-local. -/
def edgePoly (u : Fin 8) (a b c d : K) : MvPolynomial (Fin 8) K :=
  C a * X u * X 7 + C b * X 7 + C c * X u + C d

/-- **Edge determinant** `ad - bc`. Project-local. -/
def edgeDet (a b c d : K) : K := a * d - b * c

/-- **Affine normal form** `X₇ - m X_u` (`x₇ = m x_u`). Project-local. -/
def affNF (m : K) (u : Fin 8) : MvPolynomial (Fin 8) K := edgePoly u 0 1 (-m) 0

/-- **Translation normal form** `X₇ - X_u - 1` (`x₇ = x_u + 1`). Project-local. -/
def transNF (u : Fin 8) : MvPolynomial (Fin 8) K := edgePoly u 0 1 (-1) (-1)

/-- **Non-affine normal form** `(λ - 1) X_u X₇ + X₇ - λ X_u` (fixed points `0, 1`, multiplier
`λ`). Project-local. -/
def nonAffNF (l : K) (u : Fin 8) : MvPolynomial (Fin 8) K := edgePoly u (l - 1) 1 (-l) 0

/-- **Parabolic normal form** `X_u X₇ + X₇ - X_u` (`x ↦ x/(x+1)`). Project-local. -/
def parNF (u : Fin 8) : MvPolynomial (Fin 8) K := edgePoly u 1 1 (-1) 0

/-- `EdgeForm u R` iff `R` is an edge polynomial with nonzero edge determinant. Project-local. -/
theorem edgeForm_iff (u : Fin 8) (R : MvPolynomial (Fin 8) K) :
    EdgeForm u R ↔ ∃ a b c d : K, edgeDet a b c d ≠ 0 ∧ R = edgePoly u a b c d :=
  Iff.rfl

open Classical in
/-- **The declared edge invariant**: `(0, (c/b)², [c = -b ∧ d ≠ 0])` if `a = 0`, and
`(1, (b - c)²/(ad - bc), false)` if `a ≠ 0`. Project-local. -/
def edgeInv (a b c d : K) : K × K × Bool :=
  if a = 0 then (0, (c / b) ^ 2, decide (c = -b ∧ d ≠ 0))
  else (1, (b - c) ^ 2 / (a * d - b * c), false)

private theorem ned_coeff_mono (c : K) (S T : Finset (Fin 8)) :
    (C c * ∏ k ∈ S, X k : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent T) =
      if S = T then c else 0 := by
  simp [Multiaffine.prod_X_eq_monomial, C_mul_monomial, coeff_monomial,
    Multiaffine.squarefreeExponent_injective.eq_iff]

private theorem ned_cubePull_mono (c : K) (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    cubePull (C c * ∏ k ∈ S, X k) μ = C c * (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) *
      ∏ k ∈ Sᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [cubePull]
  simp only [ned_coeff_mono]
  simp only [apply_ite C, C_0, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

private theorem ned_cubePull_add (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp [cubePull, add_mul, sum_add_distrib]

private theorem ned_edgePoly_eq {u : Fin 8} (hu : u ≠ 7) (a b c d : K) :
    edgePoly u a b c d = C a * ∏ k ∈ ({u, 7} : Finset (Fin 8)), X k +
      C b * ∏ k ∈ ({7} : Finset (Fin 8)), X k + C c * ∏ k ∈ ({u} : Finset (Fin 8)), X k +
      C d * ∏ k ∈ (∅ : Finset (Fin 8)), X k := by
  rw [prod_pair hu, prod_singleton, prod_singleton, prod_empty, edgePoly]
  ring

private theorem ned_cubePull_edgePoly {u : Fin 8} (hu : u ≠ 7) (a b c d : K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (edgePoly u a b c d) μ =
      C a * (∏ k ∈ ({u, 7} : Finset (Fin 8)), (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ ({u, 7} : Finset (Fin 8))ᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) +
      C b * (∏ k ∈ ({7} : Finset (Fin 8)), (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ ({7} : Finset (Fin 8))ᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) +
      C c * (∏ k ∈ ({u} : Finset (Fin 8)), (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ ({u} : Finset (Fin 8))ᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) +
      C d * (∏ k ∈ (∅ : Finset (Fin 8)), (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ (∅ : Finset (Fin 8))ᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [ned_edgePoly_eq hu, ned_cubePull_add, ned_cubePull_add, ned_cubePull_add,
    ned_cubePull_mono, ned_cubePull_mono, ned_cubePull_mono, ned_cubePull_mono]

/-- **Affine common pullback of an edge polynomial** (`u ≠ 7`, any field): pulling back by
`(α, β, 0, δ)` in every slot gives `δ⁶` times the edge polynomial with
`a' = a α²`, `b' = α (a β + b δ)`, `c' = α (a β + c δ)`, `d' = a β² + (b + c) β δ + d δ²`.
Project-local. -/
theorem cubePull_affine_edgePoly {u : Fin 8} (hu : u ≠ 7) (a b c d α β δ : K) :
    cubePull (edgePoly u a b c d) (fun _ ↦ (α, β, 0, δ)) =
      C (δ ^ 6) * edgePoly u (a * α ^ 2) (α * (a * β + b * δ)) (α * (a * β + c * δ))
        (a * β ^ 2 + (b + c) * β * δ + d * δ ^ 2) := by
  rw [ned_cubePull_edgePoly hu]
  simp only [C_0, zero_mul, zero_add, prod_const, card_compl, Fintype.card_fin, card_pair hu,
    card_singleton, card_empty, prod_pair hu, prod_singleton, prod_empty, edgePoly]
  simp only [map_add, map_mul, map_pow]
  ring

/-- **The reversal on edge polynomials**: `ρ = Symmetry.gen 2` fixes `7`, so
`rename ρ (edgePoly u a b c d) = edgePoly (ρ u) a b c d`. Project-local. -/
theorem rename_rho_edgePoly (u : Fin 8) (a b c d : K) :
    rename (Symmetry.gen 2) (edgePoly u a b c d) = edgePoly (Symmetry.gen 2 u) a b c d := by
  have h7 : Symmetry.gen 2 7 = 7 := rfl
  simp [edgePoly, h7]

/-- **The checkerboard twist on edge polynomials** (`u ∈ {4, 5, 6}`, any field):
`cubePull (edgePoly u a b c d) checkerMu = edgePoly u (-a) (-b) c d`. Project-local. -/
theorem cubePull_checker_edgePoly {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) (a b c d : K) :
    cubePull (edgePoly u a b c d) checkerMu = edgePoly u (-a) (-b) c d := by
  have hu7 : u ≠ 7 := by rcases hu with rfl | rfl | rfl <;> decide
  rw [ned_cubePull_edgePoly hu7]
  simp only [checkerMu, C_0, zero_mul, zero_add, add_zero, C_1, prod_const_one, mul_one,
    prod_pair hu7, prod_singleton, prod_empty, edgePoly]
  rcases hu with rfl | rfl | rfl <;> simp [checkerboard] <;> ring

end EdgePoly

/-! ## Project-local Mathlib supplement — invariance of the edge invariant -/

section EdgeInv

/-- **The edge determinant under an affine pullback**: `a'd' - b'c' = α²δ²(ad - bc)`.
Project-local. -/
theorem edgeDet_affine (a b c d α β δ : K) :
    edgeDet (a * α ^ 2) (α * (a * β + b * δ)) (α * (a * β + c * δ))
        (a * β ^ 2 + (b + c) * β * δ + d * δ ^ 2) = α ^ 2 * δ ^ 2 * edgeDet a b c d := by
  simp only [edgeDet]; ring

/-- **The edge invariant under an affine pullback** (`αδ ≠ 0`, `ad - bc ≠ 0`). Project-local. -/
theorem edgeInv_affine {a b c d α δ : K} (hdet : edgeDet a b c d ≠ 0) (hα : α ≠ 0) (hδ : δ ≠ 0)
    (β : K) :
    edgeInv (a * α ^ 2) (α * (a * β + b * δ)) (α * (a * β + c * δ))
        (a * β ^ 2 + (b + c) * β * δ + d * δ ^ 2) = edgeInv a b c d := by
  have hD := edgeDet_affine a b c d α β δ
  simp only [edgeDet] at hD hdet
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
    simp only [edgeInv, zero_mul, zero_add, ite_true, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · congr 1
      field_simp
    · congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        have e : c = -b := by
          have : α * δ * (c + b) = 0 := by linear_combination h1
          have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero hα hδ)
          linear_combination this
        refine ⟨e, fun hd ↦ h2 ?_⟩
        rw [hd, e]; ring
      · rintro ⟨h1, h2⟩
        refine ⟨by rw [h1]; ring, ?_⟩
        rw [h1]
        ring_nf
        simp [h2, hδ]
  · have ha' : a * α ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hα)
    simp only [edgeInv, ha, ha', ite_false, Prod.mk.injEq, true_and, and_true]
    rw [hD]
    field_simp
    ring

/-- **The edge invariant is homogeneous of degree zero**. Project-local. -/
theorem edgeInv_smul {κ : K} (hκ : κ ≠ 0) (a b c d : K) :
    edgeInv (κ * a) (κ * b) (κ * c) (κ * d) = edgeInv a b c d := by
  by_cases ha : a = 0
  · subst ha
    simp only [edgeInv, mul_zero, ite_true, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [mul_div_mul_left _ _ hκ]
    · congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨mul_left_cancel₀ hκ (by rw [h1]; ring), fun h ↦ h2 (by rw [h, mul_zero])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1]; ring, mul_ne_zero hκ h2⟩
  · have ha' : κ * a ≠ 0 := mul_ne_zero hκ ha
    simp only [edgeInv, ha, ha', ite_false, Prod.mk.injEq, true_and, and_true]
    by_cases hD : a * d - b * c = 0
    · have : κ * a * (κ * d) - κ * b * (κ * c) = 0 := by linear_combination κ ^ 2 * hD
      rw [hD, this, div_zero, div_zero]
    · have : κ * a * (κ * d) - κ * b * (κ * c) = κ ^ 2 * (a * d - b * c) := by ring
      rw [this]
      field_simp

/-- **The edge invariant under the twist** on sign-homogeneous edge polynomials (`b = c = 0` or
`a = d = 0`). Project-local. -/
theorem edgeInv_twist {a b c d : K} (h : (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0)) :
    edgeInv (-a) (-b) c d = edgeInv a b c d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases ha : a = 0
    · subst ha; simp [edgeInv]
    · simp [edgeInv, ha]
  · simp [edgeInv, div_neg]

end EdgeInv

/-! ## Project-local Mathlib supplement — common orbits of edge polynomials -/

section EdgeOrbit

private theorem ned_coeff_edgePoly {u : Fin 8} (hu : u ≠ 7) (a b c d : K) (T : Finset (Fin 8)) :
    (edgePoly u a b c d).coeff (Multiaffine.squarefreeExponent T) =
      (if ({u, 7} : Finset (Fin 8)) = T then a else 0) +
        (if ({7} : Finset (Fin 8)) = T then b else 0) +
        (if ({u} : Finset (Fin 8)) = T then c else 0) + (if (∅ : Finset (Fin 8)) = T then d else 0) := by
  rw [ned_edgePoly_eq hu, ← lcoeff_apply, map_add, map_add, map_add]
  simp only [lcoeff_apply, ned_coeff_mono]

private theorem ned_ne_seven {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) : u ≠ 7 := by
  rcases hu with rfl | rfl | rfl <;> decide

private theorem ned_mem_rho {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) :
    Symmetry.gen 2 u = 4 ∨ Symmetry.gen 2 u = 5 ∨ Symmetry.gen 2 u = 6 := by
  rcases hu with rfl | rfl | rfl <;> decide

private theorem ned_rho_rho (u : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 u) = u := by
  revert u; decide

private theorem ned_mem_cond {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) (e : Bool) :
    cond e (Symmetry.gen 2 u) u = 4 ∨ cond e (Symmetry.gen 2 u) u = 5 ∨
      cond e (Symmetry.gen 2 u) u = 6 := by
  cases e
  · exact hu
  · exact ned_mem_rho hu

private theorem ned_cond_edgePoly (u : Fin 8) (a b c d : K) (e : Bool) :
    cond e (rename (Symmetry.gen 2) (edgePoly u a b c d)) (edgePoly u a b c d) =
      edgePoly (cond e (Symmetry.gen 2 u) u) a b c d := by
  cases e
  · rfl
  · exact rename_rho_edgePoly u a b c d

/-- Slot `0` is absent from every edge polynomial with `u ∈ {4, 5, 6}`. -/
private theorem ned_absent {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) (a b c d : K)
    (S : Finset (Fin 8)) (hS : (0 : Fin 8) ∈ S) :
    (edgePoly u a b c d).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  rw [ned_coeff_edgePoly (ned_ne_seven hu)]
  have h1 : ({u, 7} : Finset (Fin 8)) ≠ S := fun e ↦ by
    rw [← e] at hS; rcases hu with rfl | rfl | rfl <;> simp at hS
  have h2 : ({7} : Finset (Fin 8)) ≠ S := fun e ↦ by rw [← e] at hS; simp at hS
  have h3 : ({u} : Finset (Fin 8)) ≠ S := fun e ↦ by
    rw [← e] at hS; rcases hu with rfl | rfl | rfl <;> simp at hS
  have h4 : (∅ : Finset (Fin 8)) ≠ S := fun e ↦ by rw [← e] at hS; simp at hS
  simp [h1, h2, h3, h4]

/-- A nonzero edge polynomial has a nonzero coefficient on a set avoiding slot `0`. -/
private theorem ned_exists_coeff {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) {a b c d : K}
    (hdet : edgeDet a b c d ≠ 0) :
    ∃ T : Finset (Fin 8), (0 : Fin 8) ∉ T ∧
      (edgePoly u a b c d).coeff (Multiaffine.squarefreeExponent T) ≠ 0 := by
  have hu7 := ned_ne_seven hu
  simp only [edgeDet] at hdet
  by_cases ha : a = 0
  · by_cases hd : d = 0
    · have hb : b ≠ 0 := fun h ↦ hdet (by rw [h, ha]; ring)
      refine ⟨{7}, by decide, ?_⟩
      rw [ned_coeff_edgePoly hu7]
      rcases hu with rfl | rfl | rfl <;> simpa using hb
    · refine ⟨∅, by decide, ?_⟩
      rw [ned_coeff_edgePoly hu7]
      rcases hu with rfl | rfl | rfl <;> simpa using hd
  · refine ⟨{u, 7}, ?_, ?_⟩
    · rcases hu with rfl | rfl | rfl <;> decide
    · rw [ned_coeff_edgePoly hu7]
      rcases hu with rfl | rfl | rfl <;> simpa +decide using ha

/-- Scalar multiples of edge polynomials agree only on the same slot and proportional
coefficients. -/
private theorem ned_eq_of_smul {u v : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    (hv : v = 4 ∨ v = 5 ∨ v = 6) {a b c d a' b' c' d' s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (hdet' : edgeDet a' b' c' d' ≠ 0)
    (h : C s * edgePoly u a b c d = C t * edgePoly v a' b' c' d') :
    u = v ∧ a = t / s * a' ∧ b = t / s * b' ∧ c = t / s * c' ∧ d = t / s * d' := by
  have key : ∀ T : Finset (Fin 8), s * (edgePoly u a b c d).coeff
      (Multiaffine.squarefreeExponent T) = t * (edgePoly v a' b' c' d').coeff
        (Multiaffine.squarefreeExponent T) := fun T ↦ by
    have := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent T)) h
    simpa only [coeff_C_mul] using this
  simp only [edgeDet] at hdet'
  have huv : u = v := by
    by_contra huv
    have k1 := key {v, 7}
    have k2 := key {v}
    rw [ned_coeff_edgePoly (ned_ne_seven hu), ned_coeff_edgePoly (ned_ne_seven hv)] at k1 k2
    have e1 : a' = 0 ∧ c' = 0 := by
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp +decide [ht] at huv k1 k2 <;> exact ⟨k1, k2⟩
    exact hdet' (by rw [e1.1, e1.2]; ring)
  subst huv
  have k1 := key {u, 7}
  have k2 := key {7}
  have k3 := key {u}
  have k4 := key ∅
  rw [ned_coeff_edgePoly (ned_ne_seven hu), ned_coeff_edgePoly (ned_ne_seven hu)] at k1 k2 k3 k4
  have hk : s * a = t * a' ∧ s * b = t * b' ∧ s * c = t * c' ∧ s * d = t * d' := by
    rcases hu with rfl | rfl | rfl <;> simp +decide at k1 k2 k3 k4 <;> exact ⟨k1, k2, k3, k4⟩
  obtain ⟨k1, k2, k3, k4⟩ := hk
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, eq_div_iff hs]
  · linear_combination k1
  · linear_combination k2
  · linear_combination k3
  · linear_combination k4

/-- **A common orbit between edge forms is affine** (any field): if
`κ' · edgePoly u' a' b' c' d' = κ · cubePull R_e g` with `R_e` the source `edgePoly u a b c d` or
its reversal, both edge determinants nonzero and `κ, κ' ≠ 0`, `gdet g ≠ 0`, then `g = (α, β, 0, δ)`,
`u' = ρ^e u`, and the edge invariants agree. Project-local. -/
theorem affine_of_comOrbit_edgePoly {u u' : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    (hu' : u' = 4 ∨ u' = 5 ∨ u' = 6) {a b c d a' b' c' d' κ κ' : K}
    (hdet : edgeDet a b c d ≠ 0) (hdet' : edgeDet a' b' c' d' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    {e : Bool} {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hE : C κ' * edgePoly u' a' b' c' d' = C κ * cubePull
      (cond e (rename (Symmetry.gen 2) (edgePoly u a b c d)) (edgePoly u a b c d)) (fun _ ↦ g)) :
    g.2.2.1 = 0 ∧ u' = cond e (Symmetry.gen 2 u) u ∧ edgeInv a' b' c' d' = edgeInv a b c d := by
  rw [ned_cond_edgePoly] at hE
  have hv := ned_mem_cond hu e
  set v := cond e (Symmetry.gen 2 u) u
  have hco : ∀ T : Finset (Fin 8), κ' * (edgePoly u' a' b' c' d').coeff
      (Multiaffine.squarefreeExponent T) = κ * (cubePull (edgePoly v a b c d) (fun _ ↦ g)).coeff
        (Multiaffine.squarefreeExponent T) := fun T ↦ by
    have := congrArg (fun Q ↦ Q.coeff (Multiaffine.squarefreeExponent T)) hE
    simpa only [coeff_C_mul] using this
  obtain ⟨T, h0T, hT⟩ := ned_exists_coeff hu' hdet'
  have habs := coeff_cubePull_insert_of_absent (edgePoly v a b c d) (fun _ ↦ g)
    (ned_absent hv a b c d) h0T
  have k1 := hco (insert 0 T)
  rw [ned_absent hu' _ _ _ _ _ (mem_insert_self 0 T), mul_zero] at k1
  have hins : (cubePull (edgePoly v a b c d) (fun _ ↦ g)).coeff
      (Multiaffine.squarefreeExponent (insert 0 T)) = 0 :=
    (mul_eq_zero.mp k1.symm).resolve_left hκ
  have k2 := hco T
  have hpT : (cubePull (edgePoly v a b c d) (fun _ ↦ g)).coeff
      (Multiaffine.squarefreeExponent T) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at k2
    exact mul_ne_zero hκ' hT k2
  rw [hins, mul_zero] at habs
  have hγ : g.2.2.1 = 0 := (mul_eq_zero.mp habs.symm).resolve_right hpT
  obtain ⟨α, β, γ, δ⟩ := g
  simp only at hγ
  subst hγ
  simp only [gdet, mul_zero, sub_zero] at hg
  have hα : α ≠ 0 := left_ne_zero_of_mul hg
  have hδ : δ ≠ 0 := right_ne_zero_of_mul hg
  rw [cubePull_affine_edgePoly (ned_ne_seven hv), ← mul_assoc, ← C_mul] at hE
  have hdet'' := edgeDet_affine a b c d α β δ
  obtain ⟨huv, ea, eb, ec, ed⟩ := ned_eq_of_smul hu' hv hκ' (mul_ne_zero hκ (pow_ne_zero 6 hδ))
    (by rw [hdet'']; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hδ)) hdet)
    hE
  refine ⟨rfl, huv, ?_⟩
  rw [ea, eb, ec, ed, edgeInv_smul (div_ne_zero (mul_ne_zero hκ (pow_ne_zero 6 hδ)) hκ'),
    edgeInv_affine hdet hα hδ]

/-- **Common orbits of edge forms preserve the stratum pair and the invariant** (any field): if
`ComOrbit (edgePoly u a b c d) (κ' · edgePoly u' a' b' c' d')` with nonzero edge determinants and
`κ' ≠ 0`, then `u' ∈ {u, ρ u}` and `edgeInv a' b' c' d' = edgeInv a b c d`. Project-local. -/
theorem edgeInv_eq_of_comOrbit_edgePoly {u u' : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    (hu' : u' = 4 ∨ u' = 5 ∨ u' = 6) {a b c d a' b' c' d' κ' : K}
    (hdet : edgeDet a b c d ≠ 0) (hdet' : edgeDet a' b' c' d' ≠ 0) (hκ' : κ' ≠ 0)
    (h : ComOrbit (edgePoly u a b c d) (C κ' * edgePoly u' a' b' c' d')) :
    (u' = u ∨ u' = Symmetry.gen 2 u) ∧ edgeInv a' b' c' d' = edgeInv a b c d := by
  obtain ⟨κ, hκ, e, g, hg, hE⟩ := h
  obtain ⟨-, huv, hinv⟩ := affine_of_comOrbit_edgePoly hu hu' hdet hdet' hκ hκ' hg hE
  refine ⟨?_, hinv⟩
  cases e
  · exact Or.inl huv
  · exact Or.inr huv

end EdgeOrbit

/-! ## Project-local Mathlib supplement — twist closure of the edge representatives -/

section EdgeClosed

/-- **Edge polynomials are multi-affine** (`u ≠ 7`). Project-local. -/
theorem polyMA_edgePoly {u : Fin 8} (hu : u ≠ 7) (a b c d : K) : PolyMA (edgePoly u a b c d) := by
  have h := cubePull_affine_edgePoly hu a b c d 1 0 1
  simp only [one_pow, mul_one, C_1, one_mul, mul_zero, zero_add, add_zero, zero_pow two_ne_zero,
    one_mul] at h
  rw [← h]
  exact polyMA_cubePull _ _

/-- **The representative sets** `EdgeRep u j`: edge polynomials at a slot `u' ∈ {u, ρ u}` with
nonzero edge determinant and edge invariant `j`. Project-local. -/
def EdgeRep (u : Fin 8) (j : K × K × Bool) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ u' : Fin 8, (u' = u ∨ u' = Symmetry.gen 2 u) ∧
    ∃ a b c d : K, edgeDet a b c d ≠ 0 ∧ R = edgePoly u' a b c d ∧ edgeInv a b c d = j

private theorem ned_coeff_four (S₁ S₂ S₃ S₄ : Finset (Fin 8)) (A B C₀ D : K)
    (T : Finset (Fin 8)) :
    (C A * ∏ k ∈ S₁, X k + C B * ∏ k ∈ S₂, X k + C C₀ * ∏ k ∈ S₃, X k +
        C D * ∏ k ∈ S₄, X k : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent T) =
      (if S₁ = T then A else 0) + (if S₂ = T then B else 0) + (if S₃ = T then C₀ else 0) +
        (if S₄ = T then D else 0) := by
  rw [← lcoeff_apply, map_add, map_add, map_add]
  simp only [lcoeff_apply, ned_coeff_mono]

/-- Sign-homogeneity of a four-term multi-affine polynomial with two even and two odd supports
(characteristic zero) kills the odd pair or the even pair. -/
private theorem ned_signHom_four [CharZero K] {S₁ S₂ S₃ S₄ : Finset (Fin 8)}
    (h12 : S₁ ≠ S₂) (h13 : S₁ ≠ S₃) (h14 : S₁ ≠ S₄) (h23 : S₂ ≠ S₃) (h24 : S₂ ≠ S₄)
    (h34 : S₃ ≠ S₄) (e1 : Even S₁.card) (o2 : Odd S₂.card) (o3 : Odd S₃.card)
    (e4 : Even S₄.card) {s A B C₀ D : K} (hs : s ≠ 0) {Q : MvPolynomial (Fin 8) K}
    (hQ : Q = C s * (C A * ∏ k ∈ S₁, X k + C B * ∏ k ∈ S₂, X k + C C₀ * ∏ k ∈ S₃, X k +
        C D * ∏ k ∈ S₄, X k))
    (hMA : PolyMA Q) (hsign : SignHom (evalP Q)) : (B = 0 ∧ C₀ = 0) ∨ (A = 0 ∧ D = 0) := by
  obtain ⟨ε, hε⟩ := hsign
  have hc : ∀ T, Q.coeff (Multiaffine.squarefreeExponent T) = s * ((if S₁ = T then A else 0) +
      (if S₂ = T then B else 0) + (if S₃ = T then C₀ else 0) + (if S₄ = T then D else 0)) :=
    fun T ↦ by rw [hQ, coeff_C_mul, ned_coeff_four]
  have t1 := coeff_signHom hMA hε S₁
  have t2 := coeff_signHom hMA hε S₂
  have t3 := coeff_signHom hMA hε S₃
  have t4 := coeff_signHom hMA hε S₄
  rw [hc] at t1 t2 t3 t4
  simp only [h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm,
    h34.symm, ite_true, ite_false, add_zero, zero_add] at t1 t2 t3 t4
  rw [e1.neg_one_pow, one_mul] at t1
  rw [e4.neg_one_pow, one_mul] at t4
  rw [o2.neg_one_pow] at t2
  rw [o3.neg_one_pow] at t3
  by_cases hAD : A = 0 ∧ D = 0
  · exact Or.inr hAD
  · left
    have hε1 : ε = 1 := by
      by_cases hA : A = 0
      · have hD : D ≠ 0 := fun h ↦ hAD ⟨hA, h⟩
        exact (mul_right_cancel₀ (mul_ne_zero hs hD) (by linear_combination t4)).symm
      · exact (mul_right_cancel₀ (mul_ne_zero hs hA) (by linear_combination t1)).symm
    subst hε1
    have h2 : (2 * s) * B = 0 := by linear_combination -t2
    have h3 : (2 * s) * C₀ = 0 := by linear_combination -t3
    have h2s : (2 : K) * s ≠ 0 := mul_ne_zero two_ne_zero hs
    exact ⟨(mul_eq_zero.mp h2).resolve_left h2s, (mul_eq_zero.mp h3).resolve_left h2s⟩

/-- The inversion pullback `(0, 1, 1, 0)` of an edge polynomial. -/
private theorem ned_cubePull_inv_edgePoly {v : Fin 8} (hv : v ≠ 7) (a b c d : K) :
    cubePull (edgePoly v a b c d) (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) =
      C a * ∏ k ∈ ({v, 7} : Finset (Fin 8))ᶜ, X k + C b * ∏ k ∈ ({7} : Finset (Fin 8))ᶜ, X k +
        C c * ∏ k ∈ ({v} : Finset (Fin 8))ᶜ, X k + C d * ∏ k ∈ (∅ : Finset (Fin 8))ᶜ, X k := by
  rw [ned_cubePull_edgePoly hv]
  simp only [C_0, C_1, zero_mul, zero_add, one_mul, add_zero, prod_const_one, mul_one]

private theorem ned_edgeDet_neg (a b c d : K) : edgeDet (-a) (-b) c d = -edgeDet a b c d := by
  simp only [edgeDet]; ring

private theorem ned_mem_pair {u v : Fin 8} (hv : v = u ∨ v = Symmetry.gen 2 u) (e : Bool) :
    cond e (Symmetry.gen 2 v) v = u ∨ cond e (Symmetry.gen 2 v) v = Symmetry.gen 2 u := by
  cases e
  · exact hv
  · rcases hv with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (ned_rho_rho u)

/-- **The edge representative sets are twist-closed** (characteristic zero, `u ∈ {4, 5, 6}`).
Project-local. -/
theorem edgeRep_twistClosed [CharZero K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    (j : K × K × Bool) : TwistClosed (EdgeRep u j) := by
  intro R P P' hR hRP hPMA hsign hP' ht
  obtain ⟨u', hu'm, a, b, c, d, hdet, rfl, hj⟩ := hR
  have hu' : u' = 4 ∨ u' = 5 ∨ u' = 6 := by
    rcases hu'm with rfl | rfl
    · exact hu
    · exact ned_mem_rho hu
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hRP
  rw [ned_cond_edgePoly] at hPMA hsign ht
  have hv := ned_mem_cond hu' e
  have hvm := ned_mem_pair hu'm e
  generalize cond e (Symmetry.gen 2 u') u' = v at hPMA hsign ht hv hvm
  have hv7 := ned_ne_seven hv
  have hP'eq : P' = cubePull (C κ * cubePull (edgePoly v a b c d) (fun _ ↦ g)) checkerMu := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrFun (ht.trans (twist_evalP_eq_evalP_cubePull hPMA checkerboard)) x
    rw [show (checkerMu : Fin 8 → K × K × K × K) = fun k ↦ (checkerboard k, 0, 0, 1) from rfl]
    simpa only [evalP] using h1
  have hne : edgePoly v a b c d ≠ 0 := by
    obtain ⟨T, -, hT⟩ := ned_exists_coeff hv hdet
    intro h0; rw [h0] at hT; exact hT (by simp)
  have hcd := c_eq_zero_or_d_eq_zero_of_signHom (polyMA_edgePoly hv7 a b c d) hne
    (ned_absent hv a b c d) hg hκ hsign
  obtain ⟨α, β, γ, δ⟩ := g
  simp only at hcd
  rcases hcd with hγ | hδ
  · subst hγ
    have hα : α ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hδ : δ ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hP : C κ * cubePull (edgePoly v a b c d) (fun _ ↦ (α, β, 0, δ)) =
        C (κ * δ ^ 6) * edgePoly v (a * α ^ 2) (α * (a * β + b * δ)) (α * (a * β + c * δ))
          (a * β ^ 2 + (b + c) * β * δ + d * δ ^ 2) := by
      rw [cubePull_affine_edgePoly hv7, ← mul_assoc, ← C_mul]
    rw [hP] at hPMA hsign hP'eq
    have hsh := ned_signHom_four (S₁ := {v, 7}) (S₂ := {7}) (S₃ := {v}) (S₄ := ∅)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by decide) (by simp) (by simp)
      (mul_ne_zero hκ (pow_ne_zero 6 hδ)) (by rw [ned_edgePoly_eq hv7]) hPMA hsign
    have hdetA := edgeDet_affine a b c d α β δ
    refine ⟨edgePoly v (-(a * α ^ 2)) (-(α * (a * β + b * δ))) (α * (a * β + c * δ))
        (a * β ^ 2 + (b + c) * β * δ + d * δ ^ 2), ⟨v, hvm, _, _, _, _, ?_, rfl, ?_⟩,
      κ * δ ^ 6, mul_ne_zero hκ (pow_ne_zero 6 hδ), false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    · rw [ned_edgeDet_neg, hdetA]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hδ)) hdet)
    · rw [edgeInv_twist hsh, edgeInv_affine hdet hα hδ, hj]
    · rw [hP'eq, Bool.cond_false, cubePull_id (polyMA_edgePoly hv7 _ _ _ _), cubePull_C_mul,
        cubePull_checker_edgePoly hv]
  · subst hδ
    have hβ : β ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hγ : γ ≠ 0 := fun h ↦ hg (by simp [gdet, h])
    have hgm : (fun _ : Fin 8 ↦ (α, β, γ, (0 : K))) = fun k ↦
        gmul ((fun _ : Fin 8 ↦ (β, α, (0 : K), γ)) k)
          ((fun _ : Fin 8 ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) k) := by
      funext k; simp [gmul]
    have hP2 : C κ * cubePull (edgePoly v a b c d) (fun _ ↦ (α, β, γ, 0)) =
        C (κ * γ ^ 6) * cubePull (edgePoly v (a * β ^ 2) (β * (a * α + b * γ))
          (β * (a * α + c * γ)) (a * α ^ 2 + (b + c) * α * γ + d * γ ^ 2))
          (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K))) := by
      rw [hgm, ← cubePull_cubePull (polyMA_edgePoly hv7 a b c d), cubePull_affine_edgePoly hv7,
        cubePull_C_mul, ← mul_assoc, ← C_mul]
    rw [hP2] at hPMA hsign hP'eq
    have hsh := ned_signHom_four
      (S₁ := ({v, 7} : Finset (Fin 8))ᶜ) (S₂ := ({7} : Finset (Fin 8))ᶜ)
      (S₃ := ({v} : Finset (Fin 8))ᶜ) (S₄ := (∅ : Finset (Fin 8))ᶜ)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by decide)
      (by rcases hv with h | h | h <;> rw [h] <;> decide)
      (by decide)
      (mul_ne_zero hκ (pow_ne_zero 6 hγ)) (by rw [ned_cubePull_inv_edgePoly hv7]) hPMA hsign
    have hdetA := edgeDet_affine a b c d β α γ
    refine ⟨edgePoly v (-(a * β ^ 2)) (-(β * (a * α + b * γ))) (β * (a * α + c * γ))
        (a * α ^ 2 + (b + c) * α * γ + d * γ ^ 2), ⟨v, hvm, _, _, _, _, ?_, rfl, ?_⟩,
      κ * γ ^ 6, mul_ne_zero hκ (pow_ne_zero 6 hγ), false, ((0 : K), (1 : K), (1 : K), (0 : K)),
      by simp [gdet], ?_⟩
    · rw [ned_edgeDet_neg, hdetA]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) (pow_ne_zero 2 hγ)) hdet)
    · rw [edgeInv_twist hsh, edgeInv_affine hdet hβ hγ, hj]
    · rw [hP'eq, Bool.cond_false, cubePull_C_mul,
        cubePull_checker_comm (polyMA_edgePoly hv7 _ _ _ _) (Or.inr ⟨rfl, rfl⟩),
        cubePull_checker_edgePoly hv]

/-- **Edge representatives are multi-affine** (`u ∈ {4, 5, 6}`). Project-local. -/
theorem polyMA_of_edgeRep {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) {j : K × K × Bool}
    {R : MvPolynomial (Fin 8) K} (hR : EdgeRep u j R) : PolyMA R := by
  obtain ⟨u', hu'm, a, b, c, d, -, rfl, -⟩ := hR
  rcases hu'm with rfl | rfl
  · exact polyMA_edgePoly (ned_ne_seven hu) a b c d
  · exact polyMA_edgePoly (ned_ne_seven (ned_mem_rho hu)) a b c d

end EdgeClosed

/-! ## Project-local Mathlib supplement — the edge strata modulo the declared relation -/

section EdgeDecl

/-- A nonzero scalar is one declared step. -/
private theorem ned_u0DeclEquiv_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {κ : K}
    (hκ : κ ≠ 0) : U0DeclEquiv (evalP P) (evalP (C κ * P)) := by
  have hP' : PolyMA (C κ * P) := fun v ↦ (degreeOf_C_mul_le P v κ).trans (hP v)
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP hP',
    Or.inl ⟨κ, hκ, ?_⟩⟩
  funext f
  simp [evalP]

/-- **Declared equivalence of edge forms preserves the stratum pair and the invariant**
(characteristic zero): if `κ · edgePoly u a b c d ∼ κ' · edgePoly u' a' b' c' d'` with nonzero
edge determinants and `κ, κ' ≠ 0`, then `u' ∈ {u, ρ u}` and the edge invariants agree.
Project-local; content-free edge strata only, not O2 or BHCC. -/
theorem edgeInv_eq_of_u0DeclEquiv [CharZero K] {u u' : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    (hu' : u' = 4 ∨ u' = 5 ∨ u' = 6) {a b c d a' b' c' d' κ κ' : K}
    (hdet : edgeDet a b c d ≠ 0) (hdet' : edgeDet a' b' c' d' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h : U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (C κ' * edgePoly u' a' b' c' d'))) :
    (u' = u ∨ u' = Symmetry.gen 2 u) ∧ edgeInv a' b' c' d' = edgeInv a b c d := by
  have h' : U0DeclEquiv (evalP (edgePoly u a b c d)) (evalP (C κ' * edgePoly u' a' b' c' d')) :=
    Relation.EqvGen.trans _ _ _
      (ned_u0DeclEquiv_C_mul (polyMA_edgePoly (ned_ne_seven hu) a b c d) hκ) h
  obtain ⟨R, hR, hc⟩ := comOrbitSet_of_u0DeclEquiv (𝓡 := EdgeRep u (edgeInv a b c d))
    (fun R hR ↦ polyMA_of_edgeRep hu hR) (edgeRep_twistClosed hu _)
    ⟨u, Or.inl rfl, a, b, c, d, hdet, rfl, rfl⟩ h'
  obtain ⟨u₁, hu₁m, a₁, b₁, c₁, d₁, hdet₁, rfl, hj⟩ := hR
  have hu₁ : u₁ = 4 ∨ u₁ = 5 ∨ u₁ = 6 := by
    rcases hu₁m with rfl | rfl
    · exact hu
    · exact ned_mem_rho hu
  obtain ⟨hu'm, hinv⟩ := edgeInv_eq_of_comOrbit_edgePoly hu₁ hu' hdet₁ hdet' hκ' hc
  refine ⟨?_, hinv.trans hj⟩
  rcases hu₁m with rfl | rfl
  · exact hu'm
  · rcases hu'm with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (h1.trans (ned_rho_rho u))

/-- A nonzero polynomial over an infinite field has a nonvanishing point. -/
private theorem ned_exists_eval_ne_zero [Infinite K] {n : ℕ} {g : MvPolynomial (Fin n) K}
    (hg : g ≠ 0) : ∃ z, eval z g ≠ 0 := by
  by_contra h
  push Not at h
  exact hg (MvPolynomial.funext fun z ↦ by rw [h z]; simp)

/-- **Pole-avoiding witness for an edge form** and an affine Möbius map (`c = 0`, `p ≠ 0`):
from generic agreement of the edge form. -/
private theorem ned_witness [Infinite K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    {a b c d : K} (hdet : edgeDet a b c d ≠ 0) {p : K} (hp : p ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (edgePoly u a b c d)) p 0 v := by
  obtain ⟨g, hg0, hg⟩ := genericAgree_of_edgeForm hu ⟨a, b, c, d, hdet, rfl⟩
  obtain ⟨z, hz⟩ := ned_exists_eval_ne_zero hg0
  exact ⟨initialOfCoords z, (hg z hz).1, fun x _ ↦ by simpa using hp⟩

/-- `C s · edgePoly u a b c d = edgePoly u (s a) (s b) (s c) (s d)`. -/
private theorem ned_C_mul_edgePoly (u : Fin 8) (s a b c d : K) :
    C s * edgePoly u a b c d = edgePoly u (s * a) (s * b) (s * c) (s * d) := by
  simp only [edgePoly, map_mul]; ring

/-- **Declared move (a): an affine common pullback** (infinite `K`, `αδ ≠ 0`). Project-local. -/
theorem u0DeclEquiv_edgePoly_affine [Infinite K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    {a b c d α δ : K} (hdet : edgeDet a b c d ≠ 0) (hα : α ≠ 0) (hδ : δ ≠ 0) (β : K) :
    U0DeclEquiv (evalP (edgePoly u a b c d))
      (evalP (edgePoly u (a * α ^ 2) (α * (a * β + b * δ)) (α * (a * β + c * δ))
        (a * β ^ 2 + (b + c) * β * δ + d * δ ^ 2))) := by
  have hu7 := ned_ne_seven hu
  have h1 := u0DeclStep_cubePull_const (polyMA_edgePoly hu7 a b c d) (g := (α, β, 0, δ))
    (by simp [gdet, hα, hδ]) (ned_witness hu hdet hα)
  rw [cubePull_affine_edgePoly hu7] at h1
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
    (Relation.EqvGen.symm _ _ (ned_u0DeclEquiv_C_mul (polyMA_edgePoly hu7 _ _ _ _)
      (pow_ne_zero 6 hδ)))

/-- **Declared move (b): the reversal** `edgePoly u ∼ edgePoly (ρ u)` (any field, `u ∈ {4, 5, 6}`).
Project-local. -/
theorem u0DeclEquiv_edgePoly_rho {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) (a b c d : K) :
    U0DeclEquiv (evalP (edgePoly u a b c d)) (evalP (edgePoly (Symmetry.gen 2 u) a b c d)) := by
  rw [← rename_rho_edgePoly]
  have hP := polyMA_edgePoly (ned_ne_seven hu) a b c d
  have hP' : PolyMA (rename (Symmetry.gen 2) (edgePoly u a b c d)) := by
    rw [rename_rho_edgePoly]; exact polyMA_edgePoly (ned_ne_seven (ned_mem_rho hu)) a b c d
  exact Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP, multiAffine_evalP hP',
    Or.inr (Or.inr (Or.inl (by rw [← evalP_rename_gen_two])))⟩

/-- **Declared move (c): the twist** on sign-homogeneous edge polynomials (`b = c = 0` or
`a = d = 0`, any field). Project-local. -/
theorem u0DeclEquiv_edgePoly_twist {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) {a b c d : K}
    (h : (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0)) :
    U0DeclEquiv (evalP (edgePoly u a b c d)) (evalP (edgePoly u (-a) (-b) c d)) := by
  have hu7 := ned_ne_seven hu
  have hP := polyMA_edgePoly hu7 a b c d
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (polyMA_edgePoly hu7 _ _ _ _), Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
  · rw [twist_evalP_eq_evalP_cubePull hP,
      show (fun k ↦ ((checkerboard k : K), (0 : K), (0 : K), (1 : K))) = checkerMu from rfl,
      cubePull_checker_edgePoly hu]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, one_ne_zero, fun f ↦ by simp [evalP, edgePoly]⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, fun f ↦ by simp [evalP, edgePoly]; ring⟩

/-- An affine pullback with `δ = 1` followed by a scalar `s ≠ 0`: a declared equivalence that
keeps a nonzero edge determinant and the edge invariant. -/
private theorem ned_move [Infinite K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) {a b c d α s : K}
    (hdet : edgeDet a b c d ≠ 0) (hα : α ≠ 0) (β : K) (hs : s ≠ 0) :
    U0DeclEquiv (evalP (edgePoly u a b c d))
        (evalP (edgePoly u (s * (a * α ^ 2)) (s * (α * (a * β + b * 1)))
          (s * (α * (a * β + c * 1))) (s * (a * β ^ 2 + (b + c) * β * 1 + d * 1 ^ 2)))) ∧
      edgeDet (s * (a * α ^ 2)) (s * (α * (a * β + b * 1))) (s * (α * (a * β + c * 1)))
        (s * (a * β ^ 2 + (b + c) * β * 1 + d * 1 ^ 2)) ≠ 0 ∧
      edgeInv (s * (a * α ^ 2)) (s * (α * (a * β + b * 1))) (s * (α * (a * β + c * 1)))
        (s * (a * β ^ 2 + (b + c) * β * 1 + d * 1 ^ 2)) = edgeInv a b c d := by
  have hu7 := ned_ne_seven hu
  refine ⟨?_, ?_, ?_⟩
  · rw [← ned_C_mul_edgePoly]
    exact Relation.EqvGen.trans _ _ _ (u0DeclEquiv_edgePoly_affine hu hdet hα one_ne_zero β)
      (ned_u0DeclEquiv_C_mul (polyMA_edgePoly hu7 _ _ _ _) hs)
  · have e : edgeDet (s * (a * α ^ 2)) (s * (α * (a * β + b * 1))) (s * (α * (a * β + c * 1)))
        (s * (a * β ^ 2 + (b + c) * β * 1 + d * 1 ^ 2)) =
        s ^ 2 * (α ^ 2 * 1 ^ 2 * edgeDet a b c d) := by
      rw [← edgeDet_affine]; simp only [edgeDet]; ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 hs) (mul_ne_zero (by simp [hα]) hdet)
  · rw [edgeInv_smul hs, edgeInv_affine hdet hα one_ne_zero]

/-- A root of a quadratic over an algebraically closed field. -/
private theorem ned_exists_root [IsAlgClosed K] {a : K} (ha : a ≠ 0) (p q : K) :
    ∃ f : K, a * f ^ 2 + p * f + q = 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q)
    (by rw [Polynomial.degree_quadratic ha]; decide)
  exact ⟨x, by simpa [Polynomial.IsRoot] using hx⟩

private theorem ned_eqv_C_mul_edgePoly {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) {κ : K}
    (hκ : κ ≠ 0) (a b c d : K) :
    U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (edgePoly u a b c d)) :=
  Relation.EqvGen.symm _ _ (ned_u0DeclEquiv_C_mul (polyMA_edgePoly (ned_ne_seven hu) _ _ _ _) hκ)

/-- **Edge normal form (i)**: affine maps that are not translations (infinite `K`). -/
theorem u0DeclEquiv_edgePoly_affNF [Infinite K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    {b c d κ : K} (hdet : edgeDet 0 b c d ≠ 0) (hκ : κ ≠ 0) (h : ¬(c = -b ∧ d ≠ 0)) :
    U0DeclEquiv (evalP (C κ * edgePoly u 0 b c d)) (evalP (affNF (-c / b) u)) := by
  have hb : b ≠ 0 := fun h ↦ hdet (by simp [edgeDet, h])
  obtain ⟨hm, -, -⟩ := ned_move hu hdet one_ne_zero (-d / (b + c)) (inv_ne_zero hb)
  refine Relation.EqvGen.trans _ _ _ (ned_eqv_C_mul_edgePoly hu hκ _ _ _ _) ?_
  show U0DeclEquiv _ _
  rw [affNF]
  have hD : (b + c) * (-d / (b + c)) + d = 0 := by
    by_cases hbc : b + c = 0
    · have hd : d = 0 := by
        by_contra hd; exact h ⟨by linear_combination hbc, hd⟩
      rw [hbc, hd]; ring
    · field_simp; ring
  have e : edgePoly u 0 1 (-(-c / b)) 0 = edgePoly u (b⁻¹ * (0 * 1 ^ 2))
      (b⁻¹ * (1 * (0 * (-d / (b + c)) + b * 1))) (b⁻¹ * (1 * (0 * (-d / (b + c)) + c * 1)))
      (b⁻¹ * (0 * (-d / (b + c)) ^ 2 + (b + c) * (-d / (b + c)) * 1 + d * 1 ^ 2)) := by
    congr 1
    · ring
    · field_simp; ring
    · field_simp; ring
    · linear_combination (-b⁻¹) * hD
  rw [e]
  exact hm

/-- **Edge normal form (ii)**: translations (infinite `K`). -/
theorem u0DeclEquiv_edgePoly_transNF [Infinite K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    {b d κ : K} (hb : b ≠ 0) (hd : d ≠ 0) (hκ : κ ≠ 0) :
    U0DeclEquiv (evalP (C κ * edgePoly u 0 b (-b) d)) (evalP (transNF u)) := by
  have hdet : edgeDet 0 b (-b) d ≠ 0 := by simp [edgeDet, hb]
  obtain ⟨hm, -, -⟩ := ned_move hu hdet (div_ne_zero (neg_ne_zero.mpr hd) hb) 0
    (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hd)
  refine Relation.EqvGen.trans _ _ _ (ned_eqv_C_mul_edgePoly hu hκ _ _ _ _) ?_
  show U0DeclEquiv _ _
  rw [transNF]
  convert hm using 3 <;> field_simp <;> ring

/-- **Edge normal form (iii)**: non-affine maps with two fixed points (algebraically closed `K`). -/
theorem u0DeclEquiv_edgePoly_nonAffNF [IsAlgClosed K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    {a b c d κ : K} (ha : a ≠ 0) (hdet : edgeDet a b c d ≠ 0) (hκ : κ ≠ 0)
    (hdisc : (b - c) ^ 2 ≠ 4 * (a * d - b * c)) :
    ∃ l : K, l ≠ 0 ∧ l ≠ 1 ∧ (1 + l) ^ 2 / l = (b - c) ^ 2 / (a * d - b * c) ∧
      U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (nonAffNF l u)) := by
  obtain ⟨f, hf⟩ := ned_exists_root ha (b + c) d
  have hr : (2 * a * f + (b + c)) ^ 2 = (b - c) ^ 2 - 4 * (a * d - b * c) := by
    linear_combination (4 * a) * hf
  have hr0 : 2 * a * f + (b + c) ≠ 0 := fun h ↦ hdisc (by
    rw [h] at hr; linear_combination -hr)
  have hα : -(2 * a * f + (b + c)) / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hr0) ha
  generalize hαd : -(2 * a * f + (b + c)) / a = α at hα
  have hdet1 := edgeDet_affine a b c d α f 1
  have hD0 : a * f ^ 2 + (b + c) * f * 1 + d * 1 ^ 2 = 0 := by linear_combination hf
  have hsum : a * α ^ 2 + α * (a * f + b * 1) + α * (a * f + c * 1) = 0 := by
    rw [← hαd]; field_simp; ring
  have hBC : α * (a * f + b * 1) * (α * (a * f + c * 1)) ≠ 0 := by
    intro h0
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) (by simp : (1 : K) ^ 2 ≠ 0)) hdet
    rw [← hdet1]; simp only [edgeDet]; rw [hD0]; linear_combination -h0
  have hB : α * (a * f + b * 1) ≠ 0 := left_ne_zero_of_mul hBC
  have hC : α * (a * f + c * 1) ≠ 0 := right_ne_zero_of_mul hBC
  obtain ⟨hm, -, hinv⟩ := ned_move hu hdet hα f (inv_ne_zero hB)
  generalize hB' : α * (a * f + b * 1) = B at hm hinv hB hsum
  generalize hC' : α * (a * f + c * 1) = C₀ at hm hinv hC hsum
  rw [hD0, mul_zero] at hm hinv
  have hA1 : B⁻¹ * (a * α ^ 2) = -C₀ / B - 1 := by field_simp; linear_combination hsum
  have hB1 : B⁻¹ * B = 1 := inv_mul_cancel₀ hB
  have hC1 : B⁻¹ * C₀ = -(-C₀ / B) := by field_simp
  rw [hA1, hB1, hC1] at hm hinv
  have hl0 : -C₀ / B ≠ 0 := div_ne_zero (neg_ne_zero.mpr hC) hB
  have hl1 : -C₀ / B - 1 ≠ 0 := by
    rw [← hA1]; exact mul_ne_zero (inv_ne_zero hB) (mul_ne_zero ha (pow_ne_zero 2 hα))
  refine ⟨-C₀ / B, hl0, fun h ↦ hl1 (by rw [h]; ring), ?_, ?_⟩
  · have := congrArg (fun p : K × K × Bool ↦ p.2.1) hinv
    simp only [edgeInv, hl1, ha, ite_false] at this
    rw [← this]
    congr 1
    · ring
    · ring
  · exact Relation.EqvGen.trans _ _ _ (ned_eqv_C_mul_edgePoly hu hκ _ _ _ _) hm

/-- **Edge normal form (iv)**: parabolic maps (algebraically closed `K`). -/
theorem u0DeclEquiv_edgePoly_parNF [IsAlgClosed K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    {a b c d κ : K} (ha : a ≠ 0) (hdet : edgeDet a b c d ≠ 0) (hκ : κ ≠ 0)
    (hdisc : (b - c) ^ 2 = 4 * (a * d - b * c)) :
    U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (parNF u)) := by
  obtain ⟨f, hf⟩ := ned_exists_root ha (b + c) d
  have hr : (2 * a * f + (b + c)) ^ 2 = 0 := by
    linear_combination (4 * a) * hf + hdisc
  have hr0 : 2 * a * f + (b + c) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hr
  have hb : a * f + b ≠ 0 := by
    intro h0
    apply hdet
    obtain rfl : b = -(a * f) := by linear_combination h0
    obtain rfl : c = -(a * f) := by linear_combination hr0 - h0
    simp only [edgeDet]
    linear_combination a * hf
  have hα : (a * f + b) / a ≠ 0 := div_ne_zero hb ha
  have hB : (a * f + b) / a * (a * f + b * 1) ≠ 0 := mul_ne_zero hα (by simpa using hb)
  obtain ⟨hm, -, -⟩ := ned_move hu hdet hα f (inv_ne_zero hB)
  refine Relation.EqvGen.trans _ _ _ (ned_eqv_C_mul_edgePoly hu hκ _ _ _ _) ?_
  show U0DeclEquiv _ _
  have hD0 : a * f ^ 2 + (b + c) * f * 1 + d * 1 ^ 2 = 0 := by linear_combination hf
  have e : parNF u = edgePoly u (((a * f + b) / a * (a * f + b * 1))⁻¹ * (a * ((a * f + b) / a) ^ 2))
      (((a * f + b) / a * (a * f + b * 1))⁻¹ * ((a * f + b) / a * (a * f + b * 1)))
      (((a * f + b) / a * (a * f + b * 1))⁻¹ * ((a * f + b) / a * (a * f + c * 1)))
      (((a * f + b) / a * (a * f + b * 1))⁻¹ * (a * f ^ 2 + (b + c) * f * 1 + d * 1 ^ 2)) := by
    rw [hD0, parNF]
    have hc : a * f + c = -(a * f + b) := by linear_combination hr0
    congr 1
    · field_simp
    · field_simp
    · simp only [mul_one]; rw [hc]; field_simp
    · ring
  rw [e]
  exact hm

/-- **Edge normal forms** (algebraically closed `K`, `u ∈ {4, 5, 6}`, `ad - bc ≠ 0`, `κ ≠ 0`):
`κ · edgePoly u a b c d` is declared-equivalent to (i) `affNF (-c/b) u` if `a = 0` and not
(`c = -b` and `d ≠ 0`); (ii) `transNF u` if `a = 0`, `c = -b`, `d ≠ 0`; (iii) `nonAffNF λ u` for
some `λ ∉ {0, 1}` with `(1 + λ)²/λ = (b - c)²/(ad - bc)` if `a ≠ 0` and `(b - c)² ≠ 4(ad - bc)`;
(iv) `parNF u` if `a ≠ 0` and `(b - c)² = 4(ad - bc)`. Project-local. -/
theorem u0DeclEquiv_edgePoly_normal [IsAlgClosed K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    {a b c d κ : K} (hdet : edgeDet a b c d ≠ 0) (hκ : κ ≠ 0) :
    (a = 0 → ¬(c = -b ∧ d ≠ 0) →
      U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (affNF (-c / b) u))) ∧
    (a = 0 → c = -b → d ≠ 0 →
      U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (transNF u))) ∧
    (a ≠ 0 → (b - c) ^ 2 ≠ 4 * (a * d - b * c) →
      ∃ l : K, l ≠ 0 ∧ l ≠ 1 ∧ (1 + l) ^ 2 / l = (b - c) ^ 2 / (a * d - b * c) ∧
        U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (nonAffNF l u))) ∧
    (a ≠ 0 → (b - c) ^ 2 = 4 * (a * d - b * c) →
      U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (parNF u))) := by
  refine ⟨fun ha h ↦ ?_, fun ha hc hd ↦ ?_, fun ha h ↦ u0DeclEquiv_edgePoly_nonAffNF hu ha hdet hκ h,
    fun ha h ↦ u0DeclEquiv_edgePoly_parNF hu ha hdet hκ h⟩
  · subst ha; exact u0DeclEquiv_edgePoly_affNF hu hdet hκ h
  · subst ha hc
    have hb : b ≠ 0 := fun h ↦ hdet (by simp [edgeDet, h])
    exact u0DeclEquiv_edgePoly_transNF hu hb hd hκ

/-- `affNF m u ∼ affNF (-m) u` (the twist and a scalar step). -/
private theorem ned_eqv_aff_neg {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) (m : K) :
    U0DeclEquiv (evalP (affNF m u)) (evalP (affNF (-m) u)) := by
  have ht := u0DeclEquiv_edgePoly_twist hu (a := 0) (b := 1) (c := -m) (d := 0)
    (Or.inr ⟨rfl, rfl⟩)
  have e : edgePoly u (-0) (-1) (-m) 0 = C (-1) * affNF (-m) u := by
    rw [affNF, ned_C_mul_edgePoly]; congr 1 <;> ring
  rw [e] at ht
  exact Relation.EqvGen.trans _ _ _ ht (ned_eqv_C_mul_edgePoly hu (neg_ne_zero.mpr one_ne_zero) _ _ _ _)

/-- `nonAffNF λ u ∼ nonAffNF λ⁻¹ u` (the pullback `x ↦ 1 - x` and a scalar step). -/
private theorem ned_eqv_nonAff_inv [Infinite K] {u : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6) {l : K}
    (hl : l ≠ 0) : U0DeclEquiv (evalP (nonAffNF l u)) (evalP (nonAffNF l⁻¹ u)) := by
  have hdet : edgeDet (l - 1) 1 (-l) 0 ≠ 0 := by simp [edgeDet, hl]
  obtain ⟨hm, -, -⟩ := ned_move hu hdet (neg_ne_zero.mpr (one_ne_zero (α := K))) 1
    (neg_ne_zero.mpr (inv_ne_zero hl))
  have e : nonAffNF l⁻¹ u = edgePoly u (-l⁻¹ * ((l - 1) * (-1) ^ 2))
      (-l⁻¹ * (-1 * ((l - 1) * 1 + 1 * 1))) (-l⁻¹ * (-1 * ((l - 1) * 1 + -l * 1)))
      (-l⁻¹ * ((l - 1) * 1 ^ 2 + (1 + -l) * 1 * 1 + 0 * 1 ^ 2)) := by
    rw [nonAffNF]; congr 1 <;> field_simp <;> ring
  rw [e]
  exact hm

/-- Same slot, equal invariants: declared-equivalent (algebraically closed, characteristic zero). -/
private theorem ned_same_slot [IsAlgClosed K] [CharZero K] {u : Fin 8}
    (hu : u = 4 ∨ u = 5 ∨ u = 6) {a b c d a' b' c' d' : K} (hdet : edgeDet a b c d ≠ 0)
    (hdet' : edgeDet a' b' c' d' ≠ 0) (hinv : edgeInv a' b' c' d' = edgeInv a b c d) :
    U0DeclEquiv (evalP (edgePoly u a b c d)) (evalP (edgePoly u a' b' c' d')) := by
  have N := u0DeclEquiv_edgePoly_normal hu hdet (one_ne_zero (α := K))
  have N' := u0DeclEquiv_edgePoly_normal hu hdet' (one_ne_zero (α := K))
  simp only [C_1, one_mul] at N N'
  have join : ∀ X, U0DeclEquiv (evalP (edgePoly u a b c d)) X →
      U0DeclEquiv (evalP (edgePoly u a' b' c' d')) X →
      U0DeclEquiv (evalP (edgePoly u a b c d)) (evalP (edgePoly u a' b' c' d')) :=
    fun X h1 h2 ↦ Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  by_cases ha : a = 0
  · have ha' : a' = 0 := by
      by_contra ha'
      simp [edgeInv, ha, ha'] at hinv
    subst ha ha'
    simp only [edgeInv, ite_true, Prod.mk.injEq, true_and] at hinv
    obtain ⟨hsq, hflag⟩ := hinv
    have hflag' : (c' = -b' ∧ d' ≠ 0) ↔ (c = -b ∧ d ≠ 0) := by simpa using hflag
    by_cases ht : c = -b ∧ d ≠ 0
    · obtain ⟨hc', hd'⟩ := hflag'.2 ht
      obtain ⟨hc, hd⟩ := ht
      exact join _ (N.2.1 rfl hc hd) (N'.2.1 rfl hc' hd')
    · have ht' : ¬(c' = -b' ∧ d' ≠ 0) := fun h ↦ ht (hflag'.1 h)
      have h1 := N.1 rfl ht
      have h2 := N'.1 rfl ht'
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
      · have e2 : -c' / b' = -c / b := by rw [neg_div, neg_div, e]
        rw [e2] at h2
        exact join _ h1 h2
      · have e2 : -c' / b' = -(-c / b) := by rw [neg_div, neg_div, e]
        rw [e2] at h2
        exact Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ _ _ (ned_eqv_aff_neg hu _) (Relation.EqvGen.symm _ _ h2))
  · have ha' : a' ≠ 0 := by
      intro ha'
      simp [edgeInv, ha, ha'] at hinv
    simp only [edgeInv, ha, ha', ite_false, Prod.mk.injEq, true_and, and_true] at hinv
    have hD : a * d - b * c ≠ 0 := hdet
    have hD' : a' * d' - b' * c' ≠ 0 := hdet'
    have key : (b - c) ^ 2 = 4 * (a * d - b * c) ↔ (b' - c') ^ 2 = 4 * (a' * d' - b' * c') := by
      rw [← div_eq_iff hD, ← div_eq_iff hD', hinv]
    by_cases hp : (b - c) ^ 2 = 4 * (a * d - b * c)
    · exact join _ (N.2.2.2 ha hp) (N'.2.2.2 ha' (key.1 hp))
    · obtain ⟨l, hl0, -, hl, h1⟩ := N.2.2.1 ha hp
      obtain ⟨l', hl0', -, hl', h2⟩ := N'.2.2.1 ha' (fun h ↦ hp (key.2 h))
      have h3 : (1 + l') ^ 2 / l' = (1 + l) ^ 2 / l := by rw [hl, hl', hinv]
      rw [div_eq_div_iff hl0' hl0] at h3
      have hq : (l' - l) * (1 - l * l') = 0 := by linear_combination (-1 : K) * h3
      rcases mul_eq_zero.1 hq with e | e
      · rw [show l' = l by linear_combination e] at h2
        exact join _ h1 h2
      · rw [eq_inv_of_mul_eq_one_right (show l * l' = 1 by linear_combination -e)] at h2
        exact Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ _ _ (ned_eqv_nonAff_inv hu hl0) (Relation.EqvGen.symm _ _ h2))

/-- **Edge forms modulo the declared relation** (algebraically closed, characteristic zero):
for `u, u' ∈ {4, 5, 6}`, nonzero edge determinants and `κ, κ' ≠ 0`,
`κ · edgePoly u a b c d ∼ κ' · edgePoly u' a' b' c' d'` iff `u' ∈ {u, ρ u}` and the edge invariants
agree. Project-local; content-free edge strata only, not O2 or BHCC. -/
theorem u0DeclEquiv_edgePoly_iff [IsAlgClosed K] [CharZero K] {u u' : Fin 8}
    (hu : u = 4 ∨ u = 5 ∨ u = 6) (hu' : u' = 4 ∨ u' = 5 ∨ u' = 6) {a b c d a' b' c' d' κ κ' : K}
    (hdet : edgeDet a b c d ≠ 0) (hdet' : edgeDet a' b' c' d' ≠ 0) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) :
    U0DeclEquiv (evalP (C κ * edgePoly u a b c d)) (evalP (C κ' * edgePoly u' a' b' c' d')) ↔
      (u' = u ∨ u' = Symmetry.gen 2 u) ∧ edgeInv a' b' c' d' = edgeInv a b c d := by
  refine ⟨edgeInv_eq_of_u0DeclEquiv hu hu' hdet hdet' hκ hκ', fun ⟨hu'm, hinv⟩ ↦ ?_⟩
  have hmid : U0DeclEquiv (evalP (edgePoly u a b c d)) (evalP (edgePoly u' a' b' c' d')) := by
    have hs := ned_same_slot hu hdet hdet' hinv
    rcases hu'm with rfl | rfl
    · exact hs
    · exact Relation.EqvGen.trans _ _ _ hs (u0DeclEquiv_edgePoly_rho hu _ _ _ _)
  exact Relation.EqvGen.trans _ _ _ (ned_eqv_C_mul_edgePoly hu hκ _ _ _ _)
    (Relation.EqvGen.trans _ _ _ hmid
      (Relation.EqvGen.symm _ _ (ned_eqv_C_mul_edgePoly hu' hκ' _ _ _ _)))

private theorem ned_affNF_eq (m : K) (u : Fin 8) : affNF m u = C 1 * edgePoly u 0 1 (-m) 0 := by
  rw [C_1, one_mul, affNF]

private theorem ned_nonAffNF_eq (l : K) (u : Fin 8) :
    nonAffNF l u = C 1 * edgePoly u (l - 1) 1 (-l) 0 := by
  rw [C_1, one_mul, nonAffNF]

/-- **The declared classes of affine edge normal forms** (algebraically closed, characteristic
zero, `m, m' ≠ 0`): `affNF m u ∼ affNF m' u'` iff `u' ∈ {u, ρ u}` and `m' = ± m`. Project-local. -/
theorem u0DeclEquiv_affNF_iff [IsAlgClosed K] [CharZero K] {u u' : Fin 8}
    (hu : u = 4 ∨ u = 5 ∨ u = 6) (hu' : u' = 4 ∨ u' = 5 ∨ u' = 6) {m m' : K} (hm : m ≠ 0)
    (hm' : m' ≠ 0) :
    U0DeclEquiv (evalP (affNF m u)) (evalP (affNF m' u')) ↔
      (u' = u ∨ u' = Symmetry.gen 2 u) ∧ (m' = m ∨ m' = -m) := by
  rw [ned_affNF_eq, ned_affNF_eq, u0DeclEquiv_edgePoly_iff hu hu' (by simp [edgeDet, hm])
    (by simp [edgeDet, hm']) one_ne_zero one_ne_zero]
  simp only [edgeInv, ite_true, div_one, neg_sq, ne_eq, not_true_eq_false, and_false,
    decide_false, Prod.mk.injEq, true_and, and_true]
  rw [sq_eq_sq_iff_eq_or_eq_neg]

/-- **The declared classes of non-affine edge normal forms** (algebraically closed,
characteristic zero, `λ, λ' ∉ {0, 1}`): `nonAffNF λ u ∼ nonAffNF λ' u'` iff `u' ∈ {u, ρ u}` and
`λ' ∈ {λ, λ⁻¹}`. Project-local. -/
theorem u0DeclEquiv_nonAffNF_iff [IsAlgClosed K] [CharZero K] {u u' : Fin 8}
    (hu : u = 4 ∨ u = 5 ∨ u = 6) (hu' : u' = 4 ∨ u' = 5 ∨ u' = 6) {l l' : K} (hl0 : l ≠ 0)
    (hl1 : l ≠ 1) (hl0' : l' ≠ 0) (hl1' : l' ≠ 1) :
    U0DeclEquiv (evalP (nonAffNF l u)) (evalP (nonAffNF l' u')) ↔
      (u' = u ∨ u' = Symmetry.gen 2 u) ∧ (l' = l ∨ l' = l⁻¹) := by
  rw [ned_nonAffNF_eq, ned_nonAffNF_eq, u0DeclEquiv_edgePoly_iff hu hu' (by simp [edgeDet, hl0])
    (by simp [edgeDet, hl0']) one_ne_zero one_ne_zero]
  have h1 : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have h1' : l' - 1 ≠ 0 := sub_ne_zero.mpr hl1'
  simp only [edgeInv, h1, h1', ite_false, Prod.mk.injEq, true_and, and_true]
  refine and_congr_right fun _ ↦ ?_
  have e : ∀ x : K, (1 - -x) ^ 2 / ((x - 1) * 0 - 1 * -x) = (1 + x) ^ 2 / x := fun x ↦ by
    congr 1 <;> ring
  rw [e, e, div_eq_div_iff hl0' hl0]
  constructor
  · intro h3
    have hq : (l' - l) * (1 - l * l') = 0 := by linear_combination (-1 : K) * h3
    rcases mul_eq_zero.1 hq with e | e
    · exact Or.inl (by linear_combination e)
    · exact Or.inr (eq_inv_of_mul_eq_one_right (by linear_combination -e))
  · rintro (rfl | rfl)
    · rfl
    · field_simp; ring

/-- **The four edge kinds are pairwise inequivalent** (characteristic zero, `m ≠ 0`,
`λ ∉ {0, 1}`): no two of `affNF m u`, `transNF u'`, `nonAffNF λ u'`, `parNF u'` are
declared-equivalent. Project-local. -/
theorem not_u0DeclEquiv_edge_kinds [CharZero K] {u u' : Fin 8} (hu : u = 4 ∨ u = 5 ∨ u = 6)
    (hu' : u' = 4 ∨ u' = 5 ∨ u' = 6) {m l : K} (hm : m ≠ 0) (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    ¬U0DeclEquiv (evalP (affNF m u)) (evalP (transNF (K := K) u')) ∧
    ¬U0DeclEquiv (evalP (affNF m u)) (evalP (nonAffNF l u')) ∧
    ¬U0DeclEquiv (evalP (affNF m u)) (evalP (parNF (K := K) u')) ∧
    ¬U0DeclEquiv (evalP (transNF (K := K) u)) (evalP (nonAffNF l u')) ∧
    ¬U0DeclEquiv (evalP (transNF (K := K) u)) (evalP (parNF (K := K) u')) ∧
    ¬U0DeclEquiv (evalP (nonAffNF l u)) (evalP (parNF (K := K) u')) := by
  have dA : edgeDet (0 : K) 1 (-m) 0 ≠ 0 := by simp [edgeDet, hm]
  have dT : edgeDet (0 : K) 1 (-1) (-1) ≠ 0 := by simp [edgeDet]
  have dN : edgeDet (l - 1) 1 (-l) 0 ≠ 0 := by simp [edgeDet, hl0]
  have dP : edgeDet (1 : K) 1 (-1) 0 ≠ 0 := by simp [edgeDet]
  have h1 : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have eA : affNF m u = C 1 * edgePoly u 0 1 (-m) 0 := ned_affNF_eq m u
  have eT : ∀ v : Fin 8, transNF v = C (1 : K) * edgePoly v 0 1 (-1) (-1) := fun v ↦ by
    rw [C_1, one_mul, transNF]
  have eN : ∀ v : Fin 8, nonAffNF l v = C 1 * edgePoly v (l - 1) 1 (-l) 0 :=
    fun v ↦ ned_nonAffNF_eq l v
  have eP : ∀ v : Fin 8, parNF v = C (1 : K) * edgePoly v 1 1 (-1) 0 := fun v ↦ by
    rw [C_1, one_mul, parNF]
  have F := fun {a b c d a' b' c' d' : K} {v v' : Fin 8} (hv : v = 4 ∨ v = 5 ∨ v = 6)
      (hv' : v' = 4 ∨ v' = 5 ∨ v' = 6) (hd : edgeDet a b c d ≠ 0) (hd' : edgeDet a' b' c' d' ≠ 0)
      (h : U0DeclEquiv (evalP (C 1 * edgePoly v a b c d)) (evalP (C 1 * edgePoly v' a' b' c' d'))) ↦
    (edgeInv_eq_of_u0DeclEquiv hv hv' hd hd' one_ne_zero one_ne_zero h).2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [eA, eT] at h
    have := F hu hu' dA dT h
    simp [edgeInv] at this
  · rw [eA, eN] at h
    have := F hu hu' dA dN h
    simp [edgeInv, h1] at this
  · rw [eA, eP] at h
    have := F hu hu' dA dP h
    simp [edgeInv] at this
  · rw [eT, eN] at h
    have := F hu hu' dT dN h
    simp [edgeInv, h1] at this
  · rw [eT, eP] at h
    have := F hu hu' dT dP h
    simp [edgeInv] at this
  · rw [eN, eP] at h
    have := F hu hu' dN dP h
    simp only [edgeInv, h1, one_ne_zero, ite_false, Prod.mk.injEq, true_and, and_true] at this
    have e4 : (1 - -1 : K) ^ 2 / (1 * 0 - 1 * -1) = 4 := by norm_num
    have el : (1 - -l) ^ 2 / ((l - 1) * 0 - 1 * -l) = (1 + l) ^ 2 / l := by congr 1 <;> ring
    rw [e4, el, eq_div_iff hl0] at this
    have hsq : (l - 1) ^ 2 = 0 := by linear_combination -this
    exact h1 (pow_eq_zero_iff two_ne_zero |>.mp hsq)

end EdgeDecl

/-! ## Project-local Mathlib supplement — the vertex stratum modulo the declared relation -/

section VertexDecl

/-- **Vertex forms form one declared class** (infinite `K`): every `VertexForm R`
(`R = l X₇ + m`, `l ≠ 0`) is declared-equivalent to `X₇`. Project-local. -/
theorem u0DeclEquiv_vertexForm [Infinite K] {R : MvPolynomial (Fin 8) K} (h : VertexForm R) :
    U0DeclEquiv (evalP R) (evalP (X 7)) := by
  obtain ⟨l, m, hl, rfl⟩ := h
  have eX : (X 7 : MvPolynomial (Fin 8) K) = edgePoly 4 0 1 0 0 := by
    simp [edgePoly]
  have hX : PolyMA (X 7 : MvPolynomial (Fin 8) K) := by
    rw [eX]; exact polyMA_edgePoly (by decide) _ _ _ _
  have hpull : cubePull (X 7 : MvPolynomial (Fin 8) K) (fun _ ↦ ((1 : K), m / l, (0 : K), (1 : K))) =
      X 7 + C (m / l) := by
    rw [eX, cubePull_affine_edgePoly (by decide)]
    simp [edgePoly]
  obtain ⟨g, hg0, hg⟩ := genericAgree_of_vertexForm (K := K) (R := X 7)
    ⟨1, 0, one_ne_zero, by simp⟩
  obtain ⟨z, hz⟩ := ned_exists_eval_ne_zero hg0
  have hstep := u0DeclStep_cubePull_const hX (g := ((1 : K), m / l, (0 : K), (1 : K)))
    (by simp [gdet]) ⟨initialOfCoords z, (hg z hz).1, fun x _ ↦ by simp⟩
  rw [hpull] at hstep
  have hP : PolyMA (X 7 + C (m / l) : MvPolynomial (Fin 8) K) := by
    rw [← hpull]; exact polyMA_cubePull _ _
  have hsc := ned_u0DeclEquiv_C_mul hP hl
  have e : (C l * (X 7 + C (m / l)) : MvPolynomial (Fin 8) K) = C l * X 7 + C m := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ m hl]
  rw [e] at hsc
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsc)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))

end VertexDecl

end

end IntegrableSystems.CubeType
