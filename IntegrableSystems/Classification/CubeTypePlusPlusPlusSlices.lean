module

public import IntegrableSystems.Classification.CubeTypeMinusPlusPlusClassification
public import IntegrableSystems.Classification.MiwaCube

/-!
# The class `(+++)`: cross-only exclusion of the homogeneous slices of degree 2, 3, 5, 6

For `(+++)`-signed coefficient vectors (`Signed ![false, false, false]`), homogeneous of degree
`2`, `3`, `5` or `6`, cross vanishing (`MppCrossVanish`, the vanishing of `C₀ⱼ` at every point;
the predicate carries no symmetry hypothesis) forces the vector to be zero in characteristic `0`.

* the quadratic and cubic orbit sums `pppQuadratic`, `pppCubic` (explicit `X/Y` formulas), their
  coefficient vectors and explicit homogenizations (`homog_pppQuadratic`, `homog_pppCubic`);
* HC2: `pppQuadratic_eq_zero_of_cross`; HC3: `pppCubic_eq_zero_of_cross`;
* the bridge `ppp_residual_two`, `ppp_residual_three` and `ppp_homog_eq_zero` (`n ∈ {2,3,5,6}`);
* a relabelling obstruction `cv_not_preserved_by_gen_one`: `miwa 1 (-1) 1 (-1)` has cross
  vanishing, its relabelling by `gen 1` does not;
* the quartic slice `pppQuartic`, `homog_pppQuartic`, the translation expansions
  `pppCubic_translate`, `pppQuartic_translate`, the translation-invariant family `pppQuarticI`
  (`pppQuarticI_translate`), its probes `pppQuarticI_probes` and case split
  `pppQuarticI_cross_cases`;
* HC4 on the family `I(A, C, D)`: the plane/ray probes at `pppZW`, `pppZT`, `pppZR2`, `pppZR3`,
  `pppZ2`, `pppZ3` and `pppQuarticI_eq_zero_of_cross`;
* HC4 for zero-diagonal quartics (`8A + 6B + 24C + 24D + 6E + 2F = 0`):
  `pppQuartic_eq_zero_of_cross_of_diag` (translate by `1`, HC2 and HC3 on the low parts, then `I`);
* two further quartic probes `pppQuartic_N_cross` (at `pppZN`, all six coefficients) and the
  exclusion of the line `H(c, f)` (`pppQuartic_H_eq_zero_of_cross`).

Scope: `(+++)` homogeneous slices of degree 2, 3, 5, 6, and HC4 on the family `I` and on
zero-diagonal quartics only. HC4 for quartics with nonzero diagonal (the known survivor
`F (∏ X + ∏ Y)` among them), the ends/root analysis, the `(+++)` cover, O2 and BHCC are open.
No generic agreement is transported along any gauge.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine IntegrableSystems.CubeType.Symmetry
open SymmetricOctic (lowerVecVal)

/-! ## Project-local Mathlib supplement — the `(+++)` quadratic and cubic orbit sums -/

section Defs

variable {K : Type*} [Field K]

/-- Edge orbit sum `E = e₁(X) e₁(Y) − ∑ X_i Y_i` (12 terms). -/
def pppE (f : Fin 8 → K) : K := mppEX f 1 * mppEY f 1 - ∑ i, mppX f i * mppY f i

/-- Face-diagonal orbit sum `F = e₂(X) + e₂(Y)` (12 terms). -/
def pppF (f : Fin 8 → K) : K := mppEX f 2 + mppEY f 2

/-- Antipodal orbit sum `O = ∑ X_i Y_i` (4 terms). -/
def pppO (f : Fin 8 → K) : K := ∑ i, mppX f i * mppY f i

/-- **The `(+++)` quadratic slice** `a E + b F + c O`. -/
def pppQuadratic (a b c : K) (f : Fin 8 → K) : K := a * pppE f + b * pppF f + c * pppO f

/-- Orbit sum `V = ∑_{i<j} X_i X_j (Y_i + Y_j) + (X ↔ Y)` of the triangles with distances
`(1,2,3)` (24 terms), written as `∑_i X_i Y_i (e₁(X) − X_i + e₁(Y) − Y_i)`. -/
def pppV (f : Fin 8 → K) : K :=
  ∑ i, mppX f i * mppY f i * (mppEX f 1 - mppX f i + (mppEY f 1 - mppY f i))

/-- Orbit sum `U = ∑_{i<j} X_i X_j ∑_{k ∉ {i,j}} Y_k + (X ↔ Y)` of the triangles with
distances `(1,1,2)` (24 terms), written as `e₂(X) e₁(Y) + e₁(X) e₂(Y) − V`. -/
def pppU (f : Fin 8 → K) : K := mppEX f 2 * mppEY f 1 + mppEX f 1 * mppEY f 2 - pppV f

/-- Orbit sum `W = e₃(X) + e₃(Y)` of the triangles with distances `(2,2,2)` (8 terms). -/
def pppW (f : Fin 8 → K) : K := mppEX f 3 + mppEY f 3

/-- **The `(+++)` cubic slice** `a U + b V + c W`. -/
def pppCubic (a b c : K) (f : Fin 8 → K) : K := a * pppU f + b * pppV f + c * pppW f

end Defs

/-- The monomials of the six orbit sums `E, F, O, U, V, W` (generated from the `pppTable`
orbits of `{0,1}, {0,4}, {0,7}, {0,1,2}, {0,1,6}, {0,4,5}`; checked by `ring` in
`residual_pppQ2Coeff`, `residual_pppQ3Coeff`). -/
def pppTerms : Fin 6 → List (Finset (Fin 8) × ℤ) :=
  ![[({0, 1}, 1), ({0, 2}, 1), ({0, 3}, 1), ({1, 4}, 1), ({1, 5}, 1), ({2, 4}, 1), ({2, 6}, 1), ({3, 5}, 1), ({3, 6}, 1), ({4, 7}, 1), ({5, 7}, 1), ({6, 7}, 1)],
    [({0, 4}, 1), ({0, 5}, 1), ({0, 6}, 1), ({1, 2}, 1), ({1, 3}, 1), ({1, 7}, 1), ({2, 3}, 1), ({2, 7}, 1), ({3, 7}, 1), ({4, 5}, 1), ({4, 6}, 1), ({5, 6}, 1)],
    [({0, 7}, 1), ({1, 6}, 1), ({2, 5}, 1), ({3, 4}, 1)],
    [({0, 1, 2}, 1), ({0, 1, 3}, 1), ({0, 1, 4}, 1), ({0, 1, 5}, 1), ({0, 2, 3}, 1), ({0, 2, 4}, 1), ({0, 2, 6}, 1), ({0, 3, 5}, 1), ({0, 3, 6}, 1), ({1, 2, 4}, 1), ({1, 3, 5}, 1), ({1, 4, 5}, 1), ({1, 4, 7}, 1), ({1, 5, 7}, 1), ({2, 3, 6}, 1), ({2, 4, 6}, 1), ({2, 4, 7}, 1), ({2, 6, 7}, 1), ({3, 5, 6}, 1), ({3, 5, 7}, 1), ({3, 6, 7}, 1), ({4, 5, 7}, 1), ({4, 6, 7}, 1), ({5, 6, 7}, 1)],
    [({0, 1, 6}, 1), ({0, 1, 7}, 1), ({0, 2, 5}, 1), ({0, 2, 7}, 1), ({0, 3, 4}, 1), ({0, 3, 7}, 1), ({0, 4, 7}, 1), ({0, 5, 7}, 1), ({0, 6, 7}, 1), ({1, 2, 5}, 1), ({1, 2, 6}, 1), ({1, 3, 4}, 1), ({1, 3, 6}, 1), ({1, 4, 6}, 1), ({1, 5, 6}, 1), ({1, 6, 7}, 1), ({2, 3, 4}, 1), ({2, 3, 5}, 1), ({2, 4, 5}, 1), ({2, 5, 6}, 1), ({2, 5, 7}, 1), ({3, 4, 5}, 1), ({3, 4, 6}, 1), ({3, 4, 7}, 1)],
    [({0, 4, 5}, 1), ({0, 4, 6}, 1), ({0, 5, 6}, 1), ({1, 2, 3}, 1), ({1, 2, 7}, 1), ({1, 3, 7}, 1), ({2, 3, 7}, 1), ({4, 5, 6}, 1)]]

section Coeff

variable {A : Type*} [CommRing A]

/-- The explicit homogenized `(+++)` quadratic form (each monomial `∏_{i∈S} x_i` becomes
`∏_{i∈S} n_i ∏_{i∉S} e_i`), over any ring. -/
def pppQ2H (a b c : A) (n e : Fin 8 → A) : A :=
  a * (n 0 * n 1 * e 2 * e 3 * e 4 * e 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * e 5 * e 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * e 5 * e 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * e 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      e 0 * e 1 * e 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * e 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * e 4 * e 5 * n 6 * n 7) +
  b * (n 0 * e 1 * e 2 * e 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * e 1 * e 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * e 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * e 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * e 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * e 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      e 0 * e 1 * e 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * e 2 * e 3 * e 4 * n 5 * n 6 * e 7) +
  c * (n 0 * e 1 * e 2 * e 3 * e 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * e 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * e 5 * e 6 * e 7)

/-- The explicit homogenized `(+++)` cubic form, over any ring. -/
def pppQ3H (a b c : A) (n e : Fin 8 → A) : A :=
  a * (n 0 * n 1 * n 2 * e 3 * e 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * n 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * e 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * e 1 * e 2 * n 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * n 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * n 4 * e 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * e 4 * n 5 * n 6 * n 7) +
  b * (n 0 * n 1 * e 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * n 5 * e 6 * e 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * e 5 * e 6 * n 7) +
  c * (n 0 * e 1 * e 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * e 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      n 0 * e 1 * e 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * n 4 * n 5 * n 6 * e 7)

/-- Summation against an `ofList` coefficient function. -/
private theorem sum_ofList_mul (L : List (Finset (Fin 8) × ℤ)) (g : Finset (Fin 8) → A) :
    ∑ S : Finset (Fin 8), ((ofList L S : ℤ) : A) * g S = (L.map fun p ↦ (p.2 : A) * g p.1).sum := by
  induction L with
  | nil => simp [ofList]
  | cons p L ih =>
    simp only [ofList, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    rw [← ih]
    simp only [add_mul, Finset.sum_add_distrib, apply_ite (Int.cast (R := A)), Int.cast_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem prod_mem_compl (S : Finset (Fin 8)) (n e : Fin 8 → A) :
    (∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, e i = ∏ i, if i ∈ S then n i else e i := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

end Coeff

section CoeffK

variable {K : Type*} [Field K]

/-- The coefficient vector of `pppQuadratic a b c`. -/
def pppQ2Coeff (a b c : K) : Coefficients (Fin 8) K := fun S ↦
  a * (ofList (pppTerms 0) S : K) + b * (ofList (pppTerms 1) S : K) +
    c * (ofList (pppTerms 2) S : K)

/-- The coefficient vector of `pppCubic a b c`. -/
def pppQ3Coeff (a b c : K) : Coefficients (Fin 8) K := fun S ↦
  a * (ofList (pppTerms 3) S : K) + b * (ofList (pppTerms 4) S : K) +
    c * (ofList (pppTerms 5) S : K)

private theorem residual_three (a b c : K) (L₀ L₁ L₂ : List (Finset (Fin 8) × ℤ))
    (f : Fin 8 → K) :
    residual (fun S ↦ a * (ofList L₀ S : K) + b * (ofList L₁ S : K) + c * (ofList L₂ S : K)) f =
      a * (L₀.map fun p ↦ (p.2 : K) * ∏ i ∈ p.1, f i).sum +
        b * (L₁.map fun p ↦ (p.2 : K) * ∏ i ∈ p.1, f i).sum +
        c * (L₂.map fun p ↦ (p.2 : K) * ∏ i ∈ p.1, f i).sum := by
  rw [← residual_ofList, ← residual_ofList, ← residual_ofList]
  simp only [residual, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- **`pppQ2Coeff a b c` represents `pppQuadratic a b c`.** -/
theorem residual_pppQ2Coeff (a b c : K) (f : Fin 8 → K) :
    residual (pppQ2Coeff a b c) f = pppQuadratic a b c f := by
  refine (residual_three a b c (pppTerms 0) (pppTerms 1) (pppTerms 2) f).trans ?_
  simp [pppTerms, Finset.prod_insert, pppQuadratic, pppE, pppF, pppO, mppEX, mppEY, esymm4,
    mppX, mppY, Fin.sum_univ_four]
  ring

/-- **`pppQ3Coeff a b c` represents `pppCubic a b c`.** -/
theorem residual_pppQ3Coeff (a b c : K) (f : Fin 8 → K) :
    residual (pppQ3Coeff a b c) f = pppCubic a b c f := by
  refine (residual_three a b c (pppTerms 3) (pppTerms 4) (pppTerms 5) f).trans ?_
  simp [pppTerms, Finset.prod_insert, pppCubic, pppU, pppV, pppW, mppEX, mppEY, esymm4,
    mppX, mppY, Fin.sum_univ_four]
  ring

private theorem homogC_three (a b c : K) (L₀ L₁ L₂ : List (Finset (Fin 8) × ℤ))
    (n e : Fin 8 → K) :
    homogC (fun S ↦ a * (ofList L₀ S : K) + b * (ofList L₁ S : K) + c * (ofList L₂ S : K)) n e =
      a * (L₀.map fun p ↦ (p.2 : K) * ∏ i, if i ∈ p.1 then n i else e i).sum +
        b * (L₁.map fun p ↦ (p.2 : K) * ∏ i, if i ∈ p.1 then n i else e i).sum +
        c * (L₂.map fun p ↦ (p.2 : K) * ∏ i, if i ∈ p.1 then n i else e i).sum := by
  simp only [homogC, prod_mem_compl]
  set g : Finset (Fin 8) → K := fun S ↦ ∏ i, if i ∈ S then n i else e i
  rw [← sum_ofList_mul L₀ g, ← sum_ofList_mul L₁ g, ← sum_ofList_mul L₂ g]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rfl

/-- **Homogenization of the quadratic slice**: `homog (pppQuadratic a b c) = pppQ2H a b c`. -/
theorem homog_pppQuadratic (a b c : K) :
    homog (A := K) (pppQuadratic a b c) = pppQ2H a b c := by
  funext n e
  rw [show pppQuadratic a b c = residual (pppQ2Coeff a b c) from
    funext fun f ↦ (residual_pppQ2Coeff a b c f).symm, homog_residual]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine (homogC_three a b c (pppTerms 0) (pppTerms 1) (pppTerms 2) n e).trans ?_
  simp [pppTerms, Fin.prod_univ_eight, pppQ2H]
  ring

/-- **Homogenization of the cubic slice**: `homog (pppCubic a b c) = pppQ3H a b c`. -/
theorem homog_pppCubic (a b c : K) :
    homog (A := K) (pppCubic a b c) = pppQ3H a b c := by
  funext n e
  rw [show pppCubic a b c = residual (pppQ3Coeff a b c) from
    funext fun f ↦ (residual_pppQ3Coeff a b c f).symm, homog_residual]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine (homogC_three a b c (pppTerms 3) (pppTerms 4) (pppTerms 5) n e).trans ?_
  simp [pppTerms, Fin.prod_univ_eight, pppQ3H]
  ring

end CoeffK

section Probes

variable {K : Type*} [Field K]

/-- The probe point `S(t) = (0; 1, 1, 1, t; 0, …, 0)`. -/
def pppS (t : K) : Fin 11 → K := ![0, 1, 1, 1, t, 0, 0, 0, 0, 0, 0]

/-- The probe point `R = (1; 1, 1, 1, 0; 1, …, 1)`. -/
def pppR : Fin 11 → K := ![1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1]

/-- The probe point `T(t) = (1; 1, 0, 0, 0; t, 0, …, 0)`. -/
def pppT (t : K) : Fin 11 → K := ![1, 1, 0, 0, 0, t, 0, 0, 0, 0, 0]

/-- The probe point `P = (1; 1, 1, 1, 1; 0, 0, 0, 0, 1, 1)`. -/
def pppP : Fin 11 → K := ![1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1]

/-- The probe point `J(t) = (1; 1, 1, 1, 1; t, 0, …, 0)`. -/
def pppJ (t : K) : Fin 11 → K := ![1, 1, 1, 1, 1, t, 0, 0, 0, 0, 0]

/-- The probe point `Z₃ = (0; 0, 1, 2, 3; 0, 1, 1, 2, 1, 0)`. -/
def pppZ3 : Fin 11 → K := ![0, 0, 1, 2, 3, 0, 1, 1, 2, 1, 0]

theorem pppQuadratic_Rb_cross [Infinite K] (b : K) :
    eval pppR (crossPoly (pppQuadratic 0 b 0) 0 3) = -3888 * b ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_pppQuadratic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, pppQ2H]
  simp [pppR]
  ring

/-- **Quadratic probe** at `S(t)`. -/
theorem pppQuadratic_star_cross [Infinite K] (a b c t : K) :
    eval (pppS t) (crossPoly (pppQuadratic a b c) 0 3) =
      9 * b ^ 7 * (t + 2) ^ 2 * (t ^ 2 - 1) *
        (c * (t + 2) * (3 * t + 1) - a * (2 * t + 1) * (5 * t + 7)) := by
  rw [eval_crossPoly_eq_crossG, homog_pppQuadratic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    pppQ2H]
  simp [pppS]
  ring

/-- **Quadratic probe** at `R`, the edge sum. -/
theorem pppQuadratic_Ra_cross [Infinite K] (a : K) :
    eval pppR (crossPoly (pppQuadratic a 0 0) 0 3) = -13122 * a ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_pppQuadratic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    pppQ2H]
  simp [pppR]
  ring

/-- **Quadratic probe** at `T(t)`. -/
theorem pppQuadratic_T_cross [Infinite K] (a c t : K) :
    eval (pppT t) (crossPoly (pppQuadratic a 0 c) 0 2) =
      2 * a ^ 4 * c ^ 2 * (c + a * t) * t * (1 + t) * (2 * c + (c + a) * t) := by
  rw [eval_crossPoly_eq_crossG, homog_pppQuadratic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    pppQ2H]
  simp [pppT]
  ring

/-- **Quadratic probe** at `P`, the antipodal sum. -/
theorem pppQuadratic_P_cross [Infinite K] (c : K) :
    eval pppP (crossPoly (pppQuadratic 0 0 c) 0 3) = 2 * c ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_pppQuadratic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal,
    pppQ2H]
  simp [pppP]
  ring

/-- **Cubic probe** at `S(t)`. -/
theorem pppCubic_star_cross [Infinite K] (a b c t : K) :
    eval (pppS t) (crossPoly (pppCubic a b c) 0 3) =
      2 * c ^ 7 * t ^ 3 * (1 + 3 * t) * (1 - t) * (a * (7 * t + 3) - 2 * b * (1 + 2 * t)) := by
  rw [eval_crossPoly_eq_crossG, homog_pppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, pppQ3H]
  simp [pppS]
  ring

/-- **Cubic probe** at `R`, the `W` sum. -/
theorem pppCubic_R_cross [Infinite K] (c : K) :
    eval pppR (crossPoly (pppCubic 0 0 c) 0 3) = 600 * c ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_pppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, pppQ3H]
  simp [pppR]
  ring

/-- **Cubic probe** at `R`, the `U, V` sums. -/
theorem pppCubic_Rab_cross [Infinite K] (a b : K) :
    eval pppR (crossPoly (pppCubic a b 0) 0 3) = 17640 * (a + b) ^ 7 * (106 * a + 89 * b) := by
  rw [eval_crossPoly_eq_crossG, homog_pppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, pppQ3H]
  simp [pppR]
  ring

/-- **Cubic probe** at `J(t)`, `F = 2a³ + 6a²b − 4ab² − 3b³`. -/
theorem pppCubic_J_cross [Infinite K] (a b t : K) :
    eval (pppJ t) (crossPoly (pppCubic a b 0) 0 2) =
      27 * a * b * (a + b) ^ 2 * t * (3 + 5 * t) * (3 * (a - b) + (a + b) * t) *
        (9 * a * b * (a - b) + (2 * a ^ 3 + 6 * a ^ 2 * b - 4 * a * b ^ 2 - 3 * b ^ 3) * t) := by
  rw [eval_crossPoly_eq_crossG, homog_pppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, pppQ3H]
  simp [pppJ]
  ring

/-- **Cubic probe** at `Z₃` on the line `b = −a`. -/
theorem pppCubic_Z3_cross [Infinite K] (a : K) :
    eval pppZ3 (crossPoly (pppCubic a (-a) 0) 0 1) = -10532748 * a ^ 8 := by
  rw [eval_crossPoly_eq_crossG, homog_pppCubic]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal, pppQ3H]
  simp [pppZ3]
  ring

end Probes

/-! ## HC2 and HC3 for `(+++)` -/

section HC

variable {K : Type*} [Field K]

private theorem ppp_zero_of_mul_pow {u x : K} {k : ℕ} (hu : u ≠ 0) (h : u * x ^ k = 0) :
    x = 0 :=
  pow_eq_zero_iff'.mp ((mul_eq_zero.mp h).resolve_left hu) |>.1

private theorem ppp_zero_of_mul [CharZero K] {x : K} {m : ℕ} (hm : m ≠ 0)
    (h : (m : K) * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm)

/-- **HC2 for `(+++)`** (characteristic `0`): if `pppQuadratic a b c` has cross vanishing then
`a = b = c = 0`. -/
theorem pppQuadratic_eq_zero_of_cross [CharZero K] {a b c : K}
    (h : MppCrossVanish (pppQuadratic a b c)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hb : b = 0 := by
    by_contra hb
    have hb7 : b ^ 7 ≠ 0 := pow_ne_zero _ hb
    have h0 := pppQuadratic_star_cross a b c 0
    have h2 := pppQuadratic_star_cross a b c 2
    rw [h] at h0 h2
    have e0 : 2 * c - 7 * a = 0 := by
      have : (-36 * b ^ 7) * (2 * c - 7 * a) = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hb7)
    have e2 : 28 * c - 85 * a = 0 := by
      have : (432 * b ^ 7) * (28 * c - 85 * a) = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hb7)
    have ha : a = 0 := ppp_zero_of_mul (m := 13) (by norm_num) (by
      push_cast; linear_combination e2 - 14 * e0)
    have hc : c = 0 := ppp_zero_of_mul (m := 2) (by norm_num) (by
      push_cast; linear_combination e0 + 7 * ha)
    subst ha hc
    have hR := pppQuadratic_Rb_cross b
    rw [h] at hR
    exact hb (ppp_zero_of_mul_pow (by norm_num : (-3888 : K) ≠ 0) hR.symm)
  subst hb
  by_cases ha : a = 0
  · subst ha
    have hP := pppQuadratic_P_cross c
    rw [h] at hP
    exact ⟨rfl, rfl, ppp_zero_of_mul_pow (by norm_num : (2 : K) ≠ 0) hP.symm⟩
  by_cases hc : c = 0
  · subst hc
    have hR := pppQuadratic_Ra_cross a
    rw [h] at hR
    exact absurd (ppp_zero_of_mul_pow (by norm_num : (-13122 : K) ≠ 0) hR.symm) ha
  exfalso
  have hk : a ^ 4 * c ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc)
  have h1 := pppQuadratic_T_cross a c 1
  have h2 := pppQuadratic_T_cross a c 2
  rw [h] at h1 h2
  have e1 : (c + a) * (3 * c + a) = 0 := by
    have : (4 * (a ^ 4 * c ^ 2)) * ((c + a) * (3 * c + a)) = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hk)
  have e2 : (c + 2 * a) * (2 * c + a) = 0 := by
    have : (24 * (a ^ 4 * c ^ 2)) * ((c + 2 * a) * (2 * c + a)) = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hk)
  rcases mul_eq_zero.mp e1 with e1 | e1 <;> rcases mul_eq_zero.mp e2 with e2 | e2
  · exact ha (by linear_combination e2 - e1)
  · exact ha (by linear_combination -(e2 - 2 * e1))
  · exact ha (ppp_zero_of_mul (m := 5) (by norm_num) (by push_cast; linear_combination 3 * e2 - e1))
  · exact hc (by linear_combination e1 - e2)

private theorem ppp_lin_ne_zero {u v : K} (h : u ≠ 0 ∨ v ≠ 0) :
    Polynomial.C u + Polynomial.C v * Polynomial.X ≠ 0 := by
  intro hp
  have h0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hp
  have h1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp
  simp at h0 h1
  rcases h with h | h
  · exact h h0
  · exact h h1

/-- **HC3 for `(+++)`** (characteristic `0`): if `pppCubic a b c` has cross vanishing then
`a = b = c = 0`. -/
theorem pppCubic_eq_zero_of_cross [CharZero K] {a b c : K}
    (h : MppCrossVanish (pppCubic a b c)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hc : c = 0 := by
    by_contra hc
    have hc7 : c ^ 7 ≠ 0 := pow_ne_zero _ hc
    have h1 := pppCubic_star_cross a b c (-1)
    have h2 := pppCubic_star_cross a b c (-2)
    rw [h] at h1 h2
    have e1 : b - 2 * a = 0 := by
      have : (16 * c ^ 7) * (b - 2 * a) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hc7)
    have e2 : 6 * b - 11 * a = 0 := by
      have : (240 * c ^ 7) * (6 * b - 11 * a) = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hc7)
    have ha : a = 0 := by linear_combination e2 - 6 * e1
    have hb : b = 0 := by linear_combination e1 + 2 * ha
    subst ha hb
    have hR := pppCubic_R_cross c
    rw [h] at hR
    exact hc (ppp_zero_of_mul_pow (by norm_num : (600 : K) ≠ 0) hR.symm)
  subst hc
  have hR := pppCubic_Rab_cross a b
  rw [h] at hR
  by_cases ha : a = 0
  · subst ha
    refine ⟨rfl, ?_, rfl⟩
    exact ppp_zero_of_mul_pow (k := 8) (by norm_num : (17640 * 89 : K) ≠ 0)
      (by linear_combination -hR)
  by_cases hb : b = 0
  · subst hb
    exact absurd (ppp_zero_of_mul_pow (k := 8) (by norm_num : (17640 * 106 : K) ≠ 0)
      (by linear_combination -hR)) ha
  by_cases hab : a + b = 0
  · have e : b = -a := by linear_combination hab
    rw [e] at h
    have hZ := pppCubic_Z3_cross a
    rw [h] at hZ
    exact absurd (ppp_zero_of_mul_pow (by norm_num : (-10532748 : K) ≠ 0) hZ.symm) ha
  exfalso
  set F : K := 2 * a ^ 3 + 6 * a ^ 2 * b - 4 * a * b ^ 2 - 3 * b ^ 3 with hF
  have hk : 27 * a * b * (a + b) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) (pow_ne_zero _ hab)
  have hP : (Polynomial.X * (Polynomial.C 3 + Polynomial.C 5 * Polynomial.X) *
      (Polynomial.C (3 * (a - b)) + Polynomial.C (a + b) * Polynomial.X) *
      (Polynomial.C (9 * a * b * (a - b)) + Polynomial.C F * Polynomial.X) :
        Polynomial K) = 0 := by
    apply Polynomial.funext
    intro t
    have hJ := pppCubic_J_cross a b t
    rw [h] at hJ
    have : 27 * a * b * (a + b) ^ 2 * (t * (3 + 5 * t) * (3 * (a - b) + (a + b) * t) *
        (9 * a * b * (a - b) + F * t)) = 0 := by rw [hF]; linear_combination -hJ
    simpa using (mul_eq_zero.mp this).resolve_left hk
  have hlast : 9 * a * b * (a - b) ≠ 0 ∨ F ≠ 0 := by
    by_cases hab' : a = b
    · right
      subst hab'
      rw [hF]
      intro h0
      exact ha (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination h0))
    · left
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) (sub_ne_zero.mpr hab')
  simp only [mul_eq_zero, Polynomial.X_ne_zero, false_or] at hP
  rcases hP with (h3 | h3) | h3
  · exact ppp_lin_ne_zero (Or.inl (by norm_num)) h3
  · exact ppp_lin_ne_zero (Or.inr hab) h3
  · exact ppp_lin_ne_zero hlast h3

end HC

/-! ## The coordinate bridge and the homogeneous slices -/

section Bridge

variable {K : Type*} [Field K]

/-- Every `(+++)` sign is `+1` (decided by the kernel). -/
theorem pppTable_sgn_one : ∀ S, pppTable.sgn S = 1 := by decide +kernel

/-- The quadratic orbit sums are the three `pppTable` orbits of size-2 sets (kernel). -/
theorem pppTerms_two : ∀ S : Finset (Fin 8),
    (S.card = 2 →
      (pppTable.idx S = 2 ∧ ofList (pppTerms 0) S = 1 ∧ ofList (pppTerms 1) S = 0 ∧
          ofList (pppTerms 2) S = 0) ∨
        (pppTable.idx S = 3 ∧ ofList (pppTerms 0) S = 0 ∧ ofList (pppTerms 1) S = 1 ∧
          ofList (pppTerms 2) S = 0) ∨
        (pppTable.idx S = 4 ∧ ofList (pppTerms 0) S = 0 ∧ ofList (pppTerms 1) S = 0 ∧
          ofList (pppTerms 2) S = 1)) ∧
    (S.card ≠ 2 → ofList (pppTerms 0) S = 0 ∧ ofList (pppTerms 1) S = 0 ∧
      ofList (pppTerms 2) S = 0) := by
  decide +kernel

/-- The cubic orbit sums are the three `pppTable` orbits of size-3 sets (kernel). -/
theorem pppTerms_three : ∀ S : Finset (Fin 8),
    (S.card = 3 →
      (pppTable.idx S = 5 ∧ ofList (pppTerms 3) S = 1 ∧ ofList (pppTerms 4) S = 0 ∧
          ofList (pppTerms 5) S = 0) ∨
        (pppTable.idx S = 6 ∧ ofList (pppTerms 3) S = 0 ∧ ofList (pppTerms 4) S = 1 ∧
          ofList (pppTerms 5) S = 0) ∨
        (pppTable.idx S = 7 ∧ ofList (pppTerms 3) S = 0 ∧ ofList (pppTerms 4) S = 0 ∧
          ofList (pppTerms 5) S = 1)) ∧
    (S.card ≠ 3 → ofList (pppTerms 3) S = 0 ∧ ofList (pppTerms 4) S = 0 ∧
      ofList (pppTerms 5) S = 0) := by
  decide +kernel

/-- A `(+++)`-signed vector is the lift of its values on the representatives, all signs `+1`. -/
private theorem ppp_lift {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (S : Finset (Fin 8)) {j : ℕ} (hj : pppTable.idx S = j) (hj' : j < 22) :
    c S = c (pppTable.rep j) := by
  rw [← OrbitTable.lift_rep pppTable_valid c hc (Or.inr pppTable_sgn) S]
  simp only [OrbitTable.lift, OrbitTable.extend, pppTable_sgn_one, Int.cast_one, one_mul, hj]
  simp only [show j < pppTable.k from hj', ↓reduceDIte]

/-- **Quadratic coordinates**: a `(+++)`-signed `c` with `lowPart c 2 = c` is
`pppQ2Coeff (c {0,1}) (c {0,4}) (c {0,7})`. -/
theorem ppp_eq_pppQ2Coeff {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (hn : lowPart c 2 = c) : c = pppQ2Coeff (c {0, 1}) (c {0, 4}) (c {0, 7}) := by
  funext S
  obtain ⟨h2, hne⟩ := pppTerms_two S
  by_cases hS : S.card = 2
  · rcases h2 hS with ⟨hi, e0, e1, e2⟩ | ⟨hi, e0, e1, e2⟩ | ⟨hi, e0, e1, e2⟩ <;>
      rw [ppp_lift hc S hi (by norm_num)] <;> simp [pppQ2Coeff, e0, e1, e2] <;> rfl
  · obtain ⟨e0, e1, e2⟩ := hne hS
    rw [← hn]
    simp [lowPart, hS, pppQ2Coeff, e0, e1, e2]

/-- **Cubic coordinates**: a `(+++)`-signed `c` with `lowPart c 3 = c` is
`pppQ3Coeff (c {0,1,2}) (c {0,1,6}) (c {0,4,5})`. -/
theorem ppp_eq_pppQ3Coeff {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (hn : lowPart c 3 = c) : c = pppQ3Coeff (c {0, 1, 2}) (c {0, 1, 6}) (c {0, 4, 5}) := by
  funext S
  obtain ⟨h3, hne⟩ := pppTerms_three S
  by_cases hS : S.card = 3
  · rcases h3 hS with ⟨hi, e0, e1, e2⟩ | ⟨hi, e0, e1, e2⟩ | ⟨hi, e0, e1, e2⟩ <;>
      rw [ppp_lift hc S hi (by norm_num)] <;> simp [pppQ3Coeff, e0, e1, e2] <;> rfl
  · obtain ⟨e0, e1, e2⟩ := hne hS
    rw [← hn]
    simp [lowPart, hS, pppQ3Coeff, e0, e1, e2]

/-- **Coordinate bridge, degree 2**: for `(+++)`-signed `c` with `lowPart c 2 = c`,
`residual c = pppQuadratic (c {0,1}) (c {0,4}) (c {0,7})`, and `c = 0` once these three values
vanish. -/
theorem ppp_residual_two {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (hn : lowPart c 2 = c) :
    residual c = pppQuadratic (c {0, 1}) (c {0, 4}) (c {0, 7}) ∧
      (c {0, 1} = 0 → c {0, 4} = 0 → c {0, 7} = 0 → c = 0) := by
  have e := ppp_eq_pppQ2Coeff hc hn
  refine ⟨funext fun f ↦ ?_, fun h0 h1 h2 ↦ ?_⟩
  · conv_lhs => rw [e]
    exact residual_pppQ2Coeff _ _ _ f
  · rw [e, h0, h1, h2]
    funext S
    simp [pppQ2Coeff]

/-- **Coordinate bridge, degree 3**: for `(+++)`-signed `c` with `lowPart c 3 = c`,
`residual c = pppCubic (c {0,1,2}) (c {0,1,6}) (c {0,4,5})`, and `c = 0` once these three
values vanish. -/
theorem ppp_residual_three {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (hn : lowPart c 3 = c) :
    residual c = pppCubic (c {0, 1, 2}) (c {0, 1, 6}) (c {0, 4, 5}) ∧
      (c {0, 1, 2} = 0 → c {0, 1, 6} = 0 → c {0, 4, 5} = 0 → c = 0) := by
  have e := ppp_eq_pppQ3Coeff hc hn
  refine ⟨funext fun f ↦ ?_, fun h0 h1 h2 ↦ ?_⟩
  · conv_lhs => rw [e]
    exact residual_pppQ3Coeff _ _ _ f
  · rw [e, h0, h1, h2]
    funext S
    simp [pppQ3Coeff]

private theorem ppp_homog_zero23 [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) {n : ℕ} (hn23 : n = 2 ∨ n = 3)
    (hn : lowPart c n = c) (hcv : MppCrossVanish (residual c)) : c = 0 := by
  rcases hn23 with rfl | rfl
  · obtain ⟨e, hz⟩ := ppp_residual_two hc hn
    rw [e] at hcv
    obtain ⟨h0, h1, h2⟩ := pppQuadratic_eq_zero_of_cross hcv
    exact hz h0 h1 h2
  · obtain ⟨e, hz⟩ := ppp_residual_three hc hn
    rw [e] at hcv
    obtain ⟨h0, h1, h2⟩ := pppCubic_eq_zero_of_cross hcv
    exact hz h0 h1 h2

/-- **Homogeneous `(+++)` slices of degree 2, 3, 5, 6** (characteristic `0`): a
`(+++)`-signed `c` with `lowPart c n = c`, `n ∈ {2, 3, 5, 6}`, whose residual has cross
vanishing, is zero. Degrees 5, 6 reduce to 3, 2 by `invC`. -/
theorem ppp_homog_eq_zero [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6)
    (hl : lowPart c n = c) (hcv : MppCrossVanish (residual c)) : c = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  rcases hn with h | h | h | h
  · exact ppp_homog_zero23 hc (Or.inl h) hl hcv
  · exact ppp_homog_zero23 hc (Or.inr h) hl hcv
  all_goals
    have hinv : lowPart (invC c) (8 - n) = invC c := by
      rw [lowPart_invC c (by omega), show 8 - (8 - n) = n by omega, hl]
    have h0 := ppp_homog_zero23 (invC_signed hc) (n := 8 - n) (by omega) hinv
      (mppCrossVanish_invC hcv)
    rw [← invC_invC c, h0]
    rfl

end Bridge

/-! ## A symmetry obstruction for coefficient-space decompositions -/

section Relabel

variable {K : Type*} [Field K]

private theorem homog_residual_ofList (L : List (Finset (Fin 8) × ℤ)) (n e : Fin 8 → K) :
    homog (A := K) (residual (fun S ↦ ((ofList L S : ℤ) : K))) n e =
      (L.map fun p ↦ (p.2 : K) * ∏ i, if i ∈ p.1 then n i else e i).sum := by
  rw [homog_residual]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, homogC, prod_mem_compl]
  exact sum_ofList_mul L (fun S ↦ ∏ i, if i ∈ S then n i else e i)

/-- `miwa 1 (-1) 1 (-1)` as a residual. -/
private theorem miwa_bkp_eq :
    miwa (1 : K) (-1) 1 (-1) =
      residual (fun S ↦ ((ofList [({0, 7}, 1), ({1, 6}, -1), ({2, 5}, 1), ({3, 4}, -1)] S : ℤ) : K)) := by
  funext f
  rw [residual_ofList]
  simp [miwa, Finset.prod_insert]
  ring

/-- `miwa 1 1 (-1) (-1)` as a residual. -/
private theorem miwa_swap_eq :
    miwa (1 : K) 1 (-1) (-1) =
      residual (fun S ↦ ((ofList [({0, 7}, 1), ({1, 6}, 1), ({2, 5}, -1), ({3, 4}, -1)] S : ℤ) : K)) := by
  funext f
  rw [residual_ofList]
  simp [miwa, Finset.prod_insert]
  ring

/-- Relabelling by `gen 1` (`x₁ ↔ x₂`, `x₁₃ ↔ x₂₃`) exchanges the second and third Miwa
coefficients. -/
theorem miwa_comp_gen_one (c₁ c₂ c₃ c₄ : K) :
    (fun f ↦ miwa c₁ c₂ c₃ c₄ (f ∘ Symmetry.gen 1)) = miwa c₁ c₃ c₂ c₄ := by
  funext f
  simp [miwa, Symmetry.gen, Symmetry.genFun]
  ring

/-- The τ-BKP pattern `miwa 1 (-1) 1 (-1)` has cross vanishing (direct evaluation of the
three cross polynomials). -/
theorem miwa_bkp_crossVanish : MppCrossVanish (miwa (1 : K) (-1) 1 (-1)) := by
  intro z j
  rw [eval_crossPoly_eq_crossG]
  have hH : homog (A := K) (miwa (1 : K) (-1) 1 (-1)) = fun n e ↦
      n 0 * e 1 * e 2 * e 3 * e 4 * e 5 * e 6 * n 7 - e 0 * n 1 * e 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
        e 0 * e 1 * n 2 * e 3 * e 4 * n 5 * e 6 * e 7 - e 0 * e 1 * e 2 * n 3 * n 4 * e 5 * e 6 * e 7 := by
    funext n e
    rw [miwa_bkp_eq, homog_residual_ofList]
    simp [Fin.prod_univ_eight]
    ring
  rw [hH]
  fin_cases j
  · simp [crossG]
  all_goals
    simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal]
    simp
    ring

/-- The relabelled pattern `miwa 1 1 (-1) (-1)` has `C₀₃ = -2` at `P`. -/
theorem miwa_swap_P_cross : eval pppP (crossPoly (miwa (1 : K) 1 (-1) (-1)) 0 3) = -2 := by
  rw [eval_crossPoly_eq_crossG]
  have hH : homog (A := K) (miwa (1 : K) 1 (-1) (-1)) = fun n e ↦
      n 0 * e 1 * e 2 * e 3 * e 4 * e 5 * e 6 * n 7 + e 0 * n 1 * e 2 * e 3 * e 4 * e 5 * n 6 * e 7 -
        e 0 * e 1 * n 2 * e 3 * e 4 * n 5 * e 6 * e 7 - e 0 * e 1 * e 2 * n 3 * n 4 * e 5 * e 6 * e 7 := by
    funext n e
    rw [miwa_swap_eq, homog_residual_ofList]
    simp [Fin.prod_univ_eight]
    ring
  rw [hH]
  simp only [crossG, upperBG, upperAG, upperNG, upperDG, lowerBG, lowerAG, lowerVecVal]
  simp [pppP]
  norm_num

/-- **Cross vanishing is not invariant under relabelling local directions** (characteristic
`0`): `miwa 1 (-1) 1 (-1)` has cross vanishing, while its relabelling by `gen 1`
(`= miwa 1 1 (-1) (-1)`) does not (`C₀₃ = -2` at `P`). Consequently isotypic projectors of
the cube group on the full coefficient space do not respect cross vanishing. -/
theorem cv_not_preserved_by_gen_one [CharZero K] :
    MppCrossVanish (miwa (1 : K) (-1) 1 (-1)) ∧
      ¬ MppCrossVanish (fun f ↦ miwa (1 : K) (-1) 1 (-1) (f ∘ Symmetry.gen 1)) := by
  refine ⟨miwa_bkp_crossVanish, fun h ↦ ?_⟩
  rw [miwa_comp_gen_one] at h
  have := miwa_swap_P_cross (K := K)
  rw [h] at this
  norm_num at this

end Relabel

/-! ## Stretch: the quartic slice reduction -/

section Quartic

/-- The monomials of the six quartic orbit sums, by the `pppTable` representatives
`{0,1,2,3}, {0,1,2,4}, {0,1,2,5}, {0,1,2,7}, {0,1,6,7}, {0,4,5,6}` (sizes `8, 6, 24, 24, 6, 2`). -/
def pppQ4Terms : Fin 6 → List (Finset (Fin 8) × ℤ) :=
  ![[({0, 1, 2, 3}, 1), ({0, 1, 4, 5}, 1), ({0, 2, 4, 6}, 1), ({0, 3, 5, 6}, 1), ({1, 2, 4, 7}, 1), ({1, 3, 5, 7}, 1), ({2, 3, 6, 7}, 1), ({4, 5, 6, 7}, 1)],
    [({0, 1, 2, 4}, 1), ({0, 1, 3, 5}, 1), ({0, 2, 3, 6}, 1), ({1, 4, 5, 7}, 1), ({2, 4, 6, 7}, 1), ({3, 5, 6, 7}, 1)],
    [({0, 1, 2, 5}, 1), ({0, 1, 2, 6}, 1), ({0, 1, 3, 4}, 1), ({0, 1, 3, 6}, 1), ({0, 1, 4, 7}, 1), ({0, 1, 5, 7}, 1), ({0, 2, 3, 4}, 1), ({0, 2, 3, 5}, 1), ({0, 2, 4, 7}, 1), ({0, 2, 6, 7}, 1), ({0, 3, 5, 7}, 1), ({0, 3, 6, 7}, 1), ({1, 2, 4, 5}, 1), ({1, 2, 4, 6}, 1), ({1, 3, 4, 5}, 1), ({1, 3, 5, 6}, 1), ({1, 4, 6, 7}, 1), ({1, 5, 6, 7}, 1), ({2, 3, 4, 6}, 1), ({2, 3, 5, 6}, 1), ({2, 4, 5, 7}, 1), ({2, 5, 6, 7}, 1), ({3, 4, 5, 7}, 1), ({3, 4, 6, 7}, 1)],
    [({0, 1, 2, 7}, 1), ({0, 1, 3, 7}, 1), ({0, 1, 4, 6}, 1), ({0, 1, 5, 6}, 1), ({0, 2, 3, 7}, 1), ({0, 2, 4, 5}, 1), ({0, 2, 5, 6}, 1), ({0, 3, 4, 5}, 1), ({0, 3, 4, 6}, 1), ({0, 4, 5, 7}, 1), ({0, 4, 6, 7}, 1), ({0, 5, 6, 7}, 1), ({1, 2, 3, 4}, 1), ({1, 2, 3, 5}, 1), ({1, 2, 3, 6}, 1), ({1, 2, 5, 7}, 1), ({1, 2, 6, 7}, 1), ({1, 3, 4, 7}, 1), ({1, 3, 6, 7}, 1), ({1, 4, 5, 6}, 1), ({2, 3, 4, 7}, 1), ({2, 3, 5, 7}, 1), ({2, 4, 5, 6}, 1), ({3, 4, 5, 6}, 1)],
    [({0, 1, 6, 7}, 1), ({0, 2, 5, 7}, 1), ({0, 3, 4, 7}, 1), ({1, 2, 5, 6}, 1), ({1, 3, 4, 6}, 1), ({2, 3, 4, 5}, 1)],
    [({0, 4, 5, 6}, 1), ({1, 2, 3, 7}, 1)]]

variable {K : Type*} [Field K]

/-- **The `(+++)` quartic slice** with orbit coefficients `(A, B, C, D, E, F)`. -/
def pppQuartic (A B C D E F : K) (f : Fin 8 → K) : K :=
  A * (f 0 * f 1 * f 2 * f 3 +
      f 0 * f 1 * f 4 * f 5 +
      f 0 * f 2 * f 4 * f 6 +
      f 0 * f 3 * f 5 * f 6 +
      f 1 * f 2 * f 4 * f 7 +
      f 1 * f 3 * f 5 * f 7 +
      f 2 * f 3 * f 6 * f 7 +
      f 4 * f 5 * f 6 * f 7) +
  B * (f 0 * f 1 * f 2 * f 4 +
      f 0 * f 1 * f 3 * f 5 +
      f 0 * f 2 * f 3 * f 6 +
      f 1 * f 4 * f 5 * f 7 +
      f 2 * f 4 * f 6 * f 7 +
      f 3 * f 5 * f 6 * f 7) +
  C * (f 0 * f 1 * f 2 * f 5 +
      f 0 * f 1 * f 2 * f 6 +
      f 0 * f 1 * f 3 * f 4 +
      f 0 * f 1 * f 3 * f 6 +
      f 0 * f 1 * f 4 * f 7 +
      f 0 * f 1 * f 5 * f 7 +
      f 0 * f 2 * f 3 * f 4 +
      f 0 * f 2 * f 3 * f 5 +
      f 0 * f 2 * f 4 * f 7 +
      f 0 * f 2 * f 6 * f 7 +
      f 0 * f 3 * f 5 * f 7 +
      f 0 * f 3 * f 6 * f 7 +
      f 1 * f 2 * f 4 * f 5 +
      f 1 * f 2 * f 4 * f 6 +
      f 1 * f 3 * f 4 * f 5 +
      f 1 * f 3 * f 5 * f 6 +
      f 1 * f 4 * f 6 * f 7 +
      f 1 * f 5 * f 6 * f 7 +
      f 2 * f 3 * f 4 * f 6 +
      f 2 * f 3 * f 5 * f 6 +
      f 2 * f 4 * f 5 * f 7 +
      f 2 * f 5 * f 6 * f 7 +
      f 3 * f 4 * f 5 * f 7 +
      f 3 * f 4 * f 6 * f 7) +
  D * (f 0 * f 1 * f 2 * f 7 +
      f 0 * f 1 * f 3 * f 7 +
      f 0 * f 1 * f 4 * f 6 +
      f 0 * f 1 * f 5 * f 6 +
      f 0 * f 2 * f 3 * f 7 +
      f 0 * f 2 * f 4 * f 5 +
      f 0 * f 2 * f 5 * f 6 +
      f 0 * f 3 * f 4 * f 5 +
      f 0 * f 3 * f 4 * f 6 +
      f 0 * f 4 * f 5 * f 7 +
      f 0 * f 4 * f 6 * f 7 +
      f 0 * f 5 * f 6 * f 7 +
      f 1 * f 2 * f 3 * f 4 +
      f 1 * f 2 * f 3 * f 5 +
      f 1 * f 2 * f 3 * f 6 +
      f 1 * f 2 * f 5 * f 7 +
      f 1 * f 2 * f 6 * f 7 +
      f 1 * f 3 * f 4 * f 7 +
      f 1 * f 3 * f 6 * f 7 +
      f 1 * f 4 * f 5 * f 6 +
      f 2 * f 3 * f 4 * f 7 +
      f 2 * f 3 * f 5 * f 7 +
      f 2 * f 4 * f 5 * f 6 +
      f 3 * f 4 * f 5 * f 6) +
  E * (f 0 * f 1 * f 6 * f 7 +
      f 0 * f 2 * f 5 * f 7 +
      f 0 * f 3 * f 4 * f 7 +
      f 1 * f 2 * f 5 * f 6 +
      f 1 * f 3 * f 4 * f 6 +
      f 2 * f 3 * f 4 * f 5) +
  F * (f 0 * f 4 * f 5 * f 6 +
      f 1 * f 2 * f 3 * f 7)

/-- The translation-invariant quartic family `I(A, C, D)`. -/
def pppQuarticI (A C D : K) : (Fin 8 → K) → K :=
  pppQuartic A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)

/-- The explicit homogenized `(+++)` quartic form. -/
def pppQ4H (A B C D E F : K) (n e : Fin 8 → K) : K :=
  A * (n 0 * n 1 * n 2 * n 3 * e 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * e 3 * n 4 * n 5 * n 6 * n 7) +
  B * (n 0 * n 1 * n 2 * e 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * e 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * e 4 * n 5 * n 6 * n 7) +
  C * (n 0 * n 1 * n 2 * e 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * n 1 * n 2 * e 3 * e 4 * e 5 * n 6 * e 7 +
      n 0 * n 1 * e 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * n 1 * e 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      n 0 * n 1 * e 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * n 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * n 4 * e 5 * e 6 * n 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * n 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * n 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * n 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * e 2 * e 3 * e 4 * n 5 * n 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * e 3 * e 4 * n 5 * n 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * e 5 * n 6 * n 7) +
  D * (n 0 * n 1 * n 2 * e 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * n 1 * e 2 * n 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * n 1 * e 2 * e 3 * n 4 * e 5 * n 6 * e 7 +
      n 0 * n 1 * e 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      n 0 * e 1 * n 2 * n 3 * e 4 * e 5 * e 6 * n 7 +
      n 0 * e 1 * n 2 * e 3 * n 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * n 4 * n 5 * e 6 * e 7 +
      n 0 * e 1 * e 2 * n 3 * n 4 * e 5 * n 6 * e 7 +
      n 0 * e 1 * e 2 * e 3 * n 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * e 3 * n 4 * e 5 * n 6 * n 7 +
      n 0 * e 1 * e 2 * e 3 * e 4 * n 5 * n 6 * n 7 +
      e 0 * n 1 * n 2 * n 3 * n 4 * e 5 * e 6 * e 7 +
      e 0 * n 1 * n 2 * n 3 * e 4 * n 5 * e 6 * e 7 +
      e 0 * n 1 * n 2 * n 3 * e 4 * e 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * e 2 * n 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * e 2 * n 3 * e 4 * e 5 * n 6 * n 7 +
      e 0 * n 1 * e 2 * e 3 * n 4 * n 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * n 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * n 3 * e 4 * n 5 * e 6 * n 7 +
      e 0 * e 1 * n 2 * e 3 * n 4 * n 5 * n 6 * e 7 +
      e 0 * e 1 * e 2 * n 3 * n 4 * n 5 * n 6 * e 7) +
  E * (n 0 * n 1 * e 2 * e 3 * e 4 * e 5 * n 6 * n 7 +
      n 0 * e 1 * n 2 * e 3 * e 4 * n 5 * e 6 * n 7 +
      n 0 * e 1 * e 2 * n 3 * n 4 * e 5 * e 6 * n 7 +
      e 0 * n 1 * n 2 * e 3 * e 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * e 2 * n 3 * n 4 * e 5 * n 6 * e 7 +
      e 0 * e 1 * n 2 * n 3 * n 4 * n 5 * e 6 * e 7) +
  F * (n 0 * e 1 * e 2 * e 3 * n 4 * n 5 * n 6 * e 7 +
      e 0 * n 1 * n 2 * n 3 * e 4 * e 5 * e 6 * n 7)

/-- The coefficient vector of `pppQuartic A B C D E F`. -/
def pppQ4Coeff (A B C D E F : K) : Coefficients (Fin 8) K := fun S ↦
  A * (ofList (pppQ4Terms 0) S : K) + B * (ofList (pppQ4Terms 1) S : K) +
    C * (ofList (pppQ4Terms 2) S : K) + D * (ofList (pppQ4Terms 3) S : K) +
    E * (ofList (pppQ4Terms 4) S : K) + F * (ofList (pppQ4Terms 5) S : K)

/-- **`pppQ4Coeff` represents `pppQuartic`.** -/
theorem residual_pppQ4Coeff (A B C D E F : K) (f : Fin 8 → K) :
    residual (pppQ4Coeff A B C D E F) f = pppQuartic A B C D E F f := by
  have h : residual (pppQ4Coeff A B C D E F) f =
      A * residual (fun S ↦ (ofList (pppQ4Terms 0) S : K)) f +
      B * residual (fun S ↦ (ofList (pppQ4Terms 1) S : K)) f +
      C * residual (fun S ↦ (ofList (pppQ4Terms 2) S : K)) f +
      D * residual (fun S ↦ (ofList (pppQ4Terms 3) S : K)) f +
      E * residual (fun S ↦ (ofList (pppQ4Terms 4) S : K)) f +
      F * residual (fun S ↦ (ofList (pppQ4Terms 5) S : K)) f := by
    simp only [residual, pppQ4Coeff, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [h]
  simp only [residual_ofList]
  simp [pppQ4Terms, Finset.prod_insert, pppQuartic]
  ring

/-- **Homogenization of the quartic slice**: `homog (pppQuartic …) = pppQ4H …`. -/
theorem homog_pppQuartic (A B C D E F : K) :
    homog (A := K) (pppQuartic A B C D E F) = pppQ4H A B C D E F := by
  funext n e
  rw [show pppQuartic A B C D E F = residual (pppQ4Coeff A B C D E F) from
    funext fun f ↦ (residual_pppQ4Coeff A B C D E F f).symm, homog_residual]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, homogC, prod_mem_compl]
  set g : Finset (Fin 8) → K := fun S ↦ ∏ i, if i ∈ S then n i else e i
  have h : ∑ S : Finset (Fin 8), pppQ4Coeff A B C D E F S * g S =
      A * ∑ S, (ofList (pppQ4Terms 0) S : K) * g S + B * ∑ S, (ofList (pppQ4Terms 1) S : K) * g S +
      C * ∑ S, (ofList (pppQ4Terms 2) S : K) * g S + D * ∑ S, (ofList (pppQ4Terms 3) S : K) * g S +
      E * ∑ S, (ofList (pppQ4Terms 4) S : K) * g S +
      F * ∑ S, (ofList (pppQ4Terms 5) S : K) * g S := by
    simp only [pppQ4Coeff, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [h]
  simp only [sum_ofList_mul, g]
  simp [pppQ4Terms, Fin.prod_univ_eight, pppQ4H]
  ring

/-- **Translation of the cubic slice**: the coefficient of `r` in `Q(f + r 1)` is
`pppQuadratic (4a + 2b) (2a + 2b + 2c) (6b)`. -/
theorem pppCubic_translate (a b c r : K) (f : Fin 8 → K) :
    pppCubic a b c (fun i ↦ f i + r) = pppCubic a b c f +
      r * pppQuadratic (4 * a + 2 * b) (2 * a + 2 * b + 2 * c) (6 * b) f +
      r ^ 2 * ((9 * a + 9 * b + 3 * c) * ∑ i, f i) + r ^ 3 * (24 * a + 24 * b + 8 * c) := by
  simp [pppCubic, pppU, pppV, pppW, pppQuadratic, pppE, pppF, pppO, mppEX, mppEY, esymm4,
    mppX, mppY, Fin.sum_univ_four, Fin.sum_univ_eight]
  ring

/-- **Translation of the quartic slice**: the coefficient of `r` in `Q(f + r 1)` is
`pppCubic (A + B + 2C + D) (2C + 2D + E) (A + 3D + F)`. -/
theorem pppQuartic_translate (A B C D E F r : K) (f : Fin 8 → K) :
    pppQuartic A B C D E F (fun i ↦ f i + r) = pppQuartic A B C D E F f +
      r * pppCubic (A + B + 2 * C + D) (2 * C + 2 * D + E) (A + 3 * D + F) f +
      r ^ 2 * pppQuadratic (2 * A + 2 * B + 6 * C + 4 * D + E)
        (2 * A + B + 4 * C + 6 * D + E + F) (6 * C + 6 * D + 3 * E) f +
      r ^ 3 * ((4 * A + 3 * B + 12 * C + 12 * D + 3 * E + F) * ∑ i, f i) +
      r ^ 4 * (8 * A + 6 * B + 24 * C + 24 * D + 6 * E + 2 * F) := by
  simp [pppQuartic, pppCubic, pppU, pppV, pppW, pppQuadratic, pppE, pppF, pppO, mppEX, mppEY,
    esymm4, mppX, mppY, Fin.sum_univ_four, Fin.sum_univ_eight]
  ring

/-- **The family `I(A, C, D)` is translation invariant.** -/
theorem pppQuarticI_translate (A C D r : K) (f : Fin 8 → K) :
    pppQuarticI A C D (fun i ↦ f i + r) = pppQuarticI A C D f := by
  rw [pppQuarticI, pppQuartic_translate]
  simp only [pppCubic, pppQuadratic]
  ring

/-- The probe point `Z = (0; 0, 2, 2, 2; 1, …, 1)`. -/
def pppZ : Fin 11 → K := ![0, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1]

/-- The probe point `Z₂ = (0; 1, 1, 1, 1; 0, 0, 2, 2, 2, 2)`. -/
def pppZ2 : Fin 11 → K := ![0, 1, 1, 1, 1, 0, 0, 2, 2, 2, 2]

/-- **Quartic probe** at `Z` on the family `I(A, C, D)`. -/
theorem pppQuarticI_Z_cross (A C D : K) :
    eval pppZ (crossPoly (pppQuarticI A C D) 0 1) =
      -2 * A ^ 5 * (A + 3 * D) * (A - D) * (A + D) := by
  rw [eval_crossPoly_eq_crossG, pppQuarticI, homog_pppQuartic]
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 ℓ = ![-4 * D, -4 * D, -4 * D, 6 * D] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZ] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 ℓ = ![A + 4 * D, A + 4 * D, A + 4 * D, -A - 6 * D] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZ] <;> ring
  have hB0 : pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D) (upperNG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 0 0) (upperDG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 1 0) = 12 * A ^ 2 * D ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ]; ring
  have hB1 : pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D) (upperNG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 0 1) (upperDG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 1 1) = 2 * (7 * D ^ 2 - A ^ 2) * A ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ]; ring
  have hA0 : pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D) (upperNG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 1 0) (upperDG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 0 0) = -(A ^ 2 + 3 * A * D + 12 * D ^ 2) * A ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ]; ring
  have hA1 : pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D) (upperNG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 1 1) (upperDG (pppQ4H A (-A - 2 * C - D) C D (-2 * C - 2 * D) (-A - 3 * D)) pppZ 1 0 1) = -(-A ^ 2 + 3 * A * D + 14 * D ^ 2) * A ^ 2 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ]; ring
  rw [hB0, hB1, hA0, hA1]
  ring

/-- **Quartic probe** at `Z₂` on the family `I(0, C, D)`. -/
theorem pppQuarticI_Z2_cross (C D : K) :
    eval pppZ2 (crossPoly (pppQuarticI 0 C D) 0 1) =
      -576 * D ^ 6 * (2 * D + 9 * C) * (D + 3 * C) := by
  rw [eval_crossPoly_eq_crossG, pppQuarticI, homog_pppQuartic]
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 ℓ = ![2 * D, -4 * D, -4 * D, 6 * D] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZ2] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 ℓ = ![D, D, D, -3 * D] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZ2] <;> ring
  have hB0 : pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D) (upperNG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 0 0) (upperDG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 1 0) = 0 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ2]; ring
  have hB1 : pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D) (upperNG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 0 1) (upperDG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 1 1) = -24 * (9 * C + 2 * D) * D ^ 3 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ2]; ring
  have hA0 : pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D) (upperNG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 1 0) (upperDG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 0 0) = -24 * (3 * C + D) * D ^ 3 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ2]; ring
  have hA1 : pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D) (upperNG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 1 1) (upperDG (pppQ4H 0 (-0 - 2 * C - D) C D (-2 * C - 2 * D) (-0 - 3 * D)) pppZ2 1 0 1) = 12 * (9 * C + 2 * D) * D ^ 3 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ2]; ring
  rw [hB0, hB1, hA0, hA1]
  ring

/-- **Quartic probe** at `Z₃` on the family `I(0, C, 0)`. -/
theorem pppQuarticI_Z3_cross (C : K) :
    eval pppZ3 (crossPoly (pppQuarticI 0 C 0) 0 1) = -45696 * C ^ 8 := by
  rw [eval_crossPoly_eq_crossG, pppQuarticI, homog_pppQuartic]
  simp only [crossG, upperBG, upperAG]
  have hB : ∀ ℓ, lowerBG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 ℓ = ![4 * C, 3 * C, -12 * C, -14 * C] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZ3] <;> ring
  have hA : ∀ ℓ, lowerAG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 ℓ = ![-6 * C, -5 * C, 5 * C, 6 * C] ℓ := by
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZ3] <;> ring
  have hB0 : pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0) (upperNG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 0 0) (upperDG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 1 0) = 336 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ3]; ring
  have hB1 : pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0) (upperNG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 0 1) (upperDG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 1 1) = -448 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ3]; ring
  have hA0 : pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0) (upperNG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 1 0) (upperDG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 0 0) = -336 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ3]; ring
  have hA1 : pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0) (upperNG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 1 1) (upperDG (pppQ4H 0 (-0 - 2 * C - 0) C 0 (-2 * C - 2 * 0) (-0 - 3 * 0)) pppZ3 1 0 1) = 312 * C ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]; simp [pppQ4H, pppZ3]; ring
  rw [hB0, hB1, hA0, hA1]
  ring

/-- **Quartic probes on the translation-invariant family** `I(A, C, D)` (the three probe
identities together). -/
theorem pppQuarticI_probes (A C D : K) :
    eval pppZ (crossPoly (pppQuarticI A C D) 0 1) =
        -2 * A ^ 5 * (A + 3 * D) * (A - D) * (A + D) ∧
      eval pppZ2 (crossPoly (pppQuarticI 0 C D) 0 1) =
        -576 * D ^ 6 * (2 * D + 9 * C) * (D + 3 * C) ∧
      eval pppZ3 (crossPoly (pppQuarticI 0 C 0) 0 1) = -45696 * C ^ 8 :=
  ⟨pppQuarticI_Z_cross A C D, pppQuarticI_Z2_cross C D, pppQuarticI_Z3_cross C⟩

/-- **Reduction of the family `I(A, C, D)`** (characteristic `0`): if `pppQuarticI A C D` has
cross vanishing, then `A + 3D = 0`, `A = D` or `A = -D` when `A ≠ 0`; and when `A = 0`, either
`C = D = 0` or `D ≠ 0` with `2D + 9C = 0` or `D + 3C = 0`. Not an exclusion: these planes and
rays remain open. -/
theorem pppQuarticI_cross_cases [CharZero K] {A C D : K}
    (h : MppCrossVanish (pppQuarticI A C D)) :
    (A ≠ 0 → A + 3 * D = 0 ∨ A = D ∨ A = -D) ∧
      (A = 0 → (C = 0 ∧ D = 0) ∨ (D ≠ 0 ∧ (2 * D + 9 * C = 0 ∨ D + 3 * C = 0))) := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · have hZ := pppQuarticI_Z_cross A C D
    rw [h] at hZ
    have hk : -2 * A ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hA)
    have e : (-2 * A ^ 5) * ((A + 3 * D) * ((A - D) * (A + D))) = 0 := by
      linear_combination -hZ
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hk) with e | e
    · exact Or.inl e
    rcases mul_eq_zero.mp e with e | e
    · exact Or.inr (Or.inl (sub_eq_zero.mp e))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left e))
  · subst hA
    by_cases hD : D = 0
    · subst hD
      have hZ3 := pppQuarticI_Z3_cross C
      rw [h] at hZ3
      exact Or.inl ⟨pow_eq_zero_iff'.mp ((mul_eq_zero.mp hZ3.symm).resolve_left
        (by norm_num)) |>.1, rfl⟩
    · right
      refine ⟨hD, ?_⟩
      have hZ2 := pppQuarticI_Z2_cross C D
      rw [h] at hZ2
      have hk : -576 * D ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD)
      have e : (-576 * D ^ 6) * ((2 * D + 9 * C) * (D + 3 * C)) = 0 := by
        linear_combination -hZ2
      exact mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hk)

/-! ## HC4 on the translation-invariant family -/

/-- The probe point `W = (0; 1, 1, 1, 1; 0, 2, 2, 2, 2, 2)`. -/
def pppZW : Fin 11 → K := ![0, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2]

/-- The probe point `T₀ = (0; 1, 1, 1, 1; 0, 0, 0, 2, 2, 2)`. -/
def pppZT : Fin 11 → K := ![0, 1, 1, 1, 1, 0, 0, 0, 2, 2, 2]

/-- The probe point `R₂ = (0; 1, 1, 1, 3; 0, 2, 2, 2, 2, 2)`. -/
def pppZR2 : Fin 11 → K := ![0, 1, 1, 1, 3, 0, 2, 2, 2, 2, 2]

/-- The probe point `R₃ = (0; 1, 1, 1, 4; 0, 2, 2, 2, 2, 2)`. -/
def pppZR3 : Fin 11 → K := ![0, 1, 1, 1, 4, 0, 2, 2, 2, 2, 2]

/-- **Plane probe** at `Z₂` on the plane `A = D`. -/
theorem pppQuarticI_AeqD_Z2_cross (C d : K) :
    eval pppZ2 (crossPoly (pppQuarticI d C d) 0 1) =
      -2048 * d ^ 6 * (24 * C ^ 2 + 28 * C * d + 3 * d ^ 2) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuarticI d C d) with hH
  have hB : ∀ ℓ, lowerBG H pppZ2 1 ℓ =
      ![d * 2, -(d * 4), -(d * 4), d * 6] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZ2] <;> ring
  have hA : ∀ ℓ, lowerAG H pppZ2 1 ℓ =
      ![d * 2, 0, 0, -(d * 2)] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZ2] <;> ring
  have hB0 : H (upperNG H pppZ2 1 0 0)
      (upperDG H pppZ2 1 1 0) = d ^ 4 * 128 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ2]
    ring
  have hBj : H (upperNG H pppZ2 1 0 1)
      (upperDG H pppZ2 1 1 1) = -(d ^ 3 * C * 384) - d ^ 4 * 256 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ2]
    ring
  have hA0 : H (upperNG H pppZ2 1 1 0)
      (upperDG H pppZ2 1 0 0) = -(d ^ 3 * C * 128) - d ^ 4 * 128 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ2]
    ring
  have hAj : H (upperNG H pppZ2 1 1 1)
      (upperDG H pppZ2 1 0 1) = d ^ 3 * C * 192 + d ^ 4 * 208 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ2]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Plane probe** at `W` on the plane `A = D`. -/
theorem pppQuarticI_AeqD_W_cross (C d : K) :
    eval pppZW (crossPoly (pppQuarticI d C d) 0 2) =
      2048 * d ^ 7 * (4 * C + 5 * d) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuarticI d C d) with hH
  have hB : ∀ ℓ, lowerBG H pppZW 1 ℓ =
      ![-(d * 4), -(d * 4), d * 6, d * 6] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZW] <;> ring
  have hA : ∀ ℓ, lowerAG H pppZW 1 ℓ =
      ![0, 0, -(d * 2), -(d * 2)] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZW] <;> ring
  have hB0 : H (upperNG H pppZW 1 0 0)
      (upperDG H pppZW 1 1 0) = d ^ 3 * C * 256 + d ^ 4 * 128 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZW]
    ring
  have hBj : H (upperNG H pppZW 1 0 2)
      (upperDG H pppZW 1 1 2) = d ^ 4 * 96 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZW]
    ring
  have hA0 : H (upperNG H pppZW 1 1 0)
      (upperDG H pppZW 1 0 0) = -(d ^ 3 * C * 128) - d ^ 4 * 128 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZW]
    ring
  have hAj : H (upperNG H pppZW 1 1 2)
      (upperDG H pppZW 1 0 2) = -(d ^ 4 * 16) := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZW]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Plane probe** at `Z₂` on the plane `A = -D`. -/
theorem pppQuarticI_AeqNegD_Z2_cross (C d : K) :
    eval pppZ2 (crossPoly (pppQuarticI (-d) C d) 0 1) =
      -512 * d ^ 6 * (6 * C ^ 2 + 2 * C * d - d ^ 2) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuarticI (-d) C d) with hH
  have hB : ∀ ℓ, lowerBG H pppZ2 1 ℓ =
      ![d * 2, -(d * 4), -(d * 4), d * 6] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZ2] <;> ring
  have hA : ∀ ℓ, lowerAG H pppZ2 1 ℓ =
      ![0, d * 2, d * 2, -(d * 4)] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZ2] <;> ring
  have hB0 : H (upperNG H pppZ2 1 0 0)
      (upperDG H pppZ2 1 1 0) = -(d ^ 4 * 64) := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ2]
    ring
  have hBj : H (upperNG H pppZ2 1 0 1)
      (upperDG H pppZ2 1 1 1) = -(d ^ 3 * C * 96) - d ^ 4 * 32 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ2]
    ring
  have hA0 : H (upperNG H pppZ2 1 1 0)
      (upperDG H pppZ2 1 0 0) = -(d ^ 3 * C * 32) + d ^ 4 * 32 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ2]
    ring
  have hAj : H (upperNG H pppZ2 1 1 1)
      (upperDG H pppZ2 1 0 1) = d ^ 3 * C * 48 + d ^ 4 * 8 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ2]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Plane probe** at `T₀` on the plane `A = -D`. -/
theorem pppQuarticI_AeqNegD_T_cross (C d : K) :
    eval pppZT (crossPoly (pppQuarticI (-d) C d) 0 1) =
      -2048 * C * d ^ 7 := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuarticI (-d) C d) with hH
  have hB : ∀ ℓ, lowerBG H pppZT 1 ℓ =
      ![d * 2, d * 2, d * 2, d * 6] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZT]
    ring
  have hA : ∀ ℓ, lowerAG H pppZT 1 ℓ =
      ![0, 0, 0, -(d * 4)] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZT] <;> ring
  have hB0 : H (upperNG H pppZT 1 0 0)
      (upperDG H pppZT 1 1 0) = d ^ 4 * 16 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZT]
    ring
  have hBj : H (upperNG H pppZT 1 0 1)
      (upperDG H pppZT 1 1 1) = d ^ 3 * C * 128 + d ^ 4 * 16 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZT]
    ring
  have hA0 : H (upperNG H pppZT 1 1 0)
      (upperDG H pppZT 1 0 0) = d ^ 4 * 8 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZT]
    ring
  have hAj : H (upperNG H pppZT 1 1 1)
      (upperDG H pppZT 1 0 1) = -(d ^ 3 * C * 64) + d ^ 4 * 8 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZT]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Plane probe** at `R₂` on the plane `A + 3D = 0`. -/
theorem pppQuarticI_Aeq3D_R2_cross (C d : K) :
    eval pppZR2 (crossPoly (pppQuarticI (-3 * d) C d) 0 3) =
      147456 * d ^ 6 * (d - 2 * C) * (9 * d - 14 * C) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuarticI (-3 * d) C d) with hH
  have hB : ∀ ℓ, lowerBG H pppZR2 1 ℓ =
      ![-(d * 4), C * 16 + d * 4, d * 2, d * 2] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZR2] <;> ring
  have hA : ∀ ℓ, lowerAG H pppZR2 1 ℓ =
      ![d * 4, d * 4 - C * 16, d * 2, d * 2] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZR2] <;> ring
  have hB0 : H (upperNG H pppZR2 1 0 0)
      (upperDG H pppZR2 1 1 0) = d ^ 3 * C * 1536 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZR2]
    ring
  have hBj : H (upperNG H pppZR2 1 0 3)
      (upperDG H pppZR2 1 1 3) = d ^ 3 * C * 5376 - d ^ 4 * 3456 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZR2]
    ring
  have hA0 : H (upperNG H pppZR2 1 1 0)
      (upperDG H pppZR2 1 0 0) = -(d ^ 3 * C * 1536) + d ^ 4 * 384 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZR2]
    ring
  have hAj : H (upperNG H pppZR2 1 1 3)
      (upperDG H pppZR2 1 0 3) = -(d ^ 3 * C * 2688) + d ^ 4 * 1728 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZR2]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Plane probe** at `R₃` on the plane `A + 3D = 0`. -/
theorem pppQuarticI_Aeq3D_R3_cross (C d : K) :
    eval pppZR3 (crossPoly (pppQuarticI (-3 * d) C d) 0 3) =
      1327104 * d ^ 6 * (d - 3 * C) * (11 * d - 21 * C) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuarticI (-3 * d) C d) with hH
  have hB : ∀ ℓ, lowerBG H pppZR3 1 ℓ =
      ![-(d * 4), C * 24 + d * 8, 0, 0] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZR3] <;> ring
  have hA : ∀ ℓ, lowerAG H pppZR3 1 ℓ =
      ![d * 4, d * 4 - C * 24, d * 6, d * 6] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZR3] <;> ring
  have hB0 : H (upperNG H pppZR3 1 0 0)
      (upperDG H pppZR3 1 1 0) = C * d ^ 3 * 3456 + d ^ 4 * 768 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZR3]
    ring
  have hBj : H (upperNG H pppZR3 1 0 3)
      (upperDG H pppZR3 1 1 3) = d ^ 3 * C * 48384 - d ^ 4 * 25344 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZR3]
    ring
  have hA0 : H (upperNG H pppZR3 1 1 0)
      (upperDG H pppZR3 1 0 0) = -(C * d ^ 3 * 3456) + d ^ 4 * 192 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZR3]
    ring
  have hAj : H (upperNG H pppZR3 1 1 3)
      (upperDG H pppZR3 1 0 3) = -(d ^ 3 * C * 24192) + d ^ 4 * 12672 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZR3]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Plane probe** at `T₀` on the plane `A = 0`. -/
theorem pppQuarticI_A0_T_cross (C d : K) :
    eval pppZT (crossPoly (pppQuarticI 0 C d) 0 1) =
      -2304 * d ^ 7 * (3 * C + d) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuarticI 0 C d) with hH
  have hB : ∀ ℓ, lowerBG H pppZT 1 ℓ =
      ![d * 2, d * 2, d * 2, d * 6] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZT]
    ring
  have hA : ∀ ℓ, lowerAG H pppZT 1 ℓ =
      ![d, d, d, -(d * 3)] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZT] <;> ring
  have hB0 : H (upperNG H pppZT 1 0 0)
      (upperDG H pppZT 1 1 0) = d ^ 4 * 24 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZT]
    ring
  have hBj : H (upperNG H pppZT 1 0 1)
      (upperDG H pppZT 1 1 1) = C * d ^ 3 * 288 + d ^ 4 * 96 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZT]
    ring
  have hA0 : H (upperNG H pppZT 1 1 0)
      (upperDG H pppZT 1 0 0) = d ^ 4 * 12 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZT]
    ring
  have hAj : H (upperNG H pppZT 1 1 1)
      (upperDG H pppZT 1 0 1) = -(C * d ^ 3 * 144) - d ^ 4 * 48 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZT]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Ray probe** at `Z₃` on the ray `(A, C, D) = (0, -c, 3c)`. -/
theorem pppQuarticI_ray_Z3_cross (c : K) :
    eval pppZ3 (crossPoly (pppQuarticI 0 (-c) (3 * c)) 0 1) =
      39936 * c ^ 8 := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuarticI 0 (-c) (3 * c)) with hH
  have hB : ∀ ℓ, lowerBG H pppZ3 1 ℓ =
      ![-(c * 4), -(c * 3), -(c * 24), -(c * 4)] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZ3] <;>
      first | ring1 | (ring_nf; simp)
  have hA : ∀ ℓ, lowerAG H pppZ3 1 ℓ =
      ![0, c * 5, c * 31, c * 12] ℓ := by
    rw [hH, pppQuarticI, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZ3] <;> ring
  have hB0 : H (upperNG H pppZ3 1 0 0)
      (upperDG H pppZ3 1 1 0) = -(c ^ 4 * 240) := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ3]
    ring
  have hBj : H (upperNG H pppZ3 1 0 1)
      (upperDG H pppZ3 1 1 1) = -(c ^ 4 * 256) := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ3]
    ring
  have hA0 : H (upperNG H pppZ3 1 1 0)
      (upperDG H pppZ3 1 0 0) = c ^ 4 * 156 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ3]
    ring
  have hAj : H (upperNG H pppZ3 1 1 1)
      (upperDG H pppZ3 1 0 1) = 0 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, pppQuarticI, homog_pppQuartic]
    simp [pppQ4H, pppZ3]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **HC4 on the translation-invariant family** (characteristic `0`): if `pppQuarticI A C D` has
cross vanishing then `A = C = D = 0`. -/
theorem pppQuarticI_eq_zero_of_cross [CharZero K] {A C D : K}
    (h : MppCrossVanish (pppQuarticI A C D)) : A = 0 ∧ C = 0 ∧ D = 0 := by
  obtain ⟨hne, hzero⟩ := pppQuarticI_cross_cases h
  by_cases hA : A = 0
  · subst hA
    rcases hzero rfl with ⟨hC, hD⟩ | ⟨hD, -⟩
    · exact ⟨rfl, hC, hD⟩
    exfalso
    have hT := pppQuarticI_A0_T_cross C D
    rw [h] at hT
    have e : D = 3 * -C := by
      have : (-2304 * D ^ 7) * (3 * C + D) = 0 := by linear_combination -hT
      linear_combination (mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hD))
    have hI : pppQuarticI (0 : K) (-(-C)) (3 * -C) = pppQuarticI 0 C D := by rw [neg_neg, ← e]
    have hZ := pppQuarticI_ray_Z3_cross (-C)
    rw [hI, h] at hZ
    have hC : -C = 0 := ppp_zero_of_mul_pow (by norm_num : (39936 : K) ≠ 0) hZ.symm
    exact hD (by rw [e, hC, mul_zero])
  exfalso
  rcases hne hA with h3 | hAD | hAD
  · have e : A = -3 * D := by linear_combination h3
    subst e
    have hD : D ≠ 0 := fun hD ↦ hA (by rw [hD, mul_zero])
    have hk : D ^ 6 ≠ 0 := pow_ne_zero _ hD
    have h2 := pppQuarticI_Aeq3D_R2_cross C D
    have h3 := pppQuarticI_Aeq3D_R3_cross C D
    rw [h] at h2 h3
    have e2 : (D - 2 * C) * (9 * D - 14 * C) = 0 := by
      have : (147456 * D ^ 6) * ((D - 2 * C) * (9 * D - 14 * C)) = 0 := by
        linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hk)
    have e3 : (D - 3 * C) * (11 * D - 21 * C) = 0 := by
      have : (1327104 * D ^ 6) * ((D - 3 * C) * (11 * D - 21 * C)) = 0 := by
        linear_combination -h3
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hk)
    have hC : C = 0 := by
      rcases mul_eq_zero.mp e2 with e2 | e2 <;> rcases mul_eq_zero.mp e3 with e3 | e3
      · linear_combination e2 - e3
      · exact ppp_zero_of_mul (m := 1) (by norm_num) (by push_cast; linear_combination e3 - 11 * e2)
      · exact ppp_zero_of_mul (m := 13) (by norm_num) (by push_cast; linear_combination e2 - 9 * e3)
      · exact ppp_zero_of_mul (m := 35) (by norm_num)
          (by push_cast; linear_combination 11 * e2 - 9 * e3)
    exact hD (by
      rcases mul_eq_zero.mp e2 with e2 | e2
      · linear_combination e2 + 2 * hC
      · exact ppp_zero_of_mul (m := 9) (by norm_num) (by push_cast; linear_combination e2 + 14 * hC))
  · subst hAD
    have hk : A ^ 6 ≠ 0 := pow_ne_zero _ hA
    have hW := pppQuarticI_AeqD_W_cross C A
    have hZ := pppQuarticI_AeqD_Z2_cross C A
    rw [h] at hW hZ
    have eW : 4 * C + 5 * A = 0 := by
      have : (2048 * A ^ 6) * (A * (4 * C + 5 * A)) = 0 := by linear_combination -hW
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (by norm_num) hk))).resolve_left hA
    have eZ : 24 * C ^ 2 + 28 * C * A + 3 * A ^ 2 = 0 := by
      have : (-2048 * A ^ 6) * (24 * C ^ 2 + 28 * C * A + 3 * A ^ 2) = 0 := by
        linear_combination hZ.symm
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hk)
    exact hA (ppp_zero_of_mul_pow (k := 2) (by norm_num : (88 : K) ≠ 0)
      (by linear_combination 16 * eZ - (24 * (4 * C - 5 * A) + 112 * A) * eW))
  · subst hAD
    have hD : D ≠ 0 := fun hD ↦ hA (by rw [hD, neg_zero])
    have hT := pppQuarticI_AeqNegD_T_cross C D
    have hZ := pppQuarticI_AeqNegD_Z2_cross C D
    rw [h] at hT hZ
    have hC : C = 0 := by
      have : (-2048 * D ^ 7) * C = 0 := by linear_combination -hT
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hD))
    subst hC
    exact hD (ppp_zero_of_mul_pow (k := 8) (by norm_num : (512 : K) ≠ 0)
      (by linear_combination hZ.symm))

/-! ## HC4 for zero-diagonal quartics -/

/-- The quartic orbit sums live on size-4 sets (kernel). -/
private theorem pppQ4Terms_card : ∀ S : Finset (Fin 8), S.card ≠ 4 →
    ∀ i : Fin 6, ofList (pppQ4Terms i) S = 0 := by
  decide +kernel

private theorem pppQ4Coeff_card {A B C D E F : K} {S : Finset (Fin 8)} (hS : S.card ≠ 4) :
    pppQ4Coeff A B C D E F S = 0 := by
  simp [pppQ4Coeff, pppQ4Terms_card S hS]

private theorem pppQ3Coeff_card {a b c : K} {S : Finset (Fin 8)} (hS : S.card ≠ 3) :
    pppQ3Coeff a b c S = 0 := by
  obtain ⟨e0, e1, e2⟩ := (pppTerms_three S).2 hS
  simp [pppQ3Coeff, e0, e1, e2]

private theorem pppQ2Coeff_card {a b c : K} {S : Finset (Fin 8)} (hS : S.card ≠ 2) :
    pppQ2Coeff a b c S = 0 := by
  obtain ⟨e0, e1, e2⟩ := (pppTerms_two S).2 hS
  simp [pppQ2Coeff, e0, e1, e2]

/-- **HC4 for zero-diagonal `(+++)` quartics** (characteristic `0`): if
`8A + 6B + 24C + 24D + 6E + 2F = 0` and `pppQuartic A B C D E F` has cross vanishing, then all six
coefficients vanish. The translate `Q(· + 1)` is `Q + Q₃ + Q₂` (`pppQuartic_translate`), its
degree-2 and degree-3 parts are killed by HC2 and HC3 (`crossPoly_lowPart_vanish`), and the
remaining family `I(A, C, D)` by `pppQuarticI_eq_zero_of_cross`. -/
theorem pppQuartic_eq_zero_of_cross_of_diag [CharZero K] {A B C D E F : K}
    (hδ : 8 * A + 6 * B + 24 * C + 24 * D + 6 * E + 2 * F = 0)
    (h : MppCrossVanish (pppQuartic A B C D E F)) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set a₃ := A + B + 2 * C + D with ha₃
  set b₃ := 2 * C + 2 * D + E with hb₃
  set c₃ := A + 3 * D + F with hc₃
  set a₂ := 2 * A + 2 * B + 6 * C + 4 * D + E with ha₂
  set b₂ := 2 * A + B + 4 * C + 6 * D + E + F with hb₂
  set c₂ := 6 * C + 6 * D + 3 * E with hc₂
  -- the explicit coefficient vector of `Q(· + 1)`
  set c' : Coefficients (Fin 8) K := fun S ↦
    pppQ4Coeff A B C D E F S + pppQ3Coeff a₃ b₃ c₃ S + pppQ2Coeff a₂ b₂ c₂ S with hc'
  have hres : residual c' = fun f ↦ pppQuartic A B C D E F (fun i ↦ f i + 1) := by
    funext f
    have hlam : 4 * A + 3 * B + 12 * C + 12 * D + 3 * E + F = 0 := by
      have : (2 : K) * (4 * A + 3 * B + 12 * C + 12 * D + 3 * E + F) = 0 := by
        linear_combination hδ
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hsum : residual c' f = residual (pppQ4Coeff A B C D E F) f +
        residual (pppQ3Coeff a₃ b₃ c₃) f + residual (pppQ2Coeff a₂ b₂ c₂) f := by
      simp only [residual, hc', add_mul, Finset.sum_add_distrib]
    rw [hsum, residual_pppQ4Coeff, residual_pppQ3Coeff, residual_pppQ2Coeff,
      pppQuartic_translate, hlam, hδ]
    ring
  have hQ : pppQuartic A B C D E F = residual (pppQ4Coeff A B C D E F) :=
    funext fun f ↦ (residual_pppQ4Coeff A B C D E F f).symm
  have hcv : MppCrossVanish (residual c') := by
    have h1 := mppCrossVanish_translC (1 : K) (hQ ▸ h)
    have e : residual (translC 1 (pppQ4Coeff A B C D E F)) = residual c' := by
      rw [hres]
      funext f
      rw [residual_translC, ← hQ]
    rwa [e] at h1
  -- degree 2
  have hlow2 : ∀ S : Finset (Fin 8), S.card < 2 → c' S = 0 := fun S hS ↦ by
    simp only [hc', pppQ4Coeff_card (show S.card ≠ 4 by omega),
      pppQ3Coeff_card (show S.card ≠ 3 by omega), pppQ2Coeff_card (show S.card ≠ 2 by omega),
      add_zero]
  have hp2 : lowPart c' 2 = pppQ2Coeff a₂ b₂ c₂ := by
    funext S
    by_cases hS : S.card = 2
    · simp only [lowPart, hS, ite_true, hc', pppQ4Coeff_card (show S.card ≠ 4 by omega),
        pppQ3Coeff_card (show S.card ≠ 3 by omega), zero_add]
    · simp only [lowPart, hS, ite_false, pppQ2Coeff_card hS]
  have hcv2 : MppCrossVanish (pppQuadratic a₂ b₂ c₂) := by
    intro z j
    have := crossPoly_lowPart_vanish hlow2 0 j (fun z ↦ hcv z j) z
    rwa [hp2, show residual (pppQ2Coeff a₂ b₂ c₂) = pppQuadratic a₂ b₂ c₂ from
      funext fun f ↦ residual_pppQ2Coeff a₂ b₂ c₂ f] at this
  obtain ⟨e₁, e₂, e₃⟩ := pppQuadratic_eq_zero_of_cross hcv2
  -- degree 3
  have hlow3 : ∀ S : Finset (Fin 8), S.card < 3 → c' S = 0 := fun S hS ↦ by
    simp only [hc', pppQ4Coeff_card (show S.card ≠ 4 by omega),
      pppQ3Coeff_card (show S.card ≠ 3 by omega), e₁, e₂, e₃, zero_add]
    simp [pppQ2Coeff]
  have hp3 : lowPart c' 3 = pppQ3Coeff a₃ b₃ c₃ := by
    funext S
    by_cases hS : S.card = 3
    · simp only [lowPart, hS, ite_true, hc', pppQ4Coeff_card (show S.card ≠ 4 by omega),
        pppQ2Coeff_card (show S.card ≠ 2 by omega), zero_add, add_zero]
    · simp only [lowPart, hS, ite_false, pppQ3Coeff_card hS]
  have hcv3 : MppCrossVanish (pppCubic a₃ b₃ c₃) := by
    intro z j
    have := crossPoly_lowPart_vanish hlow3 0 j (fun z ↦ hcv z j) z
    rwa [hp3, show residual (pppQ3Coeff a₃ b₃ c₃) = pppCubic a₃ b₃ c₃ from
      funext fun f ↦ residual_pppQ3Coeff a₃ b₃ c₃ f] at this
  obtain ⟨f₁, f₂, f₃⟩ := pppCubic_eq_zero_of_cross hcv3
  -- the translation-invariant family
  have hB : B = -A - 2 * C - D := by linear_combination f₁
  have hE : E = -2 * C - 2 * D := by linear_combination f₂
  have hF : F = -A - 3 * D := by linear_combination f₃
  rw [hB, hE, hF] at h
  obtain ⟨hA, hC, hD⟩ := pppQuarticI_eq_zero_of_cross (A := A) (C := C) (D := D) h
  refine ⟨hA, ?_, hC, hD, ?_, ?_⟩
  · rw [hB, hA, hC, hD]; ring
  · rw [hE, hC, hD]; ring
  · rw [hF, hA, hD]; ring

/-! ## Two further quartic probes -/

/-- The probe point `N = (1; -1, 1, 1, 1; 0, …, 0)`. -/
def pppZN : Fin 11 → K := ![1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0]

/-- The probe point `Z₄ = (0; 0, 1, 2, 2; 0, 1, 1, 2, 1, 0)`. -/
def pppZ4 : Fin 11 → K := ![0, 0, 1, 2, 2, 0, 1, 1, 2, 1, 0]

/-- **Quartic probe** at `N` on the full `(+++)` quartic slice. -/
theorem pppQuartic_N_cross (A B C D E F : K) :
    eval pppZN (crossPoly (pppQuartic A B C D E F) 0 1) =
      2 * A ^ 5 * F * (A - D) * (A + D) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuartic A B C D E F) with hH
  have hB : ∀ ℓ, lowerBG H pppZN 1 ℓ =
      ![-A, -A, -A, A] ℓ := by
    rw [hH, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZN]
  have hA : ∀ ℓ, lowerAG H pppZN 1 ℓ =
      ![-D - F, -D - F, -D - F, D * 3 + F] ℓ := by
    rw [hH, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZN] <;>
      first | ring1 | (ring_nf; simp)
  have hB0 : H (upperNG H pppZN 1 0 0)
      (upperDG H pppZN 1 1 0) = -(F * A ^ 3) := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZN]
    first | ring1 | (ring_nf; simp)
  have hBj : H (upperNG H pppZN 1 0 1)
      (upperDG H pppZN 1 1 1) = -(F * A ^ 3) := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZN]
    first | ring1 | (ring_nf; simp)
  have hA0 : H (upperNG H pppZN 1 1 0)
      (upperDG H pppZN 1 0 0) = A ^ 2 * D * F * 3 + A ^ 2 * D ^ 2 * 3 + A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZN]
    ring
  have hAj : H (upperNG H pppZN 1 1 1)
      (upperDG H pppZN 1 0 1) = A ^ 2 * D * F * 3 + A ^ 2 * D ^ 2 * 5 - A ^ 4 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZN]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Quartic probe** at `Z₃` on the line `H(c, f) = pppQuartic 0 (-2c) c 0 (-2c) f`. -/
theorem pppQuartic_H_Z3_cross (c f : K) :
    eval pppZ3 (crossPoly (pppQuartic 0 (-2 * c) c 0 (-2 * c) f) 0 1) =
      1344 * c ^ 7 * (57 * f - 34 * c) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuartic 0 (-2 * c) c 0 (-2 * c) f) with hH
  have hB : ∀ ℓ, lowerBG H pppZ3 1 ℓ =
      ![c * 4, c * 3, -(c * 12), -(c * 14)] ℓ := by
    rw [hH, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZ3] <;>
      first | ring1 | (ring_nf; simp)
  have hA : ∀ ℓ, lowerAG H pppZ3 1 ℓ =
      ![-(c * 6), -(c * 5), c * 5, c * 6 + f * 6] ℓ := by
    rw [hH, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZ3] <;>
      first | ring1 | (ring_nf; simp)
  have hB0 : H (upperNG H pppZ3 1 0 0)
      (upperDG H pppZ3 1 1 0) = c ^ 4 * 336 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZ3]
    ring
  have hBj : H (upperNG H pppZ3 1 0 1)
      (upperDG H pppZ3 1 1 1) = c ^ 3 * f * 336 - c ^ 4 * 448 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZ3]
    ring
  have hA0 : H (upperNG H pppZ3 1 1 0)
      (upperDG H pppZ3 1 0 0) = -(c ^ 4 * 336) := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZ3]
    ring
  have hAj : H (upperNG H pppZ3 1 1 1)
      (upperDG H pppZ3 1 0 1) = -(c ^ 3 * f * 108) + c ^ 4 * 312 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZ3]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **Quartic probe** at `Z₄` on the line `H(c, f)`. -/
theorem pppQuartic_H_Z4_cross (c f : K) :
    eval pppZ4 (crossPoly (pppQuartic 0 (-2 * c) c 0 (-2 * c) f) 0 1) =
      2048 * c ^ 7 * (5 * f - 2 * c) := by
  rw [eval_crossPoly_eq_crossG]
  simp only [crossG, upperBG, upperAG]
  set H := homog (A := K) (pppQuartic 0 (-2 * c) c 0 (-2 * c) f) with hH
  have hB : ∀ ℓ, lowerBG H pppZ4 1 ℓ =
      ![c * 4, c * 2, -(c * 8), -(c * 8)] ℓ := by
    rw [hH, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerBG, lowerVecVal, pppQ4H, pppZ4] <;>
      first | ring1 | (ring_nf; simp)
  have hA : ∀ ℓ, lowerAG H pppZ4 1 ℓ =
      ![-(c * 6), -(c * 3), c * 4, c * 4 + f * 4] ℓ := by
    rw [hH, homog_pppQuartic]
    intro ℓ; fin_cases ℓ <;> simp [lowerAG, lowerVecVal, pppQ4H, pppZ4] <;>
      first | ring1 | (ring_nf; simp)
  have hB0 : H (upperNG H pppZ4 1 0 0)
      (upperDG H pppZ4 1 1 0) = c ^ 4 * 128 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZ4]
    ring
  have hBj : H (upperNG H pppZ4 1 0 1)
      (upperDG H pppZ4 1 1 1) = c ^ 3 * f * 128 - c ^ 4 * 128 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZ4]
    ring
  have hA0 : H (upperNG H pppZ4 1 1 0)
      (upperDG H pppZ4 1 0 0) = -(c ^ 4 * 128) := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZ4]
    ring
  have hAj : H (upperNG H pppZ4 1 1 1)
      (upperDG H pppZ4 1 0 1) = -(c ^ 3 * f * 48) + c ^ 4 * 96 := by
    simp only [upperNG, upperDG, hB, hA]
    rw [hH, homog_pppQuartic]
    simp [pppQ4H, pppZ4]
    ring
  rw [hB0, hBj, hA0, hAj]
  ring

/-- **The line `H(c, f)` is excluded** (characteristic `0`): if
`pppQuartic 0 (-2c) c 0 (-2c) f` has cross vanishing then `c = 0`. -/
theorem pppQuartic_H_eq_zero_of_cross [CharZero K] {c f : K}
    (h : MppCrossVanish (pppQuartic 0 (-2 * c) c 0 (-2 * c) f)) : c = 0 := by
  by_contra hc
  have hk : c ^ 7 ≠ 0 := pow_ne_zero _ hc
  have h3 := pppQuartic_H_Z3_cross c f
  have h4 := pppQuartic_H_Z4_cross c f
  rw [h] at h3 h4
  have e3 : 57 * f - 34 * c = 0 :=
    (mul_eq_zero.mp h3.symm).resolve_left (mul_ne_zero (by norm_num) hk)
  have e4 : 5 * f - 2 * c = 0 :=
    (mul_eq_zero.mp h4.symm).resolve_left (mul_ne_zero (by norm_num) hk)
  exact hc (ppp_zero_of_mul (m := 56) (by norm_num)
    (by push_cast; linear_combination 57 * e4 - 5 * e3))

end Quartic


end IntegrableSystems.CubeType
