module

public import IntegrableSystems.Classification.CubeTypeConfluentSBKPAgree
public import IntegrableSystems.Classification.CubeTypeU0DeclModuli
public import IntegrableSystems.Classification.CubeTypeHomRedKindVertex
public import IntegrableSystems.Classification.CubeTypeHomogeneousProbes

/-!
# The declared class of the confluent Schwarzian BKP rule contains no homogeneous rule

* `homogC_sBKPc`: the pair homogenization of `sBKP_{2a}` is
  `D₁₃D₂₇D₅₄D₆₀ − D₀₅D₄₆D₃₂D₇₁`, `D_ij = n_i e_j − n_j e_i + a(|i| − |j|) e_i e_j`.
* `eval_cubePull_sBKPc`: hence the common pullback by `g = (u, v, w, z)` evaluates to the same
  product with `D_ij = Δ(x_i − x_j) + a(|i| − |j|)(w x_i + z)(w x_j + z)`, `Δ = gdet g`.
* `cubePull_dilate_sBKPc`: the common dilation `x ↦ l·x` maps `sBKP_c` to `l⁴·sBKP_{c/l}`;
  `comOrbit_sBKPc_one`: for `c ≠ 0`, `sBKP_c` is in the common orbit of `sBKP_1`.
* `not_signHom_of_comOrbit_sBKPc`: for `c ≠ 0` no member of the common orbit is sign-homogeneous
  (evaluation at five explicit points).
* `comOrbit_of_u0DeclEquiv_sBKPc`: the declared class of `sBKP_c` lies in its common orbit
  (via `comOrbit_of_u0DeclEquiv`).
* `not_u0DeclEquiv_sBKPc_of_signHom`, `not_u0DeclEquiv_sBKPc_homogeneous`: **no sign-homogeneous,
  in particular no homogeneous, multiaffine rule is `U0DeclEquiv` to `sBKP_c`** (`c ≠ 0`,
  infinite field, `2 ≠ 0`).

Scope: the declared relation `U0DeclEquiv` (scalars, witnessed common Möbius maps, `ρ`, the
admitted checkerboard twist). The lattice translation `latShift` is not a declared step, and
`sBKP_c` is a lattice translation of `sBKP`. Not a classification, not O2-complete, no BHCC
statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConfluentSBKP

open Function Finset MvPolynomial Multiaffine Symmetry

noncomputable section

variable {K : Type*} [Field K]

/-- The integer table as a sparse coefficient list. -/
private theorem ofList_eq_sparseCoeff (L : List (Finset (Fin 8) × ℤ)) :
    (fun S ↦ ((ofList L S : ℤ) : K)) =
      CubicFamilies.sparseCoeff (L.map fun p ↦ (p.1, (p.2 : K))) := by
  funext S
  induction L with
  | nil => simp [ofList, CubicFamilies.sparseCoeff]
  | cons p L ih =>
    simp only [ofList, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    rw [ih]
    simp only [CubicFamilies.sparseCoeff, eq_comm (a := S)]
    split_ifs <;> simp

private theorem homogC_ofList (L : List (Finset (Fin 8) × ℤ)) (n e : Fin 8 → K) :
    homogC (fun S ↦ ((ofList L S : ℤ) : K)) n e =
      (L.map fun p ↦ (p.2 : K) * ∏ i, if i ∈ p.1 then n i else e i).sum := by
  rw [ofList_eq_sparseCoeff, CubicFamilies.homogC_sparseCoeff, CubicFamilies.sparseForm,
    List.map_map]
  rfl

private theorem homogC_coeffC (c : K) (n e : Fin 8 → K) :
    homogC (coeffC c) n e = homogC (fun S ↦ ((ofList bkpTerms S : ℤ) : K)) n e +
      c * homogC (fun S ↦ ((ofList q3Terms S : ℤ) : K)) n e +
      c ^ 2 * homogC (fun S ↦ ((ofList q2Terms S : ℤ) : K)) n e := by
  unfold homogC
  simp only [coeffC, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- The homogenized difference `n_i e_j − n_j e_i + s·e_i e_j`. -/
def hD (n e : Fin 8 → K) (s : K) (i j : Fin 8) : K := n i * e j - n j * e i + s * e i * e j

/-- **Pair homogenization of `sBKP_{2a}`**: a difference of two products of four `hD`. -/
theorem homogC_sBKPc (a : K) (n e : Fin 8 → K) :
    homogC (fun S ↦ (sBKPc (2 * a)).coeff (squarefreeExponent S)) n e =
      hD n e 0 1 3 * hD n e (-2 * a) 2 7 * hD n e 0 5 4 * hD n e (2 * a) 6 0 -
        hD n e (-2 * a) 0 5 * hD n e 0 4 6 * hD n e 0 3 2 * hD n e (2 * a) 7 1 := by
  simp only [coeff_sBKPc]
  rw [show (fun S ↦ coeffC (2 * a) S) = coeffC (2 * a) from rfl, homogC_coeffC, homogC_ofList,
    homogC_ofList, homogC_ofList]
  simp [bkpTerms, q3Terms, q2Terms, hD, Fin.prod_univ_eight]
  ring

/-- **Evaluation of a common pullback of `sBKP_{2a}`**, with `Δ = uz − vw`, `e_k = w x_k + z`. -/
theorem eval_cubePull_sBKPc (a u v w z : K) (x : Fin 8 → K) :
    eval x (cubePull (sBKPc (2 * a)) (fun _ ↦ (u, v, w, z))) =
      let Δ := u * z - v * w
      let E : Fin 8 → K := fun k ↦ w * x k + z
      (Δ * (x 1 - x 3)) * (Δ * (x 2 - x 7) - 2 * a * E 2 * E 7) * (Δ * (x 5 - x 4)) *
          (Δ * (x 6 - x 0) + 2 * a * E 6 * E 0) -
        (Δ * (x 0 - x 5) - 2 * a * E 0 * E 5) * (Δ * (x 4 - x 6)) * (Δ * (x 3 - x 2)) *
          (Δ * (x 7 - x 1) + 2 * a * E 7 * E 1) := by
  rw [eval_cubePull, homogC_sBKPc]
  simp only [hD]
  ring

/-- **The common dilation rescales the parameter**: `sBKP_c(l·x) = l⁴ sBKP_{c/l}(x)`. -/
theorem cubePull_dilate_sBKPc [Infinite K] (h2 : (2 : K) ≠ 0) (c : K) {l : K} (hl : l ≠ 0) :
    cubePull (sBKPc c) (fun _ ↦ (l, 0, 0, 1)) = C (l ^ 4) * sBKPc (c / l) := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hc : c = 2 * (c / 2) := by field_simp
  have hc' : c / l = 2 * (c / 2 / l) := by field_simp
  rw [map_mul, eval_C]
  conv_lhs => rw [hc]
  rw [eval_cubePull_sBKPc, hc', eval_sBKPc_two_mul]
  simp only [schwarzianBKP, wtK]
  simp
  field_simp
  ring

/-- For `c ≠ 0`, `sBKP_c` is in the common orbit of `sBKP_1`. -/
theorem comOrbit_sBKPc_one [Infinite K] (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0) :
    ComOrbit (sBKPc 1) (sBKPc c) := by
  refine ⟨c ^ 4, pow_ne_zero 4 hc, false, (1 / c, 0, 0, 1), by simp [gdet, hc], ?_⟩
  rw [Bool.cond_false, cubePull_dilate_sBKPc h2 1 (one_div_ne_zero hc), ← mul_assoc, ← C_mul]
  rw [show c ^ 4 * (1 / c) ^ 4 = 1 by field_simp, C_1, one_mul, one_div_one_div]

/-- The core: no nonzero multiple of a common pullback (`Δ ≠ 0`) of `sBKP_{2a}`, `a ≠ 0`, is
sign-homogeneous. -/
private theorem not_signHom_core (h2 : (2 : K) ≠ 0) {a κ : K} (ha : a ≠ 0) (hκ : κ ≠ 0)
    {u v w z : K} (hg : u * z - v * w ≠ 0) :
    ¬SignHom (evalP (C κ * cubePull (sBKPc (2 * a)) (fun _ ↦ (u, v, w, z)))) := by
  rintro ⟨ε, hε⟩
  have key : ∀ x : Fin 8 → K, eval (fun j ↦ -x j) (cubePull (sBKPc (2 * a))
      (fun _ ↦ (u, v, w, z))) = ε * eval x (cubePull (sBKPc (2 * a)) (fun _ ↦ (u, v, w, z))) := by
    intro x
    have := hε x
    simp only [evalP, map_mul, eval_C] at this
    apply mul_left_cancel₀ hκ
    linear_combination this
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  by_cases hz : z = 0
  · subst hz
    have hv : v ≠ 0 := by intro hv; apply hg; rw [hv]; ring
    have hw : w ≠ 0 := by intro hw; apply hg; rw [hw]; ring
    have E11 := key ![1, 1, 1, 0, 1, 2, 1, 1]
    have E10 := key ![1, 1, 1, 0, 1, 2, 1, 0]
    simp only [eval_cubePull_sBKPc] at E11 E10
    simp at E11 E10
    have k1 : (ε - 1) * (4 * a ^ 2 * v ^ 2 * w ^ 6) = 0 := by linear_combination E11
    have hε1 : ε = 1 := by
      have := (mul_eq_zero.mp k1).resolve_right (by simp [h4, ha, hv, hw])
      linear_combination this
    rw [hε1] at E10
    have k2 : 4 * a * v ^ 3 * w ^ 5 = 0 := by linear_combination -E10
    simp [h4, ha, hv, hw] at k2
  · have E00 := key ![0, 1, 0, 0, 0, 1, 0, 0]
    have E10 := key ![0, 1, 1, 0, 0, 1, 0, 0]
    have E01 := key ![0, 1, 0, 0, 0, 1, 0, 1]
    simp only [eval_cubePull_sBKPc] at E00 E10 E01
    simp at E00 E10 E01
    have k1 : (ε - 1) * (4 * a ^ 2 * z ^ 4 * (u * z - v * w) ^ 2) = 0 := by
      linear_combination -E00
    have hε1 : ε = 1 := by
      have := (mul_eq_zero.mp k1).resolve_right (by simp [h4, ha, hz, hg])
      linear_combination this
    rw [hε1] at E10 E01
    have k2 : 2 * a * z ^ 2 * (u * z - v * w) ^ 2 * (4 * (u * z - v * w)) = 0 := by
      linear_combination E01 - E10
    simp [h2, h4, ha, hz, hg] at k2

/-- **No member of the common orbit of `sBKP_c` (`c ≠ 0`) is sign-homogeneous** (infinite `K`,
`2 ≠ 0`). -/
theorem not_signHom_of_comOrbit_sBKPc [Infinite K] (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0)
    {P : MvPolynomial (Fin 8) K} (h : ComOrbit (sBKPc c) P) : ¬SignHom (evalP P) := by
  obtain ⟨κ, hκ, e, ⟨u, v, w, z⟩, hg, rfl⟩ := h
  have ha : c / 2 ≠ 0 := div_ne_zero hc h2
  have hcc : c = 2 * (c / 2) := by field_simp
  simp only [gdet] at hg
  cases e
  · rw [Bool.cond_false, hcc]
    exact not_signHom_core h2 ha hκ hg
  · rw [Bool.cond_true, rename_gen_two_sBKPc, cubePull_C_mul, ← mul_assoc, ← C_mul, hcc]
    exact not_signHom_core h2 ha (mul_ne_zero hκ (neg_ne_zero.mpr one_ne_zero)) hg

/-- **The declared class of `sBKP_c` lies in its common orbit** (`c ≠ 0`). -/
theorem comOrbit_of_u0DeclEquiv_sBKPc [Infinite K] (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0)
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h : U0DeclEquiv (evalP (sBKPc c)) (evalP R)) : ComOrbit (sBKPc c) R :=
  comOrbit_of_u0DeclEquiv (polyMA_sBKPc c) (fun _ hP ↦ not_signHom_of_comOrbit_sBKPc h2 hc hP)
    hR h

/-- **No sign-homogeneous multiaffine rule is declared equivalent to `sBKP_c`** (`c ≠ 0`). -/
theorem not_u0DeclEquiv_sBKPc_of_signHom [Infinite K] (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0)
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hs : SignHom (evalP R)) :
    ¬U0DeclEquiv (evalP (sBKPc c)) (evalP R) := fun h ↦
  not_signHom_of_comOrbit_sBKPc h2 hc (comOrbit_of_u0DeclEquiv_sBKPc h2 hc hR h) hs

/-- **`sBKP_c` (`c ≠ 0`) has no homogeneous declared representative**, of any degree (infinite
`K`, `2 ≠ 0`). -/
theorem not_u0DeclEquiv_sBKPc_homogeneous [Infinite K] (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0)
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {d : ℕ} (hd : R.IsHomogeneous d) :
    ¬U0DeclEquiv (evalP (sBKPc c)) (evalP R) :=
  not_u0DeclEquiv_sBKPc_of_signHom h2 hc hR (HomRedKindVertex.signHom_of_isHomogeneous hd)

end

end IntegrableSystems.CubeType.ConfluentSBKP
