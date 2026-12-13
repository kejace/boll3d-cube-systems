module

public import IntegrableSystems.BHCC.Certificates4Converse
public import IntegrableSystems.Classification.CubeTypeN2Support
public import IntegrableSystems.Classification.CubeTypeN2T0Global

/-!
# Solve-dependence determinants force the 4D regularity polynomial

`BHCC/Certificates4Converse` proves `Consistent5 Q → GenericAgree4 Q` for multiaffine `Q`
under the hypothesis `regPoly4 Q ≠ 0`, and shows that the unrestricted converse is false.
This file derives `regPoly4 Q ≠ 0` from a condition that does not use consistency: each
weight-three vertex `w3 k` of the 4-cube enters the top solve non-degenerately, i.e. some
`2 × 2` solve determinant `solveDet4 Q (w3 k) f` is nonzero.

* `w3`, `solveDet4`: the weight-three vertices and the solve-dependence determinant;
* `exists_slope4_ne_zero_of_solveDet4`, `exists_solve4_eq_of_solveDet4`: a nonzero
  determinant gives a nonzero slope, and the solved top can be prescribed by choosing the
  `u` entry (one-face Möbius inversion);
* `lowerA4_ne_zero_of_slope4`: one nonzero slope makes every lower slope polynomial nonzero;
* `upperScale4_ne_zero_of_ne`, `eval_upperA4_of_ne`: the upper evaluation identity needs only
  the four lower slopes that upper face `i` reads;
* `pairVertex` (`z_{ij}`), `upperA4_ne_zero_of_solveDet4`: over an infinite field the four
  determinant hypotheses make every upper slope polynomial nonzero (the private vertices
  `z_{ij}` serve first as targets of the four read solves, then are re-chosen by Möbius
  inversion);
* `regPoly4_ne_zero_of_solveDet4`, `consistent5_iff_genericAgree4_of_solveDet4`;
* `splitDet_ne_zero_of_irreducible`, `multiAffine4_polyFn`,
  `exists_solveDet4_ne_zero_of_irreducible`, `genericAgree4_of_consistent5_of_irreducible`:
  for an irreducible multiaffine polynomial `P` with all four `w3 k` among its variables,
  `Consistent5 (polyFn P) → GenericAgree4 (polyFn P)`.

Scope: a bridge under explicit determinant hypotheses (no consistency is used for
`G₄ ≠ 0`); not a BHCC result. Irreducible `Q` independent of some weight-three vertex are not
covered.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

variable {K : Type*} [Field K]

/-- The polynomial ring of the 26 initial values of the 5-cube. -/
local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-! ## The solve-dependence determinant -/

/-- The weight-three vertex of the 4-cube missing coordinate `k`. -/
def w3 (k : Fin 4) : Cube.Vertex 4 := update top4V k false

/-- The solve-dependence determinant `g(0,0) g(1,1) - g(1,0) g(0,1)` of the values
`g(t, z) = Q (f[top := t, u := z])`. -/
def solveDet4 (Q : (Cube.Vertex 4 → K) → K) (u : Cube.Vertex 4) (f : Cube.Vertex 4 → K) : K :=
  Q (update (update f top4V 0) u 0) * Q (update (update f top4V 1) u 1) -
    Q (update (update f top4V 1) u 0) * Q (update (update f top4V 0) u 1)

/-- A weight-three vertex is not the top. -/
theorem w3_ne_top (k : Fin 4) : w3 k ≠ top4V := by
  intro h
  have := congrFun h k
  simp [w3] at this

/-- The determinant does not see the top entry of `f`. -/
theorem solveDet4_update_top (Q : (Cube.Vertex 4 → K) → K) (u : Cube.Vertex 4)
    (f : Cube.Vertex 4 → K) (c : K) : solveDet4 Q u (update f top4V c) = solveDet4 Q u f := by
  simp [solveDet4, update_idem]

/-- The determinant does not see the `u` entry of `f`. -/
theorem solveDet4_update_self (Q : (Cube.Vertex 4 → K) → K) {u : Cube.Vertex 4}
    (hu : u ≠ top4V) (f : Cube.Vertex 4 → K) (c : K) :
    solveDet4 Q u (update f u c) = solveDet4 Q u f := by
  have h (t z : K) : update (update (update f u c) top4V t) u z = update (update f top4V t) u z := by
    rw [update_comm hu c t f, update_idem]
  simp only [solveDet4, h]

variable {Q : (Cube.Vertex 4 → K) → K}

omit [Field K] in
/-- Commuting the `u` update past the top update. -/
private theorem update_u_top {u : Cube.Vertex 4} (hu : u ≠ top4V) (f : Cube.Vertex 4 → K)
    (z t : K) : update (update f u z) top4V t = update (update f top4V t) u z :=
  update_comm hu z t f

/-- **A nonzero determinant gives a nonzero slope.** -/
theorem exists_slope4_ne_zero_of_solveDet4 {u : Cube.Vertex 4} {f : Cube.Vertex 4 → K}
    (hΔ : solveDet4 Q u f ≠ 0) : ∃ g : Cube.Vertex 4 → K, slope4 Q g ≠ 0 := by
  by_cases hu : u = top4V
  · subst hu
    exfalso
    apply hΔ
    simp only [solveDet4, update_idem]
    ring
  by_contra hall
  push Not at hall
  have h0 := hall (update f u 0)
  have h1 := hall (update f u 1)
  simp only [slope4, update_u_top hu, sub_eq_zero] at h0 h1
  apply hΔ
  rw [solveDet4, h0, h1]
  ring

/-- With the two zero-test hypotheses absent, the determinant vanishes: if both `r = 0` and
`r = 1` give `g(r, 1) = g(r, 0)`, then `solveDet4 Q u f = 0`. -/
theorem exists_target_of_solveDet4 {u : Cube.Vertex 4} {f : Cube.Vertex 4 → K}
    (hΔ : solveDet4 Q u f ≠ 0) :
    ∃ r : K, Q (update (update f top4V r) u 1) ≠ Q (update (update f top4V r) u 0) := by
  by_contra hall
  push Not at hall
  apply hΔ
  rw [solveDet4, hall 0, hall 1]
  ring

/-- Bilinear interpolation of `g(t, z) = Q (f[top := t, u := z])`. -/
private theorem solveF_bilin (hQ : MultiAffine4 Q) {u : Cube.Vertex 4} (hu : u ≠ top4V)
    (f : Cube.Vertex 4 → K) (t z : K) :
    Q (update (update f top4V t) u z) =
      Q (update (update f top4V 0) u 0) +
        t * (Q (update (update f top4V 1) u 0) - Q (update (update f top4V 0) u 0)) +
        z * (Q (update (update f top4V 0) u 1) - Q (update (update f top4V 0) u 0)) +
        t * z * (Q (update (update f top4V 1) u 1) - Q (update (update f top4V 1) u 0) -
          Q (update (update f top4V 0) u 1) + Q (update (update f top4V 0) u 0)) := by
  have hz := hQ (update f top4V t) u z
  have ht (z' : K) := hQ (update f u z') top4V t
  simp only [update_u_top hu] at hz ht
  rw [hz, ht 0, ht 1]
  ring

/-- **One-face Möbius inversion**: with a nonzero determinant, the solved top can be set to
any `r` with `g(r, 1) ≠ g(r, 0)` by choosing the `u` entry, at a regular point. -/
theorem exists_solve4_eq_of_solveDet4 (hQ : MultiAffine4 Q) {u : Cube.Vertex 4}
    (hu : u ≠ top4V) {f : Cube.Vertex 4 → K} (hΔ : solveDet4 Q u f ≠ 0) {r : K}
    (hr : Q (update (update f top4V r) u 1) ≠ Q (update (update f top4V r) u 0)) :
    ∃ z : K, slope4 Q (update f u z) ≠ 0 ∧ solve4 Q (update f u z) = r := by
  set a := Q (update (update f top4V 0) u 0) with ha
  set b := Q (update (update f top4V 1) u 0) with hb
  set c := Q (update (update f top4V 0) u 1) with hc
  set d := Q (update (update f top4V 1) u 1) with hd
  have hF := solveF_bilin hQ hu f
  rw [← ha, ← hb, ← hc, ← hd] at hF
  have hΔ' : a * d - b * c ≠ 0 := hΔ
  have hr' : (c - a) + r * (d - b - c + a) ≠ 0 := by
    intro h; apply hr; rw [hF, hF]; linear_combination h
  have hslope (z : K) : slope4 Q (update f u z) = (b - a) + z * (d - b - c + a) := by
    rw [slope4, update_u_top hu, update_u_top hu, hF, hF]; ring
  have hsolve (z : K) : solve4 Q (update f u z) =
      -(a + z * (c - a)) / ((b - a) + z * (d - b - c + a)) := by
    rw [solve4, hslope, update_u_top hu, hF]; congr 1; ring
  set z := -(a + r * (b - a)) / ((c - a) + r * (d - b - c + a)) with hz
  have hroot : a + r * (b - a) + z * ((c - a) + r * (d - b - c + a)) = 0 := by
    rw [hz]; field_simp; ring
  have hs : (b - a) + z * (d - b - c + a) ≠ 0 := by
    intro h0
    have h1 : a + z * (c - a) = 0 := by linear_combination hroot - r * h0
    apply hΔ'
    linear_combination (d - b - c + a) * h1 - (c - a) * h0
  refine ⟨z, by rw [hslope]; exact hs, ?_⟩
  rw [hsolve, div_eq_iff hs]
  linear_combination -hroot

/-! ## Lower and upper factors of `G₄` -/

/-- **Lower factors**: a single nonzero slope makes every lower slope polynomial nonzero. -/
theorem lowerA4_ne_zero_of_slope4 (hQ : MultiAffine4 Q) {f : Cube.Vertex 4 → K}
    (hf : slope4 Q f ≠ 0) (j : Fin 5) : lowerA4 Q j ≠ 0 := by
  intro h0
  apply hf
  rw [← slope4_update_top Q f 0, ← lower4_removeNth j f, slope4_update_top, ← eval_lowerA4 hQ,
    h0, map_zero]

/-- The weight-four vertex of upper face `i` misses a coordinate other than `i`. -/
theorem missCoord_insertNth_true_ne (i : Fin 5) (v : Cube.Vertex 4) :
    missCoord (Fin.insertNth i true v) ≠ i ∨ Cube.weight (Fin.insertNth i true v) ≠ 4 := by
  revert i v; decide

/-- Each evaluated upper denominator of face `i` is `1` or a lower slope `j ≠ i`. -/
private theorem eval_upperD4_one_ne_zero_of_ne (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K)
    {i : Fin 5} (hlow : ∀ j, j ≠ i → slope4 Q (lower4 a j) ≠ 0) (v : Cube.Vertex 4) :
    eval a (upperD4 Q 1 i v) ≠ 0 := by
  rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
  · simp [upperD4, h3]
  · simp only [upperD4, h4, lt_irrefl, ite_false, ite_true, eval_lowerA4 hQ]
    exact hlow _ ((missCoord_insertNth_true_ne i v).resolve_right (not_not.mpr h4))
  · simp [upperD4, h5, weight_top5]

/-- **The upper scale needs only the lower slopes read by face `i`.** -/
theorem upperScale4_ne_zero_of_ne (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) {i : Fin 5}
    (hlow : ∀ j, j ≠ i → slope4 Q (lower4 a j) ≠ 0) : upperScale4 Q a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ ↦ eval_upperD4_one_ne_zero_of_ne hQ a hlow v

/-- Off the top, the evaluated upper numerators do not depend on the top entry `c`. -/
private theorem eval_upperN4' (a : Cube.InitialData 4 K) (i : Fin 5) (c : 𝓡) :
    (fun v ↦ eval a (upperN4 Q c i v)) =
      update (fun v ↦ eval a (upperN4 Q 0 i v)) top4V (eval a c) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [upperN4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperN4, h3]
    · simp [upperN4, h4]
    · exact absurd h5 hx

/-- Off the top, the evaluated upper denominators do not depend on the top entry `c`. -/
private theorem eval_upperD4' (a : Cube.InitialData 4 K) (i : Fin 5) (c : 𝓡) :
    (fun v ↦ eval a (upperD4 Q c i v)) =
      update (fun v ↦ eval a (upperD4 Q 0 i v)) top4V (eval a c) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [upperD4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperD4, h3]
    · simp [upperD4, h4]
    · exact absurd h5 hx

/-- The evaluated upper pairs are the upper face scaled by the denominators (lower slopes
`j ≠ i` only). -/
private theorem upper_scaled4_of_ne (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) {i : Fin 5}
    (hlow : ∀ j, j ≠ i → slope4 Q (lower4 a j) ≠ 0) (c : K) :
    homog4 Q (update (fun v ↦ eval a (upperN4 Q 0 i v)) top4V c)
        (fun v ↦ eval a (upperD4 Q 1 i v)) =
      upperScale4 Q a i * Q (update (upper4 Q a i) top4V c) := by
  rw [homog4_scaled hQ (f := update (upper4 Q a i) top4V c), upperScale4]
  intro v
  by_cases hv : v = top4V
  · subst hv
    simp [upperD4, insertNth_true_top4, weight_top5]
  · rw [update_of_ne hv, update_of_ne hv]
    have hx : Fin.insertNth i true v ≠ top5V := fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp [upperN4, upperD4, upper4, ext1, h3]
    · have hs := hlow (missCoord (Fin.insertNth i true v))
        ((missCoord_insertNth_true_ne i v).resolve_right (not_not.mpr h4))
      simp only [upperN4, upperD4, upper4, ext1, h4, lt_irrefl, dite_false,
        ↓reduceIte, map_neg, eval_lowerB4 hQ, eval_lowerA4 hQ, lowerVal4, solve4, lower4_update_top]
      field_simp
    · exact absurd h5 hx

/-- **Upper evaluation without the own lower face**: with the four lower slopes `j ≠ i`
nonzero, `eval_a A'_i = λ_i(a) * slope4 Q (upper4 Q a i)`. -/
theorem eval_upperA4_of_ne (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) {i : Fin 5}
    (hlow : ∀ j, j ≠ i → slope4 Q (lower4 a j) ≠ 0) :
    eval a (upperA4 Q i) = upperScale4 Q a i * slope4 Q (upper4 Q a i) := by
  have hD := eval_upperD4' (Q := Q) a i 1
  rw [map_one] at hD
  rw [upperA4, eval_homog4, eval_upperN4', eval_upperD4', map_one, map_zero, homog4_update_top,
    ← hD, upper_scaled4_of_ne hQ a hlow, upper_scaled4_of_ne hQ a hlow, slope4]
  ring

/-! ## The private vertices -/

/-- The 5-cube vertex with every coordinate true except `i` and `j`. -/
def pairVertex (i j : Fin 5) : Cube.Vertex 5 := fun x ↦ decide (x ≠ i) && decide (x ≠ j)

/-- `z_{ij}` (`i ≠ j`) has weight three, so it is an initial vertex. -/
theorem weight_pairVertex {i j : Fin 5} (h : i ≠ j) : Cube.weight (pairVertex i j) = 3 := by
  revert i j; decide

/-- In the local frame of lower face `j`, the pair vertex `z_{ij}` is `w3 k` when
`j.succAbove k = i`. -/
theorem insertNth_w3_eq_pairVertex {i j : Fin 5} {k : Fin 4} (h : j.succAbove k = i) :
    (Fin.insertNth j false (w3 k) : Cube.Vertex 5) = pairVertex i j := by
  subst h; revert j k; decide

/-- `z_{ij}` is true off `{i, j}`, so it lies in no lower face other than `i` and `j`. -/
theorem pairVertex_apply_of_ne {i j j' : Fin 5} (hi : j' ≠ i) (hj : j' ≠ j) :
    pairVertex i j j' = true := by
  simp [pairVertex, hi, hj]

/-- The position of `z_{ij}` in lower face `j`. -/
private def pairPos (i j : Fin 5) : Cube.Vertex 4 := Fin.removeNth j (pairVertex i j)

private theorem pairPos_ne_top {i j : Fin 5} (h : i ≠ j) : pairPos i j ≠ top4V := by
  revert i j; decide

private theorem insertNth_pairPos {i j : Fin 5} (h : i ≠ j) :
    (Fin.insertNth j false (pairPos i j) : Cube.Vertex 5) = pairVertex i j := by
  revert i j; decide

private theorem pairPos_eq_w3 {i j : Fin 5} {k : Fin 4} (h : j.succAbove k = i) :
    pairPos i j = w3 k := by
  rw [pairPos, ← insertNth_w3_eq_pairVertex h, Fin.removeNth_insertNth]

private theorem private_iff (i j : Fin 5) (v : Cube.Vertex 4) (h : i ≠ j) :
    ((Fin.insertNth j false v : Cube.Vertex 5) i = false ∧
      Cube.weight (Fin.insertNth j false v : Cube.Vertex 5) = 3) ↔ v = pairPos i j := by
  revert i j v; decide

private theorem missCoord_pairVertex {i j : Fin 5} (h : i ≠ j) :
    missCoord (update (pairVertex i j) i true) = j := by
  revert i j; decide

private theorem insertNth_false_eq_pairVertex (i : Fin 5) (v : Cube.Vertex 4)
    (h : Cube.weight (Fin.insertNth i true v) = 4) :
    (Fin.insertNth i false v : Cube.Vertex 5) = pairVertex i (missCoord (Fin.insertNth i true v)) := by
  revert i v; decide

/-! ## The upper factors -/

/-- Slopes agreeing off the top. -/
private theorem slope4_congr (Q : (Cube.Vertex 4 → K) → K) {f g : Cube.Vertex 4 → K}
    (h : ∀ v, v ≠ top4V → f v = g v) : slope4 Q f = slope4 Q g := by
  rw [← slope4_update_top Q f 0, ← slope4_update_top Q g 0]
  congr 1
  funext v
  by_cases hv : v = top4V
  · subst hv; simp
  · rw [update_of_ne hv, update_of_ne hv, h v hv]

/-- Upper face `i` with the four weight-four entries replaced by the private variables. -/
private noncomputable def privVec (c : 𝓡) (i : Fin 5) (v : Cube.Vertex 4) : 𝓡 :=
  if h : Cube.weight (Fin.insertNth i true v) < 4 then X ⟨_, h⟩
  else if h' : Cube.weight (Fin.insertNth i false v) < 4 then X ⟨_, h'⟩ else c

private theorem eval_privVec (p : Cube.InitialData 4 K) (c : 𝓡) (i : Fin 5) :
    (fun v ↦ eval p (privVec c i v)) = update (fun v ↦ eval p (privVec 0 i v)) top4V (eval p c) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [privVec, insertNth_true_top4, weight_top5, weight_insertNth_false_top]
  · rw [update_of_ne hv]
    have h := lower4_of_ne_top i hv
    simp only [privVec, h, dite_true]

private theorem eval_homog4_one (hQ : MultiAffine4 Q) (p : Cube.InitialData 4 K)
    (V : Cube.Vertex 4 → 𝓡) : eval p (homog4 Q V 1) = Q (fun v ↦ eval p (V v)) := by
  rw [eval_homog4]
  simp only [Pi.one_apply, map_one]
  exact homog4_one hQ _

variable (Q) in
/-- The top slope of upper face `i` with private targets. -/
private noncomputable def privSlope (i : Fin 5) : 𝓡 := homog4 Q (privVec 1 i) 1 - homog4 Q (privVec 0 i) 1

private theorem eval_privSlope (hQ : MultiAffine4 Q) (p : Cube.InitialData 4 K) (i : Fin 5) :
    eval p (privSlope Q i) = slope4 Q (fun v ↦ eval p (privVec 0 i v)) := by
  rw [privSlope, map_sub, eval_homog4_one hQ, eval_homog4_one hQ, eval_privVec p 1,
    eval_privVec p 0, map_one, map_zero, slope4]
  simp only [update_idem]

/-- Lower face `j` with the top entry `t` and the private entry `z`. -/
private noncomputable def lowerFaceVec (i j : Fin 5) (t z : 𝓡) : Cube.Vertex 4 → 𝓡 :=
  update (update (lowerVec4 0 j) top4V t) (pairPos i j) z

private theorem eval_lowerFaceVec (p : Cube.InitialData 4 K) (i j : Fin 5) (t z : 𝓡) :
    (fun v ↦ eval p (lowerFaceVec i j t z v)) =
      update (update (lower4 p j) top4V (eval p t)) (pairPos i j) (eval p z) := by
  show (MvPolynomial.eval p) ∘ _ = _
  rw [lowerFaceVec, comp_update, comp_update]
  have := eval_lowerVec4 p 0 j
  rw [map_zero] at this
  change (MvPolynomial.eval p) ∘ lowerVec4 0 j = _ at this
  rw [this, update_idem]

variable (Q) in
/-- The determinant of lower face `j` at its private position. -/
private noncomputable def detPoly (i j : Fin 5) : 𝓡 :=
  homog4 Q (lowerFaceVec i j 0 0) 1 * homog4 Q (lowerFaceVec i j 1 1) 1 -
    homog4 Q (lowerFaceVec i j 1 0) 1 * homog4 Q (lowerFaceVec i j 0 1) 1

/-- The private target variable of lower face `j`. -/
private noncomputable def tgtVar (i j : Fin 5) : 𝓡 :=
  if h : Cube.weight (pairVertex i j) < 4 then X ⟨_, h⟩ else 0

private theorem eval_tgtVar (p : Cube.InitialData 4 K) (i j : Fin 5) :
    eval p (tgtVar i j) = ext0 p (pairVertex i j) := by
  unfold tgtVar ext0
  split_ifs <;> simp

variable (Q) in
/-- The target test `g(r, 1) - g(r, 0)` of lower face `j`, `r` the private variable. -/
private noncomputable def tgtPoly (i j : Fin 5) : 𝓡 :=
  homog4 Q (lowerFaceVec i j (tgtVar i j) 1) 1 - homog4 Q (lowerFaceVec i j (tgtVar i j) 0) 1

private theorem eval_detPoly (hQ : MultiAffine4 Q) (p : Cube.InitialData 4 K) (i j : Fin 5) :
    eval p (detPoly Q i j) = solveDet4 Q (pairPos i j) (lower4 p j) := by
  simp only [detPoly, map_sub, map_mul, eval_homog4_one hQ, eval_lowerFaceVec, map_zero,
    map_one, solveDet4]

private theorem eval_tgtPoly (hQ : MultiAffine4 Q) (p : Cube.InitialData 4 K) (i j : Fin 5) :
    eval p (tgtPoly Q i j) =
      Q (update (update (lower4 p j) top4V (ext0 p (pairVertex i j))) (pairPos i j) 1) -
        Q (update (update (lower4 p j) top4V (ext0 p (pairVertex i j))) (pairPos i j) 0) := by
  simp only [tgtPoly, map_sub, eval_homog4_one hQ, eval_lowerFaceVec, map_zero, map_one,
    eval_tgtVar]

private theorem privSlope_ne_zero (hQ : MultiAffine4 Q) {g : Cube.Vertex 4 → K}
    (hg : slope4 Q g ≠ 0) (i : Fin 5) : privSlope Q i ≠ 0 := by
  intro h0
  have := eval_privSlope hQ (fun w ↦ g (Fin.removeNth i w.val)) i
  rw [h0, map_zero] at this
  apply hg
  rw [this]
  refine slope4_congr Q fun v hv ↦ ?_
  have h := lower4_of_ne_top i hv
  simp only [privVec, h, dite_true]
  split_ifs <;> simp [Fin.removeNth_insertNth]

private theorem detPoly_ne_zero (hQ : MultiAffine4 Q) {i j : Fin 5}
    {f : Cube.Vertex 4 → K} (hΔ : solveDet4 Q (pairPos i j) f ≠ 0) : detPoly Q i j ≠ 0 := by
  intro h0
  have := eval_detPoly hQ (fun w ↦ f (Fin.removeNth j w.val)) i j
  rw [h0, map_zero, ← solveDet4_update_top Q _ _ 0, lower4_removeNth,
    solveDet4_update_top] at this
  exact hΔ this.symm

private theorem tgtPoly_ne_zero (hQ : MultiAffine4 Q) {i j : Fin 5} (hij : i ≠ j)
    {f : Cube.Vertex 4 → K} (hΔ : solveDet4 Q (pairPos i j) f ≠ 0) : tgtPoly Q i j ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_target_of_solveDet4 hΔ
  have hw : Cube.weight (pairVertex i j) < 4 := by rw [weight_pairVertex hij]; omega
  set pv : Cube.InitialVertex 4 := ⟨pairVertex i j, hw⟩
  set p₀ : Cube.InitialData 4 K := fun w ↦ f (Fin.removeNth j w.val)
  have hpvj : pv.val j = false := by simp [pv, pairVertex]
  intro h0
  have := eval_tgtPoly hQ (update p₀ pv r) i j
  rw [h0, map_zero] at this
  have hext : ext0 (update p₀ pv r) (pairVertex i j) = r := by
    simp only [ext0, hw, dite_true]
    exact update_self _ _ _
  have hL : lower4 (update p₀ pv r) j = update (lower4 p₀ j) (pairPos i j) r :=
    lower4_update_of_false p₀ pv r hpvj
  have hu := pairPos_ne_top hij
  have key (z : K) : update (update (lower4 (update p₀ pv r) j) top4V r) (pairPos i j) z =
      update (update f top4V r) (pairPos i j) z := by
    rw [hL, update_comm hu r r (lower4 p₀ j), update_idem, ← update_idem (a := top4V) 0 r (lower4 p₀ j),
      lower4_removeNth, update_idem]
  rw [hext, key, key] at this
  exact hr (sub_eq_zero.mp this.symm)

/-- **Upper factors**: over an infinite field, if each weight-three vertex `w3 k` has a
nonzero solve determinant, every upper slope polynomial `A'_i` is nonzero. Scope: a bridge
under explicit determinant hypotheses; no consistency is used. -/
theorem upperA4_ne_zero_of_solveDet4 [Infinite K] (hQ : MultiAffine4 Q)
    (hΔ : ∀ k, ∃ f, solveDet4 Q (w3 k) f ≠ 0) (i : Fin 5) : upperA4 Q i ≠ 0 := by
  classical
  have hΔ' : ∀ j, j ≠ i → ∃ f, solveDet4 Q (pairPos i j) f ≠ 0 := fun j hj ↦ by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    rw [pairPos_eq_w3 hk]
    exact hΔ k
  obtain ⟨g, hg⟩ := (hΔ 0).elim fun f hf ↦ exists_slope4_ne_zero_of_solveDet4 hf
  set W : 𝓡 := privSlope Q i * ∏ j ∈ Finset.univ.erase i, (detPoly Q i j * tgtPoly Q i j)
  have hW : W ≠ 0 := by
    refine mul_ne_zero (privSlope_ne_zero hQ hg i) (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    obtain ⟨f, hf⟩ := hΔ' j hji
    exact mul_ne_zero (detPoly_ne_zero hQ hf) (tgtPoly_ne_zero hQ (Ne.symm hji) hf)
  obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW
  simp only [W, map_mul, map_prod] at hp
  have hP0 := left_ne_zero_of_mul hp
  have hPj : ∀ j, j ≠ i → eval p (detPoly Q i j) ≠ 0 ∧ eval p (tgtPoly Q i j) ≠ 0 := by
    intro j hj
    have := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp)) j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  have hz : ∀ j, ∃ z : K, j ≠ i →
      slope4 Q (update (lower4 p j) (pairPos i j) z) ≠ 0 ∧
        solve4 Q (update (lower4 p j) (pairPos i j) z) = ext0 p (pairVertex i j) := by
    intro j
    by_cases hj : j = i
    · exact ⟨0, fun h ↦ absurd hj h⟩
    obtain ⟨hd, ht⟩ := hPj j hj
    rw [eval_detPoly hQ] at hd
    rw [eval_tgtPoly hQ] at ht
    obtain ⟨z, hz⟩ := exists_solve4_eq_of_solveDet4 hQ (pairPos_ne_top (Ne.symm hj)) hd
      (sub_ne_zero.mp ht)
    exact ⟨z, fun _ ↦ hz⟩
  choose zv hzv using hz
  set a : Cube.InitialData 4 K := fun w ↦
    if w.val i = false ∧ Cube.weight w.val = 3 then zv (missCoord (update w.val i true)) else p w
    with ha
  have hlowa : ∀ j, j ≠ i → lower4 a j = update (lower4 p j) (pairPos i j) (zv j) := by
    intro j hj
    have hij : i ≠ j := Ne.symm hj
    funext v
    by_cases hv : v = top4V
    · subst hv
      rw [update_of_ne (pairPos_ne_top hij).symm]
      simp [lower4, ext0, weight_insertNth_false_top]
    have h := lower4_of_ne_top j hv
    simp only [lower4, ext0, h, dite_true, ha]
    by_cases hu : v = pairPos i j
    · have hc := (private_iff i j v hij).mpr hu
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hu, update_self, insertNth_pairPos hij, missCoord_pairVertex hij]
    · have hc : ¬ _ := fun hc ↦ hu ((private_iff i j v hij).mp hc)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), update_of_ne hu]
      simp only [lower4, ext0, h, dite_true]
  have hlow : ∀ j, j ≠ i → slope4 Q (lower4 a j) ≠ 0 := fun j hj ↦ by
    rw [hlowa j hj]; exact (hzv j hj).1
  have hval : ∀ j, j ≠ i → lowerVal4 Q a j = ext0 p (pairVertex i j) := fun j hj ↦ by
    rw [lowerVal4, hlowa j hj]; exact (hzv j hj).2
  have hup : slope4 Q (upper4 Q a i) = eval p (privSlope Q i) := by
    rw [eval_privSlope hQ]
    refine slope4_congr Q fun v hv ↦ ?_
    have hxi : (Fin.insertNth i true v : Cube.Vertex 5) i = true := Fin.insertNth_apply_same _ _ _
    have h' := lower4_of_ne_top i hv
    rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
    · simp only [upper4, ext1, h3, dite_true, privVec, eval_X, ha, hxi]
      simp
    · have hm := (missCoord_insertNth_true_ne i v).resolve_right (not_not.mpr h4)
      simp only [upper4, ext1, h4, ite_true, privVec, h', dite_true]
      rw [hval _ hm, ← insertNth_false_eq_pairVertex i v h4]
      simp [ext0, h']
    · exact absurd ((insertNth_eq_top5_iff i true v).1 h5).2 hv
  intro h0
  have := eval_upperA4_of_ne hQ a hlow
  rw [h0, map_zero, hup] at this
  exact mul_ne_zero (upperScale4_ne_zero_of_ne hQ a hlow) hP0 this.symm

/-- **`G₄ ≠ 0` from the determinants**: over an infinite field, a multiaffine `Q` whose four
weight-three vertices have nonzero solve determinants has `regPoly4 Q ≠ 0`. -/
theorem regPoly4_ne_zero_of_solveDet4 [Infinite K] (hQ : MultiAffine4 Q)
    (hΔ : ∀ k, ∃ f, solveDet4 Q (w3 k) f ≠ 0) : regPoly4 Q ≠ 0 := by
  obtain ⟨g, hg⟩ := (hΔ 0).elim fun f hf ↦ exists_slope4_ne_zero_of_solveDet4 hf
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ lowerA4_ne_zero_of_slope4 hQ hg j)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ upperA4_ne_zero_of_solveDet4 hQ hΔ i)

/-- **The determinant converse**: over an infinite field, for multiaffine `Q` whose four
weight-three vertices have nonzero solve determinants, `Consistent5 Q ↔ GenericAgree4 Q`.
Scope: a bridge theorem, not a BHCC result. -/
theorem consistent5_iff_genericAgree4_of_solveDet4 [Infinite K] (hQ : MultiAffine4 Q)
    (hΔ : ∀ k, ∃ f, solveDet4 Q (w3 k) f ≠ 0) : Consistent5 Q ↔ GenericAgree4 Q :=
  ⟨fun hc ↦ genericAgree4_of_consistent5_of_regPoly4_ne_zero hQ hc
      (regPoly4_ne_zero_of_solveDet4 hQ hΔ),
    consistent5_of_genericAgree4 hQ⟩

/-! ## Project-local Mathlib supplement — split determinant of an irreducible polynomial -/

section SplitDet

variable {σ : Type*} [DecidableEq σ]

omit [DecidableEq σ] in
/-- A unit has degree zero in every variable. -/
private theorem degreeOf_eq_zero_of_isUnit' {x : MvPolynomial σ K} (hx : IsUnit x) (v : σ) :
    x.degreeOf v = 0 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hx0 : x ≠ 0 := hx.ne_zero
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have := degreeOf_mul_eq (n := v) hx0 hy0
  rw [hy, ← C_1, degreeOf_C] at this
  omega

omit [DecidableEq σ] in
/-- A nonzero multiple of `R` has at least the degree of `R` in every variable. -/
private theorem degreeOf_le_of_dvd' {R G : MvPolynomial σ K} (h : R ∣ G) (hG : G ≠ 0) (w : σ) :
    R.degreeOf w ≤ G.degreeOf w := by
  obtain ⟨H, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
  omega

/-- **Split determinant lemma** (any variable type). For `u ≠ t`, `A₀, A₁, B₀` free of `X_u`
and `A₀, A₁, B₀, B₁` free of `X_t`, if `R = (A₀ + A₁ X_u) X_t + (B₀ + B₁ X_u)` is irreducible
with `deg_t R = 1` and `u ∈ vars R`, then `A₀ B₁ - A₁ B₀ ≠ 0`. Project-local: the
`Fin 8` lemma `CubeType.det_ne_zero_of_irreducible` for a general variable type. -/
theorem splitDet_ne_zero_of_irreducible {t u : σ} (hu : u ≠ t)
    {A₀ A₁ B₀ B₁ R : MvPolynomial σ K}
    (hA₀u : A₀.degreeOf u = 0) (hA₁u : A₁.degreeOf u = 0) (hB₀u : B₀.degreeOf u = 0)
    (hA₀t : A₀.degreeOf t = 0) (hA₁t : A₁.degreeOf t = 0)
    (hB₀t : B₀.degreeOf t = 0) (hB₁t : B₁.degreeOf t = 0)
    (hR : R = (A₀ + A₁ * X u) * X t + (B₀ + B₁ * X u)) (hirr : Irreducible R)
    (ht : R.degreeOf t = 1) (huR : u ∈ R.vars) : A₀ * B₁ - A₁ * B₀ ≠ 0 := by
  intro hdet
  have hdet' : A₁ * B₀ = A₀ * B₁ := by linear_combination -hdet
  have huR' : R.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp huR
  have htu : t ≠ u := fun h ↦ hu h.symm
  have hmulX {P : MvPolynomial σ K} {w v : σ} (hwv : w ≠ v) :
      (P * X v).degreeOf w ≤ P.degreeOf w := (MvPolynomial.degreeOf_mul_X_of_ne P hwv).le
  by_cases hA₀ : A₀ = 0
  · subst hA₀
    have h0 : A₁ * B₀ = 0 := by simpa using hdet'
    rcases mul_eq_zero.mp h0 with hA₁ | hB₀
    · subst hA₁
      have hRt : R.degreeOf t ≤ 0 := by
        rw [hR, zero_mul, zero_add, zero_mul, zero_add]
        refine (degreeOf_add_le _ _ _).trans (max_le (by omega) ?_)
        exact (hmulX htu).trans (by omega)
      omega
    · subst hB₀
      have hfac : R = X u * (A₁ * X t + B₁) := by rw [hR]; ring
      rcases hirr.isUnit_or_isUnit hfac with h1 | h2
      · have := degreeOf_eq_zero_of_isUnit' h1 u
        rw [degreeOf_X, ite_eq_left rfl] at this
        omega
      · have h0 := degreeOf_eq_zero_of_isUnit' h2 t
        rw [hfac, degreeOf_mul_eq (X_ne_zero _) h2.ne_zero, degreeOf_X, ite_eq_right htu, h0] at ht
        omega
  · have hfac : (A₀ * X t + B₀) * (A₀ + A₁ * X u) = R * A₀ := by
      rw [hR]; linear_combination X u * hdet'
    rcases hirr.prime.dvd_or_dvd ⟨A₀, hfac⟩ with hG | hH
    · have hG0 : A₀ * X t + B₀ ≠ 0 := by
        intro h0
        have e : A₀ * X t = -B₀ := eq_neg_of_add_eq_zero_left h0
        have := congrArg (degreeOf t) e
        rw [degreeOf_mul_eq hA₀ (X_ne_zero _), degreeOf_X, ite_eq_left rfl, degreeOf_neg, hB₀t]
          at this
        omega
      have hle := degreeOf_le_of_dvd' hG hG0 u
      have : (A₀ * X t + B₀).degreeOf u ≤ 0 :=
        (degreeOf_add_le _ _ _).trans (max_le ((hmulX hu).trans (by omega)) (by omega))
      omega
    · have hH0 : A₀ + A₁ * X u ≠ 0 := by
        intro h0
        have e : A₁ * X u = -A₀ := eq_neg_of_add_eq_zero_right h0
        by_cases hA₁ : A₁ = 0
        · rw [hA₁, zero_mul, zero_eq_neg] at e
          exact hA₀ e
        · have := congrArg (degreeOf u) e
          rw [degreeOf_mul_eq hA₁ (X_ne_zero _), degreeOf_X, ite_eq_left rfl, degreeOf_neg, hA₀u]
            at this
          omega
      have hle := degreeOf_le_of_dvd' hH hH0 t
      have : (A₀ + A₁ * X u).degreeOf t ≤ 0 :=
        (degreeOf_add_le _ _ _).trans (max_le (by omega) ((hmulX htu).trans (by omega)))
      omega

end SplitDet

/-! ## Multiaffine polynomials -/

/-- **Multiaffine polynomials give multiaffine 16-vertex functions.** -/
theorem multiAffine4_polyFn {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) : MultiAffine4 (polyFn P) := fun f v y ↦
  (CubeType.affIn_of_degreeOf_le_one (hP v)).eval_update f y

private theorem notMem_vars_aeval_update {σ : Type*} [DecidableEq σ] {k u : σ}
    {c G : MvPolynomial σ K} (hG : k ∉ G.vars ∨ k = u) (hc : k ∉ c.vars) :
    k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (CubeType.vars_aeval_update_subset u c G h) with h' | h'
  · rcases hG with hG | rfl
    · exact hG (Finset.mem_of_mem_erase h')
    · exact Finset.notMem_erase _ _ h'
  · exact hc h'

private theorem degreeOf_eq_zero_of_notMem {σ : Type*} {k : σ} {G : MvPolynomial σ K}
    (h : k ∉ G.vars) : G.degreeOf k = 0 := by
  by_contra h'; exact h (mem_vars_iff_degreeOf_ne_zero.mpr h')

/-- **Nonzero determinant for an irreducible multiaffine polynomial**: over an infinite field,
if `P` is multiaffine and irreducible with the top and `u ≠ top` among its variables, some
`solveDet4 (polyFn P) u f` is nonzero. -/
theorem exists_solveDet4_ne_zero_of_irreducible [Infinite K] {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P) (htop : top4V ∈ P.vars)
    {u : Cube.Vertex 4} (hu : u ≠ top4V) (huP : u ∈ P.vars) :
    ∃ f, solveDet4 (polyFn P) u f ≠ 0 := by
  classical
  set t : Cube.Vertex 4 := top4V
  set sub : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K → MvPolynomial (Cube.Vertex 4) K →
      MvPolynomial (Cube.Vertex 4) K := fun w c G ↦ aeval (update X w c) G with hsub
  set H₀ := sub t 0 P
  set H₁ := sub t 1 P - H₀
  set B₀ := sub u 0 H₀
  set B₁ := sub u 1 H₀ - B₀
  set A₀ := sub u 0 H₁
  set A₁ := sub u 1 H₁ - A₀
  have hAt := CubeType.affIn_of_degreeOf_le_one (hP t)
  have hAu := CubeType.affIn_of_degreeOf_le_one (hP u)
  have hPsplit : P = H₀ + X t * H₁ := hAt.eq_coef
  have hH₀u : CubeType.AffIn u H₀ := hAu.aeval_update hu (by simp)
  have hH₁u : CubeType.AffIn u H₁ :=
    (hAu.aeval_update hu (by simp)).sub (hAu.aeval_update hu (by simp))
  have hH₀ : H₀ = B₀ + X u * B₁ := hH₀u.eq_coef
  have hH₁ : H₁ = A₀ + X u * A₁ := hH₁u.eq_coef
  have hR : P = (A₀ + A₁ * X u) * X t + (B₀ + B₁ * X u) := by
    rw [hPsplit, hH₀, hH₁]; ring
  -- variables
  have ntH₀ : t ∉ H₀.vars := notMem_vars_aeval_update (Or.inr rfl) (by simp)
  have nsub {k : Cube.Vertex 4} {p q : MvPolynomial (Cube.Vertex 4) K} (hp : k ∉ p.vars)
      (hq : k ∉ q.vars) : k ∉ (p - q).vars := fun h ↦
    (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq
  have ntH₁ : t ∉ H₁.vars := nsub (notMem_vars_aeval_update (Or.inr rfl) (by simp)) ntH₀
  have nt (G : MvPolynomial (Cube.Vertex 4) K) (hG : t ∉ G.vars) (c : K) :
      t ∉ (sub u (C c) G).vars := notMem_vars_aeval_update (Or.inl hG) (by simp)
  have nu (G : MvPolynomial (Cube.Vertex 4) K) (c : K) : u ∉ (sub u (C c) G).vars :=
    notMem_vars_aeval_update (Or.inr rfl) (by simp)
  have hC0 : (0 : MvPolynomial (Cube.Vertex 4) K) = C 0 := by simp
  have hC1 : (1 : MvPolynomial (Cube.Vertex 4) K) = C 1 := by simp
  have tB₀ : t ∉ B₀.vars := by simp only [B₀]; rw [hC0]; exact nt _ ntH₀ 0
  have tA₀ : t ∉ A₀.vars := by simp only [A₀]; rw [hC0]; exact nt _ ntH₁ 0
  have tB₁ : t ∉ B₁.vars := nsub (by rw [hC1]; exact nt _ ntH₀ 1) tB₀
  have tA₁ : t ∉ A₁.vars := nsub (by rw [hC1]; exact nt _ ntH₁ 1) tA₀
  have uB₀ : u ∉ B₀.vars := by simp only [B₀]; rw [hC0]; exact nu _ 0
  have uA₀ : u ∉ A₀.vars := by simp only [A₀]; rw [hC0]; exact nu _ 0
  have uB₁ : u ∉ B₁.vars := nsub (by rw [hC1]; exact nu _ 1) uB₀
  have uA₁ : u ∉ A₁.vars := nsub (by rw [hC1]; exact nu _ 1) uA₀
  have hdegt : P.degreeOf t = 1 :=
    le_antisymm (hP t) (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp htop))
  have hdet := splitDet_ne_zero_of_irreducible hu (degreeOf_eq_zero_of_notMem uA₀)
    (degreeOf_eq_zero_of_notMem uA₁) (degreeOf_eq_zero_of_notMem uB₀)
    (degreeOf_eq_zero_of_notMem tA₀) (degreeOf_eq_zero_of_notMem tA₁)
    (degreeOf_eq_zero_of_notMem tB₀) (degreeOf_eq_zero_of_notMem tB₁) hR hirr hdegt huP
  obtain ⟨f, hf⟩ := CubeType.exists_eval_ne_zero_iff.mpr hdet
  refine ⟨f, fun h0 ↦ hf ?_⟩
  have hev (G : MvPolynomial (Cube.Vertex 4) K) (htG : t ∉ G.vars) (huG : u ∉ G.vars) (a b : K) :
      eval (update (update f t a) u b) G = eval f G := by
    rw [CubeType.eval_update_of_notMem_vars huG, CubeType.eval_update_of_notMem_vars htG]
  have hval (a b : K) : polyFn P (update (update f t a) u b) =
      (eval f A₀ + eval f A₁ * b) * a + (eval f B₀ + eval f B₁ * b) := by
    have hut : (update (update f t a) u b) t = a := by
      rw [update_of_ne (Ne.symm hu), update_self]
    conv_lhs => rw [polyFn, hR]
    simp only [map_add, map_mul, eval_X, update_self, hut, hev _ tA₀ uA₀, hev _ tA₁ uA₁,
      hev _ tB₀ uB₀, hev _ tB₁ uB₁]
  rw [solveDet4, hval, hval, hval, hval] at h0
  rw [map_sub, map_mul, map_mul]
  linear_combination -h0

/-- **The irreducible converse, all four weight-three vertices active**: over an infinite field,
for multiaffine irreducible `P` with every `w3 k` among its variables,
`Consistent5 (polyFn P)` implies `GenericAgree4 (polyFn P)`. Scope: irreducible `P`
independent of some `w3 k` are not covered; not a BHCC result. -/
theorem genericAgree4_of_consistent5_of_irreducible [Infinite K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P)
    (hw : ∀ k, w3 k ∈ P.vars) (hc : Consistent5 (polyFn P)) : GenericAgree4 (polyFn P) := by
  classical
  have hQ := multiAffine4_polyFn hP
  have htop : top4V ∈ P.vars := by
    by_contra htop
    obtain ⟨f, hf⟩ := exists_slope4_ne_zero_of_consistent5 hQ hc
    apply hf
    rw [slope4, polyFn, polyFn, CubeType.eval_update_of_notMem_vars htop,
      CubeType.eval_update_of_notMem_vars htop, sub_self]
  exact (consistent5_iff_genericAgree4_of_solveDet4 hQ fun k ↦
    exists_solveDet4_ne_zero_of_irreducible hP hirr htop (w3_ne_top k) (hw k)).mp hc

end IntegrableSystems.BHCC
