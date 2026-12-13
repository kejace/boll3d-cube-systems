module

public import IntegrableSystems.Classification.BollPrimitive
public import IntegrableSystems.Classification.BollTopPoly

/-!
# Boll's Lemma 3.6 for a single quad: the odd tetrahedron witness

Blueprint chapter `Classification_BollLemma36`.

Source: Boll, PhD thesis (2012), §3.2, Lemma 3.6, first case (`Ā` non-degenerate), p. 53.

* `single_odd_witness`: over an infinite field, for a multiaffine `q` whose single system
  `BollSystem.single q` is consistent, if the lifted swap determinant is `NondegIn _ 0 3` and the
  diagonal biquadratic is `NondegIn _ 3 4`, then there is a nonzero multiaffine `K̄` with
  `K̄(x₁, x₂, x₃, x₁₂₃) = 0` on every regular datum (the `Kb` half of
  `BollSystem.Tetrahedron`).
* `degenerate_of_no_odd_witness`: the contrapositive: a consistent single quad without such a
  witness has `¬ NondegIn (swapDetP q) 0 3 ∨ ¬ NondegIn (biquad03P q) 3 4`.
* `vars_of_nondegIn_swapDetP`, `vars_of_biquad03P_ne_zero`, `irreducible_of_nondegIn` (any
  field): the hypotheses force slots `0, 1, 3` resp. `1, 2` to occur, and together make a
  multiaffine `q` irreducible of degree one in every slot. No existence claim.

Proof route (chapter Steps 1–5): factor the lifted pair `(C_A, S_A)` into `f · (N, D)` with
`N, D` relatively prime in `K[X₀, …, X₄]`, put `L = N + X₄ D` so that `topPoly q = f L`, use
Boll's identity `cdetBC (topPoly q) = swapDetP q ^ 2 * biquad03P q` to show that `L` is free of
`X₀`, and read `K̄` off `L` along `Fin.succ`.

Scope: only the odd half of Boll L3.6 (first case) for one equation with explicit one-sided
nondegeneracy. The even half (`K(x, x₁₂, x₁₃, x₂₃) = 0`, which needs a cube-reversal bridge)
and the second case of the source lemma (discriminants) are not proved. Every known consistent
single quad fails the nondegeneracy hypothesis, so the present use is the contrapositive. This
is not a classification; N2-CAC (ii), N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — Boll Lemma 3.6, single quad -/

private theorem rename_castSucc_ne_zero {P : MvPolynomial (Fin 4) K} (hP : P ≠ 0) :
    rename (Fin.castSucc : Fin 4 → Fin 5) P ≠ 0 := fun h ↦
  hP (rename_injective _ (Fin.castSucc_injective 4) (by rw [h, map_zero]))

private theorem degreeOf_lift_le {P : MvPolynomial (Fin 4) K} {i : Fin 4} {b : ℕ}
    (h : P.degreeOf i ≤ b) : (rename Fin.castSucc P).degreeOf (Fin.castSucc i) ≤ b :=
  (degreeOf_rename_castSucc P i).trans_le h

/-- If `f N = P` with `f ≠ 0`, `deg_i P ≤ b ≤ deg_i f`, then `N` is free of `i`. -/
private theorem degreeOf_eq_zero_of_factor {f N P : MvPolynomial (Fin 5) K} (hf : f ≠ 0)
    (h : f * N = P) {i : Fin 5} {b : ℕ} (hb : P.degreeOf i ≤ b) (hfb : b ≤ f.degreeOf i) :
    N.degreeOf i = 0 := by
  by_cases hN : N = 0
  · rw [hN, degreeOf_zero]
  · rw [← h, degreeOf_mul_eq hf hN] at hb
    omega

/-- Steps 1–2: the reduced pair of the lifted `(C_A, S_A)` and its degree bounds. -/
private theorem bl36_reduced_pair [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) (hc : (BollSystem.single q).Consistent) :
    ∃ f N D : MvPolynomial (Fin 5) K, IsRelPrime N D ∧
      f * N = rename Fin.castSucc (cacCA q) ∧ f * D = rename Fin.castSucc (cacSA q) ∧
      f ≠ 0 ∧ D ≠ 0 ∧ f.degreeOf 4 = 0 ∧ N.degreeOf 4 = 0 ∧ D.degreeOf 4 = 0 ∧
      N.degreeOf 1 ≤ 1 ∧ N.degreeOf 2 ≤ 1 ∧ N.degreeOf 3 ≤ 1 ∧
      D.degreeOf 1 ≤ 1 ∧ D.degreeOf 2 ≤ 1 ∧ D.degreeOf 3 ≤ 1 := by
  obtain ⟨d, hd⟩ := hc.1
  have hSA : cacSA q ≠ 0 := fun h ↦
    eval_cacSA_ne_zero_of_regular hq hd (by rw [h, map_zero])
  have hSB : cacSB q ≠ 0 := by
    have h := (BollSystem.tops_eq_of_regular
      (fun _ i ↦ by rw [BollSystem.face_single]; exact hq i) hd).2.1
    exact fun h0 ↦ h (by
      rw [show (BollSystem.single q).clrSB = cacSB q from rfl, h0, map_zero])
  have hF1 := rename_castSucc_ne_zero hSA
  have hG1 := rename_castSucc_ne_zero hSB
  obtain ⟨N, D, f, hND, hfN, hfD⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (rename (Fin.castSucc : Fin 4 → Fin 5) (cacCA q)) _ hF1
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hfD
    exact hF1 hfD.symm
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfD
    exact hF1 hfD.symm
  have hDF : D ∣ rename Fin.castSucc (cacSA q) := ⟨f, by rw [← hfD, mul_comm]⟩
  have hf4 : f.degreeOf 4 = 0 :=
    degreeOf_eq_zero_of_dvd ⟨D, hfD.symm⟩ hF1 (degreeOf_rename_castSucc_four _)
  have hD4 : D.degreeOf 4 = 0 :=
    degreeOf_eq_zero_of_dvd hDF hF1 (degreeOf_rename_castSucc_four _)
  have hcross : f * N * rename Fin.castSucc (cacSB q) =
      f * D * rename Fin.castSucc (cacCB q) := by
    have h := congrArg (rename (Fin.castSucc : Fin 4 → Fin 5)) (cacCross_eq_zero hq hc)
    rw [cacCross, map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at h
    rw [hfN, hfD]
    linear_combination h
  obtain ⟨hDG, hNG⟩ := dvd_of_mul_cross hND hf0 hcross
  have hSAd := degreeOf_cacSA_le hq
  have hCAd := degreeOf_cacCA_le hq
  have hNb : N.degreeOf 4 = 0 ∧ N.degreeOf 1 ≤ 1 ∧ N.degreeOf 2 ≤ 1 ∧ N.degreeOf 3 ≤ 1 := by
    by_cases hN0 : N = 0
    · simp [hN0, degreeOf_zero]
    have hF0 : rename (Fin.castSucc : Fin 4 → Fin 5) (cacCA q) ≠ 0 := by
      rw [← hfN]
      exact mul_ne_zero hf0 hN0
    have hG0 : rename (Fin.castSucc : Fin 4 → Fin 5) (cacCB q) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hcross
      exact mul_ne_zero (mul_ne_zero hf0 hN0) hG1 hcross
    have hNF : N ∣ rename Fin.castSucc (cacCA q) := ⟨f, by rw [← hfN, mul_comm]⟩
    exact ⟨degreeOf_eq_zero_of_dvd hNF hF0 (degreeOf_rename_castSucc_four _),
      (degreeOf_le_of_dvd hNF hF0 1).trans (degreeOf_lift_le (i := 1) hCAd.2.1),
      (degreeOf_le_of_dvd hNF hF0 2).trans (degreeOf_lift_le (i := 2) hCAd.2.2),
      (degreeOf_le_of_dvd hNG hG0 3).trans (degreeOf_lift_le (i := 3) (degreeOf_cacCB_three_le hq))⟩
  exact ⟨f, N, D, hND, hfN, hfD, hf0, hD0, hf4, hNb.1, hD4, hNb.2.1, hNb.2.2.1, hNb.2.2.2,
    (degreeOf_le_of_dvd hDF hF1 1).trans (degreeOf_lift_le (i := 1) hSAd.2.1),
    (degreeOf_le_of_dvd hDF hF1 2).trans (degreeOf_lift_le (i := 2) hSAd.2.2),
    (degreeOf_le_of_dvd hDG hG1 3).trans (degreeOf_lift_le (i := 3) (degreeOf_cacSB_three_le hq))⟩

/-- Steps 3–4: the reduced pair is free of `X₀` (three cases on `f`). -/
private theorem bl36_free [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) (hh : NondegIn (swapDetP q) 0 3)
    (hk : NondegIn (biquad03P q) 3 4) {f N D : MvPolynomial (Fin 5) K} (hND : IsRelPrime N D)
    (hfN : f * N = rename Fin.castSucc (cacCA q)) (hfD : f * D = rename Fin.castSucc (cacSA q))
    (hf0 : f ≠ 0) (hf4 : f.degreeOf 4 = 0) (hN4 : N.degreeOf 4 = 0) (hD4 : D.degreeOf 4 = 0)
    (hN3 : N.degreeOf 3 ≤ 1) (hD3 : D.degreeOf 3 ≤ 1) :
    N.degreeOf 0 = 0 ∧ D.degreeOf 0 = 0 := by
  have hh0 : swapDetP q ≠ 0 := by
    intro h
    have := hh.1
    rw [h, degreeOf_zero] at this
    omega
  have hk0 : biquad03P q ≠ 0 := by
    intro h
    have := hk.1
    rw [h, degreeOf_zero] at this
    omega
  have hht : (swapDetP q).degreeOf 4 = 0 := (degreeOf_swapDetP (q := q)).2.2
  have hne : swapDetP q ^ 2 * biquad03P q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hh0) hk0
  have htop : topPoly q = f * (N + X 4 * D) := by
    rw [topPoly, ← hfN, ← hfD]
    ring
  have hid : cdetBC (f * (N + X 4 * D)) = swapDetP q ^ 2 * biquad03P q := by
    rw [← htop]
    exact cdetBC_topPoly hq
  have hL : ∀ i : Fin 5, i ≠ 4 → (N + X 4 * D).degreeOf i = max (N.degreeOf i) (D.degreeOf i) :=
    fun i hi ↦ degreeOf_add_X_mul hi hN4 hD4
  have hCAd := degreeOf_cacCA_le hq
  have hSAd := degreeOf_cacSA_le hq
  have hA0 : (rename Fin.castSucc (cacCA q)).degreeOf 0 ≤ 2 := degreeOf_lift_le (i := 0) hCAd.1
  have hA1 : (rename Fin.castSucc (cacCA q)).degreeOf 1 ≤ 1 := degreeOf_lift_le (i := 1) hCAd.2.1
  have hA2 : (rename Fin.castSucc (cacCA q)).degreeOf 2 ≤ 1 := degreeOf_lift_le (i := 2) hCAd.2.2
  have hS0 : (rename Fin.castSucc (cacSA q)).degreeOf 0 ≤ 2 := degreeOf_lift_le (i := 0) hSAd.1
  have hS1 : (rename Fin.castSucc (cacSA q)).degreeOf 1 ≤ 1 := degreeOf_lift_le (i := 1) hSAd.2.1
  have hS2 : (rename Fin.castSucc (cacSA q)).degreeOf 2 ≤ 1 := degreeOf_lift_le (i := 2) hSAd.2.2
  by_cases h1 : f.degreeOf 1 = 0 <;> by_cases h2 : f.degreeOf 2 = 0
  · -- (i) `f` free of `X₁, X₂`: `f` has degree two in `X₀`.
    rw [cdetBC_mul_of_free h1 h2] at hid
    have hc3 : (cdetBC (N + X 4 * D)).degreeOf 3 ≤ 2 := by
      refine (degreeOf_cdetBC_le (Or.inr (Or.inl rfl)) _).trans ?_
      rw [hL 3 (by decide)]
      have := max_le hN3 hD3
      omega
    have hf2 := degreeOf_eq_two_of_sq_mul_eq hf4 hht hh hk hc3 hid
    exact ⟨degreeOf_eq_zero_of_factor hf0 hfN hA0 hf2.ge,
      degreeOf_eq_zero_of_factor hf0 hfD hS0 hf2.ge⟩
  · -- (ii') `f` free of `X₁`, not of `X₂`: `L` free of `X₂`, the determinant vanishes.
    exfalso
    have hN2 := degreeOf_eq_zero_of_factor hf0 hfN hA2 (by omega)
    have hD2 := degreeOf_eq_zero_of_factor hf0 hfD hS2 (by omega)
    have hL2 : (N + X 4 * D).degreeOf 2 = 0 := by
      rw [hL 2 (by decide), hN2, hD2]
      rfl
    rw [cdetBC_mul_eq_zero_right h1 hL2] at hid
    exact hne hid.symm
  · -- (ii) `f` free of `X₂`, not of `X₁`: `L` free of `X₁`, the determinant vanishes.
    exfalso
    have hN1 := degreeOf_eq_zero_of_factor hf0 hfN hA1 (by omega)
    have hD1 := degreeOf_eq_zero_of_factor hf0 hfD hS1 (by omega)
    have hL1 : (N + X 4 * D).degreeOf 1 = 0 := by
      rw [hL 1 (by decide), hN1, hD1]
      rfl
    rw [cdetBC_mul_eq_zero_left h2 hL1] at hid
    exact hne hid.symm
  · -- (iii) `f` active in `X₁` and `X₂`: `L` free of both, `L² ∣ h² k`.
    have hN1 := degreeOf_eq_zero_of_factor hf0 hfN hA1 (by omega)
    have hD1 := degreeOf_eq_zero_of_factor hf0 hfD hS1 (by omega)
    have hN2 := degreeOf_eq_zero_of_factor hf0 hfN hA2 (by omega)
    have hD2 := degreeOf_eq_zero_of_factor hf0 hfD hS2 (by omega)
    have hL1 : (N + X 4 * D).degreeOf 1 = 0 := by
      rw [hL 1 (by decide), hN1, hD1]
      rfl
    have hL2 : (N + X 4 * D).degreeOf 2 = 0 := by
      rw [hL 2 (by decide), hN2, hD2]
      rfl
    rw [mul_comm, cdetBC_mul_of_free hL1 hL2] at hid
    exact free_of_sq_dvd (by decide) hND hN4 hD4 hh0 hht hk0 (degreeOf_biquad03P (q := q)).1
      ⟨cdetBC f, hid.symm⟩

/-- Step 5: a polynomial free of `X₀` comes from `K[X₀, …, X₃]` along `Fin.succ`. -/
private theorem bl36_exists_rename_succ {L : MvPolynomial (Fin 5) K} (hL0 : L.degreeOf 0 = 0) :
    ∃ Kb : MvPolynomial (Fin 4) K, rename Fin.succ Kb = L := by
  refine exists_rename_eq_of_vars_subset_range L Fin.succ (Fin.succ_injective 4) ?_
  intro k hk
  have hk' : L.degreeOf k ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hk
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · exact absurd hL0 hk'
  · exact ⟨j, rfl⟩

/-- **Boll, Lemma 3.6, first case, odd half, single quad.** Over an infinite field, let `q` be
multiaffine with `BollSystem.single q` consistent, `NondegIn (swapDetP q) 0 3` and
`NondegIn (biquad03P q) 3 4`. Then there is a nonzero multiaffine `K̄` with
`K̄(x₁, x₂, x₃, x₁₂₃) = 0` on every regular datum (the `Kb` half of `BollSystem.Tetrahedron`).
The even half and the source's second case are not proved. Project-local. -/
theorem single_odd_witness [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hh : NondegIn (swapDetP q) 0 3) (hk : NondegIn (biquad03P q) 3 4) :
    ∃ Kb : MvPolynomial (Fin 4) K, Kb ≠ 0 ∧ (∀ i, Kb.degreeOf i ≤ 1) ∧
      ∀ d, (BollSystem.single q).Regular d →
        MvPolynomial.eval ![d 1, d 2, d 3, (BollSystem.single q).topA d] Kb = 0 := by
  obtain ⟨f, N, D, hND, hfN, hfD, hf0, hD0, hf4, hN4, hD4, hN1, hN2, hN3, hD1, hD2, hD3⟩ :=
    bl36_reduced_pair hq hc
  obtain ⟨hN0, hD0'⟩ := bl36_free hq hh hk hND hfN hfD hf0 hf4 hN4 hD4 hN3 hD3
  have hL : ∀ i : Fin 5, i ≠ 4 → (N + X 4 * D).degreeOf i = max (N.degreeOf i) (D.degreeOf i) :=
    fun i hi ↦ degreeOf_add_X_mul hi hN4 hD4
  have hL4 : (N + X 4 * D).degreeOf 4 ≤ 1 := by
    refine (degreeOf_add_le _ _ _).trans (max_le (by omega) ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_X, hD4]
    simp
  obtain ⟨Kb, hKb⟩ := bl36_exists_rename_succ (L := N + X 4 * D) (by
    rw [hL 0 (by decide), hN0, hD0']
    rfl)
  refine ⟨Kb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hKb
    have hN : N = 0 := by
      have h := congrArg (zeroAt (K := K) (4 : Fin 5)) hKb
      rwa [map_zero, map_add, zeroAt_X_mul, zeroAt_of_free hN4, add_zero, eq_comm] at h
    rw [hN, zero_add] at hKb
    exact hD0 ((mul_eq_zero.mp hKb.symm).resolve_left (X_ne_zero 4))
  · intro i
    rw [← degreeOf_rename_of_injective (Fin.succ_injective 4) i, hKb]
    fin_cases i
    · show (N + X 4 * D).degreeOf 1 ≤ 1
      rw [hL 1 (by decide)]
      exact max_le hN1 hD1
    · show (N + X 4 * D).degreeOf 2 ≤ 1
      rw [hL 2 (by decide)]
      exact max_le hN2 hD2
    · show (N + X 4 * D).degreeOf 3 ≤ 1
      rw [hL 3 (by decide)]
      exact max_le hN3 hD3
    · exact hL4
  · intro d hd
    have hx : (Fin.snoc d ((BollSystem.single q).topA d) : Fin 5 → K) ∘ Fin.succ =
        ![d 1, d 2, d 3, (BollSystem.single q).topA d] := by
      funext k
      fin_cases k <;> rfl
    have hfx : eval (Fin.snoc d ((BollSystem.single q).topA d) : Fin 5 → K) f ≠ 0 := by
      intro h0
      apply eval_cacSA_ne_zero_of_regular hq hd
      have h := congrArg (eval (Fin.snoc d ((BollSystem.single q).topA d) : Fin 5 → K)) hfD
      rw [map_mul, h0, zero_mul, eval_rename, Fin.snoc_comp_castSucc] at h
      exact h.symm
    have htop := eval_topPoly_topA hq hd
    rw [show topPoly q = f * (N + X 4 * D) by rw [topPoly, ← hfN, ← hfD]; ring, map_mul] at htop
    have hLx := (mul_eq_zero.mp htop).resolve_left hfx
    rw [← hKb, eval_rename, hx] at hLx
    exact hLx

/-- **Degenerate branch without odd witness** (contrapositive of `single_odd_witness`): a
consistent multiaffine single quad over an infinite field with no nonzero multiaffine `K̄`
satisfying the odd tetrahedron relation on all regular data has
`¬ NondegIn (swapDetP q) 0 3 ∨ ¬ NondegIn (biquad03P q) 3 4`. Project-local. -/
theorem degenerate_of_no_odd_witness [Infinite K] {q : MvPolynomial (Fin 4) K}
    (hq : ∀ j, q.degreeOf j ≤ 1) (hc : (BollSystem.single q).Consistent)
    (hno : ¬ ∃ Kb : MvPolynomial (Fin 4) K, Kb ≠ 0 ∧ (∀ i, Kb.degreeOf i ≤ 1) ∧
      ∀ d, (BollSystem.single q).Regular d →
        MvPolynomial.eval ![d 1, d 2, d 3, (BollSystem.single q).topA d] Kb = 0) :
    ¬ NondegIn (swapDetP q) 0 3 ∨ ¬ NondegIn (biquad03P q) 3 4 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact hno (single_odd_witness hq hc h.1 h.2)

/-! ## Nondegeneracy forces variables and irreducibility -/

private theorem bl36_aeval_congr_notMem {σ τ : Type*} {g g' : σ → MvPolynomial τ K}
    {P : MvPolynomial σ K} {k : σ} (hk : k ∉ P.vars) (h : ∀ l, l ≠ k → g l = g' l) :
    aeval g P = aeval g' P := by
  have := hom_congr_vars (f₁ := (aeval g).toRingHom) (f₂ := (aeval g').toRingHom) (p₁ := P)
    (p₂ := P) (RingHom.ext fun c ↦ by simp)
    (fun l hl _ ↦ by simpa using h l (by rintro rfl; exact hk hl)) rfl
  simpa using this

private theorem bl36_notMem_vars_aeval {σ τ : Type*} [DecidableEq τ]
    {g : σ → MvPolynomial τ K} {P : MvPolynomial σ K} {i : τ}
    (h : ∀ l ∈ P.vars, i ∉ (g l).vars) : i ∉ (aeval g P).vars := by
  rw [aeval_eq_bind₁]
  intro hi
  obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.1 (vars_bind₁ g P hi)
  exact h l hl hil

private theorem bl36_notMem_vars_mul_sub {τ : Type*} [DecidableEq τ]
    {A B C' D : MvPolynomial τ K} {i : τ} (hA : i ∉ A.vars) (hB : i ∉ B.vars)
    (hC : i ∉ C'.vars) (hD : i ∉ D.vars) : i ∉ (A * B - C' * D).vars := by
  intro hi
  rcases Finset.mem_union.1 (vars_sub_subset (p := A * B) (q := C' * D) hi) with h | h <;>
    rcases Finset.mem_union.1 (vars_mul _ _ h) with h' | h' <;> contradiction

private theorem bl36_degreeOf_eq_zero_of_isUnit {σ : Type*} {u : MvPolynomial σ K}
    (hu : IsUnit u) (i : σ) : u.degreeOf i = 0 := by
  obtain ⟨r, hr⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have := congrArg (degreeOf i) hr
  rw [degreeOf_mul_eq hu0 hr0, ← C_1, degreeOf_C] at this
  omega

/-- **Variables forced by `NondegIn (swapDetP q) 0 3`** (any field, any `q`): slots `0, 1, 3`
occur in `q`. Project-local; links the Lemma 3.6 hypotheses to irreducibility. -/
theorem vars_of_nondegIn_swapDetP {q : MvPolynomial (Fin 4) K}
    (hh : NondegIn (swapDetP q) 0 3) :
    (0 : Fin 4) ∈ q.vars ∧ (1 : Fin 4) ∈ q.vars ∧ (3 : Fin 4) ∈ q.vars := by
  classical
  have h2 := hh.1
  have hz : swapDetPoly q ≠ 0 := by
    intro h
    rw [swapDetP, h, map_zero, degreeOf_zero] at h2
    omega
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hk
  · have hv : (0 : Fin 4) ∉ (swapDetPoly q).vars := by
      rw [swapDetPoly]
      refine bl36_notMem_vars_mul_sub ?_ ?_ ?_ ?_ <;>
        refine bl36_notMem_vars_aeval fun l hl ↦ ?_ <;>
        fin_cases l <;> simp_all [vars_X]
    rw [swapDetP, show (0 : Fin 5) = Fin.castSucc 0 from rfl, degreeOf_rename_castSucc] at h2
    exact hv (mem_vars_iff_degreeOf_ne_zero.2 (by omega))
  · apply hz
    rw [swapDetPoly,
      bl36_aeval_congr_notMem hk (g' := ![X 0, 0, X 3, 0]) (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hk (g := ![X 0, 0, X 3, 1]) (g' := ![X 0, 1, X 3, 1])
        (by intro l hl; fin_cases l <;> simp_all)]
    ring
  · apply hz
    rw [swapDetPoly,
      bl36_aeval_congr_notMem hk (g' := ![X 0, 1, X 3, 1]) (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hk (g := ![X 0, 0, X 3, 1]) (g' := ![X 0, 0, X 3, 0])
        (by intro l hl; fin_cases l <;> simp_all)]
    ring

/-- **Variables forced by `biquad03P q ≠ 0`** (any field, any `q`): slots `1, 2` occur in `q`.
Project-local; polynomial-level version of `mem_vars_of_q4Biquad03_ne_zero`. -/
theorem vars_of_biquad03P_ne_zero {q : MvPolynomial (Fin 4) K} (hk0 : biquad03P q ≠ 0) :
    (1 : Fin 4) ∈ q.vars ∧ (2 : Fin 4) ∈ q.vars := by
  constructor <;> by_contra hk <;> apply hk0
  · rw [biquad03P,
      bl36_aeval_congr_notMem hk (g' := ![X 3, 0, 0, X 4]) (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hk (g := ![X 3, 0, 1, X 4]) (g' := ![X 3, 1, 1, X 4])
        (by intro l hl; fin_cases l <;> simp_all)]
    ring
  · rw [biquad03P,
      bl36_aeval_congr_notMem hk (g' := ![X 3, 1, 1, X 4]) (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hk (g := ![X 3, 0, 1, X 4]) (g' := ![X 3, 0, 0, X 4])
        (by intro l hl; fin_cases l <;> simp_all)]
    ring

/-- One factor of `q = g h` (disjoint variables, slot `1` in `g`) is a unit. -/
private theorem bl36_isUnit_right {q g h : MvPolynomial (Fin 4) K} (hgh : q = g * h)
    (hd : Disjoint g.vars h.vars) (hh : NondegIn (swapDetP q) 0 3) (hk0 : biquad03P q ≠ 0)
    (hg1 : (1 : Fin 4) ∈ g.vars) : IsUnit h := by
  classical
  obtain ⟨-, -, h3⟩ := vars_of_nondegIn_swapDetP hh
  obtain ⟨-, h2⟩ := vars_of_biquad03P_ne_zero hk0
  have hsub : ∀ l ∈ q.vars, l ∈ g.vars ∨ l ∈ h.vars := fun l hl ↦
    Finset.mem_union.1 (vars_mul g h (hgh ▸ hl))
  have hh1 : (1 : Fin 4) ∉ h.vars := Finset.disjoint_left.1 hd hg1
  have hz : swapDetPoly q ≠ 0 := by
    intro h0
    have := hh.1
    rw [swapDetP, h0, map_zero, degreeOf_zero] at this
    omega
  have hg3 : (3 : Fin 4) ∈ g.vars := by
    by_contra hg3
    have hh3 := (hsub 3 h3).resolve_left hg3
    apply hz
    rw [swapDetPoly, hgh, map_mul, map_mul, map_mul, map_mul,
      bl36_aeval_congr_notMem hg3 (P := g) (g := ![X 0, 0, X 3, 1]) (g' := ![X 0, 0, X 3, 0])
        (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hg3 (P := g) (g := ![X 0, 1, X 3, 1]) (g' := ![X 0, 1, X 3, 0])
        (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hh1 (P := h) (g := ![X 0, 1, X 3, 0]) (g' := ![X 0, 0, X 3, 0])
        (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hh1 (P := h) (g := ![X 0, 1, X 3, 1]) (g' := ![X 0, 0, X 3, 1])
        (by intro l hl; fin_cases l <;> simp_all)]
    ring
  have hg2 : (2 : Fin 4) ∈ g.vars := by
    by_contra hg2
    have hh2 := (hsub 2 h2).resolve_left hg2
    apply hk0
    rw [biquad03P, hgh, map_mul, map_mul, map_mul, map_mul,
      bl36_aeval_congr_notMem hg2 (P := g) (g := ![X 3, 0, 1, X 4]) (g' := ![X 3, 0, 0, X 4])
        (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hg2 (P := g) (g := ![X 3, 1, 1, X 4]) (g' := ![X 3, 1, 0, X 4])
        (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hh1 (P := h) (g := ![X 3, 1, 0, X 4]) (g' := ![X 3, 0, 0, X 4])
        (by intro l hl; fin_cases l <;> simp_all),
      bl36_aeval_congr_notMem hh1 (P := h) (g := ![X 3, 1, 1, X 4]) (g' := ![X 3, 0, 1, X 4])
        (by intro l hl; fin_cases l <;> simp_all)]
    ring
  -- `h` involves at most slot `0`.
  have hv : ∀ l ∈ h.vars, l = 0 := by
    intro l hl
    have hlg : l ∉ g.vars := fun hlg ↦ Finset.disjoint_left.1 hd hlg hl
    fin_cases l
    · rfl
    · exact absurd hg1 hlg
    · exact absurd hg2 hlg
    · exact absurd hg3 hlg
  have heh : ∀ v : Fin 4 → MvPolynomial (Fin 4) K, v 0 = X 0 → aeval v h = h := by
    intro v hv0
    have := hom_congr_vars (f₁ := (aeval v).toRingHom) (f₂ := (aeval X).toRingHom) (p₁ := h)
      (p₂ := h) (RingHom.ext fun c ↦ by simp)
      (fun l hl _ ↦ by rw [hv l hl]; simpa using hv0) rfl
    simpa using this
  have hfac : swapDetPoly q = h ^ 2 * swapDetPoly g := by
    rw [swapDetPoly, swapDetPoly, hgh, map_mul, map_mul, map_mul, map_mul,
      heh ![X 0, 1, X 3, 0] rfl, heh ![X 0, 0, X 3, 1] rfl, heh ![X 0, 0, X 3, 0] rfl,
      heh ![X 0, 1, X 3, 1] rfl]
    ring
  have hdvd : rename (Fin.castSucc : Fin 4 → Fin 5) h ∣ swapDetP q :=
    ⟨rename Fin.castSucc h * rename Fin.castSucc (swapDetPoly g), by
      rw [swapDetP, hfac, map_mul, map_pow]
      ring⟩
  have hh3 : h.degreeOf 3 = 0 := by
    by_contra h3'
    exact Finset.disjoint_left.1 hd hg3 (mem_vars_iff_degreeOf_ne_zero.2 h3')
  have hu := hh.2 _ hdvd (by
    rw [show (3 : Fin 5) = Fin.castSucc 3 from rfl, degreeOf_rename_castSucc, hh3])
  have hh0 : h.degreeOf 0 = 0 := by
    have := bl36_degreeOf_eq_zero_of_isUnit hu (Fin.castSucc 0)
    rwa [degreeOf_rename_castSucc] at this
  have hve : h.vars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun l hl ↦ ?_
    have := hv l hl
    subst this
    exact mem_vars_iff_degreeOf_ne_zero.1 hl hh0
  have hne : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    exact not_isUnit_zero hu
  rw [vars_eq_empty_iff_eq_C] at hve
  rw [hve] at hne ⊢
  exact (isUnit_iff_ne_zero.2 fun hc ↦ hne (by rw [hc, map_zero])).map C

/-- **Nondegeneracy implies irreducibility and full degree** (any field). A multiaffine `q`
with `NondegIn (swapDetP q) 0 3` and `biquad03P q ≠ 0` is irreducible and has degree exactly
one in every slot. Project-local; it links the Lemma 3.6 hypotheses to irreducibility and
asserts no existence of a nondegenerate consistent quad. -/
theorem irreducible_of_nondegIn {q : MvPolynomial (Fin 4) K} (hq : ∀ i, q.degreeOf i ≤ 1)
    (hh : NondegIn (swapDetP q) 0 3) (hk0 : biquad03P q ≠ 0) :
    Irreducible q ∧ ∀ i, q.degreeOf i = 1 := by
  classical
  obtain ⟨h0, h1, h3⟩ := vars_of_nondegIn_swapDetP hh
  obtain ⟨-, h2⟩ := vars_of_biquad03P_ne_zero hk0
  have hdeg : ∀ i, q.degreeOf i = 1 := by
    intro i
    have hi := hq i
    have hm : i ∈ q.vars := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have := mem_vars_iff_degreeOf_ne_zero.1 hm
    omega
  refine ⟨⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩, hdeg⟩
  · have := bl36_degreeOf_eq_zero_of_isUnit hu 0
    rw [hdeg] at this
    exact one_ne_zero this
  · have hd := BHCC.disjoint_vars_of_mul_eq hgh hq
    by_cases hg1 : (1 : Fin 4) ∈ g.vars
    · exact Or.inr (bl36_isUnit_right hgh hd hh hk0 hg1)
    · have hh1 : (1 : Fin 4) ∈ h.vars :=
        (Finset.mem_union.1 (vars_mul g h (hgh ▸ h1))).resolve_left hg1
      exact Or.inl (bl36_isUnit_right (hgh.trans (mul_comm g h)) hd.symm hh hk0 hh1)

end IntegrableSystems.CubeType
