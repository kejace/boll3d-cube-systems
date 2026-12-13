module

public import IntegrableSystems.Classification.CubeTypeN2T1Exclude
public import IntegrableSystems.Classification.CubeTypeN2SupportRules

/-!
# N2 support `{1, …, 7}`: generic agreement is impossible (T1 Case I and the support theorem)

Blueprint chapter `Classification_CubeTypeN2T1Close`.

* `eq_zero_of_quad`, `quad_clear_ne_zero`, `hsub_mul_sub_ne_zero`: clearing a substitution of
  degree two.
* `diag₆₅`, `efS`, `efC`, `efB`, `efB₁`: the reversed diagonal `X₅ ↦ X₆` and the `(ef)` pair
  `m' = (diag₆₅ S, diag₆₅ C)|_{X₃ = r}`, `B = m'_S C - m'_C S`, `B₁ = B|_{X₅=1} - B|_{X₅=0}`.
* `diag_wedge_efS` (E1), `exists_efS_ne_zero` (E2), `efB_eq` (E3), `efB₁_ne_zero` (E4),
  `deDelta_eq_aeval_diag₄₅` (E5), `splitPair_diag₄₅_three`.
* `efDatum`, `efRegPoly`, `efRegPoly_ne_zero`, `efDatum_spec`: the datum `Δ'` (`x₁₂ = x₁₃`,
  lower faces `134, 234` solve to `f`) and its regularity certificate `G₁ ⋯ G₉`.
* `not_genericAgree_of_diag₄₅_D₃_ne_zero`: Case I with `diag₄₅ D₃ ≠ 0` fails generic agreement;
  `not_genericAgree_vars_one_to_seven`: the support `{1, …, 7}` carries no generically agreeing
  member; `vars_eq_principalSupport_of_genericAgree`: the support theorem.

Scope: the support class `{1, …, 7}` only; the principal strata, N2, O2 and BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — clearing a substitution of degree two -/

section Quad

variable {σ : Type*} [DecidableEq σ]

private theorem nm_mul₂ {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p * q).vars := fun h ↦ (Finset.mem_union.mp (vars_mul p q h)).elim hp hq

private theorem nm_add₂ {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun h ↦ (Finset.mem_union.mp (vars_add_subset p q h)).elim hp hq

private theorem nm_sub₂ {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p - q).vars := fun h ↦
  (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h)).elim hp hq

private theorem nm_aeval₂ {k u : σ} {c G : MvPolynomial σ K} (hG : k ∉ G.vars)
    (hc : k ∉ c.vars) : k ∉ (aeval (update (X : σ → MvPolynomial σ K) u c) G).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_aeval_update_subset u c G h) with h' | h'
  · exact hG (Finset.mem_of_mem_erase h')
  · exact hc h'

/-- **Coefficients of a quadratic**: `c₀ + X_k c₁ + X_k² c₂ = 0` with `c₀, c₁, c₂` free of `X_k`
forces `c₀ = c₁ = c₂ = 0`. Project-local. -/
theorem eq_zero_of_quad {k : σ} {c₀ c₁ c₂ : MvPolynomial σ K} (h₀ : k ∉ c₀.vars)
    (h₁ : k ∉ c₁.vars) (h₂ : k ∉ c₂.vars) (h : c₀ + X k * c₁ + X k ^ 2 * c₂ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have e0 := congrArg (aeval (update (X : σ → MvPolynomial σ K) k 0)) h
  simp only [map_add, map_mul, map_pow, aeval_X, update_self, aeval_update_eq_self h₀,
    aeval_update_eq_self h₁, aeval_update_eq_self h₂, map_zero] at e0
  have hc0 : c₀ = 0 := by linear_combination e0
  subst hc0
  have e1 : X k * (c₁ + X k * c₂) = 0 := by linear_combination h
  obtain ⟨a, b⟩ := eq_zero_of_add_X_mul_eq_zero h₁ h₂
    ((mul_eq_zero.mp e1).resolve_left (X_ne_zero k))
  exact ⟨rfl, a, b⟩

/-- **The degree-two cleared product is nonzero**: for `(N, h)` split in `X_k` and
`G₀, G₁, G₂` free of `X_k`, not all zero, `h² G₀ - h N G₁ + N² G₂ ≠ 0`. Project-local. -/
theorem quad_clear_ne_zero {k : σ} {N h G₀ G₁ G₂ : MvPolynomial σ K} (hNh : SplitPair k N h)
    (g₀ : k ∉ G₀.vars) (g₁ : k ∉ G₁.vars) (g₂ : k ∉ G₂.vars) (hG : G₀ ≠ 0 ∨ G₁ ≠ 0 ∨ G₂ ≠ 0) :
    h ^ 2 * G₀ - h * N * G₁ + N ^ 2 * G₂ ≠ 0 := by
  obtain ⟨N₀, N₁, h₀, h₁, n0, n1, k0, k1, rfl, rfl, hdet⟩ := hNh
  intro hz
  have two : k ∉ (2 : MvPolynomial σ K).vars := by rw [← map_ofNat C 2]; simp
  obtain ⟨e0, e1, e2⟩ := eq_zero_of_quad (k := k)
    (c₀ := h₀ ^ 2 * G₀ - h₀ * N₀ * G₁ + N₀ ^ 2 * G₂)
    (c₁ := 2 * h₀ * h₁ * G₀ - (h₀ * N₁ + h₁ * N₀) * G₁ + 2 * N₀ * N₁ * G₂)
    (c₂ := h₁ ^ 2 * G₀ - h₁ * N₁ * G₁ + N₁ ^ 2 * G₂)
    (nm_add₂ (nm_sub₂ (nm_mul₂ (by rw [pow_two]; exact nm_mul₂ k0 k0) g₀)
      (nm_mul₂ (nm_mul₂ k0 n0) g₁)) (nm_mul₂ (by rw [pow_two]; exact nm_mul₂ n0 n0) g₂))
    (nm_add₂ (nm_sub₂ (nm_mul₂ (nm_mul₂ (nm_mul₂ two k0) k1) g₀)
      (nm_mul₂ (nm_add₂ (nm_mul₂ k0 n1) (nm_mul₂ k1 n0)) g₁))
      (nm_mul₂ (nm_mul₂ (nm_mul₂ two n0) n1) g₂))
    (nm_add₂ (nm_sub₂ (nm_mul₂ (by rw [pow_two]; exact nm_mul₂ k1 k1) g₀)
      (nm_mul₂ (nm_mul₂ k1 n1) g₁)) (nm_mul₂ (by rw [pow_two]; exact nm_mul₂ n1 n1) g₂))
    (by linear_combination hz)
  have d0 : (h₀ * N₁ - h₁ * N₀) ^ 2 * G₀ = 0 := by
    linear_combination N₁ ^ 2 * e0 - N₀ * N₁ * e1 + N₀ ^ 2 * e2
  have d2 : (h₀ * N₁ - h₁ * N₀) ^ 2 * G₂ = 0 := by
    linear_combination h₁ ^ 2 * e0 - h₀ * h₁ * e1 + h₀ ^ 2 * e2
  have d1 : (h₀ * N₁ - h₁ * N₀) ^ 2 * G₁ = 0 := by
    linear_combination 2 * h₁ * N₁ * e0 - (h₀ * N₁ + h₁ * N₀) * e1 + 2 * h₀ * N₀ * e2
  have hd2 : (h₀ * N₁ - h₁ * N₀) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  rcases hG with h | h | h
  · exact h ((mul_eq_zero.mp d0).resolve_left hd2)
  · exact h ((mul_eq_zero.mp d1).resolve_left hd2)
  · exact h ((mul_eq_zero.mp d2).resolve_left hd2)

/-- **Cleared product of two affine factors**: for `A, B, A', B'` affine in `X_u` and free of
`X_k`, `(N, h)` split in `X_k` and `A B - A' B' ≠ 0`, the cleared substitution of `A B - A' B'`
factor by factor is nonzero. Project-local. -/
theorem hsub_mul_sub_ne_zero {u k : σ} {A B A' B' N h : MvPolynomial σ K} (hA : AffIn u A)
    (hB : AffIn u B) (hA' : AffIn u A') (hB' : AffIn u B') (kA : k ∉ A.vars) (kB : k ∉ B.vars)
    (kA' : k ∉ A'.vars) (kB' : k ∉ B'.vars) (hNh : SplitPair k N h)
    (h0 : A * B - A' * B' ≠ 0) :
    hsub A u N h * hsub B u N h - hsub A' u N h * hsub B' u N h ≠ 0 := by
  have nz : ∀ {P : MvPolynomial σ K}, k ∉ P.vars →
      k ∉ (aeval (update (X : σ → MvPolynomial σ K) u 0) P).vars ∧
        k ∉ (aeval (update (X : σ → MvPolynomial σ K) u 1) P -
          aeval (update (X : σ → MvPolynomial σ K) u 0) P).vars := fun hP ↦
    ⟨nm_aeval₂ hP (by simp), nm_sub₂ (nm_aeval₂ hP (by simp)) (nm_aeval₂ hP (by simp))⟩
  have eA := hA.eq_coef
  have eB := hB.eq_coef
  have eA' := hA'.eq_coef
  have eB' := hB'.eq_coef
  obtain ⟨a0, a1⟩ := nz kA
  obtain ⟨b0, b1⟩ := nz kB
  obtain ⟨a0', a1'⟩ := nz kA'
  obtain ⟨b0', b1'⟩ := nz kB'
  simp only [hsub]
  set A₀ := aeval (update (X : σ → MvPolynomial σ K) u 0) A
  set A₁ := aeval (update (X : σ → MvPolynomial σ K) u 1) A - A₀
  set B₀ := aeval (update (X : σ → MvPolynomial σ K) u 0) B
  set B₁ := aeval (update (X : σ → MvPolynomial σ K) u 1) B - B₀
  set A₀' := aeval (update (X : σ → MvPolynomial σ K) u 0) A'
  set A₁' := aeval (update (X : σ → MvPolynomial σ K) u 1) A' - A₀'
  set B₀' := aeval (update (X : σ → MvPolynomial σ K) u 0) B'
  set B₁' := aeval (update (X : σ → MvPolynomial σ K) u 1) B' - B₀'
  have hG : A₀ * B₀ - A₀' * B₀' ≠ 0 ∨ A₀ * B₁ + A₁ * B₀ - A₀' * B₁' - A₁' * B₀' ≠ 0 ∨
      A₁ * B₁ - A₁' * B₁' ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨c0, c1, c2⟩ := hc
    apply h0
    rw [eA, eB, eA', eB']
    linear_combination c0 + X u * c1 + X u ^ 2 * c2
  have := quad_clear_ne_zero hNh (nm_sub₂ (nm_mul₂ a0 b0) (nm_mul₂ a0' b0'))
    (nm_sub₂ (nm_sub₂ (nm_add₂ (nm_mul₂ a0 b1) (nm_mul₂ a1 b0)) (nm_mul₂ a0' b1'))
      (nm_mul₂ a1' b0')) (nm_sub₂ (nm_mul₂ a1 b1) (nm_mul₂ a1' b1')) hG
  intro hz
  apply this
  linear_combination hz

/-- Evaluation of the cleared product of two affine factors where `h(z) ≠ 0`. Project-local. -/
theorem eval_hsub_mul_sub {u : σ} {A B A' B' N h : MvPolynomial σ K} (hA : AffIn u A)
    (hB : AffIn u B) (hA' : AffIn u A') (hB' : AffIn u B') {z : σ → K} (hh : eval z h ≠ 0) :
    eval z (hsub A u N h * hsub B u N h - hsub A' u N h * hsub B' u N h) =
      eval z h ^ 2 * eval (update z u (-eval z N / eval z h)) (A * B - A' * B') := by
  simp only [map_sub, map_mul, eval_hsub hA hh, eval_hsub hB hh, eval_hsub hA' hh,
    eval_hsub hB' hh]
  ring

end Quad

/-! ## The `(ef)` pair -/

noncomputable section EfPair

/-- The **reversed diagonal** `X₅ ↦ X₆`. -/
def diag₆₅ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update X 5 (X 6))

variable (R : MvPolynomial (Fin 8) K)

/-- `efS R r = diag₆₅ (slopePoly R)|_{X₃ = r}`, the slope half of the `(ef)` pair. -/
def efS (r : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 (C r)) (diag₆₅ (slopePoly R))

/-- `efC R r = diag₆₅ (constPoly R)|_{X₃ = r}`, the constant half of the `(ef)` pair. -/
def efC (r : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 (C r)) (diag₆₅ (constPoly R))

/-- `B' = m'_S C - m'_C S` for the `(ef)` pair `m' = (efS, efC)`. -/
def efB (r : K) : MvPolynomial (Fin 8) K :=
  efS R r * constPoly R - efC R r * slopePoly R

/-- `B'₁ = B'|_{X₅=1} - B'|_{X₅=0}`, the `X₅`-coefficient of `B'`. -/
def efB₁ (r : K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 1) (efB R r) -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 0) (efB R r)

variable {R}

/-- `diag₆₅` is the substitution `X₅ ↦ X₆`. -/
theorem diag₆₅_apply (P : MvPolynomial (Fin 8) K) :
    diag₆₅ P = aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6)) P := rfl

private theorem nmC {k : Fin 8} (c : K) : k ∉ (C c : MvPolynomial (Fin 8) K).vars := by
  simp

private theorem nmX {k w : Fin 8} (h : k ≠ w) : k ∉ (X w : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

private theorem nm_d65 {k : Fin 8} (hk : k ≠ 6) {P : MvPolynomial (Fin 8) K}
    (h : k = 5 ∨ k ∉ P.vars) : k ∉ (diag₆₅ P).vars := by
  rw [diag₆₅_apply]; exact notMem_vars_aeval_update h (nmX hk)

private theorem nm7S : (7 : Fin 8) ∉ (slopePoly R).vars := fun h ↦ by
  simpa using vars_slopePoly_subset R h

private theorem nm7C : (7 : Fin 8) ∉ (constPoly R).vars := fun h ↦ by
  simpa using vars_constPoly_subset R h

/-- **(E0)**: `diag₆₅ ∘ diag₅₆ = diag₆₅`. -/
theorem diag₆₅_diag₅₆ (P : MvPolynomial (Fin 8) K) : diag₆₅ (diag₅₆ P) = diag₆₅ P := by
  change (diag₆₅.comp diag₅₆) P = diag₆₅ P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [diag₅₆, diag₆₅, update]

/-- **(E0)**: `diag₅₆ ∘ diag₆₅ = diag₅₆`. -/
theorem diag₅₆_diag₆₅ (P : MvPolynomial (Fin 8) K) : diag₅₆ (diag₆₅ P) = diag₅₆ P := by
  change (diag₅₆.comp diag₆₅) P = diag₅₆ P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [diag₅₆, diag₆₅, update]

/-- Evaluation of the reversed diagonal. -/
theorem eval_diag₆₅ (p : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    eval p (diag₆₅ P) = eval (update p 5 (p 6)) P := by
  rw [diag₆₅, eval_aeval_eq]
  congr 2
  funext k
  by_cases hk : k = 5
  · subst hk; simp
  · simp [update_of_ne hk]

/-- **Variables of `efS`**: free of `X₃, X₅, X₇`. -/
theorem notMem_vars_efS (r : K) :
    (3 : Fin 8) ∉ (efS R r).vars ∧ (5 : Fin 8) ∉ (efS R r).vars ∧
      (7 : Fin 8) ∉ (efS R r).vars :=
  ⟨notMem_vars_aeval_update (Or.inl rfl) (nmC r),
    notMem_vars_aeval_update (Or.inr (nm_d65 (by decide) (Or.inl rfl))) (nmC r),
    notMem_vars_aeval_update (Or.inr (nm_d65 (by decide) (Or.inr nm7S))) (nmC r)⟩

/-- **Variables of `efC`**: free of `X₃, X₅, X₇`. -/
theorem notMem_vars_efC (r : K) :
    (3 : Fin 8) ∉ (efC R r).vars ∧ (5 : Fin 8) ∉ (efC R r).vars ∧
      (7 : Fin 8) ∉ (efC R r).vars :=
  ⟨notMem_vars_aeval_update (Or.inl rfl) (nmC r),
    notMem_vars_aeval_update (Or.inr (nm_d65 (by decide) (Or.inl rfl))) (nmC r),
    notMem_vars_aeval_update (Or.inr (nm_d65 (by decide) (Or.inr nm7C))) (nmC r)⟩

/-- `efS, efC` are free of `X₀` when `R` is. -/
theorem zero_notMem_vars_ef (h0 : (0 : Fin 8) ∉ R.vars) (r : K) :
    (0 : Fin 8) ∉ (efS R r).vars ∧ (0 : Fin 8) ∉ (efC R r).vars := by
  have hS : (0 : Fin 8) ∉ (slopePoly R).vars := fun h ↦
    h0 (Finset.mem_of_mem_erase (vars_slopePoly_subset R h))
  have hC : (0 : Fin 8) ∉ (constPoly R).vars := fun h ↦
    h0 (Finset.mem_of_mem_erase (vars_constPoly_subset R h))
  exact ⟨notMem_vars_aeval_update (Or.inr (nm_d65 (by decide) (Or.inr hS))) (nmC r),
    notMem_vars_aeval_update (Or.inr (nm_d65 (by decide) (Or.inr hC))) (nmC r)⟩

private theorem affIn_d65 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {u : Fin 8} (hu : u ≠ 5)
    (hu6 : u ≠ 6) : AffIn u (diag₆₅ P) := by
  rw [diag₆₅_apply]; exact (affIn_of_polyMA hP u).aeval_update hu (nmX hu6)

private theorem affIn_ef {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (r : K) {k : Fin 8}
    (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    AffIn k (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 (C r)) (diag₆₅ P)) := by
  have h5 : k ≠ 5 := by rcases hk with rfl | rfl | rfl <;> decide
  have h6 : k ≠ 6 := by rcases hk with rfl | rfl | rfl <;> decide
  have h3 : k ≠ 3 := by rcases hk with rfl | rfl | rfl <;> decide
  exact (affIn_d65 hP h5 h6).aeval_update h3 (nmC r)

/-- **`efS` is affine in `X₁, X₂, X₄`**. -/
theorem affIn_efS (hR : PolyMA R) (r : K) {k : Fin 8} (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    AffIn k (efS R r) :=
  affIn_ef (polyMA_slopePoly hR) r hk

/-- **`efC` is affine in `X₁, X₂, X₄`**. -/
theorem affIn_efC (hR : PolyMA R) (r : K) {k : Fin 8} (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    AffIn k (efC R r) :=
  affIn_ef (polyMA_constPoly hR) r hk

/-- `B'₁ = m'_S ∂₅C - m'_C ∂₅S` with `∂₅P = P|_{X₅=1} - P|_{X₅=0}`. -/
theorem efB₁_eq (r : K) :
    efB₁ R r = efS R r * (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 1) (constPoly R) -
        aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 0) (constPoly R)) -
      efC R r * (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 1) (slopePoly R) -
        aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 0) (slopePoly R)) := by
  obtain ⟨-, s5, -⟩ := notMem_vars_efS (R := R) r
  obtain ⟨-, c5, -⟩ := notMem_vars_efC (R := R) r
  rw [efB₁, efB]
  simp only [map_sub, map_mul, aeval_update_eq_self s5, aeval_update_eq_self c5]
  ring

/-- `B'₁` is affine in `X₃`. -/
theorem affIn_efB₁ (hR : PolyMA R) (r : K) : AffIn 3 (efB₁ R r) := by
  obtain ⟨s3, -, -⟩ := notMem_vars_efS (R := R) r
  obtain ⟨c3, -, -⟩ := notMem_vars_efC (R := R) r
  have hB : AffIn 3 (efB R r) :=
    ((affIn_of_polyMA (polyMA_constPoly hR) 3).mul_left s3).sub
      ((affIn_of_polyMA (polyMA_slopePoly hR) 3).mul_left c3)
  exact (hB.aeval_update (by decide) (by simp)).sub (hB.aeval_update (by decide) (by simp))

/-- `B'₁` is free of `X₅` and `X₇`. -/
theorem notMem_vars_efB₁ (r : K) :
    (5 : Fin 8) ∉ (efB₁ R r).vars ∧ (7 : Fin 8) ∉ (efB₁ R r).vars := by
  obtain ⟨-, -, s7⟩ := notMem_vars_efS (R := R) r
  obtain ⟨-, -, c7⟩ := notMem_vars_efC (R := R) r
  have h7 : (7 : Fin 8) ∉ (efB R r).vars :=
    nm_sub₂ (nm_mul₂ s7 nm7C) (nm_mul₂ c7 nm7S)
  exact ⟨nm_sub₂ (notMem_vars_aeval_update (Or.inl rfl) (by simp))
      (notMem_vars_aeval_update (Or.inl rfl) (by simp)),
    nm_sub₂ (notMem_vars_aeval_update (Or.inr h7) (by simp))
      (notMem_vars_aeval_update (Or.inr h7) (by simp))⟩

/-- `B'₁` is free of `X₀` when `R` is. -/
theorem zero_notMem_vars_efB₁ (h0 : (0 : Fin 8) ∉ R.vars) (r : K) :
    (0 : Fin 8) ∉ (efB₁ R r).vars := by
  obtain ⟨s0, c0⟩ := zero_notMem_vars_ef h0 r
  have hS : (0 : Fin 8) ∉ (slopePoly R).vars := fun h ↦
    h0 (Finset.mem_of_mem_erase (vars_slopePoly_subset R h))
  have hC : (0 : Fin 8) ∉ (constPoly R).vars := fun h ↦
    h0 (Finset.mem_of_mem_erase (vars_constPoly_subset R h))
  have hB : (0 : Fin 8) ∉ (efB R r).vars := nm_sub₂ (nm_mul₂ s0 hC) (nm_mul₂ c0 hS)
  exact nm_sub₂ (notMem_vars_aeval_update (Or.inr hB) (by simp))
    (notMem_vars_aeval_update (Or.inr hB) (by simp))

/-! ### The identities (E1), (E2), (E5) -/

private theorem split3_nm :
    (3 : Fin 8) ∉ (splitA₀ R 3).vars ∧ (3 : Fin 8) ∉ (splitA₁ R 3).vars ∧
      (3 : Fin 8) ∉ (splitB₀ R 3).vars ∧ (3 : Fin 8) ∉ (splitB₁ R 3).vars := by
  obtain ⟨h1, h2, h3, h4⟩ := vars_split_subset (R := R) (t := 3)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    [have := h1 h; have := h2 h; have := h3 h; have := h4 h] <;> simp at this

/-- **(E1)**: `diag₆₅(S) efC - diag₆₅(C) efS = (r - X₃) diag₆₅ D₃`. -/
theorem diag_wedge_efS (hR : PolyMA R) (r : K) :
    diag₆₅ (slopePoly R) * efC R r - diag₆₅ (constPoly R) * efS R r =
      (C r - X 3) * diag₆₅ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) := by
  obtain ⟨a0, a1, b0, b1⟩ := split3_nm (R := R)
  have fix : ∀ {P : MvPolynomial (Fin 8) K}, (3 : Fin 8) ∉ P.vars →
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 (C r)) (diag₆₅ P) = diag₆₅ P :=
    fun hP ↦ aeval_update_eq_self (nm_d65 (by decide) (Or.inr hP)) _
  have d3 : diag₆₅ (X 3 : MvPolynomial (Fin 8) K) = X 3 := by
    rw [diag₆₅_apply, aeval_X, update_of_ne (by decide)]
  rw [efS, efC, slopePoly_eq_split hR (t := 3) (by decide),
    constPoly_eq_split hR (t := 3) (by decide)]
  simp only [map_add, map_mul, map_sub, d3, fix a0, fix a1, fix b0, fix b1, aeval_X,
    update_self]
  ring

open Classical in
private theorem exists_ne_zero_of_affIn' {u : Fin 8} {G : MvPolynomial (Fin 8) K}
    (hG : AffIn u G) (h0 : G ≠ 0) :
    ∃ c ∈ ({0, 1} : Finset K),
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) u (C c)) G ≠ 0 := by
  by_contra hc
  push Not at hc
  have e0 := hc 0 (by simp)
  have e1 := hc 1 (by simp)
  rw [hG.aeval_update_C] at e0 e1
  apply h0
  rw [hG.eq_coef]
  simp only [map_zero, map_one, zero_mul, add_zero, one_mul] at e0 e1
  rw [e0] at e1 ⊢
  simp only [sub_zero, zero_add] at e1 ⊢
  rw [e1, mul_zero]

open Classical in
/-- **(E2) Choosing `r`**: if `diag₅₆ S ≠ 0`, some `r ∈ {0, 1}` has `efS R r ≠ 0`. -/
theorem exists_efS_ne_zero (hR : PolyMA R) (h : diag₅₆ (slopePoly R) ≠ 0) :
    ∃ r ∈ ({0, 1} : Finset K), efS R r ≠ 0 := by
  have h' : diag₆₅ (slopePoly R) ≠ 0 := fun h0 ↦ h (by rw [← diag₅₆_diag₆₅, h0, map_zero])
  exact exists_ne_zero_of_affIn' (affIn_d65 (polyMA_slopePoly hR) (by decide) (by decide)) h'

/-- **(E5)**: `deDelta R r = diag₄₅(D₃)|_{X₁ = r}`. -/
theorem deDelta_eq_aeval_diag₄₅ (hR : PolyMA R) (r : K) :
    deDelta R r = aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (C r))
      (diag₄₅ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3)) := by
  obtain ⟨a0, a1, b0, b1⟩ := split3_nm (R := R)
  set f := fun P : MvPolynomial (Fin 8) K ↦
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (C r)) (diag₄₅ P) with hf
  have nm3 : ∀ {P : MvPolynomial (Fin 8) K}, (3 : Fin 8) ∉ P.vars → (3 : Fin 8) ∉ (f P).vars :=
    fun hP ↦ notMem_vars_aeval_update (Or.inr (by
      rw [diag₄₅_apply]; exact notMem_vars_aeval_update (Or.inr hP) (nmX (by decide)))) (nmC r)
  have fix : ∀ {P : MvPolynomial (Fin 8) K}, (3 : Fin 8) ∉ P.vars → ∀ c : MvPolynomial (Fin 8) K,
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 3 c) (f P) = f P :=
    fun hP c ↦ aeval_update_eq_self (nm3 hP) c
  have d3 : diag₄₅ (X 3 : MvPolynomial (Fin 8) K) = X 3 := by
    rw [diag₄₅_apply, aeval_X, update_of_ne (by decide)]
  have a3 : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (C r))
      (X 3 : MvPolynomial (Fin 8) K) = X 3 := by
    rw [aeval_X, update_of_ne (by decide)]
  have hS : deS R r = f (splitA₀ R 3) + f (splitA₁ R 3) * X 3 := by
    rw [deS, slopePoly_eq_split hR (t := 3) (by decide)]
    simp only [hf, map_add, map_mul, d3, a3]
  have hC : deC R r = f (splitB₀ R 3) + f (splitB₁ R 3) * X 3 := by
    rw [deC, constPoly_eq_split hR (t := 3) (by decide)]
    simp only [hf, map_add, map_mul, d3, a3]
  have e : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (C r))
      (diag₄₅ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3)) =
      f (splitA₀ R 3) * f (splitB₁ R 3) - f (splitA₁ R 3) * f (splitB₀ R 3) := by
    simp only [hf, map_sub, map_mul]
  rw [e, deDelta, hS, hC]
  simp only [map_add, map_mul, fix a0, fix a1, fix b0, fix b1, aeval_X, update_self]
  ring

/-! ### (E3), (E4): `B'` is divisible by `X₅ - X₆` with a nonzero cofactor -/

/-- **(E3)**: for multi-affine `R` with `diag₅₆ D₃ = 0`, `B' = (X₅ - X₆) B'₁`. -/
theorem efB_eq (hR : PolyMA R)
    (hD : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0) (r : K) :
    efB R r = (X 5 - X 6) * efB₁ R r := by
  have w1 := diag_wedge_efS hR r
  rw [← diag₆₅_diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3), hD, map_zero,
    mul_zero] at w1
  obtain ⟨-, s5, -⟩ := notMem_vars_efS (R := R) r
  obtain ⟨-, c5, -⟩ := notMem_vars_efC (R := R) r
  have fS : diag₆₅ (efS R r) = efS R r := by rw [diag₆₅_apply]; exact aeval_update_eq_self s5 _
  have fC : diag₆₅ (efC R r) = efC R r := by rw [diag₆₅_apply]; exact aeval_update_eq_self c5 _
  have hdB : diag₆₅ (efB R r) = 0 := by
    rw [efB, map_sub, map_mul, map_mul, fS, fC]
    linear_combination -w1
  have hA : AffIn 5 (efB R r) :=
    ((affIn_of_polyMA (polyMA_constPoly hR) 5).mul_left s5).sub
      ((affIn_of_polyMA (polyMA_slopePoly hR) 5).mul_left c5)
  obtain ⟨B₀, B₁, h0, h1, hBe⟩ := hA
  have e1 : efB₁ R r = B₁ := by
    rw [efB₁, hBe]
    simp only [map_add, map_mul, aeval_X, update_self, aeval_update_eq_self h0,
      aeval_update_eq_self h1]
    ring
  have hd : B₀ + X 6 * B₁ = 0 := by
    have := hdB
    rw [hBe, map_add, map_mul, diag₆₅_apply, diag₆₅_apply, diag₆₅_apply, aeval_X, update_self,
      aeval_update_eq_self h0, aeval_update_eq_self h1] at this
    exact this
  rw [e1, hBe]
  linear_combination hd

private theorem rename_gen_two_aeval_seven (P : MvPolynomial (Fin 8) K) (c : MvPolynomial (Fin 8) K)
    (hc : rename (Symmetry.gen 2) c = c) :
    rename (Symmetry.gen 2) (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c) P) =
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c) (rename (Symmetry.gen 2) P) := by
  rw [aeval_rename]
  change ((rename (Symmetry.gen 2)).comp (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c)))
    P = _
  rw [comp_aeval]
  have e : (fun i ↦ rename (Symmetry.gen 2) (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c i)) =
      update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 c ∘ Symmetry.gen 2 := by
    funext i
    have g7 : Symmetry.gen 2 7 = 7 := rfl
    by_cases hi : i = 7
    · subst hi
      simp [g7, hc]
    · have hρi : Symmetry.gen 2 i ≠ 7 := fun h ↦ by
        have := Symmetry.genFun_genFun 2 i
        change Symmetry.gen 2 (Symmetry.gen 2 i) = i at this
        rw [h, g7] at this
        exact hi this.symm
      simp [update_of_ne hi, update_of_ne hρi]
  rw [e]

/-- **(E4)**: if moreover `R` is irreducible with `X₃, X₇ ∈ vars R` and `efS R r ≠ 0`, then
`B'₁ ≠ 0` (Lemma Γ through the reversal `ρ = Symmetry.gen 2`). -/
theorem efB₁_ne_zero (hirr : Irreducible R) (hR : PolyMA R) (h3 : (3 : Fin 8) ∈ R.vars)
    (h7 : (7 : Fin 8) ∈ R.vars)
    (hD : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0) {r : K}
    (hm : efS R r ≠ 0) : efB₁ R r ≠ 0 := by
  intro h0
  have e := efB_eq hR hD r
  rw [h0, mul_zero] at e
  set ρ := Symmetry.gen 2 with hρ
  set R' := rename ρ R with hR'_def
  have hS' : slopePoly R' = rename ρ (slopePoly R) := by
    rw [slopePoly, slopePoly, map_sub, rename_gen_two_aeval_seven _ _ (by simp),
      rename_gen_two_aeval_seven _ _ (by simp)]
  have hC' : constPoly R' = rename ρ (constPoly R) := by
    rw [constPoly, constPoly, rename_gen_two_aeval_seven _ _ (by simp)]
  have nmρ : ∀ {P : MvPolynomial (Fin 8) K} {j : Fin 8}, ρ j ∉ P.vars → j ∉ (rename ρ P).vars :=
    fun hP h ↦ hP ((mem_vars_rename_gen_two_iff _ _).mp h)
  obtain ⟨s3, s5, s7⟩ := notMem_vars_efS (R := R) r
  obtain ⟨c3, c5, c7⟩ := notMem_vars_efC (R := R) r
  have hB : rename ρ (efS R r) * constPoly R' - rename ρ (efC R r) * slopePoly R' = 0 := by
    rw [hS', hC', ← map_mul, ← map_mul, ← map_sub]
    change rename ρ (efB R r) = 0
    rw [e, map_zero]
  have hn : rename ρ (efC R r) ≠ 0 ∨ rename ρ (efS R r) ≠ 0 :=
    Or.inr fun h ↦ hm (rename_injective _ ρ.injective (by rw [h, map_zero]))
  exact false_of_common_diag_root (irreducible_rename_gen_two hirr) (polyMA_rename_gen_two hR)
    ((mem_vars_rename_gen_two_iff R 1).mpr h3) ((mem_vars_rename_gen_two_iff R 7).mpr h7)
    ⟨nmρ c3, nmρ c5, nmρ c7⟩ ⟨nmρ s3, nmρ s5, nmρ s7⟩ hn (by rw [hB, map_zero])
    (by rw [hB, map_zero])

/-- **The `L₁₂₃` root data split in `X₃`**: for multi-affine `R` with `diag₄₅ D₃ ≠ 0`,
`(diag₄₅ C, diag₄₅ S)` is a split pair in `X₃` with determinant `diag₄₅ D₃`. -/
theorem splitPair_diag₄₅_three (hR : PolyMA R)
    (hD : diag₄₅ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) ≠ 0) :
    SplitPair 3 (diag₄₅ (constPoly R)) (diag₄₅ (slopePoly R)) := by
  obtain ⟨a0, a1, b0, b1⟩ := split3_nm (R := R)
  have nm : ∀ {P : MvPolynomial (Fin 8) K}, (3 : Fin 8) ∉ P.vars → (3 : Fin 8) ∉ (diag₄₅ P).vars :=
    fun hP ↦ by rw [diag₄₅_apply]; exact notMem_vars_aeval_update (Or.inr hP) (nmX (by decide))
  have d3 : diag₄₅ (X 3 : MvPolynomial (Fin 8) K) = X 3 := by
    rw [diag₄₅_apply, aeval_X, update_of_ne (by decide)]
  refine ⟨diag₄₅ (splitB₀ R 3), diag₄₅ (splitB₁ R 3), diag₄₅ (splitA₀ R 3),
    diag₄₅ (splitA₁ R 3), nm b0, nm b1, nm a0, nm a1, ?_, ?_, ?_⟩
  · rw [constPoly_eq_split hR (t := 3) (by decide), map_add, map_mul, d3]; ring
  · rw [slopePoly_eq_split hR (t := 3) (by decide), map_add, map_mul, d3]; ring
  · simpa only [map_sub, map_mul] using hD

end EfPair

/-! ## Project-local Mathlib supplement — the datum `Δ'` and its regularity certificate

Parameter ring `K[X₀, …, X₁₅]`: `0 … 10` the initial coordinates
`x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄` (the order of `initialOfCoords`), `11 = f`,
`12 = y` (a placeholder for `x₁₂₃`), `13, 14, 15` spare. -/

noncomputable section EfDatum

/-- Slots of the lower face `123` (`x₁₂` read from `x₁₃`; slot `5` spare; top `y`). -/
def e₁₂₃f : Fin 8 → Fin 16 := ![0, 1, 2, 3, 6, 13, 8, 12]
/-- Slots of the lower face `124` (`x₁₂` read from `x₁₃`; top `f`). -/
def e₁₂₄f : Fin 8 → Fin 16 := ![0, 1, 2, 4, 6, 7, 9, 11]
/-- Slots of the lower face `234` (top `f`). -/
def e₂₃₄f : Fin 8 → Fin 16 := ![0, 2, 3, 4, 8, 9, 10, 11]
/-- Slots of the upper face `U₂` (slots `5, 7` go to spare coordinates). -/
def eU₂f : Fin 8 → Fin 16 := ![2, 6, 8, 9, 12, 13, 11, 14]
/-- Slots of the upper face `U₃` (slots `6, 7` go to spare coordinates). -/
def eU₃f : Fin 8 → Fin 16 := ![3, 6, 8, 10, 12, 11, 13, 14]

theorem e₁₂₃f_injective : Injective e₁₂₃f := by decide
theorem e₁₂₄f_injective : Injective e₁₂₄f := by decide
theorem e₂₃₄f_injective : Injective e₂₃₄f := by decide
theorem eU₂f_injective : Injective eU₂f := by decide
theorem eU₃f_injective : Injective eU₃f := by decide

variable (R : MvPolynomial (Fin 8) K)

/-- `N₁₄ = c₁₃₄ N₅`. -/
def efN₁₄ : MvPolynomial (Fin 16) K := rename t0c₁₃₄ (deRootN R 5)
/-- `h₁₄ = c₁₃₄ h₅`. -/
def efH₁₄ : MvPolynomial (Fin 16) K := rename t0c₁₃₄ (deRootH R 5)
/-- `N₂₄ = e₂₃₄ N₅`. -/
def efN₂₄ : MvPolynomial (Fin 16) K := rename e₂₃₄f (deRootN R 5)
/-- `h₂₄ = e₂₃₄ h₅`. -/
def efH₂₄ : MvPolynomial (Fin 16) K := rename e₂₃₄f (deRootH R 5)
/-- `N_y = e₁₂₃ (diag₄₅ C)`. -/
def efNy : MvPolynomial (Fin 16) K := rename e₁₂₃f (diag₄₅ (constPoly R))
/-- `h_y = e₁₂₃ (diag₄₅ S)`. -/
def efHy : MvPolynomial (Fin 16) K := rename e₁₂₃f (diag₄₅ (slopePoly R))

/-- The point `z[5 ↦ z₆][7 ↦ -N₁₄/h₁₄][9 ↦ -N₂₄/h₂₄]` (all read at `z`). -/
def efPt (z : Fin 16 → K) : Fin 16 → K :=
  update (update (update z 5 (z 6)) 7 (-eval z (efN₁₄ R) / eval z (efH₁₄ R))) 9
    (-eval z (efN₂₄ R) / eval z (efH₂₄ R))

/-- **The datum `Δ'(z)`**: coordinates of `efPt R z`. Project-local. -/
def efDatum (z : Fin 16 → K) : Initial K :=
  initialOfCoords fun i : Fin 11 ↦ efPt R z (Fin.castLE (by norm_num) i)

/-- `∂₅P = P|_{X₅=1} - P|_{X₅=0}`. -/
def efD₅ (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 1) P -
    aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 0) P

/-- `G₆, G₉`: the double cleared substitution `x₁₄`, then `x₂₄` of `e₁₂₄ P`. -/
def efG6 (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (rename e₁₂₄f P) 7 (efN₁₄ R) (efH₁₄ R)) 9 (efN₂₄ R) (efH₂₄ R)

/-- `G₇`: the cleared substitution `y ↦ x₁₂₃` of `e_{U₃} (diag₅₆ S)`. -/
def efG7 : MvPolynomial (Fin 16) K :=
  hsub (rename eU₃f (diag₅₆ (slopePoly R))) 12 (efNy R) (efHy R)

/-- `G₈`: the degree-two cleared substitution `y ↦ x₁₂₃` of `e_{U₂} B'₁`, then `x₂₄`. -/
def efG8 (r : K) : MvPolynomial (Fin 16) K :=
  hsub (hsub (rename eU₂f (efS R r)) 12 (efNy R) (efHy R) *
      hsub (rename eU₂f (efD₅ (constPoly R))) 12 (efNy R) (efHy R) -
    hsub (rename eU₂f (efC R r)) 12 (efNy R) (efHy R) *
      hsub (rename eU₂f (efD₅ (slopePoly R))) 12 (efNy R) (efHy R)) 9 (efN₂₄ R) (efH₂₄ R)

/-- **The regularity certificate** `G₁ ⋯ G₉` of the datum `Δ'`. Project-local. -/
def efRegPoly (r : K) : MvPolynomial (Fin 16) K :=
  efH₁₄ R * efH₂₄ R * rename t0c₁₃₄ (deSplitD R 5) * rename e₂₃₄f (deSplitD R 5) * efHy R *
    efG6 R (slopePoly R) * efG7 R * efG8 R r * efG6 R R

variable {R}

private theorem nm_ren {c : Fin 8 → Fin 16} (hc : Injective c) {w : Fin 8}
    {p : MvPolynomial (Fin 8) K} (hp : w ∉ p.vars) : c w ∉ (rename c p).vars := by
  intro h
  obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp (vars_rename c p h)
  exact hp (hc hvw ▸ hv)

private theorem nmr' {c : Fin 8 → Fin 16} {k : Fin 16} (hk : ∀ i, c i ≠ k)
    (F : MvPolynomial (Fin 8) K) : k ∉ (rename c F).vars :=
  notMem_vars_rename_of_forall_ne hk F

private theorem affIn_efD₅ {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {k : Fin 8} (hk : k ≠ 5) :
    AffIn k (efD₅ P) :=
  ((affIn_of_polyMA hP k).aeval_update hk (by simp)).sub
    ((affIn_of_polyMA hP k).aeval_update hk (by simp))

theorem efB₁_eq_efD₅ (r : K) :
    efB₁ R r = efS R r * efD₅ (constPoly R) - efC R r * efD₅ (slopePoly R) :=
  efB₁_eq r

section Full

variable (hirr : Irreducible R) (hR : PolyMA R) (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7})
include hirr hR hvars

private theorem sp_slot' {u w : Fin 8} (hu7 : u ≠ 7) (hw7 : w ≠ 7) (huw : u ≠ w) (hu0 : u ≠ 0)
    (hw0 : w ≠ 0) : SplitPair w (deRootN R u) (deRootH R u) :=
  splitPair_slot hirr hR hu7 hw7 huw (by rw [hvars]; fin_cases u <;> simp_all)
    (by rw [hvars]; fin_cases w <;> simp_all)

/-- **`efRegPoly ≠ 0`**: for irreducible multi-affine `R` with `vars R = {1, …, 7}`,
`diag₄₅ D₃ ≠ 0`, `diag₄₅ S ≠ 0`, `diag₅₆ S ≠ 0`, `diag₅₆ D₃ = 0` and `efS R r ≠ 0`.
Project-local. -/
theorem efRegPoly_ne_zero
    (hD45 : diag₄₅ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) ≠ 0)
    (hS45 : diag₄₅ (slopePoly R) ≠ 0) (hS56 : diag₅₆ (slopePoly R) ≠ 0)
    (hD56 : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0) {r : K}
    (hm : efS R r ≠ 0) : efRegPoly R r ≠ 0 := by
  have h7 := degreeOf_seven_of_full hR hvars
  have hm' : ∀ w : Fin 8, w ≠ 0 → w ∈ R.vars := fun w hw ↦ by
    rw [hvars]; fin_cases w <;> simp_all
  have h0 : (0 : Fin 8) ∉ R.vars := by rw [hvars]; decide
  have hS := slopePoly_ne_zero_of_full hR hvars
  have hR0 : R ≠ 0 := hirr.ne_zero
  have hSm := polyMA_slopePoly hR
  have hCm := polyMA_constPoly hR
  have ren : ∀ {c : Fin 8 → Fin 16}, Injective c → ∀ {F : MvPolynomial (Fin 8) K}, F ≠ 0 →
      rename c F ≠ 0 := fun hc F hF h0 ↦ hF (rename_injective _ hc (by rw [h0, map_zero]))
  have nm : ∀ {c : Fin 8 → Fin 16} {k : Fin 16}, (∀ i, c i ≠ k) →
      ∀ F : MvPolynomial (Fin 8) K, k ∉ (rename c F).vars := fun hk F ↦ nmr' hk F
  have hD : deSplitD R 5 ≠ 0 :=
    splitDet_ne_zero hirr hR h7 (by decide) (hm' 5 (by decide))
  -- split pairs of the root data
  have s14 : SplitPair (3 : Fin 16) (efN₁₄ R) (efH₁₄ R) :=
    splitPair_rename t0c₁₃₄_injective
      (sp_slot' hirr hR hvars (u := 5) (w := 2) (by decide) (by decide) (by decide) (by decide)
        (by decide))
  have s24 : SplitPair (8 : Fin 16) (efN₂₄ R) (efH₂₄ R) :=
    splitPair_rename e₂₃₄f_injective
      (sp_slot' hirr hR hvars (u := 5) (w := 4) (by decide) (by decide) (by decide) (by decide)
        (by decide))
  have s24' : SplitPair (10 : Fin 16) (efN₂₄ R) (efH₂₄ R) :=
    splitPair_rename e₂₃₄f_injective
      (sp_slot' hirr hR hvars (u := 5) (w := 6) (by decide) (by decide) (by decide) (by decide)
        (by decide))
  have sy : SplitPair (3 : Fin 16) (efNy R) (efHy R) :=
    splitPair_rename e₁₂₃f_injective (splitPair_diag₄₅_three hR hD45)
  -- G6, G9
  have g6 : ∀ {P : MvPolynomial (Fin 8) K}, PolyMA P → P ≠ 0 → efG6 R P ≠ 0 := by
    intro P hP hP0
    have a : ∀ w : Fin 8, AffIn (e₁₂₄f w) (rename e₁₂₄f P) :=
      fun w ↦ affIn_rename e₁₂₄f_injective (affIn_of_polyMA hP w)
    have i1 := hsub_ne_zero (a 5) (nm (k := 3) (by decide) P) s14 (ren e₁₂₄f_injective hP0)
    have a9 : AffIn (9 : Fin 16) (hsub (rename e₁₂₄f P) 7 (efN₁₄ R) (efH₁₄ R)) :=
      affIn_hsub (by decide) (a 6) (nm (by decide) _) (nm (by decide) _)
    exact hsub_ne_zero a9
      (notMem_vars_hsub (nm (k := 8) (by decide) P) (nm (by decide) _) (nm (by decide) _)) s24 i1
  -- G7
  have g7 : efG7 R ≠ 0 := by
    have a4 : AffIn (4 : Fin 8) (diag₅₆ (slopePoly R)) :=
      (affIn_of_polyMA hSm 4).aeval_update (by decide) (nmX (by decide))
    have n0 : (0 : Fin 8) ∉ (diag₅₆ (slopePoly R)).vars := by
      have hS0 : (0 : Fin 8) ∉ (slopePoly R).vars := fun h ↦
        h0 (Finset.mem_of_mem_erase (vars_slopePoly_subset R h))
      exact notMem_vars_aeval_update (Or.inr hS0) (nmX (by decide))
    exact hsub_ne_zero (affIn_rename eU₃f_injective a4) (nm_ren eU₃f_injective n0) sy
      (ren eU₃f_injective hS56)
  -- G8
  have g8 : efG8 R r ≠ 0 := by
    have hB := efB₁_ne_zero hirr hR (hm' 3 (by decide)) (hm' 7 (by decide)) hD56 hm
    have aS := affIn_rename eU₂f_injective (affIn_efS hR r (k := 4) (by decide))
    have aC := affIn_rename eU₂f_injective (affIn_efC hR r (k := 4) (by decide))
    have aDC := affIn_rename eU₂f_injective (affIn_efD₅ hCm (k := 4) (by decide))
    have aDS := affIn_rename eU₂f_injective (affIn_efD₅ hSm (k := 4) (by decide))
    have i1 := hsub_mul_sub_ne_zero aS aDC aC aDS (nm (k := 3) (by decide) _)
      (nm (k := 3) (by decide) _) (nm (k := 3) (by decide) _) (nm (k := 3) (by decide) _) sy
      (by
        rw [← map_mul, ← map_mul, ← map_sub, ← efB₁_eq_efD₅]
        exact ren eU₂f_injective hB)
    obtain ⟨s3, -, -⟩ := notMem_vars_efS (R := R) r
    obtain ⟨c3, -, -⟩ := notMem_vars_efC (R := R) r
    have n9S : (9 : Fin 16) ∉ (hsub (rename eU₂f (efS R r)) 12 (efNy R) (efHy R)).vars :=
      notMem_vars_hsub (nm_ren eU₂f_injective s3) (nm (by decide) _) (nm (by decide) _)
    have n9C : (9 : Fin 16) ∉ (hsub (rename eU₂f (efC R r)) 12 (efNy R) (efHy R)).vars :=
      notMem_vars_hsub (nm_ren eU₂f_injective c3) (nm (by decide) _) (nm (by decide) _)
    have a9 : AffIn (9 : Fin 16) (hsub (rename eU₂f (efS R r)) 12 (efNy R) (efHy R) *
        hsub (rename eU₂f (efD₅ (constPoly R))) 12 (efNy R) (efHy R) -
      hsub (rename eU₂f (efC R r)) 12 (efNy R) (efHy R) *
        hsub (rename eU₂f (efD₅ (slopePoly R))) 12 (efNy R) (efHy R)) :=
      ((affIn_hsub (by decide) (affIn_rename eU₂f_injective (affIn_efD₅ hCm (k := 3)
        (by decide))) (nm (by decide) _) (nm (by decide) _)).mul_left n9S).sub
        ((affIn_hsub (by decide) (affIn_rename eU₂f_injective (affIn_efD₅ hSm (k := 3)
          (by decide))) (nm (by decide) _) (nm (by decide) _)).mul_left n9C)
    have n10 : ∀ F : MvPolynomial (Fin 8) K,
        (10 : Fin 16) ∉ (hsub (rename eU₂f F) 12 (efNy R) (efHy R)).vars := fun F ↦
      notMem_vars_hsub (nm (by decide) _) (nm (by decide) _) (nm (by decide) _)
    exact hsub_ne_zero a9 (nm_sub₂ (nm_mul₂ (n10 _) (n10 _)) (nm_mul₂ (n10 _) (n10 _))) s24' i1
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero s14.h_ne_zero s24.h_ne_zero) (ren t0c₁₃₄_injective hD))
    (ren e₂₃₄f_injective hD)) (ren e₁₂₃f_injective hS45)) (g6 hSm hS)) g7) g8) (g6 hR hR0)

end Full

/-! ### The datum on the regular locus -/

private theorem lower_slot₂ (hR : PolyMA R) {u : Fin 8} (hu : u ≠ 7) {c : Fin 8 → Fin 16}
    {t : Fin 16} (hc : c 7 = t) (z : Fin 16 → K) (hh : eval z (rename c (deRootH R u)) ≠ 0)
    (hD : eval z (rename c (deSplitD R u)) ≠ 0) :
    slope (evalP R) (update (z ∘ c) u (-eval z (rename c (deRootN R u)) /
        eval z (rename c (deRootH R u)))) ≠ 0 ∧
      solve (evalP R) (update (z ∘ c) u (-eval z (rename c (deRootN R u)) /
        eval z (rename c (deRootH R u)))) = z t := by
  have h7 : (z ∘ c) 7 = z t := by simp [hc]
  have hh' : eval (z ∘ c) (splitA₁ R u) * z t + eval (z ∘ c) (splitB₁ R u) ≠ 0 := by
    simpa [eval_rename, deRootH, hc] using hh
  have hD' : eval (z ∘ c) (splitA₀ R u * splitB₁ R u - splitA₁ R u * splitB₀ R u) ≠ 0 := by
    simpa [eval_rename, deSplitD] using hD
  have e : -eval z (rename c (deRootN R u)) / eval z (rename c (deRootH R u)) =
      slotRoot R u (z ∘ c) (z t) := by
    simp only [slotRoot, eval_rename, deRootN, deRootH, map_add, map_mul, eval_X, h7]
  rw [e]
  refine ⟨?_, solve_update_slotRoot hR hu _ hh' hD'⟩
  rw [slope_update_slotRoot hR hu _ hh']
  exact div_ne_zero hD' hh'

theorem efPt_comp₁₃₄ (z : Fin 16 → K) :
    efPt R z ∘ t0c₁₃₄ = update (z ∘ t0c₁₃₄) 5 (-eval z (efN₁₄ R) / eval z (efH₁₄ R)) := by
  funext j; fin_cases j <;> simp [efPt, t0c₁₃₄]

theorem efPt_comp₂₃₄ (z : Fin 16 → K) :
    efPt R z ∘ e₂₃₄f = update (z ∘ e₂₃₄f) 5 (-eval z (efN₂₄ R) / eval z (efH₂₄ R)) := by
  funext j; fin_cases j <;> simp [efPt, e₂₃₄f]

theorem efPt_comp₁₂₄ (z : Fin 16 → K) :
    efPt R z ∘ e₁₂₄f = update (update z 9 (-eval z (efN₂₄ R) / eval z (efH₂₄ R))) 7
      (-eval z (efN₁₄ R) / eval z (efH₁₄ R)) ∘ e₁₂₄f := by
  funext j; fin_cases j <;> simp [efPt, e₁₂₄f]

theorem efDatum_faceLower₁₂₃ (z : Fin 16 → K) :
    (efDatum R z).faceLower₁₂₃ = update (update (z ∘ e₁₂₃f) 5 (z 6)) 7 0 := by
  funext j; fin_cases j <;> simp [efPt, e₁₂₃f, efDatum, initialOfCoords, Initial.faceLower₁₂₃, face]

theorem efDatum_faceLower₁₂₄ (z : Fin 16 → K) :
    (efDatum R z).faceLower₁₂₄ = update (efPt R z ∘ e₁₂₄f) 7 0 := by
  funext j; fin_cases j <;> simp [efPt, e₁₂₄f, efDatum, initialOfCoords, Initial.faceLower₁₂₄, face]

theorem efDatum_faceLower₁₃₄ (z : Fin 16 → K) :
    (efDatum R z).faceLower₁₃₄ = update (efPt R z ∘ t0c₁₃₄) 7 0 := by
  funext j; fin_cases j <;> rfl

theorem efDatum_faceLower₂₃₄ (z : Fin 16 → K) :
    (efDatum R z).faceLower₂₃₄ = update (efPt R z ∘ e₂₃₄f) 7 0 := by
  funext j; fin_cases j <;> rfl

/-- Evaluation of the double cleared substitution `G₆, G₉`. Project-local. -/
theorem eval_efG6 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {z : Fin 16 → K}
    (h14 : eval z (efH₁₄ R) ≠ 0) (h24 : eval z (efH₂₄ R) ≠ 0) :
    eval z (efG6 R P) = eval z (efH₂₄ R) * (eval z (efH₁₄ R) * eval (efPt R z ∘ e₁₂₄f) P) := by
  have a : ∀ w : Fin 8, AffIn (e₁₂₄f w) (rename e₁₂₄f P) :=
    fun w ↦ affIn_rename e₁₂₄f_injective (affIn_of_polyMA hP w)
  have a9 : AffIn (9 : Fin 16) (hsub (rename e₁₂₄f P) 7 (efN₁₄ R) (efH₁₄ R)) :=
    affIn_hsub (by decide) (a 6) (nmr' (by decide) _) (nmr' (by decide) _)
  have n9H : (9 : Fin 16) ∉ (efH₁₄ R).vars := nmr' (by decide) _
  have n9N : (9 : Fin 16) ∉ (efN₁₄ R).vars := nmr' (by decide) _
  have a7 : AffIn (7 : Fin 16) (rename e₁₂₄f P) := a 5
  rw [efG6, eval_hsub a9 h24,
    eval_hsub a7 (by rw [eval_update_of_notMem_vars n9H]; exact h14)]
  simp only [eval_update_of_notMem_vars n9H, eval_update_of_notMem_vars n9N, eval_rename]
  rw [efPt_comp₁₂₄]

private theorem eval_congr_off {P : MvPolynomial (Fin 8) K} {a b : Fin 8} (ha : a ∉ P.vars)
    (hb : b ∉ P.vars) {f g : Fin 8 → K}
    (h : ∀ j : Fin 8, j ≠ a → j ≠ b → f j = g j) : eval f P = eval g P :=
  evalP_congr_vars (P := P) fun v hv ↦ h v (fun e ↦ ha (e ▸ hv)) (fun e ↦ hb (e ▸ hv))

/-- **The datum on the regular locus**: where `efRegPoly R r (z) ≠ 0` and `X₀ ∉ vars R`, the
four lower slopes of `Q = evalP R` at `v = Δ'(z)` are nonzero, `x₁₃₄ = x₂₃₄ = z₁₁`,
`x₁₂₃ = -N_y(z)/h_y(z)`, `S(U₃) ≠ 0`, `B'₁(U₂) ≠ 0`, and `R` at `L₁₂₄[7 ↦ z₁₁]` is nonzero.
Project-local. -/
theorem efDatum_spec (hR : PolyMA R) (h0 : (0 : Fin 8) ∉ R.vars) {r : K} {z : Fin 16 → K}
    (hz : eval z (efRegPoly R r) ≠ 0) :
    (∀ ℓ, slope (evalP R) ((efDatum R z).lowerFace ℓ) ≠ 0) ∧
      (efDatum R z).x₁₃₄ (evalP R) = z 11 ∧ (efDatum R z).x₂₃₄ (evalP R) = z 11 ∧
      (efDatum R z).x₁₂₃ (evalP R) = -eval z (efNy R) / eval z (efHy R) ∧
      eval ((efDatum R z).faceUpper₃ (evalP R)) (slopePoly R) ≠ 0 ∧
      eval ((efDatum R z).faceUpper₂ (evalP R)) (efB₁ R r) ≠ 0 ∧
      evalP R (update (efDatum R z).faceLower₁₂₄ 7 (z 11)) ≠ 0 := by
  simp only [efRegPoly, map_mul, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h14, h24⟩, hD14⟩, hD24⟩, hy⟩, hG6⟩, hG7⟩, hG8⟩, hG9⟩ := hz
  have hSm := polyMA_slopePoly hR
  have hCm := polyMA_constPoly hR
  rw [eval_efG6 hSm h14 h24] at hG6
  rw [eval_efG6 hR h14 h24] at hG9
  have s124 : eval (efPt R z ∘ e₁₂₄f) (slopePoly R) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hG6)
  have r124 : eval (efPt R z ∘ e₁₂₄f) R ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hG9)
  obtain ⟨l4, x4⟩ := lower_slot₂ hR (u := 5) (by decide) (c := t0c₁₃₄) (t := 11) rfl z h14 hD14
  obtain ⟨l6, x6⟩ := lower_slot₂ hR (u := 5) (by decide) (c := e₂₃₄f) (t := 11) rfl z h24 hD24
  have ev123 : ∀ P : MvPolynomial (Fin 8) K,
      eval (update (z ∘ e₁₂₃f) 5 (z 6)) P = eval z (rename e₁₂₃f (diag₄₅ P)) := fun P ↦ by
    rw [eval_rename, eval_diag₄₅]; rfl
  have e134 : (efDatum R z).x₁₃₄ (evalP R) = z 11 := by
    rw [Initial.x₁₃₄, efDatum_faceLower₁₃₄, solve_update_seven_zero, efPt_comp₁₃₄]; exact x4
  have e234 : (efDatum R z).x₂₃₄ (evalP R) = z 11 := by
    rw [Initial.x₂₃₄, efDatum_faceLower₂₃₄, solve_update_seven_zero, efPt_comp₂₃₄]; exact x6
  have e123 : (efDatum R z).x₁₂₃ (evalP R) = -eval z (efNy R) / eval z (efHy R) := by
    rw [Initial.x₁₂₃, efDatum_faceLower₁₂₃, solve_update_seven_zero, solve, ← eval_constPoly,
      ← eval_slopePoly, ev123, ev123]
    rfl
  -- `G₇` at `U₃`
  have n0S : (0 : Fin 8) ∉ (slopePoly R).vars := fun h ↦
    h0 (Finset.mem_of_mem_erase (vars_slopePoly_subset R h))
  have a4 : AffIn (4 : Fin 8) (diag₅₆ (slopePoly R)) :=
    (affIn_of_polyMA hSm 4).aeval_update (by decide) (nmX (by decide))
  have n6 : (6 : Fin 8) ∉ (diag₅₆ (slopePoly R)).vars :=
    notMem_vars_aeval_update (Or.inl rfl) (nmX (by decide))
  have n7 : (7 : Fin 8) ∉ (diag₅₆ (slopePoly R)).vars :=
    notMem_vars_aeval_update (Or.inr nm7S) (nmX (by decide))
  have a12 : AffIn (12 : Fin 16) (rename eU₃f (diag₅₆ (slopePoly R))) :=
    affIn_rename eU₃f_injective a4
  rw [efG7, eval_hsub a12 hy, eval_rename] at hG7
  have u3 : eval (update z 12 (-eval z (efNy R) / eval z (efHy R)) ∘ eU₃f)
      (diag₅₆ (slopePoly R)) = eval ((efDatum R z).faceUpper₃ (evalP R)) (slopePoly R) := by
    rw [eval_congr_off n6 n7 (g := (efDatum R z).faceUpper₃ (evalP R)) fun j hj6 hj7 ↦ ?_,
      eval_diag₅₆]
    · rw [update_eq_self_iff.mpr]
      simp [Initial.faceUpper₃, face, e134, e234]
    · fin_cases j
      all_goals first
        | exact absurd rfl hj6
        | exact absurd rfl hj7
        | (simp [eU₃f, Initial.faceUpper₃, face, e123, e134, e234]; done)
        | simp [eU₃f, Initial.faceUpper₃, face, efDatum, initialOfCoords, efPt]
  -- `G₈` at `U₂`
  have aS : AffIn (12 : Fin 16) (rename eU₂f (efS R r)) :=
    affIn_rename eU₂f_injective (affIn_efS hR r (k := 4) (by decide))
  have aC : AffIn (12 : Fin 16) (rename eU₂f (efC R r)) :=
    affIn_rename eU₂f_injective (affIn_efC hR r (k := 4) (by decide))
  have aDC : AffIn (12 : Fin 16) (rename eU₂f (efD₅ (constPoly R))) :=
    affIn_rename eU₂f_injective (affIn_efD₅ hCm (k := 4) (by decide))
  have aDS : AffIn (12 : Fin 16) (rename eU₂f (efD₅ (slopePoly R))) :=
    affIn_rename eU₂f_injective (affIn_efD₅ hSm (k := 4) (by decide))
  obtain ⟨s3, -, -⟩ := notMem_vars_efS (R := R) r
  obtain ⟨c3, -, -⟩ := notMem_vars_efC (R := R) r
  have n9S : (9 : Fin 16) ∉ (hsub (rename eU₂f (efS R r)) 12 (efNy R) (efHy R)).vars :=
    notMem_vars_hsub (nm_ren eU₂f_injective s3) (nmr' (by decide) _) (nmr' (by decide) _)
  have n9C : (9 : Fin 16) ∉ (hsub (rename eU₂f (efC R r)) 12 (efNy R) (efHy R)).vars :=
    notMem_vars_hsub (nm_ren eU₂f_injective c3) (nmr' (by decide) _) (nmr' (by decide) _)
  have a9 : AffIn (9 : Fin 16) (hsub (rename eU₂f (efS R r)) 12 (efNy R) (efHy R) *
      hsub (rename eU₂f (efD₅ (constPoly R))) 12 (efNy R) (efHy R) -
    hsub (rename eU₂f (efC R r)) 12 (efNy R) (efHy R) *
      hsub (rename eU₂f (efD₅ (slopePoly R))) 12 (efNy R) (efHy R)) :=
    ((affIn_hsub (by decide) (affIn_rename eU₂f_injective (affIn_efD₅ hCm (k := 3)
      (by decide))) (nmr' (by decide) _) (nmr' (by decide) _)).mul_left n9S).sub
      ((affIn_hsub (by decide) (affIn_rename eU₂f_injective (affIn_efD₅ hSm (k := 3)
        (by decide))) (nmr' (by decide) _) (nmr' (by decide) _)).mul_left n9C)
  have n9Hy : (9 : Fin 16) ∉ (efHy R).vars := nmr' (by decide) _
  have n9Ny : (9 : Fin 16) ∉ (efNy R).vars := nmr' (by decide) _
  rw [efG8, eval_hsub a9 h24, eval_hsub_mul_sub aS aDC aC aDS
    (by rw [eval_update_of_notMem_vars n9Hy]; exact hy), eval_update_of_notMem_vars n9Hy,
    eval_update_of_notMem_vars n9Ny, ← map_mul, ← map_mul, ← map_sub, ← efB₁_eq_efD₅,
    eval_rename] at hG8
  have b2 := right_ne_zero_of_mul (right_ne_zero_of_mul hG8)
  obtain ⟨b5, b7⟩ := notMem_vars_efB₁ (R := R) r
  rw [eval_congr_off b5 b7 (g := (efDatum R z).faceUpper₂ (evalP R)) fun j hj5 hj7 ↦ ?_] at b2
  swap
  · fin_cases j
    all_goals first
      | exact absurd rfl hj5
      | exact absurd rfl hj7
      | (simp [eU₂f, Initial.faceUpper₂, face, e123, e234]; done)
      | simp [eU₂f, Initial.faceUpper₂, face, efDatum, initialOfCoords, efPt]
  refine ⟨fun ℓ ↦ ?_, e134, e234, e123, ?_, b2, ?_⟩
  · fin_cases ℓ
    · change slope _ (efDatum R z).faceLower₁₂₃ ≠ 0
      rw [efDatum_faceLower₁₂₃, slope_update_seven_zero, ← eval_slopePoly, ev123]; exact hy
    · change slope _ (efDatum R z).faceLower₁₂₄ ≠ 0
      rw [efDatum_faceLower₁₂₄, slope_update_seven_zero, ← eval_slopePoly]; exact s124
    · change slope _ (efDatum R z).faceLower₁₃₄ ≠ 0
      rw [efDatum_faceLower₁₃₄, slope_update_seven_zero, efPt_comp₁₃₄]; exact l4
    · change slope _ (efDatum R z).faceLower₂₃₄ ≠ 0
      rw [efDatum_faceLower₂₃₄, slope_update_seven_zero, efPt_comp₂₃₄]; exact l6
  · rw [← u3]; exact right_ne_zero_of_mul hG7
  · rw [efDatum_faceLower₁₂₄, update_idem, update_eq_self_iff.mpr]
    · exact r124
    · simp [efPt, e₁₂₄f]

end EfDatum

/-! ## The exclusion -/

section Exclusion

variable {R : MvPolynomial (Fin 8) K}

/-- A polynomial in slots `1, 2, 4, 6` only takes the same value on `U₂` and `U₃` when
`x₁₂ = x₁₃`. -/
private theorem eval_U₂_eq_U₃ {P : MvPolynomial (Fin 8) K} (h0 : (0 : Fin 8) ∉ P.vars)
    (h3 : (3 : Fin 8) ∉ P.vars) (h5 : (5 : Fin 8) ∉ P.vars) (h7 : (7 : Fin 8) ∉ P.vars)
    (Q : (Fin 8 → K) → K) (v : Initial K) (hv : v.x₁₂ = v.x₁₃) :
    eval (v.faceUpper₂ Q) P = eval (v.faceUpper₃ Q) P := by
  refine evalP_congr_vars (P := P) fun j hj ↦ ?_
  fin_cases j
  · exact absurd hj h0
  · simpa [Initial.faceUpper₂, Initial.faceUpper₃, face] using hv
  · simp [Initial.faceUpper₂, Initial.faceUpper₃, face]
  · exact absurd hj h3
  · simp [Initial.faceUpper₂, Initial.faceUpper₃, face]
  · exact absurd hj h5
  · simp [Initial.faceUpper₂, Initial.faceUpper₃, face]
  · exact absurd hj h7

/-- **Case I with `diag₄₅ D₃ ≠ 0` is excluded**: over an infinite field, an irreducible
multi-affine `R` with `vars R = {1, …, 7}` and `diag₄₅ D₃ ≠ 0` fails generic agreement.
Scope: the support class `{1, …, 7}` only; the principal strata, N2, O2 and BHCC stay open.
Project-local. -/
theorem not_genericAgree_of_diag₄₅_D₃_ne_zero [Infinite K] (hirr : Irreducible R)
    (hR : PolyMA R) (hv : R.vars = {1, 2, 3, 4, 5, 6, 7})
    (hD : diag₄₅ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) ≠ 0) :
    ¬ GenericAgree (evalP R) := by
  intro hG
  have hD56 := (tdiag_ne_zero_of_genericAgree hirr hR hv hG).2.1
  have hS56 := diag₅₆_slopePoly_ne_zero_of_genericAgree hirr hR hv hG
  have hS45 := diag₄₅_slopePoly_ne_zero_of_genericAgree hirr hR hv hG
  obtain ⟨r, -, hm⟩ := exists_efS_ne_zero hR hS56
  have h0 : (0 : Fin 8) ∉ R.vars := by rw [hv]; decide
  obtain ⟨z, hz⟩ :=
    exists_eval_ne_zero_iff.mpr (efRegPoly_ne_zero hirr hR hv hD hS45 hS56 hD56 hm)
  obtain ⟨hl, e134, e234, -, hS3, hb2, hR124⟩ := efDatum_spec hR h0 hz
  set v := efDatum R z with hv_def
  have wp := const_mul_slope_eq_of_genericAgree (multiAffine_evalP hR) hG v hl 1 2
  change evalP R (update (v.faceUpper₂ (evalP R)) 7 0) * slope _ (v.faceUpper₃ (evalP R)) =
      evalP R (update (v.faceUpper₃ (evalP R)) 7 0) * slope _ (v.faceUpper₂ (evalP R)) at wp
  rw [← eval_constPoly, ← eval_constPoly, ← eval_slopePoly, ← eval_slopePoly] at wp
  have hx : v.x₁₂ = v.x₁₃ := by simp [v, efDatum, initialOfCoords, efPt]
  obtain ⟨s0, c0⟩ := zero_notMem_vars_ef h0 r
  obtain ⟨s3, s5, s7⟩ := notMem_vars_efS (R := R) r
  obtain ⟨c3, c5, c7⟩ := notMem_vars_efC (R := R) r
  have eS := eval_U₂_eq_U₃ s0 s3 s5 s7 (evalP R) v hx
  have eC := eval_U₂_eq_U₃ c0 c3 c5 c7 (evalP R) v hx
  set U2 := v.faceUpper₂ (evalP R) with hU2_def
  set U3 := v.faceUpper₃ (evalP R) with hU3_def
  have hU3 : update U3 5 (U3 6) = U3 := by
    rw [update_eq_self_iff]
    simp [U3, Initial.faceUpper₃, face, e134, e234]
  have dg : ∀ P : MvPolynomial (Fin 8) K, eval U3 (diag₆₅ P) = eval U3 P := fun P ↦ by
    rw [eval_diag₆₅, hU3]
  have E1 := congrArg (MvPolynomial.eval U3) (diag_wedge_efS hR r)
  rw [← diag₆₅_diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3), hD56, map_zero,
    mul_zero, map_zero] at E1
  simp only [map_sub, map_mul, dg] at E1
  have E3 := congrArg (MvPolynomial.eval U2) (efB_eq hR hD56 r)
  simp only [efB, map_sub, map_mul, eval_X] at E3
  rw [eS, eC] at E3
  have key : eval U3 (slopePoly R) *
      (eval U3 (efS R r) * eval U2 (constPoly R) - eval U3 (efC R r) * eval U2 (slopePoly R)) =
        0 := by
    linear_combination eval U3 (efS R r) * wp - eval U2 (slopePoly R) * E1
  rw [(mul_eq_zero.mp key).resolve_left hS3] at E3
  have hx' : U2 5 = U2 6 :=
    sub_eq_zero.mp ((mul_eq_zero.mp E3.symm).resolve_right hb2)
  have h124 : v.x₁₂₄ (evalP R) = z 11 := by
    rw [← e234]; exact hx'
  have hs : slope (evalP R) v.faceLower₁₂₄ ≠ 0 := hl 1
  apply hR124
  exact (solve_spec (multiAffine_evalP hR) _ hs (z 11)).mpr h124.symm

/-- **The support `{1, …, 7}` carries no generically agreeing member**: over an infinite field,
an irreducible multi-affine `R` with `vars R = {1, …, 7}` fails generic agreement. Scope: the
support class `{1, …, 7}` only; the principal strata, N2, O2 and BHCC stay open.
Project-local. -/
theorem not_genericAgree_vars_one_to_seven [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = {1, 2, 3, 4, 5, 6, 7}) : ¬ GenericAgree (evalP R) := by
  intro hG
  by_cases hD : diag₄₅ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0
  · obtain ⟨⟨r, -, hm⟩, hδ⟩ := deDelta_ne_zero_of_genericAgree hirr hR hv hG
    exact hδ r hm (by rw [deDelta_eq_aeval_diag₄₅ hR, hD, map_zero])
  · exact not_genericAgree_of_diag₄₅_D₃_ne_zero hirr hR hv hD hG

/-- **Support theorem**: over an infinite field, an irreducible multi-affine `R` with generic
agreement has a principal support. Scope: the support only; the principal strata are not
classified, and N2, O2 and BHCC stay open. Project-local. -/
theorem vars_eq_principalSupport_of_genericAgree [Infinite K] (hirr : Irreducible R)
    (hR : PolyMA R) (hG : GenericAgree (evalP R)) : ∃ u, R.vars = principalSupport u :=
  (vars_eq_principalSupport_or_seven hirr hR hG).resolve_right fun hv ↦
    not_genericAgree_vars_one_to_seven hirr hR hv hG

end Exclusion

end IntegrableSystems.CubeType
