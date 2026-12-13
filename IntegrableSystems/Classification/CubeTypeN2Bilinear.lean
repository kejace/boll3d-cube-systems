module

public import IntegrableSystems.Classification.CubeTypeN2Residual
public import IntegrableSystems.Classification.CubeTypeTwistCharacters

/-!
# N2 support `{1, …, 7}`: top slopes in slots 2 and 5

Blueprint chapter `Classification_CubeTypeN2Bilinear`.

* `n2Bilinear`, `n2BilinearPacket`, `n2Bilinear_packet`, `not_genericAgree_n2Bilinear`: the
  translated family `(κ₁ + κ₂ Y₂) Y₅ Y₇ - ℓ B₀(Y)` (`Yᵢ = Xᵢ + p`) and an explicit regular
  packet on which it disagrees.
* `diag₄₅_ne_zero_of_vars_sub_two_five`, `diag₅₆_of_vars_sub_two_five`,
  `eq_ddForm_of_diag_two_five`: the normal form `ddForm A H U V` for a top slope in `X₂, X₅`.
* `rename_rho_ddForm`, `vars_rename_rho_normal`: `ρ = Symmetry.gen 2` on the normal form.
* `coeffs_eq_zero_of_quadratic_off`, `ddForm_two_five_rigid`: `Δ = 0` on the normal form
  forces the translated family up to the parameter `μ` (one-sided rigidity).
* `not_genericAgree_vars_full_of_slope_vars_subset_two_five`: the exclusion.

Scope: exclusion over infinite fields for irreducible multi-affine `R` with support
`{1, …, 7}` and top slope in `X₂, X₅` only; slopes involving `X₁, X₃, X₄, X₆` stay open. Not
an N2 classification, not O2, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial

/-! ## Project-local Mathlib supplement — the translated bilinear family -/

noncomputable section Family

variable {K : Type*} [Field K]

/-- The **translated family** `(κ₁ + κ₂ Y₂) Y₅ Y₇ - ℓ (Y₁Y₆(Y₄-Y₅) + Y₂Y₅(Y₆-Y₄) + Y₃Y₄(Y₅-Y₆))`
with `Yᵢ = Xᵢ + p`: the residual of the coincidence argument for a top slope in `X₂, X₅`. -/
def n2Bilinear (κ₁ κ₂ ℓ p : K) : MvPolynomial (Fin 8) K :=
  (C κ₁ + C κ₂ * (X 2 + C p)) * (X 5 + C p) * (X 7 + C p) -
    C ℓ * ((X 1 + C p) * (X 6 + C p) * ((X 4 + C p) - (X 5 + C p)) +
      (X 2 + C p) * (X 5 + C p) * ((X 6 + C p) - (X 4 + C p)) +
      (X 3 + C p) * (X 4 + C p) * ((X 5 + C p) - (X 6 + C p)))

/-- The **packet** `(0, r+1, r, r, r, 0, h, sh, h, h, sh) - p` (every entry shifted by `-p`). -/
def n2BilinearPacket (r h s p : K) : Initial K :=
  ⟨-p, r + 1 - p, r - p, r - p, r - p, -p, h - p, s * h - p, h - p, h - p, s * h - p⟩

private theorem n2B_eval (κ₁ κ₂ ℓ p a b c d e f g y : K) :
    evalP (n2Bilinear κ₁ κ₂ ℓ p) (update (face a b c d e f g) 7 y) =
      (κ₁ + κ₂ * (c + p)) * (f + p) * (y + p) -
        ℓ * ((b + p) * (g + p) * ((e + p) - (f + p)) + (c + p) * (f + p) * ((g + p) - (e + p)) +
          (d + p) * (e + p) * ((f + p) - (g + p))) := by
  simp [evalP, n2Bilinear, face]

private theorem n2B_slope (κ₁ κ₂ ℓ p a b c d e f g : K) :
    slope (evalP (n2Bilinear κ₁ κ₂ ℓ p)) (face a b c d e f g) =
      (κ₁ + κ₂ * (c + p)) * (f + p) := by
  rw [slope, n2B_eval, n2B_eval]
  ring

private theorem n2B_solve (κ₁ κ₂ ℓ p a b c d e f g : K) :
    solve (evalP (n2Bilinear κ₁ κ₂ ℓ p)) (face a b c d e f g) =
      (ℓ * ((b + p) * (g + p) * ((e + p) - (f + p)) + (c + p) * (f + p) * ((g + p) - (e + p)) +
          (d + p) * (e + p) * ((f + p) - (g + p))) - (κ₁ + κ₂ * (c + p)) * (f + p) * p) /
        ((κ₁ + κ₂ * (c + p)) * (f + p)) := by
  rw [solve, n2B_slope, n2B_eval]
  congr 1
  ring

/-- The translated family is multi-affine. -/
theorem multiAffine_n2Bilinear (κ₁ κ₂ ℓ p : K) : MultiAffine (evalP (n2Bilinear κ₁ κ₂ ℓ p)) := by
  intro f i y
  fin_cases i <;> simp [evalP, n2Bilinear] <;> ring

/-- **The packet is regular and disagrees**: with `q y = κ₁ + κ₂ y`, if `ℓ ≠ 0`, `q r ≠ 0`,
`h ≠ 0`, `q h ≠ 0`, `s ≠ 0`, `s ≠ 1`, then `n2BilinearPacket r h s p` is eight-slope regular
for `n2Bilinear κ₁ κ₂ ℓ p`, `top₂ = -p`, `top₃ = ℓ² h² (1 - s) / (q r · q h) - p`, and the
packet does not agree. -/
theorem n2Bilinear_packet {κ₁ κ₂ ℓ r h s : K} (p : K) (hℓ : ℓ ≠ 0) (hr : κ₁ + κ₂ * r ≠ 0)
    (hh : h ≠ 0) (hqh : κ₁ + κ₂ * h ≠ 0) (hs : s ≠ 0) (hs1 : s ≠ 1) :
    (n2BilinearPacket r h s p).EightSlopeRegular (evalP (n2Bilinear κ₁ κ₂ ℓ p)) ∧
      (n2BilinearPacket r h s p).top₂ (evalP (n2Bilinear κ₁ κ₂ ℓ p)) = -p ∧
      (n2BilinearPacket r h s p).top₃ (evalP (n2Bilinear κ₁ κ₂ ℓ p)) =
        ℓ ^ 2 * h ^ 2 * (1 - s) / ((κ₁ + κ₂ * r) * (κ₁ + κ₂ * h)) - p ∧
      ¬ (n2BilinearPacket r h s p).Agree (evalP (n2Bilinear κ₁ κ₂ ℓ p)) := by
  set Q := evalP (n2Bilinear κ₁ κ₂ ℓ p) with hQ
  set v := n2BilinearPacket r h s p with hv
  obtain ⟨qr, hqr⟩ : ∃ qr, κ₁ + κ₂ * r = qr := ⟨_, rfl⟩
  obtain ⟨qh, hqh'⟩ : ∃ qh, κ₁ + κ₂ * h = qh := ⟨_, rfl⟩
  rw [hqr] at hr ⊢
  rw [hqh'] at hqh ⊢
  set L := ℓ * h / qr with hL
  have hL0 : L ≠ 0 := div_ne_zero (mul_ne_zero hℓ hh) hr
  have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have x123 : v.x₁₂₃ Q = -L - p := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, hv, n2BilinearPacket, hQ, n2B_solve,
      sub_add_cancel, neg_add_cancel, hL, hqr]
    field_simp
    ring
  have x124 : v.x₁₂₄ Q = -L - p := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, hv, n2BilinearPacket, hQ, n2B_solve,
      sub_add_cancel, neg_add_cancel, hL, hqr]
    field_simp
    ring
  have x134 : v.x₁₃₄ Q = L * (1 - s) - p := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, hv, n2BilinearPacket, hQ, n2B_solve,
      sub_add_cancel, hL, hqr]
    field_simp
    ring
  have x234 : v.x₂₃₄ Q = -p := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, hv, n2BilinearPacket, hQ, n2B_solve,
      sub_add_cancel, hqr]
    field_simp
    ring
  have t2 : v.top₂ Q = -p := by
    simp only [Initial.top₂, Initial.faceUpper₂, x123, x124, x234]
    simp only [hv, n2BilinearPacket, hQ, n2B_solve, sub_add_cancel, neg_add_cancel, hqh']
    field_simp
    ring
  have t3 : v.top₃ Q = ℓ ^ 2 * h ^ 2 * (1 - s) / (qr * qh) - p := by
    simp only [Initial.top₃, Initial.faceUpper₃, x123, x134, x234]
    simp only [hv, n2BilinearPacket, hQ, n2B_solve, sub_add_cancel, neg_add_cancel, hL, hqh']
    field_simp
    ring
  refine ⟨?_, t2, t3, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, x123, x124, x134, x234]
    simp only [Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, hv, n2BilinearPacket, hQ, n2B_slope, sub_add_cancel, hqr, hqh']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hr, hh, hqh, hs, hL0, hs']
  · rintro ⟨e1, e2, -⟩
    have e : v.top₂ Q = v.top₃ Q := e1.symm.trans e2
    rw [t2, t3] at e
    have : ℓ ^ 2 * h ^ 2 * (1 - s) / (qr * qh) = 0 := by
      linear_combination -e
    simp [hℓ, hh, hs', hr, hqh] at this

/-- **The family fails generic agreement**: over an infinite field, for `ℓ ≠ 0` and
`(κ₁, κ₂) ≠ (0, 0)`, `¬ GenericAgree (evalP (n2Bilinear κ₁ κ₂ ℓ p))` for every `p`. -/
theorem not_genericAgree_n2Bilinear [Infinite K] {κ₁ κ₂ ℓ : K} (p : K) (hℓ : ℓ ≠ 0)
    (hκ : κ₁ ≠ 0 ∨ κ₂ ≠ 0) : ¬ GenericAgree (evalP (n2Bilinear κ₁ κ₂ ℓ p)) := by
  classical
  obtain ⟨h, hh⟩ := Infinite.exists_notMem_finset ({0, -κ₁ / κ₂} : Finset K)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh hs
  have hqh : κ₁ + κ₂ * h ≠ 0 := by
    intro e
    by_cases h2 : κ₂ = 0
    · rw [h2, zero_mul, add_zero] at e
      exact hκ.elim (· e) (· h2)
    · exact hh.2 (by field_simp; linear_combination e)
  obtain ⟨hreg, -, -, hne⟩ := n2Bilinear_packet p hℓ hqh hh.1 hqh hs.1 hs.2
  exact not_genericAgree_of_regular_disagree (multiAffine_n2Bilinear κ₁ κ₂ ℓ p) _ hreg hne

end Family

/-! ## Project-local Mathlib supplement — the normal form for a top slope in slots 2 and 5 -/

noncomputable section NormalForm25

variable {K : Type*} [Field K]

private theorem notMem_add' {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p + q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMem_sub' {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p - q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMem_mul' {σ : Type*} {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
  · exact hp h'
  · exact hq h'

private theorem notMem_X' {σ : Type*} {k j : σ} (h : k ≠ j) :
    k ∉ (X j : MvPolynomial σ K).vars := by
  classical
  rw [vars_X]
  simpa using h

private theorem notMem_splitB₀' {Q : MvPolynomial (Fin 8) K} {t w : Fin 8}
    (hw : w = t ∨ w = 7 ∨ w ∉ Q.vars) : w ∉ (splitB₀ Q t).vars := fun h ↦ by
  have := (vars_split_subset (R := Q) (t := t)).2.2.1 h
  simp only [Finset.mem_erase] at this
  rcases hw with rfl | rfl | hw
  · exact this.2.1 rfl
  · exact this.1 rfl
  · exact hw this.2.2

private theorem notMem_splitB₁' {Q : MvPolynomial (Fin 8) K} {t w : Fin 8}
    (hw : w = t ∨ w = 7 ∨ w ∉ Q.vars) : w ∉ (splitB₁ Q t).vars := fun h ↦ by
  have := (vars_split_subset (R := Q) (t := t)).2.2.2 h
  simp only [Finset.mem_erase] at this
  rcases hw with rfl | rfl | hw
  · exact this.2.1 rfl
  · exact this.1 rfl
  · exact hw this.2.2

private theorem mem_splitB₀' {Q : MvPolynomial (Fin 8) K} {t v : Fin 8}
    (h : v ∈ (splitB₀ Q t).vars) : v ≠ t ∧ v ≠ 7 ∧ v ∈ Q.vars := by
  have := (vars_split_subset (R := Q) (t := t)).2.2.1 h
  simp only [Finset.mem_erase] at this
  exact ⟨this.2.1, this.1, this.2.2⟩

private theorem mem_splitB₁' {Q : MvPolynomial (Fin 8) K} {t v : Fin 8}
    (h : v ∈ (splitB₁ Q t).vars) : v ≠ t ∧ v ≠ 7 ∧ v ∈ Q.vars := by
  have := (vars_split_subset (R := Q) (t := t)).2.2.2 h
  simp only [Finset.mem_erase] at this
  exact ⟨this.2.1, this.1, this.2.2⟩

/-- **`diag₄₅` keeps a nonzero slope in slots 2, 5 nonzero** (over an infinite field). -/
theorem diag₄₅_ne_zero_of_vars_sub_two_five [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : A.vars ⊆ {2, 5}) (hA0 : A ≠ 0) : diag₄₅ A ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hA0
  intro h
  have e := congrArg (MvPolynomial.eval (update y 4 (y 5))) h
  rw [eval_diag₄₅, map_zero] at e
  apply hy
  rw [← e]
  refine evalP_congr_vars (P := A) fun v hv ↦ ?_
  rcases Finset.mem_insert.mp (hA hv) with rfl | hv
  · simp
  · rw [Finset.mem_singleton] at hv
    subst hv
    simp

/-- `diag₅₆` fixes a polynomial in `X₂, X₅` only. -/
theorem diag₅₆_of_vars_sub_two_five [Infinite K] {A : MvPolynomial (Fin 8) K}
    (hA : A.vars ⊆ {2, 5}) : diag₅₆ A = A :=
  diag₅₆_of_notMem fun h ↦ by simpa using hA h

/-- **Normal form for a top slope in slots 2 and 5**: over an infinite field, a multi-affine
`R` with `0 ∉ vars R`, top slope `A = slopePoly R ≠ 0` in `X₂, X₅` only, `diag₄₅ D₁ = 0` and
`diag₅₆ D₃ = 0` is `ddForm A H U V` with multi-affine `H, U, V`, `vars H ⊆ {2,4,5,6}`,
`vars U ⊆ {2,6}`, `vars V ⊆ {2,4}`. -/
theorem eq_ddForm_of_diag_two_five [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h0 : (0 : Fin 8) ∉ R.vars) (hA : (slopePoly R).vars ⊆ {2, 5}) (hA0 : slopePoly R ≠ 0)
    (h1 : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0)
    (h3 : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0) :
    ∃ H U V : MvPolynomial (Fin 8) K, PolyMA H ∧ PolyMA U ∧ PolyMA V ∧
      H.vars ⊆ {2, 4, 5, 6} ∧ U.vars ⊆ {2, 6} ∧ V.vars ⊆ {2, 4} ∧
      R = ddForm (slopePoly R) H U V := by
  have nA : ∀ v : Fin 8, v ≠ 2 → v ≠ 5 → v ∉ (slopePoly R).vars := fun v hv hv' h ↦ by
    rcases Finset.mem_insert.mp (hA h) with h | h
    · exact hv h
    · exact hv' (Finset.mem_singleton.mp h)
  obtain ⟨a01, a11⟩ := splitA_eq_of_slope hR (t := 1) (by decide)
    (nA 1 (by decide) (by decide))
  obtain ⟨a03, a13⟩ := splitA_eq_of_slope hR (t := 3) (by decide)
    (nA 3 (by decide) (by decide))
  set P1 := splitB₁ R 1 with hP1
  set P3 := splitB₁ R 3 with hP3
  set P0 := splitB₀ R 1 with hP0
  have hd1 : diag₄₅ P1 = 0 := by
    rw [a01, a11, zero_mul, sub_zero, map_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (diag₄₅_ne_zero_of_vars_sub_two_five hA hA0)
  have hd3 : diag₅₆ P3 = 0 := by
    rw [a03, a13, zero_mul, sub_zero, map_mul, diag₅₆_of_vars_sub_two_five hA] at h3
    exact (mul_eq_zero.mp h3).resolve_left hA0
  have m1 : PolyMA P1 := polyMA_splitB₁ R 1
  have m3 : PolyMA P3 := polyMA_splitB₁ R 3
  have n71 : (7 : Fin 8) ∉ P1.vars := notMem_splitB₁' (Or.inr (Or.inl rfl))
  have n73 : (7 : Fin 8) ∉ P3.vars := notMem_splitB₁' (Or.inr (Or.inl rfl))
  obtain ⟨k1, k1'⟩ := eq_mul_of_diag₄₅_eq_zero m1 n71 hd1
  obtain ⟨k3, k3'⟩ := eq_mul_of_diag₅₆_eq_zero m3 n73 hd3
  set e1 := splitB₁ P1 5 with he1
  set g := splitB₁ P3 6 with hg
  set a := splitB₀ P0 3 with ha
  set b := splitB₁ P0 3 with hb
  set c := splitB₀ P1 3 with hc
  set d := splitB₁ P1 3 with hd
  set f0 := splitB₀ e1 3 with hf0
  set f1 := splitB₁ e1 3 with hf1
  set g0 := splitB₀ g 1 with hg0
  set g1 := splitB₁ g 1 with hg1
  have eP0 : P0 = a + b * X 3 :=
    eq_splitB (polyMA_splitB₀ R 1) (notMem_splitB₀' (Or.inr (Or.inl rfl))) (by decide)
  have eP1 : P1 = c + d * X 3 := eq_splitB m1 n71 (by decide)
  have ee1 : e1 = f0 + f1 * X 3 :=
    eq_splitB (polyMA_splitB₁ P1 5) (notMem_splitB₁' (Or.inr (Or.inl rfl))) (by decide)
  have eg : g = g0 + g1 * X 1 :=
    eq_splitB (polyMA_splitB₁ P3 6) (notMem_splitB₁' (Or.inr (Or.inl rfl))) (by decide)
  have c1 : constPoly R = P0 + P1 * X 1 := constPoly_eq_split hR (by decide)
  have c3 : constPoly R = splitB₀ R 3 + P3 * X 3 := constPoly_eq_split hR (by decide)
  have x3 : ∀ j : Fin 8, j ≠ 3 → (3 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMem_X' (Ne.symm hj)
  have na : (3 : Fin 8) ∉ a.vars := notMem_splitB₀' (Or.inl rfl)
  have nb : (3 : Fin 8) ∉ b.vars := notMem_splitB₁' (Or.inl rfl)
  have nc : (3 : Fin 8) ∉ c.vars := notMem_splitB₀' (Or.inl rfl)
  have nd : (3 : Fin 8) ∉ d.vars := notMem_splitB₁' (Or.inl rfl)
  have u3 := eq_of_add_mul_X_eq (k := (3 : Fin 8)) (p₀ := a + c * X 1) (p₁ := b + d * X 1)
    (q₀ := splitB₀ R 3) (q₁ := P3) (notMem_add' na (notMem_mul' nc (x3 1 (by decide))))
    (notMem_add' nb (notMem_mul' nd (x3 1 (by decide)))) (notMem_splitB₀' (Or.inl rfl))
    (notMem_splitB₁' (Or.inl rfl)) (by rw [← c3, c1, eP0, eP1]; ring)
  have nX54 : (3 : Fin 8) ∉ (X 5 - X 4 : MvPolynomial (Fin 8) K).vars :=
    notMem_sub' (x3 5 (by decide)) (x3 4 (by decide))
  have u1 := eq_of_add_mul_X_eq (k := (3 : Fin 8)) (p₀ := (X 5 - X 4) * f0)
    (p₁ := (X 5 - X 4) * f1) (q₀ := c) (q₁ := d)
    (notMem_mul' nX54 (notMem_splitB₀' (Or.inl rfl)))
    (notMem_mul' nX54 (notMem_splitB₁' (Or.inl rfl))) nc nd (by rw [← eP1, k1, ee1]; ring)
  have x1 : ∀ j : Fin 8, j ≠ 1 → (1 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMem_X' (Ne.symm hj)
  have nX65 : (1 : Fin 8) ∉ (X 6 - X 5 : MvPolynomial (Fin 8) K).vars :=
    notMem_sub' (x1 6 (by decide)) (x1 5 (by decide))
  have nb1 : (1 : Fin 8) ∉ b.vars := notMem_splitB₁' (Or.inr (Or.inr fun h ↦
    (mem_splitB₀' h).1 rfl))
  have nd1 : (1 : Fin 8) ∉ d.vars := notMem_splitB₁' (Or.inr (Or.inr fun h ↦
    (mem_splitB₁' h).1 rfl))
  have u3' := eq_of_add_mul_X_eq (k := (1 : Fin 8)) (p₀ := (X 6 - X 5) * g0)
    (p₁ := (X 6 - X 5) * g1) (q₀ := b) (q₁ := d)
    (notMem_mul' nX65 (notMem_splitB₀' (Or.inl rfl)))
    (notMem_mul' nX65 (notMem_splitB₁' (Or.inl rfl))) nb1 nd1 (by rw [u3.2, k3, eg]; ring)
  have x5 : ∀ j : Fin 8, j ≠ 5 → (5 : Fin 8) ∉ (X j : MvPolynomial (Fin 8) K).vars :=
    fun j hj ↦ notMem_X' (Ne.symm hj)
  have nf1 : (5 : Fin 8) ∉ f1.vars := notMem_splitB₁' (Or.inr (Or.inr fun h ↦
    (mem_splitB₁' h).1 rfl))
  have ng1 : (5 : Fin 8) ∉ g1.vars := notMem_splitB₁' (Or.inr (Or.inr k3'))
  have u5 := eq_of_add_mul_X_eq (k := (5 : Fin 8)) (p₀ := -(X 4 * f1)) (p₁ := f1)
    (q₀ := X 6 * g1) (q₁ := -g1) (fun h ↦ by
      rw [vars_neg] at h; exact notMem_mul' (x5 4 (by decide)) nf1 h) nf1
    (notMem_mul' (x5 6 (by decide)) ng1) (fun h ↦ by rw [vars_neg] at h; exact ng1 h)
    (by linear_combination u1.2 - u3'.2)
  have hg10 : g1 = 0 := by
    have e : (X 4 - X 6 : MvPolynomial (Fin 8) K) * g1 = 0 := by
      linear_combination u5.1 + X 4 * u5.2
    refine (mul_eq_zero.mp e).resolve_left ?_
    exact sub_ne_zero.mpr ((X_injective (σ := Fin 8) (R := K)).ne (by decide))
  have hd0 : d = 0 := by rw [← u3'.2, hg10, mul_zero]
  refine ⟨-a, f0, g0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [degreeOf_neg]; exact polyMA_splitB₀ P0 3 v
  · exact polyMA_splitB₀ e1 3
  · exact polyMA_splitB₀ g 1
  · intro v hv
    rw [vars_neg] at hv
    obtain ⟨v3, v7, hv⟩ := mem_splitB₀' hv
    obtain ⟨v1, -, hv⟩ := mem_splitB₀' hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 7 →
      w ∈ ({2, 4, 5, 6} : Finset (Fin 8))) v v0 v1 v3 v7
  · intro v hv
    obtain ⟨v3, v7, hv⟩ := mem_splitB₀' hv
    have v4 : v ≠ 4 := fun h ↦ k1' (h ▸ hv)
    obtain ⟨v5, -, hv⟩ := mem_splitB₁' hv
    obtain ⟨v1, -, hv⟩ := mem_splitB₁' hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 4 → w ≠ 5 → w ≠ 7 →
      w ∈ ({2, 6} : Finset (Fin 8))) v v0 v1 v3 v4 v5 v7
  · intro v hv
    obtain ⟨v1, v7, hv⟩ := mem_splitB₀' hv
    have v5 : v ≠ 5 := fun h ↦ k3' (h ▸ hv)
    obtain ⟨v6, -, hv⟩ := mem_splitB₁' hv
    obtain ⟨v3, -, hv⟩ := mem_splitB₁' hv
    have v0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    exact (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 5 → w ≠ 6 → w ≠ 7 →
      w ∈ ({2, 4} : Finset (Fin 8))) v v0 v1 v3 v5 v6 v7
  · conv_lhs => rw [eq_slopePoly_constPoly hR, c1, eP0, eP1, hd0, ← u1.1, ← u3'.1]
    rw [ddForm]
    ring

/-- **`ρ` on the normal form**: for `vars A ⊆ {2, 5}` and `ρ = Symmetry.gen 2`,
`rename ρ (ddForm A H U V) = ddForm A (rename ρ H) (-rename ρ V) (-rename ρ U)`. -/
theorem rename_rho_ddForm [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : A.vars ⊆ {2, 5})
    (H U V : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (ddForm A H U V) =
      ddForm A (rename (Symmetry.gen 2) H) (-rename (Symmetry.gen 2) V)
        (-rename (Symmetry.gen 2) U) := by
  have hρA : rename (Symmetry.gen 2) A = A := by
    apply MvPolynomial.funext
    intro x
    rw [eval_rename]
    refine evalP_congr_vars (P := A) fun v hv ↦ ?_
    rcases Finset.mem_insert.mp (hA hv) with rfl | hv
    · rfl
    · rw [Finset.mem_singleton] at hv
      subst hv
      rfl
  have g1 : (Symmetry.gen 2) 1 = 3 := rfl
  have g3 : (Symmetry.gen 2) 3 = 1 := rfl
  have g4 : (Symmetry.gen 2) 4 = 6 := rfl
  have g5 : (Symmetry.gen 2) 5 = 5 := rfl
  have g6 : (Symmetry.gen 2) 6 = 4 := rfl
  have g7 : (Symmetry.gen 2) 7 = 7 := rfl
  simp only [ddForm, map_sub, map_add, map_mul, rename_X, hρA, g1, g3, g4, g5, g6, g7]
  ring

/-- **Supports under `ρ`**: `ρ` maps the normal-form supports `{2,4,5,6}`, `{2,6}`, `{2,4}`
to `{2,4,5,6}`, `{2,4}`, `{2,6}`, and preserves multi-affinity. -/
theorem vars_rename_rho_normal {P : MvPolynomial (Fin 8) K} :
    (P.vars ⊆ {2, 4, 5, 6} → (rename (Symmetry.gen 2) P).vars ⊆ {2, 4, 5, 6}) ∧
      (P.vars ⊆ {2, 6} → (rename (Symmetry.gen 2) P).vars ⊆ {2, 4}) ∧
      (P.vars ⊆ {2, 4} → (rename (Symmetry.gen 2) P).vars ⊆ {2, 6}) ∧
      (PolyMA P → PolyMA (rename (Symmetry.gen 2) P)) := by
  classical
  have key : ∀ S T : Finset (Fin 8), (∀ v ∈ S, (Symmetry.gen 2) v ∈ T) →
      P.vars ⊆ S → (rename (Symmetry.gen 2) P).vars ⊆ T := by
    intro S T hST hP v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (vars_rename _ P hv)
    exact hST i (hP hi)
  refine ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), fun hP v ↦ ?_⟩
  have hi : Injective (Symmetry.gen 2) := (Symmetry.gen 2).injective
  have hρρ : (Symmetry.gen 2) ((Symmetry.gen 2) v) = v := Symmetry.genFun_genFun 2 v
  rw [← hρρ, degreeOf_rename_of_injective hi]
  exact hP _

end NormalForm25

/-! ## Project-local Mathlib supplement — coefficients off a finite set -/

section QuadOff

variable {K : Type*} [Field K]

/-- **Quadratic coefficients off a finite set**: over an infinite field, a scalar quadratic
vanishing outside a finite set has zero coefficients. -/
theorem coeffs_eq_zero_of_quadratic_off [Infinite K] (S : Finset K) {c₀ c₁ c₂ : K}
    (h : ∀ t ∉ S, c₀ + c₁ * t + c₂ * t ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  classical
  obtain ⟨t1, h1⟩ := Infinite.exists_notMem_finset S
  obtain ⟨t2, h2⟩ := Infinite.exists_notMem_finset (insert t1 S)
  obtain ⟨t3, h3⟩ := Infinite.exists_notMem_finset (insert t2 (insert t1 S))
  simp only [Finset.mem_insert, not_or] at h2 h3
  have e1 := h t1 h1
  have e2 := h t2 h2.2
  have e3 := h t3 h3.2.2
  have d12 : t1 - t2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2.1)
  have d13 : t1 - t3 ≠ 0 := sub_ne_zero.mpr (Ne.symm h3.2.1)
  have d23 : t2 - t3 ≠ 0 := sub_ne_zero.mpr (Ne.symm h3.1)
  have f12 : (t1 - t2) * (c₁ + c₂ * (t1 + t2)) = 0 := by linear_combination e1 - e2
  have f13 : (t1 - t3) * (c₁ + c₂ * (t1 + t3)) = 0 := by linear_combination e1 - e3
  have g12 := (mul_eq_zero.mp f12).resolve_left d12
  have g13 := (mul_eq_zero.mp f13).resolve_left d13
  have hc2 : c₂ = 0 := by
    have : (t2 - t3) * c₂ = 0 := by linear_combination g12 - g13
    exact (mul_eq_zero.mp this).resolve_left d23
  have hc1 : c₁ = 0 := by linear_combination g12 - (t1 + t2) * hc2
  exact ⟨by linear_combination e1 - t1 * hc1 - t1 ^ 2 * hc2, hc1, hc2⟩

private theorem affine_mul_eq_zero [Infinite K] {x0 x1 y0 y1 : K} (hy : y0 ≠ 0 ∨ y1 ≠ 0)
    (h : ∀ t : K, (x0 + x1 * t) * (y0 + y1 * t) = 0) : x0 = 0 ∧ x1 = 0 := by
  obtain ⟨h0, h1, h2⟩ := coeffs_eq_zero_of_forall_quadratic (c₀ := x0 * y0)
    (c₁ := x0 * y1 + x1 * y0) (c₂ := x1 * y1) fun t ↦ by linear_combination h t
  rcases hy with hy | hy
  · have hx0 : x0 = 0 := (mul_eq_zero.mp h0).resolve_right hy
    refine ⟨hx0, ?_⟩
    have : x1 * y0 = 0 := by linear_combination h1 - y1 * hx0
    exact (mul_eq_zero.mp this).resolve_right hy
  · have hx1 : x1 = 0 := (mul_eq_zero.mp h2).resolve_right hy
    refine ⟨?_, hx1⟩
    have : x0 * y1 = 0 := by linear_combination h1 - y0 * hx1
    exact (mul_eq_zero.mp this).resolve_right hy

private theorem affine_eq_zero [Infinite K] {x0 x1 : K} (h : ∀ t : K, x0 + x1 * t = 0) :
    x0 = 0 ∧ x1 = 0 :=
  affine_mul_eq_zero (y0 := 1) (y1 := 0) (Or.inl one_ne_zero) fun t ↦ by
    rw [h t, zero_mul]

private theorem affine_ne_of_notMem {x0 x1 t : K} (h : x0 ≠ 0 ∨ x1 ≠ 0)
    (ht : t ∉ ({-x0 / x1} : Finset K)) : x0 + x1 * t ≠ 0 := by
  rw [Finset.mem_singleton] at ht
  intro e
  by_cases h1 : x1 = 0
  · rw [h1, zero_mul, add_zero] at e
    exact h.elim (· e) (· h1)
  · exact ht (by field_simp; linear_combination e)

private theorem exists_affine_ne [Infinite K] {x0 x1 y0 y1 : K} (hx : x0 ≠ 0 ∨ x1 ≠ 0)
    (hy : y0 ≠ 0 ∨ y1 ≠ 0) : ∃ t, x0 + x1 * t ≠ 0 ∧ y0 + y1 * t ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({-x0 / x1, -y0 / y1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  exact ⟨t, affine_ne_of_notMem hx (by simpa using ht.1),
    affine_ne_of_notMem hy (by simpa using ht.2)⟩

private theorem pair_ne_of_affine_ne {x0 x1 t : K} (h : x0 + x1 * t ≠ 0) : x0 ≠ 0 ∨ x1 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  apply h
  rw [hc.1, hc.2]
  ring

end QuadOff

/-! ## Project-local Mathlib supplement — coefficient data of the rigidity argument -/

section RigidData

/-- Coefficient data: `A₀ = α0 + α1 y`, `A₁ = γ + δ y`, `U = u0 + u1 X₆`, `V = v0 + v1 X₄`,
`∂₆H = q00 + q10 X₄ + q01 X₅ + q11 X₄X₅`, `H|_{X₆ = 0} = h00 + h10 X₄ + h01 X₅ + h11 X₄X₅`,
each coefficient `w = w·0 + w·1 y` affine in `y = X₂`. -/
structure RD (S : Type*) where
  α0 : S
  α1 : S
  γ : S
  δ : S
  u00 : S
  u01 : S
  u10 : S
  u11 : S
  v00 : S
  v01 : S
  v10 : S
  v11 : S
  q000 : S
  q001 : S
  q100 : S
  q101 : S
  q010 : S
  q011 : S
  q110 : S
  q111 : S
  h000 : S
  h001 : S
  h100 : S
  h101 : S
  h010 : S
  h011 : S
  h110 : S
  h111 : S

namespace RD

variable {S : Type*} [CommRing S] (c : RD S)

def A0 (y : S) : S := c.α0 + c.α1 * y
def A1 (y : S) : S := c.γ + c.δ * y
def A (y z : S) : S := c.A0 y + c.A1 y * z
def u0 (y : S) : S := c.u00 + c.u01 * y
def u1 (y : S) : S := c.u10 + c.u11 * y
def U (y f : S) : S := c.u0 y + c.u1 y * f
def v0 (y : S) : S := c.v00 + c.v01 * y
def v1 (y : S) : S := c.v10 + c.v11 * y
def V (y x : S) : S := c.v0 y + c.v1 y * x
def q00 (y : S) : S := c.q000 + c.q001 * y
def q10 (y : S) : S := c.q100 + c.q101 * y
def q01 (y : S) : S := c.q010 + c.q011 * y
def q11 (y : S) : S := c.q110 + c.q111 * y
def h00 (y : S) : S := c.h000 + c.h001 * y
def h10 (y : S) : S := c.h100 + c.h101 * y
def h01 (y : S) : S := c.h010 + c.h011 * y
def h11 (y : S) : S := c.h110 + c.h111 * y
def H6 (y x4 x5 : S) : S := c.q00 y + c.q10 y * x4 + c.q01 y * x5 + c.q11 y * x4 * x5
def H0 (y x4 x5 : S) : S := c.h00 y + c.h10 y * x4 + c.h01 y * x5 + c.h11 y * x4 * x5
def H (y x4 x5 x6 : S) : S := c.H0 y x4 x5 + x6 * c.H6 y x4 x5
/-- The cleared lower value `N = H(b, d, y, y) + a (d - y) U(b, y)`. -/
def N (a b d y : S) : S := c.H b d y y + a * (d - y) * c.U b y
/-- The cleared slope factor `F = A₀(e) D_g + A₁(e) N₂`. -/
def F (a b d e g : S) : S := c.A0 e * c.A b g + c.A1 e * c.N a b d g
/-- The cleared bracket `E` of the coincidence determinant. -/
def E (a b d e g : S) : S :=
  c.q00 e * c.A b e * c.A b g + c.q10 e * c.N a b d e * c.A b g +
    c.q01 e * c.N a b d g * c.A b e + c.q11 e * c.N a b d e * c.N a b d g +
    d * c.u1 e * (c.N a b d e * c.A b g - c.N a b d g * c.A b e) -
    g * (c.v0 e * c.A b e * c.A b g + c.v1 e * c.N a b d e * c.A b g)

end RD

end RigidData

/-! ## Project-local Mathlib supplement — the scalar rigidity steps -/

section RigidCore

variable {K : Type*} [Field K]

namespace RD

/-- The coefficients of `E` in `a`. -/
private theorem E_coeffs [Infinite K] (c : RD K) (hE : ∀ a b d e g, c.E a b d e g = 0)
    (b d e g : K) :
    c.q00 e * c.A b e * c.A b g + c.q10 e * c.H b d e e * c.A b g +
        c.q01 e * c.H b d g g * c.A b e + c.q11 e * c.H b d e e * c.H b d g g +
        d * c.u1 e * (c.H b d e e * c.A b g - c.H b d g g * c.A b e) -
        g * (c.v0 e * c.A b e * c.A b g + c.v1 e * c.H b d e e * c.A b g) = 0 ∧
      c.q10 e * ((d - e) * c.U b e) * c.A b g + c.q01 e * ((d - g) * c.U b g) * c.A b e +
          c.q11 e * (c.H b d e e * ((d - g) * c.U b g) + c.H b d g g * ((d - e) * c.U b e)) +
          d * c.u1 e * ((d - e) * c.U b e * c.A b g - (d - g) * c.U b g * c.A b e) -
          g * c.v1 e * ((d - e) * c.U b e) * c.A b g = 0 ∧
      c.q11 e * ((d - e) * c.U b e) * ((d - g) * c.U b g) = 0 :=
  coeffs_eq_zero_of_forall_quadratic fun a ↦ by
    have := hE a b d e g
    simp only [RD.E, RD.N] at this
    linear_combination this

/-- Step 1: `q₁₁ = 0`. -/
private theorem q11_eq [Infinite K] (c : RD K) (hE : ∀ a b d e g, c.E a b d e g = 0)
    (hU : ∃ y f, c.U y f ≠ 0) : c.q110 = 0 ∧ c.q111 = 0 := by
  obtain ⟨y0, f0, h0⟩ := hU
  refine affine_mul_eq_zero (y0 := c.u0 y0) (y1 := c.u1 y0) (pair_ne_of_affine_ne (t := f0) h0)
    fun e ↦ ?_
  have h2 : ∀ d, c.q11 e * ((d - e) * c.U y0 e) * ((d - f0) * c.U y0 f0) = 0 :=
    fun d ↦ (E_coeffs c hE y0 d e f0).2.2
  have := coeffs_eq_zero_of_forall_quadratic
    (c₀ := c.q11 e * c.U y0 e * c.U y0 f0 * (e * f0))
    (c₁ := -(c.q11 e * c.U y0 e * c.U y0 f0 * (e + f0)))
    (c₂ := c.q11 e * c.U y0 e * c.U y0 f0) fun d ↦ by linear_combination h2 d
  exact (mul_eq_zero.mp this.2.2).resolve_right h0

private theorem q11_zero [Infinite K] (c : RD K) (hE : ∀ a b d e g, c.E a b d e g = 0)
    (hU : ∃ y f, c.U y f ≠ 0) (y : K) : c.q11 y = 0 := by
  obtain ⟨h0, h1⟩ := q11_eq c hE hU
  simp [RD.q11, h0, h1]

/-- Step 2: `u₁(e) (u₀(b) A₁(b) - u₁(b) A₀(b)) = 0`. -/
private theorem u1_mul_W [Infinite K] (c : RD K) (hE : ∀ a b d e g, c.E a b d e g = 0)
    (hU : ∃ y f, c.U y f ≠ 0) (b e : K) :
    c.u1 e * (c.u0 b * c.A1 b - c.u1 b * c.A0 b) = 0 := by
  have hq := q11_zero c hE hU e
  have h1 : ∀ d, _ := fun d ↦ (E_coeffs c hE b d e (e + 1)).2.1
  have := coeffs_eq_zero_of_forall_quadratic
    (c₀ := -e * c.q10 e * c.U b e * c.A b (e + 1) -
      (e + 1) * c.q01 e * c.U b (e + 1) * c.A b e + e * (e + 1) * c.v1 e * c.U b e * c.A b (e + 1))
    (c₁ := c.q10 e * c.U b e * c.A b (e + 1) + c.q01 e * c.U b (e + 1) * c.A b e +
      c.u1 e * (-e * c.U b e * c.A b (e + 1) + (e + 1) * c.U b (e + 1) * c.A b e) -
      (e + 1) * c.v1 e * c.U b e * c.A b (e + 1))
    (c₂ := c.u1 e * (c.U b e * c.A b (e + 1) - c.U b (e + 1) * c.A b e)) fun d ↦ by
      linear_combination h1 d -
        (c.H b d e e * ((d - (e + 1)) * c.U b (e + 1)) + c.H b d (e + 1) (e + 1) *
          ((d - e) * c.U b e)) * hq
  have h2 := this.2.2
  simp only [RD.U, RD.A] at h2
  linear_combination h2

/-- Step 3: `u₁ ≠ 0` (otherwise `V = 0`). -/
private theorem u1_ne [Infinite K] (c : RD K) (hE : ∀ a b d e g, c.E a b d e g = 0)
    (hA1 : c.γ ≠ 0 ∨ c.δ ≠ 0) (hU : ∃ y f, c.U y f ≠ 0) (hV : ∃ y x, c.V y x ≠ 0) :
    c.u10 ≠ 0 ∨ c.u11 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  have hu1 : ∀ y, c.u1 y = 0 := fun y ↦ by simp [RD.u1, hc.1, hc.2]
  have hq := q11_zero c hE hU
  obtain ⟨y0, f0, h0⟩ := hU
  have hu0 : c.u0 y0 ≠ 0 := by
    intro h
    apply h0
    simp only [RD.U, h, hu1]
    ring
  obtain ⟨b, hub, hab⟩ := exists_affine_ne (x0 := c.u00) (x1 := c.u01) (y0 := c.γ) (y1 := c.δ)
    (pair_ne_of_affine_ne (t := y0) hu0) hA1
  change c.u0 b ≠ 0 at hub
  change c.A1 b ≠ 0 at hab
  have key : ∀ e, c.v1 e = 0 ∧ c.q10 e = 0 ∧ c.A b e * c.q01 e = 0 := by
    intro e
    have hlin : ∀ d g, (d - e) * c.A b g * (c.q10 e - g * c.v1 e) +
        (d - g) * c.A b e * c.q01 e = 0 := by
      intro d g
      have h1 := (E_coeffs c hE b d e g).2.1
      simp only [RD.U, hu1, hq] at h1
      have : c.u0 b * ((d - e) * c.A b g * (c.q10 e - g * c.v1 e) +
          (d - g) * c.A b e * c.q01 e) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left hub
    have hg : ∀ g, c.A b g * (c.q10 e - g * c.v1 e) + c.A b e * c.q01 e = 0 := fun g ↦
      (affine_eq_zero (x0 := -e * c.A b g * (c.q10 e - g * c.v1 e) - g * c.A b e * c.q01 e)
        (x1 := c.A b g * (c.q10 e - g * c.v1 e) + c.A b e * c.q01 e)
        fun d ↦ by linear_combination hlin d g).2
    obtain ⟨h0', h1', h2'⟩ := coeffs_eq_zero_of_forall_quadratic
      (c₀ := c.A0 b * c.q10 e + c.A b e * c.q01 e)
      (c₁ := c.A1 b * c.q10 e - c.A0 b * c.v1 e) (c₂ := -(c.A1 b * c.v1 e)) fun g ↦ by
        have := hg g
        simp only [RD.A] at this ⊢
        linear_combination this
    have hv : c.v1 e = 0 := by
      have : c.A1 b * c.v1 e = 0 := by linear_combination -h2'
      exact (mul_eq_zero.mp this).resolve_left hab
    have hq10 : c.q10 e = 0 := by
      have : c.A1 b * c.q10 e = 0 := by linear_combination h1' + c.A0 b * hv
      exact (mul_eq_zero.mp this).resolve_left hab
    exact ⟨hv, hq10, by linear_combination h0' - c.A0 b * hq10⟩
  have hq01 : ∀ e, c.q01 e = 0 := by
    obtain ⟨z0, z1⟩ := affine_mul_eq_zero (x0 := c.q010) (x1 := c.q011) (y0 := c.A0 b)
      (y1 := c.A1 b) (Or.inr hab) fun e ↦ by
        have := (key e).2.2
        simp only [RD.A, RD.q01] at this ⊢
        linear_combination this
    intro e
    simp [RD.q01, z0, z1]
  have hv0 : ∀ e, c.A b e * c.v0 e = 0 := by
    intro e
    have := affine_mul_eq_zero (x0 := c.A b e * c.q00 e) (x1 := -(c.A b e * c.v0 e))
      (y0 := c.A0 b) (y1 := c.A1 b) (Or.inr hab) fun g ↦ by
        have h0 := (E_coeffs c hE b 0 e g).1
        rw [(key e).1, (key e).2.1, hq01 e, hq e, hu1 e] at h0
        simp only [RD.A] at h0 ⊢
        linear_combination h0
    linear_combination -this.2
  obtain ⟨w0, w1⟩ := affine_mul_eq_zero (x0 := c.v00) (x1 := c.v01) (y0 := c.A0 b)
    (y1 := c.A1 b) (Or.inr hab) fun e ↦ by
      have := hv0 e
      simp only [RD.A, RD.v0] at this ⊢
      linear_combination this
  obtain ⟨w2, w3⟩ := affine_eq_zero (x0 := c.v10) (x1 := c.v11) fun e ↦ (key e).1
  obtain ⟨y, x, hx⟩ := hV
  apply hx
  simp only [RD.V, RD.v0, RD.v1, w0, w1, w2, w3]
  ring

/-- Step 4: `u₀ A₁ = u₁ A₀`, `u₁ = v₁ = λ ≠ 0`, `q₁₀ = 0`, `q₀₁ = λ X₂`. -/
private theorem step4 [Infinite K] (c : RD K) (hE : ∀ a b d e g, c.E a b d e g = 0)
    (hA1 : c.γ ≠ 0 ∨ c.δ ≠ 0) (hU : ∃ y f, c.U y f ≠ 0) (hV : ∃ y x, c.V y x ≠ 0) :
    c.u11 = 0 ∧ c.v10 = c.u10 ∧ c.v11 = 0 ∧ c.q100 = 0 ∧ c.q101 = 0 ∧ c.q010 = 0 ∧
      c.q011 = c.u10 ∧ c.u10 ≠ 0 ∧ ∀ b, c.u0 b * c.A1 b - c.u1 b * c.A0 b = 0 := by
  have hu := u1_ne c hE hA1 hU hV
  obtain ⟨e0, he0, -⟩ := exists_affine_ne hu hu
  change c.u1 e0 ≠ 0 at he0
  have hW : ∀ b, c.u0 b * c.A1 b - c.u1 b * c.A0 b = 0 := fun b ↦
    (mul_eq_zero.mp (u1_mul_W c hE hU b e0)).resolve_left he0
  have hq := q11_zero c hE hU
  obtain ⟨b, hub, hab⟩ := exists_affine_ne hu hA1
  change c.u1 b ≠ 0 at hub
  change c.A1 b ≠ 0 at hab
  have hΨ : ∀ d e g, c.A b e * c.A b g * ((d - e) * (c.q10 e + d * c.u1 e - g * c.v1 e) +
      (d - g) * (c.q01 e - d * c.u1 e)) = 0 := by
    intro d e g
    have h1 := (E_coeffs c hE b d e g).2.1
    have hWb := hW b
    have hqe := hq e
    have : c.u1 b * (c.A b e * c.A b g * ((d - e) * (c.q10 e + d * c.u1 e - g * c.v1 e) +
        (d - g) * (c.q01 e - d * c.u1 e))) = 0 := by
      simp only [RD.U, RD.A] at h1 ⊢
      linear_combination c.A1 b * h1 -
        ((d - e) * (c.A0 b + c.A1 b * g) * (c.q10 e + d * c.u1 e - g * c.v1 e) +
          (d - g) * (c.A0 b + c.A1 b * e) * (c.q01 e - d * c.u1 e)) * hWb -
        c.A1 b * (c.H b d e e * ((d - g) * (c.u0 b + c.u1 b * g)) +
          c.H b d g g * ((d - e) * (c.u0 b + c.u1 b * e))) * hqe
    exact (mul_eq_zero.mp this).resolve_left hub
  have hcoef : ∀ e ∉ ({-(c.A0 b) / c.A1 b} : Finset K),
      e * c.q10 e = 0 ∧ c.u1 e - c.v1 e = 0 ∧ e * c.v1 e - c.q01 e = 0 := by
    intro e he
    have hDe : c.A b e ≠ 0 := affine_ne_of_notMem (Or.inr hab) he
    have h01 : ∀ d, (-e * c.q10 e + d * (c.q10 e - e * c.u1 e + c.q01 e) = 0) ∧
        (d * (c.u1 e - c.v1 e) + (e * c.v1 e - c.q01 e) = 0) := fun d ↦
      affine_mul_eq_zero (y0 := c.A0 b) (y1 := c.A1 b) (Or.inr hab) fun g ↦ by
        have h := hΨ d e g
        rw [mul_assoc] at h
        have h' := (mul_eq_zero.mp h).resolve_left hDe
        simp only [RD.A] at h'
        linear_combination h'
    have A := affine_eq_zero (x0 := -e * c.q10 e) (x1 := c.q10 e - e * c.u1 e + c.q01 e)
      fun d ↦ by linear_combination (h01 d).1
    have B := affine_eq_zero (x0 := e * c.v1 e - c.q01 e) (x1 := c.u1 e - c.v1 e)
      fun d ↦ by linear_combination (h01 d).2
    exact ⟨by linear_combination -A.1, B.2, B.1⟩
  have i1 := coeffs_eq_zero_of_quadratic_off _ (c₀ := 0) (c₁ := c.q100) (c₂ := c.q101)
    fun t ht ↦ by
      have := (hcoef t ht).1
      simp only [RD.q10] at this
      linear_combination this
  have i2 := coeffs_eq_zero_of_quadratic_off _ (c₀ := c.u10 - c.v10) (c₁ := c.u11 - c.v11)
    (c₂ := 0) fun t ht ↦ by
      have := (hcoef t ht).2.1
      simp only [RD.u1, RD.v1] at this
      linear_combination this
  have i3 := coeffs_eq_zero_of_quadratic_off _ (c₀ := -c.q010) (c₁ := c.v10 - c.q011)
    (c₂ := c.v11) fun t ht ↦ by
      have := (hcoef t ht).2.2
      simp only [RD.v1, RD.q01] at this
      linear_combination this
  have hu11 : c.u11 = 0 := by linear_combination i2.2.1 + i3.2.2
  refine ⟨hu11, by linear_combination -i2.1, i3.2.2, i1.2.1, i1.2.2,
    by linear_combination -i3.1, by linear_combination -i3.2.1 - i2.1,
    fun h ↦ hu.elim (· h) (· hu11), hW⟩

/-- **The scalar rigidity**: `E ≡ 0` with `A₁, U, V ≠ 0` forces `A₀ = p A₁`, `U = λ (X₆ + p)`,
`V = μ + λ X₄` and the stated `λ H` (Steps 5–8). -/
private theorem rigid_core [Infinite K] (c : RD K) (hE : ∀ a b d e g, c.E a b d e g = 0)
    (hA1 : c.γ ≠ 0 ∨ c.δ ≠ 0) (hU : ∃ y f, c.U y f ≠ 0) (hV : ∃ y x, c.V y x ≠ 0) :
    ∃ p ℓ μ : K, ℓ ≠ 0 ∧ c.α0 = p * c.γ ∧ c.α1 = p * c.δ ∧ c.u00 = ℓ * p ∧ c.u01 = 0 ∧
      c.u10 = ℓ ∧ c.u11 = 0 ∧ c.v00 = μ ∧ c.v01 = 0 ∧ c.v10 = ℓ ∧ c.v11 = 0 ∧
      ∀ y x4 x5 x6, ℓ * c.H y x4 x5 x6 =
        ℓ ^ 2 * y * (p * x5 - x4 * x5 - p * x4) - ℓ * μ * y * x5 - μ * c.A1 y * (x5 + p) +
          ℓ * x6 * (μ * y + ℓ * y * x5) := by
  obtain ⟨hu11, hv10, hv11, hq100, hq101, hq010, hq011, hl, hW⟩ := step4 c hE hA1 hU hV
  obtain ⟨hq110, hq111⟩ := q11_eq c hE hU
  have fu1 : ∀ y, c.u1 y = c.u10 := fun y ↦ by simp [RD.u1, hu11]
  have fv1 : ∀ y, c.v1 y = c.u10 := fun y ↦ by simp [RD.v1, hv10, hv11]
  have fq10 : ∀ y, c.q10 y = 0 := fun y ↦ by simp [RD.q10, hq100, hq101]
  have fq01 : ∀ y, c.q01 y = c.u10 * y := fun y ↦ by simp [RD.q01, hq010, hq011]
  have fq11 : ∀ y, c.q11 y = 0 := fun y ↦ by simp [RD.q11, hq110, hq111]
  -- Step 5
  obtain ⟨b, hab, -⟩ := exists_affine_ne hA1 hA1
  change c.A1 b ≠ 0 at hab
  have h5 : ∀ e ∉ ({-(c.A0 b) / c.A1 b} : Finset K), c.q00 e - e * c.v0 e = 0 := by
    intro e he
    have hDe : c.A b e ≠ 0 := affine_ne_of_notMem (Or.inr hab) he
    have h0 := (E_coeffs c hE b 0 e e).1
    rw [fu1, fv1, fq10, fq01, fq11] at h0
    have : c.A b e ^ 2 * (c.q00 e - e * c.v0 e) = 0 := by linear_combination h0
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hDe)
  have i5 := coeffs_eq_zero_of_quadratic_off _ (c₀ := c.q000) (c₁ := c.q001 - c.v00)
    (c₂ := -c.v01) fun t ht ↦ by
      have := h5 t ht
      simp only [RD.q00, RD.v0] at this
      linear_combination this
  have fq00 : ∀ y, c.q00 y = c.v00 * y := fun y ↦ by
    simp only [RD.q00, i5.1]
    linear_combination y * i5.2.1
  have fv0 : ∀ y, c.v0 y = c.v00 := fun y ↦ by
    simp only [RD.v0]
    linear_combination -y * i5.2.2
  have hv01 : c.v01 = 0 := by linear_combination -i5.2.2
  -- Step 6: the relation `(∗)`
  have hstar : ∀ b d e, c.u10 * c.A1 b * c.H b d e e =
      c.A b e * (c.u10 ^ 2 * b * (e - d) - c.v00 * c.A1 b) := by
    intro b d e
    have := coeffs_eq_zero_of_forall_quadratic
      (c₀ := c.v00 * c.A b e * c.A0 b * e +
        c.u10 * (e - d) * c.A b e * (c.h00 b + c.h10 b * d) + c.u10 * c.H b d e e * d * c.A0 b)
      (c₁ := c.v00 * c.A b e * (c.A1 b * e - c.A0 b) +
        c.u10 * (e - d) * c.A b e * (c.h01 b + c.h11 b * d + c.v00 * b) +
        c.u10 * c.H b d e e * (d * c.A1 b - c.A0 b))
      (c₂ := -(c.v00 * c.A b e * c.A1 b) + c.u10 * (e - d) * c.A b e * (c.u10 * b) -
        c.u10 * c.H b d e e * c.A1 b) fun g ↦ by
        have h0 := (E_coeffs c hE b d e g).1
        simp only [RD.H, RD.H0, RD.H6, RD.A, fu1, fv1, fq00, fq10, fq01, fq11, fv0] at h0 ⊢
        linear_combination h0
    linear_combination -this.2.2
  -- Step 7
  have iW := coeffs_eq_zero_of_forall_quadratic (c₀ := c.u00 * c.γ - c.u10 * c.α0)
    (c₁ := c.u00 * c.δ + c.u01 * c.γ - c.u10 * c.α1) (c₂ := c.u01 * c.δ) fun b ↦ by
      have := hW b
      rw [fu1] at this
      simp only [RD.u0, RD.A1, RD.A0] at this
      linear_combination this
  have hu01 : c.u01 = 0 := by
    by_cases hδ : c.δ = 0
    · have hγ : c.γ ≠ 0 := hA1.resolve_right (not_not.mpr hδ)
      have hα1 : c.α1 = 0 := by
        have key : ∀ b : K, c.u10 * c.γ * c.h100 + (c.u10 * c.γ * c.h101 + c.u10 ^ 2 * c.α0) * b +
            c.u10 ^ 2 * c.α1 * b ^ 2 = 0 := by
          intro b
          have := (affine_eq_zero
            (x0 := c.u10 * c.γ * (c.h000 + c.h001 * b) + c.v00 * c.γ * (c.α0 + c.α1 * b))
            (x1 := c.u10 * c.γ * (c.h100 + c.h101 * b) + c.u10 ^ 2 * b * (c.α0 + c.α1 * b))
            fun d ↦ by
              have h := hstar b d 0
              simp only [RD.H, RD.H0, RD.H6, RD.A, RD.A0, RD.A1, RD.h00, RD.h10, RD.h01,
                RD.h11, hδ, fq00, fq10, fq01, fq11] at h
              linear_combination h).2
          linear_combination this
        have := (coeffs_eq_zero_of_forall_quadratic key).2.2
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hl)
      have : c.u01 * c.γ = 0 := by linear_combination iW.2.1 + c.u10 * hα1 - c.u00 * hδ
      exact (mul_eq_zero.mp this).resolve_right hγ
    · exact (mul_eq_zero.mp iW.2.2).resolve_right hδ
  set p := c.u00 / c.u10 with hp
  have hu00 : c.u00 = c.u10 * p := by rw [hp]; field_simp
  have hα0 : c.α0 = p * c.γ := by
    have h := iW.1
    rw [hu00] at h
    have : c.u10 * (c.α0 - p * c.γ) = 0 := by linear_combination -h
    linear_combination (mul_eq_zero.mp this).resolve_left hl
  have hα1 : c.α1 = p * c.δ := by
    have h := iW.2.1
    rw [hu00, hu01] at h
    have : c.u10 * (c.α1 - p * c.δ) = 0 := by linear_combination -h
    linear_combination (mul_eq_zero.mp this).resolve_left hl
  -- Step 8
  have hH0 : ∀ b d e, c.u10 * c.H0 b d e = c.u10 ^ 2 * b * (p * e - d * e - p * d) -
      c.u10 * c.v00 * b * e - c.v00 * c.A1 b * (e + p) := by
    intro b d e
    have := coeffs_eq_zero_of_quadratic_off ({-c.γ / c.δ} : Finset K)
      (c₀ := c.u10 * (c.h000 + c.h100 * d + c.h010 * e + c.h110 * d * e) + c.v00 * c.γ * (e + p))
      (c₁ := c.u10 * (c.h001 + c.h101 * d + c.h011 * e + c.h111 * d * e) -
        c.u10 ^ 2 * (p * e - d * e - p * d) + c.u10 * c.v00 * e + c.v00 * c.δ * (e + p))
      (c₂ := 0) fun t ht ↦ by
        have hA1t : c.A1 t ≠ 0 := affine_ne_of_notMem hA1 ht
        have h := hstar t d e
        have hA0t : c.A0 t = p * c.A1 t := by
          simp only [RD.A0, RD.A1, hα0, hα1]
          ring
        simp only [RD.A, hA0t] at h
        have h1 : c.A1 t * (c.u10 * c.H t d e e -
            (e + p) * (c.u10 ^ 2 * t * (e - d) - c.v00 * c.A1 t)) = 0 := by
          linear_combination h
        have h2 := (mul_eq_zero.mp h1).resolve_left hA1t
        simp only [RD.H, RD.H0, RD.H6, RD.h00, RD.h10, RD.h01, RD.h11, RD.A1, fq00, fq10,
          fq01, fq11] at h2
        linear_combination h2
    simp only [RD.H0, RD.h00, RD.h10, RD.h01, RD.h11, RD.A1]
    linear_combination this.1 + b * this.2.1
  refine ⟨p, c.u10, c.v00, hl, hα0, hα1, hu00, hu01, rfl, hu11, rfl, hv01, hv10, hv11,
    fun y x4 x5 x6 ↦ ?_⟩
  have := hH0 y x4 x5
  simp only [RD.H, RD.H6, fq00, fq10, fq01, fq11]
  linear_combination this

/-- Transport of coefficient data along a ring homomorphism. -/
def map {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (c : RD S) : RD T :=
  ⟨φ c.α0, φ c.α1, φ c.γ, φ c.δ, φ c.u00, φ c.u01, φ c.u10, φ c.u11, φ c.v00, φ c.v01,
    φ c.v10, φ c.v11, φ c.q000, φ c.q001, φ c.q100, φ c.q101, φ c.q010, φ c.q011, φ c.q110,
    φ c.q111, φ c.h000, φ c.h001, φ c.h100, φ c.h101, φ c.h010, φ c.h011, φ c.h110, φ c.h111⟩

private theorem map_A {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (c : RD S)
    (y z : S) : φ (c.A y z) = (c.map φ).A (φ y) (φ z) := by
  simp [RD.A, RD.A0, RD.A1, RD.map]

private theorem map_F {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (c : RD S)
    (a b d e g : S) : φ (c.F a b d e g) = (c.map φ).F (φ a) (φ b) (φ d) (φ e) (φ g) := by
  simp [RD.F, RD.N, RD.H, RD.H0, RD.H6, RD.A, RD.A0, RD.A1, RD.U, RD.u0, RD.u1, RD.q00,
    RD.q10, RD.q01, RD.q11, RD.h00, RD.h10, RD.h01, RD.h11, RD.map]

private theorem map_E {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (c : RD S)
    (a b d e g : S) : φ (c.E a b d e g) = (c.map φ).E (φ a) (φ b) (φ d) (φ e) (φ g) := by
  simp [RD.E, RD.N, RD.H, RD.H0, RD.H6, RD.A, RD.A0, RD.A1, RD.U, RD.u0, RD.u1, RD.v0, RD.v1,
    RD.q00, RD.q10, RD.q01, RD.q11, RD.h00, RD.h10, RD.h01, RD.h11, RD.map]

private theorem map_eval_C (c : RD K) (x : Fin 5 → K) :
    (c.map (C : K →+* MvPolynomial (Fin 5) K)).map (MvPolynomial.eval x) = c := by
  cases c
  simp [RD.map]

/-- **Reduction to `E ≡ 0`**: if `F · E = 0` wherever `D_e D_g ≠ 0`, `A₁ ≠ 0` and `U ≠ 0`,
then `E` vanishes identically (via the polynomial ring in five variables). -/
private theorem E_zero [Infinite K] (c : RD K) (hA1 : c.γ ≠ 0 ∨ c.δ ≠ 0)
    (hU : ∃ y f, c.U y f ≠ 0)
    (h : ∀ a b d e g, c.A b e ≠ 0 → c.A b g ≠ 0 → c.F a b d e g * c.E a b d e g = 0)
    (a b d e g : K) : c.E a b d e g = 0 := by
  set c' : RD (MvPolynomial (Fin 5) K) := c.map C with hc'
  set PE := c'.E (X 0) (X 1) (X 2) (X 3) (X 4) with hPE
  set PA₁ := c'.A (X 1) (X 3) with hPA₁
  set PA₂ := c'.A (X 1) (X 4) with hPA₂
  set PF := c'.F (X 0) (X 1) (X 2) (X 3) (X 4) with hPF
  have evE : ∀ x : Fin 5 → K, MvPolynomial.eval x PE = c.E (x 0) (x 1) (x 2) (x 3) (x 4) := by
    intro x; rw [hPE, map_E, hc', map_eval_C]; simp
  have evA₁ : ∀ x : Fin 5 → K, MvPolynomial.eval x PA₁ = c.A (x 1) (x 3) := by
    intro x; rw [hPA₁, map_A, hc', map_eval_C]; simp
  have evA₂ : ∀ x : Fin 5 → K, MvPolynomial.eval x PA₂ = c.A (x 1) (x 4) := by
    intro x; rw [hPA₂, map_A, hc', map_eval_C]; simp
  have evF : ∀ x : Fin 5 → K, MvPolynomial.eval x PF = c.F (x 0) (x 1) (x 2) (x 3) (x 4) := by
    intro x; rw [hPF, map_F, hc', map_eval_C]; simp
  have ne_of_eval : ∀ {P : MvPolynomial (Fin 5) K} (x : Fin 5 → K),
      MvPolynomial.eval x P ≠ 0 → P ≠ 0 := fun x hx hP ↦ hx (by rw [hP, map_zero])
  obtain ⟨b₀, hb₀, -⟩ := exists_affine_ne hA1 hA1
  change c.A1 b₀ ≠ 0 at hb₀
  have hA1e : c.A b₀ ((1 - c.A0 b₀) / c.A1 b₀) = 1 := by
    simp only [RD.A]; field_simp; ring
  have hPA₁0 : PA₁ ≠ 0 := ne_of_eval ![0, b₀, 0, (1 - c.A0 b₀) / c.A1 b₀, 0]
    (by rw [evA₁]; simp [hA1e])
  have hPA₂0 : PA₂ ≠ 0 := ne_of_eval ![0, b₀, 0, 0, (1 - c.A0 b₀) / c.A1 b₀]
    (by rw [evA₂]; simp [hA1e])
  obtain ⟨y0, f0, hU0⟩ := hU
  have hFa : ∀ a', c.F a' y0 (f0 + 1) b₀ f0 =
      c.F 0 y0 (f0 + 1) b₀ f0 + a' * (c.A1 b₀ * c.U y0 f0) := by
    intro a'; simp only [RD.F, RD.N]; ring
  have hPF0 : PF ≠ 0 := by
    refine ne_of_eval ![(1 - c.F 0 y0 (f0 + 1) b₀ f0) / (c.A1 b₀ * c.U y0 f0), y0, f0 + 1, b₀,
      f0] ?_
    rw [evF]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    rw [hFa]
    field_simp
    simp
  have hprod : PE * (PA₁ * PA₂ * PF) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_mul, map_mul, evE, evA₁, evA₂, evF, map_zero]
    by_cases h1 : c.A (x 1) (x 3) = 0
    · rw [h1]; ring
    by_cases h2 : c.A (x 1) (x 4) = 0
    · rw [h2]; ring
    linear_combination c.A (x 1) (x 3) * c.A (x 1) (x 4) * h (x 0) (x 1) (x 2) (x 3) (x 4) h1 h2
  have hPE : PE = 0 := (mul_eq_zero.mp hprod).resolve_right
    (mul_ne_zero (mul_ne_zero hPA₁0 hPA₂0) hPF0)
  have := evE ![a, b, d, e, g]
  rw [hPE, map_zero] at this
  simpa using this.symm

end RD

end RigidCore

/-! ## Project-local Mathlib supplement — rigidity of the coincidence residual -/

noncomputable section Rigid

variable {K : Type*} [Field K]

/-- The point with entries `y, x₄, x₅, x₆` at positions `2, 4, 5, 6` and `0` elsewhere. -/
private def ptB (y a b c : K) : Fin 8 → K := ![0, 0, y, 0, a, b, c, 0]

private theorem ptB_upd2 (y a b c t : K) : update (ptB y a b c) 2 t = ptB t a b c := by
  funext i; fin_cases i <;> rfl

private theorem ptB_upd4 (y a b c t : K) : update (ptB y a b c) 4 t = ptB y t b c := by
  funext i; fin_cases i <;> rfl

private theorem ptB_upd5 (y a b c t : K) : update (ptB y a b c) 5 t = ptB y a t c := by
  funext i; fin_cases i <;> rfl

private theorem ptB_upd6 (y a b c t : K) : update (ptB y a b c) 6 t = ptB y a b t := by
  funext i; fin_cases i <;> rfl

private theorem affB2 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (y a b c : K) :
    eval (ptB y a b c) P =
      eval (ptB 0 a b c) P + y * (eval (ptB 1 a b c) P - eval (ptB 0 a b c) P) := by
  have := multiAffine_evalP hP (ptB 0 a b c) 2 y
  simpa only [evalP, ptB_upd2] using this

private theorem affB4 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (y a b c : K) :
    eval (ptB y a b c) P =
      eval (ptB y 0 b c) P + a * (eval (ptB y 1 b c) P - eval (ptB y 0 b c) P) := by
  have := multiAffine_evalP hP (ptB y 0 b c) 4 a
  simpa only [evalP, ptB_upd4] using this

private theorem affB5 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (y a b c : K) :
    eval (ptB y a b c) P =
      eval (ptB y a 0 c) P + b * (eval (ptB y a 1 c) P - eval (ptB y a 0 c) P) := by
  have := multiAffine_evalP hP (ptB y a 0 c) 5 b
  simpa only [evalP, ptB_upd5] using this

private theorem affB6 {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (y a b c : K) :
    eval (ptB y a b c) P =
      eval (ptB y a b 0) P + c * (eval (ptB y a b 1) P - eval (ptB y a b 0) P) := by
  have := multiAffine_evalP hP (ptB y a b 0) 6 c
  simpa only [evalP, ptB_upd6] using this

private theorem eval_congr_sub {P : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)}
    (hP : P.vars ⊆ S) {f g : Fin 8 → K} (h : ∀ v ∈ S, f v = g v) : eval f P = eval g P :=
  evalP_congr_vars (P := P) fun v hv ↦ h v (hP hv)

/-- The coefficient data of `(A₀, A₁, H, U, V)`, read off from values at `0/1` points. -/
private def rdOf (A₀ A₁ H U V : MvPolynomial (Fin 8) K) : RD K :=
  let fA0 := fun y ↦ eval (ptB y 0 0 0) A₀
  let fA1 := fun y ↦ eval (ptB y 0 0 0) A₁
  let fU := fun y f ↦ eval (ptB y 0 0 f) U
  let fV := fun y x ↦ eval (ptB y x 0 0) V
  let g := fun y a b ↦ eval (ptB y a b 1) H - eval (ptB y a b 0) H
  let h := fun y a b ↦ eval (ptB y a b 0) H
  ⟨fA0 0, fA0 1 - fA0 0, fA1 0, fA1 1 - fA1 0,
    fU 0 0, fU 1 0 - fU 0 0, fU 0 1 - fU 0 0, fU 1 1 - fU 1 0 - fU 0 1 + fU 0 0,
    fV 0 0, fV 1 0 - fV 0 0, fV 0 1 - fV 0 0, fV 1 1 - fV 1 0 - fV 0 1 + fV 0 0,
    g 0 0 0, g 1 0 0 - g 0 0 0, g 0 1 0 - g 0 0 0, (g 1 1 0 - g 1 0 0) - (g 0 1 0 - g 0 0 0),
    g 0 0 1 - g 0 0 0, (g 1 0 1 - g 1 0 0) - (g 0 0 1 - g 0 0 0),
    g 0 1 1 - g 0 1 0 - g 0 0 1 + g 0 0 0,
    (g 1 1 1 - g 1 1 0 - g 1 0 1 + g 1 0 0) - (g 0 1 1 - g 0 1 0 - g 0 0 1 + g 0 0 0),
    h 0 0 0, h 1 0 0 - h 0 0 0, h 0 1 0 - h 0 0 0, (h 1 1 0 - h 1 0 0) - (h 0 1 0 - h 0 0 0),
    h 0 0 1 - h 0 0 0, (h 1 0 1 - h 1 0 0) - (h 0 0 1 - h 0 0 0),
    h 0 1 1 - h 0 1 0 - h 0 0 1 + h 0 0 0,
    (h 1 1 1 - h 1 1 0 - h 1 0 1 + h 1 0 0) - (h 0 1 1 - h 0 1 0 - h 0 0 1 + h 0 0 0)⟩

private theorem rdOf_A0 {A₀ A₁ H U V : MvPolynomial (Fin 8) K} (hm : PolyMA A₀)
    (hv : A₀.vars ⊆ {2}) (x : Fin 8 → K) : eval x A₀ = (rdOf A₀ A₁ H U V).A0 (x 2) := by
  rw [eval_congr_sub hv (g := ptB (x 2) 0 0 0) (by simp [ptB]), affB2 hm]
  simp only [rdOf, RD.A0]
  ring

private theorem rdOf_A1 {A₀ A₁ H U V : MvPolynomial (Fin 8) K} (hm : PolyMA A₁)
    (hv : A₁.vars ⊆ {2}) (x : Fin 8 → K) : eval x A₁ = (rdOf A₀ A₁ H U V).A1 (x 2) := by
  rw [eval_congr_sub hv (g := ptB (x 2) 0 0 0) (by simp [ptB]), affB2 hm]
  simp only [rdOf, RD.A1]
  ring

private theorem rdOf_U {A₀ A₁ H U V : MvPolynomial (Fin 8) K} (hm : PolyMA U)
    (hv : U.vars ⊆ {2, 6}) (x : Fin 8 → K) :
    eval x U = (rdOf A₀ A₁ H U V).U (x 2) (x 6) := by
  rw [eval_congr_sub hv (g := ptB (x 2) 0 0 (x 6)) (by simp [ptB]), affB6 hm,
    affB2 hm (x 2) 0 0 0, affB2 hm (x 2) 0 0 1]
  simp only [rdOf, RD.U, RD.u0, RD.u1]
  ring

private theorem rdOf_V {A₀ A₁ H U V : MvPolynomial (Fin 8) K} (hm : PolyMA V)
    (hv : V.vars ⊆ {2, 4}) (x : Fin 8 → K) :
    eval x V = (rdOf A₀ A₁ H U V).V (x 2) (x 4) := by
  rw [eval_congr_sub hv (g := ptB (x 2) (x 4) 0 0) (by simp [ptB]), affB4 hm,
    affB2 hm (x 2) 0 0 0, affB2 hm (x 2) 1 0 0]
  simp only [rdOf, RD.V, RD.v0, RD.v1]
  ring

private theorem rdOf_H {A₀ A₁ H U V : MvPolynomial (Fin 8) K} (hm : PolyMA H)
    (hv : H.vars ⊆ {2, 4, 5, 6}) (x : Fin 8 → K) :
    eval x H = (rdOf A₀ A₁ H U V).H (x 2) (x 4) (x 5) (x 6) := by
  rw [eval_congr_sub hv (g := ptB (x 2) (x 4) (x 5) (x 6)) (by simp [ptB])]
  set y := x 2
  set a := x 4
  set b := x 5
  set c := x 6
  rw [affB6 hm y a b c, affB5 hm y a b 0, affB5 hm y a b 1, affB4 hm y a 0 0, affB4 hm y a 1 0,
    affB4 hm y a 0 1, affB4 hm y a 1 1, affB2 hm y 0 0 0, affB2 hm y 1 0 0, affB2 hm y 0 1 0,
    affB2 hm y 1 1 0, affB2 hm y 0 0 1, affB2 hm y 1 0 1, affB2 hm y 0 1 1, affB2 hm y 1 1 1]
  simp only [rdOf, RD.H, RD.H0, RD.H6, RD.q00, RD.q10, RD.q01, RD.q11, RD.h00, RD.h10, RD.h01,
    RD.h11]
  ring

private theorem ma_X' (i : Fin 8) :
    PolyMA (X i : MvPolynomial (Fin 8) K) ∧ (X i : MvPolynomial (Fin 8) K).vars ⊆ {i} := by
  refine ⟨fun v ↦ ?_, by rw [vars_X]⟩
  rw [degreeOf_X]
  split_ifs <;> simp

private theorem ma_mul' {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) (hST : Disjoint S T) :
    PolyMA (P * Q) ∧ (P * Q).vars ⊆ S ∪ T := by
  classical
  refine ⟨fun v ↦ (degreeOf_mul_le v P Q).trans ?_,
    (vars_mul P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩
  have z : ∀ {W : MvPolynomial (Fin 8) K}, v ∉ W.vars → W.degreeOf v = 0 := fun h ↦ by
    by_contra h0
    exact h (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  by_cases hv : v ∈ S
  · rw [z fun h ↦ Finset.disjoint_left.mp hST hv (hQ.2 h)]
    simpa using hP.1 v
  · rw [z fun h ↦ hv (hP.2 h)]
    simpa using hQ.1 v

private theorem ma_add' {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P + Q) ∧ (P + Q).vars ⊆ S ∪ T := by
  classical
  exact ⟨fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP.1 v) (hQ.1 v)),
    (vars_add_subset P Q).trans (Finset.union_subset_union hP.2 hQ.2)⟩

private theorem ma_sub' {P Q : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hP : PolyMA P ∧ P.vars ⊆ S) (hQ : PolyMA Q ∧ Q.vars ⊆ T) :
    PolyMA (P - Q) ∧ (P - Q).vars ⊆ S ∪ T := by
  rw [sub_eq_add_neg]
  exact ma_add' hP ⟨fun v ↦ by rw [degreeOf_neg]; exact hQ.1 v, by rw [vars_neg]; exact hQ.2⟩

/-- The doubly degenerate form with a top slope in `X₂, X₅` is multi-affine, with support in
`{1, …, 7}`. -/
theorem polyMA_ddForm_two_five {A H U V : MvPolynomial (Fin 8) K} (hAm : PolyMA A)
    (hHm : PolyMA H) (hUm : PolyMA U) (hVm : PolyMA V) (hA : A.vars ⊆ {2, 5})
    (hH : H.vars ⊆ {2, 4, 5, 6}) (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4}) :
    PolyMA (ddForm A H U V) := by
  have h1 := ma_mul' (ma_mul' (ma_X' 1) (ma_sub' (ma_X' 4) (ma_X' 5)) (by decide)) ⟨hUm, hU⟩
    (by decide)
  have h3 := ma_mul' (ma_mul' (ma_X' 3) (ma_sub' (ma_X' 5) (ma_X' 6)) (by decide)) ⟨hVm, hV⟩
    (by decide)
  exact (ma_sub' (ma_mul' ⟨hAm, hA⟩ (ma_X' 7) (by decide)) (ma_add' (ma_add' ⟨hHm, hH⟩ h1) h3)).1

/-- **One-sided rigidity**: over an infinite field, for multi-affine `A₀, A₁` in `X₂` with
`A₁ ≠ 0` and multi-affine `H, U, V ≠ 0` with the normal-form supports, `Δ(ddForm (A₀ + A₁ X₅)
H U V) = 0` forces `A₀ = p A₁`, `U = λ (X₆ + p)`, `V = μ + λ X₄` (`λ ≠ 0`) and
`λ H = λ² X₂ (p X₅ - X₄X₅ - p X₄) - λμ X₂X₅ - μ A₁ (X₅ + p) + λ X₆ (μ X₂ + λ X₂X₅)`. -/
theorem ddForm_two_five_rigid [Infinite K] {A₀ A₁ H U V : MvPolynomial (Fin 8) K}
    (hA₀m : PolyMA A₀) (hA₁m : PolyMA A₁) (hA₀ : A₀.vars ⊆ {2}) (hA₁ : A₁.vars ⊆ {2})
    (hA₁0 : A₁ ≠ 0) (hHm : PolyMA H) (hUm : PolyMA U) (hVm : PolyMA V)
    (hH : H.vars ⊆ {2, 4, 5, 6}) (hU : U.vars ⊆ {2, 6}) (hV : V.vars ⊆ {2, 4}) (hU0 : U ≠ 0)
    (hV0 : V ≠ 0) (hΔ : coinDet (ddForm (A₀ + A₁ * X 5) H U V) = 0) :
    ∃ p ℓ μ : K, ℓ ≠ 0 ∧ A₀ = C p * A₁ ∧ U = C ℓ * (X 6 + C p) ∧ V = C μ + C ℓ * X 4 ∧
      C ℓ * H = C (ℓ ^ 2) * X 2 * (C p * X 5 - X 4 * X 5 - C p * X 4) -
        C (ℓ * μ) * X 2 * X 5 - C μ * A₁ * (X 5 + C p) +
        C ℓ * X 6 * (C μ * X 2 + C ℓ * X 2 * X 5) := by
  classical
  set c := rdOf A₀ A₁ H U V with hc
  have sA0 : ∀ x, eval x A₀ = c.A0 (x 2) := rdOf_A0 hA₀m hA₀
  have sA1 : ∀ x, eval x A₁ = c.A1 (x 2) := rdOf_A1 hA₁m hA₁
  have sU : ∀ x, eval x U = c.U (x 2) (x 6) := rdOf_U hUm hU
  have sV : ∀ x, eval x V = c.V (x 2) (x 4) := rdOf_V hVm hV
  have sH : ∀ x, eval x H = c.H (x 2) (x 4) (x 5) (x 6) := rdOf_H hHm hH
  set R := ddForm (A₀ + A₁ * X 5) H U V with hR
  have hAm := ma_add' ⟨hA₀m, hA₀⟩ (ma_mul' ⟨hA₁m, hA₁⟩ (ma_X' 5) (by decide))
  have hRm : PolyMA R :=
    polyMA_ddForm_two_five hAm.1 hHm hUm hVm (hAm.2.trans (by decide)) hH hU hV
  have evR : ∀ f : Fin 8 → K, evalP R f = c.A (f 2) (f 5) * f 7 -
      (c.H (f 2) (f 4) (f 5) (f 6) + f 1 * (f 4 - f 5) * c.U (f 2) (f 6) +
        f 3 * (f 5 - f 6) * c.V (f 2) (f 4)) := by
    intro f
    simp only [evalP, hR, ddForm, map_sub, map_add, map_mul, eval_X, sA0, sA1, sH, sU, sV, RD.A]
  have slR : ∀ f : Fin 8 → K, slope (evalP R) f = c.A (f 2) (f 5) := by
    intro f
    rw [slope, evR, evR]
    simp only [update_self, ne_eq, show (2 : Fin 8) ≠ 7 by decide, not_false_eq_true,
      update_of_ne, show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide,
      show (3 : Fin 8) ≠ 7 by decide]
    ring
  have hFE : ∀ a b d e g, c.A b e ≠ 0 → c.A b g ≠ 0 →
      c.F a b d e g * c.E a b d e g = 0 := by
    intro a b d e g hDe hDg
    set z : Fin 11 → K := ![0, a, b, 0, 0, d, e, g, 0, 0, 0] with hz
    have s0 : slope (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 0) = c.A b e := by
      rw [slR]
      simp [hz, Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords, coinPt₁₂]
    have s1 : slope (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 1) = c.A b g := by
      rw [slR]
      simp [hz, Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords, coinPt₁₂]
    have v0 : evalP R (update ((initialOfCoords (coinPt₁₂ z)).lowerFace 0) 7 0) =
        -c.N a b d e := by
      rw [evR]
      simp [hz, Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords, coinPt₁₂, RD.N]
    have v1 : evalP R (update ((initialOfCoords (coinPt₁₂ z)).lowerFace 1) 7 0) =
        -c.N a b d g := by
      rw [evR]
      simp [hz, Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords, coinPt₁₂, RD.N]
    have ev := eval_coinDet hRm z (by rw [s0]; exact hDe) (by rw [s1]; exact hDg)
    rw [hΔ, map_zero, s0, s1] at ev
    set w₁ := solve (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 0) with hw₁
    set w₂ := solve (evalP R) ((initialOfCoords (coinPt₁₂ z)).lowerFace 1) with hw₂
    have hw1 : c.A b e * w₁ = c.N a b d e := by
      rw [hw₁, solve, v0, s0]
      field_simp
    have hw2 : c.A b g * w₂ = c.N a b d g := by
      rw [hw₂, solve, v1, s1]
      field_simp
    have hp : (![z 1, z 5, z 6, z 7, w₁, w₂, 0, 0] : Fin 8 → K) = ![a, d, e, g, w₁, w₂, 0, 0] :=
      rfl
    rw [hp, eval_splitDet_eq hRm (t := 6) (by decide), slR, slR, evR, evR] at ev
    simp at ev
    have key : c.A e w₂ * (c.H6 e w₁ w₂ + d * (w₁ - w₂) * c.u1 e - g * c.V e w₁) = 0 := by
      rcases ev with (h | h) | h
      · exact absurd h hDe
      · exact absurd h hDg
      · simp only [RD.H, RD.U] at h
        linear_combination -h
    simp only [RD.F, RD.E]
    rw [← hw1, ← hw2]
    simp only [RD.A, RD.H6, RD.V] at key ⊢
    linear_combination (c.A0 b + c.A1 b * e) * (c.A0 b + c.A1 b * g) ^ 2 * key
  have hA1c : c.γ ≠ 0 ∨ c.δ ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    apply hA₁0
    apply MvPolynomial.funext
    intro x
    rw [sA1, map_zero]
    simp [RD.A1, h.1, h.2]
  have hUc : ∃ y f, c.U y f ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hU0
    apply MvPolynomial.funext
    intro x
    rw [sU, h, map_zero]
  have hVc : ∃ y x, c.V y x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hV0
    apply MvPolynomial.funext
    intro x
    rw [sV, h, map_zero]
  obtain ⟨p, ℓ, μ, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hHf⟩ :=
    RD.rigid_core c (fun a b d e g ↦ RD.E_zero c hA1c hUc hFE a b d e g) hA1c hUc hVc
  refine ⟨p, ℓ, μ, hl, ?_, ?_, ?_, ?_⟩ <;> apply MvPolynomial.funext <;> intro x
  · rw [sA0, map_mul, eval_C, sA1]
    simp only [RD.A0, RD.A1, h1, h2]
    ring
  · rw [sU]
    simp only [RD.U, RD.u0, RD.u1, h3, h4, h5, h6, map_mul, map_add, eval_C, eval_X]
    ring
  · rw [sV]
    simp only [RD.V, RD.v0, RD.v1, h7, h8, h9, h10, map_mul, map_add, eval_C, eval_X]
    ring
  · simp only [map_mul, map_sub, map_add, eval_C, eval_X, sH, sA1]
    rw [hHf]

private theorem eq_affine_two [Infinite K] {P : MvPolynomial (Fin 8) K} (hm : PolyMA P)
    (hv : P.vars ⊆ {2}) :
    P = C (eval (ptB 0 0 0 0) P) +
      C (eval (ptB 1 0 0 0) P - eval (ptB 0 0 0 0) P) * X 2 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_congr_sub hv (g := ptB (x 2) 0 0 0) (by simp [ptB]), affB2 hm]
  simp only [map_add, map_mul, eval_C, eval_X]
  ring

end Rigid

/-! ## Project-local Mathlib supplement — the exclusion for top slopes in slots 2 and 5 -/

noncomputable section SlopeTwoFive

variable {K : Type*} [Field K]

/-- **Support `{1, …, 7}` with top slope in slots 2 and 5**: over an infinite field, an
irreducible multi-affine `R` with `vars R = {1, …, 7}` whose top slope `slopePoly R` involves at
most `X₂, X₅` has no generic agreement. Top slopes involving `X₁, X₃, X₄` or `X₆` stay open.
Not an N2 classification, not O2, not BHCC. -/
theorem not_genericAgree_vars_full_of_slope_vars_subset_two_five [Infinite K]
    {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hR : PolyMA R)
    (hvars : R.vars = {1, 2, 3, 4, 5, 6, 7}) (hslope : (slopePoly R).vars ⊆ {2, 5}) :
    ¬ GenericAgree (evalP R) := by
  classical
  by_cases h5 : (5 : Fin 8) ∈ (slopePoly R).vars
  swap
  · refine not_genericAgree_vars_full_of_slope_vars_subset_two hirr hR hvars fun v hv ↦ ?_
    rcases Finset.mem_insert.mp (hslope hv) with h | h
    · rw [h]; exact Finset.mem_singleton_self _
    · rw [Finset.mem_singleton] at h
      exact absurd (h ▸ hv) h5
  intro hG
  have h7 := degreeOf_seven_of_genericAgree hR hG
  have h0 : (0 : Fin 8) ∉ R.vars := by rw [hvars]; decide
  have hd3 : diag₅₆ (splitA₀ R 3 * splitB₁ R 3 - splitA₁ R 3 * splitB₀ R 3) = 0 := by
    by_contra h
    exact not_genericAgree_vars_full_of_nondeg hirr hR hvars (Or.inl h) hG
  have hd1 : diag₄₅ (splitA₀ R 1 * splitB₁ R 1 - splitA₁ R 1 * splitB₀ R 1) = 0 := by
    by_contra h
    exact not_genericAgree_vars_full_of_nondeg hirr hR hvars (Or.inr h) hG
  have nA : ∀ v : Fin 8, v ≠ 2 → v ≠ 5 → v ∉ (slopePoly R).vars := fun v hv hv' h ↦ by
    rcases Finset.mem_insert.mp (hslope h) with h | h
    · exact hv h
    · exact hv' (Finset.mem_singleton.mp h)
  have hA0 : slopePoly R ≠ 0 := by
    intro hz
    obtain ⟨a0, a1⟩ := splitA_eq_of_slope hR (t := 1) (by decide) (nA 1 (by decide) (by decide))
    apply splitDet_ne_zero hirr hR h7 (t := 1) (by decide) (by rw [hvars]; decide)
    rw [a0, a1, hz]
    ring
  obtain ⟨H, U, V, hHm, hUm, hVm, hH, hU, hV, hRe⟩ :=
    eq_ddForm_of_diag_two_five hR h0 hslope hA0 hd1 hd3
  set A := slopePoly R with hAdef
  have hAm : PolyMA A := polyMA_slopePoly hR
  have h1 : (1 : Fin 8) ∈ R.vars := by rw [hvars]; decide
  have h3 : (3 : Fin 8) ∈ R.vars := by rw [hvars]; decide
  have hU0 : U ≠ 0 := by
    intro hz
    rw [hRe, ddForm, hz, mul_zero, add_zero] at h1
    have := (ma_sub' (ma_mul' ⟨hAm, hslope⟩ (ma_X' 7) (by decide))
      (ma_add' ⟨hHm, hH⟩ (ma_mul' (ma_mul' (ma_X' 3) (ma_sub' (ma_X' 5) (ma_X' 6)) (by decide))
        ⟨hVm, hV⟩ (by decide)))).2 h1
    revert this
    decide
  have hV0 : V ≠ 0 := by
    intro hz
    rw [hRe, ddForm, hz, mul_zero, add_zero] at h3
    have := (ma_sub' (ma_mul' ⟨hAm, hslope⟩ (ma_X' 7) (by decide))
      (ma_add' ⟨hHm, hH⟩ (ma_mul' (ma_mul' (ma_X' 1) (ma_sub' (ma_X' 4) (ma_X' 5)) (by decide))
        ⟨hUm, hU⟩ (by decide)))).2 h3
    revert this
    decide
  -- split `A = A₀ + A₁ X₅`
  have h7A : (7 : Fin 8) ∉ A.vars := nA 7 (by decide) (by decide)
  have eA : A = splitB₀ A 5 + splitB₁ A 5 * X 5 := eq_splitB hAm h7A (by decide)
  set A₀ := splitB₀ A 5 with hA₀def
  set A₁ := splitB₁ A 5 with hA₁def
  have hA₀m : PolyMA A₀ := polyMA_splitB₀ A 5
  have hA₁m : PolyMA A₁ := polyMA_splitB₁ A 5
  have hA₀v : A₀.vars ⊆ {2} := fun v hv ↦ by
    obtain ⟨v5, -, hv⟩ := mem_splitB₀' hv
    rcases Finset.mem_insert.mp (hslope hv) with h | h
    · rw [h]; exact Finset.mem_singleton_self _
    · exact absurd (Finset.mem_singleton.mp h) v5
  have hA₁v : A₁.vars ⊆ {2} := fun v hv ↦ by
    obtain ⟨v5, -, hv⟩ := mem_splitB₁' hv
    rcases Finset.mem_insert.mp (hslope hv) with h | h
    · rw [h]; exact Finset.mem_singleton_self _
    · exact absurd (Finset.mem_singleton.mp h) v5
  have hA₁0 : A₁ ≠ 0 := by
    intro hz
    rw [hz, zero_mul, add_zero] at eA
    rw [eA] at h5
    exact absurd (hA₀v h5) (by decide)
  have hA25 : (A₀ + A₁ * X 5).vars ⊆ {2, 5} := by
    rw [← eA]; exact hslope
  have hRA : R = ddForm (A₀ + A₁ * X 5) H U V := by rw [← eA]; exact hRe
  -- the two residual vanishings
  have hΔ1 : coinDet (ddForm (A₀ + A₁ * X 5) H U V) = 0 := by
    by_contra h
    rw [← hRA] at h
    exact not_genericAgree_vars_full_of_coinDet hirr hR hvars (Or.inl h) hG
  have hΔ2 : coinDet (ddForm (A₀ + A₁ * X 5) (rename (Symmetry.gen 2) H)
      (-rename (Symmetry.gen 2) V) (-rename (Symmetry.gen 2) U)) = 0 := by
    by_contra h
    rw [← rename_rho_ddForm hA25, ← hRA] at h
    exact not_genericAgree_vars_full_of_coinDet hirr hR hvars (Or.inr h) hG
  obtain ⟨p, ℓ, μ, hl, hA0p, hUf, hVf, hHf⟩ :=
    ddForm_two_five_rigid hA₀m hA₁m hA₀v hA₁v hA₁0 hHm hUm hVm hH hU hV hU0 hV0 hΔ1
  obtain ⟨rH1, -, -, rHm⟩ := vars_rename_rho_normal (P := H)
  obtain ⟨-, rU2, -, rUm⟩ := vars_rename_rho_normal (P := U)
  obtain ⟨-, -, rV3, rVm⟩ := vars_rename_rho_normal (P := V)
  have hρi : Injective (Symmetry.gen 2) := (Symmetry.gen 2).injective
  have negMA : ∀ {P : MvPolynomial (Fin 8) K}, PolyMA P → PolyMA (-P) := fun h v ↦ by
    rw [degreeOf_neg]; exact h v
  have hrV0 : -rename (Symmetry.gen 2) V ≠ 0 := neg_ne_zero.mpr fun h ↦
    hV0 (rename_injective _ hρi (by rw [h, map_zero]))
  have hrU0 : -rename (Symmetry.gen 2) U ≠ 0 := neg_ne_zero.mpr fun h ↦
    hU0 (rename_injective _ hρi (by rw [h, map_zero]))
  obtain ⟨p', ℓ', μ', -, hA0p', hUf', -, -⟩ :=
    ddForm_two_five_rigid hA₀m hA₁m hA₀v hA₁v hA₁0 (rHm hHm) (negMA (rVm hVm))
      (negMA (rUm hUm)) (rH1 hH) (by rw [vars_neg]; exact rV3 hV)
      (by rw [vars_neg]; exact rU2 hU) hrV0 hrU0 hΔ2
  -- `p' = p` and `μ = λ p`
  have hpp : p' = p := by
    have e : C (p - p') * A₁ = 0 := by
      rw [map_sub, sub_mul, ← hA0p, ← hA0p', sub_self]
    have := (mul_eq_zero.mp e).resolve_right hA₁0
    rw [C_eq_zero, sub_eq_zero] at this
    exact this.symm
  have hρV : -rename (Symmetry.gen 2) V = -(C μ + C ℓ * X 6) := by
    rw [hVf, map_add, map_mul, rename_C, rename_C, rename_X]
    rfl
  rw [hρV, hpp] at hUf'
  have e0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hUf'
  have e1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) hUf'
  simp only [map_neg, map_add, map_mul, eval_C, eval_X] at e0 e1
  have hℓ' : ℓ' = -ℓ := by linear_combination e0 - e1
  have hμ : μ = ℓ * p := by
    rw [hℓ'] at e0
    linear_combination -e0
  -- the translated family
  obtain eA₁ := eq_affine_two hA₁m hA₁v
  set γ := eval (ptB 0 0 0 0) A₁
  set δ := eval (ptB 1 0 0 0) A₁ - eval (ptB 0 0 0 0) A₁
  have hκ : γ - δ * p ≠ 0 ∨ δ ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    apply hA₁0
    rw [eA₁, h.2, map_zero, zero_mul, add_zero]
    have : γ = 0 := by linear_combination h.1 + p * h.2
    rw [this, map_zero]
  have hRn : R = n2Bilinear (γ - δ * p) δ ℓ p := by
    have hCl : (C ℓ : MvPolynomial (Fin 8) K) ≠ 0 := by rwa [Ne, C_eq_zero]
    refine mul_left_cancel₀ hCl ?_
    have hH' : C ℓ * H = C ℓ * (C ℓ * X 2 * (X 6 - X 4) * (X 5 + C p) - C p * A₁ * (X 5 + C p)) := by
      rw [hHf, hμ]
      simp only [map_mul, map_pow]
      ring
    rw [hRA, ddForm, hA0p, hUf, hVf, hμ]
    rw [show C ℓ * ((C p * A₁ + A₁ * X 5) * X 7 - (H + X 1 * (X 4 - X 5) * (C ℓ * (X 6 + C p)) +
        X 3 * (X 5 - X 6) * (C (ℓ * p) + C ℓ * X 4))) = C ℓ * ((C p * A₁ + A₁ * X 5) * X 7 -
        (X 1 * (X 4 - X 5) * (C ℓ * (X 6 + C p)) + X 3 * (X 5 - X 6) * (C (ℓ * p) + C ℓ * X 4))) -
        C ℓ * H by ring]
    rw [hH', eA₁, n2Bilinear]
    simp only [map_sub, map_mul]
    ring
  exact not_genericAgree_n2Bilinear p hl hκ (hRn ▸ hG)

end SlopeTwoFive

end IntegrableSystems.CubeType
