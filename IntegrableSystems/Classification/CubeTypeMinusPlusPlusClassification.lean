module

public import IntegrableSystems.Classification.CubeTypeMinusPlusPlusNecessity

/-!
# The class `(−++)`: the generic-agreement classification

For a `(−++)`-signed coefficient vector `c` (`Signed ![true, false, false] c`) over an
algebraically closed field of characteristic `0`, `GenericAgree (residual c)` holds iff
`residual c` is a Möbius image `tetraPower κ 1 u u' w w'` or `linPower κ u u' w w'` with
`κ ≠ 0` and `u w' − u' w ≠ 0` (`mpp_genericAgree_iff_mobius`; statement Tsarev–Wolf 2008,
Theorem 2, class `(−++)`; the proof is project-original).

* (A) bookkeeping: `mppDeg`, `mppTerms_card`, `lowPart_mppCoeff`, `invC_invC`, `lowPart_invC`,
  `lowPart_signed`, `invC_signed`, `translC_signed`, `homogC_one_eq_residual`,
  `mppSPoly_coeff`.
* (B) `mpp_homog_classify`: a homogeneous cross-vanishing `(−++)` slice is `0` or an end slice
  `κ B₀₁`, `κ B₀₄`, `κ B₃₄` (`MppEnd`).
* (C) `mppSPoly_coeff_end`, `mpp_ends`, `mppSPoly_ne_zero_of_cross`, `ne_zero_of_genericAgree`,
  `mpp_genericAgree_iff_cross`.
* (D) the Möbius forms `mppT`, `mppL`, `IsMob`, the pull-backs `isMob_of_translC`,
  `isMob_of_invC`, `isMob_end`, `residual_of_isMob`.
* (E) `isMob_of_high4`, `isMob_of_low4`, `mpp_isMob_of_cross`, `mpp_genericAgree_iff_mobius`.

Only cross vanishing is transported along gauges; generic agreement is never transported.

Scope: the `(−++)` class of the B₃-symmetric multiaffine (Tsarev–Wolf) setting only. This is
not the O2 classification and not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine IntegrableSystems.CubeType.Symmetry

/-! ## Project-local Mathlib supplement — degrees, inversion, signs -/

section Bookkeeping

/-- The degrees of the thirteen `(−++)` coordinates: `B₀₁, B₀₂, B₀₃, B₁₂, B₀₄, B₁₃, B₁₄, B₂₃,
B₂₄, B₃₄` (`B_{ij}` has degree `i + j`) and the three diagonal terms (degrees `3, 4, 5`). -/
def mppDeg : Fin 13 → ℕ := ![1, 2, 3, 3, 4, 4, 5, 5, 6, 7, 3, 4, 5]

/-- **Each coordinate polynomial is homogeneous** of degree `mppDeg k` (decided by the
kernel). -/
theorem mppTerms_card : ∀ (k : Fin 13) (S : Finset (Fin 8)),
    S.card ≠ mppDeg k → ofList (mppTerms k) S = 0 := by
  decide +kernel

variable {K : Type*} [Field K]

private theorem mppParam_cut (α : Fin 10 → K) (τ : Fin 3 → K) (n : ℕ) (k : Fin 13) :
    mppParam (fun k ↦ if (![1, 2, 3, 3, 4, 4, 5, 5, 6, 7] : Fin 10 → ℕ) k = n then α k else 0)
        (fun k ↦ if (![3, 4, 5] : Fin 3 → ℕ) k = n then τ k else 0) k =
      if mppDeg k = n then mppParam α τ k else 0 := by
  fin_cases k <;> simp only [mppParam, mppDeg] <;> rfl

/-- **Slices of `mppCoeff`**: the degree-`n` part of `mppCoeff α τ` is `mppCoeff α' τ'`, the
parameters of degree `≠ n` cut. -/
theorem lowPart_mppCoeff (α : Fin 10 → K) (τ : Fin 3 → K) (n : ℕ) :
    lowPart (mppCoeff α τ) n =
      mppCoeff (fun k ↦ if (![1, 2, 3, 3, 4, 4, 5, 5, 6, 7] : Fin 10 → ℕ) k = n then α k else 0)
        (fun k ↦ if (![3, 4, 5] : Fin 3 → ℕ) k = n then τ k else 0) := by
  funext S
  simp only [lowPart, mppCoeff, mppParam_cut]
  split_ifs with hS
  · refine sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · rw [mppTerms_card k S (by omega)]; simp
  · symm
    refine sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · rw [mppTerms_card k S (by omega)]; simp
    · simp

end Bookkeeping

section Inversion

variable {A : Type*} [CommRing A]

omit [CommRing A] in
/-- **Inversion is an involution** on coefficient vectors. -/
theorem invC_invC (c : Finset (Fin 8) → A) : invC (invC c) = c := by
  funext S; simp [invC]

/-- **Inversion of slices** (`n ≤ 8`): `lowPart (invC c) n = invC (lowPart c (8 - n))`. -/
theorem lowPart_invC (c : Finset (Fin 8) → A) {n : ℕ} (hn : n ≤ 8) :
    lowPart (invC c) n = invC (lowPart c (8 - n)) := by
  funext S
  have h8 : S.card ≤ 8 := by simpa using card_le_univ S
  simp only [lowPart, invC, card_compl, Fintype.card_fin]
  congr 1
  apply propext
  omega

private theorem map_compl_gen (i : Fin 3) (S : Finset (Fin 8)) :
    (S.map (gen i).toEmbedding)ᶜ = Sᶜ.map (gen i).toEmbedding := by
  ext x
  simp only [mem_compl, mem_map_equiv]

/-- **Slices of signed vectors are signed.** -/
theorem lowPart_signed {ε : Fin 3 → Bool} {c : Finset (Fin 8) → A} (hc : Signed ε c) (d : ℕ) :
    Signed ε (lowPart c d) := by
  intro i S
  simp only [lowPart, card_map, hc i S]
  split_ifs <;> simp

/-- **Inversions of signed vectors are signed.** -/
theorem invC_signed {ε : Fin 3 → Bool} {c : Finset (Fin 8) → A} (hc : Signed ε c) :
    Signed ε (invC c) := by
  intro i S
  simp only [invC, map_compl_gen, hc i]

/-- **Translations of signed vectors are signed.** -/
theorem translC_signed {ε : Fin 3 → Bool} {c : Finset (Fin 8) → A} (hc : Signed ε c) (r : A) :
    Signed ε (translC r c) := by
  intro i S
  simp only [translC, mul_sum]
  refine (Fintype.sum_equiv ((gen i).finsetCongr) _ _ fun T ↦ ?_).symm
  have hT : (gen i).finsetCongr T = T.map (gen i).toEmbedding := rfl
  simp only [hT, map_subset_map, card_map, hc i T]
  split_ifs <;> ring

end Inversion

section HomogOne

variable {K : Type*} [Field K]

/-- **Homogeneous form at `e = 1`** is the residual. -/
theorem homogC_one_eq_residual (c : Coefficients (Fin 8) K) (f : Fin 8 → K) :
    homogC c f 1 = residual c f := by
  simp [homogC, residual, Multiaffine.monomial]

/-- **Coefficients of the slope polynomial**: `(s_c)_m = ∑_{S ∋ 7, |S| = m + 1} c_S`. -/
theorem mppSPoly_coeff (c : Coefficients (Fin 8) K) (m : ℕ) :
    (mppSPoly c).coeff m = ∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S ∧ S.card = m + 1 then c S
      else 0 := by
  simp only [mppSPoly, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h7 : (7 : Fin 8) ∈ S
  · have h1 : 0 < S.card := card_pos.mpr ⟨7, h7⟩
    simp only [h7, true_and, ite_true, Polynomial.coeff_C_mul_X_pow]
    congr 1
    apply propext
    omega
  · simp [h7]

/-- The slope-polynomial coefficients through the slices:
`(s_c)_m = ∑_{S ∋ 7} (lowPart c (m + 1))_S`. -/
theorem mppSPoly_coeff_lowPart (c : Coefficients (Fin 8) K) (m : ℕ) :
    (mppSPoly c).coeff m = ∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then lowPart c (m + 1) S
      else 0 := by
  rw [mppSPoly_coeff]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [lowPart]
  by_cases h7 : (7 : Fin 8) ∈ S <;> by_cases hS : S.card = m + 1 <;> simp [h7, hS]

end HomogOne

/-! ## (B) Homogeneous cross-vanishing slices -/

section Homog

variable {K : Type*} [Field K]

/-- **End slices** of degree `n`: `κ B₀₁` (`n = 1`), `κ B₀₄` (`n = 4`) or `κ B₃₄` (`n = 7`),
`κ ≠ 0`, with `B_k = mppCoeff (single k 1) 0`. -/
def MppEnd (n : ℕ) (g : Coefficients (Fin 8) K) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ((n = 1 ∧ g = mppCoeff (Pi.single 0 κ) 0) ∨
    (n = 4 ∧ g = mppCoeff (Pi.single 4 κ) 0) ∨ (n = 7 ∧ g = mppCoeff (Pi.single 9 κ) 0))

omit [Field K] in
private theorem vec_eq_single [Zero K] {m : ℕ} (α : Fin m → K) (k₀ : Fin m)
    (h : ∀ k, k ≠ k₀ → α k = 0) : α = Pi.single k₀ (α k₀) := by
  funext k
  by_cases hk : k = k₀
  · subst hk; simp
  · rw [h k hk, Pi.single_eq_of_ne hk]

private theorem mppCoeff_zero : mppCoeff (0 : Fin 10 → K) (0 : Fin 3 → K) = 0 := by
  funext S
  simp [mppCoeff, mppParam, Fin.sum_univ_succ]

/-- A homogeneous signed vector in coordinates: the parameters of degree `≠ n` vanish. -/
private theorem mpp_homog_coords (h2 : (2 : K) ≠ 0) {g : Coefficients (Fin 8) K}
    (hg : Signed ![true, false, false] g) {n : ℕ} (hn : lowPart g n = g) :
    ∃ (α : Fin 10 → K) (τ : Fin 3 → K), g = mppCoeff α τ ∧
      (∀ k, (![1, 2, 3, 3, 4, 4, 5, 5, 6, 7] : Fin 10 → ℕ) k ≠ n → α k = 0) ∧
      (∀ k, (![3, 4, 5] : Fin 3 → ℕ) k ≠ n → τ k = 0) := by
  have e := mppCoeff_mppCoords h2 hg
  have e' := lowPart_mppCoeff (mppCoords g).1 (mppCoords g).2 n
  rw [e, hn] at e'
  have hc := congrArg mppCoords e'
  rw [mppCoords_mppCoeff h2] at hc
  refine ⟨_, _, e.symm, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have := congrFun (congrArg Prod.fst hc) k
    simpa [hk] using this
  · have := congrFun (congrArg Prod.snd hc) k
    simpa [hk] using this

private theorem residual_mppCoeff_fun (α : Fin 10 → K) (τ : Fin 3 → K) :
    residual (mppCoeff α τ) = mppEquation α τ :=
  funext (residual_mppCoeff α τ)

/-- Degrees `2` and `3`: a homogeneous cross-vanishing signed slice vanishes. -/
private theorem mpp_homog_zero23 [CharZero K] {g : Coefficients (Fin 8) K}
    (hg : Signed ![true, false, false] g) {n : ℕ} (hn23 : n = 2 ∨ n = 3)
    (hn : lowPart g n = g) (hcv : MppCrossVanish (residual g)) : g = 0 := by
  obtain ⟨α, τ, rfl, hα, hτ⟩ := mpp_homog_coords two_ne_zero hg hn
  rw [residual_mppCoeff_fun] at hcv
  rcases hn23 with rfl | rfl
  · have eα : α = Pi.single 1 (α 1) := vec_eq_single α 1 fun k hk ↦ hα k (by
      fin_cases k <;> first | exact absurd rfl hk | decide)
    have eτ : τ = 0 := funext fun k ↦ hτ k (by fin_cases k <;> simp)
    rw [eα, eτ] at hcv ⊢
    rw [mppQ2_eq_zero_of_cross hcv, Pi.single_zero, mppCoeff_zero]
  · have eα : α = ![0, 0, α 2, α 3, 0, 0, 0, 0, 0, 0] := by
      funext k; fin_cases k <;> first | rfl | exact hα _ (by decide)
    have eτ : τ = ![τ 0, 0, 0] := by
      funext k; fin_cases k <;> first | rfl | exact hτ _ (by decide)
    rw [eα, eτ] at hcv ⊢
    obtain ⟨ha, hb, hu⟩ := mppCubic_eq_zero_of_cross (a := α 2) (b := α 3) (u := τ 0)
      (fun z ↦ hcv z 1) (fun z ↦ hcv z 3)
    rw [ha, hb, hu, ← mppCoeff_zero]
    congr 1 <;> funext k <;> fin_cases k <;> rfl

/-- **Classification of homogeneous cross-vanishing slices** (characteristic `0`): a
`(−++)`-signed `g` with `lowPart g n = g` and `MppCrossVanish (residual g)` is `0` or an end
slice `κ B₀₁` (`n = 1`), `κ B₀₄` (`n = 4`), `κ B₃₄` (`n = 7`). -/
theorem mpp_homog_classify [CharZero K] {g : Coefficients (Fin 8) K}
    (hg : Signed ![true, false, false] g) {n : ℕ} (hn : lowPart g n = g)
    (hcv : MppCrossVanish (residual g)) : g = 0 ∨ MppEnd n g := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_cases h56 : n = 5 ∨ n = 6
  · left
    have hinv : lowPart (invC g) (8 - n) = invC g := by
      rw [lowPart_invC g (by omega), show 8 - (8 - n) = n by omega, hn]
    have h0 := mpp_homog_zero23 (invC_signed hg) (n := 8 - n) (by omega) hinv
      (mppCrossVanish_invC hcv)
    rw [← invC_invC g, h0]
    rfl
  by_cases h23 : n = 2 ∨ n = 3
  · exact Or.inl (mpp_homog_zero23 hg h23 hn hcv)
  obtain ⟨α, τ, rfl, hα, hτ⟩ := mpp_homog_coords two_ne_zero hg hn
  -- the end slice with a single surviving parameter `α k₀`
  have hend : ∀ k₀ : Fin 10, (∀ k, k ≠ k₀ → α k = 0) → τ = 0 →
      mppCoeff α τ = mppCoeff (Pi.single k₀ (α k₀)) 0 := by
    intro k₀ h hτ0
    rw [← vec_eq_single α k₀ h, hτ0]
  have hcase : ∀ k₀ : Fin 10, (n = 1 ∧ k₀ = 0) ∨ (n = 4 ∧ k₀ = 4) ∨ (n = 7 ∧ k₀ = 9) →
      (∀ k, k ≠ k₀ → α k = 0) → τ = 0 → mppCoeff α τ = 0 ∨ MppEnd n (mppCoeff α τ) := by
    intro k₀ hk₀ h hτ0
    rw [hend k₀ h hτ0]
    by_cases hκ : α k₀ = 0
    · left; rw [hκ, Pi.single_zero, mppCoeff_zero]
    · right
      refine ⟨α k₀, hκ, ?_⟩
      rcases hk₀ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact Or.inl ⟨h1, rfl⟩
      · exact Or.inr (Or.inl ⟨h1, rfl⟩)
      · exact Or.inr (Or.inr ⟨h1, rfl⟩)
  by_cases h1 : n = 1
  · subst h1
    exact hcase 0 (Or.inl ⟨rfl, rfl⟩)
      (fun k hk ↦ hα k (by fin_cases k <;> first | exact absurd rfl hk | decide))
      (funext fun k ↦ hτ k (by fin_cases k <;> simp))
  by_cases h7 : n = 7
  · subst h7
    exact hcase 9 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (fun k hk ↦ hα k (by fin_cases k <;> first | exact absurd rfl hk | decide))
      (funext fun k ↦ hτ k (by fin_cases k <;> simp))
  by_cases h4 : n = 4
  · subst h4
    have eα : α = ![0, 0, 0, 0, α 4, α 5, 0, 0, 0, 0] := by
      funext k; fin_cases k <;> first | rfl | exact hα _ (by decide)
    have eτ : τ = ![0, τ 1, 0] := by
      funext k; fin_cases k <;> first | rfl | exact hτ _ (by decide)
    have hcv' := hcv
    rw [residual_mppCoeff_fun, eα, eτ] at hcv'
    obtain ⟨hd, hv⟩ := mppQuartic_parameters_of_cross (c := α 4) (d := α 5) (v := τ 1) hcv'
    refine hcase 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun k hk ↦ ?_) ?_
    · by_cases hk5 : k = 5
      · rw [hk5, hd]
      · exact hα k (by fin_cases k <;> first | exact absurd rfl hk | exact absurd rfl hk5 | decide)
    · funext k
      by_cases hk1 : k = 1
      · rw [hk1, hv]; rfl
      · exact hτ k (by fin_cases k <;> first | exact absurd rfl hk1 | decide)
  -- the remaining degrees carry no parameter
  left
  have eα : α = 0 := funext fun k ↦ hα k (by fin_cases k <;> simp <;> omega)
  have eτ : τ = 0 := funext fun k ↦ hτ k (by fin_cases k <;> simp <;> omega)
  rw [eα, eτ, mppCoeff_zero]

end Homog

/-! ## (C) Lowest and highest slices -/

section Ends

variable {K : Type*} [Field K]

private theorem end_sums :
    (∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then ofList (mppTerms 0) S else 0) = 1 ∧
      (∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then ofList (mppTerms 4) S else 0) = 1 ∧
      (∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then ofList (mppTerms 9) S else 0) = 1 := by
  decide +kernel

private theorem mppCoeff_single (k : Fin 10) (κ : K) (S : Finset (Fin 8)) :
    mppCoeff (Pi.single k κ) 0 S = κ * (ofList (mppTerms (Fin.castLE (by omega) k)) S : K) := by
  fin_cases k <;> simp [mppCoeff, mppParam, Fin.sum_univ_succ]

private theorem sum_seven_single (k : Fin 10) (κ : K) :
    (∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then mppCoeff (Pi.single k κ) 0 S else 0) =
      κ * ((∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then
        ofList (mppTerms (Fin.castLE (by omega) k)) S else 0 : ℤ) : K) := by
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> simp [mppCoeff_single]

/-- **Slope values of the end slices**: `∑_{S ∋ 7} (κ B)_S = κ` for `B = B₀₁, B₀₄, B₃₄`. -/
theorem mppSPoly_coeff_end (κ : K) :
    (∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then mppCoeff (Pi.single 0 κ) 0 S else 0) = κ ∧
      (∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then mppCoeff (Pi.single 4 κ) 0 S else 0) = κ ∧
      (∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then mppCoeff (Pi.single 9 κ) 0 S else 0) =
        κ := by
  obtain ⟨h0, h4, h9⟩ := end_sums
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_seven_single]; erw [h0]; simp
  · rw [sum_seven_single]; erw [h4]; simp
  · rw [sum_seven_single]; erw [h9]; simp

/-- The degree of an end slice is `1`, `4` or `7`. -/
theorem MppEnd.deg {n : ℕ} {g : Coefficients (Fin 8) K} (h : MppEnd n g) :
    n = 1 ∨ n = 4 ∨ n = 7 := by
  obtain ⟨κ, -, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ := h
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- An end slice has nonzero diagonal slope sum. -/
theorem MppEnd.sum_ne_zero {n : ℕ} {g : Coefficients (Fin 8) K} (h : MppEnd n g) :
    (∑ S : Finset (Fin 8), if (7 : Fin 8) ∈ S then g S else 0) ≠ 0 := by
  obtain ⟨κ, hκ, hg⟩ := h
  obtain ⟨h0, h4, h9⟩ := mppSPoly_coeff_end κ
  obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ := hg
  · rwa [h0]
  · rwa [h4]
  · rwa [h9]

private theorem lowPart_lowPart (c : Coefficients (Fin 8) K) (d : ℕ) :
    lowPart (lowPart c d) d = lowPart c d := by
  funext S; simp only [lowPart]; split_ifs <;> rfl

private theorem lowPart_eq_zero_of {c : Coefficients (Fin 8) K} {n : ℕ}
    (h : ∀ S : Finset (Fin 8), S.card = n → c S = 0) : lowPart c n = 0 := by
  funext S; simp only [lowPart]; split_ifs with hS
  · exact h S hS
  · rfl

/-- **The ends of a cross-vanishing vector** (characteristic `0`): for nonzero signed `c` with
`MppCrossVanish (residual c)` there are degrees `d ≤ D` such that `c` vanishes below `d` and
above `D`, the slices of degrees `d` and `D` are end slices, `(s_c)_{d-1} ≠ 0`, `(s_c)_m = 0`
for `m < d - 1`, `deg s_c = D - 1`, and `c = lowPart c d` when `d = D`. -/
theorem mpp_ends [CharZero K] {c : Coefficients (Fin 8) K} (hc0 : c ≠ 0)
    (hc : Signed ![true, false, false] c) (hcv : MppCrossVanish (residual c)) :
    ∃ d D : ℕ, d ≤ D ∧ (∀ S : Finset (Fin 8), S.card < d → c S = 0) ∧
      (∀ S : Finset (Fin 8), D < S.card → c S = 0) ∧ MppEnd d (lowPart c d) ∧
      MppEnd D (lowPart c D) ∧ (mppSPoly c).coeff (d - 1) ≠ 0 ∧
      (∀ m, m < d - 1 → (mppSPoly c).coeff m = 0) ∧ (mppSPoly c).natDegree = D - 1 ∧
      (d = D → c = lowPart c d) := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set N := (univ.filter fun S : Finset (Fin 8) ↦ c S ≠ 0).image card with hNdef
  have hmem : ∀ S : Finset (Fin 8), c S ≠ 0 → S.card ∈ N := fun S hS ↦
    mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩, rfl⟩
  have hN : N.Nonempty := by
    obtain ⟨S, hS⟩ := Function.ne_iff.mp hc0
    exact ⟨_, hmem S hS⟩
  have hmem' : ∀ n ∈ N, ∃ S : Finset (Fin 8), c S ≠ 0 ∧ S.card = n := fun n hn ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hn
    exact ⟨S, (mem_filter.mp hS).2, rfl⟩
  refine ⟨N.min' hN, N.max' hN, min'_le_max' N hN, ?_⟩
  set d := N.min' hN
  set D := N.max' hN
  have hlow : ∀ S : Finset (Fin 8), S.card < d → c S = 0 := fun S hS ↦ by
    by_contra h
    exact absurd (min'_le N _ (hmem S h)) (by omega)
  have hhigh : ∀ S : Finset (Fin 8), D < S.card → c S = 0 := fun S hS ↦ by
    by_contra h
    exact absurd (le_max' N _ (hmem S h)) (by omega)
  have hD8 : D ≤ 8 := by
    obtain ⟨S, -, hS⟩ := hmem' D (max'_mem N hN)
    rw [← hS]; simpa using card_le_univ S
  have hne : ∀ n ∈ N, lowPart c n ≠ 0 := fun n hn h ↦ by
    obtain ⟨S, hS, rfl⟩ := hmem' n hn
    exact hS (by simpa [lowPart] using congrFun h S)
  -- the lowest slice
  have hdE : MppEnd d (lowPart c d) := by
    have hcv' : MppCrossVanish (residual (lowPart c d)) := fun z j ↦
      crossPoly_lowPart_vanish hlow 0 j (fun z ↦ hcv z j) z
    exact (mpp_homog_classify (lowPart_signed hc d) (lowPart_lowPart c d) hcv').resolve_left
      (hne d (min'_mem N hN))
  -- the highest slice, through the inversion
  have hDE : MppEnd D (lowPart c D) := by
    have hinv : ∀ S : Finset (Fin 8), S.card < 8 - D → invC c S = 0 := fun S hS ↦ by
      refine hhigh _ ?_
      rw [card_compl, Fintype.card_fin]
      omega
    have h1 : MppCrossVanish (residual (lowPart (invC c) (8 - D))) := fun z j ↦
      crossPoly_lowPart_vanish hinv 0 j (fun z ↦ mppCrossVanish_invC hcv z j) z
    rw [lowPart_invC c (by omega), show 8 - (8 - D) = D by omega] at h1
    have hcv' := mppCrossVanish_invC h1
    rw [invC_invC] at hcv'
    exact (mpp_homog_classify (lowPart_signed hc D) (lowPart_lowPart c D) hcv').resolve_left
      (hne D (max'_mem N hN))
  have hd1 : 1 ≤ d := by rcases hdE.deg with h | h | h <;> omega
  have hcoeff0 : ∀ m, (m + 1 < d ∨ D < m + 1) → (mppSPoly c).coeff m = 0 := fun m hm ↦ by
    rw [mppSPoly_coeff_lowPart, lowPart_eq_zero_of fun S hS ↦ ?_]
    · simp
    · rcases hm with hm | hm
      · exact hlow S (by omega)
      · exact hhigh S (by omega)
  have hcd : (mppSPoly c).coeff (d - 1) ≠ 0 := by
    rw [mppSPoly_coeff_lowPart, show d - 1 + 1 = d by omega]
    exact hdE.sum_ne_zero
  have hD1 : 1 ≤ D := le_trans hd1 (min'_le_max' N hN)
  have hcD : (mppSPoly c).coeff (D - 1) ≠ 0 := by
    rw [mppSPoly_coeff_lowPart, show D - 1 + 1 = D by omega]
    exact hDE.sum_ne_zero
  refine ⟨hlow, hhigh, hdE, hDE, hcd, fun m hm ↦ hcoeff0 m (Or.inl (by omega)), ?_, ?_⟩
  · refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcD)
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ hcoeff0 m (Or.inr (by omega))
  · intro hdD
    funext S
    simp only [lowPart]
    split_ifs with hS
    · rfl
    · by_cases hlt : S.card < d
      · exact hlow S hlt
      · exact hhigh S (by omega)

/-- **The stratum `s_c ≡ 0`** (characteristic `0`): a signed cross-vanishing `c` with
`mppSPoly c = 0` is `0`. -/
theorem mppSPoly_ne_zero_of_cross [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) (hcv : MppCrossVanish (residual c))
    (hs : mppSPoly c = 0) : c = 0 := by
  by_contra hc0
  obtain ⟨d, D, -, -, -, -, -, hcd, -⟩ := mpp_ends hc0 hc hcv
  exact hcd (by rw [hs, Polynomial.coeff_zero])

/-- **Generic agreement forces `c ≠ 0`** (infinite field): the zero equation has zero slopes. -/
theorem ne_zero_of_genericAgree [Infinite K] {c : Coefficients (Fin 8) K}
    (h : GenericAgree (residual c)) : c ≠ 0 := by
  rintro rfl
  obtain ⟨g, hg, hz⟩ := h
  obtain ⟨z, hz'⟩ := exists_eval_ne_zero_iff.mpr hg
  obtain ⟨⟨h1, -⟩, -⟩ := hz z hz'
  exact h1 (by simp [slope, residual])

/-- **Generic agreement is cross vanishing** in the class `(−++)` (characteristic `0`,
`c ≠ 0`). -/
theorem mpp_genericAgree_iff_cross [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) (hc0 : c ≠ 0) :
    GenericAgree (residual c) ↔ MppCrossVanish (residual c) := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  refine ⟨mppCrossVanish_of_genericAgree (residual_multiAffine c), fun hcv ↦ ?_⟩
  have hs : mppSPoly c ≠ 0 := fun h ↦ hc0 (mppSPoly_ne_zero_of_cross hc hcv h)
  have hp : ∀ j : Fin 4, crossPoly (residual c) 0 j = 0 := fun j ↦
    MvPolynomial.funext fun z ↦ by rw [hcv z j, map_zero]
  exact (mpp_genericAgree_iff two_ne_zero hc hs).mpr ⟨hp 1, hp 2, hp 3⟩

end Ends

/-! ## (D) Möbius forms and their pull-backs -/

section Mob

variable {K : Type*} [Field K]

/-- The homogenized Möbius image of `(11)₊`:
`κ (∏_odd (a n + b e) ∏_even (c n + d e) − ∏_odd (c n + d e) ∏_even (a n + b e))`, odd sites
`1, 2, 3, 7`, even sites `0, 4, 5, 6`. -/
def mppT (κ a b c d : K) (n e : Fin 8 → K) : K :=
  κ * ((a * n 1 + b * e 1) * (a * n 2 + b * e 2) * (a * n 3 + b * e 3) * (a * n 7 + b * e 7) *
      ((c * n 0 + d * e 0) * (c * n 4 + d * e 4) * (c * n 5 + d * e 5) * (c * n 6 + d * e 6))) -
    κ * ((c * n 1 + d * e 1) * (c * n 2 + d * e 2) * (c * n 3 + d * e 3) * (c * n 7 + d * e 7) *
      ((a * n 0 + b * e 0) * (a * n 4 + b * e 4) * (a * n 5 + b * e 5) * (a * n 6 + b * e 6)))

/-- The homogenized Möbius image of `(12)₊`:
`κ ∑_i ε_i (a n_i + b e_i) ∏_{j ≠ i} (c n_j + d e_j)`, `ε = linSign`. -/
def mppL (κ a b c d : K) (n e : Fin 8 → K) : K :=
  κ * ∑ i, linSign i * (a * n i + b * e i) * ∏ j, if j = i then 1 else (c * n j + d * e j)

/-- **Möbius type**: the homogeneous form of `c` is `mppT κ a b c' d` or `mppL κ a b c' d`
with `κ ≠ 0` and `a d − b c' ≠ 0`. -/
def IsMob (c : Coefficients (Fin 8) K) : Prop :=
  ∃ κ a b c' d : K, κ ≠ 0 ∧ a * d - b * c' ≠ 0 ∧
    (homogC c = mppT κ a b c' d ∨ homogC c = mppL κ a b c' d)

/-- **Pull-back through a translation**: `IsMob (translC r c) → IsMob c`, with
`(a, b, c', d) ↦ (a, b − a r, c', d − c' r)`. -/
theorem isMob_of_translC (r : K) {c : Coefficients (Fin 8) K} (h : IsMob (translC r c)) :
    IsMob c := by
  obtain ⟨κ, a, b, c', d, hκ, hdet, hH⟩ := h
  have key : ∀ n e : Fin 8 → K,
      homogC c n e = homogC (translC r c) (fun i ↦ n i - r * e i) e := by
    intro n e
    rw [gaugeRelG_translC r c (fun i ↦ n i - r * e i) e]
    congr 1 <;> funext i <;> ring
  refine ⟨κ, a, b - a * r, c', d - c' * r, hκ, by convert hdet using 1; ring, ?_⟩
  rcases hH with hH | hH
  · left
    funext n e
    rw [key, hH]
    simp only [mppT]
    ring
  · right
    funext n e
    rw [key, hH]
    simp only [mppL]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show a * (n i - r * e i) + b * e i = a * n i + (b - a * r) * e i by ring]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    split_ifs
    · rfl
    · ring

/-- **Pull-back through the inversion**: `IsMob (invC c) → IsMob c`, with
`(a, b, c', d) ↦ (b, a, d, c')`. -/
theorem isMob_of_invC {c : Coefficients (Fin 8) K} (h : IsMob (invC c)) : IsMob c := by
  obtain ⟨κ, a, b, c', d, hκ, hdet, hH⟩ := h
  have key : ∀ n e : Fin 8 → K, homogC c n e = homogC (invC c) e n := by
    intro n e
    rw [gaugeRelG_invC c e n]
    congr 1 <;> funext i <;> ring
  refine ⟨κ, b, a, d, c', hκ, fun h0 ↦ hdet (by linear_combination -h0), ?_⟩
  rcases hH with hH | hH
  · left
    funext n e
    rw [key, hH]
    simp only [mppT]
    ring
  · right
    funext n e
    rw [key, hH]
    simp only [mppL]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show a * e i + b * n i = b * n i + a * e i by ring]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    split_ifs
    · rfl
    · ring

private theorem homogC_mppCoeff [Infinite K] (α : Fin 10 → K) (τ : Fin 3 → K) :
    homogC (mppCoeff α τ) = mppH α τ := by
  funext n e
  rw [← homog_mppEquation α τ n e, ← residual_mppCoeff_fun, homog_residual]
  rfl

/-- **The end slices are of Möbius type** (infinite field): `homogC (κ B₀₁) = mppL κ 1 0 0 1`,
`homogC (κ B₀₄) = mppT κ 1 0 0 1`, `homogC (κ B₃₄) = mppL (−κ) 0 1 1 0`. -/
theorem isMob_end [Infinite K] {n : ℕ} {g : Coefficients (Fin 8) K} (h : MppEnd n g) :
    IsMob g := by
  obtain ⟨κ, hκ, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h
  · refine ⟨κ, 1, 0, 0, 1, hκ, by norm_num, Or.inr ?_⟩
    rw [homogC_mppCoeff]
    funext n e
    simp only [mppH, mppPairs, mppL, linSign, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Fin.sum_univ_zero, Fin.prod_univ_zero]
    simp [esymmH, mppXG, mppYG, -mul_eq_mul_left_iff]
    ring
  · refine ⟨κ, 1, 0, 0, 1, hκ, by norm_num, Or.inl ?_⟩
    rw [homogC_mppCoeff]
    funext n e
    simp [mppH, mppPairs, Fin.sum_univ_succ, esymmH, mppXG, mppYG, mppT, -mul_eq_mul_left_iff]
    ring
  · refine ⟨-κ, 0, 1, 1, 0, neg_ne_zero.mpr hκ, by norm_num, Or.inr ?_⟩
    rw [homogC_mppCoeff]
    funext n e
    simp [mppH, mppPairs, Fin.sum_univ_succ, Fin.prod_univ_succ, esymmH, mppXG, mppYG, mppL,
      linSign]
    ring

/-- **From Möbius type to the library normal forms**: `IsMob c` gives `κ ≠ 0`,
`u w' − u' w ≠ 0` with `residual c = tetraPower κ 1 u u' w w'` or
`residual c = linPower κ u u' w w'`. -/
theorem residual_of_isMob {c : Coefficients (Fin 8) K} (h : IsMob c) :
    ∃ κ u u' w w' : K, κ ≠ 0 ∧ u * w' - u' * w ≠ 0 ∧
      (residual c = tetraPower κ 1 u u' w w' ∨ residual c = linPower κ u u' w w') := by
  obtain ⟨κ, a, b, c', d, hκ, hdet, hH⟩ := h
  refine ⟨κ, a, b, c', d, hκ, hdet, ?_⟩
  rcases hH with hH | hH
  · left
    funext f
    rw [← homogC_one_eq_residual, hH]
    simp only [mppT, tetraPower, Pi.one_apply, mul_one]
    ring
  · right
    funext f
    rw [← homogC_one_eq_residual, hH]
    simp only [mppL, linPower, Pi.one_apply, mul_one]

end Mob

/-! ## (E) The root step and the classification -/

section Main

variable {K : Type*} [Field K]

/-- A nonzero end slice of `c` is witnessed by a nonzero coefficient of that degree. -/
private theorem MppEnd.exists_coeff {n : ℕ} {c : Coefficients (Fin 8) K}
    (h : MppEnd n (lowPart c n)) : ∃ S : Finset (Fin 8), S.card = n ∧ c S ≠ 0 := by
  obtain ⟨S, -, hS⟩ := exists_ne_zero_of_sum_ne_zero h.sum_ne_zero
  have hS' : lowPart c n S ≠ 0 := fun h0 ↦ hS (by simp [h0])
  simp only [lowPart] at hS'
  split_ifs at hS' with hc
  · exact ⟨S, hc, hS'⟩
  · exact absurd rfl hS'

/-- A cross-vanishing vector concentrated in one degree is of Möbius type. -/
private theorem isMob_of_single [Infinite K] {c : Coefficients (Fin 8) K} {d : ℕ}
    (hE : MppEnd d (lowPart c d)) (heq : c = lowPart c d) : IsMob c := by
  rw [heq]; exact isMob_end hE

private theorem mppSPoly_zero : mppSPoly (0 : Coefficients (Fin 8) K) = 0 := by
  simp [mppSPoly]

/-- **The root step**: if `deg s_c = k > 0` (algebraically closed field of characteristic `0`),
some translate `translC r c` is nonzero, signed, cross vanishing, with `deg s = k` and
vanishing constant slope coefficient. -/
private theorem exists_root_transl [IsAlgClosed K] [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) (hcv : MppCrossVanish (residual c)) {k : ℕ}
    (hdeg : (mppSPoly c).natDegree = k) (hk : 0 < k) :
    ∃ r : K, translC r c ≠ 0 ∧ Signed ![true, false, false] (translC r c) ∧
      MppCrossVanish (residual (translC r c)) ∧ (mppSPoly (translC r c)).natDegree = k ∧
      (mppSPoly (translC r c)).coeff 0 = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hdeg0 : (mppSPoly c).degree ≠ 0 := fun h ↦ by
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)] at hdeg
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg0
  have hnat : (mppSPoly (translC r c)).natDegree = k := by
    rw [mppSPoly_translC, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
      hdeg]
  refine ⟨r, fun h0 ↦ ?_, translC_signed hc r, mppCrossVanish_translC r hcv, hnat, ?_⟩
  · rw [h0, mppSPoly_zero, Polynomial.natDegree_zero] at hnat
    omega
  · rw [Polynomial.coeff_zero_eq_eval_zero, mppSPoly_translC, Polynomial.eval_comp]
    simpa using hr

/-- **Top degree at most four** (algebraically closed, characteristic `0`): a nonzero signed
cross-vanishing `c` with `c_S = 0` for `|S| > 4` is of Möbius type. -/
theorem isMob_of_high4 [IsAlgClosed K] [CharZero K] {c : Coefficients (Fin 8) K} (hc0 : c ≠ 0)
    (hc : Signed ![true, false, false] c) (hcv : MppCrossVanish (residual c))
    (h4 : ∀ S : Finset (Fin 8), 4 < S.card → c S = 0) : IsMob c := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨d, D, hdD, -, -, hdE, hDE, -, -, hnat, heq⟩ := mpp_ends hc0 hc hcv
  by_cases hdD' : d = D
  · exact isMob_of_single hdE (heq hdD')
  have hD4 : D ≤ 4 := by
    obtain ⟨S, hS, hcS⟩ := hDE.exists_coeff
    by_contra h
    exact hcS (h4 S (by omega))
  have hd1 : d = 1 := by rcases hdE.deg with h | h | h <;> rcases hDE.deg with h' | h' | h' <;> omega
  have hD : D = 4 := by rcases hDE.deg with h' | h' | h' <;> omega
  obtain ⟨r, hc10, hc1, hcv1, hnat1, hcoeff1⟩ := exists_root_transl hc hcv hnat (by omega)
  obtain ⟨d₁, D₁, hdD₁, -, -, hdE₁, hDE₁, hcd₁, -, hnat₁, heq₁⟩ := mpp_ends hc10 hc1 hcv1
  have hD₁ : D₁ = 4 := by rcases hDE₁.deg with h' | h' | h' <;> omega
  have hd₁ : d₁ ≠ 1 := fun h ↦ hcd₁ (by rw [h, Nat.sub_self]; exact hcoeff1)
  have hd₁4 : d₁ = D₁ := by rcases hdE₁.deg with h | h | h <;> omega
  exact isMob_of_translC r (isMob_of_single hdE₁ (heq₁ hd₁4))

/-- **Bottom degree at least four** (algebraically closed, characteristic `0`): a nonzero
signed cross-vanishing `c` with `c_S = 0` for `|S| < 4` is of Möbius type. -/
theorem isMob_of_low4 [IsAlgClosed K] [CharZero K] {c : Coefficients (Fin 8) K} (hc0 : c ≠ 0)
    (hc : Signed ![true, false, false] c) (hcv : MppCrossVanish (residual c))
    (h4 : ∀ S : Finset (Fin 8), S.card < 4 → c S = 0) : IsMob c := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  refine isMob_of_invC (isMob_of_high4 (fun h0 ↦ hc0 ?_) (invC_signed hc)
    (mppCrossVanish_invC hcv) fun S hS ↦ h4 _ ?_)
  · rw [← invC_invC c, h0]; rfl
  · rw [card_compl, Fintype.card_fin]; omega

/-- **Cross-vanishing vectors are of Möbius type** (algebraically closed, characteristic `0`):
a nonzero `(−++)`-signed `c` with `MppCrossVanish (residual c)` satisfies `IsMob c`. -/
theorem mpp_isMob_of_cross [IsAlgClosed K] [CharZero K] {c : Coefficients (Fin 8) K}
    (hc0 : c ≠ 0) (hc : Signed ![true, false, false] c) (hcv : MppCrossVanish (residual c)) :
    IsMob c := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨d, D, hdD, hlow, hhigh, hdE, hDE, -, -, hnat, heq⟩ := mpp_ends hc0 hc hcv
  by_cases hdD' : d = D
  · exact isMob_of_single hdE (heq hdD')
  by_cases hD4 : D = 4
  · exact isMob_of_high4 hc0 hc hcv fun S hS ↦ hhigh S (by omega)
  by_cases hd4 : d = 4
  · exact isMob_of_low4 hc0 hc hcv fun S hS ↦ hlow S (by omega)
  have hD : D = 7 := by
    rcases hdE.deg with h | h | h <;> rcases hDE.deg with h' | h' | h' <;> omega
  obtain ⟨r, hc10, hc1, hcv1, hnat1, hcoeff1⟩ := exists_root_transl hc hcv hnat (by omega)
  obtain ⟨d₁, D₁, hdD₁, hlow₁, -, hdE₁, hDE₁, hcd₁, -, hnat₁, heq₁⟩ := mpp_ends hc10 hc1 hcv1
  have hD₁ : D₁ = 7 := by rcases hDE₁.deg with h' | h' | h' <;> omega
  have hd₁ : d₁ ≠ 1 := fun h ↦ hcd₁ (by rw [h, Nat.sub_self]; exact hcoeff1)
  refine isMob_of_translC r ?_
  by_cases hd₁D : d₁ = D₁
  · exact isMob_of_single hdE₁ (heq₁ hd₁D)
  have hd₁4 : d₁ = 4 := by rcases hdE₁.deg with h | h | h <;> omega
  exact isMob_of_low4 hc10 hc1 hcv1 fun S hS ↦ hlow₁ S (by omega)

/-- **The `(−++)` classification** (Tsarev–Wolf 2008, Theorem 2, class `(−++)`, in the
library's Möbius normal forms; project-original proof): over an algebraically closed field of
characteristic `0`, a `(−++)`-signed `c` has `GenericAgree (residual c)` iff `residual c` is
`tetraPower κ 1 u u' w w'` or `linPower κ u u' w w'` with `κ ≠ 0` and `u w' − u' w ≠ 0`.
Scope: the B₃-symmetric multiaffine setting, class `(−++)` only; not O2, not BHCC. -/
theorem mpp_genericAgree_iff_mobius [IsAlgClosed K] [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![true, false, false] c) :
    GenericAgree (residual c) ↔ ∃ κ u u' w w' : K, κ ≠ 0 ∧ u * w' - u' * w ≠ 0 ∧
      (residual c = tetraPower κ 1 u u' w w' ∨ residual c = linPower κ u u' w w') := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  constructor
  · intro h
    have hc0 := ne_zero_of_genericAgree h
    exact residual_of_isMob (mpp_isMob_of_cross hc0 hc
      (mppCrossVanish_of_genericAgree (residual_multiAffine c) h))
  · rintro ⟨κ, u, u', w, w', hκ, hdet, h | h⟩ <;> rw [h]
    · exact tetraPower_one_genericAgree hκ hdet
    · exact linPower_genericAgree hκ hdet

end Main

end IntegrableSystems.CubeType
