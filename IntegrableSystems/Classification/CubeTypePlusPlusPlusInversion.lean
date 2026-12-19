module

public import IntegrableSystems.Classification.CubeTypePlusPlusPlusQuartic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The class `(+++)`: alternating inversion and the last quartic branch

* `symmC`, `altC`, `swapAt`, `swap11`, `homogC_symmC`, `altC_eq_symmC_compl`: inverting the
  field values at the odd vertices of a cube, on coefficient vectors and on homogeneous data.
* `crossG_altC`: over any commutative ring, for `invC c = c`, the generic cross value of
  `homogC (altC c)` at the data swapped at the odd 4-cube vertices equals that of `homogC c`.
* `mppCrossVanish_altC`, `altC_signed`: cross vanishing and `(+++)`-signedness transport along
  `altC` (for `invC c = c`); `invC_pppQ4Coeff`, `pppQ4Coeff_signed`, `altC_pppQ4Coeff`,
  `altQ4_translC_values`: the quartic vectors and the translated inverted last-branch quartic.
* `mppCrossVanish_map` (base change), `ppp_quadratic_symmetric_of_constant_zero`,
  `pppQuartic_BCE_eq_zero_of_AD` (the branch `A = D = 0`, via an algebraic closure),
  `pppQuartic_coeffs_eq_zero_of_cross` (**full HC4 for `(+++)` quartic slices**, characteristic
  `0`: cross vanishing forces `A = B = C = D = E = 0`) and `ppp_homog_four_eq`.

Scope: HC4 for quartic slices only. The ends, the root patterns, the `(+++)` cover, O2 and BHCC
are open. Nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial Multiaffine IntegrableSystems.CubeType.Symmetry
open SymmetricOctic (lowerVecVal)

/-! ## Project-local Mathlib supplement — partial inversion of coefficient forms -/

section Inversion

variable {A : Type*} [CommRing A]

/-- Partial inversion of coefficients at `O`: `symmC O c S = c (S ∆ O)`. Project-local: the
coefficient vector of the form with the pairs at `O` exchanged. -/
def symmC (O : Finset (Fin 8)) (c : Finset (Fin 8) → A) : Finset (Fin 8) → A :=
  fun S ↦ c (symmDiff S O)

/-- Alternating inversion: partial inversion at the odd vertices `{1, 2, 3, 7}`. -/
def altC (c : Finset (Fin 8) → A) : Finset (Fin 8) → A := symmC {1, 2, 3, 7} c

/-- Swap of homogeneous data at `O`: `swapAt O n e k = e k` for `k ∈ O`, else `n k`. -/
def swapAt (O : Finset (Fin 8)) (n e : Fin 8 → A) : Fin 8 → A :=
  fun k ↦ if k ∈ O then e k else n k

/-- Swap of 4-cube data at the odd vertices `{1, 2, 3, 4}` of the 11-vector. -/
def swap11 (n e : Fin 11 → A) : Fin 11 → A :=
  fun k ↦ if k ∈ ({1, 2, 3, 4} : Finset (Fin 11)) then e k else n k

private theorem prod_mem_compl_eq (S : Finset (Fin 8)) (n e : Fin 8 → A) :
    (∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, e i = ∏ i, if i ∈ S then n i else e i := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

/-- **Homogenization of a partial inversion**:
`homogC (symmC O c) n e = homogC c (swapAt O n e) (swapAt O e n)`. -/
theorem homogC_symmC (O : Finset (Fin 8)) (c : Finset (Fin 8) → A) (n e : Fin 8 → A) :
    homogC (symmC O c) n e = homogC c (swapAt O n e) (swapAt O e n) := by
  rw [homogC, homogC]
  have hinv : Involutive fun S : Finset (Fin 8) ↦ symmDiff S O :=
    fun S ↦ symmDiff_symmDiff_cancel_right O S
  refine Fintype.sum_bijective _ hinv.bijective _ _ fun S ↦ ?_
  simp only [symmC, prod_mem_compl_eq]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [swapAt, Finset.mem_symmDiff]
  by_cases hS : i ∈ S <;> by_cases hO : i ∈ O <;> simp [hS, hO]

omit [CommRing A] in
/-- **Odd and even inversion agree on inversion-invariant vectors**. -/
theorem altC_eq_symmC_compl {c : Finset (Fin 8) → A} (hc : invC c = c) :
    altC c = symmC {0, 4, 5, 6} c := by
  funext S
  have h : (symmDiff S {1, 2, 3, 7} : Finset (Fin 8))ᶜ = symmDiff S {0, 4, 5, 6} := by
    ext i; fin_cases i <;> simp [Finset.mem_symmDiff]
  rw [altC, symmC, symmC, ← h, ← congrFun hc]
  rfl

end Inversion

/-! ## Project-local Mathlib supplement — the cross is invariant under alternating inversion -/

section CrossAlt

variable {A : Type*} [CommRing A]

/-- The pair weights `(1, 1, 1, 1, s, s, s, 1)` of an upper face. -/
private def upperWA (s : A) : Fin 8 → A := ![1, 1, 1, 1, s, s, s, 1]

private theorem lowerBG_altC (c : Finset (Fin 8) → A) (n e : Fin 11 → A) (ℓ : Fin 4) :
    lowerBG (homogC (altC c)) (swap11 n e) (swap11 e n) ℓ = lowerAG (homogC c) n e ℓ := by
  rw [lowerBG, lowerAG, altC, homogC_symmC]
  congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [swapAt, swap11, lowerVecVal]

private theorem lowerAG_altC (c : Finset (Fin 8) → A) (n e : Fin 11 → A) (ℓ : Fin 4) :
    lowerAG (homogC (altC c)) (swap11 n e) (swap11 e n) ℓ = lowerBG (homogC c) n e ℓ := by
  rw [lowerBG, lowerAG, altC, homogC_symmC]
  congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [swapAt, swap11, lowerVecVal]

private theorem upper_altC {c : Finset (Fin 8) → A} (hc : invC c = c) (n e : Fin 11 → A)
    (x y : A) (i : Fin 4) :
    homogC (altC c) (upperNG (homogC (altC c)) (swap11 n e) (swap11 e n) x i)
        (upperDG (homogC (altC c)) (swap11 n e) (swap11 e n) y i) =
      -homogC c (upperNG (homogC c) n e x i) (upperDG (homogC c) n e y i) := by
  have hB := lowerBG_altC c n e
  have hA := lowerAG_altC c n e
  rw [altC_eq_symmC_compl hc] at hB hA ⊢
  have hw : (-1 : A) = ∏ k, upperWA (-1) k := by
    simp [upperWA, Fin.prod_univ_eight]
  rw [homogC_symmC, neg_eq_neg_one_mul, hw, ← pairHomog_homogC c]
  congr 1 <;> fin_cases i <;> ext k <;> fin_cases k <;>
    simp [upperNG, upperDG, swapAt, swap11, upperWA, hB, hA]

/-- **The cross is invariant under alternating inversion** (any commutative ring): if
`invC c = c`, then `crossG (homogC (altC c)) (swap11 n e) (swap11 e n) i j =
crossG (homogC c) n e i j`. Project-local: a symmetry of the 4D cross construction. -/
theorem crossG_altC {c : Finset (Fin 8) → A} (hc : invC c = c) (n e : Fin 11 → A)
    (i j : Fin 4) :
    crossG (homogC (altC c)) (swap11 n e) (swap11 e n) i j = crossG (homogC c) n e i j := by
  simp only [crossG, upperBG, upperAG, upper_altC hc]
  ring

end CrossAlt

/-! ## Project-local Mathlib supplement — transport of cross vanishing and signs -/

section TransportAlt

variable {K : Type*} [Field K]

private theorem homog_residual_inv (c : Coefficients (Fin 8) K) :
    homog (A := K) (residual c) = homogC c := by
  funext n d
  rw [homog_residual]
  rfl

private theorem swap11_swap11 {R : Type*} (n e : Fin 11 → R) :
    swap11 (swap11 n e) (swap11 e n) = n := by
  funext k
  simp only [swap11]
  split_ifs <;> rfl

/-- **Cross vanishing transports along alternating inversion** (infinite field, `invC c = c`).
Only cross vanishing is transported, via the projective probes `crossG_homogC_vanish`. -/
theorem mppCrossVanish_altC [Infinite K] {c : Coefficients (Fin 8) K} (hinv : invC c = c)
    (h : MppCrossVanish (residual c)) : MppCrossVanish (residual (altC c)) := by
  intro z j
  rw [eval_crossPoly_eq_crossG, homog_residual_inv]
  have h1 : swap11 (swap11 z 1) (swap11 1 z) = z := swap11_swap11 z 1
  have h2 : swap11 (swap11 1 z) (swap11 z 1) = (1 : Fin 11 → K) := swap11_swap11 1 z
  have hx := crossG_altC hinv (swap11 z 1) (swap11 1 z) 0 j
  rw [h1, h2] at hx
  rw [hx]
  have h0 := crossG_homogC_vanish h (R := K) (swap11 z 1) (swap11 1 z) j
  simpa using h0

private theorem map_symmDiff_gen (i : Fin 3) (S T : Finset (Fin 8)) :
    (symmDiff S T).map (gen i).toEmbedding =
      symmDiff (S.map (gen i).toEmbedding) (T.map (gen i).toEmbedding) := by
  ext x
  simp only [mem_map_equiv, Finset.mem_symmDiff]

/-- **Signedness of the alternating inversion**: if `c` is `(+++)`-signed and `invC c = c`, then
`altC c` is `(+++)`-signed. -/
theorem altC_signed {c : Coefficients (Fin 8) K} (hc : Signed ![false, false, false] c)
    (hinv : invC c = c) : Signed ![false, false, false] (altC c) := by
  have hs : ∀ k : Fin 3, signVal (K := K) ((![false, false, false] : Fin 3 → Bool) k) = 1 := by
    intro k; fin_cases k <;> simp [signVal]
  have key : ∀ (k : Fin 3) (O O' : Finset (Fin 8)), O.map (gen k).toEmbedding = O' →
      ∀ S, c (symmDiff (S.map (gen k).toEmbedding) O') = c (symmDiff S O) := by
    intro k O O' hO S
    rw [← hO, ← map_symmDiff_gen, hc k, hs k, one_mul]
  intro i S
  rw [hs i, one_mul]
  fin_cases i
  · show c (symmDiff (S.map (gen 0).toEmbedding) {1, 2, 3, 7}) = altC c S
    rw [key 0 {0, 4, 5, 6} {1, 2, 3, 7} (by decide), altC_eq_symmC_compl hinv]
    rfl
  · exact key 1 {1, 2, 3, 7} {1, 2, 3, 7} (by decide) S
  · exact key 2 {1, 2, 3, 7} {1, 2, 3, 7} (by decide) S

end TransportAlt

/-! ## Project-local Mathlib supplement — the quartic coefficient vectors -/

section QuarticAlt

variable {K : Type*} [Field K]

private theorem ofList_perm {L₁ L₂ : List (Finset (Fin 8) × ℤ)} (h : L₁.Perm L₂)
    (S : Finset (Fin 8)) : ofList L₁ S = ofList L₂ S :=
  (h.map _).sum_eq

private theorem ofList_comp_invol (L : List (Finset (Fin 8) × ℤ))
    (f : Finset (Fin 8) → Finset (Fin 8)) (hf : Involutive f) (S : Finset (Fin 8)) :
    ofList L (f S) = ofList (L.map fun p ↦ (f p.1, p.2)) S := by
  simp only [ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  have hiff : p.1 = f S ↔ f p.1 = S :=
    ⟨fun h ↦ by rw [h, hf S], fun h ↦ by rw [← h, hf p.1]⟩
  simp only [Function.comp_apply, hiff]

private theorem ofList_comp_equiv (L : List (Finset (Fin 8) × ℤ))
    (e : Finset (Fin 8) ≃ Finset (Fin 8)) (S : Finset (Fin 8)) :
    ofList L (e S) = ofList (L.map fun p ↦ (e.symm p.1, p.2)) S := by
  simp only [ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  have hiff : p.1 = e S ↔ e.symm p.1 = S :=
    ⟨fun h ↦ by rw [h, e.symm_apply_apply], fun h ↦ by rw [← h, e.apply_symm_apply]⟩
  simp only [Function.comp_apply, hiff]

private theorem perm_of_nodup_subset {α : Type*} [DecidableEq α] {L₁ L₂ : List α}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (h12 : L₁.all (· ∈ L₂) = true) (h21 : L₂.all (· ∈ L₁) = true) :
    L₁.Perm L₂ :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr fun x ↦
    ⟨fun hx ↦ by simpa using List.all_eq_true.mp h12 x hx,
     fun hx ↦ by simpa using List.all_eq_true.mp h21 x hx⟩

private theorem pppQ4Terms_compl :
    ∀ (m : Fin 6) (S : Finset (Fin 8)), ofList (pppQ4Terms m) Sᶜ = ofList (pppQ4Terms m) S := by
  intro m S
  rw [ofList_comp_invol _ compl compl_involutive S]
  refine ofList_perm ?_ S
  have h1 : ∀ m : Fin 6, ((pppQ4Terms m).map fun p ↦ (p.1ᶜ, p.2)).Nodup := by decide
  have h2 : ∀ m : Fin 6, (pppQ4Terms m).Nodup := by decide
  have h12 : ∀ m : Fin 6,
      (((pppQ4Terms m).map fun p ↦ (p.1ᶜ, p.2)).all (· ∈ pppQ4Terms m)) = true := by decide
  have h21 : ∀ m : Fin 6,
      ((pppQ4Terms m).all (· ∈ (pppQ4Terms m).map fun p ↦ (p.1ᶜ, p.2))) = true := by decide
  exact perm_of_nodup_subset (h1 m) (h2 m) (h12 m) (h21 m)

private theorem pppQ4Terms_gen :
    ∀ (i : Fin 3) (m : Fin 6) (S : Finset (Fin 8)),
      ofList (pppQ4Terms m) (S.map (gen i).toEmbedding) = ofList (pppQ4Terms m) S := by
  intro i m S
  let e : Finset (Fin 8) ≃ Finset (Fin 8) := Equiv.finsetCongr (gen i)
  change ofList (pppQ4Terms m) (e S) = ofList (pppQ4Terms m) S
  rw [ofList_comp_equiv _ e S]
  refine ofList_perm ?_ S
  have h1 : ∀ (i : Fin 3) (m : Fin 6),
      ((pppQ4Terms m).map fun p ↦ (p.1.map (gen i).symm.toEmbedding, p.2)).Nodup := by decide
  have h2 : ∀ m : Fin 6, (pppQ4Terms m).Nodup := by decide
  have h12 : ∀ (i : Fin 3) (m : Fin 6),
      (((pppQ4Terms m).map fun p ↦ (p.1.map (gen i).symm.toEmbedding, p.2)).all
        (· ∈ pppQ4Terms m)) = true := by decide
  have h21 : ∀ (i : Fin 3) (m : Fin 6),
      ((pppQ4Terms m).all
        (· ∈ (pppQ4Terms m).map fun p ↦ (p.1.map (gen i).symm.toEmbedding, p.2))) = true := by
    decide
  exact perm_of_nodup_subset (h1 i m) (h2 m) (h12 i m) (h21 i m)

private theorem pppQ4Terms_alt :
    ∀ S : Finset (Fin 8),
      ofList (pppQ4Terms 1) (symmDiff S {1, 2, 3, 7}) = ofList (pppQ4Terms 4) S ∧
      ofList (pppQ4Terms 2) (symmDiff S {1, 2, 3, 7}) = ofList (pppQ4Terms 2) S ∧
      ofList (pppQ4Terms 4) (symmDiff S {1, 2, 3, 7}) = ofList (pppQ4Terms 1) S ∧
      ofList (pppQ4Terms 5) (symmDiff S {1, 2, 3, 7}) =
        (if S = ∅ then 1 else 0) + (if S = univ then 1 else 0) := by
  have hinv : Involutive fun S : Finset (Fin 8) ↦ symmDiff S {1, 2, 3, 7} :=
    fun S ↦ symmDiff_symmDiff_cancel_right {1, 2, 3, 7} S
  have hp1 : ((pppQ4Terms 1).map fun p ↦ (symmDiff p.1 {1, 2, 3, 7}, p.2)).Perm (pppQ4Terms 4) :=
    perm_of_nodup_subset (by decide) (by decide) (by decide) (by decide)
  have hp2 : ((pppQ4Terms 2).map fun p ↦ (symmDiff p.1 {1, 2, 3, 7}, p.2)).Perm (pppQ4Terms 2) :=
    perm_of_nodup_subset (by decide) (by decide) (by decide) (by decide)
  have hp4 : ((pppQ4Terms 4).map fun p ↦ (symmDiff p.1 {1, 2, 3, 7}, p.2)).Perm (pppQ4Terms 1) :=
    perm_of_nodup_subset (by decide) (by decide) (by decide) (by decide)
  have hp5 : ((pppQ4Terms 5).map fun p ↦ (symmDiff p.1 {1, 2, 3, 7}, p.2)) =
      [(univ, 1), (∅, 1)] := by decide
  intro S
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ofList_comp_invol _ _ hinv S]; exact ofList_perm hp1 S
  · rw [ofList_comp_invol _ _ hinv S]; exact ofList_perm hp2 S
  · rw [ofList_comp_invol _ _ hinv S]; exact ofList_perm hp4 S
  · rw [ofList_comp_invol _ _ hinv S, hp5]
    simp only [ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases h1 : S = ∅
    · subst h1; decide
    · by_cases h2 : S = univ
      · subst h2; decide
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- **Quartic vectors are inversion-invariant**: `invC (pppQ4Coeff A … F) = pppQ4Coeff A … F`. -/
theorem invC_pppQ4Coeff (A B C D E F : K) :
    invC (pppQ4Coeff A B C D E F) = pppQ4Coeff A B C D E F := by
  funext S
  simp only [invC, pppQ4Coeff, pppQ4Terms_compl]

/-- **Quartic vectors are `(+++)`-signed.** -/
theorem pppQ4Coeff_signed (A B C D E F : K) :
    Signed ![false, false, false] (pppQ4Coeff A B C D E F) := by
  intro i S
  have hs : signVal (K := K) ((![false, false, false] : Fin 3 → Bool) i) = 1 := by
    fin_cases i <;> simp [signVal]
  rw [hs, one_mul]
  simp only [pppQ4Coeff, pppQ4Terms_gen]

/-- **Alternating inversion of the last-branch quartic**: the `B`- and `E`-orbits are exchanged,
the `C`-orbit is preserved and the `F`-orbit goes to `{∅, univ}`. -/
theorem altC_pppQ4Coeff (B C E F : K) :
    altC (pppQ4Coeff 0 B C 0 E F) = fun S ↦
      F * ((if S = ∅ then 1 else 0) + (if S = univ then 1 else 0)) + pppQ4Coeff 0 E C 0 B 0 S := by
  funext S
  obtain ⟨h1, h2, h4, h5⟩ := pppQ4Terms_alt S
  simp only [altC, symmC, pppQ4Coeff, h1, h2, h4, h5]
  push_cast
  ring

private theorem translC_eq_sum (r : K) (c : Coefficients (Fin 8) K) (S : Finset (Fin 8)) :
    translC r c S =
      ∑ T : Finset (Fin 8), c T * (if S ⊆ T then r ^ (T.card - S.card) else 0) := by
  simp only [translC, mul_ite, mul_zero]

private theorem sum_ofList_mul (L : List (Finset (Fin 8) × ℤ)) (g : Finset (Fin 8) → K) :
    ∑ S : Finset (Fin 8), ((ofList L S : ℤ) : K) * g S = (L.map fun p ↦ (p.2 : K) * g p.1).sum := by
  induction L with
  | nil => simp [ofList]
  | cons p L ih =>
    simp only [ofList, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    rw [← ih]
    simp only [add_mul, Finset.sum_add_distrib, apply_ite (Int.cast (R := K)), Int.cast_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem list_transl (L : List (Finset (Fin 8) × ℤ)) (S : Finset (Fin 8)) (r : K)
    (hL : ∀ p ∈ L, p.1.card = 4) :
    (L.map fun p ↦ (p.2 : K) * (if S ⊆ p.1 then r ^ (p.1.card - S.card) else 0)).sum =
      (((L.map fun p ↦ if S ⊆ p.1 then p.2 else 0).sum : ℤ) : K) * r ^ (4 - S.card) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    rw [ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq), hL p List.mem_cons_self]
    split_ifs <;> simp

private theorem pppQ4Terms_card : ∀ (m : Fin 6), ∀ p ∈ pppQ4Terms m, p.1.card = 4 := by
  decide

private theorem altQ4_transl (B C E F r : K) (S : Finset (Fin 8)) :
    translC r (fun S ↦
      F * ((if S = ∅ then 1 else 0) + (if S = univ then 1 else 0)) + pppQ4Coeff 0 E C 0 B 0 S) S =
      F * ((if S ⊆ ∅ then r ^ ((∅ : Finset (Fin 8)).card - S.card) else 0) +
        (if S ⊆ univ then r ^ ((univ : Finset (Fin 8)).card - S.card) else 0)) +
      (E * (((pppQ4Terms 1).map fun p ↦ if S ⊆ p.1 then p.2 else 0).sum : ℤ) +
        C * (((pppQ4Terms 2).map fun p ↦ if S ⊆ p.1 then p.2 else 0).sum : ℤ) +
        B * (((pppQ4Terms 4).map fun p ↦ if S ⊆ p.1 then p.2 else 0).sum : ℤ)) *
        r ^ (4 - S.card) := by
  rw [translC_eq_sum]
  simp only [pppQ4Coeff, add_mul, mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    sum_ofList_mul, list_transl _ S r (pppQ4Terms_card _), ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  ring

private def q4Count (m : Fin 6) (S : Finset (Fin 8)) : ℤ :=
  ((pppQ4Terms m).map fun p ↦ if S ⊆ p.1 then p.2 else 0).sum

private theorem q4Count_values :
    (q4Count 1 ∅ = 6 ∧ q4Count 2 ∅ = 24 ∧ q4Count 4 ∅ = 6) ∧
    (q4Count 1 {0} = 3 ∧ q4Count 2 {0} = 12 ∧ q4Count 4 {0} = 3) ∧
    (q4Count 1 {0, 1} = 2 ∧ q4Count 2 {0, 1} = 6 ∧ q4Count 4 {0, 1} = 1) ∧
    (q4Count 1 {0, 4} = 1 ∧ q4Count 2 {0, 4} = 4 ∧ q4Count 4 {0, 4} = 1) ∧
    (q4Count 1 {0, 7} = 0 ∧ q4Count 2 {0, 7} = 6 ∧ q4Count 4 {0, 7} = 3) := by
  decide

/-- **Translated coefficients of the inverted quartic**: for
`c' = F (δ_∅ + δ_univ) + pppQ4Coeff 0 E C 0 B 0` and `H = 6B + 24C + 6E`, the coefficients of
`translC r c'` at `∅, {0}, {0,1}, {0,4}, {0,7}`. -/
theorem altQ4_translC_values (B C E F r : K) {c' : Coefficients (Fin 8) K}
    (hc' : c' = fun S ↦
      F * ((if S = ∅ then 1 else 0) + (if S = univ then 1 else 0)) + pppQ4Coeff 0 E C 0 B 0 S) :
    translC r c' ∅ = F * r ^ 8 + (6 * B + 24 * C + 6 * E) * r ^ 4 + F ∧
      translC r c' {0} = F * r ^ 7 + (3 * B + 12 * C + 3 * E) * r ^ 3 ∧
      translC r c' {0, 1} = F * r ^ 6 + (B + 6 * C + 2 * E) * r ^ 2 ∧
      translC r c' {0, 4} = F * r ^ 6 + (B + 4 * C + E) * r ^ 2 ∧
      translC r c' {0, 7} = F * r ^ 6 + (3 * B + 6 * C) * r ^ 2 := by
  subst hc'
  obtain ⟨⟨a1, a2, a4⟩, ⟨b1, b2, b4⟩, ⟨d1, d2, d4⟩, ⟨e1, e2, e4⟩, ⟨f1, f2, f4⟩⟩ := q4Count_values
  simp only [q4Count] at a1 a2 a4 b1 b2 b4 d1 d2 d4 e1 e2 e4 f1 f2 f4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [altQ4_transl]
  · rw [a1, a2, a4, ite_eq_left (Finset.Subset.refl _), ite_eq_left (empty_subset _), card_univ,
      Fintype.card_fin, card_empty]
    push_cast; ring
  · rw [b1, b2, b4, ite_eq_right (by decide), ite_eq_left (subset_univ _), card_univ,
      Fintype.card_fin, show ({0} : Finset (Fin 8)).card = 1 from rfl]
    push_cast; ring
  · rw [d1, d2, d4, ite_eq_right (by decide), ite_eq_left (subset_univ _), card_univ,
      Fintype.card_fin, show ({0, 1} : Finset (Fin 8)).card = 2 from rfl]
    push_cast; ring
  · rw [e1, e2, e4, ite_eq_right (by decide), ite_eq_left (subset_univ _), card_univ,
      Fintype.card_fin, show ({0, 4} : Finset (Fin 8)).card = 2 from rfl]
    push_cast; ring
  · rw [f1, f2, f4, ite_eq_right (by decide), ite_eq_left (subset_univ _), card_univ,
      Fintype.card_fin,
      show ({0, 7} : Finset (Fin 8)).card = 2 from rfl]
    push_cast; ring

end QuarticAlt

/-! ## Project-local Mathlib supplement — base change and the last quartic branch -/

section LastBranch

variable {K : Type*} [Field K]

/-- **Cross vanishing is stable under field extension**: over an infinite field `K`, cross
vanishing of `residual c` gives cross vanishing of `residual (algebraMap K L ∘ c)` over every
field extension `L`. -/
theorem mppCrossVanish_map [Infinite K] {L : Type*} [Field L] [Algebra K L]
    {c : Coefficients (Fin 8) K} (h : MppCrossVanish (residual c)) :
    MppCrossVanish (residual fun S ↦ algebraMap K L (c S)) := by
  intro z j
  rw [eval_crossPoly_eq_crossG, homog_residual_inv]
  exact crossG_homogC_vanish h (R := L) z 1 j

/-- **Quadratic symmetry at a root of the diagonal** (characteristic `0`): if `c` is
`(+++)`-signed with `c ∅ = 0` and cross vanishing, then `c {0,1} = c {0,4} = c {0,7}`. -/
theorem ppp_quadratic_symmetric_of_constant_zero [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (h0 : c ∅ = 0) (hcv : MppCrossVanish (residual c)) :
    c {0, 1} = c {0, 4} ∧ c {0, 1} = c {0, 7} := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_cases h1 : c {0} = 0
  · have hlow : ∀ S : Finset (Fin 8), S.card < 2 → c S = 0 := by
      intro S hS
      rcases Nat.lt_succ_iff.mp hS |>.lt_or_eq with hS | hS
      · rw [Finset.card_eq_zero.mp (show S.card = 0 by omega)]
        exact h0
      · rw [ppp_singleton_eq hc hS, h1]
    have hcv2 : MppCrossVanish (residual (lowPart c 2)) := fun z j ↦
      crossPoly_lowPart_vanish hlow 0 j (fun z ↦ hcv z j) z
    have hl : lowPart (lowPart c 2) 2 = lowPart c 2 := by
      funext S; simp only [lowPart]; split_ifs <;> rfl
    have hz := ppp_homog_eq_zero (lowPart_signed hc 2) (n := 2) (Or.inl rfl) hl hcv2
    have hv : ∀ S : Finset (Fin 8), S.card = 2 → c S = 0 := by
      intro S hS
      have := congrFun hz S
      simpa [lowPart, hS] using this
    rw [hv {0, 1} rfl, hv {0, 4} rfl, hv {0, 7} rfl]
    exact ⟨rfl, rfl⟩
  · exact ppp_end_quadratic_symmetric hc h0 h1 hcv

/-- **The last quartic branch** (characteristic `0`): if `pppQuartic 0 B C 0 E F` has cross
vanishing then `B = C = E = 0`. Over an algebraic closure, alternating inversion turns the
diagonal into `F t⁸ + H t⁴ + F`; translating a nonzero root to `0` gives `B = E = -2C`, and the
line `H(C, F)` is excluded. No `IsAlgClosed` hypothesis on `K`. -/
theorem pppQuartic_BCE_eq_zero_of_AD [CharZero K] {B C E F : K}
    (h : MppCrossVanish (pppQuartic 0 B C 0 E F)) : B = 0 ∧ C = 0 ∧ E = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  by_cases hF : F = 0
  · subst hF
    exact pppQuartic_BCE_eq_zero_of_ADF h
  let L := AlgebraicClosure K
  have hinj : Injective (algebraMap K L) := (algebraMap K L).injective
  have : CharZero L := charZero_of_injective_algebraMap hinj
  have : Infinite L := Infinite.of_injective _ Nat.cast_injective
  have hc : MppCrossVanish (residual (pppQ4Coeff 0 B C 0 E F)) := by
    rwa [show residual (pppQ4Coeff 0 B C 0 E F) = pppQuartic 0 B C 0 E F from
      funext (residual_pppQ4Coeff 0 B C 0 E F)]
  set ι := algebraMap K L with hι
  have hmap : (fun S ↦ ι (pppQ4Coeff 0 B C 0 E F S)) =
      pppQ4Coeff 0 (ι B) (ι C) 0 (ι E) (ι F) := by
    funext S
    simp [pppQ4Coeff]
  have hcL : MppCrossVanish (residual (pppQ4Coeff 0 (ι B) (ι C) 0 (ι E) (ι F))) := by
    rw [← hmap]
    exact mppCrossVanish_map hc
  have hinv := invC_pppQ4Coeff 0 (ι B) (ι C) 0 (ι E) (ι F)
  have hsig' := altC_signed (pppQ4Coeff_signed 0 (ι B) (ι C) 0 (ι E) (ι F)) hinv
  have hcv' := mppCrossVanish_altC hinv hcL
  have hF' : ι F ≠ 0 := fun h0 ↦ hF (hinj (by rw [h0, map_zero]))
  set H := 6 * ι B + 24 * ι C + 6 * ι E with hH
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (H ^ 2 - 4 * ι F ^ 2)
  set u := (-H + s) / (2 * ι F) with hu
  have hu2 : ι F * u ^ 2 + H * u + ι F = 0 := by
    have h2F : 2 * ι F ≠ 0 := mul_ne_zero two_ne_zero hF'
    have hm : u * (2 * ι F) = -H + s := div_mul_cancel₀ _ h2F
    have h4 : (4 * ι F) * (ι F * u ^ 2 + H * u + ι F) = 0 := by
      linear_combination (u * (2 * ι F) + s + H) * hm - hs
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) hF')
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 4) (by norm_num)
  have hroot : ι F * r ^ 8 + H * r ^ 4 + ι F = 0 := by
    rw [show r ^ 8 = (r ^ 4) ^ 2 by ring, hr]
    exact hu2
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hF'
    simpa using hroot
  obtain ⟨v0, -, v1, v4, v7⟩ := altQ4_translC_values (ι B) (ι C) (ι E) (ι F) r
    (altC_pppQ4Coeff (ι B) (ι C) (ι E) (ι F))
  have h0'' : translC r (altC (pppQ4Coeff 0 (ι B) (ι C) 0 (ι E) (ι F))) ∅ = 0 := by
    rw [v0]
    linear_combination hroot
  obtain ⟨q1, q2⟩ := ppp_quadratic_symmetric_of_constant_zero (translC_signed hsig' r) h0''
    (mppCrossVanish_translC r hcv')
  rw [v1, v4] at q1
  rw [v1, v7] at q2
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have k1 : ι (E + 2 * C) = 0 := by
    have : r ^ 2 * (ι E + 2 * ι C) = 0 := by linear_combination q1
    rw [map_add, map_mul, map_ofNat]
    exact (mul_eq_zero.mp this).resolve_left hr2
  have k2 : ι (E - B) = 0 := by
    have : (2 * r ^ 2) * (ι E - ι B) = 0 := by linear_combination q2
    rw [map_sub]
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hr2)
  have hE : E = -2 * C := by
    have := hinj (k1.trans (map_zero ι).symm)
    linear_combination this
  have hB : B = -2 * C := by
    have := hinj (k2.trans (map_zero ι).symm)
    linear_combination hE - this
  rw [hB, hE] at h
  have hC := pppQuartic_H_eq_zero_of_cross h
  subst hC
  refine ⟨?_, rfl, ?_⟩
  · rw [hB]; ring
  · rw [hE]; ring

/-- **HC4 for `(+++)` quartic slices** (characteristic `0`): if `pppQuartic A B C D E F` has
cross vanishing then `A = B = C = D = E = 0` (`F` free). Scope: quartic slices only; the ends,
the root patterns, the `(+++)` cover, O2 and BHCC are open. -/
theorem pppQuartic_coeffs_eq_zero_of_cross [CharZero K] {A B C D E F : K}
    (h : MppCrossVanish (pppQuartic A B C D E F)) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 := by
  obtain ⟨rfl, rfl, -⟩ := pppQuartic_cross_reduce h
  obtain ⟨hB, hC, hE⟩ := pppQuartic_BCE_eq_zero_of_AD h
  exact ⟨rfl, hB, hC, rfl, hE⟩

/-- **Cross-vanishing quartic slices are multiples of the tetrahedral orbit** (characteristic
`0`): a `(+++)`-signed `c` with `lowPart c 4 = c` and cross vanishing equals
`pppQ4Coeff 0 0 0 0 0 (c {0,4,5,6})`. -/
theorem ppp_homog_four_eq [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : Signed ![false, false, false] c) (hl : lowPart c 4 = c)
    (hcv : MppCrossVanish (residual c)) : c = pppQ4Coeff 0 0 0 0 0 (c {0, 4, 5, 6}) := by
  have e := ppp_lowPart_four hc
  rw [hl] at e
  set a := c {0, 1, 2, 3}
  set b := c {0, 1, 2, 4}
  set d := c {0, 1, 2, 5}
  set g := c {0, 1, 2, 7}
  set k := c {0, 1, 6, 7}
  set f := c {0, 4, 5, 6}
  have hq : MppCrossVanish (pppQuartic a b d g k f) := by
    rw [e] at hcv
    rwa [show residual (pppQ4Coeff a b d g k f) = pppQuartic a b d g k f from
      funext (residual_pppQ4Coeff a b d g k f)] at hcv
  obtain ⟨ha, hb, hd, hg, hk⟩ := pppQuartic_coeffs_eq_zero_of_cross hq
  calc c = pppQ4Coeff a b d g k f := e
    _ = pppQ4Coeff 0 0 0 0 0 f := by rw [ha, hb, hd, hg, hk]

end LastBranch

end IntegrableSystems.CubeType
