module

public import IntegrableSystems.Classification.CubeTypeU0DeclParams
public import IntegrableSystems.Classification.CubeTypeN2HomQuadRed

/-!
# Vertex monomials modulo the declared relation

Blueprint chapter `Classification_CubeTypeHomRedDecl` (queue Q18).

* `mono`, `VertexSupp`: squarefree monomials `X_S = ∏_{k ∈ S} X_k` and vertex supports
  (`7 ∈ S`, `4, 5, 6 ∉ S`).
* `cubePull_mono`, `polyMA_mono`, `rename_mono`: the pullback of a squarefree monomial, its
  multi-affinity, and its renaming by `ρ = Symmetry.gen 2`.
* `affine_prod_eq_mono`: a scalar times a product of one-variable affine factors equal to a
  squarefree monomial has the monomial's factors linear and the others constant.
* `u0DeclEquiv_mono_iff`: two vertex monomials are declared-equivalent iff their supports agree up
  to `ρ` (infinite field).
* `u0DeclEquiv_X_mul_X_seven_iff`: the quadrics `X_u X₇` (`u ∈ {0,1,2,3}`) fall into the three
  classes `{X₀X₇}`, `{X₁X₇, X₃X₇}`, `{X₂X₇}`.

Scope: one kind of the reducible list (monomial content with the vertex kernel `X₇`). Not a
classification of reducible forms (no general content, no edge or square kernels, no full-support
products), not N2/O2-complete, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedDecl

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — vertex monomials -/

section Mono

/-- **Squarefree monomial** `X_S = ∏_{k ∈ S} X_k`. Project-local (monomial content of the
reducible list). -/
def mono (S : Finset (Fin 8)) : MvPolynomial (Fin 8) K := ∏ k ∈ S, X k

/-- **Vertex support**: contains the top slot `7` and avoids the even slots `4, 5, 6`.
Project-local. -/
def VertexSupp (S : Finset (Fin 8)) : Prop := 7 ∈ S ∧ 4 ∉ S ∧ 5 ∉ S ∧ 6 ∉ S

/-- **Pullback of a squarefree monomial**: only the summand of its own support survives.
Project-local. -/
theorem cubePull_mono (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    cubePull (mono S) μ =
      (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) *
        ∏ k ∈ Sᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [cubePull, mono, Multiaffine.prod_X_eq_monomial, sum_eq_single S]
  · simp [coeff_monomial]
  · intro R _ hR
    have h : Multiaffine.squarefreeExponent S ≠ Multiaffine.squarefreeExponent R :=
      fun h ↦ hR (Multiaffine.squarefreeExponent_injective h).symm
    simp [coeff_monomial, h]
  · intro h; exact absurd (mem_univ S) h

/-- **Squarefree monomials are multi-affine**. Project-local. -/
theorem polyMA_mono (S : Finset (Fin 8)) : PolyMA (mono S : MvPolynomial (Fin 8) K) := fun v ↦ by
  rw [mono, Multiaffine.prod_X_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero]
  exact Multiaffine.squarefreeExponent_le_one S v

/-- **Renaming a squarefree monomial by `ρ = Symmetry.gen 2`** gives the monomial of the image
support. Project-local. -/
theorem rename_mono (S : Finset (Fin 8)) :
    rename (Symmetry.gen 2) (mono S : MvPolynomial (Fin 8) K) =
      mono (S.image (Symmetry.gen 2)) := by
  rw [mono, mono, map_prod, prod_image fun x _ y _ h ↦ (Symmetry.gen 2).injective h]
  simp

/-- `ρ` maps vertex supports to vertex supports. -/
private theorem hrd_vertexSupp_image {S : Finset (Fin 8)} (hS : VertexSupp S) :
    VertexSupp (S.image (Symmetry.gen 2)) := by
  obtain ⟨h7, h4, h5, h6⟩ := hS
  have hρ : ∀ k : Fin 8, (Symmetry.gen 2) ((Symmetry.gen 2) k) = k := fun k ↦ by
    fin_cases k <;> rfl
  have hmem : ∀ k : Fin 8, k ∈ S.image (Symmetry.gen 2) ↔ (Symmetry.gen 2) k ∈ S := fun k ↦ by
    constructor
    · rintro h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      rwa [hρ]
    · intro h
      exact mem_image.mpr ⟨_, h, hρ k⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hmem]
  · exact h7
  · exact h6
  · exact h5
  · exact h4

end Mono

/-! ## Project-local Mathlib supplement — affine factors matching a monomial -/

section Match

/-- Evaluation of a product of affine factors at `update 1 k t`. -/
private theorem hrd_eval_prod_affine (κ : K) (a b : Fin 8 → K) (k : Fin 8) (t : K) :
    eval (update (1 : Fin 8 → K) k t) (C κ * ∏ j, (C (a j) * X j + C (b j))) =
      (κ * ∏ j ∈ univ.erase k, (a j + b j)) * (a k * t + b k) := by
  rw [map_mul, eval_C, map_prod, ← mul_prod_erase univ _ (mem_univ k)]
  simp only [map_add, map_mul, eval_C, eval_X, update_self]
  rw [prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj), Pi.one_apply, mul_one]]
  ring

/-- Evaluation of a squarefree monomial at `update 1 k t`. -/
private theorem hrd_eval_mono (T : Finset (Fin 8)) (k : Fin 8) (t : K) :
    eval (update (1 : Fin 8 → K) k t) (mono T) = if k ∈ T then t else 1 := by
  rw [mono, map_prod]
  simp only [eval_X]
  split_ifs with hk
  · rw [prod_update_of_mem hk]; simp
  · rw [prod_update_of_notMem hk]; simp

/-- **Affine factors matching a monomial**: if `C κ * ∏_k (a_k X_k + b_k) = X_T`, then the
factors of `T` are linear (`b_k = 0`, `a_k ≠ 0`) and the others nonzero constants. Project-local;
uses only the values `t = 0, 1`, so any field. -/
theorem affine_prod_eq_mono {κ : K} {a b : Fin 8 → K} {T : Finset (Fin 8)}
    (h : C κ * ∏ k, (C (a k) * X k + C (b k)) = mono T) (k : Fin 8) :
    (k ∈ T → b k = 0 ∧ a k ≠ 0) ∧ (k ∉ T → a k = 0 ∧ b k ≠ 0) := by
  have hv : ∀ t : K, (κ * ∏ j ∈ univ.erase k, (a j + b j)) * (a k * t + b k) =
      if k ∈ T then t else 1 := fun t ↦ by
    rw [← hrd_eval_prod_affine, h, hrd_eval_mono]
  set c := κ * ∏ j ∈ univ.erase k, (a j + b j)
  have h0 := hv 0
  have h1 := hv 1
  simp only [mul_zero, zero_add, mul_one] at h0 h1
  by_cases hk : k ∈ T
  · simp only [hk, ↓reduceIte] at h0 h1
    have hc : c ≠ 0 := by rintro hc; rw [hc, zero_mul] at h1; exact zero_ne_one h1
    have hb : b k = 0 := (mul_eq_zero.mp h0).resolve_left hc
    refine ⟨fun _ ↦ ⟨hb, fun ha ↦ ?_⟩, fun h ↦ absurd hk h⟩
    rw [ha, hb, add_zero, mul_zero] at h1
    exact zero_ne_one h1
  · simp only [hk, ↓reduceIte] at h0 h1
    refine ⟨fun h ↦ absurd h hk, fun _ ↦ ⟨?_, fun hb ↦ ?_⟩⟩
    · have hc : c ≠ 0 := by rintro hc; rw [hc, zero_mul] at h1; exact zero_ne_one h1
      have : c * a k = 0 := by linear_combination h1 - h0
      exact (mul_eq_zero.mp this).resolve_left hc
    · rw [hb, mul_zero] at h0
      exact zero_ne_one h0

end Match

/-! ## Vertex monomials modulo the declared relation -/

section Vertex

/-- One summand of a cube pullback as a product over all slots. -/
private theorem hrd_T (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) * ∏ k ∈ Sᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) =
      ∏ k, (C (if k ∈ S then (μ k).1 else (μ k).2.2.1) * X k +
        C (if k ∈ S then (μ k).2.1 else (μ k).2.2.2) : MvPolynomial (Fin 8) K) := by
  rw [← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [hk]
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_compl.mp hk)]

/-- The `ParOrbit` core: a vertex monomial in the parity orbit of a vertex monomial has the same
support. -/
private theorem hrd_eq_of_pull {S T : Finset (Fin 8)} (hS : VertexSupp S) (hT : VertexSupp T)
    {κ : K} {A B : K × K × K × K} (hA : gdet A ≠ 0) (hB : gdet B ≠ 0)
    (h : mono T = C κ * cubePull (mono S) (parMu A B)) : T = S := by
  rw [cubePull_mono, hrd_T] at h
  have H := affine_prod_eq_mono h.symm
  set a : Fin 8 → K := fun k ↦ if k ∈ S then (parMu A B k).1 else (parMu A B k).2.2.1 with ha
  set b : Fin 8 → K := fun k ↦ if k ∈ S then (parMu A B k).2.1 else (parMu A B k).2.2.2 with hb
  have hiff : ∀ k, (k ∈ T ↔ a k ≠ 0) ∧ (k ∈ T ↔ b k = 0) := fun k ↦ by
    obtain ⟨h1, h2⟩ := H k
    by_cases hk : k ∈ T
    · exact ⟨iff_of_true hk (h1 hk).2, iff_of_true hk (h1 hk).1⟩
    · exact ⟨iff_of_false hk (not_not.mpr (h2 hk).1), iff_of_false hk (h2 hk).2⟩
  obtain ⟨uA, vA, wA, zA⟩ := A
  obtain ⟨uB, vB, wB, zB⟩ := B
  simp only [gdet] at hA hB
  -- odd slots: slot 7
  have h7 := (hiff 7)
  have hb7 : b 7 = vB := by simp [hb, hS.1, parMu]
  have ha7 : a 7 = uB := by simp [ha, hS.1, parMu]
  have hvB : vB = 0 := hb7 ▸ (h7.2.mp hT.1)
  have huB : uB ≠ 0 := ha7 ▸ (h7.1.mp hT.1)
  have hzB : zB ≠ 0 := by rintro rfl; apply hB; simp [hvB]
  -- even slots: slot 4
  have h4 := (hiff 4)
  have ha4 : a 4 = wA := by simp [ha, hS.2.1, parMu]
  have hwA : wA = 0 := by
    have := h4.1.not.mp hT.2.1
    rw [ha4] at this; exact not_not.mp this
  have huA : uA ≠ 0 := by rintro rfl; apply hA; simp [hwA]
  ext k
  have hk := hiff k
  fin_cases k
  · rw [hk.1]; by_cases h0 : (0 : Fin 8) ∈ S <;> simp [ha, h0, parMu, huA, hwA]
  · rw [hk.2]; by_cases h0 : (1 : Fin 8) ∈ S <;> simp [hb, h0, parMu, hvB, hzB]
  · rw [hk.2]; by_cases h0 : (2 : Fin 8) ∈ S <;> simp [hb, h0, parMu, hvB, hzB]
  · rw [hk.2]; by_cases h0 : (3 : Fin 8) ∈ S <;> simp [hb, h0, parMu, hvB, hzB]
  · rw [hk.1]; by_cases h0 : (4 : Fin 8) ∈ S <;> simp [ha, h0, parMu, huA, hwA]
  · rw [hk.1]; by_cases h0 : (5 : Fin 8) ∈ S <;> simp [ha, h0, parMu, huA, hwA]
  · rw [hk.1]; by_cases h0 : (6 : Fin 8) ∈ S <;> simp [ha, h0, parMu, huA, hwA]
  · rw [hk.2]; by_cases h0 : (7 : Fin 8) ∈ S <;> simp [hb, h0, parMu, hvB, hzB]

/-- **Vertex monomials modulo the declared relation** (`K` infinite): for vertex supports `S, T`,
`X_S` and `X_T` are declared-equivalent iff `T = S` or `T = ρ S` (`ρ = Symmetry.gen 2`).
Project-local. One kind of the reducible list (monomial content); not a classification of
reducible forms, not a BHCC statement. -/
theorem u0DeclEquiv_mono_iff [Infinite K] {S T : Finset (Fin 8)} (hS : VertexSupp S)
    (hT : VertexSupp T) :
    U0DeclEquiv (evalP (mono S : MvPolynomial (Fin 8) K)) (evalP (mono T)) ↔
      T = S ∨ T = S.image (Symmetry.gen 2) := by
  constructor
  · intro h
    obtain ⟨κ, -, e, A, B, hA, hB, hP⟩ := parOrbit_of_u0DeclEquiv (polyMA_mono S)
      (polyMA_mono T) h
    cases e
    · exact Or.inl (hrd_eq_of_pull hS hT hA hB hP)
    · rw [Bool.cond_true, rename_mono] at hP
      exact Or.inr (hrd_eq_of_pull (hrd_vertexSupp_image hS) hT hA hB hP)
  · rintro (rfl | rfl)
    · exact Relation.EqvGen.refl _
    · refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_mono S),
        multiAffine_evalP (polyMA_mono _), Or.inr (Or.inr (Or.inl ?_))⟩
      rw [evalP_rename_gen_two, rename_mono]

/-- **The quadratic vertex monomials: three classes** (`K` infinite): for `u, v ∈ {0,1,2,3}`,
`X_u X₇` and `X_v X₇` are declared-equivalent iff `v = u` or `v = ρ u`. Project-local; not a
BHCC statement. -/
theorem u0DeclEquiv_X_mul_X_seven_iff [Infinite K] {u v : Fin 8}
    (hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) (hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) :
    U0DeclEquiv (evalP (X u * X 7 : MvPolynomial (Fin 8) K)) (evalP (X v * X 7)) ↔
      v = u ∨ v = Symmetry.gen 2 u := by
  have hm : ∀ w : Fin 8, w ≠ 7 → (X w * X 7 : MvPolynomial (Fin 8) K) = mono {w, 7} :=
    fun w hw ↦ by rw [mono, prod_pair hw]
  have hu7 : u ≠ 7 := by rcases hu with rfl | rfl | rfl | rfl <;> decide
  have hv7 : v ≠ 7 := by rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hV : ∀ w : Fin 8, (w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) → VertexSupp {w, 7} := by
    rintro w (rfl | rfl | rfl | rfl) <;> unfold VertexSupp <;> decide
  rw [hm u hu7, hm v hv7, u0DeclEquiv_mono_iff (hV u hu) (hV v hv)]
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- **Vertex monomials agree generically** (`K` infinite): for a vertex support `S`, the cube
equation `X_S = 0` has generic agreement. Project-local; the vertex criterion with content
`X_{S \ {7}}`, which only uses slots `0, 1, 2, 3`. Not a classification, not a BHCC statement. -/
theorem genericAgree_mono [Infinite K] {S : Finset (Fin 8)} (hS : VertexSupp S) :
    GenericAgree (evalP (mono S : MvPolynomial (Fin 8) K)) := by
  set G : (Fin 8 → K) → K := fun f ↦ ∏ k ∈ S.erase 7, f k with hGdef
  have key : evalP (mono S : MvPolynomial (Fin 8) K) =
      fun f ↦ G f * (0 + linear (Pi.single 7 1) f) := by
    funext f
    rw [evalP, mono, ← mul_prod_erase S _ hS.1]
    simp [G, linear, mul_comm]
  have hG7 : ∀ f y, G (update f 7 y) = G f := fun f y ↦
    prod_congr rfl fun k hk ↦ update_of_ne (ne_of_mem_erase hk) _ _
  have hGF : MultiAffine fun f ↦ G f * (0 + linear (Pi.single 7 1) f) :=
    key ▸ multiAffine_evalP (polyMA_mono S)
  rw [key, genericAgree_mul_affine_iff 0 _ hG7 hGF]
  refine ⟨by simp, by simp [RankOne], ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩, ?_⟩
  have hf : ∀ e f g : K, G (face 1 1 1 1 e f g) ≠ 0 := fun e f g ↦ by
    show ∏ k ∈ S.erase 7, face 1 1 1 1 e f g k ≠ 0
    rw [prod_eq_one]
    · exact one_ne_zero
    · intro k hk
      have h7 := ne_of_mem_erase hk
      have hkS := mem_of_mem_erase hk
      obtain ⟨-, h4, h5, h6⟩ := hS
      fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd hkS h4
      · exact absurd hkS h5
      · exact absurd hkS h6
      · exact absurd rfl h7
  exact ⟨hf _ _ _, hf _ _ _, hf _ _ _, hf _ _ _, hf _ _ _, hf _ _ _, hf _ _ _, hf _ _ _⟩

end Vertex

end

end IntegrableSystems.CubeType.HomRedDecl
