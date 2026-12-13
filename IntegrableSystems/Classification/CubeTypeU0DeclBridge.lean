module

public import IntegrableSystems.Classification.CubeTypeU0SpanIff
public import IntegrableSystems.Classification.CubeTypeN2Symmetry
public import IntegrableSystems.Classification.CubeTypeGenericAgreeTransport
public import IntegrableSystems.Classification.CubeTypeGauge
public import IntegrableSystems.Classification.CubeTypeN2Cover
public import IntegrableSystems.Classification.MultiaffineInterpolation

/-!
# The declared O2 relation as polynomial pullbacks

Between evaluations of multi-affine polynomials `P ∈ K[X₀, …, X₇]`, each declared O2 step
(nonzero scalar, witnessed common Möbius map, the reversal `ρ = Symmetry.gen 2`, the admitted
checkerboard twist) is a per-vertex pullback `cubePull P μ` with all slot determinants nonzero,
or the renaming by `ρ`.

* `cubePull`: the cube analogue of `quadPull`; `eval_cubePull`, `cubePull_id`,
  `u0Transl_eq_cubePull`, `C_mul_eq_cubePull`, `polyMA_cubePull`.
* `U0DeclStep`, `U0DeclEquiv`: the declared step relation and its generated equivalence.
* `u0DeclStep_polynomial`: each declared step between polynomial cube equations is a
  pullback or a renaming.

Scope: infrastructure only. Not a classification of the (1a) strata modulo `G`, no statement
in total degree `≥ 3`, not N2/O2-complete, not a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — cube pullbacks -/

section CubePull

/-- **Cube pullback** `∑_S P_S ∏_{k∈S}(u_k X_k + v_k) ∏_{k∉S}(w_k X_k + z_k)`, with
`μ k = (u_k, v_k, w_k, z_k)` and `P_S` the squarefree coefficients of `P`. Project-local: the
eight-slot analogue of `quadPull`. -/
def cubePull (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    MvPolynomial (Fin 8) K :=
  ∑ S : Finset (Fin 8), C (P.coeff (Multiaffine.squarefreeExponent S)) *
    (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) * ∏ k ∈ Sᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2)

/-- **Evaluation of a cube pullback** is the coefficient form `homogC` at the pulled-back
pairs. Project-local. -/
theorem eval_cubePull (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K)
    (x : Fin 8 → K) :
    eval x (cubePull P μ) =
      homogC (fun S ↦ P.coeff (Multiaffine.squarefreeExponent S))
        (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) := by
  simp only [cubePull, homogC, map_sum, map_mul, map_prod, map_add, eval_C, eval_X, mul_assoc]

/-- **The identity pullback** of a multi-affine polynomial is itself. Project-local. -/
theorem cubePull_id {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    cubePull P (fun _ ↦ (1, 0, 0, 1)) = P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [cubePull, Multiaffine.polynomial, Multiaffine.recover]

/-- **The common translation is a cube pullback**. Project-local. -/
theorem u0Transl_eq_cubePull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (t : K) :
    u0Transl t P = cubePull P (fun _ ↦ (1, t, 0, 1)) := by
  conv_lhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [u0Transl, cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

/-- Diagonal scalings `(w_k, 0, 0, w_k)` pull out the product of the weights. -/
private theorem udb_cubePull_diag (P : MvPolynomial (Fin 8) K) (w : Fin 8 → K) :
    cubePull P (fun k ↦ (w k, 0, 0, w k)) = C (∏ k, w k) * cubePull P (fun _ ↦ (1, 0, 0, 1)) := by
  simp only [cubePull, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [C_0, add_zero, zero_mul, zero_add, C_1, one_mul, prod_mul_distrib, prod_const_one,
    mul_one]
  rw [← prod_mul_prod_compl S w, map_mul, map_prod, map_prod]
  ring

/-- **Nonzero scalars are cube pullbacks** (slot `0` scaled by `κ`). Project-local. -/
theorem C_mul_eq_cubePull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (κ : K) :
    C κ * P = cubePull P (Function.update (fun _ ↦ (1, 0, 0, 1)) 0 (κ, 0, 0, κ)) := by
  have hμ : (Function.update (fun _ ↦ (1, 0, 0, 1)) 0 (κ, 0, 0, κ) :
      Fin 8 → K × K × K × K) = fun k ↦ (Function.update (fun _ ↦ (1 : K)) 0 κ k, 0, 0,
        Function.update (fun _ ↦ (1 : K)) 0 κ k) := by
    funext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [hμ, udb_cubePull_diag, cubePull_id hP]
  congr 2
  rw [Fintype.prod_eq_single 0 fun k hk ↦ by simp [Function.update_of_ne hk]]
  simp

/-- Degree bound for a product of one-variable factors. -/
private theorem udb_degreeOf_prod_le (v : Fin 8) (T : Finset (Fin 8))
    (g : Fin 8 → MvPolynomial (Fin 8) K) (hg : ∀ k, (g k).degreeOf v ≤ if k = v then 1 else 0) :
    (∏ k ∈ T, g k).degreeOf v ≤ if v ∈ T then 1 else 0 := by
  refine (degreeOf_prod_le v T g).trans ?_
  refine (sum_le_sum fun k _ ↦ hg k).trans ?_
  rw [sum_ite_eq']

/-- Degree bound for an affine one-variable factor. -/
private theorem udb_degreeOf_affine (v k : Fin 8) (a b : K) :
    (C a * X k + C b : MvPolynomial (Fin 8) K).degreeOf v ≤ if k = v then 1 else 0 := by
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v a).trans ?_
  rw [degreeOf_X]
  by_cases h : v = k
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Cube pullbacks are multi-affine**, for every polynomial and every `μ`. Project-local. -/
theorem polyMA_cubePull (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    PolyMA (cubePull P μ) := by
  intro v
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_mul_le v _ _).trans ?_
  have h1 := (degreeOf_C_mul_le (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) v
    (P.coeff (Multiaffine.squarefreeExponent S))).trans
    (udb_degreeOf_prod_le v S _ fun k ↦ udb_degreeOf_affine v k _ _)
  have h2 := udb_degreeOf_prod_le v Sᶜ _ fun k ↦ udb_degreeOf_affine v k (μ k).2.2.1 (μ k).2.2.2
  have h3 : (if v ∈ S then 1 else 0) + (if v ∈ Sᶜ then 1 else 0) = 1 := by
    by_cases hv : v ∈ S <;> simp [hv]
  omega

end CubePull

/-! ## Project-local Mathlib supplement — the declared step relation -/

section Decl

/-- **One declared O2 step** between multi-affine cube equations: a nonzero scalar, a witnessed
common Möbius map (`GaugeRelG` on the homogenizations with a pole-avoiding witness), the
reversal `ρ = Symmetry.gen 2`, or the admitted checkerboard twist (with `Q` of parity
`ε ≠ 0`). Staggered gauges are not included. Project-local; not a classification. -/
def U0DeclStep (Q Q' : (Fin 8 → K) → K) : Prop :=
  MultiAffine Q ∧ MultiAffine Q' ∧
    ((∃ κ : K, κ ≠ 0 ∧ Q' = fun f ↦ κ * Q f) ∨
      (∃ a b c d : K, a * d - b * c ≠ 0 ∧ GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q') ∧
        ∃ v, MobiusPoleWitness Q a c v) ∨
      (Q' = fun f ↦ Q (f ∘ Symmetry.gen 2)) ∨
      (Q' = twist checkerboard Q ∧ ∃ ε : K, ε ≠ 0 ∧ ∀ f, Q (fun j ↦ -f j) = ε * Q f))

/-- **The declared O2 relation**: the equivalence relation generated by `U0DeclStep`.
Project-local. -/
def U0DeclEquiv : ((Fin 8 → K) → K) → ((Fin 8 → K) → K) → Prop :=
  Relation.EqvGen U0DeclStep

/-- `1 - X k` as an affine one-variable factor. -/
private theorem udb_one_sub_X (k : Fin 8) :
    (1 - X k : MvPolynomial (Fin 8) K) = C (-1) * X k + C 1 := by
  rw [map_neg, C_1]; ring

/-- **Every multi-affine function is the evaluation of a multi-affine polynomial** (its
Boolean homogenization at `n = X`, `d = 1`). Project-local. -/
theorem exists_polyMA_evalP_of_multiAffine {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) :
    ∃ P, PolyMA P ∧ evalP P = Q := by
  refine ⟨homog (A := MvPolynomial (Fin 8) K) Q X 1, ?_, ?_⟩
  · intro v
    refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    rw [algebraMap_eq]
    refine (degreeOf_C_mul_le _ v _).trans ((degreeOf_mul_le v _ _).trans ?_)
    have h1 := udb_degreeOf_prod_le (K := K) v S X fun k ↦ by
      rw [degreeOf_X]
      by_cases h : v = k
      · subst h; simp
      · simp [h, Ne.symm h]
    have h2 := udb_degreeOf_prod_le (K := K) v Sᶜ (fun k ↦ (1 : Fin 8 → MvPolynomial (Fin 8) K) k - X k)
      fun k ↦ by
        rw [Pi.one_apply, udb_one_sub_X]
        exact udb_degreeOf_affine v k _ _
    have h3 : (if v ∈ S then 1 else 0) + (if v ∈ Sᶜ then 1 else 0) = 1 := by
      by_cases hv : v ∈ S <;> simp [hv]
    omega
  · funext f
    rw [evalP, ← homog_one hQ f]
    simp [homog, map_sum, map_mul, map_prod, map_sub, algebraMap_eq]

/-- The evaluation of a multi-affine polynomial is the residual of its recovered coefficients. -/
private theorem udb_evalP_eq_residual {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    evalP P = Multiaffine.residual (Multiaffine.recover P) := by
  funext f
  rw [evalP, ← Multiaffine.eval_polynomial, Multiaffine.polynomial_recover P hP]

/-- **A gauge relation between multi-affine polynomial cube equations is a common cube
pullback**, over an infinite field. Project-local. -/
theorem eq_cubePull_of_gaugeRelG [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') {a b c d : K}
    (hg : GaugeRelG a b c d (homog (A := K) (evalP P)) (homog (A := K) (evalP P'))) :
    P' = cubePull P (fun _ ↦ (a, b, c, d)) := by
  refine MvPolynomial.funext fun x ↦ ?_
  have h1 : eval x P' = homog (A := K) (evalP P') x 1 :=
    (homog_one (multiAffine_evalP hP') x).symm
  rw [h1, hg x 1, udb_evalP_eq_residual hP, homog_residual, eval_cubePull]
  simp [Multiaffine.recover]

/-- **A value twist of a polynomial cube equation is a cube pullback** `(χ_k, 0, 0, 1)`.
Project-local. -/
theorem twist_evalP_eq_evalP_cubePull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (χ : Fin 8 → K) : twist χ (evalP P) = evalP (cubePull P (fun k ↦ (χ k, 0, 0, 1))) := by
  funext f
  rw [twist, evalP, evalP, eval_cubePull]
  conv_lhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [homogC, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

/-- **The reversal on a polynomial cube equation is a renaming**. Project-local. -/
theorem evalP_rename_gen_two (P : MvPolynomial (Fin 8) K) :
    (fun f ↦ evalP P (f ∘ Symmetry.gen 2)) = evalP (rename (Symmetry.gen 2) P) := by
  funext f
  simp [evalP, eval_rename]

/-- Over an infinite field, `evalP` is injective. -/
private theorem udb_eq_of_evalP_eq [Infinite K] {P Q : MvPolynomial (Fin 8) K}
    (h : evalP P = evalP Q) : P = Q :=
  MvPolynomial.funext fun x ↦ congrFun h x

/-- **Each declared step between polynomial cube equations is a cube pullback with nonzero slot
determinants, or the renaming by `ρ = Symmetry.gen 2`**, over an infinite field. Project-local;
not a classification statement. -/
theorem u0DeclStep_polynomial [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') (h : U0DeclStep (evalP P) (evalP P')) :
    (∃ μ : Fin 8 → K × K × K × K,
        (∀ k, (μ k).1 * (μ k).2.2.2 - (μ k).2.1 * (μ k).2.2.1 ≠ 0) ∧ P' = cubePull P μ) ∨
      P' = rename (Symmetry.gen 2) P := by
  obtain ⟨-, -, hκ | hg | hr | ht⟩ := h
  · obtain ⟨κ, hκ0, hκ⟩ := hκ
    refine Or.inl ⟨Function.update (fun _ ↦ (1, 0, 0, 1)) 0 (κ, 0, 0, κ), fun k ↦ ?_, ?_⟩
    · by_cases hk : k = 0
      · subst hk; simpa using mul_ne_zero hκ0 hκ0
      · simp [Function.update_of_ne hk]
    · rw [← C_mul_eq_cubePull hP]
      refine udb_eq_of_evalP_eq ?_
      rw [hκ]
      funext f
      simp [evalP]
  · obtain ⟨a, b, c, d, hΔ, hg, -⟩ := hg
    exact Or.inl ⟨fun _ ↦ (a, b, c, d), fun _ ↦ hΔ, eq_cubePull_of_gaugeRelG hP hP' hg⟩
  · exact Or.inr (udb_eq_of_evalP_eq (hr.trans (evalP_rename_gen_two P)))
  · obtain ⟨ht, -⟩ := ht
    refine Or.inl ⟨fun k ↦ (checkerboard k, 0, 0, 1), fun k ↦ ?_,
      udb_eq_of_evalP_eq (ht.trans (twist_evalP_eq_evalP_cubePull hP _))⟩
    fin_cases k <;> simp [checkerboard]

end Decl

end

end IntegrableSystems.CubeType
