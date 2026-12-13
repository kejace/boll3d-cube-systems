module

public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace
public import IntegrableSystems.Classification.CubeTypeHomRedDecl

/-!
# The vertex kernel with linear lower content modulo the declared relation

Blueprint chapter `Classification_CubeTypeHomRedVertex` (queue Q18).

* `vertexLin`, `LowerLin`, `VLOrbit`: the quadrics `X₇ · L` with `L = ∑_{s ≤ 3} a_s X_s` having at
  least two nonzero coefficients, and the four-element orbit (scalar, checkerboard sign `χ`,
  reversal `ρ = Symmetry.gen 2`).
* `polyMA_vertexLin`, `rename_vertexLin`, `lowerLin_chi`, `lowerLin_rho`, `lowerLin_smul`,
  `signHom_vertexLin`, `twist_vertexLin`: elementary facts.
* `cubePull_vertexLin`, `antiLin`, `cubePull_vertexLin_diag`, `cubePull_vertexLin_anti`: the
  pullback by a common slot datum, and its diagonal and anti-diagonal shapes.
* `signHom_pull_vertexLin`: sign-homogeneous pullbacks are diagonal or anti-diagonal
  (characteristic zero).
* `lowerLin_of_vlOrbit`, `vlFamily`, `polyMA_of_vlFamily`, `twistClosed_vlFamily`,
  `u0DeclEquiv_vertexLin_iff`: the family is twist-closed and two such quadrics are
  declared-equivalent iff their coefficient vectors are in one `VLOrbit` (characteristic zero).
* `genericAgree_vertexLin`: over an infinite field `X₇ · L` has generic agreement for any nonzero
  lower linear `L`.

Scope: one kind of the reducible list (vertex kernel `X₇`, linear content on slots `0–3`, at least
two nonzero coefficients). Not a classification of reducible forms, not a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedVertex

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedDecl (mono cubePull_mono polyMA_mono)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — vertex quadrics with linear lower content -/

section Basic

/-- **The vertex quadric** `X₇ · ∑_s a_s X_s`. Project-local (Q18 reducible list). -/
def vertexLin (a : Fin 8 → K) : MvPolynomial (Fin 8) K := X 7 * linPoly a

/-- **Linear lower content**: `a₄ = a₅ = a₆ = a₇ = 0` and two distinct nonzero coefficients.
Project-local. -/
def LowerLin (a : Fin 8 → K) : Prop :=
  a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ ∃ u v : Fin 8, u ≠ v ∧ a u ≠ 0 ∧ a v ≠ 0

/-- **The four-element orbit** of a coefficient vector: a nonzero scalar times `a`, `χ a`,
`a ∘ ρ` or `χ (a ∘ ρ)` (`χ = checkerboard`, `ρ = Symmetry.gen 2`). Project-local. -/
def VLOrbit (a b : Fin 8 → K) : Prop :=
  ∃ t : K, t ≠ 0 ∧ ((b = fun s ↦ t * a s) ∨ (b = fun s ↦ t * (checkerboard s * a s)) ∨
    (b = fun s ↦ t * a (Symmetry.gen 2 s)) ∨
    (b = fun s ↦ t * (checkerboard s * a (Symmetry.gen 2 s))))

private theorem hrv_rho_rho (k : Fin 8) : Symmetry.gen 2 (Symmetry.gen 2 k) = k := by
  fin_cases k <;> rfl

private theorem hrv_chi_rho (k : Fin 8) :
    (checkerboard (Symmetry.gen 2 k) : K) = checkerboard k := by
  fin_cases k <;> simp [checkerboard, Symmetry.gen, Symmetry.genFun]

private theorem hrv_chi_sq (k : Fin 8) : (checkerboard k : K) * checkerboard k = 1 := by
  fin_cases k <;> simp [checkerboard]

private theorem hrv_chi_ne_zero (k : Fin 8) : (checkerboard k : K) ≠ 0 := by
  fin_cases k <;> simp [checkerboard]

private theorem hrv_mono_pair (s : Fin 8) (hs : s ≠ 7) :
    (mono {s, 7} : MvPolynomial (Fin 8) K) = X s * X 7 := by
  rw [mono, prod_pair hs]

/-- The seven-term expansion of `vertexLin a` when `a₇ = 0`. -/
private theorem hrv_vertexLin_seven {a : Fin 8 → K} (h7 : a 7 = 0) :
    vertexLin a = C (a 0) * mono {0, 7} + C (a 1) * mono {1, 7} + C (a 2) * mono {2, 7} +
      C (a 3) * mono {3, 7} + C (a 4) * mono {4, 7} + C (a 5) * mono {5, 7} +
      C (a 6) * mono {6, 7} := by
  rw [hrv_mono_pair 0 (by decide), hrv_mono_pair 1 (by decide), hrv_mono_pair 2 (by decide),
    hrv_mono_pair 3 (by decide), hrv_mono_pair 4 (by decide), hrv_mono_pair 5 (by decide),
    hrv_mono_pair 6 (by decide)]
  simp only [vertexLin, linPoly, Fin.sum_univ_eight, h7, map_zero, zero_mul, add_zero]
  ring

/-- The four-term expansion of `vertexLin a` with lower content. -/
private theorem hrv_vertexLin_four {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) :
    vertexLin a = C (a 0) * mono {0, 7} + C (a 1) * mono {1, 7} + C (a 2) * mono {2, 7} +
      C (a 3) * mono {3, 7} := by
  rw [hrv_vertexLin_seven h7, h4, h5, h6]
  simp

private theorem hrv_polyMA_add {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P + Q) := fun v ↦ (degreeOf_add_le v P Q).trans (max_le (hP v) (hQ v))

private theorem hrv_polyMA_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)

/-- **Vertex quadrics are multi-affine** when `a₇ = 0`. Project-local. -/
theorem polyMA_vertexLin {a : Fin 8 → K} (h7 : a 7 = 0) : PolyMA (vertexLin a) := by
  rw [hrv_vertexLin_seven h7]
  have hm := fun (c : K) (S : Finset (Fin 8)) ↦ hrv_polyMA_C_mul (polyMA_mono (K := K) S) c
  exact hrv_polyMA_add (hrv_polyMA_add (hrv_polyMA_add (hrv_polyMA_add (hrv_polyMA_add
    (hrv_polyMA_add (hm _ _) (hm _ _)) (hm _ _)) (hm _ _)) (hm _ _)) (hm _ _)) (hm _ _)

/-- **Renaming by the reversal** `ρ = Symmetry.gen 2`: `rename ρ (vertexLin a) = vertexLin (a ∘ ρ)`.
Project-local. -/
theorem rename_vertexLin (a : Fin 8 → K) :
    rename (Symmetry.gen 2) (vertexLin a) = vertexLin fun s ↦ a (Symmetry.gen 2 s) := by
  simp [vertexLin, linPoly, Fin.sum_univ_eight, Symmetry.gen, Symmetry.genFun]
  ring

/-- **`LowerLin` is preserved by the checkerboard sign**. Project-local. -/
theorem lowerLin_chi {a : Fin 8 → K} (ha : LowerLin a) :
    LowerLin fun s ↦ checkerboard s * a s := by
  obtain ⟨h4, h5, h6, h7, u, v, huv, hu, hv⟩ := ha
  exact ⟨by simp [h4], by simp [h5], by simp [h6], by simp [h7], u, v, huv,
    mul_ne_zero (hrv_chi_ne_zero u) hu, mul_ne_zero (hrv_chi_ne_zero v) hv⟩

/-- **`LowerLin` is preserved by the reversal** `a ↦ a ∘ ρ`. Project-local. -/
theorem lowerLin_rho {a : Fin 8 → K} (ha : LowerLin a) :
    LowerLin fun s ↦ a (Symmetry.gen 2 s) := by
  obtain ⟨h4, h5, h6, h7, u, v, huv, hu, hv⟩ := ha
  refine ⟨?_, ?_, ?_, ?_, Symmetry.gen 2 u, Symmetry.gen 2 v,
    (Symmetry.gen 2).injective.ne huv, ?_, ?_⟩
  · exact h6
  · exact h5
  · exact h4
  · exact h7
  · show a (Symmetry.gen 2 (Symmetry.gen 2 u)) ≠ 0
    rwa [hrv_rho_rho]
  · show a (Symmetry.gen 2 (Symmetry.gen 2 v)) ≠ 0
    rwa [hrv_rho_rho]

/-- **`LowerLin` is preserved by nonzero scalars**. Project-local. -/
theorem lowerLin_smul {a : Fin 8 → K} (ha : LowerLin a) {t : K} (ht : t ≠ 0) :
    LowerLin fun s ↦ t * a s := by
  obtain ⟨h4, h5, h6, h7, u, v, huv, hu, hv⟩ := ha
  exact ⟨by simp [h4], by simp [h5], by simp [h6], by simp [h7], u, v, huv,
    mul_ne_zero ht hu, mul_ne_zero ht hv⟩

/-- **Vertex quadrics are sign-homogeneous** (`ε = 1`; they are homogeneous of degree two).
Project-local. -/
theorem signHom_vertexLin (a : Fin 8 → K) : SignHom (evalP (vertexLin a)) := by
  refine ⟨1, fun f ↦ ?_⟩
  simp [evalP, vertexLin, linPoly, Fin.sum_univ_eight]
  ring

/-- **The checkerboard twist of a vertex quadric** is the vertex quadric of `-χ a`. Project-local. -/
theorem twist_vertexLin (a : Fin 8 → K) :
    twist checkerboard (evalP (vertexLin a)) =
      evalP (vertexLin fun s ↦ -(checkerboard s * a s)) := by
  funext f
  simp [twist, evalP, vertexLin, linPoly, Fin.sum_univ_eight, checkerboard]
  ring

end Basic

/-! ## Project-local Mathlib supplement — pullbacks of vertex quadrics -/

section Pull

private theorem hrv_cubePull_add (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp only [cubePull, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [MvPolynomial.coeff_add, C_add]
  ring

private theorem hrv_cubePull_mono_const (S : Finset (Fin 8)) (g : K × K × K × K) :
    cubePull (mono S) (fun _ ↦ g) =
      ∏ k, (if k ∈ S then C g.1 * X k + C g.2.1 else C g.2.2.1 * X k + C g.2.2.2) := by
  rw [cubePull_mono, ← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [hk]
  · exact prod_congr rfl fun k hk ↦ by simp [mem_compl.mp hk]

/-- **The pullback of a vertex quadric** by a common slot datum `(α, β, γ, δ)`, for
`a₄ = a₅ = a₆ = a₇ = 0`: `(α X₇ + β) · ∑_{s ≤ 3} a_s (α X_s + β) ∏_{t ≤ 3, t ≠ s} (γ X_t + δ) ·
∏_{k ∈ {4,5,6}} (γ X_k + δ)`. Any field. Project-local. -/
theorem cubePull_vertexLin {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) (α β γ δ : K) :
    cubePull (vertexLin a) (fun _ ↦ (α, β, γ, δ)) =
      (C α * X 7 + C β) *
        (C (a 0) * ((C α * X 0 + C β) * (C γ * X 1 + C δ) * (C γ * X 2 + C δ) *
            (C γ * X 3 + C δ)) +
          C (a 1) * ((C γ * X 0 + C δ) * (C α * X 1 + C β) * (C γ * X 2 + C δ) *
            (C γ * X 3 + C δ)) +
          C (a 2) * ((C γ * X 0 + C δ) * (C γ * X 1 + C δ) * (C α * X 2 + C β) *
            (C γ * X 3 + C δ)) +
          C (a 3) * ((C γ * X 0 + C δ) * (C γ * X 1 + C δ) * (C γ * X 2 + C δ) *
            (C α * X 3 + C β))) *
        ((C γ * X 4 + C δ) * (C γ * X 5 + C δ) * (C γ * X 6 + C δ)) := by
  rw [hrv_vertexLin_four h4 h5 h6 h7]
  simp only [hrv_cubePull_add, cubePull_C_mul, hrv_cubePull_mono_const, Fin.prod_univ_eight]
  simp
  ring

/-- **The anti-diagonal shape** `X₄ X₅ X₆ · ∑_{s ≤ 3} a_s ∏_{t ≤ 3, t ≠ s} X_t`. Project-local
(shape (ii) of `signHom_pull_vertexLin`). -/
def antiLin (a : Fin 8 → K) : MvPolynomial (Fin 8) K :=
  X 4 * X 5 * X 6 * (C (a 0) * (X 1 * X 2 * X 3) + C (a 1) * (X 0 * X 2 * X 3) +
    C (a 2) * (X 0 * X 1 * X 3) + C (a 3) * (X 0 * X 1 * X 2))

/-- **Diagonal pullback**: `cubePull (vertexLin a) (α, 0, 0, δ) = α² δ⁶ · vertexLin a` for lower
content. Project-local. -/
theorem cubePull_vertexLin_diag {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) (α δ : K) :
    cubePull (vertexLin a) (fun _ ↦ (α, 0, 0, δ)) = C (α ^ 2 * δ ^ 6) * vertexLin a := by
  rw [cubePull_vertexLin h4 h5 h6 h7, hrv_vertexLin_four h4 h5 h6 h7,
    hrv_mono_pair 0 (by decide), hrv_mono_pair 1 (by decide), hrv_mono_pair 2 (by decide),
    hrv_mono_pair 3 (by decide)]
  simp only [map_zero, map_mul, map_pow, zero_mul, add_zero, zero_add]
  ring

/-- **Anti-diagonal pullback**: `cubePull (vertexLin a) (0, β, γ, 0) = β² γ⁶ · antiLin a` for
lower content. Project-local. -/
theorem cubePull_vertexLin_anti {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) (β γ : K) :
    cubePull (vertexLin a) (fun _ ↦ (0, β, γ, 0)) = C (β ^ 2 * γ ^ 6) * antiLin a := by
  rw [cubePull_vertexLin h4 h5 h6 h7, antiLin]
  simp only [map_zero, map_mul, map_pow, zero_mul, add_zero, zero_add]
  ring

/-- Squarefree coefficients of a vertex quadric with lower content. -/
private theorem hrv_coeff_vertexLin {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0)
    (h6 : a 6 = 0) (h7 : a 7 = 0) (S : Finset (Fin 8)) :
    (vertexLin a).coeff (Multiaffine.squarefreeExponent S) =
      (if ({0, 7} : Finset (Fin 8)) = S then a 0 else 0) +
        (if ({1, 7} : Finset (Fin 8)) = S then a 1 else 0) +
        (if ({2, 7} : Finset (Fin 8)) = S then a 2 else 0) +
        (if ({3, 7} : Finset (Fin 8)) = S then a 3 else 0) := by
  rw [hrv_vertexLin_four h4 h5 h6 h7]
  simp only [mono, Multiaffine.prod_X_eq_monomial, C_mul_monomial, MvPolynomial.coeff_add,
    coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, mul_one]

private theorem hrv_low_cases {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) {u : Fin 8} (hu : a u ≠ 0) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd h4 hu
  · exact absurd h5 hu
  · exact absurd h6 hu
  · exact absurd h7 hu

private theorem hrv_coeff_pair {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) {u : Fin 8} (hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) :
    (vertexLin a).coeff (Multiaffine.squarefreeExponent {u, 7}) = a u := by
  rw [hrv_coeff_vertexLin h4 h5 h6 h7]
  rcases hu with rfl | rfl | rfl | rfl <;> simp (config := { decide := true })

private theorem hrv_absent {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) (S : Finset (Fin 8)) (hS : (4 : Fin 8) ∈ S) :
    (vertexLin a).coeff (Multiaffine.squarefreeExponent S) = 0 := by
  have n : ∀ s : Fin 8, s ≠ 4 → ({s, 7} : Finset (Fin 8)) ≠ S := fun s hs h ↦ by
    subst h
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with h | h
    · exact hs h.symm
    · exact absurd h (by decide)
  rw [hrv_coeff_vertexLin h4 h5 h6 h7, if_neg (n 0 (by decide)), if_neg (n 1 (by decide)),
    if_neg (n 2 (by decide)), if_neg (n 3 (by decide))]
  simp

/-- The slot product of the coefficient formula of `coeff_cubePull`. -/
private def hrvPi (μ : Fin 8 → K × K × K × K) (S T : Finset (Fin 8)) : K :=
  ∏ k, (if k ∈ S then (if k ∈ T then (μ k).1 else (μ k).2.1)
    else (if k ∈ T then (μ k).2.2.1 else (μ k).2.2.2))

private theorem hrv_coeff_pull {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) (μ : Fin 8 → K × K × K × K) (T : Finset (Fin 8)) :
    (cubePull (vertexLin a) μ).coeff (Multiaffine.squarefreeExponent T) =
      a 0 * hrvPi μ {0, 7} T + a 1 * hrvPi μ {1, 7} T + a 2 * hrvPi μ {2, 7} T +
        a 3 * hrvPi μ {3, 7} T := by
  rw [coeff_cubePull]
  simp only [hrv_coeff_vertexLin h4 h5 h6 h7, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, hrvPi]

private theorem hrv_coeff_c0 {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) (α β δ : K) {u : Fin 8} (hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) :
    (cubePull (vertexLin a) (fun _ ↦ (α, β, 0, δ))).coeff (Multiaffine.squarefreeExponent {u}) =
        a u * (α * β * δ ^ 6) ∧
      (cubePull (vertexLin a) (fun _ ↦ (α, β, 0, δ))).coeff
        (Multiaffine.squarefreeExponent {u, 7}) = a u * (α ^ 2 * δ ^ 6) := by
  rw [hrv_coeff_pull h4 h5 h6 h7, hrv_coeff_pull h4 h5 h6 h7]
  rcases hu with rfl | rfl | rfl | rfl <;> constructor <;>
    (simp [hrvPi, Fin.prod_univ_eight]; try ring_nf) <;> simp

private theorem hrv_coeff_d0 {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0) (h6 : a 6 = 0)
    (h7 : a 7 = 0) (α β γ : K) {u : Fin 8} (hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) :
    (cubePull (vertexLin a) (fun _ ↦ (α, β, γ, 0))).coeff
        (Multiaffine.squarefreeExponent ({u, 7}ᶜ)) = a u * (β ^ 2 * γ ^ 6) ∧
      (cubePull (vertexLin a) (fun _ ↦ (α, β, γ, 0))).coeff
        (Multiaffine.squarefreeExponent (univ.erase u)) = a u * (α * β * γ ^ 6) := by
  rw [hrv_coeff_pull h4 h5 h6 h7, hrv_coeff_pull h4 h5 h6 h7]
  rcases hu with rfl | rfl | rfl | rfl <;> constructor <;>
    (simp [hrvPi, Fin.prod_univ_eight]; try ring_nf) <;> simp

/-- Sign-homogeneity: a nonzero even coefficient kills every odd coefficient (char 0). -/
private theorem hrv_odd_zero [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {ε : K}
    (hε : ∀ f, evalP P (fun j ↦ -f j) = ε * evalP P f) {T₁ T₂ : Finset (Fin 8)}
    (h1 : Even T₁.card) (h2 : Odd T₂.card)
    (hc : P.coeff (Multiaffine.squarefreeExponent T₁) ≠ 0) :
    P.coeff (Multiaffine.squarefreeExponent T₂) = 0 := by
  have t1 := coeff_signHom hP hε T₁
  have t2 := coeff_signHom hP hε T₂
  rw [h1.neg_one_pow, one_mul] at t1
  rw [h2.neg_one_pow] at t2
  have e : ε = 1 := (mul_right_cancel₀ hc (by linear_combination t1)).symm
  rw [e] at t2
  have : (2 : K) * P.coeff (Multiaffine.squarefreeExponent T₂) = 0 := by linear_combination -t2
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- **Sign-homogeneous pullbacks of a vertex quadric: the two shapes** (characteristic zero). If
`LowerLin a`, `gdet g ≠ 0`, `κ ≠ 0` and `κ · cubePull (vertexLin a) g` is sign-homogeneous, then
either `g = (α, 0, 0, δ)` and the pullback is `α² δ⁶ · vertexLin a`, or `g = (0, β, γ, 0)` and the
pullback is `β² γ⁶ · antiLin a`. Project-local. -/
theorem signHom_pull_vertexLin [CharZero K] {a : Fin 8 → K} (ha : LowerLin a)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {κ : K} (hκ : κ ≠ 0)
    (hs : SignHom (evalP (C κ * cubePull (vertexLin a) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0 ∧
        cubePull (vertexLin a) (fun _ ↦ g) = C (g.1 ^ 2 * g.2.2.2 ^ 6) * vertexLin a) ∨
      (g.1 = 0 ∧ g.2.2.2 = 0 ∧
        cubePull (vertexLin a) (fun _ ↦ g) = C (g.2.1 ^ 2 * g.2.2.1 ^ 6) * antiLin a) := by
  obtain ⟨h4, h5, h6, h7, u, -, -, hu, -⟩ := ha
  have hu3 := hrv_low_cases h4 h5 h6 h7 hu
  have hP0 : vertexLin a ≠ 0 := by
    intro h
    have e := hrv_coeff_pair h4 h5 h6 h7 hu3
    rw [h, MvPolynomial.coeff_zero] at e
    exact hu e.symm
  have hcd := c_eq_zero_or_d_eq_zero_of_signHom (polyMA_vertexLin h7) hP0
    (hrv_absent h4 h5 h6 h7) hg hκ hs
  obtain ⟨ε, hε⟩ := hs
  have hMA : PolyMA (C κ * cubePull (vertexLin a) (fun _ ↦ g)) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have hu7 : u ≠ 7 := by rcases hu3 with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨α, β, γ, δ⟩ := g
  simp only [gdet] at hg hcd ⊢
  rcases hcd with hc | hd
  · subst hc
    have hδ : δ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hα : α ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    obtain ⟨c1, c2⟩ := hrv_coeff_c0 h4 h5 h6 h7 α β δ hu3
    have hev : Even ({u, 7} : Finset (Fin 8)).card := by
      rw [card_pair hu7]; decide
    have h0 := hrv_odd_zero hMA hε hev (T₂ := {u}) (by simp)
      (by rw [coeff_C_mul, c2]; simp [hκ, hu, hα, hδ])
    rw [coeff_C_mul, c1] at h0
    have hβ : β = 0 := by simpa [hκ, hu, hα, hδ] using h0
    subst hβ
    exact Or.inl ⟨rfl, rfl, cubePull_vertexLin_diag h4 h5 h6 h7 α δ⟩
  · subst hd
    have hβ : β ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    have hγ : γ ≠ 0 := fun h ↦ hg (by rw [h]; ring)
    obtain ⟨c1, c2⟩ := hrv_coeff_d0 h4 h5 h6 h7 α β γ hu3
    have hev : Even ({u, 7}ᶜ : Finset (Fin 8)).card := by
      rcases hu3 with rfl | rfl | rfl | rfl <;> decide
    have hodd : Odd (univ.erase u).card := by
      rcases hu3 with rfl | rfl | rfl | rfl <;> decide
    have h0 := hrv_odd_zero hMA hε hev hodd
      (by rw [coeff_C_mul, c1]; simp [hκ, hu, hβ, hγ])
    rw [coeff_C_mul, c2] at h0
    have hα : α = 0 := by simpa [hκ, hu, hβ, hγ] using h0
    subst hα
    exact Or.inr ⟨rfl, rfl, cubePull_vertexLin_anti h4 h5 h6 h7 β γ⟩

end Pull

/-! ## Project-local Mathlib supplement — the twist-closed vertex family -/

section Closed

private theorem hrv_vl_refl (a : Fin 8 → K) : VLOrbit a a :=
  ⟨1, one_ne_zero, Or.inl (by funext s; ring)⟩

private theorem hrv_vl_smul {a b : Fin 8 → K} (h : VLOrbit a b) {t : K} (ht : t ≠ 0) :
    VLOrbit a fun s ↦ t * b s := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inl (by funext s; ring)⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inl (by funext s; ring))⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inl (by funext s; ring)))⟩
  · exact ⟨t * r, mul_ne_zero ht hr, Or.inr (Or.inr (Or.inr (by funext s; ring)))⟩

private theorem hrv_vl_rho {a b : Fin 8 → K} (h : VLOrbit a b) :
    VLOrbit a fun s ↦ b (Symmetry.gen 2 s) := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨r, hr, Or.inr (Or.inr (Or.inl rfl))⟩
  · refine ⟨r, hr, Or.inr (Or.inr (Or.inr ?_))⟩
    funext s; simp only [hrv_chi_rho]
  · refine ⟨r, hr, Or.inl ?_⟩
    funext s; simp only [hrv_rho_rho]
  · refine ⟨r, hr, Or.inr (Or.inl ?_)⟩
    funext s; simp only [hrv_rho_rho, hrv_chi_rho]

private theorem hrv_vl_negchi {a b : Fin 8 → K} (h : VLOrbit a b) :
    VLOrbit a fun s ↦ -(checkerboard s * b s) := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inl (by funext s; ring))⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inl ?_⟩
    funext s
    linear_combination (-r * a s) * hrv_chi_sq (K := K) s
  · exact ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inr (by funext s; ring)))⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, Or.inr (Or.inr (Or.inl ?_))⟩
    funext s
    linear_combination (-r * a (Symmetry.gen 2 s)) * hrv_chi_sq (K := K) s

/-- **`VLOrbit` preserves `LowerLin`**. Project-local. -/
theorem lowerLin_of_vlOrbit {a b : Fin 8 → K} (ha : LowerLin a) (h : VLOrbit a b) :
    LowerLin b := by
  obtain ⟨r, hr, rfl | rfl | rfl | rfl⟩ := h
  · exact lowerLin_smul ha hr
  · exact lowerLin_smul (lowerLin_chi ha) hr
  · exact lowerLin_smul (lowerLin_rho ha) hr
  · exact lowerLin_smul (lowerLin_chi (lowerLin_rho ha)) hr

/-- **The vertex family** of `a`: the vertex quadrics of the coefficient vectors in `VLOrbit a`.
Project-local. -/
def vlFamily (a : Fin 8 → K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ b, VLOrbit a b ∧ R = vertexLin b

/-- **Members of the vertex family are multi-affine** (for `LowerLin a`). Project-local. -/
theorem polyMA_of_vlFamily {a : Fin 8 → K} (ha : LowerLin a) (R : MvPolynomial (Fin 8) K)
    (hR : vlFamily a R) : PolyMA R := by
  obtain ⟨b, hb, rfl⟩ := hR
  exact polyMA_vertexLin (lowerLin_of_vlOrbit ha hb).2.2.2.1

private theorem hrv_twist_C_vertexLin (c : K) (b : Fin 8 → K) :
    twist checkerboard (evalP (C c * vertexLin b)) =
      evalP (C c * vertexLin fun s ↦ -(checkerboard s * b s)) := by
  funext f
  simp [twist, evalP, vertexLin, linPoly, Fin.sum_univ_eight, checkerboard]
  ring

private theorem hrv_twist_C_antiLin (c : K) (b : Fin 8 → K) :
    twist checkerboard (evalP (C c * antiLin b)) =
      evalP (C c * antiLin fun s ↦ -(checkerboard s * b s)) := by
  funext f
  simp [twist, evalP, antiLin, checkerboard]

/-- The source of a common-orbit datum of a member of the vertex family. -/
private theorem hrv_cond {a b : Fin 8 → K} (hb : VLOrbit a b) (e : Bool) :
    ∃ b', VLOrbit a b' ∧ cond e (rename (Symmetry.gen 2) (vertexLin b)) (vertexLin b) =
      vertexLin b' := by
  cases e
  · exact ⟨b, hb, rfl⟩
  · exact ⟨_, hrv_vl_rho hb, rename_vertexLin b⟩

/-- **The vertex family is twist-closed** (characteristic zero, `LowerLin a`). Project-local. -/
theorem twistClosed_vlFamily [CharZero K] {a : Fin 8 → K} (ha : LowerLin a) :
    TwistClosed (vlFamily a) := by
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨b, hb, rfl⟩ := hR
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hRP
  obtain ⟨b', hb', hsrc⟩ := hrv_cond hb e
  rw [hsrc] at hsign ht
  have hL := lowerLin_of_vlOrbit ha hb'
  have hLn := lowerLin_of_vlOrbit ha (hrv_vl_negchi hb')
  obtain ⟨n4, n5, n6, n7, -⟩ := hLn
  refine ⟨_, ⟨_, hrv_vl_negchi hb', rfl⟩, ?_⟩
  obtain ⟨α, β, γ, δ⟩ := g
  rcases signHom_pull_vertexLin hL hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · simp only at h1 h2 heq
    subst h1 h2
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc : α ^ 2 * δ ^ 6 ≠ 0 := by
      simp [left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
    rw [heq, ← mul_assoc, ← C_mul, hrv_twist_C_vertexLin] at ht
    refine ⟨κ * (α ^ 2 * δ ^ 6), mul_ne_zero hκ hc, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_vertexLin n7)]
    exact MvPolynomial.funext fun x ↦ congrFun ht x
  · simp only at h1 h2 heq
    subst h1 h2
    rw [heq, ← mul_assoc, ← C_mul, hrv_twist_C_antiLin, C_mul, mul_assoc,
      ← cubePull_vertexLin_anti n4 n5 n6 n7] at ht
    refine ⟨κ, hκ, false, (0, β, γ, 0), hg, ?_⟩
    rw [Bool.cond_false]
    exact MvPolynomial.funext fun x ↦ congrFun ht x

end Closed

/-! ## Vertex quadrics with lower linear content modulo the declared relation -/

section Iff

private theorem hrv_vertexLin_smul (t : K) (b : Fin 8 → K) :
    vertexLin (fun s ↦ t * b s) = C t * vertexLin b := by
  simp only [vertexLin, linPoly, C_mul, mul_sum]
  exact sum_congr rfl fun s _ ↦ by ring

private theorem hrv_step_smul {b : Fin 8 → K} (h7 : b 7 = 0) {t : K} (ht : t ≠ 0) :
    U0DeclEquiv (evalP (vertexLin b)) (evalP (vertexLin fun s ↦ t * b s)) := by
  rw [hrv_vertexLin_smul]
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexLin h7),
    multiAffine_evalP (hrv_polyMA_C_mul (polyMA_vertexLin h7) t), Or.inl ⟨t, ht, ?_⟩⟩
  funext f
  simp [evalP]

private theorem hrv_step_rho {b : Fin 8 → K} (h7 : b 7 = 0) :
    U0DeclEquiv (evalP (vertexLin b)) (evalP (vertexLin fun s ↦ b (Symmetry.gen 2 s))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexLin h7),
    multiAffine_evalP (polyMA_vertexLin (by exact h7 : b (Symmetry.gen 2 7) = 0)),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_vertexLin])))⟩

private theorem hrv_step_twist {b : Fin 8 → K} (h7 : b 7 = 0) :
    U0DeclEquiv (evalP (vertexLin b))
      (evalP (vertexLin fun s ↦ -(checkerboard s * b s))) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (polyMA_vertexLin h7),
    multiAffine_evalP (polyMA_vertexLin (by simp [h7])),
    Or.inr (Or.inr (Or.inr ⟨(twist_vertexLin b).symm, 1, one_ne_zero, fun f ↦ by
      simp [evalP, vertexLin, linPoly, Fin.sum_univ_eight]; ring⟩))⟩

/-- **Vertex quadrics with lower linear content modulo the declared relation** (characteristic
zero): for `LowerLin a` and `LowerLin a'`, `X₇ · L_a` and `X₇ · L_{a'}` are declared-equivalent iff
`a'` is a nonzero multiple of `a`, `χ a`, `a ∘ ρ` or `χ (a ∘ ρ)`. Project-local; one kind of the
reducible list, not a classification of reducible forms, not a BHCC statement. -/
theorem u0DeclEquiv_vertexLin_iff [CharZero K] {a a' : Fin 8 → K} (ha : LowerLin a)
    (ha' : LowerLin a') :
    U0DeclEquiv (evalP (vertexLin a)) (evalP (vertexLin a')) ↔ VLOrbit a a' := by
  constructor
  · intro h
    obtain ⟨R, ⟨b, hb, rfl⟩, hc⟩ := comOrbitSet_of_u0DeclEquiv (polyMA_of_vlFamily ha)
      (twistClosed_vlFamily ha) ⟨a, hrv_vl_refl a, rfl⟩ h
    obtain ⟨κ, hκ, e, g, hg, hE⟩ := hc
    obtain ⟨b', hb', hsrc⟩ := hrv_cond hb e
    rw [hsrc] at hE
    have hL := lowerLin_of_vlOrbit ha hb'
    have hsign : SignHom (evalP (C κ * cubePull (vertexLin b') (fun _ ↦ g))) :=
      hE ▸ signHom_vertexLin a'
    obtain ⟨a4, a5, a6, a7, u, -, -, hu, -⟩ := ha'
    obtain ⟨b4, b5, b6, b7, -⟩ := id hL
    obtain ⟨α, β, γ, δ⟩ := g
    rcases signHom_pull_vertexLin hL hg hκ hsign with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
    · simp only at h1 h2 heq
      subst h1 h2
      simp only [gdet, mul_zero, sub_zero] at hg
      have hc : κ * (α ^ 2 * δ ^ 6) ≠ 0 := by
        simp [hκ, left_ne_zero_of_mul hg, right_ne_zero_of_mul hg]
      rw [heq, ← mul_assoc, ← C_mul] at hE
      have key : ∀ s : Fin 8, (s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) →
          a' s = κ * (α ^ 2 * δ ^ 6) * b' s := fun s hs ↦ by
        have e1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {s, 7})) hE
        simp only [coeff_C_mul] at e1
        rwa [hrv_coeff_pair a4 a5 a6 a7 hs, hrv_coeff_pair b4 b5 b6 b7 hs] at e1
      have hab : a' = fun s ↦ κ * (α ^ 2 * δ ^ 6) * b' s := by
        funext s
        fin_cases s
        · exact key 0 (Or.inl rfl)
        · exact key 1 (Or.inr (Or.inl rfl))
        · exact key 2 (Or.inr (Or.inr (Or.inl rfl)))
        · exact key 3 (Or.inr (Or.inr (Or.inr rfl)))
        · simp [a4, b4]
        · simp [a5, b5]
        · simp [a6, b6]
        · simp [a7, b7]
      rw [hab]
      exact hrv_vl_smul hb' hc
    · simp only at h1 h2 heq
      subst h1 h2
      rw [heq] at hE
      have hu3 := hrv_low_cases a4 a5 a6 a7 hu
      exfalso
      have e1 := congrArg (MvPolynomial.eval (fun k : Fin 8 ↦ if k = u ∨ k = 7 then (1 : K) else 0)) hE
      rcases hu3 with rfl | rfl | rfl | rfl <;>
        simp [vertexLin, linPoly, antiLin, Fin.sum_univ_eight, a4, a5, a6, a7] at e1 <;>
        exact hu e1
  · obtain ⟨-, -, -, h7, -⟩ := ha
    have h7c : (fun s ↦ -(checkerboard s * a s)) 7 = 0 := by simp [h7]
    have h7r : (fun s ↦ a (Symmetry.gen 2 s)) 7 = 0 := h7
    have h7rc : (fun s ↦ -(checkerboard s * a (Symmetry.gen 2 s))) 7 = 0 := by
      show -(checkerboard 7 * a (Symmetry.gen 2 7)) = 0
      rw [show a (Symmetry.gen 2 7) = 0 from h7, mul_zero, neg_zero]
    rintro ⟨t, ht, rfl | rfl | rfl | rfl⟩
    · exact hrv_step_smul h7 ht
    · have e : (fun s ↦ t * (checkerboard s * a s)) =
          fun s ↦ -t * (fun s ↦ -(checkerboard s * a s)) s := by funext s; ring
      rw [e]
      exact Relation.EqvGen.trans _ _ _ (hrv_step_twist h7)
        (hrv_step_smul (b := fun s ↦ -(checkerboard s * a s)) h7c (neg_ne_zero.mpr ht))
    · exact Relation.EqvGen.trans _ _ _ (hrv_step_rho h7)
        (hrv_step_smul (b := fun s ↦ a (Symmetry.gen 2 s)) h7r ht)
    · have e : (fun s ↦ t * (checkerboard s * a (Symmetry.gen 2 s))) =
          fun s ↦ -t * (fun s ↦ -(checkerboard s * (fun s ↦ a (Symmetry.gen 2 s)) s)) s := by
        funext s; ring
      rw [e]
      exact Relation.EqvGen.trans _ _ _ (hrv_step_rho h7)
        (Relation.EqvGen.trans _ _ _ (hrv_step_twist (b := fun s ↦ a (Symmetry.gen 2 s)) h7r)
          (hrv_step_smul (b := fun s ↦ -(checkerboard s * a (Symmetry.gen 2 s))) h7rc
            (neg_ne_zero.mpr ht)))

end Iff

/-! ## Generic agreement of the vertex quadrics -/

section GA

/-- A linear form in four distinct variables with a nonzero lower coefficient is nonzero. -/
private theorem hrv_ell_ne_zero {a : Fin 8 → K} {u : Fin 8} (hu3 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3)
    (hu : a u ≠ 0) {i j k l : Fin 11} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) :
    (C (a 0) * X i + C (a 1) * X j + C (a 2) * X k + C (a 3) * X l : MvPolynomial (Fin 11) K) ≠
      0 := by
  intro h
  rcases hu3 with rfl | rfl | rfl | rfl
  · have e := congrArg (MvPolynomial.eval (fun m ↦ if m = i then (1 : K) else 0)) h
    simp [hij.symm, hik.symm, hil.symm] at e
    exact hu e
  · have e := congrArg (MvPolynomial.eval (fun m ↦ if m = j then (1 : K) else 0)) h
    simp [hij, hjk.symm, hjl.symm] at e
    exact hu e
  · have e := congrArg (MvPolynomial.eval (fun m ↦ if m = k then (1 : K) else 0)) h
    simp [hik, hjk, hkl.symm] at e
    exact hu e
  · have e := congrArg (MvPolynomial.eval (fun m ↦ if m = l then (1 : K) else 0)) h
    simp [hil, hjl, hkl] at e
    exact hu e

/-- **Generic agreement of the vertex quadrics** (`K` infinite): if `a₄ = a₅ = a₆ = a₇ = 0` and
`a ≠ 0`, then `X₇ · L_a = 0` has generic agreement. Project-local; not a BHCC statement. -/
theorem genericAgree_vertexLin [Infinite K] {a : Fin 8 → K} (h4 : a 4 = 0) (h5 : a 5 = 0)
    (h6 : a 6 = 0) (h7 : a 7 = 0) (ha : a ≠ 0) : GenericAgree (evalP (vertexLin a)) := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp ha
  have hu3 := hrv_low_cases h4 h5 h6 h7 hu
  set G : (Fin 8 → K) → K := fun f ↦ linear a f with hGdef
  have key : evalP (vertexLin a) = fun f ↦ G f * (0 + linear (Pi.single 7 1) f) := by
    funext f
    simp [G, evalP, vertexLin, linPoly, linear, Fin.sum_univ_eight]
    ring
  have hG7 : ∀ f y, G (update f 7 y) = G f := fun f y ↦ by
    simp [G, linear, h7, update]
  have hGF : MultiAffine fun f ↦ G f * (0 + linear (Pi.single 7 1) f) :=
    key ▸ multiAffine_evalP (polyMA_vertexLin h7)
  rw [key, genericAgree_mul_affine_iff 0 _ hG7 hGF]
  refine ⟨by simp, by simp [RankOne], ?_⟩
  let ℓ : Fin 11 → Fin 11 → Fin 11 → Fin 11 → MvPolynomial (Fin 11) K := fun i j k l ↦
    C (a 0) * X i + C (a 1) * X j + C (a 2) * X k + C (a 3) * X l
  have hP : ℓ 0 1 2 3 * ℓ 0 1 2 4 * ℓ 0 1 3 4 * ℓ 0 2 3 4 * ℓ 1 5 6 7 * ℓ 2 5 8 9 *
      ℓ 3 6 8 10 * ℓ 4 7 9 10 ≠ 0 := by
    have hl := fun (i j k l : Fin 11) ↦ @hrv_ell_ne_zero K _ a u hu3 hu i j k l
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (hl 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide))
      (hl 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hl 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hl 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hl 1 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hl 2 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hl 3 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (hl 4 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨x, hx⟩ : ∃ x : Fin 11 → K, MvPolynomial.eval x (ℓ 0 1 2 3 * ℓ 0 1 2 4 * ℓ 0 1 3 4 *
      ℓ 0 2 3 4 * ℓ 1 5 6 7 * ℓ 2 5 8 9 * ℓ 3 6 8 10 * ℓ 4 7 9 10) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun x ↦ by rw [hc x, map_zero])
  simp only [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := hx
  refine ⟨⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [G, ℓ, linear, Initial.faceLower₁₂₃, face, h4, h5, h6, h7] using e1
  · simpa [G, ℓ, linear, Initial.faceLower₁₂₄, face, h4, h5, h6, h7] using e2
  · simpa [G, ℓ, linear, Initial.faceLower₁₃₄, face, h4, h5, h6, h7] using e3
  · simpa [G, ℓ, linear, Initial.faceLower₂₃₄, face, h4, h5, h6, h7] using e4
  · simpa [G, ℓ, linear, Initial.faceUpper₁, face, h4, h5, h6, h7] using e5
  · simpa [G, ℓ, linear, Initial.faceUpper₂, face, h4, h5, h6, h7] using e6
  · simpa [G, ℓ, linear, Initial.faceUpper₃, face, h4, h5, h6, h7] using e7
  · simpa [G, ℓ, linear, Initial.faceUpper₄, face, h4, h5, h6, h7] using e8

end GA

end

end IntegrableSystems.CubeType.HomRedVertex
