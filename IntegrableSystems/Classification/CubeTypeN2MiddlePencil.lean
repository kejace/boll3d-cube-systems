module

public import IntegrableSystems.Classification.CubeTypeN2MiddleNec

/-!
# N2 middle square: the pencil step (normal forms from the flattening identities)

Blueprint chapter `Classification_CubeTypeN2MiddlePencil`.

* `vBr`, `vEv`, `vJ`, `vPt`, `contr2`, `contr4`, `midT`: brackets, affine forms and the
  contractions of `2 × 2` and `2⁴` tables; `midT R` is the corner table of `midQ R`.
* `det_add_vecMulVec_vecMulVec`, `det_add_vecMulVec`, `exists_vecMulVec_of_det_eq_zero`,
  `det_three_mul_eq_zero`, `eq_smul_of_vBr_eq_zero`, `contr2_vecMulVec`: two-by-two identities.
* `contr4_tensor`, `contr4_rankOne`, `vBr_vPt`, `contr2_vPt`, `midQ_eq_contr4`: the
  contraction calculus.
* `PencilForm`, `pencilForm_of_midFlatN`, `indep_of_midFlatN`, `pencilForm_change_basis`,
  `flatM_tensor`: `(N_O)` and `(M_L)` as table identities; `KerSym`, `kerSym_of_midFlatM`,
  `MinorRk2`, `minor_of_midFlatM`: kernel symmetry and the rank-two minors.
* `exists_rankOne_mem_pencil` (P1), `pencil_degenerate_false` (P2), `pencil_two_roots_nf` (P3),
  `pencil_double_root_nf` (P4), `MidNF`, `FormNF`, and the pencil step `midNF_of_flat`:
  over an algebraically closed field, PolyMA `R` with `(N_O)` and `(M_L)` has one of five
  normal forms.

* `FormNF14`, `FormNF5`, `pencil_rankOne_pair_nf14`, `pencil_two_roots_nf14`,
  `pencil_double_root_nf5`: the sharper P3/P4 exports (the `FormNF` versions are corollaries).
* `upperDetAt_ne_zero_middle`, `upperDetAt_ne_zero_middle_rev`: the `U₂` determinant on the
  middle support `{2, 4, 6, 7}`; `midNF_of_genericAgree`: middle necessity.

Scope: necessity only (GenericAgree ⇒ `MidNF` on `{2, 4, 6, 7}`). No converse, no nonempty
domains, no separation of the five families; the middle stratum is not classified; N2, O2 and
BHCC stay open.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Function MvPolynomial Matrix

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — two-by-two toolkit -/

section Toolkit

/-- The bracket `[u, w] = u₀ w₁ - u₁ w₀` on `K²`. Project-local. -/
def vBr (u w : Fin 2 → K) : K := u 0 * w 1 - u 1 * w 0

/-- The affine form `û(x) = (1 - x) u₀ + x u₁` with values `u₀, u₁` at `0, 1`. Project-local. -/
def vEv (u : Fin 2 → K) (x : K) : K := (1 - x) * u 0 + x * u 1

/-- The rotation `J(u) = (u₁, -u₀)`. Project-local. -/
def vJ (u : Fin 2 → K) : Fin 2 → K := ![u 1, -u 0]

/-- The point vector `pt(x) = (x, x - 1)`. Project-local. -/
def vPt (x : K) : Fin 2 → K := ![x, x - 1]

/-- The contraction `M⟦w, x⟧ = ∑ M_{ij} J(w)_i J(x)_j` of a `2 × 2` table. Project-local. -/
def contr2 (M : Matrix (Fin 2) (Fin 2) K) (w x : Fin 2 → K) : K :=
  ∑ i, ∑ j, M i j * vJ w i * vJ x j

/-- The contraction `T⟦w, x, y, z⟧` of a `2⁴` table. Project-local. -/
def contr4 (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K) (w x y z : Fin 2 → K) : K :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j k l * vJ w i * vJ x j * vJ y k * vJ z l

/-- The corner table `midT(R)_{ijkl} = q(i, j, k, l)` of the middle polynomial. Project-local. -/
def midT (R : MvPolynomial (Fin 8) K) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K :=
  fun i j k l ↦ midQ R (i : ℕ) (j : ℕ) (k : ℕ) (l : ℕ)

theorem vBr_self (u : Fin 2 → K) : vBr u u = 0 := by
  unfold vBr; ring

theorem vBr_comm (u w : Fin 2 → K) : vBr u w = -vBr w u := by
  unfold vBr; ring

theorem vBr_smul_left (c : K) (u w : Fin 2 → K) : vBr (c • u) w = c * vBr u w := by
  simp only [vBr, Pi.smul_apply, smul_eq_mul]; ring

theorem vBr_smul_right (c : K) (u w : Fin 2 → K) : vBr u (c • w) = c * vBr u w := by
  simp only [vBr, Pi.smul_apply, smul_eq_mul]; ring

/-- **(I1)** `det(s u⊗v + t w⊗z) = s t [u, w] [v, z]`. Project-local. -/
theorem det_add_vecMulVec_vecMulVec (s t : K) (u v w z : Fin 2 → K) :
    (s • vecMulVec u v + t • vecMulVec w z).det = s * t * vBr u w * vBr v z := by
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    vBr]
  ring

/-- **(I2)** `det(Q + s u⊗v) = det Q + s Q⟦u, v⟧`. Project-local. -/
theorem det_add_vecMulVec (Q : Matrix (Fin 2) (Fin 2) K) (s : K) (u v : Fin 2 → K) :
    (Q + s • vecMulVec u v).det = Q.det + s * contr2 Q u v := by
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    contr2, vJ,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- **(I3)** A nonzero `2 × 2` table of determinant zero is a rank-one table. Project-local. -/
theorem exists_vecMulVec_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) K} (hd : M.det = 0)
    (hM : M ≠ 0) : ∃ u v : Fin 2 → K, u ≠ 0 ∧ v ≠ 0 ∧ M = vecMulVec u v := by
  rw [det_fin_two] at hd
  have hne : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hM
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have e1 : (![1, 0] : Fin 2 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have e2 : (![0, 1] : Fin 2 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  rcases hne with h | h | h | h
  · refine ⟨![1, M 1 0 / M 0 0], ![M 0 0, M 0 1], fun e ↦ by simpa using congrFun e 0,
      fun e ↦ h (by simpa using congrFun e 0), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> field_simp <;>
      linear_combination hd
  · refine ⟨![1, M 1 1 / M 0 1], ![M 0 0, M 0 1], fun e ↦ by simpa using congrFun e 0,
      fun e ↦ h (by simpa using congrFun e 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> field_simp <;>
      linear_combination -hd
  · refine ⟨![M 0 0 / M 1 0, 1], ![M 1 0, M 1 1], fun e ↦ by simpa using congrFun e 1,
      fun e ↦ h (by simpa using congrFun e 0), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> field_simp <;>
      linear_combination -hd
  · refine ⟨![M 0 1 / M 1 1, 1], ![M 1 0, M 1 1], fun e ↦ by simpa using congrFun e 1,
      fun e ↦ h (by simpa using congrFun e 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> field_simp <;>
      linear_combination hd

/-- **(I4)** For `X ∈ K^{3×2}` and `Y ∈ K^{2×3}`, `det(X Y) = 0`. Project-local. -/
theorem det_three_mul_eq_zero (X : Matrix (Fin 3) (Fin 2) K) (Y : Matrix (Fin 2) (Fin 3) K) :
    (X * Y).det = 0 := by
  simp only [det_fin_three, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **(I5)** If `[u, w] = 0` and `w ≠ 0` then `u = c w`. Project-local. -/
theorem eq_smul_of_vBr_eq_zero {u w : Fin 2 → K} (h : vBr u w = 0) (hw : w ≠ 0) :
    ∃ c : K, u = c • w := by
  unfold vBr at h
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := fun h1 ↦ hw (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨u 1 / w 1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [h0, mul_zero, sub_zero] at h
      field_simp
      have := (mul_eq_zero.mp h).resolve_right h1
      rw [this, h0]; ring
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
  · refine ⟨u 0 / w 0, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h

/-- **(I6)** `(u ⊗ v)⟦w, x⟧ = [u, w] [v, x]`. Project-local. -/
theorem contr2_vecMulVec (u v w x : Fin 2 → K) :
    contr2 (vecMulVec u v) w x = vBr u w * vBr v x := by
  simp only [contr2, vecMulVec_apply, vJ, vBr, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- A complement: every nonzero `u ∈ K²` has a partner with nonzero bracket. Project-local. -/
theorem exists_vBr_ne_zero {u : Fin 2 → K} (hu : u ≠ 0) : ∃ u' : Fin 2 → K, vBr u u' ≠ 0 := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 ↦ hu (by ext i; fin_cases i <;> simp [h0, h1])
    exact ⟨![1, 0], by simp [vBr, h1]⟩
  · exact ⟨![0, 1], by simp [vBr, h0]⟩

/-- The Plücker relation `[k, k'] x = [x, k'] k + [k, x] k'`. Project-local. -/
theorem vBr_smul_eq (k k' x : Fin 2 → K) :
    vBr k k' • x = vBr x k' • k + vBr k x • k' := by
  ext i
  fin_cases i <;> simp [vBr] <;> ring

/-- Cauchy–Binet for the contraction:
`M⟦u, v⟧ M⟦u', v'⟧ - M⟦u, v'⟧ M⟦u', v⟧ = det M · [u, u'] [v, v']`. Project-local. -/
theorem contr2_det (M : Matrix (Fin 2) (Fin 2) K) (u u' v v' : Fin 2 → K) :
    contr2 M u v * contr2 M u' v' - contr2 M u v' * contr2 M u' v =
      M.det * vBr u u' * vBr v v' := by
  simp only [contr2, vJ, vBr, det_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- `contr2` is linear in its first vector. Project-local. -/
theorem contr2_add_smul_left (M : Matrix (Fin 2) (Fin 2) K) (a b : K) (u u' x : Fin 2 → K) :
    contr2 M (a • u + b • u') x = a * contr2 M u x + b * contr2 M u' x := by
  simp only [contr2, vJ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `contr2` is linear in its second vector. Project-local. -/
theorem contr2_add_smul_right (M : Matrix (Fin 2) (Fin 2) K) (a b : K) (u x x' : Fin 2 → K) :
    contr2 M u (a • x + b • x') = a * contr2 M u x + b * contr2 M u x' := by
  simp only [contr2, vJ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Toolkit

/-! ## Project-local Mathlib supplement — contraction calculus -/

section Contraction

/-- **Contraction of a sum of tensor products** (slots `(a, b) | (c, d)`). Project-local. -/
theorem contr4_tensor {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    {A B : Fin 2 → Matrix (Fin 2) (Fin 2) K} {c : Matrix (Fin 2) (Fin 2) K}
    (h : ∀ i j k l, T i j k l = ∑ p, ∑ r, c p r * A p i j * B r k l) (w x y z : Fin 2 → K) :
    contr4 T w x y z = ∑ p, ∑ r, c p r * contr2 (A p) w x * contr2 (B r) y z := by
  simp only [contr4, contr2, h, Fin.sum_univ_two]
  ring

/-- **Contraction of a sum of tensor products** (slots `(a, c) | (b, d)`). Project-local. -/
theorem contr4_tensor₁₃ {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    {A B : Fin 2 → Matrix (Fin 2) (Fin 2) K} {c : Matrix (Fin 2) (Fin 2) K}
    (h : ∀ i j k l, T i j k l = ∑ p, ∑ r, c p r * A p i k * B r j l) (w x y z : Fin 2 → K) :
    contr4 T w x y z = ∑ p, ∑ r, c p r * contr2 (A p) w y * contr2 (B r) x z := by
  simp only [contr4, contr2, h, Fin.sum_univ_two]
  ring

/-- **Contraction of a rank-one `2⁴` table**: `(u⊗v⊗s⊗t)⟦w, x, y, z⟧ = [u,w][v,x][s,y][t,z]`.
Project-local. -/
theorem contr4_rankOne (u v s t w x y z : Fin 2 → K) :
    contr4 (fun i j k l ↦ u i * v j * s k * t l) w x y z =
      vBr u w * vBr v x * vBr s y * vBr t z := by
  simp only [contr4, vJ, vBr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **`[u, pt(x)] = -û(x)`**. Project-local. -/
theorem vBr_vPt (u : Fin 2 → K) (x : K) : vBr u (vPt x) = -vEv u x := by
  simp only [vBr, vPt, vEv, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Contraction at points** is the bi-affine interpolation of the table. Project-local. -/
theorem contr2_vPt (M : Matrix (Fin 2) (Fin 2) K) (a b : K) :
    contr2 M (vPt a) (vPt b) =
      (1 - a) * (1 - b) * M 0 0 + (1 - a) * b * M 0 1 + a * (1 - b) * M 1 0 +
        a * b * M 1 1 := by
  simp only [contr2, vJ, vPt, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **`q` is the contraction of its corner table at points**, for multi-affine `R`.
Project-local. -/
theorem midQ_eq_contr4 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (a b c d : K) :
    midQ R a b c d = contr4 (midT R) (vPt a) (vPt b) (vPt c) (vPt d) := by
  have h1 := midQ_affine₁ hR a b c d
  have h2 := fun i ↦ midQ_affine₂ hR i b c d
  have h3 := fun i j ↦ midQ_affine₃ hR i j c d
  have h4 := fun i j k ↦ midQ_affine₄ hR i j k d
  simp only [contr4, midT, vJ, vPt, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  rw [h1, h2 0, h2 1, h3 0 0, h3 0 1, h3 1 0, h3 1 1, h4 0 0 0, h4 0 0 1, h4 0 1 0, h4 0 1 1,
    h4 1 0 0, h4 1 0 1, h4 1 1 0, h4 1 1 1]
  ring

end Contraction

/-! ## The flattening identities as table identities -/

section Tables

variable {R : MvPolynomial (Fin 8) K}

/-- **Pencil form**: `det c ≠ 0` and `T = ∑_{p,r} c_{pr} G_p ⊗ G_r`. -/
def PencilForm (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K) (G : Fin 2 → Matrix (Fin 2) (Fin 2) K)
    (c : Matrix (Fin 2) (Fin 2) K) : Prop :=
  c.det ≠ 0 ∧ ∀ i j k l, T i j k l = ∑ p, ∑ r, c p r * G p i j * G r k l

/-- The tables `F_p(i, j) = q(i, j, O, p)` of `(N_O)`. -/
def midFlatF (R : MvPolynomial (Fin 8) K) (O : K) (p : Fin 2) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ midQ R (i : ℕ) (j : ℕ) O (p : ℕ)

/-- The coefficient matrix `Δ⁻¹ (t₁₁, -t₁₀; -t₀₁, t₀₀)` of `(N_O)`. -/
noncomputable def midFlatC (R : MvPolynomial (Fin 8) K) (O : K) : Matrix (Fin 2) (Fin 2) K :=
  (midDetBD R O O)⁻¹ • !![midQ R O 1 O 1, -midQ R O 1 O 0; -midQ R O 0 O 1, midQ R O 0 O 0]

/-- The tables `H_p(i, k) = q(i, L, k, p)` of `(M_L)`. -/
def midFlatH (R : MvPolynomial (Fin 8) K) (L : K) (p : Fin 2) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i k ↦ midQ R (i : ℕ) L (k : ℕ) (p : ℕ)

/-- **(a) `(N_O)` as a pencil form** of the corner table. Project-local. -/
theorem pencilForm_of_midFlatN {O : K} (h : midFlatN R O) :
    PencilForm (midT R) (midFlatF R O) (midFlatC R O) := by
  obtain ⟨hΔ, hN⟩ := h
  refine ⟨?_, fun i j k l ↦ ?_⟩
  · have hD : midDetBD R O O = midQ R O 0 O 0 * midQ R O 1 O 1 - midQ R O 0 O 1 * midQ R O 1 O 0 :=
      rfl
    rw [midFlatC, det_smul, det_fin_two_of]
    have : midQ R O 1 O 1 * midQ R O 0 O 0 - -midQ R O 1 O 0 * -midQ R O 0 O 1 =
        midDetBD R O O := by
      rw [hD]; ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hΔ)) hΔ
  · have e := hN (i : ℕ) (j : ℕ) (k : ℕ) (l : ℕ)
    simp only [midT, midFlatF, midFlatC, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, smul_eq_mul, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]
    field_simp
    linear_combination e

/-- **(a) The tables `F₀, F₁` are linearly independent** under `(N_O)`. Project-local. -/
theorem indep_of_midFlatN (hR : PolyMA R) {O : K} (h : midFlatN R O) (s t : K)
    (hst : s • midFlatF R O 0 + t • midFlatF R O 1 = 0) : s = 0 ∧ t = 0 := by
  have hΔ := h.1
  have hD : midDetBD R O O = midQ R O 0 O 0 * midQ R O 1 O 1 - midQ R O 0 O 1 * midQ R O 1 O 0 :=
    rfl
  have hc : ∀ i j : Fin 2, s * midQ R (i : ℕ) (j : ℕ) O 0 + t * midQ R (i : ℕ) (j : ℕ) O 1 = 0 :=
    fun i j ↦ by
      have := congrFun (congrFun hst i) j
      simpa [midFlatF] using this
  have hO : ∀ j : Fin 2, s * midQ R O (j : ℕ) O 0 + t * midQ R O (j : ℕ) O 1 = 0 := fun j ↦ by
    have h0 := hc 0 j
    have h1 := hc 1 j
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
    rw [midQ_affine₁ hR O _ O 0, midQ_affine₁ hR O _ O 1]
    linear_combination (1 - O) * h0 + O * h1
  have e0 := hO 0
  have e1 := hO 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at e0 e1
  constructor
  · have : midDetBD R O O * s = 0 := by
      rw [hD]; linear_combination midQ R O 1 O 1 * e0 - midQ R O 0 O 1 * e1
    exact (mul_eq_zero.mp this).resolve_left hΔ
  · have : midDetBD R O O * t = 0 := by
      rw [hD]; linear_combination -midQ R O 1 O 0 * e0 + midQ R O 0 O 0 * e1
    exact (mul_eq_zero.mp this).resolve_left hΔ

/-- **(c) Change of basis** of a pencil form: `PencilForm(T, G', Mᵀ c M)`. Project-local. -/
theorem pencilForm_change_basis {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    {G G' : Fin 2 → Matrix (Fin 2) (Fin 2) K} {c M : Matrix (Fin 2) (Fin 2) K}
    (hc : PencilForm T G c) (hM : M.det ≠ 0) (hG : ∀ p i j, G p i j = ∑ s, M p s * G' s i j) :
    PencilForm T G' (Mᵀ * c * M) := by
  refine ⟨?_, fun i j k l ↦ ?_⟩
  · rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hM hc.1) hM
  · rw [hc.2]
    simp only [hG, Fin.sum_univ_two, Matrix.mul_apply, transpose_apply]
    ring

/-- **(b) `(M_L)` contracted**:
`Δ' T⟦w,x,y,z⟧ = t'₁₁ H₀⟦w,y⟧H₀⟦x,z⟧ - t'₁₀ H₀⟦w,y⟧H₁⟦x,z⟧ - t'₀₁ H₁⟦w,y⟧H₀⟦x,z⟧ + t'₀₀ H₁⟦w,y⟧H₁⟦x,z⟧`.
Project-local. -/
theorem flatM_tensor {L : K} (h : midFlatM R L) (w x y z : Fin 2 → K) :
    midDetCD R L L * contr4 (midT R) w x y z =
      midQ R L L 1 1 * contr2 (midFlatH R L 0) w y * contr2 (midFlatH R L 0) x z -
        midQ R L L 1 0 * contr2 (midFlatH R L 0) w y * contr2 (midFlatH R L 1) x z -
        midQ R L L 0 1 * contr2 (midFlatH R L 1) w y * contr2 (midFlatH R L 0) x z +
        midQ R L L 0 0 * contr2 (midFlatH R L 1) w y * contr2 (midFlatH R L 1) x z := by
  obtain ⟨hΔ, hM⟩ := h
  set Δ := midDetCD R L L
  have ht : ∀ i j k l, midT R i j k l = ∑ p, ∑ r,
      (Δ⁻¹ • !![midQ R L L 1 1, -midQ R L L 1 0; -midQ R L L 0 1, midQ R L L 0 0]) p r *
        midFlatH R L p i k * midFlatH R L r j l := fun i j k l ↦ by
    have e := hM (i : ℕ) (j : ℕ) (k : ℕ) (l : ℕ)
    simp only [midT, midFlatH, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, smul_eq_mul, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]
    field_simp
    linear_combination e
  rw [contr4_tensor₁₃ ht]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, smul_eq_mul]
  field_simp
  ring

/-- The contraction of `H_p` at points is `q(a, L, b, p)`. Project-local. -/
theorem contr2_midFlatH_vPt (hR : PolyMA R) (L a b : K) (p : Fin 2) :
    contr2 (midFlatH R L p) (vPt a) (vPt b) = midQ R a L b (p : ℕ) := by
  rw [contr2_vPt]
  simp only [midFlatH, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  rw [midQ_affine₁ hR a L b, midQ_affine₃ hR 0 L b, midQ_affine₃ hR 1 L b]
  ring

/-- **Kernel symmetry** of a four-slot form: a kernel pair in slots `(a, c)` is a kernel pair
in slots `(b, d)`. -/
def KerSym (Φ : (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → K) : Prop :=
  ∀ u v : Fin 2 → K, (∀ x z, Φ u x v z = 0) → ∀ w y, Φ w u y v = 0

/-- **The `(ac | bd)` flattening has rank at most two**: every `3 × 3` minor vanishes. -/
def MinorRk2 (Φ : (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → K) : Prop :=
  ∀ w x y z : Fin 3 → Fin 2 → K,
    (Matrix.of fun i j ↦ Φ (w i) (x j) (y i) (z j)).det = 0

/-- **Kernel symmetry from `(M_L)`**. Project-local. -/
theorem kerSym_of_midFlatM (hR : PolyMA R) {L : K} (h : midFlatM R L) :
    KerSym (contr4 (midT R)) := by
  intro u v huv w y
  have hΔ := h.1
  have hD : midDetCD R L L = midQ R L L 0 0 * midQ R L L 1 1 - midQ R L L 0 1 * midQ R L L 1 0 :=
    rfl
  set H := fun p : Fin 2 ↦ contr2 (midFlatH R L p)
  have hk : ∀ k : Fin 2,
      (midQ R L L 1 1 * H 0 u v - midQ R L L 0 1 * H 1 u v) * midQ R L L (k : ℕ) 0 +
        (-midQ R L L 1 0 * H 0 u v + midQ R L L 0 0 * H 1 u v) * midQ R L L (k : ℕ) 1 = 0 :=
    fun k ↦ by
      have e := flatM_tensor h u (vPt L) v (vPt (k : ℕ))
      rw [huv, mul_zero] at e
      simp only [H, contr2_midFlatH_vPt hR, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one] at e ⊢
      linear_combination -e
  have e0 := hk 0
  have e1 := hk 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at e0 e1
  have v0 : midQ R L L 1 1 * H 0 u v - midQ R L L 0 1 * H 1 u v = 0 := by
    have : midDetCD R L L * (midQ R L L 1 1 * H 0 u v - midQ R L L 0 1 * H 1 u v) = 0 := by
      rw [hD]; linear_combination midQ R L L 1 1 * e0 - midQ R L L 0 1 * e1
    exact (mul_eq_zero.mp this).resolve_left hΔ
  have v1 : -midQ R L L 1 0 * H 0 u v + midQ R L L 0 0 * H 1 u v = 0 := by
    have : midDetCD R L L * (-midQ R L L 1 0 * H 0 u v + midQ R L L 0 0 * H 1 u v) = 0 := by
      rw [hD]; linear_combination -midQ R L L 1 0 * e0 + midQ R L L 0 0 * e1
    exact (mul_eq_zero.mp this).resolve_left hΔ
  have h0 : H 0 u v = 0 := by
    have : midDetCD R L L * H 0 u v = 0 := by
      rw [hD]; linear_combination midQ R L L 0 0 * v0 + midQ R L L 0 1 * v1
    exact (mul_eq_zero.mp this).resolve_left hΔ
  have h1 : H 1 u v = 0 := by
    have : midDetCD R L L * H 1 u v = 0 := by
      rw [hD]; linear_combination midQ R L L 1 0 * v0 + midQ R L L 1 1 * v1
    exact (mul_eq_zero.mp this).resolve_left hΔ
  have e := flatM_tensor h w u y v
  simp only [H] at h0 h1
  rw [h0, h1] at e
  simp only [mul_zero, sub_zero, add_zero, zero_sub] at e
  exact (mul_eq_zero.mp e).resolve_left hΔ

/-- **Rank at most two from `(M_L)`**. Project-local. -/
theorem minor_of_midFlatM {L : K} (h : midFlatM R L) : MinorRk2 (contr4 (midT R)) := by
  intro w x y z
  have hΔ := h.1
  set H := fun p : Fin 2 ↦ contr2 (midFlatH R L p)
  let X : Matrix (Fin 3) (Fin 2) K := Matrix.of fun i p ↦ H p (w i) (y i)
  let Y : Matrix (Fin 2) (Fin 3) K := Matrix.of fun p j ↦
    ![midQ R L L 1 1 * H 0 (x j) (z j) - midQ R L L 1 0 * H 1 (x j) (z j),
      -midQ R L L 0 1 * H 0 (x j) (z j) + midQ R L L 0 0 * H 1 (x j) (z j)] p
  have hXY : midDetCD R L L •
      (Matrix.of fun i j ↦ contr4 (midT R) (w i) (x j) (y i) (z j)) = X * Y := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      X, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [flatM_tensor h]
    ring
  have := congrArg Matrix.det hXY
  rw [det_smul, det_three_mul_eq_zero, Fintype.card_fin] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hΔ)

end Tables

/-! ## The pencil step -/

section Pencil

variable {R : MvPolynomial (Fin 8) K}

/-- The contraction of a pencil form. Project-local. -/
theorem contr4_of_pencilForm {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    {G : Fin 2 → Matrix (Fin 2) (Fin 2) K} {c : Matrix (Fin 2) (Fin 2) K}
    (h : PencilForm T G c) (w x y z : Fin 2 → K) :
    contr4 T w x y z = ∑ p, ∑ r, c p r * contr2 (G p) w x * contr2 (G r) y z :=
  contr4_tensor h.2 w x y z

/-- **P1: a rank-one member** of a pencil of linearly independent tables over an algebraically
closed field. Project-local. -/
theorem exists_rankOne_mem_pencil [IsAlgClosed K] (F : Fin 2 → Matrix (Fin 2) (Fin 2) K)
    (hind : ∀ s t : K, s • F 0 + t • F 1 = 0 → s = 0 ∧ t = 0) :
    ∃ (s t : K) (ℓ k : Fin 2 → K), (s ≠ 0 ∨ t ≠ 0) ∧ ℓ ≠ 0 ∧ k ≠ 0 ∧
      s • F 0 + t • F 1 = vecMulVec ℓ k := by
  by_cases hd : (F 0).det = 0
  · have hF : (1 : K) • F 0 + (0 : K) • F 1 ≠ 0 := fun h ↦ one_ne_zero (hind 1 0 h).1
    have hd' : ((1 : K) • F 0 + (0 : K) • F 1).det = 0 := by simpa using hd
    obtain ⟨ℓ, k, hℓ, hk, e⟩ := exists_vecMulVec_of_det_eq_zero hd' hF
    exact ⟨1, 0, ℓ, k, Or.inl one_ne_zero, hℓ, hk, e⟩
  · set d0 := (F 0).det
    set d1 := (F 1).det
    set β := (F 0 + F 1).det - d0 - d1
    have hdet : ∀ s : K, (s • F 0 + (1 : K) • F 1).det = d0 * s ^ 2 + β * s + d1 := by
      intro s
      simp only [d0, d1, β, det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root
      (Polynomial.C d0 * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C d1)
      (by rw [Polynomial.degree_quadratic hd]; decide)
    have hs' : (s • F 0 + (1 : K) • F 1).det = 0 := by
      rw [hdet]
      simpa [Polynomial.IsRoot] using hs
    have hF : s • F 0 + (1 : K) • F 1 ≠ 0 := fun h ↦ one_ne_zero (hind s 1 h).2
    obtain ⟨ℓ, k, hℓ, hk, e⟩ := exists_vecMulVec_of_det_eq_zero hs' hF
    exact ⟨s, 1, ℓ, k, Or.inr one_ne_zero, hℓ, hk, e⟩

private theorem midDetCD_eq_zero_of_left (hR : PolyMA R) (L : K) {ℓ k g : Fin 2 → K}
    {c : Matrix (Fin 2) (Fin 2) K}
    (hpf : PencilForm (midT R) ![vecMulVec ℓ k, vecMulVec ℓ g] c) : midDetCD R L L = 0 := by
  simp only [midDetCD, midQ_eq_contr4 hR, contr4_of_pencilForm hpf, Fin.sum_univ_two,
    contr2_vecMulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

private theorem midDetCD_eq_zero_of_right (hR : PolyMA R) (L : K) {ℓ k g : Fin 2 → K}
    {c : Matrix (Fin 2) (Fin 2) K}
    (hpf : PencilForm (midT R) ![vecMulVec ℓ k, vecMulVec g k] c) : midDetCD R L L = 0 := by
  simp only [midDetCD, midQ_eq_contr4 hR, contr4_of_pencilForm hpf, Fin.sum_univ_two,
    contr2_vecMulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- **P2: a pencil of degenerate members is impossible** under `(M_L)`: if `P = ℓ ⊗ k` and `Q`
span the pencil with `Q⟦ℓ, k⟧ = 0` and `det Q = 0`, contradiction. Project-local. -/
theorem pencil_degenerate_false (hR : PolyMA R) {L : K} (hM : midFlatM R L)
    {ℓ k : Fin 2 → K} {Q c : Matrix (Fin 2) (Fin 2) K} (hℓ : ℓ ≠ 0) (hk : k ≠ 0)
    (hpf : PencilForm (midT R) ![vecMulVec ℓ k, Q] c) (hb : contr2 Q ℓ k = 0)
    (hQ : Q.det = 0) : False := by
  apply hM.1
  by_cases hQ0 : Q = 0
  · have e : Q = vecMulVec ℓ 0 := by
      subst hQ0; ext i j; simp [vecMulVec_apply]
    rw [e] at hpf
    exact midDetCD_eq_zero_of_left hR L hpf
  obtain ⟨m, n, -, -, e⟩ := exists_vecMulVec_of_det_eq_zero hQ hQ0
  rw [e, contr2_vecMulVec] at hb
  rcases mul_eq_zero.mp hb with h | h
  · obtain ⟨a, rfl⟩ := eq_smul_of_vBr_eq_zero h hℓ
    have e' : Q = vecMulVec ℓ (a • n) := by
      rw [e]; ext i j; simp [vecMulVec_apply]; ring
    rw [e'] at hpf
    exact midDetCD_eq_zero_of_left hR L hpf
  · obtain ⟨a, rfl⟩ := eq_smul_of_vBr_eq_zero h hk
    have e' : Q = vecMulVec (a • m) k := by
      rw [e]; ext i j; simp [vecMulVec_apply]; ring
    rw [e'] at hpf
    exact midDetCD_eq_zero_of_right hR L hpf

/-- **The five normal forms** of the middle polynomial: affine forms `ℓ̂, n̂` with `[ℓ, n] ≠ 0`
and `q` one of NF1–NF5 (blueprint `def:n2mp_nf`). -/
def MidNF (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ ℓ n : Fin 2 → K, vBr ℓ n ≠ 0 ∧
    ((∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ a b c d, midQ R a b c d =
        A * (vEv ℓ a * vEv n b * vEv n c * vEv ℓ d) +
          B * (vEv n a * vEv ℓ b * vEv ℓ c * vEv n d)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ a b c d, midQ R a b c d =
        A * (vEv ℓ a * vEv ℓ b * vEv n c * vEv n d) +
          B * (vEv n a * vEv n b * vEv ℓ c * vEv ℓ d)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ a b c d, midQ R a b c d =
        A * (vEv ℓ a * vEv n b * vEv ℓ c * vEv n d) +
          B * (vEv n a * vEv ℓ b * vEv n c * vEv ℓ d)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ a b c d, midQ R a b c d =
        A * (vEv n a * vEv n b * vEv n c * vEv n d) +
          B * (vEv ℓ a * vEv ℓ b * vEv ℓ c * vEv ℓ d)) ∨
      (∃ γ la lb lc ld : K, la ≠ 0 ∧ lb ≠ 0 ∧ lc ≠ 0 ∧ ld ≠ 0 ∧ la * ld = lb * lc ∧
        ∀ a b c d, midQ R a b c d =
          γ * (vEv n a * vEv n b * vEv n c * vEv n d) +
            la * (vEv ℓ a * vEv n b * vEv n c * vEv n d) +
            lb * (vEv n a * vEv ℓ b * vEv n c * vEv n d) +
            lc * (vEv n a * vEv n b * vEv ℓ c * vEv n d) +
            ld * (vEv n a * vEv n b * vEv n c * vEv ℓ d)))

/-- **The five normal forms of a four-slot form**, in brackets (the form-level version of
`MidNF`). -/
def FormNF (Φ : (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → K) : Prop :=
  ∃ ℓ n : Fin 2 → K, vBr ℓ n ≠ 0 ∧
    ((∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w x y z, Φ w x y z =
        A * (vBr ℓ w * vBr n x * vBr n y * vBr ℓ z) +
          B * (vBr n w * vBr ℓ x * vBr ℓ y * vBr n z)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w x y z, Φ w x y z =
        A * (vBr ℓ w * vBr ℓ x * vBr n y * vBr n z) +
          B * (vBr n w * vBr n x * vBr ℓ y * vBr ℓ z)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w x y z, Φ w x y z =
        A * (vBr ℓ w * vBr n x * vBr ℓ y * vBr n z) +
          B * (vBr n w * vBr ℓ x * vBr n y * vBr ℓ z)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w x y z, Φ w x y z =
        A * (vBr n w * vBr n x * vBr n y * vBr n z) +
          B * (vBr ℓ w * vBr ℓ x * vBr ℓ y * vBr ℓ z)) ∨
      (∃ γ la lb lc ld : K, la ≠ 0 ∧ lb ≠ 0 ∧ lc ≠ 0 ∧ ld ≠ 0 ∧ la * ld = lb * lc ∧
        ∀ w x y z, Φ w x y z =
          γ * (vBr n w * vBr n x * vBr n y * vBr n z) +
            la * (vBr ℓ w * vBr n x * vBr n y * vBr n z) +
            lb * (vBr n w * vBr ℓ x * vBr n y * vBr n z) +
            lc * (vBr n w * vBr n x * vBr ℓ y * vBr n z) +
            ld * (vBr n w * vBr n x * vBr n y * vBr ℓ z)))

/-- **The first four normal forms (NF1–NF4) of a four-slot form**, in brackets: the first four
alternatives of `FormNF`. -/
def FormNF14 (Φ : (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → K) : Prop :=
  ∃ ℓ n : Fin 2 → K, vBr ℓ n ≠ 0 ∧
    ((∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w x y z, Φ w x y z =
        A * (vBr ℓ w * vBr n x * vBr n y * vBr ℓ z) +
          B * (vBr n w * vBr ℓ x * vBr ℓ y * vBr n z)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w x y z, Φ w x y z =
        A * (vBr ℓ w * vBr ℓ x * vBr n y * vBr n z) +
          B * (vBr n w * vBr n x * vBr ℓ y * vBr ℓ z)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w x y z, Φ w x y z =
        A * (vBr ℓ w * vBr n x * vBr ℓ y * vBr n z) +
          B * (vBr n w * vBr ℓ x * vBr n y * vBr ℓ z)) ∨
      (∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w x y z, Φ w x y z =
        A * (vBr n w * vBr n x * vBr n y * vBr n z) +
          B * (vBr ℓ w * vBr ℓ x * vBr ℓ y * vBr ℓ z)))

/-- **The fifth normal form (NF5) of a four-slot form**, in brackets: the fifth alternative of
`FormNF`. -/
def FormNF5 (Φ : (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → K) : Prop :=
  ∃ ℓ n : Fin 2 → K, vBr ℓ n ≠ 0 ∧
    ∃ γ la lb lc ld : K, la ≠ 0 ∧ lb ≠ 0 ∧ lc ≠ 0 ∧ ld ≠ 0 ∧ la * ld = lb * lc ∧
      ∀ w x y z, Φ w x y z =
        γ * (vBr n w * vBr n x * vBr n y * vBr n z) +
          la * (vBr ℓ w * vBr n x * vBr n y * vBr n z) +
          lb * (vBr n w * vBr ℓ x * vBr n y * vBr n z) +
          lc * (vBr n w * vBr n x * vBr ℓ y * vBr n z) +
          ld * (vBr n w * vBr n x * vBr n y * vBr ℓ z)

/-- `FormNF14` injects into `FormNF`. Project-local. -/
theorem formNF_of_formNF14 {Φ : (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → K}
    (h : FormNF14 Φ) : FormNF Φ := by
  obtain ⟨ℓ, n, hln, h | h | h | h⟩ := h
  · exact ⟨ℓ, n, hln, Or.inl h⟩
  · exact ⟨ℓ, n, hln, Or.inr (Or.inl h)⟩
  · exact ⟨ℓ, n, hln, Or.inr (Or.inr (Or.inl h))⟩
  · exact ⟨ℓ, n, hln, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩

/-- `FormNF5` injects into `FormNF`. Project-local. -/
theorem formNF_of_formNF5 {Φ : (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → (Fin 2 → K) → K}
    (h : FormNF5 Φ) : FormNF Φ := by
  obtain ⟨ℓ, n, hln, h⟩ := h
  exact ⟨ℓ, n, hln, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩

/-- Form-level normal forms of the corner table give `MidNF`. Project-local. -/
theorem midNF_of_formNF (hR : PolyMA R) (h : FormNF (contr4 (midT R))) : MidNF R := by
  obtain ⟨ℓ, n, hln, h⟩ := h
  refine ⟨ℓ, n, hln, ?_⟩
  rcases h with ⟨A, B, hA, hB, hΦ⟩ | ⟨A, B, hA, hB, hΦ⟩ | ⟨A, B, hA, hB, hΦ⟩ |
    ⟨A, B, hA, hB, hΦ⟩ | ⟨γ, la, lb, lc, ld, ha, hb, hc, hd, hr, hΦ⟩
  · refine Or.inl ⟨A, B, hA, hB, fun a b c d ↦ ?_⟩
    rw [midQ_eq_contr4 hR, hΦ]; simp only [vBr_vPt]; ring
  · refine Or.inr (Or.inl ⟨A, B, hA, hB, fun a b c d ↦ ?_⟩)
    rw [midQ_eq_contr4 hR, hΦ]; simp only [vBr_vPt]; ring
  · refine Or.inr (Or.inr (Or.inl ⟨A, B, hA, hB, fun a b c d ↦ ?_⟩))
    rw [midQ_eq_contr4 hR, hΦ]; simp only [vBr_vPt]; ring
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨A, B, hA, hB, fun a b c d ↦ ?_⟩)))
    rw [midQ_eq_contr4 hR, hΦ]; simp only [vBr_vPt]; ring
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨γ, la, lb, lc, ld, ha, hb, hc, hd, hr,
      fun a b c d ↦ ?_⟩)))
    rw [midQ_eq_contr4 hR, hΦ]; simp only [vBr_vPt]; ring

theorem vBr_zero_left (w : Fin 2 → K) : vBr 0 w = 0 := by simp [vBr]

theorem vBr_zero_right (u : Fin 2 → K) : vBr u 0 = 0 := by simp [vBr]

/-- A vector with zero bracket against both members of a basis is zero. Project-local. -/
theorem eq_zero_of_vBr_eq_zero_of_vBr_eq_zero {ℓ m k : Fin 2 → K} (hlm : vBr ℓ m ≠ 0)
    (h1 : vBr k ℓ = 0) (h2 : vBr k m = 0) : k = 0 := by
  have e := vBr_smul_eq ℓ m k
  rw [h2, vBr_comm ℓ k, h1, neg_zero, zero_smul, zero_smul, add_zero] at e
  exact (smul_eq_zero.mp e).resolve_left hlm

/-- A nonzero multiple: `[u, v] = 0`, `u, v ≠ 0` give `u = a v` with `a ≠ 0`. Project-local. -/
theorem exists_ne_zero_smul_of_vBr_eq_zero {u v : Fin 2 → K} (h : vBr u v = 0) (hu : u ≠ 0)
    (hv : v ≠ 0) : ∃ a : K, a ≠ 0 ∧ u = a • v := by
  obtain ⟨a, rfl⟩ := eq_smul_of_vBr_eq_zero h hv
  exact ⟨a, fun ha ↦ hu (by rw [ha, zero_smul]), rfl⟩

/-- **P3 core**: a pencil form spanned by two rank-one tables `ℓ⊗k`, `m⊗n` with
`[ℓ, m] [k, n] ≠ 0`, under kernel symmetry and the rank-two minors, is one of NF1–NF4
(`FormNF14`). Project-local. -/
theorem pencil_rankOne_pair_nf14 {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    (hker : KerSym (contr4 T)) (hmin : MinorRk2 (contr4 T)) {ℓ k m n : Fin 2 → K}
    {c : Matrix (Fin 2) (Fin 2) K} (hlm : vBr ℓ m ≠ 0) (hkn : vBr k n ≠ 0)
    (hpf : PencilForm T ![vecMulVec ℓ k, vecMulVec m n] c) : FormNF14 (contr4 T) := by
  have hℓ : ℓ ≠ 0 := by rintro rfl; exact hlm (vBr_zero_left m)
  have hm : m ≠ 0 := by rintro rfl; exact hlm (vBr_zero_right ℓ)
  have hk : k ≠ 0 := by rintro rfl; exact hkn (vBr_zero_left n)
  have hn : n ≠ 0 := by rintro rfl; exact hkn (vBr_zero_right k)
  set α := c 0 0
  set β := c 0 1
  set γ := c 1 0
  set δ := c 1 1
  have hdet : α * δ - β * γ ≠ 0 := by have := hpf.1; rwa [det_fin_two] at this
  have hΦ : ∀ w x y z, contr4 T w x y z =
      α * (vBr ℓ w * vBr k x * vBr ℓ y * vBr k z) + β * (vBr ℓ w * vBr k x * vBr m y * vBr n z) +
        γ * (vBr m w * vBr n x * vBr ℓ y * vBr k z) +
          δ * (vBr m w * vBr n x * vBr m y * vBr n z) := by
    intro w x y z
    rw [contr4_of_pencilForm hpf]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      contr2_vecMulVec]
    ring
  have he : vBr ℓ m * vBr k n ≠ 0 := mul_ne_zero hlm hkn
  have hml : vBr m ℓ = -vBr ℓ m := vBr_comm m ℓ
  have hnk : vBr n k = -vBr k n := vBr_comm n k
  have m1 := hmin ![m, m, ℓ] ![n, n, k] ![m, ℓ, m] ![n, k, n]
  have m2 := hmin ![m, m, ℓ] ![n, n, k] ![m, ℓ, ℓ] ![n, k, k]
  have m3 := hmin ![m, ℓ, ℓ] ![n, k, k] ![m, m, ℓ] ![n, n, k]
  have m4 := hmin ![m, ℓ, ℓ] ![n, k, k] ![ℓ, m, ℓ] ![k, n, k]
  simp only [det_fin_three, Matrix.of_apply, hΦ, vBr_self, hml, hnk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at m1 m2 m3 m4
  have h1 : α * β * γ * (vBr ℓ m * vBr k n) ^ 6 = 0 := by linear_combination m1
  have h2 : α * β * δ * (vBr ℓ m * vBr k n) ^ 6 = 0 := by linear_combination m2
  have h3 : α * γ * δ * (vBr ℓ m * vBr k n) ^ 6 = 0 := by linear_combination m3
  have h4 : β * γ * δ * (vBr ℓ m * vBr k n) ^ 6 = 0 := by linear_combination m4
  have he6 := pow_ne_zero 6 he
  have hcase : (β = 0 ∧ γ = 0 ∧ α ≠ 0 ∧ δ ≠ 0) ∨ (α = 0 ∧ δ = 0 ∧ β ≠ 0 ∧ γ ≠ 0) := by
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := fun h ↦ hdet (by rw [hα, h]; ring)
      have hγ : γ ≠ 0 := fun h ↦ hdet (by rw [hα, h]; ring)
      have hδ : δ = 0 := by
        by_contra hδ
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hβ hγ) hδ) he6 h4
      exact Or.inr ⟨hα, hδ, hβ, hγ⟩
    · by_cases hδ : δ = 0
      · have hβ : β ≠ 0 := fun h ↦ hdet (by rw [hδ, h]; ring)
        have hγ : γ ≠ 0 := fun h ↦ hdet (by rw [hδ, h]; ring)
        exact absurd h1 (mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hγ) he6)
      · have hβ : β = 0 := by
          by_contra hβ
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hδ) he6 h2
        have hγ : γ = 0 := by
          by_contra hγ
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα hγ) hδ) he6 h3
        exact Or.inl ⟨hβ, hγ, hα, hδ⟩
  have hlm' : vBr m ℓ ≠ 0 := by rw [hml]; exact neg_ne_zero.mpr hlm
  rcases hcase with ⟨hβ, hγ, hα, hδ⟩ | ⟨hα, hδ, hβ, hγ⟩
  · -- `T = α ℓkℓk + δ mnmn`
    have hs := hker ℓ m (fun x z ↦ by rw [hΦ, hβ, hγ]; simp only [vBr_self]; ring)
    have s1 := hs m m
    have s2 := hs ℓ ℓ
    rw [hΦ, hβ, hγ] at s1 s2
    simp only [vBr_self] at s1 s2
    have t1 : α * vBr ℓ m ^ 2 * (vBr k ℓ * vBr k m) = 0 := by linear_combination s1
    have t2 : δ * vBr m ℓ ^ 2 * (vBr n ℓ * vBr n m) = 0 := by linear_combination s2
    have u1 := (mul_eq_zero.mp t1).resolve_left (mul_ne_zero hα (pow_ne_zero 2 hlm))
    have u2 := (mul_eq_zero.mp t2).resolve_left (mul_ne_zero hδ (pow_ne_zero 2 hlm'))
    rcases mul_eq_zero.mp u1 with hkl | hkm <;> rcases mul_eq_zero.mp u2 with hnl | hnm
    · exact absurd (by
        obtain ⟨a, -, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hkl hk hℓ
        rw [vBr_smul_left, vBr_comm, hnl, neg_zero, mul_zero]) hkn
    · obtain ⟨a, ha, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hkl hk hℓ
      obtain ⟨b, hb, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hnm hn hm
      refine ⟨ℓ, m, hlm, Or.inr (Or.inr (Or.inr ⟨δ * b ^ 2, α * a ^ 2,
        mul_ne_zero hδ (pow_ne_zero 2 hb), mul_ne_zero hα (pow_ne_zero 2 ha),
        fun w x y z ↦ ?_⟩))⟩
      rw [hΦ, hβ, hγ]; simp only [vBr_smul_left]; ring
    · obtain ⟨a, ha, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hkm hk hm
      obtain ⟨b, hb, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hnl hn hℓ
      refine ⟨ℓ, m, hlm, Or.inr (Or.inr (Or.inl ⟨α * a ^ 2, δ * b ^ 2,
        mul_ne_zero hα (pow_ne_zero 2 ha), mul_ne_zero hδ (pow_ne_zero 2 hb),
        fun w x y z ↦ ?_⟩))⟩
      rw [hΦ, hβ, hγ]; simp only [vBr_smul_left]; ring
    · exact absurd (by
        obtain ⟨a, -, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hkm hk hm
        rw [vBr_smul_left, vBr_comm, hnm, neg_zero, mul_zero]) hkn
  · -- `T = β ℓk mn + γ mn ℓk`
    have hs := hker ℓ ℓ (fun x z ↦ by rw [hΦ, hα, hδ]; simp only [vBr_self]; ring)
    have hs' := hker m m (fun x z ↦ by rw [hΦ, hα, hδ]; simp only [vBr_self]; ring)
    have s1 := hs m ℓ
    have s2 := hs' ℓ m
    rw [hΦ, hα, hδ] at s1 s2
    simp only [vBr_self] at s1 s2
    have t1 : β * vBr ℓ m * vBr m ℓ * (vBr k ℓ * vBr n ℓ) = 0 := by linear_combination s1
    have t2 : γ * vBr m ℓ * vBr ℓ m * (vBr n m * vBr k m) = 0 := by linear_combination s2
    have u1 := (mul_eq_zero.mp t1).resolve_left
      (mul_ne_zero (mul_ne_zero hβ hlm) hlm')
    have u2 := (mul_eq_zero.mp t2).resolve_left
      (mul_ne_zero (mul_ne_zero hγ hlm') hlm)
    rcases mul_eq_zero.mp u1 with hkl | hnl <;> rcases mul_eq_zero.mp u2 with hnm | hkm
    · obtain ⟨a, ha, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hkl hk hℓ
      obtain ⟨b, hb, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hnm hn hm
      refine ⟨ℓ, m, hlm, Or.inr (Or.inl ⟨β * (a * b), γ * (a * b),
        mul_ne_zero hβ (mul_ne_zero ha hb), mul_ne_zero hγ (mul_ne_zero ha hb),
        fun w x y z ↦ ?_⟩)⟩
      rw [hΦ, hα, hδ]; simp only [vBr_smul_left]; ring
    · exact absurd (eq_zero_of_vBr_eq_zero_of_vBr_eq_zero hlm hkl hkm) hk
    · exact absurd (eq_zero_of_vBr_eq_zero_of_vBr_eq_zero hlm hnl hnm) hn
    · obtain ⟨a, ha, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hkm hk hm
      obtain ⟨b, hb, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hnl hn hℓ
      refine ⟨ℓ, m, hlm, Or.inl ⟨β * (a * b), γ * (a * b),
        mul_ne_zero hβ (mul_ne_zero ha hb), mul_ne_zero hγ (mul_ne_zero ha hb),
        fun w x y z ↦ ?_⟩⟩
      rw [hΦ, hα, hδ]; simp only [vBr_smul_left]; ring

/-- **P3 core, weak export**: the hypotheses of `pencil_rankOne_pair_nf14`, exporting `FormNF`.
Project-local. -/
theorem pencil_rankOne_pair_nf {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    (hker : KerSym (contr4 T)) (hmin : MinorRk2 (contr4 T)) {ℓ k m n : Fin 2 → K}
    {c : Matrix (Fin 2) (Fin 2) K} (hlm : vBr ℓ m ≠ 0) (hkn : vBr k n ≠ 0)
    (hpf : PencilForm T ![vecMulVec ℓ k, vecMulVec m n] c) : FormNF (contr4 T) :=
  formNF_of_formNF14 (pencil_rankOne_pair_nf14 hker hmin hlm hkn hpf)

/-- `contr2` is linear in the table. Project-local. -/
theorem contr2_smul_add_smul (a b : K) (M N : Matrix (Fin 2) (Fin 2) K) (w x : Fin 2 → K) :
    contr2 (a • M + b • N) w x = a * contr2 M w x + b * contr2 N w x := by
  simp only [contr2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

theorem contr2_zero (w x : Fin 2 → K) : contr2 (0 : Matrix (Fin 2) (Fin 2) K) w x = 0 := by
  simp [contr2]

theorem contr2_smul_right (M : Matrix (Fin 2) (Fin 2) K) (a : K) (w x : Fin 2 → K) :
    contr2 M w (a • x) = a * contr2 M w x := by
  have := contr2_add_smul_right M a 0 w x x
  simpa using this

/-- **Expansion of a contraction in bracket bases**:
`[u,u'][v,v'] M⟦w,x⟧ = [w,u'][x,v'] M⟦u,v⟧ + [w,u'][v,x] M⟦u,v'⟧ + [u,w][x,v'] M⟦u',v⟧ + [u,w][v,x] M⟦u',v'⟧`.
Project-local. -/
theorem contr2_expand (M : Matrix (Fin 2) (Fin 2) K) (u u' v v' w x : Fin 2 → K) :
    vBr u u' * vBr v v' * contr2 M w x =
      vBr w u' * vBr x v' * contr2 M u v + vBr w u' * vBr v x * contr2 M u v' +
        vBr u w * vBr x v' * contr2 M u' v + vBr u w * vBr v x * contr2 M u' v' := by
  simp only [contr2, vJ, vBr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **P3: two base points.** If `P = ℓ ⊗ k` and `Q` span a pencil form with
`b = Q⟦ℓ, k⟧ ≠ 0`, then under kernel symmetry and the minors one of NF1–NF4 holds
(`FormNF14`). Project-local. -/
theorem pencil_two_roots_nf14 {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    (hker : KerSym (contr4 T)) (hmin : MinorRk2 (contr4 T)) {ℓ k : Fin 2 → K}
    {Q c : Matrix (Fin 2) (Fin 2) K} (hpf : PencilForm T ![vecMulVec ℓ k, Q] c)
    (hb : contr2 Q ℓ k ≠ 0) : FormNF14 (contr4 T) := by
  set b := contr2 Q ℓ k
  set P' := b • Q + (-Q.det) • vecMulVec ℓ k with hP'
  have hcP : contr2 P' ℓ k = b ^ 2 := by
    rw [hP', contr2_smul_add_smul, contr2_vecMulVec, vBr_self]; ring
  have hdP : P'.det = 0 := by
    rw [hP', det_add_vecMulVec, det_smul, Fintype.card_fin]
    have : contr2 (b • Q) ℓ k = b * b := by
      have := contr2_smul_add_smul b 0 Q Q ℓ k
      simpa using this
    rw [this]; ring
  have hP0 : P' ≠ 0 := by
    intro h
    rw [h, contr2_zero] at hcP
    exact pow_ne_zero 2 hb hcP.symm
  obtain ⟨m, n, -, -, e⟩ := exists_vecMulVec_of_det_eq_zero hdP hP0
  have hmn : vBr m ℓ * vBr n k = b ^ 2 := by rw [← contr2_vecMulVec, ← e, hcP]
  have hml : vBr m ℓ ≠ 0 := left_ne_zero_of_mul (hmn ▸ pow_ne_zero 2 hb)
  have hnk : vBr n k ≠ 0 := right_ne_zero_of_mul (hmn ▸ pow_ne_zero 2 hb)
  have hlm : vBr ℓ m ≠ 0 := by rw [vBr_comm]; exact neg_ne_zero.mpr hml
  have hkn : vBr k n ≠ 0 := by rw [vBr_comm]; exact neg_ne_zero.mpr hnk
  have hM : (!![1, 0; Q.det / b, b⁻¹] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [det_fin_two_of]; simpa using hb
  have hG : ∀ p i j, (![vecMulVec ℓ k, Q] : Fin 2 → Matrix (Fin 2) (Fin 2) K) p i j =
      ∑ s, (!![1, 0; Q.det / b, b⁻¹] : Matrix (Fin 2) (Fin 2) K) p s *
        (![vecMulVec ℓ k, vecMulVec m n] : Fin 2 → Matrix (Fin 2) (Fin 2) K) s i j := by
    intro p i j
    have eij := congrFun (congrFun e i) j
    simp only [hP', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at eij
    fin_cases p
    · simp
    · simp only [Fin.sum_univ_two, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one]
      rw [← eij]
      field_simp
      ring
  exact pencil_rankOne_pair_nf14 hker hmin hlm hkn (pencilForm_change_basis hpf hM hG)

/-- **P3, weak export**: the hypotheses of `pencil_two_roots_nf14`, exporting `FormNF`.
Project-local. -/
theorem pencil_two_roots_nf {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    (hker : KerSym (contr4 T)) (hmin : MinorRk2 (contr4 T)) {ℓ k : Fin 2 → K}
    {Q c : Matrix (Fin 2) (Fin 2) K} (hpf : PencilForm T ![vecMulVec ℓ k, Q] c)
    (hb : contr2 Q ℓ k ≠ 0) : FormNF (contr4 T) :=
  formNF_of_formNF14 (pencil_two_roots_nf14 hker hmin hpf hb)

/-- **P4: a double base point.** If `P = ℓ ⊗ k` and `Q` span a pencil form with
`Q⟦ℓ, k⟧ = 0` and `det Q ≠ 0`, then under kernel symmetry and the minors NF5 holds
(`FormNF5`). Project-local. -/
theorem pencil_double_root_nf5 {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    (hker : KerSym (contr4 T)) (hmin : MinorRk2 (contr4 T)) {ℓ k : Fin 2 → K}
    {Q c : Matrix (Fin 2) (Fin 2) K} (hℓ : ℓ ≠ 0) (hk : k ≠ 0)
    (hpf : PencilForm T ![vecMulVec ℓ k, Q] c) (hb : contr2 Q ℓ k = 0) (hQ : Q.det ≠ 0) :
    FormNF5 (contr4 T) := by
  obtain ⟨ℓ', hll'⟩ := exists_vBr_ne_zero hℓ
  obtain ⟨k', hkk'⟩ := exists_vBr_ne_zero hk
  set A := c 0 0
  set B := c 0 1
  set C := c 1 0
  set D := c 1 1
  have hdet : A * D - B * C ≠ 0 := by have := hpf.1; rwa [det_fin_two] at this
  have hΦ : ∀ w x y z, contr4 T w x y z =
      A * (vBr ℓ w * vBr k x * (vBr ℓ y * vBr k z)) + B * (vBr ℓ w * vBr k x * contr2 Q y z) +
        C * (contr2 Q w x * (vBr ℓ y * vBr k z)) + D * (contr2 Q w x * contr2 Q y z) := by
    intro w x y z
    rw [contr4_of_pencilForm hpf]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      contr2_vecMulVec]
    ring
  have hYZ := contr2_det Q ℓ ℓ' k k'
  rw [hb] at hYZ
  have hYZ' : contr2 Q ℓ k' * contr2 Q ℓ' k ≠ 0 := by
    intro h
    exact mul_ne_zero (mul_ne_zero hQ hll') hkk' (by linear_combination -hYZ - h)
  have hY := left_ne_zero_of_mul hYZ'
  have hZ := right_ne_zero_of_mul hYZ'
  -- the minor forces `D = 0`
  have m1 := hmin ![ℓ, ℓ, ℓ'] ![k', k', k] ![ℓ, ℓ', ℓ] ![k', k, k']
  simp only [det_fin_three, Matrix.of_apply, hΦ, vBr_self, hb, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at m1
  have hD3 : D ^ 3 * (contr2 Q ℓ k' ^ 4 * contr2 Q ℓ' k ^ 2) = 0 := by linear_combination m1
  have hD : D = 0 := by
    by_contra hD
    exact mul_ne_zero (pow_ne_zero 3 hD) (mul_ne_zero (pow_ne_zero 4 hY) (pow_ne_zero 2 hZ)) hD3
  have hB : B ≠ 0 := fun h ↦ hdet (by rw [hD, h]; ring)
  have hC : C ≠ 0 := fun h ↦ hdet (by rw [hD, h]; ring)
  -- matching: `k ∥ ℓ`
  have hs := hker ℓ ℓ (fun x z ↦ by rw [hΦ, hD]; simp only [vBr_self]; ring)
  have s1 := hs ℓ' ℓ
  rw [hΦ, hD] at s1
  simp only [vBr_self] at s1
  have hrel : vBr k k' * contr2 Q ℓ ℓ = vBr k ℓ * contr2 Q ℓ k' := by
    have := congrArg (contr2 Q ℓ) (vBr_smul_eq k k' ℓ)
    rw [contr2_smul_right, contr2_add_smul_right, hb] at this
    linear_combination this
  have t1 : B * vBr ℓ ℓ' * vBr k ℓ ^ 2 * contr2 Q ℓ k' = 0 := by
    linear_combination vBr k k' * s1 - B * vBr ℓ ℓ' * vBr k ℓ * hrel
  have hkl : vBr k ℓ = 0 := by
    by_contra h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB hll') (pow_ne_zero 2 h)) hY t1
  obtain ⟨κ, hκ, rfl⟩ := exists_ne_zero_smul_of_vBr_eq_zero hkl hk hℓ
  -- the normal form NF5 in the basis `(ℓ', ℓ)`
  have hll : contr2 Q ℓ ℓ = 0 := by
    rw [contr2_smul_right] at hb
    exact (mul_eq_zero.mp hb).resolve_left hκ
  set Y := contr2 Q ℓ ℓ'
  set Z := contr2 Q ℓ' ℓ
  set W := contr2 Q ℓ' ℓ'
  set e := vBr ℓ ℓ'
  have hYZ2 := contr2_det Q ℓ ℓ' ℓ ℓ'
  rw [hll] at hYZ2
  have hYZ2' : Y * Z ≠ 0 := by
    intro h
    exact mul_ne_zero (mul_ne_zero hQ hll') hll' (by linear_combination -hYZ2 - h)
  have hY2 := left_ne_zero_of_mul hYZ2'
  have hZ2 := right_ne_zero_of_mul hYZ2'
  have hQe : ∀ w x, contr2 Q w x =
      (-(Y * (vBr ℓ' w * vBr ℓ x)) - Z * (vBr ℓ w * vBr ℓ' x) + W * (vBr ℓ w * vBr ℓ x)) /
        e ^ 2 := by
    intro w x
    have := contr2_expand Q ℓ ℓ' ℓ ℓ' w x
    rw [hll, vBr_comm w ℓ', vBr_comm x ℓ'] at this
    field_simp
    linear_combination this
  have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 hll'
  have hl'l : vBr ℓ' ℓ ≠ 0 := by rw [vBr_comm]; exact neg_ne_zero.mpr hll'
  refine ⟨ℓ', ℓ, hl'l, ⟨A * κ ^ 2 + (B + C) * κ * W / e ^ 2,
    -(C * κ * Y) / e ^ 2, -(C * κ * Z) / e ^ 2, -(B * κ * Y) / e ^ 2, -(B * κ * Z) / e ^ 2,
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hC hκ) hY2)) he2,
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hC hκ) hZ2)) he2,
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hB hκ) hY2)) he2,
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hB hκ) hZ2)) he2,
    (by ring), fun w x y z ↦ ?_⟩⟩
  rw [hΦ, hD, hQe w x, hQe y z]
  simp only [vBr_smul_left]
  field_simp
  ring

/-- **P4, weak export**: the hypotheses of `pencil_double_root_nf5`, exporting `FormNF`.
Project-local. -/
theorem pencil_double_root_nf {T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K}
    (hker : KerSym (contr4 T)) (hmin : MinorRk2 (contr4 T)) {ℓ k : Fin 2 → K}
    {Q c : Matrix (Fin 2) (Fin 2) K} (hℓ : ℓ ≠ 0) (hk : k ≠ 0)
    (hpf : PencilForm T ![vecMulVec ℓ k, Q] c) (hb : contr2 Q ℓ k = 0) (hQ : Q.det ≠ 0) :
    FormNF (contr4 T) :=
  formNF_of_formNF5 (pencil_double_root_nf5 hker hmin hℓ hk hpf hb hQ)

/-- **The pencil step**: over an algebraically closed field, for multi-affine `R`, the
flattening identities `(N_O)` and `(M_L)` force one of the five normal forms. Scope: necessity
of the normal forms only; no converse, no `U₂` determinant, the middle stratum is not
classified; N2, O2 and BHCC stay open. -/
theorem midNF_of_flat [IsAlgClosed K] (hR : PolyMA R) {O L : K} (hN : midFlatN R O)
    (hM : midFlatM R L) : MidNF R := by
  apply midNF_of_formNF hR
  have hpf := pencilForm_of_midFlatN hN
  obtain ⟨s, t, ℓ, k, hst, hℓ, hk, e⟩ :=
    exists_rankOne_mem_pencil (midFlatF R O) (indep_of_midFlatN hR hN)
  set F := midFlatF R O
  have he : ∀ i j, vecMulVec ℓ k i j = s * F 0 i j + t * F 1 i j := fun i j ↦ by
    rw [← e]; simp
  have key : ∃ (Q c' : Matrix (Fin 2) (Fin 2) K),
      PencilForm (midT R) ![vecMulVec ℓ k, Q] c' := by
    by_cases ht : t = 0
    · have hs : s ≠ 0 := hst.resolve_right (not_not.mpr ht)
      refine ⟨F 1, _, pencilForm_change_basis (M := !![s⁻¹, 0; 0, 1]) hpf ?_ ?_⟩
      · rw [det_fin_two_of]; simpa using hs
      · intro p i j
        fin_cases p
        · simp only [Fin.zero_eta, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
            Matrix.cons_val_fin_one, he, ht]
          field_simp
          ring
        · simp [Fin.sum_univ_two]
    · refine ⟨F 0, _, pencilForm_change_basis (M := !![0, 1; t⁻¹, -s / t]) hpf ?_ ?_⟩
      · rw [det_fin_two_of]; simpa using ht
      · intro p i j
        fin_cases p
        · simp [Fin.sum_univ_two]
        · simp only [Fin.mk_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
            Matrix.cons_val_fin_one, he]
          field_simp
          ring
  obtain ⟨Q, c', hpf'⟩ := key
  have hker := kerSym_of_midFlatM hR hM
  have hmin := minor_of_midFlatM hM
  by_cases hb : contr2 Q ℓ k = 0
  · by_cases hQ : Q.det = 0
    · exact (pencil_degenerate_false hR hM hℓ hk hpf' hb hQ).elim
    · exact pencil_double_root_nf hker hmin hℓ hk hpf' hb hQ
  · exact pencil_two_roots_nf hker hmin hpf' hb

end Pencil

/-! ## The `U₂` determinant and middle necessity -/

noncomputable section U2

variable {R : MvPolynomial (Fin 8) K}

/-- A renamed slope polynomial evaluates to the slope of the face read off through the map. -/
private theorem eval_rename_slopePoly_mid {c : Fin 8 → Fin 11} {z : Fin 11 → K}
    {L : Fin 8 → K} (hc : ∀ v, v ≠ 7 → z (c v) = L v) :
    eval z (rename c (slopePoly R)) = slope (evalP R) L := by
  rw [eval_rename, eval_slopePoly]
  exact slope_congr_vars fun v _ hv ↦ hc v hv

set_option maxHeartbeats 1600000 in
/-- **The `U₂` determinant of the middle stratum**: over an infinite field, for irreducible
multi-affine `R` with `vars R = {2, 4, 6, 7}`, the cleared determinant `D₄` at upper face `U₂`
is nonzero. No generic agreement hypothesis. Proved by one sweep of `x₃₄` (slot 6 of the face
`234`), which moves only `x₂₃₄` (position 6 of `U₂`). Project-local. -/
theorem upperDetAt_ne_zero_middle [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = principalSupport 2) : upperDetAt R 4 1 ≠ 0 := by
  intro hU
  have h7R : (7 : Fin 8) ∈ R.vars := by rw [hv]; simp [principalSupport]
  have h4R : (4 : Fin 8) ∈ R.vars := by rw [hv]; simp [principalSupport]
  have h6R : (6 : Fin 8) ∈ R.vars := by rw [hv]; simp [principalSupport]
  have h7 : R.degreeOf 7 = 1 := by
    have := hR 7
    have := mem_vars_iff_degreeOf_ne_zero.mp h7R
    omega
  have hD4 := splitDet_ne_zero hirr hR h7 (t := 4) (by decide) h4R
  have hD6 := splitDet_ne_zero hirr hR h7 (t := 6) (by decide) h6R
  have hS0 := slopePoly_ne_zero_of_mem hR h7R
  have hv26 : ∀ v ∈ (splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4).vars,
      v = 2 ∨ v = 6 := by
    intro v hv'
    obtain ⟨hv4, hv7, hvR⟩ := mem_vars_splitDet hv'
    rw [hv] at hvR
    simp only [principalSupport, Matrix.cons_val, Finset.mem_insert,
      Finset.mem_singleton] at hvR
    rcases hvR with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd rfl hv4
    · exact Or.inr rfl
    · exact absurd rfl hv7
  set H : MvPolynomial (Fin 11) K := rename ![0, 1, 2, 3, 5, 6, 8, 4] (slopePoly R) *
    rename ![0, 1, 2, 4, 5, 7, 9, 3] (slopePoly R) *
    rename ![0, 2, 3, 4, 8, 9, 10, 1] (slopePoly R) *
    rename ![0, 2, 3, 4, 8, 9, 10, 1] (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6)
    with hH
  have hH0 : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_ne_zero_of_injective (by decide) hS0)
      (rename_ne_zero_of_injective (by decide) hS0)) (rename_ne_zero_of_injective (by decide) hS0))
      (rename_ne_zero_of_injective (by decide) hD6)
  have hsl : ∀ z, eval z H ≠ 0 →
      ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 1 k)) ≠ 0 := by
    intro z hz k
    rw [hH, map_mul, map_mul, map_mul] at hz
    have hz' := left_ne_zero_of_mul hz
    have e0 : eval z (rename ![0, 1, 2, 3, 5, 6, 8, 4] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₁₂₃ := eval_rename_slopePoly_mid fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₁₂₃, face, initialOfCoords]
    have e1 : eval z (rename ![0, 1, 2, 4, 5, 7, 9, 3] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₁₂₄ := eval_rename_slopePoly_mid fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₁₂₄, face, initialOfCoords]
    have e2 : eval z (rename ![0, 2, 3, 4, 8, 9, 10, 1] (slopePoly R)) =
        slope (evalP R) (initialOfCoords z).faceLower₂₃₄ := eval_rename_slopePoly_mid fun v hv ↦ by
      fin_cases v <;> first | exact absurd rfl hv | simp [Initial.faceLower₂₃₄, face, initialOfCoords]
    rw [e0, e1, e2] at hz'
    fin_cases k
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul hz')
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul hz')
    · exact right_ne_zero_of_mul hz'
  have hzero : ∀ z, eval z H ≠ 0 → eval ((initialOfCoords z).upperFace (evalP R) 1)
      (splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4) = 0 := by
    intro z hz
    have e := eval_upperDetAt hR z 4 1 (hsl z hz)
    rw [hU, map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsl z hz k))
  have hpos2 : ∀ z : Fin 11 → K, (initialOfCoords z).upperFace (evalP R) 1 2 = z 8 := by
    intro z; simp [Initial.upperFace, Initial.faceUpper₂, face, initialOfCoords]
  have hL : ∀ (z : Fin 11 → K) s, (initialOfCoords (update z 10 s)).faceLower₂₃₄ =
      update (initialOfCoords z).faceLower₂₃₄ 6 s := by
    intro z s; funext i; fin_cases i <;> simp [Initial.faceLower₂₃₄, face, initialOfCoords]
  -- the sweep of `x₃₄`: it moves only `x₂₃₄`, position 6 of `U₂`
  have sweep : ∀ z, eval z H ≠ 0 → ∀ a, eval (update ((initialOfCoords z).upperFace
      (evalP R) 1) 6 a) (splitA₀ R 4 * splitB₁ R 4 - splitA₁ R 4 * splitB₀ R 4) = 0 := by
    intro z hz a
    have hzD : eval (initialOfCoords z).faceLower₂₃₄
        (splitA₀ R 6 * splitB₁ R 6 - splitA₁ R 6 * splitB₀ R 6) ≠ 0 := by
      have hz' := hz
      rw [hH, map_mul] at hz'
      have hz'' := right_ne_zero_of_mul hz'
      rwa [eval_rename_of_eq (L := (initialOfCoords z).faceLower₂₃₄) fun v hv ↦ by
        have hv7 : v ≠ 7 := (mem_vars_splitDet hv).2.1
        fin_cases v <;> first | exact absurd rfl hv7 |
          simp [Initial.faceLower₂₃₄, face, initialOfCoords]] at hz''
    refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz 10)
      (φ := fun s ↦ solve (evalP R) (update (initialOfCoords z).faceLower₂₃₄ 6 s)) ?_
      (fun s hs ↦ ?_) a
    · intro s hs s' hs' he
      have hr := hsl _ hs 2
      have hr' := hsl _ hs' 2
      change slope (evalP R) (initialOfCoords (update z 10 s)).faceLower₂₃₄ ≠ 0 at hr
      change slope (evalP R) (initialOfCoords (update z 10 s')).faceLower₂₃₄ ≠ 0 at hr'
      rw [hL] at hr hr'
      exact solve_update_split_inj hR (by decide) hzD hr hr' he
    · rw [← hzero _ hs]
      refine evalP_congr_vars fun v hv ↦ ?_
      rcases hv26 v hv with rfl | rfl
      · rw [update_of_ne (by decide), hpos2, hpos2, update_of_ne (by decide)]
      · rw [update_self]
        show _ = (initialOfCoords (update z 10 s)).x₂₃₄ (evalP R)
        rw [Initial.x₂₃₄, hL]
  apply hD4
  refine eq_zero_of_forall_eval_comp hH0 {2} (c := ![0, 1, 8, 2, 3, 4, 5, 6]) (by decide)
    fun z hz p hp ↦ ?_
  rw [← sweep z hz (p 6)]
  refine evalP_congr_vars fun v hv ↦ ?_
  rcases hv26 v hv with rfl | rfl
  · rw [update_of_ne (by decide), hpos2, hp 2 (by simp)]
    rfl
  · rw [update_self]

/-- **The reversed `U₂` determinant**: under the hypotheses of `upperDetAt_ne_zero_middle`, the
same determinant of the reversal `rename (Symmetry.gen 2) R` is nonzero. Project-local. -/
theorem upperDetAt_ne_zero_middle_rev [Infinite K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = principalSupport 2) : upperDetAt (rename (Symmetry.gen 2) R) 4 1 ≠ 0 := by
  have hv' : (rename (Symmetry.gen 2) R).vars = principalSupport 2 := by
    ext j
    rw [mem_vars_rename_gen_two_iff, hv]
    fin_cases j <;> simp [principalSupport, Symmetry.gen, Symmetry.genFun]
  exact upperDetAt_ne_zero_middle (irreducible_rename_gen_two hirr) (polyMA_rename_gen_two hR) hv'

/-- **Middle necessity**: over an algebraically closed field, an irreducible multi-affine `R`
with `vars R = {2, 4, 6, 7}` and generic agreement has one of the five normal forms `MidNF`.
Scope: necessity only; the converse `MidNF ⇒ GenericAgree`, nonempty domains, the separation of
the five families, the middle classification, N2, O2 and BHCC stay open. -/
theorem midNF_of_genericAgree [IsAlgClosed K] (hirr : Irreducible R) (hR : PolyMA R)
    (hv : R.vars = principalSupport 2) (hG : GenericAgree (evalP R)) : MidNF R := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨O, hO⟩ := midFlatN_of_genericAgree hirr hR hv hG (upperDetAt_ne_zero_middle hirr hR hv)
  obtain ⟨L, hL⟩ := midFlatM_of_genericAgree hirr hR hv hG
    (upperDetAt_ne_zero_middle_rev hirr hR hv)
  exact midNF_of_flat hR hO hL

end U2

end IntegrableSystems.CubeType
