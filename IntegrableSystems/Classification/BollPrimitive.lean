module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Relatively prime factors and degree bookkeeping in `MvPolynomial σ K`

Blueprint chapter `Classification_BollPrimitive`.

Unique-factorization lemmas for the single-quad port of Boll's Lemma 3.6, stated for an
arbitrary index type `σ` over a field `K`. "Free of `i`" means `p.degreeOf i = 0`.

* `NoFreeFactor`, `NondegIn`: every divisor free of a variable is a unit; degree two in one
  variable plus no free factor in another.
* `degreeOf_le_of_dvd`, `degreeOf_eq_zero_of_dvd`: divisors of nonzero polynomials do not raise
  degrees.
* `dvd_of_mul_cross`: a cross identity `(fN)G₁ = (fD)G₀` with `N, D` relatively prime.
* `degreeOf_eq_two_of_sq_mul_eq`: the main-case degree argument of Lemma 3.6.
* `zeroAt`, `zeroAt_of_free`, `zeroAt_X_mul`: substituting `0` for one variable.
* `dvd_of_dvd_add_X_mul`, `degreeOf_add_X_mul`: the two coefficients of `N + X_i D`.
* `free_of_sq_dvd`: the doubly-active case of Lemma 3.6.

Scope: no Boll-specific content; relative primality is `IsRelPrime` (not `IsCoprime`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

/-! ## Project-local Mathlib supplement — relatively prime factors in `MvPolynomial σ K` -/

variable {σ : Type*} {K : Type*} [Field K]

/-- Every divisor of `h` free of `j` is a unit (project-local: Boll L3.6 nondegeneracy). -/
def NoFreeFactor (h : MvPolynomial σ K) (j : σ) : Prop :=
  ∀ p : MvPolynomial σ K, p ∣ h → p.degreeOf j = 0 → IsUnit p

/-- `h` has degree exactly two in `i` and no nonconstant factor free of `j`
(project-local: explicit replacement for Boll's "non-degenerate"). -/
def NondegIn (h : MvPolynomial σ K) (i j : σ) : Prop :=
  h.degreeOf i = 2 ∧ NoFreeFactor h j

/-- A divisor of a nonzero polynomial has no larger degree in any variable (project-local). -/
theorem degreeOf_le_of_dvd {p g : MvPolynomial σ K} (hpg : p ∣ g) (hg : g ≠ 0) (i : σ) :
    p.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨r, rfl⟩ := hpg
  have hp : p ≠ 0 := left_ne_zero_of_mul hg
  have hr : r ≠ 0 := right_ne_zero_of_mul hg
  rw [degreeOf_mul_eq hp hr]
  omega

/-- A divisor of a nonzero polynomial free of `i` is free of `i` (project-local). -/
theorem degreeOf_eq_zero_of_dvd {p g : MvPolynomial σ K} (hpg : p ∣ g) (hg : g ≠ 0) {i : σ}
    (hgi : g.degreeOf i = 0) : p.degreeOf i = 0 := by
  have := degreeOf_le_of_dvd hpg hg i
  omega

private theorem degreeOf_eq_zero_of_isUnit {u : MvPolynomial σ K} (hu : IsUnit u) (i : σ) :
    u.degreeOf i = 0 :=
  degreeOf_eq_zero_of_dvd hu.dvd one_ne_zero (by simp)

/-- A cross identity with a relatively prime pair transfers divisibility (project-local). -/
theorem dvd_of_mul_cross {N D f G₀ G₁ : MvPolynomial σ K} (hND : IsRelPrime N D) (hf : f ≠ 0)
    (h : f * N * G₁ = f * D * G₀) : D ∣ G₁ ∧ N ∣ G₀ := by
  have h' : N * G₁ = D * G₀ := by
    rw [mul_assoc, mul_assoc] at h
    exact mul_left_cancel₀ hf h
  exact ⟨hND.symm.dvd_of_dvd_mul_left ⟨G₀, h'⟩, hND.dvd_of_dvd_mul_left ⟨G₁, h'.symm⟩⟩

/-- Main case of Boll's Lemma 3.6 (single quad): from `f² c = h² k` the factor `f` has
degree two in `a` (project-local unique-factorization argument). -/
theorem degreeOf_eq_two_of_sq_mul_eq {a e t : σ} {f c h k : MvPolynomial σ K}
    (hf : f.degreeOf t = 0) (hht : h.degreeOf t = 0) (hh : NondegIn h a e) (hk : NondegIn k e t)
    (hc : c.degreeOf e ≤ 2) (hid : f ^ 2 * c = h ^ 2 * k) : f.degreeOf a = 2 := by
  have hh0 : h ≠ 0 := by
    rintro rfl
    have := hh.1
    rw [degreeOf_zero] at this
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := hk.1
    rw [degreeOf_zero] at this
    omega
  have hf2c : f ^ 2 * c ≠ 0 := hid ▸ mul_ne_zero (pow_ne_zero 2 hh0) hk0
  have hf20 : f ^ 2 ≠ 0 := left_ne_zero_of_mul hf2c
  have hf0 : f ≠ 0 := fun h0 => hf20 (by rw [h0]; ring)
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hf2c
  -- Step 1: `k ∣ c`.
  have hrel : IsRelPrime k (f ^ 2) := by
    intro p hpk hpf
    refine hk.2 p hpk (degreeOf_eq_zero_of_dvd hpf hf20 ?_)
    rw [degreeOf_pow_eq _ _ _ hf0, hf]
  have hkc : k ∣ c := hrel.dvd_of_dvd_mul_left ⟨h ^ 2, by rw [hid]; ring⟩
  -- Step 2: `c = k m` with `f² m = h²` and `m` free of `e`.
  obtain ⟨m, rfl⟩ := hkc
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hc0
  have hfm : f ^ 2 * m = h ^ 2 := by
    apply mul_left_cancel₀ hk0
    calc k * (f ^ 2 * m) = f ^ 2 * (k * m) := by ring
      _ = h ^ 2 * k := hid
      _ = k * h ^ 2 := by ring
  have hme : m.degreeOf e = 0 := by
    rw [degreeOf_mul_eq hk0 hm0, hk.1] at hc
    omega
  -- Step 3: `m` is a unit.
  have hmu : IsUnit m := by
    by_contra hnu
    obtain ⟨π, hπ, hπm⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm0
    have hπh : π ∣ h := hπ.prime.dvd_of_dvd_pow (hπm.trans ⟨f ^ 2, by rw [← hfm]; ring⟩)
    exact hπ.not_isUnit (hh.2 π hπh (degreeOf_eq_zero_of_dvd hπm hm0 hme))
  -- Step 4: compare degrees in `a`.
  have hma : m.degreeOf a = 0 := degreeOf_eq_zero_of_isUnit hmu a
  have hdeg := congrArg (degreeOf a) hfm
  rw [degreeOf_mul_eq hf20 hm0, degreeOf_pow_eq _ _ _ hf0, degreeOf_pow_eq _ _ _ hh0, hma,
    hh.1] at hdeg
  omega

section Subst

variable [DecidableEq σ]

/-- The `K`-algebra endomorphism `X_i ↦ 0`, `X_j ↦ X_j` (`j ≠ i`) (project-local). -/
noncomputable def zeroAt (i : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun j => if j = i then 0 else X j

/-- `zeroAt i` fixes polynomials free of `i` (project-local). -/
theorem zeroAt_of_free {i : σ} {p : MvPolynomial σ K} (hp : p.degreeOf i = 0) :
    zeroAt i p = p := by
  have key : ((zeroAt i : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) :
      MvPolynomial σ K →+* MvPolynomial σ K) p = (RingHom.id _) p := by
    refine hom_congr_vars ?_ ?_ rfl
    · ext c
      simp [zeroAt]
    · intro j hj _
      have hji : j ≠ i := by
        rintro rfl
        exact (mem_vars_iff_degreeOf_ne_zero.mp hj) hp
      simp [zeroAt, hji]
  simpa using key

/-- `zeroAt i` kills `X_i · D` (project-local). -/
theorem zeroAt_X_mul (i : σ) (D : MvPolynomial σ K) : zeroAt i (X i * D) = 0 := by
  simp [zeroAt]

/-- A divisor free of `i` of `N + X_i D` (with `N, D` free of `i`) divides `N` and `D`
(project-local). -/
theorem dvd_of_dvd_add_X_mul {i : σ} {p N D : MvPolynomial σ K} (hp : p.degreeOf i = 0)
    (hN : N.degreeOf i = 0) (hD : D.degreeOf i = 0) (hdvd : p ∣ N + X i * D) :
    p ∣ N ∧ p ∣ D := by
  have hz : zeroAt i (N + X i * D) = N := by
    rw [map_add, zeroAt_X_mul, zeroAt_of_free hN, add_zero]
  by_cases hp0 : p = 0
  · subst hp0
    have hL : N + X i * D = 0 := zero_dvd_iff.mp hdvd
    have hN0 : N = 0 := by rw [← hz, hL, map_zero]
    rw [hN0, zero_add] at hL
    have hD0 : D = 0 := (mul_eq_zero.mp hL).resolve_left (X_ne_zero i)
    subst hN0
    subst hD0
    exact ⟨dvd_rfl, dvd_rfl⟩
  obtain ⟨r, hr⟩ := hdvd
  have hpN : p ∣ N := ⟨zeroAt i r, by rw [← hz, hr, map_mul, zeroAt_of_free hp]⟩
  have hpXD : p ∣ X i * D := by
    have : X i * D = (N + X i * D) - N := by ring
    rw [this]
    exact dvd_sub ⟨r, hr⟩ hpN
  have hrel : IsRelPrime p (X i) := by
    intro u hup huX
    obtain ⟨w, hw⟩ := huX
    rcases (X_prime (σ := σ) (R := K) (i := i)).irreducible.isUnit_or_isUnit hw with hu | hwu
    · exact hu
    · exfalso
      have hu0 : u ≠ 0 := by
        rintro rfl
        exact X_ne_zero (R := K) i (by rw [hw, zero_mul])
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact X_ne_zero (R := K) i (by rw [hw, mul_zero])
      have hdeg := congrArg (degreeOf i) hw
      rw [degreeOf_mul_eq hu0 hw0, degreeOf_eq_zero_of_isUnit hwu,
        degreeOf_eq_zero_of_dvd hup hp0 hp, degreeOf_X] at hdeg
      simp at hdeg
  exact ⟨hpN, hrel.dvd_of_dvd_mul_left hpXD⟩

/-- For `a ≠ i` and `N, D` free of `i`: `deg_a (N + X_i D) = max (deg_a N) (deg_a D)`
(project-local). -/
theorem degreeOf_add_X_mul {a i : σ} (hai : a ≠ i) {N D : MvPolynomial σ K}
    (hN : N.degreeOf i = 0) (hD : D.degreeOf i = 0) :
    (N + X i * D).degreeOf a = max (N.degreeOf a) (D.degreeOf a) := by
  have hXD : (X i * D).degreeOf a = D.degreeOf a := by
    rw [mul_comm]
    exact degreeOf_mul_X_of_ne D hai
  refine le_antisymm ?_ (max_le ?_ ?_)
  · exact hXD ▸ degreeOf_add_le a N (X i * D)
  · rw [degreeOf_le_iff]
    intro m hm
    have hmi : m i = 0 := by
      have := monomial_le_degreeOf i hm
      omega
    apply monomial_le_degreeOf
    have hc : (N + X i * D).coeff m = N.coeff m := by
      simp [coeff_X_mul', hmi]
    rw [mem_support_iff, hc]
    exact mem_support_iff.mp hm
  · rw [degreeOf_le_iff]
    intro m hm
    have hmi : m i = 0 := by
      have := monomial_le_degreeOf i hm
      omega
    have hmem : Finsupp.single i 1 + m ∈ (N + X i * D).support := by
      have hN0 : N.coeff (Finsupp.single i 1 + m) = 0 := by
        by_contra hne
        have := monomial_le_degreeOf i (mem_support_iff.mpr hne)
        simp at this
        omega
      have hc : (N + X i * D).coeff (Finsupp.single i 1 + m) = D.coeff m := by
        simp [coeff_X_mul, hN0]
      rw [mem_support_iff, hc]
      exact mem_support_iff.mp hm
    have := monomial_le_degreeOf a hmem
    simpa [Finsupp.single_apply, Ne.symm hai] using this

/-- Doubly-active case of Boll's Lemma 3.6 (single quad): if `(N + X_t D)² ∣ h² k` with `N, D`
relatively prime and free of `t`, `h` free of `t` and `k` free of `a`, then `N, D` are free of `a`
(project-local unique-factorization argument). -/
theorem free_of_sq_dvd {a t : σ} (hat : a ≠ t) {N D h k : MvPolynomial σ K}
    (hND : IsRelPrime N D) (hN : N.degreeOf t = 0) (hD : D.degreeOf t = 0) (hh0 : h ≠ 0)
    (hht : h.degreeOf t = 0) (hk0 : k ≠ 0) (hka : k.degreeOf a = 0)
    (hdvd : (N + X t * D) ^ 2 ∣ h ^ 2 * k) : N.degreeOf a = 0 ∧ D.degreeOf a = 0 := by
  have hLh : IsRelPrime (N + X t * D) h := by
    intro p hpL hph
    have hpt := degreeOf_eq_zero_of_dvd hph hh0 hht
    obtain ⟨h1, h2⟩ := dvd_of_dvd_add_X_mul hpt hN hD hpL
    exact hND h1 h2
  have hL2k : (N + X t * D) ^ 2 ∣ k := (hLh.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left hdvd
  have hLk : N + X t * D ∣ k := (dvd_pow_self _ two_ne_zero).trans hL2k
  have hLa := degreeOf_eq_zero_of_dvd hLk hk0 hka
  rw [degreeOf_add_X_mul hat hN hD] at hLa
  omega

end Subst

end IntegrableSystems.CubeType
