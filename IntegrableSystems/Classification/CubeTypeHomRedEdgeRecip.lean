module

public import IntegrableSystems.Classification.CubeTypeHomRedLinWitness
public import IntegrableSystems.Classification.CubeTypeHomRedEdgeQuad
public import IntegrableSystems.Classification.CubeTypeHomRedLinPull
public import IntegrableSystems.Classification.CubeTypeDeclSound
public import IntegrableSystems.Classification.CubeTypeU0DeclParams
public import IntegrableSystems.Classification.CubeTypeU0DeclBridge
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# Edge kernels at content degrees four and five by inversion

Blueprint chapter `Classification_CubeTypeHomRedEdgeRecip` (queue Q18, O2-E (b2)).

The anti-diagonal pullback `g₀ = (0, 1, 1, 0)` is an involution on multi-affine polynomials. It
maps the low edge forms `edgeLin e p a` (content degree one) and `edgeQuad e p q` (content degree
two) to the high forms `antiEdge e p a` (content degree five) and `antiEdgeQuad e p q` (content
degree four). Under generic agreement both directions are declared steps, so the high forms are
classified by the known orbits `ELOrbit` / `EQOrbit` (characteristic zero). One kind of the
reducible list; not O2-complete, not BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedEdgeRecip

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.HomRedLinPull
  (edgeLin antiEdge LinEData ELOrbit polyMA_edgeLin cubePull_edgeLin_anti u0DeclEquiv_edgeLin_iff)
open IntegrableSystems.CubeType.HomRedEdgeQuad
  (edgeQuad antiQuadOn antiEdgeQuad QuadEData EQOrbit polyMA_edgeQuad cubePull_edgeQuad_anti
    u0DeclEquiv_edgeQuad_iff)
open IntegrableSystems.CubeType.HomRedQuadPull (quadPoly)
open IntegrableSystems.CubeType.HomRedLinWitness (exists_mobiusPoleWitness_linKernel)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the anti-diagonal involution -/

section Invol

/-- **The anti-diagonal pullback is an involution** on multi-affine polynomials (any field):
`gmul g₀ g₀ = (1, 0, 0, 1)`. Project-local (Q18). -/
theorem cubePull_cubePull_anti {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    cubePull (cubePull P (fun _ ↦ ((0 : K), 1, 1, 0))) (fun _ ↦ (0, 1, 1, 0)) = P := by
  rw [cubePull_cubePull hP]
  have : (fun _ : Fin 8 ↦ gmul ((0 : K), (1 : K), (1 : K), (0 : K)) (0, 1, 1, 0)) =
      fun _ ↦ (1, 0, 0, 1) := by
    funext _; simp [gmul]
  rw [this, cubePull_id hP]

/-- **The backward anti-diagonal step** (any field): a pole witness at `(0, 1)` for the
pullback makes the pullback a declared step back to `P`. Project-local (Q18). -/
theorem u0DeclStep_cubePull_anti_inv {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hv : ∃ v, MobiusPoleWitness (evalP (cubePull P (fun _ ↦ ((0 : K), 1, 1, 0)))) 0 1 v) :
    U0DeclStep (evalP (cubePull P (fun _ ↦ ((0 : K), 1, 1, 0)))) (evalP P) := by
  have h := u0DeclStep_cubePull_const (polyMA_cubePull P (fun _ ↦ ((0 : K), 1, 1, 0)))
    (g := ((0 : K), 1, 1, 0)) (by simp [gdet]) hv
  rwa [cubePull_cubePull_anti hP] at h

end Invol

/-! ## The high forms as pullbacks, and their witnesses -/

section Witness

/-- **The degree-five edge form is the anti-diagonal pullback** of `edgeLin` (any field).
Project-local (Q18). -/
theorem antiEdge_eq_cubePull {e : Fin 8} {p : K} {a : Fin 8 → K} (hd : LinEData e p a) :
    antiEdge e p a = cubePull (edgeLin e p a) (fun _ ↦ (0, 1, 1, 0)) := by
  obtain ⟨he3, -, hae, h7, -⟩ := hd
  have he7 : e ≠ 7 := by rcases he3 with rfl | rfl | rfl <;> decide
  rw [cubePull_edgeLin_anti he7 p hae h7 1 1]
  simp

/-- **The degree-six edge form is the anti-diagonal pullback** of `edgeQuad` (any field).
Project-local (Q18). -/
theorem antiEdgeQuad_eq_cubePull {e : Fin 8} {p : K} {q : Fin 8 → Fin 8 → K}
    (hd : QuadEData e p q) :
    antiEdgeQuad e p q = cubePull (edgeQuad e p q) (fun _ ↦ (0, 1, 1, 0)) := by
  obtain ⟨he3, -, hsym, hdiag, hqe, hq7, -⟩ := hd
  have he7 : e ≠ 7 := by rcases he3 with rfl | rfl | rfl <;> decide
  rw [cubePull_edgeQuad_anti he7 p hsym hdiag hqe hq7 1 1]
  simp

/-- Copy of the private `hlw_notMem_vars_prod` (HomRedLinWitness). -/
private theorem her_notMem_vars_prod {ι : Type*} (c : K) (S : Finset ι) (σ : ι → Fin 8)
    (h : ∀ s ∈ S, σ s ≠ 7) :
    (7 : Fin 8) ∉ (C c * ∏ s ∈ S, (X (σ s) : MvPolynomial (Fin 8) K)).vars := by
  intro h7
  have h1 := vars_mul _ _ h7
  rw [vars_C, empty_union] at h1
  obtain ⟨s, hs, hX⟩ := mem_biUnion.mp (vars_prod _ h1)
  rw [vars_X, mem_singleton] at hX
  exact h s hs hX.symm

/-- Copy of the private `hlw_notMem_vars_sum` (HomRedLinWitness). -/
private theorem her_notMem_vars_sum {ι : Type*} (I : Finset ι) (P : ι → MvPolynomial (Fin 8) K)
    (h : ∀ i ∈ I, (7 : Fin 8) ∉ (P i).vars) : (7 : Fin 8) ∉ (∑ i ∈ I, P i).vars := by
  intro h7
  obtain ⟨i, hi, h'⟩ := mem_biUnion.mp (vars_sum_subset _ _ h7)
  exact h i hi h'

/-- Copy of the private `hlw_linPoly_single` (HomRedLinWitness). -/
private theorem her_linPoly_single (u : Fin 8) (c : K) :
    linPoly (Pi.single u c) = C c * X u := by
  rw [linPoly, Finset.sum_eq_single u]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

/-- Copy of the private `hlw_linPoly_add` (HomRedLinWitness). -/
private theorem her_linPoly_add (a b : Fin 8 → K) : linPoly (a + b) = linPoly a + linPoly b := by
  simp [linPoly, sum_add_distrib, add_mul]

/-- The low edge kernel as `linPoly` (after `hlw_edgeCub_eq`, HomRedLinWitness). -/
private theorem her_low_kernel (e : Fin 8) (p : K) :
    (C p * X e + X 7 : MvPolynomial (Fin 8) K) = linPoly (Pi.single e p + Pi.single 7 1) := by
  rw [her_linPoly_add, her_linPoly_single, her_linPoly_single, map_one, one_mul]

/-- The high edge kernel as `linPoly`. -/
private theorem her_high_kernel (e : Fin 8) (p : K) :
    (X e + C p * X 7 : MvPolynomial (Fin 8) K) = linPoly (Pi.single e 1 + Pi.single 7 p) := by
  rw [her_linPoly_add, her_linPoly_single, her_linPoly_single, map_one, one_mul]

private theorem her_ne_seven {e : Fin 8} (he3 : e = 4 ∨ e = 5 ∨ e = 6) : e ≠ 7 := by
  rcases he3 with rfl | rfl | rfl <;> decide

private theorem her_vars_linPoly {a : Fin 8 → K} (h7 : a 7 = 0) :
    (7 : Fin 8) ∉ (linPoly a).vars := by
  refine her_notMem_vars_sum _ _ fun s _ ↦ ?_
  by_cases hs : s = 7
  · subst hs; simp [h7]
  · have := her_notMem_vars_prod (a s) {s} id fun u hu ↦ by
      rw [mem_singleton.mp hu]; exact hs
    simpa using this

private theorem her_vars_quadPoly {q : Fin 8 → Fin 8 → K} (hsym : ∀ s t, q s t = q t s)
    (hq7 : ∀ s, q s 7 = 0) : (7 : Fin 8) ∉ (quadPoly q).vars := by
  refine her_notMem_vars_sum _ _ fun s _ ↦ her_notMem_vars_sum _ _ fun t _ ↦ ?_
  split_ifs with hst
  · by_cases hs : s = 7
    · subst hs; simp [hsym 7 t, hq7]
    by_cases ht : t = 7
    · subst ht; simp [hq7]
    have := her_notMem_vars_prod (q s t) ({s, t} : Finset (Fin 8)) id (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hs
      · rw [mem_singleton.mp hu]; exact ht)
    rwa [prod_pair (ne_of_lt hst)] at this
  · simp

private theorem her_seven_notMem (e : Fin 8) : (7 : Fin 8) ∉ ({e, 7}ᶜ : Finset (Fin 8)) := by
  simp

private theorem her_vars_antiLin (e : Fin 8) (a : Fin 8 → K) :
    (7 : Fin 8) ∉ (∑ s ∈ ({e, 7}ᶜ : Finset (Fin 8)),
      C (a s) * ∏ t ∈ ({e, 7}ᶜ : Finset (Fin 8)).erase s, (X t : MvPolynomial (Fin 8) K)).vars :=
  her_notMem_vars_sum _ _ fun _ _ ↦ her_notMem_vars_prod _ _ id fun t ht h ↦ by
    simp only [id] at h; subst h; exact her_seven_notMem e (mem_of_mem_erase ht)

private theorem her_vars_antiQuadOn (e : Fin 8) (q : Fin 8 → Fin 8 → K) :
    (7 : Fin 8) ∉ (antiQuadOn {e, 7}ᶜ q).vars := by
  refine her_notMem_vars_sum _ _ fun s _ ↦ her_notMem_vars_sum _ _ fun t _ ↦ ?_
  split_ifs
  · exact her_notMem_vars_prod _ _ id fun u hu h ↦
      her_seven_notMem e (h ▸ (mem_sdiff.mp hu).1)
  · simp

/-- **Pole witness for an edge quadric with linear content** (`K` infinite, generic agreement).
Project-local (Q18). -/
theorem exists_mobiusPoleWitness_edgeLin [Infinite K] {e : Fin 8} {p : K} {a : Fin 8 → K}
    (hd : LinEData e p a) (hGA : GenericAgree (evalP (edgeLin e p a))) :
    ∃ v, MobiusPoleWitness (evalP (edgeLin e p a)) 0 1 v := by
  obtain ⟨he3, hp, hae, h7, -⟩ := hd
  have he7 := her_ne_seven he3
  have hMA := polyMA_edgeLin he7 p hae h7
  have heq : edgeLin e p a = linPoly a * linPoly (Pi.single e p + Pi.single 7 1) := by
    rw [edgeLin, her_low_kernel, mul_comm]
  rw [heq] at hMA hGA ⊢
  exact exists_mobiusPoleWitness_linKernel (her_vars_linPoly h7) hMA hGA
    ⟨e, he7, by simp [he7, hp]⟩

/-- **Pole witness for the degree-five edge form** (`K` infinite, generic agreement).
Project-local (Q18). -/
theorem exists_mobiusPoleWitness_antiEdge [Infinite K] {e : Fin 8} {p : K} {a : Fin 8 → K}
    (hd : LinEData e p a) (hGA : GenericAgree (evalP (antiEdge e p a))) :
    ∃ v, MobiusPoleWitness (evalP (antiEdge e p a)) 0 1 v := by
  have hMA : PolyMA (antiEdge e p a) := by
    rw [antiEdge_eq_cubePull hd]; exact polyMA_cubePull _ _
  have he7 := her_ne_seven hd.1
  rw [antiEdge, her_high_kernel, mul_comm] at hMA hGA ⊢
  exact exists_mobiusPoleWitness_linKernel (her_vars_antiLin e a) hMA hGA
    ⟨e, he7, by simp [he7]⟩

/-- **Pole witness for an edge cubic with quadratic content** (`K` infinite, generic
agreement). Project-local (Q18). -/
theorem exists_mobiusPoleWitness_edgeQuad [Infinite K] {e : Fin 8} {p : K}
    {q : Fin 8 → Fin 8 → K} (hd : QuadEData e p q) (hGA : GenericAgree (evalP (edgeQuad e p q))) :
    ∃ v, MobiusPoleWitness (evalP (edgeQuad e p q)) 0 1 v := by
  obtain ⟨he3, hp, hsym, -, hqe, hq7, -⟩ := hd
  have he7 := her_ne_seven he3
  have hMA := polyMA_edgeQuad he7 p hsym hqe hq7
  rw [edgeQuad, her_low_kernel, mul_comm] at hMA hGA ⊢
  exact exists_mobiusPoleWitness_linKernel (her_vars_quadPoly hsym hq7) hMA hGA
    ⟨e, he7, by simp [he7, hp]⟩

/-- **Pole witness for the degree-six edge form** (`K` infinite, generic agreement).
Project-local (Q18). -/
theorem exists_mobiusPoleWitness_antiEdgeQuad [Infinite K] {e : Fin 8} {p : K}
    {q : Fin 8 → Fin 8 → K} (hd : QuadEData e p q)
    (hGA : GenericAgree (evalP (antiEdgeQuad e p q))) :
    ∃ v, MobiusPoleWitness (evalP (antiEdgeQuad e p q)) 0 1 v := by
  have hMA : PolyMA (antiEdgeQuad e p q) := by
    rw [antiEdgeQuad_eq_cubePull hd]; exact polyMA_cubePull _ _
  have he7 := her_ne_seven hd.1
  rw [antiEdgeQuad, her_high_kernel, mul_comm] at hMA hGA ⊢
  exact exists_mobiusPoleWitness_linKernel (her_vars_antiQuadOn e q) hMA hGA
    ⟨e, he7, by simp [he7]⟩

end Witness

/-! ## Inversion and the classifications -/

section Inversion

/-- The forward anti-diagonal step from a low form with a witness to its pullback. -/
private theorem her_forward {L H : MvPolynomial (Fin 8) K} (hL : PolyMA L)
    (hH : H = cubePull L (fun _ ↦ (0, 1, 1, 0)))
    (hw : ∃ v, MobiusPoleWitness (evalP L) 0 1 v) : U0DeclStep (evalP L) (evalP H) := by
  subst hH
  exact u0DeclStep_cubePull_const hL (g := ((0 : K), 1, 1, 0)) (by simp [gdet]) hw

/-- The backward anti-diagonal step from a high form with a witness to its source. -/
private theorem her_backward {L H : MvPolynomial (Fin 8) K} (hL : PolyMA L)
    (hH : H = cubePull L (fun _ ↦ (0, 1, 1, 0)))
    (hw : ∃ v, MobiusPoleWitness (evalP H) 0 1 v) : U0DeclEquiv (evalP H) (evalP L) := by
  subst hH
  exact Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_anti_inv hL hw)

/-- **Inversion at content degree five** (`K` infinite): under `LinEData` and generic agreement
of the high form, `antiEdge e p a ~ edgeLin e p a`. Not O2-complete, not BHCC.
Project-local (Q18). -/
theorem u0DeclEquiv_antiEdge_edgeLin [Infinite K] {e : Fin 8} {p : K} {a : Fin 8 → K}
    (hd : LinEData e p a) (hGA : GenericAgree (evalP (antiEdge e p a))) :
    U0DeclEquiv (evalP (antiEdge e p a)) (evalP (edgeLin e p a)) :=
  her_backward (polyMA_edgeLin (her_ne_seven hd.1) p hd.2.2.1 hd.2.2.2.1)
    (antiEdge_eq_cubePull hd) (exists_mobiusPoleWitness_antiEdge hd hGA)

/-- **Generic agreement is preserved by inversion at content degree five** (`K` infinite).
Project-local (Q18). -/
theorem genericAgree_antiEdge_iff [Infinite K] {e : Fin 8} {p : K} {a : Fin 8 → K}
    (hd : LinEData e p a) :
    GenericAgree (evalP (antiEdge e p a)) ↔ GenericAgree (evalP (edgeLin e p a)) := by
  constructor
  · intro h
    exact (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_antiEdge_edgeLin hd h)).mp h
  · intro h
    exact (genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.rel _ _
      (her_forward (polyMA_edgeLin (her_ne_seven hd.1) p hd.2.2.1 hd.2.2.2.1)
        (antiEdge_eq_cubePull hd) (exists_mobiusPoleWitness_edgeLin hd h)))).mp h

/-- **Inversion at content degree four** (`K` infinite): under `QuadEData` and generic agreement
of the high form, `antiEdgeQuad e p q ~ edgeQuad e p q`. Not O2-complete, not BHCC.
Project-local (Q18). -/
theorem u0DeclEquiv_antiEdgeQuad_edgeQuad [Infinite K] {e : Fin 8} {p : K}
    {q : Fin 8 → Fin 8 → K} (hd : QuadEData e p q)
    (hGA : GenericAgree (evalP (antiEdgeQuad e p q))) :
    U0DeclEquiv (evalP (antiEdgeQuad e p q)) (evalP (edgeQuad e p q)) :=
  her_backward (polyMA_edgeQuad (her_ne_seven hd.1) p hd.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1)
    (antiEdgeQuad_eq_cubePull hd) (exists_mobiusPoleWitness_antiEdgeQuad hd hGA)

/-- **Generic agreement is preserved by inversion at content degree four** (`K` infinite).
Project-local (Q18). -/
theorem genericAgree_antiEdgeQuad_iff [Infinite K] {e : Fin 8} {p : K} {q : Fin 8 → Fin 8 → K}
    (hd : QuadEData e p q) :
    GenericAgree (evalP (antiEdgeQuad e p q)) ↔ GenericAgree (evalP (edgeQuad e p q)) := by
  constructor
  · intro h
    exact (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_antiEdgeQuad_edgeQuad hd h)).mp h
  · intro h
    exact (genericAgree_iff_of_u0DeclEquiv (Relation.EqvGen.rel _ _
      (her_forward (polyMA_edgeQuad (her_ne_seven hd.1) p hd.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1)
        (antiEdgeQuad_eq_cubePull hd) (exists_mobiusPoleWitness_edgeQuad hd h)))).mp h

/-- **Edge forms with quintic content** (characteristic zero, `LinEData` on both sides, generic
agreement of the first form): `antiEdge e p a ~ antiEdge e' p' a'` iff `ELOrbit e p a e' p' a'`.
Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_antiEdge_iff [CharZero K] {e e' : Fin 8} {p p' : K} {a a' : Fin 8 → K}
    (hd : LinEData e p a) (hd' : LinEData e' p' a')
    (hGA : GenericAgree (evalP (antiEdge e p a))) :
    U0DeclEquiv (evalP (antiEdge e p a)) (evalP (antiEdge e' p' a')) ↔
      ELOrbit e p a e' p' a' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hHL := u0DeclEquiv_antiEdge_edgeLin hd hGA
  constructor
  · intro h
    have hGA' := (genericAgree_iff_of_u0DeclEquiv h).mp hGA
    have hHL' := u0DeclEquiv_antiEdge_edgeLin hd' hGA'
    exact (u0DeclEquiv_edgeLin_iff hd hd').mp
      ((hHL.symm _ _).trans _ _ _ (h.trans _ _ _ hHL'))
  · intro ho
    have hLL := (u0DeclEquiv_edgeLin_iff hd hd').mpr ho
    have hGAL' := (genericAgree_iff_of_u0DeclEquiv (hHL.trans _ _ _ hLL)).mp hGA
    have hGA' := (genericAgree_antiEdge_iff hd').mpr hGAL'
    exact hHL.trans _ _ _ (hLL.trans _ _ _ ((u0DeclEquiv_antiEdge_edgeLin hd' hGA').symm _ _))

/-- **Edge quadrics against quintic-content edge forms** (characteristic zero, `LinEData` on
both sides, generic agreement of `edgeLin e p a`): `edgeLin e p a ~ antiEdge e' p' a'` iff
`ELOrbit e p a e' p' a'`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_edgeLin_antiEdge_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    {a a' : Fin 8 → K} (hd : LinEData e p a) (hd' : LinEData e' p' a')
    (hGA : GenericAgree (evalP (edgeLin e p a))) :
    U0DeclEquiv (evalP (edgeLin e p a)) (evalP (antiEdge e' p' a')) ↔
      ELOrbit e p a e' p' a' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hGAH := (genericAgree_antiEdge_iff hd).mpr hGA
  have hHL := u0DeclEquiv_antiEdge_edgeLin hd hGAH
  rw [← u0DeclEquiv_antiEdge_iff hd hd' hGAH]
  exact ⟨fun h ↦ hHL.trans _ _ _ h, fun h ↦ (hHL.symm _ _).trans _ _ _ h⟩

/-- **Edge forms with quartic content** (characteristic zero, `QuadEData` on both sides, generic
agreement of the first form): `antiEdgeQuad e p q ~ antiEdgeQuad e' p' q'` iff
`EQOrbit e p q e' p' q'`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_antiEdgeQuad_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    {q q' : Fin 8 → Fin 8 → K} (hd : QuadEData e p q) (hd' : QuadEData e' p' q')
    (hGA : GenericAgree (evalP (antiEdgeQuad e p q))) :
    U0DeclEquiv (evalP (antiEdgeQuad e p q)) (evalP (antiEdgeQuad e' p' q')) ↔
      EQOrbit e p q e' p' q' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hHL := u0DeclEquiv_antiEdgeQuad_edgeQuad hd hGA
  constructor
  · intro h
    have hGA' := (genericAgree_iff_of_u0DeclEquiv h).mp hGA
    have hHL' := u0DeclEquiv_antiEdgeQuad_edgeQuad hd' hGA'
    exact (u0DeclEquiv_edgeQuad_iff hd hd').mp
      ((hHL.symm _ _).trans _ _ _ (h.trans _ _ _ hHL'))
  · intro ho
    have hLL := (u0DeclEquiv_edgeQuad_iff hd hd').mpr ho
    have hGAL' := (genericAgree_iff_of_u0DeclEquiv (hHL.trans _ _ _ hLL)).mp hGA
    have hGA' := (genericAgree_antiEdgeQuad_iff hd').mpr hGAL'
    exact hHL.trans _ _ _ (hLL.trans _ _ _ ((u0DeclEquiv_antiEdgeQuad_edgeQuad hd' hGA').symm _ _))

/-- **Edge cubics against quartic-content edge forms** (characteristic zero, `QuadEData` on both
sides, generic agreement of `edgeQuad e p q`): `edgeQuad e p q ~ antiEdgeQuad e' p' q'` iff
`EQOrbit e p q e' p' q'`. Not O2-complete, not BHCC. Project-local (Q18). -/
theorem u0DeclEquiv_edgeQuad_antiEdgeQuad_iff [CharZero K] {e e' : Fin 8} {p p' : K}
    {q q' : Fin 8 → Fin 8 → K} (hd : QuadEData e p q) (hd' : QuadEData e' p' q')
    (hGA : GenericAgree (evalP (edgeQuad e p q))) :
    U0DeclEquiv (evalP (edgeQuad e p q)) (evalP (antiEdgeQuad e' p' q')) ↔
      EQOrbit e p q e' p' q' := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hGAH := (genericAgree_antiEdgeQuad_iff hd).mpr hGA
  have hHL := u0DeclEquiv_antiEdgeQuad_edgeQuad hd hGAH
  rw [← u0DeclEquiv_antiEdgeQuad_iff hd hd' hGAH]
  exact ⟨fun h ↦ hHL.trans _ _ _ h, fun h ↦ (hHL.symm _ _).trans _ _ _ h⟩

end Inversion

end

end IntegrableSystems.CubeType.HomRedEdgeRecip
