module

public import IntegrableSystems.Classification.CubeTypeHomRedMonomialClosure
public import IntegrableSystems.Classification.CubeTypeHomRedKernelSeparation
public import IntegrableSystems.Classification.CubeTypeHomRedKindVertex
public import IntegrableSystems.Classification.CubeTypeHomRedVertexCover

/-!
# Separation of the complete vertex-content branch

Every homogeneous target declared-equivalent to valid vertex content still has the factor
`X 7`. Consequently it cannot be a nonzero top-independent content times an irreducible
kernel with support different from `{7}`. The source content may be arbitrarily reducible.
This closes the vertex/nonvertex boundary; it does not classify the other cross-kind relations.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedVertexSeparation

open Function Finset MvPolynomial
open HomRedVertexCover HomRedMonomialClosure HomRedKernelSeparation HomRedKindVertex

noncomputable section

variable {K : Type*} [Field K]

private theorem polyMA_of_vertexContentNF {d : ℕ} {P : MvPolynomial (Fin 8) K}
    (h : VertexContentNF d P) : PolyMA P := by
  rcases h with ⟨_, c, _, rfl⟩ | ⟨_, a, h7, _, _, rfl⟩ | ⟨_, q, hq, _, rfl⟩ |
    ⟨_, f, _, _, rfl⟩ | ⟨_, f, _, _, rfl⟩
  · intro v
    exact (degreeOf_C_mul_le _ _ _).trans (by simp [degreeOf_X]; split_ifs <;> omega)
  · exact HomRedVertex.polyMA_vertexLin h7
  · exact HomRedQuadPull.polyMA_vertexQuad hq.2.2.1
  · exact HomRedVertexCub.polyMA_vertexCub f
  · exact HomRedVertexQuart.polyMA_vertexQuart f

private theorem declared_scalar {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {c : K} (hc : c ≠ 0) : U0DeclEquiv (evalP P) (evalP (C c * P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le P v c).trans (hP v)), Or.inl ⟨c, hc, ?_⟩⟩
  funext f
  simp [evalP]

/-- A homogeneous declared target of any of the five valid vertex-content families retains
the vertex factor. Target multi-affinity and generic agreement are derived by soundness. -/
theorem exists_vertex_factor_of_u0DeclEquiv [CharZero K] {d : ℕ}
    {P P' : MvPolynomial (Fin 8) K} (hV : VertexContentNF d P) {m : ℕ}
    (hh : P'.IsHomogeneous m) (h : U0DeclEquiv (evalP P) (evalP P')) :
    ∃ A : MvPolynomial (Fin 8) K, P' = A * X 7 := by
  have hP' := polyMA_of_u0DeclEquiv (polyMA_of_vertexContentNF hV) h
  have hG := (genericAgree_iff_of_u0DeclEquiv h).mp (genericAgree_of_vertexContentNF hV)
  rcases hV with ⟨_, c, hc, rfl⟩ | ⟨_, a, h7, ha, _, rfl⟩ | ⟨_, q, hq, _, rfl⟩ |
    ⟨_, f, hf, _, rfl⟩ | ⟨_, f, hf, _, rfl⟩
  · have hs := declared_scalar (P := X 7) (fun v ↦ by simp [degreeOf_X]; split_ifs <;> omega) hc
    obtain ⟨c', _, he⟩ := (u0DeclEquiv_X_seven_homogeneous_iff hh).mp
      (Relation.EqvGen.trans _ _ _ hs h)
    exact ⟨C c', he⟩
  · obtain ⟨c, a', _, _, he⟩ := eq_vertexLin_of_u0DeclEquiv h7 ha hP' hh hG h
    exact ⟨C c * linPoly a', by rw [he, HomRedVertex.vertexLin]; ring⟩
  · obtain ⟨c, q', _, _, he⟩ := eq_vertexQuad_of_u0DeclEquiv hq hP' hh hG h
    exact ⟨C c * HomRedQuadPull.quadPoly q', by rw [he, HomRedQuadPull.vertexQuad]; ring⟩
  · obtain ⟨c, f', _, _, he⟩ := eq_vertexCub_of_u0DeclEquiv hf hP' hh hG h
    exact ⟨C c * HomRedVertexCub.cubPoly f', by rw [he, HomRedVertexCub.vertexCub]; ring⟩
  · obtain ⟨c, f', _, _, he⟩ := eq_vertexQuart_of_u0DeclEquiv hf hP' hh hG h
    exact ⟨C c * HomRedVertexQuart.quartPoly f', by rw [he, HomRedVertexQuart.vertexQuart]; ring⟩

private theorem irreducible_X_seven : Irreducible (X 7 : MvPolynomial (Fin 8) K) := by
  refine irreducible_of_totalDegree_eq_one (totalDegree_X _) ?_
  intro c hdiv
  have hc := hdiv (Finsupp.single 7 1)
  exact isUnit_of_dvd_one (by simpa using hc)

/-- The entire valid vertex-content branch is separated from every homogeneous product
whose irreducible kernel has support different from `{7}` and whose nonzero content omits `7`.
This is a declared-equivalence obstruction, obtained from closure before comparing kernels. -/
theorem not_u0DeclEquiv_vertexContentNF_kernel [CharZero K] {d : ℕ}
    {P B R : MvPolynomial (Fin 8) K} (hV : VertexContentNF d P)
    (hR : Irreducible R) (hvars : R.vars ≠ {7}) (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0)
    {m : ℕ} (hh : (B * R).IsHomogeneous m) :
    ¬ U0DeclEquiv (evalP P) (evalP (B * R)) := by
  intro h
  obtain ⟨A, he⟩ := exists_vertex_factor_of_u0DeclEquiv hV hh h
  exact ne_mul_of_kernel_vars_ne irreducible_X_seven hR (by simp) hB hB0
    (by simpa only [vars_X] using Ne.symm hvars) he.symm

/-- Direct vertex/nonvertex separation for arbitrary homogeneous multiaffine vertex content.
The exact source generic-agreement guard supplies the full five-family cover, without any
irreducibility hypothesis on either content and without target GA or multi-affinity premises. -/
theorem not_u0DeclEquiv_vertex_product_kernel [CharZero K]
    {A B R : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hA7 : (7 : Fin 8) ∉ A.vars)
    {d : ℕ} (hAh : A.IsHomogeneous d) (hGA : GenericAgree (evalP (A * X 7)))
    (hR : Irreducible R) (hvars : R.vars ≠ {7}) (hB : (7 : Fin 8) ∉ B.vars) (hB0 : B ≠ 0)
    {m : ℕ} (hh : (B * R).IsHomogeneous m) :
    ¬ U0DeclEquiv (evalP (A * X 7)) (evalP (B * R)) :=
  not_u0DeclEquiv_vertexContentNF_kernel (vertex_content_cover hA hA7 hAh hGA)
    hR hvars hB hB0 hh

end

end IntegrableSystems.CubeType.HomRedVertexSeparation
