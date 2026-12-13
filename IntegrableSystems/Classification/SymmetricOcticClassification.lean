module

public import IntegrableSystems.Classification.SymmetricOcticBridges
public import IntegrableSystems.Classification.SymmetricOcticTangent

/-!
# Conjecture S8: the assembled classification of the symmetric octic slice

For the nine-parameter symmetric octic `Q_α = equation α` (the `Sym⁸` slice of the
22-parameter `(+++)` class of Tsarev–Wolf), over an algebraically closed field of
characteristic `0`:

* `genericAgree_of_tangentForm`: tangent normal forms generically agree (characteristic `0`).
* `genericAgree_iff_twoPowerForm_or_tangentForm`: `GenericAgree (equation α)` iff `α` is in
  two-power or tangent normal form.
* `genericAgree_iff_rank_le_two_not_purePower` (Conjecture S8): `GenericAgree (equation α)` iff
  the catalecticant of `α` has rank `≤ 2` and `α` is not a pure power.
* `rank_le_two_not_purePower_of_normalForm`: normal forms satisfy the catalecticant conditions.

Scope: Conjecture S8 for `GenericAgree` as defined, on the 9-parameter `Sym⁸` slice only. This
does not classify the full `(+++)` class (the other 13 parameters are not addressed), is not a
classification up to a transformation group, and is not a BHCC result: `Q_α = 0` is a 3D
equation, and its consistency on the four-cube is not a solution of BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.SymmetricOctic

variable {K : Type*} [Field K]

/-- **Tangent normal forms agree generically** (characteristic `0`): if `TangentForm α` then
`GenericAgree (equation α)`. -/
theorem genericAgree_of_tangentForm [CharZero K] {α : Fin 9 → K} (h : TangentForm α) :
    GenericAgree (equation α) := by
  obtain ⟨κ, u, u', w, w', hκ, hdet, h⟩ := h
  exact genericAgree_equation_tangent hκ hdet (fun k ↦ by rw [h]; rfl)

/-- **Normal-form classification of the S8 slice** (algebraically closed, characteristic `0`):
`GenericAgree (equation α) ↔ TwoPowerForm α ∨ TangentForm α`. -/
theorem genericAgree_iff_twoPowerForm_or_tangentForm [IsAlgClosed K] [CharZero K]
    {α : Fin 9 → K} : GenericAgree (equation α) ↔ TwoPowerForm α ∨ TangentForm α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hr, hpp⟩ := catalecticant_rank_le_two_of_genericAgree h
    exact twoPowerForm_or_tangentForm hr hpp
  · rcases h with h | h
    · exact genericAgree_of_twoPowerForm h
    · exact genericAgree_of_tangentForm h

/-- **Conjecture S8** (algebraically closed, characteristic `0`), for `GenericAgree` on the
nine-parameter `Sym⁸` slice: `GenericAgree (equation α)` iff the catalecticant has rank `≤ 2` and
`α` is not a pure power. Not a classification of the `(+++)` class and not a BHCC result. -/
theorem genericAgree_iff_rank_le_two_not_purePower [IsAlgClosed K] [CharZero K]
    {α : Fin 9 → K} :
    GenericAgree (equation α) ↔ (catalecticant α).rank ≤ 2 ∧ ¬ PurePower α := by
  refine ⟨catalecticant_rank_le_two_of_genericAgree, fun ⟨hr, hpp⟩ ↦ ?_⟩
  exact genericAgree_iff_twoPowerForm_or_tangentForm.mpr (twoPowerForm_or_tangentForm hr hpp)

/-- **Normal forms satisfy the catalecticant conditions** (algebraically closed,
characteristic `0`). -/
theorem rank_le_two_not_purePower_of_normalForm [IsAlgClosed K] [CharZero K]
    {α : Fin 9 → K} (h : TwoPowerForm α ∨ TangentForm α) :
    (catalecticant α).rank ≤ 2 ∧ ¬ PurePower α :=
  catalecticant_rank_le_two_of_genericAgree
    (genericAgree_iff_twoPowerForm_or_tangentForm.mpr h)

end IntegrableSystems.CubeType.SymmetricOctic
