module

public import IntegrableSystems.Classification.O2Param.ParamDefs

/-!
# O2-F: Non-Autonomous / Face-Dependent 3D Cube Systems — Core Definitions

Generalizes `O2Param` (4 opposite-equal parametric faces) to full **8-face non-autonomous 3D cube
systems** (`Face8System K := FaceSystem K`) — placing eight independent multiaffine 3-cube
polynomials on the eight 3-cube facets of the 4-cube (the exact 3D analogue of Boll's 6-face
3-cube systems) — alongside the 4-face opposite-equal specialization (`face4System`).

## Main definitions and theorems

* `Face8System K`: alias for `FaceSystem K` (four lower faces `ℓ : Fin 4`, four upper faces
  `i : Fin 4`).
* `face4System (Q : Fin 4 → (Fin 8 → K) → K)`: 4-face opposite-equal specialization placing `Q ℓ`
  on lower face `ℓ` and `Q (oppFace i)` on upper face `i`.
* `face4System_multiAffine`, `face4System_upper_eq_lower_opp`, `face4System_const`.
* `faceSystem_scale_genericAgreeS`: re-exported from `O2Param` — nonzero per-face scaling
  preserves `GenericAgreeS`.
* **16-vertex scaling gauge (`vertexScale16`)**: scaling each of the 16 vertices of the 4-cube by
  a nonzero scalar preserves and reflects `GenericAgreeS` over **any** field `K`
  (`genericAgreeS_vertexScale16_iff`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function MvPolynomial IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param

/-- An **8-face non-autonomous 3D cube system** on the 4-cube `{0, 1}⁴`: four independent lower
3-cube equations `lower ℓ` (`ℓ = 0,1,2,3` on `{x_{3-ℓ} = 0}`) and four independent upper 3-cube
equations `upper i` (`i = 0,1,2,3` on `{x_i = 1}`). -/
abbrev Face8System (K : Type*) := FaceSystem K

/-- A **4-face opposite-equal 3D cube system**: places `Q ℓ` on lower face `ℓ` and its opposite
upper face `upper i = lower (oppFace i)`. -/
def face4System {K : Type*} (Q : Fin 4 → (Fin 8 → K) → K) : Face8System K where
  lower ℓ := Q ℓ
  upper i := Q (oppFace i)

theorem face4System_upper_eq_lower_opp {K : Type*} (Q : Fin 4 → (Fin 8 → K) → K) (i : Fin 4) :
    (face4System Q).upper i = (face4System Q).lower (oppFace i) := rfl

theorem face4System_const {K : Type*} (Q : (Fin 8 → K) → K) :
    face4System (fun _ ↦ Q) = FaceSystem.const Q := rfl

section Field

variable {K : Type*} [Field K]

theorem face4System_multiAffine {Q : Fin 4 → (Fin 8 → K) → K}
    (hQ : ∀ ℓ, MultiAffine (Q ℓ)) : (face4System Q).MultiAffine :=
  ⟨fun ℓ ↦ hQ ℓ, fun i ↦ hQ (oppFace i)⟩

/-- Scaling each of the eight faces of a `Face8System` by a nonzero scalar preserves
`GenericAgreeS`. -/
theorem face8_scale_genericAgreeS {S : Face8System K} {cL cU : Fin 4 → K}
    (hL : ∀ ℓ, cL ℓ ≠ 0) (hU : ∀ i, cU i ≠ 0) :
    GenericAgreeS ⟨fun ℓ f ↦ cL ℓ * S.lower ℓ f, fun i f ↦ cU i * S.upper i f⟩ ↔
      GenericAgreeS S :=
  faceSystem_scale_genericAgreeS hL hU

/-- Scaling each of the four face rules of a `face4System` by a nonzero scalar preserves
`GenericAgreeS`. -/
theorem face4_scale_genericAgreeS {Q : Fin 4 → (Fin 8 → K) → K} {c : Fin 4 → K}
    (hc : ∀ ℓ, c ℓ ≠ 0) :
    GenericAgreeS (face4System (fun ℓ f ↦ c ℓ * Q ℓ f)) ↔ GenericAgreeS (face4System Q) :=
  faceSystem_scale_genericAgreeS (S := face4System Q) hc (fun i ↦ hc (oppFace i))

end Field

end IntegrableSystems.CubeType.O2Face
