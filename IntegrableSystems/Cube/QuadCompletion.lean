module

public import IntegrableSystems.Cube.Basic
public import IntegrableSystems.Cube.Quad
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto

/-!
# From quad path agreement to unique cube completion

The bridge retains a face relation and an explicit domain on which its final vertex is
equivalent to the update rule. Thus a rational update can certify a polynomial equation
without declaring totalized division at zero to be a solution.
-/

@[expose] public section

namespace IntegrableSystems.Cube.Quad

variable {P K : Type*}

/-- A relation on an oriented quadrilateral, with the final vertex listed last. -/
abbrev Relation (P K : Type*) := P → P → K → K → K → K → Prop

/-- Regard an oriented quad relation as a two-dimensional cube equation. -/
def equation (Q : Relation P K) : Equation 2 P K :=
  fun p f ↦ Q (p 0) (p 1) (f ![false, false]) (f ![true, false])
    (f ![false, true]) (f ![true, true])

/-- Bundle direction parameters with the existing cube initial field, without conversion. -/
def ofInitial (p : Fin 3 → P) (a : InitialData 2 K) : QuadData P K := ⟨p, a⟩

private theorem insert_one (b x y : Bool) :
    Fin.insertNth 1 b ![x, y] = ![x, b, y] := by
  ext i
  fin_cases i <;> rfl

private theorem insert_two (b x y : Bool) :
    Fin.insertNth 2 b ![x, y] = ![x, y, b] := by
  ext i
  fin_cases i <;> rfl

/-- The six face relations of a three-cube, in coordinate order. -/
theorem satisfiesFaces_iff (Q : Relation P K) (p : Fin 3 → P) (f : Vertex 3 → K) :
    SatisfiesFaces (equation Q) p f ↔
      Q (p 0) (p 1) (f ![false, false, false]) (f ![true, false, false])
        (f ![false, true, false]) (f ![true, true, false]) ∧
      Q (p 0) (p 2) (f ![false, false, false]) (f ![true, false, false])
        (f ![false, false, true]) (f ![true, false, true]) ∧
      Q (p 1) (p 2) (f ![false, false, false]) (f ![false, true, false])
        (f ![false, false, true]) (f ![false, true, true]) ∧
      Q (p 1) (p 2) (f ![true, false, false]) (f ![true, true, false])
        (f ![true, false, true]) (f ![true, true, true]) ∧
      Q (p 0) (p 2) (f ![false, true, false]) (f ![true, true, false])
        (f ![false, true, true]) (f ![true, true, true]) ∧
      Q (p 0) (p 1) (f ![false, false, true]) (f ![true, false, true])
        (f ![false, true, true]) (f ![true, true, true]) := by
  simp [SatisfiesFaces, equation, Fin.forall_fin_succ, Bool.forall_bool,
    Fin.succAbove, insert_one, insert_two]
  tauto

/-- The domain needed for the three lower and three upper quad evaluations. -/
def Regular (r : QuadRule P K) (D : P → P → K → K → K → Prop)
    (d : QuadData P K) : Prop :=
  D d.p₁ d.p₂ d.x d.x₁ d.x₂ ∧
  D d.p₁ d.p₃ d.x d.x₁ d.x₃ ∧
  D d.p₂ d.p₃ d.x d.x₂ d.x₃ ∧
  D d.p₂ d.p₃ d.x₁ (d.x₁₂ r) (d.x₁₃ r) ∧
  D d.p₁ d.p₃ d.x₂ (d.x₁₂ r) (d.x₂₃ r) ∧
  D d.p₁ d.p₂ d.x₃ (d.x₁₃ r) (d.x₂₃ r)

/-- The candidate completion uses the first upper face to fill the last vertex. -/
def completion (d : QuadData P K) (r : QuadRule P K) (v : Vertex 3) : K :=
  if v 0 then
    if v 1 then if v 2 then d.top₁ r else d.x₁₂ r
    else if v 2 then d.x₁₃ r else d.x₁
  else
    if v 1 then if v 2 then d.x₂₃ r else d.x₂
    else if v 2 then d.x₃ else d.x

/-- The four prescribed values in the specialized quad convention. -/
def MatchesInitial (d : QuadData P K) (f : Vertex 3 → K) : Prop :=
  f ![false, false, false] = d.x ∧
  f ![true, false, false] = d.x₁ ∧
  f ![false, true, false] = d.x₂ ∧
  f ![false, false, true] = d.x₃

private theorem vertex_eta (v : Vertex 3) : v = ![v 0, v 1, v 2] := by
  ext i
  fin_cases i <;> rfl

/-- The four specialized initial values are exactly the general weight-below-two data. -/
theorem matchesInitial_iff (p : Fin 3 → P) (a : InitialData 2 K) (f : Vertex 3 → K) :
    MatchesInitial (ofInitial p a) f ↔ ∀ v, f v.val = a v := by
  constructor
  · intro h ⟨v, hv⟩
    obtain ⟨b₀, b₁, b₂, rfl⟩ : ∃ b₀ b₁ b₂, v = ![b₀, b₁, b₂] :=
      ⟨v 0, v 1, v 2, vertex_eta v⟩
    cases b₀ <;> cases b₁ <;> cases b₂ <;>
      simp_all [MatchesInitial, ofInitial]
    all_goals exact False.elim (absurd hv (by decide))
  · intro h
    exact ⟨h ⟨_, by decide⟩, h ⟨_, by decide⟩, h ⟨_, by decide⟩, h ⟨_, by decide⟩⟩

/-- Agreement of upper-face updates makes the candidate satisfy every face relation. -/
theorem completion_satisfies (Q : Relation P K) (r : QuadRule P K)
    (D : P → P → K → K → K → Prop)
    (hsolve : ∀ a b x u v y, D a b x u v → (Q a b x u v y ↔ y = r a b x u v))
    (d : QuadData P K) (hreg : Regular r D d) (hcons : d.Consistent r) :
    SatisfiesFaces (equation Q) ![d.p₁, d.p₂, d.p₃] (completion d r) := by
  simp [satisfiesFaces_iff, completion]
  exact ⟨(hsolve _ _ _ _ _ _ hreg.1).mpr rfl,
    (hsolve _ _ _ _ _ _ hreg.2.1).mpr rfl,
    (hsolve _ _ _ _ _ _ hreg.2.2.1).mpr rfl,
    (hsolve _ _ _ _ _ _ hreg.2.2.2.1).mpr rfl,
    (hsolve _ _ _ _ _ _ hreg.2.2.2.2.1).mpr hcons.1,
    (hsolve _ _ _ _ _ _ hreg.2.2.2.2.2).mpr hcons.2⟩

/-- Every solution extending the four inputs equals the canonical candidate completion. -/
theorem eq_completion (Q : Relation P K) (r : QuadRule P K)
    (D : P → P → K → K → K → Prop)
    (hsolve : ∀ a b x u v y, D a b x u v → (Q a b x u v y ↔ y = r a b x u v))
    (d : QuadData P K) (hreg : Regular r D d) (f : Vertex 3 → K)
    (hi : MatchesInitial d f)
    (hf : SatisfiesFaces (equation Q) ![d.p₁, d.p₂, d.p₃] f) :
    f = completion d r := by
  rcases hi with ⟨h0, h1, h2, h3⟩
  have hs := (satisfiesFaces_iff Q ![d.p₁, d.p₂, d.p₃] f).mp hf
  simp [h0, h1, h2, h3] at hs
  have h12 : f ![true, true, false] = d.x₁₂ r :=
    (hsolve _ _ _ _ _ _ hreg.1).mp hs.1
  have h13 : f ![true, false, true] = d.x₁₃ r :=
    (hsolve _ _ _ _ _ _ hreg.2.1).mp hs.2.1
  have h23 : f ![false, true, true] = d.x₂₃ r :=
    (hsolve _ _ _ _ _ _ hreg.2.2.1).mp hs.2.2.1
  have ht : f ![true, true, true] = d.top₁ r :=
    (hsolve _ _ _ _ _ _ hreg.2.2.2.1).mp (by simpa [h12, h13] using hs.2.2.2.1)
  ext v
  obtain ⟨b₀, b₁, b₂, rfl⟩ : ∃ b₀ b₁ b₂, v = ![b₀, b₁, b₂] :=
    ⟨v 0, v 1, v 2, vertex_eta v⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp_all [completion]

/-- A full solution forces agreement of all upper-face computations. -/
theorem consistent_of_completion (Q : Relation P K) (r : QuadRule P K)
    (D : P → P → K → K → K → Prop)
    (hsolve : ∀ a b x u v y, D a b x u v → (Q a b x u v y ↔ y = r a b x u v))
    (d : QuadData P K) (hreg : Regular r D d) (f : Vertex 3 → K)
    (hi : MatchesInitial d f)
    (hf : SatisfiesFaces (equation Q) ![d.p₁, d.p₂, d.p₃] f) :
    d.Consistent r := by
  have hs := (satisfiesFaces_iff Q ![d.p₁, d.p₂, d.p₃] f).mp hf
  rw [eq_completion Q r D hsolve d hreg f hi hf] at hs
  simp [completion] at hs
  exact ⟨(hsolve _ _ _ _ _ _ hreg.2.2.2.2.1).mp hs.2.2.2.2.1,
    (hsolve _ _ _ _ _ _ hreg.2.2.2.2.2).mp hs.2.2.2.2.2⟩

/-- On the six-face solvability domain, path agreement is equivalent to unique completion. -/
theorem unique_completion_iff (Q : Relation P K) (r : QuadRule P K)
    (D : P → P → K → K → K → Prop)
    (hsolve : ∀ a b x u v y, D a b x u v → (Q a b x u v y ↔ y = r a b x u v))
    (d : QuadData P K) (hreg : Regular r D d) :
    (∃! f, MatchesInitial d f ∧ SatisfiesFaces (equation Q) ![d.p₁, d.p₂, d.p₃] f) ↔
      d.Consistent r := by
  constructor
  · rintro ⟨f, ⟨hi, hf⟩, _⟩
    exact consistent_of_completion Q r D hsolve d hreg f hi hf
  · intro hc
    refine ⟨completion d r, ⟨?_, completion_satisfies Q r D hsolve d hreg hc⟩, ?_⟩
    · simp [MatchesInitial, completion]
    · intro f hf
      exact eq_completion Q r D hsolve d hreg f hf.1 hf.2

/-- Transfer a specialized quad consistency theorem to the general cube specification.

The resulting admissible set is precisely the specialized domain applied to the four
initial fields. Existence, all six face relations, and uniqueness of the full field are proved.
-/
theorem consistentOn (Q : Relation P K) (r : QuadRule P K)
    (D : P → P → K → K → K → Prop) (A : QuadData P K → Prop)
    (hsolve : ∀ a b x u v y, D a b x u v → (Q a b x u v y ↔ y = r a b x u v))
    (hreg : ∀ d, A d → Regular r D d) (hcons : QuadRule.ConsistentOn r A) :
    Cube.ConsistentOn (equation Q) (fun p a ↦ A (ofInitial p a)) := by
  intro p a ha
  let d := ofInitial p a
  have hp : ![d.p₁, d.p₂, d.p₃] = p := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨f, ⟨hi, hf⟩, hu⟩ :=
    (unique_completion_iff Q r D hsolve d (hreg d ha)).mpr (hcons d ha)
  refine ⟨f, ⟨(matchesInitial_iff p a f).mp hi, ?_⟩, ?_⟩
  · simpa only [hp] using hf
  · intro g hg
    exact hu g ⟨(matchesInitial_iff p a g).mpr hg.1, by simpa only [hp] using hg.2⟩

end IntegrableSystems.Cube.Quad
