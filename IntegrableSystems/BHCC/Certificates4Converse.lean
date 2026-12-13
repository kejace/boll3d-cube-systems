module

public import IntegrableSystems.BHCC.Certificates4

/-!
# From consistency on the 5-cube back to the forward test

`BHCC/Certificates4` proves `GenericAgree4 Q → Consistent5 Q` for multiaffine `Q`. This file
studies the converse:

* `genericAgree4_of_consistent5_of_regPoly4_ne_zero`: `Consistent5 Q` together with
  `regPoly4 Q ≠ 0` gives `GenericAgree4 Q`;
* `exists_slope4_ne_zero_of_consistent5`, `lowerA4_ne_zero_of_consistent5`: consistency forces
  `Q` to depend on its top argument and every lower slope polynomial to be nonzero;
* `exists_upperA4_ne_zero_of_consistent5`: over an infinite field, consistency forces some
  upper slope polynomial to be nonzero;
* `counterQ`, `multiAffine4_counterQ`, `consistent5_counterQ`, `not_genericAgree4_counterQ`:
  over every infinite field the multiaffine `Q× = (u₀₁₂₃ - u₀₁₂)(u₀₁ - u₀₁₃)` satisfies
  `Consistent5` but not `GenericAgree4`, so the unrestricted converse is false;
* `CoordCovariant4`, `genericAgree4_iff_consistent5_of_covariant`: over an infinite field, for
  multiaffine coordinate-covariant `Q`, `GenericAgree4 Q ↔ Consistent5 Q` (transport of the
  forward test along a transposition of the five coordinates, `upper4_permData`).

Scope: bridge results with exactly the stated hypotheses. The counterexample is reducible,
reads four vertices and is not a BHCC candidate. No candidate is shown consistent or
inconsistent, and nothing here is a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

variable {K : Type*} [Field K]

/-- The polynomial ring of the 26 initial values of the 5-cube. -/
local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-! ## Elementary facts about the top argument -/

/-- An initial vertex is not the all-true vertex. -/
theorem initialVertex_ne_top5 (v : Cube.InitialVertex 4) : v.val ≠ top5V := by
  intro h
  have := v.2
  rw [h, weight_top5] at this
  omega

/-- The slope does not see the top entry. -/
theorem slope4_update_top (Q : (Cube.Vertex 4 → K) → K) (f : Cube.Vertex 4 → K) (y : K) :
    slope4 Q (update f top4V y) = slope4 Q f := by
  simp [slope4, update_idem]

/-- With zero slope, a multiaffine `Q` ignores its top argument. -/
theorem eq_of_slope4_eq_zero {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {g : Cube.Vertex 4 → K} (hs : slope4 Q g = 0) (y : K) : Q (update g top4V y) = Q g := by
  have h1 := hQ g top4V y
  have h2 := hQ g top4V (g top4V)
  rw [update_eq_self] at h2
  unfold slope4 at hs
  rw [h1, h2, hs]
  ring

/-- Every 16-vertex function agrees off the top with a lower face of some initial data. -/
theorem lower4_removeNth (j : Fin 5) (f : Cube.Vertex 4 → K) :
    update (lower4 (fun w : Cube.InitialVertex 4 ↦ f (Fin.removeNth j w.val)) j) top4V 0 =
      update f top4V 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp
  · rw [update_of_ne hv, update_of_ne hv]
    simp only [lower4, ext0, lower4_of_ne_top j hv, dite_true, Fin.removeNth_insertNth]

/-- If every upper slope of a face-satisfying `F` vanishes, changing `F` at the all-true vertex
keeps all ten faces satisfied. -/
theorem satisfiesFaces_update_top5 {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {p : Fin 5 → Unit} {F : Cube.Vertex 5 → K}
    (hF : Cube.SatisfiesFaces (equation Q) p F)
    (hs : ∀ i, slope4 Q (fun v ↦ F (Fin.insertNth i true v)) = 0) (y : K) :
    Cube.SatisfiesFaces (equation Q) p (update F top5V y) := by
  intro i b
  cases b
  · have : (fun v ↦ update F top5V y (Fin.insertNth i false v)) =
        fun v ↦ F (Fin.insertNth i false v) :=
      funext fun v ↦ update_of_ne
        (fun h ↦ Bool.false_ne_true ((insertNth_eq_top5_iff i false v).1 h).1) _ _
    show Q _ = 0
    rw [this]
    exact hF i false
  · have : (fun v ↦ update F top5V y (Fin.insertNth i true v)) =
        update (fun v ↦ F (Fin.insertNth i true v)) top4V y := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        rw [update_self, insertNth_true_top4, update_self]
      · rw [update_of_ne hv,
          update_of_ne (fun h ↦ hv ((insertNth_eq_top5_iff i true v).1 h).2)]
    show Q _ = 0
    rw [this, eq_of_slope4_eq_zero hQ (hs i)]
    exact hF i true

/-- A unique face-satisfying extension has a nonzero upper slope. -/
theorem exists_upper_slope_ne_zero {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {p : Fin 5 → Unit} {a : Cube.InitialData 4 K} {F : Cube.Vertex 5 → K}
    (hext : ∀ v : Cube.InitialVertex 4, F v.val = a v)
    (hF : Cube.SatisfiesFaces (equation Q) p F)
    (huniq : ∀ G : Cube.Vertex 5 → K, ((∀ v : Cube.InitialVertex 4, G v.val = a v) ∧
      Cube.SatisfiesFaces (equation Q) p G) → G = F) :
    ∃ i, slope4 Q (fun v ↦ F (Fin.insertNth i true v)) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hext' : ∀ v : Cube.InitialVertex 4, update F top5V (F top5V + 1) v.val = a v := fun v ↦ by
    rw [update_of_ne (initialVertex_ne_top5 v)]
    exact hext v
  have := congrFun (huniq _ ⟨hext', satisfiesFaces_update_top5 hQ hF hall _⟩) top5V
  simp at this

/-! ## The converse under nonvanishing regularity -/

variable {Q : (Cube.Vertex 4 → K) → K}

/-- **Consistency plus regularity gives generic agreement**: for multiaffine `Q`,
`Consistent5 Q` and `G₄ ≠ 0` give `GenericAgree4 Q` (witness `h * G₄`). Scope: a bridge under
the hypothesis `G₄ ≠ 0`; not a BHCC result. -/
theorem genericAgree4_of_consistent5_of_regPoly4_ne_zero (hQ : MultiAffine4 Q)
    (hc : Consistent5 Q) (hG : regPoly4 Q ≠ 0) : GenericAgree4 Q := by
  obtain ⟨h, ⟨a₀, ha₀⟩, hcons⟩ := hc
  have hh : h ≠ 0 := by rintro rfl; simp at ha₀
  refine ⟨h * regPoly4 Q, mul_ne_zero hh hG, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  have hreg := (eval_regPoly4_ne_zero_iff hQ a).mp (right_ne_zero_of_mul ha)
  obtain ⟨F, ⟨hext, hF⟩, -⟩ := hcons (fun _ ↦ ()) a (left_ne_zero_of_mul ha)
  exact ⟨hreg, (agree4_of_satisfiesFaces hQ hreg hext hF).1⟩

/-! ## Consistency forces nonzero slopes -/

/-- **Consistency forces dependence on the top argument**: some slope of `Q` is nonzero. -/
theorem exists_slope4_ne_zero_of_consistent5 (hQ : MultiAffine4 Q) (hc : Consistent5 Q) :
    ∃ f : Cube.Vertex 4 → K, slope4 Q f ≠ 0 := by
  obtain ⟨h, ⟨a₀, ha₀⟩, hcons⟩ := hc
  obtain ⟨F, ⟨hext, hF⟩, huniq⟩ := hcons (fun _ ↦ ()) a₀ ha₀
  obtain ⟨i, hi⟩ := exists_upper_slope_ne_zero hQ hext hF huniq
  exact ⟨_, hi⟩

/-- **Consistency forces nonzero lower slopes**: every lower slope polynomial `A_j` is
nonzero. -/
theorem lowerA4_ne_zero_of_consistent5 (hQ : MultiAffine4 Q) (hc : Consistent5 Q)
    (j : Fin 5) : lowerA4 Q j ≠ 0 := by
  intro h0
  obtain ⟨f, hf⟩ := exists_slope4_ne_zero_of_consistent5 hQ hc
  apply hf
  rw [← slope4_update_top Q f 0, ← lower4_removeNth j f, slope4_update_top, ← eval_lowerA4 hQ,
    h0, map_zero]

/-- **Consistency forces some nonzero upper slope**: over an infinite field some upper slope
polynomial `A'_i` is nonzero. -/
theorem exists_upperA4_ne_zero_of_consistent5 [Infinite K] (hQ : MultiAffine4 Q)
    (hc : Consistent5 Q) : ∃ i, upperA4 Q i ≠ 0 := by
  by_contra hall
  push Not at hall
  have hlowA := lowerA4_ne_zero_of_consistent5 hQ hc
  obtain ⟨h, ⟨a₀, ha₀⟩, hcons⟩ := hc
  have hh : h ≠ 0 := by rintro rfl; simp at ha₀
  have hprod : h * ∏ j, lowerA4 Q j ≠ 0 :=
    mul_ne_zero hh (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA j)
  obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  rw [map_mul, map_prod] at ha
  have hl : ∀ j, slope4 Q (lower4 a j) ≠ 0 := fun j ↦ by
    rw [← eval_lowerA4 hQ]
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ _)
  obtain ⟨F, ⟨hext, hF⟩, huniq⟩ := hcons (fun _ ↦ ()) a (left_ne_zero_of_mul ha)
  have hlow (j : Fin 5) : F (Fin.insertNth j false top4V) = lowerVal4 Q a j := by
    have h' : Q (fun v ↦ F (Fin.insertNth j false v)) = 0 := hF j false
    rw [lowerFace_eq hext j] at h'
    exact (solve4_spec hQ _ (hl j) _).1 h'
  have hoff : ∀ x, x ≠ top5V → F x = ext1 Q a x := by
    intro x hx
    rcases weight_cases x with h3 | h4 | h5
    · rw [hext ⟨x, h3⟩, ext1_of_lt Q a ⟨x, h3⟩]
    · rw [eq_insertNth_missCoord x h4, hlow, ext1_lowerTop]
    · exact absurd h5 hx
  obtain ⟨i, hi⟩ := exists_upper_slope_ne_zero hQ hext hF huniq
  apply hi
  rw [upperFace_eq hoff i, slope4_update_top]
  have := eval_upperA4 hQ a hl i
  rw [hall i, map_zero, eq_comm, mul_eq_zero] at this
  exact this.resolve_left (upperScale4_ne_zero hQ a hl i)

/-! ## The unrestricted converse is false -/

/-- The vertex `{0, 1, 2}` of the 4-cube. -/
def cqV012 : Cube.Vertex 4 := ![true, true, true, false]

/-- The vertex `{0, 1}` of the 4-cube. -/
def cqV01 : Cube.Vertex 4 := ![true, true, false, false]

/-- The vertex `{0, 1, 3}` of the 4-cube. -/
def cqV013 : Cube.Vertex 4 := ![true, true, false, true]

variable (K) in
/-- **The counterexample equation** `Q× = (u₀₁₂₃ - u₀₁₂)(u₀₁ - u₀₁₃)`, a vertex written as the
set of its true coordinates. It is reducible and reads four of the sixteen vertices. -/
def counterQ (u : Cube.Vertex 4 → K) : K :=
  (u top4V - u cqV012) * (u cqV01 - u cqV013)

/-- `Q×` is multiaffine. -/
theorem multiAffine4_counterQ : MultiAffine4 (counterQ K) := by
  have e1 : cqV012 ≠ top4V := by decide
  have e2 : cqV01 ≠ top4V := by decide
  have e3 : cqV013 ≠ top4V := by decide
  have e4 : cqV01 ≠ cqV012 := by decide
  have e5 : cqV013 ≠ cqV012 := by decide
  have e6 : cqV013 ≠ cqV01 := by decide
  intro f v y
  simp only [counterQ, update_apply]
  split_ifs <;> subst_vars <;> first | ring1 | (exfalso; simp_all)

/-- The slope of `Q×` in its top argument is its second factor. -/
theorem slope4_counterQ (f : Cube.Vertex 4 → K) :
    slope4 (counterQ K) f = f cqV01 - f cqV013 := by
  simp only [slope4, counterQ, update_self, update_of_ne (by decide : cqV012 ≠ top4V),
    update_of_ne (by decide : cqV01 ≠ top4V), update_of_ne (by decide : cqV013 ≠ top4V)]
  ring

/-- Where the slope of `Q×` is nonzero, the solved top is the value at `{0, 1, 2}`. -/
theorem solve4_counterQ (f : Cube.Vertex 4 → K) (hs : slope4 (counterQ K) f ≠ 0) :
    solve4 (counterQ K) f = f cqV012 := by
  rw [solve4, div_eq_iff hs, slope4_counterQ]
  simp only [counterQ, update_self, update_of_ne (by decide : cqV012 ≠ top4V),
    update_of_ne (by decide : cqV01 ≠ top4V), update_of_ne (by decide : cqV013 ≠ top4V)]
  ring

/-- Representative of a 5-cube vertex under the values forced by `Q×`: an initial vertex
represents itself, the lower top of face `j` the vertex `insertNth j false {0, 1, 2}`, and the
all-true vertex `insertNth 3 false {0, 1, 2}`. -/
private def cqRep (x : Cube.Vertex 5) : Cube.Vertex 5 :=
  if Cube.weight x < 4 then x
  else if Cube.weight x = 4 then Fin.insertNth (missCoord x) false cqV012
  else Fin.insertNth 3 false cqV012

private theorem weight_cqRep (x : Cube.Vertex 5) : Cube.weight (cqRep x) < 4 := by
  revert x; decide

private theorem cqRep_of_lt {x : Cube.Vertex 5} (h : Cube.weight x < 4) : cqRep x = x := by
  simp [cqRep, h]

/-- The completion of initial data for `Q×`. -/
private def cqFill (a : Cube.InitialData 4 K) (x : Cube.Vertex 5) : K :=
  a ⟨cqRep x, weight_cqRep x⟩

omit [Field K] in
private theorem cqFill_congr (a : Cube.InitialData 4 K) {x y : Cube.Vertex 5}
    (h : cqRep x = cqRep y) : cqFill a x = cqFill a y :=
  congrArg a (Subtype.ext h)

omit [Field K] in
private theorem cqFill_of_lt (a : Cube.InitialData 4 K) {x : Cube.Vertex 5}
    (h : Cube.weight x < 4) : cqFill a x = a ⟨x, h⟩ :=
  congrArg a (Subtype.ext (cqRep_of_lt h))

/-- The second factor of `Q×` on lower face `j`, in the initial values. -/
private noncomputable def cqLowerP (j : Fin 5) : 𝓡 :=
  X ⟨Fin.insertNth j false cqV01, lower4_of_ne_top j (by decide)⟩ -
    X ⟨Fin.insertNth j false cqV013, lower4_of_ne_top j (by decide)⟩

/-- The second factor of `Q×` on upper face `4`, after the lower solves: `X₀₁₄ - X₀₁₃`. -/
private noncomputable def cqTopP : 𝓡 :=
  X ⟨Fin.insertNth 4 true cqV01, by decide⟩ - X ⟨Fin.insertNth 2 false cqV012, by decide⟩

/-- The consistency witness for `Q×`. -/
private noncomputable def cqWitness : 𝓡 := (∏ j, cqLowerP j) * cqTopP

private theorem X_sub_X_ne_zero {σ : Type*} {u w : σ} (h : u ≠ w) :
    (X u - X w : MvPolynomial σ K) ≠ 0 := by
  classical
  intro h0
  have := congrArg (MvPolynomial.eval fun x ↦ if x = u then (1 : K) else 0) h0
  simp [h.symm] at this

/-- **`Q×` is consistent on the 5-cube**: over an infinite field, `Consistent5 Q×` (witness
`c₀ c₁ c₂ c₃ c₄ (X₀₁₄ - X₀₁₃)`). -/
theorem consistent5_counterQ [Infinite K] : Consistent5 (counterQ K) := by
  refine ⟨cqWitness, CubeType.exists_eval_ne_zero_iff.mpr ?_, ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_X_ne_zero ?_)
      (X_sub_X_ne_zero ?_)
    · revert j; decide
    · decide
  intro p a ha
  rw [cqWitness, map_mul, map_prod] at ha
  have hc : ∀ j, eval a (cqLowerP j) ≠ 0 := fun j ↦
    (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha)) j (Finset.mem_univ _)
  have hd : eval a cqTopP ≠ 0 := right_ne_zero_of_mul ha
  have hl : ∀ j : Fin 5,
      cqRep (Fin.insertNth j false top4V) = cqRep (Fin.insertNth j false cqV012) := by
    decide
  refine ⟨cqFill a, ⟨fun v ↦ cqFill_of_lt a v.2, ?_⟩, ?_⟩
  · intro i b
    show (_ - _) * (_ - _) = 0
    beta_reduce
    cases b
    · rw [cqFill_congr a (hl i), sub_self, zero_mul]
    · by_cases hi : i = 4
      · subst hi
        rw [cqFill_congr a (show cqRep (Fin.insertNth 4 true top4V) =
          cqRep (Fin.insertNth 4 true cqV012) by decide), sub_self, zero_mul]
      · have hu : ∀ i : Fin 5, i ≠ 4 →
            cqRep (Fin.insertNth i true cqV01) = cqRep (Fin.insertNth i true cqV013) := by
          decide
        rw [cqFill_congr a (hu i hi), sub_self, mul_zero]
  rintro F ⟨hext, hF⟩
  have hF' : ∀ x (h : Cube.weight x < 4), F x = a ⟨x, h⟩ := fun x h ↦ hext ⟨x, h⟩
  have hlow (j : Fin 5) :
      F (Fin.insertNth j false top4V) = F (Fin.insertNth j false cqV012) := by
    have h' : (F (Fin.insertNth j false top4V) - F (Fin.insertNth j false cqV012)) *
        (F (Fin.insertNth j false cqV01) - F (Fin.insertNth j false cqV013)) = 0 := hF j false
    rw [hF' _ (lower4_of_ne_top j (by decide : cqV01 ≠ top4V)),
      hF' _ (lower4_of_ne_top j (by decide : cqV013 ≠ top4V))] at h'
    have hcj := hc j
    simp only [cqLowerP, map_sub, eval_X] at hcj
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hcj)
  have htop : F top5V = F (Fin.insertNth 3 false cqV012) := by
    have h' : (F (Fin.insertNth 4 true top4V) - F (Fin.insertNth 4 true cqV012)) *
        (F (Fin.insertNth 4 true cqV01) - F (Fin.insertNth 4 true cqV013)) = 0 := hF 4 true
    rw [show (Fin.insertNth 4 true cqV013 : Cube.Vertex 5) = Fin.insertNth 2 false top4V by
        decide, hlow 2, hF' _ (by decide : Cube.weight (Fin.insertNth 4 true cqV01 : Cube.Vertex 5) < 4),
      hF' _ (lower4_of_ne_top 2 (by decide : cqV012 ≠ top4V))] at h'
    have hd' := hd
    simp only [cqTopP, map_sub, eval_X] at hd'
    have := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hd')
    rw [insertNth_true_top4, show (Fin.insertNth 4 true cqV012 : Cube.Vertex 5) =
      Fin.insertNth 3 false top4V by decide, hlow 3] at this
    exact this
  have hinit : ∀ y, Cube.weight y < 4 → F y = cqFill a y := fun y h ↦ by
    rw [hF' y h, cqFill_of_lt a h]
  funext x
  rcases weight_cases x with h3 | h4 | h5
  · exact hinit x h3
  · rw [eq_insertNth_missCoord x h4, hlow, cqFill_congr a (hl _)]
    exact hinit _ (lower4_of_ne_top _ (by decide))
  · subst h5
    rw [htop, cqFill_congr a (show cqRep top5V = cqRep (Fin.insertNth 3 false cqV012) by decide)]
    exact hinit _ (lower4_of_ne_top _ (by decide))

/-- **`Q×` has no generic agreement**: over an infinite field, at every point either a lower
slope or the slope of upper face `0` vanishes, so `GenericAgree4 Q×` fails. -/
theorem not_genericAgree4_counterQ [Infinite K] : ¬ GenericAgree4 (counterQ K) := by
  rintro ⟨g, hg, hga⟩
  obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hg
  obtain ⟨⟨hl, hu⟩, -⟩ := hga a ha
  apply hu 0
  rw [slope4_counterQ]
  show ext1 (counterQ K) a (Fin.insertNth 0 true cqV01) -
    ext1 (counterQ K) a (Fin.insertNth 0 true cqV013) = 0
  rw [show (Fin.insertNth 0 true cqV013 : Cube.Vertex 5) = Fin.insertNth 3 false top4V by decide,
    ext1_lowerTop, lowerVal4, solve4_counterQ _ (hl 3),
    show (Fin.insertNth 0 true cqV01 : Cube.Vertex 5) = Fin.insertNth 3 false cqV012 by decide]
  have h3 := lower4_of_ne_top 3 (by decide : cqV012 ≠ top4V)
  have e : ext1 (counterQ K) a (Fin.insertNth 3 false cqV012) = a ⟨_, h3⟩ :=
    ext1_of_lt _ a ⟨_, h3⟩
  rw [e]
  simp [lower4, ext0, h3]

/-! ## Coordinate covariance -/

variable (Q) in
/-- **Coordinate covariance**: permuting the four coordinates of the 4-cube multiplies `Q` by a
nonzero constant, `Q (f ∘ π^*) = c_π Q f` with `(π^* v) k = v (π k)`. -/
def CoordCovariant4 : Prop :=
  ∀ π : Equiv.Perm (Fin 4), ∃ c : K, c ≠ 0 ∧ ∀ f : Cube.Vertex 4 → K,
    Q (fun v ↦ f (v ∘ π)) = c * Q f

/-- The permutation of `Fin 4` carried by `σ` from the face coordinates of `σ⁻¹ j` to those
of `j`. -/
def facePerm (σ : Equiv.Perm (Fin 5)) (j : Fin 5) : Equiv.Perm (Fin 4) :=
  Equiv.removeNone ((finSuccEquiv' (σ.symm j)).symm.trans (σ.trans (finSuccEquiv' j)))

/-- Defining property of `facePerm`. -/
theorem succAbove_facePerm (σ : Equiv.Perm (Fin 5)) (j : Fin 5) (k : Fin 4) :
    j.succAbove (facePerm σ j k) = σ ((σ.symm j).succAbove k) := by
  set e := (finSuccEquiv' (σ.symm j)).symm.trans (σ.trans (finSuccEquiv' j))
  have hne : e (some k) ≠ none := by
    simp only [e, Equiv.trans_apply, finSuccEquiv'_symm_some]
    intro h
    have h' := congrArg (finSuccEquiv' j).symm h
    rw [Equiv.symm_apply_apply] at h'
    have : (σ.symm j).succAbove k = σ.symm j := by
      rw [← Equiv.symm_apply_apply σ ((σ.symm j).succAbove k), h']
      rfl
    exact Fin.succAbove_ne _ _ this
  obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp hne
  have h := Equiv.removeNone_some e ⟨x', hx'⟩
  have h2 := congrArg (finSuccEquiv' j).symm h
  rw [finSuccEquiv'_symm_some] at h2
  rw [facePerm, h2]
  simp [e, finSuccEquiv'_symm_some]

/-- Permuting the coordinates of a 5-cube vertex with an inserted coordinate. -/
theorem insertNth_comp_perm (σ : Equiv.Perm (Fin 5)) (j : Fin 5) (b : Bool)
    (v : Cube.Vertex 4) :
    (Fin.insertNth j b v : Cube.Vertex 5) ∘ σ = Fin.insertNth (σ.symm j) b (v ∘ facePerm σ j) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove (σ.symm j) m with rfl | ⟨k, rfl⟩
  · simp
  · simp only [comp_apply, Fin.insertNth_apply_succAbove]
    rw [← succAbove_facePerm, Fin.insertNth_apply_succAbove]

/-- Permuting coordinates preserves the weight. -/
theorem weight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Cube.Vertex n) :
    Cube.weight (x ∘ σ) = Cube.weight x := by
  unfold Cube.weight
  exact Finset.card_equiv σ (by simp)

/-- On weight-four vertices the missing coordinate is the unique false one. -/
theorem missCoord_eq_of_false (x : Cube.Vertex 5) (hx : Cube.weight x = 4) {m : Fin 5}
    (hm : x m = false) : missCoord x = m := by
  revert x m; decide

/-- The missing coordinate of a permuted weight-four vertex. -/
theorem missCoord_comp_perm (σ : Equiv.Perm (Fin 5)) (x : Cube.Vertex 5) (hx : Cube.weight x = 4) :
    missCoord (x ∘ σ) = σ.symm (missCoord x) :=
  missCoord_eq_of_false _ (by rw [weight_comp_perm]; exact hx)
    (by simp [missCoord_false x hx])

/-- Initial data transported by a permutation of the five coordinates. -/
def permData (σ : Equiv.Perm (Fin 5)) (a : Cube.InitialData 4 K) : Cube.InitialData 4 K :=
  fun w ↦ a ⟨w.val ∘ σ, by rw [weight_comp_perm]; exact w.2⟩

/-- `ext0` of transported data is `ext0` at the permuted vertex. -/
theorem ext0_permData (σ : Equiv.Perm (Fin 5)) (a : Cube.InitialData 4 K) (x : Cube.Vertex 5) :
    ext0 (permData σ a) x = ext0 a (x ∘ σ) := by
  by_cases h : Cube.weight x < 4
  · have h' : Cube.weight (x ∘ σ) < 4 := by rw [weight_comp_perm]; exact h
    simp only [ext0, h, h', dite_true]
    rfl
  · have h' : ¬ Cube.weight (x ∘ σ) < 4 := by rw [weight_comp_perm]; exact h
    simp only [ext0, h, h', dite_false]

/-- A vertex with permuted coordinates is all-true iff the vertex is. -/
theorem comp_perm_eq_top4 (π : Equiv.Perm (Fin 4)) {v : Cube.Vertex 4} :
    v ∘ π = top4V ↔ v = top4V := by
  constructor
  · intro h
    funext k
    simpa using congrFun h (π.symm k)
  · rintro rfl; rfl

omit [Field K] in
/-- Permuting coordinates commutes with updating the top entry. -/
theorem update_comp_perm (π : Equiv.Perm (Fin 4)) (g : Cube.Vertex 4 → K) (y : K) :
    (fun v ↦ update g top4V y (v ∘ π)) = update (fun v ↦ g (v ∘ π)) top4V y := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp only [update_self]; rfl
  · rw [update_of_ne hv, update_of_ne (fun h ↦ hv ((comp_perm_eq_top4 π).1 h))]

/-- Under `Q (f ∘ π^*) = c Q f` the slope scales by `c`. -/
theorem slope4_comp_perm {π : Equiv.Perm (Fin 4)} {c : K}
    (hc : ∀ f : Cube.Vertex 4 → K, Q (fun v ↦ f (v ∘ π)) = c * Q f) (g : Cube.Vertex 4 → K) :
    slope4 Q (fun v ↦ g (v ∘ π)) = c * slope4 Q g := by
  unfold slope4
  rw [← update_comp_perm, ← update_comp_perm, hc, hc]
  ring

/-- Under `Q (f ∘ π^*) = c Q f` with `c ≠ 0` the solved top is unchanged. -/
theorem solve4_comp_perm {π : Equiv.Perm (Fin 4)} {c : K} (hc0 : c ≠ 0)
    (hc : ∀ f : Cube.Vertex 4 → K, Q (fun v ↦ f (v ∘ π)) = c * Q f) (g : Cube.Vertex 4 → K) :
    solve4 Q (fun v ↦ g (v ∘ π)) = solve4 Q g := by
  unfold solve4
  rw [slope4_comp_perm hc, ← update_comp_perm, hc, ← mul_neg, mul_div_mul_left _ _ hc0]

/-- Lower face `j` of transported data is lower face `σ⁻¹ j` with permuted coordinates. -/
theorem lower4_permData (σ : Equiv.Perm (Fin 5)) (a : Cube.InitialData 4 K) (j : Fin 5) :
    lower4 (permData σ a) j = fun v ↦ lower4 a (σ.symm j) (v ∘ facePerm σ j) := by
  funext v
  simp only [lower4, ext0_permData, insertNth_comp_perm]

/-- Under covariance the lower solves of transported data are permuted. -/
theorem lowerVal4_permData (hcov : CoordCovariant4 Q) (σ : Equiv.Perm (Fin 5))
    (a : Cube.InitialData 4 K) (j : Fin 5) :
    lowerVal4 Q (permData σ a) j = lowerVal4 Q a (σ.symm j) := by
  obtain ⟨c, hc0, hc⟩ := hcov (facePerm σ j)
  rw [lowerVal4, lower4_permData, solve4_comp_perm hc0 hc, lowerVal4]

/-- Under covariance `ext1` of transported data is `ext1` at the permuted vertex. -/
theorem ext1_permData (hcov : CoordCovariant4 Q) (σ : Equiv.Perm (Fin 5))
    (a : Cube.InitialData 4 K) (x : Cube.Vertex 5) :
    ext1 Q (permData σ a) x = ext1 Q a (x ∘ σ) := by
  rcases weight_cases x with h3 | h4 | h5
  · have h' : Cube.weight (x ∘ σ) < 4 := by rw [weight_comp_perm]; exact h3
    simp only [ext1, h3, h', dite_true]
    rfl
  · have h' : Cube.weight (x ∘ σ) = 4 := by rw [weight_comp_perm]; exact h4
    simp only [ext1, h4, h', lt_irrefl, dite_false, ite_true, lowerVal4_permData hcov,
      missCoord_comp_perm σ x h4]
  · subst h5
    have : (top5V ∘ σ : Cube.Vertex 5) = top5V := rfl
    rw [this, ext1_top5, ext1_top5]

/-- Under covariance upper face `i` of transported data is upper face `σ⁻¹ i` with permuted
coordinates. -/
theorem upper4_permData (hcov : CoordCovariant4 Q) (σ : Equiv.Perm (Fin 5))
    (a : Cube.InitialData 4 K) (i : Fin 5) :
    upper4 Q (permData σ a) i = fun v ↦ upper4 Q a (σ.symm i) (v ∘ facePerm σ i) := by
  funext v
  simp only [upper4, ext1_permData hcov, insertNth_comp_perm]

/-- **Under covariance every upper slope polynomial is nonzero**: over an infinite field, for
multiaffine coordinate-covariant `Q` with `Consistent5 Q`, every `A'_i ≠ 0`. -/
theorem upperA4_ne_zero_of_covariant [Infinite K] (hQ : MultiAffine4 Q)
    (hcov : CoordCovariant4 Q) (hc : Consistent5 Q) (i : Fin 5) : upperA4 Q i ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_upperA4_ne_zero_of_consistent5 hQ hc
  have hlowA := lowerA4_ne_zero_of_consistent5 hQ hc
  have hprod : (∏ j, lowerA4 Q j) * upperA4 Q i₀ ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA j) hi₀
  obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod
  rw [map_mul, map_prod] at ha
  have hl : ∀ j, slope4 Q (lower4 a j) ≠ 0 := fun j ↦ by
    rw [← eval_lowerA4 hQ]
    exact (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha)) j (Finset.mem_univ _)
  have hu : slope4 Q (upper4 Q a i₀) ≠ 0 := by
    have := right_ne_zero_of_mul ha
    rw [eval_upperA4 hQ a hl] at this
    exact right_ne_zero_of_mul this
  set σ := Equiv.swap i i₀
  have hσ : σ.symm i = i₀ := by simp [σ, Equiv.symm_swap]
  have hl' : ∀ j, slope4 Q (lower4 (permData σ a) j) ≠ 0 := fun j ↦ by
    obtain ⟨c, hc0, hcf⟩ := hcov (facePerm σ j)
    rw [lower4_permData, slope4_comp_perm hcf]
    exact mul_ne_zero hc0 (hl _)
  have hu' : slope4 Q (upper4 Q (permData σ a) i) ≠ 0 := by
    obtain ⟨c, hc0, hcf⟩ := hcov (facePerm σ i)
    rw [upper4_permData hcov, slope4_comp_perm hcf, hσ]
    exact mul_ne_zero hc0 hu
  intro h0
  have := eval_upperA4 hQ (permData σ a) hl' i
  rw [h0, map_zero, eq_comm, mul_eq_zero] at this
  exact this.elim (upperScale4_ne_zero hQ _ hl' i) hu'

/-- **The converse for covariant equations**: over an infinite field, for multiaffine
coordinate-covariant `Q`, `GenericAgree4 Q ↔ Consistent5 Q`. Scope: a bridge under the
covariance hypothesis; covariance of any particular class must be proved separately, and this
is not a BHCC result. -/
theorem genericAgree4_iff_consistent5_of_covariant [Infinite K] (hQ : MultiAffine4 Q)
    (hcov : CoordCovariant4 Q) : GenericAgree4 Q ↔ Consistent5 Q := by
  refine ⟨consistent5_of_genericAgree4 hQ, fun hc ↦ ?_⟩
  refine genericAgree4_of_consistent5_of_regPoly4_ne_zero hQ hc (mul_ne_zero ?_ ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ lowerA4_ne_zero_of_consistent5 hQ hc j
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ upperA4_ne_zero_of_covariant hQ hcov hc i

end IntegrableSystems.BHCC
