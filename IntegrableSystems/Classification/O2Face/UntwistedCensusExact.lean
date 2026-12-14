module

public import IntegrableSystems.Classification.O2Face.UntwistedSBKPPurityFinish
public import IntegrableSystems.Classification.O2Face.UntwistedBinomialSetsEq
public import IntegrableSystems.Classification.O2Face.UntwistedBinomialCard
public import IntegrableSystems.Classification.O2Face.UntwistedMiwaEdgePurity
public import IntegrableSystems.Classification.O2Face.UntwistedLabelBridges
import Mathlib.Tactic

/-! # Exact untwisted census

Class purity reduces arbitrary nondegenerate parameters to seven patterns.
Literal affine and edge label bridges then identify the finite census.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Face

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2Param Untwisted

noncomputable section

variable {K : Type*} [Field K]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Binomial occurrence forces the homogeneous or paired-Miwa pattern. -/
theorem binom_pure [Infinite K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S)
    (hS : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp)
    (hB : ∃ n, (c n).1 = .binom ∨ (c n).2 = .binom) :
    (∀ n, c n = (.binom, .binom)) ∨
    ∃ j, ∀ n, c n = if n = j then (.miwa, .miwa) else (.binom, .binom) := by
  exact (binom_localRules hc h hS).pure hB
    (binom_card_two_impossible hc h hS (binom_sets_eq hc h hS))
    (fun _ h3 hj ↦ binom_card_three_forces_miwa hc h hS (binom_sets_eq hc h hS) h3 hj)

/-- The seven possible class patterns of a consistent untwisted system. -/
def ClassAllowed (c : ClassWord) : Prop :=
  (∀ n, c n = (.lin, .lin)) ∨ (∀ n, c n = (.miwa, .miwa)) ∨
  (∀ n, c n = (.sbkp, .sbkp)) ∨ (∀ n, c n = (.binom, .binom)) ∨
  (∀ n, c n = (.edge, .edge)) ∨
  (∃ j, ∀ n, c n = if n = j then (.miwa, .miwa) else (.binom, .binom)) ∨
  (∃ ρ : Bool, ∀ n, c n = if decide (n.val < 2) = ρ then (.edge, .edge) else (.lin, .lin))

/-- Generic agreement forces one of the seven class patterns. -/
theorem class_purity [CharZero K] {c : ClassWord} {S : Face8System K}
    (hc : HasClasses c S) (h : GenericAgreeS S) : ClassAllowed c := by
  classical
  by_cases hS : ∃ n, (c n).1 = .sbkp ∨ (c n).2 = .sbkp
  · exact Or.inr (Or.inr (Or.inl (sbkp_pure hc h hS)))
  have hs : ∀ n, (c n).1 ≠ .sbkp ∧ (c n).2 ≠ .sbkp := by
    simpa only [not_exists, not_or] using hS
  by_cases hB : ∃ n, (c n).1 = .binom ∨ (c n).2 = .binom
  · rcases binom_pure hc h hs hB with hb | hb
    · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))
  have hb : ∀ n, (c n).1 ≠ .binom ∧ (c n).2 ≠ .binom := by
    simpa only [not_exists, not_or] using hB
  have hW : ∀ n, (c n).1 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .miwa, .edge} : Finset FaceClass) := by
    intro n
    have := hs n
    have := hb n
    constructor <;> cases h₁ : (c n).1 <;> cases h₂ : (c n).2 <;> simp_all
  by_cases hM : ∃ n, (c n).1 = .miwa ∨ (c n).2 = .miwa
  · exact Or.inr (Or.inl (miwa_pure hc h hW hM))
  have hm : ∀ n, (c n).1 ≠ .miwa ∧ (c n).2 ≠ .miwa := by
    simpa only [not_exists, not_or] using hM
  have hW' : ∀ n, (c n).1 ∈ ({.lin, .edge} : Finset FaceClass) ∧
      (c n).2 ∈ ({.lin, .edge} : Finset FaceClass) := by
    intro n
    simpa only [mem_insert, mem_singleton, (hm n).1, (hm n).2, false_or] using hW n
  by_cases hE : ∃ n, (c n).1 = .edge ∨ (c n).2 = .edge
  · rcases edge_pure hc h hW' hE with he | he
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
  have he : ∀ n, (c n).1 ≠ .edge ∧ (c n).2 ≠ .edge := by
    simpa only [not_exists, not_or] using hE
  refine Or.inl fun n ↦ Prod.ext ?_ ?_
  · simpa only [mem_insert, mem_singleton, (he n).1, or_false] using (hW' n).1
  · simpa only [mem_insert, mem_singleton, (he n).2, or_false] using (hW' n).2

/-- The nonlinear singleton classes determine their literal labels. -/
private theorem label_of_singleton_class (l k : FaceLabel)
    (hk : k = .M ∨ k = .B ∨ k = .S) (h : l.cls = k.cls) : l = k := by
  rcases hk with rfl | rfl | rfl <;> cases l <;> simp_all [FaceLabel.cls]

private theorem word_of_singleton_class {w : EightWord} {v : OppositeWord}
    (hv : ∀ n, v n = .M ∨ v n = .B ∨ v n = .S)
    (hc : ∀ n, ((w n).1.cls, (w n).2.cls) = ((v n).cls, (v n).cls)) :
    w = doubleWord v := by
  funext n
  exact Prod.ext (label_of_singleton_class _ _ (hv n) (congrArg Prod.fst (hc n)))
    (label_of_singleton_class _ _ (hv n) (congrArg Prod.snd (hc n)))

/-- Necessity of the finite literal-label census. -/
theorem admitsEightFace_allowed [CharZero K] {w : EightWord}
    (h : AdmitsEightFace K w) : AllowedEightFace w := by
  obtain ⟨S, hw, h⟩ := h
  have hp := class_purity hw.hasClasses h
  apply (allowed_eightFace_iff w).mpr
  rcases hp with hlin | hm | hs | hb | he | hmb | hmix
  · have hpair (n : Fin 4) : ∃ k, affinePair k = w n := by
      have hn := hlin n
      rcases hwn : w n with ⟨a,b⟩
      cases a <;> cases b <;> simp_all [FaceLabel.cls]
      all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
    choose a ha using hpair
    have haw : affineWord a = w := funext ha
    exact Or.inl ⟨a, affine_admits_permitted a (haw.symm ▸ (⟨S,hw,h⟩ : AdmitsEightFace K w)), haw⟩
  · have hw' := word_of_singleton_class (fun _ ↦ Or.inl rfl) hm
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))
  · have hw' := word_of_singleton_class (fun _ ↦ Or.inr (Or.inr rfl)) hs
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw')))))
  · have hw' := word_of_singleton_class (fun _ ↦ Or.inr (Or.inl rfl)) hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))
  · have hW : ∀ n, (w n).1.cls ∈ ({.lin,.edge} : Finset FaceClass) ∧
        (w n).2.cls ∈ ({.lin,.edge} : Finset FaceClass) := by
      intro n
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he n)
      simp [h₁,h₂]
    have hg (n : Fin 4) := edge_group_eq hw h hW
      (Or.inl (show (w n).1.cls = .edge from congrArg Prod.fst (he n)))
    have hlabel (n : Fin 4) : (w n).1 = (w n).2 ∧
        (w (sigma n)).2 = (w n).2 := ⟨(hg n).2.2.2.1,(hg n).2.2.2.2.2⟩
    have hchoices : ∀ a b : FaceLabel, a.cls = .edge → b.cls = .edge →
        ∃ p : Bool × Bool, ∀ n : Fin 4,
          (if n.val < 2 then (a,a) else (b,b)) =
            doubleWord (affEdgeWord (AffEdgeLaw.pureWord p.1 p.2)) n := by
      decide
    obtain ⟨p,hp⟩ := hchoices (w 0).2 (w 2).2
      (congrArg Prod.snd (he 0)) (congrArg Prod.snd (he 2))
    refine Or.inr (Or.inl ⟨p, ?_⟩)
    funext n
    rw [← hp n]
    have h₁ := hlabel 0
    have h₂ := hlabel 2
    fin_cases n <;> simp only [sigma, Matrix.cons_val_zero,
      Matrix.cons_val_two] at h₁ h₂ ⊢
    all_goals simp only [Fin.reduceFinMk, Nat.reduceLT, ite_true, ite_false]
    all_goals apply Prod.ext
    all_goals first | exact (hlabel _).1.symm | rfl |
      exact h₁.2.symm | exact h₂.2.symm |
      exact h₁.2.symm.trans (hlabel 1).1.symm |
      exact h₂.2.symm.trans (hlabel 3).1.symm
  · obtain ⟨j,hj⟩ := hmb
    have hc : ∀ n, ((w n).1.cls, (w n).2.cls) =
        ((miwaBinomialWord j n).cls, (miwaBinomialWord j n).cls) := by
      intro n
      by_cases hn : n = j <;> simpa only [miwaBinomialWord, hn, ite_true, ite_false,
        FaceLabel.cls] using hj n
    have hv : ∀ n, miwaBinomialWord j n = .M ∨ miwaBinomialWord j n = .B ∨
        miwaBinomialWord j n = .S := by
      intro n
      by_cases hn : n = j <;> simp [miwaBinomialWord, hn]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j,(word_of_singleton_class hv hc).symm⟩)))
  · obtain ⟨ρ,hρ⟩ := hmix
    have hW : ∀ n, (w n).1.cls ∈ ({.lin,.edge} : Finset FaceClass) ∧
        (w n).2.cls ∈ ({.lin,.edge} : Finset FaceClass) := by
      intro n
      have hn := hρ n
      change ((w n).1.cls, (w n).2.cls) = _ at hn
      split_ifs at hn <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj hn <;> simp [h₁,h₂]
    obtain ⟨k,hk⟩ := mixed_labels_necessary_of_class_group_eq hw h ρ hρ (by
      intro n hn
      have hc : (w n).1.cls = .edge := congrArg Prod.fst (by simpa only [hn, ite_true] using hρ n)
      obtain ⟨h₁,h₂,h₃,_⟩ := edge_group_eq hw h hW (Or.inl hc)
      exact ⟨h₁,h₂,h₃⟩)
    exact Or.inr (Or.inr (Or.inl ⟨⟨!ρ,k⟩,hk.symm⟩))

/-- Semantic admission is exactly the finite 165-word predicate. -/
theorem admitsEightFace_iff [CharZero K] (w : EightWord) :
    AdmitsEightFace K w ↔ AllowedEightFace w :=
  ⟨admitsEightFace_allowed, allowedEightFace_admits⟩

/-- Equal opposite polynomials are admitted exactly for the 39-word predicate. -/
theorem admitsOppositeEqual_iff [CharZero K] (w : OppositeWord) :
    AdmitsOppositeEqual K w ↔ AllowedOppositeEqual w :=
  ⟨fun h ↦ (allowed_double_iff w).mp
    (admitsEightFace_allowed (admitsEightFace_of_oppositeEqual h)), allowedOppositeEqual_admits⟩

/-- Exact census of independently labelled facets. -/
theorem admitsEightFace_card [CharZero K] :
    Nat.card {w : EightWord // AdmitsEightFace K w} = 165 := by
  have e : {w : EightWord // AdmitsEightFace K w} ≃
      {w : EightWord // AllowedEightFace w} :=
    Equiv.subtypeEquiv (Equiv.refl EightWord) (admitsEightFace_iff (K := K))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact allowed_eightFace_card

/-- Exact census with equal opposite polynomials. -/
theorem admitsOppositeEqual_card [CharZero K] :
    Nat.card {w : OppositeWord // AdmitsOppositeEqual K w} = 39 := by
  have e : {w : OppositeWord // AdmitsOppositeEqual K w} ≃
      {w : OppositeWord // AllowedOppositeEqual w} :=
    Equiv.subtypeEquiv (Equiv.refl OppositeWord) (admitsOppositeEqual_iff (K := K))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact allowed_oppositeEqual_card

end
end IntegrableSystems.CubeType.O2Face
