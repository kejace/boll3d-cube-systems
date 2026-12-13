module

public import IntegrableSystems.Classification.O2Face.FaceBinomial
public import IntegrableSystems.Classification.O2Face.SignedGraphW8

/-!
# Quartic binomial supports, Laurent cocycles, and cube orbits
Word positions are `123,124,134,234`, hence omitted bits `8,4,2,1`.
Labels are zero based in Lean: `0,...,6` denote the printed digits `1,...,7`.
All exponent arithmetic is in `ℤ`, independently of the characteristic.
The algebraic statements use an arbitrary commutative group, and therefore
apply to the nonzero torus `Kˣ` over every field, including finite fields.
Finite certificates use ordinary kernel reduction. The enumerators and
endpoint counter recurse directly on lists, without an accumulator reversal.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
set_option Elab.async true
@[expose] public section

namespace IntegrableSystems.CubeType.O2Face.QuarticBinomialOrbits
open Finset
noncomputable section
/-- Boolean reflection of a finite universal quantifier, with shallow reduction. -/
private def bcheck {n : ℕ} (p : Fin n → Bool) : Bool := (List.ofFn p).all id
private theorem bcheck_iff {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    bcheck (fun i ↦ decide (P i)) = true ↔ ∀ i, P i := by
  simp [bcheck, List.all_eq_true, List.mem_ofFn]
local macro "finite_decide" : tactic =>
  `(tactic| (simp -implicitDefEqProofs -decide -failIfUnchanged only
    [← bcheck_iff, Bool.decide_coe]; decide +kernel))
/-- Force a computed natural before passing it to repeated comparisons. -/
def forceNat {α : Sort*} (n : ℕ) (f : ℕ → α) : α :=
  match n with | 0 => f 0 | k + 1 => f (k + 1)
@[simp] theorem forceNat_eq {α : Sort*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl
def lookup4 {α : Sort*} (a0 a1 a2 a3 : α) (i : Fin 4) : α :=
  match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
def lookup7 {α : Sort*} (a0 a1 a2 a3 a4 a5 a6 : α) (i : Fin 7) : α :=
  match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6
def lookup8 {α : Sort*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (i : Fin 8) : α :=
  match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7
def lookup11 {α : Sort*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) (i : Fin 11) : α :=
  match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | _ => a10
def lookup18 {α : Sort*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : α) (i : Fin 18) : α :=
  match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14 | 15 => a15 | 16 => a16 | _ => a17
abbrev Word := Fin 7 × Fin 7 × Fin 7 × Fin 7
abbrev Permutation := Fin 4 × Fin 4 × Fin 4 × Fin 4
def entry (w : Word) (i : Fin 4) : Fin 7 := (lookup4 (w.1) (w.2.1) (w.2.2.1) (w.2.2.2)) i
def permEntry (p : Permutation) (i : Fin 4) : Fin 4 := (lookup4 (p.1) (p.2.1) (p.2.2.1) (p.2.2.2)) i
/-- Local Walsh masks, in exactly the order of `FaceBinomial`. -/
def walshMasks : Fin 7 → ℕ := (lookup7 (6) (5) (3) (7) (1) (2) (4))
/-- Lifted masks in increasing local direction order. -/
def maskTable : Fin 4 → Fin 7 → ℕ := (lookup4 ((lookup7 (6) (5) (3) (7) (1) (2) (4))) ((lookup7 (10) (9) (3) (11) (1) (2) (8))) ((lookup7 (12) (9) (5) (13) (1) (4) (8))) ((lookup7 (12) (10) (6) (14) (2) (4) (8))))
def mask (w : Word) (i : Fin 4) : ℕ := maskTable i (entry w i)
def direction : Fin 4 → ℕ := (lookup4 (8) (4) (2) (1))
/-- Cardinality of the intersection of a mask with the complemented vertex. -/
def intersectionSize (m v : ℕ) : ℕ :=
  (if m.testBit 0 && !(v.testBit 0) then 1 else 0) +
  (if m.testBit 1 && !(v.testBit 1) then 1 else 0) +
  (if m.testBit 2 && !(v.testBit 2) then 1 else 0) +
  (if m.testBit 3 && !(v.testBit 3) then 1 else 0)
/-- `e_i(v) = (-1)^|m_i ∩ (1 xor v)|`, as an integer. -/
def exponent (w : Word) (i : Fin 4) (v : ℕ) : ℤ :=
  if intersectionSize (mask w i) v % 2 = 0 then 1 else -1
def endpoints (w : Word) : List ℕ :=
  forceNat (mask w 0) fun a ↦ forceNat (mask w 1) fun b ↦
  forceNat (mask w 2) fun c ↦ forceNat (mask w 3) fun d ↦
    [a, a + 8, b, b + 4, c, c + 2, d, d + 1]
/-- Counts distinct elements without constructing a reversed accumulator. -/
def distinctCount [BEq α] : List α → ℕ
  | [] => 0
  | a :: as => (if as.contains a then 0 else 1) + distinctCount as
private theorem distinctCount_card {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] (xs : List α) : distinctCount xs = xs.toFinset.card := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simp [distinctCount, ha, ih]
    · simp [distinctCount, ha, ih, Finset.card_insert_of_notMem, Nat.add_comm]
/-- The five-endpoint rainbow-tree criterion. -/
def Admissible (w : Word) : Prop := distinctCount (endpoints w) = 5
instance (w : Word) : Decidable (Admissible w) := inferInstanceAs (Decidable (_ = _))
def Constant (w : Word) : Prop := w.1 = w.2.1 ∧ w.1 = w.2.2.1 ∧ w.1 = w.2.2.2
instance (w : Word) : Decidable (Constant w) := inferInstanceAs (Decidable (_ ∧ _))
def seven : List (Fin 7) := [0,1,2,3,4,5,6]
/-- A shallow enumerator: no list of 2401 proof-bearing elements is reduced. -/
def count7 (f : Fin 7 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
def countWords (p : Word → Bool) : ℕ :=
  count7 fun a ↦ count7 fun b ↦ count7 fun c ↦ count7 fun d ↦ if p (a,b,c,d) then 1 else 0
def forallWords (p : Word → Bool) : Bool := seven.all fun a ↦ seven.all fun b ↦ seven.all fun c ↦ seven.all fun d ↦ p (a,b,c,d)
private theorem forallWords_spec (p : Word → Bool) :
    forallWords p = true ↔ ∀ w, p w = true := by
  have hs : ∀ i : Fin 7, i ∈ seven := by decide +kernel
  simp only [forallWords, List.all_eq_true]
  constructor
  · intro h ⟨a,b,c,d⟩
    exact h a (hs a) b (hs b) c (hs c) d (hs d)
  · intro h a _ b _ c _ d _
    exact h (a,b,c,d)
private theorem count7_add (f g : Fin 7 → ℕ) :
    count7 (fun i ↦ f i + g i) = count7 f + count7 g := by
  simp only [count7]
  omega
private theorem countWords_split (p q : Word → Bool) :
    countWords p = countWords (fun w ↦ p w && q w) + countWords (fun w ↦ p w && !q w) := by
  have h (w : Word) : (if p w then 1 else 0 : ℕ) =
      (if p w && q w then 1 else 0) + (if p w && !q w then 1 else 0) := by
    cases p w <;> cases q w <;> rfl
  unfold countWords
  simp_rw [h, count7_add]
private theorem constant_admissible (w : Word) (hw : Constant w) : Admissible w := by
  rcases w with ⟨a,b,c,d⟩
  change a = b ∧ a = c ∧ a = d at hw
  rcases hw with ⟨rfl,rfl,rfl⟩
  have h : ∀ a : Fin 7, Admissible (a,a,a,a) := by finite_decide
  exact h a
private def prefixVertices (a b c : Fin 7) : List ℕ := [maskTable 0 a,maskTable 0 a+8,maskTable 1 b,maskTable 1 b+4,maskTable 2 c,maskTable 2 c+2]
private def completePrefix (pre : List ℕ) (n m : ℕ) : Bool :=
  if n = 4 then pre.contains m != pre.contains (m+1)
  else if n = 5 then pre.contains m && pre.contains (m+1) else false
private theorem completePrefix_spec (pre : List ℕ) (n m : ℕ)
    (hn : n = distinctCount pre) (hb : 4 ≤ n ∧ n ≤ 6) :
    completePrefix pre n m = true ↔ distinctCount (pre ++ [m,m+1]) = 5 := by
  have hc : distinctCount (pre ++ [m,m+1]) =
      n + (if pre.contains m then 0 else 1) + (if pre.contains (m+1) then 0 else 1) := by
    rw [hn]
    by_cases ha : m ∈ pre <;> by_cases hb : m+1 ∈ pre <;>
      simp [distinctCount_card, List.toFinset_append, Finset.union_insert, ha, hb, Nat.add_assoc]
  have hn' : n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hn' with rfl | rfl | rfl
  all_goals by_cases ha : m ∈ pre <;> by_cases hb : m+1 ∈ pre <;>
    simp [completePrefix, hc, ha, hb]
private theorem prefix_bounds : ∀ a b c : Fin 7,
    4 ≤ distinctCount (prefixVertices a b c) ∧ distinctCount (prefixVertices a b c) ≤ 6 := by
  finite_decide
private def censusRow (a : Fin 7) : ℕ :=
  forceNat (maskTable 0 a) fun m0 ↦ count7 fun b ↦
  forceNat (maskTable 1 b) fun m1 ↦ count7 fun c ↦
  forceNat (maskTable 2 c) fun m2 ↦
  let pre := [m0,m0+8,m1,m1+4,m2,m2+2]
  forceNat (distinctCount pre) fun n ↦ count7 fun d ↦
  forceNat (maskTable 3 d) fun m3 ↦ if completePrefix pre n m3 then 1 else 0
private theorem censusRow_spec (a : Fin 7) : censusRow a =
    count7 (fun b ↦ count7 (fun c ↦ count7 (fun d ↦
      if decide (Admissible (a,b,c,d)) then 1 else 0))) := by
  unfold censusRow; rw [forceNat_eq]; congr 1; funext b
  rw [forceNat_eq]; congr 1; funext c
  rw [forceNat_eq]; dsimp only; rw [forceNat_eq]; congr 1; funext d
  rw [forceNat_eq]
  have h := completePrefix_spec (prefixVertices a b c)
    (distinctCount (prefixVertices a b c)) (maskTable 3 d) rfl (prefix_bounds a b c)
  simp only [Admissible, endpoints, forceNat_eq, mask, entry, lookup4, decide_eq_true_eq]
  change (if completePrefix (prefixVertices a b c)
      (distinctCount (prefixVertices a b c)) (maskTable 3 d) then 1 else 0) =
    if distinctCount (prefixVertices a b c ++ [maskTable 3 d,maskTable 3 d+1]) = 5 then 1 else 0
  simp only [h]
private theorem census0 : censusRow 0 = 42 := by decide +kernel
private theorem census1 : censusRow 1 = 42 := by decide +kernel
private theorem census2 : censusRow 2 = 42 := by decide +kernel
private theorem census3 : censusRow 3 = 44 := by decide +kernel
private theorem census4 : censusRow 4 = 35 := by decide +kernel
private theorem census5 : censusRow 5 = 35 := by decide +kernel
private theorem census6 : censusRow 6 = 35 := by decide +kernel
private theorem constant_count : countWords (fun w ↦ decide (Constant w)) = 7 := by
  decide +kernel
private theorem partition_count {A B C : ℕ} (h : A = B + C)
    (ha : A = 275) (hb : B = 7) : C = 268 := by omega
/-- Exact counts of all ordered words, using four independent seven-way sums. -/
theorem exact_counts :
    7 ^ 4 = 2401 ∧
    countWords (fun w ↦ decide (Admissible w)) = 275 ∧
    countWords (fun w ↦ decide (Admissible w ∧ Constant w)) = 7 ∧
    countWords (fun w ↦ decide (Admissible w ∧ ¬ Constant w)) = 268 := by
  have ha : countWords (fun w ↦ decide (Admissible w)) = 275 := by
    unfold countWords
    refine (congrArg count7 (funext fun a ↦ (censusRow_spec a).symm)).trans ?_
    simp only [count7, census0, census1, census2, census3, census4, census5, census6]
  have hc : countWords (fun w ↦ decide (Admissible w ∧ Constant w)) = 7 := by
    have he : (fun w ↦ decide (Admissible w ∧ Constant w)) =
        (fun w ↦ decide (Constant w)) := by
      funext w
      by_cases h : Constant w
      · simp [h, constant_admissible w h]
      · simp [h]
    rw [he]
    exact constant_count
  have hs := countWords_split (fun w ↦ decide (Admissible w)) (fun w ↦ decide (Constant w))
  simp only [← Bool.decide_and, ← decide_not] at hs
  exact ⟨by decide, ha, hc, partition_count hs ha hc⟩
/-- All 24 permutations of the four omitted directions. -/
def permutations : List Permutation := [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1), (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0), (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0), (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]
/-- Every bijection occurs; no non-bijection is included. -/
theorem permutations_complete (p : Permutation) :
    p ∈ permutations ↔ Function.Bijective (permEntry p) := by
  have h : ∀ p : Permutation,
      p ∈ permutations ↔ Function.Bijective (permEntry p) := by finite_decide
  exact h p
def source (p : Permutation) (i : Fin 4) : Fin 4 :=
  if permEntry p 0 = i then 0 else if permEntry p 1 = i then 1
  else if permEntry p 2 = i then 2 else 3
/-- The usual action on subset masks, transporting all four ambient bits. -/
def actMask (p : Permutation) (m : ℕ) : ℕ :=
  (if m.testBit 3 then direction (permEntry p 0) else 0) +
  (if m.testBit 2 then direction (permEntry p 1) else 0) +
  (if m.testBit 1 then direction (permEntry p 2) else 0) +
  (if m.testBit 0 then direction (permEntry p 3) else 0)
/-- Increasing local axes, expressed in omitted-direction indices. -/
def localAxis (i : Fin 4) (k : Fin 7) : Fin 4 :=
  let a := if k.val < 3 then k.val else k.val - 4
  if a = 0 then (if i = 3 then 2 else 3)
  else if a = 1 then (if i.val < 2 then 2 else 1)
  else if i = 0 then 1 else 0
/-- Transport a Walsh mask by transporting its selected or missing axis. -/
def fastLabel (p : Permutation) (i : Fin 4) (k : Fin 7) : Fin 7 :=
  if k = 3 then 3 else
  let j := permEntry p (localAxis i k)
  let n := permEntry p i
  let a := if n.val > j.val then 2 - j.val else 3 - j.val
  Fin.ofNat 7 (if k.val < 3 then a else 4 + a)
def transportedLabel (p : Permutation) (w : Word) (i : Fin 4) : Fin 7 := fastLabel p (source p i) (entry w (source p i))
def actWord (p : Permutation) (w : Word) : Word := (transportedLabel p w 0, transportedLabel p w 1,
    transportedLabel p w 2, transportedLabel p w 3)
/-- The computed action transports exactly the ambient direction and Walsh mask. -/
theorem actWord_masks (p : Permutation) (hp : p ∈ permutations) (w : Word) (i : Fin 4) :
    mask (actWord p w) (permEntry p i) = actMask p (mask w i) := by
  have hs : ∀ p ∈ permutations, ∀ i : Fin 4, source p (permEntry p i) = i := by
    have h : permutations.all (fun p ↦ decide
        (∀ i : Fin 4, source p (permEntry p i) = i)) = true := by finite_decide
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  have hm : ∀ p ∈ permutations, ∀ i : Fin 4, ∀ k : Fin 7,
      maskTable (permEntry p i) (fastLabel p i k) =
        actMask p (maskTable i k) := by
    have h : permutations.all (fun p ↦ decide (∀ i : Fin 4, ∀ k : Fin 7,
        maskTable (permEntry p i) (fastLabel p i k) =
          actMask p (maskTable i k))) = true := by finite_decide
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  have he (j : Fin 4) : entry (actWord p w) j = transportedLabel p w j := by
    fin_cases j <;> rfl
  simp only [mask, he, transportedLabel, hs p hp i]
  exact hm p hp i _
/-- Reflections fix every support partition. Their only decoration effect
is inversion of parameters with odd intersection with the Walsh mask. -/
def reflectWord (_b : Fin 16) (w : Word) : Word := w
theorem reflection_support (b : Fin 16) (w : Word) : reflectWord b w = w := rfl
/-- Representatives in the exact order of the report's parameter-law table. -/
def representative : Fin 18 → Word := (lookup18 ((0,0,0,1)) ((0,0,0,3)) ((0,0,1,1)) ((0,0,3,3)) ((0,0,5,1)) ((0,0,5,2)) ((0,0,5,3)) ((0,0,5,5)) ((0,1,3,3)) ((0,3,3,3)) ((0,3,5,3)) ((0,4,5,5)) ((0,5,5,2)) ((0,5,5,3)) ((0,5,5,4)) ((4,4,4,5)) ((4,4,5,5)) ((3,3,3,3)))
/-- Explicit finite orbit sets. The following proofs check these against
the direction action and against all 2401 inputs. -/
def members : Fin 18 → List Word := (lookup18 (-- 1112
  [(0,0,0,0), (0,0,0,1), (0,0,0,2), (0,2,2,2), (1,1,0,0), (1,1,1,0), (1,1,2,0), (1,2,2,2), (2,0,1,1), (2,1,1,1), (2,2,1,1), (2,2,2,2)]) (-- 1114
  [(0,0,0,3), (1,1,3,0), (2,3,1,1), (3,2,2,2)]) (-- 1122
  [(0,0,1,1), (0,0,2,2), (0,1,0,0), (0,2,0,2), (1,0,0,0), (1,1,1,1), (1,1,2,2), (1,2,2,0), (2,0,0,1), (2,1,1,0), (2,2,1,2), (2,2,2,1)]) (-- 1144
  [(0,0,3,3), (0,3,0,3), (1,1,3,3), (1,3,3,0), (2,3,1,3), (2,3,3,1), (3,0,0,3), (3,1,3,0), (3,2,2,3), (3,2,3,2), (3,3,1,1), (3,3,2,2)]) (-- 1162
  [(0,0,5,1), (0,0,6,2), (0,2,4,2), (0,4,2,2), (0,5,0,0), (0,6,0,2), (1,1,1,5), (1,1,2,6), (1,2,2,4), (1,4,0,0), (1,5,2,2), (1,6,2,0), (2,0,4,1), (2,1,1,4), (2,2,1,6), (2,2,2,5), (2,2,5,2), (2,2,6,1), (4,0,1,1), (4,1,0,0), (5,0,0,0), (5,1,1,1), (6,0,0,1), (6,1,1,0)]) (-- 1163
  [(0,0,5,2), (0,0,6,1), (0,2,5,2), (0,5,0,2), (0,5,2,2), (0,6,0,0), (1,1,1,6), (1,1,2,5), (1,2,2,5), (1,4,2,0), (1,4,2,2), (1,6,0,0), (2,0,6,1), (2,1,1,6), (2,2,1,4), (2,2,2,4), (2,2,4,1), (2,2,4,2), (4,1,1,0), (4,1,1,1), (5,0,0,1), (5,0,1,1), (6,0,0,0), (6,1,0,0)]) (-- 1164
  [(0,0,5,3), (0,0,6,3), (0,5,0,3), (0,6,0,3), (1,1,3,5), (1,1,3,6), (1,4,3,0), (1,6,3,0), (2,3,1,4), (2,3,1,6), (2,3,4,1), (2,3,6,1), (3,2,2,4), (3,2,2,5), (3,2,4,2), (3,2,5,2), (3,4,2,2), (3,5,2,2), (4,1,3,0), (4,3,1,1), (5,0,0,3), (5,3,1,1), (6,0,0,3), (6,1,3,0)]) (-- 1166
  [(0,0,5,5), (0,0,6,6), (0,5,0,4), (0,6,0,6), (1,1,5,5), (1,1,6,6), (1,4,4,0), (1,6,6,0), (2,4,4,1), (2,5,1,4), (2,6,1,6), (2,6,6,1), (4,1,4,0), (4,2,4,2), (4,4,1,1), (4,4,2,2), (5,0,0,4), (5,2,2,4), (5,5,1,1), (5,5,2,2), (6,0,0,5), (6,1,5,0), (6,2,2,5), (6,2,5,2)]) (-- 1244
  [(0,1,3,3), (0,3,1,3), (1,0,3,3), (1,3,3,1), (2,3,0,3), (2,3,3,0), (3,0,2,3), (3,1,3,2), (3,2,0,3), (3,2,3,0), (3,3,1,2), (3,3,2,1)]) (-- 1444
  [(0,3,3,3), (1,3,3,3), (2,3,3,3), (3,0,3,3), (3,1,3,3), (3,2,3,3), (3,3,0,3), (3,3,1,3), (3,3,2,3), (3,3,3,0), (3,3,3,1), (3,3,3,2)]) (-- 1464
  [(0,3,5,3), (0,5,3,3), (1,3,3,5), (1,4,3,3), (2,3,3,4), (2,3,4,3), (3,0,6,3), (3,1,3,6), (3,2,3,4), (3,2,4,3), (3,3,1,6), (3,3,2,5), (3,3,5,2), (3,3,6,1), (3,4,2,3), (3,5,3,2), (3,6,0,3), (3,6,3,0), (4,1,3,3), (4,3,1,3), (5,0,3,3), (5,3,3,1), (6,3,0,3), (6,3,3,0)]) (-- 1566
  [(0,4,5,5), (0,5,4,4), (1,4,4,4), (1,5,5,5), (2,4,4,5), (2,5,5,4), (4,0,6,6), (4,1,4,4), (4,2,4,6), (4,4,1,5), (4,4,2,6), (4,6,0,6), (5,0,4,4), (5,1,6,6), (5,2,6,4), (5,5,5,1), (5,5,6,2), (5,6,6,0), (6,4,0,5), (6,5,5,0), (6,6,1,6), (6,6,2,5), (6,6,5,2), (6,6,6,1)]) (-- 1663
  [(0,5,5,2), (1,4,2,5), (2,2,4,4), (4,1,1,6), (5,0,6,1), (6,6,0,0)]) (-- 1664
  [(0,5,5,3), (1,4,3,5), (2,3,4,4), (3,2,4,4), (3,4,2,5), (3,5,5,2), (4,1,3,6), (4,3,1,6), (5,0,6,3), (5,3,6,1), (6,6,0,3), (6,6,3,0)]) (-- 1665
  [(0,5,5,4), (0,5,5,5), (1,4,4,5), (1,4,5,5), (2,4,4,4), (2,5,4,4), (4,1,4,6), (4,1,6,6), (4,2,4,4), (4,4,1,6), (4,4,2,5), (4,6,1,6), (5,0,6,4), (5,0,6,6), (5,2,4,4), (5,5,5,2), (5,5,6,1), (5,6,6,1), (6,4,2,5), (6,5,5,2), (6,6,0,5), (6,6,0,6), (6,6,5,0), (6,6,6,0)]) (-- 5556
  [(4,4,4,4), (4,4,4,5), (4,4,4,6), (4,6,6,6), (5,5,4,4), (5,5,5,4), (5,5,6,4), (5,6,6,6), (6,4,5,5), (6,5,5,5), (6,6,5,5), (6,6,6,6)]) (-- 5566
  [(4,4,5,5), (4,4,6,6), (4,5,4,4), (4,6,4,6), (5,4,4,4), (5,5,5,5), (5,5,6,6), (5,6,6,4), (6,4,4,5), (6,5,5,4), (6,6,5,6), (6,6,6,5)]) (-- 4444
  [(3,3,3,3)]))
private def witnesses : Fin 18 → List Permutation := (lookup18 ([(0,2,1,3), (0,1,2,3), (1,0,2,3), (1,3,2,0), (0,3,1,2), (0,1,3,2), (1,0,3,2), (1,2,3,0), (0,3,2,1), (0,2,3,1), (2,0,3,1), (2,1,3,0)]) ([(0,1,2,3), (0,1,3,2), (0,2,3,1), (1,2,3,0)]) ([(0,1,2,3), (1,0,2,3), (0,2,1,3), (1,3,2,0), (0,3,1,2), (0,1,3,2), (1,0,3,2), (1,2,3,0), (0,3,2,1), (0,2,3,1), (2,0,3,1), (2,1,3,0)]) ([(0,1,2,3), (0,2,1,3), (0,1,3,2), (0,3,1,2), (0,2,3,1), (0,3,2,1), (1,2,0,3), (1,3,0,2), (1,2,3,0), (1,3,2,0), (2,3,0,1), (2,3,1,0)]) ([(0,1,2,3), (1,0,2,3), (1,3,2,0), (2,3,1,0), (0,2,1,3), (2,0,1,3), (0,1,3,2), (1,0,3,2), (1,2,3,0), (0,3,1,2), (3,2,1,0), (3,0,1,2), (0,3,2,1), (0,2,3,1), (2,0,3,1), (2,1,3,0), (3,1,2,0), (3,0,2,1), (2,3,0,1), (1,3,0,2), (1,2,0,3), (3,2,0,1), (2,1,0,3), (3,1,0,2)]) ([(0,1,2,3), (1,0,2,3), (3,1,2,0), (0,2,1,3), (3,2,1,0), (2,0,1,3), (1,0,3,2), (0,1,3,2), (2,1,3,0), (0,3,1,2), (2,3,1,0), (3,0,1,2), (3,0,2,1), (2,0,3,1), (0,2,3,1), (1,2,3,0), (0,3,2,1), (1,3,2,0), (1,3,0,2), (2,3,0,1), (1,2,0,3), (3,2,0,1), (2,1,0,3), (3,1,0,2)]) ([(0,1,2,3), (1,0,2,3), (0,2,1,3), (2,0,1,3), (0,1,3,2), (1,0,3,2), (0,3,1,2), (3,0,1,2), (0,2,3,1), (2,0,3,1), (0,3,2,1), (3,0,2,1), (1,2,3,0), (2,1,3,0), (1,3,2,0), (3,1,2,0), (2,3,1,0), (3,2,1,0), (1,3,0,2), (2,3,0,1), (1,2,0,3), (3,2,0,1), (2,1,0,3), (3,1,0,2)]) ([(0,1,2,3), (1,0,2,3), (0,2,1,3), (2,0,1,3), (0,1,3,2), (1,0,3,2), (0,3,1,2), (3,0,1,2), (0,3,2,1), (0,2,3,1), (2,0,3,1), (3,0,2,1), (1,3,0,2), (1,3,2,0), (2,3,0,1), (2,3,1,0), (1,2,0,3), (1,2,3,0), (3,2,0,1), (3,2,1,0), (2,1,0,3), (3,1,0,2), (2,1,3,0), (3,1,2,0)]) ([(0,1,2,3), (0,2,1,3), (0,1,3,2), (0,3,1,2), (0,2,3,1), (0,3,2,1), (1,2,0,3), (1,3,0,2), (1,2,3,0), (1,3,2,0), (2,3,0,1), (2,3,1,0)]) ([(0,1,2,3), (0,1,3,2), (0,2,3,1), (1,0,2,3), (1,0,3,2), (1,2,3,0), (2,0,1,3), (2,0,3,1), (2,1,3,0), (3,0,1,2), (3,0,2,1), (3,1,2,0)]) ([(0,1,2,3), (0,2,1,3), (0,1,3,2), (0,3,1,2), (0,2,3,1), (0,3,2,1), (1,0,2,3), (1,0,3,2), (1,2,3,0), (1,3,2,0), (2,0,3,1), (2,1,3,0), (3,1,2,0), (3,0,2,1), (2,3,1,0), (3,2,1,0), (2,0,1,3), (3,0,1,2), (1,3,0,2), (2,3,0,1), (1,2,0,3), (3,2,0,1), (2,1,0,3), (3,1,0,2)]) ([(0,1,2,3), (0,2,1,3), (0,3,1,2), (0,1,3,2), (0,3,2,1), (0,2,3,1), (1,0,2,3), (1,3,0,2), (1,3,2,0), (2,3,0,1), (2,3,1,0), (2,0,1,3), (1,2,0,3), (1,0,3,2), (1,2,3,0), (3,2,0,1), (3,2,1,0), (3,0,1,2), (2,1,0,3), (3,1,0,2), (2,0,3,1), (2,1,3,0), (3,1,2,0), (3,0,2,1)]) ([(0,1,2,3), (0,1,3,2), (0,2,3,1), (1,0,3,2), (1,0,2,3), (2,0,1,3)]) ([(0,1,2,3), (0,1,3,2), (0,2,3,1), (1,2,3,0), (2,1,3,0), (3,1,2,0), (1,0,3,2), (2,0,3,1), (1,0,2,3), (3,0,2,1), (2,0,1,3), (3,0,1,2)]) ([(0,1,2,3), (0,2,1,3), (0,1,3,2), (0,3,1,2), (0,2,3,1), (0,3,2,1), (1,0,3,2), (1,3,0,2), (1,2,3,0), (2,0,3,1), (2,1,3,0), (2,3,0,1), (1,0,2,3), (1,2,0,3), (1,3,2,0), (3,1,2,0), (3,0,2,1), (3,2,0,1), (2,3,1,0), (3,2,1,0), (2,0,1,3), (2,1,0,3), (3,0,1,2), (3,1,0,2)]) ([(0,2,1,3), (0,1,2,3), (1,0,2,3), (1,3,2,0), (0,3,1,2), (0,1,3,2), (1,0,3,2), (1,2,3,0), (0,3,2,1), (0,2,3,1), (2,0,3,1), (2,1,3,0)]) ([(0,1,2,3), (1,0,2,3), (0,2,1,3), (1,3,2,0), (0,3,1,2), (0,1,3,2), (1,0,3,2), (1,2,3,0), (0,3,2,1), (0,2,3,1), (2,0,3,1), (2,1,3,0)]) ([(0,1,2,3)]))
private def witness (r : Fin 18) (w : Word) : Permutation := ((witnesses r)[(members r).idxOf w]?).getD (0,1,2,3)
private theorem images_sound : ∀ r : Fin 18,
    permutations.all (fun p ↦ (members r).contains (actWord p (representative r))) = true := by
  finite_decide
private theorem images_complete : ∀ r : Fin 18,
    (members r).all (fun w ↦ decide (witness r w ∈ permutations ∧
      actWord (witness r w) (representative r) = w)) = true := by finite_decide
/-- Every listed row is exactly one full cube orbit. Reflections add no words. -/
theorem orbit_members (r : Fin 18) (w : Word) :
    w ∈ members r ↔ ∃ p ∈ permutations, actWord p (representative r) = w := by
  constructor
  · intro h
    have hc := of_decide_eq_true (List.all_eq_true.mp (images_complete r) w h)
    exact ⟨witness r w, hc⟩
  · rintro ⟨p,hp,rfl⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (images_sound r) p hp)
private def tagTable : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 18 := (lookup7 ((lookup7 ((lookup7 ((lookup7 (0) (0) (0) (1) (17) (17) (17))) ((lookup7 (17) (2) (17) (17) (17) (17) (17))) ((lookup7 (17) (17) (2) (17) (17) (17) (17))) ((lookup7 (17) (17) (17) (3) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (4) (5) (6) (17) (7) (17))) ((lookup7 (17) (5) (4) (6) (17) (17) (7))))) ((lookup7 ((lookup7 (2) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (8) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (17) (17) (2) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (0) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (4) (17) (17) (17) (17))) ((lookup7 (17) (17) (5) (17) (17) (17) (17))) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (17) (17) (17) (3) (17) (17) (17))) ((lookup7 (17) (17) (17) (8) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (9) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (10) (17) (17) (17))) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (4) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (11) (17))) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (4) (17) (5) (6) (7) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (5) (17) (17) (17) (17))) ((lookup7 (17) (17) (17) (10) (17) (17) (17))) ((lookup7 (17) (17) (17) (17) (11) (17) (17))) ((lookup7 (17) (17) (12) (13) (14) (14) (17))) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (5) (17) (4) (6) (17) (17) (7))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))))) ((lookup7 ((lookup7 ((lookup7 (2) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (8) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (0) (17) (17) (17) (17) (17) (17))) ((lookup7 (0) (2) (17) (17) (17) (4) (5))) ((lookup7 (0) (17) (2) (17) (17) (5) (4))) ((lookup7 (1) (17) (17) (3) (17) (6) (6))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (7) (17))) ((lookup7 (17) (17) (17) (17) (17) (17) (7))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (2) (17) (0) (17) (4) (5) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (3) (8) (17) (9) (17) (10) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (4) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (5) (17) (5) (17) (17) (12) (17))) ((lookup7 (6) (17) (17) (10) (17) (13) (17))) ((lookup7 (7) (17) (17) (17) (11) (14) (17))) ((lookup7 (17) (17) (17) (17) (17) (14) (17))) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (4) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (11) (17))) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (5) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (4) (17) (17) (17) (17) (17) (17))) ((lookup7 (6) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (7) (17) (17) (17) (17) (17) (17))))))) ((lookup7 ((lookup7 ((lookup7 (17) (2) (17) (17) (17) (17) (17))) ((lookup7 (17) (0) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (4) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (5) (17) (17) (17) (17) (17))))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (2) (0) (17) (17) (4) (17) (5))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (0) (2) (17) (5) (17) (4))) ((lookup7 (17) (2) (0) (17) (5) (4) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (5) (5) (17) (12) (17) (17))) ((lookup7 (17) (17) (4) (17) (17) (17) (17))) ((lookup7 (17) (4) (17) (17) (17) (17) (17))))) ((lookup7 ((lookup7 (17) (17) (17) (8) (17) (17) (17))) ((lookup7 (17) (1) (17) (3) (6) (17) (6))) ((fun _ ↦ 17)) ((lookup7 (8) (3) (17) (9) (10) (17) (17))) ((lookup7 (17) (6) (17) (10) (13) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (6) (17) (17) (17) (17) (17))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (7) (17) (17) (14) (11) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (7) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (14) (17) (17))) ((lookup7 (17) (17) (17) (17) (11) (17) (17))) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (17) (7))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (7) (17) (17) (17) (17) (17))))))) ((lookup7 ((lookup7 ((lookup7 (17) (17) (17) (3) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (8) (17) (17) (17))) ((lookup7 (17) (17) (17) (9) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (10) (17) (17) (17))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (3) (17) (8) (9) (17) (17) (10))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (17) (17) (17) (8) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (1) (3) (6) (6) (17))) ((lookup7 (8) (17) (3) (9) (10) (17) (17))) ((lookup7 (17) (17) (6) (10) (13) (17) (17))) ((lookup7 (17) (17) (6) (17) (17) (17) (17))) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (17) (17) (17) (9) (17) (17) (17))) ((lookup7 (17) (3) (8) (9) (17) (17) (10))) ((lookup7 (17) (8) (3) (9) (17) (10) (17))) ((lookup7 (9) (9) (9) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (10) (17) (17) (17) (17))) ((lookup7 (17) (10) (17) (17) (17) (17) (17))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (6) (10) (17) (13) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (6) (17) (17) (17) (17))) ((lookup7 (17) (17) (10) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (13) (17) (17) (17) (17))) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (17) (17) (17) (10) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (10) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))))) ((lookup7 ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (4) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (17) (11))))) ((lookup7 ((lookup7 (4) (17) (17) (17) (17) (17) (17))) ((lookup7 (5) (5) (17) (17) (17) (17) (12))) ((fun _ ↦ 17)) ((lookup7 (6) (17) (17) (10) (17) (17) (13))) ((lookup7 (7) (17) (17) (17) (11) (17) (14))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (17) (14))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (7) (17) (14) (17) (11))) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (6) (17) (10) (17) (17) (13))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (7) (17) (17) (17) (11) (14))) ((lookup7 (17) (17) (7) (17) (17) (14) (11))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (15) (15) (15))) ((lookup7 (17) (17) (17) (17) (17) (16) (17))) ((lookup7 (17) (17) (17) (17) (17) (17) (16))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (16) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (17) (17) (17) (17) (17) (17) (11))) ((lookup7 (17) (17) (17) (17) (17) (17) (14))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (17) (16))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (17) (15))))))) ((lookup7 ((lookup7 ((lookup7 (4) (5) (17) (6) (7) (17) (17))) ((lookup7 (17) (5) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (10) (17) (17) (17))) ((lookup7 (17) (17) (17) (17) (11) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (12) (17) (13) (14) (17) (14))))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (4) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (17) (11))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (7) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (14) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (11) (17) (17))))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (6) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (10) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (13) (17) (17) (17) (17) (17))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (16) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((lookup7 (17) (7) (17) (17) (17) (17) (17))) ((lookup7 (17) (17) (7) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (15) (17) (17))) ((lookup7 (17) (11) (14) (17) (15) (16) (17))) ((lookup7 (17) (14) (11) (17) (15) (17) (16))))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (11) (14) (17) (17) (16) (17) (15))))))) ((lookup7 ((lookup7 ((lookup7 (5) (4) (17) (6) (17) (7) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (5) (17) (17) (17) (17) (17) (17))) ((lookup7 (4) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (6) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (7) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (7) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (17) (17) (7) (17) (17) (17) (17))) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (17) (17) (17) (10) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (10) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (17) (17) (17) (17) (17) (11) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (14) (17))) ((fun _ ↦ 17)) ((lookup7 (17) (17) (17) (17) (17) (16) (17))) ((lookup7 (17) (17) (17) (17) (17) (15) (17))) ((fun _ ↦ 17)))) ((lookup7 ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((fun _ ↦ 17)) ((lookup7 (11) (17) (14) (17) (16) (15) (17))) ((fun _ ↦ 17)))) ((lookup7 ((lookup7 (12) (17) (17) (13) (17) (14) (14))) ((lookup7 (17) (17) (17) (17) (17) (17) (11))) ((lookup7 (17) (17) (17) (17) (17) (11) (17))) ((lookup7 (13) (17) (17) (17) (17) (17) (17))) ((fun _ ↦ 17)) ((lookup7 (14) (17) (11) (17) (17) (15) (16))) ((lookup7 (14) (11) (17) (17) (17) (16) (15))))))))
private def rowTag (w : Word) : Fin 18 := tagTable w.1 w.2.1 w.2.2.1 w.2.2.2
private theorem rowTag_spec : ∀ r : Fin 18,
    (members r).all (fun w ↦ decide (rowTag w = r)) = true := by finite_decide
private theorem member_tag (r : Fin 18) (w : Word) (hw : w ∈ members r) : rowTag w = r :=
  of_decide_eq_true (List.all_eq_true.mp (rowTag_spec r) w hw)
private theorem rows_disjoint {r s : Fin 18} (hrs : r ≠ s) :
    List.Disjoint (members r) (members s) := by
  intro w hr hs
  exact hrs ((member_tag r w hr).symm.trans (member_tag s w hs))
/-- Each orbit row lists its elements exactly once. -/
theorem members_nodup (r : Fin 18) : (members r).Nodup := by
  have h : ∀ r : Fin 18, (members r).Nodup := by finite_decide
  exact h r
private theorem members_admissible : ∀ r : Fin 18,
    (members r).all (fun w ↦ decide (Admissible w)) = true := by finite_decide
private def coverRow (a : Fin 7) : Bool :=
  forceNat (maskTable 0 a) fun m0 ↦ seven.all fun b ↦
  forceNat (maskTable 1 b) fun m1 ↦ seven.all fun c ↦
  forceNat (maskTable 2 c) fun m2 ↦
  let pre := [m0,m0+8,m1,m1+4,m2,m2+2]
  forceNat (distinctCount pre) fun n ↦ seven.all fun d ↦
  forceNat (maskTable 3 d) fun m3 ↦
    if completePrefix pre n m3 then (members (rowTag (a,b,c,d))).contains (a,b,c,d) else true
private theorem coverRow_spec (a : Fin 7) : coverRow a =
    seven.all (fun b ↦ seven.all (fun c ↦ seven.all (fun d ↦
      if decide (Admissible (a,b,c,d)) then
        (members (rowTag (a,b,c,d))).contains (a,b,c,d) else true))) := by
  unfold coverRow; rw [forceNat_eq]; congr 1; funext b
  rw [forceNat_eq]; congr 1; funext c
  rw [forceNat_eq]; dsimp only; rw [forceNat_eq]; congr 1; funext d
  rw [forceNat_eq]
  have h := completePrefix_spec (prefixVertices a b c)
    (distinctCount (prefixVertices a b c)) (maskTable 3 d) rfl (prefix_bounds a b c)
  simp only [Admissible, endpoints, forceNat_eq, mask, entry, lookup4, decide_eq_true_eq]
  change (if completePrefix (prefixVertices a b c)
      (distinctCount (prefixVertices a b c)) (maskTable 3 d) then _ else true) =
    if distinctCount (prefixVertices a b c ++ [maskTable 3 d,maskTable 3 d+1]) = 5 then _ else true
  simp only [h]
private theorem covers_admissible : forallWords (fun w ↦
    if decide (Admissible w) then (members (rowTag w)).contains w else true) = true := by
  have h : ∀ a : Fin 7, coverRow a = true := by finite_decide
  unfold forallWords
  simp_rw [← coverRow_spec]
  exact List.all_eq_true.mpr fun a _ ↦ h a
/-- Exhaustive coverage is certified directly, without a proof-bearing word universe. -/
theorem classification (w : Word) :
    Admissible w ↔ ∃ r : Fin 18, w ∈ members r := by
  constructor
  · intro hw
    have hc := (forallWords_spec _).1 covers_admissible w
    simp only [hw, decide_true, ite_true] at hc
    exact ⟨rowTag w, List.contains_iff_mem.mp hc⟩
  · rintro ⟨r,hr⟩
    exact of_decide_eq_true (List.all_eq_true.mp (members_admissible r) w hr)
/-- Each admissible word belongs to exactly one of the eighteen full orbits. -/
theorem classification_unique (w : Word) : Admissible w ↔ ∃! r : Fin 18, w ∈ members r := by
  constructor
  · intro hw
    obtain ⟨r,hr⟩ := (classification w).1 hw
    refine ⟨r,hr,fun s hs ↦ ?_⟩
    exact (member_tag s w hs).symm.trans (member_tag r w hr)
  · rintro ⟨r,hr,_⟩
    exact (classification w).2 ⟨r,hr⟩
/-- The 18 representatives belong to different full cube orbits. -/
theorem distinct_orbits (r s : Fin 18) :
    representative s ∈ members r ↔ r = s := by
  have h : ∀ r s : Fin 18, representative s ∈ members r ↔ r = s := by finite_decide
  exact h r s
/-- Full and mixed orbit sizes in the report's order; the last row is `4444`. -/
theorem orbit_sizes :
    List.ofFn (fun r : Fin 18 ↦ (members r).length) =
      [12,4,12,12,24,24,24,24,12,12,24,24,6,12,24,12,12,1] ∧
    List.ofFn (fun r : Fin 18 ↦
      ((members r).filter (fun w ↦ decide (¬ Constant w))).length) =
      [10,4,11,12,24,24,24,24,12,12,24,24,6,12,24,10,11,0] := by
  finite_decide
/-- Exactly 17 full orbits meet the mixed set; the eighteenth is the singleton. -/
theorem mixed_orbits :
    ∀ r : Fin 18, (∃ w ∈ members r, ¬ Constant w) ↔ r ≠ 17 := by
  have h : ∀ r : Fin 18,
      (members r).any (fun w ↦ decide (¬ Constant w)) = true ↔ r ≠ 17 := by finite_decide
  intro r
  simpa only [List.any_eq_true, decide_eq_true_eq] using h r
/-- Bit masks of the eleven independent star vertices in `Initial` order. -/
def star : Fin 11 → ℕ := (lookup11 (0) (1) (2) (4) (8) (3) (5) (9) (6) (10) (12))
def onUpper (i : Fin 4) (v : ℕ) : Bool := v.testBit (3 - i.val)
/-- Exponents in the four lower solves. -/
def lowerExponent (w : Word) (i : Fin 4) (r : Fin 11) : ℤ :=
  if onUpper i (star r) then 0 else -exponent w i (star r)
/-- Exponents of lower outputs in an upper solve. -/
def weight (w : Word) (i j : Fin 4) : ℤ :=
  if i = j then 0 else -exponent w i (15 - direction j)
/-- Direct contribution of initial vertices to an upper solve. -/
def directExponent (w : Word) (i : Fin 4) (r : Fin 11) : ℤ :=
  if onUpper i (star r) then -exponent w i (star r) else 0
/-- Free-coordinate exponents after substituting all four lower solves. -/
def upperExponent (w : Word) (i : Fin 4) (r : Fin 11) : ℤ := directExponent w i r + ∑ j : Fin 4, lowerExponent w j r * weight w i j
private def lowerTable : Fin 4 → Fin 7 → Fin 11 → ℤ := (lookup4 ((lookup7 ((lookup11 (-1) (-1) (1) (1) (0) (1) (1) (0) (-1) (0) (0))) ((lookup11 (-1) (1) (-1) (1) (0) (1) (-1) (0) (1) (0) (0))) ((lookup11 (-1) (1) (1) (-1) (0) (-1) (1) (0) (1) (0) (0))) ((lookup11 (1) (-1) (-1) (-1) (0) (1) (1) (0) (1) (0) (0))) ((lookup11 (1) (-1) (1) (1) (0) (-1) (-1) (0) (1) (0) (0))) ((lookup11 (1) (1) (-1) (1) (0) (-1) (1) (0) (-1) (0) (0))) ((lookup11 (1) (1) (1) (-1) (0) (1) (-1) (0) (-1) (0) (0))))) ((lookup7 ((lookup11 (-1) (-1) (1) (0) (1) (1) (0) (1) (0) (-1) (0))) ((lookup11 (-1) (1) (-1) (0) (1) (1) (0) (-1) (0) (1) (0))) ((lookup11 (-1) (1) (1) (0) (-1) (-1) (0) (1) (0) (1) (0))) ((lookup11 (1) (-1) (-1) (0) (-1) (1) (0) (1) (0) (1) (0))) ((lookup11 (1) (-1) (1) (0) (1) (-1) (0) (-1) (0) (1) (0))) ((lookup11 (1) (1) (-1) (0) (1) (-1) (0) (1) (0) (-1) (0))) ((lookup11 (1) (1) (1) (0) (-1) (1) (0) (-1) (0) (-1) (0))))) ((lookup7 ((lookup11 (-1) (-1) (0) (1) (1) (0) (1) (1) (0) (0) (-1))) ((lookup11 (-1) (1) (0) (-1) (1) (0) (1) (-1) (0) (0) (1))) ((lookup11 (-1) (1) (0) (1) (-1) (0) (-1) (1) (0) (0) (1))) ((lookup11 (1) (-1) (0) (-1) (-1) (0) (1) (1) (0) (0) (1))) ((lookup11 (1) (-1) (0) (1) (1) (0) (-1) (-1) (0) (0) (1))) ((lookup11 (1) (1) (0) (-1) (1) (0) (-1) (1) (0) (0) (-1))) ((lookup11 (1) (1) (0) (1) (-1) (0) (1) (-1) (0) (0) (-1))))) ((lookup7 ((lookup11 (-1) (0) (-1) (1) (1) (0) (0) (0) (1) (1) (-1))) ((lookup11 (-1) (0) (1) (-1) (1) (0) (0) (0) (1) (-1) (1))) ((lookup11 (-1) (0) (1) (1) (-1) (0) (0) (0) (-1) (1) (1))) ((lookup11 (1) (0) (-1) (-1) (-1) (0) (0) (0) (1) (1) (1))) ((lookup11 (1) (0) (-1) (1) (1) (0) (0) (0) (-1) (-1) (1))) ((lookup11 (1) (0) (1) (-1) (1) (0) (0) (0) (-1) (1) (-1))) ((lookup11 (1) (0) (1) (1) (-1) (0) (0) (0) (1) (-1) (-1))))))
private def directTable : Fin 4 → Fin 7 → Fin 11 → ℤ := (lookup4 ((lookup7 ((lookup11 (0) (0) (0) (0) (-1) (0) (0) (-1) (0) (1) (1))) ((lookup11 (0) (0) (0) (0) (-1) (0) (0) (1) (0) (-1) (1))) ((lookup11 (0) (0) (0) (0) (-1) (0) (0) (1) (0) (1) (-1))) ((lookup11 (0) (0) (0) (0) (1) (0) (0) (-1) (0) (-1) (-1))) ((lookup11 (0) (0) (0) (0) (1) (0) (0) (-1) (0) (1) (1))) ((lookup11 (0) (0) (0) (0) (1) (0) (0) (1) (0) (-1) (1))) ((lookup11 (0) (0) (0) (0) (1) (0) (0) (1) (0) (1) (-1))))) ((lookup7 ((lookup11 (0) (0) (0) (-1) (0) (0) (-1) (0) (1) (0) (1))) ((lookup11 (0) (0) (0) (-1) (0) (0) (1) (0) (-1) (0) (1))) ((lookup11 (0) (0) (0) (-1) (0) (0) (1) (0) (1) (0) (-1))) ((lookup11 (0) (0) (0) (1) (0) (0) (-1) (0) (-1) (0) (-1))) ((lookup11 (0) (0) (0) (1) (0) (0) (-1) (0) (1) (0) (1))) ((lookup11 (0) (0) (0) (1) (0) (0) (1) (0) (-1) (0) (1))) ((lookup11 (0) (0) (0) (1) (0) (0) (1) (0) (1) (0) (-1))))) ((lookup7 ((lookup11 (0) (0) (-1) (0) (0) (-1) (0) (0) (1) (1) (0))) ((lookup11 (0) (0) (-1) (0) (0) (1) (0) (0) (-1) (1) (0))) ((lookup11 (0) (0) (-1) (0) (0) (1) (0) (0) (1) (-1) (0))) ((lookup11 (0) (0) (1) (0) (0) (-1) (0) (0) (-1) (-1) (0))) ((lookup11 (0) (0) (1) (0) (0) (-1) (0) (0) (1) (1) (0))) ((lookup11 (0) (0) (1) (0) (0) (1) (0) (0) (-1) (1) (0))) ((lookup11 (0) (0) (1) (0) (0) (1) (0) (0) (1) (-1) (0))))) ((lookup7 ((lookup11 (0) (-1) (0) (0) (0) (-1) (1) (1) (0) (0) (0))) ((lookup11 (0) (-1) (0) (0) (0) (1) (-1) (1) (0) (0) (0))) ((lookup11 (0) (-1) (0) (0) (0) (1) (1) (-1) (0) (0) (0))) ((lookup11 (0) (1) (0) (0) (0) (-1) (-1) (-1) (0) (0) (0))) ((lookup11 (0) (1) (0) (0) (0) (-1) (1) (1) (0) (0) (0))) ((lookup11 (0) (1) (0) (0) (0) (1) (-1) (1) (0) (0) (0))) ((lookup11 (0) (1) (0) (0) (0) (1) (1) (-1) (0) (0) (0))))))
private def weightTable : Fin 4 → Fin 7 → Fin 4 → ℤ := (lookup4 ((lookup7 ((lookup4 (0) (1) (1) (-1))) ((lookup4 (0) (1) (-1) (1))) ((lookup4 (0) (-1) (1) (1))) ((lookup4 (0) (1) (1) (1))) ((lookup4 (0) (-1) (-1) (1))) ((lookup4 (0) (-1) (1) (-1))) ((lookup4 (0) (1) (-1) (-1))))) ((lookup7 ((lookup4 (1) (0) (1) (-1))) ((lookup4 (1) (0) (-1) (1))) ((lookup4 (-1) (0) (1) (1))) ((lookup4 (1) (0) (1) (1))) ((lookup4 (-1) (0) (-1) (1))) ((lookup4 (-1) (0) (1) (-1))) ((lookup4 (1) (0) (-1) (-1))))) ((lookup7 ((lookup4 (1) (1) (0) (-1))) ((lookup4 (1) (-1) (0) (1))) ((lookup4 (-1) (1) (0) (1))) ((lookup4 (1) (1) (0) (1))) ((lookup4 (-1) (-1) (0) (1))) ((lookup4 (-1) (1) (0) (-1))) ((lookup4 (1) (-1) (0) (-1))))) ((lookup7 ((lookup4 (1) (1) (-1) (0))) ((lookup4 (1) (-1) (1) (0))) ((lookup4 (-1) (1) (1) (0))) ((lookup4 (1) (1) (1) (0))) ((lookup4 (-1) (-1) (1) (0))) ((lookup4 (-1) (1) (-1) (0))) ((lookup4 (1) (-1) (-1) (0))))))
private def fastUpper (w : Word) (i : Fin 4) (r : Fin 11) : ℤ := directTable i (entry w i) r +
  lowerTable 0 (entry w 0) r * weightTable i (entry w i) 0 +
  lowerTable 1 (entry w 1) r * weightTable i (entry w i) 1 +
  lowerTable 2 (entry w 2) r * weightTable i (entry w i) 2 +
  lowerTable 3 (entry w 3) r * weightTable i (entry w i) 3
private theorem lookup_correct :
    (∀ i : Fin 4, ∀ k : Fin 7, ∀ r : Fin 11,
      lowerTable i k r = if onUpper i (star r) then 0 else
        -(if intersectionSize (maskTable i k) (star r) % 2 = 0 then 1 else -1 : ℤ)) ∧
    (∀ i : Fin 4, ∀ k : Fin 7, ∀ r : Fin 11,
      directTable i k r = if onUpper i (star r) then
        -(if intersectionSize (maskTable i k) (star r) % 2 = 0 then 1 else -1 : ℤ) else 0) ∧
    (∀ i : Fin 4, ∀ k : Fin 7, ∀ j : Fin 4,
      weightTable i k j = if i = j then 0 else
        -(if intersectionSize (maskTable i k) (15 - direction j) % 2 = 0 then 1 else -1 : ℤ)) := by
  finite_decide
private theorem fastUpper_eq (w : Word) (i : Fin 4) (r : Fin 11) :
    fastUpper w i r = upperExponent w i r := by
  simp only [fastUpper, upperExponent, Fin.sum_univ_four, lookup_correct.1,
    lookup_correct.2.1, lookup_correct.2.2, lowerExponent, directExponent,
    weight, exponent, mask, add_assoc]
  rfl
/-- Balanced base-16 encoding of a bounded integral exponent vector. -/
private def encode : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + 16 * encode (fun r : Fin n ↦ f r.succ)
private theorem encode_add {n : ℕ} (f g : Fin n → ℤ) :
    encode (fun r ↦ f r + g r) = encode f + encode g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f 0 + g 0 + 16 * encode (fun r : Fin n ↦ f r.succ + g r.succ) =
      (f 0 + 16 * encode (fun r : Fin n ↦ f r.succ)) +
      (g 0 + 16 * encode (fun r : Fin n ↦ g r.succ))
    rw [ih]
    ring
private theorem encode_mul {n : ℕ} (f : Fin n → ℤ) (a : ℤ) :
    encode (fun r ↦ f r * a) = encode f * a := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    change f 0 * a + 16 * encode (fun r : Fin n ↦ f r.succ * a) =
      (f 0 + 16 * encode (fun r : Fin n ↦ f r.succ)) * a
    rw [ih]
    ring
private theorem encode_injective {n : ℕ} (f g : Fin n → ℤ)
    (hf : ∀ r, -7 ≤ f r ∧ f r ≤ 7) (hg : ∀ r, -7 ≤ g r ∧ g r ≤ 7)
    (h : encode f = encode g) : f = g := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    change f 0 + 16 * encode (fun r : Fin n ↦ f r.succ) =
      g 0 + 16 * encode (fun r : Fin n ↦ g r.succ) at h
    have hf0 := hf 0
    have hg0 := hg 0
    have h0 : f 0 = g 0 := by omega
    have ht : encode (fun r : Fin n ↦ f r.succ) = encode (fun r : Fin n ↦ g r.succ) := by omega
    have he := ih (fun r ↦ f r.succ) (fun r ↦ g r.succ)
      (fun r ↦ hf r.succ) (fun r ↦ hg r.succ) ht
    funext r
    exact Fin.cases h0 (fun j ↦ congrFun he j) r
private theorem fastUpper_bound (w : Word) (i : Fin 4) (r : Fin 11) :
    -7 ≤ fastUpper w i r ∧ fastUpper w i r ≤ 7 := by
  have hl : ∀ i : Fin 4, ∀ k : Fin 7, ∀ r : Fin 11,
      -1 ≤ lowerTable i k r ∧ lowerTable i k r ≤ 1 := by finite_decide
  have hd : ∀ i : Fin 4, ∀ k : Fin 7, ∀ r : Fin 11,
      -1 ≤ directTable i k r ∧ directTable i k r ≤ 1 := by finite_decide
  have hw : ∀ i : Fin 4, ∀ k : Fin 7, ∀ j : Fin 4,
      weightTable i k j = -1 ∨ weightTable i k j = 0 ∨ weightTable i k j = 1 := by finite_decide
  have hp (j : Fin 4) : -1 ≤ lowerTable j (entry w j) r * weightTable i (entry w i) j ∧
      lowerTable j (entry w j) r * weightTable i (entry w i) j ≤ 1 := by
    have hj := hl j (entry w j) r
    rcases hw i (entry w i) j with h | h | h <;> rw [h] <;> omega
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have hdir := hd i (entry w i) r
  dsimp [fastUpper]
  omega
private def lowerCode : Fin 4 → Fin 7 → ℤ := (lookup4 ((lookup7 (-4277137169) (4279242511) (4310692111) (4312788721) (4277145841) (-4279234799) (-4310699759))) ((lookup7 (-68449926929) (68452155151) (68986798351) (68988894961) (68450058481) (-68452024559) (-68986928879))) ((lookup7 (-1099226345489) (1099260030991) (1099763224591) (1099796770801) (1099226484721) (-1099259908079) (-1099763347439))) ((lookup7 (-1026497114369) (1035087180031) (1163936076031) (1172526001921) (1026497253121) (-1035087056639) (-1163936198399))))
private def directCode : Fin 4 → Fin 7 → ℤ := (lookup4 ((lookup7 (1167962603520) (1031060520960) (-1030523781120) (-1168499474432) (1167962734592) (1031060652032) (-1030523650048))) ((lookup7 (1103789813760) (1095233433600) (-1095199887360) (-1103823368192) (1103789821952) (1095233441792) (-1095199879168))) ((lookup7 (73013395200) (64425557760) (-64423461120) (-73015492352) (73013395712) (64425558272) (-64423460608))) ((lookup7 (284164080) (252706800) (-250609680) (-286261232) (284164112) (252706832) (-250609648))))
private theorem codes_correct :
    (∀ i : Fin 4, ∀ k : Fin 7, lowerCode i k = encode (lowerTable i k)) ∧
    (∀ i : Fin 4, ∀ k : Fin 7, directCode i k = encode (directTable i k)) := by finite_decide
private def rowCode (w : Word) (i : Fin 4) : ℤ := directCode i (entry w i) + lowerCode 0 (entry w 0) * weightTable i (entry w i) 0 +
    lowerCode 1 (entry w 1) * weightTable i (entry w i) 1 +
    lowerCode 2 (entry w 2) * weightTable i (entry w i) 2 +
    lowerCode 3 (entry w 3) * weightTable i (entry w i) 3
private theorem rowCode_eq (w : Word) (i : Fin 4) : rowCode w i = encode (fastUpper w i) := by
  change rowCode w i = encode (fun r ↦ directTable i (entry w i) r +
    lowerTable 0 (entry w 0) r * weightTable i (entry w i) 0 +
    lowerTable 1 (entry w 1) r * weightTable i (entry w i) 1 +
    lowerTable 2 (entry w 2) r * weightTable i (entry w i) 2 +
    lowerTable 3 (entry w 3) r * weightTable i (entry w i) 3)
  simp only [rowCode, codes_correct.1, codes_correct.2, encode_add, encode_mul]
private theorem rowCode_iff (w : Word) (i : Fin 4) :
    rowCode w i = rowCode w 0 ↔ ∀ r, fastUpper w i r = fastUpper w 0 r := by
  rw [rowCode_eq, rowCode_eq]
  constructor
  · intro h
    exact congrFun (encode_injective _ _ (fastUpper_bound w i) (fastUpper_bound w 0) h)
  · intro h
    exact congrArg encode (funext h)
private def forceInt {α : Sort*} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | .ofNat n => forceNat n fun n ↦ f (.ofNat n)
  | .negSucc n => forceNat n fun n ↦ f (.negSucc n)
@[simp] private theorem forceInt_eq {α : Sort*} (z : ℤ) (f : ℤ → α) : forceInt z f = f z := by
  cases z <;> simp [forceInt]
private def codeEqual (w : Word) : Bool := forceInt (rowCode w 0) fun a ↦ forceInt (rowCode w 1) fun b ↦
  forceInt (rowCode w 2) fun c ↦ forceInt (rowCode w 3) fun d ↦
    decide (a = b) && decide (a = c) && decide (a = d)
private theorem equalFour {α : Sort*} (f : Fin 4 → α) :
    (∀ i, f i = f 0) ↔ f 1 = f 0 ∧ f 2 = f 0 ∧ f 3 = f 0 := by
  constructor
  · intro h; exact ⟨h 1,h 2,h 3⟩
  · rintro ⟨h1,h2,h3⟩ i
    fin_cases i <;> first | rfl | exact h1 | exact h2 | exact h3
private theorem codeEqual_iff (w : Word) :
    codeEqual w = true ↔ ∀ i : Fin 4, rowCode w i = rowCode w 0 := by
  rw [equalFour]
  simp only [codeEqual, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(by tauto : rowCode w 0 = rowCode w 1).symm,
      (by tauto : rowCode w 0 = rowCode w 2).symm, (by tauto : rowCode w 0 = rowCode w 3).symm⟩
  · rintro ⟨h1,h2,h3⟩
    have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
    tauto
private theorem rows_equal_codes : ∀ r : Fin 18,
    (members r).all codeEqual = true := by finite_decide
/-- On an admissible support, all eleven free Laurent exponents agree. -/
theorem admissible_equal_exponents (w : Word) (hw : Admissible w)
    (i : Fin 4) (q : Fin 11) : upperExponent w i q = upperExponent w 0 q := by
  obtain ⟨r,hr⟩ := (classification w).1 hw
  have hc := List.all_eq_true.mp (rows_equal_codes r) w hr
  have he := (rowCode_iff w i).1 ((codeEqual_iff w).1 hc i)
  simpa only [fastUpper_eq] using he q
section Torus
variable {G : Type*} [CommGroup G]
/-- Evaluation of an integral Laurent exponent vector on the nonzero torus. -/
def monomial (a : Fin 11 → ℤ) (x : Fin 11 → G) : G := ∏ r, x r ^ a r
private theorem monomial_add (a b : Fin 11 → ℤ) (x : Fin 11 → G) :
    monomial (fun r ↦ a r + b r) x = monomial a x * monomial b x := by
  simp only [monomial, zpow_add, Finset.prod_mul_distrib]
private theorem monomial_mul (a : Fin 11 → ℤ) (n : ℤ) (x : Fin 11 → G) :
    monomial (fun r ↦ a r * n) x = monomial a x ^ n := by
  simp only [monomial, zpow_mul, Finset.prod_zpow]
private theorem monomial_sum (a : Fin 4 → Fin 11 → ℤ) (x : Fin 11 → G) :
    monomial (fun r ↦ ∑ j, a j r) x = ∏ j, monomial (a j) x := by
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, monomial_add]
/-- The lower Laurent solves, retaining each independent lower parameter. -/
def lowerValue (w : Word) (κL : Fin 4 → G) (x : Fin 11 → G) (j : Fin 4) : G := κL j * monomial (lowerExponent w j) x
/-- The upper Laurent solve, with the three lower outputs substituted. -/
def upperValue (w : Word) (κL κU : Fin 4 → G) (x : Fin 11 → G) (i : Fin 4) : G := κU i * monomial (directExponent w i) x * ∏ j, lowerValue w κL x j ^ weight w i j
/-- The closed general-parameter cocycle `κU_i ∏_{j ≠ i} κL_j^(-e_i(v_j))`. -/
def cocycle (w : Word) (κL κU : Fin 4 → G) (i : Fin 4) : G := κU i * ∏ j, κL j ^ weight w i j
/-- Closed solution formula before imposing the tree condition. -/
theorem upperValue_formula (w : Word) (κL κU : Fin 4 → G) (x : Fin 11 → G) (i : Fin 4) :
    upperValue w κL κU x i = cocycle w κL κU i * monomial (upperExponent w i) x := by
  change upperValue w κL κU x i = cocycle w κL κU i *
    monomial (fun r ↦ directExponent w i r + ∑ j, lowerExponent w j r * weight w i j) x
  simp only [upperValue, lowerValue, cocycle, mul_zpow,
    Finset.prod_mul_distrib, monomial_add, monomial_sum, monomial_mul]
  ac_rfl
/-- On every admissible word, consistency on the torus is precisely equality
of the four cocycles. This is pointwise, over every commutative group. -/
theorem consistency_iff_cocycles (w : Word) (hw : Admissible w)
    (κL κU : Fin 4 → G) (x : Fin 11 → G) :
    (∀ i, upperValue w κL κU x i = upperValue w κL κU x 0) ↔
      ∀ i, cocycle w κL κU i = cocycle w κL κU 0 := by
  have he : ∀ i, upperExponent w i = upperExponent w 0 :=
    fun i ↦ funext (admissible_equal_exponents w hw i)
  simp only [upperValue_formula, he, mul_right_cancel_iff]
end Torus
section SquareLaws
variable {G : Type*} [CommGroup G]
/-- Squared parameters are retained as group elements: no square roots are taken. -/
def squaredParameters (κ : Fin 4 → G) (j : Fin 4) : G := κ j ^ 2
/-- The positive-sign parameters which divide the common product in `K_i`. -/
def squareProduct (w : Word) (u : Fin 4 → G) (i : Fin 4) : G :=
  ∏ j, if i ≠ j ∧ exponent w i (15 - direction j) = 1 then u j else 1
theorem cocycle_square_formula (w : Word) (κ : Fin 4 → G) (i : Fin 4) :
    cocycle w κ κ i = (∏ j, κ j) / squareProduct w (squaredParameters κ) i := by
  calc
    _ = ∏ j : Fin 4, (if j = i then κ j else 1) * κ j ^ weight w i j := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rfl
    _ = ∏ j : Fin 4, κ j /
        (if i ≠ j ∧ exponent w i (15 - direction j) = 1 then κ j ^ 2 else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp [weight]
      · simp only [weight, ite_eq_right hij, exponent]
        by_cases h : intersectionSize (mask w i) (15 - direction j) % 2 = 0 <;>
          simp [h, hij, Ne.symm hij, pow_two, div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
    _ = _ := by rw [Finset.prod_div_distrib]; rfl
theorem cocycles_iff_squareProducts (w : Word) (κ : Fin 4 → G) :
    (∀ i, cocycle w κ κ i = cocycle w κ κ 0) ↔
      ∀ i, squareProduct w (squaredParameters κ) i = squareProduct w (squaredParameters κ) 0 := by
  simp only [cocycle_square_formula, div_right_inj]
/-- Exact laws at the eighteen representatives, in word-position order. -/
def SquareLaw (r : Fin 18) (u : Fin 4 → G) : Prop :=
  match r.val with
  | 0 | 2 => u 1 = u 3
  | 1 | 3 | 9 => u 3 = 1
  | 4 | 14 => u 0 = 1 ∧ u 1 = u 3
  | 5 | 6 | 10 | 12 | 13 => u 0 = 1 ∧ u 3 = 1
  | 7 | 11 => u 0 = 1 ∧ u 2 = u 3
  | 8 => u 2 = 1 ∧ u 3 = 1
  | 15 => u 0 = u 1 ∧ u 0 = u 2
  | 16 => u 0 = u 1 ∧ u 2 = u 3
  | _ => True
private def positiveRow : Fin 18 → Fin 4 → List (Fin 4) := (lookup18 ((lookup4 ([3]) ([3]) ([3]) ([1]))) ((lookup4 ([3]) ([3]) ([3]) ([]))) ((lookup4 ([3]) ([3]) ([1]) ([1]))) ((lookup4 ([3]) ([3]) ([]) ([]))) ((lookup4 ([3]) ([3]) ([0,3]) ([1]))) ((lookup4 ([3]) ([3]) ([0,3]) ([0]))) ((lookup4 ([3]) ([3]) ([0,3]) ([]))) ((lookup4 ([3]) ([3]) ([0,3]) ([0,2]))) ((lookup4 ([3]) ([2]) ([]) ([]))) ((lookup4 ([3]) ([]) ([]) ([]))) ((lookup4 ([3]) ([]) ([0,3]) ([]))) ((lookup4 ([3]) ([0,2]) ([0,3]) ([0,2]))) ((lookup4 ([3]) ([0,3]) ([0,3]) ([0]))) ((lookup4 ([3]) ([0,3]) ([0,3]) ([]))) ((lookup4 ([3]) ([0,3]) ([0,3]) ([0,1]))) ((lookup4 ([1,2]) ([0,2]) ([0,1]) ([0,2]))) ((lookup4 ([1,2]) ([0,2]) ([0,3]) ([0,2]))) ((lookup4 ([]) ([]) ([]) ([]))))
private theorem positiveRow_spec : ∀ r : Fin 18, ∀ i j : Fin 4,
    (i ≠ j ∧ exponent (representative r) i (15 - direction j) = 1) ↔
      j ∈ positiveRow r i := by finite_decide
private theorem squareProduct_rep (r : Fin 18) (u : Fin 4 → G) (i : Fin 4) :
    squareProduct (representative r) u i = ((positiveRow r i).map u).prod := by
  have hn : ∀ r : Fin 18, ∀ i : Fin 4, (positiveRow r i).Nodup := by finite_decide
  unfold squareProduct
  simp_rw [positiveRow_spec]
  rw [← Finset.prod_filter]
  have hs : Finset.univ.filter (fun j ↦ j ∈ positiveRow r i) = (positiveRow r i).toFinset := by
    ext j
    simp
  rw [hs, List.prod_toFinset u (hn r i)]
/-- The displayed table gives necessary and sufficient squared-parameter laws. -/
theorem representative_square_laws (r : Fin 18) (u : Fin 4 → G) :
    (∀ i, squareProduct (representative r) u i = squareProduct (representative r) u 0) ↔
      SquareLaw r u := by
  simp only [squareProduct_rep, Fin.forall_fin_succ]
  fin_cases r <;>
    simp -implicitDefEqProofs [positiveRow, SquareLaw, lookup18, lookup4]
  all_goals first
    | solve | intro h; rw [h]; simp [eq_comm]
    | solve | simp only [eq_comm, and_comm, and_left_comm]
    | aesop
/-- The complete opposite-equal consistency table, with `u_i = κ_i²`. -/
theorem representative_consistency_iff (r : Fin 18) (κ : Fin 4 → G) (x : Fin 11 → G) :
    (∀ i, upperValue (representative r) κ κ x i = upperValue (representative r) κ κ x 0) ↔
      SquareLaw r (squaredParameters κ) := by
  have hw : Admissible (representative r) :=
    (classification _).2 ⟨r, (distinct_orbits r r).2 rfl⟩
  rw [consistency_iff_cocycles _ hw, cocycles_iff_squareProducts, representative_square_laws]
end SquareLaws
namespace DualForest
open IntegrableSystems.Classification.O2Face.SignedGraphW8
/-- Walsh vertices as Boolean functions, for the existing rainbow-forest theorem. -/
def bits (m : ℕ) : Vertex 4 := fun d ↦ m.testBit d.val
theorem omitted_bit : ∀ d : Fin 4, ∀ k : Fin 7,
    (maskTable (IntegrableSystems.CubeType.O2Param.oppFace d) k).testBit d.val = false := by
  finite_decide
/-- Four dual edges, each in its own direction. -/
def dualEdges (w : Word) (d : Fin 4) : Edge 4 d := ⟨bits (mask w (IntegrableSystems.CubeType.O2Param.oppFace d)), omitted_bit d _⟩
theorem dual_forest (w : Word) : (rainbowGraph (dualEdges w)).IsAcyclic :=
  rainbowGraph_isAcyclic _
private theorem tip_bits : ∀ d : Fin 4, ∀ k : Fin 7,
    Function.update (bits (maskTable (IntegrableSystems.CubeType.O2Param.oppFace d) k)) d true =
      bits (maskTable (IntegrableSystems.CubeType.O2Param.oppFace d) k + 2 ^ d.val) := by
  finite_decide
private theorem tip_dual (w : Word) (d : Fin 4) :
    tip (dualEdges w d) =
      bits (mask w (IntegrableSystems.CubeType.O2Param.oppFace d) + 2 ^ d.val) :=
  tip_bits d _
private def bitsValue (v : Vertex 4) : ℕ :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
  (if v 2 then 4 else 0) + (if v 3 then 8 else 0)
private theorem bits_value : ∀ a : Fin 16, bitsValue (bits a.val) = a.val := by finite_decide
private theorem bits_injective (a b : Fin 16) : bits a.val = bits b.val ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    rw [← bits_value a, ← bits_value b, h]
  · rintro rfl; rfl
private theorem endpoint_bound (w : Word) {v : ℕ} (hv : v ∈ endpoints w) : v < 16 := by
  have h : ∀ i : Fin 4, ∀ k : Fin 7,
      maskTable i k < 16 ∧ maskTable i k + direction i < 16 := by finite_decide
  simp only [endpoints, forceNat_eq, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (h _ _).1 | exact (h _ _).2
private theorem vertices_image (w : Word) :
    vertices (dualEdges w) = (endpoints w).toFinset.image bits := by
  ext v
  simp only [mem_vertices, Finset.mem_image, List.mem_toFinset]
  simp only [Fin.exists_fin_succ, tip_dual]
  simp only [dualEdges, IntegrableSystems.CubeType.O2Param.oppFace, endpoints,
    forceNat_eq, List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_zero,
    Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.val_succ, Fin.val_zero,
    Nat.reducePow, or_and_right, exists_or, exists_eq_left, eq_comm]
  tauto
private theorem vertices_card (w : Word) :
    (vertices (dualEdges w)).card = distinctCount (endpoints w) := by
  rw [vertices_image, distinctCount_card]
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  have hab := (bits_injective ⟨a, endpoint_bound w (List.mem_toFinset.mp ha)⟩
    ⟨b, endpoint_bound w (List.mem_toFinset.mp hb)⟩).1 he
  exact congrArg Fin.val hab
/-- The five-endpoint test is the ordinary tree property of the dual forest. -/
theorem admissible_iff_tree (w : Word) :
    Admissible w ↔ (rainbowGraph (dualEdges w)).IsTree := by
  rw [rainbowGraph_isTree_iff, vertices_card]
  rfl
end DualForest
section FaceBridge
open IntegrableSystems.CubeType.QuarticBinomials
open MvPolynomial
/-- Indices of the seven polynomials in the existing 35-support enumeration. -/
def supportIndex : Fin 7 → Fin 35 := (lookup7 (4) (7) (9) (15) (22) (29) (33))
def slotMask : Fin 8 → ℕ := (lookup8 (0) (1) (2) (4) (3) (5) (6) (7))
def slotSign (k : Fin 7) (s : Fin 8) : ℤ :=
  if intersectionSize (walshMasks k) (slotMask s) % 2 = 0 then 1 else -1
/-- The sign convention is the actual support convention of `FaceBinomial`. -/
theorem support_walsh (k : Fin 7) (s : Fin 8) :
    s ∈ support (supportIndex k) ↔ slotSign k s = 1 := by
  have h : ∀ k : Fin 7, ∀ s : Fin 8,
      s ∈ support (supportIndex k) ↔ slotSign k s = 1 := by finite_decide
  exact h k s
/-- On the nonzero torus, the existing quartic equation is precisely its
Walsh Laurent equation. This fixes the direction of the parameter `κ`. -/
theorem quartic_equation_iff {K : Type*} [Field K] (k : Fin 7)
    (κ : Kˣ) (x : Fin 8 → Kˣ) :
    evalP (binomialPoly (supportIndex k) (κ : K)) (fun s ↦ (x s : K)) = 0 ↔
      (∏ s : Fin 8, (x s : K) ^ slotSign k s) = (κ : K) := by
  rw [evalP_binomialPoly, equation_eq_products]
  have hr : (∏ s : Fin 8, (x s : K) ^ slotSign k s) =
      (∏ s ∈ support (supportIndex k), (x s : K)) /
        (∏ s ∈ (support (supportIndex k))ᶜ, (x s : K)) := by
    calc
      _ = ∏ s : Fin 8, (if s ∈ support (supportIndex k) then (x s : K) else 1) /
          (if s ∈ (support (supportIndex k))ᶜ then (x s : K) else 1) := by
        apply Finset.prod_congr rfl
        intro s _
        by_cases hs : s ∈ support (supportIndex k)
        · simp [hs, (support_walsh k s).1 hs]
        · have ht : slotSign k s = 1 ∨ slotSign k s = -1 := by
            unfold slotSign; split <;> simp
          rcases ht with ht | ht
          · exact (hs ((support_walsh k s).2 ht)).elim
          · simp [hs, ht]
      _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]
  have hn : (∏ s ∈ (support (supportIndex k))ᶜ, (x s : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ Units.ne_zero (x s)
  rw [hr, div_eq_iff hn, sub_eq_zero]
/-- Convert little-endian cube masks back to weight-ordered slots. -/
def slotOfMask (v : ℕ) : Fin 8 := (lookup8 (0) (1) (2) (4) (3) (5) (6) (7)) (Fin.ofNat 8 v)
def reflectedSlot (b : Fin 8) (s : Fin 8) : Fin 8 := slotOfMask (Nat.xor b.val (slotMask s))
/-- A cube reflection multiplies the whole signed exponent row by one sign.
It therefore preserves its support partition, possibly interchanging the parts
and hence inverting its parameter. -/
theorem reflection_sign (k : Fin 7) (b s : Fin 8) :
    slotSign k (reflectedSlot b s) =
      slotSign k s * slotSign k (slotOfMask (Nat.xor 7 b.val)) := by
  have h : ∀ k : Fin 7, ∀ b s : Fin 8,
      slotSign k (reflectedSlot b s) =
        slotSign k s * slotSign k (slotOfMask (Nat.xor 7 b.val)) := by finite_decide
  exact h k b s
end FaceBridge
end
end IntegrableSystems.CubeType.O2Face.QuarticBinomialOrbits
