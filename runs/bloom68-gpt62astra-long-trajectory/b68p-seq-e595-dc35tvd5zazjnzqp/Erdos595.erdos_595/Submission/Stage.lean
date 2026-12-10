import Submission.Matching

/-!
# States of the tagged-slice construction

A history consists of base data and a tape of tags. At a level we group histories
by their earlier color records and then test one slice for each tape value.
-/

namespace Erdos595.Construction

universe u

abbrev Matrix (I : Type u) := I → I → ℕ
abbrev Code (I : Type u) := Set (I × Matrix I × I)
abbrev Base (I : Type u) [LinearOrder I] := Blocks I (Code I)
variable {I : Type u} [LinearOrder I]
abbrev Hist (B : Base I) := B.X × (I → Tag B.P)
abbrev Request (B : Base I) := Matrix I × Tag B.P
abbrev Arena (B : Base I) := Host I (Hist B) (Request B)

structure Layer (B : Base I) (U : Arena B) (j : I) where
  u : Hist B → U.V
  h : Hist B → I → ℕ
  key : B.P j → Tag B.P
  cut : (k : I) → Matrix I → I → Set (B.P k)

variable {B : Base I} {U : Arena B}
abbrev Past (U : Arena B) (j : I) := (i : I) → i < j → Layer B U i

def before {j : I} (F : Past U j) {k : I} (hk : k < j) : Past U k :=
  fun i hi => F i (hi.trans hk)

def live {j : I} (F : Past U j) (w : Hist B) : Prop :=
  ∀ i hi, w.2 i = (F i hi).key (B.p i w.1)

def record {j : I} (F : Past U j) (w : Hist B) : Matrix I :=
  fun i k => if h : k < j then (F k h).h w i else 0

noncomputable def old [Nonempty U.V] {j : I} (F : Past U j) (i : I) (w : Hist B) : U.V :=
  if h : i < j then (F i h).u w else Classical.arbitrary U.V

def slice {j : I} (F : Past U j) (t : Request B) (i : I) (w : Hist B) : Prop :=
  i < j ∧ live F w ∧ record F w = t.1 ∧ w.2 j = t.2

/-- `link` describes all incidences with earlier retained columns, not just the
ones that participate in color tests. `loss` records a cut separating two
base blocks if a monochromatic logical triangle is introduced at this step. -/
structure Valid (c : U.V → U.V → ℕ) (j : I) (F : Past U j) (L : Layer B U j) : Prop where
  lev : ∀ w, U.lev (L.u w) = j
  inj : Function.Injective L.u
  link : ∀ i (hi : i < j) (w z : Hist B), live F w → record F w = record F z →
    w.2 j = L.key (B.p j w.1) →
    (U.g.Adj ((F i hi).u w) (L.u z) ↔ B.p j w.1 = B.q j z.1) ∧
    (B.p j w.1 = B.q j z.1 → c ((F i hi).u w) (L.u z) = L.h w i)
  loss : ∀ (w : Hist B), live F w → w.2 j = L.key (B.p j w.1) →
    ∀ i k (_hik : i < k) (hkj : k < j),
    (F k hkj).h w i = L.h w i → (F k hkj).h w i = L.h w k →
    ∃ (b : I) (d : Matrix I) (a : I), B.p b w.1 ∈ L.cut b d a ∧ B.q b w.1 ∉ L.cut b d a

abbrev Sound (c : U.V → U.V → ℕ) {j : I} (F : Past U j) :=
  ∀ i (hi : i < j), Valid c i (before F hi) (F i hi)

abbrev Safe (U : Arena B) (c : U.V → U.V → ℕ) :=
  ∀ a b d, U.g.Adj a b → U.g.Adj a d → U.g.Adj b d →
    c a b = c a d → c a b = c b d → False

@[simp] theorem old_of_lt [Nonempty U.V] {j i : I} (F : Past U j) (hi : i < j) (w) :
    old F i w = (F i hi).u w := dif_pos hi

@[simp] theorem record_of_lt {j k : I} (F : Past U j) (hk : k < j) (w i) :
    record F w i k = (F k hk).h w i := dif_pos hk

theorem live_before {j k : I} (F : Past U j) (hk : k < j) {w} (h : live F w) :
    live (before F hk) w := fun _ hi => h _ (hi.trans hk)

theorem record_before {j k : I} (F : Past U j) (hk : k < j) {w z}
    (h : record F w = record F z) : record (before F hk) w = record (before F hk) z := by
  funext i l
  by_cases hl : l < k
  · have hl' := hl.trans hk
    simpa [record, hl, hl', before] using congrFun (congrFun h i) l
  · simp [record, hl]

end Erdos595.Construction
