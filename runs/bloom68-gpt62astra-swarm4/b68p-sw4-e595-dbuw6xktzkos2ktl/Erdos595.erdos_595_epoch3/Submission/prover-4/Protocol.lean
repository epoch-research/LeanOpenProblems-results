import Submission.Trace

/-! Schedule and protocol interfaces for the ticket construction. -/
namespace Erdos595.Protocol
open Cardinal
noncomputable section

structure Frame (I R : Type) [LinearOrder I] where
  birth : R → I
  schedule : I → Set R
  pref : R → R → Prop
  wf : WellFounded pref
  smallPred : ∀ v, # {w // pref w v} ≤ 𝔠
  late : ∀ w : I → Option R, (∀ v, # {i // w i = some v} ≤ 𝔠) → ∃ a : I,
    𝔠 < #(schedule a) ∧ (∀ v ∈ schedule a, birth v ≤ a ∧ w a ≠ some v) ∧
    (∀ v ∈ schedule a, ∀ z ∈ schedule a, v ≠ z →
      (pref v z ∧ ∀ j, w j = some v → j < birth z) ∨
      (pref z v ∧ ∀ j, w j = some z → j < birth v))

variable {I R B : Type} [LinearOrder I]
def Frame.geom (F : Frame I R) : Trace.Geometry I R (Set I) :=
  ⟨F.birth, fun i v => v ∈ F.schedule i, F.pref, fun t i => i ∈ t⟩

abbrev Addr (I R : Type) := R × Set I
abbrev Point (I R B : Type) [LT I] := Trace.Ticket I R (Set I) B
structure Move (I R B : Type) extends Trace.Event R (Set I) B where
  rep : B

abbrev Play (I R B : Type) := I → Move I R B

def vertex (p : Play I R B) (i : I) (b : B) : Point I R B :=
  ⟨i, fun j _ => (p j).toEvent, b⟩
def slot (p : Play I R B) (i : I) (a : Addr I R) : Point I R B :=
  vertex p i ((p i).assign a)

def pool (F : Frame I R) (p : Play I R B) (v : R) : Set I :=
  {i | i < F.birth v ∧ ∃ u, (p i).winner = some u ∧ F.pref u v}

def Active (F : Frame I R) (p : Play I R B) (i : I) (v : R) (t : Set I) : Prop :=
  F.birth v ≤ i ∧ v ∈ F.schedule i ∧ i ∈ t ∧
  ∀ j, F.birth v ≤ j → j < i → (j ∈ t ↔ (p j).winner = some v)

abbrev Paint (I R B : Type) [LT I] := Point I R B → Point I R B → ℕ

noncomputable def pick (s : Set I) : Option I := by
  classical exact if h : s.Nonempty then some h.choose else none

/-- An old index representing each color or `none`. We bound the index by the current
round as well as by the birth of the role to make strict-past dependence explicit. -/
def code (F : Frame I R) (c : Paint I R B) (p : Play I R B) (i : I) (b : B)
    (v : R) (t : Set I) : ℕ → Option I := fun n =>
  pick {j | j < i ∧ j ∈ pool F p v ∧ c (vertex p i b) (slot p j (v,t)) = n}

def Novel (F : Frame I R) (c : Paint I R B) (p : Play I R B) (i : I) (b : B) (v : R) : Prop :=
  F.birth v ≤ i ∧ v ∈ F.schedule i ∧
  ∀ t, Active F p i v t → ∀ j, j < i → (p j).winner = some v →
    code F c p i b v t ≠ code F c p j (p j).rep v t

structure Follows (F : Frame I R) (c : Paint I R B) (p : Play I R B) : Prop where
  batch : ∀ i (a a' : Addr I R) j, j < i →
    c (vertex p i ((p i).assign a)) (slot p j a') = c (vertex p i (p i).rep) (slot p j a')
  novel : ∀ i v, (p i).winner = some v → Novel F c p i (p i).rep v
  chooseWinner : ∀ i, (∃ v, Novel F c p i (p i).rep v) → ∃ u, (p i).winner = some u

end
end Erdos595.Protocol
