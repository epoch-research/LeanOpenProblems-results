import Submission.E713.PrismCountDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The unsplit multigraph. Its edges remember *both* entry indices; a vertex
remembers its side and both ordered moving coordinates. -/
namespace Erdos713Partial.Prism.PPR

section Counting
variable {S T : Type} [Finite S]

theorem num_mono {p q : S → Prop} (h : ∀ i, p i → q i) : num p ≤ num q :=
  Nat.card_le_card_of_injective (fun i ↦ ⟨i.1, h i.1 i.2⟩) (fun _ _ e ↦ Subtype.ext (congrArg (fun a : Subtype q ↦ a.val) e))

theorem num_or {p q : S → Prop} : num (fun i ↦ p i ∨ q i) ≤ num p + num q := by
  classical
  let F (i : {i // p i ∨ q i}) : {i // p i} ⊕ {i // q i} :=
    if h : p i.1 then .inl ⟨i.1,h⟩ else .inr ⟨i.1,i.2.resolve_left h⟩
  have hF (i) : Sum.elim Subtype.val Subtype.val (F i) = i.1 := by simp [F]; split <;> rfl
  rw [← Nat.card_sum]
  exact Nat.card_le_card_of_injective F (fun i j e ↦ Subtype.ext <|
    (hF i).symm.trans ((congrArg _ e).trans (hF j)))

theorem sigma_bound [Fintype T] (f : T → Type) [∀ t, Finite (f t)] {b : ℕ}
    (hb : ∀ t, Nat.card (f t) ≤ b) : Nat.card (Σ t, f t) ≤ Nat.card T * b := by
  rw [Nat.card_sigma]
  exact (Finset.sum_le_sum (fun t _ ↦ hb t)).trans_eq (by simp [Nat.card_eq_fintype_card])

theorem num_cover [Fintype T] {p : S → Prop} (q : T → S → Prop) {b : ℕ}
    (hc : ∀ i, p i → ∃ t, q t i) (hb : ∀ t, num (q t) ≤ b) : num p ≤ Nat.card T * b := by
  classical
  choose t ht using fun i : {i // p i} ↦ hc i.1 i.2
  let F (i : {i // p i}) : Σ j, {i // q j i} := ⟨t i, i.1, ht i⟩
  exact (Nat.card_le_card_of_injective F (fun _ _ e ↦ Subtype.ext (congrArg (fun a ↦ a.2.1) e))).trans
    (sigma_bound _ hb)

end Counting

variable {V I : Type} {G : SimpleGraph V} (s : Entries G I)

/-- `t` specifies which end of an entry is the current mover. -/
def move : Bool → I → V | false => s.x | true => s.y

def pick {α : Type} (p : α × α) : Bool → α | false => p.1 | true => p.2

def Has (i : I) (v : V) := ∃ b e, s.pal i b e = v
def Touch (i j : I) := ∃ b e, Has s i (s.pal j b e)

theorem touch_symm {i j : I} : Touch s i j → Touch s j i := by
  rintro ⟨b,e,b',e',h⟩
  exact ⟨b',e',b,e,h.symm⟩

def BadPair (p : I × I) := s.x p.1 = s.x p.2 ∨ s.y p.1 = s.y p.2 ∨ Touch s p.2 p.1

def Good (p : I × I) := s.z p.1 = s.z p.2 ∧ ¬ BadPair s p
abbrev Pair := {p : I × I // Good s p}
abbrev Arc := Bool × Pair s
abbrev Node := Σ t : Bool, Bool → Set.range (move s t)

def idx (e : Arc s) := pick e.2.1

def coord (x : Node s) (r : Bool) : V := (x.2 r).1

def endAt (p : Pair s) (t : Bool) : Node s :=
  ⟨t, fun r ↦ ⟨move s t (pick p.1 r), ⟨_,rfl⟩⟩⟩

def graph : SymArcs (Node s) (Arc s) where
  src e := endAt s e.2 e.1
  dst e := endAt s e.2 (!e.1)
  rev := { toFun := fun e ↦ (!e.1, e.2), invFun := fun e ↦ (!e.1, e.2),
           left_inv := by rintro ⟨t,p⟩; cases t <;> rfl,
           right_inv := by rintro ⟨t,p⟩; cases t <;> rfl }
  rev_rev := by rintro ⟨t,p⟩; cases t <;> rfl
  src_rev _ := rfl
  dst_rev := by rintro ⟨t,p⟩; cases t <;> rfl

def letter (e : Arc s) := s.z (idx s e false)

theorem rail_letter (e : Arc s) (r : Bool) : s.z (idx s e r) = letter s e := by
  cases r
  · rfl
  · exact e.2.2.1.symm

theorem side_inj (t : Bool) (p : Pair s) : Function.Injective (coord s (endAt s p t)) := by
  intro r q h
  cases r <;> cases q <;> try rfl
  · cases t
    · exact (p.2.2 (Or.inl h)).elim
    · exact (p.2.2 (Or.inr (Or.inl h))).elim
  · cases t
    · exact (p.2.2 (Or.inl h.symm)).elim
    · exact (p.2.2 (Or.inr (Or.inl h.symm))).elim

theorem separate (e : Arc s) {r q : Bool} (hne : r ≠ q) : ¬Touch s (idx s e r) (idx s e q) := by
  intro hh
  cases r <;> cases q <;> try exact hne rfl
  · exact e.2.2.2 (Or.inr (Or.inr (touch_symm s hh)))
  · exact e.2.2.2 (Or.inr (Or.inr hh))

def edgeHit (e f : Arc s) := letter s e = letter s f ∨ ∃ r q, Touch s (idx s e r) (idx s f q)
def vertHit (x y : Node s) := ∃ r q, coord s x r = coord s y q

end Erdos713Partial.Prism.PPR
