import Submission.E713.ShadowAverage

/-! # Bounded symmetric gate records

We keep just two different colors and one physical witness pair per color on
an ambiguous ordered pair. Multiplicity is needed for possible *outputs* of
two anchors, not for all ways of supplying their two witnesses.
-/
namespace E713.Table
open Finset SimpleGraph Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure Menu (G : SimpleGraph V) where
  out : V → V → Finset V
  swap : ∀ {a b c}, c ∈ out a b → c ∈ out b a
  turn : ∀ {a b c}, c ∈ out a b → b ∈ out a c
  ne : ∀ {a b c}, c ∈ out a b → a ≠ b
  witnesses : ∀ {a b c}, c ∈ out a b → ∃ w : Fin 2 → V, Function.Injective w ∧
    ∀ k, G.Adj (w k) a ∧ G.Adj (w k) b ∧ G.Adj (w k) c

namespace Menu
variable (M : Menu G)

def amb (a b : V) := 2 ≤ (M.out a b).card
omit [Fintype V] in
lemma amb_sym (a b : V) : M.amb a b ↔ M.amb b a := by
  have : M.out a b = M.out b a := Subset.antisymm (fun _ ↦ M.swap) (fun _ ↦ M.swap)
  simp [amb,this]

def count := (univ.filter fun p : V × V ↦ M.amb p.1 p.2).card
abbrev States (V : Type*) := Fin 4 → V
abbrev Roots (V : Type*) := Fin 3 → V
abbrev LocalSlot := Option (Fin 2) -- none = color
abbrev Slot := Fin 4 ⊕ (Fin 4 × LocalSlot)
abbrev Off := Fin 4 ⊕ (Fin 4 × Fin 2) -- excludes colors

def cycle (x : States V) := ∀ i, M.amb (x i) (x (i+1))

def picks (a b : V) (h : M.amb a b) : Fin 2 ↪ M.out a b :=
  (Function.Embedding.nonempty_of_card_le (by simpa [amb] using h : Fintype.card (Fin 2) ≤ Fintype.card (M.out a b))).some

def pick (t : Fin 2) (a b : V) : V := if h : M.amb a b then M.picks a b h t else a
omit [Fintype V] in
lemma picked (t : Fin 2) {a b : V} (h : M.amb a b) : M.pick t a b ∈ M.out a b := by
  simp [pick,h]
omit [Fintype V] in
lemma pick_inj {a b : V} (h : M.amb a b) : Function.Injective (fun t ↦ M.pick t a b) := by
  intro t s e; exact (M.picks a b h).injective (Subtype.ext (by simpa [pick,h] using e))

def wit (t : Fin 2) (a b : V) : Fin 2 → V :=
  if h : M.amb a b then (M.witnesses (M.picked t h)).choose else fun _ ↦ a
lemma wit_spec (t : Fin 2) {a b : V} (h : M.amb a b) : Function.Injective (M.wit t a b) ∧
    ∀ k, G.Adj (M.wit t a b k) a ∧ G.Adj (M.wit t a b k) b ∧ G.Adj (M.wit t a b k) (M.pick t a b) := by
  simpa only [wit,dif_pos h] using (M.witnesses (M.picked t h)).choose_spec

def idx (t : Fin 2) (i : Fin 4) : Fin 2 := if i = 3 then t else 0

def entry (t : Fin 2) (a b : V) : LocalSlot → V
  | none => M.pick t a b
  | some k => M.wit t a b k

def label (t : Fin 2) (x : States V) : Slot → V
  | .inl i => x i
  | .inr (i,k) => M.entry (idx t i) (x i) (x (i+1)) k

def offSlot : Off → Slot
  | .inl i => .inl i
  | .inr (i,k) => .inr (i,some k)

def roots (x : States V) (i : Fin 3) := M.pick 0 (x i.castSucc) (x i.succ)
def terminal (t : Fin 2) (x : States V) := M.pick t (x 3) (x 0)

def clean (x : States V) := M.cycle x ∧ ∀ t, Function.Injective (M.label t x)

lemma root_eq (t : Fin 2) (x : States V) (i : Fin 3) :
    M.label t x (.inr (i.castSucc,none)) = M.roots x i := by fin_cases i <;> rfl
lemma term_eq (t : Fin 2) (x : States V) : M.label t x (.inr (3,none)) = M.terminal t x := rfl

lemma entry_inj (t : Fin 2) {a b : V} (h : M.amb a b) : Function.Injective (M.entry t a b) := by
  rintro (_|k) (_|l) e
  · rfl
  · exact ((M.wit_spec t h).2 l).2.2.ne e.symm |>.elim
  · exact ((M.wit_spec t h).2 k).2.2.ne e |>.elim
  · exact congrArg some ((M.wit_spec t h).1 e)
lemma entry_away (t : Fin 2) {a b : V} (h : M.amb a b) (k : LocalSlot) :
    M.entry t a b k ≠ a ∧ M.entry t a b k ≠ b := by
  cases k with
  | none => exact ⟨(M.ne (M.turn (M.picked t h))).symm,(M.ne (M.turn (M.swap (M.picked t h)))).symm⟩
  | some k => exact ⟨((M.wit_spec t h).2 k).1.ne,((M.wit_spec t h).2 k).2.1.ne⟩

/-- A prescribed local label confines either endpoint once the other is fixed. -/
def envelope (a z : V) := M.out a z ∪ G.neighborFinset z
lemma entry_hit (t : Fin 2) {a b : V} (h : M.amb a b) (k : LocalSlot) :
    a ∈ M.envelope b (M.entry t a b k) ∧ b ∈ M.envelope a (M.entry t a b k) := by
  cases k with
  | none => exact ⟨mem_union_left _ (M.turn (M.swap (M.picked t h))),mem_union_left _ (M.turn (M.picked t h))⟩
  | some k => exact ⟨mem_union_right _ ((G.mem_neighborFinset ..).mpr ((M.wit_spec t h).2 k).1),
      mem_union_right _ ((G.mem_neighborFinset ..).mpr ((M.wit_spec t h).2 k).2.1)⟩

end Menu
end
end E713.Table
