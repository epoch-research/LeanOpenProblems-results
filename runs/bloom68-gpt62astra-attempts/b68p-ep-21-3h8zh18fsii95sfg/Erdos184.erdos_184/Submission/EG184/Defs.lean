import FormalConjecturesUtil

open SimpleGraph
namespace EG184
open scoped Classical

variable {V : Type*}

/-- One part of an edge partition. Edge multisets make union and lifting additive. -/
def Block (s : Multiset (Sym2 V)) : Prop :=
  (∃ e, s = {e}) ∨ ∃ (x : V) (p : (⊤ : SimpleGraph V).Walk x x),
    p.IsCycle ∧ s = (p.edges : Multiset (Sym2 V))

def Bound (s : Multiset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ d : Multiset (Multiset (Sym2 V)), (∀ b ∈ d, Block b) ∧ d.join = s ∧ d.card ≤ k

theorem bound_card (s : Multiset (Sym2 V)) : Bound s s.card := by
  refine ⟨s.map (fun e ↦ ({e} : Multiset (Sym2 V))), ?_, ?_, by simp⟩
  · intro b hb
    obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hb
    exact Or.inl ⟨e, rfl⟩
  · induction s using Multiset.induction with
    | empty => rfl
    | cons a s ih => simp [ih]

noncomputable def cost (s : Multiset (Sym2 V)) : ℕ :=
  open Classical in Nat.find (show ∃ k, Bound s k from ⟨_, bound_card s⟩)

noncomputable abbrev q [Fintype V] (G : SimpleGraph V) : ℕ := cost G.edgeFinset.val

/-- Oriented incidences from a vertex subset to another one. -/
noncomputable def cut (G : SimpleGraph V) (a b : Finset V) : ℕ :=
  ((a ×ˢ b).filter (fun e ↦ G.Adj e.1 e.2)).card

/-- Edge expansion measured inside `s` only. -/
def ExpOn (G : SimpleGraph V) (s : Finset V) (h : ℝ) : Prop :=
  ∀ a ⊆ s, h * (min a.card (s \ a).card : ℕ) ≤ cut G a (s \ a)

noncomputable def nb (G : SimpleGraph V) (v : V) (s : Finset V) : Finset V :=
  s.filter (G.Adj v)

end EG184
