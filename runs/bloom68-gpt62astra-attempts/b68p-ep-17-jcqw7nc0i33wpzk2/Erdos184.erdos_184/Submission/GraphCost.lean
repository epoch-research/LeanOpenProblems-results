import Mathlib

namespace EG184

abbrev Edge := Sym2 ℕ

def ed (x y : ℕ) : Edge := s(x,y)
def pathEdges (l : List ℕ) : List Edge := l.zipWith ed l.tail
def cycleEdges (l : List ℕ) : List Edge := l.zipWith ed (l.rotate 1)

def Valid (S : Finset ℕ) (F : Finset Edge) : Prop :=
  ∀ e ∈ F, ¬e.IsDiag ∧ ∀ x ∈ e, x ∈ S

def Piece (E : Multiset Edge) : Prop :=
  (∃ e : Edge, ¬ e.IsDiag ∧ E = {e}) ∨
  (∃ l : List ℕ, l.Nodup ∧ 3 ≤ l.length ∧ E = ↑(cycleEdges l))

def Cost (F : Multiset Edge) (k : ℕ) : Prop :=
  ∃ L : List (Multiset Edge), (∀ E ∈ L, Piece E) ∧ L.sum = F ∧ L.length ≤ k

theorem Cost.mono {F : Multiset Edge} {k k' : ℕ} (h : Cost F k) (hk : k ≤ k') : Cost F k' := by
  obtain ⟨L,h₁,h₂,h₃⟩ := h; exact ⟨L,h₁,h₂,h₃.trans hk⟩

theorem Cost.add {F F' : Multiset Edge} {k k' : ℕ} (h : Cost F k) (h' : Cost F' k') :
    Cost (F+F') (k+k') := by
  obtain ⟨L,a,b,c⟩ := h; obtain ⟨L',a',b',c'⟩ := h'
  exact ⟨L++L', by intro e he; exact (List.mem_append.mp he).elim (a e) (a' e), by simp [b,b'], by simpa using Nat.add_le_add c c'⟩

theorem cost_nil : Cost 0 0 := ⟨[],by simp,by simp,by simp⟩
theorem cost_piece {E : Multiset Edge} (h : Piece E) : Cost E 1 := ⟨[E],by simpa using h,by simp,by simp⟩

theorem Cost.disjUnion {F F' : Finset Edge} {k k' : ℕ} (h : Cost F.val k) (h' : Cost F'.val k')
    (hd : Disjoint F F') : Cost (F ∪ F').val (k + k') := by
  rw [← Finset.disjUnion_eq_union F F' hd]; exact h.add h'

theorem cost_by_edges {S : Finset ℕ} {F : Finset Edge} (h : Valid S F) : Cost F.val F.card := by
  induction F using Finset.cons_induction with
  | empty => exact cost_nil
  | cons e F he ih =>
    have hf : Valid S F := fun x hx => h x (Finset.mem_cons_of_mem hx)
    have hh : Piece {e} := Or.inl ⟨e,(h e (Finset.mem_cons_self ..)).1,rfl⟩
    rw [Finset.card_cons]; change Cost (e ::ₘ F.val) (F.card + 1)
    simpa only [Multiset.singleton_add, Nat.add_comm 1] using (cost_piece hh).add (ih hf)

end EG184
