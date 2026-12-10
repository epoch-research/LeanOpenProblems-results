import FormalConjecturesUtil

namespace Wire713

def ends : Fin 10 → Finset (Fin 7) := ![{0,1,4},{0,2,5},{0,3,6},{1,2,6},{1,3,5},{2,3,4},{4,5},{4,5},{4,6},{4,6}]
def flag (i : Fin 7) (j : Fin 10) : Prop := i ∈ ends j
instance : DecidableRel flag := fun i j ↦ inferInstanceAs (Decidable (i ∈ ends j))

def atLine (i : Fin 7) (j : Fin 10) : ℕ := ((ends j).filter (· < i)).card
def atPoint (i : Fin 7) (j : Fin 10) : ℕ := (Finset.univ.filter (fun k => flag i k ∧ k < j)).card

lemma atLine_lt : ∀ i j, flag i j → atLine i j < 3 := by decide
lemma atPoint_lt : ∀ i j, flag i j → atPoint i j < 6 := by decide
lemma atLine_inj : ∀ i i' j, flag i j → flag i' j → atLine i j = atLine i' j → i = i' := by decide
lemma atPoint_inj : ∀ i j j', flag i j → flag i j' → atPoint i j = atPoint i j' → j = j' := by decide
lemma ref_present : ∀ j, ∃ i, flag i j ∧ atLine i j = 0 := by decide

def ib {K : Type*} [Field K] (p l : K × K) : Prop := p.2 + l.2 = p.1 * l.1
theorem ib_symm {K : Type*} [Field K] {p l : K × K} (h : ib p l) : ib l p := by
  simpa only [ib, add_comm, mul_comm] using h

def affineBlow (K : Type*) [Field K] (s : ℕ) : SimpleGraph ((K × K) × Fin s) where
  Adj p q := p.1 ≠ q.1 ∧ ib p.1 q.1
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, ib_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Wire713
