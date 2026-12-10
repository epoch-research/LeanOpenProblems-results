import FormalConjecturesUtil

/-!
# Edge bipartization and finite restrictions

Auxiliary notation for the counterexample to the proposed local bipartization bound.
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u
variable {V : Type u}

noncomputable section

/-- The graph induced on a finite set, with the other vertices kept as isolated vertices. -/
def onSet (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∈ S ∧ w ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

@[simp] theorem onSet_adj (G : SimpleGraph V) (S : Finset V) (v w : V) :
    (onSet G S).Adj v w ↔ G.Adj v w ∧ v ∈ S ∧ w ∈ S := Iff.rfl

theorem onSet_le (G : SimpleGraph V) (S : Finset V) : onSet G S ≤ G :=
  fun _ _ h => h.1

@[simp] theorem onSet_onSet (G : SimpleGraph V) (S T : Finset V) [DecidableEq V] :
    onSet (onSet G S) T = onSet G (S ∩ T) := by
  ext v w
  simp only [onSet_adj, Finset.mem_inter]
  tauto

/-- The edges made monochromatic by a tentative two-coloring. -/
def badEdges [Fintype V] (G : SimpleGraph V) (p : V → Fin 2) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => (Sym2.map p e).IsDiag)

@[simp] theorem mem_badEdges [Fintype V] (G : SimpleGraph V) (p : V → Fin 2)
    (v w : V) :
    s(v,w) ∈ badEdges G p ↔ G.Adj v w ∧ p v = p w := by
  classical
  simp [badEdges]

/-- A graph admits a cut with at most `k` exceptional edges. -/
def CutBound [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ p : V → Fin 2, (badEdges G p).card ≤ k

/-- The set of vertices incident to a finite collection of edges. -/
def ends (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

@[simp] theorem mem_ends (E : Finset (Sym2 V)) (v : V) :
    v ∈ ends E ↔ ∃ e ∈ E, v ∈ e := by
  classical
  simp [ends]

theorem card_ends_le (E : Finset (Sym2 V)) : (ends E).card ≤ 2 * E.card := by
  classical
  calc
    (ends E).card ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum (fun e _ => by rw [Sym2.card_toFinset]; split_ifs <;> omega)
    _ = 2 * E.card := by simp [Nat.mul_comm]

theorem left_mem_ends {E : Finset (Sym2 V)} {v w : V} (h : s(v,w) ∈ E) :
    v ∈ ends E := by
  exact (mem_ends E v).2 ⟨s(v,w), h, by simp⟩

theorem right_mem_ends {E : Finset (Sym2 V)} {v w : V} (h : s(v,w) ∈ E) :
    w ∈ ends E := by
  exact (mem_ends E w).2 ⟨s(v,w), h, by simp⟩

/-- There is a walk of length at most `r` from `v` to the set `S`. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (v : V) : Prop :=
  ∃ s ∈ S, ∃ w : G.Walk v s, w.length ≤ r

/-- The natural inclusion of the first two colors among three colors. -/
def colorIncl (c : Fin 2) : Fin 3 := ⟨c.val, by omega⟩

@[simp] theorem colorIncl_val (c : Fin 2) : (colorIncl c).val = c.val := rfl

theorem colorIncl_injective : Function.Injective colorIncl := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun x : Fin 3 => x.val) h

@[simp] theorem colorIncl_eq_iff (a b : Fin 2) : colorIncl a = colorIncl b ↔ a = b :=
  colorIncl_injective.eq_iff

/-- A proper three-coloring, in its elementary functional form. -/
def Proper₃ (G : SimpleGraph V) (c : V → Fin 3) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w

end
end Erdos74Counterexample
