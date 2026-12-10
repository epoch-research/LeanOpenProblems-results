import Mathlib

/-! Finite cut invariants used in the disproof. -/
namespace E74
open SimpleGraph
universe u v
variable {V : Type u} {C : Type v}

/-- The graph of monochromatic edges of an assignment. -/
def badGraph (G : SimpleGraph V) (c : V → C) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ c v = c w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

@[simp] theorem badGraph_adj (G : SimpleGraph V) (c : V → C) (v w : V) :
    (badGraph G c).Adj v w ↔ G.Adj v w ∧ c v = c w := Iff.rfl

noncomputable def badEdges [Fintype V] (G : SimpleGraph V) (c : V → C) : Finset (Sym2 V) := by
  classical
  exact (badGraph G c).edgeFinset

@[simp] theorem mem_badEdges [Fintype V] (G : SimpleGraph V) (c : V → C) (v w : V) :
    s(v,w) ∈ badEdges G c ↔ G.Adj v w ∧ c v = c w := by
  classical
  simp [badEdges]

noncomputable def beta [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range fun c : V → Fin 2 => (badEdges G c).card)

theorem beta_le [Fintype V] (G : SimpleGraph V) (c : V → Fin 2) :
    beta G ≤ (badEdges G c).card :=
  Nat.sInf_le ⟨c, rfl⟩

theorem exists_optimal [Fintype V] (G : SimpleGraph V) :
    ∃ c : V → Fin 2, (badEdges G c).card = beta G :=
  Nat.sInf_mem (Set.range_nonempty (f := fun c : V → Fin 2 => (badEdges G c).card))

theorem badEdges_mono [Fintype V] {G H : SimpleGraph V} (h : H ≤ G) (c : V → C) :
    badEdges H c ⊆ badEdges G c := by
  intro e
  induction e using Sym2.ind with | _ v w =>
    simp only [mem_badEdges]
    exact fun he => ⟨h he.1, he.2⟩

theorem beta_mono [Fintype V] {G H : SimpleGraph V} (h : H ≤ G) : beta H ≤ beta G := by
  obtain ⟨c, hc⟩ := exists_optimal G
  exact (beta_le H c).trans (hc ▸ Finset.card_le_card (badEdges_mono h c))

/-- Restrict edges to a vertex set, retaining isolated vertices in the ambient type. -/
def onSet (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∈ S ∧ w ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

@[simp] theorem onSet_adj (G : SimpleGraph V) (S : Set V) (v w : V) :
    (onSet G S).Adj v w ↔ G.Adj v w ∧ v ∈ S ∧ w ∈ S := Iff.rfl

theorem onSet_le (G : SimpleGraph V) (S : Set V) : onSet G S ≤ G := fun _ _ h => h.1

noncomputable def endpoints [Fintype V] (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

@[simp] theorem mem_endpoints [Fintype V] (E : Finset (Sym2 V)) (v : V) :
    v ∈ endpoints E ↔ ∃ e ∈ E, v ∈ e := by
  classical
  simp [endpoints]

theorem endpoints_card [Fintype V] (E : Finset (Sym2 V)) :
    (endpoints E).card ≤ 2 * E.card := by
  classical
  calc
    (endpoints E).card ≤ E.card * 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro e _
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = _ := Nat.mul_comm _ _

end E74
