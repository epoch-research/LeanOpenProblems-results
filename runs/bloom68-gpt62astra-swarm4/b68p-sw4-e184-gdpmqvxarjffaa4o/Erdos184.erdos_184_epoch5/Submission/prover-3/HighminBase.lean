import FormalConjecturesUtil

/-! # Host partitions of near-dense graphs -/
open SimpleGraph Finset
namespace Erdos184.Highmin

variable {V : Type*} [Fintype V]

open scoped Classical in
noncomputable def codeG (G : SimpleGraph V) (t : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ t ≤ ((G.neighborFinset x) ∩ (G.neighborFinset y)).card
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by simpa only [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

open scoped Classical in
/-- Vertices outside a family of hosts. -/
noncomputable def sep (Cs : Finset (Finset V)) : Finset V := univ \ Cs.biUnion id

/-- Every incidence containing only vertices outside `ban` survives. -/
noncomputable def away (G : SimpleGraph V) (ban : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ ban ∧ y ∉ ban
  symm := ⟨fun x y h ↦ ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

/-- Within-host edges for assignment `c`. -/
noncomputable def inside {I : Type*} (G : SimpleGraph V) (c : V → I) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun x y h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

/-- Mutually favored crossing edges. -/
noncomputable def mutualG {I : Type*} (G : SimpleGraph V) (c f : V → I) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y ∧ f x = c y ∧ f y = c x
  symm := ⟨fun x y h ↦ ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

/-- All nonmutual crossing edges. -/
noncomputable def rare {I : Type*} (G : SimpleGraph V) (c f : V → I) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y ∧ (f x ≠ c y ∨ f y ≠ c x)
  symm := ⟨fun x y h ↦ ⟨h.1.symm,h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

open scoped Classical in
structure HostFamily (J : SimpleGraph V) (k : ℕ) (Cs : Finset (Finset V)) : Prop where
  ne : Cs.Nonempty
  nonempty : ∀ C ∈ Cs, C.Nonempty
  disj : (Cs : Set (Finset V)).PairwiseDisjoint id
  card_le : Cs.card ≤ k^3
  sep_le : (sep Cs).card ≤ k^964
  degree : ∀ C ∈ Cs, ∀ v ∈ C, k^997 ≤ ((J.neighborFinset v) ∩ C).card
  robust : ∀ C ∈ Cs, ∀ Y : Finset V, Y ⊆ C → Y.card < k^960 →
    (J.induce (↑(C \ Y) : Set V)).Preconnected
  nonadj : ∀ C ∈ Cs, ∀ D ∈ Cs, C ≠ D → ∀ u ∈ C, ∀ v ∈ D, ¬ J.Adj u v

end Erdos184.Highmin
