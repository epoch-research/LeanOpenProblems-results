import Submission.SixVertexGirth8

/-!
# Splitting a bipartite `C₆`-free graph into two `C₄`-free graphs

Order the two vertex classes.  An edge has a predecessor if it is the larger
of two diagonals in a four-cycle.  In a `C₆`-free graph the predecessor
relation has no chain of length three; consequently the edges with a
predecessor, and those without, are each `C₄`-free.  This is the `k = 3` case
of the Kühn--Osthus short-cycle elimination lemma, as in the short proof of
Grósz--Methuku--Tompkins, arXiv:1708.05454.  Everything used here is proved
in Lean; no external extremal theorem is assumed.
-/

open SimpleGraph

namespace Erdos713SixVertexC6Split

variable {V : Type*} [LinearOrder V]

/-- An ordered predecessor diagonal in a four-cycle; the first endpoint is
in the left class and the second in the right class. -/
def hasPredecessor (G : SimpleGraph V) (s : Set V) (a b : V) : Prop :=
  ∃ a₀ b₀, a₀ ∈ s ∧ b₀ ∈ sᶜ ∧ a₀ < a ∧ b₀ < b ∧
    G.Adj a₀ b₀ ∧ G.Adj a₀ b ∧ G.Adj a b₀

/-- The same property for an unoriented edge. -/
def hasPre (G : SimpleGraph V) (s : Set V) (u v : V) : Prop :=
  (u ∈ s ∧ v ∈ sᶜ ∧ hasPredecessor G s u v) ∨
    (v ∈ s ∧ u ∈ sᶜ ∧ hasPredecessor G s v u)

theorem hasPre_comm (G : SimpleGraph V) (s : Set V) (u v : V) :
    hasPre G s u v ↔ hasPre G s v u := by simp only [hasPre, or_comm]

/-- Edges which are maximal with respect to having no predecessor. -/
def lowerPart (G : SimpleGraph V) (s : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ hasPre G s u v
  symm.symm := by
    intro u v h
    exact ⟨h.1.symm, fun hh => h.2 ((hasPre_comm G s v u).mp hh)⟩
  loopless.irrefl := by intro u h; exact G.irrefl h.1

/-- Edges which do have a predecessor. -/
def upperPart (G : SimpleGraph V) (s : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ hasPre G s u v
  symm.symm := by intro u v h; exact ⟨h.1.symm, (hasPre_comm G s u v).mp h.2⟩
  loopless.irrefl := by intro u h; exact G.irrefl h.1

@[simp] theorem lowerPart_adj (G : SimpleGraph V) (s : Set V) (u v : V) :
    (lowerPart G s).Adj u v ↔ G.Adj u v ∧ ¬ hasPre G s u v := Iff.rfl

@[simp] theorem upperPart_adj (G : SimpleGraph V) (s : Set V) (u v : V) :
    (upperPart G s).Adj u v ↔ G.Adj u v ∧ hasPre G s u v := Iff.rfl

theorem lowerPart_le (G : SimpleGraph V) (s : Set V) : lowerPart G s ≤ G :=
  fun _ _ h => h.1

theorem upperPart_le (G : SimpleGraph V) (s : Set V) : upperPart G s ≤ G :=
  fun _ _ h => h.1

/-- The two parts partition all original edges. -/
theorem parts_sup (G : SimpleGraph V) (s : Set V) : lowerPart G s ⊔ upperPart G s = G := by
  classical
  ext u v
  simp only [SimpleGraph.sup_adj, lowerPart_adj, upperPart_adj]
  by_cases h : hasPre G s u v <;> simp [h]

omit [LinearOrder V] in
/-- Extract an unoriented complete `2 × 2` rectangle from a four-cycle in a
bipartite graph. -/
theorem rectangle_of_C4 (H : SimpleGraph V) (s : Set V)
    (hbip : H.IsBipartiteWith s sᶜ) (hc4 : cycleGraph 4 ⊑ H) :
    ∃ a a' b b', a ∈ s ∧ a' ∈ s ∧ b ∈ sᶜ ∧ b' ∈ sᶜ ∧
      a ≠ a' ∧ b ≠ b' ∧ H.Adj a b ∧ H.Adj a b' ∧ H.Adj a' b ∧ H.Adj a' b' := by
  obtain ⟨f⟩ := Erdos713C4Upper.K22_iso_cycle4.isContained.trans hc4
  have he (i j : Fin 2) : H.Adj (f (.inl i)) (f (.inr j)) := f.toHom.map_adj (by simp)
  have hl : f (.inl 0) ≠ f (.inl 1) := by
    intro h
    have := f.injective h
    simp at this
  have hr : f (.inr 0) ≠ f (.inr 1) := by
    intro h
    have := f.injective h
    simp at this
  rcases hbip.mem_of_adj (he 0 0) with ⟨hl0, hr0⟩ | ⟨hl0, hr0⟩
  · have hl1 := hbip.symm.mem_of_mem_adj hr0 (he 1 0).symm
    have hr1 := hbip.mem_of_mem_adj hl0 (he 0 1)
    exact ⟨f (.inl 0), f (.inl 1), f (.inr 0), f (.inr 1),
      hl0, hl1, hr0, hr1, hl, hr, he 0 0, he 0 1, he 1 0, he 1 1⟩
  · have hl1 := hbip.mem_of_mem_adj hr0 (he 1 0).symm
    have hr1 := hbip.symm.mem_of_mem_adj hl0 (he 0 1)
    exact ⟨f (.inr 0), f (.inr 1), f (.inl 0), f (.inl 1),
      hr0, hr1, hl0, hl1, hr, hl, (he 0 0).symm, (he 1 0).symm,
      (he 0 1).symm, (he 1 1).symm⟩

/-- The four vertices of the rectangle can be sorted independently in each
part, so the diagonals are strictly increasing. -/
theorem ordered_rectangle_of_C4 (H : SimpleGraph V) (s : Set V)
    (hbip : H.IsBipartiteWith s sᶜ) (hc4 : cycleGraph 4 ⊑ H) :
    ∃ a b a' b', a ∈ s ∧ a' ∈ s ∧ b ∈ sᶜ ∧ b' ∈ sᶜ ∧
      a < a' ∧ b < b' ∧ H.Adj a b ∧ H.Adj a b' ∧ H.Adj a' b ∧ H.Adj a' b' := by
  obtain ⟨a, a', b, b', ha, ha', hb, hb', hna, hnb, hab, hab', ha'b, ha'b'⟩ :=
    rectangle_of_C4 H s hbip hc4
  rcases lt_or_gt_of_ne hna with hla | hla <;> rcases lt_or_gt_of_ne hnb with hlb | hlb
  · exact ⟨a, b, a', b', ha, ha', hb, hb', hla, hlb, hab, hab', ha'b, ha'b'⟩
  · exact ⟨a, b', a', b, ha, ha', hb', hb, hla, hlb, hab', hab, ha'b', ha'b⟩
  · exact ⟨a', b, a, b', ha', ha, hb, hb', hla, hlb, ha'b, ha'b', hab, hab'⟩
  · exact ⟨a', b', a, b, ha', ha, hb', hb, hla, hlb, ha'b', ha'b, hab', hab⟩

omit [LinearOrder V] in
/-- Any subgraph of a graph with the displayed bipartition has the same
bipartition. -/
theorem bipartiteWith_of_le {G H : SimpleGraph V} {s : Set V}
    (h : G.IsBipartiteWith s sᶜ) (hle : H ≤ G) : H.IsBipartiteWith s sᶜ :=
  ⟨h.disjoint, by intro v w hadj; exact h.mem_of_adj (hle hadj)⟩

/-- Edges without predecessors cannot contain a four-cycle. -/
theorem lowerPart_C4_free (G : SimpleGraph V) (s : Set V)
    (hbip : G.IsBipartiteWith s sᶜ) : (cycleGraph 4).Free (lowerPart G s) := by
  intro hc4
  have hbip' := bipartiteWith_of_le hbip (lowerPart_le G s)
  obtain ⟨a, b, a', b', ha, ha', hb, hb', hla, hlb, hab, hab', ha'b, ha'b'⟩ :=
    ordered_rectangle_of_C4 (lowerPart G s) s hbip' hc4
  have hp : hasPredecessor G s a' b' :=
    ⟨a, b, ha, hb, hla, hlb, hab.1, hab'.1, ha'b.1⟩
  exact ha'b'.2 (Or.inl ⟨ha', hb', hp⟩)

/-- In a `C₆`-free bipartite graph the edges with predecessors also contain
no four-cycle: the predecessor plus the ordered rectangle would form a
six-cycle. -/
theorem upperPart_C4_free (G : SimpleGraph V) (s : Set V)
    (hbip : G.IsBipartiteWith s sᶜ) (h6 : (cycleGraph 6).Free G) :
    (cycleGraph 4).Free (upperPart G s) := by
  classical
  intro hc4
  have hbip' := bipartiteWith_of_le hbip (upperPart_le G s)
  obtain ⟨a, b, a', b', ha, ha', hb, hb', hla, hlb, hab, hab', ha'b, ha'b'⟩ :=
    ordered_rectangle_of_C4 (upperPart G s) s hbip' hc4
  have hp : hasPredecessor G s a b := by
    rcases hab.2 with h | h
    · exact h.2.2
    · exact ((show b ∉ s from hb) h.1).elim
  obtain ⟨a₀, b₀, ha₀, hb₀, hla₀, hlb₀, h₀₀, h₀b, hab₀⟩ := hp
  have hA₀A : a₀ ≠ a := ne_of_lt hla₀
  have hA₀A' : a₀ ≠ a' := ne_of_lt (lt_trans hla₀ hla)
  have hAA' : a ≠ a' := ne_of_lt hla
  have hB₀B : b₀ ≠ b := ne_of_lt hlb₀
  have hB₀B' : b₀ ≠ b' := ne_of_lt (lt_trans hlb₀ hlb)
  have hBB' : b ≠ b' := ne_of_lt hlb
  have hcross (x y : V) (hx : x ∈ s) (hy : y ∈ sᶜ) : x ≠ y := by
    intro he
    exact (show y ∉ s from hy) (he ▸ hx)
  have hA₀B₀ := hcross a₀ b₀ ha₀ hb₀
  have hA₀B := hcross a₀ b ha₀ hb
  have hA₀B' := hcross a₀ b' ha₀ hb'
  have hAB₀ := hcross a b₀ ha hb₀
  have hAB := hcross a b ha hb
  have hAB' := hcross a b' ha hb'
  have hA'B₀ := hcross a' b₀ ha' hb₀
  have hA'B := hcross a' b ha' hb
  have hA'B' := hcross a' b' ha' hb'
  apply h6
  apply Erdos713SixVertexGirth.cycle6_contained_of_hex G
    (a := a₀) (b := b₀) (c := a) (d := b') (e := a') (f := b)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact h₀₀
  · exact hab₀.symm
  · exact hab'.1
  · exact ha'b'.1.symm
  · exact ha'b.1
  · exact h₀b.symm

open scoped Classical in
/-- Each of the two pieces satisfies the girth-eight edge bound. -/
theorem bipartite_C6_free_edge_bound [Fintype V] (G : SimpleGraph V) (s : Set V)
    (hbip : G.IsBipartiteWith s sᶜ) (h6 : (cycleGraph 6).Free G) :
    G.edgeFinset.card ≤ 2 * (Fintype.card V * (Nat.nthRoot 3 (Fintype.card V) + 1)) := by
  classical
  have hl := lowerPart_le G s
  have hu := upperPart_le G s
  have h6l : (cycleGraph 6).Free (lowerPart G s) := fun h => h6 (h.trans (IsContained.of_le hl))
  have h6u : (cycleGraph 6).Free (upperPart G s) := fun h => h6 (h.trans (IsContained.of_le hu))
  have hel := Erdos713SixVertexGirth.edge_bound_nthRoot (lowerPart G s)
    (bipartiteWith_of_le hbip hl).isBipartite (lowerPart_C4_free G s hbip) h6l
  have heu := Erdos713SixVertexGirth.edge_bound_nthRoot (upperPart G s)
    (bipartiteWith_of_le hbip hu).isBipartite (upperPart_C4_free G s hbip h6) h6u
  have hunion : G.edgeFinset = (lowerPart G s).edgeFinset ∪ (upperPart G s).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        lowerPart_adj, upperPart_adj]
      by_cases h : hasPre G s u v <;> simp [h]
  have hsum : G.edgeFinset.card ≤ (lowerPart G s).edgeFinset.card + (upperPart G s).edgeFinset.card := by
    rw [hunion]
    exact Finset.card_union_le _ _
  omega

end Erdos713SixVertexC6Split
