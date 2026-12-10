import FormalConjecturesUtil

/-!
# Finite certificates of dense overlapping petals in a forbidden graph

Each petal has `B` interior vertices, indexed independently over the petal labels `L`.
The `A` root vertices are shared by all petals. The `C` distinguished edges per petal
must be distinct globally, but their incidences need not be identical across petals.
-/

namespace Erdos571

abbrev site {L A B : Type} (i : L) : A ⊕ B → A ⊕ (L × B) :=
  Sum.map id (Prod.mk i)

structure Blocks {V : Type} (G : SimpleGraph V) (L A B C : Type) where
  label : (A ⊕ (L × B)) ↪ V
  u : L → C → A ⊕ B
  v : L → C → A ⊕ B
  adj : ∀ i j, G.Adj (label (site i (u i j))) (label (site i (v i j)))
  edge_inj : Function.Injective (fun ij : L × C =>
    s(label (site ij.1 (u ij.1 ij.2)), label (site ij.1 (v ij.1 ij.2))))

namespace Blocks

variable {V W L A B C : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Transport the certificate into any graph containing an injected copy. -/
def map (b : Blocks G L A B C) (f : G.Copy H) : Blocks H L A B C where
  label := b.label.trans f.toEmbedding
  u := b.u
  v := b.v
  adj i j := f.toHom.map_adj (b.adj i j)
  edge_inj := by
    intro i j he
    apply b.edge_inj
    rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨f.injective hu,f.injective hv⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨f.injective hu,f.injective hv⟩)

end Blocks
end Erdos571
