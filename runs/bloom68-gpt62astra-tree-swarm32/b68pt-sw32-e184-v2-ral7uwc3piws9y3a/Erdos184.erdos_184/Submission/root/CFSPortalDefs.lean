import Submission.DenseIface

/-! # Edges available in an ordered pair of clusters -/

namespace Erdos184.CFS
open SimpleGraph EG184
open scoped Classical

noncomputable def portalPairs {V : Type*} [Fintype V] {k : ℕ} (G : SimpleGraph V) (bad : Finset V)
    (cl : V → Fin k) (i j : Fin k) : Finset (V × V) :=
  Finset.univ.filter fun z ↦ i < j ∧ cl z.1 = i ∧ cl z.2 = j ∧ G.Adj z.1 z.2 ∧ z.1 ∉ bad ∧ z.2 ∉ bad

noncomputable def portalOptions {V : Type*} [Fintype V] {k : ℕ} (G : SimpleGraph V) (bad : Finset V)
    (col : V → Fin 5) (cl : V → Fin k) (a : PortalKey k) : Finset (V × V) :=
  (portalPairs G bad cl a.2.1 a.2.2).filter (fun z ↦ (col z.1 = a.1 + 1 ∧ col z.2 = a.1 + 2) ∨
    (col z.1 = a.1 + 2 ∧ col z.2 = a.1 + 1))

end Erdos184.CFS
