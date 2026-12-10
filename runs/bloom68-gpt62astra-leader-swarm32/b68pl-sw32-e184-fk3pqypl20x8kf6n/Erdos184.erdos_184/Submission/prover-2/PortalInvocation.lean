import Submission.Assembly
import Submission.PortalLift

/-! # Dense-core recursion interface: one route per piece visiting the portal -/

namespace Erdos184.Portal
open SimpleGraph Erdos184.Partition

variable {V R : Type*} [Fintype V] [Fintype R] {G : SimpleGraph V} {H : SimpleGraph R}

namespace Realization
variable (f : Realization H G)

/-- Decomposing the reduced graph of cost `k` gives a finite list of independent route
demands; both ends inject into the incidences at the portal. Once the demands are filled
with edge-disjoint internal simple paths, their union with all the genuine links has cost
at most the *same* `k`. A path with identical endpoints is allowed (the nil path). -/
theorem invokePortal {k : ℕ} (h : CostLE H k) :
    ∃ (m : ℕ) (endInc : Fin m × Bool ↪ {d : H.Dart // d.fst = f.hub}),
    ∀ (w : ∀ i : Fin m, G.Walk (f.tip (endInc (i,false)).val) (f.tip (endInc (i,true)).val)),
      (∀ i, (w i).IsPath) → (∀ i x, x ∈ (w i).support → f.proj x = f.hub) →
      (Pairwise fun i j ↦ Disjoint (w i).edgeSet (w j).edgeSet) →
      ∃ K : SimpleGraph V, K.edgeSet = f.linkSet ∪ ⋃ i, (w i).edgeSet ∧ CostLE K k := by
  classical
  obtain ⟨D,hgood,hdec,hcount⟩ := h
  obtain ⟨P,dis,cov⟩ := Packet.family_of_decomposition (hD := fun S hS ↦ by
    rcases hgood S hS with ⟨hc,hr⟩ | h1
    · exact Or.inl ⟨hc,by convert! hr using 1⟩
    · exact Or.inr (by convert! h1 using 1)) hdec
  let Q := f.Q P
  let a := Fintype.equivFin Q
  let b := Packet.demandEnds P f.hub dis
  let ends := (a.symm.prodCongr (Equiv.refl Bool)).toEmbedding.trans b
  refine ⟨Fintype.card Q,ends,?_⟩
  intro w hp hs hw
  let w' (q : f.Q P) : G.Walk (f.src P q) (f.dst P q) :=
    (w (a q)).copy (by simp [ends,b,a]; rfl) (by simp [ends,b,a]; rfl)
  have w'edges (q : Q) : (w' q).edgeSet = (w (a q)).edgeSet := by simp [w']
  have hr (q : Q) : (w' q).IsPath := by simpa [w'] using hp (a q)
  have hr' (q : Q) (x : V) (hx : x ∈ (w' q).support) : f.proj x = f.hub :=
    hs _ x (by simpa [w'] using hx)
  have hw' : Pairwise fun i j ↦ Disjoint (w' i).edgeSet (w' j).edgeSet := by
    intro i j hij
    simpa only [w'edges] using hw (a.injective.ne hij)
  obtain ⟨T,dt,cu⟩ := f.liftFamily P w' dis cov hr hr' hw'
  let K := fromEdgeSet (⋃ i, (T i).edgeSet)
  have hK : (⋃ i, (T i).edgeSet) = K.edgeSet := by
    rw [show K = _ from rfl, edgeSet_fromEdgeSet]
    ext e
    constructor
    · intro he
      refine ⟨he,?_⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
      exact G.not_isDiag_of_mem_edgeSet ((T i).edgeSet_sub hi)
    · exact fun he ↦ he.1
  use K
  constructor
  · rw [←hK,cu]
    congr 1
    ext e
    simp only [Set.mem_iUnion, w'edges]
    refine ⟨fun ⟨q,hq⟩ ↦ ⟨a q,hq⟩,?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨q,rfl⟩ := a.surjective i
    exact ⟨q,hi⟩
  · obtain ⟨D',hd',hdec',hb'⟩ := Trace.assemble T K dt hK
    refine ⟨D',?_,hdec', hb'.trans (by simpa using hcount)⟩
    intro S hS
    rcases hd' S hS with ⟨hc,hr⟩ | h1
    · exact Or.inl ⟨hc,by convert! hr using 1⟩
    · exact Or.inr (by convert! h1 using 1)

end Realization
end Erdos184.Portal
