import Submission.BulkPost
import Submission.DenseAssembly
import Submission.StickSchedule

/-! Bundled bulk schedule with call-back from simultaneous core routes to its partial
cycle decomposition. -/

namespace Erdos184.BulkPost
open SimpleGraph Erdos184.MatchingBins Erdos184.PortalPair Erdos184.DenseAssembly
open scoped Classical

variable {X C P V : Type*} {cross : Finset (X × C)} {home : C → P}
  (B : Pairing home cross) (G : SimpleGraph V) (vert : X ⊕ C ≃ V)
  (hadj : ∀ p ∈ cross, G.Adj (vert (.inl p.1)) (vert (.inr p.2)))

/-- The router-facing data and the exact decomposition promised for routed sticks. -/
structure Prepared [Fintype V] (d L : ℕ) where
  /-- A bin is a simple cycle after routing, even when it has just one stick. -/
  f : B.sticks → Fin (3*d + B.sticks.card/L + 1)
  src : B.sticks → V
  dst : B.sticks → V
  avoid : B.sticks → Finset V
  src_core : ∀ i, ∃ c : C, src i = vert (.inr c)
  dst_core : ∀ i, ∃ c : C, dst i = vert (.inr c)
  batch_cap : ∀ i, (Finset.univ.filter fun j ↦ f j = f i).card ≤ L
  end_cap : ∀ v : V, (Finset.univ.filter fun i ↦ v = src i ∨ v = dst i).card ≤ d
  ban_cap : ∀ i, (avoid i).card ≤ 3*L
  finish : ∀ (Q : ∀ i, G.Walk (src i) (dst i)),
    (∀ i, (Q i).IsPath) → (∀ i, ∀ z ∈ (Q i).support, ∃ c : C, z = vert (.inr c)) →
    (Pairwise fun i j ↦ Disjoint (Q i).edges.toFinset (Q j).edges.toFinset) →
    (∀ i, Disjoint (middle (Q i)) (avoid i)) →
    (∀ i j, i ≠ j → f i = f j → Disjoint (middle (Q i)) (Q j).support.toFinset) →
    Pack G (Pairing.crossEdge vert '' (↑(B.sticks.biUnion Stick.edges) : Set (X × C)) ∪ ⋃ i, (Q i).edgeSet)
      (3*d + B.sticks.card/L + 1)

private lemma pack_of_costLE {V : Type*} [Fintype V] {H G : SimpleGraph V} (h : H ≤ G)
    {k : ℕ} (hk : Partition.CostLE H k) : Pack G H.edgeSet k := by
  have hh := Pack.ofCostLE (Hom.ofLE h) (Function.injective_id) hk
  change Pack G (Sym2.map id '' H.edgeSet) k at hh
  simpa using hh

include hadj in
theorem prepare_scheduled [Fintype V] {d L : ℕ}
    (f : B.sticks → Fin (3*d + B.sticks.card/L + 1))
    (avoid : B.sticks → Finset V)
    (hmatch : ∀ i j, i ≠ j → f i = f j → Disjoint i.1.verts j.1.verts)
    (hban : ∀ i j, f i = f j → ∀ s ∈ j.1.verts, vert s ∈ avoid i)
    (hsize : ∀ i, (Finset.univ.filter fun j ↦ f j = f i).card ≤ L)
    (hload : ∀ v : V, (Finset.univ.filter fun i : B.sticks ↦
          v = vert (.inr i.1.snd) ∨ v = vert (.inr ((next f i).1.fst))).card ≤ d)
    (hcap : ∀ i, (avoid i).card ≤ 3*L) : Nonempty (Prepared B G vert d L) := by
  classical
  refine ⟨⟨f, (fun i ↦ vert (.inr i.1.snd)), (fun i ↦ vert (.inr ((next f i).1.fst))), avoid,
      (fun i ↦ ⟨_,rfl⟩), (fun i ↦ ⟨_,rfl⟩), hsize, hload, hcap, ?_⟩⟩
  intro Q hp hc hu ha hs
  obtain ⟨H, hle, heq, hcost⟩ := bulk_of_routes B G vert hadj f hmatch avoid hban Q hp hc hu ha hs
  rw [← heq]
  simpa only [Fintype.card_fin] using pack_of_costLE hle hcost

include hadj in
/-- Starting from just the pairing, the geometry and the two one-sided degree bounds, produce
all stick demands, with a callback converting any routing into the required pack. -/
theorem prepare_bulk [Fintype V] {d L : ℕ}
    (hL : 0 < L) (hx : ∀ x, (cross.filter fun e ↦ e.1 = x).card ≤ d)
    (hc : ∀ c, (cross.filter fun e ↦ e.2 = c).card ≤ d) : Nonempty (Prepared B G vert d L) := by
  classical
  obtain ⟨s⟩ := B.exists_schedule hL hx hc
  refine prepare_scheduled B G vert hadj s.bin (s.avoid vert) s.disj ?_ s.batch_bound
      (s.demand_load vert) (fun i ↦ ?_)
  · intro i j hf w hw
    exact s.in_avoid vert i j hf.symm (by simpa using hw)
  · simpa [Nat.mul_comm] using s.avoid_card vert i

end Erdos184.BulkPost
