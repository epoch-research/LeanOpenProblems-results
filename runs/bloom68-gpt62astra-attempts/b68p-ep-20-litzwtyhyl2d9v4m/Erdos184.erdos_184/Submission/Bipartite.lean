import Submission.Base
import Submission.BPParity
import Submission.BPLayout
import Submission.BPCircuits

/-! # Linear cycle-and-edge packing of a bipartite graph

The even core has a routing with at most `|K|` descending transitions.
Splitting its orbits gives a packing of the core with that cost. The at
most `|K|` remaining edges are used singly.
-/

namespace EG184
open Finset

private theorem bp_singles {V : Type*} [DecidableEq V] (S : Edges V) : Pack S S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Pack.empty (V := V))
  | @insert e T he ih =>
    have single : Pack {e} 1 := Sym2.inductionOn e (fun a b => Pack.single a b)
    simpa [he, Nat.add_comm] using Pack.union single ih (disjoint_singleton_left.mpr he)

/-- Partition the edges of a bipartite simple graph into linearly many
simple cycles and single edges. -/
theorem bipartite_pack {V : Type*} [Fintype V] [LinearOrder V] (E : Edges V) (K A : Finset V)
    (h : On E K) (hb : ∀ u v, s(u,v) ∈ E → (u ∈ A ↔ v ∉ A)) : Pack E (10*K.card) := by
  classical
  obtain ⟨G,sub,hrem,hpar⟩ := BP.even_core E K
  have hG : On G K := fun u v he => h u v (sub he)
  have ev (v : V) : (nbr G K v).card % 2 = 0 := by
    by_cases hv : v ∈ K
    · exact hpar v hv
    · have hem : nbr G K v = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
        hv (hG v w (mem_filter.mp hw).2).1
      simp [hem]
  obtain ⟨src,dst,P,inj,covers,conn,bound⟩ := BP.ordered_routing hG ev
  have side (a) : src a ∈ A ↔ dst a ∉ A := hb _ _ (sub (covers ▸ mem_image_of_mem _ (mem_univ a)))
  have core := BP.permutation_pack src dst P A inj side conn
  rw [covers] at core
  have hd : Disjoint (E \ G) G := disjoint_left.mpr fun _ ht hg => (mem_sdiff.mp ht).2 hg
  have all := Pack.union (bp_singles (E \ G)) core hd
  rw [sdiff_union_of_subset sub] at all
  exact all.weaken (by omega)

end EG184
