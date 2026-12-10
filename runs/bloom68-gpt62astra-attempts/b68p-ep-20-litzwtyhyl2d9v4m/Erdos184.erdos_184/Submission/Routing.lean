import Submission.Base
import Submission.RoutingCycle

/-! # Closing a partition of the red edges by disjoint cycles

Reserve all port edges before routing. When closing a new path, block the
connectors already built. Their congestion at class vertices is small, and
none uses any port reserved for the new path. The resulting cycles include
the entire red edge set and cost just one unit per path.
-/
namespace EG184
open scoped Classical

namespace Routing
open Finset

variable {V : Type*} [LinearOrder V] {E : Edges V} {K X : Finset V} {b : ℕ}
variable {c : Classes E K X b} {r : Ports c} {P : PathPartition (inside E r.red)}

namespace Reservation
variable (A : Reservation r P)

/-- Greedily build a family of pairwise edge-disjoint simple connectors. -/
private theorem route_all (hb : 10000 ≤ b) (h : On E K) (hend : ∀ v, (P.paths.filter (endAt v)).card ≤ 100)
    (S : Finset (List V)) (hS : S ⊆ P.paths) :
    ∃ F : List V → Edges V, (∀ p ∈ S, A.Connector p (F p)) ∧ (S : Set (List V)).PairwiseDisjoint F := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | insert p S hp ih =>
    obtain ⟨hp',hS'⟩ := insert_subset_iff.mp hS
    obtain ⟨F,hF,hd⟩ := ih hS'
    let D := S.biUnion F
    have hdeg (v : V) (hv : v ∈ groups c) : (nbr D K v).card ≤ (100 + b^405)*2 :=
      A.blocked_degree hend hS' (fun q hq _ he => A.available_anchor h hv ((hF q hq).allowed he))
        (fun q hq => (hF q hq).degree v)
    have hne (q : List V) (hq : q ∈ S) : q ≠ p := fun h => hp (h ▸ hq)
    have hfree : Disjoint (A.edges p) D := (disjoint_biUnion_right ..).mpr fun q hq =>
      Disjoint.mono_right (hF q hq).allowed (A.reserved_disjoint hp' (hS' hq) (hne q hq).symm)
    obtain ⟨B,hB,hBD⟩ := A.build_connector hb h hp' hdeg hfree
    let F' := Function.update F p B
    have hfp : F' p = B := Function.update_self ..
    have hfq (q : List V) (hq : q ∈ S) : F' q = F q := Function.update_of_ne (hne q hq) ..
    refine ⟨F',?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · rwa [hfp]
      · rw [hfq q hq]; exact hF q hq
    · rw [coe_insert]
      apply Set.PairwiseDisjoint.insert
      · intro q hq t ht hn
        change Disjoint (F' q) (F' t)
        rw [hfq q hq,hfq t ht]
        exact hd hq ht hn
      · intro q hq _
        rw [hfp,hfq q hq]
        exact Disjoint.mono_right (subset_biUnion_of_mem F hq) hBD

end Reservation

private theorem pack_family {I : Type*} (S : Finset I) (B : I → Edges V)
    (hc : ∀ i ∈ S, Pack (B i) 1) (hd : (S : Set I).PairwiseDisjoint B) : Pack (S.biUnion B) S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Pack.empty (V := V))
  | insert p S hp ih =>
    have rem := ih (fun i hi => hc i (mem_insert_of_mem hi))
      (fun _ hi _ hj hn => hd (mem_insert_of_mem hi) (mem_insert_of_mem hj) hn)
    have hnew := hc p (mem_insert_self ..)
    have hdis : Disjoint (B p) (S.biUnion B) := (disjoint_biUnion_right ..).mpr fun q hq =>
      hd (mem_insert_self ..) (mem_insert_of_mem hq) (fun he => hp (he ▸ hq))
    simpa only [biUnion_insert,card_insert_of_notMem hp,Nat.add_comm 1] using Pack.union hnew rem hdis

theorem close_with_reservation (A : Reservation r P) (hb : 10000 ≤ b) (h : On E K)
    (hc : P.paths.card ≤ 100 * K.card) (hend : ∀ v, (P.paths.filter (endAt v)).card ≤ 100) :
    ∃ C : Edges V, inside E r.red ⊆ C ∧ C ⊆ E ∧ Pack C (100 * K.card) := by
  obtain ⟨F,hF,hd⟩ := A.route_all hb h hend P.paths Subset.rfl
  let B (p : List V) := pathEdges p ∪ F p
  have cross {p q : List V} (hp : p ∈ P.paths) (hq : q ∈ P.paths) : Disjoint (pathEdges p) (F q) :=
    Disjoint.mono (red_edges hp) (hF q hq).allowed A.red_disjoint_available
  have pair : (P.paths : Set (List V)).PairwiseDisjoint B := by
    intro p hp q hq hn
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨P.disj hp hq hn,cross hp hq⟩,
      disjoint_union_right.mpr ⟨(cross hq hp).symm,hd hp hq hn⟩⟩
  refine ⟨P.paths.biUnion B,?_,?_,(pack_family P.paths B (fun p hp => (hF p hp).pack) pair).weaken hc⟩
  · exact P.covers.ge.trans (biUnion_mono fun p _ => subset_union_left)
  · apply biUnion_subset.mpr
    intro p hp
    exact union_subset ((red_edges hp).trans (filter_subset ..)) ((hF p hp).allowed.trans A.available_sub)

end Routing

-- The quantitative hypotheses on the ambient set are part of the interface;
-- once the classes and ports have been given, they are no longer needed.
set_option linter.unusedVariables false in
/-- Close every path of the red partition, with fresh ports and class links. -/
theorem close_red {V : Type*} [Fintype V] [LinearOrder V] {E : Edges V} {K X : Finset V} {b : ℕ}
    (hb : 10000 ≤ b) (hl : b^1000 ≤ K.card) (hu : K.card ≤ b^1001) (h : On E K) (hx : X ⊆ K)
    (c : Classes E K X b) (r : Ports c) (P : PathPartition (inside E r.red))
    (hc : P.paths.card ≤ 100*K.card) (hend : ∀ v, (P.paths.filter (fun p => endAt v p)).card ≤ 100) :
    ∃ C : Edges V, inside E r.red ⊆ C ∧ C ⊆ E ∧ Pack C (100*K.card) := by
  obtain ⟨A⟩ := Routing.reservation_exists (P := P) hc
  exact Routing.close_with_reservation A hb h hc hend

end EG184
