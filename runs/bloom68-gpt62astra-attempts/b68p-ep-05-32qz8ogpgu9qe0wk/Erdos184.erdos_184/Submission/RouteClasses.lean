import Submission.RouteSpokes
import Submission.RouteCost

/-! # Route any finite collection of classes

The induction retains the actual oriented choices for every earlier class.
The next lift gets only fresh outgoing options, but its `Pay` certificate
is for actual (unoriented) edges.
-/
namespace EG184.Routing
open Finset

variable {l b : ℕ} {s : Scales l b} {m : Marks l} {a : Park l} {d : Batch s}
  {E : ES} {A : Block} {C : ℕ}

structure Routed (m : Marks l) (d : Batch s) (u : ColorIX s) (S : Spokes) : Prop
    extends Listed m d u S where
  paid : Pay (d.body u ∪ spokeE S) (fee m d u)

private lemma route_one (sep : ScaleSep) (lift : LiftClass) (hb : 64 ≤ b)
    (hm : MarkOK s m E A) (hd : BatchOK s m a d A C) {I : Finset (ColorIX s)}
    {L : ColorIX s → Spokes} (old : ∀ v ∈ I, Listed m d v (L v)) (u : ColorIX s) :
    ∃ S, Routed m d u S ∧ ∀ v ∈ I, Disjoint (spokeE S) (spokeE (L v)) := by
  obtain ⟨S,hS,hinj,hpay⟩ := lift (d.cls u) (labels m u.1) (lab m u.1) (fresh m I L) ((s.p u.1)^4)
    (pow_pos (price_pos hb u.1) _) (hd.smallSeg u) (hd.separate u)
    (fun _ hx => ⟨(lab_spec (hd.ends u hx)).1, fresh_avoids hm hd hx⟩)
    (fun _ hx _ hy hxy hlab => fresh_supply sep hb hm hd old hx hy hxy hlab)
  refine ⟨S, ?_, fun _ hv => fresh_disjoint hm old (fun z hz => (hS z hz).2) hv⟩
  exact {legal := fun z hz => ⟨(hS z hz).1,(mem_sdiff.mp (hS z hz).2).1⟩, tails := hinj, paid := hpay}

lemma route_family (sep : ScaleSep) (lift : LiftClass) (hb : 64 ≤ b)
    (hm : MarkOK s m E A) (hd : BatchOK s m a d A C) (I : Finset (ColorIX s)) :
    ∃ L : ColorIX s → Spokes, (∀ v ∈ I, Routed m d v (L v)) ∧
      (I : Set (ColorIX s)).PairwiseDisjoint (fun v => spokeE (L v)) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert u I hu ih =>
    obtain ⟨L,hL,hdis⟩ := ih
    obtain ⟨S,hS,hfresh⟩ := route_one sep lift hb hm hd (fun v hv => (hL v hv).toListed) u
    let L' := Function.update L u S
    have self : L' u = S := Function.update_self ..
    have keep (v) (hv : v ∈ I) : L' v = L v := Function.update_of_ne (ne_of_mem_of_not_mem hv hu) ..
    refine ⟨L', ?_, ?_⟩
    · intro v hv; rcases mem_insert.mp hv with rfl | hv
      · rw [self]; exact hS
      · rw [keep v hv]; exact hL v hv
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      constructor
      · intro v hv w hw hne
        change Disjoint (spokeE (L' v)) (spokeE (L' w))
        rw [keep v hv, keep w hw]; exact hdis hv hw hne
      · intro v hv _
        rw [self, keep v hv]; exact hfresh v hv

end EG184.Routing
