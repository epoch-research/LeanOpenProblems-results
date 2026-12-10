import Submission.EG184.Jobs
import Submission.EG184.ProxyPieces

/-!
# Exact proxy lifting (before routing)

`EG184.proxy_lift` partitions the real edges into an already payable multiset and
singleton jobs. It spends at most the proxy optimum, counting one unit per pending
job. `Proxy.lift_optimal` gives the underlying endpoint **submultiset** certificate.
No connector edges are chosen or charged here.
-/

open SimpleGraph

namespace EG184

variable {V W : Type*}

namespace Proxy

private theorem edges_cons (j : Job V) (js : List (Job V)) :
    jobEdges (j :: js) = j.edges + jobEdges js := by
  simp only [jobEdges, ← Multiset.cons_coe, Multiset.cons_bind]

private theorem ends_cons (j : Job V) (js : List (Job V)) :
    jobEnds (j :: js) = j.ends + jobEnds js := by
  simp only [jobEnds, ← Multiset.cons_coe, Multiset.cons_bind]

/-- Sum the piece certificates, using the same partition for the edge ledger and
the tag ledger. An ordinary block may discard its incident tags, never add any. -/
private theorem collect (f : W → V) (a : W → Option V) (L : Finset V)
    (d : Multiset (Multiset (Sym2 (Option W))))
    (pieces : ∀ z ∈ d, Lifted L (z.filterMap (liftEdge f a)) (z.filterMap (incidentTag a))) :
    ∃ (b : Multiset (Sym2 V)) (js : List (Job V)),
      b + jobEdges js = d.join.filterMap (liftEdge f a) ∧ cost b + js.length ≤ d.card ∧
      (∀ j ∈ js, j.segs.length = 1 ∧ j.Fits L ∧ ∀ s ∈ j.segs, 3 ≤ s.walk.length) ∧
      jobEnds js ≤ d.join.filterMap (incidentTag a) := by
  induction d using Multiset.induction with
  | empty => exact ⟨0, [], rfl, cost_le_card 0, by simp, le_rfl⟩
  | cons z d ih =>
    obtain ⟨b,js,he,hc,hj,ht⟩ := ih (fun t h ↦ pieces t (Multiset.mem_cons_of_mem h))
    simp only [Multiset.join_cons, Multiset.filterMap_add, Multiset.card_cons]
    rcases pieces z (Multiset.mem_cons_self ..) with hb | ⟨j,hE,hT,hk,hfit,hlong⟩
    · refine ⟨z.filterMap (liftEdge f a) + b, js, ?_, ?_, hj, ht.trans (Multiset.le_add_left ..)⟩
      · rw [add_assoc, he]
      · have := cost_block_le_one hb
        have := cost_add_le (z.filterMap (liftEdge f a)) b
        omega
    · refine ⟨b, j::js, ?_, ?_, List.forall_mem_cons.mpr ⟨⟨hk,hfit,hlong⟩,hj⟩, ?_⟩
      · rw [edges_cons, hE, ← he]; ac_rfl
      · simp only [List.length_cons]; omega
      · rw [ends_cons, hT]; exact add_le_add le_rfl ht

open Classical in
/-- Lift an attained minimum. Each segment has length at least three, and the
endpoint allowance is valid as a submultiset even if tags at different exterior
vertices have equal values. -/
theorem lift_optimal [Fintype W] (H : SimpleGraph W) (f : W → V) (hf : Function.Injective f)
    (L : Finset V) (outside : ∀ w, f w ∉ L) (a : W → Option V)
    (tagged : ∀ w x, a w = some x → x ∈ L) :
    ∃ (b : Multiset (Sym2 V)) (js : List (Job V)),
      b + jobEdges js = H.edgeFinset.val.map (Sym2.map f) + tagEdges f a ∧
      cost b + js.length ≤ q (proxy H a) ∧
      (∀ j ∈ js, j.segs.length = 1 ∧ j.Fits L ∧ ∀ s ∈ j.segs, 3 ≤ s.walk.length) ∧
      jobEnds js ≤ tagList a := by
  classical
  obtain ⟨d, hd, he, hc⟩ := cost_bound (proxy H a).edgeFinset.val
  have supp (z) (hz : z ∈ d) (e) (hz' : e ∈ z) : e ∈ (proxy H a).edgeSet := by
    have hm : e ∈ d.join := Multiset.mem_join.mpr ⟨z, hz, hz'⟩
    rwa [he, Finset.mem_val, mem_edgeFinset] at hm
  obtain ⟨b,js,hE,hcost,hjs,hT⟩ := collect f a L d fun z hz ↦
    lift_block H f hf L outside a tagged (hd z hz) (supp z hz)
  obtain ⟨edges,tags⟩ := edge_ledgers H f a
  rw [he, edges] at hE
  rw [he, tags] at hT
  exact ⟨b,js,hE,hcost.trans (by rwa [q_eq_cost_edgeFinset]),hjs,hT⟩

/-- Each segment contributes two ends, counted with multiplicity. -/
private theorem card_jobEnds (js : List (Job V)) : (jobEnds js).card = 2 * jobSize js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have one : j.ends.card = j.segs.length + j.segs.length := by simp [Job.ends]
    rw [ends_cons, Multiset.card_add, one, ih]
    change _ = 2 * (j.segs.length + jobSize js)
    omega

end Proxy

open Classical in
/-- Exact lifting of the proxy partition: `b` is payable without any routing, and
each pending job is a single segment fitted to `L`. Neither the edge identity nor
the endpoint inequality forgets multiplicities. -/
theorem proxy_lift [Fintype W] (H : SimpleGraph W) (f : W → V) (hf : Function.Injective f)
    (L : Finset V) (disj : Disjoint (L : Set V) (Set.range f)) (a : W → Option V)
    (tagged : ∀ w x, a w = some x → x ∈ L) :
    ∃ (b : Multiset (Sym2 V)) (js : List (Job V)),
      b + jobEdges js = H.edgeFinset.val.map (Sym2.map f) + tagEdges f a ∧
      cost b + js.length ≤ q (proxy H a) ∧
      (∀ j ∈ js, j.segs.length = 1 ∧ j.Fits L) ∧ jobSize js ≤ (tagList a).card ∧
      ∀ v, (jobEnds js).count v ≤ (tagList a).count v := by
  classical
  have outside (w : W) : f w ∉ L := fun h ↦ Set.disjoint_left.mp disj h ⟨w,rfl⟩
  obtain ⟨b,js,hE,hc,hj,ht⟩ := Proxy.lift_optimal H f hf L outside a tagged
  refine ⟨b,js,hE,hc,fun j h ↦ ⟨(hj j h).1,(hj j h).2.1⟩, ?_, Multiset.le_iff_count.mp ht⟩
  have h := Multiset.card_le_card ht
  rw [Proxy.card_jobEnds] at h
  omega

end EG184
