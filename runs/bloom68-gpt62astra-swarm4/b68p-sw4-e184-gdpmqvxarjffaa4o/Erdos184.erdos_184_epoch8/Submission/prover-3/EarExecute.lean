import Submission.EarPlanDefs
import Submission.RouteMany
import Submission.RouteManySharp
import Submission.RingGlue
import Submission.BatchRing

/-!
# Executing an ear plan

Each gap of each ring *occurrence* gets its own job. The router supplies one
edge-disjoint family for the whole plan; the gluing theorem uses middle-list
separation only within each ring. Paid pieces need no routing.
-/

namespace EG.EarPlan
open Finset SimpleGraph

variable {V C : Type*}

/-- The gap after ear `i` in the ring at list position `b`. -/
abbrev JobIdx (p : EarPlan V C) := (b : Fin p.rings.length) × Fin (p.rings.get b).n

theorem card_jobIdx (p : EarPlan V C) : Fintype.card p.JobIdx = p.jobs := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  exact Fin.sum_univ_fun_getElem p.rings EarRing.n

variable [DecidableEq V]

/-- Use the ring's list position as its batch label. All vertices of that ring,
including the request's own endpoints, belong to the static interior ban. -/
def request (p : EarPlan V C) (H : Finset V) (i : p.JobIdx) : RouteJob V C :=
  let j := BatchRing.job (p.rings.get i.1) i.1.val i.2
  { j with ban := j.ban ∪ H }

theorem endpointLoad_request (p : EarPlan V C) (H : Finset V) (v : V) :
    RouteMany.endpointLoad (p.request H) univ v = p.load v := by
  rw [RouteMany.endpointLoad_eq_sum, Fintype.sum_sigma, load, ← Fin.sum_univ_fun_getElem]; rfl

/-- Taking a fiber of the batch label recovers exactly one ring, not every
occurrence of a ring with the same data. Out-of-range labels have empty fibers. -/
theorem card_request_batch (p : EarPlan V C) (H : Finset V) (b : ℕ) :
    (univ.filter fun i => (p.request H i).batch = b).card =
      if hb : b < p.rings.length then (p.rings.get ⟨b, hb⟩).n else 0 := by
  rw [card_filter, Fintype.sum_sigma]
  change (∑ a : Fin p.rings.length, ∑ _i : Fin (p.rings.get a).n, if a.val = b then 1 else 0) = _
  split
  next hb =>
    let k : Fin p.rings.length := ⟨b, hb⟩
    have h (a : Fin p.rings.length) : a.val = b ↔ a = k :=
      ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
    simp_rw [h, sum_ite_irrel]
    simp [k]
  next hb =>
    have h (a : Fin p.rings.length) : a.val ≠ b := fun he => hb (he ▸ a.isLt)
    simp [h]

private theorem ring_footprint {K : C → Finset V} (r : EarRing V C) (hg : r.Good K) :
    r.vertices.toFinset.card ≤ 3 * r.n := by
  calc
    _ ≤ r.vertices.length := List.toFinset_card_le _
    _ = ∑ i : Fin r.n, (r.ears i).word.length := by
      simp [EarRing.vertices, List.length_flatMap, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    _ ≤ ∑ _i : Fin r.n, 3 := sum_le_sum fun i _ => by
      have := (hg.2 i).1.2
      simp [Segment.word]; omega
    _ = _ := by simp [Nat.mul_comm]

/-- The path-witness API, with an optional extra static ban `H` on all interiors.
`H` need not be disjoint from the endpoints or contained in `S`. -/
theorem routeJobs (p : EarPlan V C) (H : Finset V) {G : SimpleGraph V} {S : Finset V}
    {K : C → Finset V} {R B L Λ D h : ℕ} (hplan : p.OK K R) (hK : ∀ c, K c ⊆ S)
    (hload : ∀ v, p.load v ≤ B) (hΛ : 0 < Λ) (hD : 2 * Λ + B ≤ D)
    (hroom : 3 * R + H.card + p.jobs * L / Λ + R * (L + 1) + 2 * D < h)
    (oracle : RouteMany.Oracle G S K L D h) :
    ∃ q : RouteMany.Paths G (p.request H), RouteMany.Solution G S K (p.request H) L Λ B q := by
  have hg (b : Fin p.rings.length) := hplan.good _ (p.rings.get_mem b)
  apply RouteMany.route_sharp G S K (p.request H) (R := R) (T := 3 * R + H.card) hK
    (fun i => ((hg i.1).2 i.2).2) (fun v => (p.endpointLoad_request H v).le.trans (hload v))
    ?_ ?_ hΛ hD (by rwa [card_jobIdx]) oracle
  · intro b
    rw [card_request_batch]
    split
    · exact hplan.small _ (p.rings.get_mem _)
    · exact Nat.zero_le _
  · intro i
    apply (card_union_le ..).trans
    exact Nat.add_le_add_right ((ring_footprint _ (hg i.1)).trans
      (Nat.mul_le_mul_left 3 (hplan.small _ (p.rings.get_mem i.1)))) _

omit [DecidableEq V] in
private theorem add_parts {E F : Multiset (Sym2 V)} {k l : ℕ} (hE : Part E k) (hF : Part F l) :
    Part (E + F) (k + l) := by
  obtain ⟨P, hp, he, hk⟩ := hE
  obtain ⟨Q, hq, hf, hl⟩ := hF
  refine ⟨P ++ Q, fun w hw => (List.mem_append.mp hw).elim (hp w) (hq w), ?_, ?_⟩
  · rw [List.flatMap_append, ← Multiset.coe_add, he, hf]
  · simpa only [List.length_append] using Nat.add_le_add hk hl

omit [DecidableEq V] in
private theorem sum_parts {ι : Type*} (A : Finset ι) (E : ι → Multiset (Sym2 V)) (k : ι → ℕ)
    (hp : ∀ i ∈ A, Part (E i) (k i)) : Part (∑ i ∈ A, E i) (∑ i ∈ A, k i) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | insert i A hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact add_parts (hp i (mem_insert_self ..)) (ih fun j hj => hp j (mem_insert_of_mem hj))

/-- Glue the rings, sum the connector edges over the dependent job index, then
append the already-paid legal pieces. The original edges are a *multiset*;
no disjointness between them and the new edges is needed. -/
theorem part_of_routes (p : EarPlan V C) {H S : Finset V} {G : SimpleGraph V} {K : C → Finset V}
    {R L Λ B : ℕ} (hplan : p.OK K R) {q : RouteMany.Paths G (p.request H)}
    (s : RouteMany.Solution G S K (p.request H) L Λ B q) :
    Part (p.edges + (RouteMany.usedEdges univ q).val) p.cost := by
  let E (b : Fin p.rings.length) := (p.rings.get b).edges +
    ∑ i : Fin (p.rings.get b).n, (↑(q ⟨b, i⟩).edges : Multiset (Sym2 V))
  have one (b : Fin p.rings.length) : Part (E b) 2 := by
    apply (p.rings.get b).part_glue_walks (hplan.good _ (p.rings.get_mem b)).1
      (G := fun _ => G) (fun i => q ⟨b, i⟩)
    · exact fun i => (s.paths ⟨b, i⟩).simple
    · intro i j hij
      exact s.mid_disjoint (i := ⟨b, i⟩) (j := ⟨b, j⟩) (sigma_mk_injective.ne hij) rfl
    · intro i v hv hmid
      exact disjoint_left.mp (s.mid_avoid ⟨b, i⟩) (List.mem_toFinset.mpr hmid)
        (mem_union_left _ (List.mem_toFinset.mpr hv))
  have rings : Part ((p.rings.map EarRing.edges).sum + (RouteMany.usedEdges univ q).val)
      (2 * p.rings.length) := by
    rw [← s.used_val, Fintype.sum_sigma, ← Fin.sum_univ_fun_getElem p.rings EarRing.edges,
      ← sum_add_distrib]
    simpa only [E, List.get_eq_getElem, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, Nat.mul_comm _ 2] using
      sum_parts univ E (fun _ => 2) (fun i _ => one i)
  rw [edges, cost, add_right_comm (p.rings.map EarRing.edges).sum]
  exact add_parts rings ⟨p.paid, hplan.legal, rfl, le_rfl⟩

/-- Execute a verified plan. `U` is the actual set of routed edges, all from
`G` and each internal to its job's region. The incidence bound holds at every
ambient vertex, not only on `S`. -/
theorem execute (p : EarPlan V C) {G : SimpleGraph V} {S : Finset V} {K : C → Finset V}
    {R B L Λ D h : ℕ} (hplan : p.OK K R) (hK : ∀ c, K c ⊆ S) (hload : ∀ v, p.load v ≤ B)
    (hΛ : 0 < Λ) (hD : 2 * Λ + B ≤ D)
    (hroom : 3 * R + p.jobs * L / Λ + R * (L + 1) + 2 * D < h)
    (oracle : RouteMany.Oracle G S K L D h) :
    ∃ U : Finset (Sym2 V), Part (p.edges + U.val) p.cost ∧ On S U ∧
      (∀ e ∈ U, e ∈ G.edgeSet ∧ ∃ c, e.toFinset ⊆ K c) ∧ U.card ≤ p.jobs * L ∧
      ∀ v, (U.filter fun e => v ∈ e).card ≤ 2 * Λ + B := by
  obtain ⟨q, s⟩ := p.routeJobs ∅ hplan hK hload hΛ hD
    (by simpa only [card_empty, Nat.add_zero] using hroom) oracle
  refine ⟨_, p.part_of_routes hplan s, s.on, ?_, ?_, s.incidence_le⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := RouteMany.mem_usedEdges.mp he
    exact ⟨(q i).edges_subset_edgeSet hi, (p.request ∅ i).region, fun _ hv =>
      (s.paths i).region _ (Walk.mem_support_of_mem_edges hi (Sym2.mem_toFinset.mp hv))⟩
  · simpa only [card_jobIdx] using s.edge_card

end EG.EarPlan
