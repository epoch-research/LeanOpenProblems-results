import Submission.Graph.Routes

/-!
# Deterministic routing of a list of requests

`route_many` is independent of expanders and banks. It requires a one-request
oracle tolerating previously used edges of maximum degree `2*T + P` and up to
`requests.length * L / T` extra forbidden vertices. Here `P` bounds terminal
occurrences, `T > 0` is the internal-visit cap, and `L` bounds path length.
`route_many_banks` discharges this oracle using `BankRouter`; the part, bank,
reserve and ordinary forbidden set can all differ between requests.

`Batch.cons` is the individual online update (newest assignment first). The
list theorem preserves the request list including order and multiplicities.
-/

namespace CyclePartition.Routes

open Finset

/-- A request specifies allowable edges and allowable *internal* vertices. -/
structure Request where
  x : ℕ
  y : ℕ
  reserve : Edges
  inside : Vertices

/-- A request together with its assigned list of internal vertices. -/
structure Routed where
  req : Request
  middle : List ℕ

/-- The unordered edges of the full vertex list. -/
def Routed.edges (p : Routed) : Edges := pathEdges (p.req.x :: (p.middle ++ [p.req.y]))

/-- Total number of appearances as a terminal, counting multiplicity. -/
def terminalLoad (qs : List Request) (v : ℕ) : ℕ :=
  (qs.flatMap fun q => [q.x, q.y]).count v

/-- Concatenate the internal lists, retaining multiplicity of visits. -/
def visits (ps : List Routed) : List ℕ := ps.flatMap Routed.middle

/-- Total number of internal visits to `v`. -/
def internalLoad (ps : List Routed) (v : ℕ) : ℕ := (visits ps).count v

/-- The edges occupied by a list of assigned paths. -/
def used : List Routed → Edges
  | [] => ∅
  | p :: ps => p.edges ∪ used ps

/-- All used edges incident to a vertex (including any outside a given part). -/
def incident (E : Edges) (v : ℕ) : Edges := E.filter fun e => v ∈ e

/-- For positive `T`, exactly the vertices which have already had `T` or more
internal visits. Restricting the filter to actual visits makes the set finite. -/
def saturated (ps : List Routed) (T : ℕ) : Vertices :=
  (visits ps).toFinset.filter fun v => T ≤ internalLoad ps v

/-- A batch certificate has one assignment per request, fresh edges between
assignments, the prescribed length bound and the global internal-load cap. -/
structure Batch (qs : List Request) (ps : List Routed) (L T : ℕ) : Prop where
  requests : ps.map Routed.req = qs
  paths : ∀ p ∈ ps, IsRoute p.req.reserve p.req.inside p.req.x p.req.y p.middle ∧
    p.middle.length + 1 ≤ L
  disjoint : ps.Pairwise fun a b => Disjoint a.edges b.edges
  load : ∀ v, internalLoad ps v ≤ T

private theorem incident_union (E F : Edges) (v : ℕ) :
    incident (E ∪ F) v = incident E v ∪ incident F v := filter_union ..

private theorem single_charge (x y v : ℕ) :
    (incident {s(x,y)} v).card ≤ [x,y].count v := by
  by_cases hx : x = v <;> by_cases hy : y = v <;>
    simp_all [incident, filter_singleton, Sym2.mem_iff, eq_comm]

/-- Charge the ends of each edge separately: one charge per terminal, two per
internal occurrence. This inequality does not even require simplicity. -/
theorem path_degree_le (x y v : ℕ) (m : List ℕ) :
    (incident (pathEdges (x :: (m ++ [y]))) v).card ≤ [x,y].count v + 2*m.count v := by
  induction m generalizing x with
  | nil => simpa [pathEdges] using single_charge x y v
  | cons z l ih =>
    have he : pathEdges (x :: ((z :: l) ++ [y])) = {s(x,z)} ∪ pathEdges (z :: (l ++ [y])) := by
      simp [pathEdges]
    rw [he, incident_union]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (single_charge x z v) (ih z)).trans
    simp only [List.count_cons, List.count_nil]
    omega

/-- Global degree accounting in terms of actual path lists. -/
theorem used_degree_le (ps : List Routed) (v : ℕ) :
    (incident (used ps) v).card ≤ terminalLoad (ps.map Routed.req) v + 2*internalLoad ps v := by
  induction ps with
  | nil => simp [used, incident, terminalLoad, internalLoad, visits]
  | cons p ps ih =>
    rw [used, incident_union]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (path_degree_le p.req.x p.req.y v p.middle) ih).trans
    change _ ≤ ([p.req.x,p.req.y] ++ _).count v + 2*(p.middle ++ _).count v
    rw [List.count_append, List.count_append]
    change _ ≤ [p.req.x,p.req.y].count v + terminalLoad (ps.map Routed.req) v +
      2*(p.middle.count v + internalLoad ps v)
    omega

private theorem sub_used {p : Routed} {ps : List Routed} (h : p ∈ ps) : p.edges ⊆ used ps := by
  induction ps with
  | nil => simp at h
  | cons a ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

/-- The deterministic saturation (Markov) bound using the *actual* total
internal length so far, rather than just the worst-case bound. -/
theorem saturated_mul_le (ps : List Routed) (T : ℕ) :
    (saturated ps T).card * T ≤ (visits ps).length := by
  calc (saturated ps T).card * T = ∑ _v ∈ saturated ps T, T := by simp
    _ ≤ ∑ v ∈ saturated ps T, internalLoad ps v := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ v ∈ (visits ps).toFinset, internalLoad ps v := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := by simp [internalLoad]

theorem mem_saturated {ps : List Routed} {T v : ℕ} (hT : 0 < T) :
    v ∈ saturated ps T ↔ T ≤ internalLoad ps v := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp (hT.trans_le h)), h⟩

private theorem visits_length_add (ps : List Routed) (L : ℕ)
    (h : ∀ p ∈ ps, p.middle.length + 1 ≤ L) : (visits ps).length + ps.length ≤ ps.length * L := by
  induction ps with
  | nil => simp [visits]
  | cons p ps ih =>
    have hh := h p (List.mem_cons_self ..)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change (p.middle ++ visits ps).length + (p :: ps).length ≤ (p :: ps).length * L
    rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The sum of path lengths (internal length plus one edge per request). -/
theorem Batch.total_length {qs ps L T} (b : Batch qs ps L T) :
    (visits ps).length + ps.length ≤ qs.length * L := by
  have h := visits_length_add ps L fun p hp => (b.paths p hp).2
  simpa only [← b.requests, List.length_map] using h

theorem Batch.saturated_card_le {qs ps L T} (b : Batch qs ps L T) (hT : 0 < T) :
    (saturated ps T).card ≤ qs.length * L / T := by
  apply (Nat.le_div_iff_mul_le hT).mpr
  exact (saturated_mul_le ps T).trans ((Nat.le_add_right ..).trans b.total_length)

theorem Batch.degree_le {qs ps L T P} (b : Batch qs ps L T)
    (he : ∀ v, terminalLoad qs v ≤ P) (v : ℕ) : (incident (used ps) v).card ≤ 2*T + P := by
  have h := used_degree_le ps v
  rw [b.requests] at h
  have ht := he v
  have hi := b.load v
  omega

/-- One online update. The path may start/end at a saturated vertex but cannot
use one internally. Only the newly occupied `pathEdges` become unavailable. -/
theorem Batch.cons {qs ps L T} (b : Batch qs ps L T) (hT : 0 < T) {q : Request} {m : List ℕ}
    (hm : IsRoute (q.reserve \ used ps) (q.inside \ saturated ps T) q.x q.y m)
    (hl : m.length + 1 ≤ L) : Batch (q :: qs) (⟨q,m⟩ :: ps) L T := by
  refine ⟨by simp [b.requests], ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨hm.simple, hm.edges.trans sdiff_subset, fun v hv => sdiff_subset (hm.internal v hv)⟩, hl⟩
    · exact b.paths p hp
  · apply List.pairwise_cons.mpr ⟨?_, b.disjoint⟩
    intro p hp
    exact disjoint_left.mpr fun e he hf => (mem_sdiff.mp (hm.edges he)).2 (sub_used hp hf)
  · intro v
    change (m ++ visits ps).count v ≤ T
    rw [List.count_append]
    change m.count v + internalLoad ps v ≤ T
    by_cases hv : v ∈ m
    · have hlt : internalLoad ps v < T := lt_of_not_ge fun h =>
        (mem_sdiff.mp (hm.internal v hv)).2 ((mem_saturated hT).mpr h)
      have hnd := (List.nodup_cons.mp hm.simple).2.of_append_left
      rw [List.count_eq_one_of_mem hnd hv]
      omega
    · simpa [List.count_eq_zero.mpr hv] using b.load v

/-- Generic list router. `supply` may use a different mechanism for each
request. It sees the actual used-edge graph `F` and extra exclusions `S`, and
is only demanded within the indicated operating envelope. -/
theorem route_many (qs : List Request) {L T P : ℕ} (hT : 0 < T)
    (he : ∀ v, terminalLoad qs v ≤ P)
    (supply : ∀ q ∈ qs, ∀ (F : Edges) (S : Vertices),
      (∀ v, (incident F v).card ≤ 2*T + P) → S.card ≤ qs.length * L / T →
      ∃ m, IsRoute (q.reserve \ F) (q.inside \ S) q.x q.y m ∧ m.length + 1 ≤ L) :
    ∃ ps, Batch qs ps L T := by
  induction qs with
  | nil => exact ⟨[], ⟨rfl, by simp, .nil, by simp [internalLoad, visits]⟩⟩
  | cons q qs ih =>
    have ht (v) : terminalLoad qs v ≤ P := by
      apply le_trans _ (he v)
      change _ ≤ ([q.x,q.y] ++ _).count v
      rw [List.count_append]
      exact Nat.le_add_left ..
    have hlen : qs.length * L / T ≤ (q::qs).length * L / T :=
      Nat.div_le_div_right (Nat.mul_le_mul_right L (Nat.le_succ _))
    obtain ⟨ps,b⟩ := ih ht (fun r hr F S hf hs =>
      supply r (List.mem_cons_of_mem _ hr) F S hf (hs.trans hlen))
    obtain ⟨m, hm, hl⟩ := supply q (List.mem_cons_self ..) (used ps) (saturated ps T)
      (b.degree_le ht) ((b.saturated_card_le hT).trans hlen)
    exact ⟨_, b.cons hT hm hl⟩

/-- Batch good-bank routing. The `BankRouter` and `Hits` certificates can come
from different parts or colourings for different occurrences. In the numeric
budget, `2*T + P` is used degree, `|Z|` ordinary exclusions, and `|qs|*L/T`
the maximum number of extra exclusions due to saturation (natural division). -/
theorem route_many_banks (qs : List Request) {L T P : ℕ} (hT : 0 < T)
    (he : ∀ v, terminalLoad qs v ≤ P)
    (supply : ∀ q ∈ qs, ∃ (Q B Z : Vertices) (W : Finset Vertices) (D : ℝ),
      BankRouter Q q.reserve W L ∧ Hits W B D ∧ q.inside = (Q ∩ B) \ Z ∧
      q.x ∈ Q ∧ q.y ∈ Q ∧ q.x ≠ q.y ∧
      2*((2*T+P : ℕ):ℝ) + Z.card + ((qs.length * L / T : ℕ):ℝ) < D) :
    ∃ ps, Batch qs ps L T := by
  apply route_many qs hT he
  intro q hq F S hF hS
  obtain ⟨Q,B,Z,W,D,router,hh,hi,hx,hy,hxy,hd⟩ := supply q hq
  have hz : ((Z ∪ S).card : ℝ) ≤ Z.card + ((qs.length * L / T : ℕ):ℝ) := by
    exact_mod_cast (card_union_le Z S).trans (Nat.add_le_add_left hS Z.card)
  obtain ⟨m, hm, hl⟩ := router B (Z ∪ S) F D (2*T+P) hh
    (degreeLE_of_incident fun v _ => hF v) (by linarith only [hz, hd]) q.x hx q.y hy hxy
  refine ⟨m, ⟨hm.simple, hm.edges, ?_⟩, hl⟩
  intro v hv
  obtain ⟨hvB, hvZ⟩ := mem_sdiff.mp (hm.internal v hv)
  rw [hi]
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvB, fun h => hvZ (mem_union_left _ h)⟩,
    fun h => hvZ (mem_union_right _ h)⟩

end CyclePartition.Routes
