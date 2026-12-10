import Submission.RouterPath184

/-! # Deterministic internal cluster router

`internal_router` first fixes the predecessor lists, and only **then** takes
palettes and requests as inputs. `route_requests` is the same routing result
for any previously constructed `Layers`. The output lists are aligned in the
original request order, including repeated requests and coincident endpoints.

For the greedy accounting we count *visits* (one per committed path at a
vertex). A simple path contributes at most two neighbors at a visited vertex.
Once a vertex has `t^974` visits, it is no longer available internally but
can still serve as an endpoint. The number of such vertices is small by the
sum of the lengths, independently of the size of the cluster.
-/

namespace EG184.Router

universe u
variable {V : Type u}
set_option exponentiation.threshold 2048

/-- Endpoint occurrences, counting both ends (twice at a coincident pair). -/
noncomputable def endpointLoad : List (Request V) → V → ℕ
  | [], _ => 0
  | q :: Q, v => by classical exact endpointLoad Q v + (if v = q.src then 1 else 0) +
      (if v = q.dst then 1 else 0)

/-- Edges already committed to a list of connections, in the `Basic184` convention. -/
noncomputable def traffic (P : List (List V)) : Finset (Sym2 V) := used (P.map edgeListSet)

open Classical in
/-- Request-by-request conclusions, edge disjointness, and bounds on the
actual used degrees (not merely the load counter used in the construction). -/
structure Solution (E : Finset (Sym2 V)) (C passive Z : Finset V) (t : ℕ)
    (Q : List (Request V)) (P : List (List V)) : Prop where
  matched : List.Forall₂ (Routed E C passive Z t) Q P
  disj : (P.map edgeListSet).Pairwise Disjoint
  degree : ∀ v ∈ C, (nb (traffic P) C v).card ≤ t^975
  saturated : (C.filter fun v => t^974 ≤ (nb (traffic P) C v).card).card ≤ t^52

/-- Solving independently in different blocks introduces no cross-block
edge conflict, even if the same global palette is used in both. -/
theorem Routed.disjoint_of_clusters {E E' : Finset (Sym2 V)} {C C' P P' Z Z' : Finset V}
    {t t' : ℕ} {q q' : Request V} {p p' : List V} (hp : Routed E C P Z t q p)
    (hq : Routed E' C' P' Z' t' q' p') (hd : Disjoint C C') : Disjoint (edgeListSet p) (edgeListSet p') := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨⟨a,b⟩,rfl⟩ := e.exists_rep
  exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp (hp.on_passive a b he).1).1
    (Finset.mem_inter.mp (hq.on_passive a b he').1).1

private noncomputable def visits : List (List V) → V → ℕ
  | [], _ => 0
  | p :: P, v => by classical exact visits P v + if v ∈ p then 1 else 0

open Classical in
private theorem traffic_cons (p : List V) (P : List (List V)) :
    traffic (p::P) = edgeListSet p ∪ traffic P := by
  classical simp [traffic, used]

open Classical in
/-- The *entire* traffic of this cluster is an original passive-passive edge set. -/
theorem Solution.traffic_spec {E : Finset (Sym2 V)} {C passive Z : Finset V} {t : ℕ}
    {Q : List (Request V)} {P : List (List V)} (sol : Solution E C passive Z t Q P) :
    traffic P ⊆ E ∧ On (traffic P) (C ∩ passive) := by
  classical
  have spec {Q' P'} (h : List.Forall₂ (Routed E C passive Z t) Q' P') :
      traffic P' ⊆ E ∧ On (traffic P') (C ∩ passive) := by
    induction h with
    | nil => simp [traffic,used,On]
    | cons hr _ ih =>
      rw [traffic_cons]
      exact ⟨Finset.union_subset hr.edges ih.1, fun a b he =>
        (Finset.mem_union.mp he).elim (hr.on_passive a b) (ih.2 a b)⟩
  exact spec sol.matched

/-- No group using only edges incident to a protected set disjoint from
`passive` can conflict with the router. There is no reserve-sample premise. -/
theorem Solution.disjoint_incident {E F : Finset (Sym2 V)} {C passive Z M : Finset V} {t : ℕ}
    {Q : List (Request V)} {P : List (List V)} (sol : Solution E C passive Z t Q P)
    (protect : Disjoint passive M) (incident : ∀ a b, s(a,b) ∈ F → a ∈ M ∨ b ∈ M) :
    Disjoint (traffic P) F := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨⟨a,b⟩,rfl⟩ := e.exists_rep
  obtain ⟨ha,hb,_⟩ := sol.traffic_spec.2 a b he
  exact (incident a b hf).elim (Finset.disjoint_left.mp protect (Finset.mem_inter.mp ha).2)
    (Finset.disjoint_left.mp protect (Finset.mem_inter.mp hb).2)

open Classical in
private theorem nb_union (F G : Finset (Sym2 V)) (C : Finset V) (v : V) :
    nb (F ∪ G) C v = nb F C v ∪ nb G C v := by
  classical ext x; simp [nb]; tauto

open Classical in
private theorem degree_insert (F : Finset (Sym2 V)) (C : Finset V) (a b v : V) :
    (nb (insert s(a,b) F) C v).card ≤ (nb F C v).card +
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  classical
  let A : Finset V := if v = a then {b} else ∅
  let B : Finset V := if v = b then {a} else ∅
  have sub : nb (insert s(a,b) F) C v ⊆ (nb F C v ∪ A) ∪ B := by
    intro x hx
    obtain ⟨hxC,hxE⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp hxE with he | he
    · rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [A,h₁,h₂]))
      · exact Finset.mem_union_right _ (by simp [B,h₁,h₂])
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxC,he⟩))
  have hA : A.card = (if v = a then 1 else 0) := by by_cases h : v = a <;> simp [A,h]
  have hB : B.card = (if v = b then 1 else 0) := by by_cases h : v = b <;> simp [B,h]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add ((Finset.card_union_le ..).trans_eq (by rw [hA])) hB.le))

open Classical in
private theorem degree_list (p : List V) (C : Finset V) (v : V) :
    (nb (edgeListSet p) C v).card ≤ p.count v + p.tail.count v := by
  classical
  induction p using List.twoStepInduction with
  | nil => simp [edgeListSet, lineEdges, nb]
  | singleton => simp [edgeListSet, lineEdges, nb]
  | cons_cons a b l _ ih =>
    have he : edgeListSet (a :: b :: l) = insert s(a,b) (edgeListSet (b::l)) := by
      simp only [edgeListSet, lineEdges, List.toFinset_cons]
    rw [he]
    have step := degree_insert (edgeListSet (b::l)) C a b v
    have ct (x : V) (l : List V) : (x :: l).count v = l.count v + if v = x then 1 else 0 := by
      by_cases h : v = x <;> simp [h, eq_comm]
    have old := ih b
    simp only [List.tail_cons, ct] at old ⊢
    omega

open Classical in
private theorem degree_simple {p : List V} (hn : p.Nodup) (C : Finset V) (v : V) :
    (nb (edgeListSet p) C v).card ≤ 2*(if v ∈ p then 1 else 0) := by
  classical
  apply (degree_list p C v).trans
  by_cases hv : v ∈ p
  · have := List.nodup_iff_count_le_one.mp hn v
    have := List.nodup_iff_count_le_one.mp hn.tail v
    rw [if_pos hv]; omega
  · simp [hv, List.count_eq_zero.mpr hv, List.count_eq_zero.mpr (mt List.mem_of_mem_tail hv)]

private theorem degree_visits (P : List (List V)) (h : ∀ p ∈ P, p.Nodup) (C : Finset V) (v : V) :
    (nb (traffic P) C v).card ≤ 2 * visits P v := by
  classical
  induction P with
  | nil => simp [traffic,used,nb,visits]
  | cons p P ih =>
    rw [traffic_cons, nb_union]
    have := (Finset.card_union_le ..).trans (Nat.add_le_add
      (degree_simple (h p (by simp)) C v) (ih (fun p hp => h p (List.mem_cons_of_mem _ hp))))
    simp only [visits]; omega

private theorem len_le (p : List V) : p.length ≤ (lineEdges p).length + 1 := by
  induction p using List.twoStepInduction with
  | nil => simp
  | singleton => simp [lineEdges]
  | cons_cons a b l _ ih => simpa only [lineEdges, List.length_cons] using Nat.succ_le_succ (ih b)

private theorem sum_visits (P : List (List V)) (S : Finset V) (m : ℕ) (short : ∀ p ∈ P, p.length ≤ m) :
    (∑ v ∈ S, visits P v) ≤ P.length*m := by
  classical
  induction P with
  | nil => simp [visits]
  | cons p P ih =>
    simp only [visits, Finset.sum_add_distrib, List.length_cons, Nat.succ_mul]
    apply Nat.add_le_add (ih (fun u hu => short u (List.mem_cons_of_mem _ hu)))
    rw [← Finset.card_filter]
    have sub : (S.filter fun v => v ∈ p) ⊆ p.toFinset := fun _ hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    exact (Finset.card_le_card sub).trans (p.toFinset_card_le.trans (short _ (by simp)))

/-- The estimate works for *any* set whose vertices have large doubled visit
count, hence also for the high used-degree set. -/
private theorem few_large {t : ℕ} (ht : 8 ≤ t) {P : List (List V)} (hn : P.length ≤ t^1010)
    (short : ∀ p ∈ P, p.length ≤ t^15+1) (S : Finset V) (hot : ∀ v ∈ S, t^974 ≤ 2 * visits P v) :
    S.card ≤ t^52 := by
  classical
  apply Nat.le_of_mul_le_mul_right (c := t^974) _ (pow_pos (by omega) _)
  have hpos : 0 < t^15 := pow_pos (by omega) _
  calc
    S.card * t^974 = ∑ _v ∈ S, t^974 := by simp
    _ ≤ ∑ v ∈ S, 2*visits P v := Finset.sum_le_sum hot
    _ = 2*∑ v ∈ S, visits P v := (Finset.mul_sum ..).symm
    _ ≤ 2*(P.length*(t^15+1)) := Nat.mul_le_mul_left 2 (sum_visits P S _ short)
    _ ≤ 2*(t^1010*(2*t^15)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn (by omega))
    _ = 4*(t^1010*t^15) := by ring
    _ ≤ t^52*t^974 := by
      rw [← pow_add, ← pow_add]
      exact scale_le (by omega) (by omega) (by decide)

private structure Partial (E : Finset (Sym2 V)) (C passive Z : Finset V) (t : ℕ)
    (Q : List (Request V)) (P : List (List V)) : Prop where
  matched : List.Forall₂ (Routed E C passive Z t) Q P
  disj : (P.map edgeListSet).Pairwise Disjoint
  cap : ∀ v ∈ C, visits P v ≤ t^974 + endpointLoad Q v

private theorem path_bounds {E : Finset (Sym2 V)} {C passive Z : Finset V} {t : ℕ}
    {Q : List (Request V)} {P : List (List V)} (h : List.Forall₂ (Routed E C passive Z t) Q P) :
    ∀ p ∈ P, p.Nodup ∧ p.length ≤ t^15+1 := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨hr.simple, (len_le _).trans (Nat.add_le_add_right hr.steps 1)⟩
    · exact ih _ h

private theorem Partial.degree {E : Finset (Sym2 V)} {C passive Z : Finset V} {t : ℕ}
    {Q : List (Request V)} {P : List (List V)} (s : Partial E C passive Z t Q P) (ht : 8 ≤ t)
    (load : ∀ v ∈ C, endpointLoad Q v ≤ t^970) : ∀ v ∈ C, (nb (traffic P) C v).card ≤ t^975 := by
  intro v hv
  have := degree_visits P (fun p hp => (path_bounds s.matched p hp).1) C v
  have := s.cap v hv
  have := load v hv
  have := Nat.pow_le_pow_right (by omega : 1 ≤ t) (by decide : 970 ≤ 974)
  have := scale_le (by omega : 1 ≤ t) (by omega : 4 ≤ t) (by decide : 974+1 ≤ 975)
  omega

private theorem serve {E : Finset (Sym2 V)} {C passive Z : Finset V} {t : ℕ} (L : Layers E C t)
    (ht : 8 ≤ t) (hZ : Z.card ≤ t^450) (Q : List (Request V)) (ok : ∀ q ∈ Q, Admissible L passive q)
    (hn : Q.length ≤ t^1010) (load : ∀ v ∈ C, endpointLoad Q v ≤ t^970) :
    ∃ P, Partial E C passive Z t Q P := by
  classical
  induction Q with
  | nil => exact ⟨[], .nil, .nil, by simp [visits]⟩
  | cons q Q ih =>
    have hn' : Q.length ≤ t^1010 := (Nat.le_succ _).trans hn
    have lc (v : V) : endpointLoad Q v ≤ endpointLoad (q::Q) v := by simp only [endpointLoad]; omega
    have load' : ∀ v ∈ C, endpointLoad Q v ≤ t^970 := fun v hv => (lc v).trans (load v hv)
    obtain ⟨P,s⟩ := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)) hn' load'
    let S := C.filter fun v => t^974 ≤ visits P v
    have small : S.card ≤ t^52 := by
      apply few_large ht (s.matched.length_eq.symm.le.trans hn') (fun p hp => (path_bounds s.matched p hp).2)
      intro v hv
      have h : t^974 ≤ visits P v := (Finset.mem_filter.mp hv).2
      omega
    obtain ⟨p,hp,free,avoid⟩ := route_one L ht hZ (ok q (by simp)) (traffic P) (s.degree ht load') S small
    refine ⟨p :: P, .cons hp s.matched, List.pairwise_cons.mpr ⟨?_, s.disj⟩, ?_⟩
    · intro B hB
      exact free.mono_right fun e he => Finset.mem_biUnion.mpr ⟨B,List.mem_toFinset.mpr hB,he⟩
    · intro v hvC
      have hcap := s.cap v hvC
      by_cases hm : v ∈ p
      · by_cases ends : v = q.src ∨ v = q.dst
        · rcases ends with ha | hb
          · simp only [visits, if_pos hm, endpointLoad, if_pos ha]; omega
          · simp only [visits, if_pos hm, endpointLoad, if_pos hb]; omega
        · have ha : v ≠ q.src := fun h => ends (Or.inl h)
          have hb : v ≠ q.dst := fun h => ends (Or.inr h)
          have hlt : visits P v < t^974 := lt_of_not_ge fun h =>
            avoid v hm ha hb (Finset.mem_filter.mpr ⟨hvC,h⟩)
          simp only [visits, if_pos hm, endpointLoad, if_neg ha, if_neg hb]; omega
      · simpa only [visits, if_neg hm, Nat.add_zero] using hcap.trans (Nat.add_le_add_left (lc v) _)

/-- The deterministic router for precomputed lists. The same pool of unused
edges is shared by **all** requests, regardless of palette. No density or
expansion of a sampled subgraph is assumed. -/
theorem route_requests {E : Finset (Sym2 V)} {C passive Z : Finset V} {t : ℕ} (L : Layers E C t)
    (ht : 8 ≤ t) (hZ : Z.card ≤ t^450) (Q : List (Request V)) (ok : ∀ q ∈ Q, Admissible L passive q)
    (hn : Q.length ≤ t^1010) (load : ∀ v ∈ C, endpointLoad Q v ≤ t^970) :
    ∃ P : List (List V), Solution E C passive Z t Q P := by
  classical
  obtain ⟨P,s⟩ := serve L ht hZ Q ok hn load
  refine ⟨P,s.matched,s.disj,s.degree ht load,?_⟩
  apply few_large ht (s.matched.length_eq.symm.le.trans hn) (fun p hp => (path_bounds s.matched p hp).2)
  intro v hv
  exact (Finset.mem_filter.mp hv).2.trans (degree_visits P (fun p hp => (path_bounds s.matched p hp).1) C v)

/-- Full per-cluster interface. The lists depend only on `E,C,t`, not on any
labels, exceptions, requests or routing decisions. Apply once per disjoint
cluster, or use `buildLayers` and `route_requests` separately. -/
theorem internal_router {E : Finset (Sym2 V)} {C : Finset V} {t h : ℕ} (ht : 8 ≤ t)
    (order : C.card ≤ 2*t^1000) (hh : t^998 ≤ h) (expansion : Expands E C h) :
    ∃ L : Layers E C t, ∀ (passive Z : Finset V) (Q : List (Request V)), Z.card ≤ t^450 →
      (∀ q ∈ Q, Admissible L passive q) → Q.length ≤ t^1010 → (∀ v ∈ C, endpointLoad Q v ≤ t^970) →
      ∃ P : List (List V), Solution E C passive Z t Q P := by
  have exp' : Expands E C (t^998) := fun X hX => (Nat.mul_le_mul_right _ hh).trans (expansion X hX)
  exact ⟨buildLayers ht order exp', fun _ _ Q hZ ok hn load => route_requests _ ht hZ Q ok hn load⟩

end EG184.Router
