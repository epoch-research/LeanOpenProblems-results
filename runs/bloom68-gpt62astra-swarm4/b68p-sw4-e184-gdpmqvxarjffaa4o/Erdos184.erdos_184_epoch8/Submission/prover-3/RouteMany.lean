import Submission.EarDefs
import Submission.CutDefs

/-!
# Simultaneous routing of bounded batches

`EG.RouteMany.route_finset` turns a local walk oracle into a simultaneous choice of
short simple paths. Interior visits are capped; endpoint occurrences are charged
separately. Each call deletes every previously used edge, including edges at
its own endpoints. Only interiors have to avoid the vertex deletions.

The edge, incidence, and saturation counts use finite supports: neither the
ambient vertex type nor the region or label type needs to be finite.
-/

namespace EG.RouteMany
open Finset SimpleGraph

variable {V C ι : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}

/-- The local oracle, in the support-based format of `EG.HasPoolPath`. -/
def Oracle (G : SimpleGraph V) (S : Finset V) (K : C → Finset V) (L D0 h : ℕ) : Prop :=
  ∀ c, ∀ x ∈ K c, ∀ y ∈ K c, ∀ (Z : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj],
    (∀ v ∈ S, degreeOn H S v ≤ D0) → Z.card + 2 * D0 < h →
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ L ∧
      (∀ v ∈ p.support, v ≠ x → v ≠ y → v ∈ K c ∧ v ∉ Z) ∧ Disjoint p.edgeSet H.edgeSet

/-- An indexed choice of walks with the requested endpoints. -/
abbrev Paths (G : SimpleGraph V) (job : ι → RouteJob V C) :=
  (i : ι) → G.Walk (job i).src (job i).dst

/-- Interior vertices. This is empty also for the zero-length path. -/
def interior (p : G.Walk x y) : Finset V := p.support.toFinset.filter fun v => v ≠ x ∧ v ≠ y

@[simp] theorem mem_interior {p : G.Walk x y} {v : V} :
    v ∈ interior p ↔ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by simp [interior]

/-- Endpoint occurrences, so a request with both endpoints at `v` counts twice. -/
def endpointLoad (job : ι → RouteJob V C) (A : Finset ι) (v : V) : ℕ :=
  (A.filter fun i => (job i).src = v).card + (A.filter fun i => (job i).dst = v).card

variable {job : ι → RouteJob V C}

/-- The edge union for exactly the indices in `A`. -/
def usedEdges (A : Finset ι) (p : Paths G job) : Finset (Sym2 V) :=
  A.biUnion fun i => (p i).edges.toFinset

/-- Number of paths of `A` visiting `v` in their interior. -/
def load (A : Finset ι) (p : Paths G job) (v : V) : ℕ :=
  (A.filter fun i => v ∈ interior (p i)).card

/-- Vertices of `S` with no transit capacity left. -/
def saturated (S : Finset V) (A : Finset ι) (p : Paths G job) (Λ : ℕ) : Finset V :=
  S.filter fun v => Λ ≤ load A p v

/-- All vertices on earlier paths in `b`, even their endpoints. -/
def batchVertices (A : Finset ι) (p : Paths G job) (b : ℕ) : Finset V :=
  (A.filter fun i => (job i).batch = b).biUnion fun i => (p i).support.toFinset

/-- Number of different edges of a finite edge set incident with `v`. -/
def incidence (E : Finset (Sym2 V)) (v : V) : ℕ := (E.filter fun e => v ∈ e).card

/-- Finite-core degree is bounded by ambient incidence, without local finiteness. -/
theorem degreeOn_le_incidence (E : Finset (Sym2 V)) (S : Finset V) (v : V) :
    degreeOn (fromEdgeSet (E : Set (Sym2 V))) S v ≤ incidence E v := by
  apply card_le_card_of_injOn (fun w => s(v,w))
  · intro w hw
    exact mem_filter.mpr ⟨((fromEdgeSet_adj _).mp (mem_filter.mp hw).2).1,
      Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · intro w _ u _ he
    exact Sym2.congr_right.mp he

/-- Double counting a family of finite supports against a set of test vertices. -/
private theorem sum_fibers_le {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β)
    (f : β → Finset α) :
    ∑ a ∈ s, (t.filter fun b => a ∈ f b).card ≤ ∑ b ∈ t, (f b).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [← card_filter]
  exact card_le_card fun _ ha => (mem_filter.mp ha).2

/-- Finite handshaking bound, valid even if `E` is not supported on `S`. -/
theorem sum_incidence_le (E : Finset (Sym2 V)) (S : Finset V) :
    ∑ v ∈ S, incidence E v ≤ 2 * E.card := by
  calc
    _ ≤ ∑ e ∈ E, e.toFinset.card := by simpa [incidence] using sum_fibers_le S E Sym2.toFinset
    _ ≤ ∑ _e ∈ E, 2 := sum_le_sum fun e _ => by rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- If saturation is instead measured by edge incidences, the same finite
handshaking bound controls the number of high-incidence vertices. -/
theorem high_incidence_card_le (E : Finset (Sym2 V)) (S : Finset V) {k : ℕ} (hk : 0 < k) :
    (S.filter fun v => k ≤ incidence E v).card ≤ 2 * E.card / k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  calc
    _ = ∑ _v ∈ S.filter (fun v => k ≤ incidence E v), k := by simp
    _ ≤ ∑ v ∈ S.filter (fun v => k ≤ incidence E v), incidence E v :=
      sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _ ≤ ∑ v ∈ S, incidence E v := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ _ := sum_incidence_le E S

/-- Before collapsing edges to a finset, charge one copy of each step at each end.
A vertex in the middle of a walk has two such charges per occurrence. -/
private theorem count_incident_steps (p : G.Walk x y) (v : V) :
    p.edges.countP (fun e => decide (v ∈ e)) + (if x = v then 1 else 0) +
      (if y = v then 1 else 0) ≤ 2 * p.support.count v := by
  induction p with
  | nil => simp [List.count_cons]; split <;> omega
  | @cons a b c hab q ih =>
    have h : (if v ∈ s(a,b) then 1 else 0 : ℕ) ≤
        (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
      simp only [Sym2.mem_iff]
      split_ifs <;> grind
    simp only [Walk.edges_cons, Walk.support_cons, List.countP_cons, decide_eq_true_eq,
      List.count_cons, beq_iff_eq]
    omega

/-- In a simple path, an interior vertex is charged at most twice, an endpoint once. -/
theorem path_incidence_le (p : G.Walk x y) (hp : p.IsPath) (v : V) :
    incidence p.edges.toFinset v ≤ 2 * (if v ∈ interior p then 1 else 0) +
      ((if x = v then 1 else 0) + (if y = v then 1 else 0)) := by
  have hc := count_incident_steps p v
  rw [hp.support_nodup.count] at hc
  have hi : incidence p.edges.toFinset v ≤ p.edges.countP (fun e => decide (v ∈ e)) := by
    rw [incidence, List.filter_toFinset, List.countP_eq_length_filter]
    apply List.toFinset_card_le
  simp only [mem_interior]
  split_ifs at * <;> grind

/-- The incidence estimate used at each stage; it refers to actual previous
walks and actual endpoint occurrences, not to a pre-reserved deletion graph. -/
theorem incidence_usedEdges_le (A : Finset ι) (p : Paths G job)
    (hp : ∀ i ∈ A, (p i).IsPath) (v : V) :
    incidence (usedEdges A p) v ≤ 2 * load A p v + endpointLoad job A v := by
  rw [incidence, usedEdges, filter_biUnion]
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ i ∈ A, (2 * (if v ∈ interior (p i) then 1 else 0) +
        ((if (job i).src = v then 1 else 0) + (if (job i).dst = v then 1 else 0))) :=
      sum_le_sum fun i hi => path_incidence_le _ (hp i hi) v
    _ = _ := by rw [load, endpointLoad]; simp only [sum_add_distrib, ← mul_sum, ← card_filter]

theorem usedEdges_card_le (A : Finset ι) (p : Paths G job) {L : ℕ}
    (hL : ∀ i ∈ A, (p i).length ≤ L) : (usedEdges A p).card ≤ A.card * L := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ A, L := sum_le_sum fun i hi =>
      ((p i).edges.toFinset_card_le.trans_eq (p i).length_edges).trans (hL i hi)
    _ = _ := by simp

theorem saturated_card_le (S : Finset V) (A : Finset ι) (p : Paths G job) {Λ L : ℕ}
    (hΛ : 0 < Λ) (hL : ∀ i ∈ A, (p i).length ≤ L) :
    (saturated S A p Λ).card ≤ A.card * (L + 1) / Λ := by
  apply (Nat.le_div_iff_mul_le hΛ).mpr
  calc
    _ = ∑ _v ∈ saturated S A p Λ, Λ := by simp
    _ ≤ ∑ v ∈ saturated S A p Λ, load A p v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _ ≤ ∑ i ∈ A, (interior (p i)).card := sum_fibers_le _ _ _
    _ ≤ ∑ _i ∈ A, (L + 1) := sum_le_sum fun i hi => by
      apply (card_filter_le ..).trans
      exact ((p i).support.toFinset_card_le.trans_eq (p i).length_support).trans (Nat.add_le_add_right (hL i hi) 1)
    _ = _ := by simp

theorem batchVertices_card_le (A : Finset ι) (p : Paths G job) (b : ℕ) {L : ℕ}
    (hL : ∀ i ∈ A, (p i).length ≤ L) :
    (batchVertices A p b).card ≤ (A.filter fun i => (job i).batch = b).card * (L + 1) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ A.filter (fun i => (job i).batch = b), (L + 1) := sum_le_sum fun i hi =>
      ((p i).support.toFinset_card_le.trans_eq (p i).length_support).trans
        (Nat.add_le_add_right (hL i (mem_filter.mp hi).1) 1)
    _ = _ := by simp

@[simp] theorem mem_usedEdges {A : Finset ι} {p : Paths G job} {e : Sym2 V} :
    e ∈ usedEdges A p ↔ ∃ i ∈ A, e ∈ (p i).edgeSet := by simp [usedEdges]

theorem usedEdges_subset (A : Finset ι) (p : Paths G job) :
    (usedEdges A p : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨i, _, hi⟩ := mem_usedEdges.mp he
  exact (p i).edges_subset_edgeSet hi

/-- There is no loss from the loop removal built into `fromEdgeSet`. -/
theorem edgeSet_from_usedEdges (A : Finset ι) (p : Paths G job) :
    (fromEdgeSet (usedEdges A p : Set (Sym2 V))).edgeSet = ↑(usedEdges A p) := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun _ he => G.not_isDiag_of_mem_edgeSet (usedEdges_subset A p he)

theorem endpointLoad_mono {A U : Finset ι} (h : A ⊆ U) (job : ι → RouteJob V C) (v : V) :
    endpointLoad job A v ≤ endpointLoad job U v :=
  Nat.add_le_add (card_le_card (filter_subset_filter _ h)) (card_le_card (filter_subset_filter _ h))

/-- This is also the sum of the endpoint indicators, with multiplicity. -/
theorem endpointLoad_eq_sum (job : ι → RouteJob V C) (A : Finset ι) (v : V) :
    endpointLoad job A v = ∑ i ∈ A, ((if (job i).src = v then 1 else 0) +
      (if (job i).dst = v then 1 else 0)) := by simp [endpointLoad, sum_add_distrib]

/-- What each selected walk guarantees. Region membership holds on the whole support. -/
structure PathOK (K : C → Finset V) (j : RouteJob V C) (L : ℕ) (p : G.Walk j.src j.dst) : Prop where
  simple : p.IsPath
  short : p.length ≤ L
  region : ∀ v ∈ p.support, v ∈ K j.region
  avoid : Disjoint (interior p) j.ban

private def Apart (j k : RouteJob V C) (p : G.Walk j.src j.dst) (q : G.Walk k.src k.dst) : Prop :=
  Disjoint p.edgeSet q.edgeSet ∧ (j.batch = k.batch → Disjoint (interior p) (interior q))

private theorem Apart.symm {j k : RouteJob V C} {p : G.Walk j.src j.dst} {q : G.Walk k.src k.dst}
    (h : Apart j k p q) : Apart k j q p := ⟨h.1.symm, fun he => (h.2 he.symm).symm⟩

private structure Partial (K : C → Finset V) (A : Finset ι) (p : Paths G job) (L Λ : ℕ) : Prop where
  paths : ∀ i ∈ A, PathOK K (job i) L (p i)
  apart : (A : Set ι).Pairwise fun i j => Apart (job i) (job j) (p i) (p j)
  capacity : ∀ v, load A p v ≤ Λ

/-- Induction step: the old assignment is unchanged at every previously routed index. -/
private theorem Partial.extend {K : C → Finset V} {A : Finset ι} {p : Paths G job} {L Λ : ℕ}
    (P : Partial K A p L Λ) {a : ι} (ha : a ∉ A) (q : G.Walk (job a).src (job a).dst)
    (hq : PathOK K (job a) L q) (he : Disjoint q.edgeSet (usedEdges A p : Set (Sym2 V)))
    (hb : Disjoint (interior q) (batchVertices A p (job a).batch))
    (hc : ∀ v ∈ interior q, load A p v < Λ) [DecidableEq ι] :
    ∃ p' : Paths G job, Partial K (insert a A) p' L Λ := by
  let p' : Paths G job := Function.update p a q
  have at_new : p' a = q := Function.update_self ..
  have at_old (i : ι) (hi : i ∈ A) : p' i = p i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi ha) q p
  refine ⟨p', ⟨?_, ?_, ?_⟩⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rwa [at_new]
    · rw [at_old i hi]; exact P.paths i hi
  · rw [coe_insert, Set.pairwise_insert_of_notMem (show a ∉ (A : Set ι) from ha)]
    constructor
    · intro i hi j hj hij
      rw [at_old i hi, at_old j hj]; exact P.apart hi hj hij
    · intro b hbA
      rw [at_new, at_old b hbA]
      have h : Apart (job a) (job b) q (p b) := by
        refine ⟨he.mono_right (fun e he' => mem_usedEdges.mpr ⟨b, hbA, he'⟩), ?_⟩
        intro hab
        apply hb.mono_right
        intro v hv
        exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbA, hab.symm⟩,
          List.mem_toFinset.mpr (mem_interior.mp hv).1⟩
      exact ⟨h, h.symm⟩
  · intro v
    have hf : (A.filter fun i => v ∈ interior (p' i)) = A.filter fun i => v ∈ interior (p i) :=
      filter_congr fun i hi => by rw [at_old i hi]
    rw [load, filter_insert, hf, at_new]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [ha])]
      exact hc v h
    · exact P.capacity v

/-- Simultaneous routing certificate. The finite edge set is `usedEdges univ p`,
not merely some superset with a degree bound. -/
structure Solution (G : SimpleGraph V) (S : Finset V) (K : C → Finset V) (job : ι → RouteJob V C)
    [Fintype ι] (L Λ B : ℕ) (p : Paths G job) : Prop where
  paths : ∀ i, PathOK K (job i) L (p i)
  edge_disjoint : Pairwise fun i j => Disjoint (p i).edgeSet (p j).edgeSet
  batch_disjoint : Pairwise fun i j => (job i).batch = (job j).batch →
    Disjoint (interior (p i)) (interior (p j))
  capacity : ∀ v, load univ p v ≤ Λ
  endpoint : ∀ v, endpointLoad job univ v ≤ B
  on : On S (usedEdges univ p)

/-- Main theorem on a finite index type. `route_finset` restricts an arbitrary
index type to the jobs requested by a finset. -/
theorem route [Fintype ι] (G : SimpleGraph V) (S : Finset V) (K : C → Finset V) (job : ι → RouteJob V C)
    {L D0 h Λ B R T : ℕ} (hK : ∀ c, K c ⊆ S)
    (hends : ∀ i, (job i).src ∈ K (job i).region ∧ (job i).dst ∈ K (job i).region)
    (hend : ∀ v, endpointLoad job univ v ≤ B)
    (hbatch : ∀ b, (univ.filter fun i => (job i).batch = b).card ≤ R)
    (hban : ∀ i, (job i).ban.card ≤ T) (hΛ : 0 < Λ) (hD : 2 * Λ + B ≤ D0)
    (hroom : T + Fintype.card ι * (L + 1) / Λ + R * (L + 1) + 2 * D0 < h)
    (oracle : Oracle G S K L D0 h) : ∃ p : Paths G job, Solution G S K job L Λ B p := by
  classical
  -- Give the dependent tuple arbitrary values off the active set. None of those
  -- values enter any union, sum or deletion until replaced by the routing step.
  have seed (i : ι) : Nonempty (G.Walk (job i).src (job i).dst) := by
    obtain ⟨p, _⟩ := oracle _ _ (hends i).1 _ (hends i).2 ∅ ⊥ (by simp [degreeOn])
      (by simpa using ((Nat.le_add_left (2 * D0) _).trans_lt hroom))
    exact ⟨p⟩
  have build (A : Finset ι) : ∃ p : Paths G job, Partial K A p L Λ := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun i => (seed i).some, ⟨by simp, by simp, by simp [load]⟩⟩
    | insert a A ha ih =>
      obtain ⟨p, P⟩ := ih
      have hlen (i) (hi : i ∈ A) := (P.paths i hi).short
      let Z := (job a).ban ∪ saturated S A p Λ ∪ batchVertices A p (job a).batch
      have hs := (saturated_card_le S A p hΛ hlen).trans <|
        Nat.div_le_div_right (Nat.mul_le_mul_right _ A.card_le_univ)
      have hba := (batchVertices_card_le A p (job a).batch hlen).trans <| Nat.mul_le_mul_right _
        ((card_le_card (filter_subset_filter _ (subset_univ A))).trans (hbatch (job a).batch))
      have hZ : Z.card ≤ T + Fintype.card ι * (L + 1) / Λ + R * (L + 1) :=
        (card_union_le ..).trans <| Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (hban a) hs)) hba
      have hdeg (v : V) : degreeOn (fromEdgeSet (usedEdges A p : Set (Sym2 V))) S v ≤ D0 := by
        apply (degreeOn_le_incidence ..).trans
        apply (incidence_usedEdges_le A p (fun i hi => (P.paths i hi).simple) v).trans
        exact (Nat.add_le_add (Nat.mul_le_mul_left _ (P.capacity v))
          ((endpointLoad_mono (subset_univ A) job v).trans (hend v))).trans hD
      obtain ⟨q, hq, hqL, hqI, hqE⟩ := oracle _ _ (hends a).1 _ (hends a).2 Z _
        (fun v _ => hdeg v) ((Nat.add_le_add_right hZ _).trans_lt hroom)
      rw [edgeSet_from_usedEdges] at hqE
      have hr (v) (hv : v ∈ q.support) : v ∈ K (job a).region := by
        by_cases hx : v = (job a).src
        · exact hx ▸ (hends a).1
        by_cases hy : v = (job a).dst
        · exact hy ▸ (hends a).2
        exact (hqI v hv hx hy).1
      have havoid : Disjoint (interior q) Z := disjoint_left.mpr fun {v} hv =>
        let ⟨hs, hx, hy⟩ := mem_interior.mp hv; (hqI v hs hx hy).2
      obtain ⟨hab, hpast⟩ := disjoint_union_right.mp havoid
      obtain ⟨hban', hsat⟩ := disjoint_union_right.mp hab
      apply P.extend ha q ⟨hq, hqL, hr, hban'⟩ hqE hpast
      intro v hv
      apply Nat.lt_of_not_le
      intro hl
      exact disjoint_left.mp hsat hv (mem_filter.mpr ⟨hK _ (hr v (mem_interior.mp hv).1), hl⟩)
  obtain ⟨p, P⟩ := build univ
  refine ⟨p, ⟨fun i => P.paths i (mem_univ _), (fun _ _ hij => (P.apart (mem_univ _) (mem_univ _) hij).1),
    (fun _ _ hij => (P.apart (mem_univ _) (mem_univ _) hij).2), P.capacity, hend, ?_⟩⟩
  intro e he
  refine ⟨G.not_isDiag_of_mem_edgeSet (usedEdges_subset _ p he), ?_⟩
  obtain ⟨i, hi, he⟩ := mem_usedEdges.mp he
  intro v hv
  exact hK _ ((P.paths i hi).region v (Walk.mem_support_of_mem_edges he hv))

/-- A filtered count transfers across restriction to the index subtype. -/
theorem card_filter_subtype (I : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ((univ : Finset I).filter fun i : I => P (i : ι)).card = (I.filter P).card := by
  rw [univ_eq_attach, filter_attach, card_map, card_attach]

/-- Simultaneous routing on an arbitrary finset of jobs, with no hypotheses on
indices outside `I`. The oracle, graph, and budgets need not distinguish jobs
with identical data. Empty families and repeated or coincident endpoints are allowed. -/
theorem route_finset (G : SimpleGraph V) (S : Finset V) (K : C → Finset V) (I : Finset ι)
    (job : ι → RouteJob V C) {L D0 h Λ B R T : ℕ} (hK : ∀ c, K c ⊆ S)
    (hends : ∀ i ∈ I, (job i).src ∈ K (job i).region ∧ (job i).dst ∈ K (job i).region)
    (hend : ∀ v, endpointLoad job I v ≤ B)
    (hbatch : ∀ b, (I.filter fun i => (job i).batch = b).card ≤ R)
    (hban : ∀ i ∈ I, (job i).ban.card ≤ T) (hΛ : 0 < Λ) (hD : 2 * Λ + B ≤ D0)
    (hroom : T + I.card * (L + 1) / Λ + R * (L + 1) + 2 * D0 < h)
    (oracle : Oracle G S K L D0 h) :
    ∃ p : Paths G (fun i : I => job i), Solution G S K (fun i : I => job i) L Λ B p := by
  apply route G S K (fun i : I => job i) hK (fun i => hends i i.property) ?_ ?_
    (fun i => hban i i.property) hΛ hD (by simpa only [Fintype.card_coe] using hroom) oracle
  · intro v
    rw [endpointLoad, card_filter_subtype I (fun i => (job i).src = v),
      card_filter_subtype I (fun i => (job i).dst = v)]
    exact hend v
  · intro b
    rw [card_filter_subtype I (fun i => (job i).batch = b)]
    exact hbatch b

/-- Exact edge accounting: every step occurs once in the union. The identity
also applies to subfamilies, e.g. the set of jobs in a single ring. -/
theorem usedEdges_val (A : Finset ι) (p : Paths G job) (hp : ∀ i ∈ A, (p i).IsPath)
    (hs : (A : Set ι).Pairwise fun i j => Disjoint (p i).edgeSet (p j).edgeSet) :
    (∑ i ∈ A, (↑(p i).edges : Multiset (Sym2 V))) = (usedEdges A p).val := by
  have hd : (A : Set ι).PairwiseDisjoint fun i => (p i).edges.toFinset := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun {e} he he' => Set.disjoint_left.mp (hs hi hj hij)
      (List.mem_toFinset.mp he) (List.mem_toFinset.mp he')
  rw [usedEdges, ← disjiUnion_eq_biUnion _ _ hd, disjiUnion_val]
  change _ = ∑ i ∈ A, (p i).edges.toFinset.val
  exact sum_congr rfl fun i hi => by rw [List.toFinset_val, (hp i hi).isTrail.edges_nodup.dedup]

/-- On a simple path the support-based interior is exactly its usual middle list. -/
theorem interior_eq_mid (p : G.Walk x y) (hp : p.IsPath) :
    interior p = p.support.tail.dropLast.toFinset := by
  cases p with
  | nil => simp [interior]
  | cons hab q =>
    have h := hp.support_nodup
    rw [Walk.support_cons, ← q.dropLast_support_concat] at h
    obtain ⟨ha, h'⟩ := List.nodup_cons.mp h
    have hc := List.disjoint_singleton.mp (List.disjoint_of_nodup_append h')
    simp only [List.mem_append, List.mem_singleton, not_or] at ha
    ext v
    simp only [mem_interior, Walk.support_cons, List.tail_cons, List.mem_toFinset, List.mem_cons]
    have hs : v ∈ q.support ↔ v ∈ q.support.dropLast ∨ v = y := by
      conv_lhs => rw [← q.dropLast_support_concat]
      simp only [List.mem_append, List.mem_singleton]
    grind

namespace Solution
variable [Fintype ι] {S : Finset V} {K : C → Finset V} {L Λ B : ℕ} {p : Paths G job}

/-- Incidence bound at *every* ambient vertex. -/
theorem incidence_le (s : Solution G S K job L Λ B p) (v : V) :
    incidence (usedEdges univ p) v ≤ 2 * Λ + B :=
  (incidence_usedEdges_le _ p (fun i _ => (s.paths i).simple) v).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (s.capacity v)) (s.endpoint v))

/-- In particular the edge union can be passed to the next `degreeOn` oracle,
even if that oracle measures degree on a different finite set. -/
theorem degree (s : Solution G S K job L Λ B p) (S' : Finset V) (v : V) :
    degreeOn (fromEdgeSet (usedEdges univ p : Set (Sym2 V))) S' v ≤ 2 * Λ + B :=
  (degreeOn_le_incidence _ S' v).trans (s.incidence_le v)

theorem edge_card (s : Solution G S K job L Λ B p) :
    (usedEdges univ p).card ≤ Fintype.card ι * L :=
  usedEdges_card_le _ p fun i _ => (s.paths i).short

/-- Stronger than `2 * |I| * (L + 1)`: there are at most two incidences per edge. -/
theorem total_incidence (s : Solution G S K job L Λ B p) :
    ∑ v ∈ S, incidence (usedEdges univ p) v ≤ 2 * Fintype.card ι * L :=
  (sum_incidence_le _ S).trans ((Nat.mul_le_mul_left 2 s.edge_card).trans_eq (Nat.mul_assoc ..).symm)

theorem total_degree (s : Solution G S K job L Λ B p) :
    ∑ v ∈ S, degreeOn (fromEdgeSet (usedEdges univ p : Set (Sym2 V))) S v ≤ 2 * Fintype.card ι * L :=
  (sum_le_sum fun v _ => degreeOn_le_incidence _ S v).trans s.total_incidence

theorem saturated_card (s : Solution G S K job L Λ B p) (hΛ : 0 < Λ) :
    (saturated S univ p Λ).card ≤ Fintype.card ι * (L + 1) / Λ :=
  saturated_card_le _ _ _ hΛ fun i _ => (s.paths i).short

/-- The literal edge multisets, before coercion to finsets, add to the used set. -/
theorem used_val (s : Solution G S K job L Λ B p) :
    (∑ i, (↑(p i).edges : Multiset (Sym2 V))) = (usedEdges univ p).val :=
  usedEdges_val _ p (fun i _ => (s.paths i).simple) fun _ _ _ _ hij => s.edge_disjoint hij

theorem edge_card_eq_sum (s : Solution G S K job L Λ B p) :
    (usedEdges univ p).card = ∑ i, (p i).length := by
  simpa only [Finset.card_val, Multiset.card_sum, Multiset.coe_card, Walk.length_edges] using
    congrArg Multiset.card s.used_val.symm

/-- Middle-list separation, as used e.g. in `EarRing.part_glue_walks`. -/
theorem mid_disjoint (s : Solution G S K job L Λ B p) {i j : ι} (hne : i ≠ j)
    (hb : (job i).batch = (job j).batch) : (p i).support.tail.dropLast.Disjoint (p j).support.tail.dropLast := by
  have hs := s.batch_disjoint hne hb
  rw [interior_eq_mid _ (s.paths i).simple, interior_eq_mid _ (s.paths j).simple] at hs
  exact List.disjoint_toFinset_iff_disjoint.mp hs

theorem mid_avoid (s : Solution G S K job L Λ B p) (i : ι) :
    Disjoint (p i).support.tail.dropLast.toFinset (job i).ban := by
  rw [← interior_eq_mid _ (s.paths i).simple]; exact (s.paths i).avoid

end Solution
end EG.RouteMany
