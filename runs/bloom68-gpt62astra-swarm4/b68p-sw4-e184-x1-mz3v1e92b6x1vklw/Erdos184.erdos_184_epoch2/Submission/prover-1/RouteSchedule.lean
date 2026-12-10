import Submission.BlockSpec
import Submission.RetireSpec

/-!
# Scheduling within-block connectors

For a partial batch, the used graph is the join of the spanning graphs of its walks.
At a vertex outside the reservoir a simple connector costs at most its endpoint
incidences in the degree budget, irrespective of its length or its block.
-/

namespace Erdos184.RouteSchedule

open SimpleGraph Finset Function
open scoped Classical

variable {V I J K : Type*} {G : SimpleGraph V} {L : ℕ} {R : Finset V}

/-- The guarantee for an individual scheduled connector. -/
structure Connector (L : ℕ) (B R : Finset V) {x y : V} (p : G.Walk x y) : Prop where
  isPath : p.IsPath
  length_of_ne : x ≠ y → 2 ≤ p.length
  length_of_eq : x = y → p.length = 0
  length_le : p.length ≤ L^100
  interior : ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∈ B ∧ v ∈ R

/-- Endpoint occurrences: a call starting and ending at `v` is counted twice. -/
noncomputable def endpointLoad (S : Finset K) (s t : K → V) (v : V) : ℕ :=
  (S.filter (fun a ↦ s a = v)).card + (S.filter (fun a ↦ t a = v)).card

/-- Expose the two filtered cardinalities using the client's vertex equality decision. -/
theorem endpointLoad_eq [DecidableEq V] (S : Finset K) (s t : K → V) (v : V) :
    endpointLoad S s t v = (S.filter (fun a ↦ s a = v)).card + (S.filter (fun a ↦ t a = v)).card := by
  unfold endpointLoad
  exact congrArg₂ (· + ·) (congrArg Finset.card (filter_congr_decidable ..))
    (congrArg Finset.card (filter_congr_decidable ..))

theorem endpointLoad_mono {S T : Finset K} (hST : S ⊆ T) (s t : K → V) (v : V) :
    endpointLoad S s t v ≤ endpointLoad T s t v :=
  Nat.add_le_add (card_le_card (filter_subset_filter _ hST))
    (card_le_card (filter_subset_filter _ hST))

section Batching

variable [Fintype V]

private theorem edgeCost {x y : V} (p : G.Walk x y) :
    p.toSubgraph.spanningCoe.edgeFinset.card ≤ p.length := by
  have he : p.toSubgraph.spanningCoe.edgeFinset = p.edges.toFinset := by
    ext e
    rw [mem_edgeFinset, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph, List.mem_toFinset]
    rfl
  rw [he, ← p.length_edges]
  exact p.edges.toFinset_card_le

/-- Even for a nil walk, the spanning graph costs at most one degree per endpoint
occurrence outside `R`, and zero at every other vertex outside `R`. -/
theorem Connector.degree_le {B : Finset V} {x y : V} {p : G.Walk x y}
    (hp : Connector L B R p) {v : V} (hv : v ∉ R) :
    p.toSubgraph.spanningCoe.degree v ≤ (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  have memEdge (u w : V) (hw : w ∈ p.toSubgraph.spanningCoe.neighborFinset u) : s(u,w) ∈ p.edges :=
    p.adj_toSubgraph_iff_mem_edges.mp ((mem_neighborFinset ..).mp hw)
  by_cases hx : x = v
  · subst v
    have h : p.toSubgraph.spanningCoe.degree x ≤ 1 := card_le_one.mpr fun w hw z hz ↦
      (hp.isPath.eq_snd_of_mem_edges (memEdge _ _ hw)).trans
        (hp.isPath.eq_snd_of_mem_edges (memEdge _ _ hz)).symm
    rw [if_pos rfl]
    exact h.trans (Nat.le_add_right ..)
  by_cases hy : y = v
  · subst v
    have h : p.toSubgraph.spanningCoe.degree y ≤ 1 := card_le_one.mpr fun w hw z hz ↦
      (hp.isPath.eq_penultimate_of_mem_edges (memEdge _ _ hw)).trans
        (hp.isPath.eq_penultimate_of_mem_edges (memEdge _ _ hz)).symm
    simpa [hx] using h
  · have hout : v ∉ p.toSubgraph.verts := fun hm ↦
      hv (hp.interior v (p.mem_verts_toSubgraph.mp hm) (Ne.symm hx) (Ne.symm hy)).2
    rw [Subgraph.degree_spanningCoe, Subgraph.degree_of_notMem_verts hout]
    exact Nat.zero_le _

/-- The used graph for a partial assignment. No restrictions are imposed on the
values of `c` off `S`. -/
noncomputable def used {s t : K → V} (c : (a : K) → G.Walk (s a) (t a)) (S : Finset K) :
    SimpleGraph V := S.sup fun a ↦ (c a).toSubgraph.spanningCoe

omit [Fintype V] in
private theorem supCost (cost : SimpleGraph V → ℕ) (h0 : cost ⊥ = 0)
    (hadd : ∀ P Q, cost (P ⊔ Q) ≤ cost P + cost Q) (g : K → SimpleGraph V) (S : Finset K) :
    cost (S.sup g) ≤ ∑ a ∈ S, cost (g a) := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert a S ha ih =>
    rw [sup_insert, sum_insert ha]
    exact (hadd ..).trans (Nat.add_le_add_left ih _)

/-- Both budgets for a partial join: in particular the degree bound counts only
endpoints of calls already scheduled, not their total number of edges. -/
theorem used_bounds {B : K → Finset V} {s t : K → V} {c : (a : K) → G.Walk (s a) (t a)}
    (S : Finset K) (hc : ∀ a ∈ S, Connector L (B a) R (c a)) :
    (used c S).edgeFinset.card ≤ S.card * L^100 ∧
    ∀ v ∉ R, (used c S).degree v ≤ endpointLoad S s t v := by
  let g (a : K) := (c a).toSubgraph.spanningCoe
  constructor
  · refine (supCost (fun P ↦ P.edgeFinset.card) (by simp) (fun P Q ↦ ?_) g S).trans ?_
    · simp only [edgeFinset_sup]; exact card_union_le ..
    · calc
        _ ≤ ∑ _a ∈ S, L^100 := sum_le_sum fun a ha ↦ (edgeCost (c a)).trans (hc a ha).length_le
        _ = _ := by simp
  · intro v hv
    refine (supCost (fun P ↦ P.degree v) (by simp [degree])
      (fun P Q ↦ ?_) g S).trans ?_
    · simp only [degree, neighborFinset_sup]; exact card_union_le ..
    · simpa only [endpointLoad, card_filter, sum_add_distrib] using
        (sum_le_sum fun a ha ↦ (hc a ha).degree_le hv)

private theorem makeConnector {B : Finset V} (router : Blocks.Router G L B R)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) (hxR : x ∉ R) (hyR : y ∉ R) (U : SimpleGraph V)
    (he : U.edgeFinset.card ≤ L^13600) (h₁ : U.degree x ≤ L^8200) (h₂ : U.degree y ≤ L^8200) :
    ∃ p : G.Walk x y, Connector L B R p ∧ Disjoint p.edgeSet U.edgeSet := by
  by_cases h : x = y
  · subst y
    exact ⟨.nil, ⟨by simp, by simp, by simp, by simp, by simp⟩, by simp⟩
  · obtain ⟨p, hp, hl, hu, hm, hd⟩ := router hx hy hxR hyR h U ∅ he h₁ h₂ (by simp)
    exact ⟨p, ⟨hp, fun _ ↦ hl, fun hh ↦ (h hh).elim, hu,
      fun v hv hvx hvy ↦ ⟨(hm v hv hvx hvy).1, (hm v hv hvx hvy).2.1⟩⟩, hd⟩

/-- Greedy scheduling for any finite call type. The blocks can repeat, and endpoints
can coincide. The graph passed to each router includes all earlier blocks and jobs. -/
theorem batch [Fintype K] {B : K → Finset V} {s t : K → V}
    (router : ∀ a, Blocks.Router G L (B a) R)
    (hs : ∀ a, s a ∈ B a) (ht : ∀ a, t a ∈ B a)
    (hsR : ∀ a, s a ∉ R) (htR : ∀ a, t a ∉ R)
    (hsize : Fintype.card K * L^100 ≤ L^13600)
    (hload : ∀ v ∉ R, endpointLoad univ s t v ≤ L^8200) :
    ∃ c : (a : K) → G.Walk (s a) (t a), (∀ a, Connector L (B a) R (c a)) ∧
      Pairwise fun a b ↦ Disjoint (c a).edgeSet (c b).edgeSet := by
  have next (a : K) := makeConnector (router a) (hs a) (ht a) (hsR a) (htR a)
  have extend (S : Finset K) : ∃ c : (a : K) → G.Walk (s a) (t a),
      (∀ a ∈ S, Connector L (B a) R (c a)) ∧
      (S : Set K).Pairwise (fun a b ↦ Disjoint (c a).edgeSet (c b).edgeSet) := by
    induction S using Finset.induction_on with
    | empty =>
      -- Off the active set only the dependent type of the family matters.
      choose c _ using fun a ↦ next a ⊥ (by simp [edgeFinset]) (by simp [degree])
        (by simp [degree])
      exact ⟨c, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨c, hc, hd⟩ := ih
      obtain ⟨he, hdeg⟩ := used_bounds S hc
      have budget (v : V) (hv : v ∉ R) : (used c S).degree v ≤ L^8200 :=
        (hdeg v hv).trans ((endpointLoad_mono S.subset_univ s t v).trans (hload v hv))
      obtain ⟨p, hp, hd'⟩ := next a (used c S)
        (he.trans ((Nat.mul_le_mul_right _ S.card_le_univ).trans hsize))
        (budget _ (hsR a)) (budget _ (htR a))
      have fresh (b : K) (hb : b ∈ S) : Disjoint p.edgeSet (c b).edgeSet := by
        apply hd'.mono_right
        rw [← (c b).edgeSet_toSubgraph, ← Subgraph.edgeSet_spanningCoe]
        exact edgeSet_mono (Finset.le_sup (f := fun a ↦ (c a).toSubgraph.spanningCoe) hb)
      let c' := Function.update c a p
      have eqOld {b : K} (hb : b ∈ S) : c' b = c b :=
        Function.update_of_ne (ne_of_mem_of_not_mem hb ha) ..
      refine ⟨c', ?_, ?_⟩
      · intro b hb
        rcases mem_insert.mp hb with rfl | hb
        · simpa [c'] using hp
        · rw [eqOld hb]; exact hc b hb
      · rw [coe_insert, Set.pairwise_insert]
        refine ⟨fun b hb d hdS hbd ↦ ?_, fun b hb _ ↦ ?_⟩
        · change Disjoint (c' b).edgeSet (c' d).edgeSet
          rw [eqOld hb, eqOld hdS]; exact hd hb hdS hbd
        · rw [eqOld hb]; simpa [c'] using And.intro (fresh b hb) (fresh b hb).symm
  obtain ⟨c, hc, hd⟩ := extend univ
  exact ⟨c, fun a ↦ hc a (mem_univ _), fun {a b} h ↦ hd (mem_univ a) (mem_univ b) h⟩

end Batching

section Routes

variable {D : I → Finset V} {label : V → I} {A : Finset V} {x y : J → V}
variable (d : (j : J) → Retire.Route G D label A R (y j) (x j))

/-- There is one more connector call than interblock anchor in each job. -/
abbrev Call := (j : J) × Fin ((d j).k + 1)

/-- Indices of the allocated interblock edges, globally over all jobs. -/
abbrev Anchor := (j : J) × Fin (d j).k

abbrev callEntry (a : Call d) : V := (d a.1).entry a.2
abbrev callExit (a : Call d) : V := (d a.1).exitPort a.2

/-- The injective list of visited boxes bounds the number of calls, including both ends. -/
theorem card_call_le [Fintype J] [Fintype I] :
    Fintype.card (Call d) ≤ Fintype.card J * Fintype.card I := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _j : J, Fintype.card I :=
      sum_le_sum fun j _ ↦ Fintype.card_le_of_injective _ (d j).box_inj
    _ = _ := by simp

/-- Outer endpoints lie in `A`, and internal ports come with exclusions from `R`. -/
theorem call_out (hx : ∀ j, x j ∈ A) (hy : ∀ j, y j ∈ A) (hAR : Disjoint A R) (a : Call d) :
    callEntry d a ∉ R ∧ callExit d a ∉ R := by
  rcases a with ⟨j, i⟩
  constructor
  · exact Fin.cases (Finset.disjoint_left.mp hAR (hy j))
      (fun ℓ ↦ by simpa [callEntry] using ((d j).dst_out ℓ).2) i
  · exact Fin.lastCases (by simpa [callExit] using Finset.disjoint_left.mp hAR (hx j))
      (fun ℓ ↦ by simpa [callExit] using ((d j).src_out ℓ).2) i

/-- Exact bookkeeping: a route starts at `y`, stops at `x`, and each anchor contributes
its destination to the following entry and its source to the preceding exit. -/
theorem call_load_eq [Fintype J] (v : V) :
    endpointLoad univ (callEntry d) (callExit d) v = endpointLoad univ x y v +
      endpointLoad univ (fun a : Anchor d ↦ (d a.1).src a.2) (fun a ↦ (d a.1).dst a.2) v := by
  have hen : (univ.filter (fun a : Call d ↦ callEntry d a = v)).card =
      (univ.filter (fun j ↦ y j = v)).card +
      (univ.filter (fun a : Anchor d ↦ (d a.1).dst a.2 = v)).card := by
    simp only [card_filter, Fintype.sum_sigma, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [Fin.sum_univ_succ]
    by_cases h : y j = v <;> simp [callEntry, h]
  have hex : (univ.filter (fun a : Call d ↦ callExit d a = v)).card =
      (univ.filter (fun a : Anchor d ↦ (d a.1).src a.2 = v)).card +
      (univ.filter (fun j ↦ x j = v)).card := by
    simp only [card_filter, Fintype.sum_sigma, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [Fin.sum_univ_castSucc]; simp [callExit]
  unfold endpointLoad
  rw [hen, hex]; ac_rfl

private theorem charge_to_pool {T : Type*} [Fintype T] (e : T → Sym2 V) (f : T → V)
    (P : Finset (Sym2 V)) (hi : Injective e) (hm : ∀ a, e a ∈ P) (hf : ∀ a, f a ∈ e a) (v : V) :
    (univ.filter (fun a ↦ f a = v)).card ≤ (P.filter (fun z ↦ v ∈ z)).card := by
  apply card_le_card_of_injOn e _ hi.injOn
  intro a ha
  exact mem_filter.mpr ⟨hm a, (mem_filter.mp ha).2 ▸ hf a⟩

/-- A global port pool of incident load `E` suffices, independently of its labeling
or partition into supplies. Each of the two port roles injects into the incident pool. -/
theorem call_load_le [Fintype J] {P : Finset (Sym2 V)} {N E : ℕ}
    (hinj : Injective (fun a : Anchor d ↦ (d a.1).edge a.2))
    (hmem : ∀ j ℓ, (d j).edge ℓ ∈ P) (hpool : ∀ v, (P.filter (fun e ↦ v ∈ e)).card ≤ E)
    (hjobs : ∀ v, endpointLoad univ x y v ≤ N) (v : V) :
    endpointLoad univ (callEntry d) (callExit d) v ≤ N + 2 * E := by
  rw [call_load_eq]
  apply Nat.add_le_add (hjobs v)
  have hs := (charge_to_pool _ (fun a : Anchor d ↦ (d a.1).src a.2) P hinj
    (fun a ↦ hmem a.1 a.2) (fun _ ↦ Sym2.mem_mk_left ..) v).trans (hpool v)
  have ht := (charge_to_pool _ (fun a : Anchor d ↦ (d a.1).dst a.2) P hinj
    (fun a ↦ hmem a.1 a.2) (fun _ ↦ Sym2.mem_mk_right ..) v).trans (hpool v)
  rw [two_mul]; exact Nat.add_le_add hs ht

/-- Strict edge-budget margin, even if every call in the batch cost the full `L^100`. -/
theorem edge_budget_lt [Fintype J] [Fintype I] {n : ℕ} (hL : 10 ≤ L) (hn : n ≤ L^10001)
    (hI : Fintype.card I ≤ L^4) (hJ : Fintype.card J ≤ 4 * n) :
    Fintype.card (Call d) * L^100 < L^13600 := by
  calc
    _ ≤ 4 * n * L^4 * L^100 :=
      Nat.mul_le_mul_right _ ((card_call_le d).trans (Nat.mul_le_mul hJ hI))
    _ ≤ L^1 * L^10001 * L^4 * L^100 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by simpa only [pow_one] using (show 4 ≤ L by omega)) hn))
    _ = L^10106 := by rw [← pow_add, ← pow_add, ← pow_add]
    _ < L^13600 := pow_lt_pow_right₀ (by omega : 1 < L) (by decide)

/-- Strict degree-budget margin at every outside-reservoir vertex. -/
theorem degree_budget_lt (hL : 10 ≤ L) : 10 + 2 * L^7000 < L^8200 := by
  have hpow := Nat.pow_le_pow_right (n := L) (by omega) (show 1 ≤ 7000 by decide)
  rw [pow_one] at hpow
  calc
    _ ≤ 3 * L^7000 := by omega
    _ ≤ L^1 * L^7000 := Nat.mul_le_mul_right _ (by simpa only [pow_one] using (show 3 ≤ L by omega))
    _ = L^7001 := by rw [← pow_add]
    _ < L^8200 := pow_lt_pow_right₀ (by omega : 1 < L) (by decide)

/-- Schedule all within-block calls of all jobs using the allocated ports. No separation
hypotheses on the blocks or section property of `label` are needed here: the routes
already provide membership and injectivity of their visited box lists. -/
theorem exists_connectors [Fintype V] [Fintype I] [Fintype J] {n : ℕ}
    (H : Retire.Ports G D label A R (4*n) (L^7000))
    (hinj : Injective (fun a : Anchor d ↦ (d a.1).edge a.2))
    (hmem : ∀ j ℓ, (d j).edge ℓ ∈ univ.biUnion H.pool)
    (hx : ∀ j, x j ∈ A) (hy : ∀ j, y j ∈ A) (hAR : Disjoint A R)
    (router : ∀ i, Blocks.Router G L (D i) R)
    (hL : 10 ≤ L) (hn : n ≤ L^10001) (hI : Fintype.card I ≤ L^4) (hJ : Fintype.card J ≤ 4*n)
    (hjobs : ∀ v, endpointLoad univ x y v ≤ 10) :
    ∃ c : (a : Call d) → G.Walk ((d a.1).entry a.2) ((d a.1).exitPort a.2),
      (∀ a, Connector L (D ((d a.1).box a.2)) R (c a)) ∧
      Pairwise fun a b ↦ Disjoint (c a).edgeSet (c b).edgeSet :=
  batch (fun a : Call d ↦ router ((d a.1).box a.2))
    (fun a ↦ (d a.1).entry_mem a.2) (fun a ↦ (d a.1).exitPort_mem a.2)
    (fun a ↦ (call_out d hx hy hAR a).1) (fun a ↦ (call_out d hx hy hAR a).2)
    (edge_budget_lt d hL hn hI hJ).le
    (fun v _ ↦ (call_load_le d hinj hmem H.load hjobs v).trans (degree_budget_lt hL).le)

end Routes

end Erdos184.RouteSchedule
