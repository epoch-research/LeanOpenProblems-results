import Submission.Graph.FoldLiftPlan

/-! # Split-port accounting

Within one cycle, distinct visits have disjoint port sets. Thus a vertex
charged on that cycle can be charged to an incident forward edge of the
cycle. Across cycles those edge sets are disjoint. No charge at all is made
on a trivial fiber. The number of requests is bounded separately using the
two endpoints of each touching edge.
-/

namespace CyclePartition.FoldLift

open Finset Routes Expander

def Visit.ports (v : Visit) := [v.x, v.y]

theorem Visit.label_eq {f : ℕ → ℕ} {v : Visit} (h : f v.x = f v.y) {z} (hz : z ∈ v.ports) :
    v.label f = f z := by
  rcases List.mem_cons.mp hz with rfl | hz
  · rfl
  · rwa [List.mem_singleton.mp hz]

def active (vs : List Visit) := vs.filter fun v => decide (v.x ≠ v.y)

@[simp] theorem mem_active {v : Visit} {vs} : v ∈ active vs ↔ v ∈ vs ∧ v.x ≠ v.y := by simp [active]

def Visit.req (R : Edges) (Q : Vertices) (v : Visit) : Request := ⟨v.x,v.y,R,Q⟩

def orders (R : Edges) (Q : Vertices) (vs : List Visit) := (active vs).map (Visit.req R Q)

@[simp] theorem orders_nil (R Q) : orders R Q [] = [] := rfl

theorem orders_stay (R Q) {v : Visit} (vs) (h : v.x = v.y) :
    orders R Q (v :: vs) = orders R Q vs := by simp [orders, active, h]

theorem orders_move (R Q) {v : Visit} (vs) (h : v.x ≠ v.y) :
    orders R Q (v :: vs) = v.req R Q :: orders R Q vs := by simp [orders, active, h]

def familyOrders (R Q) (cs : List Piece) := cs.flatMap fun c => orders R Q c.turns

private theorem length_bound {α : Type*} (xs : List α) (g : α → ℕ) (K : Vertices)
    (hn : (xs.map g).Nodup) (hsub : ∀ v ∈ xs, g v ∈ K) : xs.length ≤ K.card := by
  have hs : (xs.map g).toFinset ⊆ K := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact hsub v hv
  simpa only [List.toFinset_card_of_nodup hn, List.length_map] using card_le_card hs

private theorem filter_labels {vs : List Visit} {f} (hn : (vs.map (Visit.label f)).Nodup) (p : Visit → Bool) :
    ((vs.filter p).map (Visit.label f)).Nodup := hn.sublist (List.filter_sublist.map _)

/-- All Q-ports of the current cycle (it is harmless to forbid the partners
of these ports as well). There are at most two ports per local image. -/
def portSet (Q : Vertices) (f : ℕ → ℕ) (vs : List Visit) : Vertices :=
  ((vs.filter fun v => decide (v.label f ∈ Q.image f)).flatMap Visit.ports).toFinset

theorem port_mem {Q f vs v} (hv : v ∈ vs) (he : f v.x = f v.y) {z} (hz : z ∈ v.ports)
    (hq : z ∈ Q) : z ∈ portSet Q f vs := by
  apply List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, List.mem_filter.mpr ⟨hv, ?_⟩, hz⟩)
  exact decide_eq_true (v.label_eq he hz ▸ mem_image_of_mem f hq)

private theorem ports_length (vs : List Visit) : (vs.flatMap Visit.ports).length = 2*vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Visit.ports, ih, Nat.mul_succ]

theorem portSet_card {Q f vs} (hn : (vs.map (Visit.label f)).Nodup) :
    (portSet Q f vs).card ≤ 2 * (Q.image f).card := by
  apply (List.toFinset_card_le _).trans
  rw [ports_length]
  apply Nat.mul_le_mul_left
  exact length_bound _ _ _ (filter_labels hn _) fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2

theorem orders_local {S Q F f d c} (g : Good f c) (fold : FoldMap S Q F f d) (sub : c.edges ⊆ F) (R) :
    (orders R Q c.turns).length ≤ (Q.image f).card := by
  simp only [orders,List.length_map]
  apply length_bound _ (Visit.label f) _ (filter_labels g.distinct _)
  intro v hv
  obtain ⟨hv,hne⟩ := mem_active.mp hv
  exact mem_image_of_mem f ((g.ports fold sub hv).2.2 hne).1

/-- The three pieces of accounting that add over disjoint forward graphs. -/
structure Bill (S Q : Vertices) (f : ℕ → ℕ) (E : Edges) (qs : List Request) : Prop where
  number : qs.length ≤ 2*(touching Q E).card
  ends : ∀ z, terminalLoad qs z ≤ (incident E z).card
  split : ∀ z, 0 < terminalLoad qs z → z ∈ Q ∧ ∃ y ∈ S, z ≠ y ∧ f z = f y

theorem terminal_append (qs rs : List Request) (z : ℕ) :
    terminalLoad (qs ++ rs) z = terminalLoad qs z + terminalLoad rs z := by simp [terminalLoad]

private theorem Bill.append {S Q f A B qs rs} (a : Bill S Q f A qs) (b : Bill S Q f B rs) (hd : Disjoint A B) :
    Bill S Q f (A ∪ B) (qs ++ rs) := by
  classical
  refine ⟨?_,fun z => ?_,fun z hz => ?_⟩
  · have ha := a.number
    have hb := b.number
    have he : (touching Q (A ∪ B)).card = (touching Q A).card + (touching Q B).card := by
      simp only [touching, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
    rw [List.length_append, he]; omega
  · rw [terminal_append, incident, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
    exact Nat.add_le_add (a.ends z) (b.ends z)
  · rw [terminal_append] at hz
    by_cases h : 0 < terminalLoad qs z
    · exact a.split z h
    · exact b.split z (by omega)

private theorem one_bill {S Q F f d c} (g : Good f c) (fold : FoldMap S Q F f d) (sub : c.edges ⊆ F) (R) :
    Bill S Q f c.edges (orders R Q c.turns) := by
  classical
  let vs := active c.turns
  have hn : (vs.map (Visit.label f)).Nodup := filter_labels g.distinct _
  have distinct : (vs.flatMap Visit.ports).Nodup := by
    apply List.nodup_flatMap.mpr ⟨fun v hv => by simp [Visit.ports, (mem_active.mp hv).2], ?_⟩
    apply (List.pairwise_map.mp hn).imp_of_mem
    intro a b ha hb hab
    exact List.disjoint_left.mpr fun {z} h₁ h₂ => hab
      ((a.label_eq (g.same a (mem_active.mp ha).1) h₁).trans (b.label_eq (g.same b (mem_active.mp hb).1) h₂).symm)
  have load (z : ℕ) : terminalLoad (orders R Q c.turns) z = (vs.flatMap Visit.ports).count z := by
    unfold terminalLoad orders
    rw [List.flatMap_map]
    rfl
  have charge {z} (hz : z ∈ vs.flatMap Visit.ports) : HitsEdge c.edges z ∧
      z ∈ Q ∧ ∃ y ∈ S, z ≠ y ∧ f z = f y := by
    obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨hv,hne⟩ := mem_active.mp hv
    obtain ⟨hx,hy,hs⟩ := g.ports fold sub hv
    obtain ⟨hqx,hqy⟩ := hs hne
    obtain ⟨hex,hey⟩ := c.hits v hv
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hex,hqx,v.y,hy,hne,g.same v hv⟩
    · exact List.mem_singleton.mp hz ▸ ⟨hey,hqy,v.x,hx,hne.symm,(g.same v hv).symm⟩
  refine ⟨?_, fun z => ?_, fun z h => (charge (List.count_pos_iff.mp (load z ▸ h))).2⟩
  · let A := touching Q c.edges
    have hx : (vs.map Visit.x).Nodup := List.Nodup.of_map f (by rw [List.map_map]; exact hn)
    calc (orders R Q c.turns).length = vs.length := List.length_map ..
      _ ≤ (A.biUnion Sym2.toFinset).card := length_bound vs Visit.x _ hx (by
        intro v hv
        obtain ⟨⟨e,he,hm⟩,hq,_⟩ := charge (List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_self ..⟩)
        exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he,v.x,hq,hm⟩, Sym2.mem_toFinset.mpr hm⟩)
      _ ≤ ∑ e ∈ A, e.toFinset.card := card_biUnion_le
      _ ≤ A.card • 2 := A.sum_le_card_nsmul _ 2 fun e _ => by rw [Sym2.card_toFinset]; split <;> decide
      _ = 2*A.card := by simp [Nat.mul_comm]
  · rw [load]
    by_cases hz : z ∈ vs.flatMap Visit.ports
    · rw [List.count_eq_one_of_mem distinct hz]
      obtain ⟨e,he,hm⟩ := (charge hz).1
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hm⟩⟩
    · simp [List.count_eq_zero.mpr hz]

theorem family_bill {S Q F f d} (fold : FoldMap S Q F f d) (cs : List Piece) (R)
    (h : ∀ c ∈ cs, Good f c ∧ c.edges ⊆ F) (hd : cs.Pairwise fun a b => Disjoint a.edges b.edges) :
    Bill S Q f (gather Piece.edges cs) (familyOrders R Q cs) := by
  induction cs with
  | nil => exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _, by simp [familyOrders,terminalLoad]⟩
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := h c (.head _)
    apply (one_bill hc fold hs R).append (ih (fun a ha => h a (.tail _ ha)) (List.pairwise_cons.mp hd).2)
    refine disjoint_left.mpr fun {e} he hm => ?_
    obtain ⟨b,hb,heb⟩ := mem_gather.mp hm
    exact disjoint_left.mp ((List.pairwise_cons.mp hd).1 _ hb) he heb

theorem Bill.load_le {S Q F f d qs} (b : Bill S Q f F qs) (fold : FoldMap S Q F f d) (z : ℕ) : terminalLoad qs z ≤ d := by
  by_cases h : 0 < terminalLoad qs z
  · obtain ⟨hq,hy⟩ := b.split z h
    exact (b.ends z).trans (fold.portLoad z hq hy)
  · omega

end CyclePartition.FoldLift
