import Submission.RoutingPorts

/-! # Fresh links in a path's routing graph

A class vertex is an anchor if it is an end of the path or is incident with one
of its reserved ports. Only anchors are allowed to meet a connector in the
union of the classes. At each anchor, only few paths can have previously used
edges; each of their simple connectors uses at most two there.
-/
namespace EG184.Routing
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [LinearOrder V] {E : Edges V} {K X : Finset V} {b : ℕ}
variable {c : Classes E K X b} {r : Ports c} {P : PathPartition (inside E r.red)}
variable (A : Reservation r P)
namespace Reservation

/-- Anchor for the connector of `p`. -/
def Anchor (p : List V) (v : V) : Prop := endAt v p ∨ (nbr (A.edges p) K v).Nonempty

theorem port_info {u v : V} (he : s(u,v) ∈ r.ports) :
    s(u,v) ∈ E ∧ u ∈ groups c \ r.red ∧ v ∈ groups c \ r.red := by
  obtain ⟨hE,hb⟩ := mem_filter.mp (r.sub he)
  exact ⟨hE,hb u (Sym2.mem_mk_left ..),hb v (Sym2.mem_mk_right ..)⟩

theorem port_anchor (h : On E K) {p : List V} {u v : V} (he : s(u,v) ∈ A.edges p) :
    A.Anchor p u := Or.inr ⟨v,mem_filter.mpr ⟨(h u v (port_info (A.sub p he)).1).2.1,he⟩⟩

theorem red_anchor {p : List V} {u : V} (hu : u ∈ r.red) (ha : A.Anchor p u) : endAt u p := by
  rcases ha with ha | ⟨v,hv⟩
  · exact ha
  · exact ((mem_sdiff.mp (port_info (A.sub p (mem_filter.mp hv).2)).2.1).2 hu).elim

theorem anchor_bound (hend : ∀ v, (P.paths.filter (endAt v)).card ≤ 100) (v : V) :
    (P.paths.filter (fun p => A.Anchor p v)).card ≤ 100 + b^405 := by
  classical
  let U := P.paths.filter (fun p => (nbr (A.edges p) K v).Nonempty)
  have pick (p : U) : ∃ w : nbr r.ports K v, w.val ∈ nbr (A.edges p.val) K v := by
    obtain ⟨w,hw⟩ := (mem_filter.mp p.property).2
    obtain ⟨hk,he⟩ := mem_filter.mp hw
    exact ⟨⟨w,mem_filter.mpr ⟨hk,A.sub p.val he⟩⟩,hw⟩
  choose f hf using pick
  have hU : U.card ≤ (nbr r.ports K v).card := by
    apply card_le_card_of_injective (f := f)
    intro p q he
    apply Subtype.ext
    by_contra hn
    have hq' : (f p).val ∈ nbr (A.edges q.val) K v := he ▸ hf q
    exact disjoint_left.mp (A.disj (mem_filter.mp p.2).1 (mem_filter.mp q.2).1 hn)
      (mem_filter.mp (hf p)).2 (mem_filter.mp hq').2
  have hsub : P.paths.filter (fun p => A.Anchor p v) ⊆ P.paths.filter (endAt v) ∪ U := by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    rcases ha with ha | ha
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,ha⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add (hend v) (hU.trans (r.degree v))))

theorem blocked_degree (hend : ∀ v, (P.paths.filter (endAt v)).card ≤ 100)
    {S : Finset (List V)} (hS : S ⊆ P.paths) {F : List V → Edges V} {v : V}
    (ht : ∀ p ∈ S, ∀ w, s(v,w) ∈ F p → A.Anchor p v)
    (hd : ∀ p ∈ S, (nbr (F p) K v).card ≤ 2) :
    (nbr (S.biUnion F) K v).card ≤ (100 + b^405) * 2 := by
  classical
  let T := S.filter (fun p => A.Anchor p v)
  have hsub : nbr (S.biUnion F) K v ⊆ T.biUnion (fun p => nbr (F p) K v) := by
    intro w hw
    obtain ⟨hk,he⟩ := mem_filter.mp hw
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,ht p hp w he⟩,mem_filter.mpr ⟨hk,he⟩⟩
  have hb := card_biUnion_le_card_mul T (fun p => nbr (F p) K v) 2 (fun p hp => hd p (mem_filter.mp hp).1)
  have hc : T.card ≤ (P.paths.filter (fun p => A.Anchor p v)).card := card_le_card (filter_subset_filter _ hS)
  exact (card_le_card hsub).trans (hb.trans (Nat.mul_le_mul_right 2 (hc.trans (A.anchor_bound hend v))))

set_option exponentiation.threshold 1024 in
private theorem room (hb : 10000 ≤ b) : (100 + b^405)*2 + (100 + b^405)*2 < b^750 := by
  have hpos : 0 < b := by omega
  have hpow := Nat.one_le_pow 405 b hpos
  have hmul := Nat.mul_le_mul_left (b^405) hb
  calc
    _ < b^405 * b := by omega
    _ = b^(405+1) := (pow_succ ..).symm
    _ ≤ b^750 := Nat.pow_le_pow_right hpos (by decide)

/-- The available edges are the reserved ports, and links out of anchors going
outside the entire union of the groups, with blocked edges removed. -/
noncomputable def available (p : List V) (D : Edges V) : Edges V :=
  A.edges p ∪ between (E \ D) ((groups c).filter (A.Anchor p)) (K \ groups c)

abbrev net (p : List V) (D : Edges V) := fromEdgeSet (A.available p D : Set (Sym2 V))

theorem available_sub {p : List V} {D : Edges V} : A.available p D ⊆ E := by
  intro e he
  rcases mem_union.mp he with he | he
  · exact (mem_filter.mp (r.sub (A.sub p he))).1
  · exact (mem_sdiff.mp (mem_filter.mp he).1).1

theorem available_inner {u v : V} {p : List V} {D : Edges V} (hu : u ∈ groups c) (hv : v ∈ groups c)
    (he : s(u,v) ∈ A.available p D) : s(u,v) ∈ A.edges p := by
  rcases mem_union.mp he with he | he
  · exact he
  · obtain ⟨_,a,_,w,hw,he⟩ := mem_filter.mp he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ((mem_sdiff.mp hw).2 hv).elim
    · exact ((mem_sdiff.mp hw).2 hu).elim

theorem available_anchor (h : On E K) {u v : V} {p : List V} {D : Edges V} (hu : u ∈ groups c)
    (he : s(u,v) ∈ A.available p D) : A.Anchor p u := by
  rcases mem_union.mp he with he | he
  · exact A.port_anchor h he
  · obtain ⟨_,a,ha,w,hw,he⟩ := mem_filter.mp he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (mem_filter.mp ha).2
    · exact ((mem_sdiff.mp hw).2 hu).elim

private theorem net_edge (h : On E K) {p : List V} {D : Edges V} {u v : V}
    (he : s(u,v) ∈ A.available p D) : (A.net p D).Reachable u v :=
  ((fromEdgeSet_adj _).mpr ⟨he,(h u v (A.available_sub he)).2.2⟩).reachable

private theorem reach_class (hb : 10000 ≤ b) (h : On E K) {p : List V} {D : Edges V}
    (hd : ∀ v ∈ groups c, (nbr D K v).card ≤ (100 + b^405)*2) {i : ℕ} (hi : i ∈ c.ids)
    {u v : V} (hu : u ∈ c.group i) (hv : v ∈ c.group i) (au : A.Anchor p u) (av : A.Anchor p v) :
    (A.net p D).Reachable u v := by
  classical
  by_cases he : u = v
  · subst v; rfl
  have hu' : u ∈ groups c := mem_biUnion.mpr ⟨i,hi,hu⟩
  have hv' : v ∈ groups c := mem_biUnion.mpr ⟨i,hi,hv⟩
  have lt' := ((card_union_le (nbr D K u) (nbr D K v)).trans (Nat.add_le_add (hd u hu') (hd v hv'))).trans_lt
    ((room hb).trans_le (c.common i hi u hu v hv he))
  obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card lt'
  obtain ⟨huw,hvw⟩ := mem_inter.mp hw
  obtain ⟨hw',eu⟩ := mem_filter.mp huw
  have ew (a : V) (ha : a ∈ groups c) (aa : A.Anchor p a) (ea : s(a,w) ∈ E) (ed : w ∉ nbr D K a) :
      (A.net p D).Reachable a w := by
    apply A.net_edge h
    apply mem_union_right
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ea,fun he => ed (mem_filter.mpr ⟨(mem_sdiff.mp hw').1,he⟩)⟩,
      a,mem_filter.mpr ⟨ha,aa⟩,w,hw',rfl⟩
  exact (ew u hu' au eu (fun hm => hn (mem_union_left _ hm))).trans
    (ew v hv' av (mem_filter.mp hvw).2 (fun hm => hn (mem_union_right _ hm))).symm

/-- Propagate a predicate along successive edges in a nontrivial vertex list. -/
private theorem propagate (T : V → Prop) (x : V) (m : List V) (y : V) (hx : T x)
    (step : ∀ u v, s(u,v) ∈ pathEdges (x :: (m ++ [y])) → T u → T v) : T y := by
  induction m generalizing x with
  | nil => exact step x y (by simp [pathEdges]) hx
  | cons z m ih =>
    exact ih z (step x z (mem_insert_self ..) hx) fun u v he => step u v (mem_insert_of_mem he)

/-- Follow the red path at the level of classes. The invariant is a reachable
anchor in the current class; changing class uses the path's reserved port. -/
theorem net_reachable (hb : 10000 ≤ b) (h : On E K) {p : List V} (hp : p ∈ P.paths)
    {x y : V} {m : List V} (hl : p = x :: (m ++ [y])) (hx : x ∈ r.red) {D : Edges V}
    (hd : ∀ v ∈ groups c, (nbr D K v).card ≤ (100 + b^405)*2) : (A.net p D).Reachable x y := by
  have ax : A.Anchor p x := Or.inl (Or.inl (by simp [hl]))
  have ay : A.Anchor p y := Or.inl (Or.inr (by rw [hl]; exact List.getLast?_concat (l := x::m)))
  let T (z : V) := ∃ i ∈ c.ids, z ∈ c.group i ∧ ∃ w ∈ c.group i, A.Anchor p w ∧ (A.net p D).Reachable x w
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (r.covered hx)
  have tx : T x := ⟨i,hi,hxi,x,hxi,ax,.rfl⟩
  have ty := propagate T x m y tx (by
    intro u v he tu
    have hep : s(u,v) ∈ pathEdges p := hl ▸ he
    obtain ⟨i,hi,hui,w,hw,aw,rw'⟩ := tu
    have hv := (mem_filter.mp (red_edges hp hep)).2 v (Sym2.mem_mk_right ..)
    obtain ⟨j,hj,hvj⟩ := mem_biUnion.mp (r.covered hv)
    by_cases eq : i = j
    · subst j; exact ⟨i,hi,hvj,w,hw,aw,rw'⟩
    · obtain ⟨a,ha,d,hd',e⟩ := A.bridge p hp i hi j hj eq u hui v hvj hep
      have r₁ := A.reach_class hb h hd hi hw ha aw (A.port_anchor h e)
      have r₂ := A.net_edge (p := p) (D := D) h (mem_union_left _ e)
      exact ⟨j,hj,hvj,d,hd',A.port_anchor h (Sym2.eq_swap .. ▸ e),(rw'.trans r₁).trans r₂⟩)
  obtain ⟨j,hj,hy,w,hw,aw,hw'⟩ := ty
  exact hw'.trans (A.reach_class hb h hd hj hw hy aw ay)

end Reservation
end EG184.Routing
