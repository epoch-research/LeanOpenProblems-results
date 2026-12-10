import Submission.Pack

/-!
# Capped routing of grouped terminal requests

`EG184.Routing.exists_routing` commits one simple walk at a time, using only a
`ShortPathOracle` in the depleted graph. The usage counters are for *interiors*, not for
all support vertices: a capped vertex can still serve as a terminal. All terminals of the
current group, even those of unprocessed or zero-length requests, are known in advance.

This is the sequential routing argument of EG184 independent audit §3. The used graph is
on the original vertex type; its edge multiset is exactly the sum of the routes' edge lists.
-/

namespace EG184.Routing
open Finset SimpleGraph

variable {V ι Γ : Type*} {G : SimpleGraph V}

/-- One oriented pair of terminals. `ban` constrains only internal vertices. -/
structure Request (V Γ : Type*) where
  src : V
  dst : V
  group : Γ
  ban : Finset V := ∅

/-- A family of walks with exactly the prescribed endpoints. -/
abbrev Routes (G : SimpleGraph V) (r : ι → Request V Γ) :=
  ∀ i, G.Walk (r i).src (r i).dst

open scoped Classical in
/-- Oracle in the actual edge difference. The two endpoints may lie in `B`.
The bound on `R` is pointwise degree, not total number of edges. The neighbor-count form
of the hypothesis also occurs in `EG184.Pools.IsPool.route`. -/
def ShortPathOracle [Fintype V] (G : SimpleGraph V) (U : Finset V) (h F Dmax : ℕ) : Prop :=
  ∀ {x y : V}, x ∈ U → y ∈ U → x ≠ y → ∀ (B : Finset V) (R : SimpleGraph V),
    B.card ≤ F → (∀ v, (univ.filter (R.Adj v)).card ≤ Dmax) →
    ∃ p : (G \ R).Walk x y, p.IsPath ∧ p.length ≤ h ∧
      (∀ v ∈ p.support, v ∈ U) ∧ ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∉ B

open scoped Classical in
/-- Vertex set of the interior. On a simple walk each such vertex occurs just once. -/
noncomputable def interior {x y : V} (p : G.Walk x y) : Finset V :=
  p.support.toFinset \ {x, y}

@[simp] theorem mem_interior {x y v : V} {p : G.Walk x y} :
    v ∈ interior p ↔ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by simp [interior, not_or]

theorem card_interior_le {x y : V} (p : G.Walk x y) : (interior p).card ≤ p.length := by
  classical
  have hs : interior p ⊆ p.support.toFinset.erase x := fun v hv =>
    mem_erase.mpr ⟨(mem_interior.mp hv).2.1, List.mem_toFinset.mpr (mem_interior.mp hv).1⟩
  have := card_le_card hs
  rw [card_erase_of_mem (List.mem_toFinset.mpr p.start_mem_support)] at this
  have := p.support.toFinset_card_le
  rw [p.length_support] at this
  omega

open scoped Classical in
/-- Number of times `v` is listed among the two terminals (twice if both equal `v`). -/
noncomputable def endsAt (x y v : V) : ℕ :=
  (if v = x then 1 else 0) + (if v = y then 1 else 0)

/-- Terminal load of a family restricted to `s`. -/
noncomputable def terminalUses (r : ι → Request V Γ) (s : Finset ι) (v : V) : ℕ :=
  ∑ i ∈ s, endsAt (r i).src (r i).dst v

/-- Both terminal fibers are counted (the caller can use its own decidable equality). -/
theorem terminalUses_eq_card [DecidableEq V] (r : ι → Request V Γ) (s : Finset ι) (v : V) :
    terminalUses r s v = (s.filter fun i => (r i).src = v).card +
      (s.filter fun i => (r i).dst = v).card := by
  rw [terminalUses, card_filter, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hx : v = (r i).src <;> by_cases hy : v = (r i).dst <;>
    simp [endsAt, hx, hy, eq_comm]

/-- Handshake identity along one walk, including `nil`: each visit has two incident steps
if the missing initial and final steps are counted at the terminals. -/
theorem incidences_add_ends [DecidableEq V] {x y : V} (p : G.Walk x y) (v : V) :
    (p.edges : Multiset (Sym2 V)).countP (v ∈ ·) + endsAt x y v = 2 * p.support.count v := by
  induction p with
  | @nil x => by_cases he : v = x <;> simp [endsAt, he, Ne.symm]
  | @cons x z y hx p ih =>
    have hn := hx.ne
    simp only [Walk.edges_cons, ← Multiset.cons_coe, Multiset.countP_cons, Sym2.mem_iff,
      Walk.support_cons, endsAt, List.count_cons, beq_iff_eq] at ih ⊢
    grind

/-- A simple walk charges at most two edges per interior use and one per terminal.
For a point route the latter charge is an upper bound (its edge count is zero). -/
theorem incidences_le [DecidableEq V] {x y : V} {p : G.Walk x y} (hp : p.IsPath) (v : V) :
    (p.edges : Multiset (Sym2 V)).countP (v ∈ ·) ≤
      2 * (if v ∈ interior p then 1 else 0) + endsAt x y v := by
  have he := incidences_add_ends p v
  by_cases hv : v ∈ p.support
  · rw [List.count_eq_one_of_mem hp.support_nodup hv] at he
    by_cases hx : v = x <;> by_cases hy : v = y <;> simp [endsAt, hv, hx, hy] at he ⊢ <;> omega
  · rw [List.count_eq_zero_of_not_mem hv] at he
    omega

section Accounting
variable {a c : ι → V}

/-- Multiplicity-sensitive edge usage of the committed requests `s`. -/
def edgeSum (s : Finset ι) (p : ∀ i, G.Walk (a i) (c i)) : Multiset (Sym2 V) :=
  ∑ i ∈ s, ((p i).edges : Multiset (Sym2 V))

@[simp] theorem mem_edgeSum {s : Finset ι} {p : ∀ i, G.Walk (a i) (c i)} {e : Sym2 V} :
    e ∈ edgeSum s p ↔ ∃ i ∈ s, e ∈ (p i).edges := by simp [edgeSum, Multiset.mem_sum]

/-- The spanning graph of the committed edges, with no new edges supplied by the domain. -/
def usedGraph (s : Finset ι) (p : ∀ i, G.Walk (a i) (c i)) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ edgeSum s p}

theorem mem_usedGraph {s : Finset ι} {p : ∀ i, G.Walk (a i) (c i)} {e : Sym2 V} :
    e ∈ (usedGraph s p).edgeSet ↔ e ∈ edgeSum s p := by
  change e ∈ (fromEdgeSet _).edgeSet ↔ _
  rw [edgeSet_fromEdgeSet]
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  obtain ⟨i, _, hi⟩ := mem_edgeSum.mp he
  exact G.not_isDiag_of_mem_edgeSet ((p i).edges_subset_edgeSet hi)

theorem usedGraph_le (s : Finset ι) (p : ∀ i, G.Walk (a i) (c i)) : usedGraph s p ≤ G := by
  intro x y h
  obtain ⟨i, _, hi⟩ := mem_edgeSum.mp (mem_usedGraph.mp (show s(x,y) ∈ _ from h))
  exact (p i).edges_subset_edgeSet hi

theorem usedGraph_supported {s : Finset ι} {p : ∀ i, G.Walk (a i) (c i)} {U : Finset V}
    (hU : ∀ i ∈ s, ∀ v ∈ (p i).support, v ∈ U) {x y : V} (h : (usedGraph s p).Adj x y) :
    x ∈ U := by
  obtain ⟨i, hi, he⟩ := mem_edgeSum.mp (mem_usedGraph.mp (show s(x,y) ∈ _ from h))
  exact hU i hi x ((p i).fst_mem_support_of_mem_edges he)

theorem usedGraph_edges {s : Finset ι} {p : ∀ i, G.Walk (a i) (c i)}
    [Fintype (usedGraph s p).edgeSet] (hn : (edgeSum s p).Nodup) : (usedGraph s p).edgeFinset.val = edgeSum s p := by
  suffices (usedGraph s p).edgeFinset = ⟨edgeSum s p, hn⟩ from congrArg Finset.val this
  ext e
  exact mem_edgeFinset.trans mem_usedGraph

open scoped Classical in
/-- Number of requests of `s` whose interior contains `v`. -/
noncomputable def interiorUses (s : Finset ι) (p : ∀ i, G.Walk (a i) (c i)) (v : V) : ℕ :=
  ∑ i ∈ s, if v ∈ interior (p i) then 1 else 0

/-- Vertices no longer available as interiors; they are still available as endpoints. -/
noncomputable def capped [Fintype V] (s : Finset ι) (p : ∀ i, G.Walk (a i) (c i))
    (b : ℕ) : Finset V := univ.filter fun v => b ≤ interiorUses s p v

@[simp] theorem mem_capped [Fintype V] {s : Finset ι} {p : ∀ i, G.Walk (a i) (c i)}
    {b : ℕ} {v : V} : v ∈ capped s p b ↔ b ≤ interiorUses s p v := by simp [capped]

/-- Double counting at *any* stage: the right side uses the number committed, not ambient
vertex count. In particular all caps together cost at most `T*h/b` forbidden vertices. -/
theorem capped_card_le [Fintype V] {s : Finset ι} {p : ∀ i, G.Walk (a i) (c i)} {b h : ℕ}
    (hb : 0 < b) (hl : ∀ i ∈ s, (p i).length ≤ h) : (capped s p b).card ≤ s.card*h/b := by
  classical
  apply (Nat.le_div_iff_mul_le hb).mpr
  calc
    _ = ∑ _v ∈ capped s p b, b := by simp
    _ ≤ ∑ v ∈ capped s p b, interiorUses s p v := sum_le_sum fun _ hv => mem_capped.mp hv
    _ ≤ ∑ v, interiorUses s p v := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ i ∈ s, (interior (p i)).card := by
      unfold interiorUses
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (card_eq_sum_ite (subset_univ _)).symm
    _ ≤ ∑ _i ∈ s, h := sum_le_sum fun i hi => (card_interior_le _).trans (hl i hi)
    _ = _ := by simp

private theorem countP_sum {α : Type*} (f : ι → Multiset α) (P : α → Prop) [DecidablePred P]
    (s : Finset ι) :
    (∑ i ∈ s, f i).countP P = ∑ i ∈ s, (f i).countP P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, Multiset.countP_add, ih]

/-- For disjoint simple routes, actual used-edge degree is bounded by interior and terminal
occurrences at *this vertex*. This is also valid on partial routings. -/
theorem usedGraph_degree_le [Fintype V] {r : ι → Request V Γ} {s : Finset ι} {p : Routes G r}
    (hn : (edgeSum s p).Nodup) (hs : ∀ i ∈ s, (p i).IsPath) (v : V)
    [Fintype ((usedGraph s p).neighborSet v)] : (usedGraph s p).degree v ≤ 2 * interiorUses s p v + terminalUses r s v := by
  classical
  calc
    _ = (usedGraph s p).edgeFinset.val.countP (v ∈ ·) := by
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, Multiset.countP_eq_card_filter]
      rfl
    _ = ∑ i ∈ s, ((p i).edges : Multiset (Sym2 V)).countP (v ∈ ·) := by
      rw [usedGraph_edges hn, edgeSum, countP_sum]
    _ ≤ _ := by
      unfold interiorUses terminalUses
      rw [Finset.mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i hi => incidences_le (hs i hi) v

end Accounting

open scoped Classical in
/-- All requests sharing `i`'s label, including `i` itself. No finiteness of labels needed. -/
noncomputable def groupMembers [Fintype ι] (r : ι → Request V Γ) (i : ι) : Finset ι :=
  univ.filter fun j => (r j).group = (r i).group

open scoped Classical in
/-- Other requests in the group, whether already routed or not. -/
noncomputable def peers [Fintype ι] (r : ι → Request V Γ) (i : ι) := (groupMembers r i).erase i

@[simp] theorem mem_peers [Fintype ι] {r : ι → Request V Γ} {i j : ι} :
    j ∈ peers r i ↔ j ≠ i ∧ (r j).group = (r i).group := by simp [peers, groupMembers]

theorem card_peers [Fintype ι] (r : ι → Request V Γ) (i : ι) :
    (peers r i).card = (groupMembers r i).card - 1 :=
  by classical exact card_erase_of_mem (by simp [groupMembers])

open scoped Classical in
/-- Designated bans and all other same-group ports, including ports of point routes. -/
noncomputable def staticBan [Fintype ι] (r : ι → Request V Γ) (i : ι) : Finset V :=
  (r i).ban ∪ (peers r i).biUnion fun j => {(r j).src, (r j).dst}

open scoped Classical in
/-- Additional dynamic bans: prior same-group interiors and all currently capped vertices. -/
private noncomputable def blocked [Fintype V] [Fintype ι] (r : ι → Request V Γ) (s : Finset ι)
    (p : Routes G r) (b : ℕ) (i : ι) : Finset V :=
  staticBan r i ∪ ((peers r i ∩ s).biUnion fun j => interior (p j)) ∪ capped s p b

private theorem blocked_card_le [Fintype V] [Fintype ι] {r : ι → Request V Γ} {s : Finset ι}
    {p : Routes G r} {h b : ℕ} (hb : 0 < b) (hl : ∀ j ∈ s, (p j).length ≤ h) (i : ι) :
    (blocked r s p b i).card ≤ (r i).ban.card + (peers r i).card*(h+2) + s.card*h/b := by
  classical
  have he := card_biUnion_le_card_mul (peers r i) (fun j => {(r j).src, (r j).dst}) 2
    (fun j _ => card_le_two)
  have hm := card_biUnion_le_card_mul (peers r i ∩ s) (fun j => interior (p j)) h
    (fun j hj => (card_interior_le _).trans (hl j (mem_inter.mp hj).2))
  have hi := Nat.mul_le_mul_right h (card_le_card (inter_subset_left (s₂ := s) (s₁ := peers r i)))
  have hc := capped_card_le hb hl
  unfold blocked staticBan
  grw [card_union_le, card_union_le, card_union_le, he, hm, hi, hc]
  simp [Nat.mul_add]; omega

/-- A path certified simple and short, in the specified domain, with only its interior
required to miss the banned set. -/
structure ValidPath (U B : Finset V) (h : ℕ) {x y : V} (p : G.Walk x y) : Prop where
  simple : p.IsPath
  length_le : p.length ≤ h
  inside : ∀ v ∈ p.support, v ∈ U
  avoids : Disjoint (interior p) B

theorem ValidPath.mono_ban {U B B' : Finset V} {h : ℕ} {x y : V} {p : G.Walk x y}
    (hp : ValidPath U B h p) (hs : B' ⊆ B) : ValidPath U B' h p :=
  { hp with avoids := hp.avoids.mono_right hs }

/-- Adapter for a host-walk oracle stated with two finite deletion sets. It need only
handle vertex bans *in the domain and excluding both terminals*, and physical host edges
with both ends in `U`. The degree test counts incident forbidden edges once each. -/
theorem ShortPathOracle.of_edgeFinset [Fintype V] [DecidableEq V] [Fintype G.edgeSet]
    {U : Finset V} {h F Dmax : ℕ}
    (find : ∀ {x y : V}, x ∈ U → y ∈ U → x ≠ y → ∀ (B : Finset V) (E : Finset (Sym2 V)),
      B ⊆ U → x ∉ B → y ∉ B → B.card ≤ F → E ⊆ G.edgeFinset → E ⊆ U.sym2 →
      (∀ v : V, (E.filter (v ∈ ·)).card ≤ Dmax) →
      ∃ p : G.Walk x y, ValidPath U B h p ∧ ∀ e ∈ p.edges, e ∉ E) :
    ShortPathOracle G U h F Dmax := by
  classical
  intro x y hx hy hne B R hB hR
  let B' := (B ∩ U) \ {x, y}
  let E := (G.edgeFinset ∩ R.edgeFinset) ∩ U.sym2
  have hsub : E ⊆ R.edgeFinset := inter_subset_left.trans inter_subset_right
  have hdeg (v : V) : (E.filter (v ∈ ·)).card ≤ Dmax := by
    apply (card_le_card (filter_subset_filter _ hsub)).trans
    rw [← R.incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
    simpa only [degree, neighborFinset_eq_filter] using hR v
  have hB' : B'.card ≤ F := (card_le_card (show B' ⊆ B from sdiff_subset.trans inter_subset_left)).trans hB
  obtain ⟨p, hp, havoid⟩ := find hx hy hne B' E (sdiff_subset.trans inter_subset_right)
    (by simp [B']) (by simp [B']) hB' (inter_subset_left.trans inter_subset_left) inter_subset_right hdeg
  have ok (e) (he : e ∈ p.edges) : e ∈ (G \ R).edgeSet := by
    have hG := p.edges_subset_edgeSet he
    rw [edgeSet_sdiff]
    refine ⟨hG, fun heR => havoid e he ?_⟩
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_edgeFinset.mpr hG, mem_edgeFinset.mpr heR⟩,
      Finset.mem_sym2_iff.mpr fun v hv => hp.inside v (Walk.mem_support_of_mem_edges he hv)⟩
  refine ⟨p.transfer _ ok, hp.simple.transfer ok, ?_, ?_, ?_⟩
  · simpa only [Walk.length_transfer] using hp.length_le
  · simpa only [Walk.support_transfer] using hp.inside
  · intro v hv hvx hvy hvB
    rw [Walk.support_transfer] at hv
    exact Finset.disjoint_left.mp hp.avoids (mem_interior.mpr ⟨hv, hvx, hvy⟩)
      (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvB, hp.inside v hv⟩, by simp [hvx, hvy]⟩)

/-- Commit in `G` rather than `G \ R`, retaining actual edge disjointness from `R`.
Equal endpoints need no oracle call. -/
theorem ShortPathOracle.path [Fintype V] {U : Finset V} {h F Dmax : ℕ}
    (oracle : ShortPathOracle G U h F Dmax) {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (B : Finset V) (R : SimpleGraph V) [∀ v, Fintype (R.neighborSet v)]
    (hF : B.card ≤ F) (hD : ∀ v, R.degree v ≤ Dmax) :
    ∃ p : G.Walk x y, ValidPath U B h p ∧ Disjoint p.edgeSet R.edgeSet := by
  classical
  obtain rfl | hne := eq_or_ne x y
  · refine ⟨.nil, ⟨Walk.IsPath.nil, by simp, by simpa using hx, ?_⟩, by simp⟩
    simp [Finset.disjoint_left]
  obtain ⟨p, hp, hl, hU, hB⟩ := oracle hx hy hne B R hF (fun v => by
    apply le_trans ?_ (hD v)
    rw [← card_neighborFinset_eq_degree]
    apply card_le_card
    intro w hw
    simp only [mem_filter] at hw
    exact (R.mem_neighborFinset v w).mpr hw.2)
  let w := p.mapLe (sdiff_le : G \ R ≤ G)
  have hsup : w.support = p.support := Walk.support_mapLe_eq_support ..
  refine ⟨w, ⟨hp.mapLe _, (p.length_mapLe _).le.trans hl, hsup ▸ hU, ?_⟩, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv
    obtain ⟨hm, hx', hy'⟩ := mem_interior.mp hv
    exact hB v (hsup ▸ hm) hx' hy'
  · rw [show w.edgeSet = p.edgeSet from Walk.edgeSet_mapLe_eq_edgeSet ..]
    apply Set.disjoint_left.mpr
    intro e he
    have he' := p.edges_subset_edgeSet he
    rw [edgeSet_sdiff] at he'
    exact he'.2

/-- Per-request budget. The total is the cardinality of the request type, not of the
vertex type. `of_bounds` supplies this budget using uniform upper bounds. -/
structure Budget [Fintype ι] (r : ι → Request V Γ) (h F Dmax b load : ℕ) : Prop where
  cap_pos : 0 < b
  terminal_le : ∀ v, terminalUses r univ v ≤ load
  degree_room : 2*b + load ≤ Dmax
  ban_room : ∀ i, (r i).ban.card + (peers r i).card*(h+2) + Fintype.card ι*h/b ≤ F

/-- Uniform arithmetic sufficient for the entire family. In particular singleton groups
(no other ports to protect) incur no `h+2` charge. -/
theorem Budget.of_bounds [Fintype ι] {r : ι → Request V Γ} {h F Dmax b load T g A : ℕ}
    (hb : 0 < b) (hT : Fintype.card ι ≤ T) (ht : ∀ v, terminalUses r univ v ≤ load)
    (hg : ∀ i, (groupMembers r i).card ≤ g) (ha : ∀ i, (r i).ban.card ≤ A)
    (hD : 2*b + load ≤ Dmax) (hF : A + (g-1)*(h+2) + T*h/b ≤ F) :
    Budget r h F Dmax b load := by
  refine ⟨hb, ht, hD, fun i => le_trans ?_ hF⟩
  rw [card_peers]
  exact Nat.add_le_add (Nat.add_le_add (ha i) (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hg i) 1)))
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ hT))

/-- The invariant on a set of committed requests. Values of `p` off `s` are ignored.
Static bans protect even uncommitted group ports. Point routes have empty interior and edges. -/
structure PartialRouting [Fintype ι] (U : ι → Finset V) (r : ι → Request V Γ) (h b : ℕ)
    (s : Finset ι) (p : Routes G r) : Prop where
  valid : ∀ i ∈ s, ValidPath (U i) (staticBan r i) h (p i)
  separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (r i).group = (r j).group →
    Disjoint (interior (p i)) (interior (p j))
  edges_nodup : (edgeSum s p).Nodup
  uses_le : ∀ v, interiorUses s p v ≤ b

/-- The actual degree bound holds at every step, even at a capped terminal. -/
theorem PartialRouting.degree_le [Fintype V] [Fintype ι] {r : ι → Request V Γ} {U : ι → Finset V}
    {h b load : ℕ} {s : Finset ι} {p : Routes G r} (old : PartialRouting U r h b s p)
    (ht : ∀ v, terminalUses r univ v ≤ load) (v : V) [Fintype ((usedGraph s p).neighborSet v)] :
    (usedGraph s p).degree v ≤ 2*b + load := by
  have hsub : terminalUses r s v ≤ terminalUses r univ v := sum_le_sum_of_subset (subset_univ _)
  exact (usedGraph_degree_le old.edges_nodup (fun j hj => (old.valid j hj).simple) v).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (old.uses_le v)) (hsub.trans (ht v)))

private theorem sum_insert_update [DecidableEq ι] {α : ι → Type*} {M : Type*} [AddCommMonoid M]
    (f : (j : ι) → α j → M) (p : ∀ j, α j) {s : Finset ι} {i : ι} (hi : i ∉ s) (w : α i) :
    ∑ j ∈ insert i s, f j (Function.update p i w j) = f i w + ∑ j ∈ s, f j (p j) := by
  rw [sum_insert hi, Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

/-- Add *any* next request. The old walks are untouched, and every interior of the new walk
was strictly below the cap beforehand. The short-path oracle is needed only in its domain. -/
theorem PartialRouting.extend [Fintype V] [Fintype ι] [DecidableEq ι] {r : ι → Request V Γ} {U : ι → Finset V}
    {h F Dmax b load : ℕ} {s : Finset ι} {p : Routes G r} (old : PartialRouting U r h b s p)
    {i : ι} (hi : i ∉ s) (oracle : ShortPathOracle G (U i) h F Dmax)
    (hx : (r i).src ∈ U i) (hy : (r i).dst ∈ U i) (budget : Budget r h F Dmax b load) :
    ∃ p' : Routes G r, PartialRouting U r h b (insert i s) p' ∧
      (∀ j, j ≠ i → p' j = p j) ∧ ∀ v ∈ interior (p' i), interiorUses s p v < b := by
  classical
  let B := blocked r s p b i
  have hB : B.card ≤ F := by
    apply (blocked_card_le budget.cap_pos (fun j hj => (old.valid j hj).length_le) i).trans
    exact (Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ (card_le_univ s))) _).trans
      (budget.ban_room i)
  obtain ⟨w, hw, hdis⟩ := oracle.path hx hy B (usedGraph s p) hB
    (fun v => (old.degree_le budget.terminal_le v).trans budget.degree_room)
  let p' : Routes G r := Function.update p i w
  have hnew : p' i = w := Function.update_self ..
  have hrest (j) (hj : j ≠ i) : p' j = p j := Function.update_of_ne hj ..
  have hstay (j) (hj : j ∈ s) := hrest j (ne_of_mem_of_not_mem hj hi)
  have hlive (v) (hv : v ∈ interior w) : interiorUses s p v < b := by
    apply lt_of_not_ge
    intro h
    exact Finset.disjoint_left.mp hw.avoids hv (mem_union_right _ (mem_capped.mpr h))
  have hsep (j) (hj : j ∈ s) (hg : (r i).group = (r j).group) :
      Disjoint (interior w) (interior (p j)) := by
    apply hw.avoids.mono_right
    intro v hv
    simp only [B, blocked, mem_union, mem_biUnion, mem_inter]
    exact Or.inl (Or.inr ⟨j, ⟨mem_peers.mpr ⟨ne_of_mem_of_not_mem hj hi, hg.symm⟩, hj⟩, hv⟩)
  refine ⟨p', ⟨?_, ?_, ?_, ?_⟩, hrest, hnew ▸ hlive⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [hnew]; exact hw.mono_ban (subset_union_left.trans subset_union_left)
    · rw [hstay j hj]; exact old.valid j hj
  · intro j hj k hk hjk hg
    by_cases hji : j = i
    · subst j
      have hk' := (mem_insert.mp hk).resolve_left hjk.symm
      rw [hnew, hstay k hk']; exact hsep k hk' hg
    · have hj' := (mem_insert.mp hj).resolve_left hji
      by_cases hki : k = i
      · subst k; rw [hstay j hj', hnew]; exact (hsep j hj' hg.symm).symm
      · have hk' := (mem_insert.mp hk).resolve_left hki
        rw [hstay j hj', hstay k hk']; exact old.separate j hj' k hk' hjk hg
  · have he : edgeSum (insert i s) p' = (w.edges : Multiset (Sym2 V)) + edgeSum s p :=
      sum_insert_update (fun j (t : G.Walk (r j).src (r j).dst) => (t.edges : Multiset (Sym2 V))) p hi w
    rw [he, Multiset.nodup_add]
    refine ⟨hw.simple.edges_nodup, old.edges_nodup, Multiset.disjoint_left.mpr fun he he' => ?_⟩
    exact Set.disjoint_left.mp hdis he (mem_usedGraph.mpr he')
  · intro v
    have hu : interiorUses (insert i s) p' v =
        (if v ∈ interior w then 1 else 0) + interiorUses s p v :=
      sum_insert_update (fun _ t => if v ∈ interior t then 1 else 0) p hi w
    rw [hu]; split_ifs with hv
    · have := hlive v hv; omega
    · simpa using old.uses_le v

/-- Completed routing certificate. Only shared *endpoints* can remain as intersections
inside a group. There is no vertex-disjointness requirement between different groups. -/
structure IsRouting [Fintype V] [Fintype ι] (U : ι → Finset V) (r : ι → Request V Γ)
    (h b load : ℕ) (p : Routes G r) : Prop where
  simple : ∀ i, (p i).IsPath
  length_le : ∀ i, (p i).length ≤ h
  inside : ∀ i, ∀ v ∈ (p i).support, v ∈ U i
  avoids : ∀ i, Disjoint (interior (p i)) (r i).ban
  group_avoids : ∀ {i j}, i ≠ j → (r i).group = (r j).group → ∀ v ∈ interior (p i), v ∉ (p j).support
  edges_le : ∀ [Fintype G.edgeSet], edgeSum univ p ≤ G.edgeFinset.val
  interior_le : ∀ v, interiorUses univ p v ≤ b
  capped_le : (capped univ p b).card ≤ Fintype.card ι*h/b
  degree_le : ∀ v [Fintype ((usedGraph univ p).neighborSet v)], (usedGraph univ p).degree v ≤ 2*b + load

section Solve
variable [Fintype V] [Fintype ι] {r : ι → Request V Γ} {U : ι → Finset V} {h F Dmax b load : ℕ}

theorem PartialRouting.finish {p : Routes G r} (old : PartialRouting U r h b univ p)
    (hb : 0 < b) (ht : ∀ v, terminalUses r univ v ≤ load) : IsRouting U r h b load p := by
  classical
  have valid i := old.valid i (mem_univ i)
  refine ⟨fun i => (valid i).simple, fun i => (valid i).length_le, fun i => (valid i).inside,
    fun i => (valid i).avoids.mono_right subset_union_left, ?_, ?_, old.uses_le,
    by simpa only [card_univ] using capped_card_le (s := univ) (p := p) hb (fun i _ => (valid i).length_le),
    fun v _ => old.degree_le ht v⟩
  · intro i j hne hg v hv hm
    have hpeer := mem_peers.mpr ⟨hne.symm, hg.symm⟩
    have hports : v ∉ ({(r j).src, (r j).dst} : Finset V) := fun he =>
      Finset.disjoint_left.mp (valid i).avoids hv (mem_union_right _ (mem_biUnion.mpr ⟨j, hpeer, he⟩))
    rw [mem_insert, mem_singleton, not_or] at hports
    exact Finset.disjoint_left.mp (old.separate i (mem_univ _) j (mem_univ _) hne hg) hv
      (mem_interior.mpr ⟨hm, hports⟩)
  · intro inst
    rw [← usedGraph_edges old.edges_nodup]
    exact val_le_iff.mpr (edgeFinset_mono (usedGraph_le ..))

/-- Route a finite family, in possibly varying domains but with a *common physical edge
ledger*. The per-request budget allows different ban sizes and group sizes. -/
theorem exists_routing_of_budget (oracle : ∀ i, ShortPathOracle G (U i) h F Dmax)
    (ends : ∀ i, (r i).src ∈ U i ∧ (r i).dst ∈ U i) (budget : Budget r h F Dmax b load) :
    ∃ p : Routes G r, IsRouting U r h b load p := by
  classical
  have build (s : Finset ι) : ∃ p : Routes G r, PartialRouting U r h b s p := by
    induction s using Finset.induction_on with
    | empty =>
      -- The total dependent function needs values even on uncommitted indices. None of
      -- these placeholders are in the ledger; each is overwritten at its insertion.
      have possible (i) : Nonempty (G.Walk (r i).src (r i).dst) := by
        obtain ⟨w, _, _⟩ := ShortPathOracle.path (oracle i) (ends i).1 (ends i).2 ∅ ⊥ (by simp) (by simp)
        exact ⟨w⟩
      exact ⟨fun i => Classical.choice (possible i), by
        constructor <;> simp [edgeSum, interiorUses]⟩
    | insert i s hi ih =>
      obtain ⟨p, old⟩ := ih
      obtain ⟨p', h', _⟩ := old.extend hi (oracle i) (ends i).1 (ends i).2 budget
      exact ⟨p', h'⟩
  obtain ⟨p, hp⟩ := build univ
  exact ⟨p, hp.finish budget.cap_pos budget.terminal_le⟩

/-- Common-domain interface with explicit arithmetic. `T` can be an upper bound on the
number of requests. All divisions are natural floor divisions; the cap must be positive. -/
theorem exists_routing {D : Finset V} {T g A : ℕ} (oracle : ShortPathOracle G D h F Dmax)
    (ends : ∀ i, (r i).src ∈ D ∧ (r i).dst ∈ D) (hb : 0 < b) (hT : Fintype.card ι ≤ T)
    (ht : ∀ v, terminalUses r univ v ≤ load) (hg : ∀ i, (groupMembers r i).card ≤ g)
    (ha : ∀ i, (r i).ban.card ≤ A) (hD : 2*b + load ≤ Dmax)
    (hF : A + (g-1)*(h+2) + T*h/b ≤ F) :
    ∃ p : Routes G r, IsRouting (fun _ => D) r h b load p :=
  exists_routing_of_budget (fun _ => oracle) ends (.of_bounds hb hT ht hg ha hD hF)

variable {p : Routes G r}

/-- A coincident-port visit is literally a point walk (`Walk.Nil`, usable with dependent
endpoints), not a short closed tour. -/
theorem IsRouting.nil_iff (sol : IsRouting U r h b load p) (i : ι) :
    (p i).Nil ↔ (r i).src = (r i).dst := (sol.simple i).nil_iff_eq

theorem IsRouting.edges_nodup (sol : IsRouting U r h b load p) : (edgeSum univ p).Nodup := by
  classical
  exact Multiset.nodup_of_le sol.edges_le G.edgeFinset.nodup

/-- The pointwise occurrence estimate before replacing either term by its uniform cap. -/
theorem IsRouting.degree_le_occurrences (sol : IsRouting U r h b load p) (v : V)
    [Fintype ((usedGraph univ p).neighborSet v)] : (usedGraph univ p).degree v ≤
      2 * interiorUses univ p v + terminalUses r univ v :=
  usedGraph_degree_le sol.edges_nodup (fun i _ => sol.simple i) v

/-- The ledger as a physical edge finset with exactly the certified multiplicities. -/
theorem IsRouting.used_edges (sol : IsRouting U r h b load p) [Fintype (usedGraph univ p).edgeSet] :
    (usedGraph univ p).edgeFinset.val = edgeSum univ p := usedGraph_edges sol.edges_nodup

/-- No edge, in either orientation, occurs in two different routes. -/
theorem IsRouting.disjoint_edges (sol : IsRouting U r h b load p) {i j : ι} (hne : i ≠ j) :
    Disjoint (p i).edgeSet (p j).edgeSet := by
  classical
  have hn := sol.edges_nodup
  rw [edgeSum, ← add_sum_erase univ _ (mem_univ i)] at hn
  apply Set.disjoint_left.mpr
  intro e hi hj
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2 hi
    (Multiset.mem_sum.mpr ⟨j, mem_erase.mpr ⟨hne.symm, mem_univ _⟩, hj⟩)

/-- Distinct slots on a child cycle have disjoint port sets. This extra premise turns
the internal group guarantee into full support disjointness, even for point walks. -/
theorem IsRouting.disjoint_support [DecidableEq V] (sol : IsRouting U r h b load p) {i j : ι} (hne : i ≠ j)
    (hg : (r i).group = (r j).group)
    (hports : Disjoint ({(r i).src, (r i).dst} : Finset V) {(r j).src, (r j).dst}) :
    (p i).support.Disjoint (p j).support := by
  intro v hi hj
  by_cases he : v ∈ ({(r i).src, (r i).dst} : Finset V)
  · have hj' := Finset.disjoint_left.mp hports he
    rw [mem_insert, mem_singleton, not_or] at hj'
    exact sol.group_avoids hne.symm hg.symm v (mem_interior.mpr ⟨hj, hj'⟩) hi
  · rw [mem_insert, mem_singleton, not_or] at he
    exact sol.group_avoids hne hg v (mem_interior.mpr ⟨hi, he⟩) hj

/-- Ready for supported deletion / cut retention on a common enclosing seed `A`. -/
theorem IsRouting.supported (sol : IsRouting U r h b load p) {A : Finset V} (hU : ∀ i, U i ⊆ A)
    {x y : V} (hxy : (usedGraph univ p).Adj x y) : x ∈ A :=
  usedGraph_supported (fun i _ v hv => hU i (sol.inside i v hv)) hxy

end Solve
end EG184.Routing
