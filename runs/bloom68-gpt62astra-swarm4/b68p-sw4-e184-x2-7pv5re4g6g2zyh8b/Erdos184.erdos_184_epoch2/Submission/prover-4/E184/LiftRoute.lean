import Submission.E184.LiftPiece

/-! # Routing an entire quotient partition

The requests at a bank must be formed *before* choosing its paths: requests of
different cycles, including cycles from different levels, use the same router.
-/

namespace Erdos184.EG.Lift

open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

abbrev Piece (V : Type*) [DecidableEq V] := QPiece (Bank V) V
abbrev Visit (V : Type*) [DecidableEq V] := Turn (Bank V) V

/-- Hypotheses on the family, in addition to each bank's own `enter`, `sep`, `router`. -/
structure Geometry (B : Finset (Bank V)) (φ : V → ℕ) : Prop where
  zones : (B : Set (Bank V)).PairwiseDisjoint Bank.zone
  reserve : ∀ b ∈ B, On b.reserve b.zone
  zoneLevel : ∀ b ∈ B, ∀ x ∈ b.zone, φ x = b.level
  rowLt : ∀ b ∈ B, ∀ r ∈ b.rows, φ r < b.level

/-- All pending incidences, with the bank still a formal left vertex. -/
def allSlots (B : Finset (Bank V)) : Finset (Bank V × V) :=
  B.biUnion fun b ↦ {b} ×ˢ b.rows

@[simp] lemma mem_allSlots {B : Finset (Bank V)} {s : Bank V × V} :
    s ∈ allSlots B ↔ s.1 ∈ B ∧ s.2 ∈ s.1.rows := by
  rcases s with ⟨b,r⟩
  simp [allSlots]

/-- A partition of the union of the level quotients. `uniform` is only local to
a piece, not to all the requests made at a bank. -/
structure Partition (B : Finset (Bank V)) (φ : V → ℕ) (D : Finset (Piece V)) : Prop where
  good : ∀ q ∈ D, q.Good
  disj : (D : Set (Piece V)).PairwiseDisjoint QPiece.slots
  cover : D.biUnion QPiece.slots = allSlots B
  uniform : ∀ q ∈ D, ∃ j, ∀ s ∈ q.slots, φ s.2 = j

variable {B : Finset (Bank V)} {φ : V → ℕ} {D : Finset (Piece V)}

lemma Partition.slot (P : Partition B φ D) {q : Piece V} (hq : q ∈ D)
    {s : Bank V × V} (hs : s ∈ q.slots) : s.1 ∈ B ∧ s.2 ∈ s.1.rows :=
  mem_allSlots.mp <| P.cover ▸ Finset.mem_biUnion.mpr ⟨q,hq,hs⟩

/-- The global request set at `b`, forgetting only the identity of the piece. -/
def requests (D : Finset (Piece V)) (b : Bank V) : Finset (V × V) :=
  ((D.biUnion QPiece.turns).filter fun t ↦ t.bank = b).image Turn.req

lemma mem_requests {b : Bank V} {p : V × V} : p ∈ requests D b ↔
    ∃ q ∈ D, (⟨b,p⟩ : Visit V) ∈ q.turns := by
  constructor
  · intro h
    obtain ⟨⟨c,r⟩, ht, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mp hm
  · rintro ⟨q, hq, ht⟩
    exact Finset.mem_image.mpr ⟨⟨b,p⟩, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,hq,ht⟩, rfl⟩, rfl⟩

lemma Partition.requested {q : Piece V} (hq : q ∈ D) {t : Visit V} (ht : t ∈ q.turns) :
    t.req ∈ requests D t.bank := mem_requests.mpr ⟨q,hq,ht⟩

private lemma endpoint_slot {q : Piece V} {b : Bank V} {p : V × V} (ht : ⟨b,p⟩ ∈ q.turns)
    {r : V} (hr : r ∈ ({p.1,p.2} : Finset V)) : (b,r) ∈ q.slots := by
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact q.src_mem ht
  · obtain rfl := Finset.mem_singleton.mp hr
    exact q.dst_mem ht

/-- The crucial simultaneous validity check. A shared row would give the same
quotient slot, hence the same piece, then the same turn by left-vertex simplicity. -/
theorem Partition.requests_ok (P : Partition B φ D) (b : Bank V) : Requests b.rows (requests D b) := by
  constructor
  · intro p hp
    obtain ⟨q,hq,ht⟩ := mem_requests.mp hp
    exact ⟨(P.slot hq (q.src_mem ht)).2, (P.slot hq (q.dst_mem ht)).2, (P.good q hq).distinct ht⟩
  · intro p hp s hs hps
    obtain ⟨q,hq,ht⟩ := mem_requests.mp hp
    obtain ⟨q',hq',ht'⟩ := mem_requests.mp hs
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    have hqq : q = q' := by
      by_contra hn
      exact Finset.disjoint_left.mp (P.disj hq hq' hn) (endpoint_slot ht hr) (endpoint_slot ht' hr')
    subst q'
    exact hps (congrArg Turn.req ((P.good q hq).unique ht ht' rfl))

/-- All spokes for this quotient piece, and exactly the used route edges. -/
def liftEdges (f : Bank V → (V × V) → List V) (q : Piece V) : ESet V :=
  q.slots.image (fun s ↦ s.1.spoke s.2) ∪ q.turns.biUnion (fun t ↦ pathEdges (f t.bank t.req))

variable {f : Bank V → (V × V) → List V}

/-- Each bank has solved its entire set of requests. -/
def Routed (D : Finset (Piece V)) (f : Bank V → (V × V) → List V) : Prop :=
  ∀ b, Routes b.zone b.reserve b.gate (requests D b) (f b)

private lemma Partition.isPiece (P : Partition B φ D) (G : Geometry B φ) (H : Routed D f)
    (q : Piece V) (hq : q ∈ D) : IsPiece (liftEdges f q) := by
  cases q with
  | single b r =>
    have hs := P.slot hq (s := (b,r)) (by simp [QPiece.slots])
    have hlt := G.rowLt b hs.1 r hs.2
    have he := G.zoneLevel b hs.1 _ (b.enter r hs.2)
    exact Or.inl ⟨b.gate r, r, fun h ↦ by rw [h] at he; omega,
      by simp [liftEdges, QPiece.slots, QPiece.turns, Bank.spoke]⟩
  | cycle ts =>
    let path (t : Visit V) := f t.bank t.req
    have hc : SimpleTurns ts := P.good _ hq
    obtain ⟨j, hj⟩ := P.uniform _ hq
    have turn (t : Visit V) (ht : t ∈ ts) : t ∈ (QPiece.cycle ts).turns := List.mem_toFinset.mpr ht
    have req (t : Visit V) (ht : t ∈ ts) := Partition.requested hq (turn t ht)
    have slot (t : Visit V) (ht : t ∈ ts) := P.slot hq ((QPiece.cycle ts).src_mem (turn t ht))
    have src (t : Visit V) (ht : t ∈ ts) : φ t.src = j := hj _ ((QPiece.cycle ts).src_mem (turn t ht))
    have inside (t : Visit V) (ht : t ∈ ts) := (H t.bank).inside _ (req t ht)
    have hh (t : Visit V) (ht : t ∈ ts) := (H t.bank).head _ (req t ht)
    have hk (t : Visit V) (ht : t ∈ ts) := (H t.bank).last _ (req t ht)
    refine Or.inr ⟨vertices path ts, vertices_nodup hc path (fun t ht ↦ (H t.bank).simple _ (req t ht)) ?_ ?_,
      vertices_length hc path (fun t ht he ↦ ?_), ?_⟩
    · intro t ht u hu hm
      have he := G.zoneLevel u.bank (slot u hu).1 _ (inside u hu _ hm)
      have hlt := G.rowLt u.bank (slot u hu).1 _ (slot u hu).2
      rw [src t ht] at he
      rw [src u hu] at hlt
      omega
    · intro t ht u hu hne x hx hy
      exact Finset.disjoint_left.mp (G.zones (slot t ht).1 (slot u hu).1 hne)
        (inside t ht x hx) (inside u hu x hy)
    · have := hh t ht
      change (path t).head? = _ at this
      simp [he] at this
    · rw [vertices_edges path Bank.gate hc hh hk, Finset.biUnion_union]
      simp [liftEdges, QPiece.slots, QPiece.turns, Finset.biUnion_image, Turn.slots,
        Bank.spoke, path]

/-- Because levels strictly decrease along spokes (from gate to row), an
undirected spoke recovers its oriented endpoints, and its gate recovers the bank. -/
private lemma Geometry.spoke_inj (G : Geometry B φ) {s t : Bank V × V}
    (hs : s.1 ∈ B ∧ s.2 ∈ s.1.rows) (ht : t.1 ∈ B ∧ t.2 ∈ t.1.rows)
    (he : s.1.spoke s.2 = t.1.spoke t.2) : s = t := by
  obtain ⟨b,r⟩ := s
  obtain ⟨c,u⟩ := t
  have hb := b.enter r hs.2
  have hc := c.enter u ht.2
  rcases Sym2.eq_iff.mp he with ⟨hg,hr⟩ | ⟨ha,hd⟩
  · have hbc : b = c := by
      by_contra hn
      exact Finset.disjoint_left.mp (G.zones hs.1 ht.1 hn) hb (hg ▸ hc)
    exact Prod.ext hbc hr
  · have h1 := G.zoneLevel b hs.1 _ hb
    have h2 := G.zoneLevel c ht.1 _ hc
    have h3 := G.rowLt b hs.1 r hs.2
    have h4 := G.rowLt c ht.1 u ht.2
    change b.gate r = u at ha
    change r = c.gate u at hd
    rw [ha] at h1; rw [← hd] at h2
    omega

private lemma Geometry.spoke_not_reserve (G : Geometry B φ) {b c : Bank V} {r : V}
    (hb : b ∈ B) (hr : r ∈ b.rows) (hc : c ∈ B) : b.spoke r ∉ c.reserve := by
  intro he
  have hin := (G.reserve c hc _ he).2
  have hg := G.zoneLevel c hc _ (hin _ (Sym2.mem_mk_left ..))
  have hu := G.zoneLevel c hc _ (hin _ (Sym2.mem_mk_right ..))
  have hb' := G.zoneLevel b hb _ (b.enter r hr)
  have hlt := G.rowLt b hb r hr
  omega

/-- Neither spoke orientation nor the identity of the bank/route can be lost
when quotient labels are erased. This gives edge-disjointness, not a needless
vertex-disjointness condition on different cycles. -/
private lemma Partition.lift_disj (P : Partition B φ D) (G : Geometry B φ) (H : Routed D f) :
    (D : Set (Piece V)).PairwiseDisjoint (liftEdges f) := by
  intro q hq q' hq' hne
  have dis := Finset.disjoint_left.mp (P.disj hq hq' hne)
  have res {w : Piece V} (hw : w ∈ D) {t : Visit V} (ht : t ∈ w.turns) :
      pathEdges (f t.bank t.req) ⊆ t.bank.reserve := (H t.bank).edges _ (Partition.requested hw ht)
  apply Finset.disjoint_left.mpr
  intro e he he'
  rcases Finset.mem_union.mp he with hs | hi <;> rcases Finset.mem_union.mp he' with hs' | hi'
  · obtain ⟨s,hslot,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t,ht,h⟩ := Finset.mem_image.mp hs'
    obtain rfl := G.spoke_inj (P.slot hq' ht) (P.slot hq hslot) h
    exact dis hslot ht
  · obtain ⟨s,hslot,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp hi'
    exact G.spoke_not_reserve (P.slot hq hslot).1 (P.slot hq hslot).2 (P.slot hq' (q'.src_mem ht)).1 (res hq' ht he)
  · obtain ⟨s,hslot,rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp hi
    exact G.spoke_not_reserve (P.slot hq' hslot).1 (P.slot hq' hslot).2 (P.slot hq (q.src_mem ht)).1 (res hq ht he)
  · obtain ⟨⟨b,p⟩,ht,he⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨⟨c,r⟩,hu,he'⟩ := Finset.mem_biUnion.mp hi'
    have hb : b ∈ B := (P.slot hq (q.src_mem ht)).1
    have hc : c ∈ B := (P.slot hq' (q'.src_mem hu)).1
    have hbc : b = c := by
      by_contra hn
      have hb' := (G.reserve b hb e (res hq ht he)).2 _ (Sym2.out_fst_mem e)
      have hc' := (G.reserve c hc e (res hq' hu he')).2 _ (Sym2.out_fst_mem e)
      exact Finset.disjoint_left.mp (G.zones hb hc hn) hb' hc'
    subst c
    by_cases h : p = r
    · subst r; exact dis (q.src_mem ht) (q'.src_mem hu)
    · exact Finset.disjoint_left.mp ((H b).disj (Partition.requested hq ht) (Partition.requested hq' hu) h) he he'

/-- **Simultaneous lifting** with no loss in the number of pieces. -/
theorem Partition.lift (P : Partition B φ D) (G : Geometry B φ) :
    ∃ F : ESet V, B.biUnion Bank.spokes ⊆ F ∧
      F ⊆ B.biUnion (fun b ↦ b.spokes ∪ b.reserve) ∧ Cost F D.card := by
  choose f hf using (fun b : Bank V ↦ b.router _ (P.requests_ok b))
  have H : Routed D f := hf
  refine ⟨D.biUnion (liftEdges f), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨b,hb,hr⟩ := Finset.mem_biUnion.mp he
    obtain ⟨r,hrow,rfl⟩ := Finset.mem_image.mp hr
    have hm : (b,r) ∈ allSlots B := mem_allSlots.mpr ⟨hb,hrow⟩
    rw [← P.cover] at hm
    obtain ⟨q,hq,hs⟩ := Finset.mem_biUnion.mp hm
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)⟩
  · intro e he
    obtain ⟨q,hq,he⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_union.mp he with hs | hi
    · obtain ⟨⟨b,r⟩,hslot,rfl⟩ := Finset.mem_image.mp hs
      have hv := P.slot hq hslot
      exact Finset.mem_biUnion.mpr ⟨b,hv.1,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv.2)⟩
    · obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨t.bank, (P.slot hq (q.src_mem ht)).1,
        Finset.mem_union_right _ ((hf t.bank).edges _ (Partition.requested hq ht) he)⟩
  · simpa using Cost.biUnion D (liftEdges f) (fun _ ↦ 1) (P.lift_disj G H)
      (fun q hq ↦ Cost.piece (P.isPiece G H q hq))

end
end Erdos184.EG.Lift
