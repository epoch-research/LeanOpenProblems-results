import Submission.Graph.FoldLiftCharge

/-! # Online splicing within one cycle

`Z` is the fixed port exclusion for the cycle. The growing set `K` contains
only internal vertices of connectors on *this* cycle. In contrast, the batch
keeps its used edges and its saturated vertices across all cycles.
-/

namespace CyclePartition.FoldLift

open Finset Routes Expander

structure Block where
  turn : Visit
  middle : List ℕ

/-- Equal ports contribute a single vertex and no edge. -/
def Block.tail (b : Block) := if b.turn.x = b.turn.y then [] else b.middle ++ [b.turn.y]
def Block.nodes (b : Block) := b.turn.x :: b.tail
def Block.edges (b : Block) := pathEdges b.nodes

theorem orders_cons (R Q) (v : Visit) (vs) :
    orders R Q (v :: vs) = orders R Q [v] ++ orders R Q vs := by
  by_cases he : v.x = v.y
  · simp [orders_stay _ _ _ he]
  · simp [orders_move _ _ _ he]

structure Fits (M d : ℕ) (qs : List Request) : Prop where
  length : qs.length ≤ 2*M
  load : ∀ z, terminalLoad qs z ≤ d

theorem Fits.right {M d qs rs} (h : Fits M d (qs ++ rs)) : Fits M d rs := by
  refine ⟨(Nat.le_add_left ..).trans (List.length_append ▸ h.length), fun z => ?_⟩
  exact (Nat.le_add_left ..).trans (terminal_append qs rs z ▸ h.load z)

/-- The numeric envelope of `SpliceRoom`, including integer division in the
saturation bound. Both the used-edge bound and the forbidden-set bound here
refer to the actual preceding batch. -/
private theorem supply {Q R s M p d T L} (hex : Expands Q R s) (room : SpliceRoom Q s M p d T L)
    {qs ps} (b : Batch qs ps L T) (fit : Fits M d qs) {A : Vertices} (ha : A.card ≤ 2*p + p*L)
    {x y} (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) :
    ∃ m, IsRoute (R \ used ps) (Q \ (A ∪ saturated ps T)) x y m ∧ m.length + 1 ≤ L := by
  let N := ((2*M+1)*(L+1))/T
  have hsat : (saturated ps T).card ≤ N :=
    (b.saturated_card_le room.pos).trans (Nat.div_le_div_right (Nat.mul_le_mul
      (fit.length.trans (Nat.le_succ _)) (Nat.le_succ L)))
  have hforbid := (card_union_le A (saturated ps T)).trans (Nat.add_le_add ha hsat)
  have hlocal : 2*p + p*L ≤ (p+1)*(L+5) := by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
  have hspace : ((2*T+d : ℕ) : ℝ) + ((2*p+p*L+N : ℕ) : ℝ) < s/2 := by
    apply lt_of_le_of_lt _ room.space
    exact_mod_cast (show 2*T+d+(2*p+p*L+N) ≤ 16*(T+d+(p+1)*(L+5)+N+1) by omega)
  obtain ⟨m,hm,hl⟩ := full_route_ceiling hex (degreeLE_of_incident fun z _ => b.degree_le fit.load z)
    hforbid hspace hx hy hne
  exact ⟨m,hm,hl.trans room.length⟩

/-- One new block, fresh relative to all paths in `ps`, with internal vertices
in `J` avoiding both the ports `Z` and the local previous internals `K`. -/
private structure Pick (R : Edges) (Q Z K : Vertices) (L T : ℕ) (v : Visit)
    (qs : List Request) (ps : List Routed) (b : Block) (J : Vertices) (next : List Routed) : Prop where
  turn : b.turn = v
  simple : b.nodes.Nodup
  covered : ∀ z ∈ b.nodes, z ∈ J ∨ z ∈ v.ports
  inside : J ⊆ Q \ (Z ∪ K)
  cost : J.card ≤ (orders R Q [v]).length * L
  batch : Batch (orders R Q [v] ++ qs) next L T
  reserve : b.edges ⊆ R
  fresh : Disjoint b.edges (used ps)
  occupied : used next = b.edges ∪ used ps

private theorem pick {Q R s M p d T L} (hex : Expands Q R s) (room : SpliceRoom Q s M p d T L)
    {v : Visit} (here : v.x ≠ v.y → v.x ∈ Q ∧ v.y ∈ Q)
    {qs ps} (batch : Batch qs ps L T) (fit : Fits M d qs) {Z K : Vertices}
    (hz : Z.card ≤ 2*p) (hk : K.card ≤ p*L) :
    ∃ b J next, Pick R Q Z K L T v qs ps b J next := by
  by_cases he : v.x = v.y
  · let b : Block := ⟨v,[]⟩
    have hv : b.nodes = [v.x] := by simp [Block.nodes, Block.tail, b, he]
    have hed : b.edges = ∅ := by simp [Block.edges,hv,pathEdges]
    refine ⟨b,∅,ps,⟨rfl,by simp [hv],?_,empty_subset _,by simp,?_,by simp [hed],by simp [hed],by simp [hed]⟩⟩
    · simp [hv,Visit.ports]
    · simpa [orders_stay _ _ _ he] using batch
  · obtain ⟨hx,hy⟩ := here he
    obtain ⟨m,hm,hl⟩ := supply hex room batch fit ((card_union_le Z K).trans (Nat.add_le_add hz hk)) hx hy he
    let b : Block := ⟨v,m⟩
    have hv : b.nodes = v.x :: (m ++ [v.y]) := by simp [b,Block.nodes,Block.tail,he]
    have hed : b.edges = pathEdges (v.x :: (m ++ [v.y])) := congrArg pathEdges hv
    have internal {z} (hz' : z ∈ m) := mem_sdiff.mp (hm.internal z hz')
    refine ⟨b,m.toFinset,⟨v.req R Q,m⟩ :: ps, ⟨rfl,hv ▸ hm.simple,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · intro z hz'
      simp [hv,Visit.ports] at hz' ⊢
      tauto
    · exact fun z hz' => mem_sdiff.mpr ⟨(internal (List.mem_toFinset.mp hz')).1,
        fun h => (internal (List.mem_toFinset.mp hz')).2 (mem_union_left _ h)⟩
    · simp only [orders_move _ _ _ he,orders_nil,List.length_cons,List.length_nil]
      exact (List.toFinset_card_le _).trans (by omega)
    · rw [orders_move _ _ _ he, orders_nil, List.singleton_append]
      apply batch.cons room.pos _ hl
      exact ⟨hm.simple,hm.edges, fun z hz' => mem_sdiff.mpr ⟨(internal hz').1,fun h => (internal hz').2 (mem_union_right _ h)⟩⟩
    · exact hed ▸ hm.edges.trans sdiff_subset
    · exact disjoint_left.mpr fun {e} hb hU => (mem_sdiff.mp (hm.edges (hed ▸ hb))).2 hU
    · exact congrArg (· ∪ used ps) hed.symm

/-- Certificate for the processed visits of a single cycle. The uniqueness
in `simple` is on the *concatenated* vertex list, not just on each path. -/
structure Built (R : Edges) (Q Z : Vertices) (L T : ℕ) (vs : List Visit)
    (qs : List Request) (ps : List Routed) (bs : List Block) (K : Vertices) (next : List Routed) : Prop where
  turns : bs.map Block.turn = vs
  simple : (bs.flatMap Block.nodes).Nodup
  covered : ∀ z ∈ bs.flatMap Block.nodes, z ∈ K ∨ ∃ v ∈ vs, z ∈ v.ports
  inside : K ⊆ Q \ Z
  cost : K.card ≤ (orders R Q vs).length * L
  batch : Batch (orders R Q vs ++ qs) next L T
  reserve : gather Block.edges bs ⊆ R
  fresh : Disjoint (gather Block.edges bs) (used ps)
  occupied : used next = gather Block.edges bs ∪ used ps

private theorem extend {f R Q Z L T vs qs ps bs K prev} (B : Built R Q Z L T vs qs ps bs K prev)
    {v b J next} (P : Pick R Q Z K L T v (orders R Q vs ++ qs) prev b J next)
    (hn : ((v :: vs).map (Visit.label f)).Nodup)
    (he : ∀ c ∈ v :: vs, f c.x = f c.y)
    (hz : ∀ c ∈ v :: vs, ∀ z ∈ c.ports, z ∈ Q → z ∈ Z) :
    Built R Q Z L T (v :: vs) qs ps (b :: bs) (J ∪ K) next := by
  refine ⟨by simp [P.turn,B.turns], ?_, ?_, ?_, ?_, ?_,union_subset P.reserve B.reserve, ?_, ?_⟩
  · apply List.nodup_append.mpr ⟨P.simple,B.simple,?_⟩
    intro z h₁ w h₂ hw
    subst w
    rcases P.covered _ h₁ with hJ | hv
    · obtain ⟨hQ,hout⟩ := mem_sdiff.mp (P.inside hJ)
      rcases B.covered _ h₂ with hK | ⟨c,hc,hz'⟩
      · exact hout (mem_union_right _ hK)
      · exact hout (mem_union_left _ (hz c (.tail _ hc) _ hz' hQ))
    · rcases B.covered _ h₂ with hK | ⟨c,hc,hz'⟩
      · obtain ⟨hQ,hout⟩ := mem_sdiff.mp (B.inside hK)
        exact hout (hz v (.head _) _ hv hQ)
      · have eq := (v.label_eq (he v (.head _)) hv).trans (c.label_eq (he c (.tail _ hc)) hz').symm
        exact (List.nodup_cons.mp hn).1 (eq ▸ List.mem_map_of_mem hc)
  · intro z hm
    rcases List.mem_append.mp hm with hb | hbs
    · rcases P.covered _ hb with hJ | hv
      · exact Or.inl (mem_union_left _ hJ)
      · exact Or.inr ⟨v,.head _,hv⟩
    · rcases B.covered _ hbs with hK | ⟨c,hc,hz'⟩
      · exact Or.inl (mem_union_right _ hK)
      · exact Or.inr ⟨c,.tail _ hc,hz'⟩
  · refine union_subset (fun z hz' => ?_) B.inside
    obtain ⟨hQ,hout⟩ := mem_sdiff.mp (P.inside hz')
    exact mem_sdiff.mpr ⟨hQ,fun h => hout (mem_union_left _ h)⟩
  · rw [orders_cons,List.length_append,Nat.add_mul]
    exact (card_union_le ..).trans (Nat.add_le_add P.cost B.cost)
  · rw [orders_cons,List.append_assoc]; exact P.batch
  · apply disjoint_union_left.mpr ⟨P.fresh.mono_right _, B.fresh⟩
    rw [B.occupied]; exact subset_union_right
  · rw [P.occupied,B.occupied,gather_cons,union_assoc]

/-- Fill the gaps from right to left. The preceding batch `ps` need not be
empty: its internals saturate globally, but do not enter the local set `K`. -/
theorem fill {Q R s M p d T L f} (hex : Expands Q R s) (room : SpliceRoom Q s M p d T L)
    {qs ps} (batch : Batch qs ps L T) {Z : Vertices} (hz : Z.card ≤ 2*p) (vs : List Visit)
    (fit : Fits M d (orders R Q vs ++ qs)) (loc : (orders R Q vs).length ≤ p)
    (hn : (vs.map (Visit.label f)).Nodup) (he : ∀ v ∈ vs, f v.x = f v.y)
    (here : ∀ v ∈ vs, v.x ≠ v.y → v.x ∈ Q ∧ v.y ∈ Q)
    (ports : ∀ v ∈ vs, ∀ z ∈ v.ports, z ∈ Q → z ∈ Z) :
    ∃ bs K next, Built R Q Z L T vs qs ps bs K next := by
  induction vs with
  | nil =>
    exact ⟨[],∅,ps,⟨rfl,.nil,by simp,empty_subset _,by simp,by simpa using batch,empty_subset _,by simp,by simp⟩⟩
  | cons v vs ih =>
    rw [orders_cons,List.append_assoc] at fit
    rw [orders_cons,List.length_append] at loc
    have fit' := fit.right
    obtain ⟨bs,K,prev,B⟩ := ih fit' (by omega) (List.nodup_cons.mp hn).2
      (fun c hc => he c (.tail _ hc)) (fun c hc => here c (.tail _ hc)) (fun c hc => ports c (.tail _ hc))
    obtain ⟨b,J,next,P⟩ := pick hex room (here v (.head _)) B.batch fit' hz
      (B.cost.trans (Nat.mul_le_mul_right L (by omega)))
    exact ⟨_,_,_,extend B P hn he ports⟩

end CyclePartition.FoldLift
