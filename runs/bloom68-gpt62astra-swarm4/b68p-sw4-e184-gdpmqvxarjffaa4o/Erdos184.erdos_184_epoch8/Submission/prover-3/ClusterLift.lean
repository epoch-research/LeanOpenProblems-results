import Submission.Kernel

/-!
# Splitting the representatives in a last-spoke contraction

`Model.quotient` remembers just one spoke (to `rep y`) for each leaf `y ∈ F`.
In `Model.actual` its end in the cluster is `port y`. `prepare` compiles an arbitrary
partition of the quotient into a list of requests; supplying simple routes in the
indicated clusters lifts the *same* pieces, with an exact multiset edge identity.
`lift` dispatches the requests to an edge-disjoint router. No connectivity, numerical
bounds, or choice of routing algorithm is built into the contraction lemma.
-/

namespace EG.ClusterLift

universe u
variable {V : Type u}

/-- `W` is the outside ground, `T` the representatives, `F` the outside leaves of the
last spokes, and `J` the ordinary outside edges. Clusters may contain vertices of `T`;
they need not exhaust the ambient vertex type. All maps need specifications only on
the indicated finite sets. -/
structure Model (V : Type u) where
  W : Finset V
  T : Finset V
  F : Finset V
  J : Finset (Sym2 V)
  rep : V → V
  port : V → V
  C : V → Finset V
  leaves : F ⊆ W
  separate : Disjoint W T
  reps : ∀ y ∈ F, rep y ∈ T
  ports : ∀ y ∈ F, port y ∈ C (rep y)
  outside : ∀ r ∈ T, Disjoint W (C r)
  clusters : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → Disjoint (C r) (C s)
  ordinary : ∀ e ∈ J, ∀ v ∈ e, v ∈ W

/-- An oriented visit `y − r − z` to a representative. The leaves (rather than just
their ports) distinguish different occurrences, even when port pairs coincide. -/
structure Req (V : Type u) where
  y : V
  r : V
  z : V
  deriving DecidableEq

/-- Multiset accounting also keeps the two ends of *each* request distinct as occurrences. -/
def ends (D : List (Req V)) : List V := D.flatMap fun i => [i.y, i.z]

variable (M : Model V)

namespace Model

def quotient : Multiset (Sym2 V) := M.J.val + M.F.val.map fun y => s(y, M.rep y)
def actual : Multiset (Sym2 V) := M.J.val + M.F.val.map fun y => s(y, M.port y)

/-- Demands passed to the router: no trivial or phantom transition is included. -/
structure Demands (D : List (Req V)) : Prop where
  incidence : (↑(ends D) : Multiset V) ≤ M.F.val
  attached : ∀ i ∈ D, M.rep i.y = i.r ∧ M.rep i.z = i.r ∧ M.port i.y ≠ M.port i.z

/-- Router supplies internal vertices; the ends of each route are fixed. -/
def word (mid : Req V → List V) (i : Req V) : List V := M.port i.y :: (mid i ++ [M.port i.z])
def Paths (D : List (Req V)) (mid : Req V → List V) : Prop :=
  ∀ i ∈ D, (M.word mid i).Nodup ∧ ∀ v ∈ M.word mid i, v ∈ M.C i.r

def used (D : List (Req V)) (mid : Req V → List V) : Multiset (Sym2 V) :=
  ↑(D.flatMap fun i => links (M.word mid i))

variable {M} {D : List (Req V)}

/-- Port incidences, including *both* starts and ends, are charged to distinct spokes. -/
theorem Demands.ports_le (h : M.Demands D) :
    (↑((ends D).map M.port) : Multiset V) ≤ M.F.val.map M.port :=
  Multiset.map_le_map h.incidence

theorem Demands.count_le [DecidableEq V] (h : M.Demands D) (v : V) :
    ((ends D).map M.port).count v ≤ (M.F.val.map M.port).count v :=
  by simpa only [Multiset.coe_count] using Multiset.le_iff_count.mp h.ports_le v

/-- In fact each dispatched request costs *two* distinct quotient spokes. -/
theorem Demands.total_le (h : M.Demands D) : 2 * D.length ≤ M.F.card := by
  have hl : (ends D).length = 2 * D.length := by
    clear h; induction D with
    | nil => rfl
    | cons i D ih => simp [ends, Nat.mul_add] at ih ⊢; omega
  exact hl ▸ Multiset.card_le_card h.incidence

/-- Each leaf in a request is an actual outside spoke leaf. -/
theorem Demands.leaves (h : M.Demands D) {i : Req V} (hi : i ∈ D) : i.y ∈ M.F ∧ i.z ∈ M.F :=
  ⟨Multiset.mem_of_le h.incidence (List.mem_flatMap_of_mem hi (List.Mem.head _)),
   Multiset.mem_of_le h.incidence (List.mem_flatMap_of_mem hi (List.Mem.tail _ (.head _)))⟩

end Model

private theorem castCat {α : Type*} (l t : List α) :
    (↑(l ++ t) : Multiset α) = ↑l + ↑t := rfl

private theorem notW {r : V} (hr : r ∈ M.T) : r ∉ M.W :=
  fun h => Finset.disjoint_left.mp M.separate h hr

open scoped Classical in
/-- Decode the outside endpoint of a spoke. Only the values on quotient edges matter. -/
private noncomputable def leaf : Sym2 V → Option V :=
  Sym2.lift ⟨fun a b => if a ∈ M.W then (if b ∈ M.W then none else some a)
                        else (if b ∈ M.W then some b else none),
    fun a b => by by_cases ha : a ∈ M.W <;> by_cases hb : b ∈ M.W <;> simp [ha, hb]⟩

private noncomputable def uncontract (e : Sym2 V) : Sym2 V := (leaf M e).elim e fun y => s(y, M.port y)

private theorem leafWW {a b : V} (ha : a ∈ M.W) (hb : b ∈ M.W) : leaf M s(a,b) = none := by
  simp [leaf, ha, hb]
private theorem leafWR {y : V} (hy : y ∈ M.F) : leaf M s(y,M.rep y) = some y := by
  simp [leaf, M.leaves hy, notW M (M.reps y hy)]
private theorem leafJ {e : Sym2 V} (he : e ∈ M.J) : leaf M e = none := by
  induction e using Sym2.ind with
  | h a b => exact leafWW M (M.ordinary _ he _ (Sym2.mem_mk_left ..))
                            (M.ordinary _ he _ (Sym2.mem_mk_right ..))

private theorem decodeQ : M.quotient.filterMap (leaf M) = M.F.val := by
  rw [Model.quotient, Multiset.filterMap_add]
  have hj : M.J.val.filterMap (leaf M) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem; intro _ he
    obtain ⟨e, he, hh⟩ := (Multiset.mem_filterMap _ _).mp he
    simp [leafJ M he] at hh
  rw [hj, zero_add]
  suffices hf : ∀ S : Multiset V, (∀ y ∈ S, y ∈ M.F) →
      (S.map fun y => s(y,M.rep y)).filterMap (leaf M) = S from hf _ (fun _ h => h)
  intro S
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    intro h
    have ha := leafWR M (h a (Multiset.mem_cons_self ..))
    simp [ha, ih fun y hy => h y (Multiset.mem_cons_of_mem hy)]

private theorem actualQ : M.quotient.map (uncontract M) = M.actual := by
  rw [Model.quotient, Model.actual, Multiset.map_add, Multiset.map_map]
  congr 1
  · conv_rhs => rw [← Multiset.map_id M.J.val]
    apply Multiset.map_congr rfl
    intro e he
    simp [uncontract, leafJ M he]
  · apply Multiset.map_congr rfl
    intro y hy
    simp [uncontract, leafWR M hy]

/-- Allowed oriented quotient adjacencies. This presentation makes independence of
representatives and uniqueness of the attached representative visible to the parser. -/
private def Adj (a b : V) : Prop :=
  (a ∈ M.W ∧ b ∈ M.W) ∨ (a ∈ M.F ∧ b = M.rep a) ∨ (b ∈ M.F ∧ a = M.rep b)

private theorem adj_of_mem {a b : V} (h : s(a,b) ∈ M.quotient) : Adj M a b := by
  rcases Multiset.mem_add.mp h with h | h
  · exact Or.inl ⟨M.ordinary _ h _ (Sym2.mem_mk_left ..), M.ordinary _ h _ (Sym2.mem_mk_right ..)⟩
  · obtain ⟨y, hy, e⟩ := Multiset.mem_map.mp h
    rcases Sym2.eq_iff.mp e.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hy, rfl⟩)
    · exact Or.inr (Or.inr ⟨hy, rfl⟩)

private theorem adj_of_not_left {r z : V} (hr : r ∉ M.W) (h : Adj M r z) :
    z ∈ M.F ∧ r = M.rep z := by
  rcases h with h | h | h
  · exact (hr h.1).elim
  · exact (hr (M.leaves h.1)).elim
  · exact h
private theorem adj_of_not_right {y r : V} (hr : r ∉ M.W) (h : Adj M y r) :
    y ∈ M.F ∧ r = M.rep y := by
  rcases h with h | h | h
  · exact (hr h.2).elim
  · exact h
  · exact (hr (M.leaves h.1)).elim

private theorem chain_of_mem : ∀ p : List V, (∀ e ∈ links p, e ∈ M.quotient) → p.IsChain (Adj M)
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: b :: t, h => List.isChain_cons_cons.mpr ⟨adj_of_mem M (h _ (.head _)),
        chain_of_mem (b :: t) fun e he => h e (.tail _ he)⟩

/-- A parsed quotient walk between outside vertices. `pass` consumes the two actual
spoke occurrences adjacent to a visit, *not* two arbitrary spokes of the same color. -/
private inductive Trace : V → V → Type u where
  | nil (x : V) (hx : x ∈ M.W) : Trace x x
  | step {y z w : V} (hy : y ∈ M.W) (tail : Trace z w) : Trace y w
  | pass {y z w : V} (hy : y ∈ M.F) (hz : z ∈ M.F) (hr : M.rep y = M.rep z)
      (tail : Trace z w) : Trace y w

namespace Trace

variable {M} {y z w : V}

/-- The open body excludes its very last vertex; this is exactly the list on which
`CycleSeq` requires `Nodup`. -/
private def body : {a b : V} → Trace M a b → List V
  | _, _, .nil _ _ => []
  | y, _, .step _ t => y :: body t
  | y, _, .pass _ _ _ t => y :: M.rep y :: body t

private theorem start (t : Trace M y z) : y ∈ M.W := by
  cases t with
  | nil _ h | step h _ => exact h
  | pass h _ _ _ => exact M.leaves h

end Trace

private theorem parse (w : V) (hw : w ∈ M.W) : ∀ (t : List V) (y : V), y ∈ M.W →
    (y :: (t ++ [w])).IsChain (Adj M) → ∃ q : Trace M y w, q.body = y :: t
  | [], y, hy, _ => ⟨.step hy (.nil w hw), rfl⟩
  | a :: t, y, hy, hc => by
    obtain ⟨hya, htail⟩ := List.isChain_cons_cons.mp hc
    by_cases ha : a ∈ M.W
    · obtain ⟨q, hq⟩ := parse w hw t a ha htail
      exact ⟨.step hy q, congrArg (y :: ·) hq⟩
    · obtain ⟨hyF, hra⟩ := adj_of_not_right M ha hya
      cases t with
      | nil =>
        obtain ⟨hwF, hrw⟩ := adj_of_not_left M ha (List.isChain_cons_cons.mp htail).1
        exact ⟨.pass hyF hwF (hra.symm.trans hrw) (.nil w hw), by simp [Trace.body, hra]⟩
      | cons b t =>
        obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp htail
        obtain ⟨hbF, hrb⟩ := adj_of_not_left M ha hab
        obtain ⟨q, hq⟩ := parse w hw t b (M.leaves hbF) ht
        exact ⟨.pass hyF hbF (hra.symm.trans hrb) q, by simp [Trace.body, hq, hra]⟩

private def es (p : List V) : Multiset (Sym2 V) := ↑(links p)

private theorem seam (a : V) (post : List V) : ∀ pre : List V,
    links (pre ++ a :: post) = links (pre ++ [a]) ++ links (a :: post)
  | [] => rfl
  | [_] => rfl
  | b :: c :: t => congrArg (s(b,c) :: ·) (seam a post (c :: t))

/-- Starting in `W` needs at most one cyclic shift, since representatives are independent.
It is the multiset of links, not just the edge set, that is invariant under this shift. -/
private theorem cycleTrace {p : List V} (hc : CycleSeq p) (hm : ∀ e ∈ links p, e ∈ M.quotient) :
    ∃ y, ∃ t : Trace M y y, t.body.Nodup ∧ 3 ≤ t.body.length ∧ es (t.body ++ [y]) = es p := by
  obtain ⟨v, b, rfl, hn, hl⟩ := hc
  by_cases hv : v ∈ M.W
  · obtain ⟨q, hq⟩ := parse M v hv b v hv (chain_of_mem M _ hm)
    refine ⟨v, q, hq ▸ hn, ?_, by rw [hq]; rfl⟩
    simpa [hq] using Nat.succ_le_succ hl
  · cases b with
    | nil => simp at hl
    | cons a t =>
      have hadj := (List.isChain_cons_cons.mp (chain_of_mem M _ hm)).1
      have ha := M.leaves (adj_of_not_left M hv hadj).1
      have he : es (a :: ((t ++ [v]) ++ [a])) = es (v :: ((a :: t) ++ [v])) := by
        simp only [List.append_assoc, List.singleton_append]
        change (↑(links ((a :: t) ++ v :: [a])) : Multiset (Sym2 V)) = _
        rw [seam, castCat, add_comm]; rfl
      have hm' (e) (h : e ∈ links (a :: ((t ++ [v]) ++ [a]))) : e ∈ M.quotient := by
        apply hm; change e ∈ es (v :: ((a :: t) ++ [v])); rw [← he]; exact h
      obtain ⟨q, hq⟩ := parse M a ha (t ++ [v]) a ha (chain_of_mem M _ hm')
      refine ⟨a, q, ?_, ?_, by rw [hq]; exact he⟩
      · rw [hq]; exact (List.nodup_append_comm (l₁ := [v]) (l₂ := a :: t)).mp hn
      · simp at hl; simp [hq]; omega

open scoped Classical in
private noncomputable def single (i : Req V) : List (Req V) :=
  if M.port i.y = M.port i.z then [] else [i]

open scoped Classical in
private noncomputable def block (mid : Req V → List V) (i : Req V) : List V :=
  if M.port i.y = M.port i.z then [M.port i.y] else M.word mid i

private theorem paths_append {D E : List (Req V)} {mid : Req V → List V} :
    M.Paths (D ++ E) mid ↔ M.Paths D mid ∧ M.Paths E mid := List.forall_mem_append

private theorem used_append (D E : List (Req V)) (mid : Req V → List V) :
    M.used (D ++ E) mid = M.used D mid + M.used E mid := by
  simp only [Model.used, List.flatMap_append, castCat]

private theorem ends_append (D E : List (Req V)) : ends (D ++ E) = ends D ++ ends E :=
  List.flatMap_append

namespace Trace
variable {M} {y z w : V}

private noncomputable def requests : {a b : V} → Trace M a b → List (Req V)
  | _, _, .nil _ _ => []
  | _, _, .step _ t => requests t
  | y, _, @pass _ _ _ z _ _ _ _ t => single M ⟨y, M.rep y, z⟩ ++ requests t

private theorem attached (q : Trace M y w) : ∀ i ∈ q.requests,
    M.rep i.y = i.r ∧ M.rep i.z = i.r ∧ M.port i.y ≠ M.port i.z := by
  induction q with
  | nil => simp [requests]
  | step _ _ ih => exact ih
  | @pass y z w hy hz hr t ih =>
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · by_cases h : M.port y = M.port z
      · simp [single, h] at hi
      · simp [single, h] at hi; subst i; exact ⟨rfl, hr.symm, h⟩
    · exact ih i hi

private def qedges (q : Trace M y w) : Multiset (Sym2 V) := es (q.body ++ [w])

private theorem body_start (q : Trace M y w) : ∃ l, q.body ++ [w] = y :: l := by
  cases q <;> exact ⟨_, rfl⟩

private theorem qstep (hy : y ∈ M.W) (t : Trace M z w) :
    (step hy t).qedges = {s(y,z)} + t.qedges := by
  obtain ⟨l, hl⟩ := t.body_start
  change es (y :: (t.body ++ [w])) = _ + es (t.body ++ [w]); rw [hl]; rfl

private theorem qpass (hy : y ∈ M.F) (hz : z ∈ M.F) (hr : M.rep y = M.rep z) (t : Trace M z w) :
    (pass hy hz hr t).qedges = ({s(y,M.rep y)} + {s(M.rep y,z)}) + t.qedges := by
  obtain ⟨l, hl⟩ := t.body_start
  change es (y :: M.rep y :: (t.body ++ [w])) = _ + es (t.body ++ [w]); rw [hl]; rfl

end Trace

private theorem filter_one {α β : Type*} (f : α → Option β) (x : α) :
    ({x} : Multiset α).filterMap f = ↑(f x).toList := by
  change (x ::ₘ 0).filterMap f = _
  cases h : f x with
  | none => rw [Multiset.filterMap_cons_none _ _ h]; rfl
  | some b => rw [Multiset.filterMap_cons_some _ _ _ h]; rfl

private theorem leafRW {y z : V} (hz : z ∈ M.F) (hr : M.rep y = M.rep z) :
    leaf M s(M.rep y,z) = some z := by rw [hr, Sym2.eq_swap]; exact leafWR M hz

namespace Trace
variable {M} {y w : V}

private theorem incidence (q : Trace M y w) :
    (↑(ends q.requests) : Multiset V) ≤ q.qedges.filterMap (leaf M) := by
  induction q with
  | nil => exact le_rfl
  | @step y z w hy t ih =>
    simpa only [requests, qstep, Multiset.filterMap_add, filter_one, leafWW M hy t.start,
      Option.toList_none, Multiset.coe_nil, zero_add] using ih
  | @pass y z w hy hz hr t ih =>
    rw [qpass, requests, ends_append, castCat, Multiset.filterMap_add, Multiset.filterMap_add,
      filter_one, filter_one, leafWR M hy, leafRW M hz hr]
    apply add_le_add _ ih
    by_cases he : M.port y = M.port z
    · simp [single, he, ends]
    · simp [single, he, ends]; rfl

end Trace

open scoped Classical in
/-- Every expanded vertex has one possible owner in the simple quotient cycle. -/
private noncomputable def owner (x : V) : V :=
  if h : ∃ r ∈ M.T, x ∈ M.C r then h.choose else x

private theorem ownerW {x : V} (hx : x ∈ M.W) : owner M x = x :=
  dif_neg fun ⟨r, hr, h⟩ => Finset.disjoint_left.mp (M.outside r hr) hx h

private theorem ownerC {r x : V} (hr : r ∈ M.T) (hx : x ∈ M.C r) : owner M x = r := by
  have h : ∃ s ∈ M.T, x ∈ M.C s := ⟨r, hr, hx⟩
  rw [owner, dif_pos h]
  by_contra hn
  exact Finset.disjoint_left.mp (M.clusters _ h.choose_spec.1 _ hr hn) h.choose_spec.2 hx

private theorem blockOK {mid : Req V → List V} {i : Req V} (hy : M.port i.y ∈ M.C i.r)
    (hp : M.Paths (single M i) mid) :
    (block M mid i).Nodup ∧ ∀ v ∈ block M mid i, v ∈ M.C i.r := by
  by_cases h : M.port i.y = M.port i.z
  · simpa [block, h] using h ▸ hy
  · simpa only [block, if_neg h] using hp i (by simp [single, h])

private theorem block_pos (mid : Req V → List V) (i : Req V) : 0 < (block M mid i).length := by
  by_cases h : M.port i.y = M.port i.z <;> simp [block, h, Model.word]

namespace Trace
variable {M} {y w : V}

private noncomputable def expanded (mid : Req V → List V) : {a b : V} → Trace M a b → List V
  | _, _, .nil _ _ => []
  | y, _, .step _ t => y :: expanded mid t
  | y, _, @pass _ _ _ z _ _ _ _ t => y :: (block M mid ⟨y, M.rep y, z⟩ ++ expanded mid t)

private theorem expanded_start (t : Trace M y w) (mid : Req V → List V) :
    ∃ l, t.expanded mid ++ [w] = y :: l := by
  cases t <;> exact ⟨_, rfl⟩

private theorem length_le (t : Trace M y w) (mid : Req V → List V) :
    t.body.length ≤ (t.expanded mid).length := by
  induction t with
  | nil => exact le_rfl
  | step hy t ih => exact Nat.succ_le_succ ih
  | @pass y z _ _ _ _ t ih =>
    have h := block_pos M mid ⟨y,M.rep y,z⟩
    simp only [expanded, body, List.length_cons, List.length_append]; omega

private theorem owner_mem (t : Trace M y w) (mid : Req V → List V) (hp : M.Paths t.requests mid)
    {x : V} (hx : x ∈ t.expanded mid) : owner M x ∈ t.body := by
  induction t with
  | nil => cases hx
  | @step y z w hy t ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x; rw [ownerW M hy]; exact .head _
    · exact .tail _ (ih hp h)
  | @pass y z w hy hz hr t ih =>
    obtain ⟨hp₁, hp₂⟩ := (paths_append M).mp hp
    rcases List.mem_cons.mp hx with h | h
    · subst x; rw [ownerW M (M.leaves hy)]; exact .head _
    rcases List.mem_append.mp h with h | h
    · have hb := blockOK M (M.ports y hy) hp₁
      rw [ownerC M (M.reps y hy) (hb.2 _ h)]; exact .tail _ (.head _)
    · exact .tail _ (.tail _ (ih hp₂ h))

private theorem simple (t : Trace M y w) (hn : t.body.Nodup) (mid : Req V → List V)
    (hp : M.Paths t.requests mid) : (t.expanded mid).Nodup := by
  induction t with
  | nil => exact .nil
  | @step y z w hy t ih =>
    obtain ⟨hy', ht⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨fun h => hy' ?_, ih ht hp⟩
    simpa only [ownerW M hy] using t.owner_mem mid hp h
  | @pass y z w hy hz hr t ih =>
    obtain ⟨hp₁, hp₂⟩ := (paths_append M).mp hp
    obtain ⟨hy', ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hr', ht⟩ := List.nodup_cons.mp ht
    have hb := blockOK M (M.ports y hy) hp₁
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append'.mpr ⟨hb.1, ih ht hp₂, ?_⟩⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact Finset.disjoint_left.mp (M.outside _ (M.reps y hy)) (M.leaves hy) (hb.2 _ h)
      · have hyt : y ∈ t.body := by simpa only [ownerW M (M.leaves hy)] using t.owner_mem mid hp₂ h
        exact hy' (List.mem_cons_of_mem _ hyt)
    · apply List.disjoint_left.mpr
      intro v hv hvt
      apply hr'
      simpa only [ownerC M (M.reps y hy) (hb.2 _ hv)] using t.owner_mem mid hp₂ hvt

/-- A simple quotient circuit expands to a simple circuit, not merely a closed walk.
A trivial transition still contributes its single port vertex to the open body. -/
private theorem cycle (t : Trace M y y) (hn : t.body.Nodup) (hl : 3 ≤ t.body.length)
    (mid : Req V → List V) (hp : M.Paths t.requests mid) : CycleSeq (t.expanded mid ++ [y]) := by
  have hs := t.simple hn mid hp
  have hlen := hl.trans (t.length_le mid)
  obtain ⟨l, he⟩ := t.expanded_start mid
  cases h : t.expanded mid with
  | nil => simp [h] at hlen
  | cons a b =>
    have ha : a = y := (List.cons.inj (h ▸ he)).1
    subst a
    refine ⟨y, b, rfl, h ▸ hs, ?_⟩
    simp [h] at hlen; omega

end Trace

private theorem glued (x a b z : V) (t l : List V) :
    es (x :: ((a :: (t ++ [b])) ++ z :: l)) =
      ({s(x,a)} + {s(b,z)}) + es (a :: (t ++ [b])) + es (z :: l) := by
  simp only [List.cons_append, List.append_assoc]
  change {s(x,a)} + (↑(links ((a :: t) ++ b :: z :: l)) : Multiset (Sym2 V)) = _
  rw [seam, castCat]
  change {s(x,a)} + (es (a :: (t ++ [b])) + ({s(b,z)} + es (z :: l))) = _
  ac_rfl

private theorem blockEdges (mid : Req V → List V) (i : Req V) (l : List V) :
    es (i.y :: (block M mid i ++ i.z :: l)) =
      ({s(i.y,M.port i.y)} + {s(M.port i.z,i.z)}) + M.used (single M i) mid + es (i.z :: l) := by
  by_cases h : M.port i.y = M.port i.z
  · simp only [block, single, if_pos h, Model.used, List.flatMap_nil, Multiset.coe_nil, add_zero]
    rw [← h]; rfl
  · simp only [block, single, if_neg h, Model.used, List.flatMap_singleton]
    exact glued _ _ _ _ _ _

private theorem edgeWW {y z : V} (hy : y ∈ M.W) (hz : z ∈ M.W) :
    uncontract M s(y,z) = s(y,z) := by simp [uncontract, leafWW M hy hz]
private theorem edgeWR {y : V} (hy : y ∈ M.F) :
    uncontract M s(y,M.rep y) = s(y,M.port y) := by simp [uncontract, leafWR M hy]
private theorem edgeRW {y z : V} (hz : z ∈ M.F) (hr : M.rep y = M.rep z) :
    uncontract M s(M.rep y,z) = s(M.port z,z) := by
  rw [uncontract, leafRW M hz hr]; exact Sym2.eq_swap

namespace Trace
variable {M} {y w : V}

private theorem edge_sum (t : Trace M y w) (mid : Req V → List V) :
    es (t.expanded mid ++ [w]) = t.qedges.map (uncontract M) + M.used t.requests mid := by
  induction t with
  | nil => rfl
  | @step y z w hy t ih =>
    rw [qstep, requests, Multiset.map_add, Multiset.map_singleton, edgeWW M hy t.start, add_assoc, ← ih]
    obtain ⟨l, hl⟩ := t.expanded_start mid
    change es (y :: (t.expanded mid ++ [w])) = _ + es (t.expanded mid ++ [w]); rw [hl]; rfl
  | @pass y z w hy hz hr t ih =>
    let i : Req V := ⟨y,M.rep y,z⟩
    have h : es ((pass hy hz hr t).expanded mid ++ [w]) =
        ({s(y,M.port y)} + {s(M.port z,z)}) + M.used (single M i) mid + es (t.expanded mid ++ [w]) := by
      obtain ⟨l, hl⟩ := t.expanded_start mid
      simp only [expanded, List.cons_append, List.append_assoc]
      rw [hl]; exact blockEdges M mid i l
    rw [h, qpass, requests, used_append, Multiset.map_add, Multiset.map_add, Multiset.map_singleton,
      Multiset.map_singleton, edgeWR M hy, edgeRW M hz hr, ih]
    ac_rfl

end Trace

private def Ready (E : Multiset (Sym2 V)) (k : ℕ) : Prop := ∃ D : List (Req V),
  (↑(ends D) : Multiset V) ≤ E.filterMap (leaf M) ∧
  (∀ i ∈ D, M.rep i.y = i.r ∧ M.rep i.z = i.r ∧ M.port i.y ≠ M.port i.z) ∧
  ∀ mid, M.Paths D mid → Part (E.map (uncontract M) + M.used D mid) k

private theorem partOne (p : List V) (h : Legal p) : Part (es p) 1 :=
  ⟨[p], by simpa using h, by simp [es], le_rfl⟩

private theorem ne_port {a : V} (ha : a ∈ M.F) : a ≠ M.port a := by
  intro h
  apply Finset.disjoint_left.mp (M.outside _ (M.reps a ha)) _ (M.ports a ha)
  rw [← h]; exact M.leaves ha

/-- Singleton spokes do not generate requests: they are single edges to the actual port. -/
private theorem singleEdge {a b : V} (hne : a ≠ b) (ha : Adj M a b) :
    ∃ x y, uncontract M s(a,b) = s(x,y) ∧ x ≠ y := by
  rcases ha with ⟨haw, hbw⟩ | ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact ⟨a,b,edgeWW M haw hbw,hne⟩
  · exact ⟨a,M.port a,edgeWR M ha,ne_port M ha⟩
  · exact ⟨M.port b,b,edgeRW M hb rfl,(ne_port M hb).symm⟩

private theorem readyPiece (p : List V) (hp : Legal p) (hm : ∀ e ∈ links p, e ∈ M.quotient) :
    Ready M (es p) 1 := by
  rcases hp with ⟨a,b,rfl,hne⟩ | hc
  · obtain ⟨x,y,he,hxy⟩ := singleEdge M hne (adj_of_mem M (hm _ (.head _)))
    refine ⟨[], Multiset.zero_le _, by simp, fun mid _ => ?_⟩
    change Part (({s(a,b)} : Multiset (Sym2 V)).map (uncontract M) + 0) 1
    rw [add_zero, Multiset.map_singleton, he]
    exact partOne [x,y] (.inl ⟨x,y,rfl,hxy⟩)
  · obtain ⟨y,t,hn,hl,he⟩ := cycleTrace M hc hm
    change t.qedges = es p at he
    refine ⟨t.requests, he ▸ t.incidence, t.attached, fun mid hp => ?_⟩
    rw [← he, ← t.edge_sum mid]
    exact partOne _ (.inr (t.cycle hn hl mid hp))

private theorem addPart {E E' : Multiset (Sym2 V)} {k k' : ℕ} (h : Part E k) (h' : Part E' k') :
    Part (E + E') (k + k') := by
  obtain ⟨P, hp, rfl, hk⟩ := h
  obtain ⟨Q, hq, rfl, hl⟩ := h'
  exact ⟨P ++ Q, List.forall_mem_append.mpr ⟨hp,hq⟩, by rw [List.flatMap_append, castCat],
    by simpa only [List.length_append] using Nat.add_le_add hk hl⟩

private theorem readyAdd {E E' : Multiset (Sym2 V)} {k k' : ℕ} (h : Ready M E k) (h' : Ready M E' k') :
    Ready M (E + E') (k + k') := by
  obtain ⟨D,hd,ha,hp⟩ := h
  obtain ⟨D',hd',ha',hp'⟩ := h'
  refine ⟨D ++ D', ?_, List.forall_mem_append.mpr ⟨ha,ha'⟩, ?_⟩
  · rw [ends_append, castCat, Multiset.filterMap_add]; exact add_le_add hd hd'
  · intro mid hpaths
    obtain ⟨hl, hr⟩ := (paths_append M).mp hpaths
    rw [Multiset.map_add, used_append, add_add_add_comm]
    exact addPart (hp mid hl) (hp' mid hr)

private theorem readyList : ∀ P : List (List V), (∀ p ∈ P, Legal p) →
    (∀ e ∈ P.flatMap links, e ∈ M.quotient) → Ready M (↑(P.flatMap links)) P.length
  | [], _, _ => ⟨[], le_rfl, by simp, fun _ _ => ⟨[], by simp, rfl, le_rfl⟩⟩
  | p :: P, hp, he => by
    have h₁ := readyPiece M p (hp p (.head _)) (fun e h => he e (List.mem_append_left _ h))
    have h₂ := readyList P (fun q h => hp q (.tail _ h)) (fun e h => he e (List.mem_append_right _ h))
    simpa only [es, List.flatMap_cons, castCat, List.length_cons, Nat.add_comm 1] using readyAdd M h₁ h₂

/-- Prepare all requests *before* asking for any routes. For every response consisting of
simple cluster paths, the original outside edges and the uncontracted spokes are covered
with precisely the route edges added (as a multiset), without spending extra pieces.
This interface can be used to retain arbitrary additional properties of a router's response. -/
theorem prepare {k : ℕ} (h : Part M.quotient k) :
    ∃ D, M.Demands D ∧ ∀ mid, M.Paths D mid → Part (M.actual + M.used D mid) k := by
  obtain ⟨P,hp,he,hk⟩ := h
  have hP := readyList M P hp (fun e h => he ▸ (show e ∈ (↑(P.flatMap links) : Multiset _) from h))
  rw [he] at hP
  obtain ⟨D,hd,ha,hl⟩ := hP
  refine ⟨D, ⟨decodeQ M ▸ hd, ha⟩, fun mid hpaths => ?_⟩
  obtain ⟨Q,hQ,hu,hb⟩ := hl mid hpaths
  exact ⟨Q,hQ,by rwa [actualQ] at hu,hb.trans hk⟩

/-- Dispatch the whole list at once. `Good` can track a router's actual used-edge
budget, forbidden edges, transit loads, or other output-dependent guarantees. -/
theorem dispatch {k : ℕ} (h : Part M.quotient k)
    {Good : List (Req V) → (Req V → List V) → Prop}
    (router : ∀ D, M.Demands D → ∃ mid, M.Paths D mid ∧ Good D mid) :
    ∃ D mid, M.Demands D ∧ M.Paths D mid ∧ Good D mid ∧ Part (M.actual + M.used D mid) k := by
  obtain ⟨D, hd, liftD⟩ := prepare M h
  obtain ⟨mid, hp, hg⟩ := router D hd
  exact ⟨D, mid, hd, hp, hg, liftD mid hp⟩

/-- Last-spoke lift with a simple intracluster reservoir `I`. The submultiset router
contract encodes both edge-disjointness and use of only available edges. -/
theorem lift {k : ℕ} (h : Part M.quotient k) (I : Finset (Sym2 V))
    (router : ∀ D, M.Demands D → ∃ mid, M.Paths D mid ∧ M.used D mid ≤ I.val) :
    ∃ U : Finset (Sym2 V), U ⊆ I ∧ Part (M.actual + U.val) k := by
  obtain ⟨D,mid,_,_,hi,hp⟩ := dispatch M h router
  exact ⟨⟨M.used D mid, Multiset.nodup_of_le hi I.nodup⟩, Finset.val_le_iff.mp hi, hp⟩

/- Finite edge sets and batch-router interfaces. -/

namespace Model
section FiniteEdges
variable [DecidableEq V]

/-- The finite edge set on which to invoke the smaller quotient instance. -/
def quotientEdges : Finset (Sym2 V) := M.J ∪ M.F.image (fun y => s(y,M.rep y))
/-- The original outside edges and the actual, unsquashed spokes. -/
def actualEdges : Finset (Sym2 V) := M.J ∪ M.F.image (fun y => s(y,M.port y))

private theorem union_spokes (tip : V → V) (ht : ∀ y ∈ M.F, tip y ∉ M.W) :
    (M.J ∪ M.F.image (fun y => s(y,tip y))).val = M.J.val + M.F.val.map (fun y => s(y,tip y)) := by
  have inj : Set.InjOn (fun y => s(y,tip y)) M.F := by
    intro y hy z hz he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.1
    · exact (ht z hz (h.1 ▸ M.leaves hy)).elim
  have hd : Disjoint M.J (M.F.image (fun y => s(y,tip y))) := by
    apply Finset.disjoint_left.mpr
    intro e hj hs
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
    exact ht y hy (M.ordinary _ hj _ (Sym2.mem_mk_right ..))
  rw [← Finset.disjUnion_eq_union _ _ hd, Finset.disjUnion_val, Finset.image_val_of_injOn inj]

@[simp] theorem quotientEdges_val : M.quotientEdges.val = M.quotient :=
  union_spokes M M.rep (fun y hy => notW M (M.reps y hy))
@[simp] theorem actualEdges_val : M.actualEdges.val = M.actual :=
  union_spokes M M.port (fun y hy hw => Finset.disjoint_left.mp (M.outside _ (M.reps y hy)) hw (M.ports y hy))

/-- Loop-freeness of the ordinary edges suffices for the kernel's quotient support premise. -/
theorem quotientEdges_on (hJ : ∀ e ∈ M.J, ¬ e.IsDiag) : On (M.W ∪ M.T) M.quotientEdges := by
  intro e he
  rcases Finset.mem_union.mp he with hj | hs
  · exact ⟨hJ e hj, fun v hv => Finset.mem_union_left _ (M.ordinary e hj v hv)⟩
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨fun hd => notW M (M.reps y hy) (Sym2.mk_isDiag_iff.mp hd ▸ M.leaves hy), ?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Finset.mem_union_left _ (M.leaves hy)
    · exact Finset.mem_union_right _ (M.reps y hy)

end FiniteEdges

variable {M} {D : List (Req V)} {mid : Req V → List V}

theorem Demands.rep_mem (h : M.Demands D) {i : Req V} (hi : i ∈ D) : i.r ∈ M.T :=
  (h.attached i hi).1 ▸ M.reps _ (h.leaves hi).1

theorem Demands.ports_mem (h : M.Demands D) {i : Req V} (hi : i ∈ D) :
    M.port i.y ∈ M.C i.r ∧ M.port i.z ∈ M.C i.r :=
  ⟨(h.attached i hi).1 ▸ M.ports _ (h.leaves hi).1, (h.attached i hi).2.1 ▸ M.ports _ (h.leaves hi).2⟩

/-- Convenient `List.count` form for a batch oracle, in terms of the pre-contraction
spoke load. This charges incidences at a shared port even when they belong to different pieces. -/
theorem Demands.port_count_le [DecidableEq V] (h : M.Demands D) (v : V) :
    (D.flatMap (fun i => [M.port i.y, M.port i.z])).count v ≤ (M.F.filter (fun y => v = M.port y)).card := by
  simpa [ends, List.map_flatMap, Multiset.count_map, Finset.card] using h.count_le v

/-- Distinct occurrences have distinct labels; no unproved uniqueness of port pairs is used. -/
theorem Demands.nodup (h : M.Demands D) : D.Nodup := by
  have hn := Multiset.coe_nodup.mp (Multiset.nodup_of_le h.incidence M.F.nodup)
  have hs : (D.map Req.y).Sublist (ends D) := by
    clear hn h; induction D with
    | nil => exact .slnil
    | cons i D ih => exact .cons_cons _ (.cons _ ih)
  exact (hs.nodup hn).of_map _

private theorem link_vertices : ∀ l : List V, ∀ e ∈ links l, ∀ v ∈ e, v ∈ l
  | [], _, he => by cases he
  | [_], _, he => by cases he
  | a :: b :: l, _, he => by
    rcases List.mem_cons.mp he with rfl | he
    · intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact .head _
      · exact .tail _ (.head _)
    · exact fun v hv => .tail _ (link_vertices (b :: l) _ he v hv)

private theorem links_simple : ∀ l : List V, l.Nodup → (links l).Nodup
  | [], _ => .nil
  | [_], _ => .nil
  | a :: b :: t, hn => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    exact List.nodup_cons.mpr ⟨fun he => ha (link_vertices (b :: t) _ he _ (Sym2.mem_mk_left ..)),
      links_simple (b :: t) ht⟩

/-- Translate pathwise reservoir membership and pairwise edge-disjointness to the
single submultiset condition of `lift`. Path simplicity supplies within-path edge uniqueness. -/
theorem Paths.used_le (hp : M.Paths D mid) (I : Finset (Sym2 V))
    (hin : ∀ i ∈ D, ∀ e ∈ links (M.word mid i), e ∈ I)
    (sep : D.Pairwise (fun i j => (links (M.word mid i)).Disjoint (links (M.word mid j)))) :
    M.used D mid ≤ I.val := by
  apply (Multiset.le_iff_subset (Multiset.coe_nodup.mpr (List.nodup_flatMap.mpr
    ⟨fun i hi => links_simple _ (hp i hi).1, sep⟩))).mpr
  intro e he
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
  exact hin i hi e he

/-- Every used edge is witnessed by a particular route and lies wholly in its cluster. -/
theorem Paths.inside_used (hp : M.Paths D mid) {e : Sym2 V} (he : e ∈ M.used D mid) :
    ∃ i ∈ D, e ∈ links (M.word mid i) ∧ ∀ v ∈ e, v ∈ M.C i.r := by
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
  exact ⟨i,hi,he,fun v hv => (hp i hi).2 v (link_vertices _ _ he v hv)⟩

/-- No used router edge can be an ordinary edge or an actual spoke. -/
theorem Paths.disjoint_actual (hp : M.Paths D mid) (hd : M.Demands D) : Disjoint M.actual (M.used D mid) := by
  apply Multiset.disjoint_left.mpr
  intro e ha hu
  obtain ⟨i, hi, _, hc⟩ := hp.inside_used hu
  have hw : ∃ v ∈ e, v ∈ M.W := by
    rcases Multiset.mem_add.mp ha with h | h
    · obtain ⟨v,hv⟩ : ∃ v, v ∈ e := by
        induction e using Sym2.ind with | h a b => exact ⟨a,Sym2.mem_mk_left ..⟩
      exact ⟨v,hv,M.ordinary e h v hv⟩
    · obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp h
      exact ⟨v,Sym2.mem_mk_left ..,M.leaves hv⟩
  obtain ⟨v,hv,hw⟩ := hw
  exact Finset.disjoint_left.mp (M.outside _ (hd.rep_mem hi)) hw (hc v hv)

/-- If the router returns a list of `(request, internal vertices)` records in the
requested order, it really is a response function on our request labels. -/
theorem Demands.index_routes (h : M.Demands D) {P : List (Req V × List V)}
    (order : P.map Prod.fst = D) : ∃ mid : Req V → List V, D.map (fun i => (i,mid i)) = P := by
  classical
  let mid := fun (i : Req V) => if hx : ∃ s, (i,s) ∈ P then hx.choose else []
  have hn : (P.map Prod.fst).Nodup := order ▸ h.nodup
  refine ⟨mid, ?_⟩
  rw [← order, List.map_map]
  conv_rhs => rw [← List.map_id P]
  apply List.map_congr_left
  rintro ⟨i,s⟩ hs
  change (i,mid i) = (i,s)
  have hx : ∃ s, (i,s) ∈ P := ⟨s,hs⟩
  change (i,(if hx : ∃ s, (i,s) ∈ P then hx.choose else [])) = _
  rw [dif_pos hx]
  exact List.inj_on_of_nodup_map hn hx.choose_spec hs rfl

/-- Vertex word for a batch router's record, such as an `EG.RouteBatch` solution entry. -/
def recordWord (M : Model V) (a : Req V × List V) : List V := M.port a.1.y :: (a.2 ++ [M.port a.1.z])

/-- Plug in an ordered batch of pairwise edge-disjoint simple paths. The indexing
equality is retained, so external facts about the actual chosen records are not lost. -/
theorem Demands.routes_of_records [DecidableEq V] (h : M.Demands D) (I : Finset (Sym2 V))
    {P : List (Req V × List V)} (order : P.map Prod.fst = D)
    (paths : ∀ a ∈ P, (M.recordWord a).Nodup ∧ ∀ v ∈ M.recordWord a, v ∈ M.C a.1.r)
    (edges : ∀ a ∈ P, ∀ e ∈ links (M.recordWord a), e ∈ I)
    (sep : P.Pairwise (fun a b => Disjoint (links (M.recordWord a)).toFinset (links (M.recordWord b)).toFinset)) :
    ∃ mid, D.map (fun i => (i,mid i)) = P ∧ M.Paths D mid ∧ M.used D mid ≤ I.val := by
  obtain ⟨mid,rfl⟩ := h.index_routes order
  have hp : M.Paths D mid := fun i hi => paths _ (List.mem_map_of_mem hi)
  refine ⟨mid,rfl,hp,hp.used_le I (fun i hi => edges _ (List.mem_map_of_mem hi)) ?_⟩
  apply (List.pairwise_map.mp sep).imp
  intro a b hd
  apply List.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)

end Model

/-- Finset-in, finset-out version. The two output sets are certified disjoint, hence
this is a partition of a simple edge set even when the reservoir also contained other edges. -/
theorem liftFinset [DecidableEq V] {k : ℕ} (h : Part M.quotientEdges.val k) (I : Finset (Sym2 V))
    (router : ∀ D, M.Demands D → ∃ mid, M.Paths D mid ∧ M.used D mid ≤ I.val) :
    ∃ U : Finset (Sym2 V), U ⊆ I ∧ Disjoint M.actualEdges U ∧ Part (M.actualEdges ∪ U).val k := by
  rw [Model.quotientEdges_val] at h
  obtain ⟨D,mid,hd,hp,hi,hl⟩ := dispatch M h router
  let U : Finset (Sym2 V) := ⟨M.used D mid, Multiset.nodup_of_le hi I.nodup⟩
  have hdis : Disjoint M.actualEdges U := Finset.disjoint_val.mp (M.actualEdges_val ▸ hp.disjoint_actual hd)
  refine ⟨U, Finset.val_le_iff.mp hi, hdis, ?_⟩
  rw [← Finset.disjUnion_eq_union _ _ hdis, Finset.disjUnion_val, Model.actualEdges_val]; exact hl

end EG.ClusterLift
