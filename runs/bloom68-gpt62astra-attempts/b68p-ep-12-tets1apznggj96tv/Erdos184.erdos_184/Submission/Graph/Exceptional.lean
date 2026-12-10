import Submission.Graph.PathPartition
import Submission.Graph.ExpanderFamily
import Submission.Graph.FoldData
import Submission.Graph.SparseInduct

/-!
# Closing the boundary at a small exterior shore

Partition the bipartite forward graph into simple paths and drop the end edge
at each exterior terminal. The surviving paths have two distinct terminals in
`Q`. At each such terminal charge its request to an incident forward edge:
there are at most `B.card` charges, independent of the number of paths.
The return paths use one shared reserve and avoid the vertices of their own
forward path. Only the edges actually used for returns are consumed.
-/

namespace CyclePartition
namespace Exceptional

open Finset Expander Routes

private def Across (Q B : Vertices) (J : Edges) : Prop :=
  ∀ ⦃x y : ℕ⦄, s(x,y) ∈ J → (x ∈ Q ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ Q)

private theorem across_of_sub {Q B : Vertices} {J E : Edges} (h : J ⊆ cross Q B E) :
    Across Q B J := by
  intro x y he
  obtain ⟨a, ha, b, hb, eq⟩ := (mem_filter.mp (h he)).2
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨hb, ha⟩

private theorem Across.on {Q B J} (h : Across Q B J) (hd : Disjoint Q B) : On (Q ∪ B) J := by
  intro x y he
  rcases h he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨fun eq => disjoint_left.mp hd (eq ▸ hx) hy, mem_union_left _ hx, mem_union_right _ hy⟩
  · exact ⟨fun eq => disjoint_left.mp hd (eq ▸ hy) hx, mem_union_right _ hx, mem_union_left _ hy⟩

private theorem Across.incident_le {Q B J} (h : Across Q B J) (hd : Disjoint Q B)
    {x : ℕ} (hx : x ∈ Q) : (incident J x).card ≤ B.card := by
  suffices hs : incident J x ⊆ B.image (fun b => s(x,b)) from (card_le_card hs).trans card_image_le
  intro e he
  obtain ⟨he, hxe⟩ := mem_filter.mp he
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hxe
  have hb := (h he).resolve_right fun hh => disjoint_left.mp hd hx hh.1
  exact mem_image.mpr ⟨b, hb.2, rfl⟩

/-- A nontrivial trimmed forward path, with its two surviving terminals. -/
private structure Strand (Q : Vertices) where
  x : ℕ
  m : List ℕ
  y : ℕ
  left : x ∈ Q
  right : y ∈ Q
  simple : (x :: (m ++ [y])).Nodup

private def Strand.verts {Q} (a : Strand Q) := a.x :: (a.m ++ [a.y])
private def Strand.edges {Q} (a : Strand Q) := pathEdges a.verts
private def Strand.back {Q} (R : Edges) (a : Strand Q) : Request := ⟨a.y, a.x, R, Q \ a.verts.toFinset⟩

private theorem Strand.ne {Q} (a : Strand Q) : a.y ≠ a.x := by
  intro eq
  exact (List.nodup_cons.mp a.simple).1 (by simp [eq])

private theorem prepend_edge (x y : ℕ) (t : List ℕ) :
    pathEdges (x :: y :: t) = insert s(x,y) (pathEdges (y :: t)) := by simp [pathEdges]

private theorem append_edge (x : ℕ) (t : List ℕ) (c y : ℕ) :
    pathEdges (x :: ((t ++ [c]) ++ [y])) = insert s(c,y) (pathEdges (x :: (t ++ [c]))) := by
  simpa [List.append_assoc, union_comm, pathEdges] using edges_glue (x :: t) c [y]

private theorem edges_tail (x : ℕ) (l : List ℕ) : pathEdges l ⊆ pathEdges (x :: l) := by
  cases l with
  | nil => simp [pathEdges]
  | cons y t => rw [prepend_edge]; exact subset_insert ..

/-- Adding a discarded end edge costs at most one singleton. -/
private theorem cover_insert {α : Type*} {f : α → Edges} {E l j} (h : Cover f E l j) (e : Sym2 ℕ) :
    Cover f (insert e E) l (j + 1) := by
  refine ⟨h.disj, h.sub.trans (subset_insert ..), ?_⟩
  have hs : insert e E \ gather f l ⊆ insert e (E \ gather f l) := by
    intro z hz
    simp only [mem_sdiff, mem_insert] at hz ⊢
    tauto
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right h.miss 1))

/-- The left terminal is already in `Q`; remove at most the right end edge. -/
private theorem trim_right {Q B J} (h : Across Q B J) {x : ℕ} (hx : x ∈ Q) (l : List ℕ)
    (hn : (x :: l).Nodup) (hs : pathEdges (x :: l) ⊆ J) :
    ∃ ps : List (Strand Q), Cover Strand.edges (pathEdges (x :: l)) ps 1 ∧ ps.length ≤ 1 := by
  obtain rfl | ⟨m, y, rfl⟩ := List.eq_nil_or_concat' l
  · exact ⟨[], Cover.empty _ _ (by simp [pathEdges]), by simp⟩
  by_cases hy : y ∈ Q
  · let p : Strand Q := ⟨x, m, y, hx, hy, hn⟩
    exact ⟨[p], (Cover.one Strand.edges p).mono (by decide), by simp⟩
  obtain rfl | ⟨t, c, rfl⟩ := List.eq_nil_or_concat' m
  · exact ⟨[], Cover.empty _ _ (by simp [pathEdges]), by simp⟩
  have eq := append_edge x t c y
  have he : s(c,y) ∈ J := hs (eq ▸ mem_insert_self ..)
  have hc := ((h he).resolve_right fun hh => hy hh.2).1
  let p : Strand Q := ⟨x, t, c, hx, hc, hn.of_append_left⟩
  exact ⟨[p], eq ▸ cover_insert (Cover.one Strand.edges p) s(c,y), by simp⟩

private theorem trim_one {Q B J} (h : Across Q B J) (l : List ℕ) (hn : l.Nodup) (hs : pathEdges l ⊆ J) :
    ∃ ps : List (Strand Q), Cover Strand.edges (pathEdges l) ps 2 ∧ ps.length ≤ 1 := by
  cases l with
  | nil => exact ⟨[], Cover.empty _ _ (by simp [pathEdges]), by simp⟩
  | cons x l =>
    by_cases hx : x ∈ Q
    · obtain ⟨ps, hp, hl⟩ := trim_right h hx l hn hs
      exact ⟨ps, hp.mono (by decide), hl⟩
    cases l with
    | nil => exact ⟨[], Cover.empty _ _ (by simp [pathEdges]), by simp⟩
    | cons y t =>
      rw [prepend_edge] at hs ⊢
      have he : s(x,y) ∈ J := hs (mem_insert_self ..)
      have hy := ((h he).resolve_left fun hh => hx hh.1).2
      obtain ⟨ps, hp, hl⟩ := trim_right h hy t (List.nodup_cons.mp hn).2 ((subset_insert ..).trans hs)
      exact ⟨ps, cover_insert hp _, hl⟩

private theorem disjoint_gather {α : Type*} {f : α → Edges} {E : Edges} {l : List α}
    (h : ∀ a ∈ l, Disjoint E (f a)) : Disjoint E (gather f l) := by
  refine disjoint_left.mpr fun {e} he hm => ?_
  obtain ⟨a, ha, h'⟩ := mem_gather.mp hm
  exact disjoint_left.mp (h a ha) he h'

private theorem trim_family {Q B J} (h : Across Q B J) (ls : List (List ℕ))
    (hv : ∀ l ∈ ls, l.Nodup ∧ pathEdges l ⊆ J)
    (hd : ls.Pairwise fun a b => Disjoint (pathEdges a) (pathEdges b)) :
    ∃ ps : List (Strand Q), Cover Strand.edges (gather pathEdges ls) ps (2*ls.length) ∧ ps.length ≤ ls.length := by
  induction ls with
  | nil => exact ⟨[], Cover.empty _ _ (by simp), by simp⟩
  | cons l ls ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨us, hu, hlen⟩ := ih (fun b hb => hv b (.tail _ hb)) ht
    obtain ⟨hn, hs⟩ := hv l (.head _)
    obtain ⟨ps, hp, hl⟩ := trim_one h l hn hs
    refine ⟨ps ++ us, (hp.append hu (disjoint_gather hf)).mono ?_, ?_⟩
    · simp only [List.length_cons, Nat.mul_succ]; omega
    · simp only [List.length_append, List.length_cons]; omega

/-- In each disjoint pair of consecutive positions at least one belongs to `B`. -/
private theorem length_pairs {Q B J} (h : Across Q B J) (l : List ℕ) (hs : pathEdges l ⊆ J) :
    l.length ≤ 2*(l.filter (fun v => decide (v ∈ B))).length + 1 := by
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b t =>
      rw [prepend_edge] at hs
      have ht := length_pairs h t ((edges_tail b t).trans ((subset_insert ..).trans hs))
      have he := h (hs (mem_insert_self ..))
      by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> simp_all <;> omega

private theorem vertices_le {Q B J} (h : Across Q B J) (p : Strand Q) (hs : p.edges ⊆ J) :
    p.verts.toFinset.card ≤ 2*B.card + 1 := by
  let bs := p.verts.filter (fun v => decide (v ∈ B))
  have sub : bs.toFinset ⊆ B := fun _ hv => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
  have nodup : bs.Nodup := p.simple.filter _
  have hbs : bs.length ≤ B.card := by simpa only [List.toFinset_card_of_nodup nodup] using card_le_card sub
  exact (List.toFinset_card_le _).trans ((length_pairs h p.verts hs).trans (by change 2*bs.length+1 ≤ _; omega))

private theorem hits_ends (x y : ℕ) (m : List ℕ) :
    let E := pathEdges (x :: (m ++ [y]))
    (incident E x).Nonempty ∧ (incident E y).Nonempty := by
  induction m generalizing x with
  | nil =>
    have he : s(x,y) ∈ pathEdges [x,y] := by simp [pathEdges]
    exact ⟨⟨_, mem_filter.mpr ⟨he, Sym2.mem_mk_left ..⟩⟩, ⟨_, mem_filter.mpr ⟨he, Sym2.mem_mk_right ..⟩⟩⟩
  | cons a t ih =>
    obtain ⟨e, he⟩ := (ih a).2
    have hxa : s(x,a) ∈ pathEdges (x :: a :: (t ++ [y])) := by rw [prepend_edge]; exact mem_insert_self ..
    exact ⟨⟨_, mem_filter.mpr ⟨hxa, Sym2.mem_mk_left ..⟩⟩,
      ⟨e, mem_filter.mpr ⟨edges_tail x _ (mem_filter.mp he).1, (mem_filter.mp he).2⟩⟩⟩

private theorem Strand.charge {Q} (p : Strand Q) (v : ℕ) : [p.y, p.x].count v ≤ (incident p.edges v).card := by
  by_cases hv : v ∈ [p.y, p.x]
  · rw [List.count_eq_one_of_mem (by simp [p.ne]) hv]
    apply card_pos.mpr
    rcases List.mem_cons.mp hv with rfl | h
    · exact (hits_ends p.x p.y p.m).2
    · exact List.mem_singleton.mp h ▸ (hits_ends p.x p.y p.m).1
  · simp [List.count_eq_zero.mpr hv]

/-- Distinct paths charge disjoint incident edge sets. In particular this counts
both ends *together*, so there is no factor of two in the terminal-load bound. -/
private theorem charge_family {Q} (ps : List (Strand Q)) (R : Edges) (v : ℕ)
    (hd : ps.Pairwise fun a b => Disjoint a.edges b.edges) :
    terminalLoad (ps.map (Strand.back R)) v ≤ (incident (gather Strand.edges ps) v).card := by
  induction ps with
  | nil => simp [terminalLoad]
  | cons p ps ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hd
    have sep := disjoint_gather hf
    change ([p.y, p.x] ++ _).count v ≤ _
    rw [List.count_append, gather_cons, incident, filter_union, card_union_of_disjoint (disjoint_filter_filter sep)]
    exact Nat.add_le_add (p.charge v) (ih ht)

private theorem load_le {Q B J j} (h : Across Q B J) (hd : Disjoint Q B) {ps : List (Strand Q)}
    (c : Cover Strand.edges J ps j) (R : Edges) (v : ℕ) : terminalLoad (ps.map (Strand.back R)) v ≤ B.card := by
  by_cases hv : v ∈ Q
  · have hs : incident (gather Strand.edges ps) v ⊆ incident J v := filter_subset_filter _ c.sub
    exact (charge_family ps R v c.disj).trans ((card_le_card hs).trans (h.incident_le hd hv))
  · suffices terminalLoad (ps.map (Strand.back R)) v = 0 by omega
    apply List.count_eq_zero.mpr
    intro hm
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    change v ∈ [p.y, p.x] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hv p.right
    · exact hv (List.mem_singleton.mp hm ▸ p.left)

/-- One global batch, with ordinary exclusions specific to each strand and
extra exclusions supplied by the router's global saturation accounting. -/
private theorem route_batch {Q R s M p d T L} (hex : Expands Q R s) (room : SpliceRoom Q s M p d T L)
    {ps : List (Strand Q)} (hn : ps.length ≤ M) (hp : ∀ a ∈ ps, a.verts.toFinset.card ≤ p)
    (he : ∀ v, terminalLoad (ps.map (Strand.back R)) v ≤ d) :
    ∃ rs, Batch (ps.map (Strand.back R)) rs L T := by
  apply route_many _ room.pos he
  intro q hq F S hF hS
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  let N := ((2*M+1)*(L+1))/T
  have hsat : S.card ≤ N := hS.trans (Nat.div_le_div_right (Nat.mul_le_mul
    (by rw [List.length_map]; omega) (Nat.le_succ L)))
  have hz := (card_union_le a.verts.toFinset S).trans (Nat.add_le_add (hp a ha) hsat)
  have hlocal : p ≤ (p+1)*(L+5) := (Nat.le_succ p).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hspace : ((2*T+d : ℕ) : ℝ) + ((p+N : ℕ) : ℝ) < s/2 := by
    apply lt_of_le_of_lt _ room.space
    exact_mod_cast (show 2*T+d+(p+N) ≤ 16*(T+d+(p+1)*(L+5)+N+1) by omega)
  obtain ⟨m, hm, hl⟩ := full_route_ceiling hex (degreeLE_of_incident fun v _ => hF v) hz hspace a.right a.left a.ne
  refine ⟨m, ?_, hl.trans room.length⟩
  change IsRoute (R \ F) ((Q \ a.verts.toFinset) \ S) a.y a.x m
  rwa [sdiff_sdiff]

private theorem close_one {Q R} (p : Strand Q) {m : List ℕ}
    (h : IsRoute R (Q \ p.verts.toFinset) p.y p.x m) :
    Legal (p.edges ∪ pathEdges (p.y :: (m ++ [p.x]))) := by
  have simple : (p.verts ++ m).Nodup := List.nodup_append.mpr ⟨p.simple,
    (List.nodup_cons.mp h.simple).2.of_append_left, by
      rintro v hv _ hm rfl
      exact (mem_sdiff.mp (h.internal v hm)).2 (List.mem_toFinset.mpr hv)⟩
  have glue : cycleEdges p.x (p.m ++ p.y :: m) = p.edges ∪ pathEdges (p.y :: (m ++ [p.x])) := by
    simpa only [Strand.edges, Strand.verts, cycleEdges, List.cons_append, List.append_assoc] using
      edges_glue (p.x :: p.m) p.y (m ++ [p.x])
  by_cases hl : 2 ≤ (p.m ++ p.y :: m).length
  · exact Or.inr ⟨p.x, p.m ++ p.y :: m, by simpa [Strand.verts, List.append_assoc] using simple, hl, glue.symm⟩
  · simp only [List.length_append, List.length_cons] at hl
    have hf : p.m = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : m = [] := List.length_eq_zero_iff.mp (by omega)
    exact Or.inl (by simp [Strand.edges, Strand.verts, pathEdges, hf, hr, Sym2.eq_swap (a := p.y) (b := p.x)])

private theorem used_gather (rs : List Routed) : used rs = gather Routed.edges rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [used, ih]

/-- The aligned request list closes with exactly `used rs`, rather than an
unspecified subset of the reserve. This retains the batch's degree estimate. -/
private theorem close_pairs {Q R J} (dis : Disjoint J R) {ps : List (Strand Q)} {rs : List Routed}
    (align : List.Forall₂ (fun p r => p.back R = r.req) ps rs) (inside : gather Strand.edges ps ⊆ J)
    (paths : ∀ r ∈ rs, IsRoute r.req.reserve r.req.inside r.req.x r.req.y r.middle)
    (df : ps.Pairwise fun a b => Disjoint a.edges b.edges) (dr : rs.Pairwise fun a b => Disjoint a.edges b.edges) :
    used rs ⊆ R ∧ Bound (gather Strand.edges ps ∪ used rs) ps.length := by
  induction align with
  | nil => exact ⟨empty_subset _, by simpa [used] using sparse_bound_edges ∅⟩
  | @cons p r ps rs eq _ ih =>
    obtain ⟨pf, pt⟩ := List.pairwise_cons.mp df
    obtain ⟨rf, rt⟩ := List.pairwise_cons.mp dr
    have hsub : gather Strand.edges ps ⊆ J := subset_union_right.trans inside
    obtain ⟨hs, hb⟩ := ih hsub (fun b h => paths b (.tail _ h)) pt rt
    have hr := paths r (.head _)
    have hrR : r.edges ⊆ R := by
      have h : r.edges ⊆ r.req.reserve := hr.edges
      rwa [← eq] at h
    have sep : Disjoint (p.edges ∪ r.edges) (gather Strand.edges ps ∪ used rs) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨disjoint_gather pf, dis.mono (subset_union_left.trans inside) hs⟩,
        disjoint_union_right.mpr ⟨dis.symm.mono hrR hsub, used_gather rs ▸ disjoint_gather rf⟩⟩
    have one : Legal (p.edges ∪ r.edges) := by
      unfold Routed.edges
      rw [← eq] at hr ⊢
      exact close_one p hr
    have bound : Bound (p.edges ∪ r.edges) 1 := ⟨[p.edges ∪ r.edges], by simp [Splits], by simpa, by simp⟩
    refine ⟨union_subset hrR hs, ?_⟩
    simpa only [gather_cons, used, union_assoc, union_left_comm, union_comm, Nat.add_comm, List.length_cons] using
      sparse_bound_union sep bound hb

end Exceptional

open Finset Expander Routes Exceptional in
/-- Close a bipartite boundary into cycles and singletons. The budget is at
most three pieces per path of a `2*(|Q|+z)` path partition. No host assumption
on `R` is needed here: the return routes themselves stay inside `Q`.
`M` and `p` may be overestimates for reusing a larger splice-room certificate. -/
theorem exceptional_boundary {Q B : Vertices} {E J R : Edges} {s : ℝ} {z M p T L : ℕ}
    (sides : Disjoint Q B) (hj : J ⊆ cross Q B E) (dis : Disjoint J R) (hex : Expands Q R s)
    (hz : B.card ≤ z) (hm : 2*(Q.card+z) ≤ M) (hp : 2*z+2 ≤ p) (room : SpliceRoom Q s M p z T L) :
    ∃ U ⊆ R, Bound (J ∪ U) (6*(Q.card+z)) ∧ ∀ x, (Routes.incident U x).card ≤ 2*T+z := by
  have h := across_of_sub hj
  obtain ⟨ls, split, simple, n⟩ := path_partition (Q ∪ B) J (h.on sides)
  obtain ⟨ps, c, np⟩ := trim_family h ls (fun l hl => ⟨(simple l hl).1,
    fun e he => (split.2 e).mpr ⟨_, List.mem_map_of_mem hl, he⟩⟩) (List.pairwise_map.mp split.1)
  rw [gather_of_splits split] at c
  have nls : ls.length ≤ 2*(Q.card+z) := n.trans (Nat.mul_le_mul_left 2
    ((card_union_le Q B).trans (Nat.add_le_add_left hz Q.card)))
  have ends := fun v => (load_le h sides c R v).trans hz
  obtain ⟨rs, batch⟩ := route_batch hex room (np.trans (nls.trans hm)) (fun a ha =>
    (vertices_le h a (c.member ha)).trans (by omega)) ends
  have eq : List.Forall₂ Eq (ps.map (Strand.back R)) (rs.map Routed.req) := by
    rw [List.forall₂_eq_eq_eq]; exact batch.requests.symm
  obtain ⟨sub, closed⟩ := close_pairs dis (List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp eq))
    c.sub (fun r hr => (batch.paths r hr).1) c.disj batch.disjoint
  let A := gather Strand.edges ps
  have sep : Disjoint (J \ A) (A ∪ used rs) := disjoint_union_right.mpr ⟨sdiff_disjoint, dis.mono sdiff_subset sub⟩
  have bill := sparse_bound_union sep (sparse_bound_edges _) closed
  have recover : J \ A ∪ (A ∪ used rs) = J ∪ used rs := by rw [← union_assoc, sdiff_union_of_subset c.sub]
  rw [recover] at bill
  have miss : (J \ A).card ≤ 2*ls.length := c.miss
  exact ⟨used rs, sub, sparse_bound_mono bill (by omega), batch.degree_le ends⟩

open Finset Exceptional in
/-- Exact-room version, for a reserve supported on `Q`. Disjointness of the
reserve and the crossing graph follows from their shores. -/
theorem exceptional_boundary_exact {Q B : Vertices} {E J R : Edges} {s : ℝ} {z T L : ℕ}
    (sides : Disjoint Q B) (hj : J ⊆ cross Q B E) (hr : On Q R) (hex : Expands Q R s)
    (hz : B.card ≤ z) (room : SpliceRoom Q s (2*(Q.card+z)) (2*z+2) z T L) :
    ∃ U ⊆ R, Bound (J ∪ U) (6*(Q.card+z)) ∧ ∀ x, (Routes.incident U x).card ≤ 2*T+z := by
  apply exceptional_boundary sides hj _ hex hz le_rfl le_rfl room
  refine disjoint_left.mpr fun {e} hj' hr' => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := (mem_filter.mp (hj hj')).2
  exact disjoint_left.mp sides (hr hr').2.2 hy

end CyclePartition
