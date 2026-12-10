import Submission.PathsCoverExchange

/-!
# A linear simple-path partition with bounded endpoint load

`EG.paths_cover` partitions `E` on `S` into at most `S.card` simple paths
with at most two ends per vertex. `EG.paths_cover_all_odd` gives exactly one
end per vertex in the all-odd case. No leaves need to be added.

The induction maintains one or two ends at every vertex, padding with
singleton lists until the final extraction. At the tip of a maximal path
there is either a leaf, or a cycle with no chord from its base vertex. Delete
the cycle, recurse, and restore it by successive endpoint exchanges. At most
the base vertex temporarily has no end, and it is not yet a neighbor of the
target of the next exchange. The load returns to its starting value on closing
the cycle. For a deleted leaf, either extend a path or start a new one,
according to the current load at its neighbor.
-/

namespace EG.PathsCover

open Strand

/-- A family of simple paths with exact edge multiplicities on `S`. -/
structure Realizes (S : Vert) (E : Edges) (I : Finset ℕ) (p : Family) : Prop where
  vertices : ∀ i ∈ I, ∀ w ∈ (p i).vs, w ∈ S
  edges : ∀ e, use I p e = if e ∈ E then 1 else 0

private theorem Realizes.transfer_insert {I S : Vert} {E : Edges} {p q : Family} {u x : ℕ}
    (hr : Realizes S E I p) (h : Transfer I p q u x) (hu : u ∈ S) (hm : s(u,x) ∉ E) :
    Realizes S (insert s(u,x) E) I q := by
  refine ⟨fun i hi w hw => ((h.frame i hi).1 w hw).elim (fun he => he ▸ hu) (hr.vertices i hi w), ?_⟩
  intro e
  rw [h.edges, hr.edges]
  by_cases he : e = s(u,x)
  · simp [he, hm]
  · simp [he, hit]

/-- Traverse an edge-disjoint list of requests. The base load `f` is positive;
only `root` can have a deficit, and only `cur` has the compensating surplus. -/
private theorem restore_along (S I : Vert) (root : ℕ) (f : ℕ → ℕ) (hpos : ∀ z ∈ S, 0 < f z)
    (cur : ℕ) (l : List ℕ) (F : Edges) (p : Family) (hcur : cur ∈ S)
    (hr : Realizes S F I p) (hOn : On S (F ∪ (steps cur l).toFinset))
    (hd : (steps cur l).Nodup) (hsep : Disjoint F (steps cur l).toFinset)
    (hl : l.Nodup) (hstop : l.Pairwise (fun z _ => z ≠ root))
    (hroot : ∀ z ∈ l, s(root,z) ∉ F)
    (hb : ∀ z, load I p z + hit root z = f z + hit cur z) :
    ∃ q, Realizes S (F ∪ (steps cur l).toFinset) I q ∧
      ∀ z, load I q z + hit root z = f z + hit ((cur :: l).getLast (by simp)) z := by
  induction l generalizing cur F p with
  | nil => exact ⟨p, by simpa [steps] using hr, hb⟩
  | cons u l ih =>
    let e := s(cur,u)
    have heq : s(u,cur) = e := Sym2.eq_swap
    have hed : e ∈ (steps cur (u :: l)).toFinset := by simp [steps, e]
    have hn := hOn e (Finset.mem_union_right _ hed)
    have hne : cur ≠ u := fun h => hn.1 (Sym2.mk_isDiag_iff.mpr h)
    have hu : u ∈ S := hn.2 u (Sym2.mem_mk_right ..)
    have heF : e ∉ F := fun h => Finset.disjoint_left.mp hsep h hed
    have hsimp (d) : use I p d ≤ 1 := by rw [hr.edges]; split <;> omega
    have hmiss : use I p s(u,cur) = 0 := by rw [heq, hr.edges, if_neg heF]
    have hload : 0 < load I p cur := by
      have hh := hb cur; have hp := hpos cur hcur
      by_cases h : cur = root
      · rw [← h, hit_self] at hh; omega
      · rw [hit_zero h, hit_self] at hh; omega
    have hnLoad (w) (hw : 0 < use I p s(u,w)) : 0 < load I p w := by
      have hF : s(u,w) ∈ F := by by_contra h; simp [hr.edges, h] at hw
      have hwS := (hOn _ (Finset.mem_union_left _ hF)).2 _ (Sym2.mem_mk_right u w)
      have hwv : w ≠ root := fun he => hroot u (by simp) (Sym2.eq_swap ▸ (he ▸ hF : s(u,root) ∈ F))
      have hh := hb w; rw [hit_zero hwv] at hh; have := hpos w hwS; omega
    obtain ⟨q, hq⟩ := transfer I p u cur hne hsimp hmiss hload hnLoad
    have hr' : Realizes S (insert e F) I q := heq ▸ hr.transfer_insert hq hu (heq ▸ heF)
    have hUnion : insert e F ∪ (steps u l).toFinset = F ∪ (steps cur (u :: l)).toFinset := by
      ext d; simp [steps, e]
    obtain ⟨k, hk, hkL⟩ := ih u (insert e F) q hu hr' (hUnion ▸ hOn) hd.tail
      (Finset.disjoint_insert_left.mpr ⟨by simpa [e] using (List.nodup_cons.mp hd).1,
        hsep.mono_right (by simp [steps])⟩) hl.tail hstop.tail (by
        intro z hz hmem
        rcases Finset.mem_insert.mp hmem with he | hm
        · rcases Sym2.eq_iff.mp he with ⟨_, hzu⟩ | ⟨hvu, _⟩
          · exact (List.nodup_cons.mp hl).1 (hzu ▸ hz)
          · exact (List.pairwise_cons.mp hstop).1 z hz hvu.symm
        · exact hroot z (List.mem_cons_of_mem _ hz) hm) (by
        intro z; have := hb z; have := hq.ends z; omega)
    exact ⟨k, hUnion ▸ hk, hkL⟩

private abbrev Arc (E : Edges) (a b : ℕ) := s(a,b) ∈ E

private theorem maximal_tip {S : Vert} {E : Edges} (hOn : On S E) (v a : ℕ) (l : List ℕ)
    (hd : (v :: a :: l).Nodup) (hc : (v :: a :: l).IsChain (Arc E)) :
    ∃ v a l, (v :: a :: l).Nodup ∧ (v :: a :: l).IsChain (Arc E) ∧
      ∀ w, Arc E v w → w ∈ v :: a :: l := by
  classical
  by_cases h : ∀ w, Arc E v w → w ∈ v :: a :: l
  · exact ⟨v, a, l, hd, hc, h⟩
  push Not at h
  obtain ⟨w, he, hnew⟩ := h
  have hwS := (hOn _ he).2 w (Sym2.mem_mk_right ..)
  have hlt := Finset.card_lt_card <| Finset.erase_ssubset <|
    Finset.mem_sdiff.mpr ⟨hwS, (List.mem_toFinset.not.mpr hnew)⟩
  exact maximal_tip hOn w v (a :: l) (List.nodup_cons.mpr ⟨hnew, hd⟩)
    (List.isChain_cons_cons.mpr ⟨by simpa only [Arc, Sym2.eq_swap (a := w) (b := v)] using he, hc⟩)
termination_by (S \ (v :: a :: l).toFinset).card
decreasing_by simpa only [List.toFinset_cons, Finset.sdiff_insert] using hlt

private theorem first_match {P : ℕ → Prop} (l : List ℕ) (h : ∃ z ∈ l, P z) :
    ∃ t b r, l = t ++ b :: r ∧ P b ∧ ∀ z ∈ t, ¬ P z := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    obtain ⟨t, b, r, hl, hb, ht⟩ := ih (by
      obtain ⟨z, hz, hp⟩ := h
      exact ⟨z, (List.mem_cons.mp hz).resolve_left (fun he => ha (he ▸ hp)), hp⟩)
    exact ⟨a :: t, b, r, congrArg (a :: ·) hl, hb, List.forall_mem_cons.mpr ⟨ha, ht⟩⟩

private theorem links_vertex {w : ℕ} {e : Sym2 ℕ} {l : List ℕ} (he : e ∈ links l) (hw : w ∈ e) :
    w ∈ l := by
  induction l with
  | nil => simp [links] at he
  | cons a l ih =>
    cases l with
    | nil => simp [links, steps] at he
    | cons b l =>
      rcases List.mem_cons.mp he with rfl | he
      · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih he)

private theorem links_nodup {l : List ℕ} (hd : l.Nodup) : (links l).Nodup := by
  induction l with
  | nil => simp [links]
  | cons a l ih =>
    cases l with
    | nil => simp [links, steps]
    | cons b l =>
      exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hd).1
        (links_vertex h (Sym2.mem_mk_left a b)), ih hd.tail⟩

private theorem links_sub {l : List ℕ} {E : Edges} (hc : l.IsChain (Arc E)) :
    ∀ e ∈ links l, e ∈ E := by
  induction l with
  | nil => simp [links]
  | cons a l ih =>
    cases l with
    | nil => simp [links, steps]
    | cons b l =>
      intro e he
      exact (List.mem_cons.mp he).elim (fun h => h ▸ hc.rel) (ih hc.tail _)

/-- A cycle with no chord from its base vertex. Only this one-sided chord
condition, rather than inducedness, is needed. The closing vertex is in `l`. -/
private structure Ring (E : Edges) (v : ℕ) (l : List ℕ) : Prop where
  closed : (v :: l).getLast (by simp) = v
  distinct : l.Nodup
  stop : l.Pairwise (fun z _ => z ≠ v)
  trail : (steps v l).Nodup
  sub : (steps v l).toFinset ⊆ E
  nonempty : (steps v l).toFinset.Nonempty
  clear : ∀ z ∈ l, Arc E v z → s(v,z) ∈ steps v l

private theorem ring_of_tip {S : Vert} {E : Edges} (hOn : On S E) {v a b : ℕ} {xs : List ℕ}
    (hd : (v :: a :: (xs ++ [b])).Nodup) (hc : (v :: a :: (xs ++ [b])).IsChain (Arc E))
    (hb : Arc E v b) (hmid : ∀ z ∈ xs, ¬ Arc E v z) : Ring E v ((a :: (xs ++ [b])) ++ [v]) := by
  let t := a :: (xs ++ [b])
  have hv : v ∉ t := (List.nodup_cons.mp hd).1
  have hab : a ≠ b := fun h => (List.nodup_cons.mp hd.tail).1 (by simp [h])
  have hav : a ≠ v := fun h => hv (by simp [t, h])
  have hsteps : steps v (t ++ [v]) = links (v :: t) ++ [s(b,v)] := by
    change links ((v :: t) ++ [v]) = _
    rw [links_append (by simp) (by simp)]
    have hl : (v :: t).getLast (by simp) = b := List.getLast_append_singleton (v :: a :: xs)
    rw [hl]; rfl
  have fresh : s(b,v) ∉ links (v :: t) := by
    intro h
    rcases List.mem_cons.mp h with he | he
    · rcases Sym2.eq_iff.mp he with ⟨_, hva⟩ | ⟨hba, _⟩
      · exact hav hva.symm
      · exact hab hba.symm
    · exact hv (links_vertex (l := t) he (Sym2.mem_mk_right b v))
  have tw : ∀ w ∈ t, w ≠ v := fun w hw h => hv (h ▸ hw)
  constructor
  · exact List.getLast_append_singleton (v :: t)
  · exact List.nodup_append_comm.mpr hd
  · refine List.pairwise_append.mpr ⟨?_, by simp, fun w hw _ _ => tw w hw⟩
    exact List.pairwise_of_forall_mem_list fun x hx _ _ => tw x hx
  · rw [hsteps, List.nodup_append_comm]; exact List.nodup_cons.mpr ⟨fresh, links_nodup hd⟩
  · rw [hsteps]; intro e he; rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at he
    exact he.elim (links_sub hc _) (fun h => h ▸ (Sym2.eq_swap ▸ hb))
  · exact ⟨s(v,a), by simp [steps]⟩
  · intro z hz he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((rfl | hz) | rfl)
    · simp [steps]
    · rcases hz with hz | hzb
      · exact (hmid _ hz he).elim
      · subst z; rw [hsteps, ← (Sym2.eq_swap : s(b,v) = s(v,b))]; simp
    · exact ((hOn _ he).1 (Sym2.mk_isDiag_iff.mpr rfl)).elim

private theorem leaf_or_ring {S : Vert} {E : Edges} (hOn : On S E) (hE : E.Nonempty) :
    (∃ v a, Arc E v a ∧ ∀ w, Arc E v w → w = a) ∨ (∃ v ∈ S, ∃ l, Ring E v l) := by
  classical
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with | h x y => _
  have hxy : x ≠ y := fun heq => (hOn _ he).1 (Sym2.mk_isDiag_iff.mpr heq)
  obtain ⟨v, a, l, hd, hc, htip⟩ := maximal_tip hOn x y [] (by simp [hxy]) (by simpa using he)
  by_cases h : ∀ w, Arc E v w → w = a
  · exact Or.inl ⟨v, a, hc.rel, h⟩
  push Not at h
  obtain ⟨w, hw, hwa⟩ := h
  have hwv : w ≠ v := fun heq => (hOn _ hw).1 (Sym2.mk_isDiag_iff.mpr heq.symm)
  have hwl : w ∈ l := by simpa [hwv, hwa] using htip w hw
  obtain ⟨t, b, r, rfl, hb, ht⟩ := first_match l ⟨w, hwl, hw⟩
  have eqn : v :: a :: (t ++ b :: r) = (v :: a :: (t ++ [b])) ++ r := by simp
  exact Or.inr ⟨v, (hOn _ hc.rel).2 _ (Sym2.mem_mk_left ..), _, ring_of_tip hOn
    (List.nodup_append.mp (eqn ▸ hd)).1 (hc.prefix ⟨r, eqn.symm⟩) hb ht⟩

private theorem Realizes.load_zero {I S : Vert} {E : Edges} {p : Family} (hr : Realizes S E I p)
    {v : ℕ} (hv : v ∉ S) : load I p v = 0 := Finset.sum_eq_zero fun i hi => by
  by_contra hn
  exact hv (hr.vertices i hi _ (ends_pos_mem (Nat.pos_of_ne_zero hn)))

private theorem total_new {I : Vert} (p : Family) {v : ℕ} (hv : v ∉ I) (s : Strand) (f : Strand → ℕ) :
    total (insert v I) (Function.update p v s) f = f s + total I p f := by
  simp only [total, Finset.sum_insert hv, Function.update_self]
  exact congrArg (f s + ·) (Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne
    (ne_of_mem_of_not_mem hi hv)])

/-- Internally, singleton vertex lists keep two unused ends available. On this
padded family every vertex in `S` has either one or two ends, *including*
isolated vertices. The indices are a subset of the input vertex set. -/
theorem exists_balanced {S : Vert} {E : Edges} (hOn : On S E) :
    ∃ I ⊆ S, ∃ p : Family, Realizes S E I p ∧ ∀ v ∈ S, 0 < load I p v ∧ load I p v ≤ 2 := by
  classical
  induction E using Finset.strongInduction generalizing S with | H E ih => _
  by_cases he : E.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    refine ⟨S, le_rfl, pt, ⟨by simp [pt], by simp [use, total]⟩, ?_⟩
    intro v hv; simp [load, total, hit, Finset.sum_add_distrib, hv]
  rcases leaf_or_ring hOn he with ⟨v, a, hva, hleaf⟩ | ⟨v, hv, l, cycle⟩
  · let e := s(v,a)
    have hvS := (hOn _ hva).2 v (Sym2.mem_mk_left ..)
    have haS := (hOn _ hva).2 a (Sym2.mem_mk_right ..)
    have hne : v ≠ a := fun h => (hOn _ hva).1 (Sym2.mk_isDiag_iff.mpr h)
    have haS' : a ∈ S.erase v := Finset.mem_erase.mpr ⟨hne.symm, haS⟩
    have hrm : On (S.erase v) (E.erase e) := by
      intro d hd; obtain ⟨hdn, hdE⟩ := Finset.mem_erase.mp hd
      refine ⟨(hOn d hdE).1, fun z hz => Finset.mem_erase.mpr ⟨?_, (hOn d hdE).2 _ hz⟩⟩
      rintro rfl
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hz
      exact hdn (congrArg (fun j => s(z,j)) (hleaf w hdE))
    obtain ⟨I, hI, p, hr, hb⟩ := ih (E.erase e) (Finset.erase_ssubset hva) hrm
    have hIS : I ⊆ S := hI.trans (Finset.erase_subset ..)
    have hvI : v ∉ I := fun h => Finset.notMem_erase _ _ (hI h)
    have hv0 := hr.load_zero (Finset.notMem_erase v S)
    have ha := hb a haS'
    have hR : Realizes S (E.erase e) I p := ⟨fun i hi z hz => Finset.mem_of_mem_erase (hr.vertices i hi z hz), hr.edges⟩
    have heq : insert e (E.erase e) = E := Finset.insert_erase hva
    by_cases htwo : load I p a = 2
    · obtain ⟨q, hq⟩ := transfer I p v a hne.symm (fun d => by rw [hr.edges]; split <;> omega)
        (by rw [hr.edges, if_neg (Finset.notMem_erase e E)]) ha.1 (by
          intro z hz
          have hno : s(v,z) ∉ E.erase e := by
            intro h; exact Finset.notMem_erase v S ((hrm _ h).2 _ (Sym2.mem_mk_left ..))
          simp [hr.edges, hno] at hz)
      refine ⟨I, hIS, q, heq ▸ hR.transfer_insert hq hvS (Finset.notMem_erase e E), ?_⟩
      intro z hz; have hh := hq.ends z
      by_cases hzv : z = v
      · subst z; simp [hit_zero hne, hv0] at hh; omega
      have hzb := hb z (Finset.mem_erase.mpr ⟨hzv, hz⟩)
      by_cases hza : z = a
      · subst z; simp [hit_zero hzv, htwo] at hh; omega
      · simp [hit_zero hzv, hit_zero hza] at hh; omega
    · let edgePath : Strand := ⟨[v,a], by simp, by simp [hne]⟩
      let q := Function.update p v edgePath
      have hU (d) : use (insert v I) q d = hit e d + use I p d := by
        change total (insert v I) (Function.update p v edgePath) _ = _
        rw [total_new p hvI]
        have hid : edgePath.uses d = hit e d := by
          change [e].count d = hit e d
          by_cases h : d = e <;> simp [hit, h, Ne.symm]
        rw [hid]
      have hL (z) : load (insert v I) q z = (hit v z + hit a z) + load I p z := total_new p hvI _ _
      refine ⟨insert v I, Finset.insert_subset hvS hIS, q, ⟨?_, ?_⟩, ?_⟩
      · intro i hi z hz
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp only [q, Function.update_self] at hz
          rcases (show z = i ∨ z = a by simpa [edgePath] using hz) with rfl | rfl <;> assumption
        · rw [show q i = p i from Function.update_of_ne (ne_of_mem_of_not_mem hi hvI) ..] at hz
          exact hR.vertices i hi z hz
      · intro d; rw [hU, hr.edges]
        by_cases h : d = e
        · subst d; simp [show e ∈ E from hva]
        · simp [h, hit]
      · intro z hz; rw [hL]
        by_cases hzv : z = v
        · subst z; simp [hit_zero hne, hv0]
        have hzb := hb z (Finset.mem_erase.mpr ⟨hzv, hz⟩)
        by_cases hza : z = a
        · subst z; simp [hit_zero hzv]; omega
        · simpa [hit_zero hzv, hit_zero hza] using hzb
  · let C := (steps v l).toFinset
    have hCE : C ⊆ E := cycle.sub
    obtain ⟨I, hI, p, hr, hb⟩ := ih (E \ C) (Finset.sdiff_ssubset hCE cycle.nonempty)
      (fun d hd => hOn d (Finset.mem_sdiff.mp hd).1 : On S (E \ C))
    have heq : E \ C ∪ C = E := Finset.sdiff_union_of_subset hCE
    obtain ⟨q, hq, hbal⟩ := restore_along S I v (load I p) (fun z hz => (hb z hz).1)
      v l (E \ C) p hv hr (by change On S (E \ C ∪ C); rwa [heq]) cycle.trail Finset.sdiff_disjoint cycle.distinct cycle.stop
      (fun z hz hm => (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr
        (cycle.clear z hz (Finset.mem_sdiff.mp hm).1))) (fun _ => rfl)
    refine ⟨I, hI, q, heq ▸ hq, fun z hz => ?_⟩
    have h := hbal z; rw [cycle.closed] at h
    have := hb z hz; omega

end EG.PathsCover

namespace EG

/-- Number of endpoint occurrences of `v` on a vertex list. -/
def pathEndsAt (l : List ℕ) (v : ℕ) : ℕ :=
  (if l.head? = some v then 1 else 0) + (if l.getLast? = some v then 1 else 0)

/-- Endpoint load, counting both ends of each path in `D`. -/
def pathEndLoad (D : Finset (List ℕ)) (v : ℕ) : ℕ := ∑ l ∈ D, pathEndsAt l v

/-- A partition into genuine paths: each has at least one edge and no repeated
vertex; their unoriented edge sets are disjoint with exactly the given union. -/
structure PathPart (S : Vert) (E : Edges) (D : Finset (List ℕ)) : Prop where
  nodup : ∀ l ∈ D, l.Nodup
  length : ∀ l ∈ D, 2 ≤ l.length
  vertices : ∀ l ∈ D, ∀ w ∈ l, w ∈ S
  disjoint : (D : Set (List ℕ)).PairwiseDisjoint pathE
  cover : D.biUnion pathE = E

namespace PathsCover

open Strand

private theorem endsAt_vs (p : Strand) (v : ℕ) : pathEndsAt p.vs v = p.ends v := by
  simp only [pathEndsAt, List.head?_eq_some_head p.ne, List.getLast?_eq_some_getLast p.ne,
    Option.some.injEq, ends, first, last, hit]; simp only [eq_comm (a := v)]

private theorem uses_pos_iff (p : Strand) (e : Sym2 ℕ) : 0 < p.uses e ↔ e ∈ pathE p.vs := by
  rw [← links_finset, List.mem_toFinset]; exact List.count_pos_iff

private theorem pathE_nonempty_iff (l : List ℕ) : (pathE l).Nonempty ↔ 2 ≤ l.length := by
  cases l with
  | nil => simp [pathE]
  | cons a l => cases l with
    | nil => simp [pathE, steps]
    | cons b l => simp [pathE, steps]

private theorem Realizes.edge_unique {I S : Vert} {E : Edges} {p : Family} (hr : Realizes S E I p)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) {e : Sym2 ℕ} (he : e ∈ pathE (p i).vs)
    (hf : e ∈ pathE (p j).vs) : i = j := by
  by_contra h
  have h1 := (uses_pos_iff ..).mpr he
  have h2 := (uses_pos_iff ..).mpr hf
  have h3 := Finset.single_le_sum (f := fun k => (p k).uses e) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨Ne.symm h, hj⟩ : j ∈ I.erase i)
  have h4 := Finset.sum_erase_add I (fun k => (p k).uses e) hi
  have h5 : use I p e ≤ 1 := by rw [hr.edges]; split <;> omega
  change (∑ k ∈ I, (p k).uses e) ≤ 1 at h5
  rw [← h4] at h5; omega

/-- Discard the zero-edge padding and forget the auxiliary path indices. -/
private theorem extract {I S : Vert} {E : Edges} {p : Family} (hr : Realizes S E I p) :
    ∃ D, PathPart S E D ∧ D.card ≤ I.card ∧ ∀ v, pathEndLoad D v ≤ load I p v := by
  classical
  let J := I.filter fun i => 2 ≤ (p i).vs.length
  let g := fun i => (p i).vs
  have hJI : J ⊆ I := Finset.filter_subset ..
  have len {i : ℕ} (hi : i ∈ J) : 2 ≤ (g i).length := (Finset.mem_filter.mp hi).2
  have inj : Set.InjOn g (J : Set ℕ) := by
    intro i hi j hj heq
    obtain ⟨e, he⟩ := (pathE_nonempty_iff (g i)).mpr (len hi)
    exact hr.edge_unique (hJI hi) (hJI hj) he (heq ▸ he : e ∈ pathE (g j))
  refine ⟨J.image g, ⟨?_, ?_, ?_, ?_, ?_⟩, Finset.card_image_le.trans (Finset.card_le_card hJI), ?_⟩
  · intro l hl; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl; exact (p i).nd
  · intro l hl; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl; exact len hi
  · intro l hl; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl; exact hr.vertices i (hJI hi)
  · intro l hl m hm hlm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.disjoint_left.mpr fun _ he hf => hlm (congrArg g (hr.edge_unique (hJI hi) (hJI hj) he hf))
  · ext e; constructor
    · intro he; obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
      have hp : 0 < use I p e := Finset.sum_pos_iff.mpr ⟨i, hJI hi, (uses_pos_iff ..).mpr he⟩
      by_contra hn; simp [hr.edges, hn] at hp
    · intro he; have hp : 0 < use I p e := by simp [hr.edges, he]
      obtain ⟨i, hi, hu⟩ := Finset.sum_pos_iff.mp hp
      have hm := (uses_pos_iff ..).mp hu
      have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨hi, (pathE_nonempty_iff _).mp ⟨e, hm⟩⟩
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem g hiJ, hm⟩
  · intro v; rw [pathEndLoad, Finset.sum_image inj]
    simp only [g, endsAt_vs]; exact Finset.sum_le_sum_of_subset hJI

end PathsCover

/-- **Linear decomposition into simple paths, with endpoint load at most two.**
There are no auxiliary vertices, cycles, leftover single edges or trivial paths.
An edge by itself is allowed as a path of two distinct vertices. -/
theorem paths_cover {S : Vert} {E : Edges} (hOn : On S E) :
    ∃ D : Finset (List ℕ), PathPart S E D ∧ D.card ≤ S.card ∧ ∀ v, pathEndLoad D v ≤ 2 := by
  obtain ⟨I, hI, p, hr, hb⟩ := PathsCover.exists_balanced hOn
  obtain ⟨D, hd, hn, hload⟩ := PathsCover.extract hr
  refine ⟨D, hd, hn.trans (Finset.card_le_card hI), fun v => (hload v).trans ?_⟩
  by_cases hv : v ∈ S
  · exact (hb v hv).2
  · simp [hr.load_zero hv]

private theorem nb_card_incidence {S : Vert} {E : Edges} (hOn : On S E) (v : ℕ) :
    (nb E S v).card = ∑ e ∈ E, (if v ∈ e then 1 else 0 : ℕ) := by
  classical
  have h : (nb E S v).image (fun w => s(v,w)) = E.filter (fun e => v ∈ e) := by
    ext e; constructor
    · intro he; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left ..⟩
    · intro he; obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨(hOn _ he).2 w (Sym2.mem_mk_right ..), he⟩, rfl⟩
  rw [Finset.sum_boole, ← h, Finset.card_image_of_injective _ (fun _ _ => Sym2.congr_right.mp)]; simp

private theorem path_incidence_balance (l : List ℕ) (hn : l.Nodup) (v : ℕ) :
    (∑ e ∈ pathE l, (if v ∈ e then 1 else 0 : ℕ)) + pathEndsAt l v = if v ∈ l then 2 else 0 := by
  classical
  induction l with
  | nil => simp [pathE, pathEndsAt]
  | cons a t ih =>
    cases t with
    | nil => by_cases hv : v = a <;> simp [pathE, steps, pathEndsAt, hv, eq_comm]
    | cons b t =>
      have hf := (List.nodup_cons.mp hn).1
      have hab : a ≠ b := fun h => hf (by simp [h])
      have hE : pathE (a :: b :: t) = insert s(a,b) (pathE (b :: t)) := by simp [pathE, steps]
      have fresh : s(a,b) ∉ pathE (b :: t) := by
        rw [← PathsCover.links_finset, List.mem_toFinset]
        exact fun h => hf (PathsCover.links_vertex h (Sym2.mem_mk_left ..))
      have ht := ih hn.tail
      rw [hE, Finset.sum_insert fresh]
      by_cases hva : v = a
      · subst v
        simp only [if_neg hf, pathEndsAt, List.head?_cons, Option.some.injEq, if_neg hab.symm] at ht
        simp only [pathEndsAt, List.getLast?_cons_cons, Sym2.mem_mk_left, List.head?_cons,
          List.mem_cons_self, if_true, zero_add] at ht ⊢; omega
      by_cases hvb : v = b
      · subst v
        simp [pathEndsAt, List.getLast?_cons_cons, hab] at ht ⊢; omega
      · simpa [pathEndsAt, List.getLast?_cons_cons, Sym2.mem_iff, hva, hvb, Ne.symm hva,
          Ne.symm hvb] using ht

/-- At each vertex, incident edges plus path ends count twice the paths
containing the vertex. In particular endpoint multiplicity has degree parity. -/
theorem PathPart.incidence_balance {S : Vert} {E : Edges} {D : Finset (List ℕ)}
    (h : PathPart S E D) (hOn : On S E) (v : ℕ) :
    (nb E S v).card + pathEndLoad D v = 2 * (D.filter (fun l => v ∈ l)).card := by
  classical
  have cnt : (∑ l ∈ D, if v ∈ l then 1 else 0 : ℕ) = (D.filter (fun l => v ∈ l)).card := by
    simp
  rw [nb_card_incidence hOn, ← h.cover, Finset.sum_biUnion h.disjoint, pathEndLoad, ← Finset.sum_add_distrib,
    ← cnt, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l hl
  simpa only [mul_ite, mul_one, mul_zero] using path_incidence_balance l (h.nodup l hl) v

/-- Counting endpoints globally counts each path twice. -/
theorem PathPart.sum_endLoad {S : Vert} {E : Edges} {D : Finset (List ℕ)} (h : PathPart S E D) :
    ∑ v ∈ S, pathEndLoad D v = 2 * D.card := by
  classical
  simp only [pathEndLoad]; rw [Finset.sum_comm]
  calc
    _ = ∑ _l ∈ D, 2 := by
      apply Finset.sum_congr rfl; intro l hl
      have hn : l ≠ [] := by rintro rfl; have := h.length [] hl; simp at this
      have hf := h.vertices l hl _ (List.head_mem hn)
      have ht := h.vertices l hl _ (List.getLast_mem hn)
      simp [pathEndsAt, List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn,
        Finset.sum_add_distrib, hf, ht]
    _ = _ := by simp [Nat.mul_comm]

/-- In an all-odd graph every vertex occurs exactly once among the endpoints.
The sharp `n/2` cardinality follows, with no condition on connectivity. -/
theorem paths_cover_all_odd {S : Vert} {E : Edges} (hOn : On S E)
    (hodd : ∀ v ∈ S, Odd (nb E S v).card) :
    ∃ D : Finset (List ℕ), PathPart S E D ∧ 2 * D.card = S.card ∧ ∀ v ∈ S, pathEndLoad D v = 1 := by
  obtain ⟨D, h, _, cap⟩ := paths_cover hOn
  have one (v) (hv : v ∈ S) : pathEndLoad D v = 1 := by
    have := h.incidence_balance hOn v; have := Nat.odd_iff.mp (hodd v hv); have := cap v; omega
  exact ⟨D, h, by rw [← h.sum_endLoad, Finset.sum_congr rfl one]; simp, one⟩

end EG
