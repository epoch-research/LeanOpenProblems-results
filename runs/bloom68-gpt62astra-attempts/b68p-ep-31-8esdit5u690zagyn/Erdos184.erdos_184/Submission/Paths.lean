import Submission.Defs

/-!
# A simple path partition with bounded ends

`EG184.exists_bounded_path_partition` gives at most `|V|` nontrivial simple
paths and at most two ends per vertex. `EG184.exists_all_odd_path_partition`
gives the exact all-odd count.

Internally we also use trivial paths, counting both of their ends. The local operation is a single-edge endpoint
transfer, in the spirit of Lovász and Fan: it inserts `ux` while moving one
end from `x` to `u`. If the path from `x` hits `u`, we cut off its first arm,
recursively transfer across the freed edge, and put the arm back reversed.
The recursive problem has strictly fewer edges. Compare the addibility lemma
of G. Fan quoted in F. Botler and M. Sambinelli, *Towards Gallai's path
decomposition conjecture*, arXiv:1911.04546. We prove the version needed here.

Start with singleton edges and a trivial path at every vertex. If `x` has at
least three ends, remove a path ending there. Successive transfers absorb that
path's edges into the remaining pieces. The net change is to lose two ends at
`x`, so every vertex still has an end. The family strictly shrinks. Finally
discard the trivial paths and double-count the remaining ends.
-/

open SimpleGraph

namespace EG184

/-- An oriented simple walk, bundled with its endpoints. -/
structure PathPiece {V : Type*} (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst
  isPath : walk.IsPath

/-- The edges of a path, in the ambient vertex type. -/
def PathPiece.edgeFinset {V : Type*} {G : SimpleGraph V} (p : PathPiece G) : Finset (Sym2 V) :=
  p.isPath.isTrail.edgesFinset

namespace PathPartitionProof

variable {V I : Type*} {G : SimpleGraph V}

open Classical in
private noncomputable def hit {α : Type*} (a b : α) : ℕ := if a = b then 1 else 0

@[simp] private lemma hit_self {α : Type*} (a : α) : hit a a = 1 := by simp [hit]
private lemma hit_ne {α : Type*} {a b : α} (h : a ≠ b) : hit a b = 0 := by simp [hit, h]

private noncomputable def ends (v : V) (p : PathPiece G) := hit p.src v + hit p.dst v
open Classical in
private noncomputable def uses (e : Sym2 V) (p : PathPiece G) := p.walk.edges.count e
private def len (p : PathPiece G) := p.walk.length
private def total (s : Finset I) (P : I → PathPiece G) (f : PathPiece G → ℕ) := ∑ i ∈ s, f (P i)

open Classical in
private lemma upd {s : Finset I} {i : I} (hi : i ∈ s) (P : I → PathPiece G) (q : PathPiece G)
    (f : PathPiece G → ℕ) :
    total s (Function.update P i q) f + f (P i) = total s P f + f q := by
  classical
  let Q := Function.update P i q
  have hrest : total (s.erase i) Q f = total (s.erase i) P f := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Q, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h₁ := s.add_sum_erase (fun j => f (Q j)) hi
  have h₂ := s.add_sum_erase (fun j => f (P j)) hi
  change f (Q i) + total (s.erase i) Q f = total s Q f at h₁
  change f (P i) + total (s.erase i) P f = total s P f at h₂
  rw [hrest, show Q i = q by simp [Q]] at h₁
  change total s Q f + _ = _
  omega

open Classical in
private lemma cons_count {x y z : V} (h : G.Adj x y) (w : G.Walk y z) (e : Sym2 V) :
    (w.cons h).edges.count e = hit s(x,y) e + w.edges.count e := by
  classical
  simp [Walk.edges_cons, List.count_cons, hit, Nat.add_comm]

open Classical in
/-- Present either end as the starting point, without changing any counts. -/
private lemma orient (p : PathPiece G) {x : V} (hx : 0 < ends x p) :
    ∃ (z : V) (w : G.Walk x z), w.IsPath ∧
      (∀ e, uses e p = w.edges.count e) ∧
      (∀ v, ends v p = hit x v + hit z v) ∧
      (∀ v, v ∈ p.walk.support ↔ v ∈ w.support) ∧ len p = w.length := by
  classical
  by_cases h : p.src = x
  · subst x
    exact ⟨p.dst, p.walk, p.isPath, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl⟩
  · have h' : p.dst = x := by
      by_contra hn
      simp [ends, hit_ne h, hit_ne hn] at hx
    subst x
    exact ⟨p.src, p.walk.reverse, p.isPath.reverse, fun _ => by simp [uses, Walk.edges_reverse],
      fun _ => Nat.add_comm .., fun _ => by simp, by simp [len]⟩

/-- In addition to the numerics, protect every old path that already met the
pivot. The support condition allows arms to be rejoined without repetition. -/
private def Protect (u : V) (p q : PathPiece G) : Prop :=
  (u ∈ p.walk.support → ∀ v, v ∈ p.walk.support ↔ v ∈ q.walk.support) ∧ ends u p ≤ ends u q

private lemma protect_refl (u : V) (p : PathPiece G) : Protect u p p := ⟨fun _ _ => Iff.rfl, le_rfl⟩

private lemma split_at_pivot {x z u : V} (w : G.Walk x z) (hxu : x ≠ u) (hu : u ∈ w.support) :
    ∃ (b : V) (a : G.Walk x b) (hb : G.Adj b u) (r : G.Walk u z), w = a.append (r.cons hb) := by
  obtain ⟨l, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hu
  obtain ⟨_, h, t, rfl⟩ := Walk.exists_eq_cons_of_ne hxu l
  obtain ⟨b, a, hb, eq⟩ := t.exists_cons_eq_concat h
  exact ⟨b, a, hb, r, by rw [eq, Walk.concat_append]⟩

/-- The edge transfer. Only the old neighbors of `u` and the source `x`
need available ends. Counts are on a fixed labelled family. -/
private theorem transfer (s : Finset I) (P : I → PathPiece G) {u x : V} (hux : G.Adj u x)
    (simple : ∀ e, total s P (uses e) ≤ 1) (fresh : total s P (uses s(u,x)) = 0)
    (source : 0 < total s P (ends x))
    (supply : ∀ y, 0 < total s P (uses s(u,y)) → 0 < total s P (ends y)) :
    ∃ Q : I → PathPiece G,
      (∀ e, total s Q (uses e) = total s P (uses e) + hit s(u,x) e) ∧
      (∀ v, total s Q (ends v) + hit x v = total s P (ends v) + hit u v) ∧
      ∀ j ∈ s, Protect u (P j) (Q j) := by
  classical
  obtain ⟨i, hi, hxi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp source
  obtain ⟨z, w, hw, pie, pid, piv, pil⟩ := orient (P i) hxi
  by_cases hu : u ∈ w.support
  · obtain ⟨b, a, hb, r, rfl⟩ := split_at_pivot w hux.ne.symm hu
    have hsup := hw.support_nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hsup
    -- The old path is x --a--> b -- u --r--> z. Set aside `a` and `bu`.
    let R : PathPiece G := ⟨u, z, r, (Walk.isPath_def r).mpr hsup.2.1⟩
    let A := Function.update P i R
    have ae (e : Sym2 V) : total s P (uses e) = total s A (uses e) + a.edges.count e + hit s(u,b) e := by
      have H := upd hi P R (uses e)
      rw [pie, Walk.edges_append, List.count_append, cons_count, @Sym2.eq_swap _ b u] at H
      change total s A (uses e) + _ = total s P (uses e) + r.edges.count e at H
      omega
    have ad (v : V) : total s A (ends v) + hit x v = total s P (ends v) + hit u v := by
      have H := upd hi P R (ends v)
      rw [pid] at H
      change total s A (ends v) + _ = total s P (ends v) + (hit u v + hit z v) at H
      omega
    have hsmall : total s A len < total s P len := by
      have H := upd hi P R len
      rw [pil, Walk.length_append, Walk.length_cons] at H
      change total s A len + _ = total s P len + r.length at H
      omega
    have hbpos : 0 < total s P (uses s(u,b)) := by
      rw [ae, hit_self]; omega
    have hbx : b ≠ x := fun h => by simp [h, fresh] at hbpos
    have hzero : total s A (uses s(u,b)) = 0 := by
      have h := ae s(u,b)
      simp only [hit_self] at h
      have := simple s(u,b)
      omega
    -- Only x can have lost its last end; ux was unused, so x is not needed
    -- as a supplier. In particular b still supplies the new missing edge bu.
    have keep (y : V) (hy : y ≠ x) (h : 0 < total s P (ends y)) : 0 < total s A (ends y) := by
      have := ad y
      rw [hit_ne hy.symm] at this
      omega
    obtain ⟨B, be, bd, bp⟩ := transfer s A hb.symm (fun e => by have := ae e; have := simple e; omega)
      hzero (keep b hbx (supply b hbpos)) (fun y hy => by
        have hy' : 0 < total s P (uses s(u,y)) := by have := ae s(u,y); omega
        exact keep y (fun h => by simp [h, fresh] at hy') (supply y hy'))
    have prot := bp i hi
    have hAi : A i = R := by simp [A]
    rw [hAi] at prot
    have rstart : u ∈ R.walk.support := r.start_mem_support
    have hBi : 0 < ends u (B i) := by
      have h := prot.2
      change hit u u + hit z u ≤ ends u (B i) at h
      simp only [hit_self] at h
      omega
    obtain ⟨z', r', hr', bie, bid, biv, _⟩ := orient (B i) hBi
    have rmem (v : V) : v ∈ r.support ↔ v ∈ r'.support := (prot.1 rstart v).trans (biv v)
    -- The recursion protected the support of `r` and its end at u. Hence
    -- b --reverse(a)--> x -- u --r'--> z' is simple.
    let w' := a.reverse.append (r'.cons hux.symm)
    have hw' : w'.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse,
        List.nodup_append]
      exact ⟨List.nodup_reverse.mpr hsup.1, hr'.support_nodup, fun v hv t ht =>
        hsup.2.2 v (List.mem_reverse.mp hv) t ((rmem t).mpr ht)⟩
    let C : PathPiece G := ⟨b, z', w', hw'⟩
    let Q := Function.update B i C
    refine ⟨Q, fun e => ?_, fun v => ?_, ?_⟩
    · have H := upd hi B C (uses e)
      rw [bie] at H
      change total s Q (uses e) + _ = _ + (a.reverse.append (r'.cons hux.symm)).edges.count e at H
      rw [Walk.edges_append, List.count_append, Walk.edges_reverse, List.count_reverse, cons_count,
        @Sym2.eq_swap _ x u, be] at H
      rw [ae]
      omega
    · have H := upd hi B C (ends v)
      rw [bid] at H
      change total s Q (ends v) + _ = _ + (hit b v + hit z' v) at H
      have := bd v
      have := ad v
      omega
    · intro j hj
      by_cases hji : j = i
      · subst j
        rw [show Q i = C by simp [Q]]
        constructor
        · intro _ v
          rw [piv]
          change v ∈ (a.append (r.cons hb)).support ↔ v ∈ (a.reverse.append (r'.cons hux.symm)).support
          simp [Walk.support_append, rmem]
        · have H := prot.2
          rw [bid] at H
          change hit u u + hit z u ≤ _ at H
          rw [pid]
          change hit x u + hit z u ≤ hit b u + hit z' u
          simp only [hit_ne hux.ne.symm, hit_ne hb.ne, Nat.zero_add]
          omega
      · simpa [Q, A, Function.update_of_ne hji] using bp j hj
  · let R : PathPiece G := ⟨u, z, w.cons hux, hw.cons hu⟩
    let Q := Function.update P i R
    refine ⟨Q, fun e => ?_, fun v => ?_, ?_⟩
    · have H := upd hi P R (uses e)
      rw [pie] at H
      change total s Q (uses e) + _ = _ + (w.cons hux).edges.count e at H
      rw [cons_count] at H
      omega
    · have H := upd hi P R (ends v)
      rw [pid] at H
      change total s Q (ends v) + _ = _ + (hit u v + hit z v) at H
      omega
    · intro j _
      by_cases hji : j = i
      · subst j
        rw [show Q i = R by simp [Q]]
        refine ⟨fun h => (hu ((piv _).mp h)).elim, ?_⟩
        rw [pid]
        change hit x u + hit z u ≤ hit u u + hit z u
        simp [hit_ne hux.ne.symm]
      · simpa [Q, Function.update_of_ne hji] using protect_refl u (P j)
termination_by total s P len
decreasing_by exact hsmall

private lemma adj_of_used (s : Finset I) (P : I → PathPiece G) {u y : V}
    (h : 0 < total s P (uses s(u,y))) : G.Adj u y := by
  classical
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  exact (P i).walk.edges_subset_edgeSet (List.count_pos_iff.mp hi)

open Classical in
/-- Insert all the edges of a walk, transferring an end backwards along it.
The only possible vertex without a spare end is the current pivot. -/
private lemma absorb (s : Finset I) (P : I → PathPiece G) {u x : V} (w : G.Walk u x)
    (simple : ∀ e, total s P (uses e) + w.edges.count e ≤ 1)
    (ready : ∀ y, y ≠ u → 0 < total s P (ends y)) :
    ∃ Q : I → PathPiece G,
      (∀ e, total s Q (uses e) = total s P (uses e) + w.edges.count e) ∧
      ∀ v, total s Q (ends v) + hit x v = total s P (ends v) + hit u v := by
  classical
  induction w generalizing P with
  | nil => exact ⟨P, fun e => by simp, fun _ => rfl⟩
  | @cons a b c hab w ih =>
    have bound e := simple e
    simp only [cons_count] at bound
    have hzero := bound s(a,b)
    rw [hit_self] at hzero
    obtain ⟨A, ae, ad, _⟩ := transfer s P hab (fun e => by have := bound e; omega)
      (by omega) (ready b hab.ne.symm) (fun y hy => ready y (adj_of_used s P hy).ne.symm)
    obtain ⟨B, be, bd⟩ := ih A (fun e => by rw [ae]; have := bound e; omega) (fun y hy => by
      have h := ad y
      rw [hit_ne hy.symm] at h
      by_cases ha : a = y
      · rw [ha, hit_self] at h; omega
      · have := ready y (Ne.symm ha); omega)
    refine ⟨B, fun e => ?_, fun v => ?_⟩
    · rw [be, ae, cons_count, Nat.add_assoc]
    · have := bd v
      have := ad v
      omega

/-- A path can be removed if one of its endpoints has load at least three:
absorb its edges into the remaining paths, at a net loss of two ends at that
vertex and no loss elsewhere. Iterating strictly decreases the index set. -/
private theorem reduce (s : Finset I) (P : I → PathPiece G)
    (simple : ∀ e, total s P (uses e) ≤ 1) (ready : ∀ v, 0 < total s P (ends v)) :
    ∃ (t : Finset I) (Q : I → PathPiece G),
      (∀ e, total t Q (uses e) = total s P (uses e)) ∧ ∀ v, total t Q (ends v) ≤ 2 := by
  classical
  by_cases hgood : ∀ v, total s P (ends v) ≤ 2
  · exact ⟨s, P, fun _ => rfl, hgood⟩
  push Not at hgood
  obtain ⟨x, high⟩ := hgood
  obtain ⟨i, hi, hxi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (ready x)
  obtain ⟨z, w, _, pie, pid, _, _⟩ := orient (P i) hxi
  let t := s.erase i
  have sub (f : PathPiece G → ℕ) : total t P f + f (P i) = total s P f := s.sum_erase_add _ hi
  have eb (e : Sym2 V) : total t P (uses e) + w.reverse.edges.count e = total s P (uses e) := by
    simpa only [Walk.edges_reverse, List.count_reverse, ← pie] using sub (uses e)
  have db (v : V) : total t P (ends v) + (hit x v + hit z v) = total s P (ends v) := by
    rw [← pid]; exact sub (ends v)
  obtain ⟨A, ae, ad⟩ := absorb t P w.reverse (fun e => (eb e).le.trans (simple e)) (fun y hy => by
    have H := db y
    rw [hit_ne hy.symm] at H
    by_cases h : x = y
    · subst y; simp only [hit_self] at H; omega
    · rw [hit_ne h] at H; have := ready y; omega)
  have eqe (e : Sym2 V) : total t A (uses e) = total s P (uses e) := (ae e).trans (eb e)
  obtain ⟨t', Q, qe, qd⟩ := reduce t A (fun e => (eqe e).le.trans (simple e)) (fun y => by
    have H := db y
    have D := ad y
    by_cases h : x = y
    · subst y; simp only [hit_self] at H D; omega
    · rw [hit_ne h] at H D; have := ready y; omega)
  exact ⟨t', Q, fun e => (qe e).trans (eqe e), qd⟩
termination_by s.card
decreasing_by classical exact Finset.card_erase_lt_of_mem hi

private def blank (G : SimpleGraph V) (v : V) : PathPiece G := ⟨v, v, Walk.nil, Walk.IsPath.nil⟩

private lemma uses_blank (e : Sym2 V) (v : V) : uses e (blank G v) = 0 := by simp [uses, blank]

private lemma single {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ p : PathPiece G, ∀ f, uses f p = hit e f := by
  classical
  induction e using Sym2.ind with
  | h x y =>
    have h : G.Adj x y := he
    refine ⟨⟨x, y, h.toWalk, h.isPath_toWalk⟩, fun f => ?_⟩
    change (Walk.cons h Walk.nil).edges.count f = _
    rw [cons_count]; simp

open Classical in
/-- Start with one trivial path per vertex and one path per edge. -/
private lemma start [Fintype V] (G : SimpleGraph V) :
    ∃ (t : Finset (V ⊕ G.edgeFinset)) (P : V ⊕ G.edgeFinset → PathPiece G),
      (∀ e, total t P (uses e) = if e ∈ G.edgeFinset then 1 else 0) ∧
      ∀ v, total t P (ends v) ≤ 2 := by
  classical
  choose E hE using fun e : G.edgeFinset => single (mem_edgeFinset.mp e.prop)
  let P := Sum.elim (blank G) E
  have cover (e : Sym2 V) : total Finset.univ P (uses e) = if e ∈ G.edgeFinset then 1 else 0 := by
    unfold total
    rw [Fintype.sum_sum_type]
    simp only [P, Sum.elim_inl, Sum.elim_inr, uses_blank, hE, Finset.sum_const_zero, Nat.zero_add]
    rw [Finset.sum_coe_sort G.edgeFinset (fun f => hit f e)]
    by_cases he : e ∈ G.edgeFinset
    · rw [if_pos he, Finset.sum_eq_single e]
      · exact hit_self e
      · exact fun _ _ h => hit_ne h
      · exact fun h => (h he).elim
    · rw [if_neg he]
      exact Finset.sum_eq_zero fun i hi => hit_ne (fun h => he (h ▸ hi))
  obtain ⟨t, Q, qe, qd⟩ := reduce Finset.univ P (fun e => by rw [cover]; split <;> omega) (fun v => by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨Sum.inl v, Finset.mem_univ _, by simp [P, blank, ends]⟩)
  exact ⟨t, Q, fun e => (qe e).trans (cover e), qd⟩

private lemma uses_of_closed (p : PathPiece G) (h : p.src = p.dst) (e : Sym2 V) : uses e p = 0 := by
  have hlen := Walk.length_eq_zero_iff.mpr (p.isPath.nil_iff_eq.mpr h)
  have hempty := List.length_eq_zero_iff.mp (p.walk.length_edges.trans hlen)
  simp [uses, hempty]

private lemma total_ends [Fintype V] (s : Finset I) (P : I → PathPiece G) :
    ∑ v, total s P (ends v) = s.card * 2 := by
  classical
  unfold total
  rw [Finset.sum_comm]
  have one (v : V) : ∑ w : V, hit v w = 1 := by simp [hit, Finset.sum_ite_eq]
  simp [ends, Finset.sum_add_distrib, one]

end PathPartitionProof

@[simp] theorem PathPiece.mem_edgeFinset {V : Type*} {G : SimpleGraph V} (p : PathPiece G)
    (e : Sym2 V) : e ∈ p.edgeFinset ↔ e ∈ p.walk.edges := Iff.rfl

/-- Convert the bundled edge finset to the usual `walk.edges.toFinset`. -/
theorem PathPiece.edgeFinset_eq_toFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (p : PathPiece G) : p.edgeFinset = p.walk.edges.toFinset := by ext e; simp

/-- A reservoir-ready partition. There are no trivial pieces, and `ends_le`
counts **all** pieces ending at the given vertex, including single edges. -/
structure BoundedPathPartition {V : Type*} [Fintype V] (G : SimpleGraph V) where
  size : ℕ
  piece : Fin size → PathPiece G
  distinct_ends : ∀ i, (piece i).src ≠ (piece i).dst
  disjoint : Pairwise fun i j => Disjoint (piece i).edgeFinset (piece j).edgeFinset
  cover [DecidableEq (Sym2 V)] [Fintype G.edgeSet] : Finset.univ.biUnion (fun i => (piece i).edgeFinset) = G.edgeFinset
  size_le : size ≤ Fintype.card V
  ends_le [DecidableEq V] (v : V) : (Finset.univ.filter (fun i => (piece i).src = v ∨ (piece i).dst = v)).card ≤ 2

open PathPartitionProof in
/-- Every finite simple graph partitions into at most `|V|` nonempty simple
paths with at most two path ends at each vertex. -/
theorem exists_bounded_path_partition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Nonempty (BoundedPathPartition G) := by
  classical
  obtain ⟨s, P, pe, pd⟩ := start G
  -- Drop just the zero-edge pieces, and give the remaining labels a Fin index.
  let t := s.filter (fun i => (P i).src ≠ (P i).dst)
  have ht : t ⊆ s := Finset.filter_subset ..
  let f : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let Q (i : Fin t.card) := P (f i).val
  have sumQ (g : PathPiece G → ℕ) : ∑ i, g (Q i) = total t P g :=
    (f.sum_comp (fun i => g (P i.val))).trans (Finset.sum_coe_sort t (fun i => g (P i)))
  have nontriv (i : Fin t.card) : (Q i).src ≠ (Q i).dst := (Finset.mem_filter.mp (f i).prop).2
  have countE (e : Sym2 V) : ∑ i, uses e (Q i) = if e ∈ G.edgeFinset then 1 else 0 := by
    rw [sumQ, ← pe]
    apply Finset.sum_subset ht
    intro i hi hn
    have h : (P i).src = (P i).dst := by simpa [t, hi] using hn
    exact uses_of_closed _ h _
  have countD (v : V) : ∑ i, ends v (Q i) ≤ 2 := by
    rw [sumQ]
    exact (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)).trans (pd v)
  refine ⟨⟨t.card, Q, nontriv, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun {e} hei hej => ?_
    have hi : 0 < uses e (Q i) := List.count_pos_iff.mpr ((Q i).mem_edgeFinset e |>.mp hei)
    have hj : 0 < uses e (Q j) := List.count_pos_iff.mpr ((Q j).mem_edgeFinset e |>.mp hej)
    have H : ∑ k ∈ ({i,j} : Finset _), uses e (Q k) ≤ ∑ k, uses e (Q k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hij, countE] at H
    split at H <;> omega
  · intro _ _
    ext e
    have := Finset.sum_pos_iff_of_nonneg (s := (Finset.univ : Finset (Fin t.card)))
      (f := fun i => uses e (Q i)) (fun _ _ => Nat.zero_le _)
    simp only [Finset.mem_univ, true_and, uses, List.count_pos_iff] at this
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, PathPiece.mem_edgeFinset]
    rw [← this]
    change 0 < ∑ i, uses e (Q i) ↔ e ∈ G.edgeFinset
    rw [countE]; split <;> simp_all
  · have h := Finset.sum_le_sum fun (v : V) (_ : v ∈ Finset.univ) => pd v
    rw [total_ends] at h
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    exact (Finset.card_le_card ht).trans (by omega)
  · intro _ v
    rw [Finset.card_filter]
    apply le_trans (Finset.sum_le_sum (g := fun i => ends v (Q i)) ?_) (countD v)
    intro i _
    by_cases ha : (Q i).src = v <;> by_cases hb : (Q i).dst = v <;> simp [ends, hit, ha, hb]

namespace BoundedPathPartition

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (D : BoundedPathPartition G)

/-- A direct unique-piece lookup for each ambient edge. -/
theorem existsUnique_mem [Fintype G.edgeSet] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃! i, e ∈ (D.piece i).edgeFinset := by
  classical
  rw [← D.cover] at he
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  exact ⟨i, hi, fun j hj => by
    by_contra h
    exact (Finset.disjoint_left.mp (D.disjoint h) hj hi)⟩

/-- All pieces have positive length. -/
theorem length_pos (i : Fin D.size) : 0 < (D.piece i).walk.length := by
  have hn := Walk.not_nil_of_ne (p := (D.piece i).walk) (D.distinct_ends i)
  exact Nat.pos_of_ne_zero (fun h => hn (Walk.length_eq_zero_iff.mp h))

open Classical in
/-- Indices of the paths with an end at `v`. -/
noncomputable def endsAt (v : V) : Finset (Fin D.size) :=
  Finset.univ.filter fun i => (D.piece i).src = v ∨ (D.piece i).dst = v

@[simp] theorem mem_endsAt (i : Fin D.size) (v : V) :
    i ∈ D.endsAt v ↔ (D.piece i).src = v ∨ (D.piece i).dst = v := by simp [endsAt]

open PathPartitionProof in
/-- Double counting the path ends. -/
theorem sum_card_endsAt : ∑ v, (D.endsAt v).card = 2 * D.size := by
  classical
  have h (v : V) : (D.endsAt v).card = total Finset.univ D.piece (ends v) := by
    rw [endsAt, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hne := D.distinct_ends i
    by_cases ha : (D.piece i).src = v <;> by_cases hb : (D.piece i).dst = v <;>
      simp_all [ends, hit]
  simp_rw [h]
  rw [total_ends]; simp [Nat.mul_comm]

/-- Odd degree is equivalent to an odd number of ends. This applies to the
actual partition after all trivial paths have been discarded. -/
theorem odd_degree_iff (v : V) [Fintype (G.neighborSet v)] : Odd (G.degree v) ↔ Odd (D.endsAt v).card := by
  classical
  let F (i : Fin D.size) := (D.piece i).edgeFinset.filter (fun e => v ∈ e)
  have deg : G.degree v = ∑ i, (F i).card := by
    rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, ← D.cover, Finset.filter_biUnion]
    exact Finset.card_biUnion fun i _ j _ hij =>
      (D.disjoint hij).mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have odd (i : Fin D.size) : Odd (F i).card ↔ (D.piece i).src = v ∨ (D.piece i).dst = v := by
    have ht := (D.piece i).isPath.isTrail
    change Odd ((D.piece i).edgeFinset.filter (fun e => v ∈ e)).card ↔ _
    rw [PathPiece.edgeFinset_eq_toFinset, ht.edges_nodup.card_eq_countP, ← Nat.not_even_iff_odd,
      ht.even_countP_edges_iff]
    simp [D.distinct_ends i, eq_comm]
    tauto
  rw [deg, Finset.odd_sum_iff_odd_card_odd]
  have h : (Finset.univ.filter fun i => Odd (F i).card) = D.endsAt v := by ext i; simp [endsAt, odd]
  rw [h]

/-- Odd vertices have exactly one end, not just at most two. -/
theorem card_endsAt_eq_one_iff (v : V) [Fintype (G.neighborSet v)] : (D.endsAt v).card = 1 ↔ Odd (G.degree v) := by
  classical
  rw [D.odd_degree_iff, Nat.odd_iff]
  have : (D.endsAt v).card ≤ 2 := D.ends_le v
  omega

end BoundedPathPartition

/-- The all-odd case: exactly half as many paths as vertices, with each vertex
an end exactly once. There is no connectivity hypothesis. -/
theorem exists_all_odd_path_partition {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (h : ∀ v, Odd (G.degree v)) :
    ∃ D : BoundedPathPartition G, 2 * D.size = Fintype.card V ∧ ∀ v, (D.endsAt v).card = 1 := by
  obtain ⟨D⟩ := exists_bounded_path_partition G
  have one (v : V) := (D.card_endsAt_eq_one_iff v).mpr (h v)
  refine ⟨D, ?_, one⟩
  rw [← D.sum_card_endsAt]; simp [one]

end EG184
