import Submission.PathData

/-! A trail schedule for inserting the edges of a finite graph into a path family. -/

namespace Erdos184Paths

open SimpleGraph

variable {V : Type*}

/-- One block of the schedule, with arbitrary repeated vertices but no repeated edges. -/
structure ScheduledTrail (G : SimpleGraph V) where
  start : V
  stop : V
  walk : G.Walk start stop
  nonempty : ¬ walk.Nil
  isTrail : walk.IsTrail

namespace ScheduledTrail
variable {G : SimpleGraph V}

def bag (t : ScheduledTrail G) : Multiset (Sym2 V) := t.walk.edges

def ends (t : ScheduledTrail G) : Set V := {t.start, t.stop}

private theorem incident (t : ScheduledTrail G) {x : V} (hx : x ∈ t.ends) :
    ∃ y, s(x,y) ∈ t.bag := by
  rcases (show x = t.start ∨ x = t.stop by simpa [ends] using hx) with rfl | rfl
  · exact ⟨_, t.walk.mk_start_snd_mem_edges t.nonempty⟩
  · exact ⟨t.walk.penultimate, Sym2.eq_swap ▸ t.walk.mk_penultimate_end_mem_edges t.nonempty⟩

private theorem singleton_erase {α : Type*} [DecidableEq α] {S : Finset α} {e : α} (he : e ∈ S) :
    ({e} : Multiset α) + (S.erase e).val = S.val := by
  rw [Multiset.singleton_add, Finset.erase_val, Multiset.cons_erase he]

/-- Widen a nonempty walk at either end until its endpoints no longer see a remaining edge. -/
private theorem extend {S : Finset (Sym2 V)} (hS : ∀ u v, s(u,v) ∈ S → G.Adj u v)
    (R : Finset (Sym2 V)) {a b : V} (w : G.Walk a b) (hn : ¬ w.Nil)
    (hpart : (w.edges : Multiset _) + R.val = S.val) :
    ∃ (t : ScheduledTrail G) (R' : Finset (Sym2 V)), R' ⊆ R ∧
      t.bag + R'.val = S.val ∧ ∀ x ∈ t.ends, ∀ y, s(x,y) ∉ R' := by
  classical
  induction R using Finset.strongInductionOn generalizing a b with
  | _ R ih =>
    have hR : R ⊆ S := by
      intro e he
      change e ∈ S.val
      rw [← hpart]
      exact Multiset.mem_add.mpr (.inr he)
    have grow {c d : V} (w' : G.Walk c d) (hn' : ¬ w'.Nil) {e : Sym2 V} (he : e ∈ R)
        (hb : (w'.edges : Multiset _) = (w.edges : Multiset _) + {e}) :
        ∃ (t : ScheduledTrail G) (R' : Finset (Sym2 V)), R' ⊆ R ∧
          t.bag + R'.val = S.val ∧ ∀ x ∈ t.ends, ∀ y, s(x,y) ∉ R' := by
      have hp : (w'.edges : Multiset _) + (R.erase e).val = S.val := by
        rw [hb, add_assoc, singleton_erase he, hpart]
      obtain ⟨t, R', hs, ht, hf⟩ := ih (R.erase e) (Finset.erase_ssubset he) w' hn' hp
      exact ⟨t, R', hs.trans (Finset.erase_subset ..), ht, hf⟩
    by_cases ha : ∃ y, s(a,y) ∈ R
    · obtain ⟨y, hy⟩ := ha
      have adj := (hS _ _ (hR hy)).symm
      apply grow (w.cons adj) Walk.not_nil_cons hy
      rw [Walk.edges_cons, Sym2.eq_swap (a := y) (b := a)]
      exact add_comm ({s(a,y)} : Multiset _) (w.edges : Multiset _)
    by_cases hb : ∃ y, s(b,y) ∈ R
    · obtain ⟨y, hy⟩ := hb
      have adj := hS _ _ (hR hy)
      apply grow (w.concat adj) (by simp [Walk.concat]) hy
      rw [Walk.edges_concat, List.concat_eq_append]
      rfl
    have hnodup : ((w.edges : Multiset _) + R.val).Nodup := hpart ▸ S.nodup
    let t : ScheduledTrail G := ⟨a, b, w, hn, ⟨(Multiset.nodup_add.mp hnodup).1⟩⟩
    refine ⟨t, R, fun _ h => h, hpart, ?_⟩
    intro x hx y hy
    rcases (show x = a ∨ x = b by simpa [t, ends] using hx) with rfl | rfl
    · exact ha ⟨y, hy⟩
    · exact hb ⟨y, hy⟩

end ScheduledTrail

/-- Partition a finite set of graph edges into nonempty trails with pairwise disjoint endpoint
sets. Successive trails are maximal at both ends in the remaining edges. -/
theorem exists_trail_schedule (G : SimpleGraph V) (S : Finset (Sym2 V))
    (hS : ∀ u v, s(u,v) ∈ S → G.Adj u v) :
    ∃ ts : List (ScheduledTrail G), (ts.map ScheduledTrail.bag).sum = S.val ∧
      ts.Pairwise (fun s t => Disjoint s.ends t.ends) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨[], rfl, .nil⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, s(a,b) ∈ S := by
      induction e using Sym2.inductionOn with | _ a b => exact ⟨a, b, he⟩
    have adj := hS _ _ hab
    have hpart : (adj.toWalk.edges : Multiset _) + (S.erase s(a,b)).val = S.val := by
      rw [adj.edges_toWalk, Multiset.coe_singleton, ScheduledTrail.singleton_erase hab]
    obtain ⟨t, R, hR, hp, hf⟩ := ScheduledTrail.extend hS _ adj.toWalk Walk.not_nil_cons hpart
    have hlt : R ⊂ S := lt_of_le_of_lt hR (Finset.erase_ssubset hab)
    obtain ⟨l, hl, hlPair⟩ := ih R hlt (fun u v huv => hS u v (hlt.le huv))
    refine ⟨t :: l, by simpa [hl] using hp, List.pairwise_cons.mpr ⟨?_, hlPair⟩⟩
    intro t' ht'
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y, hy⟩ := t'.incident hx'
    have hle : t'.bag ≤ (l.map ScheduledTrail.bag).sum :=
      List.single_le_sum (fun _ _ => Multiset.zero_le _) _ (List.mem_map_of_mem ht')
    rw [hl] at hle
    exact hf x hx y (Multiset.subset_of_le hle hy)

variable {I : Type*}

/-- The single-edge insertion rule required by the schedule. -/
abbrev EdgeStep (V I : Type*) [Fintype I] [Inhabited V] : Prop :=
  ∀ (p : Paths V I) (u v : V), p.edges.Nodup → u ≠ v → s(u,v) ∉ p.edges → (∀ x, x ∈ p.ends) →
    ∃ q : Paths V I, q.edges = p.edges + {s(u,v)} ∧ q.ends + {v} = p.ends + {u}

section Simulation

variable [Fintype I] [Inhabited V] [DecidableEq V] {G : SimpleGraph V}

/-- Simulate the rest of a trail whose prefix transferred one endpoint between `start` and `a`.
The current multiset is short at most one endpoint relative to `base`. -/
private theorem insertWalk (addEdge : EdgeStep V I) {a b : V} (w : G.Walk a b)
    (p : Paths V I) (base : Multiset V) (start : V) (hbase : ∀ x, 2 ≤ base.count x)
    (hbal : p.ends + {a} = base + {start})
    (hnodup : (p.edges + (w.edges : Multiset _)).Nodup) :
    ∃ q : Paths V I, q.edges = p.edges + w.edges ∧ q.ends + {b} = base + {start} := by
  induction w generalizing p with
  | nil => exact ⟨p, by simp, hbal⟩
  | @cons a v b h w ih =>
    have hpos (x : V) : x ∈ p.ends := by
      apply Multiset.count_pos.mp
      have hc := congrArg (Multiset.count x) hbal
      have hx := hbase x
      simp only [Multiset.count_add, Multiset.count_singleton] at hc
      split_ifs at hc <;> omega
    have heq : p.edges + ((w.cons h).edges : Multiset _) =
        s(a,v) ::ₘ (p.edges + (w.edges : Multiset _)) := by
      rw [Walk.edges_cons, ← Multiset.cons_coe, Multiset.add_cons]
    have hfresh : s(a,v) ∉ p.edges := fun he =>
      (Multiset.nodup_cons.mp (heq ▸ hnodup)).1 (Multiset.mem_add.mpr (.inl he))
    obtain ⟨p', he, hb⟩ := addEdge p a v (Multiset.nodup_add.mp hnodup).1 h.ne hfresh hpos
    have hstep : p'.edges + (w.edges : Multiset _) = p.edges + ((w.cons h).edges : Multiset _) := by
      rw [he, add_assoc]
      rfl
    obtain ⟨q, hq, hq'⟩ := ih p' (hb.trans hbal) (hstep ▸ hnodup)
    exact ⟨q, hq.trans hstep, hq'⟩

/-- Run a list of trail blocks. Every unprocessed block still has exactly four copies of each
endpoint, because the endpoint sets of different blocks are disjoint. -/
private theorem insertSchedule (addEdge : EdgeStep V I) (ts : List (ScheduledTrail G))
    (hd : ts.Pairwise (fun s t => Disjoint s.ends t.ends)) (p : Paths V I)
    (hn : (p.edges + (ts.map ScheduledTrail.bag).sum).Nodup)
    (hbd : ∀ x, 3 ≤ p.ends.count x ∧ p.ends.count x ≤ 5)
    (hfour : ∀ t ∈ ts, ∀ x ∈ t.ends, p.ends.count x = 4) :
    ∃ q : Paths V I, q.edges = p.edges + (ts.map ScheduledTrail.bag).sum ∧
      ∀ x, 3 ≤ q.ends.count x ∧ q.ends.count x ≤ 5 := by
  induction ts generalizing p with
  | nil => exact ⟨p, by simp, hbd⟩
  | cons t ts ih =>
    rw [List.pairwise_cons] at hd
    simp only [List.map_cons, List.sum_cons, ← add_assoc] at hn ⊢
    obtain ⟨p', he, hb⟩ := insertWalk addEdge t.walk p p.ends t.start
      (fun x => le_trans (by decide : 2 ≤ 3) (hbd x).1) rfl (Multiset.nodup_add.mp hn).1
    change p'.edges = p.edges + t.bag at he
    have hcount (x : V) : p'.ends.count x + (if x = t.stop then 1 else 0) =
        p.ends.count x + (if x = t.start then 1 else 0) := by
      simpa only [Multiset.count_add, Multiset.count_singleton] using congrArg (Multiset.count x) hb
    have hbd' (x : V) : 3 ≤ p'.ends.count x ∧ p'.ends.count x ≤ 5 := by
      have hx := hcount x
      by_cases hxt : x ∈ t.ends
      · have h4 := hfour t (List.mem_cons_self ..) x hxt
        split_ifs at hx <;> omega
      · have hh : x ≠ t.start ∧ x ≠ t.stop := by simpa [ScheduledTrail.ends] using hxt
        rw [if_neg hh.1, if_neg hh.2, add_zero, add_zero] at hx
        exact hx ▸ hbd x
    have hfour' (t' : ScheduledTrail G) (ht' : t' ∈ ts) (x : V) (hx' : x ∈ t'.ends) :
        p'.ends.count x = 4 := by
      have hx : x ∉ t.ends := fun h => Set.disjoint_left.mp (hd.1 t' ht') h hx'
      have hh : x ≠ t.start ∧ x ≠ t.stop := by simpa [ScheduledTrail.ends] using hx
      simpa [hh.1, hh.2, hfour t' (List.mem_cons_of_mem _ ht') x hx'] using hcount x
    obtain ⟨q, hq, hq'⟩ := ih hd.2 p' (he ▸ hn) hbd' hfour'
    exact ⟨q, by rw [hq, he], hq'⟩

/-- Two singleton paths per vertex. -/
private def singletonPaths (V : Type*) : Paths V (V × Bool) where
  seq i := [i.1]
  ne_nil _ := by simp
  nodup _ := by simp

omit [Inhabited V] [DecidableEq V] in
private lemma singletonPaths_edges [Fintype V] : (singletonPaths V).edges = 0 := by
  simp [Paths.edges, singletonPaths, edgeBag]

private lemma singletonPaths_count [Fintype V] (x : V) : (singletonPaths V).ends.count x = 4 := by
  classical
  have cnt (y : V) : Multiset.count x ({y} + {y} : Multiset V) = if x = y then 2 else 0 := by
    rw [Multiset.count_add, Multiset.count_singleton]; split_ifs <;> rfl
  simp only [Paths.ends, Multiset.count_sum', Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ y : V, Multiset.count x (({y} + {y}) + ({y} + {y}) : Multiset V)) = 4
  simp_rw [Multiset.count_add _ ({_} + {_}) ({_} + {_}), cnt, Finset.sum_add_distrib]
  simp

/-- Using only the single-edge insertion rule, realize every edge exactly once. There are
`Fintype.card (V × Bool) = 2 * Fintype.card V` nonempty (possibly singleton) simple paths. -/
theorem exists_paths_of_addEdge [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (addEdge : EdgeStep V (V × Bool)) :
    ∃ p : Paths V (V × Bool), p.edges = G.edgeFinset.val ∧ ∀ x, p.ends.count x ≤ 5 := by
  obtain ⟨ts, hsum, hd⟩ := exists_trail_schedule G G.edgeFinset
    (fun _ _ h => (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp h))
  have h4 := @singletonPaths_count V _ _ _
  obtain ⟨q, hq, hb⟩ := insertSchedule addEdge ts hd (singletonPaths V)
    (by rw [singletonPaths_edges, zero_add, hsum]; exact G.edgeFinset.nodup)
    (fun x => by rw [h4 x]; decide) (fun _ _ x _ => h4 x)
  exact ⟨q, by simpa [singletonPaths_edges, hsum] using hq, fun x => (hb x).2⟩

end Simulation

private theorem ends_inhabited_congr [Fintype I] (p : Paths V I) (i j : Inhabited V) :
    @Paths.ends V I _ i p = @Paths.ends V I _ j p := by
  unfold Paths.ends
  apply Finset.sum_congr rfl
  intro k _
  cases h : p.seq k with
  | nil => exact (p.ne_nil k h).elim
  | cons a as =>
    change {a} + {(a :: as).getLastD i.default} = {a} + {(a :: as).getLastD j.default}
    rw [List.getLastD_cons, List.getLastD_cons]

theorem path_index_card (V : Type*) [Fintype V] : Fintype.card (V × Bool) = 2 * Fintype.card V := by
  simp [Fintype.card_prod, Nat.mul_comm]

/-- The variant with no inhabitedness assumption on the vertex type. For an empty type no
insertion is needed; the final endpoint bound holds for every choice of default vertex. -/
theorem exists_paths_of_addEdge_all [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (addEdge : ∀ [Inhabited V], EdgeStep V (V × Bool)) :
    ∃ p : Paths V (V × Bool), p.edges = G.edgeFinset.val ∧
      ∀ [Inhabited V], ∀ x, p.ends.count x ≤ 5 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · let _ : IsEmpty V := hV
    refine ⟨singletonPaths V, ?_, ?_⟩
    · rw [singletonPaths_edges, Finset.eq_empty_of_isEmpty G.edgeFinset]; rfl
    · intro j x; exact isEmptyElim x
  · let i : Inhabited V := Classical.inhabited_of_nonempty hV
    obtain ⟨p, he, hb⟩ := exists_paths_of_addEdge G addEdge
    refine ⟨p, he, ?_⟩
    intro j x
    rw [ends_inhabited_congr p j i]
    exact hb x

end Erdos184Paths
