import Submission.ReturnsTraffic184

/-! # Following and simplifying a ribbon's traffic

All reachability here is in a *per-ribbon graph* of allocated edges. Thus
simplifying the walk cannot introduce any new traffic or a main-path vertex. -/
namespace EG184.Returning
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset
universe u
variable {V : Type u}

private theorem reachable_list {G : SimpleGraph V} (p : List V) (a b : V)
    (ha : p.head? = some a) (hb : p.getLast? = some b)
    (adj : ∀ x y, s(x,y) ∈ edgeListSet p → G.Adj x y) : G.Reachable a b := by
  induction p using List.twoStepInduction generalizing a with
  | nil => contradiction
  | singleton x =>
    obtain rfl : x = a := Option.some.inj ha
    obtain rfl : x = b := Option.some.inj hb
    exact .rfl
  | cons_cons x y l _ ih =>
    obtain rfl : x = a := Option.some.inj ha
    have first := adj x y (by simp [edgeListSet,lineEdges])
    apply first.reachable.trans
    exact ih y y rfl hb (fun v w he => adj v w (by
      change _ ∈ ((s(x,y)) :: lineEdges (y::l)).toFinset
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))))

variable {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}
  {D : Ready F} {R : Sketch D} {L : Links R} {T : EndpointAssignment D} (S : Service L T)

private def net (i : Idx D) := SimpleGraph.fromEdgeSet (track S i)

private theorem step (s : Segment R) {a b : V} (h : s(a,b) ∈ segEdges S s) : (net S s.owner).Adj a b :=
  ⟨⟨s,rfl,h⟩,(J.onE a b (seg_sub S s h)).2.2⟩

private theorem along_arm (o : D.EndIndex) : (net S o.1).Reachable (D.endVertex o) (T.tip o) :=
  (step S (.arm o) (mem_singleton.mpr rfl)).reachable

private theorem along_link (j : Pos R) : (net S j.1).Reachable (depart L j) (arrive L j) := by
  have f : (net S j.1).Reachable (L.link j).1 (L.link j).2.2 :=
    (step S (.link j) (mem_insert_self ..)).reachable.trans
      (step S (.link j) (mem_insert_of_mem (mem_singleton_self _))).reachable
  cases hb : (hop R j).back <;> simp only [depart,arrive,hb,Bool.false_eq_true,↓reduceIte]
  · exact f
  · exact f.symm

private theorem along_gap (j : Gap R) : (net S j.1).Reachable (srcAt L T j) (dstAt L T j) := by
  have a := src_loc L T j
  have b := dst_loc L T j
  cases hn : nodeAt R j with
  | inr x =>
    rw [hn] at a b
    have he : srcAt L T j = dstAt L T j := Eq.trans a (Eq.symm b)
    rw [he]
  | inl c =>
    rw [hn] at a
    let q : Job R := ⟨⟨c,a.1⟩,⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩⟩
    have hr := S.routed q
    exact reachable_list (S.path q) _ _ hr.src hr.dst (fun _ _ he => step S (.job q) he)

/-- Interleave gaps and oriented physical links; the initial and final arms
close the walk to the designated anchors. A zero-hop route uses just one gap. -/
private theorem across (i : Idx D) : (net S i).Reachable (rib D i).start (rib D i).stop := by
  have prog (k : Fin ((R.routes i).length+1)) : (net S i).Reachable (rib D i).start (dstAt L T ⟨i,k⟩) := by
    induction k using Fin.induction with
    | zero => exact (along_arm S (i,false)).trans (along_gap S ⟨i,0⟩)
    | succ k ih =>
      rw [dst_cast L T ⟨i,k⟩] at ih
      have next := along_gap S ⟨i,k.succ⟩
      rw [src_succ L T ⟨i,k⟩] at next
      exact (ih.trans (along_link S ⟨i,k⟩)).trans next
  have done := prog (Fin.last _)
  rw [dst_last] at done
  exact done.trans (along_arm S (i,true)).symm

private structure Within (i : Idx D) (p : List V) : Prop where
  src : p.head? = some (rib D i).start
  dst : p.getLast? = some (rib D i).stop
  simple : p.Nodup
  sub : ∀ e ∈ edgeListSet p, e ∈ track S i
  inter : ∀ x ∈ p, x ∈ (rib D i).word → x = (rib D i).start ∨ x = (rib D i).stop

private theorem simple_across (i : Idx D) : ∃ p : List V, Within S i p := by
  apply (across S i).elim_path
  rintro ⟨w,hw⟩
  have belongs {e : Sym2 V} (he : e ∈ w.edges) : e ∈ track S i := by
    obtain ⟨⟨a,b⟩,rfl⟩ := e.exists_rep
    exact (w.adj_of_mem_edges he).1
  refine ⟨w.support, ⟨?_,?_,hw.support_nodup,?_,?_⟩⟩
  · simp [List.head?_eq_some_head w.support_ne_nil]
  · simp [List.getLast?_eq_some_getLast w.support_ne_nil]
  · intro e he
    exact belongs (by simpa only [edgeListSet,Router.lineEdges_support,List.mem_toFinset] using he)
  · intro x hx hm
    rcases SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mp hx with he | ⟨e,he,hx⟩
    · exact Or.inr he
    · exact track_inter S i (belongs he) hx hm

/-- Package the independent simple paths; the per-ribbon graphs certify
all edge exclusions after loop erasure. -/
theorem assemble (S : Service L T) : Nonempty (Returns D) := by
  choose path h using simple_across S
  refine ⟨⟨path, fun i => (h i).src, fun i => (h i).dst, fun i => (h i).simple,
    fun i => (h i).inter, fun i e he => track_sub S i ((h i).sub e he), ?_, ?_⟩⟩
  · intro i; apply disjoint_left.mpr; intro e he
    exact track_skip S i ((h i).sub e he)
  · intro i j hne
    apply disjoint_left.mpr; intro e he he'
    exact Set.disjoint_left.mp (track_disj S hne) ((h i).sub e he) ((h j).sub e he')

end
end EG184.Returning
