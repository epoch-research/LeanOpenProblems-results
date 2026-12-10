import Submission.LocalDefs

/-! Moving the two ends of one path past the high-damage vertices. A simple
path cannot spend more than `Z.card` consecutive vertices in `Z`. -/

open SimpleGraph Finset
namespace Weighted184.Rough
variable {V : Type*} {H G R : SimpleGraph V} {a b : V}

private theorem near_start (p : H.Walk a b) (hp : p.IsPath) (Z : Finset V) (h : Z.card ≤ p.length) :
    ∃ i ≤ Z.card, p.getVert i ∉ Z := by
  classical
  by_contra! hh
  have hi : Set.InjOn p.getVert (↑(range (Z.card+1)) : Set ℕ) := hp.getVert_injOn.mono
    (fun j hj => (Nat.le_of_lt_succ (mem_range.mp hj)).trans h)
  have := card_le_card_of_injOn p.getVert (fun j hj => hh j (Nat.le_of_lt_succ (mem_range.mp hj))) hi
  simp at this

/-- Keep one contiguous subpath and drop at most `2 |Z|` end edges. -/
theorem trim (p : H.Walk a b) (hp : p.IsPath) (Z : Finset V) (hl : 2*Z.card+1 < p.length) :
    ∃ (x y : V) (w : H.Walk x y), x ∉ Z ∧ y ∉ Z ∧ w.IsSubwalk p ∧ w.IsPath ∧
      1 < w.length ∧ p.length ≤ w.length + 2*Z.card := by
  obtain ⟨i, hi, ha⟩ := near_start p hp Z (by omega)
  obtain ⟨j, hj, hb⟩ := near_start p.reverse ((p.isPath_reverse_iff).mpr hp) Z (by rw [Walk.length_reverse]; omega)
  rw [Walk.getVert_reverse] at hb
  let l := p.length - j - i
  let w := (p.drop i).take l
  have hlen : w.length = l := by rw [Walk.take_length, Walk.drop_length]; dsimp [l]; omega
  refine ⟨_, _, w, ha, ?_, ((p.drop i).isSubwalk_take l).trans (p.isSubwalk_drop i), (hp.drop i).take l, ?_, ?_⟩
  · rw [Walk.drop_getVert, show i+l = p.length-j by dsimp [l]; omega]; exact hb
  · rw [hlen]; dsimp [l]; omega
  · rw [hlen]; dsimp [l]; omega

/-- A subpath in the main graph, closed by a connector meeting it only at
its two ends, contributes one ordinary ambient block. -/
theorem close_atom {x y : V} (w : H.Walk x y) (q : R.Walk y x) (hw : w.IsPath) (hq : q.IsPath)
    (hH : H ≤ G) (hR : R ≤ G) (hl : 1 < w.length)
    (hd : ∀ z ∈ w.support, z ∈ q.support → z = x ∨ z = y) :
    Atom G (w.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet) := by
  let p := w.mapLe hH
  let r := q.mapLe hR
  have hs (z) (hzp : z ∈ p.support.tail) (hzr : z ∈ r.support.tail) : False := by
    have h1 : x ∉ p.support.tail := List.nodup_cons.mp (p.cons_tail_support ▸ (hw.mapLe hH).support_nodup) |>.1
    have h2 : y ∉ r.support.tail := List.nodup_cons.mp (r.cons_tail_support ▸ (hq.mapLe hR).support_nodup) |>.1
    have hzp' : z ∈ w.support := by simpa only [p,Walk.support_mapLe_eq_support] using List.mem_of_mem_tail hzp
    have hzr' : z ∈ q.support := by simpa only [r,Walk.support_mapLe_eq_support] using List.mem_of_mem_tail hzr
    rcases hd z hzp' hzr' with rfl | rfl
    · exact h1 hzp
    · exact h2 hzr
  have hc := (hw.mapLe hH).isCycle_append (hq.mapLe hR) (List.disjoint_left.mpr (fun _ => hs _))
    (Or.inl (show 1 < p.length by simpa [p] using hl))
  refine ⟨_, Or.inl ⟨x,p.append r,hc,rfl⟩, ?_⟩
  simp only [Walk.edgeSet_toSubgraph, Walk.edgeSet_append, p, r, Walk.edgeSet_mapLe_eq_edgeSet]

open Classical in
lemma subpath_loss {x y : V} {p : H.Walk a b} {w : H.Walk x y} (hw : w.IsSubwalk p)
    (hp : p.IsPath) (hs : w.IsPath) :
    (p.edges.toFinset \ w.edges.toFinset).card = p.length - w.length := by
  have h : w.edges.toFinset ⊆ p.edges.toFinset := fun _ he => List.mem_toFinset.mpr (hw.edges_subset (List.mem_toFinset.mp he))
  rw [card_sdiff_of_subset h,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup, List.toFinset_card_of_nodup hs.isTrail.edges_nodup,
    Walk.length_edges, Walk.length_edges]

end Weighted184.Rough
