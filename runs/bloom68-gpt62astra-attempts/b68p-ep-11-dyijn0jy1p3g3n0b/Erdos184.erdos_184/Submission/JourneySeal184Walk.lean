import Submission.JourneySeal184Words

/-! # The return word of an itinerary

Keep each core run intact. Between successive runs insert just the optional
middle vertex: the two ports of the link are already in the runs.
-/

namespace EG184.Routing.JourneySeal

variable {V I : Type*}

def walk (run : Halt I V → List V) : List (Halt I V) → List V
  | [] => []
  | [h] => run h
  | h :: k :: t => run h ++ h.middle.toList ++ walk run (k :: t)

theorem links_step (h k : Halt I V) (t : List (Halt I V)) :
    linkWords (h :: k :: t) = linkOf h k ::ₘ linkWords (k :: t) := rfl

variable {run : Halt I V → List V} {r : List (Halt I V)}

theorem walk_terminals (hr : ∀ h ∈ r, between (run h) h.enter h.exit) :
    (walk run r).head? = (r.map Halt.enter).head? ∧
    (walk run r).getLast? = (r.map Halt.exit).getLast? := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | cons h r ih =>
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp hr
    cases r with
    | nil => exact hh.2
    | cons k t =>
      obtain ⟨hb, he⟩ := ih ht
      have hne : walk run (k :: t) ≠ [] := by
        intro hempty
        simp [hempty] at hb
      rw [walk]
      constructor
      · simp [hh.2.1]
      · rw [List.getLast?_append_of_ne_nil _ hne, he]
        simp only [List.map_cons, List.getLast?_cons_cons]

theorem walk_edges (hr : ∀ h ∈ r, between (run h) h.enter h.exit) :
    wordEdges (walk run r) = (r.map (fun h ↦ wordEdges (run h))).sum + wordSum (linkWords r) := by
  induction r with
  | nil => rfl
  | cons h r ih =>
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp hr
    cases r with
    | nil =>
      change wordEdges (run h) = (wordEdges (run h) + 0) + 0
      simp
    | cons k t =>
      have hb : (walk run (k :: t)).head? = some k.enter := (walk_terminals ht).1
      rw [walk, wordEdges_connect hh.2.2 hb, ih ht, links_step]
      simp only [wordSum, Multiset.cons_bind, List.map_cons, List.sum_cons, linkOf]
      ac_rfl

private theorem middle_cons (h : Halt I V) (r : List (Halt I V)) :
    (h :: r).filterMap Halt.middle = h.middle.toList ++ r.filterMap Halt.middle := by
  cases he : h.middle <;> simp [he]

/-- The inventory on the right can include one unused middle (that of the last halt). -/
private theorem walk_vertices (run : Halt I V → List V) (r : List (Halt I V)) :
    (walk run r : Multiset V) ≤ (r.flatMap run : Multiset V) + (r.filterMap Halt.middle : Multiset V) := by
  induction r with
  | nil => exact le_rfl
  | cons h r ih =>
    cases r with
    | nil =>
      change (run h : Multiset V) ≤ ((run h ++ [] : List V) : Multiset V) + _
      rw [List.append_nil]
      exact le_self_add
    | cons k t =>
      rw [walk, List.flatMap_cons, middle_cons]
      simp only [← Multiset.coe_add]
      calc
        _ ≤ (run h : Multiset V) + (h.middle.toList : Multiset V) +
            (((k :: t).flatMap run : Multiset V) + ((k :: t).filterMap Halt.middle : Multiset V)) :=
          add_le_add_right ih _
        _ = _ := by ac_rfl

variable {C : I → Finset V} {lab : V → Label} {cp : Colored V}

theorem walk_nodup [Fintype I] (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hj : Journey C lab cp r) (hr : ∀ h ∈ r, Local C lab cp.1 h.idx h.enter h.exit (run h)) :
    (walk run r).Nodup := by
  classical
  have hcores : (r.flatMap run).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun h hm ↦ (hr h hm).1.1, ?_⟩
    have hi : r.Pairwise (fun h k ↦ h.idx ≠ k.idx) := List.pairwise_map.mp hj.distinct
    apply hi.imp_of_mem
    intro h k hh hk hne z hz h'z
    exact Finset.disjoint_left.mp (hd hne) ((hr h hh).2.1 z hz) ((hr k hk).2.1 z h'z)
  apply Multiset.coe_nodup.mp (Multiset.nodup_of_le (walk_vertices run r) ?_)
  refine Multiset.nodup_add.mpr ⟨hcores, hj.middles, Multiset.disjoint_left.mpr ?_⟩
  intro z hcore hmid
  obtain ⟨h, hh, hz⟩ := List.mem_flatMap.mp hcore
  exact hj.outside z hmid (Finset.mem_biUnion.mpr ⟨h.idx, Finset.mem_univ _, (hr h hh).2.1 z hz⟩)

/-- Only the outermost ports can escape the job color: every internal port is
on a colored link, and the strict interiors of the core runs are router-colored. -/
theorem walk_color {c : Col} (hr : ∀ h ∈ r, Local C lab c h.idx h.enter h.exit (run h))
    (hl : ∀ p ∈ linkWords r, ∀ z ∈ p, lab z = (c,false)) :
    ∀ z ∈ walk run r, some z = (r.map Halt.enter).head? ∨
      some z = (r.map Halt.exit).getLast? ∨ (lab z).1 = c := by
  induction r with
  | nil => simp [walk]
  | cons h r ih =>
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp hr
    cases r with
    | nil =>
      intro z hz
      by_cases ha : z = h.enter
      · exact Or.inl (congrArg some ha)
      by_cases hb : z = h.exit
      · exact Or.inr (Or.inl (congrArg some hb))
      exact Or.inr (Or.inr (congrArg Prod.fst (hh.2.2 z hz ha hb)))
    | cons k t =>
      rw [links_step] at hl
      obtain ⟨hlink, htail⟩ := Multiset.forall_mem_cons.mp hl
      have port {z} (hz : z ∈ linkOf h k) : (lab z).1 = c := congrArg Prod.fst (hlink z hz)
      intro z hz
      simp only [walk, List.mem_append] at hz
      simp only [List.map_cons, List.head?_cons, List.getLast?_cons_cons]
      rcases hz with (hz | hz) | hz
      · by_cases ha : z = h.enter
        · exact Or.inl (congrArg some ha)
        by_cases hb : z = h.exit
        · exact Or.inr (Or.inr (port (List.mem_cons.mpr (Or.inl hb))))
        exact Or.inr (Or.inr (congrArg Prod.fst (hh.2.2 z hz ha hb)))
      · exact Or.inr (Or.inr (port (List.mem_cons_of_mem _ (List.mem_append_left _ hz))))
      · rcases ih ht htail z hz with h | h | h
        · have he : z = k.enter := Option.some.inj h
          exact Or.inr (Or.inr (port (by simp [linkOf, he])))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

end EG184.Routing.JourneySeal
