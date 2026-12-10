import Submission.CFSTypes

/-! # Path calculus for closing guest paths

The edge sets are the consecutive unordered pairs of list entries. In particular,
when two lines are joined at a common terminal that vertex must not be duplicated.
-/

namespace EG.CFS.ClosureProof

variable {V : Type*} [DecidableEq V]

theorem deg_mono {A C : Finset (Sym2 V)} (h : A ⊆ C) (z : V) : deg A z ≤ deg C z :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem deg_union_le (A C : Finset (Sym2 V)) (z : V) : deg (A ∪ C) z ≤ deg A z + deg C z := by
  simp only [deg, Finset.filter_union]
  exact Finset.card_union_le _ _

theorem deg_insert_le (e : Sym2 V) (A : Finset (Sym2 V)) (z : V) :
    deg (insert e A) z ≤ deg A z + 1 := by
  simp only [deg, Finset.filter_insert]
  split
  · exact Finset.card_insert_le _ _
  · omega

private theorem deg_insert_of_notMem {e : Sym2 V} (A : Finset (Sym2 V)) {z : V} (hz : z ∉ e) :
    deg (insert e A) z = deg A z := by simp [deg, Finset.filter_insert, hz]

/-- All vertices of a path edge occur on the path. -/
theorem mem_list_of_mem_pathEdge {l : List V} {e : Sym2 V} {z : V} (he : e ∈ pathEdges l)
    (hz : z ∈ e) : z ∈ l := by
  cases l with
  | nil => simp [pathEdges] at he
  | cons a l =>
    induction l generalizing a with
    | nil => simp [pathEdges] at he
    | cons b t ih =>
      rcases Finset.mem_insert.mp he with rfl | he
      · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih b he)

/-- Conversely, a line of positive edge length has no isolated list entries. -/
theorem exists_pathEdge_of_mem {l : List V} {z : V} (hlen : 2 ≤ l.length) (hz : z ∈ l) :
    ∃ e ∈ pathEdges l, z ∈ e := by
  cases l with
  | nil => simp at hz
  | cons a t =>
    induction t generalizing a with
    | nil => simp at hlen
    | cons b t ih =>
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨s(z,b), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
      by_cases hzb : z = b
      · subst b; exact ⟨s(a,z), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
      cases t with
      | nil => simp_all
      | cons c t =>
        obtain ⟨e, he, hz⟩ := ih (a := b) (by simp) hz
        exact ⟨e, Finset.mem_insert_of_mem he, hz⟩

theorem deg_path_of_notMem {l : List V} {z : V} (hz : z ∉ l) : deg (pathEdges l) z = 0 := by
  apply Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  exact fun _ he hz' ↦ hz (mem_list_of_mem_pathEdge he hz')

/-- A simple path contributes at most one at its head and at most two anywhere. -/
theorem deg_path_cons (a : V) (l : List V) (hn : (a :: l).Nodup) :
    deg (pathEdges (a :: l)) a ≤ 1 ∧ ∀ z, deg (pathEdges (a :: l)) z ≤ 2 := by
  induction l generalizing a with
  | nil => simp [pathEdges, deg]
  | cons b t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hb, hall⟩ := ih b ht
    have hhead : deg (insert s(a,b) (pathEdges (b :: t))) a ≤ 1 := by
      simpa only [deg_path_of_notMem ha, Nat.zero_add] using deg_insert_le s(a,b) (pathEdges (b :: t)) a
    refine ⟨hhead, ?_⟩
    intro z
    rcases eq_or_ne z a with rfl | hza
    · exact hhead.trans (by decide)
    rcases eq_or_ne z b with rfl | hzb
    · exact (deg_insert_le _ _ _).trans (Nat.succ_le_succ hb)
    · change deg (insert _ _) _ ≤ _
      rw [deg_insert_of_notMem _ (fun h ↦ (Sym2.mem_iff.mp h).elim hza hzb)]
      exact hall z

theorem deg_line_end {x y : V} {i : List V} (hn : (line x y i).Nodup) :
    deg (pathEdges (line x y i)) y ≤ 1 := by
  induction i generalizing x with
  | nil =>
    change deg (insert s(x,y) ∅) y ≤ 1
    simpa [deg] using deg_insert_le s(x,y) ∅ y
  | cons b t ih =>
    have ht := (List.nodup_cons.mp hn).2
    have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hn).1 (by simp [h])
    have hby : b ≠ y := fun h ↦ (List.nodup_cons.mp ht).1 (by simp [h])
    change deg (insert s(x,b) (pathEdges (line b y t))) y ≤ 1
    rw [deg_insert_of_notMem _ (fun h ↦ (Sym2.mem_iff.mp h).elim hxy.symm hby.symm)]
    exact ih ht

theorem card_line_le (x y : V) (i : List V) : (pathEdges (line x y i)).card ≤ i.length + 1 := by
  induction i generalizing x with
  | nil => simp [line, pathEdges]
  | cons b t ih => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih b))

private theorem cover_line_from {x y : V} {i : List V} {B : Finset V}
    (hx : x ∈ B) (hi : ∀ z ∈ i, z ∈ B) : cover (pathEdges (line x y i)) B := by
  intro e he
  induction i generalizing x with
  | nil =>
    have : e = s(x,y) := by simpa [line, pathEdges] using he
    exact ⟨x, hx, this ▸ Sym2.mem_mk_left _ _⟩
  | cons b t ih =>
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨x, hx, Sym2.mem_mk_left _ _⟩
    · exact ih (hi b (by simp)) (fun z hz ↦ hi z (List.mem_cons_of_mem _ hz)) he

/-- With a nonempty reservoir interior, *every* connector edge hits the reservoir. -/
theorem cover_connector {x y : V} {i : List V} {B : Finset V} (hne : i ≠ [])
    (hi : ∀ z ∈ i, z ∈ B) : cover (pathEdges (line x y i)) B := by
  cases i with
  | nil => contradiction
  | cons b t =>
    intro e he
    have hb := hi b (by simp)
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨b, hb, Sym2.mem_mk_right _ _⟩
    · exact cover_line_from hb (fun z hz ↦ hi z (List.mem_cons_of_mem _ hz)) e he

/-- Join two paths with just one copy of their common vertex. -/
theorem pathEdges_join (p : List V) (y : V) (t : List V) :
    pathEdges (p ++ (y :: t)) = pathEdges (p ++ [y]) ∪ pathEdges (y :: t) := by
  induction p with
  | nil => simp [pathEdges]
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdges]
    | cons b p =>
      change insert s(a,b) (pathEdges ((b::p) ++ (y::t))) = insert s(a,b) _ ∪ _
      rw [ih, Finset.insert_union]; rfl

/-- Walk along the guest line, then along the reverse-oriented connector. -/
theorem good_join {x y : V} {j i : List V} (hg : (line x y j).Nodup)
    (hc : (line y x i).Nodup) (hne : i ≠ [])
    (hd : ∀ z ∈ line x y j, z ∉ i) :
    Good (pathEdges (line x y j) ∪ pathEdges (line y x i)) := by
  right
  refine ⟨line x y j ++ i, List.nodup_append.mpr ⟨hg, (List.nodup_cons.mp hc).2.of_append_left,
    fun a ha b hb h ↦ hd a ha (h ▸ hb)⟩, ?_, ?_⟩
  · have hi : 0 < i.length := List.length_pos_iff.mpr hne
    simp [line]; omega
  · simpa [cycEdges, line, List.append_assoc] using (pathEdges_join (x :: j) y (i ++ [x])).symm

end EG.CFS.ClosureProof
