import Submission.Pool

/-!
# Two bounded-load spokes per vertex into each reservoir

Process the vertices outside the first pool one at a time, assigning two
spokes to distinct nonsaturated destinations. For the second pool also
exclude the predecessors of the current vertex in the first assignment.
Thus a first-pool edge cannot be used in the opposite direction by the
second pool, even when its endpoints are in different pools.
-/

namespace Erdos184.Pool

open CutDense

variable {V I : Type*} [DecidableEq V]

/-- Number of spokes pointing to `w` from the given sources. -/
def spokeLoad (U : Finset V) (dest : V → Bool → V) (w : V) : ℕ :=
  ∑ v ∈ U, ((if dest v false = w then 1 else 0) + (if dest v true = w then 1 else 0))

/-- The sources of spokes pointing to `w`. -/
def predecessors (U : Finset V) (dest : V → Bool → V) (w : V) : Finset V :=
  U.filter (fun v ↦ dest v false = w ∨ dest v true = w)

@[simp] theorem mem_predecessors {U : Finset V} {dest : V → Bool → V} {v w : V} :
    v ∈ predecessors U dest w ↔ v ∈ U ∧ ∃ b, dest v b = w := by
  rw [predecessors, Finset.mem_filter, Bool.exists_bool]

theorem card_predecessors_le_load (U : Finset V) (dest : V → Bool → V) (w : V) :
    (predecessors U dest w).card ≤ spokeLoad U dest w := by
  rw [predecessors, Finset.card_filter, spokeLoad]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases h₀ : dest v false = w <;> by_cases h₁ : dest v true = w <;> simp [h₀, h₁]

/-- The number of full destinations is at most `2*|U|/cap`, in product form. -/
theorem mul_card_full_le (U A : Finset V) (dest : V → Bool → V) (cap : ℕ) :
    cap * (A.filter (fun w ↦ cap ≤ spokeLoad U dest w)).card ≤ 2 * U.card := by
  let F := A.filter (fun w ↦ cap ≤ spokeLoad U dest w)
  calc
    _ = ∑ _w ∈ F, cap := by simp [F, mul_comm]
    _ ≤ ∑ w ∈ F, spokeLoad U dest w := Finset.sum_le_sum fun _ hw ↦ (Finset.mem_filter.mp hw).2
    _ = ∑ v ∈ U, ∑ w ∈ F, ((if dest v false = w then 1 else 0) +
        (if dest v true = w then 1 else 0)) := Finset.sum_comm
    _ ≤ ∑ _v ∈ U, 2 := by
      apply Finset.sum_le_sum
      intro v _
      have h (b : Bool) : (∑ w ∈ F, if dest v b = w then 1 else 0) ≤ 1 := by
        rw [← Finset.card_filter]
        apply Finset.card_le_one.mpr
        intro a ha b' hb
        exact (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (h false) (h true)
    _ = _ := by simp [mul_comm]

/-- Assign two distinct destinations from each list, with incoming load at
most `cap`. It suffices that every list has two more entries than the upper
bound `full` for the number of saturated destinations. -/
theorem exists_spoke_assignment (U : Finset V) (L : V → Finset V) {cap full : ℕ}
    (hcapacity : 2 * U.card < cap * (full + 1))
    (hlists : ∀ v ∈ U, full + 2 ≤ (L v).card) :
    ∃ dest : V → Bool → V, (∀ v ∈ U, ∀ b, dest v b ∈ L v) ∧
      (∀ v ∈ U, dest v false ≠ dest v true) ∧ ∀ w, spokeLoad U dest w ≤ cap := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun v _ ↦ v, by simp [spokeLoad]⟩
  | @insert v U hv ih =>
    have hUcard := Finset.card_le_card (Finset.subset_insert v U)
    have hUcap := (Nat.mul_le_mul_left 2 hUcard).trans_lt hcapacity
    obtain ⟨dest, hdest, hdist, hload⟩ := ih hUcap (fun w hw ↦ hlists w (Finset.mem_insert_of_mem hw))
    let F := (L v).filter (fun w ↦ cap ≤ spokeLoad U dest w)
    have hF : F.card ≤ full := by
      by_contra! hF
      exact (not_le_of_gt hUcap) ((Nat.mul_le_mul_left cap (Nat.succ_le_of_lt hF)).trans
        (mul_card_full_le U (L v) dest cap))
    have hsize : 1 < ((L v) \ F).card := by
      have hmin := hlists v (Finset.mem_insert_self _ _)
      have hbound := Finset.card_le_card_sdiff_add_card (s := L v) (t := F)
      omega
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp hsize
    let dest' (w : V) (b : Bool) : V := if w = v then cond b c a else dest w b
    have hnew (w : V) :
        spokeLoad (insert v U) dest' w =
          ((if a = w then 1 else 0) + (if c = w then 1 else 0)) + spokeLoad U dest w := by
      rw [spokeLoad, Finset.sum_insert hv]
      congr 1
      · simp [dest']
      · exact Finset.sum_congr rfl fun z hz ↦ by
          simp only [dest', if_neg (ne_of_mem_of_not_mem hz hv)]
    have ha' : a ∈ L v := (Finset.mem_sdiff.mp ha).1
    have hc' : c ∈ L v := (Finset.mem_sdiff.mp hc).1
    have hnotfull {w : V} (hw : w ∈ L v \ F) : spokeLoad U dest w < cap := by
      obtain ⟨hwL, hwF⟩ := Finset.mem_sdiff.mp hw
      exact lt_of_not_ge (fun h ↦ hwF (Finset.mem_filter.mpr ⟨hwL, h⟩))
    refine ⟨dest', ?_, ?_, ?_⟩
    · intro w hw b
      rcases Finset.mem_insert.mp hw with rfl | hwU
      · cases b
        · simpa [dest'] using ha'
        · simpa [dest'] using hc'
      · simpa only [dest', if_neg (ne_of_mem_of_not_mem hwU hv)] using hdest w hwU b
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwU
      · simpa [dest'] using hac
      · simpa only [dest', if_neg (ne_of_mem_of_not_mem hwU hv)] using hdist w hwU
    · intro w
      rw [hnew]
      by_cases hwa : a = w
      · subst w
        have h : 1 + spokeLoad U dest a ≤ cap := by have := hnotfull ha; omega
        simpa [Ne.symm hac] using h
      · by_cases hwc : c = w
        · subst w
          have h : 1 + spokeLoad U dest c ≤ cap := by have := hnotfull hc; omega
          simpa [hac] using h
        · simpa [hwa, hwc] using hload w

/-- The unordered edges of an assignment. -/
noncomputable def spokeEdges (U : Finset V) (dest : V → Bool → V) : Finset (Sym2 V) :=
  open scoped Classical in (U ×ˢ (Finset.univ : Finset Bool)).image (fun p ↦ s(p.1, dest p.1 p.2))

@[simp] theorem mem_spokeEdges {U : Finset V} {dest : V → Bool → V} {e : Sym2 V} :
    e ∈ spokeEdges U dest ↔ ∃ v ∈ U, ∃ b, s(v, dest v b) = e := by
  classical
  simp only [spokeEdges, Finset.mem_image, Prod.exists, Finset.mem_product, Finset.mem_univ, and_true]
  exact ⟨fun ⟨v, b, hv, he⟩ ↦ ⟨v, hv, b, he⟩, fun ⟨v, hv, b, he⟩ ↦ ⟨v, b, hv, he⟩⟩

/-- The spanning graph formed by a spoke assignment. -/
noncomputable def spokeGraph (U : Finset V) (dest : V → Bool → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (spokeEdges U dest)

/-- Each vertex outside `W` has two spokes into its own core in `W`, with
incoming load at most `cap`. -/
structure IsSpokes (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (W : Finset V) (dest : V → Bool → V) (cap : ℕ) : Prop where
  in_core : ∀ v ∈ s \ W, ∀ b, dest v b ∈ core W cluster (cluster v)
  adj : ∀ v ∈ s \ W, ∀ b, G.Adj v (dest v b)
  distinct : ∀ v ∈ s \ W, dest v false ≠ dest v true
  load : ∀ w, spokeLoad (s \ W) dest w ≤ cap

namespace IsSpokes

variable {G : SimpleGraph V} {s W : Finset V} {cluster : V → I} {dest : V → Bool → V} {cap : ℕ}

/-- An unordered spoke edge determines both its source and its slot. -/
theorem edge_inj (h : IsSpokes G s cluster W dest cap) {v w : V}
    (hv : v ∈ s \ W) (hw : w ∈ s \ W) {a b : Bool} (he : s(v, dest v a) = s(w, dest w b)) :
    v = w ∧ a = b := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, hd⟩ | ⟨hs, _⟩
  · refine ⟨rfl, ?_⟩
    cases a <;> cases b
    · rfl
    · exact (h.distinct v hv hd).elim
    · exact (h.distinct v hv hd.symm).elim
    · rfl
  · exact ((Finset.mem_sdiff.mp hv).2 (hs ▸ (mem_core.mp (h.in_core w hw b)).1)).elim

/-- All the spoke edges belong to the original graph. -/
theorem edges_subset (h : IsSpokes G s cluster W dest cap) :
    (spokeEdges (s \ W) dest : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨v, hv, b, rfl⟩ := mem_spokeEdges.mp (Finset.mem_coe.mp he)
  exact h.adj v hv b

theorem graph_le (h : IsSpokes G s cluster W dest cap) : spokeGraph (s \ W) dest ≤ G := by
  intro v w hvw
  exact h.edges_subset ((SimpleGraph.fromEdgeSet_adj _).mp hvw).1

/-- The graph of a certified spoke assignment has exactly the listed edges. -/
theorem edgeSet_graph (h : IsSpokes G s cluster W dest cap) :
    (spokeGraph (s \ W) dest).edgeSet = (spokeEdges (s \ W) dest : Set (Sym2 V)) := by
  rw [spokeGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he hd ↦
    G.not_isDiag_of_mem_edgeSet (h.edges_subset he) hd)

/-- In the spoke graph every edge crosses the cut of its own pool. -/
theorem adj_graph_iff (h : IsSpokes G s cluster W dest cap) {x y : V} :
    (spokeGraph (s \ W) dest).Adj x y ↔
      (x ∈ s \ W ∧ ∃ b, dest x b = y) ∨ (y ∈ s \ W ∧ ∃ b, dest y b = x) := by
  rw [← SimpleGraph.mem_edgeSet, h.edgeSet_graph, Finset.mem_coe, mem_spokeEdges]
  constructor
  · rintro ⟨v, hv, b, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · exact Or.inl ⟨hv, b, hb⟩
    · exact Or.inr ⟨hv, b, hb⟩
  · rintro (⟨hx, b, rfl⟩ | ⟨hy, b, rfl⟩)
    · exact ⟨x, hx, b, rfl⟩
    · exact ⟨y, hy, b, Sym2.eq_swap⟩

/-- Each specified spoke is present in the corresponding graph. -/
theorem spoke_adj (h : IsSpokes G s cluster W dest cap) {x : V} (hx : x ∈ s \ W) (b : Bool) :
    (spokeGraph (s \ W) dest).Adj x (dest x b) :=
  h.adj_graph_iff.mpr (Or.inl ⟨hx, b, rfl⟩)

/-- The spoke assignment only uses edges within a cluster. -/
theorem cluster_eq_of_adj (h : IsSpokes G s cluster W dest cap) {x y : V}
    (hxy : (spokeGraph (s \ W) dest).Adj x y) : cluster x = cluster y := by
  rcases h.adj_graph_iff.mp hxy with ⟨hx, b, rfl⟩ | ⟨hy, b, rfl⟩
  · exact (mem_core.mp (h.in_core x hx b)).2.symm
  · exact (mem_core.mp (h.in_core y hy b)).2

/-- Neither reservoir's spoke graph uses an edge internal to either pool. -/
theorem not_adj_internal (h : IsSpokes G s cluster W dest cap) {A : Finset V} {x y : V}
    (hA : A ⊆ W ∨ Disjoint A W) (hx : x ∈ A) (hy : y ∈ A) :
    ¬ (spokeGraph (s \ W) dest).Adj x y := by
  rintro hxy
  rcases h.adj_graph_iff.mp hxy with ⟨hx', b, rfl⟩ | ⟨hy', b, rfl⟩
  · rcases hA with hAW | hAW
    · exact (Finset.mem_sdiff.mp hx').2 (hAW hx)
    · exact Finset.disjoint_left.mp hAW hy (mem_core.mp (h.in_core x hx' b)).1
  · rcases hA with hAW | hAW
    · exact (Finset.mem_sdiff.mp hy').2 (hAW hy)
    · exact Finset.disjoint_left.mp hAW hx (mem_core.mp (h.in_core y hy' b)).1

/-- Edge-disjoint assignments give disjoint spanning subgraphs. -/
theorem disjoint_graph {W' : Finset V} {dest' : V → Bool → V} {cap' : ℕ}
    (h : IsSpokes G s cluster W dest cap) (h' : IsSpokes G s cluster W' dest' cap')
    (he : Disjoint (spokeEdges (s \ W) dest) (spokeEdges (s \ W') dest')) :
    Disjoint (spokeGraph (s \ W) dest) (spokeGraph (s \ W') dest') := by
  rw [← SimpleGraph.disjoint_edgeSet, h.edgeSet_graph, h'.edgeSet_graph]
  exact Finset.disjoint_coe.mpr he

/-- There are exactly two different edges for each source. -/
theorem card_spokeEdges (h : IsSpokes G s cluster W dest cap) :
    (spokeEdges (s \ W) dest).card = 2 * (s \ W).card := by
  classical
  unfold spokeEdges
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  intro a ha b hb he
  exact Prod.ext (h.edge_inj (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1 he).1
    (h.edge_inj (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1 he).2

/-- Deleting the spokes of one assignment costs at most `cap` incident edges
at a pool vertex and at most two at any vertex outside the pool. -/
theorem degreeIn_graph_le (h : IsSpokes G s cluster W dest cap) (t : Finset V) (w : V) :
    degreeIn (spokeGraph (s \ W) dest) t w ≤ if w ∈ W then cap else 2 := by
  rw [← card_neighbors]
  by_cases hw : w ∈ W
  · rw [if_pos hw]
    refine (Finset.card_le_card (t := predecessors (s \ W) dest w) ?_).trans
      ((card_predecessors_le_load _ _ _).trans (h.load w))
    intro z hz
    have he : s(w, z) ∈ (spokeGraph (s \ W) dest).edgeSet := (mem_neighbors.mp hz).2
    rw [h.edgeSet_graph, Finset.mem_coe] at he
    obtain ⟨v, hv, b, hvw⟩ := mem_spokeEdges.mp he
    rcases Sym2.eq_iff.mp hvw with ⟨rfl, _⟩ | ⟨rfl, hz'⟩
    · exact ((Finset.mem_sdiff.mp hv).2 hw).elim
    · exact mem_predecessors.mpr ⟨hv, b, hz'⟩
  · rw [if_neg hw]
    let D : Finset V := {dest w false, dest w true}
    refine (Finset.card_le_card (t := D) ?_).trans ((Finset.card_insert_le _ _).trans (by simp))
    intro z hz
    have he : s(w, z) ∈ (spokeGraph (s \ W) dest).edgeSet := (mem_neighbors.mp hz).2
    rw [h.edgeSet_graph, Finset.mem_coe] at he
    obtain ⟨v, hv, b, hvw⟩ := mem_spokeEdges.mp he
    rcases Sym2.eq_iff.mp hvw with ⟨rfl, hz'⟩ | ⟨_, hw'⟩
    · subst z
      cases b <;> simp [D]
    · exact (hw (hw' ▸ (mem_core.mp (h.in_core v hv b)).1)).elim

end IsSpokes

/-- Greedily assign spokes into the two pools, also avoiding opposite
orientations of first-pool edges when assigning the second pool. `full`
bounds the number of saturated destinations; at most `cap` opposite edges
need to be excluded at any source. -/
theorem exists_disjoint_spokes_of_full {G : SimpleGraph V} {s W₀ W₁ : Finset V} {cluster : V → I}
    (hdisj : Disjoint W₀ W₁) {r cap full : ℕ}
    (hcapacity : 2 * s.card < cap * (full + 1)) (hroom : full + cap + 2 ≤ r)
    (hl : ∀ v ∈ s, r ≤ degreeIn G (core W₀ cluster (cluster v)) v)
    (hr : ∀ v ∈ s, r ≤ degreeIn G (core W₁ cluster (cluster v)) v) :
    ∃ f g : V → Bool → V, IsSpokes G s cluster W₀ f cap ∧ IsSpokes G s cluster W₁ g cap ∧
      Disjoint (spokeEdges (s \ W₀) f) (spokeEdges (s \ W₁) g) := by
  let U₀ := s \ W₀
  let U₁ := s \ W₁
  let L₀ (v : V) := neighbors G (core W₀ cluster (cluster v)) v
  let L₁ (v : V) := neighbors G (core W₁ cluster (cluster v)) v
  have hUs (W : Finset V) : 2 * (s \ W).card < cap * (full + 1) :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.sdiff_subset)).trans_lt hcapacity
  have hlist₀ : ∀ v ∈ U₀, full + 2 ≤ (L₀ v).card := by
    intro v hv
    have h := hl v (Finset.mem_sdiff.mp hv).1
    change full + 2 ≤ (neighbors G (core W₀ cluster (cluster v)) v).card
    rw [card_neighbors]
    omega
  obtain ⟨f, hf, hfd, hfl⟩ := exists_spoke_assignment U₀ L₀ (hUs W₀) hlist₀
  let L' (v : V) := L₁ v \ predecessors U₀ f v
  have hlist₁ : ∀ v ∈ U₁, full + 2 ≤ (L' v).card := by
    intro v hv
    have h := hr v (Finset.mem_sdiff.mp hv).1
    have hL : r ≤ (L₁ v).card := by simpa [L₁] using h
    have hbad := (card_predecessors_le_load U₀ f v).trans (hfl v)
    have hu := Finset.card_le_card_sdiff_add_card (s := L₁ v) (t := predecessors U₀ f v)
    change (L₁ v).card ≤ (L' v).card + (predecessors U₀ f v).card at hu
    omega
  obtain ⟨g, hg, hgd, hgl⟩ := exists_spoke_assignment U₁ L' (hUs W₁) hlist₁
  have hf' : IsSpokes G s cluster W₀ f cap := ⟨fun v hv b ↦ (mem_neighbors.mp (hf v hv b)).1,
    fun v hv b ↦ (mem_neighbors.mp (hf v hv b)).2, hfd, hfl⟩
  have hg' : IsSpokes G s cluster W₁ g cap :=
    ⟨fun v hv b ↦ (mem_neighbors.mp (Finset.mem_sdiff.mp (hg v hv b)).1).1,
      fun v hv b ↦ (mem_neighbors.mp (Finset.mem_sdiff.mp (hg v hv b)).1).2, hgd, hgl⟩
  refine ⟨f, g, hf', hg', Finset.disjoint_left.mpr fun e he he' ↦ ?_⟩
  obtain ⟨v, hv, a, hve⟩ := mem_spokeEdges.mp he
  obtain ⟨w, hw, b, hwe⟩ := mem_spokeEdges.mp he'
  rcases Sym2.eq_iff.mp (hve.trans hwe.symm) with ⟨_, hdg⟩ | ⟨hdg, hdf⟩
  · have hfW : f v a ∈ W₀ := (mem_core.mp (hf'.in_core v hv a)).1
    have hgW : g w b ∈ W₁ := (mem_core.mp (hg'.in_core w hw b)).1
    exact (Finset.disjoint_left.mp hdisj hfW) (hdg ▸ hgW)
  · have hpred : v ∈ predecessors U₀ f w := mem_predecessors.mpr ⟨hv, a, hdf⟩
    exact (Finset.mem_sdiff.mp (hg w hw b)).2 (hdg ▸ hpred)

/-- A sufficient list size for selecting edge-disjoint spokes into both
pools is `⌊2*|s|/cap⌋ + cap + 2`. -/
theorem exists_disjoint_spokes {G : SimpleGraph V} {s W₀ W₁ : Finset V} {cluster : V → I}
    (hdisj : Disjoint W₀ W₁) {r cap : ℕ} (hcap : 0 < cap)
    (hroom : 2 * s.card / cap + cap + 2 ≤ r)
    (hl : ∀ v ∈ s, r ≤ degreeIn G (core W₀ cluster (cluster v)) v)
    (hr : ∀ v ∈ s, r ≤ degreeIn G (core W₁ cluster (cluster v)) v) :
    ∃ f g : V → Bool → V, IsSpokes G s cluster W₀ f cap ∧ IsSpokes G s cluster W₁ g cap ∧
      Disjoint (spokeEdges (s \ W₀) f) (spokeEdges (s \ W₁) g) :=
  exists_disjoint_spokes_of_full hdisj (Nat.lt_mul_div_succ _ hcap) hroom hl hr

/-- A prepared reservoir supplies the spoke lists without further graph
hypotheses. -/
theorem IsPrepared.exists_spokes {G : SimpleGraph V} {s W₀ W₁ : Finset V} {cluster : V → I}
    {K : Finset I} {heavy : I → I → Prop} {rank : V → V → ℕ} {p : ℝ} {m D r t cap : ℕ}
    (h : IsPrepared G s cluster K heavy W₀ W₁ rank p m D r t)
    (hcap : 0 < cap) (hroom : 2 * s.card / cap + cap + 2 ≤ r) :
    ∃ f g : V → Bool → V, IsSpokes G s cluster W₀ f cap ∧ IsSpokes G s cluster W₁ g cap ∧
      Disjoint (spokeEdges (s \ W₀) f) (spokeEdges (s \ W₁) g) :=
  exists_disjoint_spokes h.disjoint hcap hroom h.left_hits.neighbors h.right_hits.neighbors

end Erdos184.Pool
