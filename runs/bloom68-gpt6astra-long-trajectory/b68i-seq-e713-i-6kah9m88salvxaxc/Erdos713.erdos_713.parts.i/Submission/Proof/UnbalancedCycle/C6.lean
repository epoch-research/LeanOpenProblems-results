import Submission.Proof.UnbalancedCycle.Growth

/-! Genuine six-cycle closing and the degree-six layer-core obstruction.
The copies below are ordinary globally injective `SimpleGraph.Copy` objects. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype
namespace UnbalancedCycle
universe u
variable {V : Type u}

/-- Two internally disjoint simple paths of total length six form C6. -/
theorem copy6_of_paths {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (q : G.Walk y x) (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.tail.Disjoint q.support.tail) (hlen : p.length + q.length = 6) :
    Nonempty (Copy (cycleGraph 6) G) := by
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 6)).mpr
  refine ⟨x, p.append q, hp.isCycle_append hq hd (by omega), ?_⟩
  simpa using hlen

variable {G : SimpleGraph V}

lemma close_four_c6 {x y a : V} (d : V → ℕ) (i : ℕ)
    (p : G.Walk x y) (hp : p.IsPath) (hlen : p.length = 4)
    (hx : d x = i) (hy : d y = i) (ha : d a < i)
    (hlevel : ∀ v ∈ p.support, i ≤ d v)
    (hxa : G.Adj x a) (hya : G.Adj y a) :
    Nonempty (Copy (cycleGraph 6) G) := by
  have hxy : x ≠ y := path_end_ne hp (by omega)
  let q : G.Walk y x := .cons hya (.cons hxa.symm .nil)
  have hq : q.IsPath := by
    simp only [Walk.isPath_def, q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_false_eq_true]
    grind (splits := 40)
  apply copy6_of_paths p q hp hq
  · apply tails_disjoint_of_levels d i p q hp hlevel
    intro v hv
    simp only [q, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inr ha
    · exact Or.inl rfl
  · simp [q, hlen]

lemma close_two_c6 {x y a b c : V} (d : V → ℕ) (i : ℕ)
    (p : G.Walk x y) (hp : p.IsPath) (hlen : p.length = 2)
    (hx : d x = i) (hy : d y = i) (ha : d a + 1 = i) (hb : d b + 1 = i)
    (hc : d c + 2 = i) (hab : a ≠ b)
    (hlevel : ∀ v ∈ p.support, i ≤ d v)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Nonempty (Copy (cycleGraph 6) G) := by
  have hxy : x ≠ y := path_end_ne hp (by omega)
  let q : G.Walk y x := .cons hyb (.cons hbc (.cons hac.symm (.cons hxa.symm .nil)))
  have hq : q.IsPath := by
    simp only [Walk.isPath_def, q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_false_eq_true]
    grind (splits := 40)
  apply copy6_of_paths p q hp hq
  · apply tails_disjoint_of_levels d i p q hp hlevel
    intro v hv
    simp only [q, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  · simp [q, hlen]

namespace RootedLevels
variable {H : SimpleGraph V} (R : RootedLevels G) {i : ℕ}

lemma copy6_of_four_parent_eq (hHG : H ≤ G) (hl : Layered H R.depth i)
    {x y : V} (p : H.Walk x y) (hp : p.IsPath) (hlen : p.length = 4)
    (hx : R.depth x = i) (hy : R.depth y = i) (hi : 0 < i)
    (heq : R.parent x = R.parent y) : Nonempty (Copy (cycleGraph 6) G) := by
  obtain ⟨hxa, ha⟩ := R.down x (by omega)
  obtain ⟨hya, _⟩ := R.down y (by omega)
  apply close_four_c6 R.depth i (p.mapLe hHG) (hp.mapLe hHG) (by simpa using hlen)
    hx hy (by omega) ?_ hxa (by simpa only [heq] using hya)
  simpa only [Walk.support_mapLe_eq_support] using hl.support_lower p hx.ge

/-- At level two, different parents of a two-step connection would close a
simple length-two path by four parent edges. All six vertices are distinct. -/
lemma parent_eq_of_two_c6 (hHG : H ≤ G) (hl : Layered H R.depth 2)
    (hfree : (cycleGraph 6).Free G) {x z y : V}
    (hx : R.depth x = 2) (hxz : H.Adj x z) (hzy : H.Adj z y) :
    R.parent x = R.parent y := by
  classical
  by_cases hxy : x = y
  · simp [hxy]
  have hy : R.depth y = 2 := hl.step_upper (hl.step_lower hx hxz) hzy
  by_contra hne
  obtain ⟨hxa, ha⟩ := R.down x (by omega)
  obtain ⟨hyb, hb⟩ := R.down y (by omega)
  obtain ⟨hac, _⟩ := R.down (R.parent x) (by omega)
  obtain ⟨hbc, _⟩ := R.down (R.parent y) (by omega)
  rw [R.grandparent_at_two hx] at hac
  rw [R.grandparent_at_two hy] at hbc
  let p : H.Walk x y := .cons hxz (.cons hzy .nil)
  have hp : p.IsPath := by simp [p, Walk.isPath_def, hxz.ne, hxy, hzy.ne]
  apply hfree
  apply close_two_c6 R.depth 2 (p.mapLe hHG) (hp.mapLe hHG) (by simp [p])
    hx hy (by omega) (by omega) (by simp [R.root_depth]) hne ?_ hxa hyb hac hbc
  simpa only [Walk.support_mapLe_eq_support] using hl.support_lower p hx.ge

end RootedLevels

noncomputable section
open scoped Classical
variable [Fintype V]

lemma layer6_core_no_lower_vertex {H : SimpleGraph V} (R : RootedLevels G)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2) (hHG : H ≤ G) (hl : Layered H R.depth i)
    (hc : CoreDegree H 6) (hfree : (cycleGraph 6).Free G)
    {x : V} (hx : R.depth x = i) (hdx : 0 < H.degree x) : False := by
  obtain ⟨y, p, hp, hlen, _⟩ := exists_path_avoiding H hc ∅ 4 (by simp) x hdx (by simp)
  have hy : R.depth y = i := hl.even_walk_level p hx (show p.length = 2 * 2 from hlen)
  suffices heq : R.parent x = R.parent y from
    hfree (R.copy6_of_four_parent_eq hHG hl p hp hlen hx hy hi heq)
  interval_cases i
  · exact (R.first x hx).trans (R.first y hy).symm
  · exact (hl.even_walk_invariant R.parent
      (fun _ _ _ ha hab hbc => R.parent_eq_of_two_c6 hHG hl hfree ha hab hbc)
      p hx (show p.length = 2 * 2 from hlen)).2

/-- No degree-six support core between levels 1--2 or 2--3 in a C6-free graph. -/
theorem layer6_core_eq_bot {H : SimpleGraph V} (R : RootedLevels G)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2) (hHG : H ≤ G) (hl : Layered H R.depth i)
    (hc : CoreDegree H 6) (hfree : (cycleGraph 6).Free G) : H = ⊥ := by
  apply le_bot_iff.mp
  intro x y hxy
  rcases hl hxy with ⟨hx, _⟩ | ⟨_, hy⟩
  · exact (layer6_core_no_lower_vertex R hi hi' hHG hl hc hfree hx
      ((H.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩)).elim
  · exact (layer6_core_no_lower_vertex R hi hi' hHG hl hc hfree hy
      ((H.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩)).elim

/-- Every removed layer edge is paid once, against the original layer support. -/
theorem layer6_edges_le_support {H : SimpleGraph V} (R : RootedLevels G)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2) (hHG : H ≤ G) (hl : Layered H R.depth i)
    (hfree : (cycleGraph 6).Free G) : H.edgeFinset.card ≤ 5 * H.support.toFinset.card := by
  let r := H.support.toFinset.card
  let K := Peeling.peelSteps 6 r H
  have hKH : K ≤ H := Peeling.peelSteps_le H 6 r
  have hc : CoreDegree K 6 := by
    have hn : ¬ Peeling.Low K 6 := Peeling.peelSteps_not_low H 6 r le_rfl
    intro v
    by_contra! h
    exact hn ⟨v, Nat.pos_of_ne_zero h.1, h.2⟩
  have hbot : K = ⊥ := layer6_core_eq_bot R hi hi' (hKH.trans hHG)
    (fun _ _ h => hl (hKH h)) hc hfree
  have hpaid := Peeling.peelSteps_loss H 6 r
  change H.edgeFinset.card ≤ K.edgeFinset.card + (6 - 1) * r at hpaid
  simp only [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hpaid ⊢
  rw [hbot] at hpaid
  simpa [r] using hpaid

lemma bfsLayer6_edges_le (G : SimpleGraph V) (r : V) (hfree : (cycleGraph 6).Free G)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2) :
    (bfsLayerGraph G r i).edgeFinset.card ≤
      5 * ((bfsLevel G r i).card + (bfsLevel G r (i + 1)).card) := by
  have hbound := layer6_edges_le_support (bfsParents G r) hi hi'
    (bfsLayerGraph_le G r i) (bfsLayerGraph_layered G r i) hfree
  have hsub : (bfsLayerGraph G r i).support.toFinset ⊆
      bfsLevel G r i ∪ bfsLevel G r (i + 1) := by
    intro v hv
    have h := SimpleGraph.isBipartiteWith_support_subset (bfsLayerGraph_bipartite G r i)
    simpa only [Set.mem_toFinset, mem_union, Set.mem_union, mem_coe] using h (Set.mem_toFinset.mp hv)
  exact hbound.trans (Nat.mul_le_mul_left 5 ((card_le_card hsub).trans (card_union_le _ _)))

lemma bfsLayer6_edges_le_all (G : SimpleGraph V) (r : V) (hfree : (cycleGraph 6).Free G)
    {i : ℕ} (hi : i ≤ 2) :
    (bfsLayerGraph G r i).edgeFinset.card ≤
      5 * ((bfsLevel G r i).card + (bfsLevel G r (i + 1)).card) := by
  by_cases hi0 : i = 0
  · subst i
    have := bfsLayer_zero_edges_le G r
    simp only [Nat.zero_add]
    omega
  · exact bfsLayer6_edges_le G r hfree (by omega) hi

end
end UnbalancedCycle
