import Submission.CCLabel

/-! A single colored return. Only interiors must be cool; all choices exclude
used neighbors of the root as well as used neighbors of the current vertex. -/
namespace EG.CC
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G U : SimpleGraph V}

/-- The complete cross-color graph, used just as a symmetric edge predicate. -/
def cross (c : V → Fin 3) := (⊤ : SimpleGraph (Fin 3)).comap c

structure Colored (c : V → Fin 3) {x y : V} (p : G.Walk x y) : Prop where
  interior : ∀ z ∈ p.support, z ≠ x → z ≠ y → c z ≠ c x
  edges : ∀ e ∈ p.edges, e ∈ (cross c).edgeSet

/-- Descend by first-entry rank and finally erase loops. The erasure preserves
both sorts of color restrictions, the length bound, and edge freshness. -/
theorem find_join {t : ℝ} {L m : ℕ} {R : Layers G t L} {c : V → Fin 3}
    (rich : Rich G R c m) (B : Finset V) {x y : V} (hxy : c x = c y)
    (room : ∀ v, (B ∪ U.neighborFinset y ∪ U.neighborFinset v).card < m) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length ≤ L+2 ∧ Colored c q ∧
      (∀ e ∈ q.edges, e ∉ U.edgeSet) ∧ (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∉ B) := by
  classical
  let ok (z : V) := c z ≠ c y ∧ z ∉ B ∧ ¬ U.Adj y z
  let legal (e : Sym2 V) := e ∉ U.edgeSet ∧ e ∈ (cross c).edgeSet
  have pick (v : V) (T : Finset V) (a : Fin 3) (ha : a ≠ c y) (hav : a ≠ c v)
      (many : m ≤ (T.filter (fun z => c z = a)).card) :
      ∃ z ∈ T, ok z ∧ legal s(v,z) := by
    obtain ⟨z,hz,hban⟩ := exists_mem_notMem_of_card_lt_card ((room v).trans_le many)
    obtain ⟨hT,hc⟩ := mem_filter.mp hz
    simp only [mem_union, mem_neighborFinset, not_or] at hban
    exact ⟨z,hT,⟨hc ▸ ha,hban.1.1,hban.1.2⟩,⟨hban.2,(hc ▸ hav).symm⟩⟩
  have tail (n : ℕ) : ∀ v, R.rank y v = n → ok v → ∃ p : G.Walk v y,
      p.length ≤ n+1 ∧ (∀ z ∈ p.support, z = y ∨ ok z) ∧ ∀ e ∈ p.edges, legal e := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hn hv
      by_cases hzero : R.rank y v = 0
      · let h := R.last y v hzero
        refine ⟨h.toWalk,by simp, ?_, ?_⟩
        · intro z hz
          simp only [Adj.toWalk,Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact Or.inr hv
          · exact Or.inl rfl
        · intro e he
          rw [Adj.edges_toWalk,List.mem_singleton] at he
          exact he ▸ (show legal s(v,y) from ⟨fun h => hv.2.2 (Adj.symm h),hv.1⟩)
      · obtain ⟨a,hay,hav⟩ := Fin.exists_ne_and_ne_of_two_lt (c y) (c v) (by decide)
        obtain ⟨w,hw,okw,legh⟩ := pick v (R.pred y v) a hay hav (rich.pred y v a)
        obtain ⟨adj,hlt⟩ := R.down y v hzero w hw
        obtain ⟨p,hp,hs,he⟩ := ih _ (hn ▸ hlt) w rfl okw
        refine ⟨.cons adj p, by rw [Walk.length_cons]; omega, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | h
          · exact Or.inr hv
          · exact hs z h
        · intro e hh
          rcases List.mem_cons.mp hh with rfl | h
          · exact legh
          · exact he e h
  obtain ⟨a,hay,hax⟩ := Fin.exists_ne_and_ne_of_two_lt (c y) (c x) (by decide)
  obtain ⟨w,hw,okw,legh⟩ := pick x (G.neighborFinset x) a hay hax (rich.start x a)
  obtain ⟨p,hp,hs,he⟩ := tail _ w rfl okw
  let r := Walk.cons ((G.mem_neighborFinset x w).mp hw) p
  have good (z : V) (hz : z ∈ r.bypass.support) (hx : z ≠ x) (hy : z ≠ y) : ok z :=
    (hs z ((List.mem_cons.mp (r.support_bypass_subset_support hz)).resolve_left hx)).resolve_left hy
  have edges (e : Sym2 V) (hh : e ∈ r.bypass.edges) : legal e := by
    rcases List.mem_cons.mp (r.edges_bypass_subset_edges hh) with rfl | h
    · exact legh
    · exact he e h
  refine ⟨r.bypass,r.bypass_isPath,r.length_bypass_le_length.trans ?_,
    ⟨fun z hz hx hy => hxy ▸ (good z hz hx hy).1,fun e hh => (edges e hh).2⟩,
    fun e hh => (edges e hh).1, fun z hz hx hy => (good z hz hx hy).2.1⟩
  change p.length+1 ≤ L+2
  have := R.bounded y w
  omega

end
end EG.CC
