import Submission.Layout

/-! Port loads for a single connector. A simple path has only one edge at
its start and only one at its end. If all of its interior vertices avoid
the ports, its *total* charge to the ports is at most two. -/

open SimpleGraph Finset
namespace EG.Capped
variable {V : Type*} {G : SimpleGraph V}

open Classical in
noncomputable def eligible (D : Finset V) (F : ES V) (B : ℕ) : Finset V :=
  D.filter fun x => load F x < B

lemma mem_eligible {D : Finset V} {F : ES V} {B : ℕ} {x : V} :
    x ∈ eligible D F B ↔ x ∈ D ∧ load F x < B := mem_filter

lemma load_mono {F F' : ES V} (h : F ⊆ F') (z : V) : load F z ≤ load F' z := by
  classical
  exact card_le_card (filter_subset_filter _ h)

lemma eligible_anti {D : Finset V} {F F' : ES V} {B : ℕ} (h : F ⊆ F') :
    eligible D F' B ⊆ eligible D F B := by
  intro z hz
  obtain ⟨hz, hb⟩ := mem_eligible.mp hz
  exact mem_eligible.mpr ⟨hz, (load_mono h z).trans_lt hb⟩

open Classical in
lemma load_union_le (F C : ES V) (z : V) : load (F ∪ C) z ≤ load F z + load C z := by
  unfold load
  rw [filter_union]
  exact card_union_le ..

open Classical in
private lemma load_start {x y : V} {q : G.Walk x y} (hq : q.IsPath) :
    load q.edges.toFinset x ≤ 1 := by
  have uniq {e : Sym2 V} (he : e ∈ q.edges.toFinset.filter (fun e => x ∈ e)) :
      e = s(x,q.snd) := by
    obtain ⟨he, hx⟩ := mem_filter.mp he
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx
    rw [hq.eq_snd_of_mem_edges (List.mem_toFinset.mp he)]
  exact card_le_one_iff.mpr fun he hf => (uniq he).trans (uniq hf).symm

open Classical in
lemma connector_budget {x y : V} {q : G.Walk x y} (hq : q.IsPath) {D : Finset V}
    {F : ES V} {B : ℕ} (hx : x ∈ eligible D F B) (hy : y ∈ eligible D F B) (hxy : x ≠ y)
    (hports : ∀ z ∈ q.support, z ∈ D → z = x ∨ z = y) (hcap : ∀ z ∈ D, load F z ≤ B) :
    (∀ z ∈ D, load (F ∪ q.edges.toFinset) z ≤ B) ∧ (∑ z ∈ D, load q.edges.toFinset z) ≤ 2 := by
  obtain ⟨hxD, hxB⟩ := mem_eligible.mp hx
  obtain ⟨hyD, hyB⟩ := mem_eligible.mp hy
  have hstart := load_start hq
  have hend : load q.edges.toFinset y ≤ 1 := by simpa [Walk.edges_reverse] using load_start hq.reverse
  have off {z : V} (hz : z ∈ D) (hzx : z ≠ x) (hzy : z ≠ y) : load q.edges.toFinset z = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he, hze⟩ := mem_filter.mp he
    exact (hports z (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) hze) hz).elim hzx hzy
  constructor
  · intro z hz
    apply (load_union_le ..).trans
    by_cases hzx : z = x
    · subst z; omega
    by_cases hzy : z = y
    · subst z; omega
    simpa [off hz hzx hzy] using hcap z hz
  · calc
      _ ≤ ∑ z ∈ D, ((if z = x then 1 else 0) + (if z = y then 1 else 0)) := by
        apply sum_le_sum
        intro z hz
        by_cases hzx : z = x
        · subst z; simpa [hxy] using hstart
        by_cases hzy : z = y
        · subst z; simpa [hxy.symm] using hend
        simp [off hz hzx hzy, hzx, hzy]
      _ = 2 := by rw [sum_add_distrib]; simp [hxD, hyD]

end EG.Capped
