import Submission.ThinPacking

/-!
# Removing long cycles

Delete longest cycles until all cycle lengths are at most `d`. Each deletion
pays for its one block out of at least `d` edges, never charged again.
-/

open SimpleGraph

universe u
namespace Weighted184.Thinning
variable {V : Type u} {G : SimpleGraph V}

private def Short (G : SimpleGraph V) (d : ℝ) : Prop :=
  ∀ {r} (p : G.Walk r r), p.IsCycle → (p.length : ℝ) ≤ d

open Classical in
private theorem take_longest [Fintype V] {d : ℝ} (h : ¬ Short G d) :
    ∃ (r : V) (p : G.Walk r r), p.IsCycle ∧ d < (p.length : ℝ) := by
  unfold Short at h
  push Not at h
  obtain ⟨r, p, hp, hlong⟩ := h
  let occurs := fun k => ∃ (r : V) (q : G.Walk r r), q.IsCycle ∧ q.length = k
  have hex : occurs p.length := ⟨r, p, hp, rfl⟩
  have hle := hp.isTrail.length_le_card_edgeFinset
  obtain ⟨r', q, hq, hlen⟩ := Nat.findGreatest_spec hle hex
  exact ⟨r', q, hq, hlong.trans_le (by exact_mod_cast (hlen ▸ Nat.le_findGreatest hle hex : p.length ≤ q.length))⟩

open Classical in
private theorem cycle_charge [Fintype V] {r} {p : G.Walk r r} (hp : p.IsCycle) :
    (rest G {p.toSubgraph.edgeSet}).edgeFinset.card + p.length = G.edgeFinset.card := by
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := fun _ he =>
    mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hlen : p.edges.toFinset.card = p.length :=
    (List.toFinset_card_of_nodup hp.edges_nodup).trans p.length_edges
  have heq : (rest G {p.toSubgraph.edgeSet}).edgeFinset = G.edgeFinset \ p.edges.toFinset := by
    ext e
    rw [mem_edgeFinset, Finset.mem_sdiff, mem_edgeFinset, List.mem_toFinset,
      rest, edgeSet_deleteEdges, Set.mem_sdiff]
    simp [used, Walk.edgeSet_toSubgraph]
  rw [heq, ← hlen]
  exact Finset.card_sdiff_add_card_eq_card hsub

open Classical in
private theorem strip_long [Fintype V] {d : ℝ} (hd : 0 < d) (G : SimpleGraph V) :
    ∃ P : Blocks V, Packing G P ∧ (P.card : ℝ)*d ≤ G.edgeFinset.card ∧ Short (rest G P) d := by
  induction G using (measure (fun H : SimpleGraph V => H.edgeFinset.card)).wf.induction with
  | h G ih =>
    by_cases h : Short G d
    · exact ⟨∅, by simp [Packing], by simp, by rwa [rest_empty]⟩
    obtain ⟨r, p, hp, hlong⟩ := take_longest h
    let P : Blocks V := {p.toSubgraph.edgeSet}
    have hP : Packing G P := by
      have ha : Atom G p.toSubgraph.edgeSet := ⟨_, Or.inl ⟨r, p, hp, rfl⟩, rfl⟩
      exact ⟨by simpa [P] using ha, by simp [P]⟩
    have hcount : (rest G P).edgeFinset.card + p.length = G.edgeFinset.card := cycle_charge hp
    have hpos : 0 < p.length := by exact_mod_cast hd.trans hlong
    obtain ⟨Q, hQ, hc, hshort⟩ := ih (rest G P) (show (rest G P).edgeFinset.card < G.edgeFinset.card by omega)
    refine ⟨P ∪ Q, append_packing hP hQ, ?_, by rwa [rest_union]⟩
    have hcard : ((P ∪ Q).card : ℝ) ≤ 1 + Q.card := by
      exact_mod_cast (show (P ∪ Q).card ≤ 1 + Q.card by simpa [P] using Finset.card_union_le P Q)
    have hcount' : ((rest G P).edgeFinset.card : ℝ) + p.length = G.edgeFinset.card := by exact_mod_cast hcount
    linarith [mul_le_mul_of_nonneg_right hcard hd.le]

open Classical in
/-- For `m ≤ d n`, at most `n` cycles suffice to make the graph light for
constant Pósa weights `1/(3d)`. The slack even allows counting the repeated root. -/
theorem make_light [Fintype V] (G : SimpleGraph V) {d : ℝ} (hd : 1 ≤ d)
    (hm : (G.edgeFinset.card : ℝ) ≤ d * Fintype.card V) :
    ∃ P : Blocks V, Packing G P ∧ P.card ≤ Fintype.card V ∧
      Light (rest G P) (fun _ => 1/(3*d)) := by
  have hd' : 0 < d := by linarith
  obtain ⟨P, hP, hc, hs⟩ := strip_long hd' G
  have hle := hc.trans hm
  rw [mul_comm d] at hle
  refine ⟨P, hP, by exact_mod_cast (le_of_mul_le_mul_right hle hd'), ?_⟩
  intro r p hp
  have hsize : (p.support.toFinset.card : ℝ) ≤ (p.length : ℝ) + 1 := by
    exact_mod_cast (p.support.toFinset_card_le.trans_eq p.length_support)
  have hlen := hs p hp
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

end Weighted184.Thinning
