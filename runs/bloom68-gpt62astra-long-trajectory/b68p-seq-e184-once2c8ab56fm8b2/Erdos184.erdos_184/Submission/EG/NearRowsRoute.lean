import Submission.EG.Rows

/-! Short return routes in the coarse graph. Its nonisolated vertices are labels
of reserve vertices, so even though the graph is on `ℕ`, a simple route is short. -/

namespace EG.NearRows

private theorem word_reachable (G : SimpleGraph ℕ) (f : ℕ → ℕ) (p : List ℕ)
    (hc : ∀ e ∈ edgesOf p, G.Reachable (f e.1) (f e.2)) :
    G.Reachable (f (p.headD 0)) (f (p.getLastD 0)) := by
  match p with
  | [] | [_] => exact .rfl
  | a :: b :: t =>
    have h := hc (edge a b) (Finset.mem_insert_self ..)
    have hab : G.Reachable (f a) (f b) := by
      rcases le_total a b with hle | hle
      · simpa only [edge, min_eq_left hle, max_eq_right hle] using h
      · simpa only [edge, min_eq_right hle, max_eq_left hle] using h.symm
    exact hab.trans (word_reachable G f (b :: t) fun e he => hc e (Finset.mem_insert_of_mem he))

private theorem adj_label_lt {f : ℕ → ℕ} {R : Finset ℕ} {E : Edges} {M L i j : ℕ}
    (hM : 0 < M) (hf : ∀ v ∈ R, f v < L) (hij : (coarse M f R E).Adj i j) : j < L := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le hM hij.2)
  obtain ⟨hin, heq⟩ := Finset.mem_filter.mp he
  obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hin
  have hm : max (f e.1) (f e.2) = max i j := congrArg Prod.snd heq
  exact (le_max_right i j).trans_lt (hm ▸ max_lt (hf _ hx) (hf _ hy))

private theorem support_lt {f : ℕ → ℕ} {R : Finset ℕ} {E : Edges} {M L i j : ℕ}
    (hM : 0 < M) (hf : ∀ v ∈ R, f v < L) (w : (coarse M f R E).Walk i j) (hi : i < L) :
    ∀ v ∈ w.support, v < L := by
  induction w with
  | nil => simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton, forall_eq] using hi
  | cons hij t ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | ht
    · exact hi
    · exact ih (adj_label_lt hM hf hij) _ ht

/-- The consecutive edges of the word witness connectivity. Return along a
simple route, whose distinct labels all lie in `range L`. -/
theorem short_return {f : ℕ → ℕ} {R : Finset ℕ} {E : Edges} {M L : ℕ} {p : List ℕ}
    (hM : 0 < M) (hf : ∀ v ∈ R, f v < L) (hstart : f (p.getLastD 0) < L)
    (hc : ∀ e ∈ edgesOf p, (coarse M f R E).Reachable (f e.1) (f e.2)) :
    ∃ w : (coarse M f R E).Walk (f (p.getLastD 0)) (f (p.headD 0)), w.length ≤ L := by
  obtain ⟨w, hw⟩ := (word_reachable _ _ _ hc).symm.exists_isPath
  have hsub : w.support.toFinset ⊆ Finset.range L := fun v hv =>
    Finset.mem_range.mpr (support_lt hM hf w hstart v (List.mem_toFinset.mp hv))
  have hlen := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hw.support_nodup, SimpleGraph.Walk.length_support,
    Finset.card_range] at hlen
  exact ⟨w, by omega⟩

end EG.NearRows
