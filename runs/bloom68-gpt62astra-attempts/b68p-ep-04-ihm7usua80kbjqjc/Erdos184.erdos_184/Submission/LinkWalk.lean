import Submission.LinkResidual

/-! Walk certificates for a single join, including the incidence charge at a terminal. -/

namespace EG.Linking
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}

/-- In addition to the output properties, each join is simple and has bounded length. -/
structure Route (G : SimpleGraph V) (T C : Finset V) (k : ℕ) (t u : V) where
  walk : G.Walk t u
  isPath : walk.IsPath
  insideCluster : ∀ v ∈ walk.support, v = t ∨ v = u ∨ v ∈ C
  notTT : ∀ e ∈ walk.edges, ∃ v ∈ e, v ∉ T
  length : walk.length ≤ k^60

namespace Route
variable {T C : Finset V} {k : ℕ} {t u : V}

open Classical in
noncomputable def edges (r : Route G T C k t u) := r.walk.edges.toFinset

theorem card_edges_le (r : Route G T C k t u) : r.edges.card ≤ k^60 := by
  classical
  exact r.walk.edges.toFinset_card_le.trans (r.walk.length_edges.le.trans r.length)

/-- Equal endpoints consume no edges. -/
def nil (t : V) : Route G T C k t t :=
  ⟨.nil, by simp, by simp, by simp, by simp⟩

open Classical in
private theorem inc_start_le_one {t u : V} {w : G.Walk t u} (hp : w.IsPath) :
    inc w.edges.toFinset t ≤ 1 := by
  classical
  have hsub : w.edges.toFinset.filter (fun e => t ∈ e) ⊆ {s(t, w.snd)} := by
    intro e he
    obtain ⟨he, ht⟩ := mem_filter.mp he
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp ht
    rw [mem_singleton, hp.eq_snd_of_mem_edges (List.mem_toFinset.mp he)]
  exact (card_le_card hsub).trans_eq (card_singleton _)

open Classical in
/-- A terminal is only charged at an endpoint, and then for at most one edge. -/
theorem terminal_charge (r : Route G T C k t u) (hCT : Disjoint C T) (v : V) (hv : v ∈ T) :
    inc r.edges v ≤ if t = v ∨ u = v then 1 else 0 := by
  classical
  by_cases h : t = v ∨ u = v
  · rw [if_pos h]
    rcases h with rfl | rfl
    · exact inc_start_le_one r.isPath
    · simpa only [edges, Walk.edges_reverse, List.toFinset_reverse] using inc_start_le_one r.isPath.reverse
  · rw [if_neg h]
    have hns : v ∉ r.walk.support := by
      intro hmem
      rcases r.insideCluster v hmem with ht | hu | hc
      · exact h (.inl ht.symm)
      · exact h (.inr hu.symm)
      · exact disjoint_left.mp hCT hc hv
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he, hve⟩ := mem_filter.mp he
    exact hns (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) hve)

/-- Add the port edges to the two ends of a simple residual path. The cluster
is disjoint from the terminals, so the result is still a simple path. -/
theorem join {p q : V} {F : Finset (Sym2 V)} (hCT : Disjoint C T) (ht : t ∈ T) (hu : u ∈ T)
    (hne : t ≠ u) (htp : G.Adj t p) (huq : G.Adj u q) (hpt : s(t, p) ∉ F) (hqu : s(u, q) ∉ F)
    {m : G.Walk p q} (hm : m.IsPath) (hc : Clear C F m) (hL : m.length + 2 ≤ k^60) :
    ∃ r : Route G T C k t u, Disjoint r.edges F := by
  classical
  let w := Walk.cons htp (m.concat huq.symm)
  have nT {v} (hv : v ∈ C) : v ∉ T := disjoint_left.mp hCT hv
  have ns {v} (hv : v ∈ T) : v ∉ m.support := fun h => nT (hc.stays v h) hv
  have hpath : w.IsPath := (hm.concat (ns hu) huq.symm).cons (by simp [ns ht, hne])
  have insideW (v : V) (hv : v ∈ w.support) : v = t ∨ v = u ∨ v ∈ C := by
    simp only [w, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hv
    rcases hv with hh | hh | hh
    · exact .inl hh
    · exact .inr (.inr (hc.stays v hh))
    · exact .inr (.inl hh)
  have classify {e} (he : e ∈ w.edges) : e = s(t,p) ∨ e ∈ m.edges ∨ e = s(q,u) := by
    simpa only [w, Walk.edges_cons, Walk.edges_concat, List.mem_cons, List.concat_eq_append,
      List.mem_append, List.not_mem_nil, or_false] using he
  have notTT (e) (he : e ∈ w.edges) : ∃ v ∈ e, v ∉ T := by
    rcases classify he with rfl | hm' | rfl
    · exact ⟨p, Sym2.mem_mk_right _ _, nT (hc.stays p m.start_mem_support)⟩
    · have h := Sym2.out_fst_mem e
      exact ⟨_, h, nT (hc.stays _ (Walk.mem_support_of_mem_edges hm' h))⟩
    · exact ⟨q, Sym2.mem_mk_left _ _, nT (hc.stays q m.end_mem_support)⟩
  have hlen : w.length ≤ k^60 := by simpa [w, Nat.add_assoc] using hL
  let r : Route G T C k t u := ⟨w, hpath, insideW, notTT, hlen⟩
  refine ⟨r, disjoint_left.mpr (fun {e} he => ?_)⟩
  rcases classify (List.mem_toFinset.mp he) with rfl | he' | rfl
  · exact hpt
  · exact hc.free _ he'
  · rwa [Sym2.eq_swap (a := q)]

end Route
end EG.Linking
