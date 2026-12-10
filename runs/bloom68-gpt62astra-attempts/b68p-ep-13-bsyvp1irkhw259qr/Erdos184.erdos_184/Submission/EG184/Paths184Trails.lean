import Submission.EG184.Paths184Exchange

/-!
# From single-edge exchanges to a linear path partition

Remove a longest trail in the prescribed edge set. In the residual, *both*
ends of that trail are isolated. Recursively construct the path system there,
then put the trail back using one extra empty path and successive exchanges.
The extra start and extra finish can each be charged to a fresh vertex.
-/

open SimpleGraph
namespace EG184Work.PathPartition

variable {V : Type*} {G : SimpleGraph V}

/-- Feed all edges of a trail to the path system, in their walking order.
The nodup hypothesis includes disjointness from the old system. -/
theorem insert_walk {u v : V} (p : G.Walk u v) (D : Multiset (Part G)) (M : Multiset V)
    (hs : starts D = u ::ₘ M) (hM : ∀ x, x ∈ M)
    (hn : ((p.edges : Multiset (Sym2 V)) + edges D).Nodup) :
    ∃ D' : Multiset (Part G), edges D' = (p.edges : Multiset (Sym2 V)) + edges D ∧
      starts D' = v ::ₘ M ∧ ends D' = ends D := by
  induction p generalizing D with
  | nil => exact ⟨D, by simp, hs, rfl⟩
  | @cons a b c h q ih =>
    rw [Walk.edges_cons, ← Multiset.cons_coe, Multiset.cons_add] at hn ⊢
    have hn' := Multiset.nodup_of_le (Multiset.cons_le_cons s(a,b)
      (Multiset.le_add_left (edges D) (q.edges : Multiset _))) hn
    obtain ⟨F, hE, hS, hF⟩ := insert_step h D M hs hM hn'
    have he : (q.edges : Multiset _) + edges F = s(a,b) ::ₘ ((q.edges : Multiset _) + edges D) := by
      rw [hE, Multiset.add_cons]
    obtain ⟨F', he', hs', hf'⟩ := ih F hS (he ▸ hn)
    exact ⟨F', he'.trans he, hs', hf'.trans hF⟩

private theorem trail_card {u v : V} {p : G.Walk u v} (h : p.IsTrail) :
    h.edgesFinset.card = p.length := p.length_edges

/-- In a nonempty finite edge set take a longest trail. Every available edge
at either end must belong to it (or we could extend by one). -/
private theorem saturated_trail (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    (hne : E.Nonempty) :
    ∃ (a b : V) (p : G.Walk a b) (hp : p.IsTrail), 0 < p.length ∧ hp.edgesFinset ⊆ E ∧
      (∀ x, s(a,x) ∈ E → s(a,x) ∈ hp.edgesFinset) ∧
      (∀ x, s(b,x) ∈ E → s(b,x) ∈ hp.edgesFinset) := by
  classical
  let P (k : ℕ) := ∃ (a b : V) (p : G.Walk a b) (hp : p.IsTrail),
    hp.edgesFinset ⊆ E ∧ p.length = k
  have h1 : P 1 := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | h a b =>
      have hab : G.Adj a b := hE he
      refine ⟨a, b, hab.toWalk, (Walk.IsPath.of_adj hab).isTrail, ?_, rfl⟩
      intro e he'
      change e ∈ hab.toWalk.edges at he'
      have : e = s(a,b) := by simpa [Adj.toWalk] using he'
      exact this ▸ he
  have hbnd := Finset.card_pos.mpr hne
  obtain ⟨a, b, p, hp, hsub, hlen⟩ := Nat.findGreatest_spec (P := P) hbnd h1
  have hpos : 0 < p.length := hlen ▸ Nat.le_findGreatest hbnd h1
  have hmax {u w : V} (q : G.Walk u w) (hq : q.IsTrail) (hsubq : hq.edgesFinset ⊆ E) :
      q.length ≤ p.length := by
    rw [hlen]
    exact Nat.le_findGreatest (trail_card hq ▸ Finset.card_le_card hsubq)
      (show P q.length from ⟨u, w, q, hq, hsubq, rfl⟩)
  have atStart {u w : V} (q : G.Walk u w) (hq : q.IsTrail) (hs : hq.edgesFinset ⊆ E)
      (hl : q.length = p.length) (x : V) (hx : s(u,x) ∈ E) : s(u,x) ∈ q.edges := by
    by_contra hnot
    have hux : G.Adj u x := hE hx
    have hx' := hq.cons hux.symm (Sym2.eq_swap (a := u) ▸ hnot)
    have hnew : hx'.edgesFinset ⊆ E := by
      intro e he
      change e ∈ s(x,u) :: q.edges at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Sym2.eq_swap ▸ hx
      · exact hs he
    have := hmax _ hx' hnew
    simp [hl] at this
  have hrev : (hp.reverse p).edgesFinset ⊆ E := by
    intro e he
    apply hsub
    change e ∈ p.reverse.edges at he
    change e ∈ p.edges
    simpa using he
  refine ⟨a, b, p, hp, hpos, hsub, atStart p hp hsub rfl, ?_⟩
  intro x hx
  change s(b,x) ∈ p.edges
  simpa using atStart p.reverse (hp.reverse p) hrev (by simp) x hx

/-- The labels of extra starts/finishes are incident to the current edge set. -/
private def Used (E : Finset (Sym2 V)) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∃ w, s(v,w) ∈ E

/-- A path system for any prescribed subset of the host's edges. The starts
are exactly one copy of all vertices plus a *set* of extra starts, and likewise
for the finishes. The empty paths used internally may still be present. -/
theorem system [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ (D : Multiset (Part G)) (S T : Finset V), edges D = E.val ∧
      starts D = Finset.univ.val + S.val ∧ ends D = Finset.univ.val + T.val ∧
      Used E S ∧ Used E T := by
  classical
  by_cases hne : E.Nonempty
  · obtain ⟨a, b, p, hp, hpos, hsub, hsatA, hsatB⟩ := saturated_trail E hE hne
    let R := E \ hp.edgesFinset
    have hR : R ⊆ E := Finset.sdiff_subset
    have hlt : R.card < E.card := by
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      rw [trail_card hp] at hcard
      dsimp [R]; omega
    obtain ⟨D, S, T, hD, hS, hT, hUS, hUT⟩ := system G R (fun e he ↦ hE (hR he))
    have hb : b ∉ S := by
      intro hb
      obtain ⟨w, hw⟩ := hUS b hb
      exact (Finset.mem_sdiff.mp hw).2 (hsatB w (hR hw))
    have ha : a ∉ T := by
      intro ha
      obtain ⟨w, hw⟩ := hUT a ha
      exact (Finset.mem_sdiff.mp hw).2 (hsatA w (hR hw))
    let F := Part.empty G a ::ₘ D
    have heF : edges F = edges D := by simp [F, Part.empty, Part.es]
    have he : (p.edges : Multiset _) + edges F = E.val := by
      rw [heF, hD, Finset.sdiff_val, add_comm]
      exact Multiset.sub_add_cancel (Finset.val_le_iff.mpr hsub)
    have full (x : V) : x ∈ starts D := by simp [hS]
    obtain ⟨D', he', hs', ht'⟩ := insert_walk p F (starts D) (by simp [F, Part.empty]) full
      (he ▸ E.nodup)
    refine ⟨D', insert b S, insert a T, he'.trans he, ?_, ?_, ?_, ?_⟩
    · rw [hs', hS, Finset.insert_val_of_notMem hb, Multiset.add_cons]
    · rw [ht', Finset.insert_val_of_notMem ha, Multiset.add_cons]
      simp only [F, ends_cons, Part.empty, hT]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨p.penultimate, hsub (Sym2.eq_swap ▸ p.mk_penultimate_end_mem_edges
          (Walk.not_nil_iff_lt_length.mpr hpos))⟩
      · obtain ⟨w, hw⟩ := hUS _ hx; exact ⟨w, hR hw⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨p.snd, hsub (p.mk_start_snd_mem_edges (Walk.not_nil_iff_lt_length.mpr hpos))⟩
      · obtain ⟨w, hw⟩ := hUT _ hx; exact ⟨w, hR hw⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    subst E
    refine ⟨(Finset.univ : Finset V).val.map (Part.empty G), ∅, ∅, ?_, ?_, ?_, ?_, ?_⟩
    · simp [edges, Multiset.bind_map, Part.empty, Part.es]
    · simp [starts, Multiset.map_map, Function.comp_def, Part.empty]
    · simp [ends, Multiset.map_map, Function.comp_def, Part.empty]
    all_goals simp [Used]
termination_by E.card

end EG184Work.PathPartition
