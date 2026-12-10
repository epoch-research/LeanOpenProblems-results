import Submission.RobustPath

/-! # Routing between clients of a single reserved core -/

namespace Erdos184.Router
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Vertices in `zone` can reach the dense `core` using strictly decreasing
levels in `relay`, with many choices at each step. -/
structure GatewayCore (G : SimpleGraph V) [DecidableRel G.Adj]
    (zone relay core : Finset V) (lev : V → ℕ) (k s : ℕ) : Prop where
  core_sub : core ⊆ relay
  relay_sub : relay ⊆ zone
  degree : ∀ v ∈ core, 8 * k < (core.filter (G.Adj v)).card
  cut : ∀ A B : Finset V, Disjoint A B → A ∪ B = core → 2 * k ≤ A.card → 2 * k ≤ B.card →
    8 * k * k < (G.interedges A B).card
  gate : ∀ v ∈ zone, v ∉ core → 3 * s < (relay.filter fun w ↦ G.Adj v w ∧ lev w < lev v).card

variable {zone relay core : Finset V} {lev : V → ℕ} {k s : ℕ}

/-- The edge load of a vertex in a finite forbidden set. -/
abbrev usedAt (F : Finset (Sym2 V)) (x : V) : ℕ := (F.filter fun e ↦ x ∈ e).card

/-- A descent uses only unblocked edges and its vertices after the first are
available relays. The forbidden set `D` is allowed to contain the client itself. -/
theorem GatewayCore.descent (C : GatewayCore G zone relay core lev k s)
    {F : Finset (Sym2 V)} {D : Finset V} (hd : D.card ≤ 2 * s)
    (hlow : ∀ v ∈ relay \ D, usedAt F v ≤ s) {x : V} (hx : x ∈ zone)
    (hxf : usedAt F x ≤ s) (hxc : x ∈ core → x ∉ D) :
    ∃ a ∈ core \ D, ∃ p : G.Walk x a, p.length ≤ lev x ∧
      (∀ v ∈ p.support, v = x ∨ v ∈ relay \ D) ∧
      ∀ e ∈ p.edges, e ∉ F ∧ ∃ v ∈ relay \ D, v ∈ e := by
  induction hn : lev x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hcore : x ∈ core
    · refine ⟨x, Finset.mem_sdiff.mpr ⟨hcore, hxc hcore⟩, .nil, ?_⟩
      simp
    let T := relay.filter fun w ↦ G.Adj x w ∧ lev w < lev x
    have hg : 3 * s < T.card := C.gate x hx hcore
    have hc := card_le_card_available_add x T D F
    change T.card ≤ _ + _ + usedAt F x at hc
    have hne : ((T \ D).filter fun w ↦ s(x, w) ∉ F).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_sdiff, T] at hw
    obtain ⟨⟨⟨hwr, hxw, hlev⟩, hwd⟩, hwe⟩ := hw
    have hwrd : w ∈ relay \ D := Finset.mem_sdiff.mpr ⟨hwr, hwd⟩
    obtain ⟨a, ha, p, hp, hv, he⟩ := ih (lev w) (by omega) (C.relay_sub hwr)
      (hlow w hwrd) (fun _ ↦ hwd) rfl
    refine ⟨a, ha, p.cons hxw, ?_, ?_, ?_⟩
    · rw [Walk.length_cons]; omega
    · intro v hv'
      rcases List.mem_cons.mp hv' with rfl | hvp
      · exact Or.inl rfl
      rcases hv v hvp with rfl | hvr
      · exact Or.inr hwrd
      · exact Or.inr hvr
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | hep
      · exact ⟨hwe, w, hwrd, Sym2.mem_mk_right ..⟩
      · exact he e hep

/-- A path connecting two clients, with all internal vertices in the allowed
relay set and every edge unused and incident to a relay. -/
structure Link {x y : V} (relay blocked : Finset V) (used : Finset (Sym2 V))
    (L : ℕ) (p : G.Walk x y) : Prop where
  simple : p.IsPath
  length_le : p.length ≤ L
  inside : ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ relay \ blocked
  edge : ∀ e ∈ p.edges, e ∉ used ∧ ∃ v ∈ relay \ blocked, v ∈ e

/-- A client pair may be joined even if their independent descents to the core
meet: append the descents to the core walk and then erase loops. -/
theorem GatewayCore.link (C : GatewayCore G zone relay core lev k s)
    (hs : 0 < s) (hsk : s ≤ k) {F : Finset (Sym2 V)} {B : Finset V}
    (hb : B.card ≤ s) (hf : 2 * F.card ≤ s * s)
    (hcut : F.card + core.card * (2 * s) ≤ 8 * k * k)
    {x y : V} (hx : x ∈ zone \ relay) (hy : y ∈ zone \ relay)
    (hxf : usedAt F x ≤ s) (hyf : usedAt F y ≤ s) :
    ∃ p : G.Walk x y, Link relay B F (lev x + lev y + 3 * (core.card / (2 * k))) p := by
  let hot := relay.filter fun v ↦ s ≤ usedAt F v
  let D := B ∪ hot
  have hhot : hot.card ≤ s := Nat.le_of_mul_le_mul_right ((card_hot_mul_le relay F s).trans hf) hs
  have hD : D.card ≤ 2 * s := (Finset.card_union_le _ _).trans (by omega)
  have hlow (v : V) (hv : v ∈ relay \ D) : usedAt F v ≤ s := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hv).1, h.le⟩))
  obtain ⟨a, ha, p, hp, hvp, hep⟩ := C.descent hD hlow (Finset.mem_sdiff.mp hx).1 hxf
    (fun hc ↦ False.elim ((Finset.mem_sdiff.mp hx).2 (C.core_sub hc)))
  obtain ⟨b, hb', q, hq, hvq, heq⟩ := C.descent hD hlow (Finset.mem_sdiff.mp hy).1 hyf
    (fun hc ↦ False.elim ((Finset.mem_sdiff.mp hy).2 (C.core_sub hc)))
  have hsub : core \ D ⊆ relay \ D := Finset.sdiff_subset_sdiff_left _ C.core_sub
  obtain ⟨r, _, hr, hvr, her⟩ := exists_short_path_avoiding G (hk := lt_of_lt_of_le hs hsk)
    C.degree C.cut (fun v hv ↦ by have := hlow v (hsub hv); change _ + usedAt F v ≤ _; omega)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hD) _).trans hcut) ha hb'
  let w := (p.append r).append q.reverse
  refine ⟨w.bypass, w.bypass_isPath, ?_, ?_, ?_⟩
  · apply w.length_bypass_le_length.trans
    simp only [w, Walk.length_append, Walk.length_reverse]; omega
  · intro v hv
    have hv' := w.support_bypass_subset_support hv
    simp only [w, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv'
    have hdis : relay \ D ⊆ relay \ B := Finset.sdiff_subset_sdiff_right _ Finset.subset_union_left
    rcases hv' with (hp' | hr') | hq'
    · exact (hvp v hp').elim Or.inl fun h ↦ Or.inr (Or.inr (hdis h))
    · exact Or.inr (Or.inr (hdis (hsub (hvr v hr'))))
    · exact Or.inr ((hvq v hq').imp_right fun h ↦ hdis h)
  · intro e he
    have he' := w.edges_bypass_subset_edges he
    simp only [w, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he'
    suffices e ∉ F ∧ ∃ z ∈ relay \ D, z ∈ e by
      obtain ⟨hn, z, hz, hze⟩ := this
      exact ⟨hn, z, Finset.sdiff_subset_sdiff_right _ Finset.subset_union_left hz, hze⟩
    rcases he' with (hp' | hr') | hq'
    · exact hep e hp'
    · have hz := Sym2.out_fst_mem e
      exact ⟨Finset.disjoint_left.mp her (List.mem_toFinset.mpr hr'), _,
        hsub (hvr _ (Walk.mem_support_of_mem_edges hr' hz)), hz⟩
    · exact heq e hq'

end Erdos184.Router
