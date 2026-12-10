import Submission.OnlinePairing.Matching
import Submission.ColoredLift.Basic

/-! # Exact graph identities for the online pairing ledger -/

namespace OnlinePairing

open SimpleGraph ColoredLift
open scoped Classical

variable {A W : Type*}

/-- A bipartite graph specified by the neighbor set of each right vertex. -/
def bipartiteGraph (N : W → Finset A) : SimpleGraph (A ⊕ W) where
  Adj
    | .inl a, .inr w => a ∈ N w
    | .inr w, .inl a => a ∈ N w
    | _, _ => False
  symm.symm := by rintro (a | w) (b | z) <;> simp
  loopless.irrefl := by rintro (a | w) <;> simp

/-- The incoming incidences at one right vertex. -/
def star (S : Finset A) (w : W) : SimpleGraph (A ⊕ W) where
  Adj
    | .inl a, .inr z => a ∈ S ∧ z = w
    | .inr z, .inl a => a ∈ S ∧ z = w
    | _, _ => False
  symm.symm := by rintro (a | z) (b | t) <;> simp
  loopless.irrefl := by rintro (a | z) <;> simp

@[simp] lemma star_inl_inr (S : Finset A) (w z : W) (a : A) :
    (star S w).Adj (.inl a) (.inr z) ↔ a ∈ S ∧ z = w := Iff.rfl

@[simp] lemma star_inr_inl (S : Finset A) (w z : W) (a : A) :
    (star S w).Adj (.inr z) (.inl a) ↔ a ∈ S ∧ z = w := Iff.rfl

@[simp] lemma star_empty (w : W) : star (∅ : Finset A) w = ⊥ := by
  ext (a | z) (b | t) <;> simp [star]

lemma star_mono {S T : Finset A} (h : S ⊆ T) (w : W) : star S w ≤ star T w := by
  rintro (a | z) (b | t) ha
  · exact ha.elim
  · exact ⟨h ha.1, ha.2⟩
  · exact ⟨h ha.1, ha.2⟩
  · exact ha.elim

@[simp] lemma star_union (S T : Finset A) (w : W) :
    star (S ∪ T) w = star S w ⊔ star T w := by
  ext (a | z) (b | t) <;> simp [star, or_and_right]

lemma star_disjoint {S T : Finset A} (hd : Disjoint S T) (w : W) :
    Disjoint (star S w) (star T w) := by
  apply SimpleGraph.disjoint_left.mpr
  rintro (a | z) (b | t) ha hb
  · exact ha.elim
  · exact Finset.disjoint_left.mp hd ha.1 hb.1
  · exact Finset.disjoint_left.mp hd ha.1 hb.1
  · exact ha.elim

/-- Old colors do not use the new right vertex. -/
def Fresh (H : SimpleGraph A) (c : Sym2 A → W) (w : W) : Prop :=
  ∀ e ∈ H.edgeSet, c e ≠ w

lemma Fresh.mono {H K : SimpleGraph A} {c : Sym2 A → W} {w : W}
    (hf : Fresh H c w) (hK : K ≤ H) : Fresh K c w :=
  fun e he => hf e (SimpleGraph.edgeSet_mono hK he)

lemma graph_disjoint_star {H : SimpleGraph A} {c : Sym2 A → W} {w : W}
    (hf : Fresh H c w) (S : Finset A) : Disjoint (graph H c) (star S w) := by
  apply SimpleGraph.disjoint_left.mpr
  rintro (a | z) (b | t) ha hb
  · exact ha.elim
  · obtain ⟨e, he, _, hc⟩ := ha
    exact hf e he (hc.trans hb.2)
  · obtain ⟨e, he, _, hc⟩ := ha
    exact hf e he (hc.trans hb.2)
  · exact ha.elim

lemma graph_congr_colors (H : SimpleGraph A) {c d : Sym2 A → W}
    (h : ∀ e ∈ H.edgeSet, c e = d e) : graph H c = graph H d := by
  have hi (a : A) (w : W) : Incidence H c a w ↔ Incidence H d a w := by
    constructor <;> rintro ⟨e, he, ha, hc⟩
    · exact ⟨e, he, ha, (h e he).symm.trans hc⟩
    · exact ⟨e, he, ha, (h e he).trans hc⟩
  ext (a | z) (b | t) <;> simp [graph, hi]

lemma MatchingOn.const_graph {M : SimpleGraph A} {S : Finset A}
    (hM : MatchingOn M S) (w : W) : graph M (fun _ => w) = star S w := by
  have hi (a : A) (z : W) : Incidence M (fun _ => w) a z ↔ a ∈ S ∧ z = w := by
    constructor
    · rintro ⟨e, he, ha, hc⟩
      exact ⟨hM.edge_mem he ha, hc.symm⟩
    · rintro ⟨ha, rfl⟩
      obtain ⟨b, hab⟩ := (hM.mem_iff a).mp ha
      exact ⟨s(a, b), hab, Sym2.mem_mk_left _ _, rfl⟩
  ext (a | z) (b | t) <;> simp [graph, star, hi]

/-- Only newly inserted matching edges receive the fresh color. -/
noncomputable def recolor (M : SimpleGraph A) (c : Sym2 A → W) (w : W) : Sym2 A → W :=
  fun e => if e ∈ M.edgeSet then w else c e

@[simp] lemma recolor_new (M : SimpleGraph A) (c : Sym2 A → W) (w : W)
    {e : Sym2 A} (he : e ∈ M.edgeSet) : recolor M c w e = w := by
  simp [recolor, he]

lemma recolor_old {H M : SimpleGraph A} (hd : Disjoint H M)
    (c : Sym2 A → W) (w : W) {e : Sym2 A} (he : e ∈ H.edgeSet) :
    recolor M c w e = c e := by
  have hn : e ∉ M.edgeSet := fun hm =>
    Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hd) he hm
  simp [recolor, hn]

/-- Inserting an edge-disjoint matching of a fresh color preserves properness. -/
lemma proper_recolor {H M : SimpleGraph A} {S : Finset A} {c : Sym2 A → W} {w : W}
    (hp : Proper H c) (hM : MatchingOn M S) (hd : Disjoint H M) (hf : Fresh H c w) :
    Proper (H ⊔ M) (recolor M c w) := by
  intro e f he hf' a hae haf hc
  rw [SimpleGraph.edgeSet_sup] at he hf'
  rcases he with he | he <;> rcases hf' with hf' | hf'
  · rw [recolor_old hd c w he, recolor_old hd c w hf'] at hc
    exact hp he hf' hae haf hc
  · rw [recolor_old hd c w he, recolor_new M c w hf'] at hc
    exact (hf e he hc).elim
  · rw [recolor_new M c w he, recolor_old hd c w hf'] at hc
    exact (hf f hf' hc.symm).elim
  · exact hM.edge_eq he hf' hae haf

/-- Exact incidence accounting for the insertion operation. -/
lemma graph_recolor {H M : SimpleGraph A} {S : Finset A} (hM : MatchingOn M S)
    (hd : Disjoint H M) (c : Sym2 A → W) (w : W) :
    graph (H ⊔ M) (recolor M c w) = graph H c ⊔ star S w := by
  rw [graph_sup, graph_congr_colors H (fun e he => recolor_old hd c w he),
    graph_congr_colors M (fun e he => recolor_new M c w he), hM.const_graph w]

/-- Each old auxiliary incidence consumes a different original neighbor.
In particular the residual auxiliary degree never exceeds the original degree. -/
theorem degree_le_of_lift_le [Fintype A] [Fintype W]
    {H : SimpleGraph A} {c : Sym2 A → W} (hp : Proper H c)
    {G : SimpleGraph (A ⊕ W)} (hG : graph H c ≤ G) (a : A) :
    H.degree a ≤ G.degree (.inl a) := by
  classical
  let f : H.neighborSet a → G.neighborSet (.inl a) := fun b =>
    ⟨.inr (c s(a, b.val)), hG (incidence_of_mem b.property (Sym2.mem_mk_left _ _))⟩
  have hinj : Function.Injective f := by
    intro b d hbd
    have hc : c s(a, b.val) = c s(a, d.val) := by
      have hh := congrArg Subtype.val hbd
      exact Sum.inr.inj hh
    have he := hp b.property d.property (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hc
    apply Subtype.ext
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2
    · exact h.2.trans h.1
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_le_of_injective f hinj

end OnlinePairing
