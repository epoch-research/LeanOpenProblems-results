import Submission.KernelMetric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Bounded odd closed walks, expressed as finite coloring obstructions. -/

open SimpleGraph
namespace E74
namespace Kernel

universe u
variable {V : Type u} [Fintype V]

@[simp] lemma mem_badEdges (G : SimpleGraph V) (c : V → Bool) (x y : V) :
    s(x,y) ∈ badEdges G c ↔ G.Adj x y ∧ c x = c y := by
  classical
  change s(x,y) ∈ (badGraph G c).edgeFinset ↔ _
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rfl

lemma badEdges_mono {G H : SimpleGraph V} (h : G ≤ H) (c : V → Bool) :
    badEdges G c ⊆ badEdges H c := by
  intro e he
  induction e using Sym2.inductionOn with | _ x y =>
    exact (mem_badEdges H c x y).mpr ⟨h ((mem_badEdges G c x y).mp he).1,
      ((mem_badEdges G c x y).mp he).2⟩

@[simp] lemma badEdges_deleteEdge [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) (c : V → Bool) :
    badEdges (G.deleteEdges {e}) c = (badEdges G c).erase e := by
  classical
  ext f
  induction f using Sym2.inductionOn with | _ x y =>
    simp only [mem_badEdges, deleteEdges_adj, Set.mem_singleton_iff,
      Finset.mem_erase]
    tauto

lemma not_cutBound_deleteEdge {G : SimpleGraph V} {k : ℕ}
    (h : ¬ CutBound G (k+1)) (e : Sym2 V) : ¬ CutBound (G.deleteEdges {e}) k := by
  classical
  rintro ⟨c, hc⟩
  apply h
  refine ⟨c, ?_⟩
  rw [badEdges_deleteEdge] at hc
  by_cases he : e ∈ badEdges G c
  · rw [Finset.card_erase_of_mem he] at hc
    have hp := Finset.card_pos.mpr ⟨e, he⟩
    omega
  · simpa [Finset.erase_eq_of_notMem he] using hc.trans (Nat.le_succ k)

lemma not_cutBound_zero {G : SimpleGraph V} {k : ℕ} (h : ¬ CutBound G k) :
    ¬ CutBound G 0 := by
  rintro ⟨c, hc⟩
  exact h ⟨c, hc.trans (Nat.zero_le _)⟩

lemma cutBound_zero_of_coloring {G : SimpleGraph V} (c : G.Coloring Bool) :
    CutBound G 0 := by
  classical
  refine ⟨c, ?_⟩
  have he : badEdges G c = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.inductionOn with | _ x y =>
      obtain ⟨ha, hc⟩ := (mem_badEdges G c x y).mp he
      exact c.valid ha hc
  simp [he]

lemma exists_odd_walk {G : SimpleGraph V} (h : ¬ CutBound G 0) :
    ∃ x, ∃ p : G.Walk x x, Odd p.length := by
  have hn : ¬ G.Colorable 2 := by
    rintro ⟨c⟩
    exact h (cutBound_zero_of_coloring (recolorOfEquiv G finTwoEquiv c))
  have hn' : ¬ ∀ x, ∀ p : G.Walk x x, Even p.length :=
    fun he => hn (two_colorable_iff_forall_loop_even.mpr he)
  push Not at hn'
  obtain ⟨x, p, hp⟩ := hn'
  exact ⟨x, p, Nat.not_even_iff_odd.mp hp⟩

/-- Alternating colors along a walk detect its length parity. -/
lemma even_walk_iff {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (c : V → Bool)
    (h : ∀ a b, s(a,b) ∈ p.edges → c a ≠ c b) :
    Even p.length ↔ (c x ↔ c y) := by
  induction p with
  | nil => simp
  | @cons x v y ha p ih =>
    have ht : ∀ a b, s(a,b) ∈ p.edges → c a ≠ c b :=
      fun a b he => h a b (by simp [he])
    have hn : ¬ c x = true ↔ c v = true := by
      rw [← not_iff, ← Bool.eq_iff_iff]
      exact h x v (by simp)
    simp only [Walk.length_cons, Nat.even_add_one, ih ht]
    tauto

/-- Every binary labeling has a monochromatic edge on an odd closed walk. -/
lemma odd_walk_bad_edge {G : SimpleGraph V} {x : V} (p : G.Walk x x)
    (hp : Odd p.length) (c : V → Bool) :
    ∃ a b, s(a,b) ∈ p.edges ∧ c a = c b := by
  classical
  by_contra! h
  have he := (even_walk_iff p c h).mpr Iff.rfl
  exact (Nat.not_even_iff_odd.mpr hp) he

/-- In a component of diameter at most `D`, non-bipartiteness has a witness of
at most `2D+1` edges. A closed walk suffices; cycle extraction is unnecessary. -/
lemma exists_short_odd_walk {G : SimpleGraph V} {D : ℕ}
    (hD : ComponentDiamBound G D) (h : ¬ CutBound G 0) :
    ∃ x, ∃ p : G.Walk x x, Odd p.length ∧ p.length ≤ 2*D+1 := by
  classical
  obtain ⟨x, p, hp⟩ := exists_odd_walk h
  let c : V → Bool := fun v => decide (G.dist x v % 2 = 0)
  obtain ⟨a, b, hab, hc⟩ := odd_walk_bad_edge p hp c
  have hra : G.Reachable x a := (p.takeUntil a (p.fst_mem_support_of_mem_edges hab)).reachable
  have hrb : G.Reachable x b := (p.takeUntil b (p.snd_mem_support_of_mem_edges hab)).reachable
  obtain ⟨pa, hpa⟩ := hra.exists_walk_length_eq_dist
  obtain ⟨pb, hpb⟩ := hrb.exists_walk_length_eq_dist
  have ha : pa.length ≤ D := by
    have ht := hD x a hra
    rw [← hra.coe_dist_eq_edist, ← hpa] at ht
    exact_mod_cast ht
  have hb : pb.length ≤ D := by
    have ht := hD x b hrb
    rw [← hrb.coe_dist_eq_edist, ← hpb] at ht
    exact_mod_cast ht
  have hpar : pa.length % 2 = pb.length % 2 := by
    have hi : (G.dist x a % 2 = 0) ↔ (G.dist x b % 2 = 0) := by
      simpa only [c, decide_eq_decide] using hc
    rw [hpa, hpb]
    omega
  refine ⟨x, (pa.concat (p.adj_of_mem_edges hab)).append pb.reverse, ?_, ?_⟩
  · rw [Nat.odd_iff]
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    omega
  · simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    omega

/-- The edge set of a short odd closed walk is a small obstruction to a proper labeling. -/
lemma exists_edge_obstruction [DecidableEq V] {G : SimpleGraph V} {D : ℕ}
    (hD : ComponentDiamBound G D) (h : ¬ CutBound G 0) :
    ∃ E : Finset (Sym2 V), E.card ≤ 2*D+1 ∧
      (∀ e ∈ E, e ∈ G.edgeSet) ∧
      ∀ c : V → Bool, (E ∩ badEdges G c).Nonempty := by
  classical
  obtain ⟨x, p, hp, hlen⟩ := exists_short_odd_walk hD h
  refine ⟨p.edges.toFinset, ?_, ?_, ?_⟩
  · exact (List.toFinset_card_le _).trans (by simpa only [Walk.length_edges] using hlen)
  · intro e he
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)
  · intro c
    obtain ⟨a, b, hab, hc⟩ := odd_walk_bad_edge p hp c
    exact ⟨s(a,b), Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hab,
      (mem_badEdges G c a b).mpr ⟨p.adj_of_mem_edges hab, hc⟩⟩⟩

end Kernel
end E74
