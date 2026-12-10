import Submission.RouteCost
import Submission.Parity

/-! # Splitting closed bipartite trails at even simple cycles -/

namespace EGBip
open SimpleGraph

namespace TrailCost

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

/-- Cost of a single comparison, including a tie. -/
private def down (a b : V) : ℕ := if b ≤ a then 1 else 0

private lemma down_triangle (a b c : V) : down a c ≤ down a b + down b c := by
  unfold down
  split_ifs <;> grind

/-- Cost across a string of darts with exterior vertices `x` and `y`.
For the empty string this is just the comparison across the splice. -/
private def arc (x : V) : List G.Dart → V → ℕ
  | [], y => down x y
  | d :: l, y => down x d.snd + arc d.fst l y

private def cyclic (l : List G.Dart) : ℕ :=
  (l.zip (l.rotate 1)).countP (fun z ↦ decide (z.2.snd ≤ z.1.fst))

private lemma arc_count (a b : G.Dart) (l : List G.Dart) :
    ((a :: l).zip (l ++ [b])).countP (fun z ↦ decide (z.2.snd ≤ z.1.fst)) =
      arc a.fst l b.snd := by
  induction l generalizing a with
  | nil => simp [arc, down, List.countP_cons]
  | cons d l ih => simp [arc, down, List.countP_cons, ih, Nat.add_comm]

private lemma cyclic_cons (a : G.Dart) (l : List G.Dart) :
    cyclic (a :: l) = arc a.fst l a.snd := by
  simpa only [cyclic, List.rotate_cons_succ, List.rotate_zero] using arc_count a a l

private lemma arc_append_cons (x y : V) (l : List G.Dart) (d : G.Dart) (r : List G.Dart) :
    arc x (l ++ d :: r) y = arc x l d.snd + arc d.fst r y := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => simp [arc, ih, Nat.add_assoc]

private lemma cyclic_append_comm (l r : List G.Dart) : cyclic (l ++ r) = cyclic (r ++ l) := by
  cases l with
  | nil => simp
  | cons d l =>
    cases r with
    | nil => simp
    | cons e r => simp [cyclic_cons, arc_append_cons, Nat.add_comm]

private lemma cyclic_double (l : List G.Dart) : cyclic (l ++ l) = cyclic l + cyclic l := by
  cases l with
  | nil => rfl
  | cons d l => simp [cyclic_cons, arc_append_cons]

/-- For a nonempty even segment `a → b`, the comparisons follow two chains:
`x → ... → y` and `a → ... → b`. The first retains the splice cost, and
when `a = b` the second chain contributes at least one further descent. -/
private lemma even_arc {a b : V} (p : G.Walk a b) (he : Even p.length) (hn : ¬ p.Nil)
    (x y : V) : down x y + down a b ≤ arc x p.darts y := by
  match p with
  | .nil => exact (hn .nil).elim
  | .cons _ .nil => simp at he
  | .cons' a t _ h (.cons' _ s _ h' q) =>
    have hxy := down_triangle x t y
    change down x y + down a b ≤ down x t + (down a s + arc t q.darts y)
    by_cases hq : q.Nil
    · cases hq
      change down x y + down a _ ≤ down x t + (down a _ + down t y)
      omega
    · have hes : Even q.length := by simpa [Nat.even_add_one] using he
      have hs := down_triangle a s b
      have hrec := even_arc q hes hq t y
      omega
termination_by p.length

/-- A positive-length even closed walk can be inserted at the end of any
nonempty dart string only by strictly increasing its cyclic cost. -/
private lemma insert_even_nonempty {a : V} (c : G.Walk a a) (he : Even c.length)
    (hn : ¬ c.Nil) (d : G.Dart) (l : List G.Dart) :
    cyclic (d :: l) < cyclic ((d :: l) ++ c.darts) := by
  have inc (x y : V) (s : List G.Dart) : arc x s y < arc x (s ++ c.darts) y := by
    induction s generalizing x with
    | nil => simpa [arc, down] using even_arc c he hn x y
    | cons e s ih => simp only [List.cons_append, arc]; exact Nat.add_lt_add_left (ih e.fst) _
  simpa only [List.cons_append, cyclic_cons] using inc d.fst d.snd l

private lemma insert_even {a : V} (c : G.Walk a a) (he : Even c.length) (hn : ¬ c.Nil)
    (l : List G.Dart) : cyclic l < cyclic (l ++ c.darts) := by
  cases l with
  | cons d l => exact insert_even_nonempty c he hn d l
  | nil =>
    -- Insert the walk into itself. Doubling repeats the same cyclic comparisons.
    have hne := Walk.darts_eq_nil.not.mpr hn
    obtain ⟨d, l, hl⟩ := List.exists_cons_of_ne_nil hne
    have ht := insert_even_nonempty c he hn d l
    rw [← hl, cyclic_double] at ht
    change 0 < cyclic c.darts
    omega

end TrailCost

open TrailCost

/-- Removing a nonempty, even, contiguous closed segment strictly reduces the
cyclic number of non-increasing two-step moves. -/
theorem turnCost_remove_even {V : Type*} [LinearOrder V] {G : SimpleGraph V} {v w : V}
    (a : G.Walk v w) (c : G.Walk w w) (b : G.Walk w v) (he : Even c.length) (hn : ¬ c.Nil) :
    turnCost (a.append b) < turnCost ((a.append c).append b) := by
  change cyclic (a.append b).darts < cyclic ((a.append c).append b).darts
  simp only [Walk.darts_append]
  rw [cyclic_append_comm a.darts b.darts, cyclic_append_comm (a.darts ++ c.darts) b.darts,
    ← List.append_assoc]
  exact insert_even c he hn _

open EGCyclePacking

/-- A good subgraph by itself is a one-piece decomposition of its edge set,
viewed as a spanning graph. Its isolated ambient vertices are not in the piece. -/
private lemma bounded_single_piece {V : Type*} [Fintype V] {G : SimpleGraph V}
    (K : G.Subgraph) (hk : Good K) : Bounded K.spanningCoe 1 := by
  classical
  let L : K.spanningCoe.Subgraph :=
    { verts := K.verts
      Adj := K.Adj
      adj_sub := id
      edge_vert := K.edge_vert
      symm := K.symm }
  refine ⟨{L}, ?_, ⟨?_, ?_⟩, by simp⟩
  · simp only [Finset.mem_singleton, forall_eq]
    change @CE K.verts _ K.coe
    unfold Good at hk
    convert! hk using 1
  · simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton]
  · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    rfl

/-- A bipartite closed trail decomposes into at most its number of cyclic
non-increasing two-step moves. Each extracted simple cycle pays for itself
by the strict cost decrease, even when it consumes the whole remaining walk. -/
theorem trail_bound_of_bip {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (χ : V → Bool) (hχ : ∀ x y, G.Adj x y → χ x ≠ χ y) {v : V} (p : G.Walk v v)
    (hp : p.IsTrail) : Bounded p.toSubgraph.spanningCoe (turnCost p) := by
  classical
  by_cases hn : p.Nil
  · rw [hn.eq_nil]
    have h0 : Bounded (⊥ : SimpleGraph V) 0 :=
      ⟨∅, by simp, ⟨by simp, by simp⟩, by simp⟩
    exact h0
  -- A closed path is nil, so the nonempty trail contains a contiguous simple cycle.
  have hnot := mt hp.isPath_iff_isSubwalk_imp_not_isCycle.mpr (hn ∘ Walk.isPath_iff_nil.mp)
  push Not at hnot
  obtain ⟨w, c, hcsub, hcyc⟩ := hnot
  obtain ⟨a, b, hpabc⟩ := hcsub
  have col : G.Coloring Bool := Coloring.mk χ (fun {_ _} ↦ hχ _ _)
  have he := (col.even_length_iff_congr c).mpr Iff.rfl
  have hcost : turnCost (a.append b) < turnCost p := hpabc ▸ turnCost_remove_even a c b he hcyc.not_nil
  obtain ⟨hac, hbt, habc⟩ := (Walk.isTrail_append _ _).mp (hpabc ▸ hp)
  obtain ⟨hat, _, hda⟩ := (Walk.isTrail_append _ _).mp hac
  rw [Walk.edges_append, List.disjoint_append_left] at habc
  have hrem := (Walk.isTrail_append _ _).mpr ⟨hat, hbt, habc.1⟩
  have hdis : Disjoint (a.append b).toSubgraph.spanningCoe c.toSubgraph.spanningCoe := by
    apply disjoint_edgeSet.mp
    refine Set.disjoint_left.mpr ?_
    intro e hr hc
    rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph, Walk.edges_append] at hr
    rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph] at hc
    obtain ha | hb := List.mem_append.mp hr
    · exact hda ha hc
    · exact habc.2 hc hb
  have hb := Bounded.sup hdis (trail_bound_of_bip χ hχ _ hrem)
    (bounded_single_piece c.toSubgraph (cycle_good hcyc))
  have hG : p.toSubgraph.spanningCoe =
      (a.append b).toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe := by simp [hpabc, sup_right_comm]
  rw [hG]
  exact hb.mono hcost
termination_by turnCost p
decreasing_by assumption

end EGBip
