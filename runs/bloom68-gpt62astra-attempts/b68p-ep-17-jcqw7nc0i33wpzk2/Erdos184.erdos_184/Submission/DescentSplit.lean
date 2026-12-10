import Mathlib
import FormalConjecturesUtil

/-!
# Splitting directed transition circuits, with a two-step descent budget

A `Transition` is a successor permutation on the actual edges of a simple graph with
one compatible orientation per edge. Its `asSystem` enumerates the directed closed
trails of the permutation with an arbitrary first dart on each orbit. Alternatively,
one can work directly with an orbit list (`System`). The walks and their unlabelled edges
are Mathlib's `SimpleGraph.Walk` and `Sym2`. A split changes two successors, not the
orientation or the multiset of darts. The constructors and local inequalities do not
require a finite vertex type, connectedness, or a bipartition.

Main entry points: `Descent184.Transition.decompose_of_one_per_vertex`,
`Descent184.System.Splits.count_bound`. The low-descent initialization is an input,
not an existence conclusion.
-/

namespace Descent184

namespace Word

variable {α β : Type*}

/-- Sum over *all* consecutive pairs in a cyclic word, including last-to-first. -/
def cost (w : α → α → ℕ) (l : List α) : ℕ :=
  (List.zipWith w l (l.rotate 1)).sum

/-- The local budget when two outgoing letters exchange their incoming letters. -/
def SwapBudget (w : α → α → ℕ) : Prop :=
  ∀ a b c d, w a c + w b d ≤ w a d + w b c + 1

/-- Cost of the strict comparison, allowing ties on the non-descending side. -/
def down [LinearOrder β] (x y : β) : ℕ := if y < x then 1 else 0

/-- Incoming and outgoing letters can use different keys. In particular this applies
both to two-step vertex descents on darts and to descents in an edge order. -/
theorem swapBudget_down [LinearOrder β] (incoming outgoing : α → β) :
    SwapBudget (fun a b => down (incoming a) (outgoing b)) := by
  intro a b c d
  simp only [down]
  split_ifs <;> first | omega | order

private def pathCost (w : α → α → ℕ) (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => w x y + pathCost w y ys

private theorem zip_follow (w : α → α → ℕ) (x y : α) (xs : List α) :
    (List.zipWith w (x :: xs) (xs ++ [y])).sum =
    pathCost w x xs + w (xs.getLastD x) y := by
  induction xs generalizing x with
  | nil => simp [pathCost]
  | cons z zs ih =>
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, pathCost,
      List.getLastD_cons, ih, Nat.add_assoc]

private theorem cost_cons (w : α → α → ℕ) (x : α) (xs : List α) :
    cost w (x :: xs) = pathCost w x xs + w (xs.getLastD x) x := by
  simpa [cost] using zip_follow w x x xs

private theorem pathCost_append (w : α → α → ℕ) (x : α) (xs ys : List α) :
    pathCost w x (xs ++ ys) = pathCost w x xs + pathCost w (xs.getLastD x) ys := by
  induction xs generalizing x with
  | nil => simp [pathCost]
  | cons z zs ih =>
    simp only [List.cons_append, pathCost, List.getLastD_cons, ih, Nat.add_assoc]

private theorem last_join (x y : α) (xs ys : List α) :
    (xs ++ y :: ys).getLastD x = ys.getLastD y := by
  induction xs generalizing x <;> simp only [List.nil_append, List.cons_append,
    List.getLastD_cons, *]

private theorem cost_join (w : α → α → ℕ) (x y : α) (xs ys : List α) :
    cost w ((x :: xs) ++ (y :: ys)) =
      pathCost w x xs + w (xs.getLastD x) y + pathCost w y ys + w (ys.getLastD y) x := by
  rw [List.cons_append, cost_cons, pathCost_append, last_join, pathCost]
  omega

/-- Re-rooting a cyclic word does not change its cost. -/
theorem cost_append_comm (w : α → α → ℕ) (a b : List α) :
    cost w (a ++ b) = cost w (b ++ a) := by
  cases a <;> cases b <;> first | (rw [cost_join, cost_join]; omega) | simp

/-- Separating two segments changes only the two boundary terms. -/
theorem cost_cut_le {w : α → α → ℕ} (h : SwapBudget w) (a b : List α) :
    cost w a + cost w b ≤ cost w (a ++ b) + 1 := by
  cases a with
  | nil => simp [cost]
  | cons x xs =>
    cases b with
    | nil => simp [cost]
    | cons y ys =>
      rw [cost_join, cost_cons, cost_cons]
      have := h (xs.getLastD x) (ys.getLastD y) x y
      omega

end Word

open SimpleGraph
open scoped List

variable {V : Type*} {G : SimpleGraph V}

/-- A named, directed, nonempty closed edge-simple trail (an orbit with a base point). -/
structure Tour (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  circuit : walk.IsCircuit

namespace Tour

/-- The two-step charge at a transition `x → v → y` compares `x` to `y`. -/
def turn [LinearOrder V] (d e : G.Dart) : ℕ := Word.down d.fst e.snd

def descents [LinearOrder V] (t : Tour G) : ℕ := Word.cost turn t.walk.darts

/-- The old cyclic word is `a b c`, the new ones are `b` and `c a`.
Both new walks are nonempty. This includes cuts through the old base point. -/
inductive Split : Tour G → Tour G → Tour G → Prop where
  | cut {u v : V} (a : G.Walk u v) (b : G.Walk v v) (c : G.Walk v u)
      (ht : ((a.append b).append c).IsCircuit) (hb : b.IsCircuit)
      (hd : (c.append a).IsCircuit) :
      Split ⟨u, (a.append b).append c, ht⟩ ⟨v, b, hb⟩ ⟨v, c.append a, hd⟩

/-- Any two distinct cyclic occurrences give a split: it suffices that both segments
are nonempty. The edge-simplicity proofs of the two subtrails are derived, not inputs. -/
theorem split_at {u v : V} (a : G.Walk u v) (b : G.Walk v v) (c : G.Walk v u)
    (ht : ((a.append b).append c).IsCircuit) (hb : b ≠ .nil) (hd : c.append a ≠ .nil) :
    ∃ hb' hd', Split ⟨u, (a.append b).append c, ht⟩ ⟨v, b, hb'⟩ ⟨v, c.append a, hd'⟩ := by
  have he := ht.isTrail.edges_nodup
  simp only [Walk.edges_append] at he
  obtain ⟨hab, hc, hdis⟩ := List.nodup_append'.mp he
  obtain ⟨ha, hbnd, _⟩ := List.nodup_append'.mp hab
  have hdn : (c.append a).edges.Nodup := by
    rw [Walk.edges_append]
    exact List.nodup_append'.mpr ⟨hc, ha, fun _ hm ha => hdis (List.mem_append_left _ ha) hm⟩
  exact ⟨⟨⟨hbnd⟩, hb⟩, ⟨⟨hdn⟩, hd⟩, .cut ..⟩

/-- No arbitrary re-partition: the two output dart lists together are a rotation of the input. -/
theorem Split.rotated {t l r : Tour G} (h : Split t l r) :
    List.IsRotated (l.walk.darts ++ r.walk.darts) t.walk.darts := by
  cases h with
  | cut a b c ht hb hd =>
    simp only [Walk.darts_append, List.append_assoc]
    simpa only [List.append_assoc] using
      (List.isRotated_append : (b.darts ++ c.darts) ++ a.darts ~r a.darts ++ (b.darts ++ c.darts))

theorem Split.cost_le {w : G.Dart → G.Dart → ℕ} (hw : Word.SwapBudget w)
    {t l r : Tour G} (h : Split t l r) :
    Word.cost w l.walk.darts + Word.cost w r.walk.darts ≤ Word.cost w t.walk.darts + 1 := by
  cases h with
  | cut a b c ht hb hd =>
    simp only [Walk.darts_append]
    rw [List.append_assoc, Word.cost_append_comm w a.darts, List.append_assoc]
    exact Word.cost_cut_le hw _ _

theorem Split.descents_le [LinearOrder V] {t l r : Tour G} (h : Split t l r) :
    l.descents + r.descents ≤ t.descents + 1 :=
  h.cost_le (Word.swapBudget_down (fun d : G.Dart => d.fst) (fun d : G.Dart => d.snd))

/-- A nonsimple circuit has a legal split. In fact one can peel off a simple cycle:
the tail, which omits the first dart, is a non-path trail and contains a cycle. -/
theorem exists_split {t : Tour G} (hn : ¬t.walk.IsCycle) :
    ∃ l r, Split t l r ∧ l.walk.IsCycle := by
  obtain ⟨u, p, ht⟩ := t
  change ¬p.IsCycle at hn
  cases p with
  | nil => exact (ht.ne_nil rfl).elim
  | @cons u v _ h p =>
    have hnp : ¬p.IsPath := fun hp => hn ((Walk.cons_isCycle_iff p h).2
      ⟨hp, ((Walk.isTrail_cons _ _).mp ht.isTrail).2⟩)
    have hsub := (ht.isTrail.of_cons.isPath_iff_isSubwalk_imp_not_isCycle).not.mp hnp
    push Not at hsub
    obtain ⟨z, b, ⟨a, c, rfl⟩, hb⟩ := hsub
    let A := a.cons h
    have ht' : ((A.append b).append c).IsCircuit := ht
    obtain ⟨_, _, hs⟩ := split_at A b c ht' hb.ne_nil (by
      intro he
      have he' := congrArg Walk.length he
      simp [A] at he')
    exact ⟨_, _, hs, hb⟩

/-- A legal cut is never possible on a simple cycle. -/
theorem Split.not_isCycle {t l r : Tour G} (h : Split t l r) : ¬t.walk.IsCycle := by
  cases h with
  | cut a b c ht hb hd =>
    intro hs
    have hrot : ((b.append (c.append a)).support.tail).Perm
        (((a.append b).append c).support.tail) := by
      simp only [Walk.tail_support_append, List.append_assoc]
      simpa only [List.append_assoc] using
        (List.isRotated_append (l := b.support.tail ++ c.support.tail) (l' := a.support.tail)).perm
    have hn := hrot.nodup_iff.mpr hs.support_nodup
    rw [Walk.tail_support_append, List.nodup_append'] at hn
    exact hn.2.2 (b.end_mem_tail_support hb.not_nil) ((c.append a).end_mem_tail_support hd.not_nil)

end Tour

/-- A directed transition system in orbit form; edge partition is a separate predicate
so the split theory also works on a partial packing or on a single circuit. -/
abbrev System (G : SimpleGraph V) := List (Tour G)

namespace System

/-- Directed edge inventory, retaining orientation and multiplicity. -/
def darts (T : System G) : Multiset G.Dart := ↑(T.flatMap (fun t => t.walk.darts))

/-- Forget orientation but not multiplicity. -/
def edges (T : System G) : Multiset (Sym2 V) := (darts T).map Dart.edge

/-- Every undirected edge occurs exactly once. -/
def IsPartition [Fintype G.edgeSet] (T : System G) : Prop := edges T = G.edgeFinset.val

def Simple (T : System G) : Prop := ∀ t ∈ T, t.walk.IsCycle

def cost (w : G.Dart → G.Dart → ℕ) (T : System G) : ℕ :=
  (T.map (fun t => Word.cost w t.walk.darts)).sum

def descents [LinearOrder V] (T : System G) : ℕ := cost Tour.turn T

/-- A split of one orbit with the other orbits left untouched. -/
inductive Step : System G → System G → Prop where
  | cut (pre post : System G) {t l r : Tour G} (h : Tour.Split t l r) :
      Step (pre ++ t :: post) (pre ++ l :: r :: post)

theorem Step.length_eq {T U : System G} (h : Step T U) : U.length = T.length + 1 := by
  cases h
  simp
  omega

theorem Step.darts_eq {T U : System G} (h : Step T U) : darts U = darts T := by
  cases h with
  | cut pre post h =>
    have hr := Multiset.coe_eq_coe.mpr h.rotated.perm
    simp only [List.flatMap_append, List.flatMap_cons, darts, ← Multiset.coe_add] at hr ⊢
    simp only [← hr, add_assoc]

theorem Step.cost_le {T U : System G} (h : Step T U) {w : G.Dart → G.Dart → ℕ}
    (hw : Word.SwapBudget w) : cost w U ≤ cost w T + 1 := by
  cases h with
  | cut pre post h =>
    have := h.cost_le hw
    simp only [cost, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

theorem Step.descents_le [LinearOrder V] {T U : System G} (h : Step T U) :
    descents U ≤ descents T + 1 := h.cost_le (Word.swapBudget_down (fun d : G.Dart => d.fst) (fun d : G.Dart => d.snd))

end System
end Descent184

/- ## Two-step descents on simple cyclic words -/

namespace Descent184.Word
variable {α : Type*} [LinearOrder α]

/-- Compare each letter to the one two places later, reading cyclically. -/
def twoStep (l : List α) : ℕ := (List.zipWith down l (l.rotate 2)).sum

/-- Add two on cyclic positions. No nonemptiness instance is needed. -/
def stepTwo {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 2) % n, Nat.mod_lt _ i.pos⟩

def descentPositions (l : List α) : Finset (Fin l.length) :=
  Finset.univ.filter fun i => l.get (stepTwo i) < l.get i

theorem twoStep_eq_card (l : List α) : twoStep l = (descentPositions l).card := by
  have heq : List.zipWith down l (l.rotate 2) =
      List.ofFn (fun i : Fin l.length => down (l.get i) (l.get (stepTwo i))) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp [List.getElem_zipWith, stepTwo]
  simp [twoStep, heq, List.sum_ofFn, down, descentPositions]

private theorem val_stepTwo {n : ℕ} (i : Fin n) (hn : 3 ≤ n) :
    (stepTwo i).val = if i.val + 2 < n then i.val + 2 else i.val + 2 - n := by
  simp only [stepTwo, Fin.val_mk]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Every nonempty class of positions closed under adding two has its own descent:
take its largest letter. -/
theorem exists_descent_in (l : List α) (hl : l.Nodup) (hn : 3 ≤ l.length)
    (s : Finset (Fin l.length)) (hs : s.Nonempty) (hclosed : ∀ i ∈ s, stepTwo i ∈ s) :
    ∃ i ∈ s, i ∈ descentPositions l := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image l.get hs
  refine ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne
    (hmax _ (hclosed i hi)) ?_⟩⟩
  intro he
  have hv := congrArg Fin.val (List.nodup_iff_injective_get.mp hl he)
  rw [val_stepTwo _ hn] at hv
  split_ifs at hv <;> omega

theorem one_le_twoStep (l : List α) (hl : l.Nodup) (hn : 3 ≤ l.length) : 1 ≤ twoStep l := by
  rw [twoStep_eq_card]
  obtain ⟨i, _, hi⟩ := exists_descent_in l hl hn Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun _ _ => Finset.mem_univ _)
  exact Finset.card_pos.mpr ⟨i, hi⟩

/-- For even length the even and odd positions are disjoint, nonempty closed classes. -/
theorem two_le_twoStep_of_even (l : List α) (hl : l.Nodup) (hn : 3 ≤ l.length)
    (heven : Even l.length) : 2 ≤ twoStep l := by
  have find (b : ℕ) (hb : b < 2) : ∃ i ∈ descentPositions l, i.val % 2 = b := by
    let s := Finset.univ.filter (fun i : Fin l.length => i.val % 2 = b)
    have hs : s.Nonempty := ⟨⟨b, by omega⟩, by simp [s, Nat.mod_eq_of_lt hb]⟩
    obtain ⟨i, his, hi⟩ := exists_descent_in l hl hn s hs (by
      intro j hj
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [val_stepTwo j hn]
      obtain ⟨k, hk⟩ := heven
      split_ifs <;> omega)
    exact ⟨i, hi, (Finset.mem_filter.mp his).2⟩
  obtain ⟨i, hi, hi0⟩ := find 0 (by decide)
  obtain ⟨j, hj, hj1⟩ := find 1 (by decide)
  rw [twoStep_eq_card]
  exact Finset.one_lt_card.mpr ⟨i, hi, j, hj, fun h => by rw [h] at hi0; omega⟩

end Descent184.Word

namespace Descent184.Tour
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} [LinearOrder V]

/-- The directed dart cost agrees with cyclic distance-two descents in the vertex word
without its redundant closing vertex. -/
theorem descents_eq_twoStep (t : Tour G) :
    t.descents = Word.twoStep t.walk.support.dropLast := by
  let p := t.walk
  have h : p.darts.map (·.snd) = (p.darts.map (·.fst)).rotate 1 := by
    dsimp [p]
    generalize t.walk = q
    cases q with
    | nil => simp
    | cons h q => simp [Walk.map_fst_darts_append, Walk.cons_map_snd_darts]
  change Word.cost turn p.darts = Word.twoStep p.support.dropLast
  rw [← p.map_fst_darts, Word.twoStep, show 2 = 1 + 1 by decide, ← List.rotate_rotate,
    ← h, ← List.map_rotate, List.zipWith_map]
  rfl

theorem one_le_descents {t : Tour G} (h : t.walk.IsCycle) : 1 ≤ t.descents := by
  rw [descents_eq_twoStep]
  exact Word.one_le_twoStep _ h.nodup_dropLast_support (by simpa using t.circuit.three_le_length)

theorem two_le_descents_of_even {t : Tour G} (h : t.walk.IsCycle) (he : Even t.walk.length) :
    2 ≤ t.descents := by
  rw [descents_eq_twoStep]
  exact Word.two_le_twoStep_of_even _ h.nodup_dropLast_support
    (by simpa using t.circuit.three_le_length) (by simpa using he)

end Descent184.Tour

/- ## Termination and telescoping along an arbitrary run -/

namespace Descent184.System
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- A certificate of exactly `s` successor swaps in single current circuits. -/
inductive Splits : ℕ → System G → System G → Prop where
  | refl (T) : Splits 0 T T
  | cons {s T U C} (step : Step T U) (tail : Splits s U C) : Splits (s+1) T C

theorem Splits.length_eq {s : ℕ} {T U : System G} (h : Splits s T U) :
    U.length = T.length + s := by
  induction h with
  | refl => simp
  | cons h _ ih => have := h.length_eq; omega

theorem Splits.darts_eq {s : ℕ} {T U : System G} (h : Splits s T U) : darts U = darts T := by
  induction h with
  | refl => rfl
  | cons h _ ih => exact ih.trans h.darts_eq

theorem Splits.edges_eq {s : ℕ} {T U : System G} (h : Splits s T U) : edges U = edges T :=
  congrArg (Multiset.map Dart.edge) h.darts_eq

theorem Splits.isPartition [Fintype G.edgeSet] {s : ℕ} {T U : System G} (h : Splits s T U)
    (hp : IsPartition T) : IsPartition U := h.edges_eq.trans hp

theorem Splits.cost_le {s : ℕ} {T U : System G} (h : Splits s T U)
    {w : G.Dart → G.Dart → ℕ} (hw : Word.SwapBudget w) : cost w U ≤ cost w T + s := by
  induction h with
  | refl => simp
  | cons h _ ih => have := h.cost_le hw; omega

theorem Splits.descents_le [LinearOrder V] {s : ℕ} {T U : System G} (h : Splits s T U) :
    descents U ≤ descents T + s :=
  h.cost_le (Word.swapBudget_down (fun d : G.Dart => d.fst) (fun d : G.Dart => d.snd))

theorem length_le_dartCount (T : System G) : T.length ≤ (darts T).card := by
  induction T with
  | nil => simp [darts]
  | cons t T ih =>
    have ht := t.circuit.three_le_length
    simp [darts] at ih ⊢
    omega

/-- A decreasing natural measure for *every* choice of split. -/
theorem Step.decreases {T U : System G} (h : Step T U) :
    (darts U).card - U.length < (darts T).card - T.length := by
  have := length_le_dartCount U
  rw [h.darts_eq] at *
  have := h.length_eq
  omega

theorem exists_step_of_not_simple {T : System G} (hn : ¬Simple T) : ∃ U, Step T U := by
  simp only [Simple, not_forall] at hn
  obtain ⟨t, hm, hn⟩ := hn
  obtain ⟨l, r, hs, _⟩ := Tour.exists_split hn
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
  exact ⟨_, Step.cut pre post hs⟩

/-- A system is simple exactly when the splitting process cannot move. -/
theorem simple_iff_terminal (T : System G) : Simple T ↔ ¬∃ U, Step T U := by
  refine ⟨?_, fun h => by_contra (fun hn => h (exists_step_of_not_simple hn))⟩
  rintro hs ⟨U, step⟩
  cases step with
  | cut pre post h => exact h.not_isCycle (hs _ (by simp))

/-- Every starting system admits a finite completion to simple cycles, including an empty input. -/
theorem finish (T : System G) : ∃ s C, Splits s T C ∧ Simple C := by
  by_cases hs : Simple T
  · exact ⟨0, T, .refl T, hs⟩
  · obtain ⟨U, h⟩ := exists_step_of_not_simple hs
    obtain ⟨s, C, hC, hsimple⟩ := finish U
    exact ⟨s+1, C, .cons h hC, hsimple⟩
termination_by (darts T).card - T.length
decreasing_by exact h.decreases

end Descent184.System

namespace Descent184.System
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- List all incoming/outgoing dart pairs, including a closing pair per circuit. -/
def passages (T : System G) : List (G.Dart × G.Dart) :=
  T.flatMap fun t => t.walk.darts.zip (t.walk.darts.rotate 1)

theorem cost_eq_sum_passages (w : G.Dart → G.Dart → ℕ) (T : System G) :
    cost w T = ((passages T).map (Function.uncurry w)).sum := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [cost, List.map_cons, List.sum_cons, passages, List.flatMap_cons,
      List.map_append, List.sum_append, List.map_uncurry_zip_eq_zipWith, Word.cost] at ih ⊢
    rw [ih]

variable [LinearOrder V]

/-- Vertices at which descents occur, with multiplicity. `Nodup` is precisely the
interface for an initializer with at most one descending transition per vertex. -/
def descentCenters (T : System G) : List V :=
  ((passages T).filter fun (d, e) => decide (e.snd < d.fst)).map fun p => p.1.snd

theorem length_descentCenters (T : System G) : (descentCenters T).length = descents T := by
  rw [descents, cost_eq_sum_passages]
  simp only [descentCenters, List.length_map]
  generalize passages T = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨d, e⟩ := p
    by_cases h : e.snd < d.fst <;>
      simp [h, Tour.turn, Word.down, Function.uncurry, ih, Nat.add_comm]

theorem descents_le_card_of_nodup [Fintype V] {T : System G} (h : (descentCenters T).Nodup) :
    descents T ≤ Fintype.card V := length_descentCenters T ▸ h.length_le_card

end Descent184.System

namespace Descent184.Tour
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} [LinearOrder V]

/-- Only used on simple output cycles: odd length and *exactly one* cyclic two-step descent. -/
def Bad (t : Tour G) : Prop := Odd t.walk.length ∧ t.descents = 1

instance (t : Tour G) : Decidable t.Bad := inferInstanceAs (Decidable (_ ∧ _))

/-- One descent on a simple cycle forces odd length. -/
theorem bad_iff_one {t : Tour G} (h : t.walk.IsCycle) : t.Bad ↔ t.descents = 1 := by
  refine ⟨And.right, fun hd => ⟨Nat.not_even_iff_odd.mp ?_, hd⟩⟩
  intro he
  have := two_le_descents_of_even h he
  omega

end Descent184.Tour

namespace Descent184.System
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} [LinearOrder V]

/-- Number of bad members of this list, counted by occurrence. -/
def badCount (C : System G) : ℕ := C.countP (fun t => decide t.Bad)

/-- The two-step lower budget, charging an exception only for a one-descent odd cycle. -/
theorem Simple.lower_bound {C : System G} (h : Simple C) :
    2 * C.length ≤ descents C + badCount C := by
  induction C with
  | nil => simp [descents, cost, badCount]
  | cons t C ih =>
    have ht : t.walk.IsCycle := h t (by simp)
    have htail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hpos := Tour.one_le_descents ht
    change 2 * (C.length + 1) ≤ (t.descents + descents C) + badCount (t :: C)
    rw [badCount, List.countP_cons]
    change 2 * (C.length + 1) ≤ (t.descents + descents C) +
      (badCount C + if decide t.Bad = true then 1 else 0)
    by_cases hb : t.Bad
    · simp [hb]; omega
    · have := (Tour.bad_iff_one ht).not.mp hb
      simp [hb]; omega

/-- The sharp telescope for any completion: `k + p ≤ D₀ + #bad`.
No restriction on how split locations were chosen. -/
theorem Splits.count_bound {s : ℕ} {T C : System G} (h : Splits s T C) (hc : Simple C) :
    C.length + T.length ≤ descents T + badCount C := by
  have := h.length_eq
  have := h.descents_le
  have := hc.lower_bound
  omega

/-- The partition version with an arbitrary externally supplied initial budget `n`. -/
theorem decompose_of_budget [Fintype G.edgeSet] (T : System G) (hp : IsPartition T)
    {n : ℕ} (h₀ : descents T ≤ n) :
    ∃ s C, Splits s T C ∧ Simple C ∧ IsPartition C ∧ C.length + T.length ≤ n + badCount C := by
  obtain ⟨s, C, h, hc⟩ := finish T
  exact ⟨s, C, h, hc, h.isPartition hp, (h.count_bound hc).trans (Nat.add_le_add_right h₀ _)⟩

/-- In particular a bipartite input has no bad output cycles. -/
theorem badCount_eq_zero_of_two_colorable (hG : G.Colorable 2) (C : System G) : badCount C = 0 := by
  induction C with
  | nil => rfl
  | cons t C ih =>
    have he := two_colorable_iff_forall_loop_even.mp hG t.base t.walk
    have hb : ¬t.Bad := fun h => Nat.not_even_iff_odd.mpr h.1 he
    simpa [badCount, List.countP_cons, hb] using ih

end Descent184.System

namespace Descent184.System
open SimpleGraph
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- From the initializer's one-descent-per-vertex certificate to an exact partition
with `k + p ≤ |V| + #bad`. Here `#bad` counts only one-descent odd output cycles. -/
theorem decompose_of_one_per_vertex (T : System G) (hp : IsPartition T)
    (h₀ : (descentCenters T).Nodup) :
    ∃ s C, Splits s T C ∧ Simple C ∧ IsPartition C ∧
      C.length + T.length ≤ Fintype.card V + badCount C :=
  decompose_of_budget T hp (descents_le_card_of_nodup h₀)

/-- The no-exceptions specialization for a bipartite graph, from the same initialized input. -/
theorem decompose_bipartite (hG : G.Colorable 2) (T : System G) (hp : IsPartition T)
    (h₀ : descents T ≤ Fintype.card V) :
    ∃ s C, Splits s T C ∧ Simple C ∧ IsPartition C ∧ C.length + T.length ≤ Fintype.card V := by
  obtain ⟨s, C, hr, hs, hpart, hk⟩ := decompose_of_budget T hp h₀
  exact ⟨s, C, hr, hs, hpart, by simpa [badCount_eq_zero_of_two_colorable hG] using hk⟩

end Descent184.System

/- ## Enumerating a raw successor permutation -/

namespace Descent184.PermOrbits
open Equiv.Perm
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Shifting the orbit word is literally applying the successor to every entry. -/
theorem rotate_toList (σ : Equiv.Perm E) (e : E) :
    (σ.toList e).rotate 1 = (σ.toList e).map σ := by
  rw [← List.pmap_next_eq_rotate_one (l := σ.toList e) (σ.nodup_toList e)]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [List.getElem_pmap, next_toList_eq_apply]

/-- One representative per nontrivial cycle factor. No canonical base point is needed. -/
noncomputable def root {σ : Equiv.Perm E} (c : σ.cycleFactorsFinset) : E :=
  ((mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support).choose

theorem root_mem {σ : Equiv.Perm E} (c : σ.cycleFactorsFinset) : root c ∈ c.val.support :=
  ((mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support).choose_spec

theorem mem_word_iff {σ : Equiv.Perm E} (c : σ.cycleFactorsFinset) (e : E) :
    e ∈ σ.toList (root c) ↔ c.val = σ.cycleOf e := by
  rw [σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.prop,
    cycle_is_cycleOf (root_mem c) c.prop, mem_support_cycleOf_iff, mem_toList_iff]

/-- Enumeration of the cycles of a fixed-point-free permutation lists every letter once. -/
theorem flatten_perm (σ : Equiv.Perm E) (hσ : ∀ e, σ e ≠ e) :
    ((Finset.univ : Finset σ.cycleFactorsFinset).toList.flatMap
      (fun c => σ.toList (root c))).Perm (Finset.univ : Finset E).toList := by
  let I := (Finset.univ : Finset σ.cycleFactorsFinset)
  apply (List.perm_ext_iff_of_nodup (List.nodup_flatMap.mpr ⟨fun _ _ => σ.nodup_toList _,
    I.nodup_toList.imp (fun {c d} h e hc hd => h (Subtype.ext
      (((mem_word_iff c e).mp hc).trans ((mem_word_iff d e).mp hd).symm)))⟩)
    Finset.univ.nodup_toList).mpr
  intro e
  simp only [I, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
  exact ⟨⟨σ.cycleOf e, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hσ e))⟩,
    (mem_word_iff _ _).mpr rfl⟩

end Descent184.PermOrbits

namespace Descent184.Tour
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Construct a native closed trail from a nonempty cyclic list of directed edges.
The matching condition compares heads to the rotated list of tails, including closure. -/
def ofDarts (ds : List G.Dart) (hne : ds ≠ []) (hn : (ds.map Dart.edge).Nodup)
    (link : ds.map (·.snd) = (ds.map (·.fst)).rotate 1) : Tour G := by
  have hchain : ds.IsChain G.DartAdj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi₀ : i < (ds.map (·.snd)).length := by simp; omega
    have h := List.getElem_of_eq link hi₀
    simpa [SimpleGraph.DartAdj, List.getElem_rotate, Nat.mod_eq_of_lt hi] using h
  have hclose : (ds.getLast hne).snd = (ds.head hne).fst := by
    have h := congrArg List.getLast? link
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hne] at h
    cases ds with
    | nil => contradiction
    | cons d l => simpa using h
  let p := (Walk.ofDarts ds hne hchain).copy rfl hclose
  have hed : p.darts = ds := by simp [p]
  exact ⟨_, p, ⟨⟨by rwa [Walk.edges, hed]⟩, fun h => hne (hed ▸ h ▸ rfl)⟩⟩

@[simp] theorem darts_ofDarts (ds : List G.Dart) (hne hn link) :
    (ofDarts ds hne hn link).walk.darts = ds := by simp [ofDarts]

end Descent184.Tour

namespace Descent184
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Raw transition data. Choose one direction for each actual undirected edge and
match incoming to outgoing darts bijectively. No orbit/partition certificate is required. -/
structure Transition (G : SimpleGraph V) where
  dir : G.edgeSet → G.Dart
  edge_dir : ∀ e, (dir e).edge = e.val
  succ : Equiv.Perm G.edgeSet
  link : ∀ e, (dir e).snd = (dir (succ e)).fst

namespace Transition

variable (S : Transition G)

theorem no_fixed (e : G.edgeSet) : S.succ e ≠ e := by
  intro he
  exact (S.dir e).snd_ne_fst (by simpa only [he] using S.link e)

variable [Fintype G.edgeSet] [DecidableEq G.edgeSet]

noncomputable def orbitTour (e : G.edgeSet) : Tour G :=
  Tour.ofDarts ((S.succ.toList e).map S.dir) (by
    simp only [ne_eq, List.map_eq_nil_iff, Equiv.Perm.toList_eq_nil_iff, not_not]
    exact Equiv.Perm.mem_support.mpr (S.no_fixed e)) (by
    simp only [List.map_map, Function.comp_def, S.edge_dir]
    exact (S.succ.nodup_toList e).map Subtype.val_injective) (by
    simp only [List.map_map, ← List.map_rotate, PermOrbits.rotate_toList, Function.comp_def, S.link])

@[simp] theorem darts_orbitTour (e : G.edgeSet) :
    (S.orbitTour e).walk.darts = (S.succ.toList e).map S.dir := Tour.darts_ofDarts ..

private theorem pairs_orbitTour (e : G.edgeSet) :
    (S.orbitTour e).walk.darts.zip ((S.orbitTour e).walk.darts.rotate 1) =
      (S.succ.toList e).map (fun a => (S.dir a, S.dir (S.succ a))) := by
  rw [S.darts_orbitTour, ← List.map_rotate, PermOrbits.rotate_toList, List.map_map]
  change List.zipWith Prod.mk _ _ = _
  rw [List.zipWith_map, List.zipWith_self]
  rfl

/-- Enumerate the raw successor orbits once, in arbitrary order and with arbitrary roots. -/
noncomputable def asSystem : System G :=
  (Finset.univ : Finset S.succ.cycleFactorsFinset).toList.map
    fun c => S.orbitTour (PermOrbits.root c)

@[simp] theorem length_asSystem : S.asSystem.length = S.succ.cycleFactorsFinset.card := by
  simp [asSystem]

theorem darts_asSystem : System.darts S.asSystem =
    (Finset.univ : Finset G.edgeSet).val.map S.dir := by
  rw [← Finset.coe_toList, Multiset.map_coe]
  apply Multiset.coe_eq_coe.mpr
  simpa only [asSystem, List.flatMap_map, darts_orbitTour, List.map_flatMap] using
    (PermOrbits.flatten_perm S.succ S.no_fixed).map S.dir

theorem isPartition_asSystem : System.IsPartition S.asSystem := by
  rw [System.IsPartition, System.edges, S.darts_asSystem, Multiset.map_map]
  simp only [Function.comp_def, S.edge_dir]
  rfl

/-- The converted walks have precisely the original successor pairs, not merely the right edges. -/
theorem passages_asSystem : (System.passages S.asSystem).Perm
    ((Finset.univ : Finset G.edgeSet).toList.map (fun a => (S.dir a, S.dir (S.succ a)))) := by
  simpa only [System.passages, asSystem, List.flatMap_map, pairs_orbitTour, List.map_flatMap] using
    (PermOrbits.flatten_perm S.succ S.no_fixed).map (fun a => (S.dir a, S.dir (S.succ a)))

theorem cost_asSystem (w : G.Dart → G.Dart → ℕ) :
    System.cost w S.asSystem = ∑ e, w (S.dir e) (S.dir (S.succ e)) := by
  rw [System.cost_eq_sum_passages, ← Finset.sum_map_toList]
  simpa only [List.map_map, Function.comp_def, Function.uncurry] using
    (S.passages_asSystem.map (Function.uncurry w)).sum_eq

variable [LinearOrder V]

/-- Main raw-permutation entry point. The only budget input is a bound on an explicit
sum over incoming edges. For arbitrary starting data take `n` equal to that sum. -/
theorem decompose {n : ℕ} (h₀ : (∑ e, Tour.turn (S.dir e) (S.dir (S.succ e))) ≤ n) :
    ∃ s C, System.Splits s S.asSystem C ∧ System.Simple C ∧ System.IsPartition C ∧
      C.length + S.succ.cycleFactorsFinset.card ≤ n + System.badCount C := by
  simpa only [S.length_asSystem] using System.decompose_of_budget S.asSystem S.isPartition_asSystem
    (by simpa only [System.descents, S.cost_asSystem] using h₀)

/-- At most one descending arrival per vertex, expressed directly on the raw permutation. -/
def OnePerVertex : Prop := Set.InjOn (fun e => (S.dir e).snd)
  {e | (S.dir (S.succ e)).snd < (S.dir e).fst}

/-- The graph-size bound, including for disconnected graphs or graphs without edges. -/
theorem decompose_of_one_per_vertex [Fintype V] (h₀ : S.OnePerVertex) :
    ∃ s C, System.Splits s S.asSystem C ∧ System.Simple C ∧ System.IsPartition C ∧
      C.length + S.succ.cycleFactorsFinset.card ≤ Fintype.card V + System.badCount C := by
  apply S.decompose
  let A := Finset.univ.filter (fun e => (S.dir (S.succ e)).snd < (S.dir e).fst)
  have hi : Set.InjOn (fun e => (S.dir e).snd) (A : Set G.edgeSet) := by
    simpa [A, OnePerVertex] using h₀
  calc
    _ = A.card := by simp [Tour.turn, Word.down, A]
    _ = (A.image (fun e => (S.dir e).snd)).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_univ _

end Transition
end Descent184

/- ## Export to the Formal Conjectures subgraph interface -/

namespace Descent184.System
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Forget roots, directions and listing order, taking the actual walk subgraphs. -/
noncomputable def subgraphs (T : System G) : Finset G.Subgraph := by
  classical exact (T.map (fun t => t.walk.toSubgraph)).toFinset

private theorem partition_flat [Fintype G.edgeSet] {T : System G} (h : IsPartition T) :
    (↑(T.flatMap (fun t => t.walk.edges)) : Multiset _) = G.edgeFinset.val := by
  simpa only [IsPartition, edges, darts, Multiset.map_coe, List.map_flatMap, Walk.edges] using h

/-- Exact multiset coverage implies a decomposition in the project's `IsDecomposition`
sense. Forgetting directions does not identify two pieces, since each contains an edge. -/
theorem IsPartition.export_subgraphs [Fintype G.edgeSet] {T : System G} (hp : IsPartition T) :
    G.IsDecomposition (subgraphs T) ∧ (subgraphs T).card = T.length := by
  classical
  let L := T.map (fun t => t.walk.toSubgraph)
  let R := fun H K : G.Subgraph => Disjoint H.edgeSet K.edgeSet
  have he := partition_flat hp
  have hnd : (T.flatMap (fun t => t.walk.edges)).Nodup :=
    Multiset.coe_nodup.mp (he.symm ▸ G.edgeFinset.nodup)
  have hpair : L.Pairwise R := List.pairwise_map.mpr <|
    (List.nodup_flatMap.mp hnd).2.imp (fun {x y} h => Set.disjoint_left.mpr fun _ hx hy =>
      List.disjoint_left.mp h (x.walk.mem_edges_toSubgraph.mp hx) (y.walk.mem_edges_toSubgraph.mp hy))
  let : Std.Symm R := ⟨fun _ _ h => Disjoint.symm h⟩
  change G.IsDecomposition L.toFinset ∧ L.toFinset.card = T.length
  refine ⟨⟨fun H hH K hK hne => hpair.forall (List.mem_toFinset.mp hH) (List.mem_toFinset.mp hK) hne, ?_⟩, ?_⟩
  · ext e
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨H, _, h⟩ => H.edgeSet_subset h, fun h => ?_⟩
    have hf : e ∈ T.flatMap (fun t => t.walk.edges) :=
      Multiset.mem_coe.mp (he.symm ▸ (mem_edgeFinset.mpr h : e ∈ G.edgeFinset))
    obtain ⟨t, ht, hed⟩ := List.mem_flatMap.mp hf
    exact ⟨_, List.mem_toFinset.mpr (List.mem_map_of_mem ht), t.walk.mem_edges_toSubgraph.mpr hed⟩
  · have hL : L.Nodup := hpair.imp_of_mem fun {H K} hH _ hd hHK => by
      subst K
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hH
      obtain ⟨e, h⟩ := t.walk.edges.exists_mem_of_ne_nil (Walk.edges_eq_nil.not.mpr t.circuit.not_nil)
      have hm := t.walk.mem_edges_toSubgraph.mpr h
      exact Set.disjoint_left.mp hd hm hm
    simpa [L] using List.toFinset_card_of_nodup hL

open scoped Classical in
/-- For simple outputs the exported subgraphs on their *own vertices* are connected
and 2-regular (as opposed to the spanning graph, which can have isolated vertices). -/
theorem Simple.subgraphs_connected_regular [Fintype V] {T : System G} (hs : Simple T)
    {H : G.Subgraph} (hH : H ∈ subgraphs T) : H.coe.Connected ∧ H.coe.IsRegularOfDegree 2 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hH)
  refine ⟨t.walk.toSubgraph_connected.coe, fun v => ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact (hs t ht).ncard_neighborSet_toSubgraph_eq_two (t.walk.mem_verts_toSubgraph.mp v.prop)

end Descent184.System

namespace Descent184.Transition
open SimpleGraph Descent184.System
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
variable [Fintype G.edgeSet] [DecidableEq G.edgeSet]

open scoped Classical in
/-- End-to-end undirected export. The witness still includes the directed cycles and
their split certificate since badness depends on the direction and vertex order. -/
theorem decompose_subgraphs_of_one_per_vertex (S : Transition G) (h₀ : S.OnePerVertex) :
    ∃ s C, Splits s S.asSystem C ∧ Simple C ∧ G.IsDecomposition (subgraphs C) ∧
      (∀ H ∈ subgraphs C, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      (subgraphs C).card + S.succ.cycleFactorsFinset.card ≤ Fintype.card V + badCount C := by
  obtain ⟨s, C, h, hs, hp, hb⟩ := S.decompose_of_one_per_vertex h₀
  obtain ⟨hD, hcard⟩ := hp.export_subgraphs
  exact ⟨s, C, h, hs, hD, fun _ => hs.subgraphs_connected_regular, hcard.symm ▸ hb⟩

end Descent184.Transition
