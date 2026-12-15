import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Paths are stored as lists of vertices. A packing records two multisets: its edges,
and its ends. In particular a singleton vertex is permitted, with two ends.
-/

namespace Erdos583
open SimpleGraph
variable {V : Type*}

/-- The multiset of successive edges in a list. -/
def links : List V → Multiset (Sym2 V)
  | [] => 0
  | [_] => 0
  | a :: b :: L => s(a,b) ::ₘ links (b :: L)

@[simp] theorem links_nil : links ([] : List V) = 0 := by rw [links]
@[simp] theorem links_one (a : V) : links [a] = 0 := by rw [links]
@[simp] theorem links_cons (a b : V) (L : List V) :
    links (a :: b :: L) = s(a,b) ::ₘ links (b :: L) := by rw [links]

variable {L M : List V} {a b c d y : V}

theorem links_join (L M : List V) (a : V) :
    links (L ++ a :: M) = links (L ++ [a]) + links (a :: M) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    cases L with
    | nil => simp
    | cons c L => simp only [List.cons_append, links_cons, Multiset.cons_add] at *; rw [ih]

theorem links_reverse (L : List V) : links L.reverse = links L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        links_join, ← List.reverse_cons, ih, links_cons, links_cons, links_one,
        Sym2.eq_swap (a := b), Multiset.add_cons, add_zero]

/-- A simple path with endpoints `a` and `b`. -/
structure Line (a b : V) (L : List V) : Prop where
  nd : L.Nodup
  fst : L.head? = some a
  lst : L.getLast? = some b

namespace Line

theorem reverse (h : Line a b L) : Line b a L.reverse :=
  ⟨List.nodup_reverse.mpr h.nd, by simpa using h.lst, by simpa using h.fst⟩

theorem point (a : V) : Line a a [a] := by constructor <;> simp

theorem edge (h : a ≠ b) : Line a b [a,b] := by constructor <;> simp [h]

theorem prepend (h : Line a b L) (hc : c ∉ L) : Line c b (c :: L) := by
  obtain ⟨K, rfl⟩ := List.head?_eq_some_iff.mp h.fst
  exact ⟨List.nodup_cons.mpr ⟨hc,h.nd⟩, rfl, (List.getLast?_cons_cons).trans h.lst⟩

theorem links_prepend (h : Line a b L) (c : V) : links (c :: L) = s(c,a) ::ₘ links L := by
  obtain ⟨K, rfl⟩ := List.head?_eq_some_iff.mp h.fst
  rw [links_cons]

theorem snoc (h : Line a b L) (hc : c ∉ L) : Line a c (L ++ [c]) := by
  simpa using (h.reverse.prepend (c := c) (by simpa using hc)).reverse

theorem links_snoc (h : Line a b L) (c : V) : links (L ++ [c]) = s(c,b) ::ₘ links L := by
  rw [← links_reverse, List.reverse_append, List.reverse_singleton, List.singleton_append,
    h.reverse.links_prepend, links_reverse]

theorem walkOf (h : Line a b L) (G : SimpleGraph V) (hs : ∀ e ∈ links L, e ∈ G.edgeSet) :
    ∃ p : G.Walk a b, p.support = L ∧ (∀ e, e ∈ p.edges ↔ e ∈ links L) := by
  induction L generalizing a with
  | nil => cases h.fst
  | cons x L ih =>
    have hx : x = a := Option.some.inj h.fst
    subst x
    cases L with
    | nil =>
      have hab : a = b := Option.some.inj h.lst
      subst b
      exact ⟨.nil, rfl, by simp⟩
    | cons z L =>
      rw [links_cons] at hs
      have hadj := (G.mem_edgeSet).mp (hs _ (Multiset.mem_cons_self _ _))
      have h' : Line z b (z :: L) :=
        ⟨(List.nodup_cons.mp h.nd).2, rfl, List.getLast?_cons_cons.symm.trans h.lst⟩
      obtain ⟨p, hp, he⟩ := ih h' fun e em => hs _ (Multiset.mem_cons_of_mem em)
      exact ⟨.cons hadj p, by simp [hp], by simp [he]⟩

end Line

/-- There is a path partition with edges `E` and end multiplicities `t`. -/
inductive Pack : Multiset (Sym2 V) → Multiset V → Prop where
  | nil : Pack 0 0
  | step {a b : V} {L : List V} {E t} (path : Line a b L) (rest : Pack E t) :
      Pack (links L + E) (a ::ₘ b ::ₘ t)

variable {E F : Multiset (Sym2 V)} {r t : Multiset V}

/-- A path of specified length (counting vertices) at a specified end. -/
def Marked (y : V) (n : ℕ) (E : Multiset (Sym2 V)) (t : Multiset V) : Prop :=
  ∃ (b : V) (L : List V) (F : Multiset (Sym2 V)) (r : Multiset V),
    Line y b L ∧ L.length = n ∧ E = links L + F ∧ t = y ::ₘ b ::ₘ r ∧ Pack F r

namespace Pack

theorem point (h : Pack E t) (x : V) : Pack E (x ::ₘ x ::ₘ t) := by
  simpa using step (Line.point x) h

theorem edge (h : Pack E t) (hab : a ≠ b) : Pack (s(a,b) ::ₘ E) (a ::ₘ b ::ₘ t) := by
  simpa [Multiset.cons_add] using step (Line.edge hab) h

theorem add (h : Pack E t) (h' : Pack F r) : Pack (E + F) (t + r) := by
  induction h with
  | nil => simpa using h'
  | step line _ ih => simpa [add_assoc, Multiset.cons_add] using step line ih

theorem mark_of_mem (h : Pack E t) (hy : y ∈ t) : ∃ n, Marked y n E t := by
  induction h with
  | nil => simp at hy
  | @step a b L E t line rest ih =>
    simp only [Multiset.mem_cons] at hy
    rcases hy with rfl|rfl|hy
    · exact ⟨_, _, _, _, _, line, rfl, rfl, rfl, rest⟩
    · exact ⟨_, _, _, _, _, line.reverse, rfl, by rw [links_reverse],
        Multiset.cons_swap _ _ _, rest⟩
    · obtain ⟨n, c, M, F, r, hM, hlen, rfl, rfl, hr⟩ := ih hy
      exact ⟨n, c, M, _, _, hM, hlen, add_left_comm _ _ _, by
        simp only [← Multiset.singleton_add]; ac_rfl, step line hr⟩

theorem toFamily (h : Pack E t) (G : SimpleGraph V) (hd : E.Nodup)
    (hs : ∀ e ∈ E, e ∈ G.edgeSet) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
      (∀ e, (∃ H ∈ D, e ∈ H.edgeSet) ↔ e ∈ E) ∧ D.card * 2 ≤ t.card := by
  classical
  induction h with
  | nil => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | @step a b L E t hp _ ih =>
    obtain ⟨_, he, hdis⟩ := Multiset.nodup_add.mp hd
    obtain ⟨p, hL, hedges⟩ := hp.walkOf G (fun e hm => hs _ (Multiset.mem_add.mpr (.inl hm)))
    obtain ⟨D, hpath, hpair, hcover, hcard⟩ := ih he (fun e hm => hs _ (Multiset.mem_add.mpr (.inr hm)))
    refine ⟨insert p.toSubgraph D, ?_, ?_, ?_, ?_⟩
    · intro H hH
      rcases Finset.mem_insert.mp hH with rfl|hH
      · exact ⟨a,b,p, p.isPath_def.mpr (hL.symm ▸ hp.nd), rfl⟩
      · exact hpath H hH
    · rw [Finset.coe_insert]
      apply hpair.insert
      intro H hH _
      apply Set.disjoint_left.mpr
      intro e hp hH'
      exact Multiset.disjoint_left.mp hdis ((hedges e).mp ((p.mem_edges_toSubgraph).mp hp))
        ((hcover e).mp ⟨H,hH,hH'⟩)
    · intro e
      simp only [Finset.exists_mem_insert, Walk.mem_edges_toSubgraph, hedges, hcover,
        Multiset.mem_add]
    · have := Finset.card_insert_le p.toSubgraph D
      simp only [Multiset.card_cons]
      omega

theorem solution [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (h : Pack G.edgeFinset.val t) (hc : t.card ≤ Fintype.card V + 1) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨D, hp, hpair, he, hk⟩ := h.toFamily G G.edgeFinset.nodup
    (by intro e hem; exact mem_edgeFinset.mp hem)
  refine ⟨D, hp, ⟨hpair, ?_⟩, ?_⟩
  · ext e
    simpa only [Set.mem_iUnion, exists_prop, Finset.mem_val, mem_edgeFinset] using he e
  · have hn := Nat.le_ceil ((Fintype.card V : ℚ) / 2)
    have h' : (Fintype.card V : ℚ) ≤ (⌈(Fintype.card V : ℚ) / 2⌉₊ : ℚ) * 2 := by linarith
    have : Fintype.card V ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ * 2 := by exact_mod_cast h'
    omega

end Pack
end Erdos583
