import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Splitting a tree and gluing partial copies

We work with finite sets of vertices of a fixed tree `T`. Thus successive cuts
do not change the type of its vertices. A `Piece` records connectedness in the
form of an induction principle starting from its root.
-/

namespace Erdos548

open Finset SimpleGraph

variable {I V : Type*} {T : SimpleGraph I} {G : SimpleGraph V}
  {s a b : Finset I} {r z : I}

/-- The set `s` induces a connected subgraph containing `r`. -/
structure Piece (T : SimpleGraph I) (s : Finset I) (r : I) : Prop where
  root : r ∈ s
  propagate : ∀ P : I → Prop, P r →
    (∀ u ∈ s, ∀ v ∈ s, T.Adj u v → P u → P v) → ∀ v ∈ s, P v

lemma Piece.all [Fintype I] (h : T.Connected) (r : I) : Piece T univ r := by
  refine ⟨mem_univ _, ?_⟩
  intro P hr step v _
  have hv := (reachable_iff_reflTransGen r v).mp (h.preconnected r v)
  induction hv with
  | refl => exact hr
  | tail _ ha ih => exact step _ (mem_univ _) _ (mem_univ _) ha (ih (mem_univ _))

lemma Piece.neighbor (h : Piece T s r) (hs : s ≠ {r}) : ∃ z ∈ s, T.Adj r z := by
  by_contra hno
  apply hs
  have he : ∀ v ∈ s, r = v := h.propagate (fun v => r = v) rfl (by
    intro u _ v hv huv hr
    exact (hno ⟨v, hv, hr ▸ huv⟩).elim)
  ext v
  rw [mem_singleton]
  exact ⟨fun hv => (he v hv).symm, fun hv => hv.symm ▸ h.root⟩

variable [DecidableEq I]

/-- Partition of a piece at the edge from `r` to `z`. -/
structure Cut (T : SimpleGraph I) (s : Finset I) (r z : I) (a b : Finset I) : Prop where
  left : Piece T a r
  right : Piece T b z
  union : a ∪ b = s
  disj : Disjoint a b
  cross : ∀ u ∈ a, ∀ v ∈ b, T.Adj u v → u = r ∧ v = z

lemma Piece.cut (h : Piece T s r) (hT : T.IsAcyclic) (hz : z ∈ s) (he : T.Adj r z) :
    ∃ a b, Cut T s r z a b := by
  classical
  let P := (T.deleteEdges {s(r, z)}).Reachable r
  have hr : P r := Reachable.rfl
  have hn : ¬ P z := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT he)
  have cross : ∀ u v, P u → ¬ P v → T.Adj u v → u = r ∧ v = z := by
    intro u v hu hv huv
    have heq : s(u, v) = s(r, z) := by
      by_contra hne
      exact hv (hu.trans (deleteEdges_adj.mpr ⟨huv, Set.notMem_singleton_iff.mpr hne⟩).reachable)
    rcases Sym2.eq_iff.mp heq with h' | h'
    · exact h'
    · exact (hn (h'.1 ▸ hu)).elim
  let a := s.filter P
  let b := s.filter fun v => ¬ P v
  refine ⟨a, b, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨mem_filter.mpr ⟨h.root, hr⟩, ?_⟩
    intro Q hq step w hw
    have hp : ∀ v ∈ s, P v → Q v := by
      refine h.propagate (fun v => P v → Q v) (fun _ => hq) ?_
      intro u hu v hv huv ih pv
      by_cases pu : P u
      · exact step u (mem_filter.mpr ⟨hu, pu⟩) v (mem_filter.mpr ⟨hv, pv⟩) huv (ih pu)
      · exact (cross v u pv pu huv.symm).1.symm ▸ hq
    exact hp w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  · refine ⟨mem_filter.mpr ⟨hz, hn⟩, ?_⟩
    intro Q hq step w hw
    have hp : ∀ v ∈ s, ¬ P v → Q v := by
      refine h.propagate (fun v => ¬ P v → Q v) (fun hn' => (hn' hr).elim) ?_
      intro u hu v hv huv ih pv
      by_cases pu : P u
      · exact (cross u v pu pv huv).2.symm ▸ hq
      · exact step u (mem_filter.mpr ⟨hu, pu⟩) v (mem_filter.mpr ⟨hv, pv⟩) huv (ih pu)
    exact hp w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  · exact filter_union_filter_not_eq _ _
  · exact disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  · intro u hu v hv
    exact cross u v (mem_filter.mp hu).2 (mem_filter.mp hv).2

lemma Cut.left_lt (c : Cut T s r z a b) : a ⊂ s := by
  rw [← c.union]
  exact (Finset.ssubset_iff_of_subset subset_union_left).mpr
    ⟨z, mem_union_right _ c.right.root, fun hz => disjoint_left.mp c.disj hz c.right.root⟩

lemma Cut.right_lt (c : Cut T s r z a b) : b ⊂ s := by
  rw [← c.union]
  exact (Finset.ssubset_iff_of_subset subset_union_right).mpr
    ⟨r, mem_union_left _ c.left.root, disjoint_left.mp c.disj c.left.root⟩

lemma Cut.card (c : Cut T s r z a b) : s.card = a.card + b.card := by
  rw [← c.union, card_union_of_disjoint c.disj]

section Copies

variable [DecidableEq V] {x y : V} {A B : Finset V}

/-- An injective homomorphism on `s`, with root `r` mapped to `x` and all
other vertices mapped into `A`. Values of the function off `s` are immaterial. -/
def Fits (T : SimpleGraph I) (G : SimpleGraph V) (s : Finset I) (r : I) (x : V)
    (A : Finset V) : Prop :=
  ∃ f : I → V, f r = x ∧ (∀ u ∈ s, f u ∈ insert x A) ∧
    (∀ u ∈ s, ∀ v ∈ s, f u = f v → u = v) ∧
    (∀ u ∈ s, ∀ v ∈ s, T.Adj u v → G.Adj (f u) (f v))

omit [DecidableEq I] in
lemma Fits.mono (h : Fits T G s r x A) (hab : A ⊆ B) : Fits T G s r x B := by
  obtain ⟨f, hr, hf, hinj, hadj⟩ := h
  exact ⟨f, hr, fun u hu => insert_subset_insert x hab (hf u hu), hinj, hadj⟩

omit [DecidableEq I] in
lemma Fits.single (T : SimpleGraph I) (G : SimpleGraph V) (r : I) (x : V) (A : Finset V) :
    Fits T G {r} r x A := by
  refine ⟨fun _ => x, rfl, fun _ _ => mem_insert_self _ _, ?_, ?_⟩
  · exact fun _ hu _ hv _ => (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
  · intro u hu v hv h
    exact (h.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim

omit [DecidableEq I] in
lemma Fits.contained [Fintype I] (h : Fits T G univ r x A) : T.IsContained G := by
  obtain ⟨f, -, -, hinj, hadj⟩ := h
  let e : T →g G := ⟨f, fun {u v} huv => hadj u (mem_univ _) v (mem_univ _) huv⟩
  exact ⟨e.toCopy fun {u v} => hinj u (mem_univ _) v (mem_univ _)⟩

/-- Join two disjoint copies along an edge. -/
lemma Cut.glue (c : Cut T s r z a b) (hxy : G.Adj x y)
    (ha : Fits T G a r x A) (hb : Fits T G b z y B)
    (hd : Disjoint (insert x A) (insert y B)) :
    Fits T G s r x (A ∪ insert y B) := by
  obtain ⟨f, fr, fmem, finj, fadj⟩ := ha
  obtain ⟨g, gz, gmem, ginj, gadj⟩ := hb
  let e := fun u => if u ∈ a then f u else g u
  have ef : ∀ u ∈ a, e u = f u := fun _ hu => if_pos hu
  have eg : ∀ u ∈ b, e u = g u := fun _ hu =>
    if_neg fun hv => disjoint_left.mp c.disj hv hu
  have cases' : ∀ u ∈ s, u ∈ a ∨ u ∈ b := by rw [← c.union]; simp
  have ne : ∀ u ∈ a, ∀ v ∈ b, e u ≠ e v := by
    intro u hu v hv
    rw [ef u hu, eg v hv]
    intro he
    exact disjoint_left.mp hd (fmem u hu) (he.symm ▸ gmem v hv)
  have cross : ∀ u ∈ a, ∀ v ∈ b, T.Adj u v → G.Adj (e u) (e v) := by
    intro u hu v hv huv
    obtain ⟨rfl, rfl⟩ := c.cross u hu v hv huv
    rwa [ef _ hu, eg _ hv, fr, gz]
  refine ⟨e, (ef r c.left.root).trans fr, ?_, ?_, ?_⟩
  · intro u hu
    rcases cases' u hu with h|h
    · rw [ef u h]
      exact insert_subset_insert x subset_union_left (fmem u h)
    · rw [eg u h]
      exact mem_insert_of_mem (mem_union_right _ (gmem u h))
  · intro u hu v hv he
    rcases cases' u hu with h|h <;> rcases cases' v hv with h'|h'
    · exact finj u h v h' (by rwa [ef u h, ef v h'] at he)
    · exact (ne u h v h' he).elim
    · exact (ne v h' u h he.symm).elim
    · exact ginj u h v h' (by rwa [eg u h, eg v h'] at he)
  · intro u hu v hv huv
    rcases cases' u hu with h|h <;> rcases cases' v hv with h'|h'
    · rw [ef u h, ef v h']; exact fadj u h v h' huv
    · exact cross u h v h' huv
    · exact (cross v h' u h huv.symm).symm
    · rw [eg u h, eg v h']; exact gadj u h v h' huv

end Copies

end Erdos548
