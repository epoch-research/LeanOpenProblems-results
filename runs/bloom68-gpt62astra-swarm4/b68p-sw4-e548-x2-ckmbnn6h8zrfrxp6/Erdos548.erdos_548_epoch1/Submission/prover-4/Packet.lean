import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.List
import Mathlib.Tactic
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.TakeWhile
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# An ordered-deck proof of the strict tree embedding bound

An ordered host deck starts with an adjacent pair and continues with all remaining
vertices in some order. To place a child, scan until an available neighbor of
its parent appears. Rerooting the already placed part of the tree gives bijections
of the decks and preserves the multiset of used labels. The law built by leaf
induction tracks a map on each deck; whenever its total cost fits in the deck,
this map is an injective graph homomorphism. Counting all deck costs shows that
such a deck exists at average degree strictly greater than `|V(T)| - 2`.
-/

namespace Erdos548.Packet
open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

/-- A complete ordered host deck with a distinguished initial genuine dart. -/
@[ext] structure Deck (G : SimpleGraph V) where
  x : V
  y : V
  tail : List V
  adj : G.Adj x y
  nodup : (x :: y :: tail).Nodup
  full : ∀ z, z ∈ (x :: y :: tail)

namespace Deck

def word (d : Deck G) := d.x :: d.y :: d.tail

theorem word_injective : Function.Injective (word (G := G)) := by
  intro d e h
  obtain ⟨x,y,l,_,_,_⟩ := d
  obtain ⟨x',y',l',_,_,_⟩ := e
  simpa [word] using h

instance [Fintype V] : Finite (Deck G) :=
  Finite.of_injective (fun d : Deck G => (⟨d.word, d.nodup⟩ : {l : List V // l.Nodup}))
    fun _ _ h => word_injective (congrArg Subtype.val h)

noncomputable instance [Fintype V] : Fintype (Deck G) := Fintype.ofFinite _

def cost (d : Deck G) : ℕ :=
  (d.tail.reverse.takeWhile (fun z => decide (¬G.Adj d.x z))).length + 1

end Deck
end
end Erdos548.Packet


namespace Erdos548.Packet
open SimpleGraph List
open scoped Classical
noncomputable section
variable {A V : Type*} {G : SimpleGraph V}

def Agree (a b : List A) : Prop := a <+: b ∨ b <+: a

namespace Agree
variable {a b c : List A}
theorem symm (h : Agree a b) : Agree b a := Or.symm h
lemma of_le (h : Agree a b) (hl : a.length ≤ b.length) : a <+: b :=
  h.elim id fun hb => hb.eq_of_length_le hl ▸ prefix_rfl
lemma common (h₁ : a <+: c) (h₂ : b <+: c) : Agree a b := prefix_or_prefix_of_prefix h₁ h₂
lemma shorter (h : Agree a b) (hc : c <+: b) : Agree a c :=
  h.elim (fun ha => common ha hc) (fun hb => Or.inr (hc.trans hb))
lemma append_left (l : List A) (h : Agree a b) : Agree (l ++ a) (l ++ b) := by simpa [Agree] using h
end Agree

namespace Deck
lemma perm (d e : Deck G) : d.word.Perm e.word :=
  (perm_ext_iff_of_nodup d.nodup e.nodup).mpr fun z => iff_of_true (d.full z) (e.full z)

lemma length_word [Fintype V] (d : Deck G) : d.word.length = Fintype.card V := by
  have he : d.word.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a => List.mem_toFinset.mpr (d.full a)
  rw [← List.toFinset_card_of_nodup (show d.word.Nodup from d.nodup), he, Finset.card_univ]

lemma length_tail [Fintype V] (d : Deck G) : d.tail.length + 2 = Fintype.card V :=
  d.length_word

def replace (d : Deck G) (x y : V) (l : List V) (adj : G.Adj x y)
    (h : (x::y::l).Perm d.word) : Deck G :=
  ⟨x,y,l,adj,h.nodup_iff.mpr d.nodup, fun z => h.mem_iff.mpr (d.full z)⟩

def swap (d : Deck G) : Deck G := d.replace d.y d.x d.tail d.adj.symm (.swap _ _ _)

def swapping : Deck G ≃ Deck G where
  toFun := swap
  invFun := swap
  left_inv _ := rfl
  right_inv _ := rfl

end Deck
end
end Erdos548.Packet


/-! Scanning the opposite end of an ordinary host deck. Failed keys are the
actual nonneighbor labels. A stopped prefix reveals exactly its holds and endpoint. -/
namespace Erdos548.Packet
open SimpleGraph List
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

@[ext] structure Pass (V : Type*) where
  holds : List V
  z : V

namespace Pass

def keys (a : Pass V) := a.holds ++ [a.z]

def Valid (G : SimpleGraph V) (x : V) (a : Pass V) : Prop :=
  (∀ w ∈ a.holds, ¬G.Adj x w) ∧ G.Adj x a.z

lemma Valid.read {x : V} {a : Pass V} (h : a.Valid G x) (L : List V) :
    (a.keys ++ L).takeWhile (fun w => decide (¬G.Adj x w)) = a.holds ∧
    (a.keys ++ L).dropWhile (fun w => decide (¬G.Adj x w)) = a.z :: L := by
  have hn (w) (hw : w ∈ a.holds) : decide (¬G.Adj x w) = true := by simp [h.1 w hw]
  simp only [keys, List.append_assoc, List.singleton_append, List.takeWhile_append_of_pos hn, List.dropWhile_append_of_pos hn]
  simp [h.2]

lemma unique {x : V} {a b : Pass V} (ha : a.Valid G x) (hb : b.Valid G x)
    {L : List V} (h₁ : a.keys <+: L) (h₂ : b.keys <+: L) : a = b := by
  obtain ⟨l, hl⟩ := h₁; obtain ⟨m, hm⟩ := h₂
  obtain ⟨hA,hA'⟩ := ha.read l; obtain ⟨hB,hB'⟩ := hb.read m
  rw [hl] at hA hA'; rw [hm] at hB hB'
  exact Pass.ext (hA.symm.trans hB) (List.cons.inj (hA'.symm.trans hB')).1

lemma exists_cut (x : V) (l : List V) (h : ∃ w ∈ l, G.Adj x w) :
    ∃ (a : Pass V) (r : List V), a.Valid G x ∧ l = a.keys ++ r := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    by_cases ht : G.Adj x t
    · exact ⟨⟨[],t⟩, l, ⟨by simp, ht⟩, rfl⟩
    · have hl : ∃ w ∈ l, G.Adj x w := by simpa [ht] using h
      obtain ⟨a,r,ha,hr⟩ := ih hl
      refine ⟨⟨t :: a.holds, a.z⟩, r, ⟨?_, ha.2⟩, congrArg (t :: ·) hr⟩
      simpa using And.intro ht ha.1

end Pass

namespace Deck

/-- Every genuine dart has a possible non-backtracking continuation. -/
def CanTurn (G : SimpleGraph V) : Prop := ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ z ≠ y

lemma canTurn_of_degree [Fintype V] [DecidableRel G.Adj] (h : ∀ x, 2 ≤ G.degree x) : CanTurn G := by
  intro x y _
  by_contra! hn
  have hsub : G.neighborFinset x ⊆ {y} := fun z hz => Finset.mem_singleton.mpr (hn z ((G.mem_neighborFinset x z).mp hz))
  have hc := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at hc
  have := h x; omega

structure Cut (d : Deck G) where
  pass : Pass V
  left : List V
  valid : pass.Valid G d.x
  shape : d.tail.reverse = pass.keys ++ left.reverse

noncomputable def cut (h : CanTurn G) (d : Deck G) : Cut d := by
  have ex : ∃ z ∈ d.tail.reverse, G.Adj d.x z := by
    obtain ⟨z,had,hne⟩ := h d.x d.y d.adj
    exact ⟨z, by simpa [had.ne.symm, hne] using d.full z, had⟩
  let H := Pass.exists_cut d.x d.tail.reverse ex
  exact ⟨H.choose, H.choose_spec.choose.reverse, H.choose_spec.choose_spec.1,
    by simpa using H.choose_spec.choose_spec.2⟩

namespace Cut
variable {d : Deck G} (c : Cut d)

lemma tail_eq : d.tail = c.left ++ c.pass.z :: c.pass.holds.reverse := by
  simpa [Pass.keys] using congrArg List.reverse c.shape

lemma left_prefix : c.left <+: d.tail := ⟨_, c.tail_eq.symm⟩

lemma cost_eq : c.pass.keys.length = d.cost := by
  rw [Deck.cost, c.shape, (c.valid.read _).1]; simp [Pass.keys]

/-- Re-root at the newly born edge. From this end the old back packet, with
only its terminal success exchanged, is exactly the first readable packet. -/
def turn : Deck G :=
  let H := c.pass.holds
  let z := c.pass.z
  d.replace d.x z (H ++ d.y :: c.left) c.valid.2 (by
    change (d.x :: z :: (H ++ d.y :: c.left)).Perm (d.x :: d.y :: d.tail)
    rw [c.tail_eq]; apply Perm.cons
    apply Perm.trans ((perm_middle (a := d.y) (l₁ := H) (l₂ := c.left)).cons z)
    apply Perm.trans (Perm.swap _ _ _); apply Perm.cons
    apply Perm.trans (perm_append_comm (l₁ := z :: H) (l₂ := c.left))
    exact Perm.append_left _ ((reverse_perm H).symm.cons z))

lemma turn_injective [Fintype V] (h : CanTurn G) : Function.Injective (fun d : Deck G => (cut h d).turn) := by
  intro d e he
  let c := cut h d; let b := cut h e
  have hx := congrArg Deck.x he; change d.x = e.x at hx
  have hz := congrArg Deck.y he; change c.pass.z = b.pass.z at hz
  have htail := congrArg Deck.tail he
  change c.pass.holds ++ d.y :: c.left = b.pass.holds ++ e.y :: b.left at htail
  let u : Pass V := ⟨c.pass.holds, d.y⟩; let v : Pass V := ⟨b.pass.holds, e.y⟩
  have hu : u.Valid G d.x := ⟨c.valid.1, d.adj⟩
  have hv : v.Valid G d.x := hx ▸ And.intro b.valid.1 e.adj
  have hp : u.keys ++ c.left = v.keys ++ b.left := by simpa [u,v,Pass.keys] using htail
  have hh := Pass.unique hu hv (hp ▸ prefix_append u.keys c.left) (prefix_append v.keys b.left)
  have hH := congrArg Pass.holds hh; have hy := congrArg Pass.z hh
  change c.pass.holds = b.pass.holds at hH; change d.y = e.y at hy
  rw [hH, hy] at htail
  simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at htail
  apply Deck.ext hx hy
  rw [c.tail_eq, b.tail_eq, htail, hz, hH]

end Cut

def turning [Fintype V] (h : CanTurn G) : Deck G ≃ Deck G :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (Cut.turn_injective h))

end Deck
end
end Erdos548.Packet


/-! Root charts: in each chart every host permutation is one row. The trace
in that order is readable up to the budget. A complete trace is a cylinder:
any deck extending it specifies the same decorated assignment. -/
namespace Erdos548.Packet
open SimpleGraph List
open scoped Classical
noncomputable section
variable {S V : Type*} {G : SimpleGraph V}

structure Chart (G : SimpleGraph V) (s : Deck G → S) (x y : S → V) (bag : S → List V) where
  e : Deck G ≃ Deck G
  t : S → List V
  hx : ∀ i, (e i).x = x (s i)
  hy : ∀ i, (e i).y = y (s i)
  same : ∀ i, (x (s i) :: y (s i) :: t (s i)).Perm (bag (s i))
  read : ∀ i, Agree (t (s i)) (e i).tail
  cylinder : ∀ i j, (e j).x = x (s i) → (e j).y = y (s i) → t (s i) <+: (e j).tail → s j = s i

namespace Chart
variable {s : Deck G → S} {x y u v : S → V} {bag : S → List V}

/-- Reversing the role dart changes only its orientation, not its records. -/
def symm (p : Chart G s x y bag) : Chart G s y x bag where
  e := p.e.trans Deck.swapping
  t := p.t
  hx := p.hy
  hy := p.hx
  same i := (Perm.swap _ _ _).trans (p.same i)
  read := p.read
  cylinder i j hx hy := p.cylinder i j hy hx

variable [Fintype V]

def Short (s : Deck G → S) (bag : S → List V) (i : Deck G) := (bag (s i)).length ≤ Fintype.card V

def free (p : Chart G s x y bag) (i : Deck G) := (p.e i).tail.drop (p.t (s i)).length

omit [Fintype V] in
lemma trace_len (p : Chart G s x y bag) (i : Deck G) :
    (p.t (s i)).length + 2 = (bag (s i)).length := (p.same i).length_eq

lemma own (p : Chart G s x y bag) (i : Deck G) (h : Short s bag i) : p.t (s i) <+: (p.e i).tail :=
  (p.read i).of_le (by have := (p.e i).length_tail; have := p.trace_len i; unfold Short at h; omega)

lemma exhausted (p : Chart G s x y bag) (i : Deck G) (h : ¬Short s bag i) : (p.e i).tail <+: p.t (s i) :=
  (p.read i).symm.of_le (by have := (p.e i).length_tail; have := p.trace_len i; unfold Short at h; omega)

lemma split_tail (p : Chart G s x y bag) (i : Deck G) (h : Short s bag i) :
    p.t (s i) ++ p.free i = (p.e i).tail := prefix_iff_eq_append.mp (p.own i h)

lemma split_word (p : Chart G s x y bag) (i : Deck G) (h : Short s bag i) :
    (x (s i) :: y (s i) :: p.t (s i)) ++ p.free i = (p.e i).word := by
  simp [Deck.word, p.hx, p.hy, p.split_tail i h]

lemma free_perm (p : Chart G s x y bag) (q : Chart G s u v bag) (i : Deck G) (h : Short s bag i) :
    (p.free i).Perm (q.free i) := by
  have h₁ := Deck.perm (p.e i) (q.e i)
  rw [← p.split_word i h, ← q.split_word i h] at h₁
  exact (perm_append_left_iff (bag (s i))).mp
    (((p.same i).symm.append_right _).trans (h₁.trans ((q.same i).append_right _)))

/-- At a terminal row of `q`, throw away its arbitrary padding and use the
reversed padding of `p`. Incomplete rows are left alone. -/
def adjust (p : Chart G s x y bag) (q : Chart G s u v bag) (i : Deck G) : Deck G :=
  if h : Short s bag i then
    (q.e i).replace (q.e i).x (q.e i).y (q.t (s i) ++ (p.free i).reverse) (q.e i).adj (by
      change (_ :: _ :: _).Perm (_ :: _ :: _)
      rw [← q.split_tail i h]; apply Perm.cons; apply Perm.cons
      exact ((reverse_perm _).trans (p.free_perm q i h)).append_left _)
  else q.e i

variable (p : Chart G s x y bag) (q : Chart G s u v bag)

@[simp] lemma adjust_x (i : Deck G) : (p.adjust q i).x = u (s i) := by
  unfold adjust; split <;> exact q.hx i
@[simp] lemma adjust_y (i : Deck G) : (p.adjust q i).y = v (s i) := by
  unfold adjust; split <;> exact q.hy i
lemma adjust_t (i : Deck G) (h : Short s bag i) : (p.adjust q i).tail = q.t (s i) ++ (p.free i).reverse := by
  simp [adjust, h, Deck.replace]

lemma adjust_state (i : Deck G) : s (q.e.symm (p.adjust q i)) = s i := by
  by_cases h : Short s bag i
  · apply q.cylinder
    · simp
    · simp
    · rw [Equiv.apply_symm_apply, p.adjust_t q i h]; exact prefix_append ..
  · simp [adjust, h]

lemma adjust_injective : Function.Injective (p.adjust q) := by
  intro i j hij
  have hs : s i = s j := (p.adjust_state q i).symm.trans ((congrArg (fun d => s (q.e.symm d)) hij).trans (p.adjust_state q j))
  by_cases h : Short s bag i
  · have h' : Short s bag j := by simpa only [Short, ← hs] using h
    have eqt := congrArg Deck.tail hij
    rw [p.adjust_t q i h, p.adjust_t q j h', hs] at eqt
    have eqf : p.free i = p.free j := by simpa using eqt
    apply p.e.injective
    apply Deck.ext
    · simp only [p.hx, hs]
    · simp only [p.hy, hs]
    · rw [← p.split_tail i h, ← p.split_tail j h', hs, eqf]
  · have h' : ¬ Short s bag j := by simpa only [Short, ← hs] using h
    apply q.e.injective; simpa only [adjust, dif_neg h, dif_neg h'] using hij

def adjusted : Deck G ≃ Deck G := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (p.adjust_injective q))

end Chart
end
end Erdos548.Packet


/-! Install a new packet simultaneously in every root chart. -/
namespace Erdos548.Packet
open SimpleGraph List
open scoped Classical
noncomputable section
variable {S V : Type*} {G : SimpleGraph V} [Fintype V]
variable {s : Deck G → S} {x y u v : S → V} {bag : S → List V}

namespace Chart

variable (p : Chart G s x y bag) (h : Deck.CanTurn G)

def next (i : Deck G) := (Deck.cut h (p.e i)).pass

def extended (i : Deck G) := (s i, p.next h i)

def extendedBag (bag : S → List V) (w : S × Pass V) := bag w.1 ++ w.2.keys

omit [Fintype V] in
lemma next_valid (i : Deck G) : (p.next h i).Valid G (x (s i)) :=
  p.hx i ▸ (Deck.cut h (p.e i)).valid

omit [Fintype V] in
lemma next_pref (i : Deck G) : (p.next h i).keys <+: (p.e i).tail.reverse :=
  ⟨_, (Deck.cut h (p.e i)).shape.symm⟩

lemma free_rev_prefix (i : Deck G) (hi : Short s bag i) : (p.free i).reverse <+: (p.e i).tail.reverse :=
  ⟨(p.t (s i)).reverse, by rw [← p.split_tail i hi, reverse_append]⟩

/-- An old dart keeps its order with the newborn packet appended. -/
def appendPass (q : Chart G s u v bag) :
    Chart G (p.extended h) (u ∘ Prod.fst) (v ∘ Prod.fst) (extendedBag bag) where
  e := p.adjusted q
  t w := q.t w.1 ++ w.2.keys
  hx := p.adjust_x q
  hy := p.adjust_y q
  same i := (q.same i).append_right _
  read i := by
    change Agree (q.t (s i) ++ (p.next h i).keys) (p.adjust q i).tail
    by_cases hi : Short s bag i
    · rw [p.adjust_t q i hi]
      exact (Agree.common (p.next_pref h i) (p.free_rev_prefix i hi)).append_left _
    · rw [adjust, dif_neg hi]
      exact Or.inr (prefix_append_of_prefix (q.exhausted i hi))
  cylinder i j hx hy ht := by
    change (p.adjust q j).x = u (s i) at hx
    change (p.adjust q j).y = v (s i) at hy
    change q.t (s i) ++ (p.next h i).keys <+: (p.adjust q j).tail at ht
    have hp : q.t (s i) <+: (p.adjust q j).tail := (prefix_append ..).trans ht
    have hs : s j = s i := (p.adjust_state q j).symm.trans (q.cylinder i (q.e.symm (p.adjust q j))
      (by simpa using hx) (by simpa using hy) (by simpa using hp))
    have hi : Short s bag i := by
      unfold Short; have := q.trace_len i; have := hp.length_le; have := (p.adjust q j).length_tail; omega
    have hj : Short s bag j := by simpa only [Short, hs] using hi
    rw [p.adjust_t q j hj, hs, prefix_append_right_inj] at ht
    apply Prod.ext hs
    exact Pass.unique (hs ▸ p.next_valid h j) (p.next_valid h i) (p.next_pref h j) (ht.trans (p.free_rev_prefix j hj))

omit [Fintype V] in
private lemma new_perm (x y : V) (t : List V) (a : Pass V) :
    (x :: a.z :: (a.holds ++ y :: t)).Perm ((x :: y :: t) ++ a.keys) := by
  rw [List.perm_iff_count]; intro w
  simp [List.count_cons, Pass.keys, Nat.add_comm, Nat.add_left_comm]

/-- The new dart reads the swapped initial packet, then the old order. -/
def turnPass : Chart G (p.extended h) (x ∘ Prod.fst) (fun w => w.2.z) (extendedBag bag) where
  e := p.e.trans (Deck.turning h)
  t w := w.2.holds ++ y w.1 :: p.t w.1
  hx := p.hx
  hy _ := rfl
  same i := (new_perm _ _ _ _).trans ((p.same i).append_right _)
  read i := by
    let c := Deck.cut h (p.e i)
    change Agree (c.pass.holds ++ y (s i) :: p.t (s i)) (c.pass.holds ++ (p.e i).y :: c.left)
    rw [p.hy]; apply Agree.append_left
    exact (p.read i).shorter c.left_prefix |>.elim (fun h => Or.inl ((prefix_cons_inj _).mpr h))
      (fun h => Or.inr ((prefix_cons_inj _).mpr h))
  cylinder i j hx hz ht := by
    let c := Deck.cut h (p.e i); let b := Deck.cut h (p.e j)
    change (p.e j).x = x (s i) at hx
    change b.pass.z = c.pass.z at hz
    change c.pass.holds ++ y (s i) :: p.t (s i) <+: b.pass.holds ++ (p.e j).y :: b.left at ht
    let U : Pass V := ⟨c.pass.holds, y (s i)⟩
    let B : Pass V := ⟨b.pass.holds, (p.e j).y⟩
    have hu : U.Valid G (x (s i)) := by
      rw [← p.hx]; exact ⟨c.valid.1, by change G.Adj (p.e i).x (y (s i)); rw [← p.hy]; exact (p.e i).adj⟩
    have hb : B.Valid G (x (s i)) := hx ▸ And.intro b.valid.1 (p.e j).adj
    have hrest : U.keys ++ p.t (s i) <+: B.keys ++ b.left := by simpa [U,B,Pass.keys] using ht
    have hUB := Pass.unique hu hb ((prefix_append ..).trans hrest) (prefix_append ..)
    have hy := congrArg Pass.z hUB; change y (s i) = (p.e j).y at hy
    have hH := congrArg Pass.holds hUB; change c.pass.holds = b.pass.holds at hH
    rw [hUB, prefix_append_right_inj] at hrest
    exact Prod.ext (p.cylinder i j hx hy.symm (hrest.trans b.left_prefix)) (Pass.ext hH.symm hz)

end Chart
end
end Erdos548.Packet


/-! The packet law for a genuine finite tree. Induct by deleting a leaf and
choose as pivot a *genuine* surviving edge incident with its parent. The
base case is one edge (two role vertices), not a single rooted vertex. -/
namespace Erdos548.Packet
open SimpleGraph List Finset
open scoped Classical
noncomputable section
universe u v
variable {W : Type u} {V : Type v} {T : SimpleGraph W} {G : SimpleGraph V}

/-- The full decorated states may include more information than the homomorphism.
Every oriented tree edge is certified by a bijective host-deck chart. -/
structure Law [Fintype W] [Fintype V] (T : SimpleGraph W) (G : SimpleGraph V) where
  State : Type v
  state : Deck G → State
  label : W → State → V
  bag : State → List V
  map_adj : ∀ i u v, T.Adj u v → G.Adj (label u (state i)) (label v (state i))
  mem : ∀ i w, label w (state i) ∈ bag (state i)
  injective : ∀ i, (bag (state i)).Nodup → Function.Injective (fun w => label w (state i))
  root : ∀ u v, T.Adj u v → Nonempty (Chart G state (label u) (label v) bag)
  mass : ∑ i, (bag (state i)).length = 2 * Fintype.card (Deck G) +
    (Fintype.card W - 2) * ∑ i : Deck G, i.cost

variable [Fintype W] [Fintype V]

private def initial (G : SimpleGraph V) : Chart G (fun d => (d.x,d.y)) Prod.fst Prod.snd
    (fun w => [w.1,w.2]) where
  e := Equiv.refl _
  t _ := []
  hx _ := rfl
  hy _ := rfl
  same _ := .refl _
  read _ := Or.inl List.nil_prefix
  cylinder _ _ hx hy _ := Prod.ext hx hy

private theorem law_two (T : SimpleGraph W) (G : SimpleGraph V) (h : Fintype.card W = 2) : Nonempty (Law T G) := by
  obtain ⟨a,b,hab,hu⟩ := (Nat.card_eq_two_iff (α := W)).mp (by simpa only [Nat.card_eq_fintype_card] using h)
  have cover (w : W) : w = a ∨ w = b := by
    have : w ∈ ({a,b} : Set W) := hu ▸ Set.mem_univ w
    simpa using this
  let f (w : W) : V × V → V := if w = a then Prod.fst else Prod.snd
  have fa : f a = Prod.fst := if_pos rfl
  have fb : f b = Prod.snd := if_neg hab.symm
  refine ⟨⟨V × V, fun d => (d.x,d.y), f, fun s => [s.1,s.2], ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i u v huv
    rcases cover u with rfl|rfl <;> rcases cover v with rfl|rfl <;> first | exact (huv.ne rfl).elim | simpa [fa,fb] using i.adj | simpa [fa,fb] using i.adj.symm
  · intro i w; rcases cover w with rfl|rfl <;> simp [fa,fb]
  · intro i _ u v huv
    rcases cover u with rfl|rfl <;> rcases cover v with rfl|rfl <;> first | rfl | exact (i.adj.ne (by simpa [fa,fb] using huv)).elim | exact (i.adj.ne.symm (by simpa [fa,fb] using huv)).elim
  · intro u v huv
    rcases cover u with rfl|rfl <;> rcases cover v with rfl|rfl <;> first | exact (huv.ne rfl).elim | (rw [fa,fb]; exact ⟨initial G⟩) | (rw [fb,fa]; exact ⟨(initial G).symm⟩)
  · simp [h, Nat.mul_comm]

/-- Attach an external leaf at `p`, routed through the old adjacent role `w`. -/
private theorem law_attach (a : W) (p w : ({a}ᶜ : Set W)) (hpw : T.Adj p.val w.val)
    (hleaf : ∀ x : ({a}ᶜ : Set W), T.Adj a x → x = p) (hsize : 2 ≤ Fintype.card ({a}ᶜ : Set W))
    (hm : Deck.CanTurn G) (old : Law (T.induce {a}ᶜ) G) : Nonempty (Law T G) := by
  let R := old.State × Pass V
  let J : Chart G old.state (old.label p) (old.label w) old.bag := (old.root p w hpw).some
  let f (t : W) : R → V := if h : t = a then fun d => d.2.z else (old.label ⟨t,h⟩) ∘ Prod.fst
  have fa : f a = fun d => d.2.z := dif_pos rfl
  have fs (t : ({a}ᶜ : Set W)) : f t = (old.label t) ∘ Prod.fst := dif_neg t.prop
  let σ := J.extended hm
  let B := Chart.extendedBag old.bag
  have pa (i : Deck G) : G.Adj (f p (σ i)) (f a (σ i)) := by
    rw [fa,fs p]; exact (J.next_valid hm i).2
  have num : Fintype.card ({a}ᶜ : Set W) + 1 = Fintype.card W := by
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨a⟩
    simp only [Fintype.card_compl_set, Fintype.card_unique]; omega
  refine ⟨⟨R, σ, f, B, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i u v huv
    by_cases hu : u = a
    · subst u; let v' : ({a}ᶜ : Set W) := ⟨v, huv.ne.symm⟩
      rw [show v = p.val from congrArg Subtype.val (hleaf v' huv)]; exact (pa i).symm
    by_cases hv : v = a
    · subst v; let u' : ({a}ᶜ : Set W) := ⟨u,hu⟩
      rw [show u = p.val from congrArg Subtype.val (hleaf u' huv.symm)]; exact pa i
    rw [fs ⟨u,hu⟩,fs ⟨v,hv⟩]; exact old.map_adj i ⟨u,hu⟩ ⟨v,hv⟩ huv
  · intro i t
    by_cases ht : t = a
    · subst t; rw [fa]; apply List.mem_append_right; exact List.mem_append_right _ (by simp)
    · rw [fs ⟨t,ht⟩]; exact List.mem_append_left _ (old.mem i ⟨t,ht⟩)
  · intro i hn
    change (old.bag (old.state i) ++ (J.next hm i).keys).Nodup at hn
    obtain ⟨ho,_,hd⟩ := List.nodup_append'.mp hn
    have fresh (t : ({a}ᶜ : Set W)) : old.label t (old.state i) ≠ (J.next hm i).z := by
      intro he
      exact hd (old.mem i t) (he ▸ List.mem_append_right _ (List.mem_singleton_self _))
    have hfun : (fun t => f t (σ i)) = (fun t => if h : t = a then (J.next hm i).z else old.label ⟨t,h⟩ (old.state i)) := by
      funext t; by_cases h : t = a <;> simp [f,h,σ,Chart.extended]
    rw [hfun]
    exact Function.Injective.dite (· = a) (f := fun _ => (J.next hm i).z) (f' := fun t => old.label t (old.state i))
      (fun {x y} _ => Subtype.ext (x.property.trans y.property.symm)) (old.injective i ho) (fun he => fresh _ he.symm)
  · intro u v huv
    by_cases hu : u = a
    · subst u
      let v' : ({a}ᶜ : Set W) := ⟨v,huv.ne.symm⟩
      rw [show v = p.val from congrArg Subtype.val (hleaf v' huv), fa, fs p]
      exact ⟨(J.turnPass hm).symm⟩
    by_cases hv : v = a
    · subst v
      let u' : ({a}ᶜ : Set W) := ⟨u,hu⟩
      rw [show u = p.val from congrArg Subtype.val (hleaf u' huv.symm), fa, fs p]
      exact ⟨J.turnPass hm⟩
    rw [fs ⟨u,hu⟩,fs ⟨v,hv⟩]
    exact ⟨J.appendPass hm (old.root ⟨u,hu⟩ ⟨v,hv⟩ huv).some⟩
  · change ∑ i, (old.bag (old.state i) ++ (J.next hm i).keys).length = _
    have hh (i : Deck G) : (J.next hm i).keys.length = (J.e i).cost := (Deck.cut hm (J.e i)).cost_eq
    simp_rw [List.length_append, hh]; rw [Finset.sum_add_distrib, old.mass, Equiv.sum_comp]
    have hz : Fintype.card W - 2 = (Fintype.card ({a}ᶜ : Set W) - 2) + 1 := by omega
    rw [hz, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- The finite root-independent packet law for all trees with at least one edge. -/
theorem exists_law {W : Type u} {V : Type v} [Fintype W] [Fintype V] (T : SimpleGraph W) (G : SimpleGraph V) (hT : T.IsTree)
    (ht : 2 ≤ Fintype.card W) (hm : Deck.CanTurn G) : Nonempty (Law T G) := by
  classical
  by_cases hh : Fintype.card W = 2
  · exact law_two T G hh
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp ht
  obtain ⟨a,ha⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨b,hab,hub⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  let B : Set W := {a}ᶜ
  have hT' : (T.induce B).IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one ha, hT.isAcyclic.induce B⟩
  have hc : Fintype.card B = Fintype.card W - 1 := by simp only [B,Fintype.card_compl_set,Fintype.card_unique]
  have hsize : 2 ≤ Fintype.card B := by omega
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hsize
  let p : B := ⟨b,hab.ne.symm⟩
  obtain ⟨w,hw⟩ := hT'.connected.preconnected.exists_adj_of_nontrivial p
  exact law_attach a p w hw (fun t h => Subtype.ext (hub t h)) hsize hm
    (exists_law (T.induce B) G hT' hsize hm).some
termination_by Fintype.card W
decreasing_by exact Fintype.card_subtype_lt (x := a) (by simp)

end
end Erdos548.Packet


namespace Erdos548.Packet
open SimpleGraph List Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

/-- A list ordering of all elements of the given finite set. -/
abbrev Arrangement (F : Finset V) := ↥(F.toList.permutations.toFinset)
namespace Arrangement

lemma spec {F : Finset V} (a : Arrangement F) : a.val.Nodup ∧ ∀ z, z ∈ a.val ↔ z ∈ F := by
  have h := List.mem_permutations.mp (List.mem_toFinset.mp a.prop)
  exact ⟨h.nodup_iff.mpr F.nodup_toList, fun z => h.mem_iff.trans Finset.mem_toList⟩

def pack {F : Finset V} (l : List V) (h : l.Nodup) (hm : ∀ z, z ∈ l ↔ z ∈ F) : Arrangement F :=
  ⟨l, List.mem_toFinset.mpr (List.mem_permutations.mpr ((List.perm_ext_iff_of_nodup h F.nodup_toList).mpr
    (fun z => (hm z).trans Finset.mem_toList.symm)))⟩

@[simp] lemma card (F : Finset V) : Fintype.card (Arrangement F) = F.card.factorial := by
  simp only [Arrangement, Fintype.card_coe, List.toFinset_card_of_nodup (List.nodup_permutations _ F.nodup_toList),
    List.length_permutations, Finset.length_toList]

end Arrangement
namespace Deck
variable [Fintype V]

def pool (x y : V) := ((univ : Finset V).erase x).erase y

lemma pool_card {x y : V} (hxy : x ≠ y) : (pool x y).card = Fintype.card V - 2 := by
  simp [pool, Finset.card_erase_of_mem, hxy.symm, Nat.sub_sub]

lemma spec_pool (d : Deck G) (z : V) : z ∈ d.tail ↔ z ∈ pool d.x d.y := by
  obtain ⟨h1,h2⟩ := List.nodup_cons.mp d.nodup
  have h3 := (List.nodup_cons.mp h2).1
  have h4 := d.full z
  simp only [List.mem_cons] at h1 h4
  simp only [pool, Finset.mem_erase, mem_univ, and_true]; grind

def withTail (G : SimpleGraph V) (a : G.Dart) (l : Arrangement (pool a.fst a.snd)) : Deck G :=
  ⟨a.fst,a.snd,l.val,a.adj,by
    obtain ⟨hn,hf⟩ := Arrangement.spec l
    simp [List.nodup_cons, hn, hf, pool, a.adj.ne], by
    intro z; by_cases h₁ : z = a.fst <;> by_cases h₂ : z = a.snd <;> simp [h₁,h₂,(Arrangement.spec l).2, pool]⟩

def dartEquiv (G : SimpleGraph V) : Deck G ≃ Σ a : G.Dart, Arrangement (pool a.fst a.snd) where
  toFun d := ⟨⟨(d.x,d.y),d.adj⟩, Arrangement.pack d.tail d.nodup.tail.tail d.spec_pool⟩
  invFun d := withTail G d.1 d.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_deck (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (Deck G) = 2 * G.edgeFinset.card * (Fintype.card V - 2).factorial := by
  rw [Fintype.card_congr (dartEquiv G), Fintype.card_sigma]
  simp only [Arrangement.card, pool_card (SimpleGraph.Dart.adj _).ne, sum_const, card_univ, Nat.nsmul_eq_mul,
    G.dart_card_eq_twice_card_edges]

end Deck
end
end Erdos548.Packet


/-! Exact cost count. Mark a position j=0,...,number of initial holds in a
scan. Move the original good endpoint immediately after the marked holds.
Reading the first neighbor of the center in the new permutation decodes both
the mark and the original deck. Thus the sum of scan costs is exactly |V|!. -/
namespace Erdos548.Packet
open SimpleGraph List Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
namespace Deck

private def markedPass (d : Deck G) (j : Fin d.cost) : Pass V :=
  ⟨d.tail.reverse.take j.val, d.y⟩
private def rest (d : Deck G) (j : Fin d.cost) := d.tail.reverse.drop j.val

omit [Fintype V] in
private lemma mp_valid (d : Deck G) (j : Fin d.cost) : (markedPass d j).Valid G d.x := by
  refine ⟨?_,d.adj⟩
  let L := d.tail.reverse
  let H := L.takeWhile (fun w => decide (¬G.Adj d.x w))
  have hj : j.val ≤ H.length := Nat.lt_succ_iff.mp j.isLt
  have hp : L.take j.val <+: H := List.prefix_of_prefix_length_le (take_prefix ..) (takeWhile_prefix _) (by
    simp only [List.length_take]; exact (Nat.min_le_left ..).trans hj)
  intro z hz
  exact of_decide_eq_true (List.mem_takeWhile_imp (p := fun w => decide (¬G.Adj d.x w)) (hp.subset hz))

omit [Fintype V] in
private lemma mp_len (d : Deck G) (j : Fin d.cost) : (markedPass d j).holds.length = j.val :=
  have hh := (List.takeWhile_prefix (l := d.tail.reverse) (fun z => decide (¬G.Adj d.x z))).length_le
  List.length_take_of_le ((Nat.lt_succ_iff.mp j.isLt).trans hh)

omit [Fintype V] in
private lemma mp_join (d : Deck G) (j : Fin d.cost) : (markedPass d j).holds ++ rest d j = d.tail.reverse :=
  take_append_drop ..

private def encode (o : Σ d : Deck G, Fin d.cost) : Arrangement (univ : Finset V) :=
  let d := o.1; let j := o.2
  let L := d.x :: ((markedPass d j).keys ++ rest d j)
  have hperm : L.Perm d.word := by
    apply Perm.cons (d.x) (l₁ := (markedPass d j).keys ++ rest d j) (l₂ := d.y :: d.tail)
    rw [Pass.keys, List.append_assoc, singleton_append]
    apply perm_middle.trans; apply Perm.cons
    rw [mp_join]; exact reverse_perm _
  Arrangement.pack L (hperm.nodup_iff.mpr d.nodup) (fun z => iff_of_true (hperm.mem_iff.mpr (d.full z)) (mem_univ _))

private lemma encode_inj : Function.Injective (encode (G := G)) := by
  rintro ⟨d,j⟩ ⟨e,k⟩ he
  have hh := congrArg Subtype.val he
  change d.x :: ((markedPass d j).keys ++ rest d j) = e.x :: ((markedPass e k).keys ++ rest e k) at hh
  obtain ⟨hx,ht⟩ := List.cons.inj hh
  have hpass := Pass.unique (mp_valid d j) (hx.symm ▸ mp_valid e k) (ht ▸ prefix_append ..) (prefix_append ..)
  have hz := congrArg Pass.z hpass
  have hH := congrArg Pass.holds hpass
  rw [hpass, List.append_cancel_left_eq] at ht
  have hk : j.val = k.val := by rw [← mp_len d j, ← mp_len e k, hH]
  have hdec : d = e := Deck.ext hx hz (by
    apply List.reverse_inj.mp; rw [← mp_join d j, ← mp_join e k, hH,ht])
  exact Sigma.ext hdec ((Fin.heq_ext_iff (congrArg Deck.cost hdec)).mpr hk)

private lemma encode_surj [Nonempty V] (hne : ∀ x, ∃ y, G.Adj x y) : Function.Surjective (encode (G := G)) := by
  intro L
  obtain ⟨hN,hin⟩ := Arrangement.spec L
  have hall (z : V) : z ∈ L.val := (hin z).mpr (mem_univ _)
  cases hshape : L.val with
  | nil => have := hall (Classical.arbitrary V); simp_all
  | cons x r =>
    rw [hshape] at hN hall
    have hex : ∃ z ∈ r, G.Adj x z := by
      obtain ⟨z,hz⟩ := hne x; exact ⟨z, by simpa [hz.ne.symm] using hall z, hz⟩
    obtain ⟨P,R,hP,hR⟩ := Pass.exists_cut x r hex
    let d0 := (P.holds ++ R).reverse
    have perm : (x :: P.z :: d0).Perm (x :: r) := by
      apply Perm.cons; rw [hR]; simp only [Pass.keys, List.append_assoc, List.singleton_append]
      exact ((reverse_perm _).cons _).trans perm_middle.symm
    let d : Deck G := ⟨x,P.z,d0,hP.2,perm.nodup_iff.mpr hN, fun z => perm.mem_iff.mpr (hall z)⟩
    have hr : d.tail.reverse = P.holds ++ R := by simp [d,d0]
    have hj : P.holds.length < d.cost := by
      rw [cost,hr,takeWhile_append_of_pos (by
        intro z hz; change decide (¬G.Adj x z) = true; simp [hP.1 z hz])]
      simp
    let j : Fin d.cost := ⟨P.holds.length,hj⟩
    refine ⟨⟨d,j⟩,Subtype.ext ?_⟩
    change x :: (((d.tail.reverse.take P.holds.length) ++ [P.z]) ++ (d.tail.reverse.drop P.holds.length)) = L.val
    rw [hshape,hr,hR]; simp [Pass.keys]

/-- On a host without isolates, the marked scans cover *all* permutations. -/
theorem sum_cost (G : SimpleGraph V) [Nonempty V] (hne : ∀ x, ∃ y, G.Adj x y) :
    ∑ d : Deck G, d.cost = (Fintype.card V).factorial := by
  have h := Fintype.card_congr (Equiv.ofBijective _ ⟨encode_inj, encode_surj hne⟩)
  simpa only [Fintype.card_sigma, Fintype.card_fin, Arrangement.card, card_univ] using h

end Deck

theorem cost_density [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : ∀ x, 2 ≤ G.degree x) {b : ℕ} (hd : b * Fintype.card V < 2 * G.edgeFinset.card) :
    b * (∑ i : Deck G, i.cost) < (Fintype.card V - 1) * Fintype.card (Deck G) := by
  rw [Deck.sum_cost G (fun x => (G.degree_pos_iff_exists_adj x).mp (by have := hm x; omega)), Deck.card_deck]
  let n := Fintype.card V
  have hn : 2 ≤ n := by have := hm (Classical.arbitrary V); have := G.degree_lt_card_verts (Classical.arbitrary V); omega
  have fac : n.factorial = n * (n-1) * (n-2).factorial := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
    simp [hm, Nat.add_comm 2 m, Nat.factorial_succ, Nat.mul_assoc]
  change b * n.factorial < (n - 1) * (2 * G.edgeFinset.card * (n-2).factorial)
  change b * n < _ at hd
  rw [fac]
  have hp : 0 < (n-1) * (n-2).factorial := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hd hp

end
end Erdos548.Packet


namespace Erdos548.Packet
open SimpleGraph Finset List
open scoped Classical
noncomputable section
variable {W V : Type*} [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}

/-- A state that fits the token budget has no collisions. -/
lemma Law.good (L : Law T G) {u v : W} (huv : T.Adj u v) (i : Deck G)
    (hi : (L.bag (L.state i)).length ≤ Fintype.card V) : Function.Injective (fun w => L.label w (L.state i)) := by
  let c := (L.root u v huv).some
  apply L.injective
  apply (c.same i).nodup_iff.mp
  rw [← c.hx, ← c.hy]
  exact ((prefix_cons_inj _).mpr ((prefix_cons_inj _).mpr (c.own i hi))).nodup (c.e i).nodup

/-- A tree homomorphism on one seed is injective, by the strict exact cost bound.
There is no restriction on the maximum degrees of either graph. -/
theorem contained_of_density [Nonempty V] (T : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : T.IsTree) (ht : 2 ≤ Fintype.card W) (hm : ∀ x, 2 ≤ G.degree x)
    (hd : (Fintype.card W - 2) * Fintype.card V < 2 * G.edgeFinset.card) : T.IsContained G := by
  let L := (exists_law T G hT ht (Deck.canTurn_of_degree hm)).some
  have hC := cost_density G hm hd
  have hn : Fintype.card V - 1 + 2 = Fintype.card V + 1 := by have := Fintype.card_pos (α := V); omega
  have hsum : ∑ i, (L.bag (L.state i)).length < (Fintype.card V + 1) * Fintype.card (Deck G) := by
    rw [L.mass, ← hn, Nat.add_mul, Nat.add_comm (_ * _) (2 * _)]; omega
  have hex : ∃ i, (L.bag (L.state i)).length ≤ Fintype.card V := by
    by_contra! hall
    have hle : (∑ _i : Deck G, (Fintype.card V + 1)) ≤ ∑ i, (L.bag (L.state i)).length := Finset.sum_le_sum fun i _ => hall i
    simp only [sum_const, card_univ, Nat.nsmul_eq_mul] at hle
    rw [Nat.mul_comm] at hle; omega
  obtain ⟨i,hi⟩ := hex
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp ht
  let u := Classical.arbitrary W
  obtain ⟨v,hv⟩ := hT.connected.preconnected.exists_adj_of_nontrivial u
  exact ⟨⟨⟨fun w => L.label w (L.state i), fun {r t} => L.map_adj i r t⟩, L.good hv i hi⟩⟩

end
end Erdos548.Packet


/-! Optional outer reductions. This module derives the original problem statement
from the packet core without importing or changing the submission file. -/
namespace Erdos548.Packet
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {W V : Type*} [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}

private theorem star_contained [DecidableRel G.Adj] (p : W)
    (hub : ∀ u v, T.Adj u v → u = p ∨ v = p) (x : V) (hd : Fintype.card W - 1 ≤ G.degree x) :
    T.IsContained G := by
  let s : Set W := {p}ᶜ
  have hc : Fintype.card s ≤ Fintype.card (G.neighborSet x) := by
    simpa only [s,Fintype.card_compl_set,Fintype.card_unique,G.card_neighborSet_eq_degree] using hd
  let f : s ↪ G.neighborSet x := (Function.Embedding.nonempty_of_card_le hc).some
  let g (w : W) := if h : w = p then x else (f ⟨w,h⟩).val
  have gp : g p = x := dif_pos rfl
  have gs (w : s) : g w = (f w).val := dif_neg w.prop
  have adj (w : s) : G.Adj x (f w).val := (f w).prop
  refine ⟨⟨⟨g,?_,⟩,?_⟩⟩
  · intro u v huv
    rcases hub u v huv with he|he
    · subst u; rw [gp, gs ⟨v,huv.ne.symm⟩]; exact adj _
    · subst v; rw [gp, gs ⟨u,huv.ne⟩]; exact (adj _).symm
  · exact Function.Injective.dite (· = p) (f := fun _ => x) (f' := fun w : s => (f w).val)
      (fun {a b} _ => Subtype.ext (a.prop.trans b.prop.symm)) (Subtype.val_injective.comp f.injective)
      (fun he => (adj _).ne he)

private theorem small_tree (hT : T.IsTree) (ht : 2 ≤ Fintype.card W) (hs : Fintype.card W ≤ 3)
    [DecidableRel G.Adj] (hd : (Fintype.card W - 2) * Fintype.card V < 2 * G.edgeFinset.card) :
    T.IsContained G := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp ht
  obtain ⟨a,ha⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p,hap,hp⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  have hub (u v : W) (huv : T.Adj u v) : u = p ∨ v = p := by
    by_contra! hn
    have hua : u ≠ a := fun he => hn.2 (hp v (he ▸ huv))
    have hva : v ≠ a := fun he => hn.1 (hp u (he ▸ huv.symm))
    have h4 : ({a,p,u,v} : Finset W).card = 4 := by simp [hap.ne, hua.symm, hva.symm, hn.1.symm, hn.2.symm, huv.ne]
    have := Finset.card_le_univ ({a,p,u,v} : Finset W); omega
  have ex : ∃ x, Fintype.card W - 1 ≤ G.degree x := by
    by_contra! hn
    have hle : ∑ x : V, G.degree x ≤ ∑ _x : V, (Fintype.card W - 2) := Finset.sum_le_sum fun x _ => by have := hn x; omega
    rw [G.sum_degrees_eq_twice_card_edges] at hle
    apply (not_le_of_gt hd); simpa [Nat.mul_comm] using hle
  obtain ⟨x,hx⟩ := ex
  exact star_contained p hub x hx

/-- The sharp strict average-degree threshold on arbitrary finite vertex types,
for all targets with at least one genuine edge. No minimum-degree assumption. -/
theorem contained_strict {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph W) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hT : T.IsTree) (ht : 2 ≤ Fintype.card W)
    (hd : (Fintype.card W - 2) * Fintype.card V < 2 * G.edgeFinset.card) : T.IsContained G := by
  by_cases hs : Fintype.card W ≤ 3
  · exact small_tree hT ht hs hd
  obtain ⟨e⟩ : Nonempty G.Dart := Fintype.card_pos_iff.mp (by rw [G.dart_card_eq_twice_card_edges]; omega)
  have : Nonempty V := ⟨e.fst⟩
  by_cases hm : ∀ x, 2 ≤ G.degree x
  · exact contained_of_density T G hT ht hm hd
  push Not at hm
  obtain ⟨v,hv⟩ := hm
  let s : Set V := {v}ᶜ
  have hsnum : Fintype.card s + 1 = Fintype.card V := by
    have := Fintype.card_pos (α := V); simp only [s,Fintype.card_compl_set,Fintype.card_unique]; omega
  have hem : (G.induce s).edgeFinset.card + G.degree v = G.edgeFinset.card := by
    rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
    exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)
  have hd' : (Fintype.card W - 2) * Fintype.card s < 2 * (G.induce s).edgeFinset.card := by
    rw [← hsnum, Nat.mul_add, Nat.mul_one, ← hem] at hd; omega
  exact (contained_strict T (G.induce s) hT ht hd').trans ⟨Copy.induce G s⟩
termination_by Fintype.card V
decreasing_by exact Fintype.card_subtype_lt (x := v) (by simp)

/-- Exact positive statement of Erdős problem 548. -/
theorem erdos_548 (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  cases k with
  | zero =>
    have : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨⟨⟨fun _ => Classical.arbitrary _, fun {a b} hab => (hab.ne (Subsingleton.elim a b)).elim⟩,
      fun {_ _} _ => Subsingleton.elim ..⟩⟩
  | succ k =>
    apply contained_strict T G hT (by simp)
    have heq : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    rw [heq] at H
    rw [Fintype.card_fin, Fintype.card_fin]
    change k * n < 2 * _
    exact_mod_cast (show (k : ℚ) * n < 2 * G.edgeFinset.card by push_cast at H; linarith only [H])

end
end Erdos548.Packet
