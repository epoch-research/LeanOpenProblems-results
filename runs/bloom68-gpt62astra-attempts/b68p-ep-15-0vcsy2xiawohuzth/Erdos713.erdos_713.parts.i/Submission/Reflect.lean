import Submission.SeqAPI

/-!
# Reflection of copies from a seed to its four-fold blow-up

We first peel vertices of low nonzero degree, keeping their labels as isolates.
In the remaining seed a copy of `F` has room for the private tree branches of
all switches. The pages use three more seats at each end of the book spine.
-/

namespace E713
namespace Reflect

open Finset SimpleGraph Function
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- Isolate vertices of degree less than `D`. Charge each deleted edge to the
vertex peeled at that step; only vertices in the initial support are charged. -/
theorem peel (D : ℕ) (B : SimpleGraph V) : ∃ J ≤ B,
    (∀ x ∈ J.support, D ≤ J.degree x) ∧
    Nat.card B.edgeSet ≤ Nat.card J.edgeSet + D * Nat.card B.support := by
  by_cases h : ∀ x ∈ B.support, D ≤ B.degree x
  · exact ⟨B, le_rfl, h, Nat.le_add_right ..⟩
  push Not at h
  obtain ⟨x, hx, low⟩ := h
  let B₁ := B.deleteIncidenceSet x
  have hs : Nat.card B₁.support + 1 ≤ Nat.card B.support := by
    have hp := Fintype.card_pos_iff.mpr (⟨⟨x, hx⟩⟩ : Nonempty B.support)
    rw [Fintype.card_eq_nat_card] at hp
    have hle : Nat.card B₁.support ≤ Nat.card B.support - 1 := by
      simpa only [Fintype.card_eq_nat_card] using B.card_support_deleteIncidenceSet hx
    omega
  obtain ⟨J, hJ, high, count⟩ := peel D B₁
  refine ⟨J, hJ.trans (B.deleteIncidenceSet_le x), high, ?_⟩
  have he : Nat.card B₁.edgeSet = Nat.card B.edgeSet - B.degree x := by
    simpa only [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card]
      using B.card_edgeFinset_deleteIncidenceSet x
  calc
    _ ≤ Nat.card B₁.edgeSet + B.degree x := by rw [he]; omega
    _ ≤ (Nat.card J.edgeSet + D * Nat.card B₁.support) + D := Nat.add_le_add count low.le
    _ = Nat.card J.edgeSet + D * (Nat.card B₁.support + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left D hs) _
termination_by Nat.card B.support
decreasing_by exact hs

/-- Complete a parent-closed, injectively labeled part `s` of a finite rooted
forest. The roots (height zero) are already in `s`; every other node has a
parent of strictly smaller height. Each new label is fresh in the whole host,
not just in the tree of the current root. -/
private theorem completeForest {A : Type*} [Fintype A] (B : SimpleGraph V)
    (parent : A → A) (height : A → ℕ)
    (down : ∀ a, 0 < height a → height (parent a) < height a)
    (room : ∀ v ∈ B.support, Fintype.card A ≤ B.degree v)
    (s : Finset A) (f : A → V) (inj : Set.InjOn f s)
    (roots : ∀ a, height a = 0 → a ∈ s) (live : ∀ a ∈ s, f a ∈ B.support)
    (edges : ∀ a ∈ s, 0 < height a → parent a ∈ s ∧ B.Adj (f a) (f (parent a))) :
    ∃ m : A ↪ V, (∀ a ∈ s, m a = f a) ∧
      ∀ a, 0 < height a → B.Adj (m a) (m (parent a)) := by
  by_cases full : ∀ a, a ∈ s
  · exact ⟨⟨f, fun a b => inj (full a) (full b)⟩, fun _ _ => rfl,
      fun a h => (edges a (full a) h).2⟩
  push Not at full
  obtain ⟨u, hu⟩ := full
  obtain ⟨a, ha, least⟩ := sᶜ.exists_min_image height ⟨u, mem_compl.mpr hu⟩
  have freshNode := mem_compl.mp ha
  have pos : 0 < height a := Nat.pos_of_ne_zero (fun h => freshNode (roots a h))
  have hp : parent a ∈ s := by
    by_contra hp
    exact (down a pos).not_ge (least _ (mem_compl.mpr hp))
  have size := card_lt_univ_of_notMem freshNode
  have space : (s.image f).card < (B.neighborFinset (f (parent a))).card :=
    card_image_le.trans_lt (size.trans_le (room _ (live _ hp)))
  obtain ⟨v, hv, unused⟩ := exists_mem_notMem_of_card_lt_card space
  have edge : B.Adj v (f (parent a)) := ((B.mem_neighborFinset ..).mp hv).symm
  let f' := update f a v
  have atNew : f' a = v := update_self ..
  have atOld (b) (hb : b ∈ s) : f' b = f b :=
    update_of_ne (show b ≠ a from fun e => freshNode (e ▸ hb)) v f
  have inj' : Set.InjOn f' (↑(insert a s) : Set A) := by
    rw [coe_insert, Set.injOn_insert (show a ∉ (↑s : Set A) from freshNode)]
    refine ⟨inj.congr (fun b hb => (atOld b hb).symm), ?_⟩
    rintro ⟨b, hb, eq⟩
    rw [atNew, atOld _ hb] at eq
    exact unused (eq ▸ mem_image_of_mem f hb)
  have live' : ∀ b ∈ insert a s, f' b ∈ B.support := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · rw [atNew]; exact edge.left_mem_support
    · rw [atOld b hb]; exact live _ hb
  have edges' : ∀ b ∈ insert a s, 0 < height b →
      parent b ∈ insert a s ∧ B.Adj (f' b) (f' (parent b)) := by
    intro b hb hpos
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨mem_insert_of_mem hp, by rwa [atNew, atOld _ hp]⟩
    · obtain ⟨hc, e⟩ := edges b hb hpos
      exact ⟨mem_insert_of_mem hc, by rwa [atOld _ hb, atOld _ hc]⟩
  obtain ⟨m, keep, he⟩ := completeForest B parent height down room (insert a s) f' inj'
    (fun b h => mem_insert_of_mem (roots b h)) live' edges'
  exact ⟨m, fun b hb => (keep b (mem_insert_of_mem hb)).trans (atOld b hb), he⟩
termination_by Fintype.card A - s.card
decreasing_by rw [card_insert_of_notMem freshNode]; omega

/-- One group's ordinary bases in the intended projection. Each page has its
own leaf; its other interior is a clone at one of the two book ends. -/
private inductive Base where
  | root | v (i : Fin 3) | w (i : Fin 3) | z (i : Fin 3)
  | leaf (i : Fin 3) (j : Fin 6)
  deriving DecidableEq, Fintype

private def parent : Base → Base
  | .root | .v _ | .w _ => .root
  | .z i => .v i
  | .leaf i j => if j.val < 3 then .v i else .z i

private def height : Base → ℕ
  | .root => 0
  | .v _ | .w _ => 1
  | .z _ => 2
  | .leaf _ _ => 3

private theorem root_of_zero : ∀ b, height b = 0 → b = .root := by decide
private theorem parent_lower : ∀ b, 0 < height b → height (parent b) < height b := by decide

private def seat (j : Fin 6) : Fin 4 := ⟨j.val % 3 + 1, by omega⟩

/-- The first three pages fold `b` onto `v`; the other three fold `a` onto `z`.
In both cases the seats used for the folds are 1, 2, 3, leaving seat 0 for the
original end of the spine. -/
private def pos : Tag → Base × Fin 4
  | .term s => (.root, s)
  | .v i => (.v i, 0)
  | .w i => (.w i, 0)
  | .z i => (.z i, 0)
  | .a i j => if j.val < 3 then (.leaf i j, 0) else (.z i, seat j)
  | .b i j => if j.val < 3 then (.v i, seat j) else (.leaf i j, 0)

private instance : DecidableRel localRel := by
  intro a b; cases a <;> cases b <;> unfold localRel <;> infer_instance

set_option maxRecDepth 10000 in
private theorem pos_injective : Injective pos := by decide

set_option maxRecDepth 10000 in
/-- Every generating local edge projects to a parent edge, in one of the two
orientations. This finite check and the preceding seat check use kernel reduction. -/
private theorem pos_edge : ∀ a b, localRel a b →
    (0 < height (pos a).1 ∧ parent (pos a).1 = (pos b).1) ∨
    (0 < height (pos b).1 ∧ parent (pos b).1 = (pos a).1) := by decide

private theorem flag_edge {p : Pt} {l : Ln} (h : (p,l) ∈ flags) :
    F.Adj (.inl p) (.inr l) := ⟨Sum.inl_ne_inr, Or.inl h⟩

/-- Every group of the split Fano graph is incident to some flag. -/
theorem F_mem_support (g : GroupId) : g ∈ F.support := by
  have allFlags : (∀ p : Pt, ∃ l : Ln, (p,l) ∈ flags) ∧
      (∀ l : Ln, ∃ p : Pt, (p,l) ∈ flags) := by decide
  cases g with
  | inl p =>
    obtain ⟨l, h⟩ := allFlags.1 p
    exact (flag_edge h).left_mem_support
  | inr l =>
    obtain ⟨p, h⟩ := allFlags.2 l
    exact (flag_edge h).right_mem_support

private theorem count_bases : Fintype.card (GroupId × Base) = 420 := by
  rw [Fintype.card_prod, ← Fintype.card_congr Base.proxyTypeEquiv]
  simp [GroupId, Pt, Ln]

/-- Place the 15 roots and the 9 new ordinary bases of each of the 45 switches.
No two of these bases are the same, including across different groups. -/
private theorem placeBases {B : SimpleGraph V} (f : F.Copy B)
    (high : ∀ v ∈ B.support, 420 ≤ B.degree v) :
    ∃ m : GroupId × Base ↪ V, (∀ g, m (g, .root) = f g) ∧
      ∀ g b, 0 < height b → B.Adj (m (g,b)) (m (g,parent b)) := by
  let s := (univ : Finset GroupId) ×ˢ ({Base.root} : Finset Base)
  have hs (a : GroupId × Base) : a ∈ s ↔ a.2 = .root := by
    simp only [s, mem_product, mem_univ, true_and, mem_singleton]
  have inj : Set.InjOn (fun a : GroupId × Base => f a.1) s := by
    intro a ha b hb e
    exact Prod.ext (f.injective e) (((hs a).mp ha).trans ((hs b).mp hb).symm)
  have live (g : GroupId) : f g ∈ B.support := by
    obtain ⟨k, hk⟩ := F_mem_support g
    exact (f.toHom.map_adj hk).left_mem_support
  obtain ⟨m, keep, edge⟩ := completeForest B (fun a : GroupId × Base => (a.1, parent a.2))
    (fun a => height a.2) (fun a => parent_lower a.2)
    (fun v hv => count_bases ▸ high v hv) s (fun a => f a.1) inj
    (fun a h => (hs a).mpr (root_of_zero _ h)) (fun a _ => live a.1) (by
      intro a ha h; rw [(hs a).mp ha] at h; exact (Nat.lt_irrefl 0 h).elim)
  exact ⟨m, fun g => keep _ ((hs _).mpr rfl), fun g b => edge (g,b)⟩

/-- Lift a prescribed `F` copy, keeping all four terminals of every group in the
fiber of its prescribed base and preserving the terminal slot as the clone label. -/
theorem extendCopy {B : SimpleGraph V} (f : F.Copy B)
    (high : ∀ v ∈ B.support, 420 ≤ B.degree v) :
    ∃ h : H.Copy (blow B), ∀ g s, h (g, .term s) = (f g, s) := by
  obtain ⟨m, keep, edge⟩ := placeBases f high
  let lab (x : HV) : V × Fin 4 := (m (x.1, (pos x.2).1), (pos x.2).2)
  have inj : Injective lab := by
    intro x y e
    have baseEq : (x.1, (pos x.2).1) = (y.1, (pos y.2).1) :=
      m.injective (congrArg Prod.fst e)
    obtain ⟨hg, hb⟩ := Prod.ext_iff.mp baseEq
    exact Prod.ext hg (pos_injective (Prod.ext hb (Prod.ext_iff.mp e).2))
  have loc (g : GroupId) {a b : Tag} (h : localRel a b) :
      (blow B).Adj (lab (g,a)) (lab (g,b)) := by
    change B.Adj (m (g, (pos a).1)) (m (g, (pos b).1))
    rcases pos_edge a b h with ⟨ha,hp⟩ | ⟨hb,hp⟩
    · rw [← hp]; exact edge g _ ha
    · rw [← hp]; exact (edge g _ hb).symm
  have outer {x y : HV} (h : outerRel x y) : (blow B).Adj (lab x) (lab y) := by
    unfold outerRel at h
    split at h
    · obtain ⟨flag, _, _⟩ := h
      change B.Adj (m (_, .root)) (m (_, .root))
      rw [keep, keep]; exact f.toHom.map_adj (flag_edge flag)
    · exact False.elim h
  have rel {x y : HV} (h : (x.1 = y.1 ∧ localRel x.2 y.2) ∨ outerRel x y) :
      (blow B).Adj (lab x) (lab y) := by
    obtain ⟨g,a⟩ := x; obtain ⟨k,b⟩ := y
    rcases h with ⟨rfl,h⟩ | h
    · exact loc _ h
    · exact outer h
  let lift : H.Copy (blow B) := {
    toHom := ⟨lab, fun h => h.2.elim rel (fun e => (rel e).symm)⟩
    injective' := inj }
  refine ⟨lift, fun g s => ?_⟩
  change (m (g,.root), s) = _
  rw [keep]

end
end Reflect

open SimpleGraph
open scoped Classical

/-- Reflect `F`-freeness after a linear-cost peeling of the base, without
changing its vertex type. -/
theorem reflectionBound : ReflectionBound := by
  intro V _ B free
  obtain ⟨J, sub, high, count⟩ := Reflect.peel 420 B
  refine ⟨J, sub, ?_, ?_⟩
  · rintro ⟨f⟩
    obtain ⟨h, _⟩ := Reflect.extendCopy f high
    have le : blow J ≤ blow B := fun _ _ e => sub e
    exact free (IsContained.mono_right ⟨h⟩ le)
  · have hs : Nat.card B.support ≤ Fintype.card V :=
      (Finite.card_subtype_le (· ∈ B.support)).trans_eq Nat.card_eq_fintype_card
    have loss := count.trans (Nat.add_le_add_left (Nat.mul_le_mul (by decide : 420 ≤ 10000) hs) _)
    have edges (G : SimpleGraph V) : ec G = (Nat.card G.edgeSet : ℝ) := by
      simp only [ec, SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card]
    rw [edges, edges]
    exact_mod_cast loss

end E713
