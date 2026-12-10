import Submission.Upper.Anchored.Links

/-! # Ranked trees inside an extracted complete tree

Instead of four separate word-level injections, the heavy configuration uses a
single ranked tree containing both stars and all the remainder legs. Its left
star is used only in the even-quotient cases.
-/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored
open Paths

section Ranked
variable {W A : Type*} [Fintype W] [Fintype A] {G : SimpleGraph W}
    [DecidableRel G.Adj] {Q ell : ℕ} {z : W} {Y : Set W}

/-- An extracted complete tree contains every smaller ranked rooted tree of the
same height. All new images stay in the extracted tree, and vertices at the
last rank stay in its prescribed leaf set. -/
theorem embed_ranked_in_tree (T : RootedTreeEmbedding G Q ell z Y)
    (root : A) (parent : A → A) (depth : A → ℕ)
    (hroot : depth root = 0) (hzero : ∀ a, depth a = 0 → a = root)
    (hparent : ∀ a, a ≠ root → depth (parent a) + 1 = depth a)
    (hheight : ∀ a, depth a ≤ ell) (hsize : Fintype.card A < Q) :
    ∃ f : A → W, Function.Injective f ∧ f root = z ∧
      (∀ a, f a ∈ Set.range T.vertex) ∧
      (∀ a, depth a = ell → f a ∈ Y) ∧
      (∀ a, a ≠ root → G.Adj (f (parent a)) (f a)) := by
  let S := Set.range T.vertex
  let H := G.induce S
  let t : TreeNode Q ell → S := fun w => ⟨T.vertex w, ⟨w, rfl⟩⟩
  let Y' : Set S := {v | v.val ∈ Y}
  have htinj : Function.Injective t := fun a b hab => T.injective (congrArg Subtype.val hab)
  have hlayer : ∀ (k : ℕ) (w : TreeNode Q ell), w.depth + k = ell →
      t w ∈ layer H Y' Q k := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simpa only [mem_layer_zero, t, Y', Set.mem_setOf_eq] using T.leaves_mem w (by omega)
    | succ k ih =>
      intro w hw
      rw [mem_layer_succ]
      have hwd : w.depth < ell := by omega
      let child : Fin Q → ↥(H.neighborFinset (t w) ∩ layer H Y' Q k) := fun a =>
        ⟨t (w.child a hwd), Finset.mem_inter.mpr
          ⟨by simpa only [mem_neighborFinset, H, t, induce_adj] using T.child_adj w a hwd,
            ih _ (by rw [TreeNode.depth_child]; omega)⟩⟩
      have hchild : Function.Injective child := by
        intro a b hab
        have hh := congrArg Subtype.val (htinj (congrArg Subtype.val hab))
        simp only [TreeNode.child, List.append_cancel_left_eq, List.singleton_inj] at hh
        exact hh
      convert Fintype.card_le_of_injective child hchild using 1 <;>
        simp only [Fintype.card_fin, Fintype.card_coe] <;> congr!
  have hz' : (⟨z, ⟨TreeNode.root Q ell, T.root_eq⟩⟩ : S) ∈ layer H Y' Q ell := by
    simpa only [t, T.root_eq] using hlayer ell (TreeNode.root Q ell) (by simp)
  obtain ⟨f, hfinj, hfroot, hflayer, hfparent⟩ := exists_ranked_tree_embedding
    (G := H) root parent depth ell Q hroot hzero hparent hheight hsize Y'
    ⟨z, ⟨TreeNode.root Q ell, T.root_eq⟩⟩ hz'
  refine ⟨fun a => (f a).val, Subtype.val_injective.comp hfinj,
    congrArg Subtype.val hfroot, fun a => (f a).property, ?_, hfparent⟩
  intro a ha
  have hh := hflayer a
  simpa only [ha, Nat.sub_self, mem_layer_zero, Y', Set.mem_setOf_eq] using hh

end Ranked

section TailTree
variable {V : Type*} (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (ell r : ℕ)

/-- Two stems from a common root, two old stars, and private right-hand legs.
The right anchor is at depth `ell-r-1`; the left anchor is at depth `ell-1`.
All original left vertices and all right leg endpoints are at depth `ell`. -/
abbrev TailTree := Fin (ell - r) ⊕ (Fin (ell - 1) ⊕ (V ⊕ (OrientedEdge J c × Fin r)))

namespace TailTree
variable {J c ell r}

def root (hr : r < ell) : TailTree J c ell r := .inl ⟨0, by omega⟩
def rightAnchor (hr : r < ell) : TailTree J c ell r := .inl ⟨ell - r - 1, by omega⟩
def leftAnchor (he : 2 ≤ ell) : TailTree J c ell r := .inr (.inl ⟨ell - 2, by omega⟩)
def old (v : V) : TailTree J c ell r := .inr (.inr (.inl v))
def leg (e : OrientedEdge J c) (i : Fin r) : TailTree J c ell r := .inr (.inr (.inr (e, i)))

def depth : TailTree J c ell r → ℕ
  | .inl i => i.val
  | .inr (.inl i) => i.val + 1
  | .inr (.inr (.inl v)) => if c v = 0 then ell else ell - r
  | .inr (.inr (.inr (_, i))) => ell - r + i.val + 1

def parent (he : 2 ≤ ell) (hr : r < ell) : TailTree J c ell r → TailTree J c ell r
  | .inl i => .inl ⟨i.val - 1, by omega⟩
  | .inr (.inl i) => if hi : i.val = 0 then root hr else .inr (.inl ⟨i.val - 1, by omega⟩)
  | .inr (.inr (.inl v)) => if c v = 0 then leftAnchor he else rightAnchor hr
  | .inr (.inr (.inr (e, i))) =>
    if hi : i.val = 0 then old e.val.2 else leg e ⟨i.val - 1, by omega⟩

@[simp] theorem depth_root (hr : r < ell) : depth (root (J := J) (c := c) hr) = 0 := rfl

theorem depth_zero (hr : r < ell) (a : TailTree J c ell r) (ha : depth a = 0) : a = root hr := by
  rcases a with i | (i | (v | ⟨e, i⟩))
  · exact congrArg Sum.inl (Fin.ext ha)
  · simp only [depth] at ha; omega
  · simp only [depth] at ha
    split_ifs at ha <;> omega
  · simp only [depth] at ha; omega

theorem parent_depth (he : 2 ≤ ell) (hr : r < ell) (a : TailTree J c ell r)
    (ha : a ≠ root hr) : depth (parent he hr a) + 1 = depth a := by
  rcases a with i | (i | (v | ⟨e, i⟩))
  · have hi : i.val ≠ 0 := fun h => ha (congrArg Sum.inl (Fin.ext h))
    simp only [parent, depth]
    omega
  · simp only [parent]
    split_ifs with hi
    · simp [depth, root, hi]
    · simp only [depth]; omega
  · simp only [parent]
    split_ifs with hc
    · simp only [depth, hc, if_true, leftAnchor]
      omega
    · simp only [depth, hc, if_false, rightAnchor]
      omega
  · simp only [parent]
    split_ifs with hi
    · have hc : c e.val.2 ≠ 0 := by rw [e.property.2.2]; decide
      simp only [old, depth, hc, if_false, hi, Nat.add_zero]
    · simp only [leg, depth]
      omega

theorem depth_le (hr : r < ell) (a : TailTree J c ell r) : depth a ≤ ell := by
  rcases a with i | (i | (v | ⟨e, i⟩))
  · simp only [depth]; omega
  · simp only [depth]; omega
  · simp only [depth]; split_ifs <;> omega
  · simp only [depth]; omega

@[simp] theorem parent_old (he : 2 ≤ ell) (hr : r < ell) (v : V) :
    parent (J := J) (c := c) he hr (old v) = if c v = 0 then leftAnchor he else rightAnchor hr := rfl

@[simp] theorem parent_leg_zero (he : 2 ≤ ell) (hr : r < ell) (e : OrientedEdge J c)
    (hr0 : 0 < r) : parent he hr (leg e ⟨0, hr0⟩) = old e.val.2 := by simp [parent, leg]

@[simp] theorem parent_leg_succ (he : 2 ≤ ell) (hr : r < ell) (e : OrientedEdge J c)
    (i : Fin r) (hi : i.val + 1 < r) :
    parent he hr (leg e ⟨i.val + 1, hi⟩) = leg e i := by simp [parent, leg]

variable [Fintype V]

/-- A uniform linear bound for the small ranked tree; there is no exponential
cost here. The complete tree is used only to supply enough choices. -/
theorem card_le {m : ℕ} (hm : ell ≤ m) (hr : r < ell) :
    Fintype.card (TailTree J c ell r) ≤ 2 * m + Fintype.card V +
      Fintype.card (OrientedEdge J c) * m := by
  simp only [TailTree, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  have hmul := Nat.mul_le_mul_left (Fintype.card (OrientedEdge J c)) (show r ≤ m by omega)
  omega

end TailTree
end TailTree

end Erdos571Proof.Anchored
