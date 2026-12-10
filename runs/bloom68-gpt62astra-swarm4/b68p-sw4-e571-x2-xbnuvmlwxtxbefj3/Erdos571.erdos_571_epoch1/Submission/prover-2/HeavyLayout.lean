import Submission.HeavyFrame

/-!
# Embedding a guarded subdivision from a heavy last interface

A complete frame is first constructed in `HeavyFrame`. This module identifies
the ordered vertices on each length-`k` link, concatenates the rich front with
the stem, and restricts the resulting complete layout to any finite relation.
-/
namespace Erdos571.Corridor
open Finset Function SimpleGraph

namespace HeavyPacking
variable {A B U V : Type*} {j k : ℕ} {G : SimpleGraph V} {R : A → B → Prop}

/-- Concatenate at position `j`, using the initial position of the second path
there. In particular a stem of length zero causes no duplicated vertex. -/
def splice (p : Seq V j) (q : Seq V (k-j)) : Seq V k := fun i =>
  if h : i.val < j then p ⟨i.val, by omega⟩
  else q ⟨i.val-j, by have := i.isLt; omega⟩

theorem splice_walk {p : Seq V j} {q : Seq V (k-j)} (hp : IsWalk G p) (hq : IsWalk G q)
    (hm : p (Fin.last j) = q 0) : IsWalk G (splice p q) := by
  intro i
  have hi := i.isLt
  by_cases hb : i.val+1 < j
  · have ha : i.val < j := by omega
    simp only [splice, Fin.val_castSucc, Fin.val_succ, dif_pos ha, dif_pos hb]
    exact hp ⟨i.val, ha⟩
  by_cases ha : i.val < j
  · simp only [splice, Fin.val_castSucc, Fin.val_succ, dif_pos ha, dif_neg hb]
    let a : Fin j := ⟨i.val, ha⟩
    have he : a.succ = Fin.last j := Fin.ext (by dsimp [a]; omega)
    have he' : (⟨i.val+1-j, by omega⟩ : Fin (k-j+1)) = 0 := Fin.ext (by dsimp; omega)
    rw [he', ← hm, ← he]
    exact hp a
  · simp only [splice, Fin.val_castSucc, Fin.val_succ, dif_neg ha, dif_neg hb]
    let a : Fin (k-j) := ⟨i.val-j, by omega⟩
    have he : (⟨i.val+1-j, by omega⟩ : Fin (k-j+1)) = a.succ := Fin.ext (by dsimp [a]; omega)
    rw [he]; exact hq a

private def middleTag (keep : B ↪ U) (e : EdgeIdx R) (i : Fin (k-1)) : FrameVerts A B U j k :=
  if h : i.val+1 < j then .inner e.val ⟨i.val, by omega⟩
  else .tail (e.val.1,keep e.val.2) ⟨i.val+1-j, by have := i.isLt; omega⟩

private def tag (keep : B ↪ U) : ModelVerts k R → FrameVerts A B U j k
  | .inl b => .hub b
  | .inr (.inl (.inl a)) => .center a
  | .inr (.inl (.inr b)) => .leaf (keep b)
  | .inr (.inr (e,i)) => middleTag keep e i

private theorem tag_injective (keep : B ↪ U) : Injective (tag (j:=j) (k:=k) (R:=R) keep) := by
  rintro (c | ((a | b) | ⟨⟨⟨a,b⟩,hab⟩,i⟩)) (c' | ((a' | b') | ⟨⟨⟨a',b'⟩,hab'⟩,i'⟩)) h
  all_goals
    dsimp only [tag, middleTag] at h
    try split_ifs at h
    all_goals simp_all [FrameVerts.hub, FrameVerts.center, FrameVerts.leaf, FrameVerts.inner,
      FrameVerts.tail, Fin.ext_iff]
  omega

/-- A frame contains a layout for *every* relation on its kept parts. -/
def Frame.layout (F : Frame A B U G j k) (hj : 1 ≤ j) (hjk : j ≤ k) (R : A → B → Prop) :
    Layout R G k := by
  let l : A ↪ V := ⟨fun a => F.pos (.center a), fun _ _ he => by simpa using F.pos.injective he⟩
  let r : B ↪ V := ⟨fun b => F.pos (.leaf (F.keep b)), fun _ _ he => by simpa using F.pos.injective he⟩
  let link (e : EdgeIdx R) := splice (F.front e.val) (F.back (e.val.1,F.keep e.val.2))
  refine {
    hubL := F.pos (.hub false), hubR := F.pos (.hub true), left := l, right := r,
    link := link, start := ?_, finish := ?_, walk := ?_, adj_hubL := F.adjL,
    adj_hubR := fun b => F.adjR (F.keep b), injective := ?_ }
  · intro e
    unfold link splice
    split
    · exact F.start e.val
    · rename_i h; exact (h hj).elim
  · intro e
    simp only [link, splice, Fin.val_last, dif_neg (Nat.not_lt_of_ge hjk)]
    exact F.finish (e.val.1,F.keep e.val.2)
  · intro e
    exact splice_walk (F.fw _) (F.bw _) (F.meet e.val)
  · convert F.pos.injective.comp (tag_injective (j:=j) (k:=k) (R:=R) F.keep) using 1
    funext v
    rcases v with ((_ | _) | ((_ | _) | ⟨e,i⟩)) <;> try rfl
    change splice (F.front e.val) (F.back (e.val.1,F.keep e.val.2)) (midIndex i) = F.pos (middleTag F.keep e i)
    by_cases hi : i.val+1 < j
    · simpa only [splice, middleTag, midIndex, dif_pos hi] using
        (F.front_interior e.val (⟨i.val, by omega⟩ : Fin (j-1))).symm
    · simp only [splice, middleTag, dif_neg hi]
      exact (F.back_init (e.val.1,F.keep e.val.2) (⟨i.val+1-j, by have := i.isLt; omega⟩ : Fin (k-j))).symm

end HeavyPacking

variable {A B V : Type*} {G : SimpleGraph V} {k : ℕ} {R : A → B → Prop}

/-- Transport a complete finite-index layout to smaller finite parts and any
edge relation. Both side cardinalities may be zero. -/
noncomputable def Layout.ofFinComplete [Fintype A] [Fintype B] {s t : ℕ}
    (L : Layout (fun (_ : Fin s) (_ : Fin t) => True) G k) (R : A → B → Prop)
    (hs : Fintype.card A ≤ s) (ht : Fintype.card B ≤ t) : Layout R G k :=
  L.restrict ((Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb hs))
    ((Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb ht)) (fun _ _ _ => trivial)

open Classical in
/-- Main heavy embedding lemma. The rich relation is abstract: for a rich pin
pair it suffices to escape every forbidden set of size at most `m` internally.
There is no disjointness assumption on the interface sides, pools or hubs. -/
theorem heavy_layout [Fintype A] [Fintype B] [Fintype V] [DecidableRel G.Adj]
    {rich : V → V → Prop} [DecidableRel rich] {j k D m : ℕ} {w : V} {X Y Z : Finset V}
    (hj : 2 ≤ j) (hjk : j ≤ k) (hD : 1 ≤ D)
    (hm : heavyLayoutM D (Fintype.card A) (Fintype.card B) k ≤ m)
    (hw : X ⊆ G.neighborFinset w) (hx : m ≤ X.card)
    (hden : ∀ y ∈ Y, X.card ≤ D*(X.filter (fun x => rich x y)).card)
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hZY : ∀ z ∈ Z, m ≤ (Y.filter (fun y => G.Adj z y)).card)
    (hYZ : ∀ y ∈ Y, m ≤ (Z.filter (fun z => G.Adj z y)).card)
    (hlink : ∀ x ∈ X, ∀ y ∈ Y, rich x y → ∀ S : Finset V, S.card ≤ m →
      ∃ p : Seq V j, p 0 = x ∧ p (Fin.last j) = y ∧ IsWalk G p ∧ Injective p ∧
        ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S) : Nonempty (Layout R G k) := by
  classical
  obtain ⟨F⟩ := HeavyPacking.frame_of_heavy hj hjk hD hm hw hx (by
    intro y hy
    apply (hden y hy).trans_eq
    apply congrArg (fun C : Finset V => D*C.card)
    ext; simp) hY hZ hZY hYZ hlink
  exact ⟨(F.layout (by omega) hjk (fun _ _ => True)).ofFinComplete R le_rfl le_rfl⟩

end Erdos571.Corridor
