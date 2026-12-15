import Submission.Guide

/-! Each four-stroke window determines the whole seed. Its 49 unit positions
therefore have full rank, even though the two outer strokes share their labels. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {w : Wing V}

/-- Omit stroke `k` and include the starting joint of the retained run:
`none` for the first four strokes (`k = 4`), the end of `a` for the last four (`k = 0`). -/
private def window (k : Fin 5) : Finset Frame :=
  insert (if k = 0 then some (0,11) else none)
    (((univ.erase k) ×ˢ univ).map Function.Embedding.some)

private lemma window_card (k : Fin 5) : (window k).card = 49 := by
  rw [window,card_insert_of_notMem]
  · simp [card_erase_of_mem]
  · split <;> simp_all

private lemma pos_mem {i k : Fin 5} (hi : i ≠ k) (n : Fin 12) : some (i,n) ∈ window k := by
  simp [window,hi]

private def joint (i : Fin 5) : Frame := if i = 0 then none else some (i-1,11)

private lemma joint_mem {i k : Fin 5} (hk : k = 0 ∨ k = 4) (hi : i ≠ k) : joint i ∈ window k := by
  unfold joint window
  split_ifs <;> simp <;> omega

private lemma Wing.Ok.stroke_subset (h : w.Ok F) {J : Finset Frame} (i : Fin 5)
    (h0 : joint i ∈ J) (hp : ∀ n, some (i,n) ∈ J) : (w.get i).pts ⊆ J.image w.atFrame := by
  apply image_subset_iff.mpr
  rintro (_|n) hn
  · refine mem_image.mpr ⟨_,h0,?_⟩
    rw [h.chain i]
    unfold joint
    split <;> rfl
  · exact mem_image.mpr ⟨_,hp ⟨n,Nat.lt_of_succ_lt_succ (mem_range.mp hn)⟩,rfl⟩

private lemma Wing.Ok.window_seed (h : w.Ok F) {k : Fin 5} (hk : k = 0 ∨ k = 4) :
    Knows F.d ((window k).image w.atFrame) w.seed := by
  let A := (window k).image w.atFrame
  have hp (i : Fin 5) (hi : i ≠ k) : (w.get i).pts ⊆ A :=
    h.stroke_subset i (joint_mem hk hi) (pos_mem hi)
  have hc (i : Fin 5) (hi : i ≠ k) : Knows F.d A (w.get i).colors :=
    (h.good i).decode.up F.D (hp i hi)
  have ha : Knows F.d A w.a.colors := by
    rcases hk with rfl | rfl
    · rw [←Stroke.same_colors h.ea]; exact hc 4 (by decide)
    · exact hc 0 (by decide)
  have hm : Knows F.d A w.mid :=
    ((hc 1 (by omega)).union F.D (hc 2 (by omega))).union F.D (hc 3 (by omega))
  -- Both windows contain the start of `b`, so we can walk back through `a`.
  have hx : Knows F.d A {w.a.p 12} := by
    rw [←h.ab]
    exact Knows.mem (hp 1 (by omega) (w.b.p_mem (Nat.zero_le _)))
  exact (h.ha.trace.walk le_rfl (Nat.zero_le 12) hx ha).cons F.D (ha.union F.D hm)

private lemma Wing.Ok.window_flat (h : w.Ok F) {k : Fin 5} (hk : k = 0 ∨ k = 4) :
    Flat F.d (window k) w.atFrame 1 := by
  have hu : ∀ x ∈ window k, F.d {w.atFrame x} ≤ 1 := by
    rintro (_|⟨i,n⟩) _
    · exact (h.ha.unit (Nat.zero_le _)).le
    · exact ((h.good i).unit (show n.val+1 ≤ 12 by omega)).le
  refine ⟨hu,le_antisymm (F.D.image_le _ _ hu) ?_⟩
  rw [window_card,mul_one]
  simpa [h.gen] using (h.window_seed hk).le F.D

lemma Wing.Ok.outer (h : w.Ok F) : Stroke.Paired F w.a w.e := by
  refine ⟨h.ha,h.he,h.ea,?_⟩
  -- Removing the last joint from the first window leaves all of `a` intact.
  let z : Frame := some (3,11)
  -- Use the same equality instance for `erase` as in the generic `Flat.fresh`.
  let : DecidableEq Frame := Classical.decEq Frame
  let A := ((window 4).erase z).image w.atFrame
  have hs : w.a.pts ⊆ A := by
    apply h.stroke_subset 0
    · simp [z,joint,window]
    · intro n; simp [z,window]
  have hk : Knows F.d A (insert (w.a.p 0) w.a.colors) :=
    (Knows.mem (hs (w.a.p_mem (Nat.zero_le 12)))).cons F.D (h.ha.decode.up F.D hs)
  have hf : relD F.d A {w.e.p 0} = 1 := by
    rw [h.de]
    exact (h.window_flat (.inr rfl)).fresh F.D (i:=z) (pos_mem (by decide) 11)
  have hu := h.he.unit (Nat.zero_le 12)
  have hi : F.d (A ∪ {w.e.p 0}) = F.d A + F.d {w.e.p 0} := by dcalc [hf,hu]
  dcalc [hk.add F.D hi,h.ha.gen (Nat.zero_le 12),hu]

/-- A common position together with the shared labels would determine both starts
from a set of rank 13, contradicting the pairing. -/
private lemma Stroke.Paired.separate {s t : Stroke V} (h : Stroke.Paired F s t) {i j : ℕ}
    (hi : i ≤ 12) (hj : j ≤ 12) : s.p i ≠ t.p j := by
  intro e
  have hs := (h.left.trace.path hi).get F.D (s.p_mem (Nat.zero_le 12))
  have ht : Knows F.d (insert (s.p i) s.colors) {t.p 0} := by
    rw [e,←Stroke.same_colors h.same]
    exact (h.right.trace.path hj).get F.D (t.p_mem (Nat.zero_le 12))
  have hc : Knows F.d (insert (s.p i) s.colors) s.colors := Knows.sub (subset_insert ..)
  linarith only [((hs.pair F.D ht).union F.D hc).le F.D,h.full,h.left.gen hi]

private lemma outside (w : Wing V) {k : Fin 5} {x : Frame} (hx : x ∉ window k) :
    ∃ i ≤ 12, w.atFrame x = (w.get k).p i := by
  rcases x with _|⟨j,n⟩
  · by_cases e : k = 0
    · subst k; exact ⟨0,Nat.zero_le _,rfl⟩
    · exact (hx (by simp [window,e])).elim
  · have e : j = k := by
      by_contra e
      exact hx (pos_mem e n)
    subst j
    exact ⟨n.val+1,by omega,rfl⟩

theorem Wing.Ok.distinct (h : w.Ok F) : Function.Injective w.atFrame := by
  -- If one index lies outside the first window, every index with the same
  -- value must lie in the second window, by separation of the outer strokes.
  have back {x y : Frame} (hx : x ∉ window 4) (e : w.atFrame x = w.atFrame y) :
      y ∈ window 0 := by
    by_contra hy
    obtain ⟨i,hi,ex⟩ := outside w hx
    obtain ⟨j,hj,ey⟩ := outside w hy
    exact h.outer.separate hj hi (ey.symm.trans (e.symm.trans ex))
  have front := h.window_flat (.inr rfl)
  have rear := h.window_flat (.inl rfl)
  intro x y e
  by_cases hx : x ∈ window 4
  · by_cases hy : y ∈ window 4
    · exact front.inj F.D zero_lt_one hx hy e
    · exact rear.inj F.D zero_lt_one (back hy e.symm) (back hy rfl) e
  · exact rear.inj F.D zero_lt_one (back hx rfl) (back hx e) e

end EP713
