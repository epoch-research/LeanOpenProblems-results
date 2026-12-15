import Submission.Route

/-! Independent coordinates over a base, and grids of independent replicas. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {d : Finset V → ℝ} {G : SimpleGraph V} {C S B : Finset V}

/-- A member of a loose set keeps its full rank over any smaller collection
of the other coordinates and base points. -/
private lemma Loose.gain {x : V} (h : Loose d C S) (D : IsDim d) (hx : x ∈ S)
    (hb : B ⊆ C ∪ S.erase x) : d (insert x B) = d {x} + d B := by
  have g := D.dr1 x hb
  rw [← union_insert, insert_erase hx] at g
  linarith only [g, (h x hx).2, D.add1 x B]

private lemma full_rank_notMem {x : V} (D : IsDim d) (hp : 0 < d {x})
    (he : d (insert x B) = d {x} + d B) : x ∉ B := by
  apply D.pos_not_mem
  rw [relD, singleton_union, he, add_sub_cancel_right]
  exact hp

lemma Loose.sub {U : Finset V} (h : Loose d C S) (D : IsDim d) (hu : U ⊆ S) : Loose d C U := by
  intro x hx
  have he := h.gain D (hu hx) (union_subset_union_right (erase_subset_erase x hu))
  rw [← union_insert, insert_erase hx, add_comm] at he
  exact ⟨(h x (hu hx)).1, he⟩

lemma Loose.disj (h : Loose d C S) (D : IsDim d) : Disjoint C S := by
  rw [disjoint_right]
  intro x hx
  exact full_rank_notMem D (h x hx).1 (h.gain D hx subset_union_left)

lemma Loose.fresh {x : V} (h : Loose d C S) (D : IsDim d) (hx : x ∈ S)
    (hb : B ⊆ C ∪ S) (hn : x ∉ B) : d (insert x B) = d {x} + d B := by
  apply h.gain D hx
  have hs := subset_erase.mpr ⟨hb, hn⟩
  rwa [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp (h.disj D) hx)] at hs

lemma Loose.insert {x : V} (h : Loose d C S) (D : IsDim d) (hp : 0 < d {x})
    (he : d (insert x (C ∪ S)) = d {x} + d (C ∪ S)) : Loose d C (insert x S) := by
  have hn := (notMem_union.mp (full_rank_notMem D hp he)).2
  intro y hy
  rw [union_insert]
  rcases mem_insert.mp hy with rfl | hy
  · refine ⟨hp, ?_⟩
    rw [erase_insert hn, he, add_comm]
  · have hxy : x ≠ y := by rintro rfl; exact hn hy
    refine ⟨(h y hy).1, ?_⟩
    rw [erase_insert_of_ne hxy, union_insert]
    have hs : C ∪ S.erase y ⊆ C ∪ S := union_subset_union_right (erase_subset ..)
    linarith only [he, (h y hy).2, D.dr1 x hs, D.add1 x (C ∪ S.erase y)]

lemma Loose.pair (D : IsDim d) {x y : V} (hp : 0 < d {x}) (hq : 0 < d {y})
    (he : d ({x,y} ∪ C) = d {x} + d {y} + d C) : Loose d C {x,y} := by
  rw [insert_union, singleton_union] at he
  have hy : d (Insert.insert y C) = d {y} + d C := by
    linarith only [he, D.add1 x (Insert.insert y C), D.add1 y C]
  have h0 : Loose d C ∅ := by simp [Loose]
  have h1 : Loose d C {y} := by simpa using h0.insert D hq (by simpa using hy)
  apply h1.insert D hp
  rw [union_singleton]
  linarith only [he, hy]

lemma Loose.add (h : Loose d C S) (D : IsDim d) {X : Finset V} (hx : X ⊆ S)
    (hb : B ⊆ C ∪ S) (hn : Disjoint X B) : d (X ∪ B) = d X + d B := by
  induction X using Finset.induction_on with
  | empty => rw [empty_union, D.empty, zero_add]
  | insert x X hnot ih =>
    obtain ⟨hx, hX⟩ := insert_subset_iff.mp hx
    obtain ⟨hxb, hXB⟩ := disjoint_insert_left.mp hn
    have eX := h.fresh D hx (hX.trans subset_union_right) hnot
    have eXB := h.fresh D hx (union_subset (hX.trans subset_union_right) hb)
      (notMem_union.mpr ⟨hnot, hxb⟩)
    rw [insert_union, eXB, eX, ih hX hXB, add_assoc]

lemma Loose.erase_two (h : Loose d C S) (D : IsDim d) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    d (Insert.insert x (Insert.insert y C)) = d {x} + d {y} + d C := by
  have hc := disjoint_right.mp (h.disj D)
  have hs : Insert.insert y C ⊆ C ∪ S :=
    insert_subset_iff.mpr ⟨mem_union_right _ hy, subset_union_left⟩
  rw [h.fresh D hx hs (by simp [hne, hc hx]), h.fresh D hy subset_union_left (hc hy), add_assoc]

/-- Grow the side containing `x` while fixing the entire opposite side `Y`.
Each replica has the same gain over the whole grid as `x` has over `C ∪ Y`. -/
private lemma clone_side (R : Room G d) {L M : V} (hz : d {L,M} = 0)
    (P : V → V → Prop)
    (hmap : ∀ (f : V → V), Replica G d f → f L = L → f M = M →
       (∀ v ∈ C, f v = v) → ∀ a b, P a b → P (f a) (f b))
    {x : V} {Y : Finset V} (h : ∀ v ∈ Y, P x v) (hn : x ∉ Y)
    (hl : Loose d C (insert x Y)) (m : ℕ) :
    ∃ X : Finset V, m ≤ X.card ∧ Disjoint X Y ∧ Loose d C (X ∪ Y) ∧
      ∀ u ∈ X, ∀ v ∈ Y, P u v := by
  obtain ⟨hp, he⟩ := hl x (mem_insert_self ..)
  rw [union_insert, erase_insert hn] at he
  induction m with
  | zero =>
    refine ⟨{x}, Nat.zero_le _, disjoint_singleton_left.mpr hn, ?_, ?_⟩
    · rwa [singleton_union]
    · simpa using h
  | succ m ih =>
    obtain ⟨X, hm, hd, hX, hP⟩ := ih
    obtain ⟨f, hf, hL, hM⟩ := R.copyLM (C ∪ Y) (X ∪ Y) hz
    have hdim : d {f x} = d {x} := by simpa only [image_singleton] using hf.dim {x}
    have hp' : 0 < d {f x} := by rwa [hdim]
    have he' : d (insert (f x) (C ∪ (X ∪ Y))) = d {f x} + d (C ∪ (X ∪ Y)) := by
      dcalc [hf.fresh1 x, he, hdim]
    have hn' := full_rank_notMem R.toIsDim hp' he'
    obtain ⟨hfx, hfy⟩ := notMem_union.mp (notMem_union.mp hn').2
    refine ⟨insert (f x) X, ?_, disjoint_insert_left.mpr ⟨hfy, hd⟩, ?_, ?_⟩
    · rw [card_insert_of_notMem hfx]
      exact Nat.succ_le_succ hm
    · rw [insert_union]
      exact hX.insert R.toIsDim hp' he'
    · intro u hu v hv
      rcases mem_insert.mp hu with rfl | hu
      · have h' := hmap f hf.toReplica hL hM (fun w hw => hf.fix w (mem_union_left _ hw))
          x v (h v hv)
        rwa [hf.fix v (mem_union_right _ hv)] at h'
      · exact hP u hu v hv

lemma grid_clones (R : Room G d) {L M : V} (hz : d {L,M} = 0)
    (P : V → V → Prop)
    (hmap : ∀ (f : V → V), Replica G d f → f L = L → f M = M →
       (∀ v ∈ C, f v = v) → ∀ a b, P a b → P (f a) (f b))
    {x y : V} (h : P x y) (hp : 0 < d {x}) (hq : 0 < d {y})
    (he : d ({x,y} ∪ C) = d {x} + d {y} + d C) (m n : ℕ) :
    ∃ X Y : Finset V, m ≤ X.card ∧ n ≤ Y.card ∧ Disjoint X Y ∧ Loose d C (X ∪ Y) ∧
      ∀ u ∈ X, ∀ v ∈ Y, P u v := by
  have hxy : x ≠ y := by
    intro hxy
    subst y
    rw [insert_eq_of_mem (mem_singleton_self x), singleton_union] at he
    linarith only [he, hp, R.add1 x C]
  obtain ⟨X, hm, hd, hX, hP⟩ := clone_side R hz P hmap (x := x) (Y := {y})
    (by simpa using h) (notMem_singleton.mpr hxy) (Loose.pair R.toIsDim hp hq he) m
  rw [union_singleton] at hX
  obtain ⟨Y, hn, hd', hY, hQ⟩ := clone_side R hz (fun u v => P v u)
    (fun f hf hL hM hc a b => hmap f hf hL hM hc b a) (x := y) (Y := X)
    (fun u hu => hP u hu y (mem_singleton_self _)) (disjoint_singleton_right.mp hd) hX n
  exact ⟨X, Y, hm, hn, hd'.symm, by rwa [union_comm], fun u hu v hv => hQ v hv u hu⟩

end EP713
