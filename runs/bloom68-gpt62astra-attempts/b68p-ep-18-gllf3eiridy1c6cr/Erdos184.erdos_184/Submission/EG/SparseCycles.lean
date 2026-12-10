import Submission.EG.Basic

/-! # Greedy removal of long cycles

All edges are unordered pairs on the original labels. A cycle is represented by the
same closed list as in `EG.Piece`. Its edge cardinality is *exactly* the length of
its list of distinct vertices (the closing vertex is not counted twice).
-/

namespace EG.Sparse
open Finset

/-- The cycle alternative of `EG.Piece`, excluding singleton-edge pieces. -/
def CycleEdges (e : Ed) : Prop := ∃ (x : ℕ) (l : List ℕ),
  (x :: l).Nodup ∧ 2 ≤ l.length ∧ e = pedges ((x :: l) ++ [x])

theorem CycleEdges.piece {e : Ed} (h : CycleEdges e) : Piece e := Or.inr h

/-- Every simple cycle in `E` has at most `t` edges. -/
def Short (E : Ed) (t : ℕ) : Prop := ∀ e ⊆ E, CycleEdges e → e.card ≤ t

private theorem ends_mem {x y : ℕ} (l : List ℕ) (h : s(x,y) ∈ pedges l) : x ∈ l ∧ y ∈ l := by
  match l with
  | [] | [_] => simp [pedges] at h
  | a :: b :: l =>
    rcases mem_insert.mp h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    · obtain ⟨hx,hy⟩ := ends_mem (b :: l) h
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

private theorem card_path (x : ℕ) (l : List ℕ) (h : (x :: l).Nodup) :
    (pedges (x :: l)).card = l.length := by
  cases l with
  | nil => simp [pedges]
  | cons y l =>
    have hn : s(x,y) ∉ pedges (y :: l) := fun he => (List.nodup_cons.mp h).1 (ends_mem _ he).1
    rw [pedges, card_insert_of_notMem hn, card_path y l h.of_cons, List.length_cons]

/-- Length in the list representation agrees with edge cardinality. -/
theorem card_cycle {x : ℕ} {l : List ℕ} (hd : (x :: l).Nodup) (hl : 2 ≤ l.length) :
    (pedges ((x :: l) ++ [x])).card = (x :: l).length := by
  obtain _ | ⟨y, _ | ⟨z,l⟩⟩ := l <;> try simp at hl
  have hr : ((y :: z :: l) ++ [x]).Nodup := List.nodup_append_comm.mpr hd
  have hx := (List.nodup_cons.mp hd).1
  have hy := (List.nodup_cons.mp hr).1
  have hxy : x ≠ y := fun e => hx (by simp [e])
  have hxz : x ≠ z := fun e => hx (by simp [e])
  have hn : s(x,y) ∉ pedges ((y :: z :: l) ++ [x]) := by
    intro he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with h | h
      · exact hxy h.1
      · exact hxz h.1
    · exact hy (ends_mem _ he).2
  change (insert s(x,y) (pedges ((y :: z :: l) ++ [x]))).card = _
  rw [card_insert_of_notMem hn]
  exact (congrArg (· + 1) (card_path y ((z :: l) ++ [x]) hr)).trans (by simp)

/-- Use the circumference bound directly with a list of distinct vertices. -/
theorem Short.length_le {E : Ed} {t x : ℕ} {l : List ℕ} (h : Short E t)
    (hd : (x :: l).Nodup) (hl : 2 ≤ l.length) (he : pedges ((x :: l) ++ [x]) ⊆ E) :
    (x :: l).length ≤ t := by
  simpa only [card_cycle hd hl] using h _ he ⟨x,l,hd,hl,rfl⟩

/-- `D` is the set of cycles removed; `R` is the remainder. -/
structure Peeling (E : Ed) (t : ℕ) (R : Ed) (D : Finset Ed) : Prop where
  subset : R ⊆ E
  long : ∀ e ∈ D, CycleEdges e ∧ t < e.card
  disjoint : (D : Set Ed).PairwiseDisjoint id
  removed : D.biUnion id = E \ R
  short : Short R t

/-- Repeatedly remove any available cycle with more than `t` edges. -/
theorem exists_peeling (E : Ed) (t : ℕ) : ∃ R D, Peeling E t R D := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hs : Short E t
    · exact ⟨E, ∅, Subset.rfl, by simp, by simp, by simp, hs⟩
    · unfold Short at hs
      push Not at hs
      obtain ⟨c,hc,hcy,hlen⟩ := hs
      obtain ⟨R,D,h⟩ := ih (E \ c) (sdiff_ssubset hc (card_pos.mp (by omega)))
      have hRE := h.subset.trans (sdiff_subset (s := E) (t := c))
      refine ⟨R,insert c D,hRE,?_,?_,?_,h.short⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · exact ⟨hcy,hlen⟩
        · exact h.long e he
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨h.disjoint,fun d hd _ => disjoint_left.mpr fun a hac had => ?_⟩
        have ha : a ∈ D.biUnion id := mem_biUnion.mpr ⟨d,hd,had⟩
        rw [h.removed] at ha
        exact (mem_sdiff.mp (mem_sdiff.mp ha).1).2 hac
      · rw [biUnion_insert, h.removed, id_eq]
        ext a
        have hR : a ∈ R → a ∈ E ∧ a ∉ c := fun ha => mem_sdiff.mp (h.subset ha)
        have hc' : a ∈ c → a ∈ E := fun ha => hc ha
        simp only [mem_union, mem_sdiff]; tauto

/-- In fact the cost can be charged only to the removed edges. -/
theorem Peeling.cost_removed {E R : Ed} {t : ℕ} {D : Finset Ed} (h : Peeling E t R D) :
    D.card ≤ (E \ R).card / (t + 1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  calc
    D.card * (t + 1) = ∑ _ ∈ D, (t + 1) := by simp
    _ ≤ ∑ e ∈ D, (id e).card := sum_le_sum (fun e he => (h.long e he).2)
    _ = (E \ R).card := by rw [← card_biUnion h.disjoint, h.removed]

theorem Peeling.cost {E R : Ed} {t : ℕ} {D : Finset Ed} (h : Peeling E t R D) :
    D.card ≤ E.card / (t + 1) :=
  h.cost_removed.trans (Nat.div_le_div_right (card_le_card sdiff_subset))

theorem Peeling.covers {E R : Ed} {t : ℕ} {D : Finset Ed} (h : Peeling E t R D) :
    Covers (E \ R) (E.card / (t + 1)) :=
  ⟨D,fun e he => (h.long e he).1.piece,h.disjoint,h.removed,h.cost⟩

end EG.Sparse
