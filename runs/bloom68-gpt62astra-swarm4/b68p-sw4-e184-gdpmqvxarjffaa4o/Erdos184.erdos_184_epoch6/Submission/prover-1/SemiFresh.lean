import Submission.SemiSchema

/-! Selection of a fresh edge between two linked blocks. -/

namespace Erdos184.Semi

open Finset SimpleGraph

set_option exponentiation.threshold 1075 in
open scoped Classical in
/-- A heavy pair of disjoint blocks has a reserve edge avoiding both the forbidden vertices
and the previously used edges. -/
theorem fresh_link {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset (Finset V)}
    {r : ℕ} (C : CrossData G P r) (hr : 10 ≤ r) {i j : ↥P} (hadj : C.J.Adj i j)
    (hi : Disjoint i.val j.val) (Z : Finset V) (U : SimpleGraph V) (hz : Z.card ≤ r^460)
    (hu : U.edgeFinset.card ≤ r^1040) : ∃ x ∈ i.val, ∃ y ∈ j.val,
      x ∈ C.reserve \ Z ∧ y ∈ C.reserve \ Z ∧ (G \ U).Adj x y := by
  obtain ⟨T, hT, hsize, hfst, hsnd⟩ := C.link i j hadj
  have hends {e : V × V} (he : e ∈ T) : (e.1 ∈ i.val ∧ e.1 ∈ C.reserve) ∧
      (e.2 ∈ j.val ∧ e.2 ∈ C.reserve) ∧ G.Adj e.1 e.2 := by
    simpa only [mem_inter] using mem_across.mp (hT he)
  let L := T.filter (fun e => e.1 ∈ Z)
  let R := T.filter (fun e => e.2 ∈ Z)
  let used := T.filter (fun e => U.Adj e.1 e.2)
  have hcoord (f : V × V → V) (hf : ∀ x, (T.filter (fun e => f e = x)).card ≤ r^600) :
      (T.filter (fun e => f e ∈ Z)).card ≤ r^1060 := calc
    _ = ∑ x ∈ Z, (T.filter (fun e => f e = x)).card :=
      (sum_card_fiberwise_eq_card_filter T Z f).symm
    _ ≤ ∑ _x ∈ Z, r^600 := sum_le_sum fun x _ => hf x
    _ = Z.card * r^600 := by simp
    _ ≤ r^460 * r^600 := Nat.mul_le_mul_right _ hz
    _ = r^1060 := (pow_add r 460 600).symm
  have hL : L.card ≤ r^1060 := hcoord Prod.fst hfst
  have hR : R.card ≤ r^1060 := hcoord Prod.snd hsnd
  -- Disjointness rules out the swapped orientation of an unordered edge.
  have hused : used.card ≤ U.edgeFinset.card := by
    apply card_le_card_of_injOn (fun e : V × V => s(e.1, e.2))
    · intro e he
      exact mem_edgeFinset.mpr (mem_filter.mp he).2
    · intro e he d hd hed
      rcases Sym2.mk_eq_mk_iff.mp hed with h | h
      · exact h
      · have hl := (hends (mem_filter.mp he).1).1.1
        have hr' := (hends (mem_filter.mp hd).1).2.1.1
        rw [h] at hl
        exact (disjoint_left.mp hi hl hr').elim
  have hrpos : 0 < r := by omega
  have hU : used.card ≤ r^1060 := (hused.trans hu).trans (Nat.pow_le_pow_right hrpos (by decide))
  have hbad : (L ∪ R ∪ used).card ≤ 3 * r^1060 := calc
    _ ≤ (L ∪ R).card + used.card := card_union_le _ _
    _ ≤ L.card + R.card + r^1060 := Nat.add_le_add (card_union_le _ _) hU
    _ ≤ _ := by omega
  have hroom : 3 * r^1060 < r^1075 := calc
    _ < r * r^1060 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hrpos _)
    _ = r^1061 := (pow_succ' r 1060).symm
    _ ≤ r^1075 := Nat.pow_le_pow_right hrpos (by decide)
  obtain ⟨e, he, hfresh⟩ :=
    exists_mem_notMem_of_card_lt_card (hbad.trans_lt (hroom.trans_le hsize))
  simp only [L, R, used, mem_union, mem_filter, he, true_and, not_or] at hfresh
  obtain ⟨⟨hei, hx⟩, ⟨hej, hy⟩, hG⟩ := hends he
  exact ⟨e.1, hei, e.2, hej, mem_sdiff.mpr ⟨hx, hfresh.1.1⟩,
    mem_sdiff.mpr ⟨hy, hfresh.1.2⟩, hG, hfresh.2⟩

end Erdos184.Semi

-- SHA-256 of all preceding bytes: f55fcf26ba4edcddd345654d234553b99bf7d5429a5f04dac93b22c04e9e5491
