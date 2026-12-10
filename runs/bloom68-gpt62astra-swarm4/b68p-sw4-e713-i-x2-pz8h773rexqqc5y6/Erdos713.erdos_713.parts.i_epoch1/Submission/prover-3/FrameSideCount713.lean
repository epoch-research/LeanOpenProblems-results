import Submission.FrameStage713

/-!
# Counting failed corner and side tests on ordered quadrangles

Partition by the ordered pair of tested labels. To count a fiber, bound the
four corner coordinates by a Cartesian product; all side labels are functions
of these coordinates, so they introduce no additional multiplicity.
-/

namespace Erdos713.Stage

open Finset SimpleGraph FrameInter
open scoped Classical
noncomputable section

variable {V : Type*}

/-- Quadruples satisfying `pred` on which the two tested labels are `u,v`, in order. -/
def pairFiber [Fintype V] (pred : Quad V → Prop) (f g : Quad V → V) (u v : V) :
    Finset (Quad V) := univ.filter fun q => pred q ∧ f q = u ∧ g q = v

@[simp] theorem mem_pairFiber [Fintype V] {pred : Quad V → Prop} {f g : Quad V → V}
    {q : Quad V} {u v : V} : q ∈ pairFiber pred f g u v ↔ pred q ∧ f q = u ∧ g q = v := by
  simp [pairFiber]

/-- Sum estimates on the fibers over *bad* pairs. The weight and its order of
multiplication agree with `mass` and `bound` from `FrameStage713`. -/
theorem bad_le_bound_of_fibers [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (pred : Quad V → Prop) (f g : Quad V → V)
    (H : ∀ u v, ¬good G u v → (pairFiber pred f g u v).card ≤
      (1 + (G.commonNeighbors u v).ncard) * (Fintype.card V + m^2)^2) :
    (bad G pred f g).card ≤ bound G m := by
  have split_card : (bad G pred f g).card = ∑ p : V × V,
      ((bad G pred f g).filter fun q => (f q, g q) = p).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [split_card, bound, mass, sum_mul]
  apply sum_le_sum
  rintro ⟨u, v⟩ _
  by_cases h : good G u v
  · rw [if_pos h, zero_mul]
    have he : ((bad G pred f g).filter fun q => (f q, g q) = (u, v)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨hbad, heq⟩ := mem_filter.mp hq
      have hn := (mem_filter.mp hbad).2.2
      obtain ⟨hu, hv⟩ := Prod.mk.inj heq
      exact hn (hu ▸ hv ▸ h)
    rw [he, card_empty]
  · rw [if_neg h]
    apply le_trans _ (H u v h)
    apply card_le_card
    intro q hq
    obtain ⟨hbad, heq⟩ := mem_filter.mp hq
    exact mem_pairFiber.mpr ⟨(mem_filter.mp hbad).2.1, Prod.mk.inj heq⟩

/-- A family of ordered tuples is no larger than any box containing its four corners. -/
theorem card_le_corner_box (T : Finset (Quad V)) (S : Fin 4 → Finset V)
    (h : ∀ q ∈ T, ∀ k, corner q k ∈ S k) : T.card ≤ ∏ k, (S k).card := by
  have hsub : T ⊆ S 0 ×ˢ (S 1 ×ˢ (S 2 ×ˢ S 3)) := by
    intro q hq
    exact mem_product.mpr ⟨h q hq 0, mem_product.mpr ⟨h q hq 1,
      mem_product.mpr ⟨h q hq 2, h q hq 3⟩⟩⟩
  simpa only [card_product, Fin.prod_univ_four, mul_assoc] using card_le_card hsub

/-- With two distinct corner slots pinned, at most two free vertex choices remain. -/
theorem corner_fiber_le [Fintype V] (i j : Fin 4) (hn : i ≠ j) (u v : V) :
    (pairFiber (fun _ => True) (fun q => corner q i) (fun q => corner q j) u v).card ≤
      (Fintype.card V)^2 := by
  let S (k : Fin 4) : Finset V := if k = i then {u} else if k = j then {v} else univ
  calc
    _ ≤ ∏ k, (S k).card := by
      apply card_le_corner_box
      intro q hq k
      obtain ⟨_, hi, hj⟩ := mem_pairFiber.mp hq
      by_cases hki : k = i
      · simpa [S, hki] using hi
      · by_cases hkj : k = j
        · simpa [S, hki, hkj, hn.symm] using hj
        · simp [S, hki, hkj]
    _ = _ := by
      dsimp only [S]
      fin_cases i <;> fin_cases j <;> first | exact (hn rfl).elim | simp +decide [Fin.prod_univ_four, sq]

private theorem weighted_box_le (w a b c t : ℕ) (hw : w ≤ 1 + c) (ha : a ≤ t) (hb : b ≤ t) :
    w * (a * b) ≤ (1 + c) * t^2 := by
  rw [sq]
  exact Nat.mul_le_mul hw (Nat.mul_le_mul ha hb)

set_option linter.unusedVariables false in
/-- Failed test between two specified distinct corner slots (no prior cleaning).
`D` is kept for a uniform interface with the other counting bounds. -/
theorem corner_count [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (D : ∀ x, (G.neighborSet x).ncard ≤ m) (i j : Fin 4) (hn : i ≠ j) :
    (bad G (fun _ => True) (fun q => corner q i) (fun q => corner q j)).card ≤ bound G m := by
  apply bad_le_bound_of_fibers
  intro u v _
  calc
    _ ≤ (Fintype.card V)^2 := corner_fiber_le i j hn u v
    _ = 1 * (Fintype.card V * Fintype.card V) := by simp [sq]
    _ ≤ _ := weighted_box_le _ _ _ _ _ (by omega) (by omega) (by omega)

/-- The two corner slots of each side, in the order used by `side`. -/
private def ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1), (2,3), (0,2), (1,3), (0,3), (1,2)]

private abbrev incident (i : Fin 6) (k : Fin 4) := k = (ends i).1 ∨ k = (ends i).2

private theorem side_join (G : SimpleGraph V) (q : Quad V) (i : Fin 6) :
    side G q i = join G (corner q (ends i).1) (corner q (ends i).2) := by
  fin_cases i <;> rfl

private theorem side_corner_adj (G : SimpleGraph V) {q : Quad V} (hq : cgood G q)
    (i : Fin 6) (k : Fin 4) (hk : incident i k) : G.Adj (side G q i) (corner q k) := by
  have hne : (ends i).1 ≠ (ends i).2 := by fin_cases i <;> decide
  have h := (hq _ _ hne).2.2.join_adj
  rw [side_join]
  rcases hk with rfl | rfl
  · exact h.1.symm
  · exact h.2.symm

/-- At slot `k`, select the constraint for membership in both, only the first,
only the second, or neither of the given sides. -/
private def slot {α : Type*} (i j : Fin 6) (k : Fin 4) (c a b n : α) : α :=
  if incident i k then (if incident j k then c else a) else (if incident j k then b else n)

private theorem apply_slot {α β : Type*} (f : α → β) (i j : Fin 6) (k : Fin 4) (c a b n : α) :
    f (slot i j k c a b n) = slot i j k (f c) (f a) (f b) (f n) := by
  unfold slot
  split <;> split <;> rfl

/-- The three opposite pairs are `(0,1)`, `(2,3)`, `(4,5)`, up to order.
An opposite pair covers each of the four slots once; any other distinct pair
covers one slot twice and leaves one slot free. -/
private theorem slot_prod (i j : Fin 6) (hn : i ≠ j) (c a b n : ℕ) :
    (∏ k, slot i j k c a b n) = if i.val / 2 = j.val / 2 then a^2*b^2 else c*(a*b)*n := by
  rw [Fin.prod_univ_four]
  fin_cases i <;> fin_cases j <;> first
    | exact (hn rfl).elim
    | simp +decide only [slot, ↓reduceIte, sq]; ac_rfl

/-- Sharp box estimate for a fixed ordered pair of side labels after cleaning
the corners. Opposite sides use two neighbors of each label. Adjacent sides
use one common neighbor, one neighbor of each label, and one free corner. -/
theorem side_fiber_le [Fintype V] (G : SimpleGraph V) (i j : Fin 6) (hn : i ≠ j) (u v : V) :
    (pairFiber (cgood G) (fun q => side G q i) (fun q => side G q j) u v).card ≤
      if i.val / 2 = j.val / 2 then (G.neighborSet u).ncard^2 * (G.neighborSet v).ncard^2
      else (G.commonNeighbors u v).ncard * ((G.neighborSet u).ncard * (G.neighborSet v).ncard) *
        Fintype.card V := by
  let C := (G.commonNeighbors u v).toFinset
  let A := (G.neighborSet u).toFinset
  let B := (G.neighborSet v).toFinset
  let S (k : Fin 4) := slot i j k C A B (univ : Finset V)
  calc
    _ ≤ ∏ k, (S k).card := by
      apply card_le_corner_box
      intro q hq k
      obtain ⟨hc, hu, hv⟩ := mem_pairFiber.mp hq
      have hu' (hi : incident i k) : G.Adj u (corner q k) := hu ▸ side_corner_adj G hc i k hi
      have hv' (hj : incident j k) : G.Adj v (corner q k) := hv ▸ side_corner_adj G hc j k hj
      by_cases hi : incident i k <;> by_cases hj : incident j k
      · simpa only [S, slot, if_pos hi, if_pos hj, C, Set.mem_toFinset, mem_commonNeighbors] using
          And.intro (hu' hi) (hv' hj)
      · simpa only [S, slot, if_pos hi, if_neg hj, A, Set.mem_toFinset, mem_neighborSet] using hu' hi
      · simpa only [S, slot, if_neg hi, if_pos hj, B, Set.mem_toFinset, mem_neighborSet] using hv' hj
      · simp [S, slot, hi, hj]
    _ = _ := by
      rw [← slot_prod i j hn]
      apply prod_congr rfl
      intro k _
      change (slot i j k C A B (univ : Finset V)).card = _
      rw [apply_slot Finset.card]
      simp only [C, A, B, ← Set.ncard_eq_toFinset_card', card_univ]

/-- Failed test between two specified distinct sides of a corner-good tuple. -/
theorem side_count [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (D : ∀ x, (G.neighborSet x).ncard ≤ m) (i j : Fin 6) (hn : i ≠ j) :
    (bad G (cgood G) (fun q => side G q i) (fun q => side G q j)).card ≤ bound G m := by
  apply bad_le_bound_of_fibers
  intro u v _
  apply (side_fiber_le G i j hn u v).trans
  have hm : m^2 ≤ Fintype.card V + m^2 := Nat.le_add_left ..
  split
  · have hx (x : V) := (Nat.pow_le_pow_left (D x) 2).trans hm
    simpa only [one_mul] using weighted_box_le 1 _ _ (G.commonNeighbors u v).ncard _
      (by omega) (hx u) (hx v)
  · have huv : (G.neighborSet u).ncard * (G.neighborSet v).ncard ≤ m^2 := by
      rw [sq]; exact Nat.mul_le_mul (D u) (D v)
    rw [mul_assoc]
    exact weighted_box_le _ _ _ _ _ (by omega) (huv.trans hm) (Nat.le_add_right ..)

end
end Erdos713.Stage
