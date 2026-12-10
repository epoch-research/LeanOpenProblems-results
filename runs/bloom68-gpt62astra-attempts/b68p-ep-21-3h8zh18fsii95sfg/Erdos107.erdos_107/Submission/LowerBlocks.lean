import Submission.LowerPlacement
import Submission.LowerBounds

/-!
# Binomial blocks and row assembly

`block a b` has size `choose (a+b) b`. At a high join its left child has one
less unit of cup capacity and its right child one less unit of cap capacity.

`row m k` contains blocks of sizes `choose m j` for `0 ≤ j ≤ k`. On
prepending the block for `k+1`, its cup bound and the old row's cap bound
sum to `m+1`. Thus full rows of size `2^m` have polygon bound `m+1`.
-/

open EuclideanGeometry

namespace Erdos107.Lower

noncomputable section

lemma Bounds.shift {s : Finset ℝ²} {u d g : ℕ} (h : Bounds s u d g) (v : ℝ²) :
    Bounds (shift v s) u d g := by
  refine ⟨h.regular.shift v, ?_⟩
  intro t ht
  obtain ⟨a, ha, heq⟩ := Finset.subset_map_iff.mp ht
  change t = Erdos107.Lower.shift v a at heq
  subst t
  rw [card_shift]
  obtain ⟨cu, ca, fr⟩ := h.sizes a ha
  exact ⟨fun ht => cu (onTriples_shift.mp ht), fun ht => ca (onTriples_shift.mp ht),
    fun ht => fr ht.unshift⟩

lemma card_highJoin (l r : Finset ℝ²) : (highJoin l r).card = l.card + r.card := by
  rw [highJoin, Finset.card_union_of_disjoint (high_shift l r).disjoint, card_shift]

lemma bounds_highJoin {l r : Finset ℝ²} {u d g u' d' g' : ℕ} (hl : Bounds l u d g)
    (hr : Bounds r u' d' g') :
    Bounds (highJoin l r) (max (u + 1) u') (max d (d' + 1)) (max (max g g') (u + d')) :=
  bounds_union hl (hr.shift _) (high_shift l r)

lemma bounds_singleton (p : ℝ²) : Bounds {p} 1 1 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  · intro a ha b hb c hc hab _
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
    exact hab.false.elim
  · intro t ht
    have h : t.card ≤ 1 := by simpa using Finset.card_le_card ht
    exact ⟨fun _ => h, fun _ => h, fun _ => h⟩

/-- A single binomial coefficient, realized by Pascal's binary recursion. -/
def block : ℕ → ℕ → Finset ℝ²
  | 0, _ => {0}
  | _ + 1, 0 => {0}
  | a + 1, b + 1 => highJoin (block a (b + 1)) (block (a + 1) b)
termination_by a b => a + b

theorem block_spec (a b : ℕ) :
    (block a b).card = (a + b).choose b ∧ Bounds (block a b) (a + 1) (b + 1) (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    rw [block]
    exact ⟨by simp, (bounds_singleton 0).weaken (by omega) (by omega) (by omega)⟩
  | succ a iha =>
    induction b with
    | zero =>
      rw [block]
      exact ⟨by simp, (bounds_singleton 0).weaken (by omega) (by omega) (by omega)⟩
    | succ b ihb =>
      obtain ⟨lc, lb⟩ := iha (b + 1)
      obtain ⟨rc, rb⟩ := ihb
      rw [block]
      constructor
      · rw [card_highJoin, lc, rc, Nat.add_succ (a + 1) b, Nat.choose_succ_succ,
          show a + (b + 1) = a + 1 + b by omega]
        exact Nat.add_comm _ _
      · exact (bounds_highJoin lb rb).weaken (by omega) (by omega) (by omega)

/-- Accumulate a row from `choose m 0` to `choose m k`, putting each new block on the left. -/
def row (m : ℕ) : ℕ → Finset ℝ²
  | 0 => {0}
  | b + 1 => highJoin (block (m - (b + 1)) (b + 1)) (row m b)

theorem row_spec (m k : ℕ) (hk : k ≤ m) :
    (row m k).card = ∑ j ∈ Finset.range (k + 1), m.choose j ∧
    Bounds (row m k) (m + 1) (k + 1) (m + 1) := by
  induction k with
  | zero =>
    rw [row]
    exact ⟨by simp, (bounds_singleton 0).weaken (by omega) (by omega) (by omega)⟩
  | succ b ih =>
    obtain ⟨rc, rb⟩ := ih (by omega)
    obtain ⟨lc, lb⟩ := block_spec (m - (b + 1)) (b + 1)
    rw [row]
    constructor
    · rw [card_highJoin, lc, rc, Nat.sub_add_cancel hk, Finset.sum_range_succ _ (b + 1)]
      exact Nat.add_comm _ _
    · exact (bounds_highJoin lb rb).weaken (by omega) (by omega) (by omega)

theorem full_row (m : ℕ) : (row m m).card = 2 ^ m ∧ Bounds (row m m) (m + 1) (m + 1) (m + 1) := by
  simpa only [Nat.sum_range_choose] using row_spec m m le_rfl

end
end Erdos107.Lower
