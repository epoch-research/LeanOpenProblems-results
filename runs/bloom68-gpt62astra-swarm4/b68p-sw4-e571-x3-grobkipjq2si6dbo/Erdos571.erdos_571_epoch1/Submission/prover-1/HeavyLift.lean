import Submission.HeavyFrame
import Submission.HeavyPad
import Submission.HeavyPrune
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Lift the rich pairs in a frame to a dense weighted graph of possible last edges. -/

namespace Erdos571.Heavy
open Finset

private def Reaches {V : Type*} (G : SimpleGraph V) (n : ℕ) (x p : V) : Prop :=
  ∃ q : Seq V n, Follows G q ∧ q 0 = x ∧ q (Fin.last n) = p

open scoped Classical in
/-- If there were at most `C` possible penultimate vertices, they would form a forbidden
set blocking every path for this rich pair. The penultimate vertex is internal since `0 < n`. -/
private theorem rich_penultimates {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n C : ℕ}
    {x y : V} (hn : 0 < n) (hr : Rich G (n+1) C x y) :
    C < (univ.filter fun p ↦ Reaches G n x p ∧ G.Adj p y).card := by
  classical
  apply lt_of_not_ge
  intro hsmall
  obtain ⟨q, hq, _, hx, hy, avoid⟩ := hr _ hsmall
  apply avoid (Fin.last n).castSucc (by change n ≠ 0; omega) (by change n ≠ n+1; omega)
  refine mem_filter.mpr ⟨mem_univ _, ⟨fun j ↦ q j.castSucc, fun j ↦ hq j.castSucc, hx, rfl⟩, ?_⟩
  rw [← hy]
  exact hq (Fin.last n)

open scoped Classical in
/-- Total row cost, counted instead by the starting vertex of each reachable pair. -/
private theorem sum_reach_cost {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D n : ℕ) (hD : ∀ v, G.degree v ≤ D) (X : Finset V) :
    (∑ p : V, (X.filter fun x ↦ Reaches G n x p).card) ≤ X.card * D^n := by
  classical
  calc
    _ = ∑ x ∈ X, (univ.filter fun p ↦ Reaches G n x p).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := univ) (Reaches G n)).symm
    _ ≤ _ := by
      apply X.sum_le_card_nsmul (fun x ↦ (univ.filter (Reaches G n x)).card) (D^n)
      intro x _
      refine (card_le_card ?_).trans (count_reach G D hD n x)
      intro p hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩

open scoped Classical in
/-- Summing a last-edge column counts each rich starting point at least `C+1` times. -/
private theorem rich_column_weight {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n C : ℕ}
    {y : V} (hn : 0 < n) (A : Finset V) (hA : ∀ x ∈ A, Rich G (n+1) C x y) :
    (C+1) * A.card ≤ ∑ p : V, (A.filter fun x ↦ Reaches G n x p ∧ G.Adj p y).card := by
  classical
  calc
    _ = A.card * (C+1) := Nat.mul_comm ..
    _ ≤ ∑ x ∈ A, (univ.filter fun p ↦ Reaches G n x p ∧ G.Adj p y).card :=
      A.card_nsmul_le_sum (fun x ↦ (univ.filter fun p ↦ Reaches G n x p ∧ G.Adj p y).card)
        (C+1) fun x hx ↦ rich_penultimates hn (hA x hx)
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := univ)
      (fun x p ↦ Reaches G n x p ∧ G.Adj p y)

/-- For a sufficiently large degree scale, a frame forces a double hub. -/
theorem frame_obstructs (k s l E : ℕ) (hl : 2 ≤ l) (hlk : l ≤ k) (hE : 1 ≤ E) :
    ∃ C D₀ : ℕ, 1 ≤ D₀ ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ), D₀ ≤ D → (∀ v, G.degree v ≤ D) → Frame G l C E D → Nonempty (DoubleHub G k s) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  obtain ⟨B, hpad⟩ := heavy_pad k s (n+1) E (by omega) hlk
  let C := 2 * E * B + B + 1
  refine ⟨C, max 1 (E * B), le_max_left .., ?_⟩
  intro V _ G _ D hD₀ hD F
  have hDpos : 0 < D := (le_max_left 1 (E * B)).trans hD₀
  have hX : B ≤ F.X.card := Nat.le_of_mul_le_mul_left
    (((le_max_right 1 (E * B)).trans hD₀).trans F.x_lower) hE
  let A (y : V) := F.X.filter fun x ↦ Rich G (n+1) C x y
  let W (p y : V) := ((A y).filter fun x ↦ Reaches G n x p ∧ G.Adj p y).card
  let α (p : V) := (F.X.filter fun x ↦ Reaches G n x p).card
  let β (_ : V) := F.X.card
  let m := ∑ y ∈ F.Y, (A y).card
  have hmass : D^(n+1) ≤ E * m := F.mass
  have hm : 0 < m := Nat.pos_of_mul_pos_left ((Nat.pow_pos hDpos).trans_le hmass)
  have hcap : ∀ p ∈ (univ : Finset V), ∀ y ∈ F.Y, W p y ≤ α p ∧ W p y ≤ β y := by
    intro p _ y _
    constructor
    · apply card_le_card
      intro x hx
      obtain ⟨hx, hr, _⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hr⟩
    · exact (card_filter_le ..).trans (card_filter_le ..)
  have adj_of_pos {p y : V} (h : 0 < W p y) : G.Adj p y := by
    obtain ⟨x, hx⟩ := card_pos.mp h
    exact (mem_filter.mp hx).2.2
  -- Each side's total cost is bounded by the frame's degree scale to the power `l`.
  have hα : (∑ p, α p) ≤ D^(n+1) := calc
    _ ≤ F.X.card * D^n := sum_reach_cost G D n hD F.X
    _ ≤ D * D^n := Nat.mul_le_mul_right _ F.x_upper
    _ = _ := (pow_succ' ..).symm
  have hβ : (∑ y ∈ F.Y, β y) ≤ D^(n+1) := calc
    _ = F.Y.card * F.X.card := by simp [β]
    _ ≤ D^n * D := Nat.mul_le_mul F.y_upper F.x_upper
    _ = _ := (pow_succ ..).symm
  have hweight : (C+1) * m ≤ ∑ p, ∑ y ∈ F.Y, W p y := calc
    _ = ∑ y ∈ F.Y, (C+1) * (A y).card := mul_sum ..
    _ ≤ ∑ y ∈ F.Y, ∑ p, W p y := sum_le_sum fun y _ ↦
      rich_column_weight (by omega) (A y) (fun _ hx ↦ (mem_filter.mp hx).2)
    _ = _ := sum_comm
  have hdense : B * ((∑ p, α p) + ∑ y ∈ F.Y, β y) < ∑ p, ∑ y ∈ F.Y, W p y := calc
    _ ≤ B * (D^(n+1) + D^(n+1)) := Nat.mul_le_mul_left B (Nat.add_le_add hα hβ)
    _ = (2 * B) * D^(n+1) := by ring
    _ ≤ (2 * B) * (E * m) := Nat.mul_le_mul_left _ hmass
    _ = (2 * E * B) * m := by ac_rfl
    _ < (C+1) * m := Nat.mul_lt_mul_of_pos_right (by dsimp [C]; omega) hm
    _ ≤ _ := hweight
  obtain ⟨P, _, Y, hY, hPne, hYne, dP, dY⟩ := weighted_prune_on univ F.Y W α β B hcap hdense
  refine hpad G F.hub F.X P Y hX hPne hYne F.neighbors ?_ ?_ ?_
  · intro p hp
    refine (dP p hp).trans (card_le_card ?_)
    intro y h
    simp only [mem_filter] at h ⊢
    exact ⟨h.1, adj_of_pos h.2⟩
  · intro y hy
    refine (dY y hy).trans (card_le_card ?_)
    intro p h
    simp only [mem_filter] at h ⊢
    exact ⟨h.1, (adj_of_pos h.2).symm⟩
  · intro y hy
    apply (F.uniform y (hY hy)).trans
    apply Nat.mul_le_mul_left E (card_le_card (F.X.monotone_filter_right ?_))
    intro x _ hx S hS
    exact hx S (hS.trans (show B ≤ C by dsimp [C]; omega))

end Erdos571.Heavy
