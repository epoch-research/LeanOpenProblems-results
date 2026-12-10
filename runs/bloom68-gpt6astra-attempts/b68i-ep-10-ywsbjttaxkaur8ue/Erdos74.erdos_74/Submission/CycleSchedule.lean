import Submission.OneEdge
import Submission.ShortWalk

/-! A finite schedule of edge restorations yields a coloring by the three-cycle. -/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- The palette sizes needed to restore successively larger edge transversals. -/
def scheduleSize : ℕ → ℕ
  | 0 => 2
  | r + 1 => 2 ^ (r + 1) * scheduleSize r

@[simp] theorem scheduleSize_zero : scheduleSize 0 = 2 := rfl

@[simp] theorem scheduleSize_succ (r : ℕ) :
    scheduleSize (r + 1) = 2 ^ (r + 1) * scheduleSize r := rfl

theorem scheduleSize_even (r : ℕ) : Even (scheduleSize r) := by
  induction r with
  | zero => exact even_two
  | succ r ih => exact ih.mul_left _

theorem scheduleSize_lower_bound (r : ℕ) : r + 2 ≤ scheduleSize r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [scheduleSize_succ]
      have hp : 2 ≤ 2 ^ (r + 1) := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide)
          (Nat.succ_le_succ (Nat.zero_le r))
      have hm := Nat.mul_le_mul_right (scheduleSize r) hp
      omega

theorem scheduleSize_two_le (r : ℕ) : 2 ≤ scheduleSize r := by
  have := scheduleSize_lower_bound r
  omega

/-- Restoring at most `m` edges reduces the even palette parameter by `2 ^ m`.
The deleted pairs need not be edges of the graph. -/
theorem restore_edges {V : Type u} {G : SimpleGraph V} (m D : ℕ)
    (hD : 2 ≤ D) (hEven : Even D) (E : Finset (Sym2 V)) (hcard : E.card ≤ m)
    (hbound : OddBound G (2 ^ m * D + 1))
    (hc : CycleColorable (G.deleteEdges (E : Set (Sym2 V))) (2 ^ m * D)) :
    CycleColorable G D := by
  classical
  induction m generalizing G D E with
  | zero =>
      have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst E
      simpa only [Finset.coe_empty, SimpleGraph.deleteEdges_empty, pow_zero, one_mul] using hc
  | succ m ih =>
      by_cases hE : E = ∅
      · subst E
        apply cycleColorable_mono (Nat.le_mul_of_pos_left D (by positivity))
          hD hEven (hEven.mul_left (2 ^ (m + 1)))
        simpa only [Finset.coe_empty, SimpleGraph.deleteEdges_empty] using hc
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        induction e using Sym2.ind with
        | h u v =>
            have hcard' : (E.erase s(u, v)).card ≤ m := by
              have := Finset.card_erase_add_one he
              omega
            have hp : 2 ^ m * (2 * D) = 2 ^ (m + 1) * D := by
              rw [pow_succ, mul_assoc]
            have hdelete :
                (G.deleteEdges {s(u, v)}).deleteEdges
                    ((E.erase s(u, v)) : Set (Sym2 V)) =
                  G.deleteEdges (E : Set (Sym2 V)) := by
              rw [SimpleGraph.deleteEdges_deleteEdges, Set.singleton_union,
                ← Finset.coe_insert, Finset.insert_erase he]
            refine one_edge D hD hEven u v
              (hbound.mono (Nat.add_le_add_right
                (Nat.le_mul_of_pos_left D (by positivity)) 1)) ?_
            exact ih (G := G.deleteEdges {s(u, v)}) (D := 2 * D)
              (by omega) (even_two.mul_right D) (E := E.erase s(u, v)) hcard'
              (by rw [hp]; exact hbound.of_le (G.deleteEdges_le _))
              (by rw [hdelete, hp]; exact hc)

/-- Small transversals for the scheduled odd-walk bounds force a finite graph
to have a coloring by the three-cycle. -/
theorem finite_cycleColorable_of_transversals {V : Type u} [Finite V]
    (G : SimpleGraph V)
    (h : ∀ r, ∃ E : Finset (Sym2 V), E.card ≤ r ∧
      OddBound (G.deleteEdges (E : Set (Sym2 V))) (scheduleSize (r + 1) + 1)) :
    CycleColorable G 2 := by
  classical
  choose E hcard hbound using h
  let C : ℕ → Finset (Sym2 V) :=
    Nat.rec (E 0) (fun r C => C ∪ E (r + 1))
  let H : ℕ → SimpleGraph V := fun r => G.deleteEdges {e | e ∈ C r}
  have hEzero : E 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard 0))
  have hHzero : H 0 = G := by simp [H, C, hEzero]
  have hEC : ∀ r, E r ⊆ C r := by
    intro r
    cases r with
    | zero => exact Finset.Subset.refl _
    | succ r => exact Finset.subset_union_right
  have hHbound : ∀ r, OddBound (H r) (scheduleSize (r + 1) + 1) := by
    intro r
    exact (hbound r).of_le (SimpleGraph.deleteEdges_anti (hEC r))
  have hHsucc : ∀ r,
      (H r).deleteEdges (E (r + 1) : Set (Sym2 V)) = H (r + 1) := by
    intro r
    ext x y
    simp only [H, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq, Finset.mem_coe]
    change (G.Adj x y ∧ s(x, y) ∉ C r) ∧ s(x, y) ∉ E (r + 1) ↔
      G.Adj x y ∧ s(x, y) ∉ C r ∪ E (r + 1)
    simp only [Finset.mem_union, not_or, and_assoc]
  have hstep : ∀ r, CycleColorable (H (r + 1)) (scheduleSize (r + 1)) →
      CycleColorable (H r) (scheduleSize r) := by
    intro r hc
    exact restore_edges (r + 1) (scheduleSize r) (scheduleSize_two_le r)
      (scheduleSize_even r) (E (r + 1)) (hcard (r + 1))
      (by simpa only [scheduleSize_succ] using hHbound r)
      (by simpa only [hHsucc r, scheduleSize_succ] using hc)
  obtain ⟨L, hL⟩ := exists_oddBound_bipartite_threshold V
  have hterminal : CycleColorable (H L) (scheduleSize L) := by
    apply bipartite_cycleColorable (scheduleSize_two_le L)
    apply hL (H L)
    apply (hHbound L).mono
    have := scheduleSize_lower_bound (L + 1)
    omega
  have hzero : CycleColorable (H 0) (scheduleSize 0) :=
    Nat.decreasingInduction
      (motive := fun r _ => CycleColorable (H r) (scheduleSize r))
      (fun r _ => hstep r) hterminal (Nat.zero_le L)
  simpa only [hHzero, scheduleSize_zero] using hzero

end Erdos74Proof
