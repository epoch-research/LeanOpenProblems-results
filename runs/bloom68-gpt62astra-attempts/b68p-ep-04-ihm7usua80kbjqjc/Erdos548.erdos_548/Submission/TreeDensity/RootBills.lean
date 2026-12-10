import Submission.TreeDensity.Chain

/-! Bills are multiplied by `(n-1)!`, the number of linear orders with a fixed
root omitted. On arc x→y, each gap in each order of the n−2 nonpin labels
corresponds to one such linear order by inserting y. -/
namespace Erdos548.AverageStopping
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def bill (G : SimpleGraph V) (P : V → Finset V → Prop) : ℕ := by
  classical
  exact ∑ x, ∑ y ∈ G.neighborFinset x,
    mass ((univ.erase x).erase y) (miss (P x))

def unit (V : Type*) [Fintype V] : ℕ := Fintype.card V * (Fintype.card V - 1).factorial

theorem bill_le {G : SimpleGraph V} {P Q : V → Finset V → Prop}
    (h : ∀ x S, x ∉ S → Q x S → P x S) : bill G P ≤ bill G Q := by
  classical
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _; apply mass_mono
  intro S hS; apply miss_le; exact h x S (fun hx => (mem_erase.mp (erase_subset _ _ (hS hx))).1 rfl)

theorem bill_join (G : SimpleGraph V) (P Q : V → Finset V → Prop) :
    bill G (fun x => join (P x) (Q x)) ≤ bill G P + bill G Q := by
  classical
  unfold bill; rw [← sum_add_distrib]; apply sum_le_sum; intro x _
  rw [← sum_add_distrib]; exact sum_le_sum fun _ _ => mass_join ..

/-- Add a fresh root at x, joined to the old root y. The available set S is
only ever queried disjoint from x; y itself is *not* in the pool for P y. -/
def push (G : SimpleGraph V) (P : V → Finset V → Prop) (x : V) (S : Finset V) : Prop :=
  ∃ y ∈ S, G.Adj x y ∧ P y (S.erase y)

omit [Fintype V] in
theorem mono_push (G : SimpleGraph V) {P : V → Finset V → Prop} (hP : ∀ x, Monotone (P x))
    (x : V) : Monotone (push G P x) := by
  rintro S T h ⟨y, hy, hxy, H⟩
  exact ⟨y, h hy, hxy, hP y (erase_subset_erase _ h) H⟩

omit [Fintype V] in
/-- The sum of pivotal contributions over any subset of candidate labels is
at most one pivot per permutation. `f` is the decreasing failure indicator. -/
theorem pivots (U N : Finset V) (hN : N ⊆ U) (f : Finset V → ℕ) (hd : Antitone f) :
    ∑ v ∈ N, mass (U.erase v) f ≤ U.card.factorial * f ∅ +
      ∑ v ∈ N, mass (U.erase v) (fun S => f (insert v S)) := by
  let a (v : V) := mass (U.erase v) f
  let b (v : V) := mass (U.erase v) (fun S => f (insert v S))
  have H : ∑ v ∈ U, a v ≤ U.card.factorial * f ∅ + ∑ v ∈ U, b v := by
    change ∑ v ∈ U, mass (U.erase v) f ≤ _; rw [← mass_first U f]; rw [mass_last U f]; omega
  have C : ∑ v ∈ U \ N, b v ≤ ∑ v ∈ U \ N, a v :=
    sum_le_sum fun v _ => mass_mono fun S _ => hd (subset_insert v S)
  rw [← sum_sdiff (f := a) hN, ← sum_sdiff (f := b) hN] at H
  change ∑ v ∈ N, a v ≤ U.card.factorial * f ∅ + ∑ v ∈ N, b v; omega

theorem bill_push (G : SimpleGraph V) (P : V → Finset V → Prop) (hP : ∀ x, Monotone (P x)) :
    bill G (push G P) ≤ unit V + bill G P := by
  classical
  have row (x : V) : ∑ y ∈ G.neighborFinset x, mass ((univ.erase x).erase y) (miss (push G P x)) ≤
      (Fintype.card V - 1).factorial + ∑ y ∈ G.neighborFinset x,
        mass ((univ.erase x).erase y) (miss (P y)) := by
    have hN : G.neighborFinset x ⊆ univ.erase x := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp hy).ne', mem_univ _⟩
    apply (pivots _ _ hN (miss (push G P x)) (fun _ _ h => miss_le (mono_push G hP x h))).trans
    apply add_le_add
    · simp [push, miss, card_erase_of_mem (mem_univ x)]
    · apply sum_le_sum; intro y hy; apply mass_mono; intro S hS
      apply miss_le; intro H
      exact ⟨y, mem_insert_self _ _, (G.mem_neighborFinset x y).mp hy,
        (erase_insert (subset_erase.mp hS).2).symm ▸ H⟩
  have flip : (∑ x, ∑ y ∈ G.neighborFinset x, mass ((univ.erase x).erase y) (miss (P y))) = bill G P := by
    unfold bill; simp_rw [G.neighborFinset_eq_filter, sum_filter]; rw [sum_comm]
    apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
    rw [erase_right_comm (a := x) (b := y), G.adj_comm x y]
  have H := sum_le_sum (s := (univ : Finset V)) (N := ℕ) (fun x _ => row x)
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Nat.cast_id, flip, bill, unit] using H

omit [Fintype V] in
theorem mass_one (U : Finset V) : mass U (fun _ => 1) = (U.card+1).factorial := by
  induction U using Finset.strongInductionOn; rename_i U ih
  rw [mass_last]
  have step (v : V) (hv : v ∈ U) : mass (U.erase v) (fun _ => 1) = U.card.factorial := by
    rw [ih _ (erase_ssubset hv), card_erase_of_mem hv]; have := card_pos.mpr ⟨v,hv⟩; congr 1; omega
  rw [sum_congr rfl step, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.factorial_succ]; ring

end
end Erdos548.AverageStopping
