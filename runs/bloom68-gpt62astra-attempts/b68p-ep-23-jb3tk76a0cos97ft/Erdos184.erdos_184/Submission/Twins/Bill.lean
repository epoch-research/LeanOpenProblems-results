import Submission.Twins.Incidence
import Submission.PackOps

/-! A packing invariant that combines under disjoint union: the outside
load of everything spent is at most five times that of the paid primary
edges. This controls future calls for fresh midpoints. -/

noncomputable section
open SimpleGraph Finset
namespace EG.Twins
variable {V : Type*} {G : SimpleGraph V}

open Classical in
structure Bill (G : SimpleGraph V) (S : Finset V) (E K : ES V) (k : ℕ) where
  pack : Pack G
  cost : pack.parts.card ≤ k
  cover : E ⊆ pack.used
  allowed : pack.used ⊆ E ∪ K
  charge : ∀ x ∉ S, load pack.used x ≤ 5 * load E x

open Classical in
def Bill.add_cycle {S : Finset V} {E K B C : ES V} {k k' : ℕ} (a : Bill G S E K k)
    (hc : Good G (B ∪ C)) (hpaid : Disjoint E B) (hKB : Disjoint K B)
    (hfree : Disjoint a.pack.used C) (hC : C ⊆ K)
    (hload : ∀ x ∉ S, load (B ∪ C) x ≤ 5 * load B x) (hcost : k+1 ≤ k') :
    Bill G S (E ∪ B) K k' := by
  have hsep : Disjoint a.pack.used (Pack.single hc).used := by
    rw [Pack.used_single]
    exact disjoint_union_right.mpr ⟨(disjoint_union_left.mpr ⟨hpaid,hKB⟩).mono_left a.allowed, hfree⟩
  refine ⟨a.pack.join (Pack.single hc) hsep, ?_, ?_, ?_, ?_⟩
  · apply (Pack.card_join ..).trans
    simpa using (Nat.succ_le_succ a.cost).trans hcost
  · rw [Pack.used_join, Pack.used_single]
    exact union_subset_union a.cover subset_union_left
  · rw [Pack.used_join, Pack.used_single]
    exact union_subset (a.allowed.trans (union_subset_union subset_union_left Subset.rfl))
      (union_subset_union subset_union_right hC)
  · intro x hx
    rw [Pack.used_join, Pack.used_single, load_union_eq hpaid, Nat.mul_add]
    exact (Capped.load_union_le ..).trans (Nat.add_le_add (a.charge x hx) (hload x hx))

end EG.Twins
