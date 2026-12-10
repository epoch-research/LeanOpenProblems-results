import Submission.Turns
import Submission.Pop

/-! Pairing and repairing ordered turns, followed by simple cycle erasure, costs
at most one cycle per vertex in addition to the parity-correcting edges. -/
namespace EG
open Finset

/-- Pay separately for all members of a finite loopless edge set. -/
theorem pay_singles {E : Edges} {V : Finset ℕ} (ho : On E V) : Pay E E.card := by
  induction E using Finset.induction_on with
  | empty => exact Pay.empty
  | @insert e S hf ih =>
    induction e using Sym2.ind with
    | h x y =>
      have hpay := ih (fun x y he => ho x y (mem_insert_of_mem he))
      have he := Pay.edge x y (ho _ _ (mem_insert_self ..)).2.2
      simpa only [singleton_union, card_insert_of_notMem hf, Nat.add_comm 1] using
        Pay.add (disjoint_singleton_left.mpr hf) he hpay

/-- Linear decomposition in the presence of a two-coloring. -/
theorem pay_bipartite {E : Edges} {V : Finset ℕ} (ho : On E V) (χ : ℕ → Bool)
    (hχ : ∀ x y, s(x,y) ∈ E → χ x ≠ χ y) : Pay E (2 * V.card) := by
  obtain ⟨p⟩ := Turns.partition ho
  have hs : On p.singles V := fun x y h => ho x y (p.cover ▸ mem_union_left _ h)
  have h := Pop.pay_trails p.trails χ p.edge_nodup fun x y he =>
    hχ x y (p.cover ▸ mem_union_right _ (List.mem_toFinset.mpr he))
  rw [← p.cover]
  refine (Pay.add p.disjoint (pay_singles hs) h).weaken ?_
  have le := p.singles_le
  have ht := p.descent_le
  change p.singles.card + (p.trails.map Turns.descents).sum ≤ 2*V.card
  omega

end EG
