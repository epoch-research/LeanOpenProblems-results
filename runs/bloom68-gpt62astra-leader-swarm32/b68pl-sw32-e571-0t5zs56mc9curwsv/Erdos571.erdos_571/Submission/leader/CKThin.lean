import Submission.CKPortDef
import Submission.ColorPacking

/-! Selecting representatives of endpoint pairs with disjoint interiors in the light case. -/

namespace Erdos571.CK

open Finset
open scoped Classical

def thinLoss (l L : ℕ) := (l * (l * (L * L)) + 1) * (L + 1)

theorem thinLoss_pos (l L : ℕ) : 0 < thinLoss l L := by unfold thinLoss; positivity

/-- For a collection with bounded endpoint fibers and bounded interior congestion, one can
select a constant fraction with no repeated endpoint pairs or shared interiors. -/
theorem thin_ports {l L : ℕ} {V : Type*} (P : Finset (Port.Word l V))
    (hpair : ∀ uv, (P.filter (fun w ↦ Port.pair w = uv)).card ≤ L)
    (hfoot : ∀ z, (P.filter (fun w ↦ z ∈ Port.foot w)).card ≤ l * (L * L)) :
    ∃ Q ⊆ P, Set.InjOn Port.pair (Q : Set (Port.Word l V)) ∧ (Q : Set (Port.Word l V)).PairwiseDisjoint Port.foot ∧
      P.card ≤ thinLoss l L * Q.card := by
  obtain ⟨S, hSP, hS, hcard⟩ := PathPacking.disjoint_thinning P Port.foot l (l*(L*L))
    (fun w _ ↦ Port.card_foot_le w) hfoot
  let f (w : Port.Word l V) : Finset (V × V) := {Port.pair w}
  have hfreq (z : V × V) : (S.filter fun w ↦ z ∈ f w).card ≤ L := calc
    _ ≤ (P.filter (fun w ↦ Port.pair w = z)).card :=
      card_le_card (fun w hw ↦ mem_filter.mpr ⟨hSP (mem_filter.mp hw).1, by
        simpa only [f, mem_singleton, eq_comm] using (mem_filter.mp hw).2⟩)
    _ ≤ _ := hpair z
  obtain ⟨Q, hQS, hQ, hc⟩ := PathPacking.disjoint_thinning S f 1 L (fun _ _ ↦ by simp [f]) (by convert! hfreq)
  refine ⟨Q, hQS.trans hSP, ?_, fun i hi j hj hij ↦ hS (hQS hi) (hQS hj) hij, ?_⟩
  · intro w hw v hv eq
    by_contra hne
    apply Finset.disjoint_left.mp (hQ hw hv hne) (show Port.pair w ∈ f w by simp [f])
    simpa only [f, mem_singleton] using eq
  · calc
      _ ≤ S.card * (l*(l*(L*L))+1) := hcard
      _ ≤ (Q.card * (1*L+1)) * (l*(l*(L*L))+1) := Nat.mul_le_mul_right _ hc
      _ = _ := by unfold thinLoss; ring

end Erdos571.CK
