import Submission.CatPowerBridge
import Submission.CatExpose
import Submission.CatScale
import Submission.PortInactive

/-! # The no-active-path case for the actual anchored caterpillar -/
namespace Erdos571
open Filter SimpleGraph Finset

/-- The absence of all active short paths forces the target uniformly inside every dense
spanning subgraph. `S.n` and `S.D` remain the scales of the original sequence. -/
theorem no_active_dense {n e m t : ℕ} (hne : n+1 ≤ e) (hm : 0 < m) (ht : 0 < t)
    (S : HostSeq) (hb : S.Bounded) (hn : ∀ i, 0 < S.n i)
    (hD : Tendsto S.D atTop atTop) (hp : Port.PathSmall S (m+1))
    (hg : S.Grows (Cat.shadowScale (m+1) n e)) (Q : ℕ) (hQ : 0 < Q) :
    open Classical in ∀ᶠ i in atTop, ∀ H : SimpleGraph (Fin (S.n i)), H ≤ S.G i →
      S.n i * S.D i ≤ Q * #H.edgeFinset → ((Pattern.ratCaterpillar hne).anchored m).power t ⊑ H := by
  classical
  obtain ⟨lab, parent, he⟩ := Pattern.ratCaterpillar_presentation hne
  have hbal := Pattern.ratCaterpillar_balanced hne
  rw [he] at hbal ⊢
  let p (r : Fin (e-n)) := (parent r).val
  have hbound : Cat.IntervalBound p n e := by
    simpa only [Fintype.card_fin] using Cat.intervalBound_of_balanced_endpoints lab parent
      _ (Pattern.caterpillar_endpt_spine lab parent) (Pattern.caterpillar_endpt_leaf lab parent) hbal
  have hB : Cat.InRegions p (m+1) n (Cat.reg p (m+1) 0 n) := ⟨0,n,Nat.zero_le n,le_rfl,rfl⟩
  have F := (Cat.catSystem p n (show 2 ≤ m+1 by omega)).forces S hb hn hD hp
    (fun _ region ↦ Cat.rootGrowth_of_intervalBound S hn (Nat.succ_pos _) hg hbound region) hB
  filter_upwards [F t Q hQ] with i hi H hHG he
  obtain ⟨b⟩ := hi H hHG he
  exact Cat.anchored_power_subgraph lab parent ht b

end Erdos571
