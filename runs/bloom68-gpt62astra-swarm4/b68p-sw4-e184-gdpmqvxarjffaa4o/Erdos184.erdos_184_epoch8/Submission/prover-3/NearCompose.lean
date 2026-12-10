import Submission.NearTargets
import Submission.CutPartition
import Submission.NearNums
import Submission.KernelLemmas

/-! Compose the two near-dense steps on a single cut-dense partition. -/

namespace EG
open SimpleGraph
universe u

/-- The poor step pays for the edges outside its packet; the rich step pays for
all the packet edges outside the small pool. Their budgets and edge multisets add. -/
theorem nearCompose (poor : PoorStep.{u}) (rich : RichStep.{u}) : NearStep.{u} := by
  classical
  intro V _ _ S E z k hk hkz hz hn hOn hdeg
  let G := fromEdgeSet (E : Set (Sym2 V))
  have h := NearNums.bounds hk hkz (by omega : 200 ≤ z) hn
  have hδ (x : V) (hx : x ∈ S) : (S.card : ℝ) / z ≤ degreeOn G S x := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr h.z_pos : (0 : ℝ) < z)).2
    rw [mul_comm]
    exact_mod_cast hdeg x hx
  obtain ⟨P, hcount, hparts⟩ := cutDensePartition_with_count G S (NearNums.d z)
    ((S.card : ℝ) / z) h.density.1.le hδ
  have ht := h.part_count hcount
  have hs (C) (hC : C ∈ P.parts) := h.part_order (hparts C hC).2
  obtain ⟨D⟩ := poor S E z P hOn hz hn ht hs (fun C hC ↦ (hparts C hC).1)
  obtain ⟨B, F, hB, hF, hOnF, hpaid⟩ := rich S E z k P D hOn hk hkz hz hn ht hs
  refine ⟨B, F, hB, hF.trans D.sub, hOnF, ?_⟩
  have edges : (E \ D.data).val + (D.data \ F).val = (E \ F).val :=
    tsub_add_tsub_cancel (Finset.val_le_iff.mpr D.sub) (Finset.val_le_iff.mpr hF)
  rw [← edges]
  have budget : 100 * S.card + 100 * S.card ≤ 1000 * S.card := by omega
  exact (D.paid.add hpaid).mono budget

end EG
