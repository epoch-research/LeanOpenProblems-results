import Submission.NearTargets
import Submission.NearNums
import Submission.CutPartition
import Submission.KernelLemmas

/-! Assembly of the numerical, partition and packing stages in a near-dense host. -/
namespace EG
open SimpleGraph
universe u

theorem near_of_components (poor : PoorStep.{u}) (rich : RichStep.{u}) : NearStep.{u} := by
  intro V _ _ S E z k hk hkz hz hn hOn hdeg
  classical
  let G : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))
  have hNums := NearNums.bounds hk hkz (show 200 ≤ z by omega) hn
  let n := S.card
  have hz' : (0:ℝ)<z := Nat.cast_pos.mpr hNums.z_pos
  have hd : ∀ x ∈ S, (n:ℝ)/z ≤ degreeOn G S x := by
    intro x hx
    apply (div_le_iff₀ hz').2
    exact_mod_cast (by simpa [Nat.mul_comm, G, n] using hdeg x hx : n ≤ degreeOn G S x * z)
  obtain ⟨P, hparts, hcert⟩ := cutDensePartition_with_count G S (NearNums.d z) ((n:ℝ)/z)
    hNums.density.1.le hd
  have hp := hNums.part_count hparts
  have ho (C) (hC : C ∈ P.parts) := hNums.part_order (hcert C hC).2
  obtain ⟨T⟩ := poor S E z P hOn hz hn hp ho (fun C hc ↦ (hcert C hc).1)
  obtain ⟨B,F,hKB,hFT,hBF,hh⟩ := rich S E z k P T hOn hk hkz hz hn hp ho
  refine ⟨B,F,hKB,hFT.trans T.sub, hBF, ?_⟩
  have add : (E \ T.data).val + (T.data \ F).val = (E \ F).val := by
    rw [Finset.sdiff_val, Finset.sdiff_val, Finset.sdiff_val]
    rw [← add_tsub_assoc_of_le (Finset.val_le_iff.mpr hFT),
      tsub_add_cancel_of_le (Finset.val_le_iff.mpr T.sub)]
  rw [← add]
  exact (T.paid.add hh).mono (by omega)
end EG
