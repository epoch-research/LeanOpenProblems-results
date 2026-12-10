import Submission.TwinLayoutPort
import Submission.TwinPartitionComplex

/-! # Plane partition: TwinLayoutActual -/
namespace Erdos104.TwinNames
theorem port_of_ham (ham : HamPort) : Port layoutFactor := by
  intro Q a b c r x T n K hk hkn ha hb marks
  obtain ⟨D⟩ := complex_names ham T a b c Subtype.val r x hk hkn ha hb (fun e _ => by
    obtain ⟨_,ho,_,⟨⟨_,ac,bc⟩,qa,qb,qc⟩,⟨⟨_,ax,bx⟩,ra,rb,rx⟩⟩ := marks e
    exact ⟨ac,ax,bc,bx,qa,qb,qc,ra,rb,rx,ho⟩)
  exact ⟨D.l,D.s,D.wa,D.wb,D.na,D.nb,D.visits⟩
end Erdos104.TwinNames
