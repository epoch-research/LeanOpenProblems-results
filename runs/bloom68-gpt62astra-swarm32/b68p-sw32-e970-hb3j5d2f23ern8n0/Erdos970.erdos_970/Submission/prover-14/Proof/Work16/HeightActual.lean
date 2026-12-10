import Submission.Proof.Work16.HeightEnd
import Submission.Proof.W31.MarkerBaseline
import Submission.Proof.Work32.PhysicalPooled

/-! # Uniform polylogarithmic height for a marked center of a covered interval -/
namespace HeightActual16
open Filter Finset Real CenterJoin28 MarkerBox32 Pass31.Macro14

theorem heightLaw : CenterJoin28.HeightLaw := by
  obtain ⟨c,hc,C,hC,K,hK,hb⟩ := Pass31.eventually_marker_baseline
  obtain ⟨Jp,hJp,hpool⟩ := Physical32.eventually_pooled
  apply HeightEnd16.heightLaw_of_large hc hC.le hK.le (show 0 ≤ Jp by linarith)
  filter_upwards [hb, hpool] with X base pool
  intro A u v hm hl
  let H := ht X u v
  let I := (band (X:ℝ) 0.39 0.40).filter (fun p : ℕ => (p:ℤ)∣(v:ℤ)*(-A)-u)
  let J := (band (X:ℝ) 0.15 0.16).filter (fun p : ℕ => (p:ℤ)∣(v:ℤ)*(-A)-u)
  have hI : ∀ p ∈ I, p.Prime ∧ TopBand X p ∧ (p:ℤ)∣(v:ℤ)*(-A)-u := by
    intro p hp
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, ht⟩ := mem_band.mp hm
    exact ⟨hp, ⟨ht.1,ht.2⟩, ha⟩
  have hJ : ∀ q ∈ J, q.Prime ∧ LowBand X q ∧ (q:ℤ)∣(v:ℤ)*(-A)-u := by
    intro q hq
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq, ht⟩ := mem_band.mp hm
    exact ⟨hq, ⟨ht.1,ht.2⟩, ha⟩
  have hb := base A H I J hl hm.cap (fun p hp => ⟨(hI p hp).1,(hI p hp).2.1⟩)
    (fun q hq => ⟨(hJ q hq).1,(hJ q hq).2.1⟩)
  have he := pool A u v H I J hm.pos hm.cop rfl hl hm.cap hI hJ
  exact ⟨_, hb, he⟩

end HeightActual16
