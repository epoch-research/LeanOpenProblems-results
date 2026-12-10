import Submission.ExteriorSpare
import Submission.GeomPort
namespace Erdos104.GeomPort
noncomputable section
open Polynomial SupportMonodromy
theorem actualHigh : HighLaw := by
  intro F hf hpos hsize hq l hhigh
  obtain ⟨v⟩ := ExteriorFold.exists_witness F hf hpos hsize hq l hhigh
  have := ExteriorSpare.product_isDomain (hf v.i) (hpos v.i)
  have hn := ExteriorSpare.discriminant_not_square (hf v.i) v.high
  have hi : AlgebraicIndependent ℂ ![u 0,u 1] := (genericCenter ℂ).independent_map (L := L)
  refine ⟨v.i,v.high,?_⟩
  filter_upwards [ExteriorTag.eventually_good_real v] with t ht
  intro xs hx hc d hd hsp H hH
  have hg : ExteriorTag.Good v (fun _ ↦ α t) (fun _ ↦ β t) := by
    simpa [α,β,mul_comm (t : ℂ) Complex.I] using ht
  have hnz : α t ≠ 0 ∨ β t ≠ 0 := by
    by_contra! h
    have hsum : α t + β t = 1 := by unfold α β; ring
    simp [h.1,h.2] at hsum
  obtain ⟨S,hS,hres,hm,hs⟩ := ExteriorTag.fold_tag_H v hf hn (u 0) (u 1) hi xs hx hc d hd hsp
    (fun _ ↦ α t) (fun _ ↦ β t) hnz hg H hH
  exact ⟨v.K,inferInstance,inferInstance,inferInstance,S,hS,hres,hm,hs⟩
end
end Erdos104.GeomPort
