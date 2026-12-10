import Submission.E713.MixedLinkFibers
import Submission.E713.MixedLinkPath

/-! # Charging the whole mixed link by a reversible orientation -/
namespace E713.MixedLink
open Finset
open scoped Classical BigOperators
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : Data X Y} {K L b : ℕ}

/-- Charge an extension when the path rank does not increase (ties may be charged twice). -/
def Data.claim (d : Data X Y) (p : Site X Y) (y t : Y) :=
  (d.cell p y t).filter fun B ↦ d.rank (p.flip t B) ≤ d.rank p

def Data.charged (d : Data X Y) (p : Site X Y) := ∑ y, ∑ t, (d.claim p y t).card

private def reverseTicket : Equiv.Perm (Site X Y × Y × Y × Pair X) where
  toFun := fun ⟨p,y,t,B⟩ ↦ (p.flip t B,y,p.h,p.a)
  invFun := fun ⟨p,y,t,B⟩ ↦ (p.flip t B,y,p.h,p.a)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

private theorem claim_card (d : Data X Y) (p : Site X Y) (y t : Y) :
    (d.claim p y t).card = ∑ B, if Ext d p y t B ∧ d.rank (p.flip t B) ≤ d.rank p then 1 else 0 := by
  simp only [Data.claim,Data.cell,filter_filter,card_filter]

/-- Summing over the original link degrees, each ticket or its reverse is charged. -/
theorem E_le_charged (d : Data X Y) : d.E ≤ 2 * ∑ p, d.charged p := by
  let v : Site X Y × Y × Y × Pair X → ℕ := fun ⟨p,y,t,B⟩ ↦ if Ext d p y t B then 1 else 0
  let w : Site X Y × Y × Y × Pair X → ℕ := fun ⟨p,y,t,B⟩ ↦
    if Ext d p y t B ∧ d.rank (p.flip t B) ≤ d.rank p then 1 else 0
  calc
    d.E = ∑ z, v z := by simp only [Fintype.sum_prod_type,Data.E,Data.deg,Data.cell,card_filter,v]
    _ ≤ ∑ z, (w z + w (reverseTicket z)) := by
      apply sum_le_sum
      rintro ⟨p,y,t,B⟩ _
      change (if Ext d p y t B then 1 else 0) ≤
        (if Ext d p y t B ∧ d.rank (p.flip t B) ≤ d.rank p then 1 else 0) +
        (if Ext d (p.flip t B) y p.h p.a ∧ d.rank p ≤ d.rank (p.flip t B) then 1 else 0)
      by_cases e : Ext d p y t B
      · rcases le_total (d.rank (p.flip t B)) (d.rank p) with hh|hh <;> simp [e,e.rev,hh]
      · simp [e]
    _ = 2 * ∑ z, w z := by rw [sum_add_distrib,Equiv.sum_comp reverseTicket w,two_mul]
    _ = _ := by simp only [Fintype.sum_prod_type,Data.charged,claim_card,w]

/-- Ignore disjointness here: this larger set of positions is only used for the
point-charge budget. Crucially, `a` and the own hub `u` must both belong to `F h`. -/
def Data.siteWeight (d : Data X Y) (w : Pair X → Pair X → ℕ) (p : Site X Y) : ℕ :=
  if p.h ∈ d.H ∧ p.a ∈ d.F p.h ∧ p.u ∈ d.F p.h ∧ p.v ∈ d.W then w p.a p.v else 0

def Data.pointWeight (d : Data X Y) (L : ℕ) (A V : Pair X) := (d.R A V + d.R V A) * L^2

private theorem charged_bound (hf : d.Free) (bd : Bounds d K L b) (p : Site X Y) :
    4 * d.charged p ≤ d.deg p + 116 * d.siteWeight (d.pointWeight L) p := by
  by_cases hg : Good d p
  · obtain ⟨Z,P,hz,hp,cover⟩ := blockers hf bd p
    have hcell (y t : Y) : 4*(d.claim p y t).card ≤ (d.cell p y t).card +
        4*(if y ∈ P then (d.cell p y t).card else 0) +
        4*(if t ∈ P then (d.cell p y t).card else 0) := by
      have hsub : (d.claim p y t).card ≤ (d.cell p y t).card := card_le_card (filter_subset ..)
      by_cases hy : y ∈ P <;> by_cases ht : t ∈ P <;> simp only [hy,ht,if_true,if_false] <;>
        try omega
      have hc : d.claim p y t ⊆ hits (d.cell p y t) Z := by
        intro B hB
        obtain ⟨he,hr⟩ := mem_filter.mp hB
        have hc' := cover y t B ((mem_cell d).mp he) hr
        exact hit_iff.mpr ⟨he,by tauto⟩
      have := physical_charge d p y t hz
      have := card_le_card hc
      omega
    have all := sum_le_sum (s := (univ : Finset Y)) fun y _ ↦
      sum_le_sum (s := (univ : Finset Y)) fun t _ ↦ hcell y t
    simp only [sum_add_distrib,← mul_sum] at all
    have hm : (∑ y, ∑ t, if y ∈ P then (d.cell p y t).card else 0) ≤ 29 * (d.R p.a p.v * L^2) := by
      simp only [sum_ite_irrel,sum_const_zero,sum_ite_mem_eq]
      exact (sum_le_card_nsmul _ _ _ (fun y _ ↦ middle_charge bd p y)).trans (Nat.mul_le_mul_right _ hp)
    have hs : (∑ y, ∑ t, if t ∈ P then (d.cell p y t).card else 0) ≤ 29 * (d.R p.v p.a * L^2) := by
      rw [sum_comm]; simp only [sum_ite_irrel,sum_const_zero,sum_ite_mem_eq]
      exact (sum_le_card_nsmul _ _ _ (fun t _ ↦ spoke_charge bd p t)).trans (Nat.mul_le_mul_right _ hp)
    change 4 * d.charged p ≤ d.deg p + 4*_ + 4*_ at all
    rw [Data.siteWeight,if_pos ⟨hg.hH,hg.aF,hg.uF,hg.vW⟩,Data.pointWeight,Nat.add_mul]
    omega
  · have hn y t : d.claim p y t = ∅ := eq_empty_iff_forall_notMem.mpr fun B hB ↦
      hg (((mem_cell d).mp (mem_filter.mp hB).1).good)
    simp [Data.charged,hn]

/-- The physical charge has been absorbed using the sum of the *original* site degrees. -/
theorem E_point_budget (hf : d.Free) (bd : Bounds d K L b) :
    d.E ≤ 116 * ∑ p, d.siteWeight (d.pointWeight L) p := by
  have h := sum_le_sum (s := (univ : Finset (Site X Y))) fun p _ ↦ charged_bound hf bd p
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [← Data.E] at h
  have := E_le_charged d
  omega

end
end E713.MixedLink
