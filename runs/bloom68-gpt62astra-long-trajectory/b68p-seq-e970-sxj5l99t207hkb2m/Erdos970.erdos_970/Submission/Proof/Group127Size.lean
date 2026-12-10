import Submission.Proof.Group127Cover

/-! # Geometry of a selected box and its physical modulus -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 Real
noncomputable section
variable (F : Family)

theorem group_box {H : ℕ} {g : Key F.r} (hg : g ∈ groups F H) : g.1 ∈ boxes F := (mem_sigma.mp (groups_sub F H hg)).1

theorem group_mode {H : ℕ} {g : Key F.r} (hg : g ∈ groups F H) : g.h ≠ 0 ∧ g.h.natAbs ≤ H := by
  have hm : g.h ∈ modes H := (mem_product.mp (mem_product.mp (mem_sigma.mp (groups_sub F H hg)).2).1).2
  obtain ⟨hh,lo,hi⟩ := (show g.h ≠ 0 ∧ -(H:ℤ) ≤ g.h ∧ g.h ≤ H from ⟨(mem_erase.mp hm).1,mem_Icc.mp (mem_erase.mp hm).2⟩)
  exact ⟨hh,by omega⟩

theorem group_ranges {H : ℕ} {g : Key F.r} (hg : g ∈ groups F H) {L a b c d : ℝ}
    (qt : F.Q ⊆ fullBank L a b) (st : F.S ⊆ fullBank L c d) :
    (L^a ≤ g.Q ∧ 2*(g.Q:ℝ) ≤ L^b) ∧ ∀ i, L^c ≤ g.S i ∧ 2*(g.S i:ℝ) ≤ L^d := by
  obtain ⟨hb,hs⟩ := mem_product.mp (group_box F hg)
  have one {U : Finset ℕ} {lo hi : ℝ} (sub : U ⊆ fullBank L lo hi) {x : ℕ} (h : x ∈ U.image base) :
      L^lo ≤ (x:ℝ) ∧ 2*(x:ℝ) ≤ L^hi := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h; exact (mem_filter.mp (sub hp)).2
  exact ⟨one qt hb,fun i => one st (Fintype.mem_piFinset.mp hs i)⟩

/-- In row-scale notation `X²=N/P`. The lower bound on volume follows
already from the target base provided `2 W² ≤ Q`, without spending slots. -/
theorem modulus_owner {H N : ℕ} {P : ℝ} (p0 : 0<P) (scale : F.X = sqrt (N/P)) {g : Key F.r}
    (hg : g ∈ groups F H) (saving : 2*F.W^2 ≤ g.Q) : (g.m:ℝ)*P ≤ N := by
  have hs := box_spec F (group_box F hg)
  have v := modulus_price F hg
  have hvol : g.Q ≤ g.1.vol := Nat.le_mul_of_pos_right _ (prod_pos (fun i _ => hs.2.1 i))
  have X : F.X^2*P = N := by rw [scale,sq_sqrt (by positivity)]; field_simp
  have ww : 0 < 2*F.W^2 := by have := F.hW; positivity
  apply le_of_mul_le_mul_right _ ww
  calc (g.m:ℝ)*P*(2*F.W^2) ≤ (g.m*g.1.vol:ℝ)*P := by
         rw [mul_right_comm]; gcongr; exact saving.trans (Nat.cast_le.mpr hvol)
       _ ≤ (2*F.X^2*F.W^2)*P := mul_le_mul_of_nonneg_right v.2 p0.le
       _ = _ := by rw [← X]; ring

end
end Erdos970.Research.Group127
