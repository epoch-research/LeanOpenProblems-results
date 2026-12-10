import Submission.Proof.Group127Size
import Submission.Proof.Group127Identity

/-! # Bounded physical score on every integer lookup

The absolute value is taken *after* the signed mode sum over slots (or
after both means). The only height condition is the same `2H<p` used
for the common signed low-mode list. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126
open scoped BigOperators Classical
noncomputable section
variable (F : Family)

theorem centered {h : ℤ} {H p a : ℕ} (hh : h.natAbs ≤ H) (sep : 2*H < p) (ap : 0<a) :
    2*|(h:ℝ)*((p*a:ℕ):ℝ)⁻¹| ≤ 1 := by
  have hp : 0<p := by omega
  have z : (0:ℝ)<(p*a:ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hp ap)
  rw [abs_mul,abs_of_pos (inv_pos.mpr z),← mul_assoc,← div_eq_mul_inv,div_le_one z]
  rw [← Int.cast_abs,← Nat.cast_natAbs]; exact_mod_cast (show 2*h.natAbs ≤ p*a from
    (Nat.mul_le_mul_left 2 hh).trans (sep.le.trans (Nat.le_mul_of_pos_right p ap)))

theorem entry_unit (N b k H p R : ℕ) (sep : 2*H<p) {g : Key F.r} (hg : g ∈ groups F H) (q : ℕ) (u : Fin F.r → ℕ) :
    ‖entry F N b k H p R g q u‖ ≤ 1 := by
  classical
  unfold entry; split_ifs with ok
  · obtain ⟨_,ha,_,_,_,_,eu,_,_⟩ := (mask_iff F H g q u).mp ok
    have hpr := F.banks.targetPrime _ (F.banks.targets (mem_names.mp ha).1)
    have qp : 0<q := hpr.pos
    have up : 0<∏ i,u i := prod_pos fun i _ => (F.banks.slotPrime _ (eu ▸ row_mem F ha i : u i ∈ F.S)).pos
    have mp := (modulus_price F hg).1
    have hp : 0<p := by omega
    have sp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp mp) qp) up
    let _ : NeZero (p*g.m*q*∏ i,u i) := ⟨sp.ne'⟩
    obtain ⟨hn,hh⟩ := group_mode F hg
    have half := centered hh sep (Nat.mul_pos (Nat.mul_pos mp qp) up)
    rw [mode_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,show ∀ z : ZMod (p*g.m*q*∏ i,u i), ‖ZMod.stdAddChar z‖ = 1 from fun _ => Circle.norm_coe _,one_mul]
    exact mul_le_one₀ (tariff_unit ..) (norm_nonneg _) (numerical_unit _ _ _ (inv_pos.mpr (Nat.cast_pos.mpr sp)) hn (by simpa only [Nat.mul_assoc] using half))
  · simp

theorem inner_unit (N b k H p R : ℕ) (sep : 2*H<p) {g : Key F.r} (hg : g ∈ groups F H) (q : ℕ) :
    ‖inner F N b k H p R g q‖ ≤ 1 := by
  have hr := (box_spec F (group_box F hg)).2.1
  have ne : g.1.rows.Nonempty := card_pos.mp (by rw [Box.card_rows]; exact prod_pos fun i _ => hr i)
  exact (RCLike.norm_expect_le (K := ℝ)).trans (expect_le ne fun u _ => entry_unit F N b k H p R sep hg q u)

theorem joint_le (N b k H p R : ℕ) (g : Key F.r) : ‖joint F N b k H p R g‖ ≤ qscore F N b k H p R g :=
  RCLike.norm_expect_le (K := ℝ)

theorem qscore_unit (N b k H p R : ℕ) (sep : 2*H<p) {g : Key F.r} (hg : g ∈ groups F H) :
    qscore F N b k H p R g ≤ 1 := by
  have ne : (ints g.Q).Nonempty := card_pos.mp (card_ints _ ▸ (box_spec F (group_box F hg)).1)
  exact expect_le ne fun q _ => inner_unit F N b k H p R sep hg q

end
end Erdos970.Research.Group127
