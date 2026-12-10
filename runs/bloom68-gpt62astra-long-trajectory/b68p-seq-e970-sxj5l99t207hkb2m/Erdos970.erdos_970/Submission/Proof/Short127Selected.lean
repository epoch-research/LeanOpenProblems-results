import Submission.Proof.Short127Bridge

/-! # The dense cohort, the core units and the gap to a planted prime -/
namespace Erdos970.Research.Short127
open Finset Group127 Surplus127 Supply126 LinePack125
open scoped BigOperators Classical
noncomputable section

/-- `Selected.pool` is on all original owners, not just the subsequent sparse
line. Upper-bound its signed score by the norm *after* the joint sum. -/
theorem selected_signal (F : Family) {N b l H R : ℕ} {δ : ℝ} (dt : 0≤δ) {O I g}
    (sel : Selected F N b l H R O δ g I) : (O.card:ℝ)*δ ≤ ∑ v ∈ O, ‖joint F N b l H v R g‖ := by
  have ne := sel.ne.mono sel.sub
  have h := sel.pool.trans_le (expect_le_expect (s:=O) (fun v _ => signed_le F N b l H v R g))
  rw [expect_eq_sum_div_card] at h; have hh := (lt_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne))).mp h
  have nn := mul_nonneg dt (Nat.cast_nonneg (α:=ℝ) O.card); linarith only [hh,nn]

/-- The selected core divides a genuine retained conductor. Owner units follow
from `p>cap`; no primality or squarefreeness is imposed on the reduced period. -/
theorem core_unit (F : Family) {H p : ℕ} {g : Key F.r} (hg : g∈groups F H) (pr : p.Prime) (ab : F.cap<p) : p.Coprime g.m := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  obtain ⟨hd,ha,he,cp,_⟩ := (mem_atoms F).mp hx
  have hb := (F.factor_spec ha).2.2.ne_zero
  let B := F.block x.a
  have hi := F.mix_mem.mpr ⟨⟨hd,ha⟩,he,Nat.mem_divisors.mpr ⟨dvd_refl B,hb⟩⟩
  have dv := F.cond_dvd (mem_disjSum.mpr (Or.inr ⟨_,hi,rfl⟩))
  change x.d.lcm (x.e*B) ∣ _ at dv
  rw [F.kept_cond ha he cp] at dv
  exact (F.owner_coprime pr ab).of_dvd_right (((dvd_mul_right (Family.m x.d x.e x.a) x.a.1).trans (dvd_mul_right _ (F.slotProd x.a))).trans dv)

/-- Direct form of the planted contradiction (`t>|h|` really excludes `t∣h`
only for a nonzero signed mode). The threshold on `t` is a comparison with
THIS group's upper period certificate. -/
theorem planted {f β : ℚ} {R m t : ℕ} {h : ℤ} (hn : h≠0) (chart : f=(R%m:ℕ)+m*β)
    (pr : t.Prime) (tm : t ∣ m) (strict : h.natAbs<t) (miss : ¬(t:ℤ) ∣ f.num-f.den*(R%m:ℕ)) :
    t ∣ ((h:ℚ)*β).den ∧ ∀ X : ℝ, (((h:ℚ)*β).den:ℝ) ≤ X → X < t → False := by
  have hh : ¬(t:ℤ) ∣ h := fun dv => (not_le.mpr strict) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp dv))
  have d := (conductor_facts f β ((R%m:ℕ):ℤ) m h (by simpa only [Int.cast_natCast] using chart)).2.2 t pr tm hh miss
  exact ⟨d,fun _ ub lb => (not_lt_of_ge ((Nat.cast_le.mpr (Nat.le_of_dvd (Rat.den_pos _) d)).trans ub)) lb⟩

end
end Erdos970.Research.Short127
