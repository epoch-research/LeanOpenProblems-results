import Submission.Proof.HostSum31
import Submission.Proof.HostReady28
import Submission.Proof.DirectBill29
import Submission.Proof.Unconditional28

/-! # The full signed bound on the physical direct subfamily -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.PaidDirect28
open Finset Filter Real HostSum31 HostCells31 HostFreeze29 Volume27 Reindex28
open scoped Classical

/-- No absolute values are taken until after fixing the entire true subfamily.
All shortening exponents are fixed before the row and the signed CRT data. -/
theorem subsets {al ah : ℝ} (hal : 0 < al) (hah : al ≤ ah) (hhi : ah ≤ 1/10000)
    (rad : ℝ) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ τ D : ℕ, HostPay31.Run rad al Y J τ D →
      ∀ s : Scene rad al ah Y, ∀ S : Finset Rect, S ⊆ s.sub J → |∑ b ∈ S, s.charge b| ≤ ε*Y := by
  obtain ⟨c,hc,fee⟩ := Amp29.eventually_aux (by norm_num : (0:ℝ) ≤ 1)
  have nc : Tendsto (fun Y:ℕ ↦ (Y:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have c0 : 0 ≤ c := zero_le_one.trans hc
  have invoice := sourced_sum_low SourceRect28.rho 0.25 (12/25) (by norm_num) (by norm_num)
    SourceRect28.unconditional (110*J) 7 al (c^7) ε hal (pow_nonneg c0 _) hε
  filter_upwards [(Real.tendsto_log_atTop.comp nc).eventually invoice,
    nc.eventually (fee (ε:=1) zero_lt_one), eventually_gt_atTop (1:ℕ)] with Y account aux hY
  intro τ D pay s S hS
  have member b (hb : b ∈ S) : b ∈ s.rects ∧ s.dir J b := mem_filter.mp (hS hb)
  have selected b (hb : b ∈ S) := s.inputs pay hah hhi (member b hb).1
  have hA : (left rad al Y).allowed ⊆ ((Lite23.safe Y).primesLE : Set ℕ) := Set.Subset.rfl
  have hB : s.right.allowed ⊆ ((Lite23.safe Y).primesLE : Set ℕ) := s.right_fields.2.2.le
  obtain ⟨ho,hm,hrow,hd⟩ := HostReady28.on_subset pay hS selected (le_min le_rfl s.right_fields.1.ge)
  have htag (p : ℕ) (hp : p ∈ s.C.T) : p.Prime ∧ (Y:ℝ)^al ≤ p ∧ p ≤ Y := by
    obtain ⟨hprime,hlo,hup⟩ := s.tags p hp
    refine ⟨Nat.prime_of_mem_primesLE hprime, hlo, ?_⟩
    have H := hup.trans (rpow_le_rpow_of_exponent_le pay.rad.Y1 (hhi.trans (by norm_num : (1:ℝ)/10000 ≤ 1)))
    rw [Real.rpow_one] at H; exact_mod_cast H
  let vals := DirectBill29.lowCell s.C (left rad al Y) s.right (HostPay31.upper rad Y) s.c
  apply account Y s.v hY s.vp s.a _ _ _ pay.cap.pos pay.cap.bounded pay.cap.rel pay.cap.square
    s.C.T htag s.C (left rad al Y) s.right _ _ _ _ _ S ho hm hrow hd vals s.charge
  · intro b hb
    exact HostReady28.sourced pay (ho hb) (member b hb).2 (selected b hb) s.data hA hB aux
  · intro b hb; exact DirectBill29.low_bill_value s.data s.L s.vp le_rfl hA hB (ho hb) (hm b hb)

/-- The direct input of `HostSum31.bill_of_branches`, with no hypotheses. -/
theorem verified : HostSum31.Direct := by
  intro al ah rad hal hah hhi _ J
  filter_upwards [subsets hal hah.le hhi rad J (ε:=1) zero_lt_one] with Y hY
  intro τ D pay s
  simpa only [one_mul] using hY τ D pay s (s.sub J) Subset.rfl

end Erdos970.PaidDirect28
