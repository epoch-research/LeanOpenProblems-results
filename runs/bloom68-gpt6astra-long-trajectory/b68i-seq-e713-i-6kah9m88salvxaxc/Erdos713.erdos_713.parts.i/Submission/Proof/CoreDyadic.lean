import Submission.Proof.CoreBins

/-! Finite dyadic coverage and a derived numerical finite-size guard. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def dyadic (R : ℝ) (i : ℕ) : ℝ := (2:ℝ)^i * R

theorem dyadic_pos {R : ℝ} (hR : 0 < R) (i : ℕ) : 0 < dyadic R i := by unfold dyadic; positivity

theorem dyadic_bin_exists {R X : ℝ} (hR : 0 < R) (hRX : R ≤ X) (J : ℕ)
    (hX : X < dyadic R J) : ∃ i < J, dyadic R i ≤ X ∧ X < 2*dyadic R i := by
  induction J with
  | zero => simp [dyadic] at hX; linarith
  | succ J ih =>
    by_cases hx : X < dyadic R J
    · obtain ⟨i,hi,h1,h2⟩ := ih hx
      exact ⟨i,Nat.lt_succ_of_lt hi,h1,h2⟩
    · refine ⟨J,Nat.lt_succ_self J,le_of_not_gt hx,?_⟩
      simpa only [dyadic,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hX

/-- A charge belongs to at most one original dyadic bin. -/
theorem dyadic_bin_unique {R X : ℝ} (hR : 0 < R) {i j : ℕ}
    (hi : dyadic R i ≤ X ∧ X < 2*dyadic R i)
    (hj : dyadic R j ≤ X ∧ X < 2*dyadic R j) : i = j := by
  have hstep (a b : ℕ) (hab : a < b) : 2*dyadic R a ≤ dyadic R b := by
    have hp : (2:ℝ)^(a+1) ≤ (2:ℝ)^b := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_iff.mpr hab)
    have hh := mul_le_mul_of_nonneg_right hp hR.le
    simpa only [dyadic,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hh
  rcases lt_trichotomy i j with hij | rfl | hji
  · linarith [hstep i j hij]
  · rfl
  · linarith [hstep j i hji]

/-- Fully explicit finite bin sum, involving only n,D,k,σ,R,J,f. No unproved
bill is supplied as an assumption. The separate geometric-series simplification
is not built into this definition. -/
def finiteG (V : Type u) [Fintype V] (D k σ R : ℝ) (J f : ℕ) : ℝ :=
  (∑ i ∈ range J, (binBill V D k R (dyadic R i) f false +
    binBill V D k R (dyadic R i) f true)) / (σ * scale V)

namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d : ℝ} {a0 : Sym2 V → ℝ} {α R H : ℝ} {f : ℕ}
    {C : Finset (SquareKey V)} {L : List (Event V)}

theorem total_geometric_bill (I : Input G B w t D k σ θ d a0)
    (run : Run w B α f (midMask G B t R H) C L)
    (hR : 320 ≤ R) (J : ℕ) (hcover : H ≤ dyadic R J) :
    geoLedger w L ≤ ∑ i ∈ range J,
      (binBill V D k R (dyadic R i) f false + binBill V D k R (dyadic R i) f true) := by
  let q (r : GeoRecord V) := w.q s(r.anchor,r.partner) r.root
  let inBin (r : GeoRecord V) (i : ℕ) := dyadic R i ≤ width G t s(r.anchor,r.partner) ∧
    width G t s(r.anchor,r.partner) < 2*dyadic R i
  have hRp : 0 < R := by linarith
  have hr (r : GeoRecord V) (hr : r ∈ records L) :
      q r ≤ ∑ i ∈ range J, if inBin r i then q r else 0 := by
    have hm := run.record_mid ((mem_records r L).mp hr)
    obtain ⟨i,hi,hlo,hhi⟩ := dyadic_bin_exists hRp hm.2.2.1.le J (hm.2.2.2.trans_le hcover)
    have hs := single_le_sum (s := range J) (f := fun i => if inBin r i then q r else 0)
      (fun j _ => by split_ifs <;> first | exact w.q_nonneg _ _ | exact le_rfl) (mem_range.mpr hi)
    simpa only [if_pos (show inBin r i from ⟨hlo,hhi⟩)] using hs
  have hi (i : ℕ) : (∑ r ∈ records L, if inBin r i then q r else 0) =
      (∑ r ∈ binRecords G t L (dyadic R i) false, q r) +
      (∑ r ∈ binRecords G t L (dyadic R i) true, q r) := by
    simp only [binRecords,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    cases he : r.eight <;> simp only [he, Bool.false_eq_true, Bool.true_eq_false,
      false_and,true_and,if_false,add_zero,zero_add,inBin]
  calc
    _ = ∑ r ∈ records L, q r := run.geoLedger_eq_sum
    _ ≤ ∑ r ∈ records L, ∑ i ∈ range J, if inBin r i then q r else 0 := sum_le_sum hr
    _ = ∑ i ∈ range J, ∑ r ∈ records L, if inBin r i then q r else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [hi i]
      exact add_le_add (run.bin_failure_bill I hR _ (dyadic_pos hRp i) false)
        (run.bin_failure_bill I hR _ (dyadic_pos hRp i) true)

theorem geometric_bill_eighth (I : Input G B w t D k σ θ d a0)
    (run : Run w B α f (midMask G B t R H) C L)
    (hR : 320 ≤ R) (J : ℕ) (hcover : H ≤ dyadic R J)
    (hguard : finiteG V D k σ R J f ≤ 1/8) : geoLedger w L ≤ w.mass/8 := by
  have hden : 0 < σ * scale V := mul_pos I.sigma_pos
    (mul_pos (by exact_mod_cast I.order_pos) I.sqrt_pos)
  have hh := (div_le_iff₀ hden).mp hguard
  have hb := run.total_geometric_bill I hR J hcover
  linarith [I.density]

end Run
end
end SquareCore
