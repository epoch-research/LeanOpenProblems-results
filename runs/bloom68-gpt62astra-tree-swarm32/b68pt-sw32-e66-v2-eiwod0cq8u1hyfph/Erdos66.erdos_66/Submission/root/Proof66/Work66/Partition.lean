import Submission.Proof66.Work66.CellBounds
import Submission.Proof66.Work66.Accounting

/-! The deterministic partition residual, uniformly for a growth schedule. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout.Cells
open Finset Filter AdditiveCombinatorics
open scoped Topology

/-- With sparse active width the entire loss from pin-small, central and
diagonal pairs is `o(log n)`, deterministically for every realization. -/
theorem partition_loss (L : Layout)
    (hdiv : ∀ᶠ j in atTop, L.J j ∣ L.D j)
    (hcap : ∀ᶠ j in atTop, upperRootBound L j j)
    (hwidth : ∀ᶠ j in atTop, (16:ℝ)^(L.active j).card ≤ L.t j) (ω : L.Sample) :
    Tendsto (fun n ↦ ((sumRep (L.realization ω) n : ℝ) -
      2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n))/Real.log n)
      atTop (𝓝 0) := by
  let K := fun n : ℕ => ⌊Real.sqrt (Real.log n)⌋₊
  apply L.tendsto_accounting_of_sqrt ω K
  · filter_upwards [L.late_eventually (hdiv.and (hcap.and hwidth))] with n hn j hj h g u v
    obtain ⟨hd,hc,hw⟩ := hn j hj
    have h1 := kernel_le_pow L (i:=j) (j:=j) (n:=n) le_rfl hd hd Subset.rfl hc h g u v
    simp only [inter_self] at h1
    apply h1.trans (Nat.le_floor ?_)
    push_cast
    apply (Real.le_sqrt (by positivity) (Real.log_natCast_nonneg _)).mpr
    calc
      ((2:ℝ)^(L.active j).card)^2 = (4:ℝ)^(L.active j).card := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ (16:ℝ)^(L.active j).card := by gcongr <;> norm_num
      _ ≤ L.t j := hw
      _ ≤ Real.log n := L.t_le_log_of_target (mem_filter.mp hj).2
  · exact Eventually.of_forall (fun n => Nat.floor_le (Real.sqrt_nonneg _))

end E66.Layout.Cells
