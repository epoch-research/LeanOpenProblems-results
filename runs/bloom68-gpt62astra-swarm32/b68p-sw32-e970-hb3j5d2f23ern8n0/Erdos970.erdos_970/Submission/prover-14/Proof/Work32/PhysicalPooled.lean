import Submission.Proof.Work32.PhysicalFold
import Submission.Proof.Work11.PqModes

/-! Error of the extended ordinary pair minorants for the two aligned marker bands.
There is no hypothesis on the other rows or on the location of the signed interval. -/

namespace Physical32
open Finset Real Filter Erdos970.Work25 Smooth7 MarkerBox32 MarkerFold32
open scoped ArithmeticFunction.Moebius FourierTransform SchwartzMap
noncomputable section

/-- The analytic constant of the nonzero modes plus that of the discarded tail. -/
def poolConst : ℝ := 9*(3 * Retained11.modeConstant (𝓕 cw) + CW)

lemma poolConst_nonneg : 0 ≤ poolConst := by
  unfold poolConst
  have hc := Retained11.modeConstant_nonneg (𝓕 cw)
  have he := CW_nonneg
  positivity

/-- Physical Fourier bound on *every* band-respecting pair of independently aligned
marker sets. The hypotheses just assert scale, reducedness and alignment. -/
theorem abs_err_le {A u : ℤ} {v X : ℕ} {H : ℝ} {I J : Finset ℕ}
    (hX : 0 < X) (hL : 1000 ≤ log X) (hlo : (log X)^1000 ≤ H)
    (hcap : H ≤ (X:ℝ)^(1/1000:ℝ)) (hv : 0 < v) (huv : IsCoprime u (v:ℤ))
    (hid : H = max 2 (max (v:ℝ) (|(u:ℝ)/v|/X)))
    (hI : ∀ p ∈ I, p.Prime ∧ TopBand X p ∧ (p:ℤ) ∣ (v:ℤ)*(-A)-u)
    (hJ : ∀ q ∈ J, q.Prime ∧ LowBand X q ∧ (q:ℤ) ∣ (v:ℤ)*(-A)-u) :
    |err A X H I J| ≤ poolConst * X / (log X)^4 := by
  have hH : 1 ≤ H := by rw [hid]; exact (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  let hI' := fun p hp ↦ (hI p hp).2.1
  let hJ' := fun q hq ↦ (hJ q hq).2.1
  have hX' := Nat.cast_pos (α:=ℝ).mpr hX
  apply abs_err_le_of_modes A X I J hX hL hH hcap hI' hJ' (Retained11.modeConstant_nonneg ..)
  intro k hk d hd h hh
  obtain ⟨hd0, hdD, hpq⟩ := ModeSupport32.row_support hX' hL huv hI hJ hH hk hd
  obtain ⟨Plo,_,Qlo,_,_⟩ := tag_limits hX' hL hI' hJ' hk
  have hs := fiber_subset_Ico (fun p hp ↦ (hI p hp).1.ne_zero) k.1
  have ht : clean J k.2 d ⊆ Ico (edge k.2) (2*edge k.2) :=
    Subset.trans (filter_subset ..) (fiber_subset_Ico (fun q hq ↦ (hJ q hq).1.ne_zero) k.2)
  have ep : 0 < (edge k.1 : ℝ) := Nat.cast_pos.mpr (edge_pos _)
  have eq : 0 < (edge k.2 : ℝ) := Nat.cast_pos.mpr (edge_pos _)
  have hτ : 0 < (X:ℝ)/((d:ℝ)*edge k.1*edge k.2) := by positivity
  obtain ⟨hn,hr⟩ := mem_erase.mp hh
  have hout := Retained11.pq_modes (𝓕 cw) X H (log X) (-A) u v d _ _ _ _ h
    (Nat.one_le_cast.mpr hX) (by linarith) hlo hcap hv hd0 huv hid (by simpa only [show (38/100:ℝ)=0.38 by norm_num] using Plo)
    (by simpa only [show (14/100:ℝ)=0.14 by norm_num] using Qlo) hdD hs ht hpq hn
    ((mem_rowModes hτ).mp hr)
  simpa only [pairSum, mode, Int.cast_neg] using hout

/-- Eventual raw lower bound for the precise signed error in the pair-tree baseline.
The one constant is independent of all marker choices and all centers. -/
theorem eventually_pooled : ∃ K > (0:ℝ), ∀ᶠ X : ℕ in atTop,
    ∀ (A u : ℤ) (v : ℕ) (H : ℝ) (I J : Finset ℕ),
    0 < v → IsCoprime u (v:ℤ) → H = max 2 (max (v:ℝ) (|(u:ℝ)/v|/X)) →
    (log X)^1000 ≤ H → H ≤ (X:ℝ)^(0.001:ℝ) →
    (∀ p ∈ I, p.Prime ∧ TopBand X p ∧ (p:ℤ) ∣ (v:ℤ)*(-A)-u) →
    (∀ q ∈ J, q.Prime ∧ LowBand X q ∧ (q:ℤ) ∣ (v:ℤ)*(-A)-u) →
    -(K*X/(log X)^4) ≤ ∑ p ∈ I, ∑ q ∈ J, ∑ d ∈ products X H (tag p q) with ¬ q ∣ d,
      (μ d : ℝ)*(Smooth7.rowMass A X (d*p*q) - mass*((X:ℝ)/(d*p*q:ℕ))) := by
  refine ⟨poolConst+1, by linarith only [poolConst_nonneg], ?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 1000, eventually_ge_atTop (1:ℕ)] with X hL hX
  intro A u v H I J hv huv hid hlo hcap hI hJ
  have h := abs_err_le hX hL hlo (by simpa only [show (1/1000:ℝ)=0.001 by norm_num] using hcap) hv huv hid hI hJ
  exact (abs_le.mp (h.trans (by gcongr; linarith : poolConst*X/(log X)^4 ≤ (poolConst+1)*X/(log X)^4))).1

end
end Physical32
