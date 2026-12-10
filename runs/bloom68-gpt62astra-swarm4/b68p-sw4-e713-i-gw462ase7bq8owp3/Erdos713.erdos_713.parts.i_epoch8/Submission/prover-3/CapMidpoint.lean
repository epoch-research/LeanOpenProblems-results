import Submission.OrderRigidity
import Submission.CapStability
import Submission.CapQuotient
import Submission.CapEndpoint

/-! # Excluding near-peak prepared graphs at the midpoint orders

Pass to full blowup quotients, peel them, and use the C4-free second-moment bound
to recover convergence of the quotient densities before applying order rigidity. -/
open Filter Topology SimpleGraph Cap713 Cap713.Stats
open scoped Classical

namespace Cap713.Midpoint

private theorem lossRatio {m K : ℕ} (hm : 0 < m) (X Y : Stats.Graph m)
    (h : X.edgeFinset.card ≤ Y.edgeFinset.card + K * m) :
    edgeRatio X ≤ edgeRatio Y + 2 * (K : ℝ) / Real.sqrt m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm'
  have hpow : (m : ℝ) ^ (3 / 2 : ℝ) = m * Real.sqrt m := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hm'.le
      (by norm_num) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have he : (X.edgeFinset.card : ℝ) ≤ Y.edgeFinset.card + (K : ℝ) * m := by exact_mod_cast h
  have herr : 2 * (K : ℝ) / Real.sqrt m = (2 * (K : ℝ) * m) / (m * Real.sqrt m) := by
    field_simp
  rw [edgeRatio, edgeRatio, hpow, herr, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hm'.le hs.le)

/-- Real-valued peeled quotient form useful for the order-rigidity consumer. -/
theorem peeledNearPeak {ι : Type*} {F : Filter ι} {D : ι → ℕ}
    (G : (i : ι) → Stats.Graph (D i)) (hn : Tendsto D F atTop)
    (hfree : ∀ i, H.Free (G i))
    (hpeak : ∀ c < Real.sqrt t, ∀ᶠ i in F, c ≤ edgeRatio (G i))
    (hbar : ∀ ε > 0, ∀ᶠ i in F, high t (G i) ≤ 16 * low (G i) + ε)
    (hop : Tendsto (fun i ↦ openMass t (G i)) F (𝓝 0))
    (hh : ∀ a b : (i : ι) → Fin (D i) → Fin (D i),
      Tendsto (fun i ↦ helperMass t (G i) (a i) (b i)) F (𝓝 0)) :
    ∃ (m : ι → ℕ) (Z : (i : ι) → Stats.Graph (m i)),
      Tendsto m F atTop ∧ Tendsto (fun i ↦ (m i : ℝ) * t / D i) F (𝓝 1) ∧
      (∀ i, (cycleGraph 4).Free (Z i) ∧ Cap713.N.Free (Z i)) ∧
      ∀ c < (1 : ℝ), ∀ᶠ i in F, c ≤ edgeRatio (Z i) := by
  obtain ⟨m, Y, f, hlift, hm, hfill, hY⟩ :=
    Cap713.Stability.exists_full_quotient (by decide : 100000 ≤ t) G hn hpeak hbar hop hh
  have hblow (i : ι) : Cap713.blow (Y i) ⊑ G i := by
    refine isContained_iff_exists_le_comap.mpr ⟨f i, ?_⟩
    intro x y hxy
    exact hlift i x.1 y.1 hxy x.2 y.2
  choose Z _ hC4 hN he using fun i ↦ Cap713.quotient_peeling (Y i)
    (fun h ↦ hfree i (h.trans (hblow i)))
  refine ⟨m, Z, hm, hfill, fun i ↦ ⟨hC4 i, hN i⟩, ?_⟩
  let K := 3 * Nat.card (Row ⊕ Col) + 99
  have hs : Tendsto (fun i ↦ Real.sqrt (m i)) F atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hzero : Tendsto (fun i ↦ 2 * (K : ℝ) / Real.sqrt (m i)) F (𝓝 0) := hs.const_div_atTop _
  intro c hc
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  filter_upwards [hm.eventually_gt_atTop 0, hY d hd,
    hzero.eventually_lt_const (sub_pos.mpr hcd)] with i hi hdi hsmall
  have hbound := lossRatio (K := K) hi (Y i) (Z i) (he i)
  linarith

open Finset Cap713.Stats.Moments

private theorem code_le_one {n : ℕ} (Z : Stats.Graph n) (h4 : (cycleGraph 4).Free Z)
    (x y : Fin n) : Stats.code Z x y ≤ 1 := by
  by_cases hxy : x = y
  · simp [Stats.code, hxy]
  rw [Stats.code, if_neg hxy]
  by_contra h
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (lt_of_not_ge h)
  simp only [Stats.pool, mem_inter, mem_neighborFinset] at hu hv
  apply h4
  let p : Fin 4 → Fin n := ![x, u, y, v]
  refine ⟨⟨⟨p, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact hu.1 | exact hu.2 | exact hv.1 | exact hv.2
            | exact hu.1.symm | exact hu.2.symm | exact hv.1.symm | exact hv.2.symm
            | exfalso; revert hij; decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hxy hij).elim | exact (hxy hij.symm).elim
            | exact (huv hij).elim | exact (huv hij.symm).elim
            | exact (hu.1.ne hij).elim | exact (hu.1.ne hij.symm).elim
            | exact (hu.2.ne hij).elim | exact (hu.2.ne hij.symm).elim
            | exact (hv.1.ne hij).elim | exact (hv.1.ne hij.symm).elim
            | exact (hv.2.ne hij).elim | exact (hv.2.ne hij.symm).elim

private theorem Ec_le_one {n : ℕ} (hn : 0 < n) (Z : Stats.Graph n) (h4 : (cycleGraph 4).Free Z) :
    Ec Z ≤ 1 := by
  have hsum : (∑ p, ∑ q, (Stats.code Z p q : ℝ)) ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℝ) :=
    sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ by exact_mod_cast code_le_one Z h4 p q
  rw [Ec, avg2]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [sq] using hsum

/-- For the C4-free peeled graphs, the one-sided peak already implies convergence to 1. -/
theorem C4ratioTendsto {ι : Type*} {F : Filter ι} {m : ι → ℕ}
    (Z : (i : ι) → Stats.Graph (m i)) (hm : Tendsto m F atTop)
    (hC4 : ∀ i, (cycleGraph 4).Free (Z i))
    (hpeak : ∀ c < (1 : ℝ), ∀ᶠ i in F, c ≤ edgeRatio (Z i)) :
    Tendsto (fun i ↦ edgeRatio (Z i)) F (𝓝 1) := by
  have hord := hm.eventually_gt_atTop 0
  have hec : ∀ᶠ i in F, Ec (Z i) ≤ 1 :=
    hord.mono fun i hi ↦ Ec_le_one hi (Z i) (hC4 i)
  have hz := tendsto_meanCorrection Z hm hec
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    exact (hpeak d hd).mono fun _ hi ↦ hcd.trans_le hi
  · intro c hc
    filter_upwards [hord, hec, hz.eventually_lt_const (sub_pos.mpr hc)] with i hi he hd
    have hJ := jensen hi (Z i)
    nlinarith only [hJ, he, hd, hc, sq_nonneg (edgeRatio (Z i) - 1)]

end Cap713.Midpoint

/-- Prepared graphs satisfying the three stability estimates cannot approach peak density
at the midpoint orders `2*t*4^(k+1)`. -/
theorem Cap713.preparedMidpoint (k : ℕ → ℕ)
    (G : (i : ℕ) → Stats.Graph (Mid (k i))) (hn : Tendsto (fun i ↦ Mid (k i)) atTop atTop)
    (hfree : ∀ i, H.Free (G i))
    (hpeak : ∀ c < Real.sqrt t, ∀ᶠ i in atTop, c ≤ edgeRatio (G i))
    (hbar : ∀ ε > 0, ∀ᶠ i in atTop, high t (G i) ≤ 16 * low (G i) + ε)
    (hop : Tendsto (fun i ↦ openMass t (G i)) atTop (𝓝 0))
    (hh : ∀ a b : (i : ℕ) → Fin (Mid (k i)) → Fin (Mid (k i)),
      Tendsto (fun i ↦ helperMass t (G i) (a i) (b i)) atTop (𝓝 0)) : False := by
  obtain ⟨m, Z, hm, hfill, hf, hz⟩ := Cap713.Midpoint.peeledNearPeak G hn hfree hpeak hbar hop hh
  apply order_not_midpoint m (fun i ↦ k i + 1) Z hm ?_ (fun i ↦ (hf i).1) (fun i ↦ (hf i).2)
    (Cap713.Midpoint.C4ratioTendsto Z hm (fun i ↦ (hf i).1) hz)
  apply hfill.congr
  intro i
  simp only [Mid, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (by decide : t ≠ 0)
  field_simp
