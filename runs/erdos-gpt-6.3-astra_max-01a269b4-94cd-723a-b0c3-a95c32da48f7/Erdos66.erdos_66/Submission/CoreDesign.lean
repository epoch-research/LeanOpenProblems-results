import Submission.Target
import Submission.AP
import Submission.Balance
import Submission.Characters
import Submission.Parabolas

namespace Erdos66
open Filter Finset

/-- Combine the prescribed characters and the root coloring on a family of parabolas. -/
theorem core_supply (roots : RootSupply) : CoreSupply := by
  intro ε ρ δ hε hρ hδ s hs
  -- Take h linear in k, so that the root colors use less than half the log budget.
  have hparams : ∀ᶠ k : ℕ in atTop, ∃ h : ℕ, 0 < h ∧ ((32 * h : ℕ) : ℝ) ≤ ρ * k ∧
      (k : ℝ) * (5 / (h : ℝ) ^ 2) < δ / 2 := by
    let η := ρ / 64
    have hη : 0 < η := by unfold η; positivity
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop (2 / η)),
      ht.eventually (eventually_gt_atTop (5 / (δ / 2 * (η / 2) ^ 2)))] with k hk hk₂ hk₅
    have h₂ : 2 ≤ η * k := (div_le_iff₀' hη).mp hk₂
    have h₅ : 5 < δ / 2 * (η / 2) ^ 2 * k := (div_lt_iff₀' (by positivity)).mp hk₅
    let h := ⌊η * k⌋₊
    have hh : 0 < h := Nat.floor_pos.mpr (by linarith only [h₂])
    refine ⟨h, hh, ?_, ?_⟩
    · have hu : (h : ℝ) ≤ η * k := Nat.floor_le (by positivity)
      push_cast
      dsimp only [η] at hu
      linarith only [hu, Nat.cast_nonneg (α := ℝ) h]
    · have hl : η / 2 * k ≤ h := by
        unfold h
        linarith only [h₂, Nat.lt_floor_add_one (η * k)]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      calc
        _ < k * (δ / 2 * (η / 2) ^ 2 * k) := mul_lt_mul_of_pos_left h₅ (by positivity)
        _ = δ / 2 * (η / 2 * k) ^ 2 := by ring
        _ ≤ _ := by gcongr
  -- Choose k in the class 1 mod s, then fix the signs and their prime progression.
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hparams.and (balanced_signs (ε / 2) (half_pos hε)))
  let k := 1 + s * (K + 1)
  have hlarge := Nat.le_mul_of_pos_left (K + 1) (by omega : 0 < s)
  have hk : 2 ≤ k := by unfold k; omega
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  have hks : k.Coprime s := (Nat.coprime_add_mul_left_left 1 s _).mpr (Nat.coprime_one_left s)
  obtain ⟨⟨h, hh, hb, hrate⟩, σ, e, hσ, hbal, he⟩ := hK k (by unfold k; omega)
  obtain ⟨t, q, ht, hq, a, ha, hprog⟩ := prescribe σ hσ
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨P, hP⟩ := eventually_atTop.mp (roots k t h ht hh σ hσ)
  refine ⟨k, hk, ?_⟩
  filter_upwards [ap_log_primes ha, eventually_ge_atTop (P : ℝ),
    eventually_gt_atTop ((2 * (t + 8 * k) + 2 : ℕ) : ℝ),
    eventually_ge_atTop (k * Real.log k / (δ / 2))] with X hprime hXP hXt hXk
  obtain ⟨p, hp, hpa, hX, hpX⟩ := hprime
  have : Fact p.Prime := ⟨hp⟩
  have hXp : X ≤ p := hX.trans (Real.log_le_self (by positivity))
  have hpP : P ≤ p := by exact_mod_cast hXP.trans hXp
  have hpt : 2 * (t + 8 * k) + 2 < p := by exact_mod_cast hXt.trans_le hXp
  have hkp : k.Coprime p := (Nat.coprime_of_lt_prime hk0 (by omega) hp).symm
  obtain ⟨hp4, hleg⟩ := hprog p hpa
  have hsign : ∀ i, legendreSym p (shift t i) = σ i := hleg
  obtain ⟨c, hc, hroot⟩ := hP p hpP hp4 hsign
  obtain ⟨S, l, hS, hl, hreg⟩ := parabola_design ht hpt hsign hbal hroot
  refine ⟨p, 2 * e, 32 * h, S, l, hp, hX, hpX, (hkp.mul_right hks).mul_right hkp,
    hS, ?_, ?_, hb, ?_⟩
  · simpa only [← Nat.mul_assoc] using hreg
  · push_cast
    linarith only [he]
  -- The index in each label costs just log k, independent of p.
  have hne : S.Nonempty := card_pos.mp (by rw [hS]; exact Nat.mul_pos (by omega) hp.pos)
  have hlpos : 0 < (#(S.image l) : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hne.image l))
  have hcpos : 0 < (#(univ.image c) : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (univ_nonempty.image c))
  have hlog : Real.log #(S.image l) ≤ Real.log k + 5 / (h : ℝ) ^ 2 * Real.log p := by
    calc
      _ ≤ Real.log (k * (#(univ.image c) : ℝ)) := Real.log_le_log hlpos (by exact_mod_cast hl)
      _ = Real.log k + Real.log #(univ.image c) := Real.log_mul (by positivity) hcpos.ne'
      _ ≤ _ := add_le_add le_rfl hc
  have hfixed : k * Real.log k ≤ δ / 2 * Real.log p :=
    (div_le_iff₀' (half_pos hδ)).mp (hXk.trans hX)
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  calc
    _ ≤ k * (Real.log k + 5 / (h : ℝ) ^ 2 * Real.log p) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ δ / 2 * Real.log p + δ / 2 * Real.log p := by
      rw [mul_add, ← mul_assoc]
      exact add_le_add hfixed (mul_le_mul_of_nonneg_right hrate.le hlogp)
    _ = _ := by ring

end Erdos66
