import Submission.Proof.BufferDefs
import Submission.Proof.EdgeBracket

/-! # Finite Buchstab comparison for the centered tower model

The model is a weighted interval of positive naturals, separate from the
actual interval `[a,a+m)`. Dividing a model row preserves its floored
endpoint exactly and twists its sign by the Liouville factor. This gives
`oriented_gap_buchstab` for any finite prime pool. For the high seed,
`centered_high_seed` compares the two intervals using only unsieved divisor
rows with a full log window. `bottom_crude_gap` needs no prime cutoff.
-/

namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Filter Real Parity Tower
noncomputable section

/-- Integer division of the support agrees with real division of the scale. -/
theorem supportEnd_div (j : ℕ) (h T : ℝ) (k : ℕ) :
    supportEnd j h (T/k) = supportEnd j h T / k := by
  unfold supportEnd
  rw [← mul_div_assoc, Nat.floor_div_natCast]

/-- Exact cofactor sum, still weighted at the parent. This also identifies
precisely the unsieved sum used by `Tower.conductor_mass`. -/
theorem rowMass_cofactors (j : ℕ) {P : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hc : ∀ q ∈ P, k.Coprime q) (σ h T : ℝ) :
    rowMass j σ h T P k = ∑ n ∈ Model.sites P 1 (supportEnd j h (T/k)),
      rowWeight j σ h 0 T (k*n) := by
  rw [rowMass, supportEnd_div]
  symm
  refine sum_bij (fun n _ => k*n) ?_ (fun _ _ _ _ he => mul_left_cancel₀ hk.ne' he) ?_ (fun _ _ => rfl)
  · simp only [Model.sites, mem_filter, mem_Ioc, one_dvd, true_and, Nat.le_div_iff_mul_le hk]
    rintro n ⟨⟨hn, hN⟩, hs⟩
    exact ⟨⟨Nat.mul_pos hk hn, mul_comm n k ▸ hN⟩, dvd_mul_right ..,
      fun q hq hqkn => hs q hq (((hc q hq).symm.dvd_mul_left).mp hqkn)⟩
  · simp only [Model.sites, mem_filter, mem_Ioc, one_dvd, true_and, Nat.le_div_iff_mul_le hk]
    rintro _ ⟨⟨hn, hN⟩, ⟨n, rfl⟩, hs⟩
    exact ⟨n, ⟨⟨Nat.pos_of_mul_pos_left hn, mul_comm k n ▸ hN⟩,
      fun q hq hqn => hs q hq (hqn.trans (dvd_mul_left ..))⟩, rfl⟩

/-- Only the sign and real scale change on division, not the model's degree or width. -/
theorem rowMass_div (j : ℕ) {P : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hc : ∀ q ∈ P, k.Coprime q) (σ h T : ℝ) :
    rowMass j σ h T P k = sifted j (σ * lam k) h (T/k) P := by
  rw [rowMass_cofactors j hk hc]
  simp only [rowWeight_mul, sifted, rowMass]

/-- The finite positive model row, as an integer interval for the bracket. -/
theorem livMass_eq_rowMass (j : ℕ) (σ h T : ℝ) (P : Finset ℕ) (k : ℕ) :
    livMass (fun x => rowWeight j σ h 0 T x.natAbs) P k 1 (supportEnd j h T) =
      rowMass j σ h T P k := by
  unfold livMass rowMass
  refine sum_nbij' Int.natAbs (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · simp only [liv, Model.sites, mem_filter, mem_Ico, mem_Ioc]
    rintro x ⟨⟨hx, hxN⟩, hd, hs⟩
    have he : (x.natAbs : ℤ) = x := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
    exact ⟨⟨by omega, by omega⟩, hd, hs⟩
  · simp only [liv, Model.sites, mem_filter, mem_Ico, mem_Ioc, Int.natAbs_natCast]
    rintro n ⟨⟨hn, hnN⟩, hd, hs⟩
    exact ⟨⟨by omega, by omega⟩, hd, hs⟩
  · intro x hx
    rw [Int.natCast_natAbs, abs_of_nonneg (zero_le_one.trans (mem_Ico.mp (mem_filter.mp hx).1).1)]

private theorem mass_singletons (w : ℤ → ℝ) (P : Finset ℕ) (d : ℕ) (a : ℤ) (m : ℕ) :
    livMass w P d a m = ∑ x ∈ Ico a (a+m), w x * ((liv P d x 1).card : ℝ) := by
  rw [livMass, liv, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [liv, Nat.cast_one, Ico_add_one_right_eq_Icc, Icc_self, filter_singleton]
  split_ifs <;> simp

/-- Lift the unit first-hit identity on singleton intervals to any finite weighted row. -/
private theorem weighted_buchstab {P : Finset ℕ} {d : ℕ} (hc : ∀ p ∈ P, d.Coprime p)
    (r : ℕ) (w : ℤ → ℝ) (a : ℤ) (m : ℕ) :
    livMass w P d a m + (∑ p ∈ P.filter (r < ·), livMass w (P.filter (· < p)) (d*p) a m) =
      livMass w (P.filter (· ≤ r)) d a m := by
  simp only [mass_singletons]
  rw [sum_comm (s := P.filter (r < ·)), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, ← mul_add, Model.liv_buchstab hc r x 1]

/-- Finite first-hit identity for the centered model. The strict child sieve
uses only the parent's labels; there is no coprimality requirement on the cofactor with `p`. -/
theorem sifted_buchstab (j : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (r : ℕ) (σ h T : ℝ) :
    sifted j σ h T P + (∑ p ∈ P.filter (r < ·), sifted j (-σ) h (T/p) (P.filter (· < p))) =
      sifted j σ h T (P.filter (· ≤ r)) := by
  have child (p : ℕ) (hp : p ∈ P.filter (r < ·)) :
      rowMass j σ h T (P.filter (· < p)) p = sifted j (-σ) h (T/p) (P.filter (· < p)) := by
    have hpr := hP p (mem_filter.mp hp).1
    have hc q (hq : q ∈ P.filter (· < p)) : p.Coprime q :=
      (Nat.coprime_primes hpr (hP q (mem_filter.mp hq).1)).mpr (mem_filter.mp hq).2.ne'
    rw [rowMass_div j hpr.pos hc, lam_prime hpr, mul_neg_one]
  rw [← sum_congr rfl child]
  simpa only [sifted, one_mul, livMass_eq_rowMass] using weighted_buchstab (P := P) (d := 1)
    (by simp) r (fun x => rowWeight j σ h 0 T x.natAbs) 1 (supportEnd j h T)

/-- The actual and model decompositions have the same finite first-hit index set. -/
theorem gap_buchstab (j : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hc : ∀ p ∈ P, d.Coprime p) (r : ℕ) (a : ℤ) (m : ℕ) (σ h T : ℝ) :
    gap j σ h T P d a m + (∑ p ∈ P.filter (r < ·), gap j (-σ) h (T/p) (P.filter (· < p)) (d*p) a m) =
      gap j σ h T (P.filter (· ≤ r)) d a m := by
  simp only [gap, sum_sub_distrib]
  linarith only [Model.liv_buchstab hc r a m, sifted_buchstab j hP r σ h T]

/-- Oriented Buchstab identity. The phase and length of the actual interval
are inherited; the child sign is opposite to the parent's. -/
theorem oriented_gap_buchstab (j : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hc : ∀ p ∈ P, d.Coprime p) (r : ℕ) (a : ℤ) (m : ℕ) (σ h T : ℝ) :
    -σ * gap j σ h T P d a m = -σ * gap j σ h T (P.filter (· ≤ r)) d a m +
      ∑ p ∈ P.filter (r < ·), -(-σ) * gap j (-σ) h (T/p) (P.filter (· < p)) (d*p) a m := by
  rw [neg_neg, ← mul_sum, ← gap_buchstab j hP hc r a m σ h T]
  ring

/-- Positivity of the physical weight at any center displacement, including at degree zero. -/
theorem rowWeight_nonneg (j : ℕ) {σ h T : ℝ} (hσ : |σ| ≤ 1) (hh : 0 < h) (hT : 0 ≤ T)
    (b : ℝ) (n : ℕ) : 0 ≤ rowWeight j σ h b T n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rowWeight]
  have hs : |σ * lam n| ≤ 1 := by simpa only [abs_mul, abs_lam hn, mul_one] using hσ
  exact mul_nonneg (mul_nonneg (div_nonneg hT n.cast_nonneg) (by linarith only [(abs_le.mp hs).1]))
    (spline_nonneg j hh _)

theorem sifted_nonneg (j : ℕ) {σ h T : ℝ} (hσ : |σ| ≤ 1) (hh : 0 < h) (hT : 0 ≤ T)
    (P : Finset ℕ) : 0 ≤ sifted j σ h T P := by
  unfold sifted rowMass
  exact sum_nonneg fun n _ => rowWeight_nonneg j hσ hh hT 0 n

/-- Enlarging the sieve removes only nonnegative terms. The labels here need not be prime. -/
theorem sifted_antitone (j : ℕ) {σ h T : ℝ} (hσ : |σ| ≤ 1) (hh : 0 < h) (hT : 0 ≤ T) :
    Antitone (sifted j σ h T) := by
  intro Q P hQP
  unfold sifted rowMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hi, hk, hs⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi, hk, fun q hq => hs q (hQP hq)⟩
  · exact fun n _ _ => rowWeight_nonneg j hσ hh hT 0 n

/-- One positive degree-dependent constant for the divisor rows, high seed and bottom bound. -/
def massConst (j : ℕ) : ℝ := max 1 (Classical.choose (Tower.conductor_mass j))

theorem massConst_pos (j : ℕ) : 0 < massConst j := zero_lt_one.trans_le (le_max_left ..)

/-- Absolute error on an unsieved simultaneous divisor row. The full-window
condition is imposed at the cofactor scale; there is no additive endpoint cost. -/
theorem unsieved_row_error (j : ℕ) {k : ℕ} {σ h T : ℝ} (hk : 0 < k) (hσ : |σ| ≤ 1)
    (hh : 0 < h) (hT : 0 < T) (hw : radius j h ≤ log (T/k)) :
    |rowMass j σ h T ∅ k - T/k| ≤ massConst j / h^(j+1) * (T/k) := by
  have ht := div_pos hT (Nat.cast_pos.mpr hk)
  have he := Classical.choose_spec (Tower.conductor_mass j) (d := k) σ h 0 T hk hσ hh hT
    (by rwa [add_zero])
  have hs : (∑ n ∈ Parity.upTo (log (T/k) + radius j h), rowWeight j σ h 0 T (k*n)) =
      rowMass j σ h T ∅ k := by
    rw [upTo_eq ht, rowMass_cofactors j hk (by simp)]
    simp [Model.sites]
  simp only [add_zero, hs] at he
  have hrel : |rowMass j σ h T ∅ k / (T/k) - 1| ≤ massConst j / h^(j+1) :=
    he.trans (div_le_div_of_nonneg_right (le_max_right ..) (pow_pos hh _).le)
  rwa [div_sub_one ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht] at hrel

/-- Fixed-constant high seed. The threshold precedes all choices of row, sieve, sign
and width. Each bracket divisor is at most `√T`, so its cofactor has room for the window. -/
theorem high_seed_sifted (j : ℕ) : ∀ᶠ T : ℝ in atTop,
    ∀ {P : Finset ℕ}, P ⊆ Nat.primesLE ⌊bracketCutoff T⌋₊ →
    ∀ {d : ℕ}, 0 < d → (∀ p ∈ P, d.Coprime p) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T → ∀ {σ h : ℝ}, |σ| ≤ 1 → 0 < h → radius j h ≤ log T/2 →
      |gap j σ h T P d a m| ≤ 2*T / log T^6 + massConst j / h^(j+1) * T * (1 + log T) := by
  filter_upwards [high_seed_compare, eventually_gt_atTop (0 : ℝ)] with T hbr hT
  intro P hP d hd hc a m hlen σ h hσ hh hw
  have hrow (A : Finset ℕ) (hA : A ⊆ P) (hcut : (denom A : ℝ) ≤ sqrt T) :
      |livMass (fun x => rowWeight j σ h 0 T x.natAbs) ∅ (1 * denom A) 1 (supportEnd j h T) - T/denom A| ≤
        massConst j / h^(j+1) * T / denom A + 0 := by
    have hk : 0 < denom A := prod_pos fun p hp => (Nat.prime_of_mem_primesLE (hP (hA hp))).pos
    have hlog := log_le_log (Nat.cast_pos.mpr hk) hcut
    rw [log_sqrt hT.le] at hlog
    rw [one_mul, livMass_eq_rowMass, add_zero, mul_div_assoc]
    apply unsieved_row_error j hk hσ hh hT
    rw [log_div hT.ne' (Nat.cast_ne_zero.mpr hk.ne')]
    linarith only [hw, hlog]
  have hcmp := hbr hP (d' := 1) (by decide) (by simp) hd hc
    (fun x _ => rowWeight_nonneg j hσ hh hT.le 0 x.natAbs) a m hlen
    (div_nonneg (massConst_pos j).le (pow_pos hh (j+1)).le) (u := 0) le_rfl hrow
  rw [gap, abs_sub_comm]
  simpa only [sifted, livMass_eq_rowMass, zero_mul, add_zero, mul_div_assoc] using hcmp

/-- Uniform centered high seed in existential form. -/
theorem centered_high_seed (j : ℕ) : ∃ K > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
    ∀ {P : Finset ℕ}, P ⊆ Nat.primesLE ⌊bracketCutoff T⌋₊ →
    ∀ {d : ℕ}, 0 < d → (∀ p ∈ P, d.Coprime p) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T → ∀ {σ h : ℝ}, |σ| ≤ 1 → 0 < h → radius j h ≤ log T/2 →
      |gap j σ h T P d a m| ≤ 2*T / log T^6 + K / h^(j+1) * T * (1 + log T) :=
  ⟨massConst j, massConst_pos j, high_seed_sifted j⟩

/-- At the bottom there is no restriction on `P`. Dominate each nonnegative count
by its own unsieved count, not by a bracket at a potentially small length. -/
theorem bottom_crude_gap (j : ℕ) {P : Finset ℕ} {d m : ℕ} {a : ℤ} {σ h T : ℝ}
    (hd : 0 < d) (hlen : (m : ℝ)/d = T) (hT : 2 ≤ T) (hσ : |σ| ≤ 1) (hh : 1 ≤ h)
    (hw : radius j h ≤ log T) : |gap j σ h T P d a m| ≤ (massConst j + 2) * T := by
  have hT₀ := zero_lt_two.trans_le hT
  have hh₀ := zero_lt_one.trans_le hh
  have sub : liv P d a m ⊆ liv ∅ d a m := by
    intro x hx
    obtain ⟨hi, hk, _⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hi, hk, by simp⟩
  have he := approx_empty d hd (by simp) a m
  simp only [vol, prod_empty, hlen, mul_one, mul_zero, zero_add] at he
  have ha := (Nat.cast_le (α := ℝ).mpr (card_le_card sub)).trans
    (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp he).1)
  have hm : |sifted j σ h T ∅ - T| ≤ massConst j / h^(j+1) * T := by
    simpa only [sifted, Nat.cast_one, div_one] using unsieved_row_error j (k := 1) (by decide) hσ hh₀ hT₀
      (by simpa only [Nat.cast_one, div_one] using hw)
  have hcost := mul_le_mul_of_nonneg_right
    (div_le_self (massConst_pos j).le (one_le_pow₀ hh : 1 ≤ h^(j+1))) hT₀.le
  rw [gap, abs_sub_le_iff]
  constructor
  · refine (sub_le_self _ (sifted_nonneg j hσ hh₀ hT₀.le P)).trans (ha.trans ?_)
    linarith only [hT, mul_nonneg (massConst_pos j).le hT₀.le]
  · refine (sub_le_self _ (Nat.cast_nonneg _)).trans ((sifted_antitone j hσ hh₀ hT₀.le (empty_subset P)).trans ?_)
    linarith only [(abs_sub_le_iff.mp hm).1, hcost, hT₀]

alias Model.oriented_gap_buchstab := oriented_gap_buchstab

end
end Erdos970.Research.Brun.Edge.Buffer
