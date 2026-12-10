import Submission.E713.LatinInput
import Submission.E713.LatinCard

/-! # Rounding the order of an almost intercalate-complete Latin square -/
namespace E713
open Filter
open scoped Topology

/-- Finitary order rounding with a universal threshold on the two normalized errors. -/
theorem latin_order_of_small_errors {n : ℕ} (L : LatinInput n) (hn : 0 < n)
    (hc : L.cellErr ≤ 1 / 10^15) (hs : L.swapErr ≤ 1 / 10^15) :
    ∃ k : ℕ, 99 * 2^k ≤ 100*n ∧ 100*n ≤ 101 * 2^k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨R, hcell, hinv, hcomm⟩ := LatinRound.normalize L
  have H : R.Accurate := ⟨hcell.trans_le hc, hinv.trans hs, by linarith⟩
  obtain ⟨k, hk⟩ := (R.rounded H).card_power
  exact ⟨k, by simpa only [hk, Fintype.card_fin] using R.card_upper H,
    by simpa only [hk, Fintype.card_fin] using R.card_lower H⟩

/-- If the cell and swap errors vanish, the orders are eventually within one
percent of powers of two. -/
theorem latin_order (n : ℕ → ℕ) (L : ∀ i, LatinInput (n i))
    (hn : Tendsto n atTop atTop)
    (hc : Tendsto (fun i => (L i).cellErr) atTop (𝓝 0))
    (hs : Tendsto (fun i => (L i).swapErr) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ k : ℕ, 99 * 2^k ≤ 100*n i ∧ 100*n i ≤ 101 * 2^k := by
  have ht : (0 : ℝ) < 1 / 10^15 := by positivity
  filter_upwards [hn.eventually_ge_atTop 1, hc.eventually_lt_const ht, hs.eventually_lt_const ht]
    with i hi hci hsi
  exact latin_order_of_small_errors (L i) hi hci.le hsi.le

end E713
