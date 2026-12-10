import Submission.NonFano.Arithmetic
import Submission.Trident.Peak
import Submission.Trident.PowerLock
import Submission.Trident.DesignQuotient

/-! # Excluding design quotients between consecutive powers of four

On host orders `50 * 4^i`, descent puts the quotient order near `2 * 4^i`.
The non-Fano snap theorem instead puts it near a power of four. The two
windows are disjoint, regardless of which exponent the snap theorem selects.
-/

namespace Trident.Descent
open Filter
open scoped Topology

/-- Both defects sum the same truncated codegrees over the same ordered distinct pairs. -/
theorem nonFano_excess_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    NonFano.Geo.excess G = Trident.excess 1 G := rfl

/-- Clear denominators in the eventual `(3/4, 5/4)` window for the order ratio. -/
private theorem low_order_window {m : ℕ → ℕ}
    (h : Tendsto (fun i => 25 * (m i : ℝ) / ((50 * 4^i : ℕ) : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, 3 * 4^i < 2 * m i ∧ 2 * m i < 5 * 4^i := by
  filter_upwards [h.eventually_const_lt (show (3/4 : ℝ) < 1 by norm_num),
    h.eventually_lt_const (show (1 : ℝ) < 5/4 by norm_num)] with i hlo hhi
  have hd : 0 < ((50 * 4^i : ℕ) : ℝ) := by positivity
  have hl := (lt_div_iff₀ hd).mp hlo
  have hu := (div_lt_iff₀ hd).mp hhi
  push_cast at hl hu
  constructor
  · exact_mod_cast (show 3 * (4 : ℝ)^i < 2 * (m i : ℝ) by linarith only [hl])
  · exact_mod_cast (show 2 * (m i : ℝ) < 5 * (4 : ℝ)^i by linarith only [hu])

/-- On the off-grid host orders, no sequence can satisfy all design quotient conditions. -/
theorem no_low_design (m : ℕ → ℕ) (Q : ∀ i, SimpleGraph (Fin (m i))) :
    ¬ DesignQuotient (fun j : ℕ => 50 * 4^j) m Q := by
  intro d
  have hf (i : ℕ) : NonFano.pattern.Free (Q i) := by
    intro hcopy
    obtain ⟨f, hflags⟩ := (Peak.pattern_isContained_iff_flags (Q i)).mp hcopy
    exact d.no_flags i f hflags
  have hs := NonFano.Geo.snap Q d.grows hf d.edges (by
    simpa only [nonFano_excess_eq] using d.excess_limit)
  obtain ⟨i, ⟨hlo, hhi⟩, j, hj₁, hj₂⟩ := ((low_order_window d.order).and hs).exists
  rcases le_or_gt j i with h | h
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 4) h
    omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 4) (show i + 1 ≤ j from h)
    rw [pow_succ] at hp
    omega

end Trident.Descent
