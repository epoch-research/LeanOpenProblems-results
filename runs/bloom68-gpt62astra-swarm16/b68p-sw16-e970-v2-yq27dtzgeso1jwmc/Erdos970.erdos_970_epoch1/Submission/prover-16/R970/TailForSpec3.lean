import Submission.R970.Tail3Lanes
import Submission.R970.RosserFinite2

/-! # Tail transfer on the physical signed interval at square length

`Rosser.actual` is the f30 set on `[a,a+H)`, with divisibility tested on `natAbs`.
The conclusion of `eventually_actual_bad_square_le` is unconditional: it pays for the
part of the filled core hit by **any** positive `n` with at most `k` prime factors.
The filled cutoff is strict `< z`, for any `z ≥ k`; in particular take `z=k` or
`z=k+1` without regard to the primality of `k`.

`eventual_escape_below` uses the actual core lower bound, without Spec imports.
-/

namespace Erdos970.Tail3
open Finset Filter Real SieveUpper Rosser
noncomputable section

/-- The unit of first-stop credit needed at length `H`. -/
def price (H : ℕ) : ℝ := (H : ℝ) * log (log H) / (log H)^2

private def startPhase (a : ℤ) (p : ℕ) : ZMod p := -(a : ZMod p)

private theorem hit_startPhase_iff (a : ℤ) (i p : ℕ) :
    (i : ZMod p) = startPhase a p ↔ p ∣ (a + i).natAbs := by
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  unfold startPhase
  constructor <;> intro h <;> linear_combination h

/-- Send a noncoprime actual site `x` to the *same* struck offset `(x-a).toNat`.
This is an injection, not a comparison to a newly phased sift. -/
private theorem actual_bad_le_offsets (a : ℤ) (H z n : ℕ) (hn : 0 < n) :
    ((actual a H (z.primesBelow.sort (· ≥ ·)) 1).filter (fun x => ¬ x.natAbs.Coprime n)).card ≤
      (hitOffsets H (z-1) n.primeFactors (startPhase a)).card := by
  apply card_le_card_of_injOn (fun x : ℤ => (x-a).toNat)
  · intro x hx
    obtain ⟨hact, hbad⟩ := mem_filter.mp hx
    obtain ⟨hI, _, hsmall⟩ := mem_filter.mp hact
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hI
    have heq : a + ((x-a).toNat : ℤ) = x := by omega
    change (x-a).toNat ∈ hitOffsets H (z-1) n.primeFactors (startPhase a)
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega), ?_⟩
      intro p hp hit
      rw [Nat.floor_natCast, ← Nat.primesBelow_eq_primesLE_sub_one] at hp
      exact hsmall p ((mem_sort _).mpr hp) (heq ▸ (hit_startPhase_iff ..).mp hit)
    · obtain ⟨p,hp,hpx,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
      exact ⟨p, hp.mem_primeFactors hpn hn.ne', (hit_startPhase_iff ..).mpr (by rwa [heq])⟩
  · intro x hx y hy hxy
    have bx := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    have by' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
    change (x-a).toNat = (y-a).toNat at hxy
    omega

/-- Physical tail, uniform in the positive modulus and both endpoints.
For `H ≥ k²` the logarithms here are evaluated at `k`, not at `H`. -/
theorem eventually_actual_bad_le : ∀ᶠ k : ℕ in atTop, ∀ H z : ℕ, k^2 ≤ H → k ≤ z →
    ∀ (a : ℤ) (n : ℕ), 0 < n → n.primeFactors.card ≤ k →
    (((actual a H (z.primesBelow.sort (· ≥ ·)) 1).filter (fun x => ¬ x.natAbs.Coprime n)).card : ℝ) ≤
      96 * (H : ℝ) * log (log k) / (log k)^2 := by
  filter_upwards [eventually_hitOffsets_le] with k hsum H z hH hz a n hn hnk
  apply (Nat.cast_le.mpr (actual_bad_le_offsets a H z n hn)).trans
  exact hsum H (z-1) hH (by omega) n.primeFactors (startPhase a)
    (fun _ h => Nat.prime_of_mem_primeFactors h) ((card_filter_le ..).trans hnk)

/-- At the square length the price has absolute coefficient 384 in `log H` units.
This bounds the number of bad sites itself; no lower bound or credit hypothesis. -/
theorem eventually_actual_bad_square_le : ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, k ≤ z →
    ∀ (a : ℤ) (n : ℕ), 0 < n → n.primeFactors.card ≤ k →
    (((actual a (k^2) (z.primesBelow.sort (· ≥ ·)) 1).filter (fun x => ¬ x.natAbs.Coprime n)).card : ℝ) ≤
      384 * price (k^2) := by
  filter_upwards [eventually_actual_bad_le, eventually_gt_atTop 1] with k htail hk z hz a n hn hnk
  have hL := log_pos (show (1 : ℝ) < k by exact_mod_cast hk)
  have hlog : log ((k^2 : ℕ) : ℝ) = 2*log k := by simp [log_pow]
  have hLL : log (log k) ≤ log (log ((k^2 : ℕ) : ℝ)) := log_le_log hL (by rw [hlog]; linarith)
  apply (htail (k^2) z le_rfl hz a n hn hnk).trans
  calc _ ≤ 96 * ((k^2 : ℕ) : ℝ) * log (log ((k^2 : ℕ) : ℝ)) / (log k)^2 := by gcongr
       _ = _ := by unfold price; rw [hlog]; ring

private theorem eventually_price_sq_pos : ∀ᶠ k : ℕ in atTop, 0 < price (k^2) := by
  have hn : Tendsto (fun k : ℕ => log k) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_ge_atTop 1, eventually_gt_atTop 0] with k hL hk
  have hlog : 1 < log ((k^2 : ℕ) : ℝ) := by simpa [log_pow] using (show 1 < 2 * log k by linarith)
  have := log_pos hlog
  have := zero_lt_one.trans hlog
  unfold price
  positivity

/-- The witness is a member of the very core whose cardinality was lower bounded. -/
theorem eventually_escape_actual_square {B : ℝ} (hB : 384 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, k ≤ z → ∀ (a : ℤ) (n : ℕ), 0 < n → n.primeFactors.card ≤ k →
    B * price (k^2) ≤ ((actual a (k^2) (z.primesBelow.sort (· ≥ ·)) 1).card : ℝ) →
    ∃ x ∈ actual a (k^2) (z.primesBelow.sort (· ≥ ·)) 1, x.natAbs.Coprime n := by
  filter_upwards [eventually_actual_bad_square_le, eventually_price_sq_pos] with k ht hpos z hz a n hn hnk hcore
  by_contra! hall
  have hbad := ht z hz a n hn hnk
  rw [filter_true_of_mem hall] at hbad
  exact (mul_lt_mul_of_pos_right hB hpos).not_ge (hcore.trans hbad)

/-- A square-length physical core lower bound implies an ordinary, signed CRT escape,
without importing the project specification or its declarations. -/
theorem eventual_escape_below {z : ℕ → ℕ} (hz : ∀ᶠ k : ℕ in atTop, k ≤ z k)
    {B : ℝ} (hB : 384 < B)
    (hcore : ∀ᶠ k : ℕ in atTop, ∀ a : ℤ, B*price (k^2) ≤
      ((actual a (k^2) ((z k).primesBelow.sort (· ≥ ·)) 1).card : ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < k^2 ∧ (a+i).natAbs.Coprime n := by
  filter_upwards [eventually_escape_actual_square hB, hz, hcore] with k hesc hkz hc n hn hnk a
  obtain ⟨x,hx,hcop⟩ := hesc (z k) hkz a n hn hnk (hc a)
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp (mem_filter.mp hx).1
  refine ⟨(x-a).toNat, by omega, ?_⟩
  rwa [show a + ((x-a).toNat : ℤ) = x by omega]

end
end Erdos970.Tail3
