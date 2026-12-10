import Submission.LowerFuncGraph
import Submission.SampleBounds
/-! Asymptotic lower bounds from finite-field function graphs. -/
open SimpleGraph Filter Asymptotics
namespace Erdos571

theorem extremal_lower_of_field_samples {V : Type*} (H : SimpleGraph V)
    (a b : ℕ) (hab : a ≤ b) (hb : 0 < b)
    (hs : ∀ᶠ k : ℕ in atTop,
      (2^(k+1))^(2*b-a) ≤ extremalNumber (2 * (2^(k+1))^b) H) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/b)) =O[atTop] (fun n => (extremalNumber n H : ℝ)) := by
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hr : 0 ≤ 2 - (a : ℝ)/b := by linarith [(div_le_one hbr).2 this]
  have ha2b : a ≤ 2*b := by omega
  have hack : (b:ℝ) * (2 - (a:ℝ)/b) = (2*b-a:ℕ) := by
    rw [Nat.cast_sub ha2b]
    push_cast
    field_simp
  refine rpow_isBigO_extremalNumber_of_pow H hr (B := (2:ℝ)^(2 - (a:ℝ)/b)) (by positivity)
    (2*2^b) (2^b) (by apply Nat.succ_le_of_lt; positivity) (one_lt_pow₀ (by decide) (by omega)) ?_
  filter_upwards [hs] with k hk
  have hc : (2*2^b*(2^b)^k) = 2*(2^(k+1))^b := by rw [pow_succ',mul_pow,mul_assoc,← pow_mul,← pow_mul,Nat.mul_comm b k]
  rw [hc]
  set q : ℕ := 2 ^ (k+1)
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul (by positivity), hack, Real.rpow_natCast]
  gcongr
  exact_mod_cast hk
theorem extremal_lower_of_polyHosts {V : Type*} (H : SimpleGraph V)
    (a b : ℕ) (hab : a ≤ b) (hb : 0 < b)
    (hs : ∀ᶠ k : ℕ in atTop,
      let K := GaloisField 2 (k+1)
      ∃ f : (Fin b → K) → (Fin (b-a) → K) → (Fin a → K), H.Free (funcGraph f)) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (a:ℝ)/b)) =O[atTop] (fun n => (extremalNumber n H : ℝ)) := by
  apply extremal_lower_of_field_samples H a b hab hb
  filter_upwards [hs] with k hk
  classical
  obtain ⟨f, hf⟩ := hk
  let _ := Fintype.ofFinite (GaloisField 2 (k+1))
  have hcard : Fintype.card (GaloisField 2 (k+1)) = 2 ^ (k+1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ (by omega)]
  simpa only [hcard] using polyHost_free_le_extremalNumber H hab hf
end Erdos571
