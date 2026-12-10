import Submission.AlgebraicLower.FiniteLowerBound
import Submission.AlgebraicLower.ExtremalMonotonicity
import Submission.AlgebraicLower.PrimeInterpolation

/-! # The Bukh–Conlon lower bound for a finite balanced rooted witness

The fixed integer embedding family, both color orientations, geometric bad
parameter bound, vertex isolation, finite averaging, and Bertrand interpolation
are discharged in the imported modules. No geometric or probabilistic contract
remains in the entry theorem.
-/
noncomputable section
open Filter Asymptotics
namespace Erdos571Lower

/-- Prime-field estimates on a geometrically spaced host scale imply an
all-integer asymptotic lower bound. -/
theorem prime_lower_to_bigO (b m Q : ℕ) (hb : 0 < b) (f : ℕ → ℕ)
    (hf : Monotone f)
    (hp : ∀ p : ℕ, Nat.Prime p → Q ≤ p →
      (p : ℝ) ^ m / 2 ≤ (f (2 * p ^ b) : ℝ)) :
    IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ ((m : ℝ) / b)) (fun n ↦ (f n : ℝ)) := by
  let A : ℕ := 2 * 4 ^ b
  let α : ℝ := (m : ℝ) / b
  have hα : 0 ≤ α := by positivity
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hmul : (b : ℝ) * α = m := by dsimp [α]; field_simp
  apply IsBigO.of_bound (2 * (A : ℝ) ^ α)
  filter_upwards [eventually_ge_atTop (2 * (2 * (Q + 1)) ^ b)] with n hn
  obtain ⟨p, hprime, hpQ, hpn, hnp⟩ := exists_prime_host_scale b Q hb n hn
  have hlow : (p : ℝ) ^ m / 2 ≤ (f n : ℝ) := (hp p hprime hpQ).trans (by exact_mod_cast hf hpn)
  have hscale : (n : ℝ) ≤ (A : ℝ) * (p : ℝ) ^ b := by exact_mod_cast hnp
  have hpow : ((p : ℝ) ^ b) ^ α = (p : ℝ) ^ m := by
    rw [← Real.rpow_natCast (p : ℝ) b, ← Real.rpow_mul (Nat.cast_nonneg p),
      hmul, Real.rpow_natCast]
  have hupper := Real.rpow_le_rpow (Nat.cast_nonneg n) hscale hα
  rw [Real.mul_rpow (Nat.cast_nonneg A) (by positivity), hpow] at hupper
  have hC : 0 ≤ (A : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg A) _
  have hh := mul_le_mul_of_nonneg_left hlow hC
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    abs_of_nonneg (Nat.cast_nonneg (f n) : (0 : ℝ) ≤ (f n : ℝ))]
  change (n : ℝ) ^ α ≤ _
  nlinarith

namespace EmbeddingFamily
variable {V E : Type} [Fintype V] [Fintype E] (F : RootedGraph.Frame V E)

/-- **Complete lower-bound assembly.** The target power is fixed before n
or the finite field is chosen. The hypotheses are only validity, ordinary
incident-edge balance, and the range a ≤ b. -/
theorem lower_bound (hF : F.Valid) (hB : F.Balanced) (hab : F.a ≤ F.b) :
    IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (2 - (F.a : ℝ) / F.b))
      (fun n ↦ (SimpleGraph.extremalNumber n
        (F.power hF.independent (powerSize F)).graph : ℝ)) := by
  have hb : 0 < F.b := (a_pos F hF).trans_le hab
  have hr : ((2 * F.b - F.a : ℕ) : ℝ) / F.b = 2 - (F.a : ℝ) / F.b := by
    rw [Nat.cast_sub (by omega : F.a ≤ 2 * F.b), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [← hr]
  apply prime_lower_to_bigO F.b (2 * F.b - F.a) (4 * totalBadConstant F) hb
    (fun n ↦ SimpleGraph.extremalNumber n (F.power hF.independent (powerSize F)).graph)
    (extremalNumber_mono (Frame.no_isolated _ (F.power_valid hF (powerSize_pos F))))
  intro p hp hpQ
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have h := extremal_at_field F (K := ZMod p) hF hB hab (by simpa using hpQ)
  simpa only [ZMod.card] using h

end EmbeddingFamily
end Erdos571Lower

namespace RootedGraph.Frame

/-- Nonempty roots and connectedness imply the lower-bound parameter range. -/
theorem a_le_b {V E : Type} [Fintype V] [Fintype E] (F : RootedGraph.Frame V E)
    (hF : F.Valid) : F.a ≤ F.b := by
  have hc := hF.connected.card_vert_le_card_edgeSet_add_one
  rw [F.net.card_edges, Nat.card_eq_fintype_card] at hc
  have hs := Fintype.card_subtype_compl F.root
  have hr : 0 < Fintype.card F.Root := by
    let := hF.root_nonempty
    exact Fintype.card_pos
  change F.a = Fintype.card V - Fintype.card F.Root at hs
  change F.a ≤ Fintype.card E
  omega

end RootedGraph.Frame

namespace RootedGraph.Witness

/-- The ordinary rooted power of a witness. -/
noncomputable def power (W : RootedGraph.Witness) (t : ℕ) :=
  W.frame.power W.valid.independent t

/-- **Bukh–Conlon Ω lower bound for any balanced rooted witness with 1 ≤ a ≤ b.**
There is a fixed positive integer t; the bound holds at all sufficiently large
integer host sizes, not just along primes or prime powers. -/
theorem exists_power_lower_bound_of_le (W : RootedGraph.Witness) (hab : W.a ≤ W.b) :
    ∃ t : ℕ, 0 < t ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ (n : ℝ) ^ (2 - (W.a : ℝ) / W.b))
        (fun n ↦ (SimpleGraph.extremalNumber n (W.power t).graph : ℝ)) := by
  exact ⟨Erdos571Lower.EmbeddingFamily.powerSize W.frame,
    Erdos571Lower.EmbeddingFamily.powerSize_pos W.frame,
    Erdos571Lower.EmbeddingFamily.lower_bound W.frame W.valid W.balanced hab⟩

/-- **Unconditional witness entry point.** Validity already entails 1 ≤ a ≤ b,
so the requested fixed-power Ω bound has no additional hypotheses. -/
theorem exists_power_lower_bound (W : RootedGraph.Witness) :
    ∃ t : ℕ, 0 < t ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ (n : ℝ) ^ (2 - (W.a : ℝ) / W.b))
        (fun n ↦ (SimpleGraph.extremalNumber n (W.power t).graph : ℝ)) :=
  exists_power_lower_bound_of_le W (W.frame.a_le_b W.valid)

end RootedGraph.Witness
