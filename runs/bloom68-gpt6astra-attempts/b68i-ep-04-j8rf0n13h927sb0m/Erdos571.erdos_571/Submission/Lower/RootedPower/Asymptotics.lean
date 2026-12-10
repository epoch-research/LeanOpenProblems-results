import Submission.Lower.RootedPower.Polynomial
import Submission.Lower.RootedPower.Padding
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Rounded Bertrand primes and isolated padding give the lower bound at every large order. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph

/-- A prime scale below the required order and within a fixed factor of its `b`th root. -/
theorem primes_at_scale (b P0 : ℕ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ q : ℕ,
      q.Prime ∧ P0 < q ∧ 2*q^b ≤ n ∧ n ≤ (2*2^b)*q^b := by
  refine ⟨2*(2*(P0+1))^b,fun n hn => ?_⟩
  let t := Nat.nthRoot b (n/2)
  have ht : 2*(P0+1) ≤ t := by
    apply (Nat.le_nthRoot_iff hb.ne').mpr
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
    simpa only [Nat.mul_comm] using hn
  have ht0 : t/2 ≠ 0 := by omega
  obtain ⟨q,hq,hqlo,hqhi⟩ := Nat.exists_prime_lt_and_le_two_mul (t/2) ht0
  have hqt : q ≤ t := by omega
  have hpow : t^b ≤ n/2 := Nat.pow_nthRoot_le (Or.inl hb.ne')
  have horder : 2*q^b ≤ n := by
    have hqpow := Nat.pow_le_pow_left hqt b
    omega
  have hnhi : n < 2*(t+1)^b := by
    have h := Nat.lt_pow_nthRoot_add_one hb.ne' (n/2)
    change n/2 < (t+1)^b at h
    omega
  have htq : t+1 ≤ 2*q := by omega
  have hscale : n ≤ (2*2^b)*q^b := by
    calc
      _ ≤ 2*(t+1)^b := hnhi.le
      _ ≤ 2*(2*q)^b := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left htq b)
      _ = _ := by rw [mul_pow]; ring
  exact ⟨q,hq,by omega,horder,hscale⟩

/-- The last analytic step, with the prime-scale hosts supplied by the proved construction. -/
theorem lowerBound_of_prime_hosts {W : Type*} (H : SimpleGraph W)
    (hH : ∀ v, ∃ u, H.Adj v u) {a b : ℕ} (hb : 0 < b) (hab : a ≤ b)
    (P0 : ℕ)
    (hhost : ∀ (q : ℕ) [Fact q.Prime], P0 < q →
      ∃ G : SimpleGraph (HostVertex b (ZMod q)), H.Free G ∧ q^(2*b-a) ≤ 2*G.edgeSet.ncard) :
    LowerBound H (2-(a : ℝ)/(b : ℝ)) := by
  let α : ℝ := 2-(a : ℝ)/(b : ℝ)
  let B : ℝ := ((2*2^b : ℕ) : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hα : 0 ≤ α := by
    have hfrac : (a : ℝ)/(b : ℝ) ≤ 1 := (div_le_one hbR).mpr (by exact_mod_cast hab)
    dsimp [α]
    linarith
  have hab' : a ≤ 2*b := by omega
  have hmul : (b : ℝ)*α = ((2*b-a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hab',Nat.cast_mul,Nat.cast_ofNat]
    dsimp [α]
    field_simp
  have hBp : 0 < B^α := Real.rpow_pos_of_pos hB α
  let c : ℝ := 1/(2*B^α)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcancel : c*(B^α) = (1/2 : ℝ) := by
    dsimp [c]
    field_simp
  obtain ⟨N,hN⟩ := primes_at_scale b P0 hb
  refine ⟨c,hc,N,fun n hn => ?_⟩
  obtain ⟨q,hq,hlarge,horder,hscale⟩ := hN n hn
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨G,hfree,hedges⟩ := hhost q hlarge
  have hcard : Fintype.card (HostVertex b (ZMod q)) ≤ n := by
    simpa only [card_hostVertex,ZMod.card] using horder
  have hext := edgeCount_le_extremal_of_card_le hH hfree hcard
  have hscaleR : (n : ℝ) ≤ B*(q : ℝ)^b := by
    dsimp [B]
    exact_mod_cast hscale
  have hpow : (n : ℝ)^α ≤ B^α*(q : ℝ)^(2*b-a) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg n) hscaleR hα
    rw [Real.mul_rpow hB.le (pow_nonneg (Nat.cast_nonneg q) b),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg q) b α,hmul,Real.rpow_natCast] at h
    exact h
  have heR : (q : ℝ)^(2*b-a) ≤ 2*(G.edgeSet.ncard : ℝ) := by exact_mod_cast hedges
  calc
    c*(n : ℝ)^α ≤ c*(B^α*(q : ℝ)^(2*b-a)) := mul_le_mul_of_nonneg_left hpow hc.le
    _ = (q : ℝ)^(2*b-a)/2 := by rw [← mul_assoc,hcancel]; ring
    _ ≤ (G.edgeSet.ncard : ℝ) := by linarith
    _ ≤ (SimpleGraph.extremalNumber n H : ℝ) := by exact_mod_cast hext

end Erdos571Proof.RootedPowerLower
