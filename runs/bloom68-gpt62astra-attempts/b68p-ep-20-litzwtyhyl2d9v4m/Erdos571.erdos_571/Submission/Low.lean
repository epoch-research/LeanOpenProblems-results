import Submission.LowFree

/-! The algebraic lower estimate for powers of arbitrary finite rooted atoms. -/
namespace E571
open Function Finset Filter Asymptotics SimpleGraph

namespace Low

/-- Passing to an intermediate number of vertices costs a constant factor when the
ratio of vertex counts is bounded. Use decreasing normalized density, so no assumption
on isolated vertices of the forbidden graph is necessary. -/
private theorem dilute {V : Type} (H : SimpleGraph V) {n N B : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ N) (hB : N ≤ B * n) :
    (extremalNumber N H : ℝ) ≤ 2 * (B : ℝ)^2 * extremalNumber n H := by
  have hr := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnN) hnN
  have hn' : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hN' : 0 < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hnN)
  have hh := (div_le_div_iff₀ hN' hn').mp hr
  have hB' : (N : ℝ) ≤ (B : ℝ) * n := by exact_mod_cast hB
  have h1 : (N : ℝ)^2 ≤ ((B : ℝ)*n)^2 := by gcongr
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ)^2 ≤ 2 * (n * (n-1) : ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hnr)]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (B : ℝ))
  have hc : (N.choose 2 : ℝ) ≤ 2 * (B : ℝ)^2 * (n.choose 2) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    nlinarith only [h1,h3,Nat.cast_nonneg (α := ℝ) N]
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ ≤ _ := hh
    _ ≤ (extremalNumber n H : ℝ) * (2 * (B : ℝ)^2 * (n.choose 2)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- Geometrically spaced field sizes suffice for the full lower asymptotic. -/
theorem lower_from_powers {V : Type} (H : SimpleGraph V) {a b ℓ Q : ℕ}
    (hb : 0 < b) (hab : a ≤ b) (hℓ : 1 < ℓ)
    (hseq : ∀ k : ℕ, k ≠ 0 → Q < ℓ^k → (ℓ^k)^(b+(b-a)) ≤ extremalNumber (2*(ℓ^k)^b) H) :
    Lower H (1 - (a : ℝ)/b) := by
  let z : ℝ := 1 + (1 - (a : ℝ)/b)
  let e := b+(b-a)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hz : 0 ≤ z := by dsimp [z]; linarith [(div_le_one hb').mpr hab']
  have he : (b : ℝ) * z = e := by
    dsimp [z,e]
    rw [Nat.cast_add, Nat.cast_sub hab]
    field_simp
  let B := ℓ^b
  have hB : 1 < B := Nat.one_lt_pow hb.ne' hℓ
  apply isBigO_iff.mpr
  refine ⟨2 * ((2*B : ℕ) : ℝ)^2, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (Q^b))] with n hn
  have hn2 := (le_max_left 2 (Q^b)).trans hn
  have hnQ := (le_max_right 2 (Q^b)).trans hn
  let k := (Nat.log B n).succ
  let q := ℓ^k
  have heq : q^b = B^k := by simp only [q,B,← pow_mul,Nat.mul_comm k b]
  have hlt : n < q^b := heq ▸ Nat.lt_pow_succ_log_self hB n
  have hle : q^b ≤ B*n := by
    rw [heq, show k = (Nat.log B n).succ from rfl, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hq : Q < q := by
    by_contra! hnq
    exact (hnQ.trans_lt hlt).not_ge (Nat.pow_le_pow_left hnq b)
  have hN : q^e ≤ extremalNumber (2*q^b) H := hseq k (Nat.succ_ne_zero _) hq
  have hd := dilute H hn2 (N := 2*q^b) (B := 2*B) (by omega) (by rw [mul_assoc]; omega)
  change ‖(n : ℝ)^z‖ ≤ _ * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg (by positivity)]
  calc
    (n : ℝ)^z ≤ ((q : ℝ)^b)^z := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlt.le) hz
    _ = (q : ℝ)^e := by rw [← Real.rpow_natCast_mul (by positivity), he, Real.rpow_natCast]
    _ ≤ (extremalNumber (2*q^b) H : ℝ) := by exact_mod_cast hN
    _ ≤ _ := hd

end Low

/-- For any atom, a sufficiently large fixed power is avoidable at the exponent
`2 - a / b` by polynomial hosts over growing finite extensions of one prime field. -/
theorem algebraicLower : AlgebraicLower := by
  classical
  intro A ha hab
  obtain ⟨ℓ, hℓ, hprime⟩ := Nat.exists_infinite_primes (Low.rows A * Low.rows A + 1)
  let : Fact ℓ.Prime := ⟨hprime⟩
  have hK : Low.rows A * Low.rows A < Fintype.card (ZMod ℓ) := by rw [ZMod.card]; omega
  obtain ⟨p,hp,Q,hF⟩ := Low.free_hosts A ha hab hK
  refine ⟨p,hp,Low.lower_from_powers (A.graph p) (ha.trans_le hab) hab hprime.one_lt (Q := Q) ?_⟩
  intro k hk hq
  let F := GaloisField ℓ k
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = ℓ^k := (Nat.card_eq_fintype_card.symm.trans (GaloisField.card ℓ k hk))
  obtain ⟨c,hc⟩ := hF F (hcard ▸ hq)
  have h := card_edgeFinset_le_extremalNumber hc
  rwa [Low.host_edge_card, Low.card_input A hab, Low.card_host A hab, hcard] at h

end E571
