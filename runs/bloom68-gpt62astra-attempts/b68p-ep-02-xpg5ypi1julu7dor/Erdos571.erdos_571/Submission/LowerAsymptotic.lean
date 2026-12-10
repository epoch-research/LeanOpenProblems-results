import Submission.Common

/-! Transfer prime-sized hosts to lower bounds for all sufficiently large orders. -/

namespace E571
open SimpleGraph Filter

/-- Cropping from `N` to `n` loses at most a constant factor when `N ≤ K * n`.
Unlike padding by isolated vertices, this works for every forbidden graph `H`. -/
private theorem crop_bound {V : Type*} (H : SimpleGraph V) {n N K : ℕ}
    (hn : 2 ≤ n) (hnN : n ≤ N) (hK : N ≤ K * n) :
    (extremalNumber N H : ℝ) ≤ (2 * (K : ℝ)^2) * extremalNumber n H := by
  have hden := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnN) hnN
  have hnpos : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hNpos : 0 < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hnN)
  have hNr : (N : ℝ) ≤ K * (n : ℝ) := by exact_mod_cast hK
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpred : (N : ℝ) - 1 ≤ K * (2 * ((n : ℝ) - 1)) := calc
    _ ≤ (N : ℝ) := sub_le_self _ zero_le_one
    _ ≤ K * (n : ℝ) := hNr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg K)
  have hchoose : (N.choose 2 : ℝ) ≤ (2 * (K : ℝ)^2) * n.choose 2 := calc
    _ = (N : ℝ) * (N - 1) / 2 := Nat.cast_choose_two ℝ N
    _ ≤ (K * (n : ℝ)) * (K * (2 * ((n : ℝ) - 1))) / 2 := by
      have hN : (2 : ℝ) ≤ N := by exact_mod_cast hn.trans hnN
      gcongr
      linarith
    _ = _ := by rw [Nat.cast_choose_two]; ring
  apply (mul_le_mul_iff_left₀ hnpos).mp
  calc
    _ ≤ (extremalNumber n H : ℝ) * N.choose 2 := (div_le_div_iff₀ hNpos hnpos).mp hden
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (K : ℝ)^2) * n.choose 2) :=
      mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)
    _ = _ := by ring

open scoped Classical in
private theorem host_edges_le_extremal (F : Pattern) {N : ℕ} (G : SimpleGraph (Fin N))
    (hG : ¬ Models F G) : G.edgeFinset.card ≤ extremalNumber N F.graph := by
  have hfree : F.graph.Free G := by
    rintro ⟨f⟩
    apply hG
    exact ⟨f.toEmbedding, fun e ↦ f.toHom.map_adj (show F.graph.Adj (F.src e) (F.dst e) from
      ⟨e, Or.inl ⟨rfl, rfl⟩⟩)⟩
  simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree

/-- Bertrand applied to the integer `b`-th root gives an oversized prime power,
within a fixed factor of `n`. -/
private theorem prime_power_window {P b n : ℕ} (hb : b ≠ 0) (hn : 2 ≤ n) (hP : P^b ≤ n) :
    ∃ p : ℕ, P ≤ p ∧ p.Prime ∧ n ≤ p^b ∧ p^b ≤ 2^b * n := by
  let m := Nat.nthRoot b n
  have hm : 1 ≤ m := (Nat.le_nthRoot_iff hb).2 (by simpa using (show 1 ≤ n by omega))
  have hPm : P ≤ m := (Nat.le_nthRoot_iff hb).2 hP
  obtain ⟨p, hp, hmp, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨p, hPm.trans hmp.le, hp, ((Nat.nthRoot_lt_iff hb).1 hmp).le, ?_⟩
  calc
    p^b ≤ (2 * m)^b := Nat.pow_le_pow_left hp₂ b
    _ = 2^b * m^b := mul_pow _ _ _
    _ ≤ 2^b * n := Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le (.inl hb))

private theorem rpow_le_host_edges {n p a b : ℕ} (hb : 0 < b) (hab : a ≤ b) (hn : n ≤ p^b) :
    (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ (p : ℝ) ^ (2*b-a) := by
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hx : 0 ≤ 2 - (a : ℝ) / b := by
    linarith [(div_le_one hbR).mpr (Nat.cast_le.mpr hab)]
  have he : (b : ℝ) * (2 - (a : ℝ) / b) = ((2*b-a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ 2*b), Nat.cast_mul, Nat.cast_ofNat, mul_sub,
      mul_div_cancel₀ _ hbR.ne', mul_comm]
  calc
    _ ≤ ((p : ℝ)^b) ^ (2 - (a : ℝ) / b) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hx
    _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), he, Real.rpow_natCast]

open scoped Classical in
-- `r` is kept to match the strand parameters of `lower_host`.
set_option linter.unusedVariables false in
/-- Prime-uniform hosts excluding a fixed pattern give a power lower bound for
its extremal number at every sufficiently large order. -/
theorem prime_hosts_lower (F : Pattern) (r a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (P : ℕ)
    (hhost : ∀ p : ℕ, P ≤ p → Nat.Prime p → ∃ G : SimpleGraph (Fin (2*p^b)),
      G.edgeFinset.card = p^(2*b-a) ∧ ¬ Models F G) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ extremalNumber n F.graph := by
  classical
  let K : ℕ := 2 * 2^b
  have hc : 0 < 2 * (K : ℝ)^2 := by dsimp only [K]; positivity
  refine ⟨(2 * (K : ℝ)^2)⁻¹, inv_pos.mpr hc, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (P^b)] with n hn hP
  have hb := ha.trans_le hab
  obtain ⟨p, hpP, hp, hnp, hpN⟩ := prime_power_window hb.ne' hn hP
  obtain ⟨G, hcard, hG⟩ := hhost p hpP hp
  have hedges := host_edges_le_extremal F G hG
  rw [hcard] at hedges
  have hN : 2 * p^b ≤ K * n := by
    simpa only [K, Nat.mul_assoc] using Nat.mul_le_mul_left 2 hpN
  apply (inv_mul_le_iff₀ hc).mpr
  calc
    _ ≤ (p : ℝ) ^ (2*b-a) := rpow_le_host_edges hb hab hnp
    _ ≤ (extremalNumber (2*p^b) F.graph : ℝ) := by exact_mod_cast hedges
    _ ≤ _ := crop_bound F.graph hn (by omega) hN

end E571
