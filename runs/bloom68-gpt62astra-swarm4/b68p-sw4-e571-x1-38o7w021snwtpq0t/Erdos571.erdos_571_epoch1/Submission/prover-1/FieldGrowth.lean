import FormalConjecturesUtil

/-!
# From prime-power constructions to an extremal lower bound

An edge bound on `q ^ b` vertices for every sufficiently large prime `q` gives a
lower bound at every sufficiently large order. Padding a host graph with isolated
vertices preserves `H`-freeness when `H` has no isolated vertices.
-/

namespace Erdos571

open SimpleGraph Filter Asymptotics

/-- Mapping a host graph along an embedding only adds isolated vertices; any copy
of a forbidden graph with no isolated vertices lifts back to the original host. -/
theorem free_map_of_noIsolated {W U V : Type*} {H : SimpleGraph W} {G : SimpleGraph U}
    (hH : ∀ u, ∃ v, H.Adj u v) (hG : H.Free G) (e : U ↪ V) : H.Free (G.map e) := by
  rintro ⟨c⟩
  have hpre (u : W) : ∃ x, e x = c u := by
    obtain ⟨v, huv⟩ := hH u
    obtain ⟨x, _, _, hx, _⟩ := (map_adj e G _ _).mp (c.toHom.map_adj huv)
    exact ⟨x, hx⟩
  choose f hf using hpre
  apply hG
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro u v huv
    apply (map_adj_apply (f := e)).mp
    simpa only [hf, Copy.toHom_apply] using c.toHom.map_adj huv
  · intro u v huv
    apply c.injective
    exact (hf u).symm.trans ((congrArg e huv).trans (hf v))

/-- The extremal number of a graph without isolated vertices is monotone in
its order, including when an order admits no `H`-free graph. -/
theorem extremalNumber_monotone_of_noIsolated {W : Type*} {H : SimpleGraph W}
    (hH : ∀ u, ∃ v, H.Adj u v) : Monotone (fun n => extremalNumber n H) := by
  classical
  intro m n hmn
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG
  let e := Fin.castLEEmb hmn
  calc
    G.edgeFinset.card = (G.map e).edgeFinset.card := by
      convert! (card_edgeFinset_map e G).symm
    _ ≤ extremalNumber n H := by
      simpa only [Fintype.card_fin] using
        card_edgeFinset_le_extremalNumber (free_map_of_noIsolated hH hG e)

/-- Bertrand applied at half the integer `b`-th root gives a prime power just
below `n`, with a multiplicative gap bounded independently of `n`. -/
theorem eventually_exists_prime_pow_between {b : ℕ} (hb : 0 < b) (Q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ q ≥ Q, q.Prime ∧ q ^ b ≤ n ∧ n < (2 * q) ^ b := by
  refine eventually_atTop.2 ⟨(2 * (Q + 1)) ^ b, fun n hn => ?_⟩
  have hr : 2 * (Q + 1) ≤ Nat.nthRoot b n := (Nat.le_nthRoot_iff hb.ne').2 hn
  obtain ⟨q, hq, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nthRoot b n / 2) (by omega)
  exact ⟨q, by omega, hq, (Nat.le_nthRoot_iff hb.ne').1 (by omega),
    (Nat.nthRoot_lt_iff hb.ne').1 (by omega)⟩

/-- For `x = q ^ b ≥ 2`, we have `x ^ 2 ≤ 4 * x.choose 2`. Dividing by
`q ^ a = x ^ (a / b)` gives the desired exponent at the prime power. -/
private theorem rpow_le_four_mul_of_choose_le {a b q m : ℕ} (hb : 0 < b) (hq : 2 ≤ q)
    (h : (q ^ b).choose 2 ≤ q ^ a * m) :
    ((q : ℝ) ^ b) ^ (2 - (a : ℝ) / b) ≤ 4 * (m : ℝ) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hx : 2 ≤ (q : ℝ) ^ b := by exact_mod_cast hq.trans (Nat.le_self_pow hb.ne' q)
  have hcast : ((q ^ b).choose 2 : ℝ) ≤ (q : ℝ) ^ a * (m : ℝ) := by exact_mod_cast h
  rw [Nat.cast_choose_two, Nat.cast_pow] at hcast
  have hden : ((q : ℝ) ^ b) ^ ((a : ℝ) / b) = (q : ℝ) ^ a := by
    rw [← Real.rpow_natCast (q : ℝ) b, ← Real.rpow_mul hq'.le,
      mul_div_cancel₀ _ hb', Real.rpow_natCast]
  rw [Real.rpow_sub (pow_pos hq' _), Real.rpow_two, hden, div_le_iff₀ (pow_pos hq' a)]
  nlinarith only [hcast, mul_nonneg (pow_nonneg hq'.le b) (sub_nonneg.mpr hx)]

/-- A prime-power lower bound for the extremal number yields an asymptotic lower
bound at every order. Positivity of `b` follows from `0 < a ≤ b`. -/
theorem isBigO_extremalNumber_of_prime_powers {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : ∀ u, ∃ v, H.Adj u v) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∃ Q : ℕ, ∀ q ≥ Q, q.Prime → (q ^ b).choose 2 ≤ q ^ a * extremalNumber (q ^ b) H) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ))) =O[atTop]
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  obtain ⟨Q, hQ⟩ := h
  have hb := ha.trans_le hab
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  let s : ℝ := 2 - (a : ℝ) / b
  have hs : 0 ≤ s := by
    have hdiv : (a : ℝ) / b ≤ 1 := (div_le_one hb').2 (by exact_mod_cast hab)
    dsimp [s]
    linarith
  refine isBigO_iff.mpr ⟨((2 : ℝ) ^ b) ^ s * 4, ?_⟩
  filter_upwards [eventually_exists_prime_pow_between hb Q] with n hn
  obtain ⟨q, hqQ, hq, hl, hu⟩ := hn
  have hcount : (q ^ b).choose 2 ≤ q ^ a * extremalNumber n H :=
    (hQ q hqQ hq).trans (Nat.mul_le_mul_left _ (extremalNumber_monotone_of_noIsolated hH hl))
  have hnp : (n : ℝ) ≤ (2 : ℝ) ^ b * (q : ℝ) ^ b := by
    rw [← mul_pow]
    exact_mod_cast hu.le
  change ‖(n : ℝ) ^ s‖ ≤ _ * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ s ≤ ((2 : ℝ) ^ b * (q : ℝ) ^ b) ^ s := Real.rpow_le_rpow (by positivity) hnp hs
    _ = ((2 : ℝ) ^ b) ^ s * ((q : ℝ) ^ b) ^ s := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ ((2 : ℝ) ^ b) ^ s * (4 * (extremalNumber n H : ℝ)) :=
      mul_le_mul_of_nonneg_left (rpow_le_four_mul_of_choose_le hb hq.two_le hcount) (by positivity)
    _ = _ := by ring

end Erdos571
