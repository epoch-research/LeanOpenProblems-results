import Submission.EG.Heavy

/-! # Uniform routing and ledger bounds for the heavy interblock graph -/

namespace EG.Union
open Filter Real

/-- One choice of integer parameters for both passes over every core. Here `m`
counts interblock edges and `t` counts original cores, not heavy blocks. -/
structure Parameters (n m t : ℕ) where
  D : ℕ
  len : ℕ
  order : 1 ≤ n
  pos : 0 < D
  pair : Route.Budget (Heavy.coreRate n) n m D D 0 len
  proxy : Route.Budget (3 * Heavy.coreRate n / 4) n m D 1 (m / D) len
  ports : (t : ℝ) * ((m : ℝ) / D + 1) ≤ 2 * (n : ℝ)^(986/1000 : ℝ)
  fee : 10 * ((n : ℝ) + t * ((D : ℝ) + (m : ℝ) / D + 1)) ≤ 50 * n

private theorem parameters_of_gap {n m t : ℕ} (hn : 1 ≤ n)
    (gap : 4096 ≤ (n : ℝ)^(14/1000 : ℝ))
    (hm : (m : ℝ) ≤ (n : ℝ)^(1964/1000 : ℝ)) (ht : (t : ℝ) ≤ (n : ℝ)^(2/1000 : ℝ)) :
    Nonempty (Parameters n m t) := by
  -- Work in thousandths of an exponent, so multiplying powers just adds indices.
  let P (i : ℕ) := (n : ℝ)^((i : ℝ)/1000)
  change 4096 ≤ P 14 at gap
  change (m : ℝ) ≤ P 1964 at hm
  change (t : ℝ) ≤ P 2 at ht
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have one (i : ℕ) : 1 ≤ P i := one_le_rpow hn1 (by positivity)
  have pos (i : ℕ) : 0 < P i := zero_lt_one.trans_le (one i)
  have mono {i j : ℕ} (hij : i ≤ j) : P i ≤ P j := rpow_le_rpow_of_exponent_le hn1
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have prod (i j : ℕ) : P i * P j = P (i+j) := by
    simp only [P, Nat.cast_add, add_div, rpow_add hn0]
  have order : P 1000 = n := by norm_num [P]
  have room : 4096 * P 984 ≤ P 998 :=
    (mul_le_mul_of_nonneg_right gap (pos 984).le).trans_eq (prod 14 984)

  let D := ⌈P 980⌉₊
  let ℓ := ⌈10 * P 2⌉₊
  have dlo : P 980 ≤ (D : ℝ) := Nat.le_ceil _
  have dpos := (pos 980).trans_le dlo
  have dhi : (D : ℝ) ≤ 2 * P 980 := by
    linarith only [Nat.ceil_lt_add_one (pos 980).le, one 980]
  have per : (m : ℝ) / D ≤ P 984 := (div_le_iff₀ dpos).mpr <| calc
    (m : ℝ) ≤ P 1964 := hm
    _ = P 984 * P 980 := (prod 984 980).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left dlo (pos 984).le
  have lenlo : 10 * P 2 ≤ (ℓ : ℝ) := Nat.le_ceil _
  have lenhi : (ℓ : ℝ) ≤ 11 * P 2 := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 10 * P 2 by positivity), one 2]
  have dscale : P 980 ≤ P 984 := mono (by decide)

  -- A common bound at any rate at least three quarters of the original rate.
  -- All four ban terms are measured in units of P 984.
  have route (g : ℝ) (b k : ℕ) (hg : 3 * P 998 / 4 ≤ g)
      (hb : (b : ℝ) ≤ 2 * P 980) (hk : (k : ℝ) ≤ P 984) : Route.Budget g n m D b k ℓ := by
    have hg0 : 0 < g := by linarith only [hg, pos 998]
    have num : 2 * (m : ℝ) * ℓ ≤ 22 * (P 984 * P 998) := calc
      _ ≤ 2 * P 1964 * (11 * P 2) := mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num))
        lenhi (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pos _).le)
      _ = 22 * (P 1964 * P 2) := by ring
      _ ≤ _ := by rw [prod, prod]; exact mul_le_mul_of_nonneg_left (mono (by decide)) (by norm_num)
    have hot : 2 * (m : ℝ) * ℓ / (g/8) ≤ 352 * P 984 := by
      apply (div_le_iff₀ (by positivity : 0 < g/8)).mpr
      have half : P 998 / 2 ≤ g := by linarith only [hg, pos 998]
      linarith only [num, mul_le_mul_of_nonneg_left half (pos 984).le]
    have paths : (b : ℝ) * ((ℓ : ℝ) + 1) ≤ 24 * P 984 := calc
      _ ≤ (2 * P 980) * (12 * P 2) := mul_le_mul hb (by linarith only [lenhi, one 2])
        (by positivity) (mul_nonneg (by norm_num) (pos _).le)
      _ = 24 * (P 980 * P 2) := by ring
      _ ≤ _ := by rw [prod]; exact mul_le_mul_of_nonneg_left (mono (by decide)) (by norm_num)
    refine ⟨hg0, le_trans ?_ lenlo, ?_, ?_⟩
    · apply (div_le_iff₀ hg0).mpr
      have eqn : P 2 * P 998 = n := (prod 2 998).trans order
      linarith only [mul_le_mul_of_nonneg_left hg (pos 2).le, eqn, hn0]
    · linarith only [hg, room, dhi, dscale, one 984]
    · linarith only [hg, room, hot, hk, hb, dscale, paths]

  -- The per-core part of either charge is O(P 984); summing adds just P 2.
  have sum_bound {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c * P 984) : (t : ℝ) * x ≤ c * P 986 := calc
    _ ≤ P 2 * (c * P 984) := mul_le_mul ht hxc hx (pos _).le
    _ = _ := by rw [← prod 2 984]; ring
  refine ⟨⟨D, ℓ, hn, Nat.cast_pos.mp dpos, ?_, ?_, ?_, ?_⟩⟩
  · exact route (P 998) D 0 (by linarith only [pos 998]) dhi (by simpa using (pos 984).le)
  · exact route (3 * P 998 / 4) 1 (m / D) le_rfl (by rw [Nat.cast_one]; linarith only [one 980])
      (Nat.cast_div_le.trans per)
  · exact sum_bound (by positivity) (by linarith only [per, one 984])
  · have extra : (t : ℝ) * ((D : ℝ) + (m : ℝ) / D + 1) ≤ 4 * P 986 :=
      sum_bound (by positivity) (by linarith only [dhi, per, dscale, one 984])
    have linear : P 986 ≤ (n : ℝ) := (mono (show 986 ≤ 1000 by decide)).trans_eq order
    linarith only [extra, linear]

/-- One order cutoff works for all interblock graph sizes and core counts. -/
theorem eventually_parameters : ∀ᶠ n : ℕ in atTop, ∀ m t : ℕ,
    (m : ℝ) ≤ (n : ℝ)^(1964/1000 : ℝ) → (t : ℝ) ≤ (n : ℝ)^(2/1000 : ℝ) →
    Nonempty (Parameters n m t) := by
  have gap : ∀ᶠ n : ℕ in atTop, 4096 ≤ (n : ℝ)^(14/1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 14/1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4096
  filter_upwards [eventually_ge_atTop (1 : ℕ), gap] with n hn hg
  exact fun _ _ => parameters_of_gap hn hg

/-- Applying the crude exponent on the compressed support still costs only
linear order in the original graph: `.986 * 1.005 ≤ 1`. -/
theorem crude_price {n k : ℕ} (hn : 1 ≤ n) (hk : (k : ℝ) ≤ 2 * (n : ℝ)^(986/1000 : ℝ)) :
    (k : ℝ)^(1 + 5/1000 : ℝ) ≤ 4 * n := by
  have exponent : (n : ℝ)^((986/1000 : ℝ) * (1 + 5/1000)) ≤ n := calc
    _ ≤ (n : ℝ)^(1 : ℝ) := rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    _ = _ := rpow_one _
  have factor : (2 : ℝ)^(1 + 5/1000 : ℝ) ≤ 4 := calc
    _ ≤ (2 : ℝ)^(2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = _ := by norm_num
  calc
    _ ≤ (2 * (n : ℝ)^(986/1000 : ℝ))^(1 + 5/1000 : ℝ) := rpow_le_rpow (Nat.cast_nonneg _) hk (by norm_num)
    _ = (2 : ℝ)^(1 + 5/1000 : ℝ) * (n : ℝ)^((986/1000 : ℝ) * (1 + 5/1000)) := by
      rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (rpow_nonneg (Nat.cast_nonneg _) _), rpow_mul (Nat.cast_nonneg n)]
    _ ≤ _ := mul_le_mul factor exponent (rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)

end EG.Union
