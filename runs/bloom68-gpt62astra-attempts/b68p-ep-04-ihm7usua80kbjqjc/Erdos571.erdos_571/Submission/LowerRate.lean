import Submission.PolySpec

/-! # A lower bound from polynomial hosts

A single excluded power works over every sufficiently large binary extension field.
We pass from its geometric sequence of host orders to all large orders using
antitonicity of the extremal edge density, not monotonicity of the edge count.
-/

namespace E571.Poly

open Asymptotics Filter Fintype SimpleGraph

/-- Fix the power and exceptional polynomial before varying the field. -/
private theorem field_edge_bounds (F : Rooted) (he : 0 < card F.E)
    (hab : card F.Inn ≤ card F.E) (hx : Exclusion F) (hd : Dense) :
    ∃ t : ℕ, 0 < t ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let q : ℕ := 2 ^ k
      q ^ (2 * card F.E) ≤ 2 * extremalNumber (2 * q ^ card F.E) (F.power t).graph *
        q ^ card F.Inn := by
  classical
  obtain ⟨t, ht, P, hP, hfree⟩ := hx
  have hz : 0 < card (Labels F) := by
    simp only [Labels, Sample, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (Nat.succ_pos _) he
  obtain ⟨q₀, htable⟩ := hd F.Inn F.E (Labels F) he hab hz P hP
  refine ⟨t, ht, q₀ + 1, ?_⟩
  intro k hk
  let L := GaloisField 2 k
  let : Fintype L := Fintype.ofFinite L
  have hq : card L = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k (by omega)
  obtain ⟨c, hc, hedges⟩ := htable (L := L) (by
    rw [hq]
    exact (by omega : q₀ ≤ k).trans Nat.lt_two_pow_self.le)
  have hle := card_edgeFinset_le_extremalNumber (hfree c hc)
  simp only [Fintype.card_sum, Fintype.card_fun, ← two_mul, hq] at hle
  rw [hq] at hedges
  exact hedges.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle))

/-- The edge estimate at `2*q^b` has precisely the exponent `2-a/b`. -/
private theorem field_order_rate {a b q e : ℕ} (hb : 0 < b) (hq : 0 < q)
    (h : q ^ (2 * b) ≤ 2 * e * q ^ a) :
    ((2 * q ^ b : ℕ) : ℝ) ^ (2 - (a : ℝ) / b) ≤ (2 : ℝ) ^ (2 - (a : ℝ) / b) * 2 * e := by
  let s := 2 - (a : ℝ) / b
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hbs : (b : ℝ) * s = ((2 * b : ℕ) : ℝ) - a := by
    dsimp [s]
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ hb', mul_comm]
  have hhalf : ((q : ℝ) ^ b) ^ s ≤ 2 * (e : ℝ) := by
    rw [← Real.rpow_natCast_mul hq'.le, hbs, Real.rpow_sub hq', Real.rpow_natCast,
      Real.rpow_natCast, div_le_iff₀ (pow_pos hq' a)]
    exact_mod_cast h
  change ((2 * q ^ b : ℕ) : ℝ) ^ s ≤ (2 : ℝ) ^ s * 2 * e
  push_cast
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hq'.le _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg (by norm_num) _)

/-- Going down from `N` to `n` within a factor `B` costs at most `2*B^2`
in the extremal number, since it costs at most this factor in `choose 2`. -/
private theorem extremal_le_of_nearby {W : Type*} (H : SimpleGraph W) {n N B : ℕ}
    (hn : 2 ≤ n) (hlo : n ≤ N) (hhi : N ≤ B * n) :
    (extremalNumber N H : ℝ) ≤ (2 * (B : ℝ) ^ 2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (N : ℝ) ≤ B * n := by exact_mod_cast hhi
  have hchoose : (N.choose 2 : ℝ) ≤ (2 * (B : ℝ) ^ 2) * n.choose 2 := by
    calc
      (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
        rw [Nat.cast_choose_two]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ ((B : ℝ) * n) ^ 2 / 2 := by gcongr
      _ = (B : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2) := by ring
      _ ≤ (B : ℝ) ^ 2 * (2 * (n.choose 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [Nat.cast_choose_two]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')]
      _ = _ := by ring
  have hcn : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hcN : 0 < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hlo)
  refine le_of_mul_le_mul_right ?_ hcn
  calc
    (extremalNumber N H : ℝ) * n.choose 2 ≤ (extremalNumber n H : ℝ) * N.choose 2 :=
      (div_le_div_iff₀ hcN hcn).mp (antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hlo) hlo)
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (B : ℝ) ^ 2) * n.choose 2) :=
      mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Above the starting order, a geometric order in `[n, B*n]` is always available. -/
private theorem nearby_order {B k₀ n : ℕ} (hB : 1 < B) (hn : 2 * B ^ k₀ ≤ n) :
    ∃ k ≥ k₀, n ≤ 2 * B ^ k ∧ 2 * B ^ k ≤ B * n := by
  have h0 : B ^ k₀ ≤ n / 2 := by omega
  have hpos : 0 < B ^ k₀ := pow_pos (by omega) _
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (by omega : 1 ≤ n / 2) hB
  refine ⟨j + 1, (Nat.pow_le_pow_iff_right hB).mp (h0.trans hj'.le), by omega, ?_⟩
  calc
    2 * B ^ (j + 1) = B * (2 * B ^ j) := by rw [pow_succ]; ring
    _ ≤ B * n := Nat.mul_le_mul_left B (by omega)

/-- A fixed power of the rooted graph has extremal number at least of order `n^(2-a/b)`,
where `a` counts the private vertices and `b` counts the edges. -/
theorem lower_rate (F : Rooted) (he : 0 < card F.E) (hab : card F.Inn ≤ card F.E)
    (hx : Exclusion F) (hd : Dense) :
    ∃ t : ℕ, 0 < t ∧
      (fun n : ℕ => (n : ℝ) ^ (2 - (card F.Inn : ℝ) / (card F.E : ℝ))) =O[Filter.atTop]
        (fun n : ℕ => (extremalNumber n (F.power t).graph : ℝ)) := by
  obtain ⟨t, ht, k₀, hfield⟩ := field_edge_bounds F he hab hx hd
  refine ⟨t, ht, ?_⟩
  let H := (F.power t).graph
  let b := card F.E
  let B : ℕ := 2 ^ b
  let s := 2 - (card F.Inn : ℝ) / b
  have hB : 1 < B := Nat.one_lt_pow he.ne' (by decide)
  have hs : 0 ≤ s := by
    have hfrac : (card F.Inn : ℝ) / b ≤ 1 :=
      (div_le_one₀ (by exact_mod_cast he : (0 : ℝ) < b)).2 (by exact_mod_cast hab)
    exact sub_nonneg.mpr (hfrac.trans (by norm_num))
  refine isBigO_iff.mpr ⟨((2 : ℝ) ^ s * 2) * (2 * (B : ℝ) ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * B ^ k₀), eventually_ge_atTop 2] with n hlarge hn
  obtain ⟨k, hk, hlo, hhi⟩ := nearby_order hB hlarge
  let N := 2 * B ^ k
  have hN : N = 2 * (2 ^ k : ℕ) ^ b := by
    simp only [N, B, ← pow_mul, Nat.mul_comm b k]
  have hrate : (N : ℝ) ^ s ≤ (2 : ℝ) ^ s * 2 * extremalNumber N H := by
    rw [hN]
    exact field_order_rate he (pow_pos (by decide : 0 < 2) k) (hfield k hk)
  change ‖(n : ℝ) ^ s‖ ≤ _ * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ s ≤ (N : ℝ) ^ s := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlo) hs
    _ ≤ (2 : ℝ) ^ s * 2 * extremalNumber N H := hrate
    _ ≤ ((2 : ℝ) ^ s * 2) * ((2 * (B : ℝ) ^ 2) * extremalNumber n H) :=
      mul_le_mul_of_nonneg_left (extremal_le_of_nearby H hn hlo hhi) (by positivity)
    _ = _ := by ring

end E571.Poly
