import Mathlib

/-!
# Removing the rational torsion of a small reciprocal cube

All circle congruences are expressed using real lifts and integer witnesses.
The eight offsets need not be distinct. The distinguished vertex is `0 : Fin 8`.
-/

namespace Erdos773.RecipStrip

open Finset

/-- Distance at most `e` from an integer. -/
def NearInt (z e : ℝ) : Prop := ∃ k : ℤ, |z - k| ≤ e

/-- The integer multiplier that depends only on the seven other offsets. -/
def offsetProd (s : Fin 8 → ℕ) : ℕ := ∏ i ∈ univ.erase (0 : Fin 8), s i ^ 2

/-- The final multiplier, independent of the basepoint `n`. -/
def stripDen (d0 : ℕ) (s : Fin 8 → ℕ) : ℕ := d0 * offsetProd s

/-- Squared denominator at vertex `i`. -/
def vertexSq (n : ℕ) (s : Fin 8 → ℕ) (i : Fin 8) : ℕ := (n + s i) ^ 2

/-- The signed rational part of the cube, before removing its denominators. -/
def ratSum (q : Fin 8 → ℕ) (σ k : Fin 8 → ℤ) : ℚ := ∑ i, ((σ i * k i : ℤ) : ℚ) / q i

theorem offsetProd_pos {s : Fin 8 → ℕ} (hs : ∀ i, i ≠ 0 → 0 < s i) :
    0 < offsetProd s := prod_pos fun i hi => pow_pos (hs i (mem_erase.mp hi).1) _

theorem offsetProd_le {s : Fin 8 → ℕ} {B : ℕ} (hb : ∀ i, i ≠ 0 → s i ≤ B) :
    offsetProd s ≤ B ^ 14 := by
  simpa [offsetProd, card_erase_of_mem, ← pow_mul] using
    prod_le_pow_card (univ.erase (0 : Fin 8)) (fun i => s i ^ 2) (B ^ 2)
      (fun i hi => Nat.pow_le_pow_left (hb i (mem_erase.mp hi).1) 2)

/-- First take the products *without* the squares: the products are congruent
modulo `n`, so have the same gcd with `n`. Only then square this gcd. We do not
assert the squared products are congruent modulo `n²`. -/
theorem gcd_shifted_sq_prod_dvd {ι : Type*} (t : Finset ι) (s : ι → ℕ) (n : ℕ) :
    Nat.gcd (n ^ 2) (∏ j ∈ t, (n + s j) ^ 2) ∣ ∏ j ∈ t, s j ^ 2 := by
  have hm : (∏ j ∈ t, (n + s j)) ≡ (∏ j ∈ t, s j) [MOD n] :=
    Nat.ModEq.prod (fun j _ => by simp [Nat.ModEq])
  rw [prod_pow, prod_pow, Nat.pow_gcd_pow, Nat.gcd_comm, hm.gcd_eq]
  exact pow_dvd_pow_of_dvd (Nat.gcd_dvd_left ..) _

/-- The actual product of denominators clears a sum on any subset. -/
private theorem clear_rat_sum {ι : Type*} (t : Finset ι) (q : ι → ℕ) (a : ι → ℤ)
    (hq : ∀ i ∈ t, 0 < q i) :
    ∃ b : ℤ, ((∏ i ∈ t, q i : ℕ) : ℚ) * (∑ i ∈ t, (a i : ℚ) / q i) = b := by
  classical
  refine ⟨∑ i ∈ t, a i * ((∏ j ∈ t.erase i, q j : ℕ) : ℤ), ?_⟩
  rw [mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [← prod_erase_mul t q hi, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  have hne : (q i : ℚ) ≠ 0 := by exact_mod_cast (hq i hi).ne'
  field_simp

private theorem den_dvd_of_mul_nat_eq_int {r : ℚ} {p : ℕ} {b : ℤ}
    (h : r * (p : ℚ) = b) : r.den ∣ p := by
  by_cases hp : p = 0
  · simp [hp]
  have he : r = Rat.divInt b (p : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by exact_mod_cast hp)]
    exact h
  rw [he]
  exact_mod_cast Rat.den_dvd b (p : ℤ)

/-- Isolating the distinguished summand in an *integral* signed rational sum:
the reduced denominator of `k 0 / q 0` divides both `q 0` and the product of the
other seven denominators. Only the sign at `0` needs to be a unit here. -/
theorem head_den_dvd_gcd {q : Fin 8 → ℕ} {σ k : Fin 8 → ℤ} (hq : ∀ i, 0 < q i)
    (hσ : |σ 0| = 1) {m : ℤ} (ht : ratSum q σ k = m) :
    ((k 0 : ℚ) / q 0).den ∣ Nat.gcd (q 0) (∏ i ∈ univ.erase (0 : Fin 8), q i) := by
  let t := univ.erase (0 : Fin 8)
  let p := ∏ i ∈ t, q i
  let f := fun i => ((σ i * k i : ℤ) : ℚ) / q i
  obtain ⟨b, hb⟩ := clear_rat_sum t q (fun i => σ i * k i) (fun i _ => hq i)
  have hsplit : f 0 + (∑ i ∈ t, f i) = (m : ℚ) := (add_sum_erase univ f (mem_univ 0)).trans ht
  have hcleared : f 0 * (p : ℚ) = ((m * (p : ℤ) - b : ℤ) : ℚ) := by
    change (p : ℚ) * (∑ i ∈ t, f i) = b at hb
    push_cast
    linear_combination (p : ℚ) * hsplit - hb
  have hd := den_dvd_of_mul_nat_eq_int hcleared
  apply Nat.dvd_gcd
  · apply den_dvd_of_mul_nat_eq_int (b := k 0)
    exact div_mul_cancel₀ _ (by exact_mod_cast (hq 0).ne')
  · rcases (abs_eq zero_le_one).mp hσ with h | h <;> simpa [f, h, neg_div] using hd

/-- The denominator-cancellation conclusion in terms of the offsets themselves. -/
theorem head_den_dvd_offsetProd {n : ℕ} {s : Fin 8 → ℕ} {σ k : Fin 8 → ℤ}
    (hn : 0 < n) (h0 : s 0 = 0) (hσ : |σ 0| = 1) {m : ℤ}
    (ht : ratSum (vertexSq n s) σ k = m) : ((k 0 : ℚ) / (n : ℚ) ^ 2).den ∣ offsetProd s := by
  have h := head_den_dvd_gcd (q := vertexSq n s)
    (fun i => pow_pos (Nat.add_pos_left hn (s i)) 2) hσ ht
  simp only [vertexSq, h0, add_zero, Nat.cast_pow] at h
  exact h.trans (gcd_shifted_sq_prod_dvd (univ.erase (0 : Fin 8)) s n)

private theorem mul_rat_integral {r : ℚ} {c : ℕ} (hc : r.den ∣ c) :
    ∃ z : ℤ, (c : ℚ) * r = z := by
  obtain ⟨l, rfl⟩ := hc
  refine ⟨r.num * (l : ℤ), ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num r]
  ring

/-! ## Quantitative estimates and the discrete gap -/

theorem NearInt.nonneg {x ε : ℝ} (h : NearInt x ε) : 0 ≤ ε := by
  obtain ⟨j, hj⟩ := h
  exact (abs_nonneg _).trans hj

/-- If the error times the actual product of the denominators is less than one,
the signed rational sum is exactly an integer. -/
theorem integral_ratSum_of_near {q : Fin 8 → ℕ} {σ k : Fin 8 → ℤ} {e : ℝ}
    (hq : ∀ i, 0 < q i) (hr : NearInt (ratSum q σ k : ℝ) e)
    (hgap : ((∏ i, q i : ℕ) : ℝ) * e < 1) : ∃ m : ℤ, ratSum q σ k = m := by
  let D := ∏ i, q i
  obtain ⟨a, ha⟩ := clear_rat_sum univ q (fun i => σ i * k i) (fun i _ => hq i)
  change (D : ℚ) * ratSum q σ k = a at ha
  obtain ⟨m, hm⟩ := hr
  have har : (D : ℝ) * (ratSum q σ k : ℝ) = a := by exact_mod_cast ha
  have hlt : |(a : ℝ) - (D : ℝ) * m| < 1 := by
    rw [← har, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
    exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg D)).trans_lt hgap
  have hi : |a - (D : ℤ) * m| < 1 := by exact_mod_cast hlt
  have he := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hi)
  have hD : 0 < D := prod_pos fun i _ => hq i
  exact ⟨m, mul_left_cancel₀ (by exact_mod_cast hD.ne') (ha.trans (by exact_mod_cast he))⟩

private theorem vertexSq_ge {M n : ℕ} (hn : M ≤ n) (s : Fin 8 → ℕ) (i : Fin 8) :
    M ^ 2 ≤ vertexSq n s i := Nat.pow_le_pow_left (hn.trans (Nat.le_add_right ..)) 2

/-- Choose one integer numerator per vertex. This is a bound in `ℝ` itself:
the vertex's original integer witness has already been absorbed in `k i`. -/
theorem vertex_decomposition {M n d0 : ℕ} {s : Fin 8 → ℕ} {U : Fin 8 → ℝ}
    {C ε : ℝ} (zC : ℤ) (hM : 0 < M) (hn : M ≤ n)
    (hvertex : ∀ i, NearInt (((n + s i : ℕ) : ℝ)^2 * U i - C) ε) :
    ∃ k : Fin 8 → ℤ, ∀ i, |(d0 : ℝ) * U i - (((d0 : ℝ) * C - zC) + k i) / vertexSq n s i| ≤
      (d0 : ℝ) * ε / (M : ℝ)^2 := by
  choose j hj using hvertex
  let k := fun i => (d0 : ℤ) * j i + zC
  refine ⟨k, fun i => ?_⟩
  have hM2 : 0 < (M : ℝ)^2 := by exact_mod_cast pow_pos hM 2
  have hlo : (M : ℝ)^2 ≤ (vertexSq n s i : ℝ) := by exact_mod_cast vertexSq_ge hn s i
  have hq := hM2.trans_le hlo
  have he : (d0 : ℝ) * U i - (((d0 : ℝ) * C - zC) + k i) / vertexSq n s i =
      (d0 : ℝ) * (((n + s i : ℕ) : ℝ)^2 * U i - C - j i) / vertexSq n s i := by
    apply (eq_div_iff hq.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hq.ne']
    simp only [k, Int.cast_add, Int.cast_mul, Int.cast_natCast, vertexSq, Nat.cast_pow]
    ring
  rw [he, abs_div, abs_mul, abs_of_pos hq, abs_of_nonneg (Nat.cast_nonneg d0)]
  exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hj i)))
    (mul_le_mul_of_nonneg_left (hj i) (Nat.cast_nonneg _)) hM2 hlo

/-- The signed rational sum is close to the integer from the scaled cube
congruence. `EC` and `Ev` may be different. -/
theorem ratSum_near {M d0 : ℕ} {q : Fin 8 → ℕ} {σ k : Fin 8 → ℤ} {U : Fin 8 → ℝ}
    {η v ε EC Ev : ℝ} {zv : ℤ} (hM : 0 < M) (hq : ∀ i, M^2 ≤ q i) (hσ : ∀ i, |σ i| = 1)
    (hdecomp : ∀ i, |(d0 : ℝ) * U i - (η + k i) / q i| ≤ (d0 : ℝ) * ε / (M : ℝ)^2)
    (hcube : NearInt ((∑ i, (σ i : ℝ) * U i) - v) 0)
    (hη : |η| ≤ EC) (hv : |(d0 : ℝ) * v - zv| ≤ Ev) :
    NearInt (ratSum q σ k : ℝ) (Ev + 8 * (EC + (d0 : ℝ) * ε) / (M : ℝ)^2) := by
  have hM2 : 0 < (M : ℝ)^2 := by exact_mod_cast pow_pos hM 2
  have hterm (i : Fin 8) : |((σ i * k i : ℤ) : ℝ) / q i - d0 * ((σ i : ℝ) * U i)| ≤
      (EC + (d0 : ℝ) * ε) / (M : ℝ)^2 := by
    rw [Int.cast_mul, show (σ i : ℝ) * k i / q i - d0 * ((σ i : ℝ) * U i) =
      (σ i : ℝ) * ((k i : ℝ) / q i - d0 * U i) by ring,
      abs_mul, ← Int.cast_abs, hσ, Int.cast_one, one_mul, abs_sub_comm]
    have hlo : (M : ℝ)^2 ≤ (q i : ℝ) := by exact_mod_cast hq i
    calc
      _ ≤ |(d0 : ℝ) * U i - (η + k i) / q i| + |(η + k i) / q i - (k i : ℝ) / q i| :=
        abs_sub_le ..
      _ = |(d0 : ℝ) * U i - (η + k i) / q i| + |η| / q i := by
        rw [add_div, add_sub_cancel_right, abs_div, abs_of_pos (hM2.trans_le hlo)]
      _ ≤ (d0 : ℝ) * ε / (M : ℝ)^2 + EC / (M : ℝ)^2 :=
        add_le_add (hdecomp i) (div_le_div₀ ((abs_nonneg _).trans hη) hη hM2 hlo)
      _ = _ := by ring
  have hsum : |(ratSum q σ k : ℝ) - d0 * (∑ i, (σ i : ℝ) * U i)| ≤
      8 * ((EC + (d0 : ℝ) * ε) / (M : ℝ)^2) := by
    simp only [ratSum, Rat.cast_sum, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, mul_sum,
      ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := univ) (fun i _ => hterm i)
  obtain ⟨w, hw⟩ := hcube
  have hw' := abs_eq_zero.mp (le_antisymm hw (abs_nonneg _))
  have he : (∑ i, (σ i : ℝ) * U i) = v + w := by linarith only [hw']
  let b := zv + (d0 : ℤ) * w
  have hc : |(d0 : ℝ) * (∑ i, (σ i : ℝ) * U i) - b| ≤ Ev := by
    rw [he, show (b : ℝ) = (zv : ℝ) + d0 * (w : ℝ) by simp [b]]
    convert hv using 2; ring
  refine ⟨b, (abs_sub_le _ _ _).trans ((add_le_add hsum hc).trans_eq ?_)⟩
  ring

/-- Both the real decomposition and the *exact* integral signed rational sum,
with no unwrapping assumption at any vertex. -/
theorem strip_certificate {M n d0 : ℕ} {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {U : Fin 8 → ℝ}
    {C v ε EC Ev : ℝ} {zC zv : ℤ} (hM : 0 < M) (hn : M ≤ n)
    (hupper : ∀ i, n + s i ≤ 3*M) (hσ : ∀ i, |σ i| = 1)
    (hvertex : ∀ i, NearInt (((n + s i : ℕ) : ℝ)^2 * U i - C) ε)
    (hcube : NearInt ((∑ i, (σ i : ℝ) * U i) - v) 0)
    (hC : |(d0 : ℝ) * C - zC| ≤ EC) (hv : |(d0 : ℝ) * v - zv| ≤ Ev)
    (hsmall : (3 * (M : ℝ))^16 * (Ev + 8 * (EC + (d0 : ℝ) * ε) / (M : ℝ)^2) < 1) :
    ∃ k : Fin 8 → ℤ, (∀ i, |(d0 : ℝ) * U i - (((d0 : ℝ) * C - zC) + k i) / vertexSq n s i| ≤
      (d0 : ℝ) * ε / (M : ℝ)^2) ∧ ∃ m : ℤ, ratSum (vertexSq n s) σ k = m := by
  obtain ⟨k, hk⟩ := vertex_decomposition (d0 := d0) zC hM hn hvertex
  refine ⟨k, hk, integral_ratSum_of_near (fun i => (pow_pos hM 2).trans_le (vertexSq_ge hn s i))
    (ratSum_near hM (vertexSq_ge hn s) hσ hk hcube hC hv) ?_⟩
  have hd : (∏ i, vertexSq n s i) ≤ (3*M)^16 := by
    simpa [← pow_mul] using prod_le_pow_card univ (vertexSq n s) ((3*M)^2)
      (fun i _ => Nat.pow_le_pow_left (hupper i) 2)
  have hE := (abs_nonneg _).trans hC
  have hV := (abs_nonneg _).trans hv
  have hε := (hvertex 0).nonneg
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)).trans_lt hsmall

/-- An offset multiplier that clears `k/n²` leaves only the scaled vertex error. -/
theorem strip_vertex {a d0 n M : ℕ} {k : ℤ} {u η ε : ℝ}
    (hden : ((k : ℚ) / (n : ℚ)^2).den ∣ a)
    (hu : |(d0 : ℝ) * u - (η + k) / (n : ℝ)^2| ≤ (d0 : ℝ) * ε / (M : ℝ)^2) :
    NearInt (((d0*a : ℕ) : ℝ) * u - (a : ℝ) * η / (n : ℝ)^2)
      (((d0*a : ℕ) : ℝ) * ε / (M : ℝ)^2) := by
  obtain ⟨b, hb⟩ := mul_rat_integral hden
  have he : (a : ℝ) * ((k : ℝ) / (n : ℝ)^2) = b := by exact_mod_cast hb
  refine ⟨b, ?_⟩
  rw [← he, Nat.cast_mul, show (d0 : ℝ) * a * u - (a : ℝ) * η / (n : ℝ)^2 -
    a * ((k : ℝ) / (n : ℝ)^2) = a * ((d0 : ℝ) * u - (η + k) / (n : ℝ)^2) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg a)).trans_eq (by ring)

/-- The same polynomial scale separation also bounds `|η'|` strictly by one,
even if the two supplied residual bounds are different. -/
theorem scaled_residual_lt_one {M n d0 : ℕ} {s : Fin 8 → ℕ} {η ε EC Ev : ℝ}
    (hM : 0 < M) (hupper : ∀ i, n + s i ≤ 3*M) (hη : |η| ≤ EC) (hV : 0 ≤ Ev) (hε : 0 ≤ ε)
    (hsmall : (3 * (M : ℝ))^16 * (Ev + 8 * (EC + (d0 : ℝ) * ε) / (M : ℝ)^2) < 1) :
    |(offsetProd s : ℝ) * η| < 1 := by
  have ha : offsetProd s ≤ (3*M)^14 :=
    offsetProd_le (fun i _ => (Nat.le_add_left ..).trans (hupper i))
  have hE := (abs_nonneg _).trans hη
  have hc : EC ≤ 72 * (EC + (d0 : ℝ) * ε) := by
    linarith only [hE, mul_nonneg (Nat.cast_nonneg (α := ℝ) d0) hε]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have he : (3 * (M : ℝ))^16 * (8 * (EC + (d0 : ℝ) * ε) / (M : ℝ)^2) =
      (3 * (M : ℝ))^14 * (72 * (EC + (d0 : ℝ) * ε)) := by field_simp; ring
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply lt_of_le_of_lt _ hsmall
  rw [mul_add, he]
  apply le_add_of_nonneg_of_le (by positivity)
  exact mul_le_mul (by exact_mod_cast ha) (hη.trans hc) (abs_nonneg _) (by positivity)

/-- Small-cube stripping with separate residual bounds for `C` and `v`.
The multiplier and the new real numerator depend on `d0,s,C,zC`, **not** on `n`,
the cube congruence witness, or the vertex integer witnesses. -/
theorem reciprocal_strip_separate {M n d0 B : ℕ} {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {U : Fin 8 → ℝ}
    {C v ε EC Ev : ℝ} {zC zv : ℤ} (hM : 0 < M) (hn : M ≤ n) (hd0 : 1 ≤ d0)
    (h0 : s 0 = 0) (hs : ∀ i, i ≠ 0 → 0 < s i) (hb : ∀ i, i ≠ 0 → s i ≤ B)
    (hupper : ∀ i, n + s i ≤ 3*M) (hσ : ∀ i, |σ i| = 1)
    (hvertex : ∀ i, NearInt (((n + s i : ℕ) : ℝ)^2 * U i - C) ε)
    (hcube : NearInt ((∑ i, (σ i : ℝ) * U i) - v) 0)
    (hC : |(d0 : ℝ) * C - zC| ≤ EC) (hv : |(d0 : ℝ) * v - zv| ≤ Ev)
    (hsmall : (3 * (M : ℝ))^16 * (Ev + 8 * (EC + (d0 : ℝ) * ε) / (M : ℝ)^2) < 1) :
    1 ≤ stripDen d0 s ∧ stripDen d0 s ≤ d0 * B^14 ∧
    |(offsetProd s : ℝ) * ((d0 : ℝ) * C - zC)| < 1 ∧
    NearInt ((stripDen d0 s : ℝ) * U 0 - (offsetProd s : ℝ) * ((d0 : ℝ) * C - zC) / (n : ℝ)^2)
      ((stripDen d0 s : ℝ) * ε / (M : ℝ)^2) := by
  obtain ⟨k, hk, m, hm⟩ := strip_certificate hM hn hupper hσ hvertex hcube hC hv hsmall
  refine ⟨Nat.mul_pos hd0 (offsetProd_pos hs), Nat.mul_le_mul_left _ (offsetProd_le hb),
    scaled_residual_lt_one hM hupper hC ((abs_nonneg _).trans hv) (hvertex 0).nonneg hsmall, ?_⟩
  apply strip_vertex (head_den_dvd_offsetProd (hM.trans_le hn) h0 (hσ 0) hm)
  simpa only [vertexSq, h0, add_zero, Nat.cast_pow] using hk 0

/-- Main common-error interface. `d = stripDen d0 s = d0 * offsetProd s`,
`η' = offsetProd s * (d0*C - zC)`. No further power of `M` is lost in the error. -/
theorem reciprocal_strip {M n d0 B : ℕ} {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {U : Fin 8 → ℝ}
    {C v ε E : ℝ} {zC zv : ℤ} (hM : 0 < M) (hn : M ≤ n) (hd0 : 1 ≤ d0)
    (h0 : s 0 = 0) (hs : ∀ i, i ≠ 0 → 0 < s i) (hb : ∀ i, i ≠ 0 → s i ≤ B)
    (hupper : ∀ i, n + s i ≤ 3*M) (hσ : ∀ i, |σ i| = 1)
    (hvertex : ∀ i, NearInt (((n + s i : ℕ) : ℝ)^2 * U i - C) ε)
    (hcube : NearInt ((∑ i, (σ i : ℝ) * U i) - v) 0)
    (hC : |(d0 : ℝ) * C - zC| ≤ E) (hv : |(d0 : ℝ) * v - zv| ≤ E)
    (hsmall : (3 * (M : ℝ))^16 * (E + 8 * (E + (d0 : ℝ) * ε) / (M : ℝ)^2) < 1) :
    1 ≤ stripDen d0 s ∧ stripDen d0 s ≤ d0 * B^14 ∧
    |(offsetProd s : ℝ) * ((d0 : ℝ) * C - zC)| < 1 ∧
    NearInt ((stripDen d0 s : ℝ) * U 0 - (offsetProd s : ℝ) * ((d0 : ℝ) * C - zC) / (n : ℝ)^2)
      ((stripDen d0 s : ℝ) * ε / (M : ℝ)^2) :=
  reciprocal_strip_separate hM hn hd0 h0 hs hb hupper hσ hvertex hcube hC hv hsmall

end Erdos773.RecipStrip
