import Submission.Radix

/-! The radix and modulus parameters for the modular curvature construction. -/

namespace Erdos138Construction

set_option autoImplicit false

open Filter
open scoped Topology

private def stage (a m t : ℕ) : Data := ⟨64 * m * t, m, 2 ^ (4 * t), 2 ^ (a * t)⟩

private def modulus {s : ℕ} (t : ℕ) (j : Fin s) : ℕ :=
  1 + (j.val + 1) * (s.factorial * 2 ^ t)

private def modulusScale (s : ℕ) : ℕ := s * s.factorial + 1

private theorem le_modulus {s : ℕ} (t : ℕ) (j : Fin s) : 2 ^ t ≤ modulus t j := by
  unfold modulus
  have hj : 1 ≤ j.val + 1 := Nat.le_add_left 1 _
  have hf : 1 ≤ s.factorial := Nat.factorial_pos s
  calc
    2 ^ t = (1 * 1) * 2 ^ t := by simp
    _ ≤ ((j.val + 1) * s.factorial) * 2 ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul hj hf)
    _ ≤ 1 + (j.val + 1) * (s.factorial * 2 ^ t) := by
      rw [Nat.mul_assoc]
      exact Nat.le_add_left _ _

private theorem modulus_le {s : ℕ} (t : ℕ) (j : Fin s) :
    modulus t j ≤ modulusScale s * 2 ^ t := by
  unfold modulus
  calc
    _ ≤ 1 + s * (s.factorial * 2 ^ t) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ j.isLt) 1
    _ ≤ 2 ^ t + s * (s.factorial * 2 ^ t) :=
      Nat.add_le_add_right (Nat.one_le_pow _ _ (by decide)) _
    _ = _ := by simp [modulusScale, add_mul, mul_assoc, add_comm]

private theorem coprime_moduli (s t : ℕ) :
    Pairwise (fun i j : Fin s => Nat.Coprime (modulus t i) (modulus t j)) := by
  suffices h : ∀ i j : Fin s, i < j → Nat.Coprime (modulus t i) (modulus t j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · exact (h j i hgt).symm
  intro i j hij
  apply Nat.coprime_of_dvd
  intro q hq hqi hqj
  let T := s.factorial * 2 ^ t
  change q ∣ 1 + (i.val + 1) * T at hqi
  change q ∣ 1 + (j.val + 1) * T at hqj
  -- A common prime divides the difference, whose coefficient divides s!.
  have hd : q ∣ (j.val - i.val) * T := by
    simpa only [Nat.add_sub_add_left, ← Nat.sub_mul, Nat.add_sub_add_right] using
      Nat.dvd_sub hqj hqi
  have hf : j.val - i.val ∣ s.factorial :=
    Nat.dvd_factorial (Nat.sub_pos_of_lt (Fin.val_fin_lt.mpr hij))
      ((Nat.sub_le _ _).trans j.isLt.le)
  have hqT : q ∣ T := (hq.dvd_mul.mp hd).elim
    (fun h => dvd_trans (dvd_trans h hf) (dvd_mul_right s.factorial (2 ^ t))) id
  exact hq.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqT _)).mpr hqi)

private theorem le_prod_moduli (s t : ℕ) :
    2 ^ (s * t) ≤ ∏ j : Fin s, modulus t j := by
  calc
    2 ^ (s * t) = ∏ _j : Fin s, (2 : ℕ) ^ t := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm s t]
    _ ≤ _ := Finset.prod_le_prod' fun j _ => le_modulus t j

/-- A fixed polynomial majorant is eventually smaller than the geometric factor. -/
private theorem eventually_const_mul_pow_lt_two_pow (C d : ℕ) :
    ∀ᶠ t : ℕ in atTop, C * t ^ d < 2 ^ t := by
  have hlim : Tendsto (fun t : ℕ => (C : ℝ) * ((t : ℝ) ^ d / (2 : ℝ) ^ t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul (C : ℝ)
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with t ht
  have h : (C : ℝ) * (t : ℝ) ^ d / (2 : ℝ) ^ t < 1 := by
    simpa only [mul_div_assoc] using ht
  exact_mod_cast (by
    simpa only [one_mul] using (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ t)).mp h :
      (C : ℝ) * (t : ℝ) ^ d < (2 : ℝ) ^ t)

private def countDegree (m s : ℕ) : ℕ := 1 + 50 * m + 100 * (m + 1) * s

private theorem bound_le {s : ℕ} (p : Data) (Q : Fin s → ℕ) (W : ℕ)
    (hW : ∀ j, p.M * Q j + 1 ≤ W) :
    p.Bound Q ≤ (p.k + 1) ^ (countDegree p.m s) * p.M ^ p.m * W ^ (10 * s) := by
  have hp : (∏ j, p.ObsBound (Q j)) ≤ (p.k + 1) ^ (100 * (p.m + 1) * s) * W ^ (10 * s) :=
    calc
      _ ≤ ∏ _j : Fin s, (p.k + 1) ^ (100 * (p.m + 1)) * W ^ 10 :=
        Finset.prod_le_prod' fun j _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hW j) _)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul]
  calc
    p.Bound Q ≤ ((p.k + 1) * p.M ^ p.m * (p.k + 1) ^ (50 * p.m)) *
        ((p.k + 1) ^ (100 * (p.m + 1) * s) * W ^ (10 * s)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))) hp
    _ = _ := by
      simp only [countDegree, pow_add, pow_one]
      ac_rfl

private theorem eventually_stage_valid (a s m : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hs : 2 * a + 1 ≤ s) (hbudget : 1 + 4 * m + 50 * s ≤ 8 * m) :
    ∀ᶠ t : ℕ in atTop, (stage a m t).Valid (modulus (s := s) t) := by
  let C := modulusScale s
  let d := countDegree m s
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_const_mul_pow_lt_two_pow (2 * (64 * m)) 1,
    eventually_const_mul_pow_lt_two_pow (2 * m * (64 * m) ^ 3 * C ^ 2) 3,
    eventually_const_mul_pow_lt_two_pow (m * (64 * m) ^ 3) 3,
    eventually_const_mul_pow_lt_two_pow ((64 * m + 1) ^ d * (C + 1) ^ (10 * s)) d]
    with t ht hM hsmall hprod hcount
  let p := stage a m t
  change p.Valid (modulus (s := s) t)
  have hpow {x y : ℕ} (hxy : x ≤ y) : (2 : ℕ) ^ x ≤ 2 ^ y :=
    Nat.pow_le_pow_right (by decide) hxy
  have htwo {x : ℕ} (hx : 1 ≤ x) : 2 ≤ (2 : ℕ) ^ x := by
    simpa only [pow_one] using hpow hx
  refine ⟨?_, ?_, hm, ?_, htwo (Nat.mul_le_mul ha ht),
    fun j => (htwo ht).trans (le_modulus t j), coprime_moduli s t, ?_, ?_, ?_⟩
  · have hmt : 1 ≤ m * t := Nat.mul_le_mul hm ht
    change 32 ≤ 64 * m * t
    rw [Nat.mul_assoc]
    omega
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 8 ∣ (64 : ℕ)) m) t
  · change 2 * (64 * m * t) < 2 ^ (4 * t)
    have h : 2 * (64 * m * t) < 2 ^ t := by simpa only [pow_one, mul_assoc] using hM
    exact h.trans_le (hpow (by omega))
  · intro j
    change 2 * m * (64 * m * t) ^ 3 * (modulus t j) ^ 2 < 2 ^ (4 * t)
    calc
      _ ≤ 2 * m * (64 * m * t) ^ 3 * (C * 2 ^ t) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (modulus_le t j) _)
      _ = (2 * m * (64 * m) ^ 3 * C ^ 2 * t ^ 3) * 2 ^ (t * 2) := by
        rw [mul_pow (64 * m) t 3, mul_pow C (2 ^ t) 2, ← pow_mul]
        ring
      _ < 2 ^ t * 2 ^ (t * 2) := Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
      _ ≤ 2 ^ (4 * t) := by rw [← pow_add]; exact hpow (by omega)
  · change m * (64 * m * t) ^ 3 * (2 ^ (a * t)) ^ 2 < ∏ j : Fin s, modulus t j
    calc
      _ = (m * (64 * m) ^ 3 * t ^ 3) * 2 ^ (a * t * 2) := by
        rw [mul_pow (64 * m) t 3, ← pow_mul]
        ring
      _ < 2 ^ t * 2 ^ (a * t * 2) := Nat.mul_lt_mul_of_pos_right hprod (by positivity)
      _ = 2 ^ ((2 * a + 1) * t) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (s * t) := hpow (Nat.mul_le_mul_right t hs)
      _ ≤ _ := le_prod_moduli s t
  · have hK : p.k + 1 ≤ (64 * m + 1) * t := by
      change 64 * m * t + 1 ≤ (64 * m + 1) * t
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left ht _
    -- The polynomial factors and the fixed modulus constants cost at most 2^t.
    have hpoly : (p.k + 1) ^ d * (C + 1) ^ (10 * s) ≤ 2 ^ t := by
      calc
        _ ≤ ((64 * m + 1) * t) ^ d * (C + 1) ^ (10 * s) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK d)
        _ = ((64 * m + 1) ^ d * (C + 1) ^ (10 * s)) * t ^ d := by rw [mul_pow]; ring
        _ ≤ _ := hcount.le
    have hW (j : Fin s) : p.M * modulus t j + 1 ≤ (C + 1) * 2 ^ (5 * t) := by
      calc
        _ ≤ 2 ^ (4 * t) * (C * 2 ^ t) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (modulus_le t j)) 1
        _ = C * 2 ^ (5 * t) + 1 := by
          rw [mul_left_comm (2 ^ (4 * t)), ← pow_add, show 4 * t + t = 5 * t by omega]
        _ ≤ _ := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
    calc
      p.Bound (modulus t) ≤ (p.k + 1) ^ d * p.M ^ p.m * ((C + 1) * 2 ^ (5 * t)) ^ (10 * s) :=
        bound_le p _ _ hW
      _ = ((p.k + 1) ^ d * (C + 1) ^ (10 * s)) * (2 ^ (4 * t * m) * 2 ^ (5 * t * (10 * s))) := by
        change (p.k + 1) ^ d * (2 ^ (4 * t)) ^ m * ((C + 1) * 2 ^ (5 * t)) ^ (10 * s) = _
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring
      _ ≤ 2 ^ t * (2 ^ (4 * t * m) * 2 ^ (5 * t * (10 * s))) := Nat.mul_le_mul_right _ hpoly
      _ = 2 ^ ((1 + 4 * m + 50 * s) * t) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (8 * m * t) := hpow (Nat.mul_le_mul_right t hbudget)
      _ = 2 ^ (p.k / 8) := by
        congr 1
        change 8 * m * t = 64 * m * t / 8
        rw [Nat.mul_assoc 8, Nat.mul_assoc 64]
        omega

/-- For every fixed exponential base, the valid stages cover all sufficiently large lengths. -/
theorem eventual_parameters (b : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (p : Data) (s : ℕ) (Q : Fin s → ℕ),
      p.Valid Q ∧ p.k ≤ k ∧ b ^ k ≤ p.N := by
  let a := 128 * (b + 1)
  let s := 2 * a + 1
  let m := 1000 * (s + 1)
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hbudget : 1 + 4 * m + 50 * s ≤ 8 * m := by dsimp [m]; omega
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_stage_valid a s m ha hm le_rfl hbudget)
  refine eventually_atTop.mpr ⟨max T 1 * (64 * m), ?_⟩
  intro k hk
  -- Round down to a stage length. For t ≥ 1 the next stage is at most twice as long.
  let t := k / (64 * m)
  have hd : 0 < 64 * m := Nat.mul_pos (by decide) hm
  have ht : max T 1 ≤ t := (Nat.le_div_iff_mul_le hd).mpr hk
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  refine ⟨stage a m t, s, modulus t, hT t ((le_max_left _ _).trans ht), Nat.mul_div_le _ _, ?_⟩
  have hkt : k < (t + 1) * (64 * m) := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self t)
  have hk128 : k ≤ 128 * m * t := by
    calc
      k ≤ (t + 1) * (64 * m) := hkt.le
      _ ≤ (t + t) * (64 * m) := Nat.mul_le_mul_right _ (Nat.add_le_add_left ht1 t)
      _ = _ := by ring
  calc
    b ^ k ≤ (2 ^ (b + 1)) ^ k := Nat.pow_le_pow_left
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))) _
    _ = 2 ^ ((b + 1) * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ((a + 4) * m * t) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        (b + 1) * k ≤ (b + 1) * (128 * m * t) := Nat.mul_le_mul_left _ hk128
        _ = a * m * t := by dsimp [a]; ring
        _ ≤ (a + 4) * m * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    _ = (stage a m t).N := by
      change 2 ^ ((a + 4) * m * t) = ((2 : ℕ) ^ (4 * t) * 2 ^ (a * t)) ^ m
      rw [← pow_add, ← pow_mul]
      congr 1
      ring

end Erdos138Construction
