import FormalConjecturesUtil
import Submission.Tau

/-!
# An elementary fourth moment bound for complete Kloosterman sums

We sum over both frequencies, and count the collisions of the pair sums on the graph
of inversion. Unit scaling then bounds an individual sum in terms of that moment.
-/

namespace E821

open Finset

namespace Kloosterman

variable {n : ℕ} [NeZero n]

/-- Multiplication by `k` on the residue ring has at most `gcd n k` zeros. -/
private lemma card_annihilator (n k : ℕ) [NeZero n] :
    #{x : ZMod n | (k : ZMod n) * x = 0} ≤ n.gcd k := by
  refine le_trans ?_ (card_range (n.gcd k)).le
  refine card_le_card_of_surjOn (fun i ↦ ((n / n.gcd k * i : ℕ) : ZMod n)) ?_
  intro x hx
  have hd : n / n.gcd k ∣ x.val := by
    rw [← ZMod.addOrderOf_coe k (NeZero.ne n), addOrderOf_dvd_iff_nsmul_eq_zero,
      nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    exact (mem_filter.mp hx).2
  obtain ⟨i, hi⟩ := hd
  refine ⟨i, mem_range.mpr ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := n / n.gcd k)
    rw [← hi, Nat.div_mul_cancel (Nat.gcd_dvd_left n k)]
    exact x.val_lt
  · simp only [← hi, ZMod.natCast_zmod_val]

/-- Grouping by gcd gives one contribution at most `n` per divisor. -/
private lemma sum_gcd (n : ℕ) [NeZero n] :
    ∑ x : ZMod n, n.gcd x.val ≤ n * n.divisors.card := by
  calc
    _ = ∑ d ∈ n.divisors, ∑ x : ZMod n with n.gcd x.val = d, d :=
      (sum_fiberwise_of_maps_to' (g := fun x : ZMod n ↦ n.gcd x.val)
        (fun _ _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne n⟩)
        (fun d : ℕ ↦ d)).symm
    _ ≤ ∑ _d ∈ n.divisors, n := by
      refine sum_le_sum fun d hd ↦ ?_
      have hd' := Nat.dvd_of_mem_divisors hd
      have hc : #{x : ZMod n | n.gcd x.val = d} ≤ (n / d).totient := by
        rw [Nat.totient_div_of_dvd hd']
        exact card_le_card_of_injOn ZMod.val
          (fun x hx ↦ mem_filter.mpr ⟨mem_range.mpr x.val_lt, (mem_filter.mp hx).2⟩)
          (ZMod.val_injective n).injOn
      rw [sum_const, Nat.nsmul_eq_mul]
      exact (Nat.mul_le_mul_right d (hc.trans (Nat.totient_le _))).trans_eq
        (Nat.div_mul_cancel hd')
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]

private lemma totient_tau (n : ℕ) [NeZero n] :
    (n : ℝ) ≤ (n.totient : ℝ) * tau n := by
  rw [tau, ← Nat.cast_mul, Nat.cast_le]
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      refine sum_le_sum fun d hd ↦ ?_
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos n))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]

private noncomputable def kl (c : ZMod n × ZMod n) : ℂ :=
  ∑ x : (ZMod n)ˣ, ZMod.stdAddChar (c.1 * (x : ZMod n) + c.2 * (↑x⁻¹ : ZMod n))

private def scale (a b : ℕ) (u : (ZMod n)ˣ) : ZMod n × ZMod n :=
  (a * (u : ZMod n), b * (↑u⁻¹ : ZMod n))

private lemma kl_scale (a b : ℕ) (u : (ZMod n)ˣ) :
    kl (scale a b u) = kl (n := n) (a, b) := by
  unfold kl scale
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x ↦ ?_
  simp only [Equiv.coe_mulLeft, mul_inv, Units.val_mul, mul_assoc]

private lemma gcd_kills (a b : ℕ) (d : ZMod n)
    (ha : (a : ZMod n) * d = 0) (hb : (b : ZMod n) * d = 0) :
    (a.gcd b : ZMod n) * d = 0 := by
  have h (k : ℕ) : (k : ZMod n) * d = 0 ↔ n ∣ k * d.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h, ← Nat.gcd_mul_right]
  exact Nat.dvd_gcd ((h a).mp ha) ((h b).mp hb)

/-- In a nonempty fiber, subtract a fixed unit to inject into the annihilator of `gcd a b`. -/
private lemma card_scale (a b : ℕ) (c : ZMod n × ZMod n) :
    #{u : (ZMod n)ˣ | scale a b u = c} ≤ n.gcd (a.gcd b) := by
  rcases (univ.filter fun u : (ZMod n)ˣ ↦ scale a b u = c).eq_empty_or_nonempty with
    he | ⟨v, hv⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  refine le_trans ?_ (card_annihilator n (a.gcd b))
  refine card_le_card_of_injOn (fun u ↦ (u : ZMod n) - v) ?_ ?_
  · intro u hu
    have h : scale a b u = scale a b v :=
      (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    refine mem_filter.mpr ⟨mem_univ _, gcd_kills a b _ ?_ ?_⟩
    · rw [mul_sub, ha, sub_self]
    · rw [mul_sub, sub_eq_zero]
      calc
        (b : ZMod n) * ↑u = b * (↑v⁻¹ : ZMod n) * ↑v * ↑u := by
          rw [Units.inv_mul_cancel_right]
        _ = b * (↑u⁻¹ : ZMod n) * ↑u * ↑v := by rw [hb, mul_right_comm]
        _ = _ := by rw [Units.inv_mul_cancel_right]
  · exact fun _ _ _ _ h ↦ Units.ext (sub_left_inj.mp h)

private lemma orbit_bound (n : ℕ) [NeZero n] (a b : ℕ) :
    (n.totient : ℝ) * ‖kl (n := n) (a, b)‖ ^ 4 ≤
      (n.gcd (a.gcd b) : ℝ) * ∑ c : ZMod n × ZMod n, ‖kl c‖ ^ 4 := by
  calc
    _ = ∑ u : (ZMod n)ˣ, ‖kl (scale a b u)‖ ^ 4 := by
      simp only [kl_scale, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ = ∑ c : ZMod n × ZMod n, ∑ u : (ZMod n)ˣ with scale a b u = c, ‖kl c‖ ^ 4 :=
      (sum_fiberwise' univ (scale a b) (fun c : ZMod n × ZMod n ↦ ‖kl c‖ ^ 4)).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun c _ ↦ ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_scale a b c)) (by positivity)

private abbrev UPair (n : ℕ) := (ZMod n)ˣ × (ZMod n)ˣ

private def pairSum (p : UPair n) : ZMod n × ZMod n :=
  ((p.1 : ZMod n) + p.2, (↑p.1⁻¹ : ZMod n) + ↑p.2⁻¹)

private noncomputable def collisions (n : ℕ) [NeZero n] : Finset (UPair n × UPair n) :=
  univ.filter fun q ↦ pairSum q.1 = pairSum q.2

private noncomputable def zeroTriples (n : ℕ) [NeZero n] : Finset (ZMod n × ZMod n × ZMod n) :=
  univ.filter fun p ↦ p.1 * p.2.1 * p.2.2 = 0

/-- For each `s,u` there are at most `gcd(n,s) gcd(n,u)` choices of `v`. -/
private lemma card_zeroTriples (n : ℕ) [NeZero n] :
    (zeroTriples n).card ≤ (n * n.divisors.card) ^ 2 := by
  calc
    _ = ∑ s : ZMod n, ∑ u : ZMod n, #{v : ZMod n | s * u * v = 0} := by
      simp only [zeroTriples, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
    _ ≤ ∑ s : ZMod n, ∑ u : ZMod n, n.gcd s.val * n.gcd u.val := by
      refine sum_le_sum fun s _ ↦ sum_le_sum fun u _ ↦ ?_
      calc
        _ ≤ n.gcd (s.val * u.val) := by
          simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using
            card_annihilator n (s.val * u.val)
        _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))
          (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))) (gcd_mul_dvd_mul_gcd n s.val u.val)
    _ = (∑ s : ZMod n, n.gcd s.val) ^ 2 := by rw [sq, sum_mul_sum]
    _ ≤ _ := Nat.pow_le_pow_left (sum_gcd n) 2

omit [NeZero n] in
private lemma clear_inv_sum (x y : (ZMod n)ˣ) :
    (x : ZMod n) * ↑y * (↑x⁻¹ + ↑y⁻¹) = ↑x + ↑y := by
  rw [mul_add, Units.mul_inv_cancel_right, mul_comm (x : ZMod n) ↑y,
    Units.mul_inv_cancel_right, add_comm]

omit [NeZero n] in
private lemma product_zero (x y z t : (ZMod n)ˣ)
    (hs : (x : ZMod n) + ↑y = ↑z + ↑t)
    (hi : (↑x⁻¹ : ZMod n) + ↑y⁻¹ = ↑z⁻¹ + ↑t⁻¹) :
    ((x : ZMod n) + ↑y) * (↑z - ↑x) * (↑z - ↑y) = 0 := by
  have hp : ((z : ZMod n) - ↑x) * (↑z - ↑y) = ↑x * ↑y - ↑z * ↑t := by
    calc
      _ = (x : ZMod n) * ↑y - (z : ZMod n) * (((x : ZMod n) + ↑y) - ↑z) := by ring
      _ = _ := by rw [hs, add_sub_cancel_left]
  rw [mul_assoc, hp, mul_sub, sub_eq_zero]
  nth_rw 1 [hs]
  rw [← clear_inv_sum z t, ← clear_inv_sum x y, hi]
  ac_rfl

/-- Encode a collision by `(s,u,v) = (x+y,z-x,z-y)`. Oddness allows recovery of
`z` from `2z = s+u+v`, and hence of all four units. -/
private lemma card_collisions (ho : Odd n) :
    (collisions n).card ≤ (n * n.divisors.card) ^ 2 := by
  refine le_trans ?_ (card_zeroTriples n)
  refine card_le_card_of_injOn (fun q : UPair n × UPair n ↦
    ((pairSum q.1).1, (q.2.1 : ZMod n) - q.1.1, (q.2.1 : ZMod n) - q.1.2)) ?_ ?_
  · rintro ⟨⟨x, y⟩, z, t⟩ h
    have h' := Prod.ext_iff.mp (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, product_zero x y z t h'.1 h'.2⟩
  · rintro ⟨⟨x, y⟩, z, t⟩ h ⟨⟨x', y'⟩, z', t'⟩ h' he
    simp only [Prod.mk.injEq, pairSum] at he
    obtain ⟨hs, hu, hv⟩ := he
    have hz : z = z' := by
      apply Units.ext
      apply sub_eq_zero.mp
      apply (ZMod.add_self_eq_zero_iff_eq_zero ho).mp
      linear_combination hs + hu + hv
    subst z'
    have ht : (z : ZMod n) + ↑t = ↑z + ↑t' :=
      (congrArg Prod.fst (mem_filter.mp h).2).symm.trans
        (hs.trans (congrArg Prod.fst (mem_filter.mp h').2))
    exact Prod.ext (Prod.ext (Units.ext (sub_right_inj.mp hu)) (Units.ext (sub_right_inj.mp hv)))
      (Prod.ext rfl (Units.ext (add_left_cancel ht)))

private noncomputable def chi (c p : ZMod n × ZMod n) : ℂ :=
  ZMod.stdAddChar (c.1 * p.1 + c.2 * p.2)

private lemma kl_sq (c : ZMod n × ZMod n) :
    kl c ^ 2 = ∑ p : UPair n, chi c (pairSum p) := by
  rw [sq, kl, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [chi, pairSum, ← AddChar.map_add_eq_mul, mul_add]
  rw [add_add_add_comm]

private lemma kl_fourth_expansion (c : ZMod n × ZMod n) :
    ((‖kl c‖ ^ 4 : ℝ) : ℂ) =
      ∑ q : UPair n × UPair n, chi c (pairSum q.1 - pairSum q.2) := by
  have h (z : ℂ) : ((‖z‖ ^ 4 : ℝ) : ℂ) = z ^ 2 * (starRingEnd ℂ) (z ^ 2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
  rw [Fintype.sum_prod_type, h, kl_sq, map_sum, sum_mul_sum]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  simp only [chi, Prod.fst_sub, Prod.snd_sub, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

private lemma orthog (p q : ZMod n × ZMod n) :
    ∑ c : ZMod n × ZMod n, chi c (p - q) = if p = q then (n : ℂ) ^ 2 else 0 := by
  simp only [Fintype.sum_prod_type, chi, Prod.fst_sub, Prod.snd_sub, AddChar.map_add_eq_mul,
    ← sum_mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card,
    sub_eq_zero, Prod.ext_iff]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [h₁, h₂, sq]

/-- Orthogonality in both coordinates counts exactly the collisions of pair sums. -/
private lemma fourth_moment (n : ℕ) [NeZero n] :
    ∑ c : ZMod n × ZMod n, ‖kl c‖ ^ 4 = (n : ℝ) ^ 2 * (collisions n).card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [kl_fourth_expansion]
  rw [sum_comm]
  simp_rw [orthog]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, collisions]

private lemma kl_pow_bound (n : ℕ) [NeZero n] (ho : Odd n) (a b : ℕ) :
    ‖kl (n := n) (a, b)‖ ^ 4 ≤ (n : ℝ) ^ 3 * tau n ^ 3 * (n.gcd (a.gcd b) : ℝ) := by
  have hc : ((collisions n).card : ℝ) ≤ ((n : ℝ) * tau n) ^ 2 := by
    simpa only [Nat.cast_pow, Nat.cast_mul, tau] using
      (Nat.cast_le (α := ℝ)).mpr (card_collisions ho)
  have ht := tau_nonneg n
  have h := orbit_bound n a b
  rw [fourth_moment] at h
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n from Nat.cast_pos.mpr (NeZero.pos n))
  calc
    _ ≤ ((n.totient : ℝ) * tau n) * ‖kl (n := n) (a, b)‖ ^ 4 :=
      mul_le_mul_of_nonneg_right (totient_tau n) (by positivity)
    _ = tau n * ((n.totient : ℝ) * ‖kl (n := n) (a, b)‖ ^ 4) := by ring
    _ ≤ tau n * ((n.gcd (a.gcd b) : ℝ) * ((n : ℝ) ^ 2 * (collisions n).card)) :=
      mul_le_mul_of_nonneg_left h ht
    _ ≤ tau n * ((n.gcd (a.gcd b) : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) * tau n) ^ 2)) := by
      gcongr
    _ = _ := by ring

end Kloosterman

open Kloosterman in
/-- A fourth moment estimate for a complete Kloosterman sum at any odd modulus. -/
theorem kloost (n : ℕ) [NeZero n] (ho : Odd n) (a b : ℕ) :
    ‖∑ x : (ZMod n)ˣ, ZMod.stdAddChar
      ((a : ZMod n) * (x : ZMod n) + (b : ZMod n) * (↑x⁻¹ : ZMod n))‖ ≤
      4 * (n : ℝ) ^ ((3 : ℝ) / 4) * tau n * (n.gcd (a.gcd b) : ℝ) ^ ((1 : ℝ) / 4) := by
  have ht := tau_one_le (NeZero.pos n)
  have ht0 := tau_nonneg n
  refine le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity) ?_
  refine (kl_pow_bound n ho a b).trans ?_
  rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg (n.gcd (a.gcd b)))]
  norm_num
  gcongr
  · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · decide

end E821
