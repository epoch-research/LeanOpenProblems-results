import Submission.StrongInterfaces

/-! Choose the order cutoff once, independently of the graph and the requests.
The threshold is exactly `b^.98/4`. We use an integral hundredth-root scale
so the subsequent block counts and ledger estimates are polynomial inequalities. -/
namespace EG.CC
open Filter
open scoped Topology

/-- Exponential savings in block size beat any fixed polynomial test count. -/
private theorem block_cutoff : ∃ K : ℕ, ∀ n ≥ K, 6*n^300*2^n < 3^n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 300 (show 1 < (3/2 : ℝ) by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually_lt_const (show (0:ℝ) < 1/6 by norm_num))
  refine ⟨K,fun n hn => ?_⟩
  have p := hK n hn
  change (n : ℝ)^300 / (3/2)^n < 1/6 at p
  rw [div_pow] at p
  have p' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3^n / 2^n)).mp p
  have q : 6*(n:ℝ)^300 < 3^n / 2^n := by linarith only [p']
  exact_mod_cast (lt_div_iff₀ (by positivity : (0 : ℝ) < 2^n)).mp q

/-- Cardinal and real inequalities used by the deterministic constructions. -/
structure Scales (A b : ℕ) where
  t : ℝ
  L : ℕ
  m : ℕ
  d : ℕ
  order : 2 ≤ b
  positive : 0 < (b : ℝ) ^ (0.99 : ℝ)
  threshold : 0 ≤ t
  halfDegree : 2*t ≤ (b : ℝ) ^ (0.99 : ℝ)
  gain : 4*(b : ℝ)*t ≤ ((b : ℝ) ^ (0.99 : ℝ))^2
  reach : (b : ℝ) ≤ L*t
  blocks : (m*d : ℕ) ≤ t
  count : (b+b*b)*m*3*2^d < 3^d
  load : 8*(A+2) ≤ m
  volume : 128*A*b*(L+2) ≤ m*m

theorem scales (A : ℕ) : ∃ N : ℕ, ∀ b ≥ N, Nonempty (Scales A b) := by
  obtain ⟨K,hK⟩ := block_cutoff
  let H := max K (max (2^100) (256*(A+2)))
  refine ⟨H^100,fun b hb => ?_⟩
  let D := Nat.nthRoot 100 b
  have hH : H ≤ D := (Nat.le_nthRoot_iff (by decide : 100 ≠ 0)).mpr hb
  have hK' : K ≤ D := (le_max_left ..).trans hH
  have big : 2^100 ≤ D := (le_max_left ..).trans ((le_max_right ..).trans hH)
  have pay : 256*(A+2) ≤ D := (le_max_right ..).trans ((le_max_right ..).trans hH)
  have one : 1 ≤ D := by omega
  have powmono {i j : ℕ} (h : i ≤ j) : D^i ≤ D^j := Nat.pow_le_pow_right (by omega) h
  have low : D^100 ≤ b := Nat.pow_nthRoot_le (Or.inl (by decide))
  have high : b ≤ D^101 := calc
    _ ≤ (D+1)^100 := (Nat.lt_pow_nthRoot_add_one (by decide) b).le
    _ ≤ (2*D)^100 := Nat.pow_le_pow_left (by omega) _
    _ = 2^100 * D^100 := mul_pow ..
    _ ≤ D * D^100 := Nat.mul_le_mul_right _ big
    _ = _ := by ring
  have Db : D ≤ b := (Nat.le_self_pow (by decide : 100 ≠ 0) D).trans low
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast one.trans Db
  let t := (b : ℝ)^(0.98 : ℝ) / 4
  let L := ⌈(b : ℝ)/t⌉₊
  have tpos : 0 < t := by dsimp [t]; positivity
  have realpow : (D : ℝ)^98 ≤ (b : ℝ)^(0.98 : ℝ) := calc
    _ = ((D : ℝ)^100)^(0.98 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast low) (by norm_num)
  have tlarge : (D^96 : ℕ) ≤ t := by
    have h : 4*D^96 ≤ D^98 := calc
      _ ≤ D*D^96 := Nat.mul_le_mul_right _ (by omega)
      _ = D^97 := by ring
      _ ≤ _ := powmono (by decide)
    have h' : 4*(D : ℝ)^96 ≤ (D : ℝ)^98 := by exact_mod_cast h
    dsimp [t]; push_cast; linarith only [h',realpow]
  have hL : L ≤ D^5 := by
    apply Nat.ceil_le.mpr ((div_le_iff₀ tpos).mpr ?_)
    calc
      (b : ℝ) ≤ (D : ℝ)^101 := by exact_mod_cast high
      _ = ((D^5 : ℕ) : ℝ) * ((D^96 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left tlarge (Nat.cast_nonneg _)
  have two : 2 ≤ D^5 := by have := Nat.le_self_pow (by decide : 5 ≠ 0) D; omega
  have spend : 128*A*b*(L+2) ≤ D^86 * D^86 := calc
    _ ≤ 128*A*D^101*(2*D^5) := by gcongr; omega
    _ = (256*A)*D^106 := by ring
    _ ≤ D*D^106 := Nat.mul_le_mul_right _ (by omega)
    _ = D^107 := by ring
    _ ≤ D^172 := powmono (by decide)
    _ = _ := by ring
  have dD : D ≤ D^10 := Nat.le_self_pow (by decide) _
  have hprob : (b+b*b)*D^86*3*2^(D^10) < 3^(D^10) := by
    apply lt_of_le_of_lt _ (hK (D^10) (hK'.trans dD))
    apply Nat.mul_le_mul_right
    calc
      _ ≤ (D^202 + D^101*D^101)*D^86*3 := by gcongr; exact high.trans (powmono (by decide))
      _ = 6*D^288 := by ring
      _ ≤ 6*D^300 := Nat.mul_le_mul_left _ (powmono (by decide))
      _ ≤ 6*(D^10)^300 := by gcongr
  refine ⟨⟨t,L,D^86,D^10,by omega,by positivity,tpos.le,?_,?_,?_,?_,hprob,?_,spend⟩⟩
  · have := Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num : (0.98 : ℝ) ≤ 0.99)
    dsimp [t]; linarith only [this, Real.rpow_nonneg (Nat.cast_nonneg b) (0.98 : ℝ)]
  · dsimp [t]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b),
      show (0.99 : ℝ) * (2 : ℕ) = 1 + (0.98 : ℝ) by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]; linarith
  · exact (div_le_iff₀ tpos).mp (Nat.le_ceil _)
  · simpa only [← pow_add] using tlarge
  · have := Nat.le_self_pow (by decide : 86 ≠ 0) D; omega

end EG.CC
