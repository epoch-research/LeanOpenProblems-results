import Submission.Kernel

namespace Erdos126

/-- Scaling adds the same valuation to both labels and multiplies their residues by a unit. -/
private theorem level_mul_left {p k g x y : ℕ} (hp : p.Prime) (hg : g ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) : level p k (g * x) (g * y) = level p k x y := by
  have hu : IsUnit ((ordCompl[p] g : ℕ) : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime _ _).2 ((Nat.coprime_ordCompl hp hg).symm.pow_right k)
  simp only [level, label, mirror, Prod.mk.injEq, Nat.ordCompl_mul]
  simp only [Nat.factorization_mul hg hx, Nat.factorization_mul hg hy, Finsupp.add_apply,
    Nat.add_left_cancel_iff, Nat.cast_mul, ← mul_neg, hu.mul_right_inj]

private theorem delta_mul_left {p g x y : ℕ} (hg : g ≠ 0) (hx : 0 < x) (hxy : x ≠ y) :
    delta p (g * x) (g * y) = delta p x y := by
  simp only [delta, Nat.dist_mul_left, ← Nat.mul_add,
    Nat.factorization_mul hg (Nat.dist_pos_of_ne hxy).ne',
    Nat.factorization_mul hg (Nat.add_pos_left hx y).ne', Finsupp.add_apply,
    Nat.cast_add, add_sub_add_left_eq_sub]

private theorem modEq_iff_dvd_dist (m x y : ℕ) : x ≡ y [MOD m] ↔ m ∣ Nat.dist x y := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private theorem cast_eq_neg_iff_dvd_add (m x y : ℕ) :
    (x : ZMod m) = -(y : ZMod m) ↔ m ∣ x + y := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

/-- On a reduced pair, the two label comparisons test divisibility of the distance and sum. -/
private theorem level_coprime {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : x.Coprime y) (i : ℕ) : level p (i + 1) x y =
      (if p ^ (i + 1) ∣ Nat.dist x y then 1 else 0) -
      (if p ^ (i + 1) ∣ x + y then 1 else 0) := by
  by_cases h : p ∣ x ↔ p ∣ y
  · have hpx : ¬p ∣ x := fun hd => (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hd, h.mp hd⟩) hc
    have hpy : ¬p ∣ y := fun hd => hpx (h.mpr hd)
    simp [level, label, mirror, Nat.factorization_eq_zero_of_not_dvd hpx,
      Nat.factorization_eq_zero_of_not_dvd hpy, ZMod.natCast_eq_natCast_iff,
      modEq_iff_dvd_dist, cast_eq_neg_iff_dvd_add]
  · have hval : x.factorization p ≠ y.factorization p := by
      intro he
      exact h (by rw [hp.dvd_iff_one_le_factorization hx, hp.dvd_iff_one_le_factorization hy, he])
    have hpow : p ∣ p ^ (i + 1) := dvd_pow_self p (Nat.succ_ne_zero i)
    have hd : ¬p ^ (i + 1) ∣ Nat.dist x y := fun hd =>
      h (((modEq_iff_dvd_dist _ _ _).2 hd).dvd_iff hpow)
    have hs : ¬p ^ (i + 1) ∣ x + y := by
      intro hs
      have hps := hpow.trans hs
      exact h ⟨fun hx' => (Nat.dvd_add_right hx').1 hps, fun hy' => (Nat.dvd_add_left hy').1 hps⟩
    simp [level, label, mirror, hval, hd, hs]

/-- The positive powers of `p` dividing `n` are all seen before the log cutoff. -/
private theorem sum_pow_dvd {p n B : ℕ} (hp : p.Prime) (hn : 0 < n) (hB : n ≤ B) :
    (∑ i ∈ Finset.range (Nat.log p B), if p ^ (i + 1) ∣ n then (1 : ℝ) else 0) =
      n.factorization p := by
  have hle : n.factorization p ≤ Nat.log p B :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans hB)
  have hfilter : (Finset.range (Nat.log p B)).filter (fun i => p ^ (i + 1) ∣ n) =
      Finset.range (n.factorization p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hp.pow_dvd_iff_le_factorization hn.ne']
    omega
  rw [Finset.sum_boole, hfilter, Finset.card_range]

private theorem block_eq_delta_coprime {H p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hc : x.Coprime y) (hh : max x y ≤ H) : block H p x y = delta p x y := by
  obtain ⟨hxH, hyH⟩ := max_le_iff.1 hh
  have hd : Nat.dist x y ≤ 2 * H := by unfold Nat.dist; omega
  have hs : x + y ≤ 2 * H := by omega
  unfold block delta
  simp_rw [level_coprime hp hx.ne' hy.ne' hc]
  rw [Finset.sum_sub_distrib, sum_pow_dvd hp (Nat.dist_pos_of_ne hxy) hd,
    sum_pow_dvd hp (Nat.add_pos_left hx y) hs]

theorem block_eq_delta {H p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hh : height x y ≤ H) : block H p x y = delta p x y := by
  let g := x.gcd y
  let a := x / g
  let b := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hax : g * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hby : g * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)) hg
  have hab : a ≠ b := fun h => hxy (hax.symm.trans ((congrArg (g * ·) h).trans hby))
  calc
    block H p x y = block H p (g * a) (g * b) := by rw [hax, hby]
    _ = block H p a b := by simp_rw [block, level_mul_left hp hg.ne' ha.ne' hb.ne']
    _ = delta p a b := block_eq_delta_coprime hp ha hb hab (Nat.coprime_div_gcd_div_gcd hg) hh
    _ = delta p x y := by simpa only [hax, hby] using (delta_mul_left (p := p) hg.ne' ha hab).symm

end Erdos126
