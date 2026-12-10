import Submission.KernelDefs

namespace Erdos126Aux

/-- Remove the common factor without changing the reduced sum or distance. -/
private lemma reduced_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ g u v : ℕ, 0 < g ∧ 0 < u ∧ 0 < v ∧ u.Coprime v ∧ a = u * g ∧ b = v * g ∧
      rs a b = u + v ∧ rd a b = Nat.dist u v := by
  obtain ⟨g, u, v, hg, huv, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  refine ⟨g, u, v, hg, Nat.pos_of_mul_pos_right ha, Nat.pos_of_mul_pos_right hb,
    huv, rfl, rfl, ?_, ?_⟩
  · simp [rs, ← add_mul, Nat.gcd_mul_right, huv.gcd_eq_one, hg]
  · simp [rd, Nat.dist_mul_right, Nat.gcd_mul_right, huv.gcd_eq_one, hg]

private lemma modEq_iff_dvd_dist (q u v : ℕ) :
    u ≡ v [MOD q] ↔ q ∣ Nat.dist u v := by
  rcases le_total u v with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

/-- At a positive level, equality and opposition test divisibility of the reduced
    distance and sum, respectively. This includes the case of equal inputs. -/
private lemma tag_tests {p k a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    (tag p k a = tag p k b ↔ p ^ k ∣ rd a b) ∧
    (tag p k a = flip (tag p k b) ↔ p ^ k ∣ rs a b) := by
  obtain ⟨g, u, v, hg, hu, hv, huv, hua, hvb, hrs, hrd⟩ := reduced_pair ha hb
  have hunit : IsUnit ((ordCompl[p] g : ℕ) : ZMod (p ^ k)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 (Nat.not_dvd_ordCompl hp hg.ne')
  rw [hrd, hrs, hua, hvb]
  simp only [tag, flip, Prod.mk.injEq]
  simp only [Nat.ordCompl_mul, Nat.cast_mul, ← neg_mul, hunit.mul_left_inj]
  simp only [Nat.factorization_mul hu.ne' hg.ne', Nat.factorization_mul hv.ne' hg.ne',
    Finsupp.add_apply, add_left_inj]
  -- In a coprime pair, agreement about divisibility by p means both are units.
  by_cases hc : p ∣ u ↔ p ∣ v
  · have hpu : ¬ p ∣ u := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h (hc.1 h) huv
    have hpv : ¬ p ∣ v := fun h => hpu (hc.2 h)
    simp only [Nat.factorization_eq_zero_of_not_dvd hpu, Nat.factorization_eq_zero_of_not_dvd hpv,
      true_and, pow_zero, Nat.div_one]
    refine ⟨(ZMod.natCast_eq_natCast_iff ..).trans (modEq_iff_dvd_dist ..), ?_⟩
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  · have hpq : p ∣ p ^ k := dvd_pow_self p hk.ne'
    have hval : u.factorization p ≠ v.factorization p := by
      intro e
      exact hc (by rw [hp.dvd_iff_one_le_factorization hu.ne',
        hp.dvd_iff_one_le_factorization hv.ne', e])
    have hd : ¬ p ^ k ∣ Nat.dist u v := fun h =>
      hc (((modEq_iff_dvd_dist ..).2 h).dvd_iff hpq)
    have hs : ¬ p ^ k ∣ u + v := fun h => hc
      ⟨fun du => (Nat.dvd_add_iff_right du).2 (hpq.trans h),
       fun dv => (Nat.dvd_add_iff_left dv).2 (hpq.trans h)⟩
    simp [hval, hd, hs]

lemma tag_flip_of_le {p k a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hk : 0<k)
    (h : k ≤ (rs a b).factorization p) : tag p k a = flip (tag p k b) := by
  apply (tag_tests hp ha hb hk).2.2
  exact (pow_dvd_pow p h).trans (Nat.ordProj_dvd (rs a b) p)

lemma tag_ne_flip_self {p k a : ℕ} (hp : p.Prime) (ha : 0<a) (hk : skip p < k) :
    tag p k a ≠ flip (tag p k a) := by
  intro e
  have hd := (tag_tests hp ha ha ((Nat.zero_le _).trans_lt hk)).2.1 e
  have hrs : rs a a = 2 := by simp [rs, ← two_mul, ha]
  rw [hrs] at hd
  have hle := (hp.pow_dvd_iff_le_factorization (by decide : 2 ≠ 0)).1 hd
  apply hk.not_ge
  simpa [skip, Nat.prime_two.factorization, Finsupp.single_apply, eq_comm] using hle

/-- The logarithmic cutoff includes precisely one level for each copy of `p` in `n`. -/
private lemma count_levels {p H n : ℕ} (hp : p.Prime) (hn : 0 < n) (hnH : n ≤ H) :
    (∑ i ∈ Finset.range (Nat.log p H), if p ^ (i + 1) ∣ n then (1 : ℝ) else 0) =
      (n.factorization p : ℝ) := by
  have hb : n.factorization p ≤ Nat.log p H :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hn.ne').trans hnH)
  have heq : (Finset.range (Nat.log p H)).filter (fun i => i + 1 ≤ n.factorization p) =
      Finset.range (n.factorization p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp_rw [hp.pow_dvd_iff_le_factorization hn.ne']
  rw [Finset.sum_boole, heq, Finset.card_range]

lemma layer_eq {p H a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (hr : rs a b ≤ H) :
    layer p H a b = ((rd a b).factorization p : ℝ) - ((rs a b).factorization p : ℝ) := by
  obtain ⟨g, u, v, _, hu, hv, _, hua, hvb, hrs, hrd⟩ := reduced_pair ha hb
  have hs : 0 < rs a b := hrs ▸ add_pos hu hv
  have hd : 0 < rd a b := by
    rw [hrd]
    exact Nat.dist_pos_of_ne (fun e => hne (by rw [hua, hvb, e]))
  have hdH : rd a b ≤ H := by
    apply le_trans _ hr
    rw [hrd, hrs, Nat.dist]
    omega
  have hentry (i : ℕ) : entry p (i + 1) a b =
      (if p ^ (i + 1) ∣ rd a b then (1 : ℝ) else 0) -
      (if p ^ (i + 1) ∣ rs a b then (1 : ℝ) else 0) := by
    obtain ⟨ht, hf⟩ := tag_tests hp ha hb (Nat.succ_pos i)
    simp only [entry, ht, hf]
  simp only [layer, hentry, Finset.sum_sub_distrib]
  rw [count_levels hp hd hdH, count_levels hp hs hr]

end Erdos126Aux
