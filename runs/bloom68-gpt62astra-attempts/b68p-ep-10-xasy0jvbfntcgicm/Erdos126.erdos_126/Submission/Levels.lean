import Submission.PairDefs

/-! # Prime-power levels of a reduced pair -/

namespace Erdos126

/-- Common reduction for the sum and the distance. Scaling both arguments scales `f`,
and when `p` divides `f a b`, it divides `a` and `b` together or neither of them. -/
private theorem operation_level_iff (f : ℕ → ℕ → ℕ) {p k x y : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hf : f x y ≠ 0)
    (hscale : ∀ a b g : ℕ, f (a * g) (b * g) = f a b * g)
    (hdvd : ∀ a b : ℕ, p ∣ f a b → (p ∣ a ↔ p ∣ b)) :
    k ≤ (f x y / x.gcd y).factorization p ↔ x.factorization p = y.factorization p ∧
      p ^ k ∣ f (ordCompl[p] x) (ordCompl[p] y) := by
  obtain ⟨g, u, v, hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have hu : u ≠ 0 := left_ne_zero_of_mul hx.ne'
  have hv : v ≠ 0 := left_ne_zero_of_mul hy.ne'
  rw [hscale] at hf
  have hfuv : f u v ≠ 0 := left_ne_zero_of_mul hf
  -- Remove the gcd on the left and the common p-free part of the gcd on the right.
  rw [hscale, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul, Nat.mul_div_cancel _ hg,
    ← hp.pow_dvd_iff_le_factorization hfuv, Nat.ordCompl_mul u g p, Nat.ordCompl_mul v g p,
    hscale, ((Nat.coprime_ordCompl hp hg.ne').pow_left k).dvd_mul_right]
  simp only [Nat.factorization_mul hu hg.ne', Nat.factorization_mul hv hg.ne', Finsupp.add_apply,
    add_left_inj]
  -- For the coprime pair, simultaneous divisibility is impossible; equal divisibility
  -- therefore forces both valuations to vanish.
  have zeros (h : p ∣ u ↔ p ∣ v) : u.factorization p = 0 ∧ v.factorization p = 0 := by
    have noBoth (du : p ∣ u) (dv : p ∣ v) : False :=
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt du dv hcop
    exact ⟨Nat.factorization_eq_zero_of_not_dvd (fun du => noBoth du (h.mp du)),
      Nat.factorization_eq_zero_of_not_dvd (fun dv => noBoth (h.mpr dv) dv)⟩
  constructor
  · intro h
    obtain ⟨hu0, hv0⟩ := zeros (hdvd u v ((dvd_pow_self p hk.ne').trans h))
    exact ⟨hu0.trans hv0.symm, by simpa only [hu0, hv0, pow_zero, Nat.div_one] using h⟩
  · rintro ⟨heq, h⟩
    have same : p ∣ u ↔ p ∣ v := by
      rw [hp.dvd_iff_one_le_factorization hu, hp.dvd_iff_one_le_factorization hv, heq]
    obtain ⟨hu0, hv0⟩ := zeros same
    simpa only [hu0, hv0, pow_zero, Nat.div_one] using h

theorem sum_level_iff {p k x y : ℕ} (hp : p.Prime) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    k ≤ (rsum x y).factorization p ↔ x.factorization p = y.factorization p ∧
      p ^ k ∣ (ordCompl[p] x + ordCompl[p] y) := by
  refine operation_level_iff (· + ·) hp hk hx hy (by omega) (fun a b g => (add_mul a b g).symm) ?_
  intro a b h
  exact ⟨fun ha => (Nat.dvd_add_right ha).mp h, fun hb => (Nat.dvd_add_left hb).mp h⟩

theorem diff_level_iff {p k x y : ℕ} (hp : p.Prime) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    k ≤ (rdiff x y).factorization p ↔ x.factorization p = y.factorization p ∧
      p ^ k ∣ Nat.dist (ordCompl[p] x) (ordCompl[p] y) := by
  refine operation_level_iff Nat.dist hp hk hx hy (Nat.dist_pos_of_ne hxy).ne'
    (fun a b g => Nat.dist_mul_right a g b) ?_
  intro a b h
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab] at h
    exact ⟨fun ha => (Nat.dvd_sub_iff_left hab ha).mp h,
      fun hb => (Nat.dvd_sub_iff_right hab hb).mp h⟩
  · rw [Nat.dist_eq_sub_of_le_right hba] at h
    exact ⟨fun ha => (Nat.dvd_sub_iff_right hba ha).mp h,
      fun hb => (Nat.dvd_sub_iff_left hba hb).mp h⟩

end Erdos126
