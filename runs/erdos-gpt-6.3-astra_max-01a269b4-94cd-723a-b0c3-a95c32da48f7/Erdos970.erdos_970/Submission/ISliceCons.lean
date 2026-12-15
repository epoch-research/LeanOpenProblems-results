import Submission.IncDef

/-!
# Consistency of the centres at a fixed prime

A prime shared by two alignments divides a cross difference of the two
fractions. We discard the prime factors of all nonzero cross differences.
For a surviving prime we get equality as *fractions*, which is enough:
the denominators are too small to obstruct cancellation at any first prime.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Inc
open Real Finset

private def cross (c d : Centre) : ℤ := (d.2:ℤ)*c.1 - (c.2:ℤ)*d.1

private lemma cross_eq (a : ℤ) (c d : Centre) :
    cross c d = (c.2:ℤ)*((d.2:ℤ)*a - d.1) - (d.2:ℤ)*((c.2:ℤ)*a - c.1) := by
  unfold cross
  ring

variable {X J S : ℝ} {a : ℤ} {c d : Centre} {r s : ℕ}

private lemma dvd_cross (hc : aligns a c s) (hd : aligns a d s) : (s:ℤ) ∣ cross c d := by
  rw [cross_eq a]
  exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hc _)

/-- Transfer alignment without assuming either representative is reduced. -/
private lemma transfer (heq : cross c d = 0) (hr : r.Prime) (hd0 : 0 < d.2) (hlt : d.2 < r)
    (hd : aligns a d r) : aligns a c r := by
  rw [cross_eq a, sub_eq_zero] at heq
  have hdiv : (r:ℤ) ∣ (d.2:ℤ)*((c.2:ℤ)*a - c.1) := by
    rw [← heq]
    exact dvd_mul_of_dvd_right hd _
  have h := Int.natCast_dvd.mp hdiv
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  apply Int.natCast_dvd.mpr
  exact (hr.dvd_mul.mp h).resolve_left fun hrd ↦ hlt.not_ge (Nat.le_of_dvd hd0 hrd)

private lemma cross_bound (hJ : 10 ≤ J) (hX : J^100 ≤ X)
    (hc : sizeOK X J c) (hd : sizeOK X J d) :
    ((cross c d).natAbs:ℝ) ≤ 2*X^2 := by
  have hJ0 : 0 < J := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hh : J^14 * (X * J^14) ≤ X^2 := by
    calc
      _ = X * J^28 := by ring
      _ ≤ X * X := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ (by linarith : 1 ≤ J) (by decide : 28 ≤ 100)).trans hX) hX0.le
      _ = _ := (sq X).symm
  rw [Nat.cast_natAbs, Int.cast_abs, cross]
  push_cast
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, two_mul]
  exact add_le_add ((mul_le_mul hd.2.1 hc.2.2 (abs_nonneg _) (by positivity)).trans hh)
    ((mul_le_mul hc.2.1 hd.2.2 (abs_nonneg _) (by positivity)).trans hh)

/-- The product of the distinct prime factors is at least two to their
number. The zero case contributes nothing (`primeFactors 0` is empty). -/
private lemma factors_le (hJ : 10 ≤ J) (hX : J^100 ≤ X) (hlog : log X ≤ J)
    {n : ℕ} (hn : (n:ℝ) ≤ 2*X^2) : (n.primeFactors.card:ℝ) ≤ J^2 := by
  by_cases hn0 : n = 0
  · simp [hn0, sq_nonneg]
  have hJ0 : 0 < J := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hp : 2 ^ n.primeFactors.card ≤ n := by
    refine (pow_card_le_prod n.primeFactors id 2 ?_).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n))
    exact fun _ h ↦ (Nat.prime_of_mem_primeFactors h).two_le
  have hp' : (2:ℝ) ^ n.primeFactors.card ≤ n := by exact_mod_cast hp
  have h := log_le_log (by positivity) (hp'.trans hn)
  rw [log_pow, log_mul (by norm_num) (by positivity), log_pow] at h
  norm_num at h
  have h₂ : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [h, hlog, log_two_lt_d9, hJ, mul_le_mul_of_nonneg_left hJ hJ0.le,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n.primeFactors.card)]

/-- The exceptional set is independent of `a`; only the heights and the
number of centres matter for its size. -/
private def collisions (G : Finset Centre) : Finset ℕ :=
  (G ×ˢ G).biUnion fun t ↦ (cross t.1 t.2).natAbs.primeFactors

private lemma collisions_bound (hJ : 10 ≤ J) (hX : J^100 ≤ X) (hlog : log X ≤ J)
    {G : Finset Centre} (hG : (G.card:ℝ) ≤ J^12) (hsz : ∀ e ∈ G, sizeOK X J e) :
    ((collisions G).card:ℝ) ≤ J^40 := by
  have hJ0 : 0 < J := by linarith
  unfold collisions
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ G ×ˢ G, J^2 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hc, hd⟩ := mem_product.mp ht
      exact factors_le hJ hX hlog (cross_bound hJ hX (hsz _ hc) (hsz _ hd))
    _ = (G.card:ℝ) * G.card * J^2 := by
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    _ ≤ J^12 * J^12 * J^2 := by gcongr
    _ = J^26 := by ring
    _ ≤ J^40 := pow_le_pow_right₀ (by linarith) (by decide)

private lemma unique_fraction {G : Finset Centre} (hc : c ∈ G) (hd : d ∈ G)
    (hs : s.Prime) (hne : s ∉ collisions G) (hcs : aligns a c s) (hds : aligns a d s) :
    cross c d = 0 := by
  by_contra h
  apply hne
  exact mem_biUnion.mpr ⟨(c,d), mem_product.mpr ⟨hc, hd⟩,
    Nat.mem_primeFactors.mpr ⟨hs, Int.natCast_dvd.mp (dvd_cross hcs hds),
      Int.natAbs_ne_zero.mpr h⟩⟩

private lemma aligns_factors (h : aligns a c (r*s)) : aligns a c r ∧ aligns a c s :=
  ⟨(Int.natCast_dvd_natCast.mpr (dvd_mul_right r s)).trans h,
   (Int.natCast_dvd_natCast.mpr (dvd_mul_left s r)).trans h⟩

/-- Outside a small set, fix any centre witnessed by a covered pair at `s`.
Every other covered pair there has the same rational centre. -/
theorem consistent : Consistent := by
  intro X J S hJ hX hlog hS a G hG hsz
  refine ⟨collisions G, collisions_bound hJ hX hlog hG hsz, ?_⟩
  rintro s hs hne ⟨r₀, -, -, c, hc, hc₀⟩
  have hcs := (aligns_factors hc₀).2
  refine ⟨c, hsz _ hc, hcs, ?_⟩
  rintro r hr hSr ⟨d, hd, hdrs⟩
  obtain ⟨hdr, hds⟩ := aligns_factors hdrs
  have heq := unique_fraction hc hd (mem_pr.mp hs).1 hne hcs hds
  have hlt : (d.2:ℝ) < r := calc
    _ ≤ J^14 := (hsz d hd).2.1
    _ ≤ J^50 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ S := hS
    _ < r := hSr
  exact transfer heq hr (hsz d hd).1 (by exact_mod_cast hlt) hdr

end E970.Inc
