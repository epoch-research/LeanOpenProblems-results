import Submission.Fourier

/-! Separation of the nonzero split-prime frequencies on the sampling grid. -/
noncomputable section
namespace Moat.Fourier
open Finset
open scoped BigOperators ComplexConjugate Real
variable {n j : ℕ} {I : Finset SP}

private theorem pix_bounds (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    ((pix n a).val:ℝ)/n ≤ a ∧ a - ((pix n a).val:ℝ)/n ≤ 1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₀ := mul_nonneg ha hn'.le
  have hlt : ⌊a*n⌋₊ < n := (Nat.floor_lt h₀).mpr (by
    simpa using mul_lt_mul_of_pos_right ha1 hn')
  rw [pix, ZMod.val_natCast_of_lt hlt]
  refine ⟨(div_le_iff₀ hn').mpr (Nat.floor_le h₀), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn', add_comm]
  exact (Nat.lt_floor_add_one _).le

private theorem val_div_bounds (i : SP) (a : F i) :
    0 ≤ (a.val:ℝ)/i.p ∧ (a.val:ℝ)/i.p < 1 := by
  have hp : (0:ℝ) < i.p := Nat.cast_pos.mpr i.prime.pos
  exact ⟨by positivity, (div_lt_one hp).mpr (by exact_mod_cast a.val_lt)⟩

/-- Numerator of the difference of two coordinates over the product denominator. -/
private def cross {i k : SP} (a : F i) (c : F k) : ℤ :=
  (a.val:ℤ) * k.p - (i.p:ℤ) * c.val

private theorem cross_bound {i k : SP} {a : F i} {c : F k} (hn : 0 < n)
    (h : pix n ((a.val:ℝ)/i.p) = pix n ((c.val:ℝ)/k.p)) :
    (cross a c : ℝ)^2 ≤ ((i.p:ℝ) * k.p / n)^2 := by
  have ha := val_div_bounds i a
  have hc := val_div_bounds k c
  have h₁ := pix_bounds hn _ ha.1 ha.2
  have h₂ := pix_bounds hn _ hc.1 hc.2
  rw [h] at h₁
  have hd : |(a.val:ℝ)/i.p - (c.val:ℝ)/k.p| ≤ 1/(n:ℝ) :=
    abs_sub_le_iff.mpr ⟨(sub_le_sub_left h₂.1 _).trans h₁.2,
      (sub_le_sub_left h₁.1 _).trans h₂.2⟩
  have hi : (0:ℝ) < i.p := Nat.cast_pos.mpr i.prime.pos
  have hk : (0:ℝ) < k.p := Nat.cast_pos.mpr k.prime.pos
  rw [div_sub_div _ _ hi.ne' hk.ne', abs_div, abs_of_pos (mul_pos hi hk),
    div_le_iff₀ (mul_pos hi hk), div_mul_eq_mul_div, one_mul] at hd
  unfold cross
  push_cast
  exact sq_le_sq.mpr (hd.trans (le_abs_self _))

private theorem dvd_val_norm (i : SP) (a : F i) :
    (i.p:ℤ) ∣ (a.val:ℤ)^2 + ((a*i.rt).val:ℤ)^2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [mul_pow, show i.rt^2 = -1 by rw [sq, i.rt_sq]]

/-- Expansion gives divisibility by the product even if the primes coincide. -/
private theorem dvd_cross_norm {i k : SP} (a : F i) (c : F k) :
    (i.p:ℤ) * k.p ∣ cross a c ^ 2 + cross (a*i.rt) (c*k.rt) ^ 2 := by
  obtain ⟨u, hu⟩ := dvd_val_norm i a
  obtain ⟨v, hv⟩ := dvd_val_norm k c
  refine ⟨u * k.p + v * i.p - 2 * ((a.val:ℤ) * c.val + ((a*i.rt).val:ℤ) * (c*k.rt).val), ?_⟩
  unfold cross
  linear_combination (k.p:ℤ)^2 * hu + (i.p:ℤ)^2 * hv

private theorem grid_bound {i k : SP} (hI : Band j I) (hn : 16 * 2^j ≤ n)
    (hi : i ∈ I) (hk : k ∈ I) :
    2 * ((i.p:ℝ) * k.p / n)^2 < (i.p:ℝ) * k.p := by
  have hi' := (hI i hi).2
  have hk' := (hI k hk).2
  rw [pow_succ] at hi' hk'
  have hs : 2 * (i.p * k.p) < n^2 := by
    rw [← mul_assoc, sq]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  have hs' : 2 * ((i.p:ℝ) * k.p) < (n:ℝ)^2 := by exact_mod_cast hs
  have hp : (0:ℝ) < (i.p:ℝ) * k.p :=
    mul_pos (Nat.cast_pos.mpr i.prime.pos) (Nat.cast_pos.mpr k.prime.pos)
  have hn' : (0:ℝ) < (n:ℝ)^2 := lt_trans (by positivity) hs'
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hn']
  linear_combination ((i.p:ℝ) * k.p) * hs'

theorem separated (hI : Band j I) (hn : 16 * 2^j ≤ n) :
    Set.InjOn (fun t ↦ (pix n (freqX t), pix n (freqY t))) (nontriv I : Set Fr) := by
  rintro ⟨i, a⟩ ha ⟨k, c⟩ hc h
  obtain ⟨hi, ha₀⟩ : i ∈ I ∧ a ≠ 0 := mem_nontriv.mp ha
  have hk : k ∈ I := (mem_nontriv.mp hc).1
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hx := cross_bound (a := a) (c := c) hn' (Prod.mk.inj h).1
  have hy := cross_bound (a := a*i.rt) (c := c*k.rt) hn' (Prod.mk.inj h).2
  have hlt : cross a c ^ 2 + cross (a*i.rt) (c*k.rt) ^ 2 < (i.p:ℤ) * k.p := by
    have hg := grid_bound hI hn hi hk
    rw [two_mul] at hg
    exact_mod_cast (add_le_add hx hy).trans_lt hg
  have hz : cross a c = 0 := by
    by_contra hne
    exact hlt.not_ge (Int.le_of_dvd (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne)
      (sq_nonneg _)) (dvd_cross_norm a c))
  unfold cross at hz
  have he : a.val * k.p = i.p * c.val := by exact_mod_cast sub_eq_zero.mp hz
  have hik : i = k := by
    apply SP.ext
    apply (Nat.prime_dvd_prime_iff_eq i.prime k.prime).mp
    have hd : i.p ∣ a.val * k.p := ⟨_, he⟩
    apply (i.prime.dvd_mul.mp hd).resolve_left
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact ha₀
  subst k
  rw [mul_comm i.p] at he
  have hac : a = c := ZMod.val_injective i.p (Nat.eq_of_mul_eq_mul_right i.prime.pos he)
  rw [hac]

theorem pix_error (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    |a - ((pix n a).val:ℝ)/n| ≤ 1/(n:ℝ) := by
  obtain ⟨hl, hu⟩ := pix_bounds hn a ha ha1
  rwa [abs_of_nonneg (sub_nonneg.mpr hl)]

theorem coords (x : Fr) : 0 ≤ freqX x ∧ freqX x < 1 ∧ 0 ≤ freqY x ∧ freqY x < 1 := by
  obtain ⟨hl, hu⟩ := val_div_bounds x.1 x.2
  exact ⟨hl, hu, val_div_bounds x.1 (x.2*x.1.rt)⟩

end Moat.Fourier
