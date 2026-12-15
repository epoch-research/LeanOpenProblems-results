import Submission.Prediction

/-!
# Cancellation along rational rotations

We spin the `n`th Gaussian rotation by rational points of the unit circle.
For a character trivial on the base but not on the trajectory, translating
the parameter by a suitable power of five multiplies every term of the
character sum by the same nontrivial fifth root of unity.
-/

open Filter
noncomputable section
namespace HN.Harm

private def spinDen (k : ℕ) : A := 1 - ii * 5 * k

/-- A rational parametrization of the circle, rotated by `rho ^ n`. -/
def spin (n k : ℕ) : A := rho ^ n * ((1 + ii * 5 * k) / spinDen k)

private def spinNorm (k : ℕ) : Den := ⟨1 + 5 * (5 * k ^ 2), by simp⟩

private lemma spinNorm_eq (k : ℕ) :
    ((spinNorm k).val : A) = spinDen k * (1 + ii * 5 * k) := by
  unfold spinNorm spinDen
  push_cast
  linear_combination 25 * (k : A) ^ 2 * ii_sq

private lemma spinDen_ne (k : ℕ) : spinDen k ≠ 0 := by
  have h := den_ne (spinNorm k)
  rw [spinNorm_eq] at h
  exact left_ne_zero_of_mul h

-- Simplify before `AddSubgroupClass.coe_norm` coerces to the ambient complex field.
@[simp high] theorem norm_spin (n k : ℕ) : ‖spin n k‖ = 1 := by
  have h : ‖1 + ii * 5 * (k : A)‖ = ‖spinDen k‖ := by
    rw [← norm_coeA, ← norm_coeA, spinDen]
    push_cast
    rw [← Complex.norm_conj (1 + (ii : ℂ) * 5 * k)]
    simp [map_ofNat, sub_eq_add_neg]
  rw [spin, norm_mul, norm_pow, norm_rho, one_pow, one_mul, norm_div, h,
    div_self (norm_ne_zero_iff.mpr (spinDen_ne k))]

private lemma spin_sub (n h k : ℕ) :
    spin n (h + k) - spin n k =
      2 * ii * ((5 * (h : A) * rho ^ n) / spinDen (h + k) / spinDen k) := by
  unfold spin
  field_simp [spinDen_ne]
  unfold spinDen
  push_cast
  ring

private lemma spin_shift (m r k : ℕ) :
    spin (r + 1 + m) (5 ^ r + k) - spin (r + 1 + m) k =
      2 * ii * (((3 + 4 * ii) ^ (r + 1) * rho ^ m) /
        spinDen (5 ^ r + k) / spinDen k) := by
  rw [spin_sub, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', pow_add rho,
    ← mul_assoc, ← mul_pow, rho_mul]

private lemma obs_add_eq (x y : A) (χ : X) : obs (x + y) χ = obs x χ * obs y χ := by
  rw [obs, mul_add, ev_add, ev_add]
  rfl

private lemma obs_nat_mul (n : ℕ) (x : A) (χ : X) : obs (n * x) χ = obs x χ ^ n := by
  rw [obs, mul_left_comm ii, ← nsmul_eq_mul, ← nsmul_eq_mul, ev_nsmul, ev_nsmul]
  rfl

/-- Both observations are trivial after division by any natural coprime to five. -/
private def quiet (χ : X) : AddSubgroup A where
  carrier := {x | ∀ d : Den, obs (x / (d.val : A)) χ = 1}
  zero_mem' := by intro d; simp [obs, Prod.one_eq_mk]
  add_mem' := by
    intro x y hx hy d
    rw [add_div, obs_add_eq, hx d, hy d, one_mul]
  neg_mem' := by
    intro x hx d
    have hd := hx d
    simp only [neg_div, obs, mul_neg, ev_neg, Prod.one_eq_mk, Prod.mk.injEq] at hd ⊢
    simp [hd]

variable {χ : X} {x y : A}

private lemma quiet_obs (hx : x ∈ quiet χ) : obs x χ = 1 := by
  simpa using hx ⟨1, Nat.coprime_one_left _⟩

private lemma quiet_ev (hx : x ∈ quiet χ) : ev x χ = 1 :=
  congrArg Prod.fst (quiet_obs hx)

private lemma quiet_ev_eq (h : x - y ∈ quiet χ) : ev x χ = ev y χ := by
  rw [← sub_add_cancel x y, ev_add, quiet_ev h, one_mul]

private lemma quiet_ii (hx : x ∈ quiet χ) : ii * x ∈ quiet χ := by
  intro d
  have h := hx d
  simp only [obs, Prod.one_eq_mk, Prod.mk.injEq] at h
  rw [mul_div_assoc, obs, ← mul_assoc, ii_mul, neg_one_mul, ev_neg, h.1, h.2, map_one]
  rfl

private lemma quiet_nat (hx : x ∈ quiet χ) (n : ℕ) : (n : A) * x ∈ quiet χ := by
  rw [← nsmul_eq_mul]
  exact (quiet χ).nsmul_mem hx n

private lemma quiet_div (hx : x ∈ quiet χ) (d : Den) : x / (d.val : A) ∈ quiet χ := by
  intro e
  rw [div_div, ← Nat.cast_mul]
  exact hx ⟨d.val * e.val, d.2.mul_left e.2⟩

/-- Rationalizing the denominator only introduces `spinNorm k`, which is prime to five. -/
private lemma quiet_spinDen (hx : x ∈ quiet χ) (k : ℕ) : x / spinDen k ∈ quiet χ := by
  have he : x / spinDen k = x / (spinNorm k).val +
      (5 * k : ℕ) • (ii * (x / (spinNorm k).val)) := by
    rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [spinDen_ne, den_ne (spinNorm k)]
    rw [spinNorm_eq]
    ring
  rw [he]
  have h := quiet_div hx (spinNorm k)
  exact (quiet χ).add_mem h ((quiet χ).nsmul_mem (quiet_ii h) _)

private lemma quiet_two_add_ii (hx : x ∈ quiet χ) : (2 + ii) * x ∈ quiet χ := by
  rw [add_mul, two_mul]
  exact (quiet χ).add_mem ((quiet χ).add_mem hx hx) (quiet_ii hx)

private lemma quiet_five (h : (2 - ii) * x ∈ quiet χ) : 5 * x ∈ quiet χ := by
  rw [show 5 * x = (2 + ii) * ((2 - ii) * x) by linear_combination x * ii_sq]
  exact quiet_two_add_ii h

/-- If five times `x` is quiet, the undivided observation detects quietness. -/
private lemma quiet_of_obs (h5 : 5 * x ∈ quiet χ) (hx : obs x χ = 1) : x ∈ quiet χ := by
  intro d
  apply (pow_eq_one_iff_of_coprime d.2).mp
  rw [← obs_nat_mul, ← obs_nat_mul, mul_div_cancel₀ _ (den_ne d)]
  refine ⟨hx, ?_⟩
  rw [Nat.cast_ofNat, ← mul_div_assoc]
  exact h5 d

/-- Take the first power outside `quiet χ`. The previous power is quiet, so `rho_rel`
puts `(2 - ii) * rho ^ m` back into the subgroup. -/
private lemma first_time (hi : base χ = base 1) (hne : traj χ ≠ traj 1) :
    ∃ m : ℕ, (2 - ii) * rho ^ m ∈ quiet χ ∧ obs (rho ^ m) χ ≠ 1 := by
  classical
  have hbase : (1 : A) ∈ quiet χ := by
    intro d
    change base χ d = 1
    rw [hi]
    exact obs_one _
  have hex : ∃ m : ℕ, rho ^ m ∉ quiet χ := by
    by_contra! h
    apply hne
    funext m
    rw [traj, traj, obs_one]
    exact quiet_obs (h m)
  let m := Nat.find hex
  have hnon : rho ^ m ∉ quiet χ := Nat.find_spec hex
  have hm : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hnon
    exact hnon hbase
  have hprev : rho ^ (m - 1) ∈ quiet χ :=
    not_not.mp (Nat.find_min hex (show m - 1 < m by omega))
  have hcrit : (2 - ii) * rho ^ m ∈ quiet χ := by
    rw [show rho ^ m = rho * rho ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm],
      ← mul_assoc, rho_rel]
    exact quiet_two_add_ii hprev
  exact ⟨m, hcrit, fun h => hnon (quiet_of_obs (quiet_five hcrit) h)⟩

/-- At the first nontrivial time, `3 + 4 * ii` acts as one modulo `quiet χ`,
since its difference from one is `2 * ii * (2 - ii)`. -/
private lemma quiet_pow (h : (2 - ii) * x ∈ quiet χ) (r : ℕ) :
    (3 + 4 * ii) ^ r * x - x ∈ quiet χ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hm := quiet_two_add_ii (quiet_two_add_ii ih)
    rw [← mul_assoc, show (2 + ii) * (2 + ii) = 3 + 4 * ii by linear_combination ii_sq] at hm
    rw [pow_succ', mul_assoc,
      show (3 + 4 * ii) * ((3 + 4 * ii) ^ r * x) - x =
        (3 + 4 * ii) * ((3 + 4 * ii) ^ r * x - x) + 2 * (ii * ((2 - ii) * x)) by
          linear_combination 2 * x * ii_sq, two_mul]
    exact (quiet χ).add_mem hm ((quiet χ).add_mem (quiet_ii h) (quiet_ii h))

private lemma quiet_div_sub (h5 : 5 * x ∈ quiet χ) (h : y - x ∈ quiet χ) (k : ℕ) :
    y / spinDen k - x ∈ quiet χ := by
  rw [show y / spinDen k - x = (y - x + k * (ii * (5 * x))) / spinDen k by
    field_simp [spinDen_ne]
    unfold spinDen
    ring]
  exact quiet_spinDen ((quiet χ).add_mem h (quiet_nat (quiet_ii h5) k)) k

/-- Since `ii` acts as two, `2 * ii` acts as minus one. -/
private lemma shift_ev (h : (2 - ii) * x ∈ quiet χ) (hy : y - x ∈ quiet χ) :
    ev (2 * ii * y) χ = ev (-x) χ := by
  apply quiet_ev_eq
  rw [show 2 * ii * y - -x = 2 * (ii * (y - x)) + ii * ((2 - ii) * x) by
    linear_combination x * ii_sq, two_mul]
  exact (quiet χ).add_mem ((quiet χ).add_mem (quiet_ii hy) (quiet_ii hy)) (quiet_ii h)

private lemma shift_root (h : (2 - ii) * x ∈ quiet χ) (hx : obs x χ ≠ 1) :
    ev (-x) χ ≠ 1 ∧ ev (-x) χ ^ 5 = 1 := by
  constructor
  · intro he
    have h₁ : ev x χ = 1 := by rw [← neg_neg x, ev_neg, he, map_one]
    have h₂ : ev (x + x) χ = ev (ii * x) χ := by
      apply quiet_ev_eq
      rw [← two_mul, ← sub_mul]
      exact h
    rw [ev_add, h₁, one_mul] at h₂
    exact hx (Prod.ext h₁ h₂.symm)
  · rw [← ev_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_neg]
    exact quiet_ev ((quiet χ).neg_mem (quiet_five h))

private lemma spin_step {m : ℕ} (h : (2 - ii) * rho ^ m ∈ quiet χ) (r k : ℕ) :
    ev (spin (r + 1 + m) (5 ^ r + k)) χ =
      ev (-(rho ^ m)) χ * ev (spin (r + 1 + m) k) χ := by
  have h5 := quiet_five h
  have h₁ := quiet_div_sub h5 (quiet_pow h (r + 1)) (5 ^ r + k)
  have h₂ := quiet_div_sub h5 h₁ k
  rw [sub_eq_iff_eq_add.mp (spin_shift m r k), ev_add, shift_ev h h₂]

private lemma sum_eq_zero_of_step {f : ℕ → ℂ} {h N : ℕ} {z : ℂ}
    (hz : z ≠ 1) (hz5 : z ^ 5 = 1) (hstep : ∀ k, f (h + k) = z * f k)
    (hdvd : 5 * h ∣ N) : (∑ k ∈ Finset.range N, f k) = 0 := by
  have hs (j k : ℕ) : f (j * h + k) = z ^ j * f k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Nat.add_comm (j * h) h, Nat.add_assoc, hstep, ih, pow_succ', mul_assoc]
  have hb (j : ℕ) : ∑ k ∈ Finset.range (j * h), f k =
      (∑ i ∈ Finset.range j, z ^ i) * ∑ k ∈ Finset.range h, f k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, add_mul]
      simp_rw [hs, ← Finset.mul_sum]
  obtain ⟨t, rfl⟩ := hdvd
  rw [Nat.mul_right_comm, hb, geom_sum_eq hz, pow_mul, hz5, one_pow, sub_self, zero_div, zero_mul]

/-- The character sum is zero at every time strictly after the first nontrivial observation. -/
theorem spin_cancel (χ : X) (hi : base χ = base 1) (hne : traj χ ≠ traj 1) :
    ∀ᶠ n : ℕ in atTop, (∑ k ∈ Finset.range (5^n), ev (spin n k) χ) = 0 := by
  obtain ⟨m, h, hm⟩ := first_time hi hne
  obtain ⟨hz, hz5⟩ := shift_root h hm
  filter_upwards [eventually_ge_atTop (1 + m)] with n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Nat.add_assoc]
  refine sum_eq_zero_of_step hz hz5 (spin_step h r) ?_
  rw [pow_add, pow_succ']
  exact dvd_mul_right _ _

end HN.Harm
