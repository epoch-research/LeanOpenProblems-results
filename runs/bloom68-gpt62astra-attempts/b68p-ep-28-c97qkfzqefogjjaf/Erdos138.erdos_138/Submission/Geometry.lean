import Submission.Core

/-!
# A common quadratic law for the fibers of the quotient hash

Two collisions give a determinant of quotient differences at every scale. The affine
parts of the quotients cancel, so these determinants are small compared with the hash
base. Divisibility of their weighted sum then forces all of them to vanish.
-/

namespace E138

open Finset

private def Q {k : ℕ} (T a d p : ℕ) (t : Fin k) : ℤ :=
  ((a + t.val * d) / T ^ p : ℕ)

private def X {k : ℕ} (T a d p : ℕ) (t : Fin k) : ℤ :=
  (((a + t.val * d) / T ^ p) % T : ℕ)

private def det {k : ℕ} (i j s t : Fin k) (f : Fin k → ℤ) : ℤ :=
  ((j.val : ℤ) - i.val) * (f t - f s) - ((t.val : ℤ) - s.val) * (f j - f i)

private theorem det_bound {k : ℕ} (i j s t : Fin k) {w : ℤ}
    (f : Fin k → ℤ) (hf : ∀ u, 0 ≤ f u ∧ f u ≤ w) :
    |det i j s t f| ≤ 2 * (k : ℤ) * w := by
  have hgap (u v : Fin k) : |(u.val : ℤ) - v.val| ≤ k :=
    abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast u.isLt.le)
      (by positivity) (by exact_mod_cast v.isLt.le)
  have hdiff (u v : Fin k) : |f u - f v| ≤ w :=
    abs_sub_le_of_nonneg_of_le (hf u).1 (hf u).2 (hf v).1 (hf v).2
  calc
    |det i j s t f| ≤ |((j.val : ℤ) - i.val) * (f t - f s)| +
        |((t.val : ℤ) - s.val) * (f j - f i)| := abs_sub ..
    _ ≤ (k : ℤ) * w + k * w := by
      simp only [abs_mul]
      gcongr <;> first | exact hgap .. | exact hdiff ..
    _ = _ := by ring

private theorem quotient_det_bound {k T a d : ℕ} (hT : 0 < T) (i j s t : Fin k) (p : ℕ) :
    |det i j s t (Q T a d p)| ≤ 2 * (k : ℤ) := by
  let w : ℤ := (T ^ p : ℕ)
  let rem (u : Fin k) : ℤ := ((a + u.val * d) % T ^ p : ℕ)
  have hwN : 0 < T ^ p := pow_pos hT _
  have hw : 0 < w := Int.ofNat_lt.mpr hwN
  have hrem (u : Fin k) : 0 ≤ rem u ∧ rem u ≤ w := by
    constructor
    · exact Int.natCast_nonneg _
    · exact Int.ofNat_le.mpr (Nat.mod_lt (a + u.val * d) hwN).le
  have hqr (u : Fin k) : Q T a d p u * w + rem u = (a : ℤ) + u.val * d := by
    dsimp only [Q, w, rem]
    exact_mod_cast (show (a + u.val * d) / T ^ p * T ^ p + (a + u.val * d) % T ^ p = _ from
      (Nat.mul_comm _ _ ▸ Nat.div_add_mod (a + u.val * d) (T ^ p)))
  have hcancel : det i j s t (Q T a d p) * w = -det i j s t rem := by
    unfold det
    linear_combination ((j.val : ℤ) - i.val) * (hqr t - hqr s) -
      ((t.val : ℤ) - s.val) * (hqr j - hqr i)
  apply le_of_mul_le_mul_right (a := w) _ hw
  calc
    |det i j s t (Q T a d p)| * w = |det i j s t (Q T a d p) * w| := by
      rw [abs_mul, abs_of_pos hw]
    _ = |det i j s t rem| := by rw [hcancel, abs_neg]
    _ ≤ _ := det_bound i j s t rem hrem

/-- Bounded signed coefficients cannot cancel to a multiple of the full base power. -/
private theorem zero_coeffs {β : ℤ} (hβ : 0 < β) (f : ℕ → ℤ) (n : ℕ)
    (hsmall : ∀ p < n, |f p| < β) (hdvd : β ^ n ∣ ∑ p ∈ range n, β ^ p * f p) :
    ∀ p < n, f p = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ] at hdvd
    have hlow : β ^ n ∣ ∑ p ∈ range n, β ^ p * f p :=
      (dvd_add_left (dvd_mul_right (β ^ n) (f n))).mp
        ((pow_dvd_pow β (Nat.le_succ n)).trans hdvd)
    have hz := ih (fun p hp => hsmall p (by omega)) hlow
    have hsum : ∑ p ∈ range n, β ^ p * f p = 0 :=
      sum_eq_zero fun p hp => by rw [hz p (mem_range.mp hp), mul_zero]
    rw [hsum, zero_add, pow_succ] at hdvd
    intro p hp
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hp | he
    · exact hz _ hp
    · subst p
      exact Int.eq_zero_of_abs_lt_dvd ((mul_dvd_mul_iff_left (pow_ne_zero n hβ.ne')).mp hdvd)
        (hsmall n (Nat.lt_succ_self n))

private theorem hash_dvd {k r T b a d : ℕ} {s t : Fin k}
    (hst : label r T b (a + s.val * d) = label r T b (a + t.val * d)) :
    (b : ℤ) ^ r ∣ (∑ p ∈ range r, (b : ℤ) ^ p * Q T a d p t) -
      ∑ p ∈ range r, (b : ℤ) ^ p * Q T a d p s := by
  have hmod : Nat.ModEq (b ^ r) (∑ p ∈ range r, b ^ p * ((a + s.val * d) / T ^ p))
      (∑ p ∈ range r, b ^ p * ((a + t.val * d) / T ^ p)) := hst
  simpa only [Q, Nat.cast_pow, Nat.cast_mul, Nat.cast_sum] using hmod.dvd

private theorem quotient_det_zero {k r T b a d : ℕ} (hT : 0 < T) (hb : 4 * k ^ 2 + 2 ≤ b)
    {i j s t : Fin k} (hij : label r T b (a + i.val * d) = label r T b (a + j.val * d))
    (hst : label r T b (a + s.val * d) = label r T b (a + t.val * d)) :
    ∀ p < r, det i j s t (Q T a d p) = 0 := by
  have hb' : 2 * k < b := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]
  have hbZ : 2 * (k : ℤ) < b := by exact_mod_cast hb'
  apply zero_coeffs (β := (b : ℤ)) (by omega) (fun p => det i j s t (Q T a d p)) r
  · intro p _
    exact (quotient_det_bound hT i j s t p).trans_lt hbZ
  · let F (u : Fin k) := ∑ p ∈ range r, (b : ℤ) ^ p * Q T a d p u
    have hw : (∑ p ∈ range r, (b : ℤ) ^ p * det i j s t (Q T a d p)) = det i j s t F := by
      simp only [F, det, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    rw [hw]
    exact dvd_sub (dvd_mul_of_dvd_right (hash_dvd hst) _) (dvd_mul_of_dvd_right (hash_dvd hij) _)

private theorem digit_eq {k : ℕ} (T a d p : ℕ) (u : Fin k) :
    X T a d p u = Q T a d p u - T * Q T a d (p + 1) u := by
  apply eq_sub_of_add_eq
  have h := Nat.mod_add_div ((a + u.val * d) / T ^ p) T
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at h
  dsimp only [X, Q]
  exact_mod_cast h

private theorem digit_det_zero {k r T b a d : ℕ} (hT : 0 < T) (hb : 4 * k ^ 2 + 2 ≤ b)
    (hfit : ∀ u : Fin k, a + u.val * d < T ^ r)
    {i j s t : Fin k} (hij : label r T b (a + i.val * d) = label r T b (a + j.val * d))
    (hst : label r T b (a + s.val * d) = label r T b (a + t.val * d))
    (p : ℕ) (hp : p < r) : det i j s t (X T a d p) = 0 := by
  have hq := quotient_det_zero hT hb hij hst
  have hnext : det i j s t (Q T a d (p + 1)) = 0 := by
    rcases lt_or_eq_of_le (show p + 1 ≤ r by omega) with h | h
    · exact hq _ h
    · have hend (u : Fin k) : Q T a d r u = 0 := by simp [Q, Nat.div_eq_of_lt (hfit u)]
      simp [h, det, hend]
  calc
    det i j s t (X T a d p) = det i j s t (Q T a d p) - T * det i j s t (Q T a d (p + 1)) := by
      simp only [det, digit_eq]; ring
    _ = 0 := by rw [hq p hp, hnext]; ring

private theorem recover {k T a d : ℕ} {i j : Fin k} (n : ℕ)
    (hQ : Q T a d n i = Q T a d n j) (hx : ∀ p < n, X T a d p i = X T a d p j) :
    Q T a d 0 i = Q T a d 0 j := by
  induction n with
  | zero => exact hQ
  | succ n ih =>
    apply ih _ (fun p hp => hx p (by omega))
    have h := hx n (Nat.lt_succ_self n)
    rw [digit_eq, digit_eq, hQ] at h
    omega

private theorem separated_digits {k r T a d : ℕ} (hd : 0 < d)
    (hfit : ∀ u : Fin k, a + u.val * d < T ^ r) {i j : Fin k} (hij : i.val < j.val) :
    ∃ p < r, X T a d p j - X T a d p i ≠ 0 := by
  by_contra hn
  have hx (p : ℕ) (hp : p < r) : X T a d p i = X T a d p j := by
    by_contra h
    exact hn ⟨p, hp, sub_ne_zero.mpr (Ne.symm h)⟩
  have hq : Q T a d r i = Q T a d r j := by
    simp [Q, Nat.div_eq_of_lt (hfit i), Nat.div_eq_of_lt (hfit j)]
  have h : a + i.val * d = a + j.val * d := Int.ofNat_inj.mp (by
    simpa only [Q, pow_zero, Nat.div_one] using recover r hq hx)
  exact (Nat.ne_of_lt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) a)) h

private theorem sum_abs_bound {r M : ℕ} (f : ℕ → ℤ) (hf : ∀ p < r, (f p).natAbs ≤ M) :
    (∑ p ∈ range r, f p).natAbs ≤ r * M := calc
  _ ≤ ∑ p ∈ range r, (f p).natAbs := Int.natAbs_sum_le ..
  _ ≤ ∑ _ ∈ range r, M := sum_le_sum fun p hp => hf p (mem_range.mp hp)
  _ = _ := by simp

private theorem budget (k r T : ℕ) : r * (2 * k * T) ^ 2 ≤ coefBound k r T := by
  let L := k + r + T + 2
  calc
    r * (2 * k * T) ^ 2 ≤ L * (L * L * L) ^ 2 := by gcongr <;> dsimp [L] <;> omega
    _ = L ^ 7 := by ring
    _ ≤ L ^ 8 := Nat.pow_le_pow_right (by dsimp [L]; omega) (by decide)

private theorem energy_bound (r m : ℕ) {T : ℕ} (hT : 0 < T) : energy r T m ≤ r * T ^ 2 := calc
  _ ≤ ∑ _ ∈ range r, T ^ 2 :=
    sum_le_sum fun _ _ => Nat.pow_le_pow_left (Nat.mod_lt _ hT).le _
  _ = _ := by simp

/-- Expand the squared norm of the common-slope affine digit coordinates. -/
private theorem norm_law {k r T : ℕ} (y e : Fin k → ℕ) (x : ℕ → Fin k → ℤ)
    (he : ∀ t, (e t : ℤ) = ∑ p ∈ range r, (x p t) ^ 2)
    (h : ℕ) (hpos : 0 < h) (hle : h ≤ k) (z : ℕ → ℤ) (hz : ∀ p, (z p).natAbs ≤ T)
    (hne : ∃ p < r, z p ≠ 0) (w : ℕ → ℕ → ℤ) (hw : ∀ v p, (w v p).natAbs ≤ 2 * k * T)
    (hlin : ∀ t : Fin k, ∀ p < r, (h : ℤ) * x p t = (t.val : ℤ) * z p + w (y t) p) :
    Nonempty (Law r T y e) := by
  let C := ∑ p ∈ range r, (z p).natAbs ^ 2
  let B (v : ℕ) := ∑ p ∈ range r, 2 * z p * w v p
  let D (v : ℕ) := ∑ p ∈ range r, (w v p) ^ 2
  have hC : C ≤ r * T ^ 2 := calc
    _ ≤ ∑ _ ∈ range r, T ^ 2 := sum_le_sum fun p _ => Nat.pow_le_pow_left (hz p) 2
    _ = _ := by simp
  refine ⟨{ h := h, C := C, hpos := hpos, hle := hle, B := B, D := D,
            cpos := ?_, cle := ?_, bbound := ?_, dbound := ?_, eqn := ?_ }⟩
  · obtain ⟨p, hp, hzp⟩ := hne
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨p, mem_range.mpr hp, pow_pos (Int.natAbs_pos.mpr hzp) 2⟩
  · apply hC.trans
    gcongr <;> omega
  · intro v
    apply le_trans (sum_abs_bound (M := (2 * k * T) ^ 2) _ _) (budget k r T)
    intro p _
    calc
      (2 * z p * w v p).natAbs = (2 * (z p).natAbs) * (w v p).natAbs := by simp [Int.natAbs_mul]
      _ ≤ (2 * T) * (2 * k * T) := by gcongr <;> first | exact hz _ | exact hw ..
      _ ≤ (2 * k * T) ^ 2 := by rw [pow_two]; gcongr; omega
  · intro v
    apply le_trans (sum_abs_bound (M := (2 * k * T) ^ 2) _ _) (budget k r T)
    intro p _
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_left (hw v p) 2
  · intro t
    simp only [he, B, C, D, Nat.cast_sum, Nat.cast_pow, Int.natCast_natAbs, sq_abs,
      mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [← mul_pow, hlin t p (mem_range.mp hp)]
    ring

private theorem singleton_law {k r T : ℕ} (hk : 0 < k) (hr : 0 < r) (hT : 0 < T)
    (y e : Fin k → ℕ) (s : ℕ → Fin k) (hs : ∀ t, s (y t) = t) (he : ∀ t, e t ≤ r * T ^ 2) :
    Nonempty (Law r T y e) := by
  have hTM : T ≤ 2 * k * T := Nat.le_mul_of_pos_left _ (by positivity)
  have hkM : k ≤ 2 * k * T := (show k ≤ 2 * k by omega).trans (Nat.le_mul_of_pos_right _ hT)
  refine ⟨{ h := 1, C := 1, hpos := by decide, hle := hk, cpos := by decide,
            cle := (show 0 < (r + 1) * (T + 1) ^ 2 by positivity), B := fun _ => 0,
            D := fun v => (e (s v) : ℤ) - ((s v).val : ℤ) ^ 2,
            bbound := fun _ => Nat.zero_le _, dbound := ?_, eqn := ?_ }⟩
  · intro v
    rw [← Nat.cast_pow]
    apply Int.natAbs_coe_sub_coe_le_of_le
    · exact (he _).trans ((Nat.mul_le_mul_left r (Nat.pow_le_pow_left hTM 2)).trans (budget k r T))
    · exact (Nat.pow_le_pow_left ((s v).isLt.le.trans hkM) 2).trans
        ((Nat.le_mul_of_pos_left _ hr).trans (budget k r T))
  · intro t
    rw [hs]
    push_cast
    ring

/-- The quotient hash on a progression fitting in `r` base-`T` digits has a common
positive-curvature quadratic energy law on its fibers. -/
theorem geometry {k r T b a d : ℕ} (hk : 0 < k) (hr : 0 < r) (hT : 2 ≤ T)
    (hb : 4 * k ^ 2 + 2 ≤ b) (hd : 0 < d) (hfit : ∀ i : Fin k, a + i.val * d < T ^ r) :
    Nonempty (Law r T (fun i : Fin k => label r T b (a + i.val * d))
      (fun i : Fin k => energy r T (a + i.val * d))) := by
  classical
  let y (t : Fin k) := label r T b (a + t.val * d)
  let e (t : Fin k) := energy r T (a + t.val * d)
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let s := Function.invFun y
  have hs (t : Fin k) : y (s (y t)) = y t := Function.invFun_eq ⟨t, rfl⟩
  have hT' : 0 < T := by omega
  by_cases hc : ∃ i j : Fin k, i.val < j.val ∧ y i = y j
  · obtain ⟨i, j, hlt, hij⟩ := hc
    let h := j.val - i.val
    let z (p : ℕ) := X T a d p j - X T a d p i
    let w (v p : ℕ) := (h : ℤ) * X T a d p (s v) - ((s v).val : ℤ) * z p
    have hle : h ≤ k := (Nat.sub_le _ _).trans j.isLt.le
    have hz (p : ℕ) : (z p).natAbs ≤ T :=
      Int.natAbs_coe_sub_coe_le_of_le (Nat.mod_lt _ hT').le (Nat.mod_lt _ hT').le
    apply norm_law y e (X T a d) _ h (Nat.sub_pos_of_lt hlt) hle z hz
      (separated_digits hd hfit hlt) w
    · intro v p
      have hx : (X T a d p (s v)).natAbs ≤ T := by
        simpa only [X, Int.natAbs_natCast] using (Nat.mod_lt ((a + (s v).val * d) / T ^ p) hT').le
      calc
        (w v p).natAbs ≤ ((h : ℤ) * X T a d p (s v)).natAbs + (((s v).val : ℤ) * z p).natAbs :=
          Int.natAbs_sub_le ..
        _ ≤ k * T + k * T := by
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.add_le_add (Nat.mul_le_mul hle hx) (Nat.mul_le_mul (s v).isLt.le (hz p))
        _ = _ := by ring
    · intro t p hp
      have hdet := digit_det_zero hT' hb hfit hij (hs t) p hp
      dsimp only [w, z, h]
      rw [Int.natCast_sub hlt.le]
      unfold det at hdet
      linear_combination hdet
    · intro t
      simp only [e, energy, X, Nat.cast_sum, Nat.cast_pow]
  · apply singleton_law hk hr hT' y e s _ (fun t => energy_bound r (a + t.val * d) hT')
    intro t
    rcases lt_trichotomy (s (y t)).val t.val with hlt | heq | hgt
    · exact (hc ⟨_, _, hlt, hs t⟩).elim
    · exact Fin.ext heq
    · exact (hc ⟨_, _, hgt, (hs t).symm⟩).elim

end E138
