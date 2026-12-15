import Submission.Index
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Descent for a square product of four terms, via `m s (m+s) (m+4s)`. -/

namespace Erdos672

namespace SquareDescent

private def F (m s : ℕ) : ℕ := m * s * (m + s) * (m + 4 * s)

variable {m s z : ℕ}

private theorem cancel_sq {a b : ℕ} (hb : 0 < b) (h : a * b ^ 2 = z ^ 2) :
    ∃ x : ℕ, a = x ^ 2 := by
  have hd : b ^ 2 ∣ z ^ 2 := h ▸ dvd_mul_left _ _
  obtain ⟨x, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  rw [mul_pow, mul_comm (b ^ 2)] at h
  exact ⟨x, Nat.mul_right_cancel (Nat.pow_pos hb) h⟩

/-- If `a * b` is square, so is `a / gcd a b`. -/
private theorem split_sq {a b : ℕ} (ha : 0 < a) (h : a * b = z ^ 2) :
    ∃ x : ℕ, a = a.gcd b * x ^ 2 := by
  obtain ⟨u, v, hc, hu, hv⟩ := Nat.exists_coprime a b
  have h' : u * v * a.gcd b ^ 2 = z ^ 2 := by
    calc
      _ = u * a.gcd b * (v * a.gcd b) := by ring
      _ = _ := by rw [← hu, ← hv, h]
  obtain ⟨y, hy⟩ := cancel_sq (Nat.gcd_pos_of_pos_left b ha) h'
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hy
  exact ⟨x, by rw [mul_comm, ← hx]; exact hu⟩

private theorem overlap {a b r : ℕ} (hab : a.Coprime b) (has : a.Coprime s) :
    a.gcd (b * (a + r * s)) ∣ r := by
  have h := ((hab.of_dvd_left (Nat.gcd_dvd_left a (b * (a + r * s)))).dvd_of_dvd_mul_left
    (Nat.gcd_dvd_right _ _))
  exact (has.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left _ _)).mpr h)

private theorem sq_mod_three (x : ℕ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> decide

private theorem sq_mod_four (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

private theorem split_m (hs : 0 < s) (hl : 2 * s < m) (hc : m.Coprime s) (h : F m s = z ^ 2) :
    (∃ a : ℕ, m = a ^ 2) ∨ (∃ u : ℕ, m = 2 * u ^ 2) := by
  have hd := overlap (r := 4) (hc.mul_right (Nat.coprime_self_add_right.mpr hc)) hc
  have h' : m * (s * (m + s) * (m + 4 * s)) = z ^ 2 := by rw [← h, F]; ring
  obtain ⟨u, hu⟩ := split_sq (by omega : 0 < m) h'
  generalize m.gcd (s * (m + s) * (m + 4 * s)) = g at hd hu
  have : g = 1 ∨ g = 2 ∨ g = 4 := by
    have h1 := Nat.le_of_dvd (by decide : 0 < 4) hd
    have h2 : g ≠ 3 := by rintro rfl; exact (by decide : ¬3 ∣ 4) hd
    have h3 : g ≠ 0 := by rintro rfl; exact (by decide : ¬0 ∣ 4) hd
    omega
  rcases this with rfl | rfl | rfl
  · exact .inl ⟨u, by simpa using hu⟩
  · exact .inr ⟨u, hu⟩
  · exact .inl ⟨2 * u, by rw [mul_pow]; exact hu⟩

private theorem split_sum (hs : 0 < s) (hc : m.Coprime s) (h : F m s = z ^ 2) :
    (∃ b : ℕ, m + s = b ^ 2) ∨ (∃ b : ℕ, m + s = 3 * b ^ 2) := by
  have hc' := Nat.coprime_add_self_left.mpr hc
  have hd := overlap (r := 3) ((Nat.coprime_self_add_right.mpr hc).symm.mul_right hc') hc'
  rw [show m + s + 3 * s = m + 4 * s by ring] at hd
  have h' : (m + s) * (m * s * (m + 4 * s)) = z ^ 2 := by rw [← h, F]; ring
  obtain ⟨b, hb⟩ := split_sq (by omega : 0 < m + s) h'
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with he | he <;> rw [he] at hb
  · exact .inl ⟨b, by simpa using hb⟩
  · exact .inr ⟨b, hb⟩

private theorem split_all (hs : 0 < s) (hl : 2 * s < m) (hc : m.Coprime s) (h : F m s = z ^ 2) :
    (∃ a v b c : ℕ, m = a ^ 2 ∧ s = v ^ 2 ∧ m + s = b ^ 2 ∧ m + 4 * s = c ^ 2) ∨
    (∃ u v b c : ℕ, m = 2 * u ^ 2 ∧ s = v ^ 2 ∧ m + s = 3 * b ^ 2 ∧ m + 4 * s = 6 * c ^ 2) := by
  have hc' : s.Coprime (m * (m + s) * (m + 4 * s)) :=
    (hc.symm.mul_right (Nat.coprime_add_self_left.mpr hc).symm).mul_right
      ((Nat.coprime_add_mul_right_left _ _ 4).mpr hc).symm
  have h' : s * (m * (m + s) * (m + 4 * s)) = z ^ 2 := by rw [← h, F]; ring
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc'.gcd_eq_one) h'
  have hm := split_m hs hl hc h
  have hb := split_sum hs hc h
  unfold F at h
  rcases hm with ⟨a, ha⟩ | ⟨u, hu⟩
  · obtain ⟨b, hb⟩ := hb.resolve_right (by
      rintro ⟨b, hb⟩
      have hi := sq_mod_three a
      have hj := sq_mod_three v
      have hg := Nat.dvd_gcd (by omega : 3 ∣ m) (by omega : 3 ∣ s)
      rw [hc.gcd_eq_one] at hg
      omega)
    have hp : 0 < a * v * b := by
      have hn : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
      have hv' : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega)
      have hb' : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
      exact Nat.mul_pos (Nat.mul_pos hn hv') hb'
    have he : (m + 4 * s) * (a * v * b) ^ 2 = z ^ 2 := by
      rw [← h, hb, ha, hv]; ring
    obtain ⟨c, hc⟩ := cancel_sq hp he
    exact .inl ⟨a, v, b, c, ha, hv, hb, hc⟩
  · have hn : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
    have hv' : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega)
    rcases hb with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hb' : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
      have he : (u ^ 2 + 2 * v ^ 2) * (2 * u * v * b) ^ 2 = z ^ 2 := by
        rw [← h, hb, hu, hv]; ring
      obtain ⟨c, he⟩ := cancel_sq
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hn) hv') hb') he
      have hi := sq_mod_four u
      have hj := sq_mod_four c
      have hg := Nat.dvd_gcd (by omega : 2 ∣ m) (by omega : 2 ∣ s)
      rw [hc.gcd_eq_one] at hg
      omega
    · have hb' : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
      have he : (6 * (m + 4 * s)) * (u * v * b) ^ 2 = z ^ 2 := by
        rw [← h, hb, hu, hv]; ring
      obtain ⟨w, hw⟩ := cancel_sq (Nat.mul_pos (Nat.mul_pos hn hv') hb') he
      have hw2 := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ w ^ 2 from
        hw ▸ dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _)
      have hw3 := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ w ^ 2 from
        hw ▸ dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _)
      obtain ⟨c, rfl⟩ := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hw2 hw3
      rw [mul_pow] at hw
      exact .inr ⟨u, v, b, c, hu, hv, hb, by norm_num at hw; omega⟩

/-- The two right triangles with common leg `a` produce another square
product, this time with first coordinate `a + c`. -/
private theorem step {a b c w : ℕ} (ha : 0 < a) (hw : 0 < w)
    (hb : b ^ 2 = a ^ 2 + w ^ 2) (hc : c ^ 2 = a ^ 2 + 4 * w ^ 2) :
    ∃ s y, 0 < s ∧ 2 * s < a + c ∧ F (a + c) s = y ^ 2 := by
  have hba : a < b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (hb.symm ▸ Nat.lt_add_of_pos_right (Nat.pow_pos hw))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hba.le
  have ht : 0 < t := by omega
  have hl : a + 2 * t < c := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith [Nat.mul_pos ha ht]
  have h₁ : t * (a + (a + t)) = w ^ 2 := by nlinarith
  have h₂ : (a + c + 4 * t) * (a + (a + t)) = (a + c) * (a + t + c) := by nlinarith
  have he : F (a + c) t * (a + (a + t)) ^ 2 = (w * (a + c) * (a + t + c)) ^ 2 := by
    calc
      _ = (a + c) * (a + t + c) * (t * (a + (a + t))) *
        ((a + c + 4 * t) * (a + (a + t))) := by unfold F; ring
      _ = _ := by rw [h₁, h₂]; ring
  obtain ⟨y, hy⟩ := cancel_sq (by omega : 0 < a + (a + t)) he
  exact ⟨t, y, ht, by omega, hy⟩

private theorem pure {a b c v : ℕ} (hs : 0 < s) (hl : 2 * s < m)
    (ha : m = a ^ 2) (hv : s = v ^ 2) (hb : m + s = b ^ 2) (hc : m + 4 * s = c ^ 2) :
    ∃ m' s' y, m' < m ∧ 0 < s' ∧ 2 * s' < m' ∧ F m' s' = y ^ 2 := by
  have hp : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hv' : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega)
  have ha3 : 3 ≤ a := by
    by_contra! h
    have h' : a ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left (by omega) _
    have h'' : 2 < b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by
      have : m ≠ 3 := by have := sq_mod_four a; omega
      omega)
    have : 3 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h'' _
    omega
  have hca : c < 2 * a := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith
  have ham : a + c < m := by nlinarith
  obtain ⟨s', y, hs', hl', hy⟩ := step (b := b) (c := c) hp hv' (by omega) (by omega)
  exact ⟨a + c, s', y, ham, hs', hl', hy⟩

private theorem minors {a e x y z t l r : ℕ} (ha : a + y * t = x * z)
    (he : e + x * t = y * z) (h₁ : y ^ 2 = x ^ 2 + l) (h₂ : z ^ 2 = t ^ 2 + r) :
    e ^ 2 = a ^ 2 + l * r := by
  have h : (y * z) ^ 2 + (x * t) ^ 2 = (x * z) ^ 2 + (y * t) ^ 2 + l * r := by
    simp only [mul_pow, h₁, h₂]
    ring
  have h₃ : (y * z) ^ 2 + (x * t) ^ 2 = e ^ 2 + 2 * (y * z) * (x * t) := by
    rw [← he]; ring
  have h₄ : (x * z) ^ 2 + (y * t) ^ 2 = a ^ 2 + 2 * (x * z) * (y * t) := by
    rw [← ha]; ring
  rw [h₃, h₄, show 2 * (y * z) * (x * t) = 2 * (x * z) * (y * t) by ring] at h
  omega

private theorem mixed {u b c v : ℕ} (hl : 2 * s < m)
    (hu : m = 2 * u ^ 2) (hv : s = v ^ 2) (hb : m + s = 3 * b ^ 2)
    (hc : m + 4 * s = 6 * c ^ 2) :
    ∃ m' s' y, m' < m ∧ 0 < s' ∧ 2 * s' < m' ∧ F m' s' = y ^ 2 := by
  have lt_sq := fun {a b : ℕ} => (Nat.pow_lt_pow_iff_left (a := a) (b := b)
    (by decide : 2 ≠ 0)).mp
  have hvc : v < c := lt_sq (by omega)
  have hcb : c < b := lt_sq (by omega)
  have hbu : b < u := lt_sq (by omega)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show v ^ 2 ≤ c ^ 2 by omega)
  have hw' : 0 < w := by omega
  have hbc : b ^ 2 = c ^ 2 + w := by omega
  have hub : u ^ 2 = b ^ 2 + w := by omega
  have h : (b * c) ^ 2 = (u * v) ^ 2 + 2 * w ^ 2 := by
    rw [mul_pow, mul_pow, hub, hbc, hw]; ring
  have hp : u * v < b * c := lt_sq (by
    rw [h]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) (Nat.pow_pos hw')))
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hp.le
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (Nat.mul_le_mul hbu.le hvc.le)
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le'
    (Nat.mul_le_mul (hcb.trans hbu).le (hvc.trans hcb).le)
  have he' : e ^ 2 = a ^ 2 + w ^ 2 := by
    rw [minors ha.symm he.symm hub hw, sq w]
  have ha' : a + u * v = c * b := by rw [mul_comm c b, ha]
  have hf' : f ^ 2 = a ^ 2 + 4 * w ^ 2 := by
    rw [minors ha' hf.symm (by omega : u ^ 2 = c ^ 2 + 2 * w)
      (by omega : b ^ 2 = v ^ 2 + 2 * w)]
    ring
  have hlt : a + f < m := by
    have h₁ : b * c ≤ u ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hbu.le (hcb.trans hbu).le
    have h₂ : u * b < u ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left hbu (by omega)
    omega
  obtain ⟨s', y, hs', hl', hy⟩ := step (by omega : 0 < a) hw' he' hf'
  exact ⟨a + f, s', y, hlt, hs', hl', hy⟩

private theorem no_square (hs : 0 < s) (hl : 2 * s < m) (h : F m s = z ^ 2) : False := by
  induction m using Nat.strong_induction_on generalizing s z with
  | h m ih =>
    by_cases hc : m.Coprime s
    · rcases split_all hs hl hc h with ⟨a, v, b, c, ha, hv, hb, hc⟩ | ⟨u, v, b, c, hu, hv, hb, hc⟩
      · obtain ⟨m', s', y, hm', hs', hl', hy⟩ := pure hs hl ha hv hb hc
        exact ih m' hm' hs' hl' hy
      · obtain ⟨m', s', y, hm', hs', hl', hy⟩ := mixed hl hu hv hb hc
        exact ih m' hm' hs' hl' hy
    · obtain ⟨g, a, b, hg, hab, rfl, rfl⟩ :=
        Nat.exists_coprime' (Nat.gcd_pos_of_pos_right m hs)
      have hg' : 1 < g := by
        have : g ≠ 1 := by rintro rfl; simp [hab] at hc
        omega
      have he : F a b * (g ^ 2) ^ 2 = z ^ 2 := by rw [← h, F, F]; ring
      obtain ⟨y, hy⟩ := cancel_sq (Nat.pow_pos hg) he
      have hb := (Nat.mul_pos_iff_of_pos_right hg).mp hs
      rw [← mul_assoc] at hl
      have hba := Nat.lt_of_mul_lt_mul_right hl
      have ha : a < a * g := by
        simpa using Nat.mul_lt_mul_of_pos_left hg' (by omega : 0 < a)
      exact ih a ha hb hba hy

end SquareDescent

open SquareDescent in
/-- A four-term progression of positive integers with positive difference
cannot have square product, even without assuming primitivity. -/
theorem apProd_four_ne_sq {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (q : ℕ) :
    apProd n d 4 ≠ q ^ 2 := by
  intro h
  apply no_square (m := 2 * n + 6 * d) (z := 6 * q) hn (by omega)
  rw [mul_pow, ← h, apProd_four, F]; ring

theorem four_square : PrimeObstruction 4 2 := by
  intro n d hn hd _
  exact apProd_four_ne_sq hn hd

end Erdos672
