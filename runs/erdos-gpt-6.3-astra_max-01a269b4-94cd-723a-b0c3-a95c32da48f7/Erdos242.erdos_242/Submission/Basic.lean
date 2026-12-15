import FormalConjecturesUtil

/-!
# Reduction of the distinct-denominator problem

We give two sufficient parametrizations. All inequalities needed to get
*distinct* denominators are included.
-/

namespace Erdos242

def Sol (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

namespace Sol

variable {n x y z : ℕ}

private theorem orderPair (hx : 0 < x) (hz : 0 < z) (hxy : x < y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (h : (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) : Sol n := by
  rcases lt_or_gt_of_ne hxz with h₁ | h₁
  · rcases lt_or_gt_of_ne hyz with h₂ | h₂
    · exact ⟨x, y, z, hx, hxy, h₂, h⟩
    · refine ⟨x, z, y, hx, h₁, h₂, ?_⟩
      rw [h]; ring
  · refine ⟨z, x, y, hz, h₁, hxy, ?_⟩
    rw [h]; ring

theorem of_eq (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : 4 * x * y * z = n * (x*y + x*z + y*z)) : Sol n := by
  have hh : (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
    have H : (4 : ℚ) * x * y * z = n * ((x : ℚ)*y + x*z + y*z) := by exact_mod_cast h
    field_simp
    linear_combination H
  rcases lt_or_gt_of_ne hxy with h₁ | h₁
  · exact orderPair hx hz h₁ hxz hyz hh
  · apply orderPair hy hz h₁ hyz hxz
    rw [hh]; ring

theorem scale (h : Sol n) {k : ℕ} (hk : 0 < k) (_hn : 0 < n) : Sol (n * k) := by
  obtain ⟨a,b,c,ha,hab,hbc,he⟩ := h
  have ha' : 0 < a := ha
  have hb : 0 < b := ha'.trans hab
  have hc : 0 < c := hb.trans hbc
  refine ⟨a*k, b*k, c*k, Nat.mul_pos ha' hk, Nat.mul_lt_mul_of_pos_right hab hk,
    Nat.mul_lt_mul_of_pos_right hbc hk, ?_⟩
  push_cast
  simp only [div_mul_eq_div_div, he, add_div]

private theorem prod_bounds {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    a ≤ a*b*d ∧ b ≤ a*b*d := by
  have ht : a*b ≤ a*b*d := Nat.le_mul_of_pos_right _ hd
  exact ⟨(Nat.le_mul_of_pos_right _ hb).trans ht, (Nat.le_mul_of_pos_left _ ha).trans ht⟩

private theorem typeI_lt {p a b c d e : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (H : 4*a*b*d = p*e + 1) (J : a+b = c*e) : c < p*a := by
  obtain ⟨ha',hb'⟩ := prod_bounds ha hb hd
  have hpos : 0 < a*b*d := by positivity
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le e)
  have h := Nat.le_mul_of_pos_right (a*b*d) ha
  nlinarith only [h, hpos, ha', hb', J, congrArg (· * a) H]

/-- Type I: only the third denominator has to contain the factor `p`. -/
theorem typeI {p a b c d e : ℕ} (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 1 < e)
    (H : 4*a*b*d = p*e + 1) (J : a+b = c*e) : Sol p := by
  have hab : a ≠ b := by
    rintro rfl
    have h1 : e ∣ 1 := by
      apply (Nat.dvd_add_right (dvd_mul_left e p)).mp
      rw [← H, show 4*a*a*d = (2*a*d)*(a+a) by ring, J]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact he.ne' (Nat.eq_one_of_dvd_one h1)
  have hxy : a*c*d ≠ b*c*d := by
    exact fun h ↦ hab (mul_right_cancel₀ hc.ne' (mul_right_cancel₀ hd.ne' h))
  have hx : a*c*d < p*a*b*d := by
    rw [show p*a*b*d = a*(p*b)*d by ring]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
      (typeI_lt hb ha hd (by rw [← H]; ring) (by rw [← J,add_comm])) ha) hd
  have hy : b*c*d < p*a*b*d := by
    rw [show p*a*b*d = b*(p*a)*d by ring]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
      (typeI_lt ha hb hd H J) hb) hd
  apply of_eq (x := a*c*d) (y := b*c*d) (z := p*a*b*d) hp (by positivity) (by positivity) (by positivity) hxy hx.ne hy.ne
  calc
    _ = p*a*b*c*d^2 * ((4*a*b*d)*c) := by ring
    _ = _ := by rw [H, show (p*e+1)*c = p*(c*e)+c by ring, ← J]; ring

/-- Type II: the second and third denominators contain the factor `p`. -/
theorem typeII {p a b c d e : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 1 < e) (hne : e ≠ p)
    (H : 4*a*b*d = p + e) (J : a+b = c*e) : Sol p := by
  have hab : a ≠ b := by
    rintro rfl
    have h1 : e ∣ p := by
      apply (Nat.dvd_add_left (dvd_refl e)).mp
      rw [← H, show 4*a*a*d = (2*a*d)*(a+a) by ring, J]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact (hp.eq_one_or_self_of_dvd _ h1).elim he.ne' hne
  have hlt : a*b*d < p := by
    obtain ⟨ha',hb'⟩ := prod_bounds ha hb hd
    have ht : e ≤ c*e := Nat.le_mul_of_pos_left e hc
    nlinarith only [ha, ha', hb', ht, H, J]
  have hx : a*b*d < p*a*c*d := hlt.trans_le (by
    rw [mul_assoc p, mul_assoc p]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have hy : a*b*d < p*b*c*d := hlt.trans_le (by
    rw [mul_assoc p, mul_assoc p]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have hne' : p*a*c*d ≠ p*b*c*d := fun h ↦ hab (mul_left_cancel₀ hp.ne_zero
    (mul_right_cancel₀ hc.ne' (mul_right_cancel₀ hd.ne' h)))
  have hp' := hp.pos
  apply of_eq (x := a*b*d) (y := p*a*c*d) (z := p*b*c*d) hp.pos (by positivity) (by positivity) (by positivity) hx.ne hy.ne hne'
  calc
    _ = p^2*a*b*c*d^2 * ((4*a*b*d)*c) := by ring
    _ = _ := by rw [H, show (p+e)*c = p*c+c*e by ring, ← J]; ring

private theorem evenCase (k : ℕ) (hk : 1 < k) : Sol (2 * k) := by
  have : k + 1 < k * (k + 1) := by nlinarith
  apply of_eq (x := k) (y := k+1) (z := k*(k+1)) (by omega) (by omega)
    (by omega) (by positivity) (by omega) (by omega) this.ne
  ring

private theorem modFourCase {p : ℕ} (h : p % 4 = 3) : Sol p := by
  let x := p/4 + 1
  have hx : 4*x = p+1 := by unfold x; omega
  have hp : 2 < p := by omega
  have hx' : 0 < x := by omega
  have hxy : x < x*p+1 := by nlinarith
  have hy : 1 < x*p := by nlinarith
  have hyz : x*p+1 < x*p*(x*p+1) := by nlinarith
  apply of_eq (x := x) (y := x*p+1) (z := x*p*(x*p+1)) (by omega) hx'
    (by positivity) (by positivity) hxy.ne (hxy.trans hyz).ne hyz.ne
  rw [hx]; ring

private theorem modThreeCase {p : ℕ} (hp : 2 < p) (h : p % 3 = 2) : Sol p := by
  let x := p/3+1
  have hx : 3*x = p+1 := by unfold x; omega
  have hx' : 1 < x := by omega
  have hyz : p < x*p := by nlinarith
  apply of_eq (x := x) (y := p) (z := x*p) (by omega) (by omega) (by omega)
    (by positivity) (by omega) (by omega) hyz.ne
  calc
    _ = p*x*p * (3*x + x) := by ring
    _ = _ := by rw [hx]; ring

theorem of_prime_case (h : ∀ p : ℕ, p.Prime → p % 24 = 1 → Sol p)
    (n : ℕ) (hn : 2 < n) : Sol n := by
  by_cases hn2 : n % 2 = 0
  · have hn' : n = 2 * (n/2) := by omega
    rw [hn']; exact evenCase _ (by omega)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 < p := by
    obtain h1 | h1 := hp.two_le.eq_or_lt
    · have h2 : 2 ∣ n := h1.symm ▸ (show p ∣ n from Nat.minFac_dvd n)
      omega
    · exact h1
  obtain ⟨k,hk⟩ : p ∣ n := Nat.minFac_dvd n
  have hk' : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hk; omega)
  suffices hpSol : Sol p by rw [hk]; exact hpSol.scale hk' hp.pos
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  by_cases h3 : p % 4 = 3
  · exact modFourCase h3
  by_cases h5 : p % 8 = 5
  · exact typeII (a := 1) (b := 2) (c := 1) (d := p/8+1) (e := 3) hp
      (by decide) (by decide) (by decide) (by omega) (by decide) (by omega) (by omega) (by decide)
  by_cases h2 : p % 3 = 2
  · exact modThreeCase hp2 h2
  have h0 : ¬ 3 ∣ p := fun hd ↦ (hp.eq_one_or_self_of_dvd _ hd).elim (by decide) (by omega)
  exact h p hp (by omega)

end Sol
end Erdos242
