import FormalConjecturesUtil

/-! Complete rational point classification for y² = x(x² + 2x − 3),
with product-four and four-squares-in-AP consequences.
This file is self-contained apart from FormalConjecturesUtil. -/


/- Section: Squareclasses. -/

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

/- Squareclasses for the two rational cubic curves in the 2-isogeny descent. -/

namespace Erdos672.SquareDescent

private lemma signed_squarefree (t : ℤ) (ht : t ≠ 0) :
    ∃ d r : ℤ, Squarefree d ∧ d ≠ 0 ∧ r ≠ 0 ∧ t = d * r ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, hsf⟩ :=
    Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr ht)
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  rcases (Int.natAbs_eq_iff.mp hab.symm) with h | h
  · refine ⟨a, b, Int.squarefree_natCast.mpr hsf, by positivity, hb', ?_⟩
    push_cast at h
    nlinarith [h]
  · refine ⟨-(a : ℤ), b, ?_, neg_ne_zero.mpr (by exact_mod_cast ha.ne'), hb', ?_⟩
    · apply Int.squarefree_natAbs.mp
      simpa using hsf
    · push_cast at h
      nlinarith [h]

private lemma squarefree_of_square_product {d P : ℤ} (hd : Squarefree d)
    (h : IsSquare (d * P)) : d ∣ P := by
  obtain ⟨w, hw⟩ := h
  have hdw : d ∣ w := hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0) |>.mp
    (by rw [pow_two, ← hw]; exact dvd_mul_right _ _)
  obtain ⟨k, rfl⟩ := hdw
  refine ⟨k ^ 2, ?_⟩
  apply mul_left_cancel₀ hd.ne_zero
  calc
    d * P = (d * k) * (d * k) := hw
    _ = d * (d * k ^ 2) := by ring

private lemma kernel_divides_prime {n e A B d : ℤ} (q k : ℕ) (hq : q.Prime)
    (hc : IsCoprime n e) (hB : B = (q : ℤ) ^ k ∨ B = -(q : ℤ) ^ k)
    (hd : Squarefree d) (ht : d ∣ n * e)
    (hP : d ∣ n ^ 2 + A * n * e + B * e ^ 2) : d.natAbs = 1 ∨ d.natAbs = q := by
  have hpr : ∀ p : ℕ, p.Prime → p ∣ d.natAbs → p = q := by
    intro p hp hpd
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpd' : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
    have hpP := hpd'.trans hP
    have hpne := hp'.dvd_or_dvd (hpd'.trans ht)
    have hpn : (p : ℤ) ∣ n := by
      rcases hpne with hn | he
      · exact hn
      · apply hp'.dvd_of_dvd_pow (n := 2)
        have hlast : (p : ℤ) ∣ B * e ^ 2 :=
          (he.pow (by decide : 2 ≠ 0)).mul_left B
        exact (dvd_add_left (he.mul_left (A * n))).mp ((dvd_add_left hlast).mp hpP)
    have hpe : ¬ (p : ℤ) ∣ e := by
      intro he
      exact hp'.not_isUnit (hc.isUnit_of_dvd' hpn he)
    have hpB : (p : ℤ) ∣ B := by
      have hsum : (p : ℤ) ∣ n ^ 2 + A * n * e :=
        dvd_add (hpn.pow (by decide : 2 ≠ 0)) ((hpn.mul_left A).mul_right e)
      have := (dvd_add_right hsum).mp hpP
      exact (hp'.dvd_or_dvd this).resolve_right (fun h => hpe (hp'.dvd_of_dvd_pow h))
    have hpq : p ∣ q ^ k := by
      rcases hB with rfl | rfl
      · exact_mod_cast hpB
      · have hpB' : (p : ℤ) ∣ (q : ℤ) ^ k := Int.dvd_neg.mp hpB
        exact_mod_cast hpB'
    exact (Nat.dvd_prime hq).mp
      (hp.dvd_of_dvd_pow hpq) |>.resolve_left hp.ne_one
  have hsf : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hd
  have hdq : d.natAbs ∣ q := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    apply (Nat.prod_primeFactors_dvd_iff hq.ne_zero).mpr
    intro p hp
    have hmem := Nat.mem_primeFactors.mp hp
    have : p = q := hpr p hmem.1 hmem.2.1
    subst p
    simp [hq]
  exact (hq.eq_one_or_self_of_dvd _ hdq)

/-- The common squarefree-kernel step for either sign of the constant coefficient. -/
private lemma prime_squareclasses (A B : ℤ) (q k : ℕ) (hq : q.Prime)
    (hB : B = (q : ℤ) ^ k ∨ B = -(q : ℤ) ^ k)
    (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + (A : ℚ) * u + B)) :
    ∃ d : ℤ, (d = 1 ∨ d = -1 ∨ d = q ∨ d = -(q : ℤ)) ∧
      ∃ s : ℚ, u = d * s ^ 2 := by
  let n : ℤ := u.num
  let e : ℤ := u.den
  have he : e ≠ 0 := by dsimp [e]; exact_mod_cast u.den_ne_zero
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he
  have hn : (n : ℚ) = u * e := by
    have := u.num_div_den
    dsimp [n, e]
    exact (div_eq_iff (by exact_mod_cast u.den_ne_zero)).mp this
  have hne : n * e ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hu) he
  obtain ⟨d, r, hd, hd0, hr, htr⟩ := signed_squarefree (n * e) hne
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  let P : ℤ := n ^ 2 + A * n * e + B * e ^ 2
  have hQ : (v * (e : ℚ) ^ 2) ^ 2 = ((n * e : ℤ) : ℚ) * (P : ℚ) := by
    dsimp [P]
    push_cast
    rw [hn]
    linear_combination (e : ℚ) ^ 4 * h
  have htrq : ((n * e : ℤ) : ℚ) = (d : ℚ) * (r : ℚ) ^ 2 := by
    exact_mod_cast htr
  have hs : IsSquare ((d * P : ℤ) : ℚ) := by
    refine ⟨v * (e : ℚ) ^ 2 / r, ?_⟩
    rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hrq)]
    push_cast
    calc
      (d : ℚ) * P * (r : ℚ) ^ 2 = ((n * e : ℤ) : ℚ) * P := by rw [htrq]; ring
      _ = (v * (e : ℚ) ^ 2) ^ 2 := hQ.symm
  have hP : d ∣ P := squarefree_of_square_product hd (Rat.isSquare_intCast_iff.mp hs)
  have hc : IsCoprime n e := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa [n, e] using u.reduced)
  have hdabs := kernel_divides_prime q k hq hc hB hd ⟨r ^ 2, htr⟩ hP
  have hdval : d = 1 ∨ d = -1 ∨ d = q ∨ d = -(q : ℤ) := by
    rcases hdabs with h | h <;> rcases Int.natAbs_eq_iff.mp h with h | h <;>
      norm_num at h <;> omega
  refine ⟨d, hdval, r / e, ?_⟩
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 heq)]
  calc
    u * (e : ℚ) ^ 2 = ((n * e : ℤ) : ℚ) := by push_cast; rw [hn]; ring
    _ = (d : ℚ) * (r : ℚ) ^ 2 := htrq

private lemma quartic_of_squareclass (A B C d : ℤ) (hd : d ≠ 0) (hBC : B = d * C)
    (u v s : ℚ) (hu : u ≠ 0) (hs : u = d * s ^ 2)
    (h : v ^ 2 = u * (u ^ 2 + (A : ℚ) * u + B)) :
    ∃ M e N : ℤ, IsCoprime M e ∧
      N ^ 2 = d * M ^ 4 + A * M ^ 2 * e ^ 2 + C * e ^ 4 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hs0 : s ≠ 0 := by intro h0; simp [h0] at hs; exact hu hs
  have hq : (v / ((d : ℚ) * s)) ^ 2 = d * s ^ 4 + A * s ^ 2 + C := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hdq hs0))]
    rw [hs, hBC] at h
    push_cast at h
    linear_combination h
  let M : ℤ := s.num
  let e : ℤ := s.den
  have he : (e : ℚ) ≠ 0 := by dsimp [e]; exact_mod_cast s.den_ne_zero
  have hM : (M : ℚ) = s * e := by
    exact (div_eq_iff he).mp s.num_div_den
  have hsq : IsSquare ((d * M ^ 4 + A * M ^ 2 * e ^ 2 + C * e ^ 4 : ℤ) : ℚ) := by
    refine ⟨v / ((d : ℚ) * s) * (e : ℚ) ^ 2, ?_⟩
    rw [← pow_two, mul_pow, hq]
    push_cast
    rw [hM]
    ring
  obtain ⟨N, hN⟩ := Rat.isSquare_intCast_iff.mp hsq
  refine ⟨M, e, N, ?_, by simpa [pow_two] using hN.symm⟩
  apply Int.isCoprime_iff_nat_coprime.mpr
  simpa [M, e] using s.reduced

/-- The four squareclasses on the original curve. -/
theorem squareclasses (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + 2 * u - 3)) :
    ∃ d : ℤ, (d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3) ∧
      ∃ s : ℚ, u = d * s ^ 2 := by
  exact prime_squareclasses 2 (-3) 3 1 Nat.prime_three (by norm_num)
    u v hu (by simpa [sub_eq_add_neg] using h)

private lemma quartic_mod16 : ∀ M e N : ZMod 16,
    N ^ 2 = 2 * M ^ 4 - 4 * M ^ 2 * e ^ 2 + 8 * e ^ 4 →
    M ^ 4 = 0 ∧ e ^ 4 = 0 := by decide +kernel

/-- The nontrivial candidate squareclass on the isogenous curve is impossible. -/
theorem no_two_quartic (M e N : ℤ) (hc : IsCoprime M e)
    (h : N ^ 2 = 2 * M ^ 4 - 4 * M ^ 2 * e ^ 2 + 8 * e ^ 4) : False := by
  have hm : (N : ZMod 16) ^ 2 =
      2 * (M : ZMod 16) ^ 4 - 4 * (M : ZMod 16) ^ 2 * (e : ZMod 16) ^ 2 +
        8 * (e : ZMod 16) ^ 4 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 16)) h
    push_cast at hh
    exact hh
  obtain ⟨hM, he⟩ := quartic_mod16 M e N hm
  have hM16 : (16 : ℤ) ∣ M ^ 4 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (M ^ 4) 16).mp
    simpa using hM
  have he16 : (16 : ℤ) ∣ e ^ 4 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 4) 16).mp
    simpa using he
  have hp : Prime (2 : ℤ) := by norm_num
  have hM2 : (2 : ℤ) ∣ M := hp.dvd_of_dvd_pow ((by norm_num : (2 : ℤ) ∣ 16).trans hM16)
  have he2 : (2 : ℤ) ∣ e := hp.dvd_of_dvd_pow ((by norm_num : (2 : ℤ) ∣ 16).trans he16)
  exact hp.not_isUnit (hc.isUnit_of_dvd' hM2 he2)

/-- Every nonzero first coordinate on the isogenous curve is a rational square. -/
theorem dual_squareclass (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 - 4 * u + 16)) : ∃ s : ℚ, u = s ^ 2 := by
  have hpos : 0 < u := by
    have hquad : 0 < u ^ 2 - 4 * u + 16 := by nlinarith [sq_nonneg (u - 2)]
    have : 0 ≤ u := nonneg_of_mul_nonneg_left (h ▸ sq_nonneg v) hquad
    exact lt_of_le_of_ne this (Ne.symm hu)
  have h' : v ^ 2 = u * (u ^ 2 + ((-4 : ℤ) : ℚ) * u + ((16 : ℤ) : ℚ)) := by
    simpa [sub_eq_add_neg] using h
  obtain ⟨d, hd, s, hs⟩ := prime_squareclasses (-4) 16 2 4 Nat.prime_two
    (by norm_num) u v hu h'
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨s, by simpa using hs⟩
  · norm_num at hs
    nlinarith [sq_nonneg s]
  · obtain ⟨M, e, N, hc, hN⟩ := quartic_of_squareclass (-4) 16 8 2
      (by norm_num) (by norm_num) u v s hu hs h'
    exact (no_two_quartic M e N hc (by nlinarith [hN])).elim
  · norm_num at hs
    nlinarith [sq_nonneg s]

end Erdos672.SquareDescent

/- Section: Algebra. -/

/- Explicit two-isogeny maps and the rational product-four transformation. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Erdos672.SquareDescent

/-- Original cubic. -/
def OnCurve (x y : ℚ) : Prop := y ^ 2 = x * (x ^ 2 + 2 * x - 3)
/-- Isogenous cubic. -/
def OnDual (X Y : ℚ) : Prop := Y ^ 2 = X * (X ^ 2 - 4 * X + 16)
/-- First coordinate of duplication. -/
def duplication (x : ℚ) : ℚ := (x ^ 2 + 3) ^ 2 / (4 * x * (x ^ 2 + 2 * x - 3))
/-- First coordinate of the dual isogeny. -/
def dual (X : ℚ) : ℚ := (X - 4 + 16 / X) / 4

/-- A square first coordinate lifts through the dual isogeny. -/
theorem lift_to_dual (u v s : ℚ) (hu : u ≠ 0) (h : OnCurve u v) (hs : u = s ^ 2) :
    ∃ U V : ℚ, U ≠ 0 ∧ OnDual U V ∧ dual U = u := by
  have hs0 : s ≠ 0 := by intro hz; simp [hz] at hs; exact hu hs
  let t := v / s
  have ht : t ^ 2 = u ^ 2 + 2 * u - 3 := by
    dsimp [t]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0)]
    dsimp [OnCurve] at h
    nlinarith [h]
  let U := 2 * u + 2 + 2 * t
  have hU : U ^ 2 - (4 * u + 4) * U + 16 = 0 := by
    dsimp [U]
    nlinarith [ht]
  have hU0 : U ≠ 0 := by intro hz; rw [hz] at hU; norm_num at hU
  refine ⟨U, 2 * s * U, hU0, ?_, ?_⟩
  · dsimp [OnDual]
    have he : U ^ 2 - 4 * U + 16 = 4 * u * U := by nlinarith [hU]
    rw [he, hs]
    ring
  · dsimp [dual]
    field_simp
    nlinarith [hU]

/-- A square first coordinate on the isogenous curve lifts to the original curve. -/
theorem lift_from_dual (U V s : ℚ) (hU : U ≠ 0) (h : OnDual U V) (hs : U = s ^ 2) :
    ∃ x y : ℚ, x ≠ 0 ∧ x ^ 2 + 2 * x - 3 ≠ 0 ∧ OnCurve x y ∧
      x + 2 - 3 / x = U := by
  have hs0 : s ≠ 0 := by intro hz; simp [hz] at hs; exact hU hs
  let t := V / s
  have ht : t ^ 2 = U ^ 2 - 4 * U + 16 := by
    dsimp [t]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0)]
    dsimp [OnDual] at h
    nlinarith [h]
  let x := (U - 2 + t) / 2
  have hx : x ^ 2 + (2 - U) * x - 3 = 0 := by
    dsimp [x]
    nlinarith [ht]
  have hx0 : x ≠ 0 := by intro hz; rw [hz] at hx; norm_num at hx
  have he : x ^ 2 + 2 * x - 3 = U * x := by nlinarith [hx]
  refine ⟨x, s * x, hx0, by rw [he]; exact mul_ne_zero hU hx0, ?_, ?_⟩
  · dsimp [OnCurve]
    rw [he, hs]
    ring
  · field_simp
    nlinarith [hx]

/-- Composing the two isogenies gives duplication. -/
theorem dual_compose (x : ℚ) (hx : x ≠ 0) (hq : x ^ 2 + 2 * x - 3 ≠ 0) :
    dual (x + 2 - 3 / x) = duplication x := by
  have he : x + 2 - 3 / x = (x ^ 2 + 2 * x - 3) / x := by field_simp
  rw [he]
  dsimp [dual, duplication]
  have hq' : x * (x + 2) - 3 ≠ 0 := by convert hq using 1 ; ring
  field_simp [hx, hq, hq']
  ; ring

/-- A nonzero square-coordinate point is a double of a rational point. -/
theorem square_coordinate_preimage (u v s : ℚ) (hu : u ≠ 0)
    (h : OnCurve u v) (hs : u = s ^ 2) :
    ∃ x y : ℚ, x ≠ 0 ∧ x ^ 2 + 2 * x - 3 ≠ 0 ∧ OnCurve x y ∧ duplication x = u := by
  obtain ⟨U, V, hU, hV, he⟩ := lift_to_dual u v s hu h hs
  obtain ⟨w, hw⟩ := dual_squareclass U V hU hV
  obtain ⟨x, y, hx, hq, hy, hphi⟩ := lift_from_dual U V w hU hV hw
  refine ⟨x, y, hx, hq, hy, ?_⟩
  rw [← dual_compose x hx hq, hphi, he]

private lemma chord_aux (a b x t m c : ℚ) (hxt : x ≠ t)
    (hP : (m * x + c) ^ 2 = x * (x ^ 2 + a * x + b))
    (hT : (m * t + c) ^ 2 = t * (t ^ 2 + a * t + b)) :
    let u := m ^ 2 - a - x - t
    (m * u + c) ^ 2 = u * (u ^ 2 + a * u + b) ∧ c ^ 2 = x * t * u := by
  have hS : x ^ 2 + x * t + t ^ 2 + (a - m ^ 2) * (x + t) + b - 2 * m * c = 0 := by
    apply (mul_eq_zero.mp (show (x - t) *
      (x ^ 2 + x * t + t ^ 2 + (a - m ^ 2) * (x + t) + b - 2 * m * c) = 0 by
        linear_combination -hP + hT)).resolve_left (sub_ne_zero.mpr hxt)
  have hC : c ^ 2 = x * t * (m ^ 2 - a - x - t) := by
    linear_combination hP + x * hS
  dsimp
  constructor
  · linear_combination hC - (m ^ 2 - a - x - t) * hS
  · exact hC

/-- Explicit chord translation, including the intercept squareclass identity. -/
theorem chord_translate (a b x y t z : ℚ) (hxt : x ≠ t)
    (hP : y ^ 2 = x * (x ^ 2 + a * x + b))
    (hT : z ^ 2 = t * (t ^ 2 + a * t + b)) :
    let m := (y - z) / (x - t)
    let u := m ^ 2 - a - x - t
    let v := -y + m * (x - u)
    v ^ 2 = u * (u ^ 2 + a * u + b) ∧
      ((x * z - t * y) / (x - t)) ^ 2 = x * t * u := by
  let m := (y - z) / (x - t)
  let c := (x * z - t * y) / (x - t)
  have hy : m * x + c = y := by dsimp [m, c]; field_simp [sub_ne_zero.mpr hxt]; ring
  have hz : m * t + c = z := by dsimp [m, c]; field_simp [sub_ne_zero.mpr hxt]; ring
  obtain ⟨hc, hs⟩ := chord_aux a b x t m c hxt (by rwa [hy]) (by rwa [hz])
  change (-y + m * (x - (m ^ 2 - a - x - t))) ^ 2 = _ ∧ c ^ 2 = _
  constructor
  · have hv : -y + m * (x - (m ^ 2 - a - x - t)) =
        -(m * (m ^ 2 - a - x - t) + c) := by linear_combination hy
    rw [hv, neg_sq]
    exact hc
  · exact hs

/-- Chord intercept formula for the squareclass of a translated point. -/
theorem chord_squareclass (a b x y t z : ℚ) (hx : x ≠ 0) (ht : t ≠ 0)
    (hxt : x ≠ t) (hP : y ^ 2 = x * (x ^ 2 + a * x + b))
    (hT : z ^ 2 = t * (t ^ 2 + a * t + b)) :
    ((y - z) / (x - t)) ^ 2 - a - x - t =
      ((x * z - t * y) / (x - t)) ^ 2 / (x * t) := by
  rw [eq_div_iff (mul_ne_zero hx ht)]
  have hh := (chord_translate a b x y t z hxt hP hT).2
  nlinarith [hh]

/-- Product-four equation maps to a point strictly to the right of 3. -/
theorem product_four_to_curve (n d q : ℚ) (hn : 0 < n) (hd : 0 < d)
    (h : q ^ 2 = n * (n + d) * (n + 2 * d) * (n + 3 * d)) :
    OnCurve (3 + 6 * d / n) (6 * q / n ^ 2) ∧ 3 < 3 + 6 * d / n := by
  constructor
  · dsimp [OnCurve]
    field_simp [ne_of_gt hn]
    linear_combination 36 * h
  · have : 0 < 6 * d / n := div_pos (by positivity) hn
    linarith

/-- Conditional reduction, not an assertion of the missing cubic exclusion. -/
theorem product_four_exclusion_of_cubic
    (H : ∀ x y : ℚ, OnCurve x y → x ≤ 3)
    (n d q : ℚ) (hn : 0 < n) (hd : 0 < d) :
    q ^ 2 ≠ n * (n + d) * (n + 2 * d) * (n + 3 * d) := by
  intro h
  obtain ⟨hc, hx⟩ := product_four_to_curve n d q hn hd h
  exact (not_lt_of_ge (H _ _ hc)) hx

end Erdos672.SquareDescent

/- Section: Valuation. -/

/- Two-adic descent estimates for duplication on the rational curve. -/

set_option maxHeartbeats 1000000

namespace Erdos672.SquareDescent

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma val_two : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
private lemma val_three : padicValRat 2 (3 : ℚ) = 0 := by
  norm_num [padicValRat, padicValInt, padicValNat.eq_zero_iff]
private lemma val_four : padicValRat 2 (4 : ℚ) = 2 := by
  have h := padicValRat.pow (p := 2) (2 : ℚ) (k := 2)
  norm_num [val_two] at h
  exact h

private lemma add_ne_zero_of_val_ne {a b : ℚ}
    (h : padicValRat 2 a ≠ padicValRat 2 b) : a + b ≠ 0 := by
  intro hab
  apply h
  rw [eq_neg_of_add_eq_zero_left hab, padicValRat.neg]

private lemma val_add_of_ne {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : padicValRat 2 a ≠ padicValRat 2 b) :
    padicValRat 2 (a + b) = min (padicValRat 2 a) (padicValRat 2 b) :=
  padicValRat.add_eq_min (add_ne_zero_of_val_ne h) ha hb h

/-- Exact duplication valuation away from the two-adic units. -/
theorem duplication_valuation (x : ℚ) (hx : x ≠ 0) (ht : padicValRat 2 x ≠ 0) :
    padicValRat 2 (duplication x) =
      min (2 * padicValRat 2 x) 0 - padicValRat 2 x - 2 := by
  have hn : x ^ 2 + 3 ≠ 0 := by positivity
  have hm : x - 1 ≠ 0 := by
    rw [sub_eq_add_neg]
    apply add_ne_zero_of_val_ne (a := x) (b := -1)
    simpa using ht
  have hp : x + 3 ≠ 0 := add_ne_zero_of_val_ne (by rwa [val_three])
  have hnv : padicValRat 2 (x ^ 2 + 3) = min (2 * padicValRat 2 x) 0 := by
    rw [val_add_of_ne (pow_ne_zero 2 hx) (by norm_num) (by
      rw [padicValRat.pow, val_three]; norm_num; omega), padicValRat.pow, val_three]
    norm_num
  have hmv : padicValRat 2 (x - 1) = min (padicValRat 2 x) 0 := by
    rw [sub_eq_add_neg, val_add_of_ne hx (by norm_num) (by simpa using ht)]
    simp
  have hpv : padicValRat 2 (x + 3) = min (padicValRat 2 x) 0 := by
    rw [val_add_of_ne hx (by norm_num) (by rwa [val_three]), val_three]
  have he : x ^ 2 + 2 * x - 3 = (x - 1) * (x + 3) := by ring
  rw [duplication, he, padicValRat.div (pow_ne_zero 2 hn)
    (mul_ne_zero (mul_ne_zero (by norm_num) hx) (mul_ne_zero hm hp)),
    padicValRat.pow,
    padicValRat.mul (mul_ne_zero (by norm_num) hx) (mul_ne_zero hm hp),
    padicValRat.mul (by norm_num) hx, padicValRat.mul hm hp,
    val_four, hnv, hmv, hpv]
  norm_num
  omega

/-- Negative input valuation decreases by exactly two. -/
theorem duplication_valuation_of_neg (x : ℚ) (hx : x ≠ 0)
    (ht : padicValRat 2 x < 0) :
    padicValRat 2 (duplication x) = padicValRat 2 x - 2 := by
  rw [duplication_valuation x hx (ne_of_lt ht), min_eq_left (by omega)]
  omega

private lemma unit_num_den_odd (s : ℚ) (hs : s ≠ 0) (ht : padicValRat 2 s = 0) :
    s.num % 2 = 1 ∧ (s.den : ℤ) % 2 = 1 := by
  have hv : padicValNat 2 s.num.natAbs = padicValNat 2 s.den := by
    dsimp [padicValRat, padicValInt] at ht
    omega
  have hn0 : s.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hs)
  have hnd : ¬ 2 ∣ s.num.natAbs := by
    intro hn
    have hd : 2 ∣ s.den := (dvd_iff_padicValNat_ne_zero s.den_ne_zero).mpr (by
      rw [← hv]
      exact (dvd_iff_padicValNat_ne_zero hn0).mp hn)
    have := Nat.eq_one_of_dvd_coprimes s.reduced hn hd
    norm_num at this
  have hdd : ¬ 2 ∣ s.den := by
    intro hd
    have := (dvd_iff_padicValNat_ne_zero s.den_ne_zero).mp hd
    rw [← hv, padicValNat.eq_zero_of_not_dvd hnd] at this
    exact this rfl
  constructor
  · have hn : ¬ (2 : ℤ) ∣ s.num := fun hn => hnd ((Int.natCast_dvd (m := 2)).mp hn)
    simp only [Int.dvd_iff_emod_eq_zero] at hn
    omega
  · have hd : ¬ (2 : ℤ) ∣ (s.den : ℤ) := by exact_mod_cast hdd
    simp only [Int.dvd_iff_emod_eq_zero] at hd
    omega

private lemma val_int_of_dvd (z : ℤ) (hz : z ≠ 0) (k : ℕ)
    (hd : (2 : ℤ) ^ k ∣ z) : (k : ℤ) ≤ padicValRat 2 (z : ℚ) := by
  obtain ⟨m, hm⟩ := hd
  have hm0 : m ≠ 0 := by intro hh; simp [hh] at hm; exact hz hm
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  rw [hm, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    padicValRat.mul (pow_ne_zero _ (by norm_num)) hmq, padicValRat.pow, val_two]
  have : 0 ≤ padicValRat 2 (m : ℚ) := by rw [padicValRat.of_int]; positivity
  omega

/-- A square two-adic unit is 1 modulo 8, stated as a valuation bound. -/
theorem unit_square_sub_one_valuation (s : ℚ) (hs : s ≠ 0)
    (ht : padicValRat 2 s = 0) (h1 : s ^ 2 ≠ 1) :
    3 ≤ padicValRat 2 (s ^ 2 - 1) := by
  obtain ⟨hnodd, heodd⟩ := unit_num_den_odd s hs ht
  let n := s.num
  let e : ℤ := s.den
  have hn : (n : ℚ) = s * e := by
    exact (div_eq_iff (by dsimp [e]; exact_mod_cast s.den_ne_zero)).mp s.num_div_den
  have he0 : (e : ℚ) ≠ 0 := by dsimp [e]; exact_mod_cast s.den_ne_zero
  have hev : padicValRat 2 (e : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd]
    · rfl
    · simp only [Int.dvd_iff_emod_eq_zero]
      dsimp [e]
      omega
  have heq : s ^ 2 - 1 = ((n ^ 2 - e ^ 2 : ℤ) : ℚ) / (e : ℚ) ^ 2 := by
    field_simp [he0]
    push_cast
    rw [hn]
    ring
  have hzq : ((n ^ 2 - e ^ 2 : ℤ) : ℚ) ≠ 0 := by
    intro hz
    rw [hz, zero_div] at heq
    exact h1 (sub_eq_zero.mp heq)
  have hz : n ^ 2 - e ^ 2 ≠ 0 := by exact_mod_cast hzq
  have hd : (8 : ℤ) ∣ n ^ 2 - e ^ 2 := by
    have hn8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by dsimp [n]; omega
    have he8 : e % 8 = 1 ∨ e % 8 = 3 ∨ e % 8 = 5 ∨ e % 8 = 7 := by dsimp [e]; omega
    simp only [Int.dvd_iff_emod_eq_zero]
    rcases hn8 with hn8 | hn8 | hn8 | hn8 <;>
      rcases he8 with he8 | he8 | he8 | he8 <;>
      norm_num [Int.sub_emod, pow_two, Int.mul_emod, hn8, he8]
  rw [heq, padicValRat.div hzq (pow_ne_zero 2 he0), padicValRat.pow, hev]
  simpa using val_int_of_dvd (n ^ 2 - e ^ 2) hz 3 (by simpa using hd)

/-- A nonzero square first coordinate other than 1 duplicates into negative valuation.
Unlike a proof for arbitrary coordinates this needs no second unit-residue case. -/
theorem duplication_square_valuation_neg (x s : ℚ) (hx : x ≠ 0) (h1 : x ≠ 1)
    (hs : x = s ^ 2) : padicValRat 2 (duplication x) < 0 := by
  by_cases ht : padicValRat 2 x = 0
  · have hs0 : s ≠ 0 := by intro hz; simp [hz] at hs; exact hx hs
    have hst : padicValRat 2 s = 0 := by rw [hs, padicValRat.pow] at ht; norm_num at ht; omega
    have hm := unit_square_sub_one_valuation s hs0 hst (by rwa [← hs])
    rw [← hs] at hm
    have hm0 : x - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hp1 : x + 1 ≠ 0 := by rw [hs]; positivity
    have hp3 : x + 3 ≠ 0 := by rw [hs]; positivity
    have hnum : x ^ 2 + 3 ≠ 0 := by positivity
    have hplus1 : padicValRat 2 (x + 1) = 1 := by
      have he : x + 1 = (x - 1) + 2 := by ring
      rw [he, val_add_of_ne hm0 (by norm_num) (by rw [val_two]; omega), val_two]
      omega
    have hplus3 : padicValRat 2 (x + 3) = 2 := by
      have he : x + 3 = (x - 1) + 4 := by ring
      rw [he, val_add_of_ne hm0 (by norm_num) (by rw [val_four]; omega), val_four]
      omega
    have hprod : 4 ≤ padicValRat 2 ((x - 1) * (x + 1)) := by
      rw [padicValRat.mul hm0 hp1, hplus1]; omega
    have hnv : padicValRat 2 (x ^ 2 + 3) = 2 := by
      have he : x ^ 2 + 3 = (x - 1) * (x + 1) + 4 := by ring
      rw [he, val_add_of_ne (mul_ne_zero hm0 hp1) (by norm_num)
        (by rw [val_four]; omega), val_four]
      omega
    have he : x ^ 2 + 2 * x - 3 = (x - 1) * (x + 3) := by ring
    rw [duplication, he, padicValRat.div (pow_ne_zero 2 hnum)
      (mul_ne_zero (mul_ne_zero (by norm_num) hx) (mul_ne_zero hm0 hp3)),
      padicValRat.pow, padicValRat.mul (mul_ne_zero (by norm_num) hx) (mul_ne_zero hm0 hp3),
      padicValRat.mul (by norm_num) hx, padicValRat.mul hm0 hp3,
      val_four, hnv, hplus3, ht]
    norm_num
    omega
  · rw [duplication_valuation x hx ht]
    omega

end Erdos672.SquareDescent

/- Section: Normalization. -/

/- Torsion normalization for the square-coordinate descent. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace Erdos672.SquareDescent

/-- The complement of the proposed torsion-coordinate list. -/
def Regular (x : ℚ) : Prop := x ≠ -3 ∧ x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3

def chordX (x y t z : ℚ) : ℚ := ((y - z) / (x - t)) ^ 2 - 2 - x - t

def chordY (x y t z : ℚ) : ℚ := -y + (y - z) / (x - t) * (x - chordX x y t z)

private lemma regular_no_special_line (x y : ℚ) (hx : Regular x) (h : OnCurve x y) :
    y ≠ 0 ∧ y ≠ 2 * x ∧ y ≠ -(2 * x) ∧ y ≠ 1 - x ∧ y ≠ 3 * (x - 1) := by
  rcases hx with ⟨hm3, hm1, h0, h1, h3⟩
  dsimp [OnCurve] at h
  have ha : y ≠ 0 := by
    intro he
    have hp : x * (x - 1) * (x + 3) = 0 := by rw [he] at h; nlinarith [h]
    rcases mul_eq_zero.mp hp with hp | hp
    · rcases mul_eq_zero.mp hp with hp | hp
      · exact h0 hp
      · exact h1 (by linarith)
    · exact hm3 (by linarith)
  have hb : y ≠ 2 * x ∧ y ≠ -(2 * x) := by
    constructor <;> intro he <;>
      have hp : x * (x - 3) * (x + 1) = 0 := by rw [he] at h; nlinarith [h]
    all_goals
      rcases mul_eq_zero.mp hp with hp | hp
      · rcases mul_eq_zero.mp hp with hp | hp
        · exact h0 hp
        · exact h3 (by linarith)
      · exact hm1 (by linarith)
  have hc : y ≠ 1 - x := by
    intro he
    have hp : (x - 1) * (x + 1) ^ 2 = 0 := by rw [he] at h; nlinarith [h]
    rcases mul_eq_zero.mp hp with hp | hp
    · exact h1 (by linarith)
    · exact hm1 (by have := (sq_eq_zero_iff.mp hp); linarith)
  have hd : y ≠ 3 * (x - 1) := by
    intro he
    have hp : (x - 1) * (x - 3) ^ 2 = 0 := by rw [he] at h; nlinarith [h]
    rcases mul_eq_zero.mp hp with hp | hp
    · exact h1 (by linarith)
    · exact h3 (by have := (sq_eq_zero_iff.mp hp); linarith)
  exact ⟨ha, hb.1, hb.2, hc, hd⟩

/-- Translation by any of the three nonidentity squareclass representatives
avoids the zero and unit first coordinates on a regular point. -/
theorem chord_avoids_zero_one (x y t z : ℚ) (hx : Regular x) (h : OnCurve x y)
    (hT : (t = -3 ∧ z = 0) ∨ (t = -1 ∧ z = 2) ∨ (t = 3 ∧ z = 6)) :
    OnCurve (chordX x y t z) (chordY x y t z) ∧
      chordX x y t z ≠ 0 ∧ chordX x y t z ≠ 1 := by
  have hxt : x ≠ t := by rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx.1; exact hx.2.1; exact hx.2.2.2.2
  have htcurve : z ^ 2 = t * (t ^ 2 + 2 * t + (-3)) := by
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hc : OnCurve (chordX x y t z) (chordY x y t z) := by
    have hh := (chord_translate 2 (-3) x y t z hxt (by simpa [OnCurve, sub_eq_add_neg] using h) htcurve).1
    simpa [OnCurve, chordX, chordY, sub_eq_add_neg] using hh
  have hm : (y - z) / (x - t) * (x - t) = y - z := div_mul_cancel₀ _ (sub_ne_zero.mpr hxt)
  have hv : chordY x y t z = -y + (y - z) / (x - t) * (x - chordX x y t z) := rfl
  obtain ⟨ha, hb, hc', hd, he⟩ := regular_no_special_line x y hx h
  refine ⟨hc, ?_, ?_⟩
  · intro hu
    have hv0 : chordY x y t z = 0 := by dsimp [OnCurve] at hc; rw [hu] at hc; nlinarith [sq_nonneg (chordY x y t z)]
    rw [hu, hv0] at hv
    generalize hm' : (y - z) / (x - t) = m at hm hv
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hmv : m = 0 := by nlinarith only [hm, hv]
      rw [hmv] at hv
      exact ha (by linarith)
    · have hmv : m = -2 := by nlinarith only [hm, hv]
      rw [hmv] at hv
      exact hc' (by linarith)
    · have hmv : m = 2 := by nlinarith only [hm, hv]
      rw [hmv] at hv
      exact hb (by linarith)
  · intro hu
    have hv0 : chordY x y t z = 0 := by dsimp [OnCurve] at hc; rw [hu] at hc; nlinarith [sq_nonneg (chordY x y t z)]
    rw [hu, hv0] at hv
    generalize hm' : (y - z) / (x - t) = m at hm hv
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hmv : m = 0 := by nlinarith only [hm, hv]
      rw [hmv] at hv
      exact ha (by linarith)
    · have hmv : m = -1 := by nlinarith only [hm, hv]
      rw [hmv] at hv
      exact hd (by linarith)
    · have hmv : m = 3 := by nlinarith only [hm, hv]
      rw [hmv] at hv
      exact he (by linarith)

private lemma chord_is_square (x y t z s : ℚ) (hx : x ≠ 0) (ht : t ≠ 0)
    (hxt : x ≠ t) (h : OnCurve x y) (hT : OnCurve t z) (hs : x = t * s ^ 2) :
    ∃ w : ℚ, chordX x y t z = w ^ 2 := by
  have hs0 : s ≠ 0 := by intro hz; simp [hz] at hs; exact hx hs
  refine ⟨((x * z - t * y) / (x - t)) / (t * s), ?_⟩
  dsimp [chordX]
  rw [chord_squareclass 2 (-3) x y t z hx ht hxt
    (by simpa [OnCurve, sub_eq_add_neg] using h) (by simpa [OnCurve, sub_eq_add_neg] using hT)]
  rw [hs]
  field_simp

/-- Every regular point has a nonzero square-coordinate translate different from 1.
The last disjunction records the explicit translation used. -/
theorem normalize (x y : ℚ) (hx : Regular x) (h : OnCurve x y) :
    ∃ u v s : ℚ, u ≠ 0 ∧ u ≠ 1 ∧ OnCurve u v ∧ u = s ^ 2 ∧
      ((u = x ∧ v = y) ∨
        ∃ t z : ℚ, ((t = -3 ∧ z = 0) ∨ (t = -1 ∧ z = 2) ∨ (t = 3 ∧ z = 6)) ∧
          u = chordX x y t z ∧ v = chordY x y t z) := by
  obtain ⟨d, hd, s, hs⟩ := squareclasses x y hx.2.2.1 h
  have finish : ∀ t z : ℚ,
      ((t = -3 ∧ z = 0) ∨ (t = -1 ∧ z = 2) ∨ (t = 3 ∧ z = 6)) →
      x = t * s ^ 2 →
      ∃ u v s : ℚ, u ≠ 0 ∧ u ≠ 1 ∧ OnCurve u v ∧ u = s ^ 2 ∧
        ((u = x ∧ v = y) ∨
          ∃ t z : ℚ, ((t = -3 ∧ z = 0) ∨ (t = -1 ∧ z = 2) ∨ (t = 3 ∧ z = 6)) ∧
            u = chordX x y t z ∧ v = chordY x y t z) := by
    intro t z hT hs
    have ht : t ≠ 0 := by rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have hxt : x ≠ t := by rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx.1; exact hx.2.1; exact hx.2.2.2.2
    have htcurve : OnCurve t z := by rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [OnCurve]
    obtain ⟨hc, h0, h1⟩ := chord_avoids_zero_one x y t z hx h hT
    obtain ⟨w, hw⟩ := chord_is_square x y t z s hx.2.2.1 ht hxt h htcurve hs
    exact ⟨_, _, w, h0, h1, hc, hw, Or.inr ⟨t, z, hT, rfl, rfl⟩⟩
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨x, y, s, hx.2.2.1, hx.2.2.2.1, h, by simpa using hs, Or.inl ⟨rfl, rfl⟩⟩
  · exact finish (-1) 2 (by tauto) (by simpa using hs)
  · exact finish 3 6 (by tauto) (by simpa using hs)
  · exact finish (-3) 0 (by tauto) (by simpa using hs)

end Erdos672.SquareDescent

/- Section: Invariance. -/

/- Rational identities expressing invariance of quadrupling under torsion translation. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Erdos672.SquareDescent

macro "curve_reduce" x:term "," y:term "using" h:term : tactic => `(tactic| (
  have hy2 : $y ^ 2 = $x * ($x ^ 2 + 2 * $x - 3) := $h
  have hy3 : $y ^ 3 = $y * ($x * ($x ^ 2 + 2 * $x - 3)) := by
    calc $y ^ 3 = $y * $y ^ 2 := by ring
         _ = _ := by rw [hy2]
  have hy4 : $y ^ 4 = ($x * ($x ^ 2 + 2 * $x - 3)) ^ 2 := by
    calc $y ^ 4 = ($y ^ 2) ^ 2 := by ring
         _ = _ := by rw [hy2]
  have hy5 : $y ^ 5 = $y * ($x * ($x ^ 2 + 2 * $x - 3)) ^ 2 := by
    calc $y ^ 5 = $y * $y ^ 4 := by ring
         _ = _ := by rw [hy4]
  have hy6 : $y ^ 6 = ($x * ($x ^ 2 + 2 * $x - 3)) ^ 3 := by
    calc $y ^ 6 = ($y ^ 2) ^ 3 := by ring
         _ = _ := by rw [hy2]
  have hy7 : $y ^ 7 = $y * ($x * ($x ^ 2 + 2 * $x - 3)) ^ 3 := by
    calc $y ^ 7 = $y * $y ^ 6 := by ring
         _ = _ := by rw [hy6]
  have hy8 : $y ^ 8 = ($x * ($x ^ 2 + 2 * $x - 3)) ^ 4 := by
    calc $y ^ 8 = ($y ^ 2) ^ 4 := by ring
         _ = _ := by rw [hy2]
  ring_nf
  simp only [hy8, hy7, hy6, hy5, hy4, hy3, hy2]
  ring))

private lemma regular_factors (x : ℚ) (hx : Regular x) :
    x ≠ 0 ∧ x - 1 ≠ 0 ∧ x + 3 ≠ 0 ∧ x + 1 ≠ 0 ∧ x - 3 ≠ 0 ∧
      x ^ 2 + 2 * x - 3 ≠ 0 := by
  rcases hx with ⟨hm3, hm1, h0, h1, h3⟩
  have hq : x ^ 2 + 2 * x - 3 ≠ 0 := by
    rw [show x ^ 2 + 2 * x - 3 = (x - 1) * (x + 3) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (by intro hh; exact hm3 (by linarith))
  exact ⟨h0, sub_ne_zero.mpr h1, by intro hh; exact hm3 (by linarith),
    by intro hh; exact hm1 (by linarith), sub_ne_zero.mpr h3, hq⟩

/-- Duplication of a regular point is positive and not 1. -/
theorem duplication_positive_ne_one (x y : ℚ) (hx : Regular x) (h : OnCurve x y) :
    0 < duplication x ∧ duplication x ≠ 1 := by
  obtain ⟨h0, h1, hm3, hm1, h3, hq⟩ := regular_factors x hx
  have hq' : x * (x + 2) - 3 ≠ 0 := by convert hq using 1 ; ring
  have hd : 4 * x * (x ^ 2 + 2 * x - 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h0) hq
  constructor
  · have hy0 : y ≠ 0 := by intro he; dsimp [OnCurve] at h; rw [he] at h; exact (mul_ne_zero h0 hq) (by nlinarith [h])
    have hdpos : 0 < 4 * x * (x ^ 2 + 2 * x - 3) := by dsimp [OnCurve] at h; nlinarith [sq_pos_of_ne_zero hy0]
    exact div_pos (sq_pos_of_pos (by positivity)) hdpos
  · intro he
    have he' : (x ^ 2 + 3) ^ 2 = 4 * x * (x ^ 2 + 2 * x - 3) := by
      exact (div_eq_one_iff_eq hd).mp he
    have hf : (x - 3) ^ 2 * (x + 1) ^ 2 = 0 := by nlinarith [he']
    exact (mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 hm1)) hf

/-- Translation by the two-torsion point `(1,0)` leaves duplication unchanged. -/
theorem duplication_translate_one (a : ℚ) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham3 : a ≠ -3) :
    duplication ((a + 3) / (a - 1)) = duplication a := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hp : a + 3 ≠ 0 := by intro hh; exact ham3 (by linarith)
  have hq : a ^ 2 + 2 * a - 3 ≠ 0 := by
    rw [show a ^ 2 + 2 * a - 3 = (a - 1) * (a + 3) by ring]
    exact mul_ne_zero h1 hp
  have hF0 : (a + 3) / (a - 1) ≠ 0 := div_ne_zero hp h1
  have hFq : ((a + 3) / (a - 1)) ^ 2 + 2 * ((a + 3) / (a - 1)) - 3 =
      16 * a / (a - 1) ^ 2 := by
    field_simp [h1]
    ring
  have hFq0 : ((a + 3) / (a - 1)) ^ 2 + 2 * ((a + 3) / (a - 1)) - 3 ≠ 0 := by
    rw [hFq]; exact div_ne_zero (mul_ne_zero (by norm_num) ha0) (pow_ne_zero 2 h1)
  simp only [duplication]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hF0) hFq0)
    (mul_ne_zero (mul_ne_zero (by norm_num) ha0) hq)]
  field_simp
  ; ring

private lemma other_duplication (x : ℚ) (hx : Regular x) :
    (duplication x + 3) / (duplication x - 1) =
      (x ^ 2 + 6 * x - 3) ^ 2 / ((x - 3) ^ 2 * (x + 1) ^ 2) := by
  obtain ⟨h0, h1, hm3, hm1, h3, hq⟩ := regular_factors x hx
  have hq' : x * (x + 2) - 3 ≠ 0 := by convert hq using 1 ; ring
  have hd : 4 * x * (x ^ 2 + 2 * x - 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h0) hq
  have he1 : duplication x - 1 = ((x - 3) ^ 2 * (x + 1) ^ 2) /
      (4 * x * (x ^ 2 + 2 * x - 3)) := by
    dsimp [duplication]
    rw [div_sub_one hd, div_eq_div_iff hd hd]
    ring
  have he3 : duplication x + 3 = (x ^ 2 + 6 * x - 3) ^ 2 /
      (4 * x * (x ^ 2 + 2 * x - 3)) := by
    dsimp [duplication]
    apply (eq_div_iff hd).mpr
    field_simp [h0, hq, hq']
    ; ring
  rw [he1, he3]
  field_simp [h0, hq, hq']

/-- A chord translate by the selected torsion points has either the same duplicate
or its translate by `(1,0)`. -/
theorem duplication_chord (x y t z : ℚ) (hx : Regular x) (h : OnCurve x y)
    (hT : (t = -3 ∧ z = 0) ∨ (t = -1 ∧ z = 2) ∨ (t = 3 ∧ z = 6))
    (hu0 : chordX x y t z ≠ 0)
    (huq : (chordX x y t z) ^ 2 + 2 * chordX x y t z - 3 ≠ 0) :
    duplication (chordX x y t z) = duplication x ∨
      duplication (chordX x y t z) = (duplication x + 3) / (duplication x - 1) := by
  obtain ⟨h0, h1, hm3, hm1, h3, hq⟩ := regular_factors x hx
  have huD : 4 * chordX x y t z * ((chordX x y t z) ^ 2 + 2 * chordX x y t z - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hu0) huq
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    simp only [duplication]
    rw [div_eq_div_iff huD (mul_ne_zero (mul_ne_zero (by norm_num) h0) hq)]
    dsimp [chordX]
    have hsq3 : x * (x + 6) + 9 ≠ 0 := by
      have hh := pow_ne_zero 2 hm3
      convert hh using 1 ; ring
    have hsq1 : x * (x + 2) + 1 ≠ 0 := by
      have hh := pow_ne_zero 2 hm1
      convert hh using 1 ; ring
    have hsqm3 : x * (x - 6) + 9 ≠ 0 := by
      have hh := pow_ne_zero 2 h3
      convert hh using 1 ; ring
    field_simp [hm3, hm1, h3, hsq3, hsq1, hsqm3]
    curve_reduce x, y using h
  · right
    rw [other_duplication x hx]
    dsimp [duplication]
    rw [div_eq_div_iff huD (mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 hm1))]
    dsimp [chordX]
    have hsq3 : x * (x + 6) + 9 ≠ 0 := by
      have hh := pow_ne_zero 2 hm3
      convert hh using 1 ; ring
    have hsq1 : x * (x + 2) + 1 ≠ 0 := by
      have hh := pow_ne_zero 2 hm1
      convert hh using 1 ; ring
    have hsqm3 : x * (x - 6) + 9 ≠ 0 := by
      have hh := pow_ne_zero 2 h3
      convert hh using 1 ; ring
    field_simp [hm3, hm1, h3, hsq3, hsq1, hsqm3]
    curve_reduce x, y using h
  · right
    rw [other_duplication x hx]
    dsimp [duplication]
    rw [div_eq_div_iff huD (mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 hm1))]
    dsimp [chordX]
    have hsq3 : x * (x + 6) + 9 ≠ 0 := by
      have hh := pow_ne_zero 2 hm3
      convert hh using 1 ; ring
    have hsq1 : x * (x + 2) + 1 ≠ 0 := by
      have hh := pow_ne_zero 2 hm1
      convert hh using 1 ; ring
    have hsqm3 : x * (x - 6) + 9 ≠ 0 := by
      have hh := pow_ne_zero 2 h3
      convert hh using 1 ; ring
    field_simp [hm3, hm1, h3, hsq3, hsq1, hsqm3]
    curve_reduce x, y using h

/-- The precise compatibility needed for the valuation descent. -/
theorem normalization_quadrupling (x y : ℚ) (hx : Regular x) (h : OnCurve x y) :
    ∃ u v s : ℚ, u ≠ 0 ∧ u ≠ 1 ∧ OnCurve u v ∧ u = s ^ 2 ∧
      duplication (duplication u) = duplication (duplication x) := by
  obtain ⟨u, v, s, hu0, hu1, huv, hs, he⟩ := normalize x y hx h
  refine ⟨u, v, s, hu0, hu1, huv, hs, ?_⟩
  rcases he with ⟨rfl, rfl⟩ | ⟨t, z, hT, rfl, rfl⟩
  · rfl
  · have huq : (chordX x y t z) ^ 2 + 2 * chordX x y t z - 3 ≠ 0 := by
      rw [show (chordX x y t z) ^ 2 + 2 * chordX x y t z - 3 =
        (chordX x y t z - 1) * (chordX x y t z + 3) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hu1) (by rw [hs]; positivity)
    rcases duplication_chord x y t z hx h hT hu0 huq with hd | hd
    · rw [hd]
    · rw [hd]
      obtain ⟨hp, hne⟩ := duplication_positive_ne_one x y hx h
      exact duplication_translate_one _ (ne_of_gt hp) hne (by linarith)

end Erdos672.SquareDescent

/- Section: Descent. -/

/- Complete classification by two-isogeny descent and a two-adic well-founded measure. -/

set_option maxHeartbeats 1000000

namespace Erdos672.SquareDescent

private lemma regular_of_duplicate (r x : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hr : duplication r = x) : Regular r := by
  dsimp [Regular]
  constructor
  · intro hh; rw [hh] at hr; norm_num [duplication] at hr; exact hx0 hr.symm
  constructor
  · intro hh; rw [hh] at hr; norm_num [duplication] at hr; exact hx1 hr.symm
  constructor
  · intro hh; rw [hh] at hr; norm_num [duplication] at hr; exact hx0 hr.symm
  constructor
  · intro hh; rw [hh] at hr; norm_num [duplication] at hr; exact hx0 hr.symm
  · intro hh; rw [hh] at hr; norm_num [duplication] at hr; exact hx1 hr.symm

/-- The only nonzero square first coordinate on the original curve is 1. -/
theorem square_coordinate_one (x y s : ℚ) (hx : x ≠ 0) (h : OnCurve x y)
    (hs : x = s ^ 2) : x = 1 := by
  have impossible : ∀ m : ℕ, ∀ x y s : ℚ, x ≠ 0 → x ≠ 1 → OnCurve x y →
      x = s ^ 2 → (padicValRat 2 (duplication x)).natAbs = m → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y s hx0 hx1 hxy hs hm
      obtain ⟨r, t, hr0, hrq, hrt, hr⟩ := square_coordinate_preimage x y s hx0 hxy hs
      have hreg := regular_of_duplicate r x hx0 hx1 hr
      obtain ⟨u, v, w, hu0, hu1, huv, huw, he⟩ := normalization_quadrupling r t hreg hrt
      rw [hr] at he
      have hneg := duplication_square_valuation_neg u w hu0 hu1 huw
      have hD0 : duplication u ≠ 0 := by
        intro hz
        rw [hz, padicValRat.zero] at hneg
        omega
      have hval := duplication_valuation_of_neg (duplication u) hD0 hneg
      rw [he] at hval
      have hlt : (padicValRat 2 (duplication u)).natAbs < m := by omega
      exact ih _ hlt u v w hu0 hu1 huv huw rfl
  by_contra hx1
  exact impossible _ x y s hx hx1 h hs rfl

/-- All rational first coordinates on `y²=x(x²+2x−3)`. -/
theorem first_coordinate_classification (x y : ℚ) (h : OnCurve x y) :
    x = -3 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 3 := by
  by_contra hbad
  have hreg : Regular x := by dsimp [Regular]; tauto
  obtain ⟨u, v, s, hu0, hu1, huv, hus, _⟩ := normalize x y hreg h
  exact hu1 (square_coordinate_one u v s hu0 huv hus)

/-- In particular the original cubic has no rational point to the right of 3. -/
theorem first_coordinate_le_three (x y : ℚ) (h : y ^ 2 = x * (x ^ 2 + 2 * x - 3)) :
    x ≤ 3 := by
  rcases first_coordinate_classification x y h with h | h | h | h | h <;> linarith

/-- A product of four positive rational terms in a nonconstant increasing AP is not a square. -/
theorem product_four_exclusion (n d q : ℚ) (hn : 0 < n) (hd : 0 < d) :
    q ^ 2 ≠ n * (n + d) * (n + 2 * d) * (n + 3 * d) :=
  product_four_exclusion_of_cubic first_coordinate_le_three n d q hn hd

/-- No positive rational `x` makes the product `x(x+1)(x+2)(x+3)` a square. -/
theorem no_positive_consecutive_product (x y : ℚ) (hx : 0 < x) :
    y ^ 2 ≠ x * (x + 1) * (x + 2) * (x + 3) := by
  simpa using product_four_exclusion x 1 y hx (by norm_num)

/-- Four rational squares with positive first term cannot form an increasing AP. -/
theorem no_four_squares_AP_positive (a b c e d : ℚ) (ha : a ≠ 0) (hd : 0 < d)
    (hb : b ^ 2 = a ^ 2 + d) (hc : c ^ 2 = a ^ 2 + 2 * d)
    (he : e ^ 2 = a ^ 2 + 3 * d) : False := by
  apply product_four_exclusion (a ^ 2) d (a * b * c * e) (sq_pos_of_ne_zero ha) hd
  rw [mul_pow, mul_pow, mul_pow, hb, hc, he]

/-- Zero is also allowed as the first square: it would force a rational square root of 2. -/
theorem no_four_squares_AP_increasing (a b c e d : ℚ) (hd : 0 < d)
    (hb : b ^ 2 = a ^ 2 + d) (hc : c ^ 2 = a ^ 2 + 2 * d)
    (he : e ^ 2 = a ^ 2 + 3 * d) : False := by
  by_cases ha : a = 0
  · have hb0 : b ≠ 0 := by intro hz; rw [ha, hz] at hb; nlinarith
    have hs : IsSquare ((2 : ℤ) : ℚ) := by
      refine ⟨c / b, ?_⟩
      rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hb0)]
      rw [ha] at hb hc
      norm_num at hb hc ⊢
      linarith
    have hi : IsSquare (2 : ℤ) := Rat.isSquare_intCast_iff.mp hs
    norm_num at hi
  · exact no_four_squares_AP_positive a b c e d ha hd hb hc he

/-- A rational arithmetic progression of four squares has zero common difference. -/
theorem four_squares_AP_common_difference_zero (a b c e d : ℚ)
    (hb : b ^ 2 = a ^ 2 + d) (hc : c ^ 2 = a ^ 2 + 2 * d)
    (he : e ^ 2 = a ^ 2 + 3 * d) : d = 0 := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · exact (no_four_squares_AP_increasing e c b a (-d) (by linarith)
      (by linarith) (by linarith) (by linarith)).elim
  · exact hd
  · exact (no_four_squares_AP_increasing a b c e d hd hb hc he).elim

/-- There are no four distinct rational squares in arithmetic progression. -/
theorem no4squaresAP (a b c e : ℚ)
    (h₁ : b ^ 2 - a ^ 2 = c ^ 2 - b ^ 2)
    (h₂ : c ^ 2 - b ^ 2 = e ^ 2 - c ^ 2) :
    a ^ 2 = b ^ 2 ∧ b ^ 2 = c ^ 2 ∧ c ^ 2 = e ^ 2 := by
  have hd := four_squares_AP_common_difference_zero a b c e (b ^ 2 - a ^ 2)
    (by ring) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos672.SquareDescent
