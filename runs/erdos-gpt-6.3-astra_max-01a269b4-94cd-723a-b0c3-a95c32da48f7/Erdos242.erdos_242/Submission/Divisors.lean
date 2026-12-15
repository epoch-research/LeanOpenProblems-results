import Submission.Shift

/-!
# An exact bounded divisor test

For a prime `p > 3`, the least of three distinct denominators has to be
strictly between `p/4` and `p/2`. For such a first denominator `x`, put
`e = 4*x - p`, `P = p*x`. The remaining two denominators are obtained from
a factorization `D*F = P^2` with `D < P` and `e ∣ P+D`.
-/

namespace Erdos242.Sol

variable {p x y z : ℕ}

private theorem small_first (hp : p.Prime) (hp4 : 4 < p)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (he : 4*x*y*z = p * (x*y + x*z + y*z)) : 2*x < p := by
  by_contra! h
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have hh : p+1 ≤ 2*x := by omega
  have hy : 0 < y := hx.trans hxy
  have yp : y < p := by
    by_contra! h'
    have h₁ := Nat.mul_le_mul_right (x*z) h'
    have h₂ := Nat.mul_le_mul_right (x*y) (h'.trans hyz.le)
    have h₃ := Nat.mul_lt_mul_of_pos_right (show p < 2*x by omega) (Nat.mul_pos hy (hy.trans hyz))
    nlinarith only [he, h₁, h₂, h₃]
  have nx := Nat.not_dvd_of_pos_of_lt hx (hxy.trans yp)
  have ny := Nat.not_dvd_of_pos_of_lt hy yp
  have hdiv : p ∣ z := by
    have h₁ : p ∣ 4*x*y*z := ⟨_,he⟩
    simp only [hp.dvd_mul, nx, ny, Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) hp4,
      false_or] at h₁
    exact h₁
  obtain ⟨t,rfl⟩ := hdiv
  have ht : 0 < t := Nat.pos_of_ne_zero (fun e ↦ by simp [e] at hyz)
  have eq : x*y*(4*t) = x*y + p*((x+y)*t) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination he
  have td : p ∣ 4*t-1 := by
    apply (hp.coprime_iff_not_dvd.mpr (show ¬p ∣ x*y by simp [hp.dvd_mul, nx, ny])).dvd_of_dvd_mul_left
    refine ⟨(x+y)*t, ?_⟩
    rw [Nat.mul_sub, eq, mul_one, Nat.add_sub_cancel_left]
  have htl := Nat.le_of_dvd (show 0 < 4*t-1 by omega) td
  have h₁ : (p+1)*(x+y) < 4*x*y := by
    nlinarith only [Nat.mul_le_mul_right y hh,
      Nat.mul_lt_mul_of_pos_right (show p+1 < 2*y by omega) hx]
  have h₂ : (x+y)*t < x*y := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right h₁ ht, eq]
  nlinarith only [eq, Nat.mul_lt_mul_of_pos_left h₂ hp.pos,
    Nat.mul_le_mul_left (x*y) (show p+1 ≤ 4*t by omega)]

/-- Bounded certificate for the prime case. In particular, a counterexample
can be certified by a finite divisor computation. -/
def Hit (p : ℕ) : Prop :=
  ∃ x : ℕ, p < 4*x ∧ 2*x < p ∧
    ∃ D : ℕ, D < p*x ∧ D ∣ (p*x)^2 ∧ (4*x-p) ∣ p*x+D

private theorem to_hit (hp : p.Prime) (hp4 : 4 < p) (h : Sol p) : Hit p := by
  obtain ⟨x,y,z,hx,hxy,hyz,he⟩ := h
  have hx' : 0 < x := hx
  have hy : 0 < y := hx'.trans hxy
  have hz : 0 < z := hy.trans hyz
  have ht : 4*x*y*z = p * (x*y+x*z+y*z) := by
    have hp' := hp.pos
    field_simp at he
    have hq : (4:ℚ)*x*y*z = p * ((x:ℚ)*y+x*z+y*z) := by linear_combination he
    exact_mod_cast hq
  have hpx : p < 4*x := by
    apply Nat.lt_of_mul_lt_mul_right (a := y*z)
    nlinarith only [ht, Nat.mul_pos hp.pos (Nat.mul_pos hx' (Nat.add_pos_left hy z))]
  refine ⟨x, hpx, small_first hp hp4 hx' hxy hyz ht, ?_⟩
  let P := p*x
  let e := 4*x-p
  have hP : 0 < P := Nat.mul_pos hp.pos hx'
  have hE : 0 < e := by dsimp [e]; omega
  have eq : e*y*z = P*(y+z) := by
    dsimp [e,P]
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib, ht, mul_add p,
        mul_assoc p y z, Nat.add_sub_cancel]
    ring
  have h₁ : P < e*y := by
    apply Nat.lt_of_mul_lt_mul_right (a := z)
    rw [eq, mul_add]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos hP hy)
  have h₂ : e*y < e*z := Nat.mul_lt_mul_of_pos_left hyz hE
  obtain ⟨D,hd⟩ := Nat.exists_eq_add_of_le h₁.le
  obtain ⟨F,hf⟩ := Nat.exists_eq_add_of_le (h₁.trans h₂).le
  have h₃ : D*z = P*y := by rw [hd, add_mul, mul_add] at eq; omega
  have h₄ : P^2 = D*F := by
    have hh : D*(e*z) = P*(e*y) := by linear_combination e*h₃
    rw [hf,hd] at hh
    nlinarith only [hh]
  refine ⟨D, ?_, ⟨F,h₄⟩, ⟨y,hd.symm⟩⟩
  change D < P
  apply (mul_self_lt_mul_self_iff (Nat.zero_le D) (Nat.zero_le P)).mpr
  rw [← pow_two P, h₄]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

private theorem from_hit (hp : p.Prime) (hp4 : 4 < p) (h : Hit p) : Sol p := by
  obtain ⟨x,hpx,hxp,D,hD,hdiv,hc⟩ := h
  let P := p*x
  let e := 4*x-p
  have he : 0 < e := by dsimp [e]; omega
  have he' : e+p = 4*x := by dsimp [e]; omega
  have hx : 0 < x := by omega
  have nx := Nat.not_dvd_of_pos_of_lt hx (show x < p by omega)
  have hP : 0 < P := Nat.mul_pos hp.pos hx
  have cop : e.Coprime P := by
    have h₁ : p.Coprime e := by
      apply (Nat.coprime_add_iff_left (dvd_refl p)).mp
      rw [he', hp.coprime_iff_not_dvd, hp.dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) hp4, nx⟩
    have h₂ : x.Coprime e := by
      apply Nat.coprime_of_dvd
      intro k hk hkx hke
      have h : k ∣ p := (Nat.dvd_add_right hke).mp (he'.symm ▸ dvd_mul_of_dvd_right hkx 4)
      obtain h₁ | h₁ := hp.eq_one_or_self_of_dvd _ h
      · exact hk.ne_one h₁
      · exact nx (h₁ ▸ hkx)
    exact h₁.symm.mul_right h₂.symm
  have ec : e.Coprime D := (cop.pow_right 2).of_dvd_right hdiv
  obtain ⟨F,hf⟩ := hdiv
  change P^2 = D*F at hf
  have hdf : D < F := by
    have hh := (mul_self_lt_mul_self_iff (Nat.zero_le D) (Nat.zero_le P)).mp hD
    rw [← pow_two P, hf] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  obtain ⟨y,hy⟩ := hc
  change P+D = e*y at hy
  have haux : D*(P+F) = P*(e*y) := by rw [← hy]; nlinarith only [hf]
  have h' : e ∣ P+F := ec.dvd_of_dvd_mul_left (by
    rw [haux]; exact dvd_mul_of_dvd_right (dvd_mul_right e y) P)
  obtain ⟨z,hz⟩ := h'
  have hxy : x < y := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    rw [← hy]
    exact (Nat.mul_lt_mul_of_pos_right (show e < p by dsimp [e]; omega) hx).trans_le
      (Nat.le_add_right P D)
  have hyz : y < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    rw [← hy, ← hz]
    omega
  have h₃ : D*z = P*y := by
    apply Nat.eq_of_mul_eq_mul_left he
    rw [hz] at haux
    linear_combination haux
  have heq : e*y*z = P*(y+z) := by rw [← hy, add_mul, h₃, mul_add, add_comm]
  exact of_eq hp.pos hx (hx.trans hxy) (hx.trans (hxy.trans hyz)) hxy.ne
    (hxy.trans hyz).ne hyz.ne (by dsimp [P] at heq; linear_combination heq - y*z*he')

/-- A necessary and sufficient arithmetic test with bounded witnesses. -/
theorem iff_hit (hp : p.Prime) (hp4 : 4 < p) : Sol p ↔ Hit p :=
  ⟨to_hit hp hp4, from_hit hp hp4⟩

private theorem prime_remaining_gt_four (hp : p.Prime) (hr : Remaining p) : 4 < p := by
  have := hp.two_le
  unfold Remaining at hr
  omega

/-- It is equivalent to give a divisor certificate on each of the six prime classes. -/
theorem criterion : (∀ n : ℕ, 2 < n → Sol n) ↔ (∀ p : ℕ, p.Prime → Remaining p → Hit p) := by
  constructor
  · intro h p hp hr
    have hp4 := prime_remaining_gt_four hp hr
    exact (iff_hit hp hp4).mp (h p (by omega))
  · intro h
    apply of_remaining
    intro p hp hr
    exact (iff_hit hp (prime_remaining_gt_four hp hr)).mpr (h p hp hr)

end Erdos242.Sol
