import Submission.Cofactors

/-!
# Spacing via two consecutive divided differences

For `a < b < c < d` in one dyadic interval, with `p² m` close to `X` at each
base, use the determinants on columns `1,p,m` and `1,p,p²,m`. The lower
bounds from the triples make the error term in the latter strictly smaller
than its main term. None of these estimates requires primality.
-/

namespace Erdos208.Spacing

set_option maxHeartbeats 2000000

private def main3 (a b c : ℤ) : ℤ := a*b + a*c + b*c
private def main4 (a b c d : ℤ) : ℤ := a*b*c + a*b*d + a*c*d + b*c*d

private lemma plain3 {P a b c : ℤ} (hp : 0 < P) (ha : P ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ 2*P) : 3 * P^2 ≤ main3 a b c ∧ main3 a b c ≤ 12 * P^2 := by
  unfold main3
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  constructor
  · rw [show 3*P^2 = P*P + P*P + P*P by ring]
    gcongr <;> omega
  · rw [show 12*P^2 = 2*P*(2*P) + 2*P*(2*P) + 2*P*(2*P) by ring]
    gcongr <;> omega

private lemma plain4 {P a b c d : ℤ} (hp : 0 < P) (ha : P ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d ≤ 2*P) : 4 * P^3 ≤ main4 a b c d ∧ main4 a b c d ≤ 32 * P^3 := by
  unfold main4
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  have d0 : 0 < d := by omega
  constructor
  · rw [show 4*P^3 = P*P*P + P*P*P + P*P*P + P*P*P by ring]
    gcongr <;> omega
  · rw [show 32*P^3 = 2*P*(2*P)*(2*P) + 2*P*(2*P)*(2*P) +
        2*P*(2*P)*(2*P) + 2*P*(2*P)*(2*P) by ring]
    gcongr <;> omega

private lemma triple {P X H a b c A B C : ℤ}
    (hp : 0 < P) (hh : 0 < H) (hx : 100*H*P^2 ≤ X)
    (ha : P ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 2*P)
    (ea : X ≤ a^2*A ∧ a^2*A ≤ X + H) (eb : X ≤ b^2*B ∧ b^2*B ≤ X + H)
    (ec : X ≤ c^2*C ∧ c^2*C ≤ X + H) :
    P^4 ≤ 13 * X * (b-a) * (c-b) * (c-a) ∧
    ∃ k : ℤ, ∃ e : ℤ, |e| ≤ 32*H*P^4*(c-a) ∧
      k*(a*b*c)^2 = X * (b-a) * (c-b) * (c-a) * main3 a b c + e := by
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have x0 : 0 < b-a := by omega
  have y0 : 0 < c-b := by omega
  have u0 : 0 < c-a := by omega
  let k := (c-b)*A - (c-a)*B + (b-a)*C
  let e := (c-b) * (a^2*A-X) * (b*c)^2 - (c-a) * (b^2*B-X) * (a*c)^2 +
    (b-a) * (c^2*C-X) * (a*b)^2
  have eq : k*(a*b*c)^2 = X*(b-a)*(c-b)*(c-a)*main3 a b c + e := by
    unfold k e main3; ring
  have err (l m y z : ℤ) (hl : 0 < l) (hy : 0 < y) (hz : 0 < z)
      (ey : y ≤ 2*P) (ez : z ≤ 2*P) (em : X ≤ m ∧ m ≤ X + H)
      : |l * (m-X) * (y*z)^2| ≤ 16*H*P^4*l := by
    have hm : 0 ≤ m-X := by omega
    rw [abs_of_nonneg (by positivity), show 16*H*P^4*l = l * H * (2*P*(2*P))^2 by ring]
    gcongr; omega
  have he : |e| ≤ 32*H*P^4*(c-a) := by
    have e1 := err (c-b) (a^2*A) b c y0 b0 c0 (by omega) hc ea
    have e2 := err (c-a) (b^2*B) a c u0 a0 c0 (by omega) hc eb
    have e3 := err (b-a) (c^2*C) a b x0 a0 b0 (by omega) (by omega) ec
    unfold e
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e1 e2)) e3 |>.trans ?_)
    exact le_of_eq (by ring)
  refine ⟨?_, k, e, he, eq⟩
  let L := X*(b-a)*(c-b)*(c-a)
  have hL : 0 < L := by unfold L; positivity
  have he' : |e| ≤ L*P^2 := calc
    _ ≤ 32*H*P^4*(c-a) := he
    _ = 32*H*P^2 * 1 * 1 * (c-a) * P^2 := by ring
    _ ≤ _ := by have h32 : 32*H*P^2 ≤ X := (show 32*H*P^2 ≤ 100*H*P^2 by gcongr; norm_num).trans hx; unfold L; gcongr <;> omega
  obtain ⟨h1,h2⟩ := plain3 hp ha hab hbc hc
  have kl : L * (3 * P^2) ≤ L * main3 a b c := by gcongr
  have ku : L * main3 a b c ≤ L * (12 * P^2) := by gcongr
  change k * _ = L * _ + e at eq
  have hk : 0 < k := by
    by_contra! hn
    have kk := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (a*b*c))
    have := abs_le.mp he'
    have pos : 0 < L*P^2 := by positivity
    linarith only [kk, eq, this, kl, pos]
  apply le_of_mul_le_mul_right _ (show 0 < P^2 by positivity)
  calc
    P^4 * P^2 = 1*(P*P*P)^2 := by ring
    _ ≤ k * (a*b*c)^2 := by gcongr <;> omega
    _ ≤ 13 * X * (b-a) * (c-b) * (c-a) * P^2 := by
      rw [show 13*X*(b-a)*(c-b)*(c-a)*P^2 = 13*L*P^2 by unfold L; ring]
      linarith only [eq, ku, abs_le.mp he']

private lemma fourInt {P X H a b c d A B C D : ℤ}
    (hp : 0 < P) (hh : 0 < H) (hP : 4000*H ≤ P) (hx : 100*H*P^2 ≤ X)
    (ha : P ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 2*P)
    (ea : X ≤ a^2*A ∧ a^2*A ≤ X + H) (eb : X ≤ b^2*B ∧ b^2*B ≤ X + H)
    (ec : X ≤ c^2*C ∧ c^2*C ≤ X + H) (ed : X ≤ d^2*D ∧ d^2*D ≤ X + H) :
    P^4 ≤ 13 * X * (d-a)^3 ∧ P^5 ≤ 34 * X * (d-a)^6 := by
  obtain ⟨l₁,k₁,e₁,E₁,T₁⟩ := triple hp hh hx ha hab hbc (by omega) ea eb ec
  obtain ⟨l₂,k₂,e₂,E₂,T₂⟩ := triple hp hh hx (by omega) hbc hcd hd eb ec ed
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  have d0 : 0 < d := by omega
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have x0 : 0 < b-a := by omega
  have y0 : 0 < c-b := by omega
  have z0 : 0 < d-c := by omega
  have u0 : 0 < c-a := by omega
  have v0 : 0 < d-b := by omega
  have w0 : 0 < d-a := by omega
  constructor
  · refine l₁.trans ?_
    rw [show 13*X*(d-a)^3 = 13*X*(d-a)*(d-a)*(d-a) by ring]
    gcongr; omega
  let J := (d-c)*(d-b)*k₁ - (b-a)*(c-a)*k₂
  let E := (d-c)*(d-b)*d^2*e₁ - (b-a)*(c-a)*a^2*e₂
  let M := X*(b-a)*(c-b)*(d-c)*(d-a)
  let L := M*(c-a)*(d-b)
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 < L := by unfold L; positivity
  have eq : J*(a*b*c*d)^2 = L * main4 a b c d + E := by
    unfold J E L M main4
    unfold main3 at T₁ T₂
    linear_combination (d-c)*(d-b)*d^2*T₁ - (b-a)*(c-a)*a^2*T₂
  have h₁ : 128*H*P^3*(d-c) ≤ M := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ) < 13 by decide)
    calc
      _ = (1664*H)*P^3*(d-c) := by ring
      _ ≤ P*P^3*(d-c) := by gcongr; omega
      _ = P^4*(d-c) := by ring
      _ ≤ 13*X*(b-a)*(c-b)*(c-a)*(d-c) := by gcongr
      _ = 13*X*(b-a)*(c-b)*(d-c)*(c-a) := by ring
      _ ≤ 13*X*(b-a)*(c-b)*(d-c)*(d-a) := by gcongr
      _ = M*13 := by unfold M; ring
  have h₂ : 128*H*P^3*(b-a) ≤ M := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ) < 13 by decide)
    calc
      _ = (1664*H)*P^3*(b-a) := by ring
      _ ≤ P*P^3*(b-a) := by gcongr; omega
      _ = P^4*(b-a) := by ring
      _ ≤ 13*X*(c-b)*(d-c)*(d-b)*(b-a) := by gcongr
      _ = 13*X*(b-a)*(c-b)*(d-c)*(d-b) := by ring
      _ ≤ 13*X*(b-a)*(c-b)*(d-c)*(d-a) := by gcongr
      _ = M*13 := by unfold M; ring
  have hE : |E| ≤ L*(2*P^3) := by
    unfold E
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul ((b-a)*(c-a)*a^2), abs_of_pos (show 0 < (d-c)*(d-b)*d^2 by positivity),
      abs_of_pos (show 0 < (b-a)*(c-a)*a^2 by positivity)]
    calc
      _ ≤ (d-c)*(d-b)*(2*P)^2*(32*H*P^4*(c-a)) +
          (b-a)*(c-a)*(2*P)^2*(32*H*P^4*(d-b)) := by gcongr; omega
      _ = 128*H*P^3*(d-c)*((c-a)*(d-b)*P^3) +
          128*H*P^3*(b-a)*((c-a)*(d-b)*P^3) := by ring
      _ ≤ M*((c-a)*(d-b)*P^3) + M*((c-a)*(d-b)*P^3) := by gcongr
      _ = _ := by unfold L; ring
  obtain ⟨low,high⟩ := plain4 hp ha hab hbc hcd hd
  have jl : L * (4*P^3) ≤ L * main4 a b c d := by gcongr
  have ju : L * main4 a b c d ≤ L * (32*P^3) := by gcongr
  have hj : 0 < J := by
    by_contra! hn
    have jj := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (a*b*c*d))
    have pos : 0 < L*P^3 := by positivity
    linarith only [jj, eq, abs_le.mp hE, jl, pos]
  apply le_of_mul_le_mul_right _ (show 0 < P^3 by positivity)
  calc
    P^5 * P^3 = 1*(P*P*P*P)^2 := by ring
    _ ≤ J * (a*b*c*d)^2 := by gcongr <;> omega
    _ ≤ 34 * L * P^3 := by linarith only [eq, ju, abs_le.mp hE]
    _ ≤ _ := by
      unfold L M
      rw [show 34*X*(d-a)^6 = 34*(X*(d-a)*(d-a)*(d-a)*(d-a)*(d-a)*(d-a)) by ring]
      gcongr <;> omega

/-- Four large square multiples in a short interval force both spacing inequalities. -/
theorem four {X H a b c d A B C D : ℕ}
    (hh : 0 < H) (ha : 4000*H < a) (hA : 128*H < A)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 2*a)
    (ea : X < a*a*A ∧ a*a*A ≤ X+H) (eb : X < b*b*B ∧ b*b*B ≤ X+H)
    (ec : X < c*c*C ∧ c*c*C ≤ X+H) (ed : X < d*d*D ∧ d*d*D ≤ X+H) :
    a^4 ≤ 13 * X * (d-a)^3 ∧ a^5 ≤ 34 * X * (d-a)^6 := by
  have a0 : 0 < a := by omega
  have hx : 100 * H * a^2 ≤ X := by
    have h1 : 100*H*a^2 + H ≤ X + H := calc
      _ ≤ 100*H*a^2 + H * a^2 := by
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ = a * a * (101*H) := by ring
      _ ≤ a * a * A := by gcongr; omega
      _ ≤ _ := ea.2
    omega
  have conv {p m : ℕ} (e : X < p*p*m ∧ p*p*m ≤ X+H) :
      (X:ℤ) ≤ (p:ℤ)^2*m ∧ (p:ℤ)^2*m ≤ X+H := by
    rw [sq]; exact_mod_cast And.intro e.1.le e.2
  have r := fourInt (P := (a:ℤ)) (H := H) (by exact_mod_cast a0) (by exact_mod_cast hh)
    (by exact_mod_cast ha.le) (by exact_mod_cast hx) (le_refl _) (by exact_mod_cast hab)
    (by exact_mod_cast hbc) (by exact_mod_cast hcd) (by exact_mod_cast hd)
    (conv ea) (conv eb) (conv ec) (conv ed)
  rw [← Int.ofNat_sub (by omega : a ≤ d)] at r
  exact_mod_cast r

end Erdos208.Spacing
