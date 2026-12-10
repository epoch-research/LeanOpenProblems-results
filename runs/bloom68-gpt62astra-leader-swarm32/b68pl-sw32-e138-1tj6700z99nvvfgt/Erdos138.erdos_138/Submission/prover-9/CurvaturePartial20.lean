import FormalConjecturesUtil
open scoped BigOperators
namespace Erdos138.Curve

def bin (S U x : ℕ) : ℕ := S * (x % U) / U
def word (S B m x : ℕ) : Fin m → ℕ := fun i ↦ bin S (B ^ (i.val + 1)) x
def digit (B i x : ℕ) : ℤ := Int.ofNat (x / B^i % B)
def energy (B m x : ℕ) : ℤ := ∑ i : Fin m, (digit B i.val x)^2

private lemma scale_rem_bound {S U x y : ℕ} (hU : 0 < U) (hxy : bin S U x = bin S U y) :
    |(S:ℤ) * (((x % U : ℕ):ℤ) - ((y % U : ℕ):ℤ))| < U := by
  change S * (x % U) / U = S * (y % U) / U at hxy
  have h₁ : (↑((S * (x % U)) % U) : ℤ) + U * (S * (x % U) / U : ℕ) = S * (x % U : ℕ) := by
    exact_mod_cast Nat.mod_add_div (S * (x % U)) U
  have h₂ : (↑((S * (y % U)) % U) : ℤ) + U * (S * (y % U) / U : ℕ) = S * (y % U : ℕ) := by
    exact_mod_cast Nat.mod_add_div (S * (y % U)) U
  have hx := Nat.mod_lt (S*(x%U)) hU
  have hy := Nat.mod_lt (S*(y%U)) hU
  rw [hxy] at h₁
  rw [mul_sub, abs_lt]
  constructor <;> omega

private lemma quotient_secants {a d U S k : ℕ} (hU : 0 < U) (hSk : 2*k ≤ S)
    (r s t u : Fin k)
    (h₁ : bin S U (a+s.val*d) = bin S U (a+r.val*d))
    (h₂ : bin S U (a+t.val*d) = bin S U (a+u.val*d)) :
    ((s.val:ℤ)-r.val) * ((((a+t.val*d)/U:ℕ):ℤ) - (((a+u.val*d)/U:ℕ):ℤ)) =
    ((t.val:ℤ)-u.val) * ((((a+s.val*d)/U:ℕ):ℤ) - (((a+r.val*d)/U:ℕ):ℤ)) := by
  let q (x : Fin k) : ℤ := ((a+x.val*d)/U:ℕ)
  let z (x : Fin k) : ℤ := ((a+x.val*d)%U:ℕ)
  have hs (x : Fin k) : z x + U*q x = a + (x.val:ℤ)*d := by
    simpa [z,q] using congrArg (fun (j:ℕ) ↦ (j:ℤ)) (Nat.mod_add_div (a+x.val*d) U)
  set h : ℤ := (s.val:ℤ) - r.val
  set i : ℤ := (t.val:ℤ) - u.val
  let v := h*(q t-q u)-i*(q s-q r)
  have z₁ : |(S:ℤ)*(z s-z r)|<U := scale_rem_bound hU h₁
  have z₂ : |(S:ℤ)*(z t-z u)|<U := scale_rem_bound hU h₂
  have hh : |h| ≤ k := by dsimp [h]; rw [abs_le]; omega
  have hi : |i| ≤ k := by dsimp [i]; rw [abs_le]; omega
  have hk : 0 < (k:ℤ) := by have:=r.isLt; omega
  have hzq₁ : (z s-z r)+(U:ℤ)*(q s-q r) = h*d := by
    dsimp [h]; linear_combination hs s - hs r
  have hzq₂ : (z t-z u)+(U:ℤ)*(q t-q u) = i*d := by
    dsimp [i]; linear_combination hs t - hs u
  have hzq : (S:ℤ)*U*v=i*(S*(z s-z r))-h*(S*(z t-z u)) := by
    dsimp [v]; linear_combination S*h*hzq₂-S*i*hzq₁
  have hand : |(S:ℤ)*U*v| < (2*k:ℤ)*U := calc
    _ ≤ |i*(S*(z s-z r))| + |h*(S*(z t-z u))| := hzq ▸ abs_sub ..
    _ = _ := by rw [abs_mul,abs_mul h _]
    _ < (k:ℤ)*U+k*U := add_lt_add
       (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi (abs_nonneg _)) (mul_lt_mul_of_pos_left z₁ hk))
       (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) (mul_lt_mul_of_pos_left z₂ hk))
    _ = _ := by ring
  have hzero : v=0 := by
    by_contra hne
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (S:ℤ)*U)] at hand
    have hone := Int.one_le_abs hne
    have hSk' : (2*k:ℤ) ≤ S := by exact_mod_cast hSk
    have hh₁ := mul_le_mul_of_nonneg_right hSk' (Int.natCast_nonneg U)
    have hh₂ := mul_le_mul_of_nonneg_left hone (show 0 ≤ (S:ℤ)*U by positivity)
    linarith
  exact sub_eq_zero.mp hzero

theorem digit_secants {a d B S m k : ℕ} (hB : 0 < B) (hS : 2*k ≤ S)
    (r s t u : Fin k)
    (h₁ : word S B m (a+s.val*d) = word S B m (a+r.val*d))
    (h₂ : word S B m (a+t.val*d) = word S B m (a+u.val*d)) (j : Fin m) :
    ((s.val:ℤ)-r.val) * (digit B j.val (a+t.val*d) - digit B j.val (a+u.val*d)) =
    ((t.val:ℤ)-u.val) * (digit B j.val (a+s.val*d) - digit B j.val (a+r.val*d)) := by
  let Q (i : ℕ) (t : Fin k) : ℤ := ((a+t.val*d)/B^i : ℕ)
  have hQ (i : ℕ) (hi : i ≤ m) :
      ((s.val:ℤ)-r.val) * (Q i t - Q i u) = ((t.val:ℤ)-u.val) * (Q i s - Q i r) := by
    cases i with
    | zero => simp [Q]; ring
    | succ i =>
      exact quotient_secants (U:=B^(i+1)) (by positivity) hS r s t u
        (congrFun h₁ ⟨i,by omega⟩) (congrFun h₂ ⟨i,by omega⟩)
  have hd (x : Fin k) : digit B j.val (a+x.val*d) = Q j.val x - B * Q (j.val+1) x := by
    have h := Nat.mod_add_div ((a+x.val*d)/B^j.val) B
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h
    have h' := congrArg (fun (j:ℕ) ↦ (j:ℤ)) h
    push_cast at h'
    change _ = (( (a+x.val*d)/B^j.val : ℕ ):ℤ) - B*(((a+x.val*d)/B^(j.val+1):ℕ):ℤ)
    simp only [digit,Int.ofNat_eq_natCast,Int.natCast_mod, Int.natCast_ediv, Nat.cast_add, Nat.cast_mul,Nat.cast_pow]
    linarith
  simp_rw [hd]
  linear_combination hQ j.val j.isLt.le - B * hQ (j.val+1) (by omega)

theorem digits_distinguish {B m n n' : ℕ} (_hB : 0 < B) (hn : n < B^m) (hn' : n' < B^m)
    (hne : n ≠ n') : ∃ j : Fin m, digit B j.val n ≠ digit B j.val n' := by
  by_contra! h
  suffices hn0 : ∀ x i : ℕ, i ≤ m → (x = n ∨ x = n') → x/B^i = n/B^i by
    have := hn0 n' 0 (Nat.zero_le _) (Or.inr rfl)
    simp at this
    exact hne this.symm
  intro x i hi hx
  have aux : ∀ l : ℕ, l ≤ m → x / B^(m-l) = n / B^(m-l) := by
    intro l
    induction l with
    | zero =>
      intro _
      have hx' : x < B^m := by rcases hx with rfl | rfl <;> assumption
      simp [Nat.div_eq_of_lt hx', Nat.div_eq_of_lt hn]
    | succ l ih =>
      intro hl
      let j := m-(l+1)
      have hidx : m-l = j+1 := by dsimp [j]; omega
      have hjm : j < m := by dsimp [j]; omega
      have hh := ih (by omega)
      rw [hidx,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hh
      have hh' : x /B^j % B = n/B^j % B := by
        rcases hx with rfl | rfl
        · rfl
        · have hd := h ⟨j,hjm⟩
          dsimp [digit] at hd
          exact_mod_cast hd.symm
      change x/B^j=n/B^j
      calc
        _ = (x/B^j % B)+B*(x/B^j/B) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [hh,hh']; exact Nat.mod_add_div _ _
  simpa [Nat.sub_sub_self hi] using aux (m-i) (Nat.sub_le ..)

end Erdos138.Curve
