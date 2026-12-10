import FormalConjecturesUtil

namespace E97
noncomputable section
abbrev State := Fin 4 → Fin 8
def eps : ℝ := 1 / (2:ℝ)^120
def rho : ℝ := eps^2
def a : ℝ := 1-rho
def b : ℝ := 1-4*rho
def h0 : ℝ := 2*(a+b)
def h1 : ℝ := 2+4*a*b
def h2 : ℝ := h0
def H : Polynomial ℂ := Polynomial.X^3 + Polynomial.C (h2:ℂ)*Polynomial.X^2 + Polynomial.C (h1:ℂ)*Polynomial.X + Polynomial.C (h0:ℂ)
def ht : ℝ := 1 / (2:ℝ)^21
def ell : ℝ := 1-ht^2/2
abbrev Vect := ℂ × ℂ × ℂ
def shift (v : Vect) : Vect := (-(h0:ℂ) * v.2.2, v.1-(h1:ℂ)*v.2.2, v.2.1-(h2:ℂ)*v.2.2)
def spin (u : ℂ) (v : Vect) : Vect := v + u • shift v
def weight (v : Vect) : ℂ := (-1 - Complex.I*(ht:ℂ)/2)*v.1 + ((1+(ell:ℂ))+Complex.I*(ht:ℂ))*v.2.1 + (-2*(ell:ℂ)-2*Complex.I*(ht:ℂ))*v.2.2
def pref (u : Fin 8 → ℂ) (v : Vect) (n : ℕ) : Vect := Nat.rec v (fun j w => spin (u (Fin.ofNat 8 j)) w) n
def vec (U : Fin 4 → Fin 8 → ℂ) (s : State) : Vect := pref (U 3) (pref (U 2) (pref (U 1) (pref (U 0) (1,0,0) (s 0).val) (s 1).val) (s 2).val) (s 3).val
def site (U : Fin 4 → Fin 8 → ℂ) (s : State) : ℂ := weight (vec U s)
end
end E97
