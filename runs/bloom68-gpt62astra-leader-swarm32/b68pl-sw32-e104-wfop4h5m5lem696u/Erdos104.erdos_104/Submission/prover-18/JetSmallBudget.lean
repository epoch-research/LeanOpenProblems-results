import Submission.JetTrim

/-! # Parameter choices for the low-contact estimate -/

open Finset Polynomial
open scoped WithZero Polynomial.Bivariate

namespace Erdos104.JetInterpolation

/-- Sufficient size for the low-contact estimate at reciprocal density `1/q`;
linear in the normalized moving complexity `X` at fixed `K,q`. -/
def lowThreshold (X K q : ℕ) : ℕ := 24*K*q + 2*q*K*((4+3*(24*K*q))*X+2)

variable {k F V J I : Type*} [Field k] [Field F] [Algebra k F]

open scoped Classical in
/-- Quantitative low-degree pruning for all true contacts regular at unramified
places. In contrast to the high-order estimate, the ordinate interpolation degree
can be held constant and the abscissa degree proportional to `n` with a small
fixed constant of proportionality. -/
theorem low_count [CharZero F] [Infinite V] [Fintype I] {S : PoleResidues k F V} {O : ResidueRings S}
    {x y : I → F} (hinj : Function.Injective x) {K q H X : ℕ}
    (hH : 0<H) (hK : 0<K) (hq : 0<q) (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ X*H)
    {E₀ Δ : V →₀ ℕ} (hE : mass V E₀ ≤ X*H) (hd : 0 < mass V Δ)
    (bank : ∀ l : ℕ, mass V Δ*(l+1) ≤ Module.finrank k (S.bounded (E₀+l•Δ)))
    (T : Finset J) (l r : J → I) (p : J → V) (hT : ∀ j ∈ T, Contact O (p j) (x (l j)) (y (l j)) (x (r j)) (y (r j)))
    (hKi : ∀ i v, (T.filter fun j => (l j=i ∨ r j=i) ∧ p j=v).card ≤ K)
    (hp : ∀ i j, (T.filter fun a => l a=i ∧ r a=j).card ≤ K*H)
    (hn : lowThreshold X K q ≤ Fintype.card I) : q*T.card ≤ (Fintype.card I)^2*H := by
  classical
  let n := Fintype.card I
  let b := 24*K*q
  let a := 2*n/b+1
  have hb : 0 < b := by dsimp [b]; positivity
  have hbN : b ≤ n := (Nat.le_add_right ..).trans hn
  have hAb : 2*n ≤ a*b := by
    have hh := Nat.mod_add_div (2*n) b; have hlt := Nat.mod_lt (2*n) hb
    dsimp [a]; rw [add_mul,one_mul,mul_comm (2*n/b) b]; omega
  have hA : a*b ≤ 3*n := calc
    _ = (2*n/b)*b+b := by dsimp [a]; ring
    _ ≤ 2*n+n := Nat.add_le_add (Nat.div_mul_le_self ..) hbN
    _ = _ := by ring
  have hdims : 2*(univ : Finset I).card ≤ (a+1)*(b+1) := by rw [card_univ]; exact hAb.trans (Nat.mul_le_mul (by omega) (by omega))
  have hh := small_contacts_of_ladder (O := O) (x := x) (y := y) (univ : Finset I) hinj.injOn hdims
    (fun i _ => hx i) (fun i _ => hy i) hd bank T l r p (fun _ _ => ⟨mem_univ _,mem_univ _⟩) hT K (K*H) hKi hp
  rw [card_univ] at hh; change #T ≤ K*(4*mass V E₀+3*(a*H)+3*(b*(X*H))+2)*n+K*H*(a*a) at hh
  have ha₈ : 8*q*K*a ≤ n := by
    apply Nat.le_of_mul_le_mul_left (c := 3) _ (by decide)
    exact (show 3*(8*q*K*a) = a*b by dsimp [b]; ring).trans_le hA
  have ha : a ≤ n := (Nat.le_mul_of_pos_left a (by positivity : 0<8*q*K)).trans ha₈
  have hD : 4*mass V E₀+3*(b*(X*H))+2 ≤ ((4+3*b)*X+2)*H := calc
    _ ≤ 4*(X*H)+3*(b*(X*H))+2*H := by gcongr; omega
    _ = _ := by ring
  have hM₁ : q*T.card ≤ q*K*((4+3*b)*X+2)*(n*H) + (4*q*K*a)*(n*H) := calc
    _ ≤ q*(K*(4*mass V E₀+3*(a*H)+3*(b*(X*H))+2)*n+K*H*(a*a)) := Nat.mul_le_mul_left _ hh
    _ ≤ q*(K*(((4+3*b)*X+2)*H+3*(a*H))*n+K*H*(a*n)) := Nat.mul_le_mul_left _ <| Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    _ = _ := by ring
  have hX : 2*q*K*((4+3*b)*X+2) ≤ n := (Nat.le_add_left ..).trans hn
  rw [show 2*q*K*((4+3*b)*X+2) = 2*(q*K*((4+3*b)*X+2)) by ring] at hX
  rw [show 8*q*K*a = 2*(4*q*K*a) by ring] at ha₈
  exact hM₁.trans <| calc
    _ = (q*K*((4+3*b)*X+2)+4*q*K*a)*(n*H) := by ring
    _ ≤ n*(n*H) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Erdos104.JetInterpolation
