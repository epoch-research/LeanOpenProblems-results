import Submission.JetCore

/-! # Finite parameter choices for the high-contact budget

There is no need for real powers of `n` or a uniform genus constant.  Choose the
sample's first degree linear in the moving complexity `X`; its square is `o(n)`
under the sparse-frame hypothesis `X=o(√n)`. All other constants are chosen
before `X` and `n`.
-/

open Finset Polynomial
open scoped Polynomial.Bivariate

namespace Erdos104.JetInterpolation

/-- Inner degree for the high-order sample equation. -/
def highA (b X : ℕ) := (4+3*b)*X+2
/-- Outer degree for the high-order sample. -/
def highB (K q : ℕ) := 16*K*q
/-- Explicit input size threshold. -/
def highThreshold (a b K q U : ℕ) :=
  a*(8*K*q) + (4*q*q*K)*((b+2)*(4*K)+K)*a + (4*q*q*K*(b*b))^2*U*(a+b+1)^2

private theorem high_arith {K q X U H n d E G P M L : ℕ} (hH : 0 < H) (hK : 0 < K) (hq : 0 < q)
    (hE : E ≤ X*H) (hG : G ≤ X*H) (hP : P ≤ K*H) (hm : n*H ≤ q*d) :
    let b := highB K q
    let a := highA b X
    let k := a*(8*K*q)
    let cost := K*(4*E+3*(a*H)+3*(b*G)+2)*n
    highThreshold a b K q U < n → d*k ≤ cost+P*(M*k) → d*M ≤ (b+2)*cost+P*(a*a)+(b*b)*L →
      L^2 ≤ U*(a+b+1)^2*n^3*H^2 → False := by
  intro b a k cost hN hm₁ hm₂ hL
  have hp : 0<a := by dsimp [a,highA]; omega
  have hk : 0<k := by dsimp [k]; positivity
  have hH1 : 1≤H := hH
  have he : 4*E+3*(b*G)+2 ≤ a*H := calc
    _ ≤ 4*(X*H)+3*(b*(X*H))+2*H := by gcongr; omega
    _ = _ := by dsimp [a,highA]; ring
  have hc : cost ≤ 4*K*a*H*n := calc
    _ ≤ K*(4*(a*H))*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have hkc : 2*q*cost ≤ n*H*k := (Nat.mul_le_mul_left _ hc).trans_eq (by dsimp [k]; ring)
  have hcount₁ : n*H*k ≤ q*cost+q*(K*H)*(M*k) := calc
    _ ≤ q*(d*k) := (Nat.mul_le_mul_right _ hm).trans_eq (by ring)
    _ ≤ q*(cost+P*(M*k)) := Nat.mul_le_mul_left _ hm₁
    _ ≤ q*(cost+(K*H)*(M*k)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hP) _)
    _ = _ := by ring
  rw [mul_assoc 2 q] at hkc
  have hn' : n*(H*k) ≤ (2*q*K*M)*(H*k) := by
    calc
      _ = n*H*k := by ring
      _ ≤ 2*(q*(K*H)*(M*k)) := by omega
      _ = _ := by ring
  have hn := Nat.le_of_mul_le_mul_right hn' (Nat.mul_pos hH hk)
  have hn2 : n^2*H ≤ 2*q*q*K*(d*M) := calc
    _ = n*(n*H) := by ring
    _ ≤ (2*q*K*M)*(q*d) := Nat.mul_le_mul hn hm
    _ = _ := by ring
  have hNk : k < n := (Nat.le_add_right ..).trans_lt <| (Nat.le_add_right ..).trans_lt hN
  have haN : a ≤ n := by
    have h8 : 0<8*K*q := by positivity
    exact (Nat.le_mul_of_pos_right a h8).trans hNk.le
  have hmain : (b+2)*cost+P*(a*a) ≤ ((b+2)*(4*K)+K)*a*(n*H) := calc
    _ ≤ (b+2)*(4*K*a*H*n)+(K*H)*(a*n) := by gcongr
    _ = _ := by ring
  have hmcut : (4*q*q*K)*((b+2)*(4*K)+K)*a < n := by unfold highThreshold at hN; omega
  have hcut₁ : 4*q*q*K*((b+2)*cost+P*(a*a)) < n^2*H := calc
    _ ≤ 4*q*q*K*(((b+2)*(4*K)+K)*a*(n*H)) := Nat.mul_le_mul_left _ hmain
    _ = (4*q*q*K*((b+2)*(4*K)+K)*a)*(n*H) := by ring
    _ < n*(n*H) := Nat.mul_lt_mul_of_pos_right hmcut (Nat.mul_pos (Nat.zero_lt_of_lt hNk) hH)
    _ = _ := by ring
  have hLcut : (4*q*q*K*(b*b))^2*U*(a+b+1)^2 < n := by unfold highThreshold at hN; omega
  have hpos : 0 < n^3*H^2 := by have := Nat.zero_lt_of_lt hNk; positivity
  have hcut₂ : 4*q*q*K*((b*b)*L) < n^2*H := by
    by_contra! hfail
    have hh := Nat.pow_le_pow_left hfail 2
    have hloss : (4*q*q*K*((b*b)*L))^2 < (n^2*H)^2 := calc
      _ = (4*q*q*K*(b*b))^2*L^2 := by ring
      _ ≤ (4*q*q*K*(b*b))^2*(U*(a+b+1)^2*n^3*H^2) := Nat.mul_le_mul_left _ hL
      _ = ((4*q*q*K*(b*b))^2*U*(a+b+1)^2)*(n^3*H^2) := by ring
      _ < n*(n^3*H^2) := Nat.mul_lt_mul_of_pos_right hLcut hpos
      _ = _ := by ring
    omega
  have hin : 2*q*q*K*(d*M) ≤ 2*q*q*K*((b+2)*cost+P*(a*a))+2*q*q*K*((b*b)*L) :=
    (Nat.mul_le_mul_left _ hm₂).trans_eq (by ring)
  have hmul (Z : ℕ) : 4*q*q*K*Z = 2*(2*q*q*K*Z) := by ring
  rw [hmul] at hcut₁ hcut₂; omega

namespace HighContacts
variable {k F I J V : Type*} [Field k] [Field F] [Algebra k F]

open scoped Classical in
/-- A minimum-degree high-contact core cannot be larger than a quadratic
polynomial of its normalized moving complexity `X`.

`P₀` is the constant in the local packet estimate *after* summing layers. The
caller need only know it for the fixed outer degree `highB K q`, not uniformly
in that degree. -/
theorem core_size [Infinite V] [CharZero F] [Fintype I] {S : PoleResidues k F V} {A : PlaceSystem S}
    {K q X P₀ H G P : ℕ} (hH : 0 < H) (hK : 0 < K) (hq : 0 < q) {x y : I → F}
    (C : HighContacts (J := J) A x y (highB K q) K P) (U : EulerData C)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ G) (hinj : Function.Injective x)
    {E₀ Δ : V →₀ ℕ} (hd : 0 < mass V Δ)
    (bank : ∀ l : ℕ, mass V Δ*(l+1) ≤ Module.finrank k (S.bounded (E₀+l•Δ)))
    (hE : mass V E₀ ≤ X*H) (hG : G ≤ X*H) (hP : P ≤ K*H)
    (d : ℕ) (hmin : ∀ i : I, d ≤ (C.marks.filter fun j => C.r j=i).card) (hm : Fintype.card I*H ≤ q*d) :
    let b := highB K q
    let a := highA b X
    (∀ Q : F[X][Y], Irreducible Q → 0 < (Bivariate.swap Q).natDegree → (Bivariate.swap Q).natDegree ≤ a →
        0 < Q.natDegree → Q.natDegree ≤ b → ∀ T ⊆ C.marks, (∀ j ∈ T, Witness C U Q j) →
          T.card^2 ≤ P₀*(a+b+1)^2*(Fintype.card I)^3*H^2) →
      Fintype.card I ≤ highThreshold a b K q P₀ := by
  classical
  intro b a oracle; by_contra! hN
  let k₁ := a*(8*K*q)
  obtain ⟨W,-,hW⟩ := exists_subset_card_eq (s := univ (α := I)) (n := k₁) <| by
    rw [card_univ]; unfold highThreshold at hN; change a*(8*K*q) ≤ _; omega
  have hk : 2*W.card ≤ (a+1)*(b+1) := by rw [hW]; dsimp [k₁,b,highB]; nlinarith only [Nat.zero_le a,Nat.zero_le (K*q)]
  obtain ⟨M,L,hm₁,hm₂,hL⟩ := C.reduction U hx hy hinj (by dsimp [highB]; positivity) W hk hd bank d _ hmin oracle
  rw [hW] at hm₁
  exact high_arith (U := P₀) hH hK hq hE hG hP hm hN hm₁ hm₂ hL

end HighContacts
end Erdos104.JetInterpolation
