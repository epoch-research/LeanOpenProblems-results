import Submission.Interface
/-! Padding and coprimality for an alias-separated block. -/
namespace E1

/-- A full block at one fresh modulus. -/
structure Block (H : ℕ) where
  m : ℕ
  p : ℕ
  hp : 0 < p
  gain : 17 * p ≤ 16 * 2^m
  u : Fin m → ℤ
  ub : ∀ i, |u i| ≤ 2 * (p : ℤ)
  large_of_eq : ∀ (δ : Fin m → ℤ) (k : ℤ), (∀ i, |δ i| ≤ 1) →
    (∑ i, δ i * u i) = k * (p : ℤ) →
      (∀ i, δ i = 0) ∨ (H : ℤ) ≤ |k|

private theorem dig_bound {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, |d i| ≤ 1) :
    |∑ i, d i * (2:ℤ) ^ i.val| ≤ (2:ℤ)^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i => d i.castSucc) (fun i => hd i.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hb : |d (Fin.last n) * (2:ℤ)^n| ≤ (2:ℤ)^n := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^n)]
      simpa using mul_le_mul_of_nonneg_right (hd (Fin.last n)) (show (0:ℤ) ≤ 2^n by positivity)
    have ha := abs_add_le (∑ i : Fin n, d i.castSucc * (2:ℤ)^i.val) (d (Fin.last n) * 2^n)
    rw [pow_succ]
    linarith

private theorem dig_zero {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, |d i| ≤ 1)
    (hz : (∑ i, d i * (2:ℤ)^i.val) = 0) : ∀ i, d i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at hz
    simp only [Fin.val_castSucc, Fin.val_last] at hz
    have hl := dig_bound (fun i : Fin n => d i.castSucc) (fun i => hd i.castSucc)
    have hlast : d (Fin.last n) = 0 := by
      by_contra nh
      have ha : 0 < |d (Fin.last n)| := abs_pos.mpr nh
      have he : |d (Fin.last n)| = 1 := by have := hd (Fin.last n); omega
      have hterm : d (Fin.last n) * 2^n = -(∑ i : Fin n, d i.castSucc * 2^i.val) := by linarith
      have h := congrArg abs hterm
      simp [he, abs_mul] at h
      omega
    simp [hlast] at hz
    exact Fin.lastCases hlast (ih _ (fun i => hd i.castSucc) hz)

private theorem core_bound {H : ℕ} (A : Inner H) (d : Fin A.m → ℤ) (hd : ∀ i, |d i| ≤ 1) :
    |∑ i, d i * A.u i| ≤ (2 * A.m * A.D : ℕ) := calc
  _ ≤ ∑ i, |d i * A.u i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _i : Fin A.m, 2*(A.D : ℤ) := Finset.sum_le_sum (by
    intro i _
    rw [abs_mul]
    calc |d i| * |A.u i| ≤ 1 * |A.u i| := mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
         _ ≤ _ := by simpa using A.ub i)
  _ = _ := by simp; ring

set_option maxHeartbeats 500000 in
private def padded {H : ℕ} (A : Inner H) (t p : ℕ) (hp : 0 < p)
    (hg : 17*p ≤ 16*2^(A.m+t)) (hx : A.D * 2^t + 2*A.m*A.D < p)
    (hbig : 2*(A.D : ℤ) ≤ (p : ℤ)) : Block H := by
  let E := 2*A.m*A.D
  have hD := A.hD
  let u : Fin (A.m+t) → ℤ := Fin.addCases (fun i => A.h i * p + A.u i)
    (fun j => (A.D : ℤ)*2^j.val)
  have hpz : (0:ℤ) < p := by exact_mod_cast hp
  have hdZ : (0:ℤ) ≤ A.D := by positivity
  have hub : ∀ i, |u i| ≤ 2*(p:ℤ) := Fin.addCases (motive := fun i => |u i| ≤ 2*(p:ℤ)) (fun a => by
    simp only [u, Fin.addCases_left]
    calc |A.h a * (p:ℤ) + A.u a| ≤ |A.h a| * p + |A.u a| := by
            simpa [abs_mul,abs_of_pos hpz] using abs_add_le (A.h a * (p:ℤ)) (A.u a)
         _ ≤ 1 * (p:ℤ) + 2 * (A.D:ℤ) := add_le_add (mul_le_mul_of_nonneg_right (A.hb a) hpz.le) (A.ub a)
         _ ≤ _ := by linarith) (fun j => by
    simp only [u, Fin.addCases_right]
    rw [abs_of_nonneg (by positivity)]
    have hpt : (2:ℤ)^j.val ≤ 2^t := by exact pow_le_pow_right₀ (by norm_num) j.isLt.le
    have hxZ : (A.D:ℤ)*2^t + (E:ℤ) < p := by exact_mod_cast hx
    linarith [mul_le_mul_of_nonneg_left hpt hdZ, (show (0:ℤ) ≤ E by positivity)])
  refine ⟨A.m+t,p,hp,hg,u,hub, ?_⟩
  intro δ k hδ eq
  let d := fun i : Fin A.m => δ (i.castAdd t)
  let e := fun j : Fin t => δ (j.natAdd A.m)
  have hd (i) : |d i| ≤ 1 := hδ _
  have he (j) : |e j| ≤ 1 := hδ _
  let s := ∑ i, d i * A.u i
  let c := ∑ i, d i * A.h i
  let y := ∑ j, e j * (2:ℤ)^j.val
  have hraw : s + (A.D : ℤ)*y = (k-c)*(p:ℤ) := by
    rw [Fin.sum_univ_add] at eq
    simp only [u, Fin.addCases_left, Fin.addCases_right] at eq
    change (∑ i, d i * (A.h i * (p:ℤ) + A.u i)) + (∑ j, e j * ((A.D:ℤ) * 2^j.val)) = _ at eq
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul] at eq
    have hpad : (∑ j, e j * ((A.D:ℤ) * 2^j.val)) = (A.D:ℤ)*y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    dsimp only [c,s,y] at *
    simp only [← mul_assoc] at hpad
    linear_combination eq - hpad
  have hs : |s| ≤ (E:ℤ) := core_bound A d hd
  have hy : |y| ≤ (2:ℤ)^t - 1 := dig_bound e he
  have hbound : |s + (A.D:ℤ)*y| < p := by
    have h1 := abs_add_le s ((A.D:ℤ)*y)
    rw [abs_mul, abs_of_nonneg hdZ] at h1
    have h2 := mul_le_mul_of_nonneg_left hy hdZ
    have hxZ : (A.D:ℤ)*2^t + (E:ℤ) < p := by exact_mod_cast hx
    linarith
  have hz : s+(A.D:ℤ)*y=0 := Int.eq_zero_of_abs_lt_dvd ⟨k-c, by rw [hraw, mul_comm]⟩ hbound
  have hkc : k = c := by
    have h := eq_zero_or_eq_zero_of_mul_eq_zero (hraw.symm.trans hz)
    rcases h with h|h
    · omega
    · omega
  have hdiv : (A.D:ℤ) ∣ s := ⟨-y, by linarith⟩
  rcases A.large_of_dvd d hd hdiv with hall|hheight
  · left
    have hsz : s=0 := by simp [s,hall]
    have hnD : (A.D:ℤ) ≠ 0 := by omega
    have hyz : y=0 := by
      rw [hsz, zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left hnD
    have hel := dig_zero e he hyz
    exact Fin.addCases hall hel
  · right; exact hkc ▸ hheight


set_option maxHeartbeats 1500000 in
/-- Power-of-two padding makes the modulus coprime to an arbitrary earlier product,
    while the quotient of every surviving alias is the core drift. -/
theorem block_of_inner {H : ℕ} (A : Inner H) (M : ℕ) (hM : 0 < M) :
    ∃ B : Block H, Nat.Coprime B.p M := by
  let E := 2 * A.m * A.D
  let t := 17*(E+M+1)
  let X := A.D * 2^t + E
  let p := 1 + M*(X/M+1)
  have hmul := Nat.mod_add_div X M
  have hmod := Nat.mod_lt X hM
  have hX : X < p := by dsimp only [p]; rw [Nat.mul_add_one]; omega
  have hpU : p ≤ X+M+1 := by dsimp only [p]; rw [Nat.mul_add_one]; omega
  have hp : 0 < p := Nat.zero_lt_of_lt hX
  have hcp : Nat.Coprime p M := (Nat.coprime_add_mul_left_left 1 M _).mpr (Nat.coprime_one_left _)
  have hD := A.hD
  have ht : 17*(E+M+1) < 2^t := Nat.lt_two_pow_self
  have hQ : 2 ≤ 2^t := by omega
  have hDQ : 2^t ≤ A.D * 2^t := by simpa using Nat.mul_le_mul_right (2^t) hD
  have hg : 17*p ≤ 16*2^(A.m+t) := by
    have hh : 18*A.D ≤ 16*2^A.m := by have := A.gain; omega
    have hh' := Nat.mul_le_mul_right (2^t) hh
    dsimp only [X] at hpU
    rw [pow_add]
    nlinarith only [ht, hDQ, hpU, hh']
  have hbig : (2:ℤ)*(A.D:ℤ) ≤ (p : ℤ) := by
    have h2 := Nat.mul_le_mul_left A.D hQ
    dsimp only [X] at hX
    exact_mod_cast (show 2*A.D ≤ p by omega)
  exact ⟨padded A t p hp hg hX hbig, hcp⟩

end E1
