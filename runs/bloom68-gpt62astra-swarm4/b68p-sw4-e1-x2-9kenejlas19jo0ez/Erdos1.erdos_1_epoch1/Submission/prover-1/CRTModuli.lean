import Mathlib

namespace E1CRT

/-- A fixed additive shift costs at most `A / x` in relative terms after taking a
fixed power. We clear the denominator to work entirely in `ℕ`. -/
private lemma shift_bound (c n : ℕ) :
    ∃ A : ℕ, ∀ x : ℕ, 0 < x → x * (x + c)^n ≤ (x + A) * x^n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨A + c + A*c, ?_⟩
    intro x hx
    calc
      x * (x + c)^(n + 1) = (x * (x + c)^n) * (x + c) := by rw [pow_succ, mul_assoc]
      _ ≤ ((x + A) * x^n) * (x + c) := Nat.mul_le_mul_right _ (hA x hx)
      _ = (x*x + (A+c)*x + A*c) * x^n := by ring
      _ ≤ (x*x + (A+c)*x + A*c*x) * x^n :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hx) _)
      _ = (x + (A + c + A*c)) * x^(n + 1) := by ring

/-- Pairwise coprime moduli in a short interval above a power of two, with a
buffer below the interval and with prescribed coprimality at each index. -/
theorem exists_moduli (d q : ℕ) (k : Fin d → ℕ) (hk : ∀ i, 0 < k i ∧ k i ≤ q) :
    ∃ (r T Dlt : ℕ) (t : Fin d → ℕ),
      0 < r ∧ 2^(r-1) + d*(Dlt+1) ≤ T ∧
      (∀ i, T ≤ t i ∧ t i ≤ T + Dlt) ∧
      (∀ i j, i ≠ j → (t i).Coprime (t j)) ∧
      (∀ i, (t i).Coprime (k i)) ∧
      (∏ i, t i) ≤ 2*(2^(r-1))^d := by
  let L := (d + q + 1).factorial
  have hL : 0 < L := Nat.factorial_pos _
  let Dlt := L * d
  let C := d*(Dlt+1) + L + 1 + Dlt
  obtain ⟨A, hA⟩ := shift_bound C d
  let S := 2^A
  have hS : 0 < S := Nat.two_pow_pos _
  have hAS : A ≤ S := Nat.lt_two_pow_self.le
  have hpow : (S+C)^d ≤ 2*S^d := by
    apply Nat.le_of_mul_le_mul_left (c := S) _ hS
    calc
      S * (S+C)^d ≤ (S+A) * S^d := hA S hS
      _ ≤ (S+S) * S^d := Nat.mul_le_mul_right _ (Nat.add_le_add_left hAS _)
      _ = S * (2*S^d) := by ring
  let X := S + d*(Dlt+1)
  let T := L * (X / L + 1) + 1
  let t (i : Fin d) := T + L * i.val
  have hround : X ≤ T ∧ T ≤ X + L + 1 := by
    have he := Nat.mod_add_div X L
    have hm := Nat.mod_lt X hL
    dsimp only [T]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hinterval (i : Fin d) : T ≤ t i ∧ t i ≤ T + Dlt :=
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_left L i.isLt.le) _⟩
  have hcop (i : Fin d) : (t i).Coprime L := by
    change (L * (X / L + 1) + 1 + L * i.val).Coprime L
    rw [Nat.coprime_add_mul_left_left, Nat.coprime_mul_left_add_left]
    exact Nat.coprime_one_left _
  have hpair (i j : Fin d) (hij : i.val < j.val) : (t i).Coprime (t j) := by
    have hdiff : j.val - i.val ∣ L :=
      Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (by have := j.isLt; omega)
    have he : t j = t i + L * (j.val - i.val) := by
      change T + L * j.val = T + L * i.val + L * (j.val - i.val)
      rw [Nat.add_assoc T (L * i.val) _, ← Nat.mul_add L i.val _, Nat.add_sub_of_le hij.le]
    rw [he, Nat.coprime_self_add_right]
    exact (hcop i).mul_right ((hcop i).of_dvd_right hdiff)
  refine ⟨A+1, T, Dlt, t, Nat.succ_pos _, hround.1, hinterval, ?_, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpair i j h
    · exact (hpair j i h).symm
  · intro i
    apply (hcop i).of_dvd_right
    exact Nat.dvd_factorial (hk i).1 (by have := (hk i).2; omega)
  · calc
      (∏ i, t i) ≤ ∏ _i : Fin d, (S+C) := Finset.prod_le_prod' fun i _ ↦ calc
        t i ≤ T + Dlt := (hinterval i).2
        _ ≤ X + L + 1 + Dlt := Nat.add_le_add_right hround.2 _
        _ = S + C := by dsimp only [X, C]; omega
      _ = (S+C)^d := by simp
      _ ≤ 2*S^d := hpow

end E1CRT
