import Submission.Transfer

namespace SumWalk

/-- A single site with displacement one. -/
@[reducible] def one : Fragment 1 where
  n := 1
  hn := by decide
  b := 1
  bpos := by decide
  bound := by decide
  bodd := odd_one
  d := fun _ => 1
  dbound := by intro i; decide
  transfer := by
    intro h z e hh he heq
    have ha := abs_le.mp (he 0)
    simp only [dot, Fin.sum_univ_one, mul_one, pow_one] at heq
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · intro hz
      rw [Fin.sum_univ_one, one_mul]
      omega
    · intro hh0 i
      rw [Subsingleton.elim i (0 : Fin 1)]
      omega

@[simp] theorem one_n : one.n = 1 := rfl
@[simp] theorem one_b : one.b = 1 := rfl

private theorem dot_cons_twice {n : ℕ} (e : Fin (n + 1) → ℤ) (a : ℤ) (d : Fin n → ℤ) :
    dot e (Fin.cons a (fun i => 2 * d i)) = e 0 * a + 2 * dot (fun i => e i.succ) d := by
  simp only [dot, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, mul_left_comm]

/-- Add a fork site: one branch continues directly and the other traverses `f`. -/
@[reducible] def fork (f : Fragment 2) : Fragment 1 :=
  let U := (2 : ℤ) ^ f.n
  have hpow : (2 : ℤ) ^ (f.n + 1) = 2 * U := pow_succ' _ _
  have hU : Even U := even_two.pow_of_ne_zero f.hn.ne'
  have hb : f.b ≤ U := f.bound
  { n := f.n + 1
    hn := Nat.zero_lt_succ _
    b := U + f.b
    bpos := add_pos (pow_pos (by decide : 0 < (2 : ℤ)) _) f.bpos
    bound := by rw [hpow]; linarith only [hb]
    bodd := hU.add_odd f.bodd
    d := Fin.cons (U - f.b) (fun i => 2 * f.d i)
    dbound := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, abs_of_nonneg (sub_nonneg.mpr hb), hpow]
        linarith only [hb, f.bpos]
      · rw [Fin.cons_succ, abs_mul, hpow]
        simpa using mul_le_mul_of_nonneg_left (f.dbound j) (by decide : 0 ≤ (2 : ℤ))
    transfer := by
      intro h z e hh he heq
      let t : Fin f.n → ℤ := fun i => e i.succ
      rw [dot_cons_twice, hpow] at heq
      have balance : (h - e 0) * f.b = (2 * z - (h + e 0)) * U - 2 * dot t f.d := by
        linear_combination heq
      -- The right side is even, while `f.b` is odd, so `h` and `e 0` have the same parity.
      have hp : Even ((h - e 0) * f.b) := by
        rw [balance]
        exact (hU.mul_left _).sub (even_two_mul _)
      have hm : Even (h - e 0) :=
        (Int.even_mul.mp hp).resolve_right (Int.not_even_iff_odd.mpr f.bodd)
      let x := (h + e 0) / 2
      let y := (h - e 0) / 2
      have hx : 2 * x = h + e 0 :=
        Int.two_mul_ediv_two_of_even (Int.even_add.mpr (Int.even_sub.mp hm))
      have hy : 2 * y = h - e 0 := Int.two_mul_ediv_two_of_even hm
      have ha := abs_le.mp (he 0)
      have hx0 : 0 ≤ x := by omega
      have hy0 : 0 ≤ y := by omega
      have hxy : x + y = h := by omega
      have childEq : y * f.b + dot t f.d = (z - x) * U := by
        rw [← hx, ← hy] at balance
        linarith only [balance]
      obtain ⟨⟨hz0, hzy⟩, hall, hzero⟩ := f.transfer y (z - x) t hy0 (fun i => he i.succ) childEq
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · intro hz
        have hs := hall (show z - x = y by omega)
        rw [Fin.sum_univ_succ, one_mul]
        change e 0 + (∑ i, t i) = h
        rw [hs]
        omega
      · intro hh0 i
        refine Fin.cases ?_ (fun j => ?_) i
        · omega
        · exact hzero (by omega) j }

@[simp] theorem fork_n (f : Fragment 2) : (fork f).n = f.n + 1 := rfl
@[simp] theorem fork_b (f : Fragment 2) : (fork f).b = (2 : ℤ) ^ f.n + f.b := rfl

end SumWalk
