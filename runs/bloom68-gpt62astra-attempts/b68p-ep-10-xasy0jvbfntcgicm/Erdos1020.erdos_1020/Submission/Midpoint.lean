import Submission.Trace

/-! # The binomial midpoint bound for the star count -/

namespace Erdos1020.Midpoint

private lemma pair (a b m t : ℕ) (h : 2*m ≤ a+b) :
    2*m.choose t ≤ a.choose t + b.choose t := by
  wlog hab : a ≤ b generalizing a b
  · simpa [Nat.add_comm] using this b a (by omega) (by omega)
  by_cases hm : m ≤ a
  · have h₁ := Nat.choose_le_choose t hm
    have h₂ := Nat.choose_le_choose t (hm.trans hab)
    omega
  have hbal (d : ℕ) : 2*(a+d).choose t ≤ a.choose t + (a+2*d).choose t := by
    cases t with
    | zero => simp
    | succ t =>
      induction d with
      | zero => simp [two_mul]
      | succ d ih =>
        rw [show a+2*d.succ = (a+2*d+1)+1 by omega, show a+d.succ = (a+d)+1 by omega,
          Nat.choose_succ_succ (a+d) t, Nat.choose_succ_succ (a+2*d+1) t,
          Nat.choose_succ_succ (a+2*d) t]
        have h₁ := Nat.choose_le_choose t (show a+d ≤ a+2*d by omega)
        have h₂ := Nat.choose_le_choose t (show a+d ≤ a+2*d+1 by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega
  have H := hbal (m-a)
  rw [show a+(m-a)=m by omega] at H
  exact H.trans (Nat.add_le_add_left (Nat.choose_le_choose t (by omega)) _)

/-- The `s` successive Pascal summands can be paired from their ends. If their
mean index is at least `m`, their sum is at least `s * choose m t`. -/
theorem lower {s n m t : ℕ} (hs : s ≤ n) (hm : 2*m+s+1 ≤ 2*n) :
    s * m.choose t ≤ Trace.starCount n s (t+1) := by
  induction s using Nat.strong_induction_on generalizing n with
  | h s ih =>
    match s with
    | 0 => simp [Trace.starCount]
    | 1 =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simpa [Trace.starCount, Nat.choose_succ_succ] using Nat.choose_le_choose t (show m ≤ b by omega)
    | s+2 =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have H := ih s (by omega) (n := b) (by omega) (by omega)
      have J := pair (b+1-(s+2)) b m t (by omega)
      unfold Trace.starCount at *
      have eq : b-s = (b+1-(s+2))+1 := by omega
      rw [eq, Nat.choose_succ_succ] at H
      rw [Nat.choose_succ_succ b t]
      have hp := Nat.choose_le_choose (t+1) (Nat.sub_le b s)
      rw [eq, Nat.choose_succ_succ] at hp
      simp only [Nat.succ_eq_add_one, Nat.add_mul, two_mul] at *
      omega

end Erdos1020.Midpoint
