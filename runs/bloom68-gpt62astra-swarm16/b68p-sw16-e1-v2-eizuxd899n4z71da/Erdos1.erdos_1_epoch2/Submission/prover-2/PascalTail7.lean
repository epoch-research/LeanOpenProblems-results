import FormalConjecturesUtil

/-! # A binomial suffix of positive density and arbitrarily large threshold excess -/
namespace PascalTail7
open Finset

theorem central_square_bound (n : ℕ) : (n+1) * n.centralBinom^2 ≤ (4^n)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    apply Nat.le_of_mul_le_mul_left (c := (n+1)^2)
    · calc
        (n+1)^2 * ((n.succ+1) * (n+1).centralBinom^2) =
            (n+2) * ((n+1)*(n+1).centralBinom)^2 := by rw [Nat.succ_eq_add_one]; ring
        _ = (n+2) * (2*(2*n+1)*n.centralBinom)^2 := by rw [hrec]
        _ ≤ (n+1)^2 * (16*((n+1)*n.centralBinom^2)) := by
          have h : (n+2) * (2*(2*n+1))^2 ≤ (n+1)^2 * (16*(n+1)) := by nlinarith
          nlinarith only [Nat.mul_le_mul_right (n.centralBinom^2) h]
        _ ≤ (n+1)^2 * (16*((4^n)^2)) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    · positivity

lemma row_max (n i : ℕ) : (2*n+1).choose i ≤ 2*n.centralBinom := by
  cases i with
  | zero => simp; have := Nat.centralBinom_pos n; omega
  | succ i => rw [Nat.choose_succ_succ]; have := Nat.choose_le_centralBinom i n; have := Nat.choose_le_centralBinom i.succ n; omega

set_option maxHeartbeats 1000000 in
/-- In a binomial row the threshold may be arbitrarily far above the halfway point while the suffix
still contains at least a quarter of the total. -/
theorem tail_exists (r : ℕ) : ∃ m a : ℕ, 0 < m ∧ a ≤ m ∧ m+r ≤ 2*a ∧
    2^m ≤ 4 * ∑ i ∈ Ico a (m+1), m.choose i := by
  let n : ℕ := (4*(r+1))^2
  have hnr : r ≤ n := by dsimp [n]; nlinarith
  have hb : 4*r*n.centralBinom ≤ 4^n := by
    have hsq : (4*r*n.centralBinom)^2 ≤ (4^n)^2 := calc
      _ = (4*r)^2 * n.centralBinom^2 := by ring
      _ ≤ (n+1) * n.centralBinom^2 := by gcongr; dsimp [n]; nlinarith
      _ ≤ _ := central_square_bound n
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  refine ⟨2*n+1,n+1+r,by omega,by omega,by omega,?_⟩
  let f : ℕ → ℕ := (2*n+1).choose
  have hpre : ∑ i ∈ range (n+1), f i = 4^n := Nat.sum_range_choose_halfway n
  have htot : ∑ i ∈ range ((2*n+1)+1), f i = 2^((2*n)+1) := Nat.sum_range_choose _
  have hp : 2^((2*n)+1) = 2*(4^n) := by rw [pow_succ, pow_mul]; ring
  have hg : ∑ i ∈ Ico (n+1) (n+1+r), f i ≤ r*(2*n.centralBinom) := calc
    _ ≤ ∑ _i ∈ Ico (n+1) (n+1+r), 2*n.centralBinom :=
      sum_le_sum fun i _ ↦ row_max n i
    _ = _ := by simp
  have ha := sum_range_add_sum_Ico f (show n+1 ≤ n+1+r by omega)
  have hc := sum_range_add_sum_Ico f (show n+1+r ≤ (2*n+1)+1 by omega)
  change 2 ^ (2*n+1) ≤ 4 * ∑ i ∈ Ico (n+1+r) ((2*n+1)+1), f i
  rw [hp] at htot ⊢
  rw [hpre] at ha
  rw [htot, ← ha] at hc
  have h2 : 2 * (r * (2*n.centralBinom)) ≤ 4^n := by rw [show 2 * (r * (2*n.centralBinom)) = 4*r*n.centralBinom by ring]; exact hb
  omega

/-- Version in the form of the terminal path count of the Pascal feedback matrix. -/
theorem tail_mass_exists (r : ℕ) : ∃ m a : ℕ, 0 < m ∧ 0 < a ∧ a ≤ m ∧ m+r ≤ 2*a ∧
    (∑ i ∈ range (m+1), if a ≤ i then m.choose i else 0) < 2^m ∧
    2^m ≤ 4 * ∑ i ∈ range (m+1), if a ≤ i then m.choose i else 0 := by
  obtain ⟨m,a,hm,ha,hs,hb⟩ := tail_exists r
  have hpos : 0 < a := by omega
  have hf : (range (m+1)).filter (fun i => a ≤ i) = Ico a (m+1) := by
    ext i
    simp [and_comm]
  refine ⟨m,a,hm,hpos,ha,hs,?_⟩
  rw [← sum_filter, hf]
  refine ⟨?_,hb⟩
  have hp : 1 ≤ ∑ i ∈ range a, m.choose i := by
    simpa using (single_le_sum (f := fun i => m.choose i) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hpos))
  have he := sum_range_add_sum_Ico m.choose (show a ≤ m+1 by omega)
  rw [Nat.sum_range_choose] at he
  omega

end PascalTail7
