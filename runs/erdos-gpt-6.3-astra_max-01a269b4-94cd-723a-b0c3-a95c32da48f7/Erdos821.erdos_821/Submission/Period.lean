import Submission.Spread

/-! Period cancellation and interval discrepancy for functions of finitely many residues. -/
namespace E821.Band
open Finset
variable (b : Band)

/-- A full period has the same average as the product law. -/
private lemma sum_local_period (S : Finset b.Pr) (f : b.Res → ℂ) (hf : b.localOn S f)
    (x : b.Res) : ∑ i ∈ range (b.cardP S), f (x + i) = (b.cardP S : ℂ) * b.q.c f := by
  let P := b.cardP S
  let F (y : b.Res) := ∑ i ∈ range P, f (y + i)
  have hF : Function.Periodic F 1 := by
    intro y
    have hlast : f (y + P) = f y := by
      refine hf _ _ fun p hp => ?_
      rw [Pi.add_apply, Pi.natCast_apply, add_eq_left, ZMod.natCast_eq_zero_iff]
      exact dvd_prod_of_mem (fun p : b.Pr => p.val) hp
    have h := sum_range_succ' (fun i : ℕ => f (y + i)) P
    rw [sum_range_succ, hlast] at h
    simpa only [F, Nat.cast_zero, add_zero, add_left_inj, Nat.cast_add, Nat.cast_one,
      add_assoc, add_comm (1 : b.Res)] using h.symm
  -- CRT realizes the coordinates of any starting point on S by a natural shift.
  have hc (y : b.Res) : F y = F 0 := by
    obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun p : b.Pr => (y p).val)
      (fun p => p.val) S (fun p _ => (b.pr p).ne_zero) (fun p _ q _ hpq =>
        (Nat.coprime_primes (b.pr p) (b.pr q)).mpr fun h => hpq (Subtype.ext h))
    calc
      F y = F k := by
        refine sum_congr rfl fun i _ => hf _ _ fun p hp => ?_
        have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk p hp)
        rw [ZMod.natCast_zmod_val] at h
        simp only [Pi.add_apply, Pi.natCast_apply, h]
      _ = F 0 := by simpa using hF.nat_mul_eq k
  change F x = _
  rw [hc x, ← b.q.c_const (F 0), ← funext hc]
  simp only [F, P, Law.c_sum, Pins.c_shift, sum_const, card_range, nsmul_eq_mul]

theorem gap_local (A : ℤ) (H : ℕ) (S : Finset b.Pr) (f : b.Res → ℂ)
    (hf : b.localOn S f) (K : ℝ) (hk : 0 ≤ K) (hfK : ∀ x, ‖f x‖ ≤ K) :
    ‖b.gap A H f‖ ≤ 2 * (b.cardP S : ℝ) * K := by
  let P := b.cardP S
  have hper : Function.Periodic (fun n => b.gap A n f) P := by
    intro n
    simp only [P, gap, sum_range_add, Int.cast_add, Int.cast_natCast, Nat.cast_add,
      ← add_assoc, b.sum_local_period S f hf, add_mul, add_sub_add_right_eq_sub]
  have hr : b.gap A H f = b.gap A (H % P) f := by
    have h := hper.nat_mul (H / P) (H % P)
    rw [Nat.cast_id, Nat.mul_comm (H / P), Nat.mod_add_div] at h
    exact h
  have hmean : ‖b.q.c f‖ ≤ K :=
    (b.q.norm_c f).trans ((b.q.mono hfK).trans_eq (b.q.r_const K))
  have hsum : ‖∑ i ∈ range (H % P), f ((A+i : ℤ) : b.Res)‖ ≤ ∑ _i ∈ range (H % P), K :=
    norm_sum_le_of_le _ fun _ _ => hfK _
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  rw [hr, gap]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  refine (add_le_add hsum (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _))).trans ?_
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mod_lt H (b.cardP_pos S)).le) (by norm_num)) hk

end E821.Band
