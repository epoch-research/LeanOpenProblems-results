import Submission.Pieces
import Submission.PoleError

/-! Centering a divisor family by subtracting the singleton at one. -/
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

theorem tail_one (s : a.Span N M R H c) : a.Tail N c {1} (fun _ => 1) := by
  refine ⟨by simp [a.large_one], ?_, fun _ _ => ?_⟩
  · intro d hd
    have hh : H ≤ 2*c := by
      refine Nat.le_of_mul_le_mul_left ?_ s.rp
      rw [← s.nr, mul_left_comm, ← mul_assoc, ← s.mr]
      exact s.nh
    have hlo : 1000000 ≤ H := a.kbig.trans ((Nat.le_pow (by decide)).trans s.hlo)
    have hc : 4 ≤ c := by omega
    rw [mem_singleton.mp hd, mul_one]
    calc
      _ ≤ 2*N*(2*N) := Nat.mul_le_mul_left _ s.u
      _ = 4*N^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  · rw [abs_one]
    exact one_le_pow₀ a.moments.pos

/-- The subtraction is on coefficients, so the construction also works when `1 ∈ B`. -/
private lemma center_tail {B : Finset ℕ} (hb : a.Tail N c B (fun _ => 1))
    (hone : a.Tail N c {1} (fun _ => 1)) (hB : harm B ≤ (a.K:ℝ)) :
    ∃ (D : Finset ℕ) (f : ℕ → ℝ), a.Tail N c D f ∧ a.density D f 1 = 0 ∧
      ∀ u, a.val D f u = a.weight B u - harm B * a.single u := by
  let D := B ∪ {1}
  let f : ℕ → ℝ := fun d => (if d ∈ B then 1 else 0) - (if d = 1 then harm B else 0)
  have hf : a.Tail N c D f := by
    constructor
    · exact fun d hd => (mem_union.mp hd).elim (hb.good d) (hone.good d)
    · exact fun d hd => (mem_union.mp hd).elim (hb.size d) (hone.size d)
    · intro d _
      have hk : (1:ℝ) + a.K ≤ (a.K:ℝ)^2 := by nlinarith only [a.k2]
      dsimp only [f]
      refine (abs_sub ..).trans ((add_le_add ?_ ?_).trans hk)
      · split <;> simp
      · split
        · rwa [abs_of_nonneg (harm_nn B)]
        · simp
  have hsum (g : ℕ → ℝ) :
      (∑ d ∈ D, f d * g d) = (∑ d ∈ B, g d) - harm B * g 1 := by
    have hsub : B ⊆ D := subset_union_left
    have hmem : 1 ∈ D := by simp [D]
    simp only [f, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_mem,
      inter_eq_right.mpr hsub, sum_ite_eq', if_pos hmem]
  refine ⟨D, f, hf, ?_, ?_⟩
  · simp only [density, one_dvd, if_true, div_eq_mul_inv]
    rw [hsum (fun d => (d:ℝ)⁻¹)]
    simp [harm]
  · intro u
    have h := hsum (fun d => ∑ j ∈ a.S, if d*j ∣ u then (1:ℝ) else 0)
    conv_lhs at h => simp only [mul_sum, mul_ite, mul_one, mul_zero]
    simp only [single, weight, val, sum_singleton]
    rw [h, mul_sub, mul_left_comm _ (harm B)]

private lemma energy_add_mul (v w : ℕ → ℕ → ℝ) (t : ℝ) :
    energy R c (fun r m => v r m + t * w r m) ≤
      2 * (energy R c v + t^2 * energy R c w) := by
  unfold energy
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_left_comm (t^2), ← mul_add, mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← mul_pow]
  exact add_sq_le

theorem centering (s : a.Span N M R H c) (α : ℕ → ℝ) (B : Finset ℕ)
    (hb : a.Tail N c B (fun _ => 1))
    (h₁ : energy R c (a.fluct N α a.single a.mean1) ≤ scale N M / (a.K:ℝ)^700)
    (h₀ : ∀ (D : Finset ℕ) (f : ℕ → ℝ), a.Tail N c D f → a.density D f 1 = 0 →
      energy R c (a.ray N α (a.val D f)) ≤ scale N M / (a.K:ℝ)^700) :
    energy R c (a.fluct N α (a.weight B) (a.mass B)) ≤ scale N M / (a.K:ℝ)^600 := by
  have hB : harm B ≤ (a.K:ℝ) := by
    simpa [harm] using tail_dvd s B _ hb 1 le_rfl
  obtain ⟨D, f, hf, hd, hv⟩ := center_tail hb (tail_one s) hB
  have hmass : a.mass B = harm B * a.mean1 := by
    rw [mass, a.mass_one, mul_assoc, mul_left_comm]
  have hray (r m : ℕ) : a.ray N α (a.val D f) r m =
      a.ray N α (a.weight B) r m - harm B * a.ray N α a.single r m := by
    unfold ray
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [hv]
    split <;> ring
  have heq : a.fluct N α (a.weight B) (a.mass B) =
      fun r m => a.ray N α (a.val D f) r m + harm B * a.fluct N α a.single a.mean1 r m := by
    funext r m
    rw [fluct, fluct, hray, hmass]
    ring
  rw [heq]
  refine (energy_add_mul ..).trans ?_
  calc
    _ ≤ 2 * (scale N M / (a.K:ℝ)^700 + (a.K:ℝ)^2 * (scale N M / (a.K:ℝ)^700)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (h₀ D f hf hd) ?_) (by norm_num)
      exact mul_le_mul (pow_le_pow_left₀ (harm_nn B) hB 2) h₁
        (by unfold energy; positivity) (by positivity)
    _ ≤ _ := by
      have hk := a.kr
      have hn := s.np
      have hm := s.mp
      rw [scale, mul_add]
      refine le_trans ?_ (add_halves _).le
      exact add_le_add (by grow [a.k2]) (by grow [a.k2])

end E821.Frame
