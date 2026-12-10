import Submission.RollingSigns15

/-! Quantitative sign budget for the slow dyadic label clock.  The clock is chosen
before the primes.  Thus its output table can be used as a finite-recipe index. -/
namespace Erdos66.SignFamily
open Finset Real
noncomputable section

/-- Tilt used for the whole life of a field created at capacity `k`. -/
def rowTilt (k : ℕ) := (k : ℝ) ^ (-(1/4) : ℝ)

lemma rowError_bound {k d : ℕ} (hd : 2 ^ d ≤ k) :
    rowError k d (rowTilt k) ≤ 42 * (k : ℝ) ^ (3/4 : ℝ) := by
  let x : ℝ := k
  have hx : (1:ℝ) ≤ x := by dsimp [x]; exact_mod_cast (Nat.one_le_two_pow.trans hd)
  have hp : 0 < x := by linarith
  have h2 : (2:ℝ)^d ≤ x := by dsimp [x]; exact_mod_cast hd
  have ha : 4 * (2:ℝ)^d * (2*x+1) * (x+1)^2 ≤ (4*x)^4 := calc
    _ ≤ 4*x*(3*x)*(2*x)^2 := by gcongr <;> linarith
    _ ≤ _ := by nlinarith [pow_nonneg hp.le 4]
  have hlog := Real.log_le_log (show 0 < 4 * (2:ℝ)^d * (2*x+1) * (x+1)^2 by positivity) ha
  rw [Real.log_pow, Real.log_mul (by norm_num) hp.ne', Nat.cast_ofNat] at hlog
  have hroot := Real.one_le_rpow hx (show 0 ≤ (1/2 : ℝ) by norm_num)
  have h := Real.log_le_rpow_div hp.le (show 0 < (1/2 : ℝ) by norm_num)
  have h4 := Real.log_le_sub_one_of_pos (x:=4) (by norm_num)
  have hmain : log (4 * (2:ℝ)^d * (2*x+1) * (x+1)^2) ≤ 20 * x ^ (1/2 : ℝ) := by linarith
  have hr : x ^ (1/2:ℝ) / x ^ (-(1/4):ℝ) = x ^ (3/4 : ℝ) := by
    rw [← Real.rpow_sub hp]; norm_num
  have hs : x * x ^ (-(1/4):ℝ) = x ^ (3/4 : ℝ) := calc
    _ = x ^ (1:ℝ) * x ^ (-(1/4):ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have he := div_le_div_of_nonneg_right hmain (Real.rpow_nonneg hp.le (-(1/4) : ℝ))
  rw [mul_div_assoc, hr] at he
  change 2 * (log (4 * (2:ℝ)^d * (2*x+1) * (x+1)^2) / x ^ (-(1/4):ℝ) + x * x ^ (-(1/4):ℝ)/2) + 1 ≤ _
  rw [hs]; change _ ≤ 42 * x ^ (3/4 : ℝ)
  linarith [Real.one_le_rpow hx (show 0 ≤ (3/4 : ℝ) by norm_num)]


private lemma stage_budget {m d : ℕ} (hm : 64+8*d ≤ m) :
    ((2:ℝ)^d-1) * (84 * ((2:ℝ)^m)^(3/4:ℝ)) ≤ ((2:ℝ)^m)^(7/8:ℝ)/3 := by
  let q := (2:ℝ)^m
  have hq : 0 < q := pow_pos (by norm_num) _
  have hm' : (64:ℝ)+8*d ≤ m := by exact_mod_cast hm
  have H : (2:ℝ)^(8+d) ≤ q ^ (1/8:ℝ) := calc
    _ = (2:ℝ)^((8+d:ℕ):ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (2:ℝ)^((m:ℝ)*(1/8)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; linarith
    _ = q ^ (1/8:ℝ) := Real.rpow_natCast_mul (by norm_num) _ _
  rw [pow_add] at H; norm_num1 at H
  have H' : 3*((2:ℝ)^d-1)*84 ≤ q^(1/8:ℝ) := by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) d]
  have H'' := mul_le_mul_of_nonneg_right H' (Real.rpow_nonneg hq.le (3/4:ℝ))
  rw [← Real.rpow_add hq, show (1/8:ℝ)+3/4=7/8 by norm_num] at H''
  change ((2:ℝ)^d-1) * (84*q^(3/4:ℝ)) ≤ q^(7/8:ℝ)/3
  linarith only [H'']

/-- Relative error `q^(-1/8)` after summing at most three label layers modulo
`q = max(k_t,k_s)` and dividing by `q`.  Only the first wall's total width
must be controlled, while the creation stage must accommodate both labels. -/
def StageLayers (σ : ℕ → ℕ) (tab : ℕ → ℕ → Bool) : Prop :=
  ∀ (t s lo h : ℕ) (C : Finset ℕ) (phase : ℕ → ℝ),
    C ⊆ Ico lo t → (∀ i ∈ C, max (σ t) (σ s) ≤ σ i + 1) →
    (∀ i ∈ C, |phase i| ≤ 1) → 64+8*(t-lo) ≤ σ t →
    let M := natLayer (2^(σ t)) (2^(σ s)) h
    let q := max (2^(σ t) : ℕ) (2^(σ s))
    |(∑ e ∈ M, ∏ i ∈ C, (1 + phase i * edgeSign tab i e)) - M.card| ≤ (q:ℝ) ^ (7/8:ℝ)/3

/-- A single sign table for all epochs with the listed slow-clock inequalities.
No hypothesis whatsoever is imposed on the number of factors in a round. -/
theorem exists_stage_table (σ : ℕ → ℕ) (hm : Monotone σ) : ∃ tab, StageLayers σ tab := by
  let K i := 2^(σ i+1)
  let past i := Ico (i-(σ i+1)) i
  have hpos (i : ℕ) : 0 < rowTilt (K i) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pow_pos (by norm_num : 0 < 2))) _
  obtain ⟨tab,H⟩ := exists_rolling_product K past (fun i ↦ rowTilt (K i))
    (fun _ _ hr ↦ (mem_Ico.mp hr).2) hpos
  refine ⟨tab,?_⟩
  intro t s lo h C phase hC hcap hphase hwidth
  let m := max (σ t) (σ s)
  let q := (2:ℝ)^m
  have hpow : Monotone (fun n : ℕ ↦ (2:ℕ)^n) := fun _ _ ab ↦ Nat.pow_le_pow_right (by norm_num) ab
  have hcast : ((max (2 ^ σ t : ℕ) (2 ^ σ s) : ℕ) : ℝ) = q := by
    rw [← hpow.map_max]; push_cast; rfl
  dsimp only; rw [hcast]
  have hp (i j : ℕ) (hi : i ∈ C) (hj : j ∈ C) (hj' : j < i) : j ∈ past i := by
    obtain ⟨ai,it⟩ := mem_Ico.mp (hC hi)
    have aj := (mem_Ico.mp (hC hj)).1
    have ki := (le_max_left (σ t) (σ s)).trans (hcap i hi)
    exact mem_Ico.mpr ⟨by omega,hj'⟩
  have hs (i : ℕ) (hi : i ∈ C) :
      2 ^ σ t ≤ K i ∧ 2 ^ σ s ≤ K i ∧ rowError (K i) (past i).card (rowTilt (K i)) ≤
        84 * q ^ (3/4:ℝ) ∧ |phase i| ≤ 1 := by
    have ht' := (le_max_left (σ t) (σ s)).trans (hcap i hi)
    have hs' := (le_max_right (σ t) (σ s)).trans (hcap i hi)
    refine ⟨hpow ht',hpow hs',?_,hphase i hi⟩
    have Hd : (past i).card ≤ σ i + 1 := by simp only [past,Nat.card_Ico]; omega
    have huk : (K i : ℝ) ≤ 2*q := by
      have hm' : σ i ≤ m := (hm (mem_Ico.mp (hC hi)).2.le).trans (le_max_left ..)
      have hr : (2:ℝ)^(σ i) ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm'
      dsimp [K,q]; push_cast; rw [pow_succ]; linarith
    calc
      _ ≤ 42 * (K i : ℝ) ^ (3/4:ℝ) := rowError_bound (hpow Hd)
      _ ≤ 42 * (2*q) ^ (3/4:ℝ)  := by gcongr
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) m)]
        have hb := Real.rpow_le_self_of_one_le (show (1:ℝ)≤2 by norm_num) (show (3/4:ℝ)≤1 by norm_num)
        change 42 * ((2:ℝ)^(3/4:ℝ) * q^(3/4:ℝ)) ≤ 84 * q^(3/4:ℝ)
        nlinarith only [mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (show 0 ≤ q by dsimp [q]; positivity) (3/4:ℝ))]
  have Hprod := H C (2^(σ t)) (2^(σ s)) h phase (84*q^(3/4:ℝ))
    (fun i hi j hj hj' ↦ hp i j hi hj hj') hs
  have hd : C.card ≤ t-lo := (card_le_card hC).trans_eq (Nat.card_Ico lo t)
  exact Hprod.trans (stage_budget (m:=m) (by have := le_max_left (σ t) (σ s); omega))

end
end Erdos66.SignFamily
