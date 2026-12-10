import Submission.Proof.GateDefs60
import Submission.Proof.GateSieveStep60

/-! # An arbitrary-precision extension of the graded sieve of `GateSieve60`

The induction is uniform in the observation finset and its main mass. In a step with
new block `P`, restrict the *whole* finset to the row hitting `A ⊆ P` and apply the
previous phase there. A gate on `B` in that row is a gate on `A ∪ B` in the original
finset. The product budget bounds both this denominator and the amplification of
the absolute error; there is no absolute error charge per observation.
-/
namespace Erdos970.Research.Affine128
open Gate60
open Finset
open Brun (scale upTo block cut denom)
open SieveAux
noncomputable section

private def phase (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => upTo S j

private theorem phase_subset (S : Finset ℕ) (n : ℕ) : phase S n ⊆ S := by
  cases n with
  | zero => exact empty_subset _
  | succ n => exact filter_subset _ _

private theorem phase_step (S : Finset ℕ) (j : ℕ) :
    Disjoint (phase S j) (block S j) ∧ phase S j ∪ block S j = phase S (j+1) := by
  cases j with
  | zero => simp [phase, block, upTo]
  | succ j =>
    have hb (p : ℕ) : p ∈ block S j.succ ↔ p ∈ S ∧ p ≤ scale j.succ ∧ scale j < p := by
      simp only [block, mem_filter, Nat.succ_ne_zero, false_or, Nat.succ_sub_one]
    constructor
    · apply disjoint_left.mpr
      intro p hp hq
      have hle := (mem_filter.mp (show p ∈ upTo S j from hp)).2
      exact (not_lt_of_ge hle) ((hb p).mp hq).2.2
    · ext p
      change p ∈ upTo S j ∪ block S j.succ ↔ p ∈ upTo S j.succ
      simp only [mem_union, hb, upTo, mem_filter]
      constructor
      · rintro (⟨hs, hlo⟩ | ⟨hs, hhi, _⟩)
        · exact ⟨hs, hlo.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)))⟩
        · exact ⟨hs, hhi⟩
      · rintro ⟨hs, hhi⟩
        by_cases hlo : p ≤ scale j
        · exact Or.inl ⟨hs, hlo⟩
        · exact Or.inr ⟨hs, hhi, lt_of_not_ge hlo⟩

private def budget (J n : ℕ) : ℕ :=
  ∏ j ∈ range n, (scale j)^(2*(2322*(J-j+1))+1)

private theorem budget_succ (J n : ℕ) :
    budget J (n+1) = budget J n * (scale n)^(2*(2322*(J-n+1))+1) := prod_range_succ ..

private theorem budget_total (J : ℕ) : budget J (J+1) ≤ (scale J)^18594 := by
  let d (j : ℕ) := 2 * (258 * (J-j+1)) + 1
  calc
    budget J (J+1) ≤ ∏ j ∈ range (J+1), ((scale j)^(d j))^9 := by
      unfold budget
      apply prod_le_prod'
      intro j _
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (pow_pos (by decide : 0 < 2) (2^j))
      dsimp [d]; omega
    _ = (∏ j ∈ range (J+1), (scale j)^(d j))^9 := prod_pow ..
    _ ≤ ((scale J)^2066)^9 := Nat.pow_le_pow_left (Brun.budget_product J) 9
    _ = _ := by rw [← pow_mul]

private def rel (n : ℕ) : ℝ := 1 / (4 * ((2 : ℝ)^2322)^n)

private theorem rel_pos (n : ℕ) : 0 < rel n := by unfold rel; positivity

/-- The truncation tail costs no more than the incoming relative error. The
remaining factor of two and the augmentation ratio are paid by one grade. -/
private theorem propagate (r : ℕ) :
    (2 : ℝ)^2112 * (rel (r+1) + ((2 : ℝ)^(2*(2322*(r+1))))⁻¹) ≤ rel r := by
  let b := (2 : ℝ)^2322
  have hb : 4 ≤ b := calc
    (4 : ℝ) = 2^2 := by norm_num
    _ ≤ b := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 2 ≤ 2322)
  have hb1 : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 4).trans hb
  have hbpos := zero_lt_one.trans_le hb1
  have hbp (n : ℕ) : 0 < b^n := pow_pos hbpos n
  have hr : 4 ≤ b^(r+1) := hb.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hb1 (show 1 ≤ r+1 by omega))
  have heq : (2 : ℝ)^(2*(2322*(r+1))) = (b^(r+1))^2 := by
    calc
      _ = (2 : ℝ)^(2322*((r+1)*2)) := congrArg (fun k : ℕ => (2 : ℝ)^k) (by omega)
      _ = _ := by rw [pow_mul, pow_mul]
  have htail : ((2 : ℝ)^(2*(2322*(r+1))))⁻¹ ≤ rel (r+1) := by
    rw [heq, rel, one_div]; change _ ≤ (4*b^(r+1))⁻¹
    apply inv_anti₀ (mul_pos (by norm_num) (hbp _))
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hr (hbp _).le
  have hgrade : b * rel (r+1) = rel r := by
    change b * (1/(4*b^(r+1))) = 1/(4*b^r)
    rw [pow_succ]; field_simp [hbpos.ne', (hbp r).ne']
  calc
    _ ≤ (2 : ℝ)^2112 * (rel (r+1) + rel (r+1)) := by gcongr
    _ ≤ b * rel (r+1) := by
      have hle : (2 : ℝ)^2112 * 2 ≤ b := calc
        (2 : ℝ)^2112 * 2 = 2^2113 := (pow_succ (2 : ℝ) 2112).symm
        _ ≤ b := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 2113 ≤ 2322)
      rw [← two_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (rel_pos _).le
    _ = _ := hgrade

/-- The gate for a phase is needed only up to that phase's own multiplicative budget. -/
private theorem phases {α : Type*} (H : ℕ → α → Prop) {S : Finset ℕ} {ρ : ℕ → ℝ}
    (hS : ∀ p ∈ S, p.Prime) (hρ : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 3/(p : ℝ) ∧ ρ p ≤ 8/9)
    {E : ℝ} (hE : 0 ≤ E) (J n : ℕ) (hn : n ≤ J+1) :
    ∀ (T : Finset α) (M : ℝ), 0 ≤ M →
      (∀ A ⊆ phase S n, denom A ≤ budget J n → |(joint T H A : ℝ) - M * wt ρ A| ≤ E) →
      |((clean T H (phase S n)).card : ℝ) - M * vol ρ (phase S n)| ≤
        M * vol ρ (phase S n) * rel (J+1-n) + E * (budget J n : ℝ) := by
  have hvol (i : ℕ) : 0 ≤ vol ρ (phase S i) := prod_nonneg fun p hp => by
    linarith only [(hρ p (phase_subset S i hp)).2.2]
  induction n with
  | zero =>
    intro T M hM hgate
    have h := hgate ∅ (empty_subset _) (by simp [budget, denom])
    simp [joint, wt] at h
    simpa [phase, clean, vol, budget] using
      h.trans (le_add_of_nonneg_left (mul_nonneg hM (rel_pos (J+1)).le))
  | succ n ih =>
    intro T M hM hgate
    let t := 2322*(J-n+1)
    have hz : 1 ≤ scale n := pow_pos (by decide : 0 < 2) (2^n)
    obtain ⟨hdis, heq⟩ := phase_step S n
    have hP (p : ℕ) (hp : p ∈ block S n) := (mem_filter.mp hp).1
    have hzP (p : ℕ) (hp : p ∈ block S n) := (mem_filter.mp hp).2.1
    have hcost : budget J (n+1) = budget J n * (scale n)^(2*t+1) := budget_succ J n
    have hrow (A : Finset ℕ) (hA : A ∈ cut (block S n) (2*t+1)) :
        |((clean (row T H A) H (phase S n)).card : ℝ) - (M * wt ρ A) * vol ρ (phase S n)| ≤
          (M * wt ρ A) * vol ρ (phase S n) * rel (J+1-n) + E * (budget J n : ℝ) := by
      have hAP := mem_powerset.mp (mem_filter.mp hA).1
      have hAcost : denom A ≤ (scale n)^(2*t+1) := calc
        denom A ≤ (scale n)^A.card := prod_le_pow_card A id _ fun p hp => hzP p (hAP hp)
        _ ≤ _ := Nat.pow_le_pow_right hz (mem_filter.mp hA).2
      apply ih (by omega) (row T H A) (M * wt ρ A) (mul_nonneg hM (wt_nonneg fun p hp =>
        (hρ p (hP p (hAP hp))).1))
      intro B hB hBcost
      have hd : Disjoint A B := hdis.symm.mono hAP hB
      have hu : A ∪ B ⊆ phase S (n+1) := by
        rw [← heq]
        exact union_subset (hAP.trans subset_union_right) (hB.trans subset_union_left)
      have hAB : denom (A ∪ B) ≤ budget J (n+1) := by
        rw [show denom (A ∪ B) = denom A * denom B from prod_union hd, hcost, Nat.mul_comm (denom A)]
        exact Nat.mul_le_mul hBcost hAcost
      rw [joint_row, mul_assoc, ← show wt ρ (A ∪ B) = wt ρ A * wt ρ B from prod_union hd]
      exact hgate _ hu hAB
    have hh := step T H hdis (hvol n) (fun p hp => (hρ p (hP p hp)).1)
      (fun p hp => hS p (hP p hp)) hz hzP (block_boost hS hρ n) hM (rel_pos _).le
      (mul_nonneg hE (Nat.cast_nonneg _)) t hrow
    rw [heq] at hh
    apply hh.trans
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM (hvol _))
      have hidx : J+1-n = J-n+1 := by omega
      simpa only [hidx, Nat.add_sub_add_right, t] using propagate (J-n)
    · rw [hcost, Nat.cast_mul, Nat.cast_pow, mul_assoc]

private theorem scale_for_cutoff {R : ℕ} (hR : 2 ≤ R) : ∃ J, R ≤ scale J ∧ scale J ≤ R^2 := by
  have hex : ∃ j, R ≤ scale j := ⟨R, R.lt_two_pow_self.le.trans (2^R : ℕ).lt_two_pow_self.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hJ : Nat.find hex with
  | zero => exact (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left hR 2)
  | succ j =>
    have hj : j < Nat.find hex := (Nat.lt_succ_self j).trans_eq hJ.symm
    have hprev : scale j < R := lt_of_not_ge (Nat.find_min hex hj)
    calc
      scale (j+1) = (scale j)^2 := by simp only [scale, pow_succ (2 : ℕ) j, pow_mul]
      _ ≤ R^2 := Nat.pow_le_pow_left hprev.le 2

set_option exponentiation.threshold 40000
/-- Reserve `k` extra grades. Neither the product of the retained primes nor
amplification of the absolute row error incurs a factor depending on the number of bands. -/
theorem graded_mask (k : ℕ) {α : Type*} (T : Finset α) (H : ℕ → α → Prop) (S : Finset ℕ)
    (ρ : ℕ → ℝ) {R : ℕ} {M E : ℝ} (hR : 2 ≤ R) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ R)
    (hρ : ∀ p ∈ S, 0 ≤ ρ p ∧ ρ p ≤ 3/(p:ℝ) ∧ ρ p ≤ 8/9) (hM : 0≤M) (hE : 0≤E)
    (gate : ∀ A ⊆ S, denom A ≤ R^(37188*2^k) → |(joint T H A:ℝ) - M*(∏ p ∈ A, ρ p)| ≤ E) :
    |((clean T H S).card:ℝ) - M*vol ρ S| ≤ M*vol ρ S / (4*((2:ℝ)^2322)^k) + (R:ℝ)^(37188*2^k)*E := by
  obtain ⟨J,ht,hs⟩ := scale_for_cutoff hR
  have hp : phase S (J+1) = S := filter_eq_self.mpr fun p h => (hS p h).2.trans ht
  have hc : budget (J+k) (J+1) ≤ R^(37188*2^k) := calc
    _ ≤ budget (J+k) (J+k+1) := by
      unfold budget; apply prod_le_prod_of_subset_of_one_le' (range_mono (by omega))
      intro j _ _; exact pow_pos (pow_pos (by decide : 0<2) _) _
    _ ≤ (scale (J+k))^18594 := budget_total _
    _ = ((scale J)^(2^k))^18594 := by simp only [scale,pow_add,pow_mul]
    _ ≤ ((R^2)^(2^k))^18594 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hs _) _
    _ = _ := by simp only [← pow_mul]; congr 1; ring
  have h := phases H (fun p h => (hS p h).1) hρ hE (J+k) (J+1) (by omega) T M hM
    (fun A hA hB => gate A (hp ▸ hA) (hB.trans hc))
  rw [hp,show J+k+1-(J+1)=k by omega,rel,← div_eq_mul_one_div,mul_comm E] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hE))

/-- Arbitrarily small relative loss, selected *before* the prime cutoff. -/
theorem precise_mask {ε : ℝ} (ep : 0<ε) : ∃ D : ℕ, ∀ {α : Type*} (T : Finset α) (H : ℕ → α → Prop)
    (S : Finset ℕ) (ρ : ℕ → ℝ) (R : ℕ) (M E : ℝ), 2≤R → (∀ p∈S, p.Prime ∧ p≤R) →
    (∀ p∈S, 0≤ρ p ∧ ρ p≤3/(p:ℝ) ∧ ρ p≤8/9) → 0≤M → 0≤E →
    (∀ A ⊆ S, denom A ≤ R^D → |(joint T H A:ℝ)-M*(∏ p∈A,ρ p)|≤E) →
    ((clean T H S).card:ℝ) ≤ (1+ε)*M*vol ρ S+(R:ℝ)^D*E := by
  have hbase : 1 < (2:ℝ)^2322 := one_lt_pow₀ (by norm_num) (by decide)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/ε) hbase
  refine ⟨37188*2^k,?_⟩; intro α T H S ρ R M E hr hs hρ hm he g
  have h := (abs_le.mp (graded_mask k T H S ρ hr hs hρ hm he g)).2
  have hv : 0≤vol ρ S := prod_nonneg fun p hp => by linarith only [(hρ p hp).2.2]
  have hi : 1 / (4*((2:ℝ)^2322)^k) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]; have hh := (div_lt_iff₀ ep).mp hk; linarith
  have hh := mul_le_mul_of_nonneg_left hi (mul_nonneg hm hv)
  rw [← div_eq_mul_one_div] at hh
  linarith only [h,hh]

end
end Erdos970.Research.Affine128
