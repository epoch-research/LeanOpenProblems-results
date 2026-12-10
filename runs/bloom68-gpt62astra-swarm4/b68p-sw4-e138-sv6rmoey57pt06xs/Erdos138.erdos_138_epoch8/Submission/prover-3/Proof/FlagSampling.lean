import Mathlib

/-! Product-weight selection of sparse flags. Adapted from prover-2's finite selector
(`RefitFlags` on the shared board). There is no injectivity assumption on `addr`. -/

namespace Erdos138.FlagSampling
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def mean (ρ : ℝ) (g : (V → Bool) → ℝ) : ℝ :=
  ∑ f : V → Bool, (∏ v, if f v = true then ρ else 1 - ρ) * g f

private theorem mean_prod (ρ : ℝ) (t : V → Bool → ℝ) :
    mean ρ (fun f => ∏ v, t v (f v)) =
      ∏ v, ((1 - ρ) * t v false + ρ * t v true) := by
  classical
  unfold mean
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (v : V) (b : Bool) =>
    (if b = true then ρ else 1 - ρ) * t v b)]
  apply Finset.prod_congr rfl
  intro v _
  simp [add_comm]

private theorem mean_set (ρ : ℝ) (S : Finset V) (t : Bool → ℝ) :
    mean ρ (fun f => ∏ v ∈ S, t (f v)) =
      ((1 - ρ) * t false + ρ * t true) ^ S.card := by
  classical
  calc
    _ = mean ρ (fun f : V → Bool => ∏ v, if v ∈ S then t (f v) else 1) := by simp
    _ = ∏ v, ((1 - ρ) * (if v ∈ S then t false else 1) +
                ρ * (if v ∈ S then t true else 1)) :=
      mean_prod ρ (fun v b => if v ∈ S then t b else 1)
    _ = ∏ v, (if v ∈ S then (1 - ρ) * t false + ρ * t true else 1) := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : v ∈ S <;> simp [hv]
    _ = _ := by simp

private theorem mean_one (ρ : ℝ) : mean ρ (fun _ : V → Bool => 1) = 1 := by
  simpa using mean_set ρ (∅ : Finset V) (fun _ => 1)

private theorem mean_moment (ρ q : ℝ) (S : Finset V) (b : Bool) :
    mean ρ (fun f => q ^ (S.filter (fun v => f v = b)).card) =
      ((1 - ρ) * (if false = b then q else 1) +
       ρ * (if true = b then q else 1)) ^ S.card := by
  classical
  calc
    _ = mean ρ (fun f => ∏ v ∈ S, (if f v = b then q else 1)) := by
      congr 1
      funext f
      rw [← Finset.prod_filter]
      simp
    _ = _ := mean_set ρ S (fun a => if a = b then q else 1)

private theorem mean_bit (ρ : ℝ) (v : V) :
    mean ρ (fun f => if f v = true then 1 else 0) = ρ := by
  simpa using mean_set ρ ({v} : Finset V) (fun b => if b = true then 1 else 0)

private theorem mean_sum {I : Type*} (ρ : ℝ) (s : Finset I)
    (g : I → (V → Bool) → ℝ) :
    mean ρ (fun f => ∑ i ∈ s, g i f) = ∑ i ∈ s, mean ρ (g i) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem mean_add (ρ : ℝ) (g j : (V → Bool) → ℝ) :
    mean ρ (fun f => g f + j f) = mean ρ g + mean ρ j := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_mul (ρ c : ℝ) (g : (V → Bool) → ℝ) :
    mean ρ (fun f => c * g f) = c * mean ρ g := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

private theorem mean_div (ρ c : ℝ) (g : (V → Bool) → ℝ) :
    mean ρ (fun f => g f / c) = mean ρ g / c := by
  simp only [mean, Finset.sum_div, mul_div_assoc]

private theorem mean_edits {X : Type*} [Fintype X] (ρ : ℝ) (addr : X → V) :
    mean ρ (fun f => ((univ.filter (fun x : X => f (addr x) = true)).card : ℝ)) =
      (Fintype.card X : ℝ) * ρ := by
  simp_rw [Finset.natCast_card_filter]
  rw [mean_sum]
  simp [mean_bit]

private theorem exists_lt_one (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (g : (V → Bool) → ℝ) (hg : mean ρ g < 1) : ∃ f, g f < 1 := by
  classical
  by_contra! H
  apply hg.not_ge
  rw [← mean_one (V := V) ρ]
  apply Finset.sum_le_sum
  intro f _
  apply mul_le_mul_of_nonneg_left (H f)
  apply Finset.prod_nonneg
  intro v _
  split <;> linarith

private def upper (z : ℝ) (h : ℕ) (S : Finset V) (f : V → Bool) : ℝ :=
  z ^ (S.filter (fun v => f v = true)).card / z ^ h

private def lower (l : ℕ) (S : Finset V) (b : Bool) (f : V → Bool) : ℝ :=
  (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (S.filter (fun v => f v = b)).card

private def cost {X : Type*} [Fintype X] (addr : X → V) (budget : ℝ) (f : V → Bool) : ℝ :=
  ((univ.filter (fun x : X => f (addr x) = true)).card : ℝ) / (budget * Fintype.card X)

private theorem mean_upper_le {ρ z : ℝ} {S : Finset V} {k : ℕ} (h : ℕ)
    (hρ : 0 ≤ ρ) (hz : 1 ≤ z) (hS : S.card ≤ k) :
    mean ρ (upper z h S) ≤ (1 - ρ + ρ * z) ^ k / z ^ h := by
  have ha : 1 ≤ 1 - ρ + ρ * z := by nlinarith [mul_nonneg hρ (sub_nonneg.mpr hz)]
  unfold upper
  rw [mean_div, mean_moment]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ ha hS) (pow_nonneg (by linarith) _)

private theorem mean_lower_le {ρ : ℝ} {S : Finset V} {w : ℕ} (l : ℕ) (b : Bool)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (hS : w ≤ S.card) :
    mean ρ (lower l S b) ≤ (2 : ℝ) ^ l * (1 - ρ / 2) ^ w := by
  unfold lower
  rw [mean_mul, mean_moment]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - ρ / 2) (by linarith) hS)
  apply pow_le_pow_left₀ <;> cases b <;> norm_num <;> linarith

private theorem mean_cost_le {X : Type*} [Fintype X] (addr : X → V) {ρ budget : ℝ}
    (hρ : 0 ≤ ρ) (hb : 0 < budget) : mean ρ (cost addr budget) ≤ ρ / budget := by
  unfold cost
  rw [mean_div, mean_edits]
  by_cases hx : (Fintype.card X : ℝ) = 0
  · simpa [hx] using div_nonneg hρ hb.le
  · apply le_of_eq
    field_simp [hx, hb.ne']

private theorem sum_le_card_mul {I : Type*} (s : Finset I) (g : I → ℝ) (c : ℝ)
    (H : ∀ i ∈ s, g i ≤ c) : ∑ i ∈ s, g i ≤ s.card * c := by
  simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul g c H

/-- One assignment obeys every upper and lower count bound as well as the global
site-weighted upper bound, even for arbitrarily nonuniform site multiplicities. -/
theorem exists_flags {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
    (addr : X → V) (large small : Finset (Finset V)) (k w h l : ℕ) (ρ z budget : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (hz : 1 ≤ z) (hb : 0 < budget)
    (hlarge : ∀ S ∈ large, S.card ≤ k) (hsmall : ∀ S ∈ small, w ≤ S.card)
    (hbad : (large.card : ℝ) * (1 - ρ + ρ * z) ^ k / z ^ h +
      (small.card : ℝ) * 2 * (2 : ℝ) ^ l * (1 - ρ / 2) ^ w + ρ / budget < 1) :
    ∃ f : V → Bool, (∀ S ∈ large, (S.filter (fun v => f v = true)).card < h) ∧
      (∀ S ∈ small, ∀ b : Bool, l ≤ (S.filter (fun v => f v = b)).card) ∧
      ((Finset.univ.filter (fun x : X => f (addr x) = true)).card : ℝ) ≤
        budget * (Fintype.card X : ℝ) := by
  classical
  let U (f : V → Bool) := ∑ S ∈ large, upper z h S f
  let L (f : V → Bool) := ∑ S ∈ small, ∑ b : Bool, lower l S b f
  have hU : mean ρ U ≤ (large.card : ℝ) * (1 - ρ + ρ * z) ^ k / z ^ h := by
    dsimp only [U]
    rw [mean_sum, mul_div_assoc]
    exact sum_le_card_mul _ _ _ (fun S hS => mean_upper_le h hρ.le hz (hlarge S hS))
  have hL : mean ρ L ≤ (small.card : ℝ) * 2 * (2 : ℝ) ^ l * (1 - ρ / 2) ^ w := by
    dsimp only [L]
    rw [mean_sum]
    calc
      _ ≤ (small.card : ℝ) * (2 * ((2 : ℝ) ^ l * (1 - ρ / 2) ^ w)) := by
        apply sum_le_card_mul
        intro S hS
        rw [mean_sum, Fintype.sum_bool, two_mul]
        exact add_le_add (mean_lower_le l true hρ hρ' (hsmall S hS))
          (mean_lower_le l false hρ hρ' (hsmall S hS))
      _ = _ := by ring
  have hC := mean_cost_le addr hρ.le hb
  obtain ⟨f, hf⟩ := exists_lt_one ρ hρ.le (by linarith)
    (fun f => U f + L f + cost addr budget f) (by
      rw [mean_add, mean_add]
      exact (add_le_add (add_le_add hU hL) hC).trans_lt hbad)
  change U f + L f + cost addr budget f < 1 at hf
  have hz0 : 0 < z := by linarith
  have hu (S : Finset V) : 0 ≤ upper z h S f := by unfold upper; positivity
  have hl (S : Finset V) (b : Bool) : 0 ≤ lower l S b f := by unfold lower; positivity
  have hls (S : Finset V) : 0 ≤ ∑ b : Bool, lower l S b f := sum_nonneg (fun b _ => hl S b)
  have hu0 : 0 ≤ U f := sum_nonneg (fun S _ => hu S)
  have hl0 : 0 ≤ L f := sum_nonneg (fun S _ => hls S)
  have hc0 : 0 ≤ cost addr budget f := by unfold cost; positivity
  refine ⟨f, ?_, ?_, ?_⟩
  · intro S hS
    have hs : upper z h S f ≤ U f := single_le_sum (fun T _ => hu T) hS
    have hs' : upper z h S f < 1 := by linarith
    by_contra! H
    exact hs'.not_ge ((one_le_div₀ (pow_pos hz0 h)).2 (pow_le_pow_right₀ hz H))
  · intro S hS b
    have hs : (∑ c : Bool, lower l S c f) ≤ L f := single_le_sum (fun T _ => hls T) hS
    have ht : lower l S b f ≤ ∑ c : Bool, lower l S c f :=
      single_le_sum (fun c _ => hl S c) (mem_univ b)
    have ht' : lower l S b f < 1 := by linarith
    by_contra! H
    apply ht'.not_ge
    unfold lower
    rw [div_pow, one_pow, mul_one_div, one_le_div₀ (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) H.le
  · have hc : cost addr budget f < 1 := by linarith
    by_cases hx : Fintype.card X = 0
    · have h0 : (univ.filter (fun x : X => f (addr x) = true)).card = 0 := by
        simpa [hx] using univ.card_filter_le (fun x : X => f (addr x) = true)
      simp [hx, h0]
    · have hx' : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
      exact ((div_lt_one₀ (mul_pos hb hx')).mp hc).le

end
end Erdos138.FlagSampling
