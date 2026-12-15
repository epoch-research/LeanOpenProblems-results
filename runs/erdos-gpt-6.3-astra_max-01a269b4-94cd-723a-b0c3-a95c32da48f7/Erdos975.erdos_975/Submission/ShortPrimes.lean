import Mathlib

/-!
# Prime mass in short logarithmic windows

We need a uniform estimate for the logarithmically weighted mass of the
primes for which `t log p` is close to a multiple of `2π`. A bound using a
binomial coefficient suffices, without any prime number theorem.
-/

open Finset Real

namespace Erdos975

variable {η ε δ s t L T : ℝ} {n k : ℕ} {P : Finset ℕ}

private lemma log_choose_bound (hs : 0 < s) (hkn : k ≤ n) :
    log (n.choose k) ≤ n * s + k * |log s| := by
  have h : s ^ k * (n.choose k : ℝ) ≤ (s + 1) ^ n := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := fun m => s ^ m * (n.choose m : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hkn))
  have h' := log_le_log (by have := Nat.choose_pos hkn; positivity) h
  rw [log_mul (by positivity) (by have := Nat.choose_pos hkn; positivity), log_pow, log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < s+1 by positivity))
    (Nat.cast_nonneg n), mul_le_mul_of_nonneg_left (neg_le_abs (log s)) (Nat.cast_nonneg k)]

private lemma log_prime_short (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 1/δ ≤ (p : ℝ)) →
      (∀ p ∈ P, ∀ q ∈ P, log p - log q ≤ δ) → ∑ p ∈ P, log p / p ≤ η := by
  let s := η/4
  let δ := min (1/8) (s / (2 * (|log s| + 1)))
  have hs : 0 < s := by unfold s; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/8 := min_le_left ..
  have hδs : 2 * δ * |log s| ≤ s := by
    linarith [(le_div_iff₀ (show 0 < 2 * (|log s| + 1) by positivity)).mp
      (show δ ≤ s / (2 * (|log s| + 1)) from min_le_right ..)]
  refine ⟨δ,hδ,hδ',?_⟩
  intro P hP h
  rcases P.eq_empty_or_nonempty with rfl|hne
  · simpa using hη.le
  obtain ⟨n,hn,hmax⟩ := P.exists_max_image (fun p => p) hne
  obtain ⟨m,hm,hmin⟩ := P.exists_min_image (fun p => p) hne
  have hn' := (Nat.cast_pos (α := ℝ)).mpr (hP n hn).1.pos
  have hm' := (Nat.cast_pos (α := ℝ)).mpr (hP m hm).1.pos
  have hm₀ : (1 - δ) * n ≤ (m : ℝ) := by
    apply (le_div_iff₀ hn').mp
    refine le_trans (by linarith [add_one_le_exp (-δ)] : 1 - δ ≤ exp (-δ)) ?_
    rw [← le_log_iff_exp_le (by positivity), log_div hm'.ne' hn'.ne']
    linarith [h n hn m hm]
  have hm₁ : (7:ℝ)/8 * n ≤ m := by nlinarith
  let k := n-m+1
  have hk : (k : ℝ) ≤ 2 * δ * n := by
    unfold k
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (hmax m hm)]
    linarith [(div_le_iff₀ hδ).mp (hP n hn).2]
  have hkm : k < m := by
    have : (k : ℝ) < m := by nlinarith
    exact_mod_cast this
  have hkn := hkm.le.trans (hmax m hm)
  have hdvd : ∏ p ∈ P, p ∣ n.choose k := by
    refine prod_primes_dvd _ (fun p hp => (Nat.prime_iff.mp (hP p hp).1)) fun p hp => ?_
    refine (hP p hp).1.dvd_choose (hkm.trans_le (hmin p hp)) ?_ (hmax p hp)
    have := (hP m hm).1.pos
    exact lt_of_lt_of_le (by unfold k; omega : n-k < m) (hmin p hp)
  have hlog : ∑ p ∈ P, log p ≤ log (n.choose k) := by
    rw [← log_prod (fun p hp => Nat.cast_ne_zero.mpr (hP p hp).1.ne_zero), ← Nat.cast_prod]
    exact log_le_log (Nat.cast_pos.mpr (prod_pos fun p hp => (hP p hp).1.pos))
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.choose_pos hkn) hdvd))
  apply (mul_le_mul_iff_left₀ hm').mp
  calc
    _ ≤ ∑ p ∈ P, log p := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      have hp' := (hP p hp).1
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hp'.pos)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmin p hp)) hp'.log_pos.le
    _ ≤ n * s + k * |log s| := hlog.trans (log_choose_bound hs hkn)
    _ ≤ 2 * n * s := by
      linarith [mul_le_mul_of_nonneg_right hk (abs_nonneg (log s)),
        mul_le_mul_of_nonneg_right hδs hn'.le]
    _ ≤ η * m := by unfold s; nlinarith

private noncomputable def turn (x : ℝ) := ⌊(x + π)/(2*π)⌋₊

private lemma turn_bound {x : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (h : cos δ < cos x) : (turn x : ℝ) ≤ x + 1 ∧ |x - turn x * (2*π)| ≤ δ := by
  have hp := pi_gt_three
  have h₁ : (turn x : ℝ) * (2*π) ≤ x + π := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have h₂ : x + π < ((turn x : ℝ) + 1) * (2*π) := (div_lt_iff₀ (by positivity)).mp
    (Nat.lt_floor_add_one _)
  refine ⟨by nlinarith, le_of_not_gt fun hgt => ?_⟩
  apply h.not_ge
  have h₃ : |x - turn x * (2*π)| ≤ π := abs_le.mpr ⟨by linarith,by linarith⟩
  have ha := cos_le_cos_of_nonneg_of_le_pi hδ.le h₃ hgt.le
  rwa [cos_abs, cos_sub_nat_mul_two_pi] at ha

private noncomputable def cell (δ t x : ℝ) : ℕ × ℕ :=
  (turn x, ⌊(x - turn x * (2*π) + δ)/(δ*t)⌋₊)

private lemma cell_bound {x : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (ht : 0 < t) (h : cos δ < cos x) :
    ((cell δ t x).1 : ℝ) ≤ x + 1 ∧ ((cell δ t x).2 : ℝ) ≤ 2/t ∧
    ((cell δ t x).2 : ℝ)*(δ*t) ≤ x - turn x * (2*π) + δ ∧
    x - turn x * (2*π) + δ < ((cell δ t x).2 + 1 : ℝ)*(δ*t) := by
  obtain ⟨h₁,h₂⟩ := turn_bound hx hδ hδ' h
  obtain ⟨h₂,h₃⟩ := abs_le.mp h₂
  have h₄ := Nat.floor_le (div_nonneg (show 0 ≤ x - turn x * (2*π) + δ by linarith)
    (mul_pos hδ ht).le)
  refine ⟨h₁,h₄.trans ?_, (le_div_iff₀ (by positivity)).mp h₄,
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)⟩
  rw [div_le_div_iff₀ (by positivity) ht]
  nlinarith

private lemma cell_sum (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (he : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 1/δ ≤ (p : ℝ)) →
      (∀ p ∈ P, ∀ q ∈ P, log p - log q ≤ δ) → ∑ p ∈ P, log p / p ≤ η)
    (ht : 0 < t) (hP : ∀ p ∈ P, p.Prime ∧ 1/δ ≤ (p : ℝ) ∧ cos δ < cos (t * log p))
    (j : ℕ × ℕ) :
    ∑ p ∈ P.filter (fun p : ℕ => cell δ t (t*log p) = j), log p / p ≤ η := by
  apply he
  · intro p hp
    obtain ⟨h₁,h₂,-⟩ := hP p (mem_filter.mp hp).1
    exact ⟨h₁,h₂⟩
  intro p hp q hq
  obtain ⟨hp,hpj⟩ := mem_filter.mp hp
  obtain ⟨hq,hqj⟩ := mem_filter.mp hq
  have h₁ := (cell_bound (mul_pos ht (hP p hp).1.log_pos).le hδ hδ' ht (hP p hp).2.2).2.2.2
  have h₂ := (cell_bound (mul_pos ht (hP q hq).1.log_pos).le hδ hδ' ht (hP q hq).2.2).2.2.1
  have h₃ : turn (t*log p) = turn (t*log q) := congrArg Prod.fst (hpj.trans hqj.symm)
  rw [hpj,h₃] at h₁
  rw [hqj] at h₂
  apply (mul_le_mul_iff_left₀ ht).mp
  linarith

/-- Uniformly over all the frequencies `t ≤ T` with `t L ≥ 1`, primes
sufficiently large and near resonance have small logarithmic weight. -/
theorem resonant_primes (hT : 0 < T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ P : Finset ℕ, ∀ t L : ℝ,
      0 < t → t ≤ T → 1 ≤ t*L →
      (∀ p ∈ P, p.Prime ∧ 1/δ ≤ (p : ℝ) ∧ log p ≤ L ∧ cos δ < cos (t * log p)) →
      ∑ p ∈ P, log p / p ≤ ε * L := by
  let η := ε / (3 * (2+T))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hδ',he⟩ := log_prime_short hη
  refine ⟨δ,hδ,hδ',fun P t L ht ht' hL hP => ?_⟩
  let A := Iic ⌊t*L+1⌋₊
  let B := Iic ⌊2/t⌋₊
  have hA : (#A : ℝ) ≤ 3*t*L := by
    rw [show #A = _ from Nat.card_Iic _, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ t*L + 1 by linarith)]
  have hB : (#B : ℝ) ≤ (2+T)/t := by
    rw [show #B = _ from Nat.card_Iic _, Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add (Nat.floor_le (by positivity)) ((le_div_iff₀ ht).mpr (by linarith))
  have hmap (p : ℕ) (hp : p ∈ P) : cell δ t (t*log p) ∈ A ×ˢ B := by
    obtain ⟨hp,-,hpl,hcos⟩ := hP p hp
    obtain ⟨h₁,h₂,-⟩ := cell_bound (mul_pos ht hp.log_pos).le hδ hδ' ht hcos
    exact mem_product.mpr ⟨mem_Iic.mpr (Nat.le_floor
      (h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left hpl ht.le) 1))),
      mem_Iic.mpr (Nat.le_floor h₂)⟩
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ => cell δ t (t*log p)) hmap]
  refine (sum_le_card_nsmul _ _ η (fun j _ => cell_sum hδ hδ' he ht
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.2⟩) j)).trans ?_
  rw [nsmul_eq_mul,card_product,Nat.cast_mul]
  calc
    _ ≤ 3*t*L * ((2+T)/t) * η := by gcongr; linarith
    _ = _ := by unfold η; field_simp

end Erdos975
