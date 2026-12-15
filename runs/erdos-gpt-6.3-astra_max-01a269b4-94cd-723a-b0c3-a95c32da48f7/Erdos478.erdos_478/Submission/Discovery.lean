import Submission.Moments

/-!
# A discrepancy criterion at mesoscopic scales

At time `n` compare the event of hitting a previously seen label to the proportion
of labels seen.  The weighted discrepancy telescopes to the error in the density
of distinct factorials.  One may use a deterministic cutoff `c n ≤ n` instead of
all `n` previous times: if this costs at most `H` recent observations at a time,
the additional error in the density is at most `(H+H²)/p`.  Thus in a block of
length `o(√p)` one can keep the set being tested fixed at its starting value.
-/

namespace Erdos478
noncomputable section
open Finset Filter Topology

/-- Labels observed strictly before `n`, including the observation `0!`. -/
def seen (p n : ℕ) := (range n).image (value p)

lemma seen_full {p : ℕ} (hp : p.Prime) : seen p p = (Ico 1 p).image (value p) := by
  ext b
  simp only [seen, mem_image, mem_range, mem_Ico]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact ⟨1,⟨le_rfl,hp.one_lt⟩, by simp [value]⟩
    | succ k => exact ⟨k+1, ⟨Nat.succ_pos _, hi⟩, rfl⟩
  · rintro ⟨i,⟨_,hi⟩,rfl⟩
    exact ⟨i,hi,rfl⟩

lemma seen_mono (p : ℕ) {m n : ℕ} (hm : m ≤ n) : seen p m ⊆ seen p n :=
  image_mono (value p) (range_mono hm)

lemma seen_growth (p : ℕ) {m n : ℕ} (hm : m ≤ n) : #(seen p n) ≤ #(seen p m) + (n-m) := by
  have hu : range n = range m ∪ Ico m n := by
    ext i
    simp only [mem_union,mem_range,mem_Ico]
    omega
  rw [seen,hu,image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le.trans (by rw [Nat.card_Ico])) _)

/-- The discrepancy at `n` for the test set observed strictly before `m`. -/
def deviation (p n m : ℕ) : ℝ :=
  (#(seen p m) : ℝ) / p - if value p n ∈ seen p m then 1 else 0

/-- The exponential weight is the factor for transporting the error to time `p`. -/
def discovery (p : ℕ) (c : ℕ → ℕ) : ℝ :=
  (∑ n ∈ range p, (1-1/(p:ℝ))^(p-(n+1)) * deviation p n (c n)) / p

lemma seen_step (p n : ℕ) :
    (#(seen p (n+1)):ℝ) = (1-1/(p:ℝ)) * #(seen p n) + 1 + deviation p n n := by
  have he : seen p (n+1) = insert (value p n) (seen p n) := by
    rw [seen,range_add_one,image_insert,seen]
  rw [he,deviation]
  by_cases h : value p n ∈ seen p n
  · rw [insert_eq_of_mem h,if_pos h]
    ring
  · rw [card_insert_of_notMem h, if_neg h, Nat.cast_add, Nat.cast_one]
    ring

/-- Exact finite identity with no estimates on the factorials. -/
lemma discovery_exact {p : ℕ} (hp : p.Prime) :
    discovery p id = (#((Ico 1 p).image (value p)) : ℝ) / p - (1-(1-1/(p:ℝ))^p) := by
  let a := 1 - 1/(p:ℝ)
  let f := fun n : ℕ => a^(p-n) * ((#(seen p n):ℝ) - p)
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha : a * p = (p:ℝ) - 1 := by unfold a; field_simp
  have he : ∀ n ∈ range p, a^(p-(n+1)) * deviation p n (id n) = f (n+1) - f n := by
    intro n hn
    have hn' := mem_range.mp hn
    simp only [f, id_eq, show p-n = p-(n+1)+1 by omega, pow_succ, seen_step]
    change _ = _ * (a * _ + 1 + _ - _) - _
    linear_combination -a^(p-(n+1)) * ha
  unfold discovery
  rw [sum_congr rfl he, sum_range_sub]
  simp only [f, tsub_self, pow_zero, one_mul, Nat.sub_zero, seen_full hp,
    show seen p 0 = ∅ by simp [seen], card_empty, Nat.cast_zero]
  unfold a
  field_simp
  ring

/-- The number of times that erasing a trailing window changes whether the new label
is in the old set. Each such time ends a pair with a short gap. -/
lemma erased_count {p H : ℕ} (hp : p.Prime) {c : ℕ → ℕ} (h : ∀ n < p, n ≤ c n + H) :
    #{n ∈ range p | value p n ∈ seen p n ∧ value p n ∉ seen p (c n)} ≤ H * H := by
  have : Fact p.Prime := ⟨hp⟩
  let R := fun n j : ℕ => n < p ∧ j < n ∧ value p n = value p (n-(j+1))
  have hf : ∀ j, j < H → Cap (fun n => R n j) H := by
    intro j hj
    apply Cap.inj (fun n : ℕ => n-(j+1))
      ((cap_gap_field (ZMod p) hp (Nat.succ_pos j)).mono hj)
    · rintro n ⟨hn,hj',he⟩
      exact ⟨by omega, by rwa [Nat.sub_add_cancel hj']⟩
    · rintro a b ⟨_,ha,_⟩ ⟨_,hb,_⟩ e
      omega
  refine (Cap.witness (Cap.lt H) R hf) _ ?_
  intro n hn
  obtain ⟨hn,hs,hc⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  obtain ⟨i,hi,he⟩ := mem_image.mp hs
  have hi' := mem_range.mp hi
  have he' : c n ≤ i := le_of_not_gt fun hl => hc (mem_image.mpr ⟨i,mem_range.mpr hl,he⟩)
  have := h n hn'
  exact ⟨n-i-1, by omega, hn', by omega, by rw [show n-(n-i-1+1) = i by omega, he]⟩

lemma discovery_err {p H : ℕ} (hp : p.Prime) {c : ℕ → ℕ}
    (h : ∀ n < p, c n ≤ n ∧ n ≤ c n + H) :
    |discovery p c - discovery p id| ≤ ((H:ℝ)+H^2) / p := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  let P := fun n => value p n ∈ seen p n ∧ value p n ∉ seen p (c n)
  have hdev (n : ℕ) (hn : n ∈ range p) :
      |deviation p n (c n) - deviation p n n| ≤ H/(p:ℝ) + if P n then 1 else 0 := by
    obtain ⟨hl,hu⟩ := h n (mem_range.mp hn)
    have hle : (#(seen p (c n)) : ℝ) / p ≤ #(seen p n) / (p:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (seen_mono p hl)) hp0.le
    have hge : (#(seen p n):ℝ)/p ≤ (#(seen p (c n)):ℝ)/p + H/(p:ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hp0.le
      exact_mod_cast (seen_growth p hl).trans (Nat.add_le_add_left (show n-c n ≤ H by omega) _)
    unfold deviation P
    by_cases h1 : value p n ∈ seen p (c n)
    · simp only [h1, seen_mono p hl h1, not_true_eq_false,and_false,if_false,if_true]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases h2 : value p n ∈ seen p n
    · simp only [h1,h2,not_false_eq_true,and_self,if_false,if_true]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [h1,h2,false_and,if_false]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr (div_le_self (by norm_num)
    (by exact_mod_cast hp.one_le))
  unfold discovery
  rw [← sub_div,abs_div,abs_of_pos hp0,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp0.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ range p, (H/(p:ℝ) + if P n then 1 else 0) := by
      refine sum_le_sum ?_
      intro n hn
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hz _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz
        (sub_le_self _ (by positivity)))).trans (hdev n hn)
    _ ≤ (H:ℝ)+H^2 := by
      rw [sum_add_distrib,sum_boole,sum_const,card_range,nsmul_eq_mul,
        mul_div_cancel₀ _ hp0.ne']
      apply add_le_add le_rfl
      rw [sq]
      exact_mod_cast erased_count hp (c := c) (H := H) fun n hn => (h n hn).2

/-- For any schedule of test sets lagging by at most `H(p)` samples with
`(H(p)+H(p)^2)/p → 0`, the arithmetic mean of the weighted discrepancies
is the only remaining term in the density limit. -/
theorem density_iff_discovery {H : ℕ → ℕ} {c : ℕ → ℕ → ℕ}
    (hc : ∀ p n, n < p → c p n ≤ n ∧ n ≤ c p n + H p)
    (hH : Tendsto (fun p => ((H p : ℝ)+(H p : ℝ)^2) / p) alongPrimes (𝓝 0)) :
    Tendsto
      (fun p : ℕ => (((Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p)
      (atTop ⊓ principal {p : ℕ | p.Prime})
      (nhds (1 - 1 / Real.exp 1)) ↔
    Tendsto (fun p => discovery p (c p)) alongPrimes (𝓝 0) := by
  have herr : Tendsto (fun p => discovery p (c p) - discovery p id) alongPrimes (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hH
    filter_upwards [primes_eventually] with p hp
    exact discovery_err hp (hc p)
  have he : Tendsto (fun p : ℕ => 1-(1-1/(p:ℝ))^p) alongPrimes
      (𝓝 (1 - 1 / Real.exp 1)) := by
    have ht := (Real.tendsto_one_add_div_pow_exp (-1)).mono_left
      (show alongPrimes ≤ atTop from inf_le_left)
    simpa only [Real.exp_neg, neg_div, ← sub_eq_add_neg, one_div] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ht
  constructor
  · intro ht
    have h := herr.add (ht.sub he)
    rw [sub_self, add_zero] at h
    refine h.congr' ?_
    filter_upwards [primes_eventually] with p hp
    change discovery p (c p) - discovery p id +
      ((#((Ico 1 p).image (value p)) : ℝ) / p - (1 - (1 - 1 / (p:ℝ))^p)) = _
    rw [← discovery_exact hp, sub_add_cancel]
  · intro ht
    have h := (ht.sub herr).add he
    rw [sub_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [primes_eventually] with p hp
    rw [sub_sub_cancel, discovery_exact hp, sub_add_cancel]
    rfl

/-- Test all members of each block against precisely the same set of old labels. -/
theorem density_iff_blocks {H : ℕ → ℕ} (hp : ∀ p, 0 < H p)
    (hH : Tendsto (fun p => ((H p : ℝ)+(H p : ℝ)^2) / p) alongPrimes (𝓝 0)) :
    Tendsto
      (fun p : ℕ => (((Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p)
      (atTop ⊓ principal {p : ℕ | p.Prime})
      (nhds (1 - 1 / Real.exp 1)) ↔
    Tendsto (fun p => discovery p (fun n => H p * (n / H p))) alongPrimes (𝓝 0) := by
  apply density_iff_discovery _ hH
  intro p n _
  have := Nat.mod_add_div n (H p)
  have := Nat.mod_lt n (hp p)
  omega

end
end Erdos478
