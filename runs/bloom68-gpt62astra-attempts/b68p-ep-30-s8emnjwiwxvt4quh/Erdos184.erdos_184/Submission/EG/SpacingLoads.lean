import Submission.EG.SpacingAnchor

/-! # Independent pivot loads

Conditionally on an anchor and the comparison marks, positions of pivots are
iid. We charge the conditional mean and a sum of squared centered loads. Only
independence *at one height* is needed; dyadic summation bounds the total variance.
-/
namespace EG184.Spacing
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {K : ℕ}

/-- Enlarge the sibling target to the whole parent block. -/
def hit (a : Slot K) (l : ℕ) (z : Slot K) :=
  flag (InBlock (a.val / 2^(l+1) * 2^(l+1)) (2^(l+1)) z.val)
def rate (K l : ℕ) : ℝ := (2:ℝ)^(l+1) / 2^K
lemma avg_hit (a : Slot K) {l : ℕ} (hl : l < K) : avg (hit a l) = rate K l := by
  unfold hit; simpa only [rate,Nat.cast_pow,Nat.cast_ofNat] using avg_block
    (block_end (p := 2^(l+1)) (by positivity) (Nat.pow_dvd_pow 2 hl) a.isLt)
lemma hit_nn (a : Slot K) (l : ℕ) (z : Slot K) : 0 ≤ hit a l z := flag_nn _
lemma hit_one (x : V → Slot K) {l : ℕ} {u v : V} (h : Across (pos x) l u v) :
    hit (x v) l (x u) = 1 := by
  obtain ⟨he,_⟩ := h
  unfold cell at he
  have hd := Nat.div_add_mod' (pos x u) (2^(l+1)); rw [he] at hd
  have hm := Nat.mod_lt (pos x u) (show 0 < 2^(l+1) by positivity)
  apply if_pos; change pos x v / 2^(l+1)*2^(l+1) ≤ pos x u ∧ pos x u < pos x v / 2^(l+1)*2^(l+1)+2^(l+1)
  omega

/-- Fraction of a half-interval that a raw mark can charge. -/
def cap (l : ℕ) (t : ℝ) := min 1 (t / (2:ℝ)^l)
lemma cap_nn (l : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cap l t := le_min (by norm_num) (by positivity)

def weight (K : ℕ) (P : Finset V) (m : V → ℝ) := ∑ i ∈ P, m i / (2:ℝ)^K

def load (x : V → Slot K) (a : Slot K) (P : Finset V) (m : V → ℝ) (l : ℕ) :=
  ∑ i ∈ P, cap l (m i) * hit a l (x i)

def noise (x : V → Slot K) (a : Slot K) (P : Finset V) (m : V → ℝ) (l : ℕ) :=
  ∑ i ∈ P, cap l (m i) * (hit a l (x i) - rate K l)

def allowance (x : V → Slot K) (a : Slot K) (P : Finset V) (m : V → ℝ) :=
  1 + 2 * weight K P m + ∑ l ∈ range K, (noise x a P m l)^2

lemma allowance_nn (x : V → Slot K) (a : Slot K) (P : Finset V) (m : V → ℝ)
    (hm : ∀ i ∈ P, 0 ≤ m i) : 0 ≤ allowance x a P m := by
  have hw : 0 ≤ weight K P m := sum_nonneg fun i hi => div_nonneg (hm i hi) (by positivity)
  unfold allowance; positivity

lemma allowance_congr {x y : V → Slot K} (a : Slot K) (P : Finset V) {m n : V → ℝ}
    (hx : ∀ i ∈ P, x i = y i) (hm : ∀ i ∈ P, m i = n i) :
    allowance x a P m = allowance y a P n := by
  have hw : weight K P m = weight K P n := sum_congr rfl fun i hi => by rw [hm i hi]
  have hd l : noise x a P m l = noise y a P n l := sum_congr rfl fun i hi => by rw [hm i hi,hx i hi]
  simp only [allowance,hw,hd]

lemma load_le_allowance (x : V → Slot K) (a : Slot K) (P : Finset V) (m : V → ℝ)
    {l : ℕ} (hl : l < K) : load x a P m l ≤ allowance x a P m := by
  have h₁ : noise x a P m l = load x a P m l - ∑ i ∈ P, cap l (m i) * rate K l := by
    simp only [noise,load,mul_sub,sum_sub_distrib]
  have h₂ : (∑ i ∈ P, cap l (m i) * rate K l) ≤ 2*weight K P m := by
    rw [weight,mul_sum]; apply sum_le_sum; intro i _
    calc
      _ ≤ (m i/(2:ℝ)^l) * rate K l := mul_le_mul_of_nonneg_right (min_le_right ..) (by unfold rate; positivity)
      _ = _ := by unfold rate; rw [pow_succ]; field_simp
  have h₃ := single_le_sum (f := fun l => (noise x a P m l)^2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr hl)
  unfold allowance
  linarith [sq_nonneg (noise x a P m l - 1/2)]

lemma cap_variance_sum (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ l ∈ range K, cap l t ^ 2 * rate K l) ≤ 8*(t/(2:ℝ)^K) := by
  let p (l : ℕ) := (2:ℝ)^l
  have hh l : p l * (cap l t)^2 ≤ (if p l ≤ t then p l else 0) +
      t*(if t ≤ p l then t/p l else 0) := by
    have hp : 0 < p l := by dsimp [p]; positivity
    by_cases h : p l ≤ t
    · have hc : cap l t = 1 := min_eq_left ((one_le_div hp).mpr h)
      rw [hc, if_pos h]; simp only [one_pow,mul_one]; apply le_add_of_nonneg_right
      split <;> positivity
    · have hc : cap l t = t/p l := min_eq_right ((div_le_one hp).mpr (by linarith))
      rw [hc,if_neg h,if_pos (le_of_not_ge h),zero_add]; apply le_of_eq; field_simp
  have hsum := sum_le_sum (s := range K) fun l _ => hh l
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hs := dyadic_small K t ht
  have hb := mul_le_mul_of_nonneg_left (dyadic_tail K t ht) ht
  have H : ∑ l ∈ range K, p l * (cap l t)^2 ≤ 4*t := by
    change (∑ l ∈ range K, if p l ≤ t then p l else 0) ≤ _ at hs
    change t*(∑ l ∈ range K, if t ≤ p l then t / p l else 0) ≤ _ at hb
    linarith
  calc
    _ = (2/(2:ℝ)^K) * ∑ l ∈ range K, p l * (cap l t)^2 := by
      rw [mul_sum]; apply sum_congr rfl; intro l _; simp only [rate,p,pow_succ]; ring
    _ ≤ (2/(2:ℝ)^K)*(4*t) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

private lemma centered_sq (a : Slot K) {l : ℕ} (hl : l < K) (c : ℝ) :
    avg (fun z => (c*(hit a l z - rate K l))^2) ≤ c^2*rate K l := by
  have he z : (c*(hit a l z - rate K l))^2 = c^2*((1-2*rate K l)*hit a l z + (rate K l)^2) := by
    have hh : hit a l z ^ 2 = hit a l z := flag_sq _
    rw [mul_pow,sub_sq,hh]; ring
  rw [avg_congr he, avg_scale, avg_add, avg_scale, avg_hit a hl, avg_const]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); nlinarith [sq_nonneg (rate K l)]

/-- Mean budget for a fixed anchor and fixed marks and an iid family of pivots. -/
lemma avg_allowance [Fintype V] (a : Slot K) (P : Finset V) (m : V → ℝ)
    (hm : ∀ i ∈ P, 0 ≤ m i) :
    avg (fun x : V → Slot K => allowance x a P m) ≤ 1 + 10 * weight K P m := by
  have hl (l : ℕ) (hl : l ∈ range K) : avg (fun x : V → Slot K => (noise x a P m l)^2) ≤
      ∑ i ∈ P, cap l (m i)^2 * rate K l := by
    unfold noise; rw [avg_iid_square P (fun i z => cap l (m i)*(hit a l z - rate K l))]
    · exact sum_le_sum fun i _ => centered_sq a (mem_range.mp hl) _
    · intro i _; rw [avg_scale, avg_sub, avg_const, avg_hit a (mem_range.mp hl)]; ring
  have H := sum_le_sum hl
  rw [sum_comm] at H
  have hb : (∑ i ∈ P, ∑ l ∈ range K, cap l (m i)^2 * rate K l) ≤ 8*weight K P m := by
    rw [weight,mul_sum]; exact sum_le_sum fun i hi => cap_variance_sum K (m i) (hm i hi)
  simp only [allowance, avg_add, avg_const, avg_sum]
  linarith

end
end EG184.Spacing
