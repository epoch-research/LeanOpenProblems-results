import Submission.WalkSetup

/-!
# Complete mean of the signs along a history

Group the signs by prime, then by residue. For one prime, the exceptional
points where a residue is hit are disjoint. This gives one factor `1/p` per
distinct residue. A label occurring just once gives exact cancellation;
otherwise two of its occurrences already pay for the factor `1/H` in the fee.
-/

noncomputable section
namespace ET
open Finset Walk

namespace SG

variable {p : ℕ}

lemma hit_iff {r x : ℕ} (hr : r < p) (hx : x ∈ Ioc 0 p) :
    p ∣ x + r ↔ x = p - r := by
  obtain ⟨hx₀, hxp⟩ := mem_Ioc.mp hx
  constructor
  · intro hd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    omega
  · intro he
    rw [show x + r = p by omega]

lemma sum_hit {r : ℕ} (hr : r < p) (c : ℝ) :
    (∑ x ∈ Ioc 0 p, if p ∣ x + r then c else 0) = c := by
  calc
    _ = ∑ x ∈ Ioc 0 p, if x = p - r then c else 0 :=
      sum_congr rfl fun _ hx ↦ by simp only [hit_iff hr hx]
    _ = c := by
      rw [sum_ite_eq', if_pos (mem_Ioc.mpr ⟨by omega, Nat.sub_le ..⟩)]

lemma avg_mark {r : ℕ} (hr : r < p) : avg p (fun x ↦ mark p (x + r)) = 0 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [avg, mark, sum_sub_distrib, sum_hit hr, sum_const, Nat.card_Ioc, tsub_zero,
    nsmul_eq_mul, mul_one_div_cancel hp, sub_self, zero_div]

lemma mark_pow_le (hp : 0 < p) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    |mark p n ^ k| ≤ (1 + if p ∣ n then (p : ℝ) else 0) * (1 / (p : ℝ)) := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hp
  have h₀ : 0 ≤ 1 / (p : ℝ) := by positivity
  have h₁ : 1 / (p : ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa)
  rw [abs_pow, mark]
  by_cases hd : p ∣ n
  · rw [if_pos hd, if_pos hd, abs_of_nonneg (sub_nonneg.mpr h₁)]
    refine (pow_le_one₀ (sub_nonneg.mpr h₁) (sub_le_self _ h₀)).trans ?_
    rw [add_mul, mul_one_div_cancel (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  · rw [if_neg hd, if_neg hd, zero_sub, abs_neg, abs_of_nonneg h₀, add_zero, one_mul]
    exact pow_le_of_le_one h₀ h₁ hk.ne'

/-- The contribution of distinct pairs `s` with multiplicities `m`. -/
def block (s : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ) (x : ℕ) : ℝ :=
  ∏ a ∈ s, mark a.1 (x + a.2) ^ m a

variable {s : Finset (ℕ × ℕ)} {m : ℕ × ℕ → ℕ}

lemma avg_empty (hp : 0 < p) (m : ℕ × ℕ → ℕ) : avg p (block ∅ m) = 1 := by
  simp only [avg, block, prod_empty, sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul,
    mul_one, div_self (Nat.cast_ne_zero.mpr hp.ne' : (p : ℝ) ≠ 0)]

/-- At most one factor in the product differs from 1. -/
lemma prod_hits (hs : ∀ a ∈ s, a.1 = p ∧ a.2 < p) {x : ℕ} (hx : x ∈ Ioc 0 p) :
    (∏ a ∈ s, (1 + if p ∣ x + a.2 then (p : ℝ) else 0)) =
      1 + ∑ a ∈ s, if p ∣ x + a.2 then (p : ℝ) else 0 := by
  let w (a : ℕ × ℕ) : ℝ := if p ∣ x + a.2 then p else 0
  change (∏ a ∈ s, (1 + w a)) = 1 + ∑ a ∈ s, w a
  by_cases h : ∃ a ∈ s, p ∣ x + a.2
  · obtain ⟨a, ha, hd⟩ := h
    have hz (b) (hb : b ∈ s) (hne : b ≠ a) : w b = 0 := by
      refine if_neg fun hd' ↦ hne (Prod.ext ((hs b hb).1.trans (hs a ha).1.symm) ?_)
      have hx₀ := (mem_Ioc.mp hx).1
      have he := (hit_iff (hs a ha).2 hx).mp hd
      have he' := (hit_iff (hs b hb).2 hx).mp hd'
      omega
    rw [sum_eq_single_of_mem _ ha hz, prod_eq_single_of_mem _ ha]
    intro b hb hne
    rw [hz b hb hne, add_zero]
  · have hz (a) (ha : a ∈ s) : w a = 0 := if_neg fun hd ↦ h ⟨a, ha, hd⟩
    rw [sum_eq_zero hz, add_zero]
    exact prod_eq_one fun a ha ↦ by rw [hz a ha, add_zero]

lemma abs_block_le (hs : ∀ a ∈ s, a.1 = p ∧ a.2 < p) (hm : ∀ a ∈ s, 0 < m a)
    {x : ℕ} (hx : x ∈ Ioc 0 p) :
    |block s m x| ≤ (1 + ∑ a ∈ s, if p ∣ x + a.2 then (p : ℝ) else 0) *
      ∏ a ∈ s, 1 / (a.1 : ℝ) := by
  have hp := lt_of_lt_of_le (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2
  rw [block, abs_prod, ← prod_hits hs hx, ← prod_mul_distrib]
  refine prod_le_prod (fun _ _ ↦ abs_nonneg _) fun a ha ↦ ?_
  rw [(hs a ha).1]
  exact mark_pow_le hp (hm a ha) _

lemma abs_avg_block_le (hp : 0 < p) (hs : ∀ a ∈ s, a.1 = p ∧ a.2 < p)
    (hm : ∀ a ∈ s, 0 < m a) :
    |avg p (block s m)| ≤ (1 + (s.card : ℝ)) * ∏ a ∈ s, 1 / (a.1 : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [avg, abs_div, abs_of_pos hp', div_le_iff₀ hp']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx ↦ abs_block_le hs hm hx).trans ?_)
  have he : (∑ a ∈ s, ∑ x ∈ Ioc 0 p, if p ∣ x + a.2 then (p : ℝ) else 0) =
      ∑ _a ∈ s, (p : ℝ) := sum_congr rfl fun a ha ↦ sum_hit (hs a ha).2 _
  rw [← sum_mul, sum_add_distrib, sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_one,
    sum_comm, he, sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma absorb {H : ℝ} (hH : 1 ≤ H) {d k : ℕ} (hd : d ≤ k) (hk : 2 ≤ k) :
    1 + (d : ℝ) ≤ (2 * Real.sqrt H)^k * (1 / H) := by
  have h₀ : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have h₂ : 1 + (d : ℝ) ≤ 2^k := by
    have : 1 + d ≤ 2^k := by have := Nat.lt_two_pow_self (n := k); omega
    exact_mod_cast this
  have hu : H ≤ Real.sqrt H ^ k :=
    (Real.sq_sqrt h₀.le).symm.le.trans (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hH) hk)
  rw [mul_pow, ← mul_div_assoc, mul_one, le_div_iff₀ h₀]
  exact mul_le_mul h₂ hu h₀.le (by positivity)

/-- The bound for a label that occurs, including the fee for this label. -/
lemma label_bound {H : ℝ} (hH : 1 ≤ H) (hp : 0 < p) (hne : s.Nonempty)
    (hs : ∀ a ∈ s, a.1 = p ∧ a.2 < p) (hm : ∀ a ∈ s, 0 < m a) :
    |avg p (block s m)| ≤ (2 * Real.sqrt H)^(∑ a ∈ s, m a) * (1 / H) *
      ∏ a ∈ s, 1 / (a.1 : ℝ) := by
  have hc : s.card ≤ ∑ a ∈ s, m a := by
    rw [card_eq_sum_ones]
    exact sum_le_sum hm
  by_cases hk : 2 ≤ ∑ a ∈ s, m a
  · exact (abs_avg_block_le hp hs hm).trans
      (mul_le_mul_of_nonneg_right (absorb hH hc hk) (prod_nonneg fun _ _ ↦ by positivity))
  · have hpos := card_pos.mpr hne
    obtain ⟨a, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    have ha := hs a (mem_singleton_self a)
    have hma : m a = 1 := by
      rw [sum_singleton] at hk
      have := hm a (mem_singleton_self a)
      omega
    have he : block {a} m = fun x ↦ mark p (x + a.2) := by
      funext x
      rw [block, prod_singleton, hma, pow_one, ha.1]
    rw [he, avg_mark ha.2, abs_zero, prod_singleton]
    positivity

/-- Distinct pairs in the history with first coordinate `p`. -/
def fiber (l : History) (p : ℕ) := l.toFinset.filter (·.1 = p)

-- Use the same `BEq` for counts as in `Finset.prod_list_map_count` and
-- `List.sum_toFinset_count_eq_length`.
local instance : BEq (ℕ × ℕ) := instBEqOfDecidableEq

def component (l : History) (p : ℕ) := block (fiber l p) (fun a ↦ l.count a)

def charge (H : ℝ) (l : History) (p : ℕ) :=
  (2 * Real.sqrt H)^(∑ a ∈ fiber l p, l.count a) * (1 / H) *
    ∏ a ∈ fiber l p, 1 / (a.1 : ℝ)

variable {P : Finset ℕ} {l : History}

lemma fiber_nonempty : (fiber l p).Nonempty ↔ p ∈ labels l := by
  simp only [fiber, filter_nonempty_iff, labels, mem_image]

lemma labels_subset (hv : Valid P l) : labels l ⊆ P :=
  image_subset_iff.mpr fun a ha ↦ (hv a (List.mem_toFinset.mp ha)).1

lemma component_periodic (l : History) (p : ℕ) : Function.Periodic (component l p) p := by
  intro x
  unfold component block
  refine prod_congr rfl fun a ha ↦ ?_
  have he : a.1 = p := (mem_filter.mp ha).2
  rw [he, Nat.add_right_comm x p]
  simp only [mark, Nat.dvd_add_self_right]

lemma factor_mean (hcrt : ProductMeans) (hp : ∀ p ∈ P, Nat.Prime p) (hv : Valid P l) :
    avg (period P) (signs l) = ∏ p ∈ labels l, avg p (component l p) := by
  have hs : signs l = fun x ↦ ∏ p ∈ P, component l p x := by
    funext x
    rw [signs, prod_list_map_count]
    exact (prod_fiberwise_of_maps_to (g := Prod.fst) (s := l.toFinset) (t := P)
      (fun a ha ↦ (hv a (List.mem_toFinset.mp ha)).1)
      (fun a ↦ mark a.1 (x + a.2) ^ l.count a)).symm
  rw [hs, hcrt P hp (component l) (fun p _ ↦ component_periodic l p)]
  symm
  refine prod_subset (labels_subset hv) fun p hpP hpl ↦ ?_
  have he : fiber l p = ∅ := not_nonempty_iff_eq_empty.mp (mt fiber_nonempty.mp hpl)
  rw [component, he]
  exact avg_empty (hp p hpP).pos _

lemma component_bound {H : ℝ} (hH : 1 ≤ H) (hp : ∀ p ∈ P, Nat.Prime p) (hv : Valid P l)
    (hpl : p ∈ labels l) : |avg p (component l p)| ≤ charge H l p := by
  refine label_bound hH (hp p (labels_subset hv hpl)).pos (fiber_nonempty.mpr hpl) ?_ ?_
  · intro a ha
    obtain ⟨ha', he⟩ := mem_filter.mp ha
    exact ⟨he, (hv a (List.mem_toFinset.mp ha')).2.trans_eq he⟩
  · exact fun a ha ↦ List.count_pos_iff.mpr (List.mem_toFinset.mp (mem_filter.mp ha).1)

lemma prod_charge (H : ℝ) (l : History) :
    (∏ p ∈ labels l, charge H l p) = (2 * Real.sqrt H)^l.length * fee H l := by
  have ht : ∀ a ∈ l.toFinset, a.1 ∈ labels l := fun a ha ↦ mem_image_of_mem Prod.fst ha
  unfold charge fiber
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum,
    sum_fiberwise_of_maps_to (g := Prod.fst) ht, List.sum_toFinset_count_eq_length,
    prod_fiberwise_of_maps_to (g := Prod.fst) ht, mul_assoc, fee]

end SG

namespace Walk

/-- Complete-period sign bound with one fee per distinct label and per distinct pair. -/
theorem sign_mean (hcrt : ProductMeans) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hH : 1 ≤ mass P) {l : History} (hv : Valid P l) :
    |avg (period P) (signs l)| ≤ (2 * Real.sqrt (mass P))^l.length * fee (mass P) l := by
  rw [SG.factor_mean hcrt hp hv, abs_prod, ← SG.prod_charge]
  exact prod_le_prod (fun _ _ ↦ abs_nonneg _) fun _ h ↦ SG.component_bound hH hp hv h

end Walk
end ET
