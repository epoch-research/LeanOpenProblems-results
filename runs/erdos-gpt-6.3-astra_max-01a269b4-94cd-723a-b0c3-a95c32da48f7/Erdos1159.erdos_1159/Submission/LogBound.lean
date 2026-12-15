import Submission.Weighted

/-!
# An order-dependent upper bound for Erdős 1159

For an `r`-uniform linear system of at most `r²` blocks and maximum degree `r`,
there is a set meeting each block at least once and at most
`⌈e * log (64*r) + log (log (64*r))⌉` times. First take a weighted sample subject to
the upper bound. A potential accounting for missed blocks and for blocks close to
saturation then permits one-point repairs of all missed blocks.
-/

open Finset Real

namespace Erdos1159.Selection

variable {α ι : Type} [DecidableEq α] [Fintype ι] {B : ι → Finset α} {C r : ℕ}

noncomputable def potential (B : ι → Finset α) (C : ℕ) (S : Finset α) : ℝ :=
  ∑ i, ((if #(S ∩ B i) = 0 then 1 else 0) + 2 * cost B C S i)

private theorem potential_small [Fintype α] {x p D : ℝ} (H : Control B C r x p D)
    (hsize : (Fintype.card ι : ℝ) ≤ (r : ℝ)^2) (hr : (0 : ℝ) < r)
    (hlow : r * exp (-(p * (1-D)) * r) ≤ 3 / 64) :
    ∃ S : Finset α, Capped B C S ∧ potential B C S < r / 8 := by
  let F := (univ : Finset α).powerset
  let w := weight B C x
  let Z := mass B C x univ
  have hZ : 0 < Z := mass_pos H.hx _
  let a := exp (-(p * (1-D)) * r)
  let b := exp ((exp 1 - 1) * p * r - C)
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hl (i : ι) :
      (∑ S ∈ F, w S * (if #(S ∩ B i) = 0 then 1 else 0)) ≤ a * Z := by
    simpa only [H.sizes] using H.missed (B i)
  have hu (i : ι) : (∑ S ∈ F, w S * cost B C S i) ≤ b * Z := by
    simpa only [H.sizes] using cost_mean (B := B) (C := C) H.hx H.hp H.hp' H.hpx univ i
  have h : (∑ S ∈ F, w S * potential B C S) < ∑ S ∈ F, w S * (r / 8) := by
    simp only [potential, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : ι, (a + 2*b)*Z := by
        refine sum_le_sum fun i _ => ?_
        simp_rw [mul_add, mul_left_comm (w _) 2]
        rw [sum_add_distrib, ← mul_sum]
        linarith [hl i, hu i]
      _ = Fintype.card ι * (a + 2*b)*Z := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
      _ < (r / 8 : ℝ) * Z := by
        refine mul_lt_mul_of_pos_right (lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right hsize (show 0 ≤ a + 2*b by positivity)) ?_) hZ
        have h₁ : r * a ≤ 3/64 := hlow
        have h₂ : r * b ≤ 1/64 := H.high.trans H.small
        rw [sq, mul_assoc]
        nlinarith [mul_lt_mul_of_pos_left (show r * (a + 2*b) < 1/8 by linarith) hr]
      _ = _ := by rw [← sum_mul, mul_comm]; rfl
  obtain ⟨S, _, hs⟩ := exists_lt_of_sum_lt h
  have hw : 0 < w S := lt_of_le_of_ne (weight_nonneg H.hx S) (by
    intro he
    rw [← he, zero_mul, zero_mul] at hs
    exact hs.false)
  refine ⟨S, ?_, lt_of_mul_lt_mul_left hs hw.le⟩
  by_contra hc
  have hzero : w S = 0 := if_neg hc
  exact hw.ne' hzero

omit [Fintype ι] in
private lemma cost_nonneg (S : Finset α) (i : ι) : 0 ≤ cost B C S i := (exp_pos _).le

private theorem cheap_point (hsizes : ∀ i, #(B i) = r)
    (hlin : ∀ i j, i ≠ j → #(B i ∩ B j) ≤ 1) (he : exp (-(C : ℝ)) ≤ 1/64)
    {S : Finset α} (hS : potential B C S < r/8)
    (i : ι) (hempty : #(S ∩ B i) = 0) :
    ∃ a ∈ B i, (∑ j with a ∈ B j, cost B C S j) < 1/8 := by
  classical
  have htot : (∑ j, cost B C S j) < r / 16 := by
    have hh : 2 * ∑ j, cost B C S j ≤ potential B C S := by
      unfold potential
      rw [mul_sum]
      exact sum_le_sum fun j _ => le_add_of_nonneg_left (by split <;> norm_num)
    linarith
  have hcost : cost B C S i ≤ 1/64 := by simpa [cost, hempty] using he
  suffices (∑ a ∈ B i, ∑ j with a ∈ B j, cost B C S j) <
      ∑ _a ∈ B i, (1/8 : ℝ) from exists_lt_of_sum_lt this
  simp_rw [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ j, (cost B C S j + if j = i then r * cost B C S i else 0) := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_ite_mem, sum_const, nsmul_eq_mul]
      by_cases hij : j = i
      · subst j
        rw [if_pos rfl, inter_self, hsizes]
        exact le_add_of_nonneg_left (cost_nonneg S _)
      · rw [if_neg hij, add_zero]
        exact mul_le_of_le_one_left (cost_nonneg _ _) (by exact_mod_cast hlin i j (Ne.symm hij))
    _ < _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, nsmul_eq_mul, hsizes]
      have hp : 0 ≤ (r : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hcost hp]

private theorem improve {S : Finset α} (hcap : Capped B C S)
    (i : ι) (hi : #(S ∩ B i) = 0) {a : α} (ha : a ∈ B i)
    (hs : (∑ j with a ∈ B j, cost B C S j) < 1/8) :
    Capped B C (insert a S) ∧ potential B C (insert a S) < potential B C S := by
  classical
  have han : a ∉ S := by
    intro haa
    have : a ∈ S ∩ B i := mem_inter.mpr ⟨haa, ha⟩
    simp [card_eq_zero.mp hi] at this
  have he (j : ι) (h : a ∈ B j) :
      #(insert a S ∩ B j) = #(S ∩ B j) + 1 := by
    rw [insert_inter_of_mem h, card_insert_of_notMem (show a ∉ S ∩ B j by simp [han])]
  constructor
  · intro j
    by_cases h : a ∈ B j
    · have hl : cost B C S j < 1 := lt_of_le_of_lt
        (single_le_sum (f := cost B C S) (fun _ _ => cost_nonneg _ _) (by simp [h]))
        (lt_trans hs (by norm_num))
      rw [he j h]
      have hlt : (#(S ∩ B j) : ℝ) < C := sub_neg.mp (exp_lt_one_iff.mp hl)
      exact Nat.succ_le_of_lt (by exact_mod_cast hlt)
    · rw [insert_inter_of_notMem h]
      exact hcap j
  · let gap (T : Finset α) (j : ι) : ℝ := if #(T ∩ B j) = 0 then 1 else 0
    have hgap : (∑ j, gap (insert a S) j) + 1 ≤ ∑ j, gap S j := by
      rw [← show (∑ j : ι, if j = i then (1 : ℝ) else 0) = 1 by simp, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases hij : j = i
      · subst j
        simp only [gap, he i ha, hi]
        norm_num
      · rw [if_neg hij, add_zero]
        by_cases h : a ∈ B j
        · simp only [gap, he j h, Nat.add_one_ne_zero, if_false]
          split <;> norm_num
        · simp [gap, insert_inter_of_notMem h]
    have hw : (∑ j, cost B C (insert a S) j) ≤ (∑ j, cost B C S j) +
        2 * ∑ j with a ∈ B j, cost B C S j := by
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases h : a ∈ B j
      · rw [if_pos h]
        have hc : cost B C (insert a S) j = cost B C S j * exp 1 := by
          unfold cost
          rw [he j h, Nat.cast_add, Nat.cast_one, add_sub_right_comm, exp_add]
        rw [hc]
        linarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le (cost_nonneg (B := B) (C := C) S j)]
      · simp [cost, h, insert_inter_of_notMem h]
    change (∑ j, (gap (insert a S) j + 2 * cost B C (insert a S) j)) <
      ∑ j, (gap S j + 2 * cost B C S j)
    simp only [sum_add_distrib, ← mul_sum]
    linarith

variable [Fintype α]

/-- A finite sufficient condition on the parameters. -/
theorem Control.select {x p D : ℝ} (H : Control B C r x p D)
    (hsize : Fintype.card ι ≤ r^2) (hr : 1 ≤ r)
    (hlin : ∀ i j, i ≠ j → #(B i ∩ B j) ≤ 1)
    (hlow : r * exp (-(p * (1-D)) * r) ≤ 3 / 64) :
    ∃ S : Finset α, ∀ i, 1 ≤ #(S ∩ B i) ∧ #(S ∩ B i) ≤ C := by
  classical
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have he : exp (-(C : ℝ)) ≤ 1/64 := by
    refine le_trans ?_ (H.high.trans H.small)
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le hr')
    rw [exp_le_exp]
    have hm : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (one_le_exp zero_le_one)
    linarith [mul_nonneg (mul_nonneg hm H.hp) (by positivity : (0 : ℝ) ≤ r)]
  obtain ⟨S₀, hc₀, hs₀⟩ := potential_small H (by exact_mod_cast hsize) (by linarith) hlow
  let F := (univ : Finset α).powerset.filter (Capped B C)
  have hF : S₀ ∈ F := by simp [F, hc₀]
  obtain ⟨S, hs, hmin⟩ := F.exists_min_image (potential B C) ⟨_, hF⟩
  have hc : Capped B C S := (mem_filter.mp hs).2
  have hpot := lt_of_le_of_lt (hmin _ hF) hs₀
  refine ⟨S, fun i => ⟨?_, hc i⟩⟩
  by_contra! hi
  have hzero : #(S ∩ B i) = 0 := by omega
  obtain ⟨a, ha, hcheap⟩ := cheap_point H.sizes hlin he hpot i hzero
  obtain ⟨hc', hlt⟩ := improve hc i hzero ha hcheap
  exact hlt.not_ge (hmin (insert a S) (by simp [F, hc']))

/-- Selection in a linear block system with constant block size and bounded degree. -/
theorem select_of_log (hr : 1 ≤ r)
    (hsizes : ∀ i, #(B i) = r) (hdegrees : ∀ a, #{i | a ∈ B i} ≤ r)
    (hsize : Fintype.card ι ≤ r^2) (hlin : ∀ i j, i ≠ j → #(B i ∩ B j) ≤ 1)
    {m : ℝ} (hm : 1 ≤ m) (hrm : 64 * r ≤ exp m) (hC : exp 1 * m + log m ≤ C) :
    ∃ S : Finset α, ∀ i, 1 ≤ #(S ∩ B i) ∧ #(S ∩ B i) ≤ C := by
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hm0 : 0 < m := by linarith
  by_cases hmr : (r : ℝ) ≤ m
  · have hrc : r ≤ C := by
      have h : (r : ℝ) ≤ C := by nlinarith [log_nonneg hm, mul_lt_mul_of_pos_right exp_one_gt_two hm0]
      exact_mod_cast h
    exact ⟨univ, fun i => by rw [univ_inter, hsizes]; exact ⟨hr, hrc⟩⟩
  let p := m / r
  let x := p / (1-p)
  let D := 1 / (64*m)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one hr0).mpr (not_le.mp hmr)
  have hp0 : 0 < 1 - p := by linarith
  have hpr : p * r = m := div_mul_cancel₀ _ hr0.ne'
  have hD : D ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hh : r * exp ((exp 1 - 1) * p * r - C) ≤ D := by
    calc
      _ ≤ r * exp (-(m + log m)) := by
        rw [mul_assoc, hpr]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hr0.le
        linarith
      _ ≤ D := by
        rw [exp_neg, exp_add, exp_log hm0, ← div_eq_mul_inv]
        unfold D
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hrm hm0.le]
  have H : Control B C r x p D := ⟨hsizes, hdegrees, div_nonneg hp hp0.le, hp, hp',
    mul_div_cancel₀ _ hp0.ne', hh, hD⟩
  refine H.select hsize hr hlin ?_
  have h' : -(p * (1-D)) * r = 1/64 - m := by
    have e : m * D = 1/64 := by unfold D; field_simp
    calc
      _ = p * r * D - p * r := by ring
      _ = _ := by rw [hpr, e]
  rw [h', exp_sub, ← mul_div_assoc, div_le_div_iff₀ (exp_pos _) (by norm_num)]
  have he : exp (1 / 64) ≤ 3 := le_trans (exp_le_exp.mpr (by norm_num)) exp_one_lt_three.le
  nlinarith [mul_le_mul_of_nonneg_left he hr0.le]

end Erdos1159.Selection

open Configuration ProjectivePlane

namespace Erdos1159

/-- Every plane admits a blocker with at most `e * log q + log log q + O(1)`
points on a line, with an explicit bound in terms of the order `q`. -/
theorem logarithmic_bound (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] :
    let m := log (64 * ((order P L : ℝ) + 1))
    ∃ S : Set P, ∀ l : L,
      1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧
      (S ∩ {p : P | p ∈ l}).ncard ≤ ⌈exp 1 * m + log m⌉₊ := by
  classical
  intro m
  let B (l : L) := univ.filter (fun p : P => p ∈ l)
  let r := order P L + 1
  have hr : 1 ≤ r := Nat.le_add_left _ _
  have hsizes (l : L) : #(B l) = r := by
    rw [show #(B l) = Fintype.card {p : P // p ∈ l} from (Fintype.card_subtype _).symm,
      ← Nat.card_eq_fintype_card, ← pointCount, pointCount_eq]
  have hdegrees (p : P) : #{l | p ∈ B l} ≤ r := by
    simp only [B, mem_filter, mem_univ, true_and]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount, lineCount_eq]
  have hsize : Fintype.card L ≤ r^2 := by
    rw [card_lines P L]
    unfold r
    nlinarith
  have hlin (i j : L) (hne : i ≠ j) : #(B i ∩ B j) ≤ 1 := by
    rw [card_le_one]
    simp only [B, mem_inter, mem_filter, mem_univ, true_and]
    exact fun _ hp _ hq => (Nondegenerate.eq_or_eq hp.1 hq.1 hp.2 hq.2).resolve_right hne
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm : 64 * r = exp m := by
    unfold m r
    rw [exp_log (by positivity)]
    push_cast
    rfl
  have hm : 1 ≤ m := exp_le_exp.mp (by rw [← hrm]; linarith [exp_one_lt_three])
  obtain ⟨T, hT⟩ := Selection.select_of_log hr hsizes hdegrees hsize hlin hm hrm.le
    (Nat.le_ceil (exp 1 * m + log m))
  refine ⟨T, fun l => ?_⟩
  have eq : ((T : Set P) ∩ {p : P | p ∈ l}) = ↑(T ∩ B l) := by ext; simp [B]
  rw [eq, Set.ncard_coe_finset]
  exact hT l

end Erdos1159
