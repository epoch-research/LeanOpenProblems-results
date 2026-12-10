import Submission.E713.TableScale
import Submission.E713.TableCap

/-! # Polynomial control of the first mass and the square-neighborhood defect

The second positive exponent is chosen *after* obtaining a uniform saving
in the number of high pair-nodes. It is fixed in both saving hypotheses.
-/
namespace E713.Table
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

lemma tail_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℝ) :
    tail G t = ∑ p : V × V, if t ≤ (num G p : ℝ) then num G p else 0 := by
  rw [Fintype.sum_prod_type]; rfl

lemma tail_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℝ) (K : ℕ) (ht : t ≤ K) :
    tail G 4 ≤ (excess G).card*K + tail G t := by
  rw [tail_sum,tail_sum,excess,card_filter,sum_mul,← sum_add_distrib]
  apply sum_le_sum; intro p _; change (if (4:ℝ) ≤ num G p then _ else _) ≤ (if 4 ≤ num G p then _ else _) * K + _
  by_cases h : 4 ≤ num G p
  · have h' : (4:ℝ) ≤ num G p := by exact_mod_cast h
    rw [if_pos h,if_pos h',one_mul]; split_ifs with hk; omega
    have := (lt_of_not_ge hk).le.trans ht; exact_mod_cast (by simpa using this : (num G p : ℝ) ≤ K)
  · have hn : ¬ (4:ℝ) ≤ num G p := by exact_mod_cast h
    rw [if_neg hn]; exact Nat.zero_le _

private abbrev l₁ : ℝ := 1/256

lemma excess_save {G : Hosts} (hf : Avoids G) (hd : FineDeg G) (hS : ShadowSave G) :
    PowerSave fun n ↦ (excess (G n)).card := by
  let K := cut l₁
  let M (n) := capped (G n) 4 (K n)
  have hk := cut_cap (by norm_num [l₁] : 0 < l₁)
  have hk2 : ∀ᶠ n : ℕ in atTop, (K n : ℝ)^2 ≤ (n:ℝ)^((1:ℝ)/64) := by
    filter_upwards [hk] with n hh
    calc _ ≤ ((n:ℝ)^(2*l₁))^2 := by gcongr
         _ = _ := by rw [← Real.rpow_mul_natCast (by positivity)]; norm_num [l₁]
  have cap : ∀ᶠ n : ℕ in atTop, 1+(((K n)^2*4 : ℕ) : ℝ) ≤ (n:ℝ)^((1:ℝ)/32) := by
    filter_upwards [hk2,pow_grows (by norm_num : 0 < (1:ℝ)/64) 1,scale_le 5 (by norm_num : (1:ℝ)/64 < 1/32)] with n h1 h2 h3
    push_cast; linarith
  have count := count_save hf hd M (fun n ↦ (K n)^2*4) (fun n ↦ capped_cap (G n) 4 (K n)) cap
  have prod : PowerSave (fun n ↦ (M n).count*(K n)^2) := by
    refine ⟨3/64,by norm_num,?_⟩; filter_upwards [count,hk2,eventually_gt_atTop 0] with n h1 h2 hn
    push_cast; calc _ ≤ (n:ℝ)^(2-(1:ℝ)/16) * (n:ℝ)^((1:ℝ)/64) := by gcongr
                    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num
  have sh : PowerSave fun n ↦ shadow (G n) ((n:ℝ)^l₁) := hS l₁ (by norm_num [l₁])
  exact (sh.add prod).mono (Eventually.of_forall fun n ↦ excess_bound (G n) _ _ (Nat.le_ceil _))

/-- Both forms of S3, retaining the same cutoff for the tail and the shadow. -/
theorem high_defects {G : Hosts} (hf : Avoids G) (hd : FineDeg G) (hs : Saved G) (hS : ShadowSave G) :
    PowerSave (fun n ↦ tail (G n) 4) ∧ ∃ l : ℝ, 0 < l ∧ PowerSave (fun n ↦ shadow (G n) ((n:ℝ)^l) +
      (excess (G n)).card*(cut l n)^2) := by
  obtain ⟨a,ha,he⟩ := excess_save hf hd hS
  let l := a/8; have hl : 0 < l := by dsimp [l]; positivity
  have prod (k : ℕ) (hk : k ≤ 2) : PowerSave fun n ↦ (excess (G n)).card*(cut l n)^k := by
    refine ⟨a/2,by positivity,?_⟩; filter_upwards [he,cut_cap hl,eventually_ge_atTop 1] with n h1 h2 hn
    have N1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have Np : 0 < (n:ℝ) := by linarith
    push_cast
    calc _ ≤ (n:ℝ)^(2-a)*((n:ℝ)^(2*l))^k := by gcongr
         _ = (n:ℝ)^(2-a+2*l*k) := by rw [← Real.rpow_mul_natCast Np.le,Real.rpow_add Np]
         _ ≤ _ := by
           apply Real.rpow_le_rpow_of_exponent_le N1; dsimp [l]
           have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast hk
           nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hk')]
  have p1 : PowerSave fun n ↦ (excess (G n)).card*cut l n := by simpa only [pow_one] using prod 1 (by decide)
  have mass : PowerSave fun n ↦ tail (G n) ((n:ℝ)^l) := hs l hl
  have sh : PowerSave fun n ↦ shadow (G n) ((n:ℝ)^l) := hS l hl
  exact ⟨(p1.add mass).mono (Eventually.of_forall fun n ↦ tail_bound (G n) _ _ (Nat.le_ceil _)),
    l,hl,sh.add (prod 2 (by decide))⟩

lemma three_save {G : Hosts} (hf : Avoids G) (hd : FineDeg G) : PowerSave fun n ↦ (capped (G n) 3 3).count := by
  refine ⟨1/16,by norm_num,count_save hf hd _ (fun _ ↦ 3^2*3) (fun n ↦ capped_cap _ 3 3) ?_⟩
  filter_upwards [pow_grows (by norm_num : 0 < (1:ℝ)/32) 28] with n hn; norm_num at *; exact hn

end
end E713.Table
