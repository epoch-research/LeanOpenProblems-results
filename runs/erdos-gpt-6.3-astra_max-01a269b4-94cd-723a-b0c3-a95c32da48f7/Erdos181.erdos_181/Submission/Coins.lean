import Submission.Tail

/-!
# Occupancy estimates for independent random subsets
-/

noncomputable section
namespace Erdos181.Law
open Finset Real
variable {X : Type} {p : ℝ} {k : ℕ}

def coin (h : 0 ≤ p) (h' : p ≤ 1) : Law Bool where
  mass b := if b then p else 1 - p
  nonneg b := by cases b; exact sub_nonneg.mpr h'; exact h
  total := by rw [Fintype.sum_bool]; simp

/-- Points retained by the random flags. -/
def kept (s : Finset X) (w : X → Bool) := s.filter (fun x ↦ w x = true)

@[simp] lemma mem_kept {s : Finset X} {w : X → Bool} {x : X} :
    x ∈ kept s w ↔ x ∈ s ∧ w x = true := mem_filter

lemma kept_congr (s : Finset X) (w w' : X → Bool) (h : ∀ x ∈ s, w x = w' x) :
    kept s w = kept s w' := filter_congr fun i hi ↦ by rw [h i hi]

variable [Fintype X] [DecidableEq X] (h : 0 ≤ p) (h' : p ≤ 1)

lemma E_geometric (s : Finset X) (t : ℝ) :
    (pi fun _ ↦ coin h h').E (fun w ↦ t^#(kept s w)) = (1 + (t-1)*p)^#s := by
  let f (x : X) (b : Bool) := if x ∈ s then (if b then t else (1:ℝ)) else 1
  have h₁ (w : X → Bool) : ∏ i, f i (w i) = t^#(kept s w) := by
    simp only [f, prod_ite_mem, univ_inter, ← prod_filter, prod_const, kept]
  have h₂ (i : X) : (coin h h').E (f i) = if i ∈ s then (1 + (t-1)*p) else 1 := by
    by_cases hi : i ∈ s <;> simp [E, f, hi, coin]; ring
  simpa only [h₁,h₂,prod_ite_mem,univ_inter,prod_const] using E_prod (fun _ ↦ coin h h') f

lemma few_kept (s : Finset X) (hs : 8 * k ≤ #s * p) :
    (pi fun _ ↦ coin h h').P (fun w ↦ #(kept s w) < k) ≤ 1/2^k := by
  let μ := pi fun _ : X ↦ coin h h'
  have hm : ((1:ℝ)/2)^k * μ.P (fun w ↦ #(kept s w) < k) ≤
      μ.E (fun w ↦ ((1:ℝ)/2)^#(kept s w)) := by
    rw [P, ← E_mul']
    apply E_le
    intro w
    by_cases hw : #(kept s w) < k
    · rw [ind_of_true hw, mul_one]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw.le
    · rw [ind_of_false hw, mul_zero]; positivity
  unfold μ at hm
  rw [E_geometric] at hm
  have hx : 0 ≤ 1+((1:ℝ)/2-1)*p := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((1:ℝ)/2)^k)
  refine hm.trans ?_
  calc
    _ ≤ exp ((#s:ℝ)*(((1:ℝ)/2-1)*p)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ hx (by rw [add_comm]; exact add_one_le_exp _) _
    _ ≤ exp (k*((-(Real.log 2))-Real.log 2)) := exp_le_exp.mpr (by nlinarith [log_two_lt_d9])
    _ = _ := by rw [exp_nat_mul,exp_sub,exp_neg,exp_log (by norm_num),div_eq_mul_inv,
      mul_pow,one_div,one_div,inv_pow]

lemma many_kept (s : Finset X) (hs : #s * p ≤ 16 * k) :
    (pi fun _ ↦ coin h h').P (fun w ↦ 96*k ≤ #(kept s w)) ≤ 1/2^k := by
  let μ := pi fun _ : X ↦ coin h h'
  have hm : (2:ℝ)^(96*k) * μ.P (fun w ↦ 96*k ≤ #(kept s w)) ≤
      μ.E (fun w ↦ (2:ℝ)^#(kept s w)) := by
    rw [P,← E_mul']
    apply E_le
    intro w
    by_cases hw : 96*k ≤ #(kept s w)
    · rw [ind_of_true hw, mul_one]; exact pow_le_pow_right₀ (by norm_num) hw
    · rw [ind_of_false hw,mul_zero]; positivity
  unfold μ at hm
  rw [E_geometric] at hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(96*k))
  refine hm.trans ?_
  calc
    _ ≤ exp ((#s:ℝ)*((2-1)*p)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by rw [add_comm]; exact add_one_le_exp _) _
    _ ≤ exp (↑(96*k:ℕ)*Real.log 2 - k*Real.log 2) := exp_le_exp.mpr (by
      push_cast; nlinarith [log_two_gt_d9])
    _ = _ := by rw [exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num)]; ring

lemma kept_upper (s : Finset X) (k : ℕ) :
    (pi fun _ ↦ coin h h').P (fun w ↦ k ≤ #(kept s w)) ≤ (#s * p)^k := by
  let μ := pi fun _ : X ↦ coin h h'
  let f (S : Finset X) (w : X → Bool) := ∀ i ∈ S, w i = true
  have hf S (hS : S ∈ powersetCard k s) : μ.P (f S) = p^k := by
    unfold μ f
    rw [P_all _ _ (fun _ x ↦ x = true)]
    simp [P_eq, coin, (mem_powersetCard.mp hS).2]
  calc
    _ ≤ μ.P (fun w ↦ ∃ S ∈ powersetCard k s, f S w) := by
      apply P_mono
      intro w hw
      obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hw
      exact ⟨S,mem_powersetCard.mpr ⟨hS.trans (filter_subset _ _),hs⟩,
        fun i hi ↦ (mem_kept.mp (hS hi)).2⟩
    _ ≤ _ := P_exists μ _ f
    _ ≤ _ := by
      rw [sum_congr rfl hf, sum_const, nsmul_eq_mul, card_powersetCard,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)

end Erdos181.Law
