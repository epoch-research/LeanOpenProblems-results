import FormalConjecturesUtil
import Submission.Proof.TinyDepth19

/-! Truncated medium-shelf no-hit polynomials. Budget and depth are charged only on
inclusions. In a bad budget, returning [0,1] gives a literal sandwich even before averaging. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.CostPoly15
open Finset

noncomputable section
/-- `up=true` denotes upper, `up=false` lower. The factors in `range n` are appended
in nondecreasing cost order (validity itself does not require that order). -/
def eval (r x : ℕ → ℝ) : ℕ → ℕ → ℝ → Bool → ℝ
| 0, _, _, _ => 1
| n+1, k, t, up => if k=0 ∨ t < r n then if up then 1 else 0
    else eval r x n k t up - x n * eval r x n (k-1) (t-r n) (!up)

/-- The independent model value and the value on every actual Boolean row satisfy the same sandwich. -/
theorem sandwich (r x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (n k : ℕ) (t : ℝ) :
    eval r x n k t false ≤ ∏ i ∈ range n, (1-x i) ∧
    (∏ i ∈ range n, (1-x i)) ≤ eval r x n k t true := by
  induction n generalizing k t with
  | zero => simp [eval]
  | succ n ih =>
    rw [prod_range_succ]
    by_cases H : k=0 ∨ t<r n
    · simp only [eval,H,ite_true, Bool.false_eq_true, ite_false]
      constructor
      · exact mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hx n).2)
      · grw [prod_le_one (fun i (_hi : i ∈ range n) => sub_nonneg.mpr (hx i).2) (fun i _ => sub_le_self _ (hx i).1),sub_le_self 1 (hx n).1]
        all_goals norm_num <;> exact (hx n).2
    · simp only [eval,H,ite_false,Bool.not_true,Bool.not_false]
      obtain ⟨l,u⟩ := ih k t
      obtain ⟨l',u'⟩ := ih (k-1) (t-r n)
      constructor <;> linarith [mul_le_mul_of_nonneg_left l' (hx n).1, mul_le_mul_of_nonneg_left u' (hx n).1]

/-- Boolean-monomial coefficient, with no dependence on the hit probabilities. -/
def coef (r : ℕ → ℝ) : ℕ → ℕ → ℝ → Bool → Finset ℕ → ℤ
| 0, _, _, _, S => if S=∅ then 1 else 0
| n+1, k, t, up, S => if k=0 ∨ t < r n then if S=∅ ∧ up=true then 1 else 0
    else if n∈S then -coef r n (k-1) (t-r n) (!up) (S.erase n) else coef r n k t up S

theorem valid_coef (r : ℕ → ℝ) (n k : ℕ) (t : ℝ) (ht : 0≤t) (up : Bool) {S : Finset ℕ}
    (hc : coef r n k t up S ≠ 0) : S ⊆ range n ∧ S.card ≤ k ∧ ∑ i ∈ S, r i ≤ t ∧ |coef r n k t up S| ≤ 1 := by
  induction n generalizing k t up S with
  | zero =>
    by_cases hs : S=∅
    · subst S; simp [coef,ht]
    · simp [coef,hs] at hc
  | succ n ih =>
    by_cases h : k=0 ∨ t<r n
    · simp only [coef,h,ite_true] at hc ⊢
      split at hc
      next hw => obtain ⟨rfl,rfl⟩ := hw; simp [ht]
      next => contradiction
    · simp only [coef,h,ite_false] at hc ⊢
      by_cases hn : n ∈ S
      · simp only [hn,ite_true,neg_ne_zero,abs_neg] at hc ⊢
        have ht' : r n ≤ t := le_of_not_gt (fun e => h (Or.inr e))
        obtain ⟨hS,hk,hs,ha⟩ := ih (k-1) (t-r n) (sub_nonneg.mpr ht') (!up) hc
        refine ⟨?_,?_,?_,ha⟩
        · intro i hi
          by_cases hh : i=n
          · simp [hh]
          · exact (range_subset_range.mpr (Nat.le_succ n)) (hS (mem_erase.mpr ⟨hh,hi⟩))
        · rw [card_erase_of_mem hn] at hk
          have : 0<k := Nat.pos_of_ne_zero (fun e => h (Or.inl e))
          omega
        · linarith [sum_erase_add S r hn]
      · simp only [hn,ite_false] at hc ⊢
        obtain ⟨hS,hk,hs,ha⟩ := ih k t ht up hc
        exact ⟨hS.trans (range_subset_range.mpr (Nat.le_succ n)),hk,hs,ha⟩

/-- Exact expansion. In particular linearized estimates require only the tested
additive-cost moments of degree at most `k`. -/
theorem expansion (r x : ℕ → ℝ) (n k : ℕ) (t : ℝ) (up : Bool) :
    eval r x n k t up = ∑ S ∈ (range n).powerset, (coef r n k t up S : ℝ) * ∏ i ∈ S, x i := by
  induction n generalizing k t up with
  | zero => simp [eval,coef]
  | succ n ih =>
    by_cases h : k=0 ∨ t<r n
    · cases up <;> simp [eval,coef,h]
    · rw [eval,if_neg h,range_add_one,sum_powerset_insert (notMem_range_self)]
      rw [ih k t up,ih (k-1) (t-r n) (!up),mul_sum, ← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro S hS
      have hn : n∉S := fun e => notMem_range_self (mem_powerset.mp hS e)
      simp [coef,h,hn, prod_insert]; ring

/-- Numerical width recurrence, including exact update when the new label fits.
The `k-1` term is the final-depth truncation. -/
def width (r x : ℕ → ℝ) (n k : ℕ) (t : ℝ) := eval r x n k t true - eval r x n k t false

theorem width_unknown (r x : ℕ → ℝ) (n k : ℕ) (t : ℝ) (h : k=0 ∨ t<r n) :
    width r x (n+1) k t = 1 := by simp [width,eval,h]

theorem width_known (r x : ℕ → ℝ) (n k : ℕ) (t : ℝ) (h : ¬ (k=0 ∨ t<r n)) :
    width r x (n+1) k t = width r x n k t + x n * width r x n (k-1) (t-r n) := by
  simp [width,eval,h]; ring

/-- Once the remaining depth covers every label, truncation has no effect. -/
theorem eval_depth (r x : ℕ → ℝ) (n k : ℕ) (hk : n ≤ k) (t : ℝ) (up : Bool) :
    eval r x n k t up = eval r x n n t up := by
  induction n generalizing k t up with
  | zero => rfl
  | succ n ih =>
    have hk0 : k≠0 := by omega
    simp only [eval, hk0, Nat.succ_ne_zero, false_or]
    split
    next => rfl
    next =>
      rw [ih k (by omega),ih (n+1) (by omega),ih (k-1) (by omega)]
      rfl

/-- Width in integer budget units (later rescaled by the bin mesh). -/
def W (r : ℕ → ℕ) (g : ℕ → ℝ) (n t : ℕ) :=
  width (fun i ↦ (r i : ℝ)) g n n (t:ℝ)

theorem W_step (r : ℕ → ℕ) (g : ℕ → ℝ) (n t : ℕ) :
    W r g (n+1) t = if t<r n then 1 else W r g n t + g n * W r g n (t-r n) := by
  unfold W
  split_ifs with ht
  · apply width_unknown; exact Or.inr (by exact_mod_cast ht)
  · have h : ¬ (n+1=0 ∨ (t:ℝ)<(r n:ℝ)) := by exact_mod_cast (show ¬ (n+1=0 ∨ t<r n) by omega)
    rw [width_known (fun i ↦ (r i:ℝ)) g n (n+1) (t:ℝ) h, Nat.cast_sub (by omega : r n ≤ t)]
    simp only [Nat.add_sub_cancel, width]
    rw [eval_depth _ _ n (n+1) (by omega),eval_depth _ _ n (n+1) (by omega)]

/-- An exact identity for ANY finite budget test K, including 1, t and exp(2t).
All quantities are finite sums. Below the preceding shelf edge the reset price is zero. -/
theorem atomic_increment (r : ℕ → ℕ) (g K : ℕ → ℝ) (n B : ℕ) (hB : r n≤B) :
    ∑ t ∈ range B, K t * W r g (n+1) t =
    (∑ t ∈ range B, K t * W r g n t) +
    (∑ t ∈ range (r n), K t * (1-W r g n t)) +
    g n * ∑ u ∈ range (B-r n), K (r n+u) * W r g n u := by
  have hsum (F : ℕ → ℝ) : ∑ t ∈ range B, F t =
      (∑ t ∈ range (r n), F t) + ∑ u ∈ range (B-r n), F (r n+u) := by
    calc
      _ = ∑ t ∈ range (r n+(B-r n)), F t := by rw [Nat.add_sub_of_le hB]
      _ = _ := sum_range_add F (r n) (B-r n)
  rw [hsum (fun t ↦ K t * W r g (n+1) t),hsum (fun t ↦ K t * W r g n t)]
  have hs : (∑ t ∈ range (r n), K t * W r g (n+1) t) = ∑ t ∈ range (r n), K t := by
    apply sum_congr rfl; intro t ht; simp [W_step,mem_range.mp ht]
  rw [hs]
  have hl : (∑ u ∈ range (B-r n), K (r n+u) * W r g (n+1) (r n+u)) =
      (∑ u ∈ range (B-r n), K (r n+u) * W r g n (r n+u)) +
      g n * ∑ u ∈ range (B-r n), K (r n+u) * W r g n u := by
    rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro u hu
    rw [W_step,if_neg (by omega : ¬ r n+u < r n), Nat.add_sub_cancel_left]; ring
  have he : (∑ t ∈ range (r n), K t * (1-W r g n t)) = (∑ t ∈ range (r n), K t) - ∑ t ∈ range (r n), K t * W r g n t := by
    simp [mul_sub,sum_sub_distrib]
  rw [hl,he]; ring

/-- Core Chernoff test range: on the reset strip, all earlier r_i+r_{i-1} > t have
UNKNOWN child and therefore price at least g_i. Nonnegativity requires only a true probability model. -/
theorem W_lower (r : ℕ → ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (n t : ℕ) (ht : ∀ i < n, r i ≤ t) :
    ∑ i ∈ (range n).filter (fun i ↦ 0 < i ∧ t < r i+r (i-1)), g i ≤ W r g n t := by
  induction n with
  | zero => simp [W,width,eval]
  | succ n ih =>
    have hle := ht n (Nat.lt_succ_self n)
    rw [W_step,if_neg (by omega : ¬ t<r n),range_add_one,filter_insert]
    have hi := ih (fun i h ↦ ht i (by omega))
    split_ifs with h
    · rw [sum_insert (fun e => notMem_range_self (mem_filter.mp e).1)]
      obtain ⟨hn,hlt⟩ := h
      have hu : W r g n (t-r n) = 1 := by
        cases n with
        | zero => omega
        | succ n =>
          simp only [Nat.add_sub_cancel] at hlt
          rw [W_step,if_pos (by omega : t-r (n+1)<r n)]
      rw [hu,mul_one]; linarith
    · have hW : 0 ≤ W r g n (t-r n) := by
        unfold W width
        have ⟨hl,hu⟩ := sandwich (fun i ↦ (r i:ℝ)) g hg n n ((t-r n:ℕ):ℝ)
        linarith
      linarith [mul_nonneg (hg n).1 hW]

#print axioms valid_coef
#print axioms sandwich
#print axioms expansion
#print axioms atomic_increment
#print axioms W_lower
end
end Erdos970.CostPoly15
