import Submission.EG.SpacingProb

/-! # Blocks in the finite grid and geometric sums -/
namespace EG184.Spacing
open Finset
open scoped Classical
noncomputable section

abbrev Slot (K : ℕ) := Fin (2^K)
def InBlock (b r z : ℕ) := b ≤ z ∧ z < b+r

lemma avg_block {M b r : ℕ} (h : b+r ≤ M) :
    avg (fun z : Fin M => flag (InBlock b r z)) = (r : ℝ)/M := by
  rw [avg, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun z => flag (InBlock b r z)), sum_flag]
  have he : (range M).filter (InBlock b r) = Ico b (b+r) := by
    ext z; simp only [mem_filter, mem_range, mem_Ico, InBlock]; omega
  rw [he, Nat.card_Ico, Nat.add_sub_cancel_left]

lemma avg_mod {M p : ℕ} (hM : 0 < M) (hp : p ∣ M) (f : ℕ → ℝ) :
    avg (fun z : Fin M => f (z.val % p)) = avg (fun i : Fin p => f i.val) := by
  have he := Nat.div_mul_cancel hp
  let e : Fin (M/p) × Fin p ≃ Fin M := finProdFinEquiv.trans (finCongr he)
  have hq : 0 < M/p := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at he; omega
  letI : NeZero (M/p) := ⟨by omega⟩
  have hh (z : Fin (M/p) × Fin p) : f z.2.val = f ((e z).val % p) := by
    change f z.2.val = f ((z.2.val + p*z.1.val) % p)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2.isLt]
  rw [← avg_equiv e _ _ hh, avg_pair]
  exact avg_const (I := Fin (M/p)) (avg (fun i : Fin p => f i.val))

lemma block_end {M p a : ℕ} (hp : 0 < p) (hd : p ∣ M) (ha : a < M) :
    a / p * p + p ≤ M := by
  have he := Nat.div_mul_cancel hd
  have hh : a / p < M / p := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have := Nat.mul_le_mul_right p hh
  rwa [Nat.succ_mul, he] at this

/-- For a tested radius `s`, use a straight test block of this length. -/
def width (s : ℕ) := s / 2 + 1

def wraps (p a r : ℕ) (back : Bool) : Prop :=
  if back then a % p + 1 < r else p < a % p + r

def normalBase (M a r : ℕ) (back : Bool) :=
  if back then a + 1 - r else min a (M-r)

def edgeBase (p a r : ℕ) (back : Bool) :=
  if back then a / p * p + p - r else a / p * p

lemma normal_fits {M a r : ℕ} (ha : a < M) (hr : r ≤ M) (back : Bool) :
    normalBase M a r back + r ≤ M := by cases back <;> simp [normalBase] <;> omega
lemma edge_fits {M a p r : ℕ} (ha : a < M) (hp : 0 < p) (hd : p ∣ M)
    (hr : r ≤ p) (back : Bool) : edgeBase p a r back + r ≤ M := by
  have := block_end hp hd ha; cases back <;> simp [edgeBase] <;> omega

private lemma mod_le_if {m p s : ℕ} (h : m ≤ s ∨ (p ≤ m ∧ m ≤ p + s)) : m % p ≤ s := by
  rcases h with h|⟨h₁,h₂⟩
  · exact (Nat.mod_le ..).trans h
  · rw [Nat.mod_eq_sub_mod h₁]; exact (Nat.mod_le ..).trans (by omega)

/-- At a wrapping cut we test a block at the other end of the local interval.
Otherwise the same straight block works at every height. -/
lemma testBlock_good {M a w p s : ℕ} (ha : a < M) (hd : p ∣ M) (hs : s < p)
    (back : Bool) (hw : InBlock (if wraps p a (width s) back then edgeBase p a (width s) back
      else normalBase M a (width s) back) (width s) w) :
    w/p = a/p ∧
      (if back then (a%p+p-w%p)%p else (w%p+p-a%p)%p) ≤ s := by
  have hp : 0 < p := by omega
  have he := block_end hp hd ha
  have ha' := Nat.div_add_mod' a p
  have ham := Nat.mod_lt a hp
  have hr : width s ≤ p := by unfold width; omega
  have hgap : 2 * width s ≤ s+2 := by unfold width; omega
  cases back <;> simp only [wraps, Bool.false_eq_true, ↓reduceIte, edgeBase, normalBase,
    Bool.true_eq_false, InBlock] at hw ⊢ <;>
    split at hw <;> rename_i hb <;>
    have hd' : w / p = a / p := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega) <;>
    have hm := Nat.div_add_mod' w p <;> rw [hd'] at hm <;>
    exact ⟨hd', mod_le_if (by omega)⟩

lemma avg_wraps {M p r : ℕ} (hM : 0 < M) (hp : 0 < p) (hd : p ∣ M) (hr : r ≤ p)
    (back : Bool) : avg (fun a : Fin M => flag (wraps p a.val r back)) ≤ (r : ℝ)/p := by
  let f (i : ℕ) := flag (if back then i+1 < r else p < i+r)
  change avg (fun a : Fin M => f (a.val%p)) ≤ _
  rw [avg_mod hM hd]
  cases back with
  | false =>
    apply (avg_mono (g := fun i : Fin p => flag (InBlock (p-r) r i.val)) _).trans
    · rw [avg_block (by omega)]
    · intro i; apply flag_mono; simp [InBlock]; omega
  | true =>
    apply (avg_mono (g := fun i : Fin p => flag (InBlock 0 r i.val)) _).trans
    · rw [avg_block (by omega)]
    · intro i; apply flag_mono; simp [InBlock]; omega

/-- The sum of the reciprocal dyadic sizes above the threshold, normalized at
that threshold, is at most two. -/
lemma dyadic_tail (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ l ∈ range K, if t ≤ (2:ℝ)^l then t / 2^l else 0) ≤ 2 := by
  induction K generalizing t with
  | zero => simp
  | succ K ih =>
    by_cases h : t ≤ 1
    · calc
        _ ≤ ∑ l ∈ range (K+1), (2:ℝ)⁻¹^l := by
          apply sum_le_sum; intro i hi; split
          · rw [inv_pow]; exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (one_div _)
          · positivity
        _ ≤ 2 := by have := geom_sum_mul ((2:ℝ)⁻¹) (K+1); nlinarith [inv_nonneg.mpr (by norm_num : (0:ℝ) ≤ 2), pow_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) (K+1)]
    · rw [sum_range_succ']; simp only [pow_zero, if_neg h, add_zero, pow_succ]
      convert ih (t/2) (by positivity) using 1
      apply sum_congr rfl; intro l _
      simp only [div_le_iff₀ (by norm_num : (0:ℝ)<2)]; split <;> first | rfl | ring

lemma dyadic_small (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ l ∈ range K, if (2:ℝ)^l ≤ t then (2:ℝ)^l else 0) ≤ 2*t := by
  induction K with
  | zero => simpa using ht
  | succ K ih =>
    by_cases h : (2:ℝ)^K ≤ t
    · calc
        _ ≤ ∑ l ∈ range (K+1), (2:ℝ)^l := by
          apply sum_le_sum; intro i _; split <;> first | rfl | positivity
        _ ≤ 2*t := by have := geom_sum_mul (2:ℝ) (K+1); rw [pow_succ] at this; linarith
    · simpa [sum_range_succ, h] using ih

/-- Discrete integration bound for the lower tail of the comparison count. -/
lemma power_sum_le (M h : ℕ) (hM : 0 < M) :
    (∑ s ∈ range M, (1 - ((s:ℝ)+1)/(4*M))^h) ≤ 4*M/(h+1 : ℝ) := by
  have slope (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
      ((n:ℝ)+1) * (b-a) * a^n ≤ b^(n+1)-a^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := mul_le_mul_of_nonneg_right ih ha
      have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab (n+1)) (sub_nonneg.mpr hab)
      push_cast; rw [pow_succ b (n+1), pow_succ a (n+1)]
      rw [pow_succ a n] at *; linarith
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  let f (s : ℕ) : ℝ := (1 - (s:ℝ)/(4*M))^(h+1)
  have H : ∀ s ∈ range M, ((h:ℝ)+1)/(4*M) * (1 - ((s:ℝ)+1)/(4*M))^h ≤ f s - f (s+1) := by
    intro s hs
    have hs' : (s:ℝ)+1 ≤ M := by exact_mod_cast mem_range.mp hs
    apply le_trans _ (slope (1-((s:ℝ)+1)/(4*M)) (1-(s:ℝ)/(4*M))
      (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)
      (by gcongr <;> linarith) h) |>.trans_eq
    · simp [f]
    · apply le_of_eq; ring
  have hh := sum_le_sum H
  rw [← mul_sum, sum_range_sub'] at hh
  have hf : 0 ≤ f M := by dsimp [f]; apply pow_nonneg; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have h0 : f 0 = 1 := by simp [f]
  rw [h0] at hh
  apply (le_div_iff₀ (by positivity)).mpr
  have hle : ((h:ℝ)+1)/(4*M) * (∑ s ∈ range M, (1-((s:ℝ)+1)/(4*M))^h) ≤ 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hle
  linarith

end
end EG184.Spacing
