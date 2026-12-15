import Submission.LFCore

/-!
# Mean square of a Dirichlet polynomial

We dominate the requested frequency interval by differences of pairs of indices in
`[0,3L)` for `L = ⌈M⌉₊`. This gives a squared geometric sum for the Gram matrix.
Separation on the logarithmic circle bounds the off-diagonal terms by a multiple
of `L² / (m - n)²`. The resulting estimate is uniform in the subset of integers.
-/

noncomputable section
namespace ET
open Finset Real
open scoped ComplexConjugate
namespace LF

/-- Schur's bound for a Gram matrix with bounded absolute row sums. -/
lemma gram_bound {ι κ : Type*} (r : Finset ι) (s : Finset κ) (A : ι → κ → ℂ)
    (f : κ → ℂ) (W : ℝ) (h : ∀ m ∈ s, (∑ n ∈ s, ‖gram r A m n‖) ≤ W) :
    (∑ i ∈ r, ‖∑ n ∈ s, f n * A i n‖^2) ≤ W * ∑ n ∈ s, ‖f n‖^2 := by
  let v := fun m n ↦ ‖f m‖^2 * ‖gram r A m n‖ / 2
  have hv : (∑ m ∈ s, ∑ n ∈ s, v m n) ≤ (W * ∑ n ∈ s, ‖f n‖^2) / 2 := by
    rw [mul_sum, sum_div]
    refine sum_le_sum fun m hm ↦ ?_
    dsimp only [v]
    rw [← sum_div, ← mul_sum, mul_comm W]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h m hm) (by positivity))
      (by norm_num)
  have hv' : (∑ m ∈ s, ∑ n ∈ s, v n m) ≤ (W * ∑ n ∈ s, ‖f n‖^2) / 2 := by
    rw [sum_comm]; exact hv
  calc
    _ = ‖∑ m ∈ s, ∑ n ∈ s, f m * conj (f n) * gram r A m n‖ := by
      rw [← gram_expand, Complex.norm_of_nonneg (by positivity)]
    _ ≤ ∑ m ∈ s, ∑ n ∈ s, (v m n + v n m) := by
      refine norm_sum_le_of_le _ fun m _ ↦ norm_sum_le_of_le _ fun n _ ↦ ?_
      dsimp only [v]
      rw [norm_mul, norm_mul, Complex.norm_conj, gram_norm_symm r A n m]
      linarith only [mul_nonneg (sq_nonneg (‖f m‖ - ‖f n‖)) (norm_nonneg (gram r A m n))]
    _ ≤ _ := by simp only [sum_add_distrib]; linarith only [hv, hv']

private def pairs (L : ℕ) := range (3*L) ×ˢ range (3*L)

private def diffChar (x : ℕ × ℕ) (n : ℕ) := chi ((x.1:ℤ) - x.2) n

private lemma diff_gram (L m n : ℕ) :
    ‖gram (pairs L) diffChar m n‖ = ‖geom (3*L) (pt m / pt n)‖^2 := by
  have hz : ‖pt m / pt n‖ = 1 := by simp
  have h : gram (pairs L) diffChar m n = ((‖geom (3*L) (pt m / pt n)‖^2 : ℝ) : ℂ) := by
    rw [gram, pairs, sum_product, geom_sq _ hz]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    dsimp only [diffChar]
    rw [← Complex.inv_eq_conj (norm_chi _ n), ← div_eq_mul_inv, chi_pt, chi_pt, div_zpow]
  rw [h, Complex.norm_of_nonneg (by positivity)]

private def invSq (k : ℤ) : ℝ := 1/(k:ℝ)^2

private def rowConst : ℝ := 32^2 * (∑' k : ℤ, invSq k) + 9

private lemma rowConst_pos : 0 < rowConst := by
  have h : 0 ≤ ∑' k : ℤ, invSq k := tsum_nonneg fun _ ↦ by unfold invSq; positivity
  unfold rowConst
  positivity

private lemma invSq_sum (s : Finset ℕ) (m : ℕ) :
    (∑ n ∈ s, invSq ((m:ℤ) - n)) ≤ ∑' k : ℤ, invSq k := by
  have hi : Set.InjOn (fun n : ℕ ↦ (m:ℤ) - n) s := by
    intro a _ b _ hab
    dsimp only at hab
    omega
  rw [← sum_image (f := invSq) hi]
  have h : Summable invSq := Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)
  exact h.sum_le_tsum _ fun k _ ↦ by unfold invSq; positivity

private lemma off_diag {M : ℝ} {L : ℕ} (hM : 0 < M) (hL : M ≤ L)
    {m n : ℕ} (hm : M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 8*M) (hn : M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*M)
    (hne : m ≠ n) :
    ‖gram (pairs L) diffChar m n‖ ≤ (32*(L:ℝ))^2 * invSq ((m:ℤ) - n) := by
  have hpt : pt n ≠ 0 := norm_pos_iff.mp (by simp)
  have hz : ‖pt m / pt n‖ = 1 := by simp
  have hg := geom_decay (3*L) hz
  rw [div_sub_one hpt, norm_div, norm_pt, div_one] at hg
  have hd : 0 < |(m:ℝ) - n| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  rw [diff_gram, invSq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  calc
    _ ≤ (32*(L:ℝ) / |(m:ℝ) - n|)^2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' hd).mpr ?_) _
      calc
        _ ≤ 16*M * ‖pt m - pt n‖ * ‖geom (3*L) (pt m / pt n)‖ :=
          mul_le_mul_of_nonneg_right (sep hM hm hn) (norm_nonneg _)
        _ ≤ 16*M * 2 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg (by positivity)
        _ ≤ 32*L := by linarith
    _ = _ := by rw [div_pow, sq_abs]; ring

private lemma row_bound {M : ℝ} {L : ℕ} (hM : 0 < M) (hL : M ≤ L)
    {s : Finset ℕ} (hs : ∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*M) (m : ℕ) (hm : m ∈ s) :
    (∑ n ∈ s, ‖gram (pairs L) diffChar m n‖) ≤ rowConst * (L:ℝ)^2 := by
  rw [← sum_erase_add s _ hm]
  calc
    _ ≤ (∑ n ∈ s.erase m, (32*(L:ℝ))^2 * invSq ((m:ℤ) - n)) + (3*(L:ℝ))^2 := by
      refine add_le_add (sum_le_sum fun n hn ↦ ?_) ?_
      · obtain ⟨hne, hn'⟩ := mem_erase.mp hn
        exact off_diag hM hL (hs m hm) (hs n hn') hne.symm
      · rw [diff_gram]
        have h := geom_bound (3*L) (show ‖pt m / pt m‖ = 1 by simp)
        push_cast at h
        exact pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ (32*(L:ℝ))^2 * (∑' k : ℤ, invSq k) + (3*(L:ℝ))^2 := by
      rw [← mul_sum]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (invSq_sum _ _) (by positivity)) _
    _ = _ := by unfold rowConst; ring

/-- Each desired frequency occurs at least `L` times as a difference. -/
private lemma pad {T : ℝ} {L : ℕ} (h : T ≤ L) (F : ℤ → ℝ) (hF : ∀ t, 0 ≤ F t) :
    (L:ℝ) * (∑ t ∈ freqs T, F t) ≤ ∑ x ∈ pairs L, F ((x.1:ℤ) - x.2) := by
  let R := range L ×ˢ freqs T
  let u : ℕ × ℤ → ℕ × ℕ := fun p ↦ ((p.2 + p.1 + L).toNat, p.1 + L)
  have bounds (x : ℕ × ℤ) (hx : x ∈ R) : -(L:ℤ) ≤ x.2 ∧ x.2 ≤ L := by
    exact_mod_cast abs_le.mp ((mem_freqs.mp (mem_product.mp hx).2).trans h)
  have hu (x) (hx : x ∈ R) : u x ∈ pairs L := by
    have hj := mem_range.mp (mem_product.mp hx).1
    have ht := bounds _ hx
    simp only [u, pairs, mem_product, mem_range]
    omega
  have hi : Set.InjOn u R := by
    intro x hx y hy hxy
    have hx' := bounds _ hx
    have hy' := bounds _ hy
    simp only [u, Prod.mk.injEq] at hxy
    apply Prod.ext <;> omega
  calc
    _ = ∑ x ∈ R, F x.2 := by simp [R, sum_product]
    _ = ∑ x ∈ R, F (((u x).1:ℤ) - (u x).2) := by
      refine sum_congr rfl fun x hx ↦ congrArg F ?_
      have ht := bounds _ hx
      dsimp only [u]
      omega
    _ ≤ _ := sum_inj_le (F := fun q : ℕ × ℕ ↦ F ((q.1:ℤ) - q.2)) (fun _ ↦ hF _) u hu hi

end LF

open LF in
/-- Mean-square estimate for subsets of a fixed multiplicative interval. -/
theorem dp_mean : ∃ C : ℝ, 0 < C ∧ ∀ {M T : ℝ}, 1 ≤ M → 0 ≤ T → T ≤ M →
    ∀ (s : Finset ℕ), (∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*M) → ∀ (f : ℕ → ℂ),
      (∑ t ∈ freqs T, ‖dp s f t‖^2) ≤ C * M * ∑ n ∈ s, ‖f n‖^2 := by
  have hC := rowConst_pos
  refine ⟨2 * rowConst, by positivity, ?_⟩
  intro M T hM _ hT s hs f
  let L := ⌈M⌉₊
  have hM₀ : 0 < M := by linarith
  have hL : M ≤ (L:ℝ) := Nat.le_ceil _
  have hL₀ := hM₀.trans_le hL
  have hL' : (L:ℝ) ≤ 2 * M := by dsimp [L]; linarith [Nat.ceil_lt_add_one hM₀.le]
  refine le_of_mul_le_mul_left ?_ hL₀
  calc
    _ ≤ ∑ x ∈ pairs L, ‖dp s f ((x.1:ℤ) - x.2)‖^2 :=
      pad (hT.trans hL) (fun t ↦ ‖dp s f t‖^2) (fun _ ↦ sq_nonneg _)
    _ ≤ rowConst * (L:ℝ)^2 * ∑ n ∈ s, ‖f n‖^2 :=
      gram_bound (pairs L) s diffChar f _ (row_bound hM₀ hL hs)
    _ = (L:ℝ) * (rowConst * L * ∑ n ∈ s, ‖f n‖^2) := by ring
    _ ≤ _ := by
      have hc : rowConst * (L:ℝ) ≤ 2 * rowConst * M := by
        linarith only [mul_le_mul_of_nonneg_left hL' hC.le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) hL₀.le

end ET
