import Submission.AvShape

/-!
# Mixing independent pairs of levels

The price factors over sites. At the distinguished site the two loads are
independent, and at every other site they use the minimum of the two levels.
-/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {k l w z : ℕ}

private lemma mix_factor (f : Fin k → Fin l → Fin l → ℝ) :
    (∑ r : Levels k l, ∑ s : Levels k l, ∏ i, f i (r i) (s i)) =
      ∏ i, ∑ a, ∑ b, f i a b := by
  rw [Fintype.prod_sum (fun i a => ∑ b, f i a b)]
  refine sum_congr rfl fun r _ => ?_
  exact (Fintype.prod_sum (fun i => f i (r i))).symm

theorem mix_common (w z k l : ℕ) :
    (∑ r : Levels k l, ∑ s : Levels k l, price r * price s * ∏ i, common w z r s i) =
      (quad w z l)^k := by
  simpa only [price, common, quad, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    using mix_factor (fun (_ : Fin k) (a b : Fin l) =>
      coin a * coin b * load w z (min a.val b.val))

private def siteWeight (w z : ℕ) (j i : Fin k) (a b : Fin l) : ℝ :=
  coin a * coin b * (if i = j then load w z a.val * load w z b.val
    else load w z (min a.val b.val))

private lemma siteWeight_prod (w z : ℕ) (r s : Levels k l) (j : Fin k) :
    price r * price s * extra w z r s j = ∏ i, siteWeight w z j i (r i) (s i) := by
  simp only [price, siteWeight, prod_mul_distrib]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ j), if_pos rfl, extra]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [if_neg (mem_erase.mp hi).1, common]

private lemma siteWeight_diag (w z l : ℕ) (j : Fin k) :
    (∑ a : Fin l, ∑ b : Fin l, siteWeight w z j j a b) = (lin w z l)^2 := by
  rw [lin, sq, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [siteWeight, if_pos rfl]
  ring

theorem mix_extra (w z l : ℕ) (j : Fin k) :
    (∑ r : Levels k l, ∑ s : Levels k l, price r * price s * extra w z r s j) =
      (lin w z l)^2 * (quad w z l)^(k-1) := by
  simp_rw [siteWeight_prod]
  rw [mix_factor (siteWeight w z j), ← mul_prod_erase _ _ (mem_univ j), siteWeight_diag]
  congr 1
  calc
    _ = ∏ _i ∈ univ.erase j, quad w z l :=
      prod_congr rfl fun i hi => by simp only [siteWeight, if_neg (mem_erase.mp hi).1, quad]
    _ = _ := by simp

private lemma siteWeight_nonneg (w z : ℕ) (j i : Fin k) (a b : Fin l) :
    0 ≤ siteWeight w z j i a b := by
  have h (n : ℕ) : 0 ≤ load w z n := prod_nonneg fun _ _ => by positivity
  unfold siteWeight
  refine mul_nonneg (by unfold coin; positivity) ?_
  split
  · exact mul_nonneg (h _) (h _)
  · exact h _

-- A bound for a single site carries over to the full product without division.
private lemma mix_coord (w z : ℕ) (j i : Fin k) (g : Fin l → Fin l → ℝ) {C : ℝ}
    (h : (∑ a, ∑ b, siteWeight w z j i a b * g a b) ≤
      C * ∑ a : Fin l, ∑ b : Fin l, siteWeight w z j i a b) :
    (∑ r : Levels k l, ∑ s : Levels k l, price r * price s * extra w z r s j * g (r i) (s i)) ≤
      C * ((lin w z l)^2 * (quad w z l)^(k-1)) := by
  let F (n : Fin k) (a b : Fin l) := siteWeight w z j n a b * (if n = i then g a b else 1)
  have hf (r s : Levels k l) :
      (∏ n, siteWeight w z j n (r n) (s n)) * g (r i) (s i) = ∏ n, F n (r n) (s n) := by
    simp only [F, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  have hrest : (∏ n ∈ univ.erase i, ∑ a, ∑ b, F n a b) =
      ∏ n ∈ univ.erase i, ∑ a : Fin l, ∑ b : Fin l, siteWeight w z j n a b :=
    prod_congr rfl fun n hn => by simp [F, (mem_erase.mp hn).1]
  rw [← mix_extra w z l j]
  simp_rw [siteWeight_prod, hf]
  rw [mix_factor F, mix_factor (siteWeight w z j), ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_univ i), hrest, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun n _ =>
    sum_nonneg fun a _ => sum_nonneg fun b _ => siteWeight_nonneg w z j n a b)
  simpa [F] using h

theorem mix_work (hw : 2 ≤ w) (hz : w ≤ z) (hl : 1 ≤ l) (hk : 2^l ≤ k) (j : Fin k) :
    (∑ r : Levels k l, ∑ s : Levels k l, price r * price s * extra w z r s j * work r s j) ≤
      1002 * k * l * ((lin w z l)^2 * (quad w z l)^(k-1)) := by
  let W (r s : Levels k l) := price r * price s * extra w z r s j
  let M := (lin w z l)^2 * (quad w z l)^(k-1)
  have hpow (a : Fin l) : (2:ℝ)^a.val ≤ k := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) a.isLt.le).trans hk
  have hj : (∑ r, ∑ s, W r s * ((2:ℝ)^(r j).val + (2:ℝ)^(s j).val)) ≤ 2 * k * M := by
    refine mix_coord w z j j (fun a b : Fin l => (2:ℝ)^a.val + (2:ℝ)^b.val) ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [mul_comm (2 * (k:ℝ)), two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hpow a) (hpow b)) (siteWeight_nonneg w z j j a b)
  obtain ⟨_, hq, _, hc⟩ := level_bounds hw hz hl
  have ho (i : Fin k) (hi : i ∈ univ.erase j) :
      (∑ r, ∑ s, W r s * (2:ℝ)^(min (r i).val (s i).val)) ≤ 1000 * l * M := by
    refine mix_coord w z j i (fun a b : Fin l => (2:ℝ)^(min a.val b.val)) ?_
    simp only [siteWeight, if_neg (mem_erase.mp hi).1]
    change cost w z l ≤ 1000 * l * quad w z l
    linarith only [hc, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have hM : 0 ≤ M := by
    have hquad : 0 ≤ quad w z l :=
      (div_nonneg (mul_nonneg (Sift.den_pos w).le (log_natCast_nonneg z)) (by norm_num)).trans hq
    unfold M
    positivity
  have hcard : ((univ.erase j).card : ℝ) ≤ k := by simp
  change (∑ r, ∑ s, W r s * work r s j) ≤ 1002 * k * l * M
  simp_rw [work, mul_add _ (_ + _) _, mul_sum, sum_add_distrib, sum_comm (t := univ.erase j)]
  refine (add_le_add hj (sum_le_card_nsmul _ _ _ ho)).trans ?_
  rw [nsmul_eq_mul]
  have hl' : (1:ℝ) ≤ l := Nat.one_le_cast.mpr hl
  linarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 1000 * (l:ℝ) * M by positivity),
    mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2 * (k:ℝ) * M by positivity)]

end Erdos5.Av
