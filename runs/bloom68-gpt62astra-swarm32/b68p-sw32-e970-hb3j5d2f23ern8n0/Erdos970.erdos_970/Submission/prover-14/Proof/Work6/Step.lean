import Submission.Proof.Work6.Block
import Submission.Proof.Work6.Bon
import Submission.Proof.Work6.Error

/-! # A weighted local sieve step with a sum of rowwise errors -/
namespace LocalBrun6
open Finset

private lemma abs_psum_approx (r : ℕ) (B : Finset ℕ) (g : ℕ → ℝ)
    (f E : Finset ℕ → ℝ) (c d : ℝ)
    (h : ∀ J ⊆ B, |f J - c * mass g J| ≤ d * mass g J + E J) :
    |psum r B f - c * psum r B (mass g)| ≤
      ∑ j ∈ range r, ∑ J ∈ B.powersetCard j, (d * mass g J + E J) := by
  unfold psum
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ ↦ ?_
  rw [mul_left_comm c, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun J hJ ↦ h J (mem_powersetCard.mp hJ).1

/-- Aggregate the main terms and relative errors using the block's generating polynomial;
keep the additive error of each row with coefficient one. -/
private lemma update_abs (g : ℕ → ℝ) (B : Finset ℕ) (r : ℕ)
    (f E : Finset ℕ → ℝ) (A c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hg : ∀ p ∈ B, 0 ≤ g p) (hB : (∑ p ∈ B, g p) ≤ 16)
    (hf : ∀ J ⊆ B, |f J - c * mass g J| ≤ d * mass g J + E J)
    (hA : |A - psum r B f| ≤ ∑ J ∈ B.powersetCard r, f J) :
    |A - c * volume g B| ≤ c * (2 * Real.exp 32 / 2^r) + d * Real.exp 16 +
      ∑ j ∈ range (r+1), ∑ J ∈ B.powersetCard j, E J := by
  let em (j : ℕ) := ∑ J ∈ B.powersetCard j, (d * mass g J + E J)
  have hprev := abs_psum_approx r B g f E c d hf
  change _ ≤ ∑ j ∈ range r, em j at hprev
  have ht : ∑ J ∈ B.powersetCard r, f J ≤ c * (Real.exp 32 / 2^r) + em r := calc
    _ ≤ ∑ J ∈ B.powersetCard r, (c * mass g J + (d * mass g J + E J)) :=
      sum_le_sum fun J hJ ↦ by linarith [(abs_le.mp (hf J (mem_powersetCard.mp hJ).1)).2]
    _ = c * (∑ J ∈ B.powersetCard r, mass g J) + em r := by simp [em, mul_sum, sum_add_distrib]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (powersetCard_mass_le g B r hg hB) hc) le_rfl
  have he := mul_le_mul_of_nonneg_left (abs_psum_sub_volume_le g B r hg hB) hc
  have herr : ∑ j ∈ range (r+1), em j ≤ d * Real.exp 16 +
        ∑ j ∈ range (r+1), ∑ J ∈ B.powersetCard j, E J := calc
    _ = d * (∑ j ∈ range (r+1), ∑ J ∈ B.powersetCard j, mass g J) +
          ∑ j ∈ range (r+1), ∑ J ∈ B.powersetCard j, E J := by
        simp [em, sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (sum_powersetCard_mass_le_exp_sixteen g B r hg hB) hd) le_rfl
  have htriangle := calc
    |A - c * volume g B| ≤ |A - psum r B f| + |psum r B f - c * psum r B (mass g)| +
        c * |psum r B (mass g) - volume g B| := by
      rw [show c * |psum r B (mass g) - volume g B| = |c * (psum r B (mass g) - volume g B)| by
        rw [abs_mul, abs_of_nonneg hc]]
      rw [show A - c * volume g B = (A - psum r B f) + (psum r B f - c * psum r B (mass g)) +
        c * (psum r B (mass g) - volume g B) by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ c * (Real.exp 32 / 2^r) + em r + (∑ j ∈ range r, em j) + c * (Real.exp 32 / 2^r) :=
      add_le_add (add_le_add (hA.trans ht) hprev) he
  rw [sum_range_succ (f := em)] at herr
  rw [show c * (2 * Real.exp 32 / 2^r) = 2 * (c * (Real.exp 32 / 2^r)) by ring]
  linarith

lemma eps_nonneg (j : ℕ) : 0 ≤ eps j := by dsimp [eps]; positivity

lemma eps_le_half (j : ℕ) : eps j ≤ 1 / 2 := by
  dsimp [eps]; rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  calc (2 : ℝ) = 2^1 := by norm_num
       _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

set_option exponentiation.threshold 1024 in
lemma eps_update (j : ℕ) :
    2 * Real.exp 32 / 2^(400*(j+3)) + eps (j+1) * Real.exp 16 ≤ eps j * Real.exp (-64) := by
  have he (n : ℕ) : Real.exp (n : ℝ) ≤ (3 : ℝ)^n := calc
    _ = (Real.exp 1)^n := by simpa only [mul_one] using Real.exp_nat_mul 1 n
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hnum : 2 * Real.exp 32 / 2^800 + Real.exp 16 / 2^400 ≤ Real.exp (-64) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have he32 : Real.exp 32 ≤ 3^32 := he 32
    have he16 : Real.exp 16 ≤ 3^16 := he 16
    have he64 : Real.exp 64 ≤ 3^64 := he 64
    have hco : 0 ≤ 2 * Real.exp 32 / 2^800 + Real.exp 16 / 2^400 := by positivity
    calc _ ≤ (2 * (3:ℝ)^32 / 2^800 + 3^16 / 2^400) * 3^64 := by gcongr
         _ ≤ _ := by norm_num
  calc
    _ = eps j * (2 * Real.exp 32 / 2^800 + Real.exp 16 / 2^400) := by
      simp only [eps, show 400*(j+3) = 400*(j+1)+800 by omega,
        show 400*(j+1+1) = 400*(j+1)+400 by omega, pow_add, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum (eps_nonneg _)

set_option exponentiation.threshold 2048 in
lemma approx_step {X : Type*} (T : Finset X) (w : X → ℝ) (H : X → Finset ℕ)
    {m : ℝ} (hm : 0 ≤ m) (hw : ∀ t ∈ T, 0 ≤ w t) (g e : ℕ → ℝ) (S : Finset ℕ)
    (hg : ∀ p ∈ S, 0 ≤ g p) (hg' : ∀ p ∈ S, g p ≤ 3/4) (he : ∀ d, 0 ≤ e d)
    (P B : Finset ℕ) (j D K : ℕ) (hPS : P ⊆ S) (hBS : B ⊆ S) (hPB : Disjoint P B)
    (hB : (∑ p ∈ B, g p) ≤ 16) (hK : ∀ p ∈ B, p ≤ K) (hK₁ : 1 ≤ K)
    (hold : Approx T w H m g e S P (j+1) D) :
    Approx T w H m g e S (P∪B) j (D*K^(400*(j+3))) := by
  classical
  intro U hU hUs
  let r := 400*(j+3)
  let f (J : Finset ℕ) := count T w H P (U ∪ J)
  let E (J : Finset ℕ) := errSum e P (U ∪ J) D
  let c := m * volume g P * mass g U
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hm (volume_nonneg g P fun p hp ↦ hg' p (hPS hp)))
    (mass_nonneg g U fun p hp ↦ hg p (hU hp))
  have hgB : ∀ p ∈ B, 0 ≤ g p := fun p hp ↦ hg p (hBS hp)
  have hsplit := disjoint_union_right.mp hUs
  have hf : ∀ J ⊆ B, |f J - c * mass g J| ≤ (c * eps (j+1)) * mass g J + E J := by
    intro J hJ
    have hud : Disjoint U J := disjoint_of_subset_right hJ hsplit.2
    have hJd : Disjoint J P := disjoint_of_subset_left hJ hPB.symm
    have hUJ : mass g (U ∪ J) = mass g U * mass g J := prod_union hud
    have hrow := hold (U∪J) (union_subset hU (hJ.trans hBS)) (disjoint_union_left.mpr ⟨hsplit.1, hJd⟩)
    rw [hUJ] at hrow
    dsimp only [f, c, E]
    convert! hrow using 1 <;> ring_nf
  have hA := bonCounts T w H hw P B U r
  have h := update_abs g B r f E (count T w H (P∪B) U) c (c * eps (j+1)) hc
    (mul_nonneg hc (eps_nonneg _)) hgB hB hf hA
  have ha : 2 * Real.exp 32 / (2 : ℝ)^r + eps (j+1) * Real.exp 16 ≤ eps j * volume g B :=
    (eps_update j).trans (mul_le_mul_of_nonneg_left
      (exp_neg_sixtyfour_le_volume g B hgB (fun p hp ↦ hg' p (hBS hp)) hB) (eps_nonneg _))
  have herr := errSum_step e he P B U r D K hPB hK hK₁
  have hv : m * volume g (P∪B) * mass g U = c * volume g B := by
    simp only [c, volume, prod_union hPB]; ring
  rw [hv]
  calc
    _ ≤ _ := h
    _ = c * (2 * Real.exp 32 / 2^r + eps (j+1) * Real.exp 16) +
        ∑ k ∈ range (r+1), ∑ J ∈ B.powersetCard k, E J := by simp only [mul_add, mul_assoc]
    _ ≤ c * (eps j * volume g B) + errSum e (P∪B) U (D*K^r) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hc) herr
    _ = _ := by rw [mul_comm (eps j) (volume g B), ← mul_assoc c (volume g B) (eps j)]

end LocalBrun6
