import Submission.Stock
/-! Type I notation and truncating the sieve. -/
noncomputable section
namespace E821.Frame
open Finset Real
open scoped Classical
variable (a : Frame)

def lightSum (D : Finset ℕ) (F : ℕ → ℕ → ℝ) (u v : ℕ) :=
  ∑ n ∈ Ico u v, a.mask n * a.light F n * a.delta D n

def lightApprox (D : Finset ℕ) (F : ℕ → ℕ → ℝ) (u v : ℕ) :=
  ∑ n ∈ Ico u v, a.mask' n * a.light F n * a.delta' D n

def separate (F : ℕ → ℕ → ℝ) (d e : ℕ) := if (d*e).Coprime (primorial a.Y) then F d e else 0

lemma separate_light (F : ℕ → ℕ → ℝ) (hF : a.Light F) : a.Light (a.separate F) := by
  intro d hd e he; rw [separate]; split
  · exact hF d hd e he
  simp

lemma light_separate (D : Finset ℕ) (F : ℕ → ℕ → ℝ) (u v : ℕ) :
    a.lightSum D F u v = a.lightSum D (a.separate F) u v := by
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : rough a.Y n
  · have hs : a.light F n = a.light (a.separate F) n := by
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases h : d*e ∣ n
      · have hc : (d*e).Coprime (primorial a.Y) := by
          refine Nat.coprime_of_dvd fun p hp hd hY => ?_
          exact hn.2 _ hp (hp.dvd_primorial_iff.mp hY) (hd.trans h)
        rw [separate,if_pos hc]
      simp [h]
    rw [hs]
  simp only [mask,if_neg hn,zero_mul]

lemma key_pos {p : ℕ × ℕ × ℕ} (hp : p ∈ a.index) : 0 < key p := by
  simp only [index,mem_product,sieve,mem_filter,mem_Icc] at hp
  exact Nat.mul_pos (Nat.mul_pos hp.1.1 hp.2.1.1) hp.2.2.1.1

lemma sign_bound (F : ℕ → ℕ → ℝ) (hF : a.Light F) {p : ℕ × ℕ × ℕ} (hp : p ∈ a.index) :
    |sign F p| ≤ (a.K:ℝ)^2 := by
  rw [sign,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (mu_le _)).trans
    (hF _ (mem_product.mp hp).1 _ (mem_product.mp (mem_product.mp hp).2).1)

lemma card_index : a.index.card ≤ a.U^3 := by
  have hs : a.sieve.card ≤ a.U := (card_le_card (show a.sieve ⊆ Icc 1 a.U from
    fun s h => Icc_subset_Icc_right a.tU (mem_filter.mp h).1)).trans_eq (by simp)
  rw [index,card_product,card_product,Nat.card_Icc,Nat.add_sub_cancel,pow_succ',sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)

lemma lightApprox_eq (D : Finset ℕ) (F : ℕ → ℕ → ℝ) (u v : ℕ) :
    a.lightApprox D (a.separate F) u v =
      ∑ b ∈ a.pack D, ∑ p ∈ a.index,
        a.charge b * sign (a.separate F) p * ∑ n ∈ Ico u v, term (key p) (a.code b) n := by
  have he (n : ℕ) : a.mask' n * a.light (a.separate F) n =
      ∑ p ∈ a.index, if key p ∣ n then sign (a.separate F) p else 0 := by
    rw [mask',light,mul_sum,index,sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum,sum_product]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun s hs => ?_
    by_cases h : (d*e).Coprime (primorial a.Y)
    · have hc := h.of_dvd_right (mem_filter.mp hs).2
      have h1 : d*e*s ∣ n ↔ d*e ∣ n ∧ s ∣ n :=
        ⟨fun hh => ⟨(dvd_mul_right ..).trans hh,(dvd_mul_left ..).trans hh⟩,
         fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
      by_cases hs' : s ∣ n <;> simp [key,sign,h1,hs',ite_mul,mul_ite,mul_comm (mu s)]
    simp [separate,h,sign]
  simp only [lightApprox,he,delta',blank,unroll,← sum_sub_distrib,mul_sum,sum_mul,
    sum_comm (s:=Ico u v)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun p _ => sum_congr rfl fun n _ => ?_
  unfold term
  split_ifs <;> ring
end E821.Frame
