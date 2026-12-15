import Submission.Survey
import Submission.Grid
/-! Sizes and harmonic masses in the type I expansion. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable {a : Frame} {D : Finset ℕ}

lemma harm_sub (a : Frame) (D : Finset ℕ) (hd : D ⊆ Icc 1 a.X) : harm D ≤ a.K := by
  refine (sum_le_sum_of_subset_of_nonneg hd (by intros; positivity)).trans ?_
  simpa only [pow_zero,one_div] using a.moments.harm a.X a.x8 0 (by decide)

lemma Stock.le (h : a.Stock D) {d : ℕ} (hd : d ∈ D) : d ≤ a.X :=
  (Nat.le_mul_of_pos_right _ (pow_pos a.upos _)).trans (h.room _ hd)

lemma Stock.harm_le (h : a.Stock D) : harm D ≤ a.K :=
  a.harm_sub D (fun d hd => mem_Icc.mpr ⟨(h.good _ hd).1.1,h.le hd⟩)

lemma mass_nn (a : Frame) (D : Finset ℕ) : 0 ≤ a.mass D := by
  rw [mass]
  exact mul_nonneg (mul_nonneg ((exp_pos _).le.trans a.b.main_bounds.1) (harm_nn _)) (harm_nn _)

lemma Stock.mass_le (h : a.Stock D) : a.mass D ≤ a.K := by
  rw [mass]
  have hb := (exp_pos _).le.trans a.b.main_bounds.1
  exact (mul_le_of_le_one_right (mul_nonneg hb (harm_nn _)) a.harm_le).trans
    ((mul_le_of_le_one_left (harm_nn _) a.b.main_bounds.2).trans h.harm_le)

lemma Stock.mass_error (h : a.Stock D) : |a.mass D - a.unroll D| ≤ (a.K:ℝ)/a.K^100000 := by
  rw [abs_sub_comm,unroll_eq,mass,← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (harm_nn _),
    abs_of_nonneg (harm_nn _)]
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (harm_nn _)) a.harm_le).trans ?_
  exact (mul_le_mul a.mean h.harm_le (harm_nn _) (by positivity)).trans_eq (by ring)

lemma Stock.pack_le (h : a.Stock D) : (a.pack D).card*a.U^18 ≤ a.X := by
  have hc : D.card*a.U^20 ≤ a.X := by
    rw [← Nat.le_div_iff_mul_le (pow_pos a.upos _)]
    have hsub : D ⊆ Icc 1 (a.X/a.U^20) := fun d hd => mem_Icc.mpr
      ⟨(h.good _ hd).1.1,(Nat.le_div_iff_mul_le (pow_pos a.upos _)).mpr (h.room _ hd)⟩
    simpa using card_le_card hsub
  rw [pack,card_product,card_product]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (a.card_S.trans a.tU)
     (a.small_card.trans a.tU)))).trans ?_
  rw [mul_assoc,← pow_two,← pow_add]; exact hc

lemma Stock.code_le (h : a.Stock D) {p : a.Parcel} (hp : p ∈ a.pack D) : a.code p ≤ a.X^8 := by
  obtain ⟨hd,hj,hE⟩ := (show p.1 ∈ D ∧ p.2.1 ∈ a.S ∧ p.2.2 ∈ a.b.small a.t from
    ⟨(mem_product.mp hp).1,mem_product.mp (mem_product.mp hp).2⟩)
  have hj' := (a.sj hj).2.le.trans (a.jy.trans (a.yu'.trans a.ux'))
  refine (Nat.mul_le_mul (Nat.mul_le_mul (h.le hd) hj') ((a.small_le hE).trans (a.tU.trans a.ux'))).trans ?_
  rw [← pow_two,← pow_succ]; exact Nat.pow_le_pow_right a.xpos (by decide)

lemma Stock.code_rough (h : a.Stock D) {p : a.Parcel} (hp : p ∈ a.pack D) : rough (a.K^4000) (a.code p) := by
  obtain ⟨hd,hj,hE⟩ := (show p.1 ∈ D ∧ p.2.1 ∈ a.S ∧ p.2.2 ∈ a.b.small a.t from
    ⟨(mem_product.mp hp).1,mem_product.mp (mem_product.mp hp).2⟩)
  refine ⟨a.pack_pos h.good hp, fun q hq hqk hqd => ?_⟩
  rcases hq.dvd_mul.mp hqd with hdj|he
  · rcases hq.dvd_mul.mp hdj with hd'|hj'
    · exact (h.good _ hd).1.2 _ hq hqk hd'
    · rw [Nat.prime_dvd_prime_iff_eq hq (a.prime _ hj)] at hj'
      exact (a.sj_large hj).not_ge (hj' ▸ hqk)
  obtain ⟨r,hr,hqr⟩ := (hq.prime.dvd_finsetProd_iff (fun i : a.b.Pr => i.val)).mp he
  rw [Nat.prime_dvd_prime_iff_eq hq (a.b.pr r)] at hqr
  have hq' := lt_trans (a.sj_large hj) ((a.sj hj).2.trans (a.labels _ r.property).1)
  exact hq'.not_ge (hqr ▸ hqk)

lemma Stock.pack_harm (h : a.Stock D) : (∑ p ∈ a.pack D, ((a.code p):ℝ)⁻¹) ≤ (a.K:ℝ)^2 := by
  have he : (∑ E ∈ a.b.small a.t, (a.b.cardP E:ℝ)⁻¹) ≤ a.K := by
    have hsub : (a.b.small a.t).image a.b.cardP ⊆ Icc 1 a.X := by
      intro u hu
      obtain ⟨E,hE,rfl⟩ := mem_image.mp hu
      exact mem_Icc.mpr ⟨a.b.cardP_pos _,(a.small_le hE).trans (a.tU.trans a.ux')⟩
    simpa only [harm,sum_image a.b.cardP_injective.injOn] using a.harm_sub _ hsub
  have hi : harm a.S * (∑ E ∈ a.b.small a.t, (a.b.cardP E:ℝ)⁻¹) ≤ a.K :=
    (mul_le_of_le_one_left (by positivity) a.harm_le).trans he
  rw [sq]; refine le_trans ?_ (mul_le_mul h.harm_le hi (mul_nonneg (harm_nn _) (by positivity)) (by positivity))
  simp only [pack,code,sum_product,Nat.cast_mul,mul_inv,mul_assoc,← mul_sum,← sum_mul,harm,le_refl]
end E821.Frame
