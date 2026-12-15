import Submission.Mix
/-! Finite truncation of the factor weights. The same expansion is used in
both the mixed term and the type I estimate. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable (a : Frame)

abbrev Parcel := ℕ × ℕ × Finset a.b.Pr

def pack (D : Finset ℕ) : Finset a.Parcel := D ×ˢ a.S ×ˢ a.b.small a.t

def code (p : a.Parcel) : ℕ := p.1*p.2.1*a.b.cardP p.2.2

def charge (p : a.Parcel) : ℝ := a.b.score a.l p.2.2.card

def blank (D : Finset ℕ) (u : ℕ) := ∑ p ∈ a.pack D, if a.code p ∣ u then a.charge p else 0

def unroll (D : Finset ℕ) := ∑ p ∈ a.pack D, a.charge p / a.code p

def delta (D : Finset ℕ) (n : ℕ) := a.weight D (n-1) - a.mass D

lemma large_one : a.large 1 :=
  ⟨⟨by decide, fun _ hp _ => hp.not_dvd_one⟩,fun p hp => (a.b.prime _ hp).not_dvd_one⟩

lemma sj {j : ℕ} (hj : j ∈ a.S) : a.J ≤ j ∧ j < 2*a.J := mem_Ico.mp (a.block hj)

lemma sj_clean {j : ℕ} (hj : j ∈ a.S) : a.b.clean j :=
  fun p hp => Nat.not_dvd_of_pos_of_lt (a.prime _ hj).pos ((a.sj hj).2.trans (a.labels p hp).1)

lemma sj_large {j : ℕ} (hj : j ∈ a.S) : a.K^4000 < j := by
  have : a.K^4000 ≤ a.Q := (Nat.pow_le_pow_right a.kpos (by decide)).trans a.kq
  exact this.trans_lt (a.qj.trans_le (a.sj hj).1)

lemma pack_pos {D : Finset ℕ} (hd : ∀ d ∈ D, a.large d) {p : a.Parcel} (hp : p ∈ a.pack D) :
    0 < a.code p := by
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  exact Nat.mul_pos (Nat.mul_pos (hd _ h1).1.1 (a.prime _ (mem_product.mp h2).1).pos) (a.b.cardP_pos _)

lemma small_le {E : Finset a.b.Pr} (hE : E ∈ a.b.small a.t) : a.b.cardP E ≤ a.Y^a.t := by
  refine le_trans ?_ (Nat.pow_le_pow_right a.ypos (mem_filter.mp hE).2)
  rw [← prod_const]
  exact prod_le_prod' fun p _ => (a.labels _ p.property).2

lemma small_card : (a.b.small a.t).card ≤ a.Y^a.t := by
  have h : (a.b.small a.t).image a.b.cardP ⊆ Icc 1 (a.Y^a.t) := by
    intro u hu
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr ⟨a.b.cardP_pos _,a.small_le hE⟩
  simpa only [card_image_of_injective _ a.b.cardP_injective,Nat.card_Icc,Nat.add_sub_cancel] using card_le_card h

lemma charge_le (p : a.Parcel) : |a.charge p| ≤ a.K :=
  (a.b.score_bound ..).trans a.marker

lemma unroll_eq (D : Finset ℕ) : a.unroll D = a.b.ave a.l a.t * harm D * harm a.S := by
  rw [mul_comm _ (harm D),mul_assoc,mul_comm _ (harm a.S)]
  simp only [unroll,pack,code,charge,sum_product,harm,Band.ave, Nat.cast_mul]
  rw [sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

lemma blank_eq (D : Finset ℕ) (hd : ∀ d ∈ D, a.large d) (u : ℕ) :
    a.blank D u = a.b.approx a.l a.t u *
      ∑ d ∈ D, ∑ j ∈ a.S, (if d*j ∣ u then (1:ℝ) else 0) := by
  rw [blank, pack, sum_product, mul_sum]
  refine sum_congr rfl fun d h => ?_
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hc := a.b.cardP_coprime (a.b.clean_mul (hd d h).2 (a.sj_clean hj))
  rw [Band.approx, sum_mul]
  refine sum_congr rfl fun E hE => ?_
  have he : d*j*a.b.cardP E ∣ u ↔ d*j ∣ u ∧ a.b.cardP E ∣ u :=
    ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
      fun h => (hc E).symm.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h : d*j ∣ u <;> simp [code,charge,he,h]

lemma blank_error (D : Finset ℕ) (hd : ∀ d ∈ D, a.large d) (u : ℕ) (hu : 0 < u) :
    |a.weight D u - a.blank D u| ≤ (a.K:ℝ) * tau u ^ 4 / 2^a.t := by
  rw [weight,val,a.blank_eq D hd u,← sub_mul,abs_mul]
  have h₁ := a.b.mark_error a.l a.t u hu
  have h₂ := jdv_bound (zero_le_one' ℝ) D a.S (fun _ => 1) 0 (by simp) u hu
  conv_lhs => rhs; rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have := a.b.Lpos
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a.marker (by positivity)) (by positivity))
  ring_nf; exact le_rfl
end E821.Frame
