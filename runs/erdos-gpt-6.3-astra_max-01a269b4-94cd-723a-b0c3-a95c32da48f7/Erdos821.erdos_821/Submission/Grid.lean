import Submission.GridError
import Submission.Cell
import Submission.PoleError
/-! Low-frequency mixed term: rectangular completion after the marker expansion. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

lemma card_S (a : Frame) : a.S.card ≤ a.Y^a.t := by
  refine (card_le_card a.block).trans ?_
  rw [dy_card]
  exact (le_trans (by omega : a.J ≤ 2*a.J) a.jy).trans (Nat.le_pow a.tpos)

lemma mean1_nn (a : Frame) : 0 ≤ a.mean1 := by
  rw [mass_one]
  exact mul_nonneg ((exp_pos _).le.trans a.b.main_bounds.1) (harm_nn _)

lemma mean1_le (a : Frame) : a.mean1 ≤ 1 := by
  rw [mass_one]
  exact mul_le_one₀ a.b.main_bounds.2 (harm_nn _) a.harm_le

private lemma unroll_one (a : Frame) : |a.unroll {1} - a.mean1| ≤ 1/(a.K:ℝ)^100000 := by
  rw [unroll_eq, mass_one, show harm {1} = 1 by simp [harm], mul_one, ← sub_mul,abs_mul,abs_of_nonneg (harm_nn _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) a.harm_le).trans a.mean

private lemma grid_expand (a : Frame) (R c n q : ℕ) :
    grid R c n q (a.blank {1}) = ∑ p ∈ a.pack {1}, a.charge p * cell R c n q (a.code p) := by
  simp only [grid,blank,cell,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s := a.pack {1})]
  exact sum_congr rfl fun r _ => sum_comm

private lemma grid_main (s : a.Span N M R H c) (n : ℕ) (hn : n ∈ a.pool N) (q : ℕ) (hq : 0 < q)
    (hq' : q ≤ a.K^1000) :
    |grid R c n q (a.blank {1}) - 3*(c:ℝ)*((mult R q).card)*(n.totient/n:ℝ)*a.unroll {1}| ≤
      (c:ℝ)*R*tau n^2/a.K^40000 := by
  have hp : (a.pack {1}).card ≤ (a.Y^a.t)^2 := by
    rw [pack,card_product,card_product,card_singleton,one_mul,pow_two]
    exact Nat.mul_le_mul a.card_S a.small_card
  have hct (p : a.Parcel) (h : p ∈ a.pack {1}) : n.Coprime (a.code p) := by
    obtain ⟨hd,hj,hE⟩ := (show p.1 ∈ ({1}:Finset ℕ) ∧ p.2.1 ∈ a.S ∧ p.2.2 ∈ a.b.small a.t from
      ⟨(mem_product.mp h).1,mem_product.mp (mem_product.mp h).2⟩)
    have hr := a.pool_rough hn
    rw [code,mem_singleton.mp hd,one_mul]
    apply Nat.Coprime.mul_right _ (a.b.cardP_coprime (a.smooth hr) _).symm
    exact ((a.prime _ hj).coprime_iff_not_dvd.mpr (hr.2 _ (a.prime _ hj) ((a.sj hj).2.le.trans a.jy))).symm
  have hc : 0 < c := s.cp
  have hr := s.rp
  have hy : 0 < a.Y^a.t := pow_pos a.ypos _
  have hk := a.kr
  let L := (c:ℝ)*R*tau n^2/((a.Y^a.t:ℕ):ℝ)^5
  rw [grid_expand,unroll,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ ((a.K:ℝ)*L) ?_).trans ?_)
  · intro p h
    have h1 := cell_est s n hn q hq hq' _ (a.pack_pos (by simp [a.large_one]) h) (hct p h)
    refine le_trans ?_ (mul_le_mul (a.charge_le p) h1 (abs_nonneg _) (Nat.cast_nonneg _))
    rw [← abs_mul]
    exact le_of_eq (congrArg abs (by ring))
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (show 0 ≤ (a.K:ℝ)*L by unfold L; positivity)).trans ?_
    have ht : 0 < tau n := zero_lt_one.trans_le (tau_one_le (a.pool_rough hn).1)
    have hh : (a.K:ℝ)^200000 ≤ ((a.Y^a.t:ℕ):ℝ) := by exact_mod_cast a.kle.trans (Nat.le_pow a.tpos)
    unfold L; rw [Nat.cast_pow]
    grow [a.k2, hh]

theorem grid_ok (s : a.Span N M R H c) : a.GridOK N R c := by
  intro n hn q hq hq'
  have ht0 := (a.pool_rough hn).1
  have ht := tau_one_le ht0
  have ht' := lt_of_lt_of_le zero_lt_one ht
  have hk := a.kr; have hr := s.rp; have hc := s.cp
  let Z := 3*(c:ℝ)*(mult R q).card
  let Y := (n.totient:ℝ)/n
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hz' : Z ≤ (2:ℝ)^2*c*R := by
    have h : (mult R q).card ≤ R := (card_filter_le _ _).trans_eq (dy_card _)
    unfold Z; gcongr; norm_num
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hy' : Y ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.totient_le n)
  let T := (c:ℝ)*R*tau n^2/a.K^40000
  have h1 : |grid R c n q a.single - grid R c n q (a.blank {1})| ≤ T := by
    refine (grid_error s n hn q).trans ?_
    unfold T; grow [a.k2,ht]
  have h2 := grid_main s n hn q hq hq'
  have h3 : |Z*Y*a.unroll {1} - Z*Y*a.mean1| ≤ T := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hz hy)]
    refine (mul_le_mul ((mul_le_of_le_one_right hz hy').trans hz') (unroll_one a) (abs_nonneg _) (by positivity)).trans ?_
    unfold T; grow [a.k2,ht]
  have h4 : |Z*Y*a.mean1 - Z*a.mean1| ≤ T := by
    rw [show Z*Y*a.mean1 - Z*a.mean1 = Z*a.mean1*(Y-1) by ring,abs_mul,
      abs_of_nonneg (mul_nonneg hz a.mean1_nn)]
    refine (mul_le_mul ((mul_le_of_le_one_right hz a.mean1_le).trans hz') (tot_error s n hn) (abs_nonneg _) (by positivity)).trans ?_
    unfold T; grow [a.k2,ht]
  rw [mul_right_comm (3*(c:ℝ))]
  refine (abs_sub_le _ _ _).trans ((add_le_add ((abs_sub_le _ _ _).trans (add_le_add h1 h2))
    ((abs_sub_le _ _ _).trans (add_le_add h3 h4))).trans ?_)
  change T + T + (T+T) ≤ _
  rw [← two_mul,← two_mul]; unfold T; grow [a.k2]
end E821.Frame
