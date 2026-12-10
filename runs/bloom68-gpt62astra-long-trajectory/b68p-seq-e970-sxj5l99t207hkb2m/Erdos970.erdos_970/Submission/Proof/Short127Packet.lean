import Submission.Proof.Short127Inputs
import Submission.Proof.Group127
import Submission.Proof.Focus127Readout

/-! # Consumer bridge to the original Group127 joint score (not its q-score)

The image of the public eligible tuples is taken on the *full integer box*, and
weights are pushed forward with their original normalization. There is no extra
conditioning on the eligible bank. -/
namespace Erdos970.Research.Short127
open Finset Group127 ClassSmooth126 Surplus127 Supply126 LinePack125
open scoped Classical BigOperators
noncomputable section

variable (F : Family) {H : ℕ} (g : Key F.r)

def prodKey (x : ℕ × (Fin F.r → ℕ)) := x.1*∏ i,x.2 i

def tuples (H : ℕ) := g.1.points.filter fun x => mask F H g x.1 x.2

def support (H : ℕ) := (tuples F g H).image (prodKey F)

def coeff (H k : ℕ) : ℂ := ∑ x ∈ (tuples F g H).filter (fun x => prodKey F x=k),
  (tariff x.1 x.2:ℂ)/(g.1.vol:ℂ)

/-- The full physical score at every owner, without gridding, erasure, or
moving the absolute value inside the target mean. -/
theorem joint_products (N b l H v R : ℕ) : joint F N b l H v R g = ∑ k ∈ support F g H,
    coeff F g H k * mode N b l R (v*g.m*k) g.h := by
  have ej : joint F N b l H v R g = 𝔼 x ∈ g.1.points, Group127.entry F N b l H v R g x.1 x.2 := (expect_product' ..).symm
  rw [ej,expect_eq_sum_div_card,Box.card_points]; symm; unfold support
  calc _ = ∑ x ∈ tuples F g H, (tariff x.1 x.2:ℂ)/(g.1.vol:ℂ) * mode N b l R (v*g.m*prodKey F x) g.h := by
         apply sum_image'; intro x _; rw [coeff,sum_mul]; apply sum_congr rfl; intro y hy; rw [(mem_filter.mp hy).2]
       _ = _ := by
         rw [tuples,sum_filter,sum_div]; apply sum_congr rfl; intro x _; unfold Group127.entry; split_ifs <;> simp only [prodKey,Nat.mul_assoc,zero_div]; ring

/-- Distinct products: the target prime divides no slot on the right. Once it
is recovered, the residual product recovers the entire name and hence its
canonical slot row. Does not require disjoint slot dyads. -/
theorem prodKey_injective : Set.InjOn (prodKey F) (tuples F g H) := by
  intro x hx y hy e; obtain ⟨_,hx⟩ := mem_filter.mp hx; obtain ⟨_,hy⟩ := mem_filter.mp hy
  obtain ⟨_,ax,_,_,_,_,rx,_,_⟩ := (mask_iff F H g _ _).mp hx
  obtain ⟨_,ay,_,_,_,_,ry,_,_⟩ := (mask_iff F H g _ _).mp hy
  have xt := F.banks.targets (mem_names.mp ax).1; have yt := F.banks.targets (mem_names.mp ay).1
  have px := F.banks.targetPrime _ xt; have py := F.banks.targetPrime _ yt
  change x.1*(∏ i,x.2 i)=y.1*(∏ i,y.2 i) at e
  have dv : x.1 ∣ y.1*∏ i,y.2 i := e ▸ dvd_mul_right ..
  have q : x.1=y.1 := by
    rcases px.dvd_mul.mp dv with dy|dy
    · exact (Nat.prime_dvd_prime_iff_eq px py).mp dy
    · have free := (eligible_name F.X_nonneg ay).targetFree _ xt
      exact False.elim (free (dy.trans (dvd_mul_left _ g.f)))
  rw [q] at e; have n := Nat.eq_of_mul_eq_mul_left py.pos e
  have same : decode g x.1 x.2=decode g y.1 y.2 := by simp [decode,q,n]
  exact Prod.ext q (rx.symm.trans ((congrArg (row F) same).trans ry))

/-- Sharp benefit of the integer box normalization: `1/vol`, no prime theorem. -/
theorem coeff_bounds (hg : g ∈ groups F H) :
    (∀ k, ‖coeff F g H k‖ ≤ 1/(g.1.vol:ℝ)) ∧ ∑ k ∈ support F g H, ‖coeff F g H k‖ ≤ 1 := by
  have vp := (box_spec F (group_box F hg)).2.2
  have bound k : ‖coeff F g H k‖≤1/(g.1.vol:ℝ) := by
    let t := (tuples F g H).filter (fun x => prodKey F x=k)
    have tc : t.card≤1 := card_le_one.mpr fun x hx y hy => prodKey_injective F g (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    calc _ ≤ ∑ _x ∈ t, 1/(g.1.vol:ℝ) := norm_sum_le_of_le _ fun x _ => by rw [norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]; gcongr; exact tariff_unit ..
         _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast tc)
  refine ⟨bound,?_⟩
  have card : (support F g H).card ≤ g.1.vol := card_image_le.trans ((card_le_card (filter_subset ..)).trans_eq (Box.card_points _))
  calc _ ≤ ∑ _k ∈ support F g H, 1/(g.1.vol:ℝ) := sum_le_sum fun k _ => bound k
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,one_div,← div_eq_mul_inv,div_le_one (Nat.cast_pos.mpr vp)]; exact_mod_cast card

theorem product_box {k : ℕ} (hk : k ∈ support F g H) : g.1.vol≤k ∧ k≤2^(F.r+1)*g.1.vol := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk; obtain ⟨q,u⟩ := mem_product.mp (mem_filter.mp hx).1
  have slot := Fintype.mem_piFinset.mp u
  change g.Q*(∏ i,g.S i)≤x.1*∏ i,x.2 i ∧ _
  refine ⟨Nat.mul_le_mul (mem_Ico.mp q).1 (prod_le_prod' (fun i _ => (mem_Ico.mp (slot i)).1)),?_⟩
  calc _ ≤ (2*g.Q)*∏ i,2*g.S i := Nat.mul_le_mul (mem_Ico.mp q).2.le (prod_le_prod' (fun i _ => (mem_Ico.mp (slot i)).2.le))
       _ = _ := by simp [prod_mul_distrib,Box.vol,Key.Q,Key.S,pow_succ]; ring

end
end Erdos970.Research.Short127
