import FormalConjecturesUtil
import Submission.Proof.Moderate4

/-! # Fractional-part tests and CRT phases -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.Saw28
open scoped Classical

noncomputable def up (k x : ℝ) : ℝ := max x (1-k*x)
noncomputable def dn (k x : ℝ) : ℝ := min x (k*(1-x))

private lemma reflected (k x : ℝ) : dn k x = 1 - up k (1-x) := by
  dsimp [dn,up]; rcases le_total x (k*(1-x)) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith : 1-k*(1-x) ≤ 1-x)];ring
  · rw [min_eq_right h,max_eq_right (by linarith : 1-x ≤ 1-k*(1-x))];ring

private lemma ramp_bounds {x k : ℝ} (hx : x∈Set.Icc 0 1) (hk : 1≤k) :
    0 ≤ dn k x ∧ dn k x ≤ x ∧ x ≤ up k x ∧ up k x ≤ 1 := by
  rcases hx with ⟨hx,hx'⟩; have hkp : 0≤k := by linarith
  exact ⟨le_min hx (mul_nonneg hkp (sub_nonneg.mpr hx')), min_le_left .., le_max_left ..,
    max_le hx' (sub_le_self _ (mul_nonneg hkp hx))⟩

private lemma lip {k : ℝ} (hk : 1≤k) (x y : ℝ) : |up k x-up k y| ≤ k*|x-y| := by
  have hk0 : 0≤k := by linarith
  have h1 : |x-y| ≤ k*|x-y| := le_mul_of_one_le_left (abs_nonneg _) hk
  have h2 : |(1-k*x)-(1-k*y)| ≤ k*|x-y| := by
    rw [show (1-k*x)-(1-k*y)=-(k*(x-y)) by ring,abs_neg,abs_mul,abs_of_nonneg hk0]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)

private lemma cycle' {k x y : ℝ} (hk : 1≤k) (hx : x∈Set.Icc 0 1) (hy : y∈Set.Icc 0 1) (hxy : x≤y) :
    |up k x - up k y| ≤ k*min (y-x) (1-(y-x)) := by
  have eqe : up k 0=up k 1 := by dsimp [up];rw [mul_zero,sub_zero,max_eq_right (by norm_num),mul_one,max_eq_left (by linarith)]
  rw [mul_min_of_nonneg _ _ (by linarith)]
  apply le_min
  · simpa only [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub] using lip hk x y
  have X := lip hk x 0; have Y := lip hk 1 y
  rw [abs_of_nonneg (by linarith [hx.1]:0≤x-0),eqe] at X; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)] at Y
  have := abs_sub_le (up k x) (up k 1) (up k y); linarith

/-- The two affine envelopes on the unit circle are Lipschitz in circular distance. -/
theorem circular {k x y : ℝ} (hk : 1≤k) (hx : x∈Set.Icc 0 1) (hy : y∈Set.Icc 0 1) :
    |up k x-up k y| ≤ k*min |x-y| (1-|x-y|) ∧ |dn k x-dn k y| ≤ k*min |x-y| (1-|x-y|) := by
  have U {a b : ℝ} (ha : a∈Set.Icc 0 1) (hb : b∈Set.Icc 0 1) :
      |up k a - up k b| ≤ k*min |a-b| (1-|a-b|) := by
    rcases le_total a b with h|h
    · simpa only [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using cycle' hk ha hb h
    · simpa only [abs_sub_comm (up k b) (up k a),abs_of_nonneg (sub_nonneg.mpr h)] using cycle' hk hb ha h
  refine ⟨U hx hy,?_⟩
  have X : 1-x∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have Y : 1-y∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have h := U Y X
  rw [show 1-y-(1-x)=x-y by ring] at h
  rw [reflected,reflected,show 1-up k (1-x)-(1-up k (1-y))=up k (1-y)-up k (1-x) by ring]
  exact h

private lemma gridmean (m : ℕ) (hm : 0 < m) : (∑ j ∈ range m, (j:ℝ)/m) = ((m:ℝ)-1)/2 := by
  have h' : (∑ j ∈ range m, (j:ℝ))*2 = (m:ℝ)*((m:ℝ)-1) := by
    have h := sum_range_id_mul_two m
    have H := congrArg (fun u : ℕ ↦ (u:ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] using H
  rw [←sum_div]; field_simp; nlinarith

/-- Grid mean bounds for the upper and lower saw envelopes, at ramp width `h/m`. -/
theorem grid (m h : ℕ) (hh : 0 < h) (hm : h ≤ m) :
    (∑ j ∈ range m, up ((m:ℝ)/h) (j/m)) ≤ ((m:ℝ)-1)/2+h ∧
    ((m:ℝ)-1)/2-h ≤ ∑ j ∈ range m, dn ((m:ℝ)/h) (j/m) := by
  have mp : 0 < m := lt_of_lt_of_le hh hm
  have hHr : (0:ℝ)<h := by exact_mod_cast hh
  have hMr : (0:ℝ) < m := by exact_mod_cast mp
  have hK : 1≤(m:ℝ)/h := by rw [le_div_iff₀ hHr,one_mul]; exact_mod_cast hm
  have hl (j:ℕ) (hj:j < m) : (j:ℝ)/m∈Set.Icc 0 1 := ⟨by positivity, by rw [div_le_one hMr]; exact_mod_cast hj.le⟩
  constructor
  · calc
      _ ≤ ∑ j ∈ range m, ((j:ℝ)/m + if j < h then 1 else 0) := by
        apply sum_le_sum; intro j hj; have hx := hl j (mem_range.mp hj); split_ifs with hj'
        · linarith [(ramp_bounds hx hK).2.2.2,hx.1]
        · dsimp only [up]; rw [add_zero]; apply max_le le_rfl
          have h' : (h:ℝ)≤j := by exact_mod_cast not_lt.mp hj'
          have hl' : 1 ≤ (m:ℝ)/h * (j/m) := by field_simp; gcongr
          linarith [hx.1]
      _ = _ := by rw [sum_add_distrib,gridmean m mp,← sum_filter,show (range m).filter (·<h) = range h by ext; simp only [mem_filter,mem_range];omega];simp
  · calc
      _ = ∑ j ∈ range m, ((j:ℝ)/m - if m-h≤j then 1 else 0) := by
        rw [sum_sub_distrib,gridmean m mp,←sum_filter,show (range m).filter (fun j ↦ m-h≤j) = Ico (m-h) m by ext; simp only [mem_filter,mem_range,mem_Ico];omega];simp [hm]
      _ ≤ _ := by
        apply sum_le_sum; intro j hj; have hx := hl j (mem_range.mp hj); split_ifs with hj'
        · linarith [(ramp_bounds hx hK).1,hx.2]
        · rw [not_le] at hj'; rw [sub_zero]; apply le_min le_rfl
          have ja : j+h ≤ m := by omega
          have h' : (j:ℝ)+h ≤ m := by exact_mod_cast ja
          have l1 : 1 ≤ (m:ℝ)/h*(1-(j:ℝ)/m) := by field_simp; nlinarith
          exact hx.2.trans l1

private lemma wt_grid {ι : Type*} (s : Finset ι) (w x : ι→ℝ) (m : ℕ) {B err : ℝ}
    (hW : ∀ i ∈ s, 0≤w i) (F : ℝ→ℝ) (K : ι→ℕ→ℝ)
    (hF : ∀ j ∈ range m, |F (j/m)|≤1)
    (ht : ∀ i ∈ s, |F (x i) - ∑ j ∈ range m, F (j/m)*K i j| ≤ err)
    (hK : ∀ j ∈ range m, |∑ i∈s, w i*(K i j - (m:ℝ)⁻¹)| ≤ B) :
    |(∑ i ∈ s, w i*F (x i)) - (∑ i∈s, w i)*(∑ j ∈ range m, F (j/m))/m| ≤
      (∑ i∈s, w i)*err + m*B := by
  let A := ∑ i∈s, w i*(F (x i) - ∑ j ∈ range m, F (j/m)*K i j)
  let B' := ∑ j∈range m, F (j/m)* (∑ i∈s, w i*(K i j - (m:ℝ)⁻¹))
  have he : (∑ i ∈ s, w i*F (x i)) - (∑ i∈s, w i)*(∑ j ∈ range m, F (j/m))/m = A+B' := by
    have t (i : ι) (j : ℕ) : F (j/m) * (w i*(K i j - (m:ℝ)⁻¹)) =
        w i*(F (j/m)*K i j)-w i*F (j/m)/m := by ring
    dsimp only [A,B']; simp_rw [mul_sum (s:=s), t]; rw [sum_comm (s:=range m) (t:=s)]
    simp only [mul_sub,sum_sub_distrib,mul_sum,←sum_div]; simp only [sum_mul]; rw [sum_comm (s:=range m) (t:=s)];ring
  rw [he]
  apply (abs_add_le ..).trans; apply add_le_add
  · exact (abs_sum_le_sum_abs ..).trans <| (sum_le_sum (fun i hi ↦ by rw [abs_mul,abs_of_nonneg (hW i hi)];exact mul_le_mul_of_nonneg_left (ht i hi) (hW i hi))).trans_eq (sum_mul ..).symm
  · refine (abs_sum_le_sum_abs ..).trans <| (sum_le_sum (fun j hj ↦ ?_)).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
    rw [abs_mul]; calc
      _ ≤ 1*|∑ i∈s, w i*(K i j-(m:ℝ)⁻¹)| := mul_le_mul_of_nonneg_right (hF j hj) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul];exact hK j hj

/-- A quadrature estimate for sawtooth weights from finite kernel mass and ramp-accuracy
bounds. Discontinuities at integers are included on their true side. -/
theorem nonneg_test {ι : Type*} (s : Finset ι) (w x : ι→ℝ) {m h : ℕ}
    (hh : 0<h) (hm : h ≤ m) (hW : ∀ i∈s, 0≤w i) (K : ι→ℕ→ℝ) {B err : ℝ}
    (ht : ∀ F∈({up ((m:ℝ)/h),dn ((m:ℝ)/h)} : Finset (ℝ→ℝ)), ∀ i∈s,
      |F (Int.fract (x i)) - ∑ j ∈ range m, F (j/m)*K i j| ≤ err)
    (hK : ∀ j ∈ range m, |∑ i∈s, w i*(K i j - (m:ℝ)⁻¹)| ≤ B) :
    |∑ i∈s, w i*(Int.fract (x i) - 1/2)| ≤
      (∑ i∈s,w i)*(err + (h+1:ℝ)/m) + m*B := by
  classical
  let U := up ((m:ℝ)/h); let D := dn ((m:ℝ)/h)
  let W := ∑ i∈s,w i
  have hWp : 0≤ W := sum_nonneg hW
  have H : (0:ℝ)<h := by exact_mod_cast hh
  have M : (0:ℝ) < m := by exact_mod_cast hh.trans_le hm
  have hK' : (1:ℝ)≤ m/h := by rw [le_div_iff₀ H, one_mul]; exact_mod_cast hm
  have H1 (F : ℝ→ℝ) (hf : F∈({U,D}:Finset _)) :
      |(∑ i∈s, w i*F (Int.fract (x i))) - W*(∑ j∈range m,F (j/m))/m| ≤ W*err+m*B := by
    refine wt_grid s w _ m hW _ K ?_ (ht F hf) hK
    intro j hj
    have hx : (↑j:ℝ)/m ∈ Set.Icc 0 1 := ⟨by positivity,by rw [div_le_one M];exact_mod_cast (mem_range.mp hj).le⟩
    have ⟨a,b,c,d⟩ := ramp_bounds hx hK'
    rcases mem_insert.mp hf with rfl|h₁
    · rw [abs_of_nonneg (hx.1.trans c)]; exact d
    · obtain rfl := mem_singleton.mp h₁; rw [abs_of_nonneg a];exact b.trans hx.2
  have UU := (abs_le.mp (H1 U (by simp))).2
  have DD := (abs_le.mp (H1 D (by simp))).1
  have GU := ((grid m h hh hm).1); have GD := ((grid m h hh hm).2)
  have UB := mul_le_mul_of_nonneg_left GU hWp; have DB := mul_le_mul_of_nonneg_left GD hWp
  have Usum := sum_le_sum (s:=s) fun i hi ↦ mul_le_mul_of_nonneg_left (le_max_left (Int.fract (x i)) (1-(m:ℝ)/h*Int.fract (x i))) (hW i hi)
  have Dsum := sum_le_sum (s:=s) fun i hi ↦ mul_le_mul_of_nonneg_left (min_le_left (Int.fract (x i)) ((m:ℝ)/h*(1-Int.fract (x i)))) (hW i hi)
  change ∑ i∈s,w i*Int.fract (x i) ≤ ∑ i∈s, w i*U (Int.fract (x i)) at Usum
  change ∑ i∈s,w i*D (Int.fract (x i)) ≤ ∑ i∈s, w i*Int.fract (x i) at Dsum
  change _ ≤ W*(((m:ℝ)-1)/2+h) at UB
  change W*(((m:ℝ)-1)/2-h) ≤ _ at DB
  change W*(∑ j∈range m, U (j/m)) ≤ _ at UB
  change _ ≤ W*(∑ j∈range m, D (j/m)) at DB
  rw [show (∑ i∈s,w i*(Int.fract (x i)-1/2)) = ∑ i∈s,w i*Int.fract (x i)-W*(1/2) by simp only [mul_sub,sum_sub_distrib,W,sum_mul]]
  apply abs_le.mpr
  constructor
  · calc
      _ ≤ W*(((m:ℝ)-1)/2-h)/m - (W*err + m*B) - W*(1/2) := by field_simp; ring_nf; nlinarith
      _ ≤ W*(∑ j∈range m,D (j/m))/m - (W*err + m*B) - W*(1/2) := by gcongr
      _ ≤ _ := by linarith
  · calc
      _ ≤ W*(∑ j∈range m,U (j/m))/m + (W*err + m*B) - W*(1/2) := by linarith
      _ ≤ W*(((m:ℝ)-1)/2+h)/m + (W*err + m*B) - W*(1/2) := by gcongr
      _ ≤ _ := by field_simp;ring_nf;nlinarith

end Erdos970.Saw28
