import Mathlib
import Submission.Proof.ResidueMix4

/-!
# Freezing an lcm discrepancy into separated product blocks

At all squarefree pairs the function `F` only sees the lcm. Its values on other
moduli are free to be any bounded extension; e.g. use consistent prime-power lifts.
The tail price is independent of the complexity of that extension.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.GcdLayers29
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem dilate {R t : ℕ} (ht : 0 < t) (f : ℕ → ℝ) :
    ∑ x ∈ Icc 1 (R/t), f (t*x) = ∑ x ∈ Icc 1 R, if t ∣ x then f x else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun x _ ↦ t*x) (fun x hx ↦ ?_) (fun x hx y hy he ↦ ?_)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hx, hR⟩ := mem_Icc.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ht hx, by simpa [mul_comm] using ((Nat.le_div_iff_mul_le ht).mp hR)⟩, dvd_mul_right _ _⟩
  · exact Nat.eq_of_mul_eq_mul_left ht he
  · obtain ⟨hY, x, rfl⟩ := mem_filter.mp hy
    obtain ⟨hp,hle⟩ := mem_Icc.mp hY
    refine ⟨x,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le ht).mpr (by rwa [mul_comm])⟩,rfl⟩
    exact Nat.pos_of_mul_pos_left hp

private theorem double_dilate {R t : ℕ} (ht : 0 < t) (f : ℕ → ℕ → ℝ) :
    ∑ x ∈ Icc 1 (R/t), ∑ y ∈ Icc 1 (R/t), f (t*x) (t*y) =
        ∑ x ∈ Icc 1 R, ∑ y ∈ Icc 1 R, if t ∣ x ∧ t ∣ y then f x y else 0 := by
  rw [dilate ht (fun i ↦ ∑ y ∈ Icc 1 (R/t), f i (t*y))]
  simp_rw [dilate ht]
  refine sum_congr rfl (fun x _ ↦ ?_)
  by_cases hx : t ∣ x <;> simp [hx]

private theorem mu_test {R g m e : ℕ} (hg : 0 < g) (hm : 0 < m) (hmR : m≤R) :
    (∑ r ∈ Icc 1 R, if g*r∣m ∧ g*r∣e then (μ r : ℝ) else 0) =
      if g=m.gcd e then 1 else 0 := by
  let G:= m.gcd e
  have hG : 0 < G:= Nat.gcd_pos_of_pos_left e hm
  have hGR : G≤R:=(Nat.le_of_dvd hm (Nat.gcd_dvd_left ..)).trans hmR
  by_cases hgG : g∣G
  · rcases hgG with ⟨k,hk⟩
    have hk0 : 0 < k:= Nat.pos_of_mul_pos_left (hk ▸ hG : 0 < g*k)
    have hsub : (Icc 1 R).filter (fun r ↦ g*r∣m ∧ g*r∣e) = k.divisors := by
      ext r
      rw [mem_filter, ←Nat.dvd_gcd_iff, Nat.mem_divisors]
      change (_ ∧ g*r ∣ G) ↔ _
      rw [hk, Nat.mul_dvd_mul_iff_left hg]
      constructor
      · rintro ⟨_,hr⟩; exact ⟨hr,hk0.ne'⟩
      · rintro ⟨hr,_⟩
        have hkR : k≤R:=(Nat.le_of_dvd hG (by rw [hk]; exact dvd_mul_left _ _)).trans hGR
        exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hr hk0, (Nat.le_of_dvd hk0 hr).trans hkR⟩,hr⟩
    rw [←sum_filter,hsub]
    change _ = if g=G then 1 else 0
    have heq : g=G ↔ k=1 := by
      rw [hk]
      exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hg (by simpa using h.symm : g*k = g*1), fun h ↦ by simp [h]⟩
    simp only [heq]
    have hv := congrArg (fun f : ArithmeticFunction ℤ ↦ f k) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at hv
    rw [←Int.cast_sum]
    rw [hv]
    split_ifs <;> norm_num
  · have hbad : ∀ r, ¬(g*r∣m ∧ g*r∣e) := fun r h ↦
      hgG ((dvd_mul_right g r).trans (Nat.dvd_gcd h.1 h.2))
    have hne : g ≠ m.gcd e := fun he ↦ hgG (he ▸ dvd_refl _)
    simp [hbad,hne]

noncomputable def block (R g r : ℕ) (A B F : ℕ → ℝ) : ℝ :=
  (μ r : ℝ) * ∑ x ∈ Icc 1 (R/(g*r)), ∑ y ∈ Icc 1 (R/(g*r)),
    A (g*r*x) * B (g*r*y) * F (g*r^2*x*y)

private lemma block_eq {R g r : ℕ} (hg : 0 < g) (hr : 0 < r) (A B F : ℕ → ℝ) :
    block R g r A B F = ∑ m ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
    A m*B e*F (m*e/g)*(if g*r∣m ∧ g*r∣e then (μ r : ℝ) else 0) := by
  have hx (x y : ℕ) : g*r^2*x*y=(g*r*x*(g*r*y))/g := by
    rw [show g*r*x*(g*r*y)=g*(g*r^2*x*y) by ring, Nat.mul_div_cancel_left _ hg]
  unfold block
  simp_rw [hx]
  rw [double_dilate (Nat.mul_pos hg hr) (fun m e ↦ A m*B e*F (m*e/g))]
  simp_rw [Finset.mul_sum]
  refine sum_congr rfl (fun m _ ↦ sum_congr rfl (fun e _ ↦ ?_))
  split_ifs <;> ring

theorem lcm_expand (R : ℕ) (A B F : ℕ → ℝ) :
    (∑ m ∈ Icc 1 R, ∑ e ∈ Icc 1 R, A m*B e*F (m.lcm e)) =
    ∑ g ∈ Icc 1 R, ∑ r ∈ Icc 1 R, block R g r A B F := by
  let S:= Icc 1 R
  let f (g r m e : ℕ):ℝ := A m*B e*F (m*e/g)*(if g*r∣m ∧ g*r∣e then (μ r : ℝ) else 0)
  have hs : (∑ g ∈ S, ∑ r ∈ S, block R g r A B F) =
      ∑ g ∈ S, ∑ r ∈ S, ∑ m ∈ S, ∑ e ∈ S, f g r m e :=
    sum_congr rfl fun g hg ↦ sum_congr rfl fun r hr ↦ block_eq (mem_Icc.mp hg).1 (mem_Icc.mp hr).1 ..
  rw [hs]
  calc
    _ = ∑ m ∈ S, ∑ e ∈ S, ∑ g ∈ S, ∑ r ∈ S, f g r m e := by
      refine sum_congr rfl (fun m hm ↦ sum_congr rfl (fun e _ ↦ ?_))
      have hM := mem_Icc.mp hm
      have hG : m.gcd e ∈ S := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hM.1,
        (Nat.le_of_dvd hM.1 (Nat.gcd_dvd_left ..)).trans hM.2⟩
      symm
      simp only [f,←Finset.mul_sum, S]
      rw [sum_eq_single_of_mem (m.gcd e) hG]
      · simp [mu_test (mem_Icc.mp hG).1 hM.1 hM.2,Nat.lcm_eq_mul_div]
      · intro g hg hne; simp [mu_test (mem_Icc.mp hg).1 hM.1 hM.2,hne]
    _ = _ := by
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine sum_congr rfl (fun g _ ↦ ?_)
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      exact Finset.sum_comm

private noncomputable def w (g : ℕ) : ℝ := 1/(g : ℝ)^2

private theorem sq_tail_sub {K : ℕ} (hK : 0 < K) (R : ℕ) :
  (∑ g ∈ Icc 1 R, if K<g then w g else 0) ≤ 1/(K : ℝ) - 1/((max K R : ℕ):ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_Icc_succ_top (by omega)]
    by_cases h : K < R+1
    · have hKR : K≤R := by omega
      have hp : 0 < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le hK hKR
      simp only [h,ite_true,max_eq_right (le_trans hKR (Nat.le_succ _)),Nat.cast_add,Nat.cast_one,w]
      rw [max_eq_right hKR] at ih
      have bound : 1/((R : ℝ)+1)^2 ≤ 1/(R : ℝ)-1/((R : ℝ)+1) := by
        have h' : 0 < (R : ℝ)+1 := by positivity
        field_simp
        nlinarith
      simp only [w] at ih
      simp only [Nat.cast_succ]
      linarith
    · have hR : R+1≤K := by omega
      simpa [h,max_eq_left hR, max_eq_left (show R≤K by omega)] using ih

private theorem sq_tail {K : ℕ} (hK : 0 < K) (R : ℕ) :
    (∑ g ∈ Icc 1 R, if K<g then w g else 0) ≤ 1/(K : ℝ) :=
  (sq_tail_sub hK R).trans (sub_le_self _ (by positivity))

private theorem sq_full (R : ℕ) : (∑ g ∈ Icc 1 R, w g) ≤ 2 := by
  have h := sq_tail (K:=1) (by omega) R
  have hi : ∑ g ∈ Icc 1 R, w g ≤ ∑ g ∈ Icc 1 R,
      ((if g=1 then 1 else 0)+(if 1<g then w g else 0)) := by
    apply sum_le_sum
    intro g hg
    by_cases he : g=1
    · simp [he,w]
    · have hgt : 1<g := by have := (mem_Icc.mp hg).1; omega
      simp [he,hgt]
  have hj : (∑ g ∈ Icc 1 R, if g=1 then 1 else (0 : ℝ)) ≤1 := by
    simp [Finset.sum_ite_eq']; split_ifs <;> norm_num
  rw [Finset.sum_add_distrib] at hi
  norm_num at h
  linarith

private theorem bound_block {R g r : ℕ} (hG : 0 < g) (hR : 0 < r)
    {A B F : ℕ → ℝ} {a b M : ℝ} (ha : 0≤a) (hb : 0≤b) (hM : 0≤M)
    (hA : ∀ m ∈ Icc 1 R, |A m|≤a) (hB : ∀ m ∈ Icc 1 R, |B m|≤b) (hF : ∀ m, |F m|≤M) :
    |block R g r A B F| ≤ (a*b*M*(R : ℝ)^2) * w g * w r := by
  let T:=Icc 1 (R/(g*r))
  have hgR : 0 < g*r := Nat.mul_pos hG hR
  have hmul {m} (hm : m∈T) : g*r*m∈Icc 1 R := by
    have h:=mem_Icc.mp hm
    exact mem_Icc.mpr ⟨Nat.mul_pos hgR h.1, by simpa [mul_comm] using ((Nat.le_div_iff_mul_le hgR).mp h.2)⟩
  have hMu : |(μ r : ℝ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=r))
  have hterm {x y : ℕ} (hx : x∈T) (hy : y∈T) :
      |A (g*r*x)*B (g*r*y)*F (g*r^2*x*y)| ≤ a*b*M := by
    rw [abs_mul,abs_mul]
    bound [hA _ (hmul hx), hB _ (hmul hy), hF (g*r^2*x*y)]
  have habs := calc
    |∑ x ∈ T, ∑ y ∈ T, A (g*r*x)*B (g*r*y)*F (g*r^2*x*y)| ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, |A (g*r*x)*B (g*r*y)*F (g*r^2*x*y)| :=
      sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, a*b*M := sum_le_sum fun _ hx ↦ sum_le_sum fun _ hy ↦ hterm hx hy
    _ = a*b*M*(R/(g*r):ℕ)^2 := by simp [T,Nat.card_Icc]; ring
  have hp := mul_le_mul hMu habs (abs_nonneg _) (by norm_num)
  simp only [block, abs_mul, one_mul] at *
  apply le_trans hp
  have hdiv : ((R/(g*r):ℕ):ℝ) ≤ (R : ℝ)/((g : ℝ)*r) := by simpa using (Nat.cast_div_le (m:=R) (n:=g*r) (α:=ℝ))
  calc
    _ ≤ a*b*M*((R : ℝ)/((g : ℝ)*r))^2 := by gcongr
    _ = _ := by simp [w,div_eq_mul_inv]; ring

/-- Uniform short two-variable gcd / coprimality decomposition, with the complete
price of the discarded tails. `F` may be any uniformly bounded extension on the
moduli arising after Möbius inversion. -/
theorem truncate {R K : ℕ} (hK : 0 < K) {a b M : ℝ} (ha : 0≤a) (hb : 0≤b) (hM : 0≤M)
    (A B F : ℕ → ℝ) (hA : ∀ m ∈ Icc 1 R, |A m|≤a) (hB : ∀ m ∈ Icc 1 R, |B m|≤b)
    (hF : ∀ m, |F m|≤M) :
    |(∑ m ∈ Icc 1 R, ∑ e ∈ Icc 1 R, A m*B e*F (m.lcm e)) -
      ∑ g ∈ Icc 1 R, ∑ r ∈ Icc 1 R, if g≤K ∧ r≤K then block R g r A B F else 0| ≤
      4*(a*b*M*(R : ℝ)^2)/(K : ℝ) := by
  let S:=Icc 1 R
  let C:=a*b*M*(R : ℝ)^2
  have hC : 0≤C := by dsimp [C]; positivity
  let z (n : ℕ):ℝ:=if K<n then w n else 0
  have hw (n : ℕ) : 0≤w n := by dsimp [w]; positivity
  have he {g r : ℕ} (hg : g∈S) (hr : r∈S) :
      |block R g r A B F - (if g≤K ∧ r≤K then block R g r A B F else 0)| ≤
      C*(z g*w r + w g*z r) := by
    have hbound := bound_block (mem_Icc.mp hg).1 (mem_Icc.mp hr).1 ha hb hM hA hB hF
    change |block R g r A B F| ≤ C*w g*w r at hbound
    simp only [z]
    split_ifs <;> try omega
    all_goals simp only [sub_self,abs_zero,sub_zero,zero_mul,mul_zero,add_zero,zero_add]
    all_goals nlinarith [mul_nonneg (mul_nonneg hC (hw g)) (hw r)]
  have hg : ∑ i ∈ S, w i ≤2 := sq_full R
  have hz : ∑ i ∈ S, z i ≤1/(K : ℝ) := sq_tail hK R
  rw [lcm_expand]
  simp_rw [←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun i hi ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ he hi hj))
  change (∑ g∈S, ∑ r∈S, C*(z g*w r+w g*z r)) ≤ _
  simp only [mul_add,sum_add_distrib, ←mul_assoc, ←Finset.mul_sum]
  simp only [mul_assoc,←Finset.sum_mul,←Finset.mul_sum]
  have hwS : 0≤∑ i∈S, w i := sum_nonneg (fun i _ ↦ hw i)
  have hzS : 0≤∑ i∈S, z i := sum_nonneg (fun i _ ↦ by dsimp [z]; split_ifs <;> positivity [hw i])
  have htz := mul_le_mul hz hg hwS (by positivity)
  rw [show a*(b*(M*(R:ℝ)^2))=C by dsimp [C]; ring]
  rw [div_eq_mul_inv] at htz ⊢
  nlinarith [mul_nonneg hC (sub_nonneg.mpr htz)]
end Erdos970.GcdLayers29
#print axioms Erdos970.GcdLayers29.truncate
