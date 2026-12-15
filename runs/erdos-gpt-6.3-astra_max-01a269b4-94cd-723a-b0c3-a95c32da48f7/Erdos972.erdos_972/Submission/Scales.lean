import Submission.Sparse

/-!
Uniform choice of the parameters of the sparse large sieve. In a range
`Y^a ≤ X ≤ Y^(10a)` one may take `Y` ordinates of height comparable with
`X²`, with the sieve operating very close to the square root of `X`.
-/

noncomputable section
namespace Erdos972.Spectral.Sparse
open Erdos972.Selberg Finset Filter

variable {b X Y P z a j p r A : ℕ}

def eps : ℝ := 1 / 100000000

def hi (a Y : ℕ) : ℝ := (Y:ℝ)^(30*a)

structure Setup (a Y b X : ℕ) : Prop where
  width : 2 ≤ b
  build : ∃ r z P, Frame r b X z P ((Y:ℝ)^10) Y (hi a Y) ∧ z^2 ≤ X ∧
    ∀ K : ℝ, 0 ≤ K → K ≤ Y → bound b X z ((Y:ℝ)^10) Y K ≤ (2+eps)*Real.log b

lemma eps_pos : 0 < eps := by unfold eps; norm_num
lemma eps_le : eps ≤ 1 := by unfold eps; norm_num

lemma Setup.upper (h : Setup a Y b X) {S : Finset ℝ} (h₀ : 0 ∉ S) (hk : #S < Y)
    (g : Good b ((Y:ℝ)^10) (hi a Y) (insert 0 S)) :
    score b X S ≤ (1+2*eps)*(Real.log b)^2 := by
  obtain ⟨_,_,_,hf,_,hu⟩ := h.build
  exact score_margin eps_pos.le eps_le hf g h₀ h.width
    (hu _ (by positivity) (by exact_mod_cast hk))

private lemma main_ratio (hy : 2 ≤ Y) (hb : 1 ≤ b) (hb' : b ≤ Y) (hx : 1 ≤ X)
    (hj : X ≤ Y^(j+1)) (hpa : 1000000000000*p ≤ j) (hp : 0 < p)
    (hz : z = Y^((j-5*p)/2)) :
    Real.log (b*(X:ℝ)) / H z ≤ 2+eps/4 := by
  have hy' : 1 ≤ Y := by omega
  have hz' : 1 ≤ z := hz ▸ Nat.one_le_pow _ _ hy'
  have hn := Real.log_nonneg (by exact_mod_cast hy' : (1:ℝ) ≤ Y)
  have h₁ : Real.log (b*(X:ℝ)) ≤ (j+2:ℝ)*Real.log Y := by
    have hh : Real.log X ≤ Real.log ((Y:ℝ)^(j+1)) :=
      Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hj)
    rw [Real.log_pow,Nat.cast_succ] at hh
    have h := Real.log_le_log (by exact_mod_cast hb : 0 < (b:ℝ))
      (by exact_mod_cast hb' : (b:ℝ) ≤ Y)
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have h₂ : (j:ℝ)+2 ≤ (2+eps/4) * (↑((j-5*p)/2:ℕ):ℝ) := by
    have hx : (j+2)*400000000 ≤ 800000001*((j-5*p)/2) := by omega
    have hx' : (j+2:ℝ)*400000000 ≤ 800000001*(↑((j-5*p)/2:ℕ):ℝ) := by exact_mod_cast hx
    unfold eps; linarith only [hx']
  rw [div_le_iff₀ (H_pos hz')]
  refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ hn).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold eps; positivity)
  refine le_trans ?_ (H_log hz')
  rw [hz,Nat.cast_pow, Real.log_pow]

private lemma error_rate {K : ℝ} (hy : 10000 ≤ Y) (hb : 2 ≤ b)
    (_hk : 0 ≤ K) (hk' : K ≤ Y) (hz : z ≤ Y^Y) :
    8/(Y:ℝ)^10 * K * (Y:ℝ)^3 * H z ≤ eps/4 * Real.log b := by
  have hy' : (10000:ℝ) ≤ Y := by exact_mod_cast hy
  have hy₀ : 0 < (Y:ℝ) := by linarith
  have h₁ : H z ≤ 2 * (Y:ℝ)^2 := by
    have he := H_le (Y^Y)
    rw [Nat.cast_pow,Real.log_pow] at he
    refine ((H_mono hz).trans he).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_self hy₀.le) hy₀.le]
  have h₂ : (1:ℝ)/2 ≤ Real.log b := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hb : (2:ℝ) ≤ b)
    linarith [Real.log_two_gt_d9]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk'
    (show 0 ≤ 8/(Y:ℝ)^10 by positivity)) (by positivity)) h₁ (H_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by unfold eps; positivity))
  unfold eps; field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) hy' 4]

private lemma assemble (hy : 10000 ≤ Y) (hb : 2 ≤ b) (hb' : b ≤ Y)
    (ha : 1000000000000*p ≤ a) (hp : 0 < p) (hr : 30*a+p ≤ p*r)
    (hp' : 10 * 6^(r+1) ≤ p) (hy₁ : 10*a ≤ Y) (hy₂ : (2^(10*a+1))^(2^(10*a+1)) ≤ Y)
    (hy₃ : VDC.threshold (b+1) r ≤ Y) (hx : Y^a ≤ X) (hx' : X ≤ Y^(10*a)) :
    Setup a Y b X := by
  let j := Nat.log Y X
  let z := Y^((j-5*p)/2)
  let P := Y^p
  have hy₀ : 1 < Y := by omega
  have hy' : 0 < (Y:ℝ) := by positivity
  have h₁ : 1 ≤ X := (Nat.one_le_pow _ _ (by omega : 1 ≤ Y)).trans hx
  have ha' : a ≤ j := Nat.le_log_of_pow_le hy₀ hx
  have hz : 0 < z := by unfold z; positivity
  have h₂ : z^2 * P^5 ≤ X := by
    refine le_trans ?_ (Nat.pow_log_le_self Y (Nat.ne_of_gt h₁))
    dsimp only [z,P,j]
    rw [← pow_mul,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    unfold j at ha'
    omega
  have h₃ : z < X := by
    refine lt_of_lt_of_le ?_ (Nat.pow_log_le_self Y (Nat.ne_of_gt h₁))
    exact Nat.pow_lt_pow_right hy₀ (show (j-5*p)/2 < j by omega)
  have h₄ : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have h₅ : z^2 ≤ X := (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ h₄)).trans h₂
  refine ⟨hb,r,z,P,?_,h₅,?_⟩
  · have hl : (P:ℝ)^5 ≤ X / (z:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact_mod_cast h₂
    have hh : 1 ≤ X / (z:ℝ)^2 :=
      (one_le_pow₀ (by exact_mod_cast h₄ : (1:ℝ) ≤ P)).trans hl
    refine ⟨by omega, hz,h₃,?_,?_,?_,hl,?_,range_bound (h₃.le.trans hx') hy₂,by positivity⟩
    · exact (show (16:ℝ) ≤ Y by exact_mod_cast (by omega : 16 ≤ Y)).trans
        (le_self_pow₀ (by exact_mod_cast hy₀.le) (by decide))
    · exact hy₃.trans (le_self_pow₀ (by exact_mod_cast hy₀.le) (by decide))
    · unfold P
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hy₀.le) hp'
    · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hh)
      unfold P hi
      rw [Nat.cast_pow,← pow_add,← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hy₀.le) hr
  intro K hk hk'
  have h₇ : X ≤ Y^(j+1) := (Nat.lt_pow_succ_log_self hy₀ X).le
  have h₈ := main_ratio (by omega : 2 ≤ Y) (by omega : 1 ≤ b) hb' h₁ h₇ (ha.trans ha') hp
    (rfl : z = _)
  have h₉ := error_rate hy hb hk hk' (h₃.le.trans (hx'.trans (Nat.pow_le_pow_right hy₀.le hy₁)))
  have hn := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast (by omega : 1 ≤ b))
  have hz' := H_nonneg z
  refine (mul_le_mul h₈ (add_le_add (le_refl _) h₉) (by positivity)
    (show 0 ≤ 2+eps/4 by unfold eps; positivity)).trans ?_
  unfold eps; linarith only [hn]

private lemma choose_orders (r : ℕ) (hr : 30000000000001 ≤ r) :
    ∃ a p : ℕ, 2 ≤ a ∧ 1000000000000*p ≤ a ∧ 0 < p ∧ 30*a+p ≤ p*r ∧ 10 * 6^(r+1) ≤ p := by
  let p := 10 * 6^(r+1)
  have hp : 0 < p := by unfold p; positivity
  refine ⟨1000000000000*p,p,by omega,le_rfl,hp,?_,le_rfl⟩
  linarith only [Nat.mul_le_mul_left p hr]

theorem scales_uniform : ∃ a : ℕ, 2 ≤ a ∧ ∀ A : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∀ b ∈ Icc 2 A, ∀ X : ℕ, Y^a ≤ X → X ≤ Y^(10*a) → Setup a Y b X := by
  obtain ⟨r,hr,_⟩ := Nat.exists_infinite_primes 30000000000001
  obtain ⟨a,p,ha,hpa,hp,hr',hp'⟩ := choose_orders r hr
  refine ⟨a,ha,?_⟩
  intro A
  rw [eventually_all_finset]
  intro b hb
  obtain ⟨K,hK⟩ := exists_nat_gt (VDC.threshold (b+1) r)
  filter_upwards [eventually_ge_atTop 10000,eventually_ge_atTop b,eventually_ge_atTop (10*a),
    eventually_ge_atTop ((2^(10*a+1))^(2^(10*a+1))),eventually_ge_atTop K] with Y hy hu h₁ h₂ h₃
  exact fun _ hx hx' => assemble hy (mem_Icc.mp hb).1 hu hpa hp hr' hp' h₁ h₂
    (hK.le.trans (by exact_mod_cast h₃)) hx hx'

theorem scales (A : ℕ) : ∃ a : ℕ, 2 ≤ a ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ b ∈ Icc 2 A, ∀ X : ℕ, Y^a ≤ X → X ≤ Y^(10*a) → Setup a Y b X := by
  obtain ⟨a,ha,h⟩ := scales_uniform
  exact ⟨a,ha,h A⟩

lemma Setup.point {t : ℝ} (h : Setup a Y b X) (hy : 3 ≤ Y)
    (ht : 10000 ≤ Real.log b * |t|) (hu : 2*|t| ≤ hi a Y) :
    ‖poly b X t‖ ≤ 72/100 * Real.log b := by
  have hL := Real.log_pos (show (1:ℝ) < b by exact_mod_cast h.width)
  have h₁ : 0 < |t| := pos_of_mul_pos_right (by linarith : 0 < Real.log b * |t|) hL.le
  have hg : ∀ x ∈ insert 0 ({t,-t}:Finset ℝ), ∀ y ∈ insert 0 ({t,-t}:Finset ℝ),
      |x-y| ≤ hi a Y ∧ (x ≠ y → 10000 ≤ Real.log b * |x-y|) := by
    intro x hx y hy'
    by_cases he : x = y
    · simp [he]; linarith
    have hx' : |x-y| ≤ 2*|t| ∧ |t| ≤ |x-y| := by
      simp only [mem_insert,mem_singleton] at hx hy'
      rcases hx with rfl|rfl|rfl <;> rcases hy' with rfl|rfl|rfl <;>
        first | contradiction | (simp only [sub_eq_add_neg,zero_add,neg_neg,neg_zero,add_zero,
          ← two_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]; constructor <;> linarith)
    exact ⟨hx'.1.trans hu,fun _ => ht.trans (mul_le_mul_of_nonneg_left hx'.2 hL.le)⟩
  have ht₀ := abs_pos.mp h₁
  have hd : t ≠ -t := by intro h; exact ht₀ (by linarith)
  have h₂ : poly b X (-t) = (starRingEnd ℂ) (poly b X t) := by
    simp only [poly,map_sum,map_mul,Complex.conj_ofReal,VDC.osc_conj,neg_mul]
  have h₃ : 0 ∉ ({t,-t} : Finset ℝ) := by simp [Ne.symm ht₀,ht₀]
  have hn : #(insert 0 ({t,-t}:Finset ℝ)) ≤ 3 := by
    rw [card_insert_of_notMem h₃,card_insert_of_notMem (by simp [hd]),card_singleton]
  obtain ⟨_,_,_,hf,_,hk⟩ := h.build
  have he := few hf hn h₃ hg h.width ((hk _ (by positivity) (by exact_mod_cast hn.trans hy)).trans
    (mul_le_mul_of_nonneg_right (by unfold eps; norm_num) hL.le))
  rw [score,sum_insert (by simp [hd]), sum_singleton,energy,energy,h₂,Complex.norm_conj] at he
  have h₄ := Real.log_nonneg (by exact_mod_cast Nat.le_of_lt h.width : (1:ℝ) ≤ b)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [he,sq_nonneg (Real.log b)]

end Erdos972.Spectral.Sparse
