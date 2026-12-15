import Submission.Signal
import Submission.Entry

/-! Shifted correlations for two clean divisor weights. -/
noncomputable section
namespace E821.Band
open Finset Real
variable (b : Band) {P M : ℝ} {Z J G Y t l m L B : ℕ}
  {D S D' S' : Finset ℕ} {A A' : ℕ → ℂ}

section
variable (o : b.Room P M Z J G Y t l m L B) (d : b.Basis M Z J G Y t D S A)
include o d

lemma left_field (x y : ℕ) (hx : Z ≤ x) (hy : y ≤ 2*Z) (z : ℕ × ℕ) (hz : z ∈ freq (B^20)) :
    ‖(∑ u ∈ Ico x y, ph z u * b.field l (clip P (jdv D A S)) u) -
       ((y-x:ℕ):ℂ) * b.center D S A z.1‖ ≤ (Z:ℝ)/P^60 := by
  have hQ : ((B^20:ℕ):ℝ) ≤ P := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ (o.htau.pos.trans o.slow) (by decide : 20 ≤ 100)).trans o.fast
  have hp := o.big
  have hp0 : 0 < P := by linarith
  have hv : 0 < Z := o.hZ
  let E := b.merged D t
  let C := b.mixCoef l A
  have ht : ∀ N : ℕ, N ≤ 2*Z → (∑ n ∈ E ∩ Icc 1 N, ‖C n‖) ≤ P*N := by
    intro N hn
    simpa using b.merge_mom o d l (by omega) 1 N (le_refl _) (by decide) _ inter_subset_left
      (show E ∩ Icc 1 N ⊆ Icc 1 (2*N) from Subset.trans inter_subset_right
        (Icc_subset_Icc_right (by omega))) hn
  have hb := long_dv P Z J G (B^20) x y hp o.hG hQ hv hx E S C (b.merge_size o d) d.hs o.hJ ht z hz
  have hc := b.merge_gap o d l (by omega) (2*Z) (by nlinarith)
  have he : ‖(∑ u ∈ Ico x y, ph z u * b.field l (clip P (jdv D A S)) u) -
      ∑ u ∈ Ico x y, ph z u * jdv E C S u‖ ≤ (2*Z:ℕ)/(P:ℝ)^90 := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    simp only [← mul_sub,norm_mul,ph,norm_e,one_mul]
    exact le_trans (sum_le_sum_of_subset_of_nonneg
      (show Ico x y ⊆ Icc 1 (2*Z) by intro n hn; simp only [mem_Ico, mem_Icc] at *; omega)
      (fun _ _ _ => norm_nonneg _)) hc
  have ht' : ‖((y-x:ℕ):ℂ)*jden E C S z.1 - ((y-x:ℕ):ℂ)*b.center D S A z.1‖ ≤ 2*Z*(1/P^99) := by
    rw [← mul_sub,norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast (show y-x ≤ 2*Z by omega))
      (b.merge_density o d l (by omega) hz) (norm_nonneg _) (by positivity)
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    ((add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb ht'))).trans ?_)
  push_cast
  field_simp
  nlinarith [show 2*P^10+1+2*P ≤ P^40 from by
    have h1 : P ≤ P^10 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : 2^3 * P^10 ≤ P^40 := by grow [show 2 ≤ P by linarith]
    linarith]

lemma right_field (i : ℕ) (hi : i ≤ l+m) (R : ℕ) (hr : 1 ≤ R) (hrz : R ≤ Z) (hdeep : b.deep R)
    (z : ℕ × ℕ) (hz : z ∈ freq (B^20)) : (∑ n ∈ Icc (R*Z) (8*(R*Z)),
      ‖sample (rad B R) z (b.field i (clip P (jdv D A S))) n - b.center D S A z.1‖) ≤
        (R:ℝ)*Z/P^60 := by
  obtain ⟨hk,hok⟩ := o.short R hr hrz hdeep
  have hp := o.big
  have hp0 : 0 < P := by linarith
  have hj := o.hJ
  have hv : 0 < Z := o.hZ
  let E := b.merged D t
  let C := b.mixCoef i A
  let V := R*Z
  let K := rad B R
  have hV : 0 < V := Nat.mul_pos hr hv
  have hK : 0 < K := by exact_mod_cast (show 0 < (K:ℝ) by exact lt_of_lt_of_le (by positivity) hk)
  have hk' : K ≤ V :=
    ((Nat.div_le_self _ _).trans (Nat.log2_self_le (Nat.ne_of_gt hr))).trans (Nat.le_mul_of_pos_right _ hv)
  have ht : ∀ N, (∑ n ∈ E ∩ dy N, ‖C n‖^4) ≤ P*N := by
    intro N
    rcases (E ∩ dy N).eq_empty_or_nonempty with he | ⟨e,he⟩
    · rw [he,sum_empty]; positivity
    have hG : 0 < G := by exact_mod_cast (lt_of_lt_of_le (by positivity) o.hG : (0:ℝ) < G)
    have h1 := (b.merge_size o d e (mem_inter.mp he).1).2
    have he' := (mem_Ico.mp (mem_inter.mp he).2).1
    have he'' : e ≤ 8*e*J*G := (Nat.le_mul_of_pos_left _ (by decide : 0<8)).trans
      ((Nat.le_mul_of_pos_right _ hj).trans (Nat.le_mul_of_pos_right _ hG))
    have hsub : E ∩ dy N ⊆ Icc 1 (2*N) := fun n hn => mem_Icc.mpr
      ⟨dy_pos (mem_inter.mp hn).2,(mem_Ico.mp (mem_inter.mp hn).2).2.le⟩
    exact b.merge_mom o d i hi 4 N (by decide) le_rfl _ inter_subset_left hsub (by omega)
  have he := short hok E S C (fun d' h =>
      ⟨(b.merge_size o d _ h).1,(b.merge_size o d _ h).2.trans (Nat.le_mul_of_pos_left _ hr)⟩)
    d.hs (fun j h => (d.hj j h).1) ht K hk hk' z hz
  have hV' : V ≤ Z^2 := by unfold V; rw [pow_two]; gcongr
  let I := Icc V (8*V)
  let f := b.field i (clip P (jdv D A S))
  let g := jdv E C S
  have hD := b.merge_density o d i hi hz
  have h1 : ∑ n ∈ I, ‖sample K z f n - sample K z g n‖ ≤ (16*V:ℕ)/(P:ℝ)^90 :=
    (sample_stable _ _ hV hK hk' _ _ _).trans (b.merge_gap o d i hi _ (by gcongr))
  have hca : (I.card:ℝ) ≤ 8*V := by
    unfold I; exact_mod_cast (show (Icc V (8*V)).card ≤ 8*V by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ ∑ n ∈ I, (‖sample K z f n - sample K z g n‖ +
        (‖sample K z g n - jden E C S z.1‖ + 1/P^99)) := by
      refine sum_le_sum fun n _ => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl ?_)
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl hD)
    _ ≤ (16*V:ℕ)/(P:ℝ)^90 + ((V:ℝ)/P^100 + 8*V*(1/P^99)) := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add h1 (add_le_add he (mul_le_mul_of_nonneg_right hca (by positivity)))
    _ ≤ _ := by
      rw [← Nat.cast_mul R Z]
      change _ ≤ (V:ℝ)/P^60
      push_cast
      field_simp
      nlinarith [show 16*P^10+1+8*P ≤ P^40 from by
        have h1 : P ≤ P^10 := le_self_pow₀ (by linarith) (by norm_num)
        have h2 : 2^5 * P^10 ≤ P^40 := by grow [show 2 ≤ P by linarith]
        linarith]

lemma basis_forecast (d' : b.Basis M Z J G Y t D' S' A') (x y : ℕ) (hx : Z ≤ x) (hy : y ≤ 2*Z) :
    b.Forecast P l m B Z x y (clip P (jdv D A S)) (clip P (jdv D' A' S'))
      (b.center D S A) (b.center D' S' A') := by
  refine ⟨clip_bound _ _,clip_bound _ _,fun n => (o.mark_bound b l (by omega) n).trans (o.B_le b),
    fun z hz => ?_,b.left_field o d x y hx hy,fun i hi => b.right_field o d' (l+i) (by omega)⟩
  rw [center,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((exp_pos _).le.trans b.main_bounds.1)]
  exact (mul_le_of_le_one_left (norm_nonneg _) b.main_bounds.2).trans (b.dens_bd o d' _)

lemma basis_ms (n : ℕ) (hn : n ≤ 16*Z^2) :
    (∑ u ∈ Icc 1 n, ‖clip P (jdv D A S) u‖^2) ≤ n*M^3 := by
  have hM : 0 < M := by linarith [o.mid]
  calc
    _ ≤ ∑ u ∈ Icc 1 n, M^2 * tau u^12 := by
      refine sum_le_sum fun u hu => (pow_le_pow_left₀ (norm_nonneg _)
        ((clip_le ..).trans (d.val b hM.le u (mem_Icc.mp hu).1)) 2).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (o.htau.sum _ hn _ (by decide : 12 ≤ 500)) (sq_nonneg M)).trans_eq
        (by ring)
end

def target (l : ℕ) (D S : Finset ℕ) (A : ℕ → ℂ) := b.field l (jdv D A S)

theorem correlate {ι : Type} [Fintype ι] [DecidableEq ι] {N h : ℕ} {a : ℝ}
    (o : b.Room P M Z J G Y t l m L B) (ok : b.RiskOK ι P l B h Z)
    (ho : b.Pressure ι l m B h Z N (P^4) a) (hm : 0 < m) (hc : l+m ≤ Fintype.card ι)
    (hs : (2:ℝ)^m ≤ P) (hN : 2^N ≤ Z) (hL : Z < 2^L) (hlp : (L:ℝ) ≤ P)
    (d : b.Basis M Z J G Y t D S A) (d' : b.Basis M Z J G Y t D' S' A')
    (x y : ℕ) (hx : Z ≤ x) (hxy : x ≤ y) (hy : y ≤ 2*Z) :
    ‖(∑ u ∈ Ico x y, b.target l D S A u * b.target l D' S' A' (u+h)) -
      ((y-x:ℕ):ℂ) * pole (B^20) h (b.center D S A) (b.center D' S' A')‖ ≤
      (Z:ℝ)/P^40 + ((Z:ℝ)/P^38 + 10000 * (1+Real.log ((2^N*Z:ℕ):ℝ)) * y * ((N:ℝ) * (4*a*M^3))) := by
  have hm0 := zero_le_one.trans o.htau.pos
  have hs' : 4*(2^N*Z) ≤ 16*Z^2 := by nlinarith [Nat.mul_le_mul_right Z hN]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (b.clip_close o _ _ (d.val b hm0) (d'.val b hm0) _ _ _ hx hy ok.hhz) ?_)
  exact b.signal ok ho (b.basis_forecast o d d' x y hx hy) hm hc hs hx hxy hy L hL hlp
    (d.inv b) (d'.inv b) _ (one_le_pow₀ o.htau.pos)
    (fun n hn => b.basis_ms o d n (hn.trans hs')) (fun n hn => b.basis_ms o d' n (hn.trans hs'))
end E821.Band
