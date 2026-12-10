import FormalConjecturesUtil

/-! # Central-binomial test profile for additive convolutions -/

open Filter Finset
open scoped Topology

namespace Erdos66.ArchWeights

/-- Coefficients of `(1-X)^(-1/2)`. -/
noncomputable def a (n : ℕ) : ℝ := n.centralBinom / (4 : ℝ)^n

@[simp] lemma a_zero : a 0 = 1 := by simp [a]
lemma a_pos (n : ℕ) : 0 < a n := by
  have := Nat.centralBinom_pos n
  unfold a
  positivity

lemma a_step (n : ℕ) : (n+1:ℝ)*a (n+1) = ((n:ℝ)+1/2) * a n := by
  have h : (n+1:ℝ) * ↑(Nat.centralBinom (n+1)) = 2*(2*(n:ℝ)+1)*↑(Nat.centralBinom n) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [a, pow_succ, ← mul_div_assoc]
  rw [h]
  field_simp
  ring

lemma a_sq_upper (n : ℕ) : a n ^ 2 * (n+1:ℝ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := a_step n
    have hn : 0 < (n+1:ℝ) := by positivity
    have h' := congrArg (· ^ 2) h
    rw [mul_pow, mul_pow] at h'
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left (a := (n+1:ℝ)^2) _ (by positivity)
    calc
      _ = (n+1+1:ℝ) * ((n+1:ℝ)^2 * a (n+1)^2) := by ring
      _ = _ := by rw [h']
      _ ≤ (n+1:ℝ)^2 * (a n ^ 2 * (n+1:ℝ)) := by
        have hpos : 0 ≤ (a n)^2 := sq_nonneg _
        have hn' : 0 ≤ (n : ℝ) := by positivity
        nlinarith [mul_nonneg hpos (show (0:ℝ) ≤ 3*(n:ℝ)+2 by positivity)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by positivity))

lemma a_le_invSqrt (n : ℕ) : a n ≤ 1 / Real.sqrt (n+1:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)
  have hu := a_sq_upper n
  nlinarith [sq_nonneg (a n * Real.sqrt (n+1:ℝ) - 1), show (a n * Real.sqrt (n+1:ℝ))^2 ≤ 1 by rw [mul_pow, hs]; exact hu]

noncomputable def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, f p.1 * g p.2

lemma conv_score (f g : ℕ → ℝ) (n : ℕ) :
    (n+1:ℝ)*conv f g (n+1) =
    ∑ p ∈ antidiagonal n, ((p.1+1:ℝ)*f (p.1+1)*g p.2 + (p.2+1:ℝ)*g (p.2+1)*f p.1) := by
  rw [conv, Finset.mul_sum]
  calc
    _ = ∑ p ∈ antidiagonal (n+1), ((p.1:ℝ)*f p.1*g p.2 + (p.2:ℝ)*g p.2*f p.1) := by
      refine sum_congr rfl fun p hp ↦ ?_
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hr : (p.1:ℝ)+p.2=n+1 := by exact_mod_cast h
      rw [← hr]; ring
    _ = _ := by
      rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (f := fun p ↦ (p.1:ℝ)*f p.1*g p.2),
        Finset.Nat.sum_antidiagonal_succ' (f := fun p ↦ (p.2:ℝ)*g p.2*f p.1)]
      simp [sum_add_distrib]

lemma conv_aa (n : ℕ) : conv a a n = 1 := by
  induction n with
  | zero => simp [conv]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
    conv_rhs => rhs; rw [← ih]
    rw [conv_score, conv, Finset.mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [a_step, a_step]
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hr : (p.1:ℝ)+p.2=n := by exact_mod_cast h
    rw [← hr]; ring

private noncomputable def b (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ)+1/2)⁻¹

private lemma b_succ (n : ℕ) : b (n+1) = b n + ((n:ℝ)+1/2)⁻¹ := Finset.sum_range_succ _ _
private noncomputable def mark (n : ℕ) := b n * a n

private lemma mark_step (n : ℕ) : (n+1:ℝ)*mark (n+1) = ((n:ℝ)+1/2)*mark n + a n := by
  have hn : (n:ℝ)+1/2 ≠ 0 := by positivity
  calc
    _ = b (n+1) * ((n+1:ℝ)*a (n+1)) := by unfold mark; ring
    _ = _ := by rw [a_step, b_succ, mark]; field_simp

private lemma marked_conv (n : ℕ) : conv mark a n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [conv, mark, b]
  | succ n ih =>
    have hstep : (n+1:ℝ)*conv mark a (n+1) = (n+1:ℝ)*conv mark a n + conv a a n := by
      rw [conv_score, conv, conv, Finset.mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [mark_step, a_step]
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hr : (p.1:ℝ)+p.2=n := by exact_mod_cast h
      rw [← hr]; ring
    apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
    rw [hstep, ih, conv_aa, harmonic_succ]
    push_cast
    field_simp

private lemma conv_comm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  rw [conv, conv, ← Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ g p.1 * f p.2)]
  simp [mul_comm]

private lemma b_shift_upper (n : ℕ) : b (n+1) ≤ harmonic n + (2:ℝ) := by
  induction n with
  | zero => norm_num [b]
  | succ n ih =>
    rw [b_succ, harmonic_succ]; push_cast
    have h' : ((n:ℝ)+1+1/2)⁻¹ ≤ ((n:ℝ)+1)⁻¹ := by
      exact inv_anti₀ (by positivity) (by linarith)
    linarith

private lemma b_upper (n : ℕ) : b n ≤ 3 + Real.log (n+1:ℝ) := by
  cases n with
  | zero => simp [b]
  | succ n =>
    have hb := b_shift_upper n
    have hh := harmonic_le_one_add_log n
    by_cases h : n = 0
    · subst n; norm_num [b]; linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
    have hl : Real.log (n : ℝ) ≤ Real.log (n+1+1:ℝ) := Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith

/-- A slowly varying weighted profile. -/
noncomputable def weight (n : ℕ) : ℝ := a n * Real.sqrt (Real.log (n+1:ℝ))

/-- Both endpoint singularities cost only a bounded additive error. -/
lemma conv_weight_bounds (n : ℕ) :
    Real.log (n+1:ℝ)-6 ≤ conv weight weight n ∧ conv weight weight n ≤ Real.log (n+1:ℝ) := by
  let l (k : ℕ) := Real.log (k+1:ℝ)
  have hl (k : ℕ) : 0 ≤ l k := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hm {i j : ℕ} (h : i ≤ j) : l i ≤ l j := by dsimp [l]; gcongr
  have hlH : l n ≤ harmonic n := by simpa [l] using log_add_one_le_harmonic n
  have H (i j : ℕ) (h : i+j=n) :
      b i+b j-(l n+6) ≤ Real.sqrt (l i)*Real.sqrt (l j) ∧ Real.sqrt (l i)*Real.sqrt (l j) ≤ l n := by
    have hi : i ≤ n := by omega
    have hj : j ≤ n := by omega
    have minle : min (l i) (l j) ≤ Real.sqrt (l i)*Real.sqrt (l j) := by
      rcases le_total (l i) (l j) with hh | hh
      · rw [min_eq_left hh]
        conv_lhs => rw [← Real.mul_self_sqrt (hl i)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _)
      · rw [min_eq_right hh]
        conv_lhs => rw [← Real.mul_self_sqrt (hl j)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _)
    constructor
    · have hiB : b i ≤ 3+l i := b_upper i
      have hjB : b j ≤ 3+l j := b_upper j
      apply le_trans _ minle
      exact le_min (by linarith [hm hj]) (by linarith [hm hi])
    · calc _ ≤ Real.sqrt (l n)*Real.sqrt (l n) := by gcongr <;> exact hm (by omega)
           _ = _ := Real.mul_self_sqrt (hl _)
  change l n-6 ≤ conv weight weight n ∧ conv weight weight n ≤ l n
  constructor
  · calc l n - 6 ≤ harmonic n + (harmonic n : ℝ) - (l n+6)*1 := by linarith
         _ = conv mark a n + conv a mark n -(l n+6)*conv a a n := by
            rw [conv_comm a mark, marked_conv, conv_aa]
         _ ≤ _ := by
           unfold conv
           rw [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
           refine sum_le_sum fun p hp ↦ ?_
           have h := (H _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)).1
           have h' := mul_le_mul_of_nonneg_right h (mul_nonneg (a_pos p.1).le (a_pos p.2).le)
           change b p.1*a p.1*a p.2 + a p.1*(b p.2*a p.2)-(l n+6)*(a p.1*a p.2) ≤ (a p.1*Real.sqrt (l p.1))*(a p.2*Real.sqrt (l p.2))
           linarith only [h']
  · calc conv weight weight n ≤ l n * conv a a n := by
           unfold conv
           rw [Finset.mul_sum]
           refine sum_le_sum fun p hp ↦ ?_
           have h := (H _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)).2
           have h' := mul_le_mul_of_nonneg_right h (mul_nonneg (a_pos p.1).le (a_pos p.2).le)
           change (a p.1 * Real.sqrt (l p.1))*(a p.2 * Real.sqrt (l p.2)) ≤ _
           linarith only [h']
         _ = _ := by rw [conv_aa]; ring

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := mul_nonneg (a_pos _).le (Real.sqrt_nonneg _)

lemma weight_le_one (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  have hlog : Real.log (n+1:ℝ) ≤ n+1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < n+1 by positivity)]
  calc _ ≤ ((1:ℝ)/Real.sqrt (n+1:ℝ)) * Real.sqrt (n+1:ℝ) :=
          mul_le_mul (a_le_invSqrt _) (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _) (by positivity)
       _ = 1 := by field_simp

/-- The expected additive convolution of the test intensities, before rounding to a set. -/
theorem tendsto_conv_weight :
    Tendsto (fun n : ℕ ↦ conv weight weight n / Real.log n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h6 : Tendsto (fun n : ℕ ↦ 1 - 6 / Real.log n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (6:ℝ))).div_atTop ht)
  have h2 : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / Real.log n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := Real.log 2)).div_atTop ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h6 h2
  all_goals filter_upwards [eventually_ge_atTop 2] with n hn
  all_goals have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  all_goals have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  all_goals have hpos := Real.log_pos hn1
  · have hL : Real.log (n:ℝ) ≤ Real.log (n+1:ℝ) := Real.log_le_log hn0 (by linarith)
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
    linarith [(conv_weight_bounds n).1]
  · have hL : Real.log (n+1:ℝ) ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hn0.ne'] at hL
    rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    linarith [(conv_weight_bounds n).2]

lemma a_antitone : Antitone a := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_of_mul_le_mul_left (a := (n+1:ℝ)) _ (by positivity)
  rw [a_step]
  exact mul_le_mul_of_nonneg_right (by linarith) (a_pos _).le

lemma nat_mul_a_mono : Monotone (fun n : ℕ ↦ (n:ℝ) * a n) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [Nat.cast_succ]
  rw [a_step]
  exact mul_le_mul_of_nonneg_right (by linarith) (a_pos _).le

/-- Multiplicative change on a narrow interval is at most its endpoint ratio. -/
lemma weight_local {i j : ℕ} {R : ℝ} (hi : 0 < i) (hij : i ≤ j) (hR : 1 ≤ R)
    (hj : (j:ℝ) ≤ R*i) : weight j ≤ R*weight i ∧ weight i ≤ R*weight j := by
  have hR0 : 0 < R := by linarith
  have hi0 : (0:ℝ) < i := by exact_mod_cast hi
  have hM : Real.log (i+1:ℝ) ≤ Real.log (j+1:ℝ) := by gcongr
  have hL : Real.log (2:ℝ) ≤ Real.log (i+1:ℝ) := by
    apply Real.log_le_log (by norm_num); have : 1 ≤ i := hi; exact_mod_cast (by omega : 2 ≤ i+1)
  have hpos : (1:ℝ)/2 ≤ Real.log (i+1:ℝ) := by linarith [Real.log_two_gt_d9]
  have hbound : Real.log (j+1:ℝ) ≤ (R^2) * Real.log (i+1:ℝ) := by
    have hj' : (j+1:ℝ) ≤ R*(i+1) := by linarith
    have h' := Real.log_le_log (by positivity : 0 < (j+1:ℝ)) hj'
    rw [Real.log_mul hR0.ne' (by positivity)] at h'
    have hs : R^2-1 ≥ 0 := by nlinarith [sq_nonneg (R-1)]
    nlinarith [mul_nonneg hs (sub_nonneg.2 hpos), sq_nonneg (R-1), Real.log_le_sub_one_of_pos hR0]
  have hroot : Real.sqrt (Real.log (j+1:ℝ)) ≤ R*Real.sqrt (Real.log (i+1:ℝ)) := by
    calc _ ≤ Real.sqrt (R^2 * Real.log (i+1:ℝ)) := Real.sqrt_le_sqrt hbound
         _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR0.le]
  have hratio : a i ≤ R*a j := by
    apply le_of_mul_le_mul_left (a := (i:ℝ)) _ hi0
    calc _ ≤ (j : ℝ)*a j := nat_mul_a_mono hij
         _ ≤ (R*i)*a j := mul_le_mul_of_nonneg_right hj (a_pos _).le
         _ = _ := by ring
  constructor
  · unfold weight
    calc _ ≤ a i*(R*Real.sqrt (Real.log (i+1:ℝ))) :=
              mul_le_mul (a_antitone hij) hroot (Real.sqrt_nonneg _) (a_pos _).le
         _ = _ := by ring
  · unfold weight
    calc _ ≤ (R*a j)*Real.sqrt (Real.log (j+1:ℝ)) :=
              mul_le_mul hratio (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _) (mul_nonneg hR0.le (a_pos _).le)
         _ = _ := by ring

lemma partial_a (m : ℕ) : ∑ i ∈ range (m+1), a i = (2*(m:ℝ)+1)*a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    linarith only [a_step m]

lemma partial_weight (m n : ℕ) (hm : m ≤ n) :
    ∑ i ∈ range (m+1), weight i * weight (n-i) ≤
      2 * Real.sqrt (m+1:ℝ) / Real.sqrt ((n-m:ℕ)+1:ℝ) * Real.log (n+1:ℝ) := by
  let L := Real.log (n+1:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpos : 0 < Real.sqrt ((n-m:ℕ)+1:ℝ) := by positivity
  have hposm : 0 < Real.sqrt (m+1:ℝ) := by positivity
  calc _ ≤ ∑ i ∈ range (m+1), a i * (1/Real.sqrt ((n-m:ℕ)+1:ℝ)) * L := by
        apply sum_le_sum
        intro i hi'
        have hi : i ≤ m := by simpa using hi'
        have h := (a_antitone (show n-m ≤ n-i by omega)).trans (a_le_invSqrt _)
        have hw (j : ℕ) (hj : j ≤ n) : Real.sqrt (Real.log (j+1:ℝ)) ≤ Real.sqrt L := by
          apply Real.sqrt_le_sqrt; dsimp [L]; gcongr
        have ht := mul_le_mul (hw i (hi.trans hm)) (hw (n-i) (Nat.sub_le ..))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hL] at ht
        unfold weight
        calc _ = (a i*a (n-i))*(Real.sqrt (Real.log (i+1:ℝ)) * Real.sqrt (Real.log ((n-i:ℕ)+1:ℝ))) := by ring
             _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h (a_pos i).le) ht (by positivity) (mul_nonneg (a_pos _).le (by positivity))
       _ = ((2*(m:ℝ)+1)*a m) * (1/Real.sqrt ((n-m:ℕ)+1:ℝ)) * L := by rw [← sum_mul, ← sum_mul, partial_a]
       _ ≤ _ := by
          have ht : (2*(m:ℝ)+1)*a m ≤ 2*Real.sqrt (m+1:ℝ) := by
            calc _ ≤ (2*(m:ℝ)+1)*(1/Real.sqrt (m+1:ℝ)) := mul_le_mul_of_nonneg_left (a_le_invSqrt m) (by positivity)
                 _ ≤ _ := by
                   rw [mul_one_div, div_le_iff₀ hposm]
                   nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ m+1 by positivity)]
          simpa [L, div_eq_mul_inv] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr hpos.le)) hL

/-- The omitted ordered representations (e.g. from distant older epochs) are those
    with either summand at most a cut. -/
def remote (m n : ℕ) := (antidiagonal n).filter fun p : ℕ × ℕ ↦ p.1 ≤ m ∨ p.2 ≤ m

def center (m n : ℕ) := (antidiagonal n).filter fun p : ℕ × ℕ ↦ ¬(p.1 ≤ m ∨ p.2 ≤ m)

noncomputable def mass (s : Finset (ℕ × ℕ)) := ∑ p ∈ s, weight p.1 * weight p.2

lemma mass_nonneg (s : Finset (ℕ × ℕ)) : 0 ≤ mass s := sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _) (weight_nonneg _)

lemma mass_split (m n : ℕ) : mass (remote m n) + mass (center m n) = conv weight weight n := by
  unfold mass remote center conv; exact sum_filter_add_sum_filter_not ..

lemma mass_remote_le (m n : ℕ) (hm : m ≤ n) :
    mass (remote m n) ≤ 4 * (Real.sqrt (m+1:ℝ) / Real.sqrt ((n-m:ℕ)+1:ℝ)) * Real.log (n+1:ℝ) := by
  let a1 := (antidiagonal n).filter fun p : ℕ × ℕ ↦ p.1 ≤ m
  let a2 := (antidiagonal n).filter fun p : ℕ × ℕ ↦ p.2 ≤ m
  have ha1 : mass a1 = ∑ i ∈ range (m+1), weight i * weight (n-i) := by
    unfold a1 mass
    rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, and_iff_right_iff_imp]
    omega
  have ha2 : mass a2 = mass a1 := by
    unfold a1 a2 mass
    rw [sum_filter, sum_filter, ← Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ if p.1 ≤ m then weight p.1*weight p.2 else 0)]
    simp [mul_comm]
  have hrs : remote m n = a1 ∪ a2 := by ext p; simp [a1, a2, remote]; tauto
  have hub : mass (a1 ∪ a2) ≤ mass a1+mass a2 := by
    have h := sum_union_inter (s₁ := a1) (s₂ := a2) (f := fun p : ℕ × ℕ ↦ weight p.1*weight p.2)
    change mass (a1∪a2)+mass (a1∩a2)=mass a1+mass a2 at h
    linarith [mass_nonneg (a1∩a2)]
  rw [hrs]
  rw [ha2, ha1] at hub
  have h := partial_weight m n hm
  simp only [div_eq_mul_inv] at *
  linarith only [hub, h]

lemma remote_negligible (cut : ℕ → ℕ) (hm : ∀ᶠ n in atTop, cut n ≤ n)
    (ho : Tendsto (fun n ↦ (cut n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ mass (remote (cut n) n)/Real.log n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp ht
  have hsi : Tendsto (fun n : ℕ ↦ (1:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hn : Tendsto (fun n ↦ (cut n:ℝ)/n + 1/n) atTop (𝓝 0) := by simpa using ho.add hsi
  have hd : Tendsto (fun n ↦ 1-(cut n:ℝ)/n+1/n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ho |>.add hsi
  have hr : Tendsto (fun n ↦ ((cut n:ℝ)+1)/((n-cut n:ℕ)+1:ℝ)) atTop (𝓝 0) := by
    have h := hn.div hd (by norm_num : (1:ℝ) ≠ 0)
    simp only [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hm, eventually_ge_atTop 1] with n hm hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp
    rw [Nat.cast_sub hm]
    field_simp
  have hs : Tendsto (fun n ↦ Real.sqrt ((cut n:ℝ)+1)/Real.sqrt ((n-cut n:ℕ)+1:ℝ)) atTop (𝓝 0) := by
    have hh := (Real.continuous_sqrt.tendsto 0).comp hr
    rw [Real.sqrt_zero] at hh
    exact hh.congr fun n ↦ Real.sqrt_div (by positivity) _
  have hlog' : Tendsto (fun n : ℕ ↦ (1+Real.log 2/Real.log n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := Real.log 2)).div_atTop hlog)
  have hub := (hs.const_mul 4).mul hlog'
  simp only [mul_zero, zero_mul] at hub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hub
  all_goals filter_upwards [hm, eventually_ge_atTop 2] with n hm hn
  all_goals have hn1 : 1 < (n:ℝ) := by exact_mod_cast hn
  all_goals have hdpos := Real.log_pos hn1
  · exact div_nonneg (mass_nonneg _) hdpos.le
  · rw [div_le_iff₀ hdpos]
    have hL : Real.log (n+1:ℝ) ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hL
    calc _ ≤ _ := mass_remote_le (cut n) n hm
         _ ≤ 4 * (Real.sqrt ((cut n:ℝ)+1) / Real.sqrt ((n-cut n:ℕ)+1:ℝ)) * (Real.log 2+Real.log n) := by gcongr
         _ = _ := by field_simp; ring

open scoped Classical in
noncomputable def realCount (A : Set ℕ) (s : Finset (ℕ × ℕ)) : ℝ :=
    ∑ p ∈ s, if p.1 ∈ A ∧ p.2 ∈ A then 1 else 0

lemma realCount_split (A : Set ℕ) (m n : ℕ) :
    realCount A (remote m n) + realCount A (center m n) = (AdditiveCombinatorics.sumRep A n : ℝ) := by
  classical
  unfold realCount center remote
  rw [sum_filter_add_sum_filter_not, AdditiveCombinatorics.sumRep_def]
  simp [sum_boole]

/-- Reduction to nearby true counts tracking the deterministic intensity, and negligible
expected and true distant counts. Does not assert that such a set has been rounded. -/
theorem tendsto_of_center (A : Set ℕ) (cut : ℕ → ℕ) (hm : ∀ᶠ n in atTop, cut n ≤ n)
    (ho : Tendsto (fun n ↦ (cut n:ℝ)/n) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ (realCount A (center (cut n) n)-mass (center (cut n) n))/Real.log n) atTop (𝓝 0))
    (hr : Tendsto (fun n ↦ realCount A (remote (cut n) n)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (AdditiveCombinatorics.sumRep A n:ℝ)/Real.log n) atTop (𝓝 1) := by
  have h := tendsto_conv_weight.add hc |>.add hr |>.sub (remote_negligible cut hm ho)
  simp only [add_zero, sub_zero] at h
  refine h.congr fun n ↦ ?_
  rw [← mass_split (cut n) n, ← realCount_split A (cut n) n]
  ring

lemma a_sq_lower {n : ℕ} (hn : n ≠ 0) : 1 ≤ (4 : ℝ)*n*(a n)^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction m with
  | zero => norm_num [a, Nat.centralBinom]
  | succ m ih =>
    set n := m+1
    change 1 ≤ 4*(n:ℝ)*(a n)^2 at ih
    change 1 ≤ 4*((n+1:ℕ):ℝ)*(a (n+1))^2
    have hstep := congrArg (·^2) (a_step n)
    simp only [mul_pow] at hstep
    have hn0 : (0:ℝ) < n+1 := by positivity
    have hs := mul_le_mul_of_nonneg_left ih (show 0≤(n+1:ℝ) by positivity)
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left (a := (n+1:ℝ)) _ hn0
    nlinarith only [sq_nonneg (a n), hs, hstep]

lemma weight_lower {n : ℕ} (hn : n ≠ 0) :
    Real.sqrt (Real.log (n+1:ℝ))/(2*Real.sqrt (n:ℝ)) ≤ weight n := by
  have hn0 : (0:ℝ) < n := by positivity
  have h : 1 ≤ 2*Real.sqrt (n:ℝ)*a n := by
    have hsq : 1 ≤ (2*Real.sqrt (n:ℝ)*a n)^2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hn0.le]; nlinarith only [a_sq_lower hn]
    nlinarith [sq_nonneg (2*Real.sqrt (n:ℝ)*a n-1), mul_nonneg (by positivity : 0 ≤ 2*Real.sqrt (n:ℝ)) (a_pos n).le]
  unfold weight
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (Real.log (n+1:ℝ)))
  linarith only [this]

lemma weight_upper (n : ℕ) : weight n ≤ Real.sqrt (Real.log (n+1:ℝ)) / Real.sqrt (n+1:ℝ) := by
  unfold weight
  simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right (a_le_invSqrt n) (Real.sqrt_nonneg (Real.log (n+1:ℝ)))

end Erdos66.ArchWeights
