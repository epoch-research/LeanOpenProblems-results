import FormalConjecturesUtil

/-! A positive model with logarithmic self-convolution. -/
namespace Erdos66.Kernel
open Filter Finset AdditiveCombinatorics
open scoped Topology BigOperators
noncomputable section

/-- A discrete square-root of the constant convolution sequence. -/
def w : ℕ → ℝ
  | 0 => 1
  | n+1 => ((n : ℝ) + 1/2) / (n + 1) * w n

def d : ℕ → ℝ
  | 0 => 0
  | n+1 => d n + ((n : ℝ) + 1/2)⁻¹

def e (n : ℕ) : ℝ := w n * d n

def model (n : ℕ) : ℝ := w n * Real.sqrt (d n) / 2

theorem w_rec (n : ℕ) : ((n:ℝ)+1) * w (n+1) = (n+1/2) * w n := by
  rw [w]; field_simp

private theorem e_rec (n : ℕ) : ((n:ℝ)+1) * e (n+1) = (n+1/2) * e n + w n := by
  simp only [e, d, ← mul_assoc, w_rec]; field_simp

theorem w_nonneg (n : ℕ) : 0 ≤ w n := by
  induction n with
  | zero => simp [w]
  | succ n h => rw [w]; positivity

theorem d_nonneg (n : ℕ) : 0 ≤ d n := by
  induction n with
  | zero => simp [d]
  | succ n h => rw [d]; positivity

theorem d_mono : Monotone d := monotone_nat_of_le_succ fun n ↦ by
  change d n ≤ d n + _; apply le_add_of_nonneg_right; positivity

theorem w_small (n : ℕ) : (n+1 : ℝ) * (w n)^2 ≤ 1 := by
  induction n with
  | zero => norm_num [w]
  | succ n ih =>
    have h : ((n:ℝ)+2) * (n+1/2)^2 ≤ (n+1)^3 := by nlinarith [sq_nonneg (n:ℝ)]
    rw [w]; push_cast
    apply (le_trans _ ih)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (w n))]

private theorem d_small (n : ℕ) : d n ≤ 2 * n := by
  induction n with
  | zero => simp [d]
  | succ n h =>
    rw [d]; push_cast
    have hi : ((n:ℝ)+1/2)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    linarith

theorem d_le (n : ℕ) : d n ≤ (harmonic n:ℝ) + 2 - 2 / (n+1) := by
  induction n with
  | zero => norm_num [d, harmonic_zero]
  | succ n h =>
    rw [d, harmonic_succ]; push_cast
    have aux : ((n:ℝ)+1/2)⁻¹ + 2/(n+2) ≤ ((n:ℝ)+1)⁻¹ + 2/(n+1) := by
      field_simp
      nlinarith
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    linarith

-- A product-rule identity, with the two boundary summands killed by their coefficients.
private theorem prod_rule (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ((n:ℝ)+1) * ∑ p ∈ antidiagonal (n+1), f p.1 p.2 =
      ∑ p ∈ antidiagonal n,
        (((p.1 : ℝ)+1) * f (p.1+1) p.2 + ((p.2 : ℝ)+1) * f p.1 (p.2+1)) := by
  rw [mul_sum]
  trans ∑ p ∈ antidiagonal (n+1), ((p.1 : ℝ) * f p.1 p.2 + (p.2 : ℝ) * f p.1 p.2)
  · apply sum_congr rfl
    intro p hp
    have h : (p.1:ℝ) + p.2 = n+1 := by exact_mod_cast mem_antidiagonal.mp hp
    rw [← h, add_mul]
  rw [sum_add_distrib, sum_add_distrib, Finset.Nat.sum_antidiagonal_succ
    (f := fun p => (p.1:ℝ)*f p.1 p.2), Finset.Nat.sum_antidiagonal_succ'
    (f := fun p => (p.2:ℝ)*f p.1 p.2)]
  simp

theorem sq_w (n : ℕ) : (w ∗ w) n = 1 := by
  induction n with
  | zero => simp [sumConv, w]
  | succ n h =>
    have id := prod_rule (fun a b => w a * w b) n
    change _ * (w ∗ w) (n+1) = _ at id
    have id' : ((n:ℝ)+1) * (w ∗ w) (n+1) = (n+1) * (w ∗ w) n := by
      rw [id, sumConv, mul_sum]
      apply sum_congr rfl
      intro p hp
      have h : (p.1:ℝ) + p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
      rw [← mul_assoc, w_rec,
         show ((p.2:ℝ)+1) * (w p.1*w (p.2+1)) = w p.1 * (((p.2:ℝ)+1)*w (p.2+1)) by ring, w_rec]
      rw [← h]; ring
    rw [h] at id'; apply (mul_left_cancel₀ (a := (n:ℝ)+1) (by positivity)) id'

theorem conv_ew (n : ℕ) : (e ∗ w) n = (harmonic n:ℝ) := by
  induction n with
  | zero => simp [sumConv, w, e, d, harmonic_zero]
  | succ n h =>
    have id := prod_rule (fun a b => e a * w b) n
    change _ * (e ∗ w) (n+1) = _ at id
    have id' : ((n:ℝ)+1) * (e ∗ w) (n+1) = (n+1) * (e ∗ w) n + (w ∗ w) n := by
      rw [id, sumConv, sumConv, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have h : (p.1:ℝ) + p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
      rw [← mul_assoc, e_rec,
         show ((p.2:ℝ)+1) * (e p.1*w (p.2+1)) = e p.1 * (((p.2:ℝ)+1)*w (p.2+1)) by ring, w_rec]
      rw [← h]; ring
    rw [h, sq_w] at id'; rw [harmonic_succ]; push_cast
    field_simp; linarith

private theorem conv_comm' (f g : ℕ → ℝ) (n : ℕ) : (f ∗ g) n = (g ∗ f) n := by
  unfold sumConv
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p => f p.1 * g p.2)]
  simp [mul_comm]

theorem model_nonneg (n : ℕ) : 0 ≤ model n := by
  exact div_nonneg (mul_nonneg (w_nonneg n) (Real.sqrt_nonneg _)) (by norm_num)

theorem model_le_one (n : ℕ) : model n ≤ 1 := by
  have hn := w_small n
  have hd := mul_le_mul_of_nonneg_right (d_small n) (sq_nonneg (w n))
  have heq : (w n * Real.sqrt (d n))^2 = (w n)^2 * d n := by
    rw [mul_pow, Real.sq_sqrt (d_nonneg n)]
  change w n * Real.sqrt (d n) / 2 ≤ 1
  nlinarith [sq_nonneg (w n)]

private theorem sqrt_mult_bounds {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    d i + d j - d n ≤ Real.sqrt (d i) * Real.sqrt (d j) ∧
      Real.sqrt (d i) * Real.sqrt (d j) ≤ d n := by
  have hi' := d_mono hi
  have hj' := d_mono hj
  constructor
  · rcases le_total (d i) (d j) with le|le
    · have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg (d i))
      rw [Real.mul_self_sqrt (d_nonneg i)] at h
      linarith
    · have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg (d j))
      rw [Real.mul_self_sqrt (d_nonneg j)] at h
      linarith
  · calc _ ≤ Real.sqrt (d n) * Real.sqrt (d n) := by gcongr
         _ = d n := Real.mul_self_sqrt (d_nonneg n)

private theorem model_bounds' (n : ℕ) :
    (e ∗ w) n + (w ∗ e) n - (w ∗ w) n * d n ≤ 4 * (model ∗ model) n ∧
      4 * (model ∗ model) n ≤ (w ∗ w) n * d n := by
  simp only [sumConv, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply sum_le_sum <;> intro p hp
  all_goals
    have hmem : p.1 + p.2 = n := mem_antidiagonal.mp hp
    have hs := sqrt_mult_bounds (i := p.1) (j := p.2) (n := n) (by omega) (by omega)
    have hw := mul_nonneg (w_nonneg p.1) (w_nonneg p.2)
    dsimp [e, model]
  · nlinarith [mul_le_mul_of_nonneg_left hs.1 hw]
  · nlinarith [mul_le_mul_of_nonneg_left hs.2 hw]

/-- The model has absolutely bounded error from logarithmic representation growth. -/
theorem model_bounds (n : ℕ) :
    Real.log n - 2 ≤ 4 * (model ∗ model) n ∧
      4 * (model ∗ model) n ≤ Real.log n + 3 := by
  have h := model_bounds' n
  rw [conv_comm' w e, conv_ew, sq_w, one_mul] at h
  have h' := d_le n
  have lo : Real.log n ≤ harmonic n := by
    simpa only [Nat.floor_natCast] using log_le_harmonic_floor (n:ℝ) (Nat.cast_nonneg n)
  have hi := harmonic_le_one_add_log n
  have hx : 0 ≤ 2/((n:ℝ)+1) := by positivity
  constructor <;> linarith [h.1,h.2]

/-- Any `o(log n)` uniform rounding of this model settles the proposed existence. -/
theorem model_limit : Tendsto (fun n : ℕ => (model ∗ model) n / Real.log n)
    atTop (𝓝 (1/4 : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => 1/4 - (1/2:ℝ)/Real.log (n:ℝ))
    (h := fun n : ℕ => 1/4 + (3/4:ℝ)/Real.log (n:ℝ))
  · simpa using (tendsto_const_nhds (x := (1/4:ℝ))).sub (ht.const_div_atTop (1/2))
  · simpa using (tendsto_const_nhds (x := (1/4:ℝ))).add (ht.const_div_atTop (3/4))
  all_goals
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    have hb := model_bounds n
    field_simp
    linarith [hb.1, hb.2]

theorem model_tendsto_zero : Tendsto model atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => Real.log (n:ℝ) / (↑n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_id, pow_one, one_mul] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => (model n)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (g := fun n : ℕ => (3:ℝ)/((n:ℝ)+1)+Real.log n/(n+1))
    · intro n
      rw [← add_div, le_div_iff₀ (by positivity)]
      have hs : (model n)^2 = ((w n)^2 * d n) / 4 := by
        simp only [model,div_pow,mul_pow,Real.sq_sqrt (d_nonneg _)]; ring
      have hsmall := mul_le_mul_of_nonneg_right (w_small n) (d_nonneg n)
      have hd := d_le n; have hharm := harmonic_le_one_add_log n
      have hx : 0 ≤ 2/((n:ℝ)+1) := by positivity
      rw [hs]; nlinarith [d_nonneg n]
    · simpa using (hn.const_div_atTop 3).add h₀
  convert! Real.continuous_sqrt.continuousAt.tendsto.comp h' using 1
  · ext n; simp [Real.sqrt_sq (model_nonneg _)]
  · simp

end
end Erdos66.Kernel

/-! # Analytic interval-to-pointwise glue for the logarithmic basis problem -/
namespace Erdos66.Glue
open Finset Real Filter AdditiveCombinatorics
open scoped Topology BigOperators
noncomputable section

/-- A signed prefix discrepancy bound survives weighting by the product of a
nonincreasing and a nondecreasing weight. All hypotheses are local to this run. -/
theorem abelProduct (m : ℕ) (d a b : ℕ → ℝ) (A B E : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hp : ∀ j ≤ m, |∑ i ∈ range j, d i| ≤ E)
    (ha : ∀ i < m, a i ∈ Set.Icc 0 A) (hb : ∀ i < m, b i ∈ Set.Icc 0 B)
    (ha' : ∀ i, i + 1 < m → a (i+1) ≤ a i) (hb' : ∀ i, i + 1 < m → b i ≤ b (i+1)) :
    |∑ i ∈ range m, (a i * b i) * d i| ≤ 3*A*B*E := by
  rcases m with _|k
  · simp; positivity
  let z i := ∑ j ∈ range i, d j
  have hmain : ∀ i < k, |a (i+1)*b (i+1)-a i*b i| ≤ (a i-a (i+1))*B+(b (i+1)-b i)*A := by
    intro i hi
    have hei := ha' i (by omega); have hej := hb' i (by omega)
    have h₁ := ha i (by omega); have h₂ := ha (i+1) (by omega)
    have h₃ := hb i (by omega); have h₄ := hb (i+1) (by omega)
    have hab := mul_nonneg (sub_nonneg.mpr hei) (sub_nonneg.mpr h₃.2)
    have hba := mul_nonneg (sub_nonneg.mpr hej) (sub_nonneg.mpr h₂.2)
    apply abs_le.mpr; constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hei) h₃.1, mul_nonneg (sub_nonneg.mpr hej) h₂.1]
  have hvar : ∑ i ∈ range k, |a (i+1)*b (i+1) - a i*b i| ≤ 2*A*B := by
    calc _ ≤ ∑ i ∈ range k, ((a i-a (i+1))*B + (b (i+1)-b i)*A) := sum_le_sum (fun _ h => hmain _ (mem_range.mp h))
         _ = (a 0-a k)*B + (b k-b 0)*A := by
           rw [sum_add_distrib,←sum_mul,←sum_mul, sum_range_sub', sum_range_sub]
         _ ≤ _ := by
           nlinarith [mul_nonneg (ha k (by omega)).1 hB, mul_nonneg (hb 0 (by omega)).1 hA,
             mul_le_mul_of_nonneg_right (ha 0 (by omega)).2 hB,
             mul_le_mul_of_nonneg_right (hb k (by omega)).2 hA]
  have hparts := Finset.sum_range_by_parts (fun i => a i*b i) d (k+1)
  simp only [add_tsub_cancel_right,smul_eq_mul] at hparts
  have hold := mul_le_mul_of_nonneg_right (mul_le_mul (ha k (by omega)).2 (hb k (by omega)).2 (hb k (by omega)).1 hA) hE
  have hk : |a k*b k * z (k+1)| ≤ A*B*E := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (ha k (by omega)).1 (hb k (by omega)).1)]
    exact (mul_le_mul_of_nonneg_left (hp (k+1) le_rfl) (mul_nonneg (ha k (by omega)).1 (hb k (by omega)).1)).trans hold
  have htail : |∑ i ∈ range k, (a (i+1)*b (i+1)-a i*b i) * z (i+1)| ≤ 2*A*B*E := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    simp only [abs_mul]
    calc _ ≤ ∑ i ∈ range k, |a (i+1)*b (i+1)-a i*b i| * E := sum_le_sum (fun i hi =>
           mul_le_mul_of_nonneg_left (hp (i+1) (by have := mem_range.mp hi; omega)) (abs_nonneg _))
         _ ≤ _ := by rw [←sum_mul]; gcongr
  rw [hparts]
  exact (abs_sub ..).trans (by linarith [hk,htail])

open Kernel

theorem w_anti : Antitone w := antitone_nat_of_succ_le fun n => by
  rw [w]
  exact mul_le_of_le_one_left (w_nonneg n) ((div_le_one (by positivity)).mpr (by linarith))

theorem w_sum (m : ℕ) : ∑ i ∈ range m, w i = 2*m*w m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]; push_cast
    linarith [w_rec m]

theorem model_sq (i : ℕ) : (model i)^2 = (w i)^2*d i/4 := by
  simp only [model,div_pow,mul_pow,Real.sq_sqrt (d_nonneg _)]
  ring

/-- Uniform upper bound valid from positive arguments (below 1 freezing may cost finite errors). -/
theorem model_sq_cap (m i n : ℕ) (hmi : m ≤ i) (hin : i ≤ n) :
    (model i)^2 * ((m:ℝ)+1) ≤ d n/4 := by
  rw [model_sq]
  have h₀ : (m:ℝ) + 1 ≤ i+1 := by exact_mod_cast Nat.succ_le_succ hmi
  have h₁ := (mul_le_mul_of_nonneg_right h₀ (sq_nonneg (w i))).trans (w_small i)
  nlinarith [mul_le_mul_of_nonneg_right h₁ (d_nonneg i), d_mono hin]

theorem model_anti_step (n : ℕ) (hn : 0 < n) : model (n+1) ≤ model n := by
  apply (sq_le_sq₀ (model_nonneg _) (model_nonneg _)).mp
  rw [model_sq,model_sq,w,d]
  have hdn : 1 ≤ d n := by
    have := d_mono (show 1 ≤ n by omega)
    norm_num [d] at this; linarith
  have hdom : ((n:ℝ)+1/2)^2 * (d n + ((n:ℝ)+1/2)⁻¹) ≤ ((n:ℝ)+1)^2 * d n := by
    field_simp
    have hpoly : 0 ≤ ((n:ℝ)+1/2) * (n+3/4) := by positivity
    nlinarith [mul_nonneg hpoly (sub_nonneg.mpr hdn)]
  field_simp at hdom ⊢
  nlinarith [mul_le_mul_of_nonneg_right hdom (sq_nonneg (w n))]

theorem model_anti {m i : ℕ} (hm : 0 < m) (hmi : m ≤ i) : model i ≤ model m := by
  induction i, hmi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (model_anti_step _ (lt_of_lt_of_le hm hi)).trans ih

theorem nat_mul_model_mono : Monotone (fun i : ℕ => (i:ℝ)*model i) :=
  monotone_nat_of_le_succ fun n => by
    have hx : (n:ℝ)*w n ≤ ((n:ℝ)+1)*w (n+1) := by rw [w_rec]; nlinarith [w_nonneg n]
    have hd := Real.sqrt_le_sqrt (d_mono (Nat.le_succ n))
    have hnon : 0 ≤ ((n:ℝ)+1)*w (n+1) := by have := w_nonneg (n+1); positivity
    have := mul_le_mul hx hd (Real.sqrt_nonneg _) hnon
    simp only [model,Nat.cast_add,Nat.cast_one]
    linarith

/-- Using the lower endpoint of a smooth cell inflates the model by at most the relative width. -/
theorem freeze {a t : ℕ} {s : ℝ} (ht : 0 < t) (hta : t ≤ a) (hw : (a:ℝ) ≤ (1+s)*t) :
    model a ≤ model t ∧ model t ≤ (1+s)*model a := by
  refine ⟨model_anti ht hta, ?_⟩
  have h := nat_mul_model_mono hta
  have h' := mul_le_mul_of_nonneg_right hw (model_nonneg a)
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  dsimp only at h
  exact ((mul_le_mul_iff_right₀ ht').mp <| show (t:ℝ)*model t ≤ t*((1+s)*model a) by nlinarith)

/-- Signed interval discrepancy after weighting by the logarithmic profile. -/
theorem run {m n l s : ℕ} (hm : 0 < m) (hml : m ≤ l) (hrs : l+s+m ≤ n+1)
    (f : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E) (hp : ∀ j ≤ s, |∑ i ∈ range j, f (l+i)| ≤ E) :
    |∑ i ∈ range s, (model (l+i) * model (n-(l+i))) * f (l+i)| ≤
      3 * E * d n / (4*((m:ℝ)+1)) := by
  by_cases hs : s = 0
  · subst s; simp; have := d_nonneg n; positivity
  have hmn : m ≤ n := by omega
  have h := abelProduct s (fun i => f (l+i)) (fun i => model (l+i)) (fun i => model (n-(l+i)))
    (model m) (model m) E (model_nonneg _) (model_nonneg _) hE hp
    (fun i hi => ⟨model_nonneg _,model_anti hm (by omega)⟩)
    (fun i hi => ⟨model_nonneg _,model_anti hm (by omega)⟩)
    (fun i hi => model_anti (by omega) (by omega)) (fun i hi => model_anti (by omega) (by omega))
  refine h.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  have hcap := model_sq_cap m m n le_rfl hmn
  nlinarith [mul_le_mul_of_nonneg_right hcap hE]

def product (n i : ℕ) : ℝ := model i * model (n-i)

private theorem product_cap {n m i : ℕ} (hm : m ≤ n) (hi : i < m) :
    product n i ≤ (d n * w (n-m)/4) * w i := by
  have hx : Real.sqrt (d i)*Real.sqrt (d (n-i)) ≤ d n := by
    rw [←Real.mul_self_sqrt (d_nonneg n)]
    exact mul_le_mul (Real.sqrt_le_sqrt (d_mono (show i ≤ n by omega)))
      (Real.sqrt_le_sqrt (d_mono (Nat.sub_le ..))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hy := mul_le_mul_of_nonneg_left hx (w_nonneg (n-i))
  have hz := mul_le_mul_of_nonneg_right (w_anti (show n-m ≤ n-i by omega)) (d_nonneg n)
  have hg := mul_le_mul_of_nonneg_left (hy.trans hz) (w_nonneg i)
  dsimp [product,model]; linarith

/-- Square root tail estimate from the exact sum of the unscaled weights. -/
theorem idealTail {n m : ℕ} (hm : m ≤ n) :
    ∑ i ∈ range m, product n i ≤ d n/2 * Real.sqrt ((m:ℝ) / (↑(n-m)+1)) := by
  have hsum := Finset.sum_le_sum (s := range m) (fun i hi => product_cap hm (mem_range.mp hi))
  rw [← mul_sum, w_sum] at hsum
  have hw : (m:ℝ)*w m*w (n-m) ≤ Real.sqrt ((m:ℝ)/(↑(n-m)+1)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have h₁ : (m:ℝ)*(w m)^2 ≤ 1 := by nlinarith [w_small m,sq_nonneg (w m)]
    have h₂ := w_small (n-m)
    have h₃ := mul_le_mul h₁ h₂ (show 0 ≤ ((n-m:ℕ)+1:ℝ)*(w (n-m))^2 by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) m)]
  exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hw (d_nonneg n)])

def window (n m : ℕ) := Ico m (n+1-m)

theorem full_split {n m : ℕ} (hm : 2*m ≤ n+1) :
    (model ∗ model) n = ∑ i ∈ window n m, product n i + 2*∑ i ∈ range m, product n i := by
  have hs := Finset.sum_range_add_sum_Ico (product n) (show m ≤ n+1-m by omega)
  have hs' := Finset.sum_range_add_sum_Ico (product n) (show n+1-m ≤ n+1 by omega)
  have hflip : ∑ i ∈ Ico (n+1-m) (n+1), product n i = ∑ i ∈ range m, product n i := by
    calc _ = ∑ i ∈ Ico (n+1-m) (n+1), product n (n-i) := by
           apply sum_congr rfl; intro i hi
           obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
           simp only [product,show n-(n-i)=i by omega, mul_comm]
         _ = _ := by
           rw [sum_Ico_reflect _ _ le_rfl, tsub_self, show n+1-(n+1-m) = m by omega, Nat.Ico_zero_eq_range]
  rw [hflip] at hs'
  rw [sumConv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => model a * model b) n]
  change ∑ i ∈ range (n+1), product n i = _
  unfold window; linarith

/-- A central interval split according to membership of each argument in stage `<p` or `≥p`.
`false` denotes the later stage and `true` the earlier stage. -/
def start (n m p : ℕ) (u v : Bool) : ℕ := max m (max (if u then 0 else p) (if v then n+1-p else 0))
def stop (n m p : ℕ) (u v : Bool) : ℕ := min (n+1-m) (min (if u then p else n+1) (if v then n+1 else n+1-p))
def piece (n m p : ℕ) (u v : Bool) := Ico (start n m p u v) (stop n m p u v)

private theorem bool_sums (u v : ℕ → Bool) (s : Finset ℕ) (F : ℕ → ℝ) :
    ∑ b : Bool, ∑ c : Bool, ∑ a ∈ s.filter (fun a => u a = b ∧ v a = c), F a = ∑ a ∈ s, F a := by
  simp only [sum_filter]
  rw [sum_comm]
  conv_lhs => arg 2; ext b; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro a _
  simp [ite_and]

private theorem piece_eq (n m p : ℕ) (hp : 0 < p) (u v : Bool) :
    piece n m p u v = (window n m).filter (fun a => decide (a < p) = u ∧ decide (n-a < p) = v) := by
  ext a; cases u <;> cases v <;> simp [piece,window,start,stop] <;> omega

theorem sumPieces {n m p : ℕ} (hp : 0 < p) (F : ℕ → ℝ) :
    ∑ u : Bool, ∑ v : Bool, ∑ a ∈ piece n m p u v, F a = ∑ a ∈ window n m, F a := by
  simp_rw [piece_eq n m p hp]
  apply bool_sums

theorem product_nonneg (n a : ℕ) : 0 ≤ product n a := mul_nonneg (model_nonneg _) (model_nonneg _)

/-- A raw periodic row has an almost constant average `σ` on each of the four near stage pairs.
The conclusion controls the whole near contribution, losing only kernel tails and periodic cutoffs.
A heavy-row penalty can take `σ=0`. All constants use the full *ordered* convolution. -/
theorem near_error {n m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hwin : 2*m ≤ n+1)
    {σ ε E : ℝ} (hε : 0 ≤ ε) (hE : 0 ≤ E) (f : ℕ → ℝ)
    (havg : ∀ u v : Bool, ∃ T : ℝ, |T-σ| ≤ ε ∧ ∀ j ∈ Finset.Icc (start n m p u v) (stop n m p u v),
       |∑ i ∈ Ico (start n m p u v) j, (f i-T)| ≤ E) :
    |∑ i ∈ window n m, product n i * f i - σ*(model ∗ model) n| ≤
       12*E*d n / (4*((m:ℝ)+1)) + ε*(model ∗ model) n + |σ| *d n*Real.sqrt ((m:ℝ)/(↑(n-m)+1)) := by
  let W := ∑ i ∈ window n m, product n i
  let R := ∑ i ∈ range m, product n i
  let err := 3*E*d n / (4*((m:ℝ)+1))
  have herr : 0 ≤ err := by dsimp [err]; have := d_nonneg n; positivity
  have hT (u v : Bool) : |∑ i ∈ piece n m p u v, product n i * (f i-σ)| ≤
      err + ε * ∑ i ∈ piece n m p u v, product n i := by
    obtain ⟨T,hT,hs⟩ := havg u v
    let lo := start n m p u v; let hi := stop n m p u v
    by_cases he : hi ≤ lo
    · have : piece n m p u v = ∅ := Ico_eq_empty_of_le he
      simpa [this] using herr
    have hlo : m ≤ lo := by dsimp [lo,start]; apply le_max_left
    have hhi : hi ≤ n+1-m := by dsimp [hi,stop]; apply min_le_left
    have hr := run (n := n) (m := m) (l := lo) (s := hi-lo) hm hlo (by omega) (fun i => f i-T) hE
      (fun j hj => by simpa only [lo,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] using
        (hs (lo+j) (mem_Icc.mpr (show lo ≤ lo+j ∧ lo+j ≤ hi by omega))))
    change |∑ i ∈ range (hi-lo), product n (lo+i) * (f (lo+i)-T)| ≤ err at hr
    rw [←sum_Ico_eq_sum_range (fun i => product n i * (f i-T)) lo hi] at hr
    have hid : ∑ i ∈ piece n m p u v, product n i * (f i-σ) =
        ∑ i ∈ Ico lo hi, product n i * (f i-T) + (T-σ)*∑ i ∈ Ico lo hi, product n i := by
      rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
    rw [hid]
    refine (abs_add_le ..).trans (add_le_add hr ?_)
    have hW' : 0 ≤ ∑ i ∈ Ico lo hi, product n i := sum_nonneg (fun _ _ => product_nonneg ..)
    rw [abs_mul,abs_of_nonneg hW']; exact mul_le_mul_of_nonneg_right hT hW'
  have hh := abs_sum_le_sum_abs (fun u : Bool => ∑ v : Bool, ∑ i ∈ piece n m p u v,
      product n i * (f i-σ)) univ
  have hw : |∑ i ∈ window n m, product n i*(f i-σ)| ≤ 4*err+ε*W := by
    rw [←sumPieces hp]
    refine hh.trans ((sum_le_sum (fun u _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun v _ => hT u v)))).trans ?_)
    simp only [sum_add_distrib,←mul_sum, sum_const, card_univ,Fintype.card_bool, nsmul_eq_mul]
    rw [sumPieces hp]; dsimp only [W]; norm_num; ring_nf; rfl
  have hw0 : 0 ≤ W := sum_nonneg (fun _ _ => product_nonneg ..)
  have hr0 : 0 ≤ R := sum_nonneg (fun _ _ => product_nonneg ..)
  have hsp : (model ∗ model) n = W + 2*R := full_split hwin
  rw [show ∑ i ∈ window n m, product n i*(f i-σ) = ∑ i ∈ window n m, product n i*f i - σ*W by
    dsimp only [W]; rw [mul_sum, ←sum_sub_distrib]; apply sum_congr rfl; intro i _; ring] at hw
  have heq : ∑ i ∈ window n m, product n i*f i - σ*(model ∗ model) n =
      (∑ i ∈ window n m, product n i*f i - σ*W) - (σ*(2*R)) := by rw [hsp]; ring
  rw [heq]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*R by positivity)]
  have hsum : 2*R ≤ d n*Real.sqrt ((m:ℝ)/(↑(n-m)+1)) := by have := idealTail (show m ≤ n by omega); dsimp only [R]; linarith
  have hh := add_le_add hw (mul_le_mul_of_nonneg_left hsum (abs_nonneg σ))
  refine hh.trans ?_
  have : ε*W ≤ ε*(model ∗ model) n := mul_le_mul_of_nonneg_left (by linarith) hε
  dsimp [err]; simp only [div_eq_mul_inv]; linarith only [this]

/-- Ratio limit of the central expected row. Only unweighted prefix estimates,
cutoff-scale separation, and vanishing relative periodic bias are needed. -/
theorem near_limit (m p : ℕ → ℕ) (E ε : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (σ : ℝ)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 0))
    (hE : Tendsto (fun n => E n/((m n:ℝ)+1)) atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hrows : ∀ᶠ n in atTop, 0 < m n ∧ 0 < p n ∧ 0 ≤ ε n ∧ 0 ≤ E n ∧
       ∀ u v : Bool, ∃ T : ℝ, |T-σ| ≤ ε n ∧ ∀ j ∈ Finset.Icc (start n (m n) (p n) u v) (stop n (m n) (p n) u v),
       |∑ i ∈ Ico (start n (m n) (p n) u v) j, (f n i-T)| ≤ E n) :
    Tendsto (fun n => (∑ i ∈ window n (m n), product n i * f n i) / Real.log n) atTop (𝓝 (σ/4)) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let η (n : ℕ) := 6*(E n/((m n:ℝ)+1)) + ε n*((model ∗ model) n/Real.log n) +
      (2*|σ|) * Real.sqrt (2*((m n:ℝ)/n))
  have hη : Tendsto η atTop (𝓝 0) := by
    dsimp only [η]
    have hsmall := (Real.continuous_sqrt.tendsto _).comp (hm.const_mul 2)
    simpa [Function.comp_def] using ((hE.const_mul 6).add (hε.mul model_limit)).add (hsmall.const_mul (2*|σ|))
  let x (n : ℕ) := (∑ i ∈ window n (m n), product n i * f n i)/Real.log n - σ*((model ∗ model) n/Real.log n)
  have hx : Tendsto x atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := η) _ hη
    filter_upwards [hrows,ht.eventually_ge_atTop 3,eventually_ge_atTop 2,hm.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hv hlog hn hmn
    obtain ⟨hm',hp',hε',hE',havg⟩ := hv
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hhalf : 2*m n ≤ n := by
      have := (div_le_iff₀ hn').mp hmn; exact_mod_cast (show (2:ℝ)*m n ≤ n by linarith)
    have hsum := near_error hm' hp' (show 2*m n ≤ n+1 by omega) hε' hE' (f n) havg
    have hd : d n ≤ 2*Real.log n := by
      have hd' := d_le n; have hh := harmonic_le_one_add_log n; have hnz : 0 ≤ 2/((n:ℝ)+1) := by positivity
      linarith
    have hr : (m n:ℝ) / (↑(n-m n)+1) ≤ 2*((m n:ℝ)/n) := by
      field_simp
      rw [Nat.cast_sub (show m n ≤ n by omega)]
      have h' : (2:ℝ)*m n ≤ n := by exact_mod_cast hhalf
      nlinarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) (m n))]
    have h0 : 0 < Real.log n := by linarith
    have hd' : 0 ≤ d n := d_nonneg n
    dsimp only [x,η]; rw [Real.norm_eq_abs,←mul_div_assoc,←sub_div,abs_div, abs_of_pos h0,div_le_iff₀ h0]
    refine hsum.trans ?_
    have h₁ : 12*E n*d n / (4*((m n:ℝ)+1)) ≤ 6*(E n/((m n:ℝ)+1))*Real.log n := by
      field_simp; nlinarith [mul_le_mul_of_nonneg_left hd hE']
    have h₂ := mul_le_mul hd (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by linarith)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg σ)
    rw [add_mul,add_mul,mul_assoc (ε n),div_mul_cancel₀ _ h0.ne']
    linarith
  convert! hx.add (model_limit.const_mul σ) using 1
  · ext n; dsimp [x]; ring
  · ring


end
end Erdos66.Glue
