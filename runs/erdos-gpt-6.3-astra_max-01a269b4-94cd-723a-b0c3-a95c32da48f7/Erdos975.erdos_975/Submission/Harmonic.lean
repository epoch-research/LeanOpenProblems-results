import Submission.SymmetricTest
import Submission.Fejer

/-!
# A sufficient one-sided bound for discrete harmonics

The test at frequency zero is excluded from the hypotheses. A common
asymptotic sign for the other cosine coefficients forces all of them
to tend to zero, by applying the endpoint estimate to translated kernels.
-/

noncomputable section
open Filter Finset Polynomial Real
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975

variable {f : ℤ[X]} {N : ℕ} {c M : ℝ}

private lemma testSum_add (f : ℤ[X]) (N : ℕ) (w v : ℝ → ℝ) :
    testSum f N (fun x => w x + v x) = testSum f N w + testSum f N v := by
  simp only [testSum,sum_add_distrib,add_div]

private lemma testSum_mul (f : ℤ[X]) (N : ℕ) (a : ℝ) (w : ℝ → ℝ) :
    testSum f N (fun x => a * w x) = a * testSum f N w := by
  simp only [testSum,← mul_sum,mul_div_assoc]

lemma testSum_const (f : ℤ[X]) (N : ℕ) (b : ℝ) :
    testSum f N (fun _ => b) = b * (tauSum f N / scale N) := by
  simp only [testSum, tauSum,ArithmeticFunction.sigma_zero_apply,sum_const,nsmul_eq_mul,
    ← sum_mul,mul_comm b,div_mul_eq_mul_div]

private lemma testSum_sum (f : ℤ[X]) (N R : ℕ) (w : ℕ → ℝ → ℝ) :
    testSum f N (fun x => ∑ i ∈ range R, w i x) = ∑ i ∈ range R, testSum f N (w i) := by
  induction R with
  | zero => simp [testSum]
  | succ R ih => simp only [sum_range_succ,testSum_add,ih]

/-- The mean `(j+1)`st cosine coefficient. -/
def harmMean (f : ℤ[X]) (j N : ℕ) : ℝ := testSum f N (tone f.natDegree j)

lemma testSum_comb (f : ℤ[X]) (N R : ℕ) (b : ℝ) (a : ℕ → ℝ) :
    testSum f N (comb f.natDegree R b a) =
      ∑ l ∈ range R, (b * (tauSum f N / scale N) + ∑ j ∈ range l, a j * harmMean f j N) := by
  unfold comb harmMean
  rw [testSum_sum f N R (fun l x => b + ∑ j ∈ range l, a j * tone f.natDegree j x)]
  refine sum_congr rfl fun l hl => ?_
  rw [testSum_add f N (fun _ => b),testSum_const,
    testSum_sum f N l (fun j x => a j * tone f.natDegree j x)]
  simp_rw [testSum_mul]

lemma comb_bound (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hM : 0 ≤ M) : ∃ C > (0:ℝ), ∀ (R : ℕ) (b : ℝ) (a : ℕ → ℝ),
      (∀ x ∈ Set.Icc (1/2 : ℝ) (f.natDegree-1/2), |comb f.natDegree R b a x| ≤ M) →
      ∀ᶠ N in atTop, |(∑ l ∈ range R,
        (b * (tauSum f N / scale N) + ∑ j ∈ range l, a j * harmMean f j N)) -
        c * (R * ((f.natDegree : ℝ) * b))| ≤ C := by
  obtain ⟨C,hC,h⟩ := symmetric_test_bound hd hi hpos hm hM
  refine ⟨C,hC,fun R b a hw => ?_⟩
  have hk : 0 < (f.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := comb_smooth f.natDegree R b a
  simpa only [testSum_comb,integral_comb hk] using h _ _ (hs.continuous_deriv le_rfl)
    (fun t => ((hs.differentiable one_ne_zero) t).hasDerivAt) (comb_sym hk _ _ _) hw

/-- Nonnegativity up to an arbitrary additive error. -/
def AsympPos (u : ℕ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, -ε ≤ u n

private lemma AsympPos.sum {a : ℕ → ℕ → ℝ} (ha : ∀ j, AsympPos (a j)) (R : ℕ) :
    AsympPos (fun N => ∑ j ∈ range R, a j N) := by
  induction R with
  | zero => exact fun ε hε => Eventually.of_forall (fun _ => by simp [hε.le])
  | succ R ih =>
    intro ε hε
    filter_upwards [ih (ε/2) (half_pos hε),ha R (ε/2) (half_pos hε)] with N h₁ h₂
    rw [sum_range_succ]; linarith

lemma AsympPos.mul_const {u : ℕ → ℝ} (hu : AsympPos u) {a : ℝ} (ha : 0 ≤ a) :
    AsympPos (fun N => a * u N) := by
  intro ε hε
  rcases ha.eq_or_lt with he|he
  · exact Eventually.of_forall (fun _ => by simp [← he,hε.le])
  filter_upwards [hu (ε/a) (by positivity)] with N hN
  rw [← neg_div,div_le_iff₀ he,mul_comm] at hN
  exact hN

private lemma collect_weight (w u : ℕ → ℝ) (j₀ m : ℕ) :
    ∑ l ∈ range (j₀+1+m), ∑ j ∈ range l, w j * u j =
      (∑ l ∈ range (j₀+1+m), ∑ j ∈ range l, (if j = j₀ then 0 else w j) * u j) +
        m * (w j₀ * u j₀) := by
  have h (l : ℕ) : ∑ j ∈ range l, w j * u j =
      (∑ j ∈ range l, (if j = j₀ then 0 else w j) * u j) +
        (if j₀ < l then w j₀ * u j₀ else 0) := by
    have he : (if j₀ < l then w j₀ * u j₀ else 0) =
        ∑ j ∈ range l, if j = j₀ then w j₀ * u j₀ else 0 := by simp
    rw [he,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases hj : j = j₀ <;> simp [hj]
  simp_rw [h,sum_add_distrib]
  congr 1
  rw [sum_range_add]
  have he : ∑ i ∈ range (j₀+1), (if j₀ < i then w j₀ * u j₀ else 0) = 0 :=
    sum_eq_zero (fun i hi => if_neg (by have := mem_range.mp hi; omega))
  rw [he,zero_add]
  simp [show ∀ i, j₀ < j₀ + 1 + i by intro; omega]

lemma zero_of_asympPos {a : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {C : ℝ}
    (h : ∀ j, AsympPos (a j)) (hw : ∀ j, 0 ≤ w j) {j₀ : ℕ} (hj₀ : 0 < w j₀)
    (hC : ∀ R : ℕ, ∀ᶠ N in atTop,
      |∑ l ∈ range R, ∑ j ∈ range l, w j * a j N| ≤ C) :
    Tendsto (a j₀) atTop (𝓝 0) := by
  let w' (j : ℕ) := if j = j₀ then 0 else w j
  have hw' (j) : 0 ≤ w' j := by unfold w'; split_ifs <;> simp [hw]
  have h' (R : ℕ) : AsympPos (fun N => ∑ l ∈ range R, ∑ j ∈ range l, w' j * a j N) :=
    AsympPos.sum (fun l => AsympPos.sum (fun j => (h j).mul_const (hw' j)) l) R
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt ((C+1)/(w j₀ * ε))
  have hm' := (div_lt_iff₀ (mul_pos hj₀ hε)).mp hm
  filter_upwards [h' (j₀+1+m) 1 one_pos, hC (j₀+1+m),h j₀ (ε/2) (half_pos hε)] with N h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor
  · linarith
  by_contra! h₄
  have h₅ := (abs_le.mp h₂).2
  rw [collect_weight w (fun j => a j N) j₀ m] at h₅
  unfold w' at h₁
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ hj₀.le) (Nat.cast_nonneg m)]

lemma harmonic_vanish (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hsign : ∀ j, AsympPos (harmMean f j)) (j : ℕ) :
    Tendsto (harmMean f j) atTop (𝓝 0) := by
  have hk : 3 ≤ (f.natDegree : ℝ) := by exact_mod_cast hd
  obtain ⟨c,_,hm⟩ := rho_mean f (by omega) hi
  obtain ⟨M,hM,h⟩ := cone_bound hk
  obtain ⟨s,hs,hj⟩ := exists_coneWeight hk j
  obtain ⟨C,_,hC⟩ := comb_bound hd hi hpos hm hM.le
  refine zero_of_asympPos (C := C) hsign (coneWeight_nonneg _ _) hj (fun R => ?_)
  simpa only [zero_mul,mul_zero,sub_zero,zero_add] using hC R 0 _ (h s hs R)

/-- The one-sided harmonic test forces the predicted limit with its constant. -/
theorem mean_of_harmonic_sign (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hsign : ∀ j, AsympPos (harmMean f j)) :
    Tendsto (fun N => tauSum f N / scale N) atTop (𝓝 (c * f.natDegree)) := by
  have hk : 3 ≤ (f.natDegree : ℝ) := by exact_mod_cast hd
  obtain ⟨M,hM,h⟩ := fejer_bound hk
  obtain ⟨C,hC,hbound⟩ := comb_bound hd hi hpos hm hM.le
  have h₀ (R : ℕ) : Tendsto
      (fun N => ∑ l ∈ range R, ∑ j ∈ range l, 2 * harmMean f j N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range R) fun l _ => tendsto_finsetSum (range l) fun j _ =>
      (harmonic_vanish hd hi hpos hsign j).const_mul 2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ := exists_nat_gt ((C+1)/ε)
  have hR' : 0 < (R : ℝ) := lt_trans (by positivity) hR
  have h₁ := hbound R 1 (fun _ => 2) (fun x hx => h R x
    ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  filter_upwards [h₁, Metric.tendsto_nhds.mp (h₀ R) 1 one_pos] with N hN hN'
  rw [Real.dist_eq,sub_zero,abs_lt] at hN'
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,abs_le] at hN
  rw [Real.dist_eq,← mul_lt_mul_iff_right₀ hR',← abs_of_pos hR',← abs_mul,abs_lt,abs_of_pos hR']
  constructor <;> linarith [(div_lt_iff₀ hε).mp hR]

/-- A sufficient arithmetic condition involving only nonzero harmonics. -/
theorem reduce_harmonic
    (H : ∀ f : ℤ[X], 3 ≤ f.natDegree → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
      ∀ j, AsympPos (harmMean f j)) :
    ∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
      ∃ c > (0 : ℝ), Tendsto
        (fun x : ℝ => tauSum f ⌊x⌋₊ / (x * log x)) atTop (𝓝 c) := by
  intro f hd hi hpos
  by_cases hd' : f.natDegree ≤ 2
  · exact degree_le_two f hd hd' hi hpos
  have hk : 3 ≤ f.natDegree := by omega
  obtain ⟨c,hc,hm⟩ := rho_mean f hd hi
  exact ⟨c * f.natDegree,by positivity,(tendsto_floor_iff _ _).mpr
    (mean_of_harmonic_sign hk hi hpos hm (H f hk hi hpos))⟩

end Erdos975
