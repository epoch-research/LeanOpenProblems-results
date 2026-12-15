import Submission.Filters
import Submission.Harmonic

/-! # One-sided tail criterion for divisor means

The constant term discrepancy and harmonic means are treated together. Bounds
on triangular sums hold also for differences of two subsequences. Thus one
can test only the ordering of the tails, without predicting a limit or even
a sign for either subsequence separately.
-/

noncomputable section
open Filter Finset Polynomial Real
open scoped Topology
namespace Erdos975

/-- Uniform boundedness in the triangular length, for each coefficient sequence
whose triangular kernels stay bounded on the central interval. -/
def CombControl (k : ℝ) (z : ℕ → ℝ) (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ (u : ℕ → ℝ) (M : ℝ), 0 < M →
    (∀ R : ℕ, ∀ x ∈ Set.Icc (1/2:ℝ) (k-1/2),
      |comb k R (u 0) (fun j => u (j+1)) x| ≤ M) →
    ∃ C > (0:ℝ), ∀ R : ℕ, ∀ᶠ N in atTop,
      |R * (u 0 * z N) + ∑ l ∈ range R, ∑ j ∈ range l, u (j+1) * g j N| ≤ C

variable {k : ℝ} {z : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {J : ℕ}

lemma CombControl.compare (h : CombControl k z g) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    CombControl k (fun n => z (a n) - z (b n)) (fun j n => g j (a n) - g j (b n)) := by
  intro u M hM hu
  obtain ⟨C,hC,h⟩ := h u M hM hu
  refine ⟨C+C,by positivity,fun R => ?_⟩
  filter_upwards [ha.eventually (h R),hb.eventually (h R)] with n h₁ h₂
  simp only [mul_sub,sum_sub_distrib]
  rw [sub_add_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

private lemma unscale {a : ℝ} (ha : 0 < a) (h : Tendsto (fun n => a * z n) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  simpa only [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul,mul_zero] using h.const_mul a⁻¹

/-- Filtering out frequencies up to `J` (including the constant) allows the
positivity argument to be applied to the remaining terms alone. -/
lemma CombControl.vanish (h : CombControl k z g) (hk : 3 ≤ k)
    (hs : ∀ j ≥ J, AsympPos (g j)) {t : ℕ} (ht : J ≤ t) :
    Tendsto (g t) atTop (𝓝 0) := by
  obtain ⟨u,hu,hut,hz,M,hM,hw⟩ := Filters.spectral_filter hk (range (J+1)) (t+1)
    (by simp; omega)
  obtain ⟨C,_,hC⟩ := h u M hM hw
  have h₀ := hz 0 (by simp)
  let a (j n : ℕ) := u (j+1) * g j n
  have ha (j) : AsympPos (a j) := by
    by_cases hj : J ≤ j
    · exact (hs _ hj).mul_const (hu _)
    · have he := hz (j+1) (by simp; omega)
      exact fun ε hε => Eventually.of_forall fun _ => by simp [a,he,hε.le]
  refine unscale hut (zero_of_asympPos (a := a) (w := fun _ => 1) (C := C)
    ha (fun _ => zero_le_one) (j₀ := t) one_pos fun R => ?_)
  simpa only [h₀,zero_mul,mul_zero,zero_add,one_mul,a] using hC R

/-- If the high harmonics have nonnegative liminf, the constant discrepancy
vanishes. No bound or sign assumption on the first `J` harmonics is used. -/
theorem CombControl.limit (h : CombControl k z g) (hk : 3 ≤ k)
    (hs : ∀ j ≥ J, AsympPos (g j)) : Tendsto z atTop (𝓝 0) := by
  obtain ⟨u,_,hu,hz,M,hM,hw⟩ := Filters.spectral_filter hk (Icc 1 J) 0 (by simp)
  obtain ⟨C,hC,hbound⟩ := h u M hM hw
  have ht (j : ℕ) : Tendsto (fun N => u (j+1) * g j N) atTop (𝓝 0) := by
    by_cases hj : J ≤ j
    · simpa using (h.vanish hk hs hj).const_mul (u (j+1))
    · simp only [hz (j+1) (mem_Icc.mpr ⟨by omega,by omega⟩),zero_mul]
      exact tendsto_const_nhds
  have h₀ (R : ℕ) : Tendsto
      (fun N => ∑ l ∈ range R, ∑ j ∈ range l, u (j+1) * g j N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range R) fun l _ => tendsto_finsetSum (range l) fun j _ => ht j
  apply unscale hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ := exists_nat_gt ((C+1)/ε)
  have hR' : 0 < (R : ℝ) := lt_trans (by positivity) hR
  filter_upwards [hbound R, Metric.tendsto_nhds.mp (h₀ R) 1 one_pos] with N hN hN'
  rw [Real.dist_eq,sub_zero,abs_lt] at hN'
  rw [abs_le] at hN
  rw [Real.dist_eq,sub_zero,← mul_lt_mul_iff_right₀ hR',← abs_of_pos hR',← abs_mul,
    abs_lt,abs_of_pos hR']
  constructor <;> linarith [(div_lt_iff₀ hε).mp hR]

variable {f : ℤ[X]} {c : ℝ}

lemma divisor_comb_control (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c)) :
    CombControl f.natDegree (fun N => tauSum f N / scale N - c * f.natDegree) (harmMean f) := by
  intro u M hM hu
  obtain ⟨C,hC,h⟩ := comb_bound hd hi hpos hm hM.le
  refine ⟨C,hC,fun R => ?_⟩
  filter_upwards [h R _ _ (hu R)] with N hN
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hN
  convert hN using 2
  ring

/-- The one-sided sign condition is needed only on a tail of fixed harmonics. -/
theorem mean_of_tail (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hs : ∀ j ≥ J, AsympPos (harmMean f j)) :
    Tendsto (fun N => tauSum f N / scale N) atTop (𝓝 (c * f.natDegree)) := by
  have h := (divisor_comb_control hd hi hpos hm).limit (by exact_mod_cast hd) hs
  simpa using h.add_const (c * f.natDegree)

/-- The harmonic tails of two sequences are ordered up to vanishing errors. -/
def TailDominates (f : ℤ[X]) (a b : ℕ → ℕ) : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, AsympPos (fun n => harmMean f j (a n) - harmMean f j (b n))

lemma equalize (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (h : TailDominates f a b) :
    Tendsto (fun n => tauSum f (a n) / scale (a n) - tauSum f (b n) / scale (b n))
      atTop (𝓝 0) := by
  obtain ⟨c,_,hm⟩ := rho_mean f (by omega) hi
  obtain ⟨J,h⟩ := h
  simpa only [sub_sub_sub_cancel_right] using
    ((divisor_comb_control hd hi hpos hm).compare ha hb).limit (by exact_mod_cast hd) h

/-- A comparison criterion without a prescribed leading constant. Every pair
of sequences need only be comparable in some direction on a common subsequence. -/
theorem reduce_tail_comparison
    (H : ∀ f : ℤ[X], 3 ≤ f.natDegree → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
      ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
        ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
          (TailDominates f (a ∘ s) (b ∘ s) ∨ TailDominates f (b ∘ s) (a ∘ s))) :
    ∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
      ∃ c > (0 : ℝ), Tendsto (fun x : ℝ => tauSum f ⌊x⌋₊ / (x * log x)) atTop (𝓝 c) := by
  intro f hd hi hpos
  by_cases hd' : f.natDegree ≤ 2
  · exact degree_le_two f hd hd' hi hpos
  have hk : 3 ≤ f.natDegree := by omega
  let u (N) := tauSum f N / scale N
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_contra! he
    choose a ha b hb hab using he
    have hat : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
    have hbt : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
    obtain ⟨s,hs,h⟩ := H f hk hi hpos a b hat hbt
    have ht : Tendsto (fun n => u (a (s n)) - u (b (s n))) atTop (𝓝 0) := by
      rcases h with h|h
      · exact equalize hk hi hpos (hat.comp hs) (hbt.comp hs) h
      · simpa only [neg_sub,neg_zero,Function.comp_apply,u] using (equalize hk hi hpos (hbt.comp hs) (hat.comp hs) h).neg
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
    rw [Real.dist_eq,sub_zero,← Real.dist_eq] at hn
    exact not_lt.mpr (hab (s n)) hn
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨a,_,ha,h⟩ := tauSum_order hd hi hpos
  exact ⟨c,ha.trans_le (ge_of_tendsto hc (h.mono fun _ h => h.1)),
    (tendsto_floor_iff _ _).mpr hc⟩

end Erdos975
