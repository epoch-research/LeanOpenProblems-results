import Submission.Mellin

/-!
# Moving- and fixed-scale prime-pair counts

On fixed bounded intervals of log-slopes, the count is bounded away from zero
uniformly, for every fixed bandwidth as the prime band tends to infinity.
A slope without prime pairs forces an inequality between counts at two moving
bandwidths proportional to the scale of the prime band.
-/

noncomputable section
namespace Erdos972.Spectral
open Filter Erdos972.Analytic Finset
open scoped Topology

variable {B T p n : ℕ} {H x ε C δ y : ℝ}

private def window (B T : ℕ) (y ε : ℝ) :=
  (band B T).filter (fun n : ℕ => |y - Real.log n| < ε)

private lemma window_lower (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ y : ℝ, Real.log T + ε ≤ y → y + ε ≤ Real.log T + Real.log B →
      mass * ε / (64 * Real.pi) ≤ ∑ n ∈ window B T y ε, w n := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (log_lower he)
  have h : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop u), eventually_gt_atTop 0] with T huT hT
  intro y h₁ h₂
  refine hu y (by linarith) _ fun n hn hn' => ?_
  rw [window, mem_filter, mem_band]
  refine ⟨⟨⟨?_,?_⟩,hn⟩, hn'⟩
  · have h : Real.log T ≤ Real.log n := by linarith [(abs_lt.mp hn').2]
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by exact_mod_cast hn.pos)).mp h
  · have h : Real.log n ≤ Real.log (B*(T:ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith [(abs_lt.mp hn').1]
    exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hn.pos) (by positivity)).mp h

private lemma positive_core : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ u, |u| < δ → 1/4 ≤ K u := by
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp (continuous_K.continuousAt (x := 0)
    |>.eventually (lt_mem_nhds (show 1/4 < K 0 by rw [K_zero]; norm_num)))
  refine ⟨min d (1/2), by positivity, min_le_right .., fun u hu => (h ?_).le⟩
  simpa [Real.dist_eq] using (lt_min_iff.mp hu).1

private lemma inner_lower (hd : 0 < δ) (hK : ∀ u, |u| < δ → 1/4 ≤ K u) (hH : 0 < H)
    (hm : mass * (δ/H) / (64 * Real.pi) ≤ ∑ n ∈ window B T y (δ/H), w n) :
    mass * δ / (256 * Real.pi) ≤ ∑ n ∈ band B T, w n * (H * K (H*(y-Real.log n))) := by
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ H*(1/4) by positivity)
  rw [sum_mul] at h
  rw [show mass * δ / (256 * Real.pi) = mass * (δ/H) / (64 * Real.pi) * (H*(1/4)) by
    field_simp; ring]
  refine h.trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (show window B T y (δ/H) ⊆ band B T from filter_subset _ _) (fun n _ _ => mul_nonneg (w_nonneg _) (mul_nonneg hH.le (K_nonneg _)))))
  intro n hn
  have hw := (mem_filter.mp hn).2
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK _ ?_) hH.le) (w_nonneg _)
  rw [abs_mul, abs_of_pos hH, mul_comm]
  exact (lt_div_iff₀ hH).mp hw

/-- The lower bound does not degenerate even when the fixed bandwidth is arbitrarily large. -/
theorem fixed_lower (hB : 0 < B) (h : C + 3 ≤ Real.log B) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∀ᶠ T : ℕ in atTop, ∀ x ∈ Set.Icc 0 C, c ≤ F B T H x := by
  obtain ⟨δ,hδ,hδ',hK⟩ := positive_core
  have hm := mass_pos
  refine ⟨mass*(1/2)/(64*Real.pi) * (mass*δ/(256*Real.pi)), by positivity, ?_⟩
  intro H hH
  have hH₀ : 0 < H := by linarith
  have h₁ : δ/H ≤ 1/2 := by rw [div_le_iff₀ hH₀]; linarith
  filter_upwards [window_lower hB (by norm_num : (0:ℝ) < 1/2),
      window_lower hB (show 0 < δ/H by positivity)] with T hp hn
  intro x hx
  have h₂ := mul_le_mul_of_nonneg_right (hp (Real.log T + 1) (by linarith) (by linarith))
    (show 0 ≤ mass*δ/(256*Real.pi) by positivity)
  rw [sum_mul] at h₂
  refine h₂.trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (show window B T (Real.log T + 1) (1/2) ⊆ band B T from filter_subset _ _) (fun n _ _ => mul_nonneg (w_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (w_nonneg _) (mul_nonneg hH₀.le (K_nonneg _))))))
  intro p hp'
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (mem_filter.mp hp').2
  exact mul_le_mul_of_nonneg_left (inner_lower hδ hK hH₀
    (hn _ (by linarith [hx.1]) (by linarith [hx.2]))) (w_nonneg _)

private lemma step_log (hn : 0 < n) : 1 / ((n:ℝ) + 1) ≤ Real.log ((n:ℝ)+1) - Real.log n := by
  have h := Real.log_le_sub_one_of_pos (show 0 < n/((n:ℝ)+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)+1 by positivity)
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ (by positivity)] at h₁
  linarith

lemma floor_of_close (hp : 0 < p) (hn : 0 < n) (he : 2*ε*((n:ℝ)+1) ≤ 1)
    (h : |x - ε + Real.log p - Real.log n| < ε) :
    ⌊Real.exp x * p⌋₊ = n := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have h₃ : 2*ε ≤ 1/((n:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr he
  rw [Nat.floor_eq_iff (by positivity), ← Real.log_le_log_iff (by positivity) (by positivity),
    ← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  constructor <;> linarith [step_log hn]

/-- No prime pair at or above the threshold. -/
def bad (N : ℕ) (x : ℝ) := ∀ p : ℕ, N ≤ p → p.Prime → ¬ Nat.Prime ⌊Real.exp x * p⌋₊

/-- The prime band spans `[T,BT]` and a frequency scale proportional to its upper endpoint
is enough to distinguish the integer part of the dilated prime. -/
def scale (B T : ℕ) : ℝ := 4*Real.pi*B*T

lemma scale_pos (hB : 0 < B) (hT : 0 < T) : 0 < scale B T := by unfold scale; positivity

def shift (B T : ℕ) := Real.pi / scale B T

lemma shift_pos (hB : 0 < B) (hT : 0 < T) : 0 < shift B T := div_pos Real.pi_pos (scale_pos hB hT)

lemma shift_eq (hB : 0 < B) (hT : 0 < T) : scale B T * shift B T = Real.pi :=
  mul_div_cancel₀ _ (scale_pos hB hT).ne'

lemma sep (hB : 0 < B) (hT : 0 < T) (hx : bad T x)
    (hp : p ∈ band B T) (hn : n ∈ band B T) :
    shift B T ≤ |x - shift B T + Real.log p - Real.log n| := by
  obtain ⟨⟨hpT,_⟩,hp'⟩ := mem_band.mp hp
  obtain ⟨⟨_,hnB⟩,hn'⟩ := mem_band.mp hn
  have he : 2*shift B T*((n:ℝ)+1) ≤ 1 := by
    have h₀ : (n:ℝ) ≤ (B:ℝ)*T := by exact_mod_cast hnB
    have h₁ : (1:ℝ) ≤ (B:ℝ)*T := by exact_mod_cast Nat.mul_pos hB hT
    unfold shift scale
    field_simp
    linarith
  by_contra! h
  apply hx p hpT hp'
  rwa [floor_of_close hp'.pos hn'.pos he h]

lemma point_K (hH : 0 < H) (he : 0 < ε) (hh : H*ε = Real.pi)
    (hu : ε ≤ |x - ε + Real.log p - Real.log n|) :
    4 * (16*H * K (16*H*(x-ε+Real.log p-Real.log n))) ≤
    H * K (H*(x-ε+Real.log p-Real.log n)) + H * K (H*(x+Real.log p-Real.log n)) := by
  have h := K_local he hh (16*H) hu
  rw [show x-ε+Real.log p-Real.log n+ε = x+Real.log p-Real.log n by ring] at h
  apply le_of_mul_le_mul_left _ hH
  linarith only [h]

theorem F_bad (hB : 0 < B) (hT : 0 < T) (hx : bad T x) :
    4 * F B T (16*scale B T) (x-shift B T) ≤
      F B T (scale B T) (x-shift B T) + F B T (scale B T) x := by
  unfold F
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [mul_left_comm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (w_nonneg p)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [mul_left_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (point_K (scale_pos hB hT) (shift_pos hB hT)
    (shift_eq hB hT) (sep hB hT hx hp hn)) (w_nonneg n)

end Erdos972.Spectral
