import Submission.R970.FlowBase6

/-!
# Broad log-prime bands and a gain for the prime-pair kernel

Only the bounded error in the cumulative log-weighted mass is used. The
rectangle in the gain estimate has both sides of width `t/10`; no estimate
on short prime intervals is needed.
-/

namespace Flow6
open Finset
noncomputable section

private theorem gain_wt_nonneg (p : ℕ) : 0 ≤ wt p := by
  unfold wt
  positivity

/-- The open left endpoint means that the entire prefix at `l` is removed. -/
private theorem gain_logmass_diff {l u : ℝ} (hlu : l ≤ u) :
    (∑ p ∈ band l u, ell p * wt p) = cum u - cum l := by
  have hsub : upto l ⊆ upto u := fun p hp ↦
    mem_upto.mpr ⟨(mem_upto.mp hp).1, (mem_upto.mp hp).2.trans hlu⟩
  have hband : band l u = upto u \ upto l := by
    ext p
    simp only [mem_band, mem_sdiff, mem_upto]
    by_cases hp : p.Prime <;> simp [hp, and_comm]
  rw [hband, sum_sdiff_eq_sub hsub, cum, cum]

/-- Quantitative broad-band bound. Once the width is at least `4*C`, at
least half the width survives the two endpoint errors. Dividing by the
largest logarithm `b*t` gives a scale-independent reciprocal-prime mass. -/
theorem broad_band_mass_lower {C a b t : ℝ} (hM : MassError C) (ha : 0 ≤ a)
    (hab : a < b) (ht : 0 < t) (hwidth : 4*C ≤ (b-a)*t) :
    (b-a)/(2*b) ≤ ∑ p ∈ band (a*t) (b*t), wt p := by
  have hb : 0 < b := ha.trans_lt hab
  have hlo := (abs_le.mp (hM (a*t) (mul_nonneg ha ht.le))).2
  have hhi := (abs_le.mp (hM (b*t) (mul_nonneg hb.le ht.le))).1
  have hcut : (b-a)*t/2 ≤ (b*t) * ∑ p ∈ band (a*t) (b*t), wt p := calc
    (b-a)*t/2 ≤ cum (b*t) - cum (a*t) := by linarith only [hlo, hhi, hwidth]
    _ = ∑ p ∈ band (a*t) (b*t), ell p * wt p :=
      (gain_logmass_diff (mul_le_mul_of_nonneg_right hab.le ht.le)).symm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (mem_band.mp hp).2.2 (gain_wt_nonneg p)
  apply (div_le_iff₀ (show 0 < 2*b by positivity)).mpr
  apply (mul_le_mul_iff_of_pos_right ht).mp
  linarith only [hcut]

/-- Any fixed band `(a*t,b*t]` with `a < b` and positive right endpoint
has reciprocal-prime mass bounded away from zero at every sufficiently
large scale. For `a < 0` it suffices to keep the subband starting at zero. -/
theorem broad_band_mass_eventually {C a b : ℝ} (hM : MassError C) (hab : a < b)
    (hb : 0 < b) : ∃ m > (0 : ℝ), ∃ T ≥ (1 : ℝ), ∀ {t : ℝ}, T ≤ t →
      m ≤ ∑ p ∈ band (a*t) (b*t), wt p := by
  let s := max a 0
  have hs : 0 ≤ s := le_max_right ..
  have hsb : s < b := max_lt hab hb
  have hgap : 0 < b-s := sub_pos.mpr hsb
  refine ⟨(b-s)/(2*b), by positivity, max 1 (4*C/(b-s)), le_max_left .., ?_⟩
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans ht)
  have hw := (div_le_iff₀ hgap).mp ((le_max_right ..).trans ht)
  refine (broad_band_mass_lower hM hs hsb ht0 (by simpa only [mul_comm] using hw)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ gain_wt_nonneg p)
  intro p hp
  obtain ⟨hp', hsp, hpb⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨hp', (mul_le_mul_of_nonneg_right (le_max_left a 0) ht0.le).trans_lt hsp, hpb⟩

/-- Restrict a nonnegative pair sum to an admitted Cartesian rectangle.
If `f` is at least `m` on it, the result is at least `m` times the product
of the two reciprocal-prime masses. -/
theorem pair_rect_lower {Y t m : ℝ} {P Q : Finset ℕ} {f : ℝ → ℝ → ℝ}
    (hP : P ⊆ band t Y)
    (hQ : ∀ p ∈ P, Q ⊆ band (ell p) ((Y+ell p)/2))
    (hfull : ∀ p ∈ band t Y, ∀ q ∈ band (ell p) ((Y+ell p)/2),
      0 ≤ f (Y+ell p+ell q) (ell q))
    (hrect : ∀ p ∈ P, ∀ q ∈ Q, m ≤ f (Y+ell p+ell q) (ell q)) :
    (∑ p ∈ P, wt p) * (∑ q ∈ Q, wt q) * m ≤ pair Y t f := by
  let row (p : ℕ) := band (ell p) ((Y+ell p)/2)
  let k (p q : ℕ) := wt q * f (Y+ell p+ell q) (ell q)
  have hk {p q : ℕ} (hp : p ∈ band t Y) (hq : q ∈ row p) : 0 ≤ k p q :=
    mul_nonneg (gain_wt_nonneg q) (hfull p hp q hq)
  have hrow (p : ℕ) (hp : p ∈ P) : (∑ q ∈ Q, wt q) * m ≤ ∑ q ∈ row p, k p q := calc
    _ = ∑ q ∈ Q, wt q * m := sum_mul ..
    _ ≤ ∑ q ∈ Q, k p q := sum_le_sum fun q hq ↦
      mul_le_mul_of_nonneg_left (hrect p hp q hq) (gain_wt_nonneg q)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hQ p hp) fun _ hq _ ↦ hk (hP hp) hq
  calc
    _ = ∑ p ∈ P, wt p * ((∑ q ∈ Q, wt q) * m) := by rw [mul_assoc, sum_mul]
    _ ≤ ∑ p ∈ P, wt p * ∑ q ∈ row p, k p q := sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_left (hrow p hp) (gain_wt_nonneg p)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hP fun p hp _ ↦
      mul_nonneg (gain_wt_nonneg p) (sum_nonneg fun _ hq ↦ hk hp hq)

private theorem gain_on_rect {Y t b c : ℝ} (ht : 0 < t) (hY : 3*t ≤ Y) (hb : 0 ≤ b)
    (hlo : (13/10)*t ≤ c) (hhi : c ≤ (14/10)*t) :
    (phi Y t / 2) * ((1/5)/t) ≤ phi (Y+b+c) c * (1/t - 1/c) := by
  have hc : 0 < c := by linarith only [ht, hlo]
  have hsq : (Y-t)^2 ≤ (Y+b)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have hphi : phi Y t / 2 ≤ phi (Y+b+c) c := by
    simp only [phi, add_sub_cancel_right, div_div]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hc (by linarith : c ≤ t*2)).trans
      (div_le_div_of_nonneg_right hsq hc.le)
  have hdiff : (1/5)/t ≤ 1/t - 1/c := by
    rw [le_sub_comm, ← sub_div]
    exact (div_le_div_iff₀ hc ht).mpr (by linarith only [hlo, ht])
  exact mul_le_mul hphi hdiff (by positivity) (div_nonneg (sq_nonneg _) hc.le)

/-- Explicit gain from `11t/10 < b ≤ 12t/10`, `13t/10 < c ≤ 14t/10`.
The two band masses are at least `1/24` and `1/28`; each pair in the
rectangle contributes a kernel value at least `phi Y t / (10*t)`. -/
theorem pair_gain_lower {C Y t : ℝ} (hC : 0 ≤ C) (hM : MassError C)
    (ht : 1 + 40*C ≤ t) (hY : 3*t ≤ Y) :
    (1/6720) * phi Y t / t ≤ pair Y t (fun V c ↦ phi V c * (1/t - 1/c)) := by
  have ht0 : 0 < t := by linarith only [hC, ht]
  let P := band ((11/10)*t) ((12/10)*t)
  let Q := band ((13/10)*t) ((14/10)*t)
  have hP : (1/24 : ℝ) ≤ ∑ p ∈ P, wt p := calc
    _ = (12/10 - 11/10)/(2*(12/10) : ℝ) := by norm_num
    _ ≤ _ := broad_band_mass_lower hM (by norm_num) (by norm_num) ht0 (by linarith only [ht])
  have hQ : (1/28 : ℝ) ≤ ∑ q ∈ Q, wt q := calc
    _ = (14/10 - 13/10)/(2*(14/10) : ℝ) := by norm_num
    _ ≤ _ := broad_band_mass_lower hM (by norm_num) (by norm_num) ht0 (by linarith only [ht])
  let m := (phi Y t / 2) * ((1/5)/t)
  have hm : 0 ≤ m := by dsimp [m, phi]; positivity
  calc
    _ = (1/24) * (1/28) * m := by dsimp [m]; ring
    _ ≤ (∑ p ∈ P, wt p) * (∑ q ∈ Q, wt q) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul hP hQ (by norm_num) (sum_nonneg fun p _ ↦ gain_wt_nonneg p)) hm
    _ ≤ _ := by
      apply pair_rect_lower
      · intro p hp
        obtain ⟨hpp, hpl, hpu⟩ := mem_band.mp hp
        exact mem_band.mpr ⟨hpp, by linarith only [ht0, hpl], by linarith only [ht0, hpu, hY]⟩
      · intro p hp q hq
        obtain ⟨_, hpl, hpu⟩ := mem_band.mp hp
        obtain ⟨hqp, hql, hqu⟩ := mem_band.mp hq
        exact mem_band.mpr ⟨hqp, by linarith only [ht0, hpu, hql], by linarith only [ht0, hY, hpl, hqu]⟩
      · intro p hp q hq
        have htc := (mem_band.mp hp).2.1.trans (mem_band.mp hq).2.1
        exact mul_nonneg (div_nonneg (sq_nonneg _) (ht0.trans htc).le)
          (sub_nonneg.mpr (one_div_le_one_div_of_le ht0 htc.le))
      · intro p hp q hq
        obtain ⟨_, hpl, _⟩ := mem_band.mp hp
        obtain ⟨_, hql, hqu⟩ := mem_band.mp hq
        exact gain_on_rect ht0 hY (by linarith only [ht0, hpl]) hql.le hqu

/-- A fixed fraction of `phi Y t / t` is gained by the reciprocal-log
decrement in the genuine increasing-prime transition kernel. -/
theorem pair_gain {C : ℝ} (hC : 0 ≤ C) (hM : MassError C) :
    ∃ η > (0 : ℝ), ∃ T ≥ (1 : ℝ), ∀ {Y t : ℝ}, T ≤ t → 3*t ≤ Y →
      η * phi Y t / t ≤ pair Y t (fun V c ↦ phi V c * (1/t - 1/c)) :=
  ⟨1/6720, by norm_num, 1 + 40*C, by linarith only [hC],
    fun {_ _} ht hY ↦ pair_gain_lower hC hM ht hY⟩

end
end Flow6
