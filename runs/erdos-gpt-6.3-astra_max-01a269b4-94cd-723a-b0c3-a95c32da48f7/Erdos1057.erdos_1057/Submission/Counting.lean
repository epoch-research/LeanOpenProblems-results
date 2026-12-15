import FormalConjecturesForMathlib.NumberTheory.Carmichael

open Filter
open scoped Topology

namespace Erdos1057

private lemma carmichael_subset_Ioc (x : ℝ) :
    {z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x} ⊆ Set.Ioc 0 ⌊x⌋₊ := by
  rintro z ⟨hz, hzx⟩
  have h1 : 1 < z := (hz 1 le_rfl (Nat.coprime_one_right z)).2.2
  exact ⟨zero_lt_one.trans h1, Nat.le_floor hzx⟩

private lemma log_natCast_div_log_le_one {x : ℝ} (hx : 1 < x) {m : ℕ} (hm : m ≤ ⌊x⌋₊) :
    Real.log m / Real.log x ≤ 1 := by
  rw [div_le_one (Real.log_pos hx)]
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · rw [Nat.cast_zero, Real.log_zero]
    exact (Real.log_pos hx).le
  · exact Real.log_le_log (Nat.cast_pos.mpr hm')
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (zero_le_one.trans hx.le)))

/-- Pick the last index with endpoint at most `x`; it eventually satisfies `p`. -/
private lemma eventually_between_endpoints {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, p n ∧ (f n : ℝ) ≤ x ∧ x < f (n + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (f N : ℝ)] with x hx
  let S := {n : ℕ | (f n : ℝ) ≤ x}
  have hS : S.Finite := (Set.finite_Iic ⌊x⌋₊).subset fun n hn =>
    (hf n).trans (Nat.le_floor hn)
  obtain ⟨n, hn, hmax⟩ := Set.exists_max_image S id hS ⟨N, hx⟩
  exact ⟨n, hN n (hmax N hx), hn, lt_of_not_ge fun hle =>
    Nat.not_succ_le_self n (hmax (n + 1) hle)⟩

private lemma tendsto_log_div_log_succ :
    Tendsto (fun n : ℕ => Real.log n / Real.log ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h := (Real.tendsto_log_nat_add_one_sub_log.div_atTop hs).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  simp only [sub_div, div_self hn.ne', sub_sub_cancel]

/-- Compare the lower count at `n` with the upper endpoint at `n + 1`. -/
private lemma tendsto_endpoint_ratio (a b t d : ℕ) (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ =>
      Real.log ((n ^ (a * (t * n ^ d)) : ℕ) : ℝ) /
        Real.log (((n + 1) ^ (b * (t * (n + 1) ^ d)) : ℕ) : ℝ))
      atTop (𝓝 ((a : ℝ) / b)) := by
  have h := (((tendsto_natCast_div_add_atTop (1 : ℝ)).pow d).const_mul ((a : ℝ) / b)).mul
    tendsto_log_div_log_succ
  rw [one_pow, mul_one, mul_one] at h
  have ht' : (t : ℝ) ≠ 0 := by positivity
  refine h.congr fun n => ?_
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add_one, Real.log_pow]
  rw [div_pow, mul_div_mul_comm, mul_div_mul_comm, mul_div_mul_left _ _ ht']

private lemma tendsto_exponent_ratio (k : ℕ) :
    Tendsto (fun u : ℕ => ((u - k : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := tendsto_add_mul_div_add_mul_atTop_nhds (-(k : ℝ)) 1 1 one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop k] with u hu
  simp [Nat.cast_sub hu, sub_eq_add_neg, add_comm]

theorem counting_asymptotic (d t : ℕ) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (h : ∀ M : ℕ, ∃ u : ℕ, M ≤ u ∧ ∀ᶠ n : ℕ in atTop, ∃ C : Finset ℕ,
      n ^ ((u - (d + 10)) * (t * n ^ d)) ≤ C.card ∧
      ∀ z ∈ C, IsCarmichael z ∧ z ≤ n ^ ((u + 1) * (t * n ^ d))) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_exponent_ratio (d + 10)).eventually_const_lt hr)
    obtain ⟨u, hMu, hu⟩ := h M
    have hratio := (tendsto_endpoint_ratio (u - (d + 10)) (u + 1) t d ht).eventually_const_lt
      (hM u hMu)
    let f := fun n : ℕ => n ^ ((u + 1) * (t * n ^ d))
    have hf : ∀ n, n ≤ f n := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Nat.zero_le _
      · exact Nat.le_self_pow (by positivity) _
    have hgood := (eventually_ge_atTop d).and (hu.and hratio)
    filter_upwards [eventually_between_endpoints hf hgood, eventually_gt_atTop (1 : ℝ)]
      with x hnx hx
    obtain ⟨n, ⟨hdn, ⟨C, hC, hCz⟩, hrn⟩, hleft, hright⟩ := hnx
    have hn : 0 < n := hd.trans hdn
    have hsub : (C : Set ℕ) ⊆ {z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x} := by
      intro z hz
      obtain ⟨hcar, hle⟩ := hCz z hz
      exact ⟨hcar, (Nat.cast_le.mpr hle).trans hleft⟩
    have hcard := Set.ncard_le_ncard hsub
      ((Set.finite_Ioc _ _).subset (carmichael_subset_Ioc x))
    rw [Set.ncard_coe_finset] at hcard
    exact hrn.trans_le (div_le_div₀ (Real.log_natCast_nonneg _)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (hC.trans hcard)))
      (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hright.le))
  · intro r hr
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    refine lt_of_le_of_lt (log_natCast_div_log_le_one hx ?_) hr
    simpa using Set.ncard_le_ncard (carmichael_subset_Ioc x) (Set.finite_Ioc _ _)

end Erdos1057
