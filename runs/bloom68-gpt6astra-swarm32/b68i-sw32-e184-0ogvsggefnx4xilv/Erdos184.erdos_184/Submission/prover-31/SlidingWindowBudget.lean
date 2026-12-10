import FormalConjecturesUtil

/-!
# Sliding-window budgets for comparable-bin absorption

Distinct starting indices define half-open windows `[i,i+h)`. Every fixed index
belongs to at most `h` windows. This controls both per-owner source/spoke quotas
and weighted unions of overlapping terminal pools, with arbitrary finite phase
sets and arbitrary monotone thresholds. No graph or tower-scale definition is
assumed here.
-/

namespace SlidingWindowBudget

open scoped BigOperators

/-- The `h` bins at or just above the start bin. -/
def window (h i : ℕ) : Finset ℕ := Finset.Ico i (i + h)

/-- All bin indices occurring in the selected finite phase windows. -/
def covered (s : Finset ℕ) (h : ℕ) : Finset ℕ := s.biUnion (window h)

@[simp] theorem mem_window {h i k : ℕ} :
    k ∈ window h i ↔ i ≤ k ∧ k < i + h := Finset.mem_Ico

/-- A fixed bin is contained in at most `h` distinct starting windows. -/
theorem card_starts_le (s : Finset ℕ) (h k : ℕ) :
    (s.filter (fun i => k ∈ window h i)).card ≤ h := by
  have hsub : s.filter (fun i => k ∈ window h i) ⊆ Finset.Icc (k + 1 - h) k := by
    intro i hi
    have hik := (mem_window.mp (Finset.mem_filter.mp hi).2)
    apply Finset.mem_Icc.mpr
    omega
  apply (Finset.card_le_card hsub).trans
  rw [Nat.card_Icc]
  omega

/-- Quotas supported on the windows containing one owner admit a uniform bound. -/
theorem sum_quota_le (s : Finset ℕ) (h k c : ℕ) (t q : ℕ → ℕ)
    (ht : Monotone t)
    (hq : ∀ i ∈ s, q i ≤ c * (t i) ^ 2)
    (hzero : ∀ i ∈ s, k ∉ window h i → q i = 0) :
    ∑ i ∈ s, q i ≤ h * (c * (t k) ^ 2) := by
  let A := s.filter (fun i => k ∈ window h i)
  have heq : ∑ i ∈ A, q i = ∑ i ∈ s, q i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    apply hzero i hi
    intro hki
    exact hni (Finset.mem_filter.mpr ⟨hi, hki⟩)
  rw [← heq]
  calc
    ∑ i ∈ A, q i ≤ ∑ _i ∈ A, c * (t k) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨his, hik⟩ := Finset.mem_filter.mp hi
      apply (hq i his).trans
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (ht (mem_window.mp hik).1) 2)
    _ = A.card * (c * (t k) ^ 2) := by simp
    _ ≤ h * (c * (t k) ^ 2) :=
      Nat.mul_le_mul_right _ (card_starts_le s h k)

/-- Repeated weighted windows charge any bin weight at most `h` times. -/
theorem sum_windows_le (s : Finset ℕ) (h : ℕ) (a : ℕ → ℕ) :
    ∑ i ∈ s, ∑ k ∈ window h i, a k ≤ h * ∑ k ∈ covered s h, a k := by
  let J := covered s h
  have hind : ∀ i ∈ s,
      ∑ k ∈ window h i, a k = ∑ k ∈ J, if k ∈ window h i then a k else 0 := by
    intro i hi
    rw [← Finset.sum_filter]
    have hsub : window h i ⊆ J := Finset.subset_biUnion_of_mem (window h) hi
    have hfilter : J.filter (fun k => k ∈ window h i) = window h i := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hk => ⟨hsub hk, hk⟩⟩
    rw [hfilter]
  calc
    ∑ i ∈ s, ∑ k ∈ window h i, a k =
        ∑ i ∈ s, ∑ k ∈ J, if k ∈ window h i then a k else 0 :=
      Finset.sum_congr rfl hind
    _ = ∑ k ∈ J, ∑ i ∈ s, if k ∈ window h i then a k else 0 := Finset.sum_comm
    _ ≤ ∑ k ∈ J, h * a k := by
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_filter]
      simpa using Nat.mul_le_mul_right (a k) (card_starts_le s h k)
    _ = h * ∑ k ∈ covered s h, a k := (Finset.mul_sum _ _ _).symm

open scoped Classical in
/-- Weighted support of overlapping terminal pools. Terminals may occur in many
pools and may also be owners or internal vertices in other phases. -/
theorem sum_pool_windows_le {V : Type*} (s : Finset ℕ) (h : ℕ)
    (U : ℕ → Finset V) (t : ℕ → ℕ) (ht : Monotone t) :
    ∑ i ∈ s, ((window h i).biUnion U).card * (t i) ^ 2 ≤
      h * ∑ k ∈ covered s h, (U k).card * (t k) ^ 2 := by
  calc
    ∑ i ∈ s, ((window h i).biUnion U).card * (t i) ^ 2 ≤
        ∑ i ∈ s, (∑ k ∈ window h i, (U k).card) * (t i) ^ 2 := by
      exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ Finset.card_biUnion_le)
    _ = ∑ i ∈ s, ∑ k ∈ window h i, (U k).card * (t i) ^ 2 := by
      simp only [Finset.sum_mul]
    _ ≤ ∑ i ∈ s, ∑ k ∈ window h i, (U k).card * (t k) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht (mem_window.mp hk).1) 2)
    _ ≤ h * ∑ k ∈ covered s h, (U k).card * (t k) ^ 2 :=
      sum_windows_le s h (fun k => (U k).card * (t k) ^ 2)

/-- Sum restriction with an explicitly finite support, without a containment
requirement on the indices of the left-hand sum. -/
theorem sum_le_support (J I : Finset ℕ) (a : ℕ → ℕ)
    (hz : ∀ k ∉ I, a k = 0) : ∑ k ∈ J, a k ≤ ∑ k ∈ I, a k := by
  have heq : ∑ k ∈ I, a k = ∑ k ∈ J ∪ I, a k := by
    apply Finset.sum_subset Finset.subset_union_right
    intro k _ hk
    exact hz k hk
  rw [heq]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_left

open scoped Classical in
/-- Pool support can be any chosen finite global index set; pools outside it are
empty. This is the form used with a finitely supported sampled reservoir. -/
theorem sum_pool_windows_le_support {V : Type*} (s I : Finset ℕ) (h : ℕ)
    (U : ℕ → Finset V) (t : ℕ → ℕ) (ht : Monotone t)
    (hU : ∀ k ∉ I, U k = ∅) :
    ∑ i ∈ s, ((window h i).biUnion U).card * (t i) ^ 2 ≤
      h * ∑ k ∈ I, (U k).card * (t k) ^ 2 := by
  apply (sum_pool_windows_le s h U t ht).trans
  apply Nat.mul_le_mul_left
  apply sum_le_support
  intro k hk
  simp [hU k hk]

open scoped Classical in
/-- Actual source-graph degrees give per-owner quotas without charging ambient
isolated vertices or their unrelated original degrees. -/
theorem sum_degrees_windows_le {V : Type*} [Fintype V] (s : Finset ℕ) (h c : ℕ)
    (F : ℕ → SimpleGraph V) (rank : V → ℕ) (t : ℕ → ℕ) (ht : Monotone t)
    (hdegree : ∀ i ∈ s, ∀ v, (F i).degree v ≤ c * (t i) ^ 2)
    (hsupport : ∀ i ∈ s, ∀ v ∈ (F i).support, rank v ∈ window h i) (v : V) :
    ∑ i ∈ s, (F i).degree v ≤ h * (c * (t (rank v)) ^ 2) := by
  apply sum_quota_le s h (rank v) c t (fun i => (F i).degree v) ht
  · exact fun i hi => hdegree i hi v
  · intro i hi hni
    apply ((F i).degree_eq_zero_iff_notMem_support v).mpr
    exact fun hv => hni (hsupport i hi v hv)

open scoped Classical in
/-- The actual terminal support may be smaller than the full union of the pools. -/
theorem sum_terminal_support_le {V : Type*} (s I : Finset ℕ) (h : ℕ)
    (T U : ℕ → Finset V) (t : ℕ → ℕ) (ht : Monotone t)
    (hT : ∀ i ∈ s, T i ⊆ (window h i).biUnion U)
    (hU : ∀ k ∉ I, U k = ∅) :
    ∑ i ∈ s, (T i).card * (t i) ^ 2 ≤
      h * ∑ k ∈ I, (U k).card * (t k) ^ 2 := by
  apply le_trans _ (sum_pool_windows_le_support s I h U t ht hU)
  exact Finset.sum_le_sum (fun i hi =>
    Nat.mul_le_mul_right _ (Finset.card_le_card (hT i hi)))

open scoped Classical in
/-- Real-valued form for the cardinality estimates in an absorber's cost bound. -/
theorem sum_terminal_support_real_le {V : Type*} (s I : Finset ℕ) (h : ℕ)
    (T U : ℕ → Finset V) (t : ℕ → ℕ) (ht : Monotone t)
    (hT : ∀ i ∈ s, T i ⊆ (window h i).biUnion U)
    (hU : ∀ k ∉ I, U k = ∅) :
    ∑ i ∈ s, ((T i).card : ℝ) * (t i : ℝ) ^ 2 ≤
      (h : ℝ) * ∑ k ∈ I, ((U k).card : ℝ) * (t k : ℝ) ^ 2 := by
  exact_mod_cast sum_terminal_support_le s I h T U t ht hT hU

/-- The two online/cleanup edge-count terms are linear when the remainder has
at most `N*t` edges and its frequency bound is `2*t^2`. -/
theorem edge_cost_le (e N t : ℕ) (ht : 0 < t) (he : e ≤ N * t) :
    (2 * (e : ℝ)) / (2 * (t : ℝ) ^ 2) ≤ N := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htp : (0 : ℝ) < t := by positivity
  have htt : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have hN : (0 : ℝ) ≤ N := by positivity
  have he' : (e : ℝ) ≤ (N : ℝ) * t := by exact_mod_cast he
  have hmul := mul_le_mul_of_nonneg_left htt hN
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ) ^ 2)).mpr
  nlinarith

open scoped Classical in
/-- Full comparable-absorption cost summation, with any fixed nonnegative terminal
coefficient `c`. For `h=6,c=12` it is `sum N_i + 144 * B_comp`. -/
theorem sum_absorption_cost_le {V : Type*} (s I : Finset ℕ) (h : ℕ)
    (T U : ℕ → Finset V) (t e N : ℕ → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (ht : Monotone t) (htpos : ∀ i ∈ s, 0 < t i)
    (he : ∀ i ∈ s, e i ≤ N i * t i)
    (hT : ∀ i ∈ s, T i ⊆ (window h i).biUnion U)
    (hU : ∀ k ∉ I, U k = ∅) :
    ∑ i ∈ s, ((2 * (e i : ℝ)) / (2 * (t i : ℝ) ^ 2) +
      c * ((T i).card : ℝ) * (2 * (t i : ℝ) ^ 2)) ≤
      (∑ i ∈ s, (N i : ℝ)) +
        (2 * c * h) * ∑ k ∈ I, ((U k).card : ℝ) * (t k : ℝ) ^ 2 := by
  have hd : ∑ i ∈ s, (2 * (e i : ℝ)) / (2 * (t i : ℝ) ^ 2) ≤
      ∑ i ∈ s, (N i : ℝ) := by
    exact Finset.sum_le_sum (fun i hi => edge_cost_le _ _ _ (htpos i hi) (he i hi))
  have hp := sum_terminal_support_real_le s I h T U t ht hT hU
  calc
    _ = (∑ i ∈ s, (2 * (e i : ℝ)) / (2 * (t i : ℝ) ^ 2)) +
        (2 * c) * ∑ i ∈ s, ((T i).card : ℝ) * (t i : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (∑ i ∈ s, (N i : ℝ)) +
        (2 * c) * ((h : ℝ) * ∑ k ∈ I, ((U k).card : ℝ) * (t k : ℝ) ^ 2) :=
      add_le_add hd (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = _ := by ring

end SlidingWindowBudget
