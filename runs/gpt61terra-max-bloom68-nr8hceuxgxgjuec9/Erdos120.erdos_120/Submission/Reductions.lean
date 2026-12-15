import Submission.Spec

/-!
# Independent reductions for Erdős problem 120

All statements below concern `Erdos120For`, the definition in `Submission.Spec`.
They do not invoke either unproved declaration in that file.  In particular,
`superlacunary_reduction` is an equivalence, not a proof of either side.

The main sequence class is deliberately restrictive: it has positive terms,
first term below `1/2`, and each next term is strictly below both half and the
square of its predecessor.  Strict decrease and convergence to zero follow.
The missing input is a theorem for *every* sequence in this class, with a
possibly sequence-dependent witness avoiding all nonzero scales of both signs.
Given that input, `superlacunary_reduction.mp` yields the full statement.
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise ENNReal

namespace Erdos120.Reduction

/-- Avoiding a subpattern suffices to avoid any larger pattern. -/
theorem pattern_mono {A B : Set ℝ} (hAB : A ⊆ B)
    (hA : Erdos120For A) : Erdos120For B := by
  obtain ⟨E, hE, hpos, havoid⟩ := hA
  exact ⟨E, hE, hpos, fun a b ha hsub => havoid a b ha ((image_mono hAB).trans hsub)⟩

/-- The same unit interval avoids every unbounded pattern. -/
theorem unit_interval_avoids_unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) :
    ∀ a b : ℝ, a ≠ 0 → ¬ (fun x : ℝ => a * x + b) '' A ⊆ Icc 0 1 := by
  intro a b ha hsub
  apply hA
  have hc : Continuous (fun y : ℝ => (y - b) / a) := by fun_prop
  have hb : Bornology.IsBounded ((fun y : ℝ => (y - b) / a) '' Icc 0 1) :=
    (isCompact_Icc.image hc).isBounded
  apply hb.subset
  intro x hx
  refine ⟨a * x + b, hsub (mem_image_of_mem _ hx), ?_⟩
  simp [ha]

/-- All unbounded patterns are avoidable, without any further assumption. -/
theorem unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) : Erdos120For A := by
  refine ⟨Icc 0 1, measurableSet_Icc, ?_, unit_interval_avoids_unbounded hA⟩
  rw [Real.volume_Icc]
  norm_num

/-- By inner regularity, an avoiding witness may be chosen compact. -/
theorem compact_witness_iff (A : Set ℝ) :
    Erdos120For A ↔ ∃ K : Set ℝ, IsCompact K ∧ 0 < volume K ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x => a * x + b) '' A ⊆ K := by
  constructor
  · rintro ⟨E, hE, hpos, havoid⟩
    obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact hpos
    exact ⟨K, hK, hKpos, fun a b ha hs => havoid a b ha (hs.trans hKE)⟩
  · rintro ⟨K, hK, hpos, havoid⟩
    exact ⟨K, hK.isClosed.measurableSet, hpos, havoid⟩

/-- Taking the closure of the pattern does not change avoidability.
The nontrivial direction uses a *closed* witness, obtained by compactification. -/
theorem closure_pattern_iff (A : Set ℝ) :
    Erdos120For (closure A) ↔ Erdos120For A := by
  constructor
  · intro h
    obtain ⟨K, hK, hpos, havoid⟩ := (compact_witness_iff _).mp h
    refine ⟨K, hK.isClosed.measurableSet, hpos, ?_⟩
    intro a b ha hsub
    apply havoid a b ha
    have hc : Continuous (fun x : ℝ => a * x + b) := by fun_prop
    exact (image_closure_subset_closure_image hc).trans (closure_minimal hsub hK.isClosed)
  · exact pattern_mono subset_closure

/-- A nonzero affine change of the pattern preserves avoidability, including
reflections.  The same avoiding set works in either direction. -/
theorem affine_pattern_iff (A : Set ℝ) {u v : ℝ} (hu : u ≠ 0) :
    Erdos120For ((fun x => u * x + v) '' A) ↔ Erdos120For A := by
  constructor
  · rintro ⟨E, hE, hpos, havoid⟩
    refine ⟨E, hE, hpos, ?_⟩
    intro a b ha hsub
    apply havoid (a / u) (b - (a / u) * v) (div_ne_zero ha hu)
    have heq : (fun x => (a / u) * x + (b - (a / u) * v)) ''
        ((fun x => u * x + v) '' A) = (fun x => a * x + b) '' A := by
      rw [image_image]
      congr 1
      funext x
      field_simp
      ring
    rw [heq]
    exact hsub
  · rintro ⟨E, hE, hpos, havoid⟩
    refine ⟨E, hE, hpos, ?_⟩
    intro a b ha hsub
    apply havoid (a * u) (a * v + b) (mul_ne_zero ha hu)
    have heq : (fun x => a * x + b) '' ((fun x => u * x + v) '' A) =
        (fun x => (a * u) * x + (a * v + b)) '' A := by
      rw [image_image]
      congr 1
      funext x
      ring
    rw [← heq]
    exact hsub

/-- The exact negation of the definition quantifies over all positive-measure
measurable targets and permits both signs of the nonzero scale. -/
theorem not_for_iff (A : Set ℝ) :
    ¬ Erdos120For A ↔ ∀ E : Set ℝ, MeasurableSet E → 0 < volume E →
      ∃ a b : ℝ, a ≠ 0 ∧ (fun x => a * x + b) '' A ⊆ E := by
  unfold Erdos120For
  simp only [not_exists, not_and, not_forall, not_not, exists_prop]

/-- All sufficiently small scales of a finite pattern fit in a positive-measure
target, with a translation depending on the scale. -/
theorem finite_embeds_eventually (A E : Set ℝ) (hA : A.Finite)
    (hE : MeasurableSet E) (hpos : 0 < volume E) :
    ∀ᶠ a : ℝ in 𝓝 0, ∃ b : ℝ, (fun x => a * x + b) '' A ⊆ E := by
  classical
  obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact hpos
  let F : Finset ℝ := hA.toFinset
  let bad (a x : ℝ) : Set ℝ := K \ (-(a * x) +ᵥ K)
  have hlim : Tendsto (fun a : ℝ => ∑ x ∈ F, volume (bad a x)) (𝓝 0) (𝓝 0) := by
    have hpoint : ∀ x ∈ F, Tendsto (fun a : ℝ => volume (bad a x)) (𝓝 0) (𝓝 0) := by
      intro x _
      have htranslation := tendsto_measure_vadd_sdiff_isCompact_isClosed (μ := volume)
        hK hK.isClosed
      have hscale : Tendsto (fun a : ℝ => a * x) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.mul_const x).tendsto (0 : ℝ)
      simpa only [bad, measure_sdiff_neg_vadd, Function.comp_def] using
        htranslation.comp hscale
    simpa using tendsto_finsetSum F hpoint
  have hsmall : ∀ᶠ a : ℝ in 𝓝 0, (∑ x ∈ F, volume (bad a x)) < volume K :=
    (tendsto_order.1 hlim).2 _ hKpos
  filter_upwards [hsmall] with a ha
  have hnonempty : (K \ ⋃ x ∈ F, bad a x).Nonempty := by
    by_contra h
    have hcover : K ⊆ ⋃ x ∈ F, bad a x := by
      intro b hb
      by_contra hn
      exact h ⟨b, hb, hn⟩
    have hvol : volume K ≤ ∑ x ∈ F, volume (bad a x) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le F _)
    exact (not_lt_of_ge hvol) ha
  obtain ⟨b, hb, hbad⟩ := hnonempty
  refine ⟨b, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hxF : x ∈ F := by simpa [F] using hx
  have hnotbad : b ∉ bad a x := by
    intro h
    exact hbad (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hxF, h⟩⟩)
  have htranslated : b ∈ -(a * x) +ᵥ K := by
    by_contra h
    exact hnotbad ⟨hb, h⟩
  have hmem : a * x + b ∈ K := by
    have h := mem_vadd_set_iff_neg_vadd_mem.mp htranslated
    simpa only [neg_neg, vadd_eq_add] using h
  exact hKE hmem

/-- In particular the scale can be chosen strictly positive. -/
theorem finite_embeds_positively (A E : Set ℝ) (hA : A.Finite)
    (hE : MeasurableSet E) (hpos : 0 < volume E) :
    ∃ a b : ℝ, 0 < a ∧ (fun x => a * x + b) '' A ⊆ E := by
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ b : ℝ, (fun x => a * x + b) '' A ⊆ E :=
    (finite_embeds_eventually A E hA hE hpos).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ⟨b, hsub⟩, ha⟩ := (hsmall.and self_mem_nhdsWithin).exists
  exact ⟨a, b, ha, hsub⟩

/-- A finite pattern is never avoidable. -/
theorem finite_not_avoidable {A : Set ℝ} (hA : A.Finite) : ¬ Erdos120For A := by
  rintro ⟨E, hE, hpos, havoid⟩
  obtain ⟨a, b, ha, hsub⟩ := finite_embeds_positively A E hA hE hpos
  exact havoid a b (ne_of_gt ha) hsub

/-- Infinitude is a necessary condition for avoidability. -/
theorem infinite_of_avoidable {A : Set ℝ} (h : Erdos120For A) : A.Infinite := by
  intro hfinite
  exact finite_not_avoidable hfinite h

/-- It suffices to settle the statement on countable infinite patterns. -/
theorem countable_reduction :
    (∀ A : Set ℝ, A.Infinite → A.Countable → Erdos120For A) ↔
      (∀ A : Set ℝ, A.Infinite → Erdos120For A) := by
  constructor
  · intro h A hA
    obtain ⟨B, hBA, hBc, hBi⟩ := hA.exists_subset_countable_infinite
    exact pattern_mono hBA (h B hBi hBc)
  · intro h A hA _
    exact h A hA

/-- A bounded infinite real set contains an affine copy of a positive,
strictly decreasing null sequence.  The scale is actually `1` or `-1`;
the limiting point need not belong to the original set. -/
theorem bounded_infinite_normalization {A : Set ℝ} (hA : A.Infinite)
    (hbounded : Bornology.IsBounded A) :
    ∃ (g : ℕ → ℝ) (s c : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ n, 0 < g n) ∧ StrictAnti g ∧ Tendsto g atTop (𝓝 0) ∧
      (fun x : ℝ => s * x + c) '' range g ⊆ A := by
  let : Infinite A := hA.to_subtype
  obtain ⟨seq, hseq⟩ := Infinite.exists_strictMono_or_strictAnti A
  let f : ℕ → ℝ := fun n => (seq n).val
  have hmem : ∀ n, f n ∈ closure A := fun n => subset_closure (seq n).property
  obtain ⟨c, _, φ, hφ, hlim⟩ := hbounded.isCompact_closure.tendsto_subseq hmem
  let t : ℕ → ℝ := f ∘ φ
  have hlimt : Tendsto t atTop (𝓝 c) := hlim
  have htm : range t ⊆ A := by
    rintro x ⟨n, rfl⟩
    exact (seq (φ n)).property
  rcases hseq with hseq | hseq
  · have ht : StrictMono t := fun i j hij => hseq (hφ hij)
    let g : ℕ → ℝ := fun n => c - t n
    have hpos : ∀ n, 0 < g n := by
      intro n
      dsimp [g]
      have hle := ht.monotone.ge_of_tendsto hlimt (n + 1)
      have hlt := ht (Nat.lt_succ_self n)
      linarith
    have hanti : StrictAnti g := by
      intro i j hij
      dsimp [g]
      have hlt := ht hij
      linarith
    have hzero : Tendsto g atTop (𝓝 0) := by
      simpa [g] using hlimt.const_sub c
    refine ⟨g, -1, c, Or.inr rfl, hpos, hanti, hzero, ?_⟩
    have heq : (fun x : ℝ => (-1) * x + c) '' range g = range t := by
      rw [← range_comp]
      congr 1
      funext n
      dsimp [g]
      ring
    rw [heq]
    exact htm
  · have ht : StrictAnti t := fun i j hij => hseq (hφ hij)
    let g : ℕ → ℝ := fun n => t n - c
    have hpos : ∀ n, 0 < g n := by
      intro n
      dsimp [g]
      have hle := ht.antitone.le_of_tendsto hlimt (n + 1)
      have hlt := ht (Nat.lt_succ_self n)
      linarith
    have hanti : StrictAnti g := by
      intro i j hij
      dsimp [g]
      have hlt := ht hij
      linarith
    have hzero : Tendsto g atTop (𝓝 0) := by
      simpa [g] using hlimt.sub_const c
    refine ⟨g, 1, c, Or.inl rfl, hpos, hanti, hzero, ?_⟩
    have heq : (fun x : ℝ => (1 : ℝ) * x + c) '' range g = range t := by
      rw [← range_comp]
      congr 1
      funext n
      dsimp [g]
      ring
    rw [heq]
    exact htm

/-- Exact reduction to ranges of positive strictly decreasing null sequences. -/
theorem positive_null_reduction :
    (∀ f : ℕ → ℝ, (∀ n, 0 < f n) → StrictAnti f → Tendsto f atTop (𝓝 0) →
      Erdos120For (range f)) ↔ (∀ A : Set ℝ, A.Infinite → Erdos120For A) := by
  constructor
  · intro h A hA
    by_cases hb : Bornology.IsBounded A
    · obtain ⟨f, s, c, hs, hp, ha, hl, hsub⟩ := bounded_infinite_normalization hA hb
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact pattern_mono hsub ((affine_pattern_iff (range f) (u := s) (v := c) hs0).2
        (h f hp ha hl))
    · exact unbounded hb
  · intro h f _ ha _
    exact h (range f) (infinite_range_of_injective ha.injective)

/-- Any positive null sequence has a subsequence controlled by an arbitrary
positive gauge.  No monotonicity or regularity of the gauge is needed. -/
theorem exists_controlled_subsequence (f : ℕ → ℝ) (hpos : ∀ n, 0 < f n)
    (hlim : Tendsto f atTop (𝓝 0)) (δ : ℝ → ℝ) (hδ : ∀ x, 0 < x → 0 < δ x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ f (φ 0) < ε ∧
      ∀ n, f (φ (n + 1)) < δ (f (φ n)) := by
  have he : ∀ᶠ n in atTop, f n < ε := (tendsto_order.1 hlim).2 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have hstep : ∀ k : ℕ, ∃ j : ℕ, k < j ∧ f j < δ (f k) := by
    intro k
    have hevent : ∀ᶠ j in atTop, f j < δ (f k) :=
      (tendsto_order.1 hlim).2 _ (hδ (f k) (hpos k))
    obtain ⟨M, hM⟩ := eventually_atTop.1 hevent
    exact ⟨max M (k + 1),
      lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_right M (k + 1)),
      hM _ (Nat.le_max_left M (k + 1))⟩
  choose next hnext hbound using hstep
  let φ : ℕ → ℕ := fun n => Nat.rec N (fun _ k => next k) n
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    simpa [φ] using hnext (φ n)
  refine ⟨φ, hφ, ?_, ?_⟩
  · simpa [φ] using hN N le_rfl
  · intro n
    simpa [φ] using hbound (φ n)

/-- The very sparse sequence class used in the final reduction. -/
def Superlacunary (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 < f n) ∧ f 0 < (1 / 2 : ℝ) ∧
    ∀ n, f (n + 1) < f n / 2 ∧ f (n + 1) < (f n) ^ 2

/-- Positivity and half-decay already force strict decrease. -/
theorem superlacunary_strictAnti {f : ℕ → ℝ} (hf : Superlacunary f) : StrictAnti f := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hp := hf.1 n
  have hb := (hf.2.2 n).1
  linarith

/-- Half-decay forces a nonnegative sequence to converge to zero. -/
theorem half_decay_tendsto_zero (f : ℕ → ℝ) (hpos : ∀ n, 0 ≤ f n)
    (hhalf : ∀ n, f (n + 1) ≤ f n / 2) : Tendsto f atTop (𝓝 0) := by
  have hbound : ∀ n, f n ≤ f 0 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        f (n + 1) ≤ f n / 2 := hhalf n
        _ ≤ (f 0 * (1 / 2 : ℝ) ^ n) / 2 :=
          div_le_div_of_nonneg_right ih (by norm_num)
        _ = f 0 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hpow : Tendsto (fun n : ℕ => f 0 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using ht.const_mul (f 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow hpos hbound

/-- The explicit null hypothesis is redundant for superlacunary sequences. -/
theorem superlacunary_tendsto_zero {f : ℕ → ℝ} (hf : Superlacunary f) :
    Tendsto f atTop (𝓝 0) :=
  half_decay_tendsto_zero f (fun n => (hf.1 n).le) (fun n => (hf.2.2 n).1.le)

/-- A positive null sequence contains a superlacunary subsequence. -/
theorem exists_superlacunary_subsequence (f : ℕ → ℝ) (hpos : ∀ n, 0 < f n)
    (hlim : Tendsto f atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Superlacunary (f ∘ φ) := by
  obtain ⟨φ, hφ, h0, hstep⟩ := exists_controlled_subsequence f hpos hlim
    (fun x => min (x / 2) (x ^ 2)) (by
      intro x hx
      exact lt_min (div_pos hx (by norm_num)) (sq_pos_of_pos hx))
    (1 / 2) (by norm_num)
  refine ⟨φ, hφ, ?_⟩
  refine ⟨(fun n => hpos (φ n)), h0, ?_⟩
  intro n
  exact ⟨lt_of_lt_of_le (hstep n) (min_le_left _ _),
    lt_of_lt_of_le (hstep n) (min_le_right _ _)⟩

/-- Every bounded infinite real set contains, up to translation and reflection,
the range of a superlacunary sequence. -/
theorem bounded_infinite_superlacunary_subset {A : Set ℝ} (hA : A.Infinite)
    (hb : Bornology.IsBounded A) :
    ∃ (f : ℕ → ℝ) (s c : ℝ), (s = 1 ∨ s = -1) ∧ Superlacunary f ∧
      (fun x : ℝ => s * x + c) '' range f ⊆ A := by
  obtain ⟨g, s, c, hs, hp, _, hlim, hsub⟩ := bounded_infinite_normalization hA hb
  obtain ⟨φ, _, hφ⟩ := exists_superlacunary_subsequence g hp hlim
  exact ⟨g ∘ φ, s, c, hs, hφ, (image_mono (range_comp_subset_range φ g)).trans hsub⟩

/-- Restricting to the superlacunary class is logically equivalent to the full
quantified statement in the specification; neither side is proved here. -/
theorem superlacunary_reduction :
    (∀ f : ℕ → ℝ, Superlacunary f → Erdos120For (range f)) ↔
      (∀ A : Set ℝ, A.Infinite → Erdos120For A) := by
  constructor
  · intro h
    apply positive_null_reduction.mp
    intro f hp _ hl
    obtain ⟨φ, _, hφ⟩ := exists_superlacunary_subsequence f hp hl
    apply pattern_mono (A := range (f ∘ φ))
    · rintro x ⟨n, rfl⟩
      exact ⟨φ n, rfl⟩
    · exact h (f ∘ φ) hφ
  · intro h f hf
    exact h (range f) (infinite_range_of_injective (superlacunary_strictAnti hf).injective)

/-- An expanded formulation with the decrease and limit hypotheses explicitly
visible; both hypotheses follow from the preceding size conditions. -/
theorem superlacunary_reduction_explicit :
    (∀ f : ℕ → ℝ, (∀ n, 0 < f n) → f 0 < (1 / 2 : ℝ) →
      (∀ n, f (n + 1) < f n / 2 ∧ f (n + 1) < (f n) ^ 2) →
      StrictAnti f → Tendsto f atTop (𝓝 0) → Erdos120For (range f)) ↔
    (∀ A : Set ℝ, A.Infinite → Erdos120For A) := by
  constructor
  · intro h
    apply superlacunary_reduction.mp
    intro f hf
    exact h f hf.1 hf.2.1 hf.2.2 (superlacunary_strictAnti hf)
      (superlacunary_tendsto_zero hf)
  · intro h f _ _ _ ha _
    exact h (range f) (infinite_range_of_injective ha.injective)

/-- The class used in the reduction is nonempty. -/
theorem exists_superlacunary : ∃ f : ℕ → ℝ, Superlacunary f := by
  let f : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hp : ∀ n, 0 < f n := fun n => pow_pos (by norm_num) n
  have hl : Tendsto f atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨φ, _, hφ⟩ := exists_superlacunary_subsequence f hp hl
  exact ⟨f ∘ φ, hφ⟩

/-- The closure of a convergent sequence is its range together with its limit. -/
theorem closure_range_of_tendsto (f : ℕ → ℝ) (c : ℝ)
    (hlim : Tendsto f atTop (𝓝 c)) :
    closure (range f) = insert c (range f) := by
  apply subset_antisymm
  · exact closure_minimal (subset_insert c (range f)) hlim.isCompact_insert_range.isClosed
  · apply insert_subset ?_ subset_closure
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => mem_range_self n)

/-- For a null sequence the limit point may be included in the pattern. -/
theorem null_insert_iff (f : ℕ → ℝ) (hlim : Tendsto f atTop (𝓝 0)) :
    Erdos120For (insert 0 (range f)) ↔ Erdos120For (range f) := by
  rw [← closure_range_of_tendsto f 0 hlim]
  exact closure_pattern_iff _

/-- Each compactified test pattern is infinite, countable, compact, and null. -/
theorem superlacunary_compact_pattern {f : ℕ → ℝ} (hf : Superlacunary f) :
    IsCompact (insert 0 (range f)) ∧ (insert 0 (range f)).Infinite ∧
      (insert 0 (range f)).Countable ∧ volume (insert 0 (range f)) = 0 := by
  have hc : (insert 0 (range f)).Countable := (countable_range f).insert 0
  exact ⟨(superlacunary_tendsto_zero hf).isCompact_insert_range,
    (infinite_range_of_injective (superlacunary_strictAnti hf).injective).mono
      (subset_insert 0 (range f)), hc, hc.measure_zero volume⟩

/-- The compactified sequence is nowhere dense as well as null. -/
theorem superlacunary_compact_nowhere_dense {f : ℕ → ℝ} (hf : Superlacunary f) :
    IsNowhereDense (insert 0 (range f)) := by
  obtain ⟨hc, _, _, hzero⟩ := superlacunary_compact_pattern hf
  exact IsNowhereDense.of_isClosed_null hc.isClosed hzero

/-- Equivalent version where the test patterns themselves are compact. -/
theorem compact_superlacunary_reduction :
    (∀ f : ℕ → ℝ, Superlacunary f → Erdos120For (insert 0 (range f))) ↔
      (∀ A : Set ℝ, A.Infinite → Erdos120For A) := by
  constructor
  · intro h
    apply superlacunary_reduction.mp
    intro f hf
    exact (null_insert_iff f (superlacunary_tendsto_zero hf)).mp (h f hf)
  · intro h f hf
    exact (null_insert_iff f (superlacunary_tendsto_zero hf)).mpr
      ((superlacunary_reduction.mpr h) f hf)

/-- A counterexample exists iff one exists in the superlacunary class; this
is only a conditional reformulation, not a counterexample. -/
theorem counterexample_reduction :
    (¬ (∀ A : Set ℝ, A.Infinite → Erdos120For A)) ↔
      ∃ f : ℕ → ℝ, Superlacunary f ∧ ¬ Erdos120For (range f) := by
  rw [← superlacunary_reduction]
  simp only [not_forall, exists_prop]

/-- If there is a counterexample, there is a compact countable null
nowhere-dense one; conversely such a set would be a counterexample. -/
theorem compact_counterexample_reduction :
    (¬ (∀ A : Set ℝ, A.Infinite → Erdos120For A)) ↔
      ∃ B : Set ℝ, IsCompact B ∧ B.Infinite ∧ B.Countable ∧ volume B = 0 ∧
        IsNowhereDense B ∧ ¬ Erdos120For B := by
  constructor
  · intro h
    obtain ⟨f, hf, hn⟩ := counterexample_reduction.mp h
    obtain ⟨hc, hi, hcount, hzero⟩ := superlacunary_compact_pattern hf
    refine ⟨insert 0 (range f), hc, hi, hcount, hzero,
      superlacunary_compact_nowhere_dense hf, ?_⟩
    intro hfor
    exact hn ((null_insert_iff f (superlacunary_tendsto_zero hf)).mp hfor)
  · rintro ⟨B, _, hinf, _, _, _, hnot⟩ hall
    exact hnot (hall B hinf)

#print axioms pattern_mono
#print axioms unit_interval_avoids_unbounded
#print axioms unbounded
#print axioms compact_witness_iff
#print axioms closure_pattern_iff
#print axioms affine_pattern_iff
#print axioms not_for_iff
#print axioms finite_embeds_eventually
#print axioms finite_embeds_positively
#print axioms finite_not_avoidable
#print axioms infinite_of_avoidable
#print axioms countable_reduction
#print axioms bounded_infinite_normalization
#print axioms positive_null_reduction
#print axioms exists_controlled_subsequence
#print axioms Superlacunary
#print axioms superlacunary_strictAnti
#print axioms half_decay_tendsto_zero
#print axioms superlacunary_tendsto_zero
#print axioms exists_superlacunary_subsequence
#print axioms bounded_infinite_superlacunary_subset
#print axioms superlacunary_reduction
#print axioms superlacunary_reduction_explicit
#print axioms exists_superlacunary
#print axioms closure_range_of_tendsto
#print axioms null_insert_iff
#print axioms superlacunary_compact_pattern
#print axioms superlacunary_compact_nowhere_dense
#print axioms compact_superlacunary_reduction
#print axioms counterexample_reduction
#print axioms compact_counterexample_reduction

end Erdos120.Reduction
