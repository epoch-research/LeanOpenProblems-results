import FormalConjecturesUtil

/-! # Uniformizing a subsequential inverse theorem on bounded words

The witnesses may vary with the height; neither a fixed dimension nor attainment
of any minimum is required. All sequences use `atTop` on the natural numbers. -/

namespace Erdos773.UniformInverse

open Filter

/-- Lower subpower size relative to a height sequence. -/
def Significant (N a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, N n ^ (-ε) ≤ a n

/-- Upper subpower cost relative to a height sequence. -/
def Cheap (N a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a n ≤ N n ^ ε

lemma Significant.mono {N a b : ℕ → ℝ} (h : Significant N a)
    (hab : ∀ᶠ n in atTop, a n ≤ b n) : Significant N b := by
  intro ε hε
  filter_upwards [h ε hε, hab] with n hn hb using hn.trans hb

lemma Significant.subseq {N a : ℕ → ℝ} (h : Significant N a)
    {s : ℕ → ℕ} (hs : StrictMono s) : Significant (N ∘ s) (a ∘ s) := by
  intro ε hε
  exact hs.tendsto_atTop.eventually (h ε hε)

lemma Significant.inv_cheap {N a : ℕ → ℝ} (h : Significant N a)
    (hN : ∀ᶠ n in atTop, 0 < N n) : Cheap N (fun n => (a n)⁻¹) := by
  intro ε hε
  filter_upwards [h ε hε, hN] with n hn hNn
  rw [Real.rpow_neg hNn.le] at hn
  simpa using inv_anti₀ (inv_pos.mpr <| Real.rpow_pos_of_pos hNn ε) hn

lemma Significant.half {N a : ℕ → ℝ} (h : Significant N a) (hN : Tendsto N atTop atTop) :
    Significant N (fun n => a n / 2) := by
  intro ε hε
  have hε' : 0 < ε / 2 := by linarith
  have hlarge : ∀ᶠ n in atTop, 2 ≤ (N n)^(ε/2) :=
    ((tendsto_rpow_atTop hε').comp hN).eventually_ge_atTop _
  filter_upwards [h (ε/2) hε', hlarge, hN.eventually_gt_atTop 0] with n hn hlarge hn0
  have hone : N n ^ (-(ε / 2)) = (N n ^ (-ε)) * (N n ^ (ε / 2)) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  rw [hone] at hn
  have := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hn0.le (-ε))
  linarith

/-- If every sequence of actual witnesses at arbitrarily thinned heights has
significant bias, the lower bias bound holds *simultaneously for all witnesses*
at each large height, for any prescribed exponent. -/
theorem uniform_eventually {N : ℕ → ℝ} {X : ℕ → Type*}
    {hits : (k : ℕ) → X k → Prop} {bias : (k : ℕ) → X k → ℝ}
    (hinv : ∀ (s : ℕ → ℕ), StrictMono s → ∀ w : (n : ℕ) → X (s n),
      (∀ n, hits (s n) (w n)) → Significant (N ∘ s) (fun n => bias (s n) (w n)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w, hits n w → N n ^ (-ε) ≤ bias n w := by
  classical
  by_contra! h
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop h
  choose w hw hsmall using hbad
  have he := hinv s hs w hw ε hε
  obtain ⟨n, hn⟩ := he.exists
  exact (not_lt_of_ge hn) (hsmall n)

/-- Uniform budget at a height, capped by one. The explicit cap also covers an empty
level. Uses the infimum, *not* a minimizer. -/
noncomputable def budget {X : ℕ → Type*} (hits : (k : ℕ) → X k → Prop)
    (bias : (k : ℕ) → X k → ℝ) (n : ℕ) : ℝ :=
  sInf (insert 1 (bias n '' {w | hits n w}))

lemma budget_le_one {X : ℕ → Type*} {hits : (k : ℕ) → X k → Prop}
    {bias : (k : ℕ) → X k → ℝ} {n : ℕ} (hb : ∀ w, hits n w → 0 ≤ bias n w) :
    budget hits bias n ≤ 1 := by
  apply csInf_le _ (Set.mem_insert _ _)
  refine ⟨0, ?_⟩
  intro x hx
  rcases hx with rfl | ⟨w, hw, rfl⟩
  · exact zero_le_one
  · exact hb w hw

lemma budget_le_bias {X : ℕ → Type*} {hits : (k : ℕ) → X k → Prop}
    {bias : (k : ℕ) → X k → ℝ} {n : ℕ} {w : X n} (hw : hits n w)
    (hb : ∀ v, hits n v → 0 ≤ bias n v) : budget hits bias n ≤ bias n w := by
  apply csInf_le _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hw))
  refine ⟨0, ?_⟩
  intro x hx
  rcases hx with rfl | ⟨w, hw, rfl⟩
  · exact zero_le_one
  · exact hb w hw

theorem significant_budget {N : ℕ → ℝ} {X : ℕ → Type*}
    {hits : (k : ℕ) → X k → Prop} {bias : (k : ℕ) → X k → ℝ}
    (hN : ∀ᶠ n in atTop, 1 ≤ N n)
    (hinv : ∀ (s : ℕ → ℕ), StrictMono s → ∀ w : (n : ℕ) → X (s n),
      (∀ n, hits (s n) (w n)) → Significant (N ∘ s) (fun n => bias (s n) (w n))) :
    Significant N (budget hits bias) := by
  intro ε hε
  filter_upwards [uniform_eventually hinv ε hε, hN] with n hn hNn
  apply le_csInf (Set.insert_nonempty ..)
  simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_ofPred_eq]
  exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hNn (neg_nonpos.mpr hε.le), hn⟩

/-- Sequence-level regularity interface. Given a bounded four-word inverse on
all subsequences, choose a single strictly positive, subpower-reciprocal bias
tolerance for ANY prescribed significance threshold. On large heights, for
ALL admissible tests of sub-tolerance bias the count falls below that threshold. -/
theorem exists_tolerance {N : ℕ → ℝ} {X : ℕ → Type*}
    {ok : (k : ℕ) → X k → Prop} {count bias : (k : ℕ) → X k → ℝ}
    (hN : Tendsto N atTop atTop) (hnonneg : ∀ n w, ok n w → 0 ≤ bias n w)
    (hinv : ∀ (s : ℕ → ℕ), StrictMono s → ∀ w : (n : ℕ) → X (s n),
      (∀ n, ok (s n) (w n)) → Significant (N ∘ s) (fun n => count (s n) (w n)) →
      Significant (N ∘ s) (fun n => bias (s n) (w n)))
    {d : ℕ → ℝ} (hd : Significant N d) :
    ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n ∧ τ n ≤ 1) ∧ Cheap N (fun n => (τ n)⁻¹) ∧
      Significant N τ ∧ ∀ᶠ n in atTop, ∀ w, ok n w → bias n w ≤ τ n → count n w < d n := by
  classical
  let hits n (w : X n) : Prop := ok n w ∧ d n ≤ count n w
  let B := budget hits bias
  have hB : Significant N B := significant_budget (hN.eventually_ge_atTop 1) <| by
    intro s hs w hw
    apply hinv s hs w (fun n => (hw n).1)
    exact (hd.subseq hs).mono (Eventually.of_forall fun n => (hw n).2)
  have hB₁ (n) : B n ≤ 1 := budget_le_one fun w hw => hnonneg n w hw.1
  let τ n := if 0 < B n then B n / 2 else 1
  have hτ (n) : B n / 2 ≤ τ n := by
    dsimp [τ]; split_ifs with h
    · rfl
    · linarith
  have hpos : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [hB 1 one_pos, hN.eventually_gt_atTop 0] with n hn hn0
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hn
  have hlarge := (hB.half hN).mono (Eventually.of_forall hτ)
  refine ⟨τ, ?_, hlarge.inv_cheap (hN.eventually_gt_atTop 0), hlarge, ?_⟩
  · intro n
    dsimp [τ]; split_ifs with h
    · exact ⟨by positivity, by linarith [hB₁ n]⟩
    · norm_num
  filter_upwards [hpos] with n hBn
  intro w hw hb
  by_contra! h
  have hl : B n ≤ bias n w := budget_le_bias (show hits n w from ⟨hw, h⟩)
    (fun v hv => hnonneg n v hv.1)
  dsimp [τ] at hb; rw [if_pos hBn] at hb; linarith

end Erdos773.UniformInverse
