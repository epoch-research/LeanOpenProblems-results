import Submission.Sweep
import Submission.Resampling

/-! Preparing the distant pools by resampling the translations of a single block. -/
namespace Erdos66.Book
open Finset Real Filter

variable {B : Book} {q : Params} {b : ℕ}

private lemma sparse_sub {s s' : Finset ℤ} (hs : Sparse q b s) (h : s' ⊆ s) :
    Sparse q b s' where
  span x hx y hy := hs.span x (h hx) y (h hy)
  prog J hJ r := (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans
    (hs.prog J hJ r)

/-- The cutoff for the full pool grows exponentially, uniformly in the book. -/
private lemma light_cutoff (w : B.Window q b b) :
    exp (q.α/30*b) ≤ √(B.C b : ℝ) * exp (-(q.α*b)/10) := by
  have hc : 0 < √(B.C b : ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr (B.C_pos b))
  rw [← le_log_iff_exp_le (mul_pos hc (exp_pos _)), log_mul hc.ne' (exp_pos _).ne',
    log_sqrt (Nat.cast_nonneg _), log_exp]
  unfold Params.α
  linarith only [w.lowLo, mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]

/-- Use the same moment order for the full sparse set (empty common prefix)
and for every low class (the entire low prefix). -/
private lemma light_tail (step : FarStep) (q : Params) :
    ∃ t : ℕ, ∀ᶠ b : ℕ in atTop, ∀ B : Book, B.Valid q b → Set.InjOn B.rank (B.live b) →
      ∀ s : Finset ℤ, Sparse q b s → ∀ μ : Law Table, μ.Indep (B.nodes b) B.shifts →
        μ.prob (fun τ ↦ ¬B.light q b t (B.survivors τ b s)) ≤
          (1 + (B.C b : ℝ)) * exp (-(12*b:ℝ)) := by
  have hr : 0 < q.α/30 := div_pos q.hα (by norm_num)
  obtain ⟨t, ht⟩ := exists_nat_ge (max 1 (12 / (q.α/30)))
  obtain ⟨ht₁, ht'⟩ := max_le_iff.mp ht
  have ht₂ : 2 ≤ 2 * (t : ℝ) := by linarith only [ht₁]
  have htα : 12 ≤ t * (q.α/30) := (div_le_iff₀ hr).mp ht'
  have he : Tendsto (fun b : ℕ ↦ exp (q.α/30*b)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop)
  refine ⟨t, ?_⟩
  filter_upwards [step q t, he.eventually_ge_atTop (2*t)] with b hstep hb
  intro B hv hinj s hs μ hμ
  specialize hstep B hv hinj
  let H := √(B.C b : ℝ) * exp (-(q.α*b)/10)
  have hH : 2*t ≤ H := hb.trans (light_cutoff (hv b (q.refl b)))
  have htpos : 0 < 2 * (t : ℝ) := lt_of_lt_of_le (by norm_num) ht₂
  let S (l : ℕ) := s.filter fun y ↦ B.low b y = l
  let P (τ : Table) := H ≤ ((B.survivors τ b s).card : ℝ)
  let Q (l : ℕ) (τ : Table) := 2 * (t : ℝ) ≤ ((B.survivors τ b (S l)).card : ℝ)
  rw [add_mul, one_mul]
  refine (μ.prob_mono ?_).trans ((μ.prob_or_le P (fun τ ↦ ∃ l ∈ range (B.C b), Q l τ)).trans
    (add_le_add ?_ (μ.union_bound (range (B.C b)) Q (by rw [card_range])
      (exp_pos _).le (fun _ h ↦ h) ?_)))
  · intro τ h
    unfold light at h
    rcases not_and_or.mp h with h | h
    · exact Or.inl (not_le.mp h).le
    · push Not at h
      obtain ⟨l, hl, hcard⟩ := h
      refine Or.inr ⟨l, hl, ?_⟩
      unfold Q S survivors
      rw [filter_comm]
      exact_mod_cast hcard.le
  · have hA : 0 ≤ B.farCost q b 0 := by unfold farCost; positivity
    refine tree_decay hμ (hstep s hs 0 (Nat.zero_le _) (by simp [Same])) hA
      (htpos.trans_le hH) hH htα ?_
    refine (mul_le_mul_of_nonneg_right (ht₂.trans hb) hA).trans_eq ?_
    have hbase : B.base 0 = 1 := by simp [base, moduli]
    unfold H
    rw [farCost, hbase, Nat.cast_one, div_one, mul_left_comm,
      mul_left_comm (exp (-(q.α/30*b))), ← exp_add, ← exp_add]
    congr 2
    ring
  · intro l _
    have hs' : Sparse q b (S l) := sparse_sub hs (filter_subset _ _)
    have hsame : ∀ x ∈ S l, ∀ y ∈ S l, B.Same (range (B.lo b)) x y := by
      intro x hx y hy
      exact (B.low_eq b x y).mp ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    refine tree_decay hμ (hstep (S l) hs' (B.lo b) le_rfl hsame)
      (by unfold farCost; positivity) htpos le_rfl htα ?_
    rw [farCost, ← C, div_self (Nat.cast_pos.mpr (B.C_pos b)).ne', sqrt_one, one_mul, mul_comm]
    refine mul_le_mul (exp_le_exp.mpr ?_) ht₂ (by norm_num) (exp_pos _).le
    linarith only [mul_nonneg q.hα.le (Nat.cast_nonneg (α := ℝ) b)]

/-- With the earlier blocks fixed, `Past` makes every distant pool sparse.
Only the current translations need to be sampled to test all these pools. -/
theorem far_ready (step : FarStep) (q : Params) :
    ∃ t : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (B : Book), B.Valid q b → Set.InjOn B.rank (B.live b) →
      ∀ (b₀ : ℕ) (u : Table) (ω : Key → Bool) (μ : Law Table), μ.Indep (B.nodes b) B.shifts →
        μ.prob (fun τ ↦ Past (B.chosen τ u ω) b₀ b ∧ ¬B.ready τ u ω q b₀ b t) ≤ 1/(b:ℝ)^3 := by
  obtain ⟨t, htail⟩ := light_tail step q
  refine ⟨t, ?_⟩
  have he : Tendsto (fun b : ℕ ↦ exp b) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htail, targets_le, he.eventually_ge_atTop 2,
    exp_error (by norm_num : (4:ℝ) < 12)] with b hb htargets htwo herr
  intro B hv hinj b₀ u ω μ hμ
  have hC : 1 + (B.C b : ℝ) ≤ exp (2*b) := by
    rw [two_mul, exp_add]
    linarith only [(hv b (q.refl b)).low_size, htwo,
      mul_le_mul_of_nonneg_right htwo (exp_pos (b:ℝ)).le]
  have hbound : exp (2*b) * ((1 + (B.C b : ℝ)) * exp (-(12*b:ℝ))) ≤ 1/(b:ℝ)^3 := by
    rw [show (4:ℝ)*b = 2*b + 2*b by ring, exp_add, mul_assoc] at herr
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (exp_pos _).le)
      (exp_pos _).le).trans herr
  refine hμ.resample_bound _ _ ?_
  intro σ ν hν
  have fixed (τ : Table) (heq : ∀ i ∉ B.nodes b, τ i = σ i) :
      ∀ a < b, B.chosen τ u ω a = B.chosen σ u ω a := fun _ ha ↦ earlier_shift ha heq u ω
  by_cases hp : Past (B.chosen σ u ω) b₀ b
  · let Q (n : ℤ) (τ : Table) :=
      ¬B.light q b t (B.survivors τ b (pool (B.chosen σ u ω) q b₀ b n))
    refine (ν.union_bound _ Q htargets (by positivity) ?_ ?_).trans hbound
    · rintro τ ⟨heq, -, hbad⟩
      unfold ready at hbad
      push Not at hbad
      obtain ⟨n, hn, h⟩ := hbad
      rw [pool_congr (fixed τ heq) q b₀ n] at h
      exact ⟨n, hn, h⟩
    · intro n _
      exact hb B hv hinj _ (sparse_pool (B.fits σ u ω) hp n) ν hν
  · refine (ν.prob_mono (Q := fun _ ↦ False) ?_).trans ?_
    · rintro τ ⟨heq, hpτ, -⟩
      apply hp
      intro a ha n
      rw [← fixed τ heq a (mem_Ico.mp ha).2]
      exact hpτ a ha n
    · simp only [Law.prob, if_false, Law.avg_const]
      positivity

end Erdos66.Book
