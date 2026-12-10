import Submission.E66Good
import Submission.E66SparseCover

/-! Final sparse-key thinning for a deterministic certificate. -/
noncomputable section
open Filter MeasureTheory Real Finset AdditiveCombinatorics
open scoped Topology
namespace E66Certificate

/-- With an exponent larger than the counting rate `log 2`, the sparse families need no
compression at all. -/
def SparseTail (h : Host) (P : Parts h) : Prop := ∀ i : Fin 2, ∀ ε > (0:ℝ),
  ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t, (keyLaw h.bias).real
    {ω | ε * t ≤ score h n (P.bad i n) ω} ≤ exp (-(2:ℝ) * t)

lemma ae_tendsto_bad_of_tail (h : Host) (P : Parts h) (ht : SparseTail h P) (i : Fin 2) :
    ∀ᵐ ω ∂keyLaw h.bias, Tendsto (fun n : ℕ ↦ score h n (P.bad i n) ω / log n) atTop (𝓝 0) := by
  apply ae_tendsto_real
  intro ε hε _
  let η := ε * log 2
  have hη : 0 < η := mul_pos hε (log_pos (by norm_num))
  let fail (t n : ℕ) := {ω | η * t ≤ score h n (P.bad i n) ω}
  have H := ae_avoid_unions (keyLaw h.bias) band fail (by norm_num : (1:ℝ) < 2)
    (by norm_num : 0 ≤ (1:ℝ)) (Eventually.of_forall band_card_le_exp)
    (by simpa only [one_mul] using ht i η hη)
  filter_upwards [H] with ω hω
  have hscore : ∀ᶠ n : ℕ in atTop, score h n (P.bad i n) ω < ε * log n := by
    apply eventually_bands_iff.mp
    filter_upwards [hω] with t ht
    intro n hn
    have hev : score h n (P.bad i n) ω < η * t := lt_of_not_ge (ht n hn)
    calc
      _ < η * t := hev
      _ = ε * (t * log 2) := by dsimp [η]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (band_log_le hn) hε.le
  filter_upwards [hscore, eventually_log_nat_pos] with n hn hlog
  rw [sub_zero, abs_of_nonneg (div_nonneg (score_nonneg _ _ _ _) hlog.le)]
  exact (div_lt_iff₀ hlog).mpr hn

/-- All three limits hold on the same probability-one set of infinite outcomes. Twice the
unordered main term is the full ordered limit; the only possible diagonal costs `1/log n`. -/
theorem ae_tendsto_sumRep_of_tail (h : Host) (P : Parts h) {c : ℝ} (hc : 0 < c)
    (hb : Bounds h P c) (ht : SparseTail h P) : ∀ᵐ ω ∂keyLaw h.bias,
    Tendsto (fun n : ℕ ↦ (sumRep (retained h ω) n : ℝ) / log n) atTop (𝓝 (2*c)) := by
  filter_upwards [ae_tendsto_good h P hc hb, ae_tendsto_bad_of_tail h P ht 0,
    ae_tendsto_bad_of_tail h P ht 1] with ω hg h₀ h₁
  have hlog : Tendsto (fun n : ℕ ↦ 1 / log n) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hupper := ((((hg.add h₀).add h₁).add hb.negligible).const_mul 2).add hlog
  simp only [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg.const_mul 2) hupper
  · filter_upwards [eventually_log_nat_pos] with n hn
    have hle := div_le_div_of_nonneg_right (score_sandwich h P n ω).1 hn.le
    simpa only [mul_div_assoc] using hle
  · filter_upwards [eventually_log_nat_pos] with n hn
    have hle := div_le_div_of_nonneg_right (score_sandwich h P n ω).2 hn.le
    simpa only [add_div, mul_div_assoc] using hle

/-- The overlap and tiny-mass fields of the deterministic certificate imply the required
probability estimate for *both* sparse families, on every large dyadic band. -/
theorem sparseTail_of_bounds (h : Host) (P : Parts h) {c : ℝ} (hb : Bounds h P c) : SparseTail h P := by
  intro i ε hε
  filter_upwards [hb.D_small i, hb.bounded_bad_degree i, hb.tiny i (8/ε) (by positivity)] with t hD hdeg hm
  intro n hn
  exact sparse_score_upper h n (P.bad i n) hε (hb.D_pos i t) hD (P.bad_noLoop i n)
    (hdeg n hn) (hm n hn)

/-- The deterministic certificate suffices: one realization of the *same* independent key coins
works for every sufficiently large target at each precision. The factor two passes from unordered
off-diagonal pairs to `AdditiveCombinatorics.sumRep`, the number of ordered representations. -/
theorem certificate_suffices (h : Host) (P : Parts h) {c : ℝ} (hc : 0 < c) (hb : Bounds h P c) :
    ∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 (2*c)) := by
  obtain ⟨ω, hω⟩ := (ae_tendsto_sumRep_of_tail h P hc hb (sparseTail_of_bounds h P hb)).exists
  exact ⟨retained h ω, hω⟩

end E66Certificate

export E66Certificate (certificate_suffices)
