import Submission.Proof713.LatinExtract713.Inputs
import Submission.Proof713.LatinExtract713.Limit

/-! # Midpoint contradiction from near-linear graph sequence data

`Normalized.eventually_contains_at_midpoint` composes clean-net extraction,
the exact-size table adapter, and Latin order rigidity. Its raw edge form
also accepts an upper bound on the maximum degree only. There is no
input about average squared degrees, a vanishing net-loss rate, or the
existence of a good index common to a sequence of error parameters.
-/

namespace Erdos713.LatinExtract
open Filter Topology SimpleGraph Erdos713.Twins
open scoped Classical

/-- A quotient with `2*b/n → 1` still grows after discarding the unmatched
part of the host. The hypothesis is allowed to hold along any filter. -/
theorem quotient_grows_of_double {ι : Type*} {l : Filter ι} {n b : ι → ℕ}
    (hn : Tendsto n l atTop) (hdouble : Tendsto (fun k ↦ 2 * (b k : ℝ) / (n k : ℝ)) l (𝓝 1)) :
    Tendsto b l atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [hn.eventually_ge_atTop (4*m), hn.eventually_gt_atTop 0,
    hdouble.eventually_const_lt (by norm_num : 1 / (2 : ℝ) < 1)] with k hm hp h
  have hpos : 0 < (n k : ℝ) := by exact_mod_cast hp
  have hbound := (lt_div_iff₀ hpos).mp h
  have hl : 4 * (m : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hm
  exact_mod_cast (show (m : ℝ) ≤ (b k : ℝ) by linarith)

variable {U : ℕ → Type*} [∀ k, Fintype (U k)]
variable {J : (k : ℕ) → SimpleGraph (U k)} {D t : ℕ → ℕ}

/-- `10^40` is the fixed reciprocal hole fraction required by Stability. -/
theorem Normalized.eventually_contains_at_midpoint (H : Normalized J D)
    (hb : Tendsto (fun k ↦ ordR (U k) / (2 * (4 : ℝ)^t k)) atTop (𝓝 1)) :
    ∀ᶠ k in atTop, Binary.D ⊑ J k :=
  eventually_contains_of_midpoint_net hb H.cap (eventually_cleanNet_nat H (10^40) (by positivity))

/-- In particular there is no frequently split-Fano-free subsequence. -/
theorem Normalized.no_free_at_midpoint (H : Normalized J D)
    (hb : Tendsto (fun k ↦ ordR (U k) / (2 * (4 : ℝ)^t k)) atTop (𝓝 1))
    (hf : ∃ᶠ k in atTop, Binary.D.Free (J k)) : False := by
  obtain ⟨k, f, c⟩ := (hf.and_eventually (H.eventually_contains_at_midpoint hb)).exists
  exact f c

/-- Direct entry point for `2E/(b√b) → 1`, the ordered off-diagonal excess,
and an eventual one-sided cap `Δ ≤ (1+η)√b`. Uses the actual `maxDegree` and
works also for dependent types of quotient representatives. -/
theorem eventually_contains_at_midpoint_edges (η : ℕ → ℝ)
    (hn : Tendsto (fun k ↦ Fintype.card (U k)) atTop atTop)
    (hb : Tendsto (fun k ↦ ordR (U k) / (2 * (4 : ℝ)^t k)) atTop (𝓝 1))
    (hE : Tendsto (fun k ↦ 2 * ((J k).edgeFinset.card : ℝ) / (ordR (U k) * √(ordR (U k)))) atTop (𝓝 1))
    (hB : Tendsto (fun k ↦ (excess (J k) 1 : ℝ) / ordR (U k)^2) atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hΔ : ∀ᶠ k in atTop, ((J k).maxDegree : ℝ) ≤ (1+η k) * √(ordR (U k))) :
    ∀ᶠ k in atTop, Binary.D ⊑ J k :=
  (normalized_of_edge_cap η hn hE hB hη hΔ).eventually_contains_at_midpoint hb

/-- Version for a quotient represented on an arbitrary finite type: the two
relative order estimates on the *host* give both order inputs for the quotient. -/
theorem no_free_at_midpoint_quotient {n : ℕ → ℕ} (η : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hdouble : Tendsto (fun k ↦ 2 * ordR (U k) / (n k : ℝ)) atTop (𝓝 1))
    (horder : Tendsto (fun k ↦ (n k : ℝ) / (4 * (4 : ℝ)^t k)) atTop (𝓝 1))
    (hE : Tendsto (fun k ↦ 2 * ((J k).edgeFinset.card : ℝ) / (ordR (U k) * √(ordR (U k)))) atTop (𝓝 1))
    (hB : Tendsto (fun k ↦ (excess (J k) 1 : ℝ) / ordR (U k)^2) atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hΔ : ∀ᶠ k in atTop, ((J k).maxDegree : ℝ) ≤ (1+η k) * √(ordR (U k)))
    (hfree : ∃ᶠ k in atTop, Binary.D.Free (J k)) : False :=
  (normalized_of_edge_cap η (quotient_grows_of_double hn hdouble) hE hB hη hΔ).no_free_at_midpoint
    (quotient_midpoint_scale hdouble horder) hfree

end Erdos713.LatinExtract
