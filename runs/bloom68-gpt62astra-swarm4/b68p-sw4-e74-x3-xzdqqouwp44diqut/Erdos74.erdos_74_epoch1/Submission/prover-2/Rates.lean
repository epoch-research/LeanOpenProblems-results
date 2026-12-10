import Submission.Shells
import Submission.Compress
import Submission.Compact

namespace Erdos74
open Filter SimpleGraph

private def B (j : ℕ) := j + witnessBound (2*(j+1)) (radius (j+1)) j

private theorem B_ex (n : ℕ) : ∃ j, n ≤ B j := ⟨n, Nat.le_add_right ..⟩
private noncomputable def rate (n : ℕ) := Nat.find (B_ex n)
private theorem rate_tendsto : Tendsto rate atTop atTop := by
  refine tendsto_atTop.mpr fun t => eventually_atTop.mpr ⟨(∑ j ∈ Finset.range t, B j)+1, ?_⟩
  intro n hn
  by_contra! h
  have hj := Finset.single_le_sum (f := B) (fun j _ => Nat.zero_le (B j)) (Finset.mem_range.mpr h)
  have hb : n ≤ B (rate n) := Nat.find_spec (B_ex n)
  omega

private theorem rate_bound {t n : ℕ} (h : n ≤ witnessBound (2*(t+1)) (radius (t+1)) t) :
    rate n ≤ t :=
 Nat.find_min' _ (h.trans (Nat.le_add_left ..))

theorem counter_rate.{u} : ∃ (f : ℕ → ℕ), Tendsto f atTop atTop ∧ ∀ {V : Type u} (G : SimpleGraph V),
    (∀ S : Finset V, FewOn G (S : Set V) (f S.card)) → G.chromaticNumber ≠ ⊤ := by
  refine ⟨rate, rate_tendsto, ?_⟩
  intro V G hg
  apply chromaticNumber_ne_top_iff_exists.mpr
  refine ⟨4, fourColor_of_finite G (fourColor_on_finset_of_local_red G ?_)⟩
  intro t D hD
  apply compress D hD
  intro S hS
  obtain ⟨c, b, hb, hc⟩ := hg S
  exact ⟨c, b, hb.trans (rate_bound hS), hc⟩

end Erdos74
