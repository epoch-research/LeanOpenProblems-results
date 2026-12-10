import Submission.MatchRayChain773
import Submission.OneSlotInverse773
import Submission.RayLagDivisor773

/-! # From the physical raw matched-row law and the group-ray law to the inverse threshold

Both incoming assertions are about actual configurations: `RawRule` is on the
original (unreduced) four words, while `RayRule` only concerns two separate
sparse lag-frequency graphs. All budget choices are subsequence-stable.
-/
namespace Erdos773.MatchBudgetLaw
open Filter Finset InverseTubeLaw

/-- The only arithmetic divisor maximum used at the BSG boundary is subpower
uniformly over the original normalization height, not over the short labels. -/
theorem cheap_divisors {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    CheapNat N (fun k => FrameLag.maxTau (2*N k)) := by
  refine ⟨?_,fun ε hε => ?_⟩
  · filter_upwards [hn.eventually_gt_atTop 0] with k hnk
    have hi : (1:ℕ) ∈ Icc 1 (2*N k) := mem_Icc.mpr ⟨le_rfl,by omega⟩
    have h := le_sup (f := fun j : ℕ => j.divisors.card) hi
    change (1:ℝ) ≤ ↑((Icc 1 (2*N k)).sup fun j : ℕ => j.divisors.card)
    exact_mod_cast (by simpa using h : (1:ℕ) ≤ _)
  · filter_upwards [hn.eventually (RayLag.eventually_dBound_scaled_pow 2 1 hε)] with k h
    simpa only [pow_one,RayLag.dBound,FrameLag.maxTau] using h

/-- One physical target's finite ordinary peaks, for every bounded input on a
subsequence. The target extension and all signs occur inside `RawAt`. -/
def RawRule (M H N : ℕ → ℕ) (T : (k : ℕ) → Words (N k) → ℝ) (i : Fin 4) : Prop :=
  ∀ (s : ℕ → ℕ), StrictMono s → ∀ (w : (k : ℕ) → Words (N (s k))),
    (∀ k, Bounded (w k)) → ∀ (D : ℕ → ℝ), Slow (N ∘ s) D →
    (∀ k, 1/D k ≤ |T (s k) (w k)|) →
      ∃ C₀ r : ℕ → ℝ, Slow (N ∘ s) C₀ ∧ Slow (N ∘ s) r ∧
        ∀ᶠ k in atTop, RawAt (M (s k)) (H (s k)) (N (s k)) (C₀ k) (r k) (w k i)

/-- Literal one-slot inverse at the original signed extension. The geometric
rule may use different budgets on each subsequence. -/
theorem oneSlot {M H N : ℕ → ℕ} {T : (k : ℕ) → Words (N k) → ℝ} {i : Fin 4}
    (hn : Tendsto N atTop atTop) (raw : RawRule M H N T i)
    (ray : ∀ s : ℕ → ℕ, StrictMono s → RayRule (M ∘ s) (H ∘ s) (N ∘ s)) : TubeInverseAt N T i := by
  intro s hs w hw D hD hit
  have hn' := hn.comp hs.tendsto_atTop
  obtain ⟨C₀,r,hC,hr,hwit⟩ := raw s hs w hw D hD hit
  exact tube_seq_of_raw hn' hC hr (cheap_divisors hn') (ray s hs) (fun k => w k i) (fun k => hw k i) hwit

/-- Complete budget uniformity and all physical target slots for the genuine
flat prime law. This last reduction does not assume symmetry of selected hosts. -/
theorem thresholds {M H N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (P : ℕ → Finset ℕ) (S V : ℕ → ℕ) (i : Fin 4)
    (raw : RawRule M H N (fun k => flatPhysical (N k) (P k) (S k) (V k)) i)
    (ray : ∀ s : ℕ → ℕ, StrictMono s → RayRule (M ∘ s) (H ∘ s) (N ∘ s)) :
    ∀ D, Slow N D → ∃ B, Slow N B ∧ Rule N (fun k => flatPhysical (N k) (P k) (S k) (V k)) D B :=
  choose hn (tubeInverse_of_oneSlot P S V (fun _ _ => rfl) i (oneSlot hn raw ray))

end Erdos773.MatchBudgetLaw
