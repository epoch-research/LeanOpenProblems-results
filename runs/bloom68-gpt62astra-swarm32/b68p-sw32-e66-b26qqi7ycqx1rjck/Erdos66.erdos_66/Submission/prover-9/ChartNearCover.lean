import Submission.ChartNearGate
import Submission.NearCover

/-! # The physical near supergraph as `NearCover.Data`

`controls` is for any real matrix supported on the physical ordered multiplicities;
in particular its support argument for the oriented matrix is `NearRows.matrix_support c k`.
No asymptotic or probability argument is used to produce the record.
-/

namespace Erdos66.NearGate
open Finset Roll NearRows Filter

noncomputable def data (c : Chart) (k : ℕ) : NearCover.Data ℕ Key (Ctx c k) where
  codes := univ
  code := target c k
  nb := nbr c k

@[simp] theorem data_codes_card (c : Chart) (k : ℕ) :
    (data c k).codes.card = Fintype.card (Ctx c k) := card_univ

@[simp] theorem data_fail (c : Chart) (k m : ℕ) : (data c k).fail (V c k) m = fail c k m := rfl

/-- Assemble all four fields on the exact interval `Chart.window k` (definitionally).
The incoming and outgoing coverage are consequences of *one* physical row witness. -/
theorem controls {c : Chart} {k : ℕ} (w : ℕ → ↥(V c k) → ↥(V c k) → ℝ)
    (hw : ∀ n u v, w n u v ≠ 0 → W c k n u v ≠ 0) (q : Key → ℝ) {d p : ℝ}
    (hd : ∀ t : Ctx c k, ∀ u ∈ V c k, ((nbr c k t u).card : ℝ) ≤ d)
    (hq : ∀ u ∈ V c k, q u ≤ p) :
    NearCover.Controls (data c k) (Ico (c.place k) (c.place (k+1))) (V c k) w q d p where
  valid := fun _ _ => mem_univ _
  covers := fun n hn u v he => mem_nbr_pair_of_W_ne (mem_Ico.mp hn).2 (hw n u v he)
  degree := fun t _ u hu => hd t u hu
  cap := fun t _ u _ v hv => hq v (nbr_subset_V t u hv)

theorem controls_of_cover {c : Chart} {k : ℕ} (w : ℕ → ↥(V c k) → ↥(V c k) → ℝ)
    (hw : ∀ n u v, w n u v ≠ 0 → W c k n u v ≠ 0) (q : Key → ℝ) {d p : ℝ}
    {B : ℕ → Finset ℕ} (hB : c.Covers B) (hd : ((4 * cost c k B : ℕ) : ℝ) ≤ d)
    (hq : ∀ u ∈ V c k, q u ≤ p) :
    NearCover.Controls (data c k) (Ico (c.place k) (c.place (k+1))) (V c k) w q d p :=
  controls w hw q (fun t u _ => (Nat.cast_le.mpr (counts_le hB t u).2).trans hd) hq

/-- Exact `NearStage.Coarse.controls` field, with the numerical bounds left to the schedule.
The marginal input only concerns keys in the two adjacent stages, not all keys. -/
theorem eventually_controls {c : Chart} (w : ∀ k, ℕ → ↥(V c k) → ↥(V c k) → ℝ)
    (hw : ∀ k n u v, w k n u v ≠ 0 → W c k n u v ≠ 0) (q : Key → ℝ) {d p : ℕ → ℝ}
    {B : ℕ → Finset ℕ} (hB : c.Covers B) (hd : ∀ᶠ k in atTop, ((4 * cost c k B : ℕ) : ℝ) ≤ d k)
    (hq : ∀ᶠ k in atTop, ∀ u : Key, u.i = k-1 ∨ u.i = k → q u ≤ p k) :
    ∀ᶠ k in atTop, NearCover.Controls (data c k) (Ico (c.place k) (c.place (k+1))) (V c k) (w k) q (d k) (p k) := by
  filter_upwards [hd, hq] with k hd₁ hq₁
  exact controls_of_cover (w k) (hw k) q hB hd₁ fun u hu => hq₁ u (mem_stages.mp (stage_mem_of_mem_V hu))

end Erdos66.NearGate
