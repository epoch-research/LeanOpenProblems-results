import Submission.InvClusterFin
import Submission.InvParam

/-!
# Asymptotic mass of the reconstructed lift

The finite reconstruction bounds the squared gap by a constant times
`n * (E + n)`. On the `invP n` scale its square is therefore at most a
constant times `E/n² + 1/n`. This does not require a limit for the number
of clusters.
-/

namespace Inv713

open Finset Filter
open scoped Classical Topology

/-- Take the square root of the normalized, natural-number gap estimate. -/
private theorem normalized_gap_le {a E n K : ℕ} (hn : 0 < n) (h : a^2 ≤ K*n*(E+n)) :
    (a : ℝ) / invP n ≤ Real.sqrt ((K : ℝ) * ((E : ℝ) / (n : ℝ)^2 + 1 / (n : ℝ))) := by
  have h' : (a : ℝ)^2 ≤ (K : ℝ) * n * (E+n) := by exact_mod_cast h
  have hP : (invP n)^2 = (n : ℝ)^3 := by
    rw [invP, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, hP]
  calc
    _ ≤ ((K : ℝ) * n * (E+n)) / (n : ℝ)^3 := div_le_div_of_nonneg_right h' (by positivity)
    _ = _ := by field_simp [(Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne']

/-- Reconstruction preserves the limiting mass on the host's `n^(3/2)` scale.
The canonical lifted graphs are eventually contained in their hosts, and
have at most as many vertices. -/
theorem inv_lift_limit {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (G : (i : ι) → SimpleGraph (Fin (n i))) (C : (i : ι) → Finset (Finset (Fin (n i))))
    (r : ℕ) (hr : 0 < r) (hn : Tendsto n l atTop)
    (hsize : ∀ᶠ i in l, ∀ B ∈ C i, B.card = r)
    (hdis : ∀ᶠ i in l, (C i : Set (Finset (Fin (n i)))).PairwiseDisjoint id)
    (hm : Tendsto (fun i ↦ (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)))
    (hE : Tendsto (fun i ↦ (badMass (G i) univ (fun v w ↦ co (G i) v w ∉ C i) : ℝ) /
      (n i : ℝ)^2) l (𝓝 0)) :
    let D (i : ι) := clusterFinG (G i) (C i)
    Tendsto (fun i ↦ ((r^2 * mass (D i) : ℕ) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)) ∧
      ∀ᶠ i in l, (liftG (D i) r).IsContained (G i) ∧ r * (C i).card ≤ n i := by
  let D (i : ι) := clusterFinG (G i) (C i)
  let M (i : ι) := r^2 * mass (D i)
  let K := 16 * (2*r^2+2)^2
  have hcert : ∀ᶠ i in l, (liftG (D i) r).IsContained (G i) ∧
      r * (C i).card ≤ n i ∧ M i ≤ mass (G i) := by
    filter_upwards [hsize, hdis] with i hs hd
    have hc := cluster_reconstruction_fin (G i) (C i) r hr hs hd
    exact ⟨hc.1, by simpa only [Fintype.card_fin] using hc.2.1, hc.2.2.1⟩
  refine ⟨?_, hcert.mono fun _ hc ↦ ⟨hc.1, hc.2.1⟩⟩
  have hu := ((hE.add (tendsto_one_div_atTop_nhds_zero_nat.comp hn)).const_mul (K : ℝ)).sqrt
  simp only [add_zero, mul_zero, Real.sqrt_zero] at hu
  have hgap : Tendsto (fun i ↦ ((mass (G i) - M i : ℕ) : ℝ) / invP (n i)) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i ↦ by unfold invP; positivity) ?_ hu
    filter_upwards [hn.eventually_gt_atTop 0, hsize, hdis] with i hi hs hd
    apply normalized_gap_le hi
    simpa only [Fintype.card_fin] using cluster_reconstruction_fin_gap_sq (G i) (C i) r hr hs hd
      (by simpa only [Fintype.card_fin] using hi)
  have hm' := hm.sub hgap
  rw [sub_zero] at hm'
  apply hm'.congr'
  filter_upwards [hcert] with i hc
  rw [Nat.cast_sub hc.2.2, sub_div, sub_sub_cancel]

end Inv713
