import Submission.Peaks
import Submission.CapClip

/-! # From energy cleanup to genuine peaks and extremal hosts

No graph is assumed to attain a limiting bound exactly. Exact attainment here refers
only to the *finite* extremal number, including when it is zero.
-/

open Filter Finset SimpleGraph
open scoped Topology

namespace E713.Endgame

/-- An exact extremizer, including a choice of adjacency decision procedure. -/
structure ExactHost {W : Type*} (T : SimpleGraph W) (n : ℕ) where
  graph : SimpleGraph (Fin n)
  decAdj : DecidableRel graph.Adj
  optimal : letI := decAdj; graph.IsExtremal T.Free

/-- The nonempty-family hypothesis cannot in general be dropped. A forbidden graph
with an edge always has the edgeless graph as an admissible host, even at order zero. -/
noncomputable def exactHost {W : Type*} {T : SimpleGraph W} (hT : T ≠ ⊥) (n : ℕ) : ExactHost T n :=
  let p := exists_isExtremal_free (V := Fin n) hT
  ⟨p.choose, p.choose_spec.choose, p.choose_spec.choose_spec⟩

theorem ExactHost.free {W : Type*} {T : SimpleGraph W} {n : ℕ} (X : ExactHost T n) : T.Free X.graph :=
  X.optimal.1

/-- The edge count is independent of the caller's `Fintype`/`DecidableRel` choice. -/
theorem ExactHost.edges {W : Type*} {T : SimpleGraph W} {n : ℕ} (X : ExactHost T n)
    [Fintype X.graph.edgeSet] : X.graph.edgeFinset.card = extremalNumber n T := by
  let := X.decAdj
  simpa only [Fintype.card_fin, edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
    using card_edgeFinset_of_isExtremal_free X.optimal

open scoped Classical in
theorem J_ne_bot : J ≠ ⊥ := edgeFinset_nonempty.mp (card_pos.mp
  ((by decide : 0 < 2).trans_le Obstruction.two_le_J_edgeFinset_card))

open scoped Classical in
/-- Cleanup already entails the sharp fixed-cap upper: Cauchy bounds the mean-square
term by the second moment, and the cleanup edge loss is arbitrarily small. -/
theorem cappedUpper_of_cleanup {W : Type*} {T : SimpleGraph W} {L : ℝ} (hL : 0 ≤ L)
    (hc : CapClip.CappedEnergyCleanup T L) : CapClip.CappedUpper T L := by
  intro A hA ε hε
  let δ := min (ε/4) ((ε/2)^2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := hc A hA δ hδ
  refine ⟨max N 1, fun n hn G hf hd ↦ ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
  obtain ⟨H, _, hcost, henergy⟩ := hN n ((le_max_left N 1).trans hn) G hf hd
  have hsum : (∑ v : Fin n, (H.degree v : ℝ)) = 2 * H.edgeFinset.card := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have hcs : (2 * (H.edgeFinset.card : ℝ))^2 ≤ n * CapClip.secondMoment H := by
    simpa only [hsum, card_univ, Fintype.card_fin, CapClip.secondMoment] using
      sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v ↦ (H.degree v : ℝ))
  have he := mul_le_mul_of_nonneg_right henergy hn'.le
  rw [add_mul, div_mul_cancel₀ _ hn'.ne'] at he
  have hcoef : L^2 + δ/2 ≤ (L+ε/2)^2 := by
    nlinarith only [sq_nonneg (ε/2), mul_nonneg hL hε.le,
      show δ ≤ (ε/2)^2 from min_le_right ..]
  have hH : 2 * (H.edgeFinset.card : ℝ) ≤ (L+ε/2)*CapClip.rate n := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (CapClip.rate_nonneg _))
    calc
      _ ≤ (L^2 + δ/2) * (n : ℝ)^3 := by nlinarith only [he, hcs]
      _ ≤ (L+ε/2)^2 * (n : ℝ)^3 := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by rw [CapClip.rate, mul_pow, mul_pow, Real.sq_sqrt hn'.le]; ring
  have hl := mul_le_mul_of_nonneg_right (show δ ≤ ε/4 from min_le_left ..) (CapClip.rate_nonneg n)
  linarith only [hcost, hH, hl]

/-- The explicit field examples provide *lower* comparisons. An unrestricted ceiling
squeezes the extremal function on those orders to the peak; it need not equal the lower examples. -/
theorem genuine_peaks (hc : CapClip.CappedUpper J (Real.sqrt 8)) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (Obstruction.dens (fun n ↦ extremalNumber n J) ∘ s) atTop (𝓝 (Real.sqrt 8)) := by
  apply Peaks.has_peaks
  intro ε hε
  exact (CapClip.uncapped_upper_density J (Real.sqrt_nonneg _) hc (ε/2) (half_pos hε)).mono
    fun i hi ↦ hi.trans_lt (by linarith)

open scoped Classical in
/-- Turn a putative unrestricted peak along *any* cofinal orders into actual free
hosts at one and the same cap. No positivity hypothesis on their finite edge count. -/
theorem capped_peak_hosts {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hu : CapClip.CappedUpper J (Real.sqrt 8)) (hc : CapClip.CappedEnergyCleanup J (Real.sqrt 8))
    (hpeak : Tendsto (Obstruction.dens (fun j ↦ extremalNumber j J) ∘ n) atTop (𝓝 (Real.sqrt 8))) :
    ∃ G : (i : ℕ) → SimpleGraph (Fin (n i)), (∀ i, J.Free (G i)) ∧
      (∀ i v, ((G i).degree v : ℝ) ≤ 2 * Real.sqrt (8 * (n i : ℝ))) ∧
      Tendsto (fun i ↦ 2 * ((G i).edgeFinset.card : ℝ) / CapClip.rate (n i)) atTop (𝓝 (Real.sqrt 8)) := by
  let X := fun i ↦ exactHost J_ne_bot (n i)
  have hx : Tendsto (fun i ↦ 2 * ((X i).graph.edgeFinset.card : ℝ) / CapClip.rate (n i))
      atTop (𝓝 (Real.sqrt 8)) := by simpa only [ExactHost.edges] using! hpeak
  obtain ⟨G, hle, hcap, _, hlim⟩ := CapClip.near_sequence_fixed_cap J (by positivity) hu hc n
    (fun i ↦ (X i).graph) hn (fun i ↦ (X i).free) hx
  exact ⟨G, fun i h ↦ (X i).free (h.trans_le (hle i)), fun i v ↦ by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← mul_assoc]; exact hcap i v, hlim⟩

end E713.Endgame
