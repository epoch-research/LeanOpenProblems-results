import Submission.Means

/-!
# A center for infinitesimal averages

Take the closed convex hulls of the values on shrinking balls. Their least-norm
points converge even when the original function is neither bounded nor continuous.
-/

open Set Filter Topology
noncomputable section
namespace HN.Harm

/-- At sufficiently late stages of a decreasing sequence of closed convex sets,
all points with the norm of the limiting minimizer are close to it. -/
private lemma nested_convex_center {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (K : ℕ → Set V) (hK : Antitone K) (hc : ∀ n, Convex ℝ (K n))
    (hcl : ∀ n, IsClosed (K n)) (a : V) (ha : ∀ n, a ∈ K n) :
    ∃ v : V, (∀ n, v ∈ K n) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ n, ∀ w ∈ K n, ‖w‖ = ‖v‖ → dist w v < ε := by
  have hproj (n : ℕ) : ∃ p ∈ K n, ∀ w ∈ K n, ‖p‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    obtain ⟨p, hp, he⟩ := exists_norm_eq_iInf_of_complete_convex
      ⟨a, ha n⟩ (hcl n).isComplete (hc n) (0 : V)
    simp only [zero_sub, norm_neg] at he
    refine ⟨p, hp, fun w hw => pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
    rw [he]
    exact ciInf_le (f := fun u : K n => ‖(u : V)‖)
      ⟨0, forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨w, hw⟩
  choose p hp hmin using hproj
  let L := ⨆ n, ‖p n‖ ^ 2
  have hL (n : ℕ) : ‖p n‖ ^ 2 ≤ L :=
    le_ciSup ⟨‖a‖ ^ 2, forall_mem_range.mpr fun i => hmin i a (ha i)⟩ n
  -- The midpoint cannot have squared norm below the minimum in K n.
  have shrink (ε : ℝ) (hε : 0 < ε) : ∃ n, ∀ x ∈ K n, ‖x‖ ^ 2 ≤ L →
      ∀ y ∈ K n, ‖y‖ ^ 2 ≤ L → dist x y < ε := by
    have h : L - ε ^ 2 / 4 < L := sub_lt_self _ (by positivity)
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup h
    refine ⟨n, ?_⟩
    intro x hx hxl y hy hyl
    have hm := hmin n _ (hc n hx hy one_half_pos.le one_half_pos.le (add_halves 1))
    rw [← smul_add, norm_smul, Real.norm_of_nonneg one_half_pos.le, mul_pow] at hm
    rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    linarith only [hn, hm, hxl, hyl, parallelogram_law_with_norm ℝ x y]
  have hseq : CauchySeq p := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := shrink ε hε
    exact ⟨n, fun i hi j hj => hn _ (hK hi (hp i)) (hL i) _ (hK hj (hp j)) (hL j)⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hseq
  have hvK (n : ℕ) : v ∈ K n :=
    (hcl n).mem_of_tendsto hv ((eventually_ge_atTop n).mono fun i hi => hK hi (hp i))
  have hvL : ‖v‖ ^ 2 ≤ L := le_of_tendsto' (hv.norm.pow 2) hL
  refine ⟨v, hvK, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := shrink ε hε
  exact ⟨n, fun w hw he => hn w hw (by rw [he]; exact hvL) v (hvK n) hvL⟩

/-- A limit of averages supported arbitrarily near zero, uniformly almost fixed
by isometries that take the small-scale values of `f` to values at twice the scale. -/
theorem Mix.center {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (f : A → V) :
    ∃ (v : V) (m : ℕ → Mix), (∀ r : ℝ, 0 < r → ∀ᶠ n in Filter.atTop, (m n).Small r) ∧
      Tendsto (fun n => (m n).avg f) atTop (𝓝 v) ∧
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ T : V →ₗᵢ[ℝ] V,
        (∀ z : A, ‖z‖ < r → ∃ w : A, ‖w‖ < 2*r ∧ T (f z) = f w) → dist (T v) v < ε := by
  let ρ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < ρ n := Nat.one_div_pos_of_nat
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let K (n : ℕ) := closedConvexHull ℝ (f '' {z : A | ‖z‖ < ρ n})
  have hK : Antitone K := by
    intro i j hij
    apply (closedConvexHull ℝ).monotone
    apply image_mono
    intro z hz
    exact lt_of_lt_of_le hz (show ρ j ≤ ρ i from Nat.one_div_le_one_div hij)
  have hf (n : ℕ) : f 0 ∈ K n :=
    subset_closedConvexHull ⟨0, by simpa using hpos n, rfl⟩
  obtain ⟨v, hv, hnear⟩ := nested_convex_center K hK (fun _ => convex_closedConvexHull)
    (fun _ => isClosed_closedConvexHull) (f 0) hf
  have approx (n : ℕ) : ∃ m : Mix, m.Small (ρ n) ∧ dist (m.avg f) v < ρ n := by
    have hvn := hv n
    simp only [K, closedConvexHull_eq_closure_convexHull] at hvn
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hvn _ (hpos n)
    obtain ⟨m, hm, he⟩ := Mix.of_mem_hull hx
    exact ⟨m, hm, by rw [he, dist_comm]; exact hd⟩
  choose m hs hd using approx
  refine ⟨v, m, ?_, ?_, ?_⟩
  · intro r hr
    exact (hρ.eventually_lt_const hr).mono fun n hn i => (hs n i).trans hn
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    exact (hρ.eventually_lt_const hε).mono fun n hn => (hd n).trans hn
  · intro ε hε
    obtain ⟨n, hn⟩ := hnear ε hε
    refine ⟨ρ n / 2, half_pos (hpos n), ?_⟩
    intro T hT
    refine hn (T v) ?_ (T.norm_map v)
    -- The preimage of K n is closed and convex and contains the generators of K k.
    obtain ⟨k, hk⟩ := (hρ.eventually_lt_const (half_pos (hpos n))).exists
    have hsub : K k ⊆ T ⁻¹' K n := by
      refine closedConvexHull_min ?_ (convex_closedConvexHull.linear_preimage T.toLinearMap)
        (isClosed_closedConvexHull.preimage T.continuous)
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, he⟩ := hT z (lt_trans hz hk)
      rw [two_mul, add_halves] at hw
      exact subset_closedConvexHull ⟨w, hw, he.symm⟩
    exact hsub (hv k)

end HN.Harm
