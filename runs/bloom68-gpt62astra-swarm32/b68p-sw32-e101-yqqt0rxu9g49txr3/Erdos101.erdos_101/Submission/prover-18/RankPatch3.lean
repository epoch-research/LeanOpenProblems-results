import Submission.RankPatchBad3

/-! # Finite planar rank-patch selection

The monotone profile of rank area at distance at most `K` from selected centers has status
`O(1)` after division by `N²`. One fixed inner `K` has arbitrarily large outer radii with a
small intervening band on arbitrarily late instances. Haar area averaging is performed on these
instances, jointly for the `height` excess and for any finite measure of rank flags.
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace RankPatch3
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- No subsequence extraction or compactness theorem is needed for the two-radius profile. -/
theorem exists_flat_profile (p : ℕ → ℕ → ℝ) (K₀ : ℕ) (ε C : ℝ) (hε : 0 < ε)
    (hmono : ∀ n, Monotone (p n)) (hlo : ∀ᶠ n in atTop, 0 ≤ p n K₀)
    (hhi : ∀ i, ∀ᶠ n in atTop, p n i ≤ C) :
    ∃ K ≥ K₀, ∀ L, ∃ᶠ n in atTop, p n L - p n K < ε := by
  by_contra! h
  have step (j : ℕ) : ∃ K ≥ K₀, ∀ᶠ n in atTop, (j : ℝ)*ε ≤ p n K := by
    induction j with
    | zero => exact ⟨K₀, le_rfl, by simpa using hlo⟩
    | succ j ih =>
      obtain ⟨K,hK,hj⟩ := ih
      obtain ⟨L,hL⟩ := h K hK
      refine ⟨max K L,hK.trans (le_max_left _ _),?_⟩
      filter_upwards [hL,hj] with n hn hn'
      have hh := hmono n (le_max_right K L)
      push_cast
      linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (C/ε)
  obtain ⟨K,_,hK⟩ := step j
  obtain ⟨n, hn⟩ := (hK.and (hhi K)).exists
  linarith [(div_lt_iff₀ hε).mp hj]

/-- The closed tube profile of a (nonempty) roster. -/
def tube (G : Set P) (r : ℝ) : Set P := {x | infDist x G ≤ r}

lemma measurableSet_tube (G : Set P) (r : ℝ) : MeasurableSet (tube G r) :=
  (isClosed_le (continuous_infDist_pt G) continuous_const).measurableSet

lemma tube_mono (G : Set P) : Monotone (tube G) := fun _ _ h _ hx ↦ le_trans hx h

lemma isBounded_tube {G : Set P} (hg : G.Nonempty) (hb : Bornology.IsBounded G) (r : ℝ) :
    Bornology.IsBounded (tube G r) := by
  apply (hb.cthickening (δ := r)).subset
  intro y hy
  exact mem_cthickening_iff.2 ((ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hg)
    (infDist_nonneg.trans hy)).2 hy)

/-- Profile increments are exactly band volumes (with cutoff `100 L`). -/
lemma band_real_eq {G : Set P} (hg : G.Nonempty) (hb : Bornology.IsBounded G)
    {K L : ℝ} (h : K ≤ 100 * L) :
    volume.real (RankPatchBad3.band G K L) =
      volume.real (tube G (100*L)) - volume.real (tube G K) := by
  have eqs : RankPatchBad3.band G K L = tube G (100*L) \ tube G K := by
    ext x
    simp only [RankPatchBad3.band, tube, mem_ofPred_eq, Set.mem_sdiff, not_le, and_comm]
  rw [eqs]
  exact measureReal_sdiff (tube_mono G h) (measurableSet_tube _ _)
    ((isBounded_tube hg hb _).measure_lt_top.ne)

/-- Haar averaging of a finite measure in moving round windows. -/
theorem ball_average (μ : Measure P) [SFinite μ] (r : ℝ) :
    ∫⁻ (z:P), μ (ball z r) = volume (ball (0:P) r) * μ univ := by
  let s : Set (P × P) := {p | dist p.2 p.1 < r}
  have hs : MeasurableSet s := isOpen_lt (continuous_snd.dist continuous_fst) continuous_const
    |>.measurableSet
  have h1 (x:P) : (Prod.mk x ⁻¹' s) = ball x r := by rfl
  have h2 (y:P) : (fun x ↦ (x,y)) ⁻¹' s = ball y r := by
    ext x; change dist y x < r ↔ dist x y < r; rw [dist_comm]
  calc
    _ = (volume.prod μ) s := by simp only [Measure.prod_apply hs, h1]
    _ = ∫⁻ y, volume (ball y r) ∂μ := by rw [Measure.prod_apply_symm hs]; simp only [h2]
    _ = _ := by simp only [EuclideanSpace.volume_ball_fin_two, lintegral_const]

lemma measurable_ball_mass (μ : Measure P) [SFinite μ] (r : ℝ) :
    Measurable (fun x:P ↦ μ (ball x r)) :=
  measurable_measure_prodMk_left (s := {p:P×P | dist p.2 p.1 < r})
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet

/-- Weak bound with an explicit round area, valid even if the superlevel itself is unbounded. -/
lemma superlevel_ball (μ : Measure P) [IsFiniteMeasure μ] {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    volume {x : P | ENNReal.ofReal a ≤ μ (ball x r)} ≤
      ENNReal.ofReal ((r^2 * Real.pi * μ.real univ)/a) := by
  have hh := meas_ge_le_lintegral_div (μ := volume) (measurable_ball_mass μ r).aemeasurable
    (ε := ENNReal.ofReal a) (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top
  rw [ball_average, EuclideanSpace.volume_ball_fin_two] at hh
  convert hh using 1
  simp only [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) Real.pi_pos.le),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hr, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- One center from a prescribed positive-area base with two simultaneous local estimates. -/
theorem two_measures_center (μ ν : Measure P) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Set P) {r R a b : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (ha : 0 < a) (hb : 0 < b)
    (hc : r^2 * Real.pi * μ.real univ / a + R^2 * Real.pi * ν.real univ / b < volume.real s) :
    ∃ x ∈ s, μ.real (ball x r) < a ∧ ν.real (ball x R) < b := by
  let U := {x:P | ENNReal.ofReal a ≤ μ (ball x r)}
  let V := {x:P | ENNReal.ofReal b ≤ ν (ball x R)}
  have hu := superlevel_ball μ hr ha
  have hv := superlevel_ball ν hR hb
  have : ¬ s ⊆ U ∪ V := by
    intro h
    have hh := (measure_mono (μ := volume) h).trans <| (measure_union_le U V).trans (add_le_add hu hv)
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hh
    simp only [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ r^2 * Real.pi * μ.real univ / a),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ R^2 * Real.pi * ν.real univ / b)] at h'
    exact not_lt_of_ge h' hc
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp this
  rw [mem_union, not_or] at hn
  refine ⟨x,hx, ?_, ?_⟩
  · have hlt : μ (ball x r) < ENNReal.ofReal a := lt_of_not_ge hn.1
    simpa only [measureReal_def, ENNReal.toReal_ofReal ha.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hlt
  · have hlt : ν (ball x R) < ENNReal.ofReal b := lt_of_not_ge hn.2
    simpa only [measureReal_def, ENNReal.toReal_ofReal hb.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hlt

lemma real_ball (x : P) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r^2*Real.pi := by
  simp only [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]

lemma real_closedBall (x : P) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^2*Real.pi := by
  simp only [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]

lemma tube_area_le {G : Finset P} (hG : G.Nonempty) (z : P) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hb : (G : Set P) ⊆ closedBall z R) :
    volume.real (tube G r) ≤ (r+R)^2*Real.pi := by
  rw [← real_closedBall z (add_nonneg hr hR)]
  refine measureReal_mono ?_ (Metric.isBounded_closedBall.measure_lt_top.ne)
  intro x hx
  obtain ⟨y,hy,heq⟩ := G.finite_toSet.isClosed.exists_infDist_eq_dist hG.to_set x
  have hxy : dist x y ≤ r := heq ▸ hx
  exact (dist_triangle x y z).trans (add_le_add hxy (hb hy))

lemma tube_area_ge {G : Finset P} (hG : G.Nonempty) {r K : ℝ} (hr : 0 ≤ r) (hrK : r ≤ K)
    (hsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → 2*r ≤ dist i j) :
    (G.card : ℝ)*(r^2*Real.pi) ≤ volume.real (tube G K) := by
  have hd : (G : Set P).PairwiseDisjoint fun i ↦ ball i r :=
    fun i hi j hj hij ↦ ball_disjoint_ball (by simpa only [two_mul] using hsep i hi j hj hij)
  have hsub : (⋃ i ∈ G, ball i r) ⊆ tube G K := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact (infDist_le_dist_of_mem hi).trans ((mem_ball.mp hx).le.trans hrK)
  have harea := measureReal_mono (μ := volume) hsub
    ((isBounded_tube hG.to_set G.finite_toSet.isBounded K).measure_lt_top.ne)
  simpa only [measureReal_biUnion_finset (μ := volume) hd (fun i _ ↦ measurableSet_ball)
    (fun _ _ ↦ Metric.isBounded_ball.measure_lt_top.ne), real_ball _ hr,
    Finset.sum_const, nsmul_eq_mul] using harea

/-- The actual finite-plane profile: a fixed `K` controls bands out to every arbitrarily large
fixed test scale, along cofinally many configurations. -/
theorem select_thin_band (G : ℕ → Finset P) (N : ℕ → ℝ) {E τ : ℝ}
    (hG : ∀ n, (G n).Nonempty) (hN : ∀ n, 0 < N n) (hNinf : Tendsto N atTop atTop)
    (hE : 0 ≤ E) (hbox : ∀ n, ↑(G n) ⊆ closedBall (0:P) (E * N n)) (ht : 0 < τ)
    (K₀ : ℕ) : ∃ K ≥ K₀, ∀ L : ℕ, K ≤ 100*L → ∃ᶠ n in atTop,
      volume.real (RankPatchBad3.band (G n) K L) < τ*(N n)^2 := by
  let p (n j : ℕ) := volume.real (tube (G n) j) / (N n)^2
  have hp n : Monotone (p n) := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact measureReal_mono (tube_mono _ (by exact_mod_cast hij : (i:ℝ) ≤ (j:ℝ)))
      ((isBounded_tube (hG n).to_set (G n).finite_toSet.isBounded _).measure_lt_top.ne)
  have hp' (j : ℕ) : ∀ᶠ n in atTop, p n j ≤ (1+E)^2*Real.pi := by
    filter_upwards [hNinf.eventually_ge_atTop (j:ℝ)] with n hn
    apply (div_le_iff₀ (sq_pos_of_pos (hN n))).2
    have h := tube_area_le (hG n) 0 (mul_nonneg hE (hN n).le) (Nat.cast_nonneg j) (hbox n)
    refine h.trans ?_
    have hsum : (j:ℝ)+E*N n ≤ (1+E)*N n := by nlinarith
    have hN' := (hN n).le
    calc _ ≤ ((1+E)*N n)^2*Real.pi := by gcongr
         _ = _ := by ring
  obtain ⟨K,hK,h⟩ := exists_flat_profile p K₀ τ _ ht hp
    (.of_forall fun n ↦ by dsimp [p]; positivity) hp'
  refine ⟨K,hK,fun L hKL ↦ (h (100*L)).mono ?_⟩
  intro n hn
  rw [band_real_eq (hG n).to_set (G n).finite_toSet.isBounded (by exact_mod_cast hKL)]
  dsimp [p] at hn
  push_cast at hn
  rwa [← sub_div, div_lt_iff₀ (sq_pos_of_pos (hN n))] at hn

private lemma select_constants {σ c D ε C : ℝ} (hs : 0 < σ) (hc : 0 < c) (hD : 0 < D)
    (he : 0 < ε) (hC : 0 ≤ C) : ∃ τ > 0, ∃ F > 0, σ*(D*τ/ε + C/F) < c := by
  let τ := c*ε/(3*σ*D)
  let F := 3*σ*(C+1)/c
  refine ⟨τ,by dsimp [τ]; positivity,F,by dsimp [F]; positivity,?_⟩
  rw [mul_add]
  have h1 : σ*(D*τ/ε) = c/3 := by dsimp [τ]; field_simp
  have h2 : σ*(C/F) ≤ c/3 := by
    dsimp [F]
    field_simp
    nlinarith [mul_nonneg hs.le hc.le]
  linarith

/-- The finite scale-and-center output, in the common Euclidean rank chart. `N` can be any
unbounded configuration-size sequence; `V n` counts rank flags (with arbitrary multiplicity).
A single `K,F` works for all `L≥K`: `n` may go to infinity after prescribing `L`. -/
theorem exists_rank_patch (G : ℕ → Finset P) (V : ℕ → Measure P) [∀n, IsFiniteMeasure (V n)]
    (N : ℕ → ℝ) {E ρ c C D lam hfloor ε : ℝ} (q : ℕ) (hq : 0 < q)
    (hG : ∀ n, (G n).Nonempty) (hN : ∀ n, 0 < N n) (hNinf : Tendsto N atTop atTop)
    (hE : 0 ≤ E) (hbox : ∀ n, ↑(G n) ⊆ closedBall (0:P) (E * N n))
    (hr : 0 < ρ) (hc : 0 < c) (hcard : ∀ n, c*(N n)^2 ≤ (G n).card)
    (hsep : ∀ n, ∀ i ∈ G n, ∀ j ∈ G n, i ≠ j → 2*ρ ≤ dist i j)
    (hC : 0 ≤ C) (hV : ∀ n, (V n).real univ ≤ C*(N n)^2)
    (hD : 0 < D) (hl : 0 < lam) (he : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∃ F > 0, ∀ L : ℕ, K ≤ L → ∃ᶠ n in atTop, ∃ x : P,
      infDist x (G n) ≤ K ∧ (V n).real (ball x (q*L:ℝ)) < F*(L:ℝ)^2 ∧
      volume.real (ball x (q*L:ℝ) ∩ {z | 2*D*K <
        RankPatchBad3.height (G n) x (3*q*L) D lam hfloor z}) < ε*(L:ℝ)^2 := by
  let d := RankPatchBad3.dilation (D/lam)
  let σ := (q:ℝ)^2*Real.pi
  let b := c*(ρ^2*Real.pi)
  have hd : 0 < d := by dsimp [d,RankPatchBad3.dilation]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨τ,ht,F,hF,hsmall⟩ := select_constants hσ hb (sq_pos_of_pos hd) he hC
  obtain ⟨K₀,h₀⟩ := exists_nat_gt (max ρ (hfloor/(2*D)))
  obtain ⟨K,hK₀,hprof⟩ := select_thin_band G N hG hN hNinf hE hbox ht K₀
  have hrK : ρ ≤ (K:ℝ) := ((le_max_left _ _).trans h₀.le).trans (by exact_mod_cast hK₀)
  have hfloorK : hfloor ≤ 2*D*K := by
    have hh : hfloor/(2*D) ≤ (K:ℝ) := ((le_max_right _ _).trans h₀.le).trans (by exact_mod_cast hK₀)
    linarith [(div_le_iff₀ (mul_pos (by norm_num) hD)).mp hh]
  have hKp : 0 < K := by exact_mod_cast (hr.trans_le hrK)
  refine ⟨K,hKp,F,hF,?_⟩
  intro L hKL
  have hLp : (0:ℝ) < L := by exact_mod_cast (hKp.trans_le hKL)
  have hqL : K ≤ q*L := hKL.trans (Nat.le_mul_of_pos_left L hq)
  apply (hprof (q*L) (by omega)).mono
  intro n hn
  push_cast at hn
  let U := RankPatchBad3.badCenters (G n) K (q*L) (D/lam)
  have hband := RankPatchBad3.isBounded_band (hG n).to_set (G n).finite_toSet.isBounded (K:ℝ) ((q:ℝ)*L)
  have h' := RankPatchBad3.area_badCenters_le (G n) (K := (K:ℝ)) (Nat.cast_nonneg _)
    (div_nonneg hD.le hl.le) hband.measure_lt_top.ne
  have hU : volume.real U ≤ (d^2*τ)*(N n)^2 := by
    calc _ ≤ d^2 * volume.real (RankPatchBad3.band (G n) K (q*L)) := h'
         _ ≤ _ := by rw [mul_assoc]; gcongr
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    ((RankPatchBad3.isBounded_badCenters (Nat.cast_nonneg K) (div_nonneg hD.le hl.le) hband).measure_lt_top.ne)
  have hbase : b*(N n)^2 ≤ volume.real (tube (G n) K) := by
    calc _ = (c*(N n)^2)*(ρ^2*Real.pi) := by ring
         _ ≤ ((G n).card:ℝ)*(ρ^2*Real.pi) := by gcongr; exact hcard n
         _ ≤ _ := tube_area_ge (hG n) hr.le hrK (hsep n)
  have hh : ((q:ℝ)*L)^2 * Real.pi * (volume.restrict U).real univ / (ε*(L:ℝ)^2) +
      ((q:ℝ)*L)^2 * Real.pi * (V n).real univ / (F*(L:ℝ)^2) < volume.real (tube (G n) K) := by
    rw [measureReal_restrict_apply_univ]
    calc _ = σ*(volume.real U / ε + (V n).real univ / F) := by dsimp [σ]; field_simp
         _ ≤ σ*((d^2*τ*(N n)^2)/ε + (C*(N n)^2)/F) := by gcongr; exact hV n
         _ = (σ*(d^2*τ/ε + C/F))*(N n)^2 := by ring
         _ < b*(N n)^2 := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos (hN n))
         _ ≤ _ := hbase
  obtain ⟨x,hx,hu,hv⟩ := two_measures_center (volume.restrict U) (V n) _ (by positivity)
    (by positivity) (by positivity) (by positivity) hh
  rw [measureReal_restrict_apply measurableSet_ball] at hu
  refine ⟨x,hx,hv,lt_of_le_of_lt (measureReal_mono (Set.inter_subset_inter Subset.rfl ?_)
    (lt_top_iff_ne_top.mp ?_)) hu⟩
  · apply RankPatchBad3.height_excess_subset_badCenters (by positivity) hD hl (Nat.cast_nonneg _) hx _ hfloorK
    have hqL' : (K:ℝ) ≤ q*L := by exact_mod_cast hqL
    linarith
  · exact (measure_mono Set.inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top

end RankPatch3
