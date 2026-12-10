import FormalConjecturesUtil

/-!
# Rank-patch exceptional disks in the Euclidean plane

Let `d(w) = Metric.infDist w G`. A witness satisfies `2K < d(w) ≤ 4L`.
Its disk of radius `d(w)/3` lies in the single band `K < d ≤ 100L`.
A Vitali subfamily of these disks is disjoint, and its `(6A+3)`-enlargements
cover **all** centers `z` with `dist z w ≤ A * d(w)` for some witness `w`.
Thus their Haar outer area is at most `(6A+3)^2` times the area of that band.
The exceptional set itself is Borel; an open cover with the same bound is
also provided. No finiteness of `G`, measurable witness selection, or general
maximal-function theorem is needed.

`height G x ro D lam h0` is the truncated cone supremum actually used in a
patch rooted at `x`. It is globally `lam`-Lipschitz and dominates `D * d` on
the witness window `ball x ro`. `height_excess_subset_badCenters` charges its
strict excess to the *same* exceptional region, independently of the root.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal

noncomputable section
namespace RankPatchBad3

/-- The Euclidean rank plane (not the sup-norm product of two copies of `ℝ`). -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The single band to which we charge the disjoint witness disks. -/
def band (G : Set P) (K L : ℝ) : Set P :=
  {y | K < infDist y G ∧ infDist y G ≤ 100 * L}

/-- Points eligible to witness a bad center. -/
def witnesses (G : Set P) (K L : ℝ) : Set P :=
  {w | 2 * K < infDist w G ∧ infDist w G ≤ 4 * L}

/-- The exceptional region, independent of any particular patch root. -/
def badCenters (G : Set P) (K L A : ℝ) : Set P :=
  {z | ∃ w ∈ witnesses G K L, dist z w ≤ A * infDist w G}

/-- The radius of the disk charged to a witness. -/
def witnessRadius (G : Set P) (w : P) : ℝ := infDist w G / 3

/-- Dilation of the selected disks needed to cover the exceptional region. -/
def dilation (A : ℝ) : ℝ := 6 * A + 3

theorem measurableSet_band (G : Set P) (K L : ℝ) : MeasurableSet (band G K L) :=
  measurableSet_Ioc.preimage (continuous_infDist_pt G).measurable

/-- A bounded nonempty rank set has bounded bands, even without closure assumptions. -/
theorem isBounded_band {G : Set P} (hG : G.Nonempty) (hGB : Bornology.IsBounded G) (K L : ℝ) :
    Bornology.IsBounded (band G K L) := by
  apply (hGB.cthickening (δ := 100 * L)).subset
  intro y hy
  exact mem_cthickening_iff.2 ((ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hG)
    (infDist_nonneg.trans hy.2)).2 hy.2)

/-- The existential quantifier in `badCenters` causes no projection-measurability
problem: the witness relation is locally closed in `P × P`, hence σ-compact. -/
theorem measurableSet_badCenters (G : Set P) (K L A : ℝ) :
    MeasurableSet (badCenters G K L A) := by
  let S : Set (P × P) := {p | 2 * K < infDist p.2 G ∧
    infDist p.2 G ≤ 4 * L ∧ dist p.1 p.2 ≤ A * infDist p.2 G}
  have hc : Continuous (fun p : P × P ↦ infDist p.2 G) :=
    (continuous_infDist_pt G).comp continuous_snd
  have hS : IsLocallyClosed S :=
    (isOpen_lt continuous_const hc).isLocallyClosed.inter
      ((isClosed_le hc continuous_const).inter
        (isClosed_le continuous_dist (continuous_const.mul hc))).isLocallyClosed
  let := hS.locallyCompactSpace
  have hs : IsSigmaCompact S := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  have he : Prod.fst '' S = badCenters G K L A := by
    ext z
    constructor
    · rintro ⟨⟨y, w⟩, ⟨h₁, h₂, h₃⟩, rfl⟩
      exact ⟨w, ⟨h₁, h₂⟩, h₃⟩
    · rintro ⟨w, ⟨h₁, h₂⟩, h₃⟩
      exact ⟨(z, w), ⟨h₁, h₂, h₃⟩, rfl⟩
  obtain ⟨F, hF, hcov⟩ := hs.image continuous_fst
  rw [← he, ← hcov]
  exact MeasurableSet.iUnion fun n ↦ (hF n).measurableSet

/-- The witness disk lies entirely in the band, by 1-Lipschitzness of distance to `G`. -/
theorem witness_ball_subset_band {G : Set P} {K L : ℝ} (hK : 0 ≤ K) {w : P}
    (hw : w ∈ witnesses G K L) : ball w (witnessRadius G w) ⊆ band G K L := by
  rcases hw with ⟨hw₁, hw₂⟩
  intro y hy
  change dist y w < infDist w G / 3 at hy
  have h₁ : infDist w G ≤ infDist y G + dist w y := infDist_le_infDist_add_dist
  have h₂ : infDist y G ≤ infDist w G + dist y w := infDist_le_infDist_add_dist
  rw [dist_comm w y] at h₁
  exact ⟨by linarith, by linarith [infDist_nonneg (x := w) (s := G)]⟩

/-- For a bounded band, the exceptional region is bounded as well. -/
theorem isBounded_badCenters {G : Set P} {K L A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hH : Bornology.IsBounded (band G K L)) : Bornology.IsBounded (badCenters G K L A) := by
  apply (hH.cthickening (δ := A * (4 * L))).subset
  rintro z ⟨w, hw, hzw⟩
  have hr : 0 < witnessRadius G w := by unfold witnessRadius; linarith [hw.1]
  exact mem_cthickening_of_dist_le z w _ _ (witness_ball_subset_band hK hw (mem_ball_self hr))
    (hzw.trans (mul_le_mul_of_nonneg_left hw.2 hA))

/-- Extract disjoint positive-radius witness disks. Their union lies in the band,
while their dilations about the same centers cover the full exceptional region. -/
theorem exists_disjoint_witness_cover (G : Set P) {K L A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ u ⊆ witnesses G K L, u.Countable ∧
      (u.PairwiseDisjoint fun w ↦ ball w (witnessRadius G w)) ∧
      (⋃ w ∈ u, ball w (witnessRadius G w)) ⊆ band G K L ∧
      badCenters G K L A ⊆ ⋃ w ∈ u, ball w (dilation A * witnessRadius G w) := by
  let r := witnessRadius G
  have hpos (w : P) (hw : w ∈ witnesses G K L) : 0 < r w := by
    change 0 < infDist w G / 3
    linarith [hw.1]
  have hbound (w : P) (hw : w ∈ witnesses G K L) : r w ≤ (4 * L) / 3 := by
    change infDist w G / 3 ≤ (4 * L) / 3
    linarith [hw.2]
  obtain ⟨u, hu, hd, hmeet⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun w ↦ ball w (r w)) (witnesses G K L) r 2 (by norm_num)
    (fun w hw ↦ (hpos w hw).le) (4 * L / 3) hbound
    (fun w hw ↦ nonempty_ball.2 (hpos w hw))
  refine ⟨u, hu, hd.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun w hw ↦ nonempty_ball.2 (hpos w (hu hw))), hd, ?_, ?_⟩
  · exact iUnion₂_subset fun w hw ↦ witness_ball_subset_band hK (hu hw)
  · rintro z ⟨w, hw, hzw⟩
    obtain ⟨b, hb, hi, hsize⟩ := hmeet w hw
    have hwb : dist w b < r w + r b := dist_lt_add_of_nonempty_ball_inter_ball hi
    have hzw' : dist z w ≤ (3 * A) * r w := calc
      dist z w ≤ A * infDist w G := hzw
      _ = (3 * A) * r w := by dsimp [r, witnessRadius]; ring
    apply mem_iUnion₂_of_mem hb
    change dist z b < (6 * A + 3) * r b
    calc
      dist z b ≤ dist z w + dist w b := dist_triangle _ _ _
      _ < (3 * A) * r w + (r w + r b) := add_lt_add_of_le_of_lt hzw' hwb
      _ ≤ (3 * A) * (2 * r b) + (2 * r b + r b) := by gcongr
      _ = (6 * A + 3) * r b := by ring

/-- Haar scaling with arbitrary centers, specialized to real dimension two. -/
theorem volume_ball_dilate (z w : P) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    volume (ball z (c * r)) = ENNReal.ofReal (c ^ 2) * volume (ball w r) := by
  rw [Measure.addHaar_ball_mul volume z hc r, finrank_euclideanSpace_fin,
    Measure.addHaar_ball_center volume w r]

/-- Local density form of the witness geometry. The disk centered at the **bad point**
`z` contains the witness disk and is at most `(3A+3)²` times its band portion. -/
theorem centered_witness_area {G : Set P} {K L A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    {z w : P} (hw : w ∈ witnesses G K L) (hzw : dist z w ≤ A * infDist w G) :
    let B := ball z ((A + 1) * infDist w G)
    volume B ≤ ENNReal.ofReal ((3 * A + 3)^2) * volume (band G K L ∩ B) := by
  dsimp only
  have hB : ball w (witnessRadius G w) ⊆ ball z ((A + 1) * infDist w G) := by
    intro y hy
    change dist y w < infDist w G / 3 at hy
    change dist y z < (A + 1) * infDist w G
    linarith [dist_triangle_right y z w, infDist_nonneg (x := w) (s := G)]
  calc
    volume (ball z ((A + 1) * infDist w G)) =
        ENNReal.ofReal ((3 * A + 3)^2) * volume (ball w (witnessRadius G w)) := by
      rw [show (A + 1) * infDist w G = (3 * A + 3) * witnessRadius G w by
        unfold witnessRadius; ring]
      exact volume_ball_dilate z w (by linarith) _
    _ ≤ _ := mul_le_mul_right (measure_mono (subset_inter (witness_ball_subset_band hK hw) hB)) _

/-- In the rank plane, dilating disjoint disks by `c` costs at most a factor `c²`
in area. Positivity or boundedness of the individual radii is not needed here. -/
theorem volume_enlargements_le {u H : Set P} {r : P → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : u.Countable) (hd : u.PairwiseDisjoint fun w ↦ ball w (r w))
    (hH : (⋃ w ∈ u, ball w (r w)) ⊆ H) :
    volume (⋃ w ∈ u, ball w (c * r w)) ≤ ENNReal.ofReal (c^2) * volume H := by
  have hscale (w : P) : volume (ball w (c * r w)) =
      ENNReal.ofReal (c ^ 2) * volume (ball w (r w)) := volume_ball_dilate w w hc _
  calc
    volume (⋃ w ∈ u, ball w (c * r w)) ≤ ∑' w : u, volume (ball (w : P) (c * r w)) :=
      measure_biUnion_le volume hu _
    _ = ENNReal.ofReal (c^2) * (∑' w : u, volume (ball (w : P) (r w))) := by
      simp_rw [hscale, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (c^2) * volume (⋃ w ∈ u, ball w (r w)) := by
      rw [measure_biUnion hu hd (fun _ _ ↦ measurableSet_ball)]
    _ ≤ _ := mul_le_mul_right (measure_mono hH) _

/-- An open majorizing set can be used even if one does not wish to use
`measurableSet_badCenters` in downstream area averaging. -/
theorem exists_open_bad_cover (G : Set P) {K L A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ U : Set P, IsOpen U ∧ badCenters G K L A ⊆ U ∧
      volume U ≤ ENNReal.ofReal ((dilation A)^2) * volume (band G K L) := by
  obtain ⟨u, _, hu, hd, hH, hcov⟩ := exists_disjoint_witness_cover (L := L) G hK hA
  exact ⟨_, isOpen_biUnion fun _ _ ↦ isOpen_ball, hcov,
    volume_enlargements_le (by unfold dilation; linarith) hu hd hH⟩

/-- The witness-disk weak estimate in extended Haar area, without a finite-band assumption. -/
theorem volume_badCenters_le (G : Set P) {K L A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    volume (badCenters G K L A) ≤ ENNReal.ofReal ((dilation A)^2) * volume (band G K L) := by
  obtain ⟨_, _, hsub, hU⟩ := exists_open_bad_cover (L := L) G hK hA
  exact (measure_mono hsub).trans hU

/-- Real-valued area version. For a bounded band supply `hH.measure_lt_top.ne`. -/
theorem area_badCenters_le (G : Set P) {K L A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hfin : volume (band G K L) ≠ ∞) :
    volume.real (badCenters G K L A) ≤ (dilation A)^2 * volume.real (band G K L) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (volume_badCenters_le G hK hA)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using h

/- The variable height on a root window. -/

/-- The cone supremum over the open window (the supremum need not be attained). -/
def height (G : Set P) (x : P) (ro D lam h0 : ℝ) (z : P) : ℝ :=
  max h0 (⨆ w : ball x ro, D * infDist (w : P) G - lam * dist z w)

private theorem bddAbove_cones (G : Set P) (x z : P) (ro : ℝ) {D lam : ℝ}
    (hD : 0 ≤ D) (hlam : 0 ≤ lam) :
    BddAbove (range fun w : ball x ro ↦ D * infDist (w : P) G - lam * dist z w) := by
  refine ⟨D * (infDist x G + ro), ?_⟩
  rintro _ ⟨w, rfl⟩
  have hw : infDist (w : P) G ≤ infDist x G + ro :=
    infDist_le_infDist_add_dist.trans (add_le_add_right (mem_ball.1 w.2).le _)
  exact (sub_le_self _ (mul_nonneg hlam dist_nonneg)).trans (mul_le_mul_of_nonneg_left hw hD)

theorem floor_le_height (G : Set P) (x : P) (ro D lam h0 : ℝ) (z : P) :
    h0 ≤ height G x ro D lam h0 z := le_max_left _ _

/-- Any single cone centered in the window is below the height everywhere. -/
theorem cone_le_height {G : Set P} {x w : P} {ro D lam h0 : ℝ}
    (hD : 0 ≤ D) (hlam : 0 ≤ lam) (hw : w ∈ ball x ro) (z : P) :
    D * infDist w G - lam * dist z w ≤ height G x ro D lam h0 z :=
  (le_ciSup (bddAbove_cones G x z ro hD hlam) ⟨w, hw⟩).trans (le_max_right _ _)

/-- At every point of the window, test the cone with its center at that point. -/
theorem height_majorizes {G : Set P} {x z : P} {ro D lam h0 : ℝ}
    (hD : 0 ≤ D) (hlam : 0 ≤ lam) (hz : z ∈ ball x ro) :
    D * infDist z G ≤ height G x ro D lam h0 z := by
  simpa only [dist_self, mul_zero, sub_zero] using
    cone_le_height (G := G) (h0 := h0) hD hlam hz z

/-- The Lipschitz constant of the full height is `lam`, not the size factor `D`. -/
theorem lipschitz_height (G : Set P) (x : P) {ro D lam h0 : ℝ}
    (hD : 0 ≤ D) (hlam : 0 ≤ lam) : LipschitzWith lam.toNNReal (height G x ro D lam h0) := by
  rcases isEmpty_or_nonempty (↥(ball x ro)) with he | hn
  · have hconst : height G x ro D lam h0 = fun _ ↦ max h0 0 := by
      funext z
      simp [height, iSup_of_empty']
    rw [hconst]
    exact (LipschitzWith.const _).weaken zero_le
  apply LipschitzWith.of_le_add_mul'
  intro z y
  apply max_le
  · exact (floor_le_height G x ro D lam h0 y).trans
      (le_add_of_nonneg_right (mul_nonneg hlam dist_nonneg))
  · refine ciSup_le fun w ↦ ?_
    have ht := cone_le_height (G := G) (h0 := h0) hD hlam w.2 y
    have htri := mul_le_mul_of_nonneg_left (dist_triangle_left y (w : P) z) hlam
    linarith

/-- Strict excess above a threshold not below the floor admits a genuine cone
witness in the open window; no maximizer on the window is required. -/
theorem lt_height_iff {G : Set P} {x z : P} {ro D lam h0 t : ℝ}
    (hro : 0 < ro) (hD : 0 ≤ D) (hlam : 0 ≤ lam) (ht : h0 ≤ t) :
    t < height G x ro D lam h0 z ↔
      ∃ w ∈ ball x ro, t < D * infDist w G - lam * dist z w := by
  have : Nonempty (↥(ball x ro)) := ⟨⟨x, mem_ball_self hro⟩⟩
  rw [height, lt_max_iff, or_iff_right ht.not_gt,
    lt_ciSup_iff (bddAbove_cones G x z ro hD hlam)]
  simp only [Subtype.exists, exists_prop]

/-- All roots `x` with `infDist x G ≤ K` charge their height excess to the same
bad set. For the window `ro = 3*L`, the size condition reduces to `K ≤ L`. -/
theorem height_excess_subset_badCenters {G : Set P} {x : P} {ro D lam h0 K L : ℝ}
    (hro : 0 < ro) (hD : 0 < D) (hlam : 0 < lam) (hK : 0 ≤ K)
    (hx : infDist x G ≤ K) (hwin : ro + K ≤ 4 * L) (hfloor : h0 ≤ 2 * D * K) :
    {z | 2 * D * K < height G x ro D lam h0 z} ⊆ badCenters G K L (D / lam) := by
  intro z hz
  obtain ⟨w, hw, hc⟩ := (lt_height_iff hro hD.le hlam.le hfloor).1 hz
  have hlo : 2 * K < infDist w G := by
    apply lt_of_mul_lt_mul_left (a := D) _ hD.le
    linarith [mul_nonneg hlam.le (dist_nonneg (x := z) (y := w))]
  have hhi : infDist w G ≤ 4 * L := by
    have hwx : dist w x < ro := hw
    linarith [infDist_le_infDist_add_dist (x := w) (y := x) (s := G)]
  refine ⟨w, ⟨hlo, hhi⟩, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
  linarith [show 0 ≤ 2 * D * K by positivity]

/-- Interior upgrade for the selected patch. If the bad area in the patch is less
than one `r`-disk, then at every point with an `r`-buffer the height is bounded
by `t + lam*r`. Apply with `hf := lipschitz_height ...` and
`hbad := height_excess_subset_badCenters ...`. -/
theorem le_of_small_bad_area {f : P → ℝ} {lam : ℝ≥0} (hf : LipschitzWith lam f)
    {B : Set P} {x z : P} {R r t : ℝ} (hbad : {w | t < f w} ⊆ B)
    (hz : r + dist z x ≤ R)
    (hsmall : volume.real (ball x R ∩ B) < volume.real (ball (0 : P) r)) :
    f z ≤ t + lam * r := by
  by_contra! ht
  have hsub : ball z r ⊆ ball x R ∩ B := by
    intro w hw
    refine ⟨ball_subset_ball' hz hw, hbad ?_⟩
    have hd := mul_le_mul_of_nonneg_left (mem_ball'.1 hw).le lam.coe_nonneg
    change t < f w
    linarith [hf.le_add_mul z w]
  have hm := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset inter_subset_left measure_ball_ne_top)
  rw [Measure.addHaar_real_ball_center volume z r] at hm
  exact hsmall.not_ge hm

end RankPatchBad3
