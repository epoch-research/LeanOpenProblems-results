import Submission.Proof.Square

/-! # Asymptotic miniaturization of rich-center configurations

The geometric reduction `Cutting` is a hypothesis. Its input can be taken arbitrarily
large **after** fixing both the output budget `7*k` and the desired diameter. This
allows the diameter to tend to zero without changing the quadratic density constant.

`denseCollapsingTemplates_iff_miniaturization` stabilizes the entire labeled incidence
matrix over all positive scales. `denseCollapsingTemplates_iff_not_erdos104` characterizes
failure of the conjecture by these templates assuming `Cutting`; the implication from
templates to failure does not need `Cutting`.
-/

open scoped EuclideanGeometry Topology
open EuclideanGeometry Finset Filter

namespace Audit104.Patterns
noncomputable section
open scoped Classical
open Square

/-- The standalone bounded-square reduction. All counts and their quotients are natural
numbers; only the estimate for the distance is real-valued. -/
def Cutting : Prop :=
  ∀ (P H : Finset ℝ²) (k L : ℕ) (loX loY : ℝ),
    0 < P.card → 0 < k → 0 < L → Audit104.Square.RichCenters P H →
    (∀ h ∈ H, h 0 ∈ Set.Ico loX (loX + 1) ∧ h 1 ∈ Set.Ico loY (loY + 1)) →
    ∃ Q S : Finset ℝ², Q.card ≤ 7*k ∧ S ⊆ H ∧ Audit104.Square.RichCenters Q S ∧
      (∀ h ∈ S, ∀ z ∈ S, dist h z ≤ 1/(L:ℝ) + ((k:ℝ)+1)/P.card + Real.sqrt (2/(L:ℝ))) ∧
      H.card ≤ 10*P.card^2/k + ((3*P.card/k+1)*L + 1512*P.card^2/k^2)*S.card

/-- The centers of *all* unit circles containing three distinct pins. -/
def allCenters (P : Finset ℝ²) : Finset ℝ² :=
  (rich_finite P 3 le_rfl).toFinset.image Sphere.center

@[simp] theorem mem_allCenters {P : Finset ℝ²} {h : ℝ²} :
    h ∈ allCenters P ↔ 3 ≤ (pins P h).card := by
  constructor
  · intro hh
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hh
    have hs' := (rich_finite P 3 le_rfl).mem_toFinset.mp hs
    have hu : unitSphere s.center = s := Sphere.ext rfl hs'.1.symm
    change 3 ≤ (pts P (unitSphere s.center)).card
    rw [hu, pts_card]; exact hs'.2
  · intro hh
    exact mem_image.mpr ⟨unitSphere h, (rich_finite P 3 le_rfl).mem_toFinset.mpr
      ⟨rfl, hh.trans_eq (pts_card P (unitSphere h))⟩, rfl⟩

theorem rich_allCenters (P : Finset ℝ²) : RichCenters P (allCenters P) :=
  fun _ hh ↦ mem_allCenters.mp hh

@[simp] theorem card_allCenters (P : Finset ℝ²) :
    (allCenters P).card = Audit104.Counting.unitCircleCount P := by
  change _ = (rich P 3).ncard
  rw [Set.ncard_eq_toFinset_card _ (rich_finite P 3 le_rfl)]
  apply card_image_iff.mpr
  intro s hs t ht he
  exact Sphere.ext he (((rich_finite P 3 le_rfl).mem_toFinset.mp hs).1.trans
    ((rich_finite P 3 le_rfl).mem_toFinset.mp ht).1.symm)

/-- Failure gives arbitrarily large inputs with quadratically many marks in a *single*
unit square, with one density constant independent of the lower bound `N`. -/
theorem dense_squares_of_not_erdos104 (hf : ¬ Audit104.Counting.Subquadratic) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ N : ℕ, ∃ (P H : Finset ℝ²) (B : ℤ × ℤ),
      N ≤ P.card ∧ RichCenters P H ∧ (∀ h ∈ H, cellOf h = B) ∧ P.card^2 ≤ d * H.card := by
  have hns : ¬ Sparse Audit104.Counting.unitCircleCount := fun hs ↦ hf (sparse_iff_full.mp hs)
  unfold Sparse at hns
  push Not at hns
  obtain ⟨b, hb⟩ := hns
  have hb0 : 0 < b := by
    obtain ⟨P, _, hp⟩ := hb 0
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hp
  refine ⟨81*b^2, Nat.mul_pos (by decide) (pow_pos hb0 _), ?_⟩
  intro N
  obtain ⟨P, hN, hd⟩ := hb (N+1)
  have hn : 0 < P.card := by omega
  have hr := rich_allCenters P
  obtain ⟨B, hB⟩ := exists_dense_unit_square hr
  let H := marksIn (allCenters P) B
  refine ⟨P, H, B, by omega, fun h hh ↦ hr h (mem_marksIn.mp hh).1,
    fun _ hh ↦ (mem_marksIn.mp hh).2, ?_⟩
  rw [← card_allCenters] at hd
  apply Nat.le_of_mul_le_mul_right (c := P.card^2) _ (by positivity)
  calc
    P.card^2 * P.card^2 = (P.card^2)^2 := by ring
    _ ≤ (b*(allCenters P).card)^2 := Nat.pow_le_pow_left hd.le 2
    _ = b^2 * (allCenters P).card^2 := by ring
    _ ≤ b^2 * (81*P.card^2*H.card) := Nat.mul_le_mul_left _ hB
    _ = (81*b^2 * H.card) * P.card^2 := by ring

/-- Natural-number absorption: the additive error spends at most half the available
density. The coefficient of the surviving marks times `k²` is at most `1516*n²`. -/
private theorem absorb_cutting {n h d k L s : ℕ} (hn : 0 < n) (hk : 0 < k) (hL : 0 < L)
    (hd : n^2 ≤ d*h) (hkd : 20*d ≤ k) (hscale : k*L ≤ n)
    (hcut : h ≤ 10*n^2/k + ((3*n/k+1)*L + 1512*n^2/k^2)*s) : k^2 ≤ (3032*d)*s := by
  let err := 10*n^2/k
  let coeff := (3*n/k+1)*L + 1512*n^2/k^2
  have hmain : n^2 ≤ d*(err + coeff*s) := hd.trans (Nat.mul_le_mul_left d hcut)
  have herr : 2*d*err ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_right (c := k) _ hk
    calc
      2*d*err*k = 2*d*(err*k) := by ring
      _ ≤ 2*d*(10*n^2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = n^2*(20*d) := by ring
      _ ≤ n^2*k := Nat.mul_le_mul_left _ hkd
  have hsurv : n^2 ≤ 2*d*(coeff*s) := by nlinarith only [hmain, herr]
  have hkn : k ≤ n := (Nat.le_mul_of_pos_right k hL).trans hscale
  have hfloor : (3*n/k+1)*k ≤ 3*n+k := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hcoeff : coeff*k^2 ≤ 1516*n^2 := by
    calc
      _ = ((3*n/k+1)*k)*(k*L) + (1512*n^2/k^2)*k^2 := by dsimp [coeff]; ring
      _ ≤ (3*n+n)*n + 1512*n^2 := Nat.add_le_add
        (Nat.mul_le_mul (hfloor.trans (Nat.add_le_add_left hkn _)) hscale) (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right (c := n^2) _ (by positivity)
  calc
    k^2*n^2 ≤ k^2*(2*d*(coeff*s)) := Nat.mul_le_mul_left _ hsurv
    _ = (2*d*s)*(coeff*k^2) := by ring
    _ ≤ (2*d*s)*(1516*n^2) := Nat.mul_le_mul_left _ hcoeff
    _ = _ := by ring

/-- The marks lie inside one open ball of radius `δ/2`, not just in a set with a
pairwise bound. -/
def InDiameterBall (S : Finset ℝ²) (δ : ℝ) : Prop :=
  ∃ o : ℝ², (S : Set ℝ²) ⊆ Metric.ball o (δ / 2)

theorem InDiameterBall.dist_lt {S : Finset ℝ²} {δ : ℝ} (hb : InDiameterBall S δ)
    {h z : ℝ²} (hh : h ∈ S) (hz : z ∈ S) : dist h z < δ := by
  obtain ⟨o, ho⟩ := hb
  have hh' := Metric.mem_ball.mp (ho hh)
  have hz' := Metric.mem_ball.mp (ho hz)
  linarith only [dist_triangle_right h z o, hh', hz']

/-- At every sufficiently large budget `k`, *all* positive collapse scales work,
without changing either `k` or the density constant `C`. -/
def Miniaturization : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ δ : ℝ, 0 < δ → ∃ Q S : Finset ℝ²,
    Q.card ≤ 7*k ∧ k^2 ≤ C*S.card ∧ RichCenters Q S ∧ InDiameterBall S δ

private theorem exists_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ 2/(L:ℝ) + Real.sqrt (2/(L:ℝ)) < δ/2 := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  have ht' : Tendsto (fun L : ℕ ↦ 2/(L:ℝ) + Real.sqrt (2/(L:ℝ))) atTop (𝓝 0) := by
    simpa using ht.add ht.sqrt
  exact ((eventually_ge_atTop (1:ℕ)).and (ht'.eventually_lt_const (by positivity))).exists

/-- Conditional miniaturization: choose `k ≥ 20*d` first. Given `δ`, choose `L`,
then use a dense input of size at least `(k+1)*L`. No density loss depends on `δ`. -/
theorem miniaturization_of_not_erdos104 (hc : Cutting) (hf : ¬ Audit104.Counting.Subquadratic) :
    Miniaturization := by
  obtain ⟨d, hd, hsq⟩ := dense_squares_of_not_erdos104 hf
  refine ⟨3032*d, Nat.mul_pos (by decide) hd, 20*d, ?_⟩
  intro k hk δ hδ
  have hk0 : 0 < k := by omega
  obtain ⟨L, hL, hsmall⟩ := exists_scale hδ
  obtain ⟨P, H, B, hn, hr, hbox, hdens⟩ := hsq ((k+1)*L)
  have hn0 : 0 < P.card := (by positivity : 0 < (k+1)*L).trans_le hn
  obtain ⟨Q, S, hQ, _, hrs, hdist, hcount⟩ := hc P H k L (B.1 : ℝ) (B.2 : ℝ)
    hn0 hk0 hL hr (fun z hz ↦ cellOf_eq_iff.mp (hbox z hz))
  have hscale : k*L ≤ P.card := (Nat.mul_le_mul_right L (Nat.le_succ k)).trans hn
  refine ⟨Q, S, hQ, absorb_cutting hn0 hk0 hL hdens hk hscale hcount, hrs, ?_⟩
  have hratio : ((k:ℝ)+1)/P.card ≤ 1/(L:ℝ) := by
    apply (div_le_div_iff₀ (by exact_mod_cast hn0) (by exact_mod_cast hL)).mpr
    rw [one_mul]; exact_mod_cast hn
  rcases S.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact ⟨0, by simp⟩
  refine ⟨o, fun z hz ↦ Metric.mem_ball.mpr ?_⟩
  calc
    dist z o ≤ _ := hdist z hz o ho
    _ ≤ 1/(L:ℝ) + 1/(L:ℝ) + Real.sqrt (2/(L:ℝ)) := by gcongr
    _ = 2/(L:ℝ) + Real.sqrt (2/(L:ℝ)) := by ring
    _ < δ/2 := hsmall

private theorem richCenters_mono {Q S P H : Finset ℝ²} (hr : RichCenters Q S)
    (hQP : Q ⊆ P) (hHS : H ⊆ S) : RichCenters P H := by
  intro h hh
  refine (hr h (hHS hh)).trans (card_le_card ?_)
  intro p hp
  obtain ⟨hpQ, hd⟩ := mem_pins.mp hp
  exact mem_pins.mpr ⟨hQP hpQ, hd⟩

/-- The converse needs no cutting and no diameter hypothesis: arbitrarily large budgets,
a fixed linear pin bound, and a quadratic lower bound on distinct rich centers suffice. -/
theorem not_erdos104_of_dense_configurations {A C : ℕ} (hA : 0 < A)
    (hw : ∀ K : ℕ, ∃ k ≥ K, ∃ Q S : Finset ℝ²,
      Q.card ≤ A*k ∧ k^2 ≤ C*S.card ∧ RichCenters Q S) :
    ¬ Audit104.Counting.Subquadratic := by
  intro hf
  obtain ⟨N, hN⟩ := sparse_iff_full.mpr hf ((A^2+1)*C)
  obtain ⟨k, hk, Q, S, hQ, hS, hr⟩ := hw (N+1)
  obtain ⟨P, hQP, hP⟩ := Infinite.exists_superset_card_eq Q (A*k) hQ
  have hrP := richCenters_mono hr hQP (Finset.Subset.refl S)
  have hn : N ≤ P.card := by
    rw [hP]; exact (by omega : N ≤ k).trans (Nat.le_mul_of_pos_left k hA)
  have hu := (Nat.mul_le_mul_left ((A^2+1)*C) hrP.card_le_unitCircleCount).trans (hN P hn)
  rw [hP] at hu
  have hk0 : 0 < k := by omega
  nlinarith only [hu, Nat.mul_le_mul_left (A^2+1) hS, pow_pos hk0 2]

theorem not_erdos104_of_miniaturization (hm : Miniaturization) :
    ¬ Audit104.Counting.Subquadratic := by
  obtain ⟨C, _, K, hw⟩ := hm
  apply not_erdos104_of_dense_configurations (A := 7) (C := C) (by decide)
  intro N
  obtain ⟨Q, S, hQ, hS, hr, _⟩ := hw (max K N) (le_max_left ..) 1 zero_lt_one
  exact ⟨max K N, le_max_right .., Q, S, hQ, hS, hr⟩

theorem miniaturization_iff_not_erdos104 (hc : Cutting) :
    Miniaturization ↔ ¬ Audit104.Counting.Subquadratic :=
  ⟨not_erdos104_of_miniaturization, miniaturization_of_not_erdos104 hc⟩

/-- A labeled incidence matrix: the row at center label `j : Fin m` specifies its pin
labels in `Fin q`, of which at least three are distinct. For fixed `q,m` this is a
finite type, independent of all coordinates. -/
abbrev Template (q m : ℕ) :=
  {E : Fin m → Finset (Fin q) // ∀ j, 3 ≤ (E j).card}

/-- An *exact* realization, not merely a list of required edges. Both label maps are
injective, and all center labels lie in the specified ball at the origin. -/
def Template.Realizable {q m : ℕ} (T : Template q m) (δ : ℝ) : Prop :=
  ∃ (p : Fin q ↪ ℝ²) (z : Fin m ↪ ℝ²),
    (∀ j i, i ∈ T.1 j ↔ dist (z j) (p i) = 1) ∧ ∀ j, z j ∈ Metric.ball (0 : ℝ²) (δ/2)

/-- One discrete matrix, realizable with its centers arbitrarily close to the origin. -/
def Template.Collapses {q m : ℕ} (T : Template q m) : Prop :=
  ∀ δ : ℝ, 0 < δ → T.Realizable δ

theorem Template.Realizable.mono {q m : ℕ} {T : Template q m} {δ ε : ℝ}
    (hT : T.Realizable δ) (hδε : δ ≤ ε) : T.Realizable ε := by
  obtain ⟨p, z, he, hb⟩ := hT
  exact ⟨p, z, he, fun j ↦ Metric.ball_subset_ball (by linarith) (hb j)⟩

/-- Lift a geometric configuration to an exact labeled template of fixed size. Pad the
pins and thin the centers *before* recording the matrix, so extra incidences caused by
padding are recorded too. Translate the entire realization to normalize its ball. -/
theorem exists_template_of_configuration {q m : ℕ} {Q S : Finset ℝ²} {δ : ℝ}
    (hq : Q.card ≤ q) (hm : m ≤ S.card) (hr : RichCenters Q S) (hb : InDiameterBall S δ) :
    ∃ T : Template q m, T.Realizable δ := by
  obtain ⟨P, hQP, hP⟩ := Infinite.exists_superset_card_eq Q q hq
  obtain ⟨H, hHS, hH⟩ := exists_subset_card_eq hm
  have hrP := richCenters_mono hr hQP hHS
  let ep := (Finset.equivFinOfCardEq hP).symm
  let ez := (Finset.equivFinOfCardEq hH).symm
  let p : Fin q ↪ ℝ² := ep.toEmbedding.trans (Function.Embedding.subtype _)
  let z : Fin m ↪ ℝ² := ez.toEmbedding.trans (Function.Embedding.subtype _)
  have hpmap : univ.map p = P := by
    simp only [p, ← Finset.map_map, map_univ_equiv, univ_eq_attach, attach_map_val]
  have hzmem (j : Fin m) : z j ∈ H := (ez j).property
  let E (j : Fin m) := univ.filter (fun i : Fin q ↦ dist (z j) (p i) = 1)
  have hrow (j : Fin m) : 3 ≤ (E j).card := by
    have hh := hrP (z j) (hzmem j)
    rw [← hpmap, pins_eq_filter, filter_map, card_map] at hh
    exact hh
  obtain ⟨o, ho⟩ := hb
  refine ⟨⟨E, hrow⟩, p.trans (Equiv.subRight o).toEmbedding,
    z.trans (Equiv.subRight o).toEmbedding, ?_, ?_⟩
  · intro j i
    change i ∈ E j ↔ dist (z j - o) (p i - o) = 1
    simp [E]
  · intro j
    change z j - o ∈ Metric.ball (0 : ℝ²) (δ/2)
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using ho (hHS (hzmem j))

/-- Removing labels loses no cardinality, because both label maps are embeddings. -/
theorem Template.Realizable.configuration {q m : ℕ} {T : Template q m} {δ : ℝ}
    (ht : T.Realizable δ) : ∃ Q S : Finset ℝ²,
      Q.card = q ∧ S.card = m ∧ RichCenters Q S ∧ InDiameterBall S δ := by
  obtain ⟨p, z, he, hb⟩ := ht
  refine ⟨univ.map p, univ.map z, by simp, by simp, ?_, 0, ?_⟩
  · intro h hh
    obtain ⟨j, _, rfl⟩ := mem_map.mp hh
    calc
      3 ≤ (T.1 j).card := T.2 j
      _ = ((T.1 j).map p).card := (card_map _).symm
      _ ≤ (pins (univ.map p) (z j)).card := card_le_card <| by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
        exact mem_pins.mpr ⟨mem_map_of_mem p (mem_univ i), (he j i).mp hi⟩
  · intro h hh
    obtain ⟨j, _, rfl⟩ := mem_map.mp hh
    exact hb j

/-- Finite-pattern stabilization in the punctured right neighborhood of zero. A matrix
occurring frequently at zero works at *every* positive diameter by monotonicity. -/
theorem exists_collapsing_template {q m : ℕ}
    (hall : ∀ δ : ℝ, 0 < δ → ∃ T : Template q m, T.Realizable δ) :
    ∃ T : Template q m, T.Collapses := by
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ T : Template q m, T.Realizable δ :=
    Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ) hall
  obtain ⟨T, hT⟩ := frequently_exists.mp hnear.frequently
  refine ⟨T, fun δ hδ ↦ ?_⟩
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨ε, hε, heδ⟩ := (hT.and_eventually he).exists
  exact hε.mono heδ.2.le

/-- For each sufficiently large `k`, the sizes *and the whole labeled incidence matrix*
are chosen before `δ`. The center count is the ceiling of `k²/C` (not rounded down). -/
def DenseCollapsingTemplates : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ K : ℕ, ∀ k ≥ K, ∃ T : Template (7*k) (k^2 ⌈/⌉ C), T.Collapses

theorem denseCollapsingTemplates_iff_miniaturization :
    DenseCollapsingTemplates ↔ Miniaturization := by
  constructor
  · rintro ⟨C, hC, K, hK⟩
    refine ⟨C, hC, K, fun k hk δ hδ ↦ ?_⟩
    obtain ⟨T, hT⟩ := hK k hk
    obtain ⟨Q, S, hQ, hS, hr, hb⟩ := (hT δ hδ).configuration
    exact ⟨Q, S, hQ.le, (ceilDiv_le_iff_le_mul (show 0 < C from hC)).mp hS.ge, hr, hb⟩
  · rintro ⟨C, hC, K, hK⟩
    refine ⟨C, hC, K, fun k hk ↦ exists_collapsing_template (fun δ hδ ↦ ?_)⟩
    obtain ⟨Q, S, hQ, hS, hr, hb⟩ := hK k hk δ hδ
    exact exists_template_of_configuration hQ ((ceilDiv_le_iff_le_mul (show 0 < C from hC)).mpr hS)
      hr hb

/-- The disproof direction is unconditional. -/
theorem not_erdos104_of_denseCollapsingTemplates (ht : DenseCollapsingTemplates) :
    ¬ Audit104.Counting.Subquadratic :=
  not_erdos104_of_miniaturization (denseCollapsingTemplates_iff_miniaturization.mp ht)

/-- Conditional equivalence with dense families of fixed collapsing templates. -/
theorem denseCollapsingTemplates_iff_not_erdos104 (hc : Cutting) :
    DenseCollapsingTemplates ↔ ¬ Audit104.Counting.Subquadratic :=
  denseCollapsingTemplates_iff_miniaturization.trans (miniaturization_iff_not_erdos104 hc)

theorem erdos104_iff_no_denseCollapsingTemplates (hc : Cutting) :
    Audit104.Counting.Subquadratic ↔ ¬ DenseCollapsingTemplates := by
  rw [denseCollapsingTemplates_iff_not_erdos104 hc, not_not]

end
end Audit104.Patterns
