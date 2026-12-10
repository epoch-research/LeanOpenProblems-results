import Submission.E101.Extract.RankTree

/-!
# One occupied address and one area account per comparable leaf

Write `n = j+e`, `k = 2^n`, `L = Q.side`, `D = diam G Q`, and `σ = kD/L`.
We use the *whole closed physical image* of a leaf as its account. It lies
within `ρ.B * σ` of either local witness, and has area at least
`areaCoeff ρ * σ²`. Distinct accounts are only a.e. disjoint. In particular
`occupancy` counts leaf indices before any identification of physical points.
-/
namespace E101.RankHarvest
noncomputable section
open Finset RankTree MeasureTheory
open RankLocal (Chart)
open scoped Classical

abbrev region (G : Chart) (S : Node) := G.A.rankImage G.B G.ab (box G S)

def scale (n : ℕ) (G : Chart) (Q : Node) := step n Q * diam G Q

def candidates (n : ℕ) (G : Chart) (Q : Node) (F : Finset Node) (ρ : Rates) :=
  band F n (diam G) (scale n G Q) (ρ.γ/4) ρ.B

def areaCoeff (ρ : Rates) := ρ.f * (ρ.γ/4)^2

/-- Maximum local population at radius `t * σ`, independent of `k,L,D`. -/
def load (ρ : Rates) (t : ℝ) := (2*(t + ρ.B))^2 / areaCoeff ρ

theorem gamma_pos {ρ : Rates} (hc : 0 < ρ.c) : 0 < ρ.γ := by unfold Rates.γ; positivity

theorem bandMax_pos {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) : 0 < ρ.B := by
  unfold Rates.B Rates.C Rates.γ; positivity

theorem areaCoeff_pos {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) : 0 < areaCoeff ρ := by
  unfold areaCoeff Rates.γ; positivity

theorem load_pos {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) {t : ℝ} (ht : 0 ≤ t) :
    0 < load ρ t := by
  have hB := bandMax_pos hc hf
  unfold load
  exact div_pos (sq_pos_of_pos (by positivity)) (areaCoeff_pos hc hf)

theorem scale_pos {G : Chart} {Q : Node} (n : ℕ) (hD : 0 < diam G Q) : 0 < scale n G Q := by
  have hL : (0 : ℝ) < Q.side := Nat.cast_pos.mpr Q.side_pos
  unfold scale step; positivity

theorem mem_candidates {n G Q F ρ S} : S ∈ candidates n G Q F ρ ↔
    S ∈ F ∧ S.lev = n ∧ ρ.γ/4 * scale n G Q ≤ diam G S ∧ diam G S ≤ ρ.B * scale n G Q :=
  mem_filter

theorem candidate_side {n G Q F ρ S} (hs : S ∈ candidates n G Q F ρ) : S.side = 2^n := by
  rw [Node.side, (mem_candidates.mp hs).2.1]

theorem point_mem_region {G : Chart} {S : Node} {a : Addr} (ha : a ∈ S.cells) : G.point a ∈ region G S :=
  Set.mem_image_of_mem _ (G.mem_box.mpr (S.rect.cells_subset_vertices ha))

/-- In the sup metric the compact parent fits in a single ball of *diameter*
`D` (not just radius `D`). The minima in the two coordinates may be attained
at different points; the center need not be a site. -/
theorem parent_disk (G : Chart) (Q : Node) : ∃ o, region G Q ⊆ Metric.closedBall o (diam G Q/2) := by
  let D := diam G Q
  have hc := G.A.isCompact_rankImage G.B G.ab (box G Q)
  have hn : (region G Q).Nonempty := ⟨_, point_mem_region Q.corner_mem⟩
  obtain ⟨a, ha, hmin₁⟩ := hc.exists_isMinOn hn continuous_fst.continuousOn
  obtain ⟨b, hb, hmin₂⟩ := hc.exists_isMinOn hn continuous_snd.continuousOn
  refine ⟨(a.1 + D/2, b.2 + D/2), fun z hz => ?_⟩
  have bound (u) (hu : u ∈ region G Q) : max |z.1-u.1| |z.2-u.2| ≤ D :=
    Metric.dist_le_diam_of_mem hc.isBounded hz hu
  have hx := (abs_le.mp ((le_max_left ..).trans (bound a ha))).2
  have hy := (abs_le.mp ((le_max_right ..).trans (bound b hb))).2
  have lx := isMinOn_iff.mp hmin₁ z hz
  have ly := isMinOn_iff.mp hmin₂ z hz
  change max |z.1-(a.1+D/2)| |z.2-(b.2+D/2)| ≤ D/2
  rw [max_le_iff, abs_le, abs_le]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A choice only on `K`. Every representative is an input bit in the
half-open central half, not a freely chosen center of a physical rectangle. -/
def Represents (sites : Finset Addr) (K : Finset Node) (p : Node → Addr) : Prop :=
  ∀ S ∈ K, p S ∈ sites ∧ p S ∈ (central S (S.side/4)).cells

theorem Represents.cell {sites K p} (hp : Represents sites K p) {S} (hs : S ∈ K) : p S ∈ S.cells := by
  have fits : RankLocal.Fits (central S (S.side/4)) S.rect := by
    constructor <;> dsimp [central, Node.rect, RankBill.Rect.square] <;> omega
  exact fits.cells (hp S hs).2

variable {e j : ℕ} {G : Chart} {sites : Finset Addr} {w : Addr → ℝ} {d U ε : ℝ}
  {ρ : Rates} {Q : Node} {F : Finset Node}
local notation "K" => candidates (j+e) G Q F ρ
local notation "σ" => scale (j+e) G Q
variable (h : Harvest e j G sites w d U ε ρ Q F)

include h in
/-- Take the early endpoint of the RankLocal pair stored by the harvest. -/
theorem representatives : ∃ p, Represents sites K p := by
  have site (S : Node) (hs : S ∈ K) : ∃ a ∈ sites, a ∈ (central S (S.side/4)).cells := by
    obtain ⟨g, hg, a, ha, _, _, hcent, _⟩ := (h.leaf S (mem_candidates.mp hs).1).pair
    exact ⟨a, ha, by simpa only [hg, Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using hcent⟩
  choose! p hp using site
  exact ⟨p, hp⟩

include h in
theorem rep_injOn {p} (hp : Represents sites K p) : Set.InjOn p K := by
  intro S hs T ht he
  by_contra ne
  have hd := h.tree.partition.disjoint (mem_candidates.mp hs).1 (mem_candidates.mp ht).1 ne
  exact disjoint_left.mp hd (hp.cell hs) (he ▸ hp.cell ht)

include h in
/-- Even *before* thinning, distinct comparable leaves give distinct actual
sites: the canonical address is a left inverse on certified sites only. -/
theorem card_represented_points {p} (hp : Represents sites K p) (cert : ∀ a ∈ sites, G.Site a) :
    ((K).image (fun S => G.point (p S))).card = (K).card := by
  apply card_image_of_injOn
  intro S hs T ht he
  apply rep_injOn h hp hs ht
  exact (G.site_spec (cert _ (hp S hs).1)).2.symm.trans
    ((congrArg (fun z => G.o + G.A.knotAddress G.B z) he).trans (G.site_spec (cert _ (hp T ht).1)).2)

include h in
/-- The rank-side upper count has constant one: each candidate uses `k²`
disjoint unit cells of `Q`. No endpoint counting on closed edges. -/
theorem card_candidates_le : ((K).card : ℝ) ≤ ((Q.side : ℝ)/(2:ℝ)^(j+e))^2 := by
  have pay : (K).card * (2^(j+e))^2 ≤ Q.side^2 := calc
    _ = ∑ _S ∈ K, (2^(j+e))^2 := by simp
    _ = ∑ S ∈ K, S.side^2 := sum_congr rfl fun S hs => by rw [candidate_side hs]
    _ ≤ ∑ S ∈ F, S.side^2 := sum_le_sum_of_subset (fun _ hs => (mem_candidates.mp hs).1)
    _ = _ := h.tree.partition.area
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast pay

include h in
/-- One disk for *all* representatives and their area accounts. -/
theorem regions_in_disk : ∃ o, ∀ S ∈ K, region G S ⊆ Metric.closedBall o (diam G Q/2) := by
  obtain ⟨o, ho⟩ := parent_disk G Q
  exact ⟨o, fun _ hs => (Set.image_mono (box_subset G (h.tree.partition.subset (mem_candidates.mp hs).1))).trans ho⟩

include h in
private theorem rank_disjoint : (K : Set Node).PairwiseDisjoint fun S => interior (box G S).carrier :=
  fun _ hs _ ht ne => box_disjoint G (h.tree.partition.disjoint (mem_candidates.mp hs).1 (mem_candidates.mp ht).1 ne)

include h in
/-- Shared boundary points and even shared tied segments are allowed. -/
theorem regions_aeDisjoint : (K : Set Node).Pairwise fun S T => AEDisjoint volume (region G S) (region G T) :=
  fun _ hs _ ht ne => G.A.aedisjoint_rankImage G.B G.ab (rank_disjoint h hs ht ne)

/-- The account includes its site and stays near it, even at a tie. -/
theorem region_near {p} (hp : Represents sites K p) {S} (hs : S ∈ K) :
    region G S ⊆ Metric.closedBall (G.point (p S)) (ρ.B * σ) := fun _ hz =>
  (Metric.dist_le_diam_of_mem (G.A.isCompact_rankImage G.B G.ab _).isBounded hz
    (point_mem_region (hp.cell hs))).trans (mem_candidates.mp hs).2.2.2

include h in
theorem region_area (hc : 0 < ρ.c) (hf : 0 < ρ.f) {S} (hs : S ∈ K) :
    areaCoeff ρ * σ^2 ≤ volume.real (region G S) ∧ volume.real (region G S) ≤ (2 * (ρ.B * σ))^2 := by
  obtain ⟨hF, _, lo, hi⟩ := mem_candidates.mp hs
  have hσ := scale_pos (j+e) h.root.diam_pos
  have hγ := gamma_pos hc
  constructor
  · calc
      _ = ρ.f * (ρ.γ/4 * σ)^2 := by rw [mul_pow]; unfold areaCoeff; ring
      _ ≤ ρ.f * (diam G S)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 2) hf.le
      _ ≤ _ := (h.leaf S hF).fat
  · exact (G.A.area_rankImage_le_sq_diam G.B G.ab _).trans
      (pow_le_pow_left₀ (mul_nonneg zero_le_two Metric.diam_nonneg) (mul_le_mul_of_nonneg_left hi zero_le_two) 2)

include h in
/-- Number of representatives in *any* closed physical ball at multiplier `t`.
Apply the RankArea a.e.-disjoint packing lemma to just the nearby leaves,
then cancel the positive `σ²` on both sides. -/
theorem occupancy (hc : 0 < ρ.c) (hf : 0 < ρ.f) {p} (hp : Represents sites K p)
    (o : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (((K).filter fun S => dist (G.point (p S)) o ≤ t*σ).card : ℝ) ≤ load ρ t := by
  let N := (K).filter fun S => dist (G.point (p S)) o ≤ t*σ
  have sub : N ⊆ K := filter_subset ..
  have hσ := scale_pos (j+e) h.root.diam_pos
  have bill : (N.card : ℝ) * (areaCoeff ρ * σ^2) ≤ (2*(t*σ + ρ.B*σ))^2 :=
    G.A.card_mul_area_le_of_exposed_in_ball G.B G.ab N (box G) ((rank_disjoint h).subset sub) (region G)
      (fun S _ => (G.A.measurableSet_rankImage G.B G.ab _).nullMeasurableSet) (fun _ _ _ hz => hz)
      (fun S => G.point (p S)) (mul_nonneg ht hσ.le) (mul_nonneg (bandMax_pos hc hf).le hσ.le)
      (fun _ hs => (mem_filter.mp hs).2) (fun _ hs => region_near hp (sub hs))
      (fun _ hs => (region_area h hc hf (sub hs)).1)
  apply (le_div_iff₀ (areaCoeff_pos hc hf)).2
  apply le_of_mul_le_mul_right (a := σ^2) _ (sq_pos_of_pos hσ)
  calc
    _ = (N.card : ℝ) * (areaCoeff ρ * σ^2) := mul_assoc ..
    _ ≤ _ := bill
    _ = _ := by ring

include h in
/-- The corresponding bound on the physical sites themselves (hence on any
subcrop), not just on the family of leaf indices. -/
theorem points_occupancy (hc : 0 < ρ.c) (hf : 0 < ρ.f) {p} (hp : Represents sites K p)
    {P : Finset (ℝ × ℝ)} (sub : P ⊆ (K).image (fun S => G.point (p S))) (o : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((P.filter fun z => dist z o ≤ t*σ).card : ℝ) ≤ load ρ t := by
  have le := card_le_card (filter_subset_filter (fun z => dist z o ≤ t*σ) sub)
  rw [filter_image] at le
  exact (Nat.cast_le.mpr (le.trans card_image_le)).trans (occupancy h hc hf hp o ht)

end
end E101.RankHarvest
