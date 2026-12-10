import Submission.RankRoster32
import Submission.RankPotential

/-! From graph-line events to the local roster estimate. All distances and disks in the
counting statements are in **centered rank** coordinates, not physical coordinates. -/
namespace Erdos101.RankTrackBridge

open Finset Metric
open RankPotential (Plane)
open scoped InnerProductSpace
noncomputable section

variable {I : Type*}

section
variable {V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma rank_univ (n : I → V) (b : I → ℝ) (c : ℝ) (p : V) :
    RankRoster.rank univ n b c p = RankPotential.rank n b c p := rfl

lemma zonogon_univ (n : I → V) : RankRoster.zonogon univ n = RankPotential.zonogon n := rfl
end

abbrev normals (m : I → ℝ) (i : I) : Plane := RankPotential.normal (m i)

def base (a : ℝ) : Plane := !₂[0, a]
def direction (s : ℝ) : Plane := !₂[1, s]
def tangent (s : ℝ) : Plane := NormedSpace.normalize (direction s)
def graphPoint (s a x : ℝ) : Plane := !₂[x, s*x+a]
def OnGraph (s a : ℝ) (p : Plane) : Prop := p 1 = s * p 0 + a

lemma direction_ne_zero (s : ℝ) : direction s ≠ 0 := by
  intro h
  simpa [direction] using congrArg (fun p : Plane => p 0) h

@[simp] lemma norm_tangent (s : ℝ) : ‖tangent s‖ = 1 :=
  NormedSpace.norm_normalize (direction_ne_zero s)

private lemma graphPoint_raw (s a x : ℝ) : graphPoint s a x = base a + x • direction s := by
  ext j; fin_cases j <;> simp [graphPoint, base, direction, add_comm, mul_comm]

lemma graphPoint_eq_param (s a x : ℝ) :
    graphPoint s a x = base a + (x * ‖direction s‖) • tangent s := by
  rw [mul_smul, tangent, NormedSpace.norm_smul_normalize, graphPoint_raw]

lemma param_eq_graphPoint (s a t : ℝ) :
    base a + t • tangent s = graphPoint s a (t * ‖direction s‖⁻¹) := by
  rw [graphPoint_raw, tangent, NormedSpace.normalize, smul_smul]

lemma eq_graphPoint {s a : ℝ} {p : Plane} (hp : OnGraph s a p) :
    p = graphPoint s a (p 0) := by
  ext j; fin_cases j
  · rfl
  · exact hp

lemma onGraph_iff_param (s a : ℝ) (p : Plane) :
    OnGraph s a p ↔ ∃ t : ℝ, p = base a + t • tangent s := by
  constructor
  · intro hp
    exact ⟨_, (eq_graphPoint hp).trans (graphPoint_eq_param ..)⟩
  · rintro ⟨t, rfl⟩
    rw [param_eq_graphPoint]; rfl

lemma normal_eq_iff_onGraph (s a : ℝ) (p : Plane) :
    ⟪RankPotential.normal s,p⟫_ℝ = a ↔ OnGraph s a p := by
  rw [RankPotential.inner_normal, OnGraph]; constructor <;> intro h <;> linarith

lemma inner_normal_tangent (u s : ℝ) :
    ⟪RankPotential.normal u,tangent s⟫_ℝ = ‖direction s‖⁻¹ * (s-u) := by
  rw [tangent, NormedSpace.normalize, real_inner_smul_right, RankPotential.inner_normal]
  simp [direction]

lemma transverse_iff (u s : ℝ) : ⟪RankPotential.normal u,tangent s⟫_ℝ ≠ 0 ↔ s ≠ u := by
  simp [inner_normal_tangent, direction_ne_zero, sub_ne_zero]

/-- Total physical point list. Only entries with unequal slopes are intersections. -/
def pairPoint (m b : I → ℝ) (q : I × I) : Plane :=
  graphPoint (m q.1) (b q.1) ((b q.2 - b q.1) / (m q.1 - m q.2))

lemma pairPoint_incident (m b : I → ℝ) {i j : I} (hs : m i ≠ m j) :
    OnGraph (m i) (b i) (pairPoint m b (i,j)) ∧ OnGraph (m j) (b j) (pairPoint m b (i,j)) := by
  refine ⟨rfl, ?_⟩
  change m i * ((b j - b i) / (m i - m j)) + b i = m j * ((b j - b i) / (m i - m j)) + b j
  field_simp [sub_ne_zero.mpr hs]; ring

lemma eq_pairPoint {m b : I → ℝ} {i j : I} {p : Plane} (hs : m i ≠ m j)
    (hi : OnGraph (m i) (b i) p) (hj : OnGraph (m j) (b j) p) : p = pairPoint m b (i,j) := by
  have hx : p 0 = (b j - b i) / (m i - m j) := by
    apply (eq_div_iff (sub_ne_zero.mpr hs)).2
    unfold OnGraph at hi hj; linarith [hi, hj]
  exact (eq_graphPoint hi).trans (congrArg (graphPoint (m i) (b i)) hx)

lemma cross_eq_pairPoint (m b : I → ℝ) {i j : I} (hs : m i ≠ m j) :
    RankRoster.cross (base (b i)) (tangent (m i)) (normals m j) (b j) = pairPoint m b (i,j) :=
  eq_pairPoint hs ((onGraph_iff_param ..).2 ⟨_, rfl⟩) ((normal_eq_iff_onGraph ..).1
    (RankRoster.cross_eq _ _ _ _ ((transverse_iff ..).2 hs)))

variable [Fintype I]

abbrev centerRank (m b : I → ℝ) : Plane → Plane := RankPotential.rank (normals m) b (1/2)

/-- The single global rank point list for all choices of centers, radii and selected marks. -/
def pairRank (m b : I → ℝ) (q : I × I) : Plane := centerRank m b (pairPoint m b q)

/-- Flags keep ordered label multiplicity, even when several pairs have the same location. -/
def flags (m b : I → ℝ) (z : Plane) (r : ℝ) : Finset (I × I) := by
  classical
  exact univ.filter fun q => m q.1 ≠ m q.2 ∧ pairRank m b q ∈ closedBall z r

lemma diskFlags_eq (m b : I → ℝ) (z : Plane) (r : ℝ) :
    RankRoster.diskFlags univ (normals m) (fun i => base (b i)) (fun i => tangent (m i)) b
      (1/2) z r = (flags m b z r).card := by
  classical
  simp only [RankRoster.diskFlags, flags, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases hs : m i = m j
  · simp [normals, transverse_iff, hs]
  · simp [normals, transverse_iff, hs, cross_eq_pairPoint m b hs, rank_univ, pairRank, centerRank,
      Metric.mem_closedBall]

/-- A budget for an unfiltered list in a larger closed disk is also a flag budget. -/
lemma flags_le_list (m b : I → ℝ) (z : Plane) {r s : ℝ} (hrs : r ≤ s) :
    (flags m b z r).card ≤ #{q | dist (pairRank m b q) z ≤ s} := by
  classical
  apply card_le_card
  intro q hq
  exact mem_filter.mpr ⟨mem_univ _, (mem_closedBall.mp (mem_filter.mp hq).2.2).trans hrs⟩

lemma flags_le_sq (m b : I → ℝ) (z : Plane) (r : ℝ) :
    (flags m b z r).card ≤ (Fintype.card I)^2 := by
  simpa [pow_two] using card_le_univ (flags m b z r)

/-- A graph-coordinate cap, with labels counted even if they specify the same line. -/
def CapFour (m b : I → ℝ) : Prop := ∀ x y : ℝ, #{i | y = m i * x + b i} ≤ 4

lemma capFour_iff_height (m b : I → ℝ) : CapFour m b ↔
    ∀ p : Plane, #{i | RankPotential.height (normals m) b i p = 0} ≤ 4 := by
  simp only [RankPotential.height, sub_eq_zero, normals, normal_eq_iff_onGraph, OnGraph]
  exact ⟨fun h p => h (p 0) (p 1), fun h x y => h !₂[x,y]⟩

/-- The inner-disk witness for each label. `E` lives in the physical plane. -/
def Visits (m b : I → ℝ) (E : Set Plane) (J : Finset I) (z : Plane) (R : ℝ) : Prop :=
  ∀ i ∈ J, ∃ e ∈ E, OnGraph (m i) (b i) e ∧ centerRank m b e ∈ closedBall z R

/-- All visiting labels of the selected physical marks, without making choices of witnesses. -/
def selectedLabels (m b : I → ℝ) (E : Set Plane) (z : Plane) (R : ℝ) : Finset I := by
  classical
  exact univ.filter fun i => ∃ e ∈ E, OnGraph (m i) (b i) e ∧ centerRank m b e ∈ closedBall z R

lemma visits_iff_subset (m b : I → ℝ) (E : Set Plane) (J : Finset I) (z : Plane) (R : ℝ) :
    Visits m b E J z R ↔ J ⊆ selectedLabels m b E z R := by
  classical
  change _ ↔ ∀ i ∈ J, i ∈ selectedLabels m b E z R
  simp only [Visits, selectedLabels, mem_filter, mem_univ, true_and]

/-- The local charge, with no track data supplied by the caller. -/
theorem roster_bound (m b : I → ℝ) (E : Set Plane) (J : Finset I) (z : Plane)
    {M R : ℝ} (k : ℕ) (hM : 0 < M) (hR : 0 ≤ R) (hn : ∀ i, ‖normals m i‖ ≤ M)
    (hcap : CapFour m b) (hball : closedBall z (R + M*k) ⊆ RankPotential.zonogon (normals m))
    (hvisit : Visits m b E J z R) : J.card * k ≤ (flags m b z (R + M*((k:ℝ)+4))).card := by
  have H := RankRoster.roster_bound univ J (subset_univ _) (normals m) (fun i => base (b i))
    (fun i => tangent (m i)) b (c := 1/2) (by norm_num) hM hR z k 4
    (fun i _ => hn i) (fun i _ => norm_tangent _) (by
      intro p
      simpa only [normals, normal_eq_iff_onGraph, OnGraph] using hcap (p 0) (p 1))
    (by rwa [zonogon_univ]) (by
      intro i hi
      obtain ⟨e, _, he, hdist⟩ := hvisit i hi
      obtain ⟨t, ht⟩ := (onGraph_iff_param ..).1 he
      exact ⟨t, by rwa [rank_univ, ← ht]⟩)
  simpa only [diskFlags_eq, Nat.cast_add, Nat.cast_ofNat] using H

/-- Division of a quadratic flag budget by the cost per label. The threshold is explicit. -/
lemma linear_of_floor_charge {N F : ℕ} {α C L : ℝ} (hα : 0 < α) (hlarge : 2 ≤ α*L)
    (hcharge : N * ⌊α*L⌋₊ ≤ F) (hF : (F:ℝ) ≤ C*L^2) : (N:ℝ) ≤ (2*C/α)*L := by
  have hk : α*L/2 ≤ (⌊α*L⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (α*L)]
  apply (mul_le_mul_iff_left₀ (show 0 < α*L/2 by linarith)).1
  calc
    (N:ℝ) * (α*L/2) ≤ (N:ℝ) * ⌊α*L⌋₊ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
    _ ≤ F := by exact_mod_cast hcharge
    _ ≤ C*L^2 := hF
    _ = (2*C/α)*L*(α*L/2) := by field_simp [hα.ne']

/-- Uniform linear visiting-label bound using just the actual (nonparallel) flag budget. -/
theorem roster_bound_linear (m b : I → ℝ) (E : Set Plane) (J : Finset I) (z : Plane)
    {M R α C L : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hn : ∀ i, ‖normals m i‖ ≤ M)
    (hcap : CapFour m b) (hα : 0 < α) (hlarge : 2 ≤ α*L)
    (hball : closedBall z (R + M*⌊α*L⌋₊) ⊆ RankPotential.zonogon (normals m))
    (hvisit : Visits m b E J z R)
    (hflags : ((flags m b z (R + M*((⌊α*L⌋₊:ℝ)+4))).card : ℝ) ≤ C*L^2) :
    (J.card:ℝ) ≤ (2*C/α)*L :=
  linear_of_floor_charge hα hlarge (roster_bound m b E J z _ hM hR hn hcap hball hvisit) hflags

/-- Version for patch budgets on the entire list `pairRank m b`, with slack in the outer
radius and no floors in the caller's geometric hypotheses. -/
theorem roster_bound_linear_of_list (m b : I → ℝ) (E : Set Plane) (J : Finset I) (z : Plane)
    {M R α C L r : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hn : ∀ i, ‖normals m i‖ ≤ M)
    (hcap : CapFour m b) (hα : 0 < α) (hlarge : 2 ≤ α*L)
    (hball : closedBall z (R + M*(α*L)) ⊆ RankPotential.zonogon (normals m))
    (hvisit : Visits m b E J z R) (hr : R + M*(α*L+4) ≤ r)
    (hlist : (#{q | dist (pairRank m b q) z ≤ r} : ℝ) ≤ C*L^2) : (J.card:ℝ) ≤ (2*C/α)*L := by
  have hk : (⌊α*L⌋₊:ℝ) ≤ α*L := Nat.floor_le (by linarith)
  apply roster_bound_linear m b E J z hM hR hn hcap hα hlarge _ hvisit
  · exact (Nat.cast_le.mpr (flags_le_list m b z (le_trans (by gcongr) hr))).trans hlist
  · exact (closedBall_subset_closedBall (by gcongr)).trans hball

end
end Erdos101.RankTrackBridge
