import Submission.Proof.SectorDensity
import Submission.Proof.SectorWedge

/-! Heavy pairs: guarded sampling of the ACTUAL neighborhood and an actual
subset of distinct heavy partners. The guard K+1≤h is part of the endpoint. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Sector713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Counts all current common neighbors, whether or not supported by a square. -/
def codegree (G : SimpleGraph V) (x z : V) : ℕ :=
  (G.neighborFinset x ∩ G.neighborFinset z).card

theorem codegree_symm (G : SimpleGraph V) (x z : V) : codegree G x z = codegree G z x := by
  classical
  simp only [codegree,inter_comm]

theorem codegree_le_degree (G : SimpleGraph V) (x z : V) : codegree G x z ≤ G.degree x := by
  classical
  simpa only [codegree,card_neighborFinset_eq_degree] using
    (card_le_card (inter_subset_left : G.neighborFinset x ∩ G.neighborFinset z ⊆ G.neighborFinset x))

theorem degreeInto_neighbors (G : SimpleGraph V) (x z : V) :
    degreeInto G (G.neighborFinset x) z = codegree G x z := by
  classical
  unfold degreeInto codegree
  congr 1
  ext v
  simp

theorem pairCodegree_eq (G : SimpleGraph V) {x z : V} (h : x ≠ z) :
    pairCodegree G s(x,z) = codegree G x z := by
  classical
  rw [pairCodegree,all_common_roots G h,codegree]
  congr 1
  ext v
  simp

def heavyPairs (G : SimpleGraph V) (h : ℕ) : SimpleGraph V where
  Adj x z := x ≠ z ∧ h ≤ codegree G x z
  symm.symm := by intro x z hxz; exact ⟨hxz.1.symm,by simpa only [codegree_symm] using hxz.2⟩
  loopless.irrefl := by intro x hx; exact hx.1 rfl

/-- Actual roots, actual distinct heavy partners, and the exact average witness. -/
theorem heavy_subset_witness (G : SimpleGraph V) (h : ℕ) (x : V) (Z : Finset V)
    (hZ : Z ⊆ (heavyPairs G h).neighborFinset x) (hpos : Z.Nonempty) (hguard : Z.card ≤ h) :
    ∃ W ⊆ G.neighborFinset x, W.card = Z.card ∧
      Z.card * (Z.card * h) ≤ G.degree x * cross G Z W := by
  classical
  obtain ⟨z,hz⟩ := hpos
  have hzx : h ≤ codegree G x z := ((mem_neighborFinset _ _ _).mp (hZ hz)).2
  have hs : Z.card ≤ (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    exact hguard.trans (hzx.trans (codegree_le_degree G x z))
  obtain ⟨W,hW,hm,hi⟩ := exists_incidence_sample G Z (G.neighborFinset x) hs
  have hc : Z.card*h ≤ cross G Z (G.neighborFinset x) := by
    calc
      _ = ∑ _z ∈ Z, h := by simp
      _ ≤ ∑ z ∈ Z, degreeInto G (G.neighborFinset x) z := by
        apply sum_le_sum
        intro z hz
        rw [degreeInto_neighbors]
        exact ((mem_neighborFinset _ _ _).mp (hZ hz)).2
  refine ⟨W,hW,hm,?_⟩
  exact (Nat.mul_le_mul_left Z.card hc).trans (by simpa only [card_neighborFinset_eq_degree] using hi)

theorem heavy_subset_estimate (G : SimpleGraph V) {A : ℝ} (hA : 0 ≤ A)
    (hher : HereditaryDensity G A) (h : ℕ) (x : V) (Z : Finset V)
    (hZ : Z ⊆ (heavyPairs G h).neighborFinset x) (hguard : Z.card ≤ h) :
    (Z.card:ℝ) * (h:ℝ)^2 ≤ 8*A^2*(G.degree x:ℝ)^2 := by
  classical
  by_cases hz : Z.card = 0
  · simp only [hz,Nat.cast_zero,zero_mul]; positivity
  have hm : (0:ℝ) < Z.card := Nat.cast_pos.mpr (by omega)
  obtain ⟨z,hzZ⟩ := card_pos.mp (by omega : 0 < Z.card)
  have hzx : h ≤ codegree G x z := ((mem_neighborFinset _ _ _).mp (hZ hzZ)).2
  have hs : Z.card ≤ (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    exact hguard.trans (hzx.trans (codegree_le_degree G x z))
  have hc : Z.card*h ≤ cross G Z (G.neighborFinset x) := by
    calc
      _ = ∑ _z ∈ Z, h := by simp
      _ ≤ ∑ z ∈ Z, degreeInto G (G.neighborFinset x) z := by
        apply sum_le_sum
        intro z hz
        rw [degreeInto_neighbors]
        exact ((mem_neighborFinset _ _ _).mp (hZ hz)).2
  have hc' : (Z.card:ℝ)*(h:ℝ) ≤ (cross G Z (G.neighborFinset x):ℝ) := by exact_mod_cast hc
  have hc2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (Z.card:ℝ)*(h:ℝ)) hc' 2
  have hi := incidence_square_bound G hA hher Z (G.neighborFinset x) hs
  rw [card_neighborFinset_eq_degree] at hi
  have hh : (Z.card:ℝ) * ((Z.card:ℝ)*(h:ℝ)^2) ≤
      (Z.card:ℝ) * (8*A^2*(G.degree x:ℝ)^2) := by
    calc
      _ = ((Z.card:ℝ)*(h:ℝ))^2 := by ring
      _ ≤ (cross G Z (G.neighborFinset x):ℝ)^2 := hc2
      _ ≤ 8*A^2*(G.degree x:ℝ)^2*(Z.card:ℝ) := hi
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ hm).mp hh

/-- Construct both finite witnesses from a heavy-pair degree lower bound. -/
theorem heavy_degree_witness (G : SimpleGraph V) {A : ℝ} (hA : 0 ≤ A)
    (hher : HereditaryDensity G A) (h m : ℕ) (hm : 0 < m) (hguard : m ≤ h)
    (x : V) (hdegree : m ≤ (heavyPairs G h).degree x) :
    ∃ Z ⊆ (heavyPairs G h).neighborFinset x, Z.card = m ∧
    ∃ W ⊆ G.neighborFinset x, W.card = m ∧
      m*(m*h) ≤ G.degree x * cross G Z W ∧
      (m:ℝ)*(h:ℝ)^2 ≤ 8*A^2*(G.degree x:ℝ)^2 := by
  classical
  have hd : m ≤ ((heavyPairs G h).neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]; exact hdegree
  obtain ⟨Z,hZ,hcard⟩ := exists_subset_card_eq hd
  have hpos : Z.Nonempty := card_pos.mp (by omega)
  obtain ⟨W,hW,hWcard,havg⟩ := heavy_subset_witness G h x Z hZ hpos (by omega)
  refine ⟨Z,hZ,hcard,W,hW,hWcard.trans hcard,?_,?_⟩
  · simpa only [hcard] using havg
  · simpa only [hcard] using heavy_subset_estimate G hA hher h x Z hZ (by omega)

def heavyCutoff (A Delta : ℝ) (h : ℕ) : ℕ := ⌊8*A^2*Delta^2/(h:ℝ)^2⌋₊

/-- The guard is mandatory. This does NOT assert the unguarded floor bound. -/
theorem heavy_degree_bound (G : SimpleGraph V) {A Delta : ℝ}
    (hA : 0 ≤ A) (hher : HereditaryDensity G A) (_hDelta : 0 ≤ Delta)
    (hmax : ∀ x, (G.degree x:ℝ) ≤ Delta) (h : ℕ) (hh : 2 ≤ h)
    (guard : heavyCutoff A Delta h + 1 ≤ h) :
    ∀ x, (heavyPairs G h).degree x ≤ heavyCutoff A Delta h := by
  classical
  intro x
  by_contra hn
  obtain ⟨Z,_hZ,_hm,W,_hW,_hWm,_havg,hi⟩ := heavy_degree_witness G hA hher h
    (heavyCutoff A Delta h+1) (by omega) guard x (by omega)
  have hhpos : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hd2 := pow_le_pow_left₀ (Nat.cast_nonneg (G.degree x)) (hmax x) 2
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hd2 (by positivity : (0:ℝ) ≤ 8*A^2))
  have hbound : (heavyCutoff A Delta h+1:ℕ) ≤ 8*A^2*Delta^2/(h:ℝ)^2 :=
    (le_div_iff₀ (sq_pos_of_pos hhpos)).mpr hi'
  have hfloor := Nat.lt_floor_add_one (8*A^2*Delta^2/(h:ℝ)^2)
  simp only [Nat.cast_add,Nat.cast_one] at hbound
  unfold heavyCutoff at hbound
  linarith

theorem heavy_empty_of_degree_lt (G : SimpleGraph V) {Delta : ℝ}
    (hmax : ∀ x, (G.degree x:ℝ) ≤ Delta) (h : ℕ) (hh : Delta < h) : heavyPairs G h = ⊥ := by
  classical
  ext x z
  simp only [SimpleGraph.bot_adj,iff_false]
  intro ha
  have hc : h ≤ G.degree x := ha.2.trans (codegree_le_degree G x z)
  have hc' : (h:ℝ) ≤ G.degree x := by exact_mod_cast hc
  linarith [hmax x]

end
end Sector713
